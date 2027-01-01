// A fast checker for .bendtt books, for local work and pull requests.
//
// It follows bendtt.lean of Bend 2.0.41 rule by rule. The nightly run and
// every refusal still use the official kernel. Two things make this one fast:
//
// 1. Equal terms are one number, so the same work on the same term is looked
//    up instead of repeated. Substitution, weak heads and comparisons depend
//    only on the terms and the mode below, never on the context.
// 2. The process stays up. A definition whose text and whose names mean the
//    same as in an earlier book was checked there and is not checked again.
//
// It has no step budget of its own. When a book needs too much memory it gives
// up. Whoever asks must then use the official kernel.
//
//   checker BOOK...               one line per book
//   checker --server SOCKET IDLE  answers "ok", "no WHY" or "unsure WHY"

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <functional>
#include <new>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#include <fcntl.h>
#include <poll.h>
#include <pthread.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/un.h>
#include <unistd.h>

using std::string;
using std::vector;
using u8 = uint8_t;
using u32 = uint32_t;
using u64 = uint64_t;

// Refused is the kernel's answer. Unsure means there is no answer.
struct Refused { string why; };
struct Unsure { string why; };

static void need(bool ok, const char* why) {
    if (!ok) throw Refused{why};
}

// Terms
// =====

using Term = u32;  // an index into nodes; 0 is no term

enum Tag : u8 { Var, Ref, Ann, Let, Typ, Min, All, Lam, App, Sig, Tup, Prj, Enu, Lab, Mat, Efq, Eql, Rfl, Rwt };

// Ann x T, Let q v f, Typ q, Min a b, All q A B, Lam q f, App q f x,
// Sig q A B, Tup q a b, Prj h, Mat k h m, Eql a b T and Rwt e P f keep their
// parts in a, b, c. Var keeps its index, Ref its definition, Lab its name and
// Enu its list of names in a.
struct Node {
    Tag tag;
    u8 q;       // 0, 1 or 2
    bool head;  // a λ or λ-match, also below arguments (the head of Term.node)
    u32 a, b, c;
    u32 free;   // all free variables are below this
};

static vector<Node> nodes;
static vector<Term> slots;  // open addressing over nodes

static u64 mix(u64 x) {
    x ^= x >> 33;
    x *= 0xff51afd7ed558ccdULL;
    x ^= x >> 33;
    x *= 0xc4ceb9fe1a85ec53ULL;
    return x ^ x >> 33;
}

static u64 hash_node(Tag tag, u8 q, u32 a, u32 b, u32 c) {
    return mix((u64(tag) << 40 | u64(q) << 48 | a) * 0x9E3779B97F4A7C15ULL ^ mix(u64(b) << 32 | c));
}

static void place(Term t) {
    const Node& n = nodes[t];
    u64 at = hash_node(n.tag, n.q, n.a, n.b, n.c) & (slots.size() - 1);
    while (slots[at]) at = (at + 1) & (slots.size() - 1);
    slots[at] = t;
}

static void rebuild_slots(size_t size) {
    slots.assign(size, 0);
    for (Term t = 1; t < nodes.size(); t++) place(t);
}

static const size_t MOST_NODES = 100000000;

static const size_t MOST_CALLS = 1 << 26;

static u32 below(u32 free, u32 binders) { return free > binders ? free - binders : 0; }

static Term make(Tag tag, u8 q = 0, u32 a = 0, u32 b = 0, u32 c = 0) {
    if (nodes.size() * 2 >= slots.size()) {
        if (nodes.size() > MOST_NODES) throw Unsure{"too many terms"};
        rebuild_slots(slots.size() * 2);
    }
    u64 at = hash_node(tag, q, a, b, c) & (slots.size() - 1);
    for (; Term t = slots[at]; at = (at + 1) & (slots.size() - 1)) {
        const Node& n = nodes[t];
        if (n.tag == tag && n.q == q && n.a == a && n.b == b && n.c == c) return t;
    }
    auto free = [](Term t) { return nodes[t].free; };
    Node n{tag, q, false, a, b, c, 0};
    switch (tag) {
        case Var: n.free = a + 1; break;
        case Ann: case Min: case Tup: n.free = std::max(free(a), free(b)); break;
        case App: n.free = std::max(free(a), free(b)); n.head = nodes[a].head; break;
        case Let: case All: case Sig: n.free = std::max(free(a), below(free(b), 1)); break;
        case Typ: n.free = free(a); break;
        case Lam: n.free = below(free(a), 1); n.head = true; break;
        case Prj: n.free = free(a); n.head = true; break;
        case Mat: n.free = std::max(free(b), free(c)); n.head = true; break;
        case Efq: n.head = true; break;
        case Eql: n.free = std::max({free(a), free(b), free(c)}); break;
        case Rwt: n.free = std::max({free(a), below(free(b), 2), free(c)}); break;
        case Ref: case Enu: case Lab: case Rfl: break;
    }
    if (n.free > 0x7fffffff) throw Unsure{"too many variables"};
    nodes.push_back(n);
    return slots[at] = nodes.size() - 1;
}

// Applies f to each term that a node holds, with the binders it is under.
template <class F> static void parts_of(Node& n, F f) {
    switch (n.tag) {
        case Ann: case Min: case Tup: case App: f(n.a, 0); f(n.b, 0); break;
        case Let: case All: case Sig: f(n.a, 0); f(n.b, 1); break;
        case Typ: case Prj: f(n.a, 0); break;
        case Lam: f(n.a, 1); break;
        case Mat: f(n.b, 0); f(n.c, 0); break;
        case Eql: f(n.a, 0); f(n.b, 0); f(n.c, 0); break;
        case Rwt: f(n.a, 0); f(n.b, 2); f(n.c, 0); break;
        case Var: case Ref: case Enu: case Lab: case Efq: case Rfl: break;
    }
}

// Term.takes
static bool takes(Term t) {
    Tag tag = nodes[t].tag;
    return tag == Lam || tag == Prj || tag == Mat || tag == Efq;
}

// Term.node
static bool is_node(Term t) {
    const Node& n = nodes[t];
    if (n.tag == App && nodes[n.b].tag == Var) return nodes[n.a].head;
    return takes(t);
}

// Names
// =====

static vector<string> names;
static std::unordered_map<string, u32> name_ids;

static u32 name_id(const string& s) {
    auto [it, fresh] = name_ids.emplace(s, names.size());
    if (fresh) names.push_back(s);
    return it->second;
}

static vector<vector<u32>> enums;
static std::unordered_map<string, u32> enum_ids;

static Term make_enum(const vector<u32>& ks) {
    auto [it, fresh] = enum_ids.emplace(string((const char*)ks.data(), ks.size() * sizeof(u32)), enums.size());
    if (fresh) enums.push_back(ks);
    return make(Enu, 0, it->second);
}

static bool has(const vector<u32>& ks, u32 k) { return std::find(ks.begin(), ks.end(), k) != ks.end(); }

static Term Q0, Q1, Q2, QS, T1, T2;

static void constants() {
    Q0 = make(Lab, 0, name_id("Q0"));
    Q1 = make(Lab, 0, name_id("Q1"));
    Q2 = make(Lab, 0, name_id("Q2"));
    QS = make_enum({name_id("Q0"), name_id("Q1"), name_id("Q2")});
    T1 = make(Typ, 0, Q1);
    T2 = make(Typ, 0, Q2);
}

// Quan.fld
static u8 field(u8 q, u8 used) { return q == 0 ? 0 : q == 1 ? used : 2; }

// Term.kindof
static Term kind_of(u8 q, Term K) { return q == 0 ? T1 : q == 1 ? K : T2; }

// Substitution
// ============

// Results of the current walk. A later entry may push out an earlier one,
// which only costs time. The walk's number keeps old entries from matching.
struct Walked { u64 key, walk; Term to; };
static vector<Walked> walked(1 << 16);
static u64 walks = 0;

// Replaces each free variable. f gets its index and the binders around it.
template <class F> static Term walk(Term t, u32 depth, u64 id, F& f) {
    Node n = nodes[t];
    if (n.free <= depth) return t;
    if (n.tag == Var) return f(n.a, depth);
    u64 key = u64(depth) << 32 | t;
    size_t at = mix(key) & (walked.size() - 1);
    if (walked[at].walk == id && walked[at].key == key) return walked[at].to;
    Node m = n;
    parts_of(m, [&](u32& part, u32 binders) { part = walk(part, depth + binders, id, f); });
    Term to = make(m.tag, m.q, m.a, m.b, m.c);
    walked[at] = {key, id, to};
    return to;
}

template <class F> static Term replace(Term t, F f) { return walk(t, 0, ++walks, f); }

// Term.ren (· + k)
static Term shift(Term t, u32 k) {
    if (k == 0 || nodes[t].free == 0) return t;
    return replace(t, [&](u32 i, u32) { return make(Var, 0, i + k); });
}

// Replaces variables by values. value(j) tells what variable j of t stands
// for, outside all binders of t. Values move under binders once per depth.
template <class F> static Term substitute(Term t, F value) {
    if (nodes[t].free == 0) return t;
    std::unordered_map<u64, Term> moved;
    return replace(t, [&](u32 i, u32 depth) {
        u32 j = i - depth;
        u64 key = u64(depth) << 32 | j;
        auto it = moved.find(key);
        if (it != moved.end()) return it->second;
        return moved[key] = shift(value(j), depth);
    });
}

// Term.sub (Env.sub e), with the last bound value at the back
static Term sub_env(Term t, const vector<Term>& env) {
    if (env.empty()) return t;
    u32 n = env.size();
    return substitute(t, [&](u32 j) { return j < n ? env[n - 1 - j] : make(Var, 0, j - n); });
}

// Term.inst
static Term inst(Term f, Term v) {
    return substitute(f, [&](u32 j) { return j == 0 ? v : make(Var, 0, j - 1); });
}

// Definitions
// ===========

struct Def { u32 name; Term type, value; bool opaque; };
static vector<Def> defs;  // of all books so far; a Ref holds an index

// How far definitions unfold: not at all (the empty book of Term.rigid), all
// but opaque ones, or all (the book tb of Def.check).
enum Mode : u8 { Rigid, Plain, Transparent };

static bool unfolds(Mode mode, u32 def) { return mode == Transparent || (mode == Plain && !defs[def].opaque); }

// Evaluator
// =========

// A map from u64 keys, never 0, to terms.
struct Memo {
    vector<std::pair<u64, Term>> at;
    size_t used;
    Memo() { clear(); }
    void clear() { at.assign(1 << 16, {0, 0}); at.shrink_to_fit(); used = 0; }
    size_t find(u64 key) const {
        size_t i = mix(key) & (at.size() - 1);
        while (at[i].first && at[i].first != key) i = (i + 1) & (at.size() - 1);
        return i;
    }
    Term get(u64 key) const { return at[find(key)].second; }
    void put(u64 key, Term to) {
        if (used * 2 >= at.size()) {
            vector<std::pair<u64, Term>> old(at.size() * 2);
            old.swap(at);
            for (auto& entry : old) if (entry.first) at[find(entry.first)] = entry;
        }
        size_t i = find(key);
        if (!at[i].first) used++;
        at[i] = {key, to};
    }
};

static Memo weak_heads[3][2], values[3][2], same[3][2];

struct Arg { u8 q; Term x; };
using Args = vector<Arg>;  // the next argument is at the back

static Term spine(Term t, const Args& xs) {
    for (size_t i = xs.size(); i-- > 0;) t = make(App, xs[i].q, t, xs[i].x);
    return t;
}

static Term wnf(Mode mode, bool closed, Term t);

// Term.val
static Term val(Mode mode, bool closed, u8 q, Term t) {
    if (!closed || q != 2) return t;
    if (Term known = values[mode][1].get(t)) return known;
    Term to = wnf(mode, true, t);
    Node n = nodes[to];
    if (n.tag == Tup) {
        Term a = val(mode, true, field(n.q, 2), n.a);
        Term b = val(mode, true, 2, n.b);
        to = make(Tup, n.q, a, b);
    }
    values[mode][1].put(t, to);
    return to;
}

// Term.fire: one step of a case tree, or false when it is stuck
static bool fire(Mode mode, bool closed, Term& t, vector<Term>& env, Args& xs) {
    Node n = nodes[t];
    if (n.tag == App) {
        if (!is_node(t)) return false;
        u32 v = nodes[n.b].a;
        xs.push_back({n.q, v < env.size() ? env[env.size() - 1 - v] : make(Var, 0, v - env.size())});
        t = n.a;
        return true;
    }
    if (xs.empty()) return false;
    Arg arg = xs.back();
    if (n.tag == Lam) {
        xs.pop_back();
        env.push_back(val(mode, closed, n.q, arg.x));
        t = n.a;
        return true;
    }
    if (n.tag == Prj) {
        Node pair = nodes[wnf(mode, closed, arg.x)];
        if (pair.tag != Tup) return false;
        xs.pop_back();
        xs.push_back({arg.q, pair.b});
        xs.push_back({field(pair.q, arg.q), pair.a});
        t = n.a;
        return true;
    }
    if (n.tag == Mat) {
        Term label = wnf(mode, closed, arg.x);
        if (nodes[label].tag != Lab) return false;
        xs.pop_back();
        if (nodes[label].a == n.a) {
            t = n.b;
        } else {
            xs.push_back({arg.q, label});
            t = n.c;
        }
        return true;
    }
    return false;
}

// Term.qmin
static Term meet(Term a, Term b) {
    if (a == Q2) return b;
    if (b == Q2) return a;
    if (a == Q0 || b == Q0) return Q0;
    if (a == Q1 && b == Q1) return Q1;
    return make(Min, 0, a, b);
}

// Term.wnf, on the spine that t holds. The calls on the way to a weak head
// have the same weak head, so they are remembered with it.
static Term wnf(Mode mode, bool closed, Term start) {
    switch (nodes[start].tag) {
        case App: case Ref: case Ann: case Let: case Min: case Rwt: break;
        default: return start;
    }
    Memo& memo = weak_heads[mode][closed];
    if (Term known = memo.get(start)) return known;
    vector<Term> calls{start}, env;
    Args xs;
    Term t = start, to = 0;
    while (!to) {
        Node n = nodes[t];
        switch (n.tag) {
            case Ann: t = n.a; break;
            case Let: t = inst(n.b, val(mode, closed, n.q, n.a)); break;
            case App: xs.push_back({n.q, n.b}); t = n.a; break;
            case Rwt: {
                Term e = wnf(mode, closed, n.a);
                if (nodes[e].tag == Rfl) t = n.c;
                else to = spine(make(Rwt, 0, e, n.b, n.c), xs);
                break;
            }
            case Min: {
                Term a = wnf(mode, closed, n.a), b = wnf(mode, closed, n.b);
                to = spine(meet(a, b), xs);
                break;
            }
            case Ref: {
                // Term.run: the call stays unless its arguments walk the whole case tree.
                if (!unfolds(mode, n.a)) { to = spine(t, xs); break; }
                Args rest = xs;
                Term body = defs[n.a].value;
                env.clear();
                while (fire(mode, closed, body, env, rest)) {}
                if (takes(body)) { to = spine(t, xs); break; }
                t = sub_env(body, env);
                xs.swap(rest);
                Term call = spine(t, xs);
                if (Term known = memo.get(call)) to = known;
                else if (calls.size() < MOST_CALLS) calls.push_back(call);
                else throw Unsure{"a weak head behind too many calls"};
                break;
            }
            default: {
                env.clear();
                if (!fire(mode, closed, t, env, xs)) { to = spine(t, xs); break; }
                while (nodes[t].tag != App && fire(mode, closed, t, env, xs)) {}
                t = sub_env(t, env);
            }
        }
    }
    for (Term call : calls) memo.put(call, to);
    memo.put(to, to);
    return to;
}

// Equality
// ========

static bool conv(Mode mode, bool closed, Term a, Term b);

// Term.parts and the fold over them in Term.conv
static bool parts_convert(Mode mode, bool closed, Term s, Term t) {
    Node x = nodes[s], y = nodes[t];
    if (x.tag != y.tag) return false;
    auto go = [&](bool closed, Term a, Term b) { return conv(mode, closed, a, b); };
    auto linear = [](u8 q) { return q == 2 ? 1 : q; };
    switch (x.tag) {
        case All: case Sig: return x.q == y.q && go(false, x.a, y.a) && go(false, x.b, y.b);
        case Lam: return linear(x.q) == linear(y.q) && go(false, x.a, y.a);
        case App: case Tup: return x.q == y.q && go(closed, x.a, y.a) && go(closed, x.b, y.b);
        case Prj: case Typ: return go(closed, x.a, y.a);
        case Min: return go(closed, x.a, y.a) && go(closed, x.b, y.b);
        case Mat: return x.a == y.a && go(closed, x.b, y.b) && go(closed, x.c, y.c);
        case Eql: return go(closed, x.a, y.a) && go(closed, x.b, y.b) && go(closed, x.c, y.c);
        case Rwt: return go(false, x.a, y.a) && go(false, x.b, y.b) && go(false, x.c, y.c);
        // Ann and Let are no weak heads. The others are equal only if they are the same term.
        default: return false;
    }
}

// Term.conv
static bool conv(Mode mode, bool closed, Term a, Term b) {
    if (a == b) return true;
    Memo& memo = same[mode][closed];
    u64 key = u64(a) << 32 | b;
    if (Term known = memo.get(key)) return known == 2;
    Term x = wnf(mode, closed, a), y = wnf(mode, closed, b);
    bool yes = x == y || parts_convert(mode, closed, x, y);
    memo.put(key, yes ? 2 : 1);
    return yes;
}

// Term.qge
static bool at_least(Mode mode, bool closed, Term g, Term h) {
    g = wnf(mode, closed, g);
    h = wnf(mode, closed, h);
    Node x = nodes[g], y = nodes[h];
    if (x.tag == Min) return at_least(mode, closed, x.a, h) && at_least(mode, closed, x.b, h);
    if (y.tag == Min) return at_least(mode, closed, g, y.a) || at_least(mode, closed, g, y.b);
    return g == Q2 || h == Q0 || h == Q1 || conv(mode, closed, g, h);
}

// Term.fits
static bool fits(Mode mode, bool closed, Term U, Term T) {
    if (U == T) return true;
    U = wnf(mode, closed, U);
    T = wnf(mode, closed, T);
    Node x = nodes[U], y = nodes[T];
    if (x.tag == Typ && y.tag == Typ) return at_least(mode, closed, x.a, y.a);
    if (x.tag == Enu && y.tag == Enu) {
        for (u32 k : enums[x.a]) if (!has(enums[y.a], k)) return false;
        return true;
    }
    if (x.tag == All && y.tag == All)
        return x.q == y.q && fits(mode, closed, y.a, x.a) && fits(mode, false, x.b, y.b);
    return conv(mode, closed, U, T);
}

// Checker
// =======

// The variables of the context, the innermost at the back. A let also has
// its value, with the values of the lets around it already put in.
struct Bound { Term type, value; };
static vector<Bound> context;
static int lets = 0;
static Mode book_mode;

// Ctx.zeta
static Term zeta(Term t) {
    if (lets == 0) return t;
    return substitute(t, [](u32 j) {
        if (j >= context.size()) return make(Var, 0, j);
        Term v = context[context.size() - 1 - j].value;
        return v ? shift(v, j + 1) : make(Var, 0, j);
    });
}

struct Bind {
    Bind(Term type, Term value = 0) {
        if (value) value = zeta(value);
        context.push_back({type, value});
        lets += value != 0;
    }
    ~Bind() {
        lets -= context.back().value != 0;
        context.pop_back();
    }
};

// Ctx.wnf
static Node weak(Term t) { return nodes[wnf(book_mode, context.empty(), zeta(t))]; }
static Term weak_term(Term t) { return wnf(book_mode, context.empty(), zeta(t)); }

// Ctx.fit
static void fit(Term U, Term T) {
    U = zeta(U);
    T = zeta(T);
    bool closed = context.empty();
    need(fits(Rigid, closed, U, T) || fits(book_mode, closed, U, T), "a type that fits");
}

static void check(Term t, Term T);

// Term.infer
static Term infer(Term t) {
    Node n = nodes[t];
    switch (n.tag) {
        case Var:
            need(n.a < context.size(), "a bound variable");
            return shift(context[context.size() - 1 - n.a].type, n.a + 1);
        case Ref:
            return defs[n.a].type;
        case Ann:
            check(n.b, T1);
            check(n.a, n.b);
            return n.b;
        case Typ:
            check(n.a, QS);
            return T1;
        case Min:
            check(n.a, QS);
            check(n.b, QS);
            return QS;
        case All: {
            check(n.a, kind_of(n.q, T1));
            Bind x(n.a);
            check(n.b, T1);
            return T1;
        }
        case App: {
            Node F = weak(infer(n.a));
            need(F.tag == All, "a function");
            need(F.q == n.q, "an argument of its binder's quantity");
            check(n.b, F.a);
            return inst(F.b, takes(n.b) ? make(Ann, 0, n.b, F.a) : n.b);
        }
        case Enu:
            return T2;
        case Eql:
            check(n.c, T1);
            check(n.a, n.c);
            check(n.b, n.c);
            return T2;
        default:
            throw Refused{"an annotated term"};
    }
}

// Term.check
static void check(Term t, Term T) {
    Node n = nodes[t];
    switch (n.tag) {
        case Let: {
            Term V = weak_term(infer(n.a));
            if (n.q == 2) check(V, T2);
            Bind x(V, n.a);
            check(n.b, shift(T, 1));
            return;
        }
        case Lam: {
            Node F = weak(T);
            need(F.tag == All, "a function type");
            Term A = weak_term(F.a);
            need((F.q != 0) == (n.q != 0), "a λ of its binder's liveness");
            if (n.q == 2) check(A, T2);
            Bind x(A);
            check(n.a, F.b);
            return;
        }
        case Sig: {
            Term K = weak_term(T);
            need(nodes[K].tag == Typ, "a kind");
            Term g = nodes[K].a;
            check(n.a, kind_of(n.q, K));
            Bind x(n.a);
            check(n.b, make(Typ, 0, shift(g, 1)));
            return;
        }
        case Tup: {
            Node S = weak(T);
            need(S.tag == Sig, "a Σ type");
            need(S.q == n.q, "a field of its Σ's quantity");
            check(n.a, S.a);
            check(n.b, inst(S.b, n.a));
            return;
        }
        case Lab: {
            Node E = weak(T);
            need(E.tag == Enu, "an enum");
            need(has(enums[E.a], n.a), "a label of the enum");
            return;
        }
        case Prj: {
            Node F = weak(T);
            need(F.tag == All, "a function type");
            Node S = weak(F.a);
            need(S.tag == Sig, "a Σ type");
            need(F.q != 0, "a live scrutinee");
            // Subst.tup: P at the pair of two new variables
            Term pair = make(Tup, S.q, make(Var, 0, 1), make(Var, 0, 0));
            Term P = substitute(F.b, [&](u32 j) { return j == 0 ? pair : make(Var, 0, j + 1); });
            check(n.a, make(All, field(S.q, F.q), S.a, make(All, F.q, S.b, P)));
            return;
        }
        case Mat: {
            Node F = weak(T);
            need(F.tag == All, "a function type");
            Node E = weak(F.a);
            need(E.tag == Enu, "an enum");
            need(F.q != 0, "a live scrutinee");
            vector<u32> ks = enums[E.a];
            need(has(ks, n.a), "a label of the enum");
            check(n.b, inst(F.b, make(Lab, 0, n.a)));
            ks.erase(std::find(ks.begin(), ks.end(), n.a));
            check(n.c, make(All, F.q, make_enum(ks), F.b));
            return;
        }
        case Efq: {
            Node F = weak(T);
            need(F.tag == All, "a function type");
            Node E = weak(F.a);
            need(E.tag == Enu && enums[E.a].empty(), "an empty enum");
            need(F.q != 0, "a live scrutinee");
            return;
        }
        case Rfl: {
            Node E = weak(T);
            need(E.tag == Eql, "an equation");
            bool closed = context.empty();
            need(conv(Rigid, closed, E.a, E.b) || conv(book_mode, closed, E.a, E.b), "equal sides");
            return;
        }
        case Rwt: {
            Node E = weak(infer(n.a));
            need(E.tag == Eql, "an equation");
            {
                Bind x(E.c);
                Bind h(make(Eql, 0, shift(E.a, 1), make(Var, 0, 0), shift(E.c, 1)));
                check(n.b, T1);
            }
            fit(inst(inst(n.b, shift(n.a, 1)), E.b), T);
            check(n.c, inst(inst(n.b, make(Rfl)), E.a));
            return;
        }
        case App:
            if (is_node(t)) {
                u32 v = nodes[n.b].a;
                Term A = infer(n.b);
                // Ren.pick
                Term P = substitute(T, [&](u32 j) { return make(Var, 0, j == v ? 0 : j + 1); });
                check(n.a, make(All, n.q, A, P));
                return;
            }
            break;
        default:
            break;
    }
    fit(infer(t), T);
}

// Termination
// ===========

// Term.uses
static u32 uses(Term t, u32 i) {
    const Node n = nodes[t];
    if (n.free <= i) return 0;
    switch (n.tag) {
        case Var: return n.a == i;
        case Ann: case Prj: return uses(n.a, i);
        case Let: return (n.q ? uses(n.a, i) : 0) + uses(n.b, i + 1);
        case Lam: return uses(n.a, i + 1);
        case App: return uses(n.a, i) + (n.q ? uses(n.b, i) : 0);
        case Tup: return (n.q ? uses(n.a, i) : 0) + uses(n.b, i);
        case Mat: return uses(n.b, i) + uses(n.c, i);
        case Rwt: return uses(n.a, i) + uses(n.c, i);
        case Min: return uses(n.a, i) + uses(n.b, i);
        default: return 0;
    }
}

// Quan.allows
static bool allows(u8 q, u32 n) { return q == 0 ? n == 0 : q == 1 ? n <= 1 : true; }

// A path lists the fields taken, the outermost first: '0' a pair's first, '1'
// its second.
struct Piece {
    int column;  // -1 for none
    string path;
    bool operator==(const Piece& p) const { return column == p.column && path == p.path; }
};

struct Pattern {
    vector<Pattern> fields;  // none for a hole, else two
};

// Guard. The definitions that share a group are numbered in the book's order.
struct Guard {
    u32 self;
    u32 group;                           // the first definition of the group
    std::unordered_set<u32> later;       // outside the group, but after self in the book
    vector<bool> columns;
    vector<Piece> tags;                  // of the variables, the innermost at the back
    vector<std::pair<Piece, u32>> hits;
};
static Guard guard;

// Guard.at
static bool seen_at(int column, const string& path, Term x) {
    Node n = nodes[x];
    Piece piece{column, path};
    if (n.tag == Var) return n.a < guard.tags.size() && guard.tags[guard.tags.size() - 1 - n.a] == piece;
    if (n.tag == Lab) return std::find(guard.hits.begin(), guard.hits.end(), std::pair(piece, n.a)) != guard.hits.end();
    return false;
}

// Guard.pat
static Pattern pattern(int column) {
    Pattern all;
    auto split = [&](const Piece& piece) {
        if (piece.column != column) return;
        Pattern* p = &all;
        for (char step : piece.path) {
            if (p->fields.empty()) p->fields.resize(2);
            p = &p->fields[step == '1'];
        }
    };
    for (const Piece& tag : guard.tags) split(tag);
    for (const auto& hit : guard.hits) split(hit.first);
    return all;
}

enum Order { Less, Equal, More };

static Order compare(int column, const Pattern& p, const string& path, Term x);

// Pat.fields: true with the order, or false with the path that may be bigger
static bool compare_fields(int column, const Pattern& p, const string& path, Term x, Order& order, string& bad) {
    if (seen_at(column, path, x)) {
        order = Equal;
        return true;
    }
    Node n = nodes[x];
    if (p.fields.empty() || n.tag != Tup) {
        bad = path;
        return false;
    }
    Order first = n.q ? compare(column, p.fields[0], path + '0', n.a) : seen_at(column, path + '0', n.a) ? Equal : More;
    if (first == More) {
        bad = path + '0';
        return false;
    }
    if (!compare_fields(column, p.fields[1], path + '1', n.b, order, bad)) return false;
    if (first == Less) order = Less;
    return true;
}

// Pat.visit
static bool within_field(int column, const string& bad, const Pattern& p, const string& path, Term x) {
    if (p.fields.empty()) return false;
    if (bad != path + '0' && compare(column, p.fields[0], path + '0', x) != More) return true;
    return within_field(column, bad, p.fields[1], path + '1', x);
}

// Pat.cmp
static Order compare(int column, const Pattern& p, const string& path, Term x) {
    Order order;
    string bad;
    if (compare_fields(column, p, path, x, order, bad)) return order;
    return !p.fields.empty() && within_field(column, bad, p.fields[1], path + '1', x) ? Less : More;
}

// Arg.cmp
static Order compare_arg(int column, Arg arg) {
    if (column >= (int)guard.columns.size() || guard.columns[column] != (arg.q != 0)) return More;
    return arg.q ? compare(column, pattern(column), "", arg.x) : Equal;
}

// Term.called
static bool may_call(Term t) {
    Args xs;
    while (nodes[t].tag == App) {
        xs.push_back({nodes[t].q, nodes[t].b});
        t = nodes[t].a;
    }
    if (nodes[t].tag != Ref) return true;
    u32 def = nodes[t].a;
    if (def < guard.group) return !guard.later.count(def);
    if (def != guard.self) return def < guard.self;
    int column = 0;
    for (size_t i = xs.size(); i-- > 0;) {
        Order order = compare_arg(column++, xs[i]);
        if (order != Equal) return order == Less;
    }
    return false;
}

struct Tagged {
    Tagged(Piece p) { guard.tags.push_back(p); }
    ~Tagged() { guard.tags.pop_back(); }
};

static const Piece NO_PIECE{-1, ""};

// Term.live
static bool live(bool top, Term t) {
    Node n = nodes[t];
    switch (n.tag) {
        case App: return (!top || may_call(t)) && live(false, n.a) && (!n.q || live(true, n.b));
        case Ref: return !top || may_call(t);
        case Ann: case Prj: return live(true, n.a);
        case Let: {
            if (!allows(n.q, uses(n.b, 0)) || (n.q && !live(true, n.a))) return false;
            Tagged x(NO_PIECE);
            return live(true, n.b);
        }
        case Lam: {
            if (!allows(n.q, uses(n.a, 0))) return false;
            Tagged x(NO_PIECE);
            return live(true, n.a);
        }
        case Tup: return (!n.q || live(true, n.a)) && live(true, n.b);
        case Mat: return live(true, n.b) && live(true, n.c);
        case Rwt: return live(true, n.a) && live(true, n.c);
        case Min: return live(true, n.a) && live(true, n.b);
        default: return true;
    }
}

// Term.tree. The next pending argument is at the back.
static bool case_tree(vector<Piece> pending, Term t) {
    Node n = nodes[t];
    size_t columns = guard.columns.size();
    auto next = [&](bool alive) {
        if (!pending.empty()) {
            Piece p = pending.back();
            pending.pop_back();
            return p;
        }
        guard.columns.push_back(alive);
        return Piece{(int)columns, ""};
    };
    bool ok;
    switch (n.tag) {
        case Lam: {
            Piece p = next(n.q != 0);
            ok = allows(n.q, uses(n.a, 0));
            Tagged x(p);
            ok = ok && case_tree(pending, n.a);
            break;
        }
        case Prj: {
            Piece p = next(true);
            Piece a = p, b = p;
            if (p.column >= 0) {
                a.path += '0';
                b.path += '1';
            }
            pending.push_back(b);
            pending.push_back(a);
            ok = case_tree(pending, n.a);
            break;
        }
        case Mat: {
            Piece p = next(true);
            if (p.column >= 0) guard.hits.push_back({p, n.a});
            ok = case_tree(pending, n.b);
            if (p.column >= 0) guard.hits.pop_back();
            pending.push_back(p);
            ok = ok && case_tree(pending, n.c);
            break;
        }
        case Efq:
            ok = true;
            break;
        case App:
            if (is_node(t)) {
                u32 v = nodes[n.b].a;
                pending.push_back(v < guard.tags.size() ? guard.tags[guard.tags.size() - 1 - v] : NO_PIECE);
                ok = case_tree(pending, n.a);
                break;
            }
            ok = live(true, t);
            break;
        default:
            ok = live(true, t);
    }
    guard.columns.resize(columns);
    return ok;
}

// Def.check, without the test for a fresh name (see check_book)
static void check_def(u32 def) {
    book_mode = defs[def].opaque ? Transparent : Plain;
    context.clear();
    lets = 0;
    guard.columns.clear();
    guard.tags.clear();
    guard.hits.clear();
    Term T = defs[def].type, v = defs[def].value;
    check(T, T1);
    check(v, T);
    need(nodes[v].free == 0, "a closed def");
    need(case_tree({}, v), "affine live code, calls that descend");
}

// Parser
// ======

// Reads one definition. A Ref holds the id of its name until check_book knows
// which definition that is.
struct Parser {
    const char *at, *end;
    vector<u32> bound;

    [[noreturn]] void fail(const string& want) {
        throw Refused{"parse error: expected " + want + " at '" + string(at, std::min<size_t>(end - at, 30)) + "'"};
    }
    void skip() {
        while (at < end) {
            if (*at == '#') while (at < end && *at != '\n') at++;
            else if (*at == ' ' || *at == '\n' || *at == '\t' || *at == '\r') at++;
            else return;
        }
    }
    bool sees(const char* w) {
        skip();
        size_t n = strlen(w);
        return size_t(end - at) >= n && memcmp(at, w, n) == 0;
    }
    bool take(const char* w) {
        if (!sees(w)) return false;
        at += strlen(w);
        return true;
    }
    void eat(const char* w) {
        if (!take(w)) fail(w);
    }
    u32 name() {
        skip();
        const char* start = at;
        auto letter = [](char c) {
            return (c >= '0' && c <= '9') || (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || c == '_' || c == '.';
        };
        while (at < end && letter(*at)) at++;
        if (at == start) fail("a name");
        return name_id(string(start, at));
    }
    u32 label(bool key) {
        if (take("()")) return name_id("()");
        if (key) eat(".");
        return name();
    }
    u8 quantity() { return take("-") ? 0 : take("+") ? 2 : 1; }

    Term under(std::initializer_list<u32> ks) {
        for (u32 k : ks) bound.push_back(k);
        Term t = term();
        bound.resize(bound.size() - ks.size());
        return t;
    }

    Term term() {
        skip();
        if (sees("∀") || sees("Σ")) {
            Tag tag = take("∀") ? All : (eat("Σ"), Sig);
            u8 q = quantity();
            u32 k = name();
            eat(":");
            Term A = term();
            eat("->");
            return make(tag, q, A, under({k}));
        }
        if (take("λ")) {
            if (take("{")) return match();
            u8 q = quantity();
            u32 k = name();
            eat("=>");
            return make(Lam, q, under({k}));
        }
        if (take("{")) {
            if (take("==")) {
                eat("}");
                return make(Rfl);
            }
            Term a = term();
            if (take("==")) {
                Term b = term();
                eat(":");
                Term T = term();
                eat("}");
                return make(Eql, 0, a, b, T);
            }
            eat(":");
            Term T = term();
            eat("}");
            return make(Ann, 0, a, T);
        }
        if (take("*")) {
            if (take("(")) {
                Term q = term();
                eat(")");
                return make(Typ, 0, q);
            }
            if (take("2")) return T2;
            eat("1");
            return T1;
        }
        if (take("!")) {
            u8 q = quantity();
            u32 k = name();
            eat("=");
            Term v = term();
            eat(";");
            return make(Let, q, v, under({k}));
        }
        if (take("(")) return take(")") ? make(Lab, 0, name_id("()")) : tuple(true);
        if (take("<")) {
            vector<u32> ks;
            while (!take(">")) {
                u32 k = label(false);
                if (has(ks, k)) fail("a fresh label");
                ks.push_back(k);
                take(",");
            }
            return make_enum(ks);
        }
        if (sees(".")) return make(Lab, 0, label(true));
        if (take("%")) {
            Term e = term();
            eat(":");
            u32 x = name();
            eat(",");
            u32 h = name();
            eat("=>");
            Term P = under({x, h});
            eat(";");
            return make(Rwt, 0, e, P, term());
        }
        u32 k = name();
        for (size_t i = bound.size(); i-- > 0;) if (bound[i] == k) return make(Var, 0, bound.size() - 1 - i);
        return make(Ref, 0, k);
    }

    Term match() {
        if (take("}")) return make(Efq);
        if (take("(,)")) {
            eat(":");
            Term h = term();
            eat("}");
            return make(Prj, 0, h);
        }
        u32 k = label(true);
        eat(":");
        Term h = term();
        eat(";");
        Term m = term();
        eat("}");
        return make(Mat, 0, k, h, m);
    }

    // The rest of a parenthesis (top), or of a tuple after a ","
    Term tuple(bool top) {
        u8 q = quantity();
        Term a = term();
        if (take(",")) {
            Term b = tuple(false);
            return make(Tup, q, a, b);
        }
        if (q != 1) fail("a pair after a quantity mark");
        if (!top) {
            eat(")");
            return a;
        }
        if (take("<&>")) {
            Term b = term();
            eat(")");
            return make(Min, 0, a, b);
        }
        while (!take(")")) {
            u8 r = quantity();
            Term x = term();
            a = make(App, r, a, x);
        }
        return a;
    }
};

// Books
// =====

// The text of one definition, with the names it uses. Its meaning depends on
// what those names stand for.
struct Text { Def def; vector<u32> refs; };
static vector<Text> texts;
static std::unordered_map<string, u32> text_ids;

// Definitions that use each other, by their texts and by what all other names
// in them stand for. The value is the first one in defs.
static std::unordered_map<string, u32> groups;
static vector<bool> passed;  // by definition

// Replaces the names in Refs, or only lists them.
template <class F> static Term each_ref(Term t, std::unordered_map<Term, Term>& done, F f) {
    auto it = done.find(t);
    if (it != done.end()) return it->second;
    Node n = nodes[t];
    if (n.tag == Ref) n.a = f(n.a);
    else parts_of(n, [&](u32& part, u32) { part = each_ref(part, done, f); });
    return done[t] = make(n.tag, n.q, n.a, n.b, n.c);
}

// Def.parse for one paragraph. Bend leaves a blank line between definitions.
// Any other layout is refused here, and the official kernel then reads it.
static u32 read_text(const string& text) {
    auto it = text_ids.find(text);
    if (it != text_ids.end()) return it->second;
    Parser p{text.data(), text.data() + text.size(), {}};
    Text out;
    out.def.name = p.name();
    out.def.opaque = out.def.name == name_id("opaque") && !p.sees(":");
    if (out.def.opaque) out.def.name = p.name();
    p.eat(":");
    out.def.type = p.term();
    p.eat("=");
    out.def.value = p.term();
    p.skip();
    if (p.at != p.end) p.fail("one definition in each paragraph");
    std::unordered_map<Term, Term> done;
    auto list = [&](u32 name) { out.refs.push_back(name); return name; };
    each_ref(out.def.type, done, list);
    each_ref(out.def.value, done, list);
    std::sort(out.refs.begin(), out.refs.end());
    out.refs.erase(std::unique(out.refs.begin(), out.refs.end()), out.refs.end());
    texts.push_back(out);
    return text_ids[text] = texts.size() - 1;
}

struct Counts { int all = 0, fresh = 0; };

// Book.check. Definitions may name later ones in their types, so take them in
// groups that use each other, after everything else that the group uses.
static void check_book(const string& book, string& where, Counts& counts) {
    vector<u32> ids;                          // texts in the book's order
    std::unordered_map<u32, u32> position;    // by name
    where = "the text";
    for (size_t at = 0; at < book.size();) {
        size_t stop = std::min(book.find("\n\n", at), book.size());
        string text = book.substr(at, stop - at);
        at = stop + 2;
        if (text.find_first_not_of(" \n\t\r") == string::npos) continue;
        ids.push_back(read_text(text));
        const Def& def = texts[ids.back()].def;
        where = names[def.name];
        need(position.emplace(def.name, ids.size() - 1).second, "a fresh name");
    }
    u32 n = counts.all = ids.size();
    vector<vector<u32>> uses(n);  // positions, in the order of refs
    for (u32 i = 0; i < n; i++) {
        where = names[texts[ids[i]].def.name];
        for (u32 name : texts[ids[i]].refs) {
            auto it = position.find(name);
            need(it != position.end(), "a known def");
            uses[i].push_back(it->second);
        }
    }

    vector<u32> place(n);  // of each position in defs
    vector<bool> checked(n, false);
    // The kernel goes through the book in order and names the first failure.
    auto in_order = [&](u32 i, Refused& e) {
        if (std::find(checked.begin(), checked.begin() + i, false) != checked.begin() + i) e.why += ", and an earlier def is open";
        return e;
    };
    auto check_group = [&](vector<u32> group) {
        std::sort(group.begin(), group.end());
        std::unordered_map<u32, u32> inside;
        for (u32 i : group) inside.emplace(i, inside.size());
        string key;
        auto add = [&](u32 x) { key.append((const char*)&x, sizeof x); };
        for (u32 i : group) {
            add(ids[i]);
            for (u32 j : uses[i]) {
                auto it = inside.find(j);
                add(it != inside.end() ? 0 : j < i ? 1 : 2);
                add(it != inside.end() ? it->second : place[j]);
            }
        }
        auto [known, fresh] = groups.emplace(key, defs.size());
        u32 first = known->second;
        for (u32 i : group) place[i] = first + inside[i];
        if (!fresh) {
            for (u32 i : group) {
                where = names[texts[ids[i]].def.name];
                need(passed[place[i]], "a def that passed before");
                checked[i] = true;
            }
            return;
        }
        for (u32 i : group) {
            const Text text = texts[ids[i]];
            std::unordered_map<u32, u32> meaning;
            for (size_t r = 0; r < text.refs.size(); r++) meaning[text.refs[r]] = place[uses[i][r]];
            std::unordered_map<Term, Term> done;
            auto look = [&](u32 name) { return meaning.at(name); };
            Def def = text.def;
            def.type = each_ref(def.type, done, look);
            def.value = each_ref(def.value, done, look);
            defs.push_back(def);
            passed.push_back(false);
        }
        for (u32 i : group) {
            where = names[texts[ids[i]].def.name];
            guard.self = place[i];
            guard.group = first;
            guard.later.clear();
            for (u32 j : uses[i]) if (j > i && !inside.count(j)) guard.later.insert(place[j]);
            try {
                check_def(place[i]);
            } catch (Refused& e) {
                throw in_order(i, e);
            }
            passed[place[i]] = checked[i] = true;
            counts.fresh++;
        }
    };

    // Tarjan's strongly connected components
    vector<u32> index(n, 0), low(n), stack;
    vector<bool> open(n, false);
    u32 count = 0;
    std::function<void(u32)> visit = [&](u32 i) {
        index[i] = low[i] = ++count;
        stack.push_back(i);
        open[i] = true;
        for (u32 j : uses[i]) {
            if (!index[j]) {
                visit(j);
                low[i] = std::min(low[i], low[j]);
            } else if (open[j]) {
                low[i] = std::min(low[i], index[j]);
            }
        }
        if (low[i] != index[i]) return;
        vector<u32> group;
        do {
            group.push_back(stack.back());
            open[stack.back()] = false;
            stack.pop_back();
        } while (group.back() != i);
        check_group(group);
    };
    for (u32 i = 0; i < n; i++) if (!index[i]) visit(i);
}

static void forget_results() {
    for (auto* memo : {weak_heads, values, same})
        for (int mode = 0; mode < 3; mode++)
            for (int closed = 0; closed < 2; closed++) memo[mode][closed].clear();
}

// Keeps only the terms of known definitions. Parts have lower numbers than the
// terms that hold them, and that stays so.
static void collect() {
    vector<Term> to(nodes.size(), 0);
    vector<Term*> roots{&Q0, &Q1, &Q2, &QS, &T1, &T2};
    for (Text& text : texts) roots.insert(roots.end(), {&text.def.type, &text.def.value});
    for (Def& def : defs) roots.insert(roots.end(), {&def.type, &def.value});
    for (Term* t : roots) to[*t] = 1;
    for (Term t = nodes.size() - 1; t > 0; t--) if (to[t]) parts_of(nodes[t], [&](u32& part, u32) { to[part] = 1; });
    Term next = 1;
    for (Term t = 1; t < nodes.size(); t++) {
        if (!to[t]) continue;
        parts_of(nodes[t], [&](u32& part, u32) { part = to[part]; });
        nodes[next] = nodes[t];
        to[t] = next++;
    }
    nodes.resize(next);
    for (Term* t : roots) *t = to[*t];
    rebuild_slots(slots.size());
    forget_results();
}

static void start() {
    nodes.assign(1, Node{});
    slots.assign(1 << 22, 0);
    names.clear(), name_ids.clear(), enums.clear(), enum_ids.clear();
    texts.clear(), text_ids.clear(), groups.clear(), defs.clear(), passed.clear();
    forget_results();
    constants();
}

static bool read_file(const string& path, string& out) {
    FILE* file = fopen(path.c_str(), "rb");
    if (!file) return false;
    char part[1 << 16];
    out.clear();
    while (size_t n = fread(part, 1, sizeof part, file)) out.append(part, n);
    bool ok = !ferror(file);
    fclose(file);
    return ok;
}

// The kernel reads nothing else.
static bool is_utf8(const string& text) {
    static const u32 least[] = {0, 0x80, 0x800, 0x10000};
    for (size_t at = 0; at < text.size();) {
        u8 first = text[at++];
        int more = first < 0x80 ? 0 : first >> 5 == 6 ? 1 : first >> 4 == 14 ? 2 : first >> 3 == 30 ? 3 : -1;
        if (more < 0) return false;
        u32 code = more ? first & (0x3f >> more) : first;
        for (int i = 0; i < more; i++) {
            if (at == text.size() || (u8(text[at]) & 0xc0) != 0x80) return false;
            code = code << 6 | (u8(text[at++]) & 0x3f);
        }
        if (code < least[more] || code > 0x10ffff || code >> 11 == 27) return false;
    }
    return true;
}

static string judge(const string& path, Counts& counts) {
    string book, where;
    if (!read_file(path, book)) return "unsure cannot read the book";
    if (!is_utf8(book)) return "unsure not a text";
    try {
        check_book(book, where, counts);
        if (counts.all == 0) return "unsure an empty book";
        return "ok";
    } catch (Refused& e) {
        return "no In " + where + ": expected " + e.why;
    } catch (Unsure& e) {
        start();
        return "unsure " + e.why;
    } catch (std::bad_alloc&) {
        start();
        return "unsure no memory";
    }
}

// Between books. The nodes and results of one large book take some gigabytes.
static void tidy() {
    if (nodes.size() > 16000000) collect();
    if (nodes.size() > 12000000) start();
}

static int serve(const char* path, int idle) {
    int door = socket(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0);
    sockaddr_un at{};
    at.sun_family = AF_UNIX;
    if (door < 0 || strlen(path) >= sizeof at.sun_path) return 2;
    strcpy(at.sun_path, path);
    if (bind(door, (sockaddr*)&at, sizeof at) || listen(door, 64)) return 2;
    pollfd wait{door, POLLIN, 0};
    while (poll(&wait, 1, idle * 1000) > 0) {
        int caller = accept4(door, nullptr, nullptr, SOCK_CLOEXEC);
        if (caller < 0) continue;
        string line;
        char part[4096];
        ssize_t n;
        while (line.find('\n') == string::npos && (n = read(caller, part, sizeof part)) > 0) line.append(part, n);
        if (line.find('\n') != string::npos) {
            Counts counts;
            string answer = judge(line.substr(0, line.find('\n')), counts);
            for (char& c : answer) if (c == '\n') c = ' ';
            answer += '\n';
            if (send(caller, answer.data(), answer.size(), MSG_NOSIGNAL) < 0) perror("send");
        }
        close(caller);
        tidy();
    }
    return 0;
}

static int run(int argc, char** argv) {
    start();
    if (argc == 4 && !strcmp(argv[1], "--server")) return serve(argv[2], atoi(argv[3]));
    int bad = 0;
    for (int i = 1; i < argc; i++) {
        Counts counts;
        string answer = judge(argv[i], counts);
        bad |= answer != "ok";
        printf("%s %s (%d definitions, %d new, %zu terms)\n", argv[i], answer.c_str(), counts.all, counts.fresh, nodes.size());
        fflush(stdout);
        tidy();
    }
    return bad;
}

// Terms are deep, so run on a large stack. Pages are only used when touched.
struct Call { int argc; char** argv; int result; };

int main(int argc, char** argv) {
    Call call{argc, argv, 2};
    size_t size = size_t(4) << 30;
    void* stack = mmap(nullptr, size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    pthread_attr_t attr;
    pthread_t thread;
    if (stack == MAP_FAILED || pthread_attr_init(&attr) || mprotect(stack, 4096, PROT_NONE)
        || pthread_attr_setstack(&attr, stack, size)
        || pthread_create(&thread, &attr, [](void* p) -> void* {
               Call* c = (Call*)p;
               c->result = run(c->argc, c->argv);
               return nullptr;
           }, &call)) {
        fprintf(stderr, "cannot start with a large stack\n");
        return 2;
    }
    pthread_join(thread, nullptr);
    return call.result;
}
