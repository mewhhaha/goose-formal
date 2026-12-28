# Gooxedo

Gooxedo verifies [Goose](https://github.com/aardappel/goose) functions
and the WebAssembly they compile to. You write a **law** in Bend describing
what a function should return. Gooxedo searches for a proof that the
function returns that answer for every allowed input. A separate checker,
BendTT, validates the proof.

## Prove which days are weekdays

The [calendar example](examples/calendar/calendar.goose) numbers the days
from Monday (1) to Sunday (7).

```go
export fn weekday(day: u8) -> bool {
    return day >= 1 && day <= 5;
}
```

The [law](examples/calendar/weekday.bend) says the result must be true
exactly when `1 ≤ day < 6`. That covers all 256 possible byte values,
including invalid days like 0 and 255.

On Linux, install [goosew v2026.6-2](https://github.com/mewhhaha/goose-to-wasm/releases/tag/v2026.6-2),
[Bend 2.0.41](https://github.com/bendlang/bend/releases/tag/v2.0.41),
Python 3.10+, Make and Clang. Put `bend` and `goosew` on your `PATH`.
If you have multiple compilers, set `GOOSEW` to the pinned executable.
Bend builds the BendTT checker with Lean 4.34.0 on first use.

Run the check from the repository root.

```sh
./gooxedo verify examples/calendar/calendar.goose weekday examples/calendar/weekday.bend --wasm -O2
```

With `--wasm -O2`, the proof also covers the optimized Wasm32 function.
A successful run prints `ALL PROOFS CHECK  weekday  monday_to_friday`
and ends with the path to a **receipt** recording the inputs, assumptions
and checks. Pass that path to `./gooxedo replay` to rebuild the example
and check the proof again.

Try [changing the law](examples/calendar/README.md#try-a-false-law) to
`1 ≤ day < 7`. Gooxedo reports the counterexample `day = 6n` because the
new law includes Saturday.

## How much of the compiler is verified?

Gooxedo also checks functions in [goose-to-wasm](https://github.com/mewhhaha/goose-to-wasm),
a compiler written in Goose. In the
[recorded replay](docs/manifest.md#reverse-lifetime-marks) at compiler
commit `2ac9298`, **402 of 2,803 functions (14.34%)** passed both source
and Wasm checks. Of those, 200 require callers to satisfy preconditions.
<<<<<<< HEAD
The [current plan](examples/compiler.json) lists 755 functions (26.9%).
For [57 more functions](examples/agreed.json), the plan asks for a proof that
||||||| 5d50985f
The [current plan](examples/compiler.json) lists 755 functions (26.9%).
For [57 more functions](examples/agreed.json), the plan asks for a proof that
=======
The [current plan](examples/compiler.json) lists 758 functions (27.0%).
For [57 more functions](examples/agreed.json), the plan asks for a proof that
>>>>>>> origin/main
the code gives every answer that the source reaches within its loop limits.
These proofs leave open when the source gives an answer. The theorems about
[12 others](examples/reported.json) also say nothing about inputs that make
the compiler report an error.
The checks of each change prove those that it can affect.
The full compiler remains unverified.

## Explore further

- [User guide](GUIDE.md) covers automatic proofs, loops, byte readers and module checks.
- [Contract guide](docs/contracts.md) shows how to specify valid inputs, results and effects.
- [Scope](GUIDE.md#scope) and [trust assumptions](docs/trust.md) explain the limits of a proof.
- [Compiler checks](GUIDE.md#verify-parts-of-the-compiler) and [open work](CONTINUE.MD) show how to reproduce and extend the coverage report.

## License

Gooxedo is licensed under the [MIT License](LICENSE).
