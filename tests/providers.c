// Include the actual single-unit compiler so private providers remain callable.
// Run only in a fresh working directory via tools/bootstrap.py.
#define main goose_compiler_main
#include "compiler.c"
#undef main
#include <assert.h>
#include <stdatomic.h>

enum { ITEMS = 1031, WORKERS = 4 };
static atomic_int visits[ITEMS];
static atomic_int rounds[WORKERS];

static void range_job(int64_t base, const void *packet, int64_t start, int64_t end) {
    assert(packet == visits && start >= 0 && start < end && end <= ITEMS);
    for (int64_t i = start; i < end; i++) atomic_fetch_add(&visits[i], 1);
}

static void synchronized_job(int64_t base, const void *packet, int64_t id, int64_t count) {
    assert(packet == rounds && count == WORKERS && id >= 0 && id < count);
    for (int r = 1; r <= 64; r++) {
        atomic_store(&rounds[id], r);
        g_cpool_barrier();
        for (int k = 0; k < count; k++) assert(atomic_load(&rounds[k]) == r);
        g_cpool_barrier();
    }
}

static void scheduling(void) {
    int64_t jobs = g_cpool_default_jobs();
    assert(jobs >= 1 && jobs <= 8);
    assert(!g_cpool_run(1, ITEMS, g_global_regions, range_job, visits));
    assert(!g_cpool_run(WORKERS, 0, g_global_regions, range_job, visits));
    for (int k = 0; k < 8; k++) {
        assert(g_cpool_run(WORKERS, ITEMS, g_global_regions, range_job, visits));
        for (int i = 0; i < ITEMS; i++) assert(atomic_exchange(&visits[i], 0) == 1);
    }
    assert(g_cpool_run_spmd(WORKERS, WORKERS, g_global_regions, synchronized_job, rounds));
    for (int i = 0; i < WORKERS; i++) assert(atomic_load(&rounds[i]) == 64);
}

static void growth(void) {
    GArray data = g_array(g_global_regions);
    const int sizes[] = {7, 8193, 65537, 3};
    for (int pass = 0; pass < 4; pass++) {
        int64_t old = data.len;
        g_cpool_grow_array(g_ref(&data), 1, sizes[pass]);
        assert(data.len == (sizes[pass] > old ? sizes[pass] : old));
        for (int64_t i = 0; i < old; i++) assert(data.data[i] == (unsigned char)(13 * i + 5));
        for (int64_t i = old; i < data.len; i++) data.data[i] = (unsigned char)(13 * i + 5);
    }
}

static void files(void) {
    unsigned char name[] = "provider-test.bin";
    unsigned char bytes[] = {9, 0, 0xff, 13, 10};
    GSlice path = {g_ref(name), sizeof(name)-1};
    GSlice payload = {g_ref(bytes), sizeof(bytes)};
    GArray range = g_array(g_global_regions + 1);
    GArray whole = g_array(g_global_regions + 2);
    assert(!g_os_file_exists(path));
    assert(!g_os_read_file(path, g_ref(&whole)));
    assert(g_os_read_file_range(path, 0, 8, g_ref(&range)) == -1);
    assert(g_os_write_file(path, payload) && g_os_append_file(path, payload));
    assert(g_os_read_file_range(path, -1, 8, g_ref(&range)) == -1);
    assert(range.len == 0);
    assert(g_os_read_file_range(path, 7, 8, g_ref(&range)) == 3);
    assert(range.len == 3 && !memcmp(range.data, bytes + 2, 3));
    assert(g_os_read_file(path, g_ref(&whole)));
    assert(whole.len == 10 && !memcmp(whole.data, bytes, 5) && !memcmp(whole.data+5, bytes, 5));
    assert(g_os_remove_file(path) && !g_os_file_exists(path));
}

int main(int argc, char **argv) {
    g_raise_main_stack();
    g_argc = argc;
    g_argv = argv;
    g_in_goose = 1;
    g_initialize();
    growth();
    files();
    scheduling();
    g_in_goose = 0;
    puts("Native provider checks passed");
    return 0;
}
