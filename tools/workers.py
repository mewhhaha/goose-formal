"""Run independent jobs in forked workers that inherit their inputs."""

from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
import gc
import multiprocessing
import sys
import threading


def _inherit(*job):
    global _job
    _job = job
    # A collection visits every object, and a proof makes millions of them.
    # So collect after each job, and rarely before. The inherited objects stay
    # for good. Leaving them alone also keeps their memory shared.
    gc.freeze()
    gc.set_threshold(200_000, 20, 100)


def _run(index):
    fn, items = _job
    try:
        return fn(items[index])
    finally:
        sys.stdout.flush()
        gc.collect()


def ordered(fn, items, jobs, *, shared=False, cost=None):
    """Yield fn's results in order. Cancel the remaining jobs after a failure.

    With a `cost` for each item the expensive ones start early, but only one
    of them for each worker's round, since they often wait for each other.

    Auditing a proof is mostly Python, which threads can't run in parallel.
    A worker sends back only its result, so jobs that share state use threads.
    Forking is also unsafe while another thread could hold a lock.
    """
    items = list(items)
    order = list(range(len(items)))
    if cost:
        costly = [i for i in sorted(order, key=lambda i: cost(items[i]), reverse=True) if cost(items[i])]
        others = [i for i in order if not cost(items[i])]
        order = []
        while costly or others:
            order += costly[:1] + others[:max(1, jobs - 1)]
            del costly[:1], others[:max(1, jobs - 1)]
    if shared or threading.active_count() > 1 or "fork" not in multiprocessing.get_all_start_methods():
        pool = ThreadPoolExecutor(max_workers=jobs)
    else:
        sys.stdout.flush()
        # Each worker would keep a copy of a finished program tree.
        gc.collect()
        pool = ProcessPoolExecutor(jobs, multiprocessing.get_context("fork"), _inherit, (fn, items))
        fn, items = _run, range(len(items))
    try:
        running = {i: pool.submit(fn, items[i]) for i in order}
        for i in range(len(items)):
            yield running.pop(i).result()
    finally:
        pool.shutdown(wait=True, cancel_futures=True)


def attempt(fn, kind):
    """Return fn's failure beside its result, so that the other jobs still run."""
    def run(item):
        try:
            return fn(item), None
        except kind as error:
            return None, error
    return run


def settled(outcomes, kind):
    """Yield every result, then raise the failures of all jobs together."""
    failures = []
    for result, failure in outcomes:
        if failure is None:
            yield result
        else:
            failures.append(failure)
    if len(failures) == 1:
        raise failures[0]
    if failures:
        raise kind(f"{len(failures)} failures\n" + "\n".join(map(str, failures)))
