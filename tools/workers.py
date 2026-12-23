"""Run independent jobs in forked workers that inherit their inputs."""

from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
import multiprocessing
import sys
import threading


def _inherit(*job):
    global _job
    _job = job


def _run(index):
    fn, items = _job
    try:
        return fn(items[index])
    finally:
        sys.stdout.flush()


def ordered(fn, items, jobs, *, shared=False):
    """Yield fn's results in order. Cancel the remaining jobs after a failure.

    Auditing a proof is mostly Python, which threads can't run in parallel.
    A worker sends back only its result, so jobs that share state use threads.
    Forking is also unsafe while another thread could hold a lock.
    """
    if shared or threading.active_count() > 1 or "fork" not in multiprocessing.get_all_start_methods():
        pool = ThreadPoolExecutor(max_workers=jobs)
    else:
        items = list(items)
        sys.stdout.flush()
        pool = ProcessPoolExecutor(jobs, multiprocessing.get_context("fork"), _inherit, (fn, items))
        fn, items = _run, range(len(items))
    try:
        yield from pool.map(fn, items)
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
