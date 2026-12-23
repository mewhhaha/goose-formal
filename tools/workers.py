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
