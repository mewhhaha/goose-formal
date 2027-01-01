"""Check the order, failures and isolation of forked proof workers."""

import os
from pathlib import Path
import sys
import threading
import time
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import workers


class Workers(unittest.TestCase):
    def test_results_keep_their_order_and_use_processes(self):
        # A local function and its inputs can't be pickled, only inherited.
        lock = threading.Lock()
        found = list(workers.ordered(lambda item: (item[0] ** 2, os.getpid()), ((i, lock) for i in range(20)), 3))
        self.assertEqual([value for value, _ in found], [i ** 2 for i in range(20)])
        self.assertNotIn(os.getpid(), {pid for _, pid in found})

    def test_one_worker_reaches_every_item(self):
        for cost in (lambda item: 0, lambda item: item % 2):
            self.assertEqual(list(workers.ordered(str, range(5), 1, cost=cost)), list("01234"))

    def test_expensive_items_start_early(self):
        for shared in (False, True):
            clock = time.monotonic
            found = list(workers.ordered(lambda item: (item, clock()), [0, 3, 0, 5, 0, 0], 2, shared=shared, cost=lambda item: item))
            self.assertEqual([item for item, _ in found], [0, 3, 0, 5, 0, 0])
            started = [item for item, _ in sorted(found, key=lambda pair: pair[1])]
            self.assertIn(5, started[:2])

    def test_a_failure_reaches_the_caller(self):
        def fail(item):
            if item == 3:
                raise ValueError("wrong proof")
            return item

        found = []
        with self.assertRaisesRegex(ValueError, "wrong proof"):
            for item in workers.ordered(fail, range(100), 2):
                found.append(item)
        self.assertEqual(found, [0, 1, 2])

    def test_a_killed_worker_is_a_failure(self):
        with self.assertRaises(Exception):
            list(workers.ordered(lambda item: os.kill(os.getpid(), 9), range(3), 2))

    def test_shared_state_stays_in_this_process(self):
        seen = []
        list(workers.ordered(seen.append, range(5), 2, shared=True))
        self.assertEqual(sorted(seen), list(range(5)))

    def test_no_fork_beside_another_thread(self):
        stop = threading.Event()
        other = threading.Thread(target=stop.wait)
        other.start()
        try:
            self.assertEqual(set(workers.ordered(lambda item: os.getpid(), range(3), 2)), {os.getpid()})
        finally:
            stop.set()
            other.join()

    def test_every_failure_is_named(self):
        def odd(item):
            if item % 2:
                raise ValueError(f"wrong proof {item}")
            return item

        for jobs in (1, 2):
            for last, message in [(4, "2 failures\nwrong proof 1\nwrong proof 3"), (2, "wrong proof 1")]:
                found = []
                with self.assertRaises(ValueError) as caught:
                    run = workers.attempt(odd, ValueError)
                    outcomes = map(run, range(last)) if jobs == 1 else workers.ordered(run, range(last), jobs)
                    for item in workers.settled(outcomes, ValueError):
                        found.append(item)
                self.assertEqual(found, list(range(0, last, 2)))
                self.assertEqual(str(caught.exception), message)

    def test_an_unexpected_error_still_stops(self):
        def broken(item):
            raise KeyError("not a rejection")

        with self.assertRaises(KeyError):
            list(workers.settled(workers.ordered(workers.attempt(broken, ValueError), range(3), 2), ValueError))


if __name__ == "__main__":
    unittest.main()
