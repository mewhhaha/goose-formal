"""Check the order, failures and isolation of forked proof workers."""

import os
from pathlib import Path
import sys
import threading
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


if __name__ == "__main__":
    unittest.main()
