"""Run Bend on a long instruction literal with room for its parser stack."""

import os
from pathlib import Path
import sys


def command(bend, folder, env):
    # The kernel still checks a single equality for the entire byte list.
    # Splitting its reduction into lemmas does not shorten that literal.
    option = "BUN_JSC_maxPerThreadStackUsage"
    if option not in env:
        target = folder / "Target.bend"
        text = target.read_text() if target.is_file() else ""
        # The proofs for W.run_placed follow long paths in one term.
        if "_part0(last: W.Code)" in text or "W.run_placed(" in text:
            return [sys.executable, str(Path(__file__).resolve()), str(bend)]
        env[option] = str(7 * 1024 * 1024)
    return [bend]


if __name__ == "__main__":
    # Adjust the soft limit only in the child about to exec Bend. Avoid
    # preexec_fn, which can deadlock during a multi-worker proof batch.
    import resource

    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    room = 80 * 1024 * 1024
    if hard != resource.RLIM_INFINITY:
        room = min(room, hard)
    if soft != resource.RLIM_INFINITY and soft < room:
        resource.setrlimit(resource.RLIMIT_STACK, (room, hard))
    if room > 2 * 1024 * 1024:
        os.environ["BUN_JSC_maxPerThreadStackUsage"] = str(room - 2 * 1024 * 1024)
    os.execvp(sys.argv[1], sys.argv[1:])
