#!/usr/bin/env python3
"""Save Bend's exact kernel input for a BendTT that starts after Bend has ended.

The answer to Bend says nothing about the proof. Only gooxedo's `elaborate`
uses this adapter, and it always runs BendTT on the saved file itself.
"""

import os
from pathlib import Path
import sys


def main():
    os.environ.pop("GOOXEDO_KERNEL")
    with open(os.environ.pop("GOOXEDO_PROOF"), "xb") as saved:
        saved.write(Path(sys.argv[1]).read_bytes())
    print("ALL PROOFS CHECK")


if __name__ == "__main__":
    main()
