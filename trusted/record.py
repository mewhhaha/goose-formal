#!/usr/bin/env python3
"""Save Bend's exact kernel input, then run the selected BendTT on it."""

import os
from pathlib import Path
import sys


def main():
    kernel = os.environ.pop("GOOXEDO_KERNEL")
    output = os.environ.pop("GOOXEDO_PROOF")
    # Bend invokes this adapter once with its private, fully elaborated
    # input. A second invocation or an existing file must fail.
    with open(output, "xb") as saved:
        saved.write(Path(sys.argv[1]).read_bytes())
    os.environ["BENDTT"] = kernel
    os.execv(kernel, [kernel, output])


if __name__ == "__main__":
    main()
