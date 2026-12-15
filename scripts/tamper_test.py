#!/usr/bin/env python3
"""
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Live negative tamper test for `01_Ellenberg_Gijswijt_AllPrimes_Lean4`:
Verifies that the active Lean 4.35.0 kernel REJECTS (non-zero exit code):
  1. A deliberately false statement (`capF3_1.length = 3`).
  2. A deliberately false cap-set bound (`mCount 3 3 2 = 7`).
  3. A deliberately false primality claim (`IsPrime 4` via `decide`).
"""

from __future__ import annotations

import os
import pathlib
import subprocess
import sys
import tempfile


def run_negative_case(root: pathlib.Path, name: str, lean_code: str) -> None:
    env = os.environ.copy()
    elan_bin = r"C:\Users\Alexa\.elan\bin"
    env["PATH"] = elan_bin + os.pathsep + env.get("PATH", "")
    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".lean", dir=str(root), delete=False, encoding="utf-8"
    ) as fh:
        fh.write(lean_code)
        tmp_path = pathlib.Path(fh.name)
    try:
        lake_exe = r"C:\Users\Alexa\.elan\bin\lake.exe" if os.name == "nt" else "lake"
        res = subprocess.run(
            [lake_exe, "env", "lean", str(tmp_path)],
            cwd=str(root),
            env=env,
            capture_output=True,
            text=True,
            timeout=60,
        )
        assert res.returncode != 0, f"TAMPER TEST FAILED: kernel accepted invalid file '{name}'!"
        print(f"[PASS] Kernel rejected tampered test '{name}' (exit={res.returncode})")
    finally:
        if tmp_path.exists():
            tmp_path.unlink()


def main() -> int:
    root = pathlib.Path(__file__).resolve().parent.parent
    run_negative_case(
        root,
        "false_cap_length",
        "import EllenbergGijswijt\ntheorem bad : EllenbergGijswijt.capF3_1.length = 3 := by decide\n",
    )
    run_negative_case(
        root,
        "false_mCount",
        "import EllenbergGijswijt\ntheorem bad : EllenbergGijswijt.mCount 3 3 2 = 7 := by decide\n",
    )
    run_negative_case(
        root,
        "false_prime_4",
        "import EllenbergGijswijt\ntheorem bad : EllenbergGijswijt.checkPrime 4 = true := by decide\n",
    )
    print("ALL 3 NEGATIVE TAMPER TESTS REJECTED AS REQUIRED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
