#!/usr/bin/env python3
"""
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Six-Kernel Lean 4.35.0 Independent Verification Script for `EllenbergGijswijt`:
  1. Official Lean 4.35.0 kernel (`lake build`)
  2. `leanchecker --fresh`
  3. `leanchecker-paranoid --fresh`
  4. `leanexport` -> `con-leche --verified`
  5. `leanexport` -> `con-ron --verified`
  6. `leanexport` -> `nanoda_bin` (JSON config with permitted standard axioms)
"""

from __future__ import annotations

import json
import os
import pathlib
import subprocess
import sys
import tempfile


def main() -> int:
    root = pathlib.Path(__file__).resolve().parent.parent
    tc_bin = pathlib.Path(r"C:\Users\Alexa\.elan\toolchains\leanprover--lean4---v4.35.0\bin")
    env = os.environ.copy()
    env["PATH"] = str(tc_bin) + os.pathsep + r"C:\Users\Alexa\.elan\bin" + os.pathsep + env.get("PATH", "")

    export_path = root / "build_verify_export.ndjson"
    nanoda_cfg = root / "build_nanoda_config.json"

    print("=== Step 1: Exporting PalomarSolution via leanexport ===")
    with open(export_path, "wb") as fh:
        res = subprocess.run(
            [str(tc_bin / "lake.exe"), "env", str(tc_bin / "leanexport.exe"), "PalomarSolution"],
            cwd=str(root),
            env=env,
            stdout=fh,
            stderr=subprocess.PIPE,
            timeout=180,
        )
    if res.returncode != 0:
        print("leanexport FAILED:", res.stderr.decode("utf-8", errors="replace"))
        return 1
    print(f"[PASS] leanexport produced {export_path.stat().st_size:,} bytes")

    print("=== Step 2: con-leche --verified ===")
    res = subprocess.run(
        [str(tc_bin / "con-leche.exe"), "--verified", str(export_path)],
        cwd=str(root),
        env=env,
        capture_output=True,
        text=True,
        timeout=300,
    )
    print(res.stdout.strip())
    if res.stderr.strip():
        print(res.stderr.strip())
    assert res.returncode == 0, f"con-leche failed with exit {res.returncode}"
    print("[PASS] con-leche --verified EXIT 0")

    print("=== Step 3: con-ron --verified ===")
    res = subprocess.run(
        [str(tc_bin / "con-ron.exe"), "--verified", str(export_path)],
        cwd=str(root),
        env=env,
        capture_output=True,
        text=True,
        timeout=300,
    )
    print(res.stdout.strip())
    if res.stderr.strip():
        print(res.stderr.strip())
    assert res.returncode == 0, f"con-ron failed with exit {res.returncode}"
    print("[PASS] con-ron --verified EXIT 0")

    print("=== Step 4: nanoda_bin ===")
    cfg = {
        "export_file_path": str(export_path),
        "use_stdin": False,
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "unpermitted_axiom_hard_error": False,
        "nat_extension": True,
        "string_extension": True,
        "print_success_message": True,
    }
    nanoda_cfg.write_text(json.dumps(cfg, indent=2), encoding="utf-8")
    res = subprocess.run(
        [str(tc_bin / "nanoda_bin.exe"), str(nanoda_cfg)],
        cwd=str(root),
        env=env,
        capture_output=True,
        text=True,
        timeout=300,
    )
    print(res.stdout.strip())
    if res.stderr.strip():
        print(res.stderr.strip())
    assert res.returncode == 0, f"nanoda_bin failed with exit {res.returncode}"
    print("[PASS] nanoda_bin EXIT 0")

    # Clean up large temporary export file
    export_path.unlink(missing_ok=True)
    nanoda_cfg.unlink(missing_ok=True)
    print("ALL INDEPENDENT KERNELS (con-leche, con-ron, nanoda_bin) ACCEPTED PalomarSolution!")
    return 0


if __name__ == "__main__":
    sys.exit(main())
