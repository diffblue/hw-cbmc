"""Runs the examples and compares their output with <example>.expected.

Usage: python3 run_examples.py [--update]
"""

import subprocess
import sys
from pathlib import Path

here = Path(__file__).parent
update = "--update" in sys.argv
failed = False

for script in sorted(here.glob("*.py")):
    if script.name == Path(__file__).name:
        continue

    expected_file = script.with_suffix(".expected")
    env = {"PYTHONPATH": str(here.parent), "PATH": "/usr/bin:/bin"}
    run = subprocess.run(
        [sys.executable, str(script)],
        capture_output=True,
        text=True,
        env=env,
    )

    if run.returncode != 0:
        print(f"FAIL {script.name}: exit code {run.returncode}\n{run.stderr}")
        failed = True
    elif update:
        expected_file.write_text(run.stdout)
        print(f"updated {expected_file.name}")
    elif run.stdout != expected_file.read_text():
        print(f"FAIL {script.name}: output differs from {expected_file.name}")
        print(run.stdout)
        failed = True
    else:
        print(f"PASS {script.name}")

sys.exit(1 if failed else 0)
