"""Check Doppio's verdicts on the Arena's archived December 2026 inputs."""

import subprocess
import sys
import tarfile
import tempfile
from collections import Counter
from pathlib import Path


# This release declines these inputs. A correct acceptance or rejection also passes
# if a later release implements the missing feature.
KNOWN_DECLINES = {
    "bad/tutorial/047_inductBadNonSort2.ndjson",
    "bad/tutorial/140_falseFromUnsafe.ndjson",
    "bad/tutorial/141_falseFromPartial.ndjson",
    "good/other/level-index-out-of-order.ndjson",
    "good/other/sparse-name-index.ndjson",
    "good/tutorial/034_letTypeDep.ndjson",
    "good/tutorial/035_letRed.ndjson",
    "good/tutorial/107_proofIrrelevanceUnderBinder.ndjson",
}


def main(binary, archive):
    expected = {"good": 0, "bad": 1}
    counts = Counter()
    failures = []
    with tarfile.open(archive, "r:gz") as tests, tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "input.ndjson"
        for test in tests:
            if not test.isfile():
                continue
            group, _, name = test.name.partition("/")
            if group not in expected or not name.endswith(".ndjson"):
                raise ValueError(f"Unexpected Arena archive member: {test.name}")
            with tests.extractfile(test) as source:
                path.write_bytes(source.read())
            try:
                proc = subprocess.run([binary, path], capture_output=True, timeout=30)
            except subprocess.TimeoutExpired:
                failures.append(f"{test.name}: timed out")
                continue

            status = proc.returncode
            if status == expected[group]:
                counts["accepted" if status == 0 else "rejected"] += 1
            elif status == 2 and test.name in KNOWN_DECLINES:
                counts["declined"] += 1
            else:
                failures.append(f"{test.name}: expected exit {expected[group]}, got {status}")

    if not counts["accepted"] or not counts["rejected"]:
        failures.append("No successful coverage of both acceptance and rejection")
    print(f"{counts['accepted']} accepted, {counts['rejected']} rejected, "
          f"{counts['declined']} declined, {len(failures)} failures")
    if failures:
        sys.exit("\n".join(failures))


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(), Path(sys.argv[2]))
