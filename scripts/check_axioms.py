"""Check the output of `lake env lean scripts/PrintAxioms.lean`.

Usage: python3 scripts/check_axioms.py scripts/PrintAxioms.lean axioms-output.txt

Fails unless every declaration printed by PrintAxioms.lean appears in the output and
depends at most on the standard axioms propext, Classical.choice and Quot.sound.
Writes a Markdown summary to standard output.
"""
import re
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

script, output = sys.argv[1], sys.argv[2]
wanted = re.findall(r"^#print axioms (\S+)", open(script, encoding="utf-8").read(), re.M)
text = open(output, encoding="utf-8").read()

found = {}
for name, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text, re.S):
    found[name] = {a.strip() for a in axioms.split(",") if a.strip()}
for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
    found[name] = set()

errors = []
for name in wanted:
    if name not in found:
        errors.append(f"{name}: no axiom report in the output")
    elif found[name] - ALLOWED:
        errors.append(f"{name}: depends on {sorted(found[name] - ALLOWED)}")
if re.search(r":\d+:\d+: error", text):
    errors.append("the Lean output contains an error message")

counts = {}
for name in wanted:
    key = ", ".join(sorted(found.get(name, set()))) or "(none)"
    counts[key] = counts.get(key, 0) + 1

print(f"### Axioms of the {len(wanted)} declarations in `scripts/PrintAxioms.lean`\n")
print("| Axioms | Declarations |\n|---|---|")
for key, n in sorted(counts.items()):
    print(f"| {key} | {n} |")
if errors:
    print("\n**Failed:**\n")
    for e in errors:
        print(f"- {e}")
    sys.exit(1)
print("\nEvery declaration depends at most on propext, Classical.choice and Quot.sound.")
