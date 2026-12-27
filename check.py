"""Check the paper's source index. This does not run the Lean kernel."""
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parent
library = root / "lean"
decls = {}
for file in sorted(library.glob("*/*.lean")):
    text = re.sub(r"/-.*?-/", "", file.read_text(), flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b", text):
        sys.exit(f"Check unexpected token in {file.name}")
    decls[file] = {name.split(".")[-1] for name in re.findall(
        r"\b(?:theorem|lemma|def|abbrev|structure|inductive)\s+([\w'.]+)", text)}

checked = 0
errors = []
for line_no, line in enumerate((root / "claims.md").read_text().splitlines(), 1):
    if not line.startswith("|") or "`" not in line:
        continue
    _, _, statements, files, _ = line.split("|")
    names = re.findall(r"`([^`]+)`", statements)
    if not names:
        continue
    paths = []
    if names[0].startswith("Half/"):
        module, names[0] = names[0].split(": ")
        paths = [library / (module + ".lean")]
    if files.strip():
        for module in files.strip().split(", "):
            matches = sorted((library / "Noise").glob(module + ".lean"))
            if not matches:
                errors.append(f"claims.md line {line_no}: no module {module}")
            paths.extend(matches)
    for name in names:
        if not any(name.split(".")[-1] in decls[p] for p in paths):
            errors.append(f"claims.md line {line_no}: cannot find {name} in {files.strip()}")
        checked += 1
if errors or checked == 0:
    sys.exit("\n".join(errors) or "Empty source index")
print(f"Found {checked} declaration names in the cited modules (last component only).")
