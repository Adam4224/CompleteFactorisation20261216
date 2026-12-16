"""Reconstruct the checked zero-free packs from the specified patched upstream checkout."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json
import re
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "scripts"))
from sources import header_imports

ENTRY = "DedekindZetaZeroFree.Nonvanishing.Mellin.Quantitative.DedekindZetaNonvanishing"
IMPORT = r"(?:(?:public|meta|private|all)\s+)*import\s+(?:all\s+)?[\w.]+"


def relative(name):
    if not re.fullmatch(r"[\w.]+", name) or ".." in name or name.startswith("."):
        raise ValueError(name)
    return Path(*name.split(".")).with_suffix(".lean")


def load_sources(checkout):
    manifest = json.loads((ROOT / "zerofree-436.json").read_bytes())
    pins = json.loads((ROOT / "modern-dependencies.json").read_bytes())
    if pins["sources"]["DedekindZetaZeroFree"][1] != manifest["commit"]:
        raise ValueError("Unexpected zero-free pin")
    groups = manifest["groups"]
    owner = {n: k for k, group in groups.items() for n in group}
    if sum(map(len, groups.values())) != len(owner) or owner.keys() & manifest["base"].keys():
        raise ValueError("Repeated source")
    original, patched = sha256(), sha256()
    texts, imports = {}, {}
    for n in sorted(set(owner) | set(manifest["base"])):
        rel = relative(n)
        root = checkout if (checkout / rel).is_file() else checkout / "vendor/class-field-theory/Lean4"
        text = (root / rel).read_text(encoding="utf-8-sig")
        original.update((n + "\0" + text + "\0").encode())
        deps = header_imports(text)
        lines = text.splitlines(True)
        for i, j, replacement in reversed(manifest["changes"].get(n, [])):
            lines[i:j] = [replacement]
        text = "".join(lines)
        patched.update((n + "\0" + text + "\0").encode())
        if deps != header_imports(text):
            raise ValueError(f"Changed imports in {n}")
        texts[n], imports[n] = text, deps
    if original.hexdigest() != manifest["sources"] or patched.hexdigest() != manifest["edited"]:
        raise ValueError("Pinned source tree or port differs from snapshot")
    seen, todo = set(), [ENTRY]
    while todo:
        n = todo.pop()
        if n in seen:
            continue
        seen.add(n)
        for dep in imports[n]:
            if dep in texts:
                todo.append(dep)
            elif dep.split(".")[0] in {"ClassFieldTheory", "GaloisCohomology", "ValuedFieldTheory",
                                        "ProCGroups", "DedekindZetaZeroFree"}:
                raise ValueError(f"Missing import {dep}")
    if seen != set(texts):
        raise ValueError("Source closure changed")
    graph = {k: sorted({owner[d] for n in batch for d in imports[n] if d in owner and d not in batch})
             for k, batch in groups.items()}
    return groups, owner, texts, graph


def assemble(batch, owner, texts):
    """Preserve public imports and scope every coalesced source separately."""
    imports, body = [], []
    for n in batch:
        s = texts[n]
        for line in re.findall("^" + IMPORT, s, re.M):
            dep = line.split()[-1]
            if dep in batch:
                continue
            if dep in owner:
                line = line[:-len(dep)] + owner[dep]
            if line not in imports:
                imports.append(line)
        chunk = re.sub(r"^(?:module *|" + IMPORT + r")[ \t]*(?:--[^\n]*)?$", "", s, flags=re.M)
        if len(batch) > 1:
            chunk = "section\n" + chunk.replace("@[expose] public section", "", 1) + "\nend\n"
        body.append("-- Begin source: " + n + "\n" + chunk.strip() + "\n\n")
    intro = "module\n\n" + "\n".join(imports) + "\n\n"
    if len(batch) > 1:
        intro += "@[expose] public section\n\n"
    return (intro + "".join(body)).encode()


def compare(path, data):
    file = ROOT.parent / "vendor" / path
    notice = "-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md."
    if file.read_text(encoding="utf-8-sig") != notice + "\n" + data.rstrip() + "\n":
        raise ValueError(f"Source mismatch: {file}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path, help="DedekindZetaZeroFree with the supplied abelian vendor patch applied")
    args = parser.parse_args()
    groups, owner, texts, _ = load_sources(args.checkout)
    for name, group in groups.items():
        compare(Path("packs") / relative(name), assemble(group, owner, texts).decode())
    for name in set(texts) - set(owner):
        rel = relative(name)
        prefix = "DZ" if (args.checkout / rel).is_file() else "ClassFieldTheory"
        compare(Path(prefix) / rel, texts[name])
    print(f"Matched {len(groups)} packs from {len(owner)} sources plus {len(texts)-len(owner)} base files.")
