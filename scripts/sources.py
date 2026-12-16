"""Reconstruct the precise source closure and validate the published inventory."""
from pathlib import Path
import argparse
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parents[1]
ROOTS = ("Solution", "BitZFairVerified", "BitReplayAxioms")
imports = re.compile(r"^(?:(?:public|meta|private|all)\s+)*import\s+(?:all\s+)?([\w.]+)", re.M)

def header_imports(raw):
    """Read Lean's import header, ignoring nested block comments and line comments."""
    result = []
    depth = 0
    for line in raw.splitlines():
        pieces = []
        off = 0
        for mark in re.finditer(r"/-|-\/|--", line):
            symbol = mark.group()
            if not depth:
                pieces.append(line[off:mark.start()])
                if symbol == "--":
                    off = len(line)
                    break
            if symbol == "/-":
                depth += 1
            elif symbol == "-/" and depth:
                depth -= 1
            off = mark.end()
        if not depth:
            pieces.append(line[off:])
        code = "".join(pieces).strip()
        if not code or code in {"module", "prelude"}:
            continue
        match = imports.match(code)
        if not match:
            break
        result.append(match.group(1))
    return result


def text(path):
    return path.read_text(encoding="utf-8-sig")


def closure():
    files = {"Solution": ROOT / "Solution.lean"}
    for folder in ("lean", "math", "shared", "modern", "verification", "vendor"):
        for p in (ROOT / folder).rglob("*.lean"):
            rel = p.relative_to(ROOT)
            if "templates" in rel.parts or p.name == "ReleaseAudit.lean":
                continue
            name = ".".join(rel.with_suffix("").parts[2:]) if folder == "vendor" else p.stem
            if name in files:
                raise ValueError(f"Multiple sources for {name}")
            files[name] = p
    graph = {}
    external = set()
    todo = list(ROOTS)
    while todo:
        n = todo.pop()
        if n in graph:
            continue
        p = files[n]
        src = text(p)
        if re.search(r"\bsorry(Ax)?\b", src):
            raise ValueError(f"Found a placeholder in {n}")
        # Public and private imports can share one module dependency.
        dep = list(dict.fromkeys(header_imports(src)))
        local = [d for d in dep if d in files]
        for d in dep:
            if d not in files:
                if d.split(".")[0] not in {"Mathlib", "Lean", "Std", "Init", "Batteries"}:
                    raise ValueError(f"Missing {d} for {n}")
                external.add(d)
        graph[n] = [p.relative_to(ROOT).as_posix(), local]
        todo.extend(local)
    if set(graph) != set(files):
        raise ValueError(f"Sources outside the release roots: {set(files) - set(graph)}")
    return graph, sorted(external)


def inventory():
    groups = ["lean", "math", "shared", "modern", "vendor", "verification", "scripts"]
    files = [p for folder in groups for p in (ROOT / folder).rglob("*")
             if p.is_file() and "__pycache__" not in p.parts and p.name != "SHA256SUMS"]
    files += [ROOT / f for f in ["lake-manifest.json", "lean-toolchain", "lakefile.toml",
                                    "paper/sections/lemma-map.tex", "Challenge.lean", "Solution.lean",
                                    "comparator.json", "formalization.yaml"]]
    lines = []
    for p in files:
        rel = p.relative_to(ROOT).as_posix()
        h = hashlib.sha256(text(p).encode("utf8")).hexdigest()
        lines.append(f"{h}  {rel}\n")
    return "".join(sorted(lines, key=lambda line: line[66:]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="maintainer operation, refresh the inventory")
    args = parser.parse_args()
    graph, external = closure()
    folder = ROOT / "verification"
    gp = folder / "graph.json"
    ext = folder / "external-imports.txt"
    checksums = folder / "SHA256SUMS"
    if args.write:
        gp.write_bytes((json.dumps(dict(sorted(graph.items())), indent=1) + "\n").encode())
        ext.write_bytes(("\n".join(external) + "\n").encode())
        checksums.write_bytes(inventory().encode())
    old = json.loads(gp.read_bytes())
    if old != graph:
        bad = [m for m in (set(graph) | set(old)) if old.get(m) != graph.get(m)]
        raise SystemExit(f"Import graph mismatch for {len(bad)} modules: {bad[:10]}")
    if text(ext).splitlines() != external:
        raise SystemExit("Different external imports")
    if inventory() != text(checksums):
        raise SystemExit("Source files differ from verification/SHA256SUMS")
    print(f"Matched {len(graph)} modules and {len(external)} direct external import names")


if __name__ == "__main__":
    main()
