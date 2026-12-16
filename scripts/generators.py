"""Check generated Lean sources without writing into the working tree."""
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
with TemporaryDirectory() as folder:
    tmp = Path(folder)
    lean = tmp / "lean"
    lean.mkdir()
    for source in (root / "lean", root / "verification/templates"):
        for pattern in ("BitXCompiler.lean", "BitXCertified*.lean"):
            for path in source.glob(pattern):
                shutil.copy2(path, lean)
    for script in ("ycompiler.py", "yrows.py", "ycert.py"):
        subprocess.run([sys.executable, "-B", str(root / "verification" / script)], cwd=tmp, check=True)
    generated = sorted(lean.glob("BitY*.lean"))
    if len(generated) != 26:
        raise SystemExit(f"Expected 26 generated sources, saw {len(generated)}")
    for fresh in generated:
        path = root / "lean" / fresh.name
        if not path.is_file() or fresh.read_bytes() != path.read_bytes():
            raise SystemExit(f"Different or missing generated file {fresh.name}")
    print(f"Matched {len(generated)} generated sources (byte for byte)")
