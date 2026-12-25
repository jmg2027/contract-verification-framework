"""격리 사본에서 갱신 규칙, 비용 하한, CSV를 하나씩 바꾸어 실패 여부를 검사한다."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
LEAN = sys.argv[1] if len(sys.argv) > 1 else "lean"


def mutate(path, before, after):
    data = path.read_text(encoding="utf-8")
    if data.count(before) != 1:
        sys.exit(f"변형 위치가 유일하지 않습니다. {path.name}")
    path.write_text(data.replace(before, after), encoding="utf-8")


def probe(source, before, after, target):
    with tempfile.TemporaryDirectory() as name:
        folder = Path(name)
        order = ["StreamCore", "Slice", "Amortize", "PotentialData", "Certificates",
                 "Requests", "Winners"]
        for mod in order[:order.index(target)+1]:
            file = mod + ".lean"
            shutil.copyfile(ROOT/file, folder/file)
            if mod == source:
                mutate(folder/file, before, after)
            result = subprocess.run([LEAN, "-DwarningAsError=true", "-o", mod+".olean", file],
                                    env=dict(os.environ, LEAN_PATH=name), cwd=name,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            if mod == target:
                if result.returncode <= 0 or file+":" not in result.stdout or "error" not in result.stdout:
                    sys.exit(f"예상한 검출 실패 {source} → {target}\n{result.stdout}")
                print(f"변형 검출 {source} → {target}")
            elif result.returncode:
                sys.exit(result.stdout)


probe("StreamCore", "fun i x => (!i && x)", "fun _ x => x", "Winners")
probe("Requests", "fun s d x => (d,s.2.2,x)", "fun _ d x => (d,x,x)", "Requests")
probe("PotentialData", "false, false, false, false, .zero  , .zero   => ⟨9,  9",
      "false, false, false, false, .zero  , .zero   => ⟨9, 15", "Certificates")
with tempfile.TemporaryDirectory() as name:
    folder = Path(name)
    for file in ["streamcheck.py", "stream_frontier.csv"]:
        shutil.copyfile(ROOT/file, folder/file)
    mutate(folder/"stream_frontier.csv", "43/15", "42/15")
    trial = subprocess.run([sys.executable, "streamcheck.py"], cwd=name, capture_output=True, text=True)
    if trial.returncode <= 0 or "stream_frontier.csv" not in trial.stderr:
        sys.exit("예상한 CSV 오류를 검출하지 못했습니다.")
    print("변형 검출 stream_frontier.csv")
