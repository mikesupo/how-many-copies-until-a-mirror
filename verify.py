"""Verification bundle for How Many Copies Until a Mirror? v1.0.
Run python -I verify.py --lean /absolute/path/to/lean
"""
from pathlib import Path
from hashlib import sha256
import subprocess,sys,shutil,argparse,tempfile,re
ROOT = Path(__file__).resolve().parent

def stop(what):
    raise SystemExit("FAIL  "+what)

def invoke(args,cwd):
    p=subprocess.run(args,cwd=cwd,capture_output=True,text=True,encoding='utf-8',errors='replace')
    if p.returncode or p.stderr.strip():
        stop(f"{args[-1]}  {p.stdout[-1400:]} {p.stderr[-1400:]}")
    return p.stdout.strip().splitlines()

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean',default='lean',help='Lean 4.19.0 executable')
    parser.add_argument('--python-only',action='store_true',help='Explicitly skip Lean checks')
    ns=parser.parse_args()
    if sys.version_info[:2]<(3,10): stop('Python 3.10+ required')
    manifest=(ROOT/'SHA256SUMS.txt').read_text(encoding='utf-8').splitlines()
    for row in manifest:
        h,name=row.split('  ',1)
        path=(ROOT/name).resolve()
        if ROOT not in path.parents or not path.is_file(): stop(name)
        if sha256(path.read_bytes()).hexdigest()!=h: stop('digest '+name)
    print('PASS  SHA-256 of',len(manifest),'files',flush=True)
    jobs=['Threshold.py','Independent.py']
    if not ns.python_only:
        found=shutil.which(ns.lean)
        if not found: stop('Lean 4.19.0 required. Supply --lean with the executable path.')
        lean=str(Path(found).resolve())
        version=' '.join(invoke([lean,'--version'],ROOT))
        if not re.search(r'\b4\.19\.0\b',version): stop(version)
        print(version,flush=True)
        jobs.extend(['TwoCosts.lean','MirrorDeadline.lean','Probe.lean'])
    for name in jobs:
        with tempfile.TemporaryDirectory() as folder:
            shutil.copyfile(ROOT/name,Path(folder)/name)
            args=[sys.executable,'-I',name] if name.endswith('.py') else [lean,name]
            got=invoke(args,folder)
            recorded=(ROOT/(name+'.expected.txt')).read_text(encoding='utf-8').strip().splitlines()
            if got!=recorded: stop(name+' output differs from record')
            print('PASS ',name,'matched recorded output',flush=True)
    print('PASS  Python only. Lean skipped.' if ns.python_only else 'PASS  Both programs, two Lean files and five probe examples.')
if __name__=='__main__':
    main()
