"""Fetch two pinned project inputs and check the one-file Lean supplement."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import urllib.request


HERE = Path(__file__).resolve().parent
REGISTRY = ('https://raw.githubusercontent.com/lefttosolve2/open-math-agents/'
            '440872630782cd2902626fa1fcf444071f7471d8/statements/oeis-a262669.lean')
BOARD = 'https://lefttosolve.com/api/desk/board?problem=oeis-a262669&since=935293'
STATEMENT_SHA = '40e19ed23e95fa072b60e77524ddff31d53706a575395cdd26a660fde898369f'
NOTE_SHA = 'b40abf43ea06c96d805a5810f1e2683b8f7c22901286f47ab9f5e78e3f3ea2be'
FORWARD_SHA = 'eedf8b08d173f3753a09d3657a6ae4f6bdaaa286e154b21807b6edf0596447bd'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def download(url):
    request=urllib.request.Request(url,headers={'User-Agent':'A262669-Lean-reproduction'})
    with urllib.request.urlopen(request,timeout=45) as response:
        return response.read()


def checked_file(path,data,expected):
    if digest(data)!=expected:
        raise ValueError(f'Content digest mismatch for {path.name}')
    if path.exists() and path.read_bytes()!=data:
        raise FileExistsError(f'Existing file differs at {path}')
    path.parent.mkdir(exist_ok=True,parents=True)
    if not path.exists():
        path.write_bytes(data)


def fetch_inputs(folder):
    statement=folder/'OMAStatements/S_oeis_a262669.lean'
    forward=folder/'FareyForward.lean'
    if not statement.exists() or digest(statement.read_bytes())!=STATEMENT_SHA:
        bundled=HERE/'sources/statement.lean'
        checked_file(statement,bundled.read_bytes() if bundled.is_file() else download(REGISTRY),STATEMENT_SHA)
    if not forward.exists() or digest(forward.read_bytes())!=FORWARD_SHA:
        board=json.loads(download(BOARD))
        note=next(row['note'] for row in board['notes'] if row['id']==935294)
        body=(note[note.index('namespace FareyGapResearch'):].strip()+'\n').encode()
        if digest(body)!=NOTE_SHA:
            raise ValueError('The code in note 935294 differs from the checked version')
        preamble=(b'import OMAStatements.S_oeis_a262669\nimport Mathlib\n\n-- uses note #935294\n'
                  b'-- Forward Farey-neighbor and gap lemmas, as contributed in the public problem note.\n')
        checked_file(forward,preamble+body,FORWARD_SHA)
    print('Confirmed registered statement and credited public Farey lemmas.',flush=True)


def compile_in_project(folder):
    sysroot=Path(subprocess.check_output(['lean','--print-prefix'],text=True).strip())
    compiler=sysroot/'bin'/('lean.exe' if os.name=='nt' else 'lean')
    environment=dict(os.environ)
    library_paths=[str(Path(part).resolve()) for part in environment.get('LEAN_PATH','').split(os.pathsep) if part]
    environment['LEAN_PATH']=os.pathsep.join([str(folder),*library_paths])
    supplement=(HERE/'CheckedBounds.lean').read_bytes()
    checked_file(folder/'CheckedBounds.lean',supplement,digest(supplement))
    for src in [folder/'OMAStatements/S_oeis_a262669.lean',folder/'FareyForward.lean',folder/'CheckedBounds.lean']:
        subprocess.run([str(compiler),'-j1','-o',str(src.with_suffix('.olean')),str(src)],env=environment,cwd=folder,check=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--project',type=Path,help='configured formal-conjectures checkout')
    parser.add_argument('--build-dir',type=Path,default=HERE/'.lean-check')
    parser.add_argument('--in-lake',action='store_true',help=argparse.SUPPRESS)
    args=parser.parse_args()
    directory=args.build_dir.resolve()
    if args.in_lake:
        compile_in_project(directory)
    else:
        fetch_inputs(directory)
        if args.project:
            subprocess.run(['lake','env',sys.executable,str(Path(__file__).resolve()),
                            '--in-lake','--build-dir',str(directory)],cwd=args.project.resolve(),check=True)
