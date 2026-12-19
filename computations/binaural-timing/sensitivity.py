"""Optional extraction check. Provide the same data directory as for extract.py."""
import json
from pathlib import Path
import runpy
import sys

here = Path(__file__).resolve().parent
read = runpy.run_path(str(here/'extract.py'))['extract']
test = runpy.run_path(str(here/'check.py'))['translate']
folder = Path(sys.argv[1])
default = json.loads((here/'indices.json').read_text())
for end in (239, 240, 241):
    result = read(folder, end)
    delta = [(a,c,j,p,result[a][c][j]) for a,d in default.items()
             for c,window in d.items() for j,p in enumerate(window) if result[a][c][j]!=p]
    expected = [('15.0','2',1,2061,1930)] if end==239 else []
    radius = test(result['15.0'])['common_radius']
    if delta != expected or radius != (34 if end==239 else 67):
        raise ArithmeticError((end,delta,radius))
    print(end,delta,radius)
