"""Generate a human-inspectable table of all 1,897 endpoint coefficients.

The optional --write path must be a new file. Otherwise compare with the
distributed CSV. The reverse check is independent of the transition lookup.
"""
import argparse
import csv
import hashlib
import io
import json
from math import factorial
from pathlib import Path

from exactnine import verify, require
from reversenine import reverse

root = Path(__file__).resolve().parent

def generate():
    data = json.loads((root / 'nine.json').read_text('ascii'))
    fwd = verify(data, True)
    back = reverse(data)
    require(fwd == back, 'two evaluations disagree')
    total, orbit, partial = fwd
    require(len(total)==1897 and sum(orbit)==246348115, 'unexpected graph counts')
    require(all(n < 0 for n in total), 'failed strict sign')
    require(max(total) == -2831637105965280, 'unexpected maximum')
    require([i for i, x in enumerate(total) if x == max(total)] == [0],
            'maximum is not unique at zero')
    require(min(total) == -2288748856268946281804178 and total[689] == min(total),
            'unexpected minimum')
    s = io.StringIO(newline='')
    w = csv.writer(s, lineterminator='\n')
    w.writerow(['index','edges','automorphisms','labellings','cuts_and_singles','pairs','coefficient']+
               [f'row{i}' for i in range(9)])
    for i,(g,_) in enumerate(data['tables'][9]):
        edges = sum(r.bit_count() for r in g)//2
        w.writerow([i, edges, factorial(9)//orbit[i], orbit[i],
                   partial[i], total[i]-partial[i], total[i], *g])
    print('Both methods agree. Largest coefficient at id',total.index(max(total)),'=',max(total))
    return s.getvalue().encode('ascii')

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--write',type=Path,help='new file instead of a check')
    args = p.parse_args()
    content = generate()
    if args.write:
        with args.write.open('xb') as f:
            f.write(content)
    else:
        require(content==(root/'coefficients.csv').read_bytes(),'distributed CSV differs')
    print('CSV SHA-256',hashlib.sha256(content).hexdigest())

if __name__=='__main__':
    main()
