"""Negative checks of the integer verifier, usable even under python -O."""
import io
import json
from contextlib import redirect_stdout
from pathlib import Path
from exactnine import verify

def replace(data,loc,val):
    for k in loc[:-1]:data=data[k]
    data[loc[-1]]=val

def reject(label,edit,expected):
    d=json.loads(Path(__file__).with_name('nine.json').read_text('ascii'))
    edit(d)
    try:
        with redirect_stdout(io.StringIO()):verify(d)
    except ValueError as e:
        if str(e)!=expected:raise
        print('rejected',label)
        return
    raise RuntimeError('accepted bad input: '+label)

def test():
    reject('loop',lambda d:replace(d,('tables',1,0,0,0),1),'loop')
    reject('missing child',lambda d:d['tables'][1][0][1].pop(),'wrong number of independent masks')
    reject('repeated image',lambda d:replace(d,('tables',1,0,1,0,1),[1,1]),'bad permutation')
    reject('wrong destination',lambda d:d['tables'][1][0][1].reverse(),'relabeling mismatch')
    reject('invalid base',lambda d:replace(d,('singles',0,0),-1),'unknown base')
    reject('zero weight',lambda d:replace(d,('cuts',0,1),0),'bad cut weight or size')
    reject('nonbinary color',lambda d:replace(d,('cuts',0,2,0),2),'nonbinary coloring')
    reject('boolean weight',lambda d:replace(d,('cuts',0,1),True),'bad cut weight or size')
    reject('fractional entry',lambda d:replace(d,('singles',0,1,0),0.5),'bad integer vector')
    reject('truncated pair vector',lambda d:d['pairs'][0][1].pop(),'bad integer vector')
    reject('all scores zero',lambda d:d.update(cuts=[],singles=[],pairs=[]),'a terminal coefficient is nonnegative')
    print('Eleven malformed or insufficient certificates rejected.')
if __name__=='__main__':test()
