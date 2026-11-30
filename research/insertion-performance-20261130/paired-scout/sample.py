from pathlib import Path
import re,json,random
root=Path('/home/zlab/GitHub/oma-fixed-support')
s=(root/'research/number-theory-sprint-20261130/q31-pruned/solution.lean').read_text()
w={m[1]:(int(m[2]),int(m[3])) for m in re.finditer(r'def (w\d+) : Nat × Nat := \((\d+), (\d+)\)',s)}
bs={int(m[1]):m[0] for m in re.finditer(r'def branch(\d+) : Branch :=\n.*?(?=\n\ndef |\n\ntheorem)',s,re.S)}
def parse(n):
 m=re.search(r'prove \(state (w\d+) (\d+) (\d+) \[([^]]*)\] (\d+)\) \[([^]]*)\]',bs[n]);assert m,bs[n]
 tops=[int(x.strip()) for x in m[4].split(',') if x.strip()]
 return (w[m[1]][0]*int(m[2]),w[m[1]][1]*int(m[3]),tops,tops[0] if tops else 3,int(m[5])),[int(x) for x in re.findall(r'branch(\d+)',m[6])]
def state(st):
 a,b,ts,h,sp=st;return f'({a},{b},{ts},{h},{sp})'
def visit(n,out):
 if n in out:return
 out.add(n)
 for ch in parse(n)[1]:visit(ch,out)
out=set()
for n in [892,893]:visit(n,out)
sample=sorted(random.Random(20261130).sample(sorted(out),30))
text='import NumberPrefixProfile\nset_option Elab.async false\nset_option profiler true\nset_option profiler.threshold 100\nopen SharpCheck\n'
for n in sample:
 st,children=parse(n);a,b,ts,h,sp=st
 fr='['+','.join(state(parse(c)[0]) for c in children)+']'
 text+=f'\n-- original branch {n}\nexample : SevenRows.runOf 11 7 66 tab_11_7_66 {fr}\n    {a} {b} {ts} {h} {sp} ≠ 0 := by decide +kernel\n'
p=Path('/home/zlab/.local/share/oma/formal-conjectures-9097e2f90e66/RootPairSample.lean');p.write_text(text)
Path('/tmp/root-pair-sample.json').write_text(json.dumps({'population':len(out),'sample':sample,'seed':20261130,'source_bytes':len(text.encode())},indent=2)+'\n')
print('sample',len(sample),'bytes',len(text.encode()))
