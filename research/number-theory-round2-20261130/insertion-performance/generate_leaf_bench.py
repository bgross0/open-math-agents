from pathlib import Path
import json
fc=Path('/home/zlab/.local/share/oma/fc-number-theory');tabs=json.loads(Path('/tmp/number-leaf-trees.json').read_text())
s=Path('/tmp/ShortLeafTree.lean').read_text();s=s[s.index('namespace CertificateLeafTree'):s.index('\nexample :')]+ '\nend CertificateLeafTree\n'
s='import NumberPrefixProfile\n'+s+'\nnamespace NumberLeafTree\nopen CertificateLeafTree\n'
s+=Path('/tmp/number-leaf-trees.txt').read_text()
for i in range(6):s+=f'theorem valid{i} : valid tree{i} = true := by decide +kernel\n'
s+='def leaf : Nat → Nat → Nat\n'
for i,(_,last) in enumerate(tabs):s+=f'  | {i}, n => lookup tree{i} {last} n\n'
s+='  | _, _ => 0\ntheorem leaf_eq : leaf = FastSharp.leafF SharpCheck.tab_11_7_66 := by\n  funext sp n\n'
for i,(_,last) in enumerate(tabs):
 pad='  '+'  '*i;s+=pad+'cases sp with\n'+pad+'| zero =>\n'+pad+f'    change lookup tree{i} {last} n = leafAtF (flatten tree{i}) {last} n\n'+pad+f'    exact lookup_eq tree{i} valid{i} {last} n\n'+pad+'| succ sp =>\n'
s+='  '+'  '*6+'rfl\n'
s+='noncomputable def runOf (fr : List TernaryCheck.State) :=\n  SevenRows.run (FastSharp.kOf 11 7 66) (FastSharp.pmLit (2^106)) leaf fr 96\ntheorem runOf_eq : runOf = SevenRows.runOf 11 7 66 SharpCheck.tab_11_7_66 := by\n  unfold runOf SevenRows.runOf\n  rw [leaf_eq]\n  rfl\nend NumberLeafTree\n'
(fc/'NumberLeafCore.lean').write_text(s)
baseline=(fc/'NumberBranchBaseline.lean').read_text().replace('import NumberPrefixProfile','import NumberLeafCore')
baseline=baseline.replace('(check : SevenRows.runOf 11 7 66 tab_11_7_66','(check : NumberLeafTree.runOf')
baseline=baseline.replace('rw [SevenRows.runOf_eq] at check','rw [NumberLeafTree.runOf_eq, SevenRows.runOf_eq] at check')
assert 'NumberLeafTree.runOf' in baseline
(fc/'NumberBranchLeaf.lean').write_text(baseline)
print('core',len(s.encode()),'bench',len(baseline.encode()))
