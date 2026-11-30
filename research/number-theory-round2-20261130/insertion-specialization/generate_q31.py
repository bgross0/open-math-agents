from pathlib import Path
import re,json
src=Path('/home/zlab/GitHub/oma-number-theory/research/number-theory-sprint-20261130/q31-pruned/solution.lean').read_text()
fc=Path('/home/zlab/.local/share/oma/fc-number-theory')
ids=set(json.loads(Path('/tmp/number-q31-restricted-closure.json').read_text()))
start=src[:src.index('def branch0 : Branch :=')]
branches={int(i):body for i,body in re.findall(r'(?:^|\n)(?=(def branch\d+ : Branch :=))', '')} if False else {}
for m in re.finditer(r'^def branch(\d+) : Branch :=\n.*?\(by decide \+kernel\)\n',src,re.M|re.S):branches[int(m[1])]=m[0]
assert len(branches)==1168
s=start+'\n'.join(branches[i] for i in sorted(ids))
s+='''
def restricted31 : Branch :=
  prove (32,31,[31],52,0) [branch899,branch1164,branch1165] (by decide +kernel)
theorem restricted31_refuted : Refuted (BalanceProfile.sharpCfg 11 7 66) (32,31,[31],52,0) := by
  have h : Refuted config (32,31,[31],52,0) := restricted31.property
  unfold BalanceProfile.sharpCfg
  rw [tab_11_7_66_ok]
  exact h
end SharpCheck.SevenCertificate
'''
helper=Path('/home/zlab/.local/share/oma/formal-conjectures-9097e2f90e66/RootSingletonInv.lean').read_text();helper=helper[helper.index('theorem singleton_inv'):helper.index('\nend SharpCheck')]
helper='namespace SharpCheck\nopen TernarySupport (weight tops spent)\n'+helper+'\nend SharpCheck\n'
insert=src[src.index('open Finset\nprivate lemma insert_balance'):src.index('\nprivate lemma insert_bound')]
tail='''
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  refine ⟨2^66, ?_⟩
  intro p pp big pm R pr _uniq bal _terminal
  by_contra! hpB
  have hq : 31 ∉ R := by intro h; have := (pr 31 h).2.1; omega
  have hT : ∀ r ∈ insert 31 R, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661}:Finset ℕ) := by
    intro r hr
    rcases mem_insert.mp hr with rfl | hr
    · decide
    · obtain ⟨rp,rs,rb⟩ := pr r hr
      refine ⟨rp, by omega, ?_⟩
      simp only [mem_insert, mem_singleton, not_or] at rb ⊢
      tauto
  have E := insert_balance (p:=p) (q:=31) (v:=16) (c:=67797)
    (by decide) (by omega) hq (by decide) bal
  have c : BalanceProfile.Data 11 7 (2^66) (insert 31 R) :=
    BalanceProfile.extract pp (by omega) pm (by omega) hpB hT E
  have hI : SharpCheck.Inv (insert 31 R) 32 31 [31] 52 0 := by
    have h := SharpCheck.singleton_inv (q:=31) (H:=52) (R:=R)
      (by decide) (by decide) (fun r hr => by have := (pr r hr).2.1; omega)
    have hf : (32 : ℕ).factorization 3 = 0 := by decide +kernel
    simpa only [hf] using h
  exact SharpCheck.SevenCertificate.restricted31_refuted (insert 31 R) c
    (BalanceProfile.sharp_cuts c (by decide)) hI
'''
s+=helper+'\n'+insert+tail
Path('/tmp/number-q31-specialized.lean').write_text(s)
smoke='import NumberPrefixProfile\n'+helper+'\n'+insert+'\nsection\nvariable (restricted31_refuted : SharpCheck.Refuted (BalanceProfile.sharpCfg 11 7 66) (32,31,[31],52,0))\ninclude restricted31_refuted in\n'+tail.replace('SharpCheck.SevenCertificate.restricted31_refuted','restricted31_refuted')+'\nend\n'
(fc/'NumberQ31SpecializedSmoke.lean').write_text(smoke)
print('fullbytes',len(s.encode()),'branches',len(ids),'smokebytes',len(smoke.encode()))
