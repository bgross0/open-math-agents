namespace GPYAdapter
open Finset Real Filter MaynardH2
open scoped Classical Topology
lemma sum_uniform_bound (N Q:ℕ) (R:ℝ) (hR:0≤R) (hL:1≤log (N:ℝ))
    (hpoint:∀ a∈range (⌊log (N:ℝ)⌋₊+1),
      (∑q∈Icc 1 Q,(worstErr (2*(N:ℝ)+a) q + worstErr ((N:ℝ)+a) q))≤2*R)
    (hc:centerError N≤2*R)
    (hphi:(∑q∈Icc 1 Q,(1:ℝ)/(q.totient:ℝ))≤4*(log (N:ℝ))^2) :
    (∑q∈Icc 1 Q,uniformError N q)≤12*R*(log (N:ℝ))^2 := by
  have hs:(∑q∈Icc 1 Q,∑a∈range (⌊log (N:ℝ)⌋₊+1),
      (worstErr (2*(N:ℝ)+a) q + worstErr ((N:ℝ)+a) q)) ≤ 4*R*log (N:ℝ) := by
    rw [sum_comm]
    calc
      _ ≤ ∑_a∈range (⌊log (N:ℝ)⌋₊+1),2*R := sum_le_sum hpoint
      _ = ((⌊log (N:ℝ)⌋₊:ℝ)+1)*(2*R) := by simp
      _ ≤ _ := by have hf:=Nat.floor_le (show 0≤log (N:ℝ) by linarith); nlinarith
  have hc' : (∑q∈Icc 1 Q,centerError N/(q.totient:ℝ)) ≤8*R*(log (N:ℝ))^2 := by
    calc
      _ = centerError N*(∑q∈Icc 1 Q,(1:ℝ)/(q.totient:ℝ)) := by rw [mul_sum]; apply sum_congr rfl; intros; ring
      _ ≤ (2*R)*(4*(log (N:ℝ))^2) := mul_le_mul hc hphi (sum_nonneg fun _ _=>by positivity) (by positivity)
      _ = _ := by ring
  simp only [uniformError,sum_add_distrib]
  simp only [sum_add_distrib] at hs
  have hL2 : log (N:ℝ)≤(log (N:ℝ))^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hL2 (show 0≤4*R by positivity)]

lemma eventual_uniform_sum (hbv:HasBombieriVinogradov)
    (phiBound:∀Q:ℕ,(∑q∈Icc 1 Q,(1:ℝ)/(q.totient:ℝ))≤(harmonic Q:ℝ)^2)
    (harmBound:∀Q N:ℕ,Q≤N→1≤log (N:ℝ)→(harmonic Q:ℝ)≤2*log (N:ℝ))
    (θ A:ℝ) (hθ:θ<1/2) (hA:0<A) :
    ∃ C>0,∀ᶠ N:ℕ in atTop,
      (∑q∈Icc 1 ⌊(N:ℝ)^θ⌋₊,uniformError N q)≤C*(N:ℝ)/(log (N:ℝ))^A := by
  obtain ⟨b,C,hbv'⟩:=sum_worstAPError (hbv:=hbv) (show 0<A+4 by linarith)
  let M:=max C 1
  have hM:0<M:=lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  refine ⟨36*M,by positivity,?_⟩
  have hlog:∀ᶠ N:ℕ in atTop,1≤log (N:ℝ):=(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [SprintGPY.eventual_uniform_cutoff θ b hθ,hlog,eventually_ge_atTop (3:ℕ)] with N hcut hL hN
  have hN3:(3:ℝ)≤N:=by exact_mod_cast hN
  have hN1:(1:ℝ)≤N:=by linarith
  have hN0:(0:ℝ)<N:=by linarith
  have hL0:0<log (N:ℝ):=by linarith
  let K:=⌊(N:ℝ)^(max θ 0)⌋₊
  let Q:=⌊(N:ℝ)^θ⌋₊
  let R:=3*M*(N:ℝ)/(log (N:ℝ))^(A+4)
  have hR:0≤R:=by dsimp [R]; positivity
  have hQK:Q≤K:=Nat.floor_mono (rpow_le_rpow_of_exponent_le hN1 (le_max_left _ _))
  have hKN:K≤N:=by
    have hp:(N:ℝ)^(max θ 0)≤N:=by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hN1 (show max θ 0≤1 by exact max_le (by linarith) (by norm_num))
    have hf:(K:ℝ)≤N:=(Nat.floor_le (rpow_nonneg hN0.le (max θ 0))).trans hp
    exact_mod_cast hf
  have hK1:1≤K:=by
    apply Nat.le_floor
    simpa only [Nat.cast_one] using (one_le_rpow hN1 (le_max_right θ 0))
  have bound (t:ℝ) (ht:(N:ℝ)≤t) (ht3:t≤3*(N:ℝ)) :
      (∑q∈Icc 1 K,worstErr t q)≤R := by
    have ht2:2≤t:=by linarith
    have hl:log (N:ℝ)≤log t:=log_le_log hN0 ht
    calc
      _ ≤ C*t/log t^(A+4):=hbv' t ht2 K (hcut t ht ht3)
      _ ≤ M*t/log t^(A+4):=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C 1) (by linarith)) (rpow_nonneg (by linarith : 0≤log t) _)
      _ ≤ M*(3*(N:ℝ))/(log (N:ℝ))^(A+4):=div_le_div₀ (mul_nonneg hM.le (by linarith)) (mul_le_mul_of_nonneg_left ht3 hM.le) (rpow_pos_of_pos hL0 _) (rpow_le_rpow hL0.le hl (by linarith))
      _ = R:=by dsimp [R]; ring
  have boundQ (t:ℝ) (ht:(N:ℝ)≤t) (ht3:t≤3*(N:ℝ)) :
      (∑q∈Icc 1 Q,worstErr t q)≤R := by
    apply le_trans ?_ (bound t ht ht3)
    exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hQK) (fun _ _ _=>worstAPError_nonneg _ _)
  have oneBound (t:ℝ) (ht:(N:ℝ)≤t) (ht3:t≤3*(N:ℝ)) : worstErr t 1≤R := by
    apply le_trans ?_ (bound t ht ht3)
    exact single_le_sum (fun q _=>worstAPError_nonneg t q) (mem_Icc.mpr ⟨le_rfl,hK1⟩)
  have hc:centerError N≤2*R:=by
    have h1:=oneBound (N:ℝ) le_rfl (by linarith)
    have h2:=oneBound (2*(N:ℝ)) (by linarith) (by linarith)
    unfold centerError
    linarith
  have hpoint:∀a∈range (⌊log (N:ℝ)⌋₊+1),
      (∑q∈Icc 1 Q,(worstErr (2*(N:ℝ)+a) q+worstErr ((N:ℝ)+a) q))≤2*R := by
    intro a ha
    have haL:(a:ℝ)≤log (N:ℝ):=by
      apply le_trans (show (a:ℝ)≤⌊log (N:ℝ)⌋₊ by exact_mod_cast (show a≤⌊log (N:ℝ)⌋₊ by have:=mem_range.mp ha;omega))
      exact Nat.floor_le hL0.le
    have haN:(a:ℝ)≤N:=haL.trans (Real.log_le_self hN0.le)
    have ha0:(0:ℝ)≤a:=Nat.cast_nonneg a
    rw [sum_add_distrib]
    have h1:=boundQ (2*(N:ℝ)+a) (by linarith) (by linarith)
    have h2:=boundQ ((N:ℝ)+a) (by linarith) (by linarith)
    linarith
  have hphi:(∑q∈Icc 1 Q,(1:ℝ)/(q.totient:ℝ))≤4*(log (N:ℝ))^2:=by
    apply (phiBound Q).trans
    have hh:=harmBound Q N (hQK.trans hKN) hL
    have hh0:0≤(harmonic Q:ℝ):=by simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]; positivity
    nlinarith
  have hu:=sum_uniform_bound N Q R hR hL hpoint hc hphi
  apply hu.trans
  dsimp [R]
  have he:(log (N:ℝ))^(A+4)=(log (N:ℝ))^A*(log (N:ℝ))^4:=by rw [rpow_add hL0]; norm_num
  rw [he]
  have hpos:0<(log (N:ℝ))^A:=rpow_pos_of_pos hL0 A
  apply (le_div_iff₀ hpos).mpr
  field_simp
  nlinarith [sq_nonneg (log (N:ℝ)-1)]
end GPYAdapter
