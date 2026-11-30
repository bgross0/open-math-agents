namespace GPYAdapter
open Finset Real Filter MaynardH2
open scoped Classical Topology
lemma thetaAP_one (x : ℝ) : thetaAP x 1 1 = Chebyshev.theta x := by
  rw [Chebyshev.theta_eq_sum_Icc]
  unfold thetaAP
  have hs : range (⌊x⌋₊ + 1) = Icc 0 ⌊x⌋₊ := by ext p; simp
  simp only [hs, Nat.modEq_one, and_true]
lemma theta_error_le (x : ℝ) : |Chebyshev.theta x - x| ≤ worstErr x 1 := by
  have h := apError_le_worst (x:=x) (q:=1) (a:=1) (by omega) (by simp)
  simpa only [apError, thetaAP_one, Nat.totient_one, Nat.cast_one, div_one] using h

def centerError (N : ℕ) : ℝ := worstErr (2*(N:ℝ)) 1 + worstErr (N:ℝ) 1
def uniformError (N q : ℕ) : ℝ :=
  (∑ a ∈ range (⌊log (N:ℝ)⌋₊+1), (worstErr (2*(N:ℝ)+a) q + worstErr ((N:ℝ)+a) q)) +
    centerError N / (q.totient:ℝ)
lemma center_nonneg (N:ℕ) : 0≤centerError N := add_nonneg (worstAPError_nonneg _ _) (worstAPError_nonneg _ _)
lemma uniform_nonneg (N q:ℕ) : 0≤uniformError N q := by
  unfold uniformError
  exact add_nonneg (sum_nonneg fun _ _=>add_nonneg (worstAPError_nonneg _ _) (worstAPError_nonneg _ _)) (div_nonneg (center_nonneg _) (Nat.cast_nonneg _))
lemma center_bound (N:ℕ) : |Chebyshev.theta (2*(N:ℝ))-Chebyshev.theta (N:ℝ)-(N:ℝ)| ≤ centerError N := by
  have he : Chebyshev.theta (2*(N:ℝ))-Chebyshev.theta (N:ℝ)-(N:ℝ) =
    (Chebyshev.theta (2*(N:ℝ))-2*(N:ℝ))-(Chebyshev.theta (N:ℝ)-(N:ℝ)) := by ring
  rw [he]
  exact (abs_sub _ _).trans (add_le_add (theta_error_le _) (theta_error_le _))
lemma shifted_bound {N q c a : ℕ} (hq:0<q) (ha:a≤⌊log (N:ℝ)⌋₊) (hc:Nat.Coprime (c+a) q) :
    |(∑ n ∈ (Ioc N (2*N)).filter (fun n=>(n+a).Prime ∧ n%q=c%q), log ((n+a:ℕ):ℝ)) -
      (Chebyshev.theta (2*(N:ℝ))-Chebyshev.theta (N:ℝ))/(q.totient:ℝ)| ≤ uniformError N q := by
  have hi := primeResidueInterval_error (x:=(N:ℝ)) (y:=2*(N:ℝ)) (by positivity) (by nlinarith [show (0:ℝ)≤N from Nat.cast_nonneg N]) hq hc
  have hs : (∑ n ∈ (Ioc N (2*N)).filter (fun n=>(n+a).Prime ∧ n%q=c%q), log ((n+a:ℕ):ℝ)) =
    ∑ n ∈ (Ioc N (2*N)).filter (fun n=>n ≡ c [MOD q]), primeLog (n+a) := by
    simp_rw [sum_filter, primeLog, Nat.ModEq]
    apply sum_congr rfl
    intro n hn
    by_cases hp:(n+a).Prime <;> by_cases hm:n%q=c%q <;> simp [hp,hm]
  have hf : ⌊2*(N:ℝ)⌋₊ = 2*N := by rw [show 2*(N:ℝ)=((2*N:ℕ):ℝ) by push_cast; rfl, Nat.floor_natCast]
  rw [Nat.floor_natCast, hf, show 2*(N:ℝ)-(N:ℝ)=(N:ℝ) by ring] at hi
  rw [hs]
  have hφ : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hb : |(N:ℝ)/(q.totient:ℝ) - (Chebyshev.theta (2*(N:ℝ))-Chebyshev.theta (N:ℝ))/(q.totient:ℝ)| ≤ centerError N/(q.totient:ℝ) := by
    rw [←sub_div,abs_div,abs_of_pos hφ]
    apply div_le_div_of_nonneg_right _ hφ.le
    simpa only [abs_sub_comm] using center_bound N
  have ht := abs_sub_le (∑ n ∈ (Ioc N (2*N)).filter (fun n=>n ≡ c [MOD q]), primeLog (n+a))
    ((N:ℝ)/(q.totient:ℝ)) ((Chebyshev.theta (2*(N:ℝ))-Chebyshev.theta (N:ℝ))/(q.totient:ℝ))
  apply (ht.trans (add_le_add hi hb)).trans
  unfold uniformError
  apply add_le_add _ le_rfl
  exact Finset.single_le_sum (fun (b:ℕ) _=>add_nonneg (worstAPError_nonneg (2*(N:ℝ)+b) q) (worstAPError_nonneg ((N:ℝ)+b) q)) (show a∈range (⌊log (N:ℝ)⌋₊+1) from mem_range.mpr (by omega))
end GPYAdapter
