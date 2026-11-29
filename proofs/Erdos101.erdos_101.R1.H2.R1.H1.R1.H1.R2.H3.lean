import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R2
import Mathlib

/-! The affine-subspace exclusion includes the whole plane. The grid on y = x³
realizes the hypotheses at arbitrarily large scales. NonEstSpes and
justusklocke-cloud documented the parent obstruction (issue 46165). Issue 53880
uses the same two parameter ranges for a three-colour variant.
The fiber count is from DPS0340's PR 48208. The determinant criterion is from
the merged R1.H2.R2.H1 proof. The ring equivalence below is also reused. -/
namespace OMA.CubicGrid

open EuclideanGeometry MvPolynomial Finset
open scoped Classical BigOperators Polynomial

private lemma eq_of_fst_snd_eq {S : Finset ℝ²} {T : Finset (S × S × S)}
    (hinj : (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]))
    {e1 e2 : S × S × S} (h1 : e1 ∈ T) (h2 : e2 ∈ T)
    (hx : e1.1 = e2.1) (hy : e1.2.1 = e2.2.1) : e1 = e2 :=
  hinj (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h2) (by dsimp only; rw [hx, hy])

theorem l1_first_coord_cherry :
    ∀ δ : ℝ, 0 < δ →
      ∀ (S : Finset ℝ²) (T : Finset (S × S × S)),
        (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
        δ * (S.card : ℝ) ^ 2 ≤ T.card →
        (∀ x : S, (T.filter (fun e => e.1 = x)).card ≤ S.card) ∧
        δ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ x : S, ((T.filter (fun e => e.1 = x)).card : ℝ) ^ 2 := by
  intro δ hδ S T hinj hT
  have hcap : ∀ x : S, (T.filter (fun e => e.1 = x)).card ≤ S.card := fun x => by
    let Fx := T.filter (fun e => e.1 = x)
    let f : S × S × S → S := fun e => e.2.1
    have hmaps : (Fx : Set (S × S × S)).MapsTo f ((Finset.univ : Finset S) : Set S) :=
      fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)
    have hfi : (Fx : Set (S × S × S)).InjOn f := by
      intro e1 he1 e2 he2 heq
      obtain ⟨h1T, hx1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he1)
      obtain ⟨h2T, hx2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he2)
      exact eq_of_fst_snd_eq hinj h1T h2T (hx1.trans hx2.symm) heq
    calc
      Fx.card ≤ (Finset.univ : Finset S).card := Finset.card_le_card_of_injOn f hmaps hfi
      _ = Fintype.card S := Finset.card_univ
      _ = S.card := Fintype.card_coe S
  refine ⟨hcap, ?_⟩
  rcases Nat.eq_zero_or_pos S.card with hSz | hSpos
  · simp only [hSz, Nat.cast_zero]
    have : δ ^ 2 * (0 : ℝ) ^ 3 = 0 := by ring
    rw [this]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSR_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hsum_nat : ∑ x : S, (T.filter (fun e => e.1 = x)).card = T.card := by
    have h1 : ∀ x ∈ (Finset.univ : Finset S), (T.filter (fun e => e.1 = x)).card =
        ∑ e ∈ T, if e.1 = x then 1 else 0 := fun x _ => Finset.card_filter _ _
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ e ∈ T, (∑ x : S, if e.1 = x then 1 else 0) = 1 := fun _ _ => by simp
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_one]
  have hsum : ∑ x : S, ((T.filter (fun e => e.1 = x)).card : ℝ) = (T.card : ℝ) := by
    exact_mod_cast hsum_nat
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset S) (fun _ => (1 : ℝ))
    (fun x => ((T.filter (fun e => e.1 = x)).card : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    nsmul_eq_mul, mul_one] at hcs
  rw [hsum] at hcs
  have hmul : (S.card : ℝ) * (δ ^ 2 * (S.card : ℝ) ^ 3) ≤
      (S.card : ℝ) * ∑ x : S, ((T.filter (fun e => e.1 = x)).card : ℝ) ^ 2 := by
    calc
      (S.card : ℝ) * (δ ^ 2 * (S.card : ℝ) ^ 3) = (δ * (S.card : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ (T.card : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hT 2
      _ ≤ (S.card : ℝ) * ∑ x : S, ((T.filter (fun e => e.1 = x)).card : ℝ) ^ 2 := hcs
  exact le_of_mul_le_mul_left hmul hSR_pos

theorem curve101_mem_line_iff (x y p : EuclideanSpace ℝ (Fin 2)) (hxy : x ≠ y) :
    p ∈ line[ℝ, x, y] ↔
      (y 1 - x 1) * (p 0 - x 0) - (y 0 - x 0) * (p 1 - x 1) = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, rfl⟩
    simp [AffineMap.lineMap_apply]
    ring
  · intro h
    by_cases hu : y 0 - x 0 = 0
    · have hw : y 1 - x 1 ≠ 0 := by
        intro hw
        apply hxy
        ext i
        fin_cases i
        · simp; linarith
        · simp; linarith
      refine ⟨(p 1 - x 1) / (y 1 - x 1), ?_⟩
      ext i
      fin_cases i
      · simp [AffineMap.lineMap_apply]
        rw [hu] at h
        have : p 0 - x 0 = 0 := by
          rcases mul_eq_zero.mp (by linarith : (y 1 - x 1) * (p 0 - x 0) = 0) with h1 | h1
          · exact absurd h1 hw
          · exact h1
        rw [hu]; simp; linarith
      · simp [AffineMap.lineMap_apply]
        field_simp
        ring
    · refine ⟨(p 0 - x 0) / (y 0 - x 0), ?_⟩
      ext i
      fin_cases i
      · simp [AffineMap.lineMap_apply]
        field_simp
        ring
      · simp [AffineMap.lineMap_apply]
        field_simp
        linear_combination h

noncomputable def cubic : MvPolynomial (Fin 2) ℝ := X 1 - X 0 ^ 3

-- Bivariate polynomial equivalence from the merged R1.H2.R1.H1.R1.H1.R1.H1 proof.
private noncomputable def toPPFun : MvPolynomial (Fin 2) ℝ →+* Polynomial (Polynomial ℝ) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
    (fun i => if i = 0 then Polynomial.C Polynomial.X else Polynomial.X)

private noncomputable def fromPPFun : Polynomial (Polynomial ℝ) →+* MvPolynomial (Fin 2) ℝ :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
    (MvPolynomial.X 1)

private noncomputable def toPP : MvPolynomial (Fin 2) ℝ ≃+* Polynomial (Polynomial ℝ) where
  toFun := toPPFun
  invFun := fromPPFun
  left_inv := fun P => by
    have hcomp : fromPPFun.comp toPPFun = RingHom.id (MvPolynomial (Fin 2) ℝ) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [toPPFun, fromPPFun]
      · intro i; fin_cases i <;> simp [toPPFun, fromPPFun]
    exact congrArg (fun f => f P) hcomp
  right_inv := fun P => by
    have hcomp : toPPFun.comp fromPPFun = RingHom.id (Polynomial (Polynomial ℝ)) := by
      apply Polynomial.ringHom_ext'
      · apply Polynomial.ringHom_ext'
        · ext r; simp [toPPFun, fromPPFun]
        · simp [toPPFun, fromPPFun]
      · simp [toPPFun, fromPPFun]
    exact congrArg (fun f => f P) hcomp
  map_mul' := toPPFun.map_mul
  map_add' := toPPFun.map_add

lemma cubic_irred : Irreducible cubic := by
  apply (MulEquiv.irreducible_iff toPP.toMulEquiv).mp
  change Irreducible (toPPFun cubic)
  have h : toPPFun cubic = Polynomial.X - Polynomial.C ((Polynomial.X : ℝ[X]) ^ 3) := by
    simp [toPPFun,cubic]
  rw [h]; exact Polynomial.irreducible_X_sub_C _

lemma cubic_degree : cubic.totalDegree = 3 := by
  rw [cubic, sub_eq_add_neg, totalDegree_add_eq_right_of_totalDegree_lt] <;>
    simp [totalDegree_X_pow, totalDegree_X]

lemma cubic_line_bound (p v : ℝ²) (t₀ : ℝ)
    (h : eval (fun i => p i+t₀*v i) cubic ≠ 0) (R : Finset ℝ) :
    (R.filter (fun t => eval (fun i => p i+t*v i) cubic = 0)).card ≤ 3 := by
  let A (i : Fin 2) : ℝ[X] := Polynomial.C (p i) + Polynomial.X * Polynomial.C (v i)
  let g := A 1 - A 0 ^ 3
  have heval (t : ℝ) : g.eval t = eval (fun i => p i+t*v i) cubic := by simp [g,A,cubic]; ring
  have hne : g ≠ 0 := by intro hz; apply h; rw [← heval, hz]; simp
  have hA (i : Fin 2) : (A i).natDegree ≤ 1 := by
    exact Polynomial.natDegree_add_le_of_degree_le (by simp)
      (by simpa using (Polynomial.natDegree_mul_le (p := (Polynomial.X : ℝ[X])) (q := Polynomial.C (v i))))
  have hdeg : g.natDegree ≤ 3 := by
    apply (Polynomial.natDegree_sub_le _ _).trans
    exact max_le ((hA 1).trans (by decide))
      ((Polynomial.natDegree_pow_le).trans (by have := hA 0; omega))
  have hsub : R.filter (fun t => eval (fun i => p i+t*v i) cubic = 0) ⊆ g.roots.toFinset := by
    intro t ht
    apply Multiset.mem_toFinset.mpr
    exact (Polynomial.mem_roots hne).mpr ((heval t).trans (mem_filter.mp ht).2)
  exact (card_le_card hsub).trans (g.roots.toFinset_card_le.trans (g.card_roots'.trans hdeg))

noncomputable def pt (x : ℝ) : ℝ² := !₂[x,x^3]

lemma pt_x (x : ℝ) : pt x 0 = x := rfl
lemma pt_y (x : ℝ) : pt x 1 = x^3 := rfl

lemma on_secant {a b : ℝ} (hab : a ≠ b) (x : ℝ) :
    pt x ∈ line[ℝ,pt a,pt b] ↔ x = a ∨ x = b ∨ x = -(a+b) := by
  have hne : pt a ≠ pt b := fun e => hab (congrArg (fun z : ℝ² => z 0) e)
  rw [curve101_mem_line_iff _ _ _ hne]
  simp only [pt_x,pt_y]
  rw [show (b^3-a^3)*(x-a) - (b-a)*(x^3-a^3) =
    (a-b)*(x-a)*(x-b)*(x+(a+b)) by ring]
  simp only [mul_eq_zero, sub_eq_zero, hab, false_or, add_eq_zero_iff_eq_neg, or_assoc]

lemma secant_injective {m a b u v : ℝ} (ha : 0 < a) (ha' : a ≤ m) (hb : m < b)
    (hu : 0 < u) (hu' : u ≤ m) (hv : m < v)
    (he : line[ℝ,pt a,pt b] = line[ℝ,pt u,pt v]) : a = u ∧ b = v := by
  have hne : a ≠ b := by linarith
  have hne' : u ≠ v := by linarith
  have hmem (x : ℝ) (hx : x = u ∨ x = v) : x = a ∨ x = b ∨ x = -(a+b) := by
    apply (on_secant hne _).mp
    rw [he, on_secant hne']; tauto
  have hu0 := hmem u (Or.inl rfl)
  have hv0 := hmem v (Or.inr rfl)
  constructor <;> rcases hu0 with h|h|h <;> rcases hv0 with h'|h'|h' <;> linarith


noncomputable def sample (m : ℕ) : Finset ℝ² :=
  (Icc (-(3 * (m : ℤ))) (2 * (m : ℤ))).image (fun z : ℤ => pt (z : ℝ))

lemma sample_card {m : ℕ} (hm : 0 < m) : (sample m).card ≤ 6*m := by
  apply card_image_le.trans
  rw [Int.card_Icc]
  omega

lemma point_mem {m : ℕ} (z : ℤ) (lo : -(3*(m : ℤ)) ≤ z) (hi : z ≤ 2*(m : ℤ)) :
    pt (z : ℝ) ∈ sample m := mem_image.mpr ⟨z,mem_Icc.mpr ⟨lo,hi⟩,rfl⟩

def leftParam {m : ℕ} (a : Fin m) : ℤ := a.val+1
def rightParam {m : ℕ} (b : Fin m) : ℤ := (m : ℤ)+b.val+1

lemma param_bounds {m : ℕ} (a b : Fin m) :
    0 < leftParam a ∧ leftParam a ≤ m ∧ (m : ℤ) < rightParam b ∧ rightParam b ≤ 2*(m : ℤ) := by
  have := a.isLt
  have := b.isLt
  dsimp [leftParam,rightParam]
  omega

noncomputable def triple {m : ℕ} (z : Fin m × Fin m) : sample m × sample m × sample m := by
  have h := param_bounds z.1 z.2
  exact (⟨pt (leftParam z.1), point_mem _ (by omega) (by omega)⟩,
    ⟨pt (rightParam z.2), point_mem _ (by omega) (by omega)⟩,
    ⟨pt ((-(leftParam z.1 + rightParam z.2) : ℤ) : ℝ), point_mem _ (by omega) (by omega)⟩)

lemma pair_inj {m : ℕ} {z w : Fin m × Fin m}
    (h : line[ℝ,((triple z).1 : ℝ²),((triple z).2.1 : ℝ²)] =
      line[ℝ,((triple w).1 : ℝ²),((triple w).2.1 : ℝ²)]) : z = w := by
  obtain ⟨ha,ha',hb,_⟩ := param_bounds z.1 z.2
  obtain ⟨hu,hu',hv,_⟩ := param_bounds w.1 w.2
  have hab := secant_injective (m := (m : ℝ)) (by exact_mod_cast ha) (by exact_mod_cast ha')
    (by exact_mod_cast hb) (by exact_mod_cast hu) (by exact_mod_cast hu') (by exact_mod_cast hv) h
  have he1 : leftParam z.1 = leftParam w.1 := by exact_mod_cast hab.1
  have he2 : rightParam z.2 = rightParam w.2 := by exact_mod_cast hab.2
  dsimp [leftParam,rightParam] at he1 he2
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

noncomputable def triples (m : ℕ) : Finset (sample m × sample m × sample m) :=
  univ.image triple

lemma lines_inj (m : ℕ) :
    (triples m : Set (sample m × sample m × sample m)).InjOn
      (fun t => line[ℝ,(t.1 : ℝ²),(t.2.1 : ℝ²)]) := by
  intro x hx y hy hxy
  obtain ⟨z,_,rfl⟩ := mem_image.mp hx
  obtain ⟨w,_,rfl⟩ := mem_image.mp hy
  exact congrArg triple (pair_inj hxy)

lemma triples_card (m : ℕ) : (triples m).card = m^2 := by
  rw [triples, card_image_of_injective]
  · simp [pow_two]
  · intro z w h
    apply pair_inj
    rw [h]

lemma triple_col {m : ℕ} (t : sample m × sample m × sample m) (ht : t ∈ triples m) :
    (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
    (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
    Collinear ℝ ({(t.1 : ℝ²),(t.2.1 : ℝ²),(t.2.2 : ℝ²)} : Set ℝ²) := by
  obtain ⟨z,_,rfl⟩ := mem_image.mp ht
  obtain ⟨ha,ha',hb,_⟩ := param_bounds z.1 z.2
  have hab : leftParam z.1 ≠ rightParam z.2 := by omega
  have hac : leftParam z.1 ≠ -(leftParam z.1+rightParam z.2) := by omega
  have hbc : rightParam z.2 ≠ -(leftParam z.1+rightParam z.2) := by omega
  simp only [triple,pt_x]
  refine ⟨by exact_mod_cast hab, by exact_mod_cast hac, by exact_mod_cast hbc, ?_⟩
  apply collinear_triple_of_mem_affineSpan_pair (left_mem_affineSpan_pair ℝ _ _)
    (right_mem_affineSpan_pair ℝ _ _)
  apply (on_secant (by exact_mod_cast hab) _).mpr
  right; right; push_cast; rfl

end OMA.CubicGrid

open EuclideanGeometry MvPolynomial Finset OMA.CubicGrid
open scoped Classical BigOperators

theorem OMA.disproof : ¬ OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R2.H3 := by
  intro H
  obtain ⟨N,hN⟩ := H 3 (1/36) (by norm_num)
  let m := N+1
  have hm : 0 < m := by dsimp [m]; omega
  have hs := sample_card hm
  have hd : (1/36 : ℝ) * ((6*m : ℕ) : ℝ)^2 ≤ (triples m).card := by
    rw [triples_card]; push_cast; nlinarith
  have hd' : (1/36 : ℝ) * ((sample m).card : ℝ)^2 ≤ (triples m).card := by
    apply le_trans _ hd
    gcongr
  obtain ⟨hc,he⟩ := l1_first_coord_cherry _ (by norm_num) _ _ (lines_inj m) hd'
  have hzero (q : ℝ²) (hq : q ∈ sample m) : eval (fun i => q i) cubic = 0 := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp hq
    simp [cubic,pt_x,pt_y]
  obtain ⟨e,r,α,β,γ,f,g,h,hr,_,_,_,_,_,_,_,_,_,_,_,hsep,_⟩ :=
    hN (6*m) (by dsimp [m]; omega) (sample m) hs cubic cubic_irred (by rw [cubic_degree]; decide)
      cubic_degree.le hzero cubic_line_bound (triples m) hd (lines_inj m) triple_col hc he
  have h0 : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨by linarith,hr⟩
  have hr2 : r/2 ∈ Set.Ioo (-r) r := ⟨by linarith,by linarith⟩
  have hne : (!₂[0, α 0] : ℝ²) ≠ !₂[r/2, α (r/2)] := by
    intro hEq
    have hh : (0 : ℝ) = r/2 := congrArg (fun x : ℝ² => x 0) hEq
    linarith
  exact hsep ⊤ _ _ (!₂[0,β 0]) hne (by simp) (by simp) (by simp)
    0 h0 (r/2) hr2 0 h0 (Or.inl ⟨rfl,rfl,Or.inl rfl⟩)
