import Mathlib.Data.List.Sort

namespace CertificateStableSort
variable {α : Type} (key : α → Nat)

abbrev sel {β : Sort u} (c : Bool) (t e : β) : β := Bool.rec (motive := fun _ => β) e t c

def insert (a : α) (xs : List α) : List α :=
  List.rec (motive := fun _ => List α) [a]
    (fun b bs ih => sel (Nat.ble (key a) (key b)) (a :: b :: bs) (b :: ih)) xs

def insertionSort (xs : List α) : List α :=
  List.rec (motive := fun _ => List α) [] (fun a _ ih => insert key a ih) xs

private theorem insert_split (a : α) (xs ys : List α)
    (before : ∀ b ∈ xs, ¬ key a ≤ key b)
    (after : ∀ b ∈ ys, key a ≤ key b) :
    insert key a (xs ++ ys) = xs ++ a :: ys := by
  induction xs with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b bs =>
      have h : Nat.ble (key a) (key b) = true := by simp [after b (by simp)]
      simp [insert, sel, h]
  | cons b bs ih =>
    have h : Nat.ble (key a) (key b) = false := by
      cases he : Nat.ble (key a) (key b) with
      | false => rfl
      | true => exact (before b (List.mem_cons_self) (Nat.ble_eq.mp he)).elim
    have hi := ih (fun c hc => before c (by simp [hc]))
    simpa [insert, sel, h] using congrArg (List.cons b) hi

theorem mergeSort_eq (xs : List α) :
    xs.mergeSort (fun a b => Nat.ble (key a) (key b)) = insertionSort key xs := by
  have trans : ∀ a b c : α, Nat.ble (key a) (key b) →
      Nat.ble (key b) (key c) → Nat.ble (key a) (key c) := by
    intro a b c hab hbc
    simp only [Nat.ble_eq] at *
    exact Nat.le_trans hab hbc
  have total : ∀ a b : α, Nat.ble (key a) (key b) || Nat.ble (key b) (key a) := by
    intro a b
    simp only [Bool.or_eq_true, Nat.ble_eq]
    exact Nat.le_total _ _
  induction xs with
  | nil => simp [insertionSort]
  | cons a xs ih =>
    obtain ⟨l₁, l₂, h₁, h₂, hbefore⟩ := List.mergeSort_cons trans total a xs
    have sorted := List.pairwise_mergeSort trans total (a :: xs)
    rw [h₁] at sorted
    have hafter : ∀ b ∈ l₂, key a ≤ key b := by
      have tail := (List.pairwise_append.mp sorted).2.1
      simpa only [Nat.ble_eq] using (List.pairwise_cons.mp tail).1
    have hb : ∀ b ∈ l₁, ¬ key a ≤ key b := by
      intro b hb hab
      have h := hbefore b hb
      have he := Nat.ble_eq.mpr hab
      simp [he] at h
    change _ = insert key a (insertionSort key xs)
    rw [← ih, h₂, insert_split key a l₁ l₂ hb hafter, h₁]

end CertificateStableSort
#print axioms CertificateStableSort.mergeSort_eq

-- Exact replicas of the original FastSharp candidate type and sorting definitions.
-- In the full certificate retain its existing definitions and add only the last
-- definition and theorem below, after the generic CertificateStableSort section.
namespace FastSharp
abbrev Cand := Nat × List Nat × Nat
abbrev sel {α : Sort u} (c : Bool) (t e : α) : α := Bool.rec (motive := fun _ => α) e t c

def insCand (x : Cand) (l : List Cand) : List Cand :=
  List.rec (motive := fun _ => List Cand) [x]
    (fun y ys ih => sel (Nat.ble x.1 y.1) (x :: y :: ys) (y :: ih)) l

def sortCands (cs : List Cand) : List Cand :=
  List.rec (motive := fun _ => List Cand) [] (fun x _ ih => insCand x ih) cs

def sortCandsMerge (cs : List Cand) : List Cand :=
  cs.mergeSort (fun a b => Nat.ble a.1 b.1)

theorem sortCandsMerge_eq (cs : List Cand) : sortCandsMerge cs = sortCands cs :=
  CertificateStableSort.mergeSort_eq (fun c : Cand => c.1) cs

example : sortCandsMerge [(2, [9], 0), (1, [4], 0), (2, [7], 1)] =
    [(1, [4], 0), (2, [9], 0), (2, [7], 1)] := by
  rw [sortCandsMerge_eq]
  decide +kernel
end FastSharp
#print axioms FastSharp.sortCandsMerge_eq
