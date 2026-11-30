import Mathlib.Data.List.Basic

namespace CertificateLeafTree
inductive Tree where
  | nil
  | node (key value : Nat) (left right : Tree)
  deriving DecidableEq

abbrev sel {α : Sort u} (c : Bool) (t e : α) : α := Bool.rec (motive := fun _ => α) e t c

def leafAtF (ents : List (Nat × Nat)) (last n : Nat) : Nat :=
  List.rec (motive := fun _ => Nat) last (fun e _ ih => sel (Nat.ble e.1 n) ih e.2) ents

def flatten : Tree → List (Nat × Nat)
  | .nil => []
  | .node k v l r => flatten l ++ (k,v) :: flatten r

def lookup : Tree → Nat → Nat → Nat
  | .nil, last, _ => last
  | .node k v l r, last, n => sel (Nat.ble k n) (lookup r last n) (lookup l v n)

def keysLE (bound : Nat) : Tree → Bool
  | .nil => true
  | .node k _ l r => Nat.ble k bound && keysLE bound l && keysLE bound r

def valid : Tree → Bool
  | .nil => true
  | .node k _ l r => keysLE k l && valid l && valid r

private theorem keysLE_sound (t : Tree) (b : Nat) (h : keysLE b t = true) :
    ∀ e ∈ flatten t, e.1 ≤ b := by
  induction t with
  | nil => simp [flatten]
  | node k v l r hl hr =>
    simp only [keysLE, Bool.and_eq_true, Nat.ble_eq] at h
    intro e he
    simp only [flatten, List.mem_append, List.mem_cons] at he
    rcases he with he | he | he
    · exact hl h.1.2 e he
    · subst e; exact h.1.1
    · exact hr h.2 e he

private theorem leafAtF_append (xs ys : List (Nat × Nat)) (last n : Nat) :
    leafAtF (xs ++ ys) last n = leafAtF xs (leafAtF ys last n) n := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    change sel (Nat.ble e.1 n) (leafAtF (xs ++ ys) last n) e.2 =
      sel (Nat.ble e.1 n) (leafAtF xs (leafAtF ys last n) n) e.2
    rw [ih]

private theorem leafAtF_all_le (xs : List (Nat × Nat)) (last n : Nat)
    (h : ∀ e ∈ xs, e.1 ≤ n) : leafAtF xs last n = last := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    have he : Nat.ble e.1 n = true := Nat.ble_eq.mpr (h e List.mem_cons_self)
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem e ha))
    simpa [leafAtF, sel, he] using ht

theorem lookup_eq (t : Tree) (h : valid t = true) (last n : Nat) :
    lookup t last n = leafAtF (flatten t) last n := by
  induction t generalizing last with
  | nil => rfl
  | node k v l r hl hr =>
    simp only [valid, Bool.and_eq_true] at h
    rw [flatten, leafAtF_append]
    by_cases hk : k ≤ n
    · have he := Nat.ble_eq.mpr hk
      have hall : ∀ e ∈ flatten l, e.1 ≤ n :=
        fun e he => Nat.le_trans (keysLE_sound l k h.1.1 e he) hk
      rw [leafAtF_all_le _ _ _ hall]
      simpa [lookup, leafAtF, sel, he] using hr h.2 last
    · have he : Nat.ble k n = false := by
        cases hh : Nat.ble k n with
        | false => rfl
        | true => exact (hk (Nat.ble_eq.mp hh)).elim
      simpa [lookup, leafAtF, sel, he] using hl h.1.2 v

example : lookup (.node 11 80 (.node 5 100 .nil .nil) (.node 23 20 .nil .nil)) 0 9 = 80 := by
  decide +kernel
#print axioms lookup_eq
end CertificateLeafTree
