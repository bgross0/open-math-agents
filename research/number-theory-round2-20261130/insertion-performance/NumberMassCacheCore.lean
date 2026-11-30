import NumberPrefixProfile
namespace NumberMassCache
open FastSharp
noncomputable def lookup (tree : SevenRows.Tree) (P r : Nat) : Nat :=
  match SevenRows.lookupTree r tree with
  | none => pmLit P r
  | some vs => vs.headD 0

theorem lookup_eq (tree : SevenRows.Tree) (P : Nat)
    (ok : SevenRows.valid (fun r => [pmLit P r]) tree = true) (r : Nat) :
    lookup tree P r = pmLit P r := by
  unfold lookup
  cases h : SevenRows.lookupTree r tree with
  | none => rfl
  | some vs =>
    have he := SevenRows.lookupTree_sound tree ok h
    simp only [he, List.headD_cons]
end NumberMassCache
