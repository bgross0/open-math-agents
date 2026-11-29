import PebblingReduction
import PebblingFlow

/-! Local replay and axiom checks for the exact scheduler and its reduction. -/
namespace OMA.PebblingFlow
theorem scheduled : OMA.R_PebblingNumberConjecture_pebbling_number_conjecture_R1.H1 := by
  intro V _ _ G D T F edges bal
  exact realize_flow (G:=G) D T F edges bal
end OMA.PebblingFlow
#print axioms OMA.PebblingFlow.scheduled
#print axioms OMA.PebblingFlow.count_path
#print axioms OMA.PebblingFlow.reachable_demand_iff
#print axioms OMA.R_PebblingNumberConjecture_pebbling_number_conjecture_R1.main
