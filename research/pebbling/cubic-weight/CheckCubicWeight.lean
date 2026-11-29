import PendantThreshold

/-!
# Reproduce the pendant-cube proof

Use the formal-conjectures checkout at
9097e2f90e66d2f6244209cb1c07f7120d17ec53 with its pinned Mathlib and
Lean 4.33.1. Build FormalConjectures.Wikipedia.PebblingNumberConjecture.
From that checkout run lake env sh, set D to the absolute directory
containing these Lean files, then run the following in that shell.

    export LEAN_PATH="$D:$LEAN_PATH"
    for m in CubicWeights CubicDelivery CubicMoves PendantCube CubicDemand PendantThreshold CheckCubicWeight
    do
      lean -j 1 -DwarningAsError=true -R "$D" -o "$D/$m.olean" "$D/$m.lean" || exit 1
      leanchecker --verbose "$m" || exit 1
    done

The capstone quantifies over finite coordinate sets, every natural-valued
distribution, and ordinary legal pebbling paths on the finite undirected
graph. The sum uses the graph distance returned by SimpleGraph.dist. The final
IsGreatest theorem covers every positive target demand and proves sharpness.
-/
#print axioms OMA.CubicWeights.facet_identity
#print axioms OMA.CubicWeights.chung
#print axioms OMA.CubicWeights.Delivers.sound
#print axioms OMA.CubicWeights.distance_to_leaf
#print axioms OMA.CubicWeights.yang_yerger_zhou_conjecture_two

#print axioms OMA.CubicWeights.trace_subpile
#print axioms OMA.CubicWeights.extra_pebbles
#print axioms OMA.CubicWeights.exact_demand_threshold
