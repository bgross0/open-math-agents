# Insertion certificate performance helpers

These are small kernel-checked research components, not accepted catalogue solutions.

`LeafTree.lean` supplies a balanced-search-compatible tree, literal Boolean validity checker, and exact equivalence to the certificate's existing `FastSharp.leafAtF` definition. Validity requires every left-subtree key to be at most the node key, recursively; no stronger hypothesis is silently assumed. `lookup_eq` has only `propext` and `Quot.sound` as axioms. A concrete three-node lookup evaluates with `decide +kernel`. Copy its namespace into the certificate, excluding the import, example and axiom-print command; the local `leafAtF` is definitionally equal to the original.

`StableSort.lean` proves stable merge-sort equality for arbitrary natural-number keys, then specializes to exact replicas of the original `FastSharp.insCand`/`sortCands` bodies. Ties retain their original order. Its axioms are the standard three. This is a logical interface only: direct kernel evaluation of the imported library `List.mergeSort` got stuck even on a three-element input. The final tie test rewrites through the checked equality and evaluates insertion sort. Do not represent this as a benchmark-ready computational replacement.

Read-only diagnosis found that `decide +kernel` creates a separately checked auxiliary lemma per call (`Lean/Elab/Tactic/Decide.lean`), and Lean additionally extracts nested proofs from `def` declarations (`Lean/Elab/PreDefinition/Basic.lean`, `Lean/Meta/AbstractNestedProofs.lean`). Merely grouping existing branch definitions into local lets therefore does not guarantee a shared kernel reduction cache. No custom metaprogram or unsupported axiom was added to either helper.

NT owns expensive benchmarking and full certificate integration. First50 baseline/direct-frontier/cache timings were reported by NT; finite's operation counts favor balanced leaf lookup over sorting, but no runtime speedup is claimed by this component receipt.

The Fermat prefilter checks divisibility by 3, 5, and 7 before modular
exponentiation, preserving the original predicate exactly. Its generic lemma
and integration fixture both compile with only propext and Quot.sound.
`apply_fermat_prefilter.py INPUT OUTPUT` applies the checked source change; it
adds 2,344 bytes to the archived q31 candidate. Full certificate acceptance and
runtime improvement remain unverified. Original evaluator definitions and
proofs in the fixture retain attribution to @i-kacba.

The stronger trial-filter experiment changes both reference and fast filters
to test divisors through 47. Its prime-inclusion lemma compiles, but the full
support prefix was killed at the 6 GiB memory limit before table validation.
It is rejected for this sprint, and is not an accepted certificate. The source
generator and failure receipt preserve the experiment without claiming a proof.

## Restricted initialization

`SingletonInv.lean` proves the exact search invariant for `insert q R` when every member of `R` exceeds the initial horizon and `q` is at or below it. The proof compiled with only the three standard axioms; the receipt and log are included. This permits the existing certificate to start at the known singleton prefix. The q23 and q47 restricted numerical starts passed separate kernel diagnostics; q31 has a 272-branch dependency closure. Exact catalogue proofs and official checks are being handled separately.
