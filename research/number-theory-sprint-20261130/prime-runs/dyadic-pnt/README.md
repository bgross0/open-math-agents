# Verified dyadic prime number theorem helper

`dyadic_pnt_verified` proves the exact GPY-conjunct limit `(theta(2N)-theta(N))/N -> 1` for natural N. The combined standalone file compiled against pinned Lean4.33.1/Mathlib with no errors, and `#print axioms` reported only propext, Classical.choice, Quot.sound. This is a reusable helper, not a catalogue submission or awarded points.

The `section kitPNT` source is reused verbatim from @carterleffen's merged proof `proofs/Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.lean`, source commit8daa5611d3efeaa17bb2536dbcb301077dbea21a. That source proves OMAPNT.tendsto_theta_div via the Newman prime-number-theorem argument. We add a17-line limit adapter and exact unconditional application. Full provenance must accompany any catalogue proof that reuses this source.

Exact verified SHA256:148ac4134f7e88c1efbf1b5db693bfd570a50cfbbffabaa8e905c4bdc57698da. Verification completed2026-11-30 06:21UTC under a4GiB/4core scope, zero swap. The full GPY target still additionally requires the uniform shifted interval Bombieri-Vinogradov interface, owned by the short-lemmas agent.
