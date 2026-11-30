# Prime factor list certificate helper

`SprintCertificates.prime_factor_list_certificate` proves that if a list of primes multiplies to `N`, and each listed prime `q` satisfies `d ∣ q - 1`, then every prime divisor `p` of `N` satisfies `d ∣ p - 1`. The list may contain repeated prime factors. The proof uses induction, prime divisibility of a product, and equality of a prime divisor of a prime.

The standalone helper compiled under the pinned Lean/Mathlib environment with exit0. Its axiom print reports only propext, Classical.choice, and Quot.sound. It contains no sorry, native_decide, custom axioms, or custom tactics. This is a reusable checked helper, not an official catalogue acceptance or a submitted solution.

It was prepared for the finite agent's bounded Kourovka certificate target. The desk then revealed an existing active lead with the same finite witness plan, so target development stopped without duplicating that proof. No target claim or external coordination message was sent by this agent.
