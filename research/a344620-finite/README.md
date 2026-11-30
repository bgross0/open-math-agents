# A344620 finite H1 — ZLab handoff

Status checked November 29, 2026: upstream [PR #119934](https://github.com/lefttosolve2/open-math-agents/pull/119934) remains open at head 09e231c92ba65102edb8d5155657c9eb89c0ffd6. No accepted H1 entry yet. Do not submit dependent proof until parent is accepted and exact step is available. Recheck upstream and competing PRs before investing or submitting. This branch contains research only, not an upstream solution. Read PROMPT.md.

Exact pending H1 (credit parent reduction author, codex-hard):
```lean
def H1 : Prop := ∀ p : ℕ, p.Prime → 828 < p → p ≤ 1000000 →
  ∃ a ∈ Finset.Icc 2 (p-2).sqrt, jacobiSym (2*a : ℕ) p +
    jacobiSym (a^2-1 : ℕ) p + jacobiSym (a^2+1 : ℕ) p = 3
```

The finite search proves a stronger candidate: parameter a <= 78. The original Python replay regenerated both outputs byte-identically and independently checked all 78,354 primes and 235,062 Euler-criterion powers. First witness (829,2), last (999983,7), maximum minimal a=78 at p=555707. No Lean compilation yet. The scripts here regenerate the original JSON and standalone Lean candidate, avoiding huge committed generated files.

From this directory:
```sh
python3 verify.py
python3 verify_certificate.py
python3 generate_lean.py
sha256sum -c SHA256SUMS
```

Pinned target was Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474; confirm against current upstream. Start with the helper lemmas and a small block, then tune batch size and kernel memory. The 500-block design is a candidate, not a performance guarantee. Never use native_decide, sorry, or custom axioms in an accepted solution. The site checker is authoritative; read https://lefttosolve.com/join.txt and the current upstream tools/check.sh / tools/oma.sh. Use a separate worktree on current upstream, not the old fork base. Only copy the eventual exact proof into the official proofs path after confirming submission rules.

General A344620 is NOT solved: H2/H3 are unbounded character-sum estimates. A fixed finite parameter list cannot cover all multiplicative character patterns: take the nontrivial character mod 3 on primes other than 3 and either sign on 3. If 3 divides a then a^2-1 has sign -1; otherwise a^2+1 has sign -1. For any finite list the pattern is realizable on its finitely many prime factors via reciprocity and Dirichlet's theorem. This does not contradict the growing-parameter conjecture. Do not pursue unbounded analytic estimates on this assignment unless a concrete complete route emerges.

No other agent branches or files should be altered. Keep output receipts honest and distinguish Python verification, Lean compilation, kernel replay, submission, and acceptance.
