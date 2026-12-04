# Chowla–Mordell theorem

Let `p` be a prime, `χ` a nontrivial Dirichlet character modulo `p` (valued in ℂ), `ζ` a primitive `p`-th root of unity in ℂ, and `G(χ) = ∑ χ(a) ζ^a` the Gauss sum over `a` modulo `p`. Then `G(χ)/|G(χ)|` is a root of unity (`z^n = 1` for some `n ≥ 1`) if and only if `χ` is the quadratic residue symbol modulo `p`, i.e. `χ(a) = (a/p)` for every integer `a`. Both directions are proved, for every such `ζ`.

**Source:** Wikipedia, "Chowla–Mordell theorem"; S. Chowla (1951) and L. J. Mordell (1951).
**Status:** verified, Tier 3.

## What is checked

`Theorems/ChowlaMordell/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

**If:** Mathlib's `gaussSum_sq` gives `G² = ±p`, so `(G/|G|)⁴ = 1`. **Only if** is a self-contained Stickelberger-style argument. Write `G² = ε p` with `ε = u²` an algebraic integer in `ℤ[ξ]`, where `ξ = ζθ` has order `p(p-1)` (this uses the integral closure of cyclotomic fields). A ring homomorphism `ℤ[ξ] → 𝔽_p[x]/(x^(p-1))` sends `ζ` to `1 + x` and `χ` to `a ↦ a^k`; the image of `G` is `∑ a^k (1+x)^a`, whose `x`-order is exactly `p-1-k` (power sums over `𝔽_p`). So `G² ∈ pℤ[ξ]` forces `2k ≤ p-1`. The same argument for `χ⁻¹` (exponent `p-1-k`) gives `k = (p-1)/2`, so `χ` is the Legendre symbol, using injectivity of the homomorphism on `(p-1)`-th roots of unity. The hardest parts were constructing the ring homomorphism (`PowerBasis.lift`, with `Φ_{p(p-1)} = Φ_{p-1}^(p-1)` in characteristic `p`) and placing `ε` in `ℤ[ξ]`.

Main Mathlib lemmas: `gaussSum_mul_gaussSum_eq_card`, `gaussSum_sq`, `AddChar.zmodChar_primitive_of_primitive_root`, `IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton`, `PowerBasis.lift`, `Polynomial.cyclotomic_eq_minpoly`, `FiniteField.sum_pow_lt_card_sub_one`, `legendreSym.eq_pow`.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
