import Mathlib

/-!
# Chowla–Mordell theorem — statement A (Noether)

Source (issue TuriMath/chowla-mordell-theorem#1, Wikipedia "Chowla–Mordell theorem"):
> If p is a prime number, χ a nontrivial Dirichlet character modulo p, and
> G(χ) = ∑ χ(a) ζ^a, where ζ is a primitive p-th root of unity in the complex numbers,
> then G(χ)/|G(χ)| is a root of unity if and only if χ is the quadratic residue symbol
> modulo p.
-/

namespace TuriMath.ChowlaMordell.A

open Complex

/-- The Gauss sum `G(χ) = ∑_{a mod p} χ(a) ζ^a`. The sum runs over all residues
`a : ZMod p`; `ζ ^ a.val` is `ζ^a` for the representative `0 ≤ a.val < p`, well defined
because `ζ ^ p = 1`. `χ a = 0` when `p ∣ a` (Mathlib's `MulChar` convention). -/
noncomputable def G {p : ℕ} [NeZero p] (χ : DirichletCharacter ℂ p) (ζ : ℂ) : ℂ :=
  ∑ a : ZMod p, χ a * ζ ^ a.val

/-- **Chowla–Mordell theorem.**

Mapping from the source quote to the Lean:
* "p is a prime number" — `p : ℕ` with `[Fact p.Prime]` (no oddness assumed: the source
  statement says "prime"; mod 2 there is no nontrivial character, so nothing changes).
* "χ a nontrivial Dirichlet character modulo p" — `χ : DirichletCharacter ℂ p`, `χ ≠ 1`.
  Values in ℂ because G(χ) is a complex number.
* "ζ a primitive p-th root of unity in the complex numbers" — `ζ : ℂ`,
  `IsPrimitiveRoot ζ p`; arbitrary, quantified universally.
* "G(χ) = ∑ χ(a) ζ^a" — `G χ ζ` above, sum over `a : ZMod p`.
* "G(χ)/|G(χ)|" — `G χ ζ / (‖G χ ζ‖ : ℂ)`, `‖·‖` the complex absolute value.
  (|G(χ)| = √p ≠ 0 is a fact, not a hypothesis; no nonvanishing is assumed.)
* "is a root of unity" — `∃ n : ℕ, 0 < n ∧ (G χ ζ / ‖G χ ζ‖) ^ n = 1`.
* "if and only if" — `↔`.
* "χ is the quadratic residue symbol modulo p" — `χ` agrees with the Legendre symbol
  `legendreSym p a` (cast to ℂ) at every integer `a`. Since a Dirichlet character mod p
  is determined by its values on `ZMod p`, and every residue is the image of an integer,
  this says `χ = (·/p)` as characters.
-/
def Statement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (χ : DirichletCharacter ℂ p) (ζ : ℂ),
    χ ≠ 1 → IsPrimitiveRoot ζ p →
      ((∃ n : ℕ, 0 < n ∧ (G χ ζ / (‖G χ ζ‖ : ℂ)) ^ n = 1) ↔
        ∀ a : ℤ, χ (a : ZMod p) = (legendreSym p a : ℂ))

/-! ## Sanity section

The hypotheses (`p` prime, `χ ≠ 1`, `ζ` primitive `p`-th root of unity) can all hold at
once: take `p = 3`, `χ` the quadratic character mod 3 with values in ℂ, and
`ζ = exp(2πi/3)`. -/

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The quadratic character mod 3, valued in ℂ. -/
noncomputable def χ₃ : DirichletCharacter ℂ 3 :=
  (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)

example : ∃ (χ : DirichletCharacter ℂ 3) (ζ : ℂ), χ ≠ 1 ∧ IsPrimitiveRoot ζ 3 := by
  refine ⟨χ₃, Complex.exp (2 * Real.pi * Complex.I / 3), ?_, ?_⟩
  · intro h
    have h2 : χ₃ (2 : ZMod 3) = 1 := by
      rw [h]; exact MulChar.one_apply (by decide)
    have : quadraticChar (ZMod 3) (2 : ZMod 3) = -1 := by decide
    simp [χ₃, MulChar.ringHomComp_apply, this] at h2
    norm_num at h2
  · exact Complex.isPrimitiveRoot_exp 3 (by norm_num)

end TuriMath.ChowlaMordell.A
