import Mathlib

/-!
# Chowla–Mordell theorem — statement B (Gauss, blind formalizer B)

Source (Wikipedia, "Chowla–Mordell theorem", *Statement*), quoted in TuriMath/chowla-mordell-theorem#1:

> If `p` is a prime number, `χ` a nontrivial Dirichlet character modulo `p`, and
> `G(χ) = ∑ χ(a) ζ^a` where `ζ` is a primitive `p`-th root of unity in the complex numbers, then
> `G(χ)/|G(χ)|` is a root of unity if and only if `χ` is the quadratic residue symbol modulo `p`.

This version is deliberately elementary: a Dirichlet character is the classical number-theory
object, a function `χ : ℤ → ℂ` (not Mathlib's `MulChar`/`DirichletCharacter`), and the quadratic
residue symbol is written out by cases (not `legendreSym`/`quadraticChar`).

## Line-by-line mapping
* "`p` is a prime number"                      ↦ `p : ℕ`, `p.Prime`
* "`χ` a Dirichlet character modulo `p`"        ↦ `χ : ℤ → ℂ` with the three classical axioms:
    periodic mod `p` (`χ (a + p) = χ a`), completely multiplicative (`χ (a * b) = χ a * χ b`),
    and `χ a = 0 ↔ p ∣ a` (i.e. `χ a = 0` exactly when `gcd(a, p) > 1`).
    (`χ 1 = 1` follows: `χ 1 = χ 1 ^ 2` and `χ 1 ≠ 0`.)
* "nontrivial"                                 ↦ `∃ a, χ a ≠ 0 ∧ χ a ≠ 1` (not the principal character)
* "`ζ` a primitive `p`-th root of unity in ℂ"   ↦ `ζ : ℂ`, `IsPrimitiveRoot ζ p`
* "`G(χ) = ∑ χ(a) ζ^a`"                         ↦ `G p ζ χ = ∑ a ∈ Finset.range p, χ a * ζ ^ a`
    (sum over the residues `a = 0, 1, …, p-1`; the `a = 0` term is `0`)
* "`|G(χ)|`"                                   ↦ `‖G p ζ χ‖` (complex absolute value), cast to `ℂ`
* "`G/|G|` is a root of unity"                 ↦ `∃ n : ℕ, 0 < n ∧ (G / ‖G‖) ^ n = 1`
* "`χ` is the quadratic residue symbol mod `p`" ↦ `∀ a : ℤ, χ a = QRSymbol p a`, where
    `QRSymbol p a` is `0` if `p ∣ a`, `1` if `a` is a nonzero square mod `p`, and `-1` otherwise.
* "if and only if"                             ↦ `↔`
-/

namespace TuriMath.ChowlaMordell.B

open Classical in
/-- The quadratic residue symbol `(a / p)`, written out by cases:
`0` if `p ∣ a`; `1` if `a ≡ x² (mod p)` for some integer `x`; `-1` otherwise. -/
noncomputable def QRSymbol (p : ℕ) (a : ℤ) : ℂ :=
  if (p : ℤ) ∣ a then 0 else if ∃ x : ℤ, (p : ℤ) ∣ x ^ 2 - a then 1 else -1

/-- The Gauss sum `G(χ) = ∑_{a=0}^{p-1} χ(a) ζ^a`. -/
def G (p : ℕ) (ζ : ℂ) (χ : ℤ → ℂ) : ℂ :=
  ∑ a ∈ Finset.range p, χ (a : ℤ) * ζ ^ a

/-- **Chowla–Mordell.** For a prime `p`, a primitive `p`-th root of unity `ζ ∈ ℂ` and a nontrivial
Dirichlet character `χ` mod `p`, `G(χ)/|G(χ)|` is a root of unity iff `χ` is the quadratic residue
symbol mod `p`. -/
def Statement : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ζ : ℂ), IsPrimitiveRoot ζ p →
  ∀ (χ : ℤ → ℂ),
    (∀ a : ℤ, χ (a + p) = χ a) →
    (∀ a b : ℤ, χ (a * b) = χ a * χ b) →
    (∀ a : ℤ, χ a = 0 ↔ (p : ℤ) ∣ a) →
    (∃ a : ℤ, χ a ≠ 0 ∧ χ a ≠ 1) →
    ((∃ n : ℕ, 0 < n ∧ (G p ζ χ / (‖G p ζ χ‖ : ℂ)) ^ n = 1) ↔
      ∀ a : ℤ, χ a = QRSymbol p a)

/-! ## Sanity section: the hypotheses can all hold at once -/

/-- For an odd prime, `QRSymbol` agrees with Mathlib's Legendre symbol
(used only to check our hypotheses are satisfiable). -/
theorem qrSymbol_eq_legendreSym (p : ℕ) [Fact p.Prime] (a : ℤ) :
    QRSymbol p a = (legendreSym p a : ℂ) := by
  have hsq : (∃ x : ℤ, (p : ℤ) ∣ x ^ 2 - a) ↔ IsSquare (a : ZMod p) := by
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨(x : ZMod p), ?_⟩
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hx
      push_cast at this
      linear_combination -this
    · rintro ⟨y, hy⟩
      refine ⟨y.val, ?_⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, hy]; ring
  unfold QRSymbol
  by_cases h0 : (p : ℤ) ∣ a
  · have : (a : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 h0
    simp [h0, (legendreSym.eq_zero_iff p a).2 this]
  · have hne : (a : ZMod p) ≠ 0 := fun h => h0 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h)
    simp only [h0, ite_false]
    by_cases hs : ∃ x : ℤ, (p : ℤ) ∣ x ^ 2 - a
    · simp [hs, (legendreSym.eq_one_iff p hne).2 (hsq.1 hs)]
    · simp [hs, (legendreSym.eq_neg_one_iff p).2 (fun h => hs (hsq.2 h))]

/-- With `p = 3`, `ζ = exp(2πi/3)` and `χ = QRSymbol 3`, every hypothesis of `Statement` holds. -/
example : Nat.Prime 3 ∧
    IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))) 3 ∧
    (∀ a : ℤ, QRSymbol 3 (a + (3 : ℕ)) = QRSymbol 3 a) ∧
    (∀ a b : ℤ, QRSymbol 3 (a * b) = QRSymbol 3 a * QRSymbol 3 b) ∧
    (∀ a : ℤ, QRSymbol 3 a = 0 ↔ ((3 : ℕ) : ℤ) ∣ a) ∧
    (∃ a : ℤ, QRSymbol 3 a ≠ 0 ∧ QRSymbol 3 a ≠ 1) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨Nat.prime_three, Complex.isPrimitiveRoot_exp 3 (by norm_num), ?_, ?_, ?_, ?_⟩
  · intro a
    simp only [qrSymbol_eq_legendreSym]
    rw [legendreSym.mod 3 (a + _), legendreSym.mod 3 a]
    push_cast; rw [Int.add_emod_right]
  · intro a b
    simp only [qrSymbol_eq_legendreSym, legendreSym.mul]; push_cast; rfl
  · intro a
    unfold QRSymbol
    split_ifs with h1 h2 <;> norm_num <;> exact_mod_cast h1
  · refine ⟨2, ?_⟩
    have h : ¬ ((3 : ℕ) : ℤ) ∣ 2 := by decide
    have h' : ¬ ∃ x : ℤ, ((3 : ℕ) : ℤ) ∣ x ^ 2 - 2 := by
      rintro ⟨x, hx⟩
      have : (x ^ 2 - 2) % 3 = 0 := Int.emod_eq_zero_of_dvd (by exact_mod_cast hx)
      have hx3 : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
      rcases hx3 with h | h | h <;>
        simp [pow_two, Int.sub_emod, Int.mul_emod, h] at this
    unfold QRSymbol
    simp only [h, h', ite_false]
    norm_num

/-! ## Concrete checks -/

/-- `p = 5`: `4 ≡ 2²` is a residue, so `(4/5) = 1`. -/
example : QRSymbol 5 4 = 1 := by
  unfold QRSymbol
  have h : ¬ ((5 : ℕ) : ℤ) ∣ 4 := by decide
  have h' : ∃ x : ℤ, ((5 : ℕ) : ℤ) ∣ x ^ 2 - 4 := ⟨2, by decide⟩
  simp only [h, h', ite_false, ite_true]

/-- `p = 5`: the squares mod 5 are `0, 1, 4`, so `2` is a non-residue and `(2/5) = -1`. -/
example : QRSymbol 5 2 = -1 := by
  unfold QRSymbol
  have h' : ¬ ∃ x : ℤ, ((5 : ℕ) : ℤ) ∣ x ^ 2 - 2 := by
    rintro ⟨x, hx⟩
    have : (x ^ 2 - 2) % 5 = 0 := Int.emod_eq_zero_of_dvd (by exact_mod_cast hx)
    have hx5 : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
    rcases hx5 with h | h | h | h | h <;>
      simp [pow_two, Int.sub_emod, Int.mul_emod, h] at this
  have h : ¬ ((5 : ℕ) : ℤ) ∣ 2 := by decide
  simp only [h, h', ite_false]

/-- `p = 3`, the "if" direction by hand: with `ζ = (-1 + i√3)/2`, the quadratic Gauss sum is
`0·1 + 1·ζ + (-1)·ζ² = i√3`, so `G/|G| = i`, and `i⁴ = 1`. -/
example : let ζ : ℂ := ⟨-1/2, Real.sqrt 3 / 2⟩
    0 * 1 + 1 * ζ + (-1) * ζ ^ 2 = ⟨0, Real.sqrt 3⟩ := by
  intro ζ
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [ζ, pow_two] <;> nlinarith [h3]

example : Complex.I ^ 4 = 1 := by norm_num

end TuriMath.ChowlaMordell.B
