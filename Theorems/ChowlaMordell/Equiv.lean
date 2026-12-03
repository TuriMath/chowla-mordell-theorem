import Theorems.ChowlaMordell.A
import Theorems.ChowlaMordell.B

/-!
# Chowla–Mordell: A ↔ B

Matching proof. A uses Mathlib's `DirichletCharacter ℂ p` and `legendreSym`; B uses a bare
function `χ : ℤ → ℂ` with the classical axioms and an explicit quadratic residue symbol.
We translate characters in both directions (`ψ n = χ n` for every integer `n`), show the Gauss
sums agree, and that "χ is the quadratic residue symbol" matches. Neither statement is proved
on its own.
-/

namespace TuriMath.ChowlaMordell


/-- Gauss sums agree under the translation. -/
lemma G_eq (p : ℕ) [Fact p.Prime] (ψ : DirichletCharacter ℂ p) (χ : ℤ → ℂ)
    (h : ∀ n : ℤ, ψ (n : ZMod p) = χ n) (ζ : ℂ) : A.G ψ ζ = B.G p ζ χ := by
  unfold A.G B.G
  refine Finset.sum_nbij' (fun a : ZMod p => a.val) (fun n : ℕ => (n : ZMod p))
    (by simp [ZMod.val_lt]) (by simp) (by simp) (by intro a ha; simp only [Finset.mem_range] at ha; simp [ZMod.val_natCast, Nat.mod_eq_of_lt ha]) ?_
  intro a _
  have := h (a.val : ℤ)
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at this
  rw [this]

/-- From a classical character to a Mathlib one. -/
noncomputable def toMul (p : ℕ) [Fact p.Prime] (χ : ℤ → ℂ)
    (hper : ∀ a : ℤ, χ (a + p) = χ a) (hmul : ∀ a b : ℤ, χ (a * b) = χ a * χ b)
    (hzero : ∀ a : ℤ, χ a = 0 ↔ (p : ℤ) ∣ a) : DirichletCharacter ℂ p where
  toFun x := χ (x.val : ℤ)
  map_one' := by
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    have h1 : χ 1 = χ 1 * χ 1 := by simpa using hmul 1 1
    have h0 : χ 1 ≠ 0 := fun h => by
      have := (hzero 1).1 h
      have := Int.eq_one_of_dvd_one (by positivity) this
      omega
    rw [ZMod.val_one]; simpa using (mul_left_cancel₀ h0 (by rw [mul_one]; exact h1.symm) : χ 1 = 1)
  map_mul' a b := by
    have hmod : ∀ x y : ℤ, x ≡ y [ZMOD p] → χ x = χ y := by
      intro x y hxy
      obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd.1 hxy.symm)
      have : ∀ k : ℤ, χ (y + p * k) = χ y := by
        intro k
        induction k using Int.induction_on with
        | zero => simp
        | succ i ih => rw [show y + p * (i + 1 : ℤ) = (y + p * i) + p by ring, hper, ih]
        | pred i ih =>
          have := hper (y + p * (-(i:ℤ) - 1))
          rw [show y + p * (-(i:ℤ) - 1) + p = y + p * (-(i:ℤ)) by ring] at this
          rw [← this]; exact ih
      rw [show x = y + p * k by linarith]; exact this k
    have : ((a * b).val : ℤ) ≡ (a.val : ℤ) * (b.val : ℤ) [ZMOD p] := by
      rw [← ZMod.intCast_eq_intCast_iff]; simp
    rw [hmod _ _ this, hmul]
  map_nonunit' a ha := by
    have : a = 0 := by
      by_contra h; exact ha (IsUnit.mk0 a h)
    subst this
    simpa using (hzero 0).2 (dvd_zero _)

lemma toMul_apply (p : ℕ) [Fact p.Prime] (χ : ℤ → ℂ) hper hmul hzero (n : ℤ) :
    toMul p χ hper hmul hzero (n : ZMod p) = χ n := by
  show χ (((n : ZMod p).val : ℕ) : ℤ) = χ n
  have hmod : (((n : ZMod p).val : ℕ) : ℤ) ≡ n [ZMOD p] := by
    rw [← ZMod.intCast_eq_intCast_iff]; simp
  obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd.1 hmod.symm)
  have key : ∀ k : ℤ, ∀ y : ℤ, χ (y + p * k) = χ y := by
    intro k y
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih => rw [show y + p * (i + 1 : ℤ) = (y + p * i) + p by ring, hper, ih]
    | pred i ih =>
      have := hper (y + p * (-(i:ℤ) - 1))
      rw [show y + p * (-(i:ℤ) - 1) + p = y + p * (-(i:ℤ)) by ring] at this
      rw [← this]; exact ih
  rw [show (((n : ZMod p).val : ℕ) : ℤ) = n + p * k by linarith]; exact key k n

/-- From a Mathlib character to a classical one: values. -/
lemma fromMul_props (p : ℕ) [Fact p.Prime] (ψ : DirichletCharacter ℂ p) :
    (∀ a : ℤ, ψ ((a + p : ℤ) : ZMod p) = ψ (a : ZMod p)) ∧
    (∀ a b : ℤ, ψ ((a * b : ℤ) : ZMod p) = ψ (a : ZMod p) * ψ (b : ZMod p)) ∧
    (∀ a : ℤ, ψ (a : ZMod p) = 0 ↔ (p : ℤ) ∣ a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a; simp
  · intro a b; simp
  · intro a
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · intro h
      by_contra hne
      have hu : IsUnit (a : ZMod p) := Ne.isUnit hne
      exact (MulChar.apply_ne_zero_iff.2 hu) h
    · intro h; rw [h]; exact MulChar.map_zero ψ

theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro hA p hp ζ hζ χ hper hmul hzero hnt
    have : Fact p.Prime := ⟨hp⟩
    set ψ := toMul p χ hper hmul hzero with hψ
    have hψχ : ∀ n : ℤ, ψ (n : ZMod p) = χ n := toMul_apply p χ hper hmul hzero
    have hne : ψ ≠ 1 := by
      obtain ⟨a, ha0, ha1⟩ := hnt
      intro h
      have h1 := hψχ a
      rw [h] at h1
      by_cases hu : IsUnit (a : ZMod p)
      · rw [MulChar.one_apply hu] at h1; exact ha1 h1.symm
      · rw [MulChar.map_nonunit _ hu] at h1; exact ha0 h1.symm
    have := hA p ψ ζ hne hζ
    rw [G_eq p ψ χ hψχ ζ] at this
    rw [this]
    refine forall_congr' fun a => ?_
    rw [← hψχ a, B.qrSymbol_eq_legendreSym]
  · intro hB p _ ψ ζ hne hζ
    obtain ⟨hper, hmul, hzero⟩ := fromMul_props p ψ
    have hnt : ∃ a : ℤ, ψ (a : ZMod p) ≠ 0 ∧ ψ (a : ZMod p) ≠ 1 := by
      by_contra hcon
      push Not at hcon
      apply hne
      refine MulChar.ext' fun x => ?_
      have hx := hcon (x.val : ℤ)
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at hx
      by_cases hu : IsUnit x
      · rw [MulChar.one_apply hu]
        by_cases h0 : ψ x = 0
        · exact absurd h0 (MulChar.apply_ne_zero_iff.2 hu)
        · exact hx h0
      · rw [MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hu]
    have := hB p (Fact.out) ζ hζ (fun n => ψ (n : ZMod p)) hper hmul hzero hnt
    rw [← G_eq p ψ (fun n => ψ (n : ZMod p)) (fun n => rfl) ζ] at this
    rw [this]
    refine forall_congr' fun a => ?_
    rw [B.qrSymbol_eq_legendreSym]

end TuriMath.ChowlaMordell
