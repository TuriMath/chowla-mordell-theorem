import Mathlib
import Theorems.ChowlaMordell.A

/-!
# Chowla–Mordell theorem: proof of statement A

Plan of the proof (`TuriMath.ChowlaMordell.main`).

Let `G = ∑ χ(a) ζ^a`. Mathlib gives `G * conj G = p`, so `|G|² = p`.

* **If** (`χ` quadratic): `G² = χ(-1) p = ± p` (Mathlib's `gaussSum_sq`), so `(G/|G|)^4 = 1`.
* **Only if.** Suppose `u = G/|G|` is a root of unity, put `ε = u²`. Then `G² = ε p` and
  `G(χ⁻¹)² = ε⁻¹ p`, with `ε` an algebraic integer in `ℚ(ξ)`, `ξ = ζ θ` primitive of order `p (p-1)`;
  so `ε ∈ ℤ[ξ]` (`IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton`).
  We build a ring hom `ρ : ℤ[ξ] → 𝔽_p[x]/(x^(p-1))` with `ζ ↦ 1 + x` and the values of `χ`
  (roots of unity of order dividing `p - 1`) going to constants `a^k` (Teichmüller-type values).
  Then `ρ(G) = ∑ a^k (1+x)^a`, which has `x`-order exactly `p - 1 - k` (power sums over `𝔽_p`).
  `ρ(G)² = ρ(ε) ρ(p) = 0` forces `2k ≤ p - 1`; the same for `χ⁻¹` (exponent `k'`, `k + k' = p - 1`)
  forces `2k' ≤ p - 1`. Hence `k = (p-1)/2`, so `ρ(χ(a)) = ρ(legendreSym a)`, and since `ρ` is injective
  on `(p-1)`-th roots of unity, `χ = (·/p)`.
-/

open Polynomial Finset



namespace TuriMath.ChowlaMordell.AuxL1

variable (p : ℕ) [hp : Fact p.Prime]

lemma sum_range_eq_sum_zmod {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ a ∈ range p, f a = ∑ a : ZMod p, f a.val := by
  symm
  refine Finset.sum_nbij' (fun a : ZMod p => a.val) (fun n : ℕ => (n : ZMod p))
    (by simp [ZMod.val_lt]) (by simp) (by simp)
    (by intro a ha; simp only [Finset.mem_range] at ha; simp [ZMod.val_natCast, Nat.mod_eq_of_lt ha]) ?_
  intro a _; rfl

/-- power sums over `ZMod p` -/
lemma sum_pow_zmod (e : ℕ) (he : e ≤ p - 1) :
    ∑ a : ZMod p, a ^ e = if e = p - 1 then -1 else 0 := by
  split_ifs with h
  · subst h
    have : ∀ a : ZMod p, a ^ (p - 1) = if a = 0 then 0 else 1 := by
      intro a
      split_ifs with ha
      · subst ha; exact zero_pow (by have := hp.out.two_le; omega)
      · simpa using ZMod.pow_card_sub_one_eq_one ha
    simp_rw [this]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const]
    have : (Finset.univ.filter fun a : ZMod p => ¬ a = 0).card = p - 1 := by
      rw [Finset.filter_ne' Finset.univ (0 : ZMod p), Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp [ZMod.card]
    rw [this]
    have h1 := hp.out.one_le
    simp [Nat.cast_sub h1]
  · have := FiniteField.sum_pow_lt_card_sub_one (ZMod p) e (by rw [ZMod.card]; omega)
    exact this


lemma sum_eval_poly (q : (ZMod p)[X]) (hq : q.natDegree ≤ p - 1) :
    ∑ a : ZMod p, q.eval a = ∑ e ∈ range (p), q.coeff e * (if e = p - 1 then -1 else 0) := by
  have hlt : q.natDegree < p := by have := hp.out.two_le; omega
  simp_rw [fun a => Polynomial.eval_eq_sum_range' (n := p) hlt a]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [← Finset.mul_sum, sum_pow_zmod p e (by simp at he; omega)]

lemma coeff_sum (k j : ℕ) (hk : 1 ≤ k) (hkj : k + j ≤ p - 1) :
    (j.factorial : ZMod p) * ∑ a ∈ range p, ((a : ZMod p) ^ k * (a.choose j : ZMod p)) =
      if k + j = p - 1 then -1 else 0 := by
  rw [Finset.mul_sum, sum_range_eq_sum_zmod p]
  have h1 : ∀ a : ZMod p, (j.factorial : ZMod p) * ((a.val : ZMod p) ^ k * (a.val.choose j : ZMod p))
      = (X ^ k * descPochhammer (ZMod p) j : (ZMod p)[X]).eval a := by
    intro a
    have := descPochhammer_eval_eq_descFactorial (ZMod p) a.val j
    rw [Nat.descFactorial_eq_factorial_mul_choose] at this
    simp only [ZMod.natCast_zmod_val] at this ⊢
    simp only [eval_mul, eval_pow, eval_X]
    rw [this]; push_cast; ring
  simp_rw [h1]
  have hmon : (X ^ k * descPochhammer (ZMod p) j : (ZMod p)[X]).Monic :=
    (monic_X_pow k).mul (monic_descPochhammer _ _)
  have hdeg : (X ^ k * descPochhammer (ZMod p) j : (ZMod p)[X]).natDegree = k + j := by
    rw [natDegree_mul' (by simp [(monic_descPochhammer (ZMod p) j).ne_zero]), natDegree_X_pow, descPochhammer_natDegree]
  rw [sum_eval_poly p _ (by omega)]
  split_ifs with h
  · rw [Finset.sum_eq_single (p - 1)]
    · rw [if_pos rfl, ← h, ← hdeg]
      have := hmon.coeff_natDegree
      rw [this]; ring
    · intro e _ he; simp [he]
    · intro h'; simp at h'; have := hp.out.two_le; omega
  · refine Finset.sum_eq_zero fun e he => ?_
    simp at he
    by_cases h2 : e = p - 1
    · subst h2
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
    · simp [h2]


/-- The Gauss-sum polynomial `∑ a^k (1+X)^a` over `𝔽_p`. -/
noncomputable def gpoly (k : ℕ) : (ZMod p)[X] :=
  ∑ a ∈ range p, C ((a : ZMod p) ^ k) * (1 + X) ^ a

lemma gpoly_coeff (k j : ℕ) : (gpoly p k).coeff j =
    ∑ a ∈ range p, ((a : ZMod p) ^ k * (a.choose j : ZMod p)) := by
  simp only [gpoly, Polynomial.finsetSum_coeff, coeff_C_mul, coeff_one_add_X_pow]

lemma fact_ne (j : ℕ) (hj : j < p) : (j.factorial : ZMod p) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  have := (Nat.Prime.dvd_factorial hp.out).1 h
  omega

lemma gpoly_coeff_lt (k j : ℕ) (hk : 1 ≤ k) (hkj : k + j < p - 1) : (gpoly p k).coeff j = 0 := by
  have := coeff_sum p k j hk hkj.le
  rw [if_neg (by omega)] at this
  rw [gpoly_coeff]
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (fact_ne p j (by omega))
  · exact h

lemma gpoly_coeff_eq (k j : ℕ) (hk : 1 ≤ k) (hkj : k + j = p - 1) : (gpoly p k).coeff j ≠ 0 := by
  have := coeff_sum p k j hk hkj.le
  rw [if_pos hkj, ← gpoly_coeff] at this
  intro h; rw [h] at this; simp at this

/-- Key lemma: if `(∑ a^k (1+x)^a)^2` vanishes in `𝔽_p[x]/(x^(p-1))` then `2k ≤ p - 1`. -/
lemma key (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ p - 1) (h : (X : (ZMod p)[X]) ^ (p - 1) ∣ gpoly p k ^ 2) :
    p - 1 ≤ 2 * (p - 1 - k) := by
  by_contra hlt
  push Not at hlt
  set j0 := p - 1 - k with hj0
  rw [Polynomial.X_pow_dvd_iff] at h
  have := h (2 * j0) (by omega)
  rw [pow_two, Polynomial.coeff_mul, Finset.sum_eq_single (j0, j0)] at this
  · exact mul_ne_zero (gpoly_coeff_eq p k j0 hk1 (by omega)) (gpoly_coeff_eq p k j0 hk1 (by omega)) this
  · rintro ⟨i, l⟩ hil hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hil
    simp only at hil
    have : i < j0 ∨ l < j0 := by
      by_contra hc; push Not at hc
      apply hne; ext <;> simp <;> omega
    rcases this with hi | hl
    · rw [gpoly_coeff_lt p k i hk1 (by omega), zero_mul]
    · rw [gpoly_coeff_lt p k l hk1 (by omega), mul_zero]
  · intro hn; exact absurd (by simp; omega) hn

end TuriMath.ChowlaMordell.AuxL1



namespace TuriMath.ChowlaMordell.AuxR

variable (p : ℕ) [hp : Fact p.Prime]

/-- `𝔽_p[x]/(x^(p-1))` -/
abbrev T := AdjoinRoot ((X : (ZMod p)[X]) ^ (p - 1))

noncomputable def xT : T p := AdjoinRoot.root _

lemma xT_pow : xT p ^ (p - 1) = 0 := by
  rw [xT, ← AdjoinRoot.mk_X, ← map_pow]; exact AdjoinRoot.mk_self

noncomputable def piT : T p →+* ZMod p :=
  AdjoinRoot.lift (RingHom.id _) 0 (by
    have := hp.out.two_le
    simp [Polynomial.eval₂_pow]; omega)

lemma piT_algebraMap (c : ZMod p) : piT p (algebraMap (ZMod p) (T p) c) = c := by
  rw [AdjoinRoot.algebraMap_eq]; simp [piT, AdjoinRoot.lift_of]

lemma piT_xT : piT p (xT p) = 0 := by simp [piT, xT]

lemma algebraMap_T_injective : Function.Injective (algebraMap (ZMod p) (T p)) :=
  fun a b h => by
    have := congrArg (piT p) h
    rwa [piT_algebraMap, piT_algebraMap] at this

instance : CharP (T p) p := charP_of_injective_algebraMap (algebraMap_T_injective p) p

lemma one_add_xT_pow : (1 + xT p) ^ p = 1 := by
  rw [add_pow_char, one_pow]
  have : xT p ^ p = 0 := by
    have h1 : p = (p - 1) + 1 := by have := hp.out.one_lt; omega
    calc xT p ^ p = xT p ^ ((p - 1) + 1) := by rw [← h1]
      _ = 0 := by rw [pow_succ, xT_pow, zero_mul]
  rw [this, add_zero]


lemma cyclo_y (η : ZMod p) (hη : IsPrimitiveRoot η (p - 1)) :
    aeval (algebraMap (ZMod p) (T p) η * (1 + xT p)) (cyclotomic (p * (p - 1)) ℤ) = 0 := by
  have hp1 := hp.out.one_lt
  set y := algebraMap (ZMod p) (T p) η * (1 + xT p) with hy
  rw [aeval_def, eval₂_eq_eval_map]
  rw [show algebraMap ℤ (T p) = Int.castRingHom (T p) from rfl, map_cyclotomic_int, mul_comm, cyclotomic_mul_prime_eq_pow_of_not_dvd (T p) (p := p) (n := p - 1)]
  swap
  · intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  rw [eval_pow]
  -- `eval y (cyclotomic (p-1)) ` is divisible by `x`
  have hroot : (cyclotomic (p - 1) (T p)).eval (algebraMap (ZMod p) (T p) η) = 0 := by
    rw [← map_cyclotomic (p - 1) (algebraMap (ZMod p) (T p)), eval_map_algebraMap]
    have : (cyclotomic (p - 1) (ZMod p)).IsRoot η := by
      haveI : NeZero ((p - 1 : ℕ) : ZMod p) := ⟨by
        rw [Nat.cast_sub hp1.le]; simp⟩
      exact (isRoot_cyclotomic_iff).2 hη
    rw [aeval_algebraMap_apply]
    have h0 : aeval η (cyclotomic (p - 1) (ZMod p)) = 0 := by
      rw [aeval_def]; exact this.eq_zero
    rw [h0, map_zero]
  have hd := Polynomial.sub_dvd_eval_sub y (algebraMap (ZMod p) (T p) η) (cyclotomic (p - 1) (T p))
  rw [hroot, sub_zero] at hd
  have hyx : y - algebraMap (ZMod p) (T p) η = algebraMap (ZMod p) (T p) η * xT p := by
    rw [hy]; ring
  rw [hyx] at hd
  have hx : xT p ∣ eval y (cyclotomic (p - 1) (T p)) := dvd_trans (dvd_mul_left _ _) hd
  obtain ⟨c, hc⟩ := hx
  rw [hc, mul_pow, xT_pow, zero_mul]

end TuriMath.ChowlaMordell.AuxR

namespace TuriMath.ChowlaMordell.AuxR

variable (p : ℕ) [hp : Fact p.Prime]

lemma exists_prim_root_zmod : ∃ η : ZMod p, IsPrimitiveRoot η (p - 1) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  refine ⟨g, ?_⟩
  have h1 : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime hp.out]
  have : IsPrimitiveRoot g (p - 1) := IsPrimitiveRoot.iff_orderOf.2 h1
  exact (IsPrimitiveRoot.coe_units_iff).2 this

lemma cop : Nat.Coprime p (p - 1) := by
  have h := hp.out.one_lt
  have : p = (p - 1) + 1 := by omega
  conv_lhs => rw [this]
  exact Nat.coprime_self_add_left.2 (Nat.coprime_one_left _) |>.symm.symm


end TuriMath.ChowlaMordell.AuxR


namespace TuriMath.ChowlaMordell.AuxR

lemma integral_mem_adjoin (N : ℕ) [NeZero N] (ξ : ℂ) (hξ : IsPrimitiveRoot ξ N) (w g : ℂ)
    (hg : g ∈ Algebra.adjoin ℤ ({ξ} : Set ℂ)) (n : ℕ) (hn : 0 < n) (h : (n : ℂ) * w = g)
    (hw : IsIntegral ℤ w) : w ∈ Algebra.adjoin ℤ ({ξ} : Set ℂ) := by
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {ξ}
  haveI : IsCyclotomicExtension {N} ℚ K := hξ.intermediateField_adjoin_isCyclotomicExtension ℚ
  let ξK : K := IntermediateField.AdjoinSimple.gen ℚ ξ
  have hξK : IsPrimitiveRoot ξK N := by
    refine IsPrimitiveRoot.of_map_of_injective (f := K.val) (by exact hξ) K.val.injective
  have hle : Algebra.adjoin ℤ ({ξ} : Set ℂ) ≤ K.toSubalgebra.restrictScalars ℤ :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 (IntermediateField.mem_adjoin_simple_self ℚ ξ))
  have hgK : g ∈ K := hle hg
  have hwK : w ∈ K := by
    have : w = ((n : ℂ))⁻¹ * g := by
      have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [← h]; field_simp
    rw [this]
    exact K.mul_mem (K.inv_mem (K.natCast_mem n)) hgK
  let wK : K := ⟨w, hwK⟩
  have hwKint : IsIntegral ℤ wK := by
    have : IsIntegral ℤ (algebraMap K ℂ wK) := hw
    exact isIntegral_algebraMap_iff (R := ℤ) (A := K) (B := ℂ) (x := wK) |>.1 this
  have hIC := IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton hξK
  obtain ⟨u, hu⟩ := hIC.isIntegral_iff.1 hwKint
  have hmem : (u : K) ∈ Algebra.adjoin ℤ ({ξK} : Set K) := u.2
  have : K.val (u : K) ∈ (Algebra.adjoin ℤ ({ξK} : Set K)).map (K.val.restrictScalars ℤ) :=
    ⟨u, hmem, rfl⟩
  rw [AlgHom.map_adjoin_singleton] at this
  have h2 : K.val (u : K) = w := by
    have := congrArg K.val hu
    simpa [wK] using this
  rw [h2] at this
  exact this

end TuriMath.ChowlaMordell.AuxR

namespace TuriMath.ChowlaMordell.AuxR

variable (p : ℕ) [hp : Fact p.Prime]

lemma exists_rho (hp2 : p ≠ 2) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ p) :
    ∃ (S : Subalgebra ℤ ℂ) (ρ : S →+* T p),
      (∃ h : ζ ∈ S, ρ ⟨ζ, h⟩ = 1 + xT p) ∧
      (∀ z : ℂ, z ^ (p - 1) = 1 →
        ∃ (h : z ∈ S) (c : ZMod p), ρ ⟨z, h⟩ = algebraMap (ZMod p) (T p) c) ∧
      (∀ (z : ℂ) (h : z ∈ S), z ^ (p - 1) = 1 → ρ ⟨z, h⟩ = 1 → z = 1) ∧
      (∀ (w g : ℂ), g ∈ S → ∀ n : ℕ, 0 < n → (n : ℂ) * w = g → IsIntegral ℤ w → w ∈ S) := by
  have hp1 := hp.out.one_lt
  have hp3 : 3 ≤ p := by
    have := hp.out.two_le; omega
  have hne : NeZero (p - 1) := ⟨by omega⟩
  have hθ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / ((p - 1 : ℕ) : ℂ))) (p - 1) :=
    Complex.isPrimitiveRoot_exp (p - 1) (by omega)
  set θ := Complex.exp (2 * Real.pi * Complex.I / ((p - 1 : ℕ) : ℂ)) with hθdef
  set ξ := ζ * θ with hξdef
  have hξ : IsPrimitiveRoot ξ (p * (p - 1)) := by
    rw [IsPrimitiveRoot.iff_orderOf, hξdef,
      (Commute.all ζ θ).orderOf_mul_eq_mul_orderOf_of_coprime, hζ.eq_orderOf.symm, hθ.eq_orderOf.symm]
    rw [← hζ.eq_orderOf, ← hθ.eq_orderOf]; exact cop p
  have hpos : 0 < p := hp.out.pos
  have hN : 0 < p * (p - 1) := Nat.mul_pos hpos (by omega)
  haveI : NeZero (p * (p - 1)) := ⟨hN.ne'⟩
  have hint : IsIntegral ℤ ξ := hξ.isIntegral hN
  obtain ⟨η, hη⟩ := exists_prim_root_zmod p
  set y : T p := algebraMap (ZMod p) (T p) η * (1 + xT p) with hy
  let pb := Algebra.adjoin.powerBasis' hint
  have hmin : aeval y (minpoly ℤ pb.gen) = 0 := by
    have h1 : minpoly ℤ pb.gen = minpoly ℤ ξ := by
      rw [Algebra.adjoin.powerBasis'_gen]
      exact (minpoly.algHom_eq (Algebra.adjoin ℤ ({ξ} : Set ℂ)).val Subtype.val_injective _).symm
    rw [h1, ← cyclotomic_eq_minpoly hξ hN]
    exact cyclo_y p η hη
  let ρa : Algebra.adjoin ℤ ({ξ} : Set ℂ) →ₐ[ℤ] T p := pb.lift y hmin
  have hgen : ρa pb.gen = y := pb.lift_gen y hmin
  have hgen' : pb.gen = ⟨ξ, Algebra.self_mem_adjoin_singleton ℤ ξ⟩ :=
    Algebra.adjoin.powerBasis'_gen hint
  have hmemξ : ∀ n : ℕ, ξ ^ n ∈ Algebra.adjoin ℤ ({ξ} : Set ℂ) :=
    fun n => pow_mem (Algebra.self_mem_adjoin_singleton ℤ ξ) n
  have hpow : ∀ (n : ℕ), ρa ⟨ξ ^ n, hmemξ n⟩ = y ^ n := by
    intro n
    have : (⟨ξ ^ n, hmemξ n⟩ : Algebra.adjoin ℤ ({ξ} : Set ℂ)) = pb.gen ^ n := by
      rw [hgen']; rfl
    rw [this, map_pow, hgen]
  -- facts in ℂ
  have hζp : ζ ^ p = 1 := hζ.pow_eq_one
  have hθp : θ ^ (p - 1) = 1 := hθ.pow_eq_one
  have hθpp : θ ^ p = θ := by
    have : θ ^ p = θ ^ (p - 1) * θ := by rw [← pow_succ]; congr 1; omega
    rw [this, hθp, one_mul]
  have hθξ : θ = ξ ^ p := by
    rw [hξdef, mul_pow, hζp, one_mul, hθpp]
  have hsq : (p - 1) ^ 2 = p * (p - 2) + 1 := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [show q + 2 - 1 = q + 1 by omega]; ring
  have hζξ : ζ = ξ ^ ((p - 1) ^ 2) := by
    rw [hξdef, mul_pow, hsq, pow_succ, pow_mul, hζp, one_pow, one_mul,
      ← hsq, pow_two, pow_mul, hθp, one_pow, mul_one]
  -- facts in T
  have hηp : η ^ (p - 1) = 1 := hη.pow_eq_one
  have hηp' : (algebraMap (ZMod p) (T p) η) ^ (p - 1) = 1 := by rw [← map_pow, hηp, map_one]
  have hy_p : y ^ p = algebraMap (ZMod p) (T p) η := by
    rw [hy, mul_pow, one_add_xT_pow, mul_one]
    have : (algebraMap (ZMod p) (T p) η) ^ p = (algebraMap (ZMod p) (T p) η) ^ (p - 1) *
        algebraMap (ZMod p) (T p) η := by rw [← pow_succ]; congr 1; omega
    rw [this, hηp', one_mul]
  have hy_sq : y ^ ((p - 1) ^ 2) = 1 + xT p := by
    have h1 : (algebraMap (ZMod p) (T p) η) ^ ((p - 1) ^ 2) = 1 := by
      rw [pow_two, pow_mul, hηp', one_pow]
    have h2 : (1 + xT p) ^ ((p - 1) ^ 2) = 1 + xT p := by
      rw [hsq, pow_succ, pow_mul, one_add_xT_pow, one_pow, one_mul]
    rw [hy, mul_pow, h1, h2, one_mul]
  have hθpow : ∀ (i : ℕ) (h : θ ^ i ∈ Algebra.adjoin ℤ ({ξ} : Set ℂ)),
      ρa ⟨θ ^ i, h⟩ = algebraMap (ZMod p) (T p) (η ^ i) := by
    intro i h
    have : (⟨θ ^ i, h⟩ : Algebra.adjoin ℤ ({ξ} : Set ℂ)) = ⟨ξ ^ (p * i), hmemξ _⟩ := by
      apply Subtype.ext; simp only; rw [hθξ, ← pow_mul]
    rw [this, hpow, pow_mul, hy_p, map_pow]
  have hθmem : ∀ i : ℕ, θ ^ i ∈ Algebra.adjoin ℤ ({ξ} : Set ℂ) := by
    intro i; rw [hθξ, ← pow_mul]; exact hmemξ _
  refine ⟨Algebra.adjoin ℤ ({ξ} : Set ℂ), ρa.toRingHom, ?_, ?_, ?_, ?_⟩
  · have hm : ζ ∈ Algebra.adjoin ℤ ({ξ} : Set ℂ) := by rw [hζξ]; exact hmemξ _
    refine ⟨hm, ?_⟩
    have : (⟨ζ, hm⟩ : Algebra.adjoin ℤ ({ξ} : Set ℂ)) = ⟨ξ ^ ((p - 1) ^ 2), hmemξ _⟩ :=
      Subtype.ext hζξ
    show ρa ⟨ζ, hm⟩ = _
    rw [this, hpow, hy_sq]
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := hθ.eq_pow_of_pow_eq_one hz
    exact ⟨hθmem i, η ^ i, hθpow i (hθmem i)⟩
  · intro z hz hz1 hρ
    obtain ⟨i, hi, rfl⟩ := hθ.eq_pow_of_pow_eq_one hz1
    have h1 : ρa ⟨θ ^ i, hz⟩ = algebraMap (ZMod p) (T p) (η ^ i) := hθpow i hz
    have h2 : (ρa.toRingHom : _ →+* _) ⟨θ ^ i, hz⟩ = 1 := hρ
    have h3 : algebraMap (ZMod p) (T p) (η ^ i) = 1 := by rw [← h1]; exact h2
    have h4 : η ^ i = 1 := by
      apply algebraMap_T_injective p; rw [h3, map_one]
    have h5 := hη.dvd_of_pow_eq_one i h4
    have : i = 0 := by
      rcases h5 with ⟨c, hc⟩
      rcases c with _ | c
      · simpa using hc
      · exfalso; nlinarith
    subst this; simp
  · intro w g hg n hn h hw
    exact integral_mem_adjoin (p * (p - 1)) ξ hξ w g hg n hn h hw

end TuriMath.ChowlaMordell.AuxR

namespace TuriMath.ChowlaMordell.AuxR

variable (p : ℕ) [hp : Fact p.Prime]

/-- A multiplicative function on `𝔽_p`, nonzero off zero, is a power map with exponent in `[1, p-1]`. -/
lemma exists_pow_char (e : ZMod p → ZMod p) (he1 : e 1 = 1)
    (hmul : ∀ a b, e (a * b) = e a * e b) (h0 : e 0 = 0) (hne : ∀ a, a ≠ 0 → e a ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ p - 1 ∧ ∀ a, e a = a ^ k := by
  have hp1 := hp.out.one_lt
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hgp : (g : ZMod p) ^ (p - 1) = 1 := by
    have := ZMod.pow_card_sub_one_eq_one g.ne_zero
    exact this
  have hunit : IsUnit (e g) := (hne g g.ne_zero).isUnit
  obtain ⟨u, hu⟩ := hunit
  obtain ⟨k0, hk0⟩ : ∃ k0 : ℕ, g ^ k0 = u := by
    have := hg u
    rw [← mem_powers_iff_mem_zpowers] at this
    exact this
  -- normalize the exponent into [1, p-1]
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime hp.out]
  have hmod : g ^ (k0 % (p - 1)) = g ^ k0 := by
    have := pow_mod_orderOf g k0
    rwa [hord] at this
  have hg1 : g ^ (p - 1) = 1 := by rw [← hord]; exact pow_orderOf_eq_one g
  have hgk : ∃ k : ℕ, 1 ≤ k ∧ k ≤ p - 1 ∧ g ^ k = u := by
    by_cases h : k0 % (p - 1) = 0
    · refine ⟨p - 1, by omega, le_rfl, ?_⟩
      rw [hg1, ← hk0, ← hmod, h, pow_zero]
    · refine ⟨k0 % (p - 1), by omega, (Nat.mod_lt k0 (by omega)).le, ?_⟩
      rw [hmod, hk0]
  obtain ⟨k, hk1, hk2, hk⟩ := hgk
  refine ⟨k, hk1, hk2, fun a => ?_⟩
  by_cases ha : a = 0
  · subst ha; rw [h0, zero_pow (by omega)]
  · have hau : IsUnit a := Ne.isUnit ha
    obtain ⟨a', rfl⟩ := hau
    obtain ⟨m, hm⟩ : ∃ m : ℕ, g ^ m = a' := by
      have := hg a'
      rw [← mem_powers_iff_mem_zpowers] at this
      exact this
    subst hm
    have hem : ∀ m : ℕ, e ((g ^ m : (ZMod p)ˣ) : ZMod p) = (e g) ^ m := by
      intro m
      induction m with
      | zero => simp [he1]
      | succ m ih => rw [pow_succ, Units.val_mul, hmul, ih, pow_succ]
    rw [hem, ← hu, ← hk]
    simp only [Units.val_pow_eq_pow_val]
    ring


lemma char_data (S : Subalgebra ℤ ℂ) (ρ : S →+* T p)
    (hb : ∀ z : ℂ, z ^ (p - 1) = 1 →
      ∃ (h : z ∈ S) (c : ZMod p), ρ ⟨z, h⟩ = algebraMap (ZMod p) (T p) c)
    (φ : DirichletCharacter ℂ p) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ p - 1 ∧ ∃ hS : ∀ a, φ a ∈ S,
      ∀ a, ρ ⟨φ a, hS a⟩ = algebraMap (ZMod p) (T p) (a ^ k) := by
  have hv : ∀ a : ZMod p, ∃ (h : φ a ∈ S) (c : ZMod p),
      ρ ⟨φ a, h⟩ = algebraMap (ZMod p) (T p) c := by
    intro a
    by_cases ha : a = 0
    · subst ha
      have h0 : φ 0 ∈ S := by rw [MulChar.map_zero]; exact zero_mem S
      refine ⟨h0, 0, ?_⟩
      have : (⟨φ 0, h0⟩ : S) = 0 := Subtype.ext (MulChar.map_zero φ)
      rw [this, map_zero, map_zero]
    · apply hb
      rw [← map_pow, ZMod.pow_card_sub_one_eq_one ha, map_one]
  choose hS e he using hv
  have hinj := algebraMap_T_injective p
  have he1 : e 1 = 1 := by
    apply hinj
    have : (⟨φ 1, hS 1⟩ : S) = 1 := Subtype.ext (MulChar.map_one φ)
    rw [← he, this, map_one, map_one]
  have hmul : ∀ a b, e (a * b) = e a * e b := by
    intro a b
    apply hinj
    have : (⟨φ (a * b), hS (a * b)⟩ : S) = ⟨φ a, hS a⟩ * ⟨φ b, hS b⟩ :=
      Subtype.ext (map_mul φ a b)
    rw [← he, this, map_mul, he, he, map_mul]
  have h0 : e 0 = 0 := by
    apply hinj
    have : (⟨φ 0, hS 0⟩ : S) = 0 := Subtype.ext (MulChar.map_zero φ)
    rw [← he, this, map_zero, map_zero]
  have hne : ∀ a, a ≠ 0 → e a ≠ 0 := by
    intro a ha h
    have := hmul a a⁻¹
    rw [mul_inv_cancel₀ ha, he1, h, zero_mul] at this
    exact one_ne_zero this
  obtain ⟨k, hk1, hk2, hk⟩ := exists_pow_char p e he1 hmul h0 hne
  exact ⟨k, hk1, hk2, hS, fun a => by rw [he, hk]⟩


lemma bound_of_sq (S : Subalgebra ℤ ℂ) (ρ : S →+* T p) (ζ : ℂ) (hζS : ζ ∈ S)
    (hρζ : ρ ⟨ζ, hζS⟩ = 1 + xT p) (φ : DirichletCharacter ℂ p) (k : ℕ) (hk1 : 1 ≤ k)
    (hk2 : k ≤ p - 1) (hS : ∀ a, φ a ∈ S)
    (hφ : ∀ a, ρ ⟨φ a, hS a⟩ = algebraMap (ZMod p) (T p) (a ^ k))
    (hG : (∑ a : ZMod p, φ a * ζ ^ a.val) ^ 2 ∈ S)
    (hz : ρ ⟨(∑ a : ZMod p, φ a * ζ ^ a.val) ^ 2, hG⟩ = 0) : 2 * k ≤ p - 1 := by
  let Gs : S := ∑ a : ZMod p, ⟨φ a, hS a⟩ * ⟨ζ, hζS⟩ ^ a.val
  have hGs : (Gs : ℂ) = ∑ a : ZMod p, φ a * ζ ^ a.val := by
    simp [Gs]
  have h1 : (⟨(∑ a : ZMod p, φ a * ζ ^ a.val) ^ 2, hG⟩ : S) = Gs ^ 2 :=
    Subtype.ext (by rw [Subalgebra.coe_pow, hGs])
  rw [h1, map_pow] at hz
  have h2 : ρ Gs = AdjoinRoot.mk _ (TuriMath.ChowlaMordell.AuxL1.gpoly p k) := by
    simp only [Gs, map_sum, map_mul, map_pow, hρζ, hφ, TuriMath.ChowlaMordell.AuxL1.gpoly]
    rw [TuriMath.ChowlaMordell.AuxL1.sum_range_eq_sum_zmod p (fun a => (AdjoinRoot.mk (X ^ (p - 1))) (C (a : ZMod p)) ^ k *
      (AdjoinRoot.mk (X ^ (p - 1))) (1 + X) ^ a)]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [AdjoinRoot.mk_C, AdjoinRoot.mk_X, xT, AdjoinRoot.algebraMap_eq]
  rw [h2, ← map_pow, AdjoinRoot.mk_eq_zero] at hz
  have := TuriMath.ChowlaMordell.AuxL1.key p k hk1 hk2 hz
  omega

end TuriMath.ChowlaMordell.AuxR


namespace TuriMath.ChowlaMordell.AuxM

open TuriMath.ChowlaMordell TuriMath.ChowlaMordell.AuxR

variable (p : ℕ) [hp : Fact p.Prime]

lemma G_eq_gauss (χ : DirichletCharacter ℂ p) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ p) :
    A.G χ ζ = gaussSum χ (AddChar.zmodChar p hζ.pow_eq_one) := by
  unfold A.G gaussSum
  simp [AddChar.zmodChar_apply]

/-- No nontrivial character modulo 2. -/
lemma eq_one_of_two (χ : DirichletCharacter ℂ 2) : χ = 1 := by
  refine MulChar.ext' ?_
  intro a
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    have hu : u = 1 := by revert u; decide
    subst hu
    rw [Units.val_one, MulChar.map_one, MulChar.map_one]
  · rw [MulChar.map_nonunit _ ha, MulChar.map_nonunit _ ha]

lemma norm_facts (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ p) :
    A.G χ ζ * (starRingEnd ℂ) (A.G χ ζ) = p ∧ ((‖A.G χ ζ‖ : ℝ) : ℂ) ^ 2 = p := by
  have hψ := AddChar.zmodChar_primitive_of_primitive_root p hζ
  have h1 := gaussSum_mul_gaussSum_eq_card hχ hψ
  rw [← star_gaussSum_eq, ZMod.card] at h1
  have h2 : A.G χ ζ * (starRingEnd ℂ) (A.G χ ζ) = p := by
    rw [G_eq_gauss p χ ζ hζ]; exact h1
  refine ⟨h2, ?_⟩
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h2
  exact_mod_cast h2


lemma easy (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ p)
    (h : ∀ a : ℤ, χ (a : ZMod p) = (legendreSym p a : ℂ)) :
    ∃ n : ℕ, 0 < n ∧ (A.G χ ζ / (‖A.G χ ζ‖ : ℂ)) ^ n = 1 := by
  have hquad : χ.IsQuadratic := by
    intro a
    have := h (a.val : ℤ)
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at this
    rw [this]
    by_cases ha : a = 0
    · left
      have : legendreSym p (a.val : ℤ) = 0 := by
        rw [legendreSym.eq_zero_iff]; simpa using ha
      rw [this]; simp
    · right
      have hne : ((a.val : ℤ) : ZMod p) ≠ 0 := by simpa using ha
      rcases legendreSym.eq_one_or_neg_one p hne with h1 | h1 <;> rw [h1] <;> simp
  have hψ := AddChar.zmodChar_primitive_of_primitive_root p hζ
  have hsq := gaussSum_sq hχ hquad hψ
  rw [← G_eq_gauss p χ ζ hζ, ZMod.card] at hsq
  obtain ⟨_, hn⟩ := norm_facts p χ hχ ζ hζ
  have hχ1 : χ (-1) ^ 2 = 1 := by
    rw [← map_pow]; simp
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hn0 : ((‖A.G χ ζ‖ : ℝ) : ℂ) ≠ 0 := by
    intro h0; rw [h0] at hn; simp at hn; exact hp0 hn.symm
  refine ⟨4, by norm_num, ?_⟩
  rw [div_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, hsq, hn, mul_pow, hχ1, one_mul]
  field_simp


lemma isIntegral_of_pow (x : ℂ) (n : ℕ) (hn : 0 < n) (h : x ^ n = 1) : IsIntegral ℤ x := by
  refine ⟨X ^ n - 1, ?_, ?_⟩
  · simpa using monic_X_pow_sub_C (1 : ℤ) hn.ne'
  · simp [h]

lemma sum_mem_S (S : Subalgebra ℤ ℂ) (ζ : ℂ) (hζS : ζ ∈ S) (φ : DirichletCharacter ℂ p)
    (hS : ∀ a, φ a ∈ S) : (∑ a : ZMod p, φ a * ζ ^ a.val) ∈ S :=
  Subalgebra.sum_mem _ fun a _ => mul_mem (hS a) (pow_mem hζS _)

lemma sq_cond (S : Subalgebra ℤ ℂ) (ρ : S →+* T p)
    (hd : ∀ (w g : ℂ), g ∈ S → ∀ n : ℕ, 0 < n → (n : ℂ) * w = g → IsIntegral ℤ w → w ∈ S)
    (g w : ℂ) (hg : g ∈ S) (hw : (p : ℂ) * w = g) (hint : IsIntegral ℤ w) : ρ ⟨g, hg⟩ = 0 := by
  have hwS := hd w g hg p hp.out.pos hw hint
  have : (⟨g, hg⟩ : S) = (p : S) * ⟨w, hwS⟩ := Subtype.ext (by simp [hw])
  rw [this, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]


lemma hard (hp2 : p ≠ 2) (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1) (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ p) (n : ℕ) (hn : 0 < n)
    (hu : (A.G χ ζ / (‖A.G χ ζ‖ : ℂ)) ^ n = 1) :
    ∀ a : ℤ, χ (a : ZMod p) = (legendreSym p a : ℂ) := by
  obtain ⟨S, ρ, ⟨hζS, hρζ⟩, hb, hc, hd⟩ := exists_rho p hp2 ζ hζ
  obtain ⟨hGstar, hnorm⟩ := norm_facts p χ hχ ζ hζ
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hGdef : A.G χ ζ = ∑ a : ZMod p, χ a * ζ ^ a.val := rfl
  have hGidef : A.G χ⁻¹ ζ = ∑ a : ZMod p, χ⁻¹ a * ζ ^ a.val := rfl
  have hGi : A.G χ⁻¹ ζ = χ (-1) * (starRingEnd ℂ) (A.G χ ζ) := by
    rw [G_eq_gauss p χ⁻¹ ζ hζ, G_eq_gauss p χ ζ hζ]; exact gaussSum_inv_eq_conj _ _
  have hχ1 : χ (-1) ^ 2 = 1 := by rw [← map_pow]; simp
  generalize hGc : A.G χ ζ = Gc at hGstar hnorm hu hGi hGdef
  have hn0 : (‖Gc‖ : ℂ) ≠ 0 := by
    intro h0; rw [h0] at hnorm; simp at hnorm; exact hp0 hnorm.symm
  generalize hudef : Gc / (‖Gc‖ : ℂ) = u at hu
  have hu0 : u ≠ 0 := fun h => by rw [h, zero_pow hn.ne'] at hu; exact zero_ne_one hu
  have hGu : Gc = u * ‖Gc‖ := by rw [← hudef]; field_simp
  have hGsq : Gc ^ 2 = u ^ 2 * p := by
    calc Gc ^ 2 = (u * ‖Gc‖) ^ 2 := by rw [← hGu]
      _ = u ^ 2 * p := by rw [mul_pow, hnorm]
  have hcsq : (starRingEnd ℂ Gc) ^ 2 = (u ^ 2)⁻¹ * p := by
    have h1 : (starRingEnd ℂ Gc) ^ 2 * (u ^ 2 * p) = (p : ℂ) ^ 2 := by
      rw [← hGsq, ← mul_pow, mul_comm, hGstar]
    rw [eq_comm, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero 2 hu0)]
    apply mul_left_cancel₀ hp0
    linear_combination -h1
  have hGisq : (∑ a : ZMod p, χ⁻¹ a * ζ ^ a.val) ^ 2 = (u ^ 2)⁻¹ * p := by
    rw [← hGidef, hGi, mul_pow, hχ1, one_mul, hcsq]
  have hε1 : IsIntegral ℤ (u ^ 2) :=
    isIntegral_of_pow _ n hn (by rw [← pow_mul, mul_comm, pow_mul, hu, one_pow])
  have hε2 : IsIntegral ℤ ((u ^ 2)⁻¹) :=
    isIntegral_of_pow _ n hn (by rw [inv_pow, ← pow_mul, mul_comm, pow_mul, hu, one_pow, inv_one])
  obtain ⟨k, hk1, hk2, hSχ, hχk⟩ := char_data p S ρ hb χ
  obtain ⟨k', hk1', hk2', hSχ', hχk'⟩ := char_data p S ρ hb χ⁻¹
  have hG1 : (∑ a : ZMod p, χ a * ζ ^ a.val) ^ 2 ∈ S :=
    pow_mem (sum_mem_S p S ζ hζS χ hSχ) 2
  have hG2 : (∑ a : ZMod p, χ⁻¹ a * ζ ^ a.val) ^ 2 ∈ S :=
    pow_mem (sum_mem_S p S ζ hζS χ⁻¹ hSχ') 2
  have hb1 : 2 * k ≤ p - 1 := by
    refine bound_of_sq p S ρ ζ hζS hρζ χ k hk1 hk2 hSχ hχk hG1 ?_
    refine sq_cond p S ρ hd _ (u ^ 2) hG1 ?_ hε1
    rw [← hGdef, hGsq]; ring
  have hb2 : 2 * k' ≤ p - 1 := by
    refine bound_of_sq p S ρ ζ hζS hρζ χ⁻¹ k' hk1' hk2' hSχ' hχk' hG2 ?_
    refine sq_cond p S ρ hd _ ((u ^ 2)⁻¹) hG2 ?_ hε2
    rw [hGisq]; ring
  obtain ⟨η, hη⟩ := exists_prim_root_zmod p
  have hη0 : η ≠ 0 := hη.ne_zero (by have := hp.out.one_lt; omega)
  have hkk : k + k' = p - 1 := by
    have h1 : χ η * χ⁻¹ η = 1 := by
      rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply (Ne.isUnit hη0)]
    have h2 : (⟨χ η, hSχ η⟩ : S) * ⟨χ⁻¹ η, hSχ' η⟩ = 1 := Subtype.ext (by simpa using h1)
    have h3 := congrArg ρ h2
    rw [map_mul, map_one, hχk, hχk', ← map_mul] at h3
    have h4 : η ^ k * η ^ k' = 1 := by
      apply algebraMap_T_injective p
      rw [h3, map_one]
    rw [← pow_add] at h4
    obtain ⟨c, hc'⟩ := hη.dvd_of_pow_eq_one _ h4
    rcases c with _ | c
    · omega
    · nlinarith
  have hk : k = p / 2 := by omega
  intro a
  by_cases h0 : (a : ZMod p) = 0
  · rw [h0, MulChar.map_zero, (legendreSym.eq_zero_iff p a).2 h0]; simp
  · have hleg := legendreSym.eq_one_or_neg_one p h0
    set L : ℤ := legendreSym p a with hL
    have hLsq : (L : ℂ) * L = 1 := by rcases hleg with h | h <;> rw [h] <;> simp
    have hzS : χ (a : ZMod p) * (L : ℂ) ∈ S := mul_mem (hSχ _) (intCast_mem S L)
    have hz : (χ (a : ZMod p) * (L : ℂ)) ^ (p - 1) = 1 := by
      rw [mul_pow, ← map_pow, ZMod.pow_card_sub_one_eq_one h0, map_one, one_mul]
      have hev : Even (p - 1) := by
        rcases hp.out.eq_two_or_odd' with h | h
        · exact absurd h hp2
        · obtain ⟨m, hm⟩ := h
          exact ⟨m, by omega⟩
      rcases hleg with h | h <;> rw [h] <;> simp [hev.neg_one_pow]
    have hρz : ρ ⟨χ (a : ZMod p) * (L : ℂ), hzS⟩ = 1 := by
      have e1 : (⟨χ (a : ZMod p) * (L : ℂ), hzS⟩ : S) = ⟨χ (a : ZMod p), hSχ _⟩ * (L : S) :=
        Subtype.ext (by simp)
      rw [e1, map_mul, hχk, map_intCast]
      have e2 : (L : T p) = algebraMap (ZMod p) (T p) (L : ZMod p) := (map_intCast _ _).symm
      rw [e2, ← map_mul]
      have hLz : (L : ZMod p) = (a : ZMod p) ^ (p / 2) := legendreSym.eq_pow p a
      rw [hLz, ← hk, ← pow_add, ← two_mul, show 2 * k = p - 1 by omega,
        ZMod.pow_card_sub_one_eq_one h0, map_one]
    have h5 := hc _ hzS hz hρz
    calc χ (a : ZMod p) = χ (a : ZMod p) * ((L : ℂ) * L) := by rw [hLsq, mul_one]
      _ = (χ (a : ZMod p) * L) * L := by ring
      _ = L := by rw [h5, one_mul]

end TuriMath.ChowlaMordell.AuxM

open TuriMath.ChowlaMordell.AuxM in
/-- **Chowla–Mordell theorem** (statement A). -/
theorem TuriMath.ChowlaMordell.main : TuriMath.ChowlaMordell.A.Statement := by
  intro p _ χ ζ hχ hζ
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hχ (eq_one_of_two χ)
  constructor
  · rintro ⟨n, hn, hu⟩
    exact hard p hp2 χ hχ ζ hζ n hn hu
  · intro h
    exact easy p χ hχ ζ hζ h
