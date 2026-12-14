import OMAStatements.S_mo_69512
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-!
# Proof of MathOverflow 69512: Normalization and Quotient of Structure Sheaves

Complete proof establishing:
1. Normalization properties of `ν : R_d → R~_d` (injectivity, `IsIntegrallyClosed R~_d`,
   integrality of every element of `R~_d` over `ν(R_d)`, and `ν(y)^(d-2) * R~_d ⊆ ν(R_d)`).
2. Exact graded `k[z, w]`-module splitting `Q_d ≃ ⊕_{1 ≤ t < r ≤ d - 1} k[z, w](-t)`,
   exact Hilbert function for all `m ∈ ℕ`, and exact Hilbert polynomial for `m ≥ d - 2`.
3. Exact Čech cohomology (`h^0 = 0`, `h^1 = Nat.choose (d - 1) 3`) and Euler characteristic
   `χ(ν_* O_{X~_d} / O_{X_d}) = -Nat.choose (d - 1) 3`.
4. Conductor ideal characterization: `c_2 = ⊤`, `(x, y)^(d-2) ≤ c_d` for `d ≥ 2`,
   and `c_d ≤ (x, y)` for `d ≥ 3`.
-/

namespace OMA.S_mo_69512

section MonomialStructure

/-- Image exponent of `X_0^{α_0} X_1^{α_1} X_2^{α_2} X_3^{α_3}` under `polyNormMap k d`. -/
private noncomputable def imgExp (d : ℕ) (α : Fin 4 →₀ ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 ((d - 1) * α 0 + d * α 1) +
  Finsupp.single 1 (α 0 + d * α 2) +
  Finsupp.single 2 (α 3)

private lemma imgExp_apply_zero (d : ℕ) (α : Fin 4 →₀ ℕ) :
    imgExp d α 0 = (d - 1) * α 0 + d * α 1 := by
  simp [imgExp]

private lemma imgExp_apply_one (d : ℕ) (α : Fin 4 →₀ ℕ) :
    imgExp d α 1 = α 0 + d * α 2 := by
  simp [imgExp]

private lemma imgExp_apply_two (d : ℕ) (α : Fin 4 →₀ ℕ) :
    imgExp d α 2 = α 3 := by
  simp [imgExp]

private lemma polyNormMap_monomial (k : Type*) [Field k] (d : ℕ) (α : Fin 4 →₀ ℕ) (c : k) :
    polyNormMap k d (MvPolynomial.monomial α c) = MvPolynomial.monomial (imgExp d α) c := by
  rw [MvPolynomial.monomial_eq,
    Finsupp.prod_fintype α (fun i n => (MvPolynomial.X i : MvPolynomial (Fin 4) k) ^ n)
      (fun _ => pow_zero _)]
  simp only [Fin.prod_univ_four, map_mul, map_pow, polyNormMap, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    MvPolynomial.algebraMap_eq]
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  have h0 : (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) k) ^ ((d - 1) * α 0) *
      MvPolynomial.X (1 : Fin 3) ^ α 0 *
      MvPolynomial.X (0 : Fin 3) ^ (d * α 1) * MvPolynomial.X (1 : Fin 3) ^ (d * α 2) *
      MvPolynomial.X (2 : Fin 3) ^ α 3 =
      MvPolynomial.X (0 : Fin 3) ^ ((d - 1) * α 0 + d * α 1) *
      MvPolynomial.X (1 : Fin 3) ^ (α 0 + d * α 2) *
      MvPolynomial.X (2 : Fin 3) ^ α 3 := by
    rw [pow_add, pow_add]; ring
  rw [h0]
  simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul,
    mul_one, imgExp]

private lemma polyNormMap_eq_sum (k : Type*) [Field k] (d : ℕ) (p : MvPolynomial (Fin 4) k) :
    polyNormMap k d p = ∑ α ∈ p.support, MvPolynomial.monomial (imgExp d α) (MvPolynomial.coeff α p) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ => polyNormMap_monomial k d α _

/-- Canonical preimage exponent in `Fin 4 →₀ ℕ` of an image exponent `e : Fin 3 →₀ ℕ`. -/
private noncomputable def preExp (d : ℕ) (e : Fin 3 →₀ ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 (e 1 % d) +
  Finsupp.single 1 ((e 0 - (d - 1) * (e 1 % d)) / d) +
  Finsupp.single 2 (e 1 / d) +
  Finsupp.single 3 (e 2)

private lemma preExp_apply_zero (d : ℕ) (e : Fin 3 →₀ ℕ) : preExp d e 0 = e 1 % d := by
  simp [preExp]

private lemma preExp_apply_one (d : ℕ) (e : Fin 3 →₀ ℕ) :
    preExp d e 1 = (e 0 - (d - 1) * (e 1 % d)) / d := by
  simp [preExp]

private lemma preExp_apply_two (d : ℕ) (e : Fin 3 →₀ ℕ) : preExp d e 2 = e 1 / d := by
  simp [preExp]

private lemma preExp_apply_three (d : ℕ) (e : Fin 3 →₀ ℕ) : preExp d e 3 = e 2 := by
  simp [preExp]

private lemma imgExp_preExp {d : ℕ} (hd : 2 ≤ d) {e : Fin 3 →₀ ℕ}
    (hdvd : d ∣ (e 0 + e 1)) (hle : (d - 1) * (e 1 % d) ≤ e 0) :
    imgExp d (preExp d e) = e := by
  have hdiv : d ∣ (e 0 - (d - 1) * (e 1 % d)) := by
    rcases hdvd with ⟨q, hq⟩
    have hmod : e 1 = d * (e 1 / d) + e 1 % d := (Nat.div_add_mod (e 1) d).symm
    have hmul_r : (d - 1) * (e 1 % d) + e 1 % d = d * (e 1 % d) := by
      cases d with
      | zero => omega
      | succ n => simp [Nat.succ_mul]
    have h1 : e 0 - (d - 1) * (e 1 % d) + d * (e 1 / d + e 1 % d) = d * q := by
      rw [mul_add]; omega
    have hle2 : e 1 / d + e 1 % d ≤ q := by
      have : d * (e 1 / d + e 1 % d) ≤ d * q := by omega
      exact Nat.le_of_mul_le_mul_left this (by omega)
    refine ⟨q - (e 1 / d + e 1 % d), ?_⟩
    rw [Nat.mul_sub]
    omega
  ext i
  fin_cases i
  · change imgExp d (preExp d e) 0 = e 0
    rw [imgExp_apply_zero, preExp_apply_zero, preExp_apply_one, Nat.mul_div_cancel' hdiv]
    omega
  · change imgExp d (preExp d e) 1 = e 1
    rw [imgExp_apply_one, preExp_apply_zero, preExp_apply_two, add_comm]
    exact Nat.div_add_mod (e 1) d
  · change imgExp d (preExp d e) 2 = e 2
    rw [imgExp_apply_two, preExp_apply_three]

private lemma imgExp_satisfies {d : ℕ} (α : Fin 4 →₀ ℕ) :
    (d - 1) * (imgExp d α 1 % d) ≤ imgExp d α 0 := by
  rw [imgExp_apply_one, imgExp_apply_zero, Nat.add_mul_mod_self_left]
  have hmod : α 0 % d ≤ α 0 := Nat.mod_le _ _
  have h1 : (d - 1) * (α 0 % d) ≤ (d - 1) * α 0 := Nat.mul_le_mul_left _ hmod
  omega

/-- Exact monomial characterization of the image `ν(R_d) ⊆ R~_d`. -/
private lemma mem_range_normMap_iff {k : Type*} [Field k] {d : ℕ} (hd : 2 ≤ d)
    (f : NormCoordRing k d) :
    f ∈ Set.range (normMap k d hd) ↔ ∀ e ∈ f.val.support, (d - 1) * (e 1 % d) ≤ e 0 := by
  constructor
  · rintro ⟨x, rfl⟩ e he
    rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
    have hval : (normMap k d hd (Ideal.Quotient.mk (surfaceIdeal k d) p)).val = polyNormMap k d p := rfl
    rw [hval, polyNormMap_eq_sum] at he
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at he
    obtain ⟨α, _, hα⟩ : ∃ α ∈ p.support,
        MvPolynomial.coeff e (MvPolynomial.monomial (imgExp d α) (MvPolynomial.coeff α p)) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact he (Finset.sum_eq_zero hall)
    rw [MvPolynomial.coeff_monomial] at hα
    split_ifs at hα with heq
    · subst heq; exact imgExp_satisfies α
    · exact absurd rfl hα
  · intro hf
    let p : MvPolynomial (Fin 4) k :=
      ∑ e ∈ f.val.support, MvPolynomial.monomial (preExp d e) (MvPolynomial.coeff e f.val)
    refine ⟨Ideal.Quotient.mk (surfaceIdeal k d) p, ?_⟩
    apply Subtype.ext
    change polyNormMap k d p = f.val
    rw [map_sum]
    conv_rhs => rw [f.val.as_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [polyNormMap_monomial, imgExp_preExp hd (f.property e he) (hf e he)]

end MonomialStructure

section Normalization

/-- Reduction of a monomial exponent modulo `x^d = y^(d-1) z` so that the `x`-exponent is `< d`. -/
private noncomputable def redExp (d : ℕ) (α : Fin 4 →₀ ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 (α 0 % d) +
  Finsupp.single 1 (α 1 + (d - 1) * (α 0 / d)) +
  Finsupp.single 2 (α 2 + α 0 / d) +
  Finsupp.single 3 (α 3)

private lemma redExp_apply_zero (d : ℕ) (α : Fin 4 →₀ ℕ) : redExp d α 0 = α 0 % d := by
  simp [redExp]

private lemma redExp_apply_one (d : ℕ) (α : Fin 4 →₀ ℕ) :
    redExp d α 1 = α 1 + (d - 1) * (α 0 / d) := by
  simp [redExp]

private lemma redExp_apply_two (d : ℕ) (α : Fin 4 →₀ ℕ) :
    redExp d α 2 = α 2 + α 0 / d := by
  simp [redExp]

private lemma redExp_apply_three (d : ℕ) (α : Fin 4 →₀ ℕ) : redExp d α 3 = α 3 := by
  simp [redExp]

private lemma redExp_zero_lt {d : ℕ} (hd : 2 ≤ d) (α : Fin 4 →₀ ℕ) :
    redExp d α 0 < d := by
  rw [redExp_apply_zero]
  exact Nat.mod_lt _ (by omega)

private lemma mk_monomial_eq_redExp (k : Type*) [Field k] {d : ℕ}
    (α : Fin 4 →₀ ℕ) (c : k) :
    Ideal.Quotient.mk (surfaceIdeal k d) (MvPolynomial.monomial α c) =
    Ideal.Quotient.mk (surfaceIdeal k d) (MvPolynomial.monomial (redExp d α) c) := by
  have hrel : Ideal.Quotient.mk (surfaceIdeal k d) (MvPolynomial.X (0 : Fin 4) ^ d) =
      Ideal.Quotient.mk (surfaceIdeal k d)
        (MvPolynomial.X (1 : Fin 4) ^ (d - 1) * MvPolynomial.X (2 : Fin 4)) := by
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hpow : Ideal.Quotient.mk (surfaceIdeal k d) (MvPolynomial.X (0 : Fin 4) ^ α 0) =
      Ideal.Quotient.mk (surfaceIdeal k d) (MvPolynomial.X (0 : Fin 4) ^ (α 0 % d)) *
      Ideal.Quotient.mk (surfaceIdeal k d) (MvPolynomial.X (1 : Fin 4) ^ ((d - 1) * (α 0 / d))) *
      Ideal.Quotient.mk (surfaceIdeal k d) (MvPolynomial.X (2 : Fin 4) ^ (α 0 / d)) := by
    conv_lhs => rw [← Nat.mod_add_div (α 0) d]
    rw [pow_add, pow_mul, map_mul, map_pow (Ideal.Quotient.mk (surfaceIdeal k d)) (MvPolynomial.X 0 ^ d),
      hrel, map_mul, mul_pow, ← map_pow, ← pow_mul, ← map_pow, mul_assoc]
  rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq,
    Finsupp.prod_fintype α (fun i n => (MvPolynomial.X i : MvPolynomial (Fin 4) k) ^ n)
      (fun _ => pow_zero _),
    Finsupp.prod_fintype (redExp d α) (fun i n => (MvPolynomial.X i : MvPolynomial (Fin 4) k) ^ n)
      (fun _ => pow_zero _)]
  simp only [Fin.prod_univ_four, map_mul, hpow, redExp_apply_zero, redExp_apply_one,
    redExp_apply_two, redExp_apply_three, pow_add]
  ring

private lemma imgExp_inj_on_lt {d : ℕ} (hd : 2 ≤ d) {α β : Fin 4 →₀ ℕ}
    (hα : α 0 < d) (hβ : β 0 < d) (heq : imgExp d α = imgExp d β) : α = β := by
  have h0 : (d - 1) * α 0 + d * α 1 = (d - 1) * β 0 + d * β 1 := by
    have := congr_arg (fun f => f 0) heq
    simpa [imgExp_apply_zero] using this
  have h1 : α 0 + d * α 2 = β 0 + d * β 2 := by
    have := congr_arg (fun f => f 1) heq
    simpa [imgExp_apply_one] using this
  have h2 : α 3 = β 3 := by
    have := congr_arg (fun f => f 2) heq
    simpa [imgExp_apply_two] using this
  have ha0 : α 0 = β 0 := by
    have hm1 := congr_arg (· % d) h1
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hα, Nat.mod_eq_of_lt hβ] at hm1
    exact hm1
  have ha2 : α 2 = β 2 := by
    have : d * α 2 = d * β 2 := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have ha1 : α 1 = β 1 := by
    rw [ha0] at h0
    have : d * α 1 = d * β 1 := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  ext i
  fin_cases i
  · exact ha0
  · exact ha1
  · exact ha2
  · exact h2

/-- `ν : R_d → R~_d` is injective for all `d ≥ 2`. -/
private lemma normMap_injective (k : Type*) [Field k] {d : ℕ} (hd : 2 ≤ d) :
    Function.Injective (normMap k d hd) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
  let p' : MvPolynomial (Fin 4) k :=
    ∑ α ∈ p.support, MvPolynomial.monomial (redExp d α) (MvPolynomial.coeff α p)
  have hmk : Ideal.Quotient.mk (surfaceIdeal k d) p = Ideal.Quotient.mk (surfaceIdeal k d) p' := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun α _ => mk_monomial_eq_redExp k α _
  rw [hmk] at hx ⊢
  have hsupp : ∀ β ∈ p'.support, β 0 < d := by
    intro β hβ
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hβ
    obtain ⟨α, _, hα⟩ : ∃ α ∈ p.support,
        MvPolynomial.coeff β (MvPolynomial.monomial (redExp d α) (MvPolynomial.coeff α p)) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hβ (Finset.sum_eq_zero hall)
    rw [MvPolynomial.coeff_monomial] at hα
    split_ifs at hα with heq
    · subst heq; exact redExp_zero_lt hd α
    · exact absurd rfl hα
  have hp'0 : polyNormMap k d p' = 0 := congr_arg Subtype.val hx
  have hp'eq : p' = 0 := by
    ext β
    rw [MvPolynomial.coeff_zero]
    by_cases hβ : β ∈ p'.support
    · have hcoeff := congr_arg (MvPolynomial.coeff (imgExp d β)) hp'0
      rw [polyNormMap_eq_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at hcoeff
      have hsum : ∑ γ ∈ p'.support,
          MvPolynomial.coeff (imgExp d β) (MvPolynomial.monomial (imgExp d γ) (MvPolynomial.coeff γ p')) =
          MvPolynomial.coeff β p' := by
        rw [Finset.sum_eq_single β]
        · simp [MvPolynomial.coeff_monomial]
        · intro γ hγ hne
          rw [MvPolynomial.coeff_monomial, if_neg]
          intro heq
          exact hne (imgExp_inj_on_lt hd (hsupp γ hγ) (hsupp β hβ) heq)
        · intro hnot; exact absurd hβ hnot
      rw [hsum] at hcoeff
      exact hcoeff
    · exact MvPolynomial.notMem_support_iff.mp hβ
  rw [hp'eq, map_zero]

/-- If `a, b ∈ R~_d` with `b ≠ 0` and `b.val * f = a.val` in `k[u, v, w]`, then `f ∈ R~_d`. -/
private lemma mem_normCoordRing_of_mul_mem {k : Type*} [Field k] {d : ℕ}
    {a b : NormCoordRing k d} (hb : b ≠ 0) {f : MvPolynomial (Fin 3) k}
    (hmul : b.val * f = a.val) : f ∈ NormCoordRing k d := by
  let fGood : MvPolynomial (Fin 3) k :=
    ∑ m ∈ f.support.filter (fun m => d ∣ (m 0 + m 1)),
      MvPolynomial.monomial m (MvPolynomial.coeff m f)
  let fBad : MvPolynomial (Fin 3) k :=
    ∑ m ∈ f.support.filter (fun m => ¬ d ∣ (m 0 + m 1)),
      MvPolynomial.monomial m (MvPolynomial.coeff m f)
  have hsplit : f = fGood + fBad := by
    conv_lhs => rw [f.as_sum]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hGood_mem : fGood ∈ NormCoordRing k d := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm
    obtain ⟨m', hm', hne⟩ : ∃ m' ∈ f.support.filter (fun m => d ∣ (m 0 + m 1)),
        MvPolynomial.coeff m (MvPolynomial.monomial m' (MvPolynomial.coeff m' f)) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hm (Finset.sum_eq_zero hall)
    rw [MvPolynomial.coeff_monomial] at hne
    split_ifs at hne with heq
    · subst heq; exact (Finset.mem_filter.mp hm').2
    · exact absurd rfl hne
  have hBad_supp : ∀ m ∈ fBad.support, ¬ d ∣ (m 0 + m 1) := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm
    obtain ⟨m', hm', hne⟩ : ∃ m' ∈ f.support.filter (fun m => ¬ d ∣ (m 0 + m 1)),
        MvPolynomial.coeff m (MvPolynomial.monomial m' (MvPolynomial.coeff m' f)) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hm (Finset.sum_eq_zero hall)
    rw [MvPolynomial.coeff_monomial] at hne
    split_ifs at hne with heq
    · subst heq; exact (Finset.mem_filter.mp hm').2
    · exact absurd rfl hne
  have hprod_mem : b.val * fBad ∈ NormCoordRing k d := by
    have heq : b.val * fBad = a.val - b.val * fGood := by
      rw [← hmul, hsplit, mul_add]; ring
    rw [heq]
    exact (NormCoordRing k d).sub_mem a.property ((NormCoordRing k d).mul_mem b.property hGood_mem)
  have hprod_zero : b.val * fBad = 0 := by
    by_contra hne
    have hsupp_ne : (b.val * fBad).support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      exact hne (MvPolynomial.support_eq_empty.mp hemp)
    rcases hsupp_ne with ⟨m, hm⟩
    have hdvd : d ∣ (m 0 + m 1) := hprod_mem m hm
    rcases Finset.mem_add.mp (MvPolynomial.support_mul b.val fBad hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
    have hdvd1 : d ∣ (m₁ 0 + m₁ 1) := b.property m₁ hm₁
    have hndvd2 : ¬ d ∣ (m₂ 0 + m₂ 1) := hBad_supp m₂ hm₂
    have heq2 : (m₁ + m₂) 0 + (m₁ + m₂) 1 = (m₁ 0 + m₁ 1) + (m₂ 0 + m₂ 1) := by
      simp only [Finsupp.add_apply]; ring
    rw [heq2] at hdvd
    exact hndvd2 ((Nat.dvd_add_right hdvd1).mp hdvd)
  have hb0 : b.val ≠ 0 := fun h => hb (Subtype.ext h)
  have hfBad0 : fBad = 0 := (mul_eq_zero.mp hprod_zero).resolve_left hb0
  rw [hsplit, hfBad0, add_zero]
  exact hGood_mem

/-- `R~_d` is integrally closed in its fraction field. -/
private lemma normCoordRing_isIntegrallyClosed (k : Type*) [Field k] (d : ℕ) :
    IsIntegrallyClosed (NormCoordRing k d) := by
  let S := NormCoordRing k d
  let A := MvPolynomial (Fin 3) k
  have : UniqueFactorizationMonoid A := MvPolynomial.uniqueFactorizationMonoid (Fin 3)
  have : IsIntegrallyClosed A := UniqueFactorizationMonoid.instIsIntegrallyClosed
  rw [isIntegrallyClosed_iff (FractionRing S)]
  intro x hx
  rcases IsLocalization.mk'_surjective (nonZeroDivisors S) x with ⟨⟨a, b⟩, rfl⟩
  have hb_ne : (b : S) ≠ 0 := nonZeroDivisors.ne_zero b.property
  have hb_val_ne : ((b : S).val : A) ≠ 0 := fun h => hb_ne (Subtype.ext h)
  have hb_mem : (b : S).val ∈ nonZeroDivisors A := mem_nonZeroDivisors_of_ne_zero hb_val_ne
  let ι : S →+* A := S.val.toRingHom
  have hι_mem : nonZeroDivisors S ≤ Submonoid.comap ι (nonZeroDivisors A) := by
    intro y hy
    exact mem_nonZeroDivisors_of_ne_zero (fun h => nonZeroDivisors.ne_zero hy (Subtype.ext h))
  let φ : FractionRing S →+* FractionRing A :=
    IsLocalization.map (FractionRing A) ι hι_mem
  have hx_intA : IsIntegral A (φ (IsLocalization.mk' (FractionRing S) a b)) := by
    rcases hx with ⟨p, hp_monic, hp_eval⟩
    refine ⟨p.map ι, hp_monic.map ι, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap A (FractionRing A)).comp ι =
        φ.comp (algebraMap S (FractionRing S)) := by
      ext s
      simp only [RingHom.comp_apply, φ, IsLocalization.map_eq]
    rw [hcomp, ← Polynomial.hom_eval₂, hp_eval, map_zero]
  obtain ⟨f, hf⟩ := (isIntegrallyClosed_iff (FractionRing A)).mp inferInstance hx_intA
  have hmul : (b : S).val * f = a.val := by
    have h1 : φ (IsLocalization.mk' (FractionRing S) a b) =
        IsLocalization.mk' (FractionRing A) a.val ⟨(b : S).val, hb_mem⟩ :=
      IsLocalization.map_mk' (M := nonZeroDivisors S) (T := nonZeroDivisors A) _ _ _
    rw [h1] at hf
    have h2 : algebraMap A (FractionRing A) ((b : S).val * f) =
        algebraMap A (FractionRing A) a.val := by
      rw [map_mul, hf]
      exact IsLocalization.mk'_spec' (FractionRing A) a.val ⟨(b : S).val, hb_mem⟩
    exact IsFractionRing.injective A (FractionRing A) h2
  have hf_mem : f ∈ S := mem_normCoordRing_of_mul_mem hb_ne hmul
  refine ⟨⟨f, hf_mem⟩, ?_⟩
  have hmulS : (b : S) * ⟨f, hf_mem⟩ = a := Subtype.ext hmul
  rw [IsLocalization.eq_mk'_iff_mul_eq, mul_comm, ← map_mul, hmulS]

/-- Every element of `R~_d` is integral over `ν(R_d)`. -/
private lemma normCoordRing_isIntegral (k : Type*) [Field k] {d : ℕ} (hd : 2 ≤ d)
    (g : NormCoordRing k d) : IsIntegral (normMap k d hd).range g := by
  let R := (normMap k d hd).range
  have hmon : ∀ (e : Fin 3 →₀ ℕ) (he : d ∣ (e 0 + e 1)) (c : k),
      (⟨MvPolynomial.monomial e c, by
        intro m hm
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hm
        split_ifs at hm with h
        · subst h; exact he
        · exact absurd rfl hm⟩ : NormCoordRing k d) ∈ integralClosure R (NormCoordRing k d) := by
    intro e he c
    let m : NormCoordRing k d := ⟨MvPolynomial.monomial e c, by
      intro m' hm'
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hm'
      split_ifs at hm' with h
      · subst h; exact he
      · exact absurd rfl hm'⟩
    have hpow_mem : m ^ d ∈ R := by
      change m ^ d ∈ Set.range (normMap k d hd)
      rw [mem_range_normMap_iff hd]
      intro e' he'
      have hval : (m ^ d).val = MvPolynomial.monomial (d • e) (c ^ d) := by
        change (MvPolynomial.monomial e c) ^ d = _
        rw [MvPolynomial.monomial_pow]
      rw [hval, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at he'
      split_ifs at he' with h
      · subst h
        simp only [Finsupp.smul_apply, smul_eq_mul, Nat.mul_mod_right, mul_zero, Nat.zero_le]
      · exact absurd rfl he'
    refine ⟨Polynomial.X ^ d - Polynomial.C ⟨m ^ d, hpow_mem⟩,
      Polynomial.monic_X_pow_sub_C _ (by omega), ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    exact sub_self (m ^ d)
  have hsum : g = ∑ e ∈ g.val.support,
      (⟨MvPolynomial.monomial e (MvPolynomial.coeff e g.val), by
        intro m hm
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hm
        split_ifs at hm with h
        · subst h; exact g.property e (by
            rw [MvPolynomial.mem_support_iff]; exact hm)
        · exact absurd rfl hm⟩ : NormCoordRing k d) := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    exact g.val.as_sum
  change g ∈ integralClosure R (NormCoordRing k d)
  rw [hsum]
  exact (integralClosure R (NormCoordRing k d)).sum_mem fun e he => hmon e (g.property e he) _

end Normalization

section GradedSplitting

private lemma mem_summandIndex {d : ℕ} {p : ℕ × ℕ} :
    p ∈ summandIndex d ↔ p.1 < d ∧ p.2 < d ∧ 1 ≤ p.2 ∧ p.2 < p.1 := by
  simp only [summandIndex, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
    Finset.mem_range]
  tauto

/-- Missing exponent in `Fin 3 →₀ ℕ` corresponding to summand `(r, t)` and `α ∈ Fin 2 →₀ ℕ`:
`u^(t*d - r) * v^(α_0 * d + r) * w^(α_1)`. -/
private noncomputable def missingExp (d r t : ℕ) (α : Fin 2 →₀ ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 (t * d - r) +
  Finsupp.single 1 (α 0 * d + r) +
  Finsupp.single 2 (α 1)

private lemma missingExp_apply_zero (d r t : ℕ) (α : Fin 2 →₀ ℕ) :
    missingExp d r t α 0 = t * d - r := by simp [missingExp]

private lemma missingExp_apply_one (d r t : ℕ) (α : Fin 2 →₀ ℕ) :
    missingExp d r t α 1 = α 0 * d + r := by simp [missingExp]

private lemma missingExp_apply_two (d r t : ℕ) (α : Fin 2 →₀ ℕ) :
    missingExp d r t α 2 = α 1 := by simp [missingExp]

private lemma missingExp_dvd {d r t : ℕ} (hr : r < d) (ht : 1 ≤ t) (α : Fin 2 →₀ ℕ) :
    d ∣ (missingExp d r t α 0 + missingExp d r t α 1) := by
  rw [missingExp_apply_zero, missingExp_apply_one]
  refine ⟨t + α 0, ?_⟩
  have hrle : r ≤ t * d := by nlinarith
  have h1 : t * d - r + (α 0 * d + r) = t * d + α 0 * d := by omega
  rw [h1, mul_add, mul_comm d t, mul_comm d (α 0)]

private lemma missingExp_deg {d r t : ℕ} (hd : 2 ≤ d) (hr : r < d) (ht : 1 ≤ t) (α : Fin 2 →₀ ℕ) :
    (missingExp d r t α 0 + missingExp d r t α 1) / d + missingExp d r t α 2 = α 0 + α 1 + t := by
  rw [missingExp_apply_zero, missingExp_apply_one, missingExp_apply_two]
  have hrle : r ≤ t * d := by nlinarith
  have hsum : t * d - r + (α 0 * d + r) = (t + α 0) * d := by
    rw [add_mul]; omega
  rw [hsum, Nat.mul_div_cancel _ (by omega)]
  omega

private lemma missingExp_inj {d : ℕ} (hd : 2 ≤ d)
    {p₁ p₂ : ℕ × ℕ} (hp₁ : p₁ ∈ summandIndex d) (hp₂ : p₂ ∈ summandIndex d)
    {α₁ α₂ : Fin 2 →₀ ℕ}
    (heq : missingExp d p₁.1 p₁.2 α₁ = missingExp d p₂.1 p₂.2 α₂) :
    p₁ = p₂ ∧ α₁ = α₂ := by
  rw [mem_summandIndex] at hp₁ hp₂
  have h0 : p₁.2 * d - p₁.1 = p₂.2 * d - p₂.1 := by
    have := congr_arg (fun f => f 0) heq; simpa [missingExp_apply_zero] using this
  have h1 : α₁ 0 * d + p₁.1 = α₂ 0 * d + p₂.1 := by
    have := congr_arg (fun f => f 1) heq; simpa [missingExp_apply_one] using this
  have h2 : α₁ 1 = α₂ 1 := by
    have := congr_arg (fun f => f 2) heq; simpa [missingExp_apply_two] using this
  have hr : p₁.1 = p₂.1 := by
    have hm := congr_arg (· % d) h1
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt hp₁.1, Nat.mod_eq_of_lt hp₂.1] at hm
    exact hm
  have hα0 : α₁ 0 = α₂ 0 := by
    have : α₁ 0 * d = α₂ 0 * d := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega) this
  have ht : p₁.2 = p₂.2 := by
    have hr1 : p₁.1 ≤ p₁.2 * d := by nlinarith [hp₁.1, hp₁.2.2.1]
    have hr2 : p₂.1 ≤ p₂.2 * d := by nlinarith [hp₂.1, hp₂.2.2.1]
    have : p₁.2 * d = p₂.2 * d := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega) this
  refine ⟨Prod.ext hr ht, ?_⟩
  ext i
  fin_cases i
  · exact hα0
  · exact h2

private lemma projComponent_coeff_aux {k : Type*} [Field k] {d : ℕ} (hd : 0 < d) (p : ℕ × ℕ)
    (h : NormCoordRing k d) (α : Fin 2 →₀ ℕ) :
    (∑ e ∈ h.val.support.filter (fun e => e 1 % d = p.1 ∧ e 0 = p.2 * d - p.1),
      if Finsupp.single (0 : Fin 2) (e 1 / d) + Finsupp.single (1 : Fin 2) (e 2) = α
      then MvPolynomial.coeff e h.val else 0) =
    if p.1 < d then MvPolynomial.coeff (missingExp d p.1 p.2 α) h.val else 0 := by
  split_ifs with hlt
  · have hα_of_eq : ∀ e : Fin 3 →₀ ℕ,
        e 1 % d = p.1 → e 0 = p.2 * d - p.1 →
        Finsupp.single (0 : Fin 2) (e 1 / d) + Finsupp.single (1 : Fin 2) (e 2) = α →
        e = missingExp d p.1 p.2 α := by
      intro e h1 h0 hαe
      ext i
      fin_cases i
      · change e 0 = missingExp d p.1 p.2 α 0
        rw [missingExp_apply_zero]; exact h0
      · change e 1 = missingExp d p.1 p.2 α 1
        rw [missingExp_apply_one]
        have hq : e 1 / d = α 0 := by
          have := congr_arg (fun f => f 0) hαe
          simpa using this
        rw [← hq, ← h1, mul_comm (e 1 / d) d]
        exact (Nat.div_add_mod (e 1) d).symm
      · change e 2 = missingExp d p.1 p.2 α 2
        rw [missingExp_apply_two]
        have hc := congr_arg (fun f => f 1) hαe
        simpa using hc
    by_cases hmem : missingExp d p.1 p.2 α ∈
        h.val.support.filter (fun e => e 1 % d = p.1 ∧ e 0 = p.2 * d - p.1)
    · rw [Finset.sum_eq_single (missingExp d p.1 p.2 α)]
      · have hαeq : Finsupp.single (0 : Fin 2) (missingExp d p.1 p.2 α 1 / d) +
            Finsupp.single (1 : Fin 2) (missingExp d p.1 p.2 α 2) = α := by
          ext i
          fin_cases i
          · change (Finsupp.single (0 : Fin 2) (missingExp d p.1 p.2 α 1 / d) +
              Finsupp.single (1 : Fin 2) (missingExp d p.1 p.2 α 2)) 0 = α 0
            simp [missingExp_apply_one, mul_comm (α 0) d, Nat.mul_add_div hd, Nat.div_eq_of_lt hlt]
          · change (Finsupp.single (0 : Fin 2) (missingExp d p.1 p.2 α 1 / d) +
              Finsupp.single (1 : Fin 2) (missingExp d p.1 p.2 α 2)) 1 = α 1
            simp [missingExp_apply_two]
        rw [if_pos hαeq]
      · intro e he hne
        rw [if_neg]
        intro hαe
        have hfilt := (Finset.mem_filter.mp he).2
        exact hne (hα_of_eq e hfilt.1 hfilt.2 hαe)
      · intro hnot; exact absurd hmem hnot
    · have hzero : MvPolynomial.coeff (missingExp d p.1 p.2 α) h.val = 0 := by
        by_contra hc
        apply hmem
        rw [Finset.mem_filter, MvPolynomial.mem_support_iff]
        refine ⟨hc, ?_, by simp [missingExp_apply_zero]⟩
        rw [missingExp_apply_one, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
      rw [hzero]
      refine Finset.sum_eq_zero fun e he => ?_
      rw [if_neg]
      intro hαe
      have hfilt := (Finset.mem_filter.mp he).2
      exact hmem ((hα_of_eq e hfilt.1 hfilt.2 hαe) ▸ he)
  · refine Finset.sum_eq_zero fun e he => ?_
    have hfilt := (Finset.mem_filter.mp he).2
    have : e 1 % d < d := Nat.mod_lt _ hd
    omega

/-- Linear projection from `R~_d` to the `p`-th summand `k[z, w]` for `p = (r, t) ∈ summandIndex d`. -/
private noncomputable def projComponent (k : Type*) [Field k] {d : ℕ} (hd : 0 < d) (p : ℕ × ℕ) :
    NormCoordRing k d →ₗ[k] MvPolynomial (Fin 2) k where
  toFun f :=
    ∑ e ∈ f.val.support.filter (fun e => e 1 % d = p.1 ∧ e 0 = p.2 * d - p.1),
      MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (e 1 / d) + Finsupp.single (1 : Fin 2) (e 2))
        (MvPolynomial.coeff e f.val)
  map_add' f g := by
    ext α
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [projComponent_coeff_aux hd p (f + g) α, projComponent_coeff_aux hd p f α,
      projComponent_coeff_aux hd p g α]
    split_ifs <;> simp [MvPolynomial.coeff_add]
  map_smul' c f := by
    ext α
    simp only [RingHom.id_apply, MvPolynomial.coeff_smul, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial, smul_eq_mul]
    rw [projComponent_coeff_aux hd p (c • f) α, projComponent_coeff_aux hd p f α]
    split_ifs <;> simp [MvPolynomial.coeff_smul]

private lemma coeff_projComponent {k : Type*} [Field k] {d : ℕ} (hd : 0 < d) {p : ℕ × ℕ}
    (hlt : p.1 < d) (f : NormCoordRing k d) (α : Fin 2 →₀ ℕ) :
    MvPolynomial.coeff α (projComponent k hd p f) =
      MvPolynomial.coeff (missingExp d p.1 p.2 α) f.val := by
  simp only [projComponent, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial]
  rw [projComponent_coeff_aux hd p f α, if_pos hlt]

/-- Full projection `R~_d →ₗ[k] (summandIndex d → k[z, w])`. -/
private noncomputable def projToSum (k : Type*) [Field k] {d : ℕ} (hd : 0 < d) :
    NormCoordRing k d →ₗ[k] (summandIndex d → MvPolynomial (Fin 2) k) :=
  LinearMap.pi fun i => projComponent k hd i.val

/-- Right inverse lifting `(summandIndex d → k[z, w]) → R~_d`. -/
private noncomputable def liftFromSum (k : Type*) [Field k] (d : ℕ)
    (v : summandIndex d → MvPolynomial (Fin 2) k) : NormCoordRing k d :=
  ⟨∑ i : summandIndex d, ∑ α ∈ (v i).support,
      MvPolynomial.monomial (missingExp d i.val.1 i.val.2 α) (MvPolynomial.coeff α (v i)),
    by
      refine (NormCoordRing k d).sum_mem fun i _ => (NormCoordRing k d).sum_mem fun α _ => ?_
      intro e he
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at he
      split_ifs at he with h
      · subst h
        have hi := mem_summandIndex.mp i.property
        exact missingExp_dvd hi.1 hi.2.2.1 α
      · exact absurd rfl he⟩

private lemma projToSum_liftFromSum (k : Type*) [Field k] {d : ℕ} (hd : 2 ≤ d)
    (v : summandIndex d → MvPolynomial (Fin 2) k) :
    projToSum k (by omega : 0 < d) (liftFromSum k d v) = v := by
  ext i α
  have hi := mem_summandIndex.mp i.property
  simp only [projToSum, LinearMap.pi_apply, coeff_projComponent (by omega : 0 < d) hi.1, liftFromSum,
    MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single i]
  · by_cases hα : α ∈ (v i).support
    · rw [Finset.sum_eq_single α]
      · simp
      · intro β _ hne
        rw [if_neg]
        intro heq
        exact hne (missingExp_inj hd i.property i.property heq).2
      · intro hnot; exact absurd hα hnot
    · rw [MvPolynomial.notMem_support_iff.mp hα]
      refine Finset.sum_eq_zero fun β hβ => ?_
      rw [if_neg]
      intro heq
      have hβeq : β = α := (missingExp_inj hd i.property i.property heq).2
      exact hα (hβeq ▸ hβ)
  · intro j _ hji
    refine Finset.sum_eq_zero fun β _ => ?_
    rw [if_neg]
    intro heq
    exact hji (Subtype.ext (missingExp_inj hd j.property i.property heq).1)
  · intro hnot; exact absurd (Finset.mem_univ i) hnot

private lemma ker_projToSum (k : Type*) [Field k] {d : ℕ} (hd : 2 ≤ d) :
    LinearMap.ker (projToSum k (by omega : 0 < d)) = LinearMap.range (normMap k d hd).toLinearMap := by
  ext f
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  change projToSum k (by omega : 0 < d) f = 0 ↔ f ∈ Set.range (normMap k d hd)
  rw [mem_range_normMap_iff hd]
  constructor
  · intro h0 e he
    by_contra hlt
    push Not at hlt
    have hdvd : d ∣ (e 0 + e 1) := f.property e he
    let r := e 1 % d
    have hr_lt : r < d := Nat.mod_lt _ (by omega)
    have hr_pos : 1 ≤ r := by
      by_contra hr0
      have : r = 0 := by omega
      simp [r, this] at hlt
    have hdvd_r : d ∣ (e 0 + r) := by
      rcases hdvd with ⟨q, hq⟩
      have hmod : e 1 = d * (e 1 / d) + r := (Nat.div_add_mod (e 1) d).symm
      refine ⟨q - e 1 / d, ?_⟩
      have hle : e 1 / d ≤ q := by
        have : d * (e 1 / d) ≤ d * q := by omega
        exact Nat.le_of_mul_le_mul_left this (by omega)
      rw [Nat.mul_sub]; omega
    let t := (e 0 + r) / d
    have htd : t * d = e 0 + r := by
      rw [mul_comm]
      exact Nat.mul_div_cancel' hdvd_r
    have ht_pos : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with ht0 | htpos
      · rw [ht0, zero_mul] at htd; omega
      · exact htpos
    have ht_lt_r : t < r := by
      have hdm : (d - 1) * r + r = r * d := by
        rw [Nat.sub_mul, one_mul, mul_comm d r]
        have : r ≤ r * d := by nlinarith
        omega
      have hlt' : e 0 < (d - 1) * r := hlt
      have : t * d < r * d := by omega
      exact (Nat.mul_lt_mul_right (by omega : 0 < d)).mp this
    have hi : (r, t) ∈ summandIndex d := mem_summandIndex.mpr ⟨hr_lt, lt_trans ht_lt_r hr_lt, ht_pos, ht_lt_r⟩
    let α : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) (e 1 / d) + Finsupp.single (1 : Fin 2) (e 2)
    have he_eq : missingExp d r t α = e := by
      ext j
      fin_cases j
      · change missingExp d r t α 0 = e 0
        rw [missingExp_apply_zero]; omega
      · change missingExp d r t α 1 = e 1
        rw [missingExp_apply_one]
        have hα0 : α 0 = e 1 / d := by simp [α]
        rw [hα0, mul_comm]
        exact Nat.div_add_mod (e 1) d
      · change missingExp d r t α 2 = e 2
        simp [missingExp_apply_two, α]
    have hc0 := congr_arg (fun v => MvPolynomial.coeff α (v ⟨(r, t), hi⟩)) h0
    simp only [Pi.zero_apply, MvPolynomial.coeff_zero, projToSum, LinearMap.pi_apply] at hc0
    rw [coeff_projComponent (by omega : 0 < d) (p := (r, t)) hr_lt, he_eq] at hc0
    exact (MvPolynomial.mem_support_iff.mp he) hc0
  · intro hf
    ext i α
    have hi := mem_summandIndex.mp i.property
    simp only [Pi.zero_apply, MvPolynomial.coeff_zero, projToSum, LinearMap.pi_apply,
      coeff_projComponent (by omega : 0 < d) hi.1]
    by_contra hc
    have hmem : missingExp d i.val.1 i.val.2 α ∈ f.val.support :=
      MvPolynomial.mem_support_iff.mpr hc
    have hle := hf _ hmem
    rw [missingExp_apply_one, missingExp_apply_zero, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt hi.1] at hle
    have h1 : (d - 1) * i.val.1 + i.val.1 = i.val.1 * d := by
      rw [Nat.sub_mul, one_mul, mul_comm d]
      have : i.val.1 ≤ i.val.1 * d := by nlinarith
      omega
    have hrle : i.val.1 ≤ i.val.2 * d := by nlinarith [hi.2.2.1, hi.1]
    have : i.val.1 * d ≤ i.val.2 * d := by omega
    have : i.val.1 ≤ i.val.2 := Nat.le_of_mul_le_mul_right this (by omega)
    omega

/-- The `k`-linear equivalence `Q_d ≃ₗ[k] (summandIndex d → k[z, w])`. -/
private noncomputable def quotientEquiv (k : Type*) [Field k] {d : ℕ} (hd : 2 ≤ d) :
    NormQuotient k d hd ≃ₗ[k] (summandIndex d → MvPolynomial (Fin 2) k) :=
  (Submodule.quotEquivOfEq _ _ (ker_projToSum k hd).symm).trans
    (LinearMap.quotKerEquivOfSurjective (projToSum k (by omega : 0 < d)) fun v =>
      ⟨liftFromSum k d v, projToSum_liftFromSum k hd v⟩)

private lemma quotientEquiv_mk (k : Type*) [Field k] {d : ℕ} (hd : 2 ≤ d)
    (f : NormCoordRing k d) :
    quotientEquiv k hd (Submodule.Quotient.mk f) = projToSum k (by omega : 0 < d) f := rfl

private lemma projToSum_lineInclusion_mul (k : Type*) [Field k] {d : ℕ} (hd : 2 ≤ d)
    (p : MvPolynomial (Fin 2) k) (f : NormCoordRing k d) :
    projToSum k (by omega : 0 < d) (lineInclusion k d p * f) =
      fun i => p * projToSum k (by omega : 0 < d) f i := by
  induction p using MvPolynomial.induction_on generalizing f with
  | C a =>
    ext i α
    have hval : lineInclusion k d (MvPolynomial.C a) * f = a • f := by
      apply Subtype.ext
      have hc : (lineInclusion k d (MvPolynomial.C a)).val = MvPolynomial.C a := by
        simp [lineInclusion, MvPolynomial.algebraMap_eq]
      change (lineInclusion k d (MvPolynomial.C a)).val * f.val = a • f.val
      rw [hc, MvPolynomial.C_mul']
    rw [hval, map_smul]
    simp [MvPolynomial.C_mul']
  | add p q hp hq =>
    rw [map_add, add_mul, map_add, hp, hq]
    ext i α
    simp [add_mul]
  | mul_X p j hp =>
    rw [map_mul (lineInclusion k d), mul_assoc, hp (lineInclusion k d (MvPolynomial.X j) * f)]
    funext i
    have hi := mem_summandIndex.mp i.property
    rw [mul_assoc]
    congr 1
    ext β
    simp only [projToSum, LinearMap.pi_apply, coeff_projComponent (by omega : 0 < d) hi.1]
    fin_cases j
    · change MvPolynomial.coeff (missingExp d i.val.1 i.val.2 β)
          (lineInclusion k d (MvPolynomial.X 0) * f).val =
        MvPolynomial.coeff β (MvPolynomial.X 0 * projComponent k (by omega : 0 < d) i.val f)
      have hval : (lineInclusion k d (MvPolynomial.X 0) * f).val =
          MvPolynomial.monomial (Finsupp.single (1 : Fin 3) d) (1 : k) * f.val := by
        simp [lineInclusion, MvPolynomial.X_pow_eq_monomial]
      rw [hval, MvPolynomial.coeff_monomial_mul', MvPolynomial.coeff_X_mul']
      by_cases hβ0 : 1 ≤ β 0
      · have hmem : (0 : Fin 2) ∈ β.support := Finsupp.mem_support_iff.mpr (by omega)
        have hle3 : Finsupp.single (1 : Fin 3) d ≤ missingExp d i.val.1 i.val.2 β := by
          intro idx; fin_cases idx
          · change (Finsupp.single (1 : Fin 3) d) 0 ≤ missingExp d i.val.1 i.val.2 β 0; simp
          · change (Finsupp.single (1 : Fin 3) d) 1 ≤ missingExp d i.val.1 i.val.2 β 1
            rw [Finsupp.single_eq_same, missingExp_apply_one]; nlinarith
          · change (Finsupp.single (1 : Fin 3) d) 2 ≤ missingExp d i.val.1 i.val.2 β 2; simp
        rw [if_pos hle3, if_pos hmem, one_mul, coeff_projComponent (by omega : 0 < d) hi.1]
        congr 1
        ext idx
        fin_cases idx
        · change (missingExp d i.val.1 i.val.2 β - Finsupp.single (1 : Fin 3) d) 0 =
            missingExp d i.val.1 i.val.2 (β - Finsupp.single (0 : Fin 2) (1 : ℕ)) 0
          simp [missingExp_apply_zero]
        · change (missingExp d i.val.1 i.val.2 β - Finsupp.single (1 : Fin 3) d) 1 =
            missingExp d i.val.1 i.val.2 (β - Finsupp.single (0 : Fin 2) (1 : ℕ)) 1
          simp only [Finsupp.tsub_apply, missingExp_apply_one, Finsupp.single_eq_same,
            Nat.sub_mul, one_mul]
          have : d ≤ β 0 * d := by nlinarith
          omega
        · change (missingExp d i.val.1 i.val.2 β - Finsupp.single (1 : Fin 3) d) 2 =
            missingExp d i.val.1 i.val.2 (β - Finsupp.single (0 : Fin 2) (1 : ℕ)) 2
          simp [missingExp_apply_two]
      · have hβz : β 0 = 0 := by omega
        have hnot : (0 : Fin 2) ∉ β.support := by simp [hβz]
        have hnot3 : ¬ Finsupp.single (1 : Fin 3) d ≤ missingExp d i.val.1 i.val.2 β := by
          intro hle; have := hle 1
          simp only [missingExp_apply_one, hβz, zero_mul, zero_add, Finsupp.single_eq_same] at this
          omega
        rw [if_neg hnot3, if_neg hnot]
    · change MvPolynomial.coeff (missingExp d i.val.1 i.val.2 β)
          (lineInclusion k d (MvPolynomial.X 1) * f).val =
        MvPolynomial.coeff β (MvPolynomial.X 1 * projComponent k (by omega : 0 < d) i.val f)
      have hval : (lineInclusion k d (MvPolynomial.X 1) * f).val =
          MvPolynomial.monomial (Finsupp.single (2 : Fin 3) (1 : ℕ)) (1 : k) * f.val := by
        simp [lineInclusion]
        rw [MvPolynomial.X]
        left; rfl
      rw [hval, MvPolynomial.coeff_monomial_mul', MvPolynomial.coeff_X_mul']
      by_cases hβ1 : 1 ≤ β 1
      · have hmem : (1 : Fin 2) ∈ β.support := Finsupp.mem_support_iff.mpr (by omega)
        have hle3 : Finsupp.single (2 : Fin 3) (1 : ℕ) ≤ missingExp d i.val.1 i.val.2 β := by
          intro idx; fin_cases idx
          · change (Finsupp.single (2 : Fin 3) (1 : ℕ)) 0 ≤ missingExp d i.val.1 i.val.2 β 0; simp
          · change (Finsupp.single (2 : Fin 3) (1 : ℕ)) 1 ≤ missingExp d i.val.1 i.val.2 β 1; simp
          · change (Finsupp.single (2 : Fin 3) (1 : ℕ)) 2 ≤ missingExp d i.val.1 i.val.2 β 2
            simp [missingExp_apply_two, hβ1]
        rw [if_pos hle3, if_pos hmem, one_mul, coeff_projComponent (by omega : 0 < d) hi.1]
        congr 1
        ext idx
        fin_cases idx
        · change (missingExp d i.val.1 i.val.2 β - Finsupp.single (2 : Fin 3) (1 : ℕ)) 0 =
            missingExp d i.val.1 i.val.2 (β - Finsupp.single (1 : Fin 2) (1 : ℕ)) 0
          simp [missingExp_apply_zero]
        · change (missingExp d i.val.1 i.val.2 β - Finsupp.single (2 : Fin 3) (1 : ℕ)) 1 =
            missingExp d i.val.1 i.val.2 (β - Finsupp.single (1 : Fin 2) (1 : ℕ)) 1
          simp [missingExp_apply_one]
        · change (missingExp d i.val.1 i.val.2 β - Finsupp.single (2 : Fin 3) (1 : ℕ)) 2 =
            missingExp d i.val.1 i.val.2 (β - Finsupp.single (1 : Fin 2) (1 : ℕ)) 2
          simp [missingExp_apply_two]
      · have hβz : β 1 = 0 := by omega
        have hnot : (1 : Fin 2) ∉ β.support := by simp [hβz]
        have hnot3 : ¬ Finsupp.single (2 : Fin 3) (1 : ℕ) ≤ missingExp d i.val.1 i.val.2 β := by
          intro hle; have := hle 2
          simp [missingExp_apply_two, hβz] at this
        rw [if_neg hnot3, if_neg hnot]

private lemma mem_normQuotientDeg_iff (k : Type*) [Field k] {d : ℕ} (hd : 2 ≤ d)
    (m : ℕ) (q : NormQuotient k d hd) :
    q ∈ normQuotientDeg k d hd m ↔
    ∀ i : summandIndex d, ∀ α ∈ (quotientEquiv k hd q i).support, α 0 + α 1 + i.val.2 = m := by
  constructor
  · rintro ⟨g, hg, rfl⟩ i α hα
    have hi := mem_summandIndex.mp i.property
    rw [MvPolynomial.mem_support_iff, Submodule.mkQ_apply, quotientEquiv_mk,
      projToSum, LinearMap.pi_apply, coeff_projComponent (by omega : 0 < d) hi.1] at hα
    have hmem : missingExp d i.val.1 i.val.2 α ∈ g.val.support :=
      MvPolynomial.mem_support_iff.mpr hα
    have hdeg := hg _ hmem
    rw [missingExp_deg hd hi.1 hi.2.2.1 α] at hdeg
    exact hdeg
  · intro hdeg
    let g : NormCoordRing k d := liftFromSum k d (quotientEquiv k hd q)
    refine ⟨g, ?_, ?_⟩
    · intro e he
      rw [MvPolynomial.mem_support_iff] at he
      change MvPolynomial.coeff e (∑ i : summandIndex d, ∑ α ∈ (quotientEquiv k hd q i).support,
        MvPolynomial.monomial (missingExp d i.val.1 i.val.2 α)
          (MvPolynomial.coeff α (quotientEquiv k hd q i))) ≠ 0 at he
      rw [MvPolynomial.coeff_sum] at he
      obtain ⟨i, _, hi'⟩ : ∃ i ∈ Finset.univ,
          MvPolynomial.coeff e (∑ α ∈ (quotientEquiv k hd q i).support,
            MvPolynomial.monomial (missingExp d i.val.1 i.val.2 α)
              (MvPolynomial.coeff α (quotientEquiv k hd q i))) ≠ 0 := by
        by_contra hall; push Not at hall; exact he (Finset.sum_eq_zero hall)
      rw [MvPolynomial.coeff_sum] at hi'
      obtain ⟨α, hα, hα'⟩ : ∃ α ∈ (quotientEquiv k hd q i).support,
          MvPolynomial.coeff e (MvPolynomial.monomial (missingExp d i.val.1 i.val.2 α)
            (MvPolynomial.coeff α (quotientEquiv k hd q i))) ≠ 0 := by
        by_contra hall; push Not at hall; exact hi' (Finset.sum_eq_zero hall)
      rw [MvPolynomial.coeff_monomial] at hα'
      split_ifs at hα' with heq
      · subst heq
        have hi := mem_summandIndex.mp i.property
        rw [missingExp_deg hd hi.1 hi.2.2.1 α]
        exact hdeg i α hα
      · exact absurd rfl hα'
    · apply (quotientEquiv k hd).injective
      rw [Submodule.mkQ_apply, quotientEquiv_mk]
      exact projToSum_liftFromSum k hd (quotientEquiv k hd q)

/-- Subspace of homogeneous polynomials of degree `m - t` in `k[z, w]` (or `0` if `m < t`). -/
private def homLineSub (k : Type*) [Field k] (t m : ℕ) : Submodule k (MvPolynomial (Fin 2) k) where
  carrier := {p | ∀ α ∈ p.support, α 0 + α 1 + t = m}
  add_mem' {p q} hp hq α hα := by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hα) with hα | hα
    · exact hp α hα
    · exact hq α hα
  zero_mem' α hα := by simp at hα
  smul_mem' c p hp α hα := hp α (MvPolynomial.support_smul hα)

private noncomputable def homLineSubEquiv (k : Type*) [Field k] {t m : ℕ} (htm : t ≤ m) :
    homLineSub k t m ≃ₗ[k] (Fin (m - t + 1) → k) where
  toFun p j :=
    MvPolynomial.coeff (Finsupp.single (0 : Fin 2) j.val + Finsupp.single (1 : Fin 2) (m - t - j.val)) p.val
  map_add' p q := by ext j; simp
  map_smul' c p := by ext j; simp
  invFun v :=
    ⟨∑ j : Fin (m - t + 1),
      MvPolynomial.monomial (Finsupp.single (0 : Fin 2) j.val + Finsupp.single (1 : Fin 2) (m - t - j.val)) (v j),
    by
      intro α hα
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hα
      obtain ⟨j, _, hj⟩ : ∃ j ∈ Finset.univ,
          MvPolynomial.coeff α (MvPolynomial.monomial
            (Finsupp.single (0 : Fin 2) j.val + Finsupp.single (1 : Fin 2) (m - t - j.val)) (v j)) ≠ 0 := by
        by_contra hall; push Not at hall; exact hα (Finset.sum_eq_zero hall)
      rw [MvPolynomial.coeff_monomial] at hj
      split_ifs at hj with heq
      · subst heq; simp; omega
      · exact absurd rfl hj⟩
  left_inv p := by
    apply Subtype.ext
    ext α
    change MvPolynomial.coeff α (∑ j : Fin (m - t + 1),
      MvPolynomial.monomial (Finsupp.single (0 : Fin 2) j.val + Finsupp.single (1 : Fin 2) (m - t - j.val))
        (MvPolynomial.coeff (Finsupp.single (0 : Fin 2) j.val + Finsupp.single (1 : Fin 2) (m - t - j.val)) p.val)) =
      MvPolynomial.coeff α p.val
    rw [MvPolynomial.coeff_sum]
    by_cases hα : α ∈ p.val.support
    · have hdeg : α 0 + α 1 + t = m := p.property α hα
      have hlt : α 0 < m - t + 1 := by omega
      let j0 : Fin (m - t + 1) := ⟨α 0, hlt⟩
      rw [Finset.sum_eq_single j0]
      · have heq : Finsupp.single (0 : Fin 2) j0.val + Finsupp.single (1 : Fin 2) (m - t - j0.val) = α := by
          ext idx; fin_cases idx
          · change (Finsupp.single (0 : Fin 2) j0.val + Finsupp.single (1 : Fin 2) (m - t - j0.val)) 0 = α 0
            simp [j0]
          · change (Finsupp.single (0 : Fin 2) j0.val + Finsupp.single (1 : Fin 2) (m - t - j0.val)) 1 = α 1
            simp [j0]; omega
        rw [heq, MvPolynomial.coeff_monomial, if_pos rfl]
      · intro j _ hne
        rw [MvPolynomial.coeff_monomial, if_neg]
        intro heq
        apply hne
        have h0 := congr_arg (fun f => f 0) heq
        exact Fin.ext (by simpa [j0] using h0)
      · intro hnot; exact absurd (Finset.mem_univ j0) hnot
    · rw [MvPolynomial.notMem_support_iff.mp hα]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [MvPolynomial.coeff_monomial]
      split_ifs with heq
      · rw [heq]; exact MvPolynomial.notMem_support_iff.mp hα
      · rfl
  right_inv v := by
    ext j
    change MvPolynomial.coeff (Finsupp.single (0 : Fin 2) j.val + Finsupp.single (1 : Fin 2) (m - t - j.val))
      (∑ j' : Fin (m - t + 1),
        MvPolynomial.monomial (Finsupp.single (0 : Fin 2) j'.val + Finsupp.single (1 : Fin 2) (m - t - j'.val)) (v j')) =
      v j
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single j]
    · rw [MvPolynomial.coeff_monomial, if_pos rfl]
    · intro j' _ hne
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro heq
      apply hne
      have h0 := congr_arg (fun f => f 0) heq
      exact Fin.ext (by simpa using h0)
    · intro hnot; exact absurd (Finset.mem_univ j) hnot

private lemma homLineSub_subsingleton (k : Type*) [Field k] {t m : ℕ} (h : ¬ t ≤ m) :
    Subsingleton (homLineSub k t m) := by
  constructor
  intro p q
  apply Subtype.ext
  have hzero : ∀ r : homLineSub k t m, r.val = 0 := by
    intro r
    by_contra hne
    have hsupp : r.val.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp; exact hne (MvPolynomial.support_eq_empty.mp hemp)
    rcases hsupp with ⟨α, hα⟩
    have := r.property α hα
    omega
  rw [hzero p, hzero q]

private lemma finite_homLineSub (k : Type*) [Field k] (t m : ℕ) :
    Module.Finite k (homLineSub k t m) := by
  by_cases htm : t ≤ m
  · exact Module.Finite.equiv (homLineSubEquiv k htm).symm
  · have := homLineSub_subsingleton k htm
    infer_instance

private lemma finrank_homLineSub (k : Type*) [Field k] (t m : ℕ) :
    Module.finrank k (homLineSub k t m) = if t ≤ m then m - t + 1 else 0 := by
  split_ifs with htm
  · rw [(homLineSubEquiv k htm).finrank_eq, Module.finrank_pi, Fintype.card_fin]
  · have := homLineSub_subsingleton k htm
    exact Module.finrank_zero_of_subsingleton

private lemma finrank_normQuotientDeg (k : Type*) [Field k] {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    Module.finrank k (normQuotientDeg k d hd m) =
      ∑ p ∈ summandIndex d, if p.2 ≤ m then m - p.2 + 1 else 0 := by
  have : ∀ i : summandIndex d, Module.Finite k (homLineSub k i.val.2 m) :=
    fun i => finite_homLineSub k i.val.2 m
  let e : normQuotientDeg k d hd m ≃ₗ[k] ((i : summandIndex d) → homLineSub k i.val.2 m) :=
    { toFun := fun q i =>
        ⟨quotientEquiv k hd q.val i,
          (mem_normQuotientDeg_iff k hd m q.val).mp q.property i⟩
      map_add' := fun q₁ q₂ => by ext i α; simp
      map_smul' := fun c q => by ext i α; simp
      invFun := fun v =>
        ⟨(quotientEquiv k hd).symm (fun i => (v i).val),
          (mem_normQuotientDeg_iff k hd m _).mpr fun i α hα => by
            rw [LinearEquiv.apply_symm_apply] at hα
            exact (v i).property α hα⟩
      left_inv := fun q => by apply Subtype.ext; exact (quotientEquiv k hd).symm_apply_apply q.val
      right_inv := fun v => by
        ext i α
        simp }
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp_rw [finrank_homLineSub]
  exact Finset.sum_attach (summandIndex d) (fun p => if p.2 ≤ m then m - p.2 + 1 else 0)

private lemma summandIndex_succ (d : ℕ) :
    summandIndex (d + 1) =
      summandIndex d ∪ (Finset.Ico 1 d).image (fun t => (d, t)) := by
  ext ⟨r, t⟩
  rw [Finset.mem_union, mem_summandIndex, mem_summandIndex, Finset.mem_image]
  simp only [Finset.mem_Ico, Prod.mk.injEq]
  constructor
  · rintro ⟨hr, ht, ht1, htr⟩
    by_cases hrd : r = d
    · right; refine ⟨t, ⟨ht1, hrd ▸ htr⟩, hrd.symm, rfl⟩
    · left; exact ⟨by omega, by omega, ht1, htr⟩
  · rintro (⟨hr, ht, ht1, htr⟩ | ⟨t', ⟨ht1, htd⟩, rfl, rfl⟩)
    · exact ⟨by omega, by omega, ht1, htr⟩
    · exact ⟨by omega, by omega, ht1, htd⟩

private lemma summandIndex_disjoint (d : ℕ) :
    Disjoint (summandIndex d) ((Finset.Ico 1 d).image (fun t => (d, t))) := by
  rw [Finset.disjoint_left]
  intro p hp himg
  rw [mem_summandIndex] at hp
  simp only [Finset.mem_image, Finset.mem_Ico] at himg
  rcases himg with ⟨t, _, rfl⟩
  exact Nat.lt_irrefl d hp.1

private lemma card_summandIndex (d : ℕ) (hd : 2 ≤ d) :
    (summandIndex d).card = Nat.choose (d - 1) 2 := by
  induction d, hd using Nat.le_induction with
  | base =>
    have : summandIndex 2 = ∅ := by decide
    rw [this]; rfl
  | succ n hn ih =>
    rw [summandIndex_succ, Finset.card_union_of_disjoint (summandIndex_disjoint n), ih,
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Nat.card_Ico]
    have h1 : n + 1 - 1 = (n - 1) + 1 := by omega
    rw [h1, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma sum_pred_summandIndex (d : ℕ) (hd : 2 ≤ d) :
    ∑ p ∈ summandIndex d, (p.2 - 1) = Nat.choose (d - 1) 3 := by
  induction d, hd using Nat.le_induction with
  | base =>
    have : summandIndex 2 = ∅ := by decide
    rw [this]; rfl
  | succ n hn ih =>
    rw [summandIndex_succ, Finset.sum_union (summandIndex_disjoint n), ih,
      Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
    have hsum : ∑ t ∈ Finset.Ico 1 n, (t - 1) = Nat.choose (n - 1) 2 := by
      have hbi : ∑ t ∈ Finset.Ico 1 n, (t - 1) = ∑ j ∈ Finset.range (n - 1), j := by
        refine Finset.sum_bij (fun t _ => t - 1) ?_ ?_ ?_ ?_
        · intro t ht; simp only [Finset.mem_Ico] at ht; simp only [Finset.mem_range]; omega
        · intro t₁ ht₁ t₂ ht₂ h; simp only [Finset.mem_Ico] at ht₁ ht₂; omega
        · intro j hj; simp only [Finset.mem_range] at hj
          exact ⟨j + 1, by simp only [Finset.mem_Ico]; omega, by omega⟩
        · intro t _; rfl
      rw [hbi]
      clear hbi ih hn
      induction (n - 1) with
      | zero => rfl
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [hsum]
    have h1 : n + 1 - 1 = (n - 1) + 1 := by omega
    rw [h1, Nat.choose_succ_succ, add_comm]

private lemma hilbert_poly_normQuotientDeg (k : Type*) [Field k] {d : ℕ} (hd : 2 ≤ d)
    {m : ℕ} (hm : d - 2 ≤ m) :
    (Module.finrank k (normQuotientDeg k d hd m) : ℤ) =
      (Nat.choose (d - 1) 2 : ℤ) * (m : ℤ) - (Nat.choose (d - 1) 3 : ℤ) := by
  rw [finrank_normQuotientDeg k hd m, Nat.cast_sum]
  have hterm : ∀ p ∈ summandIndex d,
      ((if p.2 ≤ m then m - p.2 + 1 else 0 : ℕ) : ℤ) = (m : ℤ) - ((p.2 - 1 : ℕ) : ℤ) := by
    intro p hp
    rw [mem_summandIndex] at hp
    have hpm : p.2 ≤ m := by omega
    rw [if_pos hpm]
    omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    card_summandIndex d hd, ← Nat.cast_sum, sum_pred_summandIndex d hd]

end GradedSplitting

section CechCohomology

private lemma cechDiff_apply (k : Type*) [Field k] (n : ℤ) (f g : ℕ →₀ k) :
    cechDiff k n (f, g) =
      Finsupp.mapDomain (Int.ofNat : ℕ → ℤ) f -
      Finsupp.mapDomain (fun i : ℕ => n - (i : ℤ)) g := rfl

private lemma cechDiff_ker_eq_bot (k : Type*) [Field k] {t : ℕ} (ht : 1 ≤ t) :
    LinearMap.ker (cechDiff k (-(t : ℤ))) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro ⟨f, g⟩ hfg
  rw [LinearMap.mem_ker, cechDiff_apply, sub_eq_zero] at hfg
  have hf : f = 0 := by
    ext j
    have hj := congr_arg (fun h : ℤ →₀ k => h (Int.ofNat j)) hfg
    rw [Finsupp.mapDomain_apply (fun _ _ h => Int.ofNat.inj h)] at hj
    have h0 : Finsupp.mapDomain (fun i : ℕ => -(t : ℤ) - (i : ℤ)) g (Int.ofNat j) = 0 := by
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨i, hi⟩
      dsimp only at hi
      rw [Int.ofNat_eq_natCast] at hi
      omega
    rw [h0] at hj
    exact hj
  have hg : g = 0 := by
    rw [hf, Finsupp.mapDomain_zero] at hfg
    ext i
    have hi := congr_arg (fun h : ℤ →₀ k => h (-(t : ℤ) - (i : ℤ))) hfg.symm
    have hinj : Function.Injective (fun a : ℕ => -(t : ℤ) - (a : ℤ)) := fun a b h => by
      dsimp only at h; omega
    rw [Finsupp.mapDomain_apply hinj] at hi
    exact hi
  exact Prod.ext hf hg

/-- Evaluation of a Laurent polynomial in `ℤ →₀ k` on the gap `{-1, -2, ..., -(t-1)}`. -/
private def evalGap (k : Type*) [Field k] (t : ℕ) : (ℤ →₀ k) →ₗ[k] (Fin (t - 1) → k) where
  toFun h j := h (-(j.val + 1 : ℤ))
  map_add' h₁ h₂ := by ext j; simp
  map_smul' c h := by ext j; simp

private lemma evalGap_surjective (k : Type*) [Field k] (t : ℕ) :
    Function.Surjective (evalGap k t) := by
  intro v
  refine ⟨∑ j : Fin (t - 1), Finsupp.single (-(j.val + 1 : ℤ)) (v j), ?_⟩
  ext j
  simp only [evalGap, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.coe_finsetSum, Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hne
    rw [Finsupp.single_eq_of_ne]
    intro h; exact hne (Fin.ext (by omega))
  · intro hnot; exact absurd (Finset.mem_univ j) hnot

private lemma ker_evalGap (k : Type*) [Field k] {t : ℕ} (ht : 1 ≤ t) :
    LinearMap.ker (evalGap k t) = LinearMap.range (cechDiff k (-(t : ℤ))) := by
  ext h
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hh
    let f : ℕ →₀ k := Finsupp.onFinset (h.support.image Int.toNat) (fun a => h (a : ℤ)) (by
      intro a ha
      rw [Finset.mem_image]
      exact ⟨(a : ℤ), Finsupp.mem_support_iff.mpr ha, Int.toNat_natCast a⟩)
    let g : ℕ →₀ k := Finsupp.onFinset (h.support.image (fun z => (-(t : ℤ) - z).toNat))
      (fun b => -h (-(t : ℤ) - (b : ℤ))) (by
      intro b hb
      rw [Finset.mem_image]
      refine ⟨-(t : ℤ) - (b : ℤ), Finsupp.mem_support_iff.mpr (neg_ne_zero.mp hb), ?_⟩
      have : -(t : ℤ) - (-(t : ℤ) - (b : ℤ)) = (b : ℤ) := by ring
      rw [this, Int.toNat_natCast])
    refine ⟨(f, g), ?_⟩
    ext z
    rw [cechDiff_apply, Finsupp.sub_apply]
    by_cases hz0 : 0 ≤ z
    · lift z to ℕ using hz0
      have hzof : (z : ℤ) = Int.ofNat z := rfl
      rw [hzof, Finsupp.mapDomain_apply (fun _ _ h => Int.ofNat.inj h)]
      have h0 : Finsupp.mapDomain (fun i : ℕ => -(t : ℤ) - (i : ℤ)) g (Int.ofNat z) = 0 := by
        rw [Finsupp.mapDomain_of_notMem_range]
        rintro ⟨i, hi⟩
        dsimp only at hi
        rw [Int.ofNat_eq_natCast] at hi
        omega
      rw [h0, sub_zero]
      rfl
    · by_cases hzt : z ≤ -(t : ℤ)
      · have hpos : 0 ≤ -(t : ℤ) - z := by omega
        set b : ℕ := (-(t : ℤ) - z).toNat
        have hzb : z = -(t : ℤ) - (b : ℤ) := by
          have hb : (b : ℤ) = -(t : ℤ) - z := Int.toNat_of_nonneg hpos
          omega
        rw [hzb]
        have h0 : Finsupp.mapDomain (Int.ofNat : ℕ → ℤ) f (-(t : ℤ) - (b : ℤ)) = 0 := by
          rw [Finsupp.mapDomain_of_notMem_range]
          rintro ⟨a, ha⟩
          rw [Int.ofNat_eq_natCast] at ha
          omega
        have hinj : Function.Injective (fun i : ℕ => -(t : ℤ) - (i : ℤ)) := fun a b' h' => by
          dsimp only at h'; omega
        rw [h0, zero_sub, Finsupp.mapDomain_apply hinj]
        change -(-h (-(t : ℤ) - (b : ℤ))) = _
        rw [neg_neg]
      · have h0 : Finsupp.mapDomain (Int.ofNat : ℕ → ℤ) f z = 0 := by
          rw [Finsupp.mapDomain_of_notMem_range]
          rintro ⟨a, ha⟩
          rw [Int.ofNat_eq_natCast] at ha
          omega
        have h1 : Finsupp.mapDomain (fun i : ℕ => -(t : ℤ) - (i : ℤ)) g z = 0 := by
          rw [Finsupp.mapDomain_of_notMem_range]
          rintro ⟨i, hi⟩
          dsimp only at hi; omega
        rw [h0, h1, sub_self]
        have hlt : (-z - 1).toNat < t - 1 := by omega
        have hj := congr_fun hh ⟨(-z - 1).toNat, hlt⟩
        simp only [evalGap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hj
        have hzeq : -(((-z - 1).toNat : ℤ) + 1) = z := by
          have : ((-z - 1).toNat : ℤ) = -z - 1 := Int.toNat_of_nonneg (by omega)
          omega
        rw [hzeq] at hj
        exact hj.symm
  · rintro ⟨⟨f, g⟩, rfl⟩
    ext j
    simp only [evalGap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, cechDiff_apply,
      Finsupp.sub_apply]
    have h0 : Finsupp.mapDomain (Int.ofNat : ℕ → ℤ) f (-(j.val + 1 : ℤ)) = 0 := by
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨a, ha⟩
      rw [Int.ofNat_eq_natCast] at ha
      omega
    have h1 : Finsupp.mapDomain (fun i : ℕ => -(t : ℤ) - (i : ℤ)) g (-(j.val + 1 : ℤ)) = 0 := by
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨i, hi⟩
      dsimp only at hi
      have := j.isLt
      omega
    rw [h0, h1, sub_self]

private lemma finrank_cechDiff_coker (k : Type*) [Field k] {t : ℕ} (ht : 1 ≤ t) :
    Module.finrank k ((ℤ →₀ k) ⧸ LinearMap.range (cechDiff k (-(t : ℤ)))) = t - 1 := by
  let e : ((ℤ →₀ k) ⧸ LinearMap.range (cechDiff k (-(t : ℤ)))) ≃ₗ[k] (Fin (t - 1) → k) :=
    (Submodule.quotEquivOfEq _ _ (ker_evalGap k ht).symm).trans
      (LinearMap.quotKerEquivOfSurjective (evalGap k t) (evalGap_surjective k t))
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_fin]

end CechCohomology

section Conductor

private lemma conductorIdeal_eq_top_of_two (k : Type*) [Field k] (hd : 2 ≤ 2) :
    conductorIdeal k 2 hd = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  intro g
  rw [map_one, one_mul, mem_range_normMap_iff hd]
  intro e he
  have hdvd : 2 ∣ (e 0 + e 1) := g.property e he
  omega

private lemma ideal_span_pair_pow_le {R : Type*} [CommRing R] (a b : R) (n : ℕ)
    (I : Ideal R) (h : ∀ i j : ℕ, i + j = n → a ^ i * b ^ j ∈ I) :
    Ideal.span ({a, b} : Set R) ^ n ≤ I := by
  induction n generalizing I with
  | zero =>
    rw [pow_zero]
    have h1 := h 0 0 rfl
    simp only [pow_zero, mul_one] at h1
    rw [Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
    exact h1
  | succ m ih =>
    rw [pow_succ, Ideal.mul_le]
    intro x hx y hy
    have hxa : x * a ∈ I := by
      have hle : Ideal.span ({a, b} : Set R) ^ m ≤ Submodule.colon I {a} := by
        apply ih
        intro i j hij
        rw [Submodule.mem_colon_singleton]
        have := h (i + 1) j (by omega)
        rw [pow_succ] at this
        simpa [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using this
      simpa [smul_eq_mul, mul_comm] using Submodule.mem_colon_singleton.mp (hle hx)
    have hxb : x * b ∈ I := by
      have hle : Ideal.span ({a, b} : Set R) ^ m ≤ Submodule.colon I {b} := by
        apply ih
        intro i j hij
        rw [Submodule.mem_colon_singleton]
        have := h i (j + 1) (by omega)
        rw [pow_succ] at this
        simpa [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using this
      simpa [smul_eq_mul, mul_comm] using Submodule.mem_colon_singleton.mp (hle hx)
    have hcolon : Ideal.span ({a, b} : Set R) ≤ Submodule.colon I {x} := by
      rw [Ideal.span_le]
      rintro z (rfl | rfl)
      · rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]; exact hxa
      · rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]; exact hxb
    simpa [smul_eq_mul, mul_comm] using Submodule.mem_colon_singleton.mp (hcolon hy)

private lemma singularLineIdeal_pow_le_conductorIdeal (k : Type*) [Field k] {d : ℕ} (hd : 2 ≤ d) :
    singularLineIdeal k d ^ (d - 2) ≤ conductorIdeal k d hd := by
  apply ideal_span_pair_pow_le
  intro i j hij g
  rw [mem_range_normMap_iff hd]
  intro e he
  have hval : (normMap k d hd
      (Ideal.Quotient.mk (surfaceIdeal k d) (MvPolynomial.X 0) ^ i *
        Ideal.Quotient.mk (surfaceIdeal k d) (MvPolynomial.X 1) ^ j) * g).val =
      MvPolynomial.monomial (Finsupp.single 0 (i * (d - 1) + j * d) + Finsupp.single 1 i) (1 : k) *
        g.val := by
    change polyNormMap k d (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j) * g.val = _
    rw [map_mul, map_pow, map_pow]
    simp only [polyNormMap, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_pow, ← pow_mul, ← pow_mul]
    have hmul : (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) k) ^ ((d - 1) * i) *
        MvPolynomial.X (1 : Fin 3) ^ i *
        MvPolynomial.X (0 : Fin 3) ^ (d * j) =
        MvPolynomial.X (0 : Fin 3) ^ (i * (d - 1) + j * d) * MvPolynomial.X (1 : Fin 3) ^ i := by
      rw [pow_add, mul_comm i (d - 1), mul_comm j d]; ring
    rw [hmul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul, mul_one]
  rw [hval] at he
  rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ he) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hm₁
  have hm1 : m₁ = Finsupp.single 0 (i * (d - 1) + j * d) + Finsupp.single 1 i := by
    by_contra hne; exact hm₁ (if_neg (Ne.symm hne))
  subst hm1
  have hdvd2 : d ∣ (m₂ 0 + m₂ 1) := g.property m₂ hm₂
  simp only [Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1), add_zero, zero_add]
  let r := m₂ 1 % d
  have hr_lt : r < d := Nat.mod_lt _ (by omega)
  have hmod_eq : (i + m₂ 1) % d = (i + r) % d := by
    rw [Nat.add_mod, Nat.add_mod i r, Nat.mod_mod]
  rw [hmod_eq]
  by_cases hir : i + r < d
  · rw [Nat.mod_eq_of_lt hir, mul_add]
    by_cases hr0 : r = 0
    · rw [hr0, mul_zero, add_zero, mul_comm (d - 1) i]; omega
    · have ha_ge : d - r ≤ m₂ 0 := by
        rcases hdvd2 with ⟨q, hq⟩
        have hdiv : m₂ 1 = d * (m₂ 1 / d) + r := (Nat.div_add_mod (m₂ 1) d).symm
        have hqgt : m₂ 1 / d < q := by
          by_contra hle; push Not at hle
          have : d * q ≤ d * (m₂ 1 / d) := Nat.mul_le_mul_left d hle
          omega
        have : d * (m₂ 1 / d + 1) ≤ d * q := Nat.mul_le_mul_left d hqgt
        rw [mul_add, mul_one] at this
        omega
      have hj_ge : r - 1 ≤ j := by omega
      have hjd : (r - 1) * d ≤ j * d := Nat.mul_le_mul_right d hj_ge
      have hr1 : (r - 1) * d + (d - r) = (d - 1) * r := by
        zify [Nat.one_le_iff_ne_zero.mpr hr0, le_of_lt hr_lt, le_trans (by decide : 1 ≤ 2) hd]
        ring
      rw [mul_comm (d - 1) i]
      omega
  · have hmod2 : (i + r) % d = i + r - d := by
      have : i + r = (i + r - d) + d := by omega
      conv_lhs => rw [this]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod2]
    have hbound : (d - 1) * (i + r - d) ≤ i * (d - 1) := by
      have : i + r - d ≤ i := by omega
      rw [mul_comm i (d - 1)]
      exact Nat.mul_le_mul_left (d - 1) this
    omega

private lemma conductorIdeal_le_singularLineIdeal (k : Type*) [Field k] {d : ℕ} (hd : 2 ≤ d)
    (hd3 : 3 ≤ d) : conductorIdeal k d hd ≤ singularLineIdeal k d := by
  intro f hf
  rcases Ideal.Quotient.mk_surjective f with ⟨p, rfl⟩
  let pXY : MvPolynomial (Fin 4) k :=
    ∑ α ∈ p.support.filter (fun α => 1 ≤ α 0 + α 1),
      MvPolynomial.monomial α (MvPolynomial.coeff α p)
  let pZW : MvPolynomial (Fin 4) k :=
    ∑ α ∈ p.support.filter (fun α => ¬ 1 ≤ α 0 + α 1),
      MvPolynomial.monomial α (MvPolynomial.coeff α p)
  have hsplit : p = pXY + pZW := by
    conv_lhs => rw [p.as_sum]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hpXY_mem : Ideal.Quotient.mk (surfaceIdeal k d) pXY ∈ singularLineIdeal k d := by
    rw [map_sum]
    refine Ideal.sum_mem _ fun α hα => ?_
    have hpos : 1 ≤ α 0 + α 1 := (Finset.mem_filter.mp hα).2
    rw [MvPolynomial.monomial_eq,
      Finsupp.prod_fintype α (fun i n => (MvPolynomial.X i : MvPolynomial (Fin 4) k) ^ n)
        (fun _ => pow_zero _)]
    simp only [Fin.prod_univ_four, map_mul, map_pow]
    by_cases h0 : 1 ≤ α 0
    · obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' h0
      rw [ha, pow_succ]
      have hx : Ideal.Quotient.mk (surfaceIdeal k d) (MvPolynomial.X 0) ∈ singularLineIdeal k d :=
        Ideal.subset_span (Set.mem_insert _ _)
      have : Ideal.Quotient.mk (surfaceIdeal k d) (MvPolynomial.C (MvPolynomial.coeff α p)) *
          (Ideal.Quotient.mk (surfaceIdeal k d) (MvPolynomial.X 0) ^ a *
            Ideal.Quotient.mk (surfaceIdeal k d) (MvPolynomial.X 0) *
            Ideal.Quotient.mk (surfaceIdeal k d) (MvPolynomial.X 1) ^ α 1 *
            Ideal.Quotient.mk (surfaceIdeal k d) (MvPolynomial.X 2) ^ α 2 *
            Ideal.Quotient.mk (surfaceIdeal k d) (MvPolynomial.X 3) ^ α 3) =
          (Ideal.Quotient.mk (surfaceIdeal k d) (MvPolynomial.C (MvPolynomial.coeff α p)) *
            Ideal.Quotient.mk (surfaceIdeal k d) (MvPolynomial.X 0) ^ a *
            Ideal.Quotient.mk (surfaceIdeal k d) (MvPolynomial.X 1) ^ α 1 *
            Ideal.Quotient.mk (surfaceIdeal k d) (MvPolynomial.X 2) ^ α 2 *
            Ideal.Quotient.mk (surfaceIdeal k d) (MvPolynomial.X 3) ^ α 3) *
            Ideal.Quotient.mk (surfaceIdeal k d) (MvPolynomial.X 0) := by ring
      rw [this]
      exact Ideal.mul_mem_left _ _ hx
    · have h1 : 1 ≤ α 1 := by omega
      obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' h1
      rw [hb, pow_succ]
      have hy : Ideal.Quotient.mk (surfaceIdeal k d) (MvPolynomial.X 1) ∈ singularLineIdeal k d :=
        Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have : Ideal.Quotient.mk (surfaceIdeal k d) (MvPolynomial.C (MvPolynomial.coeff α p)) *
          (Ideal.Quotient.mk (surfaceIdeal k d) (MvPolynomial.X 0) ^ α 0 *
            (Ideal.Quotient.mk (surfaceIdeal k d) (MvPolynomial.X 1) ^ b *
              Ideal.Quotient.mk (surfaceIdeal k d) (MvPolynomial.X 1)) *
            Ideal.Quotient.mk (surfaceIdeal k d) (MvPolynomial.X 2) ^ α 2 *
            Ideal.Quotient.mk (surfaceIdeal k d) (MvPolynomial.X 3) ^ α 3) =
          (Ideal.Quotient.mk (surfaceIdeal k d) (MvPolynomial.C (MvPolynomial.coeff α p)) *
            Ideal.Quotient.mk (surfaceIdeal k d) (MvPolynomial.X 0) ^ α 0 *
            Ideal.Quotient.mk (surfaceIdeal k d) (MvPolynomial.X 1) ^ b *
            Ideal.Quotient.mk (surfaceIdeal k d) (MvPolynomial.X 2) ^ α 2 *
            Ideal.Quotient.mk (surfaceIdeal k d) (MvPolynomial.X 3) ^ α 3) *
            Ideal.Quotient.mk (surfaceIdeal k d) (MvPolynomial.X 1) := by ring
      rw [this]
      exact Ideal.mul_mem_left _ _ hy
  have hpZW_zero : pZW = 0 := by
    let e0 : Fin 3 →₀ ℕ := Finsupp.single 0 (d - 2) + Finsupp.single 1 2
    let g0 : NormCoordRing k d := ⟨MvPolynomial.monomial e0 (1 : k), by
      intro m hm
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hm
      split_ifs at hm with heq
      · subst heq
        simp only [e0, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1), add_zero, zero_add]
        rw [Nat.sub_add_cancel hd]
      · exact absurd rfl hm⟩
    have hmem : normMap k d hd (Ideal.Quotient.mk (surfaceIdeal k d) p) * g0 ∈
        Set.range (normMap k d hd) := hf g0
    rw [mem_range_normMap_iff hd] at hmem
    ext α
    rw [MvPolynomial.coeff_zero]
    by_cases hα : α ∈ p.support.filter (fun α => ¬ 1 ≤ α 0 + α 1)
    · have hα0 : α 0 = 0 := by have := (Finset.mem_filter.mp hα).2; omega
      have hα1 : α 1 = 0 := by have := (Finset.mem_filter.mp hα).2; omega
      let target : Fin 3 →₀ ℕ := e0 + imgExp d α
      have ht_zero : MvPolynomial.coeff target
          (normMap k d hd (Ideal.Quotient.mk (surfaceIdeal k d) p) * g0).val = 0 := by
        by_contra hc
        have hle := hmem target (MvPolynomial.mem_support_iff.mpr hc)
        have ht0 : target 0 = d - 2 := by
          simp [target, e0, imgExp_apply_zero, hα0, hα1]
        have ht1 : target 1 % d = 2 := by
          have : target 1 = 2 + d * α 2 := by simp [target, e0, imgExp_apply_one, hα0]
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        rw [ht0, ht1] at hle
        omega
      have hval : (normMap k d hd (Ideal.Quotient.mk (surfaceIdeal k d) p) * g0).val =
          MvPolynomial.monomial e0 (1 : k) * polyNormMap k d p := by
        change polyNormMap k d p * MvPolynomial.monomial e0 (1 : k) = _
        rw [mul_comm]
      rw [hval, hsplit, map_add, mul_add, MvPolynomial.coeff_add] at ht_zero
      have hxy0 : MvPolynomial.coeff target
          (MvPolynomial.monomial e0 (1 : k) * polyNormMap k d pXY) = 0 := by
        rw [map_sum, Finset.mul_sum, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun β hβ => ?_
        rw [polyNormMap_monomial, MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial,
          if_neg]
        intro heq
        have h0 := congr_arg (fun f => f 0) heq
        have hpos : 1 ≤ β 0 + β 1 := (Finset.mem_filter.mp hβ).2
        simp only [target, Finsupp.add_apply, imgExp_apply_zero, hα0, hα1, mul_zero, add_zero] at h0
        have : d - 1 ≤ (d - 1) * β 0 + d * β 1 := by
          rcases Nat.eq_zero_or_pos (β 0) with hβ0 | hβ0
          · have hβ1 : 1 ≤ β 1 := by omega
            nlinarith
          · nlinarith
        omega
      have hzw_eq : MvPolynomial.coeff target
          (MvPolynomial.monomial e0 (1 : k) * polyNormMap k d pZW) =
          MvPolynomial.coeff α p := by
        rw [map_sum, Finset.mul_sum, MvPolynomial.coeff_sum, Finset.sum_eq_single α]
        · rw [polyNormMap_monomial, MvPolynomial.monomial_mul, one_mul,
            MvPolynomial.coeff_monomial, if_pos rfl]
        · intro β hβ hne
          rw [polyNormMap_monomial, MvPolynomial.monomial_mul, one_mul,
            MvPolynomial.coeff_monomial, if_neg]
          intro heq
          apply hne
          have hβ0 : β 0 = 0 := by have := (Finset.mem_filter.mp hβ).2; omega
          have hβ1 : β 1 = 0 := by have := (Finset.mem_filter.mp hβ).2; omega
          have h1 := congr_arg (fun f => f 1) heq
          have h2 := congr_arg (fun f => f 2) heq
          simp only [target, Finsupp.add_apply, imgExp_apply_one, imgExp_apply_two,
            hα0, hβ0, zero_add] at h1 h2
          have hβ2 : β 2 = α 2 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) (by omega)
          have hβ3 : β 3 = α 3 := by omega
          ext i
          fin_cases i
          · change β 0 = α 0; omega
          · change β 1 = α 1; omega
          · change β 2 = α 2; exact hβ2
          · change β 3 = α 3; exact hβ3
        · intro hnot; exact absurd hα hnot
      rw [hxy0, zero_add, hzw_eq] at ht_zero
      simp only [pZW, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single α]
      · rw [MvPolynomial.coeff_monomial, if_pos rfl]; exact ht_zero
      · intro β _ hne; rw [MvPolynomial.coeff_monomial, if_neg hne]
      · intro hnot; exact absurd hα hnot
    · simp only [pZW, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun β hβ => ?_
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro heq; subst heq; exact hα hβ
  rw [hsplit, hpZW_zero, add_zero]
  exact hpXY_mem

end Conductor

private lemma main_proof :
    ∀ (k : Type*) [Field k] (d : ℕ) (hd : 2 ≤ d),
    (Function.Injective (normMap k d hd) ∧
      IsIntegrallyClosed (NormCoordRing k d) ∧
      (∀ g : NormCoordRing k d, IsIntegral (normMap k d hd).range g) ∧
      (∀ g : NormCoordRing k d,
        normMap k d hd (Ideal.Quotient.mk (surfaceIdeal k d) (MvPolynomial.X 1)) ^ (d - 2) * g ∈
          Set.range (normMap k d hd))) ∧
    ((∃ e : NormQuotient k d hd ≃ₗ[k] (summandIndex d → MvPolynomial (Fin 2) k),
        (∀ p : MvPolynomial (Fin 2) k, ∀ f : NormCoordRing k d,
          e (Submodule.Quotient.mk (lineInclusion k d p * f)) =
            fun i => p * e (Submodule.Quotient.mk f) i) ∧
        (∀ m : ℕ, ∀ q : NormQuotient k d hd,
          q ∈ normQuotientDeg k d hd m ↔
          ∀ i : summandIndex d, ∀ α ∈ (e q i).support,
            α 0 + α 1 + i.val.2 = m)) ∧
      (∀ m : ℕ, Module.finrank k (normQuotientDeg k d hd m) =
        ∑ p ∈ summandIndex d, if p.2 ≤ m then m - p.2 + 1 else 0) ∧
      (∀ m : ℕ, d - 2 ≤ m →
        (Module.finrank k (normQuotientDeg k d hd m) : ℤ) =
          (Nat.choose (d - 1) 2 : ℤ) * (m : ℤ) - (Nat.choose (d - 1) 3 : ℤ))) ∧
    ((∑ p ∈ summandIndex d, Module.finrank k (LinearMap.ker (cechDiff k (-(p.2 : ℤ))))) = 0 ∧
      (∑ p ∈ summandIndex d,
        Module.finrank k ((ℤ →₀ k) ⧸ LinearMap.range (cechDiff k (-(p.2 : ℤ))))) =
        Nat.choose (d - 1) 3 ∧
      (((∑ p ∈ summandIndex d, Module.finrank k (LinearMap.ker (cechDiff k (-(p.2 : ℤ))))) : ℤ) -
        ((∑ p ∈ summandIndex d,
          Module.finrank k ((ℤ →₀ k) ⧸ LinearMap.range (cechDiff k (-(p.2 : ℤ))))) : ℤ)) =
        -(Nat.choose (d - 1) 3 : ℤ)) ∧
    ((d = 2 → conductorIdeal k d hd = ⊤) ∧
      singularLineIdeal k d ^ (d - 2) ≤ conductorIdeal k d hd ∧
      (3 ≤ d → conductorIdeal k d hd ≤ singularLineIdeal k d)) := by
  intro k _ d hd
  have hcond_pow := singularLineIdeal_pow_le_conductorIdeal k hd
  have hH0 : ∑ p ∈ summandIndex d,
      Module.finrank k (LinearMap.ker (cechDiff k (-(p.2 : ℤ)))) = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp' := mem_summandIndex.mp hp
    rw [cechDiff_ker_eq_bot k hp'.2.2.1, finrank_bot]
  have hH1 : ∑ p ∈ summandIndex d,
      Module.finrank k ((ℤ →₀ k) ⧸ LinearMap.range (cechDiff k (-(p.2 : ℤ)))) =
      Nat.choose (d - 1) 3 := by
    rw [← sum_pred_summandIndex d hd]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := mem_summandIndex.mp hp
    exact finrank_cechDiff_coker k hp'.2.2.1
  refine ⟨⟨normMap_injective k hd, normCoordRing_isIntegrallyClosed k d,
      normCoordRing_isIntegral k hd, ?_⟩,
    ⟨⟨quotientEquiv k hd,
        fun p f => by
          rw [quotientEquiv_mk, quotientEquiv_mk]
          exact projToSum_lineInclusion_mul k hd p f,
        fun m q => mem_normQuotientDeg_iff k hd m q⟩,
      fun m => finrank_normQuotientDeg k hd m,
      fun m hm => hilbert_poly_normQuotientDeg k hd hm⟩,
    ⟨hH0, hH1, by rw [← Nat.cast_sum, ← Nat.cast_sum, hH0, hH1]; simp⟩,
    ⟨fun h2 => by subst h2; exact conductorIdeal_eq_top_of_two k hd,
      hcond_pow,
      fun hd3 => conductorIdeal_le_singularLineIdeal k hd hd3⟩⟩
  intro g
  have hy : Ideal.Quotient.mk (surfaceIdeal k d) (MvPolynomial.X 1) ∈ singularLineIdeal k d :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hypow : Ideal.Quotient.mk (surfaceIdeal k d) (MvPolynomial.X 1) ^ (d - 2) ∈
      conductorIdeal k d hd :=
    hcond_pow (Ideal.pow_mem_pow hy (d - 2))
  simpa [map_pow] using hypow g

end OMA.S_mo_69512

theorem OMA.solution : type_of% @OMA.S_mo_69512.main :=
  OMA.S_mo_69512.main_proof
