import FormalConjectures.OEIS.«5258»
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An Apéry irreducibility reduction using degrees with two binary digits

For `n = 3 * 2^b`, reduction modulo two forces both integral factors to
have constant reduction. The leading coefficient has 2-adic valuation two.
The last nonconstant coefficient with valuation one then forces proper
factor degrees to be `2^b` and `2^(b+1)`. A prime between `3 * 2^b` and
`4 * 2^b` forces a strictly smaller proper factor degree, a contradiction.

The short-prime argument adapts `OeisA5258.conjecture.R2` (#135929) and
its verified H1 by @EN1AK. H1 here is the prime-interval statement supplied
by Nagura's theorem and the small instances; H2 contains the remaining degrees.
-/

namespace AperyFactorDegrees

open Polynomial

private theorem even_coeff_of_unit_mod_two (f : ℤ[X])
    (hu : IsUnit (f.map (Int.castRingHom (ZMod 2)))) {i : ℕ} (hi : 0 < i) :
    (2 : ℤ) ∣ f.coeff i := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hz : (f.map (Int.castRingHom (ZMod 2))).coeff i = 0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [natDegree_eq_zero_of_isUnit hu]; exact hi)
  rw [coeff_map] at hz
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz

private theorem four_dvd_product {a b : ℤ} (ha : 2 ∣ a) (hb : 2 ∣ b) : 4 ∣ a * b := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  use i * j
  rw [hi, hj]
  ring

private theorem coefficient_divisible_above_degrees (f g : ℤ[X]) {i : ℕ}
    (hf : f.natDegree < i) (hg : g.natDegree < i)
    (ef : ∀ j, 0 < j → (2 : ℤ) ∣ f.coeff j)
    (eg : ∀ j, 0 < j → (2 : ℤ) ∣ g.coeff j) :
    (4 : ℤ) ∣ (f * g).coeff i := by
  rw [coeff_mul]
  apply Finset.dvd_sum
  intro x hx
  have hx' : x.1 + x.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  by_cases hzero : x.1 = 0
  · have hz : g.coeff x.2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hz]
  by_cases hzero' : x.2 = 0
  · have hz : f.coeff x.1 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hz]
  exact four_dvd_product (ef _ (Nat.pos_of_ne_zero hzero)) (eg _ (Nat.pos_of_ne_zero hzero'))

private theorem not_four_dvd_coefficient_at_larger_degree (f g : ℤ[X])
    (hfg : g.natDegree < f.natDegree)
    (ef : ∀ j, 0 < j → (2 : ℤ) ∣ f.coeff j)
    (eg : ∀ j, 0 < j → (2 : ℤ) ∣ g.coeff j)
    (hf4 : ¬ (4 : ℤ) ∣ f.leadingCoeff) (hg0 : IsUnit (g.coeff 0)) :
    ¬ (4 : ℤ) ∣ (f * g).coeff f.natDegree := by
  let s := Finset.HasAntidiagonal.antidiagonal f.natDegree
  let z := (f.natDegree, 0)
  let h := fun x : ℕ × ℕ => f.coeff x.1 * g.coeff x.2
  have hz : z ∈ s := by simp [s, z]
  have hrest : (4 : ℤ) ∣ ∑ x ∈ s.erase z, h x := by
    apply Finset.dvd_sum
    intro x hx
    have hne : x ≠ z := (Finset.mem_erase.mp hx).1
    have hx' : x.1 + x.2 = f.natDegree :=
      Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
    have hx2 : 0 < x.2 := by
      by_contra! hh
      apply hne
      exact Prod.ext (by dsimp [z]; omega) (by dsimp [z]; omega)
    by_cases hx1 : x.1 = 0
    · have hgz : g.coeff x.2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [h, hgz]
    · exact four_dvd_product (ef _ (Nat.pos_of_ne_zero hx1)) (eg _ hx2)
  intro hdiv
  rw [coeff_mul] at hdiv
  change (4 : ℤ) ∣ ∑ x ∈ s, h x at hdiv
  rw [← Finset.sum_erase_add _ _ hz] at hdiv
  have htop : (4 : ℤ) ∣ f.leadingCoeff * g.coeff 0 := by
    simpa [h, z, coeff_natDegree] using dvd_sub hdiv hrest
  exact hf4 ((hg0.dvd_mul_right).mp htop)

theorem factor_max_degree (P f g : ℤ[X]) {m : ℕ}
    (hconst : P.coeff 0 = 1)
    (mod2 : P.map (Int.castRingHom (ZMod 2)) = 1)
    (hLC : ¬ (8 : ℤ) ∣ P.leadingCoeff)
    (hcoeff : ¬ (4 : ℤ) ∣ P.coeff m)
    (hupper : ∀ j, m < j → (4 : ℤ) ∣ P.coeff j)
    (hmhalf : P.natDegree < 2 * m)
    (hfac : P = f * g) (hf : 0 < f.natDegree) (hg : 0 < g.natDegree) :
    max f.natDegree g.natDegree = m := by
  have hp0 : P ≠ 0 := by intro hz; rw [hz, coeff_zero] at hconst; norm_num at hconst
  have hmul0 : f * g ≠ 0 := hfac ▸ hp0
  have hf0 : f ≠ 0 := (mul_ne_zero_iff.mp hmul0).1
  have hg0 : g ≠ 0 := (mul_ne_zero_iff.mp hmul0).2
  have hproduct : f.map (Int.castRingHom (ZMod 2)) * g.map (Int.castRingHom (ZMod 2)) = 1 := by
    simpa [hfac, Polynomial.map_mul] using mod2
  have ef : ∀ j, 0 < j → (2 : ℤ) ∣ f.coeff j := fun j hj =>
    even_coeff_of_unit_mod_two f (isUnit_iff_dvd_one.mpr ⟨_, hproduct.symm⟩) hj
  have eg : ∀ j, 0 < j → (2 : ℤ) ∣ g.coeff j := fun j hj =>
    even_coeff_of_unit_mod_two g (isUnit_iff_dvd_one.mpr ⟨_, by rw [mul_comm]; exact hproduct.symm⟩) hj
  have hconstprod : f.coeff 0 * g.coeff 0 = 1 := by simpa [hfac, mul_coeff_zero] using hconst
  have uf : IsUnit (f.coeff 0) := isUnit_iff_dvd_one.mpr ⟨_, hconstprod.symm⟩
  have ug : IsUnit (g.coeff 0) := isUnit_iff_dvd_one.mpr ⟨_, by rw [mul_comm]; exact hconstprod.symm⟩
  have evenf : (2 : ℤ) ∣ f.leadingCoeff := by simpa [coeff_natDegree] using ef _ hf
  have eveng : (2 : ℤ) ∣ g.leadingCoeff := by simpa [coeff_natDegree] using eg _ hg
  have topf : ¬ (4 : ℤ) ∣ f.leadingCoeff := fun h => hLC (by
    obtain ⟨u, hu⟩ := h
    obtain ⟨v, hv⟩ := eveng
    rw [hfac, leadingCoeff_mul, hu, hv]
    use u * v
    ring)
  have topg : ¬ (4 : ℤ) ∣ g.leadingCoeff := fun h => hLC (by
    obtain ⟨u, hu⟩ := evenf
    obtain ⟨v, hv⟩ := h
    rw [hfac, leadingCoeff_mul, hu, hv]
    use u * v
    ring)
  have hmax_ge : m ≤ max f.natDegree g.natDegree := by
    by_contra! ht
    apply hcoeff
    rw [hfac]
    exact coefficient_divisible_above_degrees f g
      ((le_max_left _ _).trans_lt ht) ((le_max_right _ _).trans_lt ht) ef eg
  have hsum : P.natDegree = f.natDegree + g.natDegree := by
    rw [hfac, natDegree_mul hf0 hg0]
  rcases lt_trichotomy f.natDegree g.natDegree with hlt | heq | hgt
  · rw [max_eq_right hlt.le]
    refine le_antisymm ?_ (by simpa [max_eq_right hlt.le] using hmax_ge)
    by_contra! hbig
    have hbad := not_four_dvd_coefficient_at_larger_degree g f hlt eg ef topg uf
    apply hbad
    rw [mul_comm, ← hfac]
    exact hupper _ hbig
  · rw [max_eq_left heq.ge] at hmax_ge
    omega
  · rw [max_eq_left hgt.le]
    refine le_antisymm ?_ (by simpa [max_eq_left hgt.le] using hmax_ge)
    by_contra! hbig
    have hbad := not_four_dvd_coefficient_at_larger_degree f g hgt ef eg topf ug
    apply hbad
    rw [← hfac]
    exact hupper _ hbig

end AperyFactorDegrees

namespace AperyShortPrime

open Polynomial

/-- Adapted from @EN1AK's proof of OeisA5258.conjecture.R2.H1.
If reduction modulo p lowers the degree of a product to at most d, at least
one factor already had degree at most d when the leading coefficient is not
divisible by p squared. -/
theorem min_natDegree_le_of_prime (p d : ℕ) (P f g : ℤ[X])
    (hp : p.Prime) (hconst : P.coeff 0 = 1)
    (hLC : ¬ (p : ℤ) ^ 2 ∣ P.leadingCoeff)
    (hcoeff : ∀ j, d < j → (p : ℤ) ∣ P.coeff j)
    (hfac : P = f * g) :
    min f.natDegree g.natDegree ≤ d := by
  let : Fact p.Prime := ⟨hp⟩
  let φ := Int.castRingHom (ZMod p)
  have hdegree : (P.map φ).natDegree ≤ d := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeff_map]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hcoeff j hj)
  have hnonzero : P.map φ ≠ 0 := by
    intro hz
    have h := congrArg (fun q : (ZMod p)[X] => q.coeff 0) hz
    simp [coeff_map, hconst] at h
  have degree_le (a b : ℤ[X]) (hab : P = a * b)
      (ha : ¬ (p : ℤ) ∣ a.leadingCoeff) : a.natDegree ≤ d := by
    have hkeep : (a.map φ).natDegree = a.natDegree :=
      natDegree_map_eq_iff.mpr
        (Or.inl (fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)))
    have hprod : P.map φ = a.map φ * b.map φ := by rw [hab, Polynomial.map_mul]
    have hne := mul_ne_zero_iff.mp (hprod ▸ hnonzero)
    rw [hprod, natDegree_mul hne.1 hne.2, hkeep] at hdegree
    exact (Nat.le_add_right _ _).trans hdegree
  by_cases hdiv : (p : ℤ) ∣ f.leadingCoeff
  · have hg : ¬ (p : ℤ) ∣ g.leadingCoeff := by
      intro hg
      apply hLC
      rw [hfac, leadingCoeff_mul, pow_two]
      exact mul_dvd_mul hdiv hg
    exact (min_le_right _ _).trans (degree_le g f (hfac.trans (mul_comm _ _)) hg)
  · exact (min_le_left _ _).trans (degree_le f g hfac hdiv)

end AperyShortPrime

namespace AperyShortPrime

open Polynomial

private theorem two_dvd_apery_coef (n k : ℕ) (hk : 0 < k) :
    2 ∣ n.choose k ^ 2 * (n + k).choose k := by
  have hchoose := Nat.choose_mul (n := n + k) (k := 2 * k) (s := k) (by omega)
  rw [← Nat.centralBinom_eq_two_mul_choose, show n + k - k = n by omega,
    show 2 * k - k = k by omega] at hchoose
  have heq : n.choose k ^ 2 * (n + k).choose k =
      n.choose k * ((n + k).choose (2 * k) * Nat.centralBinom k) := by
    rw [hchoose]
    ring
  rw [heq]
  exact dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_right (Nat.two_dvd_centralBinom_of_one_le hk) _) _

/-- The central binomial coefficient divides every corresponding positive-degree
Apéry coefficient. Its parity implies that the polynomial reduces to 1 modulo 2. -/
theorem mod_two_of_apery_coefficients (P : ℤ[X]) (n : ℕ)
    (hcoeff : ∀ k : ℕ, P.coeff k =
      if k ≤ n then ((n.choose k ^ 2 * (n + k).choose k : ℕ) : ℤ) else 0) :
    P.map (Int.castRingHom (ZMod 2)) = 1 := by
  ext k
  rw [coeff_map, hcoeff, coeff_one]
  by_cases hzero : k = 0
  · subst k
    simp
  · rw [if_neg hzero]
    by_cases hkn : k ≤ n
    · rw [if_pos hkn]
      have hdiv : (2 : ℤ) ∣ ((n.choose k ^ 2 * (n + k).choose k : ℕ) : ℤ) := by
        exact_mod_cast two_dvd_apery_coef n k (Nat.pos_of_ne_zero hzero)
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hdiv
    · rw [if_neg hkn, map_zero]

end AperyShortPrime

namespace AperyTwoBits


private theorem digitSum_scale (e a : ℕ) :
    ((2 : ℕ).digits (2 ^ e * a)).sum = ((2 : ℕ).digits a).sum := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [Nat.digits_base_pow_mul (by decide) (Nat.pos_of_ne_zero ha)]
    simp

private theorem vchoose_scale (e a k : ℕ) :
    padicValNat 2 ((2 ^ e * a + 2 ^ e * k).choose (2 ^ e * k)) =
      padicValNat 2 ((a + k).choose k) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := sub_one_mul_padicValNat_choose_eq_sub_sum_digits'
    (p := 2) (n := 2 ^ e * a) (k := 2 ^ e * k)
  have hbase := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := 2) (n := a) (k := k)
  rw [← Nat.mul_add, digitSum_scale, digitSum_scale, digitSum_scale] at h
  simpa [Nat.mul_add] using h.trans hbase.symm

private theorem coeff_valuation_scale (e a k : ℕ) (hk : k ≤ a) :
    padicValNat 2 ((fun n k : ℕ => n.choose k ^ 2 * (n + k).choose k) (2 ^ e * a) (2 ^ e * k)) = padicValNat 2 ((fun n k : ℕ => n.choose k ^ 2 * (n + k).choose k) a k) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hscaled : 2 ^ e * k ≤ 2 ^ e * a := Nat.mul_le_mul_left _ hk
  have hsub : 2 ^ e * a - 2 ^ e * k = 2 ^ e * (a-k) := (Nat.mul_sub_left_distrib _ _ _).symm
  have vfirst := sub_one_mul_padicValNat_choose_eq_sub_sum_digits (p := 2) hscaled
  have vbase := sub_one_mul_padicValNat_choose_eq_sub_sum_digits (p := 2) hk
  rw [hsub, digitSum_scale, digitSum_scale, digitSum_scale] at vfirst
  have vchoose :
      padicValNat 2 ((2 ^ e * a).choose (2 ^ e * k)) = padicValNat 2 (a.choose k) := by
    simpa using vfirst.trans vbase.symm
  dsimp only
  rw [padicValNat.mul (pow_ne_zero _ (Nat.choose_ne_zero hscaled))
      (Nat.choose_ne_zero (Nat.le_add_left ..)),
    padicValNat.mul (pow_ne_zero _ (Nat.choose_ne_zero hk))
      (Nat.choose_ne_zero (Nat.le_add_left ..)),
    padicValNat.pow, padicValNat.pow,
    vchoose, vchoose_scale]

private theorem twoPow_dvd_of_choose_odd (e a k : ℕ)
    (h : ¬ 2 ∣ (2 ^ e * a).choose k) : 2 ^ e ∣ k := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction e generalizing k with
  | zero => simp
  | succ e ih =>
    rw [pow_succ', mul_assoc] at h
    have hcongr := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (p := 2) (n := 2 * (2 ^ e * a)) (k := k)
    by_cases hk : 2 ∣ k
    · obtain ⟨j, rfl⟩ := hk
      simp at hcongr
      have hn : ¬ 2 ∣ (2 ^ e * a).choose j := by
        intro hj
        apply h
        exact (hcongr.dvd_iff dvd_rfl).mpr hj
      obtain ⟨l, hl⟩ := ih _ hn
      refine ⟨l, ?_⟩
      rw [hl, pow_succ', mul_assoc]
    · have hm : k % 2 = 1 := by omega
      have he : (2 * (2 ^ e * a)).choose k ≡ 0 [MOD 2] := by
        simpa [hm] using hcongr
      exact (h (Nat.modEq_zero_iff_dvd.mp he)).elim

theorem high_coeff (e k : ℕ) (hlt : 2 ^ e * 2 < k) (hgt : k < 2 ^ e * 3) :
    4 ∣ (fun n k : ℕ => n.choose k ^ 2 * (n + k).choose k) (2 ^ e * 3) k := by
  have heven : 2 ∣ (2 ^ e * 3).choose k := by
    by_contra h
    obtain ⟨j, rfl⟩ := twoPow_dvd_of_choose_odd e 3 k h
    have h₂ : 2 < j := Nat.lt_of_mul_lt_mul_left hlt
    have h₃ : j < 3 := Nat.lt_of_mul_lt_mul_left hgt
    omega
  dsimp only
  change 2 ^ 2 ∣ _
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd heven _) _

theorem middle_coeff (e : ℕ) :
    2 ∣ (fun n k : ℕ => n.choose k ^ 2 * (n + k).choose k) (2 ^ e * 3) (2 ^ e * 2) ∧ ¬ 4 ∣ (fun n k : ℕ => n.choose k ^ 2 * (n + k).choose k) (2 ^ e * 3) (2 ^ e * 2) := by
  have hle : 2 ^ e * 2 ≤ (2 : ℕ) ^ e * 3 := Nat.mul_le_mul_left _ (by decide)
  have hnz : (fun n k : ℕ => n.choose k ^ 2 * (n + k).choose k) (2 ^ e * 3) (2 ^ e * 2) ≠ 0 := by
    dsimp only
    exact mul_ne_zero (pow_ne_zero _ (Nat.choose_ne_zero hle))
      (Nat.choose_ne_zero (Nat.le_add_left ..))
  change 2 ^ 1 ∣ _ ∧ ¬ 2 ^ 2 ∣ _
  rw [Nat.pow_dvd_iff_le_padicValNat (p := 2) (by decide) hnz,
    Nat.pow_dvd_iff_le_padicValNat (p := 2) (by decide) hnz, coeff_valuation_scale e 3 2 (by decide)]
  rw [← Nat.pow_dvd_iff_le_padicValNat (p := 2) (k := 1) (n := (fun n k : ℕ => n.choose k ^ 2 * (n + k).choose k) 3 2)
      (by decide) (by decide),
    ← Nat.pow_dvd_iff_le_padicValNat (p := 2) (k := 2) (n := (fun n k : ℕ => n.choose k ^ 2 * (n + k).choose k) 3 2)
      (by decide) (by decide)]
  decide

theorem top_coeff (e : ℕ) :
    4 ∣ (fun n k : ℕ => n.choose k ^ 2 * (n + k).choose k) (2 ^ e * 3) (2 ^ e * 3) ∧ ¬ 8 ∣ (fun n k : ℕ => n.choose k ^ 2 * (n + k).choose k) (2 ^ e * 3) (2 ^ e * 3) := by
  have hnz : (fun n k : ℕ => n.choose k ^ 2 * (n + k).choose k) (2 ^ e * 3) (2 ^ e * 3) ≠ 0 := by
    dsimp only
    exact mul_ne_zero (pow_ne_zero _ (Nat.choose_ne_zero le_rfl))
      (Nat.choose_ne_zero (Nat.le_add_left ..))
  change 2 ^ 2 ∣ _ ∧ ¬ 2 ^ 3 ∣ _
  rw [Nat.pow_dvd_iff_le_padicValNat (p := 2) (by decide) hnz,
    Nat.pow_dvd_iff_le_padicValNat (p := 2) (by decide) hnz, coeff_valuation_scale e 3 3 (by decide)]
  rw [← Nat.pow_dvd_iff_le_padicValNat (p := 2) (k := 2) (n := (fun n k : ℕ => n.choose k ^ 2 * (n + k).choose k) 3 3)
      (by decide) (by decide),
    ← Nat.pow_dvd_iff_le_padicValNat (p := 2) (k := 3) (n := (fun n k : ℕ => n.choose k ^ 2 * (n + k).choose k) 3 3)
      (by decide) (by decide)]
  decide

end AperyTwoBits

namespace AperyIrreducibility

open Polynomial OeisA5258

theorem intApery_coeff (n k : ℕ) :
    (∑ i ∈ Finset.range (n + 1),
      C (((n.choose i ^ 2 * (n + i).choose i : ℕ) : ℤ)) * X ^ i : ℤ[X]).coeff k =
      if k ≤ n then ((n.choose k ^ 2 * (n + k).choose k : ℕ) : ℤ) else 0 := by
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

theorem intApery_natDegree (n : ℕ) (P : ℤ[X])
    (hcoeff : ∀ k, P.coeff k = if k ≤ n then ((n.choose k ^ 2 * (n + k).choose k : ℕ) : ℤ)
      else 0) : P.natDegree = n := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr ?_) ?_
  · intro k hk
    simp [hcoeff, not_le_of_gt hk]
  · rw [hcoeff, if_pos le_rfl, Nat.choose_self, one_pow, one_mul]
    exact_mod_cast (Nat.choose_pos (by omega : n ≤ n + n)).ne'

/-- The mod-2 profile and a short prime together exclude every proper factorization. -/
theorem apery_irreducible_of_profile {n m p : ℕ} (P : ℤ[X]) (hp : p.Prime) (hnp : n < p)
    (hgap : p - n - 1 < n - m) (hm : n < 2 * m)
    (hcoeff : ∀ k, P.coeff k = if k ≤ n then ((n.choose k ^ 2 * (n + k).choose k : ℕ) : ℤ)
      else 0)
    (hmod2 : P.map (Int.castRingHom (ZMod 2)) = 1)
    (hlead8 : ¬ (8 : ℤ) ∣ P.leadingCoeff)
    (hm4 : ¬ (4 : ℤ) ∣ P.coeff m)
    (hhigh4 : ∀ j, m < j → (4 : ℤ) ∣ P.coeff j) : Irreducible (P.map (Int.castRingHom ℚ)) := by
  classical
  have hdeg : P.natDegree = n := intApery_natDegree n P hcoeff
  have hconst : P.coeff 0 = 1 := by simp [hcoeff]
  have hprim : P.IsPrimitive := by
    intro c hc
    exact isUnit_of_dvd_one (hconst ▸ (C_dvd_iff_dvd_coeff _ _).mp hc 0)
  rw [← IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim]
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := natDegree_eq_zero_of_isUnit hu
    omega
  intro f g hfac
  by_cases hfU : IsUnit f
  · exact Or.inl hfU
  by_cases hgU : IsUnit g
  · exact Or.inr hgU
  have degr (f g : ℤ[X]) (heq : P = f * g) (hnon : ¬ IsUnit f) : 0 < f.natDegree := by
    by_contra! h
    have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
    have hpf := isPrimitive_of_dvd hprim (show f ∣ P from ⟨g, heq⟩)
    exact hnon (he ▸ isUnit_C.mpr (hpf _ (he ▸ dvd_refl _)))
  have hf := degr f g hfac hfU
  have hg := degr g f (hfac.trans (mul_comm _ _)) hgU
  have hmax := AperyFactorDegrees.factor_max_degree P f g hconst hmod2 hlead8 hm4 hhigh4
    (by rw [hdeg]; exact hm) hfac hf hg
  have hlead : P.leadingCoeff = ((n + n).choose n : ℤ) := by
    rw [leadingCoeff, hdeg]
    simp [hcoeff]
  have hval : ¬ (p : ℤ) ^ 2 ∣ P.leadingCoeff := by
    rw [hlead]
    have hp2 := hp.two_le
    have hlt : n + n < p ^ 2 := by nlinarith
    have hchoose : (n + n).choose n ≠ 0 := (Nat.choose_pos (by omega)).ne'
    have hnot : ¬ p ^ 2 ∣ (n + n).choose n := by
      intro h
      have hlower := (hp.pow_dvd_iff_le_factorization hchoose).1 h
      have hbound := Nat.factorization_choose_le_one (k := n) hlt
      omega
    exact_mod_cast hnot
  have hcoeff_p : ∀ j : ℕ, p - n - 1 < j → (p : ℤ) ∣ P.coeff j := by
    intro j hj
    rw [hcoeff]
    split_ifs with hjn
    · have hdiv : p ∣ (n + j).choose j :=
        hp.dvd_choose (b := n + j) (hjn.trans_lt hnp) (by omega) (by omega)
      exact_mod_cast (dvd_mul_of_dvd_right hdiv (n.choose j ^ 2))
    · exact dvd_zero _
  have hshort := AperyShortPrime.min_natDegree_le_of_prime p (p - n - 1) P f g
    hp hconst hval hcoeff_p hfac
  have hsum : f.natDegree + g.natDegree = n := by
    have hnonzero : P ≠ 0 := by intro hz; rw [hz, coeff_zero] at hconst; norm_num at hconst
    have hne := mul_ne_zero_iff.mp (hfac ▸ hnonzero)
    rw [hfac, natDegree_mul hne.1 hne.2] at hdeg
    exact hdeg
  exfalso
  omega

end AperyIrreducibility

namespace OMA.R_OeisA5258_conjecture_R3

open Polynomial OeisA5258

private theorem irreducible_dyadic (b p : ℕ) (hp : p.Prime)
    (hlo : 2 ^ b * 3 < p) (hhi : p ≤ 2 ^ b * 4) : Irreducible (aperyPoly (2 ^ b * 3)) := by
  let n := (2 : ℕ) ^ b * 3
  let m := (2 : ℕ) ^ b * 2
  let P : ℤ[X] := ∑ i ∈ Finset.range (n + 1),
    C (((n.choose i ^ 2 * (n + i).choose i : ℕ) : ℤ)) * X ^ i
  have hm : m ≤ n := by dsimp [m, n]; omega
  have hm2 : n < 2 * m := by
    have hpos : 0 < (2 : ℕ) ^ b := by positivity
    dsimp [m, n]
    omega
  have hgap : p - n - 1 < n - m := by
    dsimp [n, m]
    omega
  have hcoeff : ∀ k, P.coeff k = if k ≤ n then ((n.choose k ^ 2 * (n + k).choose k : ℕ) : ℤ)
      else 0 := AperyIrreducibility.intApery_coeff n
  have hmod2 := AperyShortPrime.mod_two_of_apery_coefficients P n hcoeff
  have hlead8 : ¬ (8 : ℤ) ∣ P.leadingCoeff := by
    rw [leadingCoeff, AperyIrreducibility.intApery_natDegree n P hcoeff, hcoeff, if_pos le_rfl]
    exact_mod_cast (AperyTwoBits.top_coeff b).2
  have hm4 : ¬ (4 : ℤ) ∣ P.coeff m := by
    rw [hcoeff, if_pos hm]
    exact_mod_cast (AperyTwoBits.middle_coeff b).2
  have hhigh4 : ∀ j, m < j → (4 : ℤ) ∣ P.coeff j := by
    intro j hj
    rw [hcoeff]
    split_ifs with hjn
    · rcases lt_or_eq_of_le hjn with hjn' | rfl
      · exact_mod_cast AperyTwoBits.high_coeff b j hj hjn'
      · exact_mod_cast (AperyTwoBits.top_coeff b).1
    · exact dvd_zero _
  have hfamily := AperyIrreducibility.apery_irreducible_of_profile P hp hlo hgap hm2 hcoeff hmod2
    hlead8 hm4 hhigh4
  simpa [P, n, aperyPoly, Polynomial.map_sum] using hfamily

/-- A short interval prime for dyadic multiples of three. Nagura's theorem
supplies the interval for `b ≥ 4`. The primes `7`, `13` and `29` cover `b = 1, 2, 3`. -/
def H1 : Prop :=
  ∀ b : ℕ, 0 < b → ∃ p : ℕ, p.Prime ∧ 2 ^ b * 3 < p ∧ p ≤ 2 ^ b * 4

/-- Degrees outside the dyadic family treated by the factor-degree argument. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (¬ ∃ b : ℕ, 0 < b ∧ n = 2 ^ b * 3) → Irreducible (aperyPoly n)

theorem main : H1 → H2 → type_of% @OeisA5258.conjecture := by
  classical
  intro hprime hother n hn
  by_cases hd : ∃ b : ℕ, 0 < b ∧ n = 2 ^ b * 3
  · obtain ⟨b, hb, rfl⟩ := hd
    obtain ⟨p, hp, hlo, hhi⟩ := hprime b hb
    exact irreducible_dyadic b p hp hlo hhi
  · exact hother n hn hd

end OMA.R_OeisA5258_conjecture_R3
