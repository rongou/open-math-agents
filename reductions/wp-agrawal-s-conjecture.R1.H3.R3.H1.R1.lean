import OMAReductions.R_wp_agrawal_s_conjecture_R1_H3_R3
import Mathlib

/-!
# Reduction of `wp-agrawal-s-conjecture.R1.H3.R3.H1`

The `r = 5` case `R1.H3.R3.H1` is split by whether `n` is squarefree. The squarefree case stays
open as `H1`: it is the case of the Lenstra--Pomerance construction, whose heuristic predicts
counterexamples there. The non-squarefree case is proved from `H2`: no odd prime `q ≠ 5` is
simultaneously a Wall--Sun--Sun prime (in the form `q^2` divides the Fibonacci entry point term)
and a Wieferich prime to base 5.

The Fibonacci and cyclotomic inputs follow Kayal--Saxena (2002).
-/

open Polynomial

namespace OMA.R_wp_agrawal_s_conjecture_R1_H3_R3_H1_R1

namespace AgrawalEuler

open Polynomial

/-! ## Part 1: the complex product identity -/

/-- `∏_{b=1}^{p-1} (1 - ω^b) = p` for `ω` a primitive `p`-th root of unity in `ℂ`. -/
theorem prod_one_sub_pow_eq_p (p : ℕ) [Fact p.Prime] {ω : ℂ} (hω : IsPrimitiveRoot ω p) :
    ∏ b ∈ Finset.Ico 1 p, (1 - ω ^ b) = (p : ℂ) := by
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hroot : (p : ℂ) = ∏ μ ∈ primitiveRoots p ℂ, (1 - μ) := by
    have hc := cyclotomic_eq_prod_X_sub_primitiveRoots (K := ℂ) hω
    have h := congrArg (Polynomial.eval (1 : ℂ)) hc
    simpa [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one_cyclotomic_prime]
      using h
  rw [hroot]
  refine Finset.prod_bij (fun b _ => ω ^ b) ?_ ?_ ?_ ?_
  · intro b hb
    rw [Finset.mem_Ico] at hb
    rw [mem_primitiveRoots hp.pos]
    exact hω.pow_of_coprime b
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hb.1 hb.2)).symm
  · intro b₁ hb₁ b₂ hb₂ h
    rw [Finset.mem_Ico] at hb₁ hb₂
    exact hω.pow_inj hb₁.2 hb₂.2 h
  · intro μ hμ
    rw [mem_primitiveRoots hp.pos] at hμ
    obtain ⟨i, hip, hic, rfl⟩ := (hω.isPrimitiveRoot_iff).mp hμ
    refine ⟨i, ?_, rfl⟩
    rw [Finset.mem_Ico]
    refine ⟨?_, hip⟩
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simp at hic
      exact absurd hic hp.ne_one
    · exact hpos
  · intro b _; rfl

/-! ## Part 2: the integer polynomial divisibility -/

/-- `Φ_p` divides `∏_{b=1}^{p-1} (1 - X^b) - p` over `ℤ`. -/
theorem cyclotomic_dvd_prod_sub (p : ℕ) [Fact p.Prime] :
    (cyclotomic p ℤ) ∣ (∏ b ∈ Finset.Ico 1 p, (1 - X ^ b : ℤ[X])) - C (p : ℤ) := by
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / p) with hωdef
  have hω : IsPrimitiveRoot ω p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  rw [cyclotomic_eq_minpoly hω hp.pos]
  refine minpoly.isIntegrallyClosed_dvd ?_ ?_
  · refine ⟨X ^ p - 1, monic_X_pow_sub_C 1 hp.ne_zero, ?_⟩
    simp [hω.pow_eq_one]
  · have hone := prod_one_sub_pow_eq_p p hω
    simp only [map_sub, map_prod, map_one, map_pow, aeval_X, aeval_C, map_natCast]
    rw [hone]
    ring

/-! ## Part 3: elementary Nat and unit lemmas -/

/-- `(p - t) * n % p = (p - t * n % p) % p` for `t ≤ p`. -/
private lemma sub_mul_mod {p : ℕ} (hp : 0 < p) {t n : ℕ} (ht : t ≤ p) :
    (p - t) * n % p = (p - t * n % p) % p := by
  have hsum : (p - t) * n + t * n = p * n := by
    rw [Nat.sub_mul, Nat.sub_add_cancel (Nat.mul_le_mul_right n ht)]
  have hmod : ((p - t) * n % p + t * n % p) % p = 0 := by
    rw [← Nat.add_mod, hsum, Nat.mul_mod_right]
  set ra := (p - t) * n % p with hra
  set rb := t * n % p with hrb
  have hra_lt : ra < p := Nat.mod_lt _ hp
  have hrb_lt : rb < p := Nat.mod_lt _ hp
  have hmod' : (ra + rb) % p = 0 := hmod
  have hdvd : p ∣ ra + rb := Nat.dvd_of_mod_eq_zero hmod'
  have h2p : ra + rb < 2 * p := by omega
  have hcases : ra + rb = 0 ∨ ra + rb = p := by
    rcases Nat.eq_zero_or_pos (ra + rb) with h | h
    · exact Or.inl h
    · have hge : 0 < (ra + rb) / p := Nat.div_pos (Nat.le_of_dvd h hdvd) hp
      have hlt : (ra + rb) / p < 2 := by
        rw [Nat.div_lt_iff_lt_mul hp]
        omega
      have hone : (ra + rb) / p = 1 := by omega
      have hmul := Nat.div_mul_cancel hdvd
      rw [hone, one_mul] at hmul
      exact Or.inr hmul.symm
  rcases hcases with h0 | hp'
  · have hrb0 : rb = 0 := (Nat.add_eq_zero_iff.mp h0).2
    have hra0 : ra = 0 := (Nat.add_eq_zero_iff.mp h0).1
    rw [hra0, hrb0, Nat.sub_zero, Nat.mod_self]
  · have hrbpos : 0 < rb := by
      rcases Nat.eq_zero_or_pos rb with h | h
      · rw [h, Nat.add_zero] at hp'; omega
      · exact h
    have hra' : ra = p - rb := by omega
    rw [hra']
    exact (Nat.mod_eq_of_lt (by omega)).symm

/-- `Odd` gives `p % 2 = 1`, hence `2 * (p / 2) + 1 = p`. -/
private lemma two_mul_div_two_add_one {p : ℕ} (hp : p % 2 = 1) : 2 * (p / 2) + 1 = p := by
  omega

section Gauss

variable {S : Type*} [CommRing S] {p n : ℕ}

/-- `ζ` is a unit when `ζ ^ p = 1`, `p ≠ 0`. -/
private lemma isUnit_of_pow_eq_one (hp : 0 < p) {ζ : S} (h : ζ ^ p = 1) : IsUnit ζ := by
  refine IsUnit.of_mul_eq_one (b := ζ ^ (p - 1)) ?_
  calc ζ * ζ ^ (p - 1) = ζ ^ 1 * ζ ^ (p - 1) := by rw [pow_one]
    _ = ζ ^ (1 + (p - 1)) := (pow_add ζ 1 (p - 1)).symm
    _ = ζ ^ p := by rw [show 1 + (p - 1) = p from by omega]
    _ = 1 := h

/-- The negation symmetry of `f t = ζ^t - ζ^(p-t)`. -/
private lemma f_neg {ζ : S} {t : ℕ} (ht : t ≤ p) :
    ζ ^ (p - t) - ζ ^ (p - (p - t)) = -(ζ ^ t - ζ ^ (p - t)) := by
  rw [Nat.sub_sub_self ht]
  ring

end Gauss

/-! ## Part 4: arithmetic helpers for the Gauss step -/

/-- Multiplication by `n` modulo the prime `p` is injective on `[0, p)`. -/
private lemma mul_mod_inj {n p : ℕ} [Fact p.Prime] (hc : n.Coprime p) {a b : ℕ}
    (ha : a < p) (hb : b < p) (h : a * n % p = b * n % p) : a = b := by
  have hu : IsUnit ((n : ℕ) : ZMod p) := (ZMod.isUnit_iff_coprime n p).mpr hc
  have hne : ((n : ℕ) : ZMod p) ≠ 0 := hu.ne_zero
  have h1 : ((a * n : ℕ) : ZMod p) = ((b * n : ℕ) : ZMod p) := by
    rw [ZMod.natCast_eq_natCast_iff]
    exact h
  push_cast at h1
  have h2 : (a : ZMod p) = (b : ZMod p) := mul_right_cancel₀ hne h1
  rw [ZMod.natCast_eq_natCast_iff] at h2
  exact Nat.ModEq.eq_of_lt_of_lt h2 ha hb

/-- Two residues of small multiples of `n` cannot sum to `p`. -/
private lemma add_mod_ne {n p : ℕ} [Fact p.Prime] (hc : n.Coprime p) {a b : ℕ}
    (hpos : 0 < a + b) (hab : a + b < p) (h : a * n % p + b * n % p = p) : False := by
  have hpn : p.Coprime n := hc.symm
  have h1 : (a * n % p + b * n % p) % p = ((a + b) * n) % p := by
    rw [← Nat.add_mod]
    congr 1
    ring
  have h2 : ((a + b) * n) % p = 0 := by rw [← h1, h, Nat.mod_self]
  have hdvd : p ∣ (a + b) * n := Nat.dvd_of_mod_eq_zero h2
  exact Nat.not_dvd_of_pos_of_lt hpos hab (hpn.dvd_of_dvd_mul_right hdvd)

/-- `∑_{k=1}^{p-1} (p - k) = p * (p-1)/2` for odd `p`. -/
private lemma odd_sum_Ico {p : ℕ} (hpmod : p % 2 = 1) :
    ∑ k ∈ Finset.Ico 1 p, (p - k) = p * ((p - 1) / 2) := by
  have hbij : ∑ k ∈ Finset.Ico 1 p, (p - k) = ∑ k ∈ Finset.Ico 1 p, k := by
    refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Ico] at hk ⊢
      omega
    · intro a ha b hb h
      simp only [Finset.mem_Ico] at ha hb
      omega
    · intro b hb
      simp only [Finset.mem_Ico] at hb
      exact ⟨p - b, by simp only [Finset.mem_Ico]; omega, by omega⟩
    · intro k _
      rfl
  rw [hbij]
  have hins : Finset.range p = insert 0 (Finset.Ico 1 p) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have h0 : (0 : ℕ) ∉ Finset.Ico 1 p := by simp only [Finset.mem_Ico]; omega
  have hsum := Finset.sum_range_id p
  rw [hins, Finset.sum_insert h0, zero_add] at hsum
  rw [hsum]
  have hodd : Odd p := Nat.odd_iff.mpr hpmod
  have h2dvd : 2 ∣ p - 1 := Nat.dvd_of_mod_eq_zero (by omega)
  exact Nat.mul_div_assoc p h2dvd

section GaussStep

variable {S : Type*} [CommRing S] {p n : ℕ} [Fact p.Prime]

/-- `ζ^t - ζ^(p-t)` written as a product. -/
private lemma f_eq {ζ : S} (hζp : ζ ^ p = 1) {t : ℕ} (ht : t ≤ p) :
    ζ ^ (p - t) * (ζ ^ (2 * t) - 1) = ζ ^ t - ζ ^ (p - t) := by
  have h1 : ζ ^ (p - t) * ζ ^ (2 * t) = ζ ^ (p - t + 2 * t) := (pow_add _ _ _).symm
  have h2 : p - t + 2 * t = p + t := by omega
  have h3 : ζ ^ (p + t) = ζ ^ t := by rw [pow_add, hζp, one_mul]
  calc ζ ^ (p - t) * (ζ ^ (2 * t) - 1)
      = ζ ^ (p - t) * ζ ^ (2 * t) - ζ ^ (p - t) * 1 := by ring
    _ = ζ ^ (p - t + 2 * t) - ζ ^ (p - t) := by simp only [h1, mul_one]
    _ = ζ ^ (p + t) - ζ ^ (p - t) := by rw [h2]
    _ = ζ ^ t - ζ ^ (p - t) := by rw [h3]

/-- The square of `f t`, in terms of the pair `(t, p - t)`. -/
private lemma f_sq {ζ : S} (t : ℕ) :
    (ζ ^ t - ζ ^ (p - t)) ^ 2 = -((ζ ^ t - ζ ^ (p - t)) * (ζ ^ (p - t) - ζ ^ t)) := by
  ring

/-- The power identity `f(t)^n = f(tn mod p)`. -/
private lemma f_pow_n {ζ : S} (hζp : ζ ^ p = 1)
    (hyp : ∀ x : S, x ^ p = 1 → (x - 1) ^ n = x ^ n - 1) {t : ℕ} (ht : t ≤ p) :
    (ζ ^ t - ζ ^ (p - t)) ^ n = ζ ^ (t * n % p) - ζ ^ (p - t * n % p) := by
  have hp : p.Prime := Fact.out
  have h2tp : (ζ ^ (2 * t)) ^ p = 1 := by
    rw [← pow_mul, pow_mul', hζp, one_pow]
  have hh := hyp (ζ ^ (2 * t)) h2tp
  have hstep : (ζ ^ t - ζ ^ (p - t)) ^ n = ζ ^ (t * n) - ζ ^ ((p - t) * n) := by
    have hft : ζ ^ t - ζ ^ (p - t) = ζ ^ (p - t) * (ζ ^ (2 * t) - 1) := (f_eq hζp ht).symm
    have h1 : (ζ ^ (p - t)) ^ n = ζ ^ ((p - t) * n) := by rw [← pow_mul]
    have h2 : (ζ ^ (2 * t)) ^ n = ζ ^ (2 * t * n) := by rw [← pow_mul]
    rw [hft, mul_pow, h1, hh, h2]
    have hexp : (p - t) * n + 2 * t * n = (p + t) * n := by
      rw [← Nat.add_mul]
      congr 1
      omega
    have hpowed : ζ ^ ((p + t) * n) = ζ ^ (t * n) := by
      have hsplit : (p + t) * n = p * n + t * n := by ring
      rw [hsplit, pow_add, pow_mul, hζp, one_pow, one_mul]
    calc ζ ^ ((p - t) * n) * (ζ ^ (2 * t * n) - 1)
        = ζ ^ ((p - t) * n) * ζ ^ (2 * t * n) - ζ ^ ((p - t) * n) * 1 := by ring
      _ = ζ ^ ((p - t) * n + 2 * t * n) - ζ ^ ((p - t) * n) := by simp only [← pow_add, mul_one]
      _ = ζ ^ ((p + t) * n) - ζ ^ ((p - t) * n) := by rw [hexp]
      _ = ζ ^ (t * n) - ζ ^ ((p - t) * n) := by rw [hpowed]
  rw [hstep]
  calc ζ ^ (t * n) - ζ ^ ((p - t) * n)
      = ζ ^ (t * n % p) - ζ ^ ((p - t) * n % p) := by
        rw [pow_eq_pow_mod (t * n) hζp, pow_eq_pow_mod ((p - t) * n) hζp]
    _ = ζ ^ (t * n % p) - ζ ^ ((p - t * n % p) % p) := by
        rw [sub_mul_mod hp.pos ht]
    _ = ζ ^ (t * n % p) - ζ ^ (p - t * n % p) := by
        rw [← pow_eq_pow_mod (p - t * n % p) hζp]

/-- `∏_{b≠0} (1 - ζ^b) = p` for a root `ζ` of `Φ_p` in any commutative ring. -/
theorem cyclotomic_dvd_prod_sub' (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] :
    cyclotomic p R ∣ (∏ b ∈ Finset.Ico 1 p, (1 - X ^ b : R[X])) - C (p : R) := by
  have hmap := map_dvd (Int.castRingHom R) (cyclotomic_dvd_prod_sub p)
  simpa [Polynomial.map_cyclotomic_int, Polynomial.map_sub, Polynomial.map_prod,
    Polynomial.map_pow, Polynomial.map_one, Polynomial.map_X] using hmap

/-- Split the full product at `p/2`, reindexing the upper half by `v ↦ p - v`. -/
private lemma prod_f_split {ζ : S} {p : ℕ} (hpmod : p % 2 = 1) :
    ∏ k ∈ Finset.Ico 1 p, (ζ ^ k - ζ ^ (p - k))
      = (∏ u ∈ Finset.Ico 1 (p / 2).succ, (ζ ^ u - ζ ^ (p - u)))
        * ∏ u ∈ Finset.Ico 1 (p / 2).succ, (ζ ^ (p - u) - ζ ^ u) := by
  have hunion : Finset.Ico 1 (p / 2).succ ∪ Finset.Ico (p / 2).succ p = Finset.Ico 1 p :=
    Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)
  have hdisj : Disjoint (Finset.Ico 1 (p / 2).succ) (Finset.Ico (p / 2).succ p) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_Ico] at hx hy
    omega
  rw [← hunion, Finset.prod_union hdisj]
  congr 1
  refine Finset.prod_bij (fun v _ => p - v) ?_ ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_Ico] at hv ⊢
    omega
  · intro a ha b hb h
    simp only [Finset.mem_Ico] at ha hb
    omega
  · intro b hb
    simp only [Finset.mem_Ico] at hb
    refine ⟨p - b, ?_, by omega⟩
    simp only [Finset.mem_Ico]
    omega
  · intro v hv
    simp only [Finset.mem_Ico] at hv
    rw [Nat.sub_sub_self (by omega)]

/-- Doubling is a permutation of `{1, …, p-1}` modulo `p`. -/
private lemma prod_two_mul {ζ : S} {p : ℕ} [Fact p.Prime] (hpmod : p % 2 = 1)
    (hζp : ζ ^ p = 1) :
    ∏ k ∈ Finset.Ico 1 p, (ζ ^ (2 * k) - 1) = ∏ b ∈ Finset.Ico 1 p, (ζ ^ b - 1) := by
  have hp : p.Prime := Fact.out
  have hp3 : 2 < p := by
    have h2 := hp.two_le
    rcases hp.eq_two_or_odd with h | h
    · omega
    · omega
  have hcop : Nat.Coprime 2 p :=
    ((hp.coprime_iff_not_dvd (n := 2)).mpr (Nat.not_dvd_of_pos_of_lt (by norm_num) hp3)).symm
  have hne : ∀ k ∈ Finset.Ico 1 p, 2 * k % p ≠ 0 := by
    intro k hk h0
    simp only [Finset.mem_Ico] at hk
    have hdvd : p ∣ 2 * k := Nat.dvd_of_mod_eq_zero h0
    rcases hp.dvd_mul.mp hdvd with h | h
    · exact (Nat.not_dvd_of_pos_of_lt (by norm_num) hp3) h
    · exact (Nat.not_dvd_of_pos_of_lt hk.1 hk.2) h
  have hinj : Set.InjOn (fun k => 2 * k % p) ↑(Finset.Ico 1 p) := by
    intro a ha b hb h
    simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
    refine mul_mod_inj (n := 2) hcop ha.2 hb.2 ?_
    rw [Nat.mul_comm a 2, Nat.mul_comm b 2]
    exact h
  have hsub : (Finset.Ico 1 p).image (fun k => 2 * k % p) ⊆ Finset.Ico 1 p := by
    intro b hb
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hb
    simp only [Finset.mem_Ico] at hk ⊢
    refine ⟨?_, Nat.mod_lt _ hp.pos⟩
    have := hne k (by simp only [Finset.mem_Ico]; exact ⟨hk.1, hk.2⟩)
    omega
  have himage : (Finset.Ico 1 p).image (fun k => 2 * k % p) = Finset.Ico 1 p := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_image_of_injOn hinj]
  calc ∏ k ∈ Finset.Ico 1 p, (ζ ^ (2 * k) - 1)
      = ∏ k ∈ Finset.Ico 1 p, (ζ ^ (2 * k % p) - 1) := by
        refine Finset.prod_congr rfl ?_
        intro k _
        simp only [pow_eq_pow_mod (2 * k) hζp]
    _ = ∏ b ∈ (Finset.Ico 1 p).image (fun k => 2 * k % p), (ζ ^ b - 1) :=
        (Finset.prod_image (s := Finset.Ico 1 p) (g := fun k => 2 * k % p)
          (f := fun x => ζ ^ x - 1) hinj).symm
    _ = ∏ b ∈ Finset.Ico 1 p, (ζ ^ b - 1) := by rw [himage]

/-- The full product `∏_{k=1}^{p-1} (ζ^k - ζ^{p-k})` equals `p`. -/
private lemma prod_f_full {ζ : S} {p : ℕ} [Fact p.Prime] (hpmod : p % 2 = 1)
    (hζp : ζ ^ p = 1)
    (hprod : ∏ b ∈ Finset.Ico 1 p, (1 - ζ ^ b) = (p : S)) :
    ∏ k ∈ Finset.Ico 1 p, (ζ ^ k - ζ ^ (p - k)) = (p : S) := by
  have h1 : ∏ k ∈ Finset.Ico 1 p, (ζ ^ k - ζ ^ (p - k))
      = (∏ k ∈ Finset.Ico 1 p, ζ ^ (p - k))
        * ∏ k ∈ Finset.Ico 1 p, (ζ ^ (2 * k) - 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro k hk
    simp only [Finset.mem_Ico] at hk
    exact (f_eq hζp (by omega)).symm
  have hfirst : ∏ k ∈ Finset.Ico 1 p, ζ ^ (p - k) = 1 := by
    rw [Finset.prod_pow_eq_pow_sum, odd_sum_Ico hpmod, pow_mul, hζp, one_pow]
  have hlast : ∏ b ∈ Finset.Ico 1 p, (ζ ^ b - 1) = (p : S) := by
    have hneg : ∏ b ∈ Finset.Ico 1 p, (ζ ^ b - 1)
        = ∏ b ∈ Finset.Ico 1 p, (-(1 - ζ ^ b) : S) := by
      refine Finset.prod_congr rfl ?_
      intro b _
      ring
    rw [hneg, Finset.prod_neg, Nat.card_Ico, hprod,
      Even.neg_one_pow (⟨(p - 1) / 2, by omega⟩ : Even (p - 1)), one_mul]
  rw [h1, hfirst, one_mul, prod_two_mul hpmod hζp, hlast]

/-- `G² = (-1)^{(p-1)/2} · p`. -/
private lemma prod_f_sq {ζ : S} {p : ℕ} [Fact p.Prime] (hpmod : p % 2 = 1)
    (hζp : ζ ^ p = 1)
    (hprod : ∏ b ∈ Finset.Ico 1 p, (1 - ζ ^ b) = (p : S)) :
    (∏ u ∈ Finset.Ico 1 (p / 2).succ, (ζ ^ u - ζ ^ (p - u))) ^ 2
      = (-1 : S) ^ ((p - 1) / 2) * (p : S) := by
  have hcard : (Finset.Ico 1 (p / 2).succ).card = p / 2 := by
    rw [Nat.card_Ico]
    omega
  have hstep : ∏ u ∈ Finset.Ico 1 (p / 2).succ, (ζ ^ u - ζ ^ (p - u)) ^ 2
      = (-1 : S) ^ (p / 2)
        * ((∏ u ∈ Finset.Ico 1 (p / 2).succ, (ζ ^ u - ζ ^ (p - u)))
          * ∏ u ∈ Finset.Ico 1 (p / 2).succ, (ζ ^ (p - u) - ζ ^ u)) := by
    have h1 : ∏ u ∈ Finset.Ico 1 (p / 2).succ, (ζ ^ u - ζ ^ (p - u)) ^ 2
        = ∏ u ∈ Finset.Ico 1 (p / 2).succ,
            (-((ζ ^ u - ζ ^ (p - u)) * (ζ ^ (p - u) - ζ ^ u)) : S) := by
      refine Finset.prod_congr rfl ?_
      intro u _
      exact f_sq u
    rw [h1, Finset.prod_neg, Finset.prod_mul_distrib, hcard]
  rw [← Finset.prod_pow, hstep, ← prod_f_split hpmod, prod_f_full hpmod hζp hprod,
    show p / 2 = (p - 1) / 2 by omega]

/-- Gauss's lemma step: `G^n = (n/p) · G`. -/
private lemma gauss_prod_pow {ζ : S} {p n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hn : Odd n)
    (hc : n.Coprime p) (hζp : ζ ^ p = 1)
    (hprod : ∏ b ∈ Finset.Ico 1 p, (1 - ζ ^ b) = (p : S))
    (hyp : ∀ x : S, x ^ p = 1 → (x - 1) ^ n = x ^ n - 1) :
    (∏ u ∈ Finset.Ico 1 (p / 2).succ, (ζ ^ u - ζ ^ (p - u))) ^ n
      = ((legendreSym p n : ℤ) : S)
        * ∏ u ∈ Finset.Ico 1 (p / 2).succ, (ζ ^ u - ζ ^ (p - u)) := by
  have hp : p.Prime := Fact.out
  have hpmod : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  have hhalf : 2 * (p / 2) + 1 = p := two_mul_div_two_add_one hpmod
  have hpn : ¬ p ∣ n := (hp.coprime_iff_not_dvd).mp hc.symm
  set A := Finset.Ico 1 (p / 2).succ with hA
  set r : ℕ → ℕ := fun u => u * n % p with hr
  set σ : ℕ → S := fun u => if r u ≤ p / 2 then (1 : S) else -1 with hσ
  set φ : ℕ → ℕ := fun u => if r u ≤ p / 2 then r u else p - r u with hφ
  set N := A.filter (fun u => p / 2 < r u) with hN
  have hmem : ∀ u ∈ A, 1 ≤ u ∧ u < (p / 2).succ := by
    intro u hu
    simpa [hA, Finset.mem_Ico] using hu
  have hrlt : ∀ u, r u < p := fun u => Nat.mod_lt _ hp.pos
  have hlt : ∀ u ∈ A, u < p := fun u hu =>
    lt_of_le_of_lt (Nat.le_of_lt_succ (hmem u hu).2) (Nat.div_lt_self hp.pos (by decide))
  have hrpos : ∀ u ∈ A, 0 < r u := by
    intro u hu
    rcases Nat.eq_zero_or_pos (r u) with h0 | h0
    · have h0' : u * n % p = 0 := by simpa [hr] using h0
      rcases hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h0') with h | h
      · exact absurd h (Nat.not_dvd_of_pos_of_lt (hmem u hu).1 (hlt u hu))
      · exact absurd h hpn
    · exact h0
  have hφmem : ∀ u ∈ A, φ u ∈ A := by
    intro u hu
    have hu' := hmem u hu
    have hrp := hrpos u hu
    have hrl := hrlt u
    by_cases hle : r u ≤ p / 2
    · simp only [hA, Finset.mem_Ico, hφ, if_pos hle]
      omega
    · have hgt : p / 2 < r u := by omega
      simp only [hA, Finset.mem_Ico, hφ, if_neg hle]
      omega
  have hσφ : ∀ u ∈ A, ζ ^ (r u) - ζ ^ (p - r u)
      = σ u * (ζ ^ (φ u) - ζ ^ (p - φ u)) := by
    intro u hu
    by_cases hle : r u ≤ p / 2
    · simp only [hσ, hφ, if_pos hle]
      ring
    · simp only [hσ, hφ, if_neg hle]
      rw [Nat.sub_sub_self (le_of_lt (hrlt u))]
      ring
  have hφinj : Set.InjOn φ ↑A := by
    intro a ha b hb hab
    have ha' := hmem a ha
    have hb' := hmem b hb
    have hra := hrpos a ha
    have hrb := hrpos b hb
    have hral := hrlt a
    have hrbl := hrlt b
    by_cases h1 : r a ≤ p / 2
    · by_cases h2 : r b ≤ p / 2
      · simp only [hφ, if_pos h1, if_pos h2] at hab
        exact mul_mod_inj (n := n) hc (hlt a ha) (hlt b hb) (by simpa [hr] using hab)
      · simp only [hφ, if_pos h1, if_neg h2] at hab
        have hsum : r a + r b = p := by
          rw [hab, Nat.sub_add_cancel (le_of_lt hrbl)]
        have habp : a + b < p := by
          have ha3 : a ≤ p / 2 := Nat.le_of_lt_succ ha'.2
          have hb3 : b ≤ p / 2 := Nat.le_of_lt_succ hb'.2
          omega
        exact (add_mod_ne (n := n) hc (by omega) habp hsum).elim
    · by_cases h2 : r b ≤ p / 2
      · simp only [hφ, if_neg h1, if_pos h2] at hab
        have hsum : r a + r b = p := by
          rw [← hab, Nat.add_sub_of_le (le_of_lt hral)]
        have habp : a + b < p := by
          have ha3 : a ≤ p / 2 := Nat.le_of_lt_succ ha'.2
          have hb3 : b ≤ p / 2 := Nat.le_of_lt_succ hb'.2
          omega
        exact (add_mod_ne (n := n) hc (by omega) habp hsum).elim
      · simp only [hφ, if_neg h1, if_neg h2] at hab
        have : r a = r b := by omega
        exact mul_mod_inj (n := n) hc (hlt a ha) (hlt b hb) (by simpa [hr] using this)
  have himage : A.image φ = A := by
    have hsub : A.image φ ⊆ A := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      exact hφmem u hu
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_image_of_injOn hφinj]
  have hGφ : ∏ u ∈ A, (ζ ^ (φ u) - ζ ^ (p - φ u))
      = ∏ u ∈ A, (ζ ^ u - ζ ^ (p - u)) := by
    calc ∏ u ∈ A, (ζ ^ (φ u) - ζ ^ (p - φ u))
        = ∏ x ∈ A.image φ, (ζ ^ x - ζ ^ (p - x)) :=
          (Finset.prod_image (f := fun x => ζ ^ x - ζ ^ (p - x)) hφinj).symm
      _ = ∏ u ∈ A, (ζ ^ u - ζ ^ (p - u)) := by rw [himage]
  have hσprod : ∏ u ∈ A, σ u = (-1 : S) ^ N.card := by
    have h1 : ∀ u ∈ A, σ u = if u ∈ N then (-1 : S) else 1 := by
      intro u hu
      by_cases hle : r u ≤ p / 2
      · have hnot : u ∉ N := by
          simp only [hN, Finset.mem_filter, not_and]
          intro _ hgt
          omega
        simp only [hσ, if_pos hle, hnot, if_false]
      · have hin : u ∈ N := by
          simp only [hN, Finset.mem_filter]
          exact ⟨hu, Nat.lt_of_not_le hle⟩
        simp only [hσ, if_neg hle, hin, if_true]
    calc ∏ u ∈ A, σ u
        = ∏ u ∈ A, (if u ∈ N then (-1 : S) else 1) := Finset.prod_congr rfl h1
      _ = ∏ u ∈ N, (if u ∈ N then (-1 : S) else 1) :=
          (Finset.prod_subset (Finset.filter_subset (fun u => p / 2 < r u) A)
            (by intro x _ hx; rw [if_neg hx])).symm
      _ = ∏ _u ∈ N, (-1 : S) := Finset.prod_congr rfl (by intro u hu; rw [if_pos hu])
      _ = (-1 : S) ^ N.card := Finset.prod_const _
  have hcastN : ((legendreSym p n : ℤ) : S) = (-1 : S) ^ N.card := by
    have hne : ((n : ℤ) : ZMod p) ≠ 0 := by
      intro h
      exact hpn ((ZMod.natCast_eq_zero_iff n p).mp (by simpa only [Int.cast_natCast] using h))
    have hg := ZMod.gauss_lemma (p := p) (a := (n : ℤ)) hp2 hne
    have hcard : N.card = ((Finset.Ico 1 (p / 2).succ).filter
        (fun x : ℕ => p / 2 < (((n : ℤ) : ZMod p) * (x : ZMod p)).val)).card := by
      rw [hN, hA]
      congr 1
      refine Finset.filter_congr ?_
      intro x _
      show p / 2 < r x ↔ p / 2 < (((n : ℤ) : ZMod p) * (x : ZMod p)).val
      have hx : ((n : ℤ) : ZMod p) * (x : ZMod p) = ((n * x : ℕ) : ZMod p) := by
        push_cast
        ring
      rw [hx, ZMod.val_natCast]
      simp only [hr]
      rw [Nat.mul_comm]
    rw [hg, hcard, Int.cast_pow, Int.cast_neg, Int.cast_one]
  have hstep : (∏ u ∈ A, (ζ ^ u - ζ ^ (p - u))) ^ n
      = ∏ u ∈ A, (ζ ^ (r u) - ζ ^ (p - r u)) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl ?_
    intro u hu
    have hu' : u ≤ p := by have := (hmem u hu).2; omega
    simpa [hr] using f_pow_n hζp hyp hu'
  rw [hstep, Finset.prod_congr rfl hσφ, Finset.prod_mul_distrib, hσprod, hGφ, hcastN]

/-- The Euler criterion: the Agrawal congruence modulo `X^p - 1` forces
`(p*)^((n-1)/2) = (n/p)` in `ZMod n`. -/
theorem gauss_step {ζ : S} [Fact p.Prime] (hp2 : p ≠ 2) (hn : Odd n) (hc : n.Coprime p)
    (hζp : ζ ^ p = 1)
    (hprod : ∏ b ∈ Finset.Ico 1 p, (1 - ζ ^ b) = (p : S))
    (hpu : IsUnit (p : S))
    (hyp : ∀ x : S, x ^ p = 1 → (x - 1) ^ n = x ^ n - 1) :
    (((-1) ^ ((p - 1) / 2) * p : ℤ) : S) ^ ((n - 1) / 2)
      = ((legendreSym p n : ℤ) : S) := by
  have hp : p.Prime := Fact.out
  have hpmod : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  set G := ∏ u ∈ Finset.Ico 1 (p / 2).succ, (ζ ^ u - ζ ^ (p - u)) with hG
  have hG2 : G ^ 2 = (-1 : S) ^ ((p - 1) / 2) * (p : S) := by
    rw [hG]
    exact prod_f_sq hpmod hζp hprod
  have hGn : G ^ n = ((legendreSym p n : ℤ) : S) * G := by
    rw [hG]
    exact gauss_prod_pow hp2 hn hc hζp hprod hyp
  have hunit : IsUnit ((-1 : S) ^ ((p - 1) / 2) * (p : S)) :=
    ((isUnit_one.neg).pow _).mul hpu
  have h1 : G ^ (n + 1) = ((legendreSym p n : ℤ) : S) * ((-1 : S) ^ ((p - 1) / 2) * (p : S)) := by
    rw [pow_succ, hGn, mul_assoc, ← pow_two, hG2]
  have hnmod : n % 2 = 1 := Nat.odd_iff.mp hn
  have h2 : G ^ (n + 1) = G ^ (n - 1) * ((-1 : S) ^ ((p - 1) / 2) * (p : S)) := by
    rw [← show n - 1 + 2 = n + 1 by omega, pow_add, hG2]
  have hGeq : G ^ (n - 1) = ((legendreSym p n : ℤ) : S) :=
    (hunit.mul_left_inj.1 (h1.symm.trans h2)).symm
  have hpow : G ^ (n - 1) = ((-1 : S) ^ ((p - 1) / 2) * (p : S)) ^ ((n - 1) / 2) := by
    rw [show n - 1 = 2 * ((n - 1) / 2) by omega, pow_mul, hG2,
      show 2 * ((n - 1) / 2) / 2 = (n - 1) / 2 by omega]
  have hbase : ((((-1) ^ ((p - 1) / 2) * p : ℤ) : S)) = (-1 : S) ^ ((p - 1) / 2) * (p : S) := by
    push_cast
    ring
  rw [hbase, ← hpow, hGeq]

end GaussStep

/-- A monic polynomial of positive degree has no nonzero constant multiples. -/
private lemma C_eq_zero_of_dvd {R : Type*} [CommRing R] [Nontrivial R] {f : R[X]}
    (hf : f.Monic) (hdeg : 0 < f.natDegree) {c : R} (h : f ∣ C c) : c = 0 := by
  rcases h with ⟨q, hq⟩
  by_contra hc
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hc (C_eq_zero.mp hq)
  have hnd := hf.natDegree_mul' hq0
  rw [← hq, Polynomial.natDegree_C] at hnd
  omega

/-- **The Euler criterion for Agrawal's congruence.** -/
theorem euler_of_hyp {n p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hn : Odd n)
    (hc : n.Coprime p)
    (h : (X ^ p - 1 : (ZMod n)[X]) ∣ (X - 1) ^ n - (X ^ n - 1)) :
    (((-1) ^ ((p - 1) / 2) * p : ℤ) : ZMod n) ^ ((n - 1) / 2)
      = ((legendreSym p n : ℤ) : ZMod n) := by
  rcases eq_or_ne n 1 with rfl | hn1
  · exact Subsingleton.elim _ _
  have hp : p.Prime := Fact.out
  have hnmod : n % 2 = 1 := Nat.odd_iff.mp hn
  have hn1lt : 1 < n := by omega
  haveI : Fact (1 < n) := ⟨hn1lt⟩
  have hpunit : IsUnit ((p : ℕ) : ZMod n) := (ZMod.isUnit_iff_coprime p n).mpr hc.symm
  let Φ : (ZMod n)[X] := cyclotomic p (ZMod n)
  have hΦmonic : Φ.Monic := cyclotomic.monic p (ZMod n)
  have hΦdeg : 0 < Φ.natDegree := by
    rw [show Φ = cyclotomic p (ZMod n) from rfl, natDegree_cyclotomic, Nat.totient_prime hp]
    exact Nat.sub_pos_of_lt hp.one_lt
  have hζp : (AdjoinRoot.root Φ) ^ p = 1 := by
    have hdvd : Φ ∣ (X ^ p - 1 : (ZMod n)[X]) := by
      have hprod := prod_cyclotomic_eq_X_pow_sub_one hp.pos (ZMod n)
      rw [show Φ = cyclotomic p (ZMod n) from rfl, ← hprod]
      exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_rfl, hp.ne_zero⟩)
    rcases hdvd with ⟨q, hq⟩
    have h' : (AdjoinRoot.mk Φ) (X ^ p - 1 : (ZMod n)[X]) = 0 := by
      rw [hq, map_mul, AdjoinRoot.mk_self, zero_mul]
    rw [map_sub, map_pow, AdjoinRoot.mk_X, map_one] at h'
    exact sub_eq_zero.mp h'
  have hprod : ∏ b ∈ Finset.Ico 1 p, (1 - (AdjoinRoot.root Φ) ^ b) = (p : AdjoinRoot Φ) := by
    rcases cyclotomic_dvd_prod_sub' (ZMod n) p with ⟨q, hq⟩
    have h' : (AdjoinRoot.mk Φ)
        ((∏ b ∈ Finset.Ico 1 p, (1 - X ^ b : (ZMod n)[X])) - C (p : ZMod n)) = 0 := by
      rw [hq, map_mul, AdjoinRoot.mk_self, zero_mul]
    simp only [map_sub, map_prod, map_pow, map_one, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h'
    rw [show (AdjoinRoot.of Φ) (p : ZMod n) = ((p : ℕ) : AdjoinRoot Φ) from map_natCast _ p] at h'
    exact sub_eq_zero.mp h'
  have hhyp : ∀ x : AdjoinRoot Φ, x ^ p = 1 → (x - 1) ^ n = x ^ n - 1 := by
    intro x hx
    rcases h with ⟨Q, hQ⟩
    have h' := congrArg (eval₂ (AdjoinRoot.of Φ) x) hQ
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_one, eval₂_mul, hx,
      sub_self, zero_mul] at h'
    exact sub_eq_zero.mp h'
  have hpu : IsUnit ((p : ℕ) : AdjoinRoot Φ) := by
    have := IsUnit.map (AdjoinRoot.of Φ) hpunit
    simpa using this
  have key := gauss_step (S := AdjoinRoot Φ) (p := p) (n := n) (ζ := AdjoinRoot.root Φ)
    hp2 hn hc hζp hprod hpu hhyp
  set A : ZMod n := (((-1) ^ ((p - 1) / 2) * p : ℤ) : ZMod n) with hA
  set B : ZMod n := ((legendreSym p n : ℤ) : ZMod n) with hB
  have keyS : (AdjoinRoot.of Φ) (A ^ ((n - 1) / 2)) = (AdjoinRoot.of Φ) B := by
    rw [map_pow]
    rw [show (AdjoinRoot.of Φ) A = ((A : ZMod n) : AdjoinRoot Φ) from rfl]
    rw [show ((A : ZMod n) : AdjoinRoot Φ) = (((-1) ^ ((p - 1) / 2) * p : ℤ) : AdjoinRoot Φ) from by
      rw [hA]; exact map_intCast _ _]
    rw [show (AdjoinRoot.of Φ) B = ((legendreSym p n : ℤ) : AdjoinRoot Φ) from by
      rw [hB]; exact map_intCast _ _]
    exact key
  have hmk : (AdjoinRoot.mk Φ) (C (A ^ ((n - 1) / 2))) = (AdjoinRoot.mk Φ) (C B) := by
    rw [AdjoinRoot.mk_C, AdjoinRoot.mk_C]
    exact keyS
  have hdvd : Φ ∣ C (A ^ ((n - 1) / 2)) - C B := (AdjoinRoot.mk_eq_mk).mp hmk
  rw [← map_sub] at hdvd
  have hzero : A ^ ((n - 1) / 2) - B = 0 := C_eq_zero_of_dvd hΦmonic hΦdeg hdvd
  exact sub_eq_zero.mp hzero

end AgrawalEuler

namespace AgrawalFive

noncomputable section

/-! ## Part 1: the ring identities at a primitive 5th root

All of these live in an arbitrary commutative ring containing an element `ζ` with
`1 + ζ + ζ² + ζ³ + ζ⁴ = 0`; the concrete `ζ` is `AdjoinRoot.root (cyclotomic 5 _)`.
Throughout, `θ = ζ³ - ζ²` (note `ζ - 1 = ζ³·θ`), `ε = -(ζ² + ζ³)` (the golden ratio,
`ε² = ε + 1`) and `θ' = ζ - ζ⁴`; they are written out in full in the statements. -/

private lemma zeta_pow_five {S : Type*} [CommRing S] {ζ : S}
    (hζ : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) : ζ ^ 5 = 1 := by
  have key : ζ ^ 5 - 1 = (ζ - 1) * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) := by ring
  rw [hζ, mul_zero] at key
  exact sub_eq_zero.mp key

private lemma zeta_pow_six {S : Type*} [CommRing S] {ζ : S} (hζ5 : ζ ^ 5 = 1) :
    ζ ^ 6 = ζ := by
  rw [show (6 : ℕ) = 5 + 1 by norm_num, pow_add, hζ5, one_mul, pow_one]

private lemma zeta_pow_seven {S : Type*} [CommRing S] {ζ : S} (hζ5 : ζ ^ 5 = 1) :
    ζ ^ 7 = ζ ^ 2 := by
  rw [show (7 : ℕ) = 5 + 2 by norm_num, pow_add, hζ5, one_mul]

/-- `ζ - 1 = ζ³·θ`. -/
private lemma zeta_sub_one {S : Type*} [CommRing S] {ζ : S} (hζ5 : ζ ^ 5 = 1) :
    ζ - 1 = ζ ^ 3 * (ζ ^ 3 - ζ ^ 2) := by
  have h6 : ζ ^ 6 = ζ := zeta_pow_six hζ5
  rw [mul_sub, ← pow_add, ← pow_add, show 3 + 3 = 6 by norm_num,
    show 3 + 2 = 5 by norm_num, h6, hζ5]

/-- `θ² = ε - 3`. -/
private lemma theta_sq {S : Type*} [CommRing S] {ζ : S}
    (hζ : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) (hζ5 : ζ ^ 5 = 1) :
    (ζ ^ 3 - ζ ^ 2) ^ 2 = -(ζ ^ 2 + ζ ^ 3) - 3 := by
  have h6 : ζ ^ 6 = ζ := zeta_pow_six hζ5
  ring_nf
  rw [h6, hζ5]
  linear_combination hζ

/-- `ε² = ε + 1`. -/
private lemma eps_sq {S : Type*} [CommRing S] {ζ : S}
    (hζ : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) (hζ5 : ζ ^ 5 = 1) :
    (-(ζ ^ 2 + ζ ^ 3)) ^ 2 = -(ζ ^ 2 + ζ ^ 3) + 1 := by
  have h6 : ζ ^ 6 = ζ := zeta_pow_six hζ5
  ring_nf
  rw [h6, hζ5]
  linear_combination hζ

/-- `θ·θ' = 2ε - 1`. -/
private lemma theta_mul_star {S : Type*} [CommRing S] {ζ : S}
    (hζ : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) (hζ5 : ζ ^ 5 = 1) :
    (ζ ^ 3 - ζ ^ 2) * (ζ - ζ ^ 4) = 2 * (-(ζ ^ 2 + ζ ^ 3)) - 1 := by
  have h6 : ζ ^ 6 = ζ := zeta_pow_six hζ5
  have h7 : ζ ^ 7 = ζ ^ 2 := zeta_pow_seven hζ5
  ring_nf
  rw [h7, h6]
  linear_combination hζ

/-- `(ε - 3)·(-ε - 2) = 5`, hence `θ⁴·(-ε-2) = 5`: `θ` is a unit whenever `5` is. -/
private lemma cofactor_five {S : Type*} [CommRing S] {ζ : S}
    (hζ : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) (hζ5 : ζ ^ 5 = 1) :
    (ζ ^ 3 - ζ ^ 2) * ((ζ ^ 3 - ζ ^ 2) * (-(-(ζ ^ 2 + ζ ^ 3)) - 2)) = 5 := by
  have hsq : (ζ ^ 3 - ζ ^ 2) ^ 2 = -(ζ ^ 2 + ζ ^ 3) - 3 := theta_sq hζ hζ5
  have hesq : (-(ζ ^ 2 + ζ ^ 3)) ^ 2 = -(ζ ^ 2 + ζ ^ 3) + 1 := eps_sq hζ hζ5
  have h2 : (ζ ^ 3 - ζ ^ 2) * (ζ ^ 3 - ζ ^ 2) = -(ζ ^ 2 + ζ ^ 3) - 3 :=
    (pow_two _).symm.trans hsq
  rw [← mul_assoc, h2]
  linear_combination -hesq

/-- `θ` is a unit whenever `5` is. -/
private lemma theta_unit {S : Type*} [CommRing S] {ζ : S}
    (hζ : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) (hζ5 : ζ ^ 5 = 1) (h5u : IsUnit (5 : S)) :
    IsUnit (ζ ^ 3 - ζ ^ 2) := by
  obtain ⟨u, hu⟩ := h5u
  have hmul := cofactor_five hζ hζ5
  refine IsUnit.of_mul_eq_one (b := (ζ ^ 3 - ζ ^ 2) * (-(-(ζ ^ 2 + ζ ^ 3)) - 2) * (↑u⁻¹)) ?_
  rw [← mul_assoc, hmul, ← hu, Units.mul_inv]

/-- `θ^(2k+1) = (ε-3)^k · θ`, from `θ² = ε - 3`. -/
private lemma theta_pow {S : Type*} [CommRing S] {θ ε : S} (hsq : θ ^ 2 = ε - 3) (k : ℕ) :
    θ ^ (2 * k + 1) = (ε - 3) ^ k * θ := by
  rw [pow_succ, pow_mul, hsq]

/-! ## Part 2: the concrete ring `ZMod n[X]/(Φ₅)`, with `Φ₅ = cyclotomic 5 (ZMod n)` -/

private lemma monic_Phi (n : ℕ) : (cyclotomic 5 (ZMod n)).Monic := cyclotomic.monic 5 (ZMod n)

private lemma natDegree_Phi (n : ℕ) [Nontrivial (ZMod n)] :
    (cyclotomic 5 (ZMod n)).natDegree = 4 := by
  rw [natDegree_cyclotomic, show (5 : ℕ).totient = 4 by decide]

/-- `Q = X² - X - 1` is monic. -/
private lemma monic_Q (R : Type*) [Ring R] [Nontrivial R] :
    (X ^ 2 - X - 1 : R[X]).Monic := by
  have hdeg : (X + C (1 : R) : R[X]).degree < (X ^ 2 : R[X]).degree := by
    rw [degree_X_add_C, degree_X_pow]
    norm_num
  have := Monic.sub_of_left (monic_X_pow 2 : (X ^ 2 : R[X]).Monic) hdeg
  have h : (X ^ 2 - X - 1 : R[X]) = X ^ 2 - (X + 1) := by rw [sub_sub]
  rw [h]
  exact this

/-- `1 + ζ + ζ² + ζ³ + ζ⁴ = 0` for `ζ` the root of `Φ₅`. -/
private lemma root_sum (n : ℕ) [Nontrivial (ZMod n)] :
    1 + AdjoinRoot.root (cyclotomic 5 (ZMod n)) + AdjoinRoot.root (cyclotomic 5 (ZMod n)) ^ 2
      + AdjoinRoot.root (cyclotomic 5 (ZMod n)) ^ 3
      + AdjoinRoot.root (cyclotomic 5 (ZMod n)) ^ 4 = 0 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hsum : (AdjoinRoot.mk (cyclotomic 5 (ZMod n)))
      (∑ i ∈ Finset.range 5, (X : (ZMod n)[X]) ^ i) = 0 := by
    rw [← cyclotomic_prime (ZMod n) 5]
    exact AdjoinRoot.mk_self
  simpa [Finset.sum_range_succ] using hsum

/-- `ζ⁵ = 1`. -/
private lemma root_pow_five (n : ℕ) [Nontrivial (ZMod n)] :
    AdjoinRoot.root (cyclotomic 5 (ZMod n)) ^ 5 = 1 :=
  zeta_pow_five (root_sum n)

/-- `a + b·ε = 0` forces `a = b = 0`: `ε = -(ζ² + ζ³)` has degree 2 over
`ZMod n[X]/(Φ₅)`. -/
private lemma eps_indep (n : ℕ) [Fact (1 < n)] {a b : ZMod n}
    (ε : AdjoinRoot (cyclotomic 5 (ZMod n)))
    (hε : ε = -(AdjoinRoot.root (cyclotomic 5 (ZMod n)) ^ 2
      + AdjoinRoot.root (cyclotomic 5 (ZMod n)) ^ 3))
    (h : AdjoinRoot.of (cyclotomic 5 (ZMod n)) b
      + AdjoinRoot.of (cyclotomic 5 (ZMod n)) a * ε = 0) :
    a = 0 ∧ b = 0 := by
  haveI : Nontrivial (ZMod n) := inferInstance
  have hbridge : AdjoinRoot.mk (cyclotomic 5 (ZMod n)) (C b - C a * (X ^ 2 + X ^ 3) : (ZMod n)[X])
      = AdjoinRoot.of (cyclotomic 5 (ZMod n)) b
        + AdjoinRoot.of (cyclotomic 5 (ZMod n)) a * ε := by
    simp only [hε, map_sub, map_add, map_mul, map_pow, map_neg, AdjoinRoot.mk_C,
      AdjoinRoot.mk_X]
    ring
  have hzero : (C b - C a * (X ^ 2 + X ^ 3) : (ZMod n)[X]) = 0 := by
    have hp : AdjoinRoot.mk (cyclotomic 5 (ZMod n))
        (C b - C a * (X ^ 2 + X ^ 3) : (ZMod n)[X]) = 0 := by
      rw [hbridge, h]
    have hdvd : (cyclotomic 5 (ZMod n)) ∣ (C b - C a * (X ^ 2 + X ^ 3) : (ZMod n)[X]) :=
      AdjoinRoot.mk_eq_zero.mp hp
    by_contra hne
    obtain ⟨q, hq⟩ := hdvd
    have hq0 : q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hq
      exact hne hq
    have hdeg : (C b - C a * (X ^ 2 + X ^ 3) : (ZMod n)[X]).natDegree ≤ 3 := by
      refine le_trans (natDegree_sub_le _ _) ?_
      rw [max_le_iff]
      refine ⟨?_, ?_⟩
      · rw [natDegree_C]; exact Nat.zero_le 3
      have hX : (X ^ 2 + X ^ 3 : (ZMod n)[X]).natDegree = 3 := by
        rw [show (X : (ZMod n)[X]) ^ 2 + X ^ 3 = X ^ 3 + X ^ 2 by ring,
          natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow, natDegree_X_pow]; norm_num)]
        rw [natDegree_X_pow]
      calc (C a * (X ^ 2 + X ^ 3) : (ZMod n)[X]).natDegree
          ≤ (X ^ 2 + X ^ 3 : (ZMod n)[X]).natDegree := natDegree_C_mul_le _ _
        _ = 3 := hX
    have hmul := (monic_Phi n).natDegree_mul' hq0
    rw [← hq] at hmul
    rw [natDegree_Phi] at hmul
    omega
  have hc0 : b = 0 := by
    have := congrArg (fun p : (ZMod n)[X] => p.coeff 0) hzero
    simpa using this
  refine ⟨?_, hc0⟩
  have hc2 := congrArg (fun p : (ZMod n)[X] => p.coeff 2) hzero
  have hcoeff : (C b - C a * (X ^ 2 + X ^ 3) : (ZMod n)[X]).coeff 2 = -a := by
    simp only [coeff_sub, coeff_C_mul, coeff_add, coeff_X_pow]
    norm_num
  rw [hcoeff] at hc2
  exact neg_eq_zero.mp hc2

/-! ## Part 2b: the divisibility bridge to `AdjoinRoot (cyclotomic 5)` -/

private lemma natDegree_Q (n : ℕ) [Nontrivial (ZMod n)] :
    (X ^ 2 - X - 1 : (ZMod n)[X]).natDegree = 2 := by
  have h : (X ^ 2 - X - 1 : (ZMod n)[X]) = X ^ 2 - (X + C 1) := by
    rw [show (1 : (ZMod n)[X]) = C 1 from C_1.symm, sub_sub]
  rw [h]
  have hlt : (X + C 1 : (ZMod n)[X]).natDegree < (X ^ 2 : (ZMod n)[X]).natDegree := by
    rw [natDegree_X_pow, natDegree_X_add_C]
    norm_num
  rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

private lemma eval₂_Q (n : ℕ) [Fact (1 < n)] (ε : AdjoinRoot (cyclotomic 5 (ZMod n)))
    (hε : ε = -(AdjoinRoot.root (cyclotomic 5 (ZMod n)) ^ 2
      + AdjoinRoot.root (cyclotomic 5 (ZMod n)) ^ 3)) :
    eval₂ (AdjoinRoot.of (cyclotomic 5 (ZMod n))) ε (X ^ 2 - X - 1 : (ZMod n)[X]) = 0 := by
  simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_one]
  rw [hε]
  linear_combination eps_sq (root_sum n) (root_pow_five n)

private lemma Q_dvd_iff_eval (n : ℕ) [Fact (1 < n)] (ε : AdjoinRoot (cyclotomic 5 (ZMod n)))
    (hε : ε = -(AdjoinRoot.root (cyclotomic 5 (ZMod n)) ^ 2
      + AdjoinRoot.root (cyclotomic 5 (ZMod n)) ^ 3)) (P : (ZMod n)[X]) :
    (X ^ 2 - X - 1 : (ZMod n)[X]) ∣ P ↔
      eval₂ (AdjoinRoot.of (cyclotomic 5 (ZMod n))) ε P = 0 := by
  constructor
  · rintro ⟨T, rfl⟩
    rw [eval₂_mul, eval₂_Q n ε hε, zero_mul]
  · intro hP
    have hQm : (X ^ 2 - X - 1 : (ZMod n)[X]).Monic := monic_Q (ZMod n)
    have hQ1 : (X ^ 2 - X - 1 : (ZMod n)[X]) ≠ 1 := by
      intro h1
      have h2 := natDegree_Q n
      rw [h1, natDegree_one] at h2
      exact absurd h2 (by norm_num)
    have hlt : (P %ₘ (X ^ 2 - X - 1 : (ZMod n)[X])).natDegree < 2 := by
      have h := natDegree_modByMonic_lt P hQm hQ1
      rwa [natDegree_Q n] at h
    obtain ⟨a, b, hab⟩ := exists_eq_X_add_C_of_natDegree_le_one
      (p := P %ₘ (X ^ 2 - X - 1 : (ZMod n)[X])) (by omega)
    have hr : eval₂ (AdjoinRoot.of (cyclotomic 5 (ZMod n))) ε
        (P %ₘ (X ^ 2 - X - 1 : (ZMod n)[X])) = 0 := by
      have hsplit := modByMonic_add_div P (X ^ 2 - X - 1 : (ZMod n)[X])
      have hcongr := congrArg (eval₂ (AdjoinRoot.of (cyclotomic 5 (ZMod n))) ε) hsplit
      rw [eval₂_add, eval₂_mul, eval₂_Q n ε hε, zero_mul, hP, add_zero] at hcongr
      exact hcongr
    have hzero : P %ₘ (X ^ 2 - X - 1 : (ZMod n)[X]) = 0 := by
      rw [hab] at hr
      simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X] at hr
      have hind := eps_indep n ε hε (a := a) (b := b) (by rw [add_comm]; exact hr)
      rw [hab, hind.1, hind.2]
      simp
    exact (modByMonic_eq_zero_iff_dvd hQm).mp hzero

private lemma X_sub_one_dvd_F {n : ℕ} (hn : 0 < n) :
    (X - 1 : (ZMod n)[X]) ∣ ((X - 1) ^ n - (X ^ n - 1) : (ZMod n)[X]) := by
  have hroot : (((X - 1) ^ n - (X ^ n - 1) : (ZMod n)[X])).IsRoot 1 := by
    rw [Polynomial.IsRoot.def]
    simp [zero_pow hn.ne']
  simpa using (dvd_iff_isRoot (a := (1 : ZMod n))).mpr hroot

private lemma X_pow_five_sub_one_eq (n : ℕ) [Fact (Nat.Prime 5)] :
    (X ^ 5 - 1 : (ZMod n)[X]) = (X - 1) * cyclotomic 5 (ZMod n) := by
  have h := geom_sum_mul (X : (ZMod n)[X]) 5
  rw [← h, ← cyclotomic_prime (ZMod n) 5]
  ring

private lemma Phi_dvd (n : ℕ) [Fact (Nat.Prime 5)] :
    (cyclotomic 5 (ZMod n)) ∣ (X ^ 5 - 1 : (ZMod n)[X]) :=
  ⟨X - 1, by rw [X_pow_five_sub_one_eq]; ring⟩

private lemma isCoprime_of_sub_mul_isUnit {R : Type*} [CommRing R] {a b c : R}
    (h : IsUnit (a - b * c)) : IsCoprime a b := by
  obtain ⟨u, hu⟩ := h
  refine ⟨↑u⁻¹, -(↑u⁻¹ * c), ?_⟩
  rw [show (↑u⁻¹ : R) * a + -(↑u⁻¹ * c) * b = ↑u⁻¹ * (a - b * c) by ring, ← hu,
    Units.inv_mul]

private lemma isCoprime_X_sub_one_Phi (n : ℕ) [Fact (1 < n)] (h5 : n.Coprime 5) :
    IsCoprime (X - 1 : (ZMod n)[X]) (cyclotomic 5 (ZMod n)) := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h5u : IsUnit ((5 : ℕ) : ZMod n) := (ZMod.isUnit_iff_coprime 5 n).mpr h5.symm
  have hdvd : (X - 1 : (ZMod n)[X]) ∣ (cyclotomic 5 (ZMod n) - C 5) := by
    rw [show (X - 1 : (ZMod n)[X]) = X - C 1 by rw [C_1], dvd_iff_isRoot]
    simp [Polynomial.IsRoot, eval_one_cyclotomic_prime]
  obtain ⟨R, hR⟩ := hdvd
  have hdiff : (cyclotomic 5 (ZMod n)) - (X - 1) * R = C (5 : ZMod n) := by
    rw [← hR, sub_sub_cancel]
  have hunitC : IsUnit (C (5 : ZMod n) : (ZMod n)[X]) :=
    h5u.map (C : ZMod n →+* (ZMod n)[X])
  exact (isCoprime_of_sub_mul_isUnit (a := cyclotomic 5 (ZMod n)) (b := (X - 1 : (ZMod n)[X]))
    (c := R) (by rw [hdiff]; exact hunitC)).symm

private lemma hyp_iff_mk {n : ℕ} [Fact (1 < n)] (hn : 0 < n) (h5 : n.Coprime 5) :
    ((X ^ 5 - 1 : (ZMod n)[X]) ∣ ((X - 1) ^ n - (X ^ n - 1) : (ZMod n)[X])) ↔
      AdjoinRoot.mk (cyclotomic 5 (ZMod n)) ((X - 1) ^ n - (X ^ n - 1) : (ZMod n)[X]) = 0 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  constructor
  · intro h
    exact AdjoinRoot.mk_eq_zero.mpr ((Phi_dvd n).trans h)
  · intro h
    have hPhi : (cyclotomic 5 (ZMod n)) ∣ ((X - 1) ^ n - (X ^ n - 1) : (ZMod n)[X]) :=
      AdjoinRoot.mk_eq_zero.mp h
    have hX : (X - 1 : (ZMod n)[X]) ∣ ((X - 1) ^ n - (X ^ n - 1) : (ZMod n)[X]) :=
      X_sub_one_dvd_F hn
    have hmul := (isCoprime_X_sub_one_Phi n h5).mul_dvd hX hPhi
    rwa [← X_pow_five_sub_one_eq] at hmul

/-! ## Part 3: the main theorem -/

/-- The main theorem: for odd `n` coprime to `5`, Agrawal's hypothesis for `r = 5` is exactly
the exact form (`E5`) of the test, in terms of `Q = X² - X - 1`. -/
theorem hyp_five_iff {n : ℕ} (hn : Odd n) (h5 : n.Coprime 5) :
    (X ^ 5 - 1 : (ZMod n)[X]) ∣ ((X - 1) ^ n - (X ^ n - 1) : (ZMod n)[X]) ↔
    ((n % 5 = 1 → (X ^ 2 - X - 1 : (ZMod n)[X]) ∣ (X - 3) ^ ((n - 1) / 2) - 1) ∧
     (n % 5 = 4 → (X ^ 2 - X - 1 : (ZMod n)[X]) ∣ (X - 3) ^ ((n - 1) / 2) + 1) ∧
     (n % 5 = 2 → (X ^ 2 - X - 1 : (ZMod n)[X]) ∣ (X - 3) ^ ((n + 1) / 2) - (2 * X - 1)) ∧
     (n % 5 = 3 → (X ^ 2 - X - 1 : (ZMod n)[X]) ∣ (X - 3) ^ ((n + 1) / 2) + (2 * X - 1))) := by
  rcases eq_or_ne n 1 with h1 | h1
  · subst h1
    constructor
    · intro _
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro _
        refine ⟨0, ?_⟩
        rw [show (1 - 1) / 2 = 0 by norm_num, pow_zero, sub_self, mul_zero]
      · intro hh
        exact absurd hh (by norm_num)
      · intro hh
        exact absurd hh (by norm_num)
      · intro hh
        exact absurd hh (by norm_num)
    · intro _
      exact ⟨0, by simp⟩
  · have hnmod : n % 2 = 1 := Nat.odd_iff.mp hn
    have hnpos : 0 < n := by omega
    haveI : Fact (1 < n) := ⟨by omega⟩
    haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have hn5dvd : ¬ 5 ∣ n :=
      (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 5)).mp h5.symm
    have hn5 : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by
      have h0 : n % 5 ≠ 0 := fun h => hn5dvd (Nat.dvd_of_mod_eq_zero h)
      have hlt : n % 5 < 5 := Nat.mod_lt _ (by norm_num)
      omega
    -- name `ζ`, `θ = ζ³ - ζ²`, `ε = -(ζ² + ζ³)`, `θ' = ζ - ζ⁴` (opaque, with defining equations)
    obtain ⟨ζ, hζd⟩ : ∃ ζ : AdjoinRoot (cyclotomic 5 (ZMod n)),
        ζ = AdjoinRoot.root (cyclotomic 5 (ZMod n)) := ⟨_, rfl⟩
    obtain ⟨θ, hθd⟩ : ∃ θ : AdjoinRoot (cyclotomic 5 (ZMod n)), θ = ζ ^ 3 - ζ ^ 2 := ⟨_, rfl⟩
    obtain ⟨ε, hεd⟩ : ∃ ε : AdjoinRoot (cyclotomic 5 (ZMod n)), ε = -(ζ ^ 2 + ζ ^ 3) :=
      ⟨_, rfl⟩
    obtain ⟨θs, hθsd⟩ : ∃ θs : AdjoinRoot (cyclotomic 5 (ZMod n)), θs = ζ - ζ ^ 4 := ⟨_, rfl⟩
    have hε' : ε = -(AdjoinRoot.root (cyclotomic 5 (ZMod n)) ^ 2
        + AdjoinRoot.root (cyclotomic 5 (ZMod n)) ^ 3) := by rw [hεd, hζd]
    have hζ : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by rw [hζd]; exact root_sum n
    have hζ5 : ζ ^ 5 = 1 := zeta_pow_five hζ
    have hsq : θ ^ 2 = ε - 3 := by rw [hθd, hεd]; exact theta_sq hζ hζ5
    have hmulstar : θ * θs = 2 * ε - 1 := by
      rw [hθd, hθsd, hεd]; exact theta_mul_star hζ hζ5
    have hsub : ζ - 1 = ζ ^ 3 * θ := by rw [hθd]; exact zeta_sub_one hζ5
    have hθ : IsUnit θ := by
      have h5u : IsUnit (5 : AdjoinRoot (cyclotomic 5 (ZMod n))) := by
        have h := IsUnit.map (AdjoinRoot.of (cyclotomic 5 (ZMod n)))
          ((ZMod.isUnit_iff_coprime 5 n).mpr h5.symm)
        rwa [show (AdjoinRoot.of (cyclotomic 5 (ZMod n))) ((5 : ℕ)) =
          (5 : AdjoinRoot (cyclotomic 5 (ZMod n))) from map_natCast _ 5] at h
      rw [hθd]
      exact theta_unit hζ hζ5 h5u
    have h5n : ζ ^ (5 * n) = 1 := by
      rw [pow_mul, hζ5, one_pow]
    have hth : θ ^ n = (ε - 3) ^ ((n - 1) / 2) * θ := by
      have h := theta_pow hsq ((n - 1) / 2)
      rw [show 2 * ((n - 1) / 2) + 1 = n by omega] at h
      exact h
    have hnn : (n - 1) / 2 + 1 = (n + 1) / 2 := by omega
    -- the bridge between `(ζ-1)^n = ζ^n - 1` and the theta identity
    have hkey : (ζ - 1) ^ n = ζ ^ (3 * n) * θ ^ n := by
      rw [hsub, mul_pow, pow_mul]
    have toTE : (ζ - 1) ^ n = ζ ^ n - 1 → θ ^ n = ζ ^ (3 * n) - ζ ^ (2 * n) := by
      intro h
      have hA : ζ ^ (2 * n) * (ζ ^ (3 * n) * θ ^ n) = θ ^ n := by
        rw [← mul_assoc, ← pow_add, show 2 * n + 3 * n = 5 * n by ring, h5n, one_mul]
      have hB : ζ ^ (2 * n) * (ζ ^ n - 1) = ζ ^ (3 * n) - ζ ^ (2 * n) := by
        rw [mul_sub, mul_one, ← pow_add, show 2 * n + n = 3 * n by ring]
      rw [← hA, ← hB]
      exact congrArg (fun x => ζ ^ (2 * n) * x) (hkey.symm.trans h)
    have fromTE : θ ^ n = ζ ^ (3 * n) - ζ ^ (2 * n) → (ζ - 1) ^ n = ζ ^ n - 1 := by
      intro h
      have hB1 : ζ ^ (3 * n) * (ζ ^ (3 * n) - ζ ^ (2 * n)) = ζ ^ (6 * n) - ζ ^ (5 * n) := by
        rw [mul_sub]
        congr 1
        · rw [← pow_add, show 3 * n + 3 * n = 6 * n by ring]
        · rw [← pow_add, show 3 * n + 2 * n = 5 * n by ring]
      rw [hkey, h, hB1, h5n]
      congr 1
      rw [show 6 * n = n + 5 * n by ring, pow_add, h5n, mul_one]
    -- the four case equivalences
    have hcase1 : n % 5 = 1 →
        ((θ ^ n = ζ ^ (3 * n) - ζ ^ (2 * n))
          ↔ (X ^ 2 - X - 1 : (ZMod n)[X]) ∣ (X - 3) ^ ((n - 1) / 2) - 1) := by
      intro hc
      have h3 : 3 * n % 5 = 3 := by omega
      have h2 : 2 * n % 5 = 2 := by omega
      have hR : ζ ^ (3 * n) - ζ ^ (2 * n) = θ := by
        rw [pow_eq_pow_mod (3 * n) hζ5, pow_eq_pow_mod (2 * n) hζ5, h3, h2]
        exact hθd.symm
      have hev : eval₂ (AdjoinRoot.of (cyclotomic 5 (ZMod n))) ε
            ((X - 3) ^ ((n - 1) / 2) - 1)
          = (ε - 3) ^ ((n - 1) / 2) - 1 := by
        simp only [eval₂_sub, eval₂_pow, eval₂_one, eval₂_X]
        simp
      rw [hR, hth, Q_dvd_iff_eval n ε hε' _, hev, sub_eq_zero]
      constructor
      · intro hh
        exact (hθ.mul_left_inj (b := (ε - 3) ^ ((n - 1) / 2)) (c := 1)).1
          (by rw [one_mul]; exact hh)
      · intro hh
        rw [hh, one_mul]
    have hcase4 : n % 5 = 4 →
        ((θ ^ n = ζ ^ (3 * n) - ζ ^ (2 * n))
          ↔ (X ^ 2 - X - 1 : (ZMod n)[X]) ∣ (X - 3) ^ ((n - 1) / 2) + 1) := by
      intro hc
      have h3 : 3 * n % 5 = 2 := by omega
      have h2 : 2 * n % 5 = 3 := by omega
      have hR : ζ ^ (3 * n) - ζ ^ (2 * n) = -θ := by
        rw [pow_eq_pow_mod (3 * n) hζ5, pow_eq_pow_mod (2 * n) hζ5, h3, h2, hθd]
        ring
      have hev : eval₂ (AdjoinRoot.of (cyclotomic 5 (ZMod n))) ε
            ((X - 3) ^ ((n - 1) / 2) + 1)
          = (ε - 3) ^ ((n - 1) / 2) + 1 := by
        simp only [eval₂_add, eval₂_pow, eval₂_one, eval₂_X]
        simp
      rw [hR, hth, Q_dvd_iff_eval n ε hε' _, hev, add_eq_zero_iff_eq_neg]
      constructor
      · intro hh
        exact (hθ.mul_left_inj (b := (ε - 3) ^ ((n - 1) / 2)) (c := -1)).1
          (by rw [neg_one_mul]; exact hh)
      · intro hh
        rw [hh, neg_one_mul]
    have hcase2 : n % 5 = 2 →
        ((θ ^ n = ζ ^ (3 * n) - ζ ^ (2 * n))
          ↔ (X ^ 2 - X - 1 : (ZMod n)[X]) ∣ (X - 3) ^ ((n + 1) / 2) - (2 * X - 1)) := by
      intro hc
      have h3 : 3 * n % 5 = 1 := by omega
      have h2 : 2 * n % 5 = 4 := by omega
      have hR : ζ ^ (3 * n) - ζ ^ (2 * n) = θs := by
        rw [pow_eq_pow_mod (3 * n) hζ5, pow_eq_pow_mod (2 * n) hζ5, h3, h2, hθsd]
        ring
      have hstep : ((ε - 3) ^ ((n - 1) / 2) * θ = θs)
          ↔ (ε - 3) ^ ((n + 1) / 2) = 2 * ε - 1 := by
        constructor
        · intro hh
          have h2' := congrArg (fun x => x * θ) hh
          rw [mul_assoc, ← pow_two, hsq, ← pow_succ, hnn,
            mul_comm θs, hmulstar] at h2'
          exact h2'
        · intro hh
          have h2' : (ε - 3) ^ ((n - 1) / 2) * θ * θ = θs * θ := by
            rw [mul_assoc, ← pow_two, hsq, ← pow_succ, hnn, hh,
              mul_comm θs, hmulstar]
          exact hθ.mul_left_inj.1 h2'
      have hev : eval₂ (AdjoinRoot.of (cyclotomic 5 (ZMod n))) ε
            ((X - 3) ^ ((n + 1) / 2) - (2 * X - 1))
          = (ε - 3) ^ ((n + 1) / 2) - (2 * ε - 1) := by
        simp only [eval₂_sub, eval₂_pow, eval₂_one, eval₂_X, eval₂_mul]
        simp
      rw [hR, hth, Q_dvd_iff_eval n ε hε' _, hev, sub_eq_zero]
      exact hstep
    have hcase3 : n % 5 = 3 →
        ((θ ^ n = ζ ^ (3 * n) - ζ ^ (2 * n))
          ↔ (X ^ 2 - X - 1 : (ZMod n)[X]) ∣ (X - 3) ^ ((n + 1) / 2) + (2 * X - 1)) := by
      intro hc
      have h3 : 3 * n % 5 = 4 := by omega
      have h2 : 2 * n % 5 = 1 := by omega
      have hR : ζ ^ (3 * n) - ζ ^ (2 * n) = -θs := by
        rw [pow_eq_pow_mod (3 * n) hζ5, pow_eq_pow_mod (2 * n) hζ5, h3, h2, hθsd]
        ring
      have hstep : ((ε - 3) ^ ((n - 1) / 2) * θ = -θs)
          ↔ (ε - 3) ^ ((n + 1) / 2) = -(2 * ε - 1) := by
        constructor
        · intro hh
          have h2' := congrArg (fun x => x * θ) hh
          rw [mul_assoc, ← pow_two, hsq, ← pow_succ, hnn, neg_mul,
            mul_comm θs, hmulstar] at h2'
          exact h2'
        · intro hh
          have h2' : (ε - 3) ^ ((n - 1) / 2) * θ * θ = -θs * θ := by
            rw [mul_assoc, ← pow_two, hsq, ← pow_succ, hnn, hh, neg_mul,
              mul_comm θs, hmulstar]
          exact hθ.mul_left_inj.1 h2'
      have hev : eval₂ (AdjoinRoot.of (cyclotomic 5 (ZMod n))) ε
            ((X - 3) ^ ((n + 1) / 2) + (2 * X - 1))
          = (ε - 3) ^ ((n + 1) / 2) + (2 * ε - 1) := by
        simp only [eval₂_add, eval₂_sub, eval₂_pow, eval₂_one, eval₂_X, eval₂_mul]
        simp
      rw [hR, hth, Q_dvd_iff_eval n ε hε' _, hev, add_eq_zero_iff_eq_neg]
      exact hstep
    have h2mk : AdjoinRoot.mk (cyclotomic 5 (ZMod n)) ((X - 1) ^ n - (X ^ n - 1) : (ZMod n)[X])
        = (ζ - 1) ^ n - (ζ ^ n - 1) := by
      rw [hζd]
      simp only [map_sub, map_pow, AdjoinRoot.mk_X, map_one]
    constructor
    · intro hhyp
      have hmk : AdjoinRoot.mk (cyclotomic 5 (ZMod n))
          ((X - 1) ^ n - (X ^ n - 1) : (ZMod n)[X]) = 0 := (hyp_iff_mk hnpos h5).mp hhyp
      have hmain : (ζ - 1) ^ n = ζ ^ n - 1 :=
        sub_eq_zero.mp (h2mk.symm.trans hmk)
      have hTE := toTE hmain
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hc
        exact (hcase1 hc).mp hTE
      · intro hc
        exact (hcase4 hc).mp hTE
      · intro hc
        exact (hcase2 hc).mp hTE
      · intro hc
        exact (hcase3 hc).mp hTE
    · intro hbeta
      rcases hn5 with hc | hc | hc | hc
      · exact (hyp_iff_mk hnpos h5).mpr (by
          rw [h2mk, fromTE ((hcase1 hc).mpr (hbeta.1 hc)), sub_self])
      · exact (hyp_iff_mk hnpos h5).mpr (by
          rw [h2mk, fromTE ((hcase2 hc).mpr (hbeta.2.2.1 hc)), sub_self])
      · exact (hyp_iff_mk hnpos h5).mpr (by
          rw [h2mk, fromTE ((hcase3 hc).mpr (hbeta.2.2.2 hc)), sub_self])
      · exact (hyp_iff_mk hnpos h5).mpr (by
          rw [h2mk, fromTE ((hcase4 hc).mpr (hbeta.2.1 hc)), sub_self])

end

/-- The `n % 5 = 2` branch of the `r = 5` criterion. -/
theorem loc_of_mod_two {n : ℕ} (hn : Odd n) (h5 : n.Coprime 5) (hn2 : n % 5 = 2)
    (h : (X ^ 2 - X - 1 : (ZMod n)[X]) ∣ (X - 3) ^ ((n + 1) / 2) - (2 * X - 1)) :
    (X ^ 5 - 1 : (ZMod n)[X]) ∣ (X - 1) ^ n - (X ^ n - 1) :=
  (hyp_five_iff hn h5).mpr
    ⟨by intro hc; omega, by intro hc; omega, fun _ => h, by intro hc; omega⟩

/-- The `n % 5 = 3` branch of the `r = 5` criterion. -/
theorem loc_of_mod_three {n : ℕ} (hn : Odd n) (h5 : n.Coprime 5) (hn3 : n % 5 = 3)
    (h : (X ^ 2 - X - 1 : (ZMod n)[X]) ∣ (X - 3) ^ ((n + 1) / 2) + (2 * X - 1)) :
    (X ^ 5 - 1 : (ZMod n)[X]) ∣ (X - 1) ^ n - (X ^ n - 1) :=
  (hyp_five_iff hn h5).mpr
    ⟨by intro hc; omega, by intro hc; omega, by intro hc; omega, fun _ => h⟩

end AgrawalFive

namespace AgrawalFib

noncomputable section

private lemma monic_Q (n : ℕ) [Nontrivial (ZMod n)] : ((X ^ 2 - X - 1 : (ZMod n)[X])).Monic := by
  show (X ^ 2 - X - 1 : (ZMod n)[X]).Monic
  have h : (X ^ 2 - X - 1 : (ZMod n)[X]) = X ^ 2 - (X + C 1) := by rw [sub_sub, C_1]
  rw [h]
  refine Monic.sub_of_left (monic_X_pow 2) ?_
  rw [degree_X_add_C, degree_X_pow]
  norm_num

private lemma natDegree_Q (n : ℕ) [Nontrivial (ZMod n)] : ((X ^ 2 - X - 1 : (ZMod n)[X])).natDegree = 2 := by
  show (X ^ 2 - X - 1 : (ZMod n)[X]).natDegree = 2
  have h : (X ^ 2 - X - 1 : (ZMod n)[X]) = X ^ 2 - (X + C 1) := by rw [sub_sub, C_1]
  have hlt : (X + C 1 : (ZMod n)[X]).natDegree < (X ^ 2 : (ZMod n)[X]).natDegree := by
    rw [natDegree_X_add_C, natDegree_X_pow]
    norm_num
  rw [h, natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

private lemma eq_zero_of_dvd_of_natDegree_lt {R : Type*} [CommRing R] [Nontrivial R]
    {f p : R[X]} (hf : f.Monic) (h : f ∣ p) (hp : p.natDegree < f.natDegree) : p = 0 := by
  by_contra h0
  obtain ⟨q, rfl⟩ := h
  have hq : q ≠ 0 := by
    rintro rfl
    simp at h0
  have hmul := hf.natDegree_mul' hq
  omega

private lemma indep_root (n : ℕ) [Nontrivial (ZMod n)] {a b : ZMod n}
    (h : AdjoinRoot.of ((X ^ 2 - X - 1 : (ZMod n)[X])) a * AdjoinRoot.root ((X ^ 2 - X - 1 : (ZMod n)[X])) + AdjoinRoot.of ((X ^ 2 - X - 1 : (ZMod n)[X])) b = 0) :
    a = 0 ∧ b = 0 := by
  have hbridge : AdjoinRoot.mk ((X ^ 2 - X - 1 : (ZMod n)[X])) ((C a * X + C b : (ZMod n)[X]))
      = AdjoinRoot.of ((X ^ 2 - X - 1 : (ZMod n)[X])) a * AdjoinRoot.root ((X ^ 2 - X - 1 : (ZMod n)[X])) + AdjoinRoot.of ((X ^ 2 - X - 1 : (ZMod n)[X])) b := by
    simp only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  have hdvd : (X ^ 2 - X - 1 : (ZMod n)[X]) ∣ (C a * X + C b : (ZMod n)[X]) :=
    AdjoinRoot.mk_eq_zero.mp (by rw [hbridge]; exact h)
  have hdegp : (C a * X + C b : (ZMod n)[X]).natDegree ≤ 1 := by
    refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (natDegree_C_mul_le a X) ?_
      rw [natDegree_X]
    · rw [natDegree_C]
      exact Nat.zero_le 1
  have hzero := eq_zero_of_dvd_of_natDegree_lt (monic_Q n) hdvd (by rw [natDegree_Q]; omega)
  constructor
  · have hc := congrArg (fun p : (ZMod n)[X] => p.coeff 1) hzero
    simpa using hc
  · have hc := congrArg (fun p : (ZMod n)[X] => p.coeff 0) hzero
    simpa using hc

private lemma indep_one_sub_root (n : ℕ) [Nontrivial (ZMod n)] {a b : ZMod n}
    (h : AdjoinRoot.of ((X ^ 2 - X - 1 : (ZMod n)[X])) a * (1 - AdjoinRoot.root ((X ^ 2 - X - 1 : (ZMod n)[X]))) + AdjoinRoot.of ((X ^ 2 - X - 1 : (ZMod n)[X])) b = 0) :
    a = 0 ∧ b = 0 := by
  have h' : AdjoinRoot.of ((X ^ 2 - X - 1 : (ZMod n)[X])) (-a) * AdjoinRoot.root ((X ^ 2 - X - 1 : (ZMod n)[X])) + AdjoinRoot.of ((X ^ 2 - X - 1 : (ZMod n)[X])) (a + b) = 0 := by
    rw [map_neg, map_add]
    linear_combination h
  obtain ⟨h1, h2⟩ := indep_root n h'
  have ha : a = 0 := neg_eq_zero.mp h1
  refine ⟨ha, ?_⟩
  rw [ha, zero_add] at h2
  exact h2

/-- In a ring, `y ^ (k+1) = fib (k+1) * y + fib k` whenever `y ^ 2 = y + 1`. -/
private lemma pow_eq_fib_mul_add {S : Type*} [CommRing S] {y : S} (hy : y ^ 2 = y + 1) :
    ∀ k : ℕ, y ^ (k + 1) = (Nat.fib (k + 1) : S) * y + (Nat.fib k : S)
  | 0 => by simp
  | k + 1 => by
    have ih := pow_eq_fib_mul_add hy k
    calc y ^ (k + 1 + 1) = y ^ (k + 1) * y := pow_succ _ _
      _ = ((Nat.fib (k + 1) : S) * y + (Nat.fib k : S)) * y := by rw [ih]
      _ = (Nat.fib (k + 1) : S) * (y * y) + (Nat.fib k : S) * y := by ring
      _ = (Nat.fib (k + 1) : S) * (y + 1) + (Nat.fib k : S) * y := by rw [← pow_two, hy]
      _ = ((Nat.fib (k + 1) : S) + (Nat.fib k : S)) * y + (Nat.fib (k + 1) : S) := by ring
      _ = (Nat.fib (k + 2) : S) * y + (Nat.fib (k + 1) : S) := by
            have h2 : Nat.fib (k + 1) + Nat.fib k = Nat.fib (k + 2) := by
              rw [Nat.add_comm, ← Nat.fib_add_two]
            rw [← Nat.cast_add, h2]

private lemma natCast_zmod_of_mod {n s c : ℕ} (hs : s < c) (h : n % c = s) :
    (n : ZMod c) = ((s : ℕ) : ZMod c) :=
  (ZMod.natCast_eq_natCast_iff n s c).mpr (by show n % c = s % c; rw [h, Nat.mod_eq_of_lt hs])

private lemma zmod_five_facts :
    ((1 : ℕ) : ZMod 5) ≠ 0 ∧ ((4 : ℕ) : ZMod 5) ≠ 0 ∧ IsSquare ((1 : ℕ) : ZMod 5) ∧
      IsSquare ((4 : ℕ) : ZMod 5) ∧ ¬ IsSquare ((2 : ℕ) : ZMod 5) ∧ ¬ IsSquare ((3 : ℕ) : ZMod 5) :=
  ⟨by decide, by decide, ⟨1, by decide⟩, ⟨2, by decide⟩, by decide, by decide⟩

private lemma legendreSym_five_one {n : ℕ} [Fact (Nat.Prime 5)] (h : n % 5 = 1 ∨ n % 5 = 4) :
    legendreSym 5 n = 1 := by
  obtain ⟨h1, h4, s1, s4, -, -⟩ := zmod_five_facts
  rcases h with h | h
  · have hn : (n : ZMod 5) = ((1 : ℕ) : ZMod 5) := natCast_zmod_of_mod (by norm_num) h
    have hkey := legendreSym.eq_one_iff' 5 (a := n) (by rw [hn]; exact h1)
    rw [hkey, hn]
    exact s1
  · have hn : (n : ZMod 5) = ((4 : ℕ) : ZMod 5) := natCast_zmod_of_mod (by norm_num) h
    have hkey := legendreSym.eq_one_iff' 5 (a := n) (by rw [hn]; exact h4)
    rw [hkey, hn]
    exact s4

private lemma legendreSym_five_neg_one {n : ℕ} [Fact (Nat.Prime 5)] (h : n % 5 = 2 ∨ n % 5 = 3) :
    legendreSym 5 n = -1 := by
  obtain ⟨-, -, -, -, s2, s3⟩ := zmod_five_facts
  rcases h with h | h
  · have hn : (n : ZMod 5) = ((2 : ℕ) : ZMod 5) := natCast_zmod_of_mod (by norm_num) h
    have hkey := legendreSym.eq_neg_one_iff' 5 (a := n)
    rw [hkey, hn]
    exact s2
  · have hn : (n : ZMod 5) = ((3 : ℕ) : ZMod 5) := natCast_zmod_of_mod (by norm_num) h
    have hkey := legendreSym.eq_neg_one_iff' 5 (a := n)
    rw [hkey, hn]
    exact s3

private lemma fib_aux_plus {n : ℕ} [Fact (1 < n)] [Fact (Nat.Prime 5)] (hn : Odd n)
    (hsq : (AdjoinRoot.root ((X ^ 2 - X - 1 : (ZMod n)[X])) - 3) ^ (n - 1) = 1)
    (hk5 : (5 : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X]))) ^ ((n - 1) / 2) = ((legendreSym 5 n : ℤ) : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X]))))
    (hlst : ((legendreSym 5 n : ℤ) : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X]))) = 1)
    (hlstn : ((legendreSym 5 n : ℤ) : ZMod n) = 1)
    (hy : AdjoinRoot.root ((X ^ 2 - X - 1 : (ZMod n)[X])) ^ 2 = AdjoinRoot.root ((X ^ 2 - X - 1 : (ZMod n)[X])) + 1) :
    (Nat.fib n : ZMod n) = 1 ∧ (Nat.fib (n - 1) : ZMod n) = 0 := by
  have hnmod : n % 2 = 1 := Nat.odd_iff.mp hn
  let r : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X])) := AdjoinRoot.root ((X ^ 2 - X - 1 : (ZMod n)[X]))
  have hn2 : 2 ≤ n := by have h := Fact.out (p := 1 < n); omega
  have hy' : r ^ 2 = r + 1 := hy
  have hsq' : (r - 3) ^ (n - 1) = 1 := hsq
  have hz : (1 - r) ^ 2 = (1 - r) + 1 := by linear_combination hy'
  have hypow : (r - 3) ^ 2 = 5 * (1 - r) ^ 2 := by linear_combination -4 * hy'
  have hsplit : (r - 3) ^ (n - 1)
      = (5 : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X]))) ^ ((n - 1) / 2) * (1 - r) ^ (n - 1) := by
    rw [show n - 1 = 2 * ((n - 1) / 2) by omega, pow_mul, hypow, mul_pow, ← pow_mul,
      show 2 * ((n - 1) / 2) = n - 1 by omega]
  have hmul : (5 : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X]))) ^ ((n - 1) / 2) * (1 - r) ^ (n - 1) = 1 := by
    rw [← hsplit]; exact hsq'
  have hmul2 : ((legendreSym 5 n : ℤ) : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X]))) * (1 - r) ^ (n - 1) = 1 := by
    rw [← hk5]; exact hmul
  have hlst2 : ((legendreSym 5 n : ℤ) : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X])))
      * ((legendreSym 5 n : ℤ) : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X]))) = 1 := by
    rw [hlst]; norm_num
  have hzval : (1 - r) ^ (n - 1) = ((legendreSym 5 n : ℤ) : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X]))) := by
    have h := congrArg (fun t => ((legendreSym 5 n : ℤ) : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X]))) * t) hmul2
    rw [← mul_assoc, hlst2, one_mul, mul_one] at h
    exact h
  have hpow := pow_eq_fib_mul_add hz (n - 2)
  rw [show n - 2 + 1 = n - 1 by omega] at hpow
  have hlin : (Nat.fib (n - 1) : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X]))) * (1 - r)
      + (Nat.fib (n - 2) : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X])))
      - ((legendreSym 5 n : ℤ) : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X]))) = 0 := by
    rw [← hzval, ← hpow]; ring
  have c1 : (Nat.fib (n - 1) : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X])))
      = AdjoinRoot.of ((X ^ 2 - X - 1 : (ZMod n)[X])) ((Nat.fib (n - 1) : ZMod n)) :=
    (map_natCast (AdjoinRoot.of ((X ^ 2 - X - 1 : (ZMod n)[X]))) (Nat.fib (n - 1))).symm
  have c2 : (Nat.fib (n - 2) : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X])))
      = AdjoinRoot.of ((X ^ 2 - X - 1 : (ZMod n)[X])) ((Nat.fib (n - 2) : ZMod n)) :=
    (map_natCast (AdjoinRoot.of ((X ^ 2 - X - 1 : (ZMod n)[X]))) (Nat.fib (n - 2))).symm
  have c3 : ((legendreSym 5 n : ℤ) : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X])))
      = AdjoinRoot.of ((X ^ 2 - X - 1 : (ZMod n)[X])) (((legendreSym 5 n : ℤ) : ZMod n)) :=
    (map_intCast (AdjoinRoot.of ((X ^ 2 - X - 1 : (ZMod n)[X]))) (legendreSym 5 n)).symm
  have hfin : AdjoinRoot.of ((X ^ 2 - X - 1 : (ZMod n)[X])) (Nat.fib (n - 1)) * (1 - AdjoinRoot.root ((X ^ 2 - X - 1 : (ZMod n)[X])))
      + AdjoinRoot.of ((X ^ 2 - X - 1 : (ZMod n)[X])) (Nat.fib (n - 2) - (((legendreSym 5 n : ℤ) : ZMod n))) = 0 := by
    rw [map_sub, ← c1, ← c2, ← c3]
    linear_combination hlin
  obtain ⟨hf1, hf2⟩ := indep_one_sub_root n hfin
  have hf2' : (Nat.fib (n - 2) : ZMod n) = 1 := by
    rw [hlstn] at hf2
    exact sub_eq_zero.mp hf2
  refine ⟨?_, hf1⟩
  have hstep : (Nat.fib n : ZMod n)
      = (Nat.fib (n - 1) : ZMod n) + (Nat.fib (n - 2) : ZMod n) := by
    rw [show n = n - 2 + 2 by omega, Nat.fib_add_two]
    push_cast
    ring
  rw [hstep, hf1, hf2']
  ring

private lemma fib_aux_minus {n : ℕ} [Fact (1 < n)] [Fact (Nat.Prime 5)] (hn : Odd n) (hn5 : n % 5 ≠ 0)
    (hsq : (AdjoinRoot.root ((X ^ 2 - X - 1 : (ZMod n)[X])) - 3) ^ (n + 1) = 5)
    (hk5 : (5 : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X]))) ^ ((n - 1) / 2) = ((legendreSym 5 n : ℤ) : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X]))))
    (hlst : ((legendreSym 5 n : ℤ) : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X]))) = -1)
    (hlstn : ((legendreSym 5 n : ℤ) : ZMod n) = -1)
    (hy : AdjoinRoot.root ((X ^ 2 - X - 1 : (ZMod n)[X])) ^ 2 = AdjoinRoot.root ((X ^ 2 - X - 1 : (ZMod n)[X])) + 1) :
    (Nat.fib n : ZMod n) = -1 ∧ (Nat.fib (n + 1) : ZMod n) = 0 := by
  have hnmod : n % 2 = 1 := Nat.odd_iff.mp hn
  let r : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X])) := AdjoinRoot.root ((X ^ 2 - X - 1 : (ZMod n)[X]))
  have hn2 : 2 ≤ n := by have h := Fact.out (p := 1 < n); omega
  have hy' : r ^ 2 = r + 1 := hy
  have hsq' : (r - 3) ^ (n + 1) = (5 : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X]))) := hsq
  have hc5 : Nat.Coprime 5 n :=
    (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 5)).mpr
      (fun h => hn5 (Nat.dvd_iff_mod_eq_zero.mp h))
  have h5u : IsUnit (5 : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X]))) := by
    have h := IsUnit.map (AdjoinRoot.of ((X ^ 2 - X - 1 : (ZMod n)[X]))) ((ZMod.isUnit_iff_coprime 5 n).mpr hc5)
    rwa [show (AdjoinRoot.of ((X ^ 2 - X - 1 : (ZMod n)[X]))) ((5 : ℕ)) = (5 : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X]))) from map_natCast _ 5] at h
  have hz : (1 - r) ^ 2 = (1 - r) + 1 := by linear_combination hy'
  have hypow : (r - 3) ^ 2 = 5 * (1 - r) ^ 2 := by linear_combination -4 * hy'
  have hsplit : (r - 3) ^ (n + 1)
      = (5 : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X]))) ^ ((n + 1) / 2) * (1 - r) ^ (n + 1) := by
    rw [show n + 1 = 2 * ((n + 1) / 2) by omega, pow_mul, hypow, mul_pow, ← pow_mul,
      show 2 * ((n + 1) / 2) = n + 1 by omega]
  have hmul : (5 : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X]))) ^ ((n + 1) / 2) * (1 - r) ^ (n + 1) = 5 := by
    rw [← hsplit]; exact hsq'
  have hpow5 : (5 : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X]))) ^ ((n + 1) / 2)
      = (5 : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X]))) ^ ((n - 1) / 2) * 5 := by
    rw [show (n + 1) / 2 = (n - 1) / 2 + 1 by omega]
    exact pow_succ _ _
  have hmul1 : ((5 : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X]))) ^ ((n - 1) / 2) * 5) * (1 - r) ^ (n + 1) = 5 := by
    rw [← hpow5]; exact hmul
  have hmul2 : ((legendreSym 5 n : ℤ) : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X]))) * 5 * (1 - r) ^ (n + 1) = 5 := by
    rw [hk5] at hmul1
    exact hmul1
  have hcancel : ((legendreSym 5 n : ℤ) : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X]))) * (1 - r) ^ (n + 1) = 1 := by
    have h2 : (5 : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X])))
        * (((legendreSym 5 n : ℤ) : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X]))) * (1 - r) ^ (n + 1))
        = (5 : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X]))) * 1 := by
      rw [mul_one]
      linear_combination hmul2
    exact h5u.mul_right_inj.1 h2
  have hlst2 : ((legendreSym 5 n : ℤ) : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X])))
      * ((legendreSym 5 n : ℤ) : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X]))) = 1 := by
    rw [hlst]; norm_num
  have hzval : (1 - r) ^ (n + 1) = ((legendreSym 5 n : ℤ) : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X]))) := by
    have h := congrArg (fun t => ((legendreSym 5 n : ℤ) : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X]))) * t) hcancel
    rw [← mul_assoc, hlst2, one_mul, mul_one] at h
    exact h
  have hzval' : (1 - r) ^ (n + 1) = -1 := by
    rw [hzval, hlst]
  have hpow := pow_eq_fib_mul_add hz n
  have hlin : (Nat.fib (n + 1) : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X]))) * (1 - r)
      + ((Nat.fib n : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X]))) + 1) = 0 := by
    have h := hpow
    rw [hzval'] at h
    linear_combination -h
  have c1 : (Nat.fib (n + 1) : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X])))
      = AdjoinRoot.of ((X ^ 2 - X - 1 : (ZMod n)[X])) ((Nat.fib (n + 1) : ZMod n)) :=
    (map_natCast (AdjoinRoot.of ((X ^ 2 - X - 1 : (ZMod n)[X]))) (Nat.fib (n + 1))).symm
  have c2 : (Nat.fib n : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X])))
      = AdjoinRoot.of ((X ^ 2 - X - 1 : (ZMod n)[X])) ((Nat.fib n : ZMod n)) :=
    (map_natCast (AdjoinRoot.of ((X ^ 2 - X - 1 : (ZMod n)[X]))) (Nat.fib n)).symm
  have hfin : AdjoinRoot.of ((X ^ 2 - X - 1 : (ZMod n)[X])) (Nat.fib (n + 1)) * (1 - AdjoinRoot.root ((X ^ 2 - X - 1 : (ZMod n)[X])))
      + AdjoinRoot.of ((X ^ 2 - X - 1 : (ZMod n)[X])) (Nat.fib n + 1) = 0 := by
    rw [map_add, map_one, ← c1, ← c2]
    linear_combination hlin
  obtain ⟨hf1, hf2⟩ := indep_one_sub_root n hfin
  refine ⟨?_, hf1⟩
  rw [add_eq_zero_iff_eq_neg] at hf2
  exact hf2

/-- Task 2 of the step-4 plan: E5 for `r = 5` implies the Fibonacci conditions. -/
theorem fib_of_beta {n : ℕ} [Fact (Nat.Prime 5)] (hn : Odd n) (hn5 : n % 5 ≠ 0) (hbeta : ((n % 5 = 1 → (X ^ 2 - X - 1 : (ZMod n)[X]) ∣ (X - 3) ^ ((n - 1) / 2) - 1) ∧
      (n % 5 = 4 → (X ^ 2 - X - 1 : (ZMod n)[X]) ∣ (X - 3) ^ ((n - 1) / 2) + 1) ∧
      (n % 5 = 2 → (X ^ 2 - X - 1 : (ZMod n)[X]) ∣ (X - 3) ^ ((n + 1) / 2) - (2 * X - 1)) ∧
      (n % 5 = 3 → (X ^ 2 - X - 1 : (ZMod n)[X]) ∣ (X - 3) ^ ((n + 1) / 2) + (2 * X - 1))))
    (heul : (5 : ZMod n) ^ ((n - 1) / 2) = ((legendreSym 5 n : ℤ) : ZMod n)) :
    ((n % 5 = 1 ∨ n % 5 = 4) → (Nat.fib n : ZMod n) = 1 ∧ (Nat.fib (n - 1) : ZMod n) = 0) ∧
    ((n % 5 = 2 ∨ n % 5 = 3) → (Nat.fib n : ZMod n) = -1 ∧ (Nat.fib (n + 1) : ZMod n) = 0) := by
  rcases eq_or_ne n 1 with h1 | h1
  · subst h1
    refine ⟨?_, ?_⟩
    · intro _
      exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    · intro hc
      omega
  · have hnmod : n % 2 = 1 := Nat.odd_iff.mp hn
    have hnpos : 0 < n := by omega
    have hn2 : 2 ≤ n := by omega
    haveI : Fact (1 < n) := ⟨by omega⟩
    have hy : AdjoinRoot.root ((X ^ 2 - X - 1 : (ZMod n)[X])) ^ 2 = AdjoinRoot.root ((X ^ 2 - X - 1 : (ZMod n)[X])) + 1 := by
      have h0 : AdjoinRoot.mk ((X ^ 2 - X - 1 : (ZMod n)[X])) ((X ^ 2 - X - 1 : (ZMod n)[X])) = 0 := AdjoinRoot.mk_eq_zero.mpr dvd_rfl
      have h1 : AdjoinRoot.mk ((X ^ 2 - X - 1 : (ZMod n)[X])) ((X ^ 2 - X - 1 : (ZMod n)[X]))
          = AdjoinRoot.root ((X ^ 2 - X - 1 : (ZMod n)[X])) ^ 2 - AdjoinRoot.root ((X ^ 2 - X - 1 : (ZMod n)[X])) - 1 := by
        simp only [map_sub, map_pow, AdjoinRoot.mk_X, map_one]
      rw [h1] at h0
      linear_combination h0
    have hk5 : (5 : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X]))) ^ ((n - 1) / 2)
        = ((legendreSym 5 n : ℤ) : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X]))) := by
      have h := congrArg (fun z : ZMod n => AdjoinRoot.of ((X ^ 2 - X - 1 : (ZMod n)[X])) z) heul
      simp only [map_pow, map_natCast, map_intCast] at h
      exact h
    refine ⟨?_, ?_⟩
    · intro hc
      have hlstT : ((legendreSym 5 n : ℤ) : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X]))) = 1 := by
        rw [legendreSym_five_one hc]; norm_num
      have hlstn : ((legendreSym 5 n : ℤ) : ZMod n) = 1 := by
        rw [legendreSym_five_one hc]; norm_num
      rcases hc with hc | hc
      · have hk : (AdjoinRoot.root ((X ^ 2 - X - 1 : (ZMod n)[X])) - 3) ^ ((n - 1) / 2) = 1 := by
          have h0 : AdjoinRoot.mk ((X ^ 2 - X - 1 : (ZMod n)[X])) ((X - 3) ^ ((n - 1) / 2) - 1) = 0 :=
            AdjoinRoot.mk_eq_zero.mpr (hbeta.1 hc)
          have h0' : (AdjoinRoot.root ((X ^ 2 - X - 1 : (ZMod n)[X])) - 3) ^ ((n - 1) / 2) - 1 = 0 := by
            simpa only [map_sub, map_pow, AdjoinRoot.mk_X, map_one, map_ofNat] using h0
          exact sub_eq_zero.mp h0'
        have hsq : (AdjoinRoot.root ((X ^ 2 - X - 1 : (ZMod n)[X])) - 3) ^ (n - 1) = 1 := by
          rw [show n - 1 = 2 * ((n - 1) / 2) by omega, pow_mul', hk]
          norm_num
        exact fib_aux_plus hn hsq hk5 hlstT hlstn hy
      · have hk : (AdjoinRoot.root ((X ^ 2 - X - 1 : (ZMod n)[X])) - 3) ^ ((n - 1) / 2) = -1 := by
          have h0 : AdjoinRoot.mk ((X ^ 2 - X - 1 : (ZMod n)[X])) ((X - 3) ^ ((n - 1) / 2) + 1) = 0 :=
            AdjoinRoot.mk_eq_zero.mpr (hbeta.2.1 hc)
          have h0' : (AdjoinRoot.root ((X ^ 2 - X - 1 : (ZMod n)[X])) - 3) ^ ((n - 1) / 2) + 1 = 0 := by
            simpa only [map_add, map_sub, map_pow, AdjoinRoot.mk_X, map_one, map_ofNat] using h0
          exact add_eq_zero_iff_eq_neg.mp h0'
        have hsq : (AdjoinRoot.root ((X ^ 2 - X - 1 : (ZMod n)[X])) - 3) ^ (n - 1) = 1 := by
          rw [show n - 1 = 2 * ((n - 1) / 2) by omega, pow_mul', hk]
          norm_num
        exact fib_aux_plus hn hsq hk5 hlstT hlstn hy
    · intro hc
      have hlstT : ((legendreSym 5 n : ℤ) : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X]))) = -1 := by
        rw [legendreSym_five_neg_one hc]; norm_num
      have hlstn : ((legendreSym 5 n : ℤ) : ZMod n) = -1 := by
        rw [legendreSym_five_neg_one hc]; norm_num
      have hBsq : (5 : AdjoinRoot ((X ^ 2 - X - 1 : (ZMod n)[X]))) = (2 * AdjoinRoot.root ((X ^ 2 - X - 1 : (ZMod n)[X])) - 1) ^ 2 := by
        linear_combination -4 * hy
      rcases hc with hc | hc
      · have hk : (AdjoinRoot.root ((X ^ 2 - X - 1 : (ZMod n)[X])) - 3) ^ ((n + 1) / 2) = 2 * AdjoinRoot.root ((X ^ 2 - X - 1 : (ZMod n)[X])) - 1 := by
          have h0 : AdjoinRoot.mk ((X ^ 2 - X - 1 : (ZMod n)[X])) ((X - 3) ^ ((n + 1) / 2) - (2 * X - 1)) = 0 :=
            AdjoinRoot.mk_eq_zero.mpr (hbeta.2.2.1 hc)
          have h0' : (AdjoinRoot.root ((X ^ 2 - X - 1 : (ZMod n)[X])) - 3) ^ ((n + 1) / 2)
              - (2 * AdjoinRoot.root ((X ^ 2 - X - 1 : (ZMod n)[X])) - 1) = 0 := by
            simpa only [map_sub, map_mul, map_pow, AdjoinRoot.mk_X, map_one, map_ofNat] using h0
          exact sub_eq_zero.mp h0'
        have hsq : (AdjoinRoot.root ((X ^ 2 - X - 1 : (ZMod n)[X])) - 3) ^ (n + 1) = 5 := by
          rw [show n + 1 = 2 * ((n + 1) / 2) by omega, pow_mul', hk, ← hBsq]
        exact fib_aux_minus hn hn5 hsq hk5 hlstT hlstn hy
      · have hk : (AdjoinRoot.root ((X ^ 2 - X - 1 : (ZMod n)[X])) - 3) ^ ((n + 1) / 2) = -(2 * AdjoinRoot.root ((X ^ 2 - X - 1 : (ZMod n)[X])) - 1) := by
          have h0 : AdjoinRoot.mk ((X ^ 2 - X - 1 : (ZMod n)[X])) ((X - 3) ^ ((n + 1) / 2) + (2 * X - 1)) = 0 :=
            AdjoinRoot.mk_eq_zero.mpr (hbeta.2.2.2 hc)
          have h0' : (AdjoinRoot.root ((X ^ 2 - X - 1 : (ZMod n)[X])) - 3) ^ ((n + 1) / 2)
              + (2 * AdjoinRoot.root ((X ^ 2 - X - 1 : (ZMod n)[X])) - 1) = 0 := by
            simpa only [map_add, map_sub, map_mul, map_pow, AdjoinRoot.mk_X, map_one, map_ofNat] using h0
          exact add_eq_zero_iff_eq_neg.mp h0'
        have hsq : (AdjoinRoot.root ((X ^ 2 - X - 1 : (ZMod n)[X])) - 3) ^ (n + 1) = 5 := by
          rw [show n + 1 = 2 * ((n + 1) / 2) by omega, pow_mul', hk, neg_sq, ← hBsq]
        exact fib_aux_minus hn hn5 hsq hk5 hlstT hlstn hy

/-- **Task 2 of the step-4 plan.** The Fibonacci corollary of the `r = 5` hypothesis,
derived from `hyp_five_iff` (which supplies the exact `Q`-form of the test) and the Euler criterion
(`AgrawalEuler.euler_of_hyp`, base `5`). -/
theorem fib_of_hyp_five {n : ℕ} (hn : Odd n) (h5 : n.Coprime 5)
    (h : (X ^ 5 - 1 : (ZMod n)[X]) ∣ (X - 1) ^ n - (X ^ n - 1)) :
    ((n % 5 = 1 ∨ n % 5 = 4) → (Nat.fib n : ZMod n) = 1 ∧ (Nat.fib (n - 1) : ZMod n) = 0) ∧
    ((n % 5 = 2 ∨ n % 5 = 3) → (Nat.fib n : ZMod n) = -1 ∧ (Nat.fib (n + 1) : ZMod n) = 0) := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hn5 : n % 5 ≠ 0 := by
    intro h0
    exact (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 5)).mp h5.symm
      (Nat.dvd_iff_mod_eq_zero.mpr h0)
  have hbeta := (AgrawalFive.hyp_five_iff hn h5).mp h
  have heul5 := AgrawalEuler.euler_of_hyp (p := 5) (by norm_num : (5 : ℕ) ≠ 2) hn h5 h
  have hbase : (((-1) ^ ((5 - 1) / 2) * ((5 : ℕ) : ℤ) : ℤ) : ZMod n) = ((5 : ℕ) : ZMod n) := by
    norm_num
  rw [hbase] at heul5
  exact fib_of_beta hn hn5 hbeta heul5

end

end AgrawalFib
namespace AgrawalW5

private lemma fibMat_pow (n : ℕ) :
    (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) ^ (n + 1) = !![(Nat.fib (n + 2) : ℤ), (Nat.fib (n + 1) : ℤ);
                          (Nat.fib (n + 1) : ℤ), (Nat.fib n : ℤ)] := by
  induction n with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Nat.fib_add_two] <;> ring

private lemma exists_pisanoPeriod (m : ℕ) (hm : 1 ≤ m) :
    ∃ p : ℕ, 0 < p ∧ Nat.fib p % m = 0 ∧ Nat.fib (p + 1) % m = 1 % m := by
  let f : Fin (m * m + 1) → Fin m × Fin m := fun k =>
    (⟨Nat.fib k.val % m, Nat.mod_lt _ (by omega)⟩,
     ⟨Nat.fib (k.val + 1) % m, Nat.mod_lt _ (by omega)⟩)
  have hcard : Fintype.card (Fin m × Fin m) < Fintype.card (Fin (m * m + 1)) := by
    simp
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hne.symm heq.symm (by have := Fin.val_ne_of_ne hne; omega)
  have hmod0 : Nat.fib i.val % m = Nat.fib j.val % m := congr_arg (fun p => p.1.val) heq
  have hmod1 : Nat.fib (i.val + 1) % m = Nat.fib (j.val + 1) % m := congr_arg (fun p => p.2.val) heq
  have hback : ∀ a b : ℕ, a ≤ b →
      Nat.fib a % m = Nat.fib b % m →
      Nat.fib (a + 1) % m = Nat.fib (b + 1) % m →
      Nat.fib (b - a) % m = 0 ∧ Nat.fib (b - a + 1) % m = 1 % m := by
    intro a
    induction a with
    | zero =>
      intro b _ h0 h1
      simpa using And.intro h0.symm h1.symm
    | succ a ih =>
      intro b hab h0 h1
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0) with ⟨b', rfl⟩
      have hprev : Nat.fib a % m = Nat.fib b' % m := by
        have hstep : (Nat.fib a + Nat.fib (a + 1)) % m = (Nat.fib b' + Nat.fib (b' + 1)) % m := by
          rw [← Nat.fib_add_two, ← Nat.fib_add_two]; exact h1
        have h1' : (Nat.fib a % m + Nat.fib (a + 1) % m) % m =
            (Nat.fib b' % m + Nat.fib (b' + 1) % m) % m := by
          simpa [Nat.add_mod] using hstep
        rw [h0] at h1'
        have hlt1 : Nat.fib a % m < m := Nat.mod_lt _ (by omega)
        have hlt2 : Nat.fib b' % m < m := Nat.mod_lt _ (by omega)
        by_contra hne_ab
        have hd : ((Nat.fib a % m : ℤ) - (Nat.fib b' % m : ℤ)) % (m : ℤ) = 0 := by
          have hz : ((Nat.fib a % m + Nat.fib (b' + 1) % m : ℕ) : ℤ) % (m : ℤ) =
              ((Nat.fib b' % m + Nat.fib (b' + 1) % m : ℕ) : ℤ) % (m : ℤ) := by
            exact_mod_cast h1'
          have hsub : (((Nat.fib a % m + Nat.fib (b' + 1) % m : ℕ) : ℤ) -
              ((Nat.fib b' % m + Nat.fib (b' + 1) % m : ℕ) : ℤ)) % (m : ℤ) = 0 := by
            rw [Int.sub_emod, hz, sub_self, Int.zero_emod]
          have hsimp : ((Nat.fib a % m + Nat.fib (b' + 1) % m : ℕ) : ℤ) -
              ((Nat.fib b' % m + Nat.fib (b' + 1) % m : ℕ) : ℤ) =
              (Nat.fib a % m : ℤ) - (Nat.fib b' % m : ℤ) := by push_cast; ring
          rwa [hsimp] at hsub
        obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hd
        have hlt1z : (Nat.fib a : ℤ) % (m : ℤ) < (m : ℤ) := by
          have : ((Nat.fib a % m : ℕ) : ℤ) < (m : ℤ) := by exact_mod_cast hlt1
          simpa [Int.natCast_emod] using this
        have hlt2z : (Nat.fib b' : ℤ) % (m : ℤ) < (m : ℤ) := by
          have : ((Nat.fib b' % m : ℕ) : ℤ) < (m : ℤ) := by exact_mod_cast hlt2
          simpa [Int.natCast_emod] using this
        have h01 : (0 : ℤ) ≤ (Nat.fib a : ℤ) % (m : ℤ) := by
          have : (0 : ℤ) ≤ ((Nat.fib a % m : ℕ) : ℤ) := by positivity
          simpa [Int.natCast_emod] using this
        have h02 : (0 : ℤ) ≤ (Nat.fib b' : ℤ) % (m : ℤ) := by
          have : (0 : ℤ) ≤ ((Nat.fib b' % m : ℕ) : ℤ) := by positivity
          simpa [Int.natCast_emod] using this
        have hq0 : q = 0 := by nlinarith
        rw [hq0, mul_zero] at hq
        have heq_z : (Nat.fib a : ℤ) % (m : ℤ) = (Nat.fib b' : ℤ) % (m : ℤ) := by linarith
        have heq_nat : ((Nat.fib a % m : ℕ) : ℤ) = ((Nat.fib b' % m : ℕ) : ℤ) := by
          simpa [Int.natCast_emod] using heq_z
        exact hne_ab (by exact_mod_cast heq_nat)
      have hres := ih b' (by omega) hprev h0
      simpa [Nat.succ_sub_succ] using hres
  obtain ⟨h0, h1⟩ := hback i.val j.val (le_of_lt hlt) hmod0 hmod1
  exact ⟨j.val - i.val, by omega, h0, h1⟩

private lemma exists_fibEntry (m : ℕ) (hm : 1 ≤ m) :
    ∃ z : ℕ, 0 < z ∧ m ∣ Nat.fib z := by
  obtain ⟨p, hp0, hp1, _⟩ := exists_pisanoPeriod m hm
  exact ⟨p, hp0, Nat.dvd_of_mod_eq_zero hp1⟩

private lemma fibEntry_spec (m : ℕ) (hm : 1 ≤ m) :
    0 < (sInf { z : ℕ | 0 < z ∧ m ∣ Nat.fib z }) ∧ m ∣ Nat.fib (sInf { z : ℕ | 0 < z ∧ m ∣ Nat.fib z }) :=
  Nat.sInf_mem (exists_fibEntry m hm)

lemma dvd_fib_iff_fibEntry_dvd (m : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    m ∣ Nat.fib k ↔ (sInf { z : ℕ | 0 < z ∧ m ∣ Nat.fib z }) ∣ k := by
  constructor
  · intro hk
    have hz := fibEntry_spec m hm
    have hgcd : m ∣ Nat.fib (Nat.gcd k (sInf { z : ℕ | 0 < z ∧ m ∣ Nat.fib z })) := by
      rw [Nat.fib_gcd]; exact Nat.dvd_gcd hk hz.2
    have hpos : 0 < Nat.gcd k (sInf { z : ℕ | 0 < z ∧ m ∣ Nat.fib z }) := Nat.gcd_pos_of_pos_right k hz.1
    have hle : (sInf { z : ℕ | 0 < z ∧ m ∣ Nat.fib z }) ≤ Nat.gcd k (sInf { z : ℕ | 0 < z ∧ m ∣ Nat.fib z }) := Nat.sInf_le ⟨hpos, hgcd⟩
    have hge : Nat.gcd k (sInf { z : ℕ | 0 < z ∧ m ∣ Nat.fib z }) ≤ (sInf { z : ℕ | 0 < z ∧ m ∣ Nat.fib z }) := Nat.gcd_le_right k hz.1
    have heq : Nat.gcd k (sInf { z : ℕ | 0 < z ∧ m ∣ Nat.fib z }) = (sInf { z : ℕ | 0 < z ∧ m ∣ Nat.fib z }) := le_antisymm hge hle
    rw [← heq]; exact Nat.gcd_dvd_left k (sInf { z : ℕ | 0 < z ∧ m ∣ Nat.fib z })
  · intro hk
    exact dvd_trans (fibEntry_spec m hm).2 (Nat.fib_dvd _ _ hk)

lemma fibEntry_dvd_of_dvd {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hdm : d ∣ m) :
    (sInf { z : ℕ | 0 < z ∧ d ∣ Nat.fib z }) ∣ (sInf { z : ℕ | 0 < z ∧ m ∣ Nat.fib z }) :=
  (dvd_fib_iff_fibEntry_dvd d hd (sInf { z : ℕ | 0 < z ∧ m ∣ Nat.fib z })).mp (dvd_trans hdm (fibEntry_spec m hm).2)

private lemma fib_mul_prime_dvd (p r k : ℕ) (hp : p.Prime) (hr : 1 ≤ r) (hk : 1 ≤ k)
    (hdvd : p ^ r ∣ Nat.fib k) :
    p ^ (r + 1) ∣ Nat.fib (p * k) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
  have hFk : (p ^ r : ℤ) ∣ (Nat.fib (k' + 1) : ℤ) := Int.natCast_dvd_natCast.mpr hdvd
  rcases hFk with ⟨q, hq⟩
  let a : ℤ := (Nat.fib k' : ℤ)
  let B : Matrix (Fin 2) (Fin 2) ℤ := !![q, q; q, 0]
  have hMk : (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) ^ (k' + 1) = a • (1 : Matrix (Fin 2) (Fin 2) ℤ) + ((p : ℤ) ^ r) • B := by
    rw [fibMat_pow]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, a, B, Fin.isValue, ite_true, ite_false,
        Fin.zero_eta, Fin.mk_one, Fin.reduceEq, Nat.fib_add_two] <;> push_cast <;> linarith [hq]
  have hcomm : Commute (((p : ℤ) ^ r) • B) (a • (1 : Matrix (Fin 2) (Fin 2) ℤ)) := by
    rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_mul, mul_one, one_mul, smul_comm]
  have hpow : (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) ^ (p * (k' + 1)) =
      (((p : ℤ) ^ r) • B + a • (1 : Matrix (Fin 2) (Fin 2) ℤ)) ^ p := by
    rw [mul_comm, pow_mul, hMk, add_comm]
  rw [hcomm.add_pow] at hpow
  have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) hpow
  have hpk_pos : 1 ≤ p * (k' + 1) := Nat.mul_pos hp.pos (by omega)
  have hlhs : ((!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) ^ (p * (k' + 1))) 0 1 = (Nat.fib (p * (k' + 1)) : ℤ) := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : p * (k' + 1) ≠ 0) with ⟨m, hm⟩
    rw [hm, fibMat_pow]; simp
  rw [hlhs] at h01
  have hrhs_dvd : ((p : ℤ) ^ (r + 1)) ∣
      (∑ j ∈ Finset.range (p + 1),
        (((p : ℤ) ^ r) • B) ^ j *
        (a • (1 : Matrix (Fin 2) (Fin 2) ℤ)) ^ (p - j) *
        (p.choose j : Matrix (Fin 2) (Fin 2) ℤ)) 0 1 := by
    rw [Matrix.sum_apply]
    refine Finset.dvd_sum (fun j _ => ?_)
    have hnat : ∀ (M : Matrix (Fin 2) (Fin 2) ℤ) (n : ℕ),
        M * (n : Matrix (Fin 2) (Fin 2) ℤ) = (n : ℤ) • M := by
      intro M n
      induction n with
      | zero => simp
      | succ n ih =>
        push_cast
        rw [mul_add, mul_one, ih, add_smul, one_smul]
    have hterm : ((((p : ℤ) ^ r) • B) ^ j *
        (a • (1 : Matrix (Fin 2) (Fin 2) ℤ)) ^ (p - j) *
        (p.choose j : Matrix (Fin 2) (Fin 2) ℤ)) =
        (a ^ (p - j) * ((p : ℤ) ^ r) ^ j * (p.choose j : ℤ)) • (B ^ j) := by
      rw [_root_.smul_pow, _root_.smul_pow, one_pow, Matrix.smul_mul, Matrix.mul_smul, mul_one,
        hnat, smul_smul, smul_smul]
      congr 1; ring
    rw [hterm, Matrix.smul_apply, smul_eq_mul]
    by_cases hj0 : j = 0
    · subst hj0; simp
    · by_cases hj1 : j = 1
      · subst hj1
        rw [Nat.choose_one_right, pow_one]
        exact dvd_mul_of_dvd_left ⟨a ^ (p - 1), by rw [pow_succ]; ring⟩ _
      · have hj2 : 2 ≤ j := by omega
        have hle : r + 1 ≤ r * j := by nlinarith
        have hpow_dvd : ((p : ℤ) ^ (r + 1)) ∣ ((p : ℤ) ^ r) ^ j := by
          rw [← pow_mul]; exact pow_dvd_pow (p : ℤ) hle
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpow_dvd _) _) _
  rw [← h01] at hrhs_dvd
  exact Int.natCast_dvd_natCast.mp (by simpa using hrhs_dvd)

lemma fibEntry_prime_pow_dvd (p : ℕ) (hp : p.Prime) (e : ℕ) (he : 1 ≤ e) :
    (sInf { z : ℕ | 0 < z ∧ (p ^ e) ∣ Nat.fib z }) ∣ p ^ (e - 1) * (sInf { z : ℕ | 0 < z ∧ p ∣ Nat.fib z }) := by
  induction e with
  | zero => omega
  | succ e ih =>
    cases e with
    | zero => simp
    | succ e' =>
      have hprev : p ^ (e' + 1) ∣ Nat.fib (p ^ e' * (sInf { z : ℕ | 0 < z ∧ p ∣ Nat.fib z })) :=
        (dvd_fib_iff_fibEntry_dvd (p ^ (e' + 1)) (pow_pos hp.pos _) _).mpr (ih (by omega))
      have hpos : 1 ≤ p ^ e' * (sInf { z : ℕ | 0 < z ∧ p ∣ Nat.fib z }) :=
        Nat.mul_pos (pow_pos hp.pos _) (fibEntry_spec p hp.pos).1
      have hnext := fib_mul_prime_dvd p (e' + 1) (p ^ e' * (sInf { z : ℕ | 0 < z ∧ p ∣ Nat.fib z })) hp (by omega) hpos hprev
      have hmul : p * (p ^ e' * (sInf { z : ℕ | 0 < z ∧ p ∣ Nat.fib z })) = p ^ (e' + 1) * (sInf { z : ℕ | 0 < z ∧ p ∣ Nat.fib z }) := by rw [pow_succ']; ring
      rw [hmul] at hnext
      exact (dvd_fib_iff_fibEntry_dvd (p ^ (e' + 2)) (pow_pos hp.pos _) _).mp hnext

/-- **Non-squarefree W5.** If `q ^ 2 ∣ n` for an odd `n` satisfying the `r = 5`
hypothesis, then `q` is both Wall–Sun–Sun (`q ^ 2` divides `Nat.fib` of the entry point of `q`) and
Wieferich to base `5`.

This supersedes `wss_of_hyp_five`, which is the case `n = q ^ a`: there the
Fibonacci input `n ∣ Nat.fib (n + 1)` is replaced by the general
`n ∣ Nat.fib (n ± 1)` of Kayal–Saxena (`fib_of_hyp_five`), and the
Euler exponent `q ^ a - 1` by `n - 1`. -/
theorem wss_of_sq_dvd {q n : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hn : Odd n)
    (h5 : n.Coprime 5) (hq : q ^ 2 ∣ n)
    (h : (X ^ 5 - 1 : (ZMod n)[X]) ∣ (X - 1) ^ n - (X ^ n - 1)) :
    q ^ 2 ∣ Nat.fib (sInf { z : ℕ | 0 < z ∧ q ∣ Nat.fib z }) ∧ 5 ^ (q - 1) ≡ 1 [MOD q ^ 2] := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hqp : Nat.Prime q := Fact.out
  have hn1 : 1 ≤ n := by
    have := Nat.odd_iff.mp hn
    omega
  have hq2pos : 1 ≤ q ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 hqp.ne_zero)
  have h5n : ¬ 5 ∣ n := by
    intro hd
    have hg : 5 ∣ Nat.gcd n 5 := Nat.dvd_gcd hd (dvd_refl 5)
    rw [h5] at hg
    norm_num at hg
  have hn5 : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by
    have hlt : n % 5 < 5 := Nat.mod_lt _ (by norm_num)
    have hne : n % 5 ≠ 0 := fun h0 => h5n (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hfin := AgrawalFib.fib_of_hyp_five (n := n) hn h5 h
  -- Fibonacci half: the entry point of `q ^ 2` divides `n ∓ 1`, hence the entry point of `q`.
  have hmain : q ^ 2 ∣ Nat.fib (sInf { z : ℕ | 0 < z ∧ q ∣ Nat.fib z }) := by
    have hstep : ∀ z : ℕ, (z = n - 1 ∨ z = n + 1) → n ∣ Nat.fib z →
        q ^ 2 ∣ Nat.fib (sInf { z : ℕ | 0 < z ∧ q ∣ Nat.fib z }) := by
      intro z hz hfibz
      have h1 : (sInf { z : ℕ | 0 < z ∧ (q ^ 2) ∣ Nat.fib z }) ∣ z :=
        dvd_trans (fibEntry_dvd_of_dvd hq2pos hn1 hq)
          ((dvd_fib_iff_fibEntry_dvd n hn1 z).mp hfibz)
      have h2 : (sInf { z : ℕ | 0 < z ∧ (q ^ 2) ∣ Nat.fib z }) ∣ q * (sInf { z : ℕ | 0 < z ∧ q ∣ Nat.fib z }) := by
        simpa using fibEntry_prime_pow_dvd q hqp 2 (by norm_num)
      have hcop : Nat.Coprime (sInf { z : ℕ | 0 < z ∧ (q ^ 2) ∣ Nat.fib z }) q := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have hgz : Nat.gcd (sInf { z : ℕ | 0 < z ∧ (q ^ 2) ∣ Nat.fib z }) q ∣ z := Nat.dvd_trans (Nat.gcd_dvd_left _ _) h1
        have hgn : Nat.gcd (sInf { z : ℕ | 0 < z ∧ (q ^ 2) ∣ Nat.fib z }) q ∣ n :=
          Nat.dvd_trans (Nat.gcd_dvd_right _ _)
            (dvd_trans (dvd_pow_self q (by norm_num : 2 ≠ 0)) hq)
        have hg1 : Nat.gcd (sInf { z : ℕ | 0 < z ∧ (q ^ 2) ∣ Nat.fib z }) q ∣ 1 := by
          rcases hz with rfl | rfl
          · have hsub := Nat.dvd_sub hgn hgz
            rwa [show n - (n - 1) = 1 by omega] at hsub
          · have hsub := Nat.dvd_sub hgz hgn
            rwa [show n + 1 - n = 1 by omega] at hsub
        exact Nat.dvd_one.mp hg1
      have h3 : (sInf { z : ℕ | 0 < z ∧ (q ^ 2) ∣ Nat.fib z }) ∣ (sInf { z : ℕ | 0 < z ∧ q ∣ Nat.fib z }) :=
        Nat.Coprime.dvd_of_dvd_mul_left hcop h2
      exact (dvd_fib_iff_fibEntry_dvd (q ^ 2) hq2pos (sInf { z : ℕ | 0 < z ∧ q ∣ Nat.fib z })).mpr h3
    rcases hn5 with h1 | h1 | h1 | h1
    · exact hstep (n - 1) (Or.inl rfl)
        ((ZMod.natCast_eq_zero_iff _ n).mp (hfin.1 (Or.inl h1)).2)
    · exact hstep (n + 1) (Or.inr rfl)
        ((ZMod.natCast_eq_zero_iff _ n).mp (hfin.2 (Or.inl h1)).2)
    · exact hstep (n + 1) (Or.inr rfl)
        ((ZMod.natCast_eq_zero_iff _ n).mp (hfin.2 (Or.inr h1)).2)
    · exact hstep (n - 1) (Or.inl rfl)
        ((ZMod.natCast_eq_zero_iff _ n).mp (hfin.1 (Or.inr h1)).2)
  -- Wieferich half: Euler at `n`, reduced modulo `q ^ 2`, then an order argument.
  have hne5 : ((n : ℤ) : ZMod 5) ≠ 0 := by
    intro hc
    exact h5n ((ZMod.natCast_eq_zero_iff n 5).mp (by simpa using hc))
  have hleg := legendreSym.eq_one_or_neg_one (p := 5) (a := (n : ℤ)) hne5
  have heul := AgrawalEuler.euler_of_hyp (p := 5) (by norm_num : (5 : ℕ) ≠ 2) hn h5 h
  have hbase : ((((-1) ^ ((5 - 1) / 2) * ((5 : ℕ) : ℤ) : ℤ) : ZMod n)) = (5 : ZMod n) := by
    norm_num
  rw [hbase] at heul
  have hsq_n : (5 : ZMod n) ^ (n - 1) = 1 := by
    have h2 : 2 * ((n - 1) / 2) = n - 1 := by
      have := Nat.odd_iff.mp hn
      omega
    rw [← h2, pow_mul', heul]
    rcases hleg with hleg | hleg <;> rw [hleg] <;> norm_num
  have hsq_q2 : (5 : ZMod (q ^ 2)) ^ (n - 1) = 1 := by
    have h' := congrArg (ZMod.castHom hq (ZMod (q ^ 2))) hsq_n
    rw [map_pow, map_one] at h'
    rw [show (ZMod.castHom hq (ZMod (q ^ 2))) (5 : ZMod n) = (5 : ZMod (q ^ 2)) from
      map_natCast _ 5] at h'
    exact h'
  have h5q : Nat.Coprime 5 q := by
    refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr ?_
    intro hd
    exact hq5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hqp).mp hd).symm
  have hunit : IsUnit (5 : ZMod (q ^ 2)) :=
    (ZMod.isUnit_iff_coprime 5 (q ^ 2)).mpr (h5q.pow_right 2)
  have hd1 : orderOf (5 : ZMod (q ^ 2)) ∣ n - 1 :=
    orderOf_dvd_iff_pow_eq_one.mpr hsq_q2
  have htot : (5 : ZMod (q ^ 2)) ^ (q ^ 2).totient = 1 := by
    have h' := ZMod.pow_totient (n := q ^ 2) hunit.unit
    have h2 := congrArg (fun u : (ZMod (q ^ 2))ˣ => (u : ZMod (q ^ 2))) h'
    simp only [Units.val_pow_eq_pow_val, Units.val_one, IsUnit.unit_spec] at h2
    exact h2
  have hd2 : orderOf (5 : ZMod (q ^ 2)) ∣ (q ^ 2).totient :=
    orderOf_dvd_iff_pow_eq_one.mpr htot
  have htot' : (q ^ 2).totient = q * (q - 1) := by
    rw [Nat.totient_prime_pow hqp (by norm_num : 1 ≤ 2)]
    simp
  have hcop : Nat.Coprime (orderOf (5 : ZMod (q ^ 2))) q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hg1 : Nat.gcd (orderOf (5 : ZMod (q ^ 2))) q ∣ n - 1 :=
      Nat.dvd_trans (Nat.gcd_dvd_left _ _) hd1
    have hgn : Nat.gcd (orderOf (5 : ZMod (q ^ 2))) q ∣ n :=
      Nat.dvd_trans (Nat.gcd_dvd_right _ _)
        (dvd_trans (dvd_pow_self q (by norm_num : 2 ≠ 0)) hq)
    have hg : Nat.gcd (orderOf (5 : ZMod (q ^ 2))) q ∣ 1 := by
      have hsub := Nat.dvd_sub hgn hg1
      rwa [show n - (n - 1) = 1 by omega] at hsub
    exact Nat.dvd_one.mp hg
  have hd3 : orderOf (5 : ZMod (q ^ 2)) ∣ q - 1 := by
    have hd2' : orderOf (5 : ZMod (q ^ 2)) ∣ q * (q - 1) := by
      simpa [htot'] using hd2
    exact Nat.Coprime.dvd_of_dvd_mul_left hcop hd2'
  have h5pow : (5 : ZMod (q ^ 2)) ^ (q - 1) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp hd3
  have hnat : q ^ 2 ∣ 5 ^ (q - 1) - 1 := by
    have h' : ((5 ^ (q - 1) : ℕ) : ZMod (q ^ 2)) = ((1 : ℕ) : ZMod (q ^ 2)) := by
      push_cast
      simpa using h5pow
    have hmod := (ZMod.natCast_eq_natCast_iff (5 ^ (q - 1)) 1 (q ^ 2)).mp h'
    exact (Nat.modEq_iff_dvd' (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num)))).mp hmod.symm
  exact ⟨hmain,
    ((Nat.modEq_iff_dvd' (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num)))).mpr hnat).symm⟩

/-- Non-squarefree `r = 5` obstruction, stated with the rank of apparition
unfolded so that it can be used in the reduction. -/
theorem wss_of_sq_dvd_sInf {q n : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hn : Odd n)
    (h5 : n.Coprime 5) (hq : q ^ 2 ∣ n)
    (h : (X ^ 5 - 1 : (ZMod n)[X]) ∣ (X - 1) ^ n - (X ^ n - 1)) :
    q ^ 2 ∣ Nat.fib (sInf { z : ℕ | 0 < z ∧ q ∣ Nat.fib z }) ∧
      5 ^ (q - 1) ≡ 1 [MOD q ^ 2] := by
  exact wss_of_sq_dvd hq2 hq5 hn h5 hq h

end AgrawalW5



/-- `R3.H1` restricted to squarefree `n`: this is the Lenstra--Pomerance slice,
which their heuristic predicts to be false even for squarefree `n` at `r = 5`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ n.Prime → Odd n → Squarefree n →
    ((n % 5 = 2 → ¬ (X ^ 2 - X - 1 : (ZMod n)[X]) ∣
        (X - 3) ^ ((n + 1) / 2) - (2 * X - 1)) ∧
     (n % 5 = 3 → ¬ (X ^ 2 - X - 1 : (ZMod n)[X]) ∣
        (X - 3) ^ ((n + 1) / 2) + (2 * X - 1)))

/-- No odd prime `q ≠ 5` is simultaneously Wall--Sun--Sun and Wieferich to base `5`. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 →
    ¬ (q ^ 2 ∣ Nat.fib (sInf { z : ℕ | 0 < z ∧ q ∣ Nat.fib z }) ∧
       5 ^ (q - 1) ≡ 1 [MOD q ^ 2])

theorem main : H1 → H2 → OMA.R_wp_agrawal_s_conjecture_R1_H3_R3.H1 := by
  intro h1 h2 n hn hnp hodd
  by_cases hsf : Squarefree n
  · exact h1 n hn hnp hodd hsf
  · rw [Nat.squarefree_iff_prime_squarefree] at hsf
    push_neg at hsf
    obtain ⟨q, hqp, hq⟩ := hsf
    have hq2 : q ^ 2 ∣ n := by simpa [pow_two] using hq
    have hq2ne : q ≠ 2 := by
      rintro rfl
      have h2d : 2 ∣ n := dvd_trans (by norm_num : 2 ∣ 2 ^ 2) hq2
      have hmod := Nat.dvd_iff_mod_eq_zero.mp h2d
      have hoddmod := Nat.odd_iff.mp hodd
      omega
    haveI : Fact q.Prime := ⟨hqp⟩
    constructor
    · intro hn2 hdvd2
      have hn0 : n % 5 ≠ 0 := by omega
      have h5nd : ¬ 5 ∣ n := fun h5d => hn0 (Nat.dvd_iff_mod_eq_zero.mp h5d)
      have h5cop : n.Coprime 5 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr h5nd).symm
      have hq5ne : q ≠ 5 := by
        rintro rfl
        have h5d : 5 ∣ n := dvd_trans (by norm_num : 5 ∣ 5 ^ 2) hq2
        exact hn0 (Nat.dvd_iff_mod_eq_zero.mp h5d)
      have hloc := AgrawalFive.loc_of_mod_two hodd h5cop hn2 hdvd2
      exact h2 q hqp hq2ne hq5ne
        (AgrawalW5.wss_of_sq_dvd_sInf hq2ne hq5ne hodd h5cop hq2 hloc)
    · intro hn3 hdvd3
      have hn0 : n % 5 ≠ 0 := by omega
      have h5nd : ¬ 5 ∣ n := fun h5d => hn0 (Nat.dvd_iff_mod_eq_zero.mp h5d)
      have h5cop : n.Coprime 5 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr h5nd).symm
      have hq5ne : q ≠ 5 := by
        rintro rfl
        have h5d : 5 ∣ n := dvd_trans (by norm_num : 5 ∣ 5 ^ 2) hq2
        exact hn0 (Nat.dvd_iff_mod_eq_zero.mp h5d)
      have hloc := AgrawalFive.loc_of_mod_three hodd h5cop hn3 hdvd3
      exact h2 q hqp hq2ne hq5ne
        (AgrawalW5.wss_of_sq_dvd_sInf hq2ne hq5ne hodd h5cop hq2 hloc)

end OMA.R_wp_agrawal_s_conjecture_R1_H3_R3_H1_R1
