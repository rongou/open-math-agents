import OMAReductions.R_OeisA262813_conjecture_2_R1_H2_R1

-- Credit: @longvvy

/-!
# Proof of `OeisA262813.conjecture_2.R1.H2.R1.H1`

Proves the classical representation-count identity for the binary quadratic form `x ^ 2 + 2 * y ^ 2`
at `8 * r + 1` by establishing unique factorization in the Euclidean domain `ℤ[√-2]`, classifying
odd primes according to `ZMod.exists_sq_eq_neg_two_iff`, and matching the `z = 0` and `y = 0`
boundary terms with `sq r` and `sq (8 * r + 1)`.
-/

open Finset

namespace OeisA262813H1Proof

private abbrev Z2 := Zsqrtd (-2)

private lemma z2_norm_def (z : Z2) : z.norm = z.re ^ 2 + 2 * z.im ^ 2 := by
  simp only [Zsqrtd.norm_def]
  ring

private lemma z2_norm_nonneg (z : Z2) : 0 ≤ z.norm :=
  Zsqrtd.norm_nonneg (by decide) z

private lemma z2_norm_eq_zero {z : Z2} : z.norm = 0 ↔ z = 0 :=
  Zsqrtd.norm_eq_zero_iff (by decide) z

private lemma z2_norm_pos {z : Z2} : 0 < z.norm ↔ z ≠ 0 := by
  rw [lt_iff_le_and_ne, Ne, eq_comm, z2_norm_eq_zero]
  simp [z2_norm_nonneg]

private lemma z2_norm_pow (z : Z2) (n : ℕ) : (z ^ n).norm = z.norm ^ n :=
  (Zsqrtd.normMonoidHom (d := -2)).map_pow z n

private instance : Div Z2 :=
  ⟨fun x y => ⟨round ((x * star y).re / y.norm : ℚ), round ((x * star y).im / y.norm : ℚ)⟩⟩

private instance : Mod Z2 :=
  ⟨fun x y => x - y * (x / y)⟩

private lemma z2_div_def (x y : Z2) :
    x / y = ⟨round ((x * star y).re / y.norm : ℚ), round ((x * star y).im / y.norm : ℚ)⟩ :=
  rfl

private lemma z2_mod_def (x y : Z2) : x % y = x - y * (x / y) :=
  rfl

private lemma z2_norm_mod_lt (x : Z2) {y : Z2} (hy : y ≠ 0) : (x % y).norm < y.norm := by
  have hyN : (0 : ℤ) < y.norm := z2_norm_pos.mpr hy
  have hyQ : (0 : ℚ) < y.norm := by exact_mod_cast hyN
  let d : Z2 := x / y
  let u : Z2 := x * star y
  have hmul : (x - y * d) * star y = u - (y.norm : Z2) * d := by
    rw [sub_mul, mul_assoc, mul_comm d (star y), ← mul_assoc, ← Zsqrtd.norm_eq_mul_conj]
  have hnorm_mul : (x - y * d).norm * y.norm = (u - (y.norm : Z2) * d).norm := by
    calc (x - y * d).norm * y.norm
        = (x - y * d).norm * (star y).norm := by rw [Zsqrtd.norm_conj]
      _ = ((x - y * d) * star y).norm := (Zsqrtd.norm_mul _ _).symm
      _ = (u - (y.norm : Z2) * d).norm := by rw [hmul]
  have hre : |(u.re : ℚ) - (y.norm : ℚ) * (d.re : ℚ)| ≤ (y.norm : ℚ) / 2 := by
    have h1 : (u.re : ℚ) - (y.norm : ℚ) * (d.re : ℚ) =
        (y.norm : ℚ) * ((u.re : ℚ) / (y.norm : ℚ) - (d.re : ℚ)) := by
      field_simp [hyQ.ne']
    rw [h1, abs_mul, abs_of_pos hyQ]
    have hround : |(u.re : ℚ) / (y.norm : ℚ) - (round ((u.re : ℚ) / (y.norm : ℚ)) : ℚ)| ≤ 1 / 2 := by
      simpa using abs_sub_round ((u.re : ℚ) / (y.norm : ℚ))
    have hle : (y.norm : ℚ) * |(u.re : ℚ) / (y.norm : ℚ) - (d.re : ℚ)| ≤ (y.norm : ℚ) * (1 / 2) :=
      mul_le_mul_of_nonneg_left hround hyQ.le
    simpa [div_eq_mul_inv] using hle
  have him : |(u.im : ℚ) - (y.norm : ℚ) * (d.im : ℚ)| ≤ (y.norm : ℚ) / 2 := by
    have h1 : (u.im : ℚ) - (y.norm : ℚ) * (d.im : ℚ) =
        (y.norm : ℚ) * ((u.im : ℚ) / (y.norm : ℚ) - (d.im : ℚ)) := by
      field_simp [hyQ.ne']
    rw [h1, abs_mul, abs_of_pos hyQ]
    have hround : |(u.im : ℚ) / (y.norm : ℚ) - (round ((u.im : ℚ) / (y.norm : ℚ)) : ℚ)| ≤ 1 / 2 := by
      simpa using abs_sub_round ((u.im : ℚ) / (y.norm : ℚ))
    have hle : (y.norm : ℚ) * |(u.im : ℚ) / (y.norm : ℚ) - (d.im : ℚ)| ≤ (y.norm : ℚ) * (1 / 2) :=
      mul_le_mul_of_nonneg_left hround hyQ.le
    simpa [div_eq_mul_inv] using hle
  have hre_sq : ((u.re : ℚ) - (y.norm : ℚ) * (d.re : ℚ)) ^ 2 ≤ ((y.norm : ℚ) / 2) ^ 2 := by
    nlinarith [abs_le.mp hre]
  have him_sq : ((u.im : ℚ) - (y.norm : ℚ) * (d.im : ℚ)) ^ 2 ≤ ((y.norm : ℚ) / 2) ^ 2 := by
    nlinarith [abs_le.mp him]
  have hq : ((x - y * d).norm : ℚ) * (y.norm : ℚ) < (y.norm : ℚ) * (y.norm : ℚ) := by
    have heq : ((x - y * d).norm : ℚ) * (y.norm : ℚ) =
        ((u.re : ℚ) - (y.norm : ℚ) * (d.re : ℚ)) ^ 2 +
          2 * ((u.im : ℚ) - (y.norm : ℚ) * (d.im : ℚ)) ^ 2 := by
      exact_mod_cast (by
        rw [hnorm_mul, z2_norm_def]
        simp [Zsqrtd.re_sub, Zsqrtd.im_sub])
    rw [heq]
    nlinarith
  exact_mod_cast lt_of_mul_lt_mul_right hq hyQ.le

private lemma z2_natAbs_norm_mod_lt (x : Z2) {y : Z2} (hy : y ≠ 0) :
    (x % y).norm.natAbs < y.norm.natAbs :=
  Int.ofNat_lt.1 <| by
    rw [Int.natAbs_of_nonneg (z2_norm_nonneg _), Int.natAbs_of_nonneg (z2_norm_nonneg _)]
    exact z2_norm_mod_lt x hy

private lemma z2_norm_le_norm_mul_left (x : Z2) {y : Z2} (hy : y ≠ 0) :
    x.norm.natAbs ≤ (x * y).norm.natAbs := by
  rw [Zsqrtd.norm_mul, Int.natAbs_mul]
  exact le_mul_of_one_le_right (Nat.zero_le _) (Int.ofNat_le.1 (by
    rw [Int.natAbs_of_nonneg (z2_norm_nonneg _)]
    exact Int.add_one_le_of_lt (z2_norm_pos.mpr hy)))

private instance : Nontrivial Z2 := ⟨⟨0, 1, by decide⟩⟩

private instance : EuclideanDomain Z2 where
  quotient := (· / ·)
  remainder := (· % ·)
  quotient_zero := fun _ => by simp [z2_div_def]; rfl
  quotient_mul_add_remainder_eq := fun _ _ => by simp [z2_mod_def]
  r := fun a b => a.norm.natAbs < b.norm.natAbs
  r_wellFounded := (measure (Int.natAbs ∘ Zsqrtd.norm)).wf
  remainder_lt := z2_natAbs_norm_mod_lt
  mul_left_not_lt := fun a _ hb0 => not_lt_of_ge <| z2_norm_le_norm_mul_left a hb0

private lemma z2_isUnit_iff {z : Z2} : IsUnit z ↔ z.norm = 1 :=
  (Zsqrtd.norm_eq_one_iff' (by decide) z).symm

private lemma z2_unit_cases {z : Z2} (hz : IsUnit z) : z = 1 ∨ z = -1 := by
  have hn := z2_isUnit_iff.mp hz
  rw [z2_norm_def] at hn
  have him : z.im = 0 := by nlinarith
  have hre_sq : z.re ^ 2 = 1 := by nlinarith
  rcases sq_eq_one_iff.mp hre_sq with h | h
  · left; ext <;> simp [h, him]
  · right; ext <;> simp [h, him]

private def chi (d : ℕ) : ℤ :=
  if d % 8 = 1 ∨ d % 8 = 3 then 1 else if d % 8 = 5 ∨ d % 8 = 7 then -1 else 0

private lemma chi_mul (a b : ℕ) : chi (a * b) = chi a * chi b := by
  simp only [chi]
  rw [Nat.mul_mod]
  have ha := Nat.mod_lt a (by decide : 0 < 8)
  have hb := Nat.mod_lt b (by decide : 0 < 8)
  interval_cases (a % 8) <;> interval_cases (b % 8) <;> decide

private lemma chi_one : chi 1 = 1 := by decide

private lemma chi_pow (p i : ℕ) : chi (p ^ i) = chi p ^ i := by
  induction i with
  | zero => simp [chi_one]
  | succ i ih => rw [pow_succ, chi_mul, ih, pow_succ]

private lemma sum_divisors_chi_mul_prime_pow {p e k : ℕ} (hp : p.Prime) (hpk : ¬ p ∣ k) :
    ∑ d ∈ (p ^ e * k).divisors, chi d =
      (∑ i ∈ Finset.range (e + 1), chi p ^ i) * ∑ d ∈ k.divisors, chi d := by
  have hcop : (p ^ e).Coprime k := (hp.coprime_iff_not_dvd.mpr hpk).pow_left e
  have hsum : ∑ d ∈ (p ^ e * k).divisors, chi d =
      ∑ x ∈ (p ^ e).divisors ×ˢ k.divisors, chi (x.1 * x.2) := by
    symm
    refine Finset.sum_bij (fun x _ => x.1 * x.2) ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hab
      rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
      rw [Nat.mem_divisors] at ha hb ⊢
      exact ⟨Nat.mul_dvd_mul ha.1 hb.1, Nat.mul_ne_zero ha.2 hb.2⟩
    · rintro ⟨a₁, b₁⟩ hab₁ ⟨a₂, b₂⟩ hab₂ h
      rcases Finset.mem_product.mp hab₁ with ⟨ha₁, hb₁⟩
      rcases Finset.mem_product.mp hab₂ with ⟨ha₂, hb₂⟩
      rw [Nat.mem_divisors] at ha₁ hb₁ ha₂ hb₂
      have hc12 : a₁.Coprime b₂ := (hcop.coprime_dvd_left ha₁.1).coprime_dvd_right hb₂.1
      have hc21 : a₂.Coprime b₁ := (hcop.coprime_dvd_left ha₂.1).coprime_dvd_right hb₁.1
      have ha : a₁ = a₂ := Nat.dvd_antisymm
        (hc12.dvd_of_dvd_mul_right (h ▸ dvd_mul_right _ _))
        (hc21.dvd_of_dvd_mul_right (h.symm ▸ dvd_mul_right _ _))
      have hb : b₁ = b₂ := Nat.dvd_antisymm
        (hc21.symm.dvd_of_dvd_mul_left (h ▸ dvd_mul_left _ _))
        (hc12.symm.dvd_of_dvd_mul_left (h.symm ▸ dvd_mul_left _ _))
      exact Prod.ext ha hb
    · intro d hd
      rw [Nat.mem_divisors] at hd
      obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd.1
      have hpe : p ^ e ≠ 0 := left_ne_zero_of_mul hd.2
      have hk0 : k ≠ 0 := right_ne_zero_of_mul hd.2
      exact ⟨(a, b), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ha, hpe⟩,
        Nat.mem_divisors.mpr ⟨hb, hk0⟩⟩, rfl⟩
    · intro x _; rfl
  rw [hsum, Finset.sum_product]
  have hfactor : (∑ x ∈ (p ^ e).divisors, ∑ y ∈ k.divisors, chi (x * y)) =
      (∑ x ∈ (p ^ e).divisors, chi x) * ∑ y ∈ k.divisors, chi y := by
    simp_rw [chi_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hfactor]
  congr 1
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.Embedding.coeFn_mk]
  exact chi_pow p i

private noncomputable def solSet (m : ℕ) : Finset Z2 :=
  ((Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m).map
    ⟨fun p => (⟨p.1, p.2⟩ : Z2), fun p q h => by cases p; cases q; simpa [Zsqrtd.ext_iff] using h⟩).filter
    (fun z => z.norm = (m : ℤ))

private lemma mem_solSet {m : ℕ} {z : Z2} : z ∈ solSet m ↔ z.norm = (m : ℤ) := by
  simp only [solSet, Finset.mem_filter, Finset.mem_map, Finset.mem_product, Finset.mem_Icc,
    Prod.exists]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h
    have hbound : ∀ t : ℤ, t ^ 2 ≤ (m : ℤ) → -(m : ℤ) ≤ t ∧ t ≤ (m : ℤ) := by
      intro t ht
      by_cases hm0 : m = 0
      · subst hm0
        have ht0 : t = 0 := sq_eq_zero_iff.mp (le_antisymm ht (sq_nonneg t))
        exact ⟨by rw [ht0]; omega, by rw [ht0]; omega⟩
      · have hm1 : (1 : ℤ) ≤ m := by omega
        have hm2 : t ^ 2 ≤ (m : ℤ) ^ 2 := by nlinarith
        exact abs_le_of_sq_le_sq' hm2 (by positivity)
    refine ⟨⟨z.re, z.im, ⟨hbound z.re ?_, hbound z.im ?_⟩, Zsqrtd.ext rfl rfl⟩, h⟩
    · nlinarith [z2_norm_def z, sq_nonneg z.im]
    · nlinarith [z2_norm_def z, sq_nonneg z.re]

private lemma solSet_one_card : (solSet 1).card = 2 := by
  have h : solSet 1 = ({1, -1} : Finset Z2) := by
    ext z
    rw [mem_solSet]
    constructor
    · intro hz
      rcases z2_unit_cases (z2_isUnit_iff.mpr hz) with rfl | rfl <;> simp
    · intro hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact Zsqrtd.norm_one
      · obtain rfl := Finset.mem_singleton.mp hz
        simp
  rw [h]
  decide

private lemma inert_dvd_of_dvd_norm {p : ℕ} (hp : p.Prime) (hpmod : p % 8 = 5 ∨ p % 8 = 7)
    {z : Z2} (hdvd : (p : ℤ) ∣ z.norm) : (p : Z2) ∣ z := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hnsq : ¬ IsSquare (-2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_two_iff hp2]
    omega
  rw [← Int.cast_natCast (R := Z2) p, Zsqrtd.intCast_dvd]
  have hzmod : (z.re : ZMod p) ^ 2 + 2 * (z.im : ZMod p) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd z.norm p).mpr hdvd
    rw [z2_norm_def] at this
    push_cast at this
    exact this
  have him : (z.im : ZMod p) = 0 := by
    by_contra him0
    apply hnsq
    refine ⟨-(z.re : ZMod p) / (z.im : ZMod p), ?_⟩
    have hsq : (z.re : ZMod p) ^ 2 = -2 * (z.im : ZMod p) ^ 2 := by linear_combination hzmod
    field_simp [him0]
    linear_combination -hsq
  have hre : (z.re : ZMod p) = 0 := by
    rw [him] at hzmod
    simpa using hzmod
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd z.re p).mp hre,
         (ZMod.intCast_zmod_eq_zero_iff_dvd z.im p).mp him⟩

private lemma split_prime_exists {p : ℕ} (hp : p.Prime) (hpmod : p % 8 = 1 ∨ p % 8 = 3) :
    ∃ π : Z2, π.norm = p ∧ (p : Z2) = π * star π := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hp2_le := hp.two_le
  have hp3_nat : 3 ≤ p := by rcases hpmod with h | h <;> omega
  obtain ⟨x, hx⟩ := (ZMod.exists_sq_eq_neg_two_iff hp2).mpr hpmod
  let t : ℕ := x.val
  have ht_lt : t < p := x.val_lt
  have hpt : p ∣ t ^ 2 + 2 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    have hx' : (t : ZMod p) = x := ZMod.natCast_zmod_val x
    rw [hx', sq, ← hx]
    ring
  have hmul : ((t ^ 2 + 2 : ℕ) : Z2) = ⟨t, 1⟩ * ⟨t, -1⟩ := by
    ext <;> simp [sq]
  have ht_sq_lt : (t : ℤ) ^ 2 + 2 < (p : ℤ) * p := by
    have h2 : (t : ℤ) ≤ (p : ℤ) - 1 := by omega
    have ht0 : (0 : ℤ) ≤ t := Nat.cast_nonneg t
    have hp3 : (3 : ℤ) ≤ p := by exact_mod_cast hp3_nat
    have hsq : (t : ℤ) ^ 2 ≤ ((p : ℤ) - 1) ^ 2 := by nlinarith
    nlinarith
  have hnot_irr : ¬ Irreducible (p : Z2) := by
    intro hirr
    have hprime : Prime (p : Z2) := hirr.prime
    have hdvd : (p : Z2) ∣ ⟨t, 1⟩ * ⟨t, -1⟩ := by
      rw [← hmul]
      obtain ⟨q, hq⟩ := hpt
      exact ⟨q, by exact_mod_cast hq⟩
    have hnot1 : ¬ (p : Z2) ∣ ⟨t, 1⟩ := by
      rintro ⟨w, hw⟩
      have hn := congrArg Zsqrtd.norm hw
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_natCast, z2_norm_def] at hn
      have hw0 : w ≠ 0 := by
        rintro rfl
        have := congrArg Zsqrtd.im hw
        simp at this
      have hwn : 1 ≤ w.norm := z2_norm_pos.mpr hw0
      have h1 : (p : ℤ) * p ≤ (t : ℤ) ^ 2 + 2 := by
        calc (p : ℤ) * p ≤ (p : ℤ) * p * w.norm := le_mul_of_one_le_right (by positivity) hwn
          _ = (t : ℤ) ^ 2 + 2 := by linarith
      linarith
    have hnot2 : ¬ (p : Z2) ∣ ⟨t, -1⟩ := by
      rintro ⟨w, hw⟩
      have hn := congrArg Zsqrtd.norm hw
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_natCast, z2_norm_def] at hn
      have hw0 : w ≠ 0 := by
        rintro rfl
        have := congrArg Zsqrtd.im hw
        simp at this
      have hwn : 1 ≤ w.norm := z2_norm_pos.mpr hw0
      have h1 : (p : ℤ) * p ≤ (t : ℤ) ^ 2 + 2 := by
        calc (p : ℤ) * p ≤ (p : ℤ) * p * w.norm := le_mul_of_one_le_right (by positivity) hwn
          _ = (t : ℤ) ^ 2 + 2 := by linarith
      linarith
    rcases hprime.dvd_or_dvd hdvd with h | h
    · exact hnot1 h
    · exact hnot2 h
  have hpu : ¬ IsUnit (p : Z2) := by
    rw [z2_isUnit_iff, Zsqrtd.norm_natCast]
    nlinarith
  rw [irreducible_iff] at hnot_irr
  push Not at hnot_irr
  obtain ⟨a, b, hab, hau, hbu⟩ := hnot_irr hpu
  have han : a.norm.natAbs = p := by
    have hmuln : a.norm.natAbs * b.norm.natAbs = p ^ 2 := by
      zify
      rw [abs_of_nonneg (z2_norm_nonneg _), abs_of_nonneg (z2_norm_nonneg _),
        ← Zsqrtd.norm_mul, ← hab, Zsqrtd.norm_natCast, pow_two]
    have ha1 : a.norm.natAbs ≠ 1 := fun h => hau (Zsqrtd.norm_eq_one_iff.mp h)
    have hb1 : b.norm.natAbs ≠ 1 := fun h => hbu (Zsqrtd.norm_eq_one_iff.mp h)
    exact (hp.mul_eq_prime_sq_iff ha1 hb1).mp hmuln |>.1
  have han' : a.norm = p := by
    rw [← han, Int.natAbs_of_nonneg (z2_norm_nonneg _)]
  exact ⟨a, han', by rw [← Zsqrtd.norm_eq_mul_conj, han']; rfl⟩

private lemma prime_of_norm_prime {p : ℕ} (hp : p.Prime) {π : Z2} (hπ : π.norm = p) :
    Prime π := by
  rw [← irreducible_iff_prime]
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · rw [z2_isUnit_iff, hπ] at hu
    exact hp.ne_one (by exact_mod_cast hu)
  · have hm : a.norm.natAbs * b.norm.natAbs = p := by
      zify
      rw [abs_of_nonneg (z2_norm_nonneg _), abs_of_nonneg (z2_norm_nonneg _),
        ← Zsqrtd.norm_mul, ← hab, hπ]
    have hdvd : a.norm.natAbs ∣ p := ⟨b.norm.natAbs, hm.symm⟩
    rcases hp.eq_one_or_self_of_dvd _ hdvd with ha | ha
    · left; exact Zsqrtd.norm_eq_one_iff.mp ha
    · right
      have hb : b.norm.natAbs = 1 := by
        rw [ha] at hm
        exact Nat.mul_left_cancel hp.pos (hm.trans (mul_one p).symm)
      exact Zsqrtd.norm_eq_one_iff.mp hb

private lemma not_dvd_star_of_split {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {π : Z2}
    (hπ : π.norm = p) : ¬ π ∣ star π := by
  rintro ⟨u, hu⟩
  have hn : u.norm = 1 := by
    have := congrArg Zsqrtd.norm hu
    rw [Zsqrtd.norm_conj, Zsqrtd.norm_mul, hπ] at this
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    exact mul_left_cancel₀ hp0 (by linarith)
  rcases z2_unit_cases (z2_isUnit_iff.mpr hn) with rfl | rfl
  · rw [mul_one] at hu
    have him : π.im = 0 := by
      have := congrArg Zsqrtd.im hu
      simp at this
      omega
    have hsq : π.re ^ 2 = p := by
      have := hπ
      rw [z2_norm_def, him] at this
      linarith
    have hre_nat : π.re.natAbs ^ 2 = p := by
      zify; simpa [sq_abs] using hsq
    exact hp.not_isSquare ⟨π.re.natAbs, by linarith [sq (π.re.natAbs)]⟩
  · rw [mul_neg_one] at hu
    have hre : π.re = 0 := by
      have := congrArg Zsqrtd.re hu
      simp at this
      omega
    have hsq : 2 * π.im ^ 2 = p := by
      have := hπ
      rw [z2_norm_def, hre] at this
      linarith
    have h2dvd : 2 ∣ p := by
      refine ⟨π.im.natAbs ^ 2, ?_⟩
      zify
      simpa [sq_abs] using hsq.symm
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2dvd).symm

private lemma card_solSet_inert {p e k : ℕ} (hp : p.Prime) (hpmod : p % 8 = 5 ∨ p % 8 = 7)
    (hpk : ¬ p ∣ k) :
    ((solSet (p ^ e * k)).card : ℤ) =
      (∑ i ∈ Finset.range (e + 1), chi p ^ i) * ((solSet k).card : ℤ) := by
  have hchi : chi p = -1 := by
    simp only [chi]
    rcases hpmod with h | h <;> simp [h]
  rw [hchi]
  have hsum_neg : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i = if n % 2 = 0 then 1 else 0 := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more n ih _ =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have h1 : (-1 : ℤ) ^ (n + 1) + (-1 : ℤ) ^ (n + 2) = 0 := by
        rw [pow_succ _ (n + 1)]
        ring
      rw [add_assoc, h1, add_zero, show (n + 2) % 2 = n % 2 by omega]
  rw [hsum_neg]
  induction e using Nat.twoStepInduction with
  | zero =>
    simp
  | one =>
    simp only [pow_one, Nat.one_mod, one_ne_zero, ↓reduceIte, zero_mul, Nat.cast_eq_zero]
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro z hz
    rw [mem_solSet] at hz
    have hdvd : (p : ℤ) ∣ z.norm := by rw [hz]; push_cast; exact dvd_mul_right _ _
    obtain ⟨w, hw⟩ := inert_dvd_of_dvd_norm hp hpmod hdvd
    have hn := congrArg Zsqrtd.norm hw
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_natCast, hz] at hn
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hpkz : (p : ℤ) ∣ (k : ℤ) := ⟨w.norm, mul_left_cancel₀ hp0 (by push_cast at hn; linarith)⟩
    exact hpk (Int.natCast_dvd_natCast.mp hpkz)
  | more e ih _ =>
    have hmod : (e + 2) % 2 = e % 2 := by omega
    rw [hmod, ← ih]
    congr 1
    symm
    refine Finset.card_bij (fun w _ => (p : Z2) * w) ?_ ?_ ?_
    · intro w hw
      rw [mem_solSet] at hw ⊢
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_natCast, hw]
      push_cast
      rw [pow_add, pow_two]
      ring
    · intro w₁ _ w₂ _ h
      exact mul_left_cancel₀ (by exact_mod_cast hp.ne_zero) h
    · intro z hz
      rw [mem_solSet] at hz
      have hdvd : (p : ℤ) ∣ z.norm := by
        rw [hz]
        push_cast
        rw [pow_add, pow_two]
        exact ⟨(p : ℤ) * (p : ℤ) ^ e * k, by ring⟩
      obtain ⟨w, rfl⟩ := inert_dvd_of_dvd_norm hp hpmod hdvd
      refine ⟨w, mem_solSet.mpr ?_, rfl⟩
      have hn := hz
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_natCast] at hn
      have hp0 : (p : ℤ) * p ≠ 0 := by exact_mod_cast (Nat.mul_pos hp.pos hp.pos).ne'
      push_cast at hn ⊢
      rw [pow_add, pow_two] at hn
      exact mul_left_cancel₀ hp0 (by linear_combination hn)

private lemma card_solSet_split {p e k : ℕ} (hp : p.Prime) (hpmod : p % 8 = 1 ∨ p % 8 = 3)
    (hpk : ¬ p ∣ k) :
    ((solSet (p ^ e * k)).card : ℤ) =
      (∑ i ∈ Finset.range (e + 1), chi p ^ i) * ((solSet k).card : ℤ) := by
  have hchi : chi p = 1 := by simp [chi, hpmod]
  rw [hchi]
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  obtain ⟨π, hπ, hpπ⟩ := split_prime_exists hp hpmod
  have hp2 : p ≠ 2 := by omega
  have hπ_prime : Prime π := prime_of_norm_prime hp hπ
  have hsπ_prime : Prime (star π) := prime_of_norm_prime hp (by simpa using hπ)
  have hπ_not_star : ¬ π ∣ star π := not_dvd_star_of_split hp hp2 hπ
  have hsπ_not_π : ¬ star π ∣ π := by
    rintro ⟨u, hu⟩
    exact hπ_not_star ⟨star u, by simpa [star_mul, mul_comm] using congrArg star hu⟩
  have hcard : (solSet (p ^ e * k)).card = (Finset.range (e + 1) ×ˢ solSet k).card := by
    symm
    refine Finset.card_bij (fun x _ => π ^ x.1 * star π ^ (e - x.1) * x.2) ?_ ?_ ?_
    · rintro ⟨i, w⟩ hx
      rw [Finset.mem_product, Finset.mem_range] at hx
      rw [mem_solSet] at hx ⊢
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, z2_norm_pow, z2_norm_pow,
        Zsqrtd.norm_conj, hπ, hx.2, ← pow_add, show i + (e - i) = e by omega]
      push_cast
      rfl
    · rintro ⟨i, w₁⟩ hx₁ ⟨j, w₂⟩ hx₂ h
      rw [Finset.mem_product, Finset.mem_range] at hx₁ hx₂
      have hw₁ : w₁.norm = k := mem_solSet.mp hx₁.2
      have hw₂ : w₂.norm = k := mem_solSet.mp hx₂.2
      have hnotπ₁ : ¬ π ∣ w₁ := by
        rintro ⟨t, rfl⟩
        have hn := hw₁
        rw [Zsqrtd.norm_mul, hπ] at hn
        exact hpk (Int.natCast_dvd_natCast.mp ⟨t.norm, by linarith⟩)
      have hnotsπ₁ : ¬ star π ∣ w₁ := by
        rintro ⟨t, rfl⟩
        have hn := hw₁
        rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj, hπ] at hn
        exact hpk (Int.natCast_dvd_natCast.mp ⟨t.norm, by linarith⟩)
      have hij : i = j := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have heq : π ^ i * (star π ^ (e - j) * star π ^ (j - i)) * w₁ =
              (π ^ i * π ^ (j - i)) * star π ^ (e - j) * w₂ := by
            rw [← pow_add, show e - j + (j - i) = e - i by omega, ← pow_add,
              show i + (j - i) = j by omega]
            exact h
          have heq' : (π ^ i * star π ^ (e - j)) * (star π ^ (j - i) * w₁) =
              (π ^ i * star π ^ (e - j)) * (π ^ (j - i) * w₂) := by
            linear_combination heq
          have hc := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hπ_prime.ne_zero)
            (pow_ne_zero _ hsπ_prime.ne_zero)) heq'
          have hdvd : π ∣ star π ^ (j - i) * w₁ := by
            rw [hc]
            exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
          rcases hπ_prime.dvd_or_dvd hdvd with h1 | h1
          · exact hπ_not_star (hπ_prime.dvd_of_dvd_pow h1)
          · exact hnotπ₁ h1
        · have heq : (π ^ j * π ^ (i - j)) * star π ^ (e - i) * w₁ =
              π ^ j * (star π ^ (e - i) * star π ^ (i - j)) * w₂ := by
            rw [← pow_add, show j + (i - j) = i by omega, ← pow_add,
              show e - i + (i - j) = e - j by omega]
            exact h
          have heq' : (π ^ j * star π ^ (e - i)) * (π ^ (i - j) * w₁) =
              (π ^ j * star π ^ (e - i)) * (star π ^ (i - j) * w₂) := by
            linear_combination heq
          have hc := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hπ_prime.ne_zero)
            (pow_ne_zero _ hsπ_prime.ne_zero)) heq'
          have hdvd : star π ∣ π ^ (i - j) * w₁ := by
            rw [hc]
            exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
          rcases hsπ_prime.dvd_or_dvd hdvd with h1 | h1
          · exact hsπ_not_π (hsπ_prime.dvd_of_dvd_pow h1)
          · exact hnotsπ₁ h1
      subst hij
      have hc := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hπ_prime.ne_zero)
        (pow_ne_zero _ hsπ_prime.ne_zero)) h
      exact Prod.ext rfl hc
    · intro z hz
      rw [mem_solSet] at hz
      suffices ∀ (n : ℕ) (z : Z2), z.norm = ((p ^ n * k : ℕ) : ℤ) →
          ∃ i ≤ n, ∃ w : Z2, w.norm = k ∧ z = π ^ i * star π ^ (n - i) * w by
        obtain ⟨i, hi, w, hw, rfl⟩ := this e z hz
        exact ⟨(i, w), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), mem_solSet.mpr hw⟩, rfl⟩
      intro n
      induction n with
      | zero =>
        intro z hz'
        exact ⟨0, le_rfl, z, by simpa using hz', by simp⟩
      | succ n ih =>
        intro z hz'
        have hdvd : π ∣ z * star z := by
          rw [← Zsqrtd.norm_eq_mul_conj, hz']
          push_cast
          rw [pow_succ']
          have hp_dvd : π ∣ (p : Z2) := ⟨star π, hpπ⟩
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp_dvd _) _
        rcases hπ_prime.dvd_or_dvd hdvd with ⟨z', rfl⟩ | ⟨z', hz'eq⟩
        · have hz'n : z'.norm = ((p ^ n * k : ℕ) : ℤ) := by
            have hn := hz'
            rw [Zsqrtd.norm_mul, hπ] at hn
            have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
            exact mul_left_cancel₀ hp0 (by
              rw [hn, pow_succ']
              push_cast
              ring)
          obtain ⟨i, hi, w, hw, rfl⟩ := ih z' hz'n
          refine ⟨i + 1, by omega, w, hw, ?_⟩
          rw [show n + 1 - (i + 1) = n - i by omega, pow_succ']
          ring
        · have hz'eq2 : z = star π * star z' := by
            have := congrArg star hz'eq
            simpa [star_mul, star_star, mul_comm] using this
          rw [hz'eq2] at hz'
          have hz'n : (star z').norm = ((p ^ n * k : ℕ) : ℤ) := by
            have hn := hz'
            rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj, hπ] at hn
            have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
            exact mul_left_cancel₀ hp0 (by
              rw [hn, pow_succ']
              push_cast
              ring)
          obtain ⟨i, hi, w, hw, hweq⟩ := ih (star z') hz'n
          refine ⟨i, by omega, w, hw, ?_⟩
          rw [hz'eq2, hweq, show n + 1 - i = (n - i) + 1 by omega, pow_succ']
          ring
  rw [hcard, Finset.card_product, Finset.card_range]
  push_cast
  ring

private theorem card_solSet_eq (m : ℕ) (hm0 : 0 < m) (hm_odd : Odd m) :
    ((solSet m).card : ℤ) = 2 * ∑ d ∈ m.divisors, chi d := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      simp [solSet_one_card, chi_one]
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime hm1
    have hp_dvd : p ∣ m := Nat.minFac_dvd m
    have hp_odd : p ≠ 2 := by
      rintro h2
      exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr (h2 ▸ hp_dvd))) hm_odd
    let e := m.factorization p
    have he : 0 < e := hp.factorization_pos_of_dvd hm0.ne' hp_dvd
    let k := m / p ^ e
    have hpow_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
    have hm_eq : p ^ e * k = m := Nat.mul_div_cancel' hpow_dvd
    have hk0 : 0 < k := Nat.div_pos (Nat.le_of_dvd hm0 hpow_dvd) (pow_pos hp.pos e)
    have hk_lt : k < m := by
      have hgt : 1 < p ^ e := one_lt_pow₀ hp.one_lt he.ne'
      calc k = 1 * k := (one_mul k).symm
        _ < p ^ e * k := Nat.mul_lt_mul_of_pos_right hgt hk0
        _ = m := hm_eq
    have hk_odd : Odd k := hm_odd.of_dvd_nat (Nat.div_dvd_of_dvd hpow_dvd)
    have hpk : ¬ p ∣ k := Nat.not_dvd_ordCompl hp hm0.ne'
    have ihk := ih k hk_lt hk0 hk_odd
    rw [← hm_eq, sum_divisors_chi_mul_prime_pow hp hpk]
    have hpmod : (p % 8 = 1 ∨ p % 8 = 3) ∨ (p % 8 = 5 ∨ p % 8 = 7) := by
      have hp2 : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp_odd)
      omega
    rcases hpmod with hsplit | hinert
    · rw [card_solSet_split hp hsplit hpk, ihk]
      ring
    · rw [card_solSet_inert hp hinert hpk, ihk]
      ring

private def pAll (r : ℕ) : Finset (ℤ × ℕ) :=
  (Finset.Icc (-(r : ℤ)) r ×ˢ Finset.range (r + 1)).filter
    (fun p => (2 * (p.2 : ℤ) + 1) ^ 2 + 8 * p.1 ^ 2 = 8 * (r : ℤ) + 1)

private def pNat (r N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (N + 1) ×ˢ Finset.Ico 1 (N + 1)).filter
    (fun p => (2 * p.2 + 1) ^ 2 + 8 * p.1 ^ 2 = 8 * r + 1)

private lemma mem_pAll {r : ℕ} {p : ℤ × ℕ} :
    p ∈ pAll r ↔
      (-(r : ℤ) ≤ p.1 ∧ p.1 ≤ r) ∧ p.2 < r + 1 ∧
        (2 * (p.2 : ℤ) + 1) ^ 2 + 8 * p.1 ^ 2 = 8 * (r : ℤ) + 1 := by
  simp only [pAll, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
  tauto

private lemma mem_pNat {r N : ℕ} {p : ℕ × ℕ} :
    p ∈ pNat r N ↔
      p.1 < N + 1 ∧ (1 ≤ p.2 ∧ p.2 < N + 1) ∧ (2 * p.2 + 1) ^ 2 + 8 * p.1 ^ 2 = 8 * r + 1 := by
  simp only [pNat, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
  tauto

private lemma q_ypos_card_eq (r N : ℕ) (hrN : r ≤ N) :
    ((pNat r N).filter (fun p => 1 ≤ p.1)).card =
      ((pAll r).filter (fun p => 1 ≤ p.2 ∧ 0 < p.1)).card := by
  refine Finset.card_bij (fun p _ => ((p.1 : ℤ), p.2)) ?_ ?_ ?_
  · rintro ⟨y, z⟩ hp
    rw [Finset.mem_filter, mem_pNat] at hp
    rw [Finset.mem_filter, mem_pAll]
    dsimp only at hp ⊢
    have hyb : y ≤ r := by
      have h1 : y ^ 2 ≤ r := by nlinarith [hp.1.2.2]
      have h2 : y ≤ y ^ 2 := Nat.le_self_pow (by decide) y
      omega
    have hzb : z ≤ r := by nlinarith [hp.1.2.2]
    have heqZ : (2 * (z : ℤ) + 1) ^ 2 + 8 * (y : ℤ) ^ 2 = 8 * (r : ℤ) + 1 := by
      exact_mod_cast hp.1.2.2
    have hy_pos : (0 : ℤ) < (y : ℤ) := by exact_mod_cast hp.2
    have hy_le : (y : ℤ) ≤ (r : ℤ) := by exact_mod_cast hyb
    exact ⟨⟨⟨by omega, hy_le⟩, by omega, heqZ⟩, hp.1.2.1.1, hy_pos⟩
  · rintro ⟨y₁, z₁⟩ _ ⟨y₂, z₂⟩ _ h
    simp only [Prod.mk.injEq, Nat.cast_inj] at h
    exact Prod.ext h.1 h.2
  · rintro ⟨y, z⟩ hp
    rw [Finset.mem_filter, mem_pAll] at hp
    dsimp only at hp
    have hy_cast : ((y.toNat : ℕ) : ℤ) = y := Int.toNat_of_nonneg (by omega)
    have hz_nat : (2 * z + 1) ^ 2 + 8 * y.toNat ^ 2 = 8 * r + 1 := by
      zify; rw [hy_cast]; linarith [hp.1.2.2]
    have hy_le : y.toNat ≤ r := by
      have h1 : y.toNat ^ 2 ≤ r := by nlinarith
      have h2 : y.toNat ≤ y.toNat ^ 2 := Nat.le_self_pow (by decide) y.toNat
      omega
    have hz_le : z ≤ r := by nlinarith
    refine ⟨(y.toNat, z), ?_, Prod.ext hy_cast rfl⟩
    rw [Finset.mem_filter, mem_pNat]
    exact ⟨⟨by omega, ⟨hp.2.1, by omega⟩, hz_nat⟩, by omega⟩

private lemma p_z0_card (r : ℕ) :
    (((pAll r).filter (fun p => p.2 = 0)).card : ℤ) =
      if r = 0 then 1 else 2 * (if r.sqrt ^ 2 = r then 1 else 0) := by
  by_cases hr0 : r = 0
  · subst hr0
    have hset : (pAll 0).filter (fun p => p.2 = 0) = ({(0, 0)} : Finset (ℤ × ℕ)) := by
      ext ⟨y, z⟩
      rw [Finset.mem_filter, mem_pAll, Finset.mem_singleton, Prod.mk.injEq]
      dsimp only
      constructor
      · rintro ⟨⟨⟨_, _⟩, _, heq⟩, rfl⟩
        exact ⟨by nlinarith, rfl⟩
      · rintro ⟨rfl, rfl⟩
        norm_num
    rw [hset]
    simp
  · by_cases hsq : r.sqrt ^ 2 = r
    · have hpos_rt : 0 < r.sqrt := by
        by_contra h0
        have : r.sqrt = 0 := by omega
        rw [this] at hsq
        omega
      have hset : (pAll r).filter (fun p => p.2 = 0) =
          ({((r.sqrt : ℤ), 0), (-(r.sqrt : ℤ), 0)} : Finset (ℤ × ℕ)) := by
        ext ⟨y, z⟩
        rw [Finset.mem_filter, mem_pAll, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, Prod.mk.injEq]
        dsimp only
        constructor
        · rintro ⟨⟨⟨_, _⟩, _, heq⟩, rfl⟩
          norm_num at heq
          have hy2 : y ^ 2 = (r.sqrt : ℤ) ^ 2 := by
            zify at hsq
            linarith
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with h | h
          · left; exact ⟨h, rfl⟩
          · right; exact ⟨h, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · have hle : r.sqrt ≤ r := Nat.sqrt_le_self r
            have hleZ : (r.sqrt : ℤ) ≤ (r : ℤ) := by exact_mod_cast hle
            refine ⟨⟨⟨by omega, hleZ⟩, by omega, ?_⟩, rfl⟩
            zify at hsq; norm_num; linarith
          · have hle : r.sqrt ≤ r := Nat.sqrt_le_self r
            have hleZ : (r.sqrt : ℤ) ≤ (r : ℤ) := by exact_mod_cast hle
            refine ⟨⟨⟨by omega, by omega⟩, by omega, ?_⟩, rfl⟩
            zify at hsq; norm_num; linarith
      have hne : ((r.sqrt : ℤ), 0) ≠ (-(r.sqrt : ℤ), 0) := by
        intro h
        have := (Prod.mk.injEq _ _ _ _).mp h
        omega
      rw [hset, Finset.card_pair hne]
      simp [hr0, hsq]
    · have hset : (pAll r).filter (fun p => p.2 = 0) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        rintro ⟨y, z⟩ hp
        rw [Finset.mem_filter, mem_pAll] at hp
        dsimp only at hp
        rcases hp with ⟨hp1, rfl⟩
        norm_num at hp1
        have hy2 : y ^ 2 = (r : ℤ) := by linarith [hp1.2]
        apply hsq
        have hnat : y.natAbs ^ 2 = r := by zify; simpa [sq_abs] using hy2
        rw [← hnat, Nat.sqrt_eq']
      rw [hset]
      simp [hr0, hsq]

private lemma p_z1_y0_card (r : ℕ) :
    (((pAll r).filter (fun p => 1 ≤ p.2 ∧ p.1 = 0)).card : ℤ) =
      if r = 0 then 0 else if (8 * r + 1).sqrt ^ 2 = 8 * r + 1 then 1 else 0 := by
  by_cases hr0 : r = 0
  · subst hr0
    have hset : (pAll 0).filter (fun p => 1 ≤ p.2 ∧ p.1 = 0) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨y, z⟩ hp
      rw [Finset.mem_filter, mem_pAll] at hp
      dsimp only at hp
      nlinarith [hp.1.2.2, hp.2.1, hp.2.2]
    rw [hset]
    simp
  · by_cases hsq : (8 * r + 1).sqrt ^ 2 = 8 * r + 1
    · have hodd_rt : (8 * r + 1).sqrt % 2 = 1 := by
        by_contra h
        have : (8 * r + 1).sqrt % 2 = 0 := by omega
        obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero this
        rw [hm, mul_pow] at hsq
        omega
      let k0 := ((8 * r + 1).sqrt - 1) / 2
      have hk0_eq : 2 * k0 + 1 = (8 * r + 1).sqrt := by
        dsimp [k0]; omega
      have hk0_pos : 1 ≤ k0 := by
        have : 3 ≤ (8 * r + 1).sqrt := by
          by_contra h
          have hlt : (8 * r + 1).sqrt ≤ 2 := by omega
          have := Nat.pow_le_pow_left hlt 2
          omega
        omega
      have hset : (pAll r).filter (fun p => 1 ≤ p.2 ∧ p.1 = 0) =
          ({((0 : ℤ), k0)} : Finset (ℤ × ℕ)) := by
        ext ⟨y, z⟩
        rw [Finset.mem_filter, mem_pAll, Finset.mem_singleton, Prod.mk.injEq]
        dsimp only
        constructor
        · rintro ⟨⟨⟨_, _⟩, _, heq⟩, hz1, rfl⟩
          refine ⟨rfl, ?_⟩
          have hnat : (2 * z + 1) ^ 2 = 8 * r + 1 := by
            zify
            norm_num at heq
            linarith
          have hsq_eq : (2 * z + 1) ^ 2 = (2 * k0 + 1) ^ 2 := by rw [hnat, hk0_eq, hsq]
          have hlin : 2 * z + 1 = 2 * k0 + 1 := by nlinarith
          omega
        · rintro ⟨rfl, rfl⟩
          have hnat : (2 * k0 + 1) ^ 2 = 8 * r + 1 := by rw [hk0_eq, hsq]
          have hzb : k0 < r + 1 := by nlinarith
          exact ⟨⟨⟨by omega, by omega⟩, hzb, by norm_num; linarith⟩, hk0_pos, rfl⟩
      rw [hset]
      rw [if_neg hr0, if_pos hsq]
      simp
    · have hset : (pAll r).filter (fun p => 1 ≤ p.2 ∧ p.1 = 0) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        rintro ⟨y, z⟩ hp
        rw [Finset.mem_filter, mem_pAll] at hp
        dsimp only at hp
        rcases hp with ⟨hp1, hz1, rfl⟩
        apply hsq
        have hnat : (2 * z + 1) ^ 2 = 8 * r + 1 := by
          have heq := hp1.2.2
          zify
          norm_num at heq
          linarith
        rw [← hnat, Nat.sqrt_eq']
      rw [hset, Finset.card_empty, Nat.cast_zero, if_neg hr0, if_neg hsq]

end OeisA262813H1Proof

theorem OMA.solution : OMA.R_OeisA262813_conjecture_2_R1_H2_R1.H1 := by
  intro r N hrN
  dsimp only
  let chi : ℕ → ℤ := fun d => if d % 8 = 1 ∨ d % 8 = 3 then 1
    else if d % 8 = 5 ∨ d % 8 = 7 then -1 else 0
  let sq : ℕ → ℤ := fun k => if k.sqrt ^ 2 = k then 1 else 0
  have hodd : Odd (8 * r + 1) := ⟨4 * r, by ring⟩
  have hsol := OeisA262813H1Proof.card_solSet_eq (8 * r + 1) (by omega) hodd
  change ((OeisA262813H1Proof.solSet (8 * r + 1)).card : ℤ) =
    2 * ∑ d ∈ (8 * r + 1).divisors, chi d at hsol
  let S_pos := (OeisA262813H1Proof.solSet (8 * r + 1)).filter (fun z => 0 < z.re)
  let S_neg := (OeisA262813H1Proof.solSet (8 * r + 1)).filter (fun z => z.re < 0)
  have hdisj : Disjoint S_pos S_neg := by
    rw [Finset.disjoint_filter]
    intro z _ h1 h2
    omega
  have hunion : S_pos ∪ S_neg = OeisA262813H1Proof.solSet (8 * r + 1) := by
    ext z
    simp only [S_pos, S_neg, Finset.mem_union, Finset.mem_filter, OeisA262813H1Proof.mem_solSet]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have hne : z.re ≠ 0 := by
        intro hz0
        rw [OeisA262813H1Proof.z2_norm_def, hz0] at h
        omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨h, hlt⟩
      · exact Or.inl ⟨h, hgt⟩
  have hsym : S_pos.card = S_neg.card := by
    refine Finset.card_bij (fun z _ => ⟨-z.re, z.im⟩) ?_ ?_ ?_
    · intro z hz
      simp only [S_pos, S_neg, Finset.mem_filter, OeisA262813H1Proof.mem_solSet,
        OeisA262813H1Proof.z2_norm_def] at hz ⊢
      refine ⟨by linarith [hz.1], by omega⟩
    · intro z₁ _ z₂ _ h
      have h1 := congrArg Zsqrtd.re h
      have h2 := congrArg Zsqrtd.im h
      ext <;> simp_all
    · intro z hz
      simp only [S_pos, S_neg, Finset.mem_filter, OeisA262813H1Proof.mem_solSet,
        OeisA262813H1Proof.z2_norm_def] at hz ⊢
      refine ⟨⟨-z.re, z.im⟩, ⟨by linarith [hz.1], ?_⟩, by ext <;> simp⟩
      change 0 < -z.re
      omega
  have hS_pos : (S_pos.card : ℤ) = ∑ d ∈ (8 * r + 1).divisors, chi d := by
    have hc : (OeisA262813H1Proof.solSet (8 * r + 1)).card = 2 * S_pos.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj, ← hsym]
      omega
    rw [hc] at hsol
    omega
  have hpair_parity : ∀ z : OeisA262813H1Proof.Z2, z ∈ S_pos →
      ∃ y₀ : ℤ, ∃ k : ℕ, z.re = 2 * (k : ℤ) + 1 ∧ z.im = 2 * y₀ ∧
        (2 * (k : ℤ) + 1) ^ 2 + 8 * y₀ ^ 2 = 8 * (r : ℤ) + 1 := by
    intro z hz
    simp only [S_pos, Finset.mem_filter, OeisA262813H1Proof.mem_solSet,
      OeisA262813H1Proof.z2_norm_def] at hz
    have hre_odd : z.re % 2 = 1 := by
      by_contra h
      have hre_even : z.re % 2 = 0 := by omega
      obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero hre_even
      have hev : z.re ^ 2 + 2 * z.im ^ 2 = 2 * (2 * t ^ 2 + z.im ^ 2) := by
        rw [ht]; ring
      omega
    have hzpos : 0 < z.re := hz.2
    have hk_ex : ∃ k : ℕ, z.re = 2 * (k : ℤ) + 1 :=
      ⟨((z.re - 1) / 2).toNat, by omega⟩
    obtain ⟨k, hk⟩ := hk_ex
    have him_even : z.im % 2 = 0 := by
      rw [hk] at hz
      have hmod : (2 * (k : ℤ) + 1) ^ 2 = 4 * ((k : ℤ) * (k + 1)) + 1 := by ring
      have h2k : 2 ∣ (k : ℤ) * (k + 1) := by
        rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact ⟨m * (2 * m + 1), by subst hm; push_cast; ring⟩
        · exact ⟨(2 * m + 1) * (m + 1), by subst hm; push_cast; ring⟩
      obtain ⟨m, hm⟩ := h2k
      by_contra him_odd
      have him1 : z.im % 2 = 1 := by omega
      obtain ⟨s, hs⟩ : ∃ s : ℤ, z.im = 2 * s + 1 := ⟨(z.im - 1) / 2, by omega⟩
      have heq : (2 * (k : ℤ) + 1) ^ 2 + 2 * z.im ^ 2 =
          8 * m + 1 + 8 * (s * (s + 1)) + 2 := by
        rw [hmod, hm, hs]; ring
      omega
    obtain ⟨y₀, hy₀⟩ := Int.dvd_of_emod_eq_zero him_even
    refine ⟨y₀, k, hk, hy₀, ?_⟩
    rw [hk, hy₀] at hz
    have hz1 := hz.1
    push_cast at hz1
    linear_combination hz1
  have hS_eq_P : S_pos.card = (OeisA262813H1Proof.pAll r).card := by
    refine Finset.card_bij (fun z _ => (z.im / 2, ((z.re - 1) / 2).toNat)) ?_ ?_ ?_
    · intro z hz
      obtain ⟨y₀, k, hk, hy₀, heq⟩ := hpair_parity z hz
      rw [OeisA262813H1Proof.mem_pAll]
      have hy0_eq : z.im / 2 = y₀ := by rw [hy₀]; omega
      have hk_eq : ((z.re - 1) / 2).toNat = k := by rw [hk]; omega
      rw [hy0_eq, hk_eq]
      have hy_bnd : -(r : ℤ) ≤ y₀ ∧ y₀ ≤ (r : ℤ) := by
        have h1 : y₀ ^ 2 ≤ (r : ℤ) := by nlinarith
        by_cases hr0 : r = 0
        · subst hr0
          have h1' : y₀ ^ 2 ≤ 0 := by simpa using h1
          have hyz : y₀ = 0 := sq_eq_zero_iff.mp (le_antisymm h1' (sq_nonneg y₀))
          exact ⟨by rw [hyz]; omega, by rw [hyz]; omega⟩
        · have h2 : y₀ ^ 2 ≤ (r : ℤ) ^ 2 := by nlinarith
          exact abs_le_of_sq_le_sq' h2 (by positivity)
      have hk_bnd : k < r + 1 := by
        have : (k : ℤ) * (k + 1) ≤ 2 * (r : ℤ) := by nlinarith
        nlinarith
      exact ⟨hy_bnd, hk_bnd, heq⟩
    · intro z₁ hz₁ z₂ hz₂ h
      obtain ⟨y₁, k₁, hk₁, hy₁, _⟩ := hpair_parity z₁ hz₁
      obtain ⟨y₂, k₂, hk₂, hy₂, _⟩ := hpair_parity z₂ hz₂
      simp only [Prod.mk.injEq] at h
      have hy_eq : y₁ = y₂ := by
        have := h.1
        rw [hy₁, hy₂] at this
        omega
      have hk_eq : k₁ = k₂ := by
        have := h.2
        rw [hk₁, hk₂] at this
        omega
      ext
      · rw [hk₁, hk₂, hk_eq]
      · rw [hy₁, hy₂, hy_eq]
    · rintro ⟨y₀, k⟩ hp
      rw [OeisA262813H1Proof.mem_pAll] at hp
      refine ⟨⟨2 * (k : ℤ) + 1, 2 * y₀⟩, ?_, by simp⟩
      simp only [S_pos, Finset.mem_filter, OeisA262813H1Proof.mem_solSet,
        OeisA262813H1Proof.z2_norm_def]
      refine ⟨?_, by omega⟩
      push_cast
      linear_combination hp.2.2
  have hLHS_eq : (∑ y ∈ Finset.range (N + 1), ∑ z ∈ Finset.Ico 1 (N + 1),
      if (2 * z + 1) ^ 2 + 8 * y ^ 2 = 8 * r + 1 then 1 else 0) =
      (OeisA262813H1Proof.pNat r N).card := by
    simp only [OeisA262813H1Proof.pNat, Finset.card_filter, Finset.sum_product]
  rw [hLHS_eq, ← hS_pos, hS_eq_P]
  let P_z0 := (OeisA262813H1Proof.pAll r).filter (fun p => p.2 = 0)
  let P_z1_ypos := (OeisA262813H1Proof.pAll r).filter (fun p => 1 ≤ p.2 ∧ 0 < p.1)
  let P_z1_yneg := (OeisA262813H1Proof.pAll r).filter (fun p => 1 ≤ p.2 ∧ p.1 < 0)
  let P_z1_y0 := (OeisA262813H1Proof.pAll r).filter (fun p => 1 ≤ p.2 ∧ p.1 = 0)
  have hpart : (OeisA262813H1Proof.pAll r).card =
      P_z0.card + P_z1_ypos.card + P_z1_yneg.card + P_z1_y0.card := by
    have h1 : OeisA262813H1Proof.pAll r = P_z0 ∪ (P_z1_ypos ∪ (P_z1_yneg ∪ P_z1_y0)) := by
      ext ⟨y, z⟩
      simp only [P_z0, P_z1_ypos, P_z1_yneg, P_z1_y0, Finset.mem_union, Finset.mem_filter]
      by_cases hmem : (y, z) ∈ OeisA262813H1Proof.pAll r
      · simp only [hmem, true_and]
        rcases eq_or_ne z 0 with rfl | hz0
        · simp
        · rcases lt_trichotomy y 0 with hy | rfl | hy <;> simp <;> omega
      · simp [hmem]
    have hd1 : Disjoint P_z0 (P_z1_ypos ∪ (P_z1_yneg ∪ P_z1_y0)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [P_z0, P_z1_ypos, P_z1_yneg, P_z1_y0, Finset.mem_union, Finset.mem_filter] at hp1 hp2
      rcases hp2 with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> omega
    have hd2 : Disjoint P_z1_ypos (P_z1_yneg ∪ P_z1_y0) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [P_z1_ypos, P_z1_yneg, P_z1_y0, Finset.mem_union, Finset.mem_filter] at hp1 hp2
      rcases hp2 with ⟨_, _, h2⟩ | ⟨_, _, h2⟩ <;> omega
    have hd3 : Disjoint P_z1_yneg P_z1_y0 := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2
      omega
    rw [h1, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd3]
    ring
  have hP_sym : P_z1_ypos.card = P_z1_yneg.card := by
    refine Finset.card_bij (fun p _ => (-p.1, p.2)) ?_ ?_ ?_
    · rintro ⟨y, z⟩ hp
      rw [Finset.mem_filter, OeisA262813H1Proof.mem_pAll] at hp
      rw [Finset.mem_filter, OeisA262813H1Proof.mem_pAll]
      exact ⟨⟨⟨by omega, by omega⟩, hp.1.2.1, by linear_combination hp.1.2.2⟩,
        hp.2.1, by omega⟩
    · rintro ⟨y₁, z₁⟩ _ ⟨y₂, z₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      ext <;> omega
    · rintro ⟨y, z⟩ hp
      rw [Finset.mem_filter, OeisA262813H1Proof.mem_pAll] at hp
      refine ⟨(-y, z), ?_, by simp⟩
      rw [Finset.mem_filter, OeisA262813H1Proof.mem_pAll]
      exact ⟨⟨⟨by omega, by omega⟩, hp.1.2.1, by linear_combination hp.1.2.2⟩,
        hp.2.1, by omega⟩
  let Q_y0 := (OeisA262813H1Proof.pNat r N).filter (fun p => p.1 = 0)
  let Q_ypos := (OeisA262813H1Proof.pNat r N).filter (fun p => 1 ≤ p.1)
  have hQpart : (OeisA262813H1Proof.pNat r N).card = Q_y0.card + Q_ypos.card := by
    have h1 : OeisA262813H1Proof.pNat r N = Q_y0 ∪ Q_ypos := by
      ext ⟨y, z⟩
      simp only [Q_y0, Q_ypos, Finset.mem_union, Finset.mem_filter]
      by_cases hmem : (y, z) ∈ OeisA262813H1Proof.pNat r N
      · simp only [hmem, true_and]
        rcases eq_or_ne y 0 with rfl | hy0 <;> (simp; try omega)
      · simp [hmem]
    have hd : Disjoint Q_y0 Q_ypos := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2
      omega
    rw [h1, Finset.card_union_of_disjoint hd]
  have hQy0_eq : Q_y0.card = P_z1_y0.card := by
    refine Finset.card_bij (fun p _ => ((0 : ℤ), p.2)) ?_ ?_ ?_
    · rintro ⟨y, z⟩ hp
      rw [Finset.mem_filter, OeisA262813H1Proof.mem_pNat] at hp
      rw [Finset.mem_filter, OeisA262813H1Proof.mem_pAll]
      dsimp only at hp ⊢
      have hy0 : y = 0 := hp.2
      have hzb : z ≤ r := by nlinarith [hp.1.2.2]
      have hz_nat : (2 * z + 1) ^ 2 = 8 * r + 1 := by
        have heq := hp.1.2.2
        rw [hy0] at heq
        norm_num at heq
        exact heq
      have hz_int : (2 * (z : ℤ) + 1) ^ 2 + 8 * (0 : ℤ) ^ 2 = 8 * (r : ℤ) + 1 := by
        norm_num
        exact_mod_cast hz_nat
      exact ⟨⟨⟨by omega, by omega⟩, by omega, hz_int⟩, hp.1.2.1.1, rfl⟩
    · rintro ⟨y₁, z₁⟩ hp₁ ⟨y₂, z₂⟩ hp₂ h
      rw [Finset.mem_filter] at hp₁ hp₂
      simp only [Prod.mk.injEq] at h
      ext <;> omega
    · rintro ⟨y, z⟩ hp
      rw [Finset.mem_filter, OeisA262813H1Proof.mem_pAll] at hp
      dsimp only at hp
      have hy0 : y = 0 := hp.2.2
      subst hy0
      have hz_nat : (2 * z + 1) ^ 2 = 8 * r + 1 := by
        have heq := hp.1.2.2
        zify
        norm_num at heq
        linarith
      have hz_nat' : (2 * z + 1) ^ 2 + 8 * 0 ^ 2 = 8 * r + 1 := by
        linarith [hz_nat]
      have hz_le : z ≤ r := by nlinarith
      refine ⟨(0, z), ?_, rfl⟩
      rw [Finset.mem_filter, OeisA262813H1Proof.mem_pNat]
      exact ⟨⟨by omega, ⟨hp.2.1, by omega⟩, hz_nat'⟩, rfl⟩
  have hQypos_eq : Q_ypos.card = P_z1_ypos.card :=
    OeisA262813H1Proof.q_ypos_card_eq r N hrN
  have hP_z0_card : (P_z0.card : ℤ) = if r = 0 then 1 else 2 * sq r :=
    OeisA262813H1Proof.p_z0_card r
  have hQ_y0_card : (P_z1_y0.card : ℤ) = if r = 0 then 0 else sq (8 * r + 1) :=
    OeisA262813H1Proof.p_z1_y0_card r
  rw [hQpart, hQy0_eq, hQypos_eq, hpart, hP_sym]
  push_cast
  by_cases hr0 : r = 0
  · subst hr0
    simp only [↓reduceIte] at hP_z0_card hQ_y0_card
    have hsq1 : sq 1 = 1 := by simp [sq]
    have hsq0 : sq 0 = 1 := by simp [sq]
    dsimp only [sq] at hsq1 hsq0 ⊢
    linarith
  · simp only [hr0, ↓reduceIte] at hP_z0_card hQ_y0_card
    dsimp only [sq] at hP_z0_card hQ_y0_card ⊢
    linarith
