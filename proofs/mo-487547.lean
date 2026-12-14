import OMAStatements.S_mo_487547

-- Problem: How does Dirichlet's argument for arithmetic progressions break down over the Gaussian integers?
-- Upstream: formal-conjectures statements/mo-487547.lean:0 (declaration OMA.S_mo_487547.main)
-- Credit: @elisemory (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Complex Filter Topology BigOperators
open OMA.S_mo_487547

namespace OMA.P_mo_487547

/-! ### Module 1: Elementary parts 2 and 3 -/

private lemma part2_no_ringEquiv :
    let twoI : GI := ⟨0, 2⟩
    IsEmpty ((GI ⧸ Ideal.span ({twoI} : Set GI)) ≃+* ZMod 4) := by
  intro twoI
  refine ⟨fun e => ?_⟩
  have hmem : (2 : GI) ∈ Ideal.span ({twoI} : Set GI) := by
    rw [Ideal.mem_span_singleton]
    refine ⟨⟨0, -1⟩, ?_⟩
    ext <;> simp [twoI]
  have h2zero : (2 : GI ⧸ Ideal.span ({twoI} : Set GI)) = 0 := by
    have : Ideal.Quotient.mk (Ideal.span ({twoI} : Set GI)) (2 : GI) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rwa [map_ofNat] at this
  have h2z : (2 : ZMod 4) = 0 := by
    have := congrArg e h2zero
    simpa [map_ofNat] using this
  exact absurd h2z (by decide)

private lemma prime_three_gi : Prime (⟨3, 0⟩ : GI) := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨?_, ?_⟩
  · intro hu
    have hn := Zsqrtd.norm_eq_one_iff.mpr hu
    norm_num [Zsqrtd.norm] at hn
  · intro a b hab
    have hnorm : a.norm * b.norm = 9 := by
      have := congrArg Zsqrtd.norm hab
      rw [Zsqrtd.norm_mul] at this
      simpa [Zsqrtd.norm] using this.symm
    have ha0 : 0 ≤ a.norm := GaussianInt.norm_nonneg a
    have hb0 : 0 ≤ b.norm := GaussianInt.norm_nonneg b
    have ha1 : 1 ≤ a.norm := by nlinarith
    have hb1 : 1 ≤ b.norm := by nlinarith
    have ha9 : a.norm ≤ 9 := by nlinarith
    have hna : a.norm = 1 ∨ a.norm = 3 ∨ a.norm = 9 := by
      have hdvd : a.norm ∣ 9 := ⟨b.norm, hnorm.symm⟩
      interval_cases h : a.norm <;> omega
    rcases hna with ha1 | ha3 | ha9
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp (by rw [ha1]; rfl))
    · exfalso
      have hsq : a.re ^ 2 + a.im ^ 2 = 3 := by
        simpa [Zsqrtd.norm, sq] using ha3
      have hmod : (a.re ^ 2 + a.im ^ 2) % 4 = 3 % 4 := congrArg (· % 4) hsq
      have hre : a.re ^ 2 % 4 = 0 ∨ a.re ^ 2 % 4 = 1 := by
        have := Int.emod_nonneg a.re (by norm_num : (4 : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos a.re (by norm_num : (0 : ℤ) < 4)
        have h1 : a.re ^ 2 % 4 = (a.re % 4) ^ 2 % 4 := by
          rw [sq, sq, Int.mul_emod]
        rw [h1]
        have hr : a.re % 4 = 0 ∨ a.re % 4 = 1 ∨ a.re % 4 = 2 ∨ a.re % 4 = 3 := by omega
        rcases hr with h | h | h | h <;> simp [h]
      have him : a.im ^ 2 % 4 = 0 ∨ a.im ^ 2 % 4 = 1 := by
        have := Int.emod_nonneg a.im (by norm_num : (4 : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos a.im (by norm_num : (0 : ℤ) < 4)
        have h1 : a.im ^ 2 % 4 = (a.im % 4) ^ 2 % 4 := by
          rw [sq, sq, Int.mul_emod]
        rw [h1]
        have hr : a.im % 4 = 0 ∨ a.im % 4 = 1 ∨ a.im % 4 = 2 ∨ a.im % 4 = 3 := by omega
        rcases hr with h | h | h | h <;> simp [h]
      omega
    · have hb1' : b.norm = 1 := by nlinarith
      exact Or.inr (Zsqrtd.norm_eq_one_iff.mp (by rw [hb1']; rfl))

private lemma part3_witness :
    let twoI : GI := ⟨0, 2⟩
    let p : GI := ⟨3, 0⟩
    InClass twoI 1 p ∧ p.re ≠ 1 ∧ ¬ p.norm.natAbs.Prime := by
  refine ⟨⟨prime_three_gi, ⟨⟨0, -1⟩, ?_⟩⟩, by decide, ?_⟩
  · ext <;> simp
  · show ¬ Nat.Prime (⟨3, 0⟩ : GI).norm.natAbs
    norm_num [Zsqrtd.norm]

/-! ### Module 2: Gaussian integer units, first quadrant `InQ`, and prime factorization -/

private def giI : GI := ⟨0, 1⟩

private def giUnitsFinset : Finset GI := {1, -1, giI, -giI}

private def normNat (z : GI) : ℕ := z.norm.natAbs

private lemma normNat_coe_int (z : GI) : (normNat z : ℤ) = z.norm :=
  GaussianInt.abs_natCast_norm z

private lemma normNat_eq (z : GI) : (normNat z : ℤ) = z.re ^ 2 + z.im ^ 2 := by
  rw [normNat_coe_int, Zsqrtd.norm]; ring

private lemma normNat_mul (z w : GI) : normNat (z * w) = normNat z * normNat w := by
  simp [normNat, Zsqrtd.norm_mul, Int.natAbs_mul]

private lemma normNat_pow (z : GI) (k : ℕ) : normNat (z ^ k) = normNat z ^ k := by
  induction k with
  | zero => simp [normNat, Zsqrtd.norm]
  | succ k ih => rw [pow_succ, pow_succ, normNat_mul, ih]

private lemma normNat_eq_zero_iff {z : GI} : normNat z = 0 ↔ z = 0 := by
  rw [normNat, Int.natAbs_eq_zero, GaussianInt.norm_eq_zero]

private lemma normNat_pos_iff {z : GI} : 0 < normNat z ↔ z ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, normNat_eq_zero_iff]

private lemma normNat_eq_one_iff {z : GI} : normNat z = 1 ↔ IsUnit z :=
  Zsqrtd.norm_eq_one_iff

private lemma normNat_natCast (n : ℕ) : normNat (n : GI) = n ^ 2 := by
  have h : ((n : GI).norm : ℤ) = (n : ℤ) ^ 2 := by
    simp [Zsqrtd.norm, sq]
  rw [normNat, h]
  norm_cast

private lemma normNat_star (z : GI) : normNat (star z) = normNat z := by
  simp [normNat, Zsqrtd.norm]

private lemma mul_star_eq_normNat (z : GI) : z * star z = (normNat z : GI) := by
  ext
  · simp [normNat_eq, sq]
  · simp [mul_comm]

private lemma giI_mul_neg_giI : giI * (-giI) = 1 := by
  ext <;> simp [giI]

private lemma giI_isUnit : IsUnit giI :=
  isUnit_iff_exists_inv.mpr ⟨-giI, giI_mul_neg_giI⟩

private lemma giI_sq : giI ^ 2 = -1 := by
  ext <;> simp [giI, sq]

private lemma giI_pow_four : giI ^ 4 = 1 := by
  ext <;> simp [giI, pow_succ]

private lemma mem_giUnitsFinset_iff (u : GI) : u ∈ giUnitsFinset ↔ IsUnit u := by
  rw [← normNat_eq_one_iff]
  constructor
  · intro hu
    simp only [giUnitsFinset, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> simp [giI, normNat, Zsqrtd.norm]
  · intro h
    have hsq : u.re ^ 2 + u.im ^ 2 = 1 := by
      rw [← normNat_eq, h]; rfl
    have hre_le : u.re ^ 2 ≤ 1 := by nlinarith
    have him_le : u.im ^ 2 ≤ 1 := by nlinarith
    have hre : u.re = -1 ∨ u.re = 0 ∨ u.re = 1 := by
      have : -1 ≤ u.re ∧ u.re ≤ 1 := ⟨by nlinarith, by nlinarith⟩; omega
    have him : u.im = -1 ∨ u.im = 0 ∨ u.im = 1 := by
      have : -1 ≤ u.im ∧ u.im ≤ 1 := ⟨by nlinarith, by nlinarith⟩; omega
    simp only [giUnitsFinset, Finset.mem_insert, Finset.mem_singleton]
    rcases hre with h1 | h1 | h1 <;> rcases him with h2 | h2 | h2
    all_goals try nlinarith
    · right; left; ext <;> simp [h1, h2]
    · right; right; right; ext <;> simp [giI, h1, h2]
    · right; right; left; ext <;> simp [giI, h1, h2]
    · left; ext <;> simp [h1, h2]

private lemma card_giUnitsFinset : giUnitsFinset.card = 4 := by
  decide

private def InQ (z : GI) : Prop := 0 < z.re ∧ 0 ≤ z.im

private instance : DecidablePred InQ := fun z => inferInstanceAs (Decidable (0 < z.re ∧ 0 ≤ z.im))

private lemma InQ.ne_zero {z : GI} (hz : InQ z) : z ≠ 0 := by
  intro h; rw [h] at hz; exact lt_irrefl 0 hz.1

private lemma existsUnique_unit_mul_inQ {z : GI} (hz : z ≠ 0) :
    ∃! u : GI, u ∈ giUnitsFinset ∧ InQ (u * z) := by
  have hne : z.re ≠ 0 ∨ z.im ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (by ext <;> simp [h.1, h.2])
  have huniq : ∀ u₁ u₂ : GI, u₁ ∈ giUnitsFinset → u₂ ∈ giUnitsFinset →
      InQ (u₁ * z) → InQ (u₂ * z) → u₁ = u₂ := by
    intro u₁ u₂ hu₁ hu₂ hq₁ hq₂
    simp only [giUnitsFinset, Finset.mem_insert, Finset.mem_singleton] at hu₁ hu₂
    rcases hu₁ with rfl | rfl | rfl | rfl <;> rcases hu₂ with rfl | rfl | rfl | rfl <;>
      simp only [InQ, giI, one_mul, neg_mul, Zsqrtd.re_neg, Zsqrtd.im_neg, Zsqrtd.re_mul,
        Zsqrtd.im_mul] at hq₁ hq₂ ⊢ <;>
      try rfl
    all_goals omega
  by_cases h1 : 0 < z.re ∧ 0 ≤ z.im
  · refine ⟨1, ⟨by simp [giUnitsFinset], by simpa [InQ] using h1⟩, fun u hu => huniq u 1 hu.1
      (by simp [giUnitsFinset]) hu.2 (by simpa [InQ] using h1)⟩
  · by_cases h2 : z.re ≤ 0 ∧ 0 < z.im
    · refine ⟨-giI, ⟨by simp [giUnitsFinset], ?_⟩, fun u hu => huniq u (-giI) hu.1
        (by simp [giUnitsFinset]) hu.2 ?_⟩
      · simp [InQ, giI]; omega
      · simp [InQ, giI]; omega
    · by_cases h3 : z.re < 0 ∧ z.im ≤ 0
      · refine ⟨-1, ⟨by simp [giUnitsFinset], ?_⟩, fun u hu => huniq u (-1) hu.1
          (by simp [giUnitsFinset]) hu.2 ?_⟩
        · simp [InQ]; omega
        · simp [InQ]; omega
      · have h4 : 0 ≤ z.re ∧ z.im < 0 := by omega
        refine ⟨giI, ⟨by simp [giUnitsFinset], ?_⟩, fun u hu => huniq u giI hu.1
          (by simp [giUnitsFinset]) hu.2 ?_⟩
        · simp [InQ, giI]; omega
        · simp [InQ, giI]; omega

private noncomputable def toQ (z : GI) : GI :=
  if hz : z = 0 then 0 else (existsUnique_unit_mul_inQ hz).choose * z

private lemma toQ_inQ {z : GI} (hz : z ≠ 0) : InQ (toQ z) := by
  simp only [toQ, dif_neg hz]
  exact (existsUnique_unit_mul_inQ hz).choose_spec.1.2

private lemma toQ_associated (z : GI) : Associated (toQ z) z := by
  by_cases hz : z = 0
  · simp [toQ, hz]
  · simp only [toQ, dif_neg hz]
    have hu : IsUnit (existsUnique_unit_mul_inQ hz).choose :=
      (mem_giUnitsFinset_iff _).mp (existsUnique_unit_mul_inQ hz).choose_spec.1.1
    obtain ⟨u, hu'⟩ := hu
    refine ⟨u⁻¹, ?_⟩
    rw [mul_comm _ z, mul_assoc, ← hu', Units.mul_inv, mul_one]

private lemma toQ_eq_of_inQ {z : GI} (hz : InQ z) : toQ z = z := by
  have hne : z ≠ 0 := hz.ne_zero
  simp only [toQ, dif_neg hne]
  have h1 : (1 : GI) ∈ giUnitsFinset ∧ InQ (1 * z) := ⟨by simp [giUnitsFinset], by simpa⟩
  have hchoose := (existsUnique_unit_mul_inQ hne).choose_spec.2 1 h1
  rw [← hchoose, one_mul]

private lemma eq_of_associated_of_inQ {z w : GI} (h : Associated z w) (hz : InQ z) (hw : InQ w) :
    z = w := by
  rcases h with ⟨u, rfl⟩
  have hu : (u : GI) ∈ giUnitsFinset := (mem_giUnitsFinset_iff _).mpr u.isUnit
  have h1 : (1 : GI) ∈ giUnitsFinset ∧ InQ (1 * z) := ⟨by simp [giUnitsFinset], by simpa⟩
  have h2 : (u : GI) ∈ giUnitsFinset ∧ InQ ((u : GI) * z) := ⟨hu, by simpa [mul_comm] using hw⟩
  have huniq := (existsUnique_unit_mul_inQ hz.ne_zero).unique h2 h1
  simp [huniq]

private lemma toQ_eq_iff_associated {z w : GI} : toQ z = toQ w ↔ Associated z w := by
  constructor
  · intro h
    exact (toQ_associated z).symm.trans (h ▸ toQ_associated w)
  · intro h
    by_cases hz : z = 0
    · subst hz
      have hw : w = 0 := by simpa using h.symm
      subst hw; rfl
    · have hw : w ≠ 0 := by
        intro hw0; subst hw0; exact hz (by simpa using h)
      exact eq_of_associated_of_inQ ((toQ_associated z).trans (h.trans (toQ_associated w).symm))
        (toQ_inQ hz) (toQ_inQ hw)

private lemma normNat_toQ (z : GI) : normNat (toQ z) = normNat z := by
  rcases toQ_associated z with ⟨u, hu⟩
  conv_rhs => rw [← hu]
  rw [normNat_mul, normNat_eq_one_iff.mpr u.isUnit, mul_one]

private noncomputable def QNorm (n : ℕ) : Finset GI :=
  ((Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (0 : ℤ) n).image (fun p => (⟨p.1, p.2⟩ : GI))).filter
    (fun z => normNat z = n)

private lemma mem_QNorm_iff {n : ℕ} {z : GI} : z ∈ QNorm n ↔ InQ z ∧ normNat z = n := by
  simp only [QNorm, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc,
    Prod.exists]
  constructor
  · rintro ⟨⟨a, b, ⟨⟨ha1, _⟩, ⟨hb0, _⟩⟩, rfl⟩, hnorm⟩
    exact ⟨⟨ha1, hb0⟩, hnorm⟩
  · rintro ⟨⟨hre, him⟩, hnorm⟩
    refine ⟨⟨z.re, z.im, ⟨⟨by omega, ?_⟩, ⟨him, ?_⟩⟩, by ext <;> rfl⟩, hnorm⟩
    · have hsq : z.re ^ 2 + z.im ^ 2 = (n : ℤ) := by rw [← normNat_eq, hnorm]
      nlinarith
    · have hsq : z.re ^ 2 + z.im ^ 2 = (n : ℤ) := by rw [← normNat_eq, hnorm]
      nlinarith

private lemma QNorm_zero : QNorm 0 = ∅ := by
  ext z
  simp only [mem_QNorm_iff, Finset.notMem_empty, iff_false, not_and]
  intro hq hn
  exact hq.ne_zero (normNat_eq_zero_iff.mp hn)

private lemma QNorm_one : QNorm 1 = {1} := by
  ext z
  simp only [mem_QNorm_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, hn⟩
    have hu : IsUnit z := normNat_eq_one_iff.mp hn
    have h1 : InQ (1 : GI) := ⟨by decide, by decide⟩
    exact eq_of_associated_of_inQ (associated_one_iff_isUnit.mpr hu) hq h1
  · rintro rfl
    exact ⟨⟨by decide, by decide⟩, by simp [normNat, Zsqrtd.norm]⟩

/-! ### Prime classification in `GI` -/

private lemma prime_of_normNat_prime {z : GI} (hp : (normNat z).Prime) : Prime z := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨fun hu => hp.ne_one (normNat_eq_one_iff.mpr hu), fun a b hab => ?_⟩
  have hm : normNat a * normNat b = normNat z := by rw [← normNat_mul, ← hab]
  rcases hp.eq_one_or_self_of_dvd (normNat a) ⟨normNat b, hm.symm⟩ with h1 | h2
  · exact Or.inl (normNat_eq_one_iff.mp h1)
  · have hb1 : normNat b = 1 := by
      have hpos : 0 < normNat z := hp.pos
      nlinarith
    exact Or.inr (normNat_eq_one_iff.mp hb1)

private lemma prime_natCast_of_mod_four_eq_three {p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) :
    Prime (p : GI) := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  have : Fact p.Prime := ⟨hp⟩
  by_contra hni
  obtain ⟨a, b, hab⟩ := GaussianInt.sq_add_sq_of_nat_prime_of_not_irreducible p hni
  have hmod : (a ^ 2 + b ^ 2) % 4 = 3 := by rw [hab, h3]
  have ha : a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
    have : a % 4 < 4 := Nat.mod_lt a (by decide)
    rw [sq, Nat.mul_mod]
    have hr : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
    rcases hr with h | h | h | h <;> simp [h]
  have hb : b ^ 2 % 4 = 0 ∨ b ^ 2 % 4 = 1 := by
    have : b % 4 < 4 := Nat.mod_lt b (by decide)
    rw [sq, Nat.mul_mod]
    have hr : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
    rcases hr with h | h | h | h <;> simp [h]
  omega

private lemma prime_dvd_list_prod {π : GI} (hπ : Prime π) :
    ∀ l : List GI, π ∣ l.prod → ∃ x ∈ l, π ∣ x
  | [], h => absurd (isUnit_of_dvd_one h) hπ.not_isUnit
  | a :: l, h => by
    rw [List.prod_cons] at h
    rcases hπ.dvd_or_dvd h with ha | hl
    · exact ⟨a, List.mem_cons_self .., ha⟩
    · obtain ⟨x, hx, hπx⟩ := prime_dvd_list_prod hπ l hl
      exact ⟨x, List.mem_cons_of_mem _ hx, hπx⟩

private lemma exists_natPrime_of_prime {π : GI} (hπ : Prime π) :
    ∃ p : ℕ, p.Prime ∧ π ∣ (p : GI) ∧ (normNat π = p ∨ (normNat π = p ^ 2 ∧ Associated π (p : GI))) := by
  have hgt : 1 < normNat π := by
    have h0 : normNat π ≠ 0 := mt normNat_eq_zero_iff.mp hπ.ne_zero
    have h1 : normNat π ≠ 1 := mt normNat_eq_one_iff.mp hπ.not_isUnit
    omega
  have hdvd_prod : π ∣ ((normNat π).primeFactorsList.map (fun q : ℕ => (q : GI))).prod := by
    have hprod : ((normNat π).primeFactorsList.map (fun q : ℕ => (q : GI))).prod = (normNat π : GI) := by
      rw [← Nat.cast_list_prod, Nat.prod_primeFactorsList (by omega)]
    rw [hprod, ← mul_star_eq_normNat]
    exact dvd_mul_right π (star π)
  obtain ⟨x, hx, hπx⟩ := prime_dvd_list_prod hπ _ hdvd_prod
  rw [List.mem_map] at hx
  obtain ⟨p, hp_mem, rfl⟩ := hx
  have hp : p.Prime := Nat.prime_of_mem_primeFactorsList hp_mem
  refine ⟨p, hp, hπx, ?_⟩
  obtain ⟨w, hw⟩ := hπx
  have hn : normNat π * normNat w = p ^ 2 := by
    rw [← normNat_mul, ← hw, normNat_natCast]
  have hd : normNat π ∣ p ^ 2 := ⟨normNat w, hn.symm⟩
  rw [Nat.dvd_prime_pow hp] at hd
  obtain ⟨k, hk2, hnk⟩ := hd
  have hk0 : k ≠ 0 := by
    intro h0; subst h0; simp at hnk; omega
  have hk12 : k = 1 ∨ k = 2 := by omega
  rcases hk12 with rfl | rfl
  · left; simpa using hnk
  · right
    refine ⟨hnk, ?_⟩
    have hw1 : normNat w = 1 := by
      have hp2 : 0 < p ^ 2 := pow_pos hp.pos 2
      rw [hnk] at hn; nlinarith
    exact ⟨(normNat_eq_one_iff.mp hw1).unit, hw.symm⟩

private lemma prime_one_add_I : Prime (⟨1, 1⟩ : GI) :=
  prime_of_normNat_prime (by decide : (normNat ⟨1, 1⟩).Prime)

private lemma two_eq_gi_prod : (2 : GI) = (-giI) * (⟨1, 1⟩ : GI) ^ 2 := by
  ext <;> simp [giI, sq]

private lemma QNorm_prime_two (k : ℕ) :
    QNorm (2 ^ k) = {toQ ((⟨1, 1⟩ : GI) ^ k)} := by
  ext z
  simp only [mem_QNorm_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, hn⟩
    suffices h : Associated z ((⟨1, 1⟩ : GI) ^ k) by
      have := toQ_eq_iff_associated.mpr h
      rwa [toQ_eq_of_inQ hq] at this
    induction k generalizing z with
    | zero =>
      simp only [pow_zero] at hn ⊢
      exact associated_one_iff_isUnit.mpr (normNat_eq_one_iff.mp hn)
    | succ k ih =>
      have h2dvd : (2 : GI) ∣ z * star z := by
        rw [mul_star_eq_normNat, hn, pow_succ', Nat.cast_mul]
        exact dvd_mul_right _ _
      have hπdvd2 : (⟨1, 1⟩ : GI) ∣ (2 : GI) := by
        rw [two_eq_gi_prod, sq]; exact ⟨(-giI) * ⟨1, 1⟩, by ring⟩
      have hπdvd : (⟨1, 1⟩ : GI) ∣ z ∨ (⟨1, 1⟩ : GI) ∣ star z :=
        prime_one_add_I.dvd_or_dvd (hπdvd2.trans h2dvd)
      have hπz : (⟨1, 1⟩ : GI) ∣ z := by
        rcases hπdvd with h | h
        · exact h
        · obtain ⟨w, hw⟩ := h
          have hst : star (⟨1, 1⟩ : GI) = (-giI) * ⟨1, 1⟩ := by ext <;> simp [giI]
          have hzs : z = star (⟨1, 1⟩ : GI) * star w := by
            have := congrArg star hw; simpa using this
          rw [hzs, hst]
          exact ⟨(-giI) * star w, by ring⟩
      obtain ⟨w, hw⟩ := hπz
      have hwn : normNat w = 2 ^ k := by
        have hm := congrArg normNat hw
        rw [hn, normNat_mul, show normNat ⟨1, 1⟩ = 2 by decide, pow_succ'] at hm
        omega
      have hwne : w ≠ 0 := normNat_pos_iff.mp (by rw [hwn]; positivity)
      have hass : Associated (toQ w) ((⟨1, 1⟩ : GI) ^ k) :=
        ih (toQ w) (toQ_inQ hwne) (by rw [normNat_toQ, hwn])
      have hassw : Associated w ((⟨1, 1⟩ : GI) ^ k) := (toQ_associated w).symm.trans hass
      rw [hw, pow_succ']
      exact Associated.mul_left ⟨1, 1⟩ hassw
  · rintro rfl
    have hne : ((⟨1, 1⟩ : GI) ^ k) ≠ 0 := pow_ne_zero k (by decide)
    refine ⟨toQ_inQ hne, ?_⟩
    rw [normNat_toQ, normNat_pow, show normNat ⟨1, 1⟩ = 2 by decide]

private lemma QNorm_prime_mod_three {p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) (k : ℕ) :
    QNorm (p ^ k) = if Even k then {(p : GI) ^ (k / 2)} else ∅ := by
  have hp_gi : Prime (p : GI) := prime_natCast_of_mod_four_eq_three hp h3
  ext z
  simp only [mem_QNorm_iff]
  split_ifs with hev
  · obtain ⟨r, rfl⟩ := hev
    rw [show (r + r) / 2 = r by omega, Finset.mem_singleton]
    constructor
    · rintro ⟨hq, hn⟩
      suffices h : Associated z ((p : GI) ^ r) by
        have hpr : InQ ((p : GI) ^ r) := by
          have : ((p : GI) ^ r) = ((p ^ r : ℕ) : GI) := by norm_cast
          rw [this]; exact ⟨by rw [Zsqrtd.re_natCast]; exact_mod_cast (pow_pos hp.pos r),
            by rw [Zsqrtd.im_natCast]⟩
        exact eq_of_associated_of_inQ h hq hpr
      induction r generalizing z with
      | zero =>
        simp only [add_zero, pow_zero] at hn ⊢
        exact associated_one_iff_isUnit.mpr (normNat_eq_one_iff.mp hn)
      | succ r ih =>
        have hpdvd : (p : GI) ∣ z * star z := by
          rw [mul_star_eq_normNat, hn, show r + 1 + (r + 1) = (r + r + 1) + 1 by omega,
            pow_succ, Nat.cast_mul]
          exact dvd_mul_left _ _
        have hpz : (p : GI) ∣ z := by
          rcases hp_gi.dvd_or_dvd hpdvd with h | h
          · exact h
          · obtain ⟨w, hw⟩ := h
            have hzs : z = (p : GI) * star w := by
              have := congrArg star hw; simpa using this
            exact ⟨star w, hzs⟩
        obtain ⟨w, hw⟩ := hpz
        have hwn : normNat w = p ^ (r + r) := by
          have hm := congrArg normNat hw
          rw [hn, normNat_mul, normNat_natCast,
            show r + 1 + (r + 1) = 2 + (r + r) by omega, pow_add] at hm
          have hp2 : 0 < p ^ 2 := pow_pos hp.pos 2
          exact Nat.eq_of_mul_eq_mul_left hp2 hm.symm
        have hwne : w ≠ 0 := normNat_pos_iff.mp (by rw [hwn]; exact pow_pos hp.pos _)
        have hass := ih (toQ w) (toQ_inQ hwne) (by rw [normNat_toQ, hwn])
        rw [hw, pow_succ']
        exact Associated.mul_left (p : GI) ((toQ_associated w).symm.trans hass)
    · rintro rfl
      refine ⟨?_, ?_⟩
      · have : ((p : GI) ^ r) = ((p ^ r : ℕ) : GI) := by norm_cast
        rw [this]; exact ⟨by rw [Zsqrtd.re_natCast]; exact_mod_cast (pow_pos hp.pos r),
          by rw [Zsqrtd.im_natCast]⟩
      · rw [normNat_pow, normNat_natCast, ← pow_mul, two_mul]
  · simp only [Finset.notMem_empty, iff_false, not_and]
    intro hq hn
    -- Show by induction on k that p ^ k = normNat z implies Even k
    have : ∀ m (w : GI), normNat w = p ^ m → Even m := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro w hwn
        cases m with
        | zero => exact Even.zero
        | succ m' =>
          have hpdvd : (p : GI) ∣ w * star w := by
            rw [mul_star_eq_normNat, hwn, pow_succ, Nat.cast_mul]
            exact dvd_mul_left _ _
          have hpw : (p : GI) ∣ w := by
            rcases hp_gi.dvd_or_dvd hpdvd with h | h
            · exact h
            · obtain ⟨u, hu⟩ := h
              have hws : w = (p : GI) * star u := by
                have := congrArg star hu; simpa using this
              exact ⟨star u, hws⟩
          obtain ⟨u, rfl⟩ := hpw
          rw [normNat_mul, normNat_natCast] at hwn
          cases m' with
          | zero =>
            have : p ^ 2 ∣ p ^ 1 := ⟨normNat u, hwn.symm⟩
            have hle := Nat.le_of_dvd (pow_pos hp.pos 1) this
            have := hp.two_le
            nlinarith
          | succ m'' =>
            have hun : normNat u = p ^ m'' := by
              rw [show m'' + 1 + 1 = 2 + m'' by omega, pow_add] at hwn
              exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) hwn
            have hev'' := ih m'' (by omega) u hun
            obtain ⟨t, ht⟩ := hev''
            exact ⟨t + 1, by omega⟩
    exact hev (this k z hn)

private lemma exists_split_primes_of_mod_four_eq_one {p : ℕ} (hp : p.Prime) (h1 : p % 4 = 1) :
    ∃ π₁ π₂ : GI, InQ π₁ ∧ InQ π₂ ∧ Prime π₁ ∧ Prime π₂ ∧ π₁ ≠ π₂ ∧
      normNat π₁ = p ∧ normNat π₂ = p ∧ (p : GI) = (-giI) * π₁ * π₂ := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have ha0 : 0 < a := by
    by_contra h; push Not at h
    have ha : a = 0 := Nat.le_zero.mp h
    rw [ha, zero_pow two_ne_zero, zero_add] at hab
    have : p = b * b := by rw [← hab, sq]
    rcases hp.eq_one_or_self_of_dvd b ⟨b, this⟩ with hb1 | hbp
    · rw [hb1] at this; exact hp.ne_one this
    · rw [hbp] at this; nlinarith [hp.two_le]
  have hb0 : 0 < b := by
    by_contra h; push Not at h
    have hb : b = 0 := Nat.le_zero.mp h
    rw [hb, zero_pow two_ne_zero, add_zero] at hab
    have : p = a * a := by rw [← hab, sq]
    rcases hp.eq_one_or_self_of_dvd a ⟨a, this⟩ with ha1 | hap
    · rw [ha1] at this; exact hp.ne_one this
    · rw [hap] at this; nlinarith [hp.two_le]
  have hab_ne : a ≠ b := by
    intro h; subst h
    have : 2 ∣ p := ⟨a ^ 2, by linarith⟩
    rcases hp.eq_one_or_self_of_dvd 2 this with h2 | h2
    · omega
    · omega
  refine ⟨⟨a, b⟩, ⟨b, a⟩,
    ⟨by change (0 : ℤ) < a; exact_mod_cast ha0, by change (0 : ℤ) ≤ b; exact_mod_cast hb0.le⟩,
    ⟨by change (0 : ℤ) < b; exact_mod_cast hb0, by change (0 : ℤ) ≤ a; exact_mod_cast ha0.le⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine prime_of_normNat_prime ?_
    have : normNat ⟨a, b⟩ = p := by
      have : (normNat ⟨a, b⟩ : ℤ) = (p : ℤ) := by
        rw [normNat_eq, ← hab]; push_cast; ring
      exact_mod_cast this
    rwa [this]
  · refine prime_of_normNat_prime ?_
    have : normNat ⟨b, a⟩ = p := by
      have : (normNat ⟨b, a⟩ : ℤ) = (p : ℤ) := by
        rw [normNat_eq, ← hab]; push_cast; ring
      exact_mod_cast this
    rwa [this]
  · intro heq
    have : (a : ℤ) = (b : ℤ) := congrArg Zsqrtd.re heq
    exact hab_ne (Int.ofNat.inj this)
  · have : (normNat ⟨a, b⟩ : ℤ) = (p : ℤ) := by
      rw [normNat_eq, ← hab]; push_cast; ring
    exact_mod_cast this
  · have : (normNat ⟨b, a⟩ : ℤ) = (p : ℤ) := by
      rw [normNat_eq, ← hab]; push_cast; ring
    exact_mod_cast this
  · ext
    · simp [giI, ← hab, sq]
    · simp [giI]; ring

private lemma QNorm_prime_mod_one {p : ℕ} (hp : p.Prime) {π₁ π₂ : GI}
    (hq₁ : InQ π₁) (hq₂ : InQ π₂) (hp₁ : Prime π₁) (hp₂ : Prime π₂) (hne : π₁ ≠ π₂)
    (hn₁ : normNat π₁ = p) (hn₂ : normNat π₂ = p) (hprod : (p : GI) = (-giI) * π₁ * π₂) (k : ℕ) :
    QNorm (p ^ k) = (Finset.range (k + 1)).image (fun j => toQ (π₁ ^ j * π₂ ^ (k - j))) ∧
    Set.InjOn (fun j => toQ (π₁ ^ j * π₂ ^ (k - j))) (Finset.range (k + 1) : Set ℕ) := by
  have hnot_ass : ¬ Associated π₁ π₂ := fun h => hne (eq_of_associated_of_inQ h hq₁ hq₂)
  have hnot_dvd12 : ¬ π₁ ∣ π₂ := fun h => hnot_ass (hp₁.associated_of_dvd hp₂ h)
  have hnot_dvd21 : ¬ π₂ ∣ π₁ := fun h => hnot_ass (hp₂.associated_of_dvd hp₁ h).symm
  have hinj : Set.InjOn (fun j => toQ (π₁ ^ j * π₂ ^ (k - j))) (Finset.range (k + 1) : Set ℕ) := by
    have hlt_absurd : ∀ j₁ j₂ : ℕ, j₁ < k + 1 → j₂ < k + 1 → j₁ < j₂ →
        toQ (π₁ ^ j₁ * π₂ ^ (k - j₁)) = toQ (π₁ ^ j₂ * π₂ ^ (k - j₂)) → False := by
      intro j₁ j₂ hj₁ hj₂ hlt heq
      have hass : Associated (π₁ ^ j₁ * π₂ ^ (k - j₁)) (π₁ ^ j₂ * π₂ ^ (k - j₂)) :=
        toQ_eq_iff_associated.mp heq
      have hdvd : π₁ ^ j₂ * π₂ ^ (k - j₂) ∣ π₁ ^ j₁ * π₂ ^ (k - j₁) := hass.symm.dvd
      have h1 : π₁ ^ j₂ = π₁ ^ j₁ * π₁ ^ (j₂ - j₁) := by rw [← pow_add, Nat.add_sub_of_le hlt.le]
      have h2 : π₂ ^ (k - j₁) = π₂ ^ (k - j₂) * π₂ ^ (j₂ - j₁) := by
        rw [← pow_add, show k - j₂ + (j₂ - j₁) = k - j₁ by omega]
      rw [h1, h2] at hdvd
      have hmul_ne : π₁ ^ j₁ * π₂ ^ (k - j₂) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ hp₁.ne_zero) (pow_ne_zero _ hp₂.ne_zero)
      have hcancel : π₁ ^ (j₂ - j₁) ∣ π₂ ^ (j₂ - j₁) := by
        have : (π₁ ^ j₁ * π₂ ^ (k - j₂)) * π₁ ^ (j₂ - j₁) ∣
            (π₁ ^ j₁ * π₂ ^ (k - j₂)) * π₂ ^ (j₂ - j₁) := by
          convert hdvd using 1 <;> ring
        exact (mul_dvd_mul_iff_left hmul_ne).mp this
      have h1dvd : π₁ ∣ π₂ ^ (j₂ - j₁) :=
        (dvd_pow_self π₁ (by omega : j₂ - j₁ ≠ 0)).trans hcancel
      exact hnot_dvd12 (hp₁.dvd_of_dvd_pow h1dvd)
    intro j₁ hj₁ j₂ hj₂ heq
    simp only [Finset.coe_range, Set.mem_Iio] at hj₁ hj₂
    by_contra hne_j
    rcases lt_or_gt_of_ne hne_j with hlt | hgt
    · exact hlt_absurd j₁ j₂ hj₁ hj₂ hlt heq
    · exact hlt_absurd j₂ j₁ hj₂ hj₁ hgt heq.symm
  refine ⟨?_, hinj⟩
  ext z
  simp only [mem_QNorm_iff, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hq, hn⟩
    suffices h : ∀ m (z : GI), InQ z → normNat z = p ^ m →
        ∃ j < m + 1, Associated z (π₁ ^ j * π₂ ^ (m - j)) by
      obtain ⟨j, hj, hass⟩ := h k z hq hn
      refine ⟨j, hj, ?_⟩
      have := toQ_eq_iff_associated.mpr hass.symm
      rwa [toQ_eq_of_inQ hq] at this
    intro m
    induction m with
    | zero =>
      intro z hq hn
      refine ⟨0, Nat.zero_lt_one, ?_⟩
      simp only [pow_zero] at hn ⊢
      simpa using associated_one_iff_isUnit.mpr (normNat_eq_one_iff.mp hn)
    | succ m ih =>
      intro z hq hn
      have hpdvd : (p : GI) ∣ z * star z := by
        rw [mul_star_eq_normNat, hn, pow_succ', Nat.cast_mul]
        exact dvd_mul_right _ _
      have h1dvd : π₁ ∣ z * star z := (by rw [hprod]; exact ⟨(-giI) * π₂, by ring⟩ : π₁ ∣ (p : GI)).trans hpdvd
      have hstar_ass : Associated (star π₁) π₂ := by
        have hm : π₁ * star π₁ = (p : GI) := by rw [mul_star_eq_normNat, hn₁]
        rw [hprod] at hm
        have h : π₁ * star π₁ = π₁ * ((-giI) * π₂) := by rw [hm]; ring
        have hEq : star π₁ = (-giI) * π₂ := mul_left_cancel₀ hp₁.ne_zero h
        have hu : IsUnit (-giI) := giI_isUnit.neg
        obtain ⟨u, hu'⟩ := hu
        refine ⟨u⁻¹, ?_⟩
        rw [hEq, mul_comm (-giI) π₂, mul_assoc, ← hu', Units.mul_inv, mul_one]
      have hor : π₁ ∣ z ∨ π₂ ∣ z := by
        rcases hp₁.dvd_or_dvd h1dvd with h | h
        · exact Or.inl h
        · right
          obtain ⟨w, hw⟩ := h
          have hzs : z = star π₁ * star w := by
            have := congrArg star hw; simpa using this
          exact hstar_ass.symm.dvd.trans ⟨star w, hzs⟩
      rcases hor with ⟨w, hw⟩ | ⟨w, hw⟩
      · have hwn : normNat w = p ^ m := by
          have hm := congrArg normNat hw
          rw [hn, normNat_mul, hn₁, pow_succ'] at hm
          exact Nat.eq_of_mul_eq_mul_left hp.pos hm.symm
        have hwne : w ≠ 0 := normNat_pos_iff.mp (by rw [hwn]; exact pow_pos hp.pos _)
        obtain ⟨j, hj, hass⟩ := ih (toQ w) (toQ_inQ hwne) (by rw [normNat_toQ, hwn])
        refine ⟨j + 1, by omega, ?_⟩
        rw [hw, pow_succ', mul_assoc, show m + 1 - (j + 1) = m - j by omega]
        exact Associated.mul_left π₁ ((toQ_associated w).symm.trans hass)
      · have hwn : normNat w = p ^ m := by
          have hm := congrArg normNat hw
          rw [hn, normNat_mul, hn₂, pow_succ'] at hm
          exact Nat.eq_of_mul_eq_mul_left hp.pos hm.symm
        have hwne : w ≠ 0 := normNat_pos_iff.mp (by rw [hwn]; exact pow_pos hp.pos _)
        obtain ⟨j, hj, hass⟩ := ih (toQ w) (toQ_inQ hwne) (by rw [normNat_toQ, hwn])
        refine ⟨j, by omega, ?_⟩
        rw [hw, show m + 1 - j = (m - j) + 1 by omega, pow_succ',
          show π₁ ^ j * (π₂ * π₂ ^ (m - j)) = π₂ * (π₁ ^ j * π₂ ^ (m - j)) by ring]
        exact Associated.mul_left π₂ ((toQ_associated w).symm.trans hass)
  · rintro ⟨j, hj, rfl⟩
    have hne : π₁ ^ j * π₂ ^ (k - j) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hp₁.ne_zero) (pow_ne_zero _ hp₂.ne_zero)
    refine ⟨toQ_inQ hne, ?_⟩
    rw [normNat_toQ, normNat_mul, normNat_pow, normNat_pow, hn₁, hn₂, ← pow_add,
      Nat.add_sub_of_le (by omega)]

/-! ### Multiplicative arithmetic function from unit-invariant completely multiplicative `χ : GI → ℂ` -/

private lemma QNorm_mul_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    QNorm (a * b) = (QNorm a ×ˢ QNorm b).image (fun p => toQ (p.1 * p.2)) ∧
    Set.InjOn (fun p : GI × GI => toQ (p.1 * p.2)) ((QNorm a ×ˢ QNorm b : Finset (GI × GI)) : Set (GI × GI)) := by
  have isCoprime_of_normNat_coprime : ∀ z w : GI, Nat.Coprime (normNat z) (normNat w) → IsCoprime z w := by
    intro z w hcop
    let g := EuclideanDomain.gcd z w
    have hgz : normNat g ∣ normNat z := by
      obtain ⟨c, hc⟩ := EuclideanDomain.gcd_dvd_left z w
      exact ⟨normNat c, by rw [hc, normNat_mul]⟩
    have hgw : normNat g ∣ normNat w := by
      obtain ⟨c, hc⟩ := EuclideanDomain.gcd_dvd_right z w
      exact ⟨normNat c, by rw [hc, normNat_mul]⟩
    have hg1 : normNat g = 1 := Nat.eq_one_of_dvd_coprimes hcop hgz hgw
    have hgu : IsUnit g := normNat_eq_one_iff.mp hg1
    obtain ⟨u, hu⟩ := hgu
    refine ⟨(u⁻¹ : GIˣ) * EuclideanDomain.gcdA z w, (u⁻¹ : GIˣ) * EuclideanDomain.gcdB z w, ?_⟩
    have hbez : g = z * EuclideanDomain.gcdA z w + w * EuclideanDomain.gcdB z w :=
      EuclideanDomain.gcd_eq_gcd_ab z w
    calc ((u⁻¹ : GIˣ) * EuclideanDomain.gcdA z w) * z + ((u⁻¹ : GIˣ) * EuclideanDomain.gcdB z w) * w
        = (u⁻¹ : GIˣ) * (z * EuclideanDomain.gcdA z w + w * EuclideanDomain.gcdB z w) := by ring
      _ = (u⁻¹ : GIˣ) * g := by rw [← hbez]
      _ = (u⁻¹ : GIˣ) * (u : GIˣ) := by rw [hu]
      _ = 1 := by simp
  have hinj : Set.InjOn (fun p : GI × GI => toQ (p.1 * p.2))
      ((QNorm a ×ˢ QNorm b : Finset (GI × GI)) : Set (GI × GI)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, mem_QNorm_iff] at hp₁ hp₂
    have hass : Associated (p₁.1 * p₁.2) (p₂.1 * p₂.2) := toQ_eq_iff_associated.mp heq
    have hcop12 : IsCoprime p₁.1 p₂.2 := isCoprime_of_normNat_coprime p₁.1 p₂.2 (by rw [hp₁.1.2, hp₂.2.2]; exact hab)
    have hdvd1 : p₁.1 ∣ p₂.1 := hcop12.dvd_of_dvd_mul_right ((dvd_mul_right p₁.1 p₁.2).trans hass.dvd)
    obtain ⟨u, hu⟩ := hdvd1
    have hu1 : normNat u = 1 := by
      have hm := congrArg normNat hu
      rw [hp₂.1.2, normNat_mul, hp₁.1.2] at hm
      have ha0 : 0 < a := hp₁.1.2 ▸ normNat_pos_iff.mpr hp₁.1.1.ne_zero
      nlinarith
    have h1eq : p₁.1 = p₂.1 := eq_of_associated_of_inQ ⟨(normNat_eq_one_iff.mp hu1).unit, hu.symm⟩
      hp₁.1.1 hp₂.1.1
    have hass2 : Associated p₁.2 p₂.2 := by
      rw [h1eq] at hass
      rcases hass with ⟨v, hv⟩
      refine ⟨v, mul_left_cancel₀ hp₂.1.1.ne_zero ?_⟩
      simpa [mul_assoc] using hv
    have h2eq : p₁.2 = p₂.2 := eq_of_associated_of_inQ hass2 hp₁.2.1 hp₂.2.1
    exact Prod.ext h1eq h2eq
  refine ⟨?_, hinj⟩
  ext z
  simp only [mem_QNorm_iff, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨hq, hn⟩
    have hz0 : z ≠ 0 := hq.ne_zero
    let F := UniqueFactorizationMonoid.factors z
    have hF_prod : Associated F.prod z := UniqueFactorizationMonoid.factors_prod hz0
    let F1 := F.filter (fun π => ¬ Nat.Coprime (normNat π) a)
    let F2 := F.filter (fun π => Nat.Coprime (normNat π) a)
    have hF_split : F = F1 + F2 := by
      have h := (Multiset.filter_add_not (fun π => ¬ Nat.Coprime (normNat π) a) F).symm
      simpa only [not_not] using h
    have hprod_eq : F.prod = F1.prod * F2.prod := by rw [hF_split, Multiset.prod_add]
    have hnorm_prod : normNat F1.prod * normNat F2.prod = a * b := by
      rw [← normNat_mul, ← hprod_eq]
      rcases hF_prod with ⟨u, hu⟩
      rw [← hn, ← hu, normNat_mul, normNat_eq_one_iff.mpr u.isUnit, mul_one]
    have hcop1b : Nat.Coprime (normNat F1.prod) b := by
      suffices h : ∀ s : Multiset GI, (∀ π ∈ s, Prime π ∧ ¬ Nat.Coprime (normNat π) a) →
          Nat.Coprime (normNat s.prod) b by
        refine h F1 fun π hπ => ?_
        have hm := Multiset.mem_filter.mp hπ
        exact ⟨UniqueFactorizationMonoid.prime_of_factor π hm.1, hm.2⟩
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp [normNat, Zsqrtd.norm]
      | cons π s ih =>
        intro hs
        rw [Multiset.prod_cons, normNat_mul]
        refine Nat.Coprime.mul_left ?_ (ih fun x hx => hs x (Multiset.mem_cons_of_mem hx))
        have ⟨hπp, hnc⟩ := hs π (Multiset.mem_cons_self π s)
        obtain ⟨p, hp, _, hnorm⟩ := exists_natPrime_of_prime hπp
        have hp_dvd_a : p ∣ a := by
          rcases hnorm with hnp | ⟨hnp, _⟩
          · rw [hnp] at hnc; exact not_not.mp (hp.coprime_iff_not_dvd.not.mp hnc)
          · rw [hnp] at hnc
            have : ¬ Nat.Coprime p a := fun hc => hnc (hc.pow_left 2)
            exact not_not.mp (hp.coprime_iff_not_dvd.not.mp this)
        have hp_not_dvd_b : ¬ p ∣ b := fun hpb => hp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd_a hpb)
        have hcpb : Nat.Coprime p b := hp.coprime_iff_not_dvd.mpr hp_not_dvd_b
        rcases hnorm with hnp | ⟨hnp, _⟩
        · rwa [hnp]
        · rw [hnp]; exact hcpb.pow_left 2
    have hcop2a : Nat.Coprime (normNat F2.prod) a := by
      suffices h : ∀ s : Multiset GI, (∀ π ∈ s, Nat.Coprime (normNat π) a) →
          Nat.Coprime (normNat s.prod) a by
        exact h F2 fun π hπ => (Multiset.mem_filter.mp hπ).2
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp [normNat, Zsqrtd.norm]
      | cons π s ih =>
        intro hs
        rw [Multiset.prod_cons, normNat_mul]
        exact Nat.Coprime.mul_left (hs π (Multiset.mem_cons_self π s))
          (ih fun x hx => hs x (Multiset.mem_cons_of_mem hx))
    have h1_dvd_a : normNat F1.prod ∣ a := hcop1b.dvd_of_dvd_mul_right ⟨normNat F2.prod, hnorm_prod.symm⟩
    have h2_dvd_b : normNat F2.prod ∣ b := (hcop2a.dvd_of_dvd_mul_left ⟨normNat F1.prod, by linarith⟩)
    have ha_eq : normNat F1.prod = a := by
      obtain ⟨k1, hk1⟩ := h1_dvd_a
      obtain ⟨k2, hk2⟩ := h2_dvd_b
      have hpos : 0 < a * b := hn ▸ normNat_pos_iff.mpr hz0
      have : normNat F1.prod * normNat F2.prod * (k1 * k2) = normNat F1.prod * normNat F2.prod * 1 := by
        calc normNat F1.prod * normNat F2.prod * (k1 * k2)
            = (normNat F1.prod * k1) * (normNat F2.prod * k2) := by ring
          _ = a * b := by rw [← hk1, ← hk2]
          _ = normNat F1.prod * normNat F2.prod * 1 := by rw [hnorm_prod, mul_one]
      have hk12 : k1 * k2 = 1 := Nat.eq_of_mul_eq_mul_left (hnorm_prod.symm ▸ hpos) this
      have hk1_1 : k1 = 1 := (mul_eq_one.mp hk12).1
      rw [hk1, hk1_1, mul_one]
    have hb_eq : normNat F2.prod = b := by
      have ha0 : 0 < a := by
        have hpos : 0 < a * b := hn ▸ normNat_pos_iff.mpr hz0
        exact Nat.pos_of_mul_pos_right hpos
      rw [ha_eq] at hnorm_prod
      exact Nat.eq_of_mul_eq_mul_left ha0 hnorm_prod
    have hF1ne : F1.prod ≠ 0 := normNat_pos_iff.mp (by rw [ha_eq]; have hpos : 0 < a * b := hn ▸ normNat_pos_iff.mpr hz0; exact Nat.pos_of_mul_pos_right hpos)
    have hF2ne : F2.prod ≠ 0 := normNat_pos_iff.mp (by rw [hb_eq]; have hpos : 0 < a * b := hn ▸ normNat_pos_iff.mpr hz0; exact Nat.pos_of_mul_pos_left hpos)
    refine ⟨toQ F1.prod, toQ F2.prod, ⟨⟨toQ_inQ hF1ne, by rw [normNat_toQ, ha_eq]⟩,
      ⟨toQ_inQ hF2ne, by rw [normNat_toQ, hb_eq]⟩⟩, ?_⟩
    have hass : Associated (toQ F1.prod * toQ F2.prod) z := by
      exact ((toQ_associated F1.prod).mul_mul (toQ_associated F2.prod)).trans (hprod_eq ▸ hF_prod)
    have := toQ_eq_iff_associated.mpr hass
    rwa [toQ_eq_of_inQ hq] at this
  · rintro ⟨z₁, z₂, ⟨⟨hq₁, hn₁⟩, ⟨hq₂, hn₂⟩⟩, rfl⟩
    have hne : z₁ * z₂ ≠ 0 := mul_ne_zero hq₁.ne_zero hq₂.ne_zero
    exact ⟨toQ_inQ hne, by rw [normNat_toQ, normNat_mul, hn₁, hn₂]⟩

/-! ### Module 3: Finite quotient `GI ⧸ (m)` and unit-trivial `MulChar` subgroup -/

private abbrev giMod (m : GI) := GI ⧸ Ideal.span ({m} : Set GI)

private abbrev giMk (m : GI) : GI →+* giMod m :=
  Ideal.Quotient.mk (Ideal.span ({m} : Set GI))

private lemma giMk_eq_iff (m z w : GI) : giMk m z = giMk m w ↔ m ∣ z - w := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]

private lemma giMk_isUnit_iff {m z : GI} : IsUnit (giMk m z) ↔ IsCoprime m z := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (giMod m)ˣ).val
    have h1 : giMk m (z * w) = 1 := by
      rw [map_mul, ← hu, hw]; exact Units.mul_inv u
    have hdvd : m ∣ z * w - 1 := (giMk_eq_iff m (z * w) 1).mp (by simpa using h1)
    obtain ⟨t, ht⟩ := hdvd
    refine ⟨-t, w, ?_⟩
    linear_combination ht
  · rintro ⟨s, t, hst⟩
    have h1 : giMk m (t * z) = 1 := by
      rw [show (1 : giMod m) = giMk m 1 by simp, giMk_eq_iff]
      refine ⟨-s, ?_⟩
      linear_combination hst
    exact isUnit_iff_exists_inv.mpr ⟨giMk m t, by rw [← map_mul, mul_comm, h1]⟩

private lemma finite_giMod {m : GI} (hm : m ≠ 0) : Finite (giMod m) := by
  let M := normNat m
  have hM : 0 < M := normNat_pos_iff.mpr hm
  have hMdvd : m ∣ (M : GI) := ⟨star m, (mul_star_eq_normNat m).symm⟩
  let f : Fin M × Fin M → giMod m := fun p => giMk m ⟨(p.1 : ℤ), (p.2 : ℤ)⟩
  refine Finite.of_surjective f fun x => ?_
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hM0 : (M : ℤ) ≠ 0 := by omega
  have hr_nn : 0 ≤ z.re % (M : ℤ) := Int.emod_nonneg z.re hM0
  have hr_lt : z.re % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos z.re (by omega)
  have hi_nn : 0 ≤ z.im % (M : ℤ) := Int.emod_nonneg z.im hM0
  have hi_lt : z.im % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos z.im (by omega)
  refine ⟨(⟨(z.re % (M : ℤ)).toNat, by omega⟩, ⟨(z.im % (M : ℤ)).toNat, by omega⟩), ?_⟩
  change giMk m ⟨_, _⟩ = giMk m z
  rw [giMk_eq_iff]
  refine hMdvd.trans ⟨⟨-(z.re / (M : ℤ)), -(z.im / (M : ℤ))⟩, ?_⟩
  ext
  · simp only [Zsqrtd.re_sub, Zsqrtd.re_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast]
    have h1 := Int.mul_ediv_add_emod z.re (M : ℤ)
    have h2 : ((z.re % (M : ℤ)).toNat : ℤ) = z.re % (M : ℤ) := Int.toNat_of_nonneg hr_nn
    linarith
  · simp only [Zsqrtd.im_sub, Zsqrtd.im_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast]
    have h1 := Int.mul_ediv_add_emod z.im (M : ℤ)
    have h2 : ((z.im % (M : ℤ)).toNat : ℤ) = z.im % (M : ℤ) := Int.toNat_of_nonneg hi_nn
    linarith

private lemma sum_mulChar_eq_zero_of_ne_one {m : GI} [Fintype (giMod m)]
    {χ : MulChar (giMod m) ℂ} (hχ : χ ≠ 1) :
    ∑ x : giMod m, χ x = 0 := by
  have hex : ∃ u : (giMod m)ˣ, χ u ≠ 1 := by
    by_contra h
    push Not at h
    apply hχ
    ext u
    rw [h u, MulChar.one_apply u.isUnit]
  obtain ⟨u, hu⟩ := hex
  have hmul : χ u * ∑ x : giMod m, χ x = ∑ x : giMod m, χ x := by
    rw [Finset.mul_sum]
    simp_rw [← map_mul]
    exact Fintype.sum_bijective (fun x => (u : giMod m) * x) (Units.mulLeft_bijective u) _ _ fun _ => rfl
  exact eq_zero_of_mul_eq_self_left hu hmul

private lemma sum_box_eq_zero_of_ne_one {m : GI} (hm : m ≠ 0) [Fintype (giMod m)]
    {χ : MulChar (giMod m) ℂ} (hχ : χ ≠ 1) :
    ∑ r ∈ Finset.range (normNat m), ∑ t ∈ Finset.range (normNat m),
      χ (giMk m ⟨(r : ℤ), (t : ℤ)⟩) = 0 := by
  classical
  let M := normNat m
  have hM : 0 < M := normNat_pos_iff.mpr hm
  have hMdvd : m ∣ (M : GI) := ⟨star m, (mul_star_eq_normNat m).symm⟩
  have : NeZero M := ⟨hM.ne'⟩
  let φ : ZMod M × ZMod M →+ giMod m :=
    { toFun := fun p => giMk m ⟨(p.1.val : ℤ), (p.2.val : ℤ)⟩
      map_zero' := by
        simp only [Prod.fst_zero, Prod.snd_zero, ZMod.val_zero, Nat.cast_zero]
        exact map_zero _
      map_add' := fun p q => by
        rw [← map_add, giMk_eq_iff]
        refine hMdvd.trans ⟨⟨-((p.1.val + q.1.val) / M : ℕ), -((p.2.val + q.2.val) / M : ℕ)⟩, ?_⟩
        ext
        · simp only [Zsqrtd.re_sub, Zsqrtd.re_add, Zsqrtd.re_mul, Zsqrtd.re_natCast,
            Zsqrtd.im_natCast, Prod.fst_add, ZMod.val_add]
          have h1 : (M : ℤ) * ((p.1.val + q.1.val) / M : ℕ) + ((p.1.val + q.1.val) % M : ℕ) =
              (p.1.val : ℤ) + (q.1.val : ℤ) := by
            exact_mod_cast Nat.div_add_mod (p.1.val + q.1.val) M
          linarith
        · simp only [Zsqrtd.im_sub, Zsqrtd.im_add, Zsqrtd.im_mul, Zsqrtd.re_natCast,
            Zsqrtd.im_natCast, Prod.snd_add, ZMod.val_add]
          have h2 : (M : ℤ) * ((p.2.val + q.2.val) / M : ℕ) + ((p.2.val + q.2.val) % M : ℕ) =
              (p.2.val : ℤ) + (q.2.val : ℤ) := by
            exact_mod_cast Nat.div_add_mod (p.2.val + q.2.val) M
          linarith }
  have hsurj : Function.Surjective φ := by
    intro x
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hM0 : (M : ℤ) ≠ 0 := by omega
    have hr_nn : 0 ≤ z.re % (M : ℤ) := Int.emod_nonneg z.re hM0
    have hr_lt : z.re % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos z.re (by omega)
    have hi_nn : 0 ≤ z.im % (M : ℤ) := Int.emod_nonneg z.im hM0
    have hi_lt : z.im % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos z.im (by omega)
    let r : ℕ := (z.re % (M : ℤ)).toNat
    let t : ℕ := (z.im % (M : ℤ)).toNat
    refine ⟨((r : ZMod M), (t : ZMod M)), ?_⟩
    change giMk m ⟨_, _⟩ = giMk m z
    rw [ZMod.val_natCast_of_lt (by omega : r < M), ZMod.val_natCast_of_lt (by omega : t < M), giMk_eq_iff]
    refine hMdvd.trans ⟨⟨-(z.re / (M : ℤ)), -(z.im / (M : ℤ))⟩, ?_⟩
    ext
    · simp only [Zsqrtd.re_sub, Zsqrtd.re_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast]
      have h1 := Int.mul_ediv_add_emod z.re (M : ℤ)
      have h2 : ((r : ℕ) : ℤ) = z.re % (M : ℤ) := Int.toNat_of_nonneg hr_nn
      linarith
    · simp only [Zsqrtd.im_sub, Zsqrtd.im_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast]
      have h1 := Int.mul_ediv_add_emod z.im (M : ℤ)
      have h2 : ((t : ℕ) : ℤ) = z.im % (M : ℤ) := Int.toNat_of_nonneg hi_nn
      linarith
  have hsum_eq : ∑ r ∈ Finset.range M, ∑ t ∈ Finset.range M, χ (giMk m ⟨(r : ℤ), (t : ℤ)⟩) =
      ∑ p : ZMod M × ZMod M, χ (φ p) := by
    rw [Fintype.sum_prod_type]
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [← Fin.sum_univ_eq_sum_range]
    have hval : ∀ (n : ℕ) [NeZero n] (k : Fin n), (ZMod.finEquiv n k).val = k.val := by
      intro n _ k
      cases n with
      | zero => exact absurd rfl (NeZero.ne 0)
      | succ n => rfl
    refine Fintype.sum_equiv (ZMod.finEquiv M).toEquiv _ _ fun r => ?_
    refine Fintype.sum_equiv (ZMod.finEquiv M).toEquiv _ _ fun t => ?_
    change χ (giMk m ⟨(r.val : ℤ), (t.val : ℤ)⟩) =
      χ (giMk m ⟨((ZMod.finEquiv M r).val : ℤ), ((ZMod.finEquiv M t).val : ℤ)⟩)
    rw [hval M r, hval M t]
  rw [hsum_eq]
  have hfiber : ∀ x : giMod m, (Finset.univ.filter (fun p : ZMod M × ZMod M => φ p = x)).card =
      Fintype.card φ.ker := by
    intro x
    obtain ⟨p₀, rfl⟩ := hsurj x
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨p, hp⟩ => ⟨p - p₀, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp [AddMonoidHom.mem_ker, map_sub, hp]⟩
        invFun := fun ⟨k, hk⟩ => ⟨k + p₀, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [map_add, AddMonoidHom.mem_ker.mp hk, zero_add]⟩
        left_inv := fun ⟨p, _⟩ => by ext <;> simp
        right_inv := fun ⟨k, _⟩ => by ext <;> simp }
  rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  have hinner : ∀ x : giMod m,
      ∑ p ∈ Finset.univ.filter (fun p => φ p = x), χ (φ p) = (Fintype.card φ.ker : ℂ) * χ x := by
    intro x
    calc ∑ p ∈ Finset.univ.filter (fun p => φ p = x), χ (φ p)
        = ∑ p ∈ Finset.univ.filter (fun p => φ p = x), χ x := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [(Finset.mem_filter.mp hp).2]
      _ = (Fintype.card φ.ker : ℂ) * χ x := by
          rw [Finset.sum_const, nsmul_eq_mul, hfiber x]
  simp_rw [hinner, ← Finset.mul_sum, sum_mulChar_eq_zero_of_ne_one hχ, mul_zero]

private def unitTrivSubgroup (m : GI) : Subgroup (MulChar (giMod m) ℂ) where
  carrier := {χ | χ (giMk m giI) = 1}
  mul_mem' {χ₁ χ₂} h₁ h₂ := by
    change (χ₁ * χ₂) (giMk m giI) = 1
    rw [MulChar.mul_apply, h₁, h₂, mul_one]
  one_mem' := by
    change (1 : MulChar (giMod m) ℂ) (giMk m giI) = 1
    exact MulChar.one_apply (giI_isUnit.map (giMk m))
  inv_mem' {χ} h := by
    change χ⁻¹ (giMk m giI) = 1
    have hmul : (χ * χ⁻¹) (giMk m giI) = 1 := by
      rw [mul_inv_cancel]
      exact MulChar.one_apply (giI_isUnit.map (giMk m))
    rw [MulChar.mul_apply, h, one_mul] at hmul
    exact hmul

private lemma unitTriv_apply_unit {m : GI} {χ : MulChar (giMod m) ℂ}
    (hχ : χ ∈ unitTrivSubgroup m) {u : GI} (hu : u ∈ giUnitsFinset) :
    χ (giMk m u) = 1 := by
  have hI : χ (giMk m giI) = 1 := hχ
  simp only [giUnitsFinset, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · simp
  · have hneg1 : (-1 : GI) = giI ^ 2 := giI_sq.symm
    rw [hneg1, map_pow, map_pow, hI, one_pow]
  · exact hI
  · have hnegI : -giI = giI ^ 3 := by ext <;> simp [giI, pow_succ]
    rw [hnegI, map_pow, map_pow, hI, one_pow]

private lemma unitTriv_apply_mul_unit {m : GI} {χ : MulChar (giMod m) ℂ}
    (hχ : χ ∈ unitTrivSubgroup m) {u : GI} (hu : u ∈ giUnitsFinset) (z : GI) :
    χ (giMk m (u * z)) = χ (giMk m z) := by
  rw [map_mul, map_mul, unitTriv_apply_unit hχ hu, one_mul]

private lemma sum_mulChar_orthog {m : GI} [Fintype (giMod m)] (a : GI) (ha : IsCoprime m a) (z : GI) :
    letI : Fintype (MulChar (giMod m) ℂ) := Fintype.ofFinite _
    letI : Fintype (giMod m)ˣ := Fintype.ofFinite _
    open Classical in
    ∑ χ : MulChar (giMod m) ℂ, (χ (giMk m a))⁻¹ * χ (giMk m z) =
      if m ∣ z - a then (Fintype.card (giMod m)ˣ : ℂ) else 0 := by
  classical
  let _ : Fintype (MulChar (giMod m) ℂ) := Fintype.ofFinite _
  let _ : Fintype (giMod m)ˣ := Fintype.ofFinite _
  have hau : IsUnit (giMk m a) := giMk_isUnit_iff.mpr ha
  obtain ⟨u, hu⟩ := hau
  have hinv : ∀ χ : MulChar (giMod m) ℂ, (χ (giMk m a))⁻¹ * χ (giMk m z) =
      χ ((u⁻¹ : (giMod m)ˣ) * giMk m z) := by
    intro χ
    rw [map_mul]
    congr 1
    have hmul : χ (giMk m a) * χ (u⁻¹ : (giMod m)ˣ) = 1 := by
      rw [← map_mul, ← hu, Units.mul_inv, map_one]
    exact (eq_inv_of_mul_eq_one_right hmul).symm
  simp_rw [hinv]
  by_cases hdiv : m ∣ z - a
  · have heq : (u⁻¹ : (giMod m)ˣ) * giMk m z = 1 := by
      have hz : giMk m z = giMk m a := (giMk_eq_iff m z a).mpr hdiv
      rw [hz, ← hu, Units.inv_mul]
    rw [if_pos hdiv, heq]
    simp only [map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hcard := MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity (giMod m) ℂ
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
    exact_mod_cast hcard
  · rw [if_neg hdiv]
    have hne : (u⁻¹ : (giMod m)ˣ) * giMk m z ≠ 1 := by
      intro heq
      apply hdiv
      rw [← giMk_eq_iff]
      have := congrArg (fun x => (u : giMod m) * x) heq
      rw [← mul_assoc, Units.mul_inv, one_mul, mul_one, hu] at this
      exact this
    obtain ⟨χ₀, hχ₀⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity (giMod m) ℂ hne
    have hmul : χ₀ ((u⁻¹ : (giMod m)ˣ) * giMk m z) *
        ∑ χ : MulChar (giMod m) ℂ, χ ((u⁻¹ : (giMod m)ˣ) * giMk m z) =
        ∑ χ : MulChar (giMod m) ℂ, χ ((u⁻¹ : (giMod m)ˣ) * giMk m z) := by
      rw [Finset.mul_sum]
      simp_rw [← MulChar.mul_apply]
      exact Fintype.sum_bijective (fun χ => χ₀ * χ) (Group.mulLeft_bijective χ₀) _ _ fun _ => rfl
    exact eq_zero_of_mul_eq_self_left hχ₀ hmul

private lemma sum_unitTriv_orthog {m : GI} [Fintype (giMod m)] (a : GI) (ha : IsCoprime m a) (z : GI) :
    let _ : Fintype (unitTrivSubgroup m) := Fintype.ofFinite _
    letI : Fintype (giMod m)ˣ := Fintype.ofFinite _
    open Classical in
    4 * ∑ χ : unitTrivSubgroup m, (χ.val (giMk m a))⁻¹ * χ.val (giMk m z) =
      (Fintype.card (giMod m)ˣ : ℂ) *
        ((giUnitsFinset.filter (fun u => m ∣ u * z - a)).card : ℂ) := by
  classical
  let _ : Fintype (MulChar (giMod m) ℂ) := Fintype.ofFinite _
  let _ : Fintype (unitTrivSubgroup m) := Fintype.ofFinite _
  let _ : Fintype (giMod m)ˣ := Fintype.ofFinite _
  have hsum_u : ∀ χ : MulChar (giMod m) ℂ,
      ∑ u ∈ giUnitsFinset, χ (giMk m u) = if χ ∈ unitTrivSubgroup m then (4 : ℂ) else 0 := by
    intro χ
    have h4 : giUnitsFinset = {1, -1, giI, -giI} := rfl
    have hc4 : χ (giMk m giI) ^ 4 = 1 := by
      rw [← map_pow, ← map_pow, giI_pow_four, map_one, map_one]
    have hvals : ∑ u ∈ giUnitsFinset, χ (giMk m u) =
        1 + χ (giMk m giI) ^ 2 + χ (giMk m giI) + χ (giMk m giI) ^ 3 := by
      have hd1 : (1 : GI) ∉ ({-1, giI, -giI} : Finset GI) := by decide
      have hd2 : (-1 : GI) ∉ ({giI, -giI} : Finset GI) := by decide
      have hd3 : giI ∉ ({-giI} : Finset GI) := by decide
      rw [h4, Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_insert hd3,
        Finset.sum_singleton, map_one, map_one]
      have hneg1 : (-1 : GI) = giI ^ 2 := giI_sq.symm
      have hnegI : -giI = giI ^ 3 := by ext <;> simp [giI, pow_succ]
      rw [hneg1, hnegI, map_pow, map_pow, map_pow, map_pow]
      ring
    rw [hvals]
    split_ifs with hmem
    · have hI : χ (giMk m giI) = 1 := hmem
      rw [hI]; norm_num
    · have hI : χ (giMk m giI) ≠ 1 := hmem
      have hfac : (1 - χ (giMk m giI)) * (1 + χ (giMk m giI) ^ 2 + χ (giMk m giI) + χ (giMk m giI) ^ 3) = 0 := by
        linear_combination -hc4
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr (Ne.symm hI))
  calc 4 * ∑ χ : unitTrivSubgroup m, (χ.val (giMk m a))⁻¹ * χ.val (giMk m z)
      = ∑ χ : MulChar (giMod m) ℂ,
          (if χ ∈ unitTrivSubgroup m then (4 : ℂ) else 0) * ((χ (giMk m a))⁻¹ * χ (giMk m z)) := by
        rw [Finset.mul_sum, ← Finset.sum_subtype (Finset.univ.filter (· ∈ unitTrivSubgroup m))
          (by simp) (fun χ => 4 * ((χ (giMk m a))⁻¹ * χ (giMk m z)))]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun χ _ => ?_
        split_ifs <;> ring
    _ = ∑ χ : MulChar (giMod m) ℂ,
          (∑ u ∈ giUnitsFinset, χ (giMk m u)) * ((χ (giMk m a))⁻¹ * χ (giMk m z)) := by
        simp_rw [hsum_u]
    _ = ∑ u ∈ giUnitsFinset, ∑ χ : MulChar (giMod m) ℂ,
          (χ (giMk m a))⁻¹ * χ (giMk m (u * z)) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun χ _ => ?_
        rw [map_mul, map_mul]; ring
    _ = ∑ u ∈ giUnitsFinset, if m ∣ u * z - a then (Fintype.card (giMod m)ˣ : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun u _ => sum_mulChar_orthog a ha (u * z)
    _ = (Fintype.card (giMod m)ˣ : ℂ) * ((giUnitsFinset.filter (fun u => m ∣ u * z - a)).card : ℂ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-! ### Module 4: Multiplicative arithmetic functions, principal `L(s, χ₀)`, and analytic continuation to `Re s > 0` -/

private lemma unitTriv_apply_toQ {m : GI} {χ : MulChar (giMod m) ℂ}
    (hχ : χ ∈ unitTrivSubgroup m) (z : GI) :
    χ (giMk m (toQ z)) = χ (giMk m z) := by
  by_cases hz : z = 0
  · simp [toQ, hz]
  · simp only [toQ, dif_neg hz]
    exact unitTriv_apply_mul_unit hχ (existsUnique_unit_mul_inQ hz).choose_spec.1.1 z

private lemma norm_mulChar_le_one {m : GI} [Fintype (giMod m)] (χ : MulChar (giMod m) ℂ) (x : giMod m) :
    ‖χ x‖ ≤ 1 := by
  by_cases hx : IsUnit x
  · let _ : Fintype (giMod m)ˣ := Fintype.ofFinite _
    have hpow : χ x ^ Fintype.card (giMod m)ˣ = 1 := by
      rw [← map_pow, ← hx.unit_spec, ← Units.val_pow_eq_pow_val, pow_card_eq_one,
        Units.val_one, map_one]
    have hn : ‖χ x‖ ^ Fintype.card (giMod m)ˣ = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hpos : 0 < Fintype.card (giMod m)ˣ := Fintype.card_pos
    have h1 : ‖χ x‖ = 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ‖χ x‖ ^ Fintype.card (giMod m)ˣ < 1 :=
          pow_lt_one₀ (norm_nonneg _) hlt hpos.ne'
        linarith
      · have : 1 < ‖χ x‖ ^ Fintype.card (giMod m)ˣ :=
          one_lt_pow₀ hgt hpos.ne'
        linarith
    exact h1.le
  · rw [MulChar.map_nonunit _ hx, norm_zero]
    exact zero_le_one

private noncomputable def charArith (m : GI) (χ : MulChar (giMod m) ℂ) : ArithmeticFunction ℂ where
  toFun n := ∑ z ∈ QNorm n, χ (giMk m z)
  map_zero' := by simp [QNorm_zero]

private lemma charArith_isMultiplicative {m : GI} {χ : MulChar (giMod m) ℂ}
    (hχ : χ ∈ unitTrivSubgroup m) : (charArith m χ).IsMultiplicative := by
  constructor
  · simp [charArith, QNorm_one]
  · intro a b hab
    change ∑ z ∈ QNorm (a * b), χ (giMk m z) =
      (∑ z ∈ QNorm a, χ (giMk m z)) * (∑ z ∈ QNorm b, χ (giMk m z))
    obtain ⟨himg, hinj⟩ := QNorm_mul_coprime hab
    rw [himg, Finset.sum_image (by intro p hp q hq heq; exact hinj hp hq heq)]
    have hpt : ∀ p : GI × GI, χ (giMk m (toQ (p.1 * p.2))) = χ (giMk m p.1) * χ (giMk m p.2) :=
      fun p => by rw [unitTriv_apply_toQ hχ, map_mul, map_mul]
    simp_rw [hpt]
    rw [Finset.sum_product, Finset.sum_mul_sum]

private lemma charArith_apply_two_pow {m : GI} {χ : MulChar (giMod m) ℂ}
    (hχ : χ ∈ unitTrivSubgroup m) (k : ℕ) :
    charArith m χ (2 ^ k) = χ (giMk m ⟨1, 1⟩) ^ k := by
  change ∑ z ∈ QNorm (2 ^ k), χ (giMk m z) = _
  rw [QNorm_prime_two k, Finset.sum_singleton, unitTriv_apply_toQ hχ, map_pow, map_pow]

private lemma charArith_apply_prime_mod_three_pow {m : GI} {χ : MulChar (giMod m) ℂ}
    {p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) (k : ℕ) :
    charArith m χ (p ^ k) = if Even k then χ (giMk m (p : GI)) ^ (k / 2) else 0 := by
  change ∑ z ∈ QNorm (p ^ k), χ (giMk m z) = _
  rw [QNorm_prime_mod_three hp h3 k]
  split_ifs <;> simp [map_pow]

private lemma charArith_apply_prime_mod_one_pow {m : GI} {χ : MulChar (giMod m) ℂ}
    (hχ : χ ∈ unitTrivSubgroup m) {p : ℕ} (hp : p.Prime) {π₁ π₂ : GI}
    (hq₁ : InQ π₁) (hq₂ : InQ π₂) (hp₁ : Prime π₁) (hp₂ : Prime π₂) (hne : π₁ ≠ π₂)
    (hn₁ : normNat π₁ = p) (hn₂ : normNat π₂ = p) (hprod : (p : GI) = (-giI) * π₁ * π₂) (k : ℕ) :
    charArith m χ (p ^ k) =
      ∑ j ∈ Finset.range (k + 1), χ (giMk m π₁) ^ j * χ (giMk m π₂) ^ (k - j) := by
  change ∑ z ∈ QNorm (p ^ k), χ (giMk m z) = _
  obtain ⟨himg, hinj⟩ := QNorm_prime_mod_one hp hq₁ hq₂ hp₁ hp₂ hne hn₁ hn₂ hprod k
  rw [himg, Finset.sum_image (by intro i hi j hj heq; exact hinj hi hj heq)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [unitTriv_apply_toQ hχ, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]

private noncomputable def rQArith : ArithmeticFunction ℂ where
  toFun n := ((QNorm n).card : ℂ)
  map_zero' := by simp [QNorm_zero]

private lemma rQArith_isMultiplicative : rQArith.IsMultiplicative := by
  constructor
  · simp [rQArith, QNorm_one]
  · intro a b hab
    change ((QNorm (a * b)).card : ℂ) = ((QNorm a).card : ℂ) * ((QNorm b).card : ℂ)
    obtain ⟨himg, hinj⟩ := QNorm_mul_coprime hab
    rw [himg, Finset.card_image_of_injOn hinj, Finset.card_product, Nat.cast_mul]

private lemma norm_charArith_le_rQArith {m : GI} [Fintype (giMod m)] (χ : MulChar (giMod m) ℂ) (n : ℕ) :
    ‖charArith m χ n‖ ≤ (QNorm n).card := by
  change ‖∑ z ∈ QNorm n, χ (giMk m z)‖ ≤ _
  calc ‖∑ z ∈ QNorm n, χ (giMk m z)‖
      ≤ ∑ z ∈ QNorm n, ‖χ (giMk m z)‖ := norm_sum_le _ _
    _ ≤ ∑ _z ∈ QNorm n, (1 : ℝ) := Finset.sum_le_sum fun z _ => norm_mulChar_le_one χ _
    _ = (QNorm n).card := by simp

/-! #### Non-trivial Dirichlet character `χ₄` mod 4 and Jacobi's two-square identity -/

private def χ₄Fun (x : ZMod 4) : ℂ :=
  if x = 1 then 1 else if x = 3 then -1 else 0

private lemma χ₄Fun_0 : χ₄Fun 0 = 0 := by simp [χ₄Fun, show (0 : ZMod 4) ≠ 1 by decide, show (0 : ZMod 4) ≠ 3 by decide]
private lemma χ₄Fun_1 : χ₄Fun 1 = 1 := by simp [χ₄Fun]
private lemma χ₄Fun_2 : χ₄Fun 2 = 0 := by simp [χ₄Fun, show (2 : ZMod 4) ≠ 1 by decide, show (2 : ZMod 4) ≠ 3 by decide]
private lemma χ₄Fun_3 : χ₄Fun 3 = -1 := by simp [χ₄Fun, show (3 : ZMod 4) ≠ 1 by decide]

private def χ₄ : DirichletCharacter ℂ 4 where
  toFun := χ₄Fun
  map_one' := χ₄Fun_1
  map_mul' a b := by
    have hmul : ∀ x y : ZMod 4, χ₄Fun (x * y) = χ₄Fun x * χ₄Fun y := by
      intro x y
      fin_cases x <;> fin_cases y
      · show χ₄Fun 0 = χ₄Fun 0 * χ₄Fun 0; simp [χ₄Fun_0]
      · show χ₄Fun 0 = χ₄Fun 0 * χ₄Fun 1; simp [χ₄Fun_0, χ₄Fun_1]
      · show χ₄Fun 0 = χ₄Fun 0 * χ₄Fun 2; simp [χ₄Fun_0, χ₄Fun_2]
      · show χ₄Fun 0 = χ₄Fun 0 * χ₄Fun 3; simp [χ₄Fun_0, χ₄Fun_3]
      · show χ₄Fun 0 = χ₄Fun 1 * χ₄Fun 0; simp [χ₄Fun_0, χ₄Fun_1]
      · show χ₄Fun 1 = χ₄Fun 1 * χ₄Fun 1; simp [χ₄Fun_1]
      · show χ₄Fun 2 = χ₄Fun 1 * χ₄Fun 2; simp [χ₄Fun_1, χ₄Fun_2]
      · show χ₄Fun 3 = χ₄Fun 1 * χ₄Fun 3; simp [χ₄Fun_1, χ₄Fun_3]
      · show χ₄Fun 0 = χ₄Fun 2 * χ₄Fun 0; simp [χ₄Fun_0, χ₄Fun_2]
      · show χ₄Fun 2 = χ₄Fun 2 * χ₄Fun 1; simp [χ₄Fun_1, χ₄Fun_2]
      · show χ₄Fun 0 = χ₄Fun 2 * χ₄Fun 2; simp [χ₄Fun_0, χ₄Fun_2]
      · show χ₄Fun 2 = χ₄Fun 2 * χ₄Fun 3; simp [χ₄Fun_2, χ₄Fun_3]
      · show χ₄Fun 0 = χ₄Fun 3 * χ₄Fun 0; simp [χ₄Fun_0, χ₄Fun_3]
      · show χ₄Fun 3 = χ₄Fun 3 * χ₄Fun 1; simp [χ₄Fun_1, χ₄Fun_3]
      · show χ₄Fun 2 = χ₄Fun 3 * χ₄Fun 2; simp [χ₄Fun_2, χ₄Fun_3]
      · show χ₄Fun 1 = χ₄Fun 3 * χ₄Fun 3; simp [χ₄Fun_1, χ₄Fun_3]
    exact hmul a b
  map_nonunit' a ha := by
    fin_cases a
    · exact χ₄Fun_0
    · exact absurd isUnit_one ha
    · exact χ₄Fun_2
    · exfalso; apply ha
      exact isUnit_iff_exists_inv.mpr ⟨3, by decide⟩

private lemma χ₄_ne_one : χ₄ ≠ 1 := by
  intro h
  have h3 : χ₄ (3 : ZMod 4) = (1 : DirichletCharacter ℂ 4) (3 : ZMod 4) := congrArg (fun f => f 3) h
  have hu : IsUnit (3 : ZMod 4) := isUnit_iff_exists_inv.mpr ⟨3, by decide⟩
  rw [MulChar.one_apply hu] at h3
  have hv : χ₄ (3 : ZMod 4) = -1 := χ₄Fun_3
  rw [hv] at h3
  norm_num at h3

private lemma χ₄_apply_nat (n : ℕ) :
    χ₄ (n : ZMod 4) = if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0 := by
  have h4 : (n : ZMod 4) = ((n % 4 : ℕ) : ZMod 4) := by
    rw [← ZMod.natCast_mod]
  rw [h4]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
  interval_cases (n % 4)
  · simp [χ₄, χ₄Fun_0]
  · simp [χ₄, χ₄Fun_1]
  · simp [χ₄, χ₄Fun_2]
  · simp [χ₄, χ₄Fun_3]

private noncomputable def χ₄Arith : ArithmeticFunction ℂ where
  toFun n := if n = 0 then 0 else χ₄ n
  map_zero' := rfl

private lemma χ₄Arith_isMultiplicative : χ₄Arith.IsMultiplicative := by
  constructor
  · simp [χ₄Arith]
  · intro a b _
    by_cases ha : a = 0
    · simp [χ₄Arith, ha]
    · by_cases hb : b = 0
      · simp [χ₄Arith, hb]
      · simp [χ₄Arith, mul_ne_zero ha hb, ha, hb]

private lemma isMultiplicative_eq_of_prime_pow {f g : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative) (hg : g.IsMultiplicative)
    (h : ∀ p : ℕ, p.Prime → ∀ k : ℕ, f (p ^ k) = g (p ^ k)) : f = g := by
  ext n
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => rw [hf.1, hg.1]
  | prime_pow p k hp _ => exact h p hp k
  | coprime a b ha hb hcop iha ihb =>
    rw [hf.2 hcop, hg.2 hcop, iha, ihb]

private lemma mul_apply_prime_pow (f g : ArithmeticFunction ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (f * g) (p ^ k) = ∑ j ∈ Finset.range (k + 1), f (p ^ j) * g (p ^ (k - j)) := by
  rw [ArithmeticFunction.mul_apply]
  have hdiv : (p ^ k).divisorsAntidiagonal =
      (Finset.range (k + 1)).image (fun j => (p ^ j, p ^ (k - j))) := by
    ext ⟨a, b⟩
    simp only [Nat.mem_divisorsAntidiagonal, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨hab, _⟩
      have ha_dvd : a ∣ p ^ k := ⟨b, hab.symm⟩
      rw [Nat.dvd_prime_pow hp] at ha_dvd
      obtain ⟨j, hjk, rfl⟩ := ha_dvd
      refine ⟨j, by omega, rfl, ?_⟩
      have hpos : 0 < p ^ j := pow_pos hp.pos j
      have : p ^ j * b = p ^ j * p ^ (k - j) := by
        rw [hab, ← pow_add, Nat.add_sub_of_le hjk]
      exact (Nat.eq_of_mul_eq_mul_left hpos this).symm
    · rintro ⟨j, hj, rfl, rfl⟩
      exact ⟨by rw [← pow_add, Nat.add_sub_of_le (by omega)], pow_ne_zero k hp.ne_zero⟩
  have hinj : Set.InjOn (fun j => (p ^ j, p ^ (k - j))) (Finset.range (k + 1) : Set ℕ) := by
    intro j₁ _ j₂ _ heq
    exact Nat.pow_right_injective hp.two_le (Prod.mk.inj heq).1
  rw [hdiv, Finset.sum_image (by intro i hi j hj h; exact hinj hi hj h)]

private lemma rQArith_eq_zeta_mul_χ₄ :
    rQArith = (ArithmeticFunction.zeta : ArithmeticFunction ℂ) * χ₄Arith := by
  refine isMultiplicative_eq_of_prime_pow rQArith_isMultiplicative
    (ArithmeticFunction.isMultiplicative_zeta.natCast.mul χ₄Arith_isMultiplicative) fun p hp k => ?_
  rw [mul_apply_prime_pow _ _ hp k]
  have hzeta : ∀ j : ℕ, (ArithmeticFunction.zeta : ArithmeticFunction ℂ) (p ^ j) = 1 := fun j => by
    simp [ArithmeticFunction.zeta_apply, hp.ne_zero]
  simp_rw [hzeta, one_mul]
  have hpmod : p = 2 ∨ p % 4 = 1 ∨ p % 4 = 3 := by
    have h2 := hp.two_le
    by_cases he : p = 2
    · exact Or.inl he
    · have hodd : p % 2 = 1 := hp.odd_of_ne_two he |> Nat.odd_iff.mp
      omega
  rcases hpmod with rfl | h1 | h3
  · -- p = 2
    change ((QNorm (2 ^ k)).card : ℂ) = _
    rw [QNorm_prime_two k, Finset.card_singleton, Nat.cast_one]
    have hterm : ∀ j ∈ Finset.range (k + 1), χ₄Arith (2 ^ (k - j)) = if j = k then 1 else 0 := by
      intro j hj
      rw [Finset.mem_range] at hj
      by_cases hjk : j = k
      · subst hjk; simp [χ₄Arith]
      · rw [if_neg hjk]
        have hpos : 1 ≤ k - j := by omega
        change (if 2 ^ (k - j) = 0 then 0 else χ₄ (2 ^ (k - j) : ℕ)) = 0
        rw [if_neg (pow_ne_zero _ (by decide)), χ₄_apply_nat]
        have heven : 2 ^ (k - j) % 2 = 0 := by
          obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - j ≠ 0)
          rw [ht, pow_succ]; omega
        rw [if_neg (by omega), if_neg (by omega)]
    rw [Finset.sum_congr rfl hterm]
    simp
  · -- p % 4 = 1
    obtain ⟨π₁, π₂, hq₁, hq₂, hp₁, hp₂, hne, hn₁, hn₂, hprod⟩ :=
      exists_split_primes_of_mod_four_eq_one hp h1
    change ((QNorm (p ^ k)).card : ℂ) = _
    obtain ⟨himg, hinj⟩ := QNorm_prime_mod_one hp hq₁ hq₂ hp₁ hp₂ hne hn₁ hn₂ hprod k
    rw [himg, Finset.card_image_of_injOn hinj, Finset.card_range]
    have hterm : ∀ j ∈ Finset.range (k + 1), χ₄Arith (p ^ (k - j)) = 1 := by
      intro j _
      change (if p ^ (k - j) = 0 then 0 else χ₄ (p ^ (k - j) : ℕ)) = 1
      rw [if_neg (pow_ne_zero _ hp.ne_zero), Nat.cast_pow, map_pow, χ₄_apply_nat, if_pos h1, one_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · -- p % 4 = 3
    change ((QNorm (p ^ k)).card : ℂ) = _
    rw [QNorm_prime_mod_three hp h3 k]
    have hterm : ∀ j ∈ Finset.range (k + 1), χ₄Arith (p ^ (k - j)) = (-1 : ℂ) ^ (k - j) := by
      intro j _
      change (if p ^ (k - j) = 0 then 0 else χ₄ (p ^ (k - j) : ℕ)) = _
      rw [if_neg (pow_ne_zero _ hp.ne_zero), Nat.cast_pow, map_pow, χ₄_apply_nat,
        if_neg (by omega), if_pos h3]
    rw [Finset.sum_congr rfl hterm]
    have hrev : ∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ (k - j) =
        ∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ j := by
      simpa [Nat.sub_sub_self] using Finset.sum_range_reflect (fun j => (-1 : ℂ) ^ j) (k + 1)
    rw [hrev]
    have hgeom : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ j = if Even m then 1 else 0 := by
      intro m
      induction m with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        by_cases he : Even n
        · have ho : ¬ Even (n + 1) := by obtain ⟨t, rfl⟩ := he; intro ⟨u, hu⟩; omega
          rw [if_pos he, if_neg ho, pow_succ, he.neg_one_pow]; norm_num
        · have he' : Even (n + 1) := by
            rcases Nat.even_or_odd n with h | ⟨t, rfl⟩
            · exact absurd h he
            · exact ⟨t + 1, by omega⟩
          rw [if_neg he, if_pos he', he'.neg_one_pow, zero_add]
    rw [hgeom k]
    split_ifs <;> simp

private lemma LSeriesSummable_χ₄Arith {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable ⇑χ₄Arith s := by
  have h := DirichletCharacter.LSeriesSummable_of_one_lt_re χ₄ hs
  refine h.congr fun n => ?_
  by_cases hn : n = 0
  · simp [LSeries.term, hn]
  · simp [LSeries.term, hn, χ₄Arith]

private lemma LSeries_χ₄Arith_eq {s : ℂ} (hs : 1 < s.re) :
    LSeries ⇑χ₄Arith s = DirichletCharacter.LFunction χ₄ s := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ₄ hs]
  refine LSeries_congr (fun {n} hn => ?_) s
  simp [χ₄Arith, hn]

private lemma LSeriesSummable_rQArith {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable ⇑rQArith s := by
  rw [rQArith_eq_zeta_mul_χ₄]
  refine ArithmeticFunction.LSeriesSummable_mul ?_ (LSeriesSummable_χ₄Arith hs)
  have h1 : LSeriesSummable 1 s := LSeriesSummable_one_iff.mpr hs
  refine h1.congr fun n => ?_
  by_cases hn : n = 0
  · simp [LSeries.term, hn]
  · simp [LSeries.term, hn, ArithmeticFunction.zeta_apply]

private lemma LSeries_rQArith_eq {s : ℂ} (hs : 1 < s.re) :
    LSeries ⇑rQArith s = riemannZeta s * DirichletCharacter.LFunction χ₄ s := by
  rw [rQArith_eq_zeta_mul_χ₄]
  have hzeta : LSeriesSummable ⇑(ArithmeticFunction.zeta : ArithmeticFunction ℂ) s := by
    have h1 : LSeriesSummable 1 s := LSeriesSummable_one_iff.mpr hs
    refine h1.congr fun n => ?_
    by_cases hn : n = 0
    · simp [LSeries.term, hn]
    · simp [LSeries.term, hn, ArithmeticFunction.zeta_apply]
  have hzeta_eq : LSeries ⇑(ArithmeticFunction.zeta : ArithmeticFunction ℂ) s = riemannZeta s := by
    rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs]
    refine LSeries_congr (fun {n} hn => ?_) s
    simp [ArithmeticFunction.zeta_apply, hn]
  rw [ArithmeticFunction.LSeries_mul' hzeta (LSeriesSummable_χ₄Arith hs),
    hzeta_eq, LSeries_χ₄Arith_eq hs]

private lemma LSeriesSummable_charArith {m : GI} [Fintype (giMod m)]
    (χ : MulChar (giMod m) ℂ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable ⇑(charArith m χ) s := by
  have hbase := (LSeriesSummable_rQArith hs).norm
  refine Summable.of_norm_bounded hbase fun n => ?_
  by_cases hn : n = 0
  · simp [LSeries.term, hn]
  · simp only [LSeries.term, hn, ↓reduceIte, norm_div]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    have hle := norm_charArith_le_rQArith χ n
    have hrq : ‖rQArith n‖ = ((QNorm n).card : ℝ) := by
      simp [rQArith]
    rwa [hrq]

/-! #### Principal character `χ = 1`: finite Euler factor identity and meromorphic continuation -/

private noncomputable def badPrimes (m : GI) : Finset GI :=
  (UniqueFactorizationMonoid.factors m).toFinset.image toQ

private lemma mem_badPrimes_iff {m : GI} (hm : m ≠ 0) {π : GI} :
    π ∈ badPrimes m ↔ InQ π ∧ Prime π ∧ π ∣ m := by
  simp only [badPrimes, Finset.mem_image, Multiset.mem_toFinset]
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hqp : Prime q := UniqueFactorizationMonoid.prime_of_factor q hq
    have hqdvd : q ∣ m :=
      (Multiset.dvd_prod hq).trans (UniqueFactorizationMonoid.factors_prod hm).dvd
    have hass := toQ_associated q
    exact ⟨toQ_inQ hqp.ne_zero, hass.symm.prime hqp, hass.dvd.trans hqdvd⟩
  · rintro ⟨hq, hp, hdvd⟩
    obtain ⟨q, hq_mem, hass⟩ :=
      UniqueFactorizationMonoid.exists_mem_factors_of_dvd hm hp.irreducible hdvd
    refine ⟨q, hq_mem, ?_⟩
    have := toQ_eq_iff_associated.mpr hass.symm
    rwa [toQ_eq_of_inQ hq] at this

private lemma not_isCoprime_iff_dvd_of_prime {m π : GI} (hπ : Prime π) :
    ¬ IsCoprime m π ↔ π ∣ m := by
  constructor
  · intro hnc
    by_contra hndvd
    apply hnc
    let g := EuclideanDomain.gcd m π
    have hgπ : g ∣ π := EuclideanDomain.gcd_dvd_right m π
    have hgm : g ∣ m := EuclideanDomain.gcd_dvd_left m π
    rcases hπ.irreducible.dvd_iff.mp hgπ with hgu | hga
    · obtain ⟨u, hu⟩ := hgu
      refine ⟨(u⁻¹ : GIˣ) * EuclideanDomain.gcdA m π, (u⁻¹ : GIˣ) * EuclideanDomain.gcdB m π, ?_⟩
      have hbez : g = m * EuclideanDomain.gcdA m π + π * EuclideanDomain.gcdB m π :=
        EuclideanDomain.gcd_eq_gcd_ab m π
      calc ((u⁻¹ : GIˣ) * EuclideanDomain.gcdA m π) * m + ((u⁻¹ : GIˣ) * EuclideanDomain.gcdB m π) * π
          = (u⁻¹ : GIˣ) * (m * EuclideanDomain.gcdA m π + π * EuclideanDomain.gcdB m π) := by ring
        _ = (u⁻¹ : GIˣ) * g := by rw [← hbez]
        _ = (u⁻¹ : GIˣ) * (u : GIˣ) := by rw [hu]
        _ = 1 := by simp
    · exact absurd (hga.dvd.trans hgm) hndvd
  · intro hdvd ⟨s, t, hst⟩
    have h1 : π ∣ 1 := by
      have : π ∣ s * m + t * π := dvd_add (hdvd.mul_left s) (dvd_mul_left π t)
      rwa [hst] at this
    exact hπ.not_isUnit (isUnit_of_dvd_one h1)

private def eulerFactorArith (π : GI) : ArithmeticFunction ℂ where
  toFun n := if n = 0 then 0 else if n = 1 then 1 else if n = normNat π then -1 else 0
  map_zero' := rfl

private lemma eulerFactorArith_apply (π : GI) (n : ℕ) :
    eulerFactorArith π n = if n = 0 then 0 else if n = 1 then 1 else if n = normNat π then -1 else 0 :=
  rfl

private lemma eulerFactorArith_isMultiplicative {π : GI} (hπ : Prime π) :
    (eulerFactorArith π).IsMultiplicative := by
  have hgt : 1 < normNat π := by
    have h0 : normNat π ≠ 0 := mt normNat_eq_zero_iff.mp hπ.ne_zero
    have h1 : normNat π ≠ 1 := mt normNat_eq_one_iff.mp hπ.not_isUnit
    omega
  obtain ⟨p, hp, _, hnorm⟩ := exists_natPrime_of_prime hπ
  constructor
  · simp [eulerFactorArith]
  · intro a b hab
    change (if a * b = 0 then (0 : ℂ) else if a * b = 1 then 1 else if a * b = normNat π then -1 else 0) =
      (if a = 0 then 0 else if a = 1 then 1 else if a = normNat π then -1 else 0) *
      (if b = 0 then 0 else if b = 1 then 1 else if b = normNat π then -1 else 0)
    by_cases ha0 : a = 0
    · subst ha0; simp
    · by_cases hb0 : b = 0
      · subst hb0; simp
      · rw [if_neg (mul_ne_zero ha0 hb0), if_neg ha0, if_neg hb0]
        by_cases ha : a = 1
        · subst ha; simp
        · by_cases hb : b = 1
          · subst hb; simp
          · have hab1 : a * b ≠ 1 := by intro h; exact ha (mul_eq_one.mp h).1
            have habq : a * b ≠ normNat π := by
              intro h
              have ha_dvd : a ∣ normNat π := ⟨b, h.symm⟩
              have hb_dvd : b ∣ normNat π := ⟨a, by linarith⟩
              have hdvd_p : ∀ x : ℕ, x ≠ 1 → x ∣ normNat π → p ∣ x := by
                intro x hx1 hxd
                rcases hnorm with hnp | ⟨hnp, _⟩
                · rw [hnp] at hxd
                  rcases hp.eq_one_or_self_of_dvd x hxd with rfl | rfl
                  · exact absurd rfl hx1
                  · exact dvd_rfl
                · rw [hnp, Nat.dvd_prime_pow hp] at hxd
                  obtain ⟨k, _, rfl⟩ := hxd
                  have hk0 : k ≠ 0 := fun h0 => hx1 (by simp [h0])
                  exact dvd_pow_self p hk0
              exact hp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd (hdvd_p a ha ha_dvd) (hdvd_p b hb hb_dvd))
            rw [if_neg hab1, if_neg habq, if_neg ha, if_neg hb]
            by_cases haq : a = normNat π
            · rw [if_pos haq]
              have hbq : b ≠ normNat π := by
                intro hbq; rw [haq, hbq] at hab
                have : normNat π ∣ 1 := hab.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl dvd_rfl
                have := Nat.le_of_dvd Nat.zero_lt_one this; omega
              rw [if_neg hbq, mul_zero]
            · rw [if_neg haq, zero_mul]

private lemma LSeriesSummable_eulerFactorArith (π : GI) (s : ℂ) :
    LSeriesSummable ⇑(eulerFactorArith π) s := by
  refine summable_of_ne_finset_zero (s := {1, normNat π}) fun n hn => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  simp [LSeries.term, eulerFactorArith, hn.1, hn.2]

private lemma LSeries_eulerFactorArith_eq {π : GI} (hπ : Prime π) (s : ℂ) :
    LSeries ⇑(eulerFactorArith π) s = 1 - (normNat π : ℂ) ^ (-s) := by
  have hgt : 1 < normNat π := by
    have h0 : normNat π ≠ 0 := mt normNat_eq_zero_iff.mp hπ.ne_zero
    have h1 : normNat π ≠ 1 := mt normNat_eq_one_iff.mp hπ.not_isUnit
    omega
  rw [LSeries, tsum_eq_sum (s := {1, normNat π})]
  · rw [Finset.sum_pair (by omega : (1 : ℕ) ≠ normNat π)]
    simp only [LSeries.term, one_ne_zero, ↓reduceIte, eulerFactorArith_apply, Nat.cast_one, one_cpow,
      div_one, show normNat π ≠ 0 by omega, show normNat π ≠ 1 by omega]
    rw [neg_div, one_div, cpow_neg, sub_eq_add_neg]
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [LSeries.term, eulerFactorArith_apply, hn.1, hn.2]

private noncomputable def mFilterArith (m : GI) : ArithmeticFunction ℂ :=
  ∏ π ∈ badPrimes m, eulerFactorArith π

private lemma finset_prod_isMultiplicative {ι : Type*} (s : Finset ι)
    (f : ι → ArithmeticFunction ℂ) (hf : ∀ i ∈ s, (f i).IsMultiplicative) :
    (∏ i ∈ s, f i).IsMultiplicative := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact ArithmeticFunction.isMultiplicative_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma LSeries_finset_prod {ι : Type*} (s : Finset ι)
    (f : ι → ArithmeticFunction ℂ) (z : ℂ)
    (hf : ∀ i ∈ s, LSeriesSummable ⇑(f i) z) :
    LSeriesSummable ⇑(∏ i ∈ s, f i) z ∧
    LSeries ⇑(∏ i ∈ s, f i) z = ∏ i ∈ s, LSeries ⇑(f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_⟩
    · refine summable_of_ne_finset_zero (s := {1}) fun n hn => ?_
      simp only [Finset.mem_singleton] at hn
      simp [LSeries.term, hn]
    · simp only [Finset.prod_empty]
      rw [LSeries, tsum_eq_sum (s := {1})]
      · simp [LSeries.term]
      · intro n hn; simp only [Finset.mem_singleton] at hn
        simp [LSeries.term, hn]
  | insert a s ha ih =>
    obtain ⟨hsum_s, heq_s⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_a := hf a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨ArithmeticFunction.LSeriesSummable_mul hsum_a hsum_s,
      by rw [ArithmeticFunction.LSeries_mul' hsum_a hsum_s, heq_s]⟩

private lemma eulerFactorArith_mul_apply_prime_pow (π : GI) (hπ : Prime π) (g : ArithmeticFunction ℂ)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (eulerFactorArith π * g) (p ^ k) =
      if normNat π = p then (if k = 0 then g 1 else g (p ^ k) - g (p ^ (k - 1)))
      else if normNat π = p ^ 2 then (if k < 2 then g (p ^ k) else g (p ^ k) - g (p ^ (k - 2)))
      else g (p ^ k) := by
  rw [mul_apply_prime_pow _ _ hp k]
  obtain ⟨q, hq, _, hnorm⟩ := exists_natPrime_of_prime hπ
  have hgt : 1 < normNat π := by
    have h0 : normNat π ≠ 0 := mt normNat_eq_zero_iff.mp hπ.ne_zero
    have h1 : normNat π ≠ 1 := mt normNat_eq_one_iff.mp hπ.not_isUnit
    omega
  split_ifs with h1 h0 h2 hk2
  · subst h0; simp [eulerFactorArith_apply]
  · have hterm : ∀ j ∈ Finset.range (k + 1),
        eulerFactorArith π (p ^ j) * g (p ^ (k - j)) =
        if j = 0 then g (p ^ k) else if j = 1 then -g (p ^ (k - 1)) else 0 := by
      intro j _
      by_cases hj0 : j = 0
      · subst hj0; simp [eulerFactorArith_apply]
      · by_cases hj1 : j = 1
        · subst hj1; simp [eulerFactorArith_apply, h1, hp.ne_one, hp.ne_zero]
        · rw [if_neg hj0, if_neg hj1]
          have hnep : p ^ j ≠ normNat π := by
            rw [h1]; intro h
            have hlt : p ^ 1 < p ^ j := Nat.pow_lt_pow_right hp.one_lt (by omega)
            rw [pow_one] at hlt; omega
          simp [eulerFactorArith_apply, hp.ne_zero, hp.ne_one, hj0, hnep]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_ite]
    have hs0 : (Finset.range (k + 1)).filter (fun j => j = 0) = {0} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega
    have hs1 : ((Finset.range (k + 1)).filter (fun j => ¬ j = 0)).filter (fun j => j = 1) = {1} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega
    rw [hs0, hs1]; simp [sub_eq_add_neg]
  · have hterm : ∀ j ∈ Finset.range (k + 1),
        eulerFactorArith π (p ^ j) * g (p ^ (k - j)) = if j = 0 then g (p ^ k) else 0 := by
      intro j hj
      rw [Finset.mem_range] at hj
      by_cases hj0 : j = 0
      · subst hj0; simp [eulerFactorArith_apply]
      · rw [if_neg hj0]
        have hj1 : j = 1 := by omega
        subst hj1
        have hnep : p ≠ normNat π := by rw [h2]; nlinarith [hp.two_le]
        simp [eulerFactorArith_apply, hp.ne_zero, hp.ne_one, hnep]
    rw [Finset.sum_congr rfl hterm]; simp
  · have hterm : ∀ j ∈ Finset.range (k + 1),
        eulerFactorArith π (p ^ j) * g (p ^ (k - j)) =
        if j = 0 then g (p ^ k) else if j = 2 then -g (p ^ (k - 2)) else 0 := by
      intro j _
      by_cases hj0 : j = 0
      · subst hj0; simp [eulerFactorArith_apply]
      · by_cases hj2 : j = 2
        · subst hj2
          simp [eulerFactorArith_apply, h2, hp.ne_zero, hp.ne_one]
        · rw [if_neg hj0, if_neg hj2]
          have hnep : p ^ j ≠ normNat π := by
            rw [h2]; intro h
            exact hj2 (Nat.pow_right_injective hp.two_le h)
          simp [eulerFactorArith_apply, hp.ne_zero, hp.ne_one, hj0, hnep]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_ite]
    have hs0 : (Finset.range (k + 1)).filter (fun j => j = 0) = {0} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega
    have hs2 : ((Finset.range (k + 1)).filter (fun j => ¬ j = 0)).filter (fun j => j = 2) = {2} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega
    rw [hs0, hs2]; simp [sub_eq_add_neg]
  · have hterm : ∀ j ∈ Finset.range (k + 1),
        eulerFactorArith π (p ^ j) * g (p ^ (k - j)) = if j = 0 then g (p ^ k) else 0 := by
      intro j _
      by_cases hj0 : j = 0
      · subst hj0; simp [eulerFactorArith_apply]
      · rw [if_neg hj0]
        have hnep : p ^ j ≠ normNat π := by
          intro h
          rcases hnorm with hnp | ⟨hnp, _⟩
          · rw [hnp] at h
            have hpeq : p = q := by
              have : p ∣ q := h ▸ dvd_pow_self p hj0
              exact (hq.eq_one_or_self_of_dvd p this).resolve_left hp.ne_one
            subst hpeq; exact h1 hnp
          · rw [hnp] at h
            have hpeq : p = q := by
              have : p ∣ q ^ 2 := h ▸ dvd_pow_self p hj0
              exact (hq.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow this)).resolve_left hp.ne_one
            subst hpeq; exact h2 hnp
        simp [eulerFactorArith_apply, hp.ne_zero, hp.ne_one, hj0, hnep]
    rw [Finset.sum_congr rfl hterm]; simp

private lemma charArith_one_eq_mFilter_mul_rQ {m : GI} (hm : m ≠ 0) :
    charArith m 1 = mFilterArith m * rQArith := by
  classical
  have hmult_filter : (mFilterArith m).IsMultiplicative :=
    finset_prod_isMultiplicative _ _ fun π hπ =>
      eulerFactorArith_isMultiplicative ((mem_badPrimes_iff hm).mp hπ).2.1
  have h1_mem : (1 : MulChar (giMod m) ℂ) ∈ unitTrivSubgroup m := (unitTrivSubgroup m).one_mem
  refine isMultiplicative_eq_of_prime_pow (charArith_isMultiplicative h1_mem)
    (hmult_filter.mul rQArith_isMultiplicative) fun p hp k => ?_
  -- Split `badPrimes m` into those whose norm is `p` or `p^2` (at most 2 primes!) and the rest
  let S_p := (badPrimes m).filter (fun π => normNat π = p ∨ normNat π = p ^ 2)
  let S_rest := (badPrimes m).filter (fun π => ¬ (normNat π = p ∨ normNat π = p ^ 2))
  have hsplit : mFilterArith m = (∏ π ∈ S_rest, eulerFactorArith π) * (∏ π ∈ S_p, eulerFactorArith π) := by
    rw [mFilterArith, mul_comm, Finset.prod_filter_mul_prod_filter_not]
  rw [hsplit, mul_assoc]
  -- Every factor in S_rest acts as identity on `p ^ k`!
  have hrest_act : ∀ (T : Finset GI) (g : ArithmeticFunction ℂ),
      (∀ π ∈ T, Prime π ∧ normNat π ≠ p ∧ normNat π ≠ p ^ 2) →
      ∀ j, ((∏ π ∈ T, eulerFactorArith π) * g) (p ^ j) = g (p ^ j) := by
    classical
    intro T
    induction T using Finset.induction_on with
    | empty => intro g _ j; simp
    | insert π T hπT ih =>
      intro g hT j
      rw [Finset.prod_insert hπT, mul_assoc]
      have ⟨hπp, hne1, hne2⟩ := hT π (Finset.mem_insert_self π T)
      rw [eulerFactorArith_mul_apply_prime_pow π hπp _ hp j, if_neg hne1, if_neg hne2]
      exact ih g (fun x hx => hT x (Finset.mem_insert_of_mem hx)) j
  rw [hrest_act S_rest _ (fun π hπ => by
    have hm' := Finset.mem_filter.mp hπ
    exact ⟨((mem_badPrimes_iff hm).mp hm'.1).2.1, not_or.mp hm'.2⟩) k]
  -- Helper: evaluate `1 (giMk m z)` for a prime `z`
  have hone_prime : ∀ π : GI, Prime π → (1 : MulChar (giMod m) ℂ) (giMk m π) = if π ∣ m then 0 else 1 := by
    intro π hπ
    by_cases hdvd : π ∣ m
    · rw [if_pos hdvd]
      have hnu : ¬ IsUnit (giMk m π) := by
        rw [giMk_isUnit_iff]; exact (not_isCoprime_iff_dvd_of_prime hπ).mpr hdvd
      exact MulChar.map_nonunit 1 hnu
    · rw [if_neg hdvd]
      have hu : IsUnit (giMk m π) := by
        rw [giMk_isUnit_iff]; exact not_not.mp ((not_isCoprime_iff_dvd_of_prime hπ).not.mpr hdvd)
      exact MulChar.one_apply hu
  -- Case split on p = 2, p % 4 = 3, p % 4 = 1
  have hpmod : p = 2 ∨ p % 4 = 1 ∨ p % 4 = 3 := by
    by_cases he : p = 2
    · exact Or.inl he
    · have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two he)
      omega
  rcases hpmod with rfl | h1 | h3
  · -- Case p = 2: the unique prime in Q with norm 2 or 4 is ⟨1, 1⟩
    have hSp : S_p = if (⟨1, 1⟩ : GI) ∣ m then {⟨1, 1⟩} else ∅ := by
      ext π
      simp only [S_p, Finset.mem_filter, mem_badPrimes_iff hm]
      split_ifs with hd
      · simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hq, hπ, _⟩, hnorm⟩
          rcases hnorm with h2 | h4
          · have hm2 : π ∈ QNorm (2 ^ 1) := mem_QNorm_iff.mpr ⟨hq, by simpa using h2⟩
            rw [QNorm_prime_two 1, Finset.mem_singleton, pow_one,
              toQ_eq_of_inQ (⟨by decide, by decide⟩ : InQ ⟨1, 1⟩)] at hm2
            exact hm2
          · exfalso
            have hm4 : π ∈ QNorm (2 ^ 2) := mem_QNorm_iff.mpr ⟨hq, by simpa using h4⟩
            rw [QNorm_prime_two 2, Finset.mem_singleton] at hm4
            have hass : Associated π ((⟨1, 1⟩ : GI) ^ 2) := hm4 ▸ toQ_associated _
            have h2p : Prime ((⟨1, 1⟩ : GI) ^ 2) := hass.prime hπ
            exact h2p.not_isUnit (by
              have : (⟨1, 1⟩ : GI) ∣ (⟨1, 1⟩ : GI) := dvd_rfl
              have hsq : (⟨1, 1⟩ : GI) * ⟨1, 1⟩ = (⟨1, 1⟩ : GI) ^ 2 := (sq _).symm
              rcases h2p.irreducible.isUnit_or_isUnit hsq.symm with hu | hu <;>
                exact absurd hu prime_one_add_I.not_isUnit)
        · rintro rfl
          exact ⟨⟨⟨by decide, by decide⟩, prime_one_add_I, hd⟩, Or.inl (by decide)⟩
      · simp only [Finset.notMem_empty, iff_false, not_and]
        rintro ⟨hq, hπ, hπm⟩ hnorm
        rcases hnorm with h2 | h4
        · have hm2 : π ∈ QNorm (2 ^ 1) := mem_QNorm_iff.mpr ⟨hq, by simpa using h2⟩
          rw [QNorm_prime_two 1, Finset.mem_singleton, pow_one,
            toQ_eq_of_inQ (⟨by decide, by decide⟩ : InQ ⟨1, 1⟩)] at hm2
          exact hd (hm2 ▸ hπm)
        · have hm4 : π ∈ QNorm (2 ^ 2) := mem_QNorm_iff.mpr ⟨hq, by simpa using h4⟩
          rw [QNorm_prime_two 2, Finset.mem_singleton] at hm4
          have hass : Associated π ((⟨1, 1⟩ : GI) ^ 2) := hm4 ▸ toQ_associated _
          have h2p : Prime ((⟨1, 1⟩ : GI) ^ 2) := hass.prime hπ
          rcases h2p.irreducible.isUnit_or_isUnit (sq (⟨1, 1⟩ : GI)) with hu | hu <;>
            exact absurd hu prime_one_add_I.not_isUnit
    rw [hSp, charArith_apply_two_pow h1_mem k, hone_prime ⟨1, 1⟩ prime_one_add_I]
    have hrQ2 : ∀ j, rQArith (2 ^ j) = 1 := fun j => by
      change ((QNorm (2 ^ j)).card : ℂ) = 1
      rw [QNorm_prime_two j, Finset.card_singleton, Nat.cast_one]
    split_ifs with hd
    · rw [Finset.prod_singleton, eulerFactorArith_mul_apply_prime_pow ⟨1, 1⟩ prime_one_add_I rQArith
        Nat.prime_two k, if_pos (by decide : normNat ⟨1, 1⟩ = 2)]
      cases k with
      | zero => simpa using (hrQ2 0).symm
      | succ k' => simp [hrQ2]
    · simp [hrQ2]
  · -- Case p % 4 = 1: the primes in Q with norm p or p^2 are π₁ and π₂
    obtain ⟨π₁, π₂, hq₁, hq₂, hp₁, hp₂, hne, hn₁, hn₂, hprod⟩ :=
      exists_split_primes_of_mod_four_eq_one hp h1
    have hSp : S_p = ({π₁, π₂} : Finset GI).filter (· ∣ m) := by
      ext π
      simp only [S_p, Finset.mem_filter, mem_badPrimes_iff hm, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hq, hπ, hπm⟩, hnorm⟩
        refine ⟨?_, hπm⟩
        rcases hnorm with hnp | hnp2
        · have hm1 : π ∈ QNorm (p ^ 1) := mem_QNorm_iff.mpr ⟨hq, by simpa using hnp⟩
          rw [(QNorm_prime_mod_one hp hq₁ hq₂ hp₁ hp₂ hne hn₁ hn₂ hprod 1).1, Finset.mem_image] at hm1
          obtain ⟨j, hj, rfl⟩ := hm1
          rw [Finset.mem_range] at hj
          have hj01 : j = 0 ∨ j = 1 := by omega
          rcases hj01 with rfl | rfl
          · right; simp [toQ_eq_of_inQ hq₂]
          · left; simp [toQ_eq_of_inQ hq₁]
        · exfalso
          have hm2 : π ∈ QNorm (p ^ 2) := mem_QNorm_iff.mpr ⟨hq, hnp2⟩
          rw [(QNorm_prime_mod_one hp hq₁ hq₂ hp₁ hp₂ hne hn₁ hn₂ hprod 2).1, Finset.mem_image] at hm2
          obtain ⟨j, hj, rfl⟩ := hm2
          rw [Finset.mem_range] at hj
          have hass : Associated (toQ (π₁ ^ j * π₂ ^ (2 - j))) (π₁ ^ j * π₂ ^ (2 - j)) := toQ_associated _
          have hpp : Prime (π₁ ^ j * π₂ ^ (2 - j)) := hass.prime hπ
          have hj012 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
          rcases hj012 with rfl | rfl | rfl
          · simp only [pow_zero, one_mul, Nat.sub_zero] at hpp
            rcases hpp.irreducible.isUnit_or_isUnit (sq π₂) with hu | hu <;>
              exact absurd hu hp₂.not_isUnit
          · simp only [pow_one, show 2 - 1 = 1 by decide] at hpp
            rcases hpp.irreducible.isUnit_or_isUnit rfl with hu | hu
            · exact hp₁.not_isUnit hu
            · exact hp₂.not_isUnit hu
          · simp only [Nat.sub_self, pow_zero, mul_one] at hpp
            rcases hpp.irreducible.isUnit_or_isUnit (sq π₁) with hu | hu <;>
              exact absurd hu hp₁.not_isUnit
      · rintro ⟨rfl | rfl, hπm⟩
        · exact ⟨⟨hq₁, hp₁, hπm⟩, Or.inl hn₁⟩
        · exact ⟨⟨hq₂, hp₂, hπm⟩, Or.inl hn₂⟩
    rw [hSp, charArith_apply_prime_mod_one_pow h1_mem hp hq₁ hq₂ hp₁ hp₂ hne hn₁ hn₂ hprod k,
      hone_prime π₁ hp₁, hone_prime π₂ hp₂]
    have hrQ1 : ∀ j : ℕ, rQArith (p ^ j) = (j + 1 : ℂ) := fun j => by
      change ((QNorm (p ^ j)).card : ℂ) = _
      obtain ⟨himg, hinj⟩ := QNorm_prime_mod_one hp hq₁ hq₂ hp₁ hp₂ hne hn₁ hn₂ hprod j
      rw [himg, Finset.card_image_of_injOn hinj, Finset.card_range]; push_cast; rfl
    by_cases h1m : π₁ ∣ m <;> by_cases h2m : π₂ ∣ m
    · have hf : ({π₁, π₂} : Finset GI).filter (· ∣ m) = {π₁, π₂} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun h => h.1
        · rintro (rfl | rfl) <;> exact ⟨by simp, by assumption⟩
      rw [hf, Finset.prod_pair hne, mul_assoc,
        eulerFactorArith_mul_apply_prime_pow π₁ hp₁ _ hp k, if_pos hn₁]
      simp only [if_pos h1m, if_pos h2m]
      cases k with
      | zero =>
        simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, ↓reduceIte]
        have : (eulerFactorArith π₂ * rQArith) (p ^ 0) = 1 := by
          rw [eulerFactorArith_mul_apply_prime_pow π₂ hp₂ _ hp 0, if_pos hn₂, if_pos rfl]
          simpa using hrQ1 0
        simpa using this.symm
      | succ k' =>
        rw [if_neg (Nat.succ_ne_zero k'), Nat.succ_sub_one]
        have hLHS : ∑ j ∈ Finset.range (k' + 1 + 1), (0 : ℂ) ^ j * (0 : ℂ) ^ (k' + 1 - j) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [Finset.mem_range] at hj
          by_cases hj0 : j = 0
          · subst hj0; simp
          · simp [hj0]
        rw [hLHS]
        have h2a := eulerFactorArith_mul_apply_prime_pow π₂ hp₂ rQArith hp (k' + 1)
        have h2b := eulerFactorArith_mul_apply_prime_pow π₂ hp₂ rQArith hp k'
        rw [if_pos hn₂, if_neg (Nat.succ_ne_zero k'), Nat.succ_sub_one, hrQ1, hrQ1] at h2a
        rw [if_pos hn₂] at h2b
        cases k' with
        | zero =>
          rw [if_pos rfl] at h2b
          rw [h2a, h2b, show (1 : ℕ) = p ^ 0 by simp, hrQ1 0]; push_cast; ring
        | succ k'' =>
          rw [if_neg (Nat.succ_ne_zero k''), Nat.succ_sub_one, hrQ1, hrQ1] at h2b
          rw [h2a, h2b]; push_cast; ring
    · have hf : ({π₁, π₂} : Finset GI).filter (· ∣ m) = {π₁} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hx⟩
          · rfl
          · exact absurd hx h2m
        · rintro rfl; exact ⟨Or.inl rfl, h1m⟩
      rw [hf, Finset.prod_singleton, eulerFactorArith_mul_apply_prime_pow π₁ hp₁ rQArith hp k,
        if_pos hn₁, if_pos h1m, if_neg h2m]
      have hLHS : ∑ j ∈ Finset.range (k + 1), (0 : ℂ) ^ j * (1 : ℂ) ^ (k - j) = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j _ hj0; simp [hj0]
        · intro h0; simp at h0
      rw [hLHS]
      cases k with
      | zero => simpa using (hrQ1 0).symm
      | succ k' =>
        rw [if_neg (Nat.succ_ne_zero k'), Nat.succ_sub_one, hrQ1, hrQ1]; push_cast; ring
    · have hf : ({π₁, π₂} : Finset GI).filter (· ∣ m) = {π₂} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hx⟩
          · exact absurd hx h1m
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, h2m⟩
      rw [hf, Finset.prod_singleton, eulerFactorArith_mul_apply_prime_pow π₂ hp₂ rQArith hp k,
        if_pos hn₂, if_neg h1m, if_pos h2m]
      have hLHS : ∑ j ∈ Finset.range (k + 1), (1 : ℂ) ^ j * (0 : ℂ) ^ (k - j) = 1 := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro j hj hjk
          rw [Finset.mem_range] at hj
          have : k - j ≠ 0 := by omega
          simp [this]
        · intro hk; simp at hk
      rw [hLHS]
      cases k with
      | zero => simpa using (hrQ1 0).symm
      | succ k' =>
        rw [if_neg (Nat.succ_ne_zero k'), Nat.succ_sub_one, hrQ1, hrQ1]; push_cast; ring
    · have hf : ({π₁, π₂} : Finset GI).filter (· ∣ m) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl) hx
        · exact h1m hx
        · exact h2m hx
      rw [hf, Finset.prod_empty, one_mul, hrQ1 k, if_neg h1m, if_neg h2m]
      simp
  · -- Case p % 4 = 3: the unique prime in Q with norm p or p^2 is (p : GI)
    have hp_gi : Prime (p : GI) := prime_natCast_of_mod_four_eq_three hp h3
    have hq_p : InQ (p : GI) := ⟨by rw [Zsqrtd.re_natCast]; exact_mod_cast hp.pos, by rw [Zsqrtd.im_natCast]⟩
    have hSp : S_p = if (p : GI) ∣ m then {(p : GI)} else ∅ := by
      ext π
      simp only [S_p, Finset.mem_filter, mem_badPrimes_iff hm]
      split_ifs with hd
      · simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hq, _, _⟩, hnorm⟩
          rcases hnorm with hnp | hnp2
          · exfalso
            have hm1 : π ∈ QNorm (p ^ 1) := mem_QNorm_iff.mpr ⟨hq, by simpa using hnp⟩
            rw [QNorm_prime_mod_three hp h3 1, if_neg (by decide : ¬ Even 1)] at hm1
            exact Finset.notMem_empty _ hm1
          · have hm2 : π ∈ QNorm (p ^ 2) := mem_QNorm_iff.mpr ⟨hq, hnp2⟩
            rw [QNorm_prime_mod_three hp h3 2, if_pos (by decide : Even 2), Finset.mem_singleton] at hm2
            simpa using hm2
        · rintro rfl
          exact ⟨⟨hq_p, hp_gi, hd⟩, Or.inr (normNat_natCast p)⟩
      · simp only [Finset.notMem_empty, iff_false, not_and]
        rintro ⟨hq, _, hπm⟩ hnorm
        rcases hnorm with hnp | hnp2
        · have hm1 : π ∈ QNorm (p ^ 1) := mem_QNorm_iff.mpr ⟨hq, by simpa using hnp⟩
          rw [QNorm_prime_mod_three hp h3 1, if_neg (by decide : ¬ Even 1)] at hm1
          exact Finset.notMem_empty _ hm1
        · have hm2 : π ∈ QNorm (p ^ 2) := mem_QNorm_iff.mpr ⟨hq, hnp2⟩
          rw [QNorm_prime_mod_three hp h3 2, if_pos (by decide : Even 2), Finset.mem_singleton] at hm2
          have hpeq : π = (p : GI) := by simpa using hm2
          exact hd (hpeq ▸ hπm)
    rw [hSp, charArith_apply_prime_mod_three_pow hp h3 k, hone_prime (p : GI) hp_gi]
    have hrQ3 : ∀ j, rQArith (p ^ j) = if Even j then 1 else 0 := fun j => by
      change ((QNorm (p ^ j)).card : ℂ) = _
      rw [QNorm_prime_mod_three hp h3 j]
      split_ifs <;> simp
    by_cases hd : (p : GI) ∣ m
    · have hne_p : p ^ 2 ≠ p := by nlinarith [hp.two_le]
      rw [if_pos hd, if_pos hd, Finset.prod_singleton,
        eulerFactorArith_mul_apply_prime_pow (p : GI) hp_gi rQArith hp k]
      simp only [normNat_natCast, hne_p, ↓reduceIte]
      by_cases hk2 : k < 2
      · rw [if_pos hk2, hrQ3 k]
        have hk01 : k = 0 ∨ k = 1 := by omega
        rcases hk01 with rfl | rfl <;> simp
      · rw [if_neg hk2, hrQ3 k, hrQ3 (k - 2)]
        have hev_iff : Even (k - 2) ↔ Even k := by
          constructor
          · rintro ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
          · rintro ⟨t, ht⟩; exact ⟨t - 1, by omega⟩
        by_cases he : Even k
        · rw [if_pos he, if_pos he, if_pos (hev_iff.mpr he), sub_self]
          have hne0 : k / 2 ≠ 0 := by omega
          simp [hne0]
        · rw [if_neg he, if_neg he, if_neg (mt hev_iff.mp he), sub_self]
    · rw [if_neg hd, if_neg hd]
      simp [hrQ3 k]

private noncomputable def L_ext_one (m : GI) (s : ℂ) : ℂ :=
  (∏ π ∈ badPrimes m, (1 - (normNat π : ℂ) ^ (-s))) * riemannZeta s * DirichletCharacter.LFunction χ₄ s

private lemma L_ext_one_eq_LSeries {m : GI} (hm : m ≠ 0) {s : ℂ} (hs : 1 < s.re) :
    L_ext_one m s = LSeries ⇑(charArith m 1) s := by
  rw [charArith_one_eq_mFilter_mul_rQ hm]
  obtain ⟨hsum_f, heq_f⟩ := LSeries_finset_prod (badPrimes m) eulerFactorArith s
    fun π _ => LSeriesSummable_eulerFactorArith π s
  dsimp only [mFilterArith]
  rw [ArithmeticFunction.LSeries_mul' hsum_f (LSeriesSummable_rQArith hs), heq_f, LSeries_rQArith_eq hs]
  rw [L_ext_one, mul_assoc]
  congr 1
  refine Finset.prod_congr rfl fun π hπ => ?_
  exact (LSeries_eulerFactorArith_eq ((mem_badPrimes_iff hm).mp hπ).2.1 s).symm

private noncomputable def G_one (m : GI) : ℂ → ℂ :=
  Function.update (fun s => (s - 1) * L_ext_one m s) 1
    ((∏ π ∈ badPrimes m, (1 - (normNat π : ℂ) ^ (-1 : ℂ))) * DirichletCharacter.LFunction χ₄ 1)

private lemma G_one_differentiable {m : GI} (hm : m ≠ 0) : Differentiable ℂ (G_one m) := by
  rw [← differentiableOn_univ]
  rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff (c := (1 : ℂ)) Filter.univ_mem]
  constructor
  · intro s hs
    simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and] at hs
    refine DifferentiableAt.differentiableWithinAt ?_
    have hEq : G_one m =ᶠ[𝓝 s] fun z => (z - 1) * L_ext_one m z := by
      filter_upwards [isOpen_ne.mem_nhds hs] with z hz
      exact Function.update_of_ne hz _ _
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hEq
    have hprod : DifferentiableAt ℂ (fun z : ℂ => ∏ π ∈ badPrimes m, (1 - (normNat π : ℂ) ^ (-z))) s := by
      refine DifferentiableAt.fun_finsetProd fun π hπ => ?_
      have hπp : Prime π := ((mem_badPrimes_iff hm).mp hπ).2.1
      have hpos : (0 : ℝ) < (normNat π : ℝ) := Nat.cast_pos.mpr (normNat_pos_iff.mpr hπp.ne_zero)
      exact (differentiableAt_const _).sub
        ((differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl (by simpa using hpos)))
    have hzeta : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs
    have hchi4 : DifferentiableAt ℂ (DirichletCharacter.LFunction χ₄) s :=
      (DirichletCharacter.differentiable_LFunction χ₄_ne_one).differentiableAt
    exact ((differentiableAt_id.sub (differentiableAt_const _)).mul
      ((hprod.mul hzeta).mul hchi4))
  · -- ContinuousAt at s = 1 using `riemannZeta_residue_one` and `continuousAt_update_same`
    rw [G_one, continuousAt_update_same]
    have h1 : Tendsto (fun s : ℂ => (∏ π ∈ badPrimes m, (1 - (normNat π : ℂ) ^ (-s))) *
        ((s - 1) * riemannZeta s) * DirichletCharacter.LFunction χ₄ s) (𝓝[≠] 1)
        (𝓝 ((∏ π ∈ badPrimes m, (1 - (normNat π : ℂ) ^ (-1 : ℂ))) * 1 *
          DirichletCharacter.LFunction χ₄ 1)) := by
      have hprod_cont : ContinuousAt (fun z : ℂ => ∏ π ∈ badPrimes m, (1 - (normNat π : ℂ) ^ (-z))) 1 := by
        refine (DifferentiableAt.fun_finsetProd fun π hπ => ?_).continuousAt
        have hπp : Prime π := ((mem_badPrimes_iff hm).mp hπ).2.1
        have hpos : (0 : ℝ) < (normNat π : ℝ) := Nat.cast_pos.mpr (normNat_pos_iff.mpr hπp.ne_zero)
        exact (differentiableAt_const _).sub
          ((differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl (by simpa using hpos)))
      have hchi4_cont : ContinuousAt (DirichletCharacter.LFunction χ₄) 1 :=
        (DirichletCharacter.differentiable_LFunction χ₄_ne_one).continuous.continuousAt
      exact ((hprod_cont.tendsto.mono_left nhdsWithin_le_nhds).mul riemannZeta_residue_one).mul
        (hchi4_cont.tendsto.mono_left nhdsWithin_le_nhds)
    rw [mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    rw [L_ext_one]; ring

private lemma G_one_apply_one_ne_zero {m : GI} (hm : m ≠ 0) : G_one m 1 ≠ 0 := by
  rw [G_one, Function.update_self]
  refine mul_ne_zero ?_ (DirichletCharacter.LFunction_apply_one_ne_zero χ₄_ne_one)
  rw [Finset.prod_ne_zero_iff]
  intro π hπ
  have hπp : Prime π := ((mem_badPrimes_iff hm).mp hπ).2.1
  have hgt : 1 < normNat π := by
    have h0 : normNat π ≠ 0 := mt normNat_eq_zero_iff.mp hπp.ne_zero
    have h1 : normNat π ≠ 1 := mt normNat_eq_one_iff.mp hπp.not_isUnit
    omega
  rw [sub_ne_zero, cpow_neg_one]
  intro heq
  have h1 : (normNat π : ℂ) = ((1 : ℕ) : ℂ) := by
    have hne : (normNat π : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul := congrArg (fun x => (normNat π : ℂ) * x) heq
    rw [mul_one, mul_inv_cancel₀ hne] at hmul
    simpa using hmul
  have : normNat π = 1 := Nat.cast_inj.mp h1
  omega

/-! #### Non-principal characters `χ ≠ 1`: 2-fold symmetric `M × M` block continuation to `Re s > 0` -/

private lemma norm_one_add_cpow_sub_linear_le {s : ℂ} (hs : 0 ≤ s.re) {u : ℝ} (hu : |u| ≤ 1 / 2) :
    ‖((1 + u : ℝ) : ℂ) ^ (-s) - (1 - s * (u : ℂ))‖ ≤
      ‖s‖ * (‖s‖ + 1) * (2 : ℝ) ^ (s.re + 2) * u ^ 2 := by
  let M2 : ℝ := ‖s‖ * (‖s‖ + 1) * (2 : ℝ) ^ (s.re + 2)
  have hM2_nn : 0 ≤ M2 := by positivity
  let g : ℝ → ℂ := fun v => ((1 + v : ℝ) : ℂ) ^ (-s)
  let g' : ℝ → ℂ := fun v => -s * ((1 + v : ℝ) : ℂ) ^ (-s - 1)
  let g'' : ℝ → ℂ := fun v => s * (s + 1) * ((1 + v : ℝ) : ℂ) ^ (-s - 2)
  have hpos : ∀ v ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2), (0 : ℝ) < 1 + v := by
    intro v hv; linarith [hv.1]
  have hdg : ∀ v ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2), HasDerivAt g (g' v) v := by
    intro v hv
    have hv0 : (0 : ℝ) < 1 + v := hpos v hv
    have hslit : ((1 + v : ℝ) : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hv0)
    have h2 : HasDerivAt (fun z : ℂ => z ^ (-s)) (-s * ((1 + v : ℝ) : ℂ) ^ (-s - 1)) ((1 + v : ℝ) : ℂ) := by
      simpa using (hasDerivAt_id ((1 + v : ℝ) : ℂ)).cpow_const hslit (c := -s)
    have h1 : HasDerivAt (fun x : ℝ => (1 : ℝ) + x) 1 v := (hasDerivAt_id v).const_add 1
    have h3 := HasDerivAt.scomp v h2.comp_ofReal h1
    rw [one_smul] at h3
    exact h3
  have hdg' : ∀ v ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2), HasDerivAt g' (g'' v) v := by
    intro v hv
    have hv0 : (0 : ℝ) < 1 + v := hpos v hv
    have hslit : ((1 + v : ℝ) : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hv0)
    have h2 : HasDerivAt (fun z : ℂ => z ^ (-s - 1))
        ((-s - 1) * ((1 + v : ℝ) : ℂ) ^ (-s - 1 - 1)) ((1 + v : ℝ) : ℂ) := by
      simpa using (hasDerivAt_id ((1 + v : ℝ) : ℂ)).cpow_const hslit (c := -s - 1)
    have h1 : HasDerivAt (fun x : ℝ => (1 : ℝ) + x) 1 v := (hasDerivAt_id v).const_add 1
    have h3 := (HasDerivAt.scomp v h2.comp_ofReal h1).const_mul (-s)
    rw [one_smul] at h3
    have heq : -s * ((-s - 1) * ((1 + v : ℝ) : ℂ) ^ (-s - 1 - 1)) = g'' v := by
      dsimp only [g'']
      rw [show (-s - 1 - 1 : ℂ) = -s - 2 by ring]
      ring
    rw [← heq]
    exact h3
  have hg''_le : ∀ v ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2), ‖g'' v‖ ≤ M2 := by
    intro v hv
    have hv_ge : (1 / 2 : ℝ) ≤ 1 + v := by linarith [hv.1]
    have hv_pos : (0 : ℝ) < 1 + v := by linarith
    have hnorm_cpow : ‖((1 + v : ℝ) : ℂ) ^ (-s - 2)‖ = (1 + v) ^ (-s.re - 2) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hv_pos]
      simp
    have hpow_le : (1 + v) ^ (-s.re - 2) ≤ (2 : ℝ) ^ (s.re + 2) := by
      have h1 : (1 + v) ^ (-s.re - 2) ≤ (1 / 2 : ℝ) ^ (-s.re - 2) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hv_ge (by linarith)
      have h2 : (1 / 2 : ℝ) ^ (-s.re - 2) = (2 : ℝ) ^ (s.re + 2) := by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
        congr 1; ring
      linarith
    calc ‖g'' v‖ = ‖s‖ * ‖s + 1‖ * ‖((1 + v : ℝ) : ℂ) ^ (-s - 2)‖ := by simp [g'']
      _ ≤ ‖s‖ * (‖s‖ + 1) * (2 : ℝ) ^ (s.re + 2) := by
          gcongr
          · exact (norm_add_le s 1).trans (by simp)
          · rw [hnorm_cpow]; exact hpow_le
  -- First MVT: ‖g' v - g' 0‖ ≤ M2 * |v| for all v ∈ [-1/2, 1/2]
  have hg'_sub : ∀ v ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2), ‖g' v + s‖ ≤ M2 * |v| := by
    intro v hv
    have h0mem : (0 : ℝ) ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g') (f' := g'') (s := Set.Icc (-(1 / 2) : ℝ) (1 / 2)) (C := M2)
      (fun x hx => (hdg' x hx).hasDerivWithinAt) hg''_le (convex_Icc _ _) h0mem hv
    have hg'0 : g' 0 = -s := by simp [g']
    rw [hg'0, sub_neg_eq_add, sub_zero, Real.norm_eq_abs] at hmv
    exact hmv
  -- Second MVT on [min 0 u, max 0 u] ⊆ [-1/2, 1/2]
  let h : ℝ → ℂ := fun v => g v - (1 - s * (v : ℂ))
  let h' : ℝ → ℂ := fun v => g' v + s
  let J : Set ℝ := Set.Icc (min 0 u) (max 0 u)
  have hJ_sub : J ⊆ Set.Icc (-(1 / 2) : ℝ) (1 / 2) := by
    intro v hv
    have hu1 : -(1 / 2) ≤ u := (abs_le.mp hu).1
    have hu2 : u ≤ 1 / 2 := (abs_le.mp hu).2
    exact ⟨le_trans (le_min (by norm_num) hu1) hv.1, le_trans hv.2 (max_le (by norm_num) hu2)⟩
  have hdh : ∀ v ∈ J, HasDerivWithinAt h (h' v) J v := by
    intro v hv
    have h1 := hdg v (hJ_sub hv)
    have h2 : HasDerivAt (fun x : ℝ => (1 : ℂ) - s * (x : ℂ)) (-s) v := by
      have hc : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 v := by
        simpa using (hasDerivAt_id v).ofReal_comp
      have hm : HasDerivAt (fun x : ℝ => s * (x : ℂ)) s v := by
        simpa [mul_one] using hc.const_mul s
      simpa [zero_sub] using (hasDerivAt_const v (1 : ℂ)).fun_sub hm
    have h3 := h1.fun_sub h2
    simp only [sub_neg_eq_add] at h3
    exact h3.hasDerivWithinAt
  have hh'_le : ∀ v ∈ J, ‖h' v‖ ≤ M2 * |u| := by
    intro v hv
    have hv_abs : |v| ≤ |u| := by
      rw [abs_le]
      rcases le_total 0 u with h0u | hu0
      · have hv1 : 0 ≤ v := by linarith [hv.1, min_eq_left h0u]
        have hv2 : v ≤ u := by linarith [hv.2, max_eq_right h0u]
        rw [abs_of_nonneg h0u]; exact ⟨by linarith, hv2⟩
      · have hv1 : u ≤ v := by linarith [hv.1, min_eq_right hu0]
        have hv2 : v ≤ 0 := by linarith [hv.2, max_eq_left hu0]
        rw [abs_of_nonpos hu0]; exact ⟨by linarith, by linarith⟩
    exact (hg'_sub v (hJ_sub hv)).trans (mul_le_mul_of_nonneg_left hv_abs hM2_nn)
  have hmv2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := h) (f' := h') (s := J) (C := M2 * |u|)
    hdh hh'_le (convex_Icc _ _)
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  have hh0 : h 0 = 0 := by simp [h, g]
  rw [hh0, sub_zero, sub_zero, Real.norm_eq_abs] at hmv2
  calc ‖h u‖ ≤ M2 * |u| * |u| := hmv2
    _ = M2 * u ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

private lemma finset_sum_biUnion_le {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    calc ∑ x ∈ t a ∪ s.biUnion t, f x
        ≤ (∑ x ∈ t a, f x) + ∑ x ∈ s.biUnion t, f x := by
          have hui := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
          have hnn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
          linarith
      _ ≤ (∑ x ∈ t a, f x) + ∑ i ∈ s, ∑ x ∈ t i, f x := by linarith

private lemma summable_int_prod_normSq_rpow {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun ab : ℤ × ℤ => if ab = (0, 0) then (0 : ℝ) else ((ab.1 ^ 2 + ab.2 ^ 2 : ℝ)) ^ (-σ - 1)) := by
  let f : ℤ × ℤ → ℝ := fun ab => if ab = (0, 0) then (0 : ℝ) else ((ab.1 ^ 2 + ab.2 ^ 2 : ℝ)) ^ (-σ - 1)
  have hf_nn : ∀ ab : ℤ × ℤ, 0 ≤ f ab := fun ab => by
    dsimp only [f]
    split_ifs with h
    · exact le_rfl
    · positivity
  have hsum_nat : Summable (fun k : ℕ => (12 : ℝ) * ((k : ℝ) ^ (1 + 2 * σ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by linarith)).mul_left 12
  refine summable_of_sum_le (c := ∑' k : ℕ, (12 : ℝ) * ((k : ℝ) ^ (1 + 2 * σ))⁻¹) hf_nn (fun S => ?_)
  let N : ℕ := (S.sup (fun ab => max ab.1.natAbs ab.2.natAbs)) + 1
  let shell (k : ℕ) : Finset (ℤ × ℤ) :=
    (Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k).filter
      (fun ab => max ab.1.natAbs ab.2.natAbs = k)
  have hshell_card : ∀ k : ℕ, 1 ≤ k → (shell k).card ≤ 12 * k := by
    intro k hk
    let A1 := (Finset.Icc (-(k : ℤ)) k).image (fun b => ((k : ℤ), b))
    let A2 := (Finset.Icc (-(k : ℤ)) k).image (fun b => (-(k : ℤ), b))
    let A3 := (Finset.Icc (-(k : ℤ)) k).image (fun a => (a, (k : ℤ)))
    let A4 := (Finset.Icc (-(k : ℤ)) k).image (fun a => (a, -(k : ℤ)))
    have hsub : shell k ⊆ A1 ∪ A2 ∪ A3 ∪ A4 := by
      intro ab hab
      simp only [shell, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hab
      rcases hab with ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, hmax⟩
      have hor : ab.1.natAbs = k ∨ ab.2.natAbs = k := by
        rcases le_total ab.1.natAbs ab.2.natAbs with h | h
        · right; rwa [max_eq_right h] at hmax
        · left; rwa [max_eq_left h] at hmax
      simp only [Finset.mem_union, A1, A2, A3, A4, Finset.mem_image, Finset.mem_Icc]
      rcases hor with ha | hb
      · rcases Int.natAbs_eq ab.1 with h1 | h1
        · left; left; left; exact ⟨ab.2, ⟨hb1, hb2⟩, Prod.ext (by rw [h1, ha]) rfl⟩
        · left; left; right; exact ⟨ab.2, ⟨hb1, hb2⟩, Prod.ext (by rw [h1, ha]) rfl⟩
      · rcases Int.natAbs_eq ab.2 with h2 | h2
        · left; right; exact ⟨ab.1, ⟨ha1, ha2⟩, Prod.ext rfl (by rw [h2, hb])⟩
        · right; exact ⟨ab.1, ⟨ha1, ha2⟩, Prod.ext rfl (by rw [h2, hb])⟩
    have hcIcc : (Finset.Icc (-(k : ℤ)) k).card = 2 * k + 1 := by
      rw [Int.card_Icc]; omega
    have hle1 : (shell k).card ≤ (A1 ∪ A2 ∪ A3 ∪ A4).card := Finset.card_le_card hsub
    have hle2 : (A1 ∪ A2 ∪ A3 ∪ A4).card ≤ A1.card + A2.card + A3.card + A4.card := by
      calc (A1 ∪ A2 ∪ A3 ∪ A4).card
          ≤ (A1 ∪ A2 ∪ A3).card + A4.card := Finset.card_union_le _ _
        _ ≤ (A1 ∪ A2).card + A3.card + A4.card := by gcongr; exact Finset.card_union_le _ _
        _ ≤ A1.card + A2.card + A3.card + A4.card := by gcongr; exact Finset.card_union_le _ _
    have hA1 : A1.card ≤ 2 * k + 1 := (Finset.card_image_le).trans hcIcc.le
    have hA2 : A2.card ≤ 2 * k + 1 := (Finset.card_image_le).trans hcIcc.le
    have hA3 : A3.card ≤ 2 * k + 1 := (Finset.card_image_le).trans hcIcc.le
    have hA4 : A4.card ≤ 2 * k + 1 := (Finset.card_image_le).trans hcIcc.le
    omega
  have hS_sub : S ⊆ (Finset.range N).biUnion shell := by
    intro ab hab
    rw [Finset.mem_biUnion]
    let k := max ab.1.natAbs ab.2.natAbs
    have hk_lt : k < N := Nat.lt_succ_of_le (Finset.le_sup (f := fun p : ℤ × ℤ => max p.1.natAbs p.2.natAbs) hab)
    refine ⟨k, Finset.mem_range.mpr hk_lt, ?_⟩
    simp only [shell, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    have h1 : ab.1.natAbs ≤ k := le_max_left _ _
    have h2 : ab.2.natAbs ≤ k := le_max_right _ _
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, rfl⟩ <;> omega
  have hshell_bound : ∀ k : ℕ, ∑ ab ∈ shell k, f ab ≤ (12 : ℝ) * ((k : ℝ) ^ (1 + 2 * σ))⁻¹ := by
    intro k
    cases k with
    | zero =>
      have h0 : ∑ ab ∈ shell 0, f ab = 0 := by
        refine Finset.sum_eq_zero fun ab hab => ?_
        simp only [shell, Finset.mem_filter] at hab
        have ha : ab.1 = 0 := by have := hab.2; omega
        have hb : ab.2 = 0 := by have := hab.2; omega
        have hzero : ab = (0, 0) := Prod.ext ha hb
        simp [f, hzero]
      rw [h0]; positivity
    | succ k' =>
      let m := k' + 1
      have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
      have hm_pos : (0 : ℝ) < m := by positivity
      calc ∑ ab ∈ shell m, f ab
          ≤ ∑ _ab ∈ shell m, ((m : ℝ) ^ (2 * σ + 2))⁻¹ := by
            refine Finset.sum_le_sum fun ab hab => ?_
            simp only [shell, Finset.mem_filter] at hab
            have hne : ab ≠ (0, 0) := by
              intro h; rw [h] at hab; simp at hab
            dsimp only [f]
            rw [if_neg hne]
            have hge : (m : ℝ) ^ 2 ≤ (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2 := by
              have hmax := hab.2
              have h1 : (ab.1.natAbs : ℝ) ^ 2 = (ab.1 : ℝ) ^ 2 := by
                rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
              have h2 : (ab.2.natAbs : ℝ) ^ 2 = (ab.2 : ℝ) ^ 2 := by
                rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
              rcases le_total ab.1.natAbs ab.2.natAbs with h | h
              · rw [max_eq_right h] at hmax
                rw [← hmax, h2]; nlinarith
              · rw [max_eq_left h] at hmax
                rw [← hmax, h1]; nlinarith
            calc ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) ^ (-σ - 1)
                ≤ ((m : ℝ) ^ 2) ^ (-σ - 1) :=
                  Real.rpow_le_rpow_of_nonpos (by positivity) hge (by linarith)
              _ = (m : ℝ) ^ (-(2 * σ + 2)) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
                  congr 1; push_cast; ring
              _ = ((m : ℝ) ^ (2 * σ + 2))⁻¹ := Real.rpow_neg hm_pos.le _
        _ = ((shell m).card : ℝ) * ((m : ℝ) ^ (2 * σ + 2))⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (12 * (m : ℝ)) * ((m : ℝ) ^ (2 * σ + 2))⁻¹ := by
            gcongr
            exact_mod_cast hshell_card m hm1
        _ = (12 : ℝ) * ((m : ℝ) ^ (1 + 2 * σ))⁻¹ := by
            have hpow : (m : ℝ) ^ (2 * σ + 2) = (m : ℝ) * (m : ℝ) ^ (1 + 2 * σ) := by
              conv_lhs => rw [show (2 * σ + 2 : ℝ) = 1 + (1 + 2 * σ) by ring]
              rw [Real.rpow_add hm_pos, Real.rpow_one]
            rw [hpow, mul_inv, mul_assoc, ← mul_assoc (m : ℝ), mul_inv_cancel₀ hm_pos.ne', one_mul]
  calc ∑ ab ∈ S, f ab
      ≤ ∑ ab ∈ (Finset.range N).biUnion shell, f ab := Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => hf_nn _)
    _ ≤ ∑ k ∈ Finset.range N, ∑ ab ∈ shell k, f ab := finset_sum_biUnion_le _ _ _ hf_nn
    _ ≤ ∑ k ∈ Finset.range N, (12 : ℝ) * ((k : ℝ) ^ (1 + 2 * σ))⁻¹ :=
        Finset.sum_le_sum fun k _ => hshell_bound k
    _ ≤ ∑' k : ℕ, (12 : ℝ) * ((k : ℝ) ^ (1 + 2 * σ))⁻¹ :=
        hsum_nat.sum_le_tsum (Finset.range N) (fun k _ => by positivity)

private noncomputable def outerBlock (m : GI) (χ : MulChar (giMod m) ℂ) (ab : ℤ × ℤ) (s : ℂ) : ℂ :=
  if |ab.1| ≤ 6 ∧ |ab.2| ≤ 6 then 0
  else
    let M : ℕ := normNat m
    (8 : ℂ)⁻¹ * ∑ r ∈ Finset.range M, ∑ t ∈ Finset.range M,
      χ (giMk m ⟨(r : ℤ), (t : ℤ)⟩) *
        (((((M : ℝ) * ab.1 + r) ^ 2 + ((M : ℝ) * ab.2 + t) ^ 2 : ℝ) : ℂ) ^ (-s) +
         ((((M : ℝ) * ab.1 - r) ^ 2 + ((M : ℝ) * ab.2 - t) ^ 2 : ℝ) : ℂ) ^ (-s) -
         2 * ((((M : ℝ) * ab.1) ^ 2 + ((M : ℝ) * ab.2) ^ 2 : ℝ) : ℂ) ^ (-s))

private noncomputable def innerSum (m : GI) (χ : MulChar (giMod m) ℂ) (s : ℂ) : ℂ :=
  let M : ℕ := normNat m
  (8 : ℂ)⁻¹ * ∑ a ∈ Finset.Icc (-6 : ℤ) 6, ∑ b ∈ Finset.Icc (-6 : ℤ) 6,
    ∑ r ∈ Finset.range M, ∑ t ∈ Finset.range M,
      χ (giMk m ⟨(r : ℤ), (t : ℤ)⟩) *
        ((if (M : ℤ) * a + r = 0 ∧ (M : ℤ) * b + t = 0 then (0 : ℂ)
          else ((((M : ℝ) * a + r) ^ 2 + ((M : ℝ) * b + t) ^ 2 : ℝ) : ℂ) ^ (-s)) +
         (if (M : ℤ) * a - r = 0 ∧ (M : ℤ) * b - t = 0 then (0 : ℂ)
          else ((((M : ℝ) * a - r) ^ 2 + ((M : ℝ) * b - t) ^ 2 : ℝ) : ℂ) ^ (-s)))

private noncomputable def L_ext_nonprin (m : GI) (χ : MulChar (giMod m) ℂ) (s : ℂ) : ℂ :=
  innerSum m χ s + ∑' ab : ℤ × ℤ, outerBlock m χ ab s

private lemma outerBlock_term_norm_le {M : ℕ} (hM_pos : 0 < M) {a b : ℤ}
    (hA0_ge49 : (49 : ℝ) ≤ (a : ℝ) ^ 2 + (b : ℝ) ^ 2)
    {r t : ℕ} (hr : r < M) (ht : t < M)
    {c : ℂ} (hchi : ‖c‖ ≤ 1) {s : ℂ} {σ₀ R₀ : ℝ}
    (hσ₀ : 0 < σ₀) (hR₀ : 0 ≤ R₀) (hs_re : σ₀ ≤ s.re) (hs_norm : ‖s‖ ≤ R₀) :
    ‖c *
      (((((M : ℝ) * a + r) ^ 2 + ((M : ℝ) * b + t) ^ 2 : ℝ) : ℂ) ^ (-s) +
       ((((M : ℝ) * a - r) ^ 2 + ((M : ℝ) * b - t) ^ 2 : ℝ) : ℂ) ^ (-s) -
       2 * ((((M : ℝ) * a) ^ 2 + ((M : ℝ) * b) ^ 2 : ℝ) : ℂ) ^ (-s))‖ ≤
    (4 * R₀ + 32 * R₀ * (R₀ + 1) * (2 : ℝ) ^ (R₀ + 2)) *
      ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) ^ (-σ₀ - 1) := by
  have hMR_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hMR_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
  have hr_le : (r : ℝ) ≤ M := by exact_mod_cast hr.le
  have ht_le : (t : ℝ) ≤ M := by exact_mod_cast ht.le
  set A0 : ℝ := (a : ℝ) ^ 2 + (b : ℝ) ^ 2
  have hA0_pos : (0 : ℝ) < A0 := by linarith only [hA0_ge49]
  set A : ℝ := ((M : ℝ) * a) ^ 2 + ((M : ℝ) * b) ^ 2
  have hA_eq : A = (M : ℝ) ^ 2 * A0 := by simp only [A, A0]; ring
  have hA_pos : (0 : ℝ) < A := by rw [hA_eq]; positivity
  have hA_ge : 49 * (M : ℝ) ^ 2 ≤ A := by rw [hA_eq]; nlinarith only [hA0_ge49, sq_nonneg (M : ℝ)]
  set B1 : ℝ := 2 * ((M : ℝ) * a * r + (M : ℝ) * b * t)
  set C1 : ℝ := (r : ℝ) ^ 2 + (t : ℝ) ^ 2
  have hC1_nn : 0 ≤ C1 := by positivity
  have hC1_le : C1 ≤ 2 * (M : ℝ) ^ 2 := by
    simp only [C1]
    nlinarith only [hr_le, ht_le, Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) t]
  have hB1_sq : B1 ^ 2 ≤ 4 * A * C1 := by
    simp only [B1, A, C1]
    nlinarith only [sq_nonneg ((M : ℝ) * a * t - (M : ℝ) * b * r)]
  set u1 : ℝ := (B1 + C1) / A
  set u2 : ℝ := (-B1 + C1) / A
  have hB1_abs : |B1| ≤ 2 * Real.sqrt (2 * (M : ℝ) ^ 2 * A) := by
    rw [← Real.sqrt_sq_eq_abs]
    have h1 : B1 ^ 2 ≤ 4 * (2 * (M : ℝ) ^ 2 * A) := by
      have h2 := mul_le_mul_of_nonneg_left hC1_le (by positivity : (0 : ℝ) ≤ 4 * A)
      linarith only [hB1_sq, h2]
    calc Real.sqrt (B1 ^ 2) ≤ Real.sqrt (4 * (2 * (M : ℝ) ^ 2 * A)) := Real.sqrt_le_sqrt h1
      _ = 2 * Real.sqrt (2 * (M : ℝ) ^ 2 * A) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  have hsqrt_le : Real.sqrt (2 * (M : ℝ) ^ 2 * A) ≤ (3 / 14 : ℝ) * A := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h1 : 2 * (M : ℝ) ^ 2 ≤ (2 / 49 : ℝ) * A := by linarith only [hA_ge]
    have h2 := mul_le_mul_of_nonneg_right h1 hA_pos.le
    nlinarith only [h2, sq_nonneg A]
  have hu_bound : ∀ ε : ℝ, |ε| = 1 → |(ε * B1 + C1) / A| ≤ 1 / 2 := by
    intro ε hε
    rw [abs_div, abs_of_pos hA_pos, div_le_iff₀ hA_pos]
    have hC_A : C1 ≤ (2 / 49 : ℝ) * A := by linarith only [hC1_le, hA_ge]
    calc |ε * B1 + C1| ≤ |ε * B1| + |C1| := abs_add_le _ _
      _ = |B1| + C1 := by rw [abs_mul, hε, one_mul, abs_of_nonneg hC1_nn]
      _ ≤ 2 * ((3 / 14 : ℝ) * A) + (2 / 49 : ℝ) * A := by linarith only [hB1_abs, hsqrt_le, hC_A]
      _ ≤ (1 / 2) * A := by linarith only [hA_pos]
  have hu1_le : |u1| ≤ 1 / 2 := by simpa [u1] using hu_bound 1 (by norm_num)
  have hu2_le : |u2| ≤ 1 / 2 := by simpa [u2] using hu_bound (-1) (by norm_num)
  have hu_sq_le : ∀ ε : ℝ, |ε| = 1 → ((ε * B1 + C1) / A) ^ 2 ≤ 16 / A0 := by
    intro ε hε
    have hle4 : |ε * B1 + C1| ≤ 4 * (M : ℝ) * Real.sqrt A := by
      have hB : |B1| ≤ 3 * (M : ℝ) * Real.sqrt A := by
        rw [← Real.sqrt_sq_eq_abs]
        have h1 : B1 ^ 2 ≤ (3 * (M : ℝ)) ^ 2 * A := by
          have h2 := mul_le_mul_of_nonneg_left hC1_le (by positivity : (0 : ℝ) ≤ 4 * A)
          nlinarith only [hB1_sq, h2, hA_pos, sq_nonneg (M : ℝ)]
        calc Real.sqrt (B1 ^ 2) ≤ Real.sqrt ((3 * (M : ℝ)) ^ 2 * A) := Real.sqrt_le_sqrt h1
          _ = 3 * (M : ℝ) * Real.sqrt A := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      have hC : C1 ≤ (M : ℝ) * Real.sqrt A := by
        have h7 : 7 * (M : ℝ) ≤ Real.sqrt A := by
          rw [Real.le_sqrt (by positivity) hA_pos.le]; linarith only [hA_ge]
        have h2M : 2 * (M : ℝ) ≤ Real.sqrt A := by linarith only [h7, hMR_pos]
        calc C1 ≤ 2 * (M : ℝ) ^ 2 := hC1_le
          _ = (M : ℝ) * (2 * (M : ℝ)) := by ring
          _ ≤ (M : ℝ) * Real.sqrt A := mul_le_mul_of_nonneg_left h2M hMR_pos.le
      calc |ε * B1 + C1| ≤ |ε * B1| + |C1| := abs_add_le _ _
        _ = |B1| + C1 := by rw [abs_mul, hε, one_mul, abs_of_nonneg hC1_nn]
        _ ≤ 3 * (M : ℝ) * Real.sqrt A + (M : ℝ) * Real.sqrt A := by linarith only [hB, hC]
        _ = 4 * (M : ℝ) * Real.sqrt A := by ring
    have h3 : (ε * B1 + C1) ^ 2 ≤ 16 * (M : ℝ) ^ 2 * A := by
      rw [← sq_abs (ε * B1 + C1)]
      calc |ε * B1 + C1| ^ 2 ≤ (4 * (M : ℝ) * Real.sqrt A) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hle4 2
        _ = 16 * (M : ℝ) ^ 2 * A := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hA_pos.le]; ring
    rw [div_pow, div_le_div_iff₀ (pow_pos hA_pos 2) hA0_pos]
    have hmul := mul_le_mul_of_nonneg_right h3 hA0_pos.le
    have hEq : 16 * (M : ℝ) ^ 2 * A * A0 = 16 * A ^ 2 := by rw [hA_eq]; ring
    linarith only [hmul, hEq]
  have hu1_sq : u1 ^ 2 ≤ 16 / A0 := by simpa [u1] using hu_sq_le 1 (by norm_num)
  have hu2_sq : u2 ^ 2 ≤ 16 / A0 := by simpa [u2] using hu_sq_le (-1) (by norm_num)
  have hu12_le : |u1 + u2| ≤ 4 / A0 := by
    have hu12_eq : u1 + u2 = 2 * C1 / A := by simp only [u1, u2]; ring
    rw [hu12_eq, abs_of_nonneg (div_nonneg (by positivity) hA_pos.le), hA_eq]
    rw [div_le_div_iff₀ (mul_pos (pow_pos hMR_pos 2) hA0_pos) hA0_pos]
    have h1 : 2 * C1 ≤ 4 * (M : ℝ) ^ 2 := by linarith only [hC1_le]
    have h2 := mul_le_mul_of_nonneg_right h1 hA0_pos.le
    linarith only [h2]
  have hfac1 : ((((M : ℝ) * a + r) ^ 2 + ((M : ℝ) * b + t) ^ 2 : ℝ) : ℂ) ^ (-s) =
      (A : ℂ) ^ (-s) * ((1 + u1 : ℝ) : ℂ) ^ (-s) := by
    have hpos1 : (0 : ℝ) < 1 + u1 := by linarith only [(abs_le.mp hu1_le).1]
    have heq1 : ((M : ℝ) * a + r) ^ 2 + ((M : ℝ) * b + t) ^ 2 = A * (1 + u1) := by
      rw [show u1 = (B1 + C1) / A from rfl, mul_add, mul_one, mul_div_cancel₀ _ hA_pos.ne']
      simp only [A, B1, C1]; ring
    rw [heq1, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hA_pos.le hpos1.le]
  have hfac2 : ((((M : ℝ) * a - r) ^ 2 + ((M : ℝ) * b - t) ^ 2 : ℝ) : ℂ) ^ (-s) =
      (A : ℂ) ^ (-s) * ((1 + u2 : ℝ) : ℂ) ^ (-s) := by
    have hpos2 : (0 : ℝ) < 1 + u2 := by linarith only [(abs_le.mp hu2_le).1]
    have heq2 : ((M : ℝ) * a - r) ^ 2 + ((M : ℝ) * b - t) ^ 2 = A * (1 + u2) := by
      rw [show u2 = (-B1 + C1) / A from rfl, mul_add, mul_one, mul_div_cancel₀ _ hA_pos.ne']
      simp only [A, B1, C1]; ring
    rw [heq2, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hA_pos.le hpos2.le]
  rw [hfac1, hfac2]
  have hfactor : (A : ℂ) ^ (-s) * ((1 + u1 : ℝ) : ℂ) ^ (-s) +
      (A : ℂ) ^ (-s) * ((1 + u2 : ℝ) : ℂ) ^ (-s) - 2 * (A : ℂ) ^ (-s) =
      (A : ℂ) ^ (-s) *
        ((((1 + u1 : ℝ) : ℂ) ^ (-s) - (1 - s * (u1 : ℂ))) +
         (((1 + u2 : ℝ) : ℂ) ^ (-s) - (1 - s * (u2 : ℂ))) -
         s * ((u1 + u2 : ℝ) : ℂ)) := by
    push_cast; ring
  rw [hfactor]
  have hA_norm : ‖(A : ℂ) ^ (-s)‖ ≤ A0 ^ (-σ₀) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hA_pos, neg_re]
    have hM2_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ hMR_ge1
    have hA_ge_A0 : A0 ≤ A := by rw [hA_eq]; exact le_mul_of_one_le_left hA0_pos.le hM2_ge1
    have hA0_ge1 : 1 ≤ A0 := le_trans (by norm_num) hA0_ge49
    calc A ^ (-s.re) ≤ A0 ^ (-s.re) :=
          Real.rpow_le_rpow_of_nonpos hA0_pos hA_ge_A0 (by linarith only [hσ₀, hs_re])
      _ ≤ A0 ^ (-σ₀) := Real.rpow_le_rpow_of_exponent_le hA0_ge1 (by linarith only [hs_re])
  have hs_re_le : s.re ≤ R₀ := (Complex.re_le_norm s).trans hs_norm
  have hlin1 := norm_one_add_cpow_sub_linear_le (le_trans hσ₀.le hs_re) hu1_le
  have hlin2 := norm_one_add_cpow_sub_linear_le (le_trans hσ₀.le hs_re) hu2_le
  have hM2_le : ‖s‖ * (‖s‖ + 1) * (2 : ℝ) ^ (s.re + 2) ≤ R₀ * (R₀ + 1) * (2 : ℝ) ^ (R₀ + 2) := by
    have h1 : ‖s‖ * (‖s‖ + 1) ≤ R₀ * (R₀ + 1) :=
      mul_le_mul hs_norm (add_le_add hs_norm le_rfl) (by positivity) hR₀
    have h2 : (2 : ℝ) ^ (s.re + 2) ≤ (2 : ℝ) ^ (R₀ + 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (add_le_add hs_re_le le_rfl)
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hbrack : ‖(((1 + u1 : ℝ) : ℂ) ^ (-s) - (1 - s * (u1 : ℂ))) +
        (((1 + u2 : ℝ) : ℂ) ^ (-s) - (1 - s * (u2 : ℂ))) -
        s * ((u1 + u2 : ℝ) : ℂ)‖ ≤
      (4 * R₀ + 32 * R₀ * (R₀ + 1) * (2 : ℝ) ^ (R₀ + 2)) / A0 := by
    have htri : ‖(((1 + u1 : ℝ) : ℂ) ^ (-s) - (1 - s * (u1 : ℂ))) +
          (((1 + u2 : ℝ) : ℂ) ^ (-s) - (1 - s * (u2 : ℂ))) -
          s * ((u1 + u2 : ℝ) : ℂ)‖ ≤
        ‖((1 + u1 : ℝ) : ℂ) ^ (-s) - (1 - s * (u1 : ℂ))‖ +
        ‖((1 + u2 : ℝ) : ℂ) ^ (-s) - (1 - s * (u2 : ℂ))‖ +
        ‖s * ((u1 + u2 : ℝ) : ℂ)‖ := by
      calc _ ≤ ‖(((1 + u1 : ℝ) : ℂ) ^ (-s) - (1 - s * (u1 : ℂ))) +
                (((1 + u2 : ℝ) : ℂ) ^ (-s) - (1 - s * (u2 : ℂ)))‖ +
              ‖s * ((u1 + u2 : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add (norm_add_le _ _) le_rfl
    have h3 : ‖s * ((u1 + u2 : ℝ) : ℂ)‖ ≤ R₀ * (4 / A0) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hs_norm hu12_le (abs_nonneg _) hR₀
    have hM2_nn : 0 ≤ R₀ * (R₀ + 1) * (2 : ℝ) ^ (R₀ + 2) := by positivity
    have h1' : ‖((1 + u1 : ℝ) : ℂ) ^ (-s) - (1 - s * (u1 : ℂ))‖ ≤
        R₀ * (R₀ + 1) * (2 : ℝ) ^ (R₀ + 2) * (16 / A0) :=
      hlin1.trans (mul_le_mul hM2_le hu1_sq (sq_nonneg _) hM2_nn)
    have h2' : ‖((1 + u2 : ℝ) : ℂ) ^ (-s) - (1 - s * (u2 : ℂ))‖ ≤
        R₀ * (R₀ + 1) * (2 : ℝ) ^ (R₀ + 2) * (16 / A0) :=
      hlin2.trans (mul_le_mul hM2_le hu2_sq (sq_nonneg _) hM2_nn)
    calc _ ≤ R₀ * (R₀ + 1) * (2 : ℝ) ^ (R₀ + 2) * (16 / A0) +
            R₀ * (R₀ + 1) * (2 : ℝ) ^ (R₀ + 2) * (16 / A0) + R₀ * (4 / A0) := by
            linarith only [htri, h1', h2', h3]
      _ = (4 * R₀ + 32 * R₀ * (R₀ + 1) * (2 : ℝ) ^ (R₀ + 2)) / A0 := by ring
  have hA0_pow : A0 ^ (-σ₀) / A0 = A0 ^ (-σ₀ - 1) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one A0, ← Real.rpow_add hA0_pos]; rfl
  calc ‖c * ((A : ℂ) ^ (-s) *
            ((((1 + u1 : ℝ) : ℂ) ^ (-s) - (1 - s * (u1 : ℂ))) +
             (((1 + u2 : ℝ) : ℂ) ^ (-s) - (1 - s * (u2 : ℂ))) -
             s * ((u1 + u2 : ℝ) : ℂ)))‖
      = ‖c‖ * ‖(A : ℂ) ^ (-s)‖ *
          ‖(((1 + u1 : ℝ) : ℂ) ^ (-s) - (1 - s * (u1 : ℂ))) +
           (((1 + u2 : ℝ) : ℂ) ^ (-s) - (1 - s * (u2 : ℂ))) -
           s * ((u1 + u2 : ℝ) : ℂ)‖ := by rw [norm_mul, norm_mul, mul_assoc]
    _ ≤ 1 * A0 ^ (-σ₀) * ((4 * R₀ + 32 * R₀ * (R₀ + 1) * (2 : ℝ) ^ (R₀ + 2)) / A0) := by
        have h12 : ‖c‖ * ‖(A : ℂ) ^ (-s)‖ ≤ 1 * A0 ^ (-σ₀) :=
          mul_le_mul hchi hA_norm (norm_nonneg _) zero_le_one
        exact mul_le_mul h12 hbrack (norm_nonneg _) (by positivity)
    _ = (4 * R₀ + 32 * R₀ * (R₀ + 1) * (2 : ℝ) ^ (R₀ + 2)) * (A0 ^ (-σ₀) / A0) := by ring
    _ = (4 * R₀ + 32 * R₀ * (R₀ + 1) * (2 : ℝ) ^ (R₀ + 2)) * A0 ^ (-σ₀ - 1) := by rw [hA0_pow]

private lemma outerBlock_norm_le {m : GI} (hm : m ≠ 0) [Fintype (giMod m)]
    (χ : MulChar (giMod m) ℂ) {σ₀ R₀ : ℝ} (hσ₀ : 0 < σ₀) (hR₀ : 0 ≤ R₀)
    (ab : ℤ × ℤ) {s : ℂ} (hs_re : σ₀ ≤ s.re) (hs_norm : ‖s‖ ≤ R₀) :
    ‖outerBlock m χ ab s‖ ≤
      ((normNat m : ℝ) ^ 2 * (4 * R₀ + 32 * R₀ * (R₀ + 1) * (2 : ℝ) ^ (R₀ + 2))) *
        (if ab = (0, 0) then (0 : ℝ) else ((ab.1 ^ 2 + ab.2 ^ 2 : ℝ)) ^ (-σ₀ - 1)) := by
  let M : ℕ := normNat m
  have hM_pos : 0 < M := normNat_pos_iff.mpr hm
  unfold outerBlock
  by_cases hbox : |ab.1| ≤ 6 ∧ |ab.2| ≤ 6
  · rw [if_pos hbox, norm_zero]
    split_ifs <;> positivity
  · have hnz : ab ≠ (0, 0) := by
      intro h; apply hbox; rw [h]; norm_num
    rw [if_neg hbox, if_neg hnz]
    have hmax7 : (7 : ℝ) ≤ max |(ab.1 : ℝ)| |(ab.2 : ℝ)| := by
      have hor : 7 ≤ |ab.1| ∨ 7 ≤ |ab.2| := by omega
      rcases hor with h1 | h2
      · exact le_trans (by exact_mod_cast h1) (le_max_left _ _)
      · exact le_trans (by exact_mod_cast h2) (le_max_right _ _)
    let A0 : ℝ := (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2
    have hA0_ge49 : (49 : ℝ) ≤ A0 := by
      rcases le_total |(ab.1 : ℝ)| |(ab.2 : ℝ)| with h | h
      · rw [max_eq_right h] at hmax7
        have : (49 : ℝ) ≤ (ab.2 : ℝ) ^ 2 := by nlinarith [sq_abs (ab.2 : ℝ)]
        dsimp only [A0]; nlinarith
      · rw [max_eq_left h] at hmax7
        have : (49 : ℝ) ≤ (ab.1 : ℝ) ^ 2 := by nlinarith [sq_abs (ab.1 : ℝ)]
        dsimp only [A0]; nlinarith
    have hterm_le : ∀ r ∈ Finset.range M, ∀ t ∈ Finset.range M,
        ‖χ (giMk m ⟨(r : ℤ), (t : ℤ)⟩) *
          (((((M : ℝ) * ab.1 + r) ^ 2 + ((M : ℝ) * ab.2 + t) ^ 2 : ℝ) : ℂ) ^ (-s) +
           ((((M : ℝ) * ab.1 - r) ^ 2 + ((M : ℝ) * ab.2 - t) ^ 2 : ℝ) : ℂ) ^ (-s) -
           2 * ((((M : ℝ) * ab.1) ^ 2 + ((M : ℝ) * ab.2) ^ 2 : ℝ) : ℂ) ^ (-s))‖ ≤
        (4 * R₀ + 32 * R₀ * (R₀ + 1) * (2 : ℝ) ^ (R₀ + 2)) * A0 ^ (-σ₀ - 1) :=
      fun r hr t ht =>
        outerBlock_term_norm_le hM_pos hA0_ge49 (Finset.mem_range.mp hr) (Finset.mem_range.mp ht)
          (norm_mulChar_le_one χ _) hσ₀ hR₀ hs_re hs_norm
    rw [norm_mul]
    have h8 : ‖((8 : ℂ)⁻¹)‖ ≤ 1 := by norm_num
    have hsum : ‖∑ r ∈ Finset.range M, ∑ t ∈ Finset.range M,
        χ (giMk m ⟨(r : ℤ), (t : ℤ)⟩) *
          (((((M : ℝ) * ab.1 + r) ^ 2 + ((M : ℝ) * ab.2 + t) ^ 2 : ℝ) : ℂ) ^ (-s) +
           ((((M : ℝ) * ab.1 - r) ^ 2 + ((M : ℝ) * ab.2 - t) ^ 2 : ℝ) : ℂ) ^ (-s) -
           2 * ((((M : ℝ) * ab.1) ^ 2 + ((M : ℝ) * ab.2) ^ 2 : ℝ) : ℂ) ^ (-s))‖ ≤
        (M : ℝ) ^ 2 * ((4 * R₀ + 32 * R₀ * (R₀ + 1) * (2 : ℝ) ^ (R₀ + 2)) * A0 ^ (-σ₀ - 1)) := by
      calc _ ≤ ∑ r ∈ Finset.range M, ‖∑ t ∈ Finset.range M, _‖ := norm_sum_le _ _
        _ ≤ ∑ r ∈ Finset.range M, ∑ t ∈ Finset.range M, ‖_‖ :=
            Finset.sum_le_sum fun r _ => norm_sum_le _ _
        _ ≤ ∑ _r ∈ Finset.range M, ∑ _t ∈ Finset.range M,
              ((4 * R₀ + 32 * R₀ * (R₀ + 1) * (2 : ℝ) ^ (R₀ + 2)) * A0 ^ (-σ₀ - 1)) :=
            Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun t ht => hterm_le r hr t ht
        _ = (M : ℝ) ^ 2 * ((4 * R₀ + 32 * R₀ * (R₀ + 1) * (2 : ℝ) ^ (R₀ + 2)) * A0 ^ (-σ₀ - 1)) := by
            simp [sq, mul_assoc]
    calc ‖((8 : ℂ)⁻¹)‖ * ‖∑ r ∈ Finset.range M, _‖
        ≤ 1 * ((M : ℝ) ^ 2 * ((4 * R₀ + 32 * R₀ * (R₀ + 1) * (2 : ℝ) ^ (R₀ + 2)) * A0 ^ (-σ₀ - 1))) :=
          mul_le_mul h8 hsum (norm_nonneg _) zero_le_one
      _ = ((M : ℝ) ^ 2 * (4 * R₀ + 32 * R₀ * (R₀ + 1) * (2 : ℝ) ^ (R₀ + 2))) * A0 ^ (-σ₀ - 1) := by ring

private lemma L_ext_nonprin_differentiableOn {m : GI} (hm : m ≠ 0) [Fintype (giMod m)]
    (χ : MulChar (giMod m) ℂ) :
    DifferentiableOn ℂ (L_ext_nonprin m χ) {s : ℂ | 0 < s.re} := by
  let M : ℕ := normNat m
  have hM_pos : 0 < M := normNat_pos_iff.mpr hm
  have hinner_diff : Differentiable ℂ (innerSum m χ) := by
    unfold innerSum
    refine Differentiable.const_mul ?_ _
    refine Differentiable.fun_sum fun a _ => Differentiable.fun_sum fun b _ =>
      Differentiable.fun_sum fun r _ => Differentiable.fun_sum fun t _ => ?_
    refine Differentiable.const_mul ?_ _
    refine Differentiable.add ?_ ?_
    · split_ifs with h
      · exact differentiable_const _
      · have hpos : (0 : ℝ) < ((M : ℝ) * a + r) ^ 2 + ((M : ℝ) * b + t) ^ 2 := by
          have hor : (M : ℤ) * a + r ≠ 0 ∨ (M : ℤ) * b + t ≠ 0 := not_and_or.mp h
          rcases hor with h1 | h2
          · have h1r : (M : ℝ) * a + r ≠ 0 := by exact_mod_cast h1
            nlinarith [sq_pos_of_ne_zero h1r, sq_nonneg ((M : ℝ) * b + t)]
          · have h2r : (M : ℝ) * b + t ≠ 0 := by exact_mod_cast h2
            nlinarith [sq_pos_of_ne_zero h2r, sq_nonneg ((M : ℝ) * a + r)]
        intro s; exact (differentiableAt_const _).cpow differentiableAt_id.neg
          (Or.inl (by rw [Complex.ofReal_re]; exact hpos))
    · split_ifs with h
      · exact differentiable_const _
      · have hpos : (0 : ℝ) < ((M : ℝ) * a - r) ^ 2 + ((M : ℝ) * b - t) ^ 2 := by
          have hor : (M : ℤ) * a - r ≠ 0 ∨ (M : ℤ) * b - t ≠ 0 := not_and_or.mp h
          rcases hor with h1 | h2
          · have h1r : (M : ℝ) * a - r ≠ 0 := by exact_mod_cast h1
            nlinarith [sq_pos_of_ne_zero h1r, sq_nonneg ((M : ℝ) * b - t)]
          · have h2r : (M : ℝ) * b - t ≠ 0 := by exact_mod_cast h2
            nlinarith [sq_pos_of_ne_zero h2r, sq_nonneg ((M : ℝ) * a - r)]
        intro s; exact (differentiableAt_const _).cpow differentiableAt_id.neg
          (Or.inl (by rw [Complex.ofReal_re]; exact hpos))
  have houter_diff : ∀ ab : ℤ × ℤ, Differentiable ℂ (outerBlock m χ ab) := by
    intro ab
    unfold outerBlock
    split_ifs with hbox
    · exact differentiable_const _
    · refine Differentiable.const_mul ?_ _
      refine Differentiable.fun_sum fun r hr => Differentiable.fun_sum fun t ht => ?_
      rw [Finset.mem_range] at hr ht
      refine Differentiable.const_mul ?_ _
      have hor : 7 ≤ |ab.1| ∨ 7 ≤ |ab.2| := by omega
      have hpos_pm : ∀ ε : ℝ, |ε| = 1 →
          (0 : ℝ) < ((M : ℝ) * ab.1 + ε * r) ^ 2 + ((M : ℝ) * ab.2 + ε * t) ^ 2 := by
        intro ε hε
        have hr_le : (r : ℝ) < M := by exact_mod_cast hr
        have ht_le : (t : ℝ) < M := by exact_mod_cast ht
        rcases hor with h1 | h2
        · have h1r : (7 : ℝ) ≤ |(ab.1 : ℝ)| := by exact_mod_cast h1
          have hne : (M : ℝ) * ab.1 + ε * r ≠ 0 := by
            intro heq
            have hlt : |(ε * r : ℝ)| < (M : ℝ) := by
              rw [abs_mul, hε, one_mul, abs_of_nonneg (Nat.cast_nonneg r)]; exact hr_le
            have hge : 7 * (M : ℝ) ≤ |(M : ℝ) * ab.1| := by
              rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < M)]; nlinarith
            have : |(M : ℝ) * ab.1| = |ε * r| := by
              have : (M : ℝ) * ab.1 = -(ε * r) := by linarith
              rw [this, abs_neg]
            linarith
          nlinarith [sq_pos_of_ne_zero hne, sq_nonneg ((M : ℝ) * ab.2 + ε * t)]
        · have h2r : (7 : ℝ) ≤ |(ab.2 : ℝ)| := by exact_mod_cast h2
          have hne : (M : ℝ) * ab.2 + ε * t ≠ 0 := by
            intro heq
            have hlt : |(ε * t : ℝ)| < (M : ℝ) := by
              rw [abs_mul, hε, one_mul, abs_of_nonneg (Nat.cast_nonneg t)]; exact ht_le
            have hge : 7 * (M : ℝ) ≤ |(M : ℝ) * ab.2| := by
              rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < M)]; nlinarith
            have : |(M : ℝ) * ab.2| = |ε * t| := by
              have : (M : ℝ) * ab.2 = -(ε * t) := by linarith
              rw [this, abs_neg]
            linarith
          nlinarith [sq_pos_of_ne_zero hne, sq_nonneg ((M : ℝ) * ab.1 + ε * r)]
      have hpos1 : (0 : ℝ) < ((M : ℝ) * ab.1 + r) ^ 2 + ((M : ℝ) * ab.2 + t) ^ 2 := by
        simpa using hpos_pm 1 (by norm_num)
      have hpos2 : (0 : ℝ) < ((M : ℝ) * ab.1 - r) ^ 2 + ((M : ℝ) * ab.2 - t) ^ 2 := by
        simpa [sub_eq_add_neg] using hpos_pm (-1) (by norm_num)
      have hpos0 : (0 : ℝ) < ((M : ℝ) * ab.1) ^ 2 + ((M : ℝ) * ab.2) ^ 2 := by
        rcases hor with h1 | h2
        · have h1r : (7 : ℝ) ≤ |(ab.1 : ℝ)| := by exact_mod_cast h1
          have hne : (M : ℝ) * ab.1 ≠ 0 := by
            intro h
            rcases mul_eq_zero.mp h with hM0 | ha0
            · exact (Nat.cast_pos.mpr hM_pos).ne' hM0
            · rw [ha0, abs_zero] at h1r; linarith
          nlinarith [sq_pos_of_ne_zero hne, sq_nonneg ((M : ℝ) * ab.2)]
        · have h2r : (7 : ℝ) ≤ |(ab.2 : ℝ)| := by exact_mod_cast h2
          have hne : (M : ℝ) * ab.2 ≠ 0 := by
            intro h
            rcases mul_eq_zero.mp h with hM0 | hb0
            · exact (Nat.cast_pos.mpr hM_pos).ne' hM0
            · rw [hb0, abs_zero] at h2r; linarith
          nlinarith [sq_pos_of_ne_zero hne, sq_nonneg ((M : ℝ) * ab.1)]
      intro s
      have d1 : DifferentiableAt ℂ (fun z => ((((M : ℝ) * ab.1 + r) ^ 2 + ((M : ℝ) * ab.2 + t) ^ 2 : ℝ) : ℂ) ^ (-z)) s :=
        (differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl (by rw [Complex.ofReal_re]; exact hpos1))
      have d2 : DifferentiableAt ℂ (fun z => ((((M : ℝ) * ab.1 - r) ^ 2 + ((M : ℝ) * ab.2 - t) ^ 2 : ℝ) : ℂ) ^ (-z)) s :=
        (differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl (by rw [Complex.ofReal_re]; exact hpos2))
      have d0 : DifferentiableAt ℂ (fun z => ((((M : ℝ) * ab.1) ^ 2 + ((M : ℝ) * ab.2) ^ 2 : ℝ) : ℂ) ^ (-z)) s :=
        (differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl (by rw [Complex.ofReal_re]; exact hpos0))
      exact (d1.add d2).sub (d0.const_mul 2)
  intro s₀ hs₀
  have hs₀_pos : 0 < s₀.re := hs₀
  let σ₀ : ℝ := s₀.re / 2
  let R₀ : ℝ := ‖s₀‖ + σ₀
  let U : Set ℂ := Metric.ball s₀ σ₀
  have hσ₀_pos : 0 < σ₀ := half_pos hs₀_pos
  have hR₀_nn : 0 ≤ R₀ := by positivity
  have htsum_diff : DifferentiableOn ℂ (fun w => ∑' ab : ℤ × ℤ, outerBlock m χ ab w) U := by
    let C : ℝ := (normNat m : ℝ) ^ 2 * (4 * R₀ + 32 * R₀ * (R₀ + 1) * (2 : ℝ) ^ (R₀ + 2))
    refine differentiableOn_tsum_of_summable_norm
      ((summable_int_prod_normSq_rpow hσ₀_pos).mul_left C)
      (fun ab => (houter_diff ab).differentiableOn) Metric.isOpen_ball ?_
    intro ab w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hw_re : σ₀ ≤ w.re := by
      have hre : |w.re - s₀.re| ≤ ‖w - s₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - s₀)
      have := (abs_le.mp (hre.trans hw.le)).1
      dsimp only [σ₀] at *; linarith
    have hw_norm : ‖w‖ ≤ R₀ := by
      calc ‖w‖ = ‖(w - s₀) + s₀‖ := by ring_nf
        _ ≤ ‖w - s₀‖ + ‖s₀‖ := norm_add_le _ _
        _ ≤ σ₀ + ‖s₀‖ := by linarith
        _ = R₀ := by dsimp only [R₀]; ring
    exact outerBlock_norm_le hm χ hσ₀_pos hR₀_nn ab hw_re hw_norm
  have hdiff_at : DifferentiableAt ℂ (L_ext_nonprin m χ) s₀ :=
    hinner_diff.differentiableAt.add
      (htsum_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hσ₀_pos)))
  exact hdiff_at.differentiableWithinAt

private lemma L_ext_nonprin_eq_LSeries {m : GI} (hm : m ≠ 0) [Fintype (giMod m)]
    {χ : MulChar (giMod m) ℂ} (hχ_mem : χ ∈ unitTrivSubgroup m) (hχ_ne : χ ≠ 1)
    {s : ℂ} (hs : 1 < s.re) :
    L_ext_nonprin m χ s = LSeries ⇑(charArith m χ) s := by
  let M : ℕ := normNat m
  have hM_pos : 0 < M := normNat_pos_iff.mpr hm
  have hMdvd : m ∣ (M : GI) := ⟨star m, (mul_star_eq_normNat m).symm⟩
  -- Step 1: Full lattice sum over GI equals 4 * LSeries (charArith m χ) s
  let F : GI → ℂ := fun z => if z = 0 then 0 else χ (giMk m z) * (normNat z : ℂ) ^ (-s)
  have hF_summable : Summable F := by
    -- Summable by grouping by normNat z ∈ ℕ (each n ≥ 1 has 4 * (QNorm n).card elements of norm n!)
    have hnorm_sum : Summable (fun n : ℕ => (4 : ℝ) * ((QNorm n).card : ℝ) * ((n : ℝ) ^ s.re)⁻¹) := by
      have hrq := (LSeriesSummable_rQArith hs).norm.mul_left 4
      refine hrq.congr fun n => ?_
      by_cases hn : n = 0
      · simp [LSeries.term, hn, QNorm_zero]
      · simp only [LSeries.term, hn, ↓reduceIte, norm_div]
        change 4 * (‖((QNorm n).card : ℂ)‖ / ‖(n : ℂ) ^ s‖) = _
        rw [Complex.norm_natCast, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
          div_eq_mul_inv, mul_assoc]
    refine Summable.of_norm ?_
    refine summable_of_sum_le (c := ∑' n : ℕ, (4 : ℝ) * ((QNorm n).card : ℝ) * ((n : ℝ) ^ s.re)⁻¹)
      (fun z => norm_nonneg (F z)) fun S => ?_
    let N := (S.sup normNat) + 1
    let fiber (n : ℕ) : Finset GI := (giUnitsFinset ×ˢ QNorm n).image (fun p => p.1 * p.2)
    have hS_sub : S.filter (· ≠ 0) ⊆ (Finset.range N).biUnion fiber := by
      intro z hz
      rw [Finset.mem_filter] at hz
      rw [Finset.mem_biUnion]
      refine ⟨normNat z, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hz.1)), ?_⟩
      simp only [fiber, Finset.mem_image, Finset.mem_product, Prod.exists]
      have hne : z ≠ 0 := hz.2
      obtain ⟨u, hu⟩ := (toQ_associated z)
      refine ⟨(u : GI), toQ z, ⟨(mem_giUnitsFinset_iff _).mpr u.isUnit,
        mem_QNorm_iff.mpr ⟨toQ_inQ hne, normNat_toQ z⟩⟩, ?_⟩
      rw [mul_comm, hu]
    have hfiber_sum : ∀ n : ℕ, ∑ z ∈ fiber n, ‖F z‖ ≤ (4 : ℝ) * ((QNorm n).card : ℝ) * ((n : ℝ) ^ s.re)⁻¹ := by
      intro n
      cases n with
      | zero => simp [fiber, QNorm_zero]
      | succ n' =>
        have hn_pos : 0 < n' + 1 := Nat.succ_pos n'
        calc ∑ z ∈ fiber (n' + 1), ‖F z‖
            ≤ ∑ _z ∈ fiber (n' + 1), (((n' + 1 : ℕ) : ℝ) ^ s.re)⁻¹ := by
              refine Finset.sum_le_sum fun z hz => ?_
              simp only [fiber, Finset.mem_image, Finset.mem_product, Prod.exists] at hz
              obtain ⟨u, q, ⟨hu, hq⟩, rfl⟩ := hz
              have hqn := (mem_QNorm_iff.mp hq).2
              have hnorm : normNat (u * q) = n' + 1 := by
                rw [normNat_mul, normNat_eq_one_iff.mpr ((mem_giUnitsFinset_iff _).mp hu), one_mul, hqn]
              have hne : u * q ≠ 0 := normNat_pos_iff.mp (by omega)
              simp only [F, if_neg hne, norm_mul, hnorm]
              rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn_pos),
                neg_re, Real.rpow_neg (Nat.cast_nonneg _)]
              calc ‖χ (giMk m (u * q))‖ * (((n' + 1 : ℕ) : ℝ) ^ s.re)⁻¹
                  ≤ 1 * (((n' + 1 : ℕ) : ℝ) ^ s.re)⁻¹ :=
                    mul_le_mul_of_nonneg_right (norm_mulChar_le_one χ _) (by positivity)
                _ = (((n' + 1 : ℕ) : ℝ) ^ s.re)⁻¹ := one_mul _
          _ = ((fiber (n' + 1)).card : ℝ) * (((n' + 1 : ℕ) : ℝ) ^ s.re)⁻¹ := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (4 * ((QNorm (n' + 1)).card : ℝ)) * (((n' + 1 : ℕ) : ℝ) ^ s.re)⁻¹ := by
              gcongr
              have hle : (fiber (n' + 1)).card ≤ (giUnitsFinset ×ˢ QNorm (n' + 1)).card := Finset.card_image_le
              rw [Finset.card_product, card_giUnitsFinset] at hle
              exact_mod_cast hle
    calc ∑ z ∈ S, ‖F z‖
        = ∑ z ∈ S.filter (· ≠ 0), ‖F z‖ := by
          rw [← Finset.sum_filter_add_sum_filter_not S (· ≠ 0)]
          have h0 : ∑ z ∈ S.filter (fun z => ¬ z ≠ 0), ‖F z‖ = 0 :=
            Finset.sum_eq_zero fun z hz => by
              have : z = 0 := not_not.mp (Finset.mem_filter.mp hz).2
              simp [F, this]
          linarith
      _ ≤ ∑ z ∈ (Finset.range N).biUnion fiber, ‖F z‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => norm_nonneg _)
      _ ≤ ∑ n ∈ Finset.range N, ∑ z ∈ fiber n, ‖F z‖ :=
          finset_sum_biUnion_le _ _ _ (fun _ => norm_nonneg _)
      _ ≤ ∑ n ∈ Finset.range N, (4 : ℝ) * ((QNorm n).card : ℝ) * ((n : ℝ) ^ s.re)⁻¹ :=
          Finset.sum_le_sum fun n _ => hfiber_sum n
      _ ≤ ∑' n : ℕ, (4 : ℝ) * ((QNorm n).card : ℝ) * ((n : ℝ) ^ s.re)⁻¹ :=
          hnorm_sum.sum_le_tsum (Finset.range N) (fun n _ => by positivity)
  -- Show ∑' z : GI, F z = 4 * LSeries ⇑(charArith m χ) s
  have htsum_F_eq : ∑' z : GI, F z = 4 * LSeries ⇑(charArith m χ) s := by
    have hL : HasSum (fun n : ℕ => LSeries.term ⇑(charArith m χ) s n) (LSeries ⇑(charArith m χ) s) :=
      (LSeriesSummable_charArith χ hs).hasSum
    have h4L : HasSum (fun n : ℕ => (4 : ℂ) * LSeries.term ⇑(charArith m χ) s n)
        (4 * LSeries ⇑(charArith m χ) s) := hL.mul_left 4
    have hfib := hF_summable.hasSum.tsum_fiberwise normNat
    rw [← hfib.tsum_eq, ← h4L.tsum_eq]
    congr 1; ext n
    cases n with
    | zero =>
      simp only [LSeries.term, ↓reduceIte, mul_zero]
      have h0 : ∀ z : ↑(normNat ⁻¹' {0}), F z.val = 0 := fun z => by
        have : z.val = 0 := normNat_eq_zero_iff.mp z.prop
        simp [F, this]
      simp_rw [h0]
      exact tsum_zero
    | succ n' =>
      let S_n : Finset {z : GI // normNat z = n' + 1} :=
        (giUnitsFinset ×ˢ QNorm (n' + 1)).attach.image fun p =>
          ⟨p.val.1 * p.val.2, by
            have hp := Finset.mem_product.mp p.prop
            rw [normNat_mul, normNat_eq_one_iff.mpr ((mem_giUnitsFinset_iff _).mp hp.1),
              one_mul, (mem_QNorm_iff.mp hp.2).2]⟩
      have hS_univ : ∀ z : {z : GI // normNat z = n' + 1}, z ∈ S_n := by
        intro ⟨z, hz⟩
        have hne : z ≠ 0 := normNat_pos_iff.mp (by omega)
        obtain ⟨u, hu⟩ := toQ_associated z
        simp only [S_n, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        refine ⟨((u : GI), toQ z), Finset.mem_product.mpr ⟨(mem_giUnitsFinset_iff _).mpr u.isUnit,
          mem_QNorm_iff.mpr ⟨toQ_inQ hne, by rw [normNat_toQ, hz]⟩⟩, ?_⟩
        exact Subtype.ext (by dsimp only; rw [mul_comm, hu])
      have hfin_eq : ∑' z : {z : GI // normNat z = n' + 1}, F z.val =
          ∑ z ∈ S_n, F z.val := tsum_eq_sum fun z hz => absurd (hS_univ z) hz
      change ∑' z : {z : GI // normNat z = n' + 1}, F z.val = _
      rw [hfin_eq]
      have hinj : Set.InjOn (fun p : {p : GI × GI // p ∈ giUnitsFinset ×ˢ QNorm (n' + 1)} =>
          (⟨p.val.1 * p.val.2, by
            have hp := Finset.mem_product.mp p.prop
            rw [normNat_mul, normNat_eq_one_iff.mpr ((mem_giUnitsFinset_iff _).mp hp.1),
              one_mul, (mem_QNorm_iff.mp hp.2).2]⟩ : {z : GI // normNat z = n' + 1}))
          (Finset.attach (giUnitsFinset ×ˢ QNorm (n' + 1)) : Set _) := by
        rintro ⟨⟨u₁, q₁⟩, h₁⟩ _ ⟨⟨u₂, q₂⟩, h₂⟩ _ heq
        have heq' : u₁ * q₁ = u₂ * q₂ := congrArg Subtype.val heq
        have hp₁ := Finset.mem_product.mp h₁
        have hp₂ := Finset.mem_product.mp h₂
        have hu₁ : IsUnit u₁ := (mem_giUnitsFinset_iff _).mp hp₁.1
        have hu₂ : IsUnit u₂ := (mem_giUnitsFinset_iff _).mp hp₂.1
        have hq₁ : InQ q₁ := (mem_QNorm_iff.mp hp₁.2).1
        have hq₂ : InQ q₂ := (mem_QNorm_iff.mp hp₂.2).1
        have hass : Associated q₁ q₂ := by
          obtain ⟨v₁, hv₁⟩ := hu₁; obtain ⟨v₂, hv₂⟩ := hu₂
          refine ⟨v₁ * v₂⁻¹, ?_⟩
          have h1 : (v₁ : GI) * q₁ = (v₂ : GI) * q₂ := by rwa [hv₁, hv₂]
          calc q₁ * ↑(v₁ * v₂⁻¹) = (v₂⁻¹ : GIˣ) * ((v₁ : GI) * q₁) := by push_cast; ring
            _ = (v₂⁻¹ : GIˣ) * ((v₂ : GI) * q₂) := by rw [h1]
            _ = q₂ := by rw [← mul_assoc, Units.inv_mul, one_mul]
        have hqeq : q₁ = q₂ := eq_of_associated_of_inQ hass hq₁ hq₂
        subst hqeq
        have hueq : u₁ = u₂ := mul_right_cancel₀ hq₁.ne_zero heq'
        subst hueq; rfl
      rw [Finset.sum_image (by intro x hx y hy h; exact hinj hx hy h)]
      change ∑ x ∈ (giUnitsFinset ×ˢ QNorm (n' + 1)).attach, F (x.val.1 * x.val.2) = _
      rw [Finset.sum_attach (giUnitsFinset ×ˢ QNorm (n' + 1)) (fun p => F (p.1 * p.2)),
        Finset.sum_product]
      have hinner : ∀ u ∈ giUnitsFinset,
          ∑ q ∈ QNorm (n' + 1), F (u * q) = LSeries.term ⇑(charArith m χ) s (n' + 1) := by
        intro u hu
        have hsum_q : ∑ q ∈ QNorm (n' + 1), F (u * q) =
            (∑ q ∈ QNorm (n' + 1), χ (giMk m q)) * ((n' + 1 : ℕ) : ℂ) ^ (-s) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun q hq => ?_
          have ⟨hqq, hqn⟩ := mem_QNorm_iff.mp hq
          have hu_u : IsUnit u := (mem_giUnitsFinset_iff _).mp hu
          have hne : u * q ≠ 0 := mul_ne_zero hu_u.ne_zero hqq.ne_zero
          have hnorm : normNat (u * q) = n' + 1 := by
            rw [normNat_mul, normNat_eq_one_iff.mpr hu_u, one_mul, hqn]
          simp only [F, if_neg hne, hnorm, unitTriv_apply_mul_unit hχ_mem hu q]
        rw [hsum_q]
        simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte, charArith, div_eq_mul_inv, cpow_neg]
        rfl
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_giUnitsFinset, nsmul_eq_mul]
      norm_cast
  -- Step 2: Reindex `F` by `(ℤ × ℤ) × (Fin M × Fin M)` via BOTH `+` and `-`, average, and split inner/outer!
  have hM0 : (M : ℤ) ≠ 0 := by omega
  let ePlus : (ℤ × ℤ) × (Fin M × Fin M) ≃ GI :=
    { toFun := fun p => ⟨(M : ℤ) * p.1.1 + p.2.1.val, (M : ℤ) * p.1.2 + p.2.2.val⟩
      invFun := fun z => ((z.re / (M : ℤ), z.im / (M : ℤ)),
        (⟨(z.re % (M : ℤ)).toNat, by
            have h1 := Int.emod_nonneg z.re hM0
            have h2 := Int.emod_lt_of_pos z.re (Int.natCast_pos.mpr hM_pos)
            have h3 : ((z.re % (M : ℤ)).toNat : ℤ) = z.re % (M : ℤ) := Int.toNat_of_nonneg h1
            omega⟩,
         ⟨(z.im % (M : ℤ)).toNat, by
            have h1 := Int.emod_nonneg z.im hM0
            have h2 := Int.emod_lt_of_pos z.im (Int.natCast_pos.mpr hM_pos)
            have h3 : ((z.im % (M : ℤ)).toNat : ℤ) = z.im % (M : ℤ) := Int.toNat_of_nonneg h1
            omega⟩))
      left_inv := fun ⟨⟨a, b⟩, ⟨r, t⟩⟩ => by
        have hr1 : ((M : ℤ) * a + r.val) / (M : ℤ) = a := by
          rw [add_comm, mul_comm, Int.add_mul_ediv_right _ _ hM0, Int.ediv_eq_zero_of_lt (by omega) (by omega)]
          omega
        have hr2 : ((M : ℤ) * a + r.val) % (M : ℤ) = r.val := by
          rw [add_comm, mul_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
        have ht1 : ((M : ℤ) * b + t.val) / (M : ℤ) = b := by
          rw [add_comm, mul_comm, Int.add_mul_ediv_right _ _ hM0, Int.ediv_eq_zero_of_lt (by omega) (by omega)]
          omega
        have ht2 : ((M : ℤ) * b + t.val) % (M : ℤ) = t.val := by
          rw [add_comm, mul_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
        ext <;> simp [hr1, hr2, ht1, ht2]
      right_inv := fun z => by
        have h1 := Int.mul_ediv_add_emod z.re (M : ℤ)
        have h2 := Int.mul_ediv_add_emod z.im (M : ℤ)
        have hr_nn : 0 ≤ z.re % (M : ℤ) := Int.emod_nonneg z.re hM0
        have hi_nn : 0 ≤ z.im % (M : ℤ) := Int.emod_nonneg z.im hM0
        ext
        · dsimp only; rw [Int.toNat_of_nonneg hr_nn]; exact h1
        · dsimp only; rw [Int.toNat_of_nonneg hi_nn]; exact h2 }
  let eMinus : (ℤ × ℤ) × (Fin M × Fin M) ≃ GI :=
    ePlus.trans (Equiv.neg GI)
  -- Check `eMinus ((a, b), (r, t)) = ⟨-(M * a + r), -(M * b + t)⟩ = -ePlus ((a, b), (r, t))`, wait:
  -- Better: define eMinus directly as `fun p => ⟨M * p.1.1 - p.2.1.val, M * p.1.2 - p.2.2.val⟩`!
  let eMinus' : (ℤ × ℤ) × (Fin M × Fin M) ≃ GI :=
    (Equiv.prodCongr (Equiv.neg (ℤ × ℤ)) (Equiv.refl (Fin M × Fin M))).trans
      (ePlus.trans (Equiv.neg GI))
  have heMinus'_apply : ∀ a b : ℤ, ∀ r t : Fin M,
      eMinus' ((a, b), (r, t)) = ⟨(M : ℤ) * a - r.val, (M : ℤ) * b - t.val⟩ := by
    intro a b r t
    ext <;> simp [eMinus', ePlus] <;> ring
  -- Summability of `F ∘ ePlus` and `F ∘ eMinus'`
  have hsum_plus : Summable (fun p : (ℤ × ℤ) × (Fin M × Fin M) => F (ePlus p)) :=
    hF_summable.comp_injective ePlus.injective
  have hsum_minus : Summable (fun p : (ℤ × ℤ) × (Fin M × Fin M) => F (eMinus' p)) :=
    hF_summable.comp_injective eMinus'.injective
  have htsum_plus : ∑' ab : ℤ × ℤ, ∑ rt : Fin M × Fin M, F (ePlus (ab, rt)) = ∑' z : GI, F z := by
    rw [← ePlus.tsum_eq F]
    have := hsum_plus.tsum_prod
    simpa [tsum_fintype] using this.symm
  have htsum_minus : ∑' ab : ℤ × ℤ, ∑ rt : Fin M × Fin M, F (eMinus' (ab, rt)) = ∑' z : GI, F z := by
    rw [← eMinus'.tsum_eq F]
    have := hsum_minus.tsum_prod
    simpa [tsum_fintype] using this.symm
  let blockSum : ℤ × ℤ → ℂ := fun ab =>
    (8 : ℂ)⁻¹ * (∑ rt : Fin M × Fin M, (F (ePlus (ab, rt)) + F (eMinus' (ab, rt))))
  have h1_sum : Summable (fun ab : ℤ × ℤ => ∑ rt : Fin M × Fin M, F (ePlus (ab, rt))) := by
    simpa [tsum_fintype] using hsum_plus.prod
  have h2_sum : Summable (fun ab : ℤ × ℤ => ∑ rt : Fin M × Fin M, F (eMinus' (ab, rt))) := by
    simpa [tsum_fintype] using hsum_minus.prod
  have hblock_summable : Summable blockSum := by
    have h12 := (h1_sum.add h2_sum).mul_left (8 : ℂ)⁻¹
    refine h12.congr fun ab => ?_
    simp [blockSum, Finset.sum_add_distrib]
  have htsum_block : ∑' ab : ℤ × ℤ, blockSum ab = LSeries ⇑(charArith m χ) s := by
    have hEq : ∑' ab : ℤ × ℤ, blockSum ab =
        (8 : ℂ)⁻¹ * ((∑' ab : ℤ × ℤ, ∑ rt : Fin M × Fin M, F (ePlus (ab, rt))) +
                     (∑' ab : ℤ × ℤ, ∑ rt : Fin M × Fin M, F (eMinus' (ab, rt)))) := by
      simp_rw [blockSum, Finset.sum_add_distrib, tsum_mul_left, h1_sum.tsum_add h2_sum]
    rw [hEq, htsum_plus, htsum_minus, htsum_F_eq]
    ring
  -- Show `blockSum ab = outerBlock m χ ab s` outside `Ibox := Icc (-6) 6 ×ˢ Icc (-6) 6`,
  -- and `∑ ab ∈ Ibox, blockSum ab = innerSum m χ s`!
  let Ibox : Finset (ℤ × ℤ) := Finset.Icc (-6 : ℤ) 6 ×ˢ Finset.Icc (-6 : ℤ) 6
  have hmem_Ibox : ∀ ab : ℤ × ℤ, ab ∈ Ibox ↔ |ab.1| ≤ 6 ∧ |ab.2| ≤ 6 := by
    intro ⟨a, b⟩
    simp only [Ibox, Finset.mem_product, Finset.mem_Icc, abs_le]
  have hchi_plus : ∀ a b : ℤ, ∀ r t : ℕ,
      χ (giMk m ⟨(M : ℤ) * a + r, (M : ℤ) * b + t⟩) = χ (giMk m ⟨(r : ℤ), (t : ℤ)⟩) := by
    intro a b r t
    congr 1; rw [giMk_eq_iff]
    refine hMdvd.trans ⟨⟨a, b⟩, ?_⟩
    ext <;> simp
  have hchi_minus : ∀ a b : ℤ, ∀ r t : ℕ,
      χ (giMk m ⟨(M : ℤ) * a - r, (M : ℤ) * b - t⟩) = χ (giMk m ⟨(r : ℤ), (t : ℤ)⟩) := by
    intro a b r t
    have hneg : χ (giMk m ⟨-(r : ℤ), -(t : ℤ)⟩) = χ (giMk m ⟨(r : ℤ), (t : ℤ)⟩) := by
      have : (⟨-(r : ℤ), -(t : ℤ)⟩ : GI) = (-1 : GI) * ⟨(r : ℤ), (t : ℤ)⟩ := by ext <;> simp
      rw [this]
      exact unitTriv_apply_mul_unit hχ_mem (by simp [giUnitsFinset]) _
    rw [← hneg]; congr 1; rw [giMk_eq_iff]
    refine hMdvd.trans ⟨⟨a, b⟩, ?_⟩
    ext <;> simp
  have hF_expand : ∀ (x y : ℤ),
      F ⟨x, y⟩ = χ (giMk m ⟨x, y⟩) *
        (if x = 0 ∧ y = 0 then (0 : ℂ) else ((((x : ℝ) ^ 2 + (y : ℝ) ^ 2 : ℝ) : ℂ) ^ (-s))) := by
    intro x y
    by_cases hxy : x = 0 ∧ y = 0
    · have hz : (⟨x, y⟩ : GI) = 0 := Zsqrtd.ext hxy.1 hxy.2
      rw [hz]; simp [F, hxy.1, hxy.2]
    · have hz : (⟨x, y⟩ : GI) ≠ 0 := by
        intro h; apply hxy; exact ⟨congrArg Zsqrtd.re h, congrArg Zsqrtd.im h⟩
      simp only [F, if_neg hz, if_neg hxy]
      congr 2
      have hnorm : (normNat ⟨x, y⟩ : ℝ) = (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
        have : (normNat ⟨x, y⟩ : ℤ) = x ^ 2 + y ^ 2 := normNat_eq ⟨x, y⟩
        exact_mod_cast this
      rw [← hnorm]; norm_cast
  have hblock_eq : ∀ ab : ℤ × ℤ, blockSum ab =
      (8 : ℂ)⁻¹ * ∑ r ∈ Finset.range M, ∑ t ∈ Finset.range M,
        χ (giMk m ⟨(r : ℤ), (t : ℤ)⟩) *
          ((if (M : ℤ) * ab.1 + r = 0 ∧ (M : ℤ) * ab.2 + t = 0 then (0 : ℂ)
            else ((((M : ℝ) * ab.1 + r) ^ 2 + ((M : ℝ) * ab.2 + t) ^ 2 : ℝ) : ℂ) ^ (-s)) +
           (if (M : ℤ) * ab.1 - r = 0 ∧ (M : ℤ) * ab.2 - t = 0 then (0 : ℂ)
            else ((((M : ℝ) * ab.1 - r) ^ 2 + ((M : ℝ) * ab.2 - t) ^ 2 : ℝ) : ℂ) ^ (-s))) := by
    intro ⟨a, b⟩
    dsimp only [blockSum]
    congr 1
    rw [Fintype.sum_prod_type]
    have hpt : ∀ r t : Fin M, F (ePlus ((a, b), (r, t))) + F (eMinus' ((a, b), (r, t))) =
        χ (giMk m ⟨(r.val : ℤ), (t.val : ℤ)⟩) *
          ((if (M : ℤ) * a + r.val = 0 ∧ (M : ℤ) * b + t.val = 0 then (0 : ℂ)
            else ((((M : ℝ) * a + r.val) ^ 2 + ((M : ℝ) * b + t.val) ^ 2 : ℝ) : ℂ) ^ (-s)) +
           (if (M : ℤ) * a - r.val = 0 ∧ (M : ℤ) * b - t.val = 0 then (0 : ℂ)
            else ((((M : ℝ) * a - r.val) ^ 2 + ((M : ℝ) * b - t.val) ^ 2 : ℝ) : ℂ) ^ (-s))) := by
      intro r t
      rw [heMinus'_apply a b r t]
      change F ⟨(M : ℤ) * a + r.val, (M : ℤ) * b + t.val⟩ +
        F ⟨(M : ℤ) * a - r.val, (M : ℤ) * b - t.val⟩ = _
      rw [hF_expand, hF_expand, hchi_plus, hchi_minus, ← mul_add]
      push_cast; rfl
    simp_rw [hpt]
    rw [Fin.sum_univ_eq_sum_range (fun r => ∑ t : Fin M,
      χ (giMk m ⟨(r : ℤ), (t.val : ℤ)⟩) *
        ((if (M : ℤ) * a + r = 0 ∧ (M : ℤ) * b + t.val = 0 then (0 : ℂ)
          else ((((M : ℝ) * a + r) ^ 2 + ((M : ℝ) * b + t.val) ^ 2 : ℝ) : ℂ) ^ (-s)) +
         (if (M : ℤ) * a - r = 0 ∧ (M : ℤ) * b - t.val = 0 then (0 : ℂ)
          else ((((M : ℝ) * a - r) ^ 2 + ((M : ℝ) * b - t.val) ^ 2 : ℝ) : ℂ) ^ (-s))))]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact Fin.sum_univ_eq_sum_range (fun t =>
      χ (giMk m ⟨(r : ℤ), (t : ℤ)⟩) *
        ((if (M : ℤ) * a + r = 0 ∧ (M : ℤ) * b + t = 0 then (0 : ℂ)
          else ((((M : ℝ) * a + r) ^ 2 + ((M : ℝ) * b + t) ^ 2 : ℝ) : ℂ) ^ (-s)) +
         (if (M : ℤ) * a - r = 0 ∧ (M : ℤ) * b - t = 0 then (0 : ℂ)
          else ((((M : ℝ) * a - r) ^ 2 + ((M : ℝ) * b - t) ^ 2 : ℝ) : ℂ) ^ (-s)))) M
  have houter_eq : ∀ ab : ℤ × ℤ, ab ∉ Ibox → outerBlock m χ ab s = blockSum ab := by
    intro ab hab
    rw [hmem_Ibox] at hab
    rw [hblock_eq ab]
    unfold outerBlock
    rw [if_neg hab]
    have hor : 7 ≤ |ab.1| ∨ 7 ≤ |ab.2| := by omega
    have hne_p : ∀ r ∈ Finset.range M, ∀ t ∈ Finset.range M,
        ¬ ((M : ℤ) * ab.1 + r = 0 ∧ (M : ℤ) * ab.2 + t = 0) := by
      intro r hr t ht ⟨h1, h2⟩
      rw [Finset.mem_range] at hr ht
      rcases hor with ha | hb
      · rcases le_or_gt 0 ab.1 with h | h
        · rw [abs_of_nonneg h] at ha; nlinarith
        · rw [abs_of_neg h] at ha; nlinarith
      · rcases le_or_gt 0 ab.2 with h | h
        · rw [abs_of_nonneg h] at hb; nlinarith
        · rw [abs_of_neg h] at hb; nlinarith
    have hne_m : ∀ r ∈ Finset.range M, ∀ t ∈ Finset.range M,
        ¬ ((M : ℤ) * ab.1 - r = 0 ∧ (M : ℤ) * ab.2 - t = 0) := by
      intro r hr t ht ⟨h1, h2⟩
      rw [Finset.mem_range] at hr ht
      rcases hor with ha | hb
      · rcases le_or_gt 0 ab.1 with h | h
        · rw [abs_of_nonneg h] at ha; nlinarith
        · rw [abs_of_neg h] at ha; nlinarith
      · rcases le_or_gt 0 ab.2 with h | h
        · rw [abs_of_nonneg h] at hb; nlinarith
        · rw [abs_of_neg h] at hb; nlinarith
    have hsub0 : ∑ r ∈ Finset.range (normNat m), ∑ t ∈ Finset.range (normNat m),
        χ (giMk m ⟨(r : ℤ), (t : ℤ)⟩) *
          (2 * ((((normNat m : ℝ) * ab.1) ^ 2 + ((normNat m : ℝ) * ab.2) ^ 2 : ℝ) : ℂ) ^ (-s)) = 0 := by
      simp_rw [← Finset.sum_mul]
      rw [sum_box_eq_zero_of_ne_one hm hχ_ne, zero_mul]
    have hsplit_sub : (∑ r ∈ Finset.range (normNat m), ∑ t ∈ Finset.range (normNat m),
            χ (giMk m ⟨(r : ℤ), (t : ℤ)⟩) *
              (((((normNat m : ℝ) * ab.1 + r) ^ 2 + ((normNat m : ℝ) * ab.2 + t) ^ 2 : ℝ) : ℂ) ^ (-s) +
               ((((normNat m : ℝ) * ab.1 - r) ^ 2 + ((normNat m : ℝ) * ab.2 - t) ^ 2 : ℝ) : ℂ) ^ (-s) -
               2 * ((((normNat m : ℝ) * ab.1) ^ 2 + ((normNat m : ℝ) * ab.2) ^ 2 : ℝ) : ℂ) ^ (-s))) =
        (∑ r ∈ Finset.range (normNat m), ∑ t ∈ Finset.range (normNat m),
            χ (giMk m ⟨(r : ℤ), (t : ℤ)⟩) *
              (((((normNat m : ℝ) * ab.1 + r) ^ 2 + ((normNat m : ℝ) * ab.2 + t) ^ 2 : ℝ) : ℂ) ^ (-s) +
               ((((normNat m : ℝ) * ab.1 - r) ^ 2 + ((normNat m : ℝ) * ab.2 - t) ^ 2 : ℝ) : ℂ) ^ (-s))) -
        (∑ r ∈ Finset.range (normNat m), ∑ t ∈ Finset.range (normNat m),
            χ (giMk m ⟨(r : ℤ), (t : ℤ)⟩) *
              (2 * ((((normNat m : ℝ) * ab.1) ^ 2 + ((normNat m : ℝ) * ab.2) ^ 2 : ℝ) : ℂ) ^ (-s))) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    dsimp only
    rw [hsplit_sub, hsub0, sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun t ht => ?_
    rw [if_neg (hne_p r hr t ht), if_neg (hne_m r hr t ht)]
  have hinner_eq : innerSum m χ s = ∑ ab ∈ Ibox, blockSum ab := by
    simp_rw [hblock_eq, ← Finset.mul_sum]
    dsimp only [innerSum, Ibox]
    rw [Finset.sum_product]
  rw [L_ext_nonprin, hinner_eq, ← htsum_block]
  have hsplit := hblock_summable.sum_add_tsum_compl (s := Ibox)
  rw [← hsplit]
  congr 1
  have houter_zero : ∀ ab ∈ Ibox, outerBlock m χ ab s = 0 := fun ab hab => by
    unfold outerBlock; rw [if_pos ((hmem_Ibox ab).mp hab)]
  have houter_sum : Summable (fun ab : ℤ × ℤ => outerBlock m χ ab s) := by
    have hsub : Summable (fun ab : ℤ × ℤ => if ab ∈ Ibox then 0 else blockSum ab) :=
      hblock_summable.indicator (Ibox : Set (ℤ × ℤ))ᶜ |>.congr fun ab => by
        by_cases h : ab ∈ Ibox <;> simp [h]
    refine hsub.congr fun ab => ?_
    by_cases h : ab ∈ Ibox
    · rw [if_pos h, houter_zero ab h]
    · rw [if_neg h, houter_eq ab h]
  have houter_split := houter_sum.sum_add_tsum_compl (s := Ibox)
  rw [Finset.sum_eq_zero houter_zero, zero_add] at houter_split
  rw [← houter_split]
  refine tsum_congr fun ab => houter_eq ab.val ab.prop

/-! ### Module 5: Landau non-vanishing of `L_ext_nonprin m χ 1` -/

private noncomputable def geomPow (a : ℂ) (s : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun k => if s ∣ k then a ^ (k / s) else 0

private def geomPowNat (s : ℕ) : PowerSeries ℕ :=
  PowerSeries.mk fun k => if s ∣ k then 1 else 0

private lemma one_sub_mul_geomPow (a : ℂ) {s : ℕ} (hs : 0 < s) :
    (1 - PowerSeries.C a * PowerSeries.X ^ s) * geomPow a s = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  simp only [geomPow, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hn0 : n = 0
  · subst hn0
    have hns : ¬ s ≤ 0 := by omega
    simp [hns]
  · rw [if_neg hn0]
    by_cases hsn : s ≤ n
    · rw [if_pos hsn]
      have hdvd_iff : s ∣ n - s ↔ s ∣ n := by
        constructor
        · rintro ⟨q, hq⟩; exact ⟨q + 1, by rw [mul_add, mul_one]; omega⟩
        · rintro ⟨q, hq⟩
          have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun hq0 => by subst hq0; simp at hq; omega
          exact ⟨q - 1, by
            have : s * (q - 1) + s = s * q := by
              rw [Nat.mul_sub_left_distrib, mul_one]
              exact Nat.sub_add_cancel (by nlinarith)
            omega⟩
      by_cases hd : s ∣ n
      · rw [if_pos hd, if_pos (hdvd_iff.mpr hd)]
        have hdiv : n / s = (n - s) / s + 1 := by
          obtain ⟨q, rfl⟩ := hd
          have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun hq0 => hn0 (by simp [hq0])
          have hsub : s * q - s = s * (q - 1) := by
            rw [Nat.mul_sub_left_distrib, mul_one]
          rw [hsub, Nat.mul_div_cancel_left _ hs, Nat.mul_div_cancel_left _ hs]
          omega
        rw [hdiv, pow_succ', sub_self]
      · rw [if_neg hd, if_neg (mt hdvd_iff.mp hd), mul_zero, sub_zero]
    · rw [if_neg hsn, mul_zero, sub_zero]
      have hnd : ¬ s ∣ n := fun h => hsn (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h)
      rw [if_neg hnd]

private lemma geomPow_one_eq_map (s : ℕ) :
    geomPow 1 s = PowerSeries.map (Nat.castRingHom ℂ) (geomPowNat s) := by
  ext n
  rw [PowerSeries.coeff_map]
  simp [geomPow, geomPowNat]

private lemma coeff_geomPowNat_pow_ge_one {s q k : ℕ} (hq : 1 ≤ q) (hd : s ∣ k) :
    1 ≤ PowerSeries.coeff k ((geomPowNat s) ^ q) := by
  induction q with
  | zero => omega
  | succ q ih =>
    cases q with
    | zero =>
      simp [geomPowNat, hd]
    | succ q' =>
      rw [pow_succ, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
          PowerSeries.coeff i (geomPowNat s ^ (q' + 1)) * PowerSeries.coeff j (geomPowNat s))]
      have hterm : PowerSeries.coeff k (geomPowNat s ^ (q' + 1)) *
            PowerSeries.coeff (k - k) (geomPowNat s) ≤
          ∑ i ∈ Finset.range (k + 1),
            PowerSeries.coeff i (geomPowNat s ^ (q' + 1)) *
            PowerSeries.coeff (k - i) (geomPowNat s) :=
        Finset.single_le_sum (f := fun i : ℕ =>
            PowerSeries.coeff i (geomPowNat s ^ (q' + 1)) *
            PowerSeries.coeff (k - i) (geomPowNat s))
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self k))
      have h0 : PowerSeries.coeff (k - k) (geomPowNat s) = 1 := by simp [geomPowNat]
      have hih : 1 ≤ PowerSeries.coeff k (geomPowNat s ^ (q' + 1)) := ih (by omega)
      rw [h0, mul_one] at hterm
      exact hih.trans hterm

private lemma poly_prod_one_sub_subgroup (H : Subgroup ℂˣ) [Fintype H] :
    ∏ u : H, (1 - Polynomial.C ((u : ℂˣ) : ℂ) * Polynomial.X) =
      1 - Polynomial.X ^ (Fintype.card H) := by
  classical
  let d : ℕ := Fintype.card H
  have hd_pos : 0 < d := Fintype.card_pos_iff.mpr ⟨1⟩
  -- Step 1: ∏ u : H, (X - C u) = X ^ d - 1
  have hprod_monic : (∏ u : H, (Polynomial.X - Polynomial.C ((u : ℂˣ) : ℂ))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun u _ => Polynomial.monic_X_sub_C _
  have hXd_monic : (Polynomial.X ^ d - 1 : Polynomial ℂ).Monic := by
    have h1 : (1 : Polynomial ℂ).degree < (Polynomial.X ^ d : Polynomial ℂ).degree := by
      rw [Polynomial.degree_one, Polynomial.degree_X_pow]
      exact_mod_cast hd_pos
    exact (Polynomial.monic_X_pow d).sub_of_left h1
  have hprod_deg : (∏ u : H, (Polynomial.X - Polynomial.C ((u : ℂˣ) : ℂ))).natDegree = d := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun u _ => Polynomial.monic_X_sub_C _)]
    simp [d]
  have hXd_deg : (Polynomial.X ^ d - 1 : Polynomial ℂ).natDegree = d := by
    have h1 : (1 : Polynomial ℂ).degree < (Polynomial.X ^ d : Polynomial ℂ).degree := by
      rw [Polynomial.degree_one, Polynomial.degree_X_pow]
      exact_mod_cast hd_pos
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow d
    · rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]; exact hd_pos
  have hdvd : (∏ u : H, (Polynomial.X - Polynomial.C ((u : ℂˣ) : ℂ))) ∣ (Polynomial.X ^ d - 1) := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro u _ v _ huv
      have hne : ((u : ℂˣ) : ℂ) ≠ ((v : ℂˣ) : ℂ) := by
        intro heq; apply huv; exact Subtype.ext (Units.ext heq)
      have hsub_ne : ((v : ℂˣ) : ℂ) - ((u : ℂˣ) : ℂ) ≠ 0 := sub_ne_zero.mpr hne.symm
      refine ⟨Polynomial.C (((v : ℂˣ) : ℂ) - ((u : ℂˣ) : ℂ))⁻¹,
        -Polynomial.C (((v : ℂˣ) : ℂ) - ((u : ℂˣ) : ℂ))⁻¹, ?_⟩
      have : Polynomial.C (((v : ℂˣ) : ℂ) - ((u : ℂˣ) : ℂ))⁻¹ *
            ((Polynomial.X - Polynomial.C ((u : ℂˣ) : ℂ)) -
             (Polynomial.X - Polynomial.C ((v : ℂˣ) : ℂ))) = 1 := by
        have hdiff : (Polynomial.X - Polynomial.C ((u : ℂˣ) : ℂ)) -
            (Polynomial.X - Polynomial.C ((v : ℂˣ) : ℂ)) =
            Polynomial.C (((v : ℂˣ) : ℂ) - ((u : ℂˣ) : ℂ)) := by
          rw [map_sub]; ring
        rw [hdiff, ← map_mul, inv_mul_cancel₀ hsub_ne, map_one]
      linear_combination this
    · intro u _
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      have hu : u ^ d = 1 := pow_card_eq_one
      have huc : ((u : ℂˣ) : ℂ) ^ d = 1 := by
        have h1 : ((u ^ d : H) : ℂˣ) = 1 := by rw [hu]; rfl
        have h2 : (((u : ℂˣ) ^ d : ℂˣ) : ℂ) = 1 := by
          rw [← Subgroup.coe_pow, h1]; rfl
        simpa using h2
      rw [huc, sub_self]
  have hXsub : ∏ u : H, (Polynomial.X - Polynomial.C ((u : ℂˣ) : ℂ)) = Polynomial.X ^ d - 1 :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hprod_monic hXd_monic hdvd
      (by rw [hprod_deg, hXd_deg])).symm
  -- Step 2: Evaluate at X = 0 to get ∏ u : H, (-u) = -1
  have hprod_neg : ∏ u : H, (-((u : ℂˣ) : ℂ)) = -1 := by
    have hev := congrArg (Polynomial.eval 0) hXsub
    rw [Polynomial.eval_prod] at hev
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub,
      Polynomial.eval_pow, zero_pow hd_pos.ne', Polynomial.eval_one] at hev
    exact hev
  -- Step 3: Reindex u ↦ u⁻¹ and factor out (-u⁻¹)
  have hreidx : ∏ u : H, (1 - Polynomial.C ((u : ℂˣ) : ℂ) * Polynomial.X) =
      ∏ u : H, (1 - Polynomial.C (((u⁻¹ : H) : ℂˣ) : ℂ) * Polynomial.X) :=
    (Equiv.prod_comp (Equiv.inv H) (fun u : H => 1 - Polynomial.C ((u : ℂˣ) : ℂ) * Polynomial.X)).symm
  rw [hreidx]
  have hfac : ∀ u : H, 1 - Polynomial.C (((u⁻¹ : H) : ℂˣ) : ℂ) * Polynomial.X =
      Polynomial.C (-(((u⁻¹ : H) : ℂˣ) : ℂ)) * (Polynomial.X - Polynomial.C ((u : ℂˣ) : ℂ)) := by
    intro u
    have hmul : (((u⁻¹ : H) : ℂˣ) : ℂ) * ((u : ℂˣ) : ℂ) = 1 := by
      have h1 : ((u⁻¹ : H) : ℂˣ) * (u : ℂˣ) = 1 := by
        rw [← Subgroup.coe_mul, inv_mul_cancel, Subgroup.coe_one]
      have h2 := congrArg Units.val h1
      simp only [Units.val_mul, Units.val_one] at h2
      exact h2
    calc 1 - Polynomial.C (((u⁻¹ : H) : ℂˣ) : ℂ) * Polynomial.X
        = Polynomial.C ((((u⁻¹ : H) : ℂˣ) : ℂ) * ((u : ℂˣ) : ℂ)) -
            Polynomial.C (((u⁻¹ : H) : ℂˣ) : ℂ) * Polynomial.X := by rw [hmul, map_one]
      _ = Polynomial.C (-(((u⁻¹ : H) : ℂˣ) : ℂ)) * (Polynomial.X - Polynomial.C ((u : ℂˣ) : ℂ)) := by
          rw [map_mul, map_neg]; ring
  simp_rw [hfac, Finset.prod_mul_distrib, hXsub]
  have hprod_inv : ∏ u : H, Polynomial.C (-(((u⁻¹ : H) : ℂˣ) : ℂ)) = Polynomial.C (-1 : ℂ) := by
    rw [← map_prod]
    congr 1
    have h1 := Equiv.prod_comp (Equiv.inv H) (fun u : H => -((u : ℂˣ) : ℂ))
    simpa [Equiv.inv_apply] using h1.trans hprod_neg
  rw [hprod_inv, map_neg, map_one]
  ring

private lemma powerSeries_prod_geomPow {G : Type*} [CommGroup G] [Fintype G]
    (φ : G →* ℂˣ) {s : ℕ} (hs : 0 < s) :
    ∃ F : PowerSeries ℕ,
      (∏ g : G, geomPow ((φ g : ℂˣ) : ℂ) s) = PowerSeries.map (Nat.castRingHom ℂ) F ∧
      ∀ r : ℕ, 1 ≤ PowerSeries.coeff (s * r * Fintype.card G) F := by
  classical
  let H : Subgroup ℂˣ := φ.range
  let d : ℕ := Fintype.card H
  let q : ℕ := Fintype.card φ.ker
  have hd_pos : 0 < d := Fintype.card_pos_iff.mpr ⟨1⟩
  have hq_pos : 0 < q := Fintype.card_pos_iff.mpr ⟨1⟩
  let toH : G → H := fun g => ⟨φ g, ⟨g, rfl⟩⟩
  have hfiber_card : ∀ u : H, (Finset.univ.filter fun g : G => toH g = u).card = q := by
    intro ⟨y, ⟨g₀, hg₀⟩⟩
    change (Finset.univ.filter fun g : G => toH g = ⟨y, ⟨g₀, hg₀⟩⟩).card = (Finset.univ : Finset φ.ker).card
    refine Finset.card_bij (fun g hg => (⟨g₀⁻¹ * g, ?_⟩ : φ.ker)) ?_ ?_ ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      have hfg : φ g = y := congrArg Subtype.val hg
      rw [MonoidHom.mem_ker, map_mul, map_inv, hfg, hg₀, inv_mul_cancel]
    · intro g hg; exact Finset.mem_univ _
    · intro g₁ _ g₂ _ heq
      have h1 : g₀⁻¹ * g₁ = g₀⁻¹ * g₂ := congrArg Subtype.val heq
      exact mul_left_cancel h1
    · intro ⟨k, hk⟩ _
      refine ⟨g₀ * k, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply Subtype.ext
        dsimp only [toH]
        rw [map_mul, MonoidHom.mem_ker.mp hk, mul_one, hg₀]
      · apply Subtype.ext; simp
  have hcard_G : Fintype.card G = d * q := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (f := toH) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ] at h1
    rw [h1]
    simp_rw [hfiber_card]
    simp [d, q]
  -- Polynomial identity: ∏ g : G, (1 - C (φ g) * X ^ s) = (1 - X ^ (s * d)) ^ q
  have hpoly_X : ∏ g : G, (1 - Polynomial.C ((φ g : ℂˣ) : ℂ) * Polynomial.X) =
      (1 - Polynomial.X ^ d) ^ q := by
    have hfib := (Finset.prod_fiberwise_of_maps_to
      (s := Finset.univ) (t := Finset.univ) (g := toH)
      (f := fun g : G => 1 - Polynomial.C ((φ g : ℂˣ) : ℂ) * Polynomial.X)
      (fun _ _ => Finset.mem_univ _)).symm
    rw [hfib]
    have hinner : ∀ u : H,
        (∏ g ∈ Finset.univ.filter (fun g : G => toH g = u),
          (1 - Polynomial.C ((φ g : ℂˣ) : ℂ) * Polynomial.X)) =
        (1 - Polynomial.C ((u : ℂˣ) : ℂ) * Polynomial.X) ^ q := by
      intro u
      have hcongr : ∀ g ∈ Finset.univ.filter (fun g : G => toH g = u),
          1 - Polynomial.C ((φ g : ℂˣ) : ℂ) * Polynomial.X =
          1 - Polynomial.C ((u : ℂˣ) : ℂ) * Polynomial.X := by
        intro g hg
        have : φ g = (u : ℂˣ) := congrArg Subtype.val (Finset.mem_filter.mp hg).2
        rw [this]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const, hfiber_card u]
    simp_rw [hinner]
    rw [Finset.prod_pow, poly_prod_one_sub_subgroup H]
  have hpoly_Xs : ∏ g : G, (1 - Polynomial.C ((φ g : ℂˣ) : ℂ) * Polynomial.X ^ s) =
      (1 - Polynomial.X ^ (s * d)) ^ q := by
    have hev := congrArg (Polynomial.aeval (Polynomial.X ^ s : Polynomial ℂ)) hpoly_X
    simp only [map_prod, map_pow, map_sub, map_one, map_mul, Polynomial.aeval_C,
      Polynomial.aeval_X, Polynomial.algebraMap_eq] at hev
    rw [← pow_mul] at hev
    exact hev
  -- Transfer to PowerSeries ℂ
  have hps : ∏ g : G, (1 - PowerSeries.C ((φ g : ℂˣ) : ℂ) * PowerSeries.X ^ s) =
      (1 - PowerSeries.X ^ (s * d)) ^ q := by
    have h1 := congrArg Polynomial.coeToPowerSeries.ringHom hpoly_Xs
    simp only [map_prod, map_pow, map_sub, map_one, map_mul,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X] at h1
    exact h1
  -- Both `∏ g, geomPow (φ g) s` and `(geomPow 1 (s * d)) ^ q` are inverses of the same power series
  have hinvL : (∏ g : G, (1 - PowerSeries.C ((φ g : ℂˣ) : ℂ) * PowerSeries.X ^ s)) *
      (∏ g : G, geomPow ((φ g : ℂˣ) : ℂ) s) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun g _ => one_sub_mul_geomPow _ hs
  have hinvR : ((1 - PowerSeries.X ^ (s * d)) ^ q) * ((geomPow 1 (s * d)) ^ q) = 1 := by
    rw [← mul_pow]
    have h1 : (1 - PowerSeries.X ^ (s * d)) * geomPow 1 (s * d) = 1 := by
      have := one_sub_mul_geomPow (1 : ℂ) (mul_pos hs hd_pos)
      simpa using this
    rw [h1, one_pow]
  have heq : (∏ g : G, geomPow ((φ g : ℂˣ) : ℂ) s) = (geomPow 1 (s * d)) ^ q := by
    calc ∏ g : G, geomPow ((φ g : ℂˣ) : ℂ) s
        = 1 * ∏ g : G, geomPow ((φ g : ℂˣ) : ℂ) s := (one_mul _).symm
      _ = (((geomPow 1 (s * d)) ^ q) * ((1 - PowerSeries.X ^ (s * d)) ^ q)) *
            ∏ g : G, geomPow ((φ g : ℂˣ) : ℂ) s := by
          rw [mul_comm ((geomPow 1 (s * d)) ^ q), hinvR]
      _ = ((geomPow 1 (s * d)) ^ q) *
            ((∏ g : G, (1 - PowerSeries.C ((φ g : ℂˣ) : ℂ) * PowerSeries.X ^ s)) *
              ∏ g : G, geomPow ((φ g : ℂˣ) : ℂ) s) := by rw [hps, mul_assoc]
      _ = (geomPow 1 (s * d)) ^ q := by rw [hinvL, mul_one]
  refine ⟨(geomPowNat (s * d)) ^ q, ?_, ?_⟩
  · rw [heq, geomPow_one_eq_map, map_pow]
  · intro r
    refine coeff_geomPowNat_pow_ge_one hq_pos ?_
    rw [hcard_G]
    exact ⟨r * q, by ring⟩

private noncomputable def primePowSeries (p : ℕ) (hp : p.Prime) :
    ArithmeticFunction ℂ →* PowerSeries ℂ where
  toFun f := PowerSeries.mk fun k => f (p ^ k)
  map_one' := by
    ext k
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    cases k with
    | zero => simp
    | succ k' =>
      simp [hp.ne_one]
  map_mul' f g := by
    ext k
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        PowerSeries.coeff i (PowerSeries.mk fun n => f (p ^ n)) *
        PowerSeries.coeff j (PowerSeries.mk fun n => g (p ^ n)))]
    simp only [PowerSeries.coeff_mk]
    exact mul_apply_prime_pow f g hp k

private noncomputable def prodArith (m : GI) [Fintype (unitTrivSubgroup m)] :
    ArithmeticFunction ℂ :=
  ∏ χ : unitTrivSubgroup m, charArith m χ.val

private lemma prodArith_isMultiplicative (m : GI) [Fintype (unitTrivSubgroup m)] :
    (prodArith m).IsMultiplicative :=
  finset_prod_isMultiplicative Finset.univ (fun χ : unitTrivSubgroup m => charArith m χ.val)
    fun χ _ => charArith_isMultiplicative χ.prop

private lemma prime_pow_geomPow_unitTriv {m : GI} [Fintype (unitTrivSubgroup m)]
    {π : GI} (hπ : Prime π) {s : ℕ} (hs : 0 < s) :
    ∃ F : PowerSeries ℕ,
      (∏ χ : unitTrivSubgroup m, geomPow (χ.val (giMk m π)) s) =
        PowerSeries.map (Nat.castRingHom ℂ) F ∧
      (π ∣ m → F = 1) ∧
      (¬ π ∣ m → ∀ r : ℕ, 1 ≤ PowerSeries.coeff (s * r * Fintype.card (unitTrivSubgroup m)) F) := by
  by_cases hdvd : π ∣ m
  · have hnu : ¬ IsUnit (giMk m π) := by
      rw [giMk_isUnit_iff]; exact (not_isCoprime_iff_dvd_of_prime hπ).mpr hdvd
    have hzero : ∀ χ : unitTrivSubgroup m, χ.val (giMk m π) = 0 :=
      fun χ => MulChar.map_nonunit χ.val hnu
    have hgeom0 : geomPow 0 s = 1 := by
      ext k
      simp only [geomPow, PowerSeries.coeff_mk, PowerSeries.coeff_one]
      cases k with
      | zero => simp
      | succ k' =>
        rw [if_neg (Nat.succ_ne_zero k')]
        by_cases hd : s ∣ k' + 1
        · rw [if_pos hd]
          have hq : 0 < (k' + 1) / s := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos k') hd) hs
          rw [zero_pow hq.ne']
        · rw [if_neg hd]
    refine ⟨1, ?_, fun _ => rfl, fun h => absurd hdvd h⟩
    simp_rw [hzero, hgeom0]
    simp
  · have hu : IsUnit (giMk m π) := by
      rw [giMk_isUnit_iff]
      by_contra hnc
      exact hdvd ((not_isCoprime_iff_dvd_of_prime hπ).mp hnc)
    let φ : unitTrivSubgroup m →* ℂˣ :=
      { toFun := fun χ => Units.mk0 (χ.val (giMk m π)) (hu.map χ.val.toMonoidHom).ne_zero
        map_one' := by ext; simp [MulChar.one_apply hu]
        map_mul' := fun χ₁ χ₂ => by ext; simp }
    obtain ⟨F, hF_eq, hF_ge⟩ := powerSeries_prod_geomPow φ hs
    refine ⟨F, ?_, fun h => absurd h hdvd, fun _ => hF_ge⟩
    simpa [φ] using hF_eq

private lemma prodArith_isNat_and_ge {m : GI} [Fintype (unitTrivSubgroup m)] :
    ∀ n : ℕ, ∃ b : ℕ, prodArith m n = (b : ℂ) ∧
      ∀ k : ℕ, n = k ^ Fintype.card (unitTrivSubgroup m) →
        (charArith m 1 k).re ≤ (b : ℝ) := by
  classical
  -- First prove both properties simultaneously:
  -- (A) ∀ n, ∃ b : ℕ, prodArith m n = b
  -- (B) ∀ k, (charArith m 1 k).re ≤ (prodArith m (k ^ h)).re
  set h : ℕ := Fintype.card (unitTrivSubgroup m)
  have hh_pos : 0 < h := Fintype.card_pos_iff.mpr ⟨1⟩
  have hprime_pow : ∀ p : ℕ, p.Prime →
      (∀ k : ℕ, ∃ b : ℕ, prodArith m (p ^ k) = (b : ℂ)) ∧
      (∀ k : ℕ, (charArith m 1 (p ^ k)).re ≤ (prodArith m (p ^ (k * h))).re) := by
    intro p hp
    have hps_prod : primePowSeries p hp (prodArith m) =
        ∏ χ : unitTrivSubgroup m, primePowSeries p hp (charArith m χ.val) := by
      dsimp only [prodArith]; exact map_prod (primePowSeries p hp) _ _
    have hcoeff_prod : ∀ k : ℕ, prodArith m (p ^ k) =
        PowerSeries.coeff k (∏ χ : unitTrivSubgroup m, primePowSeries p hp (charArith m χ.val)) := by
      intro k
      have := congrArg (PowerSeries.coeff k) hps_prod
      simpa [primePowSeries] using this
    rcases Nat.Prime.eq_two_or_odd hp with rfl | hodd
    · -- p = 2
      have hser : ∀ χ : unitTrivSubgroup m,
          primePowSeries 2 hp (charArith m χ.val) = geomPow (χ.val (giMk m ⟨1, 1⟩)) 1 := by
        intro χ; ext k
        simp [primePowSeries, geomPow, charArith_apply_two_pow χ.prop]
      obtain ⟨F, hF_eq, hF_dvd, hF_ndvd⟩ := prime_pow_geomPow_unitTriv (m := m) prime_one_add_I Nat.one_pos
      have hps_F : (∏ χ : unitTrivSubgroup m, primePowSeries 2 hp (charArith m χ.val)) =
          PowerSeries.map (Nat.castRingHom ℂ) F := by
        simp_rw [hser]; exact hF_eq
      refine ⟨fun k => ⟨PowerSeries.coeff k F, by rw [hcoeff_prod, hps_F, PowerSeries.coeff_map]; rfl⟩,
        fun k => ?_⟩
      rw [hcoeff_prod, hps_F, PowerSeries.coeff_map]
      simp only [eq_natCast, natCast_re]
      rw [charArith_apply_two_pow (one_mem _)]
      by_cases hd : (⟨1, 1⟩ : GI) ∣ m
      · have hnu : ¬ IsUnit (giMk m ⟨1, 1⟩) := by
          rw [giMk_isUnit_iff]; exact (not_isCoprime_iff_dvd_of_prime prime_one_add_I).mpr hd
        rw [MulChar.map_nonunit _ hnu, hF_dvd hd]
        cases k with
        | zero => simp
        | succ k' =>
          simp only [zero_pow (Nat.succ_ne_zero k'), zero_re]
          exact Nat.cast_nonneg _
      · have hu : IsUnit (giMk m ⟨1, 1⟩) := by
          rw [giMk_isUnit_iff]; by_contra hnc
          exact hd ((not_isCoprime_iff_dvd_of_prime prime_one_add_I).mp hnc)
        rw [MulChar.one_apply hu]
        have hle := hF_ndvd hd k
        rw [one_mul] at hle
        simpa using (Nat.cast_le (α := ℝ)).mpr hle
    · have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hmod4 with h1 | h3
      · -- p % 4 = 1
        obtain ⟨π₁, π₂, hq₁, hq₂, hp₁, hp₂, hne, hn₁, hn₂, hprod⟩ :=
          exists_split_primes_of_mod_four_eq_one hp h1
        have hser : ∀ χ : unitTrivSubgroup m,
            primePowSeries p hp (charArith m χ.val) =
              geomPow (χ.val (giMk m π₁)) 1 * geomPow (χ.val (giMk m π₂)) 1 := by
          intro χ; ext k
          rw [primePowSeries, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk,
            PowerSeries.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
              PowerSeries.coeff i (geomPow (χ.val (giMk m π₁)) 1) *
              PowerSeries.coeff j (geomPow (χ.val (giMk m π₂)) 1))]
          simp only [geomPow, PowerSeries.coeff_mk, one_dvd, ↓reduceIte, Nat.div_one]
          exact charArith_apply_prime_mod_one_pow χ.prop hp hq₁ hq₂ hp₁ hp₂ hne hn₁ hn₂ hprod k
        obtain ⟨F₁, hF₁_eq, hF₁_dvd, hF₁_ndvd⟩ := prime_pow_geomPow_unitTriv (m := m) hp₁ Nat.one_pos
        obtain ⟨F₂, hF₂_eq, hF₂_dvd, hF₂_ndvd⟩ := prime_pow_geomPow_unitTriv (m := m) hp₂ Nat.one_pos
        have hF₁_ge : ∀ r : ℕ, (if π₁ ∣ m then (if r = 0 then 1 else 0) else 1) ≤
            PowerSeries.coeff (r * h) F₁ := fun r => by
          by_cases hd : π₁ ∣ m
          · rw [if_pos hd, hF₁_dvd hd]; cases r <;> simp
          · rw [if_neg hd]; simpa [one_mul] using hF₁_ndvd hd r
        have hF₂_ge : ∀ r : ℕ, (if π₂ ∣ m then (if r = 0 then 1 else 0) else 1) ≤
            PowerSeries.coeff (r * h) F₂ := fun r => by
          by_cases hd : π₂ ∣ m
          · rw [if_pos hd, hF₂_dvd hd]; cases r <;> simp
          · rw [if_neg hd]; simpa [one_mul] using hF₂_ndvd hd r
        have hps_F : (∏ χ : unitTrivSubgroup m, primePowSeries p hp (charArith m χ.val)) =
            PowerSeries.map (Nat.castRingHom ℂ) (F₁ * F₂) := by
          simp_rw [hser]
          rw [Finset.prod_mul_distrib, hF₁_eq, hF₂_eq, map_mul]
        refine ⟨fun k => ⟨PowerSeries.coeff k (F₁ * F₂),
            by rw [hcoeff_prod, hps_F, PowerSeries.coeff_map]; rfl⟩,
          fun k => ?_⟩
        rw [hcoeff_prod, hps_F, PowerSeries.coeff_map]
        simp only [eq_natCast, natCast_re]
        rw [charArith_apply_prime_mod_one_pow (one_mem _) hp hq₁ hq₂ hp₁ hp₂ hne hn₁ hn₂ hprod k]
        have hsum_re : (∑ j ∈ Finset.range (k + 1),
            (1 : MulChar (giMod m) ℂ) (giMk m π₁) ^ j *
            (1 : MulChar (giMod m) ℂ) (giMk m π₂) ^ (k - j)).re =
            ((∑ j ∈ Finset.range (k + 1),
              (if π₁ ∣ m then (if j = 0 then 1 else 0) else 1) *
              (if π₂ ∣ m then (if k - j = 0 then 1 else 0) else 1) : ℕ) : ℝ) := by
          rw [re_sum, Nat.cast_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have h1c : ((1 : MulChar (giMod m) ℂ) (giMk m π₁)) ^ j =
              (((if π₁ ∣ m then (if j = 0 then (1 : ℕ) else 0) else 1 : ℕ) : ℂ)) := by
            by_cases hd : π₁ ∣ m
            · have hnu : ¬ IsUnit (giMk m π₁) := by
                rw [giMk_isUnit_iff]; exact (not_isCoprime_iff_dvd_of_prime hp₁).mpr hd
              rw [if_pos hd, MulChar.map_nonunit _ hnu]
              cases j with
              | zero => simp
              | succ j' => simp [zero_pow (Nat.succ_ne_zero j')]
            · have hu : IsUnit (giMk m π₁) := by
                rw [giMk_isUnit_iff]; by_contra hnc
                exact hd ((not_isCoprime_iff_dvd_of_prime hp₁).mp hnc)
              rw [if_neg hd, MulChar.one_apply hu]; simp
          have h2c : ((1 : MulChar (giMod m) ℂ) (giMk m π₂)) ^ (k - j) =
              (((if π₂ ∣ m then (if k - j = 0 then (1 : ℕ) else 0) else 1 : ℕ) : ℂ)) := by
            by_cases hd : π₂ ∣ m
            · have hnu : ¬ IsUnit (giMk m π₂) := by
                rw [giMk_isUnit_iff]; exact (not_isCoprime_iff_dvd_of_prime hp₂).mpr hd
              rw [if_pos hd, MulChar.map_nonunit _ hnu]
              cases (k - j) with
              | zero => simp
              | succ j' => simp [zero_pow (Nat.succ_ne_zero j')]
            · have hu : IsUnit (giMk m π₂) := by
                rw [giMk_isUnit_iff]; by_contra hnc
                exact hd ((not_isCoprime_iff_dvd_of_prime hp₂).mp hnc)
              rw [if_neg hd, MulChar.one_apply hu]; simp
          rw [h1c, h2c, ← Nat.cast_mul, natCast_re, Nat.cast_mul]
        rw [hsum_re]
        exact_mod_cast (by
          rw [PowerSeries.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j => PowerSeries.coeff i F₁ * PowerSeries.coeff j F₂)]
          have himg_sub : (Finset.range (k + 1)).image (fun j => j * h) ⊆
              Finset.range (k * h + 1) := by
            intro t ht
            rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
            rw [Finset.mem_range] at hj ⊢
            nlinarith
          have hinj : Set.InjOn (fun j => j * h) (Finset.range (k + 1) : Set ℕ) :=
            fun j₁ _ j₂ _ heq => Nat.eq_of_mul_eq_mul_right hh_pos heq
          calc ∑ j ∈ Finset.range (k + 1),
                  (if π₁ ∣ m then (if j = 0 then 1 else 0) else 1) *
                  (if π₂ ∣ m then (if k - j = 0 then 1 else 0) else 1)
              ≤ ∑ j ∈ Finset.range (k + 1),
                  PowerSeries.coeff (j * h) F₁ * PowerSeries.coeff ((k - j) * h) F₂ := by
                refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul (hF₁_ge j) (hF₂_ge (k - j))
            _ = ∑ j ∈ Finset.range (k + 1),
                  PowerSeries.coeff (j * h) F₁ * PowerSeries.coeff (k * h - j * h) F₂ := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Nat.sub_mul]
            _ = ∑ t ∈ (Finset.range (k + 1)).image (fun j => j * h),
                  PowerSeries.coeff t F₁ * PowerSeries.coeff (k * h - t) F₂ := by
                rw [Finset.sum_image (by intro i hi j hj heq; exact hinj hi hj heq)]
            _ ≤ ∑ t ∈ Finset.range (k * h + 1),
                  PowerSeries.coeff t F₁ * PowerSeries.coeff (k * h - t) F₂ :=
                Finset.sum_le_sum_of_subset himg_sub :
          (∑ j ∈ Finset.range (k + 1),
            (if π₁ ∣ m then (if j = 0 then 1 else 0) else 1) *
            (if π₂ ∣ m then (if k - j = 0 then 1 else 0) else 1)) ≤
            PowerSeries.coeff (k * h) (F₁ * F₂))
      · -- p % 4 = 3
        have hp_gi : Prime (p : GI) := by
          have hm2 : (p : GI) ∈ QNorm (p ^ 2) := by
            rw [QNorm_prime_mod_three hp h3 2, if_pos (by decide : Even 2)]
            simp
          rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
          refine ⟨?_, ?_⟩
          · intro hu; have := normNat_eq_one_iff.mpr hu; rw [normNat_natCast] at this
            nlinarith [hp.two_le]
          · intro a b hab
            have hnm : normNat a * normNat b = p ^ 2 := by
              rw [← normNat_mul, ← hab, normNat_natCast]
            have ha_dvd : normNat a ∣ p ^ 2 := ⟨normNat b, hnm.symm⟩
            rw [Nat.dvd_prime_pow hp] at ha_dvd
            obtain ⟨r, hr2, hna⟩ := ha_dvd
            have hr012 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
            rcases hr012 with rfl | rfl | rfl
            · left; exact normNat_eq_one_iff.mp (by simpa using hna)
            · exfalso
              have ha0 : a ≠ 0 := normNat_pos_iff.mp (by rw [hna]; exact pow_pos hp.pos 1)
              have hmem : toQ a ∈ QNorm p := mem_QNorm_iff.mpr ⟨toQ_inQ ha0, by rw [normNat_toQ, hna, pow_one]⟩
              rw [show p = p ^ 1 from (pow_one p).symm, QNorm_prime_mod_three hp h3 1,
                if_neg (by decide : ¬ Even 1)] at hmem
              exact Finset.notMem_empty _ hmem
            · right
              have hnb : normNat b = 1 := by
                have hp2 : 0 < p ^ 2 := pow_pos hp.pos 2
                rw [hna] at hnm; nlinarith
              exact normNat_eq_one_iff.mp hnb
        have hser : ∀ χ : unitTrivSubgroup m,
            primePowSeries p hp (charArith m χ.val) = geomPow (χ.val (giMk m (p : GI))) 2 := by
          intro χ; ext k
          simp only [primePowSeries, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk,
            geomPow, charArith_apply_prime_mod_three_pow hp h3, even_iff_two_dvd]
        obtain ⟨F, hF_eq, hF_dvd, hF_ndvd⟩ := prime_pow_geomPow_unitTriv (m := m) hp_gi (by decide : 0 < 2)
        have hps_F : (∏ χ : unitTrivSubgroup m, primePowSeries p hp (charArith m χ.val)) =
            PowerSeries.map (Nat.castRingHom ℂ) F := by
          simp_rw [hser]; exact hF_eq
        refine ⟨fun k => ⟨PowerSeries.coeff k F, by rw [hcoeff_prod, hps_F, PowerSeries.coeff_map]; rfl⟩,
          fun k => ?_⟩
        rw [hcoeff_prod, hps_F, PowerSeries.coeff_map]
        simp only [eq_natCast, natCast_re]
        rw [charArith_apply_prime_mod_three_pow hp h3]
        by_cases hev : Even k
        · obtain ⟨r, hr⟩ := hev
          have hkr : k = 2 * r := by omega
          rw [if_pos ⟨r, hr⟩]
          have hdiv2 : k / 2 = r := by omega
          rw [hdiv2, hkr]
          by_cases hd : (p : GI) ∣ m
          · have hnu : ¬ IsUnit (giMk m (p : GI)) := by
              rw [giMk_isUnit_iff]; exact (not_isCoprime_iff_dvd_of_prime hp_gi).mpr hd
            rw [MulChar.map_nonunit _ hnu, hF_dvd hd]
            cases r with
            | zero => simp
            | succ r' =>
              simp only [zero_pow (Nat.succ_ne_zero r'), zero_re]
              exact Nat.cast_nonneg _
          · have hu : IsUnit (giMk m (p : GI)) := by
              rw [giMk_isUnit_iff]; by_contra hnc
              exact hd ((not_isCoprime_iff_dvd_of_prime hp_gi).mp hnc)
            rw [MulChar.one_apply hu]
            simpa using (Nat.cast_le (α := ℝ)).mpr (hF_ndvd hd r)
        · rw [if_neg hev, zero_re]
          exact Nat.cast_nonneg _
  -- Extend (A) to all n : ℕ by multiplicativity
  have hisNat : ∀ n : ℕ, ∃ b : ℕ, prodArith m n = (b : ℂ) := by
    intro n
    induction n using Nat.recOnPosPrimePosCoprime with
    | zero => exact ⟨0, by simp⟩
    | one => exact ⟨1, by simp [(prodArith_isMultiplicative m).1]⟩
    | prime_pow p k hp _ => exact (hprime_pow p hp).1 k
    | coprime a b _ _ hcop iha ihb =>
      obtain ⟨ba, hba⟩ := iha
      obtain ⟨bb, hbb⟩ := ihb
      refine ⟨ba * bb, ?_⟩
      rw [(prodArith_isMultiplicative m).2 hcop, hba, hbb, Nat.cast_mul]
  -- Extend (B) to all k : ℕ by multiplicativity
  have hchar1_nonneg : ∀ k : ℕ, 0 ≤ (charArith m 1 k).re := by
    intro k
    change 0 ≤ (∑ z ∈ QNorm k, (1 : MulChar (giMod m) ℂ) (giMk m z)).re
    rw [re_sum]
    refine Finset.sum_nonneg fun z _ => ?_
    by_cases hu : IsUnit (giMk m z)
    · rw [MulChar.one_apply hu]; norm_num
    · rw [MulChar.map_nonunit _ hu]; norm_num
  have hchar1_real : ∀ k : ℕ, charArith m 1 k = ((charArith m 1 k).re : ℂ) := by
    intro k
    change ∑ z ∈ QNorm k, (1 : MulChar (giMod m) ℂ) (giMk m z) =
      ((∑ z ∈ QNorm k, (1 : MulChar (giMod m) ℂ) (giMk m z)).re : ℂ)
    rw [re_sum, ofReal_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hu : IsUnit (giMk m z)
    · rw [MulChar.one_apply hu]; simp
    · rw [MulChar.map_nonunit _ hu]; simp
  have hprod_real : ∀ n : ℕ, prodArith m n = ((prodArith m n).re : ℂ) := fun n => by
    obtain ⟨b, hb⟩ := hisNat n; rw [hb]; simp
  have hge : ∀ k : ℕ, (charArith m 1 k).re ≤ (prodArith m (k ^ h)).re := by
    intro k
    induction k using Nat.recOnPosPrimePosCoprime with
    | zero =>
      rw [zero_pow hh_pos.ne']
      simp
    | one =>
      rw [one_pow, (charArith_isMultiplicative (m := m) (one_mem _)).1,
        (prodArith_isMultiplicative m).1]
    | prime_pow p e hp _ =>
      rw [← pow_mul]
      exact (hprime_pow p hp).2 e
    | coprime a b _ _ hcop iha ihb =>
      rw [mul_pow]
      have hcop_h : Nat.Coprime (a ^ h) (b ^ h) := hcop.pow h h
      have h1 : (charArith m 1 (a * b)).re = (charArith m 1 a).re * (charArith m 1 b).re := by
        conv_lhs => rw [(charArith_isMultiplicative (m := m) (one_mem _)).2 hcop,
          hchar1_real a, hchar1_real b, ← ofReal_mul, ofReal_re]
      have h2 : (prodArith m (a ^ h * b ^ h)).re =
          (prodArith m (a ^ h)).re * (prodArith m (b ^ h)).re := by
        conv_lhs => rw [(prodArith_isMultiplicative m).2 hcop_h,
          hprod_real (a ^ h), hprod_real (b ^ h), ← ofReal_mul, ofReal_re]
      rw [h1, h2]
      exact mul_le_mul iha ihb (hchar1_nonneg b)
        (le_trans (hchar1_nonneg a) iha)
  intro n
  obtain ⟨b, hb⟩ := hisNat n
  refine ⟨b, hb, fun k hk => ?_⟩
  subst hk
  have h1 := hge k
  rwa [hb, natCast_re] at h1

private lemma not_bddAbove_sum_charArith_one_div {m : GI} (hm : m ≠ 0) :
    ∀ B : ℝ, ∃ N₀ : ℕ, B < ∑ n ∈ Finset.Icc 1 N₀, (charArith m 1 n).re * (n : ℝ)⁻¹ := by
  classical
  intro B
  let M : ℕ := normNat m
  have hM_pos : 0 < M := normNat_pos_iff.mpr hm
  have hMR_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hMdvd : m ∣ (M : GI) := by
    rw [← mul_star_eq_normNat m]; exact dvd_mul_right m (star m)
  -- Harmonic partial sums are unbounded
  have hharm : ∃ A : ℕ, 5 * (M : ℝ) ^ 2 * max B 0 < ∑ u ∈ Finset.Icc 1 A, (u : ℝ)⁻¹ := by
    by_contra h
    push Not at h
    have hsum : Summable (fun u : ℕ => (u : ℝ)⁻¹) := by
      refine summable_of_sum_range_le (c := 5 * (M : ℝ) ^ 2 * max B 0) (fun _ => by positivity) fun N => ?_
      cases N with
      | zero => simp; positivity
      | succ N' =>
        have hsub : ∑ u ∈ Finset.range (N' + 1), (u : ℝ)⁻¹ = ∑ u ∈ Finset.Icc 1 N', (u : ℝ)⁻¹ := by
          rw [Finset.sum_range_succ']
          simp only [Nat.cast_zero, inv_zero, add_zero]
          refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
          · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
          · intro _ _ _ _ heq; omega
          · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
          · intro _ _; rfl
        rw [hsub]
        exact h N'
    exact Real.not_summable_natCast_inv hsum
  obtain ⟨A, hA⟩ := hharm
  let N₀ : ℕ := 5 * M ^ 2 * A ^ 2
  refine ⟨N₀, ?_⟩
  -- Construct Gaussian integers z(u, v) = ⟨1 + M * u, M * v⟩ for 1 ≤ v ≤ u ≤ A
  let zf : ℕ × ℕ → GI := fun uv => ⟨1 + (M : ℤ) * uv.1, (M : ℤ) * uv.2⟩
  let S : Finset (ℕ × ℕ) := (Finset.Icc 1 A).sigma (fun u => Finset.Icc 1 u) |>.map
    ⟨fun x => (x.1, x.2), fun a b hab => by cases a; cases b; simp_all⟩
  have hzf_inQ : ∀ p ∈ S, InQ (zf p) := by
    intro ⟨u, v⟩ hp
    simp only [S, Finset.mem_map, Finset.mem_sigma, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨u', v'⟩, ⟨⟨hu1, _⟩, ⟨hv1, _⟩⟩, heq⟩
    have hu : 1 ≤ u := by cases heq; exact hu1
    have hv : 1 ≤ v := by cases heq; exact hv1
    constructor
    · dsimp only [zf]; positivity
    · dsimp only [zf]; positivity
  have hzf_unit : ∀ p : ℕ × ℕ, IsUnit (giMk m (zf p)) := by
    intro ⟨u, v⟩
    have h1 : giMk m (zf (u, v)) = 1 := by
      rw [← map_one (giMk m), giMk_eq_iff]
      refine hMdvd.trans ⟨⟨u, v⟩, ?_⟩
      ext <;> simp [zf]
    rw [h1]; exact isUnit_one
  have hzf_norm_pos : ∀ p ∈ S, 1 ≤ normNat (zf p) := by
    intro p hp
    have hne : zf p ≠ 0 := fun h => by
      have := (hzf_inQ p hp).1; rw [h] at this; simp at this
    exact normNat_pos_iff.mpr hne
  have hzf_norm_le : ∀ p ∈ S, normNat (zf p) ≤ 5 * M ^ 2 * p.1 ^ 2 := by
    intro ⟨u, v⟩ hp
    simp only [S, Finset.mem_map, Finset.mem_sigma, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨u', v'⟩, ⟨⟨hu1, _⟩, ⟨hv1, hvu⟩⟩, heq⟩
    have hu : 1 ≤ u := by cases heq; exact hu1
    have hv : v ≤ u := by cases heq; exact hvu
    have heqZ : (normNat (zf (u, v)) : ℤ) = (1 + (M : ℤ) * u) ^ 2 + ((M : ℤ) * v) ^ 2 :=
      normNat_eq (zf (u, v))
    have h1 : (1 : ℤ) ≤ (M : ℤ) * u := by nlinarith
    have h2 : (1 + (M : ℤ) * u) ^ 2 ≤ (2 * (M : ℤ) * u) ^ 2 := by nlinarith
    have h3 : ((M : ℤ) * v) ^ 2 ≤ ((M : ℤ) * u) ^ 2 := by
      exact_mod_cast Nat.pow_le_pow_left (Nat.mul_le_mul_left M hv) 2
    have hZ : (normNat (zf (u, v)) : ℤ) ≤ (5 * M ^ 2 * u ^ 2 : ℕ) := by
      push_cast; linarith [heqZ, h2, h3]
    exact_mod_cast hZ
  have hzf_norm_L : ∀ p ∈ S, normNat (zf p) ≤ N₀ := by
    intro ⟨u, v⟩ hp
    have hle := hzf_norm_le (u, v) hp
    simp only [S, Finset.mem_map, Finset.mem_sigma, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨u', v'⟩, ⟨⟨_, huA⟩, _⟩, heq⟩
    have hu : u ≤ A := by cases heq; exact huA
    calc normNat (zf (u, v)) ≤ 5 * M ^ 2 * u ^ 2 := hle
      _ ≤ 5 * M ^ 2 * A ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 2)
  have hzf_inj : Set.InjOn zf (S : Set (ℕ × ℕ)) := by
    intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq
    have hre : 1 + (M : ℤ) * u₁ = 1 + (M : ℤ) * u₂ := congrArg Zsqrtd.re heq
    have him : (M : ℤ) * v₁ = (M : ℤ) * v₂ := congrArg Zsqrtd.im heq
    have hM0 : (M : ℤ) ≠ 0 := by omega
    have hu : (u₁ : ℤ) = (u₂ : ℤ) := mul_left_cancel₀ hM0 (by linarith)
    have hv : (v₁ : ℤ) = (v₂ : ℤ) := mul_left_cancel₀ hM0 him
    exact Prod.ext (by exact_mod_cast hu) (by exact_mod_cast hv)
  -- Express ∑ n ∈ Icc 1 N₀, (charArith m 1 n).re * n⁻¹ as a sum over all z ∈ ⋃ QNorm n
  let allZ : Finset GI := (Finset.Icc 1 N₀).biUnion QNorm
  have hallZ_disj : Set.PairwiseDisjoint (Finset.Icc 1 N₀ : Set ℕ) QNorm := by
    intro n₁ _ n₂ _ hne
    change Disjoint (QNorm n₁) (QNorm n₂)
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    exact hne (((mem_QNorm_iff.mp hz1).2).symm.trans (mem_QNorm_iff.mp hz2).2)
  have hsum_allZ : ∑ n ∈ Finset.Icc 1 N₀, (charArith m 1 n).re * (n : ℝ)⁻¹ =
      ∑ z ∈ allZ, (if IsUnit (giMk m z) then (1 : ℝ) else 0) * (normNat z : ℝ)⁻¹ := by
    rw [Finset.sum_biUnion hallZ_disj]
    refine Finset.sum_congr rfl fun n _ => ?_
    change (∑ z ∈ QNorm n, (1 : MulChar (giMod m) ℂ) (giMk m z)).re * (n : ℝ)⁻¹ = _
    rw [re_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [(mem_QNorm_iff.mp hz).2]
    by_cases hu : IsUnit (giMk m z)
    · rw [if_pos hu, MulChar.one_apply hu, one_re]
    · rw [if_neg hu, MulChar.map_nonunit _ hu, zero_re]
  have himg_sub : S.image zf ⊆ allZ := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    rw [Finset.mem_biUnion]
    exact ⟨normNat (zf p), Finset.mem_Icc.mpr ⟨hzf_norm_pos p hp, hzf_norm_L p hp⟩,
      mem_QNorm_iff.mpr ⟨hzf_inQ p hp, rfl⟩⟩
  have hlower : (5 * (M : ℝ) ^ 2)⁻¹ * ∑ u ∈ Finset.Icc 1 A, (u : ℝ)⁻¹ ≤
      ∑ n ∈ Finset.Icc 1 N₀, (charArith m 1 n).re * (n : ℝ)⁻¹ := by
    rw [hsum_allZ]
    calc (5 * (M : ℝ) ^ 2)⁻¹ * ∑ u ∈ Finset.Icc 1 A, (u : ℝ)⁻¹
        = ∑ u ∈ Finset.Icc 1 A, ∑ _v ∈ Finset.Icc 1 u, (5 * (M : ℝ) ^ 2 * (u : ℝ) ^ 2)⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u hu => ?_
          rw [Finset.mem_Icc] at hu
          have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [Finset.sum_const, Nat.card_Icc, show u + 1 - 1 = u by omega, nsmul_eq_mul]
          field_simp [hu_pos.ne', hMR_pos.ne']
      _ = ∑ p ∈ S, (5 * (M : ℝ) ^ 2 * (p.1 : ℝ) ^ 2)⁻¹ := by
          dsimp only [S]
          rw [Finset.sum_map, Finset.sum_sigma]
          rfl
      _ ≤ ∑ p ∈ S, (normNat (zf p) : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun p hp => ?_
          refine inv_anti₀ (Nat.cast_pos.mpr (hzf_norm_pos p hp)) ?_
          exact_mod_cast hzf_norm_le p hp
      _ = ∑ z ∈ S.image zf, (if IsUnit (giMk m z) then (1 : ℝ) else 0) * (normNat z : ℝ)⁻¹ := by
          rw [Finset.sum_image (by intro a ha b hb heq; exact hzf_inj ha hb heq)]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [if_pos (hzf_unit p), one_mul]
      _ ≤ ∑ z ∈ allZ, (if IsUnit (giMk m z) then (1 : ℝ) else 0) * (normNat z : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun z _ _ => by positivity
  have hB_lt : B < (5 * (M : ℝ) ^ 2)⁻¹ * ∑ u ∈ Finset.Icc 1 A, (u : ℝ)⁻¹ := by
    have hpos5 : (0 : ℝ) < 5 * (M : ℝ) ^ 2 := by positivity
    calc B ≤ max B 0 := le_max_left _ _
      _ = (5 * (M : ℝ) ^ 2)⁻¹ * (5 * (M : ℝ) ^ 2 * max B 0) := by
          field_simp [hpos5.ne']
      _ < (5 * (M : ℝ) ^ 2)⁻¹ * ∑ u ∈ Finset.Icc 1 A, (u : ℝ)⁻¹ :=
          mul_lt_mul_of_pos_left hA (inv_pos.mpr hpos5)
  exact lt_of_lt_of_le hB_lt hlower

private lemma L_ext_nonprin_apply_one_ne_zero {m : GI} (hm : m ≠ 0) [Fintype (giMod m)]
    {χ₁ : MulChar (giMod m) ℂ} (hχ₁_mem : χ₁ ∈ unitTrivSubgroup m) (hχ₁_ne : χ₁ ≠ 1) :
    L_ext_nonprin m χ₁ 1 ≠ 0 := by
  classical
  let _ : Fintype (unitTrivSubgroup m) := Fintype.ofFinite _
  intro hzero
  set h : ℕ := Fintype.card (unitTrivSubgroup m)
  have hh_pos : 0 < h := Fintype.card_pos_iff.mpr ⟨1⟩
  let χ0 : unitTrivSubgroup m := ⟨1, one_mem _⟩
  let χ1 : unitTrivSubgroup m := ⟨χ₁, hχ₁_mem⟩
  have hχ1_ne_0 : χ1 ≠ χ0 := fun heq => hχ₁_ne (congrArg Subtype.val heq)
  -- Analytic continuation of LSeries ⇑(prodArith m) to {s | 0 < s.re}
  let F_ext : ℂ → ℂ := fun s =>
    G_one m s * dslope (L_ext_nonprin m χ₁) 1 s *
      ∏ χ ∈ (Finset.univ.erase χ0).erase χ1, L_ext_nonprin m χ.val s
  have hU_open : IsOpen {s : ℂ | 0 < s.re} := continuous_re.isOpen_preimage _ isOpen_Ioi
  have h1_mem_U : (1 : ℂ) ∈ {s : ℂ | 0 < s.re} := by simp
  have hF_diff : DifferentiableOn ℂ F_ext {s : ℂ | 0 < s.re} := by
    have h1 : DifferentiableOn ℂ (G_one m) {s : ℂ | 0 < s.re} :=
      (G_one_differentiable hm).differentiableOn
    have h2 : DifferentiableOn ℂ (dslope (L_ext_nonprin m χ₁) 1) {s : ℂ | 0 < s.re} :=
      (Complex.differentiableOn_dslope (hU_open.mem_nhds h1_mem_U)).mpr
        (L_ext_nonprin_differentiableOn hm χ₁)
    have h3 : DifferentiableOn ℂ
        (fun s => ∏ χ ∈ (Finset.univ.erase χ0).erase χ1, L_ext_nonprin m χ.val s)
        {s : ℂ | 0 < s.re} :=
      DifferentiableOn.fun_finsetProd fun (χ : unitTrivSubgroup m) _ =>
        L_ext_nonprin_differentiableOn hm χ.val
    exact (h1.mul h2).mul h3
  have hF_eq : Set.EqOn F_ext (LSeries ⇑(prodArith m)) {s : ℂ | 1 < s.re} := by
    intro s hs
    have hs1 : 1 < s.re := hs
    have hs_ne1 : s ≠ 1 := fun h => by rw [h] at hs1; simp at hs1
    obtain ⟨_, hLprod⟩ := LSeries_finset_prod (Finset.univ : Finset (unitTrivSubgroup m))
      (fun χ => charArith m χ.val) s (fun χ _ => LSeriesSummable_charArith χ.val hs1)
    change F_ext s = LSeries ⇑(prodArith m) s
    rw [prodArith, hLprod]
    have hG : G_one m s = (s - 1) * L_ext_one m s := Function.update_of_ne hs_ne1 _ _
    have hdsl : dslope (L_ext_nonprin m χ₁) 1 s = (s - 1)⁻¹ * L_ext_nonprin m χ₁ s := by
      rw [dslope_of_ne _ hs_ne1, slope_def_field, hzero, sub_zero, div_eq_inv_mul]
    have hrest : (∏ χ ∈ (Finset.univ.erase χ0).erase χ1, L_ext_nonprin m χ.val s) =
        ∏ χ ∈ (Finset.univ.erase χ0).erase χ1, LSeries ⇑(charArith m χ.val) s := by
      refine Finset.prod_congr rfl fun χ hχ => ?_
      have hne0 : χ ≠ χ0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hχ).2).1
      have hne1 : χ.val ≠ 1 := fun h => hne0 (Subtype.ext h)
      exact L_ext_nonprin_eq_LSeries hm χ.prop hne1 hs1
    dsimp only [F_ext]
    rw [hG, hdsl, hrest, L_ext_one_eq_LSeries hm hs1,
      L_ext_nonprin_eq_LSeries hm hχ₁_mem hχ₁_ne hs1]
    have hcancel : (s - 1) * LSeries ⇑(charArith m 1) s * ((s - 1)⁻¹ * LSeries ⇑(charArith m χ₁) s) =
        LSeries ⇑(charArith m 1) s * LSeries ⇑(charArith m χ₁) s := by
      have hs0 : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne1
      field_simp [hs0]
    rw [hcancel]
    have hsplit1 := (Finset.mul_prod_erase Finset.univ
      (fun χ : unitTrivSubgroup m => LSeries ⇑(charArith m χ.val) s) (Finset.mem_univ χ0)).symm
    have hsplit2 := (Finset.mul_prod_erase (Finset.univ.erase χ0)
      (fun χ : unitTrivSubgroup m => LSeries ⇑(charArith m χ.val) s)
      (Finset.mem_erase.mpr ⟨hχ1_ne_0, Finset.mem_univ χ1⟩)).symm
    rw [hsplit1, hsplit2, mul_assoc]
  have habs_le : LSeries.abscissaOfAbsConv ⇑(prodArith m) ≤ 1 := by
    refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx => ?_
    exact (LSeries_finset_prod (Finset.univ : Finset (unitTrivSubgroup m))
      (fun χ => charArith m χ.val) (x : ℂ)
      (fun χ _ => LSeriesSummable_charArith χ.val (by simpa using hx))).1
  -- Taylor series of F_ext around c = 2 evaluated at y = 1 / h
  let y : ℝ := (h : ℝ)⁻¹
  have hy_pos : 0 < y := inv_pos.mpr (Nat.cast_pos.mpr hh_pos)
  have hy_le1 : y ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hh_pos)
  have hball_sub : Metric.ball (2 : ℂ) (2 - y / 2) ⊆ {s : ℂ | 0 < s.re} := by
    intro s hs
    rw [Metric.mem_ball, Complex.dist_eq] at hs
    have hre : 2 - s.re ≤ ‖s - 2‖ := by
      calc 2 - s.re = (2 - s).re := by simp
        _ ≤ |(2 - s).re| := le_abs_self _
        _ ≤ ‖2 - s‖ := Complex.abs_re_le_norm _
        _ = ‖s - 2‖ := norm_sub_rev _ _
    change 0 < s.re
    linarith
  have hy_mem_ball : (y : ℂ) ∈ Metric.ball (2 : ℂ) (2 - y / 2) := by
    rw [Metric.mem_ball, Complex.dist_eq]
    have : ‖(y : ℂ) - 2‖ = 2 - y := by
      rw [show (y : ℂ) - 2 = ((y - 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      ring
    rw [this]; linarith
  have htaylor := Complex.hasSum_taylorSeries_on_ball (hF_diff.mono hball_sub) hy_mem_ball
  -- Compute each Taylor term via LSeries_iteratedDeriv at s = 2
  have h2_gt : LSeries.abscissaOfAbsConv ⇑(prodArith m) < (2 : ℂ).re := by
    refine lt_of_le_of_lt habs_le ?_
    norm_cast
  have h1_open : IsOpen {s : ℂ | 1 < s.re} := continuous_re.isOpen_preimage _ isOpen_Ioi
  have h2_mem : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by simp
  have hderiv_eq : ∀ k : ℕ, iteratedDeriv k F_ext 2 =
      (-1) ^ k * LSeries (LSeries.logMul^[k] ⇑(prodArith m)) 2 := fun k => by
    rw [hF_eq.iteratedDeriv_of_isOpen h1_open k h2_mem, LSeries_iteratedDeriv k h2_gt]
  have hlogMul_apply : ∀ (k n : ℕ),
      (LSeries.logMul^[k] ⇑(prodArith m)) n = ((Real.log n) ^ k : ℂ) * prodArith m n := by
    intro k
    induction k with
    | zero => intro n; simp
    | succ k ih =>
      intro n
      rw [Function.iterate_succ_apply', LSeries.logMul, ih n]
      simp only [pow_succ', mul_assoc, Complex.natCast_log]
  have hprod_nn : ∀ n : ℕ, 0 ≤ (prodArith m n).re := fun n => by
    obtain ⟨b, hb, _⟩ := prodArith_isNat_and_ge (m := m) n
    rw [hb, natCast_re]; exact Nat.cast_nonneg b
  have hprod_real : ∀ n : ℕ, prodArith m n = ((prodArith m n).re : ℂ) := fun n => by
    obtain ⟨b, hb, _⟩ := prodArith_isNat_and_ge (m := m) n
    rw [hb]; simp
  let term_re : ℕ → ℕ → ℝ := fun k n =>
    if n = 0 then 0 else (prodArith m n).re * (Real.log n) ^ k * (n : ℝ) ^ (-2 : ℝ)
  have hterm_re_nn : ∀ k n : ℕ, 0 ≤ term_re k n := fun k n => by
    dsimp only [term_re]
    split_ifs with hn
    · exact le_rfl
    · have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
      have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      exact mul_nonneg (mul_nonneg (hprod_nn n) (pow_nonneg hlog_nn k)) (Real.rpow_nonneg hpos.le _)
  have hterm_re_eq : ∀ k n : ℕ,
      (LSeries.term (LSeries.logMul^[k] ⇑(prodArith m)) 2 n).re = term_re k n := fun k n => by
    dsimp only [term_re]
    by_cases hn : n = 0
    · simp [LSeries.term, hn]
    · simp only [LSeries.term, hn, ↓reduceIte, hlogMul_apply]
      have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hc2 : (n : ℂ) ^ (2 : ℂ) = (((n : ℝ) ^ (2 : ℝ) : ℝ) : ℂ) := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_natCast,
          ← Complex.ofReal_cpow hpos.le]
      conv_lhs =>
        rw [hprod_real n, hc2, ← ofReal_pow, ← ofReal_mul, ← ofReal_div, ofReal_re]
      rw [div_eq_mul_inv, ← Real.rpow_neg hpos.le]
      ring
  have hterm_summable : ∀ k : ℕ, Summable (term_re k) := fun k => by
    have hLsum : LSeriesSummable (LSeries.logMul^[k] ⇑(prodArith m)) 2 :=
      LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using h2_gt)
    exact (Complex.reCLM.summable hLsum).congr (hterm_re_eq k)
  let T : ℕ → ℝ := fun k => (k.factorial : ℝ)⁻¹ * (2 - y) ^ k * ∑' n : ℕ, term_re k n
  have hT_nn : ∀ k : ℕ, 0 ≤ T k := fun k =>
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (pow_nonneg (by linarith) k))
      (tsum_nonneg (hterm_re_nn k))
  have hT_hasSum : HasSum T (F_ext (y : ℂ)).re := by
    have hre := Complex.reCLM.hasSum htaylor
    refine hre.congr_fun fun k => ?_
    symm
    change ((k.factorial : ℂ)⁻¹ • ((y : ℂ) - 2) ^ k • iteratedDeriv k F_ext 2).re = T k
    rw [hderiv_eq k, smul_eq_mul, smul_eq_mul]
    have hsub : ((y : ℂ) - 2) ^ k = (-1) ^ k * ((2 - y : ℝ) : ℂ) ^ k := by
      have : (y : ℂ) - 2 = (-1 : ℂ) * ((2 - y : ℝ) : ℂ) := by push_cast; ring
      rw [this, mul_pow]
    have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    have hsimp : (k.factorial : ℂ)⁻¹ * (((y : ℂ) - 2) ^ k * ((-1) ^ k *
          LSeries (LSeries.logMul^[k] ⇑(prodArith m)) 2)) =
        (((k.factorial : ℝ)⁻¹ * (2 - y) ^ k : ℝ) : ℂ) *
          LSeries (LSeries.logMul^[k] ⇑(prodArith m)) 2 := by
      rw [hsub]
      push_cast
      calc (k.factorial : ℂ)⁻¹ * ((-1) ^ k * (2 - ↑y) ^ k * ((-1) ^ k *
              LSeries (LSeries.logMul^[k] ⇑(prodArith m)) 2))
          = (k.factorial : ℂ)⁻¹ * (2 - ↑y) ^ k * ((-1) ^ k * (-1) ^ k) *
              LSeries (LSeries.logMul^[k] ⇑(prodArith m)) 2 := by ring
        _ = (k.factorial : ℂ)⁻¹ * (2 - ↑y) ^ k *
              LSeries (LSeries.logMul^[k] ⇑(prodArith m)) 2 := by rw [hsign, mul_one]
    rw [hsimp, Complex.re_ofReal_mul]
    dsimp only [T]
    congr 1
    have hLsum : LSeriesSummable (LSeries.logMul^[k] ⇑(prodArith m)) 2 :=
      LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using h2_gt)
    rw [LSeries, Complex.re_tsum hLsum]
    exact tsum_congr (hterm_re_eq k)
  -- Finite truncation swap + K → ∞ gives uniform upper bound on partial sums at s = y
  have hpartial_le : ∀ N : ℕ,
      ∑ n ∈ Finset.Icc 1 N, (prodArith m n).re * (n : ℝ) ^ (-y) ≤ (F_ext (y : ℂ)).re := by
    intro N
    have hK_le : ∀ K : ℕ,
        ∑ n ∈ Finset.Icc 1 N, (prodArith m n).re * (n : ℝ) ^ (-2 : ℝ) *
          (∑ k ∈ Finset.range K, ((2 - y) * Real.log (n : ℝ)) ^ k / (k.factorial : ℝ)) ≤
        (F_ext (y : ℂ)).re := by
      intro K
      calc ∑ n ∈ Finset.Icc 1 N, (prodArith m n).re * (n : ℝ) ^ (-2 : ℝ) *
              (∑ k ∈ Finset.range K, ((2 - y) * Real.log (n : ℝ)) ^ k / (k.factorial : ℝ))
          = ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.range K,
              (k.factorial : ℝ)⁻¹ * (2 - y) ^ k * term_re k n := by
            refine Finset.sum_congr rfl fun n hn => ?_
            have hn0 : n ≠ 0 := by rw [Finset.mem_Icc] at hn; omega
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [term_re, hn0, ↓reduceIte, mul_pow]
            ring
        _ = ∑ k ∈ Finset.range K, (k.factorial : ℝ)⁻¹ * (2 - y) ^ k *
              ∑ n ∈ Finset.Icc 1 N, term_re k n := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ k ∈ Finset.range K, T k := by
            refine Finset.sum_le_sum fun k _ => ?_
            refine mul_le_mul_of_nonneg_left
              ((hterm_summable k).sum_le_tsum (Finset.Icc 1 N) fun n _ => hterm_re_nn k n)
              (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (pow_nonneg (by linarith) k))
        _ ≤ ∑' k : ℕ, T k := hT_hasSum.summable.sum_le_tsum (Finset.range K) fun k _ => hT_nn k
        _ = (F_ext (y : ℂ)).re := hT_hasSum.tsum_eq
    have htend : Tendsto (fun K : ℕ =>
          ∑ n ∈ Finset.Icc 1 N, (prodArith m n).re * (n : ℝ) ^ (-2 : ℝ) *
            (∑ k ∈ Finset.range K, ((2 - y) * Real.log (n : ℝ)) ^ k / (k.factorial : ℝ)))
        atTop (𝓝 (∑ n ∈ Finset.Icc 1 N, (prodArith m n).re * (n : ℝ) ^ (-y))) := by
      refine tendsto_finsetSum _ fun n hn => ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by rw [Finset.mem_Icc] at hn; omega)
      have hexp : Tendsto (fun K : ℕ =>
            ∑ k ∈ Finset.range K, ((2 - y) * Real.log (n : ℝ)) ^ k / (k.factorial : ℝ))
          atTop (𝓝 (Real.exp ((2 - y) * Real.log (n : ℝ)))) :=
        (Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp ((2 - y) * Real.log (n : ℝ))).tendsto_sum_nat
      have hrpow : (n : ℝ) ^ (-2 : ℝ) * Real.exp ((2 - y) * Real.log (n : ℝ)) = (n : ℝ) ^ (-y) := by
        rw [mul_comm (2 - y), ← Real.rpow_def_of_pos hn_pos, ← Real.rpow_add hn_pos]
        congr 1; ring
      have hmul := hexp.const_mul ((prodArith m n).re * (n : ℝ) ^ (-2 : ℝ))
      rwa [mul_assoc, hrpow] at hmul
    exact le_of_tendsto htend (Eventually.of_forall hK_le)
  -- Contradict harmonic divergence of ∑ (charArith m 1 k).re * k⁻¹
  obtain ⟨N₀, hN₀⟩ := not_bddAbove_sum_charArith_one_div hm (F_ext (y : ℂ)).re
  have hle_L : ∑ k ∈ Finset.Icc 1 N₀, (charArith m 1 k).re * (k : ℝ)⁻¹ ≤ (F_ext (y : ℂ)).re := by
    have himg_sub : (Finset.Icc 1 N₀).image (fun k => k ^ h) ⊆ Finset.Icc 1 (N₀ ^ h) := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
      rw [Finset.mem_Icc] at hk ⊢
      exact ⟨one_le_pow₀ hk.1, Nat.pow_le_pow_left hk.2 h⟩
    have hinj : Set.InjOn (fun k : ℕ => k ^ h) (Finset.Icc 1 N₀ : Set ℕ) :=
      fun k₁ _ k₂ _ heq => Nat.pow_left_injective hh_pos.ne' heq
    calc ∑ k ∈ Finset.Icc 1 N₀, (charArith m 1 k).re * (k : ℝ)⁻¹
        ≤ ∑ k ∈ Finset.Icc 1 N₀, (prodArith m (k ^ h)).re * ((k ^ h : ℕ) : ℝ) ^ (-y) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by rw [Finset.mem_Icc] at hk; omega)
          have hpow_eq : ((k ^ h : ℕ) : ℝ) ^ (-y) = (k : ℝ)⁻¹ := by
            rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]
            have hhy : (h : ℝ) * (-y) = -1 := by
              dsimp only [y]
              have hhR : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh_pos.ne'
              field_simp [hhR]
            rw [hhy, Real.rpow_neg_one]
          rw [hpow_eq]
          obtain ⟨b, hb, hge⟩ := prodArith_isNat_and_ge (m := m) (k ^ h)
          have hbk : (charArith m 1 k).re ≤ (prodArith m (k ^ h)).re := by
            rw [hb, natCast_re]; exact hge k rfl
          exact mul_le_mul_of_nonneg_right hbk (inv_nonneg.mpr hk_pos.le)
      _ = ∑ n ∈ (Finset.Icc 1 N₀).image (fun k => k ^ h), (prodArith m n).re * (n : ℝ) ^ (-y) := by
          rw [Finset.sum_image (by intro a ha b hb heq; exact hinj ha hb heq)]
      _ ≤ ∑ n ∈ Finset.Icc 1 (N₀ ^ h), (prodArith m n).re * (n : ℝ) ^ (-y) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun n _ _ =>
            mul_nonneg (hprod_nn n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      _ ≤ (F_ext (y : ℂ)).re := hpartial_le (N₀ ^ h)
  linarith

/-! ### Module 6: Euler product logarithm, divergence, and infinitude -/

private noncomputable def qPrimesAbove (p : Nat.Primes) : Finset GI :=
  open Classical in (QNorm p.val ∪ QNorm (p.val ^ 2)).filter Prime

private lemma mem_qPrimesAbove_iff {p : Nat.Primes} {π : GI} :
    π ∈ qPrimesAbove p ↔ InQ π ∧ Prime π ∧ (normNat π = p.val ∨ normNat π = p.val ^ 2) := by
  classical
  simp only [qPrimesAbove, Finset.mem_filter, Finset.mem_union, mem_QNorm_iff]
  tauto

private lemma qPrimesAbove_two : qPrimesAbove (⟨2, Nat.prime_two⟩ : Nat.Primes) = {⟨1, 1⟩} := by
  ext π
  have hmem := @mem_qPrimesAbove_iff (⟨2, Nat.prime_two⟩ : Nat.Primes) π
  rw [hmem, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, hπ, h2 | h4⟩
    · have hm : π ∈ QNorm (2 ^ 1) := mem_QNorm_iff.mpr ⟨hq, by simpa using h2⟩
      rw [QNorm_prime_two 1, Finset.mem_singleton] at hm
      simpa [toQ_eq_of_inQ (show InQ (⟨1, 1⟩ : GI) by constructor <;> norm_num)] using hm
    · exfalso
      have hm : π ∈ QNorm (2 ^ 2) := mem_QNorm_iff.mpr ⟨hq, by simpa using h4⟩
      rw [QNorm_prime_two 2, Finset.mem_singleton] at hm
      have hass : Associated π (⟨1, 1⟩ ^ 2) := by
        rw [hm]; exact toQ_associated _
      have hp2 : Prime ((⟨1, 1⟩ : GI) ^ 2) := hass.prime hπ
      rw [sq] at hp2
      rcases hp2.irreducible.isUnit_or_isUnit rfl with hu | hu <;>
        exact prime_one_add_I.not_isUnit hu
  · rintro rfl
    exact ⟨⟨by norm_num, by norm_num⟩, prime_one_add_I, Or.inl (by decide)⟩

private lemma qPrimesAbove_mod_three {p : Nat.Primes} (h3 : p.val % 4 = 3) :
    qPrimesAbove p = {(p.val : GI)} := by
  ext π
  rw [mem_qPrimesAbove_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, _, h1 | h2⟩
    · exfalso
      have hm : π ∈ QNorm (p.val ^ 1) := mem_QNorm_iff.mpr ⟨hq, by simpa using h1⟩
      rw [QNorm_prime_mod_three p.prop h3 1, if_neg (by decide : ¬ Even 1)] at hm
      exact Finset.notMem_empty _ hm
    · have hm : π ∈ QNorm (p.val ^ 2) := mem_QNorm_iff.mpr ⟨hq, h2⟩
      rw [QNorm_prime_mod_three p.prop h3 2, if_pos (by decide : Even 2),
        Finset.mem_singleton] at hm
      simpa using hm
  · rintro rfl
    refine ⟨⟨?_, ?_⟩, prime_natCast_of_mod_four_eq_three p.prop h3, Or.inr (normNat_natCast p.val)⟩
    · simp [p.prop.pos]
    · simp

private lemma qPrimesAbove_mod_one {p : Nat.Primes} {π₁ π₂ : GI}
    (hq₁ : InQ π₁) (hq₂ : InQ π₂) (hp₁ : Prime π₁) (hp₂ : Prime π₂) (hne : π₁ ≠ π₂)
    (hn₁ : normNat π₁ = p.val) (hn₂ : normNat π₂ = p.val)
    (hprod : (p.val : GI) = (-giI) * π₁ * π₂) :
    qPrimesAbove p = {π₁, π₂} := by
  ext π
  rw [mem_qPrimesAbove_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, hπ, h1 | h2⟩
    · have hm : π ∈ QNorm (p.val ^ 1) := mem_QNorm_iff.mpr ⟨hq, by simpa using h1⟩
      obtain ⟨himg, _⟩ := QNorm_prime_mod_one p.prop hq₁ hq₂ hp₁ hp₂ hne hn₁ hn₂ hprod 1
      rw [himg, Finset.mem_image] at hm
      rcases hm with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      have hj01 : j = 0 ∨ j = 1 := by omega
      rcases hj01 with rfl | rfl
      · right; simp [toQ_eq_of_inQ hq₂]
      · left; simp [toQ_eq_of_inQ hq₁]
    · exfalso
      obtain ⟨q, hq_prime, _, hqn | ⟨hqn2, hass⟩⟩ := exists_natPrime_of_prime hπ
      · rw [h2] at hqn
        have hp_gt1 : 1 < p.val := p.prop.one_lt
        have hnd : ¬ (p.val ^ 2).Prime := by
          intro hpr
          rw [sq] at hpr
          rcases (Nat.prime_mul_iff.mp hpr) with ⟨_, h1⟩ | ⟨h1, _⟩ <;> omega
        exact hnd (hqn ▸ hq_prime)
      · rw [h2] at hqn2
        have hpq : p.val = q := by
          have := sq_eq_sq₀ (Nat.zero_le p.val) (Nat.zero_le q)
          nlinarith
        subst hpq
        have hp_gi : Prime (p.val : GI) := hass.prime hπ
        rw [hprod] at hp_gi
        rcases hp_gi.irreducible.isUnit_or_isUnit rfl with hu1 | hu2
        · have h1 := normNat_eq_one_iff.mpr hu1
          rw [normNat_mul, show normNat (-giI) = 1 by decide, one_mul, hn₁] at h1
          exact p.prop.ne_one h1
        · exact hp₂.not_isUnit hu2
  · rintro (rfl | rfl)
    · exact ⟨hq₁, hp₁, Or.inl hn₁⟩
    · exact ⟨hq₂, hp₂, Or.inl hn₂⟩

private lemma card_qPrimesAbove_le_two (p : Nat.Primes) : (qPrimesAbove p).card ≤ 2 := by
  rcases Nat.Prime.eq_two_or_odd p.prop with hp2 | hodd
  · have hpeq : p = ⟨2, Nat.prime_two⟩ := Subtype.ext hp2
    rw [hpeq, qPrimesAbove_two]; norm_num
  · have hmod4 : p.val % 4 = 1 ∨ p.val % 4 = 3 := by omega
    rcases hmod4 with h1 | h3
    · obtain ⟨π₁, π₂, hq₁, hq₂, hp₁, hp₂, hne, hn₁, hn₂, hprod⟩ :=
        exists_split_primes_of_mod_four_eq_one p.prop h1
      rw [qPrimesAbove_mod_one hq₁ hq₂ hp₁ hp₂ hne hn₁ hn₂ hprod, Finset.card_pair hne]
    · rw [qPrimesAbove_mod_three h3]; norm_num

private lemma normNat_ge_of_mem_qPrimesAbove {p : Nat.Primes} {π : GI} (hπ : π ∈ qPrimesAbove p) :
    p.val ≤ normNat π := by
  rcases (mem_qPrimesAbove_iff.mp hπ).2.2 with h1 | h2
  · omega
  · rw [h2]; nlinarith [p.prop.two_le]

private lemma qPrimesAbove_disjoint {p q : Nat.Primes} (hne : p ≠ q) :
    Disjoint (qPrimesAbove p) (qPrimesAbove q) := by
  rw [Finset.disjoint_left]
  intro π hπp hπq
  have hp := (mem_qPrimesAbove_iff.mp hπp).2.2
  have hq := (mem_qPrimesAbove_iff.mp hπq).2.2
  have hpeq : p.val = q.val := by
    rcases hp with h1 | h1 <;> rcases hq with h2 | h2
    · exact h1.symm.trans h2
    · have : p.val ∣ q.val ^ 2 := h1 ▸ h2 ▸ dvd_rfl
      exact (Nat.prime_dvd_prime_iff_eq p.prop q.prop).mp (p.prop.dvd_of_dvd_pow this)
    · have : q.val ∣ p.val ^ 2 := h2 ▸ h1 ▸ dvd_rfl
      exact ((Nat.prime_dvd_prime_iff_eq q.prop p.prop).mp (q.prop.dvd_of_dvd_pow this)).symm
    · have : p.val ^ 2 = q.val ^ 2 := h1.symm.trans h2
      nlinarith
  exact hne (Subtype.ext hpeq)

private lemma exists_unique_prime_mem_qPrimesAbove {π : GI} (hq : InQ π) (hπ : Prime π) :
    ∃! p : Nat.Primes, π ∈ qPrimesAbove p := by
  obtain ⟨p, hp, _, hnorm⟩ := exists_natPrime_of_prime hπ
  let p' : Nat.Primes := ⟨p, hp⟩
  have hp'_mem : π ∈ qPrimesAbove p' :=
    (mem_qPrimesAbove_iff (p := p')).mpr ⟨hq, hπ, hnorm.imp id And.left⟩
  refine ⟨p', hp'_mem, ?_⟩
  intro q hq_mem
  by_contra hne
  exact Finset.disjoint_left.mp (qPrimesAbove_disjoint hne) hq_mem hp'_mem

private lemma norm_char_normNat_cpow_le_half {m : GI} [Fintype (giMod m)] (χ : MulChar (giMod m) ℂ)
    {p : Nat.Primes} {π : GI} (hπ : π ∈ qPrimesAbove p) {s : ℝ} (hs : 1 < s) :
    ‖χ (giMk m π) * (normNat π : ℂ) ^ (-(s : ℂ))‖ ≤ (p.val : ℝ) ^ (-s) ∧
    ‖χ (giMk m π) * (normNat π : ℂ) ^ (-(s : ℂ))‖ ≤ 1 / 2 := by
  have hp2 : (2 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast p.prop.two_le
  have hp_pos : (0 : ℝ) < (p.val : ℝ) := by linarith
  have hN_ge : (p.val : ℝ) ≤ (normNat π : ℝ) := by exact_mod_cast normNat_ge_of_mem_qPrimesAbove hπ
  have hN_pos : (0 : ℝ) < (normNat π : ℝ) := by linarith
  have h1 : ‖χ (giMk m π) * (normNat π : ℂ) ^ (-(s : ℂ))‖ ≤ (p.val : ℝ) ^ (-s) := by
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hN_pos]
    simp only [neg_re, ofReal_re]
    calc ‖χ (giMk m π)‖ * (normNat π : ℝ) ^ (-s)
        ≤ 1 * (normNat π : ℝ) ^ (-s) :=
          mul_le_mul_of_nonneg_right (norm_mulChar_le_one χ _) (Real.rpow_nonneg hN_pos.le _)
      _ = (normNat π : ℝ) ^ (-s) := one_mul _
      _ ≤ (p.val : ℝ) ^ (-s) := Real.rpow_le_rpow_of_nonpos hp_pos hN_ge (by linarith)
  refine ⟨h1, h1.trans ?_⟩
  calc (p.val : ℝ) ^ (-s) ≤ (2 : ℝ) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
    _ ≤ (2 : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 1 / 2 := by norm_num

private lemma geom_tsum_euler {c : ℂ} {N : ℕ} (hc : ‖c‖ ≤ 1) (hN : 2 ≤ N) {s : ℝ} (hs : 1 < s) :
    ‖c * (N : ℂ) ^ (-(s : ℂ))‖ < 1 ∧
    ∑' k : ℕ, c ^ k * ((N ^ k : ℕ) : ℂ) ^ (-(s : ℂ)) = (1 - c * (N : ℂ) ^ (-(s : ℂ)))⁻¹ := by
  have hNR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlt : ‖c * (N : ℂ) ^ (-(s : ℂ))‖ < 1 := by
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hN_pos]
    simp only [neg_re, ofReal_re]
    calc ‖c‖ * (N : ℝ) ^ (-s) ≤ 1 * (N : ℝ) ^ (-s) :=
          mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hN_pos.le _)
      _ = (N : ℝ) ^ (-s) := one_mul _
      _ ≤ (2 : ℝ) ^ (-s) := Real.rpow_le_rpow_of_nonpos (by norm_num) hNR (by linarith)
      _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ < 1 := by norm_num
  refine ⟨hlt, ?_⟩
  have hterm : ∀ k : ℕ, c ^ k * ((N ^ k : ℕ) : ℂ) ^ (-(s : ℂ)) = (c * (N : ℂ) ^ (-(s : ℂ))) ^ k := by
    intro k
    rw [mul_pow, Nat.cast_pow, show -(s : ℂ) = ((-s : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
      ← Complex.ofReal_cpow (pow_nonneg hN_pos.le k), ← Complex.ofReal_cpow hN_pos.le,
      ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le,
      ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
    simp only [mul_comm (k : ℝ) (-s)]
  simp_rw [hterm]
  exact tsum_geometric_of_norm_lt_one hlt

private lemma charArith_euler_factor {m : GI} [Fintype (giMod m)] {χ : MulChar (giMod m) ℂ}
    (hχ : χ ∈ unitTrivSubgroup m) (p : Nat.Primes) {s : ℝ} (hs : 1 < s) :
    ∑' k : ℕ, charArith m χ (p.val ^ k) * ((p.val ^ k : ℕ) : ℂ) ^ (-(s : ℂ)) =
      ∏ π ∈ qPrimesAbove p, (1 - χ (giMk m π) * (normNat π : ℂ) ^ (-(s : ℂ)))⁻¹ := by
  rcases Nat.Prime.eq_two_or_odd p.prop with hp2 | hodd
  · have hpeq : p = (⟨2, Nat.prime_two⟩ : Nat.Primes) := Subtype.ext hp2
    subst hpeq
    rw [qPrimesAbove_two, Finset.prod_singleton, show normNat ⟨1, 1⟩ = 2 by decide]
    simp_rw [charArith_apply_two_pow hχ]
    exact (geom_tsum_euler (norm_mulChar_le_one χ _) le_rfl hs).2
  · have hmod4 : p.val % 4 = 1 ∨ p.val % 4 = 3 := by omega
    rcases hmod4 with h1 | h3
    · obtain ⟨π₁, π₂, hq₁, hq₂, hp₁, hp₂, hne, hn₁, hn₂, hprod⟩ :=
        exists_split_primes_of_mod_four_eq_one p.prop h1
      rw [qPrimesAbove_mod_one hq₁ hq₂ hp₁ hp₂ hne hn₁ hn₂ hprod,
        Finset.prod_pair hne, hn₁, hn₂]
      obtain ⟨hlt₁, hts₁⟩ := geom_tsum_euler (norm_mulChar_le_one χ (giMk m π₁)) p.prop.two_le hs
      obtain ⟨hlt₂, hts₂⟩ := geom_tsum_euler (norm_mulChar_le_one χ (giMk m π₂)) p.prop.two_le hs
      let w₁ : ℂ := χ (giMk m π₁) * (p.val : ℂ) ^ (-(s : ℂ))
      let w₂ : ℂ := χ (giMk m π₂) * (p.val : ℂ) ^ (-(s : ℂ))
      have hsum₁ : Summable (fun j : ℕ => ‖w₁ ^ j‖) := by
        simp_rw [norm_pow]; exact summable_geometric_of_lt_one (norm_nonneg _) hlt₁
      have hsum₂ : Summable (fun j : ℕ => ‖w₂ ^ j‖) := by
        simp_rw [norm_pow]; exact summable_geometric_of_lt_one (norm_nonneg _) hlt₂
      have hcauchy := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsum₁ hsum₂
      rw [tsum_geometric_of_norm_lt_one hlt₁, tsum_geometric_of_norm_lt_one hlt₂] at hcauchy
      rw [hcauchy]
      refine tsum_congr fun k => ?_
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => w₁ ^ i * w₂ ^ j),
        charArith_apply_prime_mod_one_pow hχ p.prop hq₁ hq₂ hp₁ hp₂ hne hn₁ hn₂ hprod k,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hp_pos : (0 : ℝ) < (p.val : ℝ) := Nat.cast_pos.mpr p.prop.pos
      have hpow_eq : ((p.val ^ k : ℕ) : ℂ) ^ (-(s : ℂ)) =
          ((p.val : ℂ) ^ (-(s : ℂ))) ^ j * ((p.val : ℂ) ^ (-(s : ℂ))) ^ (k - j) := by
        rw [← pow_add, Nat.add_sub_of_le hjk, Nat.cast_pow,
          show -(s : ℂ) = ((-s : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
          ← Complex.ofReal_cpow (pow_nonneg hp_pos.le k), ← Complex.ofReal_cpow hp_pos.le,
          ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
          ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
        simp only [mul_comm (k : ℝ) (-s)]
      dsimp only [w₁, w₂]
      rw [hpow_eq, mul_pow, mul_pow]
      ring
    · rw [qPrimesAbove_mod_three h3, Finset.prod_singleton, normNat_natCast]
      have hge2 : 2 ≤ p.val ^ 2 := by nlinarith [p.prop.two_le]
      obtain ⟨_, hts⟩ := geom_tsum_euler (norm_mulChar_le_one χ (giMk m (p.val : GI))) hge2 hs
      rw [← hts]
      have hbij : ∑' k : ℕ, charArith m χ (p.val ^ k) * ((p.val ^ k : ℕ) : ℂ) ^ (-(s : ℂ)) =
          ∑' j : ℕ, charArith m χ (p.val ^ (2 * j)) * ((p.val ^ (2 * j) : ℕ) : ℂ) ^ (-(s : ℂ)) := by
        refine tsum_eq_tsum_of_ne_zero_bij (fun j => 2 * j.val) ?_ ?_ ?_
        · intro a b heq
          exact Subtype.ext (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) heq)
        · intro k hk
          simp only [Function.mem_support, ne_eq] at hk
          have hev : Even k := by
            by_contra hodd_k
            apply hk
            rw [charArith_apply_prime_mod_three_pow p.prop h3 k, if_neg hodd_k, zero_mul]
          obtain ⟨j, hj⟩ := hev
          have hj_eq : 2 * j = k := by omega
          refine ⟨⟨j, ?_⟩, hj_eq⟩
          simpa [Function.mem_support, hj_eq] using hk
        · intro ⟨j, _⟩; rfl
      rw [hbij]
      refine tsum_congr fun j => ?_
      rw [charArith_apply_prime_mod_three_pow p.prop h3 (2 * j), if_pos ⟨j, by omega⟩,
        Nat.mul_div_cancel_left j (by decide : 0 < 2), pow_mul]

private noncomputable def logL (m : GI) (χ : MulChar (giMod m) ℂ) (s : ℝ) : ℂ :=
  ∑' p : Nat.Primes, ∑ π ∈ qPrimesAbove p,
    -Complex.log (1 - χ (giMk m π) * (normNat π : ℂ) ^ (-(s : ℂ)))

private noncomputable def P_sum (m : GI) (χ : MulChar (giMod m) ℂ) (s : ℝ) : ℂ :=
  ∑' p : Nat.Primes, ∑ π ∈ qPrimesAbove p,
    χ (giMk m π) * (normNat π : ℂ) ^ (-(s : ℂ))

private lemma summable_primes_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun p : Nat.Primes => (p.val : ℝ) ^ (-s)) := by
  have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ s)⁻¹) := Real.summable_nat_rpow_inv.mpr hs
  refine (h1.comp_injective Subtype.val_injective).congr fun p => ?_
  exact (Real.rpow_neg (Nat.cast_nonneg p.val) s).symm

private lemma summable_logL_terms {m : GI} [Fintype (giMod m)] (χ : MulChar (giMod m) ℂ) {s : ℝ} (hs : 1 < s) :
    Summable (fun p : Nat.Primes => ∑ π ∈ qPrimesAbove p,
      -Complex.log (1 - χ (giMk m π) * (normNat π : ℂ) ^ (-(s : ℂ)))) := by
  refine Summable.of_norm_bounded ((summable_primes_rpow hs).mul_left 3) fun p => ?_
  calc ‖∑ π ∈ qPrimesAbove p, -Complex.log (1 - χ (giMk m π) * (normNat π : ℂ) ^ (-(s : ℂ)))‖
      ≤ ∑ π ∈ qPrimesAbove p, ‖-Complex.log (1 - χ (giMk m π) * (normNat π : ℂ) ^ (-(s : ℂ)))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _π ∈ qPrimesAbove p, (3 / 2 : ℝ) * (p.val : ℝ) ^ (-s) := by
        refine Finset.sum_le_sum fun π hπ => ?_
        obtain ⟨hp_le, hhalf⟩ := norm_char_normNat_cpow_le_half χ hπ hs
        rw [norm_neg, sub_eq_add_neg]
        have hlog := Complex.norm_log_one_add_half_le_self
          (z := -(χ (giMk m π) * (normNat π : ℂ) ^ (-(s : ℂ)))) (by rwa [norm_neg])
        rw [norm_neg] at hlog
        exact hlog.trans (mul_le_mul_of_nonneg_left hp_le (by norm_num))
    _ = ((qPrimesAbove p).card : ℝ) * ((3 / 2 : ℝ) * (p.val : ℝ) ^ (-s)) := by simp
    _ ≤ 2 * ((3 / 2 : ℝ) * (p.val : ℝ) ^ (-s)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_qPrimesAbove_le_two p) (by positivity)
    _ = 3 * (p.val : ℝ) ^ (-s) := by ring

private lemma summable_P_sum_terms {m : GI} [Fintype (giMod m)] (χ : MulChar (giMod m) ℂ) {s : ℝ} (hs : 1 < s) :
    Summable (fun p : Nat.Primes => ∑ π ∈ qPrimesAbove p,
      χ (giMk m π) * (normNat π : ℂ) ^ (-(s : ℂ))) := by
  refine Summable.of_norm_bounded ((summable_primes_rpow hs).mul_left 2) fun p => ?_
  calc ‖∑ π ∈ qPrimesAbove p, χ (giMk m π) * (normNat π : ℂ) ^ (-(s : ℂ))‖
      ≤ ∑ π ∈ qPrimesAbove p, ‖χ (giMk m π) * (normNat π : ℂ) ^ (-(s : ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ _π ∈ qPrimesAbove p, (p.val : ℝ) ^ (-s) :=
        Finset.sum_le_sum fun π hπ => (norm_char_normNat_cpow_le_half χ hπ hs).1
    _ = ((qPrimesAbove p).card : ℝ) * (p.val : ℝ) ^ (-s) := by simp
    _ ≤ 2 * (p.val : ℝ) ^ (-s) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_qPrimesAbove_le_two p) (by positivity)

private lemma cexp_logL_eq_LSeries {m : GI} [Fintype (giMod m)] {χ : MulChar (giMod m) ℂ}
    (hχ : χ ∈ unitTrivSubgroup m) {s : ℝ} (hs : 1 < s) :
    Complex.exp (logL m χ s) = LSeries ⇑(charArith m χ) (s : ℂ) := by
  have hlog_hasProd : HasProd (fun p : Nat.Primes =>
        ∏ π ∈ qPrimesAbove p, (1 - χ (giMk m π) * (normNat π : ℂ) ^ (-(s : ℂ)))⁻¹)
      (Complex.exp (logL m χ s)) := by
    have h1 := (summable_logL_terms χ hs).hasSum.cexp
    refine h1.congr fun t => Finset.prod_congr rfl fun p _ => ?_
    dsimp only [Function.comp_apply]
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun π hπ => ?_
    rw [Complex.exp_neg, Complex.exp_log]
    intro hzero
    have h1eq : χ (giMk m π) * (normNat π : ℂ) ^ (-(s : ℂ)) = 1 := sub_eq_zero.mp hzero |>.symm
    have hle := (norm_char_normNat_cpow_le_half χ hπ hs).2
    rw [h1eq, norm_one] at hle
    norm_num at hle
  -- Define multiplicative arithmetic function f n = charArith m χ n * n ^ (-s)
  let f : ArithmeticFunction ℂ :=
    { toFun := fun n => if n = 0 then 0 else charArith m χ n * (n : ℂ) ^ (-(s : ℂ))
      map_zero' := rfl }
  have hf_mul : f.IsMultiplicative := by
    constructor
    · simp [f, (charArith_isMultiplicative hχ).1]
    · intro a b hab
      by_cases ha0 : a = 0
      · subst ha0; simp [f]
      · by_cases hb0 : b = 0
        · subst hb0; simp [f]
        · have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
          simp only [f, ArithmeticFunction.coe_mk, ha0, hb0, hab0, ↓reduceIte,
            (charArith_isMultiplicative hχ).2 hab, Nat.cast_mul]
          rw [← Complex.ofReal_natCast a, ← Complex.ofReal_natCast b,
            Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
          ring
  have hf_eq_term : ∀ n : ℕ, f n = LSeries.term ⇑(charArith m χ) (s : ℂ) n := fun n => by
    by_cases hn : n = 0
    · simp [f, LSeries.term, hn]
    · simp only [f, ArithmeticFunction.coe_mk, LSeries.term, hn, ↓reduceIte, div_eq_mul_inv,
        Complex.cpow_neg]
  have hf_sum : Summable (fun n : ℕ => ‖f n‖) := by
    have hL := (LSeriesSummable_charArith χ (s := (s : ℂ)) (by simpa using hs)).norm
    exact hL.congr fun n => by rw [hf_eq_term]
  have heuler := hf_mul.eulerProduct_hasProd hf_sum
  have heuler_congr : HasProd (fun p : Nat.Primes =>
        ∏ π ∈ qPrimesAbove p, (1 - χ (giMk m π) * (normNat π : ℂ) ^ (-(s : ℂ)))⁻¹)
      (LSeries ⇑(charArith m χ) (s : ℂ)) := by
    have hL : ∑' n : ℕ, f n = LSeries ⇑(charArith m χ) (s : ℂ) := tsum_congr hf_eq_term
    rw [← hL]
    refine heuler.congr fun t => Finset.prod_congr rfl fun p _ => ?_
    dsimp only
    rw [← charArith_euler_factor hχ p hs]
    refine tsum_congr fun k => ?_
    simp [f, p.prop.ne_zero]
  exact hlog_hasProd.unique heuler_congr

private lemma norm_logL_sub_P_sum_le {m : GI} [Fintype (giMod m)] (χ : MulChar (giMod m) ℂ) {s : ℝ} (hs : 1 < s) :
    ‖logL m χ s - P_sum m χ s‖ ≤ ∑' p : Nat.Primes, (2 : ℝ) * (p.val : ℝ) ^ (-2 : ℝ) := by
  have hdiff : logL m χ s - P_sum m χ s =
      ∑' p : Nat.Primes, ∑ π ∈ qPrimesAbove p,
        (-Complex.log (1 - χ (giMk m π) * (normNat π : ℂ) ^ (-(s : ℂ))) -
          χ (giMk m π) * (normNat π : ℂ) ^ (-(s : ℂ))) := by
    rw [logL, P_sum, ← (summable_logL_terms χ hs).tsum_sub (summable_P_sum_terms χ hs)]
    refine tsum_congr fun p => ?_
    rw [← Finset.sum_sub_distrib]
  rw [hdiff]
  have hdom_sum : Summable (fun p : Nat.Primes => (2 : ℝ) * (p.val : ℝ) ^ (-2 : ℝ)) :=
    (summable_primes_rpow (by norm_num : (1 : ℝ) < 2)).mul_left 2
  have hpt : ∀ p : Nat.Primes,
      ‖∑ π ∈ qPrimesAbove p,
        (-Complex.log (1 - χ (giMk m π) * (normNat π : ℂ) ^ (-(s : ℂ))) -
          χ (giMk m π) * (normNat π : ℂ) ^ (-(s : ℂ)))‖ ≤
      (2 : ℝ) * (p.val : ℝ) ^ (-2 : ℝ) := by
    intro p
    calc ‖∑ π ∈ qPrimesAbove p, _‖
        ≤ ∑ π ∈ qPrimesAbove p,
            ‖-Complex.log (1 - χ (giMk m π) * (normNat π : ℂ) ^ (-(s : ℂ))) -
              χ (giMk m π) * (normNat π : ℂ) ^ (-(s : ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ _π ∈ qPrimesAbove p, (p.val : ℝ) ^ (-2 : ℝ) := by
          refine Finset.sum_le_sum fun π hπ => ?_
          set w : ℂ := χ (giMk m π) * (normNat π : ℂ) ^ (-(s : ℂ))
          obtain ⟨hp_le, hhalf⟩ := norm_char_normNat_cpow_le_half χ hπ hs
          have hrew : -Complex.log (1 - w) - w = -(Complex.log (1 + (-w)) - (-w)) := by
            rw [sub_eq_add_neg (1 : ℂ) w]; ring
          rw [hrew, norm_neg]
          have h1 := Complex.norm_log_one_add_sub_self_le (z := -w)
            (by rw [norm_neg]; linarith)
          rw [norm_neg] at h1
          have hinv : (1 - ‖w‖)⁻¹ ≤ 2 := by
            rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
          have hsq : ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2 ≤ ‖w‖ ^ 2 := by
            have := mul_le_mul_of_nonneg_left hinv (sq_nonneg ‖w‖)
            linarith
          have hp_pos : (0 : ℝ) < (p.val : ℝ) := Nat.cast_pos.mpr p.prop.pos
          have hp_ge1 : (1 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast p.prop.one_le
          have h2 : ‖w‖ ^ 2 ≤ (p.val : ℝ) ^ (-2 : ℝ) := by
            calc ‖w‖ ^ 2 ≤ ((p.val : ℝ) ^ (-s)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp_le 2
              _ = (p.val : ℝ) ^ (-2 * s) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; congr 1; ring
              _ ≤ (p.val : ℝ) ^ (-2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)
          exact h1.trans (hsq.trans h2)
      _ = ((qPrimesAbove p).card : ℝ) * (p.val : ℝ) ^ (-2 : ℝ) := by simp
      _ ≤ 2 * (p.val : ℝ) ^ (-2 : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_qPrimesAbove_le_two p) (by positivity)
  have hsum_norm : Summable (fun p : Nat.Primes =>
      ‖∑ π ∈ qPrimesAbove p,
        (-Complex.log (1 - χ (giMk m π) * (normNat π : ℂ) ^ (-(s : ℂ))) -
          χ (giMk m π) * (normNat π : ℂ) ^ (-(s : ℂ)))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hdom_sum
  exact (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum hpt hdom_sum)

private lemma continuousOn_logL {m : GI} [Fintype (giMod m)] (χ : MulChar (giMod m) ℂ) :
    ContinuousOn (logL m χ) (Set.Ioi 1) := by
  intro s₀ hs₀
  have hs₀_gt : 1 < s₀ := hs₀
  set s₁ : ℝ := (1 + s₀) / 2
  have hs₁_gt : 1 < s₁ := by dsimp only [s₁]; linarith
  have hs₁_lt : s₁ < s₀ := by dsimp only [s₁]; linarith
  have hcont_Ici : ContinuousOn (logL m χ) (Set.Ici s₁) := by
    refine continuousOn_tsum (u := fun p : Nat.Primes => (3 : ℝ) * (p.val : ℝ) ^ (-s₁))
      ?_ ((summable_primes_rpow hs₁_gt).mul_left 3) ?_
    · intro p
      refine continuousOn_finsetSum _ fun π hπ => ?_
      refine ContinuousOn.neg ?_
      intro s hs
      have hs_gt : 1 < s := lt_of_lt_of_le hs₁_gt hs
      have hslit : 1 - χ (giMk m π) * (normNat π : ℂ) ^ (-(s : ℂ)) ∈ Complex.slitPlane := by
        rw [sub_eq_add_neg]
        exact Complex.mem_slitPlane_of_norm_lt_one
          (by rw [norm_neg]; linarith [(norm_char_normNat_cpow_le_half χ hπ hs_gt).2])
      have hN_pos : (0 : ℝ) < (normNat π : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le p.prop.pos (normNat_ge_of_mem_qPrimesAbove hπ))
      have hinner : ContinuousAt (fun x : ℝ => 1 - χ (giMk m π) * (normNat π : ℂ) ^ (-(x : ℂ))) s := by
        have hcp : ContinuousAt (fun x : ℝ => (normNat π : ℂ) ^ (-(x : ℂ))) s :=
          (continuousAt_const.cpow (Complex.continuous_ofReal.continuousAt.neg)
            (Or.inl (by simpa using hN_pos)))
        exact continuousAt_const.sub (continuousAt_const.mul hcp)
      exact (ContinuousAt.comp (f := fun x : ℝ => 1 - χ (giMk m π) * (normNat π : ℂ) ^ (-(x : ℂ)))
        (g := Complex.log) (Complex.hasDerivAt_log hslit).continuousAt hinner).continuousWithinAt
    · intro p s hs
      have hs_ge : s₁ ≤ s := hs
      have hs_gt : 1 < s := lt_of_lt_of_le hs₁_gt hs_ge
      have hp_ge1 : (1 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast p.prop.one_le
      calc ‖∑ π ∈ qPrimesAbove p, -Complex.log (1 - χ (giMk m π) * (normNat π : ℂ) ^ (-(s : ℂ)))‖
          ≤ ∑ π ∈ qPrimesAbove p, ‖-Complex.log (1 - χ (giMk m π) * (normNat π : ℂ) ^ (-(s : ℂ)))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _π ∈ qPrimesAbove p, (3 / 2 : ℝ) * (p.val : ℝ) ^ (-s₁) := by
            refine Finset.sum_le_sum fun π hπ => ?_
            obtain ⟨hp_le, hhalf⟩ := norm_char_normNat_cpow_le_half χ hπ hs_gt
            rw [norm_neg, sub_eq_add_neg]
            have hlog := Complex.norm_log_one_add_half_le_self
              (z := -(χ (giMk m π) * (normNat π : ℂ) ^ (-(s : ℂ)))) (by rwa [norm_neg])
            rw [norm_neg] at hlog
            have hp_mono : (p.val : ℝ) ^ (-s) ≤ (p.val : ℝ) ^ (-s₁) :=
              Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)
            exact hlog.trans (mul_le_mul_of_nonneg_left (hp_le.trans hp_mono) (by norm_num))
        _ = ((qPrimesAbove p).card : ℝ) * ((3 / 2 : ℝ) * (p.val : ℝ) ^ (-s₁)) := by simp
        _ ≤ 2 * ((3 / 2 : ℝ) * (p.val : ℝ) ^ (-s₁)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast card_qPrimesAbove_le_two p) (by positivity)
        _ = 3 * (p.val : ℝ) ^ (-s₁) := by ring
  exact (hcont_Ici.continuousAt (Ici_mem_nhds hs₁_lt)).continuousWithinAt

private lemma continuousOn_Ioo_int_const {a b : ℝ} {h : ℝ → ℝ}
    (hc : ContinuousOn h (Set.Ioo a b)) (hint : ∀ x ∈ Set.Ioo a b, ∃ k : ℤ, h x = k) :
    ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b, h x = h y := by
  intro x hx y hy
  obtain ⟨k₀, hk₀⟩ := hint x hx
  let U : Set ℝ := {t : ℝ | (k₀ : ℝ) - 1 / 2 < h t ∧ h t < (k₀ : ℝ) + 1 / 2}
  let V : Set ℝ := {t : ℝ | h t < (k₀ : ℝ) - 1 / 2 ∨ (k₀ : ℝ) + 1 / 2 < h t}
  -- Express U ∩ Ioo a b and V ∩ Ioo a b via open sets in ℝ using ContinuousOn
  have hU_open : IsOpen (Set.Ioo a b ∩ U) := by
    rw [isOpen_iff_mem_nhds]
    intro t ⟨ht_ioo, ht_U⟩
    have hcont_t : ContinuousAt h t := hc.continuousAt (isOpen_Ioo.mem_nhds ht_ioo)
    have h1 : {s : ℝ | (k₀ : ℝ) - 1 / 2 < h s} ∈ 𝓝 t :=
      hcont_t.preimage_mem_nhds (isOpen_Ioi.mem_nhds ht_U.1)
    have h2 : {s : ℝ | h s < (k₀ : ℝ) + 1 / 2} ∈ 𝓝 t :=
      hcont_t.preimage_mem_nhds (isOpen_Iio.mem_nhds ht_U.2)
    exact Filter.inter_mem (isOpen_Ioo.mem_nhds ht_ioo) (Filter.inter_mem h1 h2)
  have hV_open : IsOpen (Set.Ioo a b ∩ V) := by
    rw [isOpen_iff_mem_nhds]
    intro t ⟨ht_ioo, ht_V⟩
    have hcont_t : ContinuousAt h t := hc.continuousAt (isOpen_Ioo.mem_nhds ht_ioo)
    have hUV : V ∈ 𝓝 t := by
      rcases ht_V with hlt | hgt
      · filter_upwards [hcont_t.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt)] with s hs
        exact Or.inl hs
      · filter_upwards [hcont_t.preimage_mem_nhds (isOpen_Ioi.mem_nhds hgt)] with s hs
        exact Or.inr hs
    exact Filter.inter_mem (isOpen_Ioo.mem_nhds ht_ioo) hUV
  have hcov : Set.Ioo a b ⊆ (Set.Ioo a b ∩ U) ∪ (Set.Ioo a b ∩ V) := by
    intro t ht
    obtain ⟨k, hk⟩ := hint t ht
    by_cases hkeq : k = k₀
    · left; refine ⟨ht, ?_, ?_⟩ <;> (rw [hk, hkeq]; linarith)
    · right
      refine ⟨ht, ?_⟩
      rcases lt_or_gt_of_ne hkeq with hlt | hgt
      · left; rw [hk]
        have hle : (k : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
        linarith
      · right; rw [hk]
        have hle : (k₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
        linarith
  have hdisj : Disjoint (Set.Ioo a b ∩ U) (Set.Ioo a b ∩ V) := by
    rw [Set.disjoint_left]
    rintro t ⟨_, htU⟩ ⟨_, htV⟩
    rcases htV with hlt | hgt <;> linarith [htU.1, htU.2]
  have hx_mem : x ∈ Set.Ioo a b ∩ U := ⟨hx, by rw [hk₀]; linarith, by rw [hk₀]; linarith⟩
  have hsubU : Set.Ioo a b ⊆ Set.Ioo a b ∩ U := by
    rcases (isPreconnected_Ioo (a := a) (b := b)).subset_or_subset hU_open hV_open hdisj hcov with h1 | h2
    · exact h1
    · exfalso
      exact Set.disjoint_left.mp hdisj hx_mem (h2 hx)
  have hyU : y ∈ U := (hsubU hy).2
  obtain ⟨k₁, hk₁⟩ := hint y hy
  have hk_eq : k₁ = k₀ := by
    have hlt1 : (k₀ : ℝ) - 1 < (k₁ : ℝ) := by linarith [hyU.1, hk₁]
    have hlt2 : (k₁ : ℝ) < (k₀ : ℝ) + 1 := by linarith [hyU.2, hk₁]
    have h1 : k₀ - 1 < k₁ := by exact_mod_cast hlt1
    have h2 : k₁ < k₀ + 1 := by exact_mod_cast hlt2
    omega
  rw [hk₀, hk₁, hk_eq]

private lemma bdd_P_sum_nonprin {m : GI} (hm : m ≠ 0) [Fintype (giMod m)]
    {χ : MulChar (giMod m) ℂ} (hχ_mem : χ ∈ unitTrivSubgroup m) (hχ_ne : χ ≠ 1) :
    ∃ eps > 0, ∃ C : ℝ, ∀ s ∈ Set.Ioo (1 : ℝ) (1 + eps), ‖P_sum m χ s‖ ≤ C := by
  let w₀ : ℂ := L_ext_nonprin m χ 1
  have hw₀ : w₀ ≠ 0 := L_ext_nonprin_apply_one_ne_zero hm hχ_mem hχ_ne
  have hL_cont : ContinuousAt (fun x : ℝ => L_ext_nonprin m χ (x : ℂ)) 1 := by
    have hU_open : IsOpen {s : ℂ | 0 < s.re} := continuous_re.isOpen_preimage _ isOpen_Ioi
    have hdiff : ContinuousAt (L_ext_nonprin m χ) ((1 : ℝ) : ℂ) := by
      simpa using (L_ext_nonprin_differentiableOn hm χ).continuousOn.continuousAt
        (hU_open.mem_nhds (by simp : (1 : ℂ) ∈ {s : ℂ | 0 < s.re}))
    exact ContinuousAt.comp (g := L_ext_nonprin m χ) hdiff Complex.continuous_ofReal.continuousAt
  have hdiv_cont : ContinuousAt (fun x : ℝ => L_ext_nonprin m χ (x : ℂ) / w₀ - 1) 1 :=
    (hL_cont.div_const w₀).sub continuousAt_const
  have hdiv_at1 : L_ext_nonprin m χ ((1 : ℝ) : ℂ) / w₀ - 1 = 0 := by
    simp [w₀, div_self hw₀]
  have hev : ∀ᶠ x : ℝ in 𝓝 (1 : ℝ), ‖L_ext_nonprin m χ (x : ℂ) / w₀ - 1‖ < 1 / 2 :=
    hdiv_cont.norm.eventually (gt_mem_nhds
      (show ‖L_ext_nonprin m χ ((1 : ℝ) : ℂ) / w₀ - 1‖ < 1 / 2 by rw [hdiv_at1, norm_zero]; norm_num))
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨eps, heps, hball⟩ := hev
  have hsmall : ∀ s ∈ Set.Ioo (1 : ℝ) (1 + eps), ‖L_ext_nonprin m χ (s : ℂ) / w₀ - 1‖ < 1 / 2 := by
    intro s hs
    refine hball (by rw [Real.dist_eq, abs_of_pos (by linarith [hs.1])]; linarith [hs.2])
  -- Define g(s) = logL m χ s - log (L_ext / w₀) - log w₀; exp(g s) = 1 on Ioo 1 (1 + eps)
  let g : ℝ → ℂ := fun s =>
    logL m χ s - Complex.log (L_ext_nonprin m χ (s : ℂ) / w₀) - Complex.log w₀
  have hg_cont : ContinuousOn g (Set.Ioo (1 : ℝ) (1 + eps)) := by
    have h1 : ContinuousOn (logL m χ) (Set.Ioo (1 : ℝ) (1 + eps)) :=
      (continuousOn_logL χ).mono fun s hs => hs.1
    have h2 : ContinuousOn (fun s : ℝ => Complex.log (L_ext_nonprin m χ (s : ℂ) / w₀))
        (Set.Ioo (1 : ℝ) (1 + eps)) := by
      intro s hs
      have hU_open : IsOpen {z : ℂ | 0 < z.re} := continuous_re.isOpen_preimage _ isOpen_Ioi
      have hLs : ContinuousAt (fun x : ℝ => L_ext_nonprin m χ (x : ℂ) / w₀) s :=
        (((L_ext_nonprin_differentiableOn hm χ).continuousOn.continuousAt
          (hU_open.mem_nhds (by simpa using lt_trans zero_lt_one hs.1))).comp
          Complex.continuous_ofReal.continuousAt).div_const w₀
      have hslit : L_ext_nonprin m χ (s : ℂ) / w₀ ∈ Complex.slitPlane := by
        have hrew : L_ext_nonprin m χ (s : ℂ) / w₀ = 1 + (L_ext_nonprin m χ (s : ℂ) / w₀ - 1) := by ring
        rw [hrew]
        exact Complex.mem_slitPlane_of_norm_lt_one (lt_trans (hsmall s hs) (by norm_num))
      exact (ContinuousAt.comp (f := fun x : ℝ => L_ext_nonprin m χ (x : ℂ) / w₀)
        (g := Complex.log) (Complex.hasDerivAt_log hslit).continuousAt hLs).continuousWithinAt
    exact (h1.sub h2).sub continuousOn_const
  have hg_exp : ∀ s ∈ Set.Ioo (1 : ℝ) (1 + eps), Complex.exp (g s) = 1 := by
    intro s hs
    have hnz : L_ext_nonprin m χ (s : ℂ) / w₀ ≠ 0 := by
      intro h0
      have := hsmall s hs
      rw [h0, zero_sub, norm_neg, norm_one] at this
      norm_num at this
    dsimp only [g]
    rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_log hnz, Complex.exp_log hw₀,
      cexp_logL_eq_LSeries hχ_mem hs.1,
      ← L_ext_nonprin_eq_LSeries hm hχ_mem hχ_ne (by simpa using hs.1)]
    have hLnz : L_ext_nonprin m χ (s : ℂ) ≠ 0 := fun h0 => hnz (by rw [h0, zero_div])
    field_simp [hw₀, hLnz]
  let h : ℝ → ℝ := fun s => (g s / (2 * Real.pi * Complex.I)).re
  have hh_cont : ContinuousOn h (Set.Ioo (1 : ℝ) (1 + eps)) :=
    Complex.continuous_re.comp_continuousOn (hg_cont.div_const _)
  have hh_int : ∀ s ∈ Set.Ioo (1 : ℝ) (1 + eps), ∃ k : ℤ, h s = k := by
    intro s hs
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (hg_exp s hs)
    refine ⟨k, ?_⟩
    dsimp only [h]
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rw [hk, mul_div_cancel_right₀ _ h2piI, intCast_re]
  let s₀ : ℝ := 1 + eps / 2
  have hs₀ : s₀ ∈ Set.Ioo (1 : ℝ) (1 + eps) := ⟨by dsimp only [s₀]; linarith, by dsimp only [s₀]; linarith⟩
  have hg_const : ∀ s ∈ Set.Ioo (1 : ℝ) (1 + eps), g s = g s₀ := by
    intro s hs
    obtain ⟨k₁, hk₁⟩ := Complex.exp_eq_one_iff.mp (hg_exp s hs)
    obtain ⟨k₀, hk₀⟩ := Complex.exp_eq_one_iff.mp (hg_exp s₀ hs₀)
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have heq := continuousOn_Ioo_int_const hh_cont hh_int s hs s₀ hs₀
    dsimp only [h] at heq
    rw [hk₁, hk₀, mul_div_cancel_right₀ _ h2piI, mul_div_cancel_right₀ _ h2piI,
      intCast_re, intCast_re] at heq
    have hk_eq : k₁ = k₀ := by exact_mod_cast heq
    rw [hk₁, hk₀, hk_eq]
  let C_err : ℝ := ∑' p : Nat.Primes, (2 : ℝ) * (p.val : ℝ) ^ (-2 : ℝ)
  refine ⟨eps, heps, ‖g s₀‖ + 1 + ‖Complex.log w₀‖ + C_err, fun s hs => ?_⟩
  have hlog_le : ‖logL m χ s‖ ≤ ‖g s₀‖ + 1 + ‖Complex.log w₀‖ := by
    have hrew : logL m χ s = g s + Complex.log (L_ext_nonprin m χ (s : ℂ) / w₀) + Complex.log w₀ := by
      dsimp only [g]; ring
    rw [hrew, hg_const s hs]
    have hlog_div : ‖Complex.log (L_ext_nonprin m χ (s : ℂ) / w₀)‖ ≤ 1 := by
      have h1 : L_ext_nonprin m χ (s : ℂ) / w₀ = 1 + (L_ext_nonprin m χ (s : ℂ) / w₀ - 1) := by ring
      rw [h1]
      have h2 := Complex.norm_log_one_add_half_le_self (hsmall s hs).le
      linarith [hsmall s hs]
    calc ‖g s₀ + Complex.log (L_ext_nonprin m χ (s : ℂ) / w₀) + Complex.log w₀‖
        ≤ ‖g s₀ + Complex.log (L_ext_nonprin m χ (s : ℂ) / w₀)‖ + ‖Complex.log w₀‖ := norm_add_le _ _
      _ ≤ ‖g s₀‖ + ‖Complex.log (L_ext_nonprin m χ (s : ℂ) / w₀)‖ + ‖Complex.log w₀‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ‖g s₀‖ + 1 + ‖Complex.log w₀‖ := by linarith
  have hsub := norm_logL_sub_P_sum_le χ hs.1
  calc ‖P_sum m χ s‖ = ‖logL m χ s - (logL m χ s - P_sum m χ s)‖ := by ring_nf
    _ ≤ ‖logL m χ s‖ + ‖logL m χ s - P_sum m χ s‖ := norm_sub_le _ _
    _ ≤ ‖g s₀‖ + 1 + ‖Complex.log w₀‖ + C_err := add_le_add hlog_le hsub

private lemma unbdd_P_sum_one {m : GI} (hm : m ≠ 0) [Fintype (giMod m)] :
    ∀ eps > 0, ∀ B : ℝ, ∃ s ∈ Set.Ioo (1 : ℝ) (1 + eps), B < (P_sum m 1 s).re := by
  intro eps heps B
  let c₀ : ℝ := ‖G_one m 1‖
  have hc₀_pos : 0 < c₀ := norm_pos_iff.mpr (G_one_apply_one_ne_zero hm)
  have hG_cont : ContinuousAt (fun x : ℝ => ‖G_one m (x : ℂ)‖) 1 :=
    ((G_one_differentiable hm).continuous.comp Complex.continuous_ofReal).norm.continuousAt
  have hev : ∀ᶠ x : ℝ in 𝓝 (1 : ℝ), c₀ / 2 < ‖G_one m (x : ℂ)‖ :=
    hG_cont.eventually (lt_mem_nhds (by change c₀ / 2 < c₀; linarith))
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨eps₁, heps₁, hball⟩ := hev
  let C_err : ℝ := ∑' p : Nat.Primes, (2 : ℝ) * (p.val : ℝ) ^ (-2 : ℝ)
  let t : ℝ := min (min (eps / 2) (eps₁ / 2)) ((c₀ / 2) * Real.exp (-(B + C_err + 1)))
  have ht_pos : 0 < t := lt_min (lt_min (by linarith) (by linarith)) (by positivity)
  have ht_lt_eps : t < eps := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have ht_lt_eps₁ : t < eps₁ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
  have ht_le_exp : t ≤ (c₀ / 2) * Real.exp (-(B + C_err + 1)) := min_le_right _ _
  let s : ℝ := 1 + t
  refine ⟨s, ⟨by linarith, by linarith⟩, ?_⟩
  have hGs : c₀ / 2 < ‖G_one m (s : ℂ)‖ :=
    hball (by rw [Real.dist_eq]; dsimp only [s]; rw [add_sub_cancel_left, abs_of_pos ht_pos]; exact ht_lt_eps₁)
  have hs_gt1 : 1 < s := by linarith
  have hs_ne1 : (s : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hG_eq : G_one m (s : ℂ) = ((s : ℂ) - 1) * L_ext_one m (s : ℂ) :=
    Function.update_of_ne hs_ne1 _ _
  have hexp_re : Real.exp ((logL m 1 s).re) = ‖G_one m (s : ℂ)‖ / t := by
    rw [← Complex.norm_exp, cexp_logL_eq_LSeries (one_mem _) hs_gt1,
      ← L_ext_one_eq_LSeries hm (by simpa using hs_gt1)]
    have hnormG : ‖G_one m (s : ℂ)‖ = t * ‖L_ext_one m (s : ℂ)‖ := by
      rw [hG_eq, norm_mul]
      have hst : ‖(s : ℂ) - 1‖ = t := by
        rw [show (s : ℂ) - 1 = (t : ℂ) by dsimp only [s]; push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
      rw [hst]
    rw [hnormG, mul_div_cancel_left₀ _ ht_pos.ne']
  have hlog_ge : B + C_err + 1 ≤ (logL m 1 s).re := by
    rw [← Real.exp_le_exp, hexp_re, le_div_iff₀ ht_pos]
    calc Real.exp (B + C_err + 1) * t
        ≤ Real.exp (B + C_err + 1) * ((c₀ / 2) * Real.exp (-(B + C_err + 1))) :=
          mul_le_mul_of_nonneg_left ht_le_exp (Real.exp_pos _).le
      _ = (c₀ / 2) * (Real.exp (B + C_err + 1) * Real.exp (-(B + C_err + 1))) := by ring
      _ = c₀ / 2 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ ‖G_one m (s : ℂ)‖ := hGs.le
  have herr : (logL m 1 s).re - (P_sum m 1 s).re ≤ C_err := by
    calc (logL m 1 s).re - (P_sum m 1 s).re = (logL m 1 s - P_sum m 1 s).re := by simp
      _ ≤ |(logL m 1 s - P_sum m 1 s).re| := le_abs_self _
      _ ≤ ‖logL m 1 s - P_sum m 1 s‖ := Complex.abs_re_le_norm _
      _ ≤ C_err := norm_logL_sub_P_sum_le 1 hs_gt1
  linarith

private lemma tsum_inClass_rpow_eq_sum_P_sum {m a : GI} [Fintype (giMod m)]
    (ha : IsCoprime m a) {s : ℝ} (hs : 1 < s) :
    letI : Fintype (unitTrivSubgroup m) := Fintype.ofFinite _
    letI : Fintype (giMod m)ˣ := Fintype.ofFinite _
    Summable (fun z : {z : GI // InClass m a z} => (normNat z.val : ℝ) ^ (-s)) ∧
    ∑' z : {z : GI // InClass m a z}, (normNat z.val : ℝ) ^ (-s) =
      ((4 : ℝ) / (Fintype.card (giMod m)ˣ : ℝ)) *
        ∑ χ : unitTrivSubgroup m, ((χ.val (giMk m a))⁻¹ * P_sum m χ.val s).re := by
  classical
  let _ : Fintype (unitTrivSubgroup m) := Fintype.ofFinite _
  let _ : Fintype (giMod m)ˣ := Fintype.ofFinite _
  -- Map each z ∈ {z // InClass m a z} to its unique prime p with toQ z ∈ qPrimesAbove p
  have htoQ_prime : ∀ z : {z : GI // InClass m a z}, Prime (toQ z.val) := fun z =>
    (toQ_associated z.val).symm.prime z.prop.1
  have htoQ_inQ : ∀ z : {z : GI // InClass m a z}, InQ (toQ z.val) := fun z =>
    toQ_inQ z.prop.1.ne_zero
  let primeOf : {z : GI // InClass m a z} → Nat.Primes := fun z =>
    Classical.choose (exists_unique_prime_mem_qPrimesAbove (htoQ_inQ z) (htoQ_prime z))
  have hprimeOf_mem : ∀ z : {z : GI // InClass m a z}, toQ z.val ∈ qPrimesAbove (primeOf z) :=
    fun z => (Classical.choose_spec (exists_unique_prime_mem_qPrimesAbove (htoQ_inQ z) (htoQ_prime z))).1
  have hprimeOf_eq : ∀ z : {z : GI // InClass m a z}, ∀ p : Nat.Primes,
      toQ z.val ∈ qPrimesAbove p → primeOf z = p := fun z p hp =>
    ((Classical.choose_spec (exists_unique_prime_mem_qPrimesAbove (htoQ_inQ z) (htoQ_prime z))).2 p hp).symm
  -- Characterize each fiber of primeOf as a finite set in bijection with {(u, π) ∈ giUnitsFinset ×ˢ qPrimesAbove p | m ∣ u * π - a}
  let fiberPairs (p : Nat.Primes) : Finset (GI × GI) :=
    (giUnitsFinset ×ˢ qPrimesAbove p).filter fun up => m ∣ up.1 * up.2 - a
  have hfiber_fin : ∀ p : Nat.Primes,
      ∃ S : Finset {z : GI // InClass m a z},
        (∀ z : {z : GI // InClass m a z}, z ∈ S ↔ primeOf z = p) ∧
        ∑ z ∈ S, (normNat z.val : ℝ) ^ (-s) =
          ∑ π ∈ qPrimesAbove p,
            ((giUnitsFinset.filter (fun u => m ∣ u * π - a)).card : ℝ) * (normNat π : ℝ) ^ (-s) := by
    intro p
    let mkZ : ∀ up ∈ fiberPairs p, {z : GI // InClass m a z} := fun up hup =>
      ⟨up.1 * up.2, by
        have h1 := Finset.mem_filter.mp hup
        have h2 := Finset.mem_product.mp h1.1
        have hu : IsUnit up.1 := (mem_giUnitsFinset_iff _).mp h2.1
        have hπ : Prime up.2 := (mem_qPrimesAbove_iff.mp h2.2).2.1
        have hass : Associated up.2 (up.1 * up.2) := ⟨hu.unit, by simp [mul_comm]⟩
        exact ⟨hass.prime hπ, h1.2⟩⟩
    let S : Finset {z : GI // InClass m a z} := (fiberPairs p).attach.image fun x => mkZ x.val x.prop
    have hS_iff : ∀ z : {z : GI // InClass m a z}, z ∈ S ↔ primeOf z = p := by
      intro z
      constructor
      · intro hz
        rcases Finset.mem_image.mp hz with ⟨⟨⟨u, π⟩, hup⟩, _, hzeq⟩
        have h1 := Finset.mem_filter.mp hup
        have h2 := Finset.mem_product.mp h1.1
        have hu : IsUnit u := (mem_giUnitsFinset_iff _).mp h2.1
        have hqπ : InQ π := (mem_qPrimesAbove_iff.mp h2.2).1
        have hval : z.val = u * π := (congrArg Subtype.val hzeq).symm
        have htoQ : toQ z.val = π := by
          rw [hval]
          have hass : Associated (u * π) π :=
            Associated.symm (⟨hu.unit, by simp [mul_comm]⟩ : Associated π (u * π))
          rw [toQ_eq_iff_associated.mpr hass, toQ_eq_of_inQ hqπ]
        exact hprimeOf_eq z p (htoQ ▸ h2.2)
      · intro hp_eq
        obtain ⟨u, hu⟩ := toQ_associated z.val
        have hz_eq : ((u : GI) * toQ z.val) = z.val := by rw [mul_comm, hu]
        have hup_mem : ((u : GI), toQ z.val) ∈ fiberPairs p := by
          rw [Finset.mem_filter, Finset.mem_product]
          refine ⟨⟨(mem_giUnitsFinset_iff _).mpr u.isUnit, hp_eq ▸ hprimeOf_mem z⟩, ?_⟩
          rw [hz_eq]; exact z.prop.2
        rw [Finset.mem_image]
        refine ⟨⟨((u : GI), toQ z.val), hup_mem⟩, Finset.mem_attach _ _, ?_⟩
        exact Subtype.ext hz_eq
    have hinj : Set.InjOn (fun x : {up // up ∈ fiberPairs p} => mkZ x.val x.prop)
        ((fiberPairs p).attach : Set {up // up ∈ fiberPairs p}) := by
      intro ⟨⟨u₁, π₁⟩, h1⟩ _ ⟨⟨u₂, π₂⟩, h2⟩ _ heq
      have hval : u₁ * π₁ = u₂ * π₂ := congrArg Subtype.val heq
      have h1m := Finset.mem_product.mp (Finset.mem_filter.mp h1).1
      have h2m := Finset.mem_product.mp (Finset.mem_filter.mp h2).1
      have hu₁ : IsUnit u₁ := (mem_giUnitsFinset_iff _).mp h1m.1
      have hu₂ : IsUnit u₂ := (mem_giUnitsFinset_iff _).mp h2m.1
      have hq₁ : InQ π₁ := (mem_qPrimesAbove_iff.mp h1m.2).1
      have hq₂ : InQ π₂ := (mem_qPrimesAbove_iff.mp h2m.2).1
      have hass : Associated π₁ π₂ := by
        have h1a : Associated π₁ (u₁ * π₁) := ⟨hu₁.unit, by simp [mul_comm]⟩
        have h2a : Associated π₂ (u₂ * π₂) := ⟨hu₂.unit, by simp [mul_comm]⟩
        exact h1a.trans (hval ▸ h2a.symm)
      have hπ_eq : π₁ = π₂ := by
        have := toQ_eq_iff_associated.mpr hass
        rwa [toQ_eq_of_inQ hq₁, toQ_eq_of_inQ hq₂] at this
      subst hπ_eq
      have hu_eq : u₁ = u₂ := mul_right_cancel₀ (mem_qPrimesAbove_iff.mp h1m.2).2.1.ne_zero hval
      subst hu_eq
      rfl
    refine ⟨S, hS_iff, ?_⟩
    rw [Finset.sum_image (by intro a ha b hb h; exact hinj ha hb h)]
    have hnorm_eq : ∀ x : {up // up ∈ fiberPairs p},
        (normNat (mkZ x.val x.prop).val : ℝ) ^ (-s) = (normNat x.val.2 : ℝ) ^ (-s) := fun x => by
      have hu : IsUnit x.val.1 := (mem_giUnitsFinset_iff _).mp (Finset.mem_product.mp (Finset.mem_filter.mp x.prop).1).1
      change (normNat (x.val.1 * x.val.2) : ℝ) ^ (-s) = _
      rw [normNat_mul, normNat_eq_one_iff.mpr hu, one_mul]
    simp_rw [hnorm_eq]
    rw [Finset.sum_attach (fiberPairs p) (fun up => (normNat up.2 : ℝ) ^ (-s))]
    dsimp only [fiberPairs]
    rw [Finset.sum_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun π _ => ?_
    dsimp only
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  -- Summability on {z // InClass m a z} by bounding finite sums by ∑' p, 8 * p ^ (-s)
  have hdom : Summable (fun p : Nat.Primes => (8 : ℝ) * (p.val : ℝ) ^ (-s)) :=
    (summable_primes_rpow hs).mul_left 8
  have hfiber_le : ∀ p : Nat.Primes,
      ∑ π ∈ qPrimesAbove p,
        ((giUnitsFinset.filter (fun u => m ∣ u * π - a)).card : ℝ) * (normNat π : ℝ) ^ (-s) ≤
      (8 : ℝ) * (p.val : ℝ) ^ (-s) := by
    intro p
    have hp_pos : (0 : ℝ) < (p.val : ℝ) := Nat.cast_pos.mpr p.prop.pos
    calc _ ≤ ∑ _π ∈ qPrimesAbove p, (4 : ℝ) * (p.val : ℝ) ^ (-s) := by
          refine Finset.sum_le_sum fun π hπ => ?_
          have hc4 : (giUnitsFinset.filter (fun u => m ∣ u * π - a)).card ≤ 4 :=
            (Finset.card_filter_le _ _).trans (by decide : giUnitsFinset.card ≤ 4)
          have hN_ge : (p.val : ℝ) ≤ (normNat π : ℝ) := by
            exact_mod_cast normNat_ge_of_mem_qPrimesAbove hπ
          have hrp : (normNat π : ℝ) ^ (-s) ≤ (p.val : ℝ) ^ (-s) :=
            Real.rpow_le_rpow_of_nonpos hp_pos hN_ge (by linarith)
          exact mul_le_mul (by exact_mod_cast hc4) hrp (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by norm_num)
      _ = ((qPrimesAbove p).card : ℝ) * ((4 : ℝ) * (p.val : ℝ) ^ (-s)) := by simp
      _ ≤ 2 * ((4 : ℝ) * (p.val : ℝ) ^ (-s)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_qPrimesAbove_le_two p) (by positivity)
      _ = 8 * (p.val : ℝ) ^ (-s) := by ring
  have hsum_z : Summable (fun z : {z : GI // InClass m a z} => (normNat z.val : ℝ) ^ (-s)) := by
    refine summable_of_sum_le (c := ∑' p : Nat.Primes, (8 : ℝ) * (p.val : ℝ) ^ (-s))
      (fun z => Real.rpow_nonneg (Nat.cast_nonneg _) _) fun F => ?_
    let Pset : Finset Nat.Primes := F.image primeOf
    have hF_sub : F ⊆ Pset.biUnion (fun p => Classical.choose (hfiber_fin p)) := by
      intro z hz
      rw [Finset.mem_biUnion]
      exact ⟨primeOf z, Finset.mem_image_of_mem primeOf hz,
        (Classical.choose_spec (hfiber_fin (primeOf z))).1 z |>.mpr rfl⟩
    have hdisj : Set.PairwiseDisjoint (Pset : Set Nat.Primes)
        (fun p => Classical.choose (hfiber_fin p)) := by
      intro p₁ _ p₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have h1 := (Classical.choose_spec (hfiber_fin p₁)).1 z |>.mp hz1
      have h2 := (Classical.choose_spec (hfiber_fin p₂)).1 z |>.mp hz2
      exact hne (h1.symm.trans h2)
    calc ∑ z ∈ F, (normNat z.val : ℝ) ^ (-s)
        ≤ ∑ z ∈ Pset.biUnion (fun p => Classical.choose (hfiber_fin p)), (normNat z.val : ℝ) ^ (-s) :=
          Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
      _ = ∑ p ∈ Pset, ∑ z ∈ Classical.choose (hfiber_fin p), (normNat z.val : ℝ) ^ (-s) :=
          Finset.sum_biUnion hdisj
      _ ≤ ∑ p ∈ Pset, (8 : ℝ) * (p.val : ℝ) ^ (-s) :=
          Finset.sum_le_sum fun p _ => by
            rw [(Classical.choose_spec (hfiber_fin p)).2]; exact hfiber_le p
      _ ≤ ∑' p : Nat.Primes, (8 : ℝ) * (p.val : ℝ) ^ (-s) :=
          hdom.sum_le_tsum Pset fun p _ => by positivity
  refine ⟨hsum_z, ?_⟩
  -- Compute tsum via fiberwise sum over p : Nat.Primes
  have hfib := hsum_z.hasSum.tsum_fiberwise primeOf
  rw [← hfib.tsum_eq]
  have hfiber_val : ∀ p : Nat.Primes,
      (∑' z : ↑(primeOf ⁻¹' {p}), (normNat z.val.val : ℝ) ^ (-s)) =
      ∑ π ∈ qPrimesAbove p,
        ((giUnitsFinset.filter (fun u => m ∣ u * π - a)).card : ℝ) * (normNat π : ℝ) ^ (-s) := by
    intro p
    obtain ⟨S, hS_iff, hS_sum⟩ := hfiber_fin p
    let S_sub : Finset ↑(primeOf ⁻¹' {p}) := S.attach.image fun x => ⟨x.val, (hS_iff x.val).mp x.prop⟩
    have hS_univ : ∀ z : ↑(primeOf ⁻¹' {p}), z ∈ S_sub := fun ⟨z, hz⟩ => by
      rw [Finset.mem_image]
      exact ⟨⟨z, (hS_iff z).mpr hz⟩, Finset.mem_attach _ _, rfl⟩
    rw [tsum_eq_sum fun z hz => absurd (hS_univ z) hz]
    rw [Finset.sum_image (by
      intro x₁ _ x₂ _ h
      exact Subtype.ext (congrArg (fun z : ↑(primeOf ⁻¹' {p}) => z.val) h))]
    rw [← hS_sum, Finset.sum_attach S (fun z => (normNat z.val : ℝ) ^ (-s))]
  simp_rw [hfiber_val]
  -- Apply sum_unitTriv_orthog at each π ∈ qPrimesAbove p
  have hcard_pos : (0 : ℝ) < (Fintype.card (giMod m)ˣ : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
  have horth_re : ∀ π : GI,
      ((giUnitsFinset.filter (fun u => m ∣ u * π - a)).card : ℝ) =
      ((4 : ℝ) / (Fintype.card (giMod m)ˣ : ℝ)) *
        ∑ χ : unitTrivSubgroup m, ((χ.val (giMk m a))⁻¹ * χ.val (giMk m π)).re := by
    intro π
    have hc : (4 : ℂ) * ∑ χ : unitTrivSubgroup m, (χ.val (giMk m a))⁻¹ * χ.val (giMk m π) =
        (Fintype.card (giMod m)ˣ : ℂ) *
          ((giUnitsFinset.filter (fun u => m ∣ u * π - a)).card : ℂ) :=
      sum_unitTriv_orthog a ha π
    have hre := congrArg Complex.re hc
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.re_sum,
      ← Complex.ofReal_natCast (Fintype.card (giMod m)ˣ), Complex.re_ofReal_mul,
      natCast_re] at hre
    rw [div_mul_eq_mul_div, eq_div_iff hcard_pos.ne', mul_comm, ← hre]
  have hterm_rew : ∀ p : Nat.Primes,
      (∑ π ∈ qPrimesAbove p,
        ((giUnitsFinset.filter (fun u => m ∣ u * π - a)).card : ℝ) * (normNat π : ℝ) ^ (-s)) =
      ((4 : ℝ) / (Fintype.card (giMod m)ˣ : ℝ)) *
        ∑ χ : unitTrivSubgroup m,
          ((χ.val (giMk m a))⁻¹ *
            ∑ π ∈ qPrimesAbove p, χ.val (giMk m π) * (normNat π : ℂ) ^ (-(s : ℂ))).re := by
    intro p
    simp_rw [horth_re, mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun π hπ => ?_
    have hN_pos : (0 : ℝ) < (normNat π : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le p.prop.pos (normNat_ge_of_mem_qPrimesAbove hπ))
    have hcp : (normNat π : ℂ) ^ (-(s : ℂ)) = (((normNat π : ℝ) ^ (-s) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, show -(s : ℂ) = ((-s : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow hN_pos.le]
    rw [← mul_assoc, hcp, mul_comm _ (((normNat π : ℝ) ^ (-s) : ℝ) : ℂ), Complex.re_ofReal_mul, mul_comm]
  simp_rw [hterm_rew]
  rw [tsum_mul_left]
  congr 1
  have hsum_chi : ∀ χ : unitTrivSubgroup m,
      Summable (fun p : Nat.Primes =>
        ((χ.val (giMk m a))⁻¹ *
          ∑ π ∈ qPrimesAbove p, χ.val (giMk m π) * (normNat π : ℂ) ^ (-(s : ℂ))).re) := fun χ =>
    Complex.reCLM.summable ((summable_P_sum_terms χ.val hs).mul_left _)
  rw [Summable.tsum_finsetSum fun χ _ => hsum_chi χ]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [P_sum, ← tsum_mul_left, Complex.re_tsum ((summable_P_sum_terms χ.val hs).mul_left _)]

private lemma not_summable_inClass_inv_norm {m a : GI} (hm : m ≠ 0) (ha : IsCoprime m a) :
    ¬ Summable (fun z : {z : GI // InClass m a z} => ((z.val.norm : ℤ) : ℝ)⁻¹) := by
  classical
  have _ : Finite (giMod m) := finite_giMod hm
  let _ : Fintype (giMod m) := Fintype.ofFinite _
  let _ : Fintype (unitTrivSubgroup m) := Fintype.ofFinite _
  let _ : Fintype (giMod m)ˣ := Fintype.ofFinite _
  intro hsum
  let S_tot : ℝ := ∑' z : {z : GI // InClass m a z}, ((z.val.norm : ℤ) : ℝ)⁻¹
  have hle_Stot : ∀ s : ℝ, 1 < s →
      ∑' z : {z : GI // InClass m a z}, (normNat z.val : ℝ) ^ (-s) ≤ S_tot := by
    intro s hs
    have hsum_s := (tsum_inClass_rpow_eq_sum_P_sum ha hs).1
    refine hsum_s.tsum_le_tsum (fun z => ?_) hsum
    have hN_ge1 : (1 : ℝ) ≤ (normNat z.val : ℝ) := by
      exact_mod_cast normNat_pos_iff.mpr z.prop.1.ne_zero
    have hnorm_eq : ((z.val.norm : ℤ) : ℝ) = (normNat z.val : ℝ) := by
      rw [← normNat_coe_int]; norm_cast
    rw [hnorm_eq, ← Real.rpow_neg_one (normNat z.val : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
  -- Uniform bound on all non-principal χ ∈ unitTrivSubgroup m on some Ioo 1 (1 + eps)
  let χ0 : unitTrivSubgroup m := ⟨1, one_mem _⟩
  have hnonprin_bdd : ∃ eps > 0, ∃ C : ℝ, ∀ s ∈ Set.Ioo (1 : ℝ) (1 + eps),
      ∑ χ ∈ Finset.univ.erase χ0, ‖(χ.val (giMk m a))⁻¹ * P_sum m χ.val s‖ ≤ C := by
    have hstep : ∀ T : Finset (unitTrivSubgroup m), χ0 ∉ T →
        ∃ eps > 0, ∃ C : ℝ, ∀ s ∈ Set.Ioo (1 : ℝ) (1 + eps),
          ∑ χ ∈ T, ‖(χ.val (giMk m a))⁻¹ * P_sum m χ.val s‖ ≤ C := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨1, zero_lt_one, 0, fun _ _ => by simp⟩
      | insert χ T' hχT ih =>
        intro hχ0_not
        have hχ_ne : χ.val ≠ 1 := fun h => hχ0_not (Finset.mem_insert_self χ T' |> fun hmem =>
          (Subtype.ext h : χ = χ0) ▸ hmem)
        have hχ0_T' : χ0 ∉ T' := fun h => hχ0_not (Finset.mem_insert_of_mem h)
        obtain ⟨eps₁, heps₁, C₁, hC₁⟩ := bdd_P_sum_nonprin hm χ.prop hχ_ne
        obtain ⟨eps₂, heps₂, C₂, hC₂⟩ := ih hχ0_T'
        have hu_a : IsUnit (giMk m a) := giMk_isUnit_iff.mpr ha
        have hnorm_inv : ‖(χ.val (giMk m a))⁻¹‖ = 1 := by
          have h1 : ‖χ.val (giMk m a)‖ = 1 := by
            have hpow : (χ.val (giMk m a)) ^ Fintype.card (giMod m)ˣ = 1 := by
              obtain ⟨u, hu⟩ := hu_a
              rw [← hu, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one,
                Units.val_one, map_one]
            have hnp := congrArg norm hpow
            rw [norm_pow, norm_one] at hnp
            have hpos_card : 0 < Fintype.card (giMod m)ˣ := Fintype.card_pos_iff.mpr ⟨1⟩
            rcases lt_trichotomy ‖χ.val (giMk m a)‖ 1 with hlt | heq | hgt
            · exfalso
              have : ‖χ.val (giMk m a)‖ ^ Fintype.card (giMod m)ˣ < 1 :=
                pow_lt_one₀ (norm_nonneg _) hlt hpos_card.ne'
              linarith
            · exact heq
            · exfalso
              have : 1 < ‖χ.val (giMk m a)‖ ^ Fintype.card (giMod m)ˣ :=
                one_lt_pow₀ hgt hpos_card.ne'
              linarith
          rw [norm_inv, h1, inv_one]
        refine ⟨min eps₁ eps₂, lt_min heps₁ heps₂, C₁ + C₂, fun s hs => ?_⟩
        rw [Finset.sum_insert hχT, norm_mul, hnorm_inv, one_mul]
        have hs₁ : s ∈ Set.Ioo (1 : ℝ) (1 + eps₁) := ⟨hs.1, lt_of_lt_of_le hs.2 (by linarith [min_le_left eps₁ eps₂])⟩
        have hs₂ : s ∈ Set.Ioo (1 : ℝ) (1 + eps₂) := ⟨hs.1, lt_of_lt_of_le hs.2 (by linarith [min_le_right eps₁ eps₂])⟩
        exact add_le_add (hC₁ s hs₁) (hC₂ s hs₂)
    exact hstep (Finset.univ.erase χ0) (Finset.notMem_erase χ0 _)
  obtain ⟨eps, heps, C, hC⟩ := hnonprin_bdd
  have hcard_pos : (0 : ℝ) < (Fintype.card (giMod m)ˣ : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
  let B : ℝ := ((Fintype.card (giMod m)ˣ : ℝ) / 4) * S_tot + C + 1
  obtain ⟨s, hs, hP1_gt⟩ := unbdd_P_sum_one hm eps heps B
  have htsum_eq := (tsum_inClass_rpow_eq_sum_P_sum ha hs.1).2
  have hsum_split : ∑ χ : unitTrivSubgroup m, ((χ.val (giMk m a))⁻¹ * P_sum m χ.val s).re =
      (P_sum m 1 s).re +
        ∑ χ ∈ Finset.univ.erase χ0, ((χ.val (giMk m a))⁻¹ * P_sum m χ.val s).re := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ χ0)]
    congr 1
    dsimp only [χ0]
    rw [MulChar.one_apply (giMk_isUnit_iff.mpr ha), inv_one, one_mul]
  have hrest_ge : -C ≤ ∑ χ ∈ Finset.univ.erase χ0, ((χ.val (giMk m a))⁻¹ * P_sum m χ.val s).re := by
    have h1 : |∑ χ ∈ Finset.univ.erase χ0, ((χ.val (giMk m a))⁻¹ * P_sum m χ.val s).re| ≤ C := by
      calc |∑ χ ∈ Finset.univ.erase χ0, _|
          ≤ ∑ χ ∈ Finset.univ.erase χ0, |((χ.val (giMk m a))⁻¹ * P_sum m χ.val s).re| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ χ ∈ Finset.univ.erase χ0, ‖(χ.val (giMk m a))⁻¹ * P_sum m χ.val s‖ :=
            Finset.sum_le_sum fun χ _ => Complex.abs_re_le_norm _
        _ ≤ C := hC s hs
    exact neg_le_of_abs_le h1
  have hgt_Stot : S_tot < ∑' z : {z : GI // InClass m a z}, (normNat z.val : ℝ) ^ (-s) := by
    rw [htsum_eq, hsum_split]
    have h4pos : (0 : ℝ) < (4 : ℝ) / (Fintype.card (giMod m)ˣ : ℝ) := by positivity
    have hsum_gt : ((Fintype.card (giMod m)ˣ : ℝ) / 4) * S_tot <
        (P_sum m 1 s).re + ∑ χ ∈ Finset.univ.erase χ0, ((χ.val (giMk m a))⁻¹ * P_sum m χ.val s).re := by
      dsimp only [B] at hP1_gt; linarith
    calc S_tot = ((4 : ℝ) / (Fintype.card (giMod m)ˣ : ℝ)) *
            (((Fintype.card (giMod m)ˣ : ℝ) / 4) * S_tot) := by field_simp [hcard_pos.ne']
      _ < _ := mul_lt_mul_of_pos_left hsum_gt h4pos
  linarith [hle_Stot s hs.1]

private lemma infinite_norm_prime_inClass {m a : GI} (hm : m ≠ 0) (ha : IsCoprime m a) :
    {z : GI | InClass m a z ∧ z.norm.natAbs.Prime}.Infinite := by
  classical
  intro hfin
  -- Show the inert primes (¬ (normNat z).Prime) have summable reciprocal norms
  let S_inert : Set {z : GI // InClass m a z} := {z | ¬ (normNat z.val).Prime}
  have hsum_inert : Summable (fun z : S_inert => ((z.val.val.norm : ℤ) : ℝ)⁻¹) := by
    -- Every z ∈ S_inert satisfies ∃ p : ℕ, ∃ u ∈ giUnitsFinset, z = u * p ∧ normNat z = p^2
    have hex : ∀ z : S_inert, ∃ up : {u : GI // u ∈ giUnitsFinset} × ℕ,
        z.val.val = up.1.val * (up.2 : GI) ∧ normNat z.val.val = up.2 ^ 2 := by
      intro ⟨⟨z, hz⟩, hnp⟩
      obtain ⟨p, hp, _, hnorm | ⟨hnorm2, hass⟩⟩ := exists_natPrime_of_prime hz.1
      · exact absurd (hnorm ▸ hp) hnp
      · obtain ⟨u, hu⟩ := hass
        refine ⟨(⟨((u⁻¹ : GIˣ) : GI), (mem_giUnitsFinset_iff _).mpr u⁻¹.isUnit⟩, p), ?_, hnorm2⟩
        have h1 : z = ((u⁻¹ : GIˣ) : GI) * (p : GI) := by
          have : (z : GI) * (u : GI) = (p : GI) := hu
          calc z = z * ((u : GI) * ((u⁻¹ : GIˣ) : GI)) := by
                have hinv : (u : GI) * ((u⁻¹ : GIˣ) : GI) = 1 := by exact_mod_cast Units.mul_inv u
                rw [hinv, mul_one]
            _ = (z * (u : GI)) * ((u⁻¹ : GIˣ) : GI) := by ring
            _ = (p : GI) * ((u⁻¹ : GIˣ) : GI) := by rw [this]
            _ = ((u⁻¹ : GIˣ) : GI) * (p : GI) := mul_comm _ _
        exact h1
    let emb : S_inert → {u : GI // u ∈ giUnitsFinset} × ℕ := fun z => Classical.choose (hex z)
    have hemb_inj : Function.Injective emb := by
      intro z₁ z₂ heq
      have h1 := (Classical.choose_spec (hex z₁)).1
      have h2 := (Classical.choose_spec (hex z₂)).1
      dsimp only [emb] at heq
      rw [heq] at h1
      exact Subtype.ext (Subtype.ext (h1.trans h2.symm))
    have hsum_prod : Summable (fun up : {u : GI // u ∈ giUnitsFinset} × ℕ => ((up.2 : ℝ) ^ 2)⁻¹) := by
      have h2 : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
        Real.summable_nat_pow_inv.mpr (by norm_num)
      rw [summable_prod_of_nonneg (fun _ => by positivity)]
      exact ⟨fun _ => h2, (hasSum_fintype _).summable⟩
    refine (hsum_prod.comp_injective hemb_inj).congr fun z => ?_
    have hnorm := (Classical.choose_spec (hex z)).2
    have hnormZ : (z.val.val.norm : ℤ) = (normNat z.val.val : ℤ) := (normNat_coe_int _).symm
    change (((emb z).2 : ℝ) ^ 2)⁻¹ = ((z.val.val.norm : ℤ) : ℝ)⁻¹
    rw [hnormZ, hnorm]
    push_cast
    rfl
  -- Since {z | InClass m a z ∧ z.norm.natAbs.Prime} is finite, the complement of S_inert is finite
  let S_split : Set {z : GI // InClass m a z} := {z | (normNat z.val).Prime}
  have hfin_split : S_split.Finite := by
    have hS_eq : S_split = Subtype.val ⁻¹' {z : GI | InClass m a z ∧ z.norm.natAbs.Prime} := by
      ext ⟨z, hz⟩
      simp [S_split, normNat, hz]
    rw [hS_eq]
    exact hfin.preimage Subtype.val_injective.injOn
  -- Combine S_split (finite) and S_inert (summable) to get Summable on all {z // InClass m a z}
  let F_split : Finset {z : GI // InClass m a z} := hfin_split.toFinset
  have hsum_all : Summable (fun z : {z : GI // InClass m a z} => ((z.val.norm : ℤ) : ℝ)⁻¹) := by
    refine summable_of_sum_le
      (c := (∑ z ∈ F_split, ((z.val.norm : ℤ) : ℝ)⁻¹) +
            ∑' z : S_inert, ((z.val.val.norm : ℤ) : ℝ)⁻¹)
      (fun z => by
        have hpos : (0 : ℝ) ≤ (z.val.norm : ℤ) := by exact_mod_cast GaussianInt.norm_nonneg z.val
        positivity)
      fun F => ?_
    rw [← Finset.sum_filter_add_sum_filter_not F (fun z => z ∈ F_split)]
    refine add_le_add ?_ ?_
    · exact Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => (Finset.mem_filter.mp hz).2)
        fun z _ _ => by
          have hpos : (0 : ℝ) ≤ (z.val.norm : ℤ) := by exact_mod_cast GaussianInt.norm_nonneg z.val
          positivity
    · let G : Finset S_inert := (F.filter (fun z => z ∉ F_split)).attach.image fun x =>
        ⟨x.val, by
          have hx := (Finset.mem_filter.mp x.prop).2
          simpa [F_split, S_split, S_inert] using hx⟩
      have hG_eq : ∑ z ∈ F.filter (fun z => z ∉ F_split), ((z.val.norm : ℤ) : ℝ)⁻¹ =
          ∑ z ∈ G, ((z.val.val.norm : ℤ) : ℝ)⁻¹ := by
        dsimp only [G]
        rw [Finset.sum_image (by
          intro a _ b _ h
          exact Subtype.ext (congrArg (fun z : S_inert => z.val) h))]
        exact (Finset.sum_attach (F.filter fun z => z ∉ F_split)
          (fun z => ((z.val.norm : ℤ) : ℝ)⁻¹)).symm
      rw [hG_eq]
      exact hsum_inert.sum_le_tsum G fun z _ => by
        have hpos : (0 : ℝ) ≤ (z.val.val.norm : ℤ) := by
          exact_mod_cast GaussianInt.norm_nonneg z.val.val
        positivity
  exact not_summable_inClass_inv_norm hm ha hsum_all

end OMA.P_mo_487547

theorem OMA.solution : type_of% @OMA.S_mo_487547.main :=
  ⟨fun _ _ hm ha =>
      ⟨OMA.P_mo_487547.not_summable_inClass_inv_norm hm ha,
       OMA.P_mo_487547.infinite_norm_prime_inClass hm ha⟩,
   OMA.P_mo_487547.part2_no_ringEquiv,
   OMA.P_mo_487547.part3_witness⟩





