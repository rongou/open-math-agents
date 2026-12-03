import OMAStatements.S_oeis_a032250

namespace OMA.S_oeis_a032250

open PowerSeries

lemma expand_inv' (d : ℕ) (hd : d ≠ 0) (f : PowerSeries ℚ) (hf : constantCoeff f ≠ 0) :
    expand d hd f⁻¹ = (expand d hd f)⁻¹ := by
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simpa using hf), ← map_mul,
    PowerSeries.inv_mul_cancel _ hf, map_one]

lemma cc_one_sub_pow (e m : ℕ) (he : e ≠ 0) :
    constantCoeff ((1 - (X : PowerSeries ℚ) ^ e) ^ m) ≠ 0 := by
  simp [map_pow, map_sub, he]

lemma ff_expand (j d : ℕ) (hd : d ≠ 0) : ff j (X ^ d) = expand d hd (ff j X) := by
  unfold ff
  simp only [map_mul, map_sub, map_add, map_sum, expand_C, map_pow, expand_X, map_one]
  congr 3
  · apply Finset.sum_congr rfl
    intro e he
    have he0 : e ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.pos_of_mem_divisors he)
    rw [expand_inv' d hd _ (cc_one_sub_pow e _ he0)]
    simp [map_pow, map_sub, expand_X]
  · rw [expand_inv' d hd _ (cc_one_sub_pow 2 _ (by norm_num))]
    simp [map_pow, map_sub, expand_X]

lemma inv_one_sub_pow (m : ℕ) :
    ((1 - (X : PowerSeries ℚ)) ^ (m + 1))⁻¹ = mk fun n => (Nat.choose (m + n) m : ℚ) := by
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
  exact mk_add_choose_mul_one_sub_pow_eq_one ℚ m

lemma coeff_inv_one_sub_pow (e m t : ℕ) (he : e ≠ 0) :
    coeff t (((1 - (X : PowerSeries ℚ) ^ e) ^ (m + 1))⁻¹) =
      if e ∣ t then (Nat.choose (m + t / e) m : ℚ) else 0 := by
  have : ((1 - (X : PowerSeries ℚ) ^ e) ^ (m + 1))⁻¹ =
      expand e he (((1 - (X : PowerSeries ℚ)) ^ (m + 1))⁻¹) := by
    rw [expand_inv' e he _ (by simp)]
    simp [map_pow, map_sub, expand_X]
  rw [this, coeff_expand, inv_one_sub_pow]
  simp

/- the explicit coefficient -/
def ffc (j n : ℕ) : ℚ :=
  if j ≤ n then 1 / 2 * (1 / (j : ℚ) * ∑ e ∈ j.divisors, (Nat.totient e : ℚ) *
      (if e ∣ (n - j) then (Nat.choose (j / e - 1 + (n - j) / e) (j / e - 1) : ℚ) else 0) -
      (Nat.choose (j / 2 + (n - j) / 2) (j / 2) : ℚ)) else 0

lemma coeff_ffX (j n : ℕ) : coeff n (ff j X) = ffc j n := by
  unfold ff ffc
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs with h
  · congr 1
    rw [map_sub, coeff_C_mul, map_sum]
    congr 1
    · congr 1
      apply Finset.sum_congr rfl
      intro e he
      have he0 : e ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.pos_of_mem_divisors he)
      have hj : j / e = (j / e - 1) + 1 := by
        have := Nat.div_pos (Nat.divisor_le he) (Nat.pos_of_ne_zero he0)
        omega
      rw [coeff_C_mul, hj, coeff_inv_one_sub_pow e _ _ he0, ← hj]
    · rw [add_mul, one_mul, map_add, coeff_inv_one_sub_pow 2 _ _ (by norm_num)]
      rcases Nat.eq_zero_or_pos (n - j) with h0 | h0
      · rw [h0]; simp
      · obtain ⟨t, ht⟩ : ∃ t, n - j = t + 1 := ⟨n - j - 1, by omega⟩
        rw [ht, coeff_succ_X_mul, coeff_inv_one_sub_pow 2 _ _ (by norm_num)]
        rcases Nat.even_or_odd t with ⟨u, hu⟩ | ⟨u, hu⟩
        · subst hu
          have h1 : ¬ 2 ∣ u + u + 1 := by omega
          have h2 : 2 ∣ u + u := by omega
          have h3 : (u + u + 1) / 2 = (u + u) / 2 := by omega
          simp [h1, h2, h3]
        · subst hu
          have h1 : 2 ∣ 2 * u + 1 + 1 := by omega
          have h2 : ¬ 2 ∣ 2 * u + 1 := by omega
          simp [h1, h2]
  · simp


section Z
variable {n : ℕ} [NeZero n]

def rZ (c : ZMod n) (T : Finset (ZMod n)) : Finset (ZMod n) := T.image (· + c)
def fZ (c : ZMod n) (T : Finset (ZMod n)) : Finset (ZMod n) := T.image (c - ·)

lemma mem_rZ (c x : ZMod n) (T : Finset (ZMod n)) : x ∈ rZ c T ↔ x - c ∈ T := by
  unfold rZ; simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa using hy
  · intro h; exact ⟨x - c, h, by ring⟩

lemma mem_fZ (c x : ZMod n) (T : Finset (ZMod n)) : x ∈ fZ c T ↔ c - x ∈ T := by
  unfold fZ; simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa using hy
  · intro h; exact ⟨c - x, h, by ring⟩

lemma rZ_rZ (a b : ZMod n) (T : Finset (ZMod n)) : rZ a (rZ b T) = rZ (b + a) T := by
  ext x; simp only [mem_rZ]; ring_nf

lemma fZ_fZ (a b : ZMod n) (T : Finset (ZMod n)) : fZ a (fZ b T) = rZ (a - b) T := by
  ext x; simp only [mem_rZ, mem_fZ]; ring_nf

lemma rZ_fZ (a b : ZMod n) (T : Finset (ZMod n)) : rZ a (fZ b T) = fZ (b + a) T := by
  ext x; simp only [mem_rZ, mem_fZ]; ring_nf

lemma fZ_rZ (a b : ZMod n) (T : Finset (ZMod n)) : fZ a (rZ b T) = fZ (a - b) T := by
  ext x; simp only [mem_rZ, mem_fZ]; ring_nf

lemma rZ_zero (T : Finset (ZMod n)) : rZ 0 T = T := by
  ext x; simp [mem_rZ]

lemma rZ_congr {a b : ZMod n} (h : a = b) (T : Finset (ZMod n)) : rZ a T = rZ b T := by rw [h]
lemma fZ_congr {a b : ZMod n} (h : a = b) (T : Finset (ZMod n)) : fZ a T = fZ b T := by rw [h]

lemma card_rZ (c : ZMod n) (T : Finset (ZMod n)) : (rZ c T).card = T.card :=
  Finset.card_image_of_injective _ (add_left_injective c)

lemma card_fZ (c : ZMod n) (T : Finset (ZMod n)) : (fZ c T).card = T.card :=
  Finset.card_image_of_injective _ (sub_right_injective)

lemma rZ_inj (c : ZMod n) {T T' : Finset (ZMod n)} (h : rZ c T = rZ c T') : T = T' := by
  have := congrArg (rZ (-c)) h
  simpa [rZ_rZ, rZ_zero] using this

lemma fZ_inj (c : ZMod n) {T T' : Finset (ZMod n)} (h : fZ c T = fZ c T') : T = T' := by
  have := congrArg (fZ c) h
  simpa [fZ_fZ, rZ_zero] using this

def AsymZ (T : Finset (ZMod n)) : Prop := (∀ c, c ≠ 0 → rZ c T ≠ T) ∧ (∀ c, fZ c T ≠ T)

def brZ (T : Finset (ZMod n)) : Finset (Finset (ZMod n)) :=
  (Finset.range n).biUnion (fun r => {rZ (r : ZMod n) T, fZ (r : ZMod n) T})

lemma mem_brZ (T X : Finset (ZMod n)) : X ∈ brZ T ↔ ∃ c, X = rZ c T ∨ X = fZ c T := by
  unfold brZ
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨r, -, h⟩; exact ⟨r, h⟩
  · rintro ⟨c, h⟩; exact ⟨c.val, ZMod.val_lt c, by simpa [ZMod.natCast_zmod_val] using h⟩

lemma self_mem_brZ (T : Finset (ZMod n)) : T ∈ brZ T :=
  (mem_brZ T T).2 ⟨0, Or.inl (rZ_zero T).symm⟩

lemma brZ_sub {T T' : Finset (ZMod n)} (h : T' ∈ brZ T) (X : Finset (ZMod n))
    (hX : X ∈ brZ T') : X ∈ brZ T := by
  rw [mem_brZ] at *
  obtain ⟨c, hc | hc⟩ := h <;> obtain ⟨a, ha | ha⟩ := hX <;> subst hc <;> subst ha
  · exact ⟨c + a, Or.inl (rZ_rZ _ _ _)⟩
  · exact ⟨a - c, Or.inr (fZ_rZ _ _ _)⟩
  · exact ⟨c + a, Or.inr (rZ_fZ _ _ _)⟩
  · exact ⟨a - c, Or.inl (fZ_fZ _ _ _)⟩

lemma brZ_symm {T T' : Finset (ZMod n)} (h : T' ∈ brZ T) : T ∈ brZ T' := by
  rw [mem_brZ] at *
  obtain ⟨c, hc | hc⟩ := h <;> subst hc
  · exact ⟨-c, Or.inl (by rw [rZ_rZ]; simp [rZ_zero])⟩
  · exact ⟨c, Or.inr (by rw [fZ_fZ]; simp [rZ_zero])⟩

lemma brZ_eq {T T' : Finset (ZMod n)} (h : T' ∈ brZ T) : brZ T' = brZ T := by
  ext X; exact ⟨brZ_sub h X, brZ_sub (brZ_symm h) X⟩

lemma asym_of_mem {T T' : Finset (ZMod n)} (hT : AsymZ T) (h : T' ∈ brZ T) : AsymZ T' := by
  obtain ⟨h1, h2⟩ := hT
  rw [mem_brZ] at h
  obtain ⟨c, hc | hc⟩ := h <;> subst hc
  · refine ⟨fun a ha e => h1 a ha ?_, fun a e => h2 (a - c - c) ?_⟩
    · rw [rZ_rZ] at e
      apply rZ_inj c
      rw [rZ_rZ, ← e, add_comm]
    · have := congrArg (rZ (-c)) e
      rw [rZ_fZ, fZ_rZ, rZ_rZ] at this
      simpa [rZ_zero, sub_eq_add_neg, add_assoc] using this
  · refine ⟨fun a ha e => h1 (-a) (neg_ne_zero.mpr ha) ?_, fun a e => h2 (c - (a - c)) ?_⟩
    · have := congrArg (fZ c) e
      rw [rZ_fZ, fZ_fZ, fZ_fZ] at this
      simpa [rZ_zero] using this
    · have := congrArg (fZ c) e
      rw [fZ_fZ, rZ_fZ, fZ_fZ, sub_self, rZ_zero] at this
      rwa [show c - (a - c) = c + (c - a) by ring]

lemma card_brZ {T : Finset (ZMod n)} (hT : AsymZ T) : (brZ T).card = 2 * n := by
  have e : brZ T = (Finset.univ.image (fun c => rZ c T)) ∪ (Finset.univ.image (fun c => fZ c T)) := by
    ext X; rw [mem_brZ]; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨c, h | h⟩
      · exact Or.inl ⟨c, h.symm⟩
      · exact Or.inr ⟨c, h.symm⟩
    · rintro (⟨c, h⟩ | ⟨c, h⟩)
      · exact ⟨c, Or.inl h.symm⟩
      · exact ⟨c, Or.inr h.symm⟩
  have i1 : Function.Injective (fun c => rZ c T) := by
    intro a b hab
    simp only at hab
    by_contra hne
    apply hT.1 (a - b) (sub_ne_zero.mpr hne)
    have := congrArg (rZ (-b)) hab
    rw [rZ_rZ, rZ_rZ] at this
    simpa [rZ_zero, sub_eq_add_neg, add_comm] using this
  have i2 : Function.Injective (fun c => fZ c T) := by
    intro a b hab
    simp only at hab
    by_contra hne
    apply hT.1 (b - a) (sub_ne_zero.mpr (Ne.symm hne))
    have := congrArg (fZ b) hab
    rw [fZ_fZ, fZ_fZ] at this
    simpa [rZ_zero] using this
  have dj : Disjoint (Finset.univ.image (fun c => rZ c T)) (Finset.univ.image (fun c => fZ c T)) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro X ⟨a, rfl⟩ ⟨b, hb⟩
    apply hT.2 (b - a)
    have := congrArg (rZ (-a)) hb
    rw [rZ_fZ, rZ_rZ] at this
    simpa [rZ_zero, sub_eq_add_neg] using this
  rw [e, Finset.card_union_of_disjoint dj, Finset.card_image_of_injective _ i1,
    Finset.card_image_of_injective _ i2, Finset.card_univ, ZMod.card]
  ring

instance decAsymZ : DecidablePred (AsymZ (n := n)) := fun T => by
  unfold AsymZ; infer_instance

/- the set of asymmetric aperiodic k-subsets -/
def AZ (n k : ℕ) [NeZero n] : Finset (Finset (ZMod n)) :=
  (Finset.univ.powersetCard k).filter AsymZ

lemma card_AZ (k : ℕ) : (AZ n k).card = 2 * n * ((AZ n k).image brZ).card := by
  rw [Finset.card_eq_sum_card_image brZ (AZ n k)]
  rw [Finset.sum_const_nat (m := 2 * n), mul_comm]
  intro B hB
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hB
  have hT' := hT
  unfold AZ at hT'
  rw [Finset.mem_filter, Finset.mem_powersetCard] at hT'
  rw [← card_brZ hT'.2]
  congr 1
  ext T'
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨-, h⟩; rw [← h]; exact self_mem_brZ T'
  · intro h
    refine ⟨?_, brZ_eq h⟩
    unfold AZ
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, asym_of_mem hT'.2 h⟩
    rw [mem_brZ] at h
    obtain ⟨c, rfl | rfl⟩ := h
    · rw [card_rZ, hT'.1.2]
    · rw [card_fZ, hT'.1.2]


def phiN (T : Finset (ZMod n)) : Finset ℕ := T.image ZMod.val

lemma phiN_inj : Function.Injective (phiN (n := n)) := Finset.image_injective (ZMod.val_injective n)

lemma rot_phi (r : ℕ) (T : Finset (ZMod n)) : rot n r (phiN T) = phiN (rZ (r : ZMod n) T) := by
  unfold rot phiN rZ
  rw [Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro x _
  simp [ZMod.val_add, ZMod.val_natCast]

lemma refl_phi (r : ℕ) (T : Finset (ZMod n)) : refl n r (phiN T) = phiN (fZ (r : ZMod n) T) := by
  unfold refl phiN fZ
  rw [Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro x _
  have hx : x.val ≤ r + n := by have := ZMod.val_lt x; omega
  simp only [Function.comp_apply]
  rw [← ZMod.val_natCast (n := n) (r + n - x.val)]
  congr 1
  push_cast [Nat.cast_sub hx]
  simp

lemma powersetCard_eq (k : ℕ) :
    (Finset.range n).powersetCard k = (Finset.univ.powersetCard k).image (phiN (n := n)) := by
  ext S
  simp only [Finset.mem_powersetCard, Finset.mem_image, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨hS, hk⟩
    have e : phiN (S.image (fun i : ℕ => (i : ZMod n))) = S := by
      unfold phiN
      rw [Finset.image_image]
      ext i
      simp only [Finset.mem_image, Function.comp_apply]
      constructor
      · rintro ⟨j, hj, rfl⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.1 (hS hj))]
        exact hj
      · intro hi
        exact ⟨i, hi, by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.1 (hS hi))]⟩
    refine ⟨_, ?_, e⟩
    have := congrArg Finset.card e
    unfold phiN at this
    rw [Finset.card_image_of_injective _ (ZMod.val_injective n)] at this
    rw [this, hk]
  · rintro ⟨T, hT, rfl⟩
    refine ⟨?_, ?_⟩
    · intro i hi
      unfold phiN at hi
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hi
      exact Finset.mem_range.2 (ZMod.val_lt x)
    · unfold phiN
      rw [Finset.card_image_of_injective _ (ZMod.val_injective n), hT]

lemma asym_iff (T : Finset (ZMod n)) : AsymAperiodic n (phiN T) ↔ AsymZ T := by
  unfold AsymAperiodic AsymZ
  apply and_congr
  · constructor
    · intro h c hc e
      apply h c.val
      · rw [Finset.mem_Ioo]; exact ⟨ZMod.val_pos.2 hc, ZMod.val_lt c⟩
      · rw [rot_phi, ZMod.natCast_zmod_val, e]
    · intro h r hr e
      rw [Finset.mem_Ioo] at hr
      rw [rot_phi] at e
      apply h r _ (phiN_inj e)
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      exact absurd (Nat.le_of_dvd hr.1 h0) (by omega)
  · constructor
    · intro h c e
      apply h c.val (Finset.mem_range.2 (ZMod.val_lt c))
      rw [refl_phi, ZMod.natCast_zmod_val, e]
    · intro h r _ e
      rw [refl_phi] at e
      exact h r (phiN_inj e)

lemma bracelet_phi (T : Finset (ZMod n)) : bracelet n (phiN T) = (brZ T).image phiN := by
  unfold bracelet brZ
  rw [Finset.biUnion_image]
  apply Finset.biUnion_congr rfl
  intro r _
  rw [Finset.image_insert, Finset.image_singleton, rot_phi, refl_phi]

lemma gg_eq (k : ℕ) : gg k n = ((AZ n k).image brZ).card := by
  unfold gg
  rw [powersetCard_eq, Finset.filter_image]
  have : (Finset.univ.powersetCard k).filter (fun T => AsymAperiodic n (phiN T)) = AZ n k := by
    unfold AZ
    ext T
    simp only [Finset.mem_filter]
    rw [asym_iff]
  rw [this, Finset.image_image]
  have h2 : (bracelet n ∘ phiN) = (Finset.image phiN) ∘ (brZ (n := n)) := by
    funext T; simp [bracelet_phi]
  rw [h2, ← Finset.image_image, Finset.card_image_of_injective _ (Finset.image_injective phiN_inj)]

/- Möbius over the rotation stabilizer -/

def stabH (T : Finset (ZMod n)) : AddSubgroup (ZMod n) where
  carrier := {c | rZ c T = T}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [← rZ_rZ b a, ha, hb]
  zero_mem' := rZ_zero T
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    have := rZ_rZ (-a) a T
    rw [ha] at this
    rw [this]; simp [rZ_zero]

lemma mem_stabH (T : Finset (ZMod n)) (c : ZMod n) : c ∈ stabH T ↔ rZ c T = T := Iff.rfl

lemma nsmul_card_stab (T : Finset (ZMod n)) (y : ZMod n) (hy : y ∈ stabH T) :
    Nat.card (stabH T) • y = 0 := by
  have := card_nsmul_eq_zero' (G := stabH T) (x := ⟨y, hy⟩)
  have h := congrArg Subtype.val this
  simpa only [AddSubmonoidClass.coe_nsmul, ZeroMemClass.coe_zero] using h

open Classical in
lemma mem_stabH_iff_dvd (T : Finset (ZMod n)) (x : ZMod n) :
    x ∈ stabH T ↔ addOrderOf x ∣ Nat.card (stabH T) := by
  constructor
  · intro hx
    exact addOrderOf_dvd_of_nsmul_eq_zero (nsmul_card_stab T x hx)
  · intro hd
    have hm : 0 < Nat.card (stabH T) := Nat.card_pos
    let S := Finset.univ.filter (fun a : ZMod n => Nat.card (stabH T) • a = 0)
    let H' := Finset.univ.filter (fun a : ZMod n => a ∈ stabH T)
    have h1 : S.card ≤ Nat.card (stabH T) := IsAddCyclic.card_nsmul_eq_zero_le hm
    have h2 : H'.card = Nat.card (stabH T) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have h3 : H' ⊆ S := by
      intro y hy
      simp only [H', S, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact nsmul_card_stab T y hy
    have h4 : H' = S := Finset.eq_of_subset_of_card_le h3 (by omega)
    have h5 : x ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (addOrderOf_dvd_iff_nsmul_eq_zero).1 hd
    rw [← h4] at h5
    simpa [H'] using h5

lemma sum_moebius_divisors (m : ℕ) :
    ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ) = if m = 1 then 1 else 0 := by
  have : (ArithmeticFunction.moebius * ArithmeticFunction.zeta : ArithmeticFunction ℤ) m =
      (1 : ArithmeticFunction ℤ) m := by rw [ArithmeticFunction.moebius_mul_coe_zeta]
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at this
  exact this

lemma ap_moeb (T : Finset (ZMod n)) :
    (if (∀ c, c ≠ 0 → rZ c T ≠ T) then 1 else 0 : ℤ) =
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) *
        (if rZ (((n / d : ℕ)) : ZMod n) T = T then 1 else 0) := by
  have hn : n ≠ 0 := NeZero.ne n
  set m := Nat.card (stabH T) with hm
  have hmn : m ∣ n := by
    have := AddSubgroup.card_addSubgroup_dvd_card (stabH T)
    rwa [Nat.card_zmod] at this
  have key : ∀ d ∈ n.divisors, (rZ (((n / d : ℕ)) : ZMod n) T = T ↔ d ∣ m) := by
    intro d hd
    rw [← mem_stabH, mem_stabH_iff_dvd, ZMod.addOrderOf_coe _ hn]
    have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
    rw [Nat.gcd_eq_right (Nat.div_dvd_of_dvd hdn), Nat.div_div_self hdn hn]
  have e2 : ∀ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) *
      (if rZ (((n / d : ℕ)) : ZMod n) T = T then 1 else 0) =
      if d ∣ m then (ArithmeticFunction.moebius d : ℤ) else 0 := by
    intro d hd
    rw [if_congr (key d hd) rfl rfl]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl e2, ← Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd hn hmn, sum_moebius_divisors]
  congr 1
  apply propext
  rw [hm, AddSubgroup.card_eq_one, AddSubgroup.eq_bot_iff_forall]
  constructor
  · intro h c hc; by_contra h'; exact h c h' hc
  · intro h c hc e; exact hc (h c e)


lemma refl_unique (T : Finset (ZMod n)) (hT : ∀ c, c ≠ 0 → rZ c T ≠ T) (a b : ZMod n)
    (ha : fZ a T = T) (hb : fZ b T = T) : a = b := by
  by_contra h
  apply hT (a - b) (sub_ne_zero.mpr h)
  have := fZ_fZ a b T
  rw [hb, ha] at this
  exact this.symm

lemma asym_ind (T : Finset (ZMod n)) :
    (if AsymZ T then 1 else 0 : ℤ) =
      (if (∀ c, c ≠ 0 → rZ c T ≠ T) then 1 else 0) *
        (1 - ∑ c : ZMod n, (if fZ c T = T then 1 else 0)) := by
  by_cases hA : ∀ c, c ≠ 0 → rZ c T ≠ T
  · rw [if_pos hA, one_mul]
    by_cases hB : ∃ c, fZ c T = T
    · obtain ⟨c0, hc0⟩ := hB
      have hs : ∑ c : ZMod n, (if fZ c T = T then (1 : ℤ) else 0) = 1 := by
        rw [Finset.sum_congr rfl (fun c _ => if_congr
          (show fZ c T = T ↔ c = c0 from ⟨fun h => refl_unique T hA c c0 h hc0,
            fun h => h ▸ hc0⟩) rfl rfl)]
        simp
      rw [hs, if_neg]
      · ring
      · intro h; exact h.2 c0 hc0
    · push Not at hB
      have hs : ∑ c : ZMod n, (if fZ c T = T then (1 : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero (fun c _ => if_neg (hB c))
      rw [hs, if_pos ⟨hA, hB⟩]; ring
  · rw [if_neg hA, if_neg (fun h => hA h.1), zero_mul]

lemma card_AZ_formula (k : ℕ) :
    ((AZ n k).card : ℤ) = ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) *
      (∑ T ∈ Finset.univ.powersetCard k,
          (if rZ (((n / d : ℕ)) : ZMod n) T = T then 1 else 0) * 1 -
        ∑ c : ZMod n, ∑ T ∈ Finset.univ.powersetCard k,
          (if rZ (((n / d : ℕ)) : ZMod n) T = T then 1 else 0) *
            (if fZ c T = T then 1 else 0)) := by
  unfold AZ
  rw [Finset.natCast_card_filter]
  rw [Finset.sum_congr rfl (fun T _ => by rw [asym_ind, ap_moeb])]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  congr 1
  · apply Finset.sum_congr rfl; intros; ring
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intros; apply Finset.sum_congr rfl; intros; ring

end Z

section Quot
variable {n q : ℕ} [NeZero n] [NeZero q] (hq : q ∣ n)

def piQ : ZMod n →+* ZMod q := ZMod.castHom hq (ZMod q)

def liftQ (U : Finset (ZMod q)) : Finset (ZMod n) :=
  Finset.univ.filter (fun x => piQ hq x ∈ U)

lemma mem_liftQ (U : Finset (ZMod q)) (x : ZMod n) : x ∈ liftQ hq U ↔ piQ hq x ∈ U := by
  simp [liftQ]

lemma piQ_surj : Function.Surjective (piQ hq) := ZMod.ringHom_surjective _

lemma piQ_q : piQ hq (q : ZMod n) = 0 := by simp [piQ]

lemma fiber_card (s : ZMod q) :
    (Finset.univ.filter (fun x : ZMod n => piQ hq x = s)).card = n / q := by
  have h0 : ∀ s, (Finset.univ.filter (fun x : ZMod n => piQ hq x = s)).card =
      (Finset.univ.filter (fun x : ZMod n => piQ hq x = 0)).card := by
    intro s
    obtain ⟨z, hz⟩ := piQ_surj hq s
    apply Finset.card_nbij' (· - z) (· + z)
    · intro x hx; simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      rw [map_sub, hx, hz, sub_self]
    · intro x hx; simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      rw [map_add, hx, hz, zero_add]
    · intro x _; simp
    · intro x _; simp
  have htot := Finset.card_eq_sum_card_fiberwise (f := piQ hq) (s := Finset.univ)
    (t := Finset.univ) (fun x _ => Finset.mem_coe.2 (Finset.mem_univ _))
  rw [Finset.card_univ, ZMod.card, Finset.sum_congr rfl (fun s _ => h0 s),
    Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at htot
  rw [h0 s]
  exact (Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne q))
    (htot.trans (mul_comm _ _))).symm

lemma card_liftQ (U : Finset (ZMod q)) : (liftQ hq U).card = n / q * U.card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := piQ hq) (t := U)
    (fun x hx => (mem_liftQ hq U x).1 (Finset.mem_coe.1 hx))]
  rw [Finset.sum_congr rfl (fun s hs => by
    rw [show (liftQ hq U).filter (fun a => piQ hq a = s) =
      Finset.univ.filter (fun x : ZMod n => piQ hq x = s) by
        ext x; simp only [Finset.mem_filter, mem_liftQ, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨-, h⟩; exact h
        · intro h; exact ⟨h ▸ hs, h⟩, fiber_card hq s])]
  rw [Finset.sum_const, smul_eq_mul, mul_comm]

lemma image_liftQ (U : Finset (ZMod q)) : (liftQ hq U).image (piQ hq) = U := by
  ext s
  simp only [Finset.mem_image, mem_liftQ]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro hs
    obtain ⟨x, rfl⟩ := piQ_surj hq s
    exact ⟨x, hs, rfl⟩

lemma liftQ_inj : Function.Injective (liftQ hq) := by
  intro U V h
  rw [← image_liftQ hq U, h, image_liftQ]

lemma rZ_liftQ (U : Finset (ZMod q)) : rZ (q : ZMod n) (liftQ hq U) = liftQ hq U := by
  ext x
  rw [mem_rZ, mem_liftQ, mem_liftQ, map_sub, piQ_q, sub_zero]

lemma fZ_liftQ (c : ZMod n) (U : Finset (ZMod q)) :
    fZ c (liftQ hq U) = liftQ hq (fZ (piQ hq c) U) := by
  ext x
  rw [mem_fZ, mem_liftQ, mem_liftQ, mem_fZ, map_sub]

lemma add_mul_mem (T : Finset (ZMod n)) (h : rZ (q : ZMod n) T = T) :
    ∀ t : ℕ, ∀ x ∈ T, x + ((q * t : ℕ) : ZMod n) ∈ T := by
  intro t
  induction t with
  | zero => intro x hx; simpa using hx
  | succ t ih =>
    intro x hx
    have h1 := ih x hx
    have h2 : x + ((q * t : ℕ) : ZMod n) + q ∈ rZ (q : ZMod n) T := by
      rw [mem_rZ]; simpa using h1
    rw [h] at h2
    convert h2 using 1
    push_cast; ring

lemma eq_liftQ (T : Finset (ZMod n)) (h : rZ (q : ZMod n) T = T) :
    T = liftQ hq (T.image (piQ hq)) := by
  ext x
  rw [mem_liftQ, Finset.mem_image]
  constructor
  · intro hx; exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hxy⟩
    have h0 : piQ hq (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    rw [← ZMod.natCast_zmod_val (x - y), map_natCast, ZMod.natCast_eq_zero_iff] at h0
    obtain ⟨t, ht⟩ := h0
    have := add_mul_mem T h t y hy
    rw [← ht, ZMod.natCast_zmod_val] at this
    simpa using this

/- the key quotient lemma -/
lemma sum_inv (k : ℕ) (g : Finset (ZMod n) → ℤ) :
    ∑ T ∈ Finset.univ.powersetCard k, (if rZ (q : ZMod n) T = T then 1 else 0) * g T =
      if (n / q) ∣ k then ∑ U ∈ Finset.univ.powersetCard (k / (n / q)), g (liftQ hq U) else 0 := by
  have hd : 0 < n / q := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) hq)
    (Nat.pos_of_ne_zero (NeZero.ne q))
  simp only [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  split_ifs with hdk
  · have e : (Finset.univ.powersetCard k).filter (fun T => rZ (q : ZMod n) T = T) =
        (Finset.univ.powersetCard (k / (n / q))).image (liftQ hq) := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image,
        Finset.subset_univ, true_and]
      constructor
      · rintro ⟨hk, hT⟩
        refine ⟨T.image (piQ hq), ?_, (eq_liftQ hq T hT).symm⟩
        have := card_liftQ hq (T.image (piQ hq))
        rw [← eq_liftQ hq T hT, hk] at this
        rw [this, Nat.mul_div_cancel_left _ hd]
      · rintro ⟨U, hU, rfl⟩
        refine ⟨?_, rZ_liftQ hq U⟩
        rw [card_liftQ, hU, Nat.mul_div_cancel' hdk]
    rw [e, Finset.sum_image (fun U _ V _ h => liftQ_inj hq h)]
  · apply Finset.sum_eq_zero
    intro T hT
    exfalso
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT
    apply hdk
    have := card_liftQ hq (T.image (piQ hq))
    rw [← eq_liftQ hq T hT.2, hT.1.2] at this
    exact ⟨_, this⟩

lemma sum_comp_piQ (h : ZMod q → ℤ) :
    ∑ c : ZMod n, h (piQ hq c) = (n / q : ℕ) * ∑ s : ZMod q, h s := by
  rw [← Finset.sum_fiberwise Finset.univ (piQ hq) (fun c => h (piQ hq c))]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_congr rfl (fun c hc => by rw [(Finset.mem_filter.1 hc).2])]
  rw [Finset.sum_const, fiber_card hq s, nsmul_eq_mul]

end Quot

section Z
variable {n : ℕ} [NeZero n]

end Z

section Inv
variable {α : Type*} [Fintype α] [DecidableEq α]

def Fset (τ : α → α) (H : Finset α) : Finset α :=
  Finset.univ.filter (fun x => x ∉ H ∧ τ x ∉ H)

lemma mem_image_invol (τ : α → α) (hτ : ∀ x, τ (τ x) = x) (S : Finset α) (x : α) :
    x ∈ S.image τ ↔ τ x ∈ S := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩; rwa [hτ]
  · intro h; exact ⟨τ x, h, hτ x⟩

lemma card_powerset_filter (H : Finset α) (a j : ℕ) :
    ((H.powerset).filter (fun B => a + 2 * B.card = j)).card =
      if a ≤ j ∧ 2 ∣ j - a then H.card.choose ((j - a) / 2) else 0 := by
  split_ifs with h
  · rw [Finset.filter_congr (q := fun B => B.card = (j - a) / 2) (fun B _ => by omega),
      ← Finset.powersetCard_eq_filter, Finset.card_powersetCard]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro B _; omega

lemma inv_count (τ : α → α) (hτ : ∀ x, τ (τ x) = x) (H : Finset α) (hH : ∀ x ∈ H, τ x ∉ H)
    (hF : ∀ x ∈ Fset τ H, τ x = x) (j : ℕ) :
    ((Finset.univ.powersetCard j).filter (fun U => U.image τ = U)).card =
      ∑ A ∈ (Fset τ H).powerset,
        (if A.card ≤ j ∧ 2 ∣ j - A.card then H.card.choose ((j - A.card) / 2) else 0) := by
  have memF : ∀ x, x ∈ Fset τ H ↔ x ∉ H ∧ τ x ∉ H := by intro x; simp [Fset]
  have tinj : Function.Injective τ := Function.LeftInverse.injective hτ
  have inv_mem : ∀ U : Finset α, U.image τ = U → ∀ x, (x ∈ U ↔ τ x ∈ U) := by
    intro U hU x
    rw [← mem_image_invol τ hτ U x, hU]
  have card_jj : ∀ A B : Finset α, A ⊆ Fset τ H → B ⊆ H →
      (A ∪ B ∪ B.image τ).card = A.card + 2 * B.card := by
    intro A B hA hB
    have d1 : Disjoint A B := by
      rw [Finset.disjoint_left]; intro x hxA hxB; exact ((memF x).1 (hA hxA)).1 (hB hxB)
    have d2 : Disjoint (A ∪ B) (B.image τ) := by
      rw [Finset.disjoint_left]; intro x hx hx2
      rw [mem_image_invol τ hτ] at hx2
      rcases Finset.mem_union.1 hx with h | h
      · exact ((memF x).1 (hA h)).2 (hB hx2)
      · exact hH x (hB h) (hB hx2)
    rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1,
      Finset.card_image_of_injective _ tinj]
    ring
  have left_inv : ∀ U : Finset α, U.image τ = U →
      (U ∩ Fset τ H) ∪ (U ∩ H) ∪ (U ∩ H).image τ = U := by
    intro U hU
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, mem_image_invol τ hτ]
    constructor
    · rintro ((⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩)
      · exact h
      · exact h
      · exact (inv_mem U hU x).2 h
    · intro hx
      by_cases h1 : x ∈ H
      · exact Or.inl (Or.inr ⟨hx, h1⟩)
      · by_cases h2 : τ x ∈ H
        · exact Or.inr ⟨(inv_mem U hU x).1 hx, h2⟩
        · exact Or.inl (Or.inl ⟨hx, (memF x).2 ⟨h1, h2⟩⟩)
  have step1 : ((Finset.univ.powersetCard j).filter (fun U => U.image τ = U)).card =
      (((Fset τ H).powerset ×ˢ H.powerset).filter
        (fun p => p.1.card + 2 * p.2.card = j)).card := by
    apply Finset.card_nbij' (fun U => (U ∩ Fset τ H, U ∩ H))
      (fun p => p.1 ∪ p.2 ∪ p.2.image τ)
    · intro U hU
      simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq,
        Finset.mem_product, Finset.mem_powerset] at hU ⊢
      refine ⟨⟨Finset.inter_subset_right, Finset.inter_subset_right⟩, ?_⟩
      rw [← card_jj _ _ Finset.inter_subset_right Finset.inter_subset_right, left_inv U hU.2,
        hU.1.2]
    · intro p hp
      simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq,
        Finset.mem_product, Finset.mem_powerset] at hp ⊢
      refine ⟨⟨Finset.subset_univ _, by rw [card_jj _ _ hp.1.1 hp.1.2, hp.2]⟩, ?_⟩
      ext x
      simp only [mem_image_invol τ hτ, Finset.mem_union, hτ]
      have e1 : τ x ∈ p.1 ↔ x ∈ p.1 := by
        constructor
        · intro h; have := hF _ (hp.1.1 h); rw [hτ] at this; rw [this]; exact h
        · intro h; rw [hF _ (hp.1.1 h)]; exact h
      rw [e1]; tauto
    · intro U hU
      simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq] at hU
      exact left_inv U hU.2
    · intro p hp
      simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq,
        Finset.mem_product, Finset.mem_powerset] at hp
      obtain ⟨⟨hA, hB⟩, -⟩ := hp
      apply Prod.ext
      · ext x
        simp only [Finset.mem_inter, Finset.mem_union, mem_image_invol τ hτ]
        constructor
        · rintro ⟨(h | h) | h, hx⟩
          · exact h
          · exact absurd (hB h) ((memF x).1 hx).1
          · exact absurd (hB h) ((memF x).1 hx).2
        · intro h; exact ⟨Or.inl (Or.inl h), hA h⟩
      · ext x
        simp only [Finset.mem_inter, Finset.mem_union, mem_image_invol τ hτ]
        constructor
        · rintro ⟨(h | h) | h, hx⟩
          · exact absurd hx ((memF x).1 (hA h)).1
          · exact h
          · exact absurd (by simpa [hτ] using hH _ (hB h)) (fun h' : x ∉ H => h' hx)
        · intro h; exact ⟨Or.inl (Or.inr h), hB h⟩
  rw [step1, Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro A _
  rw [← Finset.card_filter]
  exact card_powerset_filter H A.card j

end Inv

section Z
variable {n : ℕ} [NeZero n]

end Z

section Base
variable {q : ℕ} [NeZero q]

def Rn (j : ℕ) (s : ZMod q) : ℕ :=
  ((Finset.univ.powersetCard j).filter (fun U => fZ s U = U)).card

lemma Rn_shift (j : ℕ) (s a : ZMod q) : Rn j (s + 2 * a) = Rn j s := by
  unfold Rn
  apply Finset.card_nbij' (rZ (-a)) (rZ a)
  · intro U hU
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq] at hU ⊢
    refine ⟨⟨Finset.subset_univ _, by rw [card_rZ, hU.1.2]⟩, ?_⟩
    calc fZ s (rZ (-a) U) = fZ (s + a) U := by rw [fZ_rZ, sub_neg_eq_add]
      _ = rZ (-a) (fZ (s + 2 * a) U) := by rw [rZ_fZ]; congr 1; ring
      _ = rZ (-a) U := by rw [hU.2]
  · intro U hU
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq] at hU ⊢
    refine ⟨⟨Finset.subset_univ _, by rw [card_rZ, hU.1.2]⟩, ?_⟩
    calc fZ (s + 2 * a) (rZ a U) = fZ (s + a) U := by rw [fZ_rZ]; congr 1; ring
      _ = rZ a (fZ s U) := by rw [rZ_fZ]
      _ = rZ a U := by rw [hU.2]
  · intro U _; rw [rZ_rZ]; simp [rZ_zero]
  · intro U _; rw [rZ_rZ]; simp [rZ_zero]

lemma sum_Rn_odd (h : ℕ) (hq : q = 2 * h + 1) (j : ℕ) :
    ∑ s : ZMod q, Rn j s = q * Rn j (-1 : ZMod q) := by
  have h2 : (2 : ZMod q) * ((h + 1 : ℕ) : ZMod q) = 1 := by
    have : ((2 * (h + 1) : ℕ) : ZMod q) = ((q + 1 : ℕ) : ZMod q) := by congr 1; omega
    push_cast at this ⊢
    rw [this]; simp
  have key : ∀ s : ZMod q, Rn j s = Rn j (-1 : ZMod q) := by
    intro s
    have e : s = -1 + 2 * ((s + 1) * ((h + 1 : ℕ) : ZMod q)) := by
      linear_combination (-(s + 1)) * h2
    rw [e, Rn_shift]
  rw [Finset.sum_congr rfl (fun s _ => key s), Finset.sum_const, Finset.card_univ, ZMod.card,
    smul_eq_mul]

lemma sum_range_pairs (f : ℕ → ℕ) (h : ℕ) :
    ∑ i ∈ Finset.range (2 * h), f i = ∑ t ∈ Finset.range h, (f (2 * t) + f (2 * t + 1)) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [show 2 * (h + 1) = 2 * h + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    ring

lemma sum_ZMod_range (f : ZMod q → ℕ) :
    ∑ s : ZMod q, f s = ∑ i ∈ Finset.range q, f (i : ZMod q) := by
  symm
  apply Finset.sum_nbij' (fun i : ℕ => (i : ZMod q)) (fun s : ZMod q => s.val)
  · intro a _; exact Finset.mem_coe.2 (Finset.mem_univ _)
  · intro a _; exact Finset.mem_coe.2 (Finset.mem_range.2 (ZMod.val_lt a))
  · intro a ha; exact ZMod.val_cast_of_lt (Finset.mem_range.1 (Finset.mem_coe.1 ha))
  · intro a _; exact ZMod.natCast_zmod_val a
  · intro a _; rfl

lemma sum_Rn_even (h : ℕ) (hq : q = 2 * h) (j : ℕ) :
    ∑ s : ZMod q, Rn j s = h * (Rn j (-1 : ZMod q) + Rn j (-2 : ZMod q)) := by
  rw [sum_ZMod_range, show Finset.range q = Finset.range (2 * h) by rw [hq], sum_range_pairs]
  rw [Finset.sum_congr rfl (fun t _ => by
    rw [show (((2 * t : ℕ)) : ZMod q) = -2 + 2 * ((t + 1 : ℕ) : ZMod q) by push_cast; ring,
      show (((2 * t + 1 : ℕ)) : ZMod q) = -1 + 2 * ((t + 1 : ℕ) : ZMod q) by push_cast; ring,
      Rn_shift, Rn_shift])]
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, add_comm (Rn j (-2 : ZMod q))]

lemma card_filter_val (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun x : ZMod q => P x.val)).card = ((Finset.range q).filter P).card := by
  apply Finset.card_nbij' (fun x : ZMod q => x.val) (fun i : ℕ => (i : ZMod q))
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Finset.mem_range] at hx ⊢
    exact ⟨ZMod.val_lt x, hx⟩
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Finset.mem_range] at hi ⊢
    rw [ZMod.val_cast_of_lt hi.1]
    exact hi.2
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro i hi
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at hi
    exact ZMod.val_cast_of_lt hi.1

lemma val_neg_one_sub (x : ZMod q) : (-1 - x).val = q - 1 - x.val := by
  have hx := ZMod.val_lt x
  have h1 : x.val ≤ q - 1 := by omega
  have h2 : 1 ≤ q := by omega
  have e : ((q - 1 - x.val : ℕ) : ZMod q) = -1 - x := by
    rw [Nat.cast_sub h1, Nat.cast_sub h2]; simp
  rw [← e, ZMod.val_cast_of_lt (by omega)]

lemma val_neg_two_sub (hq2 : 2 ≤ q) (x : ZMod q) :
    (-2 - x).val = if x.val = q - 1 then q - 1 else q - 2 - x.val := by
  have hx := ZMod.val_lt x
  split_ifs with hv
  · have ex : x = ((q - 1 : ℕ) : ZMod q) := by rw [← hv, ZMod.natCast_zmod_val]
    have e : ((q - 1 : ℕ) : ZMod q) = -2 - x := by
      rw [ex, Nat.cast_sub (by omega : 1 ≤ q)]; simp; ring
    rw [← e, ZMod.val_cast_of_lt (by omega)]
  · have h1 : x.val ≤ q - 2 := by omega
    have e : ((q - 2 - x.val : ℕ) : ZMod q) = -2 - x := by
      rw [Nat.cast_sub h1, Nat.cast_sub hq2]; simp
    rw [← e, ZMod.val_cast_of_lt (by omega)]

lemma Rn_eq_inv (j : ℕ) (s : ZMod q) :
    Rn j s = ((Finset.univ.powersetCard j).filter
      (fun U => U.image (fun x => s - x) = U)).card := rfl

lemma Rn_neg_one (j : ℕ) :
    Rn j (-1 : ZMod q) = ∑ i ∈ Finset.range (q % 2 + 1), (q % 2).choose i •
      (if i ≤ j ∧ 2 ∣ j - i then (q / 2).choose ((j - i) / 2) else 0) := by
  set H := Finset.univ.filter (fun x : ZMod q => 2 * x.val + 1 < q) with hHdef
  have hH : ∀ x ∈ H, (fun x => (-1 : ZMod q) - x) x ∉ H := by
    intro x hx
    simp only [hHdef, Finset.mem_filter, Finset.mem_univ, true_and, val_neg_one_sub] at hx ⊢
    omega
  have hF : ∀ x ∈ Fset (fun x => (-1 : ZMod q) - x) H, (fun x => (-1 : ZMod q) - x) x = x := by
    intro x hx
    simp only [Fset, hHdef, Finset.mem_filter, Finset.mem_univ, true_and, val_neg_one_sub]
      at hx
    have := ZMod.val_lt x
    apply ZMod.val_injective
    rw [val_neg_one_sub]; omega
  rw [Rn_eq_inv, inv_count _ (fun x => sub_sub_cancel _ _) H hH hF j,
    Finset.sum_powerset_apply_card
      (fun c => if c ≤ j ∧ 2 ∣ j - c then H.card.choose ((j - c) / 2) else 0)]
  have cH : H.card = q / 2 := by
    rw [hHdef, card_filter_val (fun v => 2 * v + 1 < q)]
    rw [show (Finset.range q).filter (fun v => 2 * v + 1 < q) = Finset.range (q / 2) by
      ext v; simp only [Finset.mem_filter, Finset.mem_range]; omega]
    simp
  have cF : (Fset (fun x => (-1 : ZMod q) - x) H).card = q % 2 := by
    have : Fset (fun x => (-1 : ZMod q) - x) H =
        Finset.univ.filter (fun x : ZMod q => 2 * x.val + 1 = q) := by
      ext x
      simp only [Fset, hHdef, Finset.mem_filter, Finset.mem_univ, true_and, val_neg_one_sub]
      have := ZMod.val_lt x
      omega
    rw [this, card_filter_val (fun v => 2 * v + 1 = q)]
    rcases Nat.even_or_odd' q with ⟨h, rfl | rfl⟩
    · rw [show (Finset.range (2 * h)).filter (fun v => 2 * v + 1 = 2 * h) = ∅ by
        ext v; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false];
        omega]
      simp
    · rw [show (Finset.range (2 * h + 1)).filter (fun v => 2 * v + 1 = 2 * h + 1) = {h} by
        ext v; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega]
      simp
  rw [cH, cF]

lemma Rn_neg_two (h : ℕ) (hq : q = 2 * h) (h1 : 1 ≤ h) (j : ℕ) :
    Rn j (-2 : ZMod q) = ∑ i ∈ Finset.range (2 + 1), (2 : ℕ).choose i •
      (if i ≤ j ∧ 2 ∣ j - i then (h - 1).choose ((j - i) / 2) else 0) := by
  have hq2 : 2 ≤ q := by omega
  set H := Finset.univ.filter (fun x : ZMod q => 2 * x.val + 2 < q) with hHdef
  have hH : ∀ x ∈ H, (fun x => (-2 : ZMod q) - x) x ∉ H := by
    intro x hx
    simp only [hHdef, Finset.mem_filter, Finset.mem_univ, true_and, val_neg_two_sub hq2] at hx ⊢
    split_ifs <;> omega
  have hF : ∀ x ∈ Fset (fun x => (-2 : ZMod q) - x) H, (fun x => (-2 : ZMod q) - x) x = x := by
    intro x hx
    simp only [Fset, hHdef, Finset.mem_filter, Finset.mem_univ, true_and, val_neg_two_sub hq2]
      at hx
    have := ZMod.val_lt x
    apply ZMod.val_injective
    rw [val_neg_two_sub hq2]
    split_ifs at hx ⊢ <;> omega
  rw [Rn_eq_inv, inv_count _ (fun x => sub_sub_cancel _ _) H hH hF j,
    Finset.sum_powerset_apply_card
      (fun c => if c ≤ j ∧ 2 ∣ j - c then H.card.choose ((j - c) / 2) else 0)]
  have cH : H.card = h - 1 := by
    rw [hHdef, card_filter_val (fun v => 2 * v + 2 < q)]
    rw [show (Finset.range q).filter (fun v => 2 * v + 2 < q) = Finset.range (h - 1) by
      ext v; simp only [Finset.mem_filter, Finset.mem_range]; omega]
    simp
  have cF : (Fset (fun x => (-2 : ZMod q) - x) H).card = 2 := by
    have : Fset (fun x => (-2 : ZMod q) - x) H =
        Finset.univ.filter (fun x : ZMod q => x.val = q - 1 ∨ 2 * x.val + 2 = q) := by
      ext x
      simp only [Fset, hHdef, Finset.mem_filter, Finset.mem_univ, true_and, val_neg_two_sub hq2]
      have := ZMod.val_lt x
      split_ifs <;> omega
    rw [this, card_filter_val (fun v => v = q - 1 ∨ 2 * v + 2 = q)]
    rw [show (Finset.range q).filter (fun v => v = q - 1 ∨ 2 * v + 2 = q) = {h - 1, q - 1} by
      ext v; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
        Finset.mem_singleton]; omega]
    rw [Finset.card_pair (by omega)]
  rw [cH, cF]

lemma sum_Rn (j : ℕ) (hj : j ≤ q) :
    ∑ s : ZMod q, Rn j s = q * (j / 2 + (q - j) / 2).choose (j / 2) := by
  rcases Nat.even_or_odd' q with ⟨h, hq | hq⟩
  · have h1 : 1 ≤ h := by have := NeZero.ne q; omega
    rw [sum_Rn_even h hq, Rn_neg_one, Rn_neg_two h hq h1]
    have hq2 : q % 2 = 0 := by omega
    have hq3 : q / 2 = h := by omega
    rw [hq2, hq3]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
      Nat.choose_one_right, Nat.choose_self, zero_add, one_smul, smul_eq_mul]
    rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
    · have hm : m ≤ h := by omega
      have e1 : 2 * m / 2 + (q - 2 * m) / 2 = h := by omega
      rw [e1]
      have c1 : (0 ≤ 2 * m ∧ 2 ∣ 2 * m - 0) := ⟨by omega, by omega⟩
      have c2 : ¬ (1 ≤ 2 * m ∧ 2 ∣ 2 * m - 1) := by omega
      rw [if_pos c1, if_pos c1, if_neg c2]
      rw [show (2 * m - 0) / 2 = m by omega, show 2 * m / 2 = m by omega]
      rcases Nat.eq_zero_or_pos m with hm0 | hm0
      · subst hm0; simp [hq]; ring
      · have c3 : (2 ≤ 2 * m ∧ 2 ∣ 2 * m - 2) := ⟨by omega, by omega⟩
        rw [if_pos c3, show (2 * m - 2) / 2 = m - 1 by omega]
        obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        simp only [Nat.add_sub_cancel, Nat.choose_succ_succ', hq]
        ring
    · have hm : m + 1 ≤ h := by omega
      have e1 : (2 * m + 1) / 2 + (q - (2 * m + 1)) / 2 = h - 1 := by omega
      rw [e1]
      have c1 : ¬ (0 ≤ 2 * m + 1 ∧ 2 ∣ 2 * m + 1 - 0) := by omega
      have c2 : (1 ≤ 2 * m + 1 ∧ 2 ∣ 2 * m + 1 - 1) := ⟨by omega, by omega⟩
      have c3 : ¬ (2 ≤ 2 * m + 1 ∧ 2 ∣ 2 * m + 1 - 2) := by omega
      rw [if_neg c1, if_neg c1, if_pos c2, if_neg c3]
      rw [show (2 * m + 1 - 1) / 2 = m by omega, show (2 * m + 1) / 2 = m by omega, hq]
      ring
  · rw [sum_Rn_odd h hq, Rn_neg_one]
    have hq2 : q % 2 = 1 := by omega
    have hq3 : q / 2 = h := by omega
    rw [hq2, hq3]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
      Nat.choose_self, zero_add, one_smul]
    have e1 : j / 2 + (q - j) / 2 = h := by omega
    rw [e1]
    congr 1
    rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
    · have c1 : (0 ≤ 2 * m ∧ 2 ∣ 2 * m - 0) := ⟨by omega, by omega⟩
      have c2 : ¬ (1 ≤ 2 * m ∧ 2 ∣ 2 * m - 1) := by omega
      rw [if_pos c1, if_neg c2, show (2 * m - 0) / 2 = 2 * m / 2 by omega]
      simp
    · have c1 : ¬ (0 ≤ 2 * m + 1 ∧ 2 ∣ 2 * m + 1 - 0) := by omega
      have c2 : (1 ≤ 2 * m + 1 ∧ 2 ∣ 2 * m + 1 - 1) := ⟨by omega, by omega⟩
      rw [if_neg c1, if_pos c2, show (2 * m + 1 - 1) / 2 = (2 * m + 1) / 2 by omega]
      simp

end Base

section Z
variable {n : ℕ} [NeZero n]

lemma comb_main (k : ℕ) (hkn : k ≤ n) :
    (2 * n * gg k n : ℤ) = ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) *
      (if d ∣ k then ((n / d).choose (k / d) : ℤ) -
        n * ((k / d / 2 + (n / d - k / d) / 2).choose (k / d / 2) : ℤ) else 0) := by
  have h1 : ((AZ n k).card : ℤ) = 2 * n * gg k n := by
    rw [card_AZ, gg_eq]; push_cast; ring
  rw [← h1, card_AZ_formula]
  apply Finset.sum_congr rfl
  intro d hd
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hn0 : n ≠ 0 := NeZero.ne n
  have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)).ne'
  haveI : NeZero (n / d) := ⟨hq0⟩
  have hq : n / d ∣ n := Nat.div_dvd_of_dvd hdn
  have hnq : n / (n / d) = d := Nat.div_div_self hdn hn0
  congr 1
  rw [sum_inv hq k (fun _ => 1)]
  rw [Finset.sum_congr rfl (fun c _ => sum_inv hq k (fun T => if fZ c T = T then 1 else 0))]
  simp only [hnq]
  split_ifs with hdk
  · have e1 : ∑ U ∈ (Finset.univ : Finset (ZMod (n / d))).powersetCard (k / d), (1 : ℤ) = ((n / d).choose (k / d) : ℤ) := by
      simp [Finset.card_powersetCard, ZMod.card]
    have e2 : ∀ c : ZMod n, ∑ U ∈ Finset.univ.powersetCard (k / d),
        (if fZ c (liftQ hq U) = liftQ hq U then (1 : ℤ) else 0) =
          (Rn (k / d) (piQ hq c) : ℤ) := by
      intro c
      unfold Rn
      rw [Finset.natCast_card_filter]
      apply Finset.sum_congr rfl
      intro U _
      rw [fZ_liftQ]
      exact if_congr ⟨fun h => liftQ_inj hq h, fun h => by rw [h]⟩ rfl rfl
    rw [e1, Finset.sum_congr rfl (fun c _ => e2 c),
      sum_comp_piQ hq (fun s => (Rn (k / d) s : ℤ)), hnq]
    have e3 := sum_Rn (q := n / d) (k / d) (Nat.div_le_div_right hkn)
    rw [← Nat.cast_sum, e3]
    have hn' : (n : ℤ) = (d : ℤ) * ((n / d : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' hdn).symm
    rw [hn']
    simp only [Nat.cast_mul]
    ring
  · simp

end Z

section Arith

lemma coeff_rhs (k n : ℕ) :
    PowerSeries.coeff n (∑ d ∈ k.divisors, PowerSeries.C ((ArithmeticFunction.moebius d : ℤ) : ℚ) *
      ff (k / d) (PowerSeries.X ^ d)) =
      ∑ d ∈ k.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℚ) *
        (if d ∣ n then ffc (k / d) (n / d) else 0) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  rw [PowerSeries.coeff_C_mul, ff_expand _ d hd0, PowerSeries.coeff_expand]
  split_ifs <;> simp [coeff_ffX]

/- the arithmetic function μ·id -/
def Mf : ArithmeticFunction ℚ := ⟨fun d => ((ArithmeticFunction.moebius d : ℤ) : ℚ) * d, by simp⟩
def Pf : ArithmeticFunction ℚ := ⟨fun d => (Nat.totient d : ℚ), by simp⟩
def If : ArithmeticFunction ℚ := ⟨fun d => (d : ℚ), by simp⟩

lemma Mf_apply (d : ℕ) : Mf d = ((ArithmeticFunction.moebius d : ℤ) : ℚ) * d := rfl
lemma Pf_apply (d : ℕ) : Pf d = (Nat.totient d : ℚ) := rfl
lemma If_apply (d : ℕ) : If d = (d : ℚ) := rfl

lemma Pf_zeta : Pf * (ArithmeticFunction.zeta : ArithmeticFunction ℚ) = If := by
  ext m
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  simp only [Pf_apply, If_apply]
  rw [← Nat.cast_sum, Nat.sum_totient]

lemma Mf_If : Mf * If = 1 := by
  ext m
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => Mf a * If b)]
  simp only [Mf_apply, If_apply]
  have : ∀ i ∈ m.divisors, ((ArithmeticFunction.moebius i : ℤ) : ℚ) * (i : ℚ) * ((m / i : ℕ) : ℚ)
      = (m : ℚ) * ((ArithmeticFunction.moebius i : ℤ) : ℚ) := by
    intro i hi
    rw [Nat.cast_div (Nat.dvd_of_mem_divisors hi) (by
      exact_mod_cast (Nat.pos_of_mem_divisors hi).ne')]
    field_simp [(Nat.pos_of_mem_divisors hi).ne']
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
  have h2 := sum_moebius_divisors m
  have h3 : ∑ i ∈ m.divisors, ((ArithmeticFunction.moebius i : ℤ) : ℚ) =
      ((if m = 1 then 1 else 0 : ℤ) : ℚ) := by rw [← h2]; push_cast; rfl
  rw [h3, ArithmeticFunction.one_apply]
  split_ifs with h <;> simp [h]

lemma Mf_Pf : Mf * Pf = (ArithmeticFunction.moebius : ArithmeticFunction ℚ) := by
  calc Mf * Pf = Mf * Pf * ((ArithmeticFunction.zeta : ArithmeticFunction ℚ) *
        (ArithmeticFunction.moebius : ArithmeticFunction ℚ)) := by
          rw [ArithmeticFunction.coe_zeta_mul_coe_moebius, mul_one]
    _ = (Mf * If) * (ArithmeticFunction.moebius : ArithmeticFunction ℚ) := by
          rw [← Pf_zeta]; ring
    _ = _ := by rw [Mf_If, one_mul]

lemma dirichlet (g : ℕ) (w : ℕ → ℚ) :
    ∑ d ∈ g.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℚ) * d *
        ∑ e ∈ (g / d).divisors, (Nat.totient e : ℚ) * w (d * e) =
      ∑ d ∈ g.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℚ) * w d := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · simp
  let W : ArithmeticFunction ℚ := ⟨fun t => if t = 0 then 0 else w (g / t), by simp⟩
  have hW : ∀ t, W t = if t = 0 then 0 else w (g / t) := fun t => rfl
  have key : (Mf * (Pf * W)) g = ((ArithmeticFunction.moebius : ArithmeticFunction ℚ) * W) g := by
    rw [← mul_assoc, Mf_Pf]
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => Mf a * (Pf * W) b),
    ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => (ArithmeticFunction.moebius : ArithmeticFunction ℚ) a * W b)]
    at key
  convert key using 1
  · apply Finset.sum_congr rfl
    intro d hd
    have hdg := Nat.dvd_of_mem_divisors hd
    have hd0 := Nat.pos_of_mem_divisors hd
    simp only [Mf_apply]
    congr 1
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => Pf a * W b)]
    apply Finset.sum_congr rfl
    intro e he
    have heg := Nat.dvd_of_mem_divisors he
    have he0 := Nat.pos_of_mem_divisors he
    simp only [Pf_apply, hW]
    have hde : d * e ∣ g := by
      obtain ⟨t, ht⟩ := heg
      exact ⟨t, by rw [mul_assoc, ← ht, Nat.mul_div_cancel' hdg]⟩
    have e1 : g / d / e = g / (d * e) := Nat.div_div_eq_div_mul g d e
    have hne : g / d / e ≠ 0 := by
      rw [e1]; exact (Nat.div_pos (Nat.le_of_dvd hg hde) (Nat.mul_pos hd0 he0)).ne'
    rw [if_neg hne, e1, Nat.div_div_self hde hg.ne']
  · apply Finset.sum_congr rfl
    intro d hd
    have hdg := Nat.dvd_of_mem_divisors hd
    have hne : g / d ≠ 0 := (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)).ne'
    simp only [hW, ArithmeticFunction.intCoe_apply]
    rw [if_neg hne, Nat.div_div_self hdg hg.ne']

/- conversion of ffc -/
lemma ffc_conv (j m d : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) (hd : 1 ≤ d) :
    2 * ((d * m : ℕ) : ℚ) * ffc j m =
      d * ∑ e ∈ j.divisors, (Nat.totient e : ℚ) *
        (if e ∣ m then ((m / e).choose (j / e) : ℚ) else 0) -
      ((d * m : ℕ) : ℚ) * ((j / 2 + (m - j) / 2).choose (j / 2) : ℚ) := by
  unfold ffc
  rw [if_pos hjm]
  have hj0 : (j : ℚ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  have : (2 : ℚ) * ((d * m : ℕ) : ℚ) * (1 / 2 * (1 / (j : ℚ) * ∑ e ∈ j.divisors,
      (Nat.totient e : ℚ) * (if e ∣ (m - j) then
        ((j / e - 1 + (m - j) / e).choose (j / e - 1) : ℚ) else 0) -
      ((j / 2 + (m - j) / 2).choose (j / 2) : ℚ))) =
      ∑ e ∈ j.divisors, ((d * m : ℕ) : ℚ) / j * ((Nat.totient e : ℚ) * (if e ∣ (m - j) then
        ((j / e - 1 + (m - j) / e).choose (j / e - 1) : ℚ) else 0)) -
      ((d * m : ℕ) : ℚ) * ((j / 2 + (m - j) / 2).choose (j / 2) : ℚ) := by
    rw [← Finset.mul_sum]; field_simp
  rw [this, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  have hej := Nat.dvd_of_mem_divisors he
  have he0 := Nat.pos_of_mem_divisors he
  obtain ⟨a, rfl⟩ := hej
  have ha : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; omega
    · exact h
  by_cases hem : e ∣ m
  · obtain ⟨b, rfl⟩ := hem
    have hab : a ≤ b := Nat.le_of_mul_le_mul_left hjm he0
    have c1 : e ∣ e * b - e * a := ⟨b - a, by rw [Nat.mul_sub]⟩
    rw [if_pos c1, if_pos ⟨b, rfl⟩]
    rw [show e * a / e = a from Nat.mul_div_cancel_left a he0,
      show e * b / e = b from Nat.mul_div_cancel_left b he0,
      show (e * b - e * a) / e = b - a by rw [← Nat.mul_sub, Nat.mul_div_cancel_left _ he0]]
    rw [show a - 1 + (b - a) = b - 1 by omega]
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have key := Nat.add_one_mul_choose_eq b' a'
    have key' : ((b' + 1 : ℕ) : ℚ) * (b'.choose a' : ℚ) =
        ((b' + 1).choose (a' + 1) : ℚ) * ((a' + 1 : ℕ) : ℚ) := by exact_mod_cast key
    have ha0 : ((a' + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have he0' : (e : ℚ) ≠ 0 := by exact_mod_cast he0.ne'
    push_cast at key' ha0 ⊢
    field_simp
    linear_combination key'
  · have c1 : ¬ e ∣ m - e * a := by
      intro h; apply hem
      have := Nat.dvd_add h (dvd_mul_right e a)
      rwa [Nat.sub_add_cancel hjm] at this
    rw [if_neg c1, if_neg hem]
    simp

end Arith

theorem final_main : ∀ k : ℕ, 0 < k →
    PowerSeries.mk (fun n => (gg k n : ℚ)) =
      ∑ d ∈ k.divisors, PowerSeries.C ((ArithmeticFunction.moebius d : ℤ) : ℚ) *
        ff (k / d) (PowerSeries.X ^ d) := by
  intro k hk
  ext n
  rw [coeff_rhs, PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n k with hnk | hnk
  · -- both sides vanish
    have h0 : gg k n = 0 := by
      unfold gg
      rw [Finset.powersetCard_eq_empty.2 (by simpa using hnk)]
      simp
    rw [h0, Nat.cast_zero]
    symm
    apply Finset.sum_eq_zero
    intro d hd
    split_ifs with hdn
    · have hdk := Nat.dvd_of_mem_divisors hd
      have hd0 := Nat.pos_of_mem_divisors hd
      have : n / d < k / d := Nat.div_lt_div_of_lt_of_dvd hdk hnk
      unfold ffc
      rw [if_neg (by omega)]
      simp
    · simp
  · have hn : n ≠ 0 := by omega
    haveI : NeZero n := ⟨hn⟩
    have h2n : (2 * (n : ℚ)) ≠ 0 := by positivity
    apply mul_left_cancel₀ h2n
    have hc := comb_main k hnk
    have hc' : (2 * (n : ℚ)) * (gg k n : ℚ) = ((2 * n * gg k n : ℤ) : ℚ) := by push_cast; ring
    rw [hc', hc]
    set g := Nat.gcd n k with hg
    have hg0 : g ≠ 0 := Nat.gcd_ne_zero_left hn
    -- rewrite both sides as sums over divisors of g
    have sL : ∀ F : ℕ → ℚ, ∑ d ∈ n.divisors, (if d ∣ k then F d else 0) =
        ∑ d ∈ g.divisors, F d := by
      intro F
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, hg, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨⟨h1, h2⟩, hg0⟩
      · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨⟨h1, hn⟩, h2⟩
    have sR : ∀ F : ℕ → ℚ, ∑ d ∈ k.divisors, (if d ∣ n then F d else 0) =
        ∑ d ∈ g.divisors, F d := by
      intro F
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, hg, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨⟨h2, h1⟩, hg0⟩
      · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨⟨h2, (by omega)⟩, h1⟩
    push_cast
    rw [Finset.mul_sum]
    simp only [mul_ite, mul_zero]
    rw [sL (fun d => ((ArithmeticFunction.moebius d : ℤ) : ℚ) *
        (((n / d).choose (k / d) : ℚ) - n * ((k / d / 2 + (n / d - k / d) / 2).choose (k / d / 2) : ℚ))),
      sR (fun d => 2 * (n : ℚ) * (((ArithmeticFunction.moebius d : ℤ) : ℚ) * ffc (k / d) (n / d)))]
    -- now convert ffc terms
    have conv : ∀ d ∈ g.divisors, 2 * (n : ℚ) * (((ArithmeticFunction.moebius d : ℤ) : ℚ) *
        ffc (k / d) (n / d)) =
        ((ArithmeticFunction.moebius d : ℤ) : ℚ) * d *
          ∑ e ∈ (g / d).divisors, (Nat.totient e : ℚ) *
            ((n / (d * e)).choose (k / (d * e)) : ℚ) -
        ((ArithmeticFunction.moebius d : ℤ) : ℚ) *
          (n * ((k / d / 2 + (n / d - k / d) / 2).choose (k / d / 2) : ℚ)) := by
      intro d hd
      have hdg := Nat.dvd_of_mem_divisors hd
      have hd0 := Nat.pos_of_mem_divisors hd
      have hdn : d ∣ n := hdg.trans (Nat.gcd_dvd_left n k)
      have hdk : d ∣ k := hdg.trans (Nat.gcd_dvd_right n k)
      have hkd : 1 ≤ k / d := Nat.div_pos (Nat.le_of_dvd hk hdk) hd0
      have hkn' : k / d ≤ n / d := Nat.div_le_div_right hnk
      have e0 : ((d * (n / d) : ℕ) : ℚ) = n := by rw [Nat.mul_div_cancel' hdn]
      have := ffc_conv (k / d) (n / d) d hkd hkn' hd0
      rw [e0] at this
      rw [show 2 * (n : ℚ) * (((ArithmeticFunction.moebius d : ℤ) : ℚ) * ffc (k / d) (n / d)) =
        ((ArithmeticFunction.moebius d : ℤ) : ℚ) * (2 * n * ffc (k / d) (n / d)) by ring, this]
      have hsum : ∑ e ∈ (k / d).divisors, (Nat.totient e : ℚ) *
          (if e ∣ n / d then ((n / d / e).choose (k / d / e) : ℚ) else 0) =
          ∑ e ∈ (g / d).divisors, (Nat.totient e : ℚ) * ((n / (d * e)).choose (k / (d * e)) : ℚ) := by
        simp only [mul_ite, mul_zero]
        rw [← Finset.sum_filter]
        have hgd : g / d = Nat.gcd (n / d) (k / d) := by rw [Nat.gcd_div hdn hdk, hg]
        have hgd0 : g / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hg0) hdg) hd0).ne'
        apply Finset.sum_congr
        · ext e
          simp only [Finset.mem_filter, Nat.mem_divisors, hgd, Nat.dvd_gcd_iff]
          rw [hgd] at hgd0
          constructor
          · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨⟨h2, h1⟩, hgd0⟩
          · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨⟨h2, (by omega)⟩, h1⟩
        · intro e _
          rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
      rw [hsum]; ring
    rw [Finset.sum_congr rfl conv, Finset.sum_sub_distrib,
      dirichlet g (fun t => ((n / t).choose (k / t) : ℚ))]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    ring

end OMA.S_oeis_a032250

theorem OMA.solution : type_of% @OMA.S_oeis_a032250.main := by
  exact OMA.S_oeis_a032250.final_main
