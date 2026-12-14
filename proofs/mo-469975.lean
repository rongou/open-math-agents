import OMAStatements.S_mo_469975
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_469975

theorem mem_T_aux (A : Finset ℕ) (t : ℕ × ℕ × ℕ) :
    t ∈ threeAPSet A ↔ t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.2.2 ∈ A ∧ t.1 + t.2.2 = 2 * t.2.1 := by
  simp [threeAPSet, Finset.mem_product, and_assoc]

theorem card_le_T_aux (A : Finset ℕ) : A.card ≤ (threeAPSet A).card := by
  apply Finset.card_le_card_of_injOn (fun x => (x, x, x))
  · intro x hx
    simp only [Finset.mem_coe] at hx ⊢
    rw [mem_T_aux]
    exact ⟨hx, hx, hx, by ring⟩
  · intro x _ y _ h
    simpa using h

theorem T_le_sq_aux (A : Finset ℕ) : (threeAPSet A).card ≤ A.card ^ 2 := by
  rw [sq, ← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun t => (t.1, t.2.2))
  · intro t ht
    simp only [Finset.mem_coe, mem_T_aux] at ht
    simp only [Finset.mem_coe, Finset.mem_product]
    exact ⟨ht.1, ht.2.2.1⟩
  · rintro ⟨x, y, z⟩ h1 ⟨x', y', z'⟩ h2 h
    simp only [Finset.mem_coe, mem_T_aux] at h1 h2
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, ?_, rfl⟩
    omega

theorem T_even_aux (A : Finset ℕ) : Even ((threeAPSet A).card - A.card) := by
  have h1 := Finset.card_filter_add_card_filter_not (s := threeAPSet A) (fun t => t.1 = t.2.2)
  have h2 := Finset.card_filter_add_card_filter_not (s := (threeAPSet A).filter (fun t => ¬ t.1 = t.2.2))
    (fun t => t.1 < t.2.2)
  have hd : ((threeAPSet A).filter (fun t => t.1 = t.2.2)).card = A.card := by
    symm
    apply Finset.card_nbij (fun x => (x, x, x))
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, mem_T_aux] at hx ⊢
      exact ⟨⟨hx, hx, hx, by ring⟩, by simp⟩
    · intro x _ y _ h
      simpa using h
    · rintro ⟨x, y, z⟩ h
      simp only [Finset.mem_coe, Finset.mem_filter, mem_T_aux] at h
      obtain ⟨⟨hx, -, -, he⟩, rfl⟩ := h
      refine ⟨x, hx, ?_⟩
      simp only [Prod.mk.injEq, true_and, and_true]
      omega
  have hs : (((threeAPSet A).filter (fun t => ¬ t.1 = t.2.2)).filter (fun t => t.1 < t.2.2)).card =
      (((threeAPSet A).filter (fun t => ¬ t.1 = t.2.2)).filter (fun t => ¬ t.1 < t.2.2)).card := by
    apply Finset.card_nbij' (fun t => (t.2.2, t.2.1, t.1)) (fun t => (t.2.2, t.2.1, t.1))
    · rintro ⟨x, y, z⟩ h
      simp only [Finset.mem_coe, Finset.mem_filter, mem_T_aux] at h ⊢
      refine ⟨⟨⟨h.1.1.2.2.1, h.1.1.2.1, h.1.1.1, by omega⟩, by omega⟩, by omega⟩
    · rintro ⟨x, y, z⟩ h
      simp only [Finset.mem_coe, Finset.mem_filter, mem_T_aux] at h ⊢
      refine ⟨⟨⟨h.1.1.2.2.1, h.1.1.2.1, h.1.1.1, by omega⟩, by omega⟩, by omega⟩
    · rintro ⟨x, y, z⟩ _
      rfl
    · rintro ⟨x, y, z⟩ _
      rfl
  refine ⟨(((threeAPSet A).filter (fun t => ¬ t.1 = t.2.2)).filter (fun t => t.1 < t.2.2)).card, ?_⟩
  omega

theorem dvd_aux (a q X x y z : ℕ) (h : (x, y, z) ∈ threeAPSet (primesInAP a q X))
    (hxy : x ≤ y) :
    q ∣ (y - x) ∧ q ∣ (z - y) ∧ (2 < x → Nat.lcm 2 q ∣ (y - x)) := by
  simp only [mem_T_aux, primesInAP, Finset.mem_filter, Finset.mem_Icc] at h
  obtain ⟨⟨⟨_, _⟩, hpx, hx⟩, ⟨⟨_, _⟩, hpy, hy⟩, ⟨⟨_, _⟩, hpz, hz⟩, he⟩ := h
  have hyz : y ≤ z := by omega
  have d1 : q ∣ y - x := (Nat.modEq_iff_dvd' hxy).mp (hx.trans hy.symm)
  refine ⟨d1, (Nat.modEq_iff_dvd' hyz).mp (hy.trans hz.symm), ?_⟩
  intro h2
  apply Nat.lcm_dvd _ d1
  have ox := hpx.eq_one_or_self_of_dvd 2
  have oy := hpy.eq_one_or_self_of_dvd 2
  have ex : x % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · have := ox (Nat.dvd_of_mod_eq_zero h); omega
    · exact h
  have ey : y % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one y with h | h
    · have := oy (Nat.dvd_of_mod_eq_zero h); omega
    · exact h
  omega

theorem affine_iff_aux (q r x y z : ℕ) (hq : 0 < q) :
    (q * x + r) + (q * z + r) = 2 * (q * y + r) ↔ x + z = 2 * y := by
  constructor
  · intro h
    have : q * (x + z) = q * (2 * y) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hq this
  · intro h
    have : q * (x + z) = q * (2 * y) := by rw [h]
    linarith

theorem affine_iff4_aux (q r a b c d : ℕ) (hq : 0 < q) :
    (q * a + r) + (q * b + r) = (q * c + r) + (q * d + r) ↔ a + b = c + d := by
  constructor
  · intro h
    have : q * (a + b) = q * (c + d) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hq this
  · intro h
    have : q * (a + b) = q * (c + d) := by rw [h]
    linarith

theorem affine_inj_aux (q r x y : ℕ) (hq : 0 < q) (h : q * x + r = q * y + r) : x = y :=
  Nat.eq_of_mul_eq_mul_left hq (by omega)

theorem T_image_aux (q r : ℕ) (hq : 0 < q) (C : Finset ℕ) :
    (threeAPSet (C.image (fun m => q * m + r))).card = (threeAPSet C).card := by
  symm
  apply Finset.card_nbij (fun t => (q * t.1 + r, q * t.2.1 + r, q * t.2.2 + r))
  · rintro ⟨x, y, z⟩ h
    simp only [Finset.mem_coe, mem_T_aux, Finset.mem_image] at h ⊢
    exact ⟨⟨x, h.1, rfl⟩, ⟨y, h.2.1, rfl⟩, ⟨z, h.2.2.1, rfl⟩,
      (affine_iff_aux q r x y z hq).mpr h.2.2.2⟩
  · rintro ⟨x, y, z⟩ _ ⟨x', y', z'⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨affine_inj_aux q r _ _ hq h.1, affine_inj_aux q r _ _ hq h.2.1,
      affine_inj_aux q r _ _ hq h.2.2⟩
  · rintro ⟨x, y, z⟩ h
    simp only [Finset.mem_coe, mem_T_aux, Finset.mem_image] at h
    obtain ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, ⟨z, hz, rfl⟩, he⟩ := h
    refine ⟨(x, y, z), ?_, rfl⟩
    simp only [Finset.mem_coe, mem_T_aux]
    exact ⟨hx, hy, hz, (affine_iff_aux q r x y z hq).mp he⟩

theorem E_image_aux (q r : ℕ) (hq : 0 < q) (C : Finset ℕ) :
    additiveEnergy (C.image (fun m => q * m + r)) = additiveEnergy C := by
  unfold additiveEnergy
  symm
  apply Finset.card_nbij
    (fun t => (q * t.1 + r, q * t.2.1 + r, q * t.2.2.1 + r, q * t.2.2.2 + r))
  · rintro ⟨a, b, c, d⟩ h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_image] at h ⊢
    exact ⟨⟨⟨a, h.1.1, rfl⟩, ⟨b, h.1.2.1, rfl⟩, ⟨c, h.1.2.2.1, rfl⟩, ⟨d, h.1.2.2.2, rfl⟩⟩,
      (affine_iff4_aux q r a b c d hq).mpr h.2⟩
  · rintro ⟨a, b, c, d⟩ _ ⟨a', b', c', d'⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨affine_inj_aux q r _ _ hq h.1, affine_inj_aux q r _ _ hq h.2.1,
      affine_inj_aux q r _ _ hq h.2.2.1, affine_inj_aux q r _ _ hq h.2.2.2⟩
  · rintro ⟨a, b, c, d⟩ h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_image] at h
    obtain ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, ⟨c, hc, rfl⟩, ⟨d, hd, rfl⟩⟩, he⟩ := h
    refine ⟨(a, b, c, d), ?_, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨ha, hb, hc, hd⟩, (affine_iff4_aux q r a b c d hq).mp he⟩

theorem primes_image_aux (a q X : ℕ) (hq : 0 < q) :
    primesInAP a q X = (compressedPrimes a q X).image (fun m => q * m + a % q) := by
  ext p
  simp only [compressedPrimes, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · intro hp
    have hp' := hp
    simp only [primesInAP, Finset.mem_filter, Finset.mem_Icc] at hp'
    have hpq : q * (p / q) + a % q = p := by
      rw [← hp'.2.2]
      exact Nat.div_add_mod p q
    refine ⟨p / q, ⟨?_, by rw [hpq]; exact hp⟩, hpq⟩
    have := Nat.div_le_self p q
    omega
  · rintro ⟨m, ⟨_, hm⟩, rfl⟩
    exact hm

theorem castEq_aux (N m n : ℕ) (hm : m < N) (hn : n < N) :
    ((m : ZMod N) = (n : ZMod N)) ↔ m = n := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn]

theorem T_conv_aux (N : ℕ) (A : Finset ℕ) (hA : ∀ x ∈ A, 2 * x < N) :
    ((threeAPSet A).card : ℤ) = ∑ y ∈ A, sumConv N A (2 * (y : ZMod N)) := by
  have h1 : (threeAPSet A).card =
      ∑ y ∈ A, ((A ×ˢ A).filter (fun p => p.1 + p.2 = 2 * y)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun t => t.2.1) (t := A)]
    · apply Finset.sum_congr rfl
      intro y _
      apply Finset.card_nbij' (fun t => (t.1, t.2.2)) (fun p => (p.1, y, p.2))
      · rintro ⟨x, y', z⟩ h
        simp only [Finset.mem_coe, Finset.mem_filter, mem_T_aux, Finset.mem_product] at h ⊢
        obtain ⟨⟨hx, -, hz, he⟩, rfl⟩ := h
        exact ⟨⟨hx, hz⟩, he⟩
      · rintro ⟨x, z⟩ h
        simp only [Finset.mem_coe, Finset.mem_filter, mem_T_aux, Finset.mem_product] at h ⊢
        exact ⟨⟨h.1.1, by assumption, h.1.2, h.2⟩, trivial⟩
      · rintro ⟨x, y', z⟩ h
        simp only [Finset.mem_coe, Finset.mem_filter] at h
        simp only [h.2]
      · rintro ⟨x, z⟩ _
        rfl
    · rintro ⟨x, y, z⟩ h
      simp only [Finset.mem_coe, mem_T_aux] at h ⊢
      exact h.2.1
  rw [h1, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro y hy
  unfold sumConv
  congr 2
  apply Finset.filter_congr
  rintro ⟨x, z⟩ hp
  simp only [Finset.mem_product] at hp
  have e : (2 : ZMod N) * (y : ZMod N) = ((2 * y : ℕ) : ZMod N) := by push_cast; ring
  rw [e, castEq_aux N _ _ (by have := hA x hp.1; have := hA z hp.2; omega) (hA y hy)]

theorem E_conv_aux (N : ℕ) [NeZero N] (A : Finset ℕ) (hA : ∀ x ∈ A, 2 * x < N) :
    (additiveEnergy A : ℤ) = ∑ s : ZMod N, (sumConv N A s) ^ 2 := by
  unfold additiveEnergy sumConv
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun t => ((t.1 + t.2.1 : ℕ) : ZMod N)) (t := Finset.univ) (fun _ _ => by simp)]
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [sq, ← Nat.cast_mul, ← Finset.card_product]
  congr 1
  apply Finset.card_nbij' (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))
    (fun p => (p.1.1, p.1.2, p.2.1, p.2.2))
  · rintro ⟨a, b, c, d⟩ h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h ⊢
    obtain ⟨⟨⟨ha, hb, hc, hd⟩, he⟩, hs⟩ := h
    refine ⟨⟨⟨ha, hb⟩, hs⟩, ⟨hc, hd⟩, ?_⟩
    rw [← he]
    exact hs
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h ⊢
    obtain ⟨⟨⟨ha, hb⟩, hs⟩, ⟨hc, hd⟩, hs'⟩ := h
    refine ⟨⟨⟨ha, hb, hc, hd⟩, ?_⟩, hs⟩
    have ha' := hA a ha
    have hb' := hA b hb
    have hc' := hA c hc
    have hd' := hA d hd
    exact (castEq_aux N _ _ (by omega) (by omega)).mp (hs.trans hs'.symm)
  · rintro ⟨a, b, c, d⟩ _
    rfl
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ _
    rfl

theorem CS_aux (N : ℕ) [NeZero N] (A : Finset ℕ) (hA : ∀ x ∈ A, 2 * x < N) :
    ((threeAPSet A).card : ℤ) ^ 2 ≤ (A.card : ℤ) * (additiveEnergy A : ℤ) := by
  rw [T_conv_aux N A hA, E_conv_aux N A hA]
  have hinj : Set.InjOn (fun y : ℕ => 2 * (y : ZMod N)) A := by
    intro x hx y hy h
    simp only at h
    have e : ∀ w : ℕ, (2 : ZMod N) * (w : ZMod N) = ((2 * w : ℕ) : ZMod N) := by
      intro w; push_cast; ring
    rw [e, e, castEq_aux N _ _ (hA x hx) (hA y hy)] at h
    omega
  calc (∑ y ∈ A, sumConv N A (2 * (y : ZMod N))) ^ 2
      ≤ (A.card : ℤ) * ∑ y ∈ A, (sumConv N A (2 * (y : ZMod N))) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ (A.card : ℤ) * ∑ s : ZMod N, (sumConv N A s) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        rw [← Finset.sum_image (f := fun s => (sumConv N A s) ^ 2) hinj]
        exact Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)

end OMA.S_mo_469975

open OMA.S_mo_469975 in
theorem OMA.solution : type_of% @OMA.S_mo_469975.main := by
  refine ⟨⟨fun A => ⟨card_le_T_aux A, T_le_sq_aux A, T_even_aux A⟩, dvd_aux⟩, ?_, ?_, ?_⟩
  · intro a q X hq
    rw [primes_image_aux a q X hq]
    exact ⟨T_image_aux q _ hq _, E_image_aux q _ hq _⟩
  · intro N _ A hA
    exact ⟨T_conv_aux N A hA, E_conv_aux N A hA⟩
  · intro N _ A hA
    exact CS_aux N A hA
