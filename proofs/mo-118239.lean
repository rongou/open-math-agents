import OMAStatements.S_mo_118239

open OMA.S_mo_118239

theorem OMA.solution : type_of% @OMA.S_mo_118239.main := by
  classical
  intro p t hp ht htp
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  let A := interval p t
  let B := A.image (fun a => a⁻¹)
  have hA : A.card = t := by
    change ((Finset.Icc 1 t).image fun a : ℕ => (a : ZMod p)).card = t
    rw [Finset.card_image_of_injOn, Nat.card_Icc]
    · omega
    · intro x hx y hy he
      have hx' := (Finset.mem_Icc.mp hx).2
      have hy' := (Finset.mem_Icc.mp hy).2
      have h := congrArg ZMod.val he
      rw [ZMod.val_natCast_of_lt (lt_of_le_of_lt hx' htp),
        ZMod.val_natCast_of_lt (lt_of_le_of_lt hy' htp)] at h
      exact h
  have hB : B.card = t := by
    rw [show B = A.image (fun a => a⁻¹) from rfl,
      Finset.card_image_of_injective _ inv_injective, hA]
  have ha0 : (0 : ZMod p) ∉ A := by
    intro h
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp h
    obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha
    have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (lt_of_le_of_lt ha2 htp), ZMod.val_zero] at hv
    omega
  have hb0 : (0 : ZMod p) ∉ B := by
    intro h
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp h
    exact ha0 ((inv_eq_zero.mp he) ▸ ha)
  have hu : (A ∪ B).card ≤ p - 1 := by
    calc
      (A ∪ B).card ≤ (Finset.univ.erase (0 : ZMod p)).card := by
        apply Finset.card_le_card
        intro a ha
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        rintro rfl
        exact (Finset.mem_union.mp ha).elim ha0 hb0
      _ = p - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hI : inversePairs p t = A ∩ B := by
    ext a
    change (a ∈ A.filter (fun x => x⁻¹ ∈ A)) ↔ a ∈ A ∩ B
    rw [Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨ha, hi⟩
      exact ⟨ha, Finset.mem_image.mpr ⟨a⁻¹, hi, inv_inv a⟩⟩
    · rintro ⟨ha, hb⟩
      obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hb
      refine ⟨ha, ?_⟩
      rw [← he, inv_inv]
      exact hb
  have hone : (1 : ZMod p) ∈ A := by
    exact Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, ht⟩, Nat.cast_one⟩
  have hnon : 1 ≤ (inversePairs p t).card := by
    rw [Finset.one_le_card]
    exact ⟨1, Finset.mem_filter.mpr ⟨hone, by simpa using hone⟩⟩
  have hc := Finset.card_union_add_card_inter A B
  rw [hA, hB, ← hI] at hc
  exact max_le hnon (by omega)
