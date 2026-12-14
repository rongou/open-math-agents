import OMAReductions.R_oeis_a103794_R2

open Finset OMA.R_oeis_a103794_R2 in
theorem OMA.solution : OMA.R_oeis_a103794_R2.H1 := by
  intro p q hp _
  classical
  rw [card_bij' (t := primitiveRoots p (ZMod q)) (fun x _ => 1 + x⁻¹) (fun z _ => (z - 1)⁻¹)
    (fun x hx => (mem_primitiveRoots hp.pos).2 (root_to_primitive hp (mem_filter.1 hx).2))
    (fun z hz => mem_filter.2 ⟨mem_univ _, (ratio_pow (inv_ne_zero (sub_ne_zero.2 (((mem_primitiveRoots hp.pos).1 hz).ne_one hp.one_lt)))).2 (by simpa using ((mem_primitiveRoots hp.pos).1 hz).pow_eq_one)⟩)
    (by simp) (by simp)]
  split_ifs with hd
  · obtain ⟨u, hu⟩ := card_pos.1 ((IsCyclic.card_orderOf_eq_totient (α := (ZMod q)ˣ) (by simpa only [ZMod.card_units] using hd)).symm ▸ Nat.totient_pos.2 hp.pos)
    exact ((orderOf_units.trans (mem_filter.1 hu).2) ▸ IsPrimitiveRoot.orderOf (u : ZMod q)).card_primitiveRoots.trans (Nat.totient_prime hp)
  · refine card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun z hz => ?_)
    have hpr := (mem_primitiveRoots hp.pos).1 hz
    exact hd (hpr.eq_orderOf ▸ ZMod.orderOf_dvd_card_sub_one fun h => by simp [h] at hpr; simpa [hp.ne_zero] using hpr.pow_eq_one)
