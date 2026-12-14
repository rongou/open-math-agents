import OMAReductions.R_arxiv_2011_07386_R1

theorem OMA.solution : OMA.R_arxiv_2011_07386_R1.H2 := by
  intro z p r hz hp hr hd
  by_cases hn : z.norm.natAbs = 0
  · simp [hn]
  have h := (show z ∣ (z.norm : ℤ√2) from ⟨star z, Zsqrtd.norm_eq_mul_conj z⟩).trans (map_dvd (Int.castRingHom (ℤ√2)) (Int.dvd_natAbs.2 dvd_rfl))
  simp only [eq_intCast, Int.cast_natCast] at h
  rw [← Nat.prod_primeFactorsList hn, Nat.cast_list_prod, hz.dvd_prod_iff] at h
  obtain ⟨_, hm, w, hw⟩ := h
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
  have hq := Nat.prime_of_mem_primeFactorsList hq
  let φ : ℤ√2 →+* ZMod p := Zsqrtd.lift ⟨(r : ZMod p), by simpa [pow_two, sub_eq_zero] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hr⟩
  have hφ : φ z = 0 := by simpa [φ, Zsqrtd.lift_apply_apply, mul_comm] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hd
  obtain rfl := ((Nat.dvd_prime hq).1 ((ZMod.natCast_eq_zero_iff q p).1 (by simpa [hφ] using congrArg φ hw))).resolve_left hp.ne_one
  exact Nat.le_of_dvd (pow_pos hq.pos _) ⟨w.norm.natAbs, by simpa [pow_two, Int.natAbs_mul] using congrArg (fun x : ℤ√2 => x.norm.natAbs) hw⟩
