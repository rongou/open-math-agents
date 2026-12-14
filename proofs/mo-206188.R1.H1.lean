import OMAReductions.R_mo_206188_R1

-- Step mo-206188.R1.H1: hypothesis H1 of reduction mo-206188.R1
-- Credit: @scipher888 (reduction by @LordMike)

theorem OMA.solution : OMA.R_mo_206188_R1.H1 := by
  intro G _ _ H hN huniq
  classical
  have : Fintype G := Fintype.ofFinite G
  let Q := G ⧸ H
  have : Fintype Q := Fintype.ofFinite Q
  let π : G →* Q := QuotientGroup.mk' H
  have hπ_surj : Function.Surjective π := QuotientGroup.mk'_surjective H
  have hπ_one : ∀ h ∈ H, π h = 1 := fun h hh => (QuotientGroup.eq_one_iff h).mpr hh
  -- Step 1: Correspondence of orders: Nat.card (A.comap π) = Nat.card H * Nat.card A
  have hcard_comap : ∀ A : Subgroup Q, Nat.card (A.comap π) = Nat.card H * Nat.card A := by
    intro A
    let K := A.comap π
    let f : K →* A :=
      { toFun := fun x => ⟨π x.1, x.2⟩
        map_one' := Subtype.ext (map_one π)
        map_mul' := fun x y => Subtype.ext (map_mul π x.1 y.1) }
    have hf_surj : Function.Surjective f := by
      rintro ⟨a, ha⟩
      obtain ⟨g, rfl⟩ := hπ_surj a
      exact ⟨⟨g, ha⟩, rfl⟩
    have hker : Nat.card f.ker = Nat.card H := by
      refine Nat.card_congr
        { toFun := fun x => ⟨x.1.1, by
            have hx : π x.1.1 = 1 := congrArg Subtype.val x.2
            exact (QuotientGroup.eq_one_iff x.1.1).mp hx⟩
          invFun := fun h => ⟨⟨h.1, by
            show π h.1 ∈ A
            rw [hπ_one h.1 h.2]
            exact A.one_mem⟩, Subtype.ext (hπ_one h.1 h.2)⟩
          left_inv := fun x => Subtype.ext (Subtype.ext rfl)
          right_inv := fun h => Subtype.ext rfl }
    have hlag := Subgroup.card_mul_index f.ker
    have hidx : f.ker.index = Nat.card A := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj)
    rw [hker, hidx] at hlag
    exact hlag.symm
  -- Step 2: Uniqueness of subgroups of a given order in Q = G ⧸ H
  have huniq_Q : ∀ A B : Subgroup Q, Nat.card A = Nat.card B → A = B := by
    intro A B hAB
    have hHA : H ≤ A.comap π := fun h hh => by
      show π h ∈ A
      rw [hπ_one h hh]
      exact A.one_mem
    have hHB : H ≤ B.comap π := fun h hh => by
      show π h ∈ B
      rw [hπ_one h hh]
      exact B.one_mem
    have hKL : A.comap π = B.comap π :=
      huniq (A.comap π) (B.comap π) hHA hHB (by rw [hcard_comap, hcard_comap, hAB])
    have hmapA : (A.comap π).map π = A := Subgroup.map_comap_eq_self_of_surjective hπ_surj A
    have hmapB : (B.comap π).map π = B := Subgroup.map_comap_eq_self_of_surjective hπ_surj B
    rw [← hmapA, ← hmapB, hKL]
  -- Step 3: For each d, at most φ(d) elements of Q have order d
  have hord_le : ∀ d : ℕ, (Finset.univ.filter (fun q : Q => orderOf q = d)).card ≤ d.totient := by
    intro d
    set S := Finset.univ.filter (fun q : Q => orderOf q = d)
    by_cases hne : S.Nonempty
    · obtain ⟨q₀, hq₀⟩ := hne
      have hd : orderOf q₀ = d := (Finset.mem_filter.mp hq₀).2
      have hd_pos : 0 < d := hd ▸ orderOf_pos q₀
      let C := (Finset.range d).filter (fun k => d.Coprime k)
      have hC_card : C.card = d.totient := by
        simpa [C] using (Nat.totient_eq_card_coprime d).symm
      have hsub : S ⊆ C.image (fun k => q₀ ^ k) := by
        intro q hq
        have hqd : orderOf q = d := (Finset.mem_filter.mp hq).2
        have hzeq : Subgroup.zpowers q = Subgroup.zpowers q₀ :=
          huniq_Q _ _ (by rw [Nat.card_zpowers, Nat.card_zpowers, hqd, hd])
        have hmem : q ∈ Subgroup.zpowers q₀ := hzeq ▸ Subgroup.mem_zpowers q
        obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hmem
        have hzpow : q₀ ^ z = q₀ ^ (z % (d : ℤ)).toNat := by
          have hmod : z = (d : ℤ) * (z / (d : ℤ)) + z % (d : ℤ) := (Int.mul_ediv_add_emod z d).symm
          have hnn : 0 ≤ z % (d : ℤ) := Int.emod_nonneg z (by omega)
          have hqd1 : q₀ ^ (d : ℤ) = 1 := by rw [zpow_natCast, ← hd, pow_orderOf_eq_one]
          conv_lhs => rw [hmod, zpow_add, zpow_mul, hqd1, one_zpow, one_mul,
            ← Int.toNat_of_nonneg hnn, zpow_natCast]
        set k := (z % (d : ℤ)).toNat
        have hk_lt : k < d := by
          have hlt := Int.emod_lt_of_pos z (show (0 : ℤ) < d by omega)
          omega
        have hk_ord : orderOf (q₀ ^ k) = d := by rwa [← hzpow]
        have hk_cop : d.Coprime k := by
          rw [orderOf_pow, hd] at hk_ord
          have hg_pos : 0 < d.gcd k := Nat.gcd_pos_of_pos_left k hd_pos
          have hg_dvd : d.gcd k ∣ d := Nat.gcd_dvd_left d k
          have hmul : d.gcd k * (d / d.gcd k) = d := Nat.mul_div_cancel' hg_dvd
          rw [hk_ord] at hmul
          have hg1 : d.gcd k = 1 := by nlinarith
          exact hg1
        rw [Finset.mem_image]
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, hk_cop⟩, hzpow.symm⟩
      calc S.card ≤ (C.image (fun k => q₀ ^ k)).card := Finset.card_le_card hsub
        _ ≤ C.card := Finset.card_image_le
        _ = d.totient := hC_card
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  -- Step 4: Totient sum forces an element q ∈ Q of order |Q|
  set n := Fintype.card Q
  have hn_pos : 0 < n := Fintype.card_pos
  have hsum_eq : ∑ d ∈ n.divisors, (Finset.univ.filter (fun q : Q => orderOf q = d)).card =
      ∑ d ∈ n.divisors, d.totient := by
    rw [Nat.sum_totient n]
    have hfib := Finset.card_eq_sum_card_fiberwise (f := fun q : Q => orderOf q)
      (s := Finset.univ) (t := n.divisors) (fun q _ =>
        Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨orderOf_dvd_card, hn_pos.ne'⟩))
    simpa [n] using hfib.symm
  have hall_eq := (Finset.sum_eq_sum_iff_of_le (fun d _ => hord_le d)).mp hsum_eq
  have hn_mem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, hn_pos.ne'⟩
  have hcard_n : (Finset.univ.filter (fun q : Q => orderOf q = n)).card = n.totient :=
    hall_eq n hn_mem
  have hpos_n : 0 < (Finset.univ.filter (fun q : Q => orderOf q = n)).card := by
    rw [hcard_n]
    exact Nat.totient_pos.mpr hn_pos
  obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos_n
  have hqn : orderOf q = n := (Finset.mem_filter.mp hq).2
  -- Step 5: Lift q = π g and deduce H ⊔ zpowers g = ⊤
  obtain ⟨g, rfl⟩ := hπ_surj q
  refine ⟨g, ?_⟩
  rw [eq_top_iff]
  intro y _
  have hzq_top : Subgroup.zpowers (π g) = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hqn, Nat.card_eq_fintype_card]
  have hy_mem : π y ∈ Subgroup.zpowers (π g) := by
    rw [hzq_top]; trivial
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hy_mem
  have hH_mem : y * (g ^ k)⁻¹ ∈ H := by
    rw [← QuotientGroup.eq_one_iff]
    show π (y * (g ^ k)⁻¹) = 1
    rw [map_mul, map_inv, map_zpow, hk, mul_inv_cancel]
  have hdecomp : y = (y * (g ^ k)⁻¹) * g ^ k := by group
  rw [hdecomp]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hH_mem)
    (Subgroup.mem_sup_right (Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩))
