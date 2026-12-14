import OMAStatements.S_mo_285750

open OMA.S_mo_285750

theorem OMA.solution : type_of% @OMA.S_mo_285750.main := by
  intro p hp h2 a ha
  refine ⟨ZMod.gauss_lemma h2 ha, ?_⟩
  classical
  let G := (ZMod p)ˣ
  let f : G →* Equiv.Perm G :=
    { toFun := Equiv.mulLeft
      map_one' := by ext x; simp
      map_mul' := by intro x y; ext z; simp [Equiv.Perm.mul_apply, mul_assoc] }
  let s : G →* ℤˣ := Equiv.Perm.sign.comp f
  let c : G →* ℤˣ := (quadraticChar (ZMod p)).toUnitHom
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hc2 : ringChar (ZMod p) ≠ 2 := by simpa [ZMod.ringChar_zmod_n] using h2
  obtain ⟨b, hb⟩ := quadraticChar_exists_neg_one' hc2
  have hcb : c b = -1 := by
    apply Units.ext
    change (↑((quadraticChar (ZMod p)).toUnitHom b) : ℤ) = -1
    rw [MulChar.coe_toUnitHom]
    exact hb
  have hcg : c g = -1 := by
    rcases Int.units_eq_one_or (c g) with h | h
    · obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg b)
      rw [← hn, map_zpow, h, one_zpow] at hcb
      have := congrArg (fun x : ℤˣ => (x : ℤ)) hcb
      norm_num at this
    · exact h
  have hg1 : g ≠ 1 := by
    intro h
    rw [h, map_one] at hcg
    have := congrArg (fun x : ℤˣ => (x : ℤ)) hcg
    norm_num at this
  have hcyc : Equiv.Perm.IsCycle (f g) := by
    refine ⟨1, ?_, ?_⟩
    · simpa [f] using hg1
    · intro y hy
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg y)
      refine ⟨n, ?_⟩
      rw [← map_zpow]
      simpa [f] using hn
  have hsupp : (f g).support = Finset.univ := by
    ext x
    simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
    change g * x ≠ x
    intro h
    apply hg1
    exact mul_right_cancel (h.trans (one_mul x).symm)
  have hcard : Fintype.card G = p - 1 := ZMod.card_units p
  have hodd := hp.out.odd_of_ne_two h2
  have heven : Even (p - 1) := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k, by omega⟩
  have hsg : s g = -1 := by
    change Equiv.Perm.sign (f g) = -1
    rw [hcyc.sign, hsupp, Finset.card_univ, hcard, heven.neg_one_pow]
  have hc_eq : c = s := by
    ext u
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
    rw [← hn, map_zpow, map_zpow, hcg, hsg]
  have he := congrArg (fun u : ℤˣ => (u : ℤ))
    (DFunLike.congr_fun hc_eq (Units.mk0 (a : ZMod p) ha))
  change (↑((quadraticChar (ZMod p)).toUnitHom (Units.mk0 (a : ZMod p) ha)) : ℤ) =
    (↑(Equiv.Perm.sign (Equiv.mulLeft (Units.mk0 (a : ZMod p) ha))) : ℤ) at he
  rw [MulChar.coe_toUnitHom] at he
  exact he
