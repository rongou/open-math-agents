import OMAStatements.S_mo_407135

open OMA.S_mo_407135

namespace OMA.P_mo_407135

lemma red_apply (n m : ℕ) (x : Fin n → ℤ) (i : Fin n) : red n m x i = (x i : ZMod m) := rfl

lemma red_surj (n m : ℕ) [NeZero m] : Function.Surjective (red n m) := by
  intro y
  refine ⟨fun i => ((y i).val : ℤ), ?_⟩
  funext i
  rw [red_apply]
  simp

lemma red_mulVec (n m : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) :
    red n m (A.mulVec x) = (A.map (Int.castRingHom (ZMod m))).mulVec (red n m x) := by
  funext i
  rw [red_apply]
  exact RingHom.map_mulVec (Int.castRingHom (ZMod m)) A x i

lemma ker_le (n m : ℕ) (S : AddSubgroup (Fin n → ℤ)) (hS : S.index = m) :
    (red n m).ker ≤ S := by
  intro x hx
  rw [AddMonoidHom.mem_ker] at hx
  have hd : ∀ i, (m : ℤ) ∣ x i := by
    intro i
    have := congrFun hx i
    rw [red_apply] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
  have hx' : x = S.index • (fun i => x i / (m : ℤ)) := by
    funext i
    rw [hS, Pi.smul_apply, nsmul_eq_mul, Int.mul_ediv_cancel' (hd i)]
  rw [hx']
  exact S.nsmul_index_mem _

end OMA.P_mo_407135

open OMA.P_mo_407135 in
theorem OMA.solution : type_of% @OMA.S_mo_407135.main := by
  intro n k m _ A S
  classical
  constructor
  · rintro ⟨hcard, hstab⟩
    have hidx : S.index = m := hcard
    set H := S.map (red n m) with hH
    have hmem : ∀ x, x ∈ S ↔ red n m x ∈ H := by
      intro x
      rw [← AddSubgroup.mem_comap, AddSubgroup.comap_map_eq, sup_eq_left.2 (ker_le n m S hidx)]
    refine ⟨Finset.univ.filter (fun y => y ∈ H), ⟨?_, ?_⟩, ?_⟩
    · simp only [candidates, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.mem_univ]
      refine ⟨H.zero_mem, fun x hx y hy => H.sub_mem hx hy, ?_, ?_⟩
      · intro j x hx
        obtain ⟨z, rfl⟩ := red_surj n m x
        rw [← red_mulVec, ← hmem]
        exact hstab j z ((hmem z).2 hx)
      · have hSc : S = H.comap (red n m) := by
          ext x
          exact hmem x
        have h1 : H.index = m := by
          have e := AddSubgroup.index_comap_of_surjective H (red_surj n m)
          rw [← hSc] at e
          omega
        have h2 : Nat.card H * m = m ^ n := by
          have := H.card_mul_index
          rw [h1, Nat.card_eq_fintype_card (α := Fin n → ZMod m), Fintype.card_fun, ZMod.card,
            Fintype.card_fin] at this
          exact this
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, mul_comm]
        exact h2
    · intro x
      simp [hmem x]
    · rintro T ⟨_, hT⟩
      ext y
      obtain ⟨z, rfl⟩ := red_surj n m y
      rw [← hT z, hmem z]
      simp
  · rintro ⟨T, ⟨hTc, hT⟩, _⟩
    simp only [candidates, Finset.mem_filter] at hTc
    obtain ⟨_, h0, hsub, hstab, hcard⟩ := hTc
    let H : AddSubgroup (Fin n → ZMod m) :=
      { carrier := ↑T
        zero_mem' := h0
        add_mem' := by
          intro a b ha hb
          have hnb : 0 - b ∈ T := hsub _ h0 _ hb
          have := hsub _ ha _ hnb
          simpa using this
        neg_mem' := by
          intro a ha
          have := hsub _ h0 _ ha
          simpa using this }
    have hSH : S = H.comap (red n m) := by
      ext x
      exact hT x
    have hHc : Nat.card H = T.card := by
      show Nat.card (↑(T : Set (Fin n → ZMod m))) = T.card
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have hmul := H.card_mul_index
    rw [hHc, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hmul
    have hpos : 0 < T.card := Finset.card_pos.2 ⟨0, h0⟩
    refine ⟨?_, ?_⟩
    · show S.index = m
      rw [hSH, AddSubgroup.index_comap_of_surjective _ (red_surj n m)]
      have : T.card * H.index = T.card * m := by rw [hmul, ← hcard, mul_comm]
      exact Nat.eq_of_mul_eq_mul_left hpos this
    · intro j x hx
      rw [hT] at hx ⊢
      rw [red_mulVec]
      exact hstab j _ hx
