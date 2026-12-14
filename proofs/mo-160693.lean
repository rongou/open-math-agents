import OMAStatements.S_mo_160693

open OMA.S_mo_160693 Polynomial Finset

theorem OMA.solution : type_of% @OMA.S_mo_160693.main := by
  intro d K _ _ _
  classical
  have hweight (s : Finset K) :
      (univ.filter (fun a : Coeffs d => s ⊆ rootsOf (K := K) a)).card =
        subsetWeight d s := by
    let L := evaluation d s
    let v : s → K := fun x => -(x.val ^ d)
    have heq (a : Coeffs d) : s ⊆ rootsOf (K := K) a ↔ L a = v := by
      constructor
      · intro h
        funext x
        have hx := h x.property
        simpa [rootsOf, L, evaluation, v, eq_neg_iff_add_eq_zero, add_comm] using hx
      · intro h x hx
        have hh := congrFun h ⟨x, hx⟩
        simpa [rootsOf, L, evaluation, v, eq_neg_iff_add_eq_zero, add_comm] using hh
    simp_rw [heq]
    change _ = if v ∈ LinearMap.range L then _ else _
    split_ifs with hv
    · obtain ⟨b, hb⟩ := hv
      rw [← hb, ← Fintype.card_subtype]
      let e : {a : Coeffs d // L a = L b} ≃ LinearMap.ker L :=
        L.toAddMonoidHom.fiberEquivKer b
      rw [Fintype.card_congr e, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    · have hn (a : Coeffs d) : L a ≠ v := fun h => hv ⟨a,h⟩
      simp [hn]
  have hexpand (a : Coeffs d) :
      (X : ℤ[X]) ^ (rootsOf (K := K) a).card =
      ∑ s : Finset K, if s ⊆ rootsOf (K := K) a then (X - 1) ^ s.card else 0 := by
    let r := rootsOf (K := K) a
    have hp := prod_one_add (R := ℤ[X]) (f := fun _ : K => X - 1) r
    have hs : univ.filter (fun s : Finset K => s ⊆ r) = r.powerset := by
      ext s
      simp
    rw [← sum_filter, hs]
    simpa [r, add_sub_cancel] using hp
  simp_rw [hexpand]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [← sum_filter]
  simp [hweight]
