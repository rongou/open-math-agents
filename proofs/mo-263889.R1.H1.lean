import OMAReductions.R_mo_263889_R1

-- Credit: @bigdegenenergy

open scoped BigOperators

/-- After fixing four points, the points outside them are in bijection with
pairs consisting of a block through the four points and a point in its residue. -/
theorem OMA.solution : OMA.R_mo_263889_R1.H1 := by
  classical
  intro X B hfin hsize hblock hsteiner
  let : Finite X := hfin
  obtain ⟨q, _, hq⟩ := Set.exists_subset_encard_eq
    (s := (Set.univ : Set X)) (k := 4) (le_trans (by norm_num) hsize.le)
  have hq' : q.ncard = 4 := by
    simpa [Set.ncard_def] using congrArg ENat.toNat hq
  let T : Set (Set X) := {b | b ∈ B ∧ q ⊆ b}
  let R : T → Set X := fun b => b.val \ q
  have hthrough (x : X) (hx : x ∉ q) : ∃! b, b ∈ B ∧ insert x q ⊆ b := by
    apply hsteiner
    rw [Set.encard_insert_of_notMem hx, hq]
    norm_num
  let forget : (Σ b : T, ↥(R b)) → ↥(qᶜ) := fun p => ⟨p.2.val, p.2.property.2⟩
  have hinj : Function.Injective forget := by
    rintro ⟨b, x⟩ ⟨c, y⟩ he
    have hxy : x.val = y.val := congrArg Subtype.val he
    obtain ⟨d, _, hd⟩ := hthrough x.val x.property.2
    have hb : b.val = d := hd b.val ⟨b.property.1,
      Set.insert_subset_iff.mpr ⟨x.property.1, b.property.2⟩⟩
    have hc : c.val = d := hd c.val ⟨c.property.1,
      Set.insert_subset_iff.mpr ⟨hxy.symm ▸ y.property.1, c.property.2⟩⟩
    have hbc : b = c := Subtype.ext (hb.trans hc.symm)
    subst c
    have hxy' : x = y := Subtype.ext hxy
    subst y
    rfl
  have hsurj : Function.Surjective forget := by
    intro x
    obtain ⟨b, hb, _⟩ := hthrough x.val x.property
    obtain ⟨hxb, hqb⟩ := Set.insert_subset_iff.mp hb.2
    exact ⟨⟨⟨b, hb.1, hqb⟩, ⟨x.val, hxb, x.property⟩⟩, Subtype.ext rfl⟩
  have htwo (b : T) : Nat.card ↥(R b) = 2 := by
    have hb : b.val.ncard = 6 := by
      simpa [Set.ncard_def] using congrArg ENat.toNat (hblock b.val b.property.1)
    rw [Nat.card_coe_set_eq]
    change (b.val \ q).ncard = 2
    rw [Set.ncard_sdiff' b.property.2 (Set.toFinite b.val), hb, hq']
  let : Fintype T := Fintype.ofFinite T
  have hrest : (qᶜ).ncard = Fintype.card T * 2 := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective forget ⟨hinj, hsurj⟩),
      Nat.card_sigma]
    simp [htwo]
  have htotal : (qᶜ).ncard + q.ncard = Nat.card X := by
    rw [Set.compl_eq_univ_sdiff, ← Set.ncard_univ X]
    exact Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ q)
      (Set.toFinite (Set.univ : Set X))
  rw [hrest, hq'] at htotal
  exact ⟨Fintype.card T + 2, by omega⟩
