import OMAStatements.S_mo_352607
import Mathlib

open CategoryTheory CategoryTheory.Limits Opposite

theorem OMA.solution : type_of% @OMA.S_mo_352607.main := by
  intro J _ _ hJ F _ x
  -- a class in the summand at `i` moves to the summand at `k` when `i` is a retract of `k`
  have move : ∀ (i k : J) (s : i ⟶ k) (r : k ⟶ i), s ≫ r = 𝟙 i →
      ∀ y : (F.obj (op i)).obj i,
        ∃ y' : (F.obj (op k)).obj k, coend.ι F k y' = coend.ι F i y := by
    intro i k s r hsr y
    refine ⟨(F.obj (op k)).map s ((F.map r.op).app i y), ?_⟩
    have h3 : (F.map r.op).app i ≫ (F.map s.op).app i = 𝟙 _ := by
      rw [← NatTrans.comp_app, ← F.map_comp, ← op_comp, hsr, op_id, F.map_id, NatTrans.id_app]
    have h4 : (F.map r.op).app i ≫ (F.map s.op).app i ≫ coend.ι F i = coend.ι F i := by
      rw [← Category.assoc, h3, Category.id_comp]
    rw [coend.condition] at h4
    have h5 := ConcreteCategory.congr_hom h4 y
    simpa using h5
  -- the classes with a single-summand representative form a subgroup
  let S : AddSubgroup ↥(coend F) :=
    { carrier := {x | ∃ (j : J) (y : (F.obj (op j)).obj j), coend.ι F j y = x}
      add_mem' := by
        rintro _ _ ⟨i, y1, rfl⟩ ⟨j, y2, rfl⟩
        obtain ⟨k, ⟨s1, r1, h1⟩, ⟨s2, r2, h2⟩⟩ := hJ i j
        obtain ⟨z1, hz1⟩ := move i k s1 r1 h1 y1
        obtain ⟨z2, hz2⟩ := move j k s2 r2 h2 y2
        exact ⟨k, z1 + z2, by rw [map_add, hz1, hz2]⟩
      zero_mem' := by
        obtain ⟨j⟩ := ‹Nonempty J›
        exact ⟨j, 0, map_zero _⟩
      neg_mem' := by
        rintro _ ⟨j, y, rfl⟩
        exact ⟨j, -y, map_neg _ _⟩ }
  -- the quotient map by that subgroup vanishes on every summand, hence is zero
  have key : AddCommGrpCat.ofHom (QuotientAddGroup.mk' S) = 0 := by
    apply coend.hom_ext
    intro j
    ext y
    have hy : coend.ι F j y ∈ S := ⟨j, y, rfl⟩
    simpa using (QuotientAddGroup.eq_zero_iff _).mpr hy
  have hx := ConcreteCategory.congr_hom key x
  have hx' : x ∈ S := by
    apply (QuotientAddGroup.eq_zero_iff x).mp
    simpa using hx
  exact hx'
