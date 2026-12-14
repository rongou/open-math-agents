import OMAStatements.S_mo_244490

-- Credit: @bigdegenenergy

namespace OMA.R_mo_244490_R1

open OMA.S_mo_244490 (Cell Rotation box pieces move IsAssembly Assembly SameUpToRotation)

/-- Every legal X placement can be rotated to a cross centered at (1,1)
on either the boundary layer or the next layer. -/
def H1 : Prop :=
  ∀ s : Finset Cell, s ⊆ box → (∃ (R : Rotation) (t : Cell), s = move R t (pieces 4)) →
    ∃ (z : Fin 2) (R : Rotation) (t : Cell), move R t box = box ∧
      move R t s = (pieces 4).image (fun p => p + ![0, 0, (z : ℤ)])

/-- No nonidentity cube rotation takes one of the two marked crosses to
another marked cross, even when the two marks are the same. -/
def H2 : Prop :=
  ∀ (z w : Fin 2) (R : Rotation) (t : Cell), move R t box = box →
    move R t ((pieces 4).image (fun p => p + ![0, 0, (z : ℤ)])) =
      (pieces 4).image (fun p => p + ![0, 0, (w : ℤ)]) →
    z = w ∧ R = 1 ∧ t = 0

/-- Count labeled exact covers, with the row for piece 4 prescribed and
with each box cell in exactly one chosen row. Placements are sets of cells,
so different witnesses for the same rigid placement are not counted twice. -/
def H3 : Prop :=
  Nat.card (Σ z : Fin 2, {a : Fin 13 → Finset Cell //
    a 4 = (pieces 4).image (fun p => p + ![0, 0, (z : ℤ)]) ∧
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)}) = 15580

section

private theorem move_identity (s : Finset Cell) : move 1 0 s = s := by
  simp [move, Matrix.one_mulVec]

private theorem move_comp (R S : Rotation) (t u : Cell) (s : Finset Cell) :
    move S u (move R t s) = move (S * R) (S.val.mulVec t + u) s := by
  simp [move, Finset.image_image, Function.comp_def, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, add_assoc]

private theorem move_left_inverse (R : Rotation) (t : Cell) :
    ∃ (S : Rotation) (u : Cell), ∀ s : Finset Cell, move S u (move R t s) = s := by
  have h := Matrix.mem_specialOrthogonalGroup_iff.mp R.property
  have ho : R.val.transpose * R.val = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using Matrix.mem_unitaryGroup_iff'.mp h.1
  let S : Rotation := ⟨R.val.transpose, Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨Matrix.mem_unitaryGroup_iff.mpr (by
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_transpose] using ho), by simpa using h.2⟩⟩
  have hSR : S * R = 1 := Subtype.ext ho
  refine ⟨S, -(S.val.mulVec t), ?_⟩
  intro s
  rw [move_comp, hSR, add_neg_cancel, move_identity]

private theorem assembly_in_box (a : Assembly) (i : Fin 13) : a.val i ⊆ box := by
  intro p hp
  rw [← a.property.2.2]
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp⟩

private theorem rotated_assembly (a : Assembly) (R : Rotation) (t : Cell)
    (hb : move R t box = box) : IsAssembly (fun i => move R t (a.val i)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    obtain ⟨S, u, hi⟩ := a.property.1 i
    refine ⟨R * S, R.val.mulVec u + t, ?_⟩
    change move R t (a.val i) = _
    rw [hi, move_comp]
  · intro i j hij
    have hf : Function.Injective (fun p : Cell => R.val.mulVec p + t) := by
      obtain ⟨S, u, hInv⟩ := move_left_inverse R t
      intro p q hpq
      have he : move R t ({p} : Finset Cell) = move R t {q} := by simpa [move] using hpq
      have he' := congrArg (move S u) he
      simpa only [hInv, Finset.singleton_inj] using he'
    exact (Finset.disjoint_image hf).2 (a.property.2.1 i j hij)
  · rw [← hb, ← a.property.2.2]
    exact Finset.biUnion_image.symm

private theorem rotation_refl (a : Assembly) : SameUpToRotation a a :=
  ⟨1, 0, move_identity box, fun i => move_identity (a.val i)⟩

private theorem rotation_symm {a b : Assembly} (h : SameUpToRotation a b) :
    SameUpToRotation b a := by
  obtain ⟨R, t, hb, h⟩ := h
  obtain ⟨S, u, hinv⟩ := move_left_inverse R t
  refine ⟨S, u, ?_, ?_⟩
  · simpa only [hb] using hinv box
  · intro i
    simpa only [h i] using hinv (a.val i)

private theorem rotation_trans {a b c : Assembly} (h : SameUpToRotation a b)
    (h' : SameUpToRotation b c) : SameUpToRotation a c := by
  obtain ⟨R, t, hb, h⟩ := h
  obtain ⟨S, u, hb', h'⟩ := h'
  refine ⟨S * R, S.val.mulVec t + u, ?_, ?_⟩
  · rw [← move_comp, hb, hb']
  · intro i
    rw [← move_comp, h i, h' i]

private theorem rotation_exact {a b : Assembly}
    (h : Quot.mk SameUpToRotation a = Quot.mk SameUpToRotation b) :
    SameUpToRotation a b := by
  have h' := Quot.eq.mp h
  clear h
  induction h' with
  | rel _ _ h => exact h
  | refl a => exact rotation_refl a
  | symm _ _ _ ih => exact rotation_symm ih
  | trans _ _ _ _ _ ih ih' => exact rotation_trans ih ih'

private theorem exact_cover_iff (a : Fin 13 → Finset Cell) :
    IsAssembly a ↔
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i) := by
  constructor
  · intro ha
    refine ⟨fun i => ⟨assembly_in_box ⟨a, ha⟩ i, ha.1 i⟩, ?_⟩
    intro p hp
    rw [← ha.2.2] at hp
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
    refine ⟨i, hi, fun j hj => ?_⟩
    by_contra hji
    exact Finset.disjoint_left.mp (ha.2.1 j i hji) hj hi
  · rintro ⟨hplace, hcover⟩
    refine ⟨fun i => (hplace i).2, ?_, ?_⟩
    · intro i j hij
      refine Finset.disjoint_left.mpr (fun {p} hi hj => ?_)
      obtain ⟨k, _, hk⟩ := hcover p ((hplace i).1 hi)
      exact hij ((hk i hi).trans (hk j hj).symm)
    · ext p
      constructor
      · intro hp
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
        exact (hplace i).1 hi
      · intro hp
        obtain ⟨i, hi, _⟩ := hcover p hp
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩

end

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_244490.main := by
  intro normalize rigid count
  let C := Σ z : Fin 2, {a : Fin 13 → Finset Cell //
    a 4 = (pieces 4).image (fun p => p + ![0, 0, (z : ℤ)]) ∧
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)}
  let toAssembly : C → Assembly := fun c => ⟨c.2.val, (exact_cover_iff _).2 c.2.property.2⟩
  let f : C → Quot SameUpToRotation := fun c => Quot.mk _ (toAssembly c)
  have hbij : Function.Bijective f := by
    constructor
    · intro c d h
      obtain ⟨R, t, hbox, hpiece⟩ := rotation_exact h
      have hx : move R t (c.2.val 4) = d.2.val 4 := hpiece 4
      rw [c.2.property.1, d.2.property.1] at hx
      obtain ⟨hz, rfl, rfl⟩ := rigid c.1 d.1 R t hbox hx
      have ha : c.2.val = d.2.val := funext fun i =>
        (move_identity (c.2.val i)).symm.trans (hpiece i)
      cases c with
      | mk z c =>
        cases d with
        | mk w d =>
          change z = w at hz
          subst w
          exact congrArg (Sigma.mk z) (Subtype.ext ha)
    · intro q
      obtain ⟨a, rfl⟩ := Quot.mk_surjective q
      obtain ⟨z, R, t, hbox, hx⟩ := normalize (a.val 4) (assembly_in_box a 4) (a.property.1 4)
      let b : Assembly := ⟨fun i => move R t (a.val i), rotated_assembly a R t hbox⟩
      refine ⟨⟨z, b.val, hx, (exact_cover_iff _).1 b.property⟩, ?_⟩
      exact (Quot.sound (r := SameUpToRotation) ⟨R, t, hbox, fun _ => rfl⟩).symm
  exact (Nat.card_congr (Equiv.ofBijective f hbij)).symm.trans count

end OMA.R_mo_244490_R1
