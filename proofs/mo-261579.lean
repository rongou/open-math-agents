import OMAStatements.S_mo_261579

open OMA.S_mo_261579
open CategoryTheory Opposite Simplicial SimplexCategory

namespace OMA.P_mo_261579

def vertex (h : ⦋1⦌ ⟶ ⦋1⦌) : DiagonalSimplex ⦋0⦌ where
  value i x _ _ := x ≫ i ≫ h
  horizontal f i x y z := by simp [Category.assoc]
  vertical f i x y z := rfl
  cosimplicial f i x y z := by simp [Category.assoc]

def ev (x : diagonalRow _⦋0⦌) : ⦋1⦌ ⟶ ⦋1⦌ :=
  x.value (𝟙 _) (𝟙 _) (const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌)

lemma ev_pull (x : DiagonalSimplex ⦋1⦌) (f : ⦋0⦌ ⟶ ⦋1⦌) :
    ev (DiagonalSimplex.pull f x) =
      x.value (𝟙 _) (𝟙 _) (const ⦋1⦌ ⦋1⦌ 0) (𝟙 ⦋1⦌) := by
  have h : f ≫ const ⦋1⦌ ⦋1⦌ 0 = const ⦋0⦌ ⦋1⦌ 0 := by
    apply Hom.ext_zero_left
    rfl
  simpa only [ev, DiagonalSimplex.pull, Category.id_comp, Category.comp_id, h] using
    x.vertical f (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) (const ⦋1⦌ ⦋1⦌ 0) (𝟙 ⦋1⦌)

lemma ev_edge ⦃x y : diagonalRow _⦋0⦌⦄ (e : diagonalRow.Edge x y) : ev x = ev y := by
  refine (congrArg ev e.src_eq.symm).trans (?_ : ev (diagonalRow.δ 1 e.edge) = ev y)
  refine Eq.trans ?_ (congrArg ev e.tgt_eq)
  let t : DiagonalSimplex ⦋1⦌ := e.edge
  exact (ev_pull t (δ 1)).trans (ev_pull t (δ 0)).symm

def Eval : diagonalRow.π₀ → (⦋1⦌ ⟶ ⦋1⦌) :=
  SSet.π₀.lift ev ev_edge

def variant (i : Fin 3) : ⦋1⦌ ⟶ ⦋1⦌ :=
  if i = 0 then const _ _ 0 else if i = 1 then 𝟙 _ else const _ _ 1

def label (h : ⦋1⦌ ⟶ ⦋1⦌) : ℕ :=
  (h.toOrderHom 0).val + (h.toOrderHom 1).val

lemma label_variant (i : Fin 3) : label (variant i) = i.val := by
  fin_cases i <;> rfl

def three (i : Fin 3) : diagonalRow.π₀ := SSet.π₀.mk (vertex (variant i))

lemma three_inj : Function.Injective three := by
  intro i j h
  have e := congrArg (label ∘ Eval) h
  change label (ev (vertex (variant i))) = label (ev (vertex (variant j))) at e
  simp only [ev, vertex, Category.id_comp, label_variant] at e
  exact Fin.ext e

def pointEval : pointwiseRow.π₀ → (⦋0⦌ ⟶ ⦋1⦌) :=
  SSet.π₀.lift (fun x => x) (by
    intro x y e
    exact e.src_eq.symm.trans e.tgt_eq)

lemma pointEval_inj : Function.Injective pointEval := by
  intro x y h
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective y
  exact congrArg SSet.π₀.mk h

end OMA.P_mo_261579

open OMA.P_mo_261579 in
theorem OMA.solution : type_of% @OMA.S_mo_261579.main := by
  rintro ⟨e⟩
  let f : Fin 3 → Fin 2 := fun i => (pointEval (e (three i))).toOrderHom 0
  have hf : Function.Injective f := by
    intro i j h
    apply three_inj
    apply e.injective
    apply pointEval_inj
    exact Hom.ext_zero_left _ _ h
  have h := Fintype.card_le_of_injective f hf
  simp at h
