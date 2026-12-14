import OMAStatements.S_mo_22456

/-!
Locally bounded natural-number-valued functions glue over open covers and finite closed covers.
In the simplicial bouquet of countably many intervals, each simplex lies on a single branch.
Giving the complement of the common endpoint on branch `k` the value `k + 1` yields bounded
sections on simplices, but every neighborhood of the common endpoint meets all branches.
-/

namespace OMA.Mo22456

open CategoryTheory Opposite Set Simplicial Topology

private def LocallyBounded {X : Type} [TopologicalSpace X] (f : X → ℕ) : Prop :=
  ∀ x, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ b : ℕ, ∀ y ∈ V, f y ≤ b

private def sections : TopCat.{0}ᵒᵖ ⥤ Type where
  obj X := {f : TopCat.carrier (unop X) → ℕ // LocallyBounded f}
  map g := ↾fun f => ⟨f.val ∘ g.unop, fun x => by
    obtain ⟨V, hV, hx, b, hb⟩ := f.property (g.unop x)
    exact ⟨g.unop ⁻¹' V, hV.preimage g.unop.hom.continuous, hx, b, fun y hy => hb _ hy⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

open OMA.S_mo_22456

private theorem sections_glue (X : TopCat.{0}) (I : Type) (U : I → Set X)
    (hcover : (⋃ i, U i) = univ)
    (hkind : (∀ i, IsOpen (U i)) ∨ (Finite I ∧ ∀ i, IsClosed (U i))) :
    gluesCover (X := X) sections U := by
  classical
  intro s agree
  have covers (x : X) : ∃ i, x ∈ U i :=
    mem_iUnion.mp (hcover.symm ▸ mem_univ x)
  let f (x : X) : ℕ := (s (covers x).choose).val ⟨x, (covers x).choose_spec⟩
  have hf (i : I) (x : U i) : f x = (s i).val x := by
    let j := (covers x.val).choose
    have e := agree j i
    exact congrArg (fun t => t.val (⟨x.val, (covers x.val).choose_spec, x.property⟩ :
      ↥(U j ∩ U i : Set X))) e
  have rel (i : I) {x : X} (hx : x ∈ U i) :
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ b : ℕ, ∀ y ∈ V, y ∈ U i → f y ≤ b := by
    obtain ⟨W, hW, hxW, b, hb⟩ := (s i).property ⟨x, hx⟩
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hW
    refine ⟨V, hV, hxW, b, fun y hy hyU => ?_⟩
    exact (hf i ⟨y, hyU⟩).trans_le (hb ⟨y, hyU⟩ hy)
  have bounded : LocallyBounded f := by
    intro x
    rcases hkind with hopen | ⟨hfinite, hclosed⟩
    · obtain ⟨i, hi⟩ := covers x
      obtain ⟨V, hV, hxV, b, hb⟩ := rel i hi
      exact ⟨V ∩ U i, hV.inter (hopen i), ⟨hxV, hi⟩, b, fun y hy => hb y hy.1 hy.2⟩
    · have h (i : I) :
          ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ b : ℕ, ∀ y ∈ V, y ∈ U i → f y ≤ b := by
        by_cases hx : x ∈ U i
        · exact rel i hx
        · exact ⟨(U i)ᶜ, (hclosed i).isOpen_compl, hx, 0, fun y hy hyU => (hy hyU).elim⟩
      choose V hV hxV b hb using h
      let := Fintype.ofFinite I
      refine ⟨⋂ i, V i, isOpen_iInter_of_finite hV, mem_iInter.mpr hxV,
        Finset.univ.sup b, fun y hy => ?_⟩
      obtain ⟨i, hi⟩ := covers y
      exact (hb i y (mem_iInter.mp hy i) hi).trans (Finset.le_sup (Finset.mem_univ i))
  refine ⟨⟨f, bounded⟩, fun i => Subtype.ext (funext (hf i)), fun t ht => ?_⟩
  apply Subtype.ext
  funext x
  obtain ⟨i, hi⟩ := covers x
  exact (congrArg (fun u => u.val (⟨x, hi⟩ : U i)) (ht i)).trans (hf i ⟨x, hi⟩).symm

private abbrev Edge : SSet.{0} := Δ[1]

private def zeroSimplex (n : SimplexCategoryᵒᵖ) : Edge.obj n :=
  SSet.stdSimplex.const 1 0 n

private theorem map_zeroSimplex {n m : SimplexCategoryᵒᵖ} (g : n ⟶ m) :
    Edge.map g (zeroSimplex n) = zeroSimplex m := rfl

/-- Countably many simplicial intervals with their zero vertices identified. -/
private def bouquet : SSet.{0} where
  obj n := {x : ℕ → Edge.obj n //
    ∀ i j, x i ≠ zeroSimplex n → x j ≠ zeroSimplex n → i = j}
  map g := ↾fun x => ⟨fun i => Edge.map g (x.val i),
    fun i j hi hj => x.property i j
      (fun h => hi ((congrArg (Edge.map g) h).trans (map_zeroSimplex g)))
      (fun h => hj ((congrArg (Edge.map g) h).trans (map_zeroSimplex g)))⟩
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    funext i
    change Edge.map (𝟙 n) (x.val i) = x.val i
    rw [CategoryTheory.Functor.map_id]
    rfl
  map_comp g h := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    funext i
    change Edge.map (g ≫ h) (x.val i) = Edge.map h (Edge.map g (x.val i))
    rw [Functor.map_comp]
    rfl

private def projection (k : ℕ) : bouquet ⟶ Edge where
  app _ := ↾fun x => x.val k
  naturality _ _ _ := rfl

private def branch (k : ℕ) : Edge ⟶ bouquet where
  app n := ↾fun x => ⟨fun i => if i = k then x else zeroSimplex n, fun i j hi hj => by
    have hik : i = k := by by_contra hn; exact hi (if_neg hn)
    have hjk : j = k := by by_contra hn; exact hj (if_neg hn)
    exact hik.trans hjk.symm⟩
  naturality n m g := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    funext i
    change (if i = k then Edge.map g x else zeroSimplex m) =
      Edge.map g (if i = k then x else zeroSimplex n)
    split_ifs
    · rfl
    · exact (map_zeroSimplex g).symm

private def endVertex : (Δ[0] : SSet.{0}) ⟶ Edge :=
  SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)

private noncomputable abbrev Realization (K : SSet.{0}) := SSet.toTop.obj K

private noncomputable def endpoint : Realization Edge :=
  SSet.toTop.map endVertex default

private noncomputable def basepoint : Realization bouquet :=
  SSet.toTop.map (endVertex ≫ branch 0) default

private theorem branch_endpoint (k : ℕ) : SSet.toTop.map (branch k) endpoint = basepoint := by
  change SSet.toTop.map (branch k) (SSet.toTop.map endVertex default) = _
  rw [← TopCat.comp_app, ← Functor.map_comp]
  suffices endVertex ≫ branch k = endVertex ≫ branch 0 by rw [this]; rfl
  apply SSet.yonedaEquiv.injective
  apply Subtype.ext
  funext i
  change (if i = k then zeroSimplex (op ⦋0⦌) else zeroSimplex (op ⦋0⦌)) =
    (if i = 0 then zeroSimplex (op ⦋0⦌) else zeroSimplex (op ⦋0⦌))
  simp

private theorem realize_zeroSimplex (n : SimplexCategory)
    (p : Realization (SSet.stdSimplex.obj n)) :
    SSet.toTop.map (SSet.yonedaEquiv.symm (zeroSimplex (op n))) p = endpoint := by
  have h : SSet.yonedaEquiv.symm (zeroSimplex (op n)) =
      SSet.stdSimplex.map (SimplexCategory.const n ⦋0⦌ 0) ≫ endVertex := by
    change SSet.yonedaEquiv.symm (zeroSimplex (op n)) =
      SSet.stdSimplex.map (SimplexCategory.const n ⦋0⦌ 0) ≫
        SSet.yonedaEquiv.symm (zeroSimplex (op ⦋0⦌))
    rw [SSet.yonedaEquiv_symm_naturality_left, map_zeroSimplex]
  rw [h, Functor.map_comp, TopCat.comp_app]
  congr 1
  apply Subsingleton.elim

private theorem projection_on_simplex (k : ℕ) (n : SimplexCategory)
    (x : bouquet.obj (op n)) (p : Realization (SSet.stdSimplex.obj n)) :
    SSet.toTop.map (projection k) (SSet.toTop.map (SSet.yonedaEquiv.symm x) p) =
      SSet.toTop.map (SSet.yonedaEquiv.symm (x.val k)) p := by
  rw [← TopCat.comp_app, ← Functor.map_comp, SSet.yonedaEquiv_symm_comp]
  rfl

private def detected (k : ℕ) (p : Realization bouquet) : Prop :=
  SSet.toTop.map (projection k) p ≠ endpoint

private noncomputable def label (p : Realization bouquet) : ℕ := by
  classical
  exact if h : ∃ k, detected k p then h.choose + 1 else 0

private theorem detected_on_simplex (k : ℕ) (n : SimplexCategory)
    (x : bouquet.obj (op n)) (p : Realization (SSet.stdSimplex.obj n))
    (h : detected k (SSet.toTop.map (SSet.yonedaEquiv.symm x) p)) :
    x.val k ≠ zeroSimplex (op n) := by
  intro hk
  apply h
  rw [projection_on_simplex, hk, realize_zeroSimplex]

private theorem bounded_on_simplex (n : SimplexCategory) (x : bouquet.obj (op n)) :
    ∃ b : ℕ, ∀ p : Realization (SSet.stdSimplex.obj n),
      label (SSet.toTop.map (SSet.yonedaEquiv.symm x) p) ≤ b := by
  classical
  by_cases hx : ∃ k, x.val k ≠ zeroSimplex (op n)
  · obtain ⟨k, hk⟩ := hx
    refine ⟨k + 1, fun p => ?_⟩
    unfold label
    split_ifs with h
    · have heq := x.property h.choose k (detected_on_simplex _ _ _ _ h.choose_spec) hk
      rw [heq]
    · exact Nat.zero_le _
  · refine ⟨0, fun p => ?_⟩
    unfold label
    split_ifs with h
    · exact (hx ⟨h.choose, detected_on_simplex _ _ _ _ h.choose_spec⟩).elim
    · exact le_rfl

private theorem label_on_branch (k : ℕ) (p : Realization Edge) (hp : p ≠ endpoint) :
    label (SSet.toTop.map (branch k) p) = k + 1 := by
  classical
  have heval (j : ℕ) :
      SSet.toTop.map (projection j) (SSet.toTop.map (branch k) p) =
        if j = k then p else endpoint := by
    let x := SSet.yonedaEquiv (branch k)
    rw [← SSet.yonedaEquiv.symm_apply_apply (branch k), projection_on_simplex]
    change SSet.toTop.map (SSet.yonedaEquiv.symm (x.val j)) p = _
    change SSet.toTop.map (SSet.yonedaEquiv.symm
      (if j = k then SSet.yonedaEquiv (𝟙 Edge) else zeroSimplex (op ⦋1⦌))) p = _
    split_ifs
    · rw [SSet.yonedaEquiv.symm_apply_apply, CategoryTheory.Functor.map_id]
      rfl
    · exact realize_zeroSimplex ⦋1⦌ p
  have hk : detected k (SSet.toTop.map (branch k) p) := by
    unfold detected
    rw [heval, if_pos rfl]
    exact hp
  unfold label
  rw [dif_pos (Exists.intro k hk)]
  congr 1
  let j := (Exists.intro k hk : ∃ j, detected j (SSet.toTop.map (branch k) p)).choose
  have hj := (Exists.intro k hk : ∃ j, detected j (SSet.toTop.map (branch k) p)).choose_spec
  change j = k
  by_contra hne
  exact hj ((heval j).trans (if_neg hne))

private noncomputable def family :
    bouquet ⟶ ((SSet.stdSimplex ⋙ SSet.toTop).op ⋙ sections) where
  app n := ↾fun x => ⟨fun p => label (SSet.toTop.map (SSet.yonedaEquiv.symm x) p), fun p => by
    obtain ⟨b, hb⟩ := bounded_on_simplex n.unop x
    exact ⟨univ, isOpen_univ, mem_univ p, b, fun q _ => hb q⟩⟩
  naturality n m g := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    funext p
    change label (SSet.toTop.map (SSet.yonedaEquiv.symm (bouquet.map g x)) p) =
      label (SSet.toTop.map (SSet.yonedaEquiv.symm x)
        (SSet.toTop.map (SSet.stdSimplex.map g.unop) p))
    have h : (SSet.yonedaEquiv.symm (bouquet.map g x) :
        SSet.stdSimplex.obj m.unop ⟶ bouquet) =
        SSet.stdSimplex.map g.unop ≫ SSet.yonedaEquiv.symm x :=
      (SSet.yonedaEquiv_symm_naturality_left g.unop x).symm
    calc
      _ = label (SSet.toTop.map
          (SSet.stdSimplex.map g.unop ≫ SSet.yonedaEquiv.symm x) p) :=
        congrArg (fun f => label (SSet.toTop.map f p)) h
      _ = _ := by rw [Functor.map_comp, TopCat.comp_app]

private theorem open_has_other (V : Set (Realization Edge)) (hV : IsOpen V)
    (h : endpoint ∈ V) : ∃ p ∈ V, p ≠ endpoint := by
  let e : Realization Edge ≃ₜ stdSimplex ℝ (Fin 2) := SimplexCategory.toTopHomeo ⦋1⦌
  have hn := (hV.preimage e.symm.continuous).mem_nhds (show e endpoint ∈ e.symm ⁻¹' V by simpa)
  obtain ⟨q, hq, hqV⟩ := Filter.nonempty_of_mem (inter_mem_nhdsWithin {e endpoint}ᶜ hn)
  exact ⟨e.symm q, hqV, fun he => hq (mem_singleton_iff.mpr (by simpa using congrArg e he))⟩

private theorem sections_do_not_glue : ¬ gluesSimplices sections := by
  intro h
  obtain ⟨t, ht, _⟩ := h bouquet family
  obtain ⟨V, hV, hbase, b, hb⟩ := t.property basepoint
  let g := SSet.toTop.map (branch b)
  obtain ⟨p, hpV, hp⟩ := open_has_other (g ⁻¹' V) (hV.preimage g.hom.continuous)
    (show g endpoint ∈ V by simpa only [g, branch_endpoint] using hbase)
  have heq := congrArg (fun s => s.val p) (ht ⦋1⦌ (SSet.yonedaEquiv (branch b)))
  change t.val (SSet.toTop.map (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (branch b))) p) =
    label (SSet.toTop.map (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (branch b))) p) at heq
  rw [SSet.yonedaEquiv.symm_apply_apply, label_on_branch b p hp] at heq
  have hle := hb (g p) hpV
  change t.val (SSet.toTop.map (branch b) p) ≤ b at hle
  rw [heq] at hle
  exact Nat.not_succ_le_self b hle

end OMA.Mo22456

theorem OMA.solution : type_of% @OMA.S_mo_22456.main := by
  intro h
  exact OMA.Mo22456.sections_do_not_glue (h _ OMA.Mo22456.sections_glue)
