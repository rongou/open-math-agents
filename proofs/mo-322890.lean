import OMAStatements.S_mo_322890

namespace OMA.P_mo_322890

open OMA.S_mo_322890

/-! ## Section 1: Simplicial Utilities and Constructive Surjectivity Decision -/

private def ssetComp {K L M : SSet} (g : SSetHom L M) (f : SSetHom K L) : SSetHom K M where
  app := fun n x => g.app n (f.app n x)
  naturality := fun α x => by
    rw [f.naturality α x, g.naturality α (f.app _ x)]

private theorem monoMap_ext {m n : Nat} {α β : MonoMap m n}
    (h : ∀ i, α.toFun i = β.toFun i) : α = β := by
  cases α with
  | mk f hf =>
    cases β with
    | mk g hg =>
      have hfg : f = g := funext h
      subst hfg
      rfl

private theorem finHitFrom_true_iff (m d : Nat) (f : Fin (m + 1) → Fin (d + 1)) (j : Fin (d + 1)) :
    ∀ k : Nat, k ≤ m + 1 → (finHitFrom m d f j k = true ↔ ∃ i : Fin (m + 1), i.val < k ∧ f i = j)
  | 0, _ =>
    ⟨(fun h => by cases h), fun ⟨_, hi, _⟩ => False.elim (Nat.not_lt_zero _ hi)⟩
  | k + 1, hk => by
    have hklt : k < m + 1 := Nat.lt_of_succ_le hk
    have hkle : k ≤ m + 1 := Nat.le_of_lt hklt
    unfold finHitFrom
    rw [dif_pos hklt]
    cases hbeq : ((f ⟨k, hklt⟩).val == j.val)
    · have heq : (f ⟨k, hklt⟩).val ≠ j.val := fun h => by
        rw [h, beq_self_eq_true] at hbeq
        cases hbeq
      rw [if_neg (by decide)]
      rw [finHitFrom_true_iff m d f j k hkle]
      constructor
      · rintro ⟨i, hi, hfi⟩
        exact ⟨i, Nat.lt_succ_of_lt hi, hfi⟩
      · rintro ⟨i, hi, hfi⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | hEq
        · exact ⟨i, hlt, hfi⟩
        · exact False.elim (heq (by
            have hi' : i = ⟨k, hklt⟩ := Fin.ext hEq
            rw [← hi', hfi]))
    · have heq : (f ⟨k, hklt⟩).val = j.val := beq_iff_eq.mp hbeq
      rw [if_pos rfl]
      exact ⟨fun _ => ⟨⟨k, hklt⟩, Nat.lt_succ_self k, Fin.ext heq⟩, fun _ => rfl⟩

private theorem finHitFrom_false_iff (m d : Nat) (f : Fin (m + 1) → Fin (d + 1)) (j : Fin (d + 1))
    (k : Nat) (hk : k ≤ m + 1) :
    finHitFrom m d f j k = false ↔ ∀ i : Fin (m + 1), i.val < k → f i ≠ j := by
  constructor
  · intro hf i hi hEq
    have ht : finHitFrom m d f j k = true := (finHitFrom_true_iff m d f j k hk).mpr ⟨i, hi, hEq⟩
    rw [hf] at ht
    cases ht
  · intro hall
    cases h : finHitFrom m d f j k
    · rfl
    · rcases (finHitFrom_true_iff m d f j k hk).mp h with ⟨i, hi, hEq⟩
      exact False.elim (hall i hi hEq)

private theorem allHitBelow_false_iff (m d : Nat) (f : Fin (m + 1) → Fin (d + 1)) :
    ∀ k : Nat, k ≤ d + 1 →
      (allHitBelow m d f k = false ↔ ∃ j : Fin (d + 1), j.val < k ∧ ∀ i : Fin (m + 1), f i ≠ j)
  | 0, _ =>
    ⟨(fun h => by cases h), fun ⟨_, hj, _⟩ => False.elim (Nat.not_lt_zero _ hj)⟩
  | k + 1, hk => by
    have hklt : k < d + 1 := Nat.lt_of_succ_le hk
    have hkle : k ≤ d + 1 := Nat.le_of_lt hklt
    unfold allHitBelow
    rw [dif_pos hklt]
    constructor
    · intro hfalse
      cases hh : finHitFrom m d f ⟨k, hklt⟩ (m + 1)
      · exact ⟨⟨k, hklt⟩, Nat.lt_succ_self k,
          fun i => (finHitFrom_false_iff m d f ⟨k, hklt⟩ (m + 1) (Nat.le_refl _)).mp hh i i.isLt⟩
      · rw [hh, Bool.true_and] at hfalse
        rcases (allHitBelow_false_iff m d f k hkle).mp hfalse with ⟨j, hj, hnot⟩
        exact ⟨j, Nat.lt_succ_of_lt hj, hnot⟩
    · rintro ⟨j, hj, hnot⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | hEq
      · have hr : allHitBelow m d f k = false :=
          (allHitBelow_false_iff m d f k hkle).mpr ⟨j, hlt, hnot⟩
        rw [hr, Bool.and_false]
      · have hj' : j = ⟨k, hklt⟩ := Fin.ext hEq
        subst hj'
        have hl : finHitFrom m d f ⟨k, hklt⟩ (m + 1) = false :=
          (finHitFrom_false_iff m d f ⟨k, hklt⟩ (m + 1) (Nat.le_refl _)).mpr (fun i _ => hnot i)
        rw [hl, Bool.false_and]

private theorem isSurjBool_false_iff {n d : Nat} (α : MonoMap n d) :
    isSurjBool α = false ↔ ∃ j : Fin (d + 1), ∀ i : Fin (n + 1), α.toFun i ≠ j := by
  unfold isSurjBool
  rw [allHitBelow_false_iff n d α.toFun (d + 1) (Nat.le_refl _)]
  exact ⟨fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => ⟨j, j.isLt, h⟩⟩

/-! ## Section 2: Quotient-Free Local Pushout Subdivision & Refinement Preorder -/

private theorem subdiv_isInterior_map_false {d m n : Nat} (M : SubdivModel d)
    (α : MonoMap m n) (x : M.space.obj n) (hx : M.isInterior n x = false) :
    M.isInterior m (M.space.map α x) = false := by
  have hEq : x = M.boundaryIncl.app n (M.toBoundary n x hx) := (M.boundaryIncl_toBoundary n x hx).symm
  rw [hEq, ← M.boundaryIncl.naturality α (M.toBoundary n x hx)]
  exact M.isInterior_boundary m _

private theorem subdiv_toBoundary_natural {d m n : Nat} (M : SubdivModel d)
    (α : MonoMap m n) (x : M.space.obj n) (hx : M.isInterior n x = false)
    (hαx : M.isInterior m (M.space.map α x) = false) :
    M.toBoundary m (M.space.map α x) hαx = (boundarySimplex d).map α (M.toBoundary n x hx) := by
  have h1 : M.space.map α x = M.boundaryIncl.app m ((boundarySimplex d).map α (M.toBoundary n x hx)) := by
    conv => lhs; rw [← M.boundaryIncl_toBoundary n x hx]
    exact (M.boundaryIncl.naturality α (M.toBoundary n x hx)).symm
  have h2 : M.toBoundary m (M.space.map α x) hαx =
      M.toBoundary m (M.boundaryIncl.app m ((boundarySimplex d).map α (M.toBoundary n x hx)))
        (M.isInterior_boundary m _) := by
    revert hαx
    rw [h1]
    intro _
    rfl
  exact h2.trans (M.toBoundary_boundaryIncl m _)

private def localSubdivInrVal {d : Nat} (L₀ : SSet) (φ : SSetHom (boundarySimplex d) L₀)
    (M : SubdivModel d) (n : Nat) (x : M.space.obj n) :
    L₀.obj n ⊕ { z : M.space.obj n // M.isInterior n z = true } :=
  match h : M.isInterior n x with
  | true => Sum.inr ⟨x, h⟩
  | false => Sum.inl (φ.app n (M.toBoundary n x h))

private theorem localSubdivInrVal_true {d : Nat} (L₀ : SSet) (φ : SSetHom (boundarySimplex d) L₀)
    (M : SubdivModel d) (n : Nat) (x : M.space.obj n) (h : M.isInterior n x = true) :
    localSubdivInrVal L₀ φ M n x = Sum.inr ⟨x, h⟩ := by
  unfold localSubdivInrVal
  split
  · rfl
  · rename_i h'
    rw [h] at h'
    cases h'

private theorem localSubdivInrVal_false {d : Nat} (L₀ : SSet) (φ : SSetHom (boundarySimplex d) L₀)
    (M : SubdivModel d) (n : Nat) (x : M.space.obj n) (h : M.isInterior n x = false) :
    localSubdivInrVal L₀ φ M n x = Sum.inl (φ.app n (M.toBoundary n x h)) := by
  unfold localSubdivInrVal
  split
  · rename_i h'
    rw [h] at h'
    cases h'
  · rfl

private def localSubdivMap {d m n : Nat} (L₀ : SSet) (φ : SSetHom (boundarySimplex d) L₀)
    (M : SubdivModel d) (α : MonoMap m n) :
    (L₀.obj n ⊕ { z : M.space.obj n // M.isInterior n z = true }) →
    (L₀.obj m ⊕ { z : M.space.obj m // M.isInterior m z = true })
  | Sum.inl y => Sum.inl (L₀.map α y)
  | Sum.inr ⟨x, _⟩ => localSubdivInrVal L₀ φ M m (M.space.map α x)

private theorem localSubdivMap_inrVal {d m n : Nat} (L₀ : SSet)
    (φ : SSetHom (boundarySimplex d) L₀) (M : SubdivModel d) (α : MonoMap m n)
    (x : M.space.obj n) :
    localSubdivMap L₀ φ M α (localSubdivInrVal L₀ φ M n x) =
      localSubdivInrVal L₀ φ M m (M.space.map α x) := by
  cases hx : M.isInterior n x
  · rw [localSubdivInrVal_false L₀ φ M n x hx]
    dsimp only [localSubdivMap]
    have hαx := subdiv_isInterior_map_false M α x hx
    rw [localSubdivInrVal_false L₀ φ M m (M.space.map α x) hαx]
    rw [subdiv_toBoundary_natural M α x hx hαx, φ.naturality α _]
  · rw [localSubdivInrVal_true L₀ φ M n x hx]
    rfl

private def localSubdiv {d : Nat} (L₀ : SSet) (φ : SSetHom (boundarySimplex d) L₀)
    (M : SubdivModel d) : SSet where
  obj := fun n => L₀.obj n ⊕ { z : M.space.obj n // M.isInterior n z = true }
  map := fun α => localSubdivMap L₀ φ M α
  map_id := fun n p => by
    cases p with
    | inl y =>
      dsimp only [localSubdivMap]
      rw [L₀.map_id n y]
    | inr x =>
      cases x with
      | mk x hx =>
        dsimp only [localSubdivMap]
        rw [M.space.map_id n x, localSubdivInrVal_true L₀ φ M n x hx]
  map_comp := fun {k m n} β α p => by
    cases p with
    | inl y =>
      dsimp only [localSubdivMap]
      rw [L₀.map_comp β α y]
    | inr x =>
      cases x with
      | mk x _ =>
        change localSubdivInrVal L₀ φ M k (M.space.map (monoComp β α) x) =
          localSubdivMap L₀ φ M α (localSubdivInrVal L₀ φ M m (M.space.map β x))
        rw [M.space.map_comp β α x, localSubdivMap_inrVal L₀ φ M α (M.space.map β x)]

private def localSubdivInl {d : Nat} (L₀ : SSet) (φ : SSetHom (boundarySimplex d) L₀)
    (M : SubdivModel d) : SSetHom L₀ (localSubdiv L₀ φ M) where
  app := fun _ y => Sum.inl y
  naturality := fun _ _ => rfl

private def localSubdivInr {d : Nat} (L₀ : SSet) (φ : SSetHom (boundarySimplex d) L₀)
    (M : SubdivModel d) : SSetHom M.space (localSubdiv L₀ φ M) where
  app := fun n x => localSubdivInrVal L₀ φ M n x
  naturality := fun α x => (localSubdivMap_inrVal L₀ φ M α x).symm

private def localSubdivDesc {d : Nat} (L₀ : SSet) (φ : SSetHom (boundarySimplex d) L₀)
    (M : SubdivModel d) (Z : SSet) (u : SSetHom L₀ Z) (v : SSetHom M.space Z)
    (huv : ∀ n x, v.app n (M.boundaryIncl.app n x) = u.app n (φ.app n x)) :
    SSetHom (localSubdiv L₀ φ M) Z where
  app := fun n p =>
    match p with
    | Sum.inl y => u.app n y
    | Sum.inr ⟨x, _⟩ => v.app n x
  naturality := fun {m n} α p => by
    cases p with
    | inl y => exact u.naturality α y
    | inr x =>
      cases x with
      | mk x _ =>
        dsimp only [localSubdiv, localSubdivMap]
        cases h : M.isInterior m (M.space.map α x)
        · rw [localSubdivInrVal_false L₀ φ M m (M.space.map α x) h]
          dsimp only
          have hx' : M.space.map α x = M.boundaryIncl.app m (M.toBoundary m (M.space.map α x) h) :=
            (M.boundaryIncl_toBoundary m (M.space.map α x) h).symm
          rw [← huv m (M.toBoundary m (M.space.map α x) h), ← hx', v.naturality α x]
        · rw [localSubdivInrVal_true L₀ φ M m (M.space.map α x) h]
          exact v.naturality α x

private theorem localSubdiv_isPushout {d : Nat} (L₀ : SSet)
    (φ : SSetHom (boundarySimplex d) L₀) (M : SubdivModel d) :
    IsLocalSubdivPushout L₀ φ M (localSubdiv L₀ φ M)
      (localSubdivInl L₀ φ M) (localSubdivInr L₀ φ M) := by
  constructor
  · intro n x
    dsimp only [localSubdivInl, localSubdivInr]
    rw [localSubdivInrVal_false L₀ φ M n (M.boundaryIncl.app n x) (M.isInterior_boundary n x)]
    rw [M.toBoundary_boundaryIncl n x]
  · intro Z u v huv
    let w := localSubdivDesc L₀ φ M Z u v huv
    refine ⟨w, fun _ _ => rfl, ?_, ?_⟩
    · intro n x
      dsimp only [localSubdivInr, w, localSubdivDesc]
      cases h : M.isInterior n x
      · rw [localSubdivInrVal_false L₀ φ M n x h]
        dsimp only
        rw [← huv n (M.toBoundary n x h), M.boundaryIncl_toBoundary n x h]
      · rw [localSubdivInrVal_true L₀ φ M n x h]
    · intro w' hw1 hw2 n p
      cases p with
      | inl y => exact hw1 n y
      | inr x =>
        cases x with
        | mk x hx =>
          have hinr : (localSubdivInr L₀ φ M).app n x = Sum.inr ⟨x, hx⟩ :=
            localSubdivInrVal_true L₀ φ M n x hx
          rw [← hinr, hw2 n x]
          dsimp only [w, localSubdivDesc]
          rw [hinr]

private def standardModel (d : Nat) : SubdivModel d where
  space := standardSimplex d
  boundaryIncl := boundaryInclMap d
  approx := ssetId (standardSimplex d)
  approx_boundary := fun _ _ => rfl
  isInterior := fun _ α => isSurjBool α
  isInterior_boundary := fun _ σ => (isSurjBool_false_iff σ.val).mpr σ.property
  toBoundary := fun _ α h => ⟨α, (isSurjBool_false_iff α).mp h⟩
  boundaryIncl_toBoundary := fun _ _ _ => rfl
  toBoundary_boundaryIncl := fun _ _ => rfl

private def buildLocalSubdivStep {d : Nat} (L₀ : SSet)
    (φ : SSetHom (boundarySimplex d) L₀) (M : SubdivModel d) :
    LocalSubdivStep (localSubdiv L₀ φ M) (localSubdiv L₀ φ (standardModel d)) :=
  let stdM := standardModel d
  let inlK := localSubdivInl L₀ φ M
  let inrK := localSubdivInr L₀ φ M
  let inlL := localSubdivInl L₀ φ stdM
  let inrL := localSubdivInr L₀ φ stdM
  let v : SSetHom M.space (localSubdiv L₀ φ stdM) := ssetComp inrL M.approx
  let huv : ∀ k (b : (boundarySimplex d).obj k),
      v.app k (M.boundaryIncl.app k b) = inlL.app k (φ.app k b) := by
    intro k b
    dsimp only [v, ssetComp]
    rw [M.approx_boundary k b]
    exact (localSubdiv_isPushout L₀ φ stdM).1 k b
  { dim := d
    base := L₀
    attach := φ
    model := M
    stdModel := stdM
    stdModel_is_std := rfl
    inlK := inlK
    inrK := inrK
    pushoutK := localSubdiv_isPushout L₀ φ M
    inlL := inlL
    inrL := inrL
    pushoutL := localSubdiv_isPushout L₀ φ stdM
    approx := localSubdivDesc L₀ φ M (localSubdiv L₀ φ stdM) inlL v huv
    approx_fixes_base := fun _ _ => rfl }

private def isFinerApprox {K L : SSet} : IsFiner K L → SSetHom K L
  | .refl L => ssetId L
  | .iso e => e.toHom
  | .step s => s.approx
  | .trans h1 h2 => ssetComp (isFinerApprox h2) (isFinerApprox h1)

/-! ## Section 3: Local Edge Subdivision Model (`SubdivModel 1`) -/

private def fin2ToEdgeVert (i : Fin 2) : EdgeVert :=
  match i.val with
  | 0 => .v0
  | _ => .v1

private theorem edgeVertRank_fin2 (i : Fin 2) : edgeVertRank (fin2ToEdgeVert i) = i.val := by
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 =>
    exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv)))

private def edgeVertToFin2 : EdgeVert → Fin 2
  | .v0 => ⟨0, Nat.zero_lt_succ 1⟩
  | .v1 => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
  | .vm => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩

private def hasEdgeVm (n : Nat) (f : Fin (n + 1) → EdgeVert) : Nat → Bool
  | 0 => false
  | k + 1 =>
    if h : k < n + 1 then
      match f ⟨k, h⟩ with
      | .vm => true
      | _ => hasEdgeVm n f k
    else false

private theorem hasEdgeVm_false_iff (n : Nat) (f : Fin (n + 1) → EdgeVert) :
    ∀ k : Nat, k ≤ n + 1 → (hasEdgeVm n f k = false ↔ ∀ i : Fin (n + 1), i.val < k → f i ≠ .vm)
  | 0, _ => ⟨fun _ _ hi => False.elim (Nat.not_lt_zero _ hi), fun _ => rfl⟩
  | k + 1, hk => by
    have hklt : k < n + 1 := Nat.lt_of_succ_le hk
    have hkle : k ≤ n + 1 := Nat.le_of_lt hklt
    unfold hasEdgeVm
    rw [dif_pos hklt]
    cases hf : f ⟨k, hklt⟩
    · simp only [hasEdgeVm_false_iff n f k hkle]
      constructor
      · intro hall i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | hEq
        · exact hall i hlt
        · have hi' : i = ⟨k, hklt⟩ := Fin.ext hEq
          rw [hi', hf]; decide
      · intro hall i hi
        exact hall i (Nat.lt_succ_of_lt hi)
    · simp only [hasEdgeVm_false_iff n f k hkle]
      constructor
      · intro hall i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | hEq
        · exact hall i hlt
        · have hi' : i = ⟨k, hklt⟩ := Fin.ext hEq
          rw [hi', hf]; decide
      · intro hall i hi
        exact hall i (Nat.lt_succ_of_lt hi)
    · constructor
      · intro h; cases h
      · intro hall
        exact False.elim (hall ⟨k, hklt⟩ (Nat.lt_succ_self k) hf)

private def edgeBoundaryIncl : SSetHom (boundarySimplex 1) (nerve edgeSubdivComplex) where
  app := fun _ σ =>
    ⟨fun i => fin2ToEdgeVert (σ.val.toFun i),
      ⟨fun i j h => by
        dsimp only [edgeSubdivComplex]
        rw [edgeVertRank_fin2, edgeVertRank_fin2]
        exact σ.val.monotone i j h,
       match σ.property with
       | ⟨j, hj⟩ => by
         rcases j with ⟨vj, hvj⟩
         match vj with
         | 0 =>
           right
           intro i
           left
           dsimp only
           rcases hfi : σ.val.toFun i with ⟨vi, hvi⟩
           match vi with
           | 0 => exact False.elim (hj i hfi)
           | 1 => rfl
           | _ + 2 =>
             exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hvi)))
         | 1 =>
           left
           intro i
           left
           dsimp only
           rcases hfi : σ.val.toFun i with ⟨vi, hvi⟩
           match vi with
           | 0 => rfl
           | 1 => exact False.elim (hj i hfi)
           | _ + 2 =>
             exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hvi)))
         | _ + 2 =>
           exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hvj)))⟩⟩
  naturality := fun _ _ => rfl

private def edgeApprox : SSetHom (nerve edgeSubdivComplex) (standardSimplex 1) where
  app := fun _ σ =>
    ⟨fun i => edgeVertToFin2 (σ.val i), fun i j h => by
      have hle := σ.property.1 i j h
      cases h1 : σ.val i <;> cases h2 : σ.val j <;> simp [edgeVertToFin2]
      · rw [h1, h2] at hle; exact False.elim (Nat.not_succ_le_zero 0 hle)
      · rw [h1, h2] at hle; exact False.elim (Nat.not_succ_le_zero 1 hle)⟩
  naturality := fun _ _ => rfl

private def edgeSubdivModel : SubdivModel 1 where
  space := nerve edgeSubdivComplex
  boundaryIncl := edgeBoundaryIncl
  approx := edgeApprox
  approx_boundary := fun _ σ => by
    apply monoMap_ext
    intro i
    dsimp only [edgeApprox, edgeBoundaryIncl, boundaryInclMap]
    rcases hfi : σ.val.toFun i with ⟨vi, hvi⟩
    match vi with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 =>
      exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hvi)))
  isInterior := fun n σ => hasEdgeVm n σ.val (n + 1)
  isInterior_boundary := fun n σ => by
    dsimp only [edgeBoundaryIncl]
    rw [hasEdgeVm_false_iff n _ (n + 1) (Nat.le_refl _)]
    intro i _
    rcases σ.val.toFun i with ⟨vi, hvi⟩
    match vi with
    | 0 => intro h; cases h
    | 1 => intro h; cases h
    | _ + 2 =>
      exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hvi)))
  toBoundary := fun n σ h =>
    have hno : ∀ i : Fin (n + 1), σ.val i ≠ .vm :=
      fun i => (hasEdgeVm_false_iff n σ.val (n + 1) (Nat.le_refl _)).mp h i i.isLt
    ⟨edgeApprox.app n σ,
      match σ.property.2 with
      | Or.inl h0 =>
        ⟨⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩, fun i => by
          dsimp only [edgeApprox]
          rcases h0 i with hv0 | hvm
          · rw [hv0]; decide
          · exact False.elim (hno i hvm)⟩
      | Or.inr h1 =>
        ⟨⟨0, Nat.zero_lt_succ 1⟩, fun i => by
          dsimp only [edgeApprox]
          rcases h1 i with hv1 | hvm
          · rw [hv1]; decide
          · exact False.elim (hno i hvm)⟩⟩
  boundaryIncl_toBoundary := fun n σ h => by
    have hno : ∀ i : Fin (n + 1), σ.val i ≠ .vm :=
      fun i => (hasEdgeVm_false_iff n σ.val (n + 1) (Nat.le_refl _)).mp h i i.isLt
    apply Subtype.ext
    funext i
    dsimp only [edgeBoundaryIncl, edgeApprox]
    cases hvi : σ.val i
    · rfl
    · rfl
    · exact False.elim (hno i hvi)
  toBoundary_boundaryIncl := fun _ σ => by
    apply Subtype.ext
    apply monoMap_ext
    intro i
    dsimp only [edgeApprox, edgeBoundaryIncl]
    rcases σ.val.toFun i with ⟨vi, hvi⟩
    match vi with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 =>
      exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hvi)))

private theorem edgeSubdiv_contractible : IsSimpliciallyContractible (nerve edgeSubdivComplex) := by
  let vm0 : (nerve edgeSubdivComplex).obj 0 :=
    ⟨fun _ => .vm, ⟨fun _ _ _ => Nat.le_refl 2, Or.inl (fun _ => Or.inr rfl)⟩⟩
  refine ⟨vm0, ⟨{
    hom := {
      app := fun _ p =>
        ⟨fun i => if (p.2.toFun i).val == 0 then p.1.val i else .vm,
          ⟨fun i j h => by
            dsimp only [edgeSubdivComplex]
            have h1 := p.1.property.1 i j h
            have h2 := p.2.monotone i j h
            cases hbj : ((p.2.toFun j).val == 0)
            · cases ((p.2.toFun i).val == 0)
              · exact Nat.le_refl 2
              · simp only [Bool.false_eq_true, ↓reduceIte]; cases p.1.val i <;> decide
            · have hj : (p.2.toFun j).val = 0 := beq_iff_eq.mp hbj
              have hi : (p.2.toFun i).val = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans h2 (Nat.le_of_eq hj))
              have hbi : ((p.2.toFun i).val == 0) = true := by rw [hi]; rfl
              rw [hbi]
              exact h1,
           match p.1.property.2 with
           | Or.inl h0 => Or.inl (fun i => by
               dsimp only
               cases ((p.2.toFun i).val == 0)
               · exact Or.inr rfl
               · exact h0 i)
           | Or.inr h1 => Or.inr (fun i => by
               dsimp only
               cases ((p.2.toFun i).val == 0)
               · exact Or.inr rfl
               · exact h1 i)⟩⟩
      naturality := fun _ _ => rfl }
    at_zero := fun _ _ => by apply Subtype.ext; funext i; rfl
    at_one := fun _ _ => by apply Subtype.ext; funext i; rfl }⟩⟩

private theorem edgeSubdiv_no_section :
    ¬ ∃ s : SSetHom (standardSimplex 1) edgeSubdivModel.space,
        ∀ n x, s.app n ((boundaryInclMap 1).app n x) = edgeSubdivModel.boundaryIncl.app n x := by
  rintro ⟨s, hs⟩
  let v0b : (boundarySimplex 1).obj 0 :=
    ⟨⟨fun _ => ⟨0, Nat.zero_lt_succ 1⟩, fun _ _ _ => Nat.le_refl 0⟩,
     ⟨⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩, fun _ h => by cases h⟩⟩
  let v1b : (boundarySimplex 1).obj 0 :=
    ⟨⟨fun _ => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩, fun _ _ _ => Nat.le_refl 1⟩,
     ⟨⟨0, Nat.zero_lt_succ 1⟩, fun _ h => by cases h⟩⟩
  let e : (standardSimplex 1).obj 1 := monoId 1
  let σ := s.app 1 e
  have h0 : σ.val ⟨0, Nat.zero_lt_succ 1⟩ = .v0 := by
    have hnat := s.naturality v0b.val e
    have hcomp : (standardSimplex 1).map v0b.val e = (boundaryInclMap 1).app 0 v0b := rfl
    rw [hcomp, hs 0 v0b] at hnat
    have hv := congrArg (fun τ => τ.val ⟨0, Nat.zero_lt_succ 0⟩) hnat
    exact hv.symm
  have h1 : σ.val ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ = .v1 := by
    have hnat := s.naturality v1b.val e
    have hcomp : (standardSimplex 1).map v1b.val e = (boundaryInclMap 1).app 0 v1b := rfl
    rw [hcomp, hs 0 v1b] at hnat
    have hv := congrArg (fun τ => τ.val ⟨0, Nat.zero_lt_succ 0⟩) hnat
    exact hv.symm
  rcases σ.property.2 with hf0 | hf1
  · rcases hf0 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ with hEq | hEq
    · rw [h1] at hEq; cases hEq
    · rw [h1] at hEq; cases hEq
  · rcases hf1 ⟨0, Nat.zero_lt_succ 1⟩ with hEq | hEq
    · rw [h0] at hEq; cases hEq
    · rw [h0] at hEq; cases hEq

/-! ## Section 4: Local 2-Simplex Star Subdivision Model (`SubdivModel 2`) vs. Barycentric -/

private def fin3ToStar2Vert (i : Fin 3) : Star2Vert :=
  match i.val with
  | 0 => .v0
  | 1 => .v1
  | _ => .v2

private def star2VertToFin3 : Star2Vert → Fin 3
  | .v0 => ⟨0, Nat.zero_lt_succ 2⟩
  | .v1 => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
  | .v2 => ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩
  | .vc => ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩

private def hasStar2Vc (n : Nat) (f : Fin (n + 1) → Star2Vert) : Nat → Bool
  | 0 => false
  | k + 1 =>
    if h : k < n + 1 then
      match f ⟨k, h⟩ with
      | .vc => true
      | _ => hasStar2Vc n f k
    else false

private theorem hasStar2Vc_false_iff (n : Nat) (f : Fin (n + 1) → Star2Vert) :
    ∀ k : Nat, k ≤ n + 1 → (hasStar2Vc n f k = false ↔ ∀ i : Fin (n + 1), i.val < k → f i ≠ .vc)
  | 0, _ => ⟨fun _ _ hi => False.elim (Nat.not_lt_zero _ hi), fun _ => rfl⟩
  | k + 1, hk => by
    have hklt : k < n + 1 := Nat.lt_of_succ_le hk
    have hkle : k ≤ n + 1 := Nat.le_of_lt hklt
    unfold hasStar2Vc
    rw [dif_pos hklt]
    cases hf : f ⟨k, hklt⟩
    · simp only [hasStar2Vc_false_iff n f k hkle]
      constructor
      · intro hall i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | hEq
        · exact hall i hlt
        · have hi' : i = ⟨k, hklt⟩ := Fin.ext hEq
          rw [hi', hf]; decide
      · intro hall i hi
        exact hall i (Nat.lt_succ_of_lt hi)
    · simp only [hasStar2Vc_false_iff n f k hkle]
      constructor
      · intro hall i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | hEq
        · exact hall i hlt
        · have hi' : i = ⟨k, hklt⟩ := Fin.ext hEq
          rw [hi', hf]; decide
      · intro hall i hi
        exact hall i (Nat.lt_succ_of_lt hi)
    · simp only [hasStar2Vc_false_iff n f k hkle]
      constructor
      · intro hall i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | hEq
        · exact hall i hlt
        · have hi' : i = ⟨k, hklt⟩ := Fin.ext hEq
          rw [hi', hf]; decide
      · intro hall i hi
        exact hall i (Nat.lt_succ_of_lt hi)
    · constructor
      · intro h; cases h
      · intro hall
        exact False.elim (hall ⟨k, hklt⟩ (Nat.lt_succ_self k) hf)

private theorem star2VertRank_fin3 (i : Fin 3) : star2VertRank (fin3ToStar2Vert i) = i.val := by
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _ + 3 =>
    exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv))))

private def star2BoundaryIncl : SSetHom (boundarySimplex 2) (nerve star2SubdivComplex) where
  app := fun _ σ =>
    ⟨fun i => fin3ToStar2Vert (σ.val.toFun i),
      ⟨fun i j h => by
        dsimp only [star2SubdivComplex]
        rw [star2VertRank_fin3, star2VertRank_fin3]
        exact σ.val.monotone i j h,
       match σ.property with
       | ⟨j, hj⟩ => by
         rcases j with ⟨vj, hvj⟩
         match vj with
         | 0 =>
           right; right
           intro i hEq
           apply hj i
           apply Fin.ext
           have h := congrArg star2VertRank hEq
           rw [star2VertRank_fin3] at h
           exact h
         | 1 =>
           right; left
           intro i hEq
           apply hj i
           apply Fin.ext
           have h := congrArg star2VertRank hEq
           rw [star2VertRank_fin3] at h
           exact h
         | 2 =>
           left
           intro i hEq
           apply hj i
           apply Fin.ext
           have h := congrArg star2VertRank hEq
           rw [star2VertRank_fin3] at h
           exact h
         | _ + 3 =>
           exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hvj))))⟩⟩
  naturality := fun _ _ => rfl

private def star2Approx : SSetHom (nerve star2SubdivComplex) (standardSimplex 2) where
  app := fun _ σ =>
    ⟨fun i => star2VertToFin3 (σ.val i), fun i j h => by
      have hle := σ.property.1 i j h
      cases h1 : σ.val i <;> cases h2 : σ.val j <;> simp [star2VertToFin3]
      · rw [h1, h2] at hle; exact False.elim (Nat.not_succ_le_zero 0 hle)
      · rw [h1, h2] at hle; exact False.elim (Nat.not_succ_le_zero 1 hle)
      · rw [h1, h2] at hle; exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ hle))
      · rw [h1, h2] at hle; exact False.elim (Nat.not_succ_le_zero 2 hle)
      · rw [h1, h2] at hle; exact False.elim (Nat.not_succ_le_zero 1 (Nat.le_of_succ_le_succ hle))⟩
  naturality := fun _ _ => rfl

private theorem star2VertToFin3_fin3ToStar2Vert (i : Fin 3) :
    star2VertToFin3 (fin3ToStar2Vert i) = i := by
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _ + 3 =>
    exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv))))

private def star2SubdivModel : SubdivModel 2 where
  space := nerve star2SubdivComplex
  boundaryIncl := star2BoundaryIncl
  approx := star2Approx
  approx_boundary := fun _ σ => by
    apply monoMap_ext
    intro i
    exact star2VertToFin3_fin3ToStar2Vert (σ.val.toFun i)
  isInterior := fun n σ => hasStar2Vc n σ.val (n + 1)
  isInterior_boundary := fun n σ => by
    dsimp only [star2BoundaryIncl]
    rw [hasStar2Vc_false_iff n _ (n + 1) (Nat.le_refl _)]
    intro i _
    rcases σ.val.toFun i with ⟨vi, hvi⟩
    match vi with
    | 0 => intro h; cases h
    | 1 => intro h; cases h
    | 2 => intro h; cases h
    | _ + 3 =>
      exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hvi))))
  toBoundary := fun n σ h =>
    have hno : ∀ i : Fin (n + 1), σ.val i ≠ .vc :=
      fun i => (hasStar2Vc_false_iff n σ.val (n + 1) (Nat.le_refl _)).mp h i i.isLt
    ⟨star2Approx.app n σ,
      match σ.property.2 with
      | Or.inl h2 =>
        ⟨⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩, fun i => by
          dsimp only [star2Approx]
          cases hvi : σ.val i
          · decide
          · decide
          · exact False.elim (h2 i hvi)
          · exact False.elim (hno i hvi)⟩
      | Or.inr (Or.inl h1) =>
        ⟨⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩, fun i => by
          dsimp only [star2Approx]
          cases hvi : σ.val i
          · decide
          · exact False.elim (h1 i hvi)
          · decide
          · exact False.elim (hno i hvi)⟩
      | Or.inr (Or.inr h0) =>
        ⟨⟨0, Nat.zero_lt_succ 2⟩, fun i => by
          dsimp only [star2Approx]
          cases hvi : σ.val i
          · exact False.elim (h0 i hvi)
          · decide
          · decide
          · exact False.elim (hno i hvi)⟩⟩
  boundaryIncl_toBoundary := fun n σ h => by
    have hno : ∀ i : Fin (n + 1), σ.val i ≠ .vc :=
      fun i => (hasStar2Vc_false_iff n σ.val (n + 1) (Nat.le_refl _)).mp h i i.isLt
    apply Subtype.ext
    funext i
    dsimp only [star2BoundaryIncl, star2Approx]
    cases hvi : σ.val i
    · rfl
    · rfl
    · rfl
    · exact False.elim (hno i hvi)
  toBoundary_boundaryIncl := fun _ σ => by
    apply Subtype.ext
    apply monoMap_ext
    intro i
    exact star2VertToFin3_fin3ToStar2Vert (σ.val.toFun i)

private theorem star2Subdiv_contractible : IsSimpliciallyContractible (nerve star2SubdivComplex) := by
  let vc0 : (nerve star2SubdivComplex).obj 0 :=
    ⟨fun _ => .vc, ⟨fun _ _ _ => Nat.le_refl 3, Or.inl (fun _ h => by cases h)⟩⟩
  refine ⟨vc0, ⟨{
    hom := {
      app := fun _ p =>
        ⟨fun i => if (p.2.toFun i).val == 0 then p.1.val i else .vc,
          ⟨fun i j h => by
            dsimp only [star2SubdivComplex]
            have h1 := p.1.property.1 i j h
            have h2 := p.2.monotone i j h
            cases hbj : ((p.2.toFun j).val == 0)
            · cases ((p.2.toFun i).val == 0)
              · exact Nat.le_refl 3
              · simp only [Bool.false_eq_true, ↓reduceIte]; cases p.1.val i <;> decide
            · have hj : (p.2.toFun j).val = 0 := beq_iff_eq.mp hbj
              have hi : (p.2.toFun i).val = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans h2 (Nat.le_of_eq hj))
              have hbi : ((p.2.toFun i).val == 0) = true := by rw [hi]; rfl
              rw [hbi]
              exact h1,
           match p.1.property.2 with
           | Or.inl h2 => Or.inl (fun i => by
               dsimp only
               cases ((p.2.toFun i).val == 0)
               · intro h; cases h
               · exact h2 i)
           | Or.inr (Or.inl h1) => Or.inr (Or.inl (fun i => by
               dsimp only
               cases ((p.2.toFun i).val == 0)
               · intro h; cases h
               · exact h1 i))
           | Or.inr (Or.inr h0) => Or.inr (Or.inr (fun i => by
               dsimp only
               cases ((p.2.toFun i).val == 0)
               · intro h; cases h
               · exact h0 i))⟩⟩
      naturality := fun _ _ => rfl }
    at_zero := fun _ _ => by apply Subtype.ext; funext i; rfl
    at_one := fun _ _ => by apply Subtype.ext; funext i; rfl }⟩⟩

private theorem star2_no_surj_to_bary2 :
    ¬ ∃ f : Star2Vert → Bary2Vert, ∃ g : Bary2Vert → Star2Vert, ∀ b, f (g b) = b := by
  rintro ⟨f, g, hfg⟩
  have hinj : ∀ a b : Bary2Vert, g a = g b → a = b := fun a b h => by
    have := congrArg f h
    rw [hfg a, hfg b] at this
    exact this
  have h5 : ∀ x1 x2 x3 x4 x5 : Star2Vert,
      x1 = x2 ∨ x1 = x3 ∨ x1 = x4 ∨ x1 = x5 ∨
      x2 = x3 ∨ x2 = x4 ∨ x2 = x5 ∨
      x3 = x4 ∨ x3 = x5 ∨ x4 = x5 := by
    intro x1 x2 x3 x4 x5
    cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> decide
  rcases h5 (g .s0) (g .s1) (g .s2) (g .s01) (g .s02) with
    h | h | h | h | h | h | h | h | h | h
  · exact absurd (hinj .s0 .s1 h) (by decide)
  · exact absurd (hinj .s0 .s2 h) (by decide)
  · exact absurd (hinj .s0 .s01 h) (by decide)
  · exact absurd (hinj .s0 .s02 h) (by decide)
  · exact absurd (hinj .s1 .s2 h) (by decide)
  · exact absurd (hinj .s1 .s01 h) (by decide)
  · exact absurd (hinj .s1 .s02 h) (by decide)
  · exact absurd (hinj .s2 .s01 h) (by decide)
  · exact absurd (hinj .s2 .s02 h) (by decide)
  · exact absurd (hinj .s01 .s02 h) (by decide)

private def star2Edge01 : (nerve star2SubdivComplex).obj 1 :=
  ⟨fun i => if i.val == 0 then .v0 else .v1,
   ⟨fun i j h => by
      dsimp only [star2SubdivComplex]
      rcases i with ⟨vi, hvi⟩; rcases j with ⟨vj, hvj⟩
      match vi, vj with
      | 0, 0 => exact Nat.le_refl 0
      | 0, 1 => exact Nat.zero_le 1
      | 1, 1 => exact Nat.le_refl 1
      | 1, 0 => exact False.elim (Nat.not_succ_le_zero 0 h)
      | _ + 2, _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hvi)))
      | _, _ + 2 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hvj))),
    Or.inl (fun i => by dsimp only; cases (i.val == 0) <;> (intro h; cases h))⟩⟩

private def star2Edge02 : (nerve star2SubdivComplex).obj 1 :=
  ⟨fun i => if i.val == 0 then .v0 else .v2,
   ⟨fun i j h => by
      dsimp only [star2SubdivComplex]
      rcases i with ⟨vi, hvi⟩; rcases j with ⟨vj, hvj⟩
      match vi, vj with
      | 0, 0 => exact Nat.le_refl 0
      | 0, 1 => exact Nat.zero_le 2
      | 1, 1 => exact Nat.le_refl 2
      | 1, 0 => exact False.elim (Nat.not_succ_le_zero 0 h)
      | _ + 2, _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hvi)))
      | _, _ + 2 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hvj))),
    Or.inr (Or.inl (fun i => by dsimp only; cases (i.val == 0) <;> (intro h; cases h)))⟩⟩

private def star2Edge12 : (nerve star2SubdivComplex).obj 1 :=
  ⟨fun i => if i.val == 0 then .v1 else .v2,
   ⟨fun i j h => by
      dsimp only [star2SubdivComplex]
      rcases i with ⟨vi, hvi⟩; rcases j with ⟨vj, hvj⟩
      match vi, vj with
      | 0, 0 => exact Nat.le_refl 1
      | 0, 1 => exact Nat.le_succ 1
      | 1, 1 => exact Nat.le_refl 2
      | 1, 0 => exact False.elim (Nat.not_succ_le_zero 0 h)
      | _ + 2, _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hvi)))
      | _, _ + 2 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hvj))),
    Or.inr (Or.inr (fun i => by dsimp only; cases (i.val == 0) <;> (intro h; cases h)))⟩⟩

/-! ## Section 5: Higher-Dimensional Propagation (`edgeInTriComplex`) & Obstruction -/

private theorem edgeInTri_contractible : IsSimpliciallyContractible (nerve edgeInTriComplex) := by
  let v20 : (nerve edgeInTriComplex).obj 0 :=
    ⟨fun _ => .v2, ⟨fun _ _ _ => Nat.le_refl 3, Or.inl (fun _ h => by cases h)⟩⟩
  refine ⟨v20, ⟨{
    hom := {
      app := fun _ p =>
        ⟨fun i => if (p.2.toFun i).val == 0 then p.1.val i else .v2,
          ⟨fun i j h => by
            dsimp only [edgeInTriComplex]
            have h1 := p.1.property.1 i j h
            have h2 := p.2.monotone i j h
            cases hbj : ((p.2.toFun j).val == 0)
            · cases ((p.2.toFun i).val == 0)
              · exact Nat.le_refl 3
              · simp only [Bool.false_eq_true, ↓reduceIte]; cases p.1.val i <;> decide
            · have hj : (p.2.toFun j).val = 0 := beq_iff_eq.mp hbj
              have hi : (p.2.toFun i).val = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans h2 (Nat.le_of_eq hj))
              have hbi : ((p.2.toFun i).val == 0) = true := by rw [hi]; rfl
              rw [hbi]
              exact h1,
           match p.1.property.2 with
           | Or.inl h1 => Or.inl (fun i => by
               dsimp only
               cases ((p.2.toFun i).val == 0)
               · intro h; cases h
               · exact h1 i)
           | Or.inr h0 => Or.inr (fun i => by
               dsimp only
               cases ((p.2.toFun i).val == 0)
               · intro h; cases h
               · exact h0 i)⟩⟩
      naturality := fun _ _ => rfl }
    at_zero := fun _ _ => by apply Subtype.ext; funext i; rfl
    at_one := fun _ _ => by apply Subtype.ext; funext i; rfl }⟩⟩

private def edgeInTriApproxComb : CombSubdivMap edgeInTriComplex (stdComplex 2) where
  onVert
    | .v0 => ⟨0, Nat.zero_lt_succ 2⟩
    | .v1 => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
    | .vm => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
    | .v2 => ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩
  mono := fun u v h => by
    dsimp only [edgeInTriComplex, stdComplex] at h ⊢
    cases u <;> cases v <;> first | decide | exact absurd h (by decide)
  preserves_face := fun _ _ => trivial

private def edgeVertToEdgeInTri : EdgeVert → EdgeInTriVert
  | .v0 => .v0
  | .v1 => .v1
  | .vm => .vm

private def edgeIntoEdgeInTriComb : CombSubdivMap edgeSubdivComplex edgeInTriComplex where
  onVert := edgeVertToEdgeInTri
  mono := fun u v h => by
    dsimp only [edgeSubdivComplex, edgeInTriComplex] at h ⊢
    cases u <;> cases v <;> first | decide | exact absurd h (by decide)
  preserves_face := fun f hf =>
    match hf with
    | Or.inl h0 => Or.inl (fun i => by
        dsimp only
        rcases h0 i with hv0 | hvm
        · rw [hv0]; decide
        · rw [hvm]; decide)
    | Or.inr h1 => Or.inr (fun i => by
        dsimp only
        rcases h1 i with hv1 | hvm
        · rw [hv1]; decide
        · rw [hvm]; decide)

private theorem edgeInTri_no_vertex_fixing_map :
    ¬ ∃ f : SSetHom (standardSimplex 2) (nerve edgeInTriComplex),
      (f.app 0 ⟨fun _ => ⟨0, Nat.zero_lt_succ 2⟩, fun _ _ _ => Nat.le_refl 0⟩).val ⟨0, Nat.zero_lt_succ 0⟩ = .v0 ∧
      (f.app 0 ⟨fun _ => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩, fun _ _ _ => Nat.le_refl 1⟩).val ⟨0, Nat.zero_lt_succ 0⟩ = .v1 ∧
      (f.app 0 ⟨fun _ => ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩, fun _ _ _ => Nat.le_refl 2⟩).val ⟨0, Nat.zero_lt_succ 0⟩ = .v2 := by
  rintro ⟨f, hf0, hf1, _⟩
  let τ := f.app 2 (monoId 2)
  let α0 : MonoMap 0 2 := ⟨fun _ => ⟨0, Nat.zero_lt_succ 2⟩, fun _ _ _ => Nat.le_refl 0⟩
  let α1 : MonoMap 0 2 := ⟨fun _ => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩, fun _ _ _ => Nat.le_refl 1⟩
  have h0 : τ.val ⟨0, Nat.zero_lt_succ 2⟩ = .v0 := by
    have hnat := f.naturality α0 (monoId 2)
    have hv := congrArg (fun σ => σ.val ⟨0, Nat.zero_lt_succ 0⟩) hnat
    exact hv.symm.trans hf0
  have h1 : τ.val ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ = .v1 := by
    have hnat := f.naturality α1 (monoId 2)
    have hv := congrArg (fun σ => σ.val ⟨0, Nat.zero_lt_succ 0⟩) hnat
    exact hv.symm.trans hf1
  rcases τ.property.2 with hno1 | hno0
  · exact hno1 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ h1
  · exact hno0 ⟨0, Nat.zero_lt_succ 2⟩ h0

/-! ## Section 6: Purely Combinatorial Subdivision Maps (No Geometric Realization) -/

private def edgeApproxComb : CombSubdivMap edgeSubdivComplex (stdComplex 1) where
  onVert := edgeVertToFin2
  mono := fun u v h => by
    dsimp only [edgeSubdivComplex, stdComplex] at h ⊢
    cases u <;> cases v <;> first | decide | exact absurd h (by decide)
  preserves_face := fun _ _ => trivial

private def star2ApproxComb : CombSubdivMap star2SubdivComplex (stdComplex 2) where
  onVert := star2VertToFin3
  mono := fun u v h => by
    dsimp only [star2SubdivComplex, stdComplex] at h ⊢
    cases u <;> cases v <;> first | decide | exact absurd h (by decide)
  preserves_face := fun _ _ => trivial

private def bary2VertToFin3 : Bary2Vert → Fin 3
  | .s0 => ⟨0, Nat.zero_lt_succ 2⟩
  | .s1 => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
  | .s2 => ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩
  | .s01 => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
  | .s02 => ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩
  | .s12 => ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩
  | .s012 => ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩

private def bary2ApproxComb : CombSubdivMap barycentricSd2Complex (stdComplex 2) where
  onVert := bary2VertToFin3
  mono := fun u v h => by
    dsimp only [barycentricSd2Complex, stdComplex] at h ⊢
    cases u <;> cases v <;> first | decide | cases h
  preserves_face := fun _ _ => trivial

/-! ## Main Theorem Assembly -/

private theorem main_proof : type_of% @OMA.S_mo_322890.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1
    exact ⟨
      fun d L₀ φ M => ⟨localSubdiv L₀ φ M, localSubdiv L₀ φ (standardModel d), ⟨buildLocalSubdivStep L₀ φ M⟩⟩,
      fun L => ⟨.refl L⟩,
      fun _ _ _ ⟨h1⟩ ⟨h2⟩ => ⟨.trans h1 h2⟩,
      fun _ _ h => ⟨isFinerApprox h⟩⟩
  · -- Part 2
    exact ⟨
      ⟨edgeSubdivModel, rfl, edgeSubdiv_contractible, edgeSubdiv_no_section⟩,
      ⟨star2SubdivModel, rfl, star2Subdiv_contractible, star2_no_surj_to_bary2,
        ⟨star2Edge01, star2Edge02, star2Edge12,
          (fun h => by cases h), (fun h => by cases h), (fun h => by cases h),
          rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩
  · -- Part 3
    exact ⟨
      edgeInTri_contractible,
      ⟨edgeInTriApproxComb, edgeIntoEdgeInTriComb, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      edgeInTri_no_vertex_fixing_map⟩
  · -- Part 4
    exact ⟨
      ⟨edgeApproxComb, rfl, rfl, fun _ => rfl⟩,
      ⟨star2ApproxComb, rfl, rfl, rfl, fun _ => rfl⟩,
      ⟨bary2ApproxComb, rfl, rfl, rfl, fun _ => rfl⟩,
      fun _ _ α => isSurjBool_false_iff α⟩

end OMA.P_mo_322890

theorem OMA.solution : type_of% @OMA.S_mo_322890.main :=
  OMA.P_mo_322890.main_proof
