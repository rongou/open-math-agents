import OMAStatements.S_opg_57_regular_moore_graph

/-!
# A permutation array criterion for the missing Moore graph

Use 56 non-reference fibres and adjoin the reference fibre with identity
matchings. Only pairs of non-reference fibres have constraints in H1.
Their no-return constraint implies separation of all incoming matchings,
so even the missing reference cases of the covering property follow.

The construction below is uniform in the size of the alphabet. It builds
the graph and proves the upper distance bound first. The earlier cage
reduction starts from a lower girth bound. Background: Hoffman and Singleton
(1960), and Open Problem Garden, 57-regular Moore graph.
-/

namespace OMA.R_opg_57_regular_moore_graph_R2
open SimpleGraph
open scoped Classical

private theorem completeArray {X : Type} [Fintype X]
    (P : X → X → Equiv.Perm X)
    (diag : ∀ i x, P i i x = x)
    (rev : ∀ i j x, P j i (P i j x) = x)
    (avoid : ∀ i j, i ≠ j → ∀ x k, k ≠ j → P k j (P i k x) ≠ x)
    (sep : ∀ i j, i ≠ j → ∀ x, Function.Injective
      (fun k : {k : X // k ≠ j} => P k.val j (P i k.val x))) :
    ∃ Q : Option X → Option X → Equiv.Perm X,
      (∀ i x, Q i i x = x) ∧ (∀ i j x, Q j i (Q i j x) = x) ∧
      ∀ i j, i ≠ j → ∀ x y, ∃ k, k ≠ j ∧ Q k j (Q i k x) = y := by
  let Q : Option X → Option X → Equiv.Perm X
    | some i, some j => P i j
    | _, _ => Equiv.refl X
  have qr (i j) (x) : Q j i (Q i j x) = x := by
    cases i <;> cases j <;> first | rfl | exact rev _ _ _
  have qd (i) (x) : Q i i x = x := by
    cases i <;> first | rfl | exact diag _ _
  have der (i j) (ne : i ≠ j) (x) : P i j x ≠ x := by
    simpa only [diag] using avoid i j ne x i ne
  have apart (i j l : X) (hi : i ≠ j) (hl : l ≠ j) (x)
      (h : P i j x = P l j x) : i = l := by
    by_contra ne
    apply avoid i l ne x j (Ne.symm hl)
    rw [h,rev]
  have onto (j : Option X) (g : {k : Option X // k ≠ j} → X)
      (hg : Function.Injective g) : Function.Surjective g := by
    refine ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg,?_⟩).surjective
    change Fintype.card {k : Option X // ¬ k = j} = _
    rw [Fintype.card_subtype_compl (fun k => k = j),Fintype.card_subtype_eq,
      Fintype.card_option,Nat.add_sub_cancel]
  have incoming (j x y : X) : ∃ k : Option X, k ≠ some j ∧ Q k (some j) x = y := by
    let g (k : {k : Option X // k ≠ some j}) := Q k.val (some j) x
    have hg : Function.Injective g := by
      rintro ⟨_ | i,hi⟩ ⟨_ | l,hl⟩ he <;> apply Subtype.ext
      · rfl
      · exact False.elim (der l j (fun h => hl (congrArg some h)) x he.symm)
      · exact False.elim (der i j (fun h => hi (congrArg some h)) x he)
      · exact congrArg some (apart i j l (fun h => hi (congrArg some h))
          (fun h => hl (congrArg some h)) x he)
    obtain ⟨k,hk⟩ := onto _ g hg y
    exact ⟨k.val,k.property,hk⟩
  refine ⟨Q,qd,qr,?_⟩
  rintro (_ | i) (_ | j) ne x y
  · exact False.elim (ne rfl)
  · obtain ⟨k,hk,he⟩ := incoming j x y
    exact ⟨k,hk,by cases k <;> exact he⟩
  · obtain ⟨k,hk,he⟩ := incoming i y x
    cases k with
    | none =>
      refine ⟨some i,by simp,?_⟩
      change y = x at he
      change P i i x = y
      rw [diag,he]
    | some k =>
      refine ⟨some k,by simp,?_⟩
      change P k i y = x at he
      change P i k x = y
      rw [← he,rev]
  · have ij : i ≠ j := fun e => ne (congrArg some e)
    let g (k : {k : Option X // k ≠ some j}) := Q k.val (some j) (Q (some i) k.val x)
    have hg : Function.Injective g := by
      rintro ⟨_ | k,hk⟩ ⟨_ | l,hl⟩ he <;> apply Subtype.ext
      · rfl
      · exact False.elim (avoid i j ij x l (fun h => hl (congrArg some h)) he.symm)
      · exact False.elim (avoid i j ij x k (fun h => hk (congrArg some h)) he)
      · have eq := sep i j ij x (a₁ := ⟨k,fun h => hk (congrArg some h)⟩)
          (a₂ := ⟨l,fun h => hl (congrArg some h)⟩) he
        exact congrArg some (congrArg Subtype.val eq)
    obtain ⟨k,hk⟩ := onto _ g hg y
    exact ⟨k.val,k.property,hk⟩

private theorem regular {X V : Type} [Fintype X] [Fintype V] (G : SimpleGraph V)
    (N : V → Option X → V) (inj : ∀ v, Function.Injective (N v))
    (adj : ∀ v w, G.Adj v w ↔ ∃ j, N v j = w) :
    ∀ v, Nat.card (G.neighborSet v) = Fintype.card X + 1 := by
  intro v
  let e : Option X → G.neighborSet v := fun j => ⟨N v j,(adj _ _).mpr ⟨j,rfl⟩⟩
  have bij : Function.Bijective e := by
    constructor
    · intro a b h
      exact inj v (congrArg Subtype.val h)
    · rintro ⟨w,hw⟩
      obtain ⟨j,rfl⟩ := (adj _ _).mp hw
      exact ⟨j,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective e bij),Nat.card_eq_fintype_card,Fintype.card_option]

private theorem toRegular {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (h : ∀ v, Nat.card (G.neighborSet v) = d) : G.IsRegularOfDegree d := by
  intro v
  rw [← G.card_neighborSet_eq_degree,← Nat.card_eq_fintype_card,h]

private theorem build {X : Type} [Fintype X]
    (Q : Option X → Option X → Equiv.Perm X)
    (diag : ∀ i x, Q i i x = x)
    (rev : ∀ i j x, Q j i (Q i j x) = x)
    (cover : ∀ i j, i ≠ j → ∀ x y, ∃ k, k ≠ j ∧ Q k j (Q i k x) = y) :
    ∃ G : SimpleGraph (Option (Option X × Option X)),
      (∀ v, Nat.card (G.neighborSet v) = Fintype.card X + 1) ∧ G.ediam ≤ 2 := by
  let N : (Option (Option X × Option X)) → Option X → (Option (Option X × Option X))
    | none, j => some (j,none)
    | some (i,none), none => none
    | some (i,none), some x => some (i,some x)
    | some (i,some x), j => if i = j then some (i,none) else some (j,some (Q i j x))
  have inj (v : (Option (Option X × Option X))) : Function.Injective (N v) := by
    rcases v with _ | ⟨i,_ | x⟩
    · intro a b h
      simpa [N] using h
    · rintro (_ | a) (_ | b) h <;> simp [N] at h ⊢
      exact h
    · intro a b h
      have label (j : Option X) : (N (some (i,some x)) j).map Prod.fst = some j := by
        by_cases h : i = j <;> simp [N,h]
      exact Option.some.inj ((label a).symm.trans ((congrArg (Option.map Prod.fst) h).trans (label b)))
  have back (v : (Option (Option X × Option X))) (j : Option X) : ∃ k, N (N v j) k = v := by
    rcases v with _ | ⟨i,_ | x⟩
    · exact ⟨none,rfl⟩
    · cases j with
      | none => exact ⟨i,rfl⟩
      | some x => exact ⟨i,by simp [N]⟩
    · by_cases eq : i = j
      · exact ⟨some x,by simp [N,eq]⟩
      · exact ⟨i,by simp [N,eq,Ne.symm eq,rev]⟩
  have loop (v : (Option (Option X × Option X))) (j) : N v j ≠ v := by
    rcases v with _ | ⟨i,_ | x⟩
    · simp [N]
    · cases j <;> simp [N]
    · by_cases eq : i = j
      · simp [N,eq]
      · simp [N,eq,Ne.symm eq]
  let G : SimpleGraph (Option (Option X × Option X)) := {
    Adj := fun v w => ∃ j, N v j = w
    symm := ⟨by rintro v _ ⟨j,rfl⟩; exact back v j⟩
    loopless := ⟨by rintro v ⟨j,h⟩; exact loop v j h⟩ }
  refine ⟨G,?_,?_⟩
  · exact regular G N inj (fun _ _ => Iff.rfl)
  · have step (v w : (Option (Option X × Option X))) (h : G.Adj v w) : G.edist v w ≤ 2 := by
      rw [edist_eq_one_iff_adj.mpr h]
      exact one_le_two
    have via (v w z : (Option (Option X × Option X))) (h : G.Adj v w) (g : G.Adj w z) : G.edist v z ≤ 2 := by
      apply G.edist_triangle (v := w) |>.trans
      rw [edist_eq_one_iff_adj.mpr h,edist_eq_one_iff_adj.mpr g,one_add_one_eq_two]
    have root (v : (Option (Option X × Option X))) : G.edist none v ≤ 2 := by
      rcases v with _ | ⟨i,_ | x⟩
      · simp
      · exact step _ _ ⟨i,rfl⟩
      · exact via _ (some (i,none)) _ ⟨i,rfl⟩ ⟨some x,rfl⟩
    have near (i : Option X) (v : (Option (Option X × Option X))) : G.edist (some (i,none)) v ≤ 2 := by
      rcases v with _ | ⟨j,_ | y⟩
      · exact step _ _ ⟨none,rfl⟩
      · exact via _ none _ ⟨none,rfl⟩ ⟨j,rfl⟩
      · by_cases h : i = j
        · subst j
          exact step _ _ ⟨some y,rfl⟩
        · exact via _ (some (i,some (Q j i y))) _ ⟨some (Q j i y),rfl⟩
            ⟨j,by simp [N,h,rev]⟩
    apply ediam_le_of_edist_le
    rintro (_ | ⟨i,_ | x⟩) v
    · exact root _
    · exact near _ _
    rcases v with _ | ⟨j,_ | y⟩
    · rw [edist_comm]; exact root _
    · rw [edist_comm]; exact near _ _
    by_cases h : i = j
    · subst j
      exact via _ (some (i,none)) _ ⟨i,by simp [N]⟩ ⟨some y,rfl⟩
    obtain ⟨k,hk,eq⟩ := cover i j h x y
    by_cases hi : i = k
    · subst k
      rw [diag] at eq
      exact step _ _ ⟨j,by simp [N,h,eq]⟩
    exact via _ (some (k,some (Q i k x))) _ ⟨k,by simp [N,hi]⟩
      ⟨j,by simp [N,hk,eq]⟩

/-- A normalised array on the non-reference fibres. The direct transition
is the term k = i. None of the 55 outputs is allowed to be x. -/
def H1 : Prop :=
  ∃ P : Fin 56 → Fin 56 → Equiv.Perm (Fin 56),
    (∀ i x, P i i x = x) ∧ (∀ i j x, P j i (P i j x) = x) ∧
    (∀ i j, i ≠ j → ∀ x k, k ≠ j → P k j (P i k x) ≠ x) ∧
    ∀ i j, i ≠ j → ∀ x, Function.Injective
      (fun k : {k : Fin 56 // k ≠ j} => P k.val j (P i k.val x))

/-- The equality case of the diameter-two upper bound, for arbitrary degree. -/
def H2 : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = d ^ 2 + 1 → G.IsRegularOfDegree d → G.ediam ≤ 2 →
      G.ediam = 2 ∧ G.egirth = 5

theorem main : H1 → H2 → type_of% @OMA.S_opg_57_regular_moore_graph.main := by
  rintro ⟨P,diag,rev,avoid,sep⟩ sharp
  obtain ⟨Q,qd,qr,cover⟩ := completeArray P diag rev avoid sep
  obtain ⟨G,reg,diam⟩ := build Q qd qr cover
  have order : Fintype.card (Option (Option (Fin 56) × Option (Fin 56))) = 57 ^ 2 + 1 := by
    norm_num [Fintype.card_option,Fintype.card_prod]
  rw [Fintype.card_fin] at reg
  have h := toRegular G 57 reg
  exact ⟨_,inferInstance,G,inferInstance,h,sharp 57 (by decide) _ G order h diam⟩

end OMA.R_opg_57_regular_moore_graph_R2
