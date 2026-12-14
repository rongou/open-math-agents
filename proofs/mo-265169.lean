import OMAStatements.S_mo_265169

/- Crux. Let P be the group on four generators with relator a²b²c²d².
For every subgroup U of P of finite index n, there exists a finite subset of U
of cardinality at most 2n+2 whose subgroup closure is U, and the set of group
homomorphisms from U to the cyclic group of order two has at least 2^(2n+2) elements. -/

open OMA.S_mo_265169
open scoped BigOperators

namespace OMA

private def squareRelator : FreeGroup (Fin 4) :=
  FreeGroup.of 0 ^ 2 * FreeGroup.of 1 ^ 2 * FreeGroup.of 2 ^ 2 * FreeGroup.of 3 ^ 2

private def squareRels : Set (FreeGroup (Fin 4)) := {squareRelator}

private abbrev CrosscapGroup := PresentedGroup squareRels

private abbrev Cyclic (p : ℕ) := Multiplicative (ZMod p)

private def finiteResidual (G : Type) [Group G] : Subgroup G :=
  ⨅ N : FiniteIndexNormalSubgroup G, N.toSubgroup

private instance finiteResidualNormal (G : Type) [Group G] : (finiteResidual G).Normal := by
  unfold finiteResidual
  exact Subgroup.normal_iInf_normal fun N => inferInstanceAs N.toSubgroup.Normal

private abbrev Counterexample := CrosscapGroup ⧸ finiteResidual CrosscapGroup

private theorem residualQuotientRF (G : Type) [Group G] :
    Group.ResiduallyFinite (G ⧸ finiteResidual G) := by
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom
  intro x hx
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (finiteResidual G) x
  have hg : g ∉ finiteResidual G := by
    rwa [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply]
  simp only [finiteResidual, Subgroup.mem_iInf, not_forall] at hg
  obtain ⟨N, hN⟩ := hg
  let f := QuotientGroup.map (finiteResidual G) N.toSubgroup (MonoidHom.id G)
    (iInf_le (fun N : FiniteIndexNormalSubgroup G => N.toSubgroup) N)
  refine ⟨G ⧸ N.toSubgroup, inferInstance, inferInstance, f, ?_⟩
  change (g : G ⧸ N.toSubgroup) ≠ 1
  exact fun h => hN ((QuotientGroup.eq_one_iff g).mp h)

private theorem squareOfRel :
    (PresentedGroup.of 0 : CrosscapGroup) ^ 2 *
      PresentedGroup.of 1 ^ 2 * PresentedGroup.of 2 ^ 2 * PresentedGroup.of 3 ^ 2 = 1 := by
  have h := PresentedGroup.one_of_mem (rels := squareRels)
    (x := squareRelator) (Set.mem_singleton _)
  simpa only [squareRelator, map_mul, map_pow, PresentedGroup.of] using h

private def restrictThree (f : CrosscapGroup →* Cyclic 3) : Fin 3 → Cyclic 3 :=
  fun i => f (PresentedGroup.of i.castSucc)

private theorem restrictThreeInjective : Function.Injective restrictThree := by
  intro f g h
  have h0 : f (PresentedGroup.of 0) = g (PresentedGroup.of 0) := congrFun h 0
  have h1 : f (PresentedGroup.of 1) = g (PresentedGroup.of 1) := congrFun h 1
  have h2 : f (PresentedGroup.of 2) = g (PresentedGroup.of 2) := congrFun h 2
  have hf := congrArg f squareOfRel
  have hg := congrArg g squareOfRel
  simp only [map_mul, map_pow, map_one] at hf hg
  rw [h0, h1, h2, ← hg, mul_right_inj] at hf
  have hs : Function.Injective (fun a : Cyclic 3 => a ^ 2) := by
    decide
  have h3 := hs hf
  apply PresentedGroup.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private def surfaceCharacter (f : Fin 4 → Cyclic 3) : Surface2 →* Cyclic 3 :=
  PresentedGroup.toGroup (f := f) (by
    intro r hr
    obtain rfl := Set.mem_singleton_iff.mp hr
    simp only [OMA.S_mo_265169.comm, map_mul, map_inv, FreeGroup.lift_apply_of]
    have trivial (a b : Cyclic 3) : a * b * a⁻¹ * b⁻¹ = 1 := by
      calc
        _ = (a * a⁻¹) * (b * b⁻¹) := by ac_rfl
        _ = 1 := by simp
    rw [trivial, trivial, one_mul])

private theorem surfaceCharacterInjective : Function.Injective surfaceCharacter := by
  intro f g h
  funext i
  have hi := congrArg (fun k : Surface2 →* Cyclic 3 => k (PresentedGroup.of i)) h
  simpa [surfaceCharacter] using hi

private theorem counterexampleNotSurface : ¬ Nonempty (Counterexample ≃* Surface2) := by
  rintro ⟨e⟩
  let q := QuotientGroup.mk' (finiteResidual CrosscapGroup)
  let F : (Fin 4 → Cyclic 3) → (Fin 3 → Cyclic 3) :=
    fun f => restrictThree ((surfaceCharacter f).comp (e.toMonoidHom.comp q))
  have hF : Function.Injective F := by
    intro a b hab
    apply surfaceCharacterInjective
    have he := restrictThreeInjective hab
    apply MonoidHom.ext
    intro x
    obtain ⟨y, rfl⟩ := (e.surjective.comp (QuotientGroup.mk'_surjective _)) x
    exact DFunLike.congr_fun he y
  have h := Fintype.card_le_of_injective F hF
  simp only [Fintype.card_fun, Fintype.card_fin] at h
  have hc : Fintype.card (Cyclic 3) = 3 := ZMod.card 3
  rw [hc] at h
  omega

/- A rooted tree is built by adding a fresh vertex along one edge at a time. -/
private inductive Grown {X E : Type} [DecidableEq X] [DecidableEq E]
    (src dst : E → X) (root : X) : Finset X → Finset E → Prop
  | start : Grown src dst root {root} ∅
  | add {S T e v} : Grown src dst root S T → v ∉ S →
      (src e = v ∧ dst e ∈ S ∨ dst e = v ∧ src e ∈ S) →
      Grown src dst root (insert v S) (insert e T)

section Trees

variable {X E : Type} [DecidableEq X] [DecidableEq E]
variable {src dst : E → X} {root : X} {S : Finset X} {T : Finset E}

private theorem Grown.internal (h : Grown src dst root S T) :
    ∀ e ∈ T, src e ∈ S ∧ dst e ∈ S := by
  induction h with
  | start => simp
  | @add S T e v h hv he ih =>
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rcases he with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp [h, Finset.mem_insert_of_mem]
    · exact ⟨Finset.mem_insert_of_mem (ih _ ha).1, Finset.mem_insert_of_mem (ih _ ha).2⟩

private theorem Grown.card (h : Grown src dst root S T) : T.card + 1 = S.card := by
  induction h with
  | start => simp
  | @add S T e v h hv he ih =>
    have het : e ∉ T := fun he' => he.elim
      (fun a => hv (a.1 ▸ (h.internal e he').1))
      (fun a => hv (a.1 ▸ (h.internal e he').2))
    simp only [Finset.card_insert_of_notMem hv, Finset.card_insert_of_notMem het]
    omega

private theorem Grown.leaf (h : Grown src dst root S T) (A : Finset E)
    (hA : A ⊆ T) (hne : A.Nonempty) :
    ∃ v e, e ∈ A ∧ (src e = v ∧ dst e ≠ v ∨ dst e = v ∧ src e ≠ v) ∧
      ∀ d ∈ A, d ≠ e → src d ≠ v ∧ dst d ≠ v := by
  induction h with
  | start => simpa using hne.ne_empty (Finset.subset_empty.mp hA)
  | @add S T e v h hv he ih =>
    by_cases ha : e ∈ A
    · refine ⟨v, e, ha, ?_, ?_⟩
      · rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact Or.inl ⟨h₁, fun h' => hv (h' ▸ h₂)⟩
        · exact Or.inr ⟨h₁, fun h' => hv (h' ▸ h₂)⟩
      · intro d hd hdne
        have hi := h.internal d ((Finset.mem_insert.mp (hA hd)).resolve_left hdne)
        exact ⟨fun h' => hv (h' ▸ hi.1), fun h' => hv (h' ▸ hi.2)⟩
    · exact ih (fun d hd => (Finset.mem_insert.mp (hA hd)).resolve_left
        (fun h' => ha (h' ▸ hd)))

private theorem growTree [Fintype X] (src dst : E → X) (root : X) (allow : E → Prop)
    (cross : ∀ S : Finset X, root ∈ S → S ≠ Finset.univ →
      ∃ e, allow e ∧ (src e ∈ S ∧ dst e ∉ S ∨ dst e ∈ S ∧ src e ∉ S)) :
    ∃ T : Finset E, Grown src dst root Finset.univ T ∧ ∀ e ∈ T, allow e := by
  suffices go : ∀ n : ℕ, ∀ (S : Finset X) (T : Finset E),
      (Finset.univ \ S).card = n → root ∈ S → Grown src dst root S T →
      (∀ e ∈ T, allow e) → ∃ T : Finset E,
        Grown src dst root Finset.univ T ∧ ∀ e ∈ T, allow e by
    exact go _ {root} ∅ rfl (by simp) .start (by simp)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S T hn hr hT ha
    by_cases hS : S = Finset.univ
    · exact ⟨T, hS ▸ hT, ha⟩
    obtain ⟨e, he, hsep⟩ := cross S hr hS
    have step (v : X) (hv : v ∉ S)
        (hjoin : src e = v ∧ dst e ∈ S ∨ dst e = v ∧ src e ∈ S) :
        ∃ T : Finset E, Grown src dst root Finset.univ T ∧ ∀ e ∈ T, allow e := by
      have hlt : (Finset.univ \ insert v S : Finset X).card < n := by
        rw [← hn]
        apply Finset.card_lt_card
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨Finset.sdiff_subset_sdiff_right _ (Finset.subset_insert v S), ?_⟩
        intro h
        have hm : v ∈ (Finset.univ \ S : Finset X) := by simp [hv]
        rw [← h] at hm
        simpa using hm
      refine ih _ hlt _ _ rfl (Finset.mem_insert_of_mem hr) (hT.add hv hjoin) ?_
      intro a ham
      rcases Finset.mem_insert.mp ham with rfl | ham
      · exact he
      · exact ha a ham
    rcases hsep with ⟨hs, hd⟩ | ⟨hd, hs⟩
    · exact step _ hd (Or.inr ⟨rfl, hs⟩)
    · exact step _ hs (Or.inl ⟨rfl, hd⟩)

end Trees

private def generator : Fin 4 → CrosscapGroup := PresentedGroup.of

private def startWord (i : Fin 4) : CrosscapGroup :=
  ![1, generator 0 ^ 2, generator 0 ^ 2 * generator 1 ^ 2,
    generator 0 ^ 2 * generator 1 ^ 2 * generator 2 ^ 2] i

private theorem startWord_zero : startWord 0 = 1 := rfl
private theorem startWord_one : startWord 1 = generator 0 ^ 2 := rfl
private theorem startWord_two : startWord 2 = generator 0 ^ 2 * generator 1 ^ 2 := rfl
private theorem startWord_three :
    startWord 3 = generator 0 ^ 2 * generator 1 ^ 2 * generator 2 ^ 2 := rfl

/- The action defines a graph on the cosets and a dual graph on the lifted relators.
  Each generator edge occurs twice across the lifted relators. -/
section CoverAction

variable (X : Type) [MulAction CrosscapGroup X]

private abbrev Edge := Fin 4 × X
private def tail (e : Edge X) : X := e.2
private def head (e : Edge X) : X := (generator e.1)⁻¹ • e.2
private def firstFace (e : Edge X) : X := startWord e.1 • e.2
private def secondFace (e : Edge X) : X := (startWord e.1 * generator e.1) • e.2

private def edgeFirst (i : Fin 4) (x : X) : Edge X := (i, (startWord i)⁻¹ • x)
private def edgeSecond (i : Fin 4) (x : X) : Edge X :=
  (i, (startWord i * generator i)⁻¹ • x)
private def faceEdges (x : X) : List (Edge X) :=
  (List.finRange 4).flatMap fun i => [edgeFirst X i x, edgeSecond X i x]

private theorem faceEdges_expanded (x : X) :
    faceEdges X x =
      [edgeFirst X 0 x, edgeSecond X 0 x, edgeFirst X 1 x, edgeSecond X 1 x,
        edgeFirst X 2 x, edgeSecond X 2 x, edgeFirst X 3 x, edgeSecond X 3 x] := rfl

private theorem edgeFirst_eq (i : Fin 4) (x : X) (e : Edge X) :
    edgeFirst X i x = e ↔ i = e.1 ∧ x = firstFace X e := by
  obtain ⟨j,y⟩ := e
  simp only [edgeFirst, Prod.mk.injEq, firstFace]
  constructor
  · rintro ⟨rfl,h⟩
    exact ⟨rfl, inv_smul_eq_iff.mp h⟩
  · rintro ⟨rfl,h⟩
    exact ⟨rfl, inv_smul_eq_iff.mpr h⟩

private theorem edgeSecond_eq (i : Fin 4) (x : X) (e : Edge X) :
    edgeSecond X i x = e ↔ i = e.1 ∧ x = secondFace X e := by
  obtain ⟨j,y⟩ := e
  simp only [edgeSecond, Prod.mk.injEq, secondFace]
  constructor
  · rintro ⟨rfl,h⟩
    exact ⟨rfl, inv_smul_eq_iff.mp h⟩
  · rintro ⟨rfl,h⟩
    exact ⟨rfl, inv_smul_eq_iff.mpr h⟩

private theorem edge_mem_face (e : Edge X) (x : X) :
    e ∈ faceEdges X x ↔ x = firstFace X e ∨ x = secondFace X e := by
  simp only [faceEdges, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false, eq_comm (a := e), edgeFirst_eq, edgeSecond_eq]
  constructor
  · rintro ⟨i, ⟨_, h⟩ | ⟨_, h⟩⟩
    · exact Or.inl h
    · exact Or.inr h
  · intro h
    exact ⟨e.1, h.elim (fun h' => Or.inl ⟨rfl,h'⟩) (fun h' => Or.inr ⟨rfl,h'⟩)⟩

private theorem edge_count_face [DecidableEq X] (e : Edge X) (x : X) :
    (faceEdges X x).count e =
      (if x = firstFace X e then 1 else 0) + (if x = secondFace X e then 1 else 0) := by
  rw [faceEdges_expanded]
  simp only [List.count_cons, List.count_nil, beq_iff_eq, edgeFirst_eq, edgeSecond_eq]
  obtain ⟨i,y⟩ := e
  fin_cases i <;> simp_all [add_comm]


private def preserves [DecidableEq X] (S : Finset X) : Subgroup CrosscapGroup where
  carrier := {g | ∀ x : X, g • x ∈ S ↔ x ∈ S}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb x
    simpa only [mul_smul] using (ha (b • x)).trans (hb x)
  inv_mem' := by
    intro a ha x
    simpa only [smul_inv_smul] using (ha (a⁻¹ • x)).symm

private theorem exists_crossing [Fintype X] [DecidableEq X]
    [MulAction.IsPretransitive CrosscapGroup X] {S : Finset X} {r : X}
    (hr : r ∈ S) (hne : S ≠ Finset.univ) :
    ∃ e : Edge X, (tail X e ∈ S ∧ head X e ∉ S ∨ head X e ∈ S ∧ tail X e ∉ S) := by
  classical
  by_contra! h
  have hgen (i : Fin 4) : generator i ∈ preserves X S := by
    apply (preserves X S).inv_mem_iff.mp
    intro x
    simpa only [tail, head] using (by
      have hh := h (i,x)
      tauto : head X (i,x) ∈ S ↔ tail X (i,x) ∈ S)
  have hall (g : CrosscapGroup) := PresentedGroup.generated_by squareRels (preserves X S) hgen g
  apply hne
  apply Finset.eq_univ_of_forall
  intro x
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq CrosscapGroup r x
  exact (hall g r).mpr hr

private theorem exists_dual_crossing [Fintype X] [DecidableEq X]
    [MulAction.IsPretransitive CrosscapGroup X] {S : Finset X} {r : X}
    (hr : r ∈ S) (hne : S ≠ Finset.univ) :
    ∃ e : Edge X, (firstFace X e ∈ S ∧ secondFace X e ∉ S ∨
      secondFace X e ∈ S ∧ firstFace X e ∉ S) := by
  classical
  by_contra! h
  let K := preserves X S
  have conjmem (i : Fin 4) : startWord i * generator i * (startWord i)⁻¹ ∈ K := by
    intro x
    have hh := h (i, (startWord i)⁻¹ • x)
    have ht : secondFace X (i, (startWord i)⁻¹ • x) ∈ S ↔
        firstFace X (i, (startWord i)⁻¹ • x) ∈ S := by tauto
    simpa only [firstFace, secondFace, mul_smul, smul_inv_smul] using ht
  have plain (i : Fin 4) (hi : startWord i ∈ K) : generator i ∈ K := by
    have hh := K.mul_mem (K.mul_mem (K.inv_mem hi) (conjmem i)) hi
    rwa [show (startWord i)⁻¹ * (startWord i * generator i * (startWord i)⁻¹) *
      startWord i = generator i by group] at hh
  have h₀ := plain 0 (by exact K.one_mem)
  have h₁ := plain 1 (by exact K.pow_mem h₀ 2)
  have h₂ := plain 2 (by exact K.mul_mem (K.pow_mem h₀ 2) (K.pow_mem h₁ 2))
  have h₃ := plain 3 (by
    exact K.mul_mem (K.mul_mem (K.pow_mem h₀ 2) (K.pow_mem h₁ 2)) (K.pow_mem h₂ 2))
  have hgen (i : Fin 4) : generator i ∈ K := by
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
  apply hne
  apply Finset.eq_univ_of_forall
  intro x
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq CrosscapGroup r x
  exact (PresentedGroup.generated_by squareRels K hgen g r).mpr hr

/- Around a vertex, the consecutive face values cancel in characteristic two. -/
private theorem corner_sum (c : X → ZMod 2) (v : X) :
    ∑ i : Fin 4,
      ((c (firstFace X (i,v)) - c (secondFace X (i,v))) +
       (c (firstFace X (i, generator i • v)) - c (secondFace X (i, generator i • v)))) = 0 := by
  have h := congrArg (fun g : CrosscapGroup => g • v) squareOfRel
  simp only [pow_two, mul_smul, one_smul] at h
  simp only [Fin.sum_univ_four, firstFace, secondFace, startWord_zero, startWord_one,
    startWord_two, startWord_three, pow_two, mul_smul, one_smul, generator]
  rw [h]
  abel

/- A dual cut has even degree at every primal vertex. Consequently its edges
  cannot all belong to a primal tree, where every nonempty subset has a leaf. -/
private theorem dual_crossing_avoids_tree [Fintype X] [DecidableEq X]
    [MulAction.IsPretransitive CrosscapGroup X] {S : Finset X} {r : X}
    {T : Finset (Edge X)} (hT : Grown (tail X) (head X) r Finset.univ T)
    (hr : r ∈ S) (hne : S ≠ Finset.univ) :
    ∃ e : Edge X, e ∉ T ∧ (firstFace X e ∈ S ∧ secondFace X e ∉ S ∨
      secondFace X e ∈ S ∧ firstFace X e ∉ S) := by
  classical
  let cross (e : Edge X) := firstFace X e ∈ S ∧ secondFace X e ∉ S ∨
      secondFace X e ∈ S ∧ firstFace X e ∉ S
  let A := Finset.univ.filter cross
  have hA (e : Edge X) : e ∈ A ↔ cross e := by simp [A]
  by_contra! hh
  obtain ⟨a, ha⟩ := exists_dual_crossing X hr hne
  obtain ⟨v,e,he,hends,hleaf⟩ := hT.leaf A
    (fun d hd => Classical.not_not.mp (fun hn => by
      have hd' := (hA d).mp hd
      have hbad := hh d hn
      dsimp [cross] at hd'
      tauto))
    ⟨a, (hA a).mpr ha⟩
  let c (x : X) : ZMod 2 := if x ∈ S then 1 else 0
  let δ (d : Edge X) := c (firstFace X d) - c (secondFace X d)
  have hnz : δ e ≠ 0 := by
    rcases (hA e).mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp [δ,c,h₁,h₂]
  have vanish (d : Edge X) (hde : d ≠ e) (hd : tail X d = v ∨ head X d = v) :
      δ d = 0 := by
    have hd' : d ∉ A := fun hdA => hd.elim (hleaf d hdA hde).1 (hleaf d hdA hde).2
    have hnc := mt (hA d).mpr hd'
    by_cases h₁ : firstFace X d ∈ S <;> by_cases h₂ : secondFace X d ∈ S
    · simp [δ,c,h₁,h₂]
    · exact False.elim (hnc (Or.inl ⟨h₁,h₂⟩))
    · exact False.elim (hnc (Or.inr ⟨h₂,h₁⟩))
    · simp [δ,c,h₁,h₂]
  have incoming (i : Fin 4) : head X (i, generator i • v) = v := by
    simp [head]
  have outgoing (i : Fin 4) : tail X (i,v) = v := rfl
  have hcut := corner_sum X c v
  change (∑ i : Fin 4, (δ (i,v) + δ (i,generator i • v))) = 0 at hcut
  rw [Finset.sum_eq_single e.1] at hcut
  · apply hnz
    rcases hends with ⟨hsrc, hdst⟩ | ⟨hdst, hsrc⟩
    · have he' : (e.1, v) = e := Prod.ext rfl hsrc.symm
      have hi' : (e.1, generator e.1 • v) ≠ e :=
        fun eq => hdst (eq ▸ incoming e.1)
      simpa only [he', vanish _ hi' (Or.inr (incoming _)), add_zero] using hcut
    · have he' : (e.1, generator e.1 • v) = e :=
        Prod.ext rfl (by
          change generator e.1 • v = e.2
          rw [← hdst]
          exact smul_inv_smul _ _)
      have ho' : (e.1, v) ≠ e := fun eq => hsrc (eq ▸ outgoing e.1)
      simpa only [he', vanish _ ho' (Or.inl (outgoing _)), zero_add] using hcut
  · intro i _ hi
    have distinguish (x : X) : (i,x) ≠ e := fun heq => hi (congrArg Prod.fst heq)
    rw [vanish _ (distinguish _) (Or.inl (outgoing _)),
      vanish _ (distinguish _) (Or.inr (incoming _)), add_zero]
  · simp

end CoverAction

private theorem split_at_single {E : Type} [BEq E] [LawfulBEq E]
    {l : List E} {e : E} (h : l.count e = 1) :
    ∃ a b, l = a ++ e :: b ∧ e ∉ a ∧ e ∉ b := by
  have hm : e ∈ l := List.count_pos_iff.mp (h ▸ Nat.zero_lt_one)
  obtain ⟨a,b,rfl⟩ := List.append_of_mem hm
  rw [List.count_append, List.count_cons_self] at h
  exact ⟨a,b,rfl, List.count_eq_zero.mp (by omega), List.count_eq_zero.mp (by omega)⟩

private theorem Grown.root_mem {X E : Type} [DecidableEq X] [DecidableEq E]
    {src dst : E → X} {r : X} {S : Finset X} {T : Finset E}
    (h : Grown src dst r S T) : r ∈ S := by
  induction h with
  | start => simp
  | add _ _ _ ih => exact Finset.mem_insert_of_mem ih

private theorem Grown.representatives {X E G : Type} [Group G] [MulAction G X]
    [DecidableEq X] [DecidableEq E] {src dst : E → X} {root : X}
    {S : Finset X} {T : Finset E} (h : Grown src dst root S T)
    (g : E → G) (step : ∀ e, (g e)⁻¹ • src e = dst e) :
    ∃ r : X → G, r root = 1 ∧ (∀ x ∈ S, r x • root = x) ∧
      ∀ e ∈ T, r (dst e) = (g e)⁻¹ * r (src e) := by
  induction h with
  | start =>
    exact ⟨fun _ => 1, rfl, by simp, by simp⟩
  | @add S T e v orig hv he ih =>
    obtain ⟨r, hr, hS, hT⟩ := ih
    have hroot := orig.root_mem
    rcases he with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · let r' := Function.update r v (g e * r (dst e))
      have hv' : g e • dst e = v := by rw [← step, smul_inv_smul, ha]
      refine ⟨r', ?_, ?_, ?_⟩
      · simpa [r', show root ≠ v from fun h' => hv (h' ▸ hroot)] using hr
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · simp [r', mul_smul, hS _ hb, hv']
        · simpa [r', show x ≠ v from fun h' => hv (h' ▸ hx)] using hS x hx
      · intro a hmem
        rcases Finset.mem_insert.mp hmem with rfl | hmem
        · simp [r', ha, show dst a ≠ v from fun h' => hv (h' ▸ hb)]
        · have hin := orig.internal a hmem
          simpa [r', show src a ≠ v from fun h' => hv (h' ▸ hin.1),
            show dst a ≠ v from fun h' => hv (h' ▸ hin.2)] using hT a hmem
    · let r' := Function.update r v ((g e)⁻¹ * r (src e))
      have hv' : (g e)⁻¹ • src e = v := (step e).trans ha
      refine ⟨r', ?_, ?_, ?_⟩
      · simpa [r', show root ≠ v from fun h' => hv (h' ▸ hroot)] using hr
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · simp [r', mul_smul, hS _ hb, hv']
        · simpa [r', show x ≠ v from fun h' => hv (h' ▸ hx)] using hS x hx
      · intro a hmem
        rcases Finset.mem_insert.mp hmem with rfl | hmem
        · simp [r', ha, show src a ≠ v from fun h' => hv (h' ▸ hb)]
        · have hin := orig.internal a hmem
          simpa [r', show src a ≠ v from fun h' => hv (h' ▸ hin.1),
            show dst a ≠ v from fun h' => hv (h' ▸ hin.2)] using hT a hmem

/- Multiplication in this semidirect product composes edge labels along a path. -/
section CoverLabels

variable (X : Type) [MulAction CrosscapGroup X] (C : Type) [Group C]

private def onFunctions : CrosscapGroup →* MulAut (X → C) where
  toFun g :=
    { toFun := fun f x => f (g⁻¹ • x)
      invFun := fun f x => f (g • x)
      left_inv := by intro f; funext x; simp
      right_inv := by intro f; funext x; simp
      map_mul' := fun _ _ => rfl }
  map_one' := by ext f x; change f ((1 : CrosscapGroup)⁻¹ • x) = f x; simp
  map_mul' := by
    intro g h
    ext f x
    change f ((g * h)⁻¹ • x) = f (h⁻¹ • g⁻¹ • x)
    rw [mul_inv_rev, mul_smul]

private theorem onFunctions_apply (g : CrosscapGroup) (f : X → C) (x : X) :
    onFunctions X C g f x = f (g⁻¹ • x) := rfl

private abbrev LabelGroup := SemidirectProduct (X → C) CrosscapGroup (onFunctions X C)

private def liftLabels (a : Edge X → C) : FreeGroup (Fin 4) →* LabelGroup X C :=
  FreeGroup.lift (fun i => ⟨fun x => a (i,x), generator i⟩)

private theorem liftLabels_left (a : Edge X → C) (x : X) :
    (liftLabels X C a squareRelator).left x = ((faceEdges X x).map a).prod := by
  simp only [liftLabels, squareRelator, map_mul, pow_two, FreeGroup.lift_apply_of,
    SemidirectProduct.mul_left, SemidirectProduct.mul_right, Pi.mul_apply,
    faceEdges_expanded, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    edgeFirst, edgeSecond, startWord_zero, startWord_one, startWord_two, startWord_three,
    onFunctions_apply, MulAut.mul_apply, pow_two, mul_inv_rev, mul_smul, inv_one,
    one_smul, one_mul, mul_one, mul_assoc]

private theorem liftLabels_right (a : Edge X → C) :
    (liftLabels X C a squareRelator).right = 1 := by
  simpa only [liftLabels, squareRelator, map_mul, pow_two, FreeGroup.lift_apply_of,
    SemidirectProduct.mul_right, generator] using squareOfRel

private def labelHom (a : Edge X → C) (ha : ∀ x, ((faceEdges X x).map a).prod = 1) :
    CrosscapGroup →* LabelGroup X C :=
  PresentedGroup.toGroup (f := fun i => ⟨fun x => a (i,x), generator i⟩) (by
    intro v hv
    have hv' : v = squareRelator := Set.mem_singleton_iff.mp hv
    subst v
    exact SemidirectProduct.ext (funext fun x => (liftLabels_left X C a x).trans (ha x))
      (liftLabels_right X C a))

private theorem labelHom_gen (a : Edge X → C) (ha : ∀ x, ((faceEdges X x).map a).prod = 1)
    (i : Fin 4) : (labelHom X C a ha (generator i)) = ⟨fun x => a (i,x), generator i⟩ :=
  PresentedGroup.toGroup.of _

private theorem labelHom_right (a : Edge X → C) (ha : ∀ x, ((faceEdges X x).map a).prod = 1)
    (g : CrosscapGroup) : (labelHom X C a ha g).right = g := by
  have h : SemidirectProduct.rightHom.comp (labelHom X C a ha) = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro i
    change (labelHom X C a ha (generator i)).right = generator i
    rw [labelHom_gen]
  exact DFunLike.congr_fun h g

private theorem labelHom_mul (a : Edge X → C) (ha : ∀ x, ((faceEdges X x).map a).prod = 1)
    (g h : CrosscapGroup) (x : X) :
    (labelHom X C a ha (g * h)).left x = (labelHom X C a ha g).left x *
      (labelHom X C a ha h).left (g⁻¹ • x) := by
  rw [map_mul, SemidirectProduct.mul_left, Pi.mul_apply, labelHom_right]
  rfl

end CoverLabels

/- A leaf face determines its unique edge in the remaining dual tree. -/
section DualElimination

variable (X : Type) [MulAction CrosscapGroup X] [DecidableEq X]

private theorem leaf_face {S : Finset X} {T : Finset (Edge X)} {r x : X} {e : Edge X}
    (hT : Grown (firstFace X) (secondFace X) r S T)
    (hx : x ∉ S)
    (he : firstFace X e = x ∧ secondFace X e ∈ S ∨
      secondFace X e = x ∧ firstFace X e ∈ S) :
    (faceEdges X x).count e = 1 ∧ ∀ d ∈ faceEdges X x, d ∉ T := by
  constructor
  · rw [edge_count_face]
    rcases he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · simp [h₁, show x ≠ secondFace X e from fun h => hx (h ▸ h₂)]
    · simp [h₁, show x ≠ firstFace X e from fun h => hx (h ▸ h₂)]
  · intro d hd hdT
    have h := hT.internal d hdT
    exact ((edge_mem_face X d x).mp hd).elim (fun eq => hx (eq ▸ h.1)) (fun eq => hx (eq ▸ h.2))

private theorem dual_generates {C : Type} [Group C] (K : Subgroup C) (a : Edge X → C)
    {r : X} {S : Finset X} {T : Finset (Edge X)}
    (hT : Grown (firstFace X) (secondFace X) r S T)
    (ha : ∀ x, ((faceEdges X x).map a).prod = 1)
    (hK : ∀ e ∉ T, a e ∈ K) : ∀ e, a e ∈ K := by
  induction hT with
  | start => exact fun e => hK e (by simp)
  | @add S T e x hT hx he ih =>
    obtain ⟨hcount, hn⟩ := leaf_face X hT hx he
    obtain ⟨l,m,hl,hl',hm'⟩ := split_at_single hcount
    have all (d : Edge X) (hd : d ∈ faceEdges X x) (hd' : d ≠ e) : a d ∈ K :=
      hK d (by simp [hd', hn d hd])
    have hL : (l.map a).prod ∈ K := K.list_prod_mem (by
      intro c hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      exact all d (by simp [hl,hd]) (fun he' => hl' (he' ▸ hd)))
    have hM : (m.map a).prod ∈ K := K.list_prod_mem (by
      intro c hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      exact all d (by simp [hl,hd]) (fun he' => hm' (he' ▸ hd)))
    have eq := ha x
    rw [hl, List.map_append, List.prod_append, List.map_cons, List.prod_cons] at eq
    have hv : a e = (l.map a).prod⁻¹ * (m.map a).prod⁻¹ := by
      calc
        a e = (l.map a).prod⁻¹ * ((l.map a).prod * (a e * (m.map a).prod)) *
            (m.map a).prod⁻¹ := by group
        _ = _ := by rw [eq, mul_one]
    apply ih
    intro d hd
    by_cases hde : d = e
    · rw [hde, hv]
      exact K.mul_mem (K.inv_mem hL) (K.inv_mem hM)
    · exact hK d (by simp [hde,hd])

private theorem dual_solves {C : Type} [Group C] (given : Edge X → C)
    {r : X} {S : Finset X} {T : Finset (Edge X)}
    (hT : Grown (firstFace X) (secondFace X) r S T) :
    ∃ a : Edge X → C, (∀ e ∉ T, a e = given e) ∧
      ∀ x ∈ S, x ≠ r → ((faceEdges X x).map a).prod = 1 := by
  induction hT generalizing given with
  | start => exact ⟨given, by simp, by simp⟩
  | @add S T e x hT hx he ih =>
    obtain ⟨hcount, hn⟩ := leaf_face X hT hx he
    obtain ⟨l,m,hl,hl',hm'⟩ := split_at_single hcount
    let k := (l.map given).prod⁻¹ * (m.map given).prod⁻¹
    let updated := Function.update given e k
    obtain ⟨a, ha, ha'⟩ := ih updated
    refine ⟨a, ?_, ?_⟩
    · intro d hd
      have hde : d ≠ e := fun eq => hd (eq ▸ Finset.mem_insert_self e T)
      have hdT : d ∉ T := fun hm => hd (Finset.mem_insert_of_mem hm)
      simpa [updated, hde] using ha d hdT
    · intro y hy hyr
      rcases Finset.mem_insert.mp hy with rfl | hy
      · have hem : e ∈ faceEdges X y := List.count_pos_iff.mp (by rw [hcount]; decide)
        have hvalue : a e = k := by simpa [updated] using ha e (hn e hem)
        have hleft : l.map a = l.map given := List.map_congr_left (by
          intro d h
          have hde : d ≠ e := fun h' => hl' (h' ▸ h)
          exact (ha d (hn d (by simp [hl,h]))).trans (Function.update_of_ne hde k given))
        have hright : m.map a = m.map given := List.map_congr_left (by
          intro d h
          have hde : d ≠ e := fun h' => hm' (h' ▸ h)
          exact (ha d (hn d (by simp [hl,h]))).trans (Function.update_of_ne hde k given))
        rw [hl, List.map_append, List.prod_append, List.map_cons, List.prod_cons,
          hleft, hright, hvalue]
        dsimp [k]
        group
      · exact ha' y hy hyr

end DualElimination

section SubgroupLabels

variable (U : Subgroup CrosscapGroup)

private abbrev CoverVerts := CrosscapGroup ⧸ U
private def base : CoverVerts U := QuotientGroup.mk (1 : CrosscapGroup)

private theorem base_stabilizer {g : CrosscapGroup} : g • base U = base U ↔ g ∈ U := by
  rw [base, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, eq_comm, QuotientGroup.eq]
  simp

variable (r : CoverVerts U → CrosscapGroup)
variable (hr : ∀ x, r x • base U = x)

private def transport (g : CrosscapGroup) (x : CoverVerts U) : U :=
  ⟨(r x)⁻¹ * g * r (g⁻¹ • x), (base_stabilizer U).mp (by
    simp only [mul_smul, hr, smul_inv_smul]
    exact inv_smul_eq_iff.mpr (hr x).symm)⟩

private theorem transport_one (x : CoverVerts U) : transport U r hr 1 x = 1 := by
  apply Subtype.ext
  simp [transport]

private theorem transport_mul (g h : CrosscapGroup) (x : CoverVerts U) :
    transport U r hr (g * h) x =
    transport U r hr g x * transport U r hr h (g⁻¹ • x) := by
  apply Subtype.ext
  simp only [transport, Subgroup.coe_mul, mul_inv_rev, mul_smul]
  group

private theorem transport_eq_one {T : Finset (Edge (CoverVerts U))}
    (ht : ∀ e ∈ T, r (head _ e) = (generator e.1)⁻¹ * r (tail _ e)) :
    ∀ e ∈ T, transport U r hr (generator e.1) (tail _ e) = 1 := by
  intro e he
  apply Subtype.ext
  change (r e.2)⁻¹ * generator e.1 * r (head _ e) = 1
  rw [ht e he]
  change (r e.2)⁻¹ * generator e.1 * ((generator e.1)⁻¹ * r e.2) = 1
  group

private def transportHom : CrosscapGroup →* LabelGroup (CoverVerts U) U where
  toFun g := ⟨transport U r hr g, g⟩
  map_one' := SemidirectProduct.ext (funext (transport_one U r hr)) rfl
  map_mul' g h := SemidirectProduct.ext (funext (transport_mul U r hr g h)) rfl

private theorem transport_face (x : CoverVerts U) :
    ((faceEdges _ x).map (fun e => transport U r hr (generator e.1) e.2)).prod = 1 := by
  let a : Edge (CoverVerts U) → U := fun e => transport U r hr (generator e.1) e.2
  have h : liftLabels _ _ a = (transportHom U r hr).comp (PresentedGroup.mk squareRels) := by
    apply FreeGroup.ext_hom
    intro i
    simp only [liftLabels, FreeGroup.lift_apply_of, MonoidHom.comp_apply]
    rfl
  rw [← liftLabels_left _ _ a x, h, MonoidHom.comp_apply,
    PresentedGroup.one_of_mem (rels := squareRels) (x := squareRelator)
      (Set.mem_singleton _), map_one]
  rfl

private theorem transport_generates (hr₁ : r (base U) = 1) (K : Subgroup U)
    (hK : ∀ e : Edge (CoverVerts U), transport U r hr (generator e.1) e.2 ∈ K) : K = ⊤ := by
  let H : Subgroup CrosscapGroup :=
    { carrier := {g | ∀ x, transport U r hr g x ∈ K}
      one_mem' := by intro x; rw [transport_one]; exact K.one_mem
      mul_mem' := by
        intro a b ha hb x
        rw [transport_mul]
        exact K.mul_mem (ha x) (hb _)
      inv_mem' := by
        intro a ha x
        have h := transport_mul U r hr a a⁻¹ (a • x)
        rw [mul_inv_cancel, transport_one, inv_smul_smul] at h
        rw [← inv_eq_of_mul_eq_one_right h.symm]
        exact K.inv_mem (ha _) }
  apply top_unique
  intro g _
  have hall := PresentedGroup.generated_by squareRels H (fun i x => hK (i,x)) (g : CrosscapGroup)
  have hg : (g : CrosscapGroup)⁻¹ • base U = base U :=
    (base_stabilizer U).mpr (U.inv_mem g.property)
  have eq : transport U r hr (g : CrosscapGroup) (base U) = g := by
    apply Subtype.ext
    simp [transport, hg, hr₁]
  exact eq ▸ (hall : ∀ x, transport U r hr (g : CrosscapGroup) x ∈ K) (base U)

end SubgroupLabels

private theorem tree_path_value {X C : Type} [MulAction CrosscapGroup X] [Group C]
    [DecidableEq X] {o : X} {S : Finset X} {T : Finset (Edge X)}
    (hT : Grown (tail X) (head X) o S T) (r : X → CrosscapGroup)
    (hr₁ : r o = 1)
    (hrT : ∀ e ∈ T, r (head X e) = (generator e.1)⁻¹ * r (tail X e))
    (a : Edge X → C) (ha : ∀ x, ((faceEdges X x).map a).prod = 1)
    (hzero : ∀ e ∈ T, a e = 1) :
    ∀ x ∈ S, (labelHom X C a ha (r x)).left x = 1 := by
  induction hT with
  | start =>
    intro x hx
    obtain rfl := Finset.mem_singleton.mp hx
    rw [hr₁, map_one]
    rfl
  | @add S T e v hT hv he ih =>
    have hprev := ih
      (fun d hd => hrT d (Finset.mem_insert_of_mem hd))
      (fun d hd => hzero d (Finset.mem_insert_of_mem hd))
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · have eqr : r (tail X e) = generator e.1 * r (head X e) := by
        rw [hrT e (Finset.mem_insert_self _ _), mul_inv_cancel_left]
      have ev := labelHom_mul X C a ha (generator e.1) (r (head X e)) (tail X e)
      rw [← eqr, labelHom_gen] at ev
      change (labelHom X C a ha (r (tail X e))).left (tail X e) =
        a e * (labelHom X C a ha (r (head X e))).left (head X e) at ev
      rw [hzero e (Finset.mem_insert_self _ _), one_mul] at ev
      rcases he with ⟨hs,hd⟩ | ⟨hd,hs⟩
      · simpa only [hs, hprev _ hd] using ev
      · simpa only [hd, hprev _ hs] using ev.symm
    · exact hprev x hx

/- For labels in the group of order two, summing the face relations cancels
  every edge twice. This supplies the relation at the root face. -/
private theorem face_root_relation (X : Type) [Fintype X] [DecidableEq X]
    [MulAction CrosscapGroup X] (o : X) (a : Edge X → Cyclic 2)
    (ha : ∀ x, x ≠ o → ((faceEdges X x).map a).prod = 1) :
    ∀ x, ((faceEdges X x).map a).prod = 1 := by
  let c (e : Edge X) : ZMod 2 := Multiplicative.toAdd (a e)
  let total (x : X) := ∑ i : Fin 4, (c (edgeFirst X i x) + c (edgeSecond X i x))
  have hval (x : X) : total x = Multiplicative.toAdd (((faceEdges X x).map a).prod) := by
    dsimp only [total]
    rw [faceEdges_expanded, Fin.sum_univ_four]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      toAdd_mul, toAdd_one, add_zero, c]
    abel
  have hinv (i : Fin 4) (g : CrosscapGroup) :
      (∑ x : X, c (i, g⁻¹ • x)) = ∑ x : X, c (i,x) := by
    exact Equiv.sum_comp (MulAction.toPerm g⁻¹) (fun x : X => c (i,x))
  have hsum : (∑ x : X, total x) = 0 := by
    dsimp [total]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    rw [Finset.sum_add_distrib]
    simp only [edgeFirst, edgeSecond, hinv]
    exact CharTwo.add_self_eq_zero _
  intro x
  by_cases hx : x = o
  · subst x
    rw [Finset.sum_eq_single o] at hsum
    · exact congrArg Multiplicative.ofAdd ((hval o).symm.trans hsum)
    · intro y _ hy
      rw [hval, ha y hy]
      rfl
    · simp
  · exact ha x hx

private def character (U : Subgroup CrosscapGroup)
    (a : Edge (CoverVerts U) → Cyclic 2) (ha : ∀ x, ((faceEdges _ x).map a).prod = 1) :
    U →* Cyclic 2 where
  toFun g := (labelHom _ _ a ha (g : CrosscapGroup)).left (base U)
  map_one' := by simp
  map_mul' g h := by
    change (labelHom _ _ a ha ((g : CrosscapGroup) * (h : CrosscapGroup))).left (base U) = _
    rw [labelHom_mul, (base_stabilizer U).mpr (U.inv_mem g.property)]

private theorem character_transport (U : Subgroup CrosscapGroup)
    (r : CoverVerts U → CrosscapGroup) (hr : ∀ x, r x • base U = x)
    (a : Edge (CoverVerts U) → Cyclic 2) (ha : ∀ x, ((faceEdges _ x).map a).prod = 1)
    (hzero : ∀ x, (labelHom _ _ a ha (r x)).left x = 1) (e : Edge (CoverVerts U)) :
    character U a ha (transport U r hr (generator e.1) e.2) = a e := by
  let g := generator e.1
  let x := e.2
  let y := g⁻¹ • x
  let t := transport U r hr g x
  let f := labelHom (CoverVerts U) (Cyclic 2) a ha
  have ht : r x * (t : CrosscapGroup) = g * r y := by
    change r x * ((r x)⁻¹ * g * r y) = _
    group
  have hx : (r x)⁻¹ • x = base U := inv_smul_eq_iff.mpr (hr x).symm
  change (f (t : CrosscapGroup)).left (base U) = a e
  calc
    _ = (f (r x * (t : CrosscapGroup))).left x := by
      rw [show (f (r x * (t : CrosscapGroup))).left x =
        (f (r x)).left x * (f (t : CrosscapGroup)).left ((r x)⁻¹ • x) from
        labelHom_mul _ _ _ _ _ _ _, hzero, hx, one_mul]
    _ = (f (g * r y)).left x := by rw [ht]
    _ = a e := by
      rw [show (f (g * r y)).left x = (f g).left x * (f (r y)).left y from
        labelHom_mul _ _ _ _ _ _ _, hzero, mul_one]
      change (labelHom _ _ a ha (generator e.1)).left e.2 = _
      rw [labelHom_gen]

/- Primal tree edges have trivial transport. Dual tree edges are determined
  by face relations. The remaining edges generate and admit arbitrary characters. -/
private theorem crosscapCover (U : Subgroup CrosscapGroup) [U.FiniteIndex] :
    (∃ s : Finset U, s.card ≤ 2 * U.index + 2 ∧ Subgroup.closure (s : Set U) = ⊤) ∧
      2 ^ (2 * U.index + 2) ≤ Nat.card (U →* Cyclic 2) := by
  classical
  let X := CoverVerts U
  letI : Fintype X := U.fintypeQuotientOfFiniteIndex
  let o : X := base U
  obtain ⟨P, hP, _⟩ := growTree (tail X) (head X) o (fun _ => True) (by
    intro S hS hn
    obtain ⟨e, he⟩ := exists_crossing X hS hn
    exact ⟨e, trivial, he⟩)
  obtain ⟨D, hD, hDP⟩ := growTree (firstFace X) (secondFace X) o (fun e => e ∉ P)
    (fun _ hS hn => dual_crossing_avoids_tree X hP hS hn)
  let B : Finset (Edge X) := Finset.univ \ (P ∪ D)
  have hdisj : Disjoint P D := Finset.disjoint_left.mpr fun e hp hd => hDP e hd hp
  have hverts : Fintype.card X = U.index := (Nat.card_eq_fintype_card (α := X)).symm
  have hsize : B.card = 2 * U.index + 2 := by
    have hp := hP.card
    have hd := hD.card
    rw [Finset.card_univ, hverts] at hp hd
    dsimp [B]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_union_of_disjoint hdisj,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hverts]
    omega
  obtain ⟨r, hr₁, hrS, hrT⟩ := hP.representatives (fun e => generator e.1) (fun _ => rfl)
  have hr (x : X) : r x • o = x := hrS x (Finset.mem_univ _)
  let a : Edge X → U := fun e => transport U r hr (generator e.1) e.2
  have ht (e : Edge X) (he : e ∈ P) : a e = 1 := transport_eq_one U r hr hrT e he
  have hB (e : Edge X) : e ∈ B ↔ e ∉ P ∧ e ∉ D := by simp [B]
  have hs : Subgroup.closure ((B.image a : Finset U) : Set U) = ⊤ := by
    apply transport_generates U r hr hr₁
    apply dual_generates X _ a hD (transport_face U r hr)
    intro e he
    by_cases hp : e ∈ P
    · rw [ht e hp]
      exact Subgroup.one_mem _
    · apply Subgroup.subset_closure
      change a e ∈ B.image a
      exact Finset.mem_image_of_mem a ((hB e).mpr ⟨hp,he⟩)
  refine ⟨⟨B.image a, Finset.card_image_le.trans hsize.le, hs⟩, ?_⟩
  have choices (b : B → Cyclic 2) : ∃ f : U →* Cyclic 2, ∀ e : B, f (a e) = b e := by
    let given (e : Edge X) : Cyclic 2 := if h : e ∈ B then b ⟨e,h⟩ else 1
    obtain ⟨labels, hm, hface⟩ := dual_solves X given hD
    have hz (e : Edge X) (he : e ∈ P) : labels e = 1 := by
      have hD' : e ∉ D := fun hd => hDP e hd he
      have hB' : e ∉ B := fun hb => ((hB e).mp hb).1 he
      simpa [given,hB'] using hm e hD'
    have hall := face_root_relation X o labels (fun x h => hface x (Finset.mem_univ _) h)
    have hpath (x : X) := tree_path_value hP r hr₁ hrT labels hall hz x (Finset.mem_univ _)
    refine ⟨character U labels hall, fun e => ?_⟩
    change character U labels hall (transport U r hr (generator e.val.1) e.val.2) = b e
    rw [character_transport U r hr labels hall hpath e.val]
    simpa [given,e.property] using hm e ((hB e).mp e.property).2
  choose f hf using choices
  have hinj : Function.Injective f := by
    intro b b' eq
    funext e
    rw [← hf b e, ← hf b' e, eq]
  letI : Finite (U →* Cyclic 2) := Finite.of_injective _ (by
    intro f g h
    apply MonoidHom.eq_of_eqOn_dense hs
    intro x hx
    exact congrFun h ⟨x,hx⟩ :
      Function.Injective (fun (f : U →* Cyclic 2) (x : B.image a) => f x))
  have hcard := Nat.card_le_card_of_injective f hinj
  have hc : Fintype.card (Cyclic 2) = 2 := ZMod.card 2
  simpa only [Nat.card_eq_fintype_card (α := B → Cyclic 2), Fintype.card_fun,
    Fintype.card_coe, hc, hsize] using hcard


private theorem finiteResidual_le (V : Subgroup CrosscapGroup) [V.FiniteIndex] :
    finiteResidual CrosscapGroup ≤ V :=
  (iInf_le (fun N : FiniteIndexNormalSubgroup CrosscapGroup => N.toSubgroup)
    (.ofSubgroup V.normalCore)).trans V.normalCore_le

private noncomputable def liftFiniteCharacters
    (U : Subgroup Counterexample) (V : Subgroup CrosscapGroup)
    [V.FiniteIndex]
    (f : V →* U) (hf : Function.Surjective f)
    (hker : ∀ x ∈ f.ker, (x : CrosscapGroup) ∈ finiteResidual CrosscapGroup) :
    (V →* Cyclic 2) ↪ (U →* Cyclic 2) := by
  have h (g : V →* Cyclic 2) : f.ker ≤ g.ker := by
    let K := g.ker.map V.subtype
    have hK : K.index = g.ker.index * V.index := Subgroup.index_map_subtype _
    letI : K.FiniteIndex := ⟨hK ▸ mul_ne_zero
      (Subgroup.FiniteIndex.index_ne_zero (H := g.ker))
      (Subgroup.FiniteIndex.index_ne_zero (H := V))⟩
    intro x hx
    obtain ⟨y, hy, he⟩ := finiteResidual_le K (hker x hx)
    exact (Subtype.ext he : y = x) ▸ hy
  exact ⟨fun g => f.liftOfSurjective hf ⟨g, h g⟩,
    fun _ _ hg => congrArg Subtype.val ((f.liftOfSurjective hf).injective hg)⟩

private theorem cardCharacters_le (G : Type) [Group G] (s : Finset G)
    (hs : Subgroup.closure (s : Set G) = ⊤) :
    Nat.card (G →* Cyclic 2) ≤ 2 ^ s.card := by
  classical
  have hinj : Function.Injective (fun (f : G →* Cyclic 2) (x : s) => f x) := by
    intro f g hfg
    apply MonoidHom.eq_of_eqOn_dense hs
    intro x hx
    exact congrFun hfg ⟨x, hx⟩
  have h := Nat.card_le_card_of_injective _ hinj
  have hc : Fintype.card (Cyclic 2) = 2 := ZMod.card 2
  simpa only [Nat.card_eq_fintype_card (α := s → Cyclic 2), Fintype.card_fun,
    Fintype.card_coe, hc] using h

private theorem counterexampleRank (U : Subgroup Counterexample) (hU : U.FiniteIndex) :
    rank U = 2 * U.index + 2 := by
  classical
  let q := QuotientGroup.mk' (finiteResidual CrosscapGroup)
  let V := U.comap q
  have hind : V.index = U.index := U.index_comap_of_surjective (QuotientGroup.mk'_surjective _)
  letI : V.FiniteIndex := ⟨hind ▸ hU.index_ne_zero⟩
  let f := q.subgroupComap U
  have hf := q.subgroupComap_surjective_of_surjective U (QuotientGroup.mk'_surjective _)
  obtain ⟨⟨s, hs, hgen⟩, hcard⟩ := crosscapCover V
  have hgen' : Subgroup.closure ((s.image f : Finset U) : Set U) = ⊤ := by
    rw [Finset.coe_image, ← MonoidHom.map_closure, hgen, ← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.mpr hf
  have hker : ∀ x ∈ f.ker, (x : CrosscapGroup) ∈ finiteResidual CrosscapGroup := by
    intro x hx
    apply (QuotientGroup.eq_one_iff (N := finiteResidual CrosscapGroup) x.val).mp
    exact congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
  have hchar := liftFiniteCharacters U V f hf hker
  letI : Finite (U →* Cyclic 2) := Finite.of_injective _ (by
    intro a b hab
    exact MonoidHom.eq_of_eqOn_dense hgen' fun x hx => congrFun hab ⟨x, hx⟩ :
      Function.Injective (fun (a : U →* Cyclic 2) (x : s.image f) => a x))
  have hlower := hcard.trans (Nat.card_le_card_of_injective hchar hchar.injective)
  let sizes : Set ℕ := {k | ∃ t : Finset U, t.card = k ∧ Subgroup.closure (t : Set U) = ⊤}
  have himage : (s.image f).card ∈ sizes := ⟨s.image f, rfl, hgen'⟩
  unfold rank
  change sInf sizes = 2 * U.index + 2
  apply le_antisymm
  · exact (csInf_le (OrderBot.bddBelow _) himage).trans <|
      Finset.card_image_le.trans (hind ▸ hs)
  · apply le_csInf ⟨_, himage⟩
    rintro k ⟨t, rfl, ht⟩
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact (hind ▸ hlower).trans (cardCharacters_le U t ht)

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_265169.main) := by
  intro h
  apply counterexampleNotSurface
  apply h Counterexample
  · intro g hg
    letI := residualQuotientRF CrosscapGroup
    obtain ⟨N, hN⟩ := Group.exists_finiteIndexNormalSubgroup_notMem g hg
    exact ⟨N.toSubgroup, inferInstance, inferInstance, hN⟩
  · exact counterexampleRank
