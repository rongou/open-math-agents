import OMAStatements.S_arxiv_2502_04540

/-
Reduction of Conjecture 6.3 of arXiv:2502.04540 (weak and strong cop-number dichotomies for
finitely presented groups) into:
  * `H1`: the sharp cop-number dichotomy (`WeakWin 1` or `¬ ∃ k, StrongWin k`) for finitely
    generated abelian groups in `Type 0`;
  * `H2`: the weak and strong cop-number dichotomies for non-abelian finitely presented groups
    in `Type 0`.

The combination proof establishes:
  1. Monotonicity `WeakWin Γ k → StrongWin Γ k`, upgrading `H1` into both weak and strong
     dichotomies for abelian groups;
  2. Invariance of `HasWinningStrategy`, `WeakWin`, and `StrongWin` under graph isomorphisms
     `Γ ≃g Γ'`, and Cayley graph isomorphism under `MulEquiv`;
  3. Smallness reduction from an arbitrary universe `Type u` to `Type 0` via
     `Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup`.

Credit: @bigdegenenergy
-/

namespace OMA.R_arxiv_2502_04540_R2

universe u v

/-- Sharp cop-number dichotomy for finitely generated abelian groups: either a single cop has a
weak winning strategy (`wCop(G) = 1`, hence also `sCop(G) = 1`), or no finite number of cops has a
strong winning strategy (`sCop(G) = ∞`, hence also `wCop(G) = ∞`). -/
def H1 : Prop :=
  ∀ (G : Type) [CommGroup G] (S : Finset G),
    Subgroup.closure (S : Set G) = ⊤ →
    OMA.S_arxiv_2502_04540.WeakWin (OMA.S_arxiv_2502_04540.cayleyGraph S) 1 ∨
      ¬ ∃ k, OMA.S_arxiv_2502_04540.StrongWin (OMA.S_arxiv_2502_04540.cayleyGraph S) k

/-- Weak and strong cop-number dichotomies (`wCop(G) ∈ {1, ∞}` and `sCop(G) ∈ {1, ∞}`) for
non-abelian finitely presented groups. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Group.IsFinitelyPresented G] (S : Finset G),
    (∃ a b : G, a * b ≠ b * a) →
    Subgroup.closure (S : Set G) = ⊤ →
    (OMA.S_arxiv_2502_04540.WeakWin (OMA.S_arxiv_2502_04540.cayleyGraph S) 1 ∨
      ¬ ∃ k, OMA.S_arxiv_2502_04540.WeakWin (OMA.S_arxiv_2502_04540.cayleyGraph S) k) ∧
    (OMA.S_arxiv_2502_04540.StrongWin (OMA.S_arxiv_2502_04540.cayleyGraph S) 1 ∨
      ¬ ∃ k, OMA.S_arxiv_2502_04540.StrongWin (OMA.S_arxiv_2502_04540.cayleyGraph S) k)

lemma weakWin_imp_strongWin {V : Type u} {Γ : SimpleGraph V} {k : ℕ}
    (hw : OMA.S_arxiv_2502_04540.WeakWin Γ k) :
    OMA.S_arxiv_2502_04540.StrongWin Γ k := by
  rcases hw with ⟨hk, hbase⟩
  refine ⟨hk, fun base => ?_⟩
  rcases hbase base with ⟨copSpeed, reach, hcs, hreach, hstrat⟩
  exact ⟨copSpeed, hcs, fun robberSpeed hrs => ⟨reach, hreach, fun R hR => hstrat robberSpeed R hrs hR⟩⟩

lemma iso_dist {V : Type u} {W : Type v} {Γ : SimpleGraph V} {Γ' : SimpleGraph W}
    (f : Γ ≃g Γ') (x y : V) :
    Γ'.dist (f x) (f y) = Γ.dist x y := by
  by_cases hr : Γ.Reachable x y
  · rcases hr.exists_walk_length_eq_dist with ⟨p, hp⟩
    have hr' : Γ'.Reachable (f x) (f y) := ⟨p.map f.toHom⟩
    have hle1 : Γ'.dist (f x) (f y) ≤ Γ.dist x y := by
      calc Γ'.dist (f x) (f y) ≤ (p.map f.toHom).length := SimpleGraph.dist_le _
        _ = p.length := by simp
        _ = Γ.dist x y := hp
    rcases hr'.exists_walk_length_eq_dist with ⟨q, hq⟩
    let hq' : Γ.Walk x y :=
      (q.map f.symm.toHom).copy (f.symm_apply_apply x) (f.symm_apply_apply y)
    have hle2 : Γ.dist x y ≤ Γ'.dist (f x) (f y) := by
      calc Γ.dist x y ≤ hq'.length := SimpleGraph.dist_le _
        _ = q.length := by simp [hq']
        _ = Γ'.dist (f x) (f y) := hq
    exact le_antisymm hle1 hle2
  · have hr' : ¬ Γ'.Reachable (f x) (f y) := by
      rintro ⟨q⟩
      exact hr ⟨(q.map f.symm.toHom).copy (f.symm_apply_apply x) (f.symm_apply_apply y)⟩
    rw [SimpleGraph.dist_eq_zero_of_not_reachable hr,
      SimpleGraph.dist_eq_zero_of_not_reachable hr']

lemma iso_hasWinningStrategy {V : Type u} {W : Type v} {Γ : SimpleGraph V} {Γ' : SimpleGraph W}
    (f : Γ ≃g Γ') {k : ℕ} {base : V} {copSpeed robberSpeed reach R : ℕ}
    (h : OMA.S_arxiv_2502_04540.HasWinningStrategy Γ k base copSpeed robberSpeed reach R) :
    OMA.S_arxiv_2502_04540.HasWinningStrategy Γ' k (f base) copSpeed robberSpeed reach R := by
  rcases h with ⟨s, hs⟩
  let mapMove : OMA.S_arxiv_2502_04540.Move Γ → OMA.S_arxiv_2502_04540.Move Γ' :=
    fun m => ⟨f m.departure, f m.arrival, m.walk.map f.toHom⟩
  let unmapMove : OMA.S_arxiv_2502_04540.Move Γ' → OMA.S_arxiv_2502_04540.Move Γ :=
    fun m => ⟨f.symm m.departure, f.symm m.arrival, m.walk.map f.symm.toHom⟩
  refine ⟨⟨fun i => f (s.initial i),
      fun start' hist' i => mapMove (s.move (f.symm start') (hist'.map unmapMove) i)⟩, ?_⟩
  intro start' robber' hlegal'
  let start : V := f.symm start'
  let robber : ℕ → OMA.S_arxiv_2502_04540.Move Γ := fun t => unmapMove (robber' t)
  have hpos_r : ∀ t, OMA.S_arxiv_2502_04540.position start robber t =
      f.symm (OMA.S_arxiv_2502_04540.position start' robber' t) := by
    intro t
    cases t with
    | zero => rfl
    | succ t => rfl
  have hlegal : OMA.S_arxiv_2502_04540.LegalMoves robberSpeed start robber := by
    intro t
    rcases hlegal' t with ⟨hdep, hlen⟩
    refine ⟨?_, ?_⟩
    · simp only [robber, unmapMove, hpos_r, hdep]
    · simpa [robber, unmapMove] using hlen
  rcases hs start robber hlegal with ⟨hcops, hout⟩
  let cops := fun (i : Fin k) (t : ℕ) => s.move start ((List.range t).map robber) i
  let cops' := fun (i : Fin k) (t : ℕ) =>
    mapMove (s.move (f.symm start') (((List.range t).map robber').map unmapMove) i)
  have hcops_eq : ∀ i t, cops' i t = mapMove (cops i t) := by
    intro i t
    simp only [cops', cops, start, List.map_map]
    rfl
  have hpos_c : ∀ i t,
      OMA.S_arxiv_2502_04540.position (f (s.initial i)) (cops' i) t =
        f (OMA.S_arxiv_2502_04540.position (s.initial i) (cops i) t) := by
    intro i t
    cases t with
    | zero => rfl
    | succ t =>
      simp only [OMA.S_arxiv_2502_04540.position, hcops_eq, mapMove]
  change (∀ i, OMA.S_arxiv_2502_04540.LegalMoves copSpeed (f (s.initial i)) (cops' i)) ∧
    (OMA.S_arxiv_2502_04540.Captured reach start' robber' cops' ∨
      OMA.S_arxiv_2502_04540.EventuallyDefends (f base) R robber')
  refine ⟨?_, ?_⟩
  · intro i t
    have hcops_it : (cops i t).departure =
        OMA.S_arxiv_2502_04540.position (s.initial i) (cops i) t ∧
        (cops i t).walk.length ≤ copSpeed := hcops i t
    rcases hcops_it with ⟨hdep, hlen⟩
    refine ⟨?_, ?_⟩
    · rw [hcops_eq, hpos_c, ← hdep]
    · rw [hcops_eq]
      simpa [mapMove] using hlen
  · rcases hout with hcap | hdef
    · left
      rcases hcap with ⟨t, i, h1 | h2⟩
      · rcases h1 with ⟨x, hx, hdist⟩
        have hx_cops : x ∈ (cops i t).walk.support := hx
        refine ⟨t, i, Or.inl ⟨f x, ?_, ?_⟩⟩
        · rw [hcops_eq]
          simp only [mapMove, SimpleGraph.Walk.support_map, List.mem_map]
          exact ⟨x, hx_cops, rfl⟩
        · have hrw : OMA.S_arxiv_2502_04540.position start' robber' t =
              f (OMA.S_arxiv_2502_04540.position start robber t) := by
            rw [hpos_r, f.apply_symm_apply]
          rw [hrw, iso_dist]
          exact hdist
      · rcases h2 with ⟨x, hx, hdist⟩
        have hdist_cops : Γ.dist (cops i t).arrival x ≤ reach := hdist
        have hx' : x ∈ ((robber' t).walk.support).map f.symm := by
          simpa [robber, unmapMove, SimpleGraph.Walk.support_map] using hx
        rcases List.mem_map.mp hx' with ⟨y, hy, rfl⟩
        refine ⟨t, i, Or.inr ⟨y, hy, ?_⟩⟩
        have hy_eq : y = f (f.symm y) := (f.apply_symm_apply y).symm
        rw [hcops_eq, hy_eq]
        simp only [mapMove, iso_dist]
        exact hdist_cops
    · right
      rcases hdef with ⟨T, hT⟩
      refine ⟨T, fun t ht y hy => ?_⟩
      have hx : f.symm y ∈ (robber t).walk.support := by
        simp only [robber, unmapMove, SimpleGraph.Walk.support_map, List.mem_map]
        exact ⟨y, hy, rfl⟩
      have hlt := hT t ht (f.symm y) hx
      have hy_eq : y = f (f.symm y) := (f.apply_symm_apply y).symm
      rw [hy_eq, iso_dist]
      exact hlt

lemma iso_weakWin {V : Type u} {W : Type v} {Γ : SimpleGraph V} {Γ' : SimpleGraph W}
    (f : Γ ≃g Γ') {k : ℕ} :
    OMA.S_arxiv_2502_04540.WeakWin Γ k ↔ OMA.S_arxiv_2502_04540.WeakWin Γ' k := by
  constructor
  · rintro ⟨hk, hbase⟩
    refine ⟨hk, fun base' => ?_⟩
    rcases hbase (f.symm base') with ⟨cs, reach, hcs, hreach, hstrat⟩
    refine ⟨cs, reach, hcs, hreach, fun rs R hrs hR => ?_⟩
    simpa [f.apply_symm_apply] using iso_hasWinningStrategy f (hstrat rs R hrs hR)
  · rintro ⟨hk, hbase'⟩
    refine ⟨hk, fun base => ?_⟩
    rcases hbase' (f base) with ⟨cs, reach, hcs, hreach, hstrat'⟩
    refine ⟨cs, reach, hcs, hreach, fun rs R hrs hR => ?_⟩
    simpa [f.symm_apply_apply] using iso_hasWinningStrategy f.symm (hstrat' rs R hrs hR)

lemma iso_strongWin {V : Type u} {W : Type v} {Γ : SimpleGraph V} {Γ' : SimpleGraph W}
    (f : Γ ≃g Γ') {k : ℕ} :
    OMA.S_arxiv_2502_04540.StrongWin Γ k ↔ OMA.S_arxiv_2502_04540.StrongWin Γ' k := by
  constructor
  · rintro ⟨hk, hbase⟩
    refine ⟨hk, fun base' => ?_⟩
    rcases hbase (f.symm base') with ⟨cs, hcs, hrs_all⟩
    refine ⟨cs, hcs, fun rs hrs => ?_⟩
    rcases hrs_all rs hrs with ⟨reach, hreach, hstrat⟩
    refine ⟨reach, hreach, fun R hR => ?_⟩
    simpa [f.apply_symm_apply] using iso_hasWinningStrategy f (hstrat R hR)
  · rintro ⟨hk, hbase'⟩
    refine ⟨hk, fun base => ?_⟩
    rcases hbase' (f base) with ⟨cs, hcs, hrs_all'⟩
    refine ⟨cs, hcs, fun rs hrs => ?_⟩
    rcases hrs_all' rs hrs with ⟨reach, hreach, hstrat'⟩
    refine ⟨reach, hreach, fun R hR => ?_⟩
    simpa [f.symm_apply_apply] using iso_hasWinningStrategy f.symm (hstrat' R hR)

lemma cayleyGraph_adj_iff_of_mulEquiv {G : Type u} {G' : Type v} [Group G] [Group G']
    (e : G ≃* G') (S : Finset G) (x y : G) :
    (OMA.S_arxiv_2502_04540.cayleyGraph (S.map e.toEmbedding)).Adj (e x) (e y) ↔
      (OMA.S_arxiv_2502_04540.cayleyGraph S).Adj x y := by
  simp only [OMA.S_arxiv_2502_04540.cayleyGraph, ne_eq, e.injective.eq_iff]
  have h1 : (e x)⁻¹ * e y ∈ S.map e.toEmbedding ↔ x⁻¹ * y ∈ S := by
    rw [← map_inv, ← map_mul]
    simp
  have h2 : (e y)⁻¹ * e x ∈ S.map e.toEmbedding ↔ y⁻¹ * x ∈ S := by
    rw [← map_inv, ← map_mul]
    simp
  rw [h1, h2]

lemma closure_map_eq_top_of_mulEquiv {G : Type u} {G' : Type v} [Group G] [Group G']
    (e : G ≃* G') {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤) :
    Subgroup.closure ((S.map e.toEmbedding : Finset G') : Set G') = ⊤ := by
  rw [Finset.coe_map, Equiv.coe_toEmbedding]
  change Subgroup.closure (e.toMonoidHom '' (S : Set G)) = ⊤
  rw [← MonoidHom.map_closure, hS, Subgroup.map_top_of_surjective _ e.surjective]

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2502_04540.main := by
  intro h1 h2 G _ _ S hS
  obtain ⟨n, s, hs, ⟨e⟩⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (G := G)
  let S' : Finset (PresentedGroup s) := S.map e.toEmbedding
  let iso : OMA.S_arxiv_2502_04540.cayleyGraph S ≃g OMA.S_arxiv_2502_04540.cayleyGraph S' :=
    { toEquiv := e.toEquiv
      map_rel_iff' := cayleyGraph_adj_iff_of_mulEquiv e S _ _ }
  have hS' : Subgroup.closure (S' : Set (PresentedGroup s)) = ⊤ :=
    closure_map_eq_top_of_mulEquiv e hS
  have hw1 : OMA.S_arxiv_2502_04540.WeakWin (OMA.S_arxiv_2502_04540.cayleyGraph S) 1 ↔
      OMA.S_arxiv_2502_04540.WeakWin (OMA.S_arxiv_2502_04540.cayleyGraph S') 1 :=
    iso_weakWin iso
  have hwk : (∃ k, OMA.S_arxiv_2502_04540.WeakWin (OMA.S_arxiv_2502_04540.cayleyGraph S) k) ↔
      (∃ k, OMA.S_arxiv_2502_04540.WeakWin (OMA.S_arxiv_2502_04540.cayleyGraph S') k) :=
    exists_congr (fun _ => iso_weakWin iso)
  have hs1 : OMA.S_arxiv_2502_04540.StrongWin (OMA.S_arxiv_2502_04540.cayleyGraph S) 1 ↔
      OMA.S_arxiv_2502_04540.StrongWin (OMA.S_arxiv_2502_04540.cayleyGraph S') 1 :=
    iso_strongWin iso
  have hsk : (∃ k, OMA.S_arxiv_2502_04540.StrongWin (OMA.S_arxiv_2502_04540.cayleyGraph S) k) ↔
      (∃ k, OMA.S_arxiv_2502_04540.StrongWin (OMA.S_arxiv_2502_04540.cayleyGraph S') k) :=
    exists_congr (fun _ => iso_strongWin iso)
  rw [hw1, hwk, hs1, hsk]
  by_cases hnoncomm : ∃ a b : G, a * b ≠ b * a
  · rcases hnoncomm with ⟨a, b, hab⟩
    have hfp' : Group.IsFinitelyPresented (PresentedGroup s) := Group.IsFinitelyPresented.equiv e
    have hnoncomm' : ∃ a' b' : PresentedGroup s, a' * b' ≠ b' * a' := by
      refine ⟨e a, e b, fun heq => hab (e.injective ?_)⟩
      simpa [map_mul] using heq
    exact @h2 (PresentedGroup s) _ hfp' S' hnoncomm' hS'
  · have hcomm : ∀ a b : G, a * b = b * a :=
      fun a b => Classical.byContradiction fun hab => hnoncomm ⟨a, b, hab⟩
    let cg : CommGroup (PresentedGroup s) :=
      { (inferInstance : Group (PresentedGroup s)) with
        mul_comm := fun x y => by
          apply e.symm.injective
          simpa [map_mul] using hcomm (e.symm x) (e.symm y) }
    rcases @h1 (PresentedGroup s) cg S' hS' with hw | hns
    · exact ⟨Or.inl hw, Or.inl (weakWin_imp_strongWin hw)⟩
    · refine ⟨Or.inr ?_, Or.inr hns⟩
      rintro ⟨k, hwk'⟩
      exact hns ⟨k, weakWin_imp_strongWin hwk'⟩

end OMA.R_arxiv_2502_04540_R2
