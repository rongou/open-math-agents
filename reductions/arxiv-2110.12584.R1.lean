import OMAStatements.S_arxiv_2110_12584

/-!
For a loopless cubic multigraph, keep one Boolean variable per *edge index*.
Positive clauses are minimal cuts separating the two designated ends.
Negative clauses are minimal deletions producing a Tutte obstruction.
The first step removes all negative clauses of width at most two, even
without planarity. The second is a planar transversal problem on the two
clutters. No connectivity or regularity of the transversal is required.
-/
namespace OMA.R_arxiv_2110_12584_R1

open SimpleGraph OMA.S_arxiv_2110_12584

/-- The nonplanar small-deletion lemma. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (d : Endpoints V E),
    (∀ e, (d e).1 ≠ (d e).2) →
    (∀ v, degreeIn d Set.univ v = 3) →
    (underlying d Set.univ).Connected →
    (∀ e : E, (underlying d {f | f ≠ e}).Connected) →
    ∀ B : Set E, B.ncard ≤ 2 → ∀ U, ¬ (underlying d Bᶜ).IsTutteViolator U

/-- Planar cut transversal avoiding the large minimal obstructions.
The prescribed edges can be repeated or parallel. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (d : Endpoints V E),
    (∀ e, (d e).1 ≠ (d e).2) →
    (∀ v, degreeIn d Set.univ v = 3) →
    (underlying d Set.univ).Connected →
    (∀ e : E, (underlying d {f | f ≠ e}).Connected) →
    IsPlanar d →
    ∀ e f : E, ∃ R : Set E, e ∈ R ∧ f ∈ R ∧
      (∀ C : Set E, Minimal (fun D : Set E =>
        ∃ X : Set V, (d e).1 ∈ X ∧ (d f).1 ∉ X ∧
          ∀ i, ¬ ((d i).1 ∈ X ↔ (d i).2 ∈ X) → i ∈ D) C →
        (C ∩ R).Nonempty) ∧
      ∀ B : Set E, 3 ≤ B.ncard →
        Minimal (fun D : Set E => ∃ U, (underlying d Dᶜ).IsTutteViolator U) B →
        ¬ B ⊆ R

section
variable {V E : Type} {d : Endpoints V E}

/-- Lift a simple matching by picking one representative of each unordered
endpoint pair. In particular two parallel copies cannot both be removed. -/
theorem lift_matching {A : Set E} {M : (underlying d A).Subgraph}
    (hM : M.IsPerfectMatching) :
    ∃ L : Set E, L ⊆ A ∧ ∀ v, degreeIn d L v = 1 := by
  classical
  let pair (i : E) := s((d i).1, (d i).2)
  have pick : ∀ p : Sym2 V, (∃ i ∈ A, pair i = p) → ∃ i ∈ A, pair i = p :=
    fun _ h => h
  choose sel hsel using pick
  let L : Set E := {i | M.Adj (d i).1 (d i).2 ∧
    ∃ h, sel (pair i) h = i}
  have chosen {i : E} (hi : i ∈ L) : i ∈ A := by
    obtain ⟨h, eq⟩ := hi.2
    exact eq ▸ (hsel _ h).1
  have unique {i j : E} (hi : i ∈ L) (hj : j ∈ L) (h : pair i = pair j) : i = j := by
    obtain ⟨a, ha⟩ := hi.2
    obtain ⟨b, hb⟩ := hj.2
    exact ha.symm.trans ((show sel (pair i) a = sel (pair j) b by
      exact congrArg (fun p : {p : Sym2 V // ∃ i ∈ A, pair i = p} => sel p.1 p.2)
        (Subtype.ext h : (⟨pair i,a⟩ : {p : Sym2 V // ∃ i ∈ A, pair i = p}) = ⟨pair j,b⟩)).trans hb)
  refine ⟨L, fun _ hi => chosen hi, fun v => Set.ncard_eq_one.mpr ?_⟩
  obtain ⟨w, hw, hwuniq⟩ := Subgraph.isPerfectMatching_iff.mp hM v
  obtain ⟨_, j, hj, hjv⟩ := hw.adj_sub
  have hp : ∃ i ∈ A, pair i = s(v,w) := by
    refine ⟨j,hj,?_⟩
    rcases hjv with h|h <;> simp [pair,h,Sym2.eq_swap]
  let i := sel s(v,w) hp
  have hi : pair i = s(v,w) := (hsel _ hp).2
  have hs : ∃ h, sel (pair i) h = i := by
    rw [hi]
    exact ⟨hp,rfl⟩
  have hv : M.Adj (d i).1 (d i).2 ∧ ((d i).1 = v ∨ (d i).2 = v) := by
    rcases Sym2.eq_iff.mp hi with ⟨h,k⟩|⟨h,k⟩
    · exact ⟨by rw [h,k]; exact hw,Or.inl h⟩
    · exact ⟨by rw [h,k]; exact hw.symm,Or.inr k⟩
  refine ⟨i,Set.eq_singleton_iff_unique_mem.mpr ⟨⟨⟨hv.1,hs⟩,hv.2⟩,?_⟩⟩
  intro l hl
  apply unique hl.1 ⟨hv.1,hs⟩
  rw [hi]
  have hlm : M.Adj (d l).1 (d l).2 := hl.1.1
  rcases hl.2 with a|a
  · rw [a] at hlm
    exact Sym2.eq_iff.mpr (Or.inl ⟨a,hwuniq _ hlm⟩)
  · rw [a] at hlm
    exact Sym2.eq_iff.mpr (Or.inr ⟨hwuniq _ hlm.symm,a⟩)

/-- The complement removes a single index at each vertex. -/
theorem degree_complement [Fintype E] {L : Set E} {v : V}
    (hc : degreeIn d Set.univ v = 3) (hl : degreeIn d L v = 1) :
    degreeIn d Lᶜ v = 2 := by
  let p := fun i : E => (d i).1 = v ∨ (d i).2 = v
  have sub : {i ∈ L | p i} ⊆ {i ∈ (Set.univ : Set E) | p i} :=
    fun _ h => ⟨Set.mem_univ _,h.2⟩
  have eq : {i ∈ Lᶜ | p i} =
      {i ∈ (Set.univ : Set E) | p i} \ {i ∈ L | p i} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_compl_iff,Set.mem_sdiff,Set.mem_univ,true_and]
    tauto
  change {i ∈ Lᶜ | p i}.ncard = 2
  rw [eq, Set.ncard_sdiff sub, show {i ∈ (Set.univ : Set E) | p i}.ncard = 3 from hc,
    show {i ∈ L | p i}.ncard = 1 from hl]

/-- Minimize a failed constraint within the offending indices. -/
theorem minimal_inside [Fintype E] {P : Set E → Prop} {A : Set E}
    (ha : P A) : ∃ B ⊆ A, Minimal P B := by
  let F : Set (Set E) := {B | B ⊆ A ∧ P B}
  obtain ⟨B,hB⟩ := (Set.toFinite F).exists_minimal ⟨A,Set.Subset.rfl,ha⟩
  exact ⟨B,hB.1.1,hB.1.2,fun _ hp hsub => hB.2 ⟨Set.Subset.trans hsub hB.1.1,hp⟩ hsub⟩

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2110_12584.main := by
  classical
  intro small planar V E _ _ d loop cubic conn bridge plane e f
  obtain ⟨R,he,hf,cuts,large⟩ := planar V E d loop cubic conn bridge plane e f
  have safe : ∀ U, ¬ (underlying d Rᶜ).IsTutteViolator U := by
    intro U hU
    obtain ⟨B,hBR,hB⟩ := minimal_inside
      (P := fun D : Set E => ∃ T, (underlying d Dᶜ).IsTutteViolator T)
      (A := R) ⟨U,hU⟩
    by_cases h : 3 ≤ B.ncard
    · exact large B h hB hBR
    obtain ⟨T,hT⟩ := hB.1
    exact small V E d loop cubic conn bridge B (by omega) T hT
  obtain ⟨M,hm⟩ := SimpleGraph.tutte.mpr safe
  obtain ⟨L,hL,hdegree⟩ := lift_matching hm
  have sub : R ⊆ Lᶜ := fun _ hR h => hL h hR
  refine ⟨Lᶜ,sub he,sub hf,fun v => degree_complement (cubic v) (hdegree v),?_⟩
  by_contra hno
  let X := {x | (underlying d Lᶜ).Reachable (d e).1 x}
  have cross : ∀ i, ¬ ((d i).1 ∈ X ↔ (d i).2 ∈ X) → i ∈ L := by
    intro i h
    by_contra hi
    have a : (underlying d Lᶜ).Adj (d i).1 (d i).2 :=
      ⟨loop i,i,hi,Or.inl rfl⟩
    exact h ⟨fun hx => SimpleGraph.Reachable.trans hx a.reachable,
      fun hx => SimpleGraph.Reachable.trans hx a.reachable.symm⟩
  obtain ⟨C,hCL,hC⟩ := minimal_inside
    (P := fun D : Set E => ∃ Y : Set V, (d e).1 ∈ Y ∧ (d f).1 ∉ Y ∧
      ∀ i, ¬ ((d i).1 ∈ Y ↔ (d i).2 ∈ Y) → i ∈ D)
    (A := L) ⟨X,SimpleGraph.Reachable.rfl,hno,cross⟩
  obtain ⟨i,hi,hir⟩ := cuts C hC
  exact sub hir (hCL hi)

end
end OMA.R_arxiv_2110_12584_R1
