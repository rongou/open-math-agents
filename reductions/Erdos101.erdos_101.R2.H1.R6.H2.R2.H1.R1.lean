import OMAReductions.R_Erdos101_erdos_101_R2_H1_R6_H2_R2

/-! Disjoint exceptional supports and deletion of marked triples. -/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R6_H2_R2_H1_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Outside a bounded gain set, mixed triangles supported by disjoint sets of
marked triples form only a small packing. Each support uses at most three marks. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ m : ℕ, ∃ σ : ℝ, 0 < σ ∧ ∃ N : ℕ,
  ∀ (S B : Finset ℝ²) (D : ℕ), let n : ℝ := S.card
    let L := linesWithPointsFor 4 (S : Set ℝ²)
    N ≤ S.card → B ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
    η*n ≤ B.card → η*n^2 ≤ L.ncard → η*n ≤ D → 3*D ≤ S.card →
    (∀ p ∈ S, ∃ A : Finset (AffineSubspace ℝ ℝ²), η*n ≤ A.card ∧
      ∀ l ∈ A, p ∈ l ∧ l ∈ L) →
    (∀ p ∈ B, ∃ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ l, l ∈ A ↔ p ∈ l ∧ l ∈ L) ∧ D ≤ A.card ∧ A.card < 2*D) →
    ∃ T : Finset (S × S × S), ExplicitDisjoint T ∧ σ*n^2 ≤ T.card ∧ 24*(m+1) ≤ T.card ∧
      (T : Set (S × S × S)).InjOn (fun e => line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)]) ∧
      (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∈ L) ∧
      ∃ a b d : S → S → ℝˣ,
      (∀ e ∈ T, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) ∧
      ∃ K : Finset ℝˣ, K.card ≤ m ∧
      let bad := fun (u v w : S × S × S) =>
        u.1 = v.1 ∧ u.2.1 = w.2.1 ∧ v.2.2 = w.2.2 ∧
        a v.1 v.2.2 * d u.1 u.2.1 / b w.2.1 w.2.2 ∉ K
      ∀ M : Finset (Finset (S × S × S)),
        (∀ E ∈ M, ∃ u ∈ T, ∃ v ∈ T, ∃ w ∈ T, E = {u,v,w} ∧ bad u v w) →
        (∀ i ∈ M, ∀ j ∈ M, i ≠ j → Disjoint i j) → 6*M.card ≤ T.card

/-- A maximum matching of three-element supports gives a vertex cover:
deleting its union leaves at least half the vertices at this packing threshold. -/
def H2 : Prop :=
  ∀ (X : Type) [DecidableEq X] (T : Finset X) (bad : X → X → X → Prop),
    (∀ M : Finset (Finset X),
      (∀ E ∈ M, ∃ u ∈ T, ∃ v ∈ T, ∃ w ∈ T, E = {u,v,w} ∧ bad u v w) →
      (∀ i ∈ M, ∀ j ∈ M, i ≠ j → Disjoint i j) → 6*M.card ≤ T.card) →
    ∃ U ⊆ T, T.card ≤ 2*U.card ∧ ∀ u ∈ U, ∀ v ∈ U, ∀ w ∈ U, ¬ bad u v w

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R6_H2_R2.H1 := by
  intro pack clean η hη
  obtain ⟨m,σ,hσ,N,h⟩ := pack η hη
  refine ⟨m+1,σ/2,by positivity,N,?_⟩
  intro S B D n L hn hs h5 hb hl hd hc ha hr
  obtain ⟨T,hdis,hsize,hlarge,hi,hgeom,a,b,d,hw,K,hK,hpack⟩ :=
    h S B D hn hs h5 hb hl hd hc ha hr
  obtain ⟨U,sub,hu,good⟩ := clean _ T _ hpack
  refine ⟨U,⟨fun _ _ _ _ h h' => hdis.inj₀ (sub h) (sub h'),
    fun _ _ _ _ h h' => hdis.inj₁ (sub h) (sub h'),
    fun _ _ _ _ h h' => hdis.inj₂ (sub h) (sub h')⟩,?_,by omega,
    hi.mono (Finset.coe_subset.mpr sub),fun e he => hgeom e (sub he),
    a,b,d,fun e he => hw e (sub he),?_⟩

  · have hu' : (T.card : ℝ) ≤ 2*(U.card : ℝ) := by exact_mod_cast hu
    dsimp only [n]
    linarith only [hu',hsize]
  · dsimp only
    apply lt_of_le_of_lt _ (by positivity : 0 < (U.card / 2 + 1)^(m+1))
    apply Nat.le_zero.mpr
    refine Eq.trans ?_ (Set.ncard_empty (Fin (m+1) → S × S × S))
    apply congrArg Set.ncard
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro f hf
    let gain (i : Fin (m+1)) := a (f i).1 (f i).2.2 * d (f i).1 (f i).2.1 /
      b (f i).2.1 (f i).2.2
    have mem (i) : gain i ∈ K := by
      obtain ⟨⟨z,hz⟩,⟨y,hy⟩,⟨x,hx⟩⟩ := (Finset.mem_filter.mp (hf.1 i)).2
      exact Classical.byContradiction fun hn => good _ hz _ hy _ hx ⟨rfl,rfl,rfl,hn⟩
    have inj : Function.Injective gain := by
      intro i j he
      rcases lt_trichotomy i j with hij | hij | hij
      · exact False.elim (hf.2 i j hij (Or.inl he))
      · exact hij
      · exact False.elim (hf.2 j i hij (Or.inl he.symm))
    have bound := Finset.card_le_card (show Finset.univ.image gain ⊆ K by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact mem i)
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin] at bound
    omega

end OMA.R_Erdos101_erdos_101_R2_H1_R6_H2_R2_H1_R1
