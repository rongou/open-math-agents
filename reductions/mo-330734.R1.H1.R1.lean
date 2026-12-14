import OMAReductions.R_mo_330734_R1

/-!
For a linear family of sets of at least m edges, each pair of edges occurs in at
most one member. On a graph with 2m−1 vertices this bounds the number of members
by (2m−1)(2m−3). A first-moment count of monochromatic members gives a proper
two-coloring when this bound is less than 2^(m−1), which holds for all m ≥ 9.
The two remaining hypotheses are finite, with a necessary density bound.
-/

namespace OMA.R_mo_330734_R1_H1_R1
open OMA.S_mo_330734


open Finset
open scoped BigOperators

theorem colorOfSmallFamily {α : Type} [DecidableEq α] (U : Finset α)
    (F : Finset (Finset α)) (m : ℕ) (hm : 1 ≤ m)
    (hU : m ≤ U.card) (hF : F.card < 2 ^ (m-1))
    (h : ∀ E ∈ F, E ⊆ U ∧ m ≤ E.card) :
    ∃ c : α → Bool, ∀ E ∈ F, ∃ x ∈ E, ∃ y ∈ E, c x ≠ c y := by
  classical
  let bad (E : Finset α) :=
    (U \ E).powerset ∪ ((U \ E).powerset.image fun A => A ∪ E)
  have size (E) (hE : E ∈ F) : (bad E).card ≤ 2 * 2 ^ (U.card-m) := by
    obtain ⟨inc,lower⟩ := h E hE
    have him := Finset.card_image_le (s := (U \ E).powerset) (f := fun A => A ∪ E)
    have hc := Finset.card_union_le (U \ E).powerset ((U \ E).powerset.image fun A => A ∪ E)
    simp only [Finset.card_powerset, Finset.card_sdiff_of_subset inc] at him hc
    have hpow : 2^(U.card-E.card) ≤ 2^(U.card-m) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp [bad]
    omega
  have hc := Finset.card_biUnion_le_card_mul F bad _ size
  have hs : (F.biUnion bad).card < U.powerset.card := by
    calc
      _ ≤ F.card * (2 * 2^(U.card-m)) := hc
      _ < 2^(m-1) * (2 * 2^(U.card-m)) :=
        Nat.mul_lt_mul_of_pos_right hF (by positivity)
      _ = _ := by
        rw [← Nat.mul_assoc, ← pow_succ, ← pow_add, Finset.card_powerset]
        congr 1; omega
  obtain ⟨A,hA,hgood⟩ := Finset.exists_mem_notMem_of_card_lt_card hs
  have hAU := Finset.mem_powerset.mp hA
  refine ⟨fun x => decide (x ∈ A), ?_⟩
  intro E hE
  have hbad : A ∉ bad E := fun ha => hgood (Finset.mem_biUnion.mpr ⟨E,hE,ha⟩)
  have hex : ∃ x ∈ E, x ∈ A := by
    by_contra! hh
    apply hbad
    apply Finset.mem_union_left
    exact Finset.mem_powerset.mpr (fun x hx => Finset.mem_sdiff.mpr ⟨hAU hx,fun he => hh x he hx⟩)
  have hey : ∃ y ∈ E, y ∉ A := by
    by_contra! hh
    apply hbad
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨A \ E,Finset.mem_powerset.mpr (fun x hx =>
      Finset.mem_sdiff.mpr ⟨hAU (Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hx).2⟩),?_⟩
    exact Finset.sdiff_union_of_subset hh
  obtain ⟨x,hx,hxa⟩ := hex
  obtain ⟨y,hy,hya⟩ := hey
  exact ⟨x,hx,y,hy,by simp [hxa,hya]⟩

theorem countPairs {α : Type} [DecidableEq α] (U : Finset α)
    (F : Finset (Finset α)) (m : ℕ)
    (h : ∀ E ∈ F, E ⊆ U ∧ m ≤ E.card)
    (lin : ∀ E ∈ F, ∀ D ∈ F, E ≠ D → (E ∩ D).card ≤ 1) :
    F.card * m.choose 2 ≤ U.card.choose 2 := by
  classical
  have dis : (F : Set (Finset α)).PairwiseDisjoint (fun E => E.powersetCard 2) := by
    intro E hE D hD hn
    apply Finset.disjoint_left.mpr
    intro B hBE hBD
    obtain ⟨h1,h2⟩ := Finset.mem_powersetCard.mp hBE
    obtain ⟨h3,_⟩ := Finset.mem_powersetCard.mp hBD
    have sub : B ⊆ E ∩ D := fun x hx => Finset.mem_inter.mpr ⟨h1 hx,h3 hx⟩
    have := Finset.card_le_card sub
    have := lin E hE D hD hn
    omega
  have sub : (F.biUnion fun E => E.powersetCard 2) ⊆ U.powersetCard 2 := by
    intro B hB
    obtain ⟨E,hE,hBE⟩ := Finset.mem_biUnion.mp hB
    obtain ⟨h1,h2⟩ := Finset.mem_powersetCard.mp hBE
    exact Finset.mem_powersetCard.mpr ⟨h1.trans (h E hE).1,h2⟩
  calc
    _ = ∑ _E ∈ F, m.choose 2 := by simp
    _ ≤ ∑ E ∈ F, (E.powersetCard 2).card := by
      exact Finset.sum_le_sum (fun E hE => by
        rw [Finset.card_powersetCard]; exact Nat.choose_le_choose 2 (h E hE).2)
    _ = _ := (Finset.card_biUnion dis).symm
    _ ≤ (U.powersetCard 2).card := Finset.card_le_card sub
    _ = _ := Finset.card_powersetCard _ _


private theorem doubleChoose (n : ℕ) : n.choose 2 * 2 = n * (n-1) := by
  cases n with
  | zero => decide
  | succ k => simpa [Nat.choose_one_right] using (Nat.add_one_mul_choose_eq k 1).symm

theorem pairCapacity (m : ℕ) (hm : 2 ≤ m) :
    ((2*m-1).choose 2).choose 2 = (2*m-1)*(2*m-3)*m.choose 2 := by
  obtain ⟨k,rfl⟩ : ∃ k, m = k+2 := ⟨m-2,by omega⟩
  rw [show 2*(k+2)-1 = 2*k+3 by omega, show 2*(k+2)-3 = 2*k+1 by omega]
  have h := doubleChoose (2*k+3)
  rw [show 2*k+3-1 = 2*k+2 by omega] at h
  have hn : (2*k+3).choose 2 = (2*k+3)*(k+1) := by nlinarith
  rw [hn]
  have hx := doubleChoose ((2*k+3)*(k+1))
  have hs : (2*k+3)*(k+1)-1=(2*k+1)*(k+2) := by
    have hh : (2*k+3)*(k+1) = (2*k+1)*(k+2)+1 := by ring
    omega
  rw [hs] at hx
  have hy := doubleChoose (k+2)
  rw [show k+2-1=k+1 by omega] at hy
  have hz := congrArg (fun a : ℕ => ((2*k+3)*(2*k+1))*a) hy
  nlinarith

theorem capacityBelowColorThreshold (m : ℕ) (hm : 9 ≤ m) :
    (2*m-1)*(2*m-3) < 2^(m-1) := by
  obtain ⟨k,rfl⟩ : ∃ k, m = k+9 := ⟨m-9,by omega⟩
  rw [show 2*(k+9)-1 = 2*k+17 by omega, show 2*(k+9)-3 = 2*k+15 by omega,
    show k+9-1=k+8 by omega]
  clear hm
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k+1+8 = (k+8)+1 by omega, pow_succ]
    nlinarith

private theorem inducedSubset {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    inducedEdges G S ⊆ G.edgeFinset := by
  unfold inducedEdges
  apply Finset.filter_subset

private theorem inducedMono {V : Type} [Fintype V] [DecidableEq V]
    (G K : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel K.Adj]
    (h : G ≤ K) (S : Finset V) : inducedEdges G S ⊆ inducedEdges K S := by
  intro e he
  unfold inducedEdges at he ⊢
  obtain ⟨hg, hs⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨SimpleGraph.edgeFinset_mono h hg,hs⟩

private theorem threeVertices (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj] (S : Finset (Fin 3))
    (h : 2 ≤ (inducedEdges G S).card) : S = Finset.univ := by
  have tiny : ∀ X : Finset (Fin 3), X ≠ Finset.univ →
      (inducedEdges (⊤ : SimpleGraph (Fin 3)) X).card ≤ 1 := by decide
  have sub := inducedMono G (⊤ : SimpleGraph (Fin 3)) le_top S
  by_contra hn
  have := tiny S hn
  have := Finset.card_le_card sub
  omega

/-- The remaining orders 5, 7 and 9. -/
def H1 : Prop := ∀ m : ℕ, 3 ≤ m → m ≤ 5 → ∀ (G : SimpleGraph (Fin (2*m-1))) [DecidableRel G.Adj],
    2*m-1 ≤ G.edgeFinset.card → ∀ F : Finset (Finset (Sym2 (Fin (2*m-1)))), F.Nonempty →
    (∀ E ∈ F, m ≤ E.card ∧ ∃ S, E = inducedEdges G S) →
    (∀ E ∈ F, ∀ D ∈ F, E ⊆ D → E = D) →
    (∀ E ∈ F, ∀ e ∈ E, ∃ D ∈ F, D ≠ E ∧ E ∩ D = {e}) →
    (∀ E ∈ F, ∀ D ∈ F, E ≠ D → (E ∩ D).card ≤ 1) →
    2^(m-1) ≤ F.card → 2^(m-1)*m.choose 2 ≤ G.edgeFinset.card.choose 2 →
    ∃ c : Sym2 (Fin (2*m-1)) → Bool, ∀ E ∈ F, ∃ x ∈ E, ∃ y ∈ E, c x ≠ c y

/-- The remaining orders 11, 13 and 15. -/
def H2 : Prop := ∀ m : ℕ, 6 ≤ m → m ≤ 8 → ∀ (G : SimpleGraph (Fin (2*m-1))) [DecidableRel G.Adj],
    2*m-1 ≤ G.edgeFinset.card → ∀ F : Finset (Finset (Sym2 (Fin (2*m-1)))), F.Nonempty →
    (∀ E ∈ F, m ≤ E.card ∧ ∃ S, E = inducedEdges G S) →
    (∀ E ∈ F, ∀ D ∈ F, E ⊆ D → E = D) →
    (∀ E ∈ F, ∀ e ∈ E, ∃ D ∈ F, D ≠ E ∧ E ∩ D = {e}) →
    (∀ E ∈ F, ∀ D ∈ F, E ≠ D → (E ∩ D).card ≤ 1) →
    2^(m-1) ≤ F.card → 2^(m-1)*m.choose 2 ≤ G.edgeFinset.card.choose 2 →
    ∃ c : Sym2 (Fin (2*m-1)) → Bool, ∀ E ∈ F, ∃ x ∈ E, ∃ y ∈ E, c x ≠ c y

theorem main : H1 → H2 → OMA.R_mo_330734_R1.H1 := by
  classical
  intro small middle m hm G _ edges F nonempty family antichain privateEdge linear
  have inside : ∀ E ∈ F, E ⊆ G.edgeFinset ∧ m ≤ E.card := by
    intro E hE
    obtain ⟨hl,S,rfl⟩ := family E hE
    exact ⟨inducedSubset G S,hl⟩
  have ground : m ≤ G.edgeFinset.card := by omega
  by_cases few : F.card < 2 ^ (m-1)
  · exact colorOfSmallFamily G.edgeFinset F m (by omega) ground few inside
  have lower : 2^(m-1) ≤ F.card := by omega
  have pairBound := countPairs G.edgeFinset F m inside linear
  have cap : G.edgeFinset.card ≤ (2*m-1).choose 2 := by
    simpa using (SimpleGraph.card_edgeFinset_le_card_choose_two (G := G))
  have pack : F.card ≤ (2*m-1)*(2*m-3) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos hm)
    rw [← pairCapacity m hm]
    exact pairBound.trans (Nat.choose_le_choose 2 cap)
  have short : m ≤ 8 := by
    by_contra! h
    have := capacityBelowColorThreshold m (by omega)
    omega
  have dense : 2^(m-1)*m.choose 2 ≤ G.edgeFinset.card.choose 2 :=
    (Nat.mul_le_mul_right _ lower).trans pairBound
  have notTwo : m ≠ 2 := by
    rintro rfl
    have same (E) (hE : E ∈ F) : E = inducedEdges G Finset.univ := by
      obtain ⟨hs,S,rfl⟩ := family E hE
      rw [threeVertices G S hs]
    obtain ⟨E,hE⟩ := nonempty
    obtain ⟨e,he⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (family E hE).1)
    obtain ⟨D,hD,ne,_⟩ := privateEdge E hE e he
    exact ne ((same D hD).trans (same E hE).symm)
  by_cases first : m ≤ 5
  · exact small m (by omega) first G edges F nonempty family antichain privateEdge linear lower dense
  · exact middle m (by omega) short G edges F nonempty family antichain privateEdge linear lower dense

end OMA.R_mo_330734_R1_H1_R1
