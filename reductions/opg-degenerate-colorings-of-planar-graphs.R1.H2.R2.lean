import OMAReductions.R_opg_degenerate_colorings_of_planar_graphs_R1
import Mathlib

/-!
Degenerate five-colorings pull back through locally injective graph homomorphisms.
This allows induction on the size of a planar target, and the use of nonplanar
targets when their colorings can be constructed directly. Two such constructions
are width-four chordal completions and subgraphs of a rooted forest times a path.

The earlier-neighbor coloring criterion is the ordered form of Observation 1
in Kierstead, Mohar, Špacapan, Yang and Zhu, SIAM J. Discrete Math. (2009),
doi:10.1137/070703697. We use the upstream convention of at most k-1 neighbors.
-/

namespace BorodinOrder

open Classical in
theorem greedy_five {n : ℕ} (H : SimpleGraph (Fin n)) (rank : Fin n → ℕ)
    (hr : Function.Injective rank)
    (width : ∀ v, ((Finset.univ.filter (fun w => H.Adj v w ∧ rank w < rank v))).card ≤ 4) :
    Nonempty (H.Coloring (Fin 5)) := by
  classical
  let earlier (v : Fin n) := Finset.univ.filter (fun w => H.Adj v w ∧ rank w < rank v)
  let used (v : Fin n) (f : ∀ w : Fin n, rank w < rank v → Fin 5) : Finset (Fin 5) :=
    (earlier v).attach.image fun w => f w.val ((Finset.mem_filter.mp w.property).2.2)
  have missing (v : Fin n) (f : ∀ w : Fin n, rank w < rank v → Fin 5) :
      ∃ i : Fin 5, i ∉ used v f := by
    have hcard : (used v f).card ≤ 4 :=
      (Finset.card_image_le.trans Finset.card_attach.le).trans (width v)
    by_contra! hall
    have huniv : used v f = Finset.univ := Finset.eq_univ_of_forall hall
    rw [huniv] at hcard
    simp at hcard
  let step (v : Fin n) (f : ∀ w : Fin n, rank w < rank v → Fin 5) : Fin 5 :=
    Classical.choose (missing v f)
  let c : Fin n → Fin 5 := (measure rank).wf.fix step
  have hc (v : Fin n) : c v = step v (fun w _ => c w) :=
    (measure rank).wf.fix_eq step v
  have diff (v w : Fin n) (adj : H.Adj v w) (lt : rank w < rank v) : c v ≠ c w := by
    have hn : c v ∉ used v (fun x _ => c x) := by
      rw [hc v]
      exact Classical.choose_spec (missing v (fun x _ => c x))
    have hw : w ∈ earlier v :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, adj, lt⟩
    have hused : c w ∈ used v (fun x _ => c x) :=
      Finset.mem_image.mpr ⟨⟨w, hw⟩, Finset.mem_attach _ _, rfl⟩
    exact fun eq => hn (eq ▸ hused)
  refine ⟨SimpleGraph.Coloring.mk c ?_⟩
  intro v w adj
  rcases lt_or_gt_of_ne (fun eq => H.ne_of_adj adj (hr eq)) with lt | gt
  · exact (diff w v adj.symm lt).symm
  · exact diff v w adj gt

end BorodinOrder

namespace BorodinOrder
open OMA.S_opg_degenerate_colorings_of_planar_graphs

/-- Ordered version of Observation 1 of Kierstead, Mohar, Špacapan, Yang and Zhu,
The Two-Coloring Number and Degenerate Colorings of Planar Graphs. -/
theorem of_earlier_colors {n : ℕ} {G : SimpleGraph (Fin n)} (C : G.Coloring (Fin 5))
    (rank : Fin n → ℕ) (strict : ∀ v w, G.Adj v w → rank v ≠ rank w)
    (different : ∀ v a b, G.Adj v a → G.Adj v b → rank a < rank v → rank b < rank v →
      C a = C b → a = b) (K : Finset (Fin 5)) :
    DegenerateOn G {v | C v ∈ K} (K.card-1) := by
  classical
  intro T hT hne
  obtain ⟨v, hv, last⟩ := T.exists_max_image rank hne
  refine ⟨v, hv, ?_⟩
  let S := T.filter (G.Adj v)
  have prev (w : Fin n) (hw : w ∈ S) : rank w < rank v := by
    obtain ⟨hm, adj⟩ := Finset.mem_filter.mp hw
    exact lt_of_le_of_ne (last w hm) (strict v w adj).symm
  have inject : Set.InjOn C (S : Set (Fin n)) := by
    intro a ha b hb hab
    exact different v a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
      (prev a ha) (prev b hb) hab
  have hsub : S.image C ⊆ K.erase (C v) := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hm, adj⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_erase.mpr ⟨(C.map_rel adj).symm, hT w hm⟩
  calc
    S.card = (S.image C).card := (Finset.card_image_of_injOn inject).symm
    _ ≤ (K.erase (C v)).card := Finset.card_le_card hsub
    _ = K.card-1 := Finset.card_erase_of_mem (hT v hv)

open Classical in
theorem of_completion {n : ℕ} (G H : SimpleGraph (Fin n)) (sub : G ≤ H)
    (rank : Fin n → ℕ) (hr : Function.Injective rank)
    (width : ∀ v, (Finset.univ.filter (fun w => H.Adj v w ∧ rank w < rank v)).card ≤ 4)
    (clique : ∀ v a b, H.Adj v a → H.Adj v b → rank a < rank v → rank b < rank v →
      a ≠ b → H.Adj a b) :
    ∃ C : G.Coloring (Fin 5), ∀ K : Finset (Fin 5), 1 ≤ K.card → K.card ≤ 4 →
      DegenerateOn G {v | C v ∈ K} (K.card-1) := by
  obtain ⟨c⟩ := greedy_five H rank hr width
  let C : G.Coloring (Fin 5) := SimpleGraph.Coloring.mk c (fun adj => c.map_rel (sub adj))
  refine ⟨C, fun K _ _ => of_earlier_colors C rank (fun v w h e => G.ne_of_adj h (hr e)) ?_ K⟩
  intro v a b ha hb h1 h2 eq
  by_contra ne
  exact (c.map_rel (clique v a b (sub ha) (sub hb) h1 h2 ne)) eq

theorem small {n : ℕ} (G : SimpleGraph (Fin n)) (hn : n ≤ 5) :
    ∃ C : G.Coloring (Fin 5), ∀ K : Finset (Fin 5), 1 ≤ K.card → K.card ≤ 4 →
      DegenerateOn G {v | C v ∈ K} (K.card-1) := by
  let c (v : Fin n) : Fin 5 := ⟨v.val, lt_of_lt_of_le v.isLt hn⟩
  have inj : Function.Injective c := fun _ _ eq => Fin.ext (congrArg (fun z : Fin 5 => z.val) eq)
  let C := SimpleGraph.Coloring.mk (G := G) c (fun ha eq => G.ne_of_adj ha (inj eq))
  exact ⟨C, fun K _ _ => of_earlier_colors C Fin.val (fun _ _ h eq => G.ne_of_adj h (Fin.ext eq))
    (fun _ _ _ _ _ _ _ eq => inj eq) K⟩

end BorodinOrder

namespace BorodinFold

open OMA.S_opg_degenerate_colorings_of_planar_graphs

theorem pullback {n m : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    (f : G →g H) (hf : ∀ v a b, G.Adj v a → G.Adj v b → f a = f b → a = b)
    (C : H.Coloring (Fin 5))
    (hc : ∀ K : Finset (Fin 5), 1 ≤ K.card → K.card ≤ 4 →
      DegenerateOn H {v | C v ∈ K} (K.card - 1)) :
    ∃ C : G.Coloring (Fin 5), ∀ K : Finset (Fin 5), 1 ≤ K.card → K.card ≤ 4 →
      DegenerateOn G {v | C v ∈ K} (K.card - 1) := by
  classical
  refine ⟨C.comap f, ?_⟩
  intro K hLower hUpper T hT hNonempty
  have hImageColors : ∀ w ∈ T.image f, w ∈ {v | C v ∈ K} := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    exact hT v hv
  obtain ⟨w, hw, hDegree⟩ :=
    hc K hLower hUpper (T.image f) hImageColors (hNonempty.image f)
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
  refine ⟨v, hv, ?_⟩
  have hInjective : Set.InjOn f (↑(T.filter (G.Adj v)) : Set (Fin n)) := by
    intro a ha b hb hab
    exact hf v a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hab
  have hSubset : (T.filter (G.Adj v)).image f ⊆
      (T.image f).filter (H.Adj (f v)) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨haT, haAdj⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, haT, rfl⟩, f.map_adj haAdj⟩
  rw [← Finset.card_image_of_injOn hInjective]
  exact (Finset.card_le_card hSubset).trans hDegree

theorem triangle_image {n m : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    (f : G →g H) (ht : ¬G.CliqueFree 3) : ¬H.CliqueFree 3 := by
  classical
  unfold SimpleGraph.CliqueFree at ht
  push Not at ht
  obtain ⟨s, hs⟩ := ht
  have hInjective : Set.InjOn f (↑s : Set (Fin n)) := by
    intro a ha b hb hab
    by_contra hne
    exact H.ne_of_adj (f.map_adj (hs.isClique ha hb hne)) hab
  have himage : H.IsNClique 3 (s.image f) := by
    refine ⟨?_, (Finset.card_image_of_injOn hInjective).trans hs.card_eq⟩
    intro a ha b hb hab
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    exact f.map_adj (hs.isClique hv hw (ne_of_apply_ne f hab))
  exact himage.not_cliqueFree

theorem triangle_cyclic {m : ℕ} {H : SimpleGraph (Fin m)}
    (ht : ¬H.CliqueFree 3) : ¬H.IsAcyclic := by
  intro h
  exact ht (h.cliqueFree (Nat.le_refl 3))

end BorodinFold

namespace OMA.R_opg_degenerate_colorings_of_planar_graphs_R1_H2_R2
open OMA.S_opg_degenerate_colorings_of_planar_graphs

/-- A five-coloring for the finite subgraphs of a rooted forest times a path.
Rows and columns describe the vertices of the strong product. -/
def H1 : Prop :=
  ∀ (m : ℕ) (H : SimpleGraph (Fin m)), (∃ (row col : Fin m → ℕ) (parent depth : ℕ → ℕ),
      Function.Injective (fun v => (row v, col v)) ∧
      ∀ v w, H.Adj v w →
        (row v = row w ∧ (col v + 1 = col w ∨ col w + 1 = col v)) ∨
        (parent (row v) = row w ∧ depth (row v) = depth (row w) + 1 ∧
          col v ≤ col w + 1 ∧ col w ≤ col v + 1) ∨
        (parent (row w) = row v ∧ depth (row w) = depth (row v) + 1 ∧
          col v ≤ col w + 1 ∧ col w ≤ col v + 1)) →
    ∃ C : H.Coloring (Fin 5), ∀ K : Finset (Fin 5), 1 ≤ K.card → K.card ≤ 4 →
      DegenerateOn H {v | C v ∈ K} (K.card - 1)

open Classical in
/-- The remaining graphs have no locally injective homomorphism into a smaller planar
graph, a graph with a width-four chordal completion, or a forest-path product subgraph. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 6 ≤ n → ¬ G.IsAcyclic → ¬ G.CliqueFree 3 → Planar G →
    (¬ ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (f : G →g H),
      (∀ v a b, G.Adj v a → G.Adj v b → f a = f b → a = b) ∧
      ((m < n ∧ Planar H) ∨ (∃ (J : SimpleGraph (Fin m)) (rank : Fin m → ℕ), H ≤ J ∧ Function.Injective rank ∧
      (∀ v, (Finset.univ.filter (fun w => J.Adj v w ∧ rank w < rank v)).card ≤ 4) ∧
      ∀ v a b, J.Adj v a → J.Adj v b → rank a < rank v → rank b < rank v → a ≠ b → J.Adj a b) ∨ (∃ (row col : Fin m → ℕ) (parent depth : ℕ → ℕ),
      Function.Injective (fun v => (row v, col v)) ∧
      ∀ v w, H.Adj v w →
        (row v = row w ∧ (col v + 1 = col w ∨ col w + 1 = col v)) ∨
        (parent (row v) = row w ∧ depth (row v) = depth (row w) + 1 ∧
          col v ≤ col w + 1 ∧ col w ≤ col v + 1) ∨
        (parent (row w) = row v ∧ depth (row w) = depth (row v) + 1 ∧
          col v ≤ col w + 1 ∧ col w ≤ col v + 1)))) → ∃ C : G.Coloring (Fin 5), ∀ K : Finset (Fin 5), 1 ≤ K.card → K.card ≤ 4 →
      DegenerateOn G {v | C v ∈ K} (K.card - 1)

theorem main : H1 → H2 → OMA.R_opg_degenerate_colorings_of_planar_graphs_R1.H2 := by
  classical
  intro strip remaining n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G hn hcy ht hp
    by_cases found : ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (f : G →g H),
      (∀ v a b, G.Adj v a → G.Adj v b → f a = f b → a = b) ∧
      ((m < n ∧ Planar H) ∨ (∃ (J : SimpleGraph (Fin m)) (rank : Fin m → ℕ), H ≤ J ∧ Function.Injective rank ∧
      (∀ v, (Finset.univ.filter (fun w => J.Adj v w ∧ rank w < rank v)).card ≤ 4) ∧
      ∀ v a b, J.Adj v a → J.Adj v b → rank a < rank v → rank b < rank v → a ≠ b → J.Adj a b) ∨ (∃ (row col : Fin m → ℕ) (parent depth : ℕ → ℕ),
      Function.Injective (fun v => (row v, col v)) ∧
      ∀ v w, H.Adj v w →
        (row v = row w ∧ (col v + 1 = col w ∨ col w + 1 = col v)) ∨
        (parent (row v) = row w ∧ depth (row v) = depth (row w) + 1 ∧
          col v ≤ col w + 1 ∧ col w ≤ col v + 1) ∨
        (parent (row w) = row v ∧ depth (row w) = depth (row v) + 1 ∧
          col v ≤ col w + 1 ∧ col w ≤ col v + 1)))
    · obtain ⟨m,H,f,hf,hhost⟩ := found
      suffices good : ∃ C : H.Coloring (Fin 5), ∀ K : Finset (Fin 5), 1 ≤ K.card → K.card ≤ 4 →
          DegenerateOn H {v | C v ∈ K} (K.card - 1) by
        obtain ⟨C,hC⟩ := good
        exact BorodinFold.pullback f hf C hC
      rcases hhost with ⟨hm,hpH⟩ | ⟨J,rank,sub,inj,width,clique⟩ | layout
      · by_cases six : 6 ≤ m
        · have tri := BorodinFold.triangle_image f ht
          exact ih m hm H six (BorodinFold.triangle_cyclic tri) tri hpH
        · exact BorodinOrder.small H (by omega)
      · exact BorodinOrder.of_completion H J sub rank inj width clique
      · exact strip m H layout
    · exact remaining n G hn hcy ht hp found

end OMA.R_opg_degenerate_colorings_of_planar_graphs_R1_H2_R2
