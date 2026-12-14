import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R1
import Mathlib

-- Reduction TotalColoringConjecture.total_coloring_conjecture.R1.H2.R2 of step TotalColoringConjecture.total_coloring_conjecture.R1.H2
-- Credit: @Ho2ru

/-!
A total coloring of each induced side can be joined across a cut with zero,
one, or two edges. For two edges the boundary palette lemma uses an explicit
permutation of the right-hand palette and permits repeated endpoints.
A minimum counterexample of maximum degree five therefore has at least
three edges in every nontrivial cut.
-/

/- Choosing compatible colors at the ends of a two-edge cut. -/

namespace TotalColoringTwoCut

private theorem exists_fresh {q : ℕ} (s : Finset (Fin q)) (hs : s.card < q) :
    ∃ x, x ∉ s := by
  by_contra h
  have hsub : (Finset.univ : Finset (Fin q)) ⊆ s := by
    intro x _
    by_contra hx
    exact h ⟨x, hx⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_univ, Fintype.card_fin] at hc
  omega

private theorem exists_fresh_except {q : ℕ} (s : Finset (Fin q)) (hs : s.card + 2 ≤ q)
    (z : Fin q) : ∃ x, x ∉ s ∧ x ≠ z := by
  have hc := Finset.card_insert_le z s
  obtain ⟨x, hx⟩ := exists_fresh (insert z s) (by omega)
  exact ⟨x, fun h => hx (Finset.mem_insert_of_mem h),
    fun h => hx (Finset.mem_insert.mpr (Or.inl h))⟩

private theorem assign_by_swap {α : Type*} [DecidableEq α]
    (π : Equiv.Perm α) (a b : α) :
    ∃ σ : Equiv.Perm α, σ a = b ∧
      ∀ x, x ≠ a → π x ≠ b → σ x = π x := by
  refine ⟨π.trans (Equiv.swap (π a) b), Equiv.swap_apply_left _ _, ?_⟩
  intro x hxa hxb
  exact Equiv.swap_apply_of_ne_of_ne (fun h => hxa (π.injective h)) hxb

/-- Rename the colors on the right and color two crossing edges. The used colors
at each endpoint leave two colors free. The endpoints on one side may coincide. -/
theorem exists_palette {q : ℕ} (hq : 5 ≤ q)
    (left₁ left₂ right₁ right₂ : Finset (Fin q)) (u₁ u₂ v₁ v₂ : Fin q)
    (hl₁ : left₁.card + 2 ≤ q) (hl₂ : left₂.card + 2 ≤ q)
    (hr₁ : right₁.card + 2 ≤ q) (hr₂ : right₂.card + 2 ≤ q)
    (hv₁ : v₁ ∈ right₁) (hv₂ : v₂ ∈ right₂) :
    ∃ (π : Equiv.Perm (Fin q)) (c₁ c₂ : Fin q),
      c₁ ≠ c₂ ∧ c₁ ∉ left₁ ∧ c₂ ∉ left₂ ∧
      π.symm c₁ ∉ right₁ ∧ π.symm c₂ ∉ right₂ ∧ π v₁ ≠ u₁ ∧ π v₂ ≠ u₂ := by
  obtain ⟨c₁, hc₁, hc₁u₂⟩ := exists_fresh_except left₁ hl₁ u₂
  obtain ⟨c₂, hc₂, hc₂c₁⟩ := exists_fresh_except left₂ hl₂ c₁
  obtain ⟨a₂, ha₂, ha₂v₁⟩ := exists_fresh_except right₂ hr₂ v₁
  obtain ⟨a₁, ha₁, ha₁a₂⟩ := exists_fresh_except right₁ hr₁ a₂
  have hv₁a₁ : v₁ ≠ a₁ := fun h => ha₁ (h ▸ hv₁)
  have hv₂a₂ : v₂ ≠ a₂ := fun h => ha₂ (h ▸ hv₂)
  obtain ⟨π₁, hπ₁, _⟩ := assign_by_swap (Equiv.refl _) a₁ c₁
  obtain ⟨π₂, hπ₂₂, keep₂⟩ := assign_by_swap π₁ a₂ c₂
  have hπ₂₁ : π₂ a₁ = c₁ :=
    (keep₂ a₁ ha₁a₂ (by simpa only [hπ₁] using hc₂c₁.symm)).trans hπ₁

  -- Put the first boundary vertex outside both forbidden vertex colors.
  obtain ⟨d₁, hd₁⟩ := exists_fresh ({c₁,c₂,u₁,u₂} : Finset (Fin q))
    (lt_of_le_of_lt Finset.card_le_four (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd₁
  obtain ⟨hd₁c₁, hd₁c₂, hd₁u₁, hd₁u₂⟩ := hd₁
  obtain ⟨π₃, hπ₃v₁, keep₃⟩ := assign_by_swap π₂ v₁ d₁
  have hπ₃₁ : π₃ a₁ = c₁ :=
    (keep₃ a₁ hv₁a₁.symm (by simpa only [hπ₂₁] using (Ne.symm hd₁c₁))).trans hπ₂₁
  have hπ₃₂ : π₃ a₂ = c₂ :=
    (keep₃ a₂ ha₂v₁ (by simpa only [hπ₂₂] using (Ne.symm hd₁c₂))).trans hπ₂₂
  have finish (π : Equiv.Perm (Fin q)) (h₁ : π a₁ = c₁) (h₂ : π a₂ = c₂)
      (h₃ : π v₁ ≠ u₁) (h₄ : π v₂ ≠ u₂) :
      ∃ (σ : Equiv.Perm (Fin q)) (b₁ b₂ : Fin q),
        b₁ ≠ b₂ ∧ b₁ ∉ left₁ ∧ b₂ ∉ left₂ ∧
        σ.symm b₁ ∉ right₁ ∧ σ.symm b₂ ∉ right₂ ∧ σ v₁ ≠ u₁ ∧ σ v₂ ≠ u₂ := by
    have h₁' : π.symm c₁ = a₁ := by rw [← h₁, Equiv.symm_apply_apply]
    have h₂' : π.symm c₂ = a₂ := by rw [← h₂, Equiv.symm_apply_apply]
    exact ⟨π, c₁, c₂, hc₂c₁.symm, hc₁, hc₂, h₁'.symm ▸ ha₁, h₂'.symm ▸ ha₂, h₃, h₄⟩

  by_cases v₂a₁ : v₂ = a₁
  · exact finish π₃ hπ₃₁ hπ₃₂ (hπ₃v₁.symm ▸ hd₁u₁)
      (by simpa only [v₂a₁, hπ₃₁] using hc₁u₂)
  by_cases v₂v₁ : v₂ = v₁
  · exact finish π₃ hπ₃₁ hπ₃₂ (hπ₃v₁.symm ▸ hd₁u₁)
      (by simpa only [v₂v₁, hπ₃v₁] using hd₁u₂)

  -- The second boundary vertex is still free. Keep all three earlier images.
  obtain ⟨d₂, hd₂⟩ := exists_fresh ({c₁,c₂,d₁,u₂} : Finset (Fin q))
    (lt_of_le_of_lt Finset.card_le_four (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd₂
  obtain ⟨hd₂c₁, hd₂c₂, hd₂d₁, hd₂u₂⟩ := hd₂
  obtain ⟨π₄, hπ₄v₂, keep₄⟩ := assign_by_swap π₃ v₂ d₂
  have hπ₄₁ : π₄ a₁ = c₁ :=
    (keep₄ a₁ (Ne.symm v₂a₁) (by simpa only [hπ₃₁] using (Ne.symm hd₂c₁))).trans hπ₃₁
  have hπ₄₂ : π₄ a₂ = c₂ :=
    (keep₄ a₂ hv₂a₂.symm (by simpa only [hπ₃₂] using (Ne.symm hd₂c₂))).trans hπ₃₂
  have hπ₄v₁ : π₄ v₁ = d₁ :=
    (keep₄ v₁ (Ne.symm v₂v₁) (by simpa only [hπ₃v₁] using (Ne.symm hd₂d₁))).trans hπ₃v₁
  exact finish π₄ hπ₄₁ hπ₄₂ (hπ₄v₁.symm ▸ hd₁u₁) (hπ₄v₂.symm ▸ hd₂u₂)

end TotalColoringTwoCut

/- Gluing total colorings across cuts with at most two edges. -/

namespace TotalColoringTwoCut

open SimpleGraph
open scoped Classical

variable {V : Type*}

private noncomputable def cutEdges [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Set V) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter (fun e => (∃ x ∈ e, x ∈ s) ∧ (∃ y ∈ e, y ∉ s))

private noncomputable def crossPairs [Fintype V] (G : SimpleGraph V) (s : Set V) :
    Finset (V × V) := by
  classical
  exact Finset.univ.filter (fun e => e.1 ∈ s ∧ e.2 ∉ s ∧ G.Adj e.1 e.2)

private theorem mem_crossPairs [Fintype V] (G : SimpleGraph V) (s : Set V) (e : V × V) :
    e ∈ crossPairs G s ↔ e.1 ∈ s ∧ e.2 ∉ s ∧ G.Adj e.1 e.2 := by
  classical
  simp [crossPairs]

private theorem crossPairs_card_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Set V) : (crossPairs G s).card ≤ (cutEdges G s).card := by
  classical
  refine Finset.card_le_card_of_injOn (fun e : V × V => s(e.1,e.2)) ?_ ?_
  · intro e he
    obtain ⟨hx, hy, hxy⟩ := (mem_crossPairs G s e).mp he
    apply Finset.mem_filter.mpr
    exact ⟨G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hxy),
      ⟨e.1, Sym2.mem_mk_left _ _, hx⟩, ⟨e.2, Sym2.mem_mk_right _ _, hy⟩⟩
  · intro e he f hf h
    obtain ⟨hx, _, _⟩ := (mem_crossPairs G s e).mp he
    obtain ⟨_, hy, _⟩ := (mem_crossPairs G s f).mp hf
    rcases Sym2.eq_iff.mp h with h | h
    · exact Prod.ext h.1 h.2
    · exact (hy (h.1 ▸ hx)).elim

private def edgeBetween (G : SimpleGraph V) {x y : V} (h : G.Adj x y) : G.edgeSet :=
  ⟨s(x,y), G.mem_edgeSet.mpr h⟩

private structure SideColors (G : SimpleGraph V) (s : Set V) (q : ℕ) where
  vertex : V → Fin q
  edge : V → V → Fin q
  edge_symm : ∀ x y, edge x y = edge y x
  vertex_ne : ∀ {x y}, x ∈ s → y ∈ s → G.Adj x y → vertex x ≠ vertex y
  vertex_edge : ∀ {x y}, x ∈ s → y ∈ s → G.Adj x y → vertex x ≠ edge x y
  edge_ne : ∀ {x y z}, x ∈ s → y ∈ s → z ∈ s →
    G.Adj x y → G.Adj x z → y ≠ z → edge x y ≠ edge x z

private theorem sideColors_exists (G : SimpleGraph V) (s : Set V) {q : ℕ}
    (default : Fin q) (h : (G.induce s).TotalColorable q) : Nonempty (SideColors G s q) := by
  classical
  obtain ⟨c, hc⟩ := h
  let vc (x : V) : Fin q := if hx : x ∈ s then c (.inl ⟨x,hx⟩) else default
  let ec (x y : V) : Fin q := if h : x ∈ s ∧ y ∈ s ∧ G.Adj x y then
    c (.inr (edgeBetween (G.induce s) (x := ⟨x,h.1⟩) (y := ⟨y,h.2.1⟩) h.2.2))
    else default
  refine ⟨⟨vc, ec, ?_, ?_, ?_, ?_⟩⟩
  · intro x y
    by_cases h : x ∈ s ∧ y ∈ s ∧ G.Adj x y
    · have h' : y ∈ s ∧ x ∈ s ∧ G.Adj y x := ⟨h.2.1,h.1,h.2.2.symm⟩
      simp only [ec, dif_pos h, dif_pos h']
      apply congrArg (fun e : (G.induce s).edgeSet => c (.inr e))
      exact Subtype.ext Sym2.eq_swap
    · have h' : ¬ (y ∈ s ∧ x ∈ s ∧ G.Adj y x) := fun h' => h ⟨h'.2.1,h'.1,h'.2.2.symm⟩
      simp only [ec, dif_neg h, dif_neg h']
  · intro x y hx hy hxy
    simpa only [vc, dif_pos hx, dif_pos hy] using hc.1 ⟨x,hx⟩ ⟨y,hy⟩ hxy
  · intro x y hx hy hxy
    let e := edgeBetween (G.induce s) (x := ⟨x,hx⟩) (y := ⟨y,hy⟩) hxy
    simpa only [vc, ec, dif_pos hx, dif_pos (show x ∈ s ∧ y ∈ s ∧ G.Adj x y from ⟨hx,hy,hxy⟩)]
      using hc.2.2 ⟨x,hx⟩ e (Sym2.mem_mk_left _ _)
  · intro x y z hx hy hz hxy hxz hyz
    let e := edgeBetween (G.induce s) (x := ⟨x,hx⟩) (y := ⟨y,hy⟩) hxy
    let f := edgeBetween (G.induce s) (x := ⟨x,hx⟩) (y := ⟨z,hz⟩) hxz
    have hne : e ≠ f := by
      intro h
      have h' := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp h' with h' | h'
      · exact hyz (congrArg Subtype.val h'.2)
      · exact hyz (congrArg Subtype.val (h'.2.trans h'.1))
    simpa only [ec, dif_pos (show x ∈ s ∧ y ∈ s ∧ G.Adj x y from ⟨hx,hy,hxy⟩),
      dif_pos (show x ∈ s ∧ z ∈ s ∧ G.Adj x z from ⟨hx,hz,hxz⟩)] using
      hc.2.1 e f hne ⟨⟨x,hx⟩, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩

private noncomputable def usedColors [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : Set V} {q : ℕ} (C : SideColors G s q) (x : V) : Finset (Fin q) := by
  classical
  exact insert (C.vertex x) (((G.neighborFinset x).filter (· ∈ s)).image (C.edge x))

private theorem vertex_mem_used [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : Set V} {q : ℕ} (C : SideColors G s q) (x : V) :
    C.vertex x ∈ usedColors C x := by
  classical
  simp [usedColors]

private theorem edge_mem_used [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : Set V} {q : ℕ} (C : SideColors G s q) {x y : V} (hy : y ∈ s) (hxy : G.Adj x y) :
    C.edge x y ∈ usedColors C x := by
  classical
  exact Finset.mem_insert_of_mem <| Finset.mem_image.mpr
    ⟨y, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x y).mpr hxy, hy⟩, rfl⟩

private theorem usedColors_card_le [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {s : Set V} {q : ℕ} (C : SideColors G s q)
    {x y : V} (hy : y ∉ s) (hxy : G.Adj x y) :
    (usedColors C x).card ≤ G.degree x := by
  classical
  let t := (G.neighborFinset x).filter (· ∈ s)
  have hnot : y ∉ t := fun h => hy (Finset.mem_filter.mp h).2
  have hsub : insert y t ⊆ G.neighborFinset x :=
    Finset.insert_subset_iff.mpr ⟨(G.mem_neighborFinset x y).mpr hxy, Finset.filter_subset _ _⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot, G.card_neighborFinset_eq_degree] at hc
  have hused : (usedColors C x).card ≤ t.card + 1 := by
    change (insert (C.vertex x) (t.image (C.edge x))).card ≤ t.card + 1
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
  exact hused.trans hc

-- The conversion from symmetric endpoint colorings follows the API used in the
-- canonical maximum-degree-five reduction by @mucoucah.
private theorem totalColorable_of_pair {G : SimpleGraph V} {q : ℕ}
    (vc : V → Fin q) (ec : V → V → Fin q)
    (hs : ∀ x y, ec x y = ec y x)
    (hvv : ∀ x y, G.Adj x y → vc x ≠ vc y)
    (hve : ∀ x y, G.Adj x y → vc x ≠ ec x y)
    (hee : ∀ x y z, G.Adj x y → G.Adj x z → y ≠ z → ec x y ≠ ec x z) :
    G.TotalColorable q := by
  let c : V ⊕ G.edgeSet → Fin q :=
    fun x => match x with
    | .inl v => vc v
    | .inr e => Sym2.lift ⟨ec, hs⟩ e.1
  refine ⟨c, hvv, ?_, ?_⟩
  · rintro ⟨e, he⟩ ⟨f, hf⟩ hne ⟨v, hv, hv'⟩
    obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.mp hv
    obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp hv'
    have hab : a ≠ b := by rintro rfl; exact hne rfl
    exact hee v a b (G.mem_edgeSet.mp he) (G.mem_edgeSet.mp hf) hab
  · rintro v ⟨e, he⟩ hv
    obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.mp hv
    exact hve v a (G.mem_edgeSet.mp he)

private theorem assemble [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : Set V} {q : ℕ} (L : SideColors G s q) (R : SideColors G sᶜ q)
    (π : Equiv.Perm (Fin q)) (cross : V × V → Fin q)
    (hfit : ∀ e ∈ crossPairs G s, L.vertex e.1 ≠ π (R.vertex e.2) ∧
      cross e ∉ usedColors L e.1 ∧ π.symm (cross e) ∉ usedColors R e.2)
    (hinj : (↑(crossPairs G s) : Set (V × V)).InjOn cross) :
    G.TotalColorable q := by
  classical
  let vertex (v : V) := if v ∈ s then L.vertex v else π (R.vertex v)
  let edge (u v : V) :=
    if u ∈ s then
      if v ∈ s then L.edge u v else cross (u,v)
    else
      if v ∈ s then cross (v,u) else π (R.edge u v)
  have hm {u v : V} (hu : u ∈ s) (hv : v ∉ s) (h : G.Adj u v) :
      (u,v) ∈ crossPairs G s := (mem_crossPairs G s (u,v)).mpr ⟨hu,hv,h⟩
  have left_diff {u v : V} (hu : u ∈ s) (hv : v ∉ s) (h : G.Adj u v) {a : Fin q}
      (ha : a ∈ usedColors L u) : a ≠ cross (u,v) :=
    fun he => (hfit _ (hm hu hv h)).2.1 (he ▸ ha)
  have right_diff {u v : V} (hu : u ∈ s) (hv : v ∉ s) (h : G.Adj u v) {a : Fin q}
      (ha : a ∈ usedColors R v) : π a ≠ cross (u,v) := by
    intro he
    apply (hfit _ (hm hu hv h)).2.2
    rwa [← he, Equiv.symm_apply_apply]
  refine totalColorable_of_pair vertex edge ?_ ?_ ?_ ?_
  · intro x y
    by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;>
      simp [edge, hx, hy, L.edge_symm, R.edge_symm]
  · intro x y h
    by_cases hx : x ∈ s <;> by_cases hy : y ∈ s
    · simpa [vertex, hx, hy] using L.vertex_ne hx hy h
    · simpa [vertex, hx, hy] using (hfit _ (hm hx hy h)).1
    · simpa [vertex, hx, hy] using ((hfit _ (hm hy hx h.symm)).1).symm
    · simpa [vertex, hx, hy] using
        (fun e => R.vertex_ne hx hy h (π.injective e) : π (R.vertex x) ≠ π (R.vertex y))
  · intro x y h
    by_cases hx : x ∈ s <;> by_cases hy : y ∈ s
    · simpa [vertex, edge, hx, hy] using L.vertex_edge hx hy h
    · simpa [vertex, edge, hx, hy] using left_diff hx hy h (vertex_mem_used L x)
    · simpa [vertex, edge, hx, hy] using right_diff hy hx h.symm (vertex_mem_used R x)
    · simpa [vertex, edge, hx, hy] using
        (fun e => R.vertex_edge hx hy h (π.injective e) : π (R.vertex x) ≠ π (R.edge x y))
  · intro x y z hxy hxz hyz
    by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;> by_cases hz : z ∈ s
    · simpa [edge, hx, hy, hz] using L.edge_ne hx hy hz hxy hxz hyz
    · simpa [edge, hx, hy, hz] using left_diff hx hz hxz (edge_mem_used L hy hxy)
    · simpa [edge, hx, hy, hz] using (left_diff hx hy hxy (edge_mem_used L hz hxz)).symm
    · have hne : cross (x,y) ≠ cross (x,z) :=
        fun h => hyz (congrArg Prod.snd (hinj (hm hx hy hxy) (hm hx hz hxz) h))
      simpa [edge, hx, hy, hz] using hne
    · have hne : cross (y,x) ≠ cross (z,x) :=
        fun h => hyz (congrArg Prod.fst (hinj (hm hy hx hxy.symm) (hm hz hx hxz.symm) h))
      simpa [edge, hx, hy, hz] using hne
    · simpa [edge, hx, hy, hz] using (right_diff hy hx hxy.symm (edge_mem_used R hz hxz)).symm
    · simpa [edge, hx, hy, hz] using right_diff hz hx hxz.symm (edge_mem_used R hy hxy)
    · simpa [edge, hx, hy, hz] using
        (fun e => R.edge_ne hx hy hz hxy hxz hyz (π.injective e) :
          π (R.edge x y) ≠ π (R.edge x z))

private theorem list_two {α : Type*} [DecidableEq α] (S : Finset α) (hpos : 0 < S.card)
    (hcard : S.card ≤ 2) : ∃ a ∈ S, ∃ b ∈ S, ∀ x ∈ S, x = a ∨ x = b := by
  by_cases h₁ : S.card = 1
  · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp h₁
    exact ⟨a, by simp, a, by simp, fun x hx => Or.inl (Finset.mem_singleton.mp hx)⟩
  · have h₂ : S.card = 2 := by omega
    obtain ⟨a,b,_,rfl⟩ := Finset.card_eq_two.mp h₂
    exact ⟨a, by simp, b, by simp, fun x hx => by simpa using hx⟩

/-- Glue total colorings in a common palette across zero, one, or two cut edges. -/
theorem glue [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Set V) (d : ℕ) (hd : 3 ≤ d) (hΔ : G.maxDegree ≤ d)
    (hcut : (cutEdges G s).card ≤ 2)
    (hleft : (G.induce s).TotalColorable (d+2))
    (hright : (G.induce sᶜ).TotalColorable (d+2)) : G.TotalColorable (d+2) := by
  classical
  let default : Fin (d+2) := ⟨0, by omega⟩
  obtain ⟨L⟩ := sideColors_exists G s default hleft
  obtain ⟨R⟩ := sideColors_exists G sᶜ default hright
  by_cases he : (crossPairs G s).card = 0
  · have hempty := Finset.card_eq_zero.mp he
    have no_mem (e : V × V) : e ∉ crossPairs G s := by rw [hempty]; simp
    exact assemble L R (Equiv.refl _) (fun _ => default)
      (fun e hm => (no_mem e hm).elim) (fun e hm => (no_mem e hm).elim)
  have hc := (crossPairs_card_le G s).trans hcut
  obtain ⟨a, ha, b, hb, hall⟩ := list_two (crossPairs G s) (by omega) hc
  have bounds {e : V × V} (he : e ∈ crossPairs G s) :
      (usedColors L e.1).card + 2 ≤ d+2 ∧ (usedColors R e.2).card + 2 ≤ d+2 := by
    obtain ⟨hx, hy, hxy⟩ := (mem_crossPairs G s e).mp he
    have hL := (usedColors_card_le L hy hxy).trans ((G.degree_le_maxDegree e.1).trans hΔ)
    have hR := (usedColors_card_le R (show e.1 ∉ sᶜ from fun h => h hx) hxy.symm).trans
      ((G.degree_le_maxDegree e.2).trans hΔ)
    exact ⟨by omega, by omega⟩
  obtain ⟨π, c₁, c₂, hne, hL₁, hL₂, hR₁, hR₂, hv₁, hv₂⟩ :=
    exists_palette (by omega : 5 ≤ d+2) (usedColors L a.1) (usedColors L b.1)
      (usedColors R a.2) (usedColors R b.2) (L.vertex a.1) (L.vertex b.1)
      (R.vertex a.2) (R.vertex b.2) (bounds ha).1 (bounds hb).1 (bounds ha).2 (bounds hb).2
      (vertex_mem_used R a.2) (vertex_mem_used R b.2)
  let cross (e : V × V) := if e = a then c₁ else c₂
  refine assemble L R π cross ?_ ?_
  · intro e hm
    by_cases hea : e = a
    · subst e
      simpa [cross] using And.intro hv₁.symm (And.intro hL₁ hR₁)
    · have heb := (hall e hm).resolve_left hea
      subst e
      simpa [cross, hea] using And.intro hv₂.symm (And.intro hL₂ hR₂)
  · intro e he' f hf' hef
    by_cases hea : e = a <;> by_cases hfa : f = a
    · exact hea.trans hfa.symm
    · exact (hne (by simpa [cross, hea, hfa] using hef)).elim
    · exact (hne.symm (by simpa [cross, hea, hfa] using hef)).elim
    · exact ((hall e he').resolve_left hea).trans ((hall f hf').resolve_left hfa).symm

end TotalColoringTwoCut

namespace TotalColoringTwoCut

open SimpleGraph

private def LowDegree : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree ≤ 4 → G.TotalColorable (G.maxDegree + 2)

private theorem totalColorable_mono {V : Type} (G : SimpleGraph V) {p q : ℕ}
    (hpq : p ≤ q) (h : G.TotalColorable p) : G.TotalColorable q := by
  obtain ⟨c, hv, he, hi⟩ := h
  let i := Fin.castLEEmb hpq
  exact ⟨fun a => i (c a), fun _ _ ha hcontra => hv _ _ ha (i.injective hcontra),
    fun _ _ hn ha hcontra => he _ _ hn ha (i.injective hcontra),
    fun _ _ ha hcontra => hi _ _ ha (i.injective hcontra)⟩

theorem from_large_cuts
    (cutSize : ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], Set V → ℕ)
    (glue : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (s : Set V),
      G.maxDegree ≤ 5 → cutSize G s ≤ 2 →
      (G.induce s).TotalColorable 7 → (G.induce sᶜ).TotalColorable 7 → G.TotalColorable 7)
    (low : LowDegree)
    (large : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], G.maxDegree = 5 →
        (∀ s : Set V, s.Nonempty → sᶜ.Nonempty → 3 ≤ cutSize G s) → G.TotalColorable 7) :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ 5 → G.TotalColorable 7 := by
  classical
  intro V fV eV G aG hG
  by_contra huncolorable
  let Bad (n : ℕ) : Prop :=
    ∃ (W : Type) (fW : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W)
      (aH : DecidableRel H.Adj),
      Nat.card W = n ∧ @SimpleGraph.maxDegree W H fW aH ≤ 5 ∧ ¬ H.TotalColorable 7
  have hBad : ∃ n, Bad n :=
    ⟨Nat.card V, V, fV, eV, G, aG, rfl, hG, huncolorable⟩
  let n := Nat.find hBad
  have hmin : Bad n := Nat.find_spec hBad
  obtain ⟨W, fW, eW, H, aH, hn, hH, hno⟩ := hmin
  let _ : Fintype W := fW
  let _ : DecidableEq W := eW
  let _ : DecidableRel H.Adj := aH
  have hH : H.maxDegree ≤ 5 := hH
  by_cases hlow : H.maxDegree ≤ 4
  · exact hno (totalColorable_mono H (by omega) (low H hlow))
  by_cases hcuts : ∀ s : Set W, s.Nonempty → sᶜ.Nonempty → 3 ≤ cutSize H s
  · exact hno (large H (by omega) hcuts)
  push Not at hcuts
  obtain ⟨s, hs, hsc, hcut⟩ := hcuts
  have hsmall (t : Set W) (ht : tᶜ.Nonempty) : (H.induce t).TotalColorable 7 := by
    by_contra htbad
    obtain ⟨w, hw⟩ := ht
    let _ : Fintype t := Fintype.ofFinite _
    let _ : DecidableEq t := Classical.decEq _
    let _ : DecidableRel (H.induce t).Adj := Classical.decRel _
    have hcard : Nat.card t < n := by
      rw [← hn]
      simpa only [Nat.card_eq_fintype_card] using
        (Fintype.card_subtype_lt (p := (· ∈ t)) (x := w) hw)
    have hdegree : (H.induce t).maxDegree ≤ 5 :=
      ((SimpleGraph.Embedding.induce t).toCopy.maxDegree_mono).trans hH
    have hbad' : Bad (Nat.card t) :=
      ⟨t, inferInstance, inferInstance, H.induce t, inferInstance, rfl, hdegree, htbad⟩
    exact Nat.find_min hBad hcard hbad'
  exact hno (glue H s hH (by omega) (hsmall s hsc) (hsmall sᶜ (by simpa using hs)))

end TotalColoringTwoCut

namespace OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H2_R2

open SimpleGraph

/-- The total coloring bound up to maximum degree four. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree ≤ 4 → G.TotalColorable (G.maxDegree + 2)

/-- At maximum degree five, it suffices to color graphs whose nontrivial cuts have at least three edges. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree = 5 →
    (∀ s : Set V, s.Nonempty → sᶜ.Nonempty → 3 ≤ (TotalColoringTwoCut.cutEdges G s).card) →
    G.TotalColorable 7

theorem main : H1 → H2 → OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1.H2 := by
  intro low large V _ _ G _ _ hG5
  by_cases hG4 : G.maxDegree ≤ 4
  · exact Nat.sInf_le (low G hG4)
  have cover := TotalColoringTwoCut.from_large_cuts
    (fun {_} _ J _ s => (TotalColoringTwoCut.cutEdges J s).card)
    (fun {_} _ _ J _ s hJ hs hleft hright =>
      TotalColoringTwoCut.glue J s 5 (by decide) hJ hs hleft hright)
    low large G hG5
  rw [show G.maxDegree = 5 by omega]
  exact Nat.sInf_le cover

end OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H2_R2
