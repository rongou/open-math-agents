import OMAStatements.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common

/-!
# Reduction to unions of three paths by cyclomatic rank

Pass from a graph and its three longest paths to the subgraph formed by
their union. Gallai's two-path theorem makes the union connected. Each
path stays longest because every path in the union maps back to a path
in the original graph with the same length. Any common vertex maps back
as well. The Gallai lemma below is adapted from DevinWatson's merged R1.

`H1` is the case of cyclomatic rank at most seven. Sarah Mark proves the
case of rank at most six and a restricted rank-seven case in
*The Intersection of Longest Paths in Graphs*, Theorems 3.1 and 4.7–4.8.
The unrestricted rank-seven case has a separately verified integer
certificate described in desk note 870849. Its full Lean proof remains
a hypothesis of this reduction.

`H2` is the remaining rank-at-least-eight case, with the entire graph
equal to the union of its three specified longest paths.
-/

namespace OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R3

open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
open Classical

private lemma append_isPath_of_disjoint_tail {V : Type} {G : SimpleGraph V} {a b c : V}
    (p : G.Walk a b) (hp : p.IsPath) (q : G.Walk b c) (hq : q.IsPath)
    (hinter : ∀ x ∈ p.support, x ∈ q.support → x = b) :
    (p.append q).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
  rw [List.nodup_append]
  refine ⟨hp.support_nodup, hq.support_nodup.tail, ?_⟩
  intro x hxp y hxq heq
  subst heq
  have hxq_mem : x ∈ q.support := List.mem_of_mem_tail hxq
  have hxb : x = b := hinter x hxp hxq_mem
  subst hxb
  have hnd := hq.support_nodup
  have hq_sup : q.support = x :: q.support.tail := by cases q <;> rfl
  rw [hq_sup, List.nodup_cons] at hnd
  exact hnd.1 hxq

private lemma two_longest_paths_inter {V : Type} [Fintype V] (G : SimpleGraph V) (hconn : G.Connected)
    {a₁ b₁ a₂ b₂ : V} (p₁ : G.Walk a₁ b₁) (p₂ : G.Walk a₂ b₂)
    (hp₁ : IsLongestPath p₁) (hp₂ : IsLongestPath p₂) :
    ∃ v, v ∈ p₁.support ∧ v ∈ p₂.support := by
  by_contra hdisj
  have hdisj' : ∀ x, x ∈ p₁.support → x ∉ p₂.support := fun x hx1 hx2 => hdisj ⟨x, hx1, hx2⟩
  have hex_k : ∃ k : ℕ, ∃ u ∈ p₁.support, ∃ v ∈ p₂.support,
      ∃ q : G.Walk u v, q.IsPath ∧ q.length = k := by
    obtain ⟨q₀⟩ := hconn a₁ a₂
    exact ⟨(q₀.toPath : G.Walk a₁ a₂).length, a₁, p₁.start_mem_support, a₂, p₂.start_mem_support,
      q₀.toPath, q₀.toPath.2, rfl⟩
  let k₀ := Nat.find hex_k
  obtain ⟨u, hu, v, hv, q, hq_path, hq_len⟩ := Nat.find_spec hex_k
  have hq_min1 : ∀ x ∈ q.support, x ∈ p₁.support → x = u := by
    intro x hxq hxp1
    by_contra hxu
    let q' := q.dropUntil x hxq
    have hq'_lt : q'.length < k₀ := by
      have hsum : (q.takeUntil x hxq).length + q'.length = k₀ := by
        have h := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec q hxq)
        rw [SimpleGraph.Walk.length_append, hq_len] at h
        exact h
      have hpos : 0 < (q.takeUntil x hxq).length := by
        by_contra h0
        have hlen0 : (q.takeUntil x hxq).length = 0 := by omega
        exact hxu (SimpleGraph.Walk.eq_of_length_eq_zero hlen0).symm
      omega
    exact Nat.find_min hex_k hq'_lt ⟨x, hxp1, v, hv, q', hq_path.dropUntil hxq, rfl⟩
  have hq_min2 : ∀ x ∈ q.support, x ∈ p₂.support → x = v := by
    intro x hxq hxp2
    by_contra hxv
    let q' := q.takeUntil x hxq
    have hq'_lt : q'.length < k₀ := by
      have hsum : q'.length + (q.dropUntil x hxq).length = k₀ := by
        have h := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec q hxq)
        rw [SimpleGraph.Walk.length_append, hq_len] at h
        exact h
      have hpos : 0 < (q.dropUntil x hxq).length := by
        by_contra h0
        have hlen0 : (q.dropUntil x hxq).length = 0 := by omega
        exact hxv (SimpleGraph.Walk.eq_of_length_eq_zero hlen0)
      omega
    exact Nat.find_min hex_k hq'_lt ⟨u, hu, x, hxp2, q', hq_path.takeUntil hxq, rfl⟩
  have huv_ne : u ≠ v := fun heq => hdisj' u hu (heq ▸ hv)
  have hq_pos : 1 ≤ q.length := by
    by_contra h0
    have hlen0 : q.length = 0 := by omega
    exact huv_ne (SimpleGraph.Walk.eq_of_length_eq_zero hlen0)
  have hsum1 : (p₁.takeUntil u hu).length + (p₁.dropUntil u hu).length = p₁.length := by
    rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec p₁ hu]
  have hsum2 : (p₂.takeUntil v hv).length + (p₂.dropUntil v hv).length = p₂.length := by
    rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec p₂ hv]
  obtain ⟨a₁', p₁', hp₁'_path, hp₁'_sub, hp₁'_len⟩ :
      ∃ (a₁' : V) (p₁' : G.Walk a₁' u),
        p₁'.IsPath ∧ p₁'.support ⊆ p₁.support ∧ p₁.length ≤ 2 * p₁'.length := by
    by_cases hle : (p₁.dropUntil u hu).length ≤ (p₁.takeUntil u hu).length
    · exact ⟨a₁, p₁.takeUntil u hu, hp₁.1.takeUntil hu,
        SimpleGraph.Walk.support_takeUntil_subset_support p₁ hu, by omega⟩
    · exact ⟨b₁, (p₁.dropUntil u hu).reverse, (hp₁.1.dropUntil hu).reverse,
        fun x hx => SimpleGraph.Walk.support_dropUntil_subset_support p₁ hu
          (by simpa [SimpleGraph.Walk.support_reverse] using hx),
        by simp [SimpleGraph.Walk.length_reverse]; omega⟩
  obtain ⟨b₂', p₂', hp₂'_path, hp₂'_sub, hp₂'_len⟩ :
      ∃ (b₂' : V) (p₂' : G.Walk v b₂'),
        p₂'.IsPath ∧ p₂'.support ⊆ p₂.support ∧ p₂.length ≤ 2 * p₂'.length := by
    by_cases hle : (p₂.dropUntil v hv).length ≤ (p₂.takeUntil v hv).length
    · exact ⟨a₂, (p₂.takeUntil v hv).reverse, (hp₂.1.takeUntil hv).reverse,
        fun x hx => SimpleGraph.Walk.support_takeUntil_subset_support p₂ hv
          (by simpa [SimpleGraph.Walk.support_reverse] using hx),
        by simp [SimpleGraph.Walk.length_reverse]; omega⟩
    · exact ⟨b₂, p₂.dropUntil v hv, hp₂.1.dropUntil hv,
        SimpleGraph.Walk.support_dropUntil_subset_support p₂ hv, by omega⟩
  have h1q : (p₁'.append q).IsPath :=
    append_isPath_of_disjoint_tail p₁' hp₁'_path q hq_path
      (fun x hxp hxq => hq_min1 x hxq (hp₁'_sub hxp))
  have h1q2 : ((p₁'.append q).append p₂').IsPath := by
    apply append_isPath_of_disjoint_tail (p₁'.append q) h1q p₂' hp₂'_path
    intro x hx1q hxp2
    have hxp2' : x ∈ p₂.support := hp₂'_sub hxp2
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hx1q with hxp1 | hxq
    · exact absurd hxp2' (hdisj' x (hp₁'_sub hxp1))
    · exact hq_min2 x hxq hxp2'
  have hle1 : ((p₁'.append q).append p₂').length ≤ p₁.length := hp₁.2 _ _ _ h1q2
  have hlen_eq : p₁.length = p₂.length :=
    le_antisymm (hp₂.2 _ _ _ hp₁.1) (hp₁.2 _ _ _ hp₂.1)
  simp only [SimpleGraph.Walk.length_append] at hle1
  omega


open SimpleGraph

private def restrictTo {V : Type} {G : SimpleGraph V} (K : G.Subgraph) {a b : V}
    (p : G.Walk a b) (h : p.toSubgraph ≤ K) :
    K.coe.Walk ⟨a, h.1 p.start_mem_verts_toSubgraph⟩ ⟨b, h.1 p.end_mem_verts_toSubgraph⟩ :=
  p.mapToSubgraph.map (Subgraph.inclusion h)

private lemma map_restrictTo {V : Type} {G : SimpleGraph V} (K : G.Subgraph) {a b : V}
    (p : G.Walk a b) (h : p.toSubgraph ≤ K) :
    (restrictTo K p h).map K.hom = p := by
  exact (Walk.map_map (Subgraph.inclusion h) K.hom p.mapToSubgraph).trans
    p.map_mapToSubgraph_hom

private lemma longest_restrictTo {V : Type} {G : SimpleGraph V} (K : G.Subgraph) {a b : V}
    (p : G.Walk a b) (h : p.toSubgraph ≤ K) (hp : IsLongestPath p) :
    IsLongestPath (restrictTo K p h) := by
  let q := restrictTo K p h
  have hm : q.map K.hom = p := map_restrictTo K p h
  constructor
  · exact (show (q.map K.hom).IsPath by rw [hm]; exact hp.1).of_map
  · intro c d r hr
    have hr' := hp.2 _ _ _ (hr.map (Subgraph.hom_injective (x := K)))
    have hr'' : (r.map K.hom).length ≤ (q.map K.hom).length :=
      hr'.trans_eq (congrArg Walk.length hm.symm)
    simpa only [Walk.length_map] using hr''

private lemma map_subgraph_injective {V W : Type} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hf : Function.Injective f) :
    Function.Injective (Subgraph.map f) := by
  intro A B h
  ext u v
  · have hm := congrArg Subgraph.verts h
    change u ∈ A.verts ↔ u ∈ B.verts
    constructor <;> intro hu
    · have h1 : f u ∈ (B.map f).verts := hm ▸ Set.mem_image_of_mem f hu
      obtain ⟨w, hw, he⟩ := h1
      exact hf he ▸ hw
    · have h1 : f u ∈ (A.map f).verts := hm.symm ▸ Set.mem_image_of_mem f hu
      obtain ⟨w, hw, he⟩ := h1
      exact hf he ▸ hw
  · have hm := congrArg Subgraph.Adj h
    constructor <;> intro huv
    · have h1 : (B.map f).Adj (f u) (f v) := by rw [← hm]; exact ⟨u, v, huv, rfl, rfl⟩
      obtain ⟨a, b, hab, hea, heb⟩ := h1
      exact hf hea ▸ hf heb ▸ hab
    · have h1 : (A.map f).Adj (f u) (f v) := by rw [hm]; exact ⟨u, v, huv, rfl, rfl⟩
      obtain ⟨a, b, hab, hea, heb⟩ := h1
      exact hf hea ▸ hf heb ▸ hab

private lemma mem_support_restrictTo {V : Type} {G : SimpleGraph V} (K : G.Subgraph) {a b : V}
    (p : G.Walk a b) (h : p.toSubgraph ≤ K) {v : K.verts}
    (hv : v ∈ (restrictTo K p h).support) : (v : V) ∈ p.support := by
  have hm : (v : V) ∈ ((restrictTo K p h).map K.hom).support := by
    simpa only [Walk.support_map] using
      (List.mem_map.mpr ⟨v, hv, rfl⟩ :
        (v : V) ∈ (restrictTo K p h).support.map K.hom)
  exact map_restrictTo K p h ▸ hm

/-- The low-rank class. The rank-seven case has an external exact certificate,
but this reduction does not assume a computer-evaluation axiom. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    G.edgeSet.ncard + 1 ≤ Fintype.card V + 7 →
    ∀ (a₁ b₁ a₂ b₂ a₃ b₃ : V) (p₁ : G.Walk a₁ b₁) (p₂ : G.Walk a₂ b₂) (p₃ : G.Walk a₃ b₃),
      IsLongestPath p₁ → IsLongestPath p₂ → IsLongestPath p₃ →
      ∃ v, v ∈ p₁.support ∧ v ∈ p₂.support ∧ v ∈ p₃.support

/-- The high-rank class in which the whole graph is the union of the three paths. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    Fintype.card V + 7 < G.edgeSet.ncard + 1 →
    ∀ (a₁ b₁ a₂ b₂ a₃ b₃ : V) (p₁ : G.Walk a₁ b₁) (p₂ : G.Walk a₂ b₂) (p₃ : G.Walk a₃ b₃),
      (⊤ : G.Subgraph) = (p₁.toSubgraph ⊔ p₂.toSubgraph) ⊔ p₃.toSubgraph →
      IsLongestPath p₁ → IsLongestPath p₂ → IsLongestPath p₃ →
      ∃ v, v ∈ p₁.support ∧ v ∈ p₂.support ∧ v ∈ p₃.support

theorem main : H1 → H2 → type_of% @OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common.main := by
  intro h1 h2 V _ G hG a₁ b₁ a₂ b₂ a₃ b₃ p₁ p₂ p₃ hp₁ hp₂ hp₃
  let K := (p₁.toSubgraph ⊔ p₂.toSubgraph) ⊔ p₃.toSubgraph
  let : Fintype K.verts := Fintype.ofFinite _
  have h₁ : p₁.toSubgraph ≤ K := le_trans le_sup_left le_sup_left
  have h₂ : p₂.toSubgraph ≤ K := le_trans le_sup_right le_sup_left
  have h₃ : p₃.toSubgraph ≤ K := le_sup_right
  let q₁ := restrictTo K p₁ h₁
  let q₂ := restrictTo K p₂ h₂
  let q₃ := restrictTo K p₃ h₃
  have hK : K.Connected := by
    obtain ⟨u, hu₁, hu₂⟩ := two_longest_paths_inter G hG p₁ p₂ hp₁ hp₂
    obtain ⟨v, hv₁, hv₃⟩ := two_longest_paths_inter G hG p₁ p₃ hp₁ hp₃
    have h12 : (p₁.toSubgraph ⊔ p₂.toSubgraph).Connected :=
      Subgraph.connected_sup p₁.toSubgraph_connected.preconnected p₂.toSubgraph_connected.preconnected
        ⟨u, p₁.mem_verts_toSubgraph.mpr hu₁, p₂.mem_verts_toSubgraph.mpr hu₂⟩
    exact Subgraph.connected_sup h12.preconnected p₃.toSubgraph_connected.preconnected
      ⟨v, Or.inl (p₁.mem_verts_toSubgraph.mpr hv₁), p₃.mem_verts_toSubgraph.mpr hv₃⟩
  have hq₁ : IsLongestPath q₁ := longest_restrictTo K p₁ h₁ hp₁
  have hq₂ : IsLongestPath q₂ := longest_restrictTo K p₂ h₂ hp₂
  have hq₃ : IsLongestPath q₃ := longest_restrictTo K p₃ h₃ hp₃
  have hinter : ∃ v, v ∈ q₁.support ∧ v ∈ q₂.support ∧ v ∈ q₃.support := by
    by_cases hsize : K.coe.edgeSet.ncard + 1 ≤ Fintype.card K.verts + 7
    · exact h1 _ K.coe hK.coe hsize _ _ _ _ _ _ q₁ q₂ q₃ hq₁ hq₂ hq₃
    · have hcover : (⊤ : K.coe.Subgraph) = (q₁.toSubgraph ⊔ q₂.toSubgraph) ⊔ q₃.toSubgraph := by
        apply map_subgraph_injective K.hom Subgraph.hom_injective
        rw [Subgraph.map_hom_top, Subgraph.map_sup, Subgraph.map_sup]
        simp only [← Walk.toSubgraph_map, q₁, q₂, q₃, map_restrictTo, K]
        rfl
      exact h2 _ K.coe hK.coe (lt_of_not_ge hsize) _ _ _ _ _ _ q₁ q₂ q₃ hcover hq₁ hq₂ hq₃
  obtain ⟨v, hv₁, hv₂, hv₃⟩ := hinter
  exact ⟨v, mem_support_restrictTo K p₁ h₁ hv₁, mem_support_restrictTo K p₂ h₂ hv₂,
    mem_support_restrictTo K p₃ h₃ hv₃⟩

end OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R3
