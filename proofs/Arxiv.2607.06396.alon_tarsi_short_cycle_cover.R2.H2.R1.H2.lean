import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1
import Mathlib

/-!
# Proof of `Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R2.H2.R1.H2`: Incidence-Cycle Correspondence

Proves that every cycle `c` in the incidence/subdivision bipartite graph `B` on `V ⊕ ↥G.edgeFinset`
contracts to a cycle `d` in `G` with `2 * d.length = c.length` such that every edge vertex
`Sum.inr e` on `c.walk.support` satisfies `(e : Sym2 V) ∈ d.edges`.

Proof outline:
1. Rotate `c.walk` by one step if its basepoint is an edge vertex `Sum.inr e₀`, producing a cycle
   `w` in `B` based at a graph vertex `Sum.inl v₀` with the same length and vertex support.
2. By strong induction on length, contract any trail `p : B.Walk (Sum.inl u) (Sum.inl v)` two steps
   at a time (`Sum.inl u → Sum.inr e → Sum.inl w`) into a walk `d : G.Walk u v` and list `es` of
   edge vertices such that `2 * d.length = p.length`, `d.support.tail.map Sum.inl` and
   `es.map Sum.inr` are sublists of `p.support.tail`, `d.edges = es.map Subtype.val`, and every
   `Sum.inr e ∈ p.support` belongs to `es`.
3. Applying this contraction to `w` immediately transfers `w.support.tail.Nodup` to both
   `d.edges.Nodup` and `d.support.tail.Nodup`, yielding `d.IsCycle` and closing `H2`.
-/

namespace OMA_IncidenceCycle

open SimpleGraph Finset

private lemma sym2_eq_mk_of_mem_of_ne {V : Type*} {e : Sym2 V} {u v : V}
    (hu : u ∈ e) (hv : v ∈ e) (huv : u ≠ v) : e = s(u, v) := by
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hu
  rw [Sym2.mem_iff] at hv
  rcases hv with rfl | rfl
  · exact absurd rfl huv
  · rfl

/-- Rotating a cycle `cons h1 q : B.Walk a a` by one step yields a cycle `q.concat h1 : B.Walk b b`
with the same length and vertex support. -/
private lemma rotate_one_step {U : Type} {B : SimpleGraph U} {a b : U}
    (h1 : B.Adj a b) (q : B.Walk b a) (hc : (Walk.cons h1 q).IsCycle) :
    (q.concat h1).IsCycle ∧
      (q.concat h1).length = (Walk.cons h1 q).length ∧
      (∀ x, x ∈ (Walk.cons h1 q).support ↔ x ∈ (q.concat h1).support) := by
  have hlen : (q.concat h1).length = (Walk.cons h1 q).length := by
    rw [Walk.length_concat, Walk.length_cons]
  have htrail_orig : (Walk.cons h1 q).edges.Nodup := hc.isTrail.edges_nodup
  rw [Walk.edges_cons, List.nodup_cons] at htrail_orig
  have htrail_new : (q.concat h1).IsTrail := by
    rw [Walk.isTrail_def, Walk.edges_concat, List.concat_eq_append, List.nodup_append]
    refine ⟨htrail_orig.2, List.nodup_singleton _, ?_⟩
    intro e1 he1 e2 he2 heq
    rw [List.mem_singleton] at he2
    subst he2; subst heq
    exact htrail_orig.1 he1
  have hne_nil : q.concat h1 ≠ Walk.nil := by
    intro hnil
    have := congrArg Walk.length hnil
    rw [Walk.length_concat, Walk.length_nil] at this
    omega
  have hsup_orig : (Walk.cons h1 q).support.tail.Nodup := hc.support_nodup
  rw [Walk.support_cons, List.tail_cons] at hsup_orig
  have hq_sup : q.support = b :: q.support.tail := (Walk.cons_tail_support q).symm
  have hq_nodup : b ∉ q.support.tail ∧ q.support.tail.Nodup := by
    rw [hq_sup, List.nodup_cons] at hsup_orig
    exact hsup_orig
  have hsup_new : (q.concat h1).support.tail.Nodup := by
    rw [Walk.support_concat, hq_sup, List.cons_append, List.tail_cons, List.nodup_append]
    refine ⟨hq_nodup.2, List.nodup_singleton _, ?_⟩
    intro x1 hx1 x2 hx2 hxeq
    rw [List.mem_singleton] at hx2
    subst hx2; subst hxeq
    exact hq_nodup.1 hx1
  have hcycle_new : (q.concat h1).IsCycle := by
    rw [Walk.isCycle_def]
    exact ⟨htrail_new, hne_nil, hsup_new⟩
  have hmem : ∀ x, x ∈ (Walk.cons h1 q).support ↔ x ∈ (q.concat h1).support := by
    intro x
    rw [Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append, List.mem_singleton]
    constructor
    · rintro (rfl | hx)
      · exact Or.inl q.end_mem_support
      · exact Or.inl hx
    · rintro (hx | rfl)
      · exact Or.inr hx
      · exact Or.inr q.start_mem_support
  exact ⟨hcycle_new, hlen, hmem⟩

/-- Contraction of any bipartite trail `p : B.Walk (Sum.inl u) (Sum.inl v)` into a walk in `G`. -/
private lemma contract_trail {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : SimpleGraph (V ⊕ ↥G.edgeFinset))
    (hB : ∀ x y, B.Adj x y ↔ match x, y with
      | .inl v, .inr e | .inr e, .inl v => v ∈ (e : Sym2 V)
      | _, _ => False) :
    ∀ (n : ℕ) {u v : V} (p : B.Walk (Sum.inl u) (Sum.inl v)),
      p.length = n → p.IsTrail →
      ∃ (d : G.Walk u v) (es : List ↥G.edgeFinset),
        2 * d.length = p.length ∧
        (d.support.tail.map Sum.inl).Sublist p.support.tail ∧
        (es.map Sum.inr).Sublist p.support.tail ∧
        d.edges = es.map Subtype.val ∧
        (∀ e : ↥G.edgeFinset, Sum.inr e ∈ p.support → e ∈ es) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u v p hlen hp
    cases p with
    | nil =>
      refine ⟨Walk.nil, [], rfl, List.Sublist.slnil, List.Sublist.slnil, rfl, ?_⟩
      intro e he
      simp at he
    | @cons _ y _ h1 q =>
      cases y with
      | inl w => exact ((hB _ _).mp h1).elim
      | inr e =>
        have hu : u ∈ (e : Sym2 V) := (hB _ _).mp h1
        cases q with
        | @cons _ z _ h2 r =>
          cases z with
          | inr e' => exact ((hB _ _).mp h2).elim
          | inl w =>
            have hw : w ∈ (e : Sym2 V) := (hB _ _).mp h2
            have hp_nd : (Walk.cons h1 (Walk.cons h2 r)).edges.Nodup := hp.edges_nodup
            simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons, not_or] at hp_nd
            have huw : u ≠ w := by
              intro hEq
              subst hEq
              exact hp_nd.1.1 Sym2.eq_swap
            have he_eq : (e : Sym2 V) = s(u, w) := sym2_eq_mk_of_mem_of_ne hu hw huw
            have hadj : G.Adj u w := by
              have hmem : (e : Sym2 V) ∈ G.edgeFinset := e.property
              rw [he_eq, mem_edgeFinset] at hmem
              exact hmem
            have hr_trail : r.IsTrail := by rw [Walk.isTrail_def]; exact hp_nd.2.2
            have hr_lt : r.length < n := by
              simp only [Walk.length_cons] at hlen
              omega
            obtain ⟨d', es', hdlen, hdsup, hesub, hedges, hcov⟩ :=
              ih r.length hr_lt r rfl hr_trail
            refine ⟨Walk.cons hadj d', e :: es', ?_, ?_, ?_, ?_, ?_⟩
            · simp only [Walk.length_cons]
              omega
            · rw [Walk.support_cons, List.tail_cons, ← Walk.cons_tail_support d', List.map_cons,
                Walk.support_cons, List.tail_cons, Walk.support_cons, ← Walk.cons_tail_support r]
              exact List.Sublist.cons (Sum.inr e) (List.Sublist.cons_cons (Sum.inl w) hdsup)
            · rw [List.map_cons, Walk.support_cons, List.tail_cons, Walk.support_cons,
                ← Walk.cons_tail_support r]
              exact List.Sublist.cons_cons (Sum.inr e) (List.Sublist.cons (Sum.inl w) hesub)
            · rw [Walk.edges_cons, List.map_cons, he_eq, hedges]
            · intro e0 he0
              simp only [Walk.support_cons, List.mem_cons] at he0
              rcases he0 with h0 | h0 | h0
              · exact absurd h0 Sum.inr_ne_inl
              · exact List.mem_cons.mpr (Or.inl (Sum.inr.inj h0))
              · exact List.mem_cons.mpr (Or.inr (hcov e0 h0))

lemma main_H2 : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1.H2 := by
  intro V _ _ G _ B hB c
  have hrot : ∃ (v₀ : V) (w : B.Walk (Sum.inl v₀) (Sum.inl v₀)),
      w.IsCycle ∧ w.length = c.length ∧ (∀ x, x ∈ c.walk.support ↔ x ∈ w.support) := by
    rcases c with ⟨u, w0, hw0⟩
    cases u with
    | inl v₀ => exact ⟨v₀, w0, hw0, rfl, fun _ => Iff.rfl⟩
    | inr e₀ =>
      cases w0 with
      | nil => exact absurd rfl hw0.ne_nil
      | @cons _ y _ h1 q =>
        cases y with
        | inr e' => exact ((hB _ _).mp h1).elim
        | inl v₀ =>
          obtain ⟨hc', hlen', hmem'⟩ := rotate_one_step h1 q hw0
          exact ⟨v₀, q.concat h1, hc', hlen', hmem'⟩
  obtain ⟨v₀, w, hw, hwlen, hwmem⟩ := hrot
  obtain ⟨d, es, hdlen, hdsup, hesub, hedges, hcov⟩ :=
    contract_trail G B hB w.length w rfl hw.isTrail
  have hd_trail : d.IsTrail := by
    rw [Walk.isTrail_def, hedges]
    have hes_nodup_inr : (es.map Sum.inr).Nodup := hw.support_nodup.sublist hesub
    have hes_nodup : es.Nodup := List.Nodup.of_map Sum.inr hes_nodup_inr
    exact hes_nodup.map Subtype.val_injective
  have hd_ne_nil : d ≠ Walk.nil := by
    intro hnil
    rw [hnil, Walk.length_nil] at hdlen
    have := hw.three_le_length
    omega
  have hd_sup_nodup : d.support.tail.Nodup :=
    List.Nodup.of_map Sum.inl (hw.support_nodup.sublist hdsup)
  have hd_cycle : d.IsCycle := by
    rw [Walk.isCycle_def]
    exact ⟨hd_trail, hd_ne_nil, hd_sup_nodup⟩
  refine ⟨⟨v₀, d, hd_cycle⟩, ?_, ?_⟩
  · change 2 * d.length = c.length
    omega
  · intro e he
    change (e : Sym2 V) ∈ d.edges
    rw [hedges]
    exact List.mem_map_of_mem (hcov e ((hwmem (Sum.inr e)).mp he))

end OMA_IncidenceCycle

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1.H2 :=
  OMA_IncidenceCycle.main_H2
