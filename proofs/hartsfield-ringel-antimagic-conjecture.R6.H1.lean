import OMAReductions.R_hartsfield_ringel_antimagic_conjecture_R6
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open SimpleGraph OMA.S_hartsfield_ringel_antimagic_conjecture

theorem OMA.solution : OMA.R_hartsfield_ringel_antimagic_conjecture_R6.H1 := by
  classical
  intro n G iAdj _ hK hStar
  obtain ⟨c, hc⟩ := hStar
  subst G
  clear iAdj
  let S := starGraph c
  let : DecidableRel S.Adj := Classical.decRel _
  let : DecidableEq (Fin n) := Classical.decEq _
  have hn : n ≠ 2 := by
    intro he
    subst n
    apply hK
    refine ⟨{ toEquiv := Equiv.refl _, map_rel_iff' := ?_ }⟩
    intro a b
    change (⊤ : SimpleGraph (Fin 2)).Adj a b ↔ (starGraph c).Adj a b
    simp only [top_adj, starGraph_adj]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [Fin.ext_iff]
  let q := Fintype.equivFin S.edgeSet
  let label (e : Sym2 (Fin n)) : ℕ := if he : e ∈ S.edgeSet then (q ⟨e, he⟩).val + 1 else 0
  have hl (e) (he : e ∈ S.edgeSet) : label e = (q ⟨e, he⟩).val + 1 := dif_pos he
  have hcard : Fintype.card S.edgeSet = S.edgeFinset.card := S.card_edgeSet
  have hb : Set.BijOn label S.edgeSet (Set.Icc 1 S.edgeFinset.card) := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      rw [hl e he, Set.mem_Icc, ← hcard]
      exact ⟨Nat.succ_pos _, Nat.succ_le_of_lt (q ⟨e, he⟩).isLt⟩
    · intro e he f hf h
      rw [hl e he, hl f hf] at h
      have hq : q ⟨e, he⟩ = q ⟨f, hf⟩ := Fin.ext (by omega)
      exact congrArg Subtype.val (q.injective hq)
    · intro k hk
      have hk' : 1 ≤ k ∧ k ≤ Fintype.card S.edgeSet := by simpa [hcard] using hk
      let i : Fin (Fintype.card S.edgeSet) := ⟨k - 1, by omega⟩
      let e := q.symm i
      refine ⟨e.val, e.property, ?_⟩
      rw [hl e.val e.property, q.apply_symm_apply]
      change k - 1 + 1 = k
      omega
  have hcenter (e : Sym2 (Fin n)) (he : e ∈ S.edgeSet) : c ∈ e := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      change S.Adj a b at he
      exact Sym2.mem_iff.mpr ((starGraph_adj.mp he).2.imp Eq.symm Eq.symm)
  have he (v : Fin n) (hv : v ≠ c) : s(c, v) ∈ S.edgeSet :=
    starGraph_center_adj (Ne.symm hv)
  have hi (v : Fin n) (hv : v ≠ c) : S.incidenceFinset v = {s(c, v)} := by
    ext e
    rw [mem_incidenceFinset, Finset.mem_singleton]
    change (e ∈ S.edgeSet ∧ v ∈ e) ↔ e = s(c, v)
    exact ⟨fun h => (Sym2.mem_and_mem_iff (Ne.symm hv)).mp ⟨hcenter e h.1, h.2⟩,
      fun h => h ▸ ⟨he v hv, Sym2.mem_mk_right _ _⟩⟩
  have center_lt (v : Fin n) (hv : v ≠ c) :
      label s(c, v) < ∑ e ∈ S.incidenceFinset c, label e := by
    have hw : ∃ w : Fin n, w ≠ c ∧ w ≠ v := by
      by_contra! h
      have hs : (Finset.univ : Finset (Fin n)) ⊆ {c, v} := by
        intro w _
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact or_iff_not_imp_left.mpr (h w)
      have hle := Finset.card_le_card hs
      simp [Ne.symm hv] at hle
      omega
    obtain ⟨w, hwc, hwv⟩ := hw
    have hmem (x : Fin n) (hx : x ≠ c) : s(c, x) ∈ S.incidenceFinset c := by
      exact (mem_incidenceFinset S c _).2 ⟨he x hx, Sym2.mem_mk_left _ _⟩
    have hne : s(c, w) ≠ s(c, v) := by
      intro hh
      have hm : w ∈ s(c, v) := hh ▸ Sym2.mem_mk_right c w
      exact hwv ((Sym2.mem_iff.mp hm).resolve_left hwc)
    refine Finset.single_lt_sum hne (hmem v hv) (hmem w hwc) ?_ (fun _ _ _ => Nat.zero_le _)
    rw [hl _ (he w hwc)]
    exact Nat.succ_pos _
  refine ⟨label, hb, ?_⟩
  intro u v huv
  by_cases hu : u = c
  · subst u
    rw [hi v (Ne.symm huv), Finset.sum_singleton]
    exact (center_lt v (Ne.symm huv)).ne.symm
  by_cases hv : v = c
  · subst v
    rw [hi u hu, Finset.sum_singleton]
    exact (center_lt u hu).ne
  rw [hi u hu, hi v hv, Finset.sum_singleton, Finset.sum_singleton]
  intro hlEq
  have hEq := hb.injOn (he u hu) (he v hv) hlEq
  have hm : u ∈ s(c, v) := hEq ▸ Sym2.mem_mk_right c u
  exact huv ((Sym2.mem_iff.mp hm).resolve_left hu)
