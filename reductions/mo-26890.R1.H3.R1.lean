import OMAReductions.R_mo_26890_R1
import Mathlib

-- Haruko Okamura, 2-Reducible paths containing a specified edge in
-- (2k + 1)-edge-connected graphs, Ars Combinatoria 61 (2001), 211–220.
-- This reduction verifies the normalization in (3.1) for the specialization of Theorem 1.
-- The labelled edges keep parallel edges distinct while their endpoints change.

namespace OMA.R_mo_26890_R1_H3_R1

open SimpleGraph
open scoped Classical

private theorem cut_pair_mk {V : Type*} (X : Finset V) [DecidableEq V] (a b : V) :
    (((s(a,b)).out.1 ∈ X) ≠ ((s(a,b)).out.2 ∈ X)) ↔ ((a ∈ X) ≠ (b ∈ X)) := by
  have h : s((s(a,b)).out.1, (s(a,b)).out.2) = s(a,b) := Quot.out_eq _
  rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [ha, hb]
  · rw [ha, hb]
    exact ne_comm

/-- For a finite simple graph, edge connectivity is the minimum cardinality of a
vertex cut's crossing edges, expressed as a lower bound on all nontrivial cuts. -/
private theorem edgeConnected_iff_cut_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    G.IsEdgeConnected k ↔ ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ →
      k ≤ (G.edgeFinset.filter (fun e : Sym2 V => (e.out.1 ∈ X) ≠ (e.out.2 ∈ X))).card := by
  constructor
  · intro h X hX hproper
    obtain ⟨x, hx⟩ := hX
    obtain ⟨y, hy⟩ : ∃ y, y ∉ X := by
      by_contra! hall
      exact hproper (Finset.eq_univ_iff_forall.mpr hall)
    let cut := G.edgeFinset.filter (fun e : Sym2 V => (e.out.1 ∈ X) ≠ (e.out.2 ∈ X))
    change k ≤ cut.card
    by_contra! hcard
    have hsmall : (cut : Set (Sym2 V)).encard < k := by exact_mod_cast hcard
    have hr := h x y hsmall
    rw [reachable_eq_reflTransGen] at hr
    have hynow : y ∈ X := by
      clear hy
      induction hr with
      | refl => exact hx
      | @tail b c _ hadj ih =>
        by_contra hc
        obtain ⟨hedge, hnot⟩ := deleteEdges_adj.mp hadj
        apply hnot
        change s(b,c) ∈ cut
        exact Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hedge),
          (cut_pair_mk X b c).mpr (fun heq => hc (heq ▸ ih))⟩
    exact hy hynow
  · intro h x y D hD
    by_contra hxy
    let X : Finset V := Finset.univ.filter ((G.deleteEdges D).Reachable x)
    have hx : x ∈ X := by simp [X]
    have hy : y ∉ X := by simpa [X] using hxy
    have hproper : X ≠ Finset.univ := fun he => hy (he ▸ Finset.mem_univ _)
    let cut := G.edgeFinset.filter (fun e : Sym2 V => (e.out.1 ∈ X) ≠ (e.out.2 ∈ X))
    have hle : k ≤ cut.card := h X ⟨x, hx⟩ hproper
    have hsubset : (cut : Set (Sym2 V)) ⊆ D := by
      intro e
      refine e.inductionOn ?_
      intro a b he
      obtain ⟨hab, hcross⟩ := Finset.mem_filter.mp he
      have hab' := G.mem_edgeSet.mp (G.mem_edgeFinset.mp hab)
      have hcross' := (cut_pair_mk X a b).mp hcross
      by_contra heD
      have hr := (deleteEdges_adj.mpr ⟨hab', heD⟩).reachable
      apply hcross'
      apply propext
      simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ha => ha.trans hr, fun hb => hb.trans hr.symm⟩
    have hle' : (k : ℕ∞) ≤ (cut : Set (Sym2 V)).encard := by exact_mod_cast hle
    exact (hle'.trans (Set.encard_mono hsubset)).not_gt hD



private theorem simpleWalk_of_labelledTrail {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (q : List (Sym2 V × V)) (start : Sym2 V × V) (t : V)
    (hchain : (start :: q).IsChain (fun prev next => next.1 ∈ G.edgeFinset ∧
      (next.1.out = (prev.2, next.2) ∨ next.1.out = (next.2, prev.2))))
    (hfinish : (q.getLastD start).2 = t) :
    ∃ w : G.Walk start.2 t, w.edges = q.map Prod.fst := by
  induction q generalizing start with
  | nil =>
    simp only [List.getLastD_nil] at hfinish
    subst t
    exact ⟨.nil, rfl⟩
  | cons next rest ih =>
    obtain ⟨⟨hmem, hends⟩, htail⟩ := List.isChain_cons_cons.mp hchain
    have hedge : next.1 = s(start.2, next.2) := by
      rcases hends with h | h
      · simpa only [h] using next.1.out_eq.symm
      · simpa only [h, Sym2.eq_swap] using next.1.out_eq.symm
    have hadj : G.Adj start.2 next.2 := by
      simpa only [hedge, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using hmem
    obtain ⟨w, hw⟩ := ih next htail (by simpa only [List.getLastD_cons] using hfinish)
    exact ⟨.cons hadj w, by simp only [Walk.edges_cons, hw, List.map_cons, hedge]⟩


namespace OkamuraNormalization

section

variable {E V : Type*}

private theorem chain_start (p : E → V × V) (F : Finset E)
    (q : List (E × V)) (i i' : E) (s : V) :
    ((i,s) :: q).IsChain (fun r r' => r'.1 ∈ F ∧
      (p r'.1 = (r.2,r'.2) ∨ p r'.1 = (r'.2,r.2))) ↔
    ((i',s) :: q).IsChain (fun r r' => r'.1 ∈ F ∧
      (p r'.1 = (r.2,r'.2) ∨ p r'.1 = (r'.2,r.2))) := by
  cases q <;> simp [List.isChain_cons_cons]

private theorem end_start (q : List (E × V)) (i i' : E) (s : V) :
    (q.getLastD (i,s)).2 = (q.getLastD (i',s)).2 := by
  cases q with
  | nil => rfl
  | cons _ _ => simp only [List.getLastD_cons]

private theorem chain_label_mem {p : E → V × V} {F : Finset E}
    (q : List (E × V)) (start : E × V)
    (h : (start :: q).IsChain (fun r r' => r'.1 ∈ F ∧
      (p r'.1 = (r.2,r'.2) ∨ p r'.1 = (r'.2,r.2)))) :
    ∀ e ∈ q.map Prod.fst, e ∈ F := by
  induction q generalizing start with
  | nil => simp
  | cons entry tail ih =>
    obtain ⟨hfirst, htail⟩ := List.isChain_cons_cons.mp h
    intro e he
    rw [List.map_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact hfirst.1
    · exact ih entry htail e he

variable [DecidableEq E] [DecidableEq V]

set_option maxHeartbeats 500000 in
private theorem undo_split_walk (p : E → V × V) (F : Finset E)
    (e g : E) (a x b : V) (heg : e ≠ g) (he : e ∈ F) (hg : g ∈ F)
    (heP : p e = (a,x) ∨ p e = (x,a)) (hgP : p g = (x,b) ∨ p g = (b,x))
    (q : List (E × V)) (i : E) (s : V)
    (hN : (q.map Prod.fst).Nodup)
    (hQ : ((i,s) :: q).IsChain (fun r r' =>
      r'.1 ∈ (if a = b then (F.erase g).erase e else F.erase g) ∧
      (Function.update p e (a,b) r'.1 = (r.2,r'.2) ∨
        Function.update p e (a,b) r'.1 = (r'.2,r.2)))) :
    ∃ q' : List (E × V), (q'.map Prod.fst).Nodup ∧
      ((i,s) :: q').IsChain (fun r r' => r'.1 ∈ F ∧
        (p r'.1 = (r.2,r'.2) ∨ p r'.1 = (r'.2,r.2))) ∧
      (q'.getLastD (i,s)).2 = (q.getLastD (i,s)).2 ∧
      ∀ k : E, k ∈ q'.map Prod.fst ↔ k ∈ q.map Prod.fst ∨ (k = g ∧ e ∈ q.map Prod.fst) := by
  induction q generalizing i s with
  | nil => exact ⟨[], by simp⟩
  | cons head tail ih =>
    obtain ⟨l,z⟩ := head
    obtain ⟨⟨hl, hends⟩, htail⟩ := List.isChain_cons_cons.mp hQ
    obtain ⟨hlfresh, htailN⟩ := List.nodup_cons.mp hN
    obtain ⟨r, hrN, hr, hrend, hrMEM⟩ := ih l z htailN htail
    have keep (m : E) (hm : m ∈ (if a = b then (F.erase g).erase e else F.erase g)) :
        m ≠ g ∧ m ∈ F := by
      split at hm
      · exact Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)
      · exact Finset.mem_erase.mp hm
    obtain ⟨h_l_ne_g, h_l_F⟩ := keep l hl
    by_cases h_l_eq : l = e
    · subst l
      have h_e_r : e ∉ r.map Prod.fst := by simpa [hrMEM, heg] using hlfresh
      have h_g_r : g ∉ r.map Prod.fst := by
        rw [hrMEM, not_or]
        refine ⟨?_, fun h => hlfresh h.2⟩
        intro hh
        exact (keep g (chain_label_mem tail (e,z) htail g hh)).1 rfl
      simp only [Function.update_self, Prod.mk.injEq] at hends
      rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨(e,x) :: (g,b) :: r, ?_, ?_, ?_, ?_⟩
        · simpa [heg, h_e_r, h_g_r] using hrN
        · exact List.isChain_cons_cons.mpr ⟨⟨he, heP⟩,
            List.isChain_cons_cons.mpr ⟨⟨hg, hgP⟩, (chain_start p F r e g b).mp hr⟩⟩
        · simpa only [List.getLastD_cons, end_start r g e b] using hrend
        · intro k
          rw [List.map_cons, List.map_cons, List.mem_cons, List.mem_cons, hrMEM]
          aesop
      · refine ⟨(g,x) :: (e,a) :: r, ?_, ?_, ?_, ?_⟩
        · simpa [heg.symm, h_e_r, h_g_r] using hrN
        · exact List.isChain_cons_cons.mpr ⟨⟨hg, hgP.symm⟩,
            List.isChain_cons_cons.mpr ⟨⟨he, heP.symm⟩, hr⟩⟩
        · simpa only [List.getLastD_cons] using hrend
        · intro k
          simp only [List.map_cons, List.mem_cons, hrMEM]
          aesop
    · refine ⟨(l,z) :: r, ?_, ?_, ?_, ?_⟩
      · simpa [hrMEM, h_l_ne_g] using And.intro hlfresh hrN
      · simp only [Function.update_of_ne h_l_eq] at hends
        exact List.isChain_cons_cons.mpr ⟨⟨h_l_F, hends⟩, hr⟩
      · simpa only [List.getLastD_cons] using hrend
      · intro k
        simp only [List.map_cons, List.mem_cons, hrMEM, Ne.symm h_l_eq, false_or]
        tauto

private theorem undo_split_cut (p : E → V × V) (F : Finset E)
    (e g : E) (a x b : V) (hg : g ∈ F)
    (heP : p e = (a,x) ∨ p e = (x,a)) (hgP : p g = (x,b) ∨ p g = (b,x))
    (R R' : Finset E)
    (hR : ∀ i, i ∈ R' ↔ i ∈ R ∨ (i = g ∧ e ∈ R)) (hgR : g ∉ R) (X : Finset V) :
    (((if a = b then (F.erase g).erase e else F.erase g) \ R).filter (fun i =>
      ((Function.update p e (a,b) i).1 ∈ X) ≠ ((Function.update p e (a,b) i).2 ∈ X))).card ≤
    ((F \ R').filter (fun i => ((p i).1 ∈ X) ≠ ((p i).2 ∈ X))).card := by
  classical
  let crossing := fun i => ((p i).1 ∈ X) ≠ ((p i).2 ∈ X)
  let lift := fun i => if i = e ∧ ¬ crossing e then g else i
  have source {i : E} (hi : i ∈ (((if a = b then (F.erase g).erase e else F.erase g) \ R).filter
      (fun l => ((Function.update p e (a,b) l).1 ∈ X) ≠
        ((Function.update p e (a,b) l).2 ∈ X)))) :
      (i ≠ g ∧ i ∈ F) ∧ i ∉ R ∧
      ((Function.update p e (a,b) i).1 ∈ X) ≠ ((Function.update p e (a,b) i).2 ∈ X) := by
    obtain ⟨h, hc⟩ := Finset.mem_filter.mp hi
    obtain ⟨hF, hR⟩ := Finset.mem_sdiff.mp h
    refine ⟨Finset.mem_erase.mp ?_, hR, hc⟩
    split at hF
    · exact Finset.mem_of_mem_erase hF
    · exact hF
  refine Finset.card_le_card_of_injOn lift ?_ ?_
  · intro i hi
    obtain ⟨⟨hig, hiF⟩, hiR, hic⟩ := source (Finset.mem_coe.mp hi)
    by_cases h : i = e ∧ ¬ crossing e
    · obtain ⟨hie, hnc⟩ := h
      subst i
      have hgc : crossing g := by
        have hab : (a ∈ X) ≠ (b ∈ X) := by simpa using hic
        have hax : (a ∈ X) = (x ∈ X) := by
          rcases heP with hp | hp
          · simpa [crossing, hp] using hnc
          · exact (by simpa [crossing, hp] using hnc : (x ∈ X) = (a ∈ X)).symm
        rcases hgP with hp | hp
        · simpa [crossing, hp, ← hax] using hab
        · simpa [crossing, hp, ← hax] using hab.symm
      change (if e = e ∧ ¬ crossing e then g else e) ∈ _
      rw [if_pos (show e = e ∧ ¬ crossing e from ⟨rfl, hnc⟩)]
      apply Finset.mem_coe.mpr
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hg, by simp [hR, hgR, hiR]⟩, hgc⟩
    · have hc : crossing i := by
        by_cases hie : i = e
        · subst i
          simpa using h
        · simpa [crossing, Function.update_of_ne hie] using hic
      change (if i = e ∧ ¬ crossing e then g else i) ∈ _
      rw [if_neg h]
      apply Finset.mem_coe.mpr
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hiF, by simp [hR, hiR, hig]⟩, hc⟩
  · intro i hi l hl hEq
    have hig := (source (Finset.mem_coe.mp hi)).1.1
    have hlg := (source (Finset.mem_coe.mp hl)).1.1
    by_cases hie : i = e ∧ ¬ crossing e <;> by_cases hle : l = e ∧ ¬ crossing e
    · exact hie.1.trans hle.1.symm
    · exact (hlg (by simpa only [lift, if_pos hie, if_neg hle] using hEq.symm)).elim
    · exact (hig (by simpa only [lift, if_neg hie, if_pos hle] using hEq)).elim
    · simpa only [lift, if_neg hie, if_neg hle] using hEq

end

end OkamuraNormalization

open scoped Classical

open SimpleGraph

/-- The admissible lift used for (3.1) of Okamura's 2001 proof, with two protected edges. -/
def H1 : Prop :=
  ∀ (k n : ℕ), 5 ≤ k →
    ∀ (p : Sym2 (Fin n) → Fin n × Fin n) (F : Finset (Sym2 (Fin n))),
      (∀ i ∈ F, (p i).1 ≠ (p i).2) →
      (∀ X : Finset (Fin n), X.Nonempty → X ≠ Finset.univ →
        k ≤ (F.filter (fun i => ((p i).1 ∈ X) ≠ ((p i).2 ∈ X))).card) →
      ∀ (f₁ f₂ : Sym2 (Fin n)) (x : Fin n),
        k + 2 ≤ (F.filter (fun i => (p i).1 = x ∨ (p i).2 = x)).card →
        ∃ (e g : Sym2 (Fin n)) (a b : Fin n),
          e ∈ F ∧ g ∈ F ∧ e ≠ g ∧ e ≠ f₁ ∧ e ≠ f₂ ∧ g ≠ f₁ ∧ g ≠ f₂ ∧
          (p e = (a,x) ∨ p e = (x,a)) ∧ (p g = (x,b) ∨ p g = (b,x)) ∧
          ∀ X : Finset (Fin n), X.Nonempty → X ≠ Finset.univ →
            k ≤ ((if a = b then (F.erase g).erase e else F.erase g).filter (fun i =>
              ((Function.update p e (a,b) i).1 ∈ X) ≠
                ((Function.update p e (a,b) i).2 ∈ X))).card

/-- The bounded-degree case after (3.1), allowing parallel edges from lifting. -/
def H2 : Prop :=
  ∀ (j n : ℕ), 3 ≤ j → j % 2 = 1 →
    ∀ (p : Sym2 (Fin n) → Fin n × Fin n) (F : Finset (Sym2 (Fin n))),
      (∀ i ∈ F, (p i).1 ≠ (p i).2) →
      (∀ X : Finset (Fin n), X.Nonempty → X ≠ Finset.univ →
        j + 2 ≤ (F.filter (fun i => ((p i).1 ∈ X) ≠ ((p i).2 ∈ X))).card) →
      (∀ x : Fin n, (F.filter (fun i => (p i).1 = x ∨ (p i).2 = x)).card ≤ j + 3) →
      ∀ (s t u v : Fin n), s ≠ t → s ≠ u → s ≠ v → t ≠ u → t ≠ v → u ≠ v →
        ∀ (f₁ f₂ : Sym2 (Fin n)), f₁ ∈ F → f₂ ∈ F →
          (p f₁ = (u,v) ∨ p f₁ = (v,u)) → (p f₂ = (v,s) ∨ p f₂ = (s,v)) →
          ∃ q : List (Sym2 (Fin n) × Fin n), (q.map Prod.fst).Nodup ∧
            f₁ ∈ q.map Prod.fst ∧
            ((f₁,s) :: q).IsChain (fun r r' => r'.1 ∈ F ∧
              (p r'.1 = (r.2,r'.2) ∨ p r'.1 = (r'.2,r.2))) ∧
            (q.getLastD (f₁,s)).2 = t ∧
            ∀ X : Finset (Fin n), X.Nonempty → X ≠ Finset.univ →
              j ≤ ((F \ (q.map Prod.fst).toFinset).filter (fun i =>
                ((p i).1 ∈ X) ≠ ((p i).2 ∈ X))).card

section

set_option maxHeartbeats 750000 in
private theorem normalize_degree (split : H1) (bounded : H2)
    (j n : ℕ) (hj : 3 ≤ j) (ho : j % 2 = 1)
    (s t u v : Fin n) (hst : s ≠ t) (hsu : s ≠ u) (hsv : s ≠ v)
    (htu : t ≠ u) (htv : t ≠ v) (huv : u ≠ v) (f₁ f₂ : Sym2 (Fin n))
    (F : Finset (Sym2 (Fin n))) (p : Sym2 (Fin n) → Fin n × Fin n)
    (hloop : ∀ i ∈ F, (p i).1 ≠ (p i).2)
    (hc : ∀ X : Finset (Fin n), X.Nonempty → X ≠ Finset.univ →
      j + 2 ≤ (F.filter (fun i => ((p i).1 ∈ X) ≠ ((p i).2 ∈ X))).card)
    (hf₁ : f₁ ∈ F) (hf₂ : f₂ ∈ F)
    (hp₁ : p f₁ = (u,v) ∨ p f₁ = (v,u)) (hp₂ : p f₂ = (v,s) ∨ p f₂ = (s,v)) :
    ∃ q : List (Sym2 (Fin n) × Fin n), (q.map Prod.fst).Nodup ∧
      f₁ ∈ q.map Prod.fst ∧
      ((f₁,s) :: q).IsChain (fun r r' => r'.1 ∈ F ∧
        (p r'.1 = (r.2,r'.2) ∨ p r'.1 = (r'.2,r.2))) ∧
      (q.getLastD (f₁,s)).2 = t ∧
      ∀ X : Finset (Fin n), X.Nonempty → X ≠ Finset.univ →
        j ≤ ((F \ (q.map Prod.fst).toFinset).filter (fun i =>
          ((p i).1 ∈ X) ≠ ((p i).2 ∈ X))).card := by
  classical
  induction F using Finset.strongInductionOn generalizing p with
  | _ F ih =>
    by_cases hdeg : ∀ x : Fin n, (F.filter (fun i => (p i).1 = x ∨ (p i).2 = x)).card ≤ j + 3
    · exact bounded j n hj ho p F hloop hc hdeg s t u v hst hsu hsv htu htv huv
        f₁ f₂ hf₁ hf₂ hp₁ hp₂
    push Not at hdeg
    obtain ⟨x, hx⟩ := hdeg
    obtain ⟨e, g, a, b, he, hg, heg, he₁, he₂, hg₁, hg₂, heP, hgP, hc'⟩ :=
      split (j+2) n (by omega) p F hloop hc f₁ f₂ x (by omega)
    let F' := if a = b then (F.erase g).erase e else F.erase g
    let p' := Function.update p e (a,b)
    have sub' : F' ⊆ F.erase g := by
      dsimp [F']
      split
      · exact Finset.erase_subset _ _
      · exact fun _ h => h
    have hf' : F' ⊂ F := lt_of_le_of_lt sub' (Finset.erase_ssubset hg)
    have keep {f : Sym2 (Fin n)} (hf : f ∈ F) (hfe : f ≠ e) (hfg : f ≠ g) : f ∈ F' := by
      by_cases hab : a = b <;> simp [F', hab, hfe, hfg, hf]
    have hloop' : ∀ i ∈ F', (p' i).1 ≠ (p' i).2 := by
      intro i hi
      by_cases hie : i = e
      · subst i
        have hab : a ≠ b := by
          intro hab
          simp [F', hab] at hi
        simpa [p'] using hab
      · simpa [p', Function.update_of_ne hie] using hloop i (hf'.subset hi)
    obtain ⟨q, hqN, hq₁, hq, hqend, hqcut⟩ := ih F' hf' p' hloop' hc'
      (keep hf₁ he₁.symm hg₁.symm) (keep hf₂ he₂.symm hg₂.symm)
      (by simpa [p', Function.update_of_ne he₁.symm] using hp₁)
      (by simpa [p', Function.update_of_ne he₂.symm] using hp₂)
    obtain ⟨r, hrN, hr, hrend, hrmem⟩ :=
      OkamuraNormalization.undo_split_walk p F e g a x b heg he hg heP hgP q f₁ s hqN hq
    refine ⟨r, hrN, (hrmem _).mpr (Or.inl hq₁), hr, hrend.trans hqend, ?_⟩
    intro X hn hX
    have hgR : g ∉ (q.map Prod.fst).toFinset := by
      rw [List.mem_toFinset]
      intro hgq
      exact Finset.notMem_erase g _ (sub' (OkamuraNormalization.chain_label_mem q (f₁,s) hq g hgq))
    exact (hqcut X hn hX).trans (OkamuraNormalization.undo_split_cut p F e g a x b hg
      heP hgP _ _ (fun i => by simpa using hrmem i) hgR X)


end

/-- Okamura, Ars Combinatoria 61 (2001), Theorem 1, via the degree reduction (3.1). -/
theorem main : H1 → H2 → OMA.R_mo_26890_R1.H3 := by
  classical
  intro split bounded j hj ho n G hc s t u v hst hsu hsv htu htv huv hu hv
  have ends (x y : Fin n) : s(x,y).out = (x,y) ∨ s(x,y).out = (y,x) := by
    have h : s(s(x,y).out.1, s(x,y).out.2) = s(x,y) := Quot.out_eq _
    simpa [Prod.ext_iff] using (Sym2.eq_iff.mp h)
  have noLoops (e : Sym2 (Fin n)) (he : e ∈ G.edgeFinset) : e.out.1 ≠ e.out.2 := by
    have h : s(e.out.1,e.out.2) = e := Quot.out_eq _
    rw [← h] at he
    exact (G.mem_edgeSet.mp (G.mem_edgeFinset.mp he)).ne
  obtain ⟨q, hqN, hq₁, hq, hqend, hqcut⟩ := normalize_degree split bounded j n hj ho
    s t u v hst hsu hsv htu htv huv s(u,v) s(v,s) G.edgeFinset (fun e => e.out)
    noLoops ((edgeConnected_iff_cut_card G (j+2)).mp hc)
    (G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hu))
    (G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hv)) (ends u v) (ends v s)
  obtain ⟨w, hw⟩ := simpleWalk_of_labelledTrail G q (s(u,v),s) t hq hqend
  refine ⟨w, ?_, hw.symm ▸ hq₁, ?_⟩
  · rwa [Walk.isTrail_def, hw]
  · apply (edgeConnected_iff_cut_card _ j).mpr
    simpa only [edgeFinset_deleteEdges, hw] using hqcut


end OMA.R_mo_26890_R1_H3_R1
