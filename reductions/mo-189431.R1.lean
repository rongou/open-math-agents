import OMAStatements.S_mo_189431

/-!
# Coarse graining with disjoint branch sets

A nearest-neighbor path of occupied coarse sites lifts through a minor model
to a simple open path. The model is local to the box whose path is sought.
-/

namespace OMA.R_mo_189431_R1

open OMA.S_mo_189431 MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- Coarse graining above the bond threshold, with independent-site domination
and pairwise disjoint connected branch sets inside the fine box. -/
def H1 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ p : Set.Icc (0 : ℝ) 1, Supercritical d p →
    ∀ q : Set.Icc (0 : ℝ) 1, q.val < 1 →
    ∃ L : ℕ, 0 < L ∧ ∀ n ≥ L, ∃ good : Configuration d → Vertex d → Bool,
      (∀ ω, let occupied : Set (Vertex d) :=
          {x | (∀ i, 0 ≤ x i ∧ x i ≤ (↑(n / L) : ℤ)) ∧ good ω x = true}
        ∃ parts : occupied → Set (Vertex d),
          (∀ x v, v ∈ parts x → ∀ i, 0 ≤ v i ∧ v i ≤ (n : ℤ)) ∧
          (∀ x, ((SimpleGraph.fromRel (OpenAdjacent ω)).induce (parts x)).Connected) ∧
          Pairwise (fun x y => Disjoint (parts x) (parts y)) ∧
          ∀ ⦃x y⦄, (SimpleGraph.fromRel (OpenAdjacent (fun _ => true))).Adj x.val y.val →
            ∃ a ∈ parts x, ∃ b ∈ parts y, (SimpleGraph.fromRel (OpenAdjacent ω)).Adj a b) ∧
      ∀ A : Set (Vertex d → Bool), MeasurableSet A →
        (∀ ⦃η ζ⦄, η ≤ ζ → η ∈ A → ζ ∈ A) →
          Measure.infinitePi (fun _ : Vertex d => bernoulliMeasure true false q) A ≤
            law d p (good ⁻¹' A)

/-- In sufficiently dense independent site percolation, there is a
volume-order simple path with probability tending to one. -/
def H2 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ q : Set.Icc (0 : ℝ) 1, q.val < 1 ∧
    ∃ b : ℝ, 0 < b ∧
      Tendsto (fun m : ℕ =>
        Measure.infinitePi (fun _ : Vertex d => bernoulliMeasure true false q)
          {η | ∃ u v : Vertex d,
            ∃ w : (SimpleGraph.fromRel (OpenAdjacent (fun _ => true))).Walk u v,
              w.IsPath ∧ b * (m : ℝ)^d ≤ (w.length : ℝ) ∧
              ∀ x ∈ w.support, (∀ i, 0 ≤ x i ∧ x i ≤ (m : ℤ)) ∧ η x = true}) atTop (𝓝 1)

theorem lift_walk {V W : Type} {G : SimpleGraph V} {K : SimpleGraph W}
    (parts : W → Set V) (connected : ∀ x, (G.induce (parts x)).Connected)
    (disjoint : Pairwise (fun x y => Disjoint (parts x) (parts y)))
    (edge : ∀ ⦃x y⦄, K.Adj x y → ∃ a ∈ parts x, ∃ b ∈ parts y, G.Adj a b)
    {x y : W} (w : K.Walk x y) (hw : w.IsPath) (a : V) (ha : a ∈ parts x) :
    ∃ z ∈ parts y, ∃ P : G.Walk a z, P.IsPath ∧ w.length ≤ P.length ∧
      ∀ v ∈ P.support, ∃ u ∈ w.support, v ∈ parts u := by
  induction w generalizing a with
  | nil =>
      refine ⟨a, ha, .nil, .nil, le_rfl, ?_⟩
      simpa using ha
  | @cons x y z h w ih =>
      obtain ⟨b, hb, c, hc, hbc⟩ := edge h
      obtain ⟨t, ht, Q, hQ, hlen, hcover⟩ := ih hw.of_cons c hc
      obtain ⟨p, hp⟩ := (connected x).exists_isPath ⟨a, ha⟩ ⟨b, hb⟩
      let P : G.Walk a b := p.map (SimpleGraph.Embedding.induce (parts x)).toHom
      have hpP : P.IsPath := hp.map Subtype.val_injective
      have hmem : ∀ v ∈ P.support, v ∈ parts x := by
        intro v hv
        change v ∈ (p.map (SimpleGraph.Embedding.induce (parts x)).toHom).support at hv
        rw [SimpleGraph.Walk.support_map] at hv
        obtain ⟨v', _, rfl⟩ := List.mem_map.mp hv
        exact v'.property
      have apart : ∀ u ∈ P.support, ∀ v ∈ Q.support, u ≠ v := by
        intro u hu v hv rfl
        obtain ⟨k, hk, hvk⟩ := hcover u hv
        have hx : x ∉ w.support := (SimpleGraph.Walk.cons_isPath_iff h w).1 hw |>.2
        have hxk : x ≠ k := fun he => hx (he ▸ hk)
        exact Set.disjoint_left.1 (disjoint hxk) (hmem u hu) hvk
      refine ⟨t, ht, P.append (.cons hbc Q), ?_, ?_, ?_⟩
      · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append,
          SimpleGraph.Walk.support_cons, List.tail_cons]
        exact hpP.support_nodup.append hQ.support_nodup (List.disjoint_iff_ne.2 apart)
      · simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]
        omega
      · intro v hv
        rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons,
          List.mem_append] at hv
        rw [SimpleGraph.Walk.support_cons]
        rcases hv with hv | hv
        · exact ⟨x, by simp, hmem v hv⟩
        · obtain ⟨k, hk, hvk⟩ := hcover v hv
          exact ⟨k, List.mem_cons_of_mem _ hk, hvk⟩

private theorem lift_site_path {d m n : ℕ} {ω : Configuration d} {η : Vertex d → Bool}
    {a b : ℝ}
    (hminor : let occupied : Set (Vertex d) :=
          {x | (∀ i, 0 ≤ x i ∧ x i ≤ (m : ℤ)) ∧ η x = true}
      ∃ parts : occupied → Set (Vertex d),
        (∀ x v, v ∈ parts x → ∀ i, 0 ≤ v i ∧ v i ≤ (n : ℤ)) ∧
        (∀ x, ((SimpleGraph.fromRel (OpenAdjacent ω)).induce (parts x)).Connected) ∧
        Pairwise (fun x y => Disjoint (parts x) (parts y)) ∧
        ∀ ⦃x y⦄, (SimpleGraph.fromRel (OpenAdjacent (fun _ => true))).Adj x.val y.val →
          ∃ a ∈ parts x, ∃ b ∈ parts y, (SimpleGraph.fromRel (OpenAdjacent ω)).Adj a b)
    (hsite : ∃ u v : Vertex d,
      ∃ w : (SimpleGraph.fromRel (OpenAdjacent (fun _ => true))).Walk u v,
        w.IsPath ∧ b * (m : ℝ)^d ≤ (w.length : ℝ) ∧
        ∀ x ∈ w.support, (∀ i, 0 ≤ x i ∧ x i ≤ (m : ℤ)) ∧ η x = true)
    (hscale : a * (n : ℝ)^d ≤ b * (m : ℝ)^d) : HasLongPath ω n a := by
  obtain ⟨parts, hbox, hconn, hd, he⟩ := hminor
  obtain ⟨u, v, w, hw, hlength, hocc⟩ := hsite
  let occupied : Set (Vertex d) := {x | (∀ i, 0 ≤ x i ∧ x i ≤ (m : ℤ)) ∧ η x = true}
  have hs : ∀ x ∈ w.support, x ∈ occupied := hocc
  let W := w.induce occupied hs
  have hW : W.IsPath := by
    apply SimpleGraph.Walk.IsPath.of_map (f := (SimpleGraph.Embedding.induce occupied).toHom)
    simpa [W] using hw
  obtain ⟨start, hstart⟩ := (hconn ⟨u, hs u w.start_mem_support⟩).nonempty
  obtain ⟨last, _, P, hP, hlen, hcover⟩ :=
    lift_walk parts hconn hd he W hW start hstart
  have hWlen : W.length = w.length := by
    rw [← SimpleGraph.Walk.length_map (f := (SimpleGraph.Embedding.induce occupied).toHom)]
    simp [W]
  have hl : w.length ≤ P.length := hWlen ▸ hlen
  refine ⟨P.length, fun i => P.getVert i.val, hscale.trans (hlength.trans (by exact_mod_cast hl)),
    ?_, ?_, ?_⟩
  · intro i j hij
    exact Fin.ext (hP.getVert_injOn (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) hij)
  · intro j i
    obtain ⟨x, _, hx⟩ := hcover _ (P.getVert_mem_support j.val)
    exact hbox x _ hx i
  · intro j
    rcases (P.adj_getVert_succ j.isLt).2 with h | ⟨i, hi⟩
    · exact h
    · exact ⟨i, hi.symm⟩

private theorem measurable_site_path {d m : ℕ} {b : ℝ} :
    MeasurableSet {η : Vertex d → Bool | ∃ u v : Vertex d,
      ∃ w : (SimpleGraph.fromRel (OpenAdjacent (fun _ => true))).Walk u v,
        w.IsPath ∧ b * (m : ℝ)^d ≤ (w.length : ℝ) ∧
        ∀ x ∈ w.support, (∀ i, 0 ≤ x i ∧ x i ≤ (m : ℤ)) ∧ η x = true} := by
  classical
  have (u v : Vertex d) : Countable ((SimpleGraph.fromRel (OpenAdjacent (fun _ => true))).Walk u v) :=
    SimpleGraph.Walk.support_injective.countable
  simp only [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun v =>
    MeasurableSet.iUnion fun w => ?_
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter ?_))
  refine MeasurableSet.iInter fun x => ?_
  by_cases h : x ∈ w.support
  · simp only [h]
    refine MeasurableSet.iInter fun _ => ?_
    have heval : Measurable (fun η : Vertex d → Bool => η x) := measurable_pi_apply x
    refine (MeasurableSet.iInter fun i => (MeasurableSet.const _).inter
      (MeasurableSet.const _)).inter (heval (measurableSet_singleton true))
  · simp [h]

theorem main : H1 → H2 → type_of% @OMA.S_mo_189431.main := by
  intro coarse dense d hd p hp
  obtain ⟨q, hq, b, hb, hlim⟩ := dense d hd
  obtain ⟨L, hL, hcoarse⟩ := coarse d hd p hp q hq
  let M : ℝ := 2 * (L : ℝ)
  let a := b / M^d
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨a, div_pos hb (pow_pos hM d), ?_⟩
  have hreindex := hlim.comp (Nat.tendsto_div_const_atTop hL.ne')
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hreindex tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop L] with n hn
    obtain ⟨good, hminor, hdom⟩ := hcoarse n hn
    let A := {η : Vertex d → Bool | ∃ u v : Vertex d,
      ∃ w : (SimpleGraph.fromRel (OpenAdjacent (fun _ => true))).Walk u v,
        w.IsPath ∧ b * ((n / L : ℕ) : ℝ)^d ≤ (w.length : ℝ) ∧
        ∀ x ∈ w.support, (∀ i, 0 ≤ x i ∧ x i ≤ (↑(n / L) : ℤ)) ∧ η x = true}
    have hA : ∀ ⦃η ζ⦄, η ≤ ζ → η ∈ A → ζ ∈ A := by
      rintro η ζ hle ⟨u, v, w, hw, hlen, hall⟩
      refine ⟨u, v, w, hw, hlen, ?_⟩
      intro x hx
      obtain ⟨hxbox, hxgood⟩ := hall x hx
      refine ⟨hxbox, ?_⟩
      have horder := hle x
      rw [hxgood] at horder
      cases hζ : ζ x
      · exact False.elim ((by decide : ¬ true ≤ false) (hζ ▸ horder))
      · rfl
    refine (hdom A measurable_site_path hA).trans (measure_mono ?_)
    intro ω hω
    apply lift_site_path (hminor ω) hω
    have hm : 1 ≤ n / L := (Nat.le_div_iff_mul_le hL).2 (by simpa using hn)
    have hr := Nat.mod_add_div n L
    have hmod := Nat.mod_lt n hL
    have hK : L ≤ L * (n / L) := by simpa using Nat.mul_le_mul_left L hm
    have hsize : n ≤ 2 * L * (n / L) := by rw [Nat.mul_assoc, Nat.two_mul]; omega
    have hsizeR : (n : ℝ) ≤ M * ((n / L : ℕ) : ℝ) := by
      dsimp [M]
      exact_mod_cast hsize
    calc
      a * (n : ℝ)^d ≤ a * (M * ((n / L : ℕ) : ℝ))^d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsizeR _) (by positivity)
      _ = b * ((n / L : ℕ) : ℝ)^d := by
        rw [mul_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hM.ne')]
  · exact Eventually.of_forall fun n => by
      let : IsProbabilityMeasure (law d p) := by unfold law; infer_instance
      exact prob_le_one

end OMA.R_mo_189431_R1
