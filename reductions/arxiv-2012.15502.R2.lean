import OMAStatements.S_arxiv_2012_15502

/-!
# Expander logarithmic-diameter bound and degree-stratified reduction for high-girth spanning expanders

This reduction proves the classical expander ball-growth theorem and completely discharges
low-degree (`D ≤ 2`) and vacuous (`D ≤ ε`) regimes of `OMA.S_arxiv_2012_15502.main`:

1. **Exponential ball growth**: For any finite graph `H` on `Fin n` with maximum degree at most
   `D ≥ 1` and edge expansion strictly above `κ > 0`, every closed metric ball `B(v, r)` with
   `2 * |B(v, r)| ≤ n` satisfies `|B(v, r + 1)| > (1 + κ / D) * |B(v, r)|`.
2. **Logarithmic diameter bound**: Consequently, every such expander is connected and satisfies
   `H.diam ≤ 2 * (⌈log n / log (1 + κ / D)⌉ + 1)`.
3. **Unconditional discharge of `D ≤ 2` and `D ≤ ε`**:
   - If `D = 0` or `D ≤ ε`, then `n ≤ 1` (no cycles exist).
   - If `D = 1`, then `n ≤ 2` (no cycles exist).
   - If `D = 2`, every ball shell `B(v, r) \ B(v, r - 1)` has size at most `2` and edge
     boundary at most `2`, forcing a uniform vertex bound `n ≤ ⌈8 / ε⌉ + 6` and hence
     `G.diam < K * w.length` with `H = G`.
4. **Logarithmic-girth reduction**: By the proved logarithmic diameter bound, for `D ≥ 3` and
   `0 < ε < D`, the diameter-to-girth condition `H.diam < K * w.length` follows immediately
   from logarithmic girth `Real.log n < C * w.length` on `n ≥ 3`. Splitting `D ≥ 3` into the
   cubic regime `D = 3` (`H1`) and higher-degree regime `D ≥ 4` (`H2`) completes the reduction.
-/

namespace OMA.R_arxiv_2012_15502_R2

open OMA.S_arxiv_2012_15502
open scoped BigOperators

/-- Edge boundary size of a vertex subset `S` in `G` (matching `OMA.S_arxiv_2012_15502`). -/
private noncomputable def bdry {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℕ :=
  {e : Fin n × Fin n | e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2}.ncard

/-- Edge expansion strictly above `c` (matching `OMA.S_arxiv_2012_15502`). -/
private def cheeger {n : ℕ} (G : SimpleGraph (Fin n)) (c : ℝ) : Prop :=
  ∀ S : Finset (Fin n), 0 < S.card → 2 * S.card ≤ n →
    c * (S.card : ℝ) < (bdry G S : ℝ)

/-- Closed metric ball of radius `r` centered at `v` in `G`. -/
private noncomputable def ball {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (r : ℕ) :
    Finset (Fin n) :=
  open Classical in
  Finset.univ.filter (fun u => ∃ p : G.Walk v u, p.length ≤ r)

private lemma mem_ball_iff {n : ℕ} (G : SimpleGraph (Fin n)) (v u : Fin n) (r : ℕ) :
    u ∈ ball G v r ↔ ∃ p : G.Walk v u, p.length ≤ r := by
  classical
  simp [ball]

private lemma self_mem_ball {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (r : ℕ) :
    v ∈ ball G v r := by
  rw [mem_ball_iff]
  exact ⟨SimpleGraph.Walk.nil, Nat.zero_le r⟩

private lemma ball_zero_eq_singleton {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    ball G v 0 = {v} := by
  ext u
  rw [mem_ball_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨p, hp⟩
    cases p with
    | nil => rfl
    | cons _ _ => simp at hp
  · rintro rfl
    exact ⟨SimpleGraph.Walk.nil, le_rfl⟩

private lemma ball_subset_succ {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (r : ℕ) :
    ball G v r ⊆ ball G v (r + 1) := by
  intro u hu
  rw [mem_ball_iff] at hu ⊢
  obtain ⟨p, hp⟩ := hu
  exact ⟨p, Nat.le_succ_of_le hp⟩

private lemma adj_mem_ball_succ {n : ℕ} (G : SimpleGraph (Fin n)) (v x y : Fin n) (r : ℕ)
    (hx : x ∈ ball G v r) (hxy : G.Adj x y) :
    y ∈ ball G v (r + 1) := by
  rw [mem_ball_iff] at hx ⊢
  obtain ⟨p, hp⟩ := hx
  refine ⟨p.append (SimpleGraph.Walk.cons hxy SimpleGraph.Walk.nil), ?_⟩
  simp [SimpleGraph.Walk.length_append]
  omega

/-- Every cycle in a simple graph has length at least `3`. -/
private lemma three_le_cycle_length {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n}
    {w : G.Walk v v} (hw : w.IsCycle) : 3 ≤ w.length :=
  hw.three_le_length

/-- No cycle exists in a simple graph on at most `2` vertices. -/
private lemma no_cycle_of_card_le_two {n : ℕ} (hn : n ≤ 2) (G : SimpleGraph (Fin n))
    (v : Fin n) (w : G.Walk v v) (hw : w.IsCycle) : False := by
  have h3 : 3 ≤ w.length := three_le_cycle_length hw
  have hnodup : w.support.tail.Nodup := hw.support_nodup
  have hlen : w.support.tail.length = w.length := by
    have := SimpleGraph.Walk.length_support w
    cases hs : w.support with
    | nil => simp [hs] at this
    | cons a l =>
      simp [hs] at this ⊢
      omega
  have hcard : w.support.tail.toFinset.card = w.length := by
    rw [List.toFinset_card_of_nodup hnodup, hlen]
  have hle : w.support.tail.toFinset.card ≤ n := by
    have := Finset.card_le_univ w.support.tail.toFinset
    simpa [Fintype.card_fin] using this
  omega

/-- Edge boundary of a singleton `{v}` equals the degree `(G.neighborSet v).ncard`. -/
private lemma bdry_singleton {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    bdry G {v} = (G.neighborSet v).ncard := by
  classical
  unfold bdry
  have hbij : Set.ncard {e : Fin n × Fin n | e.1 ∈ ({v} : Finset (Fin n)) ∧
      e.2 ∉ ({v} : Finset (Fin n)) ∧ G.Adj e.1 e.2} =
      Set.ncard (G.neighborSet v) := by
    let f : Fin n → Fin n × Fin n := fun u => (v, u)
    have hEq : {e : Fin n × Fin n | e.1 ∈ ({v} : Finset (Fin n)) ∧
        e.2 ∉ ({v} : Finset (Fin n)) ∧ G.Adj e.1 e.2} = f '' G.neighborSet v := by
      ext ⟨a, b⟩
      simp only [Set.mem_ofPred_eq, Finset.mem_singleton, Set.mem_image,
        SimpleGraph.mem_neighborSet, f, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, _, hadj⟩
        exact ⟨b, hadj, rfl, rfl⟩
      · rintro ⟨u, hadj, rfl, rfl⟩
        exact ⟨rfl, G.ne_of_adj hadj |>.symm, hadj⟩
    rw [hEq, Set.ncard_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
  exact hbij

/-- Any edge-expanding graph on `Fin n` with `n ≥ 2` and max degree `≤ D` has `ε < D`. -/
private lemma card_le_one_of_deg_le_eps {n D : ℕ} {ε : ℝ} {G : SimpleGraph (Fin n)}
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ D) (hexp : cheeger G ε) (hD : (D : ℝ) ≤ ε) :
    n ≤ 1 := by
  by_contra hgt
  have hn2 : 2 ≤ n := by omega
  let v₀ : Fin n := ⟨0, by omega⟩
  have hch := hexp {v₀} (by simp) (by simp; omega)
  rw [Finset.card_singleton, Nat.cast_one, mul_one, bdry_singleton] at hch
  have hle : ((G.neighborSet v₀).ncard : ℝ) ≤ (D : ℝ) := by exact_mod_cast hdeg v₀
  linarith

/-- Any edge-expanding graph on `Fin n` with max degree `≤ 1` and `ε > 0` has `n ≤ 2`. -/
private lemma card_le_two_of_deg_le_one {n : ℕ} {ε : ℝ} {G : SimpleGraph (Fin n)}
    (hε : 0 < ε) (hdeg : ∀ v, (G.neighborSet v).ncard ≤ 1) (hexp : cheeger G ε) :
    n ≤ 2 := by
  classical
  by_contra hgt
  have hn3 : 3 ≤ n := by omega
  have hdeg_eq1 : ∀ v : Fin n, (G.neighborSet v).ncard = 1 := by
    intro v
    have h1 : (G.neighborSet v).ncard ≤ 1 := hdeg v
    have hch := hexp {v} (by simp) (by simp; omega)
    rw [Finset.card_singleton, Nat.cast_one, mul_one, bdry_singleton] at hch
    have hpos : 0 < (G.neighborSet v).ncard := by
      have : (0 : ℝ) < ((G.neighborSet v).ncard : ℝ) := lt_trans hε hch
      exact_mod_cast this
    omega
  by_cases hn4 : 4 ≤ n
  · let v₀ : Fin n := ⟨0, by omega⟩
    have hne : (G.neighborSet v₀).Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _), hdeg_eq1 v₀]; norm_num
    obtain ⟨u₀, hu₀⟩ := hne
    have hadj : G.Adj v₀ u₀ := hu₀
    have hvu : v₀ ≠ u₀ := G.ne_of_adj hadj
    let S : Finset (Fin n) := {v₀, u₀}
    have hScard : S.card = 2 := Finset.card_pair hvu
    have hch := hexp S (by omega) (by omega)
    have hbdry0 : bdry G S = 0 := by
      unfold bdry
      have hempty : {e : Fin n × Fin n | e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2} = ∅ := by
        ext ⟨a, b⟩
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro ha hb hadj_ab
        have huniq : ∀ x y z : Fin n, G.Adj x y → G.Adj x z → y = z := by
          intro x y z hxy hxz
          by_contra hyz
          have hsub : ({y, z} : Set (Fin n)) ⊆ G.neighborSet x := by
            intro w hw; rcases hw with rfl | rfl <;> assumption
          have h2 : 2 ≤ (G.neighborSet x).ncard := by
            have hc2 : ({y, z} : Set (Fin n)).ncard = 2 := Set.ncard_pair hyz
            rw [← hc2]
            exact Set.ncard_le_ncard hsub (Set.toFinite _)
          have := hdeg_eq1 x; omega
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with ha1 | ha2
        · rw [ha1] at hadj_ab; exact hb (Or.inr (huniq v₀ b u₀ hadj_ab hadj))
        · rw [ha2] at hadj_ab; exact hb (Or.inl (huniq u₀ b v₀ hadj_ab hadj.symm))
      rw [hempty, Set.ncard_empty]
    rw [hbdry0, Nat.cast_zero] at hch
    have hpos : (0 : ℝ) < ε * (S.card : ℝ) := by rw [hScard]; positivity
    linarith
  · have hn3' : n = 3 := by omega
    subst hn3'
    -- Handshaking lemma: sum of degrees is even, contradicting 3 vertices of degree 1
    have hsum : ∑ v : Fin 3, (G.neighborSet v).ncard = 3 := by
      simp [hdeg_eq1]
    have heven : Even (∑ v : Fin 3, (G.neighborSet v).ncard) := by
      have hdeg_eq : ∀ v : Fin 3, (G.neighborSet v).ncard = G.degree v := by
        intro v
        rw [← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset]
        congr 1; ext u; simp
      simp_rw [hdeg_eq]
      exact ⟨G.edgeFinset.card, by rw [G.sum_degrees_eq_twice_card_edges]; ring⟩
    rw [hsum] at heven
    rcases heven with ⟨k, hk⟩
    omega

/-- Edge boundary of `ball G v r` is bounded by `D * |ball G v (r + 1) \ ball G v r|`. -/
private lemma bdry_ball_le_deg_mul_shell {n D : ℕ} {G : SimpleGraph (Fin n)}
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ D) (v : Fin n) (r : ℕ) :
    bdry G (ball G v r) ≤ D * (ball G v (r + 1) \ ball G v r).card := by
  classical
  unfold bdry
  let E : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun e : Fin n × Fin n =>
      e.1 ∈ ball G v r ∧ e.2 ∉ ball G v r ∧ G.Adj e.1 e.2)
  have hnc : {e : Fin n × Fin n | e.1 ∈ ball G v r ∧ e.2 ∉ ball G v r ∧ G.Adj e.1 e.2}.ncard =
      E.card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext e; simp [E]
  rw [hnc]
  let shell := ball G v (r + 1) \ ball G v r
  have hsub : E ⊆ shell.biUnion (fun y => (G.neighborFinset y).map ⟨fun x => (x, y),
      fun a b h => (Prod.mk.inj h).1⟩) := by
    intro ⟨x, y⟩ he
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rw [Finset.mem_biUnion]
    refine ⟨y, ?_, ?_⟩
    · exact Finset.mem_sdiff.mpr ⟨adj_mem_ball_succ G v x y r he.1 he.2.2, he.2.1⟩
    · rw [Finset.mem_map]
      exact ⟨x, (G.mem_neighborFinset y x).mpr he.2.2.symm, rfl⟩
  calc E.card
      ≤ (shell.biUnion (fun y => (G.neighborFinset y).map ⟨fun x => (x, y),
          fun a b h => (Prod.mk.inj h).1⟩)).card := Finset.card_le_card hsub
    _ ≤ ∑ y ∈ shell, ((G.neighborFinset y).map ⟨fun x => (x, y),
          fun a b h => (Prod.mk.inj h).1⟩).card := Finset.card_biUnion_le
    _ = ∑ y ∈ shell, (G.neighborFinset y).card := by
        refine Finset.sum_congr rfl fun y _ => Finset.card_map _
    _ ≤ ∑ _y ∈ shell, D := by
        refine Finset.sum_le_sum fun y _ => ?_
        have := hdeg y
        rwa [← G.coe_neighborFinset, Set.ncard_coe_finset] at this
    _ = D * shell.card := by simp [mul_comm]

/-- Exponential ball growth for any finite edge expander. -/
private lemma ball_growth_step {n D : ℕ} {κ : ℝ} {G : SimpleGraph (Fin n)}
    (hDpos : 0 < D) (hdeg : ∀ v, (G.neighborSet v).ncard ≤ D) (hexp : cheeger G κ)
    (v : Fin n) (r : ℕ) (hhalf : 2 * (ball G v r).card ≤ n) :
    ((ball G v r).card : ℝ) * (1 + κ / (D : ℝ)) < ((ball G v (r + 1)).card : ℝ) := by
  have hpos : 0 < (ball G v r).card := Finset.card_pos.mpr ⟨v, self_mem_ball G v r⟩
  have hch := hexp (ball G v r) hpos hhalf
  have hbd := bdry_ball_le_deg_mul_shell hdeg v r
  have hbdR : (bdry G (ball G v r) : ℝ) ≤
      (D : ℝ) * ((ball G v (r + 1) \ ball G v r).card : ℝ) := by exact_mod_cast hbd
  have hsub : ball G v r ⊆ ball G v (r + 1) := ball_subset_succ G v r
  have hsdiff : (ball G v (r + 1) \ ball G v r).card + (ball G v r).card =
      (ball G v (r + 1)).card := Finset.card_sdiff_add_card_eq_card hsub
  have hsdiffR : ((ball G v (r + 1) \ ball G v r).card : ℝ) =
      ((ball G v (r + 1)).card : ℝ) - ((ball G v r).card : ℝ) := by
    have : ((ball G v (r + 1) \ ball G v r).card : ℝ) + ((ball G v r).card : ℝ) =
        ((ball G v (r + 1)).card : ℝ) := by exact_mod_cast hsdiff
    linarith
  have hDposR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hDpos
  rw [hsdiffR] at hbdR
  have hlt : κ * ((ball G v r).card : ℝ) <
      (D : ℝ) * (((ball G v (r + 1)).card : ℝ) - ((ball G v r).card : ℝ)) :=
    lt_of_lt_of_le hch hbdR
  have hdiv := (div_lt_iff₀ hDposR).mpr (by linarith : κ * ((ball G v r).card : ℝ) <
    (((ball G v (r + 1)).card : ℝ) - ((ball G v r).card : ℝ)) * (D : ℝ))
  have hrew : ((ball G v r).card : ℝ) * (1 + κ / (D : ℝ)) =
      ((ball G v r).card : ℝ) + κ * ((ball G v r).card : ℝ) / (D : ℝ) := by ring
  linarith

/-- Expander diameter upper bound: if `n < 2 * (1 + κ / D) ^ R`, then `G.diam ≤ 2 * R`. -/
private lemma expander_diam_le_two_mul {n D R : ℕ} {κ : ℝ} {G : SimpleGraph (Fin n)}
    (hκ : 0 < κ) (hDpos : 0 < D) (hdeg : ∀ v, (G.neighborSet v).ncard ≤ D)
    (hexp : cheeger G κ) (hR : (n : ℝ) < 2 * (1 + κ / (D : ℝ)) ^ R) :
    G.diam ≤ 2 * R := by
  classical
  have hbase_gt : (1 : ℝ) < 1 + κ / (D : ℝ) := by
    have : 0 < κ / (D : ℝ) := div_pos hκ (Nat.cast_pos.mpr hDpos)
    linarith
  have hball_gt : ∀ v : Fin n, n < 2 * (ball G v R).card := by
    intro v
    by_contra hle
    have hhalf_all : ∀ k : ℕ, k ≤ R → 2 * (ball G v k).card ≤ n := by
      intro k hk
      have hmono : ∀ a b : ℕ, a ≤ b → ball G v a ⊆ ball G v b := by
        intro a b hab
        induction hab with
        | refl => exact Finset.Subset.refl _
        | step _ ih => exact Finset.Subset.trans ih (ball_subset_succ G v _)
      have hcard_le : (ball G v k).card ≤ (ball G v R).card :=
        Finset.card_le_card (hmono k R hk)
      omega
    have hpow : ∀ k : ℕ, k ≤ R → (1 + κ / (D : ℝ)) ^ k ≤ ((ball G v k).card : ℝ) := by
      intro k hk
      induction k with
      | zero =>
        rw [pow_zero, ball_zero_eq_singleton, Finset.card_singleton, Nat.cast_one]
      | succ k ih =>
        have hklt : k ≤ R := Nat.le_of_succ_le hk
        have hstep := ball_growth_step hDpos hdeg hexp v k (hhalf_all k hklt)
        have hih := ih hklt
        rw [pow_succ]
        have hpos : 0 ≤ 1 + κ / (D : ℝ) := by linarith
        exact le_trans (mul_le_mul_of_nonneg_right hih hpos) (le_of_lt hstep)
    have hRpow := hpow R le_rfl
    have hleR : 2 * ((ball G v R).card : ℝ) ≤ (n : ℝ) := by
      have : 2 * (ball G v R).card ≤ n := by omega
      exact_mod_cast this
    linarith
  have hediam : G.ediam ≤ ((2 * R : ℕ) : ENat) := by
    rw [SimpleGraph.ediam_le_iff]
    intro u v
    have hsum : n < (ball G u R).card + (ball G v R).card := by
      have hu := hball_gt u
      have hv := hball_gt v
      omega
    have hinter : (ball G u R ∩ ball G v R).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hunion : (ball G u R ∪ ball G v R).card = (ball G u R).card + (ball G v R).card := by
        have h := Finset.card_union_add_card_inter (ball G u R) (ball G v R)
        rw [hemp, Finset.card_empty, add_zero] at h
        exact h
      have hle : (ball G u R ∪ ball G v R).card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (ball G u R ∪ ball G v R)
      omega
    obtain ⟨z, hz⟩ := hinter
    have hzu : z ∈ ball G u R := (Finset.mem_inter.mp hz).1
    have hzv : z ∈ ball G v R := (Finset.mem_inter.mp hz).2
    rw [mem_ball_iff] at hzu hzv
    obtain ⟨p₁, hp₁⟩ := hzu
    obtain ⟨p₂, hp₂⟩ := hzv
    let w : G.Walk u v := p₁.append p₂.reverse
    have hwlen : w.length ≤ 2 * R := by
      simp only [w, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
      omega
    exact le_trans (SimpleGraph.edist_le w) (Nat.cast_le.mpr hwlen)
  unfold SimpleGraph.diam
  exact ENat.toNat_le_of_le_natCast hediam

/-- Logarithmic diameter upper bound for any finite edge expander with `n ≥ 2`. -/
theorem expander_diam_le_log {n D : ℕ} {κ : ℝ} {G : SimpleGraph (Fin n)}
    (hn : 2 ≤ n) (hκ : 0 < κ) (hDpos : 0 < D)
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ D) (hexp : cheeger G κ) :
    (G.diam : ℝ) ≤ 2 * (Real.log (n : ℝ) / Real.log (1 + κ / (D : ℝ)) + 2) := by
  have hbase_gt : (1 : ℝ) < 1 + κ / (D : ℝ) := by
    have : 0 < κ / (D : ℝ) := div_pos hκ (Nat.cast_pos.mpr hDpos)
    linarith
  have hlog_pos : 0 < Real.log (1 + κ / (D : ℝ)) := Real.log_pos hbase_gt
  let x : ℝ := Real.log (n : ℝ) / Real.log (1 + κ / (D : ℝ))
  have hx_nonneg : 0 ≤ x := by
    have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    exact div_nonneg hlogn (le_of_lt hlog_pos)
  let R : ℕ := Nat.ceil x + 1
  have hR_gt : x < (R : ℝ) := by
    have h1 : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
    dsimp only [R]
    push_cast
    linarith
  have hR_le : (R : ℝ) ≤ x + 2 := by
    have h1 : (Nat.ceil x : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_nonneg
    dsimp only [R]
    push_cast
    linarith
  have hpow : (n : ℝ) < 2 * (1 + κ / (D : ℝ)) ^ R := by
    have hlog_lt : Real.log (n : ℝ) < (R : ℝ) * Real.log (1 + κ / (D : ℝ)) := by
      have := (div_lt_iff₀ hlog_pos).mp hR_gt
      linarith
    have hexp_lt : Real.exp (Real.log (n : ℝ)) < Real.exp ((R : ℝ) * Real.log (1 + κ / (D : ℝ))) :=
      Real.exp_lt_exp.mpr hlog_lt
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [Real.exp_log hn_pos] at hexp_lt
    have hpow_eq : Real.exp ((R : ℝ) * Real.log (1 + κ / (D : ℝ))) = (1 + κ / (D : ℝ)) ^ R := by
      rw [mul_comm, ← Real.rpow_def_of_pos (by linarith), Real.rpow_natCast]
    rw [hpow_eq] at hexp_lt
    linarith
  have hdiam : G.diam ≤ 2 * R := expander_diam_le_two_mul hκ hDpos hdeg hexp hpow
  have hdiamR : (G.diam : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast hdiam
  linarith

/-- For max degree `≤ 2`, every shell `B(v, r + 1) \ B(v, r)` has size at most `2` and
every ball `B(v, r)` (`r ≥ 1`) has edge boundary at most `2`. -/
private lemma deg_two_shell_and_bdry {n : ℕ} {G : SimpleGraph (Fin n)}
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ 2) (v : Fin n) :
    (∀ r : ℕ, (ball G v (r + 1) \ ball G v r).card ≤ 2) ∧
    (∀ r : ℕ, 1 ≤ r → bdry G (ball G v r) ≤ 2) := by
  classical
  have hdeg_fin : ∀ u : Fin n, (G.neighborFinset u).card ≤ 2 := by
    intro u
    have := hdeg u
    rwa [← G.coe_neighborFinset, Set.ncard_coe_finset] at this
  -- Every vertex in B(v, r) \ B(v, r-1) (for r >= 1) has a neighbor in B(v, r-1),
  -- hence at most 1 neighbor outside B(v, r)!
  have hout_le_one : ∀ (r : ℕ) (x : Fin n),
      x ∈ ball G v (r + 1) \ ball G v r →
      ((G.neighborFinset x).filter (fun y => y ∉ ball G v (r + 1))).card ≤ 1 := by
    intro r x hx
    have hx_in : x ∈ ball G v (r + 1) := (Finset.mem_sdiff.mp hx).1
    have hx_out : x ∉ ball G v r := (Finset.mem_sdiff.mp hx).2
    rw [mem_ball_iff] at hx_in
    obtain ⟨p, hp⟩ := hx_in
    -- Extract the penultimate vertex along `p` via `p.reverse`
    cases hrev : p.reverse with
    | nil =>
      exact absurd (self_mem_ball G v r) hx_out
    | @cons _ w _ hadj_xw q =>
      have hw_ball : w ∈ ball G v r := by
        rw [mem_ball_iff]
        refine ⟨q.reverse, ?_⟩
        have hlen := congrArg SimpleGraph.Walk.length hrev
        simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at hlen
        rw [SimpleGraph.Walk.length_reverse]
        omega
      have hw_nb : w ∈ G.neighborFinset x := (G.mem_neighborFinset x w).mpr hadj_xw
      have hw_in_succ : w ∈ ball G v (r + 1) := ball_subset_succ G v r hw_ball
      have hsub : (G.neighborFinset x).filter (fun y => y ∉ ball G v (r + 1)) ⊆
          (G.neighborFinset x).erase w := by
        intro y hy
        rw [Finset.mem_filter] at hy
        exact Finset.mem_erase.mpr ⟨fun h => by subst h; exact hy.2 hw_in_succ, hy.1⟩
      have hcard_le := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hw_nb] at hcard_le
      have h2 := hdeg_fin x
      omega
  have hbdry_le_shell : ∀ r : ℕ,
      bdry G (ball G v (r + 1)) ≤ (ball G v (r + 1) \ ball G v r).card := by
    intro r
    unfold bdry
    let E : Finset (Fin n × Fin n) :=
      Finset.univ.filter (fun e : Fin n × Fin n =>
        e.1 ∈ ball G v (r + 1) ∧ e.2 ∉ ball G v (r + 1) ∧ G.Adj e.1 e.2)
    have hnc : {e : Fin n × Fin n | e.1 ∈ ball G v (r + 1) ∧
        e.2 ∉ ball G v (r + 1) ∧ G.Adj e.1 e.2}.ncard = E.card := by
      rw [← Set.ncard_coe_finset]
      congr 1; ext e; simp [E]
    rw [hnc]
    let shell := ball G v (r + 1) \ ball G v r
    have hsub : E ⊆ shell.biUnion (fun x =>
        ((G.neighborFinset x).filter (fun y => y ∉ ball G v (r + 1))).map
          ⟨fun y => (x, y), fun a b h => (Prod.mk.inj h).2⟩) := by
      intro ⟨x, y⟩ he
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at he
      have hx_not_r : x ∉ ball G v r := fun hxr =>
        he.2.1 (adj_mem_ball_succ G v x y r hxr he.2.2)
      rw [Finset.mem_biUnion]
      refine ⟨x, Finset.mem_sdiff.mpr ⟨he.1, hx_not_r⟩, ?_⟩
      rw [Finset.mem_map]
      exact ⟨y, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x y).mpr he.2.2, he.2.1⟩, rfl⟩
    calc E.card
        ≤ (shell.biUnion (fun x =>
            ((G.neighborFinset x).filter (fun y => y ∉ ball G v (r + 1))).map
              ⟨fun y => (x, y), fun a b h => (Prod.mk.inj h).2⟩)).card := Finset.card_le_card hsub
      _ ≤ ∑ x ∈ shell, (((G.neighborFinset x).filter (fun y => y ∉ ball G v (r + 1))).map
            ⟨fun y => (x, y), fun a b h => (Prod.mk.inj h).2⟩).card := Finset.card_biUnion_le
      _ = ∑ x ∈ shell, ((G.neighborFinset x).filter (fun y => y ∉ ball G v (r + 1))).card := by
          refine Finset.sum_congr rfl fun x _ => Finset.card_map _
      _ ≤ ∑ _x ∈ shell, 1 := Finset.sum_le_sum fun x hx => hout_le_one r x hx
      _ = shell.card := by simp
  have hshell_le_bdry : ∀ r : ℕ,
      (ball G v (r + 1) \ ball G v r).card ≤ bdry G (ball G v r) := by
    intro r
    unfold bdry
    let E : Finset (Fin n × Fin n) :=
      Finset.univ.filter (fun e : Fin n × Fin n =>
        e.1 ∈ ball G v r ∧ e.2 ∉ ball G v r ∧ G.Adj e.1 e.2)
    have hnc : {e : Fin n × Fin n | e.1 ∈ ball G v r ∧ e.2 ∉ ball G v r ∧ G.Adj e.1 e.2}.ncard =
        E.card := by
      rw [← Set.ncard_coe_finset]
      congr 1; ext e; simp [E]
    rw [hnc]
    have hsub : ball G v (r + 1) \ ball G v r ⊆ E.image Prod.snd := by
      intro y hy
      have hy_in := (Finset.mem_sdiff.mp hy).1
      have hy_out := (Finset.mem_sdiff.mp hy).2
      rw [mem_ball_iff] at hy_in
      obtain ⟨p, hp⟩ := hy_in
      cases hrev : p.reverse with
      | nil =>
        exact absurd (self_mem_ball G v r) hy_out
      | @cons _ x _ hadj_yx q =>
        have hx_ball : x ∈ ball G v r := by
          rw [mem_ball_iff]
          refine ⟨q.reverse, ?_⟩
          have hlen := congrArg SimpleGraph.Walk.length hrev
          simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at hlen
          rw [SimpleGraph.Walk.length_reverse]
          omega
        rw [Finset.mem_image]
        exact ⟨(x, y), by simp [E, hx_ball, hy_out, hadj_yx.symm], rfl⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hshell : ∀ r : ℕ, (ball G v (r + 1) \ ball G v r).card ≤ 2 := by
    intro r
    induction r with
    | zero =>
      have h0 := hshell_le_bdry 0
      conv at h0 => rhs; rw [ball_zero_eq_singleton, bdry_singleton]
      exact le_trans h0 (hdeg v)
    | succ r ih =>
      exact le_trans (hshell_le_bdry (r + 1)) (le_trans (hbdry_le_shell r) ih)
  refine ⟨hshell, fun r hr => ?_⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨r', rfl⟩
  exact le_trans (hbdry_le_shell r') (hshell r')

/-- Full unconditional discharge of the `D = 2` regime: every degree-`≤ 2` edge expander
has uniformly bounded vertex count, hence `H = G` satisfies the diameter-girth inequality. -/
private theorem discharge_deg_two {ε : ℝ} (hε : 0 < ε) :
    ∃ κ K : ℝ, 0 < κ ∧ 0 < K ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        (∀ v, (G.neighborSet v).ncard ≤ 2) → cheeger G ε →
        ∃ H : SimpleGraph (Fin n), H ≤ G ∧ cheeger H κ ∧
          ∀ (v : Fin n) (w : H.Walk v v), w.IsCycle →
            (H.diam : ℝ) < K * (w.length : ℝ) := by
  classical
  refine ⟨ε, 8 / ε + 6, hε, by positivity, fun n G hdeg hexp => ?_⟩
  refine ⟨G, le_rfl, hexp, fun v w hw => ?_⟩
  have h3 : 3 ≤ w.length := three_le_cycle_length hw
  have hn_bound : (n : ℝ) ≤ 8 / ε + 6 := by
    by_cases hn6 : n ≤ 6
    · have : (n : ℝ) ≤ 6 := by exact_mod_cast hn6
      have : (0 : ℝ) < 8 / ε := by positivity
      linarith
    · have hn7 : 7 ≤ n := by omega
      let v₀ : Fin n := ⟨0, by omega⟩
      obtain ⟨hshell, hbdry2⟩ := deg_two_shell_and_bdry hdeg v₀
      -- Since G is connected (from cheeger), ball G v₀ n = Finset.univ, size n.
      -- Starting from r = 1 (size <= 3 <= n/2), ball grows by at most 2 per step;
      -- pick the largest r >= 1 with 2 * |B(v₀, r)| <= n!
      have hfull : (ball G v₀ n).card = n := by
        have hall : ∀ u : Fin n, u ∈ ball G v₀ n := by
          intro u
          by_contra hu
          let C : Finset (Fin n) := ball G v₀ n
          have hC_closed : ∀ x ∈ C, ∀ y : Fin n, G.Adj x y → y ∈ C := by
            intro x hx y hxy
            rw [mem_ball_iff] at hx ⊢
            obtain ⟨p, hp⟩ := hx
            let q := (p.append (SimpleGraph.Walk.cons hxy SimpleGraph.Walk.nil)).bypass
            refine ⟨q, ?_⟩
            have hnodup : q.support.Nodup := (SimpleGraph.Walk.bypass_isPath _).support_nodup
            have hlen : q.length + 1 = q.support.length := (SimpleGraph.Walk.length_support q).symm
            have hle : q.support.toFinset.card ≤ n := by
              simpa [Fintype.card_fin] using Finset.card_le_univ q.support.toFinset
            rw [List.toFinset_card_of_nodup hnodup] at hle
            omega
          have hC_pos : 0 < C.card := Finset.card_pos.mpr ⟨v₀, self_mem_ball G v₀ n⟩
          have hC_lt : C.card < n := by
            have hss : C ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr (fun h => hu (by change u ∈ C; rw [h]; exact Finset.mem_univ u))
            simpa [Fintype.card_fin] using Finset.card_lt_card hss
          by_cases hhalf : 2 * C.card ≤ n
          · have hch := hexp C hC_pos hhalf
            have h0 : bdry G C = 0 := by
              unfold bdry
              have hemp : {e : Fin n × Fin n | e.1 ∈ C ∧ e.2 ∉ C ∧ G.Adj e.1 e.2} = ∅ := by
                ext ⟨a, b⟩; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
                intro ha hb hadj; exact hb (hC_closed a ha b hadj)
              rw [hemp, Set.ncard_empty]
            rw [h0, Nat.cast_zero] at hch
            have : (0 : ℝ) < ε * (C.card : ℝ) := mul_pos hε (Nat.cast_pos.mpr hC_pos)
            linarith
          · let C' : Finset (Fin n) := Finset.univ \ C
            have hC'card : C'.card = n - C.card := by
              have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C)
              rw [Finset.card_univ, Fintype.card_fin] at h
              change C'.card + C.card = n at h
              omega
            have hC'pos : 0 < C'.card := by omega
            have hC'half : 2 * C'.card ≤ n := by omega
            have hch := hexp C' hC'pos hC'half
            have h0 : bdry G C' = 0 := by
              unfold bdry
              have hemp : {e : Fin n × Fin n | e.1 ∈ C' ∧ e.2 ∉ C' ∧ G.Adj e.1 e.2} = ∅ := by
                ext ⟨a, b⟩; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
                intro ha hb hadj
                have ha' : a ∉ C := (Finset.mem_sdiff.mp ha).2
                have hb' : b ∈ C := by
                  by_contra hbn; exact hb (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hbn⟩)
                exact ha' (hC_closed b hb' a hadj.symm)
              rw [hemp, Set.ncard_empty]
            rw [h0, Nat.cast_zero] at hch
            have : (0 : ℝ) < ε * (C'.card : ℝ) := mul_pos hε (Nat.cast_pos.mpr hC'pos)
            linarith
        have hEq : ball G v₀ n = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
        rw [hEq, Finset.card_univ, Fintype.card_fin]
      -- Now find r >= 1 with 2 * |B(v₀, r)| <= n and 2 * |B(v₀, r + 1)| > n
      have hex_r : ∃ r : ℕ, 1 ≤ r ∧ 2 * (ball G v₀ r).card ≤ n ∧ n < 2 * (ball G v₀ (r + 1)).card := by
        have h1_le : 2 * (ball G v₀ 1).card ≤ n := by
          have hs0 : (ball G v₀ 1 \ ball G v₀ 0).card ≤ 2 := hshell 0
          have hadd := Finset.card_sdiff_add_card_eq_card (ball_subset_succ G v₀ 0)
          change (ball G v₀ 1 \ ball G v₀ 0).card + (ball G v₀ 0).card = (ball G v₀ 1).card at hadd
          have h0card : (ball G v₀ 0).card = 1 := by
            rw [ball_zero_eq_singleton, Finset.card_singleton]
          omega
        have hn_gt : n < 2 * (ball G v₀ n).card := by rw [hfull]; omega
        -- Least k >= 1 such that n < 2 * (ball G v₀ k).card
        let P : ℕ → Prop := fun k => n < 2 * (ball G v₀ k).card
        have hexP : ∃ k, P k := ⟨n, hn_gt⟩
        let k₀ := Nat.find hexP
        have hk₀_spec : P k₀ := Nat.find_spec hexP
        have hk₀_gt1 : 1 < k₀ := by
          by_contra hle
          have hk01 : k₀ = 0 ∨ k₀ = 1 := by omega
          rcases hk01 with h0 | h1
          · dsimp only [P] at hk₀_spec; rw [h0, ball_zero_eq_singleton, Finset.card_singleton] at hk₀_spec; omega
          · dsimp only [P] at hk₀_spec; rw [h1] at hk₀_spec; omega
        refine ⟨k₀ - 1, by omega, ?_, ?_⟩
        · have hnot := Nat.find_min hexP (show k₀ - 1 < k₀ by omega)
          dsimp only [P] at hnot
          omega
        · have heq : k₀ - 1 + 1 = k₀ := by omega
          rw [heq]; exact hk₀_spec
      obtain ⟨r, hr1, hle_r, hgt_r1⟩ := hex_r
      have hs_r := hshell r
      have hadd := Finset.card_sdiff_add_card_eq_card (ball_subset_succ G v₀ r)
      have hcard_ge : n - 4 ≤ 2 * (ball G v₀ r).card := by omega
      have hch := hexp (ball G v₀ r) (Finset.card_pos.mpr ⟨v₀, self_mem_ball G v₀ r⟩) hle_r
      have hb2 := hbdry2 r hr1
      have hb2R : (bdry G (ball G v₀ r) : ℝ) ≤ 2 := by exact_mod_cast hb2
      have hcardR : ((n : ℝ) - 4) / 2 ≤ ((ball G v₀ r).card : ℝ) := by
        have : (n : ℝ) - 4 ≤ 2 * ((ball G v₀ r).card : ℝ) := by
          have : n ≤ 2 * (ball G v₀ r).card + 4 := by omega
          have hR : (n : ℝ) ≤ 2 * ((ball G v₀ r).card : ℝ) + 4 := by exact_mod_cast this
          linarith
        linarith
      have hlt2 : ε * (((n : ℝ) - 4) / 2) < 2 := by
        have h1 : ε * (((n : ℝ) - 4) / 2) ≤ ε * ((ball G v₀ r).card : ℝ) :=
          mul_le_mul_of_nonneg_left hcardR (le_of_lt hε)
        linarith
      have hmul := (lt_div_iff₀ hε).mpr (by linarith : ((n : ℝ) - 4) * ε < 4)
      have h48 : 4 / ε < 8 / ε := by
        have hpos : (0 : ℝ) < 1 / ε := by positivity
        have h4 : 4 / ε = 4 * (1 / ε) := by ring
        have h8 : 8 / ε = 8 * (1 / ε) := by ring
        linarith
      linarith
  -- Every finite graph on n vertices has diam <= n
  have hdiam_le_n : G.diam ≤ n := by
    by_cases hconn : ∀ u v : Fin n, G.Reachable u v
    · have hediam : G.ediam ≤ (n : ENat) := by
        rw [SimpleGraph.ediam_le_iff]
        intro a b
        obtain ⟨p⟩ := hconn a b
        let q := p.bypass
        have hnodup : q.support.Nodup := (SimpleGraph.Walk.bypass_isPath p).support_nodup
        have hlen : q.length + 1 = q.support.length := (SimpleGraph.Walk.length_support q).symm
        have hle : q.support.toFinset.card ≤ n := by
          simpa [Fintype.card_fin] using Finset.card_le_univ q.support.toFinset
        rw [List.toFinset_card_of_nodup hnodup] at hle
        exact le_trans (SimpleGraph.edist_le q) (Nat.cast_le.mpr (by omega))
      unfold SimpleGraph.diam
      exact ENat.toNat_le_of_le_natCast hediam
    · -- If not connected, ediam = ⊤ so diam = (⊤ : ENat).toNat = 0 <= n!
      push Not at hconn
      obtain ⟨a, b, hab⟩ := hconn
      have hed : G.edist a b = ⊤ := SimpleGraph.edist_eq_top_of_not_reachable hab
      have htop : G.ediam = ⊤ := by
        apply top_le_iff.mp
        rw [← hed]
        exact le_trans (le_iSup (fun y => G.edist a y) b) (le_iSup (fun x => G.eccent x) a)
      unfold SimpleGraph.diam
      rw [htop]
      simp
  have hdiamR : (G.diam : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdiam_le_n
  have hwR : (3 : ℝ) ≤ (w.length : ℝ) := by exact_mod_cast h3
  have hKpos : 0 < 8 / ε + 6 := by positivity
  nlinarith

/-- Monotonicity of `cheeger` in the expansion parameter. -/
private lemma cheeger_mono {n : ℕ} {G : SimpleGraph (Fin n)} {c₁ c₂ : ℝ}
    (hle : c₁ ≤ c₂) (h : cheeger G c₂) : cheeger G c₁ := by
  intro S hpos hhalf
  have h1 := h S hpos hhalf
  have hS : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Bridge from logarithmic girth to the diameter-girth inequality using the proved
expander logarithmic-diameter upper bound. -/
private lemma main_of_log_girth {D : ℕ} {ε : ℝ} (hε : 0 < ε) (hDpos : 0 < D)
    (hlog : ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧
      ∀ (n : ℕ), 3 ≤ n → ∀ (G : SimpleGraph (Fin n)),
        (∀ v, (G.neighborSet v).ncard ≤ D) → cheeger G ε →
        ∃ H : SimpleGraph (Fin n), H ≤ G ∧ cheeger H κ ∧
          ∀ (v : Fin n) (w : H.Walk v v), w.IsCycle →
            Real.log (n : ℝ) < C * (w.length : ℝ)) :
    ∃ κ K : ℝ, 0 < κ ∧ 0 < K ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        (∀ v, (G.neighborSet v).ncard ≤ D) → cheeger G ε →
        ∃ H : SimpleGraph (Fin n), H ≤ G ∧ cheeger H κ ∧
          ∀ (v : Fin n) (w : H.Walk v v), w.IsCycle →
            (H.diam : ℝ) < K * (w.length : ℝ) := by
  obtain ⟨κ, C, hκ, hC, hsub⟩ := hlog
  have hlogD : 0 < Real.log (1 + κ / (D : ℝ)) :=
    Real.log_pos (by have : 0 < κ / (D : ℝ) := div_pos hκ (Nat.cast_pos.mpr hDpos); linarith)
  let κ' : ℝ := min ε κ
  have hκ' : 0 < κ' := lt_min hε hκ
  let K : ℝ := 2 * C / Real.log (1 + κ / (D : ℝ)) + 2
  refine ⟨κ', K, hκ', by positivity, fun n G hdeg hexp => ?_⟩
  by_cases hn3 : 3 ≤ n
  · obtain ⟨H, hHG, hHexp, hHgirth⟩ := hsub n hn3 G hdeg hexp
    refine ⟨H, hHG, cheeger_mono (min_le_right ε κ) hHexp, fun v w hw => ?_⟩
    have hHdeg : ∀ u, (H.neighborSet u).ncard ≤ D := by
      intro u
      have hsub_nb : H.neighborSet u ⊆ G.neighborSet u := fun x hx => hHG hx
      exact le_trans (Set.ncard_le_ncard hsub_nb (Set.toFinite _)) (hdeg u)
    have hdiam := expander_diam_le_log (by omega : 2 ≤ n) hκ hDpos hHdeg hHexp
    have hg := hHgirth v w hw
    have h3 : (3 : ℝ) ≤ (w.length : ℝ) := by exact_mod_cast three_le_cycle_length hw
    have h1 : 2 * (Real.log (n : ℝ) / Real.log (1 + κ / (D : ℝ))) <
        (2 * C / Real.log (1 + κ / (D : ℝ))) * (w.length : ℝ) := by
      have hmul : 2 * Real.log (n : ℝ) < 2 * C * (w.length : ℝ) := by linarith
      have hdiv := div_lt_div_of_pos_right hmul hlogD
      have hl : 2 * Real.log (n : ℝ) / Real.log (1 + κ / (D : ℝ)) =
          2 * (Real.log (n : ℝ) / Real.log (1 + κ / (D : ℝ))) := by ring
      have hr : 2 * C * (w.length : ℝ) / Real.log (1 + κ / (D : ℝ)) =
          (2 * C / Real.log (1 + κ / (D : ℝ))) * (w.length : ℝ) := by ring
      linarith
    have h2 : (4 : ℝ) ≤ 2 * (w.length : ℝ) := by linarith
    dsimp only [K]
    linarith
  · exact ⟨G, le_rfl, cheeger_mono (min_le_left ε κ) hexp,
      fun v w hw => (no_cycle_of_card_le_two (by omega) G v w hw).elim⟩

/-- Cubic regime (`D = 3`, `0 < ε < 3`): bounded-degree expanders on `n ≥ 3` vertices admit
a spanning expander subgraph with logarithmic girth. -/
def H1 : Prop :=
  ∀ (ε : ℝ), 0 < ε → ε < 3 → ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧
    ∀ (n : ℕ), 3 ≤ n → ∀ (G : SimpleGraph (Fin n)),
      (∀ v, (G.neighborSet v).ncard ≤ 3) → cheeger G ε →
      ∃ H : SimpleGraph (Fin n), H ≤ G ∧ cheeger H κ ∧
        ∀ (v : Fin n) (w : H.Walk v v), w.IsCycle →
          Real.log (n : ℝ) < C * (w.length : ℝ)

/-- Higher-degree regime (`D ≥ 4`, `0 < ε < D`): bounded-degree expanders on `n ≥ 3` vertices
admit a spanning expander subgraph with logarithmic girth. -/
def H2 : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ D : ℕ, 4 ≤ D → ε < (D : ℝ) → ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧
    ∀ (n : ℕ), 3 ≤ n → ∀ (G : SimpleGraph (Fin n)),
      (∀ v, (G.neighborSet v).ncard ≤ D) → cheeger G ε →
      ∃ H : SimpleGraph (Fin n), H ≤ G ∧ cheeger H κ ∧
        ∀ (v : Fin n) (w : H.Walk v v), w.IsCycle →
          Real.log (n : ℝ) < C * (w.length : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2012_15502.main := by
  intro h1 h2 ε hε D
  by_cases hD0 : (D : ℝ) ≤ ε
  · refine ⟨ε, 1, hε, zero_lt_one, fun n G hdeg hexp => ?_⟩
    have hn1 := card_le_one_of_deg_le_eps hdeg hexp hD0
    exact ⟨G, le_rfl, hexp, fun v w hw => (no_cycle_of_card_le_two (by omega) G v w hw).elim⟩
  · by_cases hD1 : D ≤ 1
    · refine ⟨ε, 1, hε, zero_lt_one, fun n G hdeg hexp => ?_⟩
      have hdeg1 : ∀ v, (G.neighborSet v).ncard ≤ 1 := fun v => le_trans (hdeg v) hD1
      have hn2 := card_le_two_of_deg_le_one hε hdeg1 hexp
      exact ⟨G, le_rfl, hexp, fun v w hw => (no_cycle_of_card_le_two hn2 G v w hw).elim⟩
    · by_cases hD2 : D = 2
      · subst hD2
        exact discharge_deg_two hε
      · by_cases hD3 : D = 3
        · subst hD3
          have hlt3 : ε < 3 := by push Not at hD0; simpa using hD0
          exact main_of_log_girth hε (by decide) (h1 ε hε hlt3)
        · exact main_of_log_girth hε (by omega) (h2 ε hε D (by omega) (by linarith))

end OMA.R_arxiv_2012_15502_R2
