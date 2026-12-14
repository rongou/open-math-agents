import OMAStatements.S_erdos_181

/-!
Reduction erdos-181.R1: Burr-Erdos / Hypercube Ramsey linear bound (`R(Q_n) <= C * 2^n`).

Backport to Lean 4.33.1 / Mathlib v4.33.1 of the counterexample reduction and two-part
decomposition from:
- cadamcat/hypercube-ramsey-lean4 (Apache-2.0, Copyright 2026 Yao Xu,
  commits ad206e1bf8240c28b538dfe72f10364cbc1591da / a8a7df25d2966ef8516f61f9604520eb8a0db15f),
  files `HypercubeRamsey/Bridge.lean`, `HypercubeRamsey/Assembly.lean`, `HypercubeRamsey/Interface.lean`.
- openai/math (Apache-2.0, commit adc7f1241b42e322a6451854ab7e4b4c146bf78a),
  file `lean/OAI/Combinatorics/Ramsey/Hypercube.lean`.

Claiming no new mathematics.

H1 (Discrepancy and cluster-free stage extraction, Sections 3-11):
  Every counterexample sequence of bipartite edge colorings `(d, N, E)` avoiding monochromatic
  `Q_{d_k}` admits a trimmed stage `(d', N', E', X, Y)` with `(X_k^c + Y_k^c) / N'_k -> 0` and
  `η0 > 0` satisfying initial equal-budget discrepancy (`InitDisc`), deep linear-vs-power
  discrepancy (`DeepRegime`), and eventual absence of cluster witnesses (`ClusterAbsent`) in both
  orientations and colors.

H2 (Embedding / contradiction on discrepancy and cluster-free stages, Sections 12-18):
  No counterexample stage `(d, N, E, X, Y)` and `η0 > 0` can simultaneously satisfy `InitDisc`,
  `DeepRegime`, and `ClusterAbsent`.
-/

namespace OMA.R_erdos_181_R1

open Filter Topology Finset OMA.S_erdos_181
open scoped BigOperators Classical

/-! ## Counterexample sequence machinery (from openai/math `OAI.Combinatorics.Ramsey.Hypercube`, Apache-2.0) -/

private abbrev OAICubeVertex (n : ℕ) := Fin n → Bool

private def oaiCube (n : ℕ) : SimpleGraph (OAICubeVertex n) where
  Adj x y := hammingDist x y = 1
  symm := ⟨fun x y h => (hammingDist_comm y x).trans h⟩
  loopless := ⟨by intro x; simp⟩

private def OAIRamseyProperty {V : Type*} (H : SimpleGraph V) (M : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin M), Nonempty (H.Copy G) ∨ Nonempty (H.Copy Gᶜ)

private noncomputable def oaiRamseyNumber {V : Type*} [Fintype V] (H : SimpleGraph V) : ℕ :=
  sInf {M : ℕ | 0 < M ∧ OAIRamseyProperty H M}

private theorem finite_clique_ramsey (m n : ℕ) :
    ∀ {V : Type*} (G : SimpleGraph V) (s : Finset V),
      2 ^ (m + n) ≤ s.card →
      (∃ t : Finset V, t ⊆ s ∧ t.card = m ∧ G.IsClique (t : Set V)) ∨
      (∃ t : Finset V, t ⊆ s ∧ t.card = n ∧ Gᶜ.IsClique (t : Set V)) := by
  classical
  induction m generalizing n with
  | zero =>
      intro V G s _
      exact Or.inl ⟨∅, empty_subset _, rfl, by simp⟩
  | succ m ihm =>
      induction n with
      | zero =>
          intro V G s _
          exact Or.inr ⟨∅, empty_subset _, rfl, by simp⟩
      | succ n ihn =>
          intro V G s hs
          obtain ⟨v, hv⟩ := card_pos.mp (lt_of_lt_of_le (by positivity) hs)
          let a := (s.erase v).filter (G.Adj v)
          let b := (s.erase v).filter (fun w => ¬ G.Adj v w)
          have ha : a ⊆ s := (filter_subset _ _).trans (erase_subset _ _)
          have hb : b ⊆ s := (filter_subset _ _).trans (erase_subset _ _)
          have hv_a : v ∉ a := by simp [a]
          have hv_b : v ∉ b := by simp [b]
          have hpart : a.card + b.card = s.card - 1 := by
            simpa [a, b, card_erase_of_mem hv] using
              (card_filter_add_card_filter_not (s := s.erase v) (G.Adj v))
          have hp : 2 ^ (m + 1 + (n + 1)) = 2 * 2 ^ (m + n + 1) := by
            rw [show m + 1 + (n + 1) = (m + n + 1) + 1 by omega, pow_succ]
            omega
          have hex : 2 ^ (m + n + 1) ≤ a.card ∨ 2 ^ (m + n + 1) ≤ b.card := by
            rw [hp] at hs
            omega
          rcases hex with h | h
          · rcases ihm (n + 1) G a (by simpa [Nat.add_assoc] using h) with
              ⟨t, ht, hcard, hclique⟩ | ⟨t, ht, hcard, hclique⟩
            · refine Or.inl ⟨insert v t, insert_subset hv (ht.trans ha), ?_, ?_⟩
              · rw [card_insert_of_notMem (fun hvt => hv_a (ht hvt)), hcard]
              · rw [coe_insert]
                exact hclique.insert fun w hw _ => (mem_filter.mp (ht hw)).2
            · exact Or.inr ⟨t, ht.trans ha, hcard, hclique⟩
          · rcases ihn G b (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h) with
              ⟨t, ht, hcard, hclique⟩ | ⟨t, ht, hcard, hclique⟩
            · exact Or.inl ⟨t, ht.trans hb, hcard, hclique⟩
            · refine Or.inr ⟨insert v t, insert_subset hv (ht.trans hb), ?_, ?_⟩
              · rw [card_insert_of_notMem (fun hvt => hv_b (ht hvt)), hcard]
              · rw [coe_insert]
                exact hclique.insert fun w hw hne => ⟨hne, (mem_filter.mp (ht hw)).2⟩

private theorem copy_of_clique {V W : Type*} [Fintype V] (H : SimpleGraph V)
    (G : SimpleGraph W) {s : Finset W} (hcard : s.card = Fintype.card V)
    (hc : G.IsClique (s : Set W)) : Nonempty (H.Copy G) := by
  classical
  let e : V ≃ s := Fintype.equivOfCardEq (by simpa using hcard.symm)
  exact ⟨{
    toHom := {
      toFun := fun v => (e v).val
      map_rel' := fun {v w} hvw => hc (e v).property (e w).property
        (fun heq => hvw.ne (e.injective (Subtype.ext heq))) }
    injective' := fun _ _ heq => e.injective (Subtype.ext heq) }⟩

private theorem ramseyProperty_exp_bound {V : Type*} [Fintype V] (H : SimpleGraph V) :
    OAIRamseyProperty H (2 ^ (Fintype.card V + Fintype.card V)) := by
  intro G
  rcases finite_clique_ramsey (Fintype.card V) (Fintype.card V) G univ
      (by simp) with ⟨t, _, ht, hc⟩ | ⟨t, _, ht, hc⟩
  · exact Or.inl (copy_of_clique H G ht hc)
  · exact Or.inr (copy_of_clique H Gᶜ ht hc)

private theorem ramsey_set_nonempty {V : Type*} [Fintype V] (H : SimpleGraph V) :
    {M : ℕ | 0 < M ∧ OAIRamseyProperty H M}.Nonempty :=
  ⟨2 ^ (Fintype.card V + Fintype.card V), by positivity, ramseyProperty_exp_bound H⟩

private theorem oaiRamseyNumber_spec {V : Type*} [Fintype V] (H : SimpleGraph V) :
    0 < oaiRamseyNumber H ∧ OAIRamseyProperty H (oaiRamseyNumber H) :=
  csInf_mem (ramsey_set_nonempty H)

private theorem oaiRamseyNumber_le {V : Type*} [Fintype V] (H : SimpleGraph V)
    {M : ℕ} (hM : 0 < M) (h : OAIRamseyProperty H M) : oaiRamseyNumber H ≤ M :=
  csInf_le' ⟨hM, h⟩

private theorem coloring_below_ramsey {V : Type*} [Fintype V] (H : SimpleGraph V)
    {M : ℕ} (hpos : 0 < M) (hM : M < oaiRamseyNumber H) :
    ∃ G : SimpleGraph (Fin M), ¬ Nonempty (H.Copy G) ∧ ¬ Nonempty (H.Copy Gᶜ) := by
  have hnot : ¬ OAIRamseyProperty H M := fun h =>
    Nat.not_le_of_lt hM (oaiRamseyNumber_le H hpos h)
  simpa only [OAIRamseyProperty, not_forall, not_or] using hnot

private def crossGraph {L R : Type*} (E : L → R → Prop) : SimpleGraph (L ⊕ R) where
  Adj u v := match u, v with
    | .inl x, .inr y => E x y
    | .inr y, .inl x => E x y
    | _, _ => False
  symm := ⟨by intro u v; cases u <;> cases v <;> exact id⟩
  loopless := ⟨by intro u; cases u <;> exact not_false⟩

private def redCrossCopy {L R W : Type*} (e : L ⊕ R ↪ W) (G : SimpleGraph W) :
    (crossGraph (fun x y => G.Adj (e (.inl x)) (e (.inr y)))).Copy G where
  toHom := {
    toFun := e
    map_rel' := by
      intro u v huv
      cases u with
      | inl x =>
          cases v with
          | inl y => exact False.elim huv
          | inr y => exact huv
      | inr y =>
          cases v with
          | inl x => exact (show G.Adj (e (.inl x)) (e (.inr y)) from huv).symm
          | inr x => exact False.elim huv }
  injective' := e.injective

private def blueCrossCopy {L R W : Type*} (e : L ⊕ R ↪ W) (G : SimpleGraph W) :
    (crossGraph (fun x y => ¬ G.Adj (e (.inl x)) (e (.inr y)))).Copy Gᶜ where
  toHom := {
    toFun := e
    map_rel' := by
      intro u v huv
      refine ⟨e.injective.ne huv.ne, ?_⟩
      cases u with
      | inl x =>
          cases v with
          | inl y => exact False.elim huv
          | inr y => exact huv
      | inr y =>
          cases v with
          | inl x => exact fun h => huv h.symm
          | inr x => exact False.elim huv }
  injective' := e.injective

private def splitEmbedding (N : ℕ) : Fin N ⊕ Fin N ↪ Fin (2 * N) :=
  finSumFinEquiv.toEmbedding.trans (finCongr (by omega)).toEmbedding

private theorem cross_coloring_below_ramsey {V : Type*} [Fintype V] (H : SimpleGraph V)
    {N : ℕ} (hpos : 0 < N) (hN : 2 * N < oaiRamseyNumber H) :
    ∃ E : Fin N → Fin N → Prop,
      ¬ Nonempty (H.Copy (crossGraph E)) ∧
      ¬ Nonempty (H.Copy (crossGraph (fun x y => ¬ E x y))) := by
  obtain ⟨G, hr, hb⟩ := coloring_below_ramsey H (by omega) hN
  refine ⟨fun x y => G.Adj (splitEmbedding N (.inl x)) (splitEmbedding N (.inr y)),
    ?_, ?_⟩
  · rintro ⟨f⟩
    exact hr ⟨(redCrossCopy (splitEmbedding N) G).comp f⟩
  · rintro ⟨f⟩
    exact hb ⟨(blueCrossCopy (splitEmbedding N) G).comp f⟩

private theorem large_cube_of_not_linear
    (hnot : ¬ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (oaiRamseyNumber (oaiCube n) : ℝ) ≤ C * (2 : ℝ) ^ n)
    (b k : ℕ) :
    ∃ n : ℕ, k ≤ n ∧ b * 2 ^ n < oaiRamseyNumber (oaiCube n) := by
  classical
  have hunbounded : ∀ a : ℕ, ∃ n : ℕ, a * 2 ^ n < oaiRamseyNumber (oaiCube n) := by
    intro a
    by_contra ha
    push Not at ha
    apply hnot
    refine ⟨(a : ℝ) + 1, by positivity, ?_⟩
    intro n
    calc
      (oaiRamseyNumber (oaiCube n) : ℝ) ≤ (a : ℝ) * (2 : ℝ) ^ n := by
        exact_mod_cast ha n
      _ ≤ ((a : ℝ) + 1) * (2 : ℝ) ^ n := by
        gcongr
        linarith
  let S := ∑ i ∈ range k, oaiRamseyNumber (oaiCube i)
  obtain ⟨n, hn⟩ := hunbounded (b + S + 1)
  refine ⟨n, ?_, lt_of_le_of_lt (Nat.mul_le_mul_right (2 ^ n) (by omega)) hn⟩
  by_contra hnk
  have hs : oaiRamseyNumber (oaiCube n) ≤ S :=
    single_le_sum (s := range k) (f := fun i => oaiRamseyNumber (oaiCube i)) (a := n)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  have hm : b + S + 1 ≤ (b + S + 1) * 2 ^ n :=
    Nat.le_mul_of_pos_right _ (by positivity)
  omega

private theorem counterexample_sequence_of_not_linear
    (hnot : ¬ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (oaiRamseyNumber (oaiCube n) : ℝ) ≤ C * (2 : ℝ) ^ n) :
    ∃ (d N : ℕ → ℕ) (E : ∀ k, Fin (N k) → Fin (N k) → Prop),
      Tendsto d atTop atTop ∧
      Tendsto (fun k => (N k : ℝ) / (2 : ℝ) ^ (d k)) atTop atTop ∧
      (∀ k, 0 < N k) ∧
      (∀ k, N k ≤ d k * 2 ^ (d k)) ∧
      (∀ k, ¬ Nonempty ((oaiCube (d k)).Copy (crossGraph (E k))) ∧
        ¬ Nonempty ((oaiCube (d k)).Copy (crossGraph (fun x y => ¬ E k x y)))) := by
  classical
  have hex : ∀ k : ℕ, ∃ n : ℕ, k + 1 ≤ n ∧
      2 * (k + 1) * 2 ^ n < oaiRamseyNumber (oaiCube n) :=
    fun k => large_cube_of_not_linear hnot (2 * (k + 1)) (k + 1)
  choose d hd hbound using hex
  let N : ℕ → ℕ := fun k => (k + 1) * 2 ^ (d k)
  have hpos : ∀ k, 0 < N k := by
    intro k
    dsimp [N]
    positivity
  have hbad : ∀ k, ∃ E : Fin (N k) → Fin (N k) → Prop,
      ¬ Nonempty ((oaiCube (d k)).Copy (crossGraph E)) ∧
      ¬ Nonempty ((oaiCube (d k)).Copy (crossGraph (fun x y => ¬ E x y))) := by
    intro k
    apply cross_coloring_below_ramsey _ (hpos k)
    simpa only [N, Nat.mul_assoc] using hbound k
  choose E hred hblue using hbad
  refine ⟨d, N, E, ?_, ?_, hpos, ?_, fun k => ⟨hred k, hblue k⟩⟩
  · exact tendsto_atTop_mono (fun k => (Nat.le_succ k).trans (hd k)) tendsto_id
  · have hratio : ∀ k, (N k : ℝ) / (2 : ℝ) ^ (d k) = (k : ℝ) + 1 := by
      intro k
      simp [N]
    have hlim : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    simpa only [hratio, Nat.cast_add, Nat.cast_one] using hlim
  · intro k
    exact Nat.mul_le_mul_right _ (hd k)

/-! ## Bridge between `oaiCube` / `oaiRamseyNumber` and `OMA.S_erdos_181` -/

private def fin2ToBool (x : Fin 2) : Bool := x = 1

private def boolToFin2 (b : Bool) : Fin 2 := if b then 1 else 0

private def cubeVertexEquiv (n : ℕ) : OMA.S_erdos_181.CubeVertex n ≃ OAICubeVertex n where
  toFun v i := fin2ToBool (v i)
  invFun w i := boolToFin2 (w i)
  left_inv v := by
    funext i
    have h : ∀ a : Fin 2, boolToFin2 (fin2ToBool a) = a := by decide
    exact h (v i)
  right_inv w := by
    ext i
    have h : ∀ b : Bool, fin2ToBool (boolToFin2 b) = b := by decide
    exact h (w i)

private theorem cubeAdjacent_iff_oaiCube_adj (n : ℕ) (u v : OMA.S_erdos_181.CubeVertex n) :
    OMA.S_erdos_181.cubeAdjacent n u v ↔
      (oaiCube n).Adj (cubeVertexEquiv n u) (cubeVertexEquiv n v) := by
  have hbit : ∀ x y : Fin 2, x ≠ y ↔ fin2ToBool x ≠ fin2ToBool y := by decide
  have hfilt : (Finset.univ.filter fun i : Fin n => u i ≠ v i) =
      Finset.univ.filter fun i : Fin n => cubeVertexEquiv n u i ≠ cubeVertexEquiv n v i := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hbit (u i) (v i)
  change (Finset.univ.filter fun i : Fin n => u i ≠ v i).card = 1 ↔
    hammingDist (cubeVertexEquiv n u) (cubeVertexEquiv n v) = 1
  rw [hfilt]
  rfl

private theorem cubeRamseyBound_of_linear
    (h : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (oaiRamseyNumber (oaiCube n) : ℝ) ≤ C * (2 : ℝ) ^ n) :
    OMA.S_erdos_181.cubeRamseyBound := by
  obtain ⟨Cr, hCr, hbound⟩ := h
  let C : ℕ := max 1 ⌈Cr⌉₊
  have hCpos : 0 < C := lt_of_lt_of_le (by omega) (le_max_left _ _)
  have hCrle : Cr ≤ (C : ℝ) := le_trans (Nat.le_ceil Cr) (by exact_mod_cast le_max_right 1 ⌈Cr⌉₊)
  refine ⟨C, 0, hCpos, ?_⟩
  intro n _ c hc
  have hleR : (oaiRamseyNumber (oaiCube n) : ℝ) ≤ ((C * 2 ^ n : ℕ) : ℝ) := by
    calc
      (oaiRamseyNumber (oaiCube n) : ℝ) ≤ Cr * (2 : ℝ) ^ n := hbound n
      _ ≤ (C : ℝ) * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hCrle (by positivity)
      _ = ((C * 2 ^ n : ℕ) : ℝ) := by push_cast; ring
  have hle : oaiRamseyNumber (oaiCube n) ≤ C * 2 ^ n := by exact_mod_cast hleR
  let M₀ := oaiRamseyNumber (oaiCube n)
  let G : SimpleGraph (Fin M₀) := {
    Adj i j := i ≠ j ∧ c (Fin.castLE hle i) (Fin.castLE hle j) = true
    symm := ⟨fun {i j} ⟨hij, hcij⟩ => ⟨hij.symm, by rw [hc]; exact hcij⟩⟩
    loopless := ⟨fun i ⟨hii, _⟩ => hii rfl⟩
  }
  rcases (oaiRamseyNumber_spec (oaiCube n)).2 G with ⟨⟨g⟩⟩ | ⟨⟨g⟩⟩
  · refine ⟨fun v => Fin.castLE hle (g (cubeVertexEquiv n v)), ?_, true, ?_⟩
    · intro u v huv
      exact (cubeVertexEquiv n).injective (g.injective (Fin.castLE_injective hle huv))
    · intro u v huv
      have hadj : (oaiCube n).Adj (cubeVertexEquiv n u) (cubeVertexEquiv n v) :=
        (cubeAdjacent_iff_oaiCube_adj n u v).mp huv
      exact (g.toHom.map_rel hadj).2
  · refine ⟨fun v => Fin.castLE hle (g (cubeVertexEquiv n v)), ?_, false, ?_⟩
    · intro u v huv
      exact (cubeVertexEquiv n).injective (g.injective (Fin.castLE_injective hle huv))
    · intro u v huv
      have hadj : (oaiCube n).Adj (cubeVertexEquiv n u) (cubeVertexEquiv n v) :=
        (cubeAdjacent_iff_oaiCube_adj n u v).mp huv
      have hgc := g.toHom.map_rel hadj
      have hne : g (cubeVertexEquiv n u) ≠ g (cubeVertexEquiv n v) := hgc.1
      have hnot : ¬ (g (cubeVertexEquiv n u) ≠ g (cubeVertexEquiv n v) ∧
          c (Fin.castLE hle (g (cubeVertexEquiv n u)))
            (Fin.castLE hle (g (cubeVertexEquiv n v))) = true) := hgc.2
      cases hb : c (Fin.castLE hle (g (cubeVertexEquiv n u)))
          (Fin.castLE hle (g (cubeVertexEquiv n v))) with
      | false => rfl
      | true => exact False.elim (hnot ⟨hne, hb⟩)

/-! ## Hypotheses H1 and H2 -/

/-- Part B (Sections 3-11): every bad sequence admits a trimmed stage with initial discrepancy,
deep linear-width discrepancy, and eventual absence of cluster witnesses. -/
def H1 : Prop :=
 let law {M} (μ : Fin M → ℝ) := (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1
 let supp {M} (μ : Fin M → ℝ) (A : Finset (Fin M)) := ∀ x ∉ A, μ x = 0
 let wle {M} (μ : Fin M → ℝ) (w : ℝ) := ∀ x, μ x ≤ Real.exp w / M
 let hit {M} (E : Fin M → Fin M → Prop) (c : Bool) (x y : Fin M) : ℝ := if (if c then E x y else ¬ E x y) then 1 else 0
 let disc {N} (E : Fin N → Fin N → Prop) (X Y : Finset (Fin N)) (wS wL e : ℝ) :=
  ∀ c : Bool, ∀ μ ν, law μ → law ν → supp μ X → supp ν Y →
   (wle μ wL ∧ wle ν wS ∨ wle μ wS ∧ wle ν wL) → |∑ x, ∑ y, μ x * ν y * hit E c x y - 1 / 2| ≤ e
 let bad (d N : ℕ → ℕ) (E : ∀ k, Fin (N k) → Fin (N k) → Prop) :=
  Tendsto d atTop atTop ∧ Tendsto (fun k => (N k : ℝ) / 2 ^ d k) atTop atTop ∧ (∀ k, 0 < N k ∧ N k ≤ d k * 2 ^ d k) ∧
  ∀ k, ∀ c : Bool, ¬ ∃ f : CubeVertex (d k) → Fin (N k) × Bool, Function.Injective f ∧
   ∀ u v, cubeAdjacent (d k) u v → (f u).2 ≠ (f v).2 ∧
    hit (E k) c (if (f u).2 then (f v).1 else (f u).1) (if (f u).2 then (f u).1 else (f v).1) = 1
 ∀ d N E, bad d N E → ∃ d' N' E', ∃ X Y : ∀ k, Finset (Fin (N' k)), ∃ η0 : ℝ,
  bad d' N' E' ∧ Tendsto (fun k => ((X k)ᶜ.card + (Y k)ᶜ.card : ℝ) / N' k) atTop (𝓝 0) ∧ 0 < η0 ∧
  (∀ᶠ k in atTop, let n := (d' k : ℝ); disc (E' k) (X k) (Y k) (n ^ η0) (n ^ η0) (n ^ (-η0))) ∧
  (∀ ε > (0 : ℝ), ∃ x > (0 : ℝ), ∃ α > (0 : ℝ),
   ∀ᶠ k in atTop, let n := (d' k : ℝ); disc (E' k) (X k) (Y k) (n ^ x) (α * n) (n ^ (-1 + ε))) ∧
  ∀ ζ δ : ℚ, 0 < ζ → 0 < δ → let t := (δ : ℝ); t < min η0 (min (ζ : ℝ) 1) / 2000 →
   ∀ c o : Bool, ∀ᶠ k in atTop, let Xo := if o then Y k else X k; let Yo := if o then X k else Y k
   let Eo := if o then fun x y => E' k y x else E' k; let n := (d' k : ℝ)
   ¬ ∃ m, ∃ μ, ∃ lam : Fin m → ℝ, ∃ D : Fin m → Fin (N' k) → ℝ, law μ ∧ (∀ j, law (D j)) ∧ supp μ Xo ∧
    (∀ j, supp (D j) Yo) ∧ law lam ∧ wle μ (n ^ t) ∧ wle (fun y => ∑ j, lam j * D j y) (n ^ t) ∧
    (∀ j y, D j y ≤ Real.exp (-(n ^ (ζ : ℝ)))) ∧
    ∀ j y y', 0 < D j y → 0 < D j y' → 1 / 4 + n ^ (-t) ≤ ∑ x, μ x * hit Eo c x y * hit Eo c x y'

/-- Part C (Sections 12-18): no trimmed counterexample stage can satisfy initial discrepancy,
deep linear-width discrepancy, and eventual absence of cluster witnesses simultaneously. -/
def H2 : Prop :=
 let law {M} (μ : Fin M → ℝ) := (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1
 let supp {M} (μ : Fin M → ℝ) (A : Finset (Fin M)) := ∀ x ∉ A, μ x = 0
 let wle {M} (μ : Fin M → ℝ) (w : ℝ) := ∀ x, μ x ≤ Real.exp w / M
 let hit {M} (E : Fin M → Fin M → Prop) (c : Bool) (x y : Fin M) : ℝ := if (if c then E x y else ¬ E x y) then 1 else 0
 let disc {N} (E : Fin N → Fin N → Prop) (X Y : Finset (Fin N)) (wS wL e : ℝ) :=
  ∀ c : Bool, ∀ μ ν, law μ → law ν → supp μ X → supp ν Y →
   (wle μ wL ∧ wle ν wS ∨ wle μ wS ∧ wle ν wL) → |∑ x, ∑ y, μ x * ν y * hit E c x y - 1 / 2| ≤ e
 ∀ d N : ℕ → ℕ, ∀ (E : ∀ k, Fin (N k) → Fin (N k) → Prop) (X Y : ∀ k, Finset (Fin (N k))), ∀ η0 : ℝ,
  Tendsto d atTop atTop → Tendsto (fun k => (N k : ℝ) / 2 ^ d k) atTop atTop → (∀ k, 0 < N k ∧ N k ≤ d k * 2 ^ d k) →
  (∀ k, ∀ c : Bool, ¬ ∃ f : CubeVertex (d k) → Fin (N k) × Bool, Function.Injective f ∧
   ∀ u v, cubeAdjacent (d k) u v → (f u).2 ≠ (f v).2 ∧
    hit (E k) c (if (f u).2 then (f v).1 else (f u).1) (if (f u).2 then (f u).1 else (f v).1) = 1) →
  Tendsto (fun k => ((X k)ᶜ.card + (Y k)ᶜ.card : ℝ) / N k) atTop (𝓝 0) → 0 < η0 →
  (∀ᶠ k in atTop, let n := (d k : ℝ); disc (E k) (X k) (Y k) (n ^ η0) (n ^ η0) (n ^ (-η0))) →
  (∀ ε > (0 : ℝ), ∃ x > (0 : ℝ), ∃ α > (0 : ℝ),
   ∀ᶠ k in atTop, let n := (d k : ℝ); disc (E k) (X k) (Y k) (n ^ x) (α * n) (n ^ (-1 + ε))) →
  (∀ ζ δ : ℚ, 0 < ζ → 0 < δ → let t := (δ : ℝ); t < min η0 (min (ζ : ℝ) 1) / 2000 → ∀ c o : Bool, ∀ᶠ k in atTop,
   let Xo := if o then Y k else X k; let Yo := if o then X k else Y k
   let Eo := if o then fun x y => E k y x else E k; let n := (d k : ℝ)
   ¬ ∃ m, ∃ μ, ∃ lam : Fin m → ℝ, ∃ D : Fin m → Fin (N k) → ℝ, law μ ∧ (∀ j, law (D j)) ∧ supp μ Xo ∧
    (∀ j, supp (D j) Yo) ∧ law lam ∧ wle μ (n ^ t) ∧ wle (fun y => ∑ j, lam j * D j y) (n ^ t) ∧
    (∀ j y, D j y ≤ Real.exp (-(n ^ (ζ : ℝ)))) ∧
    ∀ j y y', 0 < D j y → 0 < D j y' → 1 / 4 + n ^ (-t) ≤ ∑ x, μ x * hit Eo c x y * hit Eo c x y') → False

theorem main : H1 → H2 → type_of% @OMA.S_erdos_181.main := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  by_contra htarget
  have hnot : ¬ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (oaiRamseyNumber (oaiCube n) : ℝ) ≤ C * (2 : ℝ) ^ n :=
    fun hlin => htarget (cubeRamseyBound_of_linear hlin)
  obtain ⟨d, N, E, hd, hratio, hpos, hle, hno⟩ := counterexample_sequence_of_not_linear hnot
  have hbad : Tendsto d atTop atTop ∧ Tendsto (fun k => (N k : ℝ) / 2 ^ d k) atTop atTop ∧
      (∀ k, 0 < N k ∧ N k ≤ d k * 2 ^ d k) ∧
      ∀ (k : ℕ) (c : Bool), ¬ ∃ f : CubeVertex (d k) → Fin (N k) × Bool, Function.Injective f ∧
        ∀ u v, cubeAdjacent (d k) u v → (f u).2 ≠ (f v).2 ∧
          (if (if c then E k (if (f u).2 then (f v).1 else (f u).1) (if (f u).2 then (f u).1 else (f v).1)
            else ¬ E k (if (f u).2 then (f v).1 else (f u).1) (if (f u).2 then (f u).1 else (f v).1))
              then (1 : ℝ) else 0) = 1 := by
    refine ⟨hd, hratio, fun k => ⟨hpos k, hle k⟩, ?_⟩
    intro k c ⟨f, hfinj, hfadj⟩
    let toSum : Fin (N k) × Bool → Fin (N k) ⊕ Fin (N k) :=
      fun p => if p.2 then Sum.inr p.1 else Sum.inl p.1
    have htoSum : Function.Injective toSum := by
      rintro ⟨p1, p2⟩ ⟨q1, q2⟩ hpq
      cases p2 <;> cases q2 <;> simp only [toSum] at hpq
      · cases hpq; rfl
      · cases hpq
      · cases hpq
      · cases hpq; rfl
    let g : OAICubeVertex (d k) → Fin (N k) ⊕ Fin (N k) :=
      fun v => toSum (f ((cubeVertexEquiv (d k)).symm v))
    have hginj : Function.Injective g :=
      htoSum.comp (hfinj.comp (cubeVertexEquiv (d k)).symm.injective)
    have hgcopy : ∀ u v, (oaiCube (d k)).Adj u v →
        (crossGraph (fun x y => if c then E k x y else ¬ E k x y)).Adj (g u) (g v) := by
      intro u v huv
      let u' := (cubeVertexEquiv (d k)).symm u
      let v' := (cubeVertexEquiv (d k)).symm v
      have huv' : cubeAdjacent (d k) u' v' := by
        rw [cubeAdjacent_iff_oaiCube_adj]
        simpa [u', v'] using huv
      obtain ⟨hside, hhit⟩ := hfadj u' v' huv'
      dsimp [g, toSum]
      cases hu : (f u').2 <;> cases hv : (f v').2
      · exact False.elim (hside (hu.trans hv.symm))
      · change (if c then E k (f u').1 (f v').1 else ¬ E k (f u').1 (f v').1)
        simp only [hu] at hhit
        by_contra hneg
        simp [hneg] at hhit
      · change (if c then E k (f v').1 (f u').1 else ¬ E k (f v').1 (f u').1)
        simp only [hu] at hhit
        by_contra hneg
        simp [hneg] at hhit
      · exact False.elim (hside (hu.trans hv.symm))
    have hcopy : Nonempty ((oaiCube (d k)).Copy
        (crossGraph (fun x y => if c then E k x y else ¬ E k x y))) :=
      ⟨{ toHom := { toFun := g, map_rel' := @hgcopy }, injective' := hginj }⟩
    cases c with
    | true => exact (hno k).1 hcopy
    | false => exact (hno k).2 hcopy
  obtain ⟨d', N', E', X, Y, η0, ⟨hd', hratio', hbounds', hno'⟩, hsmall, hη0, hInit, hDeep, hClu⟩ :=
    h1 d N E hbad
  exact h2 d' N' E' X Y η0 hd' hratio' hbounds' hno' hsmall hη0 hInit hDeep hClu

end OMA.R_erdos_181_R1
