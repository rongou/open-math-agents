import OMAReductions.R_Erdos128_erdos_128_R2_H3_R2

/-!
# Reduction Erdos128.erdos_128.R2.H3.R2.H1.R1 of step Erdos128.erdos_128.R2.H3.R2.H1

Splits regular low-minimum-degree counterexamples (`3 * k <= n`) to Erdős Problem 128 into:
- `H1`: 3-colorable regular candidates, forced to satisfy `6 * n < 25 * k` (`3 * n ^ 2 < 25 * m`),
  proved via the 2-blowup `H = G(2)`, regularity edge balance `2 * e(A, C) = (N - 2 * #B) * K`,
  and averaging half-sets `A ∪ T` with `#T = N / 2 - #A` over subsets of `C`.
- `H2`: non-3-colorable regular candidates, forced to satisfy `473 * n < 2500 * k`
  (`473 * n ^ 2 < 5000 * m`), proved via exact finite-`N` Order-5 Flag Algebra pure-LP
  certificates on `G(2)` over `[187/1000, 377/2000]` and `[377/2000, 473/2500]` using rational
  Bernstein subdivisions and exact `S_5` averaging over all `W ^ 5` tuples.
-/

-- Reduction Erdos128.erdos_128.R2.H3.R2.H1.R1 of step Erdos128.erdos_128.R2.H3.R2.H1
-- Credit: @horobeanu

namespace OMA.R_Erdos128_erdos_128_R2_H3_R2_H1_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let m := G.edgeSet.ncard
    let d := fun v => (G.neighborSet v).ncard
    12 ≤ n → 9351*n^2 < 100000*m → 500000*m < 99999*n^2 → 3*n^2 < 25*m →
    G.Colorable 3 →
    (∀ I : Set V, G.IsIndepSet I → 5*I.ncard < 2*n) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∃ a b c d e : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
      c ≠ d ∧ c ≠ e ∧ d ≠ e ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
    (∃ a b c d : V, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d) →
    (∃ k : ℕ, (∀ v, d v = k) ∧ 3*k ≤ n ∧ 6*n < 25*k ∧
      2315950*k^2 + 191929*n^2 < 2061450*m + 428650*n*k) →
    (∀ S : Set V, 2*S.ncard+1 ≥ n → 50*(G.induce S).edgeSet.ncard > n^2) → ¬ G.CliqueFree 3

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let m := G.edgeSet.ncard
    let d := fun v => (G.neighborSet v).ncard
    12 ≤ n → 9351*n^2 < 100000*m → 500000*m < 99999*n^2 → 473*n^2 < 5000*m →
    ¬ G.Colorable 3 →
    (∀ I : Set V, G.IsIndepSet I → 5*I.ncard < 2*n) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∃ a b c d e : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
      c ≠ d ∧ c ≠ e ∧ d ≠ e ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
    (∃ a b c d : V, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d) →
    (∃ k : ℕ, (∀ v, d v = k) ∧ 3*k ≤ n ∧ 473*n < 2500*k ∧
      2315950*k^2 + 191929*n^2 < 2061450*m + 428650*n*k) →
    (∀ S : Set V, 2*S.ncard+1 ≥ n → 50*(G.induce S).edgeSet.ncard > n^2) → ¬ G.CliqueFree 3

open Finset SimpleGraph

private lemma handshake_regular {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hdeg : ∀ v : V, (G.neighborSet v).ncard = k) :
    2 * G.edgeSet.ncard = Fintype.card V * k := by
  classical
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hedge : G.edgeSet.ncard = #G.edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  have hdeg' : ∀ v : V, G.degree v = k := fun v => by
    rw [← hdeg v, SimpleGraph.degree, SimpleGraph.neighborFinset_def]
    exact (Set.ncard_eq_toFinset_card' _).symm
  simp only [hdeg', Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  omega

private lemma sum_adj_eq_two_mul_edges {W : Type} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] :
    ∑ u : W, ∑ v : W, (if H.Adj u v then (1 : ℚ) else 0) = 2 * (H.edgeSet.ncard : ℚ) := by
  classical
  have hsum := H.sum_degrees_eq_twice_card_edges
  have hedge : H.edgeSet.ncard = #H.edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  have hnat : ∑ u : W, ∑ v : W, (if H.Adj u v then (1 : ℕ) else 0) = 2 * H.edgeSet.ncard := by
    rw [hedge, ← hsum]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_boole, Nat.cast_id]
    simp only [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
    congr 1
    ext v
    simp [Set.mem_toFinset]
  exact_mod_cast hnat

private lemma sum_adj_induce_finset {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (S : Finset W) :
    ∑ u ∈ S, ∑ v ∈ S, (if H.Adj u v then (1 : ℚ) else 0) =
      2 * ((H.induce (S : Set W)).edgeSet.ncard : ℚ) := by
  classical
  have h2 := OMA.R_Erdos128_erdos_128_R2.two_mul_induce_edgeSet_ncard H S
  have hnat : ∑ u ∈ S, ∑ v ∈ S, (if H.Adj u v then (1 : ℕ) else 0) =
      2 * (H.induce (S : Set W)).edgeSet.ncard := by
    rw [h2]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_boole, Nat.cast_id, Finset.card_filter]
  exact_mod_cast hnat

private lemma sum_adj_one_add_sign_mul {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (r : W → ℤ) (hr : ∀ w : W, r w = 1 ∨ r w = -1) :
    let S₁ := Finset.univ.filter (fun w => r w = -1)
    let S₂ := Finset.univ.filter (fun w => r w = 1)
    Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = Finset.univ ∧
    (∑ u : W, ∑ v : W, ((r u * r v : ℤ) : ℚ)) = ((#S₂ : ℚ) - (#S₁ : ℚ)) ^ 2 ∧
    (∑ u : W, ∑ v : W, (if H.Adj u v then (1 + (r u * r v : ℤ) : ℚ) else 0)) =
      4 * (((H.induce (S₁ : Set W)).edgeSet.ncard : ℚ) + ((H.induce (S₂ : Set W)).edgeSet.ncard : ℚ)) := by
  classical
  intro S₁ S₂
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_filter.mp hx1).2
    have h2 := (Finset.mem_filter.mp hx2).2
    omega
  have hunion : S₁ ∪ S₂ = Finset.univ := by
    ext x
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (hr x).symm
  have hsum1 : ∑ w : W, ((r w : ℤ) : ℚ) = (#S₂ : ℚ) - (#S₁ : ℚ) := by
    have hsplit : Finset.univ = S₂ ∪ S₁ := by rw [Finset.union_comm, hunion]
    have hs : ∑ w : W, ((r w : ℤ) : ℚ) =
        ∑ w ∈ S₂, ((r w : ℤ) : ℚ) + ∑ w ∈ S₁, ((r w : ℤ) : ℚ) := by
      conv_lhs => rw [hsplit]
      exact Finset.sum_union hdisj.symm
    rw [hs]
    have hs2 : ∑ w ∈ S₂, ((r w : ℤ) : ℚ) = (#S₂ : ℚ) := by
      calc ∑ w ∈ S₂, ((r w : ℤ) : ℚ) = ∑ _w ∈ S₂, (1 : ℚ) := by
            apply Finset.sum_congr rfl; intro w hw; simp [(Finset.mem_filter.mp hw).2]
        _ = (#S₂ : ℚ) := by simp
    have hs1 : ∑ w ∈ S₁, ((r w : ℤ) : ℚ) = -(#S₁ : ℚ) := by
      calc ∑ w ∈ S₁, ((r w : ℤ) : ℚ) = ∑ _w ∈ S₁, (-1 : ℚ) := by
            apply Finset.sum_congr rfl; intro w hw; simp [(Finset.mem_filter.mp hw).2]
        _ = -(#S₁ : ℚ) := by simp
    rw [hs2, hs1]; ring
  have hquad : ∑ u : W, ∑ v : W, ((r u * r v : ℤ) : ℚ) = ((#S₂ : ℚ) - (#S₁ : ℚ)) ^ 2 := by
    calc ∑ u : W, ∑ v : W, ((r u * r v : ℤ) : ℚ)
        = ∑ u : W, ((r u : ℤ) : ℚ) * ∑ v : W, ((r v : ℤ) : ℚ) := by
          apply Finset.sum_congr rfl; intro u _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; push_cast; ring
      _ = (∑ u : W, ((r u : ℤ) : ℚ)) * (∑ v : W, ((r v : ℤ) : ℚ)) := by rw [← Finset.sum_mul]
      _ = ((#S₂ : ℚ) - (#S₁ : ℚ)) ^ 2 := by rw [hsum1]; ring
  have hterm : ∀ u v : W,
      (if H.Adj u v then (1 + (r u * r v : ℤ) : ℚ) else 0) =
        (if u ∈ S₁ then (if v ∈ S₁ then (if H.Adj u v then (2 : ℚ) else 0) else 0) else 0) +
        (if u ∈ S₂ then (if v ∈ S₂ then (if H.Adj u v then (2 : ℚ) else 0) else 0) else 0) := by
    intro u v
    rcases hr u with hu | hu <;> rcases hr v with hv | hv <;> by_cases hadj : H.Adj u v
    all_goals
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, hu, hv, hadj, if_true, if_false]
      norm_num
  have hedges : ∑ u : W, ∑ v : W, (if H.Adj u v then (1 + (r u * r v : ℤ) : ℚ) else 0) =
      4 * (((H.induce (S₁ : Set W)).edgeSet.ncard : ℚ) + ((H.induce (S₂ : Set W)).edgeSet.ncard : ℚ)) := by
    have hpull1 : ∀ S : Finset W, ∀ u : W,
        (∑ v : W, if u ∈ S then (if v ∈ S then (if H.Adj u v then (2 : ℚ) else 0) else 0) else 0) =
          if u ∈ S then ∑ v : W, (if v ∈ S then (if H.Adj u v then (2 : ℚ) else 0) else 0) else 0 :=
      fun S u => by split_ifs <;> simp
    simp_rw [hterm, Finset.sum_add_distrib, hpull1, Finset.sum_ite_mem, Finset.univ_inter]
    have hs1 : ∑ u ∈ S₁, ∑ v ∈ S₁, (if H.Adj u v then (2 : ℚ) else 0) =
        2 * ∑ u ∈ S₁, ∑ v ∈ S₁, (if H.Adj u v then (1 : ℚ) else 0) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; by_cases hadj : H.Adj u v <;> simp [hadj]
    have hs2 : ∑ u ∈ S₂, ∑ v ∈ S₂, (if H.Adj u v then (2 : ℚ) else 0) =
        2 * ∑ u ∈ S₂, ∑ v ∈ S₂, (if H.Adj u v then (1 : ℚ) else 0) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; by_cases hadj : H.Adj u v <;> simp [hadj]
    rw [hs1, hs2, sum_adj_induce_finset, sum_adj_induce_finset]
    ring
  exact ⟨hdisj, hunion, hquad, hedges⟩

private lemma card_powersetCard_filter_mem {W : Type} [DecidableEq W]
    (S : Finset W) (t : ℕ) (ht : 1 ≤ t) (y : W) (hy : y ∈ S) :
    #((S.powersetCard t).filter (fun T => y ∈ T)) = (#S - 1).choose (t - 1) := by
  have hbij : #((S.powersetCard t).filter (fun T => y ∈ T)) = #((S.erase y).powersetCard (t - 1)) := by
    refine Finset.card_bij (fun T _ => T.erase y) ?_ ?_ ?_
    · intro T hT
      obtain ⟨hT1, hyT⟩ := Finset.mem_filter.mp hT
      obtain ⟨hTS, hTc⟩ := Finset.mem_powersetCard.mp hT1
      exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase y hTS,
        by rw [Finset.card_erase_of_mem hyT, hTc]⟩
    · intro T₁ hT₁ T₂ hT₂ heq
      have hy₁ := (Finset.mem_filter.mp hT₁).2
      have hy₂ := (Finset.mem_filter.mp hT₂).2
      rw [← Finset.insert_erase hy₁, ← Finset.insert_erase hy₂, heq]
    · intro U hU
      obtain ⟨hUS, hUc⟩ := Finset.mem_powersetCard.mp hU
      have hyU : y ∉ U := fun h => (Finset.mem_erase.mp (hUS h)).1 rfl
      refine ⟨insert y U, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.mem_insert_self y U⟩,
        Finset.erase_insert hyU⟩
      · exact Finset.insert_subset_iff.mpr ⟨hy, hUS.trans (Finset.erase_subset y S)⟩
      · rw [Finset.card_insert_of_notMem hyU, hUc]; omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hy]

private lemma card_powersetCard_filter_mem2 {W : Type} [DecidableEq W]
    (S : Finset W) (t : ℕ) (x y : W) (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    #((S.powersetCard t).filter (fun T => x ∈ T ∧ y ∈ T)) =
      if 2 ≤ t then (#S - 2).choose (t - 2) else 0 := by
  split_ifs with ht
  · have hbij : #((S.powersetCard t).filter (fun T => x ∈ T ∧ y ∈ T)) =
        #(((S.erase x).erase y).powersetCard (t - 2)) := by
      refine Finset.card_bij (fun T _ => (T.erase x).erase y) ?_ ?_ ?_
      · intro T hT
        obtain ⟨hT1, hxT, hyT⟩ := Finset.mem_filter.mp hT
        obtain ⟨hTS, hTc⟩ := Finset.mem_powersetCard.mp hT1
        refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase y (Finset.erase_subset_erase x hTS), ?_⟩
        have hyTx : y ∈ T.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hyT⟩
        rw [Finset.card_erase_of_mem hyTx, Finset.card_erase_of_mem hxT, hTc]; omega
      · intro T₁ hT₁ T₂ hT₂ heq
        obtain ⟨_, hx₁, hy₁⟩ := Finset.mem_filter.mp hT₁
        obtain ⟨_, hx₂, hy₂⟩ := Finset.mem_filter.mp hT₂
        have hy₁' : y ∈ T₁.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy₁⟩
        have hy₂' : y ∈ T₂.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy₂⟩
        have hstep : T₁.erase x = T₂.erase x := by
          rw [← Finset.insert_erase hy₁', ← Finset.insert_erase hy₂', heq]
        rw [← Finset.insert_erase hx₁, ← Finset.insert_erase hx₂, hstep]
      · intro U hU
        obtain ⟨hUS, hUc⟩ := Finset.mem_powersetCard.mp hU
        have hyU : y ∉ U := fun h => (Finset.mem_erase.mp (hUS h)).1 rfl
        have hxU : x ∉ insert y U := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨hxy, fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hUS h)).2).1 rfl⟩
        refine ⟨insert x (insert y U), Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
        · refine Finset.insert_subset_iff.mpr ⟨hx, Finset.insert_subset_iff.mpr ⟨hy, ?_⟩⟩
          exact hUS.trans ((Finset.erase_subset y _).trans (Finset.erase_subset x S))
        · rw [Finset.card_insert_of_notMem hxU, Finset.card_insert_of_notMem hyU, hUc]; omega
        · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
        · rw [Finset.erase_insert hxU, Finset.erase_insert hyU]
    have hySx : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
    have hsub : #S - 1 - 1 = #S - 2 := by omega
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hySx, Finset.card_erase_of_mem hx, hsub]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro T hT ⟨hxT, hyT⟩
    have hTc := (Finset.mem_powersetCard.mp hT).2
    have h2 : 1 < #T := Finset.one_lt_card.mpr ⟨x, hxT, y, hyT, hxy⟩
    omega

private lemma succ_mul_choose_aux :
    ∀ n k : ℕ, (n + 1) * n.choose k = (k + 1) * (n + 1).choose (k + 1) := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
  | succ n ih =>
    intro k
    cases k with
    | zero => simp [Nat.choose_one_right]
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      have h3 : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) := Nat.choose_succ_succ n k
      have h4 : (n + 2).choose (k + 2) = (n + 1).choose (k + 1) + (n + 1).choose (k + 2) := Nat.choose_succ_succ (n + 1) (k + 1)
      nlinarith

private lemma nat_mul_choose_pred (b t : ℕ) (hb : 1 ≤ b) (ht : 1 ≤ t) :
    b * (b - 1).choose (t - 1) = t * b.choose t := by
  have h := succ_mul_choose_aux (b - 1) (t - 1)
  rwa [Nat.sub_add_cancel hb, Nat.sub_add_cancel ht] at h

private lemma nat_mul_choose_pred2 (b t : ℕ) (hb : 2 ≤ b) (ht : 2 ≤ t) :
    b * (b - 1) * (b - 2).choose (t - 2) = t * (t - 1) * b.choose t := by
  have h1 := nat_mul_choose_pred (b - 1) (t - 1) (by omega) (by omega)
  have h2 := nat_mul_choose_pred b t (by omega) (by omega)
  have hsb : b - 1 - 1 = b - 2 := by omega
  have hst : t - 1 - 1 = t - 2 := by omega
  rw [hsb, hst] at h1
  calc b * (b - 1) * (b - 2).choose (t - 2)
      = b * ((b - 1) * (b - 2).choose (t - 2)) := by ring
    _ = b * ((t - 1) * (b - 1).choose (t - 1)) := by rw [h1]
    _ = (t - 1) * (b * (b - 1).choose (t - 1)) := by ring
    _ = (t - 1) * (t * b.choose t) := by rw [h2]
    _ = t * (t - 1) * b.choose t := by ring

private lemma powersetCard_union_induce_sum {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (S₁ S₂ : Finset W) (hdisj : Disjoint S₁ S₂)
    (t : ℕ) (ht1 : 1 ≤ t) (_ht2 : t ≤ #S₂) :
    let e₁ := (H.induce (S₁ : Set W)).edgeSet.ncard
    let e₂ := (H.induce (S₂ : Set W)).edgeSet.ncard
    let e_cross : ℚ := ∑ x ∈ S₁, ∑ y ∈ S₂, (if H.Adj x y then 1 else 0)
    ∑ T ∈ S₂.powersetCard t, 2 * ((H.induce ((S₁ ∪ T : Finset W) : Set W)).edgeSet.ncard : ℚ) =
      ((#S₂).choose t : ℚ) * (2 * (e₁ : ℚ)) +
      (((#S₂ - 1).choose (t - 1) : ℕ) : ℚ) * (2 * e_cross) +
      (if 2 ≤ t then (((#S₂ - 2).choose (t - 2) : ℕ) : ℚ) else 0) * (2 * (e₂ : ℚ)) := by
  classical
  intro e₁ e₂ e_cross
  have hperT : ∀ T ∈ S₂.powersetCard t,
      (2 * ((H.induce ((S₁ ∪ T : Finset W) : Set W)).edgeSet.ncard : ℚ)) =
        2 * (e₁ : ℚ) + 2 * (∑ x ∈ S₁, ∑ y ∈ T, (if H.Adj x y then (1 : ℚ) else 0)) +
        ∑ x ∈ T, ∑ y ∈ T, (if H.Adj x y then (1 : ℚ) else 0) := by
    intro T hT
    have hTS₂ : T ⊆ S₂ := (Finset.mem_powersetCard.mp hT).1
    have hdisjT : Disjoint S₁ T := hdisj.mono_right hTS₂
    rw [← sum_adj_induce_finset H (S₁ ∪ T)]
    have houter : ∀ f : W → ℚ, ∑ x ∈ S₁ ∪ T, f x = (∑ x ∈ S₁, f x) + ∑ x ∈ T, f x :=
      fun f => Finset.sum_union hdisjT
    simp_rw [houter, Finset.sum_add_distrib]
    have hsym : ∑ x ∈ T, ∑ y ∈ S₁, (if H.Adj x y then (1 : ℚ) else 0) =
        ∑ x ∈ S₁, ∑ y ∈ T, (if H.Adj x y then (1 : ℚ) else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _; simp only [H.adj_comm]
    rw [sum_adj_induce_finset H S₁, hsym]
    ring
  rw [Finset.sum_congr rfl hperT]
  simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
  have hcross : ∑ T ∈ S₂.powersetCard t, 2 * ∑ x ∈ S₁, ∑ y ∈ T, (if H.Adj x y then (1 : ℚ) else 0) =
      (((#S₂ - 1).choose (t - 1) : ℕ) : ℚ) * (2 * e_cross) := by
    rw [← Finset.mul_sum]
    have hs : ∑ T ∈ S₂.powersetCard t, ∑ x ∈ S₁, ∑ y ∈ T, (if H.Adj x y then (1 : ℚ) else 0) =
        (((#S₂ - 1).choose (t - 1) : ℕ) : ℚ) * e_cross := by
      calc ∑ T ∈ S₂.powersetCard t, ∑ x ∈ S₁, ∑ y ∈ T, (if H.Adj x y then (1 : ℚ) else 0)
          = ∑ T ∈ S₂.powersetCard t, ∑ x ∈ S₁, ∑ y ∈ S₂,
              (if y ∈ T then (if H.Adj x y then (1 : ℚ) else 0) else 0) := by
            apply Finset.sum_congr rfl; intro T hT
            have hTS₂ := (Finset.mem_powersetCard.mp hT).1
            apply Finset.sum_congr rfl; intro x _
            rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hTS₂]
        _ = ∑ x ∈ S₁, ∑ y ∈ S₂, ∑ T ∈ S₂.powersetCard t,
              (if y ∈ T then (if H.Adj x y then (1 : ℚ) else 0) else 0) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro x _; exact Finset.sum_comm
        _ = ∑ x ∈ S₁, ∑ y ∈ S₂, (((#S₂ - 1).choose (t - 1) : ℕ) : ℚ) * (if H.Adj x y then (1 : ℚ) else 0) := by
            apply Finset.sum_congr rfl; intro x _
            apply Finset.sum_congr rfl; intro y hy
            by_cases hadj : H.Adj x y
            · simp only [hadj, if_true]
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
                card_powersetCard_filter_mem S₂ t ht1 y hy, mul_one]
            · simp [hadj]
        _ = (((#S₂ - 1).choose (t - 1) : ℕ) : ℚ) * e_cross := by
            simp_rw [← Finset.mul_sum, e_cross]
    rw [hs]; ring
  have hS2 : ∑ T ∈ S₂.powersetCard t, ∑ x ∈ T, ∑ y ∈ T, (if H.Adj x y then (1 : ℚ) else 0) =
      (if 2 ≤ t then (((#S₂ - 2).choose (t - 2) : ℕ) : ℚ) else 0) * (2 * (e₂ : ℚ)) := by
    calc ∑ T ∈ S₂.powersetCard t, ∑ x ∈ T, ∑ y ∈ T, (if H.Adj x y then (1 : ℚ) else 0)
        = ∑ T ∈ S₂.powersetCard t, ∑ x ∈ S₂, ∑ y ∈ S₂,
            (if x ∈ T ∧ y ∈ T then (if H.Adj x y then (1 : ℚ) else 0) else 0) := by
          apply Finset.sum_congr rfl; intro T hT
          have hTS₂ := (Finset.mem_powersetCard.mp hT).1
          calc ∑ x ∈ T, ∑ y ∈ T, (if H.Adj x y then (1 : ℚ) else 0)
              = ∑ x ∈ T, ∑ y ∈ S₂, (if y ∈ T then (if H.Adj x y then (1 : ℚ) else 0) else 0) := by
                apply Finset.sum_congr rfl; intro x _
                symm; rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hTS₂]
            _ = ∑ x ∈ S₂, ∑ y ∈ S₂, (if x ∈ T then (if y ∈ T then (if H.Adj x y then (1 : ℚ) else 0) else 0) else 0) := by
                have hpull : ∀ x : W,
                    (∑ y ∈ S₂, if x ∈ T then (if y ∈ T then (if H.Adj x y then (1 : ℚ) else 0) else 0) else 0) =
                      if x ∈ T then ∑ y ∈ S₂, (if y ∈ T then (if H.Adj x y then (1 : ℚ) else 0) else 0) else 0 :=
                  fun x => by split_ifs <;> simp
                simp_rw [hpull]
                symm; rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hTS₂]
            _ = ∑ x ∈ S₂, ∑ y ∈ S₂, (if x ∈ T ∧ y ∈ T then (if H.Adj x y then (1 : ℚ) else 0) else 0) := by
                apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _
                by_cases hx : x ∈ T <;> by_cases hy : y ∈ T <;> simp [hx, hy]
      _ = ∑ x ∈ S₂, ∑ y ∈ S₂, ∑ T ∈ S₂.powersetCard t,
            (if x ∈ T ∧ y ∈ T then (if H.Adj x y then (1 : ℚ) else 0) else 0) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro x _; exact Finset.sum_comm
      _ = ∑ x ∈ S₂, ∑ y ∈ S₂,
            (if 2 ≤ t then (((#S₂ - 2).choose (t - 2) : ℕ) : ℚ) else 0) * (if H.Adj x y then (1 : ℚ) else 0) := by
          apply Finset.sum_congr rfl; intro x hx
          apply Finset.sum_congr rfl; intro y hy
          by_cases hadj : H.Adj x y
          · have hxy : x ≠ y := H.ne_of_adj hadj
            simp only [hadj, if_true]
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
              card_powersetCard_filter_mem2 S₂ t x y hx hy hxy, mul_one]
            split_ifs <;> simp
          · simp [hadj]
      _ = (if 2 ≤ t then (((#S₂ - 2).choose (t - 2) : ℕ) : ℚ) else 0) * (2 * (e₂ : ℚ)) := by
          simp_rw [← Finset.mul_sum]; rw [sum_adj_induce_finset H S₂]
  rw [hcross, hS2]

private lemma partition_edges_cross {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (S₁ S₂ : Finset W) (hdisj : Disjoint S₁ S₂) (hunion : S₁ ∪ S₂ = Finset.univ) :
    (∑ x ∈ S₁, ∑ y ∈ S₂, (if H.Adj x y then (1 : ℚ) else 0)) =
      (H.edgeSet.ncard : ℚ) - ((H.induce (S₁ : Set W)).edgeSet.ncard : ℚ) -
        ((H.induce (S₂ : Set W)).edgeSet.ncard : ℚ) := by
  have htotal := sum_adj_eq_two_mul_edges H
  have houter : ∀ f : W → ℚ, ∑ x : W, f x = (∑ x ∈ S₁, f x) + ∑ x ∈ S₂, f x := by
    intro f
    calc ∑ x : W, f x = ∑ x ∈ S₁ ∪ S₂, f x := by rw [hunion]
      _ = (∑ x ∈ S₁, f x) + ∑ x ∈ S₂, f x := Finset.sum_union hdisj
  have hsplit : ∑ x : W, ∑ y : W, (if H.Adj x y then (1 : ℚ) else 0) =
      ∑ x ∈ S₁, ∑ y ∈ S₁, (if H.Adj x y then (1 : ℚ) else 0) +
      2 * (∑ x ∈ S₁, ∑ y ∈ S₂, (if H.Adj x y then (1 : ℚ) else 0)) +
      ∑ x ∈ S₂, ∑ y ∈ S₂, (if H.Adj x y then (1 : ℚ) else 0) := by
    simp_rw [houter, Finset.sum_add_distrib]
    have hsym : ∑ x ∈ S₂, ∑ y ∈ S₁, (if H.Adj x y then (1 : ℚ) else 0) =
        ∑ x ∈ S₁, ∑ y ∈ S₂, (if H.Adj x y then (1 : ℚ) else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _; simp only [H.adj_comm]
    rw [hsym]; ring
  rw [htotal, sum_adj_induce_finset H S₁, sum_adj_induce_finset H S₂] at hsplit
  linarith

private lemma cubic_low_shape {u : ℚ} (hu : 0 < u) (hu1 : u ≤ 3 / 32) :
    let q1 : ℚ := 1 / 50 + 2 * u / 25 + 4 * u ^ 2 / 25 + 5 * u ^ 3 / 16
    let ell1 : ℚ := 2 / 25 + 4 * u / 25 + 5 * u ^ 2 / 16 - 4 * q1 / (1 / 2 + u)
    ell1 ≤ 0 ∧ 0 ≤ 11 / 24 + u + 2 * ell1 ∧
    (∀ x : ℚ, 0 ≤ x → x ≤ u →
      q1 - (1 / 50 + 2 * (u - x) / 25 + 4 * (u - x) ^ 2 / 25 + 5 * (u - x) ^ 3 / 16) - x ^ 2 ≤
        ell1 * (x - 2 * q1 / (1 / 2 + u))) ∧
    (∀ x : ℚ, u ≤ x → (q1 - 1 / 50) / u * x - x ^ 2 ≤ ell1 * (x - 2 * q1 / (1 / 2 + u))) := by
  intro q1 ell1
  have hN : 0 < (1 / 2 : ℚ) + u := by linarith
  have hq1_pos : 0 < q1 := by dsimp [q1]; positivity
  have hn := OMA.R_Erdos128_erdos_128_R2_H3_R2.Certificate.low_lambda u 0 hu.le hu1 (by norm_num) (by norm_num)
  have hnid : -ell1 * ((1 / 2 : ℚ) + u) = (1 / 25 + 4 / 25 * u + 15 / 16 * u ^ 3 + 259 / 800 * u ^ 2) := by
    dsimp [ell1, q1]; field_simp [hN.ne'] <;> ring
  have hL : ell1 ≤ 0 := by rw [← hnid] at hn; nlinarith
  have ho := OMA.R_Erdos128_erdos_128_R2_H3_R2.Certificate.low_order u 0 hu.le hu1 (by norm_num) (by norm_num)
  have hoid : (11 / 24 + u + 2 * ell1) * ((1 / 2 : ℚ) + u) = (179 / 1200 + (-15 / 8) * u ^ 3 + 141 / 400 * u ^ 2 + 383 / 600 * u) := by
    dsimp [ell1, q1]; field_simp [hN.ne'] <;> ring
  have hO : 0 ≤ 11 / 24 + u + 2 * ell1 := by rw [← hoid] at ho; exact nonneg_of_mul_nonneg_left ho hN
  refine ⟨hL, hO, ?_, ?_⟩
  · intro x hx0 hxu
    have hy0 : 0 ≤ x / u := div_nonneg hx0 hu.le
    have hy1 : x / u ≤ 1 := (div_le_one hu).2 hxu
    have hp := OMA.R_Erdos128_erdos_128_R2_H3_R2.Certificate.low_cross u (x / u) hu.le hu1 hy0 hy1
    have hp' : 0 ≤ -(q1 - (1 / 50 + 2 * (u - x) / 25 + 4 * (u - x) ^ 2 / 25 + 5 * (u - x) ^ 3 / 16) -
        x ^ 2 - ell1 * (x - 2 * q1 / (1 / 2 + u))) * ((1 / 2 : ℚ) + u) ^ 2 := by
      convert hp using 1 <;> dsimp [q1, ell1] <;> field_simp [hu.ne', hN.ne'] <;> ring
    have hnn := nonneg_of_mul_nonneg_left hp' (sq_pos_of_pos hN)
    linarith
  · intro x _
    let D : ℚ := 2 * q1 / (1 / 2 + u)
    let p : ℚ := (q1 - 1 / 50) / u
    have hD : 0 ≤ D := div_nonneg (mul_nonneg (by norm_num) hq1_pos.le) hN.le
    have ht := OMA.R_Erdos128_erdos_128_R2_H3_R2.Certificate.low_tail u 0 hu.le hu1 (by norm_num) (by norm_num)
    have htid : (D - p) * ((1 / 2 : ℚ) + u) = (3 / 800 * u ^ 2 + 5 / 16 * u ^ 3) := by
      dsimp [D, p, q1]; field_simp [hu.ne', hN.ne'] <;> ring
    rw [← htid] at ht
    have hdp : p ≤ D := by have := nonneg_of_mul_nonneg_left ht hN; linarith
    have hid : p * x - x ^ 2 - ell1 * (x - D) = -(x - D) ^ 2 + D * (p - D) := by
      dsimp [D, p, ell1, q1]; field_simp [hu.ne', hN.ne'] <;> ring
    have hprod := mul_nonpos_of_nonneg_of_nonpos hD (show p - D ≤ 0 by linarith)
    nlinarith [sq_nonneg (x - D)]

private lemma cubic_high_shape {u : ℚ} (hu : 3 / 32 < u) (hu1 : u ≤ 13 / 24) :
    let q2 : ℚ := 1 / 50 + 43 * u / 509 + 10 * u ^ 2 / 81
    let ell2 : ℚ := 43 / 509 + 20 * u / 81 - (182 / 81) * (2 * q2 / (1 / 2 + u))
    ell2 ≤ 0 ∧ 0 ≤ 11 / 24 + u + 2 * ell2 ∧
    (∀ x : ℚ, 0 ≤ x → x ≤ u →
      q2 - (if u - x ≤ 3 / 32 then (1 / 50 + 2 * (u - x) / 25 + 4 * (u - x) ^ 2 / 25 + 5 * (u - x) ^ 3 / 16)
        else (1 / 50 + 43 * (u - x) / 509 + 10 * (u - x) ^ 2 / 81)) - x ^ 2 ≤ ell2 * (x - 2 * q2 / (1 / 2 + u))) ∧
    (∀ x : ℚ, u ≤ x → (q2 - 1 / 50) / u * x - x ^ 2 ≤ ell2 * (x - 2 * q2 / (1 / 2 + u))) := by
  intro q2 ell2
  have hu0 : 0 < u := by linarith
  have hN : 0 < (1 / 2 : ℚ) + u := by linarith
  have hq2_pos : 0 < q2 := by dsimp [q2]; positivity
  have hn := OMA.R_Erdos128_erdos_128_R2_H3_R2.Certificate.high_lambda u 0 hu.le hu1 (by norm_num) (by norm_num)
  have hnid : -ell2 * ((1 / 2 : ℚ) + u) = (98201 / 2061450 + 2020 / 6561 * u ^ 2 + 7079 / 41229 * u) := by
    dsimp [ell2, q2]; field_simp [hN.ne'] <;> ring
  have hL : ell2 ≤ 0 := by rw [← hnid] at hn; nlinarith
  have ho := OMA.R_Erdos128_erdos_128_R2_H3_R2.Certificate.high_order u 0 hu.le hu1 (by norm_num) (by norm_num)
  have hoid : (11 / 24 + u + 2 * ell2) * ((1 / 2 : ℚ) + u) = (2208109 / 16491600 + 2521 / 6561 * u ^ 2 + 202825 / 329832 * u) := by
    dsimp [ell2, q2]; field_simp [hN.ne'] <;> ring
  have hO : 0 ≤ 11 / 24 + u + 2 * ell2 := by rw [← hoid] at ho; exact nonneg_of_mul_nonneg_left ho hN
  refine ⟨hL, hO, ?_, ?_⟩
  · intro x hx0 hxu
    split_ifs with hy
    · have hp := OMA.R_Erdos128_erdos_128_R2_H3_R2.Certificate.high_cross u (u - x) hu.le hu1 (by linarith) hy
      have hp' : 0 ≤ -(q2 - (1 / 50 + 2 * (u - x) / 25 + 4 * (u - x) ^ 2 / 25 + 5 * (u - x) ^ 3 / 16) -
          x ^ 2 - ell2 * (x - 2 * q2 / (1 / 2 + u))) * ((1 / 2 : ℚ) + u) ^ 2 := by
        convert hp using 1 <;> dsimp [q2, ell2] <;> field_simp [hN.ne'] <;> ring
      have hnn := nonneg_of_mul_nonneg_left hp' (sq_pos_of_pos hN)
      linarith
    · have hp := OMA.R_Erdos128_erdos_128_R2_H3_R2.Certificate.high_regular u 0 hu.le hu1 (by norm_num) (by norm_num)
      let R : ℚ := 2 * (91 / 81) * q2 - (1 / 2 + u) * (43 / 509 + 20 * u / 81)
      have hr : 0 ≤ R := by convert hp using 1 <;> dsimp [R, q2] <;> ring
      have hid : q2 - (1 / 50 + 43 * (u - x) / 509 + 10 * (u - x) ^ 2 / 81) - x ^ 2 - ell2 * (x - 2 * q2 / (1 / 2 + u)) =
          -(91 / 81) * (x - 2 * q2 / (1 / 2 + u)) ^ 2 - 2 * q2 / ((1 / 2 : ℚ) + u) ^ 2 * R := by
        dsimp [R, q2, ell2]; field_simp [hN.ne'] <;> ring
      have hcoef : 0 ≤ 2 * q2 / ((1 / 2 : ℚ) + u) ^ 2 := div_nonneg (by positivity) (sq_pos_of_pos hN).le
      have hprod := mul_nonneg hcoef hr
      nlinarith [sq_nonneg (x - 2 * q2 / (1 / 2 + u))]
  · intro x _
    let D : ℚ := 2 * q2 / (1 / 2 + u)
    let p : ℚ := (q2 - 1 / 50) / u
    have ht := OMA.R_Erdos128_erdos_128_R2_H3_R2.Certificate.high_tail u 0 hu.le hu1 (by norm_num) (by norm_num)
    let mid : ℚ := (p - ell2) / 2
    have hid : (4 * u ^ 2 * ((1 / 2 : ℚ) + u) ^ 2) * (ell2 * (x - D) - (p * x - x ^ 2)) =
        (4 * u ^ 2 * ((1 / 2 : ℚ) + u) ^ 2) * (x - mid) ^ 2 +
          (((-951554 / 2087218125) * u ^ 2) + ((5080700 / 43046721) * u ^ 6) +
            ((9323860 / 90167823) * u ^ 5) + ((35721388 / 14165253675) * u ^ 3) +
            ((23235196699 / 688431328605) * u ^ 4)) := by
      dsimp [D, p, mid, ell2, q2]; field_simp [hu0.ne', hN.ne'] <;> ring
    have hden : 0 < 4 * u ^ 2 * ((1 / 2 : ℚ) + u) ^ 2 := by positivity
    have hnn : 0 ≤ (4 * u ^ 2 * ((1 / 2 : ℚ) + u) ^ 2) * (ell2 * (x - D) - (p * x - x ^ 2)) := by
      rw [hid]; exact add_nonneg (mul_nonneg hden.le (sq_nonneg _)) ht
    linarith [nonneg_of_mul_nonneg_right hnn hden]

private lemma induce_edgeSet_gt_cubic {W : Type} [Fintype W] (H : SimpleGraph W)
    (hTF : H.CliqueFree 3)
    (hH : ∀ S : Set W, 2 * S.ncard + 1 ≥ Fintype.card W →
      50 * (H.induce S).edgeSet.ncard > Fintype.card W ^ 2)
    (S : Finset W) (hSk : Fintype.card W / 2 ≤ #S) :
    (Fintype.card W : ℚ) ^ 2 *
      (if (((#S - Fintype.card W / 2 : ℕ) : ℚ) / (Fintype.card W : ℚ)) ≤ 3 / 32 then
        (1 / 50 + 2 * (((#S - Fintype.card W / 2 : ℕ) : ℚ) / (Fintype.card W : ℚ)) / 25 +
          4 * (((#S - Fintype.card W / 2 : ℕ) : ℚ) / (Fintype.card W : ℚ)) ^ 2 / 25 +
          5 * (((#S - Fintype.card W / 2 : ℕ) : ℚ) / (Fintype.card W : ℚ)) ^ 3 / 16)
      else
        (1 / 50 + 43 * (((#S - Fintype.card W / 2 : ℕ) : ℚ) / (Fintype.card W : ℚ)) / 509 +
          10 * (((#S - Fintype.card W / 2 : ℕ) : ℚ) / (Fintype.card W : ℚ)) ^ 2 / 81)) <
      ((H.induce (S : Set W)).edgeSet.ncard : ℚ) := by
  classical
  have hn12 : 12 ≤ Fintype.card W := OMA.R_Erdos128_erdos_128_R2.twelve_le_card H hTF hH
  have hn_pos : (0 : ℚ) < (Fintype.card W : ℚ) := by exact_mod_cast (by omega : 0 < Fintype.card W)
  let f (u : ℚ) : ℚ := if u ≤ 3 / 32 then (1 / 50 + 2 * u / 25 + 4 * u ^ 2 / 25 + 5 * u ^ 3 / 16)
    else (1 / 50 + 43 * u / 509 + 10 * u ^ 2 / 81)
  let F (y : ℚ) : ℚ := (Fintype.card W : ℚ) ^ 2 * f (y / (Fintype.card W : ℚ))
  have hF0 : F 0 ≤ (Fintype.card W : ℚ) ^ 2 / 50 := by
    dsimp [F, f]; rw [zero_div, if_pos (by norm_num)]; ring_nf; rfl
  refine OMA.R_Erdos128_erdos_128_R2_H3_R2.Certificate.induce_edgeSet_gt_potential H hTF hH F hF0 ?_ S hSk
  intro N M hNk hNn hM50 hMF
  let uNat := N - Fintype.card W / 2
  let u : ℚ := (uNat : ℚ) / (Fintype.card W : ℚ)
  have huNat_pos : 0 < uNat := by dsimp [uNat]; omega
  have hu_pos : 0 < u := div_pos (by exact_mod_cast huNat_pos) hn_pos
  have hNk_lo : (11 / 24 : ℚ) * (Fintype.card W : ℚ) ≤ (Fintype.card W / 2 : ℕ) := by
    have h1 : 11 * Fintype.card W ≤ 24 * (Fintype.card W / 2) := by omega
    have hq : (11 : ℚ) * (Fintype.card W : ℚ) ≤ 24 * ((Fintype.card W / 2 : ℕ) : ℚ) := by exact_mod_cast h1
    linarith
  have hu_hi : u ≤ 13 / 24 := by
    have h2 : (uNat : ℚ) ≤ (Fintype.card W : ℚ) - (Fintype.card W / 2 : ℕ) := by
      have hnat : uNat + Fintype.card W / 2 ≤ Fintype.card W := by dsimp [uNat]; omega
      have hq : (uNat : ℚ) + ((Fintype.card W / 2 : ℕ) : ℚ) ≤ (Fintype.card W : ℚ) := by exact_mod_cast hnat
      linarith
    exact (div_le_iff₀ hn_pos).2 (by linarith)
  have hNn_ub : (N : ℚ) / (Fintype.card W : ℚ) ≤ 1 / 2 + u := by
    have hNeq : (N : ℚ) = ((Fintype.card W / 2 : ℕ) : ℚ) + (uNat : ℚ) := by
      exact_mod_cast (show N = Fintype.card W / 2 + uNat by dsimp [uNat]; omega)
    have hk_le : ((Fintype.card W / 2 : ℕ) : ℚ) ≤ (Fintype.card W : ℚ) / 2 := by
      have h1 : 2 * (Fintype.card W / 2) ≤ Fintype.card W := by omega
      have hq : (2 : ℚ) * ((Fintype.card W / 2 : ℕ) : ℚ) ≤ (Fintype.card W : ℚ) := by exact_mod_cast h1
      linarith
    rw [hNeq, add_div]
    have : ((Fintype.card W / 2 : ℕ) : ℚ) / (Fintype.card W : ℚ) ≤ 1 / 2 := (div_le_iff₀ hn_pos).2 (by linarith)
    linarith
  have hM_le_fu : (M : ℚ) / (Fintype.card W : ℚ) ^ 2 ≤ f u := by
    have hM' : (M : ℚ) ≤ (Fintype.card W : ℚ) ^ 2 * f u := by simpa [F, u, uNat] using hMF
    rw [div_le_iff₀ (sq_pos_of_pos hn_pos)]
    linarith
  let m : ℚ := (M : ℚ) / (Fintype.card W : ℚ) ^ 2
  let ell : ℚ := if u ≤ 3 / 32 then
    (2 / 25 + 4 * u / 25 + 5 * u ^ 2 / 16 - 4 * (1 / 50 + 2 * u / 25 + 4 * u ^ 2 / 25 + 5 * u ^ 3 / 16) / (1 / 2 + u))
    else (43 / 509 + 20 * u / 81 - (182 / 81) * (2 * (1 / 50 + 43 * u / 509 + 10 * u ^ 2 / 81) / (1 / 2 + u)))
  have hshape : ell ≤ 0 ∧ 0 ≤ 11 / 24 + u + 2 * ell ∧
      (∀ x' : ℚ, 0 ≤ x' → x' ≤ u → f u - f (u - x') - x' ^ 2 ≤ ell * (x' - 2 * f u / (1 / 2 + u))) ∧
      (∀ x' : ℚ, u ≤ x' → (f u - 1 / 50) / u * x' - x' ^ 2 ≤ ell * (x' - 2 * f u / (1 / 2 + u))) := by
    by_cases hu32 : u ≤ 3 / 32
    · obtain ⟨hL, hO, hc, ht⟩ := cubic_low_shape hu_pos hu32
      refine ⟨by dsimp [ell]; rw [if_pos hu32]; exact hL,
        by dsimp [ell]; rw [if_pos hu32]; exact hO, ?_, ?_⟩
      · intro x' hx0 hxu
        have hsub : u - x' ≤ 3 / 32 := by linarith
        simp only [ell, f, if_pos hu32, if_pos hsub]
        exact hc x' hx0 hxu
      · intro x' hx
        simp only [ell, f, if_pos hu32]
        exact ht x' hx
    · have hu32' : 3 / 32 < u := lt_of_not_ge hu32
      obtain ⟨hL, hO, hc, ht⟩ := cubic_high_shape hu32' hu_hi
      refine ⟨by dsimp [ell]; rw [if_neg hu32]; exact hL,
        by dsimp [ell]; rw [if_neg hu32]; exact hO, ?_, ?_⟩
      · intro x' hx0 hxu
        simp only [ell, f, if_neg hu32]
        exact hc x' hx0 hxu
      · intro x' hx
        simp only [ell, f, if_neg hu32]
        exact ht x' hx
  obtain ⟨hell_le, hord, hcross', htail'⟩ := hshape
  have hN_pos_nat : 0 < N := by omega
  have hN_pos_q : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN_pos_nat
  have hNn_pos : (0 : ℚ) < (N : ℚ) / (Fintype.card W : ℚ) := div_pos hN_pos_q hn_pos
  have h12u_pos : (0 : ℚ) < 1 / 2 + u := by linarith
  have hshift : ∀ x' : ℚ, ell * (x' - 2 * f u / (1 / 2 + u)) ≤ ell * (x' - 2 * m / ((N : ℚ) / (Fintype.card W : ℚ))) + (f u - m) := by
    intro x'
    have h1 : 2 * m / (1 / 2 + u) ≤ 2 * m / ((N : ℚ) / (Fintype.card W : ℚ)) :=
      div_le_div_of_nonneg_left (by positivity) hNn_pos hNn_ub
    have h2 : ell * (x' - 2 * m / (1 / 2 + u)) ≤ ell * (x' - 2 * m / ((N : ℚ) / (Fintype.card W : ℚ))) :=
      mul_le_mul_of_nonpos_left (by linarith) hell_le
    have h3 : ell * (x' - 2 * f u / (1 / 2 + u)) - ell * (x' - 2 * m / (1 / 2 + u)) =
        (-2 * ell / (1 / 2 + u)) * (f u - m) := by ring
    have h4 : -2 * ell / (1 / 2 + u) ≤ 1 := (div_le_one h12u_pos).2 (by linarith)
    have h5 : (-2 * ell / (1 / 2 + u)) * (f u - m) ≤ 1 * (f u - m) :=
      mul_le_mul_of_nonneg_right h4 (by linarith)
    linarith
  refine ⟨(Fintype.card W : ℚ) * ell, mul_nonpos_of_nonneg_of_nonpos hn_pos.le hell_le, ?_, ?_⟩
  · intro x hx0 hxu
    let x' := x / (Fintype.card W : ℚ)
    have hx'0 : 0 ≤ x' := div_nonneg hx0 hn_pos.le
    have hx'u : x' ≤ u := div_le_div_of_nonneg_right hxu hn_pos.le
    have hmul : m - f (u - x') - x' ^ 2 ≤ ell * (x' - 2 * m / ((N : ℚ) / (Fintype.card W : ℚ))) := by
      have := hcross' x' hx'0 hx'u; have := hshift x'; linarith
    have hlhs : (M : ℚ) - F ((uNat : ℚ) - x) - x ^ 2 = (Fintype.card W : ℚ) ^ 2 * (m - f (u - x') - x' ^ 2) := by
      dsimp [F, m, u, x']; rw [sub_div]; field_simp [hn_pos.ne'] <;> ring
    have hrhs : ((Fintype.card W : ℚ) * ell) * (x - 2 * (M : ℚ) / (N : ℚ)) =
        (Fintype.card W : ℚ) ^ 2 * (ell * (x' - 2 * m / ((N : ℚ) / (Fintype.card W : ℚ)))) := by
      dsimp [m, x']; field_simp [hn_pos.ne', hN_pos_q.ne'] <;> ring
    change (M : ℚ) - F ((uNat : ℚ) - x) - x ^ 2 ≤ ((Fintype.card W : ℚ) * ell) * (x - 2 * (M : ℚ) / (N : ℚ))
    rw [hlhs, hrhs]; exact mul_le_mul_of_nonneg_left hmul (sq_nonneg _)
  · intro x hxu
    let x' := x / (Fintype.card W : ℚ)
    have hx'u : u ≤ x' := div_le_div_of_nonneg_right hxu hn_pos.le
    have hst := htail' x' hx'u
    have hs := hshift x'
    have hx'u1 : 1 ≤ x' / u := (one_le_div hu_pos).2 hx'u
    have hm_term : ((m - 1 / 50) / u) * x' - ((f u - 1 / 50) / u) * x' = -(f u - m) * (x' / u) := by
      field_simp [hu_pos.ne'] <;> ring
    have hcmp : -(f u - m) * (x' / u) ≤ -(f u - m) := by
      have : (f u - m) * 1 ≤ (f u - m) * (x' / u) := mul_le_mul_of_nonneg_left hx'u1 (by linarith)
      linarith
    have hmul : (m - 1 / 50) / u * x' - x' ^ 2 ≤ ell * (x' - 2 * m / ((N : ℚ) / (Fintype.card W : ℚ))) := by linarith
    have hlhs : ((M : ℚ) - (Fintype.card W : ℚ) ^ 2 / 50) / (uNat : ℚ) * x - x ^ 2 =
        (Fintype.card W : ℚ) ^ 2 * ((m - 1 / 50) / u * x' - x' ^ 2) := by
      dsimp [m, u, x']; field_simp [hn_pos.ne', (by exact_mod_cast huNat_pos : (0 : ℚ) < uNat).ne'] <;> ring
    have hrhs : ((Fintype.card W : ℚ) * ell) * (x - 2 * (M : ℚ) / (N : ℚ)) =
        (Fintype.card W : ℚ) ^ 2 * (ell * (x' - 2 * m / ((N : ℚ) / (Fintype.card W : ℚ)))) := by
      dsimp [m, x']; field_simp [hn_pos.ne', hN_pos_q.ne'] <;> ring
    change ((M : ℚ) - (Fintype.card W : ℚ) ^ 2 / 50) / (uNat : ℚ) * x - x ^ 2 ≤
        ((Fintype.card W : ℚ) * ell) * (x - 2 * (M : ℚ) / (N : ℚ))
    rw [hlhs, hrhs]; exact mul_le_mul_of_nonneg_left hmul (sq_nonneg _)

private lemma bern3_nonneg (v a b c0 c1 c2 c3 P : ℚ)
    (ha : a ≤ v) (hb : v ≤ b) (hab : a < b)
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hid : (b - a) ^ 3 * P = c0 * (b - v) ^ 3 + c1 * (b - v) ^ 2 * (v - a) +
      c2 * (b - v) * (v - a) ^ 2 + c3 * (v - a) ^ 3) :
    0 ≤ P := by
  have hs : 0 ≤ b - v := by linarith
  have ht : 0 ≤ v - a := by linarith
  have hsc : (0 : ℚ) < (b - a) ^ 3 := by positivity
  have hnn : 0 ≤ (b - a) ^ 3 * P := by rw [hid]; positivity
  exact nonneg_of_mul_nonneg_right hnn hsc

private lemma bern4_nonneg (v a b c0 c1 c2 c3 c4 P : ℚ)
    (ha : a ≤ v) (hb : v ≤ b) (hab : a < b)
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) (hc4 : 0 ≤ c4)
    (hid : (b - a) ^ 4 * P = c0 * (b - v) ^ 4 + c1 * (b - v) ^ 3 * (v - a) +
      c2 * (b - v) ^ 2 * (v - a) ^ 2 + c3 * (b - v) * (v - a) ^ 3 + c4 * (v - a) ^ 4) :
    0 ≤ P := by
  have hs : 0 ≤ b - v := by linarith
  have ht : 0 ≤ v - a := by linarith
  have hsc : (0 : ℚ) < (b - a) ^ 4 := by positivity
  have hnn : 0 ≤ (b - a) ^ 4 * P := by rw [hid]; positivity
  exact nonneg_of_mul_nonneg_right hnn hsc

private lemma parab_BoxA_0_lo (v : ℚ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2) :
    0 ≤ (1 + 2 * v) ^ 2 / 50 + (1 + 4 * v) * (if v ≤ 3 / 32 then (1 / 50 + 2 * v / 25 + 4 * v ^ 2 / 25 + 5 * v ^ 3 / 16) else (1 / 50 + 43 * v / 509 + 10 * v ^ 2 / 81)) + (1 + 2 * v) * ((0 : ℚ) * (2 * v) ^ 2 + ((45 / 449 : ℚ) - 2 * v) * (187 / 2000 : ℚ) + (-43 / 5000 : ℚ) - 1 / 25) := by
  by_cases hvsplit : v ≤ 3 / 32
  · simp only [if_pos hvsplit]
    by_cases hsp_0_1_2 : v ≤ (3 / 64 : ℚ)
    ·
      exact bern4_nonneg v (0 : ℚ) (3 / 64 : ℚ) (3461 / 4490000 : ℚ) (135773 / 71840000 : ℚ) (6683097 / 4597760000 : ℚ) (492824279 / 1177026560000 : ℚ) (340093489 / 3766484992000 : ℚ) _ hv0 hsp_0_1_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
    · have hsp_0_1_2gt : (3 / 64 : ℚ) ≤ v := le_of_not_ge hsp_0_1_2
      exact bern4_nonneg v (3 / 64 : ℚ) (3 / 32 : ℚ) (340093489 / 3766484992000 : ℚ) (714818887 / 2354053120000 : ℚ) (2609256651 / 2354053120000 : ℚ) (1053015019 / 588513280000 : ℚ) (1059635261 / 1177026560000 : ℚ) _ hsp_0_1_2gt hvsplit (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
  · simp only [if_neg hvsplit]
    have hv32 : (3 / 32 : ℚ) ≤ v := le_of_not_ge hvsplit
    exact bern3_nonneg v (3 / 32 : ℚ) (1 / 2 : ℚ) (448896773 / 658198080000 : ℚ) (36529175059 / 3159350784000 : ℚ) (26517754679 / 370236420000 : ℚ) (1447829539 / 15426517500 : ℚ) _ hv32 hv1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)

private lemma parab_BoxA_0_hi (v : ℚ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2) :
    0 ≤ (1 + 2 * v) ^ 2 / 50 + (1 + 4 * v) * (if v ≤ 3 / 32 then (1 / 50 + 2 * v / 25 + 4 * v ^ 2 / 25 + 5 * v ^ 3 / 16) else (1 / 50 + 43 * v / 509 + 10 * v ^ 2 / 81)) + (1 + 2 * v) * ((0 : ℚ) * (2 * v) ^ 2 + ((45 / 449 : ℚ) - 2 * v) * (377 / 4000 : ℚ) + (-43 / 5000 : ℚ) - 1 / 25) := by
  by_cases hvsplit : v ≤ 3 / 32
  · simp only [if_pos hvsplit]
    by_cases hsp_0_1_2 : v ≤ (3 / 64 : ℚ)
    ·
      exact bern4_nonneg v (0 : ℚ) (3 / 64 : ℚ) (7597 / 8980000 : ℚ) (38207 / 17960000 : ℚ) (15707499 / 9195520000 : ℚ) (607805399 / 1177026560000 : ℚ) (360092209 / 3766484992000 : ℚ) _ hv0 hsp_0_1_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
    · have hsp_0_1_2gt : (3 / 64 : ℚ) ≤ v := le_of_not_ge hsp_0_1_2
      exact bern4_nonneg v (3 / 64 : ℚ) (3 / 32 : ℚ) (360092209 / 3766484992000 : ℚ) (584850247 / 2354053120000 : ℚ) (2128838091 / 2354053120000 : ℚ) (922781419 / 588513280000 : ℚ) (968143421 / 1177026560000 : ℚ) _ hsp_0_1_2gt hvsplit (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
  · simp only [if_neg hvsplit]
    have hv32 : (3 / 32 : ℚ) ≤ v := le_of_not_ge hvsplit
    exact bern3_nonneg v (3 / 32 : ℚ) (1 / 2 : ℚ) (6363746573 / 10531169280000 : ℚ) (66676389521 / 6318701568000 : ℚ) (205383161317 / 2961891360000 : ℚ) (713504447 / 7713258750 : ℚ) _ hv32 hv1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)

private lemma parab_BoxA_0 (v e : ℚ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2)
    (he0 : (187 / 2000 : ℚ) ≤ e) (he1 : e ≤ (377 / 4000 : ℚ)) :
    0 ≤ (1 + 2 * v) / 50 + (1 + 4 * v) / (1 + 2 * v) * (if v ≤ 3 / 32 then (1 / 50 + 2 * v / 25 + 4 * v ^ 2 / 25 + 5 * v ^ 3 / 16) else (1 / 50 + 43 * v / 509 + 10 * v ^ 2 / 81)) + (0 : ℚ) * (2 * v) ^ 2 + ((45 / 449 : ℚ) - 2 * v) * e + (-43 / 5000 : ℚ) - 1 / 25 := by
  have h12v : (0 : ℚ) < 1 + 2 * v := by linarith
  have hlo := parab_BoxA_0_lo v hv0 hv1
  have hhi := parab_BoxA_0_hi v hv0 hv1
  have hlin : (1 + 2 * v) ^ 2 / 50 + (1 + 4 * v) * (if v ≤ 3 / 32 then (1 / 50 + 2 * v / 25 + 4 * v ^ 2 / 25 + 5 * v ^ 3 / 16) else (1 / 50 + 43 * v / 509 + 10 * v ^ 2 / 81)) + (1 + 2 * v) * ((0 : ℚ) * (2 * v) ^ 2 + ((45 / 449 : ℚ) - 2 * v) * e + (-43 / 5000 : ℚ) - 1 / 25) =
      ((((377 / 4000 : ℚ) - e) * ((1 + 2 * v) ^ 2 / 50 + (1 + 4 * v) * (if v ≤ 3 / 32 then (1 / 50 + 2 * v / 25 + 4 * v ^ 2 / 25 + 5 * v ^ 3 / 16) else (1 / 50 + 43 * v / 509 + 10 * v ^ 2 / 81)) + (1 + 2 * v) * ((0 : ℚ) * (2 * v) ^ 2 + ((45 / 449 : ℚ) - 2 * v) * (187 / 2000 : ℚ) + (-43 / 5000 : ℚ) - 1 / 25)) +
        (e - (187 / 2000 : ℚ)) * ((1 + 2 * v) ^ 2 / 50 + (1 + 4 * v) * (if v ≤ 3 / 32 then (1 / 50 + 2 * v / 25 + 4 * v ^ 2 / 25 + 5 * v ^ 3 / 16) else (1 / 50 + 43 * v / 509 + 10 * v ^ 2 / 81)) + (1 + 2 * v) * ((0 : ℚ) * (2 * v) ^ 2 + ((45 / 449 : ℚ) - 2 * v) * (377 / 4000 : ℚ) + (-43 / 5000 : ℚ) - 1 / 25))) / (3 / 4000 : ℚ)) := by
    field_simp <;> ring
  have hnum_e : 0 ≤ (1 + 2 * v) ^ 2 / 50 + (1 + 4 * v) * (if v ≤ 3 / 32 then (1 / 50 + 2 * v / 25 + 4 * v ^ 2 / 25 + 5 * v ^ 3 / 16) else (1 / 50 + 43 * v / 509 + 10 * v ^ 2 / 81)) + (1 + 2 * v) * ((0 : ℚ) * (2 * v) ^ 2 + ((45 / 449 : ℚ) - 2 * v) * e + (-43 / 5000 : ℚ) - 1 / 25) := by
    rw [hlin]; exact div_nonneg (add_nonneg (mul_nonneg (by linarith) hlo) (mul_nonneg (by linarith) hhi)) (by norm_num)
  have hid2 : (1 + 2 * v) * ((1 + 2 * v) / 50 + (1 + 4 * v) / (1 + 2 * v) * (if v ≤ 3 / 32 then (1 / 50 + 2 * v / 25 + 4 * v ^ 2 / 25 + 5 * v ^ 3 / 16) else (1 / 50 + 43 * v / 509 + 10 * v ^ 2 / 81)) + (0 : ℚ) * (2 * v) ^ 2 + ((45 / 449 : ℚ) - 2 * v) * e + (-43 / 5000 : ℚ) - 1 / 25) =
      (1 + 2 * v) ^ 2 / 50 + (1 + 4 * v) * (if v ≤ 3 / 32 then (1 / 50 + 2 * v / 25 + 4 * v ^ 2 / 25 + 5 * v ^ 3 / 16) else (1 / 50 + 43 * v / 509 + 10 * v ^ 2 / 81)) + (1 + 2 * v) * ((0 : ℚ) * (2 * v) ^ 2 + ((45 / 449 : ℚ) - 2 * v) * e + (-43 / 5000 : ℚ) - 1 / 25) := by
    field_simp [h12v.ne'] <;> ring
  exact nonneg_of_mul_nonneg_right (by rw [hid2]; exact hnum_e) h12v

private lemma parab_BoxA_1_lo (v : ℚ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2) :
    0 ≤ (1 + 2 * v) ^ 2 / 50 + (1 + 4 * v) * (if v ≤ 3 / 32 then (1 / 50 + 2 * v / 25 + 4 * v ^ 2 / 25 + 5 * v ^ 3 / 16) else (1 / 50 + 43 * v / 509 + 10 * v ^ 2 / 81)) + (1 + 2 * v) * ((3 / 50 : ℚ) * (2 * v) ^ 2 + ((91 / 1640 : ℚ) - 2 * v) * (187 / 2000 : ℚ) + (-3 / 625 : ℚ) - 1 / 25) := by
  by_cases hvsplit : v ≤ 3 / 32
  · simp only [if_pos hvsplit]
    by_cases hsp_0_1_3 : v ≤ (3 / 128 : ℚ)
    ·
      exact bern4_nonneg v (0 : ℚ) (3 / 128 : ℚ) (1273 / 3280000 : ℚ) (196867 / 209920000 : ℚ) (1207137 / 1679360000 : ℚ) (33540323 / 171966464000 : ℚ) (724150637 / 27514634240000 : ℚ) _ hv0 hsp_0_1_3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
    · have hsp_0_1_3gt : (3 / 128 : ℚ) ≤ v := le_of_not_ge hsp_0_1_3
      by_cases hsp_1_2_3 : v ≤ (3 / 64 : ℚ)
      ·
        exact bern4_nonneg v (3 / 128 : ℚ) (3 / 64 : ℚ) (724150637 / 27514634240000 : ℚ) (53344177 / 3439329280000 : ℚ) (619829727 / 3439329280000 : ℚ) (377580601 / 859832320000 : ℚ) (85461529 / 343932928000 : ℚ) _ hsp_0_1_3gt hsp_1_2_3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
      · have hsp_1_2_3gt : (3 / 64 : ℚ) ≤ v := le_of_not_ge hsp_1_2_3
        exact bern4_nonneg v (3 / 64 : ℚ) (3 / 32 : ℚ) (85461529 / 343932928000 : ℚ) (452171167 / 214958080000 : ℚ) (1340171331 / 214958080000 : ℚ) (393596899 / 53739520000 : ℚ) (317135621 / 107479040000 : ℚ) _ hsp_1_2_3gt hvsplit (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
  · simp only [if_neg hvsplit]
    have hv32 : (3 / 32 : ℚ) ≤ v := le_of_not_ge hvsplit
    exact bern3_nonneg v (3 / 32 : ℚ) (1 / 2 : ℚ) (2627612273 / 961643520000 : ℚ) (471113383 / 11539722240 : ℚ) (402206584871 / 2163697920000 : ℚ) (4802685199 / 22538520000 : ℚ) _ hv32 hv1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)

private lemma parab_BoxA_1_hi (v : ℚ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2) :
    0 ≤ (1 + 2 * v) ^ 2 / 50 + (1 + 4 * v) * (if v ≤ 3 / 32 then (1 / 50 + 2 * v / 25 + 4 * v ^ 2 / 25 + 5 * v ^ 3 / 16) else (1 / 50 + 43 * v / 509 + 10 * v ^ 2 / 81)) + (1 + 2 * v) * ((3 / 50 : ℚ) * (2 * v) ^ 2 + ((91 / 1640 : ℚ) - 2 * v) * (377 / 4000 : ℚ) + (-3 / 625 : ℚ) - 1 / 25) := by
  by_cases hvsplit : v ≤ 3 / 32
  · simp only [if_pos hvsplit]
    by_cases hsp_0_1_3 : v ≤ (3 / 128 : ℚ)
    ·
      exact bern4_nonneg v (0 : ℚ) (3 / 128 : ℚ) (2819 / 6560000 : ℚ) (449681 / 419840000 : ℚ) (2912811 / 3358720000 : ℚ) (44468963 / 171966464000 : ℚ) (910215533 / 27514634240000 : ℚ) _ hv0 hsp_0_1_3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
    · have hsp_0_1_3gt : (3 / 128 : ℚ) ≤ v := le_of_not_ge hsp_0_1_3
      by_cases hsp_1_2_3 : v ≤ (3 / 64 : ℚ)
      ·
        exact bern4_nonneg v (3 / 128 : ℚ) (3 / 64 : ℚ) (910215533 / 27514634240000 : ℚ) (20836273 / 3439329280000 : ℚ) (377089503 / 3439329280000 : ℚ) (303849529 / 859832320000 : ℚ) (74666521 / 343932928000 : ℚ) _ hsp_0_1_3gt hsp_1_2_3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
      · have hsp_1_2_3gt : (3 / 64 : ℚ) ≤ v := le_of_not_ge hsp_1_2_3
        exact bern4_nonneg v (3 / 64 : ℚ) (3 / 32 : ℚ) (74666521 / 343932928000 : ℚ) (408074143 / 214958080000 : ℚ) (1246944579 / 214958080000 : ℚ) (373309411 / 53739520000 : ℚ) (304498949 / 107479040000 : ℚ) _ hsp_1_2_3gt hvsplit (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
  · simp only [if_neg hvsplit]
    have hv32 : (3 / 32 : ℚ) ≤ v := le_of_not_ge hvsplit
    exact bern3_nonneg v (3 / 32 : ℚ) (1 / 2 : ℚ) (628637153 / 240410880000 : ℚ) (22888212869 / 576986112000 : ℚ) (793785116893 / 4327395840000 : ℚ) (9541506677 / 45077040000 : ℚ) _ hv32 hv1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)

private lemma parab_BoxA_1 (v e : ℚ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2)
    (he0 : (187 / 2000 : ℚ) ≤ e) (he1 : e ≤ (377 / 4000 : ℚ)) :
    0 ≤ (1 + 2 * v) / 50 + (1 + 4 * v) / (1 + 2 * v) * (if v ≤ 3 / 32 then (1 / 50 + 2 * v / 25 + 4 * v ^ 2 / 25 + 5 * v ^ 3 / 16) else (1 / 50 + 43 * v / 509 + 10 * v ^ 2 / 81)) + (3 / 50 : ℚ) * (2 * v) ^ 2 + ((91 / 1640 : ℚ) - 2 * v) * e + (-3 / 625 : ℚ) - 1 / 25 := by
  have h12v : (0 : ℚ) < 1 + 2 * v := by linarith
  have hlo := parab_BoxA_1_lo v hv0 hv1
  have hhi := parab_BoxA_1_hi v hv0 hv1
  have hlin : (1 + 2 * v) ^ 2 / 50 + (1 + 4 * v) * (if v ≤ 3 / 32 then (1 / 50 + 2 * v / 25 + 4 * v ^ 2 / 25 + 5 * v ^ 3 / 16) else (1 / 50 + 43 * v / 509 + 10 * v ^ 2 / 81)) + (1 + 2 * v) * ((3 / 50 : ℚ) * (2 * v) ^ 2 + ((91 / 1640 : ℚ) - 2 * v) * e + (-3 / 625 : ℚ) - 1 / 25) =
      ((((377 / 4000 : ℚ) - e) * ((1 + 2 * v) ^ 2 / 50 + (1 + 4 * v) * (if v ≤ 3 / 32 then (1 / 50 + 2 * v / 25 + 4 * v ^ 2 / 25 + 5 * v ^ 3 / 16) else (1 / 50 + 43 * v / 509 + 10 * v ^ 2 / 81)) + (1 + 2 * v) * ((3 / 50 : ℚ) * (2 * v) ^ 2 + ((91 / 1640 : ℚ) - 2 * v) * (187 / 2000 : ℚ) + (-3 / 625 : ℚ) - 1 / 25)) +
        (e - (187 / 2000 : ℚ)) * ((1 + 2 * v) ^ 2 / 50 + (1 + 4 * v) * (if v ≤ 3 / 32 then (1 / 50 + 2 * v / 25 + 4 * v ^ 2 / 25 + 5 * v ^ 3 / 16) else (1 / 50 + 43 * v / 509 + 10 * v ^ 2 / 81)) + (1 + 2 * v) * ((3 / 50 : ℚ) * (2 * v) ^ 2 + ((91 / 1640 : ℚ) - 2 * v) * (377 / 4000 : ℚ) + (-3 / 625 : ℚ) - 1 / 25))) / (3 / 4000 : ℚ)) := by
    field_simp <;> ring
  have hnum_e : 0 ≤ (1 + 2 * v) ^ 2 / 50 + (1 + 4 * v) * (if v ≤ 3 / 32 then (1 / 50 + 2 * v / 25 + 4 * v ^ 2 / 25 + 5 * v ^ 3 / 16) else (1 / 50 + 43 * v / 509 + 10 * v ^ 2 / 81)) + (1 + 2 * v) * ((3 / 50 : ℚ) * (2 * v) ^ 2 + ((91 / 1640 : ℚ) - 2 * v) * e + (-3 / 625 : ℚ) - 1 / 25) := by
    rw [hlin]; exact div_nonneg (add_nonneg (mul_nonneg (by linarith) hlo) (mul_nonneg (by linarith) hhi)) (by norm_num)
  have hid2 : (1 + 2 * v) * ((1 + 2 * v) / 50 + (1 + 4 * v) / (1 + 2 * v) * (if v ≤ 3 / 32 then (1 / 50 + 2 * v / 25 + 4 * v ^ 2 / 25 + 5 * v ^ 3 / 16) else (1 / 50 + 43 * v / 509 + 10 * v ^ 2 / 81)) + (3 / 50 : ℚ) * (2 * v) ^ 2 + ((91 / 1640 : ℚ) - 2 * v) * e + (-3 / 625 : ℚ) - 1 / 25) =
      (1 + 2 * v) ^ 2 / 50 + (1 + 4 * v) * (if v ≤ 3 / 32 then (1 / 50 + 2 * v / 25 + 4 * v ^ 2 / 25 + 5 * v ^ 3 / 16) else (1 / 50 + 43 * v / 509 + 10 * v ^ 2 / 81)) + (1 + 2 * v) * ((3 / 50 : ℚ) * (2 * v) ^ 2 + ((91 / 1640 : ℚ) - 2 * v) * e + (-3 / 625 : ℚ) - 1 / 25) := by
    field_simp [h12v.ne'] <;> ring
  exact nonneg_of_mul_nonneg_right (by rw [hid2]; exact hnum_e) h12v

private lemma parab_BoxB1_2_lo (v : ℚ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2) :
    0 ≤ (1 + 2 * v) ^ 2 / 50 + (1 + 4 * v) * (if v ≤ 3 / 32 then (1 / 50 + 2 * v / 25 + 4 * v ^ 2 / 25 + 5 * v ^ 3 / 16) else (1 / 50 + 43 * v / 509 + 10 * v ^ 2 / 81)) + (1 + 2 * v) * ((0 : ℚ) * (2 * v) ^ 2 + ((14 / 135 : ℚ) - 2 * v) * (377 / 4000 : ℚ) + (-9 / 1000 : ℚ) - 1 / 25) := by
  by_cases hvsplit : v ≤ 3 / 32
  · simp only [if_pos hvsplit]
    by_cases hsp_0_2_4 : v ≤ (15 / 256 : ℚ)
    ·
      by_cases hsp_0_1_2 : v ≤ (3 / 64 : ℚ)
      ·
        exact bern4_nonneg v (0 : ℚ) (3 / 64 : ℚ) (209 / 270000 : ℚ) (31673 / 17280000 : ℚ) (231587 / 184320000 : ℚ) (14757101 / 70778880000 : ℚ) (3837931 / 226492416000 : ℚ) _ hv0 hsp_0_1_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
      · have hsp_0_1_2gt : (3 / 64 : ℚ) ≤ v := le_of_not_ge hsp_0_1_2
        exact bern4_nonneg v (3 / 64 : ℚ) (15 / 256 : ℚ) (3837931 / 226492416000 : ℚ) (36919871 / 1132462080000 : ℚ) (126602423 / 3019898880000 : ℚ) (1009822463 / 18119393280000 : ℚ) (8549096471 / 289910292480000 : ℚ) _ hsp_0_1_2gt hsp_0_2_4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
    · have hsp_0_2_4gt : (15 / 256 : ℚ) ≤ v := le_of_not_ge hsp_0_2_4
      by_cases hsp_2_3_4 : v ≤ (9 / 128 : ℚ)
      ·
        exact bern4_nonneg v (15 / 256 : ℚ) (9 / 128 : ℚ) (8549096471 / 289910292480000 : ℚ) (1305890309 / 7247757312000 : ℚ) (5016216311 / 12079595520000 : ℚ) (3714031801 / 9059696640000 : ℚ) (2634573527 / 18119393280000 : ℚ) _ hsp_0_2_4gt hsp_2_3_4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
      · have hsp_2_3_4gt : (9 / 128 : ℚ) ≤ v := le_of_not_ge hsp_2_3_4
        exact bern4_nonneg v (9 / 128 : ℚ) (3 / 32 : ℚ) (2634573527 / 18119393280000 : ℚ) (209484439 / 226492416000 : ℚ) (402699203 / 188743680000 : ℚ) (147986279 / 70778880000 : ℚ) (52173359 / 70778880000 : ℚ) _ hsp_2_3_4gt hvsplit (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
  · simp only [if_neg hvsplit]
    have hv32 : (3 / 32 : ℚ) ≤ v := le_of_not_ge hvsplit
    exact bern3_nonneg v (3 / 32 : ℚ) (1 / 2 : ℚ) (36510263 / 70364160000 : ℚ) (144071921 / 14072832000 : ℚ) (909925033 / 13193280000 : ℚ) (12693007 / 137430000 : ℚ) _ hv32 hv1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)

private lemma parab_BoxB1_2_hi (v : ℚ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2) :
    0 ≤ (1 + 2 * v) ^ 2 / 50 + (1 + 4 * v) * (if v ≤ 3 / 32 then (1 / 50 + 2 * v / 25 + 4 * v ^ 2 / 25 + 5 * v ^ 3 / 16) else (1 / 50 + 43 * v / 509 + 10 * v ^ 2 / 81)) + (1 + 2 * v) * ((0 : ℚ) * (2 * v) ^ 2 + ((14 / 135 : ℚ) - 2 * v) * (473 / 5000 : ℚ) + (-9 / 1000 : ℚ) - 1 / 25) := by
  by_cases hvsplit : v ≤ 3 / 32
  · simp only [if_pos hvsplit]
    by_cases hsp_0_2_4 : v ≤ (15 / 256 : ℚ)
    ·
      by_cases hsp_0_1_2 : v ≤ (3 / 64 : ℚ)
      ·
        exact bern4_nonneg v (0 : ℚ) (3 / 64 : ℚ) (547 / 675000 : ℚ) (10523 / 5400000 : ℚ) (318623 / 230400000 : ℚ) (91764641 / 353894400000 : ℚ) (23504791 / 1132462080000 : ℚ) _ hv0 hsp_0_1_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
      · have hsp_0_1_2gt : (3 / 64 : ℚ) ≤ v := le_of_not_ge hsp_0_1_2
        exact bern4_nonneg v (3 / 64 : ℚ) (15 / 256 : ℚ) (23504791 / 1132462080000 : ℚ) (220561211 / 5662310400000 : ℚ) (572593043 / 15099494400000 : ℚ) (3978757883 / 90596966400000 : ℚ) (35102903411 / 1449551462400000 : ℚ) _ hsp_0_1_2gt hsp_0_2_4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
    · have hsp_0_2_4gt : (15 / 256 : ℚ) ≤ v := le_of_not_ge hsp_0_2_4
      by_cases hsp_2_3_4 : v ≤ (9 / 128 : ℚ)
      ·
        exact bern4_nonneg v (15 / 256 : ℚ) (9 / 128 : ℚ) (35102903411 / 1449551462400000 : ℚ) (5429077529 / 36238786560000 : ℚ) (21478244051 / 60397977600000 : ℚ) (16336982941 / 45298483200000 : ℚ) (11837497907 / 90596966400000 : ℚ) _ hsp_0_2_4gt hsp_2_3_4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
      · have hsp_2_3_4gt : (9 / 128 : ℚ) ≤ v := le_of_not_ge hsp_2_3_4
        exact bern4_nonneg v (9 / 128 : ℚ) (3 / 32 : ℚ) (11837497907 / 90596966400000 : ℚ) (958775539 / 1132462080000 : ℚ) (1874614223 / 943718400000 : ℚ) (698011139 / 353894400000 : ℚ) (248541419 / 353894400000 : ℚ) _ hsp_2_3_4gt hvsplit (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
  · simp only [if_neg hvsplit]
    have hv32 : (3 / 32 : ℚ) ≤ v := le_of_not_ge hvsplit
    exact bern3_nonneg v (3 / 32 : ℚ) (1 / 2 : ℚ) (85149079 / 175910400000 : ℚ) (57297443 / 5863680000 : ℚ) (559974241 / 8245800000 : ℚ) (875471 / 9543750 : ℚ) _ hv32 hv1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)

private lemma parab_BoxB1_2 (v e : ℚ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2)
    (he0 : (377 / 4000 : ℚ) ≤ e) (he1 : e ≤ (473 / 5000 : ℚ)) :
    0 ≤ (1 + 2 * v) / 50 + (1 + 4 * v) / (1 + 2 * v) * (if v ≤ 3 / 32 then (1 / 50 + 2 * v / 25 + 4 * v ^ 2 / 25 + 5 * v ^ 3 / 16) else (1 / 50 + 43 * v / 509 + 10 * v ^ 2 / 81)) + (0 : ℚ) * (2 * v) ^ 2 + ((14 / 135 : ℚ) - 2 * v) * e + (-9 / 1000 : ℚ) - 1 / 25 := by
  have h12v : (0 : ℚ) < 1 + 2 * v := by linarith
  have hlo := parab_BoxB1_2_lo v hv0 hv1
  have hhi := parab_BoxB1_2_hi v hv0 hv1
  have hlin : (1 + 2 * v) ^ 2 / 50 + (1 + 4 * v) * (if v ≤ 3 / 32 then (1 / 50 + 2 * v / 25 + 4 * v ^ 2 / 25 + 5 * v ^ 3 / 16) else (1 / 50 + 43 * v / 509 + 10 * v ^ 2 / 81)) + (1 + 2 * v) * ((0 : ℚ) * (2 * v) ^ 2 + ((14 / 135 : ℚ) - 2 * v) * e + (-9 / 1000 : ℚ) - 1 / 25) =
      ((((473 / 5000 : ℚ) - e) * ((1 + 2 * v) ^ 2 / 50 + (1 + 4 * v) * (if v ≤ 3 / 32 then (1 / 50 + 2 * v / 25 + 4 * v ^ 2 / 25 + 5 * v ^ 3 / 16) else (1 / 50 + 43 * v / 509 + 10 * v ^ 2 / 81)) + (1 + 2 * v) * ((0 : ℚ) * (2 * v) ^ 2 + ((14 / 135 : ℚ) - 2 * v) * (377 / 4000 : ℚ) + (-9 / 1000 : ℚ) - 1 / 25)) +
        (e - (377 / 4000 : ℚ)) * ((1 + 2 * v) ^ 2 / 50 + (1 + 4 * v) * (if v ≤ 3 / 32 then (1 / 50 + 2 * v / 25 + 4 * v ^ 2 / 25 + 5 * v ^ 3 / 16) else (1 / 50 + 43 * v / 509 + 10 * v ^ 2 / 81)) + (1 + 2 * v) * ((0 : ℚ) * (2 * v) ^ 2 + ((14 / 135 : ℚ) - 2 * v) * (473 / 5000 : ℚ) + (-9 / 1000 : ℚ) - 1 / 25))) / (7 / 20000 : ℚ)) := by
    field_simp <;> ring
  have hnum_e : 0 ≤ (1 + 2 * v) ^ 2 / 50 + (1 + 4 * v) * (if v ≤ 3 / 32 then (1 / 50 + 2 * v / 25 + 4 * v ^ 2 / 25 + 5 * v ^ 3 / 16) else (1 / 50 + 43 * v / 509 + 10 * v ^ 2 / 81)) + (1 + 2 * v) * ((0 : ℚ) * (2 * v) ^ 2 + ((14 / 135 : ℚ) - 2 * v) * e + (-9 / 1000 : ℚ) - 1 / 25) := by
    rw [hlin]; exact div_nonneg (add_nonneg (mul_nonneg (by linarith) hlo) (mul_nonneg (by linarith) hhi)) (by norm_num)
  have hid2 : (1 + 2 * v) * ((1 + 2 * v) / 50 + (1 + 4 * v) / (1 + 2 * v) * (if v ≤ 3 / 32 then (1 / 50 + 2 * v / 25 + 4 * v ^ 2 / 25 + 5 * v ^ 3 / 16) else (1 / 50 + 43 * v / 509 + 10 * v ^ 2 / 81)) + (0 : ℚ) * (2 * v) ^ 2 + ((14 / 135 : ℚ) - 2 * v) * e + (-9 / 1000 : ℚ) - 1 / 25) =
      (1 + 2 * v) ^ 2 / 50 + (1 + 4 * v) * (if v ≤ 3 / 32 then (1 / 50 + 2 * v / 25 + 4 * v ^ 2 / 25 + 5 * v ^ 3 / 16) else (1 / 50 + 43 * v / 509 + 10 * v ^ 2 / 81)) + (1 + 2 * v) * ((0 : ℚ) * (2 * v) ^ 2 + ((14 / 135 : ℚ) - 2 * v) * e + (-9 / 1000 : ℚ) - 1 / 25) := by
    field_simp [h12v.ne'] <;> ring
  exact nonneg_of_mul_nonneg_right (by rw [hid2]; exact hnum_e) h12v

private lemma parab_BoxB1_3_lo (v : ℚ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2) :
    0 ≤ (1 + 2 * v) ^ 2 / 50 + (1 + 4 * v) * (if v ≤ 3 / 32 then (1 / 50 + 2 * v / 25 + 4 * v ^ 2 / 25 + 5 * v ^ 3 / 16) else (1 / 50 + 43 * v / 509 + 10 * v ^ 2 / 81)) + (1 + 2 * v) * ((3 / 50 : ℚ) * (2 * v) ^ 2 + ((36 / 625 : ℚ) - 2 * v) * (377 / 4000 : ℚ) + (-1 / 200 : ℚ) - 1 / 25) := by
  by_cases hvsplit : v ≤ 3 / 32
  · simp only [if_pos hvsplit]
    by_cases hsp_0_1_3 : v ≤ (3 / 128 : ℚ)
    ·
      exact bern4_nonneg v (0 : ℚ) (3 / 128 : ℚ) (67 / 156250 : ℚ) (170773 / 160000000 : ℚ) (8822319 / 10240000000 : ℚ) (133566719 / 524288000000 : ℚ) (2693761937 / 83886080000000 : ℚ) _ hv0 hsp_0_1_3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
    · have hsp_0_1_3gt : (3 / 128 : ℚ) ≤ v := le_of_not_ge hsp_0_1_3
      by_cases hsp_1_2_3 : v ≤ (3 / 64 : ℚ)
      ·
        exact bern4_nonneg v (3 / 128 : ℚ) (3 / 64 : ℚ) (2693761937 / 83886080000000 : ℚ) (22427557 / 10485760000000 : ℚ) (1087334187 / 10485760000000 : ℚ) (915868621 / 2621440000000 : ℚ) (226580269 / 1048576000000 : ℚ) _ hsp_0_1_3gt hsp_1_2_3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
      · have hsp_1_2_3gt : (3 / 64 : ℚ) ≤ v := le_of_not_ge hsp_1_2_3
        exact bern4_nonneg v (3 / 64 : ℚ) (3 / 32 : ℚ) (226580269 / 1048576000000 : ℚ) (1241417707 / 655360000000 : ℚ) (3797508831 / 655360000000 : ℚ) (1137432319 / 163840000000 : ℚ) (927990281 / 327680000000 : ℚ) _ hsp_1_2_3gt hvsplit (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
  · simp only [if_neg hvsplit]
    have hv32 : (3 / 32 : ℚ) ≤ v := le_of_not_ge hvsplit
    exact bern3_nonneg v (3 / 32 : ℚ) (1 / 2 : ℚ) (3831542089 / 1465920000000 : ℚ) (69774013229 / 1759104000000 : ℚ) (302501653379 / 1649160000000 : ℚ) (3636213121 / 17178750000 : ℚ) _ hv32 hv1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)

private lemma parab_BoxB1_3_hi (v : ℚ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2) :
    0 ≤ (1 + 2 * v) ^ 2 / 50 + (1 + 4 * v) * (if v ≤ 3 / 32 then (1 / 50 + 2 * v / 25 + 4 * v ^ 2 / 25 + 5 * v ^ 3 / 16) else (1 / 50 + 43 * v / 509 + 10 * v ^ 2 / 81)) + (1 + 2 * v) * ((3 / 50 : ℚ) * (2 * v) ^ 2 + ((36 / 625 : ℚ) - 2 * v) * (473 / 5000 : ℚ) + (-1 / 200 : ℚ) - 1 / 25) := by
  by_cases hvsplit : v ≤ 3 / 32
  · simp only [if_pos hvsplit]
    by_cases hsp_0_1_3 : v ≤ (3 / 128 : ℚ)
    ·
      exact bern4_nonneg v (0 : ℚ) (3 / 128 : ℚ) (1403 / 3125000 : ℚ) (113251 / 100000000 : ℚ) (11972631 / 12800000000 : ℚ) (753602299 / 2621440000000 : ℚ) (15117048277 / 419430400000000 : ℚ) _ hv0 hsp_0_1_3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
    · have hsp_0_1_3gt : (3 / 128 : ℚ) ≤ v := le_of_not_ge hsp_0_1_3
      by_cases hsp_1_2_3 : v ≤ (3 / 64 : ℚ)
      ·
        exact bern4_nonneg v (3 / 128 : ℚ) (3 / 64 : ℚ) (15117048277 / 419430400000000 : ℚ) (45002297 / 52428800000000 : ℚ) (3958765527 / 52428800000000 : ℚ) (4096771841 / 13107200000000 : ℚ) (1060346849 / 5242880000000 : ℚ) _ hsp_0_1_3gt hsp_1_2_3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
      · have hsp_1_2_3gt : (3 / 64 : ℚ) ≤ v := le_of_not_ge hsp_1_2_3
        exact bern4_nonneg v (3 / 64 : ℚ) (3 / 32 : ℚ) (1060346849 / 5242880000000 : ℚ) (5904215447 / 3276800000000 : ℚ) (18340924251 / 3276800000000 : ℚ) (5545659899 / 819200000000 : ℚ) (4551494701 / 1638400000000 : ℚ) _ hsp_1_2_3gt hvsplit (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
  · simp only [if_neg hvsplit]
    have hv32 : (3 / 32 : ℚ) ≤ v := le_of_not_ge hvsplit
    exact bern3_nonneg v (3 / 32 : ℚ) (1 / 2 : ℚ) (37523975263 / 14659200000000 : ℚ) (86037587221 / 2198880000000 : ℚ) (46971535337 / 257681250000 : ℚ) (1132775201 / 5368359375 : ℚ) _ hv32 hv1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)

private lemma parab_BoxB1_3 (v e : ℚ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2)
    (he0 : (377 / 4000 : ℚ) ≤ e) (he1 : e ≤ (473 / 5000 : ℚ)) :
    0 ≤ (1 + 2 * v) / 50 + (1 + 4 * v) / (1 + 2 * v) * (if v ≤ 3 / 32 then (1 / 50 + 2 * v / 25 + 4 * v ^ 2 / 25 + 5 * v ^ 3 / 16) else (1 / 50 + 43 * v / 509 + 10 * v ^ 2 / 81)) + (3 / 50 : ℚ) * (2 * v) ^ 2 + ((36 / 625 : ℚ) - 2 * v) * e + (-1 / 200 : ℚ) - 1 / 25 := by
  have h12v : (0 : ℚ) < 1 + 2 * v := by linarith
  have hlo := parab_BoxB1_3_lo v hv0 hv1
  have hhi := parab_BoxB1_3_hi v hv0 hv1
  have hlin : (1 + 2 * v) ^ 2 / 50 + (1 + 4 * v) * (if v ≤ 3 / 32 then (1 / 50 + 2 * v / 25 + 4 * v ^ 2 / 25 + 5 * v ^ 3 / 16) else (1 / 50 + 43 * v / 509 + 10 * v ^ 2 / 81)) + (1 + 2 * v) * ((3 / 50 : ℚ) * (2 * v) ^ 2 + ((36 / 625 : ℚ) - 2 * v) * e + (-1 / 200 : ℚ) - 1 / 25) =
      ((((473 / 5000 : ℚ) - e) * ((1 + 2 * v) ^ 2 / 50 + (1 + 4 * v) * (if v ≤ 3 / 32 then (1 / 50 + 2 * v / 25 + 4 * v ^ 2 / 25 + 5 * v ^ 3 / 16) else (1 / 50 + 43 * v / 509 + 10 * v ^ 2 / 81)) + (1 + 2 * v) * ((3 / 50 : ℚ) * (2 * v) ^ 2 + ((36 / 625 : ℚ) - 2 * v) * (377 / 4000 : ℚ) + (-1 / 200 : ℚ) - 1 / 25)) +
        (e - (377 / 4000 : ℚ)) * ((1 + 2 * v) ^ 2 / 50 + (1 + 4 * v) * (if v ≤ 3 / 32 then (1 / 50 + 2 * v / 25 + 4 * v ^ 2 / 25 + 5 * v ^ 3 / 16) else (1 / 50 + 43 * v / 509 + 10 * v ^ 2 / 81)) + (1 + 2 * v) * ((3 / 50 : ℚ) * (2 * v) ^ 2 + ((36 / 625 : ℚ) - 2 * v) * (473 / 5000 : ℚ) + (-1 / 200 : ℚ) - 1 / 25))) / (7 / 20000 : ℚ)) := by
    field_simp <;> ring
  have hnum_e : 0 ≤ (1 + 2 * v) ^ 2 / 50 + (1 + 4 * v) * (if v ≤ 3 / 32 then (1 / 50 + 2 * v / 25 + 4 * v ^ 2 / 25 + 5 * v ^ 3 / 16) else (1 / 50 + 43 * v / 509 + 10 * v ^ 2 / 81)) + (1 + 2 * v) * ((3 / 50 : ℚ) * (2 * v) ^ 2 + ((36 / 625 : ℚ) - 2 * v) * e + (-1 / 200 : ℚ) - 1 / 25) := by
    rw [hlin]; exact div_nonneg (add_nonneg (mul_nonneg (by linarith) hlo) (mul_nonneg (by linarith) hhi)) (by norm_num)
  have hid2 : (1 + 2 * v) * ((1 + 2 * v) / 50 + (1 + 4 * v) / (1 + 2 * v) * (if v ≤ 3 / 32 then (1 / 50 + 2 * v / 25 + 4 * v ^ 2 / 25 + 5 * v ^ 3 / 16) else (1 / 50 + 43 * v / 509 + 10 * v ^ 2 / 81)) + (3 / 50 : ℚ) * (2 * v) ^ 2 + ((36 / 625 : ℚ) - 2 * v) * e + (-1 / 200 : ℚ) - 1 / 25) =
      (1 + 2 * v) ^ 2 / 50 + (1 + 4 * v) * (if v ≤ 3 / 32 then (1 / 50 + 2 * v / 25 + 4 * v ^ 2 / 25 + 5 * v ^ 3 / 16) else (1 / 50 + 43 * v / 509 + 10 * v ^ 2 / 81)) + (1 + 2 * v) * ((3 / 50 : ℚ) * (2 * v) ^ 2 + ((36 / 625 : ℚ) - 2 * v) * e + (-1 / 200 : ℚ) - 1 / 25) := by
    field_simp [h12v.ne'] <;> ring
  exact nonneg_of_mul_nonneg_right (by rw [hid2]; exact hnum_e) h12v


private lemma complementary_half_ordered {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hTF : H.CliqueFree 3)
    (hH : ∀ S : Set W, 2 * S.ncard + 1 ≥ Fintype.card W →
      50 * (H.induce S).edgeSet.ncard > Fintype.card W ^ 2)
    (hEven : Even (Fintype.card W))
    (A B : Finset W) (hdisjAB : Disjoint A B) (hunionAB : A ∪ B = Finset.univ) (hAB : #A ≤ #B) :
    let va : ℚ := ((#B : ℚ) - (#A : ℚ)) / (2 * (Fintype.card W : ℚ))
    let e : ℚ := (H.edgeSet.ncard : ℚ) / (Fintype.card W : ℚ) ^ 2
    (1 + 2 * va) / 50 + (1 + 4 * va) / (1 + 2 * va) *
      (if va ≤ 3 / 32 then (1 / 50 + 2 * va / 25 + 4 * va ^ 2 / 25 + 5 * va ^ 3 / 16)
       else (1 / 50 + 43 * va / 509 + 10 * va ^ 2 / 81)) - 2 * va * e <
      (((H.induce (A : Set W)).edgeSet.ncard : ℚ) + ((H.induce (B : Set W)).edgeSet.ncard : ℚ)) / (Fintype.card W : ℚ) ^ 2 := by
  classical
  intro va e
  have hn12 : 12 ≤ Fintype.card W := OMA.R_Erdos128_erdos_128_R2.twelve_le_card H hTF hH
  have hN_pos : (0 : ℚ) < (Fintype.card W : ℚ) := by exact_mod_cast (by omega : 0 < Fintype.card W)
  obtain ⟨k, hk⟩ := hEven
  have hN2k : Fintype.card W = 2 * k := by omega
  have hAB_sum : #A + #B = 2 * k := by
    have : #A + #B = Fintype.card W := by rw [← Finset.card_union_of_disjoint hdisjAB, hunionAB, Finset.card_univ]
    omega
  set t := #B - k
  have hB_eq : #B = k + t := by omega
  have hva_eq : va = (t : ℚ) / (Fintype.card W : ℚ) := by
    have h1 : (#B : ℤ) - (#A : ℤ) = 2 * (t : ℤ) := by omega
    have h1q : (#B : ℚ) - (#A : ℚ) = 2 * (t : ℚ) := by exact_mod_cast h1
    dsimp [va]; rw [h1q]; field_simp [hN_pos.ne'] <;> ring
  have hva_nn : 0 ≤ va := by rw [hva_eq]; positivity
  have h12va_pos : (0 : ℚ) < 1 + 2 * va := by linarith
  have hcubicB := induce_edgeSet_gt_cubic H hTF hH B (by omega)
  have hB_v_eq : ((#B - Fintype.card W / 2 : ℕ) : ℚ) / (Fintype.card W : ℚ) = va := by
    have : #B - Fintype.card W / 2 = t := by omega
    rw [this]; exact hva_eq.symm
  rw [hB_v_eq] at hcubicB
  set fc : ℚ := if va ≤ 3 / 32 then (1 / 50 + 2 * va / 25 + 4 * va ^ 2 / 25 + 5 * va ^ 3 / 16)
    else (1 / 50 + 43 * va / 509 + 10 * va ^ 2 / 81)
  have hB_gt : (Fintype.card W : ℚ) ^ 2 * fc < ((H.induce (B : Set W)).edgeSet.ncard : ℚ) := hcubicB
  by_cases ht0 : t = 0
  · have hva0 : va = 0 := by rw [hva_eq, ht0]; simp
    have hA50 : Fintype.card W ^ 2 < 50 * (H.induce (A : Set W)).edgeSet.ncard :=
      hH (A : Set W) (by rw [Set.ncard_coe_finset]; omega)
    have hB50 : Fintype.card W ^ 2 < 50 * (H.induce (B : Set W)).edgeSet.ncard :=
      hH (B : Set W) (by rw [Set.ncard_coe_finset]; omega)
    have hA_gt : (Fintype.card W : ℚ) ^ 2 < 50 * ((H.induce (A : Set W)).edgeSet.ncard : ℚ) := by exact_mod_cast hA50
    have hB_gt0 : (Fintype.card W : ℚ) ^ 2 < 50 * ((H.induce (B : Set W)).edgeSet.ncard : ℚ) := by exact_mod_cast hB50
    rw [hva0]
    simp only [mul_zero, add_zero, sub_zero]
    norm_num
    rw [lt_div_iff₀ (sq_pos_of_pos hN_pos)]
    linarith
  · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
    have htB : t ≤ #B := by omega
    have hB_ge1 : 1 ≤ #B := by omega
    have hB_ge2 : 2 ≤ #B := by omega
    have hchoose_pos : (0 : ℚ) < ((#B).choose t : ℚ) := by exact_mod_cast Nat.choose_pos htB
    have hperT : ∀ T ∈ B.powersetCard t,
        ((Fintype.card W : ℚ) ^ 2 / 50 : ℚ) < ((H.induce ((A ∪ T : Finset W) : Set W)).edgeSet.ncard : ℚ) := by
      intro T hT
      have hTc : #T = t := (Finset.mem_powersetCard.mp hT).2
      have hdisjT : Disjoint A T := hdisjAB.mono_right (Finset.mem_powersetCard.mp hT).1
      have hcard : #(A ∪ T) = k := by rw [Finset.card_union_of_disjoint hdisjT, hTc]; omega
      have h50 : Fintype.card W ^ 2 < 50 * (H.induce ((A ∪ T : Finset W) : Set W)).edgeSet.ncard :=
        hH ((A ∪ T : Finset W) : Set W) (by rw [Set.ncard_coe_finset, hcard]; omega)
      have h50q : (Fintype.card W : ℚ) ^ 2 < 50 * ((H.induce ((A ∪ T : Finset W) : Set W)).edgeSet.ncard : ℚ) := by
        exact_mod_cast h50
      linarith
    have hsum_gt : ((#B).choose t : ℚ) * (2 * ((Fintype.card W : ℚ) ^ 2 / 50)) <
        ∑ T ∈ B.powersetCard t, 2 * ((H.induce ((A ∪ T : Finset W) : Set W)).edgeSet.ncard : ℚ) := by
      have hlt : ∑ _T ∈ B.powersetCard t, (2 * ((Fintype.card W : ℚ) ^ 2 / 50)) <
          ∑ T ∈ B.powersetCard t, 2 * ((H.induce ((A ∪ T : Finset W) : Set W)).edgeSet.ncard : ℚ) := by
        apply Finset.sum_lt_sum_of_nonempty
        · obtain ⟨T, hT⟩ := Finset.exists_subset_card_eq htB
          exact ⟨T, Finset.mem_powersetCard.mpr hT⟩
        · intro T hT; linarith [hperT T hT]
      simpa [Finset.card_powersetCard] using hlt
    have hsum_eq := powersetCard_union_induce_sum H A B hdisjAB t ht1 htB
    have hcross_eq := partition_edges_cross H A B hdisjAB hunionAB
    rw [hsum_eq, hcross_eq] at hsum_gt
    set b : ℕ := #B
    have hb_pos : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (by omega : 0 < b)
    have hb1_pos : (0 : ℚ) < ((b - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < b - 1)
    set q : ℚ := (t : ℚ) / (b : ℚ)
    set q2 : ℚ := if 2 ≤ t then (((b - 2).choose (t - 2) : ℕ) : ℚ) / (b.choose t : ℚ) else 0
    have hq1_eq : (((b - 1).choose (t - 1) : ℕ) : ℚ) / (b.choose t : ℚ) = q := by
      have hmq : (b : ℚ) * (((b - 1).choose (t - 1) : ℕ) : ℚ) = (t : ℚ) * (b.choose t : ℚ) := by
        exact_mod_cast nat_mul_choose_pred b t hB_ge1 ht1
      rw [div_eq_div_iff hchoose_pos.ne' hb_pos.ne']; linarith
    have hq2_le : q2 ≤ q ^ 2 := by
      by_cases ht2 : 2 ≤ t
      · have hmq2 : (b : ℚ) * ((b - 1 : ℕ) : ℚ) * (((b - 2).choose (t - 2) : ℕ) : ℚ) =
            (t : ℚ) * ((t - 1 : ℕ) : ℚ) * (b.choose t : ℚ) := by
          exact_mod_cast nat_mul_choose_pred2 b t hB_ge2 ht2
        have hq2_val : q2 = ((t : ℚ) * ((t - 1 : ℕ) : ℚ)) / ((b : ℚ) * ((b - 1 : ℕ) : ℚ)) := by
          dsimp [q2]; rw [if_pos ht2, div_eq_div_iff hchoose_pos.ne' (mul_pos hb_pos hb1_pos).ne']; linarith
        rw [hq2_val]; dsimp [q]
        rw [div_pow, div_le_div_iff₀ (mul_pos hb_pos hb1_pos) (sq_pos_of_pos hb_pos)]
        have ht1q : ((t - 1 : ℕ) : ℚ) = (t : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
        have hb1q : ((b - 1 : ℕ) : ℚ) = (b : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
        have htb : (t : ℚ) ≤ (b : ℚ) := by exact_mod_cast htB
        have ht_nn : (0 : ℚ) ≤ (t : ℚ) := Nat.cast_nonneg t
        rw [ht1q, hb1q]
        have hid : (t : ℚ) * ((t : ℚ) - 1) * (b : ℚ) ^ 2 + (t : ℚ) * (b : ℚ) * ((b : ℚ) - (t : ℚ)) =
            (t : ℚ) ^ 2 * ((b : ℚ) * ((b : ℚ) - 1)) := by ring
        have hrem : 0 ≤ (t : ℚ) * (b : ℚ) * ((b : ℚ) - (t : ℚ)) :=
          mul_nonneg (mul_nonneg ht_nn hb_pos.le) (by linarith)
        linarith
      · have hq20 : q2 = 0 := if_neg ht2
        rw [hq20]
        exact sq_nonneg q
    have hdiv_gt : (Fintype.card W : ℚ) ^ 2 / 50 < ((H.induce (A : Set W)).edgeSet.ncard : ℚ) +
        q * ((H.edgeSet.ncard : ℚ) - ((H.induce (A : Set W)).edgeSet.ncard : ℚ) - ((H.induce (B : Set W)).edgeSet.ncard : ℚ)) +
        q2 * ((H.induce (B : Set W)).edgeSet.ncard : ℚ) := by
      have hlt := div_lt_div_of_pos_right hsum_gt (by positivity : (0 : ℚ) < 2 * (b.choose t : ℚ))
      clear hsum_gt
      have hL : (b.choose t : ℚ) * (2 * ((Fintype.card W : ℚ) ^ 2 / 50)) / (2 * (b.choose t : ℚ)) = (Fintype.card W : ℚ) ^ 2 / 50 := by
        field_simp [hchoose_pos.ne']
      set eA := ((H.induce (A : Set W)).edgeSet.ncard : ℚ)
      set eB := ((H.induce (B : Set W)).edgeSet.ncard : ℚ)
      set eC := (H.edgeSet.ncard : ℚ) - eA - eB
      have hR : ((b.choose t : ℚ) * (2 * eA) + (((b - 1).choose (t - 1) : ℕ) : ℚ) * (2 * eC) +
            (if 2 ≤ t then (((b - 2).choose (t - 2) : ℕ) : ℚ) else 0) * (2 * eB)) / (2 * (b.choose t : ℚ)) =
          eA + q * eC + q2 * eB := by
        rw [add_div, add_div]
        have c1 : (b.choose t : ℚ) * (2 * eA) / (2 * (b.choose t : ℚ)) = eA := by field_simp [hchoose_pos.ne']
        have c2 : (((b - 1).choose (t - 1) : ℕ) : ℚ) * (2 * eC) / (2 * (b.choose t : ℚ)) = q * eC := by
          rw [← hq1_eq]; ring
        have c3 : (if 2 ≤ t then (((b - 2).choose (t - 2) : ℕ) : ℚ) else 0) * (2 * eB) / (2 * (b.choose t : ℚ)) = q2 * eB := by
          by_cases ht2 : 2 ≤ t
          · dsimp [q2]; rw [if_pos ht2, if_pos ht2]; ring
          · dsimp [q2]; rw [if_neg ht2, if_neg ht2]; ring
        rw [c1, c2, c3]
      change _ < _ at hlt
      rw [hL, hR] at hlt
      exact hlt
    have hB_nn : (0 : ℚ) ≤ ((H.induce (B : Set W)).edgeSet.ncard : ℚ) := Nat.cast_nonneg _
    have hq2_eB : q2 * ((H.induce (B : Set W)).edgeSet.ncard : ℚ) ≤ q ^ 2 * ((H.induce (B : Set W)).edgeSet.ncard : ℚ) :=
      mul_le_mul_of_nonneg_right hq2_le hB_nn
    have hdiv_gt2 : (Fintype.card W : ℚ) ^ 2 / 50 < (1 - q) * ((H.induce (A : Set W)).edgeSet.ncard : ℚ) +
        q * (H.edgeSet.ncard : ℚ) - q * (1 - q) * ((H.induce (B : Set W)).edgeSet.ncard : ℚ) := by linarith
    have hbk : (b : ℚ) = (k : ℚ) + (t : ℚ) := by exact_mod_cast hB_eq
    have hNk2 : (Fintype.card W : ℚ) = 2 * (k : ℚ) := by exact_mod_cast hN2k
    have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 0 < k)
    have h1mq_eq : 1 - q = (k : ℚ) / (b : ℚ) := by dsimp [q]; rw [hbk]; field_simp [hb_pos.ne'] <;> ring
    have h1mq_pos : 0 < 1 - q := by rw [h1mq_eq]; exact div_pos hk_pos hb_pos
    have hinv_eq : (1 - q)⁻¹ = 1 + 2 * va := by rw [h1mq_eq, inv_div, hva_eq, hbk, hNk2]; field_simp [hk_pos.ne']
    have hq_inv : q / (1 - q) = 2 * va := by dsimp [q]; rw [h1mq_eq, hva_eq, hNk2]; field_simp [hb_pos.ne', hk_pos.ne']
    have h1pq_eq : 1 + q = (1 + 4 * va) / (1 + 2 * va) := by dsimp [q]; rw [hva_eq, hbk, hNk2]; field_simp [hk_pos.ne'] <;> ring
    have h1pq_pos : 0 < 1 + q := by have : 0 ≤ q := div_nonneg (Nat.cast_nonneg t) hb_pos.le; linarith
    have hA_gt : (1 + 2 * va) * ((Fintype.card W : ℚ) ^ 2 / 50) - 2 * va * (H.edgeSet.ncard : ℚ) +
        q * ((H.induce (B : Set W)).edgeSet.ncard : ℚ) < ((H.induce (A : Set W)).edgeSet.ncard : ℚ) := by
      have hdv := div_lt_div_of_pos_right hdiv_gt2 h1mq_pos
      have hR : ((1 - q) * ((H.induce (A : Set W)).edgeSet.ncard : ℚ) +
          q * (H.edgeSet.ncard : ℚ) - q * (1 - q) * ((H.induce (B : Set W)).edgeSet.ncard : ℚ)) / (1 - q) =
          ((H.induce (A : Set W)).edgeSet.ncard : ℚ) + 2 * va * (H.edgeSet.ncard : ℚ) -
            q * ((H.induce (B : Set W)).edgeSet.ncard : ℚ) := by
        have ht1' : q * (H.edgeSet.ncard : ℚ) / (1 - q) = 2 * va * (H.edgeSet.ncard : ℚ) := by rw [← hq_inv]; ring
        have ht2' : q * (1 - q) * ((H.induce (B : Set W)).edgeSet.ncard : ℚ) / (1 - q) = q * ((H.induce (B : Set W)).edgeSet.ncard : ℚ) := by
          field_simp [h1mq_pos.ne']
        have ht3' : (1 - q) * ((H.induce (A : Set W)).edgeSet.ncard : ℚ) / (1 - q) = ((H.induce (A : Set W)).edgeSet.ncard : ℚ) := by
          field_simp [h1mq_pos.ne']
        rw [sub_div, add_div, ht1', ht2', ht3']
      have h50t : ((Fintype.card W : ℚ) ^ 2 / 50) / (1 - q) = (1 + 2 * va) * ((Fintype.card W : ℚ) ^ 2 / 50) := by
        rw [← hinv_eq, div_eq_mul_inv]; ring
      linarith
    have hAB_gt : (1 + 2 * va) * ((Fintype.card W : ℚ) ^ 2 / 50) - 2 * va * (H.edgeSet.ncard : ℚ) +
        (1 + q) * ((Fintype.card W : ℚ) ^ 2 * fc) <
        ((H.induce (A : Set W)).edgeSet.ncard : ℚ) + ((H.induce (B : Set W)).edgeSet.ncard : ℚ) := by
      have hBscale := mul_lt_mul_of_pos_left hB_gt h1pq_pos
      linarith
    rw [h1pq_eq] at hAB_gt
    have hdiv := div_lt_div_of_pos_right hAB_gt (sq_pos_of_pos hN_pos)
    have hEqL : ((1 + 2 * va) * ((Fintype.card W : ℚ) ^ 2 / 50) - 2 * va * (H.edgeSet.ncard : ℚ) +
          (1 + 4 * va) / (1 + 2 * va) * ((Fintype.card W : ℚ) ^ 2 * fc)) / (Fintype.card W : ℚ) ^ 2 =
        (1 + 2 * va) / 50 + (1 + 4 * va) / (1 + 2 * va) * fc - 2 * va * e := by
      dsimp [e]; field_simp [hN_pos.ne', h12va_pos.ne'] <;> ring
    linarith

private lemma complementary_half_parabola {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hTF : H.CliqueFree 3)
    (hH : ∀ S : Set W, 2 * S.ncard + 1 ≥ Fintype.card W →
      50 * (H.induce S).edgeSet.ncard > Fintype.card W ^ 2)
    (hEven : Even (Fintype.card W))
    (S₁ S₂ : Finset W) (hdisj : Disjoint S₁ S₂) (hunion : S₁ ∪ S₂ = Finset.univ) :
    let v : ℚ := |(#S₂ : ℚ) - (#S₁ : ℚ)| / (2 * (Fintype.card W : ℚ))
    let e : ℚ := (H.edgeSet.ncard : ℚ) / (Fintype.card W : ℚ) ^ 2
    0 ≤ v ∧ v ≤ 1 / 2 ∧
    (1 + 2 * v) / 50 + (1 + 4 * v) / (1 + 2 * v) *
      (if v ≤ 3 / 32 then (1 / 50 + 2 * v / 25 + 4 * v ^ 2 / 25 + 5 * v ^ 3 / 16)
       else (1 / 50 + 43 * v / 509 + 10 * v ^ 2 / 81)) - 2 * v * e <
      (((H.induce (S₁ : Set W)).edgeSet.ncard : ℚ) + ((H.induce (S₂ : Set W)).edgeSet.ncard : ℚ)) / (Fintype.card W : ℚ) ^ 2 := by
  classical
  intro v e
  have hn12 : 12 ≤ Fintype.card W := OMA.R_Erdos128_erdos_128_R2.twelve_le_card H hTF hH
  have hN_pos : (0 : ℚ) < (Fintype.card W : ℚ) := by exact_mod_cast (by omega : 0 < Fintype.card W)
  have hcard_sum : #S₁ + #S₂ = Fintype.card W := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hv0 : 0 ≤ v := by dsimp [v]; positivity
  have hv1 : v ≤ 1 / 2 := by
    have habs : |(#S₂ : ℚ) - (#S₁ : ℚ)| ≤ (Fintype.card W : ℚ) := by
      have hq : (#S₁ : ℚ) + (#S₂ : ℚ) = (Fintype.card W : ℚ) := by exact_mod_cast hcard_sum
      rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg (#S₁ : ℕ) : (0 : ℚ) ≤ #S₁), (Nat.cast_nonneg (#S₂ : ℕ) : (0 : ℚ) ≤ #S₂)]
    dsimp [v]; rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨hv0, hv1, ?_⟩
  by_cases h12 : #S₁ ≤ #S₂
  · have hv_eq : v = ((#S₂ : ℚ) - (#S₁ : ℚ)) / (2 * (Fintype.card W : ℚ)) := by
      have hq : (#S₁ : ℚ) ≤ (#S₂ : ℚ) := by exact_mod_cast h12
      dsimp [v]; rw [abs_of_nonneg (by linarith)]
    simpa only [hv_eq, e] using complementary_half_ordered H hTF hH hEven S₁ S₂ hdisj hunion h12
  · have h21 : #S₂ ≤ #S₁ := by omega
    have hv_eq : v = ((#S₁ : ℚ) - (#S₂ : ℚ)) / (2 * (Fintype.card W : ℚ)) := by
      have hq : (#S₂ : ℚ) ≤ (#S₁ : ℚ) := by exact_mod_cast h21
      dsimp [v]; rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have res := complementary_half_ordered H hTF hH hEven S₂ S₁ hdisj.symm (by rw [Finset.union_comm, hunion]) h21
    rw [add_comm ((H.induce (S₂ : Set W)).edgeSet.ncard : ℚ)] at res
    simpa only [hv_eq, e] using res


private lemma cut_sum_nonneg {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj]
    (hTF : H.CliqueFree 3)
    (hH : ∀ S : Set W, 2 * S.ncard + 1 ≥ Fintype.card W →
      50 * (H.induce S).edgeSet.ncard > Fintype.card W ^ 2)
    (hEven : Even (Fintype.card W))
    (b01 b02 b12 : Bool)
    (r8 : ℕ → ℤ) (hr8 : ∀ i : Fin 8, r8 i.1 = 1 ∨ r8 i.1 = -1)
    (y A m_e b_e D : ℚ)
    (hy : 0 ≤ y) (hD : 0 ≤ D)
    (hparab : ∀ v : ℚ, 0 ≤ v → v ≤ 1 / 2 →
      0 ≤ (1 + 2 * v) / 50 + (1 + 4 * v) / (1 + 2 * v) *
        (if v ≤ 3 / 32 then (1 / 50 + 2 * v / 25 + 4 * v ^ 2 / 25 + 5 * v ^ 3 / 16)
         else (1 / 50 + 43 * v / 509 + 10 * v ^ 2 / 81)) +
        A * (2 * v) ^ 2 + (m_e - 2 * v) * ((H.edgeSet.ncard : ℚ) / (Fintype.card W : ℚ) ^ 2) + b_e - 1 / 25)
    (fcut : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → ℤ)
    (hfcut : ∀ e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool,
      ((fcut e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : ℤ) : ℚ) =
        if e01 == b01 && e02 == b02 && e12 == b12 then
          let mu := (if e03 then 1 else 0) + (if e13 then 2 else 0) + (if e23 then 4 else 0)
          let mv := (if e04 then 1 else 0) + (if e14 then 2 else 0) + (if e24 then 4 else 0)
          let rp : ℚ := ((r8 mu * r8 mv : ℤ) : ℚ)
          D * y * ((b_e - 1 / 25) + A * rp +
            if e34 then (1 / 2 + m_e) / 2 + (1 / 4) * rp else 0)
        else 0) :
    0 ≤ ∑ v : Fin 5 → W, ((fcut
      (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3)))
      (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3)))
      (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4)))
      (decide (H.Adj (v 3) (v 4))) : ℤ) : ℚ) := by
  classical
  let e32 : (Fin 3 → W) × (W × W) ≃ (Fin 5 → W) :=
    { toFun := fun p i =>
        if i.1 = 0 then p.1 0 else if i.1 = 1 then p.1 1 else if i.1 = 2 then p.1 2 else if i.1 = 3 then p.2.1 else p.2.2
      invFun := fun v => (fun i => if i.1 = 0 then v 0 else if i.1 = 1 then v 1 else v 2, (v 3, v 4))
      left_inv := fun ⟨a, u, w⟩ => by
        ext x
        · fin_cases x <;> rfl
        · rfl
        · rfl
      right_inv := fun v => by funext i; fin_cases i <;> rfl }
  have hsum_eq : ∑ v : Fin 5 → W, ((fcut
      (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3)))
      (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3)))
      (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4)))
      (decide (H.Adj (v 3) (v 4))) : ℤ) : ℚ) =
      ∑ p : (Fin 3 → W) × (W × W), ((fcut
        (decide (H.Adj (p.1 0) (p.1 1))) (decide (H.Adj (p.1 0) (p.1 2))) (decide (H.Adj (p.1 0) p.2.1))
        (decide (H.Adj (p.1 0) p.2.2)) (decide (H.Adj (p.1 1) (p.1 2))) (decide (H.Adj (p.1 1) p.2.1))
        (decide (H.Adj (p.1 1) p.2.2)) (decide (H.Adj (p.1 2) p.2.1)) (decide (H.Adj (p.1 2) p.2.2))
        (decide (H.Adj p.2.1 p.2.2)) : ℤ) : ℚ) := by
    refine (Fintype.sum_equiv e32 _ _ fun p => ?_).symm
    rfl
  rw [hsum_eq, Fintype.sum_prod_type]
  apply Finset.sum_nonneg
  intro a _
  rw [Fintype.sum_prod_type]
  by_cases ha : (decide (H.Adj (a 0) (a 1)) == b01 &&
      decide (H.Adj (a 0) (a 2)) == b02 && decide (H.Adj (a 1) (a 2)) == b12) = true
  · let rW : W → ℤ := fun w =>
      r8 ((if H.Adj (a 0) w then 1 else 0) + (if H.Adj (a 1) w then 2 else 0) + (if H.Adj (a 2) w then 4 else 0))
    have hrW : ∀ w : W, rW w = 1 ∨ rW w = -1 := by
      intro w
      let idx : ℕ := (if H.Adj (a 0) w then 1 else 0) + (if H.Adj (a 1) w then 2 else 0) + (if H.Adj (a 2) w then 4 else 0)
      have hlt : idx < 8 := by dsimp [idx]; split_ifs <;> omega
      exact hr8 ⟨idx, hlt⟩
    obtain ⟨hdisj, hunion, hquad, hedges⟩ := sum_adj_one_add_sign_mul H rW hrW
    let S₁ := Finset.univ.filter (fun w => rW w = -1)
    let S₂ := Finset.univ.filter (fun w => rW w = 1)
    have hrewrite : ∑ u : W, ∑ w : W, ((fcut
        (decide (H.Adj (a 0) (a 1))) (decide (H.Adj (a 0) (a 2))) (decide (H.Adj (a 0) u))
        (decide (H.Adj (a 0) w)) (decide (H.Adj (a 1) (a 2))) (decide (H.Adj (a 1) u))
        (decide (H.Adj (a 1) w)) (decide (H.Adj (a 2) u)) (decide (H.Adj (a 2) w))
        (decide (H.Adj u w)) : ℤ) : ℚ) =
        D * y * (
          (b_e - 1 / 25) * (Fintype.card W : ℚ) ^ 2 +
          A * (∑ u : W, ∑ w : W, ((rW u * rW w : ℤ) : ℚ)) +
          (m_e / 2) * (∑ u : W, ∑ w : W, (if H.Adj u w then (1 : ℚ) else 0)) +
          (1 / 4) * (∑ u : W, ∑ w : W, (if H.Adj u w then (1 + (rW u * rW w : ℤ) : ℚ) else 0))
        ) := by
      have hterm : ∀ u w : W,
          ((fcut (decide (H.Adj (a 0) (a 1))) (decide (H.Adj (a 0) (a 2))) (decide (H.Adj (a 0) u))
            (decide (H.Adj (a 0) w)) (decide (H.Adj (a 1) (a 2))) (decide (H.Adj (a 1) u))
            (decide (H.Adj (a 1) w)) (decide (H.Adj (a 2) u)) (decide (H.Adj (a 2) w))
            (decide (H.Adj u w)) : ℤ) : ℚ) =
            D * y * ((b_e - 1 / 25) + A * ((rW u * rW w : ℤ) : ℚ) +
              (m_e / 2) * (if H.Adj u w then (1 : ℚ) else 0) +
              (1 / 4) * (if H.Adj u w then (1 + (rW u * rW w : ℤ) : ℚ) else 0)) := by
        intro u w
        rw [hfcut, if_pos ha]
        dsimp [rW]
        by_cases hadj : H.Adj u w
        · simp only [hadj, decide_eq_true_eq, if_true, if_false]; push_cast; ring
        · simp only [hadj, decide_eq_true_eq, if_true, if_false]; push_cast; ring
      simp_rw [hterm]
      rw [show (∑ u : W, ∑ w : W, D * y * ((b_e - 1 / 25) + A * ((rW u * rW w : ℤ) : ℚ) +
          (m_e / 2) * (if H.Adj u w then (1 : ℚ) else 0) +
          (1 / 4) * (if H.Adj u w then (1 + (rW u * rW w : ℤ) : ℚ) else 0))) =
          D * y * ∑ u : W, ∑ w : W, ((b_e - 1 / 25) + A * ((rW u * rW w : ℤ) : ℚ) +
          (m_e / 2) * (if H.Adj u w then (1 : ℚ) else 0) +
          (1 / 4) * (if H.Adj u w then (1 + (rW u * rW w : ℤ) : ℚ) else 0)) from by
        simp_rw [← Finset.mul_sum]]
      congr 1
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    rw [hrewrite, hquad, hedges, sum_adj_eq_two_mul_edges H]
    obtain ⟨hv0, hv1, hcomp⟩ := complementary_half_parabola H hTF hH hEven S₁ S₂ hdisj hunion
    set vq : ℚ := |(#S₂ : ℚ) - (#S₁ : ℚ)| / (2 * (Fintype.card W : ℚ))
    set eq : ℚ := (H.edgeSet.ncard : ℚ) / (Fintype.card W : ℚ) ^ 2
    have hp := hparab vq hv0 hv1
    have hn12 : 12 ≤ Fintype.card W := OMA.R_Erdos128_erdos_128_R2.twelve_le_card H hTF hH
    have hN_pos : (0 : ℚ) < (Fintype.card W : ℚ) := by exact_mod_cast (by omega : 0 < Fintype.card W)
    have hcomb : 0 < (((H.induce (S₁ : Set W)).edgeSet.ncard : ℚ) + ((H.induce (S₂ : Set W)).edgeSet.ncard : ℚ)) /
        (Fintype.card W : ℚ) ^ 2 + A * (2 * vq) ^ 2 + m_e * eq + b_e - 1 / 25 := by linarith
    have hid_scale : (b_e - 1 / 25) * (Fintype.card W : ℚ) ^ 2 + A * ((#S₂ : ℚ) - (#S₁ : ℚ)) ^ 2 +
        m_e / 2 * (2 * (H.edgeSet.ncard : ℚ)) +
        1 / 4 * (4 * (((H.induce (S₁ : Set W)).edgeSet.ncard : ℚ) + ((H.induce (S₂ : Set W)).edgeSet.ncard : ℚ))) =
        (Fintype.card W : ℚ) ^ 2 * ((((H.induce (S₁ : Set W)).edgeSet.ncard : ℚ) + ((H.induce (S₂ : Set W)).edgeSet.ncard : ℚ)) /
          (Fintype.card W : ℚ) ^ 2 + A * (2 * vq) ^ 2 + m_e * eq + b_e - 1 / 25) := by
      have hsq : (2 * vq) ^ 2 = ((#S₂ : ℚ) - (#S₁ : ℚ)) ^ 2 / (Fintype.card W : ℚ) ^ 2 := by
        dsimp [vq]; field_simp [hN_pos.ne'] <;> rw [sq_abs] <;> ring
      dsimp [eq]; rw [hsq]; field_simp [hN_pos.ne'] <;> ring
    change 0 ≤ D * y * _
    rw [hid_scale]
    exact mul_nonneg (mul_nonneg hD hy) (mul_nonneg (sq_nonneg _) hcomb.le)
  · simp_rw [hfcut, if_neg ha]
    simp

private lemma reg_sum_nonneg {W : Type} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj]
    (K : ℕ) (hdeg : ∀ w : W, (H.neighborSet w).ncard = K)
    (c4_val : ℕ) (isLo : Bool) (y rho_lo rho_hi D : ℚ)
    (hy : 0 ≤ y) (hD : 0 ≤ D)
    (hrho_lo : rho_lo * (Fintype.card W : ℚ) ≤ K)
    (hrho_hi : (K : ℚ) ≤ rho_hi * (Fintype.card W : ℚ))
    (freg : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → ℤ)
    (c4fn : Bool → Bool → Bool → Bool → Bool → Bool → ℕ)
    (hfreg : ∀ e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool,
      ((freg e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : ℤ) : ℚ) =
        if c4fn e01 e02 e03 e12 e13 e23 == c4_val then
          D * y * (if isLo then ((if e04 then (1 : ℚ) else 0) - rho_lo)
            else (rho_hi - (if e04 then (1 : ℚ) else 0)))
        else 0) :
    0 ≤ ∑ v : Fin 5 → W, ((freg
      (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3)))
      (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3)))
      (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4)))
      (decide (H.Adj (v 3) (v 4))) : ℤ) : ℚ) := by
  classical
  let e41 : (Fin 4 → W) × W ≃ (Fin 5 → W) :=
    { toFun := fun p i =>
        if i.1 = 0 then p.1 0 else if i.1 = 1 then p.1 1 else if i.1 = 2 then p.1 2 else if i.1 = 3 then p.1 3 else p.2
      invFun := fun v => (fun i => if i.1 = 0 then v 0 else if i.1 = 1 then v 1 else if i.1 = 2 then v 2 else v 3, v 4)
      left_inv := fun ⟨a, w⟩ => by
        ext x
        · fin_cases x <;> rfl
        · rfl
      right_inv := fun v => by funext i; fin_cases i <;> rfl }
  have hsum_eq : ∑ v : Fin 5 → W, ((freg
      (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3)))
      (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3)))
      (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4)))
      (decide (H.Adj (v 3) (v 4))) : ℤ) : ℚ) =
      ∑ p : (Fin 4 → W) × W, ((freg
        (decide (H.Adj (p.1 0) (p.1 1))) (decide (H.Adj (p.1 0) (p.1 2))) (decide (H.Adj (p.1 0) (p.1 3)))
        (decide (H.Adj (p.1 0) p.2)) (decide (H.Adj (p.1 1) (p.1 2))) (decide (H.Adj (p.1 1) (p.1 3)))
        (decide (H.Adj (p.1 1) p.2)) (decide (H.Adj (p.1 2) (p.1 3))) (decide (H.Adj (p.1 2) p.2))
        (decide (H.Adj (p.1 3) p.2)) : ℤ) : ℚ) := by
    refine (Fintype.sum_equiv e41 _ _ fun p => ?_).symm
    rfl
  rw [hsum_eq, Fintype.sum_prod_type]
  apply Finset.sum_nonneg
  intro a _
  by_cases hc : (c4fn (decide (H.Adj (a 0) (a 1))) (decide (H.Adj (a 0) (a 2))) (decide (H.Adj (a 0) (a 3)))
      (decide (H.Adj (a 1) (a 2))) (decide (H.Adj (a 1) (a 3))) (decide (H.Adj (a 2) (a 3))) == c4_val) = true
  · simp_rw [hfreg, if_pos hc, ← Finset.mul_sum]
    have hK : ∑ w : W, (if decide (H.Adj (a 0) w) then (1 : ℚ) else 0) = (K : ℚ) := by
      have hnat : ∑ w : W, (if H.Adj (a 0) w then (1 : ℕ) else 0) = K := by
        rw [← hdeg (a 0), Finset.sum_boole, Nat.cast_id]
        have : Finset.univ.filter (H.Adj (a 0)) = (H.neighborSet (a 0)).toFinset := by
          ext w; simp
        rw [this, ← Set.ncard_eq_toFinset_card']
      have hq : ∑ w : W, (if H.Adj (a 0) w then (1 : ℚ) else 0) = (K : ℚ) := by exact_mod_cast hnat
      simpa [decide_eq_true_eq] using hq
    apply mul_nonneg (mul_nonneg hD hy)
    by_cases hlo : isLo = true
    · simp only [hlo, if_true, Finset.sum_sub_distrib, hK, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      linarith
    · simp only [hlo, Bool.false_eq_true, if_false, Finset.sum_sub_distrib, hK, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      linarith
  · simp_rw [hfreg, if_neg hc]
    simp

private lemma colorable3_ordered {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj]
    (hH_H : ∀ S : Set W, 2 * S.ncard + 1 ≥ Fintype.card W →
      50 * (H.induce S).edgeSet.ncard > Fintype.card W ^ 2)
    (hEven : Even (Fintype.card W))
    (K : ℕ) (hK_deg : ∀ w : W, (H.neighborSet w).ncard = K)
    (A B C : Finset W)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hunion : A ∪ B ∪ C = Finset.univ)
    (hiA : ∀ x ∈ A, ∀ y ∈ A, ¬ H.Adj x y)
    (hiB : ∀ x ∈ B, ∀ y ∈ B, ¬ H.Adj x y)
    (hiC : ∀ x ∈ C, ∀ y ∈ C, ¬ H.Adj x y)
    (hCB : #C ≤ #B) (hBA : #B ≤ #A)
    (hAbnd : 5 * #A < 2 * Fintype.card W) (hBbnd : 5 * #B < 2 * Fintype.card W) :
    6 * Fintype.card W < 25 * K := by
  classical
  have hN_sum : #A + #B + #C = Fintype.card W := by
    rw [← Finset.card_univ, ← hunion, Finset.union_assoc,
      Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hAB, hAC⟩),
      Finset.card_union_of_disjoint hBC]
    ring
  let eXY : Finset W → Finset W → ℕ := fun X Y => ∑ x ∈ X, ∑ y ∈ Y, (if H.Adj x y then 1 else 0)
  have hdeg_sum : ∀ X : Finset W, (∀ x ∈ X, ∀ y ∈ X, ¬ H.Adj x y) →
      ∀ Y Z : Finset W, Disjoint Y Z → X ∪ Y ∪ Z = Finset.univ → Disjoint X Y → Disjoint X Z →
      eXY X Y + eXY X Z = #X * K := by
    intro X hiX Y Z hYZ hXYZ hXY hXZ
    calc eXY X Y + eXY X Z = ∑ x ∈ X, (∑ y ∈ Y, (if H.Adj x y then 1 else 0) + ∑ z ∈ Z, (if H.Adj x z then 1 else 0)) := by
          dsimp [eXY]; rw [← Finset.sum_add_distrib]
      _ = ∑ x ∈ X, ∑ w : W, (if H.Adj x w then 1 else 0) := by
          apply Finset.sum_congr rfl; intro x hx
          have hx0 : ∑ y ∈ X, (if H.Adj x y then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun y hy => if_neg (hiX x hx y hy)
          have hu' : Finset.univ = X ∪ (Y ∪ Z) := by rw [← hXYZ, Finset.union_assoc]
          have huniv : ∑ w : W, (if H.Adj x w then 1 else 0) =
              ∑ w ∈ X, (if H.Adj x w then 1 else 0) +
              (∑ w ∈ Y, (if H.Adj x w then 1 else 0) + ∑ w ∈ Z, (if H.Adj x w then 1 else 0)) := by
            rw [hu', Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hXY, hXZ⟩), Finset.sum_union hYZ]
          omega
      _ = ∑ _x ∈ X, K := by
          apply Finset.sum_congr rfl; intro x _
          rw [← hK_deg x, Finset.sum_boole, Nat.cast_id]
          have hf : Finset.univ.filter (H.Adj x) = (H.neighborSet x).toFinset := by ext w; simp
          rw [hf, ← Set.ncard_eq_toFinset_card']
      _ = #X * K := by simp
  have hsA := hdeg_sum A hiA B C hBC hunion hAB hAC
  have hsB := hdeg_sum B hiB A C hAC (by rw [Finset.union_comm B A]; exact hunion) hAB.symm hBC
  have hsC := hdeg_sum C hiC A B hAB (by
    calc C ∪ A ∪ B = A ∪ B ∪ C := by ext w; simp [or_comm, or_assoc]
      _ = Finset.univ := hunion) hAC.symm hBC.symm
  have hsym_e : ∀ X Y : Finset W, eXY X Y = eXY Y X := fun X Y => by
    dsimp [eXY]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro y _; apply Finset.sum_congr rfl; intro x _; simp only [H.adj_comm]
  rw [hsym_e B A] at hsB
  rw [hsym_e C A, hsym_e C B] at hsC
  have heAC_eq' : 2 * eXY A C = (Fintype.card W - 2 * #B) * K := by
    have hZ : (2 : ℤ) * (eXY A C : ℤ) = ((Fintype.card W : ℤ) - 2 * (#B : ℤ)) * (K : ℤ) := by
      have h1 : (eXY A B : ℤ) + (eXY A C : ℤ) = (#A : ℤ) * (K : ℤ) := by exact_mod_cast hsA
      have h2 : (eXY A B : ℤ) + (eXY B C : ℤ) = (#B : ℤ) * (K : ℤ) := by exact_mod_cast hsB
      have h3 : (eXY A C : ℤ) + (eXY B C : ℤ) = (#C : ℤ) * (K : ℤ) := by exact_mod_cast hsC
      have hS : (#A : ℤ) + (#B : ℤ) + (#C : ℤ) = (Fintype.card W : ℤ) := by exact_mod_cast hN_sum
      have hSK : (#A : ℤ) * (K : ℤ) + (#B : ℤ) * (K : ℤ) + (#C : ℤ) * (K : ℤ) = (Fintype.card W : ℤ) * (K : ℤ) := by
        rw [← add_mul, ← add_mul, hS]
      linarith
    have h2B : 2 * #B ≤ Fintype.card W := by omega
    zify [h2B]
    exact hZ
  let h := Fintype.card W / 2
  have hNh : Fintype.card W = 2 * h := by obtain ⟨h0, hh⟩ := hEven; omega
  let t := h - #A
  have ht1 : 1 ≤ t := by omega
  have htC : t ≤ #C := by omega
  have hCpos : 0 < #C := by omega
  have heA0 : (H.induce (A : Set W)).edgeSet.ncard = 0 := by
    have h2 := sum_adj_induce_finset H A
    have hz : ∑ u ∈ A, ∑ v ∈ A, (if H.Adj u v then (1 : ℚ) else 0) = 0 :=
      Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => if_neg (hiA u hu v hv)
    rw [hz] at h2; exact_mod_cast (by linarith : ((H.induce (A : Set W)).edgeSet.ncard : ℚ) = 0)
  have heC0 : (H.induce (C : Set W)).edgeSet.ncard = 0 := by
    have h2 := sum_adj_induce_finset H C
    have hz : ∑ u ∈ C, ∑ v ∈ C, (if H.Adj u v then (1 : ℚ) else 0) = 0 :=
      Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => if_neg (hiC u hu v hv)
    rw [hz] at h2; exact_mod_cast (by linarith : ((H.induce (C : Set W)).edgeSet.ncard : ℚ) = 0)
  have hsum_eq := powersetCard_union_induce_sum H A C hAC t ht1 htC
  have hperT : ∀ T ∈ C.powersetCard t,
      ((Fintype.card W : ℚ) ^ 2 < 50 * ((H.induce ((A ∪ T : Finset W) : Set W)).edgeSet.ncard : ℚ)) := by
    intro T hT
    have hTc := (Finset.mem_powersetCard.mp hT).2
    have hdisjT := hAC.mono_right (Finset.mem_powersetCard.mp hT).1
    have hge : 2 * ((A ∪ T : Finset W) : Set W).ncard + 1 ≥ Fintype.card W := by
      rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisjT, hTc]; dsimp [t, h]; omega
    exact_mod_cast hH_H ((A ∪ T : Finset W) : Set W) hge
  have hsum_gt : ((#C).choose t : ℚ) * (2 * ((Fintype.card W : ℚ) ^ 2 / 50)) <
      ∑ T ∈ C.powersetCard t, 2 * ((H.induce ((A ∪ T : Finset W) : Set W)).edgeSet.ncard : ℚ) := by
    have hlt : ∑ _T ∈ C.powersetCard t, (2 * ((Fintype.card W : ℚ) ^ 2 / 50)) <
        ∑ T ∈ C.powersetCard t, 2 * ((H.induce ((A ∪ T : Finset W) : Set W)).edgeSet.ncard : ℚ) := by
      apply Finset.sum_lt_sum_of_nonempty
      · obtain ⟨T, hT⟩ := Finset.exists_subset_card_eq htC
        exact ⟨T, Finset.mem_powersetCard.mpr hT⟩
      · intro T hT; linarith [hperT T hT]
    simpa [Finset.card_powersetCard] using hlt
  rw [hsum_eq, heA0, heC0] at hsum_gt
  have hchoose_pos : (0 : ℚ) < ((#C).choose t : ℚ) := by exact_mod_cast Nat.choose_pos htC
  have hmul_ch : (#C : ℚ) * (((#C - 1).choose (t - 1) : ℕ) : ℚ) = (t : ℚ) * ((#C).choose t : ℚ) := by
    exact_mod_cast nat_mul_choose_pred #C t hCpos ht1
  have hmul_gt : (2 * ((Fintype.card W : ℚ) ^ 2 / 50)) * (#C : ℚ) < (2 * (t : ℚ)) * ((eXY A C : ℕ) : ℚ) := by
    have h1 : (#C : ℚ) * (((#C).choose t : ℚ) * (2 * ((Fintype.card W : ℚ) ^ 2 / 50))) < (#C : ℚ) *
        (((#C).choose t : ℚ) * (2 * ((0 : ℕ) : ℚ)) +
        (((#C - 1).choose (t - 1) : ℕ) : ℚ) * (2 * (∑ x ∈ A, ∑ y ∈ C, (if H.Adj x y then (1 : ℚ) else 0))) +
        (if 2 ≤ t then (((#C - 2).choose (t - 2) : ℕ) : ℚ) else 0) * (2 * ((0 : ℕ) : ℚ))) :=
      mul_lt_mul_of_pos_left hsum_gt (by exact_mod_cast hCpos)
    have heXYq : (∑ x ∈ A, ∑ y ∈ C, (if H.Adj x y then (1 : ℚ) else 0)) = ((eXY A C : ℕ) : ℚ) := by
      dsimp [eXY]; push_cast; rfl
    rw [heXYq] at h1
    have hR : (#C : ℚ) * (((#C).choose t : ℚ) * (2 * ((0 : ℕ) : ℚ)) +
        (((#C - 1).choose (t - 1) : ℕ) : ℚ) * (2 * ((eXY A C : ℕ) : ℚ)) +
        (if 2 ≤ t then (((#C - 2).choose (t - 2) : ℕ) : ℚ) else 0) * (2 * ((0 : ℕ) : ℚ))) =
        ((#C).choose t : ℚ) * ((2 * (t : ℚ)) * ((eXY A C : ℕ) : ℚ)) := by
      simp only [Nat.cast_zero, mul_zero, zero_add, add_zero]
      calc (#C : ℚ) * ((((#C - 1).choose (t - 1) : ℕ) : ℚ) * (2 * ((eXY A C : ℕ) : ℚ)))
          = ((#C : ℚ) * (((#C - 1).choose (t - 1) : ℕ) : ℚ)) * (2 * ((eXY A C : ℕ) : ℚ)) := by ring
        _ = ((t : ℚ) * ((#C).choose t : ℚ)) * (2 * ((eXY A C : ℕ) : ℚ)) := by rw [hmul_ch]
        _ = ((#C).choose t : ℚ) * ((2 * (t : ℚ)) * ((eXY A C : ℕ) : ℚ)) := by ring
    rw [hR] at h1
    have hL : (#C : ℚ) * (((#C).choose t : ℚ) * (2 * ((Fintype.card W : ℚ) ^ 2 / 50))) =
        ((#C).choose t : ℚ) * ((2 * ((Fintype.card W : ℚ) ^ 2 / 50)) * (#C : ℚ)) := by ring
    rw [hL] at h1
    exact lt_of_mul_lt_mul_left h1 hchoose_pos.le
  have hnat_gt : Fintype.card W ^ 2 * #C < 25 * t * (2 * eXY A C) := by
    have hq2 : (Fintype.card W : ℚ) ^ 2 * (#C : ℚ) < 25 * (t : ℚ) * ((2 * eXY A C : ℕ) : ℚ) := by
      push_cast; linarith
    exact_mod_cast hq2
  have ht_eq' : 2 * t = Fintype.card W - 2 * #A := by omega
  have h2A : 2 * #A ≤ Fintype.card W := by omega
  have h2B : 2 * #B ≤ Fintype.card W := by omega
  have hkey : 3 * (Fintype.card W - 2 * #A) * (Fintype.card W - 2 * #B) ≤ Fintype.card W * #C := by
    zify [h2A, h2B]
    have hpos1 : (0 : ℤ) ≤ (5 * (Fintype.card W : ℤ) - 12 * (#A : ℤ)) * ((#B : ℤ) - (#C : ℤ)) :=
      mul_nonneg (by omega) (by omega)
    have hpos2 : (0 : ℤ) ≤ (3 * (#A : ℤ) - (Fintype.card W : ℤ)) * (4 * (#A : ℤ) - (Fintype.card W : ℤ)) :=
      mul_nonneg (by omega) (by omega)
    have hC_sub : (#C : ℤ) = (Fintype.card W : ℤ) - (#A : ℤ) - (#B : ℤ) := by omega
    have hid : (2 : ℤ) * ((Fintype.card W : ℤ) * (#C : ℤ) -
        3 * ((Fintype.card W : ℤ) - 2 * (#A : ℤ)) * ((Fintype.card W : ℤ) - 2 * (#B : ℤ))) =
        (5 * (Fintype.card W : ℤ) - 12 * (#A : ℤ)) * ((#B : ℤ) - (#C : ℤ)) +
        (3 * (#A : ℤ) - (Fintype.card W : ℤ)) * (4 * (#A : ℤ) - (Fintype.card W : ℤ)) := by rw [hC_sub]; ring
    linarith
  have hfinal : 6 * Fintype.card W ^ 2 * #C < 25 * (3 * (Fintype.card W - 2 * #A) * (Fintype.card W - 2 * #B)) * K := by
    calc 6 * Fintype.card W ^ 2 * #C = 3 * (2 * (Fintype.card W ^ 2 * #C)) := by ring
      _ < 3 * (2 * (25 * t * (2 * eXY A C))) := by omega
      _ = 3 * (25 * (2 * t) * (2 * eXY A C)) := by ring
      _ = 25 * (3 * (Fintype.card W - 2 * #A) * (Fintype.card W - 2 * #B)) * K := by rw [ht_eq', heAC_eq']; ring
  have hNK : 6 * Fintype.card W ^ 2 * #C < 25 * (Fintype.card W * #C) * K := by
    calc 6 * Fintype.card W ^ 2 * #C < 25 * (3 * (Fintype.card W - 2 * #A) * (Fintype.card W - 2 * #B)) * K := hfinal
      _ ≤ 25 * (Fintype.card W * #C) * K := Nat.mul_le_mul_right K (Nat.mul_le_mul_left 25 hkey)
  have hmul : (6 * Fintype.card W) * (Fintype.card W * #C) < (25 * K) * (Fintype.card W * #C) := by
    calc (6 * Fintype.card W) * (Fintype.card W * #C) = 6 * Fintype.card W ^ 2 * #C := by ring
      _ < 25 * (Fintype.card W * #C) * K := hNK
      _ = (25 * K) * (Fintype.card W * #C) := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

private lemma colorable3_with_max {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj]
    (hH_H : ∀ S : Set W, 2 * S.ncard + 1 ≥ Fintype.card W →
      50 * (H.induce S).edgeSet.ncard > Fintype.card W ^ 2)
    (hEven : Even (Fintype.card W))
    (K : ℕ) (hK_deg : ∀ w : W, (H.neighborSet w).ncard = K)
    (A B C : Finset W)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hunion : A ∪ B ∪ C = Finset.univ)
    (hiA : ∀ x ∈ A, ∀ y ∈ A, ¬ H.Adj x y)
    (hiB : ∀ x ∈ B, ∀ y ∈ B, ¬ H.Adj x y)
    (hiC : ∀ x ∈ C, ∀ y ∈ C, ¬ H.Adj x y)
    (hBA : #B ≤ #A) (hCA : #C ≤ #A)
    (hAbnd : 5 * #A < 2 * Fintype.card W)
    (hBbnd : 5 * #B < 2 * Fintype.card W)
    (hCbnd : 5 * #C < 2 * Fintype.card W) :
    6 * Fintype.card W < 25 * K := by
  by_cases hCB : #C ≤ #B
  · exact colorable3_ordered H hH_H hEven K hK_deg A B C hAB hAC hBC hunion hiA hiB hiC hCB hBA hAbnd hBbnd
  · exact colorable3_ordered H hH_H hEven K hK_deg A C B hAC hAB hBC.symm
      (by rw [Finset.union_right_comm, hunion]) hiA hiC hiB (by omega) hCA hAbnd hCbnd

private lemma colorable3_unordered {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj]
    (hH_H : ∀ S : Set W, 2 * S.ncard + 1 ≥ Fintype.card W →
      50 * (H.induce S).edgeSet.ncard > Fintype.card W ^ 2)
    (hEven : Even (Fintype.card W))
    (K : ℕ) (hK_deg : ∀ w : W, (H.neighborSet w).ncard = K)
    (P0 P1 P2 : Finset W)
    (h01 : Disjoint P0 P1) (h02 : Disjoint P0 P2) (h12 : Disjoint P1 P2)
    (hunion : P0 ∪ P1 ∪ P2 = Finset.univ)
    (hi0 : ∀ x ∈ P0, ∀ y ∈ P0, ¬ H.Adj x y)
    (hi1 : ∀ x ∈ P1, ∀ y ∈ P1, ¬ H.Adj x y)
    (hi2 : ∀ x ∈ P2, ∀ y ∈ P2, ¬ H.Adj x y)
    (hb0 : 5 * #P0 < 2 * Fintype.card W)
    (hb1 : 5 * #P1 < 2 * Fintype.card W)
    (hb2 : 5 * #P2 < 2 * Fintype.card W) :
    6 * Fintype.card W < 25 * K := by
  by_cases h10 : #P1 ≤ #P0
  · by_cases h20 : #P2 ≤ #P0
    · exact colorable3_with_max H hH_H hEven K hK_deg P0 P1 P2 h01 h02 h12 hunion hi0 hi1 hi2 h10 h20 hb0 hb1 hb2
    · exact colorable3_with_max H hH_H hEven K hK_deg P2 P0 P1 h02.symm h12.symm h01
        (by rw [← hunion, Finset.union_comm _ P2, Finset.union_assoc]) hi2 hi0 hi1 (by omega) (by omega) hb2 hb0 hb1
  · by_cases h21 : #P2 ≤ #P1
    · exact colorable3_with_max H hH_H hEven K hK_deg P1 P0 P2 h01.symm h12 h02
        (by rw [← hunion, Finset.union_comm P1 P0]) hi1 hi0 hi2 (by omega) h21 hb1 hb0 hb2
    · exact colorable3_with_max H hH_H hEven K hK_deg P2 P0 P1 h02.symm h12.symm h01
        (by rw [← hunion, Finset.union_comm _ P2, Finset.union_assoc]) hi2 hi0 hi1 (by omega) (by omega) hb2 hb0 hb1

private lemma regular_colorable3_density_gt_6_25 {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hI : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (k : ℕ) (hdeg : ∀ v : V, (G.neighborSet v).ncard = k)
    (hc : G.Colorable 3) :
    6 * Fintype.card V < 25 * k := by
  classical
  obtain ⟨H, hH_adj, hH_TF, hH_H, _, hH_deg⟩ :=
    OMA.R_Erdos128_erdos_128_R2.blowup_counterexample G hTF hH 1 (by omega)
  let W := V × Fin (2 * 1)
  let K := 2 * 1 * k
  have hN_eq : Fintype.card W = 2 * Fintype.card V := by
    dsimp [W]; simp only [Fintype.card_prod, Fintype.card_fin]; ring
  have hN_even : Even (Fintype.card W) := ⟨Fintype.card V, by rw [hN_eq]; ring⟩
  have hK_deg : ∀ w : W, (H.neighborSet w).ncard = K := fun ⟨u, i⟩ => by
    rw [hH_deg u i, hdeg u]
  obtain ⟨col⟩ := hc
  let colH : H.Coloring (Fin 3) :=
    { toFun := fun p => col p.1
      map_rel' := fun {p q} hpq => col.valid ((hH_adj p.1 p.2 q.1 q.2).mp hpq) }
  let P0 := Finset.univ.filter (fun w : W => colH w = 0)
  let P1 := Finset.univ.filter (fun w : W => colH w = 1)
  let P2 := Finset.univ.filter (fun w : W => colH w = 2)
  have hP_indep : ∀ i : Fin 3, G.IsIndepSet (Finset.univ.filter (fun v : V => col v = i) : Set V) := by
    intro i x hx y hy _ hadj
    have hx' : col x = i := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hy' : col y = i := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    exact col.valid hadj (hx'.trans hy'.symm)
  have hP_bound : ∀ X ∈ [P0, P1, P2], 5 * #X < 2 * Fintype.card W := by
    have bclass : ∀ i : Fin 3, 5 * #(Finset.univ.filter (fun w : W => colH w = i)) < 2 * Fintype.card W := by
      intro i
      let I0 := Finset.univ.filter (fun v : V => col v = i)
      have hI0 := hI (I0 : Set V) (hP_indep i)
      have hcard_prod : #(Finset.univ.filter (fun w : W => colH w = i)) = 2 * #I0 := by
        have hbij : #(Finset.univ.filter (fun w : W => colH w = i)) = #(I0 ×ˢ (Finset.univ : Finset (Fin 2))) := by
          refine Finset.card_bij (fun w _ => (w.1, w.2)) ?_ ?_ ?_
          · intro ⟨u, j⟩ hw
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
            exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hw⟩, Finset.mem_univ j⟩
          · intro ⟨u₁, j₁⟩ _ ⟨u₂, j₂⟩ _ heq; exact heq
          · intro ⟨u, j⟩ hu
            obtain ⟨hu1, _⟩ := Finset.mem_product.mp hu
            have hcol := (Finset.mem_filter.mp hu1).2
            exact ⟨(u, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol⟩, rfl⟩
        rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]; ring
      rw [Set.ncard_coe_finset] at hI0
      rw [hcard_prod, hN_eq]; omega
    intro X hX; simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl <;> exact bclass _
  have hd01 : Disjoint P0 P1 := by rw [Finset.disjoint_left]; intro w h0 h1; simp only [P0, P1, Finset.mem_filter] at h0 h1; omega
  have hd02 : Disjoint P0 P2 := by rw [Finset.disjoint_left]; intro w h0 h2; simp only [P0, P2, Finset.mem_filter] at h0 h2; omega
  have hd12 : Disjoint P1 P2 := by rw [Finset.disjoint_left]; intro w h1 h2; simp only [P1, P2, Finset.mem_filter] at h1 h2; omega
  have hun : P0 ∪ P1 ∪ P2 = Finset.univ := by
    ext w; simp only [P0, P1, P2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases hcw : colH w with ⟨v, hv⟩
    interval_cases v
    · exact Or.inl (Or.inl (Fin.ext rfl))
    · exact Or.inl (Or.inr (Fin.ext rfl))
    · exact Or.inr (Fin.ext rfl)
  have hi : ∀ i : Fin 3, ∀ x ∈ Finset.univ.filter (fun w : W => colH w = i),
      ∀ y ∈ Finset.univ.filter (fun w : W => colH w = i), ¬ H.Adj x y := by
    intro i x hx y hy hadj
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    exact colH.valid hadj (hx'.trans hy'.symm)
  have hK_eq : K = 2 * k := by omega
  have hres := colorable3_unordered H hH_H hN_even K hK_deg P0 P1 P2 hd01 hd02 hd12 hun
    (hi 0) (hi 1) (hi 2) (hP_bound P0 (by simp)) (hP_bound P1 (by simp)) (hP_bound P2 (by simp))
  rw [hN_eq, hK_eq] at hres
  omega

private lemma boxA_sum_nonneg {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj]
    (hTF : H.CliqueFree 3)
    (hH : ∀ S : Set W, 2 * S.ncard + 1 ≥ Fintype.card W →
      50 * (H.induce S).edgeSet.ncard > Fintype.card W ^ 2)
    (hEven : Even (Fintype.card W))
    (K : ℕ) (hK_deg : ∀ w : W, (H.neighborSet w).ncard = K)
    (hlo : 187 * Fintype.card W ≤ 1000 * K)
    (hhi : 2000 * K ≤ 377 * Fintype.card W)
    (phi : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → ℤ)
    (hphi : ∀ e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool,
      phi e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 =
        let r8 : Nat → Int := fun m => if m == 0 then -1 else 1
        let canon4B : Bool → Bool → Bool → Bool → Bool → Bool → Nat := (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 0 1) (fun b => Bool.casesOn b 1 3)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1 3) (fun b => Bool.casesOn b 3 7))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 8 9) (fun b => Bool.casesOn b 9 11)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 12 13) (fun b => Bool.casesOn b 13 15)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 8 9) (fun b => Bool.casesOn b 12 13)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 9 11) (fun b => Bool.casesOn b 13 15))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 24 25) (fun b => Bool.casesOn b 26 27)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 26 27) (fun b => Bool.casesOn b 30 31))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 8 12) (fun b => Bool.casesOn b 9 13)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 9 13) (fun b => Bool.casesOn b 11 15))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 24 26) (fun b => Bool.casesOn b 25 27)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 26 30) (fun b => Bool.casesOn b 27 31)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 24 26) (fun b => Bool.casesOn b 26 30)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 25 27) (fun b => Bool.casesOn b 27 31))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 56 57) (fun b => Bool.casesOn b 57 59)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 57 59) (fun b => Bool.casesOn b 59 63))))))
        let c0 : Int :=
          if e01 == false && e02 == false && e12 == false then
            let mu := (if e03 then 1 else 0) + (if e13 then 2 else 0) + (if e23 then 4 else 0)
            let mv := (if e04 then 1 else 0) + (if e14 then 2 else 0) + (if e24 then 4 else 0)
            let rp := r8 mu * r8 mv
            (-190462253977430832812884560) + (0) * rp + (if e34 then (1176129337414593230568900000) + (979744104822175065909900000) * rp else 0)
          else 0
        let c1 : Int :=
          if e01 == false && e02 == false && e12 == true then
            let mu := (if e03 then 1 else 0) + (if e13 then 2 else 0) + (if e23 then 4 else 0)
            let mv := (if e04 then 1 else 0) + (if e14 then 2 else 0) + (if e24 then 4 else 0)
            let rp := r8 mu * r8 mv
            (-560036566699844726280821760) + (750048973258720615554672000) * rp + (if e34 then (3472025480887675207166190000) + (3125204055244669231477800000) * rp else 0)
          else 0
        let c2 : Int :=
          if e01 == false && e02 == true && e12 == true then
            let mu := (if e03 then 1 else 0) + (if e13 then 2 else 0) + (if e23 then 4 else 0)
            let mv := (if e04 then 1 else 0) + (if e14 then 2 else 0) + (if e24 then 4 else 0)
            let rp := r8 mu * r8 mv
            (-497899766213125228442363328) + (0) * rp + (if e34 then (3074596199016498690854320000) + (2561212789162166812975120000) * rp else 0)
          else 0
        let c4 := canon4B e01 e02 e03 e12 e13 e23
        let e04i : Int := if e04 then (1 : Int) else 0
        let r0 : Int := if c4 == 8 then (1867463662146882676236360000) * e04i + (-349215704821467060456199320) else 0
        let r1 : Int := if c4 == 0 then (-1009739710370566390597200000) * e04i + (190335935404851764627572200) else 0
        let r2 : Int := if c4 == 1 then (-498194697474029854116000000) * e04i + (93909700473854627500866000) else 0
        let r3 : Int := if c4 == 3 then (-1997287339194526926456000000) * e04i + (376488663438168325636956000) else 0
        let r4 : Int := if c4 == 9 then (-2873021018687511809594400000) * e04i + (541564462022595976108544400) else 0
        let r5 : Int := if c4 == 11 then (-4032023815998951232783050000) * e04i + (760036489315802307379604925) else 0
        let r6 : Int := if c4 == 13 then (-2246064501134022205127400000) * e04i + (423383158463763185666514900) else 0
        let r7 : Int := if c4 == 24 then (-1503221523709565002543200000) * e04i + (283357257219253002979393200) else 0
        let r8 : Int := if c4 == 26 then (-246592459196642709914400000) * e04i + (46482678558567150818864400) else 0
        let r9 : Int := if c4 == 56 then (-1201833049896508653023400000) * e04i + (226545529905491881094910900) else 0
        c0 + c1 + c2 + r0 + r1 + r2 + r3 + r4 + r5 + r6 + r7 + r8 + r9) :
    0 ≤ ∑ v : Fin 5 → W, ((phi
      (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3)))
      (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3)))
      (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4)))
      (decide (H.Adj (v 3) (v 4))) : ℤ) : ℚ) := by
  classical
  have hN_pos : (0 : ℚ) < (Fintype.card W : ℚ) := by
    have := OMA.R_Erdos128_erdos_128_R2.twelve_le_card H hTF hH
    exact_mod_cast (by omega : 0 < Fintype.card W)
  have he_eq : (H.edgeSet.ncard : ℚ) / (Fintype.card W : ℚ) ^ 2 = (K : ℚ) / (2 * (Fintype.card W : ℚ)) := by
    have hhand := handshake_regular H K hK_deg
    have hq : 2 * (H.edgeSet.ncard : ℚ) = (Fintype.card W : ℚ) * (K : ℚ) := by exact_mod_cast hhand
    field_simp [hN_pos.ne']; linarith
  have hlo_q : (187 : ℚ) * (Fintype.card W : ℚ) ≤ (1000 : ℚ) * (K : ℚ) := by exact_mod_cast hlo
  have hhi_q : (2000 : ℚ) * (K : ℚ) ≤ (377 : ℚ) * (Fintype.card W : ℚ) := by exact_mod_cast hhi
  have hrho_lo : (187 / 1000 : ℚ) * (Fintype.card W : ℚ) ≤ (K : ℚ) := by linarith
  have hrho_hi : (K : ℚ) ≤ (377 / 2000 : ℚ) * (Fintype.card W : ℚ) := by linarith
  have he_lo : (187 / 2000 : ℚ) ≤ (H.edgeSet.ncard : ℚ) / (Fintype.card W : ℚ) ^ 2 := by
    rw [he_eq, le_div_iff₀ (by linarith : (0 : ℚ) < 2 * (Fintype.card W : ℚ))]; linarith
  have he_hi : (H.edgeSet.ncard : ℚ) / (Fintype.card W : ℚ) ^ 2 ≤ (377 / 4000 : ℚ) := by
    rw [he_eq, div_le_iff₀ (by linarith : (0 : ℚ) < 2 * (Fintype.card W : ℚ))]; linarith
  let r8 : Nat → Int := fun m => if m == 0 then -1 else 1
  have hr8 : ∀ i : Fin 8, r8 i.1 = 1 ∨ r8 i.1 = -1 := fun i => by dsimp [r8]; split_ifs <;> simp
  let canon4B : Bool → Bool → Bool → Bool → Bool → Bool → Nat := (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 0 1) (fun b => Bool.casesOn b 1 3)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1 3) (fun b => Bool.casesOn b 3 7))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 8 9) (fun b => Bool.casesOn b 9 11)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 12 13) (fun b => Bool.casesOn b 13 15)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 8 9) (fun b => Bool.casesOn b 12 13)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 9 11) (fun b => Bool.casesOn b 13 15))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 24 25) (fun b => Bool.casesOn b 26 27)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 26 27) (fun b => Bool.casesOn b 30 31))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 8 12) (fun b => Bool.casesOn b 9 13)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 9 13) (fun b => Bool.casesOn b 11 15))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 24 26) (fun b => Bool.casesOn b 25 27)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 26 30) (fun b => Bool.casesOn b 27 31)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 24 26) (fun b => Bool.casesOn b 26 30)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 25 27) (fun b => Bool.casesOn b 27 31))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 56 57) (fun b => Bool.casesOn b 57 59)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 57 59) (fun b => Bool.casesOn b 59 63))))))
  let cut0 (e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool) : Int :=
    if e01 == false && e02 == false && e12 == false then
      let mu := (if e03 then 1 else 0) + (if e13 then 2 else 0) + (if e23 then 4 else 0)
      let mv := (if e04 then 1 else 0) + (if e14 then 2 else 0) + (if e24 then 4 else 0)
      let rp := r8 mu * r8 mv
      (-190462253977430832812884560) + (0) * rp + (if e34 then (1176129337414593230568900000) + (979744104822175065909900000) * rp else 0)
    else 0
  let cut1 (e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool) : Int :=
    if e01 == false && e02 == false && e12 == true then
      let mu := (if e03 then 1 else 0) + (if e13 then 2 else 0) + (if e23 then 4 else 0)
      let mv := (if e04 then 1 else 0) + (if e14 then 2 else 0) + (if e24 then 4 else 0)
      let rp := r8 mu * r8 mv
      (-560036566699844726280821760) + (750048973258720615554672000) * rp + (if e34 then (3472025480887675207166190000) + (3125204055244669231477800000) * rp else 0)
    else 0
  let cut2 (e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool) : Int :=
    if e01 == false && e02 == true && e12 == true then
      let mu := (if e03 then 1 else 0) + (if e13 then 2 else 0) + (if e23 then 4 else 0)
      let mv := (if e04 then 1 else 0) + (if e14 then 2 else 0) + (if e24 then 4 else 0)
      let rp := r8 mu * r8 mv
      (-497899766213125228442363328) + (0) * rp + (if e34 then (3074596199016498690854320000) + (2561212789162166812975120000) * rp else 0)
    else 0
  let reg0 (e01 e02 e03 e04 e12 e13 e14 e23 e24 _e34 : Bool) : Int := if canon4B e01 e02 e03 e12 e13 e23 == 8 then (1867463662146882676236360000) * (if e04 then (1 : Int) else 0) + (-349215704821467060456199320) else 0
  let reg1 (e01 e02 e03 e04 e12 e13 e14 e23 e24 _e34 : Bool) : Int := if canon4B e01 e02 e03 e12 e13 e23 == 0 then (-1009739710370566390597200000) * (if e04 then (1 : Int) else 0) + (190335935404851764627572200) else 0
  let reg2 (e01 e02 e03 e04 e12 e13 e14 e23 e24 _e34 : Bool) : Int := if canon4B e01 e02 e03 e12 e13 e23 == 1 then (-498194697474029854116000000) * (if e04 then (1 : Int) else 0) + (93909700473854627500866000) else 0
  let reg3 (e01 e02 e03 e04 e12 e13 e14 e23 e24 _e34 : Bool) : Int := if canon4B e01 e02 e03 e12 e13 e23 == 3 then (-1997287339194526926456000000) * (if e04 then (1 : Int) else 0) + (376488663438168325636956000) else 0
  let reg4 (e01 e02 e03 e04 e12 e13 e14 e23 e24 _e34 : Bool) : Int := if canon4B e01 e02 e03 e12 e13 e23 == 9 then (-2873021018687511809594400000) * (if e04 then (1 : Int) else 0) + (541564462022595976108544400) else 0
  let reg5 (e01 e02 e03 e04 e12 e13 e14 e23 e24 _e34 : Bool) : Int := if canon4B e01 e02 e03 e12 e13 e23 == 11 then (-4032023815998951232783050000) * (if e04 then (1 : Int) else 0) + (760036489315802307379604925) else 0
  let reg6 (e01 e02 e03 e04 e12 e13 e14 e23 e24 _e34 : Bool) : Int := if canon4B e01 e02 e03 e12 e13 e23 == 13 then (-2246064501134022205127400000) * (if e04 then (1 : Int) else 0) + (423383158463763185666514900) else 0
  let reg7 (e01 e02 e03 e04 e12 e13 e14 e23 e24 _e34 : Bool) : Int := if canon4B e01 e02 e03 e12 e13 e23 == 24 then (-1503221523709565002543200000) * (if e04 then (1 : Int) else 0) + (283357257219253002979393200) else 0
  let reg8 (e01 e02 e03 e04 e12 e13 e14 e23 e24 _e34 : Bool) : Int := if canon4B e01 e02 e03 e12 e13 e23 == 26 then (-246592459196642709914400000) * (if e04 then (1 : Int) else 0) + (46482678558567150818864400) else 0
  let reg9 (e01 e02 e03 e04 e12 e13 e14 e23 e24 _e34 : Bool) : Int := if canon4B e01 e02 e03 e12 e13 e23 == 56 then (-1201833049896508653023400000) * (if e04 then (1 : Int) else 0) + (226545529905491881094910900) else 0
  have hc0 : 0 ≤ ∑ v : Fin 5 → W, ((cut0
      (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3)))
      (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3)))
      (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4)))
      (decide (H.Adj (v 3) (v 4))) : ℤ) : ℚ) := by
    refine cut_sum_nonneg H hTF hH hEven false false false r8 hr8 (19 / 214 : ℚ) (0 : ℚ) (45 / 449 : ℚ) (-43 / 5000 : ℚ) (44140050196199045074677600000 : ℚ) (by norm_num) (by norm_num)
      (fun v hv0 hv1 => parab_BoxA_0 v _ hv0 hv1 he_lo he_hi) cut0 ?_
    intro e01 e02 e03 e04 e12 e13 e14 e23 e24 e34
    dsimp only [cut0]
    by_cases hcond : (e01 == false && e02 == false && e12 == false) = true
    · simp only [hcond, if_true]
      by_cases he34 : e34 = true
      · simp only [he34, if_true]; push_cast; ring
      · simp only [he34, Bool.false_eq_true, if_false]; push_cast; ring
    · simp only [hcond, Bool.false_eq_true, if_false, Int.cast_zero]
  have hc1 : 0 ≤ ∑ v : Fin 5 → W, ((cut1
      (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3)))
      (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3)))
      (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4)))
      (decide (H.Adj (v 3) (v 4))) : ℤ) : ℚ) := by
    refine cut_sum_nonneg H hTF hH hEven false false true r8 hr8 (113 / 399 : ℚ) (3 / 50 : ℚ) (91 / 1640 : ℚ) (-3 / 625 : ℚ) (44140050196199045074677600000 : ℚ) (by norm_num) (by norm_num)
      (fun v hv0 hv1 => parab_BoxA_1 v _ hv0 hv1 he_lo he_hi) cut1 ?_
    intro e01 e02 e03 e04 e12 e13 e14 e23 e24 e34
    dsimp only [cut1]
    by_cases hcond : (e01 == false && e02 == false && e12 == true) = true
    · simp only [hcond, if_true]
      by_cases he34 : e34 = true
      · simp only [he34, if_true]; push_cast; ring
      · simp only [he34, Bool.false_eq_true, if_false]; push_cast; ring
    · simp only [hcond, Bool.false_eq_true, if_false, Int.cast_zero]
  have hc2 : 0 ≤ ∑ v : Fin 5 → W, ((cut2
      (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3)))
      (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3)))
      (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4)))
      (decide (H.Adj (v 3) (v 4))) : ℤ) : ℚ) := by
    refine cut_sum_nonneg H hTF hH hEven false true true r8 hr8 (94 / 405 : ℚ) (0 : ℚ) (45 / 449 : ℚ) (-43 / 5000 : ℚ) (44140050196199045074677600000 : ℚ) (by norm_num) (by norm_num)
      (fun v hv0 hv1 => parab_BoxA_0 v _ hv0 hv1 he_lo he_hi) cut2 ?_
    intro e01 e02 e03 e04 e12 e13 e14 e23 e24 e34
    dsimp only [cut2]
    by_cases hcond : (e01 == false && e02 == true && e12 == true) = true
    · simp only [hcond, if_true]
      by_cases he34 : e34 = true
      · simp only [he34, if_true]; push_cast; ring
      · simp only [he34, Bool.false_eq_true, if_false]; push_cast; ring
    · simp only [hcond, Bool.false_eq_true, if_false, Int.cast_zero]
  have hr0 : 0 ≤ ∑ v : Fin 5 → W, ((reg0
      (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3)))
      (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3)))
      (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4)))
      (decide (H.Adj (v 3) (v 4))) : ℤ) : ℚ) := by
    refine reg_sum_nonneg H K hK_deg 8 true (11 / 260 : ℚ) (187 / 1000 : ℚ) (377 / 2000 : ℚ) (44140050196199045074677600000 : ℚ) (by norm_num) (by norm_num)
      hrho_lo hrho_hi reg0 canon4B ?_
    intro e01 e02 e03 e04 e12 e13 e14 e23 e24 e34
    dsimp only [reg0]
    by_cases hc : (canon4B e01 e02 e03 e12 e13 e23 == 8) = true
    · by_cases he04 : e04 = true
      · simp [hc, he04]; push_cast; norm_num
      · simp [hc, he04]; push_cast; norm_num
    · simp only [hc, Bool.false_eq_true, if_false, Int.cast_zero]
  have hr1 : 0 ≤ ∑ v : Fin 5 → W, ((reg1
      (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3)))
      (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3)))
      (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4)))
      (decide (H.Adj (v 3) (v 4))) : ℤ) : ℚ) := by
    refine reg_sum_nonneg H K hK_deg 0 false (7 / 306 : ℚ) (187 / 1000 : ℚ) (377 / 2000 : ℚ) (44140050196199045074677600000 : ℚ) (by norm_num) (by norm_num)
      hrho_lo hrho_hi reg1 canon4B ?_
    intro e01 e02 e03 e04 e12 e13 e14 e23 e24 e34
    dsimp only [reg1]
    by_cases hc : (canon4B e01 e02 e03 e12 e13 e23 == 0) = true
    · by_cases he04 : e04 = true
      · simp [hc, he04]; push_cast; norm_num
      · simp [hc, he04]; push_cast; norm_num
    · simp only [hc, Bool.false_eq_true, if_false, Int.cast_zero]
  have hr2 : 0 ≤ ∑ v : Fin 5 → W, ((reg2
      (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3)))
      (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3)))
      (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4)))
      (decide (H.Adj (v 3) (v 4))) : ℤ) : ℚ) := by
    refine reg_sum_nonneg H K hK_deg 1 false (5 / 443 : ℚ) (187 / 1000 : ℚ) (377 / 2000 : ℚ) (44140050196199045074677600000 : ℚ) (by norm_num) (by norm_num)
      hrho_lo hrho_hi reg2 canon4B ?_
    intro e01 e02 e03 e04 e12 e13 e14 e23 e24 e34
    dsimp only [reg2]
    by_cases hc : (canon4B e01 e02 e03 e12 e13 e23 == 1) = true
    · by_cases he04 : e04 = true
      · simp [hc, he04]; push_cast; norm_num
      · simp [hc, he04]; push_cast; norm_num
    · simp only [hc, Bool.false_eq_true, if_false, Int.cast_zero]
  have hr3 : 0 ≤ ∑ v : Fin 5 → W, ((reg3
      (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3)))
      (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3)))
      (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4)))
      (decide (H.Adj (v 3) (v 4))) : ℤ) : ℚ) := by
    refine reg_sum_nonneg H K hK_deg 3 false (10 / 221 : ℚ) (187 / 1000 : ℚ) (377 / 2000 : ℚ) (44140050196199045074677600000 : ℚ) (by norm_num) (by norm_num)
      hrho_lo hrho_hi reg3 canon4B ?_
    intro e01 e02 e03 e04 e12 e13 e14 e23 e24 e34
    dsimp only [reg3]
    by_cases hc : (canon4B e01 e02 e03 e12 e13 e23 == 3) = true
    · by_cases he04 : e04 = true
      · simp [hc, he04]; push_cast; norm_num
      · simp [hc, he04]; push_cast; norm_num
    · simp only [hc, Bool.false_eq_true, if_false, Int.cast_zero]
  have hr4 : 0 ≤ ∑ v : Fin 5 → W, ((reg4
      (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3)))
      (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3)))
      (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4)))
      (decide (H.Adj (v 3) (v 4))) : ℤ) : ℚ) := by
    refine reg_sum_nonneg H K hK_deg 9 false (11 / 169 : ℚ) (187 / 1000 : ℚ) (377 / 2000 : ℚ) (44140050196199045074677600000 : ℚ) (by norm_num) (by norm_num)
      hrho_lo hrho_hi reg4 canon4B ?_
    intro e01 e02 e03 e04 e12 e13 e14 e23 e24 e34
    dsimp only [reg4]
    by_cases hc : (canon4B e01 e02 e03 e12 e13 e23 == 9) = true
    · by_cases he04 : e04 = true
      · simp [hc, he04]; push_cast; norm_num
      · simp [hc, he04]; push_cast; norm_num
    · simp only [hc, Bool.false_eq_true, if_false, Int.cast_zero]
  have hr5 : 0 ≤ ∑ v : Fin 5 → W, ((reg5
      (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3)))
      (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3)))
      (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4)))
      (decide (H.Adj (v 3) (v 4))) : ℤ) : ℚ) := by
    refine reg_sum_nonneg H K hK_deg 11 false (19 / 208 : ℚ) (187 / 1000 : ℚ) (377 / 2000 : ℚ) (44140050196199045074677600000 : ℚ) (by norm_num) (by norm_num)
      hrho_lo hrho_hi reg5 canon4B ?_
    intro e01 e02 e03 e04 e12 e13 e14 e23 e24 e34
    dsimp only [reg5]
    by_cases hc : (canon4B e01 e02 e03 e12 e13 e23 == 11) = true
    · by_cases he04 : e04 = true
      · simp [hc, he04]; push_cast; norm_num
      · simp [hc, he04]; push_cast; norm_num
    · simp only [hc, Bool.false_eq_true, if_false, Int.cast_zero]
  have hr6 : 0 ≤ ∑ v : Fin 5 → W, ((reg6
      (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3)))
      (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3)))
      (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4)))
      (decide (H.Adj (v 3) (v 4))) : ℤ) : ℚ) := by
    refine reg_sum_nonneg H K hK_deg 13 false (23 / 452 : ℚ) (187 / 1000 : ℚ) (377 / 2000 : ℚ) (44140050196199045074677600000 : ℚ) (by norm_num) (by norm_num)
      hrho_lo hrho_hi reg6 canon4B ?_
    intro e01 e02 e03 e04 e12 e13 e14 e23 e24 e34
    dsimp only [reg6]
    by_cases hc : (canon4B e01 e02 e03 e12 e13 e23 == 13) = true
    · by_cases he04 : e04 = true
      · simp [hc, he04]; push_cast; norm_num
      · simp [hc, he04]; push_cast; norm_num
    · simp only [hc, Bool.false_eq_true, if_false, Int.cast_zero]
  have hr7 : 0 ≤ ∑ v : Fin 5 → W, ((reg7
      (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3)))
      (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3)))
      (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4)))
      (decide (H.Adj (v 3) (v 4))) : ℤ) : ℚ) := by
    refine reg_sum_nonneg H K hK_deg 24 false (11 / 323 : ℚ) (187 / 1000 : ℚ) (377 / 2000 : ℚ) (44140050196199045074677600000 : ℚ) (by norm_num) (by norm_num)
      hrho_lo hrho_hi reg7 canon4B ?_
    intro e01 e02 e03 e04 e12 e13 e14 e23 e24 e34
    dsimp only [reg7]
    by_cases hc : (canon4B e01 e02 e03 e12 e13 e23 == 24) = true
    · by_cases he04 : e04 = true
      · simp [hc, he04]; push_cast; norm_num
      · simp [hc, he04]; push_cast; norm_num
    · simp only [hc, Bool.false_eq_true, if_false, Int.cast_zero]
  have hr8 : 0 ≤ ∑ v : Fin 5 → W, ((reg8
      (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3)))
      (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3)))
      (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4)))
      (decide (H.Adj (v 3) (v 4))) : ℤ) : ℚ) := by
    refine reg_sum_nonneg H K hK_deg 26 false (1 / 179 : ℚ) (187 / 1000 : ℚ) (377 / 2000 : ℚ) (44140050196199045074677600000 : ℚ) (by norm_num) (by norm_num)
      hrho_lo hrho_hi reg8 canon4B ?_
    intro e01 e02 e03 e04 e12 e13 e14 e23 e24 e34
    dsimp only [reg8]
    by_cases hc : (canon4B e01 e02 e03 e12 e13 e23 == 26) = true
    · by_cases he04 : e04 = true
      · simp [hc, he04]; push_cast; norm_num
      · simp [hc, he04]; push_cast; norm_num
    · simp only [hc, Bool.false_eq_true, if_false, Int.cast_zero]
  have hr9 : 0 ≤ ∑ v : Fin 5 → W, ((reg9
      (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3)))
      (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3)))
      (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4)))
      (decide (H.Adj (v 3) (v 4))) : ℤ) : ℚ) := by
    refine reg_sum_nonneg H K hK_deg 56 false (11 / 404 : ℚ) (187 / 1000 : ℚ) (377 / 2000 : ℚ) (44140050196199045074677600000 : ℚ) (by norm_num) (by norm_num)
      hrho_lo hrho_hi reg9 canon4B ?_
    intro e01 e02 e03 e04 e12 e13 e14 e23 e24 e34
    dsimp only [reg9]
    by_cases hc : (canon4B e01 e02 e03 e12 e13 e23 == 56) = true
    · by_cases he04 : e04 = true
      · simp [hc, he04]; push_cast; norm_num
      · simp [hc, he04]; push_cast; norm_num
    · simp only [hc, Bool.false_eq_true, if_false, Int.cast_zero]
  have hsplit : ∀ e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool,
      phi e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 =
        cut0 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 + cut1 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 + cut2 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 + reg0 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 + reg1 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 + reg2 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 + reg3 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 + reg4 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 + reg5 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 + reg6 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 + reg7 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 + reg8 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 + reg9 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 := fun e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 => (hphi e01 e02 e03 e04 e12 e13 e14 e23 e24 e34).trans rfl
  simp_rw [hsplit]
  push_cast
  simp only [Finset.sum_add_distrib]
  linarith
private lemma boxB1_sum_nonneg {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj]
    (hTF : H.CliqueFree 3)
    (hH : ∀ S : Set W, 2 * S.ncard + 1 ≥ Fintype.card W →
      50 * (H.induce S).edgeSet.ncard > Fintype.card W ^ 2)
    (hEven : Even (Fintype.card W))
    (K : ℕ) (hK_deg : ∀ w : W, (H.neighborSet w).ncard = K)
    (hlo : 377 * Fintype.card W ≤ 2000 * K)
    (hhi : 2500 * K ≤ 473 * Fintype.card W)
    (phi : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → ℤ)
    (hphi : ∀ e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool,
      phi e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 =
        let r8 : Nat → Int := fun m => if m == 0 then -1 else 1
        let canon4B : Bool → Bool → Bool → Bool → Bool → Bool → Nat := (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 0 1) (fun b => Bool.casesOn b 1 3)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1 3) (fun b => Bool.casesOn b 3 7))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 8 9) (fun b => Bool.casesOn b 9 11)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 12 13) (fun b => Bool.casesOn b 13 15)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 8 9) (fun b => Bool.casesOn b 12 13)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 9 11) (fun b => Bool.casesOn b 13 15))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 24 25) (fun b => Bool.casesOn b 26 27)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 26 27) (fun b => Bool.casesOn b 30 31))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 8 12) (fun b => Bool.casesOn b 9 13)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 9 13) (fun b => Bool.casesOn b 11 15))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 24 26) (fun b => Bool.casesOn b 25 27)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 26 30) (fun b => Bool.casesOn b 27 31)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 24 26) (fun b => Bool.casesOn b 26 30)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 25 27) (fun b => Bool.casesOn b 27 31))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 56 57) (fun b => Bool.casesOn b 57 59)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 57 59) (fun b => Bool.casesOn b 59 63))))))
        let c0 : Int :=
          if e01 == false && e02 == false && e12 == false then
            let mu := (if e03 then 1 else 0) + (if e13 then 2 else 0) + (if e23 then 4 else 0)
            let mv := (if e04 then 1 else 0) + (if e14 then 2 else 0) + (if e24 then 4 else 0)
            let rp := r8 mu * r8 mv
            (-166149040887021219080312259000) + (0) * rp + (if e34 then (1023518279084824592218098950000) + (847699188199087852450572750000) * rp else 0)
          else 0
        let c1 : Int :=
          if e01 == false && e02 == false && e12 == true then
            let mu := (if e03 then 1 else 0) + (if e13 then 2 else 0) + (if e23 then 4 else 0)
            let mv := (if e04 then 1 else 0) + (if e14 then 2 else 0) + (if e24 then 4 else 0)
            let rp := r8 mu * r8 mv
            (-485848473142609178542345860000) + (647797964190145571389794480000) * rp + (if e34 then (3010101206936876421724578350400) + (2699158184125606547457477000000) * rp else 0)
          else 0
        let c2 : Int :=
          if e01 == false && e02 == true && e12 == true then
            let mu := (if e03 then 1 else 0) + (if e13 then 2 else 0) + (if e23 then 4 else 0)
            let mv := (if e04 then 1 else 0) + (if e14 then 2 else 0) + (if e24 then 4 else 0)
            let rp := r8 mu * r8 mv
            (-432681780796932195481217265000) + (0) * rp + (if e34 then (2665424424410428868610673250000) + (2207560106106796915720496250000) * rp else 0)
          else 0
        let c4 := canon4B e01 e02 e03 e12 e13 e23
        let e04i : Int := if e04 then (1 : Int) else 0
        let r0 : Int := if c4 == 8 then (1595689748722855133935587000000) * e04i + (-300787517634258192746858149500) else 0
        let r1 : Int := if c4 == 0 then (-877558818484187350404894000000) * e04i + (166034128457208246696605944800) else 0
        let r2 : Int := if c4 == 1 then (-431342470102397172232914000000) * e04i + (81609995343373544986467328800) else 0
        let r3 : Int := if c4 == 3 then (-1742373006824413473729219000000) * e04i + (329656972891179029229568234800) else 0
        let r4 : Int := if c4 == 9 then (-2491343298370371877938946440000) * e04i + (471362152051674359306048666448) else 0
        let r5 : Int := if c4 == 11 then (-3487030593640292524565600437500) * e04i + (659746188316743345647811602775) else 0
        let r6 : Int := if c4 == 13 then (-1942472561711127088672779750000) * e04i + (367515808675745245176889928700) else 0
        let r7 : Int := if c4 == 24 then (-1320893031282427326734010000000) * e04i + (249912961518635250218074692000) else 0
        let r8 : Int := if c4 == 26 then (-213858871731440614804554000000) * e04i + (40462098531588564321021616800) else 0
        let r9 : Int := if c4 == 56 then (-1054525099559727893442345000000) * e04i + (199516148836700517439291674000) else 0
        c0 + c1 + c2 + r0 + r1 + r2 + r3 + r4 + r5 + r6 + r7 + r8 + r9) :
    0 ≤ ∑ v : Fin 5 → W, ((phi
      (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3)))
      (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3)))
      (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4)))
      (decide (H.Adj (v 3) (v 4))) : ℤ) : ℚ) := by
  classical
  have hN_pos : (0 : ℚ) < (Fintype.card W : ℚ) := by
    have := OMA.R_Erdos128_erdos_128_R2.twelve_le_card H hTF hH
    exact_mod_cast (by omega : 0 < Fintype.card W)
  have he_eq : (H.edgeSet.ncard : ℚ) / (Fintype.card W : ℚ) ^ 2 = (K : ℚ) / (2 * (Fintype.card W : ℚ)) := by
    have hhand := handshake_regular H K hK_deg
    have hq : 2 * (H.edgeSet.ncard : ℚ) = (Fintype.card W : ℚ) * (K : ℚ) := by exact_mod_cast hhand
    field_simp [hN_pos.ne']; linarith
  have hlo_q : (377 : ℚ) * (Fintype.card W : ℚ) ≤ (2000 : ℚ) * (K : ℚ) := by exact_mod_cast hlo
  have hhi_q : (2500 : ℚ) * (K : ℚ) ≤ (473 : ℚ) * (Fintype.card W : ℚ) := by exact_mod_cast hhi
  have hrho_lo : (377 / 2000 : ℚ) * (Fintype.card W : ℚ) ≤ (K : ℚ) := by linarith
  have hrho_hi : (K : ℚ) ≤ (473 / 2500 : ℚ) * (Fintype.card W : ℚ) := by linarith
  have he_lo : (377 / 4000 : ℚ) ≤ (H.edgeSet.ncard : ℚ) / (Fintype.card W : ℚ) ^ 2 := by
    rw [he_eq, le_div_iff₀ (by linarith : (0 : ℚ) < 2 * (Fintype.card W : ℚ))]; linarith
  have he_hi : (H.edgeSet.ncard : ℚ) / (Fintype.card W : ℚ) ^ 2 ≤ (473 / 5000 : ℚ) := by
    rw [he_eq, div_le_iff₀ (by linarith : (0 : ℚ) < 2 * (Fintype.card W : ℚ))]; linarith
  let r8 : Nat → Int := fun m => if m == 0 then -1 else 1
  have hr8 : ∀ i : Fin 8, r8 i.1 = 1 ∨ r8 i.1 = -1 := fun i => by dsimp [r8]; split_ifs <;> simp
  let canon4B : Bool → Bool → Bool → Bool → Bool → Bool → Nat := (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 0 1) (fun b => Bool.casesOn b 1 3)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1 3) (fun b => Bool.casesOn b 3 7))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 8 9) (fun b => Bool.casesOn b 9 11)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 12 13) (fun b => Bool.casesOn b 13 15)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 8 9) (fun b => Bool.casesOn b 12 13)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 9 11) (fun b => Bool.casesOn b 13 15))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 24 25) (fun b => Bool.casesOn b 26 27)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 26 27) (fun b => Bool.casesOn b 30 31))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 8 12) (fun b => Bool.casesOn b 9 13)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 9 13) (fun b => Bool.casesOn b 11 15))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 24 26) (fun b => Bool.casesOn b 25 27)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 26 30) (fun b => Bool.casesOn b 27 31)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 24 26) (fun b => Bool.casesOn b 26 30)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 25 27) (fun b => Bool.casesOn b 27 31))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 56 57) (fun b => Bool.casesOn b 57 59)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 57 59) (fun b => Bool.casesOn b 59 63))))))
  let cut0 (e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool) : Int :=
    if e01 == false && e02 == false && e12 == false then
      let mu := (if e03 then 1 else 0) + (if e13 then 2 else 0) + (if e23 then 4 else 0)
      let mv := (if e04 then 1 else 0) + (if e14 then 2 else 0) + (if e24 then 4 else 0)
      let rp := r8 mu * r8 mv
      (-166149040887021219080312259000) + (0) * rp + (if e34 then (1023518279084824592218098950000) + (847699188199087852450572750000) * rp else 0)
    else 0
  let cut1 (e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool) : Int :=
    if e01 == false && e02 == false && e12 == true then
      let mu := (if e03 then 1 else 0) + (if e13 then 2 else 0) + (if e23 then 4 else 0)
      let mv := (if e04 then 1 else 0) + (if e14 then 2 else 0) + (if e24 then 4 else 0)
      let rp := r8 mu * r8 mv
      (-485848473142609178542345860000) + (647797964190145571389794480000) * rp + (if e34 then (3010101206936876421724578350400) + (2699158184125606547457477000000) * rp else 0)
    else 0
  let cut2 (e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool) : Int :=
    if e01 == false && e02 == true && e12 == true then
      let mu := (if e03 then 1 else 0) + (if e13 then 2 else 0) + (if e23 then 4 else 0)
      let mv := (if e04 then 1 else 0) + (if e14 then 2 else 0) + (if e24 then 4 else 0)
      let rp := r8 mu * r8 mv
      (-432681780796932195481217265000) + (0) * rp + (if e34 then (2665424424410428868610673250000) + (2207560106106796915720496250000) * rp else 0)
    else 0
  let reg0 (e01 e02 e03 e04 e12 e13 e14 e23 e24 _e34 : Bool) : Int := if canon4B e01 e02 e03 e12 e13 e23 == 8 then (1595689748722855133935587000000) * (if e04 then (1 : Int) else 0) + (-300787517634258192746858149500) else 0
  let reg1 (e01 e02 e03 e04 e12 e13 e14 e23 e24 _e34 : Bool) : Int := if canon4B e01 e02 e03 e12 e13 e23 == 0 then (-877558818484187350404894000000) * (if e04 then (1 : Int) else 0) + (166034128457208246696605944800) else 0
  let reg2 (e01 e02 e03 e04 e12 e13 e14 e23 e24 _e34 : Bool) : Int := if canon4B e01 e02 e03 e12 e13 e23 == 1 then (-431342470102397172232914000000) * (if e04 then (1 : Int) else 0) + (81609995343373544986467328800) else 0
  let reg3 (e01 e02 e03 e04 e12 e13 e14 e23 e24 _e34 : Bool) : Int := if canon4B e01 e02 e03 e12 e13 e23 == 3 then (-1742373006824413473729219000000) * (if e04 then (1 : Int) else 0) + (329656972891179029229568234800) else 0
  let reg4 (e01 e02 e03 e04 e12 e13 e14 e23 e24 _e34 : Bool) : Int := if canon4B e01 e02 e03 e12 e13 e23 == 9 then (-2491343298370371877938946440000) * (if e04 then (1 : Int) else 0) + (471362152051674359306048666448) else 0
  let reg5 (e01 e02 e03 e04 e12 e13 e14 e23 e24 _e34 : Bool) : Int := if canon4B e01 e02 e03 e12 e13 e23 == 11 then (-3487030593640292524565600437500) * (if e04 then (1 : Int) else 0) + (659746188316743345647811602775) else 0
  let reg6 (e01 e02 e03 e04 e12 e13 e14 e23 e24 _e34 : Bool) : Int := if canon4B e01 e02 e03 e12 e13 e23 == 13 then (-1942472561711127088672779750000) * (if e04 then (1 : Int) else 0) + (367515808675745245176889928700) else 0
  let reg7 (e01 e02 e03 e04 e12 e13 e14 e23 e24 _e34 : Bool) : Int := if canon4B e01 e02 e03 e12 e13 e23 == 24 then (-1320893031282427326734010000000) * (if e04 then (1 : Int) else 0) + (249912961518635250218074692000) else 0
  let reg8 (e01 e02 e03 e04 e12 e13 e14 e23 e24 _e34 : Bool) : Int := if canon4B e01 e02 e03 e12 e13 e23 == 26 then (-213858871731440614804554000000) * (if e04 then (1 : Int) else 0) + (40462098531588564321021616800) else 0
  let reg9 (e01 e02 e03 e04 e12 e13 e14 e23 e24 _e34 : Bool) : Int := if canon4B e01 e02 e03 e12 e13 e23 == 56 then (-1054525099559727893442345000000) * (if e04 then (1 : Int) else 0) + (199516148836700517439291674000) else 0
  have hc0 : 0 ≤ ∑ v : Fin 5 → W, ((cut0
      (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3)))
      (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3)))
      (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4)))
      (decide (H.Adj (v 3) (v 4))) : ℤ) : ℚ) := by
    refine cut_sum_nonneg H hTF hH hEven false false false r8 hr8 (31 / 349 : ℚ) (0 : ℚ) (14 / 135 : ℚ) (-9 / 1000 : ℚ) (38173808604062149742612889000000 : ℚ) (by norm_num) (by norm_num)
      (fun v hv0 hv1 => parab_BoxB1_2 v _ hv0 hv1 he_lo he_hi) cut0 ?_
    intro e01 e02 e03 e04 e12 e13 e14 e23 e24 e34
    dsimp only [cut0]
    by_cases hcond : (e01 == false && e02 == false && e12 == false) = true
    · simp only [hcond, if_true]
      by_cases he34 : e34 = true
      · simp only [he34, if_true]; push_cast; ring
      · simp only [he34, Bool.false_eq_true, if_false]; push_cast; ring
    · simp only [hcond, Bool.false_eq_true, if_false, Int.cast_zero]
  have hc1 : 0 ≤ ∑ v : Fin 5 → W, ((cut1
      (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3)))
      (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3)))
      (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4)))
      (decide (H.Adj (v 3) (v 4))) : ℤ) : ℚ) := by
    refine cut_sum_nonneg H hTF hH hEven false false true r8 hr8 (28 / 99 : ℚ) (3 / 50 : ℚ) (36 / 625 : ℚ) (-1 / 200 : ℚ) (38173808604062149742612889000000 : ℚ) (by norm_num) (by norm_num)
      (fun v hv0 hv1 => parab_BoxB1_3 v _ hv0 hv1 he_lo he_hi) cut1 ?_
    intro e01 e02 e03 e04 e12 e13 e14 e23 e24 e34
    dsimp only [cut1]
    by_cases hcond : (e01 == false && e02 == false && e12 == true) = true
    · simp only [hcond, if_true]
      by_cases he34 : e34 = true
      · simp only [he34, if_true]; push_cast; ring
      · simp only [he34, Bool.false_eq_true, if_false]; push_cast; ring
    · simp only [hcond, Bool.false_eq_true, if_false, Int.cast_zero]
  have hc2 : 0 ≤ ∑ v : Fin 5 → W, ((cut2
      (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3)))
      (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3)))
      (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4)))
      (decide (H.Adj (v 3) (v 4))) : ℤ) : ℚ) := by
    refine cut_sum_nonneg H hTF hH hEven false true true r8 hr8 (65 / 281 : ℚ) (0 : ℚ) (14 / 135 : ℚ) (-9 / 1000 : ℚ) (38173808604062149742612889000000 : ℚ) (by norm_num) (by norm_num)
      (fun v hv0 hv1 => parab_BoxB1_2 v _ hv0 hv1 he_lo he_hi) cut2 ?_
    intro e01 e02 e03 e04 e12 e13 e14 e23 e24 e34
    dsimp only [cut2]
    by_cases hcond : (e01 == false && e02 == true && e12 == true) = true
    · simp only [hcond, if_true]
      by_cases he34 : e34 = true
      · simp only [he34, if_true]; push_cast; ring
      · simp only [he34, Bool.false_eq_true, if_false]; push_cast; ring
    · simp only [hcond, Bool.false_eq_true, if_false, Int.cast_zero]
  have hr0 : 0 ≤ ∑ v : Fin 5 → W, ((reg0
      (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3)))
      (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3)))
      (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4)))
      (decide (H.Adj (v 3) (v 4))) : ℤ) : ℚ) := by
    refine reg_sum_nonneg H K hK_deg 8 true (13 / 311 : ℚ) (377 / 2000 : ℚ) (473 / 2500 : ℚ) (38173808604062149742612889000000 : ℚ) (by norm_num) (by norm_num)
      hrho_lo hrho_hi reg0 canon4B ?_
    intro e01 e02 e03 e04 e12 e13 e14 e23 e24 e34
    dsimp only [reg0]
    by_cases hc : (canon4B e01 e02 e03 e12 e13 e23 == 8) = true
    · by_cases he04 : e04 = true
      · simp [hc, he04]; push_cast; norm_num
      · simp [hc, he04]; push_cast; norm_num
    · simp only [hc, Bool.false_eq_true, if_false, Int.cast_zero]
  have hr1 : 0 ≤ ∑ v : Fin 5 → W, ((reg1
      (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3)))
      (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3)))
      (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4)))
      (decide (H.Adj (v 3) (v 4))) : ℤ) : ℚ) := by
    refine reg_sum_nonneg H K hK_deg 0 false (2 / 87 : ℚ) (377 / 2000 : ℚ) (473 / 2500 : ℚ) (38173808604062149742612889000000 : ℚ) (by norm_num) (by norm_num)
      hrho_lo hrho_hi reg1 canon4B ?_
    intro e01 e02 e03 e04 e12 e13 e14 e23 e24 e34
    dsimp only [reg1]
    by_cases hc : (canon4B e01 e02 e03 e12 e13 e23 == 0) = true
    · by_cases he04 : e04 = true
      · simp [hc, he04]; push_cast; norm_num
      · simp [hc, he04]; push_cast; norm_num
    · simp only [hc, Bool.false_eq_true, if_false, Int.cast_zero]
  have hr2 : 0 ≤ ∑ v : Fin 5 → W, ((reg2
      (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3)))
      (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3)))
      (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4)))
      (decide (H.Adj (v 3) (v 4))) : ℤ) : ℚ) := by
    refine reg_sum_nonneg H K hK_deg 1 false (2 / 177 : ℚ) (377 / 2000 : ℚ) (473 / 2500 : ℚ) (38173808604062149742612889000000 : ℚ) (by norm_num) (by norm_num)
      hrho_lo hrho_hi reg2 canon4B ?_
    intro e01 e02 e03 e04 e12 e13 e14 e23 e24 e34
    dsimp only [reg2]
    by_cases hc : (canon4B e01 e02 e03 e12 e13 e23 == 1) = true
    · by_cases he04 : e04 = true
      · simp [hc, he04]; push_cast; norm_num
      · simp [hc, he04]; push_cast; norm_num
    · simp only [hc, Bool.false_eq_true, if_false, Int.cast_zero]
  have hr3 : 0 ≤ ∑ v : Fin 5 → W, ((reg3
      (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3)))
      (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3)))
      (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4)))
      (decide (H.Adj (v 3) (v 4))) : ℤ) : ℚ) := by
    refine reg_sum_nonneg H K hK_deg 3 false (11 / 241 : ℚ) (377 / 2000 : ℚ) (473 / 2500 : ℚ) (38173808604062149742612889000000 : ℚ) (by norm_num) (by norm_num)
      hrho_lo hrho_hi reg3 canon4B ?_
    intro e01 e02 e03 e04 e12 e13 e14 e23 e24 e34
    dsimp only [reg3]
    by_cases hc : (canon4B e01 e02 e03 e12 e13 e23 == 3) = true
    · by_cases he04 : e04 = true
      · simp [hc, he04]; push_cast; norm_num
      · simp [hc, he04]; push_cast; norm_num
    · simp only [hc, Bool.false_eq_true, if_false, Int.cast_zero]
  have hr4 : 0 ≤ ∑ v : Fin 5 → W, ((reg4
      (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3)))
      (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3)))
      (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4)))
      (decide (H.Adj (v 3) (v 4))) : ℤ) : ℚ) := by
    refine reg_sum_nonneg H K hK_deg 9 false (31 / 475 : ℚ) (377 / 2000 : ℚ) (473 / 2500 : ℚ) (38173808604062149742612889000000 : ℚ) (by norm_num) (by norm_num)
      hrho_lo hrho_hi reg4 canon4B ?_
    intro e01 e02 e03 e04 e12 e13 e14 e23 e24 e34
    dsimp only [reg4]
    by_cases hc : (canon4B e01 e02 e03 e12 e13 e23 == 9) = true
    · by_cases he04 : e04 = true
      · simp [hc, he04]; push_cast; norm_num
      · simp [hc, he04]; push_cast; norm_num
    · simp only [hc, Bool.false_eq_true, if_false, Int.cast_zero]
  have hr5 : 0 ≤ ∑ v : Fin 5 → W, ((reg5
      (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3)))
      (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3)))
      (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4)))
      (decide (H.Adj (v 3) (v 4))) : ℤ) : ℚ) := by
    refine reg_sum_nonneg H K hK_deg 11 false (19 / 208 : ℚ) (377 / 2000 : ℚ) (473 / 2500 : ℚ) (38173808604062149742612889000000 : ℚ) (by norm_num) (by norm_num)
      hrho_lo hrho_hi reg5 canon4B ?_
    intro e01 e02 e03 e04 e12 e13 e14 e23 e24 e34
    dsimp only [reg5]
    by_cases hc : (canon4B e01 e02 e03 e12 e13 e23 == 11) = true
    · by_cases he04 : e04 = true
      · simp [hc, he04]; push_cast; norm_num
      · simp [hc, he04]; push_cast; norm_num
    · simp only [hc, Bool.false_eq_true, if_false, Int.cast_zero]
  have hr6 : 0 ≤ ∑ v : Fin 5 → W, ((reg6
      (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3)))
      (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3)))
      (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4)))
      (decide (H.Adj (v 3) (v 4))) : ℤ) : ℚ) := by
    refine reg_sum_nonneg H K hK_deg 13 false (23 / 452 : ℚ) (377 / 2000 : ℚ) (473 / 2500 : ℚ) (38173808604062149742612889000000 : ℚ) (by norm_num) (by norm_num)
      hrho_lo hrho_hi reg6 canon4B ?_
    intro e01 e02 e03 e04 e12 e13 e14 e23 e24 e34
    dsimp only [reg6]
    by_cases hc : (canon4B e01 e02 e03 e12 e13 e23 == 13) = true
    · by_cases he04 : e04 = true
      · simp [hc, he04]; push_cast; norm_num
      · simp [hc, he04]; push_cast; norm_num
    · simp only [hc, Bool.false_eq_true, if_false, Int.cast_zero]
  have hr7 : 0 ≤ ∑ v : Fin 5 → W, ((reg7
      (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3)))
      (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3)))
      (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4)))
      (decide (H.Adj (v 3) (v 4))) : ℤ) : ℚ) := by
    refine reg_sum_nonneg H K hK_deg 24 false (10 / 289 : ℚ) (377 / 2000 : ℚ) (473 / 2500 : ℚ) (38173808604062149742612889000000 : ℚ) (by norm_num) (by norm_num)
      hrho_lo hrho_hi reg7 canon4B ?_
    intro e01 e02 e03 e04 e12 e13 e14 e23 e24 e34
    dsimp only [reg7]
    by_cases hc : (canon4B e01 e02 e03 e12 e13 e23 == 24) = true
    · by_cases he04 : e04 = true
      · simp [hc, he04]; push_cast; norm_num
      · simp [hc, he04]; push_cast; norm_num
    · simp only [hc, Bool.false_eq_true, if_false, Int.cast_zero]
  have hr8 : 0 ≤ ∑ v : Fin 5 → W, ((reg8
      (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3)))
      (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3)))
      (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4)))
      (decide (H.Adj (v 3) (v 4))) : ℤ) : ℚ) := by
    refine reg_sum_nonneg H K hK_deg 26 false (2 / 357 : ℚ) (377 / 2000 : ℚ) (473 / 2500 : ℚ) (38173808604062149742612889000000 : ℚ) (by norm_num) (by norm_num)
      hrho_lo hrho_hi reg8 canon4B ?_
    intro e01 e02 e03 e04 e12 e13 e14 e23 e24 e34
    dsimp only [reg8]
    by_cases hc : (canon4B e01 e02 e03 e12 e13 e23 == 26) = true
    · by_cases he04 : e04 = true
      · simp [hc, he04]; push_cast; norm_num
      · simp [hc, he04]; push_cast; norm_num
    · simp only [hc, Bool.false_eq_true, if_false, Int.cast_zero]
  have hr9 : 0 ≤ ∑ v : Fin 5 → W, ((reg9
      (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3)))
      (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3)))
      (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4)))
      (decide (H.Adj (v 3) (v 4))) : ℤ) : ℚ) := by
    refine reg_sum_nonneg H K hK_deg 56 false (5 / 181 : ℚ) (377 / 2000 : ℚ) (473 / 2500 : ℚ) (38173808604062149742612889000000 : ℚ) (by norm_num) (by norm_num)
      hrho_lo hrho_hi reg9 canon4B ?_
    intro e01 e02 e03 e04 e12 e13 e14 e23 e24 e34
    dsimp only [reg9]
    by_cases hc : (canon4B e01 e02 e03 e12 e13 e23 == 56) = true
    · by_cases he04 : e04 = true
      · simp [hc, he04]; push_cast; norm_num
      · simp [hc, he04]; push_cast; norm_num
    · simp only [hc, Bool.false_eq_true, if_false, Int.cast_zero]
  have hsplit : ∀ e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool,
      phi e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 =
        cut0 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 + cut1 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 + cut2 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 + reg0 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 + reg1 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 + reg2 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 + reg3 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 + reg4 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 + reg5 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 + reg6 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 + reg7 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 + reg8 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 + reg9 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 := fun e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 => (hphi e01 e02 e03 e04 e12 e13 e14 e23 e24 e34).trans rfl
  simp_rw [hsplit]
  push_cast
  simp only [Finset.sum_add_distrib]
  linarith
private lemma s5_chain_unsat {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj]
    (hTF : H.CliqueFree 3)
    (hNe : Nonempty W)
    (phi t0 t1 t2 t3 : Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→ℤ)
    (h0 : ∀ e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool,
      (!(e01 && e12 && e02) && !(e01 && e13 && e03) && !(e01 && e14 && e04) &&
       !(e02 && e23 && e03) && !(e02 && e24 && e04) && !(e03 && e34 && e04) &&
       !(e12 && e23 && e13) && !(e12 && e24 && e14) && !(e13 && e34 && e14) &&
       !(e23 && e34 && e24)) = true →
      phi e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 = t0 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34)
    (h1 : ∀ e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool,
      (!(e01 && e12 && e02) && !(e01 && e13 && e03) && !(e01 && e14 && e04) &&
       !(e02 && e23 && e03) && !(e02 && e24 && e04) && !(e03 && e34 && e04) &&
       !(e12 && e23 && e13) && !(e12 && e24 && e14) && !(e13 && e34 && e14) &&
       !(e23 && e34 && e24)) = true →
      t0 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 + t0 e01 e02 e04 e03 e12 e14 e13 e24 e23 e34 = t1 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34)
    (h2 : ∀ e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool,
      (!(e01 && e12 && e02) && !(e01 && e13 && e03) && !(e01 && e14 && e04) &&
       !(e02 && e23 && e03) && !(e02 && e24 && e04) && !(e03 && e34 && e04) &&
       !(e12 && e23 && e13) && !(e12 && e24 && e14) && !(e13 && e34 && e14) &&
       !(e23 && e34 && e24)) = true →
      t1 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 + t1 e01 e03 e02 e04 e13 e12 e14 e23 e34 e24 + t1 e01 e04 e03 e02 e14 e13 e12 e34 e24 e23 = t2 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34)
    (h3 : ∀ e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool,
      (!(e01 && e12 && e02) && !(e01 && e13 && e03) && !(e01 && e14 && e04) &&
       !(e02 && e23 && e03) && !(e02 && e24 && e04) && !(e03 && e34 && e04) &&
       !(e12 && e23 && e13) && !(e12 && e24 && e14) && !(e13 && e34 && e14) &&
       !(e23 && e34 && e24)) = true →
      t2 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 + t2 e02 e01 e03 e04 e12 e23 e24 e13 e14 e34 + t2 e03 e02 e01 e04 e23 e13 e34 e12 e24 e14 + t2 e04 e02 e03 e01 e24 e34 e14 e23 e12 e13 = t3 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34)
    (h4 : ∀ e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool,
      (!(e01 && e12 && e02) && !(e01 && e13 && e03) && !(e01 && e14 && e04) &&
       !(e02 && e23 && e03) && !(e02 && e24 && e04) && !(e03 && e34 && e04) &&
       !(e12 && e23 && e13) && !(e12 && e24 && e14) && !(e13 && e34 && e14) &&
       !(e23 && e34 && e24)) = true →
      t3 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 + t3 e01 e12 e13 e14 e02 e03 e04 e23 e24 e34 + t3 e12 e02 e23 e24 e01 e13 e14 e03 e04 e34 + t3 e13 e23 e03 e34 e12 e01 e14 e02 e24 e04 + t3 e14 e24 e34 e04 e12 e13 e01 e23 e02 e03 < 0)
    (hnonneg : 0 ≤ ∑ v : Fin 5 → W, ((phi (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3))) (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3))) (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4))) (decide (H.Adj (v 3) (v 4))) : ℤ) : ℚ)) :
    False := by
  have hno_tri : ∀ a b c : W,
      ((!(decide (H.Adj a b) && decide (H.Adj b c) && decide (H.Adj a c)) : Bool)) = true := by
    intro a b c
    by_cases hab : H.Adj a b <;> by_cases hbc : H.Adj b c <;> by_cases hac : H.Adj a c <;> simp [hab, hbc, hac]
    exact OMA.R_Erdos128_erdos_128_R2.not_adj_of_cliqueFree_three hTF hab hbc hac
  have hisTF : ∀ v : Fin 5 → W,
      (!(decide (H.Adj (v 0) (v 1)) && decide (H.Adj (v 1) (v 2)) && decide (H.Adj (v 0) (v 2))) &&
       !(decide (H.Adj (v 0) (v 1)) && decide (H.Adj (v 1) (v 3)) && decide (H.Adj (v 0) (v 3))) &&
       !(decide (H.Adj (v 0) (v 1)) && decide (H.Adj (v 1) (v 4)) && decide (H.Adj (v 0) (v 4))) &&
       !(decide (H.Adj (v 0) (v 2)) && decide (H.Adj (v 2) (v 3)) && decide (H.Adj (v 0) (v 3))) &&
       !(decide (H.Adj (v 0) (v 2)) && decide (H.Adj (v 2) (v 4)) && decide (H.Adj (v 0) (v 4))) &&
       !(decide (H.Adj (v 0) (v 3)) && decide (H.Adj (v 3) (v 4)) && decide (H.Adj (v 0) (v 4))) &&
       !(decide (H.Adj (v 1) (v 2)) && decide (H.Adj (v 2) (v 3)) && decide (H.Adj (v 1) (v 3))) &&
       !(decide (H.Adj (v 1) (v 2)) && decide (H.Adj (v 2) (v 4)) && decide (H.Adj (v 1) (v 4))) &&
       !(decide (H.Adj (v 1) (v 3)) && decide (H.Adj (v 3) (v 4)) && decide (H.Adj (v 1) (v 4))) &&
       !(decide (H.Adj (v 2) (v 3)) && decide (H.Adj (v 3) (v 4)) && decide (H.Adj (v 2) (v 4)))) = true := by
    intro v; simp only [Bool.and_eq_true, hno_tri, and_self]
  have hsw_34 : ∀ f : Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→ℤ,
      ∑ v : Fin 5 → W, f (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 0) (v 3))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 1) (v 3))) (decide (H.Adj (v 2) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 3) (v 4))) = ∑ v : Fin 5 → W, f (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3))) (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3))) (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4))) (decide (H.Adj (v 3) (v 4))) := by
    intro f
    let eFun : (Fin 5 → W) ≃ (Fin 5 → W) :=
      { toFun := fun v i => v (match i with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 3)
        invFun := fun v i => v (match i with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 3)
        left_inv := fun v => funext fun i => by fin_cases i <;> rfl
        right_inv := fun v => funext fun i => by fin_cases i <;> rfl }
    refine Fintype.sum_equiv eFun _ _ fun v => ?_
    simp only [eFun, Equiv.coe_fn_mk]
    congr 1 <;> first | rfl | exact decide_eq_decide.mpr (H.adj_comm _ _)
  have hsw_23 : ∀ f : Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→ℤ,
      ∑ v : Fin 5 → W, f (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 3))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 3))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 3) (v 4))) (decide (H.Adj (v 2) (v 4))) = ∑ v : Fin 5 → W, f (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3))) (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3))) (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4))) (decide (H.Adj (v 3) (v 4))) := by
    intro f
    let eFun : (Fin 5 → W) ≃ (Fin 5 → W) :=
      { toFun := fun v i => v (match i with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 4)
        invFun := fun v i => v (match i with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 4)
        left_inv := fun v => funext fun i => by fin_cases i <;> rfl
        right_inv := fun v => funext fun i => by fin_cases i <;> rfl }
    refine Fintype.sum_equiv eFun _ _ fun v => ?_
    simp only [eFun, Equiv.coe_fn_mk]
    congr 1 <;> first | rfl | exact decide_eq_decide.mpr (H.adj_comm _ _)
  have hsw_24 : ∀ f : Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→ℤ,
      ∑ v : Fin 5 → W, f (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 0) (v 3))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 1) (v 3))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 3) (v 4))) (decide (H.Adj (v 2) (v 4))) (decide (H.Adj (v 2) (v 3))) = ∑ v : Fin 5 → W, f (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3))) (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3))) (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4))) (decide (H.Adj (v 3) (v 4))) := by
    intro f
    let eFun : (Fin 5 → W) ≃ (Fin 5 → W) :=
      { toFun := fun v i => v (match i with | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 3 | 4 => 2)
        invFun := fun v i => v (match i with | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 3 | 4 => 2)
        left_inv := fun v => funext fun i => by fin_cases i <;> rfl
        right_inv := fun v => funext fun i => by fin_cases i <;> rfl }
    refine Fintype.sum_equiv eFun _ _ fun v => ?_
    simp only [eFun, Equiv.coe_fn_mk]
    congr 1 <;> first | rfl | exact decide_eq_decide.mpr (H.adj_comm _ _)
  have hsw_12 : ∀ f : Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→ℤ,
      ∑ v : Fin 5 → W, f (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 3))) (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4))) (decide (H.Adj (v 1) (v 3))) (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 3) (v 4))) = ∑ v : Fin 5 → W, f (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3))) (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3))) (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4))) (decide (H.Adj (v 3) (v 4))) := by
    intro f
    let eFun : (Fin 5 → W) ≃ (Fin 5 → W) :=
      { toFun := fun v i => v (match i with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 4)
        invFun := fun v i => v (match i with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 4)
        left_inv := fun v => funext fun i => by fin_cases i <;> rfl
        right_inv := fun v => funext fun i => by fin_cases i <;> rfl }
    refine Fintype.sum_equiv eFun _ _ fun v => ?_
    simp only [eFun, Equiv.coe_fn_mk]
    congr 1 <;> first | rfl | exact decide_eq_decide.mpr (H.adj_comm _ _)
  have hsw_13 : ∀ f : Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→ℤ,
      ∑ v : Fin 5 → W, f (decide (H.Adj (v 0) (v 3))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 1) (v 3))) (decide (H.Adj (v 3) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 2) (v 4))) (decide (H.Adj (v 1) (v 4))) = ∑ v : Fin 5 → W, f (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3))) (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3))) (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4))) (decide (H.Adj (v 3) (v 4))) := by
    intro f
    let eFun : (Fin 5 → W) ≃ (Fin 5 → W) :=
      { toFun := fun v i => v (match i with | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1 | 4 => 4)
        invFun := fun v i => v (match i with | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1 | 4 => 4)
        left_inv := fun v => funext fun i => by fin_cases i <;> rfl
        right_inv := fun v => funext fun i => by fin_cases i <;> rfl }
    refine Fintype.sum_equiv eFun _ _ fun v => ?_
    simp only [eFun, Equiv.coe_fn_mk]
    congr 1 <;> first | rfl | exact decide_eq_decide.mpr (H.adj_comm _ _)
  have hsw_14 : ∀ f : Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→ℤ,
      ∑ v : Fin 5 → W, f (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3))) (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 2) (v 4))) (decide (H.Adj (v 3) (v 4))) (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3))) = ∑ v : Fin 5 → W, f (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3))) (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3))) (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4))) (decide (H.Adj (v 3) (v 4))) := by
    intro f
    let eFun : (Fin 5 → W) ≃ (Fin 5 → W) :=
      { toFun := fun v i => v (match i with | 0 => 0 | 1 => 4 | 2 => 2 | 3 => 3 | 4 => 1)
        invFun := fun v i => v (match i with | 0 => 0 | 1 => 4 | 2 => 2 | 3 => 3 | 4 => 1)
        left_inv := fun v => funext fun i => by fin_cases i <;> rfl
        right_inv := fun v => funext fun i => by fin_cases i <;> rfl }
    refine Fintype.sum_equiv eFun _ _ fun v => ?_
    simp only [eFun, Equiv.coe_fn_mk]
    congr 1 <;> first | rfl | exact decide_eq_decide.mpr (H.adj_comm _ _)
  have hsw_01 : ∀ f : Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→ℤ,
      ∑ v : Fin 5 → W, f (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3))) (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3))) (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4))) (decide (H.Adj (v 3) (v 4))) = ∑ v : Fin 5 → W, f (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3))) (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3))) (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4))) (decide (H.Adj (v 3) (v 4))) := by
    intro f
    let eFun : (Fin 5 → W) ≃ (Fin 5 → W) :=
      { toFun := fun v i => v (match i with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3 | 4 => 4)
        invFun := fun v i => v (match i with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3 | 4 => 4)
        left_inv := fun v => funext fun i => by fin_cases i <;> rfl
        right_inv := fun v => funext fun i => by fin_cases i <;> rfl }
    refine Fintype.sum_equiv eFun _ _ fun v => ?_
    simp only [eFun, Equiv.coe_fn_mk]
    congr 1 <;> first | rfl | exact decide_eq_decide.mpr (H.adj_comm _ _)
  have hsw_02 : ∀ f : Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→ℤ,
      ∑ v : Fin 5 → W, f (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4))) (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 1) (v 3))) (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 0) (v 3))) (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 3) (v 4))) = ∑ v : Fin 5 → W, f (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3))) (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3))) (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4))) (decide (H.Adj (v 3) (v 4))) := by
    intro f
    let eFun : (Fin 5 → W) ≃ (Fin 5 → W) :=
      { toFun := fun v i => v (match i with | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 3 | 4 => 4)
        invFun := fun v i => v (match i with | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 3 | 4 => 4)
        left_inv := fun v => funext fun i => by fin_cases i <;> rfl
        right_inv := fun v => funext fun i => by fin_cases i <;> rfl }
    refine Fintype.sum_equiv eFun _ _ fun v => ?_
    simp only [eFun, Equiv.coe_fn_mk]
    congr 1 <;> first | rfl | exact decide_eq_decide.mpr (H.adj_comm _ _)
  have hsw_03 : ∀ f : Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→ℤ,
      ∑ v : Fin 5 → W, f (decide (H.Adj (v 1) (v 3))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 0) (v 3))) (decide (H.Adj (v 3) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 2) (v 4))) (decide (H.Adj (v 0) (v 4))) = ∑ v : Fin 5 → W, f (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3))) (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3))) (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4))) (decide (H.Adj (v 3) (v 4))) := by
    intro f
    let eFun : (Fin 5 → W) ≃ (Fin 5 → W) :=
      { toFun := fun v i => v (match i with | 0 => 3 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 4)
        invFun := fun v i => v (match i with | 0 => 3 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 4)
        left_inv := fun v => funext fun i => by fin_cases i <;> rfl
        right_inv := fun v => funext fun i => by fin_cases i <;> rfl }
    refine Fintype.sum_equiv eFun _ _ fun v => ?_
    simp only [eFun, Equiv.coe_fn_mk]
    congr 1 <;> first | rfl | exact decide_eq_decide.mpr (H.adj_comm _ _)
  have hsw_04 : ∀ f : Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→ℤ,
      ∑ v : Fin 5 → W, f (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 4))) (decide (H.Adj (v 3) (v 4))) (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3))) (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3))) = ∑ v : Fin 5 → W, f (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3))) (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3))) (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4))) (decide (H.Adj (v 3) (v 4))) := by
    intro f
    let eFun : (Fin 5 → W) ≃ (Fin 5 → W) :=
      { toFun := fun v i => v (match i with | 0 => 4 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 0)
        invFun := fun v i => v (match i with | 0 => 4 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 0)
        left_inv := fun v => funext fun i => by fin_cases i <;> rfl
        right_inv := fun v => funext fun i => by fin_cases i <;> rfl }
    refine Fintype.sum_equiv eFun _ _ fun v => ?_
    simp only [eFun, Equiv.coe_fn_mk]
    congr 1 <;> first | rfl | exact decide_eq_decide.mpr (H.adj_comm _ _)
  have hs0 : ∑ v : Fin 5 → W, phi (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3))) (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3))) (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4))) (decide (H.Adj (v 3) (v 4))) = ∑ v : Fin 5 → W, t0 (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3))) (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3))) (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4))) (decide (H.Adj (v 3) (v 4))) :=
    Finset.sum_congr rfl fun v _ => h0 _ _ _ _ _ _ _ _ _ _ (hisTF v)
  have hs1 : ∑ v : Fin 5 → W, t1 (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3))) (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3))) (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4))) (decide (H.Adj (v 3) (v 4))) = 2 * ∑ v : Fin 5 → W, t0 (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3))) (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3))) (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4))) (decide (H.Adj (v 3) (v 4))) := by
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl fun v _ => (h1 _ _ _ _ _ _ _ _ _ _ (hisTF v)).symm
    rw [h, Finset.sum_add_distrib, hsw_34 t0]; ring
  have hs2 : ∑ v : Fin 5 → W, t2 (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3))) (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3))) (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4))) (decide (H.Adj (v 3) (v 4))) = 3 * ∑ v : Fin 5 → W, t1 (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3))) (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3))) (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4))) (decide (H.Adj (v 3) (v 4))) := by
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl fun v _ => (h2 _ _ _ _ _ _ _ _ _ _ (hisTF v)).symm
    rw [h, Finset.sum_add_distrib, Finset.sum_add_distrib, hsw_23 t1, hsw_24 t1]; ring
  have hs3 : ∑ v : Fin 5 → W, t3 (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3))) (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3))) (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4))) (decide (H.Adj (v 3) (v 4))) = 4 * ∑ v : Fin 5 → W, t2 (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3))) (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3))) (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4))) (decide (H.Adj (v 3) (v 4))) := by
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl fun v _ => (h3 _ _ _ _ _ _ _ _ _ _ (hisTF v)).symm
    rw [h, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hsw_12 t2, hsw_13 t2, hsw_14 t2]; ring
  have hs4 : 5 * ∑ v : Fin 5 → W, t3 (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3))) (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3))) (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4))) (decide (H.Adj (v 3) (v 4))) < 0 := by
    obtain ⟨w0⟩ := hNe
    have hlt := Finset.sum_lt_sum_of_nonempty
      (⟨fun _ => w0, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin 5 → W)).Nonempty)
      (fun v _ => h4 _ _ _ _ _ _ _ _ _ _ (hisTF v))
    simp only [Finset.sum_const_zero] at hlt
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      hsw_01 t3, hsw_02 t3, hsw_03 t3, hsw_04 t3] at hlt
    linarith
  have hsum_neg : ∑ v : Fin 5 → W, phi (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3))) (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3))) (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4))) (decide (H.Adj (v 3) (v 4))) < 0 := by omega
  have hq_neg : ∑ v : Fin 5 → W, ((phi (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3))) (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3))) (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4))) (decide (H.Adj (v 3) (v 4))) : ℤ) : ℚ) < 0 := by
    have h1q : (∑ v : Fin 5 → W, ((phi (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3))) (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3))) (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4))) (decide (H.Adj (v 3) (v 4))) : ℤ) : ℚ)) = ((∑ v : Fin 5 → W, phi (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3))) (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3))) (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4))) (decide (H.Adj (v 3) (v 4))) : ℤ) : ℚ) := by
      push_cast; rfl
    rw [h1q]; exact_mod_cast hsum_neg
  linarith
private lemma boxA_unsat {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj]
    (hTF : H.CliqueFree 3)
    (hNe : Nonempty W)
    (phi : Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→ℤ)
    (hphi : ∀ e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool,
      phi e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 =
        let r8 : Nat → Int := fun m => if m == 0 then -1 else 1
        let canon4B : Bool → Bool → Bool → Bool → Bool → Bool → Nat := (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 0 1) (fun b => Bool.casesOn b 1 3)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1 3) (fun b => Bool.casesOn b 3 7))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 8 9) (fun b => Bool.casesOn b 9 11)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 12 13) (fun b => Bool.casesOn b 13 15)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 8 9) (fun b => Bool.casesOn b 12 13)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 9 11) (fun b => Bool.casesOn b 13 15))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 24 25) (fun b => Bool.casesOn b 26 27)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 26 27) (fun b => Bool.casesOn b 30 31))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 8 12) (fun b => Bool.casesOn b 9 13)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 9 13) (fun b => Bool.casesOn b 11 15))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 24 26) (fun b => Bool.casesOn b 25 27)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 26 30) (fun b => Bool.casesOn b 27 31)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 24 26) (fun b => Bool.casesOn b 26 30)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 25 27) (fun b => Bool.casesOn b 27 31))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 56 57) (fun b => Bool.casesOn b 57 59)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 57 59) (fun b => Bool.casesOn b 59 63))))))
        let c0 : Int :=
          if e01 == false && e02 == false && e12 == false then
            let mu := (if e03 then 1 else 0) + (if e13 then 2 else 0) + (if e23 then 4 else 0)
            let mv := (if e04 then 1 else 0) + (if e14 then 2 else 0) + (if e24 then 4 else 0)
            let rp := r8 mu * r8 mv
            (-190462253977430832812884560) + (0) * rp + (if e34 then (1176129337414593230568900000) + (979744104822175065909900000) * rp else 0)
          else 0
        let c1 : Int :=
          if e01 == false && e02 == false && e12 == true then
            let mu := (if e03 then 1 else 0) + (if e13 then 2 else 0) + (if e23 then 4 else 0)
            let mv := (if e04 then 1 else 0) + (if e14 then 2 else 0) + (if e24 then 4 else 0)
            let rp := r8 mu * r8 mv
            (-560036566699844726280821760) + (750048973258720615554672000) * rp + (if e34 then (3472025480887675207166190000) + (3125204055244669231477800000) * rp else 0)
          else 0
        let c2 : Int :=
          if e01 == false && e02 == true && e12 == true then
            let mu := (if e03 then 1 else 0) + (if e13 then 2 else 0) + (if e23 then 4 else 0)
            let mv := (if e04 then 1 else 0) + (if e14 then 2 else 0) + (if e24 then 4 else 0)
            let rp := r8 mu * r8 mv
            (-497899766213125228442363328) + (0) * rp + (if e34 then (3074596199016498690854320000) + (2561212789162166812975120000) * rp else 0)
          else 0
        let c4 := canon4B e01 e02 e03 e12 e13 e23
        let e04i : Int := if e04 then (1 : Int) else 0
        let r0 : Int := if c4 == 8 then (1867463662146882676236360000) * e04i + (-349215704821467060456199320) else 0
        let r1 : Int := if c4 == 0 then (-1009739710370566390597200000) * e04i + (190335935404851764627572200) else 0
        let r2 : Int := if c4 == 1 then (-498194697474029854116000000) * e04i + (93909700473854627500866000) else 0
        let r3 : Int := if c4 == 3 then (-1997287339194526926456000000) * e04i + (376488663438168325636956000) else 0
        let r4 : Int := if c4 == 9 then (-2873021018687511809594400000) * e04i + (541564462022595976108544400) else 0
        let r5 : Int := if c4 == 11 then (-4032023815998951232783050000) * e04i + (760036489315802307379604925) else 0
        let r6 : Int := if c4 == 13 then (-2246064501134022205127400000) * e04i + (423383158463763185666514900) else 0
        let r7 : Int := if c4 == 24 then (-1503221523709565002543200000) * e04i + (283357257219253002979393200) else 0
        let r8 : Int := if c4 == 26 then (-246592459196642709914400000) * e04i + (46482678558567150818864400) else 0
        let r9 : Int := if c4 == 56 then (-1201833049896508653023400000) * e04i + (226545529905491881094910900) else 0
        c0 + c1 + c2 + r0 + r1 + r2 + r3 + r4 + r5 + r6 + r7 + r8 + r9)
    (hnonneg : 0 ≤ ∑ v : Fin 5 → W, ((phi (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3))) (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3))) (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4))) (decide (H.Adj (v 3) (v 4))) : ℤ) : ℚ)) :
    False := by
  let r8 : Nat → Int := fun m => if m == 0 then -1 else 1
  let canon4B : Bool → Bool → Bool → Bool → Bool → Bool → Nat := (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 0 1) (fun b => Bool.casesOn b 1 3)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1 3) (fun b => Bool.casesOn b 3 7))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 8 9) (fun b => Bool.casesOn b 9 11)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 12 13) (fun b => Bool.casesOn b 13 15)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 8 9) (fun b => Bool.casesOn b 12 13)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 9 11) (fun b => Bool.casesOn b 13 15))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 24 25) (fun b => Bool.casesOn b 26 27)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 26 27) (fun b => Bool.casesOn b 30 31))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 8 12) (fun b => Bool.casesOn b 9 13)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 9 13) (fun b => Bool.casesOn b 11 15))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 24 26) (fun b => Bool.casesOn b 25 27)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 26 30) (fun b => Bool.casesOn b 27 31)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 24 26) (fun b => Bool.casesOn b 26 30)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 25 27) (fun b => Bool.casesOn b 27 31))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 56 57) (fun b => Bool.casesOn b 57 59)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 57 59) (fun b => Bool.casesOn b 59 63))))))
  let phiBits (e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool) : Int :=
    let c0 : Int :=
      if e01 == false && e02 == false && e12 == false then
        let mu := (if e03 then 1 else 0) + (if e13 then 2 else 0) + (if e23 then 4 else 0)
        let mv := (if e04 then 1 else 0) + (if e14 then 2 else 0) + (if e24 then 4 else 0)
        let rp := r8 mu * r8 mv
        (-190462253977430832812884560) + (0) * rp + (if e34 then (1176129337414593230568900000) + (979744104822175065909900000) * rp else 0)
      else 0
    let c1 : Int :=
      if e01 == false && e02 == false && e12 == true then
        let mu := (if e03 then 1 else 0) + (if e13 then 2 else 0) + (if e23 then 4 else 0)
        let mv := (if e04 then 1 else 0) + (if e14 then 2 else 0) + (if e24 then 4 else 0)
        let rp := r8 mu * r8 mv
        (-560036566699844726280821760) + (750048973258720615554672000) * rp + (if e34 then (3472025480887675207166190000) + (3125204055244669231477800000) * rp else 0)
      else 0
    let c2 : Int :=
      if e01 == false && e02 == true && e12 == true then
        let mu := (if e03 then 1 else 0) + (if e13 then 2 else 0) + (if e23 then 4 else 0)
        let mv := (if e04 then 1 else 0) + (if e14 then 2 else 0) + (if e24 then 4 else 0)
        let rp := r8 mu * r8 mv
        (-497899766213125228442363328) + (0) * rp + (if e34 then (3074596199016498690854320000) + (2561212789162166812975120000) * rp else 0)
      else 0
    let c4 := canon4B e01 e02 e03 e12 e13 e23
    let e04i : Int := if e04 then (1 : Int) else 0
    let r0 : Int := if c4 == 8 then (1867463662146882676236360000) * e04i + (-349215704821467060456199320) else 0
    let r1 : Int := if c4 == 0 then (-1009739710370566390597200000) * e04i + (190335935404851764627572200) else 0
    let r2 : Int := if c4 == 1 then (-498194697474029854116000000) * e04i + (93909700473854627500866000) else 0
    let r3 : Int := if c4 == 3 then (-1997287339194526926456000000) * e04i + (376488663438168325636956000) else 0
    let r4 : Int := if c4 == 9 then (-2873021018687511809594400000) * e04i + (541564462022595976108544400) else 0
    let r5 : Int := if c4 == 11 then (-4032023815998951232783050000) * e04i + (760036489315802307379604925) else 0
    let r6 : Int := if c4 == 13 then (-2246064501134022205127400000) * e04i + (423383158463763185666514900) else 0
    let r7 : Int := if c4 == 24 then (-1503221523709565002543200000) * e04i + (283357257219253002979393200) else 0
    let r8 : Int := if c4 == 26 then (-246592459196642709914400000) * e04i + (46482678558567150818864400) else 0
    let r9 : Int := if c4 == 56 then (-1201833049896508653023400000) * e04i + (226545529905491881094910900) else 0
    c0 + c1 + c2 + r0 + r1 + r2 + r3 + r4 + r5 + r6 + r7 + r8 + r9
  let t0 : Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Int := (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-126318572579068185312360 : Int) 2155747123664189228293487640) (fun b => Bool.casesOn b (-126318572579068185312360 : Int) 196258914019839096473687640)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-96552553503576205312018560 : Int) 99832679088841959346981440) (fun b => Bool.casesOn b (-96552553503576205312018560 : Int) 0))) (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (-126318572579068185312360 : Int) 196258914019839096473687640)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-96552553503576205312018560 : Int) 2059320888733192091166781440) (fun b => Bool.casesOn b (-96552553503576205312018560 : Int) 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-96552553503576205312018560 : Int) 99832679088841959346981440) (fun b => Bool.casesOn b (-96552553503576205312018560 : Int) 2059320888733192091166781440)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 186026409460737492824071440 382411642053155657483071440) (fun b => Bool.casesOn b 186026409460737492824071440 0))) (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (-96552553503576205312018560 : Int) 0)) (fun _ => (fun b => Bool.casesOn b 186026409460737492824071440 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 283922107032730516774716240 6881151643165074955418706240) (fun b => Bool.casesOn b (-1216175839484710714334627760 : Int) (-869354413841704738646237760 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-933596876520397016198537760 : Int) (-586775450877391040510147760 : Int)) (fun b => Bool.casesOn b 566501069997044214910806240 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1216175839484710714334627760 : Int) (-869354413841704738646237760 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 566501069997044214910806240 7163730606129388653554796240) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-933596876520397016198537760 : Int) (-586775450877391040510147760 : Int)) (fun b => Bool.casesOn b 566501069997044214910806240 7163730606129388653554796240)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 566501069997044214910806240 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (-1009866028943145458782512360 : Int) (-813480796350727294123512360 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-594747250977606059428018560 : Int) 1561126191259162237050781440) (fun b => Bool.casesOn b (-594747250977606059428018560 : Int) 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (-594747250977606059428018560 : Int) 1561126191259162237050781440)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1811260929733789433631928560 : Int) 344612512502978862846871440) (fun b => Bool.casesOn b (-1811260929733789433631928560 : Int) 0))) (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (-594747250977606059428018560 : Int) 0)) (fun _ => (fun b => Bool.casesOn b (-1811260929733789433631928560 : Int) 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (-1714370536958740568450627760 : Int) (-1367549111315734592762237760 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1430786269197482711545193760 : Int) 5166443266934861727098796240) (fun b => Bool.casesOn b (-1430786269197482711545193760 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1714370536958740568450627760 : Int) (-1367549111315734592762237760 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1430786269197482711545193760 : Int) 5166443266934861727098796240) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (-1430786269197482711545193760 : Int) 5166443266934861727098796240)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1430786269197482711545193760 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-539677958798897893269083880 : Int) (-343292726206479728610083880 : Int)) (fun b => Bool.casesOn b (-539677958798897893269083880 : Int) 1616195483437870403209716120)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 351102208045165143295659840 547487440637583307954659840) (fun b => Bool.casesOn b 351102208045165143295659840 0))) (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (-539677958798897893269083880 : Int) 1616195483437870403209716120)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 351102208045165143295659840 2506975650281933439774459840) (fun b => Bool.casesOn b 351102208045165143295659840 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 351102208045165143295659840 547487440637583307954659840) (fun b => Bool.casesOn b 351102208045165143295659840 2506975650281933439774459840)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 569574235338371474566720365 765959467930789639225720365) (fun b => Bool.casesOn b 569574235338371474566720365 0))) (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b 351102208045165143295659840 0)) (fun _ => (fun b => Bool.casesOn b 569574235338371474566720365 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1310085539958565341835493760 : Int) (-963264114315559366147103760 : Int)) (fun b => Bool.casesOn b 190012406558875889273850240 6787241942691220327917840240)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-886702381494802156168978860 : Int) (-539880955851796180480588860 : Int)) (fun b => Bool.casesOn b 613395565022639074940365140 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 190012406558875889273850240 6787241942691220327917840240) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 613395565022639074940365140 7210625101154983513584355140) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-886702381494802156168978860 : Int) (-539880955851796180480588860 : Int)) (fun b => Bool.casesOn b 613395565022639074940365140 7210625101154983513584355140)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 613395565022639074940365140 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b 1327785703347984782967276120 0)) (fun _ => (fun b => Bool.casesOn b (-2521918810642346666298740160 : Int) 0)))) (fun _ => (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (-2521918810642346666298740160 : Int) 0)) (fun _ => (fun b => Bool.casesOn b (-3462449580660579758216329635 : Int) 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b 190012406558875889273850240 0)) (fun _ => (fun b => Bool.casesOn b (-1632668936111383130187034860 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 190012406558875889273850240 0) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1632668936111383130187034860 : Int) 0) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (-1632668936111383130187034860 : Int) 0)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1632668936111383130187034860 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (fun _ => (fun _ => (-349215704821467060456199320 : Int))) (fun b => Bool.casesOn b (fun _ => 541564462022595976108544400) (fun b => Bool.casesOn b 541564462022595976108544400 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun _ => 0)) (fun b => Bool.casesOn b (fun _ => 423383158463763185666514900) (fun b => Bool.casesOn b 423383158463763185666514900 0))) (fun b => Bool.casesOn b (fun _ => (fun _ => 0)) (fun _ => (fun b => Bool.casesOn b 423383158463763185666514900 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 43664695809470747666181072 5679473683988136251495621072) (fun b => Bool.casesOn b 43664695809470747666181072 557048105663802625545381072)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 262136723102677078937241597 775520132957008956816441597) (fun b => Bool.casesOn b 262136723102677078937241597 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 43664695809470747666181072 557048105663802625545381072) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 262136723102677078937241597 5897945711281342582766681597) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-74516607749362042775848428 : Int) 438866802104969835103351572) (fun b => Bool.casesOn b (-74516607749362042775848428 : Int) 5561292380429303461053591572)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-74516607749362042775848428 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 1518247957325415615780160680) (fun _ => 0)) (fun b => Bool.casesOn b (fun _ => (-2331456556664915833485855600 : Int)) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun _ => 0)) (fun b => Bool.casesOn b (fun _ => (-1822681342670259019460885100 : Int)) (fun _ => 0))) (fun b => Bool.casesOn b (fun _ => (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1822681342670259019460885100 : Int) 0) (fun _ => 0))))) (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2829356322878041061928218928 : Int) (-2315972913023709184049018928 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3769887092896274153845808403 : Int) 1865921895282391349983631597) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2320581108883384247903248428 : Int) 3315227879295281255926191572) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2320581108883384247903248428 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (fun _ => (fun _ => 283357257219253002979393200)) (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun _ => 46482678558567150818864400)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b 46482678558567150818864400 0)) (fun _ => (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-451417087654558077623498928 : Int) 61966322199773800255701072) (fun b => Bool.casesOn b (-451417087654558077623498928 : Int) 5184391900524107426205941072)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-451417087654558077623498928 : Int) 5184391900524107426205941072) (fun _ => 0)) (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-497899766213125228442363328 : Int) 15483643641206649436836672) (fun b => Bool.casesOn b (-497899766213125228442363328 : Int) 5137909221965540275387076672)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-497899766213125228442363328 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1219864266490311999563806800 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))) (fun _ => (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-200109780638075559095535600 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))))) (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-698009546851200787537898928 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))) (fun _ => (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-497899766213125228442363328 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (fun _ => (fun _ => (-349215704821467060456199320 : Int))) (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun _ => 541564462022595976108544400)) (fun b => Bool.casesOn b (fun _ => 423383158463763185666514900) (fun b => Bool.casesOn b 423383158463763185666514900 0))) (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b 541564462022595976108544400 0)) (fun _ => (fun b => Bool.casesOn b 423383158463763185666514900 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun _ => 541564462022595976108544400)) (fun b => Bool.casesOn b (fun _ => 423383158463763185666514900) (fun b => Bool.casesOn b 423383158463763185666514900 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 541564462022595976108544400) (fun _ => 0)) (fun b => Bool.casesOn b (fun _ => 423383158463763185666514900) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun _ => 760036489315802307379604925)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 760036489315802307379604925 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun _ => 1518247957325415615780160680)) (fun _ => (fun _ => 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun _ => (-2331456556664915833485855600 : Int))) (fun b => Bool.casesOn b (fun _ => (-1822681342670259019460885100 : Int)) (fun b => Bool.casesOn b (-1822681342670259019460885100 : Int) 0))) (fun _ => (fun _ => (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun _ => (-2331456556664915833485855600 : Int))) (fun b => Bool.casesOn b (fun _ => (-1822681342670259019460885100 : Int)) (fun b => Bool.casesOn b (-1822681342670259019460885100 : Int) 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun _ => (-3271987326683148925403445075 : Int))) (fun _ => (fun _ => 0))) (fun _ => (fun _ => (fun _ => 0))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (fun _ => (fun _ => 283357257219253002979393200)) (fun b => Bool.casesOn b (fun _ => 46482678558567150818864400) (fun b => Bool.casesOn b 46482678558567150818864400 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun _ => 46482678558567150818864400)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 46482678558567150818864400) (fun _ => 0)) (fun _ => (fun _ => 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (-1219864266490311999563806800 : Int) 0)) (fun _ => (fun b => Bool.casesOn b (-200109780638075559095535600 : Int) 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (-200109780638075559095535600 : Int) 0)) (fun _ => (fun _ => 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0)))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (fun _ => (fun _ => 283357257219253002979393200)) (fun b => Bool.casesOn b (fun _ => 46482678558567150818864400) (fun b => Bool.casesOn b 46482678558567150818864400 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun _ => 46482678558567150818864400)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b 46482678558567150818864400 0)) (fun _ => (fun _ => 0))))) (fun _ => (fun _ => (fun _ => (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (-1219864266490311999563806800 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun _ => (-200109780638075559095535600 : Int)) (fun _ => 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (-200109780638075559095535600 : Int)) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun _ => (fun _ => (fun _ => 0))))) (fun _ => (fun _ => (fun _ => (fun _ => (fun _ => 0))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (fun _ => (fun _ => 226545529905491881094910900)) (fun _ => (fun _ => 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0))))) (fun _ => (fun _ => (fun _ => (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-975287519991016771928489100 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0))))) (fun _ => (fun _ => (fun _ => (fun _ => (fun _ => 0))))))))))
  let t1 : Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Int := (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-252637145158136370624720 : Int) 4311494247328378456586975280) (fun b => Bool.casesOn b (-96678872076155273497330920 : Int) 296091593108681055820669080)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-96678872076155273497330920 : Int) 296091593108681055820669080) (fun b => Bool.casesOn b (-193105107007152410624037120 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-96678872076155273497330920 : Int) 296091593108681055820669080) (fun b => Bool.casesOn b 185900090888158424638759080 578670556072994753956759080)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-193105107007152410624037120 : Int) 4118641777466384182333562880) (fun b => Bool.casesOn b 89473855957161287512052880 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-96678872076155273497330920 : Int) 296091593108681055820669080) (fun b => Bool.casesOn b (-193105107007152410624037120 : Int) 4118641777466384182333562880)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 185900090888158424638759080 578670556072994753956759080) (fun b => Bool.casesOn b 89473855957161287512052880 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-193105107007152410624037120 : Int) 0) (fun b => Bool.casesOn b 89473855957161287512052880 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 89473855957161287512052880 0) (fun b => Bool.casesOn b 372052818921474985648142880 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 567844214065461033549432480 13762303286330149910837412480) (fun b => Bool.casesOn b (-2149772716005107730533165520 : Int) (-1456129864719095779156385520 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2149772716005107730533165520 : Int) (-1456129864719095779156385520 : Int)) (fun b => Bool.casesOn b 1133002139994088429821612480 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2149772716005107730533165520 : Int) (-1456129864719095779156385520 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1133002139994088429821612480 14327461212258777307109592480) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2149772716005107730533165520 : Int) (-1456129864719095779156385520 : Int)) (fun b => Bool.casesOn b 1133002139994088429821612480 14327461212258777307109592480)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1133002139994088429821612480 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1549543987742043352051596240 : Int) (-1156773522557207022733596240 : Int)) (fun b => Bool.casesOn b (-658763820897980315486852520 : Int) (-265993355713143986168852520 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1134425209776503952697102440 : Int) 3177321674697032640260497560) (fun b => Bool.casesOn b (-243645042932440916132358720 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-658763820897980315486852520 : Int) (-265993355713143986168852520 : Int)) (fun b => Bool.casesOn b (-440291793604773984215791995 : Int) (-47521328419937654897791995 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-243645042932440916132358720 : Int) 4068101841541095676825241280) (fun b => Bool.casesOn b (-25173015639234584861298195 : Int) 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1134425209776503952697102440 : Int) 3177321674697032640260497560) (fun b => Bool.casesOn b (-243645042932440916132358720 : Int) 4068101841541095676825241280)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2350938888532687326901012440 : Int) 1960807995940849266056587560) (fun b => Bool.casesOn b (-1460158721688624290336268720 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-243645042932440916132358720 : Int) 0) (fun b => Bool.casesOn b (-25173015639234584861298195 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1460158721688624290336268720 : Int) 0) (fun b => Bool.casesOn b (-1241686694395417959065208195 : Int) 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3024456076917305910286121520 : Int) (-2330813225631293958909341520 : Int)) (fun b => Bool.casesOn b (-2601072918453542724619606620 : Int) (-1907430067167530773242826620 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1240773862638606822271343520 : Int) 11953685209626082055016636480) (fun b => Bool.casesOn b (-817390704174843636604828620 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2601072918453542724619606620 : Int) (-1907430067167530773242826620 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-817390704174843636604828620 : Int) 12377068368089845240683151380) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1240773862638606822271343520 : Int) 11953685209626082055016636480) (fun b => Bool.casesOn b (-817390704174843636604828620 : Int) 12377068368089845240683151380)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-817390704174843636604828620 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1549543987742043352051596240 : Int) (-1156773522557207022733596240 : Int)) (fun b => Bool.casesOn b (-1134425209776503952697102440 : Int) 3177321674697032640260497560)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-658763820897980315486852520 : Int) (-265993355713143986168852520 : Int)) (fun b => Bool.casesOn b (-243645042932440916132358720 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1134425209776503952697102440 : Int) 3177321674697032640260497560) (fun b => Bool.casesOn b (-2350938888532687326901012440 : Int) 1960807995940849266056587560)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-243645042932440916132358720 : Int) 4068101841541095676825241280) (fun b => Bool.casesOn b (-1460158721688624290336268720 : Int) 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-658763820897980315486852520 : Int) (-265993355713143986168852520 : Int)) (fun b => Bool.casesOn b (-243645042932440916132358720 : Int) 4068101841541095676825241280)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-440291793604773984215791995 : Int) (-47521328419937654897791995 : Int)) (fun b => Bool.casesOn b (-25173015639234584861298195 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-243645042932440916132358720 : Int) 0) (fun b => Bool.casesOn b (-1460158721688624290336268720 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-25173015639234584861298195 : Int) 0) (fun b => Bool.casesOn b (-1241686694395417959065208195 : Int) 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3024456076917305910286121520 : Int) (-2330813225631293958909341520 : Int)) (fun b => Bool.casesOn b (-1240773862638606822271343520 : Int) 11953685209626082055016636480)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2601072918453542724619606620 : Int) (-1907430067167530773242826620 : Int)) (fun b => Bool.casesOn b (-817390704174843636604828620 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1240773862638606822271343520 : Int) 11953685209626082055016636480) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-817390704174843636604828620 : Int) 12377068368089845240683151380) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2601072918453542724619606620 : Int) (-1907430067167530773242826620 : Int)) (fun b => Bool.casesOn b (-817390704174843636604828620 : Int) 12377068368089845240683151380)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-817390704174843636604828620 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 2655571406695969565934552240 0) (fun b => Bool.casesOn b (-1194133107294361883331464040 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1194133107294361883331464040 : Int) 0) (fun b => Bool.casesOn b (-5043837621284693332597480320 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1194133107294361883331464040 : Int) 0) (fun b => Bool.casesOn b (-2134663877312594975249053515 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-5043837621284693332597480320 : Int) 0) (fun b => Bool.casesOn b (-5984368391302926424515069795 : Int) 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1194133107294361883331464040 : Int) 0) (fun b => Bool.casesOn b (-5043837621284693332597480320 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2134663877312594975249053515 : Int) 0) (fun b => Bool.casesOn b (-5984368391302926424515069795 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-5043837621284693332597480320 : Int) 0) (fun b => Bool.casesOn b (-5984368391302926424515069795 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-5984368391302926424515069795 : Int) 0) (fun b => Bool.casesOn b (-6924899161321159516432659270 : Int) 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 380024813117751778547700480 0) (fun b => Bool.casesOn b (-1442656529552507240913184620 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1442656529552507240913184620 : Int) 0) (fun b => Bool.casesOn b (-3265337872222766260374069720 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1442656529552507240913184620 : Int) 0) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3265337872222766260374069720 : Int) 0) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1442656529552507240913184620 : Int) 0) (fun b => Bool.casesOn b (-3265337872222766260374069720 : Int) 0)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3265337872222766260374069720 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (-698431409642934120912398640 : Int)) (fun _ => 192348757201128915652345080)) (fun b => Bool.casesOn b (fun _ => 192348757201128915652345080) (fun b => Bool.casesOn b 1083128924045191952217088800 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (-349215704821467060456199320 : Int)) (fun _ => 74167453642296125210315580)) (fun b => Bool.casesOn b (fun _ => 541564462022595976108544400) (fun b => Bool.casesOn b 964947620486359161775059300 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (-349215704821467060456199320 : Int)) (fun _ => 541564462022595976108544400)) (fun b => Bool.casesOn b (fun _ => 74167453642296125210315580) (fun b => Bool.casesOn b 964947620486359161775059300 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 0) (fun b => Bool.casesOn b 423383158463763185666514900 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 423383158463763185666514900 0) (fun b => Bool.casesOn b 846766316927526371333029800 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 87329391618941495332362144 11358947367976272502991242144) (fun b => Bool.casesOn b 305801418912147826603422669 1332568238620811582361822669)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 305801418912147826603422669 1332568238620811582361822669) (fun b => Bool.casesOn b 524273446205354157874483194 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-30851911939891295109667356 : Int) 995914907768772460648732644) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 187620115353315036161393169 11459238091710646043820273169) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-30851911939891295109667356 : Int) 995914907768772460648732644) (fun b => Bool.casesOn b 187620115353315036161393169 11459238091710646043820273169)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-149033215498724085551696856 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 1801605214544668618759553880) (fun _ => 0)) (fun b => Bool.casesOn b (fun _ => (-2048099299445662830506462400 : Int)) (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 1564730635883982766599025080) (fun _ => 0)) (fun b => Bool.casesOn b (fun _ => (-2284973878106348682666991200 : Int)) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 283357257219253002979393200) (fun _ => 0)) (fun b => Bool.casesOn b (fun _ => (-1539324085451006016481491900 : Int)) (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 46482678558567150818864400 0) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1776198664111691868642020700 : Int) 0) (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3280773410532599139551717856 : Int) (-2254006590823935383793317856 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4221304180550832231469307331 : Int) 7050313795806498776189572669) (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3327256089091166290370582256 : Int) (-2300489269382502534612182256 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4267786859109399382288171731 : Int) 7003831117247931625370708269) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2771998196537942325526747356 : Int) 8499619779819388682132132644) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2818480875096509476345611756 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 1801605214544668618759553880) (fun _ => (-2048099299445662830506462400 : Int))) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 283357257219253002979393200) (fun _ => (-1539324085451006016481491900 : Int))) (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 1564730635883982766599025080) (fun _ => (-2284973878106348682666991200 : Int))) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 46482678558567150818864400 0) (fun b => Bool.casesOn b (-1776198664111691868642020700 : Int) 0)) (fun _ => (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3280773410532599139551717856 : Int) (-2254006590823935383793317856 : Int)) (fun b => Bool.casesOn b (-4221304180550832231469307331 : Int) 7050313795806498776189572669)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2771998196537942325526747356 : Int) 8499619779819388682132132644) (fun _ => 0)) (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3327256089091166290370582256 : Int) (-2300489269382502534612182256 : Int)) (fun b => Bool.casesOn b (-4267786859109399382288171731 : Int) 7003831117247931625370708269)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2818480875096509476345611756 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2439728532980623999127613600 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1419974047128387558659342400 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1419974047128387558659342400 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-400219561276151118191071200 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1396019093702401575075797856 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1195909313064326015980262256 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1195909313064326015980262256 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-995799532426250456884726656 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (-698431409642934120912398640 : Int)) (fun _ => (-349215704821467060456199320 : Int))) (fun b => Bool.casesOn b (fun _ => (-349215704821467060456199320 : Int)) (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 192348757201128915652345080) (fun _ => 74167453642296125210315580)) (fun b => Bool.casesOn b (fun _ => 541564462022595976108544400) (fun b => Bool.casesOn b 423383158463763185666514900 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 192348757201128915652345080) (fun _ => 541564462022595976108544400)) (fun b => Bool.casesOn b (fun _ => 74167453642296125210315580) (fun b => Bool.casesOn b 423383158463763185666514900 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1083128924045191952217088800 0) (fun b => Bool.casesOn b 964947620486359161775059300 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 964947620486359161775059300 0) (fun b => Bool.casesOn b 846766316927526371333029800 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 1083128924045191952217088800) (fun _ => 964947620486359161775059300)) (fun b => Bool.casesOn b (fun _ => 964947620486359161775059300) (fun b => Bool.casesOn b 846766316927526371333029800 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 1301600951338398283488149325) (fun _ => 0)) (fun b => Bool.casesOn b (fun _ => 1183419647779565493046119825) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 1301600951338398283488149325) (fun _ => 1183419647779565493046119825)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1520072978631604614759209850 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 1801605214544668618759553880) (fun _ => 1564730635883982766599025080)) (fun b => Bool.casesOn b (fun _ => 283357257219253002979393200) (fun b => Bool.casesOn b 46482678558567150818864400 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (-2048099299445662830506462400 : Int)) (fun _ => (-2284973878106348682666991200 : Int))) (fun b => Bool.casesOn b (fun _ => (-1539324085451006016481491900 : Int)) (fun b => Bool.casesOn b (-1776198664111691868642020700 : Int) 0))) (fun _ => (fun _ => (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (-2284973878106348682666991200 : Int)) (fun _ => (-2331456556664915833485855600 : Int))) (fun b => Bool.casesOn b (fun _ => (-1776198664111691868642020700 : Int)) (fun b => Bool.casesOn b (-1822681342670259019460885100 : Int) 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (-3225504648124581774584580675 : Int)) (fun _ => (-3271987326683148925403445075 : Int))) (fun _ => (fun _ => 0))) (fun _ => (fun _ => (fun _ => 0))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 1801605214544668618759553880) (fun _ => 283357257219253002979393200)) (fun b => Bool.casesOn b (fun _ => 1564730635883982766599025080) (fun b => Bool.casesOn b 46482678558567150818864400 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (-2048099299445662830506462400 : Int)) (fun _ => (-1539324085451006016481491900 : Int))) (fun b => Bool.casesOn b (fun _ => (-2284973878106348682666991200 : Int)) (fun b => Bool.casesOn b (-1776198664111691868642020700 : Int) 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (-2284973878106348682666991200 : Int)) (fun _ => (-1776198664111691868642020700 : Int))) (fun b => Bool.casesOn b (fun _ => (-2331456556664915833485855600 : Int)) (fun b => Bool.casesOn b (-1822681342670259019460885100 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (-3225504648124581774584580675 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun _ => (-3271987326683148925403445075 : Int)) (fun _ => 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2439728532980623999127613600 : Int) 0) (fun b => Bool.casesOn b (-1419974047128387558659342400 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1419974047128387558659342400 : Int) 0) (fun b => Bool.casesOn b (-400219561276151118191071200 : Int) 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-400219561276151118191071200 : Int) 0) (fun b => Bool.casesOn b (-200109780638075559095535600 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-200109780638075559095535600 : Int) 0) (fun _ => 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0)))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 566714514438506005958786400) (fun _ => 329839935777820153798257600)) (fun b => Bool.casesOn b (fun _ => 329839935777820153798257600) (fun b => Bool.casesOn b 92965357117134301637728800 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 329839935777820153798257600) (fun _ => 283357257219253002979393200)) (fun b => Bool.casesOn b (fun _ => 92965357117134301637728800) (fun b => Bool.casesOn b 46482678558567150818864400 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 329839935777820153798257600) (fun _ => 92965357117134301637728800)) (fun b => Bool.casesOn b (fun _ => 283357257219253002979393200) (fun b => Bool.casesOn b 46482678558567150818864400 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 92965357117134301637728800 0) (fun b => Bool.casesOn b 46482678558567150818864400 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 46482678558567150818864400 0) (fun _ => 0))))) (fun _ => (fun _ => (fun _ => (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (-993318736584820118468895900 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun _ => 26435749267416321999375300) (fun _ => 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 26435749267416321999375300) (fun _ => 0)) (fun b => Bool.casesOn b (fun _ => 226545529905491881094910900) (fun _ => 0))) (fun _ => (fun _ => (fun _ => 0))))) (fun _ => (fun _ => (fun _ => (fun _ => (fun _ => 0))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (-993318736584820118468895900 : Int)) (fun _ => 26435749267416321999375300)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 26435749267416321999375300) (fun _ => 226545529905491881094910900)) (fun _ => (fun _ => 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0))))) (fun _ => (fun _ => (fun _ => (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1950575039982033543856978200 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0))))) (fun _ => (fun _ => (fun _ => (fun _ => (fun _ => 0))))))))))
  let t2 : Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Int := (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-757911435474409111874160 : Int) 4118136503176067909592313440) (fun b => Bool.casesOn b 4118136503176067909592313440 399078079210209701017301040)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 4118136503176067909592313440 399078079210209701017301040) (fun b => Bool.casesOn b 399078079210209701017301040 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 374486469913150486554770640 (-1667781032008268250073737360 : Int)) (fun b => Bool.casesOn b (-1667781032008268250073737360 : Int) 2290343252140077937735130640)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 13376093072315845089589338240 2751985768704449690689230240) (fun b => Bool.casesOn b 2751985768704449690689230240 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 374486469913150486554770640 (-1667781032008268250073737360 : Int)) (fun b => Bool.casesOn b 13376093072315845089589338240 2751985768704449690689230240)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1667781032008268250073737360 : Int) 2290343252140077937735130640) (fun b => Bool.casesOn b 2751985768704449690689230240 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4492650539017367871690368160 : Int) 0) (fun b => Bool.casesOn b (-233653868767846061822720160 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-233653868767846061822720160 : Int) 0) (fun b => Bool.casesOn b 29026975243439029599867327840 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 374486469913150486554770640 13376093072315845089589338240) (fun b => Bool.casesOn b (-1667781032008268250073737360 : Int) 2751985768704449690689230240)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1667781032008268250073737360 : Int) 2751985768704449690689230240) (fun b => Bool.casesOn b 2290343252140077937735130640 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4492650539017367871690368160 : Int) (-233653868767846061822720160 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-233653868767846061822720160 : Int) 29026975243439029599867327840) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4492650539017367871690368160 : Int) (-233653868767846061822720160 : Int)) (fun b => Bool.casesOn b (-233653868767846061822720160 : Int) 29026975243439029599867327840)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 3399006419982265289464837440 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3797519385127020825015591120 : Int) (-1623188586254058422568103680 : Int)) (fun b => Bool.casesOn b (-1623188586254058422568103680 : Int) 551142212618903979879383760)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2967281829195942026306603520 : Int) 3126025388965720639780483920) (fun b => Bool.casesOn b 3126025388965720639780483920 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1230198250177019135641342896 : Int) (-400483730405770143781221846 : Int)) (fun b => Bool.casesOn b (-400483730405770143781221846 : Int) 429230789365478848078899204)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 10871657282111390670726524704 5375497064522672674325765754) (fun b => Bool.casesOn b 5375497064522672674325765754 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4508096991515276923439423280 : Int) 650416209885786040851206520) (fun b => Bool.casesOn b (-2032893806541138898933155840 : Int) 3125619394859924065357473960)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3940928455992761209628555280 : Int) 1217584745408301754662074520) (fun b => Bool.casesOn b 11035090949960053740788912160 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2875569873325874935861632696 : Int) 0) (fun b => Bool.casesOn b (-1744982967453450321942731646 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1281634518094695466292364696 : Int) 0) (fun b => Bool.casesOn b 22594619765405073325438216354 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4508096991515276923439423280 : Int) (-2032893806541138898933155840 : Int)) (fun b => Bool.casesOn b 650416209885786040851206520 3125619394859924065357473960)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3940928455992761209628555280 : Int) 11035090949960053740788912160) (fun b => Bool.casesOn b 1217584745408301754662074520 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2875569873325874935861632696 : Int) (-1744982967453450321942731646 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1281634518094695466292364696 : Int) 22594619765405073325438216354) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2481547725277213644542687040 : Int) 11559677663915001604078322760) (fun b => Bool.casesOn b 11559677663915001604078322760 25600903053107216852699332560)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1783814623848411358761354096 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3797519385127020825015591120 : Int) (-1623188586254058422568103680 : Int)) (fun b => Bool.casesOn b (-2967281829195942026306603520 : Int) 3126025388965720639780483920)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1623188586254058422568103680 : Int) 551142212618903979879383760) (fun b => Bool.casesOn b 3126025388965720639780483920 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4508096991515276923439423280 : Int) 650416209885786040851206520) (fun b => Bool.casesOn b (-3940928455992761209628555280 : Int) 1217584745408301754662074520)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2032893806541138898933155840 : Int) 3125619394859924065357473960) (fun b => Bool.casesOn b 11035090949960053740788912160 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1230198250177019135641342896 : Int) (-400483730405770143781221846 : Int)) (fun b => Bool.casesOn b 10871657282111390670726524704 5375497064522672674325765754)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-400483730405770143781221846 : Int) 429230789365478848078899204) (fun b => Bool.casesOn b 5375497064522672674325765754 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2875569873325874935861632696 : Int) 0) (fun b => Bool.casesOn b (-1281634518094695466292364696 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1744982967453450321942731646 : Int) 0) (fun b => Bool.casesOn b 22594619765405073325438216354 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4508096991515276923439423280 : Int) (-2032893806541138898933155840 : Int)) (fun b => Bool.casesOn b (-3940928455992761209628555280 : Int) 11035090949960053740788912160)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 650416209885786040851206520 3125619394859924065357473960) (fun b => Bool.casesOn b 1217584745408301754662074520 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2481547725277213644542687040 : Int) 11559677663915001604078322760) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 11559677663915001604078322760 25600903053107216852699332560) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2875569873325874935861632696 : Int) (-1744982967453450321942731646 : Int)) (fun b => Bool.casesOn b (-1281634518094695466292364696 : Int) 22594619765405073325438216354)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1783814623848411358761354096 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 6258781835785306803453660000 0) (fun b => Bool.casesOn b (-1440627192195356095078372560 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1440627192195356095078372560 : Int) 0) (fun b => Bool.casesOn b (-9140036220176018993610405120 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2910175881942978256284156816 : Int) 0) (fun b => Bool.casesOn b (-4791237421979444440119335766 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-9582818090214977399057789376 : Int) 0) (fun b => Bool.casesOn b (-1219028473602776330992488326 : Int) 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2910175881942978256284156816 : Int) 0) (fun b => Bool.casesOn b (-9582818090214977399057789376 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4791237421979444440119335766 : Int) 0) (fun b => Bool.casesOn b (-1219028473602776330992488326 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-11698349799467025913338644832 : Int) 0) (fun b => Bool.casesOn b (-12552644519794828341415423782 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-12552644519794828341415423782 : Int) 0) (fun b => Bool.casesOn b 7082763073174703734308757268 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 946739327556257784506486880 0) (fun b => Bool.casesOn b (-2698623357784260254415283320 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2698623357784260254415283320 : Int) 0) (fun b => Bool.casesOn b (-6343986043124778293337053520 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4168172047531882415621067576 : Int) 0) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 3458083243484930553116042224 0) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4168172047531882415621067576 : Int) 0) (fun b => Bool.casesOn b 3458083243484930553116042224 0)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-8902299622415785213065293232 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3797519385127020825015591120 : Int) (-2967281829195942026306603520 : Int)) (fun b => Bool.casesOn b (-1623188586254058422568103680 : Int) 3126025388965720639780483920)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1623188586254058422568103680 : Int) 3126025388965720639780483920) (fun b => Bool.casesOn b 551142212618903979879383760 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4508096991515276923439423280 : Int) (-3940928455992761209628555280 : Int)) (fun b => Bool.casesOn b 650416209885786040851206520 1217584745408301754662074520)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2032893806541138898933155840 : Int) 11035090949960053740788912160) (fun b => Bool.casesOn b 3125619394859924065357473960 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4508096991515276923439423280 : Int) (-3940928455992761209628555280 : Int)) (fun b => Bool.casesOn b (-2032893806541138898933155840 : Int) 11035090949960053740788912160)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 650416209885786040851206520 1217584745408301754662074520) (fun b => Bool.casesOn b 3125619394859924065357473960 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2481547725277213644542687040 : Int) 0) (fun b => Bool.casesOn b 11559677663915001604078322760 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 11559677663915001604078322760 0) (fun b => Bool.casesOn b 25600903053107216852699332560 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1230198250177019135641342896 : Int) 10871657282111390670726524704) (fun b => Bool.casesOn b (-400483730405770143781221846 : Int) 5375497064522672674325765754)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-400483730405770143781221846 : Int) 5375497064522672674325765754) (fun b => Bool.casesOn b 429230789365478848078899204 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2875569873325874935861632696 : Int) (-1281634518094695466292364696 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1744982967453450321942731646 : Int) 22594619765405073325438216354) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2875569873325874935861632696 : Int) (-1281634518094695466292364696 : Int)) (fun b => Bool.casesOn b (-1744982967453450321942731646 : Int) 22594619765405073325438216354)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1783814623848411358761354096 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 6258781835785306803453660000 (-1440627192195356095078372560 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1440627192195356095078372560 : Int) (-9140036220176018993610405120 : Int)) (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2910175881942978256284156816 : Int) (-4791237421979444440119335766 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-9582818090214977399057789376 : Int) (-1219028473602776330992488326 : Int)) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 946739327556257784506486880 (-2698623357784260254415283320 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2698623357784260254415283320 : Int) (-6343986043124778293337053520 : Int)) (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4168172047531882415621067576 : Int) 0) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 3458083243484930553116042224 0) (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2910175881942978256284156816 : Int) (-9582818090214977399057789376 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4791237421979444440119335766 : Int) (-1219028473602776330992488326 : Int)) (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-11698349799467025913338644832 : Int) (-12552644519794828341415423782 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-12552644519794828341415423782 : Int) 7082763073174703734308757268) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4168172047531882415621067576 : Int) 3458083243484930553116042224) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-8902299622415785213065293232 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 6258781835785306803453660000 (-1440627192195356095078372560 : Int)) (fun b => Bool.casesOn b (-1440627192195356095078372560 : Int) (-9140036220176018993610405120 : Int))) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 946739327556257784506486880 (-2698623357784260254415283320 : Int)) (fun b => Bool.casesOn b (-2698623357784260254415283320 : Int) (-6343986043124778293337053520 : Int))) (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2910175881942978256284156816 : Int) (-4791237421979444440119335766 : Int)) (fun b => Bool.casesOn b (-9582818090214977399057789376 : Int) (-1219028473602776330992488326 : Int))) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4168172047531882415621067576 : Int) 0) (fun b => Bool.casesOn b 3458083243484930553116042224 0)) (fun _ => (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2910175881942978256284156816 : Int) (-9582818090214977399057789376 : Int)) (fun b => Bool.casesOn b (-4791237421979444440119335766 : Int) (-1219028473602776330992488326 : Int))) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4168172047531882415621067576 : Int) 3458083243484930553116042224) (fun _ => 0)) (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-11698349799467025913338644832 : Int) (-12552644519794828341415423782 : Int)) (fun b => Bool.casesOn b (-12552644519794828341415423782 : Int) 7082763073174703734308757268)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-8902299622415785213065293232 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-7319185598941871997382840800 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4235967187959176692394482656 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4235967187959176692394482656 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2792038187404803150151595712 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4235967187959176692394482656 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2792038187404803150151595712 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2792038187404803150151595712 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2987398597278751370654179968 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2095294228928802362737195920 : Int) (-1396862819285868241824797280 : Int)) (fun b => Bool.casesOn b (-1396862819285868241824797280 : Int) (-698431409642934120912398640 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1396862819285868241824797280 : Int) (-698431409642934120912398640 : Int)) (fun b => Bool.casesOn b (-698431409642934120912398640 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1467826438447449783521778960 1231463831329784202637719960) (fun b => Bool.casesOn b 1231463831329784202637719960 995101224212118621753660960)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 2166257848090383904434177600 1929895240972718323550118600) (fun b => Bool.casesOn b 1929895240972718323550118600 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1467826438447449783521778960 1231463831329784202637719960) (fun b => Bool.casesOn b 2166257848090383904434177600 1929895240972718323550118600)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1231463831329784202637719960 995101224212118621753660960) (fun b => Bool.casesOn b 1929895240972718323550118600 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 3686330826721988519193387450 0) (fun b => Bool.casesOn b 3449968219604322938309328450 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 3449968219604322938309328450 0) (fun b => Bool.casesOn b 3213605612486657357425269450 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1467826438447449783521778960 2166257848090383904434177600) (fun b => Bool.casesOn b 1231463831329784202637719960 1929895240972718323550118600)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1231463831329784202637719960 1929895240972718323550118600) (fun b => Bool.casesOn b 995101224212118621753660960 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 3686330826721988519193387450 3449968219604322938309328450) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 3449968219604322938309328450 3213605612486657357425269450) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 3686330826721988519193387450 3449968219604322938309328450) (fun b => Bool.casesOn b 3449968219604322938309328450 3213605612486657357425269450)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 4560218935894813844277629550 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 4169924943527843243477894160 3696175786206471539156836560) (fun b => Bool.casesOn b 3696175786206471539156836560 3222426628885099834835778960)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1133429028877012011917572800 659679871555640307596515200) (fun b => Bool.casesOn b 659679871555640307596515200 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4003233241774191359375196000 : Int) (-4096198598891325661012924800 : Int)) (fun b => Bool.casesOn b (-4476982399095563063696253600 : Int) (-4569947756212697365333982400 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2985682813784877731325255000 : Int) (-3078648170902012032962983800 : Int)) (fun b => Bool.casesOn b (-3459431971106249435646312600 : Int) 0))) (fun _ => (fun _ => (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4003233241774191359375196000 : Int) (-4476982399095563063696253600 : Int)) (fun b => Bool.casesOn b (-4096198598891325661012924800 : Int) (-4569947756212697365333982400 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2985682813784877731325255000 : Int) (-3459431971106249435646312600 : Int)) (fun b => Bool.casesOn b (-3078648170902012032962983800 : Int) 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-6358043939132029247531432550 : Int) (-6451009296249163549169161350 : Int)) (fun b => Bool.casesOn b (-6451009296249163549169161350 : Int) (-6543974653366297850806890150 : Int))) (fun _ => (fun _ => 0))) (fun _ => (fun _ => (fun _ => 0))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 4169924943527843243477894160 3696175786206471539156836560) (fun b => Bool.casesOn b 1133429028877012011917572800 659679871555640307596515200)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 3696175786206471539156836560 3222426628885099834835778960) (fun b => Bool.casesOn b 659679871555640307596515200 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4003233241774191359375196000 : Int) (-4096198598891325661012924800 : Int)) (fun b => Bool.casesOn b (-2985682813784877731325255000 : Int) (-3078648170902012032962983800 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4476982399095563063696253600 : Int) (-4569947756212697365333982400 : Int)) (fun b => Bool.casesOn b (-3459431971106249435646312600 : Int) 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4003233241774191359375196000 : Int) (-4476982399095563063696253600 : Int)) (fun b => Bool.casesOn b (-2985682813784877731325255000 : Int) (-3459431971106249435646312600 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4096198598891325661012924800 : Int) (-4569947756212697365333982400 : Int)) (fun b => Bool.casesOn b (-3078648170902012032962983800 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-6358043939132029247531432550 : Int) (-6451009296249163549169161350 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-6451009296249163549169161350 : Int) (-6543974653366297850806890150 : Int)) (fun _ => 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4426366006150264236065405400 : Int) 0) (fun b => Bool.casesOn b (-2386857034445791355128863000 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2386857034445791355128863000 : Int) 0) (fun b => Bool.casesOn b (-347348062741318474192320600 : Int) 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-347348062741318474192320600 : Int) 0) (fun b => Bool.casesOn b 52871498534832643998750600 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 52871498534832643998750600 0) (fun b => Bool.casesOn b 453091059810983762189821800 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0)))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 4169924943527843243477894160 1133429028877012011917572800) (fun b => Bool.casesOn b 3696175786206471539156836560 659679871555640307596515200)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 3696175786206471539156836560 659679871555640307596515200) (fun b => Bool.casesOn b 3222426628885099834835778960 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4003233241774191359375196000 : Int) (-2985682813784877731325255000 : Int)) (fun b => Bool.casesOn b (-4096198598891325661012924800 : Int) (-3078648170902012032962983800 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4476982399095563063696253600 : Int) (-3459431971106249435646312600 : Int)) (fun b => Bool.casesOn b (-4569947756212697365333982400 : Int) 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4003233241774191359375196000 : Int) (-2985682813784877731325255000 : Int)) (fun b => Bool.casesOn b (-4476982399095563063696253600 : Int) (-3459431971106249435646312600 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4096198598891325661012924800 : Int) (-3078648170902012032962983800 : Int)) (fun b => Bool.casesOn b (-4569947756212697365333982400 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-6358043939132029247531432550 : Int) 0) (fun b => Bool.casesOn b (-6451009296249163549169161350 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-6451009296249163549169161350 : Int) 0) (fun b => Bool.casesOn b (-6543974653366297850806890150 : Int) 0))))) (fun _ => (fun _ => (fun _ => (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4426366006150264236065405400 : Int) (-2386857034445791355128863000 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2386857034445791355128863000 : Int) (-347348062741318474192320600 : Int)) (fun _ => 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-347348062741318474192320600 : Int) 52871498534832643998750600) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 52871498534832643998750600 453091059810983762189821800) (fun _ => 0))) (fun _ => (fun _ => (fun _ => 0))))) (fun _ => (fun _ => (fun _ => (fun _ => (fun _ => 0))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4426366006150264236065405400 : Int) (-2386857034445791355128863000 : Int)) (fun b => Bool.casesOn b (-2386857034445791355128863000 : Int) (-347348062741318474192320600 : Int))) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-347348062741318474192320600 : Int) 52871498534832643998750600) (fun b => Bool.casesOn b 52871498534832643998750600 453091059810983762189821800)) (fun _ => (fun _ => 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0))))) (fun _ => (fun _ => (fun _ => (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-5851725119946100631570934600 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0))))) (fun _ => (fun _ => (fun _ => (fun _ => (fun _ => 0))))))))))
  let t3 : Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Int := (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3031645741897636447496640 : Int) 8985245946178436792294168160) (fun b => Bool.casesOn b 8985245946178436792294168160 (-7429134523823694670820541840 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 8985245946178436792294168160 (-7429134523823694670820541840 : Int)) (fun b => Bool.casesOn b (-7429134523823694670820541840 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 8985245946178436792294168160 (-7429134523823694670820541840 : Int)) (fun b => Bool.casesOn b (-7429134523823694670820541840 : Int) 10270036176402499102670229360)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 53504372289263380358357352960 5036663799873207257733020160) (fun b => Bool.casesOn b 5036663799873207257733020160 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 8985245946178436792294168160 (-7429134523823694670820541840 : Int)) (fun b => Bool.casesOn b 53504372289263380358357352960 5036663799873207257733020160)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-7429134523823694670820541840 : Int) 10270036176402499102670229360) (fun b => Bool.casesOn b 5036663799873207257733020160 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-7429134523823694670820541840 : Int) 0) (fun b => Bool.casesOn b 5036663799873207257733020160 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 5036663799873207257733020160 0) (fun b => Bool.casesOn b 116107900973756118399469311360 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 8985245946178436792294168160 53504372289263380358357352960) (fun b => Bool.casesOn b (-7429134523823694670820541840 : Int) 5036663799873207257733020160)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-7429134523823694670820541840 : Int) 5036663799873207257733020160) (fun b => Bool.casesOn b 10270036176402499102670229360 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-7429134523823694670820541840 : Int) 5036663799873207257733020160) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 5036663799873207257733020160 116107900973756118399469311360) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-7429134523823694670820541840 : Int) 5036663799873207257733020160) (fun b => Bool.casesOn b 5036663799873207257733020160 116107900973756118399469311360)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 10270036176402499102670229360 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-13487852384309864837783969280 : Int) (-3008748984237686197255771296 : Int)) (fun b => Bool.casesOn b (-3008748984237686197255771296 : Int) 3436505578529352211510327518)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-13380338631512364115010247360 : Int) 2132335556855415947407777704) (fun b => Bool.casesOn b 2132335556855415947407777704 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3008748984237686197255771296 : Int) 3436505578529352211510327518) (fun b => Bool.casesOn b 3436505578529352211510327518 5847911303991250388514327162)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 8972127517119496777294390624 10206101711533469356049836518) (fun b => Bool.casesOn b 10206101711533469356049836518 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-13380338631512364115010247360 : Int) 2132335556855415947407777704) (fun b => Bool.casesOn b 8972127517119496777294390624 10206101711533469356049836518)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-11061836046905670184712196240 : Int) 1646456091180310772316455904) (fun b => Bool.casesOn b 23243029336753078202124988824 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 2132335556855415947407777704 0) (fun b => Bool.casesOn b 10206101711533469356049836518 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 23243029336753078202124988824 0) (fun b => Bool.casesOn b 74003748196404020861001034718 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-13380338631512364115010247360 : Int) 8972127517119496777294390624) (fun b => Bool.casesOn b 2132335556855415947407777704 10206101711533469356049836518)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-11061836046905670184712196240 : Int) 23243029336753078202124988824) (fun b => Bool.casesOn b 1646456091180310772316455904 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 2132335556855415947407777704 10206101711533469356049836518) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 23243029336753078202124988824 74003748196404020861001034718) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-11061836046905670184712196240 : Int) 23243029336753078202124988824) (fun b => Bool.casesOn b 23243029336753078202124988824 74003748196404020861001034718)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1646456091180310772316455904 0) (fun _ => 0)) (fun _ => (fun _ => 0))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-13487852384309864837783969280 : Int) (-3008748984237686197255771296 : Int)) (fun b => Bool.casesOn b (-13380338631512364115010247360 : Int) 2132335556855415947407777704)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3008748984237686197255771296 : Int) 3436505578529352211510327518) (fun b => Bool.casesOn b 2132335556855415947407777704 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-13380338631512364115010247360 : Int) 2132335556855415947407777704) (fun b => Bool.casesOn b (-11061836046905670184712196240 : Int) 1646456091180310772316455904)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 8972127517119496777294390624 10206101711533469356049836518) (fun b => Bool.casesOn b 23243029336753078202124988824 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3008748984237686197255771296 : Int) 3436505578529352211510327518) (fun b => Bool.casesOn b 8972127517119496777294390624 10206101711533469356049836518)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 3436505578529352211510327518 5847911303991250388514327162) (fun b => Bool.casesOn b 10206101711533469356049836518 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 2132335556855415947407777704 0) (fun b => Bool.casesOn b 23243029336753078202124988824 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 10206101711533469356049836518 0) (fun b => Bool.casesOn b 74003748196404020861001034718 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-13380338631512364115010247360 : Int) 8972127517119496777294390624) (fun b => Bool.casesOn b (-11061836046905670184712196240 : Int) 23243029336753078202124988824)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 2132335556855415947407777704 10206101711533469356049836518) (fun b => Bool.casesOn b 1646456091180310772316455904 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-11061836046905670184712196240 : Int) 23243029336753078202124988824) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 23243029336753078202124988824 74003748196404020861001034718) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 2132335556855415947407777704 10206101711533469356049836518) (fun b => Bool.casesOn b 23243029336753078202124988824 74003748196404020861001034718)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1646456091180310772316455904 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 20857413558626300093863108320 0) (fun b => Bool.casesOn b (-4657860529706054171580888816 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4657860529706054171580888816 : Int) 0) (fun b => Bool.casesOn b (-29030783217425696228974899552 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4657860529706054171580888816 : Int) 0) (fun b => Bool.casesOn b (-12718092154205818292934325122 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-28119600978621080925508085952 : Int) 0) (fun b => Bool.casesOn b (-24792630045859465586911055858 : Int) 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4657860529706054171580888816 : Int) 0) (fun b => Bool.casesOn b (-28119600978621080925508085952 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-12718092154205818292934325122 : Int) 0) (fun b => Bool.casesOn b (-24792630045859465586911055858 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-29030783217425696228974899552 : Int) 0) (fun b => Bool.casesOn b (-24792630045859465586911055858 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-24792630045859465586911055858 : Int) 0) (fun b => Bool.casesOn b 1077576839616811767003734236 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 4160336712866539592848119360 0) (fun b => Bool.casesOn b (-9192798347545380093765090696 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-9192798347545380093765090696 : Int) 0) (fun b => Bool.casesOn b (-21403582007344587572328314352 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-9192798347545380093765090696 : Int) 0) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2697455242637765060540752 : Int) 0) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-9192798347545380093765090696 : Int) 0) (fun b => Bool.casesOn b (-2697455242637765060540752 : Int) 0)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-21403582007344587572328314352 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-13487852384309864837783969280 : Int) (-13380338631512364115010247360 : Int)) (fun b => Bool.casesOn b (-3008748984237686197255771296 : Int) 2132335556855415947407777704)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3008748984237686197255771296 : Int) 2132335556855415947407777704) (fun b => Bool.casesOn b 3436505578529352211510327518 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-13380338631512364115010247360 : Int) (-11061836046905670184712196240 : Int)) (fun b => Bool.casesOn b 2132335556855415947407777704 1646456091180310772316455904)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 8972127517119496777294390624 23243029336753078202124988824) (fun b => Bool.casesOn b 10206101711533469356049836518 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-13380338631512364115010247360 : Int) (-11061836046905670184712196240 : Int)) (fun b => Bool.casesOn b 8972127517119496777294390624 23243029336753078202124988824)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 2132335556855415947407777704 1646456091180310772316455904) (fun b => Bool.casesOn b 10206101711533469356049836518 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-11061836046905670184712196240 : Int) 0) (fun b => Bool.casesOn b 23243029336753078202124988824 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 23243029336753078202124988824 0) (fun b => Bool.casesOn b 74003748196404020861001034718 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3008748984237686197255771296 : Int) 8972127517119496777294390624) (fun b => Bool.casesOn b 3436505578529352211510327518 10206101711533469356049836518)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 3436505578529352211510327518 10206101711533469356049836518) (fun b => Bool.casesOn b 5847911303991250388514327162 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 2132335556855415947407777704 23243029336753078202124988824) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 10206101711533469356049836518 74003748196404020861001034718) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 2132335556855415947407777704 23243029336753078202124988824) (fun b => Bool.casesOn b 10206101711533469356049836518 74003748196404020861001034718)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1646456091180310772316455904 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 20857413558626300093863108320 (-4657860529706054171580888816 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4657860529706054171580888816 : Int) (-29030783217425696228974899552 : Int)) (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4657860529706054171580888816 : Int) (-12718092154205818292934325122 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-28119600978621080925508085952 : Int) (-24792630045859465586911055858 : Int)) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 4160336712866539592848119360 (-9192798347545380093765090696 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-9192798347545380093765090696 : Int) (-21403582007344587572328314352 : Int)) (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-9192798347545380093765090696 : Int) 0) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2697455242637765060540752 : Int) 0) (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4657860529706054171580888816 : Int) (-28119600978621080925508085952 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-12718092154205818292934325122 : Int) (-24792630045859465586911055858 : Int)) (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-29030783217425696228974899552 : Int) (-24792630045859465586911055858 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-24792630045859465586911055858 : Int) 1077576839616811767003734236) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-9192798347545380093765090696 : Int) (-2697455242637765060540752 : Int)) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-21403582007344587572328314352 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 20857413558626300093863108320 (-4657860529706054171580888816 : Int)) (fun b => Bool.casesOn b (-4657860529706054171580888816 : Int) (-29030783217425696228974899552 : Int))) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 4160336712866539592848119360 (-9192798347545380093765090696 : Int)) (fun b => Bool.casesOn b (-9192798347545380093765090696 : Int) (-21403582007344587572328314352 : Int))) (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4657860529706054171580888816 : Int) (-12718092154205818292934325122 : Int)) (fun b => Bool.casesOn b (-28119600978621080925508085952 : Int) (-24792630045859465586911055858 : Int))) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-9192798347545380093765090696 : Int) 0) (fun b => Bool.casesOn b (-2697455242637765060540752 : Int) 0)) (fun _ => (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4657860529706054171580888816 : Int) (-28119600978621080925508085952 : Int)) (fun b => Bool.casesOn b (-12718092154205818292934325122 : Int) (-24792630045859465586911055858 : Int))) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-9192798347545380093765090696 : Int) (-2697455242637765060540752 : Int)) (fun _ => 0)) (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-29030783217425696228974899552 : Int) (-24792630045859465586911055858 : Int)) (fun b => Bool.casesOn b (-24792630045859465586911055858 : Int) 1077576839616811767003734236)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-21403582007344587572328314352 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-20598283617392664705579057000 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-9357029319592077876844529256 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-9357029319592077876844529256 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3033643253076456336346415112 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-9357029319592077876844529256 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3033643253076456336346415112 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3033643253076456336346415112 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1628125417845800084084714568 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-13487852384309864837783969280 : Int) (-13380338631512364115010247360 : Int)) (fun b => Bool.casesOn b (-13380338631512364115010247360 : Int) (-11061836046905670184712196240 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-13380338631512364115010247360 : Int) (-11061836046905670184712196240 : Int)) (fun b => Bool.casesOn b (-11061836046905670184712196240 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3008748984237686197255771296 : Int) 2132335556855415947407777704) (fun b => Bool.casesOn b 2132335556855415947407777704 1646456091180310772316455904)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 8972127517119496777294390624 23243029336753078202124988824) (fun b => Bool.casesOn b 23243029336753078202124988824 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3008748984237686197255771296 : Int) 2132335556855415947407777704) (fun b => Bool.casesOn b 8972127517119496777294390624 23243029336753078202124988824)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 2132335556855415947407777704 1646456091180310772316455904) (fun b => Bool.casesOn b 23243029336753078202124988824 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 3436505578529352211510327518 0) (fun b => Bool.casesOn b 10206101711533469356049836518 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 10206101711533469356049836518 0) (fun b => Bool.casesOn b 74003748196404020861001034718 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3008748984237686197255771296 : Int) 8972127517119496777294390624) (fun b => Bool.casesOn b 2132335556855415947407777704 23243029336753078202124988824)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 2132335556855415947407777704 23243029336753078202124988824) (fun b => Bool.casesOn b 1646456091180310772316455904 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 3436505578529352211510327518 10206101711533469356049836518) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 10206101711533469356049836518 74003748196404020861001034718) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 3436505578529352211510327518 10206101711533469356049836518) (fun b => Bool.casesOn b 10206101711533469356049836518 74003748196404020861001034718)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 5847911303991250388514327162 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 20857413558626300093863108320 (-4657860529706054171580888816 : Int)) (fun b => Bool.casesOn b (-4657860529706054171580888816 : Int) (-12718092154205818292934325122 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 4160336712866539592848119360 (-9192798347545380093765090696 : Int)) (fun b => Bool.casesOn b (-9192798347545380093765090696 : Int) 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4657860529706054171580888816 : Int) (-29030783217425696228974899552 : Int)) (fun b => Bool.casesOn b (-28119600978621080925508085952 : Int) (-24792630045859465586911055858 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-9192798347545380093765090696 : Int) (-21403582007344587572328314352 : Int)) (fun b => Bool.casesOn b (-2697455242637765060540752 : Int) 0))) (fun _ => (fun _ => (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4657860529706054171580888816 : Int) (-28119600978621080925508085952 : Int)) (fun b => Bool.casesOn b (-29030783217425696228974899552 : Int) (-24792630045859465586911055858 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-9192798347545380093765090696 : Int) (-2697455242637765060540752 : Int)) (fun b => Bool.casesOn b (-21403582007344587572328314352 : Int) 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-12718092154205818292934325122 : Int) (-24792630045859465586911055858 : Int)) (fun b => Bool.casesOn b (-24792630045859465586911055858 : Int) 1077576839616811767003734236)) (fun _ => (fun _ => 0))) (fun _ => (fun _ => (fun _ => 0))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 20857413558626300093863108320 (-4657860529706054171580888816 : Int)) (fun b => Bool.casesOn b 4160336712866539592848119360 (-9192798347545380093765090696 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4657860529706054171580888816 : Int) (-12718092154205818292934325122 : Int)) (fun b => Bool.casesOn b (-9192798347545380093765090696 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4657860529706054171580888816 : Int) (-29030783217425696228974899552 : Int)) (fun b => Bool.casesOn b (-9192798347545380093765090696 : Int) (-21403582007344587572328314352 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-28119600978621080925508085952 : Int) (-24792630045859465586911055858 : Int)) (fun b => Bool.casesOn b (-2697455242637765060540752 : Int) 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4657860529706054171580888816 : Int) (-28119600978621080925508085952 : Int)) (fun b => Bool.casesOn b (-9192798347545380093765090696 : Int) (-2697455242637765060540752 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-29030783217425696228974899552 : Int) (-24792630045859465586911055858 : Int)) (fun b => Bool.casesOn b (-21403582007344587572328314352 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-12718092154205818292934325122 : Int) (-24792630045859465586911055858 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-24792630045859465586911055858 : Int) 1077576839616811767003734236) (fun _ => 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-20598283617392664705579057000 : Int) 0) (fun b => Bool.casesOn b (-9357029319592077876844529256 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-9357029319592077876844529256 : Int) 0) (fun b => Bool.casesOn b (-3033643253076456336346415112 : Int) 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-9357029319592077876844529256 : Int) 0) (fun b => Bool.casesOn b (-3033643253076456336346415112 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3033643253076456336346415112 : Int) 0) (fun b => Bool.casesOn b (-1628125417845800084084714568 : Int) 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0)))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 20857413558626300093863108320 4160336712866539592848119360) (fun b => Bool.casesOn b (-4657860529706054171580888816 : Int) (-9192798347545380093765090696 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4657860529706054171580888816 : Int) (-9192798347545380093765090696 : Int)) (fun b => Bool.casesOn b (-12718092154205818292934325122 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4657860529706054171580888816 : Int) (-9192798347545380093765090696 : Int)) (fun b => Bool.casesOn b (-29030783217425696228974899552 : Int) (-21403582007344587572328314352 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-28119600978621080925508085952 : Int) (-2697455242637765060540752 : Int)) (fun b => Bool.casesOn b (-24792630045859465586911055858 : Int) 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4657860529706054171580888816 : Int) (-9192798347545380093765090696 : Int)) (fun b => Bool.casesOn b (-28119600978621080925508085952 : Int) (-2697455242637765060540752 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-29030783217425696228974899552 : Int) (-21403582007344587572328314352 : Int)) (fun b => Bool.casesOn b (-24792630045859465586911055858 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-12718092154205818292934325122 : Int) 0) (fun b => Bool.casesOn b (-24792630045859465586911055858 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-24792630045859465586911055858 : Int) 0) (fun b => Bool.casesOn b 1077576839616811767003734236 0))))) (fun _ => (fun _ => (fun _ => (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-20598283617392664705579057000 : Int) (-9357029319592077876844529256 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-9357029319592077876844529256 : Int) (-3033643253076456336346415112 : Int)) (fun _ => 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-9357029319592077876844529256 : Int) (-3033643253076456336346415112 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3033643253076456336346415112 : Int) (-1628125417845800084084714568 : Int)) (fun _ => 0))) (fun _ => (fun _ => (fun _ => 0))))) (fun _ => (fun _ => (fun _ => (fun _ => (fun _ => 0))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-20598283617392664705579057000 : Int) (-9357029319592077876844529256 : Int)) (fun b => Bool.casesOn b (-9357029319592077876844529256 : Int) (-3033643253076456336346415112 : Int))) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-9357029319592077876844529256 : Int) (-3033643253076456336346415112 : Int)) (fun b => Bool.casesOn b (-3033643253076456336346415112 : Int) (-1628125417845800084084714568 : Int))) (fun _ => (fun _ => 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0))))) (fun _ => (fun _ => (fun _ => (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-23406900479784402526283738400 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0))))) (fun _ => (fun _ => (fun _ => (fun _ => (fun _ => 0))))))))))
  have h0 : ∀ e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool,
      (!(e01 && e12 && e02) && !(e01 && e13 && e03) && !(e01 && e14 && e04) &&
       !(e02 && e23 && e03) && !(e02 && e24 && e04) && !(e03 && e34 && e04) &&
       !(e12 && e23 && e13) && !(e12 && e24 && e14) && !(e13 && e34 && e14) &&
       !(e23 && e34 && e24)) = true →
      phiBits e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 = t0 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 := by decide +kernel
  have h0' : ∀ e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool,
      (!(e01 && e12 && e02) && !(e01 && e13 && e03) && !(e01 && e14 && e04) &&
       !(e02 && e23 && e03) && !(e02 && e24 && e04) && !(e03 && e34 && e04) &&
       !(e12 && e23 && e13) && !(e12 && e24 && e14) && !(e13 && e34 && e14) &&
       !(e23 && e34 && e24)) = true →
      phi e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 = t0 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 :=
    fun e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 h => (hphi e01 e02 e03 e04 e12 e13 e14 e23 e24 e34).trans (h0 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 h)
  have h1 : ∀ e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool,
      (!(e01 && e12 && e02) && !(e01 && e13 && e03) && !(e01 && e14 && e04) &&
       !(e02 && e23 && e03) && !(e02 && e24 && e04) && !(e03 && e34 && e04) &&
       !(e12 && e23 && e13) && !(e12 && e24 && e14) && !(e13 && e34 && e14) &&
       !(e23 && e34 && e24)) = true →
      t0 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 + t0 e01 e02 e04 e03 e12 e14 e13 e24 e23 e34 = t1 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 := by decide +kernel
  have h2 : ∀ e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool,
      (!(e01 && e12 && e02) && !(e01 && e13 && e03) && !(e01 && e14 && e04) &&
       !(e02 && e23 && e03) && !(e02 && e24 && e04) && !(e03 && e34 && e04) &&
       !(e12 && e23 && e13) && !(e12 && e24 && e14) && !(e13 && e34 && e14) &&
       !(e23 && e34 && e24)) = true →
      t1 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 + t1 e01 e03 e02 e04 e13 e12 e14 e23 e34 e24 + t1 e01 e04 e03 e02 e14 e13 e12 e34 e24 e23 = t2 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 := by decide +kernel
  have h3 : ∀ e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool,
      (!(e01 && e12 && e02) && !(e01 && e13 && e03) && !(e01 && e14 && e04) &&
       !(e02 && e23 && e03) && !(e02 && e24 && e04) && !(e03 && e34 && e04) &&
       !(e12 && e23 && e13) && !(e12 && e24 && e14) && !(e13 && e34 && e14) &&
       !(e23 && e34 && e24)) = true →
      t2 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 + t2 e02 e01 e03 e04 e12 e23 e24 e13 e14 e34 + t2 e03 e02 e01 e04 e23 e13 e34 e12 e24 e14 + t2 e04 e02 e03 e01 e24 e34 e14 e23 e12 e13 = t3 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 := by decide +kernel
  have h4 : ∀ e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool,
      (!(e01 && e12 && e02) && !(e01 && e13 && e03) && !(e01 && e14 && e04) &&
       !(e02 && e23 && e03) && !(e02 && e24 && e04) && !(e03 && e34 && e04) &&
       !(e12 && e23 && e13) && !(e12 && e24 && e14) && !(e13 && e34 && e14) &&
       !(e23 && e34 && e24)) = true →
      t3 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 + t3 e01 e12 e13 e14 e02 e03 e04 e23 e24 e34 + t3 e12 e02 e23 e24 e01 e13 e14 e03 e04 e34 + t3 e13 e23 e03 e34 e12 e01 e14 e02 e24 e04 + t3 e14 e24 e34 e04 e12 e13 e01 e23 e02 e03 < 0 := by decide +kernel
  exact s5_chain_unsat H hTF hNe phi t0 t1 t2 t3 h0' h1 h2 h3 h4 hnonneg
private lemma boxB1_unsat {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj]
    (hTF : H.CliqueFree 3)
    (hNe : Nonempty W)
    (phi : Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→ℤ)
    (hphi : ∀ e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool,
      phi e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 =
        let r8 : Nat → Int := fun m => if m == 0 then -1 else 1
        let canon4B : Bool → Bool → Bool → Bool → Bool → Bool → Nat := (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 0 1) (fun b => Bool.casesOn b 1 3)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1 3) (fun b => Bool.casesOn b 3 7))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 8 9) (fun b => Bool.casesOn b 9 11)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 12 13) (fun b => Bool.casesOn b 13 15)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 8 9) (fun b => Bool.casesOn b 12 13)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 9 11) (fun b => Bool.casesOn b 13 15))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 24 25) (fun b => Bool.casesOn b 26 27)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 26 27) (fun b => Bool.casesOn b 30 31))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 8 12) (fun b => Bool.casesOn b 9 13)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 9 13) (fun b => Bool.casesOn b 11 15))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 24 26) (fun b => Bool.casesOn b 25 27)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 26 30) (fun b => Bool.casesOn b 27 31)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 24 26) (fun b => Bool.casesOn b 26 30)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 25 27) (fun b => Bool.casesOn b 27 31))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 56 57) (fun b => Bool.casesOn b 57 59)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 57 59) (fun b => Bool.casesOn b 59 63))))))
        let c0 : Int :=
          if e01 == false && e02 == false && e12 == false then
            let mu := (if e03 then 1 else 0) + (if e13 then 2 else 0) + (if e23 then 4 else 0)
            let mv := (if e04 then 1 else 0) + (if e14 then 2 else 0) + (if e24 then 4 else 0)
            let rp := r8 mu * r8 mv
            (-166149040887021219080312259000) + (0) * rp + (if e34 then (1023518279084824592218098950000) + (847699188199087852450572750000) * rp else 0)
          else 0
        let c1 : Int :=
          if e01 == false && e02 == false && e12 == true then
            let mu := (if e03 then 1 else 0) + (if e13 then 2 else 0) + (if e23 then 4 else 0)
            let mv := (if e04 then 1 else 0) + (if e14 then 2 else 0) + (if e24 then 4 else 0)
            let rp := r8 mu * r8 mv
            (-485848473142609178542345860000) + (647797964190145571389794480000) * rp + (if e34 then (3010101206936876421724578350400) + (2699158184125606547457477000000) * rp else 0)
          else 0
        let c2 : Int :=
          if e01 == false && e02 == true && e12 == true then
            let mu := (if e03 then 1 else 0) + (if e13 then 2 else 0) + (if e23 then 4 else 0)
            let mv := (if e04 then 1 else 0) + (if e14 then 2 else 0) + (if e24 then 4 else 0)
            let rp := r8 mu * r8 mv
            (-432681780796932195481217265000) + (0) * rp + (if e34 then (2665424424410428868610673250000) + (2207560106106796915720496250000) * rp else 0)
          else 0
        let c4 := canon4B e01 e02 e03 e12 e13 e23
        let e04i : Int := if e04 then (1 : Int) else 0
        let r0 : Int := if c4 == 8 then (1595689748722855133935587000000) * e04i + (-300787517634258192746858149500) else 0
        let r1 : Int := if c4 == 0 then (-877558818484187350404894000000) * e04i + (166034128457208246696605944800) else 0
        let r2 : Int := if c4 == 1 then (-431342470102397172232914000000) * e04i + (81609995343373544986467328800) else 0
        let r3 : Int := if c4 == 3 then (-1742373006824413473729219000000) * e04i + (329656972891179029229568234800) else 0
        let r4 : Int := if c4 == 9 then (-2491343298370371877938946440000) * e04i + (471362152051674359306048666448) else 0
        let r5 : Int := if c4 == 11 then (-3487030593640292524565600437500) * e04i + (659746188316743345647811602775) else 0
        let r6 : Int := if c4 == 13 then (-1942472561711127088672779750000) * e04i + (367515808675745245176889928700) else 0
        let r7 : Int := if c4 == 24 then (-1320893031282427326734010000000) * e04i + (249912961518635250218074692000) else 0
        let r8 : Int := if c4 == 26 then (-213858871731440614804554000000) * e04i + (40462098531588564321021616800) else 0
        let r9 : Int := if c4 == 56 then (-1054525099559727893442345000000) * e04i + (199516148836700517439291674000) else 0
        c0 + c1 + c2 + r0 + r1 + r2 + r3 + r4 + r5 + r6 + r7 + r8 + r9)
    (hnonneg : 0 ≤ ∑ v : Fin 5 → W, ((phi (decide (H.Adj (v 0) (v 1))) (decide (H.Adj (v 0) (v 2))) (decide (H.Adj (v 0) (v 3))) (decide (H.Adj (v 0) (v 4))) (decide (H.Adj (v 1) (v 2))) (decide (H.Adj (v 1) (v 3))) (decide (H.Adj (v 1) (v 4))) (decide (H.Adj (v 2) (v 3))) (decide (H.Adj (v 2) (v 4))) (decide (H.Adj (v 3) (v 4))) : ℤ) : ℚ)) :
    False := by
  let r8 : Nat → Int := fun m => if m == 0 then -1 else 1
  let canon4B : Bool → Bool → Bool → Bool → Bool → Bool → Nat := (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 0 1) (fun b => Bool.casesOn b 1 3)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1 3) (fun b => Bool.casesOn b 3 7))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 8 9) (fun b => Bool.casesOn b 9 11)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 12 13) (fun b => Bool.casesOn b 13 15)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 8 9) (fun b => Bool.casesOn b 12 13)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 9 11) (fun b => Bool.casesOn b 13 15))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 24 25) (fun b => Bool.casesOn b 26 27)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 26 27) (fun b => Bool.casesOn b 30 31))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 8 12) (fun b => Bool.casesOn b 9 13)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 9 13) (fun b => Bool.casesOn b 11 15))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 24 26) (fun b => Bool.casesOn b 25 27)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 26 30) (fun b => Bool.casesOn b 27 31)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 24 26) (fun b => Bool.casesOn b 26 30)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 25 27) (fun b => Bool.casesOn b 27 31))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 56 57) (fun b => Bool.casesOn b 57 59)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 57 59) (fun b => Bool.casesOn b 59 63))))))
  let phiBits (e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool) : Int :=
    let c0 : Int :=
      if e01 == false && e02 == false && e12 == false then
        let mu := (if e03 then 1 else 0) + (if e13 then 2 else 0) + (if e23 then 4 else 0)
        let mv := (if e04 then 1 else 0) + (if e14 then 2 else 0) + (if e24 then 4 else 0)
        let rp := r8 mu * r8 mv
        (-166149040887021219080312259000) + (0) * rp + (if e34 then (1023518279084824592218098950000) + (847699188199087852450572750000) * rp else 0)
      else 0
    let c1 : Int :=
      if e01 == false && e02 == false && e12 == true then
        let mu := (if e03 then 1 else 0) + (if e13 then 2 else 0) + (if e23 then 4 else 0)
        let mv := (if e04 then 1 else 0) + (if e14 then 2 else 0) + (if e24 then 4 else 0)
        let rp := r8 mu * r8 mv
        (-485848473142609178542345860000) + (647797964190145571389794480000) * rp + (if e34 then (3010101206936876421724578350400) + (2699158184125606547457477000000) * rp else 0)
      else 0
    let c2 : Int :=
      if e01 == false && e02 == true && e12 == true then
        let mu := (if e03 then 1 else 0) + (if e13 then 2 else 0) + (if e23 then 4 else 0)
        let mv := (if e04 then 1 else 0) + (if e14 then 2 else 0) + (if e24 then 4 else 0)
        let rp := r8 mu * r8 mv
        (-432681780796932195481217265000) + (0) * rp + (if e34 then (2665424424410428868610673250000) + (2207560106106796915720496250000) * rp else 0)
      else 0
    let c4 := canon4B e01 e02 e03 e12 e13 e23
    let e04i : Int := if e04 then (1 : Int) else 0
    let r0 : Int := if c4 == 8 then (1595689748722855133935587000000) * e04i + (-300787517634258192746858149500) else 0
    let r1 : Int := if c4 == 0 then (-877558818484187350404894000000) * e04i + (166034128457208246696605944800) else 0
    let r2 : Int := if c4 == 1 then (-431342470102397172232914000000) * e04i + (81609995343373544986467328800) else 0
    let r3 : Int := if c4 == 3 then (-1742373006824413473729219000000) * e04i + (329656972891179029229568234800) else 0
    let r4 : Int := if c4 == 9 then (-2491343298370371877938946440000) * e04i + (471362152051674359306048666448) else 0
    let r5 : Int := if c4 == 11 then (-3487030593640292524565600437500) * e04i + (659746188316743345647811602775) else 0
    let r6 : Int := if c4 == 13 then (-1942472561711127088672779750000) * e04i + (367515808675745245176889928700) else 0
    let r7 : Int := if c4 == 24 then (-1320893031282427326734010000000) * e04i + (249912961518635250218074692000) else 0
    let r8 : Int := if c4 == 26 then (-213858871731440614804554000000) * e04i + (40462098531588564321021616800) else 0
    let r9 : Int := if c4 == 56 then (-1054525099559727893442345000000) * e04i + (199516148836700517439291674000) else 0
    c0 + c1 + c2 + r0 + r1 + r2 + r3 + r4 + r5 + r6 + r7 + r8 + r9
  let t0 : Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Int := (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-114912429812972383706314200 : Int) 1871102554854099472284965385800) (fun b => Bool.casesOn b (-114912429812972383706314200 : Int) 175704178455923767383819885800)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-84539045543647674093844930200 : Int) 91280045342089065673681269800) (fun b => Bool.casesOn b (-84539045543647674093844930200 : Int) 0))) (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (-114912429812972383706314200 : Int) 175704178455923767383819885800)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-84539045543647674093844930200 : Int) 1786678421740264770574826769800) (fun b => Bool.casesOn b (-84539045543647674093844930200 : Int) 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-84539045543647674093844930200 : Int) 91280045342089065673681269800) (fun b => Bool.casesOn b (-84539045543647674093844930200 : Int) 1786678421740264770574826769800)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 163507932004157810149255975800 339327022889894549916782175800) (fun b => Bool.casesOn b 163507932004157810149255975800 0))) (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (-84539045543647674093844930200 : Int) 0)) (fun _ => (fun b => Bool.casesOn b 163507932004157810149255975800 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 243559486390909937833915948800 5952818877453392907015971299200) (fun b => Bool.casesOn b (-1052036441989381204945673011200 : Int) (-741093419178111330678571660800 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-803989464441575720702572105200 : Int) (-493046441630305846435470754800 : Int)) (fun b => Bool.casesOn b 491606463938715422077016854800 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1052036441989381204945673011200 : Int) (-741093419178111330678571660800 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 491606463938715422077016854800 6200865855001198391259072205200) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-803989464441575720702572105200 : Int) (-493046441630305846435470754800 : Int)) (fun b => Bool.casesOn b 491606463938715422077016854800 6200865855001198391259072205200)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 491606463938715422077016854800 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (-877673730914000322788600314200 : Int) (-701854640028263583021074114200 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-515881515646044846326758930200 : Int) 1355335951637867598341912769800) (fun b => Bool.casesOn b (-515881515646044846326758930200 : Int) 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (-515881515646044846326758930200 : Int) 1355335951637867598341912769800)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1578865074820255663579963024200 : Int) 292352392463656781088708675800) (fun b => Bool.casesOn b (-1578865074820255663579963024200 : Int) 0))) (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (-515881515646044846326758930200 : Int) 0)) (fun _ => (fun b => Bool.casesOn b (-1578865074820255663579963024200 : Int) 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (-1483378912091778377178587011200 : Int) (-1172435889280508502911485660800 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1250766542885698051652202145200 : Int) 4458492848176784917529853205200) (fun b => Bool.casesOn b (-1250766542885698051652202145200 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1483378912091778377178587011200 : Int) (-1172435889280508502911485660800 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1250766542885698051652202145200 : Int) 4458492848176784917529853205200) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (-1250766542885698051652202145200 : Int) 4458492848176784917529853205200)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1250766542885698051652202145200 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-466936558521279411827170408500 : Int) (-291117467635542672059644208500 : Int)) (fun b => Bool.casesOn b (-466936558521279411827170408500 : Int) 1404280908762633032841501291500)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 305213111164653140225736407448 481032202050389879993262607448) (fun b => Bool.casesOn b 305213111164653140225736407448 0))) (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (-466936558521279411827170408500 : Int) 1404280908762633032841501291500)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 305213111164653140225736407448 2176430578448565584894408107448) (fun b => Bool.casesOn b 305213111164653140225736407448 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 305213111164653140225736407448 481032202050389879993262607448) (fun b => Bool.casesOn b 305213111164653140225736407448 2176430578448565584894408107448)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 493597147429722126567499343775 669416238315458866335025543775) (fun b => Bool.casesOn b 493597147429722126567499343775 0))) (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b 305213111164653140225736407448 0)) (fun _ => (fun b => Bool.casesOn b 493597147429722126567499343775 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1133646437332754749932140340000 : Int) (-822703414521484875665038989600 : Int)) (fun b => Bool.casesOn b 161949491047536392847448620000 5871208882110019362029503970400)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-766130628657009504755250411300 : Int) (-455187605845739630488149060900 : Int)) (fun b => Bool.casesOn b 529465299723281638024338548700 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 161949491047536392847448620000 5871208882110019362029503970400) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 529465299723281638024338548700 6238724690785764607206393899100) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-766130628657009504755250411300 : Int) (-455187605845739630488149060900 : Int)) (fun b => Bool.casesOn b 529465299723281638024338548700 6238724690785764607206393899100)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 529465299723281638024338548700 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b 1128753190201575722108416591500 0)) (fun _ => (fun b => Bool.casesOn b (-2186130187205718737713210032552 : Int) 0)))) (fun _ => (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (-2186130187205718737713210032552 : Int) 0)) (fun _ => (fun b => Bool.casesOn b (-2993433446210570397998101093725 : Int) 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b 161949491047536392847448620000 0)) (fun _ => (fun b => Bool.casesOn b (-1413007261987845450648441201300 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 161949491047536392847448620000 0) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1413007261987845450648441201300 : Int) 0) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (-1413007261987845450648441201300 : Int) 0)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1413007261987845450648441201300 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (fun _ => (fun _ => (-300787517634258192746858149500 : Int))) (fun b => Bool.casesOn b (fun _ => 471362152051674359306048666448) (fun b => Bool.casesOn b 471362152051674359306048666448 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun _ => 0)) (fun b => Bool.casesOn b (fun _ => 367515808675745245176889928700) (fun b => Bool.casesOn b 367515808675745245176889928700 0))) (fun b => Bool.casesOn b (fun _ => (fun _ => 0)) (fun _ => (fun b => Bool.casesOn b 367515808675745245176889928700 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 38680371254742163824831401448 4911664901771967948156000901448) (fun b => Bool.casesOn b 38680371254742163824831401448 496544689558374116715008401448)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 227064407519811150166594337775 684928725823443103056771337775) (fun b => Bool.casesOn b 227064407519811150166594337775 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 38680371254742163824831401448 496544689558374116715008401448) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 227064407519811150166594337775 5100048938037036934497763837775) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-65165972121186950304327336300 : Int) 392698346182445002585849663700) (fun b => Bool.casesOn b (-65165972121186950304327336300 : Int) 4807818558396038834026842163700)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-65165972121186950304327336300 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 1294902231088596941188728850500) (fun _ => 0)) (fun b => Bool.casesOn b (fun _ => (-2019981146318697518632897773552 : Int)) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun _ => 0)) (fun b => Bool.casesOn b (fun _ => (-1574956753035381843495889821300 : Int)) (fun _ => 0))) (fun b => Bool.casesOn b (fun _ => (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1574956753035381843495889821300 : Int) 0) (fun _ => 0))))) (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2452662927115629714114115038552 : Int) (-1994798608811997761223938038552 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3259966186120481374399006099725 : Int) 1613018344396744409932163400275) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2007638533832314038977107086300 : Int) 2865345996684911745354062413700) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2007638533832314038977107086300 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (fun _ => (fun _ => 249912961518635250218074692000)) (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun _ => 40462098531588564321021616800)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b 40462098531588564321021616800 0)) (fun _ => (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-392219682265343631160195648200 : Int) 65644636038288321729981351800) (fun b => Bool.casesOn b (-392219682265343631160195648200 : Int) 4480764848251882153170973851800)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-392219682265343631160195648200 : Int) 4480764848251882153170973851800) (fun _ => 0)) (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-432681780796932195481217265000 : Int) 25182537506699757408959735000) (fun b => Bool.casesOn b (-432681780796932195481217265000 : Int) 4440302749720293588849952235000)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-432681780796932195481217265000 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1070980069763792076515935308000 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))) (fun _ => (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-173396773199852050483532383200 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))))) (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-606078553996784245964749648200 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))) (fun _ => (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-432681780796932195481217265000 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (fun _ => (fun _ => (-300787517634258192746858149500 : Int))) (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun _ => 471362152051674359306048666448)) (fun b => Bool.casesOn b (fun _ => 367515808675745245176889928700) (fun b => Bool.casesOn b 367515808675745245176889928700 0))) (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b 471362152051674359306048666448 0)) (fun _ => (fun b => Bool.casesOn b 367515808675745245176889928700 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun _ => 471362152051674359306048666448)) (fun b => Bool.casesOn b (fun _ => 367515808675745245176889928700) (fun b => Bool.casesOn b 367515808675745245176889928700 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 471362152051674359306048666448) (fun _ => 0)) (fun b => Bool.casesOn b (fun _ => 367515808675745245176889928700) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun _ => 659746188316743345647811602775)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 659746188316743345647811602775 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun _ => 1294902231088596941188728850500)) (fun _ => (fun _ => 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun _ => (-2019981146318697518632897773552 : Int))) (fun b => Bool.casesOn b (fun _ => (-1574956753035381843495889821300 : Int)) (fun b => Bool.casesOn b (-1574956753035381843495889821300 : Int) 0))) (fun _ => (fun _ => (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun _ => (-2019981146318697518632897773552 : Int))) (fun b => Bool.casesOn b (fun _ => (-1574956753035381843495889821300 : Int)) (fun b => Bool.casesOn b (-1574956753035381843495889821300 : Int) 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun _ => (-2827284405323549178917788834725 : Int))) (fun _ => (fun _ => 0))) (fun _ => (fun _ => (fun _ => 0))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (fun _ => (fun _ => 249912961518635250218074692000)) (fun b => Bool.casesOn b (fun _ => 40462098531588564321021616800) (fun b => Bool.casesOn b 40462098531588564321021616800 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun _ => 40462098531588564321021616800)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 40462098531588564321021616800) (fun _ => 0)) (fun _ => (fun _ => 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (-1070980069763792076515935308000 : Int) 0)) (fun _ => (fun b => Bool.casesOn b (-173396773199852050483532383200 : Int) 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (-173396773199852050483532383200 : Int) 0)) (fun _ => (fun _ => 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0)))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (fun _ => (fun _ => 249912961518635250218074692000)) (fun b => Bool.casesOn b (fun _ => 40462098531588564321021616800) (fun b => Bool.casesOn b 40462098531588564321021616800 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun _ => 40462098531588564321021616800)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b 40462098531588564321021616800 0)) (fun _ => (fun _ => 0))))) (fun _ => (fun _ => (fun _ => (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (-1070980069763792076515935308000 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun _ => (-173396773199852050483532383200 : Int)) (fun _ => 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (-173396773199852050483532383200 : Int)) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun _ => (fun _ => (fun _ => 0))))) (fun _ => (fun _ => (fun _ => (fun _ => (fun _ => 0))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (fun b => Bool.casesOn b (fun _ => (fun _ => 199516148836700517439291674000)) (fun _ => (fun _ => 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0))))) (fun _ => (fun _ => (fun _ => (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-855008950723027376003053326000 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0))))) (fun _ => (fun _ => (fun _ => (fun _ => (fun _ => 0))))))))))
  let t1 : Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Int := (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-229824859625944767412628400 : Int) 3742205109708198944569930771600) (fun b => Bool.casesOn b (-84653957973460646477551244400 : Int) 266984223798012833057501155600)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-84653957973460646477551244400 : Int) 266984223798012833057501155600) (fun b => Bool.casesOn b (-169078091087295348187689860400 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-84653957973460646477551244400 : Int) 266984223798012833057501155600) (fun b => Bool.casesOn b 163393019574344837765549661600 515031201345818317300602061600)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-169078091087295348187689860400 : Int) 3573356843480529541149653539600) (fun b => Bool.casesOn b 78968886460510136055411045600 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-84653957973460646477551244400 : Int) 266984223798012833057501155600) (fun b => Bool.casesOn b (-169078091087295348187689860400 : Int) 3573356843480529541149653539600)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 163393019574344837765549661600 515031201345818317300602061600) (fun b => Bool.casesOn b 78968886460510136055411045600 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-169078091087295348187689860400 : Int) 0) (fun b => Bool.casesOn b 78968886460510136055411045600 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 78968886460510136055411045600 0) (fun b => Bool.casesOn b 327015864008315620298511951600 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 487118972781819875667831897600 11905637754906785814031942598400) (fun b => Bool.casesOn b (-1856025906430956925648245116400 : Int) (-1234139860808417177114042415600 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1856025906430956925648245116400 : Int) (-1234139860808417177114042415600 : Int)) (fun b => Bool.casesOn b 983212927877430844154033709600 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1856025906430956925648245116400 : Int) (-1234139860808417177114042415600 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 983212927877430844154033709600 12401731710002396782518144410400) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1856025906430956925648245116400 : Int) (-1234139860808417177114042415600 : Int)) (fun b => Bool.casesOn b 983212927877430844154033709600 12401731710002396782518144410400)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 983212927877430844154033709600 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1344610289435279734615770722700 : Int) (-992972107663806255080718322700 : Int)) (fun b => Bool.casesOn b (-572460619749347182562863906752 : Int) (-220822437977873703027811506752 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-982818074167324258153929338700 : Int) 2759616860400500631183414061300) (fun b => Bool.casesOn b (-210668404481391706101022522752 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-572460619749347182562863906752 : Int) (-220822437977873703027811506752 : Int)) (fun b => Bool.casesOn b (-384076583484278196221100970425 : Int) (-32438401712804716686048570425 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-210668404481391706101022522752 : Int) 3531766530086433183236320877248) (fun b => Bool.casesOn b (-22284368216322719759259586425 : Int) 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-982818074167324258153929338700 : Int) 2759616860400500631183414061300) (fun b => Bool.casesOn b (-210668404481391706101022522752 : Int) 3531766530086433183236320877248)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2045801633341535075407133432700 : Int) 1696633301226289813930209967300) (fun b => Bool.casesOn b (-1273651963655602523354226616752 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-210668404481391706101022522752 : Int) 0) (fun b => Bool.casesOn b (-22284368216322719759259586425 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1273651963655602523354226616752 : Int) 0) (fun b => Bool.casesOn b (-1085267927390533537012463680425 : Int) 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2617025349424533127110727351200 : Int) (-1995139303801993378576524650400 : Int)) (fun b => Bool.casesOn b (-2249509540748787881933837422500 : Int) (-1627623495126248133399634721700 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1088817051838161658804753525200 : Int) 10329701730286804279559357175600) (fun b => Bool.casesOn b (-721301243162416413627863596500 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2249509540748787881933837422500 : Int) (-1627623495126248133399634721700 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-721301243162416413627863596500 : Int) 10697217538962549524736247104300) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1088817051838161658804753525200 : Int) 10329701730286804279559357175600) (fun b => Bool.casesOn b (-721301243162416413627863596500 : Int) 10697217538962549524736247104300)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-721301243162416413627863596500 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1344610289435279734615770722700 : Int) (-992972107663806255080718322700 : Int)) (fun b => Bool.casesOn b (-982818074167324258153929338700 : Int) 2759616860400500631183414061300)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-572460619749347182562863906752 : Int) (-220822437977873703027811506752 : Int)) (fun b => Bool.casesOn b (-210668404481391706101022522752 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-982818074167324258153929338700 : Int) 2759616860400500631183414061300) (fun b => Bool.casesOn b (-2045801633341535075407133432700 : Int) 1696633301226289813930209967300)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-210668404481391706101022522752 : Int) 3531766530086433183236320877248) (fun b => Bool.casesOn b (-1273651963655602523354226616752 : Int) 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-572460619749347182562863906752 : Int) (-220822437977873703027811506752 : Int)) (fun b => Bool.casesOn b (-210668404481391706101022522752 : Int) 3531766530086433183236320877248)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-384076583484278196221100970425 : Int) (-32438401712804716686048570425 : Int)) (fun b => Bool.casesOn b (-22284368216322719759259586425 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-210668404481391706101022522752 : Int) 0) (fun b => Bool.casesOn b (-1273651963655602523354226616752 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-22284368216322719759259586425 : Int) 0) (fun b => Bool.casesOn b (-1085267927390533537012463680425 : Int) 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2617025349424533127110727351200 : Int) (-1995139303801993378576524650400 : Int)) (fun b => Bool.casesOn b (-1088817051838161658804753525200 : Int) 10329701730286804279559357175600)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2249509540748787881933837422500 : Int) (-1627623495126248133399634721700 : Int)) (fun b => Bool.casesOn b (-721301243162416413627863596500 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1088817051838161658804753525200 : Int) 10329701730286804279559357175600) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-721301243162416413627863596500 : Int) 10697217538962549524736247104300) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2249509540748787881933837422500 : Int) (-1627623495126248133399634721700 : Int)) (fun b => Bool.casesOn b (-721301243162416413627863596500 : Int) 10697217538962549524736247104300)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-721301243162416413627863596500 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 2257506380403151444216833183000 0) (fun b => Bool.casesOn b (-1057376997004143015604793441052 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1057376997004143015604793441052 : Int) 0) (fun b => Bool.casesOn b (-4372260374411437475426420065104 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1057376997004143015604793441052 : Int) 0) (fun b => Bool.casesOn b (-1864680256008994675889684502225 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4372260374411437475426420065104 : Int) 0) (fun b => Bool.casesOn b (-5179563633416289135711311126277 : Int) 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1057376997004143015604793441052 : Int) 0) (fun b => Bool.casesOn b (-4372260374411437475426420065104 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1864680256008994675889684502225 : Int) 0) (fun b => Bool.casesOn b (-5179563633416289135711311126277 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4372260374411437475426420065104 : Int) 0) (fun b => Bool.casesOn b (-5179563633416289135711311126277 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-5179563633416289135711311126277 : Int) 0) (fun b => Bool.casesOn b (-5986866892421140795996202187450 : Int) 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 323898982095072785694897240000 0) (fun b => Bool.casesOn b (-1251057770940309057800992581300 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1251057770940309057800992581300 : Int) 0) (fun b => Bool.casesOn b (-2826014523975690901296882402600 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1251057770940309057800992581300 : Int) 0) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2826014523975690901296882402600 : Int) 0) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1251057770940309057800992581300 : Int) 0) (fun b => Bool.casesOn b (-2826014523975690901296882402600 : Int) 0)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2826014523975690901296882402600 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (-601575035268516385493716299000 : Int)) (fun _ => 170574634417416166559190516948)) (fun b => Bool.casesOn b (fun _ => 170574634417416166559190516948) (fun b => Bool.casesOn b 942724304103348718612097332896 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (-300787517634258192746858149500 : Int)) (fun _ => 66728291041487052430031779200)) (fun b => Bool.casesOn b (fun _ => 471362152051674359306048666448) (fun b => Bool.casesOn b 838877960727419604482938595148 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (-300787517634258192746858149500 : Int)) (fun _ => 471362152051674359306048666448)) (fun b => Bool.casesOn b (fun _ => 66728291041487052430031779200) (fun b => Bool.casesOn b 838877960727419604482938595148 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 0) (fun b => Bool.casesOn b 367515808675745245176889928700 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 367515808675745245176889928700 0) (fun b => Bool.casesOn b 735031617351490490353779857400 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 77360742509484327649662802896 9823329803543935896312001802896) (fun b => Bool.casesOn b 265744778774553313991425739223 1181473415381817219771779739223)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 265744778774553313991425739223 1181473415381817219771779739223) (fun b => Bool.casesOn b 454128815039622300333188675550 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-26485600866444786479495934852 : Int) 889243035740819119300858065148) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 161898435398624199862267001475 9907867496433075768524606001475) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-26485600866444786479495934852 : Int) 889243035740819119300858065148) (fun b => Bool.casesOn b 161898435398624199862267001475 9907867496433075768524606001475)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-130331944242373900608654672600 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 1544815192607232191406803542500) (fun _ => 0)) (fun b => Bool.casesOn b (fun _ => (-1770068184800062268414823081552 : Int)) (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 1335364329620185505509750467300) (fun _ => 0)) (fun b => Bool.casesOn b (fun _ => (-1979519047787108954311876156752 : Int)) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 249912961518635250218074692000) (fun _ => 0)) (fun b => Bool.casesOn b (fun _ => (-1325043791516746593277815129300 : Int)) (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 40462098531588564321021616800 0) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1534494654503793279174868204500 : Int) 0) (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2844882609380973345274310686752 : Int) (-1929153972773709439493956686752 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3652185868385825005559201747925 : Int) 6093783192648626563103137252075) (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2885344707912561909595332303552 : Int) (-1969616071305298003814978303552 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3692647966917413569880223364725 : Int) 6053321094117037998782115635275) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2399858216097657670137302734500 : Int) 7346110844936793898525036265500) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2440320314629246234458324351300 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 1544815192607232191406803542500) (fun _ => (-1770068184800062268414823081552 : Int))) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 249912961518635250218074692000) (fun _ => (-1325043791516746593277815129300 : Int))) (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 1335364329620185505509750467300) (fun _ => (-1979519047787108954311876156752 : Int))) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 40462098531588564321021616800 0) (fun b => Bool.casesOn b (-1534494654503793279174868204500 : Int) 0)) (fun _ => (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2844882609380973345274310686752 : Int) (-1929153972773709439493956686752 : Int)) (fun b => Bool.casesOn b (-3652185868385825005559201747925 : Int) 6093783192648626563103137252075)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2399858216097657670137302734500 : Int) 7346110844936793898525036265500) (fun _ => 0)) (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2885344707912561909595332303552 : Int) (-1969616071305298003814978303552 : Int)) (fun b => Bool.casesOn b (-3692647966917413569880223364725 : Int) 6053321094117037998782115635275)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2440320314629246234458324351300 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2141960139527584153031870616000 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1244376842963644126999467691200 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1244376842963644126999467691200 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-346793546399704100967064766400 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1212157107993568491929499296400 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1038760334793716441445966913200 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1038760334793716441445966913200 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-865363561593864390962434530000 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (-601575035268516385493716299000 : Int)) (fun _ => (-300787517634258192746858149500 : Int))) (fun b => Bool.casesOn b (fun _ => (-300787517634258192746858149500 : Int)) (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 170574634417416166559190516948) (fun _ => 66728291041487052430031779200)) (fun b => Bool.casesOn b (fun _ => 471362152051674359306048666448) (fun b => Bool.casesOn b 367515808675745245176889928700 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 170574634417416166559190516948) (fun _ => 471362152051674359306048666448)) (fun b => Bool.casesOn b (fun _ => 66728291041487052430031779200) (fun b => Bool.casesOn b 367515808675745245176889928700 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 942724304103348718612097332896 0) (fun b => Bool.casesOn b 838877960727419604482938595148 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 838877960727419604482938595148 0) (fun b => Bool.casesOn b 735031617351490490353779857400 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 942724304103348718612097332896) (fun _ => 838877960727419604482938595148)) (fun b => Bool.casesOn b (fun _ => 838877960727419604482938595148) (fun b => Bool.casesOn b 735031617351490490353779857400 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 1131108340368417704953860269223) (fun _ => 0)) (fun b => Bool.casesOn b (fun _ => 1027261996992488590824701531475) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 1131108340368417704953860269223) (fun _ => 1027261996992488590824701531475)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1319492376633486691295623205550 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 1544815192607232191406803542500) (fun _ => 1335364329620185505509750467300)) (fun b => Bool.casesOn b (fun _ => 249912961518635250218074692000) (fun b => Bool.casesOn b 40462098531588564321021616800 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (-1770068184800062268414823081552 : Int)) (fun _ => (-1979519047787108954311876156752 : Int))) (fun b => Bool.casesOn b (fun _ => (-1325043791516746593277815129300 : Int)) (fun b => Bool.casesOn b (-1534494654503793279174868204500 : Int) 0))) (fun _ => (fun _ => (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (-1979519047787108954311876156752 : Int)) (fun _ => (-2019981146318697518632897773552 : Int))) (fun b => Bool.casesOn b (fun _ => (-1534494654503793279174868204500 : Int)) (fun b => Bool.casesOn b (-1574956753035381843495889821300 : Int) 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (-2786822306791960614596767217925 : Int)) (fun _ => (-2827284405323549178917788834725 : Int))) (fun _ => (fun _ => 0))) (fun _ => (fun _ => (fun _ => 0))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 1544815192607232191406803542500) (fun _ => 249912961518635250218074692000)) (fun b => Bool.casesOn b (fun _ => 1335364329620185505509750467300) (fun b => Bool.casesOn b 40462098531588564321021616800 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (-1770068184800062268414823081552 : Int)) (fun _ => (-1325043791516746593277815129300 : Int))) (fun b => Bool.casesOn b (fun _ => (-1979519047787108954311876156752 : Int)) (fun b => Bool.casesOn b (-1534494654503793279174868204500 : Int) 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (-1979519047787108954311876156752 : Int)) (fun _ => (-1534494654503793279174868204500 : Int))) (fun b => Bool.casesOn b (fun _ => (-2019981146318697518632897773552 : Int)) (fun b => Bool.casesOn b (-1574956753035381843495889821300 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (-2786822306791960614596767217925 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun _ => (-2827284405323549178917788834725 : Int)) (fun _ => 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2141960139527584153031870616000 : Int) 0) (fun b => Bool.casesOn b (-1244376842963644126999467691200 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1244376842963644126999467691200 : Int) 0) (fun b => Bool.casesOn b (-346793546399704100967064766400 : Int) 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-346793546399704100967064766400 : Int) 0) (fun b => Bool.casesOn b (-173396773199852050483532383200 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-173396773199852050483532383200 : Int) 0) (fun _ => 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0)))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 499825923037270500436149384000) (fun _ => 290375060050223814539096308800)) (fun b => Bool.casesOn b (fun _ => 290375060050223814539096308800) (fun b => Bool.casesOn b 80924197063177128642043233600 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 290375060050223814539096308800) (fun _ => 249912961518635250218074692000)) (fun b => Bool.casesOn b (fun _ => 80924197063177128642043233600) (fun b => Bool.casesOn b 40462098531588564321021616800 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 290375060050223814539096308800) (fun _ => 80924197063177128642043233600)) (fun b => Bool.casesOn b (fun _ => 249912961518635250218074692000) (fun b => Bool.casesOn b 40462098531588564321021616800 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 80924197063177128642043233600 0) (fun b => Bool.casesOn b 40462098531588564321021616800 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 40462098531588564321021616800 0) (fun _ => 0))))) (fun _ => (fun _ => (fun _ => (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (-871463920927091559076643634000 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun _ => 26119375636848466955759290800) (fun _ => 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 26119375636848466955759290800) (fun _ => 0)) (fun b => Bool.casesOn b (fun _ => 199516148836700517439291674000) (fun _ => 0))) (fun _ => (fun _ => (fun _ => 0))))) (fun _ => (fun _ => (fun _ => (fun _ => (fun _ => 0))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => (-871463920927091559076643634000 : Int)) (fun _ => 26119375636848466955759290800)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun _ => 26119375636848466955759290800) (fun _ => 199516148836700517439291674000)) (fun _ => (fun _ => 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0))))) (fun _ => (fun _ => (fun _ => (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1710017901446054752006106652000 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0))))) (fun _ => (fun _ => (fun _ => (fun _ => (fun _ => 0))))))))))
  let t2 : Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Int := (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-689474578877834302237885200 : Int) 3572897193761277651614828282800) (fun b => Bool.casesOn b 3572897193761277651614828282800 364890356508730317927312450800)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 3572897193761277651614828282800 364890356508730317927312450800) (fun b => Bool.casesOn b 364890356508730317927312450800 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 317811056834898582712729408800 (-1425648663058599254825194299200 : Int)) (fun b => Bool.casesOn b (-1425648663058599254825194299200 : Int) 2013275330569067478755237832800)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 11567481572732195117656562877600 2418185869132622500091022169600) (fun b => Bool.casesOn b 2418185869132622500091022169600 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 317811056834898582712729408800 (-1425648663058599254825194299200 : Int)) (fun b => Bool.casesOn b 11567481572732195117656562877600 2418185869132622500091022169600)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1425648663058599254825194299200 : Int) 2013275330569067478755237832800) (fun b => Bool.casesOn b 2418185869132622500091022169600 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3881129903949209199484180093200 : Int) 0) (fun b => Bool.casesOn b (-171958046470476196904597660400 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-171958046470476196904597660400 : Int) 0) (fun b => Bool.casesOn b 25130479284013109185334800772400 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 317811056834898582712729408800 11567481572732195117656562877600) (fun b => Bool.casesOn b (-1425648663058599254825194299200 : Int) 2418185869132622500091022169600)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1425648663058599254825194299200 : Int) 2418185869132622500091022169600) (fun b => Bool.casesOn b 2013275330569067478755237832800 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3881129903949209199484180093200 : Int) (-171958046470476196904597660400 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-171958046470476196904597660400 : Int) 25130479284013109185334800772400) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3881129903949209199484180093200 : Int) (-171958046470476196904597660400 : Int)) (fun b => Bool.casesOn b (-171958046470476196904597660400 : Int) 25130479284013109185334800772400)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 2949638783632292532462101128800 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3290795614139075854725257744400 : Int) (-1394858092995737271084391712504 : Int)) (fun b => Bool.casesOn b (-1394858092995737271084391712504 : Int) 501079428147601312556474319392)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2567211183603164901801574976400 : Int) 2719523090336525091641582055496) (fun b => Bool.casesOn b 2719523090336525091641582055496 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1067560496989210037476065010608 : Int) (-339154242687598585257486737954 : Int)) (fun b => Bool.casesOn b (-339154242687598585257486737954 : Int) 389252011614012866961091534700)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 9401992994581152484109956757392 4690955577251927683248841030046) (fun b => Bool.casesOn b 4690955577251927683248841030046 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3900630941226115578011514839400 : Int) 576835610693199801679608418000) (fun b => Bool.casesOn b (-1734445556231710725371498506704 : Int) 2743020995687604654319624750696)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3435406202813954926958745107400 : Int) 1042060349105360452732378150000) (fun b => Bool.casesOn b 9527411918682876115511179225296 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2486663546096624374514355880104 : Int) 0) (fun b => Bool.casesOn b (-1488009427943946653296627306650 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1105710171077199817681232148104 : Int) 0) (fun b => Bool.casesOn b 19519817108005091756248389425350 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3900630941226115578011514839400 : Int) (-1734445556231710725371498506704 : Int)) (fun b => Bool.casesOn b 576835610693199801679608418000 2743020995687604654319624750696)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3435406202813954926958745107400 : Int) 9527411918682876115511179225296) (fun b => Bool.casesOn b 1042060349105360452732378150000 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2486663546096624374514355880104 : Int) (-1488009427943946653296627306650 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1105710171077199817681232148104 : Int) 19519817108005091756248389425350) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2177634103676323317609507050400 : Int) 9975916295800133111108383507800) (fun b => Bool.casesOn b 9975916295800133111108383507800 22129466695276589539826274066000)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1572934430567206727864381865600 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3290795614139075854725257744400 : Int) (-1394858092995737271084391712504 : Int)) (fun b => Bool.casesOn b (-2567211183603164901801574976400 : Int) 2719523090336525091641582055496)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1394858092995737271084391712504 : Int) 501079428147601312556474319392) (fun b => Bool.casesOn b 2719523090336525091641582055496 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3900630941226115578011514839400 : Int) 576835610693199801679608418000) (fun b => Bool.casesOn b (-3435406202813954926958745107400 : Int) 1042060349105360452732378150000)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1734445556231710725371498506704 : Int) 2743020995687604654319624750696) (fun b => Bool.casesOn b 9527411918682876115511179225296 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1067560496989210037476065010608 : Int) (-339154242687598585257486737954 : Int)) (fun b => Bool.casesOn b 9401992994581152484109956757392 4690955577251927683248841030046)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-339154242687598585257486737954 : Int) 389252011614012866961091534700) (fun b => Bool.casesOn b 4690955577251927683248841030046 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2486663546096624374514355880104 : Int) 0) (fun b => Bool.casesOn b (-1105710171077199817681232148104 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1488009427943946653296627306650 : Int) 0) (fun b => Bool.casesOn b 19519817108005091756248389425350 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3900630941226115578011514839400 : Int) (-1734445556231710725371498506704 : Int)) (fun b => Bool.casesOn b (-3435406202813954926958745107400 : Int) 9527411918682876115511179225296)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 576835610693199801679608418000 2743020995687604654319624750696) (fun b => Bool.casesOn b 1042060349105360452732378150000 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2177634103676323317609507050400 : Int) 9975916295800133111108383507800) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 9975916295800133111108383507800 22129466695276589539826274066000) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2486663546096624374514355880104 : Int) (-1488009427943946653296627306650 : Int)) (fun b => Bool.casesOn b (-1105710171077199817681232148104 : Int) 19519817108005091756248389425350)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1572934430567206727864381865600 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 5347136765617615827030440268000 0) (fun b => Bool.casesOn b (-1282629989196973092612812980104 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1282629989196973092612812980104 : Int) 0) (fun b => Bool.casesOn b (-7912396744011562012256066228208 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2566895276764930855369353660504 : Int) 0) (fun b => Bool.casesOn b (-4181501794774634175939135782850 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-8280933394972255869232252908608 : Int) 0) (fun b => Bool.casesOn b (-1065299488554771526920050030954 : Int) 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2566895276764930855369353660504 : Int) 0) (fun b => Bool.casesOn b (-8280933394972255869232252908608 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4181501794774634175939135782850 : Int) 0) (fun b => Bool.casesOn b (-1065299488554771526920050030954 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-10142949790236561294617084672208 : Int) 0) (fun b => Bool.casesOn b (-10841827671639000709406512794554 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-10841827671639000709406512794554 : Int) 0) (fun b => Bool.casesOn b 6119775295812935201568029083100 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 823724905132343286131046624000 0) (fun b => Bool.casesOn b (-2326188600938420400860733018600 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2326188600938420400860733018600 : Int) 0) (fun b => Bool.casesOn b (-5476102107009184087852512661200 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3610453888506378163617273699000 : Int) 0) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 2985601666457309718053285658400 0) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3610453888506378163617273699000 : Int) 0) (fun b => Bool.casesOn b 2985601666457309718053285658400 0)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-7706655153234183370213531105200 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3290795614139075854725257744400 : Int) (-2567211183603164901801574976400 : Int)) (fun b => Bool.casesOn b (-1394858092995737271084391712504 : Int) 2719523090336525091641582055496)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1394858092995737271084391712504 : Int) 2719523090336525091641582055496) (fun b => Bool.casesOn b 501079428147601312556474319392 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3900630941226115578011514839400 : Int) (-3435406202813954926958745107400 : Int)) (fun b => Bool.casesOn b 576835610693199801679608418000 1042060349105360452732378150000)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1734445556231710725371498506704 : Int) 9527411918682876115511179225296) (fun b => Bool.casesOn b 2743020995687604654319624750696 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3900630941226115578011514839400 : Int) (-3435406202813954926958745107400 : Int)) (fun b => Bool.casesOn b (-1734445556231710725371498506704 : Int) 9527411918682876115511179225296)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 576835610693199801679608418000 1042060349105360452732378150000) (fun b => Bool.casesOn b 2743020995687604654319624750696 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2177634103676323317609507050400 : Int) 0) (fun b => Bool.casesOn b 9975916295800133111108383507800 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 9975916295800133111108383507800 0) (fun b => Bool.casesOn b 22129466695276589539826274066000 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1067560496989210037476065010608 : Int) 9401992994581152484109956757392) (fun b => Bool.casesOn b (-339154242687598585257486737954 : Int) 4690955577251927683248841030046)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-339154242687598585257486737954 : Int) 4690955577251927683248841030046) (fun b => Bool.casesOn b 389252011614012866961091534700 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2486663546096624374514355880104 : Int) (-1105710171077199817681232148104 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1488009427943946653296627306650 : Int) 19519817108005091756248389425350) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2486663546096624374514355880104 : Int) (-1105710171077199817681232148104 : Int)) (fun b => Bool.casesOn b (-1488009427943946653296627306650 : Int) 19519817108005091756248389425350)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1572934430567206727864381865600 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 5347136765617615827030440268000 (-1282629989196973092612812980104 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1282629989196973092612812980104 : Int) (-7912396744011562012256066228208 : Int)) (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2566895276764930855369353660504 : Int) (-4181501794774634175939135782850 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-8280933394972255869232252908608 : Int) (-1065299488554771526920050030954 : Int)) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 823724905132343286131046624000 (-2326188600938420400860733018600 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2326188600938420400860733018600 : Int) (-5476102107009184087852512661200 : Int)) (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3610453888506378163617273699000 : Int) 0) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 2985601666457309718053285658400 0) (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2566895276764930855369353660504 : Int) (-8280933394972255869232252908608 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4181501794774634175939135782850 : Int) (-1065299488554771526920050030954 : Int)) (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-10142949790236561294617084672208 : Int) (-10841827671639000709406512794554 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-10841827671639000709406512794554 : Int) 6119775295812935201568029083100) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3610453888506378163617273699000 : Int) 2985601666457309718053285658400) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-7706655153234183370213531105200 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 5347136765617615827030440268000 (-1282629989196973092612812980104 : Int)) (fun b => Bool.casesOn b (-1282629989196973092612812980104 : Int) (-7912396744011562012256066228208 : Int))) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 823724905132343286131046624000 (-2326188600938420400860733018600 : Int)) (fun b => Bool.casesOn b (-2326188600938420400860733018600 : Int) (-5476102107009184087852512661200 : Int))) (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2566895276764930855369353660504 : Int) (-4181501794774634175939135782850 : Int)) (fun b => Bool.casesOn b (-8280933394972255869232252908608 : Int) (-1065299488554771526920050030954 : Int))) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3610453888506378163617273699000 : Int) 0) (fun b => Bool.casesOn b 2985601666457309718053285658400 0)) (fun _ => (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2566895276764930855369353660504 : Int) (-8280933394972255869232252908608 : Int)) (fun b => Bool.casesOn b (-4181501794774634175939135782850 : Int) (-1065299488554771526920050030954 : Int))) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3610453888506378163617273699000 : Int) 2985601666457309718053285658400) (fun _ => 0)) (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-10142949790236561294617084672208 : Int) (-10841827671639000709406512794554 : Int)) (fun b => Bool.casesOn b (-10841827671639000709406512794554 : Int) 6119775295812935201568029083100)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-7706655153234183370213531105200 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-6425880418582752459095611848000 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3700910793920856745928434678800 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3700910793920856745928434678800 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2424314215987136983858998592800 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3700910793920856745928434678800 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2424314215987136983858998592800 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2424314215987136983858998592800 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2596090684781593172887303590000 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1804725105805549156481148897000 : Int) (-1203150070537032770987432598000 : Int)) (fun b => Bool.casesOn b (-1203150070537032770987432598000 : Int) (-601575035268516385493716299000 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1203150070537032770987432598000 : Int) (-601575035268516385493716299000 : Int)) (fun b => Bool.casesOn b (-601575035268516385493716299000 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1283873572938181051730478366792 1076180886186322823472160891296) (fun b => Bool.casesOn b 1076180886186322823472160891296 868488199434464595213843415800)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1885448608206697437224194665792 1677755921454839208965877190296) (fun b => Bool.casesOn b 1677755921454839208965877190296 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1283873572938181051730478366792 1076180886186322823472160891296) (fun b => Bool.casesOn b 1885448608206697437224194665792 1677755921454839208965877190296)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1076180886186322823472160891296 868488199434464595213843415800) (fun b => Bool.casesOn b 1677755921454839208965877190296 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 3204940984840184128519817871342 0) (fun b => Bool.casesOn b 2997248298088325900261500395846 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 2997248298088325900261500395846 0) (fun b => Bool.casesOn b 2789555611336467672003182920350 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1283873572938181051730478366792 1885448608206697437224194665792) (fun b => Bool.casesOn b 1076180886186322823472160891296 1677755921454839208965877190296)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1076180886186322823472160891296 1677755921454839208965877190296) (fun b => Bool.casesOn b 868488199434464595213843415800 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 3204940984840184128519817871342 2997248298088325900261500395846) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 2997248298088325900261500395846 2789555611336467672003182920350) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 3204940984840184128519817871342 2997248298088325900261500395846) (fun b => Bool.casesOn b 2997248298088325900261500395846 2789555611336467672003182920350)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 3958477129900460073886869616650 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 3589456308251734883249756469000 3170554582277641511455650318600) (fun b => Bool.casesOn b 3170554582277641511455650318600 2751652856303548139661544168200)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 999651846074541000872298768000 580750120100447629078192617600) (fun b => Bool.casesOn b 580750120100447629078192617600 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3459212172536947408187602929504 : Int) (-3540136369600124536829646163104 : Int)) (fun b => Bool.casesOn b (-3878113898511040779981709079904 : Int) (-3959038095574217908623752313504 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2569163385970316057913587025000 : Int) (-2650087583033493186555630258600 : Int)) (fun b => Bool.casesOn b (-2988065111944409429707693175400 : Int) 0))) (fun _ => (fun _ => (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3459212172536947408187602929504 : Int) (-3878113898511040779981709079904 : Int)) (fun b => Bool.casesOn b (-3540136369600124536829646163104 : Int) (-3959038095574217908623752313504 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2569163385970316057913587025000 : Int) (-2988065111944409429707693175400 : Int)) (fun b => Bool.casesOn b (-2650087583033493186555630258600 : Int) 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-5492720416520744100551491202250 : Int) (-5573644613583921229193534435850 : Int)) (fun b => Bool.casesOn b (-5573644613583921229193534435850 : Int) (-5654568810647098357835577669450 : Int))) (fun _ => (fun _ => 0))) (fun _ => (fun _ => (fun _ => 0))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 3589456308251734883249756469000 3170554582277641511455650318600) (fun b => Bool.casesOn b 999651846074541000872298768000 580750120100447629078192617600)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 3170554582277641511455650318600 2751652856303548139661544168200) (fun b => Bool.casesOn b 580750120100447629078192617600 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3459212172536947408187602929504 : Int) (-3540136369600124536829646163104 : Int)) (fun b => Bool.casesOn b (-2569163385970316057913587025000 : Int) (-2650087583033493186555630258600 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3878113898511040779981709079904 : Int) (-3959038095574217908623752313504 : Int)) (fun b => Bool.casesOn b (-2988065111944409429707693175400 : Int) 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3459212172536947408187602929504 : Int) (-3878113898511040779981709079904 : Int)) (fun b => Bool.casesOn b (-2569163385970316057913587025000 : Int) (-2988065111944409429707693175400 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3540136369600124536829646163104 : Int) (-3959038095574217908623752313504 : Int)) (fun b => Bool.casesOn b (-2650087583033493186555630258600 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-5492720416520744100551491202250 : Int) (-5573644613583921229193534435850 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-5573644613583921229193534435850 : Int) (-5654568810647098357835577669450 : Int)) (fun _ => 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3884887981381767271185157884000 : Int) 0) (fun b => Bool.casesOn b (-2089721388253887219120352034400 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2089721388253887219120352034400 : Int) 0) (fun b => Bool.casesOn b (-294554795126007167055546184800 : Int) 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-294554795126007167055546184800 : Int) 0) (fun b => Bool.casesOn b 52238751273696933911518581600 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 52238751273696933911518581600 0) (fun b => Bool.casesOn b 399032297673401034878583348000 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0)))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 3589456308251734883249756469000 999651846074541000872298768000) (fun b => Bool.casesOn b 3170554582277641511455650318600 580750120100447629078192617600)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 3170554582277641511455650318600 580750120100447629078192617600) (fun b => Bool.casesOn b 2751652856303548139661544168200 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3459212172536947408187602929504 : Int) (-2569163385970316057913587025000 : Int)) (fun b => Bool.casesOn b (-3540136369600124536829646163104 : Int) (-2650087583033493186555630258600 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3878113898511040779981709079904 : Int) (-2988065111944409429707693175400 : Int)) (fun b => Bool.casesOn b (-3959038095574217908623752313504 : Int) 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3459212172536947408187602929504 : Int) (-2569163385970316057913587025000 : Int)) (fun b => Bool.casesOn b (-3878113898511040779981709079904 : Int) (-2988065111944409429707693175400 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3540136369600124536829646163104 : Int) (-2650087583033493186555630258600 : Int)) (fun b => Bool.casesOn b (-3959038095574217908623752313504 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-5492720416520744100551491202250 : Int) 0) (fun b => Bool.casesOn b (-5573644613583921229193534435850 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-5573644613583921229193534435850 : Int) 0) (fun b => Bool.casesOn b (-5654568810647098357835577669450 : Int) 0))))) (fun _ => (fun _ => (fun _ => (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3884887981381767271185157884000 : Int) (-2089721388253887219120352034400 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2089721388253887219120352034400 : Int) (-294554795126007167055546184800 : Int)) (fun _ => 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-294554795126007167055546184800 : Int) 52238751273696933911518581600) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 52238751273696933911518581600 399032297673401034878583348000) (fun _ => 0))) (fun _ => (fun _ => (fun _ => 0))))) (fun _ => (fun _ => (fun _ => (fun _ => (fun _ => 0))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-3884887981381767271185157884000 : Int) (-2089721388253887219120352034400 : Int)) (fun b => Bool.casesOn b (-2089721388253887219120352034400 : Int) (-294554795126007167055546184800 : Int))) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-294554795126007167055546184800 : Int) 52238751273696933911518581600) (fun b => Bool.casesOn b 52238751273696933911518581600 399032297673401034878583348000)) (fun _ => (fun _ => 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0))))) (fun _ => (fun _ => (fun _ => (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-5130053704338164256018319956000 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0))))) (fun _ => (fun _ => (fun _ => (fun _ => (fun _ => 0))))))))))
  let t3 : Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Int := (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2757898315511337208951540800 : Int) 7781416501192352468655115383200) (fun b => Bool.casesOn b 7781416501192352468655115383200 (-6367536873557677391207256240800 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 7781416501192352468655115383200 (-6367536873557677391207256240800 : Int)) (fun b => Bool.casesOn b (-6367536873557677391207256240800 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 7781416501192352468655115383200 (-6367536873557677391207256240800 : Int)) (fun b => Bool.casesOn b (-6367536873557677391207256240800 : Int) 8989464775339494968727814627200)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 46269926290928780470626251510400 4492455645324292606372849018400) (fun b => Bool.casesOn b 4492455645324292606372849018400 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 7781416501192352468655115383200 (-6367536873557677391207256240800 : Int)) (fun b => Bool.casesOn b 46269926290928780470626251510400 4492455645324292606372849018400)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-6367536873557677391207256240800 : Int) 8989464775339494968727814627200) (fun b => Bool.casesOn b 4492455645324292606372849018400 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-6367536873557677391207256240800 : Int) 0) (fun b => Bool.casesOn b 4492455645324292606372849018400 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 4492455645324292606372849018400 0) (fun b => Bool.casesOn b 100521917136052436741339203089600 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 7781416501192352468655115383200 46269926290928780470626251510400) (fun b => Bool.casesOn b (-6367536873557677391207256240800 : Int) 4492455645324292606372849018400)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-6367536873557677391207256240800 : Int) 4492455645324292606372849018400) (fun b => Bool.casesOn b 8989464775339494968727814627200 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-6367536873557677391207256240800 : Int) 4492455645324292606372849018400) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 4492455645324292606372849018400 100521917136052436741339203089600) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-6367536873557677391207256240800 : Int) 4492455645324292606372849018400) (fun b => Bool.casesOn b 4492455645324292606372849018400 100521917136052436741339203089600)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 8989464775339494968727814627200 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-11677111948222776720656922130200 : Int) (-2573403110042503527914370068824 : Int)) (fun b => Bool.casesOn b (-2573403110042503527914370068824 : Int) 3027711927612588270561318714826)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-11571623136592428828812037253200 : Int) 1885876041119423342278995484688) (fun b => Bool.casesOn b 1885876041119423342278995484688 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2573403110042503527914370068824 : Int) 3027711927612588270561318714826) (fun b => Bool.casesOn b 3027711927612588270561318714826 5126233164742498674770144220750)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 7818550490324428470591154409776 8943215443083911584533338869938) (fun b => Bool.casesOn b 8943215443083911584533338869938 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-11571623136592428828812037253200 : Int) 1885876041119423342278995484688) (fun b => Bool.casesOn b 7818550490324428470591154409776 8943215443083911584533338869938)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-9650021544572749557020713564200 : Int) 1379674467077978772814217850200) (fun b => Bool.casesOn b 20075373964860648617904207775288 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1885876041119423342278995484688 0) (fun b => Bool.casesOn b 8943215443083911584533338869938 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 20075373964860648617904207775288 0) (fun b => Bool.casesOn b 63958656522623240724326235837050 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-11571623136592428828812037253200 : Int) 7818550490324428470591154409776) (fun b => Bool.casesOn b 1885876041119423342278995484688 8943215443083911584533338869938)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-9650021544572749557020713564200 : Int) 20075373964860648617904207775288) (fun b => Bool.casesOn b 1379674467077978772814217850200 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1885876041119423342278995484688 8943215443083911584533338869938) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 20075373964860648617904207775288 63958656522623240724326235837050) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-9650021544572749557020713564200 : Int) 20075373964860648617904207775288) (fun b => Bool.casesOn b 20075373964860648617904207775288 63958656522623240724326235837050)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1379674467077978772814217850200 0) (fun _ => 0)) (fun _ => (fun _ => 0))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-11677111948222776720656922130200 : Int) (-2573403110042503527914370068824 : Int)) (fun b => Bool.casesOn b (-11571623136592428828812037253200 : Int) 1885876041119423342278995484688)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2573403110042503527914370068824 : Int) 3027711927612588270561318714826) (fun b => Bool.casesOn b 1885876041119423342278995484688 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-11571623136592428828812037253200 : Int) 1885876041119423342278995484688) (fun b => Bool.casesOn b (-9650021544572749557020713564200 : Int) 1379674467077978772814217850200)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 7818550490324428470591154409776 8943215443083911584533338869938) (fun b => Bool.casesOn b 20075373964860648617904207775288 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2573403110042503527914370068824 : Int) 3027711927612588270561318714826) (fun b => Bool.casesOn b 7818550490324428470591154409776 8943215443083911584533338869938)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 3027711927612588270561318714826 5126233164742498674770144220750) (fun b => Bool.casesOn b 8943215443083911584533338869938 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1885876041119423342278995484688 0) (fun b => Bool.casesOn b 20075373964860648617904207775288 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 8943215443083911584533338869938 0) (fun b => Bool.casesOn b 63958656522623240724326235837050 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-11571623136592428828812037253200 : Int) 7818550490324428470591154409776) (fun b => Bool.casesOn b (-9650021544572749557020713564200 : Int) 20075373964860648617904207775288)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1885876041119423342278995484688 8943215443083911584533338869938) (fun b => Bool.casesOn b 1379674467077978772814217850200 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-9650021544572749557020713564200 : Int) 20075373964860648617904207775288) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 20075373964860648617904207775288 63958656522623240724326235837050) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1885876041119423342278995484688 8943215443083911584533338869938) (fun b => Bool.casesOn b 20075373964860648617904207775288 63958656522623240724326235837050)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1379674467077978772814217850200 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 17873186147738701420560393474000 0) (fun b => Bool.casesOn b (-4138182856221209844714119251512 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4138182856221209844714119251512 : Int) 0) (fun b => Bool.casesOn b (-25135619273448372380532443226624 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4138182856221209844714119251512 : Int) 0) (fun b => Bool.casesOn b (-11104071149766464312768218599750 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-24318094586966593298427923977024 : Int) 0) (fun b => Bool.casesOn b (-21439809869351911374143849574862 : Int) 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4138182856221209844714119251512 : Int) 0) (fun b => Bool.casesOn b (-24318094586966593298427923977024 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-11104071149766464312768218599750 : Int) 0) (fun b => Bool.casesOn b (-21439809869351911374143849574862 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-25135619273448372380532443226624 : Int) 0) (fun b => Bool.casesOn b (-21439809869351911374143849574862 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-21439809869351911374143849574862 : Int) 0) (fun b => Bool.casesOn b 930412970331673687464902827300 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 3646753502413768574006690784000 0) (fun b => Bool.casesOn b (-7925055755314666993313401125000 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-7925055755314666993313401125000 : Int) 0) (fun b => Bool.casesOn b (-18482932426310353831177304283600 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-7925055755314666993313401125000 : Int) 0) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4926890974199423308815034000 : Int) 0) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-7925055755314666993313401125000 : Int) 0) (fun b => Bool.casesOn b (-4926890974199423308815034000 : Int) 0)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-18482932426310353831177304283600 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-11677111948222776720656922130200 : Int) (-11571623136592428828812037253200 : Int)) (fun b => Bool.casesOn b (-2573403110042503527914370068824 : Int) 1885876041119423342278995484688)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2573403110042503527914370068824 : Int) 1885876041119423342278995484688) (fun b => Bool.casesOn b 3027711927612588270561318714826 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-11571623136592428828812037253200 : Int) (-9650021544572749557020713564200 : Int)) (fun b => Bool.casesOn b 1885876041119423342278995484688 1379674467077978772814217850200)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 7818550490324428470591154409776 20075373964860648617904207775288) (fun b => Bool.casesOn b 8943215443083911584533338869938 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-11571623136592428828812037253200 : Int) (-9650021544572749557020713564200 : Int)) (fun b => Bool.casesOn b 7818550490324428470591154409776 20075373964860648617904207775288)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1885876041119423342278995484688 1379674467077978772814217850200) (fun b => Bool.casesOn b 8943215443083911584533338869938 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-9650021544572749557020713564200 : Int) 0) (fun b => Bool.casesOn b 20075373964860648617904207775288 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 20075373964860648617904207775288 0) (fun b => Bool.casesOn b 63958656522623240724326235837050 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2573403110042503527914370068824 : Int) 7818550490324428470591154409776) (fun b => Bool.casesOn b 3027711927612588270561318714826 8943215443083911584533338869938)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 3027711927612588270561318714826 8943215443083911584533338869938) (fun b => Bool.casesOn b 5126233164742498674770144220750 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1885876041119423342278995484688 20075373964860648617904207775288) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 8943215443083911584533338869938 63958656522623240724326235837050) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1885876041119423342278995484688 20075373964860648617904207775288) (fun b => Bool.casesOn b 8943215443083911584533338869938 63958656522623240724326235837050)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1379674467077978772814217850200 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 17873186147738701420560393474000 (-4138182856221209844714119251512 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4138182856221209844714119251512 : Int) (-25135619273448372380532443226624 : Int)) (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4138182856221209844714119251512 : Int) (-11104071149766464312768218599750 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-24318094586966593298427923977024 : Int) (-21439809869351911374143849574862 : Int)) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 3646753502413768574006690784000 (-7925055755314666993313401125000 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-7925055755314666993313401125000 : Int) (-18482932426310353831177304283600 : Int)) (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-7925055755314666993313401125000 : Int) 0) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4926890974199423308815034000 : Int) 0) (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4138182856221209844714119251512 : Int) (-24318094586966593298427923977024 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-11104071149766464312768218599750 : Int) (-21439809869351911374143849574862 : Int)) (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-25135619273448372380532443226624 : Int) (-21439809869351911374143849574862 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-21439809869351911374143849574862 : Int) 930412970331673687464902827300) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-7925055755314666993313401125000 : Int) (-4926890974199423308815034000 : Int)) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-18482932426310353831177304283600 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 17873186147738701420560393474000 (-4138182856221209844714119251512 : Int)) (fun b => Bool.casesOn b (-4138182856221209844714119251512 : Int) (-25135619273448372380532443226624 : Int))) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 3646753502413768574006690784000 (-7925055755314666993313401125000 : Int)) (fun b => Bool.casesOn b (-7925055755314666993313401125000 : Int) (-18482932426310353831177304283600 : Int))) (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4138182856221209844714119251512 : Int) (-11104071149766464312768218599750 : Int)) (fun b => Bool.casesOn b (-24318094586966593298427923977024 : Int) (-21439809869351911374143849574862 : Int))) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-7925055755314666993313401125000 : Int) 0) (fun b => Bool.casesOn b (-4926890974199423308815034000 : Int) 0)) (fun _ => (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4138182856221209844714119251512 : Int) (-24318094586966593298427923977024 : Int)) (fun b => Bool.casesOn b (-11104071149766464312768218599750 : Int) (-21439809869351911374143849574862 : Int))) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-7925055755314666993313401125000 : Int) (-4926890974199423308815034000 : Int)) (fun _ => 0)) (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-25135619273448372380532443226624 : Int) (-21439809869351911374143849574862 : Int)) (fun b => Bool.casesOn b (-21439809869351911374143849574862 : Int) 930412970331673687464902827300)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-18482932426310353831177304283600 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-18080544362728054272651085500000 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-8174908365554638351224684932400 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-8174908365554638351224684932400 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2614391508565750283091507614400 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-8174908365554638351224684932400 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2614391508565750283091507614400 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2614391508565750283091507614400 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-1398993791761390068251553546000 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-11677111948222776720656922130200 : Int) (-11571623136592428828812037253200 : Int)) (fun b => Bool.casesOn b (-11571623136592428828812037253200 : Int) (-9650021544572749557020713564200 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-11571623136592428828812037253200 : Int) (-9650021544572749557020713564200 : Int)) (fun b => Bool.casesOn b (-9650021544572749557020713564200 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2573403110042503527914370068824 : Int) 1885876041119423342278995484688) (fun b => Bool.casesOn b 1885876041119423342278995484688 1379674467077978772814217850200)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 7818550490324428470591154409776 20075373964860648617904207775288) (fun b => Bool.casesOn b 20075373964860648617904207775288 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2573403110042503527914370068824 : Int) 1885876041119423342278995484688) (fun b => Bool.casesOn b 7818550490324428470591154409776 20075373964860648617904207775288)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1885876041119423342278995484688 1379674467077978772814217850200) (fun b => Bool.casesOn b 20075373964860648617904207775288 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 3027711927612588270561318714826 0) (fun b => Bool.casesOn b 8943215443083911584533338869938 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 8943215443083911584533338869938 0) (fun b => Bool.casesOn b 63958656522623240724326235837050 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2573403110042503527914370068824 : Int) 7818550490324428470591154409776) (fun b => Bool.casesOn b 1885876041119423342278995484688 20075373964860648617904207775288)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1885876041119423342278995484688 20075373964860648617904207775288) (fun b => Bool.casesOn b 1379674467077978772814217850200 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 3027711927612588270561318714826 8943215443083911584533338869938) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 8943215443083911584533338869938 63958656522623240724326235837050) (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 3027711927612588270561318714826 8943215443083911584533338869938) (fun b => Bool.casesOn b 8943215443083911584533338869938 63958656522623240724326235837050)) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 5126233164742498674770144220750 0) (fun _ => 0)) (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 17873186147738701420560393474000 (-4138182856221209844714119251512 : Int)) (fun b => Bool.casesOn b (-4138182856221209844714119251512 : Int) (-11104071149766464312768218599750 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 3646753502413768574006690784000 (-7925055755314666993313401125000 : Int)) (fun b => Bool.casesOn b (-7925055755314666993313401125000 : Int) 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4138182856221209844714119251512 : Int) (-25135619273448372380532443226624 : Int)) (fun b => Bool.casesOn b (-24318094586966593298427923977024 : Int) (-21439809869351911374143849574862 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-7925055755314666993313401125000 : Int) (-18482932426310353831177304283600 : Int)) (fun b => Bool.casesOn b (-4926890974199423308815034000 : Int) 0))) (fun _ => (fun _ => (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4138182856221209844714119251512 : Int) (-24318094586966593298427923977024 : Int)) (fun b => Bool.casesOn b (-25135619273448372380532443226624 : Int) (-21439809869351911374143849574862 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-7925055755314666993313401125000 : Int) (-4926890974199423308815034000 : Int)) (fun b => Bool.casesOn b (-18482932426310353831177304283600 : Int) 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-11104071149766464312768218599750 : Int) (-21439809869351911374143849574862 : Int)) (fun b => Bool.casesOn b (-21439809869351911374143849574862 : Int) 930412970331673687464902827300)) (fun _ => (fun _ => 0))) (fun _ => (fun _ => (fun _ => 0))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 17873186147738701420560393474000 (-4138182856221209844714119251512 : Int)) (fun b => Bool.casesOn b 3646753502413768574006690784000 (-7925055755314666993313401125000 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4138182856221209844714119251512 : Int) (-11104071149766464312768218599750 : Int)) (fun b => Bool.casesOn b (-7925055755314666993313401125000 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4138182856221209844714119251512 : Int) (-25135619273448372380532443226624 : Int)) (fun b => Bool.casesOn b (-7925055755314666993313401125000 : Int) (-18482932426310353831177304283600 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-24318094586966593298427923977024 : Int) (-21439809869351911374143849574862 : Int)) (fun b => Bool.casesOn b (-4926890974199423308815034000 : Int) 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4138182856221209844714119251512 : Int) (-24318094586966593298427923977024 : Int)) (fun b => Bool.casesOn b (-7925055755314666993313401125000 : Int) (-4926890974199423308815034000 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-25135619273448372380532443226624 : Int) (-21439809869351911374143849574862 : Int)) (fun b => Bool.casesOn b (-18482932426310353831177304283600 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-11104071149766464312768218599750 : Int) (-21439809869351911374143849574862 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-21439809869351911374143849574862 : Int) 930412970331673687464902827300) (fun _ => 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-18080544362728054272651085500000 : Int) 0) (fun b => Bool.casesOn b (-8174908365554638351224684932400 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-8174908365554638351224684932400 : Int) 0) (fun b => Bool.casesOn b (-2614391508565750283091507614400 : Int) 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-8174908365554638351224684932400 : Int) 0) (fun b => Bool.casesOn b (-2614391508565750283091507614400 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2614391508565750283091507614400 : Int) 0) (fun b => Bool.casesOn b (-1398993791761390068251553546000 : Int) 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0)))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 17873186147738701420560393474000 3646753502413768574006690784000) (fun b => Bool.casesOn b (-4138182856221209844714119251512 : Int) (-7925055755314666993313401125000 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4138182856221209844714119251512 : Int) (-7925055755314666993313401125000 : Int)) (fun b => Bool.casesOn b (-11104071149766464312768218599750 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4138182856221209844714119251512 : Int) (-7925055755314666993313401125000 : Int)) (fun b => Bool.casesOn b (-25135619273448372380532443226624 : Int) (-18482932426310353831177304283600 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-24318094586966593298427923977024 : Int) (-4926890974199423308815034000 : Int)) (fun b => Bool.casesOn b (-21439809869351911374143849574862 : Int) 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-4138182856221209844714119251512 : Int) (-7925055755314666993313401125000 : Int)) (fun b => Bool.casesOn b (-24318094586966593298427923977024 : Int) (-4926890974199423308815034000 : Int))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-25135619273448372380532443226624 : Int) (-18482932426310353831177304283600 : Int)) (fun b => Bool.casesOn b (-21439809869351911374143849574862 : Int) 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-11104071149766464312768218599750 : Int) 0) (fun b => Bool.casesOn b (-21439809869351911374143849574862 : Int) 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-21439809869351911374143849574862 : Int) 0) (fun b => Bool.casesOn b 930412970331673687464902827300 0))))) (fun _ => (fun _ => (fun _ => (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-18080544362728054272651085500000 : Int) (-8174908365554638351224684932400 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-8174908365554638351224684932400 : Int) (-2614391508565750283091507614400 : Int)) (fun _ => 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-8174908365554638351224684932400 : Int) (-2614391508565750283091507614400 : Int)) (fun _ => 0)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-2614391508565750283091507614400 : Int) (-1398993791761390068251553546000 : Int)) (fun _ => 0))) (fun _ => (fun _ => (fun _ => 0))))) (fun _ => (fun _ => (fun _ => (fun _ => (fun _ => 0))))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-18080544362728054272651085500000 : Int) (-8174908365554638351224684932400 : Int)) (fun b => Bool.casesOn b (-8174908365554638351224684932400 : Int) (-2614391508565750283091507614400 : Int))) (fun _ => (fun _ => 0))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-8174908365554638351224684932400 : Int) (-2614391508565750283091507614400 : Int)) (fun b => Bool.casesOn b (-2614391508565750283091507614400 : Int) (-1398993791761390068251553546000 : Int))) (fun _ => (fun _ => 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0))))) (fun _ => (fun _ => (fun _ => (fun _ => (fun _ => 0)))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (-20520214817352657024073279824000 : Int) 0) (fun _ => 0)) (fun _ => (fun _ => 0))) (fun _ => (fun _ => (fun _ => 0)))) (fun _ => (fun _ => (fun _ => (fun _ => 0))))) (fun _ => (fun _ => (fun _ => (fun _ => (fun _ => 0))))))))))
  have h0 : ∀ e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool,
      (!(e01 && e12 && e02) && !(e01 && e13 && e03) && !(e01 && e14 && e04) &&
       !(e02 && e23 && e03) && !(e02 && e24 && e04) && !(e03 && e34 && e04) &&
       !(e12 && e23 && e13) && !(e12 && e24 && e14) && !(e13 && e34 && e14) &&
       !(e23 && e34 && e24)) = true →
      phiBits e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 = t0 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 := by decide +kernel
  have h0' : ∀ e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool,
      (!(e01 && e12 && e02) && !(e01 && e13 && e03) && !(e01 && e14 && e04) &&
       !(e02 && e23 && e03) && !(e02 && e24 && e04) && !(e03 && e34 && e04) &&
       !(e12 && e23 && e13) && !(e12 && e24 && e14) && !(e13 && e34 && e14) &&
       !(e23 && e34 && e24)) = true →
      phi e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 = t0 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 :=
    fun e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 h => (hphi e01 e02 e03 e04 e12 e13 e14 e23 e24 e34).trans (h0 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 h)
  have h1 : ∀ e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool,
      (!(e01 && e12 && e02) && !(e01 && e13 && e03) && !(e01 && e14 && e04) &&
       !(e02 && e23 && e03) && !(e02 && e24 && e04) && !(e03 && e34 && e04) &&
       !(e12 && e23 && e13) && !(e12 && e24 && e14) && !(e13 && e34 && e14) &&
       !(e23 && e34 && e24)) = true →
      t0 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 + t0 e01 e02 e04 e03 e12 e14 e13 e24 e23 e34 = t1 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 := by decide +kernel
  have h2 : ∀ e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool,
      (!(e01 && e12 && e02) && !(e01 && e13 && e03) && !(e01 && e14 && e04) &&
       !(e02 && e23 && e03) && !(e02 && e24 && e04) && !(e03 && e34 && e04) &&
       !(e12 && e23 && e13) && !(e12 && e24 && e14) && !(e13 && e34 && e14) &&
       !(e23 && e34 && e24)) = true →
      t1 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 + t1 e01 e03 e02 e04 e13 e12 e14 e23 e34 e24 + t1 e01 e04 e03 e02 e14 e13 e12 e34 e24 e23 = t2 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 := by decide +kernel
  have h3 : ∀ e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool,
      (!(e01 && e12 && e02) && !(e01 && e13 && e03) && !(e01 && e14 && e04) &&
       !(e02 && e23 && e03) && !(e02 && e24 && e04) && !(e03 && e34 && e04) &&
       !(e12 && e23 && e13) && !(e12 && e24 && e14) && !(e13 && e34 && e14) &&
       !(e23 && e34 && e24)) = true →
      t2 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 + t2 e02 e01 e03 e04 e12 e23 e24 e13 e14 e34 + t2 e03 e02 e01 e04 e23 e13 e34 e12 e24 e14 + t2 e04 e02 e03 e01 e24 e34 e14 e23 e12 e13 = t3 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 := by decide +kernel
  have h4 : ∀ e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool,
      (!(e01 && e12 && e02) && !(e01 && e13 && e03) && !(e01 && e14 && e04) &&
       !(e02 && e23 && e03) && !(e02 && e24 && e04) && !(e03 && e34 && e04) &&
       !(e12 && e23 && e13) && !(e12 && e24 && e14) && !(e13 && e34 && e14) &&
       !(e23 && e34 && e24)) = true →
      t3 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 + t3 e01 e12 e13 e14 e02 e03 e04 e23 e24 e34 + t3 e12 e02 e23 e24 e01 e13 e14 e03 e04 e34 + t3 e13 e23 e03 e34 e12 e01 e14 e02 e24 e04 + t3 e14 e24 e34 e04 e12 e13 e01 e23 e02 e03 < 0 := by decide +kernel
  exact s5_chain_unsat H hTF hNe phi t0 t1 t2 t3 h0' h1 h2 h3 h4 hnonneg
private lemma non3col_boxes_unsat {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj]
    (hTF : H.CliqueFree 3)
    (hH : ∀ S : Set W, 2 * S.ncard + 1 ≥ Fintype.card W →
      50 * (H.induce S).edgeSet.ncard > Fintype.card W ^ 2)
    (hEven : Even (Fintype.card W))
    (K : ℕ) (hK_deg : ∀ w : W, (H.neighborSet w).ncard = K)
    (hlo : 187 * Fintype.card W ≤ 1000 * K)
    (hhi : 2500 * K ≤ 473 * Fintype.card W) :
    False := by
  have hNe : Nonempty W :=
    Fintype.card_pos_iff.mp (by have := OMA.R_Erdos128_erdos_128_R2.twelve_le_card H hTF hH; omega)
  let r8 : Nat → Int := fun m => if m == 0 then -1 else 1
  let canon4B : Bool → Bool → Bool → Bool → Bool → Bool → Nat := (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 0 1) (fun b => Bool.casesOn b 1 3)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 1 3) (fun b => Bool.casesOn b 3 7))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 8 9) (fun b => Bool.casesOn b 9 11)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 12 13) (fun b => Bool.casesOn b 13 15)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 8 9) (fun b => Bool.casesOn b 12 13)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 9 11) (fun b => Bool.casesOn b 13 15))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 24 25) (fun b => Bool.casesOn b 26 27)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 26 27) (fun b => Bool.casesOn b 30 31))))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 8 12) (fun b => Bool.casesOn b 9 13)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 9 13) (fun b => Bool.casesOn b 11 15))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 24 26) (fun b => Bool.casesOn b 25 27)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 26 30) (fun b => Bool.casesOn b 27 31)))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 24 26) (fun b => Bool.casesOn b 26 30)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 25 27) (fun b => Bool.casesOn b 27 31))) (fun b => Bool.casesOn b (fun b => Bool.casesOn b (fun b => Bool.casesOn b 56 57) (fun b => Bool.casesOn b 57 59)) (fun b => Bool.casesOn b (fun b => Bool.casesOn b 57 59) (fun b => Bool.casesOn b 59 63))))))
  let phiABits (e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool) : Int :=
    let c0 : Int :=
      if e01 == false && e02 == false && e12 == false then
        let mu := (if e03 then 1 else 0) + (if e13 then 2 else 0) + (if e23 then 4 else 0)
        let mv := (if e04 then 1 else 0) + (if e14 then 2 else 0) + (if e24 then 4 else 0)
        let rp := r8 mu * r8 mv
        (-190462253977430832812884560) + (0) * rp + (if e34 then (1176129337414593230568900000) + (979744104822175065909900000) * rp else 0)
      else 0
    let c1 : Int :=
      if e01 == false && e02 == false && e12 == true then
        let mu := (if e03 then 1 else 0) + (if e13 then 2 else 0) + (if e23 then 4 else 0)
        let mv := (if e04 then 1 else 0) + (if e14 then 2 else 0) + (if e24 then 4 else 0)
        let rp := r8 mu * r8 mv
        (-560036566699844726280821760) + (750048973258720615554672000) * rp + (if e34 then (3472025480887675207166190000) + (3125204055244669231477800000) * rp else 0)
      else 0
    let c2 : Int :=
      if e01 == false && e02 == true && e12 == true then
        let mu := (if e03 then 1 else 0) + (if e13 then 2 else 0) + (if e23 then 4 else 0)
        let mv := (if e04 then 1 else 0) + (if e14 then 2 else 0) + (if e24 then 4 else 0)
        let rp := r8 mu * r8 mv
        (-497899766213125228442363328) + (0) * rp + (if e34 then (3074596199016498690854320000) + (2561212789162166812975120000) * rp else 0)
      else 0
    let c4 := canon4B e01 e02 e03 e12 e13 e23
    let e04i : Int := if e04 then (1 : Int) else 0
    let r0 : Int := if c4 == 8 then (1867463662146882676236360000) * e04i + (-349215704821467060456199320) else 0
    let r1 : Int := if c4 == 0 then (-1009739710370566390597200000) * e04i + (190335935404851764627572200) else 0
    let r2 : Int := if c4 == 1 then (-498194697474029854116000000) * e04i + (93909700473854627500866000) else 0
    let r3 : Int := if c4 == 3 then (-1997287339194526926456000000) * e04i + (376488663438168325636956000) else 0
    let r4 : Int := if c4 == 9 then (-2873021018687511809594400000) * e04i + (541564462022595976108544400) else 0
    let r5 : Int := if c4 == 11 then (-4032023815998951232783050000) * e04i + (760036489315802307379604925) else 0
    let r6 : Int := if c4 == 13 then (-2246064501134022205127400000) * e04i + (423383158463763185666514900) else 0
    let r7 : Int := if c4 == 24 then (-1503221523709565002543200000) * e04i + (283357257219253002979393200) else 0
    let r8 : Int := if c4 == 26 then (-246592459196642709914400000) * e04i + (46482678558567150818864400) else 0
    let r9 : Int := if c4 == 56 then (-1201833049896508653023400000) * e04i + (226545529905491881094910900) else 0
    c0 + c1 + c2 + r0 + r1 + r2 + r3 + r4 + r5 + r6 + r7 + r8 + r9
  let phiB1Bits (e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool) : Int :=
    let c0 : Int :=
      if e01 == false && e02 == false && e12 == false then
        let mu := (if e03 then 1 else 0) + (if e13 then 2 else 0) + (if e23 then 4 else 0)
        let mv := (if e04 then 1 else 0) + (if e14 then 2 else 0) + (if e24 then 4 else 0)
        let rp := r8 mu * r8 mv
        (-166149040887021219080312259000) + (0) * rp + (if e34 then (1023518279084824592218098950000) + (847699188199087852450572750000) * rp else 0)
      else 0
    let c1 : Int :=
      if e01 == false && e02 == false && e12 == true then
        let mu := (if e03 then 1 else 0) + (if e13 then 2 else 0) + (if e23 then 4 else 0)
        let mv := (if e04 then 1 else 0) + (if e14 then 2 else 0) + (if e24 then 4 else 0)
        let rp := r8 mu * r8 mv
        (-485848473142609178542345860000) + (647797964190145571389794480000) * rp + (if e34 then (3010101206936876421724578350400) + (2699158184125606547457477000000) * rp else 0)
      else 0
    let c2 : Int :=
      if e01 == false && e02 == true && e12 == true then
        let mu := (if e03 then 1 else 0) + (if e13 then 2 else 0) + (if e23 then 4 else 0)
        let mv := (if e04 then 1 else 0) + (if e14 then 2 else 0) + (if e24 then 4 else 0)
        let rp := r8 mu * r8 mv
        (-432681780796932195481217265000) + (0) * rp + (if e34 then (2665424424410428868610673250000) + (2207560106106796915720496250000) * rp else 0)
      else 0
    let c4 := canon4B e01 e02 e03 e12 e13 e23
    let e04i : Int := if e04 then (1 : Int) else 0
    let r0 : Int := if c4 == 8 then (1595689748722855133935587000000) * e04i + (-300787517634258192746858149500) else 0
    let r1 : Int := if c4 == 0 then (-877558818484187350404894000000) * e04i + (166034128457208246696605944800) else 0
    let r2 : Int := if c4 == 1 then (-431342470102397172232914000000) * e04i + (81609995343373544986467328800) else 0
    let r3 : Int := if c4 == 3 then (-1742373006824413473729219000000) * e04i + (329656972891179029229568234800) else 0
    let r4 : Int := if c4 == 9 then (-2491343298370371877938946440000) * e04i + (471362152051674359306048666448) else 0
    let r5 : Int := if c4 == 11 then (-3487030593640292524565600437500) * e04i + (659746188316743345647811602775) else 0
    let r6 : Int := if c4 == 13 then (-1942472561711127088672779750000) * e04i + (367515808675745245176889928700) else 0
    let r7 : Int := if c4 == 24 then (-1320893031282427326734010000000) * e04i + (249912961518635250218074692000) else 0
    let r8 : Int := if c4 == 26 then (-213858871731440614804554000000) * e04i + (40462098531588564321021616800) else 0
    let r9 : Int := if c4 == 56 then (-1054525099559727893442345000000) * e04i + (199516148836700517439291674000) else 0
    c0 + c1 + c2 + r0 + r1 + r2 + r3 + r4 + r5 + r6 + r7 + r8 + r9
  by_cases hmid : 2000 * K ≤ 377 * Fintype.card W
  · exact boxA_unsat H hTF hNe phiABits (fun _ _ _ _ _ _ _ _ _ _ => rfl)
      (boxA_sum_nonneg H hTF hH hEven K hK_deg hlo hmid phiABits (fun _ _ _ _ _ _ _ _ _ _ => rfl))
  · exact boxB1_unsat H hTF hNe phiB1Bits (fun _ _ _ _ _ _ _ _ _ _ => rfl)
      (boxB1_sum_nonneg H hTF hH hEven K hK_deg (by omega) hhi phiB1Bits (fun _ _ _ _ _ _ _ _ _ _ => rfl))

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R2_H3_R2.H1 := by
  intro hH1 hH2 V _ G
  dsimp only
  intro h12 h9351 h500k hI hC4 hC5 hM2 hreg hH hTF
  classical
  rcases hreg with ⟨k, hdeg, h3k, hquad⟩
  have hhand : 2 * G.edgeSet.ncard = Fintype.card V * k := handshake_regular G k hdeg
  by_cases hc : G.Colorable 3
  · have h6n : 6 * Fintype.card V < 25 * k :=
      regular_colorable3_density_gt_6_25 G hTF hH hI k hdeg hc
    have h3n2 : 3 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard := by
      have hmul : 6 * Fintype.card V * Fintype.card V < 25 * k * Fintype.card V :=
        Nat.mul_lt_mul_of_pos_right h6n (by omega)
      have hle : 3 * Fintype.card V ^ 2 * 2 < 25 * G.edgeSet.ncard * 2 := by
        calc 3 * Fintype.card V ^ 2 * 2 = 6 * Fintype.card V * Fintype.card V := by ring
          _ < 25 * k * Fintype.card V := hmul
          _ = 25 * (Fintype.card V * k) := by ring
          _ = 25 * (2 * G.edgeSet.ncard) := by rw [← hhand]
          _ = 25 * G.edgeSet.ncard * 2 := by ring
      omega
    exact hH1 V G h12 h9351 h500k h3n2 hc hI hC4 hC5 hM2 ⟨k, hdeg, h3k, h6n, hquad⟩ hH hTF
  · obtain ⟨H, _, hH_TF, hH_H, _, hH_deg⟩ :=
      OMA.R_Erdos128_erdos_128_R2.blowup_counterexample G hTF hH 1 (by omega)
    let W := V × Fin (2 * 1)
    let K := 2 * 1 * k
    have hN_eq : Fintype.card W = 2 * Fintype.card V := by
      dsimp [W]; simp only [Fintype.card_prod, Fintype.card_fin]; ring
    have hN_even : Even (Fintype.card W) := ⟨Fintype.card V, by rw [hN_eq]; ring⟩
    have hK_deg : ∀ w : W, (H.neighborSet w).ncard = K := fun ⟨u, i⟩ => by
      rw [hH_deg u i, hdeg u]
    have hK_eq : K = 2 * k := by omega
    have hV2_pos : 0 < Fintype.card V ^ 2 := by nlinarith
    have h187 : 187 * Fintype.card W ≤ 1000 * K := by
      by_contra hlt
      have hlt' : 1000 * (2 * k) < 187 * (2 * Fintype.card V) := by
        rw [← hN_eq, ← hK_eq]; omega
      have hmul : 50000 * (Fintype.card V * k) < 9350 * Fintype.card V ^ 2 := by
        calc 50000 * (Fintype.card V * k) = 25 * Fintype.card V * (1000 * (2 * k)) := by ring
          _ < 25 * Fintype.card V * (187 * (2 * Fintype.card V)) :=
            Nat.mul_lt_mul_of_pos_left hlt' (by omega)
          _ = 9350 * Fintype.card V ^ 2 := by ring
      omega
    have h473k : 473 * Fintype.card V < 2500 * k := by
      by_contra hle
      exact non3col_boxes_unsat H hH_TF hH_H hN_even K hK_deg h187
        (by rw [hN_eq, hK_eq]; omega)
    have h473m : 473 * Fintype.card V ^ 2 < 5000 * G.edgeSet.ncard := by
      have hmul : 473 * Fintype.card V * Fintype.card V < 2500 * k * Fintype.card V :=
        Nat.mul_lt_mul_of_pos_right h473k (by omega)
      calc 473 * Fintype.card V ^ 2 = 473 * Fintype.card V * Fintype.card V := by ring
        _ < 2500 * k * Fintype.card V := hmul
        _ = 2500 * (Fintype.card V * k) := by ring
        _ = 2500 * (2 * G.edgeSet.ncard) := by rw [← hhand]
        _ = 5000 * G.edgeSet.ncard := by ring
    exact hH2 V G h12 h9351 h500k h473m hc hI hC4 hC5 hM2 ⟨k, hdeg, h3k, h473k, hquad⟩ hH hTF

end OMA.R_Erdos128_erdos_128_R2_H3_R2_H1_R1
