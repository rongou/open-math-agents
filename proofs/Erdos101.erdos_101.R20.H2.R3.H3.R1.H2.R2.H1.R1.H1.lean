import OMAReductions.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H2_R2_H1_R1

-- Reused by lts-wiki: OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H2_R2_H1_R1.H1 states the same proposition as OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H2_R1_H1_R1.H1,
-- solved in proofs/Erdos101.erdos_101.R20.H2.R3.H3.R1.H2.R1.H1.R1.H1.lean (LTS c09ffbc). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos101.erdos_101.R20.H2.R3.H3.R1.H2.R1.H1.R1.H1.lean (via LTS Wiki)

/-! A dense ordered graph has a cut crossed by quadratically many edges. -/
open Finset
open scoped Classical

private lemma rowCount (S : Finset ℝ) (F : Finset (ℝ × ℝ))
    (h : ∀ e ∈ F, e.1 ∈ S ∧ e.2 ∈ S) :
    (F.card : ℝ) = ∑ x ∈ S, ((S.filter fun y => (x,y) ∈ F).card : ℝ) := by
  have eq : (S ×ˢ S).filter (· ∈ F) = F := by
    ext e
    simp only [mem_filter, mem_product]
    exact ⟨And.right, fun he => ⟨h e he, he⟩⟩
  conv_lhs => rw [← eq, ← sum_boole, sum_product]
  simp

private lemma pairsCount (A : Finset ℝ) :
    (A.card : ℝ)^2 - A.card =
      2 * ∑ c ∈ A, ((A.filter fun y => c < y).card : ℝ) := by
  induction A using Finset.induction_on_min with
  | empty => simp
  | insert a A lt ih =>
    have ha : a ∉ A := fun h => (lt a h).false
    have hall : A.filter (fun y => a < y) = A := filter_true_of_mem lt
    rw [card_insert_of_notMem ha, sum_insert ha]
    simp only [filter_insert, lt_irrefl, if_false, hall, Nat.cast_add, Nat.cast_one]
    have eq : (∑ c ∈ A, (↑(if c < a then insert a (A.filter fun y => c < y)
        else A.filter fun y => c < y).card : ℝ)) =
        ∑ c ∈ A, ((A.filter fun y => c < y).card : ℝ) := by
      apply sum_congr rfl
      intro c hc
      simp [(lt c hc).not_gt]
    rw [eq]
    linarith only [ih]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H2_R2_H1_R1.H1 := by
  classical
  intro δ hd
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  refine ⟨δ^2 / 8, by positivity, N, ?_⟩
  intro n hn S hs E he many
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hdn : 2 < δ * n := by
    have := (div_lt_iff₀ hd).mp (hN.trans_le hn')
    linarith
  have np : 0 < (n : ℝ) := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hd.le h]
  have sz : (S.card : ℝ) ≤ n := by exact_mod_cast hs
  let A (x : ℝ) := S.filter fun y => (x,y) ∈ E
  let C (c : ℝ) := E.filter fun e => e.1 < c ∧ c < e.2
  let B (x c : ℝ) := S.filter fun y => (x,y) ∈ C c
  have total : (E.card : ℝ) = ∑ x ∈ S, ((A x).card : ℝ) :=
    rowCount S E fun e h => ⟨(he e h).1, (he e h).2.1⟩
  have cut (c : ℝ) : ((C c).card : ℝ) = ∑ x ∈ S, ((B x c).card : ℝ) :=
    rowCount S (C c) fun e h => by
      have hh := he e (mem_filter.mp h).1
      exact ⟨hh.1, hh.2.1⟩
  let t : ℝ := δ * n
  have row (x : ℝ) : (2*t-1) * (A x).card - t^2 ≤
      2 * ∑ c ∈ S, ((B x c).card : ℝ) := by
    have sub (c : ℝ) (hc : c ∈ A x) :
        (A x).filter (fun y => c < y) ⊆ B x c := by
      obtain ⟨_, hxc⟩ := mem_filter.mp hc
      intro y hy
      obtain ⟨hyA, hcy⟩ := mem_filter.mp hy
      obtain ⟨hyS, hxy⟩ := mem_filter.mp hyA
      exact mem_filter.mpr ⟨hyS, mem_filter.mpr ⟨hxy, (he (x,c) hxc).2.2, hcy⟩⟩
    have le : (∑ c ∈ A x, (((A x).filter fun y => c < y).card : ℝ)) ≤
        ∑ c ∈ S, ((B x c).card : ℝ) := by
      apply le_trans (sum_le_sum fun c hc => Nat.cast_le.mpr (card_le_card (sub c hc)))
      exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => by positivity
    nlinarith [pairsCount (A x), sq_nonneg ((A x).card - t)]
  by_contra! no
  have upper : (∑ c ∈ S, ((C c).card : ℝ)) ≤ S.card * (δ^2 / 8 * n^2) := by
    simpa using sum_le_sum (s := S) (fun c _ => (no c).le)
  have lower := sum_le_sum (s := S) (fun x _ => row x)
  simp only [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ← total] at lower
  rw [sum_comm] at lower
  simp_rw [← cut] at lower
  have ht : 2 < t := hdn
  have hmul := mul_le_mul_of_nonneg_left many (show 0 ≤ 2*t-1 by linarith)
  have hsq := mul_le_mul_of_nonneg_right sz (sq_nonneg t)
  have hub := mul_le_mul_of_nonneg_right sz (show 0 ≤ δ^2 / 8 * (n : ℝ)^2 by positivity)
  dsimp [t] at *
  nlinarith [mul_pos (show 0 < δ * n^2 by positivity) (show 0 < δ*n - 2 by linarith)]
