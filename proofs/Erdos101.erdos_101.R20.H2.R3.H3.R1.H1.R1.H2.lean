import OMAReductions.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H1_R1
import Mathlib.Algebra.Order.Chebyshev

-- Reused by lts-wiki: OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H1_R1.H2 states the same proposition as OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H1_R2.H2,
-- solved in proofs/Erdos101.erdos_101.R20.H2.R3.H3.R1.H1.R2.H2.lean (LTS c09ffbc). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos101.erdos_101.R20.H2.R3.H3.R1.H1.R2.H2.lean (via LTS Wiki)

open Finset

private lemma ordered_pairs {β : Type} (B : Finset β) (y : β → ℝ)
    (hy : Set.InjOn y (B : Set β)) :
    B.card ^ 2 ≤ B.card + 2 * ∑ a ∈ B, (B.filter fun b => y b < y a).card := by
  classical
  let w (a b : β) : ℕ := if y b < y a then 1 else 0
  have per (a) (ha : a ∈ B) (b) (hb : b ∈ B) :
      1 ≤ (if a = b then 1 else 0) + w a b + w b a := by
    rcases lt_trichotomy (y a) (y b) with h | h | h
    · simp [w, h, h.asymm]
    · simp [hy ha hb h, w]
    · simp [w, h, h.asymm]
  have bound := sum_le_sum fun a ha => sum_le_sum fun b hb => per a ha b hb
  simp only [sum_add_distrib] at bound
  rw [sum_comm (f := fun a b => w b a)] at bound
  simpa [w, sum_boole, sq, two_mul, add_assoc] using bound

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H1_R1.H2 := by
  classical
  intro c hc
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / c)
  refine ⟨c ^ 2 / 4, by positivity, N, ?_⟩
  intro α β V x A e hn hx hd he hs
  let B (u : α) := A.filter fun a => (e a).1 = u
  let C (t : ℝ) := A.filter fun a => x (e a).1 < t ∧ t < x (e a).2
  let W (a : β) := V.filter fun v => x (e a).1 < x v ∧ x v < x (e a).2
  have maps : (A : Set β).MapsTo (fun a => (e a).1) V := fun a ha => (hs a ha).1
  have total : A.card = ∑ u ∈ V, (B u).card := card_eq_sum_card_fiberwise maps
  have inj (u) : Set.InjOn (fun a => x (e a).2) (B u : Set β) := by
    intro a ha b hb hab
    obtain ⟨ha, hua⟩ := mem_filter.mp ha
    obtain ⟨hb, hub⟩ := mem_filter.mp hb
    exact he ha hb (Prod.ext (hua.trans hub.symm) (hx (hs a ha).2.1 (hs b hb).2.1 hab))
  have localBound (u) : (B u).card ^ 2 ≤ (B u).card + 2 * ∑ a ∈ B u, (W a).card := by
    apply (ordered_pairs (B u) _ (inj u)).trans
    gcongr with a ha
    apply card_le_card_of_injOn (fun b => (e b).2)
    · intro b hb
      obtain ⟨hbu, hlt⟩ := mem_filter.mp hb
      obtain ⟨hbA, hleft⟩ := mem_filter.mp hbu
      apply mem_filter.mpr
      exact ⟨(hs b hbA).2.1, by rw [(mem_filter.mp ha).2, ← hleft]; exact (hs b hbA).2.2, hlt⟩
    · intro b hb d hd' eq
      exact inj u (mem_filter.mp hb).1 (mem_filter.mp hd').1 (congrArg x eq)
  have swap : ∑ a ∈ A, (W a).card = ∑ v ∈ V, (C (x v)).card := by
    simp only [W, C, card_filter]
    rw [sum_comm]
  have bound := sum_le_sum (s := V) fun u _ => localBound u
  simp only [sum_add_distrib, ← mul_sum] at bound
  rw [← total, show (∑ u ∈ V, ∑ a ∈ B u, (W a).card) = ∑ a ∈ A, (W a).card from
    sum_fiberwise_of_maps_to maps _, swap] at bound
  have cs : A.card ^ 2 ≤ V.card * ∑ u ∈ V, (B u).card ^ 2 := by
    rw [total]
    exact sq_sum_le_card_mul_sum_sq
  have allBound := cs.trans (Nat.mul_le_mul_left V.card bound)
  have realBound : (A.card : ℝ)^2 ≤ V.card * (A.card + 2 * ∑ v ∈ V, ((C (x v)).card : ℝ)) := by
    exact_mod_cast allBound
  by_contra! fail
  have small : (∑ v ∈ V, ((C (x v)).card : ℝ)) ≤ V.card * (c ^ 2 / 4 * (V.card : ℝ)^2) := by
    simpa using sum_le_sum (s := V) fun v _ => (fail (x v)).le
  have hn' : 2 / c < (V.card : ℝ) := hN.trans_le (by exact_mod_cast hn)
  have hcn := (div_lt_iff₀ hc).mp hn'
  have vn : 0 < (V.card : ℝ) := lt_trans (by positivity : 0 < 2 / c) hn'
  have big : 2 * (V.card : ℝ) < A.card := by nlinarith [mul_lt_mul_of_pos_right hcn vn]
  have posA : 0 < (A.card : ℝ) := by linarith
  have sqd := mul_self_le_mul_self (by positivity : 0 ≤ c * (V.card : ℝ)^2) hd
  nlinarith [mul_le_mul_of_nonneg_left small vn.le, mul_lt_mul_of_pos_right big posA]
