import OMAReductions.R_OeisA11545_conjecture1_R2
import Mathlib

/-!
# OeisA11545.conjecture1.R2.H1: the classical lower error bound for convergents

For an irrational real number `α` with continued fraction denominators `q_n`, every convergent
`p_n / q_n` satisfies `|α - p_n / q_n| = 1 / (q_n * (α_{n+1} q_n + q_{n-1}))`, where `α_{n+1}`
is the complete quotient. Since `α_{n+1} < a_{n+1} + 1` and `q_{n+1} = a_{n+1} q_n + q_{n-1}`,
this gives `|α - p_n / q_n| * q_n * (q_n + q_{n+1}) > 1`.

The proof works with `GenContFract.of α`: the error identity is Mathlib's `sub_convs_eq`;
the continuants are integers (induction on the recurrence) and adjacent ones satisfy the
determinant identity `SimpContFract.determinant`, so the reduced denominators of
`α.convergent n` and `α.convergent (n + 1)` are exactly the continuants `q_n` and `q_{n+1}`.
-/

namespace OMAProofA11545C1R2H1

open GenContFract

theorem not_term {α : ℝ} (hα : Irrational α) (n : ℕ) :
    ¬ (GenContFract.of α).TerminatedAt n := by
  intro h
  obtain ⟨q, hq⟩ := (GenContFract.terminates_iff_rat α).1 ⟨n, h⟩
  exact hα ⟨q, hq.symm⟩

theorem contsAux_int (α : ℝ) (n : ℕ) : ∃ a b a' b' : ℤ,
    (GenContFract.of α).contsAux n = ⟨(a : ℝ), (b : ℝ)⟩ ∧
    (GenContFract.of α).contsAux (n + 1) = ⟨(a' : ℝ), (b' : ℝ)⟩ := by
  induction n with
  | zero => exact ⟨1, 0, ⌊α⌋, 1, by simp [contsAux], by simp [contsAux, of_h_eq_floor]⟩
  | succ n ih =>
    obtain ⟨a, b, a', b', h0, h1⟩ := ih
    cases hs : (GenContFract.of α).s.get? n with
    | none =>
      have ht : (GenContFract.of α).TerminatedAt n := hs
      exact ⟨a', b', a', b', h1, by rw [contsAux_stable_step_of_terminated ht, h1]⟩
    | some gp =>
      obtain ⟨ha, z, hz⟩ := of_partNum_eq_one_and_exists_int_partDen_eq hs
      refine ⟨a', b', z * a' + a, z * b' + b, h1, ?_⟩
      rw [contsAux_recurrence hs h0 h1, ha, hz]
      push_cast
      ring_nf


theorem den_pos {α : ℝ} (hα : Irrational α) (n : ℕ) : (0 : ℝ) < (GenContFract.of α).dens n := by
  have h := succ_nth_fib_le_of_nth_den (v := α) (n := n) (Or.inr (not_term hα (n - 1)))
  have : (1 : ℝ) ≤ (Nat.fib (n + 1) : ℝ) := by exact_mod_cast Nat.fib_pos.2 (Nat.succ_pos n)
  linarith

theorem conv_den {α : ℝ} (hα : Irrational α) (n : ℕ) :
    ((α.convergent n).den : ℝ) = (GenContFract.of α).dens n ∧
    ((α.convergent (n + 1)).den : ℝ) = (GenContFract.of α).dens (n + 1) := by
  obtain ⟨A, B, A', B', h1, h2⟩ := contsAux_int α (n + 1)
  have hn : (GenContFract.of α).nums n = A := by
    rw [num_eq_conts_a, nth_cont_eq_succ_nth_contAux, h1]
  have hd : (GenContFract.of α).dens n = B := by
    rw [den_eq_conts_b, nth_cont_eq_succ_nth_contAux, h1]
  have hn' : (GenContFract.of α).nums (n + 1) = A' := by
    rw [num_eq_conts_a, nth_cont_eq_succ_nth_contAux, h2]
  have hd' : (GenContFract.of α).dens (n + 1) = B' := by
    rw [den_eq_conts_b, nth_cont_eq_succ_nth_contAux, h2]
  have det := (SimpContFract.of α).determinant (not_term hα n)
  change (GenContFract.of α).nums n * (GenContFract.of α).dens (n + 1) -
      (GenContFract.of α).dens n * (GenContFract.of α).nums (n + 1) = (-1) ^ (n + 1) at det
  rw [hn, hd, hn', hd'] at det
  have detZ : A * B' - B * A' = (-1) ^ (n + 1) := by exact_mod_cast det
  have hB : 0 < B := by
    have := den_pos hα n
    rw [hd] at this
    exact_mod_cast this
  have hB' : 0 < B' := by
    have := den_pos hα (n + 1)
    rw [hd'] at this
    exact_mod_cast this
  set s : ℤ := (-1) ^ (n + 1) with hs_def
  have hs : s * s = 1 := by rw [hs_def, ← mul_pow]; simp
  have hc : IsCoprime A B := ⟨s * B', -(s * A'), by linear_combination s * detZ + hs⟩
  have hc' : IsCoprime A' B' := ⟨-(s * B), s * A, by linear_combination s * detZ + hs⟩
  have hq : α.convergent n = (A : ℚ) / B := by
    have : ((α.convergent n : ℚ) : ℝ) = (A : ℝ) / (B : ℝ) := by
      rw [← Real.convs_eq_convergent]
      change (GenContFract.of α).nums n / (GenContFract.of α).dens n = _
      rw [hn, hd]
    exact_mod_cast this
  have hq' : α.convergent (n + 1) = (A' : ℚ) / B' := by
    have : ((α.convergent (n + 1) : ℚ) : ℝ) = (A' : ℝ) / (B' : ℝ) := by
      rw [← Real.convs_eq_convergent]
      change (GenContFract.of α).nums (n + 1) / (GenContFract.of α).dens (n + 1) = _
      rw [hn', hd']
    exact_mod_cast this
  have e1 : (((α.convergent n).den : ℤ) : ℝ) = (B : ℝ) := by
    rw [hq, Rat.den_div_eq_of_coprime hB (Int.isCoprime_iff_gcd_eq_one.mp hc)]
  have e2 : (((α.convergent (n + 1)).den : ℤ) : ℝ) = (B' : ℝ) := by
    rw [hq', Rat.den_div_eq_of_coprime hB' (Int.isCoprime_iff_gcd_eq_one.mp hc')]
  refine ⟨?_, ?_⟩
  · rw [hd, ← e1]; norm_cast
  · rw [hd', ← e2]; norm_cast

theorem key {α : ℝ} (hα : Irrational α) (n : ℕ) (hlt : ((α.convergent n : ℚ) : ℝ) < α) :
    1 ≤ (α - (α.convergent n : ℝ)) * ((GenContFract.of α).dens n *
      ((GenContFract.of α).dens n + (GenContFract.of α).dens (n + 1))) := by
  have hnt := not_term hα n
  have hne : IntFractPair.stream α (n + 1) ≠ none :=
    (not_congr of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none).1 hnt
  obtain ⟨ifs, hifs⟩ := Option.ne_none_iff_exists'.1 hne
  obtain ⟨ifp, hifp, hfr, hof⟩ := IntFractPair.succ_nth_stream_eq_some_iff.1 hifs
  have hsub := sub_convs_eq hifp
  simp only [hfr, if_false] at hsub
  have hsget := get?_of_eq_some_of_succ_get?_intFractPair_stream hifs
  have hrec := contsAux_recurrence hsget rfl rfl
  have hd0 : (GenContFract.of α).dens n = ((GenContFract.of α).contsAux (n + 1)).b := by
    rw [den_eq_conts_b, nth_cont_eq_succ_nth_contAux]
  have hd1 : (GenContFract.of α).dens (n + 1) =
      (ifs.b : ℝ) * ((GenContFract.of α).contsAux (n + 1)).b +
        1 * ((GenContFract.of α).contsAux n).b := by
    rw [den_eq_conts_b, nth_cont_eq_succ_nth_contAux, hrec]
  have hb : ifs.b = ⌊ifp.fr⁻¹⌋ := by rw [← hof]; rfl
  rw [← Real.convs_eq_convergent] at hlt ⊢
  set B := ((GenContFract.of α).contsAux (n + 1)).b with hB_def
  set pB := ((GenContFract.of α).contsAux n).b with hpB_def
  set x := ifp.fr⁻¹ with hx_def
  have hBpos : 0 < B := by rw [← hd0]; exact den_pos hα n
  have hpB : 0 ≤ pB := zero_le_of_contsAux_b
  have hfr0 : 0 < ifp.fr := lt_of_le_of_ne (IntFractPair.nth_stream_fr_nonneg hifp) (Ne.symm hfr)
  have hx : 0 < x := inv_pos.2 hfr0
  have hxl : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  have hD : 0 < B * (x * B + pB) := by positivity
  have habs : |α - (GenContFract.of α).convs n| = 1 / (B * (x * B + pB)) := by
    rw [hsub, abs_div, abs_neg_one_pow, abs_of_pos hD]
  have hpos : 0 < α - (GenContFract.of α).convs n := sub_pos.2 hlt
  rw [← abs_of_pos hpos, habs, hd0, hd1, hb, div_mul_eq_mul_div, one_mul, le_div_iff₀ hD, one_mul]
  have h3 := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hxl hBpos) hBpos
  nlinarith

end OMAProofA11545C1R2H1

theorem OMA.solution : OMA.R_OeisA11545_conjecture1_R2.H1 := by
  intro α hα j q hlt
  show 1 ≤ (α - (α.convergent j : ℝ)) *
    (((α.convergent j).den * ((α.convergent j).den + (α.convergent (j + 1)).den) : ℕ) : ℝ)
  obtain ⟨e1, e2⟩ := OMAProofA11545C1R2H1.conv_den hα j
  have := OMAProofA11545C1R2H1.key hα j hlt
  push_cast
  rw [e1, e2]
  exact this
