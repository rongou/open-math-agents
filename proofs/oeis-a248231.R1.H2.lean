import OMAReductions.R_oeis_a248231_R1
import Mathlib.Tactic

-- Golfed (shorter names) version of the original zeta-tail proof.
open OMA.S_oeis_a248231

namespace ZT

noncomputable def bd (c i : ℕ) : ℝ := 1/(2*(i : ℝ)*(i+1)+c)^2

lemma us (i : ℕ) (hi : 0 < i) : term i < bd 1 i - bd 1 (i+1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  apply sub_pos.mp
  unfold term bd
  push_cast
  field_simp
  ring_nf
  positivity

lemma lo (i : ℕ) : bd 2 i - bd 2 (i+1) ≤ term i := by
  apply sub_nonneg.mp
  unfold term bd
  push_cast
  field_simp
  ring_nf
  positivity

lemma bs (c k : ℕ) (hc : 1 ≤ c) :
    Summable (fun j : ℕ => bd c (k+j)) := by
  have p := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))
  apply Summable.of_nonneg_of_le (f := fun j : ℕ => 1/((j : ℝ)+1)^2)
  · intro j
    unfold bd
    positivity
  · intro j
    unfold bd
    push_cast
    apply one_div_le_one_div_of_le (by positivity)
    have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
    have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    gcongr
    nlinarith [sq_nonneg ((k : ℝ)+j)]
  · simpa using p

lemma te (c k : ℕ) (hc : 1 ≤ c) :
    HasSum (fun j : ℕ => bd c (k+j) - bd c (k+j+1)) (bd c k) := by
  let f (j : ℕ) := bd c (k+j)
  have hf : Summable f := bs c k hc
  have hg := (summable_nat_add_iff 1).mpr hf
  have total := hf.hasSum.sub hg.hasSum
  have he := hf.tsum_eq_zero_add
  have val : (∑' j, f j) - (∑' j, f (j+1)) = f 0 := by linarith
  rw [val] at total
  simpa [f, Nat.add_assoc] using total

lemma tb (k : ℕ) (hk : 0<k) : bd 2 k ≤ tail k ∧ tail k < bd 1 k := by
  have u := te 1 k (by decide)
  have l := te 2 k (by decide)
  have ts := (summable_nat_add_iff (k+1)).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1<5))
  have ht : Summable (fun j : ℕ => term (k+j)) := by
    simpa [term, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, add_comm, add_left_comm,
      add_assoc] using ts
  constructor
  · rw [← l.tsum_eq, tail]
    exact l.summable.tsum_le_tsum (fun j => lo (k+j)) ht
  · rw [← u.tsum_eq, tail]
    exact Summable.tsum_lt_tsum (fun j => (us (k+j) (by omega)).le)
      (i := 0) (us (k+0) (by omega)) ht u.summable

lemma co (n k : ℕ) (hn : 1<n) : proposal n ≤ k ↔ n^2 ≤ 2*k*(k+1)+1 := by
  have hsub : 4 ≤ 2*n^2 := by
    have := Nat.pow_le_pow_left (show 2 ≤ n by omega) 2
    omega
  have h : proposal n ≤ k ↔ Nat.sqrt (2*n^2-4) < 2*k+1 := by unfold proposal; omega
  rw [h, Nat.sqrt_lt, show (2*k+1)*(2*k+1) = 2*(2*k*(k+1))+1 by ring]
  have gap : n^2 ≠ 2*k*(k+1)+2 := by
    have parity (v : ℕ) : ∃ u, v=2*u ∨ v=2*u+1 := ⟨v/2, by omega⟩
    intro he
    obtain ⟨u, rfl | rfl⟩ := parity n <;> obtain ⟨v, rfl | rfl⟩ := parity k <;>
      ring_nf at he <;> omega
  omega

lemma gd (n k : ℕ) (hn : 1<n) (hk : 0<k) :
    tail k < 1/(n : ℝ)^4 ↔ n^2 ≤ 2*k*(k+1)+1 := by
  obtain ⟨hl, hu⟩ := tb k hk
  rw [show (n : ℝ)^4 = ((n : ℝ)^2)^2 by ring]
  constructor
  · intro h
    by_contra! hh
    have ha : 2*(k : ℝ)*(k+1)+2 ≤ (n : ℝ)^2 := by
      exact_mod_cast (show 2*k*(k+1)+2 ≤ n^2 by omega)
    have hi : 1/((n : ℝ)^2)^2 ≤ bd 2 k := by
      unfold bd
      apply one_div_le_one_div_of_le (by positivity)
      norm_num
      gcongr
    linarith
  · intro h
    have ha : (n : ℝ)^2 ≤ 2*(k : ℝ)*(k+1)+1 := by exact_mod_cast h
    apply lt_of_lt_of_le hu
    unfold bd
    apply one_div_le_one_div_of_le (by positivity)
    norm_num
    gcongr

end ZT

open ZT

theorem N5Wrap_oeis_a248231.rootMain : type_of% @OMA.S_oeis_a248231.main := by
  intro n hn
  have hp : 0 < proposal n := by
    by_contra! hz
    have h := (co n 0 hn).mp hz
    have h2 := Nat.pow_le_pow_left (show 2 ≤ n by omega) 2
    omega
  exact ⟨⟨hp, (gd n _ hn hp).mpr ((co n _ hn).mp le_rfl)⟩,
    fun k hk => (co n k hn).mpr ((gd n k hn hk.1).mp hk.2)⟩

theorem OMA.solution : OMA.R_oeis_a248231_R1.H2 := by
  intro n hn m hm
  exact (N5Wrap_oeis_a248231.rootMain n hn).2 hm
