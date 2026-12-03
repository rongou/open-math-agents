import OMAStatements.S_oeis_a014015
import Mathlib

/-!
The alternating greedy remainders are positive and the normalized logarithms
are monotone. A balanced, exact Taylor enclosure for exp(1) and 18 interval
updates certify normalLog(18) > 0.97486. The remaining hypotheses establish the
upper bound and eliminate equality at the upper endpoint.
-/

namespace A014015

/-- Balanced factorial blocks. The first value is the product of the entries
and the second is the numerator added by iterating the exponential recursion. -/
private def block : ℕ → ℕ → ℕ × ℕ
  | 0, lo => (lo+1,1)
  | h+1, lo =>
    let left := block h lo
    let right := block h (lo+2^h)
    (left.1*right.1,left.2*right.1+right.2)

private structure Interval where
  lo : ℕ
  hi : ℕ
  den : ℕ
  deriving DecidableEq

private def initFrom (b : ℕ × ℕ) : Interval :=
  let p := b.1+b.2
  ⟨p-1-2*b.1, p+1-2*b.1, b.1⟩

private def initial : Interval := initFrom (block 15 0)

private def Interval.k (s : Interval) := s.den/s.hi

private def Interval.next (s : Interval) : Interval :=
  let k := s.k
  ⟨s.den-k*s.hi, s.den-k*s.lo, s.den*k⟩

private def good (s : Interval) : Prop :=
  0 < s.lo ∧ s.lo ≤ s.hi ∧ 0 < s.den ∧ 0 < s.k ∧ s.k*s.hi ≤ s.den ∧
  s.den < (s.k+1)*s.lo

private instance (s : Interval) : Decidable (good s) := inferInstanceAs
  (Decidable (0 < s.lo ∧ s.lo ≤ s.hi ∧ 0 < s.den ∧ 0 < s.k ∧ s.k*s.hi ≤ s.den ∧
    s.den < (s.k+1)*s.lo))

private def cert : ℕ → Interval → Prop
  | 0, s => 0 < s.lo ∧ s.lo ≤ s.hi ∧ 0 < s.den ∧ 2^368687*s.hi ≤ s.den
  | i+1, s => good s ∧ cert i s.next

private instance (i : ℕ) (s : Interval) : Decidable (cert i s) := by
  induction i generalizing s with
  | zero => exact inferInstanceAs (Decidable
      (0 < s.lo ∧ s.lo ≤ s.hi ∧ 0 < s.den ∧ 2^368687*s.hi ≤ s.den))
  | succ i ih =>
    have := ih s.next
    exact inferInstanceAs (Decidable (good s ∧ cert i s.next))

set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
theorem certificate : cert 18 initial := by decide +kernel


private def linearBlock (lo : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | n+1 =>
      let data := linearBlock lo n
      (data.1*(lo+n+1), data.2*(lo+n+1)+1)

private theorem linearBlock_append (lo n m : ℕ) :
    linearBlock lo (n+m) =
      ((linearBlock lo n).1 * (linearBlock (lo+n) m).1,
        (linearBlock lo n).2 * (linearBlock (lo+n) m).1 + (linearBlock (lo+n) m).2) := by
  induction m with
  | zero => simp [linearBlock]
  | succ m ih =>
    rw [Nat.add_succ, linearBlock, linearBlock, ih]
    simp only [Nat.add_assoc]
    congr 1 <;> ring

private theorem block_eq_linear (h lo : ℕ) : block h lo = linearBlock lo (2^h) := by
  induction h generalizing lo with
  | zero => simp [block,linearBlock]
  | succ h ih =>
    rw [pow_succ, mul_two, linearBlock_append]
    simp [block,ih]

private theorem blockFactorial (n : ℕ) : (linearBlock 0 n).1 = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp [linearBlock,ih,Nat.factorial_succ,Nat.mul_comm]

private def taylorNum (n : ℕ) := (linearBlock 0 n).1+(linearBlock 0 n).2

private theorem taylor_eq (n : ℕ) :
    (taylorNum n : ℝ) / n.factorial =
      ∑ j ∈ Finset.range (n+1), (1:ℝ)/j.factorial := by
  have hrec (n : ℕ) : taylorNum (n+1) = taylorNum n*(n+1)+1 := by
    simp [taylorNum,linearBlock]
    ring
  induction n with
  | zero => simp [taylorNum,linearBlock]
  | succ n ih =>
    rw [hrec, Finset.sum_range_succ, ← ih, Nat.factorial_succ]
    push_cast
    field_simp [show (n.factorial : ℝ) ≠ 0 by positivity,show (n:ℝ)+1 ≠ 0 by positivity]

private theorem taylor_lt_exp (n : ℕ) : (taylorNum n : ℝ) / n.factorial < Real.exp 1 := by
  have hs : HasSum (fun n : ℕ => (1:ℝ)/n.factorial) (Real.exp 1) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa using NormedSpace.expSeries_div_hasSum_exp (1:ℝ)
  rw [taylor_eq]
  have hle : (∑ j ∈ Finset.range (n+2), (1:ℝ)/j.factorial) ≤ Real.exp 1 := by
    rw [← hs.tsum_eq]
    exact hs.summable.sum_le_tsum _ (fun j _ => by positivity)
  rw [Finset.sum_range_succ] at hle
  have : 0 < (1:ℝ)/(n+1).factorial := by positivity
  linarith

private theorem exp_lt_taylor (n : ℕ) (hn : 2 ≤ n) :
    Real.exp 1 < ((taylorNum n : ℝ)+1) / n.factorial := by
  have h := Real.exp_bound' (n := n+1) (by norm_num : (0:ℝ) ≤ 1) (by rfl)
    (Nat.succ_pos n)
  simp only [one_pow,one_mul] at h
  rw [← taylor_eq n,Nat.factorial_succ] at h
  push_cast at h
  have hc : (0:ℝ) < n.factorial := by positivity
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1<n by omega)
  have hn0 : (0:ℝ) < (n:ℝ)+1 := by positivity
  have hh : (n+1+1:ℝ) / (((n:ℝ)+1) * n.factorial * ((n:ℝ)+1)) <
      1/(n.factorial:ℝ) := by
    apply (div_lt_div_iff₀ (by positivity) hc).2
    have hpoly : (n:ℝ)+1+1 < ((n:ℝ)+1)^2 := by nlinarith [sq_nonneg (n:ℝ)]
    have hz := mul_lt_mul_of_pos_right hpoly hc
    nlinarith only [hz]
  have hh' := add_lt_add_right hh ((taylorNum n : ℝ)/n.factorial)
  exact h.trans_lt (by rwa [← add_div] at hh')

private theorem irrational_exp_one : Irrational (Real.exp 1) := by
  intro h
  obtain ⟨q,hq⟩ := h
  let n := q.den+2
  have hn : 2 ≤ n := by dsimp [n]; omega
  have hd : q.den ∣ n.factorial := Nat.dvd_factorial q.den_pos (by dsimp [n]; omega)
  obtain ⟨d,hd⟩ := hd
  have hf : (0:ℝ) < n.factorial := by positivity
  have hm : (Real.exp 1) * n.factorial = ((q.num*d : ℤ):ℝ) := by
    rw [← hq,Rat.cast_def,hd]
    push_cast
    field_simp
  have hl := (div_lt_iff₀ hf).1 (taylor_lt_exp n)
  have hu := (lt_div_iff₀ hf).1 (exp_lt_taylor n hn)
  rw [hm] at hl hu
  have ha : (taylorNum n : ℤ) < q.num*d := by exact_mod_cast hl
  have hb : q.num*d < (taylorNum n : ℤ)+1 := by exact_mod_cast hu
  omega

open OMA.S_oeis_a014015
open Filter

private theorem remainder_bounds (n : ℕ) : Irrational (r n) ∧ 0 < r n ∧ r n ≤ 1 := by
  induction n with
  | zero =>
    change Irrational (Real.exp 1 - 2) ∧ 0 < Real.exp 1 - 2 ∧ Real.exp 1 - 2 ≤ 1
    have hirr := irrational_exp_one.sub_intCast 2
    exact ⟨by simpa using hirr, by linarith [Real.exp_one_gt_two],
      by linarith [Real.exp_one_lt_three]⟩
  | succ n ih =>
    obtain ⟨hirr,hpos,hle⟩ := ih
    have hd := (Nat.one_le_floor_iff _).mpr ((le_div_iff₀ hpos).2 (by simpa))
    change 1 ≤ a n at hd
    have hdp : (0:ℝ) < a n := by exact_mod_cast (show 0 < a n by omega)
    have hlo : (a n : ℝ) ≤ 1/r n := Nat.floor_le (by positivity)
    have hneg : r n ≤ 1/(a n : ℝ) := by
      apply (le_div_iff₀ hdp).2
      have := (le_div_iff₀ hpos).1 hlo
      simpa [mul_comm] using this
    have hstep : Irrational (r (n+1)) := by
      simp only [r]
      change Irrational (1/(a n : ℝ) - r n)
      have hh := hirr.ratCast_sub (1 / (a n : ℚ))
      simpa using hh
    have hnew : 0 < r (n+1) := by
      have he : 0 ≤ r (n+1) := sub_nonneg.mpr hneg
      apply lt_of_le_of_ne he
      intro hz
      exact hstep ⟨0, by simp [← hz]⟩
    refine ⟨hstep,hnew,?_⟩
    have hd' : (1:ℝ) ≤ a n := by exact_mod_cast hd
    change 1/(a n : ℝ) - r n ≤ 1
    have hh : 1/(a n : ℝ) ≤ 1 := (div_le_iff₀ hdp).2 (by simpa)
    linarith

private theorem a_pos (n : ℕ) : 0 < a n := by
  obtain ⟨_,hpos,hle⟩ := remainder_bounds n
  have hd := (Nat.one_le_floor_iff _).mpr ((le_div_iff₀ hpos).2 (by simpa))
  exact hd

private theorem a_square_le (n : ℕ) : (a n)^2 ≤ a (n+1) := by
  have hpos := (remainder_bounds n).2.1
  have hnext := (remainder_bounds (n+1)).2.1
  have hdp : (0:ℝ) < a n := by exact_mod_cast a_pos n
  change (a n)^2 ≤ ⌊1/r (n+1)⌋₊
  apply (Nat.le_floor_iff (by positivity)).2
  push_cast
  apply (le_div_iff₀ hnext).2
  have hfloor : (1:ℝ)/r n < (a n : ℝ)+1 := Nat.lt_floor_add_one _
  have hlow : (1:ℝ)/((a n : ℝ)+1) < r n := by
    apply (div_lt_iff₀ (by positivity)).2
    simpa [mul_comm] using (div_lt_iff₀ hpos).1 hfloor
  have hu : r (n+1) ≤ (1:ℝ)/((a n : ℝ)*(a n : ℝ)) := by
    change 1/(a n : ℝ) - r n ≤ _
    calc
      1/(a n : ℝ) - r n ≤ 1/(a n : ℝ) - 1/((a n : ℝ)+1) := by linarith
      _ ≤ (1:ℝ)/((a n : ℝ)*(a n : ℝ)) := by
        field_simp
        nlinarith [sq_nonneg (a n : ℝ)]
  have hh := (le_div_iff₀ (mul_pos hdp hdp)).1 hu
  nlinarith only [hh]

private noncomputable def normalLog (n : ℕ) : ℝ := Real.log (a n : ℝ) / 2^n

theorem normalLog_mono : Monotone normalLog := by
  apply monotone_nat_of_le_succ
  intro n
  have hnext : (0:ℝ) < a (n+1) := by exact_mod_cast a_pos (n+1)
  have hn : (0:ℝ) < a n := by exact_mod_cast a_pos n
  have hcmp : (a n : ℝ)^2 ≤ a (n+1) := by exact_mod_cast a_square_le n
  have hlog := Real.log_le_log (by positivity : (0:ℝ)<(a n:ℝ)^2) hcmp
  rw [Real.log_pow] at hlog
  norm_num at hlog
  unfold normalLog
  rw [pow_succ]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [mul_le_mul_of_nonneg_right hlog (show (0:ℝ) ≤ 2^n by positivity)]

private def Covers (s : Interval) (x : ℝ) : Prop :=
  (s.lo : ℝ) ≤ (s.den : ℝ)*x ∧ (s.den : ℝ)*x ≤ (s.hi : ℝ)

private theorem initFrom_covers (b : ℕ × ℕ) (n : ℕ) (hn : 2 ≤ n)
    (hb : b = linearBlock 0 n) (hlo : 0 < (initFrom b).lo) :
    Covers (initFrom b) (r 0) := by
  let p := b.1+b.2
  change 0 < p-1-2*b.1 at hlo
  have h₁ : 1 ≤ p := by omega
  have h₂ : 2*b.1 ≤ p-1 := by omega
  have h₃ : 2*b.1 ≤ p+1 := by omega
  have hd : b.1 = n.factorial := by rw [hb,blockFactorial]
  have hp : p = taylorNum n := by simp [p,hb,taylorNum]
  have hpos : (0:ℝ) < b.1 := by rw [hd]; positivity
  have hlow : (p:ℝ) < Real.exp 1 * b.1 := (div_lt_iff₀ hpos).1 (by rw [hd,hp]; exact taylor_lt_exp _)
  have hhi : Real.exp 1 * b.1 < (p:ℝ)+1 := (lt_div_iff₀ hpos).1
    (by rw [hd,hp]; exact exp_lt_taylor _ hn)
  change ((p-1-2*b.1 : ℕ):ℝ) ≤ (b.1:ℝ)*(Real.exp 1-2) ∧
    (b.1:ℝ)*(Real.exp 1-2) ≤ ((p+1-2*b.1 : ℕ):ℝ)
  push_cast [Nat.cast_sub h₁, Nat.cast_sub h₂, Nat.cast_sub h₃]
  constructor <;> nlinarith only [hlow,hhi]

private theorem initial_covers : Covers initial (r 0) := by
  have top : good initial ∧ cert 17 initial.next := certificate
  exact initFrom_covers _ 32768 (by decide) (block_eq_linear 15 0) top.1.1

private theorem covered_floor (s : Interval) (n : ℕ) (hg : good s) (hc : Covers s (r n)) :
    a n = s.k := by
  obtain ⟨hlo,horder,hden,hk,hkle,hkl⟩ := hg
  have hpos := (remainder_bounds n).2.1
  have hd : (0:ℝ) < s.den := by exact_mod_cast hden
  have hk0 : (0:ℝ) ≤ s.k := by positivity
  have hcast₁ : (s.k:ℝ)*s.hi ≤ s.den := by exact_mod_cast hkle
  have hcast₂ : (s.den:ℝ) < ((s.k:ℝ)+1)*s.lo := by exact_mod_cast hkl
  apply (Nat.floor_eq_iff (by positivity : 0 ≤ (1:ℝ)/r n)).2
  constructor
  · apply (le_div_iff₀ hpos).2
    have hl := mul_le_mul_of_nonneg_left hc.2 hk0
    apply (mul_le_mul_iff_right₀ hd).1
    nlinarith only [hcast₁,hl]
  · apply (div_lt_iff₀ hpos).2
    have hu := mul_le_mul_of_nonneg_left hc.1 (by positivity : 0 ≤ (s.k:ℝ)+1)
    apply (mul_lt_mul_iff_right₀ hd).1
    nlinarith only [hcast₂,hu]

private theorem cover_step (s : Interval) (n : ℕ) (hg : good s) (hc : Covers s (r n)) :
    Covers s.next (r (n+1)) := by
  have hf := covered_floor s n hg hc
  obtain ⟨hlo,horder,hden,hk,hkle,hkl⟩ := hg
  have hh : s.k*s.lo ≤ s.den := (Nat.mul_le_mul_left _ horder).trans hkle
  have hkpos : (0:ℝ) < s.k := by exact_mod_cast hk
  have hdpos : (0:ℝ) < s.den := by exact_mod_cast hden
  change ((s.den-s.k*s.hi : ℕ):ℝ) ≤ (s.den*s.k : ℕ)*(1/(a n : ℝ)-r n) ∧
    (s.den*s.k : ℕ)*(1/(a n : ℝ)-r n) ≤ ((s.den-s.k*s.lo : ℕ):ℝ)
  rw [hf]
  push_cast [Nat.cast_sub hkle,Nat.cast_sub hh]
  have hcancel : (s.den:ℝ)*(s.k:ℝ)*(1/(s.k:ℝ)) = s.den := by field_simp
  simp only [mul_sub,hcancel]
  have h₁ := mul_le_mul_of_nonneg_left hc.1 hkpos.le
  have h₂ := mul_le_mul_of_nonneg_left hc.2 hkpos.le
  constructor <;> nlinarith only [h₁,h₂]

private theorem finish_cert (i n : ℕ) (s : Interval) (hg : cert i s) (hc : Covers s (r n)) :
    2^368687 ≤ a (n+i) := by
  induction i generalizing n s with
  | zero =>
    obtain ⟨hlo,horder,hden,hpow⟩ := hg
    have hn := (remainder_bounds n).2.1
    have hd : (0:ℝ) < s.den := by exact_mod_cast hden
    have hp : (2:ℝ)^368687*s.hi ≤ s.den := by exact_mod_cast hpow
    rw [Nat.add_zero]
    apply (Nat.le_floor_iff (by positivity : 0 ≤ (1:ℝ)/r n)).2
    rw [Nat.cast_pow, Nat.cast_ofNat]
    apply (le_div_iff₀ hn).2
    apply (mul_le_mul_iff_right₀ hd).1
    have hh := mul_le_mul_of_nonneg_left hc.2 (by positivity : (0:ℝ) ≤ 2^368687)
    nlinarith only [hh,hp]
  | succ i ih =>
    obtain ⟨h₁,h₂⟩ := hg
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih (n+1) s.next h₂ (cover_step s n h₁ hc)

/-- A certified lower bound beyond the leading digits quoted in the source. -/
theorem eventual_lower : ∀ n ≥ 18, (0.97486:ℝ) < normalLog n := by
  intro n hn
  have hd : 2^368687 ≤ a 18 := finish_cert 18 0 initial certificate initial_covers
  have hdc : (2:ℝ)^368687 ≤ a 18 := by exact_mod_cast hd
  have hlog := Real.log_le_log (by positivity : (0:ℝ)<(2:ℝ)^368687) hdc
  rw [Real.log_pow] at hlog
  have hlo : (0.97486:ℝ) < normalLog 18 := by
    unfold normalLog
    apply (lt_div_iff₀ (by positivity)).2
    norm_num only [Nat.cast_ofNat] at hlog
    norm_num only [show (2:ℝ)^18 = 262144 by norm_num]
    linarith only [hlog,Real.log_two_gt_d9]
  exact hlo.trans_le (normalLog_mono hn)


end A014015

namespace OMA.R_oeis_a014015_R1

open A014015 Filter OMA.S_oeis_a014015

/-- The normalized logarithms never exceed the conjectured upper endpoint. -/
def H1 : Prop :=
  ∀ n : ℕ, Real.log (a n : ℝ) / 2^n ≤ (0.9749:ℝ)

/-- Exclude convergence to the upper endpoint itself once boundedness holds. -/
def H2 : Prop :=
  ¬ Tendsto (fun n : ℕ => Real.log (a n : ℝ) / 2^n) atTop (nhds (0.9749:ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a014015.main := by
  intro hu hneq
  have hb : BddAbove (Set.range normalLog) := ⟨0.9749, Set.forall_mem_range.2 hu⟩
  let L := ⨆ n, normalLog n
  have hsup : L ≤ 0.9749 := ciSup_le hu
  have hlim : Tendsto normalLog atTop (nhds L) := tendsto_atTop_ciSup normalLog_mono hb
  have hstrict : L < 0.9749 := lt_of_le_of_ne hsup fun he => hneq (he ▸ hlim)
  refine ⟨L, ⟨?_, hstrict⟩, hlim⟩
  have h18 := eventual_lower 18 le_rfl
  exact (show (0.9748:ℝ) ≤ 0.97486 by norm_num).trans
    (h18.le.trans (le_ciSup hb 18))

/-- Both residual requirements are necessary as well as sufficient. -/
theorem necessary (h : ∃ L : ℝ, L ∈ Set.Ico (0.9748:ℝ) 0.9749 ∧
    Tendsto (fun n : ℕ => Real.log (a n : ℝ) / 2^n) atTop (nhds L)) : H1 ∧ H2 := by
  obtain ⟨L,hL,hlim⟩ := h
  constructor
  · intro n
    have hn : normalLog n ≤ L :=
      ge_of_tendsto hlim ((eventually_ge_atTop n).mono fun k hk => normalLog_mono hk)
    exact hn.trans hL.2.le
  · intro he
    exact hL.2.ne (tendsto_nhds_unique hlim he)

end OMA.R_oeis_a014015_R1
