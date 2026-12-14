import OMAReductions.R_oeis_a014015_R1_H1_R1

/-!
Certify a finite upper bound for the twentieth denominator. A Taylor enclosure
for e is propagated through the twenty alternating greedy steps using exact
natural-number arithmetic; each step certifies that its floor is unambiguous.

The balanced Taylor blocks and interval machinery below adapt the accepted
A014015 R1 reduction by @Air-crypto:
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a014015.R1.lean
The bound at this new checkpoint uses a larger Taylor enclosure and the lower
remainder endpoint, rather than the upper endpoint used for the earlier lower
bound.
-/

namespace A014015Checkpoint20
open OMA.S_oeis_a014015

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

private def initial : Interval := initFrom (block 17 0)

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
  | 0, s => 0 < s.lo ∧ s.lo ≤ s.hi ∧ 0 < s.den ∧ s.den ≤ 2^1474759*s.lo
  | i+1, s => good s ∧ cert i s.next

private instance (i : ℕ) (s : Interval) : Decidable (cert i s) := by
  induction i generalizing s with
  | zero => exact inferInstanceAs (Decidable
      (0 < s.lo ∧ s.lo ≤ s.hi ∧ 0 < s.den ∧ s.den ≤ 2^1474759*s.lo))
  | succ i ih =>
    have := ih s.next
    exact inferInstanceAs (Decidable (good s ∧ cert i s.next))


set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem certificate : cert 20 initial := by decide +kernel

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


private theorem cover_pos (s : Interval) (n : ℕ)
    (hl : 0 < s.lo) (hd : 0 < s.den) (hc : Covers s (r n)) : 0 < r n := by
  have hl' : (0 : ℝ) < (s.lo : ℝ) := by exact_mod_cast hl
  have hd' : (0 : ℝ) < (s.den : ℝ) := by exact_mod_cast hd
  exact pos_of_mul_pos_right (hl'.trans_le hc.1) hd'.le

private theorem covered_floor (s : Interval) (n : ℕ) (hg : good s) (hc : Covers s (r n)) :
    a n = s.k := by
  obtain ⟨hlo,horder,hden,hk,hkle,hkl⟩ := hg
  have hpos := cover_pos s n hlo hden hc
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


private theorem finish_cert (i n : ℕ) (s : Interval)
    (hg : cert i s) (hc : Covers s (r n)) :
    a (n+i) ≤ 2^1474759 := by
  induction i generalizing n s with
  | zero =>
    obtain ⟨hl, _, hd, hp⟩ := hg
    have hr := cover_pos s n hl hd hc
    have hd' : (0 : ℝ) < s.den := by exact_mod_cast hd
    have hp' : (s.den : ℝ) ≤ (2 : ℝ)^1474759 * s.lo := by exact_mod_cast hp
    rw [Nat.add_zero]
    apply Nat.floor_le_of_le
    rw [Nat.cast_pow, Nat.cast_ofNat]
    apply (div_le_iff₀ hr).2
    apply (mul_le_mul_iff_right₀ hd').1
    have hmul := mul_le_mul_of_nonneg_left hc.1
      (show (0 : ℝ) ≤ 2^1474759 by positivity)
    rw [mul_one, ← mul_assoc, mul_comm (s.den : ℝ) ((2 : ℝ)^1474759), mul_assoc]
    exact hp'.trans hmul
  | succ i ih =>
    obtain ⟨hgood, hstep⟩ := hg
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      ih (n+1) s.next hstep (cover_step s n hgood hc)

theorem checkpoint : a 20 ≤ 2^1474759 := by
  have top : good initial ∧ cert 19 initial.next := certificate
  have hc : Covers initial (r 0) :=
    initFrom_covers _ 131072 (by decide) (block_eq_linear 17 0) top.1.1
  simpa only [Nat.zero_add] using finish_cert 20 0 initial certificate hc

end A014015Checkpoint20

theorem OMA.solution : OMA.R_oeis_a014015_R1_H1_R1.H1 :=
  A014015Checkpoint20.checkpoint
