import OMAReductions.R_oeis_a375890_R1

-- Step oeis-a375890.R1.H2 of reduction oeis-a375890.R1.
-- The body below is the ACCEPTED root proof proofs/oeis-a375890.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported OMAStatements.S_oeis_a375890, which the reduction imports); and its final theorem is renamed (OMA.solution -> oma_root_main_oeis_a375890).
-- The step is derived from the root proof in the tail after it. All credit for the proof goes
-- to its authors. Assembled by @poyih (Claude Code, claude-opus-5-5).

-- Problem: A375890, the greedy coprime bitwise-nested permutation
-- Upstream: statements/oeis-a375890.lean (OMA.S_oeis_a375890.main)
-- Credit: @wzwzwz9394
-- Background: @ordinarybob, PR #135665, on the role of large coprime
-- supermasks for this sequence. All lemmas below are proved in this file.

/-!
Suppose a positive integer is omitted. A short interval above a sufficiently
large power of two has a common coprime supermask at its upper endpoint
when the exponent is a multiple of a fixed factorial. This forces an entire
arithmetic progression of bit positions to correspond to omitted powers.

An upward step must start with all these positions clear. At the first
crossing of a suitably large power of two, filling a subset of the clear
positions produces a smaller fresh supermask. The estimates below show that
the subset can be chosen to give coprimality even at an even starting point.
-/

/- Cancellation for sparse binary digit sums modulo odd numbers. -/
open Finset
namespace Nest
noncomputable section

private theorem telescope (z : ℂ) (hu : ‖z‖ = 1) (k : ℕ) :
    ‖z ^ k - 1‖ ≤ (k : ℝ) * ‖z - 1‖ := by
  rw [← geom_sum_mul, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa [norm_pow, hu] using norm_sum_le (range k) (fun i => z^i)

private theorem digitalBound {b : ℕ} (hb : 2 ≤ b) (z : ℂ) (hu : ‖z‖ = 1)
    (a : ℝ) (_ha : 0 < a) (J : ℕ)
    (h : ∀ i < J, ‖z ^ (b^i) - 1‖ < a) (e : ℕ) (he : e < b ^ J) :
    ‖z ^ e - 1‖ ≤ J * ((b : ℝ) * a) := by
  induction J generalizing z e with
  | zero =>
    rw [pow_zero] at he
    simp [show e = 0 by omega]
  | succ J ih =>
    have he' : e / b < b^J := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < b)]
      rwa [pow_succ] at he
    have H := ih (z^b) (by simp [norm_pow, hu]) (by
      intro i hi
      rw [← pow_mul, ← pow_succ']
      exact h (i+1) (by omega)) (e/b) he'
    have h0 : ‖z-1‖ ≤ a := by simpa using (h 0 (by omega)).le
    have R : ‖z^(e%b) - 1‖ ≤ b * a :=
      (telescope z hu _).trans (mul_le_mul
        (by exact_mod_cast (Nat.mod_lt e (by omega : 0 < b)).le) h0
        (norm_nonneg _) (by positivity))
    have hEq : z^e - 1 = (z^b)^(e/b) * (z^(e%b) - 1) + ((z^b)^(e/b) - 1) := by
      rw [← pow_mul, mul_sub, ← pow_add, Nat.div_add_mod]
      ring
    rw [hEq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, norm_pow, hu, one_pow, one_pow, one_mul]
    push_cast
    linarith

private theorem rootAway {b d J : ℕ} (hb : 2 ≤ b) (hJ : 0 < J)
    (hd : 0 < d) (hsize : d ≤ 2 ^ J)
    {z : ℂ} (hz : z^d = 1) (hne : z ≠ 1) :
    ∃ i < J, 1 / ((b : ℝ) * J) ≤ ‖z ^ (b^i) - 1‖ := by
  by_contra! h
  have hu := Complex.norm_eq_one_of_pow_eq_one hz hd.ne'
  have hh : ∀ e ∈ range d, ‖1 - z^e‖ < 1 := by
    intro e he
    have hlt : e < b^J := (mem_range.mp he).trans_le (hsize.trans (Nat.pow_le_pow_left hb _))
    let a := 1 / ((b : ℝ) * J)
    have ha : 0 < a := by unfold a; positivity
    have h' : ∃ a' : ℝ, 0 < a' ∧ a' < a ∧ ∀ i < J, ‖z ^ (b^i) - 1‖ < a' := by
      let s := (range J).image (fun i => ‖z ^ (b^i) - 1‖)
      have hs : s.Nonempty := (nonempty_range_iff.mpr hJ.ne').image _
      have hmax := max'_mem s hs
      obtain ⟨i, hi, hv⟩ := mem_image.mp hmax
      have hma : s.max' hs < a := hv ▸ h i (mem_range.mp hi)
      obtain ⟨u, hu1, hu2⟩ := exists_between hma
      exact ⟨u, lt_of_le_of_lt (hv ▸ norm_nonneg _) hu1,hu2, fun j hj =>
        lt_of_le_of_lt (le_max' s _ (mem_image_of_mem _ (mem_range.mpr hj))) hu1⟩
    obtain ⟨u, hup, hua, hm⟩ := h'
    rw [norm_sub_rev]
    refine (digitalBound hb z hu u hup J hm e hlt).trans_lt ?_
    dsimp [a] at hua
    rw [lt_div_iff₀ (by positivity)] at hua
    linarith
  have H := (norm_sum_le (range d) (fun i => 1 - z ^ i)).trans_lt
    (sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hd.ne') hh)
  rw [sum_sub_distrib, geom_sum_eq hne, hz] at H
  simp at H

private theorem factorLe {z : ℂ} (hu : ‖z‖ = 1) : ‖(1+z)/2‖ ≤ 1 := by
  rw [norm_div]
  have H := norm_add_le (1:ℂ) z
  norm_num [hu] at H ⊢
  linarith

private theorem factorSmall {z : ℂ} (hu : ‖z‖ = 1) {b J : ℕ}
    (hb : 2 ≤ b) (hJ : 0 < J) (hs : 1 / ((b : ℝ) * J) ≤ ‖z - 1‖) :
    ‖(1+z)/2‖ ≤ 1 - 1 / (8 * (b:ℝ)^2 * J^2) := by
  have H : ‖1+z‖^2 + ‖z-1‖^2 = 4 := by
    rw [norm_sub_rev, norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), hu, norm_one]
    ring
  have h2 := pow_le_pow_left₀ (by positivity) hs 2
  rw [div_pow, mul_pow, one_pow] at h2
  have h3 : 1 / (8 * (b:ℝ)^2 * J^2) = (1 / ((b:ℝ)^2 * J^2)) / 8 := by
    field_simp
  rw [h3, norm_div]
  rw [show ‖(2:ℂ)‖ = 2 by norm_num]
  nlinarith [sq_nonneg (‖1+z‖-2)]

private theorem repeatBlocks (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (J : ℕ) (v : ℝ) (hv : 0 ≤ v)
    (h : ∀ t : ℕ, ∏ i ∈ range J, f (t+i) ≤ v) (k t : ℕ) :
    ∏ i ∈ range (J*k), f (t+i) ≤ v^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,prod_range_add,pow_succ]
    simp only [← Nat.add_assoc]
    exact mul_le_mul ih (h _) (prod_nonneg (fun _ _ => hf _)) (pow_nonneg hv _)

private theorem halfBound (W : ℕ) (hw : 0 < W) :
    (1 - 1 / (W:ℝ)) ^ W ≤ (1:ℝ)/2 := by
  have h1 : 1 ≤ (W:ℝ) := by exact_mod_cast hw
  have hp : 0 ≤ 1 - 1 / (W:ℝ) := sub_nonneg.mpr (div_le_self (by norm_num) h1)
  have H : 2 ≤ (1 + 1 / (W:ℝ)) ^ W := by
    have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 1 / W by
      exact le_trans (by norm_num) (by positivity : (0:ℝ) ≤ 1 / W)) W
    rw [mul_one_div_cancel (by positivity : (W:ℝ) ≠ 0)] at h
    linarith
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left H (pow_nonneg hp W)).trans ?_
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg hp (by positivity)) (by nlinarith [sq_nonneg (1/(W:ℝ))])

def width (b J : ℕ) : ℕ := 8 * b^2 * J^2
def spanLen (b J : ℕ) : ℕ := J * width b J * (2*J)

private theorem waveBound {b d J : ℕ} (hb : 2 ≤ b) (hc : d.Coprime b)
    (hJ : 0 < J) (hd : 0 < d) (hsize : d ≤ 2^J)
    {z : ℂ} (hz : z^d = 1) (hne : z ≠ 1) :
    ‖∏ i ∈ range (spanLen b J), (1+z^(b^i))/2‖ ≤ ((1:ℝ)/2) ^ (2*J) := by
  let W := width b J
  have hw : 0 < W := by unfold W width; positivity
  have h0 : 0 ≤ 1-1/(W:ℝ) := by
    exact sub_nonneg.mpr (div_le_self (by norm_num) (by exact_mod_cast hw))
  let f := fun i : ℕ => ‖(1+z^(b^i))/2‖
  have hf (i) : 0 ≤ f i := norm_nonneg _
  have hu := Complex.norm_eq_one_of_pow_eq_one hz hd.ne'
  have h (t : ℕ) : ∏ i ∈ range J, f (t+i) ≤ 1 - 1/(W:ℝ) := by
    have hz' : (z^(b^t))^d = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]
    have hne' : z^(b^t) ≠ 1 := by
      intro he
      have : orderOf z ∣ 1 := (Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hz)
        (orderOf_dvd_of_pow_eq_one he)).trans (by rw [(hc.pow_right t).gcd_eq_one])
      exact hne (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one this))
    obtain ⟨i, hi, hfar⟩ := rootAway hb hJ hd hsize hz' hne'
    rw [← pow_mul, ← pow_add] at hfar
    rw [← mul_prod_erase _ _ (mem_range.mpr hi)]
    have hrest : ∏ u ∈ (range J).erase i, f (t+u) ≤ 1 := by
      apply prod_le_one
      · exact fun _ _ => hf _
      · intro u _
        exact factorLe (by rw [norm_pow,hu,one_pow])
    refine (mul_le_of_le_one_right (hf _) hrest).trans ?_
    unfold W width
    push_cast
    exact factorSmall (by rw [norm_pow,hu,one_pow]) hb hJ hfar
  rw [norm_prod]
  have H := repeatBlocks f hf (J*W) (1/2) (by norm_num) (fun t =>
    (repeatBlocks f hf J _ h0 h W t).trans (halfBound W hw)) (2*J) 0
  simpa only [zero_add, f, W, spanLen] using H

def dig (b : ℕ) (s : Finset ℕ) : ℕ := ∑ i ∈ s, b^i

theorem digitWeight (b r c u : ℕ) (z : ℂ) :
    (∑ s ∈ (range r).powerset, z^(c + u * dig b s)) =
    (2:ℂ)^r * z^c * ∏ i ∈ range r, (1+(z^u)^(b^i))/2 := by
  simp only [pow_add, pow_mul, dig, ← prod_pow_eq_pow_sum, ← mul_sum]
  rw [prod_div_distrib, prod_const,card_range,prod_one_add]
  field_simp


theorem equidist {b d J c u : ℕ} (hb : 2 ≤ b) (hc : d.Coprime b)
    (hcop : d.Coprime u) (hJ : 0 < J) (hd : 0 < d) (hsize : d ≤ 2^J) :
    let r := spanLen b J
    let S := (range r).powerset
    |(d:ℝ) * ((S.filter (fun s => d ∣ c + u * dig b s)).card : ℝ) - (2:ℝ)^r| ≤
      (2:ℝ)^r * (1/2)^J := by
  intro r S
  obtain ⟨z,hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z d := ⟨_,Complex.isPrimitiveRoot_exp d hd.ne'⟩
  let A := fun (j : ℕ) => ∑ s ∈ S, (z^j)^(c + u * dig b s)
  have ha (e : ℕ) : (∑ j ∈ range d, (z^j)^e) = if d ∣ e then (d:ℂ) else 0 := by
    have he (j : ℕ) : (z^j)^e = (z^e)^j := by rw [← pow_mul,mul_comm,pow_mul]
    simp_rw [he]
    split_ifs with h
    · rw [(hz.pow_eq_one_iff_dvd e).mpr h]
      simp
    · have h1 : z^e ≠ 1 := mt (hz.pow_eq_one_iff_dvd e).mp h
      rw [geom_sum_eq h1, ← pow_mul, mul_comm, pow_mul, hz.pow_eq_one]
      simp
  have hsum : (∑ j ∈ range d, A j) =
      (d:ℂ) * ((S.filter (fun s => d ∣ c + u * dig b s)).card : ℂ) := by
    unfold A
    rw [sum_comm]
    simp_rw [ha]
    rw [← sum_boole, mul_sum]
    exact sum_congr rfl (fun s _ => by split_ifs <;> simp)
  have hzero : A 0 = (2:ℂ)^r := by simp [A,S]
  have hbound (j : ℕ) (hj : j ∈ (range d).erase 0) :
      ‖A j‖ ≤ (2:ℝ)^r * (1/2)^(2*J) := by
    obtain ⟨hj0,hj'⟩ := mem_erase.mp hj
    have hu : (z^j)^d = 1 := by rw [← pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow]
    have hu' : ((z^j)^u)^d = 1 := by rw [← pow_mul,mul_comm,pow_mul,hu,one_pow]
    have hn : (z^j)^u ≠ 1 := by
      intro he
      rw [← pow_mul,hz.pow_eq_one_iff_dvd] at he
      have hjd := hcop.dvd_of_dvd_mul_right he
      exact (Nat.not_le_of_gt (mem_range.mp hj')) (Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hjd)
    have ht := waveBound hb hc hJ hd hsize hu' hn
    unfold A S
    rw [digitWeight, norm_mul, norm_mul, norm_pow, norm_pow (z^j),
      Complex.norm_eq_one_of_pow_eq_one hu hd.ne', one_pow, mul_one,
      show ‖(2:ℂ)‖ = 2 by norm_num]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  have herr := norm_sum_le_of_le _ hbound
  rw [sum_erase_eq_sub (mem_range.mpr hd), hsum,hzero, sum_const,nsmul_eq_mul] at herr
  have hcast : ‖(d:ℂ) * ((S.filter (fun s => d ∣ c + u * dig b s)).card : ℂ) - (2:ℂ)^r‖ =
      |(d:ℝ) * ((S.filter (fun s => d ∣ c + u * dig b s)).card : ℝ) - (2:ℝ)^r| := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast
    rfl
  rw [hcast] at herr
  have hcard : (((range d).erase 0).card:ℝ) ≤ (2:ℝ)^J := by
    exact_mod_cast (card_le_card (erase_subset 0 (range d))).trans ((card_range d).le.trans hsize)
  refine herr.trans ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_)
  rw [show 2*J = J+J by omega,pow_add]
  exact le_of_eq (by field_simp; rw [← mul_pow]; norm_num)
end
end Nest

/- An elementary sieve obtained by removing one prime at a time. -/
open Finset
namespace Nest
noncomputable section

def factor (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 - 1 / (p : ℝ))
def cost (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 + 2 / (p : ℝ))

theorem factor_est (P : Finset ℕ) (hp : ∀ p ∈ P, 2 ≤ p) :
    1 / ((P.card:ℝ)+1) ≤ factor P ∧ cost P ≤ ((P.card:ℝ)+1)^2 := by
  induction P using Finset.induction_on_max with
  | empty => simp [cost,factor]
  | insert p P hm ih =>
    have hnot : p ∉ P := fun h => (hm p h).false
    have hp' (q) (hq : q ∈ P) : 2 ≤ q := hp q (mem_insert_of_mem hq)
    have h2 := hp p (mem_insert_self _ _)
    have hcard := card_le_card (show P ⊆ Ico 2 p from fun q hq => mem_Ico.mpr ⟨hp' q hq, hm q hq⟩)
    rw [Nat.card_Ico] at hcard
    have h3 : (P.card:ℝ) + 2 ≤ p := by exact_mod_cast (show P.card+2 ≤ p by omega)
    obtain ⟨ha,hc⟩ := ih hp'
    have hpp : 0 < (p:ℝ) := by positivity
    have h4 : 0 ≤ 1 - 1 / (p:ℝ) :=
      sub_nonneg.mpr (div_le_self (by norm_num) (by linarith))
    rw [card_insert_of_notMem hnot]
    simp only [Nat.cast_add,Nat.cast_one,show (P.card:ℝ)+1+1=P.card+2 by ring]
    unfold factor cost
    rw [prod_insert hnot,prod_insert hnot]
    constructor
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left ha h4)
      field_simp
      linarith
    · refine le_trans (mul_le_mul_of_nonneg_left hc (by positivity)) ?_
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) P.card)]

def survivors {ι : Type} (S : Finset ι) (D : ι → ℕ) (P : Finset ℕ) (d : ℕ) :=
  S.filter (fun s => d ∣ D s ∧ ∀ p ∈ P, ¬ p ∣ D s)

private theorem splitSurv {ι : Type} (S : Finset ι) (D : ι → ℕ) (P : Finset ℕ)
    {d p : ℕ} (hc : d.Coprime p) :
    (survivors S D (insert p P) d).card + (survivors S D P (d*p)).card =
      (survivors S D P d).card := by
  have h := card_filter_add_card_filter_not (s:=survivors S D P d) (fun s => p ∣ D s)
  rw [add_comm] at h
  convert h using 2
  · apply congrArg Finset.card
    ext s
    simp [survivors]
    tauto
  · apply congrArg Finset.card
    ext s
    have hdp : d*p ∣ D s ↔ d ∣ D s ∧ p ∣ D s :=
      ⟨fun h => ⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩, fun h =>
        hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    simp [survivors,hdp]
    tauto

theorem sieve {ι : Type} (S : Finset ι) (D : ι → ℕ) (R J : ℕ) (hR : 0 < R)
    (hw : ∀ d : ℕ, 0 < d → Odd d → d ≤ 2^J →
      |(d:ℝ) * ((S.filter (fun s => d ∣ D s)).card:ℝ) - (S.card:ℝ)| ≤
          (S.card:ℝ) * (1/2)^J)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p ∧ Odd p ∧ p ≤ R)
    (k d : ℕ) (hk : k ≤ J) (hd : 0 < d) (ho : Odd d)
    (hb : d * R^k ≤ 2^J) (hc : ∀ p ∈ P, d.Coprime p) :
    |(d:ℝ) * ((survivors S D P d).card:ℝ) - (S.card:ℝ) * factor P| ≤
      (S.card:ℝ) * 2 * (1/2)^k * cost P := by
  induction P using Finset.induction_on generalizing d k with
  | empty =>
    have hl := hw d hd ho ((Nat.le_mul_of_pos_right d (pow_pos hR k)).trans hb)
    have hx : (1/2:ℝ)^J ≤ (1/2)^k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    simp only [survivors,Finset.notMem_empty,IsEmpty.forall_iff,implies_true,and_true,
      factor,cost,prod_empty,mul_one]
    exact hl.trans (mul_le_mul (by linarith [Nat.cast_nonneg (α:=ℝ) S.card]) hx
      (by positivity) (by positivity))
  | @insert p P hn ih =>
    have hp' (q : ℕ) (hq : q ∈ P) := hp q (mem_insert_of_mem hq)
    have hc' (q : ℕ) (hq : q ∈ P) := hc q (mem_insert_of_mem hq)
    obtain ⟨hpr,hpo,hps⟩ := hp p (mem_insert_self _ _)
    have hpp : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
    have F := ih hp' k d hk hd ho hb hc'
    cases k with
    | zero =>
      have hl := hw d hd ho (by simpa using hb)
      have hl' : (1/2:ℝ)^J ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hsmall : (survivors S D (insert p P) d).card ≤
          (S.filter (fun s => d ∣ D s)).card := by
        apply card_le_card
        intro s hs
        exact mem_filter.mpr ⟨(mem_filter.mp hs).1,(mem_filter.mp hs).2.1⟩
      have hupper : (d:ℝ) * ((survivors S D (insert p P) d).card:ℝ) ≤ (S.card:ℝ) * 2 := by
        refine (mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hsmall) (by positivity)).trans ?_
        linarith [(abs_le.mp hl).2,mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg (α:=ℝ) S.card)]
      have hf1 : 0 ≤ factor (insert p P) := by
        exact prod_nonneg fun q hq => sub_nonneg.mpr (div_le_self (by norm_num)
          (by exact_mod_cast (hp q hq).1.one_le))
      have hf2 : factor (insert p P) ≤ 1 := by
        exact prod_le_one (fun q hq => sub_nonneg.mpr (div_le_self (by norm_num)
          (by exact_mod_cast (hp q hq).1.one_le))) (fun _ _ => sub_le_self _ (by positivity))
      have hca : 1 ≤ cost (insert p P) := one_le_prod (fun _ _ => le_add_of_nonneg_right (by positivity))
      rw [pow_zero,mul_one]
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hca)
      apply abs_le.mpr
      constructor
      · nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) d)
          (Nat.cast_nonneg (α:=ℝ) (survivors S D (insert p P) d).card)]
      · exact (sub_le_self _ (by positivity)).trans hupper
    | succ k =>
      have hp2 : ∀ q ∈ P, (d*p).Coprime q := by
        intro q hq
        exact (hc' q hq).mul_left ((Nat.coprime_primes hpr (hp' q hq).1).mpr
          (fun h => hn (h ▸ hq)))
      have hb2 : d*p*R^k ≤ 2^J := by
        rw [pow_succ',← mul_assoc] at hb
        exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hps)).trans hb
      have G := ih hp' k (d*p) (by omega) (Nat.mul_pos hd hpr.pos) (ho.mul hpo) hb2 hp2
      have hc2 : ((survivors S D (insert p P) d).card:ℝ) + (survivors S D P (d*p)).card =
          (survivors S D P d).card := by
        exact_mod_cast splitSurv S D P (hc p (mem_insert_self _ _))
      have he : (d:ℝ) * ((survivors S D (insert p P) d).card:ℝ) - S.card * factor (insert p P) =
          (d * ((survivors S D P d).card:ℝ) - S.card * factor P) -
          (↑(d*p) * ((survivors S D P (d*p)).card:ℝ) - S.card * factor P)/p := by
        unfold factor
        rw [prod_insert hn,← hc2]
        push_cast
        field_simp
        ring
      rw [he]
      refine (abs_sub _ _).trans ?_
      rw [abs_div,abs_of_pos hpp]
      refine (add_le_add F (div_le_div_of_nonneg_right G hpp.le)).trans ?_
      unfold cost
      rw [prod_insert hn,pow_succ]
      exact le_of_eq (by field_simp)

end
end Nest

/- Disjoint bit insertion and a counting bound for large prime factors. -/
open Finset
namespace Nest

theorem insPow {x i : ℕ} (hi : x.testBit i = false) :
    x + 2^i = x ||| 2^i := by
  let r := x % 2^(i+1)
  have hr : r < 2^(i+1) := Nat.mod_lt _ (by positivity)
  have ht : r < 2^i := by
    by_contra! h
    have he := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h hr
    simp [r,Nat.testBit_mod_two_pow,hi] at he
  have hv : r + 2^i < 2^(i+1) := by rw [pow_succ]; omega
  have h1 : r + 2^i = r ||| 2^i := by
    rw [add_comm, Nat.or_comm]
    simpa using Nat.two_pow_add_eq_or_of_lt ht 1
  generalize hx : x / 2^(i+1) = q
  have hx' : x = 2^(i+1)*q + r := by rw [← hx]; exact (Nat.div_add_mod _ _).symm
  calc
    x + 2^i = 2^(i+1)*q + (r+2^i) := by omega
    _ = 2^(i+1)*q ||| (r ||| 2^i) := by rw [Nat.two_pow_add_eq_or_of_lt hv, h1]
    _ = x ||| 2^i := by rw [← Nat.or_assoc, ← Nat.two_pow_add_eq_or_of_lt hr,← hx']

theorem insBit {x i : ℕ} (hi : x.testBit i = false) (j : ℕ) :
    (x+2^i).testBit j = true ↔ x.testBit j = true ∨ i = j := by
  rw [insPow hi]
  simp [Nat.testBit_or, Nat.testBit_two_pow]

theorem addBits {x : ℕ} {E : ℕ → ℕ} (he : Function.Injective E)
    (s : Finset ℕ) (h : ∀ i ∈ s, x.testBit (E i) = false) (j : ℕ) :
    (x+∑ i ∈ s, 2^(E i)).testBit j = true ↔
      x.testBit j = true ∨ ∃ i ∈ s, E i = j := by
  induction s using Finset.induction_on generalizing j with
  | empty => simp
  | @insert i s hn ih =>
    have h' : ∀ l ∈ s, x.testBit (E l) = false := fun l hl => h l (mem_insert_of_mem hl)
    have hv : (x+∑ l ∈ s, 2^(E l)).testBit (E i) = false := by
      by_contra! hh
      have hh' : (x+∑ l ∈ s, 2^(E l)).testBit (E i) = true := by simpa using hh
      rcases (ih h' (E i)).mp hh' with H | ⟨l,hl,e⟩
      · simp [h i (mem_insert_self _ _)] at H
      · exact hn (he e ▸ hl)
    rw [sum_insert hn, add_comm (2^E i), ← add_assoc,insBit hv,ih h']
    simp only [mem_insert]
    aesop

theorem digBits {L : ℕ} (hL : 0 < L) (s : Finset ℕ) (j : ℕ) :
    (dig (2^L) s).testBit j = true ↔ ∃ i ∈ s, L*i = j := by
  have H := addBits (x:=0) (E:=fun i => L*i)
    (fun i k h => Nat.eq_of_mul_eq_mul_left hL h) s (by simp) j
  simpa only [dig,zero_add,pow_mul,Nat.zero_testBit,Bool.false_eq_true,false_or] using H

theorem digInj {L : ℕ} (hL : 0 < L) : Function.Injective (dig (2^L)) := by
  intro s t he
  ext i
  have hh (s : Finset ℕ) : (dig (2^L) s).testBit (L*i) = true ↔ i ∈ s := by
    rw [digBits hL]
    simp [Nat.mul_left_cancel_iff hL]
  rw [← hh, he, hh]

theorem bits_lt {x h : ℕ} (hx : ∀ j : ℕ, x.testBit j = true → j < h) : x < 2^h := by
  have : x ≤ 2^h - 1 := Nat.le_of_testBit (by
    intro i hi
    simp [Nat.testBit_two_pow_sub_one,hx i hi])
  have h0 : 0 < 2^h := by positivity
  omega

theorem digLt {L k : ℕ} (hL : 0 < L) (s : Finset ℕ) (hs : s ⊆ range k) :
    dig (2^L) s < (2^L)^k := by
  rw [← pow_mul]
  apply bits_lt
  intro j hj
  obtain ⟨i,hi,rfl⟩ := (digBits hL s j).mp hj
  exact Nat.mul_lt_mul_of_pos_left (mem_range.mp (hs hi)) hL

theorem largePrime {L c u p k r : ℕ} (hL : 0 < L) (_hk : k ≤ r)
    (hp : (2^L)^k < p) (hu : p.Coprime u) :
    (((range r).powerset).filter (fun s => p ∣ c + u * dig (2^L) s)).card ≤ 2^(r-k) := by
  let f : Finset ℕ → Finset ℕ := fun s => s \ range k
  let S := ((range r).powerset).filter (fun s => p ∣ c + u * dig (2^L) s)
  have hf : Set.MapsTo f S (Ico k r).powerset := by
    intro s hs
    have hs' := mem_powerset.mp (mem_filter.mp hs).1
    apply mem_powerset.mpr
    intro i hi
    have h := mem_sdiff.mp hi
    exact mem_Ico.mpr ⟨Nat.le_of_not_gt (fun hh => h.2 (mem_range.mpr hh)),
      mem_range.mp (hs' h.1)⟩
  have hi : Set.InjOn f S := by
    intro s hs t ht he
    have H := (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hs).2).trans
      (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp ht).2).symm
    have H1 := Nat.ModEq.cancel_left_of_coprime hu.gcd_eq_one
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl c) H)
    have hd (s : Finset ℕ) : dig (2^L) s = dig (2^L) (s ∩ range k) + dig (2^L) (f s) :=
      (sum_inter_add_sum_sdiff _ _ _).symm
    rw [hd s,hd t,he] at H1
    have H2 := Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) H1
    have H3 := H2.eq_of_lt_of_lt ((digLt hL _ inter_subset_right).trans hp)
      ((digLt hL _ inter_subset_right).trans hp)
    have H4 := digInj hL H3
    ext j
    have h1 := Finset.ext_iff.mp H4 j
    have h2 := Finset.ext_iff.mp he j
    simp only [mem_inter, f, mem_sdiff] at h1 h2
    tauto
  have H := card_le_card_of_injOn f hf hi
  simpa only [card_powerset,Nat.card_Ico] using H

end Nest

/- A sparse digit sum giving coprimality with the starting integer. -/
open Finset
namespace Nest

def depth (L n : ℕ) : ℕ := L * (8*n) * (8*n)
def slots (L n : ℕ) : ℕ := spanLen (2^L) (depth L n)
def cap (L t n : ℕ) : ℕ := L * (t+1+slots L n)

private theorem pfbound {x H : ℕ} (hx : 0 < x) (hxH : x < 2^H) :
    x.primeFactors.card < H := by
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
  calc
    (2:ℕ)^x.primeFactors.card = ∏ _p ∈ x.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ x.primeFactors, p :=
      prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ x := Nat.le_of_dvd hx (Nat.prod_primeFactors_dvd x)
    _ < _ := hxH

private theorem positiveMargin {n : ℕ} (hn : 0 < n) :
    (2:ℝ)^n * (1/2)^(8*n) + 2 * (1/2)^(8*n) * ((2:ℝ)^n)^2 < 1 / (2:ℝ)^n := by
  let z := (2:ℝ)^n
  have hz : 2 ≤ z := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn
  have h0 : 0 < z := by positivity
  have hi : (1/2:ℝ)^(8*n) = 1/z^8 := by
    rw [mul_comm,pow_mul,div_pow,one_pow,div_pow,one_pow]
  rw [hi]
  change z * (1/z^8) + 2 * (1/z^8) * z^2 < 1/z
  field_simp
  have hh : 4 ≤ z^5 := by
    exact le_trans (by norm_num : (4:ℝ) ≤ 2^5) (pow_le_pow_left₀ (by norm_num) hz 5)
  nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg z),
    mul_le_mul_of_nonneg_left hh h0.le]

private theorem countSurvivors {n r : ℕ} (hn : 0 < n) (hr : 8*n ≤ r)
    {P : Finset ℕ} (hp : ∀ p ∈ P, 2 ≤ p) (hm : P.card + 1 ≤ 2^n)
    (G : ℕ) (hs : |(G:ℝ) - (2:ℝ)^r * factor P| ≤ (2:ℝ)^r * 2 * (1/2)^(8*n) * cost P) :
    2^n * 2^(r - 8*n) < G := by
  obtain ⟨hf,hc⟩ := factor_est P hp
  have hm' : (P.card:ℝ)+1 ≤ (2:ℝ)^n := by exact_mod_cast hm
  have hfa : 1/(2:ℝ)^n ≤ factor P :=
    (one_div_le_one_div_of_le (by positivity) hm').trans hf
  have hca := hc.trans (pow_le_pow_left₀ (by positivity) hm' 2)
  have he : (2:ℝ)^(r-8*n) = (2:ℝ)^r * (1/2)^(8*n) := by
    rw [div_pow,one_pow,one_div,pow_sub₀ _ (by norm_num) hr]
  suffices (2:ℝ)^n * 2^(r-8*n) < G by exact_mod_cast this
  rw [he]
  have hh := mul_lt_mul_of_pos_left (positiveMargin hn) (by positivity : 0 < (2:ℝ)^r)
  have h1 := mul_le_mul_of_nonneg_left hfa (by positivity : 0 ≤ (2:ℝ)^r)
  have h2 := mul_le_mul_of_nonneg_left hca
    (by positivity : 0 ≤ (2:ℝ)^r * 2 * (1/2)^(8*n))
  linarith [(abs_le.mp hs).1]

theorem cleanDigits {x L n t : ℕ} (hL : 0 < L) (hn : 0 < n) (ht : 0 < t)
    (hx : 0 < x) (hX : x < 2^(cap L t n)) (hbound : cap L t n ≤ 2^n) :
    ∃ s ⊆ range (slots L n),
      x.Coprime (1 + (2^L)^t + (2^L)^(t+1) * dig (2^L) s) := by
  let b := 2^L
  let J := depth L n
  let r := slots L n
  let R := b^(8*n)
  let u := b^(t+1)
  let c := 1 + b^t
  let S := (range r).powerset
  let D := fun s => c + u * dig b s
  let P := x.primeFactors.filter (fun p => Odd p ∧ p ≤ R)
  let Q := x.primeFactors.filter (fun p => R < p)
  have hbb : 2 ≤ b := Nat.one_lt_two_pow hL.ne'
  have hR : 0 < R := by unfold R; positivity
  have hJ : 0 < J := by unfold J depth; positivity
  have hK : 8*n ≤ J :=
    Nat.le_mul_of_pos_left _ (by positivity : 0 < L*(8*n))
  have hr : 8*n ≤ r := hK.trans (le_trans (Nat.le_mul_of_pos_right J
      (by unfold width; positivity : 0 < width b J))
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2*J)))
  have hp : ∀ p ∈ P, Nat.Prime p ∧ Odd p ∧ p ≤ R := by
    intro p h
    have hm := mem_filter.mp h
    exact ⟨Nat.prime_of_mem_primeFactors hm.1,hm.2⟩
  have hw : ∀ d : ℕ, 0 < d → Odd d → d ≤ 2^J →
      |(d:ℝ) * ((S.filter (fun s => d ∣ D s)).card:ℝ) - (S.card:ℝ)| ≤
          (S.card:ℝ) * (1/2)^J := by
    intro d hd ho hs
    have hc : d.Coprime b := (Nat.coprime_two_right.mpr ho).pow_right L
    have he := equidist (c:=c) hbb hc (hc.pow_right (t+1)) hJ hd hs
    have hcard : (S.card:ℝ) = 2^r := by simp [S]
    rw [hcard]
    exact he
  have hX' := lt_of_lt_of_le (pfbound hx hX) hbound
  have hsmall := sieve S D R J hR hw P hp (8*n) 1 hK (by decide) (by decide)
    (by simp only [R,b,J,depth,one_mul,←pow_mul];exact le_rfl) (by simp)
  have hcard : (S.card:ℝ) = 2^r := by simp [S]
  rw [hcard,Nat.cast_one,one_mul] at hsmall
  have hPc := card_le_card (filter_subset (fun p => Odd p ∧ p ≤ R) x.primeFactors)
  have hgood := countSurvivors hn hr (P:=P) (fun p hp' => (hp p hp').1.two_le)
    (by dsimp [P];omega) _ hsmall
  let Bad := fun p => S.filter (fun s => p ∣ D s)
  have hbad : (Q.biUnion Bad).card ≤ 2^n * 2^(r-8*n) := by
    refine card_biUnion_le.trans ?_
    have H : ∀ p ∈ Q, (Bad p).card ≤ 2^(r-8*n) := by
      intro p h
      have hp' := Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
      have hlt : R < p := (mem_filter.mp h).2
      have hr2 : 2 ≤ R := le_trans hbb (Nat.le_self_pow (by omega) b)
      have hp2 := Nat.coprime_two_right.mpr (hp'.odd_of_ne_two (by omega))
      exact largePrime (c:=c) hL hr hlt ((hp2.pow_right L).pow_right (t+1))
    have hQ : Q.card ≤ 2^n := (card_le_card (filter_subset _ _)).trans hX'.le
    exact (sum_le_sum H).trans (by simpa using Nat.mul_le_mul_right (2^(r-8*n)) hQ)
  obtain ⟨s,hs,hout⟩ := not_subset.mp (fun h =>
    (not_le_of_gt (lt_of_le_of_lt hbad hgood)) (card_le_card h))
  have hm := mem_filter.mp hs
  refine ⟨s,mem_powerset.mp hm.1,Nat.coprime_of_dvd ?_⟩
  intro p hpr hpx hpd
  have hpf := Nat.mem_primeFactors.mpr ⟨hpr,hpx,hx.ne'⟩
  by_cases hle : p ≤ R
  · by_cases h2 : p = 2
    · subst p
      have hbt : 2 ∣ b^t := dvd_pow (dvd_pow (dvd_refl 2) hL.ne') ht.ne'
      have hbu : 2 ∣ u := dvd_pow (dvd_pow (dvd_refl 2) hL.ne') (Nat.succ_ne_zero t)
      have h : 2 ∣ 1+b^t+u*dig b s := hpd
      have h' := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hbu (dig b s))).mpr h
      exact (by decide : ¬ 2 ∣ 1) ((Nat.dvd_add_iff_left hbt).mpr h')
    · exact hm.2.2 p (mem_filter.mpr ⟨hpf,hpr.odd_of_ne_two h2,hle⟩) hpd
  · exact hout (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hpf,lt_of_not_ge hle⟩,
      mem_filter.mpr ⟨hm.1,hpd⟩⟩)

end Nest

/- The resulting candidate lies strictly below the proposed crossing. -/
open Finset
namespace Nest

def Mask (x y : ℕ) : Prop := ∀ i, x.testBit i = true → y.testBit i = true

theorem Mask.le {x y : ℕ} (h : Mask x y) : x ≤ y := Nat.le_of_testBit h
theorem Mask.and_eq {x y : ℕ} (h : Mask x y) : x &&& y = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : x.testBit i = true
  · simp [hi,h i hi]
  · simp [hi]
theorem mask_of_and {x y : ℕ} (h : x &&& y = x) : Mask x y := by
  intro i hi
  have hh := congrArg (fun a : ℕ => a.testBit i) h
  simpa [Nat.testBit_and,hi] using hh

theorem bigCap {L : ℕ} (hL : 0 < L) (t M : ℕ) :
    ∃ n : ℕ, 0 < n ∧ cap L t n ≤ 2^n ∧ M < 2^(cap L t n) := by
  let C := cap L t 1
  have he := ((isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) 8
    (by norm_num : (1:ℝ)<2)).const_mul_left (C:ℝ)).eventuallyLE
  obtain ⟨n,hn,hg⟩ := (he.and (Filter.eventually_ge_atTop (M+1))).exists
  simp only [Real.norm_eq_abs] at hn
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)] at hn
  have hbound : C*n^8 ≤ 2^n := by exact_mod_cast hn
  have hn' : 0 < n := by omega
  have hslot : slots L n = slots L 1 * n^8 := by unfold slots spanLen width depth; ring
  refine ⟨n,hn',?_,?_⟩
  · refine le_trans ?_ hbound
    unfold C cap
    rw [hslot,mul_assoc L,add_mul]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.le_mul_of_pos_right _ (by positivity)) _)
  · have hj : n ≤ depth L n := by
      exact le_trans (by omega : n ≤ 8*n) (Nat.le_mul_of_pos_left _ (by positivity))
    have hr : n ≤ slots L n := by
      have hdp : 0 < depth L n := hn'.trans_le hj
      unfold slots spanLen width
      exact hj.trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans
        (Nat.le_mul_of_pos_right _ (by positivity)))
    have h : n ≤ cap L t n := (by omega : n ≤ t+1+slots L n).trans
      (Nat.le_mul_of_pos_left _ hL)
    exact lt_trans (by omega : M < cap L t n) Nat.lt_two_pow_self

theorem fresh {x L n t : ℕ} (hL : 0 < L) (hn : 0 < n) (ht : 0 < t)
    (hx : 0 < x) (hX : x < 2^(cap L t n)) (hbound : cap L t n ≤ 2^n)
    (hfree : ∀ i, t ≤ i → x.testBit (L*i) = false) :
    ∃ y, x < y ∧ y < 2^(cap L t n) ∧ y.Coprime x ∧ Mask x y ∧
      y.testBit (L*t) = true := by
  have hbt : L*t < cap L t n := by
    unfold cap
    exact Nat.mul_lt_mul_of_pos_left (by omega) hL
  have leX (j : ℕ) (hj : x.testBit j = true) : j < cap L t n := by
    by_contra! h
    rw [Nat.testBit_eq_false_of_lt (hX.trans_le (Nat.pow_le_pow_right (by decide) h))] at hj
    contradiction
  by_cases ho : Odd x
  · let y := x + 2^(L*t)
    have hy (j) : y.testBit j = true ↔ x.testBit j = true ∨ L*t = j :=
      insBit (hfree _ le_rfl) j
    refine ⟨y,Nat.lt_add_of_pos_right (by positivity),bits_lt ?_,?_,
      (fun j hj => (hy j).mpr (Or.inl hj)),(hy _).mpr (Or.inr rfl)⟩
    · intro j hj
      rcases (hy j).mp hj with h | rfl
      · exact leX j h
      · exact hbt
    · exact Nat.coprime_self_add_left.mpr
        ((Nat.coprime_two_left.mpr ho).pow_left _)
  obtain ⟨s,hs,hco⟩ := cleanDigits hL hn ht hx hX hbound
  let E := fun i => L*(t+1+i)
  let w := x + 1 + 2^(L*t)
  let y := w + ∑ i ∈ s, 2^E i
  have hE (i) : L*t < E i := Nat.mul_lt_mul_of_pos_left (by omega) hL
  have hpos : 0 < L*t := Nat.mul_pos hL ht
  have hz : x.testBit 0 = false := by simp [Nat.testBit_zero,← Nat.odd_iff,ho]
  have h1 (j) : (x+1).testBit j = true ↔ x.testBit j = true ∨ 0=j := by
    simpa using insBit hz j
  have h2 : (x+1).testBit (L*t) = false := by
    by_contra! h
    rcases (h1 _).mp (by simpa using h) with hh|hh
    · simp [hfree t le_rfl] at hh
    · omega
  have hw (j) : w.testBit j = true ↔ (x.testBit j = true ∨ 0=j) ∨ L*t=j :=
    (insBit h2 j).trans (or_congr (h1 j) Iff.rfl)
  have h3 (i) (_hi : i ∈ s) : w.testBit (E i) = false := by
    by_contra! h
    have hi := hE i
    rcases (hw _).mp (by simpa using h) with (hh|hh)|hh
    · rw [show E i=L*(t+1+i) from rfl,hfree _ (by omega)] at hh
      contradiction
    · omega
    · omega
  have hy (j) := addBits (E:=E) (fun i k h => by
    have := Nat.eq_of_mul_eq_mul_left hL h
    omega) s h3 j
  refine ⟨y,?_,bits_lt ?_,?_,(fun j hj => (hy j).mpr (Or.inl
      ((hw j).mpr (Or.inl (Or.inl hj))))),(hy _).mpr (Or.inl ((hw _).mpr (Or.inr rfl)))⟩
  · unfold y w
    have hpow : 0 < 2^(L*t) := by positivity
    omega
  · intro j hj
    rcases (hy j).mp hj with h | ⟨i,hi,rfl⟩
    · rcases (hw j).mp h with (h|h)|h
      · exact leX _ h
      · omega
      · omega
    · exact Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left (mem_range.mp (hs hi)) _) hL
  · have hEq : y = x + (1 + (2^L)^t + (2^L)^(t+1)*dig (2^L) s) := by
      unfold y w E dig
      simp_rw [mul_sum,← pow_add (2^L),pow_mul]
      ring
    rw [hEq,Nat.coprime_self_add_left]
    exact hco.symm

end Nest

/- The actual greedy walk and the consequences of an omitted value. -/
open Finset OMA.S_oeis_a375890
namespace Nest

private theorem lowBits {x h i : ℕ} (hx : x < 2^h) (he : x.testBit i = true) : i < h := by
  by_contra! hi
  rw [Nat.testBit_eq_false_of_lt (hx.trans_le (Nat.pow_le_pow_right (by decide) hi))] at he
  contradiction

private theorem peakBits {s k : ℕ} (hsk : s ≤ k) (i : ℕ) :
    (2^k+(2^s-1)).testBit i = true ↔ k=i ∨ i<s := by
  have h0 : 0 < 2^s := by positivity
  have h : 2^s-1 < 2^k := (by omega : 2^s - 1 < 2^s).trans_le (Nat.pow_le_pow_right (by decide) hsk)
  rw [show 2^k+(2^s-1)=2^k ||| (2^s-1) by simpa using Nat.two_pow_add_eq_or_of_lt h 1]
  simp [Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_two_pow_sub_one]

private theorem peakSmall {s k x : ℕ} (hsk : s ≤ k) (hx : x < 2^s) :
    Mask x (2^k+(2^s-1)) := fun i hi =>
  (peakBits hsk i).mpr (Or.inr (lowBits hx hi))

private theorem peakCoprime {s k x : ℕ} (hs : 0 < s) (hsk : s ≤ k)
    (hk : (2^s).factorial ∣ k) (hx : 0 < x) (hxl : x < 2^s) :
    (2^k+(2^s-1)).Coprime x := by
  apply Nat.coprime_comm.mpr
  apply Nat.coprime_of_dvd
  intro p hp hpx hpt
  have hbound := (Nat.le_of_dvd hx hpx).trans_lt hxl
  by_cases h2 : p = 2
  · subst p
    have hodd := Nat.mod_two_eq_one_iff_testBit_zero.mpr
      ((peakBits hsk 0).mpr (Or.inr hs))
    have he := Nat.mod_eq_zero_of_dvd hpt
    omega
  have hcop := Nat.coprime_two_left.mpr (hp.odd_of_ne_two h2)
  have hdiv : p-1 ∣ k := (Nat.dvd_factorial
    (by have := hp.two_le; omega : 0 < p-1) (by omega : p-1 ≤ 2^s)).trans hk
  obtain ⟨c,hc⟩ := hdiv
  have hq : 2^k ≡ 1 [MOD p] := by
    rw [hc,pow_mul]
    simpa using (Nat.ModEq.pow_card_sub_one_eq_one hp hcop).pow c
  have hq' : 2^k+(2^s-1) ≡ 2^s [MOD p] := by
    have : 1+(2^s-1) = 2^s := by
      have h : 0 < 2^s := by positivity
      omega
    simpa only [this] using hq.add_right (2^s-1)
  exact (hp.coprime_iff_not_dvd.mp hcop.symm)
    (hp.dvd_of_dvd_pow ((hq'.dvd_iff (dvd_refl _)).mp hpt))

private theorem peakWindow {s k x : ℕ} (hsk : s ≤ k)
    (hlo : 2^k ≤ x) (hhi : x < 2^k+(2^s-1)) :
    Mask x (2^k+(2^s-1)) := by
  let v := x-2^k
  have hv : v < 2^s := by unfold v; omega
  have hv' := hv.trans_le (Nat.pow_le_pow_right (by decide) hsk)
  have he : x = 2^k ||| v := by
    rw [← (show 2^k+v=2^k ||| v by simpa using Nat.two_pow_add_eq_or_of_lt hv' 1)]
    exact (Nat.add_sub_of_le hlo).symm
  intro i hi
  rw [he,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hi
  exact (peakBits hsk i).mpr (hi.imp_right (lowBits hv))

private theorem windowLow {s k x y : ℕ} (hsk : s ≤ k)
    (hlo : 2^k ≤ x) (hhi : x < 2^k+(2^s-1))
    (hy : y < 2^k) (hm : Mask y x) : y < 2^s := by
  apply bits_lt
  intro i h
  have he := (peakBits hsk i).mp (peakWindow hsk hlo hhi i (hm i h))
  have := lowBits hy h
  omega

private theorem available (x : ℕ) (hx : 0 < x) (l : List ℕ) :
    ∃ y, 0 < y ∧ y ∉ l ∧ y.Coprime x ∧ y &&& x = min y x := by
  obtain ⟨M,hM⟩ := exists_nat_subset_range l.toFinset
  let s := M+x
  let k := (2^s).factorial*s
  have hs : 0 < s := by unfold s; omega
  have hk : s ≤ k := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
  have h1 : x < 2^s := lt_of_le_of_lt (by unfold s; omega) Nat.lt_two_pow_self
  have h2 : M < 2^k := lt_of_le_of_lt (by unfold s at *; omega) Nat.lt_two_pow_self
  have hm := peakSmall hk h1
  refine ⟨2^k+(2^s-1),by positivity,?_,peakCoprime hs hk (dvd_mul_right _ _) hx h1,?_⟩
  · intro h
    have := mem_range.mp (hM (List.mem_toFinset.mpr h))
    omega
  · rw [min_eq_right hm.le,Nat.and_comm,hm.and_eq]

theorem base_one : a 0 = 1 := by simp [a,pre,OMA.S_oeis_a375890.next]

private theorem nextA (i : ℕ) :
    a (i+1) = sInf {y | 0 < y ∧ y ∉ pre (i+1) ∧ y.Coprime (a i) ∧
        y &&& a i = min y (a i)} := by
  change OMA.S_oeis_a375890.next (pre (i+1)) = _
  have hp : pre (i+1) = pre i ++ [a i] := rfl
  have hl : (pre (i+1)).getLastD 0 = a i := by
    simp [hp,List.getLastD_eq_getLast?]
  have hn : pre (i+1) ≠ [] := by simp [hp]
  rw [OMA.S_oeis_a375890.next,if_neg hn,hl]

theorem stepSpec (i : ℕ) :
    0 < a (i+1) ∧ a (i+1) ∉ pre (i+1) ∧ (a (i+1)).Coprime (a i) ∧
       a (i+1) &&& a i = min (a (i+1)) (a i) := by
  have hp : 0 < a i := by
    induction i with
    | zero => simp [base_one]
    | succ i ih =>
      have hh := available (a i) ih (pre (i+1))
      rw [nextA]
      exact (Nat.sInf_mem (s:={y | 0 < y ∧ y ∉ pre (i+1) ∧ y.Coprime (a i) ∧
          y &&& a i = min y (a i)}) hh).1
  rw [nextA]
  exact Nat.sInf_mem (s:={y | 0 < y ∧ y ∉ pre (i+1) ∧ y.Coprime (a i) ∧
      y &&& a i = min y (a i)}) (available _ hp _)

theorem pos (i : ℕ) : 0 < a i := by
  cases i with
  | zero => simp [base_one]
  | succ i => exact (stepSpec i).1

theorem memPre (x i : ℕ) : x ∈ pre i ↔ ∃ j < i, a j = x := by
  induction i with
  | zero => simp [pre]
  | succ i ih =>
    rw [show pre (i+1) = pre i ++ [a i] by rfl,List.mem_append,List.mem_singleton,ih]
    constructor
    · rintro (⟨j,hj,hx⟩|h)
      · exact ⟨j,by omega,hx⟩
      · exact ⟨i,by omega,h.symm⟩
    · rintro ⟨j,hj,hx⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|h
      · exact Or.inl ⟨j,h,hx⟩
      · subst j;exact Or.inr hx.symm

theorem inj : Function.Injective a := by
  have h : ∀ {i j}, i < j → a i ≠ a j := by
    intro i j hij he
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    exact (stepSpec k).2.1 ((memPre _ _).mpr ⟨i,hij,he⟩)
  intro i j he
  exact le_antisymm (le_of_not_gt (fun h' => h h' he.symm)) (le_of_not_gt (fun h' => h h' he))

theorem eventuallyLarge (M : ℕ) : ∃ N, ∀ i, N ≤ i → M < a i := by
  have ht : Filter.Tendsto a Filter.atTop Filter.atTop := by
    simpa [Nat.cofinite_eq_atTop] using inj.tendsto_cofinite
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 (Filter.tendsto_atTop.1 ht (M+1))
  exact ⟨N,fun i hi => hN i hi⟩

theorem take_le (i y : ℕ) (hy : 0 < y) (hc : y.Coprime (a i))
    (hm : y &&& a i = min y (a i)) (hf : ∀ j ≤ i, a j ≠ y) : a (i+1) ≤ y := by
  have hfree : y ∉ pre (i+1) := by
    intro h
    obtain ⟨j,hj,he⟩ := (memPre _ _).mp h
    exact hf j (by omega) he
  rw [nextA]
  exact Nat.sInf_le (s:={y | 0 < y ∧ y ∉ pre (i+1) ∧ y.Coprime (a i) ∧
      y &&& a i = min y (a i)}) ⟨hy,hfree,hc,hm⟩


theorem missingColumn {m : ℕ} (hm : 0 < m) (hm0 : ∀ i, a i ≠ m) :
    ∃ L t₀ : ℕ, 0 < L ∧ 0 < t₀ ∧ ∀ t, t₀ ≤ t → ∀ i, a i ≠ 2^(L*t) := by
  let s := m
  have hs : 0 < s := hm
  have hmQ : m < 2^s := Nat.lt_two_pow_self
  let L := (2^s).factorial
  have hL : 0 < L := Nat.factorial_pos _
  obtain ⟨N,hN⟩ := eventuallyLarge (2^s)
  let M := (range N).sup a
  refine ⟨L,M+s+1,hL,by omega,?_⟩
  intro t ht
  let K := L*t
  let T := 2^K+(2^s-1)
  have htk : t ≤ K := Nat.le_mul_of_pos_left _ hL
  have hsk : s ≤ K := by omega
  have hk : (2^s).factorial ∣ K := dvd_mul_right _ _
  have hT : 0 < T := by unfold T; positivity
  have hlate (i : ℕ) (hi : 2^K ≤ a i) : N ≤ i := by
    by_contra! h
    have hv : a i ≤ M := Finset.le_sup (f:=a) (mem_range.mpr h)
    have : K < 2^K := Nat.lt_two_pow_self
    omega
  have hmiss (i : ℕ) : a i ≠ T := by
    intro he
    have hn := hlate i (he.symm ▸ (by unfold T; omega : 2^K ≤ T))
    have hmask := peakSmall hsk hmQ
    have hr := take_le i m hm (by rw [he];exact (peakCoprime hs hsk hk hm hmQ).symm)
      (by rw [he,min_eq_left hmask.le,hmask.and_eq]) (fun j _ => hm0 j)
    have := hN (i+1) (by omega)
    omega
  intro i hi
  have hni := hlate i hi.ge
  have hQ : 1 < 2^s := Nat.one_lt_two_pow hs.ne'
  have stay : ∀ j, i ≤ j → 2^K ≤ a j ∧ a j < T := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      change a i = 2^K at hi
      unfold T
      omega
    | succ j hj ih =>
      obtain ⟨hlo,hhi⟩ := ih
      have hc : T.Coprime (a j) := by
        rw [← Nat.coprime_self_sub_right hhi.le]
        exact peakCoprime hs hsk hk (by omega : 0 < T - a j)
          (by unfold T;omega)
      have hv := peakWindow hsk hlo hhi
      have hy := take_le j T hT hc (by rw [Nat.and_comm,min_eq_right hhi.le];exact hv.and_eq) (fun u _ => hmiss u)
      refine ⟨?_,lt_of_le_of_ne hy (hmiss _)⟩
      by_contra! h
      have he := (stepSpec j).2.2.2
      rw [min_eq_left (show a (j+1) ≤ a j by omega)] at he
      have hsmall := windowLow hsk hlo hhi h (mask_of_and he)
      have := hN (j+1) (by omega)
      omega
  obtain ⟨n,hn⟩ := eventuallyLarge T
  exact (stay (max i n) (le_max_left _ _)).2.not_ge (hn _ (le_max_right i n)).le

theorem powMask {x k : ℕ} (h : x.testBit k = true) : Mask (2^k) x := by
  intro j hj
  simp only [Nat.testBit_two_pow,decide_eq_true_eq] at hj
  exact hj ▸ h

theorem missingDesc {k : ℕ} (hmiss : ∀ i, a i ≠ 2^k)
    (j : ℕ) (hj : (a j).testBit k = true) : a (j+1) ≤ 2^k := by
  have aux (i : ℕ) (h : (a i).testBit k = true) (ho : Odd (a i)) : a (i+1) ≤ 2^k := by
    have hv := powMask h
    exact take_le _ _ (by positivity) ((Nat.coprime_two_left.mpr ho).pow_left _)
      (by rw [min_eq_left hv.le,hv.and_eq]) (fun u _ => hmiss u)
  apply aux _ hj
  by_contra he
  have hev : 2 ∣ a j := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp he)
  cases j with
  | zero => simp [base_one] at hev
  | succ i =>
    have hp : Odd (a i) := Nat.coprime_two_left.mp
      ((stepSpec i).2.2.1.of_dvd_left hev)
    have h0 : (a i).testBit 0 = true := Nat.mod_two_eq_one_iff_testBit_zero.mp (Nat.odd_iff.mp hp)
    have h1 : (a (i+1)).testBit 0 = false := by simp [Nat.testBit_zero,← Nat.odd_iff,he]
    have heq := (stepSpec i).2.2.2
    have hle : a (i+1) ≤ a i := by
      by_contra! h
      rw [min_eq_right h.le,Nat.and_comm] at heq
      exact Bool.false_ne_true (h1.symm.trans (mask_of_and heq 0 h0))
    rw [min_eq_left hle] at heq
    have h2 := aux i (mask_of_and heq k hj) hp
    exact hmiss (i+1) (le_antisymm h2 (powMask hj).le)

end Nest

/- Contradiction at the first crossing. -/
open Finset OMA.S_oeis_a375890
namespace Nest

theorem hits (m : ℕ) (hm : 0 < m) : ∃ i, a i = m := by
  classical
  by_contra! hmiss
  obtain ⟨L,t,hL,ht,hcol⟩ := missingColumn hm hmiss
  obtain ⟨N,hN⟩ := eventuallyLarge (2^(L*t))
  let M := (range N).sup a
  have bounded (j : ℕ) (h : (a j).testBit (L*t) = true) : a j ≤ M := by
    have hv := missingDesc (hcol t le_rfl) j h
    have hj : j < N := by
      by_contra! he
      exact (hN (j+1) (by omega)).not_ge hv
    exact Finset.le_sup (f:=a) (mem_range.mpr hj)
  obtain ⟨K,hK⟩ := eventuallyLarge M
  obtain ⟨n,hn,hb,hlarge⟩ := bigCap hL t ((range (K+1)).sup a)
  let U := 2^(cap L t n)
  have hcross : ∃ i : ℕ, U ≤ a i := by
    obtain ⟨i,hi⟩ := eventuallyLarge U
    exact ⟨i,(hi i le_rfl).le⟩
  have hi := Nat.find_spec hcross
  have hgt : K < Nat.find hcross := by
    by_contra! hle
    have hh : a (Nat.find hcross) ≤ (range (K+1)).sup a :=
      Finset.le_sup (f:=a) (mem_range.mpr (by omega))
    exact hlarge.not_ge (hi.trans hh)
  obtain ⟨i,hei⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hcross ≠ 0 by omega)
  have hlow : a i < U := lt_of_not_ge (Nat.find_min hcross (show i < Nat.find hcross by omega))
  rw [hei] at hi
  have hstep : a i < a (i+1) := hlow.trans_le hi
  have hfree (j : ℕ) (hj : t ≤ j) : (a i).testBit (L*j) = false := by
    by_contra! h
    have hm' : (a i).testBit (L*j) = true := by simpa using h
    exact hstep.not_ge ((missingDesc (hcol j hj) i hm').trans (powMask hm').le)
  obtain ⟨y,hxy,hyu,hcop,hmask,hbit⟩ := fresh hL hn ht (pos i) hlow hb hfree
  have hM : M < y := (hK _ (by omega : K ≤ i)).trans hxy
  have hf (j : ℕ) (_ : j ≤ i) : a j ≠ y := by
    intro he
    have hh := bounded j (by rw [he];exact hbit)
    exact hM.not_ge (he ▸ hh)
  have htake := take_le i y ((pos i).trans hxy) hcop
    (by rw [Nat.and_comm,min_eq_right hxy.le,hmask.and_eq]) hf
  exact hyu.not_ge (hi.trans htake)

end Nest

theorem oma_root_main_oeis_a375890 : type_of% @OMA.S_oeis_a375890.main := by
  exact ⟨Nest.pos, Nest.inj, Nest.hits⟩

-- Tail (Claude Code): H2 holds with multiplier := exponent, by the root's surjectivity at the positive value
-- 2 ^ (1 + modulus * exponent) - 1 (exponent ≤ modulus * exponent since 0 < modulus).
theorem OMA.solution : OMA.R_oeis_a375890_R1.H2 := by
  intro modulus exponent hmod _
  have hle : exponent ≤ modulus * exponent := Nat.le_mul_of_pos_left exponent hmod
  have h1 : 1 ≤ 2 ^ (modulus * exponent) := Nat.one_le_two_pow
  have hs : 2 ^ (1 + modulus * exponent) = 2 ^ 1 * 2 ^ (modulus * exponent) := Nat.pow_add 2 1 (modulus * exponent)
  rw [Nat.pow_one] at hs
  obtain ⟨index, hindex⟩ := oma_root_main_oeis_a375890.2.2 (2 ^ (1 + modulus * exponent) - 1) (by omega)
  exact ⟨exponent, index, by omega, hindex⟩
