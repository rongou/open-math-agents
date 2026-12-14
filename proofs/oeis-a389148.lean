import OMAStatements.S_oeis_a389148

/-!
OEIS A389148. Almost all semiprimes admit no five-factorial square.
Credit: @ilpoli

P. Erdős and R. L. Graham, On products of factorials (1976), pp. 347, 353.
https://old.renyi.hu/~p_erdos/1976-25.pdf
Related work: F. Yudin, https://arxiv.org/abs/2610.01899, sections 4-7.
Thanks to @rkka02 for pointing to the latter approach on the board (plan 118280).

1. A parity obstruction from large primes. A reciprocal exponential sum estimate
via Vaughan's identity, followed by a compactness argument on a torus, forces
the five indices to occur in two close pairs and one small singleton.
2. Cancel paired factorials. Write the semiprime endpoint as a*p with a small.
The prime p must divide a term of the other block, now centered at t*p.
3. For short blocks the resulting polynomial has a simple root unless both
blocks are singletons. Apply Stepanov's method and the large sieve. For medium
blocks use residue classes forcing exactly one multiple of a prime, with an
explicit count of exceptional prime-square multiples.
4. Elementary weighted prime counts and divergence of the sum of prime
reciprocals complete the density comparison, including prime squares.

The convolution and partial summation inputs are adapted from the merged
increasing-prime-gaps proof, which carries the following credits.
-- Attribution:
-- * Bombieri-Vinogradov and Maynard-Tao affine cluster sieve adapted from merged
--   proofs/Erdos968.erdos_968.variants.infinite_decreasingTriples.lean (shortened from
--   Kay0k1), using merged proofs/Erdos5.erdos_5.variants.hildebrand_maier.R2.H1.lean
--   (adapted from OpenAI OAI.NumberTheory.PrimeGaps, commit
--   3344da59991ed94f9ba711217b29c1d760badfa6, Apache 2.0), merged
--   proofs/Erdos6.erdos_6.variants.decreasing.R1.H2.lean (by mucoucah), and merged
--   reductions/Erdos427.erdos_427.variants.shiu.R2.H1.R1.lean.
-/

section
open Finset Filter
open scoped Topology ComplexConjugate

namespace Five

noncomputable section
def wave (t : ℝ) : ℂ := Complex.exp (t * Complex.I)
@[simp] lemma wave_norm (t : ℝ) : ‖wave t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma wave_add (s t : ℝ) : wave (s+t) = wave s * wave t := by
  simp [wave, add_mul, Complex.exp_add]

lemma wave_diff (t d : ℝ) (hd : |d| ≤ 1) :
    ‖wave (t+d) - wave t - wave t * (d * Complex.I)‖ ≤ |d| ^ 2 := by
  rw [wave_add, show wave t * wave d - wave t - wave t * (d * Complex.I) =
      wave t * (wave d - 1 - d * Complex.I) by ring, norm_mul, wave_norm, one_mul]
  have h : ‖(d:ℂ) * Complex.I‖ = |d| := by simp
  rw [← h]
  exact Complex.norm_exp_sub_one_sub_id_le (h.trans_le hd)

def anti (A x : ℝ) : ℂ := wave (A/x) * (x:ℂ)^2 * Complex.I

set_option maxHeartbeats 600000 in
lemma step_bound {x A R T : ℝ} (hR : 1 ≤ R) (hT : 1 ≤ T)
    (hx : R ≤ x) (hX : x ≤ 4*R) (hA : R*T ≤ |A|) (hB : |A| * T ≤ R^2) :
    ‖anti A (x+1) - anti A x - wave (A/x) * A‖ ≤ 12 * (|A|/T) := by
  have hx1 : 1 ≤ x := hR.trans hx
  have xp : 0 < x := by linarith
  have tp : 0 < T := by linarith
  have ht : R ≤ |A| / T := (le_div_iff₀ tp).2 hA
  let d := -(A / (x*(x+1)))
  have hab : |d| = |A| / (x*(x+1)) := by
    simp [d, abs_div, abs_mul, abs_of_pos xp, abs_of_pos (show 0 < x+1 by positivity)]
  have hd : |d| ≤ 1 := by
    rw [hab, div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg A, mul_nonneg (abs_nonneg A) (sub_nonneg.mpr hT)]
  have he : A / x + d = A/(x+1) := by unfold d; field_simp; ring
  have w := wave_diff (A/x) d hd
  rw [he] at w
  have eid :
      anti A (x+1) - anti A x - wave (A/x) * A =
        (wave (A/(x+1)) - wave (A/x) - wave (A/x) * (d * Complex.I)) *
          ((x:ℂ)*(x+1)*Complex.I) +
        wave (A/(x+1)) * ((x:ℂ)+1) * Complex.I + wave (A/x) * x * Complex.I := by
    have dd : (d:ℂ) * x * (x+1) = -A := by
      exact_mod_cast (show d * x * (x+1) = -A by unfold d; field_simp)
    unfold anti
    push_cast
    linear_combination (norm := ring_nf) wave (A/x) * Complex.I^2 * dd -
      wave (A/x) * (A:ℂ) * Complex.I_sq
  rw [eid]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, wave_norm, wave_norm,
    Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos xp]
  have nx : ‖(x:ℂ)+1‖ = x+1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (show 0 < x+1 by positivity)]
  rw [nx]
  have aux : |d|^2 * (x*(x+1)) ≤ |A|/T := by
    rw [hab, div_pow, sq (x*(x+1)), div_mul_eq_mul_div, mul_comm (|A|^2)]
    field_simp
    nlinarith [mul_nonneg (abs_nonneg A)
      (show 0 ≤ x*(x+1)-|A| * T by nlinarith)]
  simp only [one_mul, mul_one]
  nlinarith [mul_le_mul_of_nonneg_right w (show 0 ≤ x*(x+1) by positivity)]
end
end Five
end

section
open Finset Filter
open scoped Topology ComplexConjugate
namespace Five
noncomputable section

lemma anti_norm (A : ℝ) (x : ℕ) : ‖anti A x‖ = (x:ℝ)^2 := by simp [anti]

lemma wave_sum {m n : ℕ} {R A T : ℝ} (hR : 1 ≤ R) (hT : 1 ≤ T)
    (hm : R ≤ m) (hn : (n:ℝ) ≤ 4*R) (hA : R*T ≤ |A|) (hB : |A| * T ≤ R^2) :
    ‖∑ x ∈ Ico m n, wave (A / x)‖ ≤ 80 * R / T := by
  have rp : 0 < R := by linarith
  have tp : 0 < T := by linarith
  have ap : 0 < |A| := lt_of_lt_of_le (by positivity) hA
  by_cases h : m ≤ n
  · have hmn : (m:ℝ) ≤ n := by exact_mod_cast h
    have H : ‖∑ x ∈ Ico m n, ((anti A (↑(x+1:ℕ)) - anti A x) - wave (A/x)*A)‖ ≤
        ∑ _x ∈ Ico m n, 12 * (|A| / T) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
      obtain ⟨hl,hu⟩ := mem_Ico.mp hi
      push_cast
      exact step_bound hR hT (hm.trans (by exact_mod_cast hl))
        (le_trans (by exact_mod_cast hu.le) hn) hA hB
    rw [sum_sub_distrib, sum_Ico_sub (fun i : ℕ => anti A i) h, ← sum_mul,
      norm_sub_rev, sum_const, nsmul_eq_mul, Nat.card_Ico] at H
    rw [← mul_le_mul_iff_left₀ ap, ← Real.norm_eq_abs A, ← Complex.norm_real, ← norm_mul]
    refine (norm_le_norm_sub_add _ (anti A n - anti A m)).trans
      ((add_le_add H (norm_sub_le _ _)).trans ?_)
    rw [anti_norm, anti_norm, Complex.norm_real, Real.norm_eq_abs, Nat.cast_sub h]
    have aux : R^2 ≤ R * (|A|/T) := by
      rw [← mul_div_assoc, le_div_iff₀ tp]
      nlinarith [mul_le_mul_of_nonneg_left hA rp.le]
    rw [div_mul_eq_mul_div, mul_assoc, mul_div_assoc, mul_div_assoc R]
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) m) (hmn.trans hn) 2,
      pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) n) hn 2, mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (div_nonneg ap.le tp.le),
      mul_le_mul_of_nonneg_right hn (div_nonneg ap.le tp.le), Nat.cast_nonneg (α := ℝ) m,
      Nat.cast_nonneg (α := ℝ) n]
  · rw [Ico_eq_empty_of_le (by omega), sum_empty, norm_zero]
    positivity
end
end Five
end

section
open Finset Filter
open scoped Topology ComplexConjugate
namespace Five
noncomputable section

-- Adapted from Erdos6.erdos_6.variants.increasing, following Kay0k1 and OAI.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/390edd58e8a2dfcb9207c7be6c728064eb4f7223/proofs/Erdos6.erdos_6.variants.increasing.lean
lemma monotone_wted_prefix_bound (g:ℕ→ℂ) (w:ℕ→ℝ) (hw:Monotone w)
   (hw0:0≤w 0) {B:ℝ} (hB:0≤B) (N:ℕ)
   (hg:∀ n≤N,‖∑ i∈range n,g i‖≤B) :
   ‖∑ i∈range N,(w i:ℂ)*g i‖≤2*w (N-1)*B:= by
 have hwpos (n:ℕ):0≤w n:= hw0.trans (hw (Nat.zero_le n))
 have hd (n:ℕ):0≤w (n+1)-w n:= sub_nonneg.mpr (hw (by omega))
 have he:=Finset.sum_range_by_parts w g N
 simp only [Complex.real_smul] at he
 rw [he]
 calc
   _ ≤ ‖(w (N-1):ℂ)*(∑ i∈range N,g i)‖+
       ‖∑ i∈range (N-1),((w (i+1)-w i:ℝ):ℂ)*(∑ j∈range (i+1),g j)‖:= norm_sub_le _ _
   _ ≤ w (N-1)*B+(∑ i∈range (N-1),(w (i+1)-w i)*B):= by
     apply add_le_add
     · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hwpos _)]
       exact mul_le_mul_of_nonneg_left (hg N le_rfl) (hwpos _)
     · refine (norm_sum_le _ _).trans (sum_le_sum ?_)
       intro i hi
       rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hd _)]
       exact mul_le_mul_of_nonneg_left (hg (i+1) (by have h:=mem_range.mp hi; omega)) (hd _)
   _ = w (N-1)*B+(w (N-1)-w 0)*B:= by rw [←sum_mul,Finset.sum_range_sub]
   _ ≤ _:= by nlinarith
lemma log_nat_monotone:Monotone (fun n:ℕ=>Real.log n):= by
 intro n m hnm
 by_cases hn:n=0
 · subst n
   simp
   by_cases hm:m=0
   · simp [hm]
   · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm)
 · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn) (by exact_mod_cast hnm)

lemma waves_weighted {S : Finset ℕ} {R A T W : ℝ} (hR : 1 ≤ R) (hT : 1 ≤ T)
    (hA : R*T ≤ |A|) (hB : |A| * T ≤ R^2)
    (hS : ∀ i ∈ S, R ≤ i ∧ (i:ℝ) ≤ 2*R)
    (hc : ∀ i ∈ S, ∀ k ∈ S, ∀ j, i ≤ j → j ≤ k → j ∈ S)
    (w : ℕ → ℝ) (hw : Monotone w) (hw0 : 0 ≤ w 0) (hW : 0 ≤ W) (hwW : ∀ i ∈ S, w i ≤ W) :
    ‖∑ x ∈ S, (w x:ℂ) * wave (A / x)‖ ≤ 2 * W * (80 * R / T) := by
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h, sum_empty, norm_zero]
    have := zero_le_one.trans hR
    have := zero_le_one.trans hT
    positivity
  let l := S.min' h
  let u := S.max' h
  have hl : l ∈ S := S.min'_mem h
  have hu : u ∈ S := S.max'_mem h
  have hr : 0 < R := by linarith
  have ht : 0 < T := by linarith
  have eq : S = (range (u+1)).filter (fun x => l ≤ x) := by
    ext x
    simp only [mem_filter, mem_range, Nat.lt_succ_iff]
    exact ⟨fun hx => ⟨S.le_max' x hx,S.min'_le x hx⟩,fun hx => hc l hl u hu x hx.2 hx.1⟩
  let g (x : ℕ) := if l ≤ x then wave (A / x) else 0
  have hg (n : ℕ) (hn : n ≤ u+1) : ‖∑ x ∈ range n, g x‖ ≤ 80*R/T := by
    have H : (range n).filter (fun x => l ≤ x) = Ico l n := by ext; simp [and_comm]
    unfold g
    rw [← sum_filter,H]
    refine wave_sum hR hT (hS l hl).1 ?_ hA hB
    have : (n:ℝ) ≤ (u:ℝ)+1 := by exact_mod_cast hn
    linarith [(hS u hu).2]
  have H := monotone_wted_prefix_bound g w hw hw0 (by positivity : 0 ≤ 80 * R / T) (u+1) hg
  rw [eq, sum_filter]
  simp only [g, mul_ite, mul_zero, Nat.add_sub_cancel] at H
  exact H.trans (mul_le_mul_of_nonneg_right (by gcongr; exact hwW u hu) (by positivity))
end
end Five
end

section
open Finset Filter
open scoped Topology ComplexConjugate

namespace Five
noncomputable section

def band (Q u v : ℕ) := Q < u*v ∧ u*v ≤ 2*Q
instance (Q u v : ℕ) : Decidable (band Q u v) := by unfold band; infer_instance

def both (Q U v w : ℕ) : Finset ℕ :=
  (Ioc U (2*Q)).filter fun u => band Q u v ∧ band Q u w

lemma within {Q u v : ℕ} (h : band Q u v) :
    (Q:ℝ) < u*(v:ℝ) ∧ (u:ℝ)*v ≤ 2*(Q:ℝ) := by
  exact_mod_cast h

lemma both_scale {Q U v w u : ℕ} (h : u ∈ both Q U v w) :
    (Q:ℝ)/v ≤ u ∧ (u:ℝ) ≤ 2*((Q:ℝ)/v) := by
  obtain ⟨_,hv,_⟩ := mem_filter.mp h
  have vp : 0 < (v:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by intro e; simp [band,e] at hv)
  rw [div_le_iff₀ vp, ← mul_div_assoc, le_div_iff₀ vp]
  exact ⟨(within hv).1.le,(within hv).2⟩

lemma both_size {Q U v w u : ℕ} (h : u ∈ both Q U v w) :
    w ≤ 2*v ∧ v ≤ 2*w ∧ U*v ≤ 2*Q := by
  obtain ⟨hu,⟨a,b⟩,c,d⟩ := mem_filter.mp h
  have hu' := (mem_Ioc.mp hu).1
  refine ⟨?_,?_,(Nat.mul_le_mul_right v hu'.le).trans b⟩
  · by_contra! h
    nlinarith
  · by_contra! h
    nlinarith

lemma both_convex (Q U v w : ℕ) :
    ∀ i ∈ both Q U v w, ∀ k ∈ both Q U v w, ∀ j, i ≤ j → j ≤ k → j ∈ both Q U v w := by
  simp only [both, mem_filter, mem_Ioc]
  unfold band
  rintro i ⟨⟨hi,_⟩,⟨a,_⟩,b,_⟩ k ⟨⟨_,hk⟩,⟨_,c⟩,_,d⟩ j hij hjk
  exact ⟨⟨hi.trans_le hij,hjk.trans hk⟩,⟨a.trans_le (Nat.mul_le_mul_right _ hij),
    (Nat.mul_le_mul_right _ hjk).trans c⟩,b.trans_le (Nat.mul_le_mul_right _ hij),
    (Nat.mul_le_mul_right _ hjk).trans d⟩

def corr (Q U v w : ℕ) (A : ℝ) :=
  ∑ u ∈ both Q U v w, (u:ℂ) * wave ((A/v - A/w)/u)

lemma corr_triv (Q U v w : ℕ) (A : ℝ) :
    ‖corr Q U v w A‖ ≤ 4*((Q:ℝ)/v)^2 := by
  let R := (Q:ℝ)/v
  have hr : 0 ≤ R := by unfold R; positivity
  have h : both Q U v w ⊆ Icc 1 ⌊2*R⌋₊ := by
    intro i hi
    exact mem_Icc.mpr ⟨by have := (mem_Ioc.mp (mem_filter.mp hi).1).1; omega,
      Nat.le_floor (both_scale hi).2⟩
  have hc : ((both Q U v w).card:ℝ) ≤ 2*R := by
    have := card_le_card h
    rw [Nat.card_Icc, Nat.add_sub_cancel] at this
    exact le_trans (by exact_mod_cast this) (Nat.floor_le (by positivity))
  calc
    _ ≤ ∑ _u ∈ both Q U v w, 2 * R := by
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro u hu
      simpa using (both_scale hu).2
    _ ≤ 4 * R^2 := by rw [sum_const,nsmul_eq_mul]; nlinarith

end
end Five
end

section
open Finset Filter
open scoped Topology ComplexConjugate
namespace Five
noncomputable section

structure Size (Q U : ℕ) (A T : ℝ) : Prop where
  q : 0 < (Q:ℝ)
  t : 1 ≤ T
  u : 2*T ≤ U
  low : 2*Q*T^2 ≤ |A|
  high : 6 * |A| * T ≤ (Q:ℝ)*U

variable {Q U v w : ℕ} {A T : ℝ}

set_option maxHeartbeats 600000 in
lemma corr_far (s : Size Q U A T) (hv : U < v) (hw : U < w)
    (hd : (v:ℝ) ≤ |(w:ℝ)-v| * T) :
    ‖corr Q U v w A‖ ≤ 320 * ((Q:ℝ)/v)^2 / T := by
  have ht := s.t
  have hq := s.q
  have hu := s.u
  have vp : 0 < (v:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hv
  have wp : 0 < (w:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hw
  have tp : 0 < T := by linarith
  rcases (both Q U v w).eq_empty_or_nonempty with h|⟨u, h⟩
  · rw [corr,h,sum_empty,norm_zero]; positivity
  obtain ⟨a,b,c⟩ := both_size h
  have a' : (w:ℝ) ≤ 2*v := by exact_mod_cast a
  have b' : (v:ℝ) ≤ 2*w := by exact_mod_cast b
  have c' : (U:ℝ)*v ≤ 2*Q := by exact_mod_cast c
  have hr : 1 ≤ (Q:ℝ)/v := by rw [le_div_iff₀ vp]; nlinarith
  have he : |A/v - A/w| = |A| * |(w:ℝ)-v| / ((v:ℝ)*w) := by
    rw [show A/v-A/w = A*(w-v)/(v*w) by field_simp, abs_div, abs_mul, abs_mul,
      abs_of_pos vp, abs_of_pos wp]
  have lo : ((Q:ℝ)/v)*T ≤ |A/v - A/w| := by
    rw [he]
    field_simp
    calc
      _ ≤ Q*T*(2*v) := by gcongr
      _ ≤ 2*Q*T^2*|(w:ℝ)-v| := by nlinarith [mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2*Q*T)]
      _ ≤ _ := by gcongr; exact s.low
  have hi : |A/v - A/w| * T ≤ ((Q:ℝ)/v)^2 := by
    have huq : 3*|A| * T * v ≤ (Q:ℝ)^2 := by
      nlinarith [mul_le_mul_of_nonneg_right s.high vp.le, mul_le_mul_of_nonneg_left c' hq.le]
    have ha : |A/v - A/w| ≤ 3*|A| / v := by
      refine (abs_sub _ _).trans ?_
      rw [abs_div, abs_div, abs_of_pos vp, abs_of_pos wp]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left b' (abs_nonneg A)]
    refine (mul_le_mul_of_nonneg_right ha tp.le).trans ?_
    field_simp
    nlinarith
  have H := waves_weighted hr s.t lo hi (fun _ hx => both_scale hx) (both_convex Q U v w)
    (fun i => (i:ℝ)) (by intro i j hij; exact Nat.cast_le.mpr hij) (by simp)
    (by positivity : 0 ≤ 2*((Q:ℝ)/v)) (fun _ hx => (both_scale hx).2)
  push_cast at H
  exact H.trans_eq (by ring)
end
end Five
end

section
open Finset Filter
open scoped Topology ComplexConjugate
namespace Five
noncomputable section

lemma close_count (S : Finset ℕ) {v : ℕ} {R : ℝ} (h : 1 ≤ R)
    (hs : ∀ w ∈ S, |(w:ℝ)-v| ≤ R) : (S.card:ℝ) ≤ 3 * R := by
  let k := ⌊R⌋₊
  have hc : S ⊆ Icc (v-k) (v+k) := by
    intro w hw
    obtain ⟨hl,hu⟩ := abs_le.mp (hs w hw)
    apply mem_Icc.mpr
    have low : v-w ≤ k := by
      apply Nat.le_floor
      rcases le_total w v with a|a
      · rw [Nat.cast_sub a]; linarith
      · rw [Nat.sub_eq_zero_of_le a]; simp; linarith
    have high : w-v ≤ k := by
      apply Nat.le_floor
      rcases le_total v w with a|a
      · rw [Nat.cast_sub a]; linarith
      · rw [Nat.sub_eq_zero_of_le a]; simp; linarith
    omega
  have ht := card_le_card hc
  rw [Nat.card_Icc] at ht
  have ct : S.card ≤ 2*k + 1 := by omega
  have ct' : (S.card:ℝ) ≤ 2*(k:ℝ) + 1 := by exact_mod_cast ct
  have hf : (k:ℝ) ≤ R := Nat.floor_le (by linarith)
  linarith

variable {Q U v : ℕ} {A T : ℝ}

lemma corr_row (s : Size Q U A T) (hv : U < v) :
    ∑ w ∈ Ioc U (2*Q), ‖corr Q U v w A‖ ≤ 652 * (Q:ℝ)^2 / T * (1/v) := by
  let S := (Ioc U (2*Q)).filter fun w => w ≤ 2*v
  let p (w : ℕ) : Prop := (v:ℝ) ≤ |(w:ℝ)-v| * T
  classical
  have vp : 0 < (v:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hv
  have ht := s.t
  have tp : 0 < T := by linarith
  have hr : 1 ≤ (v:ℝ)/T := by
    rw [le_div_iff₀ tp]
    have h : (U:ℝ) < v := by exact_mod_cast hv
    linarith [s.u]
  have sub : S ⊆ Ioc U (2*Q) := filter_subset _ _
  have small : S.filter p ⊆ Ioc 0 (2*v) := by
    intro w hw
    obtain ⟨h',hw'⟩ := mem_filter.mp (mem_filter.mp hw).1
    exact mem_Ioc.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp h').1,hw'⟩
  have hcard : ((S.filter p).card:ℝ) ≤ 2*v := by
    have h := card_le_card small
    rw [Nat.card_Ioc, Nat.sub_zero] at h
    exact_mod_cast h
  have hn : ((S.filter fun w => ¬ p w).card:ℝ) ≤ 3*((v:ℝ)/T) :=
    close_count _ hr fun w hw => (le_div_iff₀ tp).mpr (le_of_not_ge (mem_filter.mp hw).2)
  rw [← sum_subset sub (by
    intro w hw h
    have hh : both Q U v w = ∅ := by
      apply eq_empty_of_forall_notMem
      intro u hu
      exact h (mem_filter.mpr ⟨hw,(both_size hu).1⟩)
    simp [corr,hh]), ← sum_filter_add_sum_filter_not S p]
  calc
    _ ≤ (∑ _w ∈ S.filter p, 320 * ((Q:ℝ)/v)^2 / T) +
        ∑ _w ∈ S.filter (fun w => ¬p w), 4*((Q:ℝ)/v)^2 := by
      refine add_le_add (sum_le_sum fun w hw => ?_) (sum_le_sum fun w _ => corr_triv _ _ _ _ _)
      exact corr_far s hv (mem_Ioc.mp (sub (mem_filter.mp hw).1)).1 (mem_filter.mp hw).2
    _ ≤ 2*(v:ℝ) * (320 * ((Q:ℝ)/v)^2 / T) + 3*((v:ℝ)/T) * (4*((Q:ℝ)/v)^2) := by
      simp only [sum_const,nsmul_eq_mul]
      gcongr
    _ = _ := by field_simp; ring
end
end Five
end

section
open Finset Filter
open scoped Topology ComplexConjugate
namespace Five
noncomputable section

def cell (Q : ℕ) (A : ℝ) (u v : ℕ) : ℂ :=
  if band Q u v then wave (A / ((u:ℝ)*v)) else 0

lemma wave_sub (a b : ℝ) : wave (a-b) = wave a * conj (wave b) := by
  rw [sub_eq_add_neg, wave_add]
  simp [wave, ← Complex.exp_conj]

lemma cell_corr (Q U v w : ℕ) (A : ℝ) :
    ∑ u ∈ Ioc U (2*Q), (u:ℂ) * (cell Q A u v * conj (cell Q A u w)) =
      corr Q U v w A := by
  rw [corr,both,sum_filter]
  refine sum_congr rfl fun u _ => ?_
  unfold cell
  by_cases hv : band Q u v <;> by_cases hw : band Q u w <;> simp [hv,hw]
  rw [sub_div,div_div,div_div]
  simp [mul_comm,wave_sub]

lemma square_expand (Q U : ℕ) (A : ℝ) (b : ℕ → ℂ) :
    (↑(∑ u ∈ Ioc U (2*Q), (u:ℝ) * ‖∑ v ∈ Ioc U (2*Q), b v * cell Q A u v‖^2) : ℂ) =
    ∑ v ∈ Ioc U (2*Q), ∑ w ∈ Ioc U (2*Q), b v * conj (b w) * corr Q U v w A := by
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast, Complex.sq_norm,
    ← Complex.mul_conj, map_sum, map_mul, sum_mul, mul_sum, ← cell_corr]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun w _ => sum_congr rfl fun u _ => ?_
  ring

lemma recip_bound (U X : ℕ) :
    ∑ i ∈ Ioc U X, 1/(i:ℝ) ≤ 1 + Real.log X := by
  apply le_trans _ (harmonic_le_one_add_log X)
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
  exact sum_le_sum_of_subset_of_nonneg (fun i hi =>
    mem_Icc.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2⟩) (by intros; positivity)

lemma square_upper {Q U : ℕ} {A T B : ℝ} (s : Size Q U A T) (b : ℕ → ℂ)
    (hb : ∀ i ∈ Ioc U (2*Q), ‖b i‖ ≤ B) :
    (∑ u ∈ Ioc U (2*Q), (u:ℝ) * ‖∑ v ∈ Ioc U (2*Q), b v * cell Q A u v‖^2) ≤
    B^2 * (652 * (Q:ℝ)^2 / T) * (1 + Real.log (2*Q : ℕ)) := by
  have ht := s.t
  have tp : 0 < T := by linarith
  refine le_trans (le_abs_self _) ?_
  rw [← Real.norm_eq_abs, ← Complex.norm_real,square_expand]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (recip_bound U (2*Q)) (by positivity)))
  rw [mul_sum]
  apply sum_le_sum
  intro v hv
  rw [mul_assoc]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (corr_row s (mem_Ioc.mp hv).1) (sq_nonneg B)))
  rw [mul_sum]
  apply sum_le_sum
  intro w hw
  rw [norm_mul, norm_mul, RCLike.norm_conj, sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hb v hv) (hb w hw) (norm_nonneg _)
    ((norm_nonneg _).trans (hb v hv))) (norm_nonneg _)
end
end Five
end

section
open Finset Filter
open scoped Topology ComplexConjugate
namespace Five
noncomputable section

def mass (Q : ℕ) := 1 + Real.log (2*Q:ℕ)
lemma mass_one (Q : ℕ) : 1 ≤ mass Q := le_add_of_nonneg_right (Real.log_natCast_nonneg _)

lemma type_two {Q U : ℕ} {A T : ℝ} (s : Size Q U A T)
    (a b : ℕ → ℂ) (ha : ∀ i ∈ Ioc U (2*Q), ‖a i‖ ≤ 1)
    (hb : ∀ i ∈ Ioc U (2*Q), ‖b i‖ ≤ mass Q) :
    ‖∑ u ∈ Ioc U (2*Q), ∑ v ∈ Ioc U (2*Q), a u * b v * cell Q A u v‖ ≤
      26 * Q * (mass Q)^2 / Real.sqrt T := by
  let S := Ioc U (2*Q)
  let f (u : ℕ) := ∑ v ∈ S, b v * cell Q A u v
  have H := sum_mul_sq_le_sq_mul_sq S (fun u => (Real.sqrt u)⁻¹)
    (fun u => Real.sqrt u * ‖f u‖)
  have he : ‖∑ u ∈ S, ∑ v ∈ S, a u * b v * cell Q A u v‖ ≤
      ∑ u ∈ S, (Real.sqrt u)⁻¹ * (Real.sqrt u * ‖f u‖) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun u hu => ?_)
    have hp : 0 < (u:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (mem_Ioc.mp hu).1
    rw [inv_mul_cancel_left₀ (by positivity : Real.sqrt u ≠ 0)]
    simp only [mul_assoc, ← mul_sum]
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ha u hu)
  have hm := mass_one Q
  have hm0 : 0 ≤ mass Q := by linarith
  have ht := s.t
  have tp : 0 < T := by linarith
  refine le_of_sq_le_sq ?_ (by positivity)
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans (H.trans ?_)
  simp only [inv_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have hr : ∑ u ∈ S, (u:ℝ)⁻¹ ≤ mass Q := by simpa [one_div,mass,S] using recip_bound U (2*Q)
  refine (mul_le_mul hr (square_upper s b hb) (by positivity) hm0).trans ?_
  rw [div_pow, Real.sq_sqrt tp.le]
  change mass Q * (mass Q ^ 2 * (652 * (Q:ℝ)^2 / T) * mass Q) ≤ _
  field_simp
  nlinarith [show 0 ≤ (Q:ℝ)^2 * mass Q ^ 4 by positivity]
end
end Five
end

section
open Finset Filter
open scoped Topology ComplexConjugate
namespace Five
noncomputable section

variable {Q U : ℕ} {A T : ℝ}

lemma band_weight (s : Size Q U A T) (hU : U^3 ≤ Q) (w : ℕ → ℝ)
    (hw : Monotone w) (hw0 : 0 ≤ w 0) (hw' : w (2*Q) ≤ mass Q)
    {v : ℕ} (hv : 0 < v) (hv' : v ≤ U^2) :
    ‖∑ u ∈ Ioc 0 (2*Q), (w u:ℂ) * cell Q A v u‖ ≤
      2 * mass Q * (80 * ((Q:ℝ)/v) / T) := by
  have ht := s.t
  have tp : 0 < T := by linarith
  have hu := s.u
  have hq := s.q
  have hp : 0 < (v:ℝ) := by exact_mod_cast hv
  have h1 : (U:ℝ)^3 ≤ Q := by exact_mod_cast hU
  have h2 : (v:ℝ) ≤ (U:ℝ)^2 := by exact_mod_cast hv'
  have h3 : (U:ℝ) ≥ 1 := by linarith
  have hr : 1 ≤ (Q:ℝ)/v := by
    rw [le_div_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg (U:ℝ))]
  have lo : ((Q:ℝ)/v)*T ≤ |A/v| := by
    rw [abs_div,abs_of_pos hp]
    field_simp
    nlinarith [s.low,mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (Q:ℝ)*T)]
  have hi : |A/v| * T ≤ ((Q:ℝ)/v)^2 := by
    rw [abs_div,abs_of_pos hp]
    have h4 : (U:ℝ)*v ≤ Q := by nlinarith
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right s.high hp.le,mul_le_mul_of_nonneg_left h4 hq.le,
      show 0 ≤ |A| * T * v by positivity]
  let S := (Ioc 0 (2*Q)).filter fun u => band Q v u
  have hS (i : ℕ) (h : i ∈ S) : (Q:ℝ)/v ≤ i ∧ (i:ℝ) ≤ 2*((Q:ℝ)/v) := by
    have e : band Q i v := by simpa only [band,mul_comm i v] using (mem_filter.mp h).2
    exact both_scale (U := 0) (w := v) (mem_filter.mpr ⟨(mem_filter.mp h).1,e,e⟩)
  have hc : ∀ i ∈ S, ∀ k ∈ S, ∀ j, i ≤ j → j ≤ k → j ∈ S := by
    unfold S
    simp only [mem_filter,mem_Ioc]
    unfold band
    rintro i ⟨⟨a,_⟩,b,_⟩ k ⟨⟨_,c⟩,_,d⟩ j hij hjk
    exact ⟨⟨a.trans_le hij,hjk.trans c⟩, b.trans_le (Nat.mul_le_mul_left _ hij),
      (Nat.mul_le_mul_left _ hjk).trans d⟩
  have H := waves_weighted hr s.t lo hi hS hc w hw hw0 (zero_le_one.trans (mass_one Q))
    fun _ h => (hw (mem_Ioc.mp (mem_filter.mp h).1).2).trans hw'
  simpa only [S,sum_filter,cell,mul_ite,mul_zero,div_div] using H

lemma type_one (s : Size Q U A T) (hU : U^3 ≤ Q) (a w : ℕ → ℝ)
    (ha : ∀ v ∈ Ioc 0 (2*Q), |a v| ≤ mass Q)
    (hz : ∀ v, U^2 < v → a v = 0)
    (hw : Monotone w) (hw0 : 0 ≤ w 0) (hw' : w (2*Q) ≤ mass Q) :
    ‖∑ v ∈ Ioc 0 (2*Q), ∑ u ∈ Ioc 0 (2*Q), (a v:ℂ) * w u * cell Q A v u‖ ≤
      160 * (Q:ℝ) * mass Q ^ 3 / T := by
  have ht := s.t
  have tp : 0 < T := by linarith
  have hm := mass_one Q
  have hm0 : 0 ≤ mass Q := by linarith
  let C := 160 * (Q:ℝ) * mass Q ^ 2 / T
  have hc : 0 ≤ C := by unfold C; positivity
  calc
    _ ≤ ∑ v ∈ Ioc 0 (2*Q), C * (1/v) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun v hv => ?_)
      simp only [mul_assoc, ← mul_sum]
      by_cases h : v ≤ U^2
      · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        refine (mul_le_mul (ha _ hv) (band_weight s hU w hw hw0 hw' (mem_Ioc.mp hv).1 h)
          (norm_nonneg _) hm0).trans_eq ?_
        unfold C
        ring
      · rw [hz _ (by omega),Complex.ofReal_zero,zero_mul,norm_zero]
        positivity
    _ ≤ C * mass Q := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (recip_bound _ _) hc
    _ = _ := by unfold C; ring
end
end Five
end

section
open Finset Filter
open scoped Topology ComplexConjugate
namespace Five
noncomputable section

open ArithmeticFunction (moebius vonMangoldt_nonneg mul_apply)
open ArithmeticFunction renaming vonMangoldt → mangoldt, zeta → arithZeta
open Nat (mem_divisors mem_divisorsAntidiagonal)

-- Vaughan identity and cutoff estimates adapted from the work cited in Abel summation above.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/390edd58e8a2dfcb9207c7be6c728064eb4f7223/proofs/Erdos6.erdos_6.variants.increasing.lean
def arithCutoff (T:ℕ) (f:ArithmeticFunction ℝ):ArithmeticFunction ℝ :=
 ⟨fun n => if n≤T then f n else 0,by simp⟩
@[simp] lemma arithCutoff_apply (T n:ℕ) (f:ArithmeticFunction ℝ) :
   arithCutoff T f n=if n≤T then f n else 0:= rfl
lemma vaughan_identity (U V:ℕ) :
   mangoldt =
     arithCutoff U mangoldt+
     arithCutoff V (moebius:ArithmeticFunction ℝ)*ArithmeticFunction.log-
     arithCutoff V (moebius:ArithmeticFunction ℝ)*
       arithCutoff U mangoldt*(arithZeta:ArithmeticFunction ℝ)+
     ((moebius:ArithmeticFunction ℝ)-arithCutoff V moebius)*
       (mangoldt-arithCutoff U mangoldt)*
       (arithZeta:ArithmeticFunction ℝ):= by
 rw [←ArithmeticFunction.vonMangoldt_mul_zeta]
 have hmu:(moebius:ArithmeticFunction ℝ)*arithZeta=1 :=
   ArithmeticFunction.coe_moebius_mul_coe_zeta
 linear_combination
   (arithCutoff U mangoldt-mangoldt)*hmu
def vaughanSecondCoeff (U:ℕ):ArithmeticFunction ℝ :=
 (mangoldt-arithCutoff U mangoldt)*
   (arithZeta:ArithmeticFunction ℝ)
lemma vaughanSecondCoeff_eq (U n:ℕ) :
   vaughanSecondCoeff U n=
     ∑ d∈n.divisors,if U<d then mangoldt d else 0:= by
 rw [vaughanSecondCoeff,ArithmeticFunction.coe_mul_zeta_apply]
 apply sum_congr rfl
 intro d _
 change mangoldt d-(if d≤U then mangoldt d else 0)=_
 by_cases hd:d≤U
 · simp [hd,not_lt_of_ge hd]
 · simp [hd,lt_of_not_ge hd]
lemma vaughanSecondCoeff_nonneg (U n:ℕ) :
   0≤vaughanSecondCoeff U n:= by
 rw [vaughanSecondCoeff_eq]
 exact sum_nonneg (fun _ _ => by split_ifs <;> positivity)
lemma vaughanSecondCoeff_le_log (U n:ℕ) :
   vaughanSecondCoeff U n≤Real.log n:= by
 rw [vaughanSecondCoeff_eq,←ArithmeticFunction.vonMangoldt_sum]
 apply sum_le_sum
 intro d _
 split_ifs
 · rfl
 · exact vonMangoldt_nonneg
lemma vaughanSecondCoeff_zero_of_le {U n:ℕ} (hn:n≤U) :
   vaughanSecondCoeff U n=0:= by
 rw [vaughanSecondCoeff_eq]
 apply sum_eq_zero
 intro d hd
 have hdle:= Nat.le_of_dvd (Nat.pos_of_ne_zero (mem_divisors.mp hd).2)
   (mem_divisors.mp hd).1
 exact if_neg (by omega)
lemma arithCutoff_mul_support (U V n:ℕ) (f g:ArithmeticFunction ℝ)
   (hn:U*V < n):(arithCutoff U f*arithCutoff V g) n=0:= by
 rw [mul_apply]
 apply sum_eq_zero
 intro p hp
 have he :=(mem_divisorsAntidiagonal.mp hp).1
 by_cases h1:p.1 ≤ U
 · by_cases h2:p.2 ≤ V
   · have h:=Nat.mul_le_mul h1 h2
     omega
   · simp [arithCutoff_apply,h2]
 · simp [arithCutoff_apply,h1]
lemma vaughanShortCoeff_abs_le (U V n:ℕ) :
   |(arithCutoff V (moebius:ArithmeticFunction ℝ)*
     arithCutoff U mangoldt) n| ≤ Real.log n:= by
 rw [mul_apply]
 calc
   _ ≤ ∑ p∈n.divisorsAntidiagonal,
       |arithCutoff V (moebius:ArithmeticFunction ℝ) p.1*
         arithCutoff U mangoldt p.2|:= abs_sum_le_sum_abs _ _
   _ ≤ ∑ p∈n.divisorsAntidiagonal,mangoldt p.2:= by
     apply sum_le_sum
     intro p _
     rw [abs_mul]
     have hm: |arithCutoff V (moebius:ArithmeticFunction ℝ) p.1| ≤ 1:= by
       rw [arithCutoff_apply]
       split_ifs
       · rw [ArithmeticFunction.intCoe_apply]
         exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=p.1))
       · simp
     have hl: |arithCutoff U mangoldt p.2| ≤
         mangoldt p.2:= by
       rw [arithCutoff_apply]
       split_ifs
       · exact (abs_of_nonneg vonMangoldt_nonneg).le
       · simp
     exact (mul_le_mul hm hl (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
   _ = _:= by
     rw [Nat.sum_divisorsAntidiagonal' (fun _ d=>mangoldt d),
       ArithmeticFunction.vonMangoldt_sum]

def freq (Q : ℕ) (A : ℝ) (f : ArithmeticFunction ℝ) :=
  ∑ n ∈ Ioc Q (2*Q), (f n:ℂ) * wave (A / n)

lemma freq_conv (Q : ℕ) (A : ℝ) (a b : ArithmeticFunction ℝ) :
    freq Q A (a*b) =
      ∑ u ∈ Ioc 0 (2*Q), ∑ v ∈ Ioc 0 (2*Q), (a u:ℂ) * b v * cell Q A u v := by
  let S := Ioc 0 (2*Q)
  let f (z : ℕ × ℕ) := (a z.1:ℂ) * b z.2 * wave (A / ((z.1:ℝ)*z.2))
  have split : (∑ z ∈ (S ×ˢ S).filter (fun z => band Q z.1 z.2), f z) =
      ∑ u ∈ Ioc 0 (2*Q), ∑ v ∈ Ioc 0 (2*Q), (a u:ℂ)* b v * cell Q A u v := by
    rw [sum_filter,sum_product]
    simp only [cell,S,mul_ite,mul_zero,f]
  rw [← split, freq, ← sum_fiberwise_of_maps_to (g := fun z : ℕ × ℕ => z.1*z.2)
    (t := Ioc Q (2*Q)) (by intro z hz; exact mem_Ioc.mpr (mem_filter.mp hz).2)]
  refine sum_congr rfl fun n hn => ?_
  have hpos := Nat.zero_lt_of_lt (mem_Ioc.mp hn).1
  have he : ((S ×ˢ S).filter fun z => band Q z.1 z.2).filter (fun z => z.1*z.2 = n) =
      n.divisorsAntidiagonal := by
    ext z
    simp only [mem_filter,mem_product,mem_divisorsAntidiagonal]
    refine ⟨fun h => ⟨h.2,hpos.ne'⟩,fun h => ⟨⟨?_,?_⟩,h.1⟩⟩
    · have h1 : 0 < z.1 := Nat.pos_of_ne_zero (by intro e; simp [e,hpos.ne'] at h; omega)
      have h2 : 0 < z.2 := Nat.pos_of_ne_zero (by intro e; simp [e,hpos.ne'] at h; omega)
      exact ⟨mem_Ioc.mpr ⟨h1,(Nat.le_of_dvd hpos ⟨_,h.1.symm⟩).trans (mem_Ioc.mp hn).2⟩,
        mem_Ioc.mpr ⟨h2,(Nat.le_of_dvd hpos ⟨_,h.1.symm.trans (mul_comm _ _)⟩).trans (mem_Ioc.mp hn).2⟩⟩
    · unfold band
      rw [h.1]
      exact mem_Ioc.mp hn
  rw [he,mul_apply,Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun z hz => ?_
  simp only [f, Complex.ofReal_mul, ← Nat.cast_mul, (mem_divisorsAntidiagonal.mp hz).1]
end
end Five
end

section
open Finset Filter
open scoped Topology ComplexConjugate
namespace Five
noncomputable section
open ArithmeticFunction (moebius vonMangoldt_nonneg)
open ArithmeticFunction renaming vonMangoldt → mangoldt, zeta → arithZeta

variable {Q U : ℕ} {A T : ℝ}

lemma freq_add (Q : ℕ) (A : ℝ) (f g : ArithmeticFunction ℝ) :
    freq Q A (f+g) = freq Q A f + freq Q A g := by
  simp [freq, add_mul, sum_add_distrib]

lemma af_sub (f g : ArithmeticFunction ℝ) (i : ℕ) : (f-g) i = f i - g i := rfl
lemma freq_sub (Q : ℕ) (A : ℝ) (f g : ArithmeticFunction ℝ) :
    freq Q A (f-g) = freq Q A f - freq Q A g := by
  simp [af_sub, freq, sub_mul, sum_sub_distrib]

lemma mu_bound (n : ℕ) : |(moebius:ArithmeticFunction ℝ) n| ≤ 1 := by
  rw [ArithmeticFunction.intCoe_apply]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n))

lemma band_log {v : ℕ} (h : v ≤ 2*Q) : Real.log v ≤ mass Q := by
  unfold mass
  linarith [log_nat_monotone h]

lemma freq_II (s : Size Q U A T) :
    ‖freq Q A (((moebius:ArithmeticFunction ℝ)-arithCutoff U moebius)*vaughanSecondCoeff U)‖ ≤
      26 * Q * (mass Q)^2 / Real.sqrt T := by
  let a := (moebius:ArithmeticFunction ℝ)-arithCutoff U moebius
  let b := vaughanSecondCoeff U
  have ha (u : ℕ) (h : u ∈ Ioc U (2*Q)) : ‖(a u : ℂ)‖ ≤ 1 := by
    simpa [a,af_sub,not_le.mpr (mem_Ioc.mp h).1] using mu_bound u
  have hb (v : ℕ) (h : v ∈ Ioc U (2*Q)) : ‖(b v : ℂ)‖ ≤ mass Q := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (vaughanSecondCoeff_nonneg _ _)]
    exact (vaughanSecondCoeff_le_log _ _).trans (band_log (mem_Ioc.mp h).2)
  have sub : Ioc U (2*Q) ⊆ Ioc 0 (2*Q) := fun _ h => mem_Ioc.mpr
    ⟨Nat.zero_lt_of_lt (mem_Ioc.mp h).1, (mem_Ioc.mp h).2⟩
  have he (u : ℕ) (hu : u ∈ Ioc 0 (2*Q)) (hu' : u ∉ Ioc U (2*Q)) : u ≤ U := by
    simp only [mem_Ioc] at *
    omega
  rw [freq_conv]
  refine le_trans (le_of_eq (congrArg norm ?_)) (type_two s _ _ ha hb)
  symm
  refine Eq.trans ?_ (sum_subset sub ?_)
  · refine sum_congr rfl fun u _ => sum_subset sub ?_
    intro v hv h
    simp [b,vaughanSecondCoeff_zero_of_le (he v hv h)]
  · intro u hu h
    simp [af_sub,he u hu h]

lemma freq_bound (s : Size Q U A T) (hU : U^3 ≤ Q) :
    ‖freq Q A mangoldt‖ ≤ 320 * Q * mass Q ^ 3 / T + 26 * Q * mass Q ^ 2 / Real.sqrt T := by
  have hU1 : U ≤ U^2 := by nlinarith
  have hU2 : U ≤ Q := le_trans (by nlinarith [Nat.zero_le (U*(U-1)^2)] : U ≤ U^3) hU
  have cut : freq Q A (arithCutoff U mangoldt) = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [not_le.mpr (lt_of_le_of_lt hU2 (mem_Ioc.mp hi).1)]
  have h1 : ‖freq Q A (arithCutoff U (moebius:ArithmeticFunction ℝ)*ArithmeticFunction.log)‖ ≤
      160 * (Q:ℝ) * mass Q ^ 3 / T := by
    rw [freq_conv]
    apply type_one s hU
    · intro v _
      rw [arithCutoff_apply]
      split
      · exact (mu_bound _).trans (mass_one _)
      · rw [abs_zero]; exact zero_le_one.trans (mass_one _)
    · intro v hv; simp [not_le.mpr (hU1.trans_lt hv)]
    · exact log_nat_monotone
    · simp
    · exact band_log le_rfl
  have h2 : ‖freq Q A (arithCutoff U (moebius:ArithmeticFunction ℝ)*
      arithCutoff U mangoldt*(arithZeta:ArithmeticFunction ℝ))‖ ≤
      160 * (Q:ℝ) * mass Q ^ 3 / T := by
    rw [freq_conv]
    have aux (v : ℕ) (h : v ∈ Ioc 0 (2*Q)) : ((arithZeta:ArithmeticFunction ℝ) v:ℂ) = 1 := by
      simp [ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply_ne (mem_Ioc.mp h).1.ne']
    have same := type_one s hU (arithCutoff U (moebius:ArithmeticFunction ℝ)*arithCutoff U mangoldt : ArithmeticFunction ℝ)
      (fun _ => 1) (fun n hn => (vaughanShortCoeff_abs_le U U n).trans (band_log (mem_Ioc.mp hn).2))
      (fun n hn => arithCutoff_mul_support _ _ _ _ _ (by simpa [sq] using hn))
      monotone_const zero_le_one (mass_one _)
    refine le_trans (le_of_eq (congrArg norm ?_)) same
    refine sum_congr rfl fun v _ => sum_congr rfl fun u hu => ?_
    rw [aux u hu,Complex.ofReal_one]
  rw [vaughan_identity U U,freq_add,freq_sub,freq_add,cut,zero_add,mul_assoc
    ((moebius:ArithmeticFunction ℝ)-arithCutoff U moebius)]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) (freq_II s))
  exact (add_le_add h1 h2).trans_eq (by ring)
end
end Five
end

section
open Finset Filter
open scoped Topology ComplexConjugate
namespace Five
noncomputable section

def primes (q : ℕ) := (Ioc q (2*q)).filter Nat.Prime
def weight (q : ℕ) := ∑ p ∈ primes q, Real.log p

lemma wt_eq (q : ℕ) : weight q =
    Chebyshev.theta (2*q:ℕ) - Chebyshev.theta q := by
  rw [weight,primes,Chebyshev.theta,Chebyshev.theta,Nat.floor_natCast,Nat.floor_natCast]
  rw [sum_filter,sum_filter,sum_filter,eq_sub_iff_add_eq,add_comm]
  exact sum_Ioc_consecutive _ (Nat.zero_le q) (by omega : q ≤ 2*q)

lemma wt_large : ∀ᶠ q : ℕ in atTop, (q:ℝ) ≤ weight q + weight (2*q) := by
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have H := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
    (show Tendsto (fun n : ℕ => 4*(n:ℝ)+1) atTop atTop from
      tendsto_atTop_mono (fun n => by linarith [Nat.cast_nonneg (α := ℝ) n]) tendsto_natCast_atTop_atTop)
  have J := (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop (20*|C|))
  filter_upwards [H.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/40)),J,
    eventually_ge_atTop 1] with q h j hq
  have qp : (0:ℝ) < q := by exact_mod_cast hq
  simp only [Function.comp_apply, one_mul, pow_one, add_neg_cancel_right] at h j
  have hlog := (div_lt_iff₀ (by positivity : 0 < 4*(q:ℝ))).mp h
  have g := Chebyshev.psi_ge (4*q)
  push_cast at g
  have c := hC (4*q)
  rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num] at c
  have d := Chebyshev.theta_le_log4_mul_x qp.le
  rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow] at d
  rw [wt_eq,wt_eq,show 2*(2*q) = 4*q by omega]
  push_cast
  have t := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (le_abs_self C)
    (by norm_num : (0:ℝ) ≤ 20)).trans j) (Real.sqrt_nonneg q)
  rw [Real.mul_self_sqrt qp.le] at t
  norm_num at d
  linarith [mul_lt_mul_of_pos_right Real.log_two_gt_d9 qp]

def thick (q : ℕ) := if (q:ℝ) / 2 ≤ weight q then q else 2*q
lemma thick_bounds (q : ℕ) : q ≤ thick q ∧ thick q ≤ 2*q := by unfold thick; split <;> omega
lemma thick_good : ∀ᶠ q : ℕ in atTop, (thick q:ℝ)/4 ≤ weight (thick q) := by
  filter_upwards [wt_large] with q h
  unfold thick
  split
  · linarith [Nat.cast_nonneg (α := ℝ) q]
  · push_cast; linarith
end
end Five
end

section
open Finset Filter
open scoped Topology
namespace Five
noncomputable section

lemma mass_top : Tendsto mass atTop atTop := by
  have H := Real.tendsto_log_atTop.comp
    (show Tendsto (fun n : ℕ => ((2*n:ℕ):ℝ)) atTop atTop from
     tendsto_atTop_mono (fun n => by exact_mod_cast (by omega : n ≤ 2*n)) tendsto_natCast_atTop_atTop)
  exact tendsto_atTop_mono (fun i => le_add_of_nonneg_left zero_le_one) H

lemma mass_small (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ q : ℕ in atTop, mass q ^ k ≤ (q:ℝ)^r := by
  have H := (isLittleO_log_rpow_rpow_atTop k hr).bound
    (by positivity : 0 < ((3:ℝ)^k)⁻¹)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually H,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
       (eventually_ge_atTop 1),eventually_ge_atTop 1] with q h l hq
  have qp : (0:ℝ) < q := by exact_mod_cast hq
  change 1 ≤ Real.log q at l
  simp only [Real.rpow_natCast, Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg qp.le r),
    abs_of_nonneg (pow_nonneg (zero_le_one.trans l) k)] at h
  have hm : mass q ≤ 3 * Real.log q := by
    unfold mass
    push_cast
    rw [Real.log_mul (by norm_num) qp.ne']
    linarith [Real.log_two_lt_d9]
  refine (pow_le_pow_left₀ (zero_le_one.trans (mass_one q)) hm k).trans ?_
  rw [mul_pow,mul_comm]
  exact (le_inv_mul_iff₀' (by positivity : (0:ℝ) < 3^k)).mp h

def cut (q : ℕ) := ⌊(q:ℝ)^(1/4:ℝ)⌋₊

lemma cut_cube {q : ℕ} (h : 1 ≤ q) : cut q ^ 3 ≤ q := by
  have hq : (1:ℝ) ≤ q := by exact_mod_cast h
  suffices ((cut q):ℝ)^3 ≤ (q:ℝ) by exact_mod_cast this
  have hc : (cut q:ℝ) ≤ (q:ℝ)^(1/4:ℝ) := Nat.floor_le (by positivity)
  refine (pow_le_pow_left₀ (by positivity) hc 3).trans ?_
  rw [← Real.rpow_mul_natCast (by positivity)]
  exact Real.rpow_le_self_of_one_le hq (by norm_num)

lemma size_event {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ q : ℕ in atTop, ∀ A : ℝ, (q:ℝ)^(1+δ) ≤ |A| → |A| ≤ (q:ℝ)^(1+1/8:ℝ) →
      Size q (cut q) A (mass q ^ 10) := by
  filter_upwards [mass_small 21 hd,mass_small 11 (by norm_num : (0:ℝ)<1/8),
    mass_top.eventually (eventually_ge_atTop 12),eventually_ge_atTop 1] with q l u m hq
  intro A h g
  have qp : (0:ℝ)<q := by exact_mod_cast hq
  have hp := Real.one_le_rpow (by exact_mod_cast hq : (1:ℝ) ≤ q) (by norm_num : (0:ℝ) ≤ 1/8)
  have he : (q:ℝ)^(1/4:ℝ) = ((q:ℝ)^(1/8:ℝ))^2 := by
    rw [← Real.rpow_mul_natCast qp.le]; norm_num
  have hc := Nat.lt_floor_add_one ((q:ℝ)^(1/4:ℝ))
  change (q:ℝ)^(1/4:ℝ) < (cut q:ℝ)+1 at hc
  rw [he] at hc
  have m1 := mass_one q
  have m10 := one_le_pow₀ m1 (n:=10)
  have hm : 12 * mass q ^ 10 ≤ (q:ℝ)^(1/8:ℝ) := by
    rw [pow_succ' _ 10] at u
    exact (mul_le_mul_of_nonneg_right m (by linarith : 0 ≤ mass q^10)).trans u
  have hhi : 6 * (q:ℝ)^(1/8:ℝ) * mass q ^ 10 ≤ cut q := by
    nlinarith [mul_le_mul_of_nonneg_left hm (zero_le_one.trans hp)]
  refine ⟨qp,m10,?_,?_,?_⟩
  · nlinarith
  · rw [Real.rpow_add qp,Real.rpow_one] at h
    refine le_trans ?_ h
    have H := mul_le_mul_of_nonneg_left l qp.le
    rw [show 21 = 10*2+1 by rfl, pow_succ, pow_mul] at H
    nlinarith [mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ (q:ℝ)*(mass q^10)^2)]
  · rw [Real.rpow_add qp,Real.rpow_one] at g
    nlinarith [mul_le_mul_of_nonneg_right g (by linarith : 0 ≤ mass q^10),
      mul_le_mul_of_nonneg_left hhi qp.le]
end
end Five
end

section
open Finset Filter
open scoped Topology
namespace Five
noncomputable section

def pwave (q : ℕ) (A : ℝ) : ℂ :=
  ∑ p ∈ primes q, (Real.log p:ℂ) * wave (A / p)

lemma prime_omit (q : ℕ) (A : ℝ) :
    ‖pwave q A - freq q A ArithmeticFunction.vonMangoldt‖ ≤
      Chebyshev.psi (2*q:ℕ) - Chebyshev.theta (2*q:ℕ) := by
  let f (n : ℕ) := (ArithmeticFunction.vonMangoldt n:ℂ) * wave (A / n)
  have he : pwave q A = ∑ n ∈ primes q, f n := by
    refine sum_congr rfl fun n hn => ?_
    simp only [f, ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hn).2]
  rw [he,primes,freq,← sum_filter_add_sum_filter_not (Ioc q (2*q)) Nat.Prime f,
    ← sub_sub, sub_self, zero_sub, norm_neg, Chebyshev.psi_sub_theta_eq_sum_not_prime,
    Nat.floor_natCast]
  refine (norm_sum_le _ _).trans (le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (s := (Ioc q (2*q)).filter (fun n => ¬n.Prime)) ?_ ?_))
  · apply sum_le_sum
    intro n _
    simp [f,norm_mul,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  · intro n hn
    obtain ⟨h,j⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp h).1,(mem_Ioc.mp h).2⟩,j⟩
  · exact fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg

lemma large_freq {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ q : ℕ in atTop, ∀ A : ℝ, (q:ℝ)^(1+δ) ≤ |A| → |A| ≤ (q:ℝ)^(1+1/8:ℝ) →
      ‖pwave q A‖ ≤ 347 * q / mass q := by
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  filter_upwards [size_event hd, mass_small 2 (by norm_num : (0:ℝ)<1/2),
    mass_top.eventually (eventually_ge_atTop (2*|C|)), eventually_ge_atTop 1] with q H h m hq
  intro A hA hB
  have qp : (0:ℝ) < q := by exact_mod_cast hq
  have m1 := mass_one q
  have mp : 0 < mass q := by linarith
  have hsmall : Chebyshev.psi (2*q:ℕ) - Chebyshev.theta (2*q:ℕ) ≤ (q:ℝ)/mass q := by
    refine (hC _).trans ?_
    rw [← Real.sqrt_eq_rpow] at h
    push_cast
    rw [le_div_iff₀ mp]
    have h2 : Real.sqrt (2*q) ≤ 2 * Real.sqrt q := by
      rw [Real.sqrt_mul (by norm_num)]
      gcongr; norm_num
    calc
      _ ≤ |C| * (2 * Real.sqrt q) * mass q := by gcongr; exact le_abs_self _
      _ = Real.sqrt q * ((2*|C|) * mass q) := by ring
      _ ≤ Real.sqrt q * (mass q * mass q) := by gcongr
      _ ≤ Real.sqrt q * Real.sqrt q := by rw [← sq (mass q)]; gcongr
      _ = _ := Real.mul_self_sqrt qp.le
  refine (norm_le_norm_sub_add _ (freq q A ArithmeticFunction.vonMangoldt)).trans
    ((add_le_add ((prime_omit q A).trans hsmall)
      (freq_bound (H A hA hB) (cut_cube hq))).trans ?_)
  rw [show 10 = 5 * 2 by rfl, pow_mul, Real.sqrt_sq (by positivity)]
  have he (k : ℕ) : 1 ≤ mass q^k := one_le_pow₀ m1
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left (he 6) qp.le,
    mul_le_mul_of_nonneg_left (he 2) (by positivity : 0 ≤ (q:ℝ)*mass q^4)]
end
end Five
end

section
open Finset Filter UnitAddTorus
open scoped Topology
namespace Five
noncomputable section

def avg (q : ℕ) (g : ℕ → ℂ) : ℂ :=
  (∑ p ∈ primes q, (Real.log p : ℂ) * g p) / (weight q:ℂ)

lemma avg_const {q : ℕ} (h : 0 < weight q) (c : ℂ) : avg q (fun _ => c) = c := by
  have hw : (weight q:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  rw [avg, ← sum_mul, div_eq_iff hw, mul_comm c, weight, Complex.ofReal_sum]

lemma avg_add (q : ℕ) (f g : ℕ → ℂ) : avg q (fun i => f i + g i) = avg q f + avg q g := by
  simp only [avg,mul_add,sum_add_distrib,add_div]
lemma avg_sub (q : ℕ) (f g : ℕ → ℂ) : avg q (fun i => f i - g i) = avg q f - avg q g := by
  simp only [avg,mul_sub,sum_sub_distrib,sub_div]
lemma avg_mul (q : ℕ) (c : ℂ) (f : ℕ → ℂ) : avg q (fun i => c * f i) = c * avg q f := by
  simp only [avg, mul_div_assoc', mul_sum, mul_left_comm c]

lemma avg_le {q : ℕ} (h : 0 < weight q) {g : ℕ → ℂ} {B : ℝ} (hb : ∀ p ∈ primes q, ‖g p‖ ≤ B) :
    ‖avg q g‖ ≤ B := by
  rw [avg,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,div_le_iff₀ h,weight,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.log_natCast_nonneg p),mul_comm B]
  exact mul_le_mul_of_nonneg_left (hb _ hp) (Real.log_natCast_nonneg p)

lemma avg_lower {q : ℕ} (h : 0 < weight q) {g : ℕ → ℂ} {B : ℝ} (hb : ∀ p ∈ primes q, B ≤ (g p).re) :
    B ≤ (avg q g).re := by
  rw [avg,Complex.div_ofReal_re,le_div_iff₀ h,weight,mul_sum,Complex.re_sum]
  refine sum_le_sum fun p hp => ?_
  rw [Complex.re_ofReal_mul,mul_comm B]
  exact mul_le_mul_of_nonneg_left (hb _ hp) (Real.log_natCast_nonneg p)

variable {D : Type} [Fintype D]
lemma mfadd (k : D → ℤ) (x y : UnitAddTorus D) :
    mFourier k (x+y) = mFourier k x * mFourier k y := by
  simp [mFourier,fourier_apply,smul_add,AddCircle.toCircle_add,prod_mul_distrib]

lemma mfnorm (k : D → ℤ) (x : UnitAddTorus D) : ‖mFourier k x‖ = 1 := by
  simp [mFourier,fourier_apply,norm_prod,Circle.norm_coe]

end
end Five
end

section
open Finset Filter UnitAddTorus
open scoped Topology
namespace Five
noncomputable section

variable {D I : Type} [Fintype D] {l : Filter I} {q : I → ℕ}
    {x y : I → ℕ → UnitAddTorus D}

def agrees (l : Filter I) (q : I → ℕ) (x y : I → ℕ → UnitAddTorus D)
    (f : C(UnitAddTorus D,ℂ)) : Prop :=
  Tendsto (fun i => avg (q i) (fun p => f (x i p)) - avg (q i) (fun p => f (y i p))) l (𝓝 0)

lemma agrees_span (hf : ∀ k : D → ℤ, agrees l q x y (mFourier k))
    {f : C(UnitAddTorus D,ℂ)} (h : f ∈ Submodule.span ℂ (Set.range mFourier)) :
    agrees l q x y f := by
  induction h using Submodule.span_induction with
  | mem f h => obtain ⟨k,rfl⟩ := h; exact hf k
  | zero => simp [agrees,tendsto_const_nhds]
  | add f g _ _ a b =>
    unfold agrees at *
    simpa only [ContinuousMap.add_apply,avg_add,add_sub_add_comm,add_zero] using a.add b
  | smul a f _ h =>
    unfold agrees at *
    simpa only [ContinuousMap.smul_apply,smul_eq_mul,avg_mul,← mul_sub,mul_zero] using h.const_mul a

lemma agrees_all (hw : ∀ᶠ i in l, 0 < weight (q i))
    (hf : ∀ k : D → ℤ, agrees l q x y (mFourier k))
    (f : C(UnitAddTorus D,ℂ)) : agrees l q x y f := by
  have hc : f ∈ closure (↑(Submodule.span ℂ (Set.range (mFourier (d := D)))) :
      Set C(UnitAddTorus D,ℂ)) := by
    change f ∈ (Submodule.span ℂ (Set.range mFourier)).topologicalClosure
    rw [span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  unfold agrees
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨g,hg,hfg⟩ := Metric.mem_closure_iff.mp hc (ε/3) (by positivity)
  rw [dist_eq_norm] at hfg
  have H := agrees_span hf hg
  unfold agrees at H
  filter_upwards [hw,Metric.tendsto_nhds.mp H (ε/3) (by positivity)] with i hi h
  have small (z : ℕ → UnitAddTorus D) :
      ‖avg (q i) (fun p => f (z p)) - avg (q i) (fun p => g (z p))‖ < ε/3 := by
    rw [← avg_sub]
    exact lt_of_le_of_lt (avg_le hi fun p _ => (f-g).norm_coe_le_norm (z p)) hfg
  rw [dist_zero_right] at h ⊢
  let a := fun (F : C(UnitAddTorus D,ℂ)) (z : ℕ → UnitAddTorus D) => avg (q i) (fun p => F (z p))
  change ‖a f (x i) - a f (y i)‖ < ε
  rw [show a f (x i) - a f (y i) =
      (a f (x i)-a g (x i)) + (a g (x i)-a g (y i)) - (a f (y i)-a g (y i)) by abel]
  refine lt_of_le_of_lt (norm_sub_le _ _) (lt_of_le_of_lt
    (add_le_add_left (norm_add_le _ _) _) ?_)
  exact lt_of_lt_of_eq (add_lt_add (add_lt_add (small (x i)) h) (small (y i))) (by ring)
end
end Five
end

section
open Finset Filter UnitAddTorus
open scoped Topology
namespace Five
noncomputable section

variable {D I : Type} [Fintype D] {l : Filter I} {q : I → ℕ}
    {x : I → ℕ → UnitAddTorus D}

def visible (l : Filter I) (q : I → ℕ) (x : I → ℕ → UnitAddTorus D) (z : UnitAddTorus D) :=
    ∀ f : C(UnitAddTorus D,ℂ), (∀ t, 0 ≤ (f t).re) →
    Tendsto (fun i => avg (q i) (fun p => f (x i p))) l (𝓝 0) → (f z).re ≤ 0

lemma some_visible [l.NeBot] (hw : ∀ᶠ i in l, 0 < weight (q i)) (x : I → ℕ → UnitAddTorus D) :
    ∃ z, visible l q x z := by
  classical
  by_contra! h
  unfold visible at h
  push Not at h
  choose f hf ht hp using h
  let V (z : UnitAddTorus D) := {u | 0 < (f z u).re}
  have vo (z) : IsOpen (V z) := isOpen_lt continuous_const (by fun_prop)
  have hc : Set.univ ⊆ ⋃ z, V z := fun z _ => Set.mem_iUnion.mpr ⟨z,hp z⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover _ vo hc
  let F (u : UnitAddTorus D) := ∑ z ∈ s, f z u
  have pos (u) : 0 < (F u).re := by
    obtain ⟨v,hv⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ u))
    obtain ⟨hv,hu⟩ := Set.mem_iUnion.mp hv
    unfold F
    rw [Complex.re_sum]
    exact sum_pos' (fun z _ => hf z u) ⟨v,hv,hu⟩
  obtain ⟨u,_,hm⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (f := fun t => (F t).re) (by unfold F; fun_prop)
  have H : Tendsto (fun i => avg (q i) (fun p => F (x i p))) l (𝓝 0) := by
    have H := tendsto_finsetSum s (fun z _ => ht z)
    simp only [sum_const_zero] at H
    refine H.congr (fun i => ?_)
    simp only [avg,F,mul_sum,← sum_div]
    rw [sum_comm]
  have hle : (F u).re ≤ (0:ℂ).re := by
    apply ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp H)
    filter_upwards [hw] with i hi
    exact avg_lower hi fun _ _ => hm (Set.mem_univ _)
  exact (pos u).not_ge hle

lemma visible_char {z : UnitAddTorus D} (hz : visible l q x z)
    (hw : ∀ᶠ i in l, 0 < weight (q i)) {k : D → ℤ}
    (ht : Tendsto (fun i => avg (q i) (fun p => mFourier k (x i p))) l (𝓝 1)) :
    mFourier k z = 1 := by
  have H : Tendsto (fun i => avg (q i) (fun p => (1-mFourier k) (x i p))) l (𝓝 0) := by
    have hc : Tendsto (fun i => avg (q i) (fun _ => 1)) l (𝓝 1) :=
      tendsto_const_nhds.congr' (hw.mono fun _ h => (avg_const h 1).symm)
    simp only [ContinuousMap.sub_apply,ContinuousMap.one_apply,avg_sub]
    simpa using hc.sub ht
  have hk := hz _ (fun t => by
    simp only [ContinuousMap.sub_apply,ContinuousMap.one_apply,Complex.sub_re,Complex.one_re]
    exact sub_nonneg.mpr ((Complex.re_le_norm _).trans (mfnorm k t).le)) H
  simp only [ContinuousMap.sub_apply,ContinuousMap.one_apply,Complex.sub_re,Complex.one_re] at hk
  apply sub_eq_zero.mp
  apply Complex.normSq_eq_zero.mp
  rw [Complex.normSq_sub, Complex.normSq_eq_norm_sq,mfnorm]
  simp
  linarith [(Complex.re_le_norm (mFourier k z)).trans (mfnorm k z).le]
end
end Five
end

section
open Finset Filter UnitAddTorus
open scoped Topology
namespace Five
noncomputable section

variable {D I : Type} [Fintype D] {l : Filter I} {q : I → ℕ}
    {x : I → ℕ → UnitAddTorus D}

lemma visible_target [l.NeBot] (hw : ∀ᶠ i in l, 0 < weight (q i))
    (y : UnitAddTorus D)
    (hd : ∀ k : D → ℤ, Tendsto (fun i => avg (q i) (fun p => mFourier k (x i p))) l (𝓝 0) ∨
      (mFourier k y = 1 ∧ Tendsto (fun i => avg (q i) (fun p => mFourier k (x i p))) l (𝓝 1))) :
    visible l q x y := by
  obtain ⟨z,hz⟩ := some_visible hw x
  let t := y-z
  let w (i : I) (p : ℕ) := t+x i p
  have H (k : D → ℤ) : agrees l q w x (mFourier k) := by
    unfold agrees w
    simp only [mfadd,avg_mul]
    rcases hd k with h|⟨hy,h⟩
    · simpa only [mul_zero,sub_zero] using (h.const_mul (mFourier k t)).sub h
    · have he : mFourier k y = mFourier k t * mFourier k z := by
        rw [← mfadd,show t+z = y by simp [t]]
      rw [visible_char hz hw h,mul_one] at he
      simp only [← he,hy,one_mul,sub_self]
      exact tendsto_const_nhds
  intro f hf h
  let g : C(UnitAddTorus D,ℂ) := ⟨fun u => f (t+u), by fun_prop⟩
  have ht := agrees_all hw H f
  unfold agrees at ht
  have hg : Tendsto (fun i => avg (q i) (fun p => g (x i p))) l (𝓝 0) := by
    change Tendsto (fun i => avg (q i) (fun p => f (w i p))) l (𝓝 0)
    simpa only [sub_add_cancel,add_zero] using ht.add h
  have he := hz g (fun u => hf _) hg
  change (f (t+z)).re ≤ 0 at he
  simpa [t] using he

lemma visible_hits {y : UnitAddTorus D} (h : visible l q x y)
    (f : C(UnitAddTorus D, ℂ)) (hf : ∀ t, 0 ≤ (f t).re) (hp : 0 < (f y).re)
    (hr : ∀ t, (f t).im = 0) :
    ∃ᶠ i in l, ∃ p ∈ primes (q i), 0 < (f (x i p)).re := by
  by_contra hn
  rw [not_frequently] at hn
  push Not at hn
  refine hp.not_ge (h f hf (tendsto_const_nhds.congr' ?_))
  filter_upwards [hn] with i hi
  simp only [avg]
  symm
  rw [sum_eq_zero, zero_div]
  intro p hq
  have he : f (x i p) = 0 := Complex.ext ((hi p hq).antisymm (hf _)) (hr _)
  rw [he,mul_zero]
end
end Five
end

section
open Finset Filter UnitAddTorus
open scoped Topology
namespace Five
noncomputable section

variable {D I : Type} [Fintype D] {l : Filter I} {q : I → ℕ} {a : I → ℝ}

def phase (e : D → ℝ) (p : ℝ) : UnitAddTorus D := fun j => ↑(e j / p / 2)

def lin (k e : D → ℝ) := ∑ j, k j * e j

def freqAt (k : D → ℤ) (e : D → ℝ) := Real.pi * lin (fun j => k j) e

lemma mfphase (e : D → ℝ) (k : D → ℤ) (p : ℝ) :
    mFourier k (phase e p) = wave (freqAt k e / p) := by
  simp only [mFourier, ContinuousMap.coe_mk,phase, fourier_coe_apply, ← Complex.exp_sum,
    wave,freqAt,lin,mul_sum, sum_div, Complex.ofReal_sum, sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  push_cast
  ring

lemma cancel_big (hq : Tendsto q l atTop)
    (hw : ∀ᶠ i in l, (q i:ℝ)/4 ≤ weight (q i))
    {δ : ℝ} (hd : 0 < δ)
    (h : ∀ᶠ i in l, (q i:ℝ)^(1+δ) ≤ |a i| ∧ |a i| ≤ (q i:ℝ)^(1+1/8:ℝ)) :
    Tendsto (fun i => avg (q i) (fun p => wave (a i / p))) l (𝓝 0) := by
  have H := (mass_top.comp hq).inv_tendsto_atTop.const_mul (1388:ℝ)
  rw [mul_zero] at H
  refine squeeze_zero_norm' ?_ H
  filter_upwards [h,hw,hq.eventually (large_freq hd),hq.eventually (eventually_ge_atTop 1)]
    with i hi hiw hL hq1
  have qp : (0:ℝ)<q i := by exact_mod_cast hq1
  have wp : 0 < weight (q i) := by linarith
  have mp : 0 < mass (q i) := by linarith [mass_one (q i)]
  change ‖pwave (q i) (a i) / (weight (q i):ℂ)‖ ≤ 1388 * (mass (q i))⁻¹
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos wp]
  refine (div_le_div_of_nonneg_right (hL _ hi.1 hi.2) wp.le).trans ?_
  field_simp
  linarith

lemma cancel_small (hq : Tendsto q l atTop)
    (hw : ∀ᶠ i in l, 0 < weight (q i))
    (h : Tendsto (fun i => a i / (q i:ℝ)) l (𝓝 0)) :
    Tendsto (fun i => avg (q i) (fun p => wave (a i / p))) l (𝓝 1) := by
  have H := h.abs.const_mul 2
  rw [abs_zero,mul_zero] at H
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ H
  filter_upwards [hq.eventually (eventually_ge_atTop 1),hw,
    h.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1))] with i hi hiw h1
  have qp : (0:ℝ)<q i := by exact_mod_cast hi
  rw [← avg_const hiw 1,← avg_sub]
  refine avg_le hiw fun p hp => ?_
  have hqp : (q i:ℝ)<p := by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1
  have hu : ‖((↑(a i / p)):ℂ) * Complex.I‖ ≤ |a i / q i| := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_div,
      abs_of_pos qp,abs_of_pos (qp.trans hqp)]
    gcongr
  exact (Complex.norm_exp_sub_one_le (hu.trans h1.le)).trans
    (mul_le_mul_of_nonneg_left hu (by norm_num))

end
end Five
end

section
open Finset Filter
open scoped Topology
namespace Five
noncomputable section

variable {I : Type} {l : Filter I} {n : I → ℕ} {a b : ℝ}

lemma power_gap (hn : Tendsto n l atTop) (hab : a < b) (c : ℝ) :
    ∀ᶠ i in l, c * (n i:ℝ)^a ≤ (n i:ℝ)^b := by
  have H := (tendsto_rpow_atTop (sub_pos.mpr hab)).comp (tendsto_natCast_atTop_atTop.comp hn)
  filter_upwards [H.eventually (eventually_ge_atTop c), hn.eventually (eventually_ge_atTop 1)]
    with i hi hi'
  have hp : (0:ℝ) < n i := by exact_mod_cast hi'
  change c ≤ (n i:ℝ)^(b-a) at hi
  rwa [Real.rpow_sub hp, le_div_iff₀ (by positivity)] at hi

lemma power_vanish (hn : Tendsto n l atTop) (hab : a < b) {f g : I → ℝ}
    (h : ∀ᶠ i in l, |f i| ≤ (n i:ℝ)^a) (k : ∀ᶠ i in l, (n i:ℝ)^b ≤ g i) :
    Tendsto (fun i => f i / g i) l (𝓝 0) := by
  have H := (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp (tendsto_natCast_atTop_atTop.comp hn)
  refine squeeze_zero_norm' ?_ H
  filter_upwards [h,k,hn.eventually (eventually_ge_atTop 1)] with i hi ki ni
  have hp : (0:ℝ) < n i := by exact_mod_cast ni
  change ‖f i / g i‖ ≤ (n i:ℝ)^(-(b-a))
  rw [neg_sub, Real.rpow_sub hp,Real.norm_eq_abs,abs_div,abs_of_pos (lt_of_lt_of_le (by positivity) ki)]
  gcongr

def probe (r : ℝ) (N : ℕ) := thick ⌊(N:ℝ)^r⌋₊

lemma probe_top (hn : Tendsto n l atTop) (ha : 0 < a) :
    Tendsto (fun i => probe a (n i)) l atTop := by
  exact tendsto_atTop_mono (fun _ => (thick_bounds _).1)
    (tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop.comp hn)))

lemma probe_mass (hn : Tendsto n l atTop) (ha : 0 < a) :
    ∀ᶠ i in l, (probe a (n i):ℝ)/4 ≤ weight (probe a (n i)) := by
  exact (tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop ha).comp
    (tendsto_natCast_atTop_atTop.comp hn))).eventually thick_good

lemma probe_upper (hn : Tendsto n l atTop) (hab : a < b) :
    ∀ᶠ i in l, (probe a (n i):ℝ) ≤ (n i:ℝ)^b := by
  filter_upwards [power_gap hn hab 2] with i h
  let j := ⌊(n i:ℝ)^a⌋₊
  have hk : (thick j:ℝ) ≤ 2*(j:ℝ) := by exact_mod_cast (thick_bounds j).2
  exact hk.trans ((mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)).trans h)

lemma probe_lower (hn : Tendsto n l atTop) (hab : a < b) (hb : 0 < b) :
    ∀ᶠ i in l, (n i:ℝ)^a ≤ (probe b (n i):ℝ) := by
  filter_upwards [power_gap hn hab 2, ((tendsto_rpow_atTop hb).comp
    (tendsto_natCast_atTop_atTop.comp hn)).eventually (eventually_ge_atTop 2)] with i h hi
  let j := ⌊(n i:ℝ)^b⌋₊
  have hk : (j:ℝ) ≤ thick j := by exact_mod_cast (thick_bounds j).1
  apply le_trans _ hk
  unfold j
  change (2:ℝ) ≤ (n i:ℝ)^b at hi
  linarith [Nat.lt_floor_add_one ((n i:ℝ)^b)]
end
end Five
end

section
open Finset Filter
open scoped Topology
namespace Five
noncomputable section

variable {I J : Type} {n : I → ℕ} {a b : ℝ}

def dich (l : Filter I) (n : I → ℕ) (f : I → ℝ) (r : ℝ) : Prop :=
  (∃ a : ℝ, a < r ∧ ∀ᶠ i in l, |f i| ≤ (n i:ℝ)^a) ∨
  (∃ b : ℝ, r < b ∧ ∀ᶠ i in l, (n i:ℝ)^b ≤ |f i|)

lemma choose_exp [Countable J] (l : Ultrafilter I) (n : I → ℕ) (f : J → I → ℝ) :
    ∃ r : ℝ, 91/100 < r ∧ r < 92/100 ∧ ∀ j, dich l n (f j) r := by
  let B (j : J) := {r : ℝ | ¬dich l n (f j) r}
  have HH (j : J) {a b : ℝ} (ha : a ∈ B j) (hb : b ∈ B j) : ¬ a < b := by
    intro h
    obtain ⟨r,h1,h2⟩ := exists_between h
    rcases Ultrafilter.eventually_or.mp (Eventually.of_forall
      (fun i => le_total |f j i| ((n i:ℝ)^r)) :
        ∀ᶠ i in (l:Filter I), |f j i| ≤ (n i:ℝ)^r ∨ (n i:ℝ)^r ≤ |f j i|) with h|h
    · exact hb (Or.inl ⟨r,h2,h⟩)
    · exact ha (Or.inr ⟨r,h1,h⟩)
  have hc : (⋃ j, B j).Countable := Set.countable_iUnion (fun j =>
    Set.Subsingleton.countable (fun _ hx _ hy => le_antisymm (not_lt.mp (HH j hy hx))
      (not_lt.mp (HH j hx hy))))
  obtain ⟨r,⟨h1,h2⟩,hr⟩ := (hc.dense_compl ℝ).inter_open_nonempty
    (Set.Ioo (91/100:ℝ) (92/100)) isOpen_Ioo (Set.nonempty_Ioo.mpr (by norm_num))
  exact ⟨r,h1,h2,fun j => Classical.byContradiction fun h => hr (Set.mem_iUnion.mpr ⟨j,h⟩)⟩

lemma dich_bound {l : Filter I} {f : I → ℝ} {r : ℝ} (hr : 0 < r)
    (hn : Tendsto n l atTop) (hf : dich l n f r) :
    Tendsto (fun i => f i / (probe r (n i):ℝ)) l (𝓝 0) ∨
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in l, (probe r (n i):ℝ)^(1+δ) ≤ |f i| := by
  rcases hf with ⟨a,ha,h⟩ | ⟨b,hb,h⟩
  · obtain ⟨c,ac,cr⟩ := exists_between ha
    exact Or.inl (power_vanish hn ac h (probe_lower hn cr hr))
  · obtain ⟨c,rc,cb⟩ := exists_between hb
    have cp := hr.trans rc
    have H := (lt_div_iff₀ cp).mpr (by simpa using cb : 1*c < b)
    refine Or.inr ⟨b/c-1,by linarith,?_⟩
    filter_upwards [probe_upper hn rc,h] with i hi hi'
    rw [show 1+(b/c-1) = b/c by ring]
    refine le_trans (Real.rpow_le_rpow (by positivity) hi (by linarith : 0 ≤ b/c)) ?_
    rw [← Real.rpow_mul (by positivity),mul_div_cancel₀ _ cp.ne']
    exact hi'
end
end Five
end

section
open Finset Filter
open scoped Topology
namespace Five
noncomputable section

variable {D I : Type} [Fintype D]

lemma project (l : Filter I) (e : I → D → ℝ) (q : I → ℕ) :
    ∃ b : I → D → ℝ,
      (∀ j, Tendsto (fun i => (e i j-b i j) / (q i:ℝ)) l (𝓝 0)) ∧
      ∀ k : D → ℝ, Tendsto (fun i => lin k (e i) / (q i:ℝ)) l (𝓝 0) →
        ∀ i, lin k (b i) = 0 := by
  classical
  let V : Submodule ℝ (D → ℝ) := {
    carrier := {k | Tendsto (fun i => lin k (e i) / (q i:ℝ)) l (𝓝 0)}
    zero_mem' := by simp [lin,tendsto_const_nhds]
    add_mem' := by
      intro k m hk hm
      simp only [Set.mem_ofPred] at *
      simpa only [lin,Pi.add_apply,add_mul,sum_add_distrib,add_div,add_zero] using hk.add hm
    smul_mem' := by
      intro r k hk
      simp only [Set.mem_ofPred] at *
      simpa only [lin,Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,mul_div_assoc,mul_zero]
        using hk.const_mul r }
  obtain ⟨W,hw⟩ := V.exists_isCompl
  let P := V.projection W hw
  let d (j : D) : D → ℝ := Pi.single j 1
  let b (i : I) (j : D) := e i j - lin (P (d j)) (e i)
  refine ⟨b,?_,?_⟩
  · intro j
    have H : P (d j) ∈ V := (V.projectionOnto W hw (d j)).property
    change Tendsto (fun i => lin (P (d j)) (e i) / (q i:ℝ)) l (𝓝 0) at H
    simpa only [b,sub_sub_cancel] using H
  · intro k hk i
    have hd : ∑ j, k j • d j = k := by
      ext t
      simp [Finset.sum_apply,d,Pi.single_apply]
    have he : ∑ j, k j • P (d j) = k := by
      simp only [← map_smul,← map_sum,hd]
      exact Submodule.projection_apply_of_mem_left hw (show k ∈ V from hk)
    have hsum : ∑ j, k j * lin (P (d j)) (e i) = lin k (e i) := by
      calc
        _ = lin (∑ j, k j • P (d j)) (e i) := by
          simp only [lin,mul_sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul,mul_assoc]
          rw [sum_comm]
        _ = _ := by rw [he]
    change ∑ j, k j * (e i j - lin (P (d j)) (e i)) = 0
    simp only [mul_sub,sum_sub_distrib]
    rw [hsum]; exact sub_self _
end
end Five
end

section
open Finset Filter UnitAddTorus
open scoped Topology
namespace Five
noncomputable section

variable {D I : Type} [Fintype D] {l : Filter I} {n : I → ℕ} {e : I → D → ℝ}

lemma freq_growth {q : I → ℕ} (hn : Tendsto n l atTop)
    (hq : ∀ᶠ i in l, (n i:ℝ)^(9/10:ℝ) ≤ q i)
    (he : ∀ i j, |e i j| ≤ n i) (k : D → ℤ) :
    ∀ᶠ i in l, |freqAt k (e i)| ≤ (q i:ℝ)^(1+1/8:ℝ) := by
  let c := Real.pi * ∑ j, |(k j:ℝ)|
  filter_upwards [hq,power_gap hn (by norm_num : (1:ℝ)<(9/10)*(1+1/8)) c] with i hi h
  rw [Real.rpow_one,Real.rpow_mul (by positivity)] at h
  refine le_trans ?_ (h.trans (Real.rpow_le_rpow (by positivity) hi (by norm_num)))
  unfold freqAt lin c
  rw [abs_mul,abs_of_pos Real.pi_pos,mul_assoc,sum_mul]
  apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (he i j) (abs_nonneg _)

lemma make_probes (L : Ultrafilter I) (hn : Tendsto n L atTop) (he : ∀ i j, |e i j| ≤ n i) :
    ∃ (q : I → ℕ) (b : I → D → ℝ),
      (∀ᶠ i in (L:Filter I), (n i:ℝ)^(9/10:ℝ) ≤ q i ∧ (q i:ℝ) ≤ (n i:ℝ)^(93/100:ℝ)) ∧
      (∀ j, Tendsto (fun i => (e i j - b i j) / (q i:ℝ)) L (𝓝 0)) ∧
      (∀ k : D → ℝ, Tendsto (fun i => lin k (e i) / (q i:ℝ)) L (𝓝 0) → ∀ i, lin k (b i) = 0) ∧
      ∀ i p, visible L q (fun t u => phase (e t) u) (phase (b i) p) := by
  classical
  obtain ⟨r,hr,hr',hd⟩ := choose_exp L n (fun k : D → ℤ => fun i => freqAt k (e i))
  have hr0 : 0 < r := by linarith
  let q := fun i => probe r (n i)
  have hlo : ∀ᶠ i in (L:Filter I), (n i:ℝ)^(9/10:ℝ) ≤ q i := probe_lower hn (by linarith) hr0
  have ht : Tendsto q (L:Filter I) atTop := probe_top hn hr0
  have hw : ∀ᶠ i in (L:Filter I), (q i:ℝ)/4 ≤ weight (q i) := probe_mass hn hr0
  have hp : ∀ᶠ i in (L:Filter I), 0 < weight (q i) := by
    filter_upwards [ht.eventually (eventually_ge_atTop 1),hw] with i hi h
    linarith [show (1:ℝ) ≤ q i by exact_mod_cast hi]
  obtain ⟨b,hb,hb'⟩ := project L e q
  refine ⟨q,b,hlo.and (probe_upper hn (by linarith)),hb,hb',fun i p => visible_target hp _ ?_⟩
  intro k
  simp only [mfphase]
  rcases dich_bound hr0 hn (hd k) with h|⟨δ,hδ,ha⟩
  · right
    refine ⟨?_, cancel_small ht hp h⟩
    have hu : Tendsto (fun i => lin (fun j => (k j:ℝ)) (e i) / (q i:ℝ)) L (𝓝 0) := by
      have hh := h.div_const Real.pi
      simp only [freqAt,mul_div_assoc, mul_div_cancel_left₀ _ Real.pi_ne_zero,zero_div] at hh
      exact hh
    rw [freqAt,hb' _ hu i]
    simp [wave]
  · exact Or.inl (cancel_big ht hw hδ (ha.and (freq_growth hn hlo he k)))
end
end Five
end

section
open Finset Filter UnitAddTorus
open scoped Topology
namespace Five
noncomputable section

def sn (t : AddCircle (1:ℝ)) := (fourier 1 t).im

lemma cont_sn : Continuous sn := by unfold sn; fun_prop

lemma sn_eq (a p : ℝ) : sn (↑(a/p/2)) = Real.sin (a/p * Real.pi) := by
  rw [sn,fourier_coe_apply]
  push_cast
  rw [show 2 * (Real.pi:ℂ) * Complex.I * 1 * ((a:ℂ)/p/2) / 1 =
    (a/p*Real.pi:ℝ)*Complex.I by push_cast; ring]
  simp [Complex.exp_im]

lemma sin_sign {p : ℕ} (a : ℕ) (hp : 0 < p) :
    0 ≤ (-1:ℝ)^(a/p) * Real.sin ((a:ℝ) / p * Real.pi) := by
  have pp : (0:ℝ)<p := by exact_mod_cast hp
  have hl : (↑(a/p:ℕ):ℝ) ≤ (a:ℝ)/p := (le_div_iff₀ pp).mpr (by exact_mod_cast Nat.div_mul_le_self a p)
  have hu : (a:ℝ)/p < ↑(a/p:ℕ)+1 := (div_lt_iff₀ pp).mpr
    (by exact_mod_cast (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (a/p)))
  let x := (a:ℝ)/p - ↑(a/p:ℕ)
  have hx : 0 ≤ x := sub_nonneg.mpr hl
  have hx' : x ≤ 1 := by unfold x; linarith
  rw [show (a:ℝ)/p*Real.pi = x*Real.pi + ↑(a/p:ℕ)*Real.pi by unfold x; ring,
    Real.sin_add_nat_mul_pi,← mul_assoc,← sq,← pow_mul,mul_comm (a/p),pow_mul]
  simpa using Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hx Real.pi_pos.le)
    (mul_le_of_le_one_left Real.pi_pos.le hx')

lemma val_fact {p a : ℕ} (hp : p.Prime) (ha : a < p^2) :
    a.factorial.factorization p = a/p := by
  by_cases h : a = 0
  · simp [h]
  rw [Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow h ha)]
  norm_num [show Ico 1 2 = ({1}:Finset ℕ) by decide]

variable {D : Type} [Fintype D]

lemma square_sign {p : ℕ} (hp : p.Prime) (e : D → ℕ) (he : ∀ j, e j < p^2)
    (hs : IsSquare (∏ j, (e j).factorial)) :
    ∏ j, (-1:ℝ)^(e j/p) = 1 := by
  have H := Nat.factorization_prod_apply (S := univ) (g := fun j => (e j).factorial)
    (p := p) (fun _ _ => Nat.factorial_ne_zero _)
  simp_rw [fun j => val_fact hp (he j)] at H
  rw [prod_pow_eq_pow_sum,← H]
  obtain ⟨x,hx⟩ := hs
  rw [hx,← sq,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,pow_mul]
  norm_num

def signal (b : D → ℝ) (x : UnitAddTorus D) : ℝ :=
  ∏ j, if 0 < b j then sn (x j) else 1

lemma square_signal {p : ℕ} (hp : p.Prime) (e : D → ℕ) (he : ∀ j, e j < p^2)
    (hs : IsSquare (∏ j, (e j).factorial)) (b : D → ℝ) (hb : ∀ j, ¬ 0 < b j → e j < p) :
    0 ≤ signal b (phase (fun j => e j) p) := by
  rw [signal,← one_mul (∏ _j : D, _),← square_sign hp e he hs, ← prod_mul_distrib]
  apply prod_nonneg
  intro j _
  by_cases h : 0 < b j
  · rw [if_pos h, phase, sn_eq]
    exact sin_sign _ hp.pos
  · rw [if_neg h,Nat.div_eq_of_lt (hb j h),square_sign hp e he hs]
    norm_num
end
end Five
end

section
open Finset Filter UnitAddTorus
open scoped Topology
namespace Five
noncomputable section

def atom (a p : ℝ) : ℝ := if 0 < a then Real.sin (a/p*Real.pi) else 1

lemma atom_pos {a p : ℝ} (h : a < p) : 0 < atom a p := by
  unfold atom
  split
  · have hp : 0 < p := by linarith
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    exact mul_lt_of_lt_one_left Real.pi_pos ((div_lt_one hp).2 h)
  · exact one_pos

lemma atom_neg {a p : ℝ} (h : p < a) (h' : a < 2*p) : atom a p < 0 := by
  have hp : 0 < p := by linarith
  rw [atom,if_pos (hp.trans h),show a/p*Real.pi = (a/p-1)*Real.pi+Real.pi by ring,
    Real.sin_add_pi,neg_lt_zero]
  have h1 := (one_lt_div hp).mpr h
  have h2 := (div_lt_iff₀ hp).mpr h'
  exact Real.sin_pos_of_pos_of_lt_pi (mul_pos (by linarith) Real.pi_pos)
    (mul_lt_of_lt_one_left Real.pi_pos (by linarith))

lemma nonzero_scale (b : Fin 5 → ℝ) {a c : ℝ} (h : c < a) (hp : 0 < a) :
    ∃ p : ℝ, c < p ∧ p < a ∧ a < 2*p ∧ ∀ j, atom (b j) p ≠ 0 := by
  let S := Set.range fun z : Fin 5 × ℤ => b z.1 / (z.2:ℝ)
  have hc : S.Countable := Set.countable_range _
  obtain ⟨p,⟨h1,h2⟩,h3⟩ := (hc.dense_compl ℝ).inter_open_nonempty
    (Set.Ioo (max c (a/2)) a) isOpen_Ioo
    (Set.nonempty_Ioo.mpr (max_lt h (by linarith)))
  obtain ⟨h4,h5⟩ := max_lt_iff.mp h1
  have pp : 0 < p := by linarith
  refine ⟨p,h4,h2,by linarith,fun j => ?_⟩
  unfold atom
  split
  · rename_i hj
    intro hz
    obtain ⟨m,hm⟩ := Real.sin_eq_zero_iff.mp hz
    have hh := mul_right_cancel₀ Real.pi_ne_zero hm
    have mp : 0 < (m:ℝ) := hh.symm ▸ (div_pos hj pp)
    apply h3
    refine ⟨(j,m),?_⟩
    change b j / (m:ℝ) = p
    rw [div_eq_iff mp.ne',mul_comm,← div_eq_iff pp.ne']
    exact hh.symm
  · exact one_ne_zero

lemma cross (b : Fin 5 → ℝ) (h : b 0 ≥ b 1 ∧ b 1 ≥ b 2 ∧ b 2 ≥ b 3 ∧ b 3 ≥ b 4 ∧ b 4 ≥ 0)
    (he : b 0 > b 1 ∨ b 2 > b 3 ∨ b 4 > 0) : ∃ p : ℝ, signal b (phase b p) < 0 := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  have hs (p : ℝ) : signal b (phase b p) =
      atom (b 0) p * (atom (b 1) p * (atom (b 2) p * (atom (b 3) p * atom (b 4) p))) := by
    simp [signal,phase,sn_eq,atom,Fin.prod_univ_succ]
  by_cases e : b 0 = b 1
  · by_cases d : b 2 = b 3
    · obtain ⟨p,_,u,v,r⟩ := nonzero_scale b (c:=0) (a:=b 4) (by grind) (by grind)
      refine ⟨p,?_⟩
      rw [hs,e,d,← mul_assoc,← mul_assoc (atom (b 3) p),← sq,← sq]
      exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (r 1))
        (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (r 3)) (atom_neg u v))
    · obtain ⟨p,l,u,v,r⟩ := nonzero_scale b (a:=b 2) (c:=b 3) (by grind) (by grind)
      refine ⟨p,?_⟩
      rw [hs,e,← mul_assoc,← sq]
      exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (r 1))
        (mul_neg_of_neg_of_pos (atom_neg u v) (mul_pos (atom_pos l) (atom_pos (h4.trans_lt l))))
  · obtain ⟨p,l,u,v,_⟩ := nonzero_scale b (a:=b 0) (c:=b 1) (by grind) (by grind)
    refine ⟨p,?_⟩
    rw [hs]
    exact mul_neg_of_neg_of_pos (atom_neg u v) (mul_pos (atom_pos l)
      (mul_pos (atom_pos (by linarith)) (mul_pos (atom_pos (by linarith)) (atom_pos (by linarith)))))
end
end Five
end

section
open Filter Finset
open scoped Topology
namespace Five
noncomputable section

variable {I : Type} {L : Ultrafilter I} {q : I → ℕ} {e b : I → Fin 5 → ℝ}

lemma alternative (hq : ∀ᶠ i in (L:Filter I), 0 < (q i:ℝ))
    {f g : I → ℝ} (hf : ∀ i, 0 ≤ f i)
    (he : Tendsto (fun i => (f i-g i)/(q i:ℝ)) L (𝓝 0))
    (hk : Tendsto (fun i => f i/(q i:ℝ)) L (𝓝 0) → ∀ i, g i = 0) :
    ∀ᶠ i in (L:Filter I), 0 < g i ∨ (g i = 0 ∧ ∀ᶠ j in (L:Filter I), f j < q j) := by
  rcases Ultrafilter.eventually_or.mp (Eventually.of_forall (fun i => lt_or_ge 0 (g i)) :
    ∀ᶠ i in (L:Filter I), 0 < g i ∨ g i ≤ 0) with h|h
  · exact h.mono fun _ hi => Or.inl hi
  have H : Tendsto (fun i => f i/(q i:ℝ)) L (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
    · exact Eventually.of_forall fun i => div_nonneg (hf i) (by positivity)
    · exact h.mono fun i hi => div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hc : ∀ᶠ j in (L:Filter I), f j < (q j:ℝ) := by
    filter_upwards [hq,H.eventually (gt_mem_nhds zero_lt_one)] with j hj hj'
    exact (div_lt_one hj).mp hj'
  exact Eventually.of_forall fun i => Or.inr ⟨hk H i,hc⟩

lemma preserve (hq : ∀ᶠ i in (L:Filter I), 0 < (q i:ℝ))
    (he : ∀ j, Tendsto (fun i => (e i j - b i j)/(q i:ℝ)) L (𝓝 0))
    (hk : ∀ k, Tendsto (fun i => lin k (e i)/(q i:ℝ)) L (𝓝 0) → ∀ i, lin k (b i) = 0)
    (hp : ∀ i j, 0 ≤ e i j) (hm : ∀ i, Antitone (e i)) :
    ∀ᶠ i in (L:Filter I), Antitone (b i) ∧ (∀ j, 0 ≤ b i j) ∧
      (∀ j, ¬ 0 < b i j → ∀ᶠ t in (L:Filter I), e t j < (q t:ℝ)) ∧
      ∀ j, |e i j - b i j| ≤ q i := by
  have H (j : Fin 5) := alternative hq (fun i => hp i j) (he j) (by
    intro ht
    simpa [lin,Pi.single_apply] using hk (Pi.single j 1) (by simpa [lin,Pi.single_apply] using ht))
  have M (j k : Fin 5) : ∀ᶠ i in (L:Filter I), j ≤ k → b i k ≤ b i j := by
    by_cases h : j ≤ k
    · have h1 : Tendsto (fun i => ((e i j - e i k) - (b i j - b i k))/(q i:ℝ)) L (𝓝 0) := by
        simpa only [sub_sub_sub_comm,sub_div,sub_zero] using (he j).sub (he k)
      have subs (v : Fin 5 → ℝ) : lin (Pi.single j 1 - Pi.single k 1) v = v j - v k := by
        simp [lin,Pi.single_apply,sub_mul,sum_sub_distrib]
      have h2 := alternative hq (fun i => sub_nonneg.mpr (hm i h)) h1 (by
        intro ht
        intro i
        rw [← subs]
        exact hk _ (by simpa only [subs] using ht) i)
      filter_upwards [h2] with i hi
      rintro _
      rcases hi with h'|⟨h',_⟩ <;> linarith
    · exact Eventually.of_forall fun _ h' => (h h').elim
  have C (j : Fin 5) : ∀ᶠ i in (L:Filter I), |e i j - b i j| ≤ q i := by
    filter_upwards [hq,(he j).abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1))] with i hi ht
    rw [abs_div,abs_of_pos hi,div_lt_one hi] at ht
    exact ht.le
  filter_upwards [eventually_all.mpr H,eventually_all.mpr (fun j => eventually_all.mpr (M j)),
    eventually_all.mpr C] with i a m c
  exact ⟨fun {j k} h => m j k h,fun j => (a j).elim le_of_lt (fun t => t.1.ge),
    fun j h => ((a j).resolve_left h).2,c⟩
end
end Five
end

section
open Finset Filter UnitAddTorus
open scoped Topology
namespace Five
noncomputable section

variable {I : Type} {L : Ultrafilter I} {n q : I → ℕ} {e : I → Fin 5 → ℕ}

lemma no_cross (hs : ∀ i, IsSquare (∏ j, (e i j).factorial))
    (hq : ∀ᶠ i in (L:Filter I), ∀ j, e i j < (q i)^2) (b : Fin 5 → ℝ)
    (hb : ∀ j, ¬ 0 < b j → ∀ᶠ t in (L:Filter I), (e t j:ℝ) < q t)
    (hv : ∀ p, visible L q (fun t u => phase (fun j => (e t j:ℝ)) u) (phase b p)) (r : ℝ) :
    0 ≤ signal b (phase b r) := by
  by_contra! h
  have hc : Continuous (signal b) := by
    unfold signal
    apply continuous_finsetProd
    intro j _
    by_cases hj : 0 < b j
    · simp only [if_pos hj]
      exact cont_sn.comp (continuous_apply _)
    · simp only [if_neg hj]
      exact continuous_const
  let f : C(UnitAddTorus (Fin 5),ℂ) := ⟨fun x => ↑(max 0 (-signal b x)),by fun_prop⟩
  have ha (j : Fin 5) : ∀ᶠ i in (L:Filter I), ¬ 0 < b j → e i j < q i := by
    by_cases hj : 0 < b j
    · exact Eventually.of_forall fun _ h' => (h' hj).elim
    exact (hb j hj).mono fun _ ht _ => by exact_mod_cast ht
  have hf := visible_hits (hv r) f (fun _ => le_max_left _ _)
    ((neg_pos.mpr h).trans_le (le_max_right _ _)) (fun _ => rfl)
  obtain ⟨i,⟨p,hp,hf'⟩,hi,hb'⟩ := (hf.and_eventually (hq.and (eventually_all.mpr ha))).exists
  obtain ⟨hg,hp'⟩ := mem_filter.mp hp
  have hqp := (mem_Ioc.mp hg).1
  have h' := square_signal hp' (e i) (fun j => (hi j).trans_le (by gcongr))
    (hs i) b (fun j hj => (hb' j hj).trans hqp)
  exact (not_lt_of_ge (max_le le_rfl (neg_nonpos.mpr h'))) hf'

def narrow (v : Fin 5 → ℕ) :=
  (v 0:ℝ) - v 1 ≤ (v 0:ℝ)^(95/100:ℝ) ∧ (v 2:ℝ) - v 3 ≤ (v 0:ℝ)^(95/100:ℝ) ∧
  (v 4:ℝ) ≤ (v 0:ℝ)^(95/100:ℝ)

lemma narrow_at (L : Ultrafilter I) (hn : Tendsto (fun i => e i 0) L atTop)
    (hm : ∀ i, Antitone (e i)) (hs : ∀ i, IsSquare (∏ j, (e i j).factorial)) :
    ∀ᶠ i in (L:Filter I), narrow (e i) := by
  let E := fun i j => (e i j:ℝ)
  have he (i : I) (j : Fin 5) : |E i j| ≤ e i 0 := by
    simpa [E] using hm i (show 0 ≤ j from Fin.zero_le _)
  obtain ⟨q,b,hq,hc,hk,hv⟩ := make_probes L hn he
  have hp : ∀ᶠ i in (L:Filter I), 0 < (q i:ℝ) ∧ ∀ j, e i j < q i ^ 2 := by
    filter_upwards [hq,hn.eventually (eventually_ge_atTop 2),
      power_gap hn (by norm_num : (1:ℝ) < (9/10)*2) 2] with i hi hi' h
    have h0 : (0:ℝ) < e i 0 := by exact_mod_cast (show 0 < e i 0 by omega)
    rw [Real.rpow_one,Real.rpow_mul (by positivity),Real.rpow_two] at h
    refine ⟨lt_of_lt_of_le (by positivity) hi.1,fun j => ?_⟩
    apply lt_of_le_of_lt (hm i (Fin.zero_le _))
    exact_mod_cast (show (e i 0:ℝ) < (q i:ℝ)^2 from
      (show (e i 0:ℝ) < 2*(e i 0:ℝ) by linarith).trans_le (h.trans (by gcongr; exact hi.1)))
  have hb := preserve (hp.mono fun _ h => h.1) hc hk (fun i j => Nat.cast_nonneg _)
    (fun i _ _ h => Nat.cast_le.mpr (hm i h))
  filter_upwards [hb,hq,power_gap hn (by norm_num : (93:ℝ)/100 < 95/100) 2] with i h hi hu
  obtain ⟨m,pos,act,cl⟩ := h
  have h1 := m (show (0:Fin 5) ≤ 1 by decide)
  have h2 := m (show (1:Fin 5) ≤ 2 by decide)
  have h3 := m (show (2:Fin 5) ≤ 3 by decide)
  have h4 := m (show (3:Fin 5) ≤ 4 by decide)
  have h5 := pos 4
  have hn' : ¬ (b i 0 > b i 1 ∨ b i 2 > b i 3 ∨ b i 4 > 0) := by
    intro h'
    obtain ⟨r,hr⟩ := cross (b i) ⟨h1,h2,h3,h4,h5⟩ h'
    exact hr.not_ge (no_cross hs (hp.mono fun _ h => h.2) (b i) act (hv i) r)
  push Not at hn'
  simp only [abs_le,E] at cl
  unfold narrow
  exact ⟨by linarith [hi.2,cl 0,cl 1],by linarith [hi.2,cl 2,cl 3],by linarith [hi.2,cl 4]⟩

lemma narrow_event : ∀ᶠ n : ℕ in atTop, ∀ v : Fin 5 → ℕ, v 0 = n → Antitone v →
    IsSquare (∏ j, (v j).factorial) → narrow v := by
  by_contra h
  rw [eventually_atTop] at h
  push Not at h
  choose n hn e he hm hs hbad using h
  let L : Ultrafilter ℕ := Ultrafilter.of atTop
  have ht : Tendsto (fun i => e i 0) (L:Filter ℕ) atTop := by
    apply Tendsto.mono_left _ (Ultrafilter.of_le atTop)
    exact tendsto_atTop_mono (fun i => (hn i).trans_eq (he i).symm) tendsto_id
  obtain ⟨i,hi⟩ := (narrow_at L ht hm hs).exists
  exact hbad i hi
end
end Five
end

section
-- Quantitative Bertrand lemma by @wqty123.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Green43.green_43.R2.H1.lean#L6-L72 (via LTS Wiki)
open Nat in
-- Proof of the incidence supply bound via a quantitative Bertrand argument.
/-- Quantitative Bertrand bound: the central binomial coefficient is at most
`(2n)^sqrt(2n) * 4^(2n/3)` times the product of the primes in `(n, 2n]`. -/
theorem OMA.centralBinom_le_mul_prod_primes (n : ℕ) (n_large : 2 < n) :
    centralBinom n ≤ (2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) *
      ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p := by
  have n_pos : 0 < n := (Nat.zero_le _).trans_lt n_large
  have n2_pos : 1 ≤ 2 * n := mul_pos (zero_lt_two' ℕ) n_pos
  let f x := x ^ n.centralBinom.factorization x
  have hsub : Finset.range (2 * n / 3 + 1) ⊆ Finset.range (2 * n + 1) :=
    Finset.range_subset_range.mpr (by omega)
  have hsplit : centralBinom n = (∏ x ∈ Finset.range (2 * n / 3 + 1), f x) *
      ∏ x ∈ Finset.range (2 * n + 1) \ Finset.range (2 * n / 3 + 1), f x := by
    rw [mul_comm, Finset.prod_sdiff hsub]
    exact (n.prod_pow_factorization_centralBinom).symm
  rw [hsplit]
  apply mul_le_mul'
  · let S := {p ∈ Finset.range (2 * n / 3 + 1) | Nat.Prime p}
    have : ∏ x ∈ S, f x = ∏ x ∈ Finset.range (2 * n / 3 + 1), f x := by
      refine Finset.prod_filter_of_ne fun p _ h => ?_
      contrapose h; dsimp only [f]
      rw [factorization_eq_zero_of_not_prime n.centralBinom h, _root_.pow_zero]
    rw [← this, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ sqrt (2 * n))]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
      · exact pow_factorization_choose_le (mul_pos two_pos n_pos)
      have : (Finset.Icc 1 (sqrt (2 * n))).card = sqrt (2 * n) := by
        rw [card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine pow_right_mono₀ n2_pos ((Finset.card_le_card fun x hx => ?_).trans this.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
        refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (sqrt_lt'.mp <| not_le.1 h2)
      refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
      exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le
  · -- the part above 2n/3: only primes in (n, 2n] contribute, each with exponent at most one
    let T := Finset.range (2 * n + 1) \ Finset.range (2 * n / 3 + 1)
    have h1 : ∏ x ∈ T, f x = ∏ x ∈ T.filter (fun x => x.Prime ∧ n < x), f x := by
      refine (Finset.prod_filter_of_ne fun p hp h => ?_).symm
      by_contra hcon
      apply h
      dsimp only [f]
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hp
      by_cases hpp : p.Prime
      · have hpn : p ≤ n := by
          by_contra h'
          exact hcon ⟨hpp, by omega⟩
        rw [factorization_centralBinom_of_two_mul_self_lt_three_mul n_large hpn (by omega),
          _root_.pow_zero]
      · rw [factorization_eq_zero_of_not_prime n.centralBinom hpp, _root_.pow_zero]
    rw [h1]
    refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨_, hpp, hnp⟩ := Finset.mem_filter.1 hp
      refine (pow_right_mono₀ hpp.one_lt.le ?_).trans (pow_one p).le
      apply Nat.factorization_choose_le_one
      nlinarith [hnp, n_large]
    · refine Finset.prod_le_prod_of_subset_of_one_le' ?_ ?_
      · intro p hp
        obtain ⟨hT, hpp, hnp⟩ := Finset.mem_filter.1 hp
        rw [Finset.mem_sdiff, Finset.mem_range] at hT
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hnp, by omega⟩, hpp⟩
      · exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le
end

section
open Finset Filter
open scoped Topology
namespace Five
noncomputable section

lemma dvd_rest {r x y : ℕ} (hx : x.factorization r = 1) (hy : y ≠ 0)
    (hs : IsSquare (x*y)) : r ∣ y := by
  by_contra hn
  have hx' : x ≠ 0 := by rintro rfl; simp at hx
  obtain ⟨z,hz⟩ := hs
  have h := congrArg (fun m : ℕ => m.factorization r) hz
  simp only [Nat.factorization_mul hx' hy,Finsupp.add_apply,hx,
    Nat.factorization_eq_zero_of_not_dvd hn,← sq,Nat.factorization_pow,Finsupp.smul_apply,
    smul_eq_mul] at h
  omega

lemma bin_bound {n d : ℕ} (hn : 4 ≤ n) (hd : 0 < d)
    (h : ∀ p : ℕ, n < p → p ≤ 2*n → p.Prime → p ∣ d) :
    (n:ℝ) * Real.log 4 < Real.log n + (↑(Nat.sqrt (2*n)):ℝ) * Real.log (2*n:ℕ)
      + (↑(2*n/3:ℕ):ℝ) * Real.log 4 + Real.log d := by
  have h1 : (∏ p ∈ (Ioc n (2*n)).filter Nat.Prime, p) ≤ d := by
    refine Nat.le_of_dvd hd (prod_primes_dvd _ (fun p hp => (mem_filter.mp hp).2.prime) ?_)
    intro p hp
    obtain ⟨h0,hp'⟩ := mem_filter.mp hp
    exact h p (mem_Ioc.mp h0).1 (mem_Ioc.mp h0).2 hp'
  have hu := (Nat.four_pow_lt_mul_centralBinom n hn).trans_le
    (Nat.mul_le_mul_left n ((OMA.centralBinom_le_mul_prod_primes n (by omega)).trans
      (Nat.mul_le_mul_left _ h1)))
  have hn' : 0 < n := by omega
  have h2 := Real.log_lt_log (by positivity : 0 < (4:ℝ)^n)
    (show (4:ℝ)^n < (n:ℝ)*((((2*n:ℕ):ℝ)^Nat.sqrt (2*n))*4^(2*n/3)*(d:ℝ)) by exact_mod_cast hu)
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow] at h2
  linarith

lemma kernel_large : ∀ᶠ c : ℕ in atTop, ∀ d : ℕ, 0 < d → IsSquare (c.factorial*d) →
    (c:ℝ) ≤ 20 * Real.log d := by
  have ht : Tendsto (fun c : ℕ => c/2) atTop atTop := by
    exact tendsto_atTop.2 fun k => (eventually_ge_atTop (2*k)).mono fun i hi => by omega
  filter_upwards [ht.eventually (mass_small 2 (show (0:ℝ)<1/2 by norm_num)),
    ht.eventually (eventually_ge_atTop 10000)] with c m h
  intro d hd hs
  let n := c/2
  change 10000 ≤ n at h
  have u := bin_bound (n:=n) (by omega) hd (by
    intro p hp hp' hpr
    apply dvd_rest _ hd.ne' hs
    have hc : c < p^2 := by unfold n at *; nlinarith [show c < 2*p by omega]
    rw [val_fact hpr hc]
    exact Nat.div_eq_of_lt_le (by omega : 1*p ≤ c) (by omega : c < (1+1)*p))
  have h0 : (10000:ℝ) ≤ n := by exact_mod_cast h
  have hc : (c:ℝ) ≤ 2*n+1 := by exact_mod_cast (show c ≤ 2*n+1 by omega)
  have hw : (↑(2*n/3:ℕ):ℝ)*3 ≤ 2*n := by exact_mod_cast Nat.div_mul_le_self (2*n) 3
  have l4 : 1 ≤ Real.log 4 := by
    rw [show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_gt_d9]
  have hw' := mul_le_mul_of_nonneg_right hw (by linarith : 0 ≤ Real.log 4)
  have hn : Real.log n ≤ Real.log (2*n:ℕ) := Real.log_le_log (by positivity)
    (by exact_mod_cast (show n ≤ 2*n by omega))
  change mass n ^ 2 ≤ (n:ℝ)^(1/2:ℝ) at m
  rw [← Real.sqrt_eq_rpow] at m
  have hsqrt : (↑(Nat.sqrt (2*n)):ℝ)^2 ≤ 2*n := by exact_mod_cast (show Nat.sqrt (2*n)^2 ≤ 2*n by rw [sq]; exact Nat.sqrt_le _)
  have hm : 100 * mass n ^ 2 ≤ (n:ℝ) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n),sq_nonneg (Real.sqrt n - 100)]
  have hs' := sq_nonneg ((↑(Nat.sqrt (2*n)):ℝ) - 20*mass n)
  have hm' := mul_le_mul_of_nonneg_left (mass_one n) (Nat.cast_nonneg (α:=ℝ) (Nat.sqrt (2*n)))
  have hm'' := sq_nonneg (mass n - 1)
  unfold mass at hm hs' hm' hm''
  nlinarith [mul_le_mul_of_nonneg_left l4 (Nat.cast_nonneg (α:=ℝ) n)]
end
end Five
end

section
-- Adapted from the sections on Stepanov in the proof linked below.
-- Their source is LeanPool/lean-pool, LeanPool/KloostermanWeil, commit
-- 6b508831f8e5ea6ded0883ba2b3198560d5b1335, adapted from Charlie Dorsey's
-- Weil Bounds Toolkit https://github.com/charliedorsey/weil-bounds-toolkit.
-- Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). Apache 2.0.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-290747.lean#L3652-L4713 (via LTS Wiki)
-- From @MK-Henry. Only the two sections on Hasse derivatives and auxiliary polynomials are used.
-- ===== KloostermanWeil: Stepanov.Algebra =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/



/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Hasse derivatives and multiplicities

Proves the Hasse-derivative root criterion, multiplicity bounds, and degree control
for auxiliary-polynomial derivatives. Reference: Harcos (2015), §4, equations
(14)–(15) and Lemmas 8–10; Stepanov (1972).
-/


open scoped BigOperators

namespace KloostermanWeil.Stepanov

open Polynomial

/-- A point has multiplicity at least `l` exactly when its first `l` Hasse
derivatives vanish.  This is Stepanov's Hasse-derivative criterion. -/
theorem hasseRootMultiplicityCriterion {F : Type*} [Field F]
    (h : F[X]) (x : F) (l : ℕ) :
    (X - C x) ^ l ∣ h ↔
      ∀ k < l, (hasseDeriv k h).eval x = 0 := by
  rw [X_sub_C_pow_dvd_iff, X_pow_dvd_iff]
  constructor
  · intro hd k hk
    have := hd k hk
    simpa only [← taylor_apply, taylor_coeff] using this
  · intro hd k hk
    simpa only [← taylor_apply, taylor_coeff] using hd k hk

/-- If every point in `S` is a root of multiplicity at least `l` of a
nonzero polynomial, then `l * #S` is at most its degree.  This is the exact
counting step in Stepanov inequality (14). -/
theorem card_mul_le_natDegree_of_uniform_rootMultiplicity
    {F : Type*} [Field F] (h : F[X]) (hh : h ≠ 0)
    (S : Finset F) {l : ℕ} (hl : 0 < l)
    (hS : ∀ x ∈ S, (X - C x) ^ l ∣ h) :
    l * S.card ≤ h.natDegree := by
  classical
  have hmult : ∀ x ∈ S, l ≤ h.roots.count x := by
    intro x hx
    rw [count_roots]
    exact (le_rootMultiplicity_iff hh).2 (hS x hx)
  have hsubset : S ⊆ h.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset]
    rw [← Multiset.count_pos]
    exact hl.trans_le (hmult x hx)
  calc
    l * S.card = ∑ _x ∈ S, l := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ S, h.roots.count x := by
      exact Finset.sum_le_sum fun x hx => hmult x hx
    _ ≤ ∑ x ∈ h.roots.toFinset, h.roots.count x := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsubset (by omega)
    _ = h.roots.card := Multiset.toFinset_sum_count_eq h.roots
    _ ≤ h.natDegree := card_roots' h

/-- The `k`th Hasse derivative of `g * f^n` retains at least `n-k`
factors of `f`.  This is the divisibility part of Stepanov's Lemma 10. -/
theorem pow_sub_dvd_hasseDeriv_mul_pow {F : Type*} [Field F]
    (f g : F[X]) {n k : ℕ} (hk : k ≤ n) :
    f ^ (n - k) ∣ hasseDeriv k (g * f ^ n) := by
  induction n generalizing k g with
  | zero =>
      have hk0 : k = 0 := by omega
      subst k
      simp
  | succ n ih =>
      rw [show g * f ^ (n + 1) = (g * f ^ n) * f by ring]
      rw [hasseDeriv_mul]
      apply Finset.dvd_sum
      intro ij hij
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      by_cases hi : ij.1 ≤ n
      · obtain ⟨u, hu⟩ := ih (g := g) hi
        rw [hu]
        by_cases hj : ij.2 = 0
        · simp only [hj, add_zero] at *
          simp only [hasseDeriv_zero']
          have hsub : n + 1 - ij.1 = (n - ij.1) + 1 := by omega
          rw [← hij]
          rw [hsub, pow_succ]
          refine ⟨u, ?_⟩
          ring
        · have hjpos : 0 < ij.2 := Nat.pos_of_ne_zero hj
          have hle : n + 1 - k ≤ n - ij.1 := by omega
          exact dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (pow_dvd_pow f hle) u)
            (hasseDeriv ij.2 f)
      · have hi' : ij.1 = n + 1 := by omega
        have hk' : k = n + 1 := by omega
        simp [hk']

/-- Cancellation-safe form of the degree conclusion in Stepanov's Lemma 10.
The displayed inequality is equivalent to
`deg u ≤ deg g + k * deg f - k`. -/
theorem hasseDeriv_mul_pow_factor_degree {F : Type*} [Field F]
    (f g : F[X]) (hf : f ≠ 0) (hfdeg : 0 < f.natDegree)
    {n k : ℕ} (hk : k ≤ n) :
    ∃ u : F[X],
      hasseDeriv k (g * f ^ n) = f ^ (n - k) * u ∧
        u.natDegree + k ≤ g.natDegree + k * f.natDegree := by
  by_cases hD : hasseDeriv k (g * f ^ n) = 0
  · refine ⟨0, ?_, ?_⟩
    · rw [hD]
      simp
    simp only [natDegree_zero, zero_add]
    nlinarith
  · obtain ⟨u, hu⟩ := pow_sub_dvd_hasseDeriv_mul_pow f g hk
    have hu0 : u ≠ 0 := by
      intro hu0
      apply hD
      rw [hu, hu0, mul_zero]
    have hg0 : g ≠ 0 := by
      intro hg0
      apply hD
      simp [hg0]
    have hsource : k ≤ (g * f ^ n).natDegree := by
      by_contra hkn
      have hlt : (g * f ^ n).natDegree < k := Nat.lt_of_not_ge hkn
      exact hD (hasseDeriv_eq_zero_of_lt_natDegree _ _ hlt)
    have hdegree0 := natDegree_hasseDeriv_le (g * f ^ n) k
    have hdegree : (hasseDeriv k (g * f ^ n)).natDegree + k ≤
        (g * f ^ n).natDegree := by omega
    rw [hu, natDegree_mul (pow_ne_zero _ hf) hu0, natDegree_pow,
      natDegree_mul hg0 (pow_ne_zero _ hf), natDegree_pow] at hdegree
    have hn : n = (n - k) + k := by omega
    have hnmul : n * f.natDegree =
        (n - k) * f.natDegree + k * f.natDegree := by
      exact (congrArg (fun a : ℕ => a * f.natDegree) hn).trans
        (Nat.add_mul (n - k) k f.natDegree)
    rw [hnmul] at hdegree
    refine ⟨u, hu, ?_⟩
    omega

/-- Canonical quotient after removing the guaranteed factor `f^(n-k)` from
the Hasse derivative. -/
noncomputable def hassePowerQuotient {F : Type*} [Field F]
    (f : F[X]) {n k : ℕ} (hk : k ≤ n) (g : F[X]) : F[X] :=
  Classical.choose (pow_sub_dvd_hasseDeriv_mul_pow f g hk)

/-- Exact factorization defining `hassePowerQuotient`. -/
theorem hassePowerQuotient_spec {F : Type*} [Field F]
    (f : F[X]) {n k : ℕ} (hk : k ≤ n) (g : F[X]) :
    hasseDeriv k (g * f ^ n) =
      f ^ (n - k) * hassePowerQuotient f hk g :=
  Classical.choose_spec (pow_sub_dvd_hasseDeriv_mul_pow f g hk)

/-- For fixed `f`, `n`, and `k`, the quotient in Stepanov's Lemma 10 depends
linearly on `g`. -/
noncomputable def hassePowerQuotientLinearMap {F : Type*} [Field F]
    (f : F[X]) (hf : f ≠ 0) {n k : ℕ} (hk : k ≤ n) :
    F[X] →ₗ[F] F[X] where
  toFun := hassePowerQuotient f hk
  map_add' g h := by
    apply mul_left_cancel₀ (pow_ne_zero (n - k) hf)
    rw [← hassePowerQuotient_spec f hk]
    rw [show (g + h) * f ^ n = g * f ^ n + h * f ^ n by ring]
    rw [map_add]
    rw [hassePowerQuotient_spec f hk,
      hassePowerQuotient_spec f hk]
    ring
  map_smul' c g := by
    apply mul_left_cancel₀ (pow_ne_zero (n - k) hf)
    rw [← hassePowerQuotient_spec f hk]
    rw [show (c • g) * f ^ n = c • (g * f ^ n) by
      simp [smul_eq_C_mul]
      ring]
    rw [map_smul]
    rw [hassePowerQuotient_spec f hk]
    simp only [smul_eq_C_mul]
    rw [RingHom.id_apply]
    ring

/-- Degree bound for the canonical quotient, in the cancellation-safe form
of Stepanov's inequality (16). -/
theorem hassePowerQuotient_natDegree {F : Type*} [Field F]
    (f g : F[X]) (hf : f ≠ 0) (hfdeg : 0 < f.natDegree)
    {n k : ℕ} (hk : k ≤ n) :
    (hassePowerQuotient f hk g).natDegree + k ≤
      g.natDegree + k * f.natDegree := by
  obtain ⟨u, hu, hdeg⟩ := hasseDeriv_mul_pow_factor_degree f g hf hfdeg hk
  have heq : hassePowerQuotient f hk g = u := by
    apply mul_left_cancel₀ (pow_ne_zero (n - k) hf)
    rw [← hassePowerQuotient_spec f hk, ← hu]
  simpa only [heq] using hdeg

/-- Lucas-theorem divisibility needed to show that the `k`th Hasse
derivative does not see an `X^(j*q)` block when `q` is a prime power and
`0 < k < q`. -/
theorem prime_dvd_choose_mul_prime_pow
    {p : ℕ} (hp : p.Prime) (n j k : ℕ)
    (hk0 : 0 < k) (hk : k < p ^ n) :
    p ∣ (j * p ^ n).choose k := by
  induction n generalizing j k with
  | zero => simp at hk; omega
  | succ n ih =>
      let : Fact p.Prime := ⟨hp⟩
      have hp0 : 0 < p := hp.pos
      have hmod := @Choose.choose_modEq_choose_mod_mul_choose_div_nat
        (j * p ^ (n + 1)) k p inferInstance
      have hNmod : j * p ^ (n + 1) % p = 0 := by
        apply Nat.dvd_iff_mod_eq_zero.mp
        rw [pow_succ]
        simpa [mul_assoc] using dvd_mul_left p (j * p ^ n)
      rw [hNmod] at hmod
      by_cases hkmod : k % p = 0
      · have hpk : p ∣ k := Nat.dvd_of_mod_eq_zero hkmod
        have hkdiv0 : 0 < k / p :=
          Nat.div_pos (Nat.le_of_dvd hk0 hpk) hp0
        have hkdiv : k / p < p ^ n := by
          apply (Nat.div_lt_iff_lt_mul hp0).2
          simpa [pow_succ] using hk
        have hNdiv : j * p ^ (n + 1) / p = j * p ^ n := by
          calc
            j * p ^ (n + 1) / p = (j * p ^ n) * p / p := by
              simp only [pow_succ, mul_assoc]
            _ = j * p ^ n := by
              rw [mul_comm]
              exact Nat.mul_div_cancel_left _ hp0
        have hd := ih (j := j) (k := k / p) hkdiv0 hkdiv
        rw [hkmod, Nat.choose_zero_right, one_mul, hNdiv] at hmod
        exact Nat.modEq_zero_iff_dvd.mp
          (hmod.trans (Nat.modEq_zero_iff_dvd.mpr hd))
      · have hkmodpos : 0 < k % p := Nat.pos_of_ne_zero hkmod
        have hchoose : (0 : ℕ).choose (k % p) = 0 :=
          Nat.choose_eq_zero_of_lt hkmodpos
        rw [hchoose, zero_mul] at hmod
        exact Nat.modEq_zero_iff_dvd.mp hmod

/-- A positive Hasse derivative below `q=p^n` annihilates every Frobenius
block `X^(j*q)`. -/
theorem hasseDeriv_X_mul_prime_pow_eq_zero
    {F : Type*} [Field F] {p n j k : ℕ}
    [Fact p.Prime] [CharP F p] (hk0 : 0 < k) (hk : k < p ^ n) :
    hasseDeriv k (X ^ (j * p ^ n) : F[X]) = 0 := by
  rw [X_pow_eq_monomial, hasseDeriv_monomial]
  have hdvd : p ∣ (j * p ^ n).choose k :=
    prime_dvd_choose_mul_prime_pow Fact.out n j k hk0 hk
  have hcast : ((j * p ^ n).choose k : F) = 0 :=
    (CharP.cast_eq_zero_iff F p _).2 hdvd
  rw [hcast, zero_mul, monomial_zero_right]

/-- Below the prime-power block size, Hasse differentiation acts only on
the coefficient polynomial in `g * X^(j*q)`.  This is the exact identity
used to pass from equation (18) to equation (20). -/
theorem hasseDeriv_mul_X_mul_prime_pow
    {F : Type*} [Field F] {p n j k : ℕ}
    [Fact p.Prime] [CharP F p] (hk : k < p ^ n) (g : F[X]) :
    hasseDeriv k (g * X ^ (j * p ^ n)) =
      hasseDeriv k g * X ^ (j * p ^ n) := by
  rw [hasseDeriv_mul]
  rw [Finset.sum_eq_single (k, 0)]
  · simp
  · intro a ha hane
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at ha
    by_cases ha2 : a.2 = 0
    · exfalso
      apply hane
      ext <;> omega
    · have ha2pos : 0 < a.2 := Nat.pos_of_ne_zero ha2
      have ha2lt : a.2 < p ^ n := by omega
      rw [hasseDeriv_X_mul_prime_pow_eq_zero ha2pos ha2lt, mul_zero]
  · simp

end KloostermanWeil.Stepanov

end

-- ===== KloostermanWeil: Stepanov.Auxiliary =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/



/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Auxiliary-polynomial coefficient space

Constructs the coefficient space and base-`q` encoding of Harcos (2015), §5, equations
(18)–(22). The variable-versus-equation count yields a nonzero solution, and the
degree decomposition prevents cancellation; see also Stepanov (1972).
-/


open scoped BigOperators

namespace KloostermanWeil.Stepanov

open Module Polynomial

/-- A polynomial is a square after extension to an algebraic closure
exactly when it is a nonzero scalar times a square over the ground field.
This predicate is the form needed in Stepanov's
nonvanishing argument. -/
def IsScalarSquare {F : Type*} [Field F] (f : F[X]) : Prop :=
  ∃ c : F, c ≠ 0 ∧ ∃ g : F[X], f = C c * g ^ 2

/-- UFD cancellation used in the auxiliary-polynomial nonvanishing proof. -/
theorem isScalarSquare_of_sq_mul_eq_sq_mul_C
    {F : Type*} [Field F] {f r s : F[X]} {c : F}
    (hc : c ≠ 0) (hr : r ≠ 0)
    (heq : r ^ 2 * f = s ^ 2 * C c) :
    IsScalarSquare f := by
  have hu : IsUnit (C c : F[X]) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
  have hd0 : r ^ 2 ∣ s ^ 2 * C c := ⟨f, heq.symm⟩
  have hd : r ^ 2 ∣ s ^ 2 := (hu.dvd_mul_right).mp hd0
  have hrs : r ∣ s :=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd
      (R := F[X]) (n := 2) (by norm_num)).mp hd
  obtain ⟨t, rfl⟩ := hrs
  refine ⟨c, hc, t, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hr)
  calc
    r ^ 2 * f = (r * t) ^ 2 * C c := heq
    _ = r ^ 2 * (C c * t ^ 2) := by ring

/-- The pairs of coefficient families `(r_j,s_j)` in Stepanov equation
(18), with every polynomial of degree strictly less than `d`. -/
abbrev StepanovCoefficientSpace (F : Type*) [Field F]
    (J d : ℕ) :=
  (Fin J → Polynomial.degreeLT F d) ×
    (Fin J → Polynomial.degreeLT F d)

/-- Exact number `2 J d` of scalar variables in the auxiliary-polynomial
coefficient space. -/
theorem finrank_stepanovCoefficientSpace {F : Type*} [Field F]
    (J d : ℕ) :
    finrank F (StepanovCoefficientSpace F J d) = 2 * J * d := by
  rw [Module.finrank_prod]
  simp only [Module.finrank_eq_card_basis (Polynomial.degreeLT.basis F d),
    Module.finrank_pi_fintype, Fintype.card_fin, Finset.sum_const,
    Finset.card_univ]
  simp
  ring

/-- Exact number `l E` of scalar equations in an `l`-tuple of polynomial
constraints of degree below `E`. -/
theorem finrank_stepanovConstraintSpace {F : Type*} [Field F]
    (l E : ℕ) :
    finrank F (Fin l → Polynomial.degreeLT F E) = l * E := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_eq_card_basis (Polynomial.degreeLT.basis F E),
    Fintype.card_fin, Finset.sum_const, Finset.card_univ]
  simp

/-- A homogeneous finite-dimensional linear system with fewer equations
than variables has a nonzero solution. -/
theorem exists_ne_zero_solution_of_finrank_lt
    {F : Type*} [Field F]
    {V W : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W]
    [FiniteDimensional F V] [FiniteDimensional F W]
    (L : V →ₗ[F] W) (h : finrank F W < finrank F V) :
    ∃ v : V, v ≠ 0 ∧ L v = 0 := by
  have hk : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt h
  rw [Submodule.ne_bot_iff] at hk
  obtain ⟨v, hv, hv0⟩ := hk
  exact ⟨v, hv0, hv⟩

/-- A base-`q` sum of polynomial blocks of degree below `q` has a unique
block expansion.  This is the exact algebra behind the first congruence in
the nonvanishing argument following equation (19). -/
theorem polynomial_block_sum_eq_zero_iff
    {F : Type*} [Field F] (P : ℕ → F[X]) (J q : ℕ)
    (hdeg : ∀ j < J, (P j).natDegree < q) :
    (∑ j ∈ Finset.range J, P j * X ^ (j * q) = 0) ↔
      ∀ j < J, P j = 0 := by
  constructor
  · intro hsum j hj
    ext n
    have hn : q ≤ n → (P j).coeff n = 0 := by
      intro hqn
      exact coeff_eq_zero_of_natDegree_lt
        (lt_of_lt_of_le (hdeg j hj) hqn)
    by_cases hnq : n < q
    · have hc := congrArg (Polynomial.lcoeff F (n + j * q)) hsum
      simp only [map_sum, Polynomial.lcoeff_apply, coeff_zero] at hc
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.2 hj)] at hc
      · simpa [coeff_mul_X_pow', Nat.le_add_left,
          Nat.add_sub_cancel_right] using hc
      · intro i hi hij
        simp only [Finset.mem_range] at hi
        by_cases hijlt : i < j
        · rw [coeff_mul_X_pow', if_pos]
          · apply coeff_eq_zero_of_natDegree_lt
            have hmul : (i + 1) * q ≤ j * q :=
              Nat.mul_le_mul_right q (Nat.succ_le_iff.2 hijlt)
            have hadd : q + i * q ≤ n + j * q := by
              calc
                q + i * q = (i + 1) * q := by ring
                _ ≤ j * q := hmul
                _ ≤ n + j * q := Nat.le_add_left _ _
            have hdiff : q ≤ n + j * q - i * q :=
              Nat.le_sub_of_add_le hadd
            exact (hdeg i hi).trans_le hdiff
          · have hmul : i * q ≤ j * q :=
              Nat.mul_le_mul_right q (Nat.le_of_lt hijlt)
            exact hmul.trans (Nat.le_add_left _ _)
        · rw [coeff_mul_X_pow', if_neg]
          have hji : j < i :=
            lt_of_le_of_ne (Nat.le_of_not_gt hijlt) hij.symm
          have hmul : (j + 1) * q ≤ i * q :=
            Nat.mul_le_mul_right q (Nat.succ_le_iff.2 hji)
          have hlt : n + j * q < i * q := by
            calc
              n + j * q < q + j * q := Nat.add_lt_add_right hnq _
              _ = (j + 1) * q := by ring
              _ ≤ i * q := hmul
          exact Nat.not_le_of_lt hlt
    · exact hn (Nat.le_of_not_gt hnq)
  · intro hzero
    apply Finset.sum_eq_zero
    intro j hj
    rw [hzero j (Finset.mem_range.1 hj), zero_mul]

/-- In a finite base-`q` block sum, if all earlier blocks vanish, the
first remaining block is divisible by `X^q`. -/
theorem X_pow_dvd_first_fin_polynomial_block
    {F : Type*} [Field F]
    {J q : ℕ} (P : Fin J → F[X]) (i : Fin J)
    (hprev : ∀ j : Fin J, (j : ℕ) < i → P j = 0)
    (hsum : ∑ j : Fin J, P j * X ^ ((j : ℕ) * q) = 0) :
    X ^ q ∣ P i := by
  rw [X_pow_dvd_iff]
  intro n hn
  have hc := congrArg (Polynomial.lcoeff F (n + (i : ℕ) * q)) hsum
  simp only [map_sum, Polynomial.lcoeff_apply, coeff_zero] at hc
  rw [Finset.sum_eq_single i] at hc
  · simpa [coeff_mul_X_pow', Nat.le_add_left,
      Nat.add_sub_cancel_right] using hc
  · intro j _hj hji
    by_cases hji_lt : (j : ℕ) < i
    · rw [hprev j hji_lt, zero_mul, coeff_zero]
    · rw [coeff_mul_X_pow', if_neg]
      have hij : (i : ℕ) < j := lt_of_le_of_ne
        (Nat.le_of_not_gt hji_lt) (fun h ↦ hji (Fin.ext h.symm))
      have hmul : ((i : ℕ) + 1) * q ≤ (j : ℕ) * q :=
        Nat.mul_le_mul_right q (Nat.succ_le_iff.2 hij)
      have hlt : n + (i : ℕ) * q < (j : ℕ) * q := by
        calc
          n + (i : ℕ) * q < q + (i : ℕ) * q :=
            Nat.add_lt_add_right hn _
          _ = ((i : ℕ) + 1) * q := by ring
          _ ≤ (j : ℕ) * q := hmul
      exact Nat.not_le_of_lt hlt
  · simp

/-- If every earlier block vanishes and a base-`q` block sum is zero, its
first remaining block is divisible by `X^q`.  Unlike block uniqueness, this
statement requires no degree bound and is the congruence actually used in
the source nonvanishing argument after equation (19). -/
theorem X_pow_dvd_first_nonzero_polynomial_block
    {F : Type*} [Field F] (P : ℕ → F[X]) (J q i : ℕ)
    (hi : i < J) (hprev : ∀ j < i, P j = 0)
    (hsum : ∑ j ∈ Finset.range J, P j * X ^ (j * q) = 0) :
    X ^ q ∣ P i := by
  exact X_pow_dvd_first_fin_polynomial_block
    (fun j : Fin J => P j) ⟨i, hi⟩ (fun j hj => hprev j hj)
    (by simpa only [Finset.sum_range] using hsum)

/-- Over a finite field, `f^q` is congruent to its constant coefficient
modulo `X^q`.  This is the Frobenius congruence used verbatim in the
nonvanishing argument following equation (19). -/
theorem X_card_pow_dvd_pow_card_sub_C_coeff_zero
    {F : Type*} [Field F] [Fintype F] (f : F[X]) :
    X ^ Fintype.card F ∣ f ^ Fintype.card F - C (f.coeff 0) := by
  rw [← FiniteField.expand_card f]
  rw [X_pow_dvd_iff]
  intro n hn
  rw [coeff_sub, coeff_expand (Fintype.card_pos) f]
  by_cases hn0 : n = 0
  · subst n
    simp
  · have hndvd : ¬ Fintype.card F ∣ n := by
      intro hdvd
      exact hn0 (Nat.eq_zero_of_dvd_of_lt hdvd hn)
    rw [if_neg hndvd, zero_sub, coeff_C]
    simp [hn0]

/-- Squaring the first-block congruence and applying finite-field
Frobenius gives the source congruence
`r² f ≡ s² f(0) (mod X^q)`. -/
theorem X_card_pow_dvd_sq_mul_sub_sq_mul_C
    {F : Type*} [Field F] [Fintype F]
    {f r s : F[X]} (hqodd : Odd (Fintype.card F))
    (hd : X ^ Fintype.card F ∣
      r + s * f ^ ((Fintype.card F - 1) / 2)) :
    X ^ Fintype.card F ∣ r ^ 2 * f - s ^ 2 * C (f.coeff 0) := by
  let q := Fintype.card F
  let e := (q - 1) / 2
  have he : 2 * e + 1 = q := by
    rcases hqodd with ⟨t, ht⟩
    dsimp [q, e]
    omega
  have h1 : X ^ q ∣ (r + s * f ^ e) * ((r - s * f ^ e) * f) :=
    dvd_mul_of_dvd_left hd _
  have h1' : X ^ q ∣ r ^ 2 * f - s ^ 2 * f ^ q := by
    convert h1 using 1
    rw [← he]
    ring
  have hfrob := X_card_pow_dvd_pow_card_sub_C_coeff_zero f
  have h2 : X ^ q ∣ s ^ 2 * (f ^ q - C (f.coeff 0)) :=
    dvd_mul_of_dvd_right hfrob _
  have htotal := dvd_add h1' h2
  convert htotal using 1
  ring

/-- A polynomial of degree below `q` divisible by `X^q` is zero. -/
theorem eq_zero_of_X_pow_dvd_of_natDegree_lt
    {F : Type*} [Field F] {P : F[X]} {q : ℕ}
    (hd : X ^ q ∣ P) (hdeg : P.natDegree < q) : P = 0 := by
  obtain ⟨u, rfl⟩ := hd
  by_cases hu : u = 0
  · simp [hu]
  have hx : (X ^ q : F[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
  rw [natDegree_mul hx hu, natDegree_X_pow] at hdeg
  omega

/-- Under the source degree restriction, the preceding congruence is an
actual polynomial identity. -/
theorem sq_mul_eq_sq_mul_C_of_X_card_pow_dvd
    {F : Type*} [Field F] [Fintype F]
    {f : F[X]} {d : ℕ} (hd : 0 < d)
    (hsize : 2 * (d - 1) + f.natDegree < Fintype.card F)
    (r s : Polynomial.degreeLT F d)
    (hdiv : X ^ Fintype.card F ∣
      (r : F[X]) ^ 2 * f - (s : F[X]) ^ 2 * C (f.coeff 0)) :
    (r : F[X]) ^ 2 * f = (s : F[X]) ^ 2 * C (f.coeff 0) := by
  have hrdeg : (r : F[X]).natDegree < d := by
    by_cases hr : (r : F[X]) = 0
    · simp [hr, hd]
    · exact (natDegree_lt_iff_degree_lt hr).2 (mem_degreeLT.1 r.2)
  have hsdeg : (s : F[X]).natDegree < d := by
    by_cases hs : (s : F[X]) = 0
    · simp [hs, hd]
    · exact (natDegree_lt_iff_degree_lt hs).2 (mem_degreeLT.1 s.2)
  have hleft : (((r : F[X]) ^ 2 * f).natDegree) < Fintype.card F := by
    calc
      _ ≤ 2 * (r : F[X]).natDegree + f.natDegree := by
        exact natDegree_mul_le.trans
          (Nat.add_le_add_right
            (natDegree_pow_le : ((r : F[X]) ^ 2).natDegree ≤
              2 * (r : F[X]).natDegree) _)
      _ ≤ 2 * (d - 1) + f.natDegree := by omega
      _ < _ := hsize
  have hright : (((s : F[X]) ^ 2 * C (f.coeff 0)).natDegree) <
      Fintype.card F := by
    calc
      _ ≤ 2 * (s : F[X]).natDegree := by
        calc
          _ = (C (f.coeff 0) * (s : F[X]) ^ 2).natDegree := by rw [mul_comm]
          _ ≤ ((s : F[X]) ^ 2).natDegree := natDegree_C_mul_le _ _
          _ ≤ 2 * (s : F[X]).natDegree := by exact natDegree_pow_le
      _ ≤ 2 * (d - 1) := by omega
      _ ≤ 2 * (d - 1) + f.natDegree := Nat.le_add_right _ _
      _ < _ := hsize
  have hdeg : (((r : F[X]) ^ 2 * f -
      (s : F[X]) ^ 2 * C (f.coeff 0)).natDegree) < Fintype.card F :=
    (natDegree_sub_le _ _).trans_lt (max_lt hleft hright)
  have hz : (r : F[X]) ^ 2 * f -
      (s : F[X]) ^ 2 * C (f.coeff 0) = 0 :=
    eq_zero_of_X_pow_dvd_of_natDegree_lt hdiv hdeg
  exact sub_eq_zero.mp hz

/-- One coefficient block in equation (18) is injective modulo `X^q`
under the source nonsquare and degree hypotheses. -/
theorem stepanovCoefficientPair_eq_zero_of_X_card_pow_dvd
    {F : Type*} [Field F] [Fintype F]
    {f : F[X]} {d : ℕ} (hd : 0 < d)
    (hqodd : Odd (Fintype.card F))
    (hsize : 2 * (d - 1) + f.natDegree < Fintype.card F)
    (hf0 : f.coeff 0 ≠ 0) (hnsq : ¬ IsScalarSquare f)
    (r s : Polynomial.degreeLT F d)
    (hdiv : X ^ Fintype.card F ∣
      (r : F[X]) + (s : F[X]) *
        f ^ ((Fintype.card F - 1) / 2)) :
    r = 0 ∧ s = 0 := by
  have hcong := X_card_pow_dvd_sq_mul_sub_sq_mul_C hqodd hdiv
  have heq := sq_mul_eq_sq_mul_C_of_X_card_pow_dvd hd hsize r s hcong
  have hr : (r : F[X]) = 0 := by
    by_contra hr
    exact hnsq (isScalarSquare_of_sq_mul_eq_sq_mul_C hf0 hr heq)
  have hs : (s : F[X]) = 0 := by
    rw [hr, zero_pow (by norm_num), zero_mul] at heq
    have hc : (C (f.coeff 0) : F[X]) ≠ 0 := C_ne_zero.mpr hf0
    exact eq_zero_of_pow_eq_zero
      (mul_eq_zero.mp heq.symm |>.resolve_right hc)
  exact ⟨Subtype.ext hr, Subtype.ext hs⟩

/-- The polynomial inside the leading factor `f^l` in Stepanov equation
(18). -/
noncomputable def stepanovAuxiliaryCore
    {F : Type*} [Field F] (f : F[X])
    (q J d : ℕ) (v : StepanovCoefficientSpace F J d) : F[X] :=
  ∑ j : Fin J,
    ((v.1 j : F[X]) + (v.2 j : F[X]) * f ^ ((q - 1) / 2)) *
      X ^ ((j : ℕ) * q)

/-- Stepanov's auxiliary polynomial `h_a`; the sign `a` enters the
homogeneous constraints rather than this defining expression. -/
noncomputable def stepanovAuxiliary
    {F : Type*} [Field F] (f : F[X])
    (q l J d : ℕ) (v : StepanovCoefficientSpace F J d) : F[X] :=
  f ^ l * stepanovAuxiliaryCore f q J d v

/-- Exact equation (18), exposed as a theorem for later source-order
composition. -/
theorem stepanovAuxiliary_equation18
    {F : Type*} [Field F] (f : F[X])
    (q l J d : ℕ) (v : StepanovCoefficientSpace F J d) :
    stepanovAuxiliary f q l J d v =
      f ^ l * ∑ j : Fin J,
        ((v.1 j : F[X]) + (v.2 j : F[X]) * f ^ ((q - 1) / 2)) *
          X ^ ((j : ℕ) * q) := rfl

/-- The nonzero coefficient vector supplied by the homogeneous system
produces a genuinely nonzero auxiliary polynomial.  This completes the
nonvanishing paragraph following equation (19), rather than assuming it. -/
theorem stepanovAuxiliary_ne_zero
    {F : Type*} [Field F] [Fintype F]
    {f : F[X]} {l J d : ℕ} (hf : f ≠ 0) (hd : 0 < d)
    (hqodd : Odd (Fintype.card F))
    (hsize : 2 * (d - 1) + f.natDegree < Fintype.card F)
    (hf0 : f.coeff 0 ≠ 0) (hnsq : ¬ IsScalarSquare f)
    (v : StepanovCoefficientSpace F J d) (hv : v ≠ 0) :
    stepanovAuxiliary f (Fintype.card F) l J d v ≠ 0 := by
  intro hzero
  have hcore : stepanovAuxiliaryCore f (Fintype.card F) J d v = 0 := by
    unfold stepanovAuxiliary at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ hf)
  have hall : ∀ i : ℕ, (hi : i < J) →
      v.1 ⟨i, hi⟩ = 0 ∧ v.2 ⟨i, hi⟩ = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      let ii : Fin J := ⟨i, hi⟩
      have hprev : ∀ j : Fin J, (j : ℕ) < ii →
          ((v.1 j : F[X]) + (v.2 j : F[X]) *
            f ^ ((Fintype.card F - 1) / 2)) = 0 := by
        intro j hj
        obtain ⟨hr, hs⟩ := ih j hj j.isLt
        rw [hr, hs]
        simp
      have hdiv : X ^ Fintype.card F ∣
          (v.1 ii : F[X]) + (v.2 ii : F[X]) *
            f ^ ((Fintype.card F - 1) / 2) := by
        apply X_pow_dvd_first_fin_polynomial_block
          (fun j : Fin J => (v.1 j : F[X]) + (v.2 j : F[X]) *
            f ^ ((Fintype.card F - 1) / 2)) ii hprev
        exact hcore
      exact stepanovCoefficientPair_eq_zero_of_X_card_pow_dvd
        hd hqodd hsize hf0 hnsq (v.1 ii) (v.2 ii) hdiv
  apply hv
  apply Prod.ext
  · funext i
    exact (hall i i.isLt).1
  · funext i
    exact (hall i i.isLt).2

/-- Exact Hasse-derivative factorization (20) for the auxiliary polynomial.
The two quotient families are the source polynomials `r_j^(k)` and
`s_j^(k)` from Lemma 10. -/
theorem stepanovAuxiliary_equation20
    {F : Type*} [Field F] {p n l J d k : ℕ}
    [Fact p.Prime] [CharP F p]
    (f : F[X]) (v : StepanovCoefficientSpace F J d)
    (hk : k ≤ l) (hkq : k < p ^ n) :
    hasseDeriv k (stepanovAuxiliary f (p ^ n) l J d v) =
      f ^ (l - k) * ∑ j : Fin J,
        (hassePowerQuotient f hk (v.1 j) +
          hassePowerQuotient f
            (show k ≤ l + ((p ^ n - 1) / 2) by omega) (v.2 j) *
              f ^ ((p ^ n - 1) / 2)) *
          X ^ ((j : ℕ) * (p ^ n)) := by
  let e := (p ^ n - 1) / 2
  have hkle : k ≤ l + e := by omega
  have hsource : stepanovAuxiliary f (p ^ n) l J d v =
      ∑ j : Fin J,
        ((v.1 j : F[X]) * f ^ l + (v.2 j : F[X]) * f ^ (l + e)) *
          X ^ ((j : ℕ) * (p ^ n)) := by
    rw [stepanovAuxiliary_equation18]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _hj
    dsimp [e]
    ring
  rw [hsource, map_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _hj
  rw [hasseDeriv_mul_X_mul_prime_pow hkq]
  rw [map_add]
  rw [hassePowerQuotient_spec f hk]
  rw [hassePowerQuotient_spec f hkle]
  have hexp : l + e - k = (l - k) + e := by omega
  rw [hexp, pow_add]
  dsimp [e]
  ring

/-- Source-sharp cancellation-safe form of equation (21).  Moving `k` to
the right recovers `deg g^(k) < d + k (deg f - 1)` without truncated
subtraction in the Lean statement. -/
theorem stepanovQuotient_equation21
    {F : Type*} [Field F] (f : F[X])
    (hf : f ≠ 0) (hfdeg : 0 < f.natDegree)
    {d N k : ℕ} (hd : 0 < d) (hk : k ≤ N)
    (g : Polynomial.degreeLT F d) :
    (hassePowerQuotient f hk g).natDegree + k <
      d + k * f.natDegree := by
  have hgdeg : (g : F[X]).natDegree < d := by
    by_cases hg : (g : F[X]) = 0
    · rw [hg, natDegree_zero]
      exact hd
    · exact (natDegree_lt_iff_degree_lt hg).2
        (Polynomial.mem_degreeLT.1 g.2)
  exact (hassePowerQuotient_natDegree f g hf hfdeg hk).trans_lt
    (Nat.add_lt_add_right hgdeg _)

/-- The `k`th homogeneous polynomial constraint in equation (22). -/
noncomputable def stepanovConstraintPolynomial
    {F : Type*} [Field F] (f : F[X]) (a : F)
    (q l J d k : ℕ) (hk : k ≤ l)
    (v : StepanovCoefficientSpace F J d) : F[X] :=
  ∑ j : Fin J,
    (hassePowerQuotient f hk (v.1 j) +
      C a * hassePowerQuotient f
        (show k ≤ l + ((q - 1) / 2) by omega) (v.2 j)) *
      X ^ (j : ℕ)

/-- Exact degree count behind equations (21)--(22). -/
theorem stepanovConstraintPolynomial_natDegree
    {F : Type*} [Field F] (f : F[X]) (a : F)
    (hf : f ≠ 0) (hm : 0 < f.natDegree)
    {q l J d k : ℕ} (hd : 0 < d) (hk : k ≤ l)
    (v : StepanovCoefficientSpace F J d) :
    (stepanovConstraintPolynomial f a q l J d k hk v).natDegree <
      d + k * (f.natDegree - 1) + J := by
  have hbase : d + k * (f.natDegree - 1) + k =
      d + k * f.natDegree := by
    have hm' : f.natDegree - 1 + 1 = f.natDegree := by omega
    calc
      d + k * (f.natDegree - 1) + k =
          d + (k * (f.natDegree - 1) + k * 1) := by omega
      _ = d + k * ((f.natDegree - 1) + 1) := by rw [Nat.mul_add]
      _ = d + k * f.natDegree := by rw [hm']
  unfold stepanovConstraintPolynomial
  have hsum : (∑ j : Fin J,
      (hassePowerQuotient f hk (v.1 j) +
        C a * hassePowerQuotient f
          (show k ≤ l + ((q - 1) / 2) by omega) (v.2 j)) * X ^ (j : ℕ)).natDegree ≤
      d + k * (f.natDegree - 1) + J - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro j _hj
    have hr := stepanovQuotient_equation21 f hf hm hd hk (v.1 j)
    have hs := stepanovQuotient_equation21 f hf hm hd
      (show k ≤ l + ((q - 1) / 2) by omega) (v.2 j)
    have hr' : (hassePowerQuotient f hk (v.1 j)).natDegree <
        d + k * (f.natDegree - 1) := by omega
    have hs' : (hassePowerQuotient f
        (show k ≤ l + ((q - 1) / 2) by omega) (v.2 j)).natDegree <
        d + k * (f.natDegree - 1) := by omega
    have hterm : ((hassePowerQuotient f hk (v.1 j) +
        C a * hassePowerQuotient f
          (show k ≤ l + ((q - 1) / 2) by omega) (v.2 j)) *
        X ^ (j : ℕ)).natDegree < d + k * (f.natDegree - 1) + J := by
      calc
        _ ≤ max (hassePowerQuotient f hk (v.1 j)).natDegree
            (C a * hassePowerQuotient f
              (show k ≤ l + ((q - 1) / 2) by omega) (v.2 j)).natDegree + j := by
          exact natDegree_mul_le.trans
            (add_le_add (natDegree_add_le _ _) (by simp))
        _ < d + k * (f.natDegree - 1) + J := by
          have hca : (C a * hassePowerQuotient f
              (show k ≤ l + ((q - 1) / 2) by omega) (v.2 j)).natDegree <
              d + k * (f.natDegree - 1) :=
            (natDegree_C_mul_le _ _).trans_lt hs'
          exact Nat.add_lt_add (max_lt hr' hca) j.isLt
    exact Nat.le_pred_of_lt hterm
  exact hsum.trans_lt (by omega)

/-- The complete homogeneous linear system (22), with each row placed in
its source-sharp degree-bounded polynomial space. -/
noncomputable def stepanovConstraintLinearMap
    {F : Type*} [Field F] (f : F[X]) (a : F)
    (hf : f ≠ 0) (hm : 0 < f.natDegree)
    (q l J d : ℕ) (hd : 0 < d) :
    StepanovCoefficientSpace F J d →ₗ[F]
      ((k : Fin l) → Polynomial.degreeLT F
        (d + (k : ℕ) * (f.natDegree - 1) + J)) where
  toFun v k := ⟨stepanovConstraintPolynomial f a q l J d k k.isLt.le v, by
    rw [Polynomial.mem_degreeLT]
    by_cases hz : stepanovConstraintPolynomial f a q l J d k k.isLt.le v = 0
    · rw [hz, degree_zero]
      exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree hz, Nat.cast_lt]
      exact stepanovConstraintPolynomial_natDegree
        f a hf hm hd k.isLt.le v⟩
  map_add' v w := by
    apply _root_.funext
    intro k
    apply Subtype.ext
    change stepanovConstraintPolynomial f a q l J d k k.isLt.le (v + w) =
      stepanovConstraintPolynomial f a q l J d k k.isLt.le v +
        stepanovConstraintPolynomial f a q l J d k k.isLt.le w
    unfold stepanovConstraintPolynomial
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _hj
    have hr : hassePowerQuotient f k.isLt.le ((v + w).1 j) =
        hassePowerQuotient f k.isLt.le (v.1 j) +
          hassePowerQuotient f k.isLt.le (w.1 j) := by
      change hassePowerQuotient f k.isLt.le (v.1 j + w.1 j) = _
      exact (hassePowerQuotientLinearMap f hf k.isLt.le).map_add _ _
    have hs : hassePowerQuotient f
          (show (k : ℕ) ≤ l + ((q - 1) / 2) by omega) ((v + w).2 j) =
        hassePowerQuotient f
            (show (k : ℕ) ≤ l + ((q - 1) / 2) by omega) (v.2 j) +
          hassePowerQuotient f
            (show (k : ℕ) ≤ l + ((q - 1) / 2) by omega) (w.2 j) := by
      change hassePowerQuotient f _ (v.2 j + w.2 j) = _
      exact (hassePowerQuotientLinearMap f hf
        (show (k : ℕ) ≤ l + ((q - 1) / 2) by omega)).map_add _ _
    rw [hr, hs]
    ring
  map_smul' c v := by
    apply _root_.funext
    intro k
    apply Subtype.ext
    change stepanovConstraintPolynomial f a q l J d k k.isLt.le (c • v) =
      c • stepanovConstraintPolynomial f a q l J d k k.isLt.le v
    unfold stepanovConstraintPolynomial
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _hj
    have hr : hassePowerQuotient f k.isLt.le ((c • v).1 j) =
        c • hassePowerQuotient f k.isLt.le (v.1 j) := by
      change hassePowerQuotient f k.isLt.le (c • v.1 j) = _
      exact (hassePowerQuotientLinearMap f hf k.isLt.le).map_smul c _
    have hs : hassePowerQuotient f
          (show (k : ℕ) ≤ l + ((q - 1) / 2) by omega) ((c • v).2 j) =
        c • hassePowerQuotient f
          (show (k : ℕ) ≤ l + ((q - 1) / 2) by omega) (v.2 j) := by
      change hassePowerQuotient f _ (c • v.2 j) = _
      exact (hassePowerQuotientLinearMap f hf
        (show (k : ℕ) ≤ l + ((q - 1) / 2) by omega)).map_smul c _
    rw [hr, hs]
    simp only [smul_eq_C_mul]
    ring

/-- Exact scalar equation count of system (22). -/
theorem finrank_stepanovConstraintSystem
    {F : Type*} [Field F] (m l J d : ℕ) :
    finrank F ((k : Fin l) → Polynomial.degreeLT F
        (d + (k : ℕ) * (m - 1) + J)) =
      ∑ k : Fin l, (d + (k : ℕ) * (m - 1) + J) := by
  rw [Module.finrank_pi_fintype]
  apply Finset.sum_congr rfl
  intro k _hk
  simpa using Module.finrank_eq_card_basis
    (Polynomial.degreeLT.basis F (d + (k : ℕ) * (m - 1) + J))

/-- Dimension-count existence theorem for a nonzero solution of all
constraints (22).  Its hypothesis is the exact source variable-versus-row
count, before the later numerical choice of `l` and `J`. -/
theorem exists_stepanovCoefficient_constraints_eq_zero
    {F : Type*} [Field F] (f : F[X]) (a : F)
    (hf : f ≠ 0) (hm : 0 < f.natDegree)
    (q l J d : ℕ) (hd : 0 < d)
    (hdim : (∑ k : Fin l,
        (d + (k : ℕ) * (f.natDegree - 1) + J)) < 2 * J * d) :
    ∃ v : StepanovCoefficientSpace F J d,
      v ≠ 0 ∧ stepanovConstraintLinearMap f a hf hm q l J d hd v = 0 := by
  apply exists_ne_zero_solution_of_finrank_lt
  rw [finrank_stepanovConstraintSystem,
    finrank_stepanovCoefficientSpace]
  exact hdim

/-- A zero of the `k`th row of (22) forces the `k`th Hasse derivative of
the auxiliary polynomial to vanish at every point with quadratic value
`a`. -/
theorem stepanovConstraint_implies_hasse_eval_zero
    {F : Type*} [Field F] [Fintype F]
    {p n l J d k : ℕ} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n)
    (f : F[X]) (a x : F) (v : StepanovCoefficientSpace F J d)
    (hk : k < l) (hlq : l ≤ p ^ n)
    (ha : (f.eval x) ^ ((p ^ n - 1) / 2) = a)
    (hconstraint :
      stepanovConstraintPolynomial f a (p ^ n) l J d k hk.le v = 0) :
    (hasseDeriv k (stepanovAuxiliary f (p ^ n) l J d v)).eval x = 0 := by
  rw [stepanovAuxiliary_equation20 f v hk.le (hk.trans_le hlq)]
  rw [eval_mul]
  suffices hsum : (eval x) (∑ j : Fin J,
      (hassePowerQuotient f hk.le (v.1 j) +
        hassePowerQuotient f
          (show k ≤ l + ((p ^ n - 1) / 2) by omega) (v.2 j) *
            f ^ ((p ^ n - 1) / 2)) * X ^ ((j : ℕ) * p ^ n)) = 0 by
    rw [hsum, mul_zero]
  have hc := congrArg (eval x) hconstraint
  unfold stepanovConstraintPolynomial at hc
  simp only [eval_finsetSum, eval_mul, eval_add, eval_C, eval_pow, eval_X] at hc ⊢
  rw [ha]
  have hxq : x ^ (p ^ n) = x := by
    rw [← hcard]
    exact FiniteField.pow_card x
  have hjq (j : Fin J) : (j : ℕ) * p ^ n = p ^ n * (j : ℕ) :=
    Nat.mul_comm _ _
  simp_rw [hjq, pow_mul, hxq]
  simpa [mul_comm] using hc

/-- If the whole system (22) vanishes, every point where `f(x)` is zero
or has quadratic value `a` is a root of the auxiliary polynomial with
multiplicity at least `l`; this is implication (17). -/
theorem stepanovAuxiliary_uniform_rootMultiplicity
    {F : Type*} [Field F] [Fintype F]
    {p n l J d : ℕ} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n)
    (f : F[X]) (a : F) (hf : f ≠ 0) (hm : 0 < f.natDegree)
    (hd : 0 < d) (hlq : l ≤ p ^ n)
    (v : StepanovCoefficientSpace F J d)
    (hconstraints :
      stepanovConstraintLinearMap f a hf hm (p ^ n) l J d hd v = 0)
    (x : F)
    (hx : f.eval x = 0 ∨
      (f.eval x) ^ ((p ^ n - 1) / 2) = a) :
    (X - C x) ^ l ∣ stepanovAuxiliary f (p ^ n) l J d v := by
  apply (hasseRootMultiplicityCriterion _ _ _).2
  intro k hk
  rcases hx with hx0 | hxa
  · rw [stepanovAuxiliary_equation20 f v hk.le (hk.trans_le hlq)]
    rw [eval_mul, eval_pow, hx0]
    have hlk : 0 < l - k := Nat.sub_pos_of_lt hk
    rw [zero_pow hlk.ne', zero_mul]
  · apply stepanovConstraint_implies_hasse_eval_zero
      hcard f a x v hk hlq hxa
    have hkzero := congrFun hconstraints ⟨k, hk⟩
    exact congrArg Subtype.val hkzero

/-- The source degree estimate for the Stepanov auxiliary polynomial.
This is the strict form of the estimate immediately preceding (14). -/
theorem stepanovAuxiliary_natDegree_lt
    {F : Type*} [Field F] (f : F[X])
    {q l J d : ℕ} (hq : 0 < q) (hd : 0 < d)
    (v : StepanovCoefficientSpace F J d) :
    (stepanovAuxiliary f q l J d v).natDegree <
      f.natDegree * (l + ((q - 1) / 2)) + d + J * q := by
  let e := (q - 1) / 2
  have hcore : (stepanovAuxiliaryCore f q J d v).natDegree <
      d + e * f.natDegree + J * q := by
    unfold stepanovAuxiliaryCore
    have hsum : (∑ j : Fin J,
        ((v.1 j : F[X]) + (v.2 j : F[X]) * f ^ e) *
          X ^ ((j : ℕ) * q)).natDegree ≤
        d + e * f.natDegree + J * q - 1 := by
      apply natDegree_sum_le_of_forall_le
      intro j _hj
      have hr : (v.1 j : F[X]).natDegree < d := by
        by_cases hz : (v.1 j : F[X]) = 0
        · simp [hz, hd]
        · exact (natDegree_lt_iff_degree_lt hz).2 (mem_degreeLT.1 (v.1 j).2)
      have hs : (v.2 j : F[X]).natDegree < d := by
        by_cases hz : (v.2 j : F[X]) = 0
        · simp [hz, hd]
        · exact (natDegree_lt_iff_degree_lt hz).2 (mem_degreeLT.1 (v.2 j).2)
      have hterm : (((v.1 j : F[X]) + (v.2 j : F[X]) * f ^ e) *
          X ^ ((j : ℕ) * q)).natDegree <
          d + e * f.natDegree + J * q := by
        calc
          _ ≤ max (v.1 j : F[X]).natDegree
              ((v.2 j : F[X]) * f ^ e).natDegree + (j : ℕ) * q := by
            exact natDegree_mul_le.trans
              (Nat.add_le_add (natDegree_add_le _ _) (by simp))
          _ ≤ max (v.1 j : F[X]).natDegree
              ((v.2 j : F[X]).natDegree + e * f.natDegree) + (j : ℕ) * q := by
            gcongr
            exact natDegree_mul_le.trans
              (Nat.add_le_add_left natDegree_pow_le _)
          _ < d + e * f.natDegree + J * q := by
            have hmax : max (v.1 j : F[X]).natDegree
                ((v.2 j : F[X]).natDegree + e * f.natDegree) <
                d + e * f.natDegree := by
              apply max_lt
              · exact hr.trans_le (Nat.le_add_right _ _)
              · exact Nat.add_lt_add_right hs _
            exact Nat.add_lt_add hmax
              (Nat.mul_lt_mul_of_pos_right j.isLt hq)
      exact Nat.le_pred_of_lt hterm
    exact hsum.trans_lt (by omega)
  unfold stepanovAuxiliary
  calc
    _ ≤ l * f.natDegree + (stepanovAuxiliaryCore f q J d v).natDegree := by
      exact natDegree_mul_le.trans
        (Nat.add_le_add_right natDegree_pow_le _)
    _ < l * f.natDegree + (d + e * f.natDegree + J * q) :=
      Nat.add_lt_add_left hcore _
    _ = f.natDegree * (l + ((q - 1) / 2)) + d + J * q := by
      dsimp [e]
      ring

/-- Stepanov inequality (14), with the exact source parameter conditions.
The left side counts every zero of `f` together with every point where its
quadratic character has the prescribed value. -/
theorem stepanov_point_set_cardinality_bound
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p n l J d : ℕ} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n)
    (f : F[X]) (a : F) (hf : f ≠ 0) (hm : 0 < f.natDegree)
    (hd : 0 < d) (hl : 0 < l) (hlq : l ≤ p ^ n)
    (hqodd : Odd (p ^ n))
    (hsize : 2 * (d - 1) + f.natDegree < p ^ n)
    (hf0 : f.coeff 0 ≠ 0) (hnsq : ¬ IsScalarSquare f)
    (hdim : (∑ k : Fin l,
        (d + (k : ℕ) * (f.natDegree - 1) + J)) < 2 * J * d) :
    l * (Finset.univ.filter fun x : F =>
      f.eval x = 0 ∨ (f.eval x) ^ ((p ^ n - 1) / 2) = a).card <
      f.natDegree * (l + ((p ^ n - 1) / 2)) + d + J * (p ^ n) := by
  classical
  obtain ⟨v, hv, hconstraints⟩ :=
    exists_stepanovCoefficient_constraints_eq_zero
      f a hf hm (p ^ n) l J d hd hdim
  have hqoddF : Odd (Fintype.card F) := by
    rw [hcard]
    exact hqodd
  have hsizeF : 2 * (d - 1) + f.natDegree < Fintype.card F := by
    rw [hcard]
    exact hsize
  have haux : stepanovAuxiliary f (p ^ n) l J d v ≠ 0 := by
    simpa only [hcard] using
      (stepanovAuxiliary_ne_zero (f := f) (l := l) (J := J) (d := d)
        hf hd hqoddF hsizeF hf0 hnsq v hv)
  have hmul : l * (Finset.univ.filter fun x : F =>
      f.eval x = 0 ∨ (f.eval x) ^ ((p ^ n - 1) / 2) = a).card ≤
      (stepanovAuxiliary f (p ^ n) l J d v).natDegree := by
    apply card_mul_le_natDegree_of_uniform_rootMultiplicity _ haux _ hl
    intro x hx
    exact stepanovAuxiliary_uniform_rootMultiplicity
      hcard f a hf hm hd hlq v hconstraints x (Finset.mem_filter.mp hx).2
  exact hmul.trans_lt (stepanovAuxiliary_natDegree_lt f
    (pow_pos (Fact.out : p.Prime).pos n) hd v)

end KloostermanWeil.Stepanov

end
end

section
open Finset Polynomial KloostermanWeil.Stepanov
namespace Five
noncomputable section

lemma step_dimension {m : ℕ} (hm : 0 < m) :
    (∑ k : Fin (6*m), (100*m^2 + (k:ℕ)*(m-1)+4*m)) < 2*(4*m)*(100*m^2) := by
  calc
    _ ≤ ∑ _k : Fin (6*m), (100*m^2 + (6*m)*m + 4*m) := by
      exact sum_le_sum fun k _ => Nat.add_le_add_right
        (Nat.add_le_add_left (Nat.mul_le_mul k.isLt.le (Nat.sub_le _ _)) _) _
    _ < _ := by
      rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      nlinarith [Nat.mul_le_mul_left (m^2) (show 1 ≤ m from hm),show 0 < m^2 by positivity]

lemma step_card_bound {p m N : ℕ} (hm : 0 < m) (hp : 1000*m^2 < p)
    (hu : 6*m*N < m*(6*m+(p-1)/2)+100*m^2+4*m*p) : 10*N ≤ 9*p := by
  have h := Nat.mul_le_mul_left m (show (p-1)/2 ≤ p by omega)
  apply le_of_mul_le_mul_left _ hm
  nlinarith [Nat.mul_le_mul_right p (show 1 ≤ m from hm)]

variable {p : ℕ} [Fact p.Prime]

lemma sparse (f : (ZMod p)[X]) (hz : f.eval 0 ≠ 0)
    (ht : ∃ t, f.eval t = 0 ∧ (derivative f).eval t ≠ 0)
    (hp : 1000*f.natDegree^2 < p) (S : Finset (ZMod p)) (hs : ∀ t ∈ S, IsSquare (f.eval t)) :
    10*S.card ≤ 9*p := by
  obtain ⟨t,ht,hd⟩ := ht
  have hf : f ≠ 0 := by rintro rfl; simp at hz
  have hm : 0 < f.natDegree := by
    by_contra! h
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h),derivative_C] at hd
    simp at hd
  have hn : ¬ IsScalarSquare f := by
    rintro ⟨c,hc,g,hg⟩
    rw [hg,eval_mul,eval_C,eval_pow] at ht
    have hgt := sq_eq_zero_iff.mp ((mul_eq_zero.mp ht).resolve_left hc)
    simp [hg,derivative_mul,derivative_pow,hgt] at hd
  have hp' : 2 < p := by nlinarith
  have ho := (Fact.out : p.Prime).odd_of_ne_two hp'.ne'
  have H := stepanov_point_set_cardinality_bound (p:=p) (n:=1)
    (by rw [ZMod.card,pow_one]) f 1 hf hm
    (by positivity : 0 < 100*f.natDegree^2) (by positivity : 0 < 6*f.natDegree)
    (by rw [pow_one]; nlinarith) (by rwa [pow_one])
    (by rw [pow_one]; nlinarith [Nat.sub_le (100*f.natDegree^2) 1])
    (by rwa [coeff_zero_eq_eval_zero]) hn (step_dimension hm)
  simp only [pow_one] at H
  refine le_trans (Nat.mul_le_mul_left 10 (card_le_card ?_)) (step_card_bound hm hp H)
  intro x hx
  obtain ⟨y,hy⟩ := hs x hx
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  by_cases he : y = 0
  · exact Or.inl (by simp [hy,he])
  right
  rw [hy,← sq,← pow_mul,show 2*((p-1)/2) = p-1 by obtain ⟨k,hk⟩ := ho; omega]
  exact ZMod.pow_card_sub_one_eq_one he
end
end Five
end

section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-491669.lean#L1264-L2122 (via LTS Wiki)
-- LargeSieve

-- Sieve portion of the upstream proof of Erdos980.erdos_980.variants.erdos_two.
-- Original blob 8ffd41d3fe0f1dccd689e46f4b5a7fc937c04958 (Apache 2.0).
section kitLS
/-!
# The arithmetic large sieve (OMA kit)

* `OMALargeSieve.large_sieve_points` : analytic large sieve for `δ`-separated points,
  `∑_r |∑_{n ∈ F} c_n e(n x_r)|² ≤ (N + 2/δ) ∑ |c_n|²` for `F` inside `N` consecutive integers.
* `OMALargeSieve.large_sieve_farey` : the Farey version
  `∑_{q ≤ Q} ∑_{(a,q)=1} |S(a/q)|² ≤ (N + 2Q²) ∑ |c_n|²`.

Proof: duality + a trapezoid (box * box) majorant of the interval, whose kernel decays like
`1/‖θ‖²`; the separated points then contribute `∑ 1/(kδ)² ≤ 2/δ²` on each side.
-/

namespace OMALargeSieve

open Finset Complex

/-- `e(x) = exp(2πix)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

/-- Distance to the nearest integer. -/
noncomputable def dist1 (x : ℝ) : ℝ := |x - round x|

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma e_zero : e 0 = 1 := by simp [e]

lemma e_int (k : ℤ) : e k = 1 := by
  unfold e
  rw [show (2 * Real.pi * Complex.I * ((k : ℝ) : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma e_add_int (x : ℝ) (k : ℤ) : e (x + k) = e x := by
  rw [e_add, e_int, mul_one]

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  rw [show (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma conj_e (x : ℝ) : (starRingEnd ℂ) (e x) = e (-x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  push_cast; ring

lemma e_nat_mul (n : ℕ) (x : ℝ) : e (n * x) = e x ^ n := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1; push_cast; ring

lemma dist1_nonneg (x : ℝ) : 0 ≤ dist1 x := abs_nonneg _

lemma dist1_le (x : ℝ) (k : ℤ) : dist1 x ≤ |x - k| := round_le x k

lemma dist1_le_half (x : ℝ) : dist1 x ≤ 1 / 2 := abs_sub_round x

lemma dist1_neg (x : ℝ) : dist1 (-x) = dist1 x := by
  apply le_antisymm
  · have := dist1_le (-x) (-round x)
    rw [show -x - ((-round x : ℤ) : ℝ) = -(x - round x) by push_cast; ring, abs_neg] at this
    exact this
  · have := dist1_le x (-round (-x))
    rw [show x - ((-round (-x) : ℤ) : ℝ) = -(-x - round (-x)) by push_cast; ring, abs_neg] at this
    exact this

lemma dist1_sub_comm (x y : ℝ) : dist1 (x - y) = dist1 (y - x) := by
  rw [← dist1_neg, neg_sub]

/-- `|e(x) - 1| ≥ 4 ‖x‖`. -/
lemma four_dist1_le_norm_e_sub_one (x : ℝ) : 4 * dist1 x ≤ ‖e x - 1‖ := by
  set t := x - round x with ht
  have hx : e x = e t := by
    rw [ht, show x - (round x : ℝ) = x + ((-round x : ℤ) : ℝ) by push_cast; ring, e_add_int]
  have ht2 : |t| ≤ 1 / 2 := abs_sub_round x
  have hnorm : ‖e t - 1‖ = ‖2 * Real.sin (Real.pi * t)‖ := by
    unfold e
    rw [show (2 * Real.pi * Complex.I * (t : ℂ)) = Complex.I * ((2 * Real.pi * t : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_exp_I_mul_ofReal_sub_one]
    congr 2; ring_nf
  rw [hx, hnorm, Real.norm_eq_abs, abs_mul, abs_two]
  unfold dist1
  rw [← ht]
  have hpi := Real.pi_pos
  rcases le_total 0 t with h0 | h0
  · have h1 : 0 ≤ Real.pi * t := by positivity
    have h2 : Real.pi * t ≤ Real.pi / 2 := by
      rw [abs_of_nonneg h0] at ht2; nlinarith
    have := Real.mul_le_sin h1 h2
    rw [abs_of_nonneg h0, abs_of_nonneg (le_trans (mul_nonneg (by positivity) h1) this)]
    have : 2 / Real.pi * (Real.pi * t) = 2 * t := by field_simp
    linarith
  · have h1 : 0 ≤ Real.pi * (-t) := by nlinarith
    have h2 : Real.pi * (-t) ≤ Real.pi / 2 := by
      rw [abs_of_nonpos h0] at ht2; nlinarith
    have := Real.mul_le_sin h1 h2
    rw [show Real.pi * (-t) = -(Real.pi * t) by ring, Real.sin_neg] at this
    have hs : 0 ≤ -Real.sin (Real.pi * t) :=
      le_trans (mul_nonneg (by positivity) (by linarith : 0 ≤ -(Real.pi * t))) this
    rw [abs_of_nonpos h0, abs_of_nonpos (by linarith)]
    have : 2 / Real.pi * -(Real.pi * t) = 2 * (-t) := by field_simp
    linarith

/-- Geometric sum bound `|∑_{m<A} e(mx)| ≤ 1/(2‖x‖)`. -/
lemma norm_sum_e_le (A : ℕ) (x : ℝ) (hx : 0 < dist1 x) :
    ‖∑ m ∈ range A, e (m * x)‖ ≤ 1 / (2 * dist1 x) := by
  have h4 := four_dist1_le_norm_e_sub_one x
  have hne : e x - 1 ≠ 0 := by
    intro h; rw [h, norm_zero] at h4; linarith
  have hne' : e x ≠ 1 := sub_ne_zero.mp hne
  simp_rw [e_nat_mul]
  rw [geom_sum_eq hne', norm_div]
  have hnum : ‖e x ^ A - 1‖ ≤ 2 := by
    calc ‖e x ^ A - 1‖ ≤ ‖e x ^ A‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_e, one_pow, norm_one]; norm_num
  have hpos : 0 < ‖e x - 1‖ := by linarith
  rw [div_le_div_iff₀ hpos (by positivity)]
  nlinarith

/-! ### Counting separated points -/

lemma sum_inv_sq_nat_le (s : Finset ℕ) (hs : ∀ i ∈ s, 0 < i) :
    ∑ i ∈ s, ((i : ℝ) ^ 2)⁻¹ ≤ 2 := by
  set K := s.sup id
  have hsub : s ⊆ Ioo 0 (K + 1) := by
    intro i hi
    rw [mem_Ioo]
    exact ⟨hs i hi, Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)⟩
  calc ∑ i ∈ s, ((i : ℝ) ^ 2)⁻¹ ≤ ∑ i ∈ Ioo 0 (K + 1), ((i : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 2 / ((0 : ℕ) + 1 : ℝ) := sum_Ioo_inv_sq_le 0 (K + 1)
    _ = 2 := by norm_num

/-- Points `t_s ≥ δ`, pairwise `δ`-separated: `∑ 1/t_s² ≤ 2/δ²`. -/
lemma sum_inv_sq_sep {ι : Type*} (S : Finset ι) (t : ι → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hpos : ∀ s ∈ S, δ ≤ t s)
    (hsep : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → δ ≤ |t s - t s'|) :
    ∑ s ∈ S, 1 / t s ^ 2 ≤ 2 / δ ^ 2 := by
  set k : ι → ℕ := fun s => ⌊t s / δ⌋₊ with hk
  have hk1 : ∀ s ∈ S, 1 ≤ k s := by
    intro s hs
    have : (1 : ℝ) ≤ t s / δ := by rw [le_div_iff₀ hδ]; linarith [hpos s hs]
    exact Nat.le_floor (by exact_mod_cast this)
  have hkle : ∀ s ∈ S, (k s : ℝ) * δ ≤ t s := by
    intro s hs
    have h0 : 0 ≤ t s / δ := div_nonneg (by linarith [hpos s hs]) hδ.le
    have := Nat.floor_le h0
    rw [le_div_iff₀ hδ] at this
    exact this
  have hinj : Set.InjOn k S := by
    intro s hs s' hs' hss
    by_contra hne
    have h1 := Nat.floor_le (div_nonneg (by linarith [hpos s hs]) hδ.le : 0 ≤ t s / δ)
    have h2 := Nat.lt_floor_add_one (t s / δ)
    have h3 := Nat.floor_le (div_nonneg (by linarith [hpos s' hs']) hδ.le : 0 ≤ t s' / δ)
    have h4 := Nat.lt_floor_add_one (t s' / δ)
    have hkk : (⌊t s / δ⌋₊ : ℝ) = ⌊t s' / δ⌋₊ := by exact_mod_cast hss
    have hlt : |t s / δ - t s' / δ| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    have := hsep s hs s' hs' hne
    rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at hlt
    linarith
  have hterm : ∀ s ∈ S, 1 / t s ^ 2 ≤ (1 / δ ^ 2) * ((k s : ℝ) ^ 2)⁻¹ := by
    intro s hs
    have hk0 : (0 : ℝ) < k s := by exact_mod_cast hk1 s hs
    have hkd := hkle s hs
    have hpos' : 0 < (k s : ℝ) * δ := by positivity
    have : ((k s : ℝ) * δ) ^ 2 ≤ t s ^ 2 := pow_le_pow_left₀ hpos'.le hkd 2
    calc 1 / t s ^ 2 ≤ 1 / ((k s : ℝ) * δ) ^ 2 := one_div_le_one_div_of_le (by positivity) this
      _ = (1 / δ ^ 2) * ((k s : ℝ) ^ 2)⁻¹ := by rw [mul_pow]; field_simp
  calc ∑ s ∈ S, 1 / t s ^ 2 ≤ ∑ s ∈ S, (1 / δ ^ 2) * ((k s : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum hterm
    _ = (1 / δ ^ 2) * ∑ i ∈ S.image k, ((i : ℝ) ^ 2)⁻¹ := by
        rw [← Finset.mul_sum, Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
    _ ≤ (1 / δ ^ 2) * 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_inv_sq_nat_le
        intro i hi
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hi
        exact hk1 s hs
    _ = 2 / δ ^ 2 := by ring

/-- Separated points on the circle: `∑_{s ≠ r} 1/‖x_r - x_s‖² ≤ 4/δ²`. -/
lemma sum_inv_sq_dist1_le {ι : Type*} [DecidableEq ι] (R : Finset ι) (x : ι → ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hsep : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → δ ≤ dist1 (x r - x s)) (r : ι)
    (hr : r ∈ R) :
    ∑ s ∈ R.erase r, 1 / dist1 (x r - x s) ^ 2 ≤ 4 / δ ^ 2 := by
  set t : ι → ℝ := fun s => (x s - x r) - round (x s - x r) with ht
  have habs : ∀ s, dist1 (x r - x s) = |t s| := by
    intro s; rw [dist1_sub_comm]; rfl
  have hge : ∀ s ∈ R.erase r, δ ≤ |t s| := by
    intro s hs
    rw [← habs]
    obtain ⟨hne, hs'⟩ := Finset.mem_erase.mp hs
    exact hsep r hr s hs' (Ne.symm hne)
  have hsep' : ∀ s ∈ R.erase r, ∀ s' ∈ R.erase r, s ≠ s' → δ ≤ |t s - t s'| := by
    intro s hs s' hs' hne
    have h1 := hsep s (Finset.mem_of_mem_erase hs) s' (Finset.mem_of_mem_erase hs') hne
    have h2 := dist1_le (x s - x s') (round (x s - x r) - round (x s' - x r))
    have : t s - t s' = (x s - x s') - (((round (x s - x r) - round (x s' - x r) : ℤ)) : ℝ) := by
      simp only [ht]; push_cast; ring
    rw [this]; linarith
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun s => 0 < t s)]
  have hP : ∑ s ∈ (R.erase r).filter (fun s => 0 < t s), 1 / dist1 (x r - x s) ^ 2
      ≤ 2 / δ ^ 2 := by
    have := sum_inv_sq_sep ((R.erase r).filter (fun s => 0 < t s)) t δ hδ
      (by
        intro s hs
        obtain ⟨hs1, hs2⟩ := Finset.mem_filter.mp hs
        have := hge s hs1; rwa [abs_of_pos hs2] at this)
      (by
        intro s hs s' hs' hne
        exact hsep' s (Finset.mem_filter.mp hs).1 s' (Finset.mem_filter.mp hs').1 hne)
    refine le_trans (le_of_eq ?_) this
    apply Finset.sum_congr rfl
    intro s hs
    rw [habs, abs_of_pos (Finset.mem_filter.mp hs).2]
  have hN : ∑ s ∈ (R.erase r).filter (fun s => ¬ 0 < t s), 1 / dist1 (x r - x s) ^ 2
      ≤ 2 / δ ^ 2 := by
    have := sum_inv_sq_sep ((R.erase r).filter (fun s => ¬ 0 < t s)) (fun s => - t s) δ hδ
      (by
        intro s hs
        obtain ⟨hs1, hs2⟩ := Finset.mem_filter.mp hs
        have := hge s hs1; rwa [abs_of_nonpos (not_lt.mp hs2)] at this)
      (by
        intro s hs s' hs' hne
        have := hsep' s (Finset.mem_filter.mp hs).1 s' (Finset.mem_filter.mp hs').1 hne
        rwa [show -t s - -t s' = -(t s - t s') by ring, abs_neg])
    refine le_trans (le_of_eq ?_) this
    apply Finset.sum_congr rfl
    intro s hs
    rw [habs, abs_of_nonpos (not_lt.mp (Finset.mem_filter.mp hs).2)]
  have h4 : 4 / δ ^ 2 = 2 / δ ^ 2 + 2 / δ ^ 2 := by ring
  linarith

/-! ### The dual inequality -/

/-- The trapezoid kernel `K(θ) = ∑_{j<H} ∑_{m<A} e((M+m-j)θ)`. -/
noncomputable def kernel (M : ℤ) (A H : ℕ) (θ : ℝ) : ℂ :=
  ∑ j ∈ range H, ∑ m ∈ range A, e (((M + m - j : ℤ) : ℝ) * θ)

lemma norm_kernel_le_triv (M : ℤ) (A H : ℕ) (θ : ℝ) : ‖kernel M A H θ‖ ≤ H * A := by
  unfold kernel
  calc ‖∑ j ∈ range H, ∑ m ∈ range A, e (((M + m - j : ℤ) : ℝ) * θ)‖
      ≤ ∑ j ∈ range H, ‖∑ m ∈ range A, e (((M + m - j : ℤ) : ℝ) * θ)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ range H, ∑ m ∈ range A, ‖e (((M + m - j : ℤ) : ℝ) * θ)‖ :=
        Finset.sum_le_sum (fun _ _ => norm_sum_le _ _)
    _ = H * A := by simp [norm_e]

lemma norm_kernel_le (M : ℤ) (A H : ℕ) (θ : ℝ) (hθ : 0 < dist1 θ) :
    ‖kernel M A H θ‖ ≤ 1 / (4 * dist1 θ ^ 2) := by
  unfold kernel
  have hrw : ∀ j m : ℕ, e (((M + m - j : ℤ) : ℝ) * θ) =
      e (M * θ) * (e (m * θ) * e (j * (-θ))) := by
    intro j m; rw [← e_add, ← e_add]; congr 1; push_cast; ring
  simp_rw [hrw]
  have hfac : (∑ j ∈ range H, ∑ m ∈ range A, e (M * θ) * (e (m * θ) * e (j * (-θ)))) =
      e (M * θ) * ((∑ m ∈ range A, e (m * θ)) * ∑ j ∈ range H, e (j * (-θ))) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum]
  rw [hfac, norm_mul, norm_mul, norm_e, one_mul]
  have h1 := norm_sum_e_le A θ hθ
  have h2 := norm_sum_e_le H (-θ) (by rwa [dist1_neg])
  rw [dist1_neg] at h2
  calc ‖∑ m ∈ range A, e (m * θ)‖ * ‖∑ j ∈ range H, e (j * (-θ))‖
      ≤ (1 / (2 * dist1 θ)) * (1 / (2 * dist1 θ)) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = 1 / (4 * dist1 θ ^ 2) := by field_simp; ring

lemma sum_sym_le {ι : Type*} (R : Finset ι) (u : ι → ℝ) (κ : ι → ι → ℝ)
    (hκ : ∀ r s, κ r s = κ s r) (hκ0 : ∀ r s, 0 ≤ κ r s) :
    ∑ r ∈ R, ∑ s ∈ R, u r * u s * κ r s ≤ ∑ r ∈ R, ∑ s ∈ R, u r ^ 2 * κ r s := by
  have h2 : ∑ r ∈ R, ∑ s ∈ R, u s ^ 2 * κ r s = ∑ r ∈ R, ∑ s ∈ R, u r ^ 2 * κ r s := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => by rw [hκ]))
  calc ∑ r ∈ R, ∑ s ∈ R, u r * u s * κ r s
      ≤ ∑ r ∈ R, ∑ s ∈ R, (u r ^ 2 * κ r s / 2 + u s ^ 2 * κ r s / 2) := by
        apply Finset.sum_le_sum; intro r _; apply Finset.sum_le_sum; intro s _
        have := hκ0 r s
        nlinarith [sq_nonneg (u r - u s), mul_nonneg this (sq_nonneg (u r - u s))]
    _ = (∑ r ∈ R, ∑ s ∈ R, u r ^ 2 * κ r s) / 2 + (∑ r ∈ R, ∑ s ∈ R, u s ^ 2 * κ r s) / 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_div]
    _ = ∑ r ∈ R, ∑ s ∈ R, u r ^ 2 * κ r s := by rw [h2]; ring

/-- **Dual large sieve** for `δ`-separated points. -/
theorem dual_large_sieve {ι : Type*} [DecidableEq ι] (R : Finset ι) (x : ι → ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hsep : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → δ ≤ dist1 (x r - x s)) (M : ℤ) (N : ℕ)
    (b : ι → ℂ) :
    ∑ n ∈ range N, ‖∑ r ∈ R, b r * e (((M + n : ℤ) : ℝ) * x r)‖ ^ 2
      ≤ (N + 2 / δ) * ∑ r ∈ R, ‖b r‖ ^ 2 := by
  set T : ℤ → ℂ := fun t => ∑ r ∈ R, b r * e ((t : ℝ) * x r) with hT
  show ∑ n ∈ range N, ‖T (M + n)‖ ^ 2 ≤ (N + 2 / δ) * ∑ r ∈ R, ‖b r‖ ^ 2
  set H := ⌈1 / δ⌉₊ with hHdef
  have hH1 : 1 ≤ H := Nat.ceil_pos.mpr (by positivity)
  have hHge : 1 / δ ≤ H := Nat.le_ceil _
  have hHlt : (H : ℝ) < 1 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
  set A := N + H - 1 with hAdef
  have hAcast : (A : ℝ) = N + H - 1 := by
    rw [hAdef, Nat.cast_sub (by omega)]; push_cast; ring
  set X := ∑ n ∈ range N, ‖T (M + n)‖ ^ 2 with hX
  set B := ∑ r ∈ R, ‖b r‖ ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  -- step 1: averaging over shifts
  have step1 : (H : ℝ) * X ≤ ∑ j ∈ range H, ∑ m ∈ range A, ‖T (M + m - j)‖ ^ 2 := by
    have : (H : ℝ) * X = ∑ j ∈ range H, X := by simp
    rw [this]
    apply Finset.sum_le_sum
    intro j hj
    have hjH := Finset.mem_range.mp hj
    calc X = ∑ m ∈ Ico j (j + N), ‖T (M + m - j)‖ ^ 2 := by
          rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, hX]
          refine Finset.sum_congr rfl (fun n _ => ?_)
          congr 3; push_cast; ring
      _ ≤ ∑ m ∈ range A, ‖T (M + m - j)‖ ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro m hm; rw [Finset.mem_Ico] at hm; rw [Finset.mem_range]; omega
          · intros; positivity
  -- step 2: expansion
  have hexp : ∀ t : ℤ, ((‖T t‖ ^ 2 : ℝ) : ℂ) = ∑ p ∈ R ×ˢ R,
      b p.1 * (starRingEnd ℂ) (b p.2) * e ((t : ℝ) * (x p.1 - x p.2)) := by
    intro t
    rw [Complex.ofReal_pow, ← Complex.mul_conj', Finset.sum_product]
    simp only [hT, map_sum, map_mul, conj_e, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_))
    rw [show (t : ℝ) * (x r - x s) = t * x r + -(t * x s) by ring, e_add]; ring
  have step2 : ((∑ j ∈ range H, ∑ m ∈ range A, ‖T (M + m - j)‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ R ×ˢ R, b p.1 * (starRingEnd ℂ) (b p.2) * kernel M A H (x p.1 - x p.2) := by
    simp_rw [Complex.ofReal_sum, hexp, kernel, Finset.mul_sum]
    conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  -- step 3: bound the kernel
  set κ : ι → ι → ℝ := fun r s => if r = s then (H : ℝ) * A else 1 / (4 * dist1 (x r - x s) ^ 2)
    with hκ
  have hκsym : ∀ r s, κ r s = κ s r := by
    intro r s
    simp only [hκ]
    by_cases h : r = s
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h), dist1_sub_comm]
  have hκ0 : ∀ r s, 0 ≤ κ r s := by
    intro r s; simp only [hκ]; split_ifs <;> positivity
  have hK : ∀ r ∈ R, ∀ s ∈ R, ‖kernel M A H (x r - x s)‖ ≤ κ r s := by
    intro r hr s hs
    simp only [hκ]
    split_ifs with h
    · exact norm_kernel_le_triv M A H _
    · exact norm_kernel_le M A H _ (lt_of_lt_of_le hδ (hsep r hr s hs h))
  have step3 : ∑ j ∈ range H, ∑ m ∈ range A, ‖T (M + m - j)‖ ^ 2 ≤
      ∑ r ∈ R, ∑ s ∈ R, ‖b r‖ * ‖b s‖ * κ r s := by
    set Y := ∑ j ∈ range H, ∑ m ∈ range A, ‖T (M + m - j)‖ ^ 2
    calc Y ≤ ‖(Y : ℂ)‖ := by rw [Complex.norm_real]; exact le_abs_self _
      _ = ‖∑ p ∈ R ×ˢ R, b p.1 * (starRingEnd ℂ) (b p.2) * kernel M A H (x p.1 - x p.2)‖ := by
          rw [step2]
      _ ≤ ∑ p ∈ R ×ˢ R, ‖b p.1 * (starRingEnd ℂ) (b p.2) * kernel M A H (x p.1 - x p.2)‖ :=
          norm_sum_le _ _
      _ = ∑ r ∈ R, ∑ s ∈ R, ‖b r‖ * ‖b s‖ * ‖kernel M A H (x r - x s)‖ := by
          rw [Finset.sum_product]; simp
      _ ≤ ∑ r ∈ R, ∑ s ∈ R, ‖b r‖ * ‖b s‖ * κ r s := by
          apply Finset.sum_le_sum; intro r hr; apply Finset.sum_le_sum; intro s hs
          exact mul_le_mul_of_nonneg_left (hK r hr s hs) (by positivity)
  have step4 : ∑ r ∈ R, ∑ s ∈ R, ‖b r‖ * ‖b s‖ * κ r s ≤ (H * A + 1 / δ ^ 2) * B := by
    refine (sum_sym_le R (fun r => ‖b r‖) κ hκsym hκ0).trans ?_
    rw [hB, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r hr
    rw [← Finset.mul_sum, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [← Finset.add_sum_erase _ _ hr]
    have hrr : κ r r = H * A := by simp [hκ]
    have herase : ∑ s ∈ R.erase r, κ r s = (1 / 4) * ∑ s ∈ R.erase r, 1 / dist1 (x r - x s) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s hs => ?_)
      have hne : r ≠ s := Ne.symm (Finset.ne_of_mem_erase hs)
      simp only [hκ, if_neg hne]
      field_simp
    rw [hrr, herase]
    have := sum_inv_sq_dist1_le R x δ hδ hsep r hr
    have h4 : (1 / 4 : ℝ) * (4 / δ ^ 2) = 1 / δ ^ 2 := by field_simp
    nlinarith
  -- step 5: conclude
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH1
  have hfin : (H : ℝ) * A + 1 / δ ^ 2 ≤ H * (N + 2 / δ) := by
    rw [hAcast]
    set d := 1 / δ with hd
    have hd2 : 1 / δ ^ 2 = d ^ 2 := by rw [hd]; field_simp
    have h2d : 2 / δ = 2 * d := by rw [hd]; ring
    rw [hd2, h2d]
    have hdpos : 0 < d := by rw [hd]; positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hHge) (by linarith : (0:ℝ) ≤ d + 1 - H)]
  have : (H : ℝ) * X ≤ H * ((N + 2 / δ) * B) := by
    calc (H : ℝ) * X ≤ (H * A + 1 / δ ^ 2) * B := step1.trans (step3.trans step4)
      _ ≤ (H * (N + 2 / δ)) * B := mul_le_mul_of_nonneg_right hfin hB0
      _ = H * ((N + 2 / δ) * B) := by ring
  exact le_of_mul_le_mul_left this hHpos

/-- **Analytic large sieve** for `δ`-separated points: for `F` inside an interval of `N`
consecutive integers, `∑_r |∑_{n∈F} c_n e(n x_r)|² ≤ (N + 2/δ) ∑_{n∈F} |c_n|²`. -/
theorem large_sieve_points {ι : Type*} [DecidableEq ι] (R : Finset ι) (x : ι → ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hsep : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → δ ≤ dist1 (x r - x s)) (M N : ℕ)
    (F : Finset ℕ) (hF : F ⊆ Ico M (M + N)) (c : ℕ → ℂ) :
    ∑ r ∈ R, ‖∑ n ∈ F, c n * e (n * x r)‖ ^ 2 ≤ (N + 2 / δ) * ∑ n ∈ F, ‖c n‖ ^ 2 := by
  set S : ι → ℂ := fun r => ∑ n ∈ F, c n * e (n * x r) with hS
  show ∑ r ∈ R, ‖S r‖ ^ 2 ≤ (N + 2 / δ) * ∑ n ∈ F, ‖c n‖ ^ 2
  set B := ∑ r ∈ R, ‖S r‖ ^ 2 with hB
  set C := ∑ n ∈ F, ‖c n‖ ^ 2 with hC
  set T : ℕ → ℂ := fun n => ∑ r ∈ R, (starRingEnd ℂ) (S r) * e (n * x r) with hT
  have hBC : (B : ℂ) = ∑ n ∈ F, c n * T n := by
    rw [hB, Complex.ofReal_sum]
    simp_rw [Complex.ofReal_pow, ← Complex.mul_conj']
    simp only [hT, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [hS, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun n _ => by ring)
  have hB0 : 0 ≤ B := by positivity
  have h1 : B ≤ ∑ n ∈ F, ‖c n‖ * ‖T n‖ := by
    calc B = ‖(B : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hB0]
      _ = ‖∑ n ∈ F, c n * T n‖ := by rw [hBC]
      _ ≤ ∑ n ∈ F, ‖c n * T n‖ := norm_sum_le _ _
      _ = ∑ n ∈ F, ‖c n‖ * ‖T n‖ := by simp
  have h2 : B ^ 2 ≤ C * ∑ n ∈ F, ‖T n‖ ^ 2 :=
    (pow_le_pow_left₀ hB0 h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  have h3 : ∑ n ∈ F, ‖T n‖ ^ 2 ≤ (N + 2 / δ) * B := by
    calc ∑ n ∈ F, ‖T n‖ ^ 2 ≤ ∑ n ∈ Ico M (M + N), ‖T n‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hF (by intros; positivity)
      _ = ∑ i ∈ range N, ‖∑ r ∈ R, (starRingEnd ℂ) (S r) * e ((((M : ℤ) + i : ℤ) : ℝ) * x r)‖ ^ 2 := by
          rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          simp only [hT]; push_cast; rfl
      _ ≤ (N + 2 / δ) * ∑ r ∈ R, ‖(starRingEnd ℂ) (S r)‖ ^ 2 :=
          dual_large_sieve R x δ hδ hsep M N _
      _ = (N + 2 / δ) * B := by simp [hB]
  have hK : 0 ≤ (N : ℝ) + 2 / δ := by positivity
  rcases hB0.lt_or_eq with hBpos | hBz
  · have : B * B ≤ (C * (N + 2 / δ)) * B := by
      calc B * B = B ^ 2 := by ring
        _ ≤ C * ((N + 2 / δ) * B) := h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
        _ = (C * (N + 2 / δ)) * B := by ring
    have := le_of_mul_le_mul_right this hBpos
    linarith
  · rw [← hBz]; positivity

/-- Farey fractions `a/q`, `q ≤ Q`, `(a,q) = 1`, are `1/Q²`-separated. -/
lemma farey_sep (Q : ℕ) (q a q' a' : ℕ) (hq : 1 ≤ q) (hqQ : q ≤ Q) (ha : a < q)
    (hc : a.Coprime q) (hq' : 1 ≤ q') (hqQ' : q' ≤ Q) (ha' : a' < q') (hc' : a'.Coprime q')
    (hne : ¬ (q = q' ∧ a = a')) :
    1 / (Q : ℝ) ^ 2 ≤ dist1 ((a : ℝ) / q - (a' : ℝ) / q') := by
  set k := round ((a : ℝ) / q - (a' : ℝ) / q')
  set z : ℤ := a * q' - a' * q - k * q * q' with hz
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqR' : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hval : (a : ℝ) / q - (a' : ℝ) / q' - k = (z : ℝ) / (q * q') := by
    rw [hz]; push_cast; field_simp
  have hz0 : z ≠ 0 := by
    intro h0
    have hqdvd : (q : ℤ) ∣ (a : ℤ) * q' := ⟨a' + k * q', by rw [hz] at h0; linarith⟩
    have hqdvd' : (q' : ℤ) ∣ (a' : ℤ) * q := ⟨a - k * q, by rw [hz] at h0; linarith⟩
    have c1 : IsCoprime (q : ℤ) (a : ℤ) := (Nat.isCoprime_iff_coprime.mpr hc.symm)
    have c2 : IsCoprime (q' : ℤ) (a' : ℤ) := (Nat.isCoprime_iff_coprime.mpr hc'.symm)
    have d1 : (q : ℤ) ∣ q' := c1.dvd_of_dvd_mul_left hqdvd
    have d2 : (q' : ℤ) ∣ q := c2.dvd_of_dvd_mul_left hqdvd'
    have hqq : q = q' := Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp d1)
      (Int.natCast_dvd_natCast.mp d2)
    subst hqq
    have h2 : ((a : ℤ) - a' - k * q) * q = 0 := by rw [hz] at h0; linarith
    have h3 : (a : ℤ) - a' = k * q := by
      have := (mul_eq_zero.mp h2).resolve_right (by exact_mod_cast (by omega : q ≠ 0))
      linarith
    have hk : k = 0 := by
      have hlt1 : (a : ℤ) - a' < q := by omega
      have hlt2 : -(q : ℤ) < (a : ℤ) - a' := by omega
      rw [h3] at hlt1 hlt2
      have hqz : (0 : ℤ) < q := by exact_mod_cast hq
      by_contra hk0
      rcases lt_or_gt_of_ne hk0 with hkn | hkp
      · nlinarith
      · nlinarith
    rw [hk, zero_mul] at h3
    exact hne ⟨rfl, by omega⟩
  have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by
    have := Int.one_le_abs hz0
    exact_mod_cast this
  unfold dist1
  rw [hval, abs_div, abs_of_pos (by positivity : (0 : ℝ) < q * q')]
  have hQ : (q : ℝ) * q' ≤ (Q : ℝ) ^ 2 := by
    have : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
    have : (q' : ℝ) ≤ Q := by exact_mod_cast hqQ'
    nlinarith
  rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
  nlinarith

/-- **Analytic large sieve, Farey form**:
`∑_{q ≤ Q} ∑_{a mod q, (a,q)=1} |∑_{n∈F} c_n e(an/q)|² ≤ (N + 2Q²) ∑ |c_n|²`
for `F` contained in `N` consecutive integers. -/
theorem large_sieve_farey (Q M N : ℕ) (F : Finset ℕ) (hF : F ⊆ Ico M (M + N)) (c : ℕ → ℂ) :
    ∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (fun a => a.Coprime q),
      ‖∑ n ∈ F, c n * e (n * ((a : ℝ) / q))‖ ^ 2 ≤ (N + 2 * (Q : ℝ) ^ 2) * ∑ n ∈ F, ‖c n‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos Q with hQ | hQ
  · subst hQ; simp only [Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.sum_empty]
    positivity
  set R := (Icc 1 Q).sigma (fun q => (range q).filter (fun a => a.Coprime q))
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have := large_sieve_points R (fun p => (p.2 : ℝ) / p.1) (1 / (Q : ℝ) ^ 2) (by positivity)
    (by
      rintro ⟨q, a⟩ hr ⟨q', a'⟩ hs hne
      simp only [R, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hr hs
      apply farey_sep Q q a q' a' hr.1.1 hr.1.2 hr.2.1 hr.2.2 hs.1.1 hs.1.2 hs.2.1 hs.2.2
      rintro ⟨rfl, rfl⟩; exact hne rfl) M N F hF c
  rw [Finset.sum_sigma] at this
  have h2 : 2 / (1 / (Q : ℝ) ^ 2) = 2 * (Q : ℝ) ^ 2 := by field_simp
  rw [h2] at this
  exact this

/-! ### Montgomery's lemma and the arithmetic large sieve -/

/-- Reduced residues `0 ≤ a < q`, `(a,q) = 1`. -/
def U (q : ℕ) : Finset ℕ := (range q).filter (fun a => a.Coprime q)

lemma card_U (q : ℕ) : (U q).card = Nat.totient q := by
  rw [Nat.totient_eq_card_coprime, U]
  congr 1
  apply Finset.filter_congr
  intro a _
  exact Nat.coprime_comm

/-- Orthogonality: `∑_{a<p} e(a(b-b')/p) = p·[b = b']` for `b, b' < p`. -/
lemma sum_e_orth (p b b' : ℕ) (hb : b < p) (hb' : b' < p) :
    ∑ a ∈ range p, e (a * (((b : ℝ) - b') / p)) = if b = b' then (p : ℂ) else 0 := by
  have hp : 0 < p := by omega
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  split_ifs with h
  · subst h; simp [e_zero]
  · set θ : ℝ := ((b : ℝ) - b') / p
    have hpow : e θ ^ p = 1 := by
      rw [← e_nat_mul]
      have : (p : ℝ) * θ = (((b : ℤ) - b' : ℤ) : ℝ) := by
        simp only [θ]; push_cast; field_simp
      rw [this, e_int]
    have hd : 0 < dist1 θ := by
      unfold dist1
      apply abs_pos.mpr
      intro h0
      have : ((b : ℤ) - b' - round θ * p : ℤ) = 0 := by
        have h1 : θ * p = (round θ : ℝ) * p := congrArg (· * (p : ℝ)) (sub_eq_zero.mp h0)
        simp only [θ] at h1
        field_simp at h1
        exact_mod_cast (by linarith : ((b : ℝ) - b' - (round θ : ℝ) * p) = 0)
      have hk : round θ = 0 := by
        by_contra hk0
        rcases lt_or_gt_of_ne hk0 with hkn | hkp
        · have : (round θ) * (p : ℤ) ≤ -p := by nlinarith
          omega
        · have : (p : ℤ) ≤ (round θ) * (p : ℤ) := by nlinarith
          omega
      rw [hk] at this
      omega
    have h4 := four_dist1_le_norm_e_sub_one θ
    have hne : e θ ≠ 1 := by
      intro h1; rw [h1, sub_self, norm_zero] at h4; linarith
    simp_rw [e_nat_mul]
    rw [geom_sum_eq hne, hpow, sub_self, zero_div]

lemma e_mod (n p a : ℕ) (hp : 0 < p) :
    e (n * ((a : ℝ) / p)) = e ((n % p : ℕ) * ((a : ℝ) / p)) := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have : (n : ℝ) * ((a : ℝ) / p) = (n % p : ℕ) * ((a : ℝ) / p) + (((n / p * a : ℕ) : ℤ) : ℝ) := by
    have h := Nat.mod_add_div n p
    have h' : (n : ℝ) = (n % p : ℕ) + p * (n / p : ℕ) := by exact_mod_cast h.symm
    have h2 : ((((n / p * a : ℕ) : ℤ) : ℝ)) = ((n / p : ℕ) : ℝ) * a := by
      rw [Int.cast_natCast, Nat.cast_mul]
    rw [h2, h']; field_simp
  rw [this, e_add_int]

/-- Discrete Parseval for `ℤ/p`. -/
lemma parseval_mod (p : ℕ) (Z : ℕ → ℂ) :
    ∑ a ∈ range p, ‖∑ b ∈ range p, Z b * e (b * ((a : ℝ) / p))‖ ^ 2
      = p * ∑ b ∈ range p, ‖Z b‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', map_sum, map_mul, conj_e, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ b ∈ range p, ∀ b' ∈ range p, ∑ a ∈ range p, Z b * e (b * ((a : ℝ) / p)) *
      ((starRingEnd ℂ) (Z b') * e (-(b' * ((a : ℝ) / p))))
      = Z b * (starRingEnd ℂ) (Z b') * (if b = b' then (p : ℂ) else 0) := by
    intro b hb b' hb'
    rw [← sum_e_orth p b b' (Finset.mem_range.mp hb) (Finset.mem_range.mp hb'), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [show (a : ℝ) * (((b : ℝ) - b') / p) = b * ((a : ℝ) / p) + -(b' * ((a : ℝ) / p)) by ring,
      e_add]
    ring
  refine Finset.sum_congr rfl (fun b hb => ?_)
  rw [Finset.sum_comm, Finset.sum_congr rfl (this b hb)]
  simp [hb]
  ring

/-- **Montgomery's lemma, prime modulus**: if the support of `c` avoids the classes `Ω` mod `p`,
then `ω/(p-ω) |∑ c_n e(nβ)|² ≤ ∑_{(a,p)=1} |∑ c_n e(n(β + a/p))|²`. -/
lemma montgomery_prime (p : ℕ) (hp : p.Prime) (Ω : Finset ℕ) (hΩ : Ω ⊆ range p)
    (F : Finset ℕ) (c : ℕ → ℂ) (hF : ∀ n ∈ F, n % p ∉ Ω) (β : ℝ) :
    (Ω.card : ℝ) / (p - Ω.card) * ‖∑ n ∈ F, c n * e (n * β)‖ ^ 2 ≤
      ∑ a ∈ U p, ‖∑ n ∈ F, c n * e (n * (β + (a : ℝ) / p))‖ ^ 2 := by
  have hp0 : 0 < p := hp.pos
  set d : ℕ → ℂ := fun n => c n * e (n * β) with hd
  set Z : ℕ → ℂ := fun b => ∑ n ∈ F.filter (fun n => n % p = b), d n with hZ
  have hS : ∀ a : ℕ, ∑ n ∈ F, c n * e (n * (β + (a : ℝ) / p)) =
      ∑ b ∈ range p, Z b * e (b * ((a : ℝ) / p)) := by
    intro a
    have : ∀ n : ℕ, c n * e (n * (β + (a : ℝ) / p)) = d n * e ((n % p : ℕ) * ((a : ℝ) / p)) := by
      intro n; rw [hd, ← e_mod n p a hp0, mul_add, e_add]; ring
    simp_rw [this]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun n => n % p) (t := range p)
      (fun n _ => Finset.mem_range.mpr (Nat.mod_lt n hp0))]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [hZ, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [(Finset.mem_filter.mp hn).2]
  have hS0 : ∑ n ∈ F, c n * e (n * β) = ∑ b ∈ range p, Z b := by
    have := hS 0
    simp only [Nat.cast_zero, zero_div, add_zero, mul_zero, e_zero, mul_one] at this
    exact this
  have hZΩ : ∀ b ∈ Ω, Z b = 0 := by
    intro b hb
    rw [hZ]; apply Finset.sum_eq_zero
    intro n hn
    obtain ⟨hnF, hnb⟩ := Finset.mem_filter.mp hn
    exact absurd (hnb ▸ hb) (hF n hnF)
  set W := ∑ b ∈ range p, ‖Z b‖ ^ 2 with hW
  set s0 := ‖∑ n ∈ F, c n * e (n * β)‖ ^ 2 with hs0
  have hωp : Ω.card ≤ p := by simpa using Finset.card_le_card hΩ
  have hcs : s0 ≤ (p - Ω.card) * W := by
    have hsplit : ∑ b ∈ range p, Z b = ∑ b ∈ range p \ Ω, Z b := by
      rw [← Finset.sum_sdiff hΩ, Finset.sum_eq_zero hZΩ, add_zero]
    have hcard : ((range p \ Ω).card : ℝ) = p - Ω.card := by
      rw [Finset.card_sdiff_of_subset hΩ, Finset.card_range, Nat.cast_sub hωp]
    calc s0 = ‖∑ b ∈ range p \ Ω, Z b‖ ^ 2 := by rw [hs0, hS0, hsplit]
      _ ≤ (∑ b ∈ range p \ Ω, ‖Z b‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (range p \ Ω).card * ∑ b ∈ range p \ Ω, ‖Z b‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ (p - Ω.card) * W := by
          rw [hcard]; apply mul_le_mul_of_nonneg_left
          · exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
              (fun _ _ _ => by positivity)
          · rw [← hcard]; positivity
  have hpars : ∑ a ∈ range p, ‖∑ n ∈ F, c n * e (n * (β + (a : ℝ) / p))‖ ^ 2 = p * W := by
    simp_rw [hS]; exact parseval_mod p Z
  have hsplit : ∑ a ∈ range p, ‖∑ n ∈ F, c n * e (n * (β + (a : ℝ) / p))‖ ^ 2 =
      s0 + ∑ a ∈ U p, ‖∑ n ∈ F, c n * e (n * (β + (a : ℝ) / p))‖ ^ 2 := by
    rw [U, ← Finset.sum_filter_add_sum_filter_not (range p) (fun a => a.Coprime p), add_comm]
    congr 1
    have : (range p).filter (fun a => ¬ a.Coprime p) = {0} := by
      ext a; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨ha, hc⟩
        rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, not_not] at hc
        exact Nat.eq_zero_of_dvd_of_lt hc ha
      · rintro rfl; exact ⟨hp0, by rw [Nat.coprime_zero_left]; exact hp.one_lt.ne'⟩
    rw [this, Finset.sum_singleton]; simp [hs0]
  have hω : (Ω.card : ℝ) ≤ p := by exact_mod_cast hωp
  have hW0 : 0 ≤ W := by positivity
  set T := ∑ a ∈ U p, ‖∑ n ∈ F, c n * e (n * (β + (a : ℝ) / p))‖ ^ 2
  have hT : T = p * W - s0 := by linarith
  rcases (sub_nonneg.mpr hω).lt_or_eq with hpos | hzero
  · rw [div_mul_eq_mul_div, div_le_iff₀ hpos, hT]
    have hp0' : (0 : ℝ) ≤ p := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hcs hp0']
  · rw [← hzero, div_zero, zero_mul, hT]
    rw [← hzero, zero_mul] at hcs
    nlinarith

/-- Chinese remainder theorem for reduced fractions mod 1. -/
lemma sum_U_mul (q1 q2 : ℕ) (h1 : 0 < q1) (h2 : 0 < q2) (hc : q1.Coprime q2) (f : ℝ → ℝ)
    (hf : ∀ x (k : ℕ), f (x + k) = f x) :
    ∑ c ∈ U (q1 * q2), f ((c : ℝ) / ((q1 * q2 : ℕ) : ℝ)) =
      ∑ a1 ∈ U q1, ∑ a2 ∈ U q2, f ((a1 : ℝ) / q1 + (a2 : ℝ) / q2) := by
  have hm0 : 0 < q1 * q2 := Nat.mul_pos h1 h2
  set g : ℕ × ℕ → ℕ := fun p => (p.1 * q2 + p.2 * q1) % (q1 * q2) with hg
  have hq1 : (q1 : ℝ) ≠ 0 := by exact_mod_cast h1.ne'
  have hq2 : (q2 : ℝ) ≠ 0 := by exact_mod_cast h2.ne'
  have hval : ∀ a1 a2 : ℕ, f ((a1 : ℝ) / q1 + (a2 : ℝ) / q2) =
      f ((g (a1, a2) : ℝ) / ((q1 * q2 : ℕ) : ℝ)) := by
    intro a1 a2
    have hmod := Nat.mod_add_div (a1 * q2 + a2 * q1) (q1 * q2)
    have hcast : ((a1 * q2 + a2 * q1 : ℕ) : ℝ) = (g (a1, a2) : ℝ) +
        ((q1 * q2 : ℕ) : ℝ) * (((a1 * q2 + a2 * q1) / (q1 * q2) : ℕ) : ℝ) := by
      rw [hg]; exact_mod_cast hmod.symm
    have h3 : (a1 : ℝ) / q1 + (a2 : ℝ) / q2 =
        ((a1 * q2 + a2 * q1 : ℕ) : ℝ) / ((q1 * q2 : ℕ) : ℝ) := by
      push_cast; field_simp
    have h4 : (a1 : ℝ) / q1 + (a2 : ℝ) / q2 = (g (a1, a2) : ℝ) / ((q1 * q2 : ℕ) : ℝ) +
        (((a1 * q2 + a2 * q1) / (q1 * q2) : ℕ) : ℝ) := by
      rw [h3, hcast, add_div, mul_div_cancel_left₀]
      exact_mod_cast hm0.ne'
    rw [h4, hf]
  have hinj : Set.InjOn g ↑(U q1 ×ˢ U q2) := by
    rintro ⟨a1, a2⟩ hp ⟨b1, b2⟩ hq heq
    simp only [Finset.mem_coe, Finset.mem_product, U, Finset.mem_filter,
      Finset.mem_range] at hp hq
    have hmod : (a1 * q2 + a2 * q1) ≡ (b1 * q2 + b2 * q1) [MOD q1 * q2] := heq
    have e1 : a1 * q2 ≡ b1 * q2 [MOD q1] := by
      have := hmod.of_mul_right q2
      unfold Nat.ModEq at this ⊢
      rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at this
    have e2 : a2 * q1 ≡ b2 * q1 [MOD q2] := by
      have := hmod.of_mul_left q1
      unfold Nat.ModEq at this ⊢
      rwa [add_comm (a1 * q2), add_comm (b1 * q2), Nat.add_mul_mod_self_right,
        Nat.add_mul_mod_self_right] at this
    have f1 := Nat.ModEq.cancel_right_of_coprime (by exact hc) e1
    have f2 := Nat.ModEq.cancel_right_of_coprime (by exact hc.symm) e2
    unfold Nat.ModEq at f1 f2
    rw [Nat.mod_eq_of_lt hp.1.1, Nat.mod_eq_of_lt hq.1.1] at f1
    rw [Nat.mod_eq_of_lt hp.2.1, Nat.mod_eq_of_lt hq.2.1] at f2
    rw [f1, f2]
  have hmaps : ∀ p ∈ U q1 ×ˢ U q2, g p ∈ U (q1 * q2) := by
    rintro ⟨a1, a2⟩ hp
    simp only [Finset.mem_product, U, Finset.mem_filter, Finset.mem_range] at hp
    simp only [U, Finset.mem_filter, Finset.mem_range, hg]
    refine ⟨Nat.mod_lt _ hm0, ?_⟩
    have hA : Nat.Coprime (a1 * q2 + a2 * q1) q1 :=
      (Nat.coprime_add_mul_right_left (a1 * q2) q1 a2).mpr (Nat.Coprime.mul_left hp.1.2 hc.symm)
    have hB : Nat.Coprime (a1 * q2 + a2 * q1) q2 := by
      rw [add_comm]
      exact (Nat.coprime_add_mul_right_left (a2 * q1) q2 a1).mpr (Nat.Coprime.mul_left hp.2.2 hc)
    have hcop := Nat.Coprime.mul_right hA hB
    unfold Nat.Coprime at hcop ⊢
    rw [← Nat.gcd_rec, Nat.gcd_comm]; exact hcop
  have himage : (U q1 ×ˢ U q2).image g = U (q1 * q2) := by
    apply Finset.eq_of_subset_of_card_le
    · intro c hc; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc; exact hmaps p hp
    · rw [Finset.card_image_of_injOn hinj, Finset.card_product, card_U, card_U, card_U,
        Nat.totient_mul hc]
  rw [← himage, Finset.sum_image hinj, Finset.sum_product]
  exact Finset.sum_congr rfl (fun a1 _ => Finset.sum_congr rfl (fun a2 _ => (hval a1 a2).symm))

/-- The local sieve factor `h(p) = ω(p)/(p - ω(p))`. -/
noncomputable def hfac (Ω : ℕ → Finset ℕ) (p : ℕ) : ℝ := ((Ω p).card : ℝ) / (p - (Ω p).card)

lemma hfac_nonneg (Ω : ℕ → Finset ℕ) (p : ℕ) (h : Ω p ⊆ range p) : 0 ≤ hfac Ω p := by
  unfold hfac
  have : (Ω p).card ≤ p := by simpa using Finset.card_le_card h
  have : ((Ω p).card : ℝ) ≤ p := by exact_mod_cast this
  apply div_nonneg (by positivity); linarith

/-- **Montgomery's lemma** for squarefree moduli:
`∏_{p | q} h(p) · |∑ c_n e(nβ)|² ≤ ∑_{(a,q)=1} |∑ c_n e(n(β + a/q))|²`. -/
theorem montgomery (Ω : ℕ → Finset ℕ) (F : Finset ℕ) (c : ℕ → ℂ) :
    ∀ q : ℕ, 0 < q → Squarefree q → (∀ p ∈ q.primeFactors, Ω p ⊆ range p) →
    (∀ n ∈ F, ∀ p ∈ q.primeFactors, n % p ∉ Ω p) → ∀ β : ℝ,
    (∏ p ∈ q.primeFactors, hfac Ω p) * ‖∑ n ∈ F, c n * e (n * β)‖ ^ 2 ≤
      ∑ a ∈ U q, ‖∑ n ∈ F, c n * e (n * (β + (a : ℝ) / q))‖ ^ 2 := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
  intro hq0 hsq hΩ hF β
  rcases Nat.lt_or_ge q 2 with hq1 | hq2
  · have : q = 1 := by omega
    subst this
    have hU : U 1 = {0} := by decide
    simp [hU]
  · set p := q.minFac with hpdef
    have hp : p.Prime := Nat.minFac_prime (by omega)
    set q' := q / p with hq'def
    have hpq : p * q' = q := Nat.mul_div_cancel' (Nat.minFac_dvd q)
    have hq'0 : 0 < q' := by
      rcases Nat.eq_zero_or_pos q' with h | h
      · rw [h, mul_zero] at hpq; omega
      · exact h
    have hcop : p.Coprime q' := by
      rw [hp.coprime_iff_not_dvd]
      rintro ⟨t, ht⟩
      have : p * p ∣ q := ⟨t, by rw [← hpq, ht]; ring⟩
      exact hp.one_lt.ne' (Nat.isUnit_iff.mp (hsq p this))
    have hq'lt : q' < q := Nat.div_lt_self hq0 hp.one_lt
    have hsq' : Squarefree q' := hsq.squarefree_of_dvd ⟨p, by rw [← hpq]; ring⟩
    have hpf : q.primeFactors = {p} ∪ q'.primeFactors := by
      rw [← hpq, Nat.Coprime.primeFactors_mul hcop, hp.primeFactors]
    have hdisj : Disjoint {p} q'.primeFactors := by
      rw [← hp.primeFactors]; exact hcop.disjoint_primeFactors
    have hsub : q'.primeFactors ⊆ q.primeFactors := by rw [hpf]; exact Finset.subset_union_right
    have hpmem : p ∈ q.primeFactors := by rw [hpf]; simp
    rw [hpf, Finset.prod_union hdisj, Finset.prod_singleton]
    set f : ℝ → ℝ := fun x => ‖∑ n ∈ F, c n * e (n * (β + x))‖ ^ 2 with hfdef
    have hfper : ∀ x (k : ℕ), f (x + k) = f x := by
      intro x k; simp only [hfdef]; congr 2; refine Finset.sum_congr rfl (fun n _ => ?_)
      rw [show (n : ℝ) * (β + (x + k)) = n * (β + x) + ((n * k : ℕ) : ℤ) by push_cast; ring,
        e_add_int]
    have hcrt := sum_U_mul p q' hp.pos hq'0 hcop f hfper
    rw [hpq] at hcrt
    show _ ≤ ∑ a ∈ U q, f ((a : ℝ) / q)
    rw [hcrt, Finset.sum_comm]
    have hih := ih q' hq'lt hq'0 hsq' (fun p hp => hΩ p (hsub hp))
      (fun n hn p hp => hF n hn p (hsub hp)) β
    have hh0 := hfac_nonneg Ω p (hΩ p hpmem)
    calc hfac Ω p * (∏ x ∈ q'.primeFactors, hfac Ω x) * ‖∑ n ∈ F, c n * e (n * β)‖ ^ 2
        ≤ hfac Ω p * ∑ a ∈ U q', ‖∑ n ∈ F, c n * e (n * (β + (a : ℝ) / q'))‖ ^ 2 := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hih hh0
      _ = ∑ a2 ∈ U q', hfac Ω p * ‖∑ n ∈ F, c n * e (n * (β + (a2 : ℝ) / q'))‖ ^ 2 :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ a2 ∈ U q', ∑ a1 ∈ U p, f ((a1 : ℝ) / p + (a2 : ℝ) / q') := by
          apply Finset.sum_le_sum
          intro a2 _
          have := montgomery_prime p hp (Ω p) (hΩ p hpmem) F c (fun n hn => hF n hn p hpmem)
            (β + (a2 : ℝ) / q')
          refine this.trans (le_of_eq (Finset.sum_congr rfl (fun a1 _ => ?_)))
          simp only [hfdef]
          rw [show β + (a2 : ℝ) / q' + (a1 : ℝ) / p = β + ((a1 : ℝ) / p + (a2 : ℝ) / q') by ring]

/-- **Arithmetic large sieve (Montgomery)**: if `A ⊆ [M, M+N)` avoids the residue classes
`Ω p` mod every prime `p ≤ Q`, then `|A| · L ≤ N + 2Q²` with
`L = ∑_{q ≤ Q squarefree} ∏_{p | q} ω(p)/(p - ω(p))`. -/
theorem arith_large_sieve (Q M N : ℕ) (A : Finset ℕ) (hA : A ⊆ Ico M (M + N))
    (Ω : ℕ → Finset ℕ) (hΩ : ∀ p, p.Prime → p ≤ Q → Ω p ⊆ range p)
    (hAΩ : ∀ n ∈ A, ∀ p, p.Prime → p ≤ Q → n % p ∉ Ω p) :
    (A.card : ℝ) * ∑ q ∈ (Icc 1 Q).filter Squarefree, ∏ p ∈ q.primeFactors, hfac Ω p
      ≤ N + 2 * (Q : ℝ) ^ 2 := by
  have hfarey := large_sieve_farey Q M N A hA (fun _ => 1)
  simp only [one_mul, norm_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hfarey
  have hmont : ∀ q ∈ (Icc 1 Q).filter Squarefree, (∏ p ∈ q.primeFactors, hfac Ω p) *
      (A.card : ℝ) ^ 2 ≤ ∑ a ∈ U q, ‖∑ n ∈ A, e (n * ((a : ℝ) / q))‖ ^ 2 := by
    intro q hq
    obtain ⟨hq1, hsq⟩ := Finset.mem_filter.mp hq
    have hqQ := Finset.mem_Icc.mp hq1
    have hpf : ∀ p ∈ q.primeFactors, p.Prime ∧ p ≤ Q := fun p hp =>
      ⟨Nat.prime_of_mem_primeFactors hp, (Nat.le_of_mem_primeFactors hp).trans hqQ.2⟩
    have := montgomery Ω A (fun _ => 1) q hqQ.1 hsq
      (fun p hp => hΩ p (hpf p hp).1 (hpf p hp).2)
      (fun n hn p hp => hAΩ n hn p (hpf p hp).1 (hpf p hp).2) 0
    simp only [one_mul, mul_zero, e_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one,
      Complex.norm_natCast] at this
    exact this
  set L := ∑ q ∈ (Icc 1 Q).filter Squarefree, ∏ p ∈ q.primeFactors, hfac Ω p
  have hL : L * (A.card : ℝ) ^ 2 ≤ (N + 2 * (Q : ℝ) ^ 2) * A.card := by
    calc L * (A.card : ℝ) ^ 2 = ∑ q ∈ (Icc 1 Q).filter Squarefree,
          (∏ p ∈ q.primeFactors, hfac Ω p) * (A.card : ℝ) ^ 2 := Finset.sum_mul _ _ _
      _ ≤ ∑ q ∈ (Icc 1 Q).filter Squarefree, ∑ a ∈ U q, ‖∑ n ∈ A, e (n * ((a : ℝ) / q))‖ ^ 2 :=
          Finset.sum_le_sum hmont
      _ ≤ ∑ q ∈ Icc 1 Q, ∑ a ∈ U q, ‖∑ n ∈ A, e (n * ((a : ℝ) / q))‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
      _ ≤ (N + 2 * (Q : ℝ) ^ 2) * A.card := hfarey
  rcases Nat.eq_zero_or_pos A.card with h0 | hpos
  · rw [h0]; simp; positivity
  · have hApos : (0 : ℝ) < A.card := by exact_mod_cast hpos
    have : (A.card * L) * A.card ≤ (N + 2 * (Q : ℝ) ^ 2) * A.card := by nlinarith
    exact le_of_mul_le_mul_right this hApos


end OMALargeSieve
end kitLS
end

section
open Finset Filter OMALargeSieve
namespace Five
noncomputable section

def residues (A : Finset ℕ) (r : ℕ) := A.image (fun i : ℕ => (i : ZMod r))

def omitted (A : Finset ℕ) (r : ℕ) := range r \ A.image (· % r)

lemma omitted_lower {A : Finset ℕ} (hA : A.Nonempty) {r w : ℕ} (hr : 0 < r)
    (hw : (residues A r).card + w ≤ r) :
    (w:ℝ) ≤ r*hfac (omitted A) r := by
  let S := A.image (· % r)
  have he : S = (residues A r).image ZMod.val := by simp [S,residues,image_image,Function.comp_def]
  have hc : S.card ≤ (residues A r).card := he ▸ card_image_le
  have hp : 0 < S.card := card_pos.mpr (hA.image _)
  have hsub : S ⊆ range r := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.mod_lt j hr)
  have hcard : (omitted A r).card = r - S.card := by
    rw [omitted,card_sdiff_of_subset hsub,card_range]
  have h1 : (w:ℝ) ≤ (omitted A r).card := by exact_mod_cast (show w ≤ (omitted A r).card by omega)
  have h2 : (0:ℝ) < (r:ℝ) - (omitted A r).card := sub_pos.mpr
    (by exact_mod_cast (show (omitted A r).card < r by omega))
  rw [hfac,← mul_div_assoc,le_div_iff₀ h2,mul_comm (w:ℝ)]
  exact mul_le_mul (sub_le_self _ (by positivity)) h1 (by positivity) (by positivity)

lemma primes_only (A : Finset ℕ) {N q : ℕ} (hA : A ⊆ Icc 1 N) :
    A.card * (∑ p ∈ primes q, hfac (omitted A) p) ≤ (N:ℝ) + 2 * (↑(2*q:ℕ):ℝ)^2 := by
  have h := arith_large_sieve (2*q) 1 N A (fun x hx =>
    mem_Ico.mpr (by have := mem_Icc.mp (hA hx); omega)) (omitted A)
    (fun _ _ _ => sdiff_subset) (fun x hx p _ _ h' => (mem_sdiff.mp h').2 (mem_image_of_mem _ hx))
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) h
  have sub : primes q ⊆ (Icc 1 (2*q)).filter Squarefree := by
    intro p hp
    obtain ⟨h0,hp'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp'.pos,(mem_Ioc.mp h0).2⟩,hp'.prime.squarefree⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ =>
    prod_nonneg fun p _ => hfac_nonneg _ p sdiff_subset))
  apply sum_le_sum
  intro p hp
  rw [(mem_filter.mp hp).2.primeFactors,prod_singleton]

lemma sift {N Q w T : ℕ} {A : Finset ℕ} (hQ : 0 < Q)
    (hg : (thick Q:ℝ)/4 ≤ weight (thick Q)) (ht : Real.log (4*Q:ℕ) ≤ T)
    (hA : A ⊆ Icc 1 N)
    (hw : ∀ p : ℕ, p.Prime → Q < p → p ≤ 4*Q → (residues A p).card + w ≤ p) :
    A.card * w ≤ 8*T*(N + 32*Q^2) := by
  by_cases he : A.Nonempty
  · let q := thick Q
    have hq : Q ≤ q ∧ q ≤ 2*Q := thick_bounds Q
    have hq' : 0 < (q:ℝ) := by exact_mod_cast hQ.trans_le hq.1
    have h1 : weight q * w ≤ (T:ℝ) * (2*q) * ∑ p ∈ primes q, hfac (omitted A) p := by
      rw [weight,sum_mul,mul_sum]
      apply sum_le_sum
      intro p hp
      obtain ⟨u,v⟩ := mem_filter.mp hp
      obtain ⟨u1,u2⟩ := mem_Ioc.mp u
      have u3 : p ≤ 4*Q := by omega
      have hlog := (Real.log_le_log (by exact_mod_cast v.pos : (0:ℝ)<p) (by exact_mod_cast u3)).trans ht
      rw [mul_assoc (T:ℝ)]
      exact mul_le_mul hlog ((omitted_lower he v.pos (hw p v (by omega) u3)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast u2) (hfac_nonneg _ p sdiff_subset)))
        (by positivity) (by positivity)
    have h2 := primes_only A (q:=q) hA
    push_cast at h2
    have h3 : (q:ℝ)/4 * w ≤ _ := (mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg w)).trans h1
    have h4 : 2 * (2*(q:ℝ))^2 ≤ 32*(Q:ℝ)^2 := by
      nlinarith [show (q:ℝ) ≤ 2*Q by exact_mod_cast hq.2,Nat.cast_nonneg (α:=ℝ) q]
    suffices (A.card:ℝ) * w ≤ 8*T*(N + 32*(Q:ℝ)^2) by exact_mod_cast this
    apply le_of_mul_le_mul_left _ hq'
    linarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α:=ℝ) A.card),
      mul_le_mul_of_nonneg_left (h2.trans (add_le_add_right h4 _)) (show (0:ℝ) ≤ T * (q:ℝ) by positivity)]
  · simp [not_nonempty_iff_eq_empty.mp he]
end
end Five
end

section
open Finset Filter
namespace Five
noncomputable section

lemma cancel_square {x d : ℕ} (hd : 0 < d) (hs : IsSquare (x*d^2)) : IsSquare x := by
  obtain ⟨z,h⟩ := hs
  have hh : d^2 ∣ z^2 := by rw [sq z,← h]; exact dvd_mul_left _ _
  obtain ⟨w,rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hh
  exact ⟨w,mul_right_cancel₀ (by positivity : d^2 ≠ 0) (h.trans (by ring))⟩

lemma pair_facts {c b m d n : ℕ} (hb : b < m) (hd : d < n)
    (hs : IsSquare (c.factorial * b.factorial * m.factorial * d.factorial * n.factorial)) :
    IsSquare (c.factorial * (n.descFactorial (n-d) * m.descFactorial (m-b))) := by
  have h1 := Nat.factorial_mul_descFactorial (Nat.sub_le n d)
  have h2 := Nat.factorial_mul_descFactorial (Nat.sub_le m b)
  rw [Nat.sub_sub_self hd.le] at h1
  rw [Nat.sub_sub_self hb.le] at h2
  rw [← h1,← h2] at hs
  apply cancel_square (d:=b.factorial*d.factorial) (by exact Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  convert hs using 1
  ring

lemma square_hit {n m c u v i r : ℕ} (hr : r.Prime) (hu : u ≤ n) (hu' : u < r)
    (hi : i < u) (hx : r ∣ n-i) (hc : c < r)
    (hy : ∀ j < v, ¬ r ∣ m-j)
    (hs : IsSquare (c.factorial*(n.descFactorial u*m.descFactorial v))) : r^2 ∣ n-i := by
  let Y := c.factorial*((∏ k ∈ (range u).erase i, (n-k))*m.descFactorial v)
  have hn : ¬r ∣ Y := by
    rw [show Y = _ from rfl,hr.dvd_mul,hr.dvd_factorial,hr.dvd_mul,Nat.descFactorial_eq_prod_range,
      hr.prime.dvd_finsetProd_iff,hr.prime.dvd_finsetProd_iff]
    rintro (h|⟨k,hk,h⟩|⟨j,hj,h⟩)
    · omega
    · obtain ⟨hne,hk'⟩ := mem_erase.mp hk
      have hku := mem_range.mp hk'
      rcases lt_or_gt_of_ne hne with hk''|hk''
      · have hk1 := Nat.dvd_sub h hx
        rw [show n-k-(n-i) = i-k by omega] at hk1
        exact (not_le_of_gt (by omega : i-k < r)) (Nat.le_of_dvd (by omega) hk1)
      · have hk1 := Nat.dvd_sub hx h
        rw [show n-i-(n-k) = k-i by omega] at hk1
        exact (not_le_of_gt (by omega : k-i < r)) (Nat.le_of_dvd (by omega) hk1)
    · exact hy j (mem_range.mp hj) h
  have hsq : IsSquare ((n-i)*Y) := by
    rw [Nat.descFactorial_eq_prod_range n,← mul_prod_erase _ _ (mem_range.mpr hi)] at hs
    unfold Y
    convert hs using 1
    ring
  by_contra ht
  have h0 : n-i ≠ 0 := by omega
  have he : (n-i).factorization r = 1 := by
    have h1 := (hr.pow_dvd_iff_le_factorization (k:=1) h0).mp (by simpa using hx)
    have h2 := mt (hr.pow_dvd_iff_le_factorization (k:=2) h0).mpr ht
    omega
  exact hn (dvd_rest he (fun he' => hn (he' ▸ dvd_zero _)) hsq)

structure Case (a p t c u v j : ℕ) : Prop where
  ht : 0 < t
  hta : t < a
  hu : 0 < u
  hv : 0 < v
  hj : j < v
  hun : u ≤ a*p
  hvm : v ≤ t*p+j
  hs : IsSquare (c.factorial*((a*p).descFactorial u*(t*p+j).descFactorial v))

lemma extract_case {a p c u v m : ℕ} (ha : 0 < a) (hap : a < p) (hp : p.Prime)
    (hu : 0 < u) (hu' : u < p) (hv : 0 < v) (hm : v ≤ m) (hm' : m < a*p) (hc : c < p)
    (hs : IsSquare (c.factorial*((a*p).descFactorial u*m.descFactorial v))) :
    ∃ t j, Case a p t c u v j ∧ m = t*p+j := by
  have hex : ∃ j < v, p ∣ m-j := by
    by_contra! h
    have h1 := square_hit hp (u:=u) (n:=a*p) (by nlinarith) hu' hu
      (by simp) hc h hs
    rw [Nat.sub_zero,sq] at h1
    exact hap.not_ge (Nat.le_of_dvd ha ((mul_dvd_mul_iff_right hp.pos.ne').mp h1))
  obtain ⟨j,hj,t,ht⟩ := hex
  rw [mul_comm] at ht
  have he : m = t*p+j := by omega
  have ht0 : 0 < t := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at ht; omega
  have ht1 : t < a := by
    by_contra! h
    exact hm'.not_ge ((Nat.mul_le_mul_right p h).trans (by omega))
  subst m
  exact ⟨t,j,⟨ht0,ht1,hu,hv,hj,by nlinarith,hm,hs⟩,rfl⟩

def rest (n u i : ℕ) : ℕ := ∏ k ∈ (range u).erase i, (n-k)

lemma Case.red {a p t c u v j : ℕ} (h : Case a p t c u v j) (hp : 0 < p) :
    IsSquare (c.factorial * a * t * rest (a*p) u 0 * rest (t*p+j) v j) := by
  have hs := h.hs
  rw [Nat.descFactorial_eq_prod_range,Nat.descFactorial_eq_prod_range,
    ← mul_prod_erase _ _ (mem_range.mpr h.hu),← mul_prod_erase _ _ (mem_range.mpr h.hj),
    Nat.add_sub_cancel,Nat.sub_zero] at hs
  apply cancel_square hp
  unfold rest
  convert hs using 1
  ring
end
end Five
end

section
open Finset Polynomial
namespace Five
noncomputable section

variable {r : ℕ} [Fact r.Prime] {a t j i k u v : ℕ} {x : ZMod r}

def hits (a j i : ℕ) (x : ZMod r) := (a:ZMod r)*x+j = i

lemma cast_inj (hi : i < r) (hk : k < r) (h : (i:ZMod r) = k) : i = k := by
  simpa only [ZMod.val_natCast_of_lt hi,ZMod.val_natCast_of_lt hk] using congrArg ZMod.val h

lemma cast_ne (ha : 0 < a) (har : a < r) : (a:ZMod r) ≠ 0 :=
  fun h => har.not_ge (Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff a r).mp h))

lemma hits_unique (hi : i < r) (hk : k < r) (h : hits a j i x) (g : hits a j k x) : i = k :=
  cast_inj hi hk (h.symm.trans g)

lemma hits_nat {p : ℕ} (hi : i ≤ a*p+j) :
    hits a j i (p:ZMod r) ↔ r ∣ a*p+j-i := by
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub hi,Nat.cast_add,Nat.cast_mul,sub_eq_zero]
  rfl

lemma hits_pair (hi : t*i+a*j < r) (hk : a*k < r)
    (h : hits a 0 i x) (g : hits t j k x) : t*i+a*j = a*k := by
  apply cast_inj hi hk
  unfold hits at h g
  push_cast
  rw [← h,← g,Nat.cast_zero]
  ring

lemma no_pair (ha : a.Prime) (ht : 0 < t) (hta : t < a) (hd : ¬ a ∣ i)
    (hi : t*i+a*j < r) (hk : a*k < r) (h : hits a 0 i x) : ¬ hits t j k x := by
  intro g
  have he := hits_pair hi hk h g
  have hdv : a ∣ t*i := by
    have H := Nat.dvd_sub (show a ∣ t*i+a*j by rw [he]; exact dvd_mul_right _ _) (dvd_mul_right a j)
    simpa using H
  exact (ha.dvd_mul.mp hdv).elim (fun h' => hta.not_ge (Nat.le_of_dvd ht h')) hd

def linP (r a j i : ℕ) : (ZMod r)[X] := C (a:ZMod r) * X + C (j:ZMod r) - C (i:ZMod r)
def blockP (r a j u : ℕ) := ∏ i ∈ (range u).erase j, linP r a j i
def poly (r a t c u v j : ℕ) :=
  C ((c.factorial*a*t:ℕ) : ZMod r)*blockP r a 0 u*blockP r t j v

lemma eval_lin : (linP r a j i).eval x = 0 ↔ hits a j i x := by
  simp [linP,sub_eq_zero,hits]

lemma block_nz (h : ∀ i < u, i ≠ j → ¬ hits a j i x) : (blockP r a j u).eval x ≠ 0 := by
  rw [blockP,eval_prod,prod_ne_zero_iff]
  intro i hi he
  exact h i (mem_range.mp (mem_erase.mp hi).2) (mem_erase.mp hi).1 (eval_lin.mp he)

lemma block_zero (hj : j < u) (hu : u < r) : (blockP r a j u).eval 0 ≠ 0 := by
  apply block_nz
  intro i hi hne h
  apply hne
  exact cast_inj (hi.trans hu) (hj.trans hu) (by simpa [hits] using h.symm)

lemma block_root (ha : 0 < a) (har : a < r) (hu : u < r)
    (hi : i < u) (hne : i ≠ j) (h : hits a j i x) :
    (blockP r a j u).eval x = 0 ∧ (derivative (blockP r a j u)).eval x ≠ 0 := by
  let S := (range u).erase j
  have hi' : i ∈ S := mem_erase.mpr ⟨hne,mem_range.mpr hi⟩
  let g := ∏ k ∈ S.erase i, linP r a j k
  have hg : g.eval x ≠ 0 := by
    rw [show g = _ from rfl,eval_prod,prod_ne_zero_iff]
    intro k hk he
    obtain ⟨hki,hk'⟩ := mem_erase.mp hk
    exact hki (hits_unique ((mem_range.mp (mem_erase.mp hk').2).trans hu) (hi.trans hu) (eval_lin.mp he) h)
  have he : blockP r a j u = linP r a j i * g := (mul_prod_erase _ _ hi').symm
  have hd : derivative (linP r a j i) = C (a:ZMod r) := by simp [linP,derivative_mul]
  rw [he,derivative_mul,hd]
  simp [eval_lin.mpr h,hg,cast_ne ha har]

lemma block_degree (r a j u : ℕ) : (blockP r a j u).natDegree ≤ u := by
  apply le_trans (natDegree_prod_le _ _)
  have h (i : ℕ) : (linP r a j i).natDegree ≤ 1 := by
    unfold linP
    apply le_trans (natDegree_sub_le _ _)
    apply max_le _ (by simp)
    exact natDegree_add_le_of_degree_le ((natDegree_C_mul_le (a:ZMod r) X).trans natDegree_X_le) (by simp)
  refine (sum_le_sum (fun i _ => h i)).trans ?_
  simpa using card_le_card (erase_subset j (range u))

lemma eval_block {p : ℕ} (hu : u ≤ a*p+j) :
    (blockP r a j u).eval (p:ZMod r) = (rest (a*p+j) u j : ZMod r) := by
  rw [blockP,eval_prod,rest,Nat.cast_prod]
  apply prod_congr rfl
  intro i hi
  have hi' := mem_range.mp (mem_erase.mp hi).2
  rw [Nat.cast_sub (by omega : i ≤ a*p+j)]
  simp [linP]
end
end Five
end

section
open Finset Polynomial
namespace Five
noncomputable section

variable {a p t c u v j r : ℕ} [Fact r.Prime]

lemma poly_simple (ha : a.Prime) (ht : 0 < t) (hta : t < a) (hj : j < v)
    (hu : 0 < u) (hs : 1 < u ∨ 1 < v) (hc : c < r) (hr : 2*a*(u+v) < r) :
    (poly r a t c u v j).eval 0 ≠ 0 ∧
    ∃ x, (poly r a t c u v j).eval x = 0 ∧ (derivative (poly r a t c u v j)).eval x ≠ 0 := by
  have ha0 := ha.pos
  have ha' : a < r := by nlinarith
  have ht' := hta.trans ha'
  have hu' : u < r := by nlinarith
  have hv' : v < r := by nlinarith
  have hc' : ((c.factorial*a*t:ℕ) : ZMod r) ≠ 0 := by
    have hcf : (c.factorial:ZMod r) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff,(Fact.out : r.Prime).dvd_factorial]
      omega
    push_cast
    exact mul_ne_zero (mul_ne_zero hcf (cast_ne ha0 ha')) (cast_ne ht ht')
  constructor
  · rw [poly,eval_mul,eval_mul,eval_C]
    exact mul_ne_zero (mul_ne_zero hc' (block_zero hu hu')) (block_zero hj hv')
  by_cases h : 1 < u
  · let x := (1:ZMod r)/(a:ZMod r)
    have hx : hits a 0 1 x := by simp [hits,x,cast_ne ha0 ha']
    obtain ⟨hb,hb'⟩ := block_root ha0 ha' hu' h one_ne_zero hx
    have hd : (blockP r t j v).eval x ≠ 0 := by
      apply block_nz
      intro k hk _
      exact no_pair ha ht hta (by simpa using ha.ne_one)
        (by nlinarith) (by nlinarith) hx
    refine ⟨x,?_,?_⟩
    · simp [poly,hb]
    · simp [poly,derivative_mul,hb,hb',hc',hd,-Nat.cast_mul]
  · have hv : 1 < v := hs.resolve_left h
    obtain ⟨i,hi,hi'⟩ : ∃ i < v, i ≠ j := by
      by_cases hj0 : j = 0
      · exact ⟨1,hv,by omega⟩
      · exact ⟨0,by omega,Ne.symm hj0⟩
    let x := ((i:ZMod r)-j)/t
    have hx : hits t j i x := by rw [hits,show x = _ from rfl,mul_div_cancel₀ _ (cast_ne ht ht'),sub_add_cancel]
    obtain ⟨hb,hb'⟩ := block_root ht ht' hv' hi hi' hx
    have hd : (blockP r a 0 u).eval x ≠ 0 := block_nz (by intros; omega)
    refine ⟨x,?_,?_⟩
    · simp [poly,hb]
    · simp [poly,derivative_mul,hb,hb',hc',hd,-Nat.cast_mul]

lemma poly_sparse (ha : a.Prime) (ht : 0 < t) (hta : t < a) (hj : j < v)
    (hu : 0 < u) (hs : 1 < u ∨ 1 < v) (hc : c < r) (hr : 2*a*(u+v) < r)
    (hr' : 1000*(u+v)^2 < r) (A : Finset ℕ) (hA : ∀ p ∈ A, 0 < p ∧ Case a p t c u v j) :
    10*(residues A r).card ≤ 9*r := by
  have h := poly_simple ha ht hta hj hu hs hc hr
  have hd : (poly r a t c u v j).natDegree ≤ u+v :=
    (natDegree_mul_le).trans (Nat.add_le_add
      ((natDegree_C_mul_le _ _).trans (block_degree _ _ _ _)) (block_degree _ _ _ _))
  apply sparse _ h.1 h.2 ((Nat.mul_le_mul_left 1000 (Nat.pow_le_pow_left hd 2)).trans_lt hr')
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨hp',hcase⟩ := hA p hp
  rw [poly,eval_mul,eval_mul,eval_C,eval_block (by simpa using hcase.hun : u ≤ a*p+0),
    eval_block hcase.hvm,Nat.add_zero]
  simpa using
    (hcase.red hp').map (Nat.castRingHom (ZMod r))

lemma no_tiny : ∀ᶠ a : ℕ in Filter.atTop, ∀ {p t c j : ℕ}, a.Prime → 0 < p →
    ¬ Case a p t c 1 1 j := by
  obtain ⟨C,hC⟩ := Filter.eventually_atTop.mp kernel_large
  filter_upwards [Filter.eventually_ge_atTop C,mass_small 2 (show (0:ℝ)<1 by norm_num),
    mass_top.eventually (Filter.eventually_ge_atTop 41)] with a h m l
  intro p t c j ha hp hcase
  have hj : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hcase.hj)
  have he := hcase.red hp
  simp [rest,hj] at he
  rw [mul_assoc] at he
  have ht := hcase.ht
  have hta := hcase.hta
  have hac : a ≤ c := by
    rw [mul_comm,mul_assoc] at he
    have hd := dvd_rest ha.factorization_self (Nat.mul_pos ht (Nat.factorial_pos c)).ne' he
    exact ha.dvd_factorial.mp ((ha.dvd_mul.mp hd).resolve_left (fun g => hta.not_ge (Nat.le_of_dvd ht g)))
  have ha0 := ha.pos
  have H := hC c (h.trans hac) (a*t) (Nat.mul_pos ha0 ht) he
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at H
  rw [Real.rpow_one] at m
  have hl : Real.log a ≤ mass a := by
    unfold mass
    linarith [Real.log_le_log (by positivity : 0 < (a:ℝ))
      (show (a:ℝ) ≤ (↑(2*a:ℕ):ℝ) by exact_mod_cast (by omega : a ≤ 2*a))]
  nlinarith [Real.log_le_log (by positivity : (0:ℝ)<t) (Nat.cast_le.mpr hta.le),
    show (a:ℝ) ≤ c by exact_mod_cast hac]
end
end Five
end

section
open Finset Filter
namespace Five
noncomputable section

structure Scale (T X : ℕ) : Prop where
  big : 1000000 ≤ T
  low : T^2000 ≤ X
  high : X ≤ T^2001
  log : 100 * Real.log (4*X:ℕ) ≤ T
  supply : ∀ Q ≥ T, (thick Q:ℝ)/4 ≤ weight (thick Q)

variable {T X Q w a t c u v j : ℕ}

lemma Scale.pos (s : Scale T X) : 0 < T := by have := s.big; omega

lemma tp (h : 0 < T) {i j : ℕ} (hij : i ≤ j) : T^i ≤ T^j :=
  Nat.pow_le_pow_right h hij

lemma Scale.sift (s : Scale T X) {A : Finset ℕ} (hA : A ⊆ Icc 1 X)
    (hl : T ≤ Q) (hh : Q ≤ X)
    (hw : ∀ r : ℕ, r.Prime → Q < r → r ≤ 4*Q → (residues A r).card + w ≤ r) :
    A.card*w ≤ 8*T*(X+32*Q^2) := by
  refine Five.sift (s.pos.trans_le hl) (s.supply Q hl) ?_ hA hw
  have hp := s.pos.trans_le hl
  have H := Real.log_le_log (by positivity : 0 < (↑(4*Q:ℕ):ℝ))
    (show (↑(4*Q:ℕ):ℝ) ≤ (↑(4*X:ℕ):ℝ) by exact_mod_cast Nat.mul_le_mul_left 4 hh)
  linarith [s.log,Nat.cast_nonneg (α:=ℝ) T]

lemma short_count (s : Scale T X) (ha : a.Prime) (ha' : a ≤ T) (ht : 0 < t) (hta : t < a)
    (hu : 0 < u) (hj : j < v) (hs : 1 < u ∨ 1 < v) (hc : c ≤ T^22)
    (hu' : u ≤ T^20) (hv' : v ≤ T^20)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 X) (h : ∀ p ∈ A, Case a p t c u v j) :
    A.card*T^160 ≤ X := by
  have hT := s.pos
  have hb := s.big
  let Q := T^250
  have hl : T ≤ Q := by simpa [Q] using tp hT (by decide : 1 ≤ 250)
  have hh : Q ≤ X := (tp hT (by decide : 250 ≤ 2000)).trans s.low
  have hsq : Q^2 ≤ X := by
    unfold Q
    rw [← pow_mul]
    exact (tp hT (by decide : 250*2 ≤ 2000)).trans s.low
  have huv : u+v ≤ 2*T^20 := by omega
  have h1 : 2*a*(u+v) ≤ Q := by
    calc
      _ ≤ 2*T*(2*T^20) := by gcongr
      _ = 4*T^21 := by ring
      _ ≤ T*T^21 := Nat.mul_le_mul_right _ (by omega)
      _ = T^22 := by ring
      _ ≤ Q := tp hT (by decide : 22 ≤ 250)
  have h2 : 1000*(u+v)^2 ≤ Q := by
    calc
      _ ≤ 1000*(2*T^20)^2 := by gcongr
      _ = 4000*T^40 := by ring
      _ ≤ T*T^40 := Nat.mul_le_mul_right _ (by omega)
      _ = T^41 := by ring
      _ ≤ Q := tp hT (by decide : 41 ≤ 250)
  have H := s.sift (w:=T^249) hA hl hh (by
    intro r hr hr' _
    let : Fact r.Prime := ⟨hr⟩
    have hc' := (hc.trans (tp hT (by decide : 22 ≤ 250))).trans_lt hr'
    have hw := poly_sparse ha ht hta hj hu hs hc' (h1.trans_lt hr') (h2.trans_lt hr')
      A (fun p hp => ⟨(mem_Icc.mp (hA hp)).1,h p hp⟩)
    have hm : 10*T^249 ≤ Q := by
      unfold Q
      rw [pow_succ' T 249]
      exact Nat.mul_le_mul_right _ (by omega)
    omega)
  apply le_of_mul_le_mul_left _ (show 0 < 264*T by positivity)
  calc
    _ ≤ A.card * T^249 := by
      rw [mul_left_comm,← mul_assoc]
      have h3 : 264*T*T^160 ≤ T^249 := by
        calc
          _ ≤ T*T*T^160 := by gcongr; omega
          _ = T^162 := by ring
          _ ≤ _ := tp hT (by decide)
      nlinarith
    _ ≤ _ := H
    _ ≤ 264*T*X := by nlinarith [Nat.mul_le_mul_left T hsq]
end
end Five
end

section
open Finset
namespace Five
noncomputable section

variable {X H Q T a t p c u v j r i : ℕ}

def trouble (X Q H a : ℕ) :=
  ((Icc 1 (4*Q)) ×ˢ (Icc 1 (X/Q^2)) ×ˢ (Icc 0 (4*H))).image
    (fun z => (z.1^2 * z.2.1 + z.2.2 - 2*H)/a)

lemma trouble_count (ha : 0 < H) (_hQ : 0 < Q) (a X : ℕ) :
    (trouble X Q H a).card * Q ≤ 20 * H * X := by
  apply le_trans (Nat.mul_le_mul_right Q card_image_le)
  simp only [card_product,Nat.card_Icc,Nat.add_sub_cancel,Nat.sub_zero]
  calc
    _ ≤ 4*Q*((X/Q^2)*(5*H))*Q := by gcongr; omega
    _ = 20*H*((X/Q^2)*Q^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

lemma in_trouble (ha : 0 < a) (hq : 0 < Q) (hr : Q < r) (hr' : r ≤ 4*Q)
    (hj : j ≤ 2*H) (hi : i ≤ 2*H)
    (hp : i < a*p+j) (hx : a*p+j ≤ X)
    (h : r^2 ∣ a*p+j-i) : p ∈ trouble X Q H a := by
  obtain ⟨l,hl⟩ := h
  have hp' : 0 < l := Nat.pos_of_ne_zero (by intro h0; rw [h0,mul_zero] at hl; omega)
  have hl' : l ≤ X/Q^2 := by
    rw [Nat.le_div_iff_mul_le (by positivity),mul_comm]
    exact (Nat.mul_le_mul_right l (Nat.pow_le_pow_left hr.le 2)).trans (by omega)
  refine mem_image.mpr ⟨(r,l,2*H+i-j),mem_product.mpr ⟨mem_Icc.mpr ⟨by omega,hr'⟩,
    mem_product.mpr ⟨mem_Icc.mpr ⟨hp',hl'⟩,mem_Icc.mpr ⟨by omega,show 2*H+i-j ≤ 4*H by omega⟩⟩⟩,?_⟩
  change (r^2*l + (2*H+i-j) - 2*H)/a = p
  rw [show r^2*l + (2*H+i-j) - 2*H = a*p by omega,Nat.mul_div_cancel_left p ha]

structure Window (X Q H a t p c u v j : ℕ) : Prop extends Case a p t c u v j where
  top : a*p ≤ X
  lower : t*p+j ≤ X
  small : c < Q
  lo : H ≤ max u v
  hi : max u v ≤ 2*H
  clean : p ∉ trouble X Q H a ∪ trouble X Q H t

lemma Window.top_miss [Fact r.Prime] (h : Window X Q H a t p c u v j)
    (ha : a.Prime) (hb : 4*a*H < Q) (hr : r.Prime) (hrl : Q < r) (hrh : r ≤ 4*Q)
    (hi : i < u) (hd : ¬ a ∣ i) : ¬ hits a 0 i (p:ZMod r) := by
  have hta := h.hta
  have hh := h.hi
  have hj := h.hj
  have ha0 := ha.pos
  have h0 := h.hun
  have hu : u ≤ 2*H := by omega
  have hv : v ≤ 2*H := by omega
  intro hit
  have h1 : t*i+a*j < r := by
    have := Nat.mul_le_mul hta.le (hi.le.trans hu)
    have := Nat.mul_le_mul_left a (hj.le.trans hv)
    nlinarith
  have h2 (k : ℕ) (hk : k < v) : ¬ r ∣ t*p+j-k := by
    rw [← hits_nat (hk.le.trans h.hvm)]
    exact no_pair ha h.ht h.hta hd h1 (by nlinarith [Nat.mul_le_mul_left a (hk.le.trans hv)]) hit
  have hx : r ∣ a*p-i := by simpa using (hits_nat (by omega : i ≤ a*p+0)).mp hit
  have hs := square_hit hr h.hun (by nlinarith : u < r) hi hx (h.small.trans hrl) h2 h.hs
  apply h.clean
  exact mem_union_left _ (in_trouble (j:=0) ha0 (by omega) hrl hrh (by omega) (by omega)
    (by omega : i < a*p+0) (by simpa using h.top) (by simpa using hs))
end
end Five
end

section
open Finset
namespace Five
noncomputable section

variable {X H Q T a t p c u v j r i k w : ℕ} [Fact r.Prime]

lemma Window.low_miss (h : Window X Q H a t p c u v j)
    (hb : 4*a*H < Q) (hr : r.Prime) (hrl : Q < r) (hrh : r ≤ 4*Q)
    (hk : k < v) (hd : k < j ∨ j+u ≤ k) : ¬ hits t j k (p:ZMod r) := by
  have ht := h.ht
  have hta := h.hta
  have hh := h.hi
  have hj := h.hj
  have hu : u ≤ 2*H := by omega
  have hv : v ≤ 2*H := by omega
  intro hit
  have h2 (i : ℕ) (hi : i < u) : ¬ r ∣ a*p-i := by
    intro g
    have hu' := h.hun
    have g' := (hits_nat (by omega : i ≤ a*p+0)).mpr (by simpa using g : r ∣ a*p+0-i)
    have h1 : t*i+a*j < r := by
      nlinarith [Nat.mul_le_mul hta.le (hi.le.trans hu),Nat.mul_le_mul_left a (hj.le.trans hv)]
    have he := hits_pair h1 (by nlinarith [Nat.mul_le_mul_left a (hk.le.trans hv)]) g' hit
    rcases hd with hd|hd
    · nlinarith
    · nlinarith [Nat.mul_le_mul_left a hd,Nat.mul_le_mul hta.le hi.le]
  have hx := (hits_nat (hk.le.trans h.hvm)).mp hit
  have hs := square_hit hr h.hvm (by nlinarith : v < r) hk hx (h.small.trans hrl) h2
    (by rw [mul_comm (Nat.descFactorial (t*p+j) v)]; exact h.hs :
      IsSquare (c.factorial*((t*p+j).descFactorial v*(a*p).descFactorial u)))
  apply h.clean
  exact mem_union_right _ (in_trouble ht (by omega) hrl hrh (by omega) (by omega)
    (hk.trans_le h.hvm) h.lower hs)

lemma avoid (A : Finset ℕ) (z : ZMod r) (hz : z ≠ 0) (f : ℕ → ℕ)
    (hf : Function.Injective f) (hr : ∀ i < w, f i < r)
    (h : ∀ p ∈ A, ∀ i < w, z*(p:ZMod r) ≠ f i) :
    (residues A r).card + w ≤ r := by
  let S := (residues A r).image (fun x => z*x)
  let B := (range w).image (fun i : ℕ => (f i:ZMod r))
  have hs : S.card = (residues A r).card :=
    card_image_of_injective _ (fun _ _ h' => mul_left_cancel₀ hz h')
  have hb : B.card = w := by
    rw [show B = _ from rfl,card_image_of_injOn,card_range]
    exact fun i hi k hk he => hf (cast_inj (hr i (mem_range.mp hi)) (hr k (mem_range.mp hk)) he)
  have hd : Disjoint S B := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy'
    obtain ⟨i,hi,he⟩ := mem_image.mp hy
    exact h p hp i (mem_range.mp hi) he.symm
  have hu := card_le_univ (S ∪ B)
  rwa [card_union_of_disjoint hd,hs,hb,ZMod.card] at hu

def shape (b : Fin 3) (H u j : ℕ) : Prop :=
  if 8*u ≥ H then b = 0 else if 2*j < H then b = 1 else b = 2

lemma missing (A : Finset ℕ) (b : Fin 3) (ha : a.Prime) (ht : 0 < t) (hta : t < a)
    (ha' : a ≤ T) (hH : 32 ≤ H) (hw : 32*T*w ≤ H)
    (hb : 4*a*H < Q) (hr : r.Prime) (hrl : Q < r) (hrh : r ≤ 4*Q)
    (h : ∀ p ∈ A, ∃ c u v j, Window X Q H a t p c u v j ∧ shape b H u j) :
    (residues A r).card + w ≤ r := by
  have ha0 := ha.pos
  have ha1 := ha.one_lt
  have hw' : 32*w ≤ H := by nlinarith
  have har : a < r := by nlinarith
  have hhr : H < r := by nlinarith
  by_cases h0 : b = 0
  · have hi (i : ℕ) (hi : i < w) : 8*(a*i+1) < H := by
      nlinarith [Nat.mul_le_mul ha' (show i+1 ≤ w by omega)]
    apply avoid A (a:ZMod r) (cast_ne ha0 har) (fun i => a*i+1)
      (fun i k e => mul_left_cancel₀ ha0.ne' (Nat.add_right_cancel e))
      (fun i h' => by have := hi i h'; omega)
    intro p hp i hi' he
    obtain ⟨c,u,v,j,hwin,hshape⟩ := h p hp
    have hl : 8*u ≥ H := by unfold shape at hshape; split_ifs at hshape <;> grind
    have nd : ¬ a ∣ a*i+1 := by
      intro hd
      have hh := Nat.dvd_sub hd (dvd_mul_right a i)
      simp [ha.ne_one] at hh
    exact hwin.top_miss ha hb hr hrl hrh (by have := hi i hi'; omega : a*i+1 < u) nd
      (by simpa [hits] using he)
  let f := fun i : ℕ => H/4+i
  have hf : Function.Injective f := fun _ _ e => Nat.add_left_cancel e
  have fl (i : ℕ) (hi : i < w) : H < 8*f i ∧ 2*f i < H := by unfold f; omega
  let z : ZMod r := if b = 1 then t else -(t:ZMod r)
  have hz : z ≠ 0 := by unfold z; split <;> simp [cast_ne ht (hta.trans har)]
  apply avoid A z hz f hf (fun i h' => by have := fl i h'; omega)
  intro p hp i hi he
  obtain ⟨c,u,v,j,hwin,hshape⟩ := h p hp
  have hl := hwin.lo
  have hj := hwin.hj
  obtain ⟨h1,h2⟩ := fl i hi
  unfold shape at hshape
  split_ifs at hshape
  · contradiction
  · apply hwin.low_miss hb hr hrl hrh (by omega : j+f i < v) (by omega)
    simp only [z,if_pos hshape] at he
    rw [hits,he,Nat.cast_add j (f i),add_comm]
  · apply hwin.low_miss hb hr hrl hrh (by omega : j-f i < v) (by omega)
    simp only [z,if_neg (show b ≠ 1 by grind),neg_mul] at he
    rw [hits,Nat.cast_sub (by omega : f i ≤ j),← he]
    ring
end
end Five
end

section
open Finset
namespace Five
noncomputable section

variable {X H Q T a t p c u v j r i k w : ℕ}

lemma medium_size (s : Scale T X) (hw : T^18 ≤ w) (hh : w ≤ T^1910)
    (hQ : Q = T^16*w) {N : ℕ} (h : N*w ≤ 8*T*(X+32*Q^2)) : N*T^10 ≤ X := by
  have hb := s.big
  have ht := s.pos
  have hw' : 0 < w := (by positivity : 0 < T^18).trans_le hw
  have h1 : 16*T^11 ≤ w := by
    calc
      _ ≤ T*T^11 := by gcongr; omega
      _ = T^12 := by ring
      _ ≤ _ := (tp ht (by decide : 12 ≤ 18)).trans hw
  have h2 : 512*T^43*w ≤ X := by
    calc
      _ ≤ T*T^43*T^1910 := by gcongr; omega
      _ = T^1954 := by ring
      _ ≤ _ := (tp ht (by decide : 1954 ≤ 2000)).trans s.low
  apply le_of_mul_le_mul_right _ (show 0 < 2*w by positivity)
  calc
    _ = (N*w)*(2*T^10) := by ring
    _ ≤ (8*T*(X+32*Q^2))*(2*T^10) := Nat.mul_le_mul_right _ h
    _ = (16*T^11)*X + (512*T^43*w)*w := by rw [hQ]; ring
    _ ≤ w*X + X*w := Nat.add_le_add (Nat.mul_le_mul_right _ h1) (Nat.mul_le_mul_right _ h2)
    _ = _ := by ring

lemma medium_count (s : Scale T X) (ha : a.Prime) (ha' : a ≤ T) (ht : 0 < t) (hta : t < a)
    (hw : T^18 ≤ w) (hh : w ≤ T^1910) (hH : H = T^2*w) (b : Fin 3)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 X)
    (h : ∀ p ∈ A, ∃ c u v j, Case a p t c u v j ∧ a*p ≤ X ∧ t*p+j ≤ X ∧
      c ≤ T^2*H ∧ H ≤ max u v ∧ max u v ≤ 2*H ∧ shape b H u j) :
    A.card*T^10 ≤ 3*X := by
  let Q := T^16*w
  have hT := s.pos
  have hb := s.big
  have hw' : 0 < w := (by positivity : 0 < T^18).trans_le hw
  have hH' : 0 < H := by rw [hH]; positivity
  have h1 : 32*T*w ≤ H := by
    rw [hH,sq]
    gcongr; omega
  have h2 : T^2*H < Q := by
    rw [hH,show T^2*(T^2*w) = T^4*w by ring]
    exact Nat.mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by omega : 1 < T) (by decide : 4 < 16)) hw'
  have h3 : 4*a*H < Q := lt_of_le_of_lt (by rw [sq]; gcongr; omega : 4*a*H ≤ T^2*H) h2
  have h4 : 32 ≤ H := by nlinarith
  have h5 : T ≤ Q := by nlinarith
  have h6 : Q ≤ X := by
    calc
      _ ≤ T^16*T^1910 := Nat.mul_le_mul_left _ hh
      _ = T^1926 := by ring
      _ ≤ _ := (tp hT (by decide : 1926 ≤ 2000)).trans s.low
  let B := trouble X Q H a ∪ trouble X Q H t
  have good : (A \ B).card*T^10 ≤ X := by
    apply medium_size s hw hh (show Q = T^16*w from rfl)
    apply s.sift (sdiff_subset.trans hA) h5 h6
    intro r hr hr' hr''
    let : Fact r.Prime := ⟨hr⟩
    apply missing _ b ha ht hta ha' h4 h1 h3 hr hr' hr''
    intro p hp
    obtain ⟨hp',hn⟩ := mem_sdiff.mp hp
    obtain ⟨c,u,v,j,hc,hn',hm,hc',hl,hu,hs⟩ := h p hp'
    exact ⟨c,u,v,j,⟨hc,hn',hm,hc'.trans_lt h2,hl,hu,hn⟩,hs⟩
  have bad (d : ℕ) : (trouble X Q H d).card*T^10 ≤ X := by
    apply le_of_mul_le_mul_right _ (show 0 < 20*H by positivity)
    calc
      _ = (trouble X Q H d).card*(20*T^12*w) := by rw [hH]; ring
      _ ≤ (trouble X Q H d).card*Q := by
        apply Nat.mul_le_mul_left
        unfold Q
        apply Nat.mul_le_mul_right
        exact (Nat.mul_le_mul_right _ (by omega : 20 ≤ T)).trans
          (by rw [← pow_succ']; exact tp hT (by decide))
      _ ≤ 20*H*X := trouble_count hH' (hT.trans_le h5) d X
      _ = _ := by ring
  have ha0 : A.card ≤ (A \ B).card + ((trouble X Q H a).card + (trouble X Q H t).card) :=
    (card_le_card (show A ⊆ A \ B ∪ B from fun p hp => by simp; tauto)).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  have hs := Nat.mul_le_mul_right (T^10) ha0
  rw [add_mul,add_mul] at hs
  have := bad a
  have := bad t
  omega
end
end Five
end

section
open Finset Filter
namespace Five
noncomputable section

lemma cover {ι : Type} (s : Finset ι) (A : Finset ℕ) {X W M : ℕ} (f : ι → ℕ → ℕ)
    (P : ι → ℕ → Prop) (h : ∀ n ∈ A, ∃ i ∈ s, ∃ p ∈ Icc 1 X, n = f i p ∧ P i p)
    (hb : ∀ i ∈ s, ∀ B : Finset ℕ, B ⊆ Icc 1 X → (∀ p ∈ B, P i p) → B.card*W ≤ M) :
    A.card*W ≤ s.card*M := by
  classical
  let B i := (Icc 1 X).filter (P i)
  have he : A ⊆ s.biUnion (fun i => (B i).image (f i)) := by
    intro n hn
    obtain ⟨i,hi,p,hp,h',h''⟩ := h n hn
    exact mem_biUnion.mpr ⟨i,hi,mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,h''⟩,h'.symm⟩⟩
  apply le_trans (Nat.mul_le_mul_right _ ((card_le_card he).trans card_biUnion_le))
  rw [sum_mul]
  simpa using sum_le_sum (s:=s) (fun i hi =>
    (Nat.mul_le_mul_right W (card_image_le (s:=B i) (f:=f i))).trans
      (hb i hi (B i) (filter_subset _ _) (fun _ hp => (mem_filter.mp hp).2)))

variable {T X L : ℕ}

lemma grid (ht : 1 < T) (hl : T^20 ≤ L) (hh : L ≤ T^1910) :
    ∃ k < 1911, ∃ d < T, let w := T^k*d; T^18 ≤ w ∧ w ≤ T^1910 ∧ T^2*w ≤ L ∧ L ≤ 2*(T^2*w) := by
  have ht0 : 0 < T := by omega
  have hl0 := (by positivity : 0 < T^20).trans_le hl
  let k := Nat.log T L
  have hk : 20 ≤ k := (Nat.le_log_iff_pow_le ht hl0.ne').2 hl
  have hk' : k ≤ 1910 := (Nat.log_mono_right (b:=T) hh).trans_eq (Nat.log_pow ht _)
  let d := L/T^k
  have hd : 0 < d := (Nat.le_div_iff_mul_le (by positivity : 0 < T^k)).mpr
    (by simpa [k] using Nat.pow_log_le_self T hl0.ne')
  have hd' : d < T := (Nat.div_lt_iff_lt_mul (by positivity : 0 < T^k)).mpr
    (by rw [← pow_succ']; exact Nat.lt_pow_succ_log_self ht L)
  let w := T^(k-2)*d
  have he : T^2*w = T^k*d := by
    unfold w
    rw [← mul_assoc,← pow_add,show 2+(k-2) = k by omega]
  have h1 : T^2*w ≤ L := he.le.trans (Nat.mul_div_le L _)
  refine ⟨k-2,by omega,d,hd',?_,?_,h1,?_⟩
  · exact (tp ht0 (by omega : 18 ≤ k-2)).trans (Nat.le_mul_of_pos_right _ hd)
  · exact (Nat.le_mul_of_pos_left w (by positivity : 0 < T^2)).trans (h1.trans hh)
  · change L ≤ 2*(T^2*w)
    rw [he]
    have hu := Nat.lt_mul_div_succ L (by positivity : 0 < T^k)
    change L < T^k*(d+1) at hu
    nlinarith [Nat.mul_le_mul_left (T^k) (show 1 ≤ d from hd)]

def shortSet (T : ℕ) := Icc 1 T ×ˢ Icc 1 T ×ˢ range (T^22+1) ×ˢ range (T^22+1) ×ˢ
  range (T^22+1) ×ˢ range (T^22+1)

def smallCase {T : ℕ} (i : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (p : ℕ) :=
  let (a,t,c,u,v,j) := i
  a.Prime ∧ (1 < u ∨ 1 < v) ∧ u ≤ T^20 ∧ v ≤ T^20 ∧ Case a p t c u v j

lemma small_all (s : Scale T X) (A : Finset ℕ)
    (h : ∀ n ∈ A, ∃ a t c u v j p : ℕ, n = a*p ∧ p ∈ Icc 1 X ∧ a.Prime ∧ a ≤ T ∧
      (1 < u ∨ 1 < v) ∧ c ≤ T^22 ∧ u ≤ T^20 ∧ v ≤ T^20 ∧ Case a p t c u v j) :
    A.card*T^4 ≤ X := by
  have ht := s.pos
  have hb := s.big
  have H := cover (shortSet T) A (W:=T^160) (X:=X) (M:=X) (fun i p => i.1*p)
    (smallCase (T:=T)) (by
      intro n hn
      obtain ⟨a,t,c,u,v,j,p,hn',hp,ha,ha',h',hc,hu,hv,hcase⟩ := h n hn
      refine ⟨(a,t,c,u,v,j),?_,p,hp,hn',ha,h',hu,hv,hcase⟩
      simp only [shortSet,mem_product,mem_Icc,mem_range]
      have := hcase.ht
      have := hcase.hta
      have := hcase.hj
      have := tp ht (by decide : 20 ≤ 22)
      omega) (by
      rintro ⟨a,t,c,u,v,j⟩ hi B hB hs
      simp only [shortSet,mem_product,mem_Icc,mem_range] at hi
      rcases B.eq_empty_or_nonempty with h0|⟨p,hp⟩
      · simp [h0]
      obtain ⟨ha,h',hu,hv,hcase⟩ := hs p hp
      exact short_count s ha hi.1.2 hcase.ht hcase.hta hcase.hu hcase.hj h' (by omega) hu hv B hB
        (fun p hp => (hs p hp).2.2.2.2))
  have hs : (shortSet T).card ≤ T^156 := by
    simp only [shortSet,card_product,card_range,Nat.card_Icc,Nat.add_sub_cancel]
    have he : T^22+1 ≤ T^23 := by
      rw [pow_succ]
      nlinarith [show 0 < T^22 by positivity]
    apply le_trans (b:=T*(T*(T^23*(T^23*(T^23*T^23))))) (by gcongr)
    calc
      _ = T^94 := by ring
      _ ≤ _ := tp ht (by decide)
  apply le_of_mul_le_mul_right _ (show 0 < T^156 by positivity)
  rw [mul_assoc,← pow_add,mul_comm X]
  exact H.trans (Nat.mul_le_mul_right _ hs)
end
end Five
end

section
open Finset Filter
namespace Five
noncomputable section

def medSet (T : ℕ) := Icc 1 T ×ˢ Icc 1 T ×ˢ range 1911 ×ˢ range T ×ˢ (univ : Finset (Fin 3))

def medCase (T X : ℕ) (i : ℕ × ℕ × ℕ × ℕ × Fin 3) (p : ℕ) :=
  let (a,t,k,d,b) := i
  let w := T^k*d
  let H := T^2*w
  a.Prime ∧ T^18 ≤ w ∧ w ≤ T^1910 ∧ ∃ c u v j, Case a p t c u v j ∧ a*p ≤ X ∧ t*p+j ≤ X ∧
      c ≤ T^2*H ∧ H ≤ max u v ∧ max u v ≤ 2*H ∧ shape b H u j

variable {T X : ℕ}

lemma med_all (s : Scale T X) (A : Finset ℕ)
    (h : ∀ n ∈ A, ∃ a t c u v j p : ℕ, n = a*p ∧ p ∈ Icc 1 X ∧ a.Prime ∧ a ≤ T ∧
      a*p ≤ X ∧ t*p+j ≤ X ∧ c ≤ T*max u v ∧ T^20 ≤ max u v ∧ max u v ≤ T^1910 ∧ Case a p t c u v j) :
    A.card*T^4 ≤ X := by
  have ht := s.pos
  have hb := s.big
  have H := cover (medSet T) A (W:=T^10) (X:=X) (M:=3*X) (fun i p => i.1*p)
    (medCase T X) (by
      intro n hn
      obtain ⟨a,t,c,u,v,j,p,hn',hp,ha,ha',haX,htX,hc,hl,hh,hcase⟩ := h n hn
      obtain ⟨k,hk,d,hd,hw,hw',h1,h2⟩ := grid (by omega : 1 < T) hl hh
      obtain ⟨b,hb'⟩ : ∃ b, shape b (T^2*(T^k*d)) u j := by
        unfold shape
        by_cases he : 8*u ≥ T^2*(T^k*d)
        · exact ⟨0,by simp [he]⟩
        by_cases hf : 2*j < T^2*(T^k*d)
        · exact ⟨1,by simp [he,hf]⟩
        exact ⟨2,by simp [he,hf]⟩
      refine ⟨(a,t,k,d,b),?_,p,hp,hn',ha,hw,hw',c,u,v,j,hcase,haX,htX,?_,h1,h2,hb'⟩
      · simp only [medSet,mem_product,mem_Icc,mem_range,mem_univ,and_true]
        have := hcase.ht
        have := hcase.hta
        omega
      · exact hc.trans ((Nat.mul_le_mul_left T h2).trans
          (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by nlinarith))))
    (by
      rintro ⟨a,t,k,d,b⟩ hi B hB hs
      simp only [medSet,mem_product,mem_Icc,mem_range] at hi
      rcases B.eq_empty_or_nonempty with h0|⟨p,hp⟩
      · simp [h0]
      obtain ⟨ha,hw,hw',c,u,v,j,hcase,_⟩ := hs p hp
      exact medium_count s ha hi.1.2 hcase.ht hcase.hta hw hw' rfl b B hB
        (fun p hp => (hs p hp).2.2.2))
  have hs : (medSet T).card * 3 ≤ T^6 := by
    simp only [medSet,card_product,card_range,Nat.card_Icc,Nat.add_sub_cancel,card_univ,Fintype.card_fin]
    calc
      _ = 17199 * T^3 := by ring
      _ ≤ T*T^3 := Nat.mul_le_mul_right _ (by omega)
      _ = T^4 := by ring
      _ ≤ _ := tp ht (by decide)
  apply le_of_mul_le_mul_right _ (show 0 < T^6 by positivity)
  rw [mul_assoc,← pow_add,mul_comm X]
  rw [← mul_assoc] at H
  exact H.trans (Nat.mul_le_mul_right _ hs)
end
end Five
end

section
open Finset Filter OMA.S_oeis_a389148
namespace Five
noncomputable section

def size (X : ℕ) := Nat.nthRoot 2000 X

lemma size_top : Tendsto size atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  exact (eventually_ge_atTop (a^2000)).mono fun _ h => (Nat.le_nthRoot_iff (by decide : 2000 ≠ 0)).2 h

lemma scale_event : ∀ᶠ X in atTop, Scale (size X) X := by
  obtain ⟨Q,hQ⟩ := eventually_atTop.mp thick_good
  filter_upwards [size_top.eventually (eventually_ge_atTop Q),
    size_top.eventually (eventually_ge_atTop (2^2000)),size_top.eventually (eventually_ge_atTop 1000000),
    size_top.eventually (mass_small 2 (show (0:ℝ)<1 by norm_num)),
    (mass_top.comp size_top).eventually (eventually_ge_atTop 300000)] with X q t b h m
  let T := size X
  change 1000000 ≤ T at b
  have ht : 0 < T := by omega
  have hl : T^2000 ≤ X := Nat.pow_nthRoot_le (.inl (by decide))
  have hh : X ≤ T^2001 := by
    calc
      _ ≤ (T+1)^2000 := ((Nat.nthRoot_lt_iff (by decide : 2000 ≠ 0)).mp (Nat.lt_succ_self T)).le
      _ ≤ (T*2)^2000 := by gcongr; omega
      _ = T^2000*2^2000 := mul_pow _ _ _
      _ ≤ T^2000*T := Nat.mul_le_mul_left _ t
      _ = _ := (pow_succ _ _).symm
  refine ⟨b,hl,hh,?_,fun i hi => hQ i (q.trans hi)⟩
  have hx := (by positivity : 0 < T^2000).trans_le hl
  have hu : 4*X ≤ T^2002 := by
    rw [pow_succ' T 2001]
    exact Nat.mul_le_mul (by omega) hh
  have H := Real.log_le_log (by positivity : 0 < (↑(4*X:ℕ):ℝ))
    (show (↑(4*X:ℕ):ℝ) ≤ (T:ℝ)^2002 by exact_mod_cast hu)
  rw [Real.log_pow] at H
  norm_num only [Nat.cast_ofNat] at H
  change 300000 ≤ mass T at m
  change mass T^2 ≤ (T:ℝ)^(1:ℝ) at h
  rw [Real.rpow_one] at h
  have hd : Real.log T ≤ mass T := by
    unfold mass
    linarith [Real.log_le_log (by positivity : 0 < (T:ℝ))
      (show (T:ℝ) ≤ (↑(2*T:ℕ):ℝ) by exact_mod_cast (by omega : T ≤ 2*T))]
  change _ ≤ (T:ℝ)
  nlinarith

variable {T X a p n d m b c : ℕ}
lemma Scale.log_small (s : Scale T X) (hn : 0 < n) (hx : n ≤ X) :
    100 * Real.log n ≤ T := by
  apply le_trans _ s.log
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
    (by exact_mod_cast (by omega : n ≤ 4*X))) (by norm_num)

lemma Scale.cap (s : Scale T X) (hx : n ≤ X) : (n:ℝ)^(95/100:ℝ) ≤ ↑(T^1910:ℕ) := by
  have h := s.big
  rw [Nat.cast_pow,← Real.rpow_natCast]
  apply le_trans (Real.rpow_le_rpow (by positivity)
    (show (n:ℝ) ≤ (T:ℝ)^2001 by exact_mod_cast hx.trans s.high) (by norm_num : (0:ℝ) ≤ 95/100))
  rw [← Real.rpow_natCast_mul (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast s.pos) (by norm_num)

lemma Scale.third (s : Scale T X) (hc : ∀ d : ℕ, 0 < d → IsSquare (c.factorial*d) →
      (c:ℝ) ≤ 20 * Real.log d) (hb : b < m) (hm : m < n) (hd : d < n) (hx : n ≤ X)
    (hs : IsSquare (c.factorial * (n.descFactorial (n-d) * m.descFactorial (m-b)))) :
    c ≤ T*max (n-d) (m-b) := by
  let D := n.descFactorial (n-d) * m.descFactorial (m-b)
  have hp : 0 < D := Nat.mul_pos (Nat.descFactorial_pos.mpr (Nat.sub_le _ _))
    (Nat.descFactorial_pos.mpr (Nat.sub_le _ _))
  have hD : D ≤ n^((n-d)+(m-b)) := by
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.descFactorial_le_pow _ _) ((Nat.descFactorial_le_pow _ _).trans
      (Nat.pow_le_pow_left hm.le _))
  have h1 := Real.log_le_log (by exact_mod_cast hp : 0 < (D:ℝ))
    (show (D:ℝ) ≤ (n:ℝ)^((n-d)+(m-b)) by exact_mod_cast hD)
  rw [Real.log_pow] at h1
  have h2 := s.log_small (by omega : 0 < n) hx
  have h3 : (↑((n-d)+(m-b):ℕ):ℝ) ≤ 2*↑(max (n-d) (m-b):ℕ) := by
    exact_mod_cast (by omega : n-d+(m-b) ≤ 2*max (n-d) (m-b))
  suffices (c:ℝ) ≤ T*↑(max (n-d) (m-b):ℕ) by exact_mod_cast this
  nlinarith [hc D hp hs,mul_le_mul_of_nonneg_right h3 (Real.log_natCast_nonneg n),
    mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α:=ℝ) (max (n-d) (m-b)))]
end
end Five
end

section
open Finset Filter OMA.S_oeis_a389148
namespace Five
noncomputable section

def regular (T : ℕ) := (∀ c ≥ T, ∀ d : ℕ, 0 < d → IsSquare (c.factorial*d) →
      (c:ℝ) ≤ 20 * Real.log d) ∧ (∀ n ≥ T, ∀ v : Fin 5 → ℕ, v 0 = n → Antitone v →
    IsSquare (∏ j, (v j).factorial) → narrow v)

lemma regular_event : ∀ᶠ T in atTop, regular T := by
  obtain ⟨C,hC⟩ := eventually_atTop.mp kernel_large
  obtain ⟨D,hD⟩ := eventually_atTop.mp narrow_event
  filter_upwards [eventually_ge_atTop C,eventually_ge_atTop D] with i hi hi'
  exact ⟨fun _ h => hC _ (hi.trans h),fun _ h => hD _ (hi'.trans h)⟩

def goodStart (a : ℕ) := ∀ {p t c j : ℕ}, a.Prime → 0 < p → ¬ Case a p t c 1 1 j

variable {T X a p n : ℕ}

lemma produce (s : Scale T X) (hreg : regular T) (ha : a.Prime) (ha' : a ≤ T)
    (hp : p.Prime) (hl : T^1999 < a*p) (hh : a*p ≤ X) (hf : fiveFactorialSquare (a*p)) :
    ∃ t c u v j, Case a p t c u v j ∧ t*p+j ≤ X ∧ c ≤ T*max u v ∧ max u v ≤ T^1910 := by
  have ht := s.pos
  have hp0 : T^1910 < p := by
    by_contra! h
    have H := Nat.mul_le_mul ha' h
    rw [← pow_succ'] at H
    exact hl.not_ge (H.trans (tp ht (by decide)))
  have ht' : T ≤ T^1910 := by simpa using tp ht (by decide : 1 ≤ 1910)
  obtain ⟨c,b,m,d,hc,hb,hm,hd,hn,hs⟩ := hf
  let e : Fin 5 → ℕ := ![a*p,d,m,b,c]
  have hw : Antitone e := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [e] at * <;> omega
  have he : IsSquare (∏ i, (e i).factorial) := by
    simp only [e,Fin.prod_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.prod_univ_zero,mul_one]
    convert hs using 1
    ring
  have h0 := hreg.2 (a*p) (ht'.trans ((hp0.le).trans (Nat.le_mul_of_pos_left p ha.pos))) e rfl hw he
  change (↑(a*p):ℝ) - d ≤ (↑(a*p):ℝ)^(95/100:ℝ) ∧
    (m:ℝ) - b ≤ (↑(a*p):ℝ)^(95/100:ℝ) ∧ (c:ℝ) ≤ (↑(a*p):ℝ)^(95/100:ℝ) at h0
  have cap := s.cap hh
  have hu : a*p-d ≤ T^1910 := by
    exact_mod_cast (show (↑(a*p-d:ℕ):ℝ) ≤ ↑(T^1910:ℕ) by rw [Nat.cast_sub hn.le]; exact h0.1.trans cap)
  have hv : m-b ≤ T^1910 := by
    exact_mod_cast (show (↑(m-b:ℕ):ℝ) ≤ ↑(T^1910:ℕ) by rw [Nat.cast_sub hm.le]; exact h0.2.1.trans cap)
  have hc' : c ≤ T^1910 := by exact_mod_cast h0.2.2.trans cap
  have sq := pair_facts hm hn hs
  obtain ⟨t,j,hcase,heq⟩ := extract_case ha.pos ((ha'.trans ht').trans_lt hp0) hp
    (Nat.sub_pos_of_lt hn) (hu.trans_lt hp0) (Nat.sub_pos_of_lt hm) (Nat.sub_le _ _)
    (hd.trans hn) (hc'.trans_lt hp0) sq
  refine ⟨t,c,a*p-d,m-b,j,hcase,by omega,?_,max_le hu hv⟩
  rcases le_total T c with h|h
  · exact s.third (hreg.1 c h) hm (hd.trans hn) hn hh sq
  · exact h.trans (Nat.le_mul_of_pos_right _ (by omega))

def middle (T X a p : ℕ) :=
  a.Prime ∧ a ≤ T ∧ goodStart a ∧ p.Prime ∧ T^1999 < a*p ∧ a*p ≤ X ∧ fiveFactorialSquare (a*p)

lemma middle_count (s : Scale T X) (hreg : regular T) (A : Finset ℕ)
    (h : ∀ n ∈ A, ∃ a p, n = a*p ∧ middle T X a p) : A.card*T^4 ≤ 2*X := by
  classical
  let P (n : ℕ) := ∃ a t c u v j p : ℕ, n = a*p ∧ p ∈ Icc 1 X ∧ a.Prime ∧ a ≤ T ∧
      (1 < u ∨ 1 < v) ∧ c ≤ T^22 ∧ u ≤ T^20 ∧ v ≤ T^20 ∧ Case a p t c u v j
  have h1 := small_all s (A.filter P) (fun _ hn => (mem_filter.mp hn).2)
  have h2 := med_all s (A.filter fun n => ¬ P n) (by
    intro n hn
    obtain ⟨hn',hno⟩ := mem_filter.mp hn
    obtain ⟨a,p,rfl,ha,ha',hg,hp,hl,hh,hf⟩ := h n hn'
    obtain ⟨t,c,u,v,j,hcase,hm,hc,hcap⟩ := produce s hreg ha ha' hp hl hh hf
    have hp' := mem_Icc.mpr ⟨hp.pos,(Nat.le_mul_of_pos_left p ha.pos).trans hh⟩
    refine ⟨a,t,c,u,v,j,p,rfl,hp',ha,ha',hh,hm,hc,?_,hcap,hcase⟩
    by_contra! hsmall
    have hcc := hc.trans (Nat.mul_le_mul_left T hsmall.le)
    rw [← pow_succ'] at hcc
    apply hno
    refine ⟨a,t,c,u,v,j,p,rfl,hp',ha,ha',?_,hcc.trans (tp s.pos (by decide)),by omega,by omega,hcase⟩
    by_contra! ht
    have := hcase.hu
    have := hcase.hv
    have hu : u = 1 := by omega
    have hv : v = 1 := by omega
    subst u v
    exact hg ha hp.pos hcase)
  rw [← card_filter_add_card_filter_not (s:=A) P,add_mul]
  omega
end
end Five
end

section
open Finset Filter OMA.S_oeis_a389148
namespace Five
noncomputable section

lemma log_fact {X : ℕ} (hx : 0 < X) :
    ∑ p ∈ X.primesLE, (↑(X/p:ℕ):ℝ)*Real.log p ≤ X * Real.log (X:ℝ) := by
  have he : X.primesLE = X.factorial.primeFactors := by
    ext p
    rw [Nat.mem_primesLE,Nat.mem_primeFactors]
    by_cases h : p.Prime
    · simp [h,h.dvd_factorial,Nat.factorial_ne_zero]
    · simp [h]
  have h1 := Nat.prod_primeFactors_pow_factorization (Nat.factorial_ne_zero X)
  rw [← he] at h1
  have h2 := Real.log_le_log (by exact_mod_cast Nat.factorial_pos X : (0:ℝ) < X.factorial)
    (show (X.factorial:ℝ) ≤ (X:ℝ)^X by exact_mod_cast Nat.factorial_le_pow X)
  rw [Real.log_pow] at h2
  conv_lhs at h2 => rw [h1,Nat.cast_prod,Real.log_prod (by
    intro p hp
    have := (Nat.mem_primesLE.mp hp).2.pos
    positivity)]
  apply le_trans _ h2
  apply sum_le_sum
  intro p hp
  rw [Nat.cast_pow,Real.log_pow]
  apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg p)
  apply Nat.cast_le.mpr
  obtain ⟨hl,pr⟩ := Nat.mem_primesLE.mp hp
  rw [Nat.factorization_factorial pr (Nat.lt_succ_self _)]
  simpa using single_le_sum (f:=fun i => X/p^i) (fun _ _ => Nat.zero_le _)
    (show 1 ∈ Ico 1 (Nat.log p X + 1) from mem_Ico.mpr ⟨le_rfl,by have := Nat.log_pos pr.one_lt hl; omega⟩)

def multiples (T X a : ℕ) :=
  (((X/a).primesLE).filter (T ≤ ·)).image (fun p => a*p)

lemma multiples_log (X a : ℕ) {T : ℕ} (ht : 0 < T) :
    ((multiples T X a).card:ℝ) * Real.log T ≤ 2*↑(X/a:ℕ) := by
  let S := (X/a).primesLE.filter (T ≤ ·)
  have hc : (multiples T X a).card ≤ S.card := card_image_le
  calc
    _ ≤ (S.card:ℝ)*Real.log T := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Real.log_natCast_nonneg _)
    _ = ∑ _p ∈ S, Real.log T := by simp
    _ ≤ ∑ p ∈ S, Real.log p := sum_le_sum fun p hp =>
      Real.log_le_log (by positivity) (Nat.cast_le.mpr (mem_filter.mp hp).2)
    _ ≤ ∑ p ∈ (X/a).primesLE, Real.log p := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun p _ _ => Real.log_natCast_nonneg _)
    _ = _ := (Chebyshev.theta_eq_sum_primesLE_log _).symm
    _ ≤ Real.log 4 * (↑(X/a:ℕ):ℝ) := Chebyshev.theta_le_log4_mul_x (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
      linarith [Real.log_two_lt_d9]

def outskirts (T X : ℕ) (s : Finset ℕ) := s.biUnion (multiples T X)

lemma out_log (T X : ℕ) (s : Finset ℕ) :
    ((outskirts T X s).card:ℝ)*Real.log T ≤
    ∑ a ∈ s, ((multiples T X a).card:ℝ)*Real.log T := by
  rw [← sum_mul,← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) (Real.log_natCast_nonneg _)

variable {T X : ℕ}

lemma Scale.xpos (s : Scale T X) : 0 < X := (pow_pos s.pos _).trans_le s.low

lemma Scale.log_compare (s : Scale T X) : Real.log X ≤ 2001 * Real.log T := by
  have h := Real.log_le_log (by exact_mod_cast s.xpos : (0:ℝ)<X)
    (show (X:ℝ) ≤ (T:ℝ)^2001 by exact_mod_cast s.high)
  rw [Real.log_pow] at h
  norm_num at h
  exact h

lemma bounded (s : Scale T X) (K : ℕ) :
    ((outskirts T X (range K)).card:ℝ)*Real.log T ≤ 2*K*X := by
  apply (out_log _ _ _).trans
  calc
    _ ≤ ∑ _a ∈ range K, 2*(X:ℝ) := sum_le_sum fun a _ => (multiples_log X a s.pos).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.div_le_self _ _)) (by norm_num))
    _ = _ := by simp; ring

def bulk (T X : ℕ) := outskirts T X (X.primesLE.filter (T ≤ ·))

lemma bulk_log (s : Scale T X) :
    ((bulk T X).card:ℝ)*Real.log T ≤ 4002*X := by
  have ht := s.big
  have hl : 0 < Real.log T := Real.log_pos (by exact_mod_cast (show 1 < T by omega))
  apply le_of_mul_le_mul_right _ hl
  apply (mul_le_mul_of_nonneg_right (out_log T X (X.primesLE.filter (T ≤ ·))) hl.le).trans
  rw [sum_mul]
  calc
    _ ≤ ∑ a ∈ X.primesLE.filter (T ≤ ·), 2*(↑(X/a:ℕ):ℝ)*Real.log a := by
      apply sum_le_sum
      intro a ha
      apply mul_le_mul (multiples_log X a s.pos)
        (Real.log_le_log (by exact_mod_cast s.pos) (Nat.cast_le.mpr (mem_filter.mp ha).2)) hl.le (by positivity)
    _ ≤ ∑ a ∈ X.primesLE, 2*(↑(X/a:ℕ):ℝ)*Real.log a :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ =>
        mul_nonneg (by positivity) (Real.log_natCast_nonneg _)
    _ ≤ _ := by
      simp_rw [mul_assoc]
      rw [← mul_sum]
      linarith [log_fact s.xpos,mul_le_mul_of_nonneg_left s.log_compare (Nat.cast_nonneg (α:=ℝ) X)]
end
end Five
end

section
open Finset Filter OMA.S_oeis_a389148
namespace Five
noncomputable section

lemma prime_sum (C : ℝ) : ∃ F : Finset ℕ, (∀ a ∈ F, Nat.Prime a) ∧ C < ∑ a ∈ F, (1:ℝ)/a := by
  by_contra! h
  apply not_summable_one_div_on_primes
  refine summable_of_sum_le (c:=C) ?_ (fun u => ?_)
  · intro i
    exact Set.indicator_nonneg (fun _ _ => by positivity) _
  · have H := h (u.filter Nat.Prime) (fun _ hi => (mem_filter.mp hi).2)
    simpa [Set.indicator,sum_filter] using H

def semis (X : ℕ) := open Classical in (Icc 1 X).filter semiprime

variable {T X a : ℕ}

lemma mult_mem {p : ℕ} (ha : a.Prime) (hp : p.Prime) (hx : a*p ≤ X) (hl : T ≤ p) :
    a*p ∈ multiples T X a := by
  refine mem_image.mpr ⟨p,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨?_,hp⟩,hl⟩,rfl⟩
  rw [Nat.le_div_iff_mul_le ha.pos,mul_comm]
  exact hx

lemma mult_supply (s : Scale T X) (ha : a.Prime) (ha' : a < T) :
    (1:ℝ)/a * X ≤ 32*((multiples T X a).card:ℝ)*Real.log X := by
  have ht := s.pos
  have hb := s.big
  have ha0 := ha.pos
  let q := X/(4*a)
  have hq : T ≤ q := by
    rw [show q = _ from rfl,Nat.le_div_iff_mul_le (by positivity)]
    calc
      _ ≤ T*(T*T) := by gcongr <;> omega
      _ = T^3 := by ring
      _ ≤ _ := (tp ht (by decide : 3 ≤ 2000)).trans s.low
  have hq' := ht.trans_le hq
  have hlow : X ≤ 8*a*q := by
    have hu := Nat.lt_mul_div_succ X (by positivity : 0 < 4*a)
    change X < 4*a*(q+1) at hu
    nlinarith
  have hu (p : ℕ) (hp : p ∈ primes (thick q)) : T ≤ p ∧ a*p ≤ X := by
    obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_filter.mp hp).1
    have h := thick_bounds q
    refine ⟨by omega,?_⟩
    calc
      _ ≤ a*(4*q) := Nat.mul_le_mul_left _ (by omega)
      _ = 4*a*q := by ring
      _ ≤ X := Nat.mul_div_le _ _
  have sub : (primes (thick q)).image (fun p => a*p) ⊆ multiples T X a := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    exact mult_mem ha (mem_filter.mp hp).2 (hu p hp).2 (hu p hp).1
  have hw : (q:ℝ)/4 ≤ ((multiples T X a).card:ℝ)*Real.log X := by
    calc
      _ ≤ (thick q:ℝ)/4 := by gcongr; exact (thick_bounds q).1
      _ ≤ weight (thick q) := s.supply q hq
      _ ≤ ∑ _p ∈ primes (thick q), Real.log X := by
        apply sum_le_sum
        intro p hp
        have h := (mem_filter.mp hp).2.pos
        exact Real.log_le_log (by positivity)
          (Nat.cast_le.mpr ((Nat.le_mul_of_pos_left p ha0).trans (hu p hp).2))
      _ = ((primes (thick q)).card:ℝ)*Real.log X := by simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg X)
        have H := card_le_card sub
        rw [card_image_of_injective _ (fun _ _ e => mul_left_cancel₀ ha0.ne' e)] at H
        exact_mod_cast H
  have hax : (0:ℝ)<a := by positivity
  rw [one_div, inv_mul_le_iff₀ hax]
  nlinarith [show (X:ℝ) ≤ 8*a*q by exact_mod_cast hlow,mul_le_mul_of_nonneg_left hw hax.le]

lemma abundance (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, C * X ≤ ((semis X).card:ℝ) * Real.log X := by
  classical
  obtain ⟨F,hF,h⟩ := prime_sum (32*C)
  filter_upwards [scale_event,size_top.eventually (eventually_gt_atTop (F.sup id))] with X s ht
  let T := size X
  have hl (a : ℕ) (ha : a ∈ F) : a < T := lt_of_le_of_lt (le_sup (f:=id) ha) ht
  have hd : (F:Set ℕ).PairwiseDisjoint (multiples T X) := by
    intro a ha b hb hab
    apply disjoint_left.mpr
    intro n hn hn'
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    obtain ⟨q,hq,hq'⟩ := mem_image.mp hn'
    have h1 := (hF a ha).dvd_mul.mp (show a ∣ b*q by rw [hq']; exact dvd_mul_right _ _)
    rcases h1 with h1|h1
    · exact hab (((hF b hb).dvd_iff_eq (hF a ha).ne_one).mp h1).symm
    · have hq0 := (Nat.mem_primesLE.mp (mem_filter.mp hq).1).2
      have := (hq0.dvd_iff_eq (hF a ha).ne_one).mp h1
      exact (hl a ha).not_ge (this ▸ (mem_filter.mp hq).2)
  have he : F.biUnion (multiples T X) ⊆ semis X := by
    intro n hn
    obtain ⟨a,ha,hn'⟩ := mem_biUnion.mp hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn'
    obtain ⟨hp',hp0⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
    have ha0 := hF a ha
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos ha0.pos hp0.pos,
      (Nat.mul_le_mul_left a hp').trans (Nat.mul_div_le _ _)⟩,a,p,ha0,hp0,rfl⟩
  have hc := card_le_card he
  rw [card_biUnion hd] at hc
  have H := sum_le_sum (s:=F) (fun a ha => mult_supply s (hF a ha) (hl a ha))
  rw [← sum_mul,← sum_mul,← mul_sum,← Nat.cast_sum] at H
  nlinarith [mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg (α:=ℝ) X),
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc : (↑(∑ a ∈ F, (multiples T X a).card):ℝ) ≤ _)
      (Real.log_natCast_nonneg X)]
end
end Five
end

section
open Finset Filter OMA.S_oeis_a389148
namespace Five
noncomputable section

def included (X : ℕ) := open Classical in (Icc 1 X).filter (fun n => semiprime n ∧ inSequence n)

def exceptional (T X : ℕ) := open Classical in
  (Icc 1 X).filter (fun n => ∃ a p, n = a*p ∧ middle T X a p)

variable {T X K : ℕ}

lemma sorted {n : ℕ} (h : semiprime n) :
    ∃ a p, a.Prime ∧ p.Prime ∧ n = a*p ∧ a ≤ p := by
  obtain ⟨a,p,ha,hp,rfl⟩ := h
  rcases le_total a p with h'|h'
  · exact ⟨a,p,ha,hp,rfl,h'⟩
  · exact ⟨p,a,hp,ha,mul_comm _ _,h'⟩

lemma missed (s : Scale T X) (hK : ∀ a ≥ K, goodStart a) :
    semis X \ included X ⊆ Icc 1 (T^1999) ∪ outskirts T X (range K) ∪ bulk T X ∪ exceptional T X := by
  classical
  intro n hn
  obtain ⟨hn',hno⟩ := mem_sdiff.mp hn
  obtain ⟨hi,hsemi⟩ := mem_filter.mp hn'
  obtain ⟨hl,hh⟩ := mem_Icc.mp hi
  obtain ⟨a,p,ha,hp,rfl,hap⟩ := sorted hsemi
  by_cases h : a*p ≤ T^1999
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_Icc.mpr ⟨hl,h⟩)))
  have ht := s.pos
  have hp' : T ≤ p := by
    by_contra! h'
    have h1 := Nat.mul_le_mul (hap.trans h'.le) h'.le
    rw [← sq] at h1
    exact h (h1.trans (tp ht (by decide)))
  have hmul := mult_mem ha hp hh hp'
  by_cases hk : a < K
  · exact mem_union_left _ (mem_union_left _ (mem_union_right _
      (mem_biUnion.mpr ⟨a,mem_range.mpr hk,hmul⟩)))
  by_cases hta : T ≤ a
  · have hx := (Nat.le_mul_of_pos_right a hp.pos).trans hh
    exact mem_union_left _ (mem_union_right _
      (mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hx,ha⟩,hta⟩,hmul⟩))
  apply mem_union_right
  refine mem_filter.mpr ⟨hi,a,p,rfl,ha,by omega,hK a (by omega),hp,by omega,hh,?_⟩
  by_contra hn
  have := s.big
  have := (Nat.le_mul_of_pos_left p ha.pos)
  exact hno (mem_filter.mpr ⟨hi,hsemi,by omega,Nat.not_prime_mul ha.ne_one hp.ne_one,hn⟩)

lemma missed_bound (s : Scale T X) (hK : ∀ a ≥ K, goodStart a) (hreg : regular T) :
    ((semis X \ included X).card:ℝ) * Real.log X ≤ (2001*(4005+2*(K:ℝ)))*X := by
  classical
  have h1 := card_le_card (missed s hK)
  have hc : (semis X \ included X).card ≤ T^1999 + (outskirts T X (range K)).card +
      (bulk T X).card + (exceptional T X).card := by
    have g := card_union_le (Icc 1 (T^1999)) (outskirts T X (range K))
    simp only [Nat.card_Icc,Nat.add_sub_cancel] at g
    exact h1.trans ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right g _)) _))
  have he := middle_count s hreg (exceptional T X) (fun _ hn => (mem_filter.mp hn).2)
  have he' : (exceptional T X).card*T ≤ 2*X :=
    (Nat.mul_le_mul_left _ (by simpa using tp s.pos (by decide : 1 ≤ 4))).trans he
  have hb : T^1999*T ≤ X := by rw [← pow_succ]; exact s.low
  have hl : Real.log T ≤ T := by
    linarith [Real.log_le_sub_one_of_pos (by exact_mod_cast s.pos : (0:ℝ) < T)]
  have he'' : ((exceptional T X).card:ℝ)*Real.log T ≤ 2*X := by
    exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans (by exact_mod_cast he')
  have hb' : (↑(T^1999:ℕ):ℝ)*Real.log T ≤ X := by
    exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans (by exact_mod_cast hb)
  have h2 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (Real.log_natCast_nonneg T)
  simp only [Nat.cast_add] at h2
  linarith [bounded s K,bulk_log s,mul_le_mul_of_nonneg_left s.log_compare
    (Nat.cast_nonneg (α:=ℝ) (semis X \ included X).card)]
end
end Five
end

section
open Finset Filter OMA.S_oeis_a389148
open scoped Topology
namespace Five
noncomputable section

lemma solve : Tendsto
    (fun X : ℕ => (countUpTo (fun n => semiprime n ∧ inSequence n) X : ℝ) /
      (countUpTo semiprime X : ℝ)) atTop (𝓝 1) := by
  classical
  obtain ⟨K,hK⟩ := eventually_atTop.mp no_tiny
  let D : ℝ := 2001*(4005+2*(K:ℝ))
  have hd : 0 < D := by unfold D; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [scale_event,size_top.eventually regular_event,
    abundance ((D+1)/ε),eventually_ge_atTop 2] with X s hr hX hx
  have hl : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have xp : (0:ℝ) < X := by exact_mod_cast s.xpos
  have hm : ((semis X \ included X).card:ℝ)*Real.log X ≤ D*X := missed_bound s hK hr
  have h1 : D * X < ε * (((semis X).card:ℝ) * Real.log X) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ he] at hX
    linarith
  have hx' : (0:ℝ) < (semis X).card := by
    by_contra! h
    exact (mul_pos hd xp).not_ge (h1.le.trans (mul_nonpos_of_nonneg_of_nonpos he.le
      (mul_nonpos_of_nonpos_of_nonneg h hl.le)))
  have hb : ((semis X \ included X).card:ℝ) < ε * ((semis X).card:ℝ) := by
    rw [← mul_assoc] at h1
    exact lt_of_mul_lt_mul_right (hm.trans_lt h1) hl.le
  have sub : included X ⊆ semis X := fun _ h => mem_filter.mpr
    ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  have hc : ((semis X \ included X).card:ℝ) + (included X).card = (semis X).card := by
    exact_mod_cast card_sdiff_add_card_eq_card sub
  have hi : countUpTo (fun n => semiprime n ∧ inSequence n) X = (included X).card := by
    unfold countUpTo included
    congr 1
    ext n
    simp
  have hs : countUpTo semiprime X = (semis X).card := by
    rfl
  rw [hi,hs]
  change dist ((↑(included X).card:ℝ) / (semis X).card) 1 < ε
  rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
    ((div_le_one hx').mpr (Nat.cast_le.mpr (card_le_card sub))))]
  have h2 := (div_lt_iff₀ hx').mpr hb
  rw [show (↑(semis X \ included X).card:ℝ) = (semis X).card - (included X).card by linarith,
    sub_div,div_self hx'.ne'] at h2
  exact h2
end
end Five
end

theorem OMA.solution : type_of% @OMA.S_oeis_a389148.main := Five.solve
