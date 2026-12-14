import OMAReductions.R_oeis_a351871_R1_H2_R3
import Mathlib

/-!
# Amplification and long bounded segments of the homogeneous response

Reduction oeis-a351871.R1.H2.R3.H1.R1. Credit: @yxchen-leo.

For the actual sequence of gcds, forget the additive input and the
integer rounding. Two separate obstructions could prevent strict
bounded comparison weights:

* The transfer matrices on finite intervals are unbounded.
* A nonnegative homogeneous solution can stay in a fixed annulus
  for arbitrarily many steps (arbitrary starting time and data).

With bounded transfer, the second exclusion gives a uniform time
to halve both coordinates. The perturbations due to rounding and
the unit slack can be absorbed between these contractions. Conversely
a strict weight bounds the transfer and forces decay after two steps
as long as the solution stays in the annulus.

This uses only positivity of the gcds. Neither assertion for the
specific arithmetic sequence is assumed known.
-/

namespace OMA.R_oeis_a351871_R1_H2_R3_H1_R1

open OMA.S_oeis_a351871

/-- Uniform upper bound on the homogeneous responses from (1,1).
The bound is allowed to depend on the original pair. -/
def H1 : Prop := ∀ x y : ℕ, 0 < x → 0 < y → ¬(Odd x ∧ Odd y) → x.Coprime y →
  let g := fun i => (term x y i).gcd (term x y (i+1))
  ∃ B : ℕ, ∀ (s : ℕ) (u : ℕ → ℚ), u 0 = 1 → u 1 = 1 →
    (∀ i, (g (s+i) : ℚ) * u (i+2) = u i + u (i+1)) → ∀ i, u i ≤ B

/-- No arbitrarily long homogeneous segments in a fixed annulus.
The solution may start at any time with any nonnegative data. -/
def H2 : Prop := ∀ x y : ℕ, 0 < x → 0 < y → ¬(Odd x ∧ Odd y) → x.Coprime y →
  let g := fun i => (term x y i).gcd (term x y (i+1))
  ∀ K : ℕ, ∃ L : ℕ, ∀ (s : ℕ) (z : ℕ → ℚ), 0 ≤ z 0 → 0 ≤ z 1 →
    (∀ i, (g (s+i) : ℚ) * z (i+2) = z i + z (i+1)) →
    ¬ (∀ i ≤ L, 1 ≤ z i + z (i+1) ∧ z i + z (i+1) ≤ K)

lemma gcd_pos {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (i : ℕ) :
    0 < (term x y i).gcd (term x y (i+1)) :=
  Nat.gcd_pos_of_pos_left _ (OMA.R_oeis_a351871_R1_H2_R3.state_pos hx hy i).1

lemma pairs {α : Type} (a b : α) (f : ℕ → α → α → α) :
    ∃ u : ℕ → α, u 0 = a ∧ u 1 = b ∧ ∀ i, u (i+2) = f i (u i) (u (i+1)) := by
  let v : ℕ → α × α := Nat.rec (a,b) fun i t => (t.2, f i t.1 t.2)
  exact ⟨fun i => (v i).1, rfl, rfl, fun _ => rfl⟩

lemma response {g : ℕ → ℕ} (hg : ∀ i, 0 < g i) (s : ℕ) :
    ∃ u : ℕ → ℚ, u 0 = 1 ∧ u 1 = 1 ∧
      (∀ i, (g (s+i) : ℚ) * u (i+2) = u i + u (i+1)) ∧ ∀ i, 0 < u i := by
  obtain ⟨u,h0,h1,hu⟩ := pairs (1 : ℚ) 1 fun i a b => (a+b) / (g (s+i) : ℚ)
  have gp (i : ℕ) : 0 < (g (s+i) : ℚ) := by exact_mod_cast hg _
  refine ⟨u,h0,h1,fun i => ?_,fun i => ?_⟩
  · rw [hu i, mul_div_cancel₀ _ (gp i).ne']
  · induction i using Nat.strong_induction_on with
    | h i ih =>
      match i with
      | 0 => simp [h0]
      | 1 => simp [h1]
      | i+2 =>
        rw [hu]
        exact div_pos (add_pos (ih i (by omega)) (ih (i+1) (by omega))) (gp i)

/-- Floor plus two leaves at least one and at most two units of slack. -/
lemma rounded {g : ℕ → ℕ} (hg : ∀ i, 0 < g i) :
    ∃ w : ℕ → ℕ, w 0 = 1 ∧ w 1 = 1 ∧ ∀ i,
      0 < w i ∧ w i + w (i+1) + g i ≤ g i * w (i+2) ∧
        g i * w (i+2) ≤ w i + w (i+1) + 2 * g i := by
  obtain ⟨w,h0,h1,hw⟩ := pairs (1 : ℕ) 1 fun i a b => (a+b) / g i + 2
  refine ⟨w,h0,h1,fun i => ⟨?_,?_⟩⟩
  · match i with
    | 0 => omega
    | 1 => omega
    | i+2 => rw [hw]; exact Nat.succ_pos _
  · rw [hw i, Nat.mul_add, Nat.mul_comm (g i) 2]
    have := Nat.mod_add_div (w i + w (i+1)) (g i)
    have := Nat.mod_lt (w i + w (i+1)) (hg i)
    omega

/-- Over one window, the inhomogeneous error is at most 4^n. -/
lemma perturb {g w : ℕ → ℕ} (hg : ∀ i, 0 < g i)
    (hw : ∀ i, g i * w (i+2) ≤ w i + w (i+1) + 2 * g i)
    {s R : ℕ} (h0 : w s ≤ R) (h1 : w (s+1) ≤ R) {u : ℕ → ℚ}
    (u0 : u 0 = 1) (u1 : u 1 = 1)
    (hu : ∀ i, (g (s+i) : ℚ) * u (i+2) = u i + u (i+1)) (n : ℕ) :
    (w (s+n) : ℚ) ≤ R * u n + 4^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      simp only [Nat.add_zero, u0, mul_one, pow_zero]
      exact (Nat.cast_le.mpr h0).trans (le_add_of_nonneg_right (by norm_num))
    | 1 =>
      rw [u1, mul_one]
      exact (Nat.cast_le.mpr h1).trans (le_add_of_nonneg_right (by norm_num))
    | i+2 =>
      have gi : (1 : ℚ) ≤ g (s+i) := by exact_mod_cast hg (s+i)
      have ht : (g (s+i) : ℚ) * w (s+(i+2)) ≤
          (w (s+i) : ℚ) + w (s+(i+1)) + 2 * g (s+i) := by
        exact_mod_cast hw (s+i)
      have hpow : (1 : ℚ) ≤ 4^i := one_le_pow₀ (by norm_num)
      apply le_of_mul_le_mul_left _ (show 0 < (g (s+i) : ℚ) by linarith)
      rw [mul_add, mul_left_comm _ (R : ℚ), hu, pow_add]
      have hmul := mul_le_mul_of_nonneg_right gi (show (0 : ℚ) ≤ 16*4^i-2 by linarith)
      have hh := ih (i+1) (by omega)
      rw [pow_succ] at hh
      linarith only [ih i (by omega), ht, hh, hmul, hpow]

/-- The two exclusions force simultaneous contraction at a positive
time at most L, uniformly over the start of the window. -/
lemma halve {g : ℕ → ℕ} (hg : ∀ i, 0 < g i) {B L : ℕ}
    (cap : ∀ (s : ℕ) (u : ℕ → ℚ), u 0 = 1 → u 1 = 1 →
      (∀ i, (g (s+i) : ℚ) * u (i+2) = u i + u (i+1)) → ∀ i, u i ≤ B)
    (strip : ∀ (s : ℕ) (z : ℕ → ℚ), 0 ≤ z 0 → 0 ≤ z 1 →
      (∀ i, (g (s+i) : ℚ) * z (i+2) = z i + z (i+1)) →
      ¬ (∀ i ≤ L, 1 ≤ z i + z (i+1) ∧ z i + z (i+1) ≤ ((4*B : ℕ) : ℚ)))
    (s : ℕ) :
    ∃ u : ℕ → ℚ, u 0 = 1 ∧ u 1 = 1 ∧
      (∀ i, (g (s+i) : ℚ) * u (i+2) = u i + u (i+1)) ∧
      (∀ i, u i ≤ B) ∧ ∃ t, 0 < t ∧ t ≤ L ∧ 2 * u t ≤ 1 ∧ 2 * u (t+1) ≤ 1 := by
  obtain ⟨u,h0,h1,hu,hp⟩ := response hg s
  have hb := cap s u h0 h1 hu
  refine ⟨u,h0,h1,hu,hb,?_⟩
  have ex : ∃ t ≤ L, 2 * u t + 2 * u (t+1) < 1 := by
    by_contra! h
    apply strip s (fun i => 2 * u i) (by simp [h0]) (by simp [h1])
    · intro i
      rw [mul_left_comm, hu, mul_add]
    · intro i hi
      refine ⟨h i hi,?_⟩
      push_cast
      linarith [hb i,hb (i+1)]
  obtain ⟨t,ht,hs⟩ := ex
  have pt : 0 < t := by
    by_contra! h
    rw [show t = 0 by omega, h0, show 0+1 = (1 : ℕ) by rfl, h1] at hs
    norm_num at hs
  exact ⟨t,pt,ht,by linarith [hp (t+1)],by linarith [hp t]⟩

/-- Restart at a contracting time. The comparison bound at each
restart is R, and between restarts it is R B + 4^(L+1). -/
lemma iterate_bound {g w : ℕ → ℕ} (hg : ∀ i, 0 < g i)
    (hw : ∀ i, g i * w (i+2) ≤ w i + w (i+1) + 2 * g i)
    {B L R : ℕ} (hR : R = 2 * 4^(L+1))
    (half : ∀ s : ℕ, ∃ u : ℕ → ℚ, u 0 = 1 ∧ u 1 = 1 ∧
      (∀ i, (g (s+i) : ℚ) * u (i+2) = u i + u (i+1)) ∧
      (∀ i, u i ≤ B) ∧ ∃ t, 0 < t ∧ t ≤ L ∧ 2 * u t ≤ 1 ∧ 2 * u (t+1) ≤ 1)
    (n s : ℕ) (h0 : w s ≤ R) (h1 : w (s+1) ≤ R) :
    w (s+n) ≤ R * B + 4^(L+1) := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    obtain ⟨u,u0,u1,hu,hb,t,hp,ht,hc,hd⟩ := half s
    have cmp := perturb hg hw h0 h1 u0 u1 hu
    have powle (i) (hi : i ≤ L+1) : (4 : ℚ)^i ≤ 4^(L+1) :=
      pow_le_pow_right₀ (by norm_num) hi
    have reset (i) (hi : i ≤ L+1) (hc' : 2 * u i ≤ 1) : w (s+i) ≤ R := by
      have hr : (R : ℚ) = 2 * 4^(L+1) := by exact_mod_cast hR
      have h : (w (s+i) : ℚ) ≤ R := by
        linarith only [cmp i, powle i hi, hr,
          mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg (α := ℚ) R)]
      exact_mod_cast h
    by_cases htn : t ≤ n
    · have h := ih (n-t) (by omega) (s+t) (reset t (by omega) hc)
        (reset (t+1) (by omega) hd)
      rwa [show s+t+(n-t) = s+n by omega] at h
    · have h : (w (s+n) : ℚ) ≤ (R : ℚ) * B + 4^(L+1) :=
        (cmp n).trans (add_le_add
          (mul_le_mul_of_nonneg_left (hb n) (Nat.cast_nonneg R)) (powle n (by omega)))
      exact_mod_cast h

/-- Compare a homogeneous trajectory with a strict weight.
The scalar A need not be an integer. -/
lemma compare_step {g x y z u v w A F : ℚ}
    (gp : 0 < g) (hz : g * z = x+y)
    (hw : u+v+g ≤ g*w) (ha : 0 ≤ A)
    (hx : F*x ≤ A*u) (hy : F*y ≤ A*v) :
    F*z ≤ A*w - A := by
  apply le_of_mul_le_mul_left _ gp
  rw [mul_left_comm g F, hz]
  linarith only [hx, hy, mul_le_mul_of_nonneg_left hw ha]

lemma dominated {B : ℕ} {g : ℕ → ℕ} (hg : ∀ i, 0 < g i) {w : ℕ → ℚ}
    (hw : ∀ i, 1 ≤ w i ∧ w i ≤ B ∧ w i + w (i+1) + g i ≤ (g i : ℚ)*w (i+2))
    (s : ℕ) (u : ℕ → ℚ) (h0 : u 0 = 1) (h1 : u 1 = 1)
    (hu : ∀ i, (g (s+i) : ℚ) * u (i+2) = u i + u (i+1)) (n : ℕ) : u n ≤ B := by
  refine le_trans ?_ (hw (s+n)).2.1
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rw [h0]; exact (hw _).1
    | 1 => rw [h1]; exact (hw _).1
    | i+2 =>
      have gp : 0 < (g (s+i) : ℚ) := by exact_mod_cast hg _
      have h := compare_step (F := 1) (A := 1) gp (hu i) (hw (s+i)).2.2
        (by norm_num) (by simpa using ih i (by omega))
        (by rw [one_mul, one_mul]; exact ih (i+1) (by omega))
      simp only [one_mul] at h
      exact h.trans (sub_le_self _ (by norm_num))

/-- Choose the scale F so that as long as the total is at least
one, any comparison coefficient A must be at least B. Thus the
slack pays a drop of one in A for both new coordinates. -/
lemma drop_two {g : ℕ → ℕ} (hg : ∀ i, 0 < g i) {B : ℕ} {w : ℕ → ℚ}
    (hw : ∀ i, 1 ≤ w i ∧ w i ≤ B ∧ w i + w (i+1) + g i ≤ (g i : ℚ)*w (i+2))
    {z : ℕ → ℚ} {s : ℕ}
    (hz : ∀ i, (g (s+i) : ℚ) * z (i+2) = z i + z (i+1))
    (i : ℕ) {F A : ℚ} (hF : F = 2 * (B : ℚ)^2)
    (strip : 1 ≤ z i + z (i+1))
    (h : F*z i ≤ A*w (s+i) ∧ F*z (i+1) ≤ A*w (s+i+1)) :
    F*z (i+2) ≤ (A-1)*w (s+i+2) ∧ F*z (i+3) ≤ (A-1)*w (s+i+3) := by
  have pf : 0 ≤ F := by rw [hF]; positivity
  have ha : (B : ℚ) ≤ A := by
    by_contra! he
    have bnd (j) : A*w j < (B : ℚ)*B :=
      (mul_lt_mul_of_pos_right he (show 0 < w j by linarith [(hw j).1])).trans_le
        (mul_le_mul_of_nonneg_left (hw j).2.1 (Nat.cast_nonneg B))
    linarith only [mul_le_mul_of_nonneg_left strip pf, h.1, h.2, hF, bnd (s+i), bnd (s+i+1)]
  have na : 0 ≤ A := (Nat.cast_nonneg _).trans ha
  have gp (j) : 0 < (g (s+j) : ℚ) := by exact_mod_cast hg _
  have h2 := compare_step (gp i) (hz i) (hw (s+i)).2.2 na h.1 h.2
  have h3 := compare_step (gp (i+1)) (hz (i+1)) (hw (s+i+1)).2.2 na h.2
    (h2.trans (sub_le_self _ na))
  constructor
  · linarith only [h2, ha, (hw (s+i+2)).2.1]
  · linarith only [h3, ha, (hw (s+i+3)).2.1]

lemma limited_time {g : ℕ → ℕ} (hg : ∀ i, 0 < g i) {B : ℕ} {w : ℕ → ℚ}
    (hw : ∀ i, 1 ≤ w i ∧ w i ≤ B ∧ w i + w (i+1) + g i ≤ (g i : ℚ)*w (i+2))
    (K : ℕ) :
    ∃ L : ℕ, ∀ (s : ℕ) (z : ℕ → ℚ), 0 ≤ z 0 → 0 ≤ z 1 →
      (∀ i, (g (s+i) : ℚ) * z (i+2) = z i + z (i+1)) →
      ¬ (∀ i ≤ L, 1 ≤ z i + z (i+1) ∧ z i + z (i+1) ≤ K) := by
  let F : ℚ := 2 * (B : ℚ)^2
  let N : ℕ := 2 * B^2 * K
  have hf : 0 < F := by
    have hp : 0 < (B : ℚ) := by linarith [(hw 0).1,(hw 0).2.1]
    unfold F
    positivity
  refine ⟨2*N,?_⟩
  intro s z h0 h1 hz strip
  have hn : (N : ℚ) = F*K := by unfold N F; push_cast; rfl
  have init (j : ℕ) (a : ℚ) (ha : a ≤ K) : F*a ≤ (N : ℚ)*w j := by
    rw [hn]
    exact (mul_le_mul_of_nonneg_left ha hf.le).trans
      (le_mul_of_one_le_right (by positivity) (hw j).1)
  have bound (m : ℕ) (hm : m ≤ N) :
      F*z (2*m) ≤ ((N : ℚ)-m)*w (s+2*m) ∧
      F*z (2*m+1) ≤ ((N : ℚ)-m)*w (s+2*m+1) := by
    induction m with
    | zero =>
      have hu := (strip 0 (by omega)).2
      simp only [mul_zero, Nat.cast_zero, sub_zero, add_zero]
      exact ⟨init s _ (by linarith),init (s+1) _ (by linarith)⟩
    | succ m ih =>
      have h := drop_two hg hw hz (2*m) (F := F) rfl
        (strip _ (by omega)).1 (ih (by omega))
      rw [Nat.cast_succ, show (N : ℚ) - (m+1) = (N : ℚ) - m - 1 by ring,
        Nat.mul_succ]
      exact h
  have h := bound N le_rfl
  rw [sub_self, zero_mul, zero_mul] at h
  linarith only [h.1, h.2, mul_le_mul_of_nonneg_left (strip (2*N) le_rfl).1 hf.le, hf]

/-- The converse for the same starting pair, with explicit constants
B and L = 4 B² K in the two assertions. -/
lemma necessary (weights : OMA.R_oeis_a351871_R1_H2_R3.H1) : H1 ∧ H2 := by
  have rational_weights (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
      (hm : ¬(Odd x ∧ Odd y)) (hc : x.Coprime y) :
      ∃ (B : ℕ) (w : ℕ → ℚ), ∀ i,
        let g := (term x y i).gcd (term x y (i+1))
        1 ≤ w i ∧ w i ≤ B ∧ w i + w (i+1) + g ≤ (g : ℚ)*w (i+2) := by
    obtain ⟨B,w,hw⟩ := weights x y hx hy hm hc
    refine ⟨B,fun i => w i,fun i => ?_⟩
    dsimp only
    refine ⟨?_,?_,?_⟩
    · exact_mod_cast (show 1 ≤ w i from (hw i).1)
    · exact_mod_cast (hw i).2.1
    · exact_mod_cast (hw i).2.2
  constructor
  · intro x y hx hy hm hc
    obtain ⟨B,w,hw⟩ := rational_weights x y hx hy hm hc
    exact ⟨B,dominated (gcd_pos hx hy) hw⟩
  · intro x y hx hy hm hc
    obtain ⟨B,w,hw⟩ := rational_weights x y hx hy hm hc
    exact limited_time (gcd_pos hx hy) hw

theorem main : H1 → H2 → OMA.R_oeis_a351871_R1_H2_R3.H1 := by
  intro amp ann x y hx hy hm hc
  let g := fun i => (term x y i).gcd (term x y (i+1))
  have hg : ∀ i, 0 < g i := gcd_pos hx hy
  obtain ⟨B,cap⟩ := amp x y hx hy hm hc
  obtain ⟨L,strip⟩ := ann x y hx hy hm hc (4*B)
  obtain ⟨w,w0,w1,hw⟩ := rounded hg
  let R := 2 * 4^(L+1)
  have hr : 1 ≤ R := by change 0 < 2 * 4^(L+1); positivity
  refine ⟨R * B + 4^(L+1), w, fun i => ⟨(hw i).1,?_,(hw i).2.1⟩⟩
  have h := iterate_bound hg (w := w) (fun j => (hw j).2.2) (R := R) rfl
    (halve hg cap strip) i 0 (w0.le.trans hr) (w1.le.trans hr)
  rwa [zero_add] at h

end OMA.R_oeis_a351871_R1_H2_R3_H1_R1
