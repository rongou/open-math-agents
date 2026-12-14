import OMAReductions.R_mo_330240_R1

namespace OMA.R_mo_330240_R1_H1_R2

open Polynomial OMA.S_mo_330240

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/602a359277cbea9e8b1535fa5bc31043dcda33dc/reductions/mo-330240.R1.lean
private lemma two_zero : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2

-- In characteristic two, the cross terms cancel when the step is doubled.
private lemma double_step (f : ℕ → (ZMod 2)[X]) (u v w : (ZMod 2)[X])
    (h : ∀ n, f (n+4) = u*f n + v*f (n+1) + w*f (n+2)) (n : ℕ) :
    f (n+8) = u^2*f n + v^2*f (n+2) + w^2*f (n+4) := by
  calc
    f (n+8) = u * f (n+4) + v * f (n+5) + w * f (n+6) := h (n+4)
    _ = _ := by
      conv_lhs =>
        rw [h n, h (n+1), h (n+2)]
      ring_nf
      simp [two_zero]

private lemma leap8 (n : ℕ) :
    A (n+8) = X^8*A n + X^4*A (n+2) + X^2*A (n+4) := by
  have h := double_step A (X^4) (X^2) X (fun _ => rfl) n
  simpa only [← pow_mul] using h

-- Decimation at the even indices, before completing the square.
private lemma even_step (n : ℕ) :
    A (2*n) = A (n+1)^2 + (X^2+X)*A n^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 => norm_num [A] <;> ring_nf <;> grind only [two_zero]
    | n+4 =>
      have h := leap8 (2*n)
      rw [show 2*n+2=2*(n+1) by omega, show 2*n+4=2*(n+2) by omega,
        show 2*n+8=2*(n+4) by omega] at h
      rw [h, ih n (by omega), ih (n+1) (by omega), ih (n+2) (by omega),
        show n+4+1=(n+1)+4 by omega, show A (n+1+4) = X^4*A (n+1) + X^2*A (n+1+1) + X*A (n+1+2) by rfl,
        show A (n+4) = X^4*A n + X^2*A (n+1) + X*A (n+2) by rfl]
      simp only [add_pow_char, mul_pow]
      ring

-- The odd subsequence obeys the same doubled recurrence as the even one.
private lemma odd_step (n : ℕ) :
    A (2*n+1) = X * A (n+1)^2 + X^3 * A n^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 => norm_num [A] <;> ring_nf <;> grind only [two_zero]
    | n+4 =>
      have h := leap8 (2*n+1)
      rw [show 2*n+1+2=2*(n+1)+1 by omega,
        show 2*n+1+4=2*(n+2)+1 by omega,
        show 2*n+1+8=2*(n+4)+1 by omega] at h
      rw [h, ih n (by omega), ih (n+1) (by omega), ih (n+2) (by omega),
        show n+4+1=(n+1)+4 by omega,
        show A (n+1+4) = X^4*A (n+1) + X^2*A (n+1+1) + X*A (n+1+2) by rfl,
        show A (n+4) = X^4*A n + X^2*A (n+1) + X*A (n+2) by rfl]
      simp only [add_pow_char, mul_pow]
      ring

private noncomputable def W : Submodule (ZMod 2) ((ZMod 2)[X] × (ZMod 2)[X]) :=
  Submodule.span (ZMod 2) (Set.range fun n : ℕ => (A (n+1) + X * A n, A n))

private lemma decimate (p : (ZMod 2)[X] × (ZMod 2)[X]) (hp : p ∈ W) :
    p.1^2 + X * p.2^2 ∈ Submodule.span (ZMod 2) (Set.range A) ∧
    X * p.1^2 ∈ Submodule.span (ZMod 2) (Set.range A) := by
  unfold W at hp
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    constructor
    · have h : (A (n+1) + X * A n)^2 + X * A n^2 = A (2*n) := by
        rw [even_step, add_pow_char, mul_pow]
        ring
      change (A (n+1) + X * A n)^2 + X * A n^2 ∈ Submodule.span (ZMod 2) (Set.range A)
      rw [h]
      exact Submodule.subset_span (Set.mem_range_self _)
    · have h : X * (A (n+1) + X * A n)^2 = A (2*n+1) := by
        rw [odd_step, add_pow_char, mul_pow]
        ring
      change X * (A (n+1) + X * A n)^2 ∈ Submodule.span (ZMod 2) (Set.range A)
      rw [h]
      exact Submodule.subset_span (Set.mem_range_self _)
  | zero => simp
  | add x y _ _ hx hy =>
    constructor
    · change (x.1 + y.1)^2 + X * (x.2 + y.2)^2 ∈ Submodule.span (ZMod 2) (Set.range A)
      simp only [add_pow_char, mul_add]
      convert Submodule.add_mem _ hx.1 hy.1 using 1 <;> ring
    · change X * (x.1 + y.1)^2 ∈ Submodule.span (ZMod 2) (Set.range A)
      rw [add_pow_char, mul_add]
      exact Submodule.add_mem _ hx.2 hy.2
  | smul a x _ hx =>
    have ha : a = 0 ∨ a = 1 := by revert a; decide
    rcases ha with rfl | rfl
    · simp
    · simpa only [one_smul] using hx

/-- Every square lifts to the first coordinate of the companion span. -/
def H1 : Prop := ∀ q : (ZMod 2)[X], ∃ b : (ZMod 2)[X], (q^2, b) ∈ W

/-- A lift of a square can be corrected to have square second coordinate. -/
def H2 : Prop := ∀ q b : (ZMod 2)[X], (q^2, b) ∈ W →
  ∃ c : (ZMod 2)[X], (0, b + c^2) ∈ W

theorem main : H1 → H2 → OMA.R_mo_330240_R1.H1 := by
  intro lift correct j
  let q : (ZMod 2)[X] := X^j
  obtain ⟨b, hb⟩ := lift q
  obtain ⟨c, hc⟩ := correct q b hb
  have add_self_zero (f : (ZMod 2)[X]) : f + f = 0 := by
    rw [← two_mul, two_zero, zero_mul]
  have hpair : (q^2, c^2) ∈ W := by
    have h := Submodule.add_mem W hb hc
    change (q^2 + 0, b + (b + c^2)) ∈ W at h
    rwa [add_zero, ← add_assoc b b, add_self_zero, zero_add] at h
  obtain ⟨d, hd⟩ := lift c
  have he := (decimate _ hpair).1
  have ho := (decimate _ hd).2
  change (q^2)^2 + X * (c^2)^2 ∈ Submodule.span (ZMod 2) (Set.range A) at he
  change X * (c^2)^2 ∈ Submodule.span (ZMod 2) (Set.range A) at ho
  have hsum := Submodule.add_mem _ he ho
  rw [add_assoc, add_self_zero, add_zero] at hsum
  change (X : (ZMod 2)[X])^(4*j) ∈ Submodule.span (ZMod 2) (Set.range A)
  simpa only [q, ← pow_mul, show j * 2 * 2 = 4 * j by omega] using hsum

end OMA.R_mo_330240_R1_H1_R2
