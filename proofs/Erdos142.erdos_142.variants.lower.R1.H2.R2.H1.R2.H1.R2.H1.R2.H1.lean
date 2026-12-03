import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R2_H1_R2
import Mathlib
-- This file is this fleet's own proof of step Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R1.H1.R1.H1.R1.H1, with the import and the name of
-- the hypothesis changed: step Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R2.H1.R2.H1.R2.H1 has the same statement.
-- This file is this fleet's own proof of step Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R3.H2.R3.H1, with the import and the name of
-- the hypothesis changed: step Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R1.H1.R1.H1.R1.H1 has the same statement.
-- This file is this fleet's own proof of step Erdos142.erdos_142.variants.lower.R3.H2.R2.H1.R3.H2.R1.H1, with the import and the name of
-- the hypothesis changed: step Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R3.H2.R3.H1 has the same statement.
/-!
# Step H1: the `U^3` cube sum of a set with no nontrivial 4-term progression in `ZMod p`
For `E ⊆ ZMod p` with no nontrivial progression of length `k = 4`, density `α = |E| / p` and
`2 ≤ α^(k-1) p`, the balanced function `f = 1_E - α` has `U^(k-1)` cube sum at least
`p^k (α^k / (2k))^(2^(k-1))`.
Proof (`cube_lower`, for every length `n + 2 ≤ p`). The count of progressions with weights `1_E` is at most
`|E| = α p` (only the trivial ones), the count with constant weights `α` is `α^k p^2`, and `telescope` writes the
difference as `k` counts with `f` in one position and weights bounded by one in the others. Each of those is at
most `p^2 (cube / p^k)^(1 / 2^(k-1))` by the generalized von Neumann inequality `gvn`, and `α p ≤ α^k p^2 / 2`.
When `p < k` the hypothesis `2 ≤ α^(k-1) p` fails, because `E` is not all of `ZMod p` (`prime_gt`).
`cube_one` to `cube_five` unfold the cube sum into iterated multiplicative derivatives.
The first part of namespace `E142GVN` (`consEquiv`, `cube`, `cube_zero`, `cube_succ`, `Lam`, `lam_sq_le`, `gvn`,
`telescope`) is copied unchanged from this fleet's own proof of
`Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H2.R1.H1` (pull request #51957, file
`lanes/e142-fresh-a/final_R2H1R1H2R1_H1.lean`). The section `Lower` is new.
-/
namespace E142GVN
/-- `G × G^n ≃ G^(n+1)` by `Fin.cons`. -/
def consEquiv (n : ℕ) (β : Type*) : (β × (Fin n → β)) ≃ (Fin (n + 1) → β) where
  toFun q := Fin.cons q.1 q.2
  invFun f := (f 0, fun j => f j.succ)
  left_inv q := by
    refine Prod.ext ?_ ?_
    · simp
    · funext j
      simp
  right_inv f := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
section General
variable {p : ℕ} [Fact p.Prime]
/-- The (unnormalized) `U^n` cube sum. -/
noncomputable def cube (n : ℕ) (g : ZMod p → ℝ) : ℝ :=
  ∑ x : ZMod p, ∑ h : Fin n → ZMod p, ∏ ω : Fin n → Bool,
    g (x + ∑ j : Fin n, if ω j = true then h j else 0)
lemma cube_zero (g : ZMod p → ℝ) : cube 0 g = ∑ x : ZMod p, g x := by
  simp [cube]
lemma cube_succ (n : ℕ) (g : ZMod p → ℝ) :
    cube (n + 1) g = ∑ t : ZMod p, cube n (fun y => g y * g (y + t)) := by
  unfold cube
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have key : ∀ (t : ZMod p) (h : Fin n → ZMod p),
      ∏ ω : Fin (n + 1) → Bool,
        g (x + ∑ j : Fin (n + 1),
          if ω j = true then (Fin.cons t h : Fin (n + 1) → ZMod p) j else 0) =
      ∏ ω : Fin n → Bool,
        (g (x + ∑ j : Fin n, if ω j = true then h j else 0) *
          g (x + (∑ j : Fin n, if ω j = true then h j else 0) + t)) := by
    intro t h
    rw [← Equiv.prod_comp (consEquiv n Bool), Fintype.prod_prod_type, Fintype.prod_bool,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ω _ => ?_
    have e1 : ∀ b : Bool, ∑ j : Fin (n + 1),
        (if (consEquiv n Bool (b, ω)) j = true then (Fin.cons t h : Fin (n + 1) → ZMod p) j else 0) =
        (if b = true then t else 0) + ∑ j : Fin n, if ω j = true then h j else 0 := by
      intro b
      rw [Fin.sum_univ_succ]
      simp [consEquiv]
    rw [e1 true, e1 false]
    simp only [if_true, Bool.false_eq_true, if_false, zero_add]
    rw [mul_comm]
    congr 2
    abel
  rw [← Equiv.sum_comp (consEquiv n (ZMod p)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun h _ => ?_
  exact key t h
/-- The count along the forms `x + c d` (weight `g`) and `x + a i d` (weights `f i`, `i ∈ s`). -/
noncomputable def Lam {ι : Type*} (s : Finset ι) (a : ι → ZMod p) (c : ZMod p)
    (g : ZMod p → ℝ) (f : ι → ZMod p → ℝ) : ℝ :=
  ∑ x : ZMod p, ∑ d : ZMod p, g (x + c * d) * ∏ i ∈ s, f i (x + a i * d)
/-- One Cauchy-Schwarz step: remove the form `i0` and differentiate all the others. -/
lemma lam_sq_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ZMod p) (c : ZMod p)
    (g : ZMod p → ℝ) (f : ι → ZMod p → ℝ) (i0 : ι) (hi0 : i0 ∈ s)
    (hf : ∀ y, |f i0 y| ≤ 1) :
    (Lam s a c g f) ^ 2 ≤ (p : ℝ) * ∑ h : ZMod p,
      Lam (s.erase i0) (fun i => a i - a i0) (c - a i0)
        (fun y => g y * g (y + (c - a i0) * h))
        (fun i y => f i y * f i (y + (a i - a i0) * h)) := by
  obtain ⟨G, hG⟩ : ∃ G : ZMod p → ZMod p → ℝ, ∀ x d, G x d =
      g (x + (c - a i0) * d) * ∏ i ∈ s.erase i0, f i (x + (a i - a i0) * d) :=
    ⟨_, fun _ _ => rfl⟩
  have h1 : Lam s a c g f = ∑ x : ZMod p, f i0 x * ∑ d : ZMod p, G x d := by
    calc Lam s a c g f
        = ∑ d : ZMod p, ∑ x : ZMod p, g (x + c * d) * ∏ i ∈ s, f i (x + a i * d) := by
          unfold Lam
          exact Finset.sum_comm
      _ = ∑ d : ZMod p, ∑ x : ZMod p, f i0 x * G x d := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← Equiv.sum_comp (Equiv.subRight (a i0 * d))]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [Equiv.subRight_apply, hG]
          rw [← Finset.mul_prod_erase s _ hi0]
          have e1 : x - a i0 * d + c * d = x + (c - a i0) * d := by ring
          have e2 : x - a i0 * d + a i0 * d = x := by ring
          have e3 : ∀ i, x - a i0 * d + a i * d = x + (a i - a i0) * d := fun i => by ring
          simp only [e1, e2, e3]
          ring
      _ = ∑ x : ZMod p, f i0 x * ∑ d : ZMod p, G x d := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
  have h2 : (Lam s a c g f) ^ 2 ≤
      (∑ x : ZMod p, (f i0 x) ^ 2) * ∑ x : ZMod p, (∑ d : ZMod p, G x d) ^ 2 := by
    rw [h1]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h3 : ∑ x : ZMod p, (f i0 x) ^ 2 ≤ (p : ℝ) := by
    calc ∑ x : ZMod p, (f i0 x) ^ 2 ≤ ∑ _x : ZMod p, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ => by
            have h := abs_le.mp (hf x)
            nlinarith [h.1, h.2]
      _ = (p : ℝ) := by simp [ZMod.card]
  have h4 : ∑ x : ZMod p, (∑ d : ZMod p, G x d) ^ 2 = ∑ h : ZMod p,
      Lam (s.erase i0) (fun i => a i - a i0) (c - a i0)
        (fun y => g y * g (y + (c - a i0) * h))
        (fun i y => f i y * f i (y + (a i - a i0) * h)) := by
    unfold Lam
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sq, Finset.sum_mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Equiv.sum_comp (Equiv.addLeft d)]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [Equiv.coe_addLeft, hG]
    rw [Finset.prod_mul_distrib]
    have e1 : x + (c - a i0) * (d + h) = x + (c - a i0) * d + (c - a i0) * h := by ring
    have e3 : ∀ i, x + (a i - a i0) * (d + h) = x + (a i - a i0) * d + (a i - a i0) * h :=
      fun i => by ring
    simp only [e1, e3]
    ring
  have h5 : (0 : ℝ) ≤ ∑ x : ZMod p, (∑ d : ZMod p, G x d) ^ 2 :=
    Finset.sum_nonneg fun x _ => sq_nonneg _
  calc (Lam s a c g f) ^ 2
      ≤ (∑ x : ZMod p, (f i0 x) ^ 2) * ∑ x : ZMod p, (∑ d : ZMod p, G x d) ^ 2 := h2
    _ ≤ (p : ℝ) * ∑ x : ZMod p, (∑ d : ZMod p, G x d) ^ 2 := mul_le_mul_of_nonneg_right h3 h5
    _ = _ := by rw [h4]
/-- Generalized von Neumann: `n + 1` bounded weights on forms different from the form of `g`. -/
theorem gvn {ι : Type*} [DecidableEq ι] : ∀ (n : ℕ) (s : Finset ι), s.card = n + 1 →
    ∀ (a : ι → ZMod p) (c : ZMod p) (g : ZMod p → ℝ) (f : ι → ZMod p → ℝ),
      (∀ i ∈ s, ∀ y, |f i y| ≤ 1) → (∀ i ∈ s, a i ≠ c) →
      (|Lam s a c g f| / (p : ℝ) ^ 2) ^ (2 ^ (n + 1)) ≤
        cube (n + 1) g / (p : ℝ) ^ (n + 1 + 1) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  intro n
  induction n with
  | zero =>
    intro s hs a c g f hf hne
    obtain ⟨i0, hi0⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
    have hc' : c - a i0 ≠ 0 := sub_ne_zero.mpr (hne i0 hi0).symm
    have hcs := lam_sq_le s a c g f i0 hi0 (hf i0 hi0)
    have hempty : s.erase i0 = ∅ :=
      Finset.card_eq_zero.mp (by rw [Finset.card_erase_of_mem hi0]; omega)
    have hL : ∀ h : ZMod p, Lam (s.erase i0) (fun i => a i - a i0) (c - a i0)
        (fun y => g y * g (y + (c - a i0) * h))
        (fun i y => f i y * f i (y + (a i - a i0) * h)) =
        (p : ℝ) * ∑ y : ZMod p, g y * g (y + (c - a i0) * h) := by
      intro h
      unfold Lam
      rw [hempty, Finset.sum_comm]
      simp only [Finset.prod_empty, mul_one]
      have hd : ∀ d : ZMod p,
          ∑ x : ZMod p, g (x + (c - a i0) * d) * g (x + (c - a i0) * d + (c - a i0) * h) =
            ∑ y : ZMod p, g y * g (y + (c - a i0) * h) := fun d =>
        Equiv.sum_comp (Equiv.addRight ((c - a i0) * d)) (fun y => g y * g (y + (c - a i0) * h))
      simp only [hd, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hcube : cube 1 g = ∑ h : ZMod p, ∑ y : ZMod p, g y * g (y + (c - a i0) * h) := by
      rw [cube_succ]
      simp only [cube_zero]
      exact (Equiv.sum_comp (Equiv.mulLeft₀ (c - a i0) hc')
        (fun t => ∑ y : ZMod p, g y * g (y + t))).symm
    simp only [hL] at hcs
    rw [← Finset.mul_sum, ← hcube] at hcs
    have e2 : (2 : ℕ) ^ (0 + 1) = 2 := by norm_num
    rw [e2, div_pow, sq_abs, div_le_div_iff₀ (by positivity) (by positivity)]
    calc Lam s a c g f ^ 2 * (p : ℝ) ^ (0 + 1 + 1)
        ≤ ((p : ℝ) * ((p : ℝ) * cube 1 g)) * (p : ℝ) ^ (0 + 1 + 1) :=
          mul_le_mul_of_nonneg_right hcs (by positivity)
      _ = cube (0 + 1) g * ((p : ℝ) ^ 2) ^ 2 := by ring
  | succ n ih =>
    intro s hs a c g f hf hne
    obtain ⟨i0, hi0⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
    have hc' : c - a i0 ≠ 0 := sub_ne_zero.mpr (hne i0 hi0).symm
    have hcs := lam_sq_le s a c g f i0 hi0 (hf i0 hi0)
    obtain ⟨L, hLdef⟩ : ∃ L : ZMod p → ℝ, ∀ h, L h =
        Lam (s.erase i0) (fun i => a i - a i0) (c - a i0)
          (fun y => g y * g (y + (c - a i0) * h))
          (fun i y => f i y * f i (y + (a i - a i0) * h)) := ⟨_, fun _ => rfl⟩
    simp only [← hLdef] at hcs
    have hih : ∀ h : ZMod p, (|L h| / (p : ℝ) ^ 2) ^ (2 ^ (n + 1)) ≤
        cube (n + 1) (fun y => g y * g (y + (c - a i0) * h)) / (p : ℝ) ^ (n + 1 + 1) := by
      intro h
      rw [hLdef]
      refine ih (s.erase i0) (by rw [Finset.card_erase_of_mem hi0]; omega) _ _ _ _ ?_ ?_
      · intro i hi y
        have hi' := Finset.mem_of_mem_erase hi
        rw [abs_mul]
        exact mul_le_one₀ (hf i hi' y) (abs_nonneg _) (hf i hi' _)
      · intro i hi heq
        exact hne i (Finset.mem_of_mem_erase hi) (sub_left_injective heq)
    have hcube : cube (n + 1 + 1) g =
        ∑ h : ZMod p, cube (n + 1) (fun y => g y * g (y + (c - a i0) * h)) := by
      rw [cube_succ]
      exact (Equiv.sum_comp (Equiv.mulLeft₀ (c - a i0) hc')
        (fun t => cube (n + 1) (fun y => g y * g (y + t)))).symm
    have hw : ∑ _h : ZMod p, (1 / (p : ℝ)) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      field_simp
    have hJ := Real.pow_arith_mean_le_arith_mean_pow (Finset.univ : Finset (ZMod p))
      (fun _ => 1 / (p : ℝ)) (fun h => |L h| / (p : ℝ) ^ 2) (fun _ _ => by positivity) hw
      (fun _ _ => by positivity) (2 ^ (n + 1))
    have hbase : (|Lam s a c g f| / (p : ℝ) ^ 2) ^ 2 ≤
        ∑ h : ZMod p, 1 / (p : ℝ) * (|L h| / (p : ℝ) ^ 2) := by
      rw [div_pow, sq_abs, ← Finset.mul_sum, ← Finset.sum_div]
      have h5 : ∑ h : ZMod p, L h ≤ ∑ h : ZMod p, |L h| :=
        Finset.sum_le_sum fun h _ => le_abs_self _
      rw [div_le_iff₀ (by positivity)]
      calc Lam s a c g f ^ 2 ≤ (p : ℝ) * ∑ h : ZMod p, L h := hcs
        _ ≤ (p : ℝ) * ∑ h : ZMod p, |L h| := mul_le_mul_of_nonneg_left h5 hp0.le
        _ = 1 / (p : ℝ) * ((∑ h : ZMod p, |L h|) / (p : ℝ) ^ 2) * ((p : ℝ) ^ 2) ^ 2 := by
          field_simp
    calc (|Lam s a c g f| / (p : ℝ) ^ 2) ^ (2 ^ (n + 1 + 1))
        = ((|Lam s a c g f| / (p : ℝ) ^ 2) ^ 2) ^ (2 ^ (n + 1)) := by
          rw [← pow_mul]
          congr 1
          ring
      _ ≤ (∑ h : ZMod p, 1 / (p : ℝ) * (|L h| / (p : ℝ) ^ 2)) ^ (2 ^ (n + 1)) :=
          pow_le_pow_left₀ (by positivity) hbase _
      _ ≤ ∑ h : ZMod p, 1 / (p : ℝ) * (|L h| / (p : ℝ) ^ 2) ^ (2 ^ (n + 1)) := hJ
      _ ≤ ∑ h : ZMod p, 1 / (p : ℝ) *
            (cube (n + 1) (fun y => g y * g (y + (c - a i0) * h)) / (p : ℝ) ^ (n + 1 + 1)) :=
          Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hih h) (by positivity)
      _ = cube (n + 1 + 1) g / (p : ℝ) ^ (n + 1 + 1 + 1) := by
          rw [hcube, Finset.sum_div]
          refine Finset.sum_congr rfl fun h _ => ?_
          field_simp
          ring
end General
/-- Telescoping a difference of two products over `range k`. -/
lemma telescope (k : ℕ) (A B : ℕ → ℝ) :
    ∏ i ∈ Finset.range k, A i - ∏ i ∈ Finset.range k, B i =
      ∑ j ∈ Finset.range k, (A j - B j) *
        ∏ i ∈ (Finset.range k).erase j, (if i < j then A i else B i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ]
    have h1 : ∀ j ∈ Finset.range k, (A j - B j) *
        ∏ i ∈ (Finset.range (k + 1)).erase j, (if i < j then A i else B i) =
        ((A j - B j) * ∏ i ∈ (Finset.range k).erase j, (if i < j then A i else B i)) * B k := by
      intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      have hset : (Finset.range (k + 1)).erase j = insert k ((Finset.range k).erase j) := by
        ext i
        simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert]
        omega
      have hnot : k ∉ (Finset.range k).erase j := by simp
      rw [hset, Finset.prod_insert hnot, if_neg (by omega)]
      ring
    have h2 : ∏ i ∈ (Finset.range (k + 1)).erase k, (if i < k then A i else B i) =
        ∏ i ∈ Finset.range k, A i := by
      have hset : (Finset.range (k + 1)).erase k = Finset.range k := by
        ext i
        simp only [Finset.mem_erase, Finset.mem_range]
        omega
      rw [hset]
      exact Finset.prod_congr rfl fun i hi => if_pos (Finset.mem_range.mp hi)
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← ih, h2]
    ring
section Lower
variable {p : ℕ} [Fact p.Prime]
/-- A set with no nontrivial progression is not the whole group. -/
lemma card_le_pred (k : ℕ) (E : Finset (ZMod p))
    (hfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) :
    (E.card : ℝ) ≤ (p : ℝ) - 1 := by
  have hne : E ≠ Finset.univ := by
    rintro rfl
    exact hfree ⟨0, 1, one_ne_zero, fun i _ => Finset.mem_univ _⟩
  have hlt : E.card < (Finset.univ : Finset (ZMod p)).card :=
    Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
  rw [Finset.card_univ, ZMod.card] at hlt
  have h1 : (E.card : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hlt
  linarith
/-- The density hypothesis forces the prime to be larger than `P`. -/
lemma prime_gt (k m : ℕ) (E : Finset (ZMod p))
    (hfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E)
    (α : ℝ) (hα : α = (E.card : ℝ) / (p : ℝ)) (P : ℕ) (hP : 0 < P)
    (hnum : (1 - 1 / (P : ℝ)) ^ m * (P : ℝ) < 2) (h2 : 2 ≤ α ^ m * (p : ℝ)) : P < p := by
  by_contra hlt
  have hpP : p ≤ P := by omega
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpPr : (p : ℝ) ≤ P := by exact_mod_cast hpP
  have hc := card_le_pred k E hfree
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hα1 : α ≤ 1 - 1 / (P : ℝ) := by
    have h1 : α ≤ 1 - 1 / (p : ℝ) := by
      rw [hα, div_le_iff₀ hp0, sub_mul, one_mul, one_div, inv_mul_cancel₀ hp0.ne']
      exact hc
    have h3 : 1 / (P : ℝ) ≤ 1 / (p : ℝ) := one_div_le_one_div_of_le hp0 hpPr
    linarith
  have h3 : α ^ m ≤ (1 - 1 / (P : ℝ)) ^ m := pow_le_pow_left₀ hα0 hα1 m
  have h4 : α ^ m * (p : ℝ) ≤ (1 - 1 / (P : ℝ)) ^ m * (P : ℝ) :=
    mul_le_mul h3 hpPr hp0.le (le_trans (pow_nonneg hα0 m) h3)
  linarith
/-- The `U^(n+1)` cube sum of the balanced function of a set with no nontrivial progression of
length `n + 2` is large. -/
theorem cube_lower (n : ℕ) (hkp : n + 2 ≤ p) (E : Finset (ZMod p))
    (hfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < n + 2 → a + (i : ZMod p) * d ∈ E)
    (α : ℝ) (hα : α = (E.card : ℝ) / (p : ℝ))
    (h2 : 2 ≤ α ^ (n + 1) * (p : ℝ)) :
    (p : ℝ) ^ (n + 2) * (α ^ (n + 2) / (2 * ((n : ℝ) + 2))) ^ (2 ^ (n + 1)) ≤
      cube (n + 1) (fun x : ZMod p => (if x ∈ E then (1 : ℝ) else 0) - α) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hα1 : α ≤ 1 := by
    rw [hα, div_le_one hp0]
    have h := Finset.card_le_univ E
    rw [ZMod.card] at h
    exact_mod_cast h
  have hk0 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ZMod p → ZMod p → ℝ, ∀ j x d, F j x d =
      ((if x + (j : ZMod p) * d ∈ E then (1 : ℝ) else 0) - α) *
        ∏ i ∈ (Finset.range (n + 2)).erase j,
          (if i < j then (if x + (i : ZMod p) * d ∈ E then (1 : ℝ) else 0) else α) :=
    ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℕ → ℝ, ∀ j, L j =
      Lam ((Finset.range (n + 2)).erase j) (fun i : ℕ => (i : ZMod p)) (j : ZMod p)
        (fun x : ZMod p => (if x ∈ E then (1 : ℝ) else 0) - α)
        (fun (i : ℕ) (y : ZMod p) => if i < j then (if y ∈ E then (1 : ℝ) else 0) else α) :=
    ⟨_, fun _ => rfl⟩
  have hLF : ∀ j, L j = ∑ x : ZMod p, ∑ d : ZMod p, F j x d := by
    intro j
    rw [hL]
    unfold Lam
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => (hF j x d).symm
  -- the generalized von Neumann bound for each position
  have hgv : ∀ j ∈ Finset.range (n + 2), (|L j| / (p : ℝ) ^ 2) ^ (2 ^ (n + 1)) ≤
      cube (n + 1) (fun x : ZMod p => (if x ∈ E then (1 : ℝ) else 0) - α) / (p : ℝ) ^ (n + 1 + 1) := by
    intro j hj
    have hjn : j < n + 2 := Finset.mem_range.mp hj
    rw [hL]
    refine gvn n _ (by rw [Finset.card_erase_of_mem hj, Finset.card_range]; omega) _ _ _ _ ?_ ?_
    · intro i _ y
      split_ifs
      · rw [abs_one]
      · rw [abs_zero]; exact zero_le_one
      · rw [abs_of_nonneg hα0]; exact hα1
    · intro i hi hij
      have hi' := Finset.mem_erase.mp hi
      have hin : i < n + 2 := Finset.mem_range.mp hi'.2
      rw [ZMod.natCast_eq_natCast_iff'] at hij
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hij
      exact hi'.1 hij
  -- the progressions of `E` are the trivial ones
  have hT : ∑ x : ZMod p, ∑ d : ZMod p, ∏ i ∈ Finset.range (n + 2),
      (if x + (i : ZMod p) * d ∈ E then (1 : ℝ) else 0) ≤ α * (p : ℝ) := by
    have hx : ∀ x : ZMod p, ∑ d : ZMod p, ∏ i ∈ Finset.range (n + 2),
        (if x + (i : ZMod p) * d ∈ E then (1 : ℝ) else 0) ≤ (if x ∈ E then (1 : ℝ) else 0) := by
      intro x
      rw [Finset.sum_eq_single (0 : ZMod p)]
      · have h0 : ∏ i ∈ Finset.range (n + 2), (if x + (i : ZMod p) * 0 ∈ E then (1 : ℝ) else 0) =
            (if x ∈ E then (1 : ℝ) else 0) ^ (n + 2) := by
          simp [Finset.prod_const]
        rw [h0]
        split_ifs <;> simp
      · intro d _ hd
        by_contra hne
        apply hfree
        refine ⟨x, d, hd, fun i hi => ?_⟩
        by_contra hmem
        exact hne (Finset.prod_eq_zero (Finset.mem_range.mpr hi) (if_neg hmem))
      · intro h
        exact absurd (Finset.mem_univ _) h
    calc ∑ x : ZMod p, ∑ d : ZMod p, ∏ i ∈ Finset.range (n + 2),
          (if x + (i : ZMod p) * d ∈ E then (1 : ℝ) else 0)
        ≤ ∑ x : ZMod p, (if x ∈ E then (1 : ℝ) else 0) := Finset.sum_le_sum fun x _ => hx x
      _ = (E.card : ℝ) := by simp
      _ = α * (p : ℝ) := by rw [hα]; field_simp
  have hconst : ∑ _x : ZMod p, ∑ _d : ZMod p, ∏ _i ∈ Finset.range (n + 2), α =
      α ^ (n + 2) * (p : ℝ) ^ 2 := by
    simp only [Finset.prod_const, Finset.card_range, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul]
    ring
  -- telescoping
  have htel : (∑ x : ZMod p, ∑ d : ZMod p, ∏ i ∈ Finset.range (n + 2),
      (if x + (i : ZMod p) * d ∈ E then (1 : ℝ) else 0)) - α ^ (n + 2) * (p : ℝ) ^ 2 =
      ∑ j ∈ Finset.range (n + 2), L j := by
    have h1 : ∀ x d : ZMod p, (∏ i ∈ Finset.range (n + 2),
        (if x + (i : ZMod p) * d ∈ E then (1 : ℝ) else 0)) - ∏ _i ∈ Finset.range (n + 2), α =
        ∑ j ∈ Finset.range (n + 2), F j x d := by
      intro x d
      rw [telescope (n + 2) (fun i => if x + (i : ZMod p) * d ∈ E then (1 : ℝ) else 0) (fun _ => α)]
      exact Finset.sum_congr rfl fun j _ => (hF j x d).symm
    rw [← hconst, ← Finset.sum_sub_distrib]
    calc ∑ x : ZMod p, ((∑ d : ZMod p, ∏ i ∈ Finset.range (n + 2),
          (if x + (i : ZMod p) * d ∈ E then (1 : ℝ) else 0)) -
            ∑ _d : ZMod p, ∏ _i ∈ Finset.range (n + 2), α)
        = ∑ x : ZMod p, ∑ d : ZMod p, ∑ j ∈ Finset.range (n + 2), F j x d := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun d _ => h1 x d
      _ = ∑ x : ZMod p, ∑ j ∈ Finset.range (n + 2), ∑ d : ZMod p, F j x d :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ j ∈ Finset.range (n + 2), ∑ x : ZMod p, ∑ d : ZMod p, F j x d := Finset.sum_comm
      _ = ∑ j ∈ Finset.range (n + 2), L j := Finset.sum_congr rfl fun j _ => (hLF j).symm
  have hsumL : α ^ (n + 2) * (p : ℝ) ^ 2 - α * (p : ℝ) ≤ ∑ j ∈ Finset.range (n + 2), |L j| := by
    have h1 : -(∑ j ∈ Finset.range (n + 2), L j) ≤ ∑ j ∈ Finset.range (n + 2), |L j| := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun j _ => neg_le_abs (L j)
    linarith
  have h3 : 2 * (α * (p : ℝ)) ≤ α ^ (n + 2) * (p : ℝ) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left h2 (mul_nonneg hα0 hp0.le)
    calc 2 * (α * (p : ℝ)) = α * (p : ℝ) * 2 := by ring
      _ ≤ α * (p : ℝ) * (α ^ (n + 1) * (p : ℝ)) := h
      _ = α ^ (n + 2) * (p : ℝ) ^ 2 := by ring
  obtain ⟨j, hj, hjL⟩ : ∃ j ∈ Finset.range (n + 2),
      (α ^ (n + 2) * (p : ℝ) ^ 2 - α * (p : ℝ)) / ((n : ℝ) + 2) ≤ |L j| := by
    apply Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.mpr (by omega))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have e : ((n + 2 : ℕ) : ℝ) * ((α ^ (n + 2) * (p : ℝ) ^ 2 - α * (p : ℝ)) / ((n : ℝ) + 2)) =
        α ^ (n + 2) * (p : ℝ) ^ 2 - α * (p : ℝ) := by
      push_cast
      field_simp
    rw [e]
    exact hsumL
  have hle : α ^ (n + 2) / (2 * ((n : ℝ) + 2)) ≤ |L j| / (p : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have h4 : α ^ (n + 2) / (2 * ((n : ℝ) + 2)) * (p : ℝ) ^ 2 ≤
        (α ^ (n + 2) * (p : ℝ) ^ 2 - α * (p : ℝ)) / ((n : ℝ) + 2) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hk0]
      nlinarith
    exact h4.trans hjL
  have h0 : 0 ≤ α ^ (n + 2) / (2 * ((n : ℝ) + 2)) := by positivity
  have hpow := pow_le_pow_left₀ h0 hle (2 ^ (n + 1))
  have hfin := hpow.trans (hgv j hj)
  rw [le_div_iff₀ (by positivity)] at hfin
  calc (p : ℝ) ^ (n + 2) * (α ^ (n + 2) / (2 * ((n : ℝ) + 2))) ^ (2 ^ (n + 1))
      = (α ^ (n + 2) / (2 * ((n : ℝ) + 2))) ^ (2 ^ (n + 1)) * (p : ℝ) ^ (n + 1 + 1) := by ring
    _ ≤ _ := hfin
/-- The multiplicative derivative. -/
def dif (t : ZMod p) (g : ZMod p → ℝ) : ZMod p → ℝ := fun y => g y * g (y + t)
lemma cube_one (g : ZMod p → ℝ) : cube 1 g = ∑ t₁ : ZMod p, ∑ x : ZMod p, dif t₁ g x := by
  rw [show cube 1 g = ∑ t : ZMod p, cube 0 (fun y => g y * g (y + t)) from cube_succ 0 g]
  exact Finset.sum_congr rfl fun t _ => cube_zero _
lemma cube_two (g : ZMod p → ℝ) :
    cube 2 g = ∑ t₁ : ZMod p, ∑ t₂ : ZMod p, ∑ x : ZMod p, dif t₂ (dif t₁ g) x := by
  rw [show cube 2 g = ∑ t : ZMod p, cube 1 (fun y => g y * g (y + t)) from cube_succ 1 g]
  exact Finset.sum_congr rfl fun t _ => cube_one _
lemma cube_three (g : ZMod p → ℝ) :
    cube 3 g = ∑ t₁ : ZMod p, ∑ t₂ : ZMod p, ∑ t₃ : ZMod p, ∑ x : ZMod p,
      dif t₃ (dif t₂ (dif t₁ g)) x := by
  rw [show cube 3 g = ∑ t : ZMod p, cube 2 (fun y => g y * g (y + t)) from cube_succ 2 g]
  exact Finset.sum_congr rfl fun t _ => cube_two _
/-- `k = 4`: the `U^3` sum in the order `x, h₁, h₂, h₃`. -/
theorem u3_lower (E : Finset (ZMod p))
    (hfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E)
    (α : ℝ) (hα : α = (E.card : ℝ) / (p : ℝ)) (f : ZMod p → ℝ)
    (hf : f = fun x => (if x ∈ E then (1 : ℝ) else 0) - α)
    (h2 : 2 ≤ α ^ 3 * (p : ℝ)) :
    (p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 ≤
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
  have hp4 : 4 ≤ p := prime_gt 4 3 E hfree α hα 3 (by norm_num) (by norm_num) h2
  have key := cube_lower 2 hp4 E hfree α hα h2
  rw [← hf] at key
  have e : cube 3 f = ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
    rw [cube_three]
    calc ∑ t₁ : ZMod p, ∑ t₂ : ZMod p, ∑ t₃ : ZMod p, ∑ x : ZMod p, dif t₃ (dif t₂ (dif t₁ f)) x
        = ∑ t₁ : ZMod p, ∑ t₂ : ZMod p, ∑ x : ZMod p, ∑ t₃ : ZMod p, dif t₃ (dif t₂ (dif t₁ f)) x :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ t₁ : ZMod p, ∑ x : ZMod p, ∑ t₂ : ZMod p, ∑ t₃ : ZMod p, dif t₃ (dif t₂ (dif t₁ f)) x :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x : ZMod p, ∑ t₁ : ZMod p, ∑ t₂ : ZMod p, ∑ t₃ : ZMod p, dif t₃ (dif t₂ (dif t₁ f)) x :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h₁ _ =>
            Finset.sum_congr rfl fun h₂ _ => Finset.sum_congr rfl fun h₃ _ => ?_
          simp only [dif]
          ring_nf
  rw [← e]
  calc (p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8
      = (p : ℝ) ^ (2 + 2) * (α ^ (2 + 2) / (2 * (((2 : ℕ) : ℝ) + 2))) ^ (2 ^ (2 + 1)) := by norm_num
    _ ≤ cube 3 f := key
end Lower
end E142GVN
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R2_H1_R2.H1 := by
  intro p _ E hfree α f h2
  exact E142GVN.u3_lower E hfree α rfl f rfl h2