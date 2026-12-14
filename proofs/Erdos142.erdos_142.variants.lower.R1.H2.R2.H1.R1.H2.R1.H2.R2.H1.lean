import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R1_H2_R2

open Finset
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
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have key : ∀ (t : ZMod p) (h : Fin n → ZMod p),
      ∏ ω : Fin (n + 1) → Bool,
        g (x + ∑ j : Fin (n + 1),
          if ω j = true then (Fin.cons t h : Fin (n + 1) → ZMod p) j else 0) =
      ∏ ω : Fin n → Bool,
        (g (x + ∑ j : Fin n, if ω j = true then h j else 0) *
          g (x + (∑ j : Fin n, if ω j = true then h j else 0) + t)) := by
    intro t h
    rw [← Equiv.prod_comp (consEquiv n Bool), Fintype.prod_prod_type, Fintype.prod_bool,
      ← prod_mul_distrib]
    refine prod_congr rfl fun ω _ => ?_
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
  refine sum_congr rfl fun t _ => sum_congr rfl fun h _ => ?_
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
          exact sum_comm
      _ = ∑ d : ZMod p, ∑ x : ZMod p, f i0 x * G x d := by
          refine sum_congr rfl fun d _ => ?_
          rw [← Equiv.sum_comp (Equiv.subRight (a i0 * d))]
          refine sum_congr rfl fun x _ => ?_
          simp only [Equiv.subRight_apply, hG]
          rw [← mul_prod_erase s _ hi0]
          have e1 : x - a i0 * d + c * d = x + (c - a i0) * d := by ring
          have e2 : x - a i0 * d + a i0 * d = x := by ring
          have e3 : ∀ i, x - a i0 * d + a i * d = x + (a i - a i0) * d := fun i => by ring
          simp only [e1, e2, e3]
          ring
      _ = ∑ x : ZMod p, f i0 x * ∑ d : ZMod p, G x d := by
          rw [sum_comm]
          refine sum_congr rfl fun x _ => ?_
          rw [mul_sum]
  have h2 : (Lam s a c g f) ^ 2 ≤
      (∑ x : ZMod p, (f i0 x) ^ 2) * ∑ x : ZMod p, (∑ d : ZMod p, G x d) ^ 2 := by
    rw [h1]
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  have h3 : ∑ x : ZMod p, (f i0 x) ^ 2 ≤ (p : ℝ) := by
    calc ∑ x : ZMod p, (f i0 x) ^ 2 ≤ ∑ _x : ZMod p, (1 : ℝ) :=
          sum_le_sum fun x _ => by
            have h := abs_le.mp (hf x)
            nlinarith [h.1, h.2]
      _ = (p : ℝ) := by simp [ZMod.card]
  have h4 : ∑ x : ZMod p, (∑ d : ZMod p, G x d) ^ 2 = ∑ h : ZMod p,
      Lam (s.erase i0) (fun i => a i - a i0) (c - a i0)
        (fun y => g y * g (y + (c - a i0) * h))
        (fun i y => f i y * f i (y + (a i - a i0) * h)) := by
    unfold Lam
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sq, sum_mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [← Equiv.sum_comp (Equiv.addLeft d)]
    refine sum_congr rfl fun h _ => ?_
    simp only [Equiv.coe_addLeft, hG]
    rw [prod_mul_distrib]
    have e1 : x + (c - a i0) * (d + h) = x + (c - a i0) * d + (c - a i0) * h := by ring
    have e3 : ∀ i, x + (a i - a i0) * (d + h) = x + (a i - a i0) * d + (a i - a i0) * h :=
      fun i => by ring
    simp only [e1, e3]
    ring
  have h5 : (0 : ℝ) ≤ ∑ x : ZMod p, (∑ d : ZMod p, G x d) ^ 2 :=
    sum_nonneg fun x _ => sq_nonneg _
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
    obtain ⟨i0, hi0⟩ : s.Nonempty := card_pos.mp (by omega)
    have hc' : c - a i0 ≠ 0 := sub_ne_zero.mpr (hne i0 hi0).symm
    have hcs := lam_sq_le s a c g f i0 hi0 (hf i0 hi0)
    have hempty : s.erase i0 = ∅ :=
      card_eq_zero.mp (by rw [card_erase_of_mem hi0]; omega)
    have hL : ∀ h : ZMod p, Lam (s.erase i0) (fun i => a i - a i0) (c - a i0)
        (fun y => g y * g (y + (c - a i0) * h))
        (fun i y => f i y * f i (y + (a i - a i0) * h)) =
        (p : ℝ) * ∑ y : ZMod p, g y * g (y + (c - a i0) * h) := by
      intro h
      unfold Lam
      rw [hempty, sum_comm]
      simp only [prod_empty, mul_one]
      have hd : ∀ d : ZMod p,
          ∑ x : ZMod p, g (x + (c - a i0) * d) * g (x + (c - a i0) * d + (c - a i0) * h) =
            ∑ y : ZMod p, g y * g (y + (c - a i0) * h) := fun d =>
        Equiv.sum_comp (Equiv.addRight ((c - a i0) * d)) (fun y => g y * g (y + (c - a i0) * h))
      simp only [hd, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    have hcube : cube 1 g = ∑ h : ZMod p, ∑ y : ZMod p, g y * g (y + (c - a i0) * h) := by
      rw [cube_succ]
      simp only [cube_zero]
      exact (Equiv.sum_comp (Equiv.mulLeft₀ (c - a i0) hc')
        (fun t => ∑ y : ZMod p, g y * g (y + t))).symm
    simp only [hL] at hcs
    rw [← mul_sum, ← hcube] at hcs
    have e2 : (2 : ℕ) ^ (0 + 1) = 2 := by norm_num
    rw [e2, div_pow, sq_abs, div_le_div_iff₀ (by positivity) (by positivity)]
    calc Lam s a c g f ^ 2 * (p : ℝ) ^ (0 + 1 + 1)
        ≤ ((p : ℝ) * ((p : ℝ) * cube 1 g)) * (p : ℝ) ^ (0 + 1 + 1) :=
          mul_le_mul_of_nonneg_right hcs (by positivity)
      _ = cube (0 + 1) g * ((p : ℝ) ^ 2) ^ 2 := by ring
  | succ n ih =>
    intro s hs a c g f hf hne
    obtain ⟨i0, hi0⟩ : s.Nonempty := card_pos.mp (by omega)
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
      refine ih (s.erase i0) (by rw [card_erase_of_mem hi0]; omega) _ _ _ _ ?_ ?_
      · intro i hi y
        have hi' := mem_of_mem_erase hi
        rw [abs_mul]
        exact mul_le_one₀ (hf i hi' y) (abs_nonneg _) (hf i hi' _)
      · intro i hi heq
        exact hne i (mem_of_mem_erase hi) (sub_left_injective heq)
    have hcube : cube (n + 1 + 1) g =
        ∑ h : ZMod p, cube (n + 1) (fun y => g y * g (y + (c - a i0) * h)) := by
      rw [cube_succ]
      exact (Equiv.sum_comp (Equiv.mulLeft₀ (c - a i0) hc')
        (fun t => cube (n + 1) (fun y => g y * g (y + t)))).symm
    have hw : ∑ _h : ZMod p, (1 / (p : ℝ)) = 1 := by
      rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
      field_simp
    have hJ := Real.pow_arith_mean_le_arith_mean_pow (univ : Finset (ZMod p))
      (fun _ => 1 / (p : ℝ)) (fun h => |L h| / (p : ℝ) ^ 2) (fun _ _ => by positivity) hw
      (fun _ _ => by positivity) (2 ^ (n + 1))
    have hbase : (|Lam s a c g f| / (p : ℝ) ^ 2) ^ 2 ≤
        ∑ h : ZMod p, 1 / (p : ℝ) * (|L h| / (p : ℝ) ^ 2) := by
      rw [div_pow, sq_abs, ← mul_sum, ← sum_div]
      have h5 : ∑ h : ZMod p, L h ≤ ∑ h : ZMod p, |L h| :=
        sum_le_sum fun h _ => le_abs_self _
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
          sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hih h) (by positivity)
      _ = cube (n + 1 + 1) g / (p : ℝ) ^ (n + 1 + 1 + 1) := by
          rw [hcube, sum_div]
          refine sum_congr rfl fun h _ => ?_
          field_simp
          ring

end General

/-- Telescoping a difference of two products over `range k`. -/
lemma telescope (k : ℕ) (A B : ℕ → ℝ) :
    ∏ i ∈ range k, A i - ∏ i ∈ range k, B i =
      ∑ j ∈ range k, (A j - B j) *
        ∏ i ∈ (range k).erase j, (if i < j then A i else B i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, prod_range_succ, sum_range_succ]
    have h1 : ∀ j ∈ range k, (A j - B j) *
        ∏ i ∈ (range (k + 1)).erase j, (if i < j then A i else B i) =
        ((A j - B j) * ∏ i ∈ (range k).erase j, (if i < j then A i else B i)) * B k := by
      intro j hj
      have hjk : j < k := mem_range.mp hj
      have hset : (range (k + 1)).erase j = insert k ((range k).erase j) := by
        ext i
        simp only [mem_erase, mem_range, mem_insert]
        omega
      have hnot : k ∉ (range k).erase j := by simp
      rw [hset, prod_insert hnot, if_neg (by omega)]
      ring
    have h2 : ∏ i ∈ (range (k + 1)).erase k, (if i < k then A i else B i) =
        ∏ i ∈ range k, A i := by
      have hset : (range (k + 1)).erase k = range k := by
        ext i
        simp only [mem_erase, mem_range]
        omega
      rw [hset]
      exact prod_congr rfl fun i hi => if_pos (mem_range.mp hi)
    rw [sum_congr rfl h1, ← sum_mul, ← ih, h2]
    ring


section Lower

variable {p : ℕ} [Fact p.Prime]

/-- A set with no nontrivial progression is not the whole group. -/
lemma card_le_pred (k : ℕ) (E : Finset (ZMod p))
    (hfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) :
    (E.card : ℝ) ≤ (p : ℝ) - 1 := by
  have hne : E ≠ univ := by
    rintro rfl
    exact hfree ⟨0, 1, one_ne_zero, fun i _ => mem_univ _⟩
  have hlt : E.card < (univ : Finset (ZMod p)).card :=
    card_lt_card (ssubset_univ_iff.mpr hne)
  rw [card_univ, ZMod.card] at hlt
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
    have h := card_le_univ E
    rw [ZMod.card] at h
    exact_mod_cast h
  have hk0 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ZMod p → ZMod p → ℝ, ∀ j x d, F j x d =
      ((if x + (j : ZMod p) * d ∈ E then (1 : ℝ) else 0) - α) *
        ∏ i ∈ (range (n + 2)).erase j,
          (if i < j then (if x + (i : ZMod p) * d ∈ E then (1 : ℝ) else 0) else α) :=
    ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℕ → ℝ, ∀ j, L j =
      Lam ((range (n + 2)).erase j) (fun i : ℕ => (i : ZMod p)) (j : ZMod p)
        (fun x : ZMod p => (if x ∈ E then (1 : ℝ) else 0) - α)
        (fun (i : ℕ) (y : ZMod p) => if i < j then (if y ∈ E then (1 : ℝ) else 0) else α) :=
    ⟨_, fun _ => rfl⟩
  have hLF : ∀ j, L j = ∑ x : ZMod p, ∑ d : ZMod p, F j x d := by
    intro j
    rw [hL]
    unfold Lam
    exact sum_congr rfl fun x _ => sum_congr rfl fun d _ => (hF j x d).symm
  -- the generalized von Neumann bound for each position
  have hgv : ∀ j ∈ range (n + 2), (|L j| / (p : ℝ) ^ 2) ^ (2 ^ (n + 1)) ≤
      cube (n + 1) (fun x : ZMod p => (if x ∈ E then (1 : ℝ) else 0) - α) / (p : ℝ) ^ (n + 1 + 1) := by
    intro j hj
    have hjn : j < n + 2 := mem_range.mp hj
    rw [hL]
    refine gvn n _ (by rw [card_erase_of_mem hj, card_range]; omega) _ _ _ _ ?_ ?_
    · intro i _ y
      split_ifs
      · rw [abs_one]
      · rw [abs_zero]; exact zero_le_one
      · rw [abs_of_nonneg hα0]; exact hα1
    · intro i hi hij
      have hi' := mem_erase.mp hi
      have hin : i < n + 2 := mem_range.mp hi'.2
      rw [ZMod.natCast_eq_natCast_iff'] at hij
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hij
      exact hi'.1 hij
  -- the progressions of `E` are the trivial ones
  have hT : ∑ x : ZMod p, ∑ d : ZMod p, ∏ i ∈ range (n + 2),
      (if x + (i : ZMod p) * d ∈ E then (1 : ℝ) else 0) ≤ α * (p : ℝ) := by
    have hx : ∀ x : ZMod p, ∑ d : ZMod p, ∏ i ∈ range (n + 2),
        (if x + (i : ZMod p) * d ∈ E then (1 : ℝ) else 0) ≤ (if x ∈ E then (1 : ℝ) else 0) := by
      intro x
      rw [sum_eq_single (0 : ZMod p)]
      · have h0 : ∏ i ∈ range (n + 2), (if x + (i : ZMod p) * 0 ∈ E then (1 : ℝ) else 0) =
            (if x ∈ E then (1 : ℝ) else 0) ^ (n + 2) := by
          simp [prod_const]
        rw [h0]
        split_ifs <;> simp
      · intro d _ hd
        by_contra hne
        apply hfree
        refine ⟨x, d, hd, fun i hi => ?_⟩
        by_contra hmem
        exact hne (prod_eq_zero (mem_range.mpr hi) (if_neg hmem))
      · intro h
        exact absurd (mem_univ _) h
    calc ∑ x : ZMod p, ∑ d : ZMod p, ∏ i ∈ range (n + 2),
          (if x + (i : ZMod p) * d ∈ E then (1 : ℝ) else 0)
        ≤ ∑ x : ZMod p, (if x ∈ E then (1 : ℝ) else 0) := sum_le_sum fun x _ => hx x
      _ = (E.card : ℝ) := by simp
      _ = α * (p : ℝ) := by rw [hα]; field_simp
  have hconst : ∑ _x : ZMod p, ∑ _d : ZMod p, ∏ _i ∈ range (n + 2), α =
      α ^ (n + 2) * (p : ℝ) ^ 2 := by
    simp only [prod_const, card_range, sum_const, card_univ, ZMod.card,
      nsmul_eq_mul]
    ring
  -- telescoping
  have htel : (∑ x : ZMod p, ∑ d : ZMod p, ∏ i ∈ range (n + 2),
      (if x + (i : ZMod p) * d ∈ E then (1 : ℝ) else 0)) - α ^ (n + 2) * (p : ℝ) ^ 2 =
      ∑ j ∈ range (n + 2), L j := by
    have h1 : ∀ x d : ZMod p, (∏ i ∈ range (n + 2),
        (if x + (i : ZMod p) * d ∈ E then (1 : ℝ) else 0)) - ∏ _i ∈ range (n + 2), α =
        ∑ j ∈ range (n + 2), F j x d := by
      intro x d
      rw [telescope (n + 2) (fun i => if x + (i : ZMod p) * d ∈ E then (1 : ℝ) else 0) (fun _ => α)]
      exact sum_congr rfl fun j _ => (hF j x d).symm
    rw [← hconst, ← sum_sub_distrib]
    calc ∑ x : ZMod p, ((∑ d : ZMod p, ∏ i ∈ range (n + 2),
          (if x + (i : ZMod p) * d ∈ E then (1 : ℝ) else 0)) -
            ∑ _d : ZMod p, ∏ _i ∈ range (n + 2), α)
        = ∑ x : ZMod p, ∑ d : ZMod p, ∑ j ∈ range (n + 2), F j x d := by
          refine sum_congr rfl fun x _ => ?_
          rw [← sum_sub_distrib]
          exact sum_congr rfl fun d _ => h1 x d
      _ = ∑ x : ZMod p, ∑ j ∈ range (n + 2), ∑ d : ZMod p, F j x d :=
          sum_congr rfl fun x _ => sum_comm
      _ = ∑ j ∈ range (n + 2), ∑ x : ZMod p, ∑ d : ZMod p, F j x d := sum_comm
      _ = ∑ j ∈ range (n + 2), L j := sum_congr rfl fun j _ => (hLF j).symm
  have hsumL : α ^ (n + 2) * (p : ℝ) ^ 2 - α * (p : ℝ) ≤ ∑ j ∈ range (n + 2), |L j| := by
    have h1 : -(∑ j ∈ range (n + 2), L j) ≤ ∑ j ∈ range (n + 2), |L j| := by
      rw [← sum_neg_distrib]
      exact sum_le_sum fun j _ => neg_le_abs (L j)
    linarith
  have h3 : 2 * (α * (p : ℝ)) ≤ α ^ (n + 2) * (p : ℝ) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left h2 (mul_nonneg hα0 hp0.le)
    calc 2 * (α * (p : ℝ)) = α * (p : ℝ) * 2 := by ring
      _ ≤ α * (p : ℝ) * (α ^ (n + 1) * (p : ℝ)) := h
      _ = α ^ (n + 2) * (p : ℝ) ^ 2 := by ring
  obtain ⟨j, hj, hjL⟩ : ∃ j ∈ range (n + 2),
      (α ^ (n + 2) * (p : ℝ) ^ 2 - α * (p : ℝ)) / ((n : ℝ) + 2) ≤ |L j| := by
    apply exists_le_of_sum_le (nonempty_range_iff.mpr (by omega))
    rw [sum_const, card_range, nsmul_eq_mul]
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
  exact sum_congr rfl fun t _ => cube_zero _

lemma cube_two (g : ZMod p → ℝ) :
    cube 2 g = ∑ t₁ : ZMod p, ∑ t₂ : ZMod p, ∑ x : ZMod p, dif t₂ (dif t₁ g) x := by
  rw [show cube 2 g = ∑ t : ZMod p, cube 1 (fun y => g y * g (y + t)) from cube_succ 1 g]
  exact sum_congr rfl fun t _ => cube_one _

lemma cube_three (g : ZMod p → ℝ) :
    cube 3 g = ∑ t₁ : ZMod p, ∑ t₂ : ZMod p, ∑ t₃ : ZMod p, ∑ x : ZMod p,
      dif t₃ (dif t₂ (dif t₁ g)) x := by
  rw [show cube 3 g = ∑ t : ZMod p, cube 2 (fun y => g y * g (y + t)) from cube_succ 2 g]
  exact sum_congr rfl fun t _ => cube_two _

lemma cube_four (g : ZMod p → ℝ) :
    cube 4 g = ∑ t₁ : ZMod p, ∑ t₂ : ZMod p, ∑ t₃ : ZMod p, ∑ t₄ : ZMod p, ∑ x : ZMod p,
      dif t₄ (dif t₃ (dif t₂ (dif t₁ g))) x := by
  rw [show cube 4 g = ∑ t : ZMod p, cube 3 (fun y => g y * g (y + t)) from cube_succ 3 g]
  exact sum_congr rfl fun t _ => cube_three _


lemma cube_five (g : ZMod p → ℝ) :
    cube 5 g = ∑ t₁ : ZMod p, ∑ t₂ : ZMod p, ∑ t₃ : ZMod p, ∑ t₄ : ZMod p, ∑ t₅ : ZMod p,
      ∑ x : ZMod p, dif t₅ (dif t₄ (dif t₃ (dif t₂ (dif t₁ g)))) x := by
  rw [show cube 5 g = ∑ t : ZMod p, cube 4 (fun y => g y * g (y + t)) from cube_succ 4 g]
  exact sum_congr rfl fun t _ => cube_four _

theorem u5_lower (E : Finset (ZMod p))
    (hfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 6 → a + (i : ZMod p) * d ∈ E)
    (α : ℝ) (hα : α = (E.card : ℝ) / (p : ℝ)) (f : ZMod p → ℝ)
    (hf : f = fun x => (if x ∈ E then (1 : ℝ) else 0) - α)
    (h2 : 2 ≤ α ^ 5 * (p : ℝ)) :
    (p : ℝ) ^ 6 * (α ^ 6 / 12) ^ 32 ≤
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ h₅ : ZMod p, ∑ x : ZMod p,
        dif h₅ (dif h₄ (dif h₃ (dif h₂ (dif h₁ f)))) x := by
  have hp6 : 6 ≤ p := prime_gt 6 5 E hfree α hα 5 (by norm_num) (by norm_num) h2
  have key := cube_lower 4 hp6 E hfree α hα h2
  rw [← hf] at key
  rw [← cube_five]
  calc (p : ℝ) ^ 6 * (α ^ 6 / 12) ^ 32
      = (p : ℝ) ^ (4 + 2) * (α ^ (4 + 2) / (2 * (((4 : ℕ) : ℝ) + 2))) ^ (2 ^ (4 + 1)) := by norm_num
    _ ≤ cube 5 f := key


end Lower
end E142GVN

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R1_H2_R2.H1 := by
  intro p _ E hfree α f g1 g2 g3 g4 h2
  exact E142GVN.u5_lower E hfree α rfl f rfl h2
