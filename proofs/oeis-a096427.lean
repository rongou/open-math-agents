import OMAStatements.S_oeis_a096427

-- Problem: A096427, C = 1 / (sqrt(2) * G) with Gauss's constant G = 1 / agm(1, sqrt 2).
-- The theta-function lemmas (through `hasSum_r2` and `J_theta_eq_pi`) are those of the merged
-- proof of oeis-a004405 (by @sobrien032): J(a, b) = Integral dt / sqrt((t^2+a^2)(t^2+b^2)) is
-- invariant under the AGM step and satisfies J(theta_3^2, theta_4^2) = Pi at q = e^-pi. Squeezing
-- J between Pi / a_n and Pi / b_n along Mathlib's AGM sequences gives J(a, b) = Pi / agm(a, b),
-- hence agm(theta_3^2, theta_4^2) = 1, and theta_3^2 = sqrt 2 * theta_4^2 gives C = 1 / theta_3^2.
-- The same lemmas give theta_4(e^-pi) = Sum_n e^(-pi (n+1/2)^2), and the majorant argument of
-- that proof, run with theta_3^2 in place of theta_3^4, sums 1 / theta_3^2.

namespace NeonProof

open MeasureTheory Filter Topology

/- Part 1: Theta functions and algebraic/modular identities -/

def sgn (n : ℤ) : ℝ := if n % 2 = 0 then 1 else -1

lemma sgn_add (m n : ℤ) : sgn (m + n) = sgn m * sgn n := by
  unfold sgn
  split_ifs <;> first | omega | norm_num

lemma sgn_sub (m n : ℤ) : sgn (m - n) = sgn m * sgn n := by
  unfold sgn
  split_ifs <;> first | omega | norm_num

lemma sgn_neg (n : ℤ) : sgn (-n) = sgn n := by
  unfold sgn
  split_ifs <;> first | omega | norm_num

lemma sgn_two_mul (k : ℤ) : sgn (2 * k) = 1 := by
  unfold sgn
  split_ifs <;> first | omega | norm_num

lemma sgn_two_mul_add_one (k : ℤ) : sgn (2 * k + 1) = -1 := by
  unfold sgn
  split_ifs <;> first | omega | norm_num

lemma sgn_zero : sgn 0 = 1 := by
  simp [sgn]

lemma abs_sgn (n : ℤ) : |sgn n| = 1 := by
  unfold sgn
  split_ifs <;> norm_num

lemma sgn_le_one (n : ℤ) : sgn n ≤ 1 := by
  unfold sgn
  split_ifs <;> norm_num

noncomputable def θ3 (q : ℝ) : ℝ := ∑' n : ℤ, q ^ (n.natAbs ^ 2)

noncomputable def θ4 (q : ℝ) : ℝ := ∑' n : ℤ, sgn n * q ^ (n.natAbs ^ 2)

noncomputable def θodd (q : ℝ) : ℝ := ∑' n : ℤ, q ^ ((2 * n + 1).natAbs ^ 2)

def intPairEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun
    | Sum.inl (j, k) => (j + k, j - k)
    | Sum.inr (j, k) => (j + k + 1, j - k)
  invFun p :=
    if (p.1 + p.2) % 2 = 0 then
      Sum.inl ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
    else
      Sum.inr ((p.1 + p.2 - 1) / 2, (p.1 - p.2 - 1) / 2)
  left_inv x := by
    rcases x with ⟨j, k⟩ | ⟨j, k⟩ <;> simp only <;> split_ifs <;>
      first | (congr 1; ext <;> omega) | omega
  right_inv p := by
    rcases p with ⟨m, n⟩
    simp only
    split_ifs <;> dsimp <;> ext <;> omega

def intParityEquiv : ℤ ⊕ ℤ ≃ ℤ where
  toFun
    | Sum.inl k => 2 * k
    | Sum.inr k => 2 * k + 1
  invFun n :=
    if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr ((n - 1) / 2)
  left_inv x := by
    rcases x with k | k <;> simp only <;> split_ifs <;>
      first | omega | (congr 1; omega)
  right_inv n := by
    simp only
    split_ifs <;> dsimp <;> omega

def intZeroPosNegEquiv : Unit ⊕ (ℕ ⊕ ℕ) ≃ ℤ where
  toFun
    | Sum.inl () => 0
    | Sum.inr (Sum.inl k) => (k : ℤ) + 1
    | Sum.inr (Sum.inr k) => -((k : ℤ) + 1)
  invFun n :=
    if n = 0 then Sum.inl ()
    else if 0 < n then Sum.inr (Sum.inl (n.natAbs - 1))
    else Sum.inr (Sum.inr (n.natAbs - 1))
  left_inv x := by
    rcases x with ⟨⟩ | (k | k) <;> simp only <;> split_ifs <;>
      first | rfl | omega
  right_inv n := by
    simp only
    split_ifs <;> dsimp <;> omega

lemma natAbs_sq_even_pair (j k : ℤ) :
    (j + k).natAbs ^ 2 + (j - k).natAbs ^ 2 = 2 * (j.natAbs ^ 2 + k.natAbs ^ 2) := by
  zify
  simp only [sq_abs]
  ring

lemma natAbs_sq_odd_pair (j k : ℤ) :
    2 * ((j + k + 1).natAbs ^ 2 + (j - k).natAbs ^ 2) =
      (2 * j + 1).natAbs ^ 2 + (2 * k + 1).natAbs ^ 2 := by
  zify
  simp only [sq_abs]
  ring

lemma natAbs_sq_two_mul (k : ℤ) : (2 * k).natAbs ^ 2 = 4 * k.natAbs ^ 2 := by
  zify
  simp only [sq_abs]
  ring

lemma summable_pow_natAbs {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℤ => q ^ n.natAbs) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simpa using summable_geometric_of_lt_one hq0 hq1
  · simpa using summable_geometric_of_lt_one hq0 hq1

lemma summable_theta3 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℤ => q ^ (n.natAbs ^ 2)) := by
  refine Summable.of_nonneg_of_le (fun n => pow_nonneg hq0 _) (fun n => ?_)
    (summable_pow_natAbs hq0 hq1)
  exact pow_le_pow_of_le_one hq0 hq1.le (Nat.le_self_pow (by decide) n.natAbs)

lemma summable_norm_theta3 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℤ => ‖q ^ (n.natAbs ^ 2)‖) := by
  simpa [Real.norm_eq_abs, abs_of_nonneg hq0] using summable_theta3 hq0 hq1

lemma summable_norm_theta4 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℤ => ‖sgn n * q ^ (n.natAbs ^ 2)‖) := by
  have h : (fun n : ℤ => ‖sgn n * q ^ (n.natAbs ^ 2)‖) = fun n : ℤ => q ^ (n.natAbs ^ 2) := by
    ext n
    rw [Real.norm_eq_abs, abs_mul, abs_sgn, one_mul, abs_of_nonneg (pow_nonneg hq0 _)]
  rw [h]
  exact summable_theta3 hq0 hq1

lemma summable_theta4 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℤ => sgn n * q ^ (n.natAbs ^ 2)) :=
  (summable_norm_theta4 hq0 hq1).of_norm

lemma summable_thetaodd {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℤ => q ^ ((2 * n + 1).natAbs ^ 2)) := by
  refine Summable.of_nonneg_of_le (fun n => pow_nonneg hq0 _) (fun n => ?_)
    (summable_pow_natAbs hq0 hq1)
  have hle : n.natAbs ≤ (2 * n + 1).natAbs ^ 2 := by
    have h1 : n.natAbs ≤ (2 * n + 1).natAbs := by omega
    exact h1.trans (Nat.le_self_pow (by decide) _)
  exact pow_le_pow_of_le_one hq0 hq1.le hle

lemma summable_norm_thetaodd {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℤ => ‖q ^ ((2 * n + 1).natAbs ^ 2)‖) := by
  simpa [Real.norm_eq_abs, abs_of_nonneg hq0] using summable_thetaodd hq0 hq1

lemma tsum_sum_equiv {α β γ : Type*} (e : α ⊕ β ≃ γ) {f : γ → ℝ} (hf : Summable f) :
    ∑' c : γ, f c = (∑' a : α, f (e (Sum.inl a))) + (∑' b : β, f (e (Sum.inr b))) := by
  rw [← e.tsum_eq f]
  have hf' : Summable (fun x : α ⊕ β => f (e x)) := e.summable_iff.2 hf
  have hL : Summable (fun a : α => f (e (Sum.inl a))) := hf'.comp_injective Sum.inl_injective
  have hR : Summable (fun b : β => f (e (Sum.inr b))) := hf'.comp_injective Sum.inr_injective
  let gL : α ⊕ β → ℝ := fun x => match x with | Sum.inl a => f (e (Sum.inl a)) | Sum.inr _ => 0
  let gR : α ⊕ β → ℝ := fun x => match x with | Sum.inl _ => 0 | Sum.inr b => f (e (Sum.inr b))
  have hgL : HasSum gL (∑' a : α, f (e (Sum.inl a))) := by
    refine (Sum.inl_injective.hasSum_iff ?_).1 hL.hasSum
    rintro (a | b) hx
    · exact absurd ⟨a, rfl⟩ hx
    · rfl
  have hgR : HasSum gR (∑' b : β, f (e (Sum.inr b))) := by
    refine (Sum.inr_injective.hasSum_iff ?_).1 hR.hasSum
    rintro (a | b) hx
    · rfl
    · exact absurd ⟨b, rfl⟩ hx
  have hadd : HasSum (fun x : α ⊕ β => f (e x))
      ((∑' a : α, f (e (Sum.inl a))) + (∑' b : β, f (e (Sum.inr b)))) := by
    have heq : (fun x : α ⊕ β => f (e x)) = fun x => gL x + gR x := by
      ext (a | b) <;> simp [gL, gR]
    rw [heq]
    exact hgL.add hgR
  exact hadd.tsum_eq

lemma tsum_int_of_even {f : ℤ → ℝ} (hf : Summable f) (heven : ∀ n, f (-n) = f n) :
    ∑' n : ℤ, f n = f 0 + 2 * ∑' k : ℕ, f ((k : ℤ) + 1) := by
  rw [tsum_sum_equiv intZeroPosNegEquiv hf]
  have hf' : Summable (fun x : Unit ⊕ (ℕ ⊕ ℕ) => f (intZeroPosNegEquiv x)) :=
    intZeroPosNegEquiv.summable_iff.2 hf
  have hsum_in : Summable (fun x : ℕ ⊕ ℕ => f (intZeroPosNegEquiv (Sum.inr x))) :=
    hf'.comp_injective Sum.inr_injective
  have h0 : ∑' u : Unit, f (intZeroPosNegEquiv (Sum.inl u)) = f 0 := by
    rw [tsum_fintype]
    simp [intZeroPosNegEquiv]
  rw [h0, tsum_sum_equiv (Equiv.refl (ℕ ⊕ ℕ)) hsum_in]
  have hEq : (fun k : ℕ => f (intZeroPosNegEquiv (Sum.inr (Equiv.refl (ℕ ⊕ ℕ) (Sum.inr k))))) =
      fun k : ℕ => f ((k : ℤ) + 1) := by
    ext k
    change f (-((k : ℤ) + 1)) = f ((k : ℤ) + 1)
    exact heven _
  have hEqL : (fun k : ℕ => f (intZeroPosNegEquiv (Sum.inr (Equiv.refl (ℕ ⊕ ℕ) (Sum.inl k))))) =
      fun k : ℕ => f ((k : ℤ) + 1) := rfl
  rw [hEq, hEqL]
  ring

lemma θ3_eq_one_add_two_tsum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    θ3 q = 1 + 2 * ∑' k : ℕ, q ^ ((k + 1) ^ 2) := by
  unfold θ3
  rw [tsum_int_of_even (summable_theta3 hq0 hq1) (fun n => by simp)]
  simp only [Int.natAbs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, pow_zero]
  have h : (fun k : ℕ => q ^ (((k : ℤ) + 1).natAbs ^ 2)) = fun k : ℕ => q ^ ((k + 1) ^ 2) := by
    ext k
    have hk : ((k : ℤ) + 1).natAbs = k + 1 := by omega
    rw [hk]
  rw [h]

lemma θ4_eq_one_add_two_tsum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    θ4 q = 1 + 2 * ∑' k : ℕ, sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2) := by
  unfold θ4
  rw [tsum_int_of_even (summable_theta4 hq0 hq1) (fun n => by simp [sgn_neg])]
  simp only [sgn_zero, Int.natAbs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    pow_zero, mul_one]
  have h : (fun k : ℕ => sgn ((k : ℤ) + 1) * q ^ (((k : ℤ) + 1).natAbs ^ 2)) =
      fun k : ℕ => sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2) := by
    ext k
    have hk : ((k : ℤ) + 1).natAbs = k + 1 := by omega
    rw [hk]
  rw [h]

lemma tsum_pow_succ_le_geom {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑' k : ℕ, q ^ ((k + 1) ^ 2) ≤ q / (1 - q) := by
  have hgeom : Summable (fun k : ℕ => q * q ^ k) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left q
  have hsq : Summable (fun k : ℕ => q ^ ((k + 1) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun k => pow_nonneg hq0 _) (fun k => ?_) hgeom
    rw [← pow_succ']
    exact pow_le_pow_of_le_one hq0 hq1.le (Nat.le_self_pow (by decide) (k + 1))
  calc ∑' k : ℕ, q ^ ((k + 1) ^ 2)
      ≤ ∑' k : ℕ, q * q ^ k := by
        refine hsq.tsum_le_tsum (fun k => ?_) hgeom
        rw [← pow_succ']
        exact pow_le_pow_of_le_one hq0 hq1.le (Nat.le_self_pow (by decide) (k + 1))
    _ = q * ∑' k : ℕ, q ^ k := tsum_mul_left
    _ = q * (1 - q)⁻¹ := by rw [tsum_geometric_of_lt_one hq0 hq1]
    _ = q / (1 - q) := by ring

lemma one_le_θ3 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : 1 ≤ θ3 q := by
  rw [θ3_eq_one_add_two_tsum hq0 hq1]
  have hnn : 0 ≤ ∑' k : ℕ, q ^ ((k + 1) ^ 2) :=
    tsum_nonneg (fun k => pow_nonneg hq0 _)
  linarith

lemma θ3_le_bound {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    θ3 q ≤ 1 + 2 * (q / (1 - q)) := by
  rw [θ3_eq_one_add_two_tsum hq0 hq1]
  linarith [tsum_pow_succ_le_geom hq0 hq1]

lemma θ4_le_θ3 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : θ4 q ≤ θ3 q := by
  unfold θ4 θ3
  refine (summable_theta4 hq0 hq1).tsum_le_tsum (fun n => ?_) (summable_theta3 hq0 hq1)
  nlinarith [sgn_le_one n, pow_nonneg hq0 (n.natAbs ^ 2)]

lemma abs_θ4_sub_one_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    |θ4 q - 1| ≤ 2 * (q / (1 - q)) := by
  rw [θ4_eq_one_add_two_tsum hq0 hq1]
  have h1 : 1 + 2 * ∑' k : ℕ, sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2) - 1 =
      2 * ∑' k : ℕ, sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2) := by ring
  rw [h1, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hsq : Summable (fun k : ℕ => q ^ ((k + 1) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun k => pow_nonneg hq0 _) (fun k => ?_)
      ((summable_geometric_of_lt_one hq0 hq1).mul_left q)
    rw [← pow_succ']
    exact pow_le_pow_of_le_one hq0 hq1.le (Nat.le_self_pow (by decide) (k + 1))
  have hnorm : Summable (fun k : ℕ => ‖sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2)‖) := by
    have heq : (fun k : ℕ => ‖sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2)‖) =
        fun k : ℕ => q ^ ((k + 1) ^ 2) := by
      ext k
      rw [Real.norm_eq_abs, abs_mul, abs_sgn, one_mul, abs_of_nonneg (pow_nonneg hq0 _)]
    rw [heq]
    exact hsq
  have habs : |∑' k : ℕ, sgn ((k : ℤ) + 1) * q ^ ((k + 1) ^ 2)| ≤
      ∑' k : ℕ, q ^ ((k + 1) ^ 2) := by
    have hle := norm_tsum_le_tsum_norm hnorm
    rw [Real.norm_eq_abs] at hle
    refine hle.trans_eq ?_
    congr 1
    ext k
    rw [Real.norm_eq_abs, abs_mul, abs_sgn, one_mul, abs_of_nonneg (pow_nonneg hq0 _)]
  linarith [tsum_pow_succ_le_geom hq0 hq1]

lemma θ4_pos_of_lt_third {q : ℝ} (hq0 : 0 ≤ q) (hq3 : q < 1 / 3) : 0 < θ4 q := by
  have hq1 : q < 1 := by linarith
  have h := (abs_le.1 (abs_θ4_sub_one_le hq0 hq1)).1
  have hfrac : 2 * (q / (1 - q)) < 1 := by
    rw [mul_div_assoc', div_lt_one (by linarith)]
    linarith
  linarith

lemma tsum_prod_split {F : ℤ × ℤ → ℝ} (hF : Summable F) :
    ∑' p : ℤ × ℤ, F p =
      (∑' p : ℤ × ℤ, F (p.1 + p.2, p.1 - p.2)) +
      (∑' p : ℤ × ℤ, F (p.1 + p.2 + 1, p.1 - p.2)) :=
  tsum_sum_equiv intPairEquiv hF

lemma summable_prod_theta3 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun p : ℤ × ℤ => q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)) := by
  have h := (summable_theta3 hq0 hq1).mul_of_nonneg (summable_theta3 hq0 hq1)
    (fun _ => pow_nonneg hq0 _) (fun _ => pow_nonneg hq0 _)
  simpa [pow_add] using h

lemma summable_prod_theta4 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun p : ℤ × ℤ => sgn (p.1 + p.2) * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)) := by
  refine Summable.of_norm ?_
  have heq : (fun p : ℤ × ℤ => ‖sgn (p.1 + p.2) * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)‖) =
      fun p : ℤ × ℤ => q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
    ext p
    rw [Real.norm_eq_abs, abs_mul, abs_sgn, one_mul, abs_of_nonneg (pow_nonneg hq0 _)]
  rw [heq]
  exact summable_prod_theta3 hq0 hq1

lemma θ3_sq_eq_tsum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    θ3 q ^ 2 = ∑' p : ℤ × ℤ, q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
  rw [sq, θ3, tsum_mul_tsum_of_summable_norm (summable_norm_theta3 hq0 hq1)
    (summable_norm_theta3 hq0 hq1)]
  congr 1; ext p; rw [pow_add]

lemma θ4_sq_eq_tsum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    θ4 q ^ 2 = ∑' p : ℤ × ℤ, sgn (p.1 + p.2) * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
  rw [sq, θ4, tsum_mul_tsum_of_summable_norm (summable_norm_theta4 hq0 hq1)
    (summable_norm_theta4 hq0 hq1)]
  congr 1; ext p; rw [sgn_add, pow_add]; ring

lemma θodd_sq_eq_tsum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    θodd q ^ 2 = ∑' p : ℤ × ℤ, q ^ ((2 * p.1 + 1).natAbs ^ 2 + (2 * p.2 + 1).natAbs ^ 2) := by
  rw [sq, θodd, tsum_mul_tsum_of_summable_norm (summable_norm_thetaodd hq0 hq1)
    (summable_norm_thetaodd hq0 hq1)]
  congr 1; ext p; rw [pow_add]

lemma θ3_sq_add_θ4_sq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    θ3 q ^ 2 + θ4 q ^ 2 = 2 * θ3 (q ^ 2) ^ 2 := by
  rw [θ3_sq_eq_tsum hq0 hq1, θ4_sq_eq_tsum hq0 hq1]
  rw [← (summable_prod_theta3 hq0 hq1).tsum_add (summable_prod_theta4 hq0 hq1)]
  have hsum : Summable (fun p : ℤ × ℤ =>
      q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) +
      sgn (p.1 + p.2) * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)) :=
    (summable_prod_theta3 hq0 hq1).add (summable_prod_theta4 hq0 hq1)
  rw [tsum_prod_split hsum]
  have hodd : (fun p : ℤ × ℤ =>
      q ^ ((p.1 + p.2 + 1).natAbs ^ 2 + (p.1 - p.2).natAbs ^ 2) +
      sgn (p.1 + p.2 + 1 + (p.1 - p.2)) *
        q ^ ((p.1 + p.2 + 1).natAbs ^ 2 + (p.1 - p.2).natAbs ^ 2)) = fun _ => 0 := by
    ext ⟨j, k⟩
    have h2 : j + k + 1 + (j - k) = 2 * j + 1 := by ring
    rw [h2, sgn_two_mul_add_one]
    ring
  rw [hodd, tsum_zero, add_zero]
  have hq20 : 0 ≤ q ^ 2 := sq_nonneg q
  have hq21 : q ^ 2 < 1 := by nlinarith
  rw [θ3_sq_eq_tsum hq20 hq21, ← tsum_mul_left]
  congr 1
  ext ⟨j, k⟩
  have h2 : j + k + (j - k) = 2 * j := by ring
  rw [h2, sgn_two_mul, natAbs_sq_even_pair, pow_mul]
  ring

lemma θ3_sq_sub_θ4_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    θ3 (r ^ 2) ^ 2 - θ4 (r ^ 2) ^ 2 = 2 * θodd r ^ 2 := by
  have hq0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hq1 : r ^ 2 < 1 := by nlinarith
  rw [θ3_sq_eq_tsum hq0 hq1, θ4_sq_eq_tsum hq0 hq1]
  rw [← (summable_prod_theta3 hq0 hq1).tsum_sub (summable_prod_theta4 hq0 hq1)]
  have hsum : Summable (fun p : ℤ × ℤ =>
      (r ^ 2) ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) -
      sgn (p.1 + p.2) * (r ^ 2) ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)) :=
    (summable_prod_theta3 hq0 hq1).sub (summable_prod_theta4 hq0 hq1)
  rw [tsum_prod_split hsum]
  have heven : (fun p : ℤ × ℤ =>
      (r ^ 2) ^ ((p.1 + p.2).natAbs ^ 2 + (p.1 - p.2).natAbs ^ 2) -
      sgn (p.1 + p.2 + (p.1 - p.2)) *
        (r ^ 2) ^ ((p.1 + p.2).natAbs ^ 2 + (p.1 - p.2).natAbs ^ 2)) = fun _ => 0 := by
    ext ⟨j, k⟩
    have h2 : j + k + (j - k) = 2 * j := by ring
    rw [h2, sgn_two_mul]
    ring
  rw [heven, tsum_zero, zero_add, θodd_sq_eq_tsum hr0 hr1, ← tsum_mul_left]
  congr 1
  ext ⟨j, k⟩
  have h2 : j + k + 1 + (j - k) = 2 * j + 1 := by ring
  rw [h2, sgn_two_mul_add_one, ← pow_mul, natAbs_sq_odd_pair]
  ring

lemma θ3_mul_θ4 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    θ3 q * θ4 q = θ4 (q ^ 2) ^ 2 := by
  have h1 : θ3 q * θ4 q =
      ∑' p : ℤ × ℤ, sgn p.2 * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
    rw [θ3, θ4, tsum_mul_tsum_of_summable_norm (summable_norm_theta3 hq0 hq1)
      (summable_norm_theta4 hq0 hq1)]
    congr 1; ext p; rw [pow_add]; ring
  have h2 : θ4 q * θ3 q =
      ∑' p : ℤ × ℤ, sgn p.1 * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
    rw [θ4, θ3, tsum_mul_tsum_of_summable_norm (summable_norm_theta4 hq0 hq1)
      (summable_norm_theta3 hq0 hq1)]
    congr 1; ext p; rw [pow_add]; ring
  have hs1 : Summable (fun p : ℤ × ℤ => sgn p.2 * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)) := by
    refine Summable.of_norm ?_
    have heq : (fun p : ℤ × ℤ => ‖sgn p.2 * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)‖) =
        fun p : ℤ × ℤ => q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
      ext p
      rw [Real.norm_eq_abs, abs_mul, abs_sgn, one_mul, abs_of_nonneg (pow_nonneg hq0 _)]
    rw [heq]; exact summable_prod_theta3 hq0 hq1
  have hs2 : Summable (fun p : ℤ × ℤ => sgn p.1 * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)) := by
    refine Summable.of_norm ?_
    have heq : (fun p : ℤ × ℤ => ‖sgn p.1 * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)‖) =
        fun p : ℤ × ℤ => q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
      ext p
      rw [Real.norm_eq_abs, abs_mul, abs_sgn, one_mul, abs_of_nonneg (pow_nonneg hq0 _)]
    rw [heq]; exact summable_prod_theta3 hq0 hq1
  have hdouble : 2 * (θ3 q * θ4 q) = 2 * θ4 (q ^ 2) ^ 2 := by
    have hadd : 2 * (θ3 q * θ4 q) = θ3 q * θ4 q + θ4 q * θ3 q := by ring
    rw [hadd, h1, h2, ← hs1.tsum_add hs2, tsum_prod_split (hs1.add hs2)]
    have hodd : (fun p : ℤ × ℤ =>
        sgn (p.1 - p.2) * q ^ ((p.1 + p.2 + 1).natAbs ^ 2 + (p.1 - p.2).natAbs ^ 2) +
        sgn (p.1 + p.2 + 1) * q ^ ((p.1 + p.2 + 1).natAbs ^ 2 + (p.1 - p.2).natAbs ^ 2)) =
        fun _ => 0 := by
      ext ⟨j, k⟩
      have hsgn : sgn (j + k + 1) = -sgn (j - k) := by
        rw [sgn_add, sgn_add, sgn_sub]
        have : sgn 1 = -1 := by simp [sgn]
        rw [this]; ring
      rw [hsgn]; ring
    rw [hodd, tsum_zero, add_zero]
    have hq20 : 0 ≤ q ^ 2 := sq_nonneg q
    have hq21 : q ^ 2 < 1 := by nlinarith
    rw [θ4_sq_eq_tsum hq20 hq21, ← tsum_mul_left]
    congr 1
    ext ⟨j, k⟩
    rw [sgn_sub, sgn_add, natAbs_sq_even_pair, pow_mul]
    ring
  linarith

lemma θ3_split_parity {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    θ3 r = θ3 (r ^ 4) + θodd r := by
  unfold θ3 θodd
  rw [tsum_sum_equiv intParityEquiv (summable_theta3 hr0 hr1)]
  congr 1
  congr 1
  ext k
  change r ^ ((2 * k).natAbs ^ 2) = (r ^ 4) ^ (k.natAbs ^ 2)
  rw [natAbs_sq_two_mul, pow_mul]

lemma θ3_add_θ4 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    θ3 q + θ4 q = 2 * θ3 (q ^ 4) := by
  unfold θ3 θ4
  rw [← (summable_theta3 hq0 hq1).tsum_add (summable_theta4 hq0 hq1)]
  have hsum : Summable (fun n : ℤ => q ^ (n.natAbs ^ 2) + sgn n * q ^ (n.natAbs ^ 2)) :=
    (summable_theta3 hq0 hq1).add (summable_theta4 hq0 hq1)
  rw [tsum_sum_equiv intParityEquiv hsum]
  have hodd : (fun k : ℤ =>
      q ^ ((intParityEquiv (Sum.inr k)).natAbs ^ 2) +
        sgn (intParityEquiv (Sum.inr k)) * q ^ ((intParityEquiv (Sum.inr k)).natAbs ^ 2)) =
      fun _ => 0 := by
    ext k
    change q ^ ((2 * k + 1).natAbs ^ 2) + sgn (2 * k + 1) * q ^ ((2 * k + 1).natAbs ^ 2) = 0
    rw [sgn_two_mul_add_one]; ring
  rw [hodd, tsum_zero, add_zero, ← tsum_mul_left]
  congr 1
  ext k
  change q ^ ((2 * k).natAbs ^ 2) + sgn (2 * k) * q ^ ((2 * k).natAbs ^ 2) =
    2 * (q ^ 4) ^ (k.natAbs ^ 2)
  rw [sgn_two_mul, natAbs_sq_two_mul, pow_mul]
  ring

lemma θ3_exp_eq_tsum (a : ℝ) :
    θ3 (Real.exp (-Real.pi * a)) = ∑' n : ℤ, Real.exp (-Real.pi * a * (n : ℝ) ^ 2) := by
  unfold θ3
  congr 1
  ext n
  rw [← Real.exp_nat_mul]
  congr 1
  have hn : ((n.natAbs ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by
    rw [Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  rw [hn]
  ring

lemma exp_neg_pi_lt_inv_twenty : Real.exp (-Real.pi) < 1 / 20 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have he : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : (20 : ℝ) < Real.exp 3 := by
    have heq : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [heq]
    nlinarith [sq_nonneg (Real.exp 1 - 2.718)]
  have hlt : (20 : ℝ) < Real.exp Real.pi := h3.trans (Real.exp_lt_exp.2 hpi)
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  simpa using hlt

lemma θ3_exp_neg_pi_sq_eq_sqrt_two_mul_θ4 :
    θ3 (Real.exp (-Real.pi)) ^ 2 = Real.sqrt 2 * θ4 (Real.exp (-Real.pi)) ^ 2 := by
  set r := Real.exp (-Real.pi / 4)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith [Real.pi_pos]
  have hr4 : r ^ 4 = Real.exp (-Real.pi) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hr16 : (r ^ 4) ^ 4 = Real.exp (-Real.pi * 4) := by
    rw [← pow_mul, ← Real.exp_nat_mul]; congr 1; ring
  have hmod : 2 * θ3 ((r ^ 4) ^ 4) = θ3 r := by
    rw [hr16, θ3_exp_eq_tsum 4]
    have h := Real.tsum_exp_neg_mul_int_sq (by norm_num : (0 : ℝ) < 4)
    rw [h]
    have h4half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [← Real.sqrt_eq_rpow]
      norm_num
    rw [h4half]
    have hrec : ∑' n : ℤ, Real.exp (-Real.pi / 4 * (n : ℝ) ^ 2) = θ3 r := by
      have hr_eq : r = Real.exp (-Real.pi * (1 / 4)) := by
        simp only [r]; congr 1; ring
      rw [hr_eq, θ3_exp_eq_tsum (1 / 4)]
      congr 1; ext n; congr 1; ring
    rw [hrec]
    ring
  have h4eq_odd : θ4 (Real.exp (-Real.pi)) = θodd r := by
    have hsplit := θ3_split_parity hr0 hr1
    have hq40 : 0 ≤ r ^ 4 := pow_nonneg hr0 4
    have hq41 : r ^ 4 < 1 := by
      rw [hr4, Real.exp_lt_one_iff]; linarith [Real.pi_pos]
    have hadd := θ3_add_θ4 hq40 hq41
    rw [hr4] at hsplit hadd hmod
    linarith
  have hq0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hq1 : r ^ 2 < 1 := by nlinarith
  have hsum := θ3_sq_add_θ4_sq hq0 hq1
  have hdiff := θ3_sq_sub_θ4_sq hr0 hr1
  have hprod := θ3_mul_θ4 hq0 hq1
  have hq2 : (r ^ 2) ^ 2 = Real.exp (-Real.pi) := by rw [← pow_mul]; exact hr4
  rw [hq2] at hsum hprod
  set A := θ3 (r ^ 2) ^ 2
  set B := θ4 (r ^ 2) ^ 2
  have hAB : (θ4 (Real.exp (-Real.pi)) ^ 2) ^ 2 = A * B := by
    rw [← hprod]; ring
  have hdiff2 : (θ4 (Real.exp (-Real.pi)) ^ 2) ^ 2 = ((A - B) / 2) ^ 2 := by
    rw [h4eq_odd]
    have : θodd r ^ 2 = (A - B) / 2 := by linarith
    rw [this]
  have hsq : (θ3 (Real.exp (-Real.pi)) ^ 2) ^ 2 =
      (Real.sqrt 2 * θ4 (Real.exp (-Real.pi)) ^ 2) ^ 2 := by
    have hA_plus_B : θ3 (Real.exp (-Real.pi)) ^ 2 = (A + B) / 2 := by linarith
    rw [hA_plus_B, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h4AB : ((A - B) / 2) ^ 2 = A * B := by linarith
    have halg : ((A + B) / 2) ^ 2 = ((A - B) / 2) ^ 2 + A * B := by ring
    linarith
  have hnonneg1 : 0 ≤ θ3 (Real.exp (-Real.pi)) ^ 2 := sq_nonneg _
  have hnonneg2 : 0 ≤ Real.sqrt 2 * θ4 (Real.exp (-Real.pi)) ^ 2 :=
    mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  exact (sq_eq_sq₀ hnonneg1 hnonneg2).1 hsq

/- Part 2: AGM integral and evaluation via the Beta/Gamma integral -/

noncomputable def J (a b : ℝ) : ℝ :=
  ∫ t : ℝ, (Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)))⁻¹

lemma integrable_inv_sq_add_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => (t ^ 2 + c ^ 2)⁻¹) := by
  have h1 : Integrable (fun t : ℝ => (1 + (c⁻¹ * t) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hc.ne')
  have h2 := h1.const_mul (c ^ 2)⁻¹
  refine h2.congr (ae_of_all _ fun t => ?_)
  field_simp [hc.ne']
  ring

lemma integrable_J {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun t : ℝ => (Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)))⁻¹) := by
  set c := min a b
  have hc : 0 < c := lt_min ha hb
  have hca : c ≤ a := min_le_left a b
  have hcb : c ≤ b := min_le_right a b
  refine (integrable_inv_sq_add_sq hc).mono' ?_ (ae_of_all _ fun t => ?_)
  · refine Continuous.aestronglyMeasurable ?_
    refine Continuous.inv₀ ?_ (fun t => ?_)
    · fun_prop
    · exact (Real.sqrt_pos.2 (by positivity)).ne'
  · rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    have hle : (t ^ 2 + c ^ 2) ^ 2 ≤ (t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2) := by
      have ha2 : c ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith) hca
      have hb2 : c ^ 2 ≤ b ^ 2 := sq_le_sq' (by linarith) hcb
      nlinarith [sq_nonneg t]
    have hsqrt : t ^ 2 + c ^ 2 ≤ Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ t ^ 2 + c ^ 2)]
      exact Real.sqrt_le_sqrt hle
    exact inv_anti₀ (by positivity) hsqrt

lemma J_self {c : ℝ} (hc : 0 < c) : J c c = Real.pi / c := by
  unfold J
  have heq : (fun t : ℝ => (Real.sqrt ((t ^ 2 + c ^ 2) * (t ^ 2 + c ^ 2)))⁻¹) =
      fun t : ℝ => (c ^ 2)⁻¹ * (1 + (c⁻¹ * t) ^ 2)⁻¹ := by
    ext t
    rw [Real.sqrt_mul_self (by positivity : (0 : ℝ) ≤ t ^ 2 + c ^ 2)]
    field_simp [hc.ne']
    ring
  rw [heq, integral_const_mul]
  rw [Measure.integral_comp_mul_left (fun y : ℝ => (1 + y ^ 2)⁻¹) c⁻¹]
  rw [inv_inv, smul_eq_mul, abs_of_pos hc, integral_univ_inv_one_add_sq]
  field_simp [hc.ne']

lemma J_mono_left {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) : J a a ≤ J a b := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  unfold J
  refine integral_mono (integrable_J ha ha) (integrable_J ha hb) (fun t => ?_)
  have h1 : (t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2) ≤ (t ^ 2 + a ^ 2) * (t ^ 2 + a ^ 2) := by
    have hb2 : b ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith) hba
    nlinarith [sq_nonneg t, sq_nonneg a]
  exact inv_anti₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt h1)

lemma J_mono_right {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) : J a b ≤ J b b := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  unfold J
  refine integral_mono (integrable_J ha hb) (integrable_J hb hb) (fun t => ?_)
  have h1 : (t ^ 2 + b ^ 2) * (t ^ 2 + b ^ 2) ≤ (t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2) := by
    have hb2 : b ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith) hba
    nlinarith [sq_nonneg t, sq_nonneg b]
  exact inv_anti₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt h1)

lemma integral_even_eq_two_mul_Ioi {f : ℝ → ℝ} (hf : Integrable f) (heven : ∀ t, f (-t) = f t) :
    ∫ t : ℝ, f t = 2 * ∫ t in Set.Ioi (0 : ℝ), f t := by
  rw [← integral_add_compl measurableSet_Ioi hf]
  rw [Set.compl_Ioi, ← setIntegral_congr_set Iio_ae_eq_Iic]
  have himg : (fun x : ℝ => -x) '' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
    constructor
    · rintro ⟨x, hx, rfl⟩; linarith
    · intro hy; exact ⟨-y, by linarith, neg_neg y⟩
  have hneg : ∫ t in Set.Iio (0 : ℝ), f t = ∫ t in Set.Ioi (0 : ℝ), f t := by
    rw [← himg]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    simp [heven t]
  rw [hneg]
  ring

lemma J_agm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    J a b = J ((a + b) / 2) (Real.sqrt (a * b)) := by
  have ha1 : 0 < (a + b) / 2 := by positivity
  have hb1 : 0 < Real.sqrt (a * b) := Real.sqrt_pos.2 (by positivity)
  set φ : ℝ → ℝ := fun t => (t - a * b * t⁻¹) / 2
  set φ' : ℝ → ℝ := fun t => (1 + a * b * (t ^ 2)⁻¹) / 2
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (φ' t) (Set.Ioi 0) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hd : HasDerivAt φ ((1 - a * b * -(t ^ 2)⁻¹) / 2) t :=
      ((hasDerivAt_id t).sub ((hasDerivAt_inv ht0).const_mul (a * b))).div_const 2
    have hEq : (1 - a * b * -(t ^ 2)⁻¹) / 2 = φ' t := by simp only [φ']; ring
    rw [hEq] at hd
    exact hd.hasDerivWithinAt
  have hinj : Set.InjOn φ (Set.Ioi 0) := by
    have hmono : StrictMonoOn φ (Set.Ioi 0) := by
      intro x hx y hy hxy
      simp only [φ]
      have hinv : y⁻¹ < x⁻¹ := inv_strictAnti₀ hx hxy
      have hmul : a * b * y⁻¹ < a * b * x⁻¹ := mul_lt_mul_of_pos_left hinv (by positivity)
      linarith
    exact hmono.injOn
  have himg : φ '' Set.Ioi (0 : ℝ) = Set.univ := by
    refine Set.eq_univ_iff_forall.2 fun u => ?_
    set s := Real.sqrt (u ^ 2 + a * b)
    have hs2 : s ^ 2 = u ^ 2 + a * b := Real.sq_sqrt (by positivity)
    have habs : |u| < s := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith [mul_pos ha hb])
    have ht_pos : 0 < u + s := by linarith [neg_le_abs u]
    refine ⟨u + s, ht_pos, ?_⟩
    simp only [φ]
    have hprod : (u + s) * (s - u) = a * b := by nlinarith
    have hinv : a * b * (u + s)⁻¹ = s - u := by
      field_simp [ht_pos.ne']
      linarith
    rw [hinv]
    ring
  have hJ1 : J ((a + b) / 2) (Real.sqrt (a * b)) =
      ∫ t in Set.Ioi (0 : ℝ), |φ' t| •
        (Real.sqrt ((φ t ^ 2 + ((a + b) / 2) ^ 2) *
          (φ t ^ 2 + Real.sqrt (a * b) ^ 2)))⁻¹ := by
    unfold J
    rw [← setIntegral_univ, ← himg]
    exact integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj _
  rw [hJ1]
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), |φ' t| •
      (Real.sqrt ((φ t ^ 2 + ((a + b) / 2) ^ 2) *
        (φ t ^ 2 + Real.sqrt (a * b) ^ 2)))⁻¹ =
      ∫ t in Set.Ioi (0 : ℝ), 2 * (Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)))⁻¹ := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hφ'_pos : 0 < φ' t := by simp only [φ']; positivity
    rw [smul_eq_mul, abs_of_pos hφ'_pos, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ a * b)]
    have hfac : (φ t ^ 2 + ((a + b) / 2) ^ 2) * (φ t ^ 2 + a * b) =
        ((t ^ 2 + a * b) / (4 * t ^ 2)) ^ 2 * ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)) := by
      simp only [φ]
      field_simp [ht0]
      ring
    rw [hfac, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), mul_inv]
    have hφ'_eq : φ' t = 2 * ((t ^ 2 + a * b) / (4 * t ^ 2)) := by
      simp only [φ']
      field_simp [ht0]
      ring
    have hpos_fac : (t ^ 2 + a * b) / (4 * t ^ 2) ≠ 0 := by positivity
    rw [hφ'_eq]
    field_simp [hpos_fac]
  rw [hcongr, integral_const_mul]
  unfold J
  exact integral_even_eq_two_mul_Ioi (integrable_J ha hb) (fun t => by simp)

lemma J_theta_eq_pi :
    J (θ3 (Real.exp (-Real.pi)) ^ 2) (θ4 (Real.exp (-Real.pi)) ^ 2) = Real.pi := by
  set q : ℕ → ℝ := fun k => Real.exp (-((2 : ℝ) ^ k * Real.pi))
  set a : ℕ → ℝ := fun k => θ3 (q k) ^ 2
  set b : ℕ → ℝ := fun k => θ4 (q k) ^ 2
  have hq_sq : ∀ k, q k ^ 2 = q (k + 1) := by
    intro k
    simp only [q, ← Real.exp_nat_mul]
    congr 1
    rw [pow_succ]
    ring
  have hq_pos : ∀ k, 0 < q k := fun k => Real.exp_pos _
  have hq_le_q0 : ∀ k, q k ≤ Real.exp (-Real.pi) := by
    intro k
    simp only [q]
    rw [Real.exp_le_exp]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    nlinarith [Real.pi_pos]
  have hq_lt_third : ∀ k, q k < 1 / 3 := fun k =>
    (hq_le_q0 k).trans_lt (exp_neg_pi_lt_inv_twenty.trans (by norm_num))
  have hq_lt_one : ∀ k, q k < 1 := fun k => (hq_lt_third k).trans (by norm_num)
  have hθ3_pos : ∀ k, 0 < θ3 (q k) := fun k =>
    lt_of_lt_of_le (by norm_num) (one_le_θ3 (hq_pos k).le (hq_lt_one k))
  have hθ4_pos : ∀ k, 0 < θ4 (q k) := fun k =>
    θ4_pos_of_lt_third (hq_pos k).le (hq_lt_third k)
  have ha_pos : ∀ k, 0 < a k := fun k => sq_pos_of_pos (hθ3_pos k)
  have hb_pos : ∀ k, 0 < b k := fun k => sq_pos_of_pos (hθ4_pos k)
  have hb_le_a : ∀ k, b k ≤ a k := fun k =>
    sq_le_sq' (by linarith [hθ4_pos k, hθ3_pos k]) (θ4_le_θ3 (hq_pos k).le (hq_lt_one k))
  have hJ_const : ∀ k, J (a k) (b k) = J (a 0) (b 0) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← ih, J_agm (ha_pos k) (hb_pos k)]
      have h1 : (a k + b k) / 2 = a (k + 1) := by
        simp only [a, b]
        rw [θ3_sq_add_θ4_sq (hq_pos k).le (hq_lt_one k), hq_sq k]
        ring
      have h2 : Real.sqrt (a k * b k) = b (k + 1) := by
        simp only [a, b]
        rw [← mul_pow, Real.sqrt_sq (mul_nonneg (hθ3_pos k).le (hθ4_pos k).le)]
        rw [θ3_mul_θ4 (hq_pos k).le (hq_lt_one k), hq_sq k]
      rw [h1, h2]
  have hq_tendsto : Tendsto q atTop (nhds 0) := by
    have hpow : Tendsto (fun k : ℕ => (Real.exp (-Real.pi)) ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
        (exp_neg_pi_lt_inv_twenty.trans (by norm_num))
    refine squeeze_zero (fun k => (hq_pos k).le) (fun k => ?_) hpow
    simp only [q]
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have hkn : (k : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    nlinarith [Real.pi_pos]
  have hbound_tendsto : Tendsto (fun k => 2 * (q k / (1 - q k))) atTop (nhds 0) := by
    have h1 : Tendsto (fun k => 1 - q k) atTop (nhds (1 - 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub hq_tendsto
    have h2 : Tendsto (fun k => q k / (1 - q k)) atTop (nhds (0 / (1 - 0))) :=
      hq_tendsto.div h1 (by norm_num)
    have h3 : Tendsto (fun k => 2 * (q k / (1 - q k))) atTop (nhds (2 * (0 / (1 - 0)))) :=
      h2.const_mul 2
    simpa using h3
  have hθ3_tendsto : Tendsto (fun k => θ3 (q k)) atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hbound_tendsto)
      (fun k => one_le_θ3 (hq_pos k).le (hq_lt_one k))
      (fun k => θ3_le_bound (hq_pos k).le (hq_lt_one k))
  have hθ4_tendsto : Tendsto (fun k => θ4 (q k)) atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using tendsto_const_nhds.sub hbound_tendsto)
      (by simpa using tendsto_const_nhds.add hbound_tendsto)
      (fun k => by linarith [(abs_le.1 (abs_θ4_sub_one_le (hq_pos k).le (hq_lt_one k))).1])
      (fun k => by linarith [(abs_le.1 (abs_θ4_sub_one_le (hq_pos k).le (hq_lt_one k))).2])
  have ha_tendsto : Tendsto a atTop (nhds 1) := by
    simpa [a] using hθ3_tendsto.pow 2
  have hb_tendsto : Tendsto b atTop (nhds 1) := by
    simpa [b] using hθ4_tendsto.pow 2
  have hpi_a : Tendsto (fun k => Real.pi / a k) atTop (nhds Real.pi) := by
    have h : Tendsto (fun k => Real.pi / a k) atTop (nhds (Real.pi / 1)) :=
      (tendsto_const_nhds (x := Real.pi)).div ha_tendsto one_ne_zero
    simpa using h
  have hpi_b : Tendsto (fun k => Real.pi / b k) atTop (nhds Real.pi) := by
    have h : Tendsto (fun k => Real.pi / b k) atTop (nhds (Real.pi / 1)) :=
      (tendsto_const_nhds (x := Real.pi)).div hb_tendsto one_ne_zero
    simpa using h
  have hle : Real.pi ≤ J (a 0) (b 0) := by
    refine le_of_tendsto' hpi_a (fun k => ?_)
    rw [← J_self (ha_pos k), ← hJ_const k]
    exact J_mono_left (hb_pos k) (hb_le_a k)
  have hge : J (a 0) (b 0) ≤ Real.pi := by
    refine ge_of_tendsto' hpi_b (fun k => ?_)
    rw [← J_self (hb_pos k), ← hJ_const k]
    exact J_mono_right (hb_pos k) (hb_le_a k)
  have hq0 : q 0 = Real.exp (-Real.pi) := by simp [q]
  have ha0 : a 0 = θ3 (Real.exp (-Real.pi)) ^ 2 := by simp [a, hq0]
  have hb0 : b 0 = θ4 (Real.exp (-Real.pi)) ^ 2 := by simp [b, hq0]
  rw [← ha0, ← hb0]
  linarith

lemma theta3Coeff_nonneg (n : ℕ) : (0 : ℤ) ≤ OMA.S_oeis_a096427.theta3Coeff n := by
  unfold OMA.S_oeis_a096427.theta3Coeff
  split_ifs <;> norm_num

lemma r2_nonneg (n : ℕ) : (0 : ℤ) ≤ OMA.S_oeis_a096427.r2 n := by
  unfold OMA.S_oeis_a096427.r2
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (theta3Coeff_nonneg k) (theta3Coeff_nonneg _))

lemma theta3Coeff_zero : OMA.S_oeis_a096427.theta3Coeff 0 = 1 := by
  simp [OMA.S_oeis_a096427.theta3Coeff]

lemma r2_zero : OMA.S_oeis_a096427.r2 0 = 1 := by
  simp [OMA.S_oeis_a096427.r2, theta3Coeff_zero]

lemma hasSum_theta3Coeff {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun n : ℕ => (OMA.S_oeis_a096427.theta3Coeff n : ℝ) * q ^ n) (θ3 q) := by
  set f : ℕ → ℝ := fun n => (OMA.S_oeis_a096427.theta3Coeff n : ℝ) * q ^ n
  have hsq_inj : Function.Injective (fun k : ℕ => k ^ 2) := by
    intro i j hij
    have : i * i = j * j := by simpa [sq] using hij
    exact Nat.mul_self_inj.1 this
  have hsupport : ∀ n, n ∉ Set.range (fun k : ℕ => k ^ 2) → f n = 0 := by
    intro n hn
    have hnsq : ¬ IsSquare n := by
      rintro ⟨k, rfl⟩
      exact hn ⟨k, by ring⟩
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hn ⟨0, by ring⟩
    simp [f, OMA.S_oeis_a096427.theta3Coeff, hn0, hnsq]
  rw [← hsq_inj.hasSum_iff hsupport]
  have hcomp : (f ∘ fun k : ℕ => k ^ 2) = fun k : ℕ => if k = 0 then 1 else 2 * q ^ (k ^ 2) := by
    ext k
    cases k with
    | zero => simp [f, theta3Coeff_zero]
    | succ k =>
      have hsq : IsSquare ((k + 1) ^ 2) := ⟨k + 1, by ring⟩
      simp [f, OMA.S_oeis_a096427.theta3Coeff, hsq]
  rw [hcomp]
  have hsumm : Summable (fun k : ℕ => q ^ ((k + 1) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun k => pow_nonneg hq0 _) (fun k => ?_)
      ((summable_geometric_of_lt_one hq0 hq1).mul_left q)
    rw [← pow_succ']
    exact pow_le_pow_of_le_one hq0 hq1.le (Nat.le_self_pow (by decide) (k + 1))
  have hhs : HasSum (fun k : ℕ => 2 * q ^ ((k + 1) ^ 2)) (2 * ∑' k : ℕ, q ^ ((k + 1) ^ 2)) :=
    (hsumm.hasSum).mul_left 2
  rw [θ3_eq_one_add_two_tsum hq0 hq1]
  rw [← hasSum_nat_add_iff' 1]
  simpa using hhs

lemma summable_cauchy_of_nonneg {f g : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) (hg0 : ∀ n, 0 ≤ g n)
    (hf : Summable f) (hg : Summable g) :
    Summable (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), f k * g (n - k)) := by
  refine summable_of_sum_range_le
    (fun n => Finset.sum_nonneg (fun k _ => mul_nonneg (hf0 k) (hg0 (n - k))))
    (c := (∑' i, f i) * (∑' j, g j)) (fun N => ?_)
  have hsub : ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1), f k * g (n - k) ≤
      (∑ i ∈ Finset.range N, f i) * (∑ j ∈ Finset.range N, g j) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_sigma']
    set S := (Finset.range N).sigma (fun n => Finset.range (n + 1))
    set T := Finset.range N ×ˢ Finset.range N
    set φ : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 - p.2)
    have hmap : ∑ p ∈ S, f p.2 * g (p.1 - p.2) =
        ∑ q ∈ S.image φ, f q.1 * g q.2 := by
      symm
      refine Finset.sum_image (fun p₁ hp₁ p₂ hp₂ heq => ?_)
      rcases p₁ with ⟨n₁, k₁⟩
      rcases p₂ with ⟨n₂, k₂⟩
      simp only [S, Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      simp only [φ, Prod.mk.injEq] at heq
      have hk : k₁ = k₂ := heq.1
      have hn : n₁ = n₂ := by omega
      subst hk; subst hn; rfl
    rw [hmap]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => mul_nonneg (hf0 q.1) (hg0 q.2))
    intro q hq
    rcases Finset.mem_image.1 hq with ⟨⟨n, k⟩, hnk, rfl⟩
    simp only [S, Finset.mem_sigma, Finset.mem_range] at hnk
    simp only [T, φ, Finset.mem_product, Finset.mem_range]
    omega
  refine hsub.trans ?_
  exact mul_le_mul (hf.sum_le_tsum (Finset.range N) (fun i _ => hf0 i))
    (hg.sum_le_tsum (Finset.range N) (fun j _ => hg0 j))
    (Finset.sum_nonneg (fun j _ => hg0 j)) (tsum_nonneg hf0)

lemma hasSum_r2 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun n : ℕ => (OMA.S_oeis_a096427.r2 n : ℝ) * q ^ n) (θ3 q ^ 2) := by
  set f : ℕ → ℝ := fun n => (OMA.S_oeis_a096427.theta3Coeff n : ℝ) * q ^ n
  have hf_has : HasSum f (θ3 q) := hasSum_theta3Coeff hq0 hq1
  have hf0 : ∀ n, 0 ≤ f n := fun n =>
    mul_nonneg (by exact_mod_cast theta3Coeff_nonneg n) (pow_nonneg hq0 n)
  have hf_norm : Summable (fun n => ‖f n‖) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (hf0 _)] using hf_has.summable
  have hprod : (fun n : ℕ => (OMA.S_oeis_a096427.r2 n : ℝ) * q ^ n) =
      fun n => ∑ k ∈ Finset.range (n + 1), f k * f (n - k) := by
    ext n
    simp only [OMA.S_oeis_a096427.r2, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    simp only [f]
    have hpow : q ^ k * q ^ (n - k) = q ^ n := by rw [← pow_add, Nat.add_sub_of_le hkn]
    calc (OMA.S_oeis_a096427.theta3Coeff k : ℝ) *
          (OMA.S_oeis_a096427.theta3Coeff (n - k) : ℝ) * q ^ n
        = (OMA.S_oeis_a096427.theta3Coeff k : ℝ) *
          (OMA.S_oeis_a096427.theta3Coeff (n - k) : ℝ) * (q ^ k * q ^ (n - k)) := by rw [hpow]
      _ = _ := by ring
  rw [hprod]
  have hs := summable_cauchy_of_nonneg hf0 hf0 hf_has.summable hf_has.summable
  have hval := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf_norm hf_norm
  rw [hf_has.tsum_eq, ← sq] at hval
  rw [hval]
  exact hs.hasSum



noncomputable def bMaj : ℕ → ℝ
  | 0 => 1
  | n + 1 => ∑ k : Fin (n + 1), bMaj k.1 * (OMA.S_oeis_a096427.r2 (n + 1 - k.1) : ℝ)

lemma bMaj_nonneg_and_ge_abs_a (n : ℕ) :
    0 ≤ bMaj n ∧ |(OMA.S_oeis_a096427.A004403 n : ℝ)| ≤ bMaj n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      simp [bMaj, OMA.S_oeis_a096427.A004403]
    | succ n =>
      constructor
      · simp only [bMaj]
        refine Finset.sum_nonneg (fun k _ => ?_)
        exact mul_nonneg (ih k.1 k.2).1 (by exact_mod_cast r2_nonneg _)
      · simp only [bMaj, OMA.S_oeis_a096427.A004403, Int.cast_neg, Int.cast_sum, Int.cast_mul, abs_neg]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum (fun k _ => ?_)
        have hr4 : (0 : ℝ) ≤ (OMA.S_oeis_a096427.r2 (n + 1 - k.1) : ℝ) := by
          exact_mod_cast r2_nonneg _
        rw [abs_mul, abs_of_nonneg hr4]
        exact mul_le_mul_of_nonneg_right (ih k.1 k.2).2 hr4

lemma θ3_sq_exp_neg_pi_lt_two : θ3 (Real.exp (-Real.pi)) ^ 2 < 2 := by
  set x := Real.exp (-Real.pi)
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have hx20 : x < 1 / 20 := exp_neg_pi_lt_inv_twenty
  have hx1 : x < 1 := hx20.trans (by norm_num)
  have hle : θ3 x ≤ 1 + 2 * (x / (1 - x)) := θ3_le_bound hx0 hx1
  have hfrac : x / (1 - x) < 1 / 19 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have h1 := one_le_θ3 hx0 hx1
  nlinarith

lemma summable_norm_a_mul_pow :
    Summable (fun n : ℕ => ‖(OMA.S_oeis_a096427.A004403 n : ℝ) * Real.exp (-Real.pi) ^ n‖) := by
  set x := Real.exp (-Real.pi)
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have hx1 : x < 1 := exp_neg_pi_lt_inv_twenty.trans (by norm_num)
  have hr4_has : HasSum (fun n : ℕ => (OMA.S_oeis_a096427.r2 n : ℝ) * x ^ n) (θ3 x ^ 2) :=
    hasSum_r2 hx0 hx1
  have hr4_shift : HasSum (fun m : ℕ => (OMA.S_oeis_a096427.r2 (m + 1) : ℝ) * x ^ (m + 1))
      (θ3 x ^ 2 - 1) := by
    have h := (hasSum_nat_add_iff' 1).2 hr4_has
    simp only [Finset.sum_range_one, r2_zero, Int.cast_one, pow_zero, mul_one] at h
    simpa [add_comm] using h
  set P := θ3 x ^ 2 - 1
  have hP0 : 0 ≤ P := by
    have h1 := one_le_θ3 hx0 hx1
    nlinarith
  have hP1 : P < 1 := by linarith [θ3_sq_exp_neg_pi_lt_two]
  have hb_summ : Summable (fun n : ℕ => bMaj n * x ^ n) := by
    refine summable_of_sum_range_le
      (fun n => mul_nonneg (bMaj_nonneg_and_ge_abs_a n).1 (pow_nonneg hx0 n))
      (c := (1 - P)⁻¹) (fun N => ?_)
    cases N with
    | zero =>
      simp only [Finset.sum_range_zero]
      exact inv_nonneg.2 (by linarith)
    | succ N =>
      set S := ∑ n ∈ Finset.range (N + 1), bMaj n * x ^ n
      have hS_split : S = 1 + ∑ n ∈ Finset.range N, bMaj (n + 1) * x ^ (n + 1) := by
        simp only [S, Finset.sum_range_succ']
        simp only [bMaj, pow_zero, mul_one]
        ring
      have hdouble : ∑ n ∈ Finset.range N, bMaj (n + 1) * x ^ (n + 1) ≤ S * P := by
        have hrew : ∑ n ∈ Finset.range N, bMaj (n + 1) * x ^ (n + 1) =
            ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1),
              (bMaj k * x ^ k) * ((OMA.S_oeis_a096427.r2 (n + 1 - k) : ℝ) * x ^ (n + 1 - k)) := by
          refine Finset.sum_congr rfl (fun n _ => ?_)
          simp only [bMaj]
          rw [Fin.sum_univ_eq_sum_range (fun k => bMaj k * (OMA.S_oeis_a096427.r2 (n + 1 - k) : ℝ)),
            Finset.sum_mul]
          refine Finset.sum_congr rfl (fun k hk => ?_)
          have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
          have hpow : x ^ k * x ^ (n + 1 - k) = x ^ (n + 1) := by
            rw [← pow_add]; congr 1; omega
          calc bMaj k * (OMA.S_oeis_a096427.r2 (n + 1 - k) : ℝ) * x ^ (n + 1)
              = bMaj k * (OMA.S_oeis_a096427.r2 (n + 1 - k) : ℝ) *
                  (x ^ k * x ^ (n + 1 - k)) := by rw [hpow]
            _ = _ := by ring
        rw [hrew]
        set fB : ℕ → ℝ := fun k => bMaj k * x ^ k
        set fR : ℕ → ℝ := fun m => (OMA.S_oeis_a096427.r2 (m + 1) : ℝ) * x ^ (m + 1)
        have hsub : ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1),
            fB k * ((OMA.S_oeis_a096427.r2 (n + 1 - k) : ℝ) * x ^ (n + 1 - k)) ≤
            (∑ k ∈ Finset.range (N + 1), fB k) * (∑ m ∈ Finset.range N, fR m) := by
          rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_sigma']
          set Dom := (Finset.range N).sigma (fun n => Finset.range (n + 1))
          set Cod := Finset.range (N + 1) ×ˢ Finset.range N
          set φ : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 - p.2)
          have hmap : ∑ p ∈ Dom,
              fB p.2 * ((OMA.S_oeis_a096427.r2 (p.1 + 1 - p.2) : ℝ) * x ^ (p.1 + 1 - p.2)) =
              ∑ q ∈ Dom.image φ, fB q.1 * fR q.2 := by
            rw [Finset.sum_image]
            · refine Finset.sum_congr rfl (fun p hp => ?_)
              rcases p with ⟨n, k⟩
              simp only [Dom, Finset.mem_sigma, Finset.mem_range] at hp
              simp only [φ, fR]
              have hidx : n - k + 1 = n + 1 - k := by omega
              rw [hidx]
            · intro p₁ hp₁ p₂ hp₂ heq
              rcases p₁ with ⟨n₁, k₁⟩
              rcases p₂ with ⟨n₂, k₂⟩
              simp only [Dom, Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
              simp only [φ, Prod.mk.injEq] at heq
              have hk : k₁ = k₂ := heq.1
              have hn : n₁ = n₂ := by omega
              subst hk; subst hn; rfl
          rw [hmap]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => ?_)
          · intro q hq
            rcases Finset.mem_image.1 hq with ⟨⟨n, k⟩, hnk, rfl⟩
            simp only [Dom, Finset.mem_sigma, Finset.mem_range] at hnk
            simp only [Cod, φ, Finset.mem_product, Finset.mem_range]
            omega
          · exact mul_nonneg (mul_nonneg (bMaj_nonneg_and_ge_abs_a q.1).1 (pow_nonneg hx0 _))
              (mul_nonneg (by exact_mod_cast r2_nonneg _) (pow_nonneg hx0 _))
        have hP_ge : ∑ m ∈ Finset.range N, fR m ≤ P := by
          rw [← hr4_shift.tsum_eq]
          exact hr4_shift.summable.sum_le_tsum (Finset.range N) (fun m _ =>
            mul_nonneg (by exact_mod_cast r2_nonneg _) (pow_nonneg hx0 _))
        have hS0 : 0 ≤ S := Finset.sum_nonneg (fun k _ =>
          mul_nonneg (bMaj_nonneg_and_ge_abs_a k).1 (pow_nonneg hx0 k))
        exact hsub.trans (mul_le_mul_of_nonneg_left hP_ge hS0)
      have hS_le : S ≤ 1 + S * P := by linarith
      have h1mP : 0 < 1 - P := by linarith
      have hmul : S * (1 - P) ≤ 1 := by linarith
      rw [← one_div, le_div_iff₀ h1mP]
      exact hmul
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hb_summ
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx0 n)]
  exact mul_le_mul_of_nonneg_right (bMaj_nonneg_and_ge_abs_a n).2 (pow_nonneg hx0 n)

lemma J_comm (a b : ℝ) : J a b = J b a := by
  unfold J
  congr 1
  ext t
  rw [mul_comm]

lemma J_agmSeq (n : ℕ) : ∀ u v : NNReal, 0 < u → 0 < v →
    J u v = J (NNReal.agmSequences u v n).2 (NNReal.agmSequences u v n).1 := by
  induction n with
  | zero =>
    intro u v hu hv
    rw [NNReal.agmSequences_zero]
    simp only [Real.coe_sqrt, NNReal.coe_div, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]
    exact J_agm (by exact_mod_cast hu) (by exact_mod_cast hv)
  | succ n ih =>
    intro u v hu hv
    rw [NNReal.agmSequences_succ]
    have hg : 0 < NNReal.sqrt (u * v) := NNReal.sqrt_pos.2 (mul_pos hu hv)
    have ha : 0 < (u + v) / 2 := by positivity
    rw [← ih _ _ hg ha]
    have h := J_agm (a := (u : ℝ)) (b := (v : ℝ)) (by exact_mod_cast hu) (by exact_mod_cast hv)
    rw [h, J_comm]
    simp only [Real.coe_sqrt, NNReal.coe_div, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]

lemma J_eq_pi_div_agm {u v : NNReal} (hu : 0 < u) (hv : 0 < v) :
    J u v = Real.pi / (NNReal.agm u v : ℝ) := by
  set G : ℕ → ℝ := fun n => ((NNReal.agmSequences u v n).1 : ℝ)
  set A : ℕ → ℝ := fun n => ((NNReal.agmSequences u v n).2 : ℝ)
  have hM : 0 < (NNReal.agm u v : ℝ) := by exact_mod_cast NNReal.agm_pos hu hv
  have hG0 : ∀ n, 0 < G n := by
    intro n
    have h0 : (NNReal.agmSequences u v 0).1 ≤ (NNReal.agmSequences u v n).1 :=
      NNReal.agmSequences_fst_monotone (Nat.zero_le n)
    rw [NNReal.agmSequences_zero] at h0
    have : 0 < NNReal.sqrt (u * v) := NNReal.sqrt_pos.2 (mul_pos hu hv)
    exact_mod_cast this.trans_le h0
  have hGA : ∀ n, G n ≤ A n := fun n => by
    exact_mod_cast NNReal.agmSequences_fst_le_snd n n
  have hlo : ∀ n, Real.pi / A n ≤ J u v := by
    intro n
    rw [J_agmSeq n u v hu hv, ← J_self ((hG0 n).trans_le (hGA n))]
    exact J_mono_left (hG0 n) (hGA n)
  have hhi : ∀ n, J u v ≤ Real.pi / G n := by
    intro n
    rw [J_agmSeq n u v hu hv, ← J_self (hG0 n)]
    exact J_mono_right (hG0 n) (hGA n)
  have tA : Filter.Tendsto A Filter.atTop (nhds (NNReal.agm u v : ℝ)) :=
    (NNReal.tendsto_coe.2 NNReal.tendsto_agmSequences_snd_agm)
  have tG : Filter.Tendsto G Filter.atTop (nhds (NNReal.agm u v : ℝ)) :=
    (NNReal.tendsto_coe.2 NNReal.tendsto_agmSequences_fst_agm)
  have tA' := (tendsto_const_nhds (x := Real.pi)).div tA hM.ne'
  have tG' := (tendsto_const_nhds (x := Real.pi)).div tG hM.ne'
  exact le_antisymm (ge_of_tendsto' tG' hhi) (le_of_tendsto' tA' hlo)

lemma θ4_exp_neg_pi_eq_θodd : θ4 (Real.exp (-Real.pi)) = θodd (Real.exp (-Real.pi / 4)) := by
  set r := Real.exp (-Real.pi / 4)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith [Real.pi_pos]
  have hr4 : r ^ 4 = Real.exp (-Real.pi) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hr16 : (r ^ 4) ^ 4 = Real.exp (-Real.pi * 4) := by
    rw [← pow_mul, ← Real.exp_nat_mul]; congr 1; ring
  have hmod : 2 * θ3 ((r ^ 4) ^ 4) = θ3 r := by
    rw [hr16, θ3_exp_eq_tsum 4]
    have h := Real.tsum_exp_neg_mul_int_sq (by norm_num : (0 : ℝ) < 4)
    rw [h]
    have h4half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [← Real.sqrt_eq_rpow]
      norm_num
    rw [h4half]
    have hrec : ∑' n : ℤ, Real.exp (-Real.pi / 4 * (n : ℝ) ^ 2) = θ3 r := by
      have hr_eq : r = Real.exp (-Real.pi * (1 / 4)) := by
        simp only [r]; congr 1; ring
      rw [hr_eq, θ3_exp_eq_tsum (1 / 4)]
      congr 1; ext n; congr 1; ring
    rw [hrec]
    ring
  have hsplit := θ3_split_parity hr0 hr1
  have hq40 : 0 ≤ r ^ 4 := pow_nonneg hr0 4
  have hq41 : r ^ 4 < 1 := by
    rw [hr4, Real.exp_lt_one_iff]; linarith [Real.pi_pos]
  have hadd := θ3_add_θ4 hq40 hq41
  rw [hr4] at hsplit hadd hmod
  linarith

lemma θodd_eq_half_sum :
    θodd (Real.exp (-Real.pi / 4)) =
      ∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2) := by
  unfold θodd
  congr 1
  ext n
  rw [← Real.exp_nat_mul]
  congr 1
  have hn : (((2 * n + 1).natAbs ^ 2 : ℕ) : ℝ) = (2 * (n : ℝ) + 1) ^ 2 := by
    rw [Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs]
    push_cast
    ring
  rw [hn]
  ring

lemma C_eq : OMA.S_oeis_a096427.C = 1 / θ3 (Real.exp (-Real.pi)) ^ 2 ∧
    θ3 (Real.exp (-Real.pi)) ^ 2 = Real.sqrt 2 * θ4 (Real.exp (-Real.pi)) ^ 2 := by
  set x := Real.exp (-Real.pi)
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have hx3 : x < 1 / 3 := exp_neg_pi_lt_inv_twenty.trans (by norm_num)
  have hx1 : x < 1 := hx3.trans (by norm_num)
  have h4pos : 0 < θ4 x := θ4_pos_of_lt_third hx0 hx3
  have h3pos : 0 < θ3 x := lt_of_lt_of_le (by norm_num) (one_le_θ3 hx0 hx1)
  have hsq : θ3 x ^ 2 = Real.sqrt 2 * θ4 x ^ 2 := θ3_exp_neg_pi_sq_eq_sqrt_two_mul_θ4
  refine ⟨?_, hsq⟩
  set b : NNReal := ⟨θ4 x ^ 2, by positivity⟩
  have hb : 0 < b := by
    show (0 : ℝ) < θ4 x ^ 2
    positivity
  have hs2 : 0 < NNReal.sqrt 2 := NNReal.sqrt_pos.2 (by norm_num)
  have hJ := J_eq_pi_div_agm (mul_pos hb hs2) (mul_pos hb one_pos)
  rw [NNReal.agm_mul_distrib, NNReal.agm_comm] at hJ
  have hb' : (b : ℝ) = θ4 x ^ 2 := rfl
  have hcoe1 : ((b * NNReal.sqrt 2 : NNReal) : ℝ) = θ3 x ^ 2 := by
    rw [NNReal.coe_mul, Real.coe_sqrt, hb', hsq, NNReal.coe_ofNat]
    ring
  have hcoe2 : ((b * 1 : NNReal) : ℝ) = θ4 x ^ 2 := by
    rw [NNReal.coe_mul, NNReal.coe_one, mul_one, hb']
  rw [hcoe1, hcoe2, J_theta_eq_pi, NNReal.coe_mul, hb'] at hJ
  have hM : 0 < (NNReal.agm 1 (NNReal.sqrt 2) : ℝ) := by
    exact_mod_cast NNReal.agm_pos one_pos hs2
  have hagm : θ4 x ^ 2 * (NNReal.agm 1 (NNReal.sqrt 2) : ℝ) = 1 := by
    have hD : 0 < θ4 x ^ 2 * (NNReal.agm 1 (NNReal.sqrt 2) : ℝ) := by positivity
    rw [eq_div_iff hD.ne'] at hJ
    exact mul_left_cancel₀ Real.pi_pos.ne' (hJ.trans (mul_one _).symm)
  unfold OMA.S_oeis_a096427.C OMA.S_oeis_a096427.gauss
  rw [hsq]
  have hr : 0 < Real.sqrt 2 := by positivity
  field_simp
  linarith

lemma main_proof :
    OMA.S_oeis_a096427.C = (1 / Real.sqrt 2) *
        (1 / (∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2)) ^ 2) ∧
    HasSum (fun k : ℕ => (OMA.S_oeis_a096427.A004403 k : ℝ) / Real.exp ((k : ℝ) * Real.pi))
      OMA.S_oeis_a096427.C := by
  obtain ⟨hC, hsq⟩ := C_eq
  set x := Real.exp (-Real.pi)
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have hx1 : x < 1 := exp_neg_pi_lt_inv_twenty.trans (by norm_num)
  have h3pos : 0 < θ3 x := lt_of_lt_of_le (by norm_num) (one_le_θ3 hx0 hx1)
  refine ⟨?_, ?_⟩
  · rw [← θodd_eq_half_sum, ← θ4_exp_neg_pi_eq_θodd, hC, hsq]
    have hx3 : x < 1 / 3 := exp_neg_pi_lt_inv_twenty.trans (by norm_num)
    have h4pos : 0 < θ4 x := θ4_pos_of_lt_third hx0 hx3
    have hr : 0 < Real.sqrt 2 := by positivity
    field_simp
    exact (div_self (pow_pos h4pos 2).ne').symm
  · have ha_norm : Summable (fun k : ℕ => ‖(OMA.S_oeis_a096427.A004403 k : ℝ) * x ^ k‖) :=
      summable_norm_a_mul_pow
    have ha_summ : Summable (fun k : ℕ => (OMA.S_oeis_a096427.A004403 k : ℝ) * x ^ k) :=
      ha_norm.of_norm
    have hr_has : HasSum (fun m : ℕ => (OMA.S_oeis_a096427.r2 m : ℝ) * x ^ m) (θ3 x ^ 2) :=
      hasSum_r2 hx0 hx1
    have hr_norm : Summable (fun m : ℕ => ‖(OMA.S_oeis_a096427.r2 m : ℝ) * x ^ m‖) := by
      have heq : (fun m : ℕ => ‖(OMA.S_oeis_a096427.r2 m : ℝ) * x ^ m‖) =
          fun m => (OMA.S_oeis_a096427.r2 m : ℝ) * x ^ m := by
        ext m
        rw [Real.norm_eq_abs, abs_of_nonneg
          (mul_nonneg (by exact_mod_cast r2_nonneg m) (pow_nonneg hx0 m))]
      rw [heq]
      exact hr_has.summable
    have hmul := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha_norm hr_norm
    rw [hr_has.tsum_eq] at hmul
    have hinner : ∀ n : ℕ,
        (∑ k ∈ Finset.range (n + 1),
          ((OMA.S_oeis_a096427.A004403 k : ℝ) * x ^ k) *
            ((OMA.S_oeis_a096427.r2 (n - k) : ℝ) * x ^ (n - k))) =
        if n = 0 then 1 else 0 := by
      intro n
      cases n with
      | zero =>
        simp [OMA.S_oeis_a096427.A004403, r2_zero]
      | succ n =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        have hfactor : (∑ k ∈ Finset.range (n + 2),
            ((OMA.S_oeis_a096427.A004403 k : ℝ) * x ^ k) *
              ((OMA.S_oeis_a096427.r2 (n + 1 - k) : ℝ) * x ^ (n + 1 - k))) =
            (∑ k ∈ Finset.range (n + 2),
              (OMA.S_oeis_a096427.A004403 k : ℝ) * (OMA.S_oeis_a096427.r2 (n + 1 - k) : ℝ)) *
              x ^ (n + 1) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun k hk => ?_)
          have hkn : k ≤ n + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
          have hpow : x ^ k * x ^ (n + 1 - k) = x ^ (n + 1) := by
            rw [← pow_add, Nat.add_sub_of_le hkn]
          calc (OMA.S_oeis_a096427.A004403 k : ℝ) * x ^ k *
                ((OMA.S_oeis_a096427.r2 (n + 1 - k) : ℝ) * x ^ (n + 1 - k))
              = (OMA.S_oeis_a096427.A004403 k : ℝ) * (OMA.S_oeis_a096427.r2 (n + 1 - k) : ℝ) *
                  (x ^ k * x ^ (n + 1 - k)) := by ring
            _ = _ := by rw [hpow]
        rw [hfactor]
        have hzero : (∑ k ∈ Finset.range (n + 2),
            (OMA.S_oeis_a096427.A004403 k : ℝ) * (OMA.S_oeis_a096427.r2 (n + 1 - k) : ℝ)) = 0 := by
          rw [Finset.sum_range_succ, Nat.sub_self, r2_zero, Int.cast_one, mul_one]
          simp only [OMA.S_oeis_a096427.A004403, Int.cast_neg, Int.cast_sum, Int.cast_mul]
          rw [Fin.sum_univ_eq_sum_range (fun k =>
            (OMA.S_oeis_a096427.A004403 k : ℝ) * (OMA.S_oeis_a096427.r2 (n + 1 - k) : ℝ))]
          ring
        rw [hzero, zero_mul]
    have hrhs : (∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
        ((OMA.S_oeis_a096427.A004403 k : ℝ) * x ^ k) *
          ((OMA.S_oeis_a096427.r2 (n - k) : ℝ) * x ^ (n - k))) = 1 := by
      simp only [hinner, tsum_ite_eq]
    rw [hrhs] at hmul
    have htsum : (∑' k : ℕ, (OMA.S_oeis_a096427.A004403 k : ℝ) * x ^ k) =
        OMA.S_oeis_a096427.C := by
      rw [hC, eq_div_iff (by positivity)]
      exact hmul
    have heq_fn : (fun k : ℕ => (OMA.S_oeis_a096427.A004403 k : ℝ) / Real.exp ((k : ℝ) * Real.pi)) =
        fun k : ℕ => (OMA.S_oeis_a096427.A004403 k : ℝ) * x ^ k := by
      ext k
      simp only [x, ← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg]
      congr 2
      ring
    rw [heq_fn, ← htsum]
    exact ha_summ.hasSum

end NeonProof

theorem OMA.solution : type_of% @OMA.S_oeis_a096427.main :=
  NeonProof.main_proof
