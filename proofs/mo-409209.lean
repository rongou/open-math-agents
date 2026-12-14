import OMAStatements.S_mo_409209
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

namespace OMA.S_mo_409209

open MvPolynomial

/-! ### Section 1: General `MvPolynomial.pderiv` Lemmas -/

private lemma pderiv_iterate_zero {σ : Type*} (i : σ) (k : ℕ) :
    (pderiv i)^[k] (0 : MvPolynomial σ ℚ) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]

private lemma pderiv_iterate_add {σ : Type*} (i : σ) (k : ℕ) (f g : MvPolynomial σ ℚ) :
    (pderiv i)^[k] (f + g) = (pderiv i)^[k] f + (pderiv i)^[k] g := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_add]

private lemma pderiv_iterate_smul {σ : Type*} (i : σ) (k : ℕ) (a : ℚ) (f : MvPolynomial σ ℚ) :
    (pderiv i)^[k] (a • f) = a • (pderiv i)^[k] f := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Derivation.map_smul]

private lemma pderiv_comm {σ : Type*} [DecidableEq σ] (i j : σ) (f : MvPolynomial σ ℚ) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  by_cases hij : i = j
  · subst hij; rfl
  · ext m
    rw [coeff_pderiv, coeff_pderiv, coeff_pderiv, coeff_pderiv]
    have h1 : (m + Finsupp.single i (1 : ℕ)) j = m j := by
      simp [hij]
    have h2 : (m + Finsupp.single j (1 : ℕ)) i = m i := by
      simp [Ne.symm hij]
    have h3 : m + Finsupp.single i 1 + Finsupp.single j 1 =
        m + Finsupp.single j 1 + Finsupp.single i 1 := by
      rw [add_assoc, add_comm (Finsupp.single i 1), ← add_assoc]
    rw [h1, h2, h3]
    ring

private lemma pderiv_iterate_comm_one {σ : Type*} [DecidableEq σ] (i j : σ) (k : ℕ)
    (f : MvPolynomial σ ℚ) :
    pderiv i ((pderiv j)^[k] f) = (pderiv j)^[k] (pderiv i f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pderiv_comm, ih]

private lemma pderiv_iterate_comm {σ : Type*} [DecidableEq σ] (i j : σ) (k l : ℕ)
    (f : MvPolynomial σ ℚ) :
    (pderiv i)^[k] ((pderiv j)^[l] f) = (pderiv j)^[l] ((pderiv i)^[k] f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
          pderiv_iterate_comm_one]

private lemma coeff_pderiv_iterate_totalDegree_bound {σ : Type*} (i : σ) (k : ℕ)
    (f : MvPolynomial σ ℚ) (m : σ →₀ ℕ) (hm : coeff m ((pderiv i)^[k] f) ≠ 0) :
    m.sum (fun _ e => e) + k ≤ f.totalDegree := by
  induction k generalizing m with
  | zero =>
      simp only [Function.iterate_zero, id_eq, add_zero] at hm ⊢
      have hmem : m ∈ f.support := mem_support_iff.mpr hm
      exact Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ e => e) hmem
  | succ k ih =>
      rw [Function.iterate_succ_apply', coeff_pderiv] at hm
      have hm' : coeff (m + Finsupp.single i 1) ((pderiv i)^[k] f) ≠ 0 :=
        left_ne_zero_of_mul hm
      have hle := ih (m + Finsupp.single i 1) hm'
      have hsum : (m + Finsupp.single i 1).sum (fun _ e => e) = m.sum (fun _ e => e) + 1 := by
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
            Finsupp.sum_single_index rfl]
      omega

private lemma pderiv_iterate_eq_zero_of_totalDegree_lt {σ : Type*} (i : σ) {k : ℕ}
    {f : MvPolynomial σ ℚ} (hk : f.totalDegree < k) :
    (pderiv i)^[k] f = 0 := by
  ext m
  rw [coeff_zero]
  by_contra hne
  have hle := coeff_pderiv_iterate_totalDegree_bound i k f m hne
  omega

private lemma pderiv_totalDegree_le {σ : Type*} (i : σ) (f : MvPolynomial σ ℚ) :
    (pderiv i f).totalDegree ≤ f.totalDegree := by
  apply Finset.sup_le
  intro m hm
  have hne : coeff m ((pderiv i)^[1] f) ≠ 0 := by
    simpa [mem_support_iff] using hm
  have hle := coeff_pderiv_iterate_totalDegree_bound i 1 f m hne
  omega

private lemma pderiv_iterate_totalDegree_le {σ : Type*} (i : σ) (k : ℕ) (f : MvPolynomial σ ℚ) :
    ((pderiv i)^[k] f).totalDegree ≤ f.totalDegree := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact le_trans (pderiv_totalDegree_le i _) ih

private lemma pderiv_iterate_one_succ {σ : Type*} (i : σ) (k : ℕ) :
    (pderiv i)^[k + 1] (1 : MvPolynomial σ ℚ) = 0 := by
  rw [Function.iterate_succ_apply, pderiv_one, pderiv_iterate_zero]

private lemma pderiv_iterate_C_succ {σ : Type*} (i : σ) (a : ℚ) (k : ℕ) :
    (pderiv i)^[k + 1] (C a : MvPolynomial σ ℚ) = 0 := by
  rw [Function.iterate_succ_apply, pderiv_C, pderiv_iterate_zero]

private lemma pderiv_iterate_X_ne_mul {σ : Type*} {i j : σ} (hij : j ≠ i) (k : ℕ)
    (f : MvPolynomial σ ℚ) :
    (pderiv i)^[k] (X j * f) = X j * (pderiv i)^[k] f := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, pderiv_mul,
          pderiv_X_of_ne hij, zero_mul, zero_add]

private lemma pderiv_iterate_X_pow_ne_mul {σ : Type*} {i j : σ} (hij : j ≠ i) (n k : ℕ)
    (f : MvPolynomial σ ℚ) :
    (pderiv i)^[k] (X j ^ n * f) = X j ^ n * (pderiv i)^[k] f := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', mul_assoc, pderiv_iterate_X_ne_mul hij, ih, mul_assoc]

private lemma pderiv_iterate_X_mul_succ {σ : Type*} (i : σ) (k : ℕ) (f : MvPolynomial σ ℚ) :
    (pderiv i)^[k + 1] (X i * f) =
      X i * (pderiv i)^[k + 1] f + ((k + 1 : ℕ) : ℚ) • (pderiv i)^[k] f := by
  induction k with
  | zero =>
      simp only [zero_add, Function.iterate_one, Function.iterate_zero, id_eq, Nat.cast_one, one_smul]
      rw [pderiv_mul, pderiv_X_self, one_mul, add_comm]
  | succ k ih =>
      rw [Function.iterate_succ_apply' (f := pderiv i) (k + 1), ih, map_add, Derivation.map_smul,
          pderiv_mul, pderiv_X_self, one_mul]
      simp only [← Function.iterate_succ_apply' (f := pderiv i)]
      have hcast : ((k + 1 + 1 : ℕ) : ℚ) = 1 + ((k + 1 : ℕ) : ℚ) := by push_cast; ring
      rw [hcast, add_smul, one_smul]
      abel

private lemma nat_mul_descFactorial_sub_one (a k : ℕ) :
    a * (a - 1).descFactorial k = a.descFactorial (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, ← ih, Nat.sub_sub, add_comm 1 k]
      ring

private lemma pderiv_iterate_X_pow_self {σ : Type*} (i : σ) (k a : ℕ) :
    (pderiv i)^[k] (X i ^ a : MvPolynomial σ ℚ) = (a.descFactorial k : ℚ) • X i ^ (a - k) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply, pderiv_pow, pderiv_X_self, mul_one]
      have hsmul : (a : MvPolynomial σ ℚ) * X i ^ (a - 1) = (a : ℚ) • X i ^ (a - 1) := by
        rw [Algebra.smul_def, map_natCast]
      rw [hsmul, pderiv_iterate_smul, ih, smul_smul, Nat.sub_sub, add_comm 1 k]
      rw [← Nat.cast_mul, nat_mul_descFactorial_sub_one]

private lemma pderiv_iterate_mul_leibniz {σ : Type*} (i : σ) (n : ℕ)
    (f g : MvPolynomial σ ℚ) :
    (pderiv i)^[n] (f * g) =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℚ) • ((pderiv i)^[k] f * (pderiv i)^[n - k] g) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_sum]
      have hstep : ∀ k ∈ Finset.range (n + 1),
          pderiv i ((Nat.choose n k : ℚ) • ((pderiv i)^[k] f * (pderiv i)^[n - k] g)) =
            (Nat.choose n k : ℚ) • ((pderiv i)^[k + 1] f * (pderiv i)^[n - k] g) +
            (Nat.choose n k : ℚ) • ((pderiv i)^[k] f * (pderiv i)^[n - k + 1] g) := by
        intro k _
        rw [Derivation.map_smul, pderiv_mul, smul_add]
        simp only [Function.iterate_succ_apply']
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
      rw [Finset.sum_range_succ' (f := fun k => (Nat.choose (n + 1) k : ℚ) •
        ((pderiv i)^[k] f * (pderiv i)^[n + 1 - k] g))]
      rw [Finset.sum_range_succ (f := fun k => (Nat.choose n k : ℚ) •
        ((pderiv i)^[k + 1] f * (pderiv i)^[n - k] g))]
      rw [Finset.sum_range_succ' (f := fun k => (Nat.choose n k : ℚ) •
        ((pderiv i)^[k] f * (pderiv i)^[n - k + 1] g))]
      have hmid :
          ∑ k ∈ Finset.range n,
            (Nat.choose (n + 1) (k + 1) : ℚ) • ((pderiv i)^[k + 1] f * (pderiv i)^[n - k] g) =
          (∑ k ∈ Finset.range n,
            (Nat.choose n k : ℚ) • ((pderiv i)^[k + 1] f * (pderiv i)^[n - k] g)) +
          (∑ k ∈ Finset.range n,
            (Nat.choose n (k + 1) : ℚ) • ((pderiv i)^[k + 1] f * (pderiv i)^[n - (k + 1) + 1] g)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k < n := Finset.mem_range.mp hk
        have hsub : n - (k + 1) + 1 = n - k := by omega
        rw [hsub, Nat.choose_succ_succ, Nat.cast_add, add_smul, add_comm]
      rw [Finset.sum_range_succ (n := n) (f := fun k => (Nat.choose (n + 1) (k + 1) : ℚ) •
        ((pderiv i)^[k + 1] f * (pderiv i)^[n + 1 - (k + 1)] g))]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self,
        Nat.succ_sub_succ_eq_sub]
      rw [hmid]
      abel

private lemma mvpoly_strong_induction {σ : Type*} [Fintype σ] [DecidableEq σ]
    {P : MvPolynomial σ ℚ → Prop}
    (h0 : P 0)
    (hadd : ∀ f g, P f → P g → P (f + g))
    (hC : ∀ a : ℚ, P (C a))
    (hstep : ∀ (i : σ) (f : MvPolynomial σ ℚ),
      (∀ g : MvPolynomial σ ℚ, g.totalDegree ≤ f.totalDegree → P g) → P (X i * f)) :
    ∀ f : MvPolynomial σ ℚ, P f := by
  have hdeg : ∀ d : ℕ, ∀ f : MvPolynomial σ ℚ, f.totalDegree ≤ d → P f := by
    intro d
    induction d with
    | zero =>
        intro f hf
        have hconst : f = C (coeff 0 f) := by
          ext m
          rw [coeff_C]
          by_cases hm : m = 0
          · subst hm; simp
          · rw [if_neg (Ne.symm hm)]
            by_contra hne
            have hle : m.sum (fun _ e => e) ≤ 0 :=
              le_trans (Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ e => e)
                (mem_support_iff.mpr hne)) hf
            have hsum0 : m.sum (fun _ e => e) = 0 := Nat.le_zero.mp hle
            apply hm
            ext i
            by_cases hmi : m i = 0
            · exact hmi
            · have hi : m i ≤ m.sum (fun _ e => e) :=
                Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                  (Finsupp.mem_support_iff.mpr hmi)
              omega
        rw [hconst]
        exact hC _
    | succ d ih =>
        intro f hf
        rw [f.as_sum]
        refine Finset.sum_induction (fun m => monomial m (coeff m f)) P hadd h0 ?_
        intro m hm
        have hmsum : m.sum (fun _ e => e) ≤ d + 1 :=
          le_trans (Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ e => e) hm) hf
        by_cases hm0 : m = 0
        · subst hm0
          rw [monomial_zero']
          exact hC _
        · have ⟨i, hi⟩ : ∃ i, 0 < m i := by
            by_contra hall
            push Not at hall
            apply hm0
            ext i
            exact Nat.le_zero.mp (hall i)
          let m' : σ →₀ ℕ := m - Finsupp.single i 1
          have hm_eq : m = Finsupp.single i 1 + m' := by
            ext j
            by_cases hji : j = i
            · subst hji; simp [m']; omega
            · simp [m', Ne.symm hji]
          have hmon : monomial m (coeff m f) = X i * monomial m' (coeff m f) := by
            rw [hm_eq, X, monomial_mul, one_mul]
          have hm'_sum : m'.sum (fun _ e => e) ≤ d := by
            have hadd_sum : m.sum (fun _ e => e) = 1 + m'.sum (fun _ e => e) := by
              conv_lhs => rw [hm_eq]
              rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
                  Finsupp.sum_single_index rfl]
            omega
          have hdeg_m' : (monomial m' (coeff m f)).totalDegree ≤ d := by
            refine le_trans (totalDegree_monomial_le m' (coeff m f)) hm'_sum
          rw [hmon]
          exact hstep i (monomial m' (coeff m f)) (fun g hg => ih g (le_trans hg hdeg_m'))
  intro f
  exact hdeg f.totalDegree f le_rfl

/-! ### Section 2: Standard-Ordering Star Product `starStdH3` on $\mathfrak{h}_3$ -/

private lemma starStdH3_eq_sum {N : ℕ} (f g : MvPolynomial (Fin 3) ℚ)
    (hN : f.totalDegree + 1 ≤ N) :
    starStdH3 f g =
      ∑ k ∈ Finset.range N,
        ((-1 : ℚ) ^ k / (k.factorial : ℚ)) •
          (X 2 ^ k * (pderiv 1)^[k] f * (pderiv 0)^[k] g) := by
  unfold starStdH3
  refine Finset.sum_subset (Finset.range_subset.mpr (fun _ hx => Finset.mem_range.mpr (lt_of_lt_of_le hx hN))) ?_
  intro k _ hk
  have hlt : f.totalDegree < k := by
    rw [Finset.mem_range] at hk; omega
  rw [pderiv_iterate_eq_zero_of_totalDegree_lt 1 hlt, mul_zero, zero_mul, smul_zero]

private lemma starStdH3_zero_left (g : MvPolynomial (Fin 3) ℚ) : starStdH3 0 g = 0 := by
  simp [starStdH3]

private lemma starStdH3_zero_right (f : MvPolynomial (Fin 3) ℚ) : starStdH3 f 0 = 0 := by
  simp [starStdH3]

private lemma starStdH3_add_left (f₁ f₂ g : MvPolynomial (Fin 3) ℚ) :
    starStdH3 (f₁ + f₂) g = starStdH3 f₁ g + starStdH3 f₂ g := by
  let N := max (f₁ + f₂).totalDegree (max f₁.totalDegree f₂.totalDegree) + 1
  rw [starStdH3_eq_sum (N := N) (f₁ + f₂) g (by omega),
      starStdH3_eq_sum (N := N) f₁ g (by omega),
      starStdH3_eq_sum (N := N) f₂ g (by omega), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pderiv_iterate_add, mul_add, add_mul, smul_add]

private lemma starStdH3_add_right (f g₁ g₂ : MvPolynomial (Fin 3) ℚ) :
    starStdH3 f (g₁ + g₂) = starStdH3 f g₁ + starStdH3 f g₂ := by
  unfold starStdH3
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pderiv_iterate_add, mul_add, smul_add]

private lemma starStdH3_smul_left (a : ℚ) (f g : MvPolynomial (Fin 3) ℚ) :
    starStdH3 (a • f) g = a • starStdH3 f g := by
  let N := max (a • f).totalDegree f.totalDegree + 1
  rw [starStdH3_eq_sum (N := N) (a • f) g (by omega), starStdH3_eq_sum (N := N) f g (by omega), Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pderiv_iterate_smul, mul_smul_comm, smul_mul_assoc, smul_comm]

private lemma starStdH3_smul_right (a : ℚ) (f g : MvPolynomial (Fin 3) ℚ) :
    starStdH3 f (a • g) = a • starStdH3 f g := by
  unfold starStdH3
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pderiv_iterate_smul, mul_smul_comm, smul_comm]

private lemma starStdH3_C_left (a : ℚ) (g : MvPolynomial (Fin 3) ℚ) :
    starStdH3 (C a) g = C a * g := by
  rw [starStdH3_eq_sum (N := 1) (C a) g (by simp)]
  simp

private lemma starStdH3_one_left (g : MvPolynomial (Fin 3) ℚ) : starStdH3 1 g = g := by
  rw [← map_one C, starStdH3_C_left, map_one, one_mul]

private lemma starStdH3_one_right (f : MvPolynomial (Fin 3) ℚ) : starStdH3 f 1 = f := by
  unfold starStdH3
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    cases k with
    | zero => exact absurd rfl hk
    | succ k => rw [pderiv_iterate_one_succ, mul_zero, smul_zero]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0

private lemma starStdH3_X0_mul_left (f g : MvPolynomial (Fin 3) ℚ) :
    starStdH3 (X 0 * f) g = X 0 * starStdH3 f g := by
  let N := max (X 0 * f).totalDegree f.totalDegree + 1
  rw [starStdH3_eq_sum (N := N) (X 0 * f) g (by omega), starStdH3_eq_sum (N := N) f g (by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pderiv_iterate_X_ne_mul (by decide : (0 : Fin 3) ≠ 1), mul_smul_comm]
  congr 1; ring

private lemma starStdH3_X2_mul_left (f g : MvPolynomial (Fin 3) ℚ) :
    starStdH3 (X 2 * f) g = X 2 * starStdH3 f g := by
  let N := max (X 2 * f).totalDegree f.totalDegree + 1
  rw [starStdH3_eq_sum (N := N) (X 2 * f) g (by omega), starStdH3_eq_sum (N := N) f g (by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pderiv_iterate_X_ne_mul (by decide : (2 : Fin 3) ≠ 1), mul_smul_comm]
  congr 1; ring

private lemma starStdH3_X1_mul_left (f g : MvPolynomial (Fin 3) ℚ) :
    starStdH3 (X 1 * f) g = X 1 * starStdH3 f g - X 2 * starStdH3 f (pderiv 0 g) := by
  let N := max (X 1 * f).totalDegree f.totalDegree + 1
  rw [starStdH3_eq_sum (X 1 * f) g (by omega : (X 1 * f).totalDegree + 1 ≤ N + 1),
      starStdH3_eq_sum f g (by omega : f.totalDegree + 1 ≤ N + 1),
      starStdH3_eq_sum f (pderiv 0 g) (by omega : f.totalDegree + 1 ≤ N)]
  rw [Finset.sum_range_succ' (n := N), Finset.sum_range_succ' (n := N)]
  have h1 :
      ∑ k ∈ Finset.range N,
        ((-1 : ℚ) ^ (k + 1) / ((k + 1).factorial : ℚ)) •
          (X 2 ^ (k + 1) * (pderiv 1)^[k + 1] (X 1 * f) * (pderiv 0)^[k + 1] g) =
      (∑ k ∈ Finset.range N,
        ((-1 : ℚ) ^ (k + 1) / ((k + 1).factorial : ℚ)) •
          (X 1 * (X 2 ^ (k + 1) * (pderiv 1)^[k + 1] f * (pderiv 0)^[k + 1] g))) -
      (∑ k ∈ Finset.range N,
        ((-1 : ℚ) ^ k / (k.factorial : ℚ)) •
          (X 2 * (X 2 ^ k * (pderiv 1)^[k] f * (pderiv 0)^[k] (pderiv 0 g)))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pderiv_iterate_X_mul_succ, mul_add, add_mul, smul_add, sub_eq_add_neg]
    congr 1
    · congr 1; ring
    · rw [mul_smul_comm, smul_mul_assoc, smul_smul, ← neg_smul,
          ← Function.iterate_succ_apply (f := pderiv 0)]
      have hc :
          (-1 : ℚ) ^ (k + 1) / ((k + 1).factorial : ℚ) * ((k + 1 : ℕ) : ℚ) =
            -((-1 : ℚ) ^ k / (k.factorial : ℚ)) := by
        rw [Nat.factorial_succ, pow_succ]
        push_cast
        have hk0 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hfk0 : (k.factorial : ℚ) ≠ 0 := by positivity
        field_simp
      rw [hc]
      congr 1
      rw [pow_succ']
      ring
  rw [h1]
  simp only [Function.iterate_zero, id_eq, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    one_smul, one_mul, mul_add, Finset.mul_sum, mul_smul_comm, mul_assoc]
  abel

private lemma starStdH3_X0_left (g : MvPolynomial (Fin 3) ℚ) :
    starStdH3 (X 0) g = X 0 * g := by
  have := starStdH3_X0_mul_left 1 g
  simpa [starStdH3_one_left] using this

private lemma starStdH3_X1_left (g : MvPolynomial (Fin 3) ℚ) :
    starStdH3 (X 1) g = X 1 * g - X 2 * pderiv 0 g := by
  have := starStdH3_X1_mul_left 1 g
  simpa [starStdH3_one_left] using this

private lemma starStdH3_X2_left (g : MvPolynomial (Fin 3) ℚ) :
    starStdH3 (X 2) g = X 2 * g := by
  have := starStdH3_X2_mul_left 1 g
  simpa [starStdH3_one_left] using this

private lemma pderiv_0_starStdH3 (f g : MvPolynomial (Fin 3) ℚ) :
    pderiv 0 (starStdH3 f g) = starStdH3 (pderiv 0 f) g + starStdH3 f (pderiv 0 g) := by
  let N := max f.totalDegree (pderiv 0 f).totalDegree + 1
  rw [starStdH3_eq_sum (N := N) f g (by omega),
      starStdH3_eq_sum (N := N) (pderiv 0 f) g (by omega),
      starStdH3_eq_sum (N := N) f (pderiv 0 g) (by omega), map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Derivation.map_smul, pderiv_mul, pderiv_mul, pderiv_pow, pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0),
      mul_zero, zero_mul, zero_add, pderiv_iterate_comm_one,
      ← Function.iterate_succ_apply' (f := pderiv 0),
      Function.iterate_succ_apply (f := pderiv 0), smul_add]

private lemma starStdH3_assoc_X (i : Fin 3) (f g : MvPolynomial (Fin 3) ℚ) :
    starStdH3 (starStdH3 (X i) f) g = starStdH3 (X i) (starStdH3 f g) := by
  match i with
  | 0 => rw [starStdH3_X0_left, starStdH3_X0_mul_left, starStdH3_X0_left]
  | 1 =>
    rw [starStdH3_X1_left, starStdH3_X1_left, sub_eq_add_neg, starStdH3_add_left,
        ← neg_one_smul ℚ, starStdH3_smul_left, neg_one_smul, starStdH3_X1_mul_left,
        starStdH3_X2_mul_left, pderiv_0_starStdH3]
    ring
  | 2 => rw [starStdH3_X2_left, starStdH3_X2_mul_left, starStdH3_X2_left]

private lemma starStdH3_assoc (f g h : MvPolynomial (Fin 3) ℚ) :
    starStdH3 (starStdH3 f g) h = starStdH3 f (starStdH3 g h) := by
  induction f using mvpoly_strong_induction with
  | h0 => simp [starStdH3_zero_left]
  | hadd f₁ f₂ ih₁ ih₂ =>
      simp only [starStdH3_add_left, ih₁, ih₂]
  | hC a =>
      rw [starStdH3_C_left, starStdH3_C_left]
      have hCa : ∀ p q, starStdH3 (C a * p) q = C a * starStdH3 p q := by
        intro p q
        rw [← smul_eq_C_mul, ← smul_eq_C_mul, starStdH3_smul_left]
      rw [hCa]
  | hstep i f ih =>
      match i with
      | 0 =>
        have hX0 : X 0 * f = starStdH3 (X 0) f := (starStdH3_X0_left f).symm
        rw [hX0, starStdH3_assoc_X, starStdH3_assoc_X, ih f le_rfl, ← starStdH3_assoc_X]
      | 1 =>
        have hX1 : X 1 * f = starStdH3 (X 1) f + starStdH3 (X 2) (pderiv 0 f) := by
          rw [starStdH3_X1_left, starStdH3_X2_left]; ring
        rw [hX1, starStdH3_add_left, starStdH3_add_left, starStdH3_add_left,
            starStdH3_assoc_X, starStdH3_assoc_X, starStdH3_assoc_X, starStdH3_assoc_X,
            ih f le_rfl, ih (pderiv 0 f) (pderiv_totalDegree_le 0 f),
            ← starStdH3_assoc_X, ← starStdH3_assoc_X]
      | 2 =>
        have hX2 : X 2 * f = starStdH3 (X 2) f := (starStdH3_X2_left f).symm
        rw [hX2, starStdH3_assoc_X, starStdH3_assoc_X, ih f le_rfl, ← starStdH3_assoc_X]

private lemma starStdH3_generators :
    starStdH3 (X 0) (X 1) = X 0 * X 1 ∧
    starStdH3 (X 1) (X 0) = X 0 * X 1 - X 2 ∧
    starStdH3 (X 0) (X 1) - starStdH3 (X 1) (X 0) = X 2 := by
  have h01 : starStdH3 (X 0) (X 1) = X 0 * X 1 := starStdH3_X0_left (X 1)
  have h10 : starStdH3 (X 1) (X 0) = X 0 * X 1 - X 2 := by
    rw [starStdH3_X1_left, pderiv_X_self, mul_one, mul_comm (X 1)]
  refine ⟨h01, h10, ?_⟩
  rw [h01, h10]; ring

private lemma starStdH3_pbw_ordered (a b c d e : ℕ) :
    starStdH3 (X 0 ^ a * X 1 ^ b * X 2 ^ c) (X 1 ^ d * X 2 ^ e) =
      X 0 ^ a * X 1 ^ (b + d) * X 2 ^ (c + e) := by
  unfold starStdH3
  rw [Finset.sum_eq_single 0]
  · simp only [Function.iterate_zero, id_eq, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      one_smul, one_mul]
    rw [pow_add, pow_add]; ring
  · intro k _ hk
    cases k with
    | zero => exact absurd rfl hk
    | succ k =>
        rw [pderiv_iterate_X_pow_ne_mul (by decide : (1 : Fin 3) ≠ 0),
            ← mul_one (X 2 ^ e), pderiv_iterate_X_pow_ne_mul (by decide : (2 : Fin 3) ≠ 0),
            pderiv_iterate_one_succ, mul_zero, mul_zero, mul_zero, smul_zero]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0

/-! ### Section 3: Intertwiner $T = \exp(-\frac{1}{2} z \partial_x \partial_y)$ & Weyl Star Product -/

private lemma intertwinerH3_eq_sum {N : ℕ} (f : MvPolynomial (Fin 3) ℚ)
    (hN : f.totalDegree + 1 ≤ N) :
    intertwinerH3 f =
      ∑ k ∈ Finset.range N,
        ((-1 / 2 : ℚ) ^ k / (k.factorial : ℚ)) •
          (X 2 ^ k * (pderiv 0)^[k] ((pderiv 1)^[k] f)) := by
  unfold intertwinerH3
  refine Finset.sum_subset (Finset.range_subset.mpr (fun _ hx => Finset.mem_range.mpr (lt_of_lt_of_le hx hN))) ?_
  intro k _ hk
  have hlt : f.totalDegree < k := by rw [Finset.mem_range] at hk; omega
  rw [pderiv_iterate_eq_zero_of_totalDegree_lt 1 hlt, pderiv_iterate_zero, mul_zero, smul_zero]

private lemma intertwinerH3Inv_eq_sum {N : ℕ} (f : MvPolynomial (Fin 3) ℚ)
    (hN : f.totalDegree + 1 ≤ N) :
    intertwinerH3Inv f =
      ∑ k ∈ Finset.range N,
        ((1 / 2 : ℚ) ^ k / (k.factorial : ℚ)) •
          (X 2 ^ k * (pderiv 0)^[k] ((pderiv 1)^[k] f)) := by
  unfold intertwinerH3Inv
  refine Finset.sum_subset (Finset.range_subset.mpr (fun _ hx => Finset.mem_range.mpr (lt_of_lt_of_le hx hN))) ?_
  intro k _ hk
  have hlt : f.totalDegree < k := by rw [Finset.mem_range] at hk; omega
  rw [pderiv_iterate_eq_zero_of_totalDegree_lt 1 hlt, pderiv_iterate_zero, mul_zero, smul_zero]

private lemma intertwinerH3_add (f g : MvPolynomial (Fin 3) ℚ) :
    intertwinerH3 (f + g) = intertwinerH3 f + intertwinerH3 g := by
  let N := max (f + g).totalDegree (max f.totalDegree g.totalDegree) + 1
  rw [intertwinerH3_eq_sum (N := N) (f + g) (by omega),
      intertwinerH3_eq_sum (N := N) f (by omega),
      intertwinerH3_eq_sum (N := N) g (by omega), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pderiv_iterate_add, pderiv_iterate_add, mul_add, smul_add]

private lemma intertwinerH3_smul (a : ℚ) (f : MvPolynomial (Fin 3) ℚ) :
    intertwinerH3 (a • f) = a • intertwinerH3 f := by
  let N := max (a • f).totalDegree f.totalDegree + 1
  rw [intertwinerH3_eq_sum (N := N) (a • f) (by omega), intertwinerH3_eq_sum (N := N) f (by omega), Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pderiv_iterate_smul, pderiv_iterate_smul, mul_smul_comm, smul_comm]

private lemma intertwinerH3_zero : intertwinerH3 0 = 0 := by
  simp [intertwinerH3]

private lemma intertwinerH3_C (a : ℚ) : intertwinerH3 (C a) = C a := by
  rw [intertwinerH3_eq_sum (N := 1) (C a) (by simp)]
  simp

private lemma intertwinerH3_X (i : Fin 3) : intertwinerH3 (X i) = X i := by
  rw [intertwinerH3_eq_sum (N := 2) (X i) (by simp [totalDegree_X])]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Function.iterate_zero, id_eq, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    one_smul, one_mul, Function.iterate_one]
  fin_cases i <;> simp

private lemma pderiv_intertwinerH3 (i : Fin 3) (hi : i ≠ 2) (f : MvPolynomial (Fin 3) ℚ) :
    pderiv i (intertwinerH3 f) = intertwinerH3 (pderiv i f) := by
  let N := max f.totalDegree (pderiv i f).totalDegree + 1
  rw [intertwinerH3_eq_sum (N := N) f (by omega), intertwinerH3_eq_sum (N := N) (pderiv i f) (by omega), map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Derivation.map_smul, pderiv_mul, pderiv_pow, pderiv_X_of_ne (Ne.symm hi), mul_zero, zero_mul, zero_add,
      pderiv_iterate_comm_one, pderiv_iterate_comm_one]

private lemma intertwinerH3_X2_mul (f : MvPolynomial (Fin 3) ℚ) :
    intertwinerH3 (X 2 * f) = X 2 * intertwinerH3 f := by
  let N := max (X 2 * f).totalDegree f.totalDegree + 1
  rw [intertwinerH3_eq_sum (N := N) (X 2 * f) (by omega), intertwinerH3_eq_sum (N := N) f (by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pderiv_iterate_X_ne_mul (by decide : (2 : Fin 3) ≠ 1),
      pderiv_iterate_X_ne_mul (by decide : (2 : Fin 3) ≠ 0), mul_smul_comm]
  congr 1; ring

private lemma intertwinerH3_X0_mul (f : MvPolynomial (Fin 3) ℚ) :
    intertwinerH3 (X 0 * f) = X 0 * intertwinerH3 f - (1 / 2 : ℚ) • (X 2 * pderiv 1 (intertwinerH3 f)) := by
  rw [pderiv_intertwinerH3 1 (by decide)]
  let N := max (X 0 * f).totalDegree (max f.totalDegree (pderiv 1 f).totalDegree) + 1
  rw [intertwinerH3_eq_sum (X 0 * f) (by omega : (X 0 * f).totalDegree + 1 ≤ N + 1),
      intertwinerH3_eq_sum f (by omega : f.totalDegree + 1 ≤ N + 1),
      intertwinerH3_eq_sum (pderiv 1 f) (by omega : (pderiv 1 f).totalDegree + 1 ≤ N)]
  rw [Finset.sum_range_succ' (n := N), Finset.sum_range_succ' (n := N)]
  have h1 :
      ∑ k ∈ Finset.range N,
        ((-1 / 2 : ℚ) ^ (k + 1) / ((k + 1).factorial : ℚ)) •
          (X 2 ^ (k + 1) * (pderiv 0)^[k + 1] ((pderiv 1)^[k + 1] (X 0 * f))) =
      (∑ k ∈ Finset.range N,
        ((-1 / 2 : ℚ) ^ (k + 1) / ((k + 1).factorial : ℚ)) •
          (X 0 * (X 2 ^ (k + 1) * (pderiv 0)^[k + 1] ((pderiv 1)^[k + 1] f)))) -
      (∑ k ∈ Finset.range N,
        ((1 / 2 : ℚ) * ((-1 / 2 : ℚ) ^ k / (k.factorial : ℚ))) •
          (X 2 * (X 2 ^ k * (pderiv 0)^[k] ((pderiv 1)^[k] (pderiv 1 f))))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pderiv_iterate_X_ne_mul (by decide : (0 : Fin 3) ≠ 1),
        pderiv_iterate_X_mul_succ, mul_add, smul_add, sub_eq_add_neg]
    congr 1
    · congr 1; ring
    · rw [mul_smul_comm, smul_smul, ← neg_smul,
          ← Function.iterate_succ_apply (f := pderiv 1)]
      have hc :
          (-1 / 2 : ℚ) ^ (k + 1) / ((k + 1).factorial : ℚ) * ((k + 1 : ℕ) : ℚ) =
            -((1 / 2 : ℚ) * ((-1 / 2 : ℚ) ^ k / (k.factorial : ℚ))) := by
        rw [Nat.factorial_succ, pow_succ]
        push_cast
        have hk0 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hfk0 : (k.factorial : ℚ) ≠ 0 := by positivity
        field_simp
      rw [hc]
      congr 1
      rw [pow_succ']
      ring
  rw [h1]
  simp only [Function.iterate_zero, id_eq, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    one_smul, one_mul, mul_add, Finset.mul_sum, Finset.smul_sum, mul_smul_comm, smul_smul]
  abel

private lemma intertwinerH3_X1_mul (f : MvPolynomial (Fin 3) ℚ) :
    intertwinerH3 (X 1 * f) = X 1 * intertwinerH3 f - (1 / 2 : ℚ) • (X 2 * pderiv 0 (intertwinerH3 f)) := by
  rw [pderiv_intertwinerH3 0 (by decide)]
  let N := max (X 1 * f).totalDegree (max f.totalDegree (pderiv 0 f).totalDegree) + 1
  rw [intertwinerH3_eq_sum (X 1 * f) (by omega : (X 1 * f).totalDegree + 1 ≤ N + 1),
      intertwinerH3_eq_sum f (by omega : f.totalDegree + 1 ≤ N + 1),
      intertwinerH3_eq_sum (pderiv 0 f) (by omega : (pderiv 0 f).totalDegree + 1 ≤ N)]
  rw [Finset.sum_range_succ' (n := N), Finset.sum_range_succ' (n := N)]
  have h1 :
      ∑ k ∈ Finset.range N,
        ((-1 / 2 : ℚ) ^ (k + 1) / ((k + 1).factorial : ℚ)) •
          (X 2 ^ (k + 1) * (pderiv 0)^[k + 1] ((pderiv 1)^[k + 1] (X 1 * f))) =
      (∑ k ∈ Finset.range N,
        ((-1 / 2 : ℚ) ^ (k + 1) / ((k + 1).factorial : ℚ)) •
          (X 1 * (X 2 ^ (k + 1) * (pderiv 0)^[k + 1] ((pderiv 1)^[k + 1] f)))) -
      (∑ k ∈ Finset.range N,
        ((1 / 2 : ℚ) * ((-1 / 2 : ℚ) ^ k / (k.factorial : ℚ))) •
          (X 2 * (X 2 ^ k * (pderiv 0)^[k] ((pderiv 1)^[k] (pderiv 0 f))))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pderiv_iterate_comm 0 1 (k + 1) (k + 1),
        pderiv_iterate_X_ne_mul (by decide : (1 : Fin 3) ≠ 0),
        pderiv_iterate_X_mul_succ, mul_add, smul_add, sub_eq_add_neg]
    congr 1
    · rw [pderiv_iterate_comm 1 0 (k + 1) (k + 1)]; congr 1; ring
    · rw [mul_smul_comm, smul_smul, ← neg_smul,
          pderiv_iterate_comm 1 0 k (k + 1),
          Function.iterate_succ_apply (f := pderiv 0),
          pderiv_iterate_comm_one 0 1 k f]
      have hc :
          (-1 / 2 : ℚ) ^ (k + 1) / ((k + 1).factorial : ℚ) * ((k + 1 : ℕ) : ℚ) =
            -((1 / 2 : ℚ) * ((-1 / 2 : ℚ) ^ k / (k.factorial : ℚ))) := by
        rw [Nat.factorial_succ, pow_succ]
        push_cast
        have hk0 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hfk0 : (k.factorial : ℚ) ≠ 0 := by positivity
        field_simp
      rw [hc]
      congr 1
      rw [pow_succ']
      ring
  rw [h1]
  simp only [Function.iterate_zero, id_eq, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    one_smul, one_mul, mul_add, Finset.mul_sum, Finset.smul_sum, mul_smul_comm, smul_smul]
  abel

private lemma intertwinerH3_exp_comp (c₁ c₂ : ℚ) (f : MvPolynomial (Fin 3) ℚ) :
    let E (c : ℚ) (h : MvPolynomial (Fin 3) ℚ) :=
      ∑ k ∈ Finset.range (h.totalDegree + 1),
        (c ^ k / (k.factorial : ℚ)) • (X 2 ^ k * (pderiv 0)^[k] ((pderiv 1)^[k] h))
    E c₁ (E c₂ f) = E (c₁ + c₂) f := by
  intro E
  have hE_eq : ∀ (c : ℚ) (h : MvPolynomial (Fin 3) ℚ) (N : ℕ), h.totalDegree + 1 ≤ N →
      E c h = ∑ k ∈ Finset.range N,
        (c ^ k / (k.factorial : ℚ)) • (X 2 ^ k * (pderiv 0)^[k] ((pderiv 1)^[k] h)) := by
    intro c h N hN
    refine Finset.sum_subset (Finset.range_subset.mpr (fun _ hx => Finset.mem_range.mpr (lt_of_lt_of_le hx hN))) ?_
    intro k _ hk
    have hlt : h.totalDegree < k := by rw [Finset.mem_range] at hk; omega
    rw [pderiv_iterate_eq_zero_of_totalDegree_lt 1 hlt, pderiv_iterate_zero, mul_zero, smul_zero]
  let N := max (E c₂ f).totalDegree f.totalDegree + 1
  rw [hE_eq c₁ (E c₂ f) N (by omega), hE_eq c₂ f N (by omega), hE_eq (c₁ + c₂) f N (by omega)]
  have hinner : ∀ k ∈ Finset.range N,
      (c₁ ^ k / (k.factorial : ℚ)) •
        (X 2 ^ k * (pderiv 0)^[k] ((pderiv 1)^[k]
          (∑ l ∈ Finset.range N,
            (c₂ ^ l / (l.factorial : ℚ)) • (X 2 ^ l * (pderiv 0)^[l] ((pderiv 1)^[l] f))))) =
      ∑ l ∈ Finset.range N,
        ((c₁ ^ k / (k.factorial : ℚ)) * (c₂ ^ l / (l.factorial : ℚ))) •
          (X 2 ^ (k + l) * (pderiv 0)^[k + l] ((pderiv 1)^[k + l] f)) := by
    intro k _
    have hsum1 : ∀ (i : Fin 3) (n : ℕ) (s : Finset ℕ) (F : ℕ → MvPolynomial (Fin 3) ℚ),
        (pderiv i)^[n] (∑ l ∈ s, F l) = ∑ l ∈ s, (pderiv i)^[n] (F l) := by
      intro i n s F
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, pderiv_iterate_add, ih, Finset.sum_insert ha]
    rw [hsum1, hsum1, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [pderiv_iterate_smul, pderiv_iterate_smul,
        pderiv_iterate_X_pow_ne_mul (by decide : (2 : Fin 3) ≠ 1),
        pderiv_iterate_X_pow_ne_mul (by decide : (2 : Fin 3) ≠ 0),
        pderiv_iterate_comm 1 0 k l, ← Function.iterate_add_apply,
        ← Function.iterate_add_apply, mul_smul_comm, smul_smul, pow_add, mul_assoc]
  rw [Finset.sum_congr rfl hinner]
  -- Reindex double sum by r = k + l
  let term (k l : ℕ) : MvPolynomial (Fin 3) ℚ :=
    ((c₁ ^ k / (k.factorial : ℚ)) * (c₂ ^ l / (l.factorial : ℚ))) •
      (X 2 ^ (k + l) * (pderiv 0)^[k + l] ((pderiv 1)^[k + l] f))
  have hvanish : ∀ k l, N ≤ k + l → term k l = 0 := by
    intro k l hkl
    have hlt : f.totalDegree < k + l := by omega
    simp only [term, pderiv_iterate_eq_zero_of_totalDegree_lt 1 hlt, pderiv_iterate_zero,
      mul_zero, smul_zero]
  have hreidx :
      ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, term k l =
      ∑ r ∈ Finset.range N, ∑ k ∈ Finset.range (r + 1), term k (r - k) := by
    rw [← Finset.sum_product']
    have hsub : ∀ p ∈ (Finset.range N ×ˢ Finset.range N),
        p.1 + p.2 < N ∨ term p.1 p.2 = 0 := by
      intro p _
      by_cases h : p.1 + p.2 < N
      · exact Or.inl h
      · exact Or.inr (hvanish p.1 p.2 (by omega))
    rw [← Finset.sum_filter_of_ne (p := fun p : ℕ × ℕ => p.1 + p.2 < N)
      (fun p hp hne => (hsub p hp).resolve_right hne)]
    rw [Finset.sum_sigma' (Finset.range N) (fun r => Finset.range (r + 1))]
    refine Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.1 + p₁.2 = p₂.1 + p₂.2 := congrArg Sigma.fst heq
      have h2 : p₁.1 = p₂.1 := by
        simpa using congrArg Sigma.snd heq
      ext <;> omega
    · intro ⟨r, k⟩ hrk
      simp only [Finset.mem_sigma, Finset.mem_range] at hrk
      refine ⟨(k, r - k), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
      · ext; · simp; omega
        · simp
    · intro p _
      simp only [Nat.add_sub_cancel_left]
  change ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, term k l = _
  rw [hreidx]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hterm : ∀ k ∈ Finset.range (r + 1),
      term k (r - k) =
        ((c₁ ^ k / (k.factorial : ℚ)) * (c₂ ^ (r - k) / ((r - k).factorial : ℚ))) •
          (X 2 ^ r * (pderiv 0)^[r] ((pderiv 1)^[r] f)) := by
    intro k hk
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [term, Nat.add_sub_cancel' hkr]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul]
  congr 1
  have hbinom :
      ∑ k ∈ Finset.range (r + 1),
        (c₁ ^ k / (k.factorial : ℚ)) * (c₂ ^ (r - k) / ((r - k).factorial : ℚ)) =
      (c₁ + c₂) ^ r / (r.factorial : ℚ) := by
    rw [add_pow, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hch : (Nat.choose r k : ℚ) * (k.factorial : ℚ) * ((r - k).factorial : ℚ) =
        (r.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkr
    have hfk : (k.factorial : ℚ) ≠ 0 := by positivity
    have hfrk : ((r - k).factorial : ℚ) ≠ 0 := by positivity
    have hfr : (r.factorial : ℚ) ≠ 0 := by positivity
    field_simp
    linear_combination c₁ ^ k * c₂ ^ (r - k) * hch.symm
  exact hbinom

private lemma intertwinerH3_inv_pair (f : MvPolynomial (Fin 3) ℚ) :
    intertwinerH3 (intertwinerH3Inv f) = f ∧ intertwinerH3Inv (intertwinerH3 f) = f := by
  have h1 := intertwinerH3_exp_comp (-1 / 2) (1 / 2) f
  have h2 := intertwinerH3_exp_comp (1 / 2) (-1 / 2) f
  dsimp only at h1 h2
  have h0 : ∀ h : MvPolynomial (Fin 3) ℚ,
      ∑ k ∈ Finset.range (h.totalDegree + 1),
        ((0 : ℚ) ^ k / (k.factorial : ℚ)) • (X 2 ^ k * (pderiv 0)^[k] ((pderiv 1)^[k] h)) = h := by
    intro h
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [zero_pow hk]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
  refine ⟨?_, ?_⟩
  · unfold intertwinerH3 intertwinerH3Inv
    rw [h1]
    have hadd0 : (-1 / 2 : ℚ) + (1 / 2 : ℚ) = 0 := by norm_num
    rw [hadd0]
    exact h0 f
  · unfold intertwinerH3 intertwinerH3Inv
    rw [h2]
    have hadd0 : (1 / 2 : ℚ) + (-1 / 2 : ℚ) = 0 := by norm_num
    rw [hadd0]
    exact h0 f

/-! ### Section 4: Weyl Star Product `starWeylH3` & Exact Gauge Equivalence -/

private lemma starWeylH3_eq_sum {N : ℕ} (f g : MvPolynomial (Fin 3) ℚ)
    (hN : f.totalDegree + 1 ≤ N) :
    starWeylH3 f g =
      ∑ k ∈ Finset.range N,
        ((1 / 2 : ℚ) ^ k / (k.factorial : ℚ)) •
          (X 2 ^ k *
            ∑ j ∈ Finset.range (k + 1),
              ((-1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ)) •
                ((pderiv 0)^[j] ((pderiv 1)^[k - j] f) *
                  (pderiv 0)^[k - j] ((pderiv 1)^[j] g))) := by
  unfold starWeylH3
  refine Finset.sum_subset (Finset.range_subset.mpr (fun _ hx => Finset.mem_range.mpr (lt_of_lt_of_le hx hN))) ?_
  intro k _ hk
  have hlt : f.totalDegree < k := by rw [Finset.mem_range] at hk; omega
  have hinner : ∑ j ∈ Finset.range (k + 1),
      ((-1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ)) •
        ((pderiv 0)^[j] ((pderiv 1)^[k - j] f) *
          (pderiv 0)^[k - j] ((pderiv 1)^[j] g)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hzero : (pderiv 0)^[j] ((pderiv 1)^[k - j] f) = 0 := by
      by_cases hj0 : j = 0
      · subst hj0
        simp only [Nat.sub_zero, Function.iterate_zero, id_eq]
        exact pderiv_iterate_eq_zero_of_totalDegree_lt 1 hlt
      · ext m
        rw [coeff_zero]
        by_contra hne
        have h1 := coeff_pderiv_iterate_totalDegree_bound 0 j ((pderiv 1)^[k - j] f) m hne
        have hle_deg : ((pderiv 1)^[k - j] f).totalDegree ≤ f.totalDegree - (k - j) := by
          apply Finset.sup_le
          intro s hs
          have hbd := coeff_pderiv_iterate_totalDegree_bound 1 (k - j) f s (mem_support_iff.mp hs)
          omega
        omega
    rw [hzero, zero_mul, smul_zero]
  rw [hinner, mul_zero, smul_zero]

private lemma starWeylH3_zero_left (g : MvPolynomial (Fin 3) ℚ) : starWeylH3 0 g = 0 := by
  simp [starWeylH3]

private lemma starWeylH3_add_left (f₁ f₂ g : MvPolynomial (Fin 3) ℚ) :
    starWeylH3 (f₁ + f₂) g = starWeylH3 f₁ g + starWeylH3 f₂ g := by
  let N := max (f₁ + f₂).totalDegree (max f₁.totalDegree f₂.totalDegree) + 1
  rw [starWeylH3_eq_sum (N := N) (f₁ + f₂) g (by omega),
      starWeylH3_eq_sum (N := N) f₁ g (by omega),
      starWeylH3_eq_sum (N := N) f₂ g (by omega), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← smul_add, ← mul_add, ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pderiv_iterate_add, pderiv_iterate_add, add_mul, smul_add]

private lemma starWeylH3_smul_left (a : ℚ) (f g : MvPolynomial (Fin 3) ℚ) :
    starWeylH3 (a • f) g = a • starWeylH3 f g := by
  let N := max (a • f).totalDegree f.totalDegree + 1
  rw [starWeylH3_eq_sum (N := N) (a • f) g (by omega), starWeylH3_eq_sum (N := N) f g (by omega), Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_comm]
  congr 1
  rw [← mul_smul_comm, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pderiv_iterate_smul, pderiv_iterate_smul, smul_mul_assoc, smul_comm]

private lemma starWeylH3_C_left (a : ℚ) (g : MvPolynomial (Fin 3) ℚ) :
    starWeylH3 (C a) g = C a * g := by
  rw [starWeylH3_eq_sum (N := 1) (C a) g (by simp)]
  simp

private lemma starWeylH3_X0_left (g : MvPolynomial (Fin 3) ℚ) :
    starWeylH3 (X 0) g = X 0 * g + (1 / 2 : ℚ) • (X 2 * pderiv 1 g) := by
  rw [starWeylH3_eq_sum (N := 2) (X 0) g (by simp [totalDegree_X])]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp [Finset.sum_range_succ]

private lemma starWeylH3_X1_left (g : MvPolynomial (Fin 3) ℚ) :
    starWeylH3 (X 1) g = X 1 * g - (1 / 2 : ℚ) • (X 2 * pderiv 0 g) := by
  rw [starWeylH3_eq_sum (N := 2) (X 1) g (by simp [totalDegree_X])]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp [Finset.sum_range_succ, sub_eq_add_neg]

private lemma starWeylH3_X2_left (g : MvPolynomial (Fin 3) ℚ) :
    starWeylH3 (X 2) g = X 2 * g := by
  rw [starWeylH3_eq_sum (N := 2) (X 2) g (by simp [totalDegree_X])]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp [Finset.sum_range_succ]

private lemma starWeylH3_X2_mul_left (f g : MvPolynomial (Fin 3) ℚ) :
    starWeylH3 (X 2 * f) g = X 2 * starWeylH3 f g := by
  let N := max (X 2 * f).totalDegree f.totalDegree + 1
  rw [starWeylH3_eq_sum (N := N) (X 2 * f) g (by omega), starWeylH3_eq_sum (N := N) f g (by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm]
  congr 1
  rw [← mul_assoc, mul_comm (X 2) (X 2 ^ k), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pderiv_iterate_X_ne_mul (by decide : (2 : Fin 3) ≠ 1),
      pderiv_iterate_X_ne_mul (by decide : (2 : Fin 3) ≠ 0), mul_smul_comm]
  congr 1; ring

private lemma pderiv_starWeylH3 (i : Fin 3) (hi : i ≠ 2) (f g : MvPolynomial (Fin 3) ℚ) :
    pderiv i (starWeylH3 f g) = starWeylH3 (pderiv i f) g + starWeylH3 f (pderiv i g) := by
  let N := max f.totalDegree (pderiv i f).totalDegree + 1
  rw [starWeylH3_eq_sum (N := N) f g (by omega),
      starWeylH3_eq_sum (N := N) (pderiv i f) g (by omega),
      starWeylH3_eq_sum (N := N) f (pderiv i g) (by omega), map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Derivation.map_smul, pderiv_mul, pderiv_pow, pderiv_X_of_ne (Ne.symm hi), mul_zero, zero_mul, zero_add,
      map_sum, ← smul_add, ← mul_add, ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.map_smul, pderiv_mul, pderiv_iterate_comm_one, pderiv_iterate_comm_one,
      pderiv_iterate_comm_one, pderiv_iterate_comm_one, smul_add, add_comm]

private lemma starWeylH3_X0_mul_left (f g : MvPolynomial (Fin 3) ℚ) :
    starWeylH3 (X 0 * f) g = X 0 * starWeylH3 f g + (1 / 2 : ℚ) • (X 2 * starWeylH3 f (pderiv 1 g)) := by
  let N := max (X 0 * f).totalDegree f.totalDegree + 1
  rw [starWeylH3_eq_sum (X 0 * f) g (by omega : (X 0 * f).totalDegree + 1 ≤ N + 1),
      starWeylH3_eq_sum f g (by omega : f.totalDegree + 1 ≤ N + 1),
      starWeylH3_eq_sum f (pderiv 1 g) (by omega : f.totalDegree + 1 ≤ N)]
  rw [Finset.sum_range_succ' (n := N), Finset.sum_range_succ' (n := N)]
  have h1 :
      ∑ k ∈ Finset.range N,
        ((1 / 2 : ℚ) ^ (k + 1) / ((k + 1).factorial : ℚ)) •
          (X 2 ^ (k + 1) *
            ∑ j ∈ Finset.range (k + 2),
              ((-1 : ℚ) ^ (k + 1 - j) * (Nat.choose (k + 1) j : ℚ)) •
                ((pderiv 0)^[j] ((pderiv 1)^[k + 1 - j] (X 0 * f)) *
                  (pderiv 0)^[k + 1 - j] ((pderiv 1)^[j] g))) =
      (∑ k ∈ Finset.range N,
        ((1 / 2 : ℚ) ^ (k + 1) / ((k + 1).factorial : ℚ)) •
          (X 0 * (X 2 ^ (k + 1) *
            ∑ j ∈ Finset.range (k + 2),
              ((-1 : ℚ) ^ (k + 1 - j) * (Nat.choose (k + 1) j : ℚ)) •
                ((pderiv 0)^[j] ((pderiv 1)^[k + 1 - j] f) *
                  (pderiv 0)^[k + 1 - j] ((pderiv 1)^[j] g))))) +
      (∑ k ∈ Finset.range N,
        ((1 / 2 : ℚ) * ((1 / 2 : ℚ) ^ k / (k.factorial : ℚ))) •
          (X 2 * (X 2 ^ k *
            ∑ j ∈ Finset.range (k + 1),
              ((-1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ)) •
                ((pderiv 0)^[j] ((pderiv 1)^[k - j] f) *
                  (pderiv 0)^[k - j] ((pderiv 1)^[j] (pderiv 1 g)))))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hinner :
        ∑ j ∈ Finset.range (k + 2),
          ((-1 : ℚ) ^ (k + 1 - j) * (Nat.choose (k + 1) j : ℚ)) •
            ((pderiv 0)^[j] ((pderiv 1)^[k + 1 - j] (X 0 * f)) *
              (pderiv 0)^[k + 1 - j] ((pderiv 1)^[j] g)) =
        X 0 * (∑ j ∈ Finset.range (k + 2),
          ((-1 : ℚ) ^ (k + 1 - j) * (Nat.choose (k + 1) j : ℚ)) •
            ((pderiv 0)^[j] ((pderiv 1)^[k + 1 - j] f) *
              (pderiv 0)^[k + 1 - j] ((pderiv 1)^[j] g))) +
        ((k + 1 : ℕ) : ℚ) • (∑ j ∈ Finset.range (k + 1),
          ((-1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ)) •
            ((pderiv 0)^[j] ((pderiv 1)^[k - j] f) *
              (pderiv 0)^[k - j] ((pderiv 1)^[j] (pderiv 1 g)))) := by
      rw [Finset.sum_range_succ' (n := k + 1), Finset.sum_range_succ' (n := k + 1),
          mul_add, Finset.mul_sum, Finset.smul_sum]
      simp only [Function.iterate_zero, id_eq, Nat.sub_zero, Nat.choose_zero_right,
        pderiv_iterate_X_ne_mul (by decide : (0 : Fin 3) ≠ 1), mul_smul_comm]
      have htail :
          ∑ j ∈ Finset.range (k + 1),
            ((-1 : ℚ) ^ (k + 1 - (j + 1)) * (Nat.choose (k + 1) (j + 1) : ℚ)) •
              ((pderiv 0)^[j + 1] (X 0 * (pderiv 1)^[k + 1 - (j + 1)] f) *
                (pderiv 0)^[k + 1 - (j + 1)] ((pderiv 1)^[j + 1] g)) =
          (∑ j ∈ Finset.range (k + 1),
            ((-1 : ℚ) ^ (k + 1 - (j + 1)) * (Nat.choose (k + 1) (j + 1) : ℚ)) •
              (X 0 * ((pderiv 0)^[j + 1] ((pderiv 1)^[k + 1 - (j + 1)] f) *
                (pderiv 0)^[k + 1 - (j + 1)] ((pderiv 1)^[j + 1] g)))) +
          (∑ j ∈ Finset.range (k + 1),
            ((k + 1 : ℕ) : ℚ) •
              (((-1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ)) •
                ((pderiv 0)^[j] ((pderiv 1)^[k - j] f) *
                  (pderiv 0)^[k - j] ((pderiv 1)^[j] (pderiv 1 g))))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pderiv_iterate_X_mul_succ, add_mul, smul_add]
        congr 1
        · congr 1; ring
        · rw [Nat.succ_sub_succ_eq_sub, smul_mul_assoc, smul_smul, smul_smul,
              ← Function.iterate_succ_apply (f := pderiv 1)]
          congr 1
          have hch : (Nat.choose (k + 1) (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) =
              ((k + 1 : ℕ) : ℚ) * (Nat.choose k j : ℚ) := by
            have := Nat.add_one_mul_choose_eq k j
            have h2 : (k + 1) * Nat.choose k j = Nat.choose (k + 1) (j + 1) * (j + 1) := by
              linarith
            exact_mod_cast h2.symm
          linear_combination (-1 : ℚ) ^ (k - j) * hch
      rw [htail]
      have h0eq :
          ((-1 : ℚ) ^ (k + 1) * ((1 : ℕ) : ℚ)) • (X 0 * (pderiv 1)^[k + 1] f * (pderiv 0)^[k + 1] g) =
            ((-1 : ℚ) ^ (k + 1) * ((1 : ℕ) : ℚ)) • (X 0 * ((pderiv 1)^[k + 1] f * (pderiv 0)^[k + 1] g)) := by
        congr 1; ring
      rw [h0eq]
      abel
    rw [hinner, mul_add, smul_add]
    congr 1
    · congr 1; ring
    · rw [mul_smul_comm, smul_smul]
      have hc :
          (1 / 2 : ℚ) ^ (k + 1) / ((k + 1).factorial : ℚ) * ((k + 1 : ℕ) : ℚ) =
            (1 / 2 : ℚ) * ((1 / 2 : ℚ) ^ k / (k.factorial : ℚ)) := by
        rw [Nat.factorial_succ, pow_succ]
        push_cast
        have hk0 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hfk0 : (k.factorial : ℚ) ≠ 0 := by positivity
        field_simp
      rw [hc]
      congr 1
      rw [pow_succ']
      ring
  rw [h1, mul_add, Finset.mul_sum (a := X 0), Finset.mul_sum (a := X 2), Finset.smul_sum]
  simp only [zero_add, Finset.sum_range_one, Function.iterate_zero, id_eq, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, one_smul, one_mul, Nat.sub_self, Nat.choose_self,
    mul_one, mul_smul_comm, smul_smul, mul_assoc]
  abel

private lemma starWeylH3_X1_mul_left (f g : MvPolynomial (Fin 3) ℚ) :
    starWeylH3 (X 1 * f) g = X 1 * starWeylH3 f g - (1 / 2 : ℚ) • (X 2 * starWeylH3 f (pderiv 0 g)) := by
  let N := max (X 1 * f).totalDegree f.totalDegree + 1
  rw [starWeylH3_eq_sum (X 1 * f) g (by omega : (X 1 * f).totalDegree + 1 ≤ N + 1),
      starWeylH3_eq_sum f g (by omega : f.totalDegree + 1 ≤ N + 1),
      starWeylH3_eq_sum f (pderiv 0 g) (by omega : f.totalDegree + 1 ≤ N)]
  rw [Finset.sum_range_succ' (n := N), Finset.sum_range_succ' (n := N)]
  have h1 :
      ∑ k ∈ Finset.range N,
        ((1 / 2 : ℚ) ^ (k + 1) / ((k + 1).factorial : ℚ)) •
          (X 2 ^ (k + 1) *
            ∑ j ∈ Finset.range (k + 2),
              ((-1 : ℚ) ^ (k + 1 - j) * (Nat.choose (k + 1) j : ℚ)) •
                ((pderiv 0)^[j] ((pderiv 1)^[k + 1 - j] (X 1 * f)) *
                  (pderiv 0)^[k + 1 - j] ((pderiv 1)^[j] g))) =
      (∑ k ∈ Finset.range N,
        ((1 / 2 : ℚ) ^ (k + 1) / ((k + 1).factorial : ℚ)) •
          (X 1 * (X 2 ^ (k + 1) *
            ∑ j ∈ Finset.range (k + 2),
              ((-1 : ℚ) ^ (k + 1 - j) * (Nat.choose (k + 1) j : ℚ)) •
                ((pderiv 0)^[j] ((pderiv 1)^[k + 1 - j] f) *
                  (pderiv 0)^[k + 1 - j] ((pderiv 1)^[j] g))))) -
      (∑ k ∈ Finset.range N,
        ((1 / 2 : ℚ) * ((1 / 2 : ℚ) ^ k / (k.factorial : ℚ))) •
          (X 2 * (X 2 ^ k *
            ∑ j ∈ Finset.range (k + 1),
              ((-1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ)) •
                ((pderiv 0)^[j] ((pderiv 1)^[k - j] f) *
                  (pderiv 0)^[k - j] ((pderiv 1)^[j] (pderiv 0 g)))))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hinner :
        ∑ j ∈ Finset.range (k + 2),
          ((-1 : ℚ) ^ (k + 1 - j) * (Nat.choose (k + 1) j : ℚ)) •
            ((pderiv 0)^[j] ((pderiv 1)^[k + 1 - j] (X 1 * f)) *
              (pderiv 0)^[k + 1 - j] ((pderiv 1)^[j] g)) =
        X 1 * (∑ j ∈ Finset.range (k + 2),
          ((-1 : ℚ) ^ (k + 1 - j) * (Nat.choose (k + 1) j : ℚ)) •
            ((pderiv 0)^[j] ((pderiv 1)^[k + 1 - j] f) *
              (pderiv 0)^[k + 1 - j] ((pderiv 1)^[j] g))) -
        ((k + 1 : ℕ) : ℚ) • (∑ j ∈ Finset.range (k + 1),
          ((-1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ)) •
            ((pderiv 0)^[j] ((pderiv 1)^[k - j] f) *
              (pderiv 0)^[k - j] ((pderiv 1)^[j] (pderiv 0 g)))) := by
      rw [Finset.sum_range_succ (n := k + 1), Finset.sum_range_succ (n := k + 1),
          mul_add, Finset.mul_sum, Finset.smul_sum]
      simp only [Function.iterate_zero, id_eq, Nat.sub_self, Nat.choose_self,
        pderiv_iterate_X_ne_mul (by decide : (1 : Fin 3) ≠ 0), mul_smul_comm]
      have hhead :
          ∑ j ∈ Finset.range (k + 1),
            ((-1 : ℚ) ^ (k + 1 - j) * (Nat.choose (k + 1) j : ℚ)) •
              ((pderiv 0)^[j] ((pderiv 1)^[k + 1 - j] (X 1 * f)) *
                (pderiv 0)^[k + 1 - j] ((pderiv 1)^[j] g)) =
          (∑ j ∈ Finset.range (k + 1),
            ((-1 : ℚ) ^ (k + 1 - j) * (Nat.choose (k + 1) j : ℚ)) •
              (X 1 * ((pderiv 0)^[j] ((pderiv 1)^[k + 1 - j] f) *
                (pderiv 0)^[k + 1 - j] ((pderiv 1)^[j] g)))) -
          (∑ j ∈ Finset.range (k + 1),
            ((k + 1 : ℕ) : ℚ) •
              (((-1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ)) •
                ((pderiv 0)^[j] ((pderiv 1)^[k - j] f) *
                  (pderiv 0)^[k - j] ((pderiv 1)^[j] (pderiv 0 g))))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub : k + 1 - j = (k - j) + 1 := by omega
        rw [hsub, pderiv_iterate_X_mul_succ, pderiv_iterate_add,
            pderiv_iterate_X_ne_mul (by decide : (1 : Fin 3) ≠ 0),
            pderiv_iterate_smul, add_mul, smul_add, sub_eq_add_neg]
        congr 1
        · congr 1; ring
        · rw [smul_mul_assoc, smul_smul, smul_smul, ← neg_smul,
              pderiv_iterate_comm 0 1 (k - j + 1) j,
              Function.iterate_succ_apply (f := pderiv 0),
              pderiv_iterate_comm 1 0 j (k - j)]
          congr 1
          have hch : (Nat.choose (k + 1) j : ℚ) * ((k - j + 1 : ℕ) : ℚ) =
              ((k + 1 : ℕ) : ℚ) * (Nat.choose k j : ℚ) := by
            have h1 := Nat.choose_symm hjk
            have h2 := Nat.choose_symm (show j ≤ k + 1 by omega)
            have h3 := Nat.add_one_mul_choose_eq k (k - j)
            have h4 : k + 1 - j = (k - j) + 1 := by omega
            have h5 : Nat.choose (k + 1) j * (k - j + 1) = (k + 1) * Nat.choose k j := by
              rw [← h2, h4, ← h1]; linarith
            exact_mod_cast h5
          rw [pow_succ]
          linear_combination -((-1 : ℚ) ^ (k - j) * hch)
      rw [hhead]
      have hlast : X 1 * ((pderiv 0)^[k + 1] f * (pderiv 1)^[k + 1] g) =
          X 1 * (pderiv 0)^[k + 1] f * (pderiv 1)^[k + 1] g := by ring
      rw [hlast]
      abel
    rw [hinner, mul_sub, smul_sub]
    congr 1
    · congr 1; ring
    · rw [mul_smul_comm, smul_smul]
      have hc :
          (1 / 2 : ℚ) ^ (k + 1) / ((k + 1).factorial : ℚ) * ((k + 1 : ℕ) : ℚ) =
            (1 / 2 : ℚ) * ((1 / 2 : ℚ) ^ k / (k.factorial : ℚ)) := by
        rw [Nat.factorial_succ, pow_succ]
        push_cast
        have hk0 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hfk0 : (k.factorial : ℚ) ≠ 0 := by positivity
        field_simp
      rw [hc]
      congr 1
      rw [pow_succ']
      ring
  rw [h1, mul_add, Finset.mul_sum (a := X 1), Finset.mul_sum (a := X 2), Finset.smul_sum]
  simp only [zero_add, Finset.sum_range_one, Function.iterate_zero, id_eq, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, one_smul, one_mul, Nat.sub_self, Nat.choose_self,
    mul_one, mul_smul_comm, smul_smul, mul_assoc]
  abel

private lemma starWeylH3_assoc_X (i : Fin 3) (f g : MvPolynomial (Fin 3) ℚ) :
    starWeylH3 (starWeylH3 (X i) f) g = starWeylH3 (X i) (starWeylH3 f g) := by
  match i with
  | 0 =>
    rw [starWeylH3_X0_left, starWeylH3_X0_left, starWeylH3_add_left, starWeylH3_smul_left,
        starWeylH3_X0_mul_left, starWeylH3_X2_mul_left, pderiv_starWeylH3 1 (by decide),
        mul_add, smul_add]
    abel
  | 1 =>
    rw [starWeylH3_X1_left, starWeylH3_X1_left, sub_eq_add_neg, starWeylH3_add_left,
        ← neg_one_smul ℚ, starWeylH3_smul_left, neg_one_smul, starWeylH3_smul_left,
        starWeylH3_X1_mul_left, starWeylH3_X2_mul_left, pderiv_starWeylH3 0 (by decide),
        mul_add, smul_add]
    abel
  | 2 =>
    rw [starWeylH3_X2_left, starWeylH3_X2_mul_left, starWeylH3_X2_left]

private lemma intertwinerH3_starWeylH3_X (i : Fin 3) (g : MvPolynomial (Fin 3) ℚ) :
    intertwinerH3 (starWeylH3 (X i) g) = starStdH3 (intertwinerH3 (X i)) (intertwinerH3 g) := by
  rw [intertwinerH3_X]
  match i with
  | 0 =>
    rw [starWeylH3_X0_left, starStdH3_X0_left, intertwinerH3_add, intertwinerH3_smul,
        intertwinerH3_X0_mul, intertwinerH3_X2_mul, pderiv_intertwinerH3 1 (by decide)]
    abel
  | 1 =>
    rw [starWeylH3_X1_left, starStdH3_X1_left, sub_eq_add_neg, intertwinerH3_add,
        ← neg_one_smul ℚ, intertwinerH3_smul, neg_one_smul, intertwinerH3_smul,
        intertwinerH3_X1_mul, intertwinerH3_X2_mul, pderiv_intertwinerH3 0 (by decide)]
    have hhalf : (1 / 2 : ℚ) • (X 2 * intertwinerH3 (pderiv 0 g)) +
        (1 / 2 : ℚ) • (X 2 * intertwinerH3 (pderiv 0 g)) = X 2 * intertwinerH3 (pderiv 0 g) := by
      rw [← add_smul]; norm_num
    conv_rhs => rw [← hhalf]
    abel
  | 2 =>
    rw [starWeylH3_X2_left, starStdH3_X2_left, intertwinerH3_X2_mul]

private lemma intertwinerH3_starWeylH3 (f g : MvPolynomial (Fin 3) ℚ) :
    intertwinerH3 (starWeylH3 f g) = starStdH3 (intertwinerH3 f) (intertwinerH3 g) := by
  induction f using mvpoly_strong_induction with
  | h0 => simp [starWeylH3_zero_left, intertwinerH3_zero, starStdH3_zero_left]
  | hadd f₁ f₂ ih₁ ih₂ =>
      simp only [starWeylH3_add_left, intertwinerH3_add, starStdH3_add_left, ih₁, ih₂]
  | hC a =>
      rw [starWeylH3_C_left, intertwinerH3_C, starStdH3_C_left, ← smul_eq_C_mul,
          ← smul_eq_C_mul, intertwinerH3_smul]
  | hstep i f ih =>
      match i with
      | 0 =>
        have hX0 : X 0 * f = starWeylH3 (X 0) f - (1 / 2 : ℚ) • starWeylH3 (X 2) (pderiv 1 f) := by
          rw [starWeylH3_X0_left, starWeylH3_X2_left]; abel
        rw [hX0, sub_eq_add_neg, starWeylH3_add_left, ← neg_one_smul ℚ, starWeylH3_smul_left,
            starWeylH3_smul_left, intertwinerH3_add, intertwinerH3_smul, intertwinerH3_smul,
            intertwinerH3_add, intertwinerH3_smul, intertwinerH3_smul,
            starStdH3_add_left, starStdH3_smul_left, starStdH3_smul_left,
            starWeylH3_assoc_X, starWeylH3_assoc_X,
            intertwinerH3_starWeylH3_X, intertwinerH3_starWeylH3_X,
            intertwinerH3_starWeylH3_X, intertwinerH3_starWeylH3_X,
            ih f le_rfl, ih (pderiv 1 f) (pderiv_totalDegree_le 1 f),
            starStdH3_assoc, starStdH3_assoc]
      | 1 =>
        have hX1 : X 1 * f = starWeylH3 (X 1) f + (1 / 2 : ℚ) • starWeylH3 (X 2) (pderiv 0 f) := by
          rw [starWeylH3_X1_left, starWeylH3_X2_left]; abel
        rw [hX1, starWeylH3_add_left, starWeylH3_smul_left, intertwinerH3_add, intertwinerH3_smul,
            intertwinerH3_add, intertwinerH3_smul, starStdH3_add_left, starStdH3_smul_left,
            starWeylH3_assoc_X, starWeylH3_assoc_X,
            intertwinerH3_starWeylH3_X, intertwinerH3_starWeylH3_X,
            intertwinerH3_starWeylH3_X, intertwinerH3_starWeylH3_X,
            ih f le_rfl, ih (pderiv 0 f) (pderiv_totalDegree_le 0 f),
            starStdH3_assoc, starStdH3_assoc]
      | 2 =>
        have hX2 : X 2 * f = starWeylH3 (X 2) f := (starWeylH3_X2_left f).symm
        rw [hX2, starWeylH3_assoc_X, intertwinerH3_starWeylH3_X, intertwinerH3_starWeylH3_X,
            ih f le_rfl, starStdH3_assoc]

private lemma starWeylH3_assoc (f g h : MvPolynomial (Fin 3) ℚ) :
    starWeylH3 (starWeylH3 f g) h = starWeylH3 f (starWeylH3 g h) := by
  have h1 : intertwinerH3 (starWeylH3 (starWeylH3 f g) h) =
      intertwinerH3 (starWeylH3 f (starWeylH3 g h)) := by
    simp only [intertwinerH3_starWeylH3, starStdH3_assoc]
  have h2 := congrArg intertwinerH3Inv h1
  rwa [(intertwinerH3_inv_pair _).2, (intertwinerH3_inv_pair _).2] at h2

private lemma weyl_witnesses :
    starWeylH3 (X 0) (X 1) = X 0 * X 1 + (1 / 2 : ℚ) • X 2 ∧
    intertwinerH3 (X 0 * X 1) = X 0 * X 1 - (1 / 2 : ℚ) • X 2 := by
  refine ⟨?_, ?_⟩
  · rw [starWeylH3_X0_left, pderiv_X_self, mul_one]
  · rw [intertwinerH3_X0_mul, intertwinerH3_X, pderiv_X_self, mul_one]

/-! ### Section 5: Non-Nilpotent Affine Lie Algebra $\mathfrak{aff}_1$ ($[h, e] = e$) -/

private lemma eulerE_add (f g : MvPolynomial (Fin 2) ℚ) : eulerE (f + g) = eulerE f + eulerE g := by
  simp [eulerE, map_add, mul_add]

private lemma eulerE_smul (a : ℚ) (f : MvPolynomial (Fin 2) ℚ) : eulerE (a • f) = a • eulerE f := by
  simp [eulerE]

private lemma eulerE_zero : eulerE 0 = 0 := by simp [eulerE]

private lemma eulerE_iterate_add (k : ℕ) (f g : MvPolynomial (Fin 2) ℚ) :
    eulerE^[k] (f + g) = eulerE^[k] f + eulerE^[k] g := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, eulerE_add]

private lemma eulerE_iterate_smul (k : ℕ) (a : ℚ) (f : MvPolynomial (Fin 2) ℚ) :
    eulerE^[k] (a • f) = a • eulerE^[k] f := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, eulerE_smul]

private lemma eulerE_iterate_zero (k : ℕ) : eulerE^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, eulerE_zero]

private lemma eulerE_monomial_pow (a b : ℕ) :
    eulerE (X 0 ^ a * X 1 ^ b) = (b : ℚ) • (X 0 ^ a * X 1 ^ b) := by
  unfold eulerE
  rw [pderiv_mul, pderiv_pow, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, zero_mul,
      zero_add, pderiv_pow, pderiv_X_self, mul_one]
  cases b with
  | zero => simp
  | succ b =>
      rw [Nat.add_sub_cancel, Algebra.smul_def, map_natCast, pow_succ']
      ring

private lemma eulerE_iterate_monomial_pow (k a b : ℕ) :
    eulerE^[k] (X 0 ^ a * X 1 ^ b) = ((b : ℚ) ^ k) • (X 0 ^ a * X 1 ^ b) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, eulerE_smul, eulerE_monomial_pow, smul_smul, pow_succ]

private lemma starStdAff1_eq_sum {N : ℕ} (f g : MvPolynomial (Fin 2) ℚ)
    (hN : g.totalDegree + 1 ≤ N) :
    starStdAff1 f g =
      ∑ k ∈ Finset.range N,
        ((-1 : ℚ) ^ k / (k.factorial : ℚ)) • (eulerE^[k] f * (pderiv 0)^[k] g) := by
  unfold starStdAff1
  refine Finset.sum_subset (Finset.range_subset.mpr (fun _ hx => Finset.mem_range.mpr (lt_of_lt_of_le hx hN))) ?_
  intro k _ hk
  have hlt : g.totalDegree < k := by rw [Finset.mem_range] at hk; omega
  rw [pderiv_iterate_eq_zero_of_totalDegree_lt 0 hlt, mul_zero, smul_zero]

private lemma starStdAff1_add_left (f₁ f₂ g : MvPolynomial (Fin 2) ℚ) :
    starStdAff1 (f₁ + f₂) g = starStdAff1 f₁ g + starStdAff1 f₂ g := by
  unfold starStdAff1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eulerE_iterate_add, add_mul, smul_add]

private lemma starStdAff1_add_right (f g₁ g₂ : MvPolynomial (Fin 2) ℚ) :
    starStdAff1 f (g₁ + g₂) = starStdAff1 f g₁ + starStdAff1 f g₂ := by
  let N := max (g₁ + g₂).totalDegree (max g₁.totalDegree g₂.totalDegree) + 1
  rw [starStdAff1_eq_sum (N := N) f (g₁ + g₂) (by omega),
      starStdAff1_eq_sum (N := N) f g₁ (by omega),
      starStdAff1_eq_sum (N := N) f g₂ (by omega), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pderiv_iterate_add, mul_add, smul_add]

private lemma starStdAff1_smul_left (a : ℚ) (f g : MvPolynomial (Fin 2) ℚ) :
    starStdAff1 (a • f) g = a • starStdAff1 f g := by
  unfold starStdAff1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eulerE_iterate_smul, smul_mul_assoc, smul_comm]

private lemma starStdAff1_smul_right (a : ℚ) (f g : MvPolynomial (Fin 2) ℚ) :
    starStdAff1 f (a • g) = a • starStdAff1 f g := by
  let N := max (a • g).totalDegree g.totalDegree + 1
  rw [starStdAff1_eq_sum (N := N) f (a • g) (by omega), starStdAff1_eq_sum (N := N) f g (by omega), Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pderiv_iterate_smul, mul_smul_comm, smul_comm]

private lemma starStdAff1_zero_left (g : MvPolynomial (Fin 2) ℚ) : starStdAff1 0 g = 0 := by
  simp [starStdAff1, eulerE_iterate_zero]

private lemma starStdAff1_zero_right (f : MvPolynomial (Fin 2) ℚ) : starStdAff1 f 0 = 0 := by
  simp [starStdAff1]

private lemma starStdAff1_monomials (a b c d : ℕ) :
    starStdAff1 (X 0 ^ a * X 1 ^ b) (X 0 ^ c * X 1 ^ d) =
      X 0 ^ a * (X 0 - C (b : ℚ)) ^ c * X 1 ^ (b + d) := by
  let g : MvPolynomial (Fin 2) ℚ := X 0 ^ c * X 1 ^ d
  have hN : g.totalDegree + 1 ≤ max g.totalDegree c + 1 := by omega
  rw [starStdAff1_eq_sum (X 0 ^ a * X 1 ^ b) g hN]
  have hterm : ∀ k ∈ Finset.range (max g.totalDegree c + 1),
      ((-1 : ℚ) ^ k / (k.factorial : ℚ)) •
        (eulerE^[k] (X 0 ^ a * X 1 ^ b) * (pderiv 0)^[k] g) =
      if k ≤ c then
        X 0 ^ a * (X 0 ^ (c - k) * (-C (b : ℚ)) ^ k * (Nat.choose c k : MvPolynomial (Fin 2) ℚ)) *
          X 1 ^ (b + d)
      else 0 := by
    intro k _
    rw [eulerE_iterate_monomial_pow]
    have hpd : (pderiv 0)^[k] g =
        (c.descFactorial k : ℚ) • (X 0 ^ (c - k) * X 1 ^ d) := by
      rw [show g = X 1 ^ d * X 0 ^ c by simp only [g]; ring,
          pderiv_iterate_X_pow_ne_mul (by decide : (1 : Fin 2) ≠ 0),
          pderiv_iterate_X_pow_self, mul_smul_comm]
      congr 1; ring
    rw [hpd, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
    by_cases hkc : k ≤ c
    · rw [if_pos hkc]
      have hch : ((-1 : ℚ) ^ k / (k.factorial : ℚ)) * ((b : ℚ) ^ k * (c.descFactorial k : ℚ)) =
          (- (b : ℚ)) ^ k * (Nat.choose c k : ℚ) := by
        have hdf : (c.descFactorial k : ℚ) = (Nat.choose c k : ℚ) * (k.factorial : ℚ) := by
          exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose c k |>.trans (mul_comm _ _)
        have hfk : (k.factorial : ℚ) ≠ 0 := by positivity
        rw [hdf, neg_eq_neg_one_mul (b : ℚ), mul_pow]
        field_simp
      rw [mul_assoc, hch, smul_eq_C_mul, map_mul, map_pow, map_neg, pow_add]
      simp only [map_natCast]
      ring
    · rw [if_neg hkc]
      have h0 : c.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [h0]
  rw [Finset.sum_congr rfl hterm]
  have hsub : Finset.range (c + 1) ⊆ Finset.range (max g.totalDegree c + 1) :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · have hpos : ∀ k ∈ Finset.range (c + 1),
        (if k ≤ c then
          X 0 ^ a * (X 0 ^ (c - k) * (-C (b : ℚ)) ^ k * (Nat.choose c k : MvPolynomial (Fin 2) ℚ)) *
            X 1 ^ (b + d)
        else 0) =
        X 0 ^ a * ((-C (b : ℚ)) ^ k * X 0 ^ (c - k) * (Nat.choose c k : MvPolynomial (Fin 2) ℚ)) *
          X 1 ^ (b + d) := by
      intro k hk
      rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      ring
    rw [Finset.sum_congr rfl hpos, ← Finset.sum_mul, ← Finset.mul_sum]
    have hbin : (X 0 - C (b : ℚ)) ^ c =
        ∑ k ∈ Finset.range (c + 1),
          (-C (b : ℚ)) ^ k * X 0 ^ (c - k) * (Nat.choose c k : MvPolynomial (Fin 2) ℚ) := by
      rw [sub_eq_add_neg, add_comm, add_pow]
    rw [hbin]
  · intro k _ hk
    rw [if_neg]
    rw [Finset.mem_range] at hk
    omega

/-! ### Section 6: Equivalence of `starStdAff1` and `starStdAff1Bidi` & Associativity -/

private noncomputable def shiftH (s : ℚ) : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
  aeval ![X 0 + C s, X 1]

private lemma shiftH_apply_X0 (s : ℚ) : shiftH s (X 0) = X 0 + C s := by
  simp [shiftH]

private lemma shiftH_apply_X1 (s : ℚ) : shiftH s (X 1) = X 1 := by
  simp [shiftH]

private lemma shiftH_comp (s₁ s₂ : ℚ) (g : MvPolynomial (Fin 2) ℚ) :
    shiftH s₁ (shiftH s₂ g) = shiftH (s₁ + s₂) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [shiftH]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, hp]
      match i with
      | 0 =>
        have hC : shiftH s₁ (C s₂) = C s₂ := by
          unfold shiftH
          rw [aeval_C, MvPolynomial.algebraMap_eq]
        rw [shiftH_apply_X0, map_add, shiftH_apply_X0, shiftH_apply_X0, hC, map_add]
        ring
      | 1 => rw [shiftH_apply_X1, shiftH_apply_X1, shiftH_apply_X1]

private lemma shiftH_zero (g : MvPolynomial (Fin 2) ℚ) : shiftH 0 g = g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [shiftH]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
      rw [map_mul, hp]
      match i with
      | 0 => simp [shiftH_apply_X0]
      | 1 => simp [shiftH_apply_X1]

private lemma shiftH_neg_one_eq (g : MvPolynomial (Fin 2) ℚ) :
    shiftH (-1) g = g + backwardDiffH g := by
  have h1 : shiftH (-1) g = aeval ![X 0 - 1, X 1] g := by
    unfold shiftH
    have hv : (![X 0 + C (-1 : ℚ), X 1] : Fin 2 → MvPolynomial (Fin 2) ℚ) = ![X 0 - 1, X 1] := by
      funext i
      match i with
      | 0 => simp [sub_eq_add_neg]
      | 1 => rfl
    rw [hv]
  unfold backwardDiffH
  rw [← h1]
  abel

private lemma backwardDiffH_add (g₁ g₂ : MvPolynomial (Fin 2) ℚ) :
    backwardDiffH (g₁ + g₂) = backwardDiffH g₁ + backwardDiffH g₂ := by
  unfold backwardDiffH; rw [map_add]; abel

private lemma backwardDiffH_smul (a : ℚ) (g : MvPolynomial (Fin 2) ℚ) :
    backwardDiffH (a • g) = a • backwardDiffH g := by
  unfold backwardDiffH; rw [map_smul, smul_sub]

private lemma backwardDiffH_zero : backwardDiffH 0 = 0 := by
  unfold backwardDiffH; simp

private lemma backwardDiffH_iterate_add (j : ℕ) (g₁ g₂ : MvPolynomial (Fin 2) ℚ) :
    backwardDiffH^[j] (g₁ + g₂) = backwardDiffH^[j] g₁ + backwardDiffH^[j] g₂ := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, backwardDiffH_add]

private lemma backwardDiffH_iterate_smul (j : ℕ) (a : ℚ) (g : MvPolynomial (Fin 2) ℚ) :
    backwardDiffH^[j] (a • g) = a • backwardDiffH^[j] g := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, backwardDiffH_smul]

private lemma backwardDiffH_iterate_zero (j : ℕ) : backwardDiffH^[j] 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, backwardDiffH_zero]

private lemma newton_shiftH_eq (b : ℕ) (g : MvPolynomial (Fin 2) ℚ) :
    ∑ j ∈ Finset.range (b + 1), (Nat.choose b j : ℚ) • backwardDiffH^[j] g =
      shiftH (-(b : ℚ)) g := by
  induction b with
  | zero => simp [shiftH_zero]
  | succ b ih =>
      have hstep : shiftH (-((b + 1 : ℕ) : ℚ)) g = shiftH (-1) (shiftH (-(b : ℚ)) g) := by
        rw [shiftH_comp]
        congr 1; push_cast; ring
      have hbdsum : ∀ s : Finset ℕ,
          backwardDiffH (∑ j ∈ s, (Nat.choose b j : ℚ) • backwardDiffH^[j] g) =
            ∑ j ∈ s, (Nat.choose b j : ℚ) • backwardDiffH^[j + 1] g := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp [backwardDiffH_zero]
        | cons a s ha ihs =>
            rw [Finset.sum_cons, backwardDiffH_add, backwardDiffH_smul,
                ← Function.iterate_succ_apply' (f := backwardDiffH), ihs, Finset.sum_cons]
      rw [hstep, ← ih, shiftH_neg_one_eq, hbdsum]
      rw [Finset.sum_range_succ' (f := fun j => (Nat.choose (b + 1) j : ℚ) • backwardDiffH^[j] g)]
      rw [Finset.sum_range_succ (n := b) (f := fun j => (Nat.choose (b + 1) (j + 1) : ℚ) • backwardDiffH^[j + 1] g)]
      rw [Finset.sum_range_succ (f := fun j => (Nat.choose b j : ℚ) • backwardDiffH^[j + 1] g)]
      rw [Finset.sum_range_succ' (f := fun j => (Nat.choose b j : ℚ) • backwardDiffH^[j] g)]
      have hmid :
          ∑ j ∈ Finset.range b, (Nat.choose (b + 1) (j + 1) : ℚ) • backwardDiffH^[j + 1] g =
          (∑ j ∈ Finset.range b, (Nat.choose b j : ℚ) • backwardDiffH^[j + 1] g) +
          (∑ j ∈ Finset.range b, (Nat.choose b (j + 1) : ℚ) • backwardDiffH^[j + 1] g) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.choose_succ_succ, Nat.cast_add, add_smul, add_comm]
      simp only [Nat.choose_zero_right, Nat.choose_self]
      rw [hmid]
      abel

private lemma starStdAff1Bidi_eq_sum {N : ℕ} (f g : MvPolynomial (Fin 2) ℚ)
    (hN : f.totalDegree + 1 ≤ N) :
    starStdAff1Bidi f g =
      ∑ j ∈ Finset.range N,
        (1 / (j.factorial : ℚ)) • (X 1 ^ j * (pderiv 1)^[j] f * backwardDiffH^[j] g) := by
  unfold starStdAff1Bidi
  refine Finset.sum_subset (Finset.range_subset.mpr (fun _ hx => Finset.mem_range.mpr (lt_of_lt_of_le hx hN))) ?_
  intro j _ hj
  have hlt : f.totalDegree < j := by rw [Finset.mem_range] at hj; omega
  rw [pderiv_iterate_eq_zero_of_totalDegree_lt 1 hlt, mul_zero, zero_mul, smul_zero]

private lemma starStdAff1Bidi_add_left (f₁ f₂ g : MvPolynomial (Fin 2) ℚ) :
    starStdAff1Bidi (f₁ + f₂) g = starStdAff1Bidi f₁ g + starStdAff1Bidi f₂ g := by
  let N := max (f₁ + f₂).totalDegree (max f₁.totalDegree f₂.totalDegree) + 1
  rw [starStdAff1Bidi_eq_sum (N := N) (f₁ + f₂) g (by omega),
      starStdAff1Bidi_eq_sum (N := N) f₁ g (by omega),
      starStdAff1Bidi_eq_sum (N := N) f₂ g (by omega), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pderiv_iterate_add, mul_add, add_mul, smul_add]

private lemma starStdAff1Bidi_add_right (f g₁ g₂ : MvPolynomial (Fin 2) ℚ) :
    starStdAff1Bidi f (g₁ + g₂) = starStdAff1Bidi f g₁ + starStdAff1Bidi f g₂ := by
  unfold starStdAff1Bidi
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [backwardDiffH_iterate_add, mul_add, smul_add]

private lemma starStdAff1Bidi_smul_left (a : ℚ) (f g : MvPolynomial (Fin 2) ℚ) :
    starStdAff1Bidi (a • f) g = a • starStdAff1Bidi f g := by
  let N := max (a • f).totalDegree f.totalDegree + 1
  rw [starStdAff1Bidi_eq_sum (N := N) (a • f) g (by omega),
      starStdAff1Bidi_eq_sum (N := N) f g (by omega), Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pderiv_iterate_smul, mul_smul_comm, smul_mul_assoc, smul_comm]

private lemma starStdAff1Bidi_smul_right (a : ℚ) (f g : MvPolynomial (Fin 2) ℚ) :
    starStdAff1Bidi f (a • g) = a • starStdAff1Bidi f g := by
  unfold starStdAff1Bidi
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [backwardDiffH_iterate_smul, mul_smul_comm, smul_comm]

private lemma starStdAff1Bidi_zero_left (g : MvPolynomial (Fin 2) ℚ) :
    starStdAff1Bidi 0 g = 0 := by
  simp [starStdAff1Bidi]

private lemma starStdAff1Bidi_zero_right (f : MvPolynomial (Fin 2) ℚ) :
    starStdAff1Bidi f 0 = 0 := by
  simp [starStdAff1Bidi, backwardDiffH_iterate_zero]

private lemma starStdAff1Bidi_monomial_left (a b : ℕ) (g : MvPolynomial (Fin 2) ℚ) :
    starStdAff1Bidi (X 0 ^ a * X 1 ^ b) g =
      X 0 ^ a * X 1 ^ b * shiftH (-(b : ℚ)) g := by
  let f : MvPolynomial (Fin 2) ℚ := X 0 ^ a * X 1 ^ b
  have hN : f.totalDegree + 1 ≤ max f.totalDegree b + 1 := by omega
  rw [starStdAff1Bidi_eq_sum f g hN]
  have hterm : ∀ j ∈ Finset.range (max f.totalDegree b + 1),
      (1 / (j.factorial : ℚ)) • (X 1 ^ j * (pderiv 1)^[j] f * backwardDiffH^[j] g) =
      if j ≤ b then
        (X 0 ^ a * X 1 ^ b) * ((Nat.choose b j : ℚ) • backwardDiffH^[j] g)
      else 0 := by
    intro j _
    have hpd : (pderiv 1)^[j] f = (b.descFactorial j : ℚ) • (X 0 ^ a * X 1 ^ (b - j)) := by
      simp only [f, pderiv_iterate_X_pow_ne_mul (by decide : (0 : Fin 2) ≠ 1),
        pderiv_iterate_X_pow_self, mul_smul_comm]
    rw [hpd, mul_smul_comm, smul_mul_assoc, smul_smul]
    by_cases hjb : j ≤ b
    · rw [if_pos hjb]
      have hch : (1 / (j.factorial : ℚ)) * (b.descFactorial j : ℚ) = (Nat.choose b j : ℚ) := by
        have hdf : (b.descFactorial j : ℚ) = (Nat.choose b j : ℚ) * (j.factorial : ℚ) := by
          exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose b j |>.trans (mul_comm _ _)
        have hfj : (j.factorial : ℚ) ≠ 0 := by positivity
        rw [hdf]; field_simp
      rw [hch, mul_smul_comm]
      congr 1
      have hpow : (X 1 : MvPolynomial (Fin 2) ℚ) ^ j * (X 0 ^ a * X 1 ^ (b - j)) = X 0 ^ a * X 1 ^ b := by
        rw [← mul_assoc, mul_comm ((X 1 : MvPolynomial (Fin 2) ℚ) ^ j) (X 0 ^ a), mul_assoc,
            ← pow_add, Nat.add_sub_of_le hjb]
      rw [hpow]
    · rw [if_neg hjb]
      have h0 : b.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [h0]
  rw [Finset.sum_congr rfl hterm]
  have hsub : Finset.range (b + 1) ⊆ Finset.range (max f.totalDegree b + 1) :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · have hpos : ∀ j ∈ Finset.range (b + 1),
        (if j ≤ b then (X 0 ^ a * X 1 ^ b) * ((Nat.choose b j : ℚ) • backwardDiffH^[j] g)
        else 0) = (X 0 ^ a * X 1 ^ b) * ((Nat.choose b j : ℚ) • backwardDiffH^[j] g) := by
      intro j hj
      rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    rw [Finset.sum_congr rfl hpos, ← Finset.mul_sum, newton_shiftH_eq]
  · intro j _ hj
    rw [if_neg]; rw [Finset.mem_range] at hj; omega

private lemma monomial_fin2_eq (m : Fin 2 →₀ ℕ) (r : ℚ) :
    monomial m r = r • (X 0 ^ m 0 * X 1 ^ m 1) := by
  rw [monomial_eq, smul_eq_C_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two]

private lemma starStdAff1_eq_bidi (f g : MvPolynomial (Fin 2) ℚ) :
    starStdAff1 f g = starStdAff1Bidi f g := by
  induction f using MvPolynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
      rw [starStdAff1_add_left, starStdAff1Bidi_add_left, ih₁, ih₂]
  | monomial m r =>
      rw [monomial_fin2_eq, starStdAff1_smul_left, starStdAff1Bidi_smul_left]
      congr 1
      induction g using MvPolynomial.induction_on' with
      | add g₁ g₂ ih₁ ih₂ =>
          rw [starStdAff1_add_right, starStdAff1Bidi_add_right, ih₁, ih₂]
      | monomial n s =>
          rw [monomial_fin2_eq, starStdAff1_smul_right, starStdAff1Bidi_smul_right]
          congr 1
          rw [starStdAff1_monomials, starStdAff1Bidi_monomial_left, map_mul, map_pow, map_pow,
              shiftH_apply_X0, shiftH_apply_X1, map_neg, ← sub_eq_add_neg]
          ring

private lemma starStdAff1_monomial_left (a b : ℕ) (g : MvPolynomial (Fin 2) ℚ) :
    starStdAff1 (X 0 ^ a * X 1 ^ b) g = X 0 ^ a * X 1 ^ b * shiftH (-(b : ℚ)) g := by
  rw [starStdAff1_eq_bidi, starStdAff1Bidi_monomial_left]

private lemma starStdAff1_assoc (f g h : MvPolynomial (Fin 2) ℚ) :
    starStdAff1 (starStdAff1 f g) h = starStdAff1 f (starStdAff1 g h) := by
  induction f using MvPolynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
      simp only [starStdAff1_add_left, ih₁, ih₂]
  | monomial m r =>
      rw [monomial_fin2_eq, starStdAff1_smul_left, starStdAff1_smul_left, starStdAff1_smul_left]
      congr 1
      induction g using MvPolynomial.induction_on' with
      | add g₁ g₂ ih₁ ih₂ =>
          simp only [starStdAff1_add_left, starStdAff1_add_right, ih₁, ih₂]
      | monomial n s =>
          rw [monomial_fin2_eq, starStdAff1_smul_right, starStdAff1_smul_left,
              starStdAff1_smul_left, starStdAff1_smul_right]
          congr 1
          rw [starStdAff1_monomial_left, starStdAff1_monomial_left, starStdAff1_monomial_left]
          have hL : starStdAff1 (X 0 ^ m 0 * X 1 ^ m 1 * shiftH (-(m 1 : ℚ)) (X 0 ^ n 0 * X 1 ^ n 1)) h =
              X 0 ^ m 0 * X 1 ^ m 1 * shiftH (-(m 1 : ℚ)) (X 0 ^ n 0 * X 1 ^ n 1) *
                shiftH (-((m 1 + n 1 : ℕ) : ℚ)) h := by
            have hshift : shiftH (-(m 1 : ℚ)) (X 0 ^ n 0 * X 1 ^ n 1) =
                (X 0 - C (m 1 : ℚ)) ^ n 0 * X 1 ^ n 1 := by
              rw [map_mul, map_pow, map_pow, shiftH_apply_X0, shiftH_apply_X1, map_neg,
                  ← sub_eq_add_neg]
            rw [hshift]
            have hpoly : ∀ (q : Polynomial ℚ) (b : ℕ),
                starStdAff1 (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℚ) q * X 1 ^ b) h =
                  Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℚ) q * X 1 ^ b *
                    shiftH (-(b : ℚ)) h := by
              intro q b
              induction q using Polynomial.induction_on' with
              | add q₁ q₂ ih₁ ih₂ =>
                  rw [map_add, add_mul, add_mul, starStdAff1_add_left, ih₁, ih₂]
              | monomial d c =>
                  rw [Polynomial.aeval_monomial, ← Algebra.smul_def,
                      smul_mul_assoc, smul_mul_assoc, starStdAff1_smul_left,
                      starStdAff1_monomial_left]
            let q : Polynomial ℚ := Polynomial.X ^ m 0 * (Polynomial.X - Polynomial.C (m 1 : ℚ)) ^ n 0
            have hq : X 0 ^ m 0 * X 1 ^ m 1 * ((X 0 - C (m 1 : ℚ)) ^ n 0 * X 1 ^ n 1) =
                Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℚ) q * X 1 ^ (m 1 + n 1) := by
              simp only [q, map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
                Algebra.algebraMap_eq_smul_one, C_eq_smul_one, pow_add]
              ring
            rw [hq, hpoly q (m 1 + n 1)]
          rw [hL, map_mul (shiftH (-(m 1 : ℚ))) (X 0 ^ n 0 * X 1 ^ n 1) (shiftH (-(n 1 : ℚ)) h), shiftH_comp]
          have hsum : -(m 1 : ℚ) + -(n 1 : ℚ) = -((m 1 + n 1 : ℕ) : ℚ) := by push_cast; ring
          rw [hsum]
          ring

private lemma starStdAff1_one (f : MvPolynomial (Fin 2) ℚ) :
    starStdAff1 1 f = f ∧ starStdAff1 f 1 = f := by
  refine ⟨?_, ?_⟩
  · have h1 : (1 : MvPolynomial (Fin 2) ℚ) = X 0 ^ 0 * X 1 ^ 0 := by simp
    rw [h1, starStdAff1_monomial_left]
    simp [shiftH_zero]
  · unfold starStdAff1
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk
      cases k with
      | zero => exact absurd rfl hk
      | succ k => rw [pderiv_iterate_one_succ, mul_zero, smul_zero]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0

private lemma starStdAff1_generators :
    starStdAff1 (X 0) (X 1) = X 0 * X 1 ∧
    starStdAff1 (X 1) (X 0) = X 0 * X 1 - X 1 ∧
    starStdAff1 (X 0) (X 1) - starStdAff1 (X 1) (X 0) = X 1 := by
  have h01 : starStdAff1 (X 0) (X 1) = X 0 * X 1 := by
    have := starStdAff1_monomials 1 0 0 1
    simpa using this
  have h10 : starStdAff1 (X 1) (X 0) = X 0 * X 1 - X 1 := by
    have := starStdAff1_monomials 0 1 1 0
    simp only [pow_zero, pow_one, one_mul, mul_one, Nat.cast_one, map_one] at this
    rw [this]; ring
  refine ⟨h01, h10, ?_⟩
  rw [h01, h10]; ring

end OMA.S_mo_409209

theorem OMA.solution : type_of% @OMA.S_mo_409209.main :=
  ⟨OMA.S_mo_409209.starStdH3_assoc,
   fun f => ⟨OMA.S_mo_409209.starStdH3_one_left f, OMA.S_mo_409209.starStdH3_one_right f⟩,
   OMA.S_mo_409209.starStdH3_generators,
   OMA.S_mo_409209.starStdH3_pbw_ordered,
   OMA.S_mo_409209.intertwinerH3_inv_pair,
   OMA.S_mo_409209.intertwinerH3_starWeylH3,
   OMA.S_mo_409209.starWeylH3_assoc,
   OMA.S_mo_409209.weyl_witnesses,
   OMA.S_mo_409209.starStdAff1_eq_bidi,
   OMA.S_mo_409209.starStdAff1_monomials,
   OMA.S_mo_409209.starStdAff1_assoc,
   OMA.S_mo_409209.starStdAff1_one,
   OMA.S_mo_409209.starStdAff1_generators⟩
