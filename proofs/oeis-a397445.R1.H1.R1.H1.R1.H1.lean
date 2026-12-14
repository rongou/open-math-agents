import OMAReductions.R_oeis_a397445_R1_H1_R1_H1_R1
import Mathlib

namespace OMA_a397445_R1_H1_R1_H1_R1_H1_Aux

open scoped BigOperators
open Finset Equiv Matrix Polynomial
open OMA.S_oeis_a397445 (krawtchouk)
open OMA.R_oeis_a397445_R1 (coeff_explicit)

private lemma krawtchouk_binomial_basis (n : ℕ) (i j : Fin n) :
    krawtchouk n i j = ∑ k ∈ range (j.val + 1),
      if k ≤ i.val then (-2 : ℤ) ^ k * (j.val.choose k : ℤ) *
        ((n - 1 - k).choose (i.val - k) : ℤ) else 0 := by
  let N := n - 1
  have hj : j.val ≤ N := by dsimp [N]; omega
  have hsub : (1 - Polynomial.X : Polynomial ℤ) =
      (Polynomial.C (-2 : ℤ) * Polynomial.X) + (1 + Polynomial.X) := by
    norm_num
    ring
  unfold krawtchouk
  rw [← coeff_explicit, hsub, add_pow (Polynomial.C (-2 : ℤ) * Polynomial.X) (1 + Polynomial.X) j.val,
    Finset.mul_sum, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro k hk
  have hkj : k ≤ j.val := by simpa using hk
  have he : (N - j.val) + (j.val - k) = N - k := by omega
  simp only [mul_pow, ← map_pow]
  rw [show (1 + Polynomial.X : Polynomial ℤ) ^ (N - j.val) *
      (Polynomial.C ((-2 : ℤ) ^ k) * Polynomial.X ^ k * (1 + Polynomial.X) ^ (j.val - k) *
        (j.val.choose k : Polynomial ℤ)) =
      Polynomial.C ((-2 : ℤ) ^ k * (j.val.choose k : ℤ)) *
        (Polynomial.X ^ k * (1 + Polynomial.X) ^ (N - k)) by
    rw [map_mul, ← he, pow_add, map_natCast]
    ac_rfl]
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', Polynomial.coeff_one_add_X_pow]
  split_ifs <;> simp [N]

private lemma krawtchouk_div_choose (n : ℕ) (i j : Fin n) :
    (krawtchouk n i j : ℚ) / ((n - 1).choose i.val : ℚ) =
      ∑ r : Fin n, (-2 : ℚ) ^ r.val *
        ((i.val.choose r.val : ℚ) * (j.val.choose r.val : ℚ)) /
        ((n - 1).choose r.val : ℚ) := by
  have hci : ((n - 1).choose i.val : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show i.val ≤ n - 1 by omega)).ne'
  rw [krawtchouk_binomial_basis]
  push_cast
  rw [Finset.sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun r =>
    (-2 : ℚ) ^ r * ((i.val.choose r : ℚ) * (j.val.choose r : ℚ)) / ((n - 1).choose r : ℚ))]
  have hsub : range (j.val + 1) ⊆ range n := Finset.range_mono (by omega)
  symm
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro r hr
    have hrn : r < n := Finset.mem_range.mp (hsub hr)
    have hcr : ((n - 1).choose r : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (show r ≤ n - 1 by omega)).ne'
    by_cases hri : r ≤ i.val
    · rw [if_pos hri]
      have hmul : ((n - 1).choose r : ℚ) * ((n - 1 - r).choose (i.val - r) : ℚ) =
          ((n - 1).choose i.val : ℚ) * (i.val.choose r : ℚ) := by
        exact_mod_cast (Nat.choose_mul (n := n - 1) (k := i.val) (s := r) hri).symm
      rw [div_eq_div_iff hcr hci]
      calc (-2 : ℚ) ^ r * ((i.val.choose r : ℚ) * (j.val.choose r : ℚ)) * ((n - 1).choose i.val : ℚ)
          = (-2 : ℚ) ^ r * (j.val.choose r : ℚ) * (((n - 1).choose i.val : ℚ) * (i.val.choose r : ℚ)) := by ring
        _ = (-2 : ℚ) ^ r * (j.val.choose r : ℚ) * (((n - 1).choose r : ℚ) * ((n - 1 - r).choose (i.val - r) : ℚ)) := by rw [← hmul]
        _ = (-2 : ℚ) ^ r * (j.val.choose r : ℚ) * ((n - 1 - r).choose (i.val - r) : ℚ) * ((n - 1).choose r : ℚ) := by ring
    · rw [if_neg hri]
      have h0 : i.val.choose r = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h0]
  · intro r hr hnr
    have hjr : j.val < r := by
      simp only [Finset.mem_range] at hr hnr
      omega
    have h0 : j.val.choose r = 0 := Nat.choose_eq_zero_of_lt hjr
    simp [h0]

private lemma permanent_scale_rows_rat {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℚ) (c : α → ℚ) :
    (Matrix.of fun i j => c i * M i j).permanent = (∏ i, c i) * M.permanent := by
  rw [← Matrix.permanent_transpose (Matrix.of fun i j => c i * M i j),
      ← Matrix.permanent_transpose M]
  unfold Matrix.permanent
  simp only [Matrix.transpose_apply, Matrix.of_apply, Finset.prod_mul_distrib, Finset.mul_sum]

private def mult {n : ℕ} (r : Fin n → Fin n) : Fin n → ℕ :=
  fun t => (Finset.univ.filter fun i : Fin n => r i = t).card

private lemma sum_mult {n : ℕ} (r : Fin n → Fin n) : ∑ t : Fin n, mult r t = n := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset (Fin n))) (f := r) (fun _ _ => Finset.mem_univ _)
  simpa [mult] using h.symm

private lemma exists_perm_of_mult_eq {n : ℕ} {r₀ r : Fin n → Fin n} (h : mult r = mult r₀) :
    ∃ τ : Equiv.Perm (Fin n), r = r₀ ∘ τ := by
  classical
  have hcard : ∀ t : Fin n,
      Fintype.card {i : Fin n // r i = t} = Fintype.card {i : Fin n // r₀ i = t} := by
    intro t
    have ht := congrFun h t
    simpa [mult, Fintype.card_subtype] using ht
  -- Build τ via sigma equivalence
  let f : ∀ t : Fin n, {i : Fin n // r i = t} ≃ {i : Fin n // r₀ i = t} :=
    fun t => Fintype.equivOfCardEq (hcard t)
  let σ₁ : Fin n ≃ Σ t : Fin n, {i : Fin n // r i = t} :=
    (Equiv.sigmaFiberEquiv r).symm
  let σ₂ : (Σ t : Fin n, {i : Fin n // r₀ i = t}) ≃ Fin n :=
    Equiv.sigmaFiberEquiv r₀
  let τ : Equiv.Perm (Fin n) := (σ₁.trans (Equiv.sigmaCongrRight f)).trans σ₂
  refine ⟨τ, ?_⟩
  funext i
  change r i = r₀ (τ i)
  have hτ : τ i = (f (r i) ⟨i, rfl⟩).val := rfl
  rw [hτ]
  exact (f (r i) ⟨i, rfl⟩).property.symm

private lemma mult_comp_perm {n : ℕ} (r : Fin n → Fin n) (τ : Equiv.Perm (Fin n)) :
    mult (r ∘ τ) = mult r := by
  classical
  funext t
  unfold mult
  refine Finset.card_bij (fun i _ => τ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact τ.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨τ.symm j, ?_, τ.apply_symm_apply j⟩
    simp [hj]

private lemma card_stabilizer_eq {n : ℕ} (r₀ : Fin n → Fin n) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) => r₀ ∘ π = r₀).card =
      ∏ t : Fin n, (mult r₀ t).factorial := by
  classical
  let Stab := {π : Equiv.Perm (Fin n) // r₀ ∘ π = r₀}
  let ProdPerm := ∀ t : Fin n, Equiv.Perm {i : Fin n // r₀ i = t}
  let toProd (x : Stab) : ProdPerm := fun t =>
    { toFun := fun ⟨i, hi⟩ => ⟨x.val i, by
        have h := congrFun x.property i
        simpa [Function.comp_apply, hi] using h⟩
      invFun := fun ⟨i, hi⟩ => ⟨x.val.symm i, by
        have h := congrFun x.property (x.val.symm i)
        simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
        exact h.symm.trans hi⟩
      left_inv := fun ⟨i, _⟩ => by ext; simp
      right_inv := fun ⟨i, _⟩ => by ext; simp }
  let ofProd (g : ProdPerm) : Stab :=
    let σ₁ : Fin n ≃ Σ t : Fin n, {i : Fin n // r₀ i = t} := (Equiv.sigmaFiberEquiv r₀).symm
    let σ₂ : (Σ t : Fin n, {i : Fin n // r₀ i = t}) ≃ Fin n := Equiv.sigmaFiberEquiv r₀
    let π : Equiv.Perm (Fin n) := (σ₁.trans (Equiv.sigmaCongrRight g)).trans σ₂
    ⟨π, by
      funext i
      change r₀ (g (r₀ i) ⟨i, rfl⟩).val = r₀ i
      exact (g (r₀ i) ⟨i, rfl⟩).property⟩
  have e : Stab ≃ ProdPerm :=
    { toFun := toProd
      invFun := ofProd
      left_inv := fun x => by
        ext i
        rfl
      right_inv := fun g => by
        funext t
        ext ⟨i, hi⟩
        subst hi
        rfl }
  have h1 : (Finset.univ.filter fun π : Equiv.Perm (Fin n) => r₀ ∘ π = r₀).card =
      Fintype.card Stab := (Fintype.card_subtype _).symm
  rw [h1, Fintype.card_congr e, Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro t _
  rw [Fintype.card_perm, Fintype.card_subtype]
  rfl

private lemma card_fiber_perm_eq {n : ℕ} {r₀ r : Fin n → Fin n} (h : mult r = mult r₀) :
    (Finset.univ.filter fun τ : Equiv.Perm (Fin n) => r₀ ∘ τ = r).card =
      ∏ t : Fin n, (mult r₀ t).factorial := by
  classical
  obtain ⟨τ₁, hτ₁⟩ := exists_perm_of_mult_eq h
  rw [← card_stabilizer_eq r₀]
  refine Finset.card_bij (fun τ _ => τ * τ₁⁻¹) ?_ ?_ ?_
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    funext i
    have h1 := congrFun hτ (τ₁.symm i)
    have h2 := congrFun hτ₁ (τ₁.symm i)
    simp only [Function.comp_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
      Equiv.apply_symm_apply] at h1 h2 ⊢
    rw [h1, h2]
  · intro a _ b _ hab
    exact mul_right_cancel hab
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    refine ⟨π * τ₁, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    funext i
    have h1 := congrFun hπ (τ₁ i)
    have h2 := congrFun hτ₁ i
    simp only [Function.comp_apply, Equiv.Perm.mul_apply] at h1 h2 ⊢
    rw [h1, ← h2]

private lemma prod_over_fiber_eq {n : ℕ} {α : Type*} [CommMonoid α]
    (g : Fin n → α) (r : Fin n → Fin n) :
    ∏ i : Fin n, g (r i) = ∏ t : Fin n, g t ^ mult r t := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := r)
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.prod_congr rfl
  intro t _
  have h : ∏ i ∈ Finset.univ.filter (fun i => r i = t), g (r i) =
      ∏ _i ∈ Finset.univ.filter (fun i => r i = t), g t := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  rw [h, Finset.prod_const]
  rfl

private lemma sum_over_fiber_eq {n : ℕ} (r : Fin n → Fin n) :
    ∑ i : Fin n, (r i).val = ∑ t : Fin n, t.val * mult r t := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := r)
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro t _
  have h : ∑ i ∈ Finset.univ.filter (fun i => r i = t), (r i).val =
      ∑ _i ∈ Finset.univ.filter (fun i => r i = t), t.val := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  rw [h, Finset.sum_const, smul_eq_mul, mul_comm]
  rfl

private def fiberSum {n : ℕ} (m : Fin n → ℕ) : ℕ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin n → Fin n => mult r = m),
    ∏ i : Fin n, i.val.choose (r i).val

private lemma perm_choose_eq_fact_mul_fiberSum {n : ℕ} (r₀ : Fin n → Fin n) :
    (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (σ i).val.choose (r₀ i).val) =
      (∏ t : Fin n, (mult r₀ t).factorial) * fiberSum (mult r₀) := by
  classical
  have hinv : (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (σ i).val.choose (r₀ i).val) =
      ∑ τ : Equiv.Perm (Fin n), ∏ j : Fin n, j.val.choose (r₀ (τ j)).val := by
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ ?_
    intro σ
    simp only [Equiv.inv_apply]
    exact Fintype.prod_equiv σ (fun i : Fin n => (σ i).val.choose (r₀ i).val)
      (fun j : Fin n => j.val.choose (r₀ (σ⁻¹ j)).val) (fun i => by simp)
  rw [hinv]
  let F := Finset.univ.filter (fun r : Fin n → Fin n => mult r = mult r₀)
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := F) (g := fun τ : Equiv.Perm (Fin n) => r₀ ∘ τ)
    (fun τ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, mult_comp_perm r₀ τ⟩)]
  rw [fiberSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hmr : mult r = mult r₀ := (Finset.mem_filter.mp hr).2
  have hconst : ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin n) => r₀ ∘ τ = r),
      ∏ j : Fin n, j.val.choose (r₀ (τ j)).val =
      ∑ _τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin n) => r₀ ∘ τ = r),
      ∏ j : Fin n, j.val.choose (r j).val := by
    apply Finset.sum_congr rfl
    intro τ hτ
    have hcomp : r₀ ∘ τ = r := (Finset.mem_filter.mp hτ).2
    apply Finset.prod_congr rfl
    intro j _
    rw [← congrFun hcomp j]
    rfl
  rw [hconst, Finset.sum_const, smul_eq_mul, card_fiber_perm_eq hmr]

private lemma normalized_permanent_partition_formula (n : ℕ) :
    let N : Matrix (Fin n) (Fin n) ℚ :=
      Matrix.of fun i j => (krawtchouk n i j : ℚ) / ((n - 1).choose i.val : ℚ)
    let M : Finset (Fin n → ℕ) := Finset.univ.image mult
    N.permanent = ∑ m ∈ M,
      (-2 : ℚ) ^ (∑ t : Fin n, t.val * m t) *
        ((∏ t : Fin n, (m t).factorial : ℕ) : ℚ) *
        ((fiberSum m : ℕ) : ℚ) ^ 2 /
        ((∏ t : Fin n, ((n - 1).choose t.val) ^ (m t) : ℕ) : ℚ) := by
  classical
  intro N M
  have hN : N.permanent =
      ∑ r : Fin n → Fin n,
        ((-2 : ℚ) ^ (∑ i : Fin n, (r i).val) /
          ((∏ i : Fin n, (n - 1).choose (r i).val : ℕ) : ℚ)) *
        ((∏ i : Fin n, i.val.choose (r i).val : ℕ) : ℚ) *
        ((∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (σ i).val.choose (r i).val : ℕ) : ℚ) := by
    unfold Matrix.permanent N
    simp only [Matrix.of_apply]
    simp_rw [krawtchouk_div_choose]
    simp_rw [Fintype.prod_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    have hterm : ∀ σ : Equiv.Perm (Fin n),
        (∏ i : Fin n, (-2 : ℚ) ^ (r i).val *
          (((σ i).val.choose (r i).val : ℚ) * (i.val.choose (r i).val : ℚ)) /
          ((n - 1).choose (r i).val : ℚ)) =
        ((-2 : ℚ) ^ (∑ i : Fin n, (r i).val) /
          ((∏ i : Fin n, (n - 1).choose (r i).val : ℕ) : ℚ)) *
        ((∏ i : Fin n, i.val.choose (r i).val : ℕ) : ℚ) *
        ((∏ i : Fin n, (σ i).val.choose (r i).val : ℕ) : ℚ) := by
      intro σ
      rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
      push_cast
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    push_cast
    rfl
  rw [hN]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := M) (g := mult)
    (fun r _ => Finset.mem_image_of_mem mult (Finset.mem_univ r))]
  apply Finset.sum_congr rfl
  intro m hm
  have hinner : ∀ r ∈ Finset.univ.filter (fun r : Fin n → Fin n => mult r = m),
      ((-2 : ℚ) ^ (∑ i : Fin n, (r i).val) /
        ((∏ i : Fin n, (n - 1).choose (r i).val : ℕ) : ℚ)) *
      ((∏ i : Fin n, i.val.choose (r i).val : ℕ) : ℚ) *
      ((∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (σ i).val.choose (r i).val : ℕ) : ℚ) =
      ((-2 : ℚ) ^ (∑ t : Fin n, t.val * m t) *
        ((∏ t : Fin n, (m t).factorial : ℕ) : ℚ) *
        ((fiberSum m : ℕ) : ℚ) /
        ((∏ t : Fin n, ((n - 1).choose t.val) ^ (m t) : ℕ) : ℚ)) *
      ((∏ i : Fin n, i.val.choose (r i).val : ℕ) : ℚ) := by
    intro r hr
    have hmr : mult r = m := (Finset.mem_filter.mp hr).2
    rw [sum_over_fiber_eq r, prod_over_fiber_eq (fun t : Fin n => (n - 1).choose t.val) r,
      perm_choose_eq_fact_mul_fiberSum r, hmr]
    push_cast
    ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have hfs : ((∑ r ∈ Finset.univ.filter (fun r : Fin n → Fin n => mult r = m),
      ((∏ i : Fin n, i.val.choose (r i).val : ℕ) : ℚ))) = ((fiberSum m : ℕ) : ℚ) := by
    unfold fiberSum
    push_cast
    rfl
  rw [hfs]
  ring

private def s2 (x : ℕ) : ℕ := x - padicValNat 2 x.factorial

private lemma s2_step (x : ℕ) : s2 x = s2 (x / 2) + x % 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv : padicValNat 2 x.factorial = padicValNat 2 (x / 2).factorial + x / 2 := by
    rw [← padicValNat_factorial_mul (p := 2) (x / 2), padicValNat_mul_div_factorial]
  have hle := padicValNat_factorial_le 2 (x / 2)
  unfold s2
  omega

private lemma s2_zero : s2 0 = 0 := by simp [s2]

private lemma s2_one : s2 1 = 1 := by rw [s2_step]; simp [s2_zero]
private lemma s2_two : s2 2 = 1 := by rw [s2_step]; simp [s2_one]
private lemma s2_three : s2 3 = 2 := by rw [s2_step]; simp [s2_one]
private lemma s2_four : s2 4 = 1 := by rw [s2_step]; simp [s2_two]
private lemma s2_five : s2 5 = 2 := by rw [s2_step]; simp [s2_two]
private lemma s2_six : s2 6 = 2 := by rw [s2_step]; simp [s2_three]
private lemma s2_seven : s2 7 = 3 := by rw [s2_step]; simp [s2_three]

private lemma s2_pow_two_sub_one (k : ℕ) : s2 (2 ^ k - 1) = k := by
  induction k with
  | zero => simp [s2]
  | succ k ih =>
    have hp : 0 < 2 ^ k := by positivity
    rw [s2_step, pow_succ]
    have hdiv : (2 ^ k * 2 - 1) / 2 = 2 ^ k - 1 := by omega
    have hmod : (2 ^ k * 2 - 1) % 2 = 1 := by omega
    rw [hdiv, hmod, ih]

private lemma s2_le_of_lt_pow {k x : ℕ} (hx : x < 2 ^ k) : s2 x ≤ k := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by omega
    simp [this, s2]
  | succ k ih =>
    rw [pow_succ] at hx
    rw [s2_step]
    have h := ih (x := x / 2) (by omega)
    omega

private lemma s2_eq_of_lt_pow {k x : ℕ} (hx : x < 2 ^ k) : s2 x = k ↔ x + 1 = 2 ^ k := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by omega
    simp [this, s2]
  | succ k ih =>
    rw [pow_succ] at hx ⊢
    have hle := s2_le_of_lt_pow (k := k) (x := x / 2) (by omega)
    rw [s2_step]
    constructor
    · intro h
      have ht := (ih (x := x / 2) (by omega)).mp (by omega)
      omega
    · intro h
      have ht := (ih (x := x / 2) (by omega)).mpr (by omega)
      omega

private lemma s2_le_pred_of_lt_pred_pow {k x : ℕ} (hk : 1 ≤ k) (hx : x < 2 ^ k - 1) :
    s2 x ≤ k - 1 := by
  have hlt : x < 2 ^ k := by omega
  have hle := s2_le_of_lt_pow hlt
  have hne : s2 x ≠ k := fun h => by
    have := (s2_eq_of_lt_pow hlt).mp h
    omega
  omega

private lemma s2_le_sub_three (t : ℕ) (ht : 4 ≤ t) : s2 t ≤ t - 3 := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases h8 : t < 8
    · interval_cases t
      · rw [s2_four]
      · rw [s2_five]
      · rw [s2_six]; decide
      · rw [s2_seven]; decide
    · rw [s2_step]
      have hhalf : s2 (t / 2) ≤ t / 2 - 3 := ih (t / 2) (by omega) (by omega)
      omega

private lemma padicValNat_choose_eq_s2 {N k : ℕ} (hk : k ≤ N) :
    padicValNat 2 (N.choose k) + s2 N = s2 k + s2 (N - k) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : N.choose k * k.factorial * (N - k).factorial = N.factorial :=
    Nat.choose_mul_factorial_mul_factorial hk
  have hc0 : N.choose k ≠ 0 := (Nat.choose_pos hk).ne'
  have hk0 : k.factorial ≠ 0 := Nat.factorial_ne_zero k
  have hnk0 : (N - k).factorial ≠ 0 := Nat.factorial_ne_zero (N - k)
  have hv := congrArg (padicValNat 2) h1
  rw [padicValNat.mul (mul_ne_zero hc0 hk0) hnk0, padicValNat.mul hc0 hk0] at hv
  have hl1 := padicValNat_factorial_le 2 N
  have hl2 := padicValNat_factorial_le 2 k
  have hl3 := padicValNat_factorial_le 2 (N - k)
  unfold s2
  omega

private lemma s2_pow_sub_four (a : ℕ) (ha : 3 ≤ a) : s2 (2 ^ a - 4) = a - 2 := by
  have hp : 4 ≤ 2 ^ a := by
    have : 2 ^ 3 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
    omega
  have h1 : (2 ^ a - 4) / 2 = 2 ^ (a - 1) - 2 := by
    have : 2 ^ a = 2 ^ (a - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    omega
  have h2 : (2 ^ (a - 1) - 2) / 2 = 2 ^ (a - 2) - 1 := by
    have : 2 ^ (a - 1) = 2 ^ (a - 2) * 2 := by rw [← pow_succ, show a - 2 + 1 = a - 1 by omega]
    omega
  have hm1 : (2 ^ a - 4) % 2 = 0 := by
    have : 2 ^ a = 2 ^ (a - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    omega
  have hm2 : (2 ^ (a - 1) - 2) % 2 = 0 := by
    have : 2 ^ (a - 1) = 2 ^ (a - 2) * 2 := by rw [← pow_succ, show a - 2 + 1 = a - 1 by omega]
    omega
  rw [s2_step, h1, hm1, add_zero, s2_step, h2, hm2, add_zero, s2_pow_two_sub_one]

private lemma s2_pow_sub_five (a : ℕ) (ha : 3 ≤ a) : s2 (2 ^ a - 5) = a - 1 := by
  have hp2 : 2 ≤ 2 ^ (a - 2) := by
    have : 2 ^ 1 ≤ 2 ^ (a - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hpow : 2 ^ a = 4 * 2 ^ (a - 2) := by
    calc 2 ^ a = 2 ^ (a - 2 + 2) := by rw [Nat.sub_add_cancel (by omega)]
      _ = 2 ^ (a - 2) * 4 := by rw [pow_add]; norm_num
      _ = 4 * 2 ^ (a - 2) := by ring
  have hsub2 : s2 (2 ^ (a - 2) - 2) = a - 3 := by
    have hpow2 : 2 ^ (a - 2) = 2 * 2 ^ (a - 3) := by
      calc 2 ^ (a - 2) = 2 ^ (a - 3 + 1) := by rw [show a - 3 + 1 = a - 2 by omega]
        _ = 2 ^ (a - 3) * 2 := by rw [pow_succ]
        _ = 2 * 2 ^ (a - 3) := by ring
    rw [s2_step, show (2 ^ (a - 2) - 2) / 2 = 2 ^ (a - 3) - 1 by omega,
      show (2 ^ (a - 2) - 2) % 2 = 0 by omega, add_zero, s2_pow_two_sub_one]
  rw [s2_step, show (2 ^ a - 5) / 2 = 2 * 2 ^ (a - 2) - 3 by omega,
    show (2 ^ a - 5) % 2 = 1 by omega, s2_step,
    show (2 * 2 ^ (a - 2) - 3) / 2 = 2 ^ (a - 2) - 2 by omega,
    show (2 * 2 ^ (a - 2) - 3) % 2 = 1 by omega, hsub2]
  omega

private lemma s2_pow_sub_six_le (a : ℕ) (ha : 3 ≤ a) : s2 (2 ^ a - 6) ≤ a - 2 := by
  have hpow : 2 ^ a = 4 * 2 ^ (a - 2) := by
    calc 2 ^ a = 2 ^ (a - 2 + 2) := by rw [Nat.sub_add_cancel (by omega)]
      _ = 2 ^ (a - 2) * 4 := by rw [pow_add]; norm_num
      _ = 4 * 2 ^ (a - 2) := by ring
  have hp2 : 2 ≤ 2 ^ (a - 2) := by
    have : 2 ^ 1 ≤ 2 ^ (a - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hsub2 : s2 (2 ^ (a - 2) - 2) = a - 3 := by
    have hpow2 : 2 ^ (a - 2) = 2 * 2 ^ (a - 3) := by
      calc 2 ^ (a - 2) = 2 ^ (a - 3 + 1) := by rw [show a - 3 + 1 = a - 2 by omega]
        _ = 2 ^ (a - 3) * 2 := by rw [pow_succ]
        _ = 2 * 2 ^ (a - 3) := by ring
    rw [s2_step, show (2 ^ (a - 2) - 2) / 2 = 2 ^ (a - 3) - 1 by omega,
      show (2 ^ (a - 2) - 2) % 2 = 0 by omega, add_zero, s2_pow_two_sub_one]
  rw [s2_step, show (2 ^ a - 6) / 2 = 2 * 2 ^ (a - 2) - 3 by omega,
    show (2 ^ a - 6) % 2 = 0 by omega, add_zero, s2_step,
    show (2 * 2 ^ (a - 2) - 3) / 2 = 2 ^ (a - 2) - 2 by omega,
    show (2 * 2 ^ (a - 2) - 3) % 2 = 1 by omega, hsub2]
  omega

private lemma s2_pow_sub_seven_le (a : ℕ) (ha : 3 ≤ a) : s2 (2 ^ a - 7) ≤ a - 2 := by
  have hpow : 2 ^ a = 4 * 2 ^ (a - 2) := by
    calc 2 ^ a = 2 ^ (a - 2 + 2) := by rw [Nat.sub_add_cancel (by omega)]
      _ = 2 ^ (a - 2) * 4 := by rw [pow_add]; norm_num
      _ = 4 * 2 ^ (a - 2) := by ring
  have hp2 : 2 ≤ 2 ^ (a - 2) := by
    have : 2 ^ 1 ≤ 2 ^ (a - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hsub2 : s2 (2 ^ (a - 2) - 2) = a - 3 := by
    have hpow2 : 2 ^ (a - 2) = 2 * 2 ^ (a - 3) := by
      calc 2 ^ (a - 2) = 2 ^ (a - 3 + 1) := by rw [show a - 3 + 1 = a - 2 by omega]
        _ = 2 ^ (a - 3) * 2 := by rw [pow_succ]
        _ = 2 * 2 ^ (a - 3) := by ring
    rw [s2_step, show (2 ^ (a - 2) - 2) / 2 = 2 ^ (a - 3) - 1 by omega,
      show (2 ^ (a - 2) - 2) % 2 = 0 by omega, add_zero, s2_pow_two_sub_one]
  rw [s2_step, show (2 ^ a - 7) / 2 = 2 * 2 ^ (a - 2) - 4 by omega,
    show (2 ^ a - 7) % 2 = 1 by omega, s2_step,
    show (2 * 2 ^ (a - 2) - 4) / 2 = 2 ^ (a - 2) - 2 by omega,
    show (2 * 2 ^ (a - 2) - 4) % 2 = 0 by omega, add_zero, hsub2]
  omega

private lemma choose_pow_sub_five_v2_small (a t : ℕ) (ha : 3 ≤ a) (ht : t ≤ 3) :
    padicValNat 2 ((2 ^ a - 5).choose t) = 0 := by
  have hp : 8 ≤ 2 ^ a := by
    have : 2 ^ 3 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
    omega
  have hle : t ≤ 2 ^ a - 5 := by omega
  have h := padicValNat_choose_eq_s2 hle
  rw [s2_pow_sub_five a ha] at h
  have hpow : 2 ^ a = 4 * 2 ^ (a - 2) := by
    calc 2 ^ a = 2 ^ (a - 2 + 2) := by rw [Nat.sub_add_cancel (by omega)]
      _ = 2 ^ (a - 2) * 4 := by rw [pow_add]; norm_num
      _ = 4 * 2 ^ (a - 2) := by ring
  have hp2 : 2 ≤ 2 ^ (a - 2) := by
    have : 2 ^ 1 ≤ 2 ^ (a - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hsub2 : s2 (2 ^ (a - 2) - 2) = a - 3 := by
    have hpow2 : 2 ^ (a - 2) = 2 * 2 ^ (a - 3) := by
      calc 2 ^ (a - 2) = 2 ^ (a - 3 + 1) := by rw [show a - 3 + 1 = a - 2 by omega]
        _ = 2 ^ (a - 3) * 2 := by rw [pow_succ]
        _ = 2 * 2 ^ (a - 3) := by ring
    rw [s2_step, show (2 ^ (a - 2) - 2) / 2 = 2 ^ (a - 3) - 1 by omega,
      show (2 ^ (a - 2) - 2) % 2 = 0 by omega, add_zero, s2_pow_two_sub_one]
  interval_cases t
  · simp
  · have h6 := s2_pow_sub_six_le a ha
    have heq : 2 ^ a - 5 - 1 = 2 ^ a - 6 := by omega
    rw [s2_one, heq] at h
    omega
  · have h7 := s2_pow_sub_seven_le a ha
    have heq : 2 ^ a - 5 - 2 = 2 ^ a - 7 := by omega
    rw [s2_two, heq] at h
    omega
  · have h8 : s2 (2 ^ a - 8) = a - 3 := by
      rw [s2_step, show (2 ^ a - 8) / 2 = 2 * 2 ^ (a - 2) - 4 by omega,
        show (2 ^ a - 8) % 2 = 0 by omega, add_zero, s2_step,
        show (2 * 2 ^ (a - 2) - 4) / 2 = 2 ^ (a - 2) - 2 by omega,
        show (2 * 2 ^ (a - 2) - 4) % 2 = 0 by omega, add_zero, hsub2]
    have heq : 2 ^ a - 5 - 3 = 2 ^ a - 8 := by omega
    rw [s2_three, heq, h8] at h
    omega

private lemma choose_pow_sub_five_v2_large (a t : ℕ) (ha : 3 ≤ a) (ht4 : 4 ≤ t)
    (htn : t ≤ 2 ^ a - 5) : padicValNat 2 ((2 ^ a - 5).choose t) ≤ t - 3 := by
  have h := padicValNat_choose_eq_s2 htn
  rw [s2_pow_sub_five a ha] at h
  have h1 : s2 (2 ^ a - 5 - t) ≤ a - 1 :=
    s2_le_pred_of_lt_pred_pow (by omega) (by omega)
  have h2 : s2 t ≤ t - 3 := s2_le_sub_three t ht4
  omega

private lemma fiberSum_single {n : ℕ} (hn : 0 < n) (t₀ : Fin n) (ht₀ : t₀.val ≠ 0) :
    let m : Fin n → ℕ := fun t => if t = ⟨0, hn⟩ then n - 1 else if t = t₀ then 1 else 0
    fiberSum m = ∑ i : Fin n, i.val.choose t₀.val := by
  classical
  intro m
  set z : Fin n := ⟨0, hn⟩
  have hne : t₀ ≠ z := fun h => ht₀ (congrArg Fin.val h)
  have hm_z : m z = n - 1 := by simp [m, z]
  have hm_t0 : m t₀ = 1 := by simp [m, z, hne]
  have hm_other : ∀ t : Fin n, t ≠ z → t ≠ t₀ → m t = 0 := fun t h1 h2 => by
    simp [m, z, h1, h2]
  unfold fiberSum
  symm
  refine Finset.sum_bij (fun (i₀ : Fin n) _ => fun i : Fin n => if i = i₀ then t₀ else z)
    ?_ ?_ ?_ ?_
  · intro i₀ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    funext t
    unfold mult
    by_cases ht1 : t = z
    · subst ht1
      rw [hm_z]
      have hfilt : (Finset.univ.filter fun i : Fin n => (if i = i₀ then t₀ else z) = z) =
          Finset.univ.erase i₀ := by
        ext i
        by_cases hi : i = i₀ <;> simp [hi, hne]
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    · by_cases ht2 : t = t₀
      · rw [ht2, hm_t0]
        have hfilt : (Finset.univ.filter fun i : Fin n => (if i = i₀ then t₀ else z) = t₀) =
            {i₀} := by
          ext i
          by_cases hi : i = i₀ <;> simp [hi, hne.symm]
        rw [hfilt, Finset.card_singleton]
      · rw [hm_other t ht1 ht2]
        have hfilt : (Finset.univ.filter fun i : Fin n => (if i = i₀ then t₀ else z) = t) = ∅ := by
          ext i
          by_cases hi : i = i₀ <;> simp [hi, Ne.symm ht1, Ne.symm ht2]
        rw [hfilt, Finset.card_empty]
  · intro i₁ _ i₂ _ heq
    have hval := congrFun heq i₁
    simp only [if_true] at hval
    by_contra h12
    rw [if_neg h12] at hval
    exact hne hval
  · intro r hr
    have hmr : mult r = m := (Finset.mem_filter.mp hr).2
    have hcard1 : (Finset.univ.filter fun i : Fin n => r i = t₀).card = 1 := by
      have := congrFun hmr t₀
      rwa [mult, hm_t0] at this
    obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hcard1
    refine ⟨i₀, Finset.mem_univ _, ?_⟩
    funext i
    by_cases hi : i = i₀
    · subst hi
      rw [if_pos rfl]
      have hm_in : i ∈ Finset.univ.filter (fun j : Fin n => r j = t₀) := by rw [hi₀_eq]; simp
      exact (Finset.mem_filter.mp hm_in).2.symm
    · rw [if_neg hi]
      have hnot : r i ≠ t₀ := by
        intro hrt
        have hm_in : i ∈ Finset.univ.filter (fun j : Fin n => r j = t₀) := by simp [hrt]
        rw [hi₀_eq, Finset.mem_singleton] at hm_in
        exact hi hm_in
      by_contra hrz
      have hmt := congrFun hmr (r i)
      rw [hm_other (r i) (Ne.symm hrz) hnot] at hmt
      have hpos : 0 < mult r (r i) := Finset.card_pos.mpr ⟨i, by simp⟩
      omega
  · intro i₀ _
    symm
    rw [Finset.prod_eq_single i₀]
    · simp
    · intro i _ hi
      simp [hi, z]
    · intro h; exact (h (Finset.mem_univ _)).elim

private lemma sum_choose_range (n k : ℕ) :
    (∑ i ∈ Finset.range n, i.choose k) = n.choose (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

private lemma padicValNat_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValNat 2 (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat 2 (f i) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : (∏ i ∈ s, f i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [padicValNat.mul hfa hfs, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma two_dvd_choose_two_of_four_dvd {n : ℕ} (h4 : 4 ∣ n) : 2 ∣ n.choose 2 := by
  obtain ⟨k, rfl⟩ := h4
  rw [Nat.choose_two_right]
  have h : 4 * k * (4 * k - 1) / 2 = 2 * (k * (4 * k - 1)) := by
    have : 4 * k * (4 * k - 1) = 2 * (2 * (k * (4 * k - 1))) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by decide)]
  rw [h]
  exact dvd_mul_right 2 _

private lemma two_dvd_choose_three_of_four_dvd {n : ℕ} (h4 : 4 ∣ n) : 2 ∣ n.choose 3 := by
  obtain ⟨k, rfl⟩ := h4
  by_cases hk : k = 0
  · subst hk; simp
  have hmul : (4 * k).choose 3 * 6 = 4 * k * (4 * k - 1) * (4 * k - 2) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show 3 ≤ 4 * k by omega)
    set t := 4 * k - 3
    have ht : 4 * k = t + 3 := by omega
    have h2 : (4 * k).factorial = 4 * k * (4 * k - 1) * (4 * k - 2) * t.factorial := by
      rw [ht, show t + 3 - 1 = t + 2 by omega, show t + 3 - 2 = t + 1 by omega]
      rw [show t + 3 = (t + 2) + 1 by omega, Nat.factorial_succ,
        show t + 2 = (t + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      ring
    rw [h2, show (3 : ℕ).factorial = 6 by decide] at h1
    exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos t) h1
  have hd2 : 2 ∣ (4 * k - 2) := ⟨2 * k - 1, by omega⟩
  have hd8 : 8 ∣ 4 * k * (4 * k - 1) * (4 * k - 2) := by
    have : 4 * 2 ∣ (4 * k * (4 * k - 1)) * (4 * k - 2) :=
      mul_dvd_mul (dvd_mul_of_dvd_left ⟨k, by ring⟩ _) hd2
    simpa using this
  obtain ⟨q, hq⟩ := hd8
  omega

private lemma krawtchouk_permanent_ne_zero_of_v2_bound (n : ℕ) (hn0 : 0 < n)
    (hbound : ∀ r : Fin n → Fin n,
      0 < (∑ t ∈ Finset.univ.erase (⟨0, hn0⟩ : Fin n), mult r t) →
      fiberSum (mult r) ≠ 0 →
      s2 (n - ∑ t ∈ Finset.univ.erase (⟨0, hn0⟩ : Fin n), mult r t) + 1 +
          (∑ t ∈ Finset.univ.erase (⟨0, hn0⟩ : Fin n),
            mult r t * padicValNat 2 ((n - 1).choose t.val)) +
          (∑ t ∈ Finset.univ.erase (⟨0, hn0⟩ : Fin n), mult r t) ≤
        s2 n + (∑ t ∈ Finset.univ.erase (⟨0, hn0⟩ : Fin n), t.val * mult r t) +
          (∑ t ∈ Finset.univ.erase (⟨0, hn0⟩ : Fin n), padicValNat 2 (mult r t).factorial) +
          2 * padicValNat 2 (fiberSum (mult r))) :
    (krawtchouk n).permanent ≠ 0 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let N : Matrix (Fin n) (Fin n) ℚ :=
    Matrix.of fun i j => (krawtchouk n i j : ℚ) / ((n - 1).choose i.val : ℚ)
  have hNrel : (∏ i : Fin n, ((n - 1).choose i.val : ℚ)) * N.permanent =
      ((krawtchouk n).permanent : ℚ) := by
    rw [← permanent_scale_rows_rat N (fun i => ((n - 1).choose i.val : ℚ))]
    have hmat : (Matrix.of fun i j => ((n - 1).choose i.val : ℚ) * N i j) =
        Matrix.of fun i j => (krawtchouk n i j : ℚ) := by
      ext i j
      have hci : ((n - 1).choose i.val : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (show i.val ≤ n - 1 by omega)).ne'
      simp [N, mul_div_cancel₀ _ hci]
    rw [hmat]
    unfold Matrix.permanent
    simp
  suffices hNne : N.permanent ≠ 0 by
    intro hzero
    rw [hzero, Int.cast_zero] at hNrel
    have hprod_ne : (∏ i : Fin n, ((n - 1).choose i.val : ℚ)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      exact_mod_cast (Nat.choose_pos (show i.val ≤ n - 1 by omega)).ne'
    exact (mul_ne_zero hprod_ne hNne) hNrel
  let D : ℕ := ∏ t : Fin n, ((n - 1).choose t.val) ^ n
  have hDpos : 0 < D := Finset.prod_pos fun t _ => pow_pos (Nat.choose_pos (by omega)) n
  have hDne : D ≠ 0 := hDpos.ne'
  let M : Finset (Fin n → ℕ) := Finset.univ.image mult
  let den (m : Fin n → ℕ) : ℕ := ∏ t : Fin n, ((n - 1).choose t.val) ^ (m t)
  have hden_pos (m : Fin n → ℕ) : 0 < den m :=
    Finset.prod_pos fun t _ => pow_pos (Nat.choose_pos (by omega)) (m t)
  have hden_dvd (m : Fin n → ℕ) (hm : m ∈ M) : den m ∣ D := by
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hm
    apply Finset.prod_dvd_prod_of_dvd
    intro t _
    have hle : mult r t ≤ n := by
      have h := Finset.single_le_sum (f := fun x : Fin n => mult r x)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
      rw [sum_mult] at h
      exact h
    exact pow_dvd_pow _ hle
  let T (m : Fin n → ℕ) : ℤ :=
    (-2 : ℤ) ^ (∑ t : Fin n, t.val * m t) *
      ((∏ t : Fin n, (m t).factorial : ℕ) : ℤ) *
      ((fiberSum m : ℕ) : ℤ) ^ 2 *
      ((D / den m : ℕ) : ℤ)
  have hDN : (D : ℚ) * N.permanent = ((∑ m ∈ M, T m : ℤ) : ℚ) := by
    rw [normalized_permanent_partition_formula n, Finset.mul_sum]
    push_cast
    apply Finset.sum_congr rfl
    intro m hm
    have hdne : (den m : ℚ) ≠ 0 := by exact_mod_cast (hden_pos m).ne'
    have hden_cast : (∏ x : Fin n, ((n - 1).choose x.val : ℚ) ^ m x) = (den m : ℚ) := by
      simp [den]
    have hdiv : (((D / den m : ℕ) : ℤ) : ℚ) = (D : ℚ) / (den m : ℚ) := by
      rw [Int.cast_natCast, eq_div_iff hdne]
      exact_mod_cast Nat.div_mul_cancel (hden_dvd m hm)
    dsimp only [T]
    rw [Int.cast_mul, Int.cast_mul, Int.cast_mul, hdiv]
    push_cast
    rw [hden_cast]
    ring
  suffices hsum_ne : (∑ m ∈ M, T m) ≠ 0 by
    intro h0
    rw [h0, mul_zero] at hDN
    have : ((∑ m ∈ M, T m : ℤ) : ℚ) = 0 := hDN.symm
    exact hsum_ne (by exact_mod_cast this)
  let z : Fin n := ⟨0, hn0⟩
  let m₀ : Fin n → ℕ := mult (fun _ : Fin n => z)
  have hm₀_mem : m₀ ∈ M := Finset.mem_image_of_mem mult (Finset.mem_univ _)
  have hm₀_val (t : Fin n) : m₀ t = if t = z then n else 0 := by
    by_cases ht : t = z
    · subst ht; simp [m₀, mult]
    · simp [m₀, mult, ht, Ne.symm ht]
  have hTm₀ : T m₀ = ((n.factorial * D : ℕ) : ℤ) := by
    have hsum0 : (∑ t : Fin n, t.val * m₀ t) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      rw [hm₀_val]
      by_cases ht : t = z
      · subst ht; simp [z]
      · simp [ht]
    have hfact0 : (∏ t : Fin n, (m₀ t).factorial) = n.factorial := by
      rw [Finset.prod_eq_single z]
      · simp [hm₀_val]
      · intro t _ ht; simp [hm₀_val, ht]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hden0 : den m₀ = 1 := by
      unfold den
      apply Finset.prod_eq_one
      intro t _
      by_cases ht : t = z
      · subst ht; simp [z]
      · simp [hm₀_val, ht]
    have hfs0 : fiberSum m₀ = 1 := by
      unfold fiberSum
      have hfilt : (Finset.univ.filter fun r : Fin n → Fin n => mult r = m₀) = {fun _ => z} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hr
          funext i
          by_contra hne
          have ht := congrFun hr (r i)
          rw [hm₀_val, if_neg hne] at ht
          have hpos : 0 < mult r (r i) := Finset.card_pos.mpr ⟨i, by simp⟩
          omega
        · rintro rfl; rfl
      rw [hfilt, Finset.sum_singleton]
      simp [z]
    dsimp only [T]
    rw [hsum0, hfact0, hden0, hfs0]
    simp
  set V : ℕ := padicValNat 2 (n.factorial * D)
  have hTm₀_not_dvd : ¬ ((2 : ℤ) ^ (V + 1) ∣ T m₀) := by
    rw [hTm₀]
    intro hd
    have hnat : (2 : ℕ) ^ (V + 1) ∣ n.factorial * D := by exact_mod_cast hd
    have hle := (padicValNat_dvd_iff_le (mul_ne_zero (Nat.factorial_ne_zero n) hDne)).mp hnat
    omega
  have hrest_dvd : ∀ m ∈ M.erase m₀, (2 : ℤ) ^ (V + 1) ∣ T m := by
    intro m hm
    have hne : m ≠ m₀ := (Finset.mem_erase.mp hm).1
    have hmem : m ∈ M := (Finset.mem_erase.mp hm).2
    by_cases hA0 : fiberSum m = 0
    · simp [T, hA0]
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hmem
    set m := mult r
    have hsum_m : ∑ t : Fin n, m t = n := sum_mult r
    have hQpos : 0 < D / den m :=
      Nat.div_pos (Nat.le_of_dvd hDpos (hden_dvd m hmem)) (hden_pos m)
    have hprod_fact_ne : (∏ t : Fin n, (m t).factorial) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun t _ => Nat.factorial_ne_zero (m t)
    suffices hnat : (2 : ℕ) ^ (V + 1) ∣
        2 ^ (∑ t : Fin n, t.val * m t) * (∏ t : Fin n, (m t).factorial) *
          (fiberSum m) ^ 2 * (D / den m) by
      have hint : (2 : ℤ) ^ (V + 1) ∣
          ((2 ^ (∑ t : Fin n, t.val * m t) * (∏ t : Fin n, (m t).factorial) *
            (fiberSum m) ^ 2 * (D / den m) : ℕ) : ℤ) := by exact_mod_cast hnat
      have hT : T m = (-1 : ℤ) ^ (∑ t : Fin n, t.val * m t) *
          ((2 ^ (∑ t : Fin n, t.val * m t) * (∏ t : Fin n, (m t).factorial) *
            (fiberSum m) ^ 2 * (D / den m) : ℕ) : ℤ) := by
        simp only [T]
        push_cast
        rw [show (-2 : ℤ) = (-1 : ℤ) * 2 by decide, mul_pow]
        ring
      rw [hT]
      exact dvd_mul_of_dvd_right hint _
    have hpos_prod :
        2 ^ (∑ t : Fin n, t.val * m t) * (∏ t : Fin n, (m t).factorial) *
          (fiberSum m) ^ 2 * (D / den m) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) hprod_fact_ne)
        (pow_ne_zero 2 hA0)) hQpos.ne'
    apply (padicValNat_dvd_iff_le hpos_prod).mpr
    have hvQ : padicValNat 2 (D / den m) + padicValNat 2 (den m) = padicValNat 2 D := by
      have h := congrArg (padicValNat 2) (Nat.div_mul_cancel (hden_dvd m hmem))
      rwa [padicValNat.mul hQpos.ne' (hden_pos m).ne'] at h
    have hvD : V = padicValNat 2 n.factorial + padicValNat 2 D := by
      dsimp [V]
      rw [padicValNat.mul (Nat.factorial_ne_zero n) hDne]
    have hvLHS : padicValNat 2 (2 ^ (∑ t : Fin n, t.val * m t) *
          (∏ t : Fin n, (m t).factorial) * (fiberSum m) ^ 2 * (D / den m)) =
        (∑ t : Fin n, t.val * m t) + (∑ t : Fin n, padicValNat 2 (m t).factorial) +
          2 * padicValNat 2 (fiberSum m) + padicValNat 2 (D / den m) := by
      rw [padicValNat.mul (mul_ne_zero (mul_ne_zero (by positivity) hprod_fact_ne)
          (pow_ne_zero 2 hA0)) hQpos.ne',
        padicValNat.mul (mul_ne_zero (by positivity) hprod_fact_ne) (pow_ne_zero 2 hA0),
        padicValNat.mul (by positivity) hprod_fact_ne,
        padicValNat.prime_pow, padicValNat.pow,
        padicValNat_prod _ _ (fun t _ => Nat.factorial_ne_zero (m t))]
    have hvden : padicValNat 2 (den m) =
        ∑ t : Fin n, m t * padicValNat 2 ((n - 1).choose t.val) := by
      unfold den
      rw [padicValNat_prod _ _ (fun t _ => pow_ne_zero _ (Nat.choose_pos (by omega)).ne')]
      apply Finset.sum_congr rfl
      intro t _
      rw [padicValNat.pow]
    rw [hvLHS, hvD]
    set s : ℕ := ∑ t ∈ Finset.univ.erase z, m t
    have hms : m z + s = n := by
      rw [← hsum_m, ← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
    have hs_pos : 0 < s := by
      by_contra hs0
      have hsz : s = 0 := by omega
      apply hne
      funext t
      rw [hm₀_val]
      by_cases ht : t = z
      · subst ht; simp; omega
      · have hle := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _)
          (Finset.mem_erase.mpr ⟨ht, Finset.mem_univ t⟩)
        simp only [if_neg ht]
        omega
    have hmz_eq : m z = n - s := by omega
    have hfact_split : (∑ t : Fin n, padicValNat 2 (m t).factorial) =
        padicValNat 2 (n - s).factorial + ∑ t ∈ Finset.univ.erase z, padicValNat 2 (m t).factorial := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z), hmz_eq]
    have hden_split : (∑ t : Fin n, m t * padicValNat 2 ((n - 1).choose t.val)) =
        ∑ t ∈ Finset.univ.erase z, m t * padicValNat 2 ((n - 1).choose t.val) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
      simp [z]
    have hwt_split : (∑ t : Fin n, t.val * m t) =
        ∑ t ∈ Finset.univ.erase z, t.val * m t := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
      simp [z]
    have hvn : padicValNat 2 n.factorial + s2 n = n := by
      have := padicValNat_factorial_le 2 n; unfold s2; omega
    have hvns : padicValNat 2 (n - s).factorial + s2 (n - s) = n - s := by
      have := padicValNat_factorial_le 2 (n - s); unfold s2; omega
    have hkey : s2 (n - s) + 1 +
        (∑ t ∈ Finset.univ.erase z, m t * padicValNat 2 ((n - 1).choose t.val)) + s ≤
        s2 n + (∑ t ∈ Finset.univ.erase z, t.val * m t) +
          (∑ t ∈ Finset.univ.erase z, padicValNat 2 (m t).factorial) +
          2 * padicValNat 2 (fiberSum m) := hbound r hs_pos hA0
    omega
  intro hsum0
  have hd_rest : (2 : ℤ) ^ (V + 1) ∣ ∑ m ∈ M.erase m₀, T m := Finset.dvd_sum hrest_dvd
  have hsplit : T m₀ + ∑ m ∈ M.erase m₀, T m = 0 := by
    rw [Finset.add_sum_erase M T hm₀_mem, hsum0]
  have hd_m0 : (2 : ℤ) ^ (V + 1) ∣ T m₀ := by
    have : T m₀ = -(∑ m ∈ M.erase m₀, T m) := by linarith
    rw [this]
    exact dvd_neg.mpr hd_rest
  exact hTm₀_not_dvd hd_m0

private lemma perm_krawtchouk_pow_sub_four_ne_zero (a : ℕ) (ha : 3 ≤ a) :
    (krawtchouk (2 ^ a - 4)).permanent ≠ 0 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set n : ℕ := 2 ^ a - 4
  have hpow8 : 8 ≤ 2 ^ a := by
    have : 2 ^ 3 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
    omega
  have hn4 : 4 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have h4dvd : 4 ∣ n := by
    have hpow4 : 4 ∣ 2 ^ a := by
      have : 2 ^ 2 ∣ 2 ^ a := pow_dvd_pow 2 (by omega)
      simpa using this
    exact Nat.dvd_sub hpow4 (dvd_refl 4)
  have hnm1 : n - 1 = 2 ^ a - 5 := by omega
  refine krawtchouk_permanent_ne_zero_of_v2_bound n hn0 ?_
  intro r hs_pos hA0
  set m := mult r
  set z : Fin n := ⟨0, hn0⟩
  set s := ∑ t ∈ Finset.univ.erase z, m t
  change 0 < s at hs_pos
  change fiberSum m ≠ 0 at hA0
  change s2 (n - s) + 1 +
      (∑ t ∈ Finset.univ.erase z, m t * padicValNat 2 ((n - 1).choose t.val)) + s ≤
      s2 n + (∑ t ∈ Finset.univ.erase z, t.val * m t) +
        (∑ t ∈ Finset.univ.erase z, padicValNat 2 (m t).factorial) +
        2 * padicValNat 2 (fiberSum m)
  have hsum_m : ∑ t : Fin n, m t = n := sum_mult r
  have hms : m z + s = n := by
    rw [← hsum_m, ← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
  have hmz_eq : m z = n - s := by omega
  -- Weight surplus per nonzero t: w(t) = t - 1 - v2(C(n-1, t))
  have hwt_ge (t : Fin n) (ht : t ∈ Finset.univ.erase z) :
      m t * padicValNat 2 ((n - 1).choose t.val) + m t ≤ t.val * m t := by
    have ht1 : 1 ≤ t.val := by
      have htz : t ≠ z := (Finset.mem_erase.mp ht).1
      have : t.val ≠ 0 := fun h => htz (Fin.ext h)
      omega
    by_cases ht3 : t.val ≤ 3
    · have hv0 : padicValNat 2 ((n - 1).choose t.val) = 0 := by
        rw [hnm1]; exact choose_pow_sub_five_v2_small a t.val ha ht3
      rw [hv0, mul_zero, zero_add]
      exact Nat.le_mul_of_pos_left (m t) ht1
    · have hvl : padicValNat 2 ((n - 1).choose t.val) ≤ t.val - 3 := by
        rw [hnm1]; exact choose_pow_sub_five_v2_large a t.val ha (by omega) (by omega)
      have h1 : m t * padicValNat 2 ((n - 1).choose t.val) ≤ m t * (t.val - 3) :=
        Nat.mul_le_mul_left _ hvl
      have h2 : m t * (t.val - 3) + 3 * m t = t.val * m t := by
        have ht_eq : (t.val - 3) + 3 = t.val := by omega
        calc m t * (t.val - 3) + 3 * m t = ((t.val - 3) + 3) * m t := by ring
          _ = t.val * m t := by rw [ht_eq]
      omega
  have hwt_surplus_ge3 (t : Fin n) (ht : t ∈ Finset.univ.erase z) (ht3 : 3 ≤ t.val) :
      m t * padicValNat 2 ((n - 1).choose t.val) + 3 * m t ≤ t.val * m t := by
    by_cases ht3eq : t.val = 3
    · have hv0 : padicValNat 2 ((n - 1).choose t.val) = 0 := by
        rw [hnm1]; exact choose_pow_sub_five_v2_small a t.val ha (by omega)
      rw [hv0, ht3eq]; omega
    · have hvl : padicValNat 2 ((n - 1).choose t.val) ≤ t.val - 3 := by
        rw [hnm1]; exact choose_pow_sub_five_v2_large a t.val ha (by omega) (by omega)
      have h1 : m t * padicValNat 2 ((n - 1).choose t.val) ≤ m t * (t.val - 3) :=
        Nat.mul_le_mul_left _ hvl
      have h2 : m t * (t.val - 3) + 3 * m t = t.val * m t := by
        have ht_eq : (t.val - 3) + 3 = t.val := by omega
        calc m t * (t.val - 3) + 3 * m t = ((t.val - 3) + 3) * m t := by ring
          _ = t.val * m t := by rw [ht_eq]
      omega
  have hs2n : s2 n = a - 2 := s2_pow_sub_four a ha
  have hs2ns_le : s2 (n - s) ≤ a - 1 :=
    s2_le_pred_of_lt_pred_pow (by omega) (by omega)
  let surplus (t : Fin n) : ℕ := t.val * m t - (m t * padicValNat 2 ((n - 1).choose t.val) + m t)
  have hsum_surplus :
      (∑ t ∈ Finset.univ.erase z, m t * padicValNat 2 ((n - 1).choose t.val)) + s +
        (∑ t ∈ Finset.univ.erase z, surplus t) =
      ∑ t ∈ Finset.univ.erase z, t.val * m t := by
    dsimp [s]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    dsimp [surplus]
    have := hwt_ge t ht
    omega
  suffices hkey2 :
      s2 (n - s) + 1 ≤ s2 n + (∑ t ∈ Finset.univ.erase z, surplus t) +
        (∑ t ∈ Finset.univ.erase z, padicValNat 2 (m t).factorial) +
        2 * padicValNat 2 (fiberSum m) by
    omega
  -- Case 1: Some t with t.val ≥ 3 has m t ≥ 1
  by_cases hge3 : ∃ t ∈ Finset.univ.erase z, 3 ≤ t.val ∧ 1 ≤ m t
  · obtain ⟨t₀, ht₀, ht3, hmt⟩ := hge3
    have hsurp0 : 2 ≤ surplus t₀ := by
      dsimp [surplus]
      have := hwt_surplus_ge3 t₀ ht₀ ht3
      omega
    have hsurp_le : surplus t₀ ≤ ∑ t ∈ Finset.univ.erase z, surplus t :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) ht₀
    omega
  push_neg at hge3
  -- Now m t = 0 for all t.val ≥ 3
  let t1 : Fin n := ⟨1, by omega⟩
  let t2 : Fin n := ⟨2, by omega⟩
  have ht1_mem : t1 ∈ Finset.univ.erase z := Finset.mem_erase.mpr ⟨by simp [t1, z], Finset.mem_univ _⟩
  have ht2_mem : t2 ∈ Finset.univ.erase z := Finset.mem_erase.mpr ⟨by simp [t2, z], Finset.mem_univ _⟩
  have ht12 : t1 ≠ t2 := by simp [t1, t2]
  have hzero_ge3 : ∀ t ∈ Finset.univ.erase z, t ≠ t1 → t ≠ t2 → m t = 0 := by
    intro t ht h1 h2
    have htz : t ≠ z := (Finset.mem_erase.mp ht).1
    have hval3 : 3 ≤ t.val := by
      have h0 : t.val ≠ 0 := fun h => htz (Fin.ext h)
      have h1' : t.val ≠ 1 := fun h => h1 (Fin.ext h)
      have h2' : t.val ≠ 2 := fun h => h2 (Fin.ext h)
      omega
    have hlt := hge3 t ht hval3
    omega
  have hs_eq : s = m t1 + m t2 := by
    dsimp [s]
    rw [← Finset.add_sum_erase _ _ ht1_mem, ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨ht12.symm, ht2_mem⟩)]
    have h0 : ∑ t ∈ ((Finset.univ.erase z).erase t1).erase t2, m t = 0 := by
      apply Finset.sum_eq_zero
      intro t ht
      have h2 := (Finset.mem_erase.mp ht).1
      have ht' := (Finset.mem_erase.mp ht).2
      have h1 := (Finset.mem_erase.mp ht').1
      have hz' := (Finset.mem_erase.mp ht').2
      exact hzero_ge3 t hz' h1 h2
    rw [h0, add_zero]
  have hsurp_t2 : surplus t2 = m t2 := by
    dsimp [surplus]
    have hv0 : padicValNat 2 ((n - 1).choose 2) = 0 := by
      rw [hnm1]; exact choose_pow_sub_five_v2_small a 2 ha (by decide)
    simp [t2, hv0]
    omega
  have hsurp_ge_t2 : m t2 ≤ ∑ t ∈ Finset.univ.erase z, surplus t := by
    rw [← hsurp_t2]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) ht2_mem
  have hfact_ge_t1 : padicValNat 2 (m t1).factorial ≤
      ∑ t ∈ Finset.univ.erase z, padicValNat 2 (m t).factorial :=
    Finset.single_le_sum (f := fun t : Fin n => padicValNat 2 (m t).factorial)
      (fun _ _ => Nat.zero_le _) ht1_mem
  -- Case 2: m t2 ≥ 2
  by_cases h2ge2 : 2 ≤ m t2
  · omega
  -- Case 3: m t1 ≥ 4
  by_cases h1ge4 : 4 ≤ m t1
  · have h4fact : 3 ≤ padicValNat 2 (m t1).factorial := by
      have hd : (4 : ℕ).factorial ∣ (m t1).factorial := Nat.factorial_dvd_factorial h1ge4
      have hle := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp
        ((show (2 : ℕ) ^ 3 ∣ (4 : ℕ).factorial by decide).trans hd)
      exact hle
    omega
  -- Remaining: m t2 ≤ 1 and m t1 ≤ 3, with m t1 + m t2 ≥ 1
  have hm1_le : m t1 ≤ 3 := by omega
  have hm2_le : m t2 ≤ 1 := by omega
  by_cases hcase21 : m t2 = 1 ∧ 2 ≤ m t1
  · have h2fact : 1 ≤ padicValNat 2 (m t1).factorial := by
      have hd : (2 : ℕ) ^ 1 ∣ (m t1).factorial :=
        (show (2 : ℕ) ^ 1 ∣ (2 : ℕ).factorial by decide).trans
          (Nat.factorial_dvd_factorial hcase21.2)
      exact (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp hd
    omega
  by_cases hs23 : s = 2 ∨ s = 3
  · have hs2_le : s2 (n - s) ≤ s2 n := by
      rw [hs2n]
      rcases hs23 with h2 | h3
      · rw [h2, show n - 2 = 2 ^ a - 6 by omega]; exact s2_pow_sub_six_le a ha
      · rw [h3, show n - 3 = 2 ^ a - 7 by omega]; exact s2_pow_sub_seven_le a ha
    by_cases hm2_1 : m t2 = 1
    · omega
    · have hm1_2 : 2 ≤ m t1 := by omega
      have h2fact : 1 ≤ padicValNat 2 (m t1).factorial := by
        have hd : (2 : ℕ) ^ 1 ∣ (m t1).factorial :=
          (show (2 : ℕ) ^ 1 ∣ (2 : ℕ).factorial by decide).trans
            (Nat.factorial_dvd_factorial hm1_2)
        exact (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp hd
      omega
  have hs1 : s = 1 := by omega
  have hfs_even : 2 ∣ fiberSum m := by
    by_cases hm1_1 : m t1 = 1
    · have hm2_0 : m t2 = 0 := by omega
      have hm_eq : m = fun t => if t = z then n - 1 else if t = t1 then 1 else 0 := by
        funext t
        by_cases htz : t = z
        · subst htz; simp [hmz_eq, hs1]
        · by_cases ht1' : t = t1
          · subst ht1'; simp [htz, hm1_1]
          · by_cases ht2' : t = t2
            · subst ht2'; simp [htz, ht1', hm2_0]
            · simp [htz, ht1', hzero_ge3 t (Finset.mem_erase.mpr ⟨htz, Finset.mem_univ _⟩) ht1' ht2']
      rw [hm_eq, fiberSum_single hn0 t1 (by simp [t1])]
      rw [Fin.sum_univ_eq_sum_range (fun i => i.choose 1), sum_choose_range]
      exact two_dvd_choose_two_of_four_dvd h4dvd
    · have hm1_0 : m t1 = 0 := by omega
      have hm2_1 : m t2 = 1 := by omega
      have hm_eq : m = fun t => if t = z then n - 1 else if t = t2 then 1 else 0 := by
        funext t
        by_cases htz : t = z
        · subst htz; simp [hmz_eq, hs1]
        · by_cases ht2' : t = t2
          · subst ht2'; simp [htz, hm2_1]
          · by_cases ht1' : t = t1
            · subst ht1'; simp [htz, ht2', hm1_0]
            · simp [htz, ht2', hzero_ge3 t (Finset.mem_erase.mpr ⟨htz, Finset.mem_univ _⟩) ht1' ht2']
      rw [hm_eq, fiberSum_single hn0 t2 (by simp [t2])]
      rw [Fin.sum_univ_eq_sum_range (fun i => i.choose 2), sum_choose_range]
      exact two_dvd_choose_three_of_four_dvd h4dvd
  have hvfs : 1 ≤ padicValNat 2 (fiberSum m) := by
    have hd : (2 : ℕ) ^ 1 ∣ fiberSum m := by simpa using hfs_even
    exact (padicValNat_dvd_iff_le hA0).mp hd
  omega

end OMA_a397445_R1_H1_R1_H1_R1_H1_Aux

theorem OMA.solution : OMA.R_oeis_a397445_R1_H1_R1_H1_R1.H1 := by
  intro a ha
  exact OMA_a397445_R1_H1_R1_H1_R1_H1_Aux.perm_krawtchouk_pow_sub_four_ne_zero a ha
