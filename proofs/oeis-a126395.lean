import OMAStatements.S_oeis_a126395

namespace OMA.DigitWalks
open OMA.S_oeis_a126395 Finset PowerSeries

private abbrev Digit := Fin 8
private abbrev Word (n : ℕ) := Fin n → Digit

private def k1 : (Digit → ℤ) →ₗ[ℤ] (Digit → ℤ) where
  toFun f d := ∑ e : Digit, (if close d e then 1 else 0) * f e
  map_add' f g := by
    ext d
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' z f := by
    ext d
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun i _ => by ring

private def k2 : ℕ → Digit → ℤ
  | 0 => fun _ => 1
  | n+1 => k1 (k2 n)

private theorem k3 (n : ℕ) : k2 (n+1) = k1 (k2 n) := rfl

private theorem k4 {n : ℕ} (f : Word (n+1) → ℤ) :
    ∑ x, f x = ∑ d : Digit, ∑ y : Word n, f (Fin.cons d y) := by
  rw [← (Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Digit)) f)]
  exact Fintype.sum_prod_type _

private def k5 (x : Word n) : Prop := (List.ofFn x).IsChain close

private instance (x : Word n) : Decidable (k5 x) := by
  unfold k5
  infer_instance

private theorem k6 (d e : Digit) (x : Word n) :
    k5 (Fin.cons d (Fin.cons e x)) ↔ close d e ∧ k5 (Fin.cons e x) := by
  simp only [k5, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.isChain_cons_cons]

private theorem k7 (x : Word n) :
    (∀ i j : Fin n, j.val = i.val + 1 → close (x i) (x j)) ↔ k5 x := by
  simp only [k5, List.isChain_iff_getElem, List.length_ofFn, List.getElem_ofFn]
  constructor
  · intro h i hi
    exact h ⟨i, by omega⟩ ⟨i+1, hi⟩ rfl
  · intro h i j hij
    have hi : i.val+1 < n := hij ▸ j.isLt
    have hj : (⟨i.val+1, hi⟩ : Fin n) = j := Fin.ext hij.symm
    simpa only [hj] using h i.val hi

private def k8 (d : Digit) (n : ℕ) : ℤ :=
  ∑ x : Word n, if k5 (Fin.cons d x) then 1 else 0

private theorem k9 (n : ℕ) (d : Digit) : k8 d n = k2 n d := by
  induction n generalizing d with
  | zero => simp [k8, k2, k5]
  | succ n ih =>
    unfold k8
    rw [k4]
    change _ = ∑ e : Digit, (if close d e then 1 else 0) * k2 n e
    apply sum_congr rfl
    intro e _
    simp only [k6]
    by_cases h : close d e
    · simp [h, ← ih e, k8]
    · simp [h]

private theorem k10 (n : ℕ) : (a (n+1) : ℤ) = ∑ d, k2 n d := by
  simp only [a, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [k4]
  apply sum_congr rfl
  intro d _
  rw [← k9]
  apply sum_congr rfl
  intro x _
  exact if_congr (k7 _) rfl rfl

private theorem k11 : a 0 = 1 := by decide +kernel

-- A linear transition preserves any recurrence satisfied by the initial vectors.
private def k12 (n : ℕ) : Digit → ℤ :=
  k2 (n+3) + (-5 : ℤ) • k2 (n+2) + k2 (n+1) + (6 : ℤ) • k2 (n)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem k13 (n : ℕ) : k12 n = 0 := by
  induction n with
  | zero =>
    ext d
    fin_cases d <;> decide +kernel
  | succ n ih =>
    have h := congrArg (fun v => k1 v) ih
    simpa only [k12, map_add, map_smul, map_zero, ← k3] using h

private theorem k14 (m : ℕ) :
    (1) * (a (m+4) : ℤ) + (-5) * (a (m+3) : ℤ) + (1) * (a (m+2) : ℤ) + (6) * (a (m+1) : ℤ) = 0 := by
  have h := congrArg (fun v : Digit → ℤ => ∑ d, v d) (k13 m)
  simp only [k12, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← k10, Finset.sum_const_zero] at h
  linear_combination h

private theorem k15 (n : ℕ) :
    (a (n+1) : ℚ) = ((∑ d, k2 n d : ℤ) : ℚ) := by
  exact_mod_cast k10 n

private noncomputable def term (c : ℚ) (j : ℕ) : ℚ⟦X⟧ := C c * X ^ j

private theorem k16 (s : ℚ⟦X⟧) (c : ℚ) (n j : ℕ) :
    coeff n (s * term c j) = if j ≤ n then c * coeff (n-j) s else 0 := by
  rw [term, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C]
  split_ifs <;> ring

private theorem k17 (c : ℚ) (n j : ℕ) :
    coeff n (term c j) = if n = j then c else 0 := coeff_C_mul_X_pow c j n

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem generating : mk (fun n => (a n : ℚ)) * (1 - 5 * X + X ^ 2 + 6 * X ^ 3) = 1 + 3 * X - 5 * X ^ 2 - 6 * X ^ 3 := by
  have hD : ((1 - 5 * X + X ^ 2 + 6 * X ^ 3) : ℚ⟦X⟧) = term (1) 0 + term (-5) 1 + term (1) 2 + term (6) 3 := by
    simp only [term,map_neg,map_ofNat,map_one]
    ring
  have hN : (1 + 3 * X - 5 * X ^ 2 - 6 * X ^ 3 : ℚ⟦X⟧) = term (1) 0 + term (3) 1 + term (-5) 2 + term (-6) 3 := by
    simp only [term,map_neg,map_ofNat,map_one]
    ring
  rw [hD,hN]
  ext n
  simp only [mul_add,map_add,k16,k17,coeff_mk]
  by_cases hn : n ≤ 3
  · interval_cases n <;> simp only [k11,k15] <;> decide +kernel
  · obtain ⟨m,rfl⟩ : ∃ m, n = m+4 := ⟨n-4, by omega⟩
    have h : (1) * (a (m+4) : ℚ) + (-5) * (a (m+3) : ℚ) + (1) * (a (m+2) : ℚ) + (6) * (a (m+1) : ℚ) = 0 := by exact_mod_cast k14 m
    simp only [Nat.sub_zero, Nat.zero_le, if_true, if_false,
      show 1 ≤ m+4 by omega, show 2 ≤ m+4 by omega, show 3 ≤ m+4 by omega,
      show m+4 ≠ 0 by omega, show m+4 ≠ 1 by omega, show m+4 ≠ 2 by omega,
      show m+4 ≠ 3 by omega, show m+4-1=m+3 by omega, show m+4-2=m+2 by omega,
      show m+4-3=m+1 by omega]
    linear_combination h

end OMA.DigitWalks

open OMA.S_oeis_a126395 in
theorem OMA.solution : type_of% @OMA.S_oeis_a126395.main := by
  refine ⟨OMA.DigitWalks.generating, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m+4 := ⟨n-4, by omega⟩
  have h := OMA.DigitWalks.k14 m
  simp only [show m+4-1=m+3 by omega, show m+4-2=m+2 by omega, show m+4-3=m+1 by omega]
  linear_combination h
