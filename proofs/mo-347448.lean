import OMAStatements.S_mo_347448
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace OMA.P_mo_347448

open OMA.S_mo_347448

/-!
# Proof of Nilpotent vs Unstable Elements in U(sl_2) (mo-347448)
-/

/-! ## Section 1: Finite Sums and Matrix Algebra -/

private lemma finSum_zero {K : Type*} [CommRing K] :
    ∀ {d : Nat}, finSum (fun _ : Fin d => (0 : K)) = 0
  | 0 => rfl
  | _ + 1 => by simp [finSum, finSum_zero]

private lemma finSum_add {K : Type*} [CommRing K] :
    ∀ {d : Nat} (f g : Fin d → K),
      finSum (fun i => f i + g i) = finSum f + finSum g
  | 0, _, _ => by simp [finSum]
  | _ + 1, f, g => by
      simp only [finSum, finSum_add]
      ring

private lemma finSum_mul_left {K : Type*} [CommRing K] :
    ∀ {d : Nat} (c : K) (f : Fin d → K),
      finSum (fun i => c * f i) = c * finSum f
  | 0, _, _ => by simp [finSum]
  | _ + 1, c, f => by
      simp only [finSum, finSum_mul_left]
      ring

private lemma finSum_mul_right {K : Type*} [CommRing K] :
    ∀ {d : Nat} (f : Fin d → K) (c : K),
      finSum (fun i => f i * c) = finSum f * c
  | 0, _, _ => by simp [finSum]
  | _ + 1, f, c => by
      simp only [finSum, finSum_mul_right]
      ring

private lemma finSum_congr {K : Type*} [CommRing K] :
    ∀ {d : Nat} {f g : Fin d → K}, (∀ i, f i = g i) → finSum f = finSum g
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h => by
      simp only [finSum]
      rw [finSum_congr (fun i => h i.castSucc), h (Fin.last _)]

private lemma finSum_eq_zero {K : Type*} [CommRing K] {d : Nat} {f : Fin d → K}
    (h : ∀ i, f i = 0) : finSum f = 0 := by
  rw [finSum_congr h, finSum_zero]

private lemma finSum_comm {K : Type*} [CommRing K] :
    ∀ {d₁ d₂ : Nat} (f : Fin d₁ → Fin d₂ → K),
      finSum (fun i => finSum (fun j => f i j)) =
      finSum (fun j => finSum (fun i => f i j))
  | 0, _, _ => by simp [finSum, finSum_zero]
  | _ + 1, _, f => by
      simp only [finSum, finSum_add]
      rw [finSum_comm]

private lemma finSum_ite_eq {K : Type*} [CommRing K] :
    ∀ {d : Nat} (a : Fin d) (f : Fin d → K),
      finSum (fun i => if i = a then f i else 0) = f a
  | 0, a, _ => Fin.elim0 a
  | d + 1, a, f => by
      simp only [finSum]
      refine Fin.lastCases ?_ ?_ a
      · have h0 : ∀ i : Fin d, (if i.castSucc = Fin.last d then f i.castSucc else 0) = 0 := by
          intro i
          have hne : i.castSucc ≠ Fin.last d := by
            intro h; have hv := congrArg Fin.val h; simp at hv; omega
          simp [hne]
        rw [finSum_eq_zero h0]
        simp
      · intro b
        have h1 : (if Fin.last d = b.castSucc then f (Fin.last d) else 0) = 0 := by
          have hne : Fin.last d ≠ b.castSucc := by
            intro h; have hv := congrArg Fin.val h; simp at hv; omega
          simp [hne]
        have h2 : ∀ i : Fin d,
            (if i.castSucc = b.castSucc then f i.castSucc else 0) =
            (if i = b then f i.castSucc else 0) := by
          intro i
          by_cases hib : i = b
          · subst hib; simp
          · have hne : i.castSucc ≠ b.castSucc := by
              intro h; apply hib; apply Fin.ext; have hv := congrArg Fin.val h; simpa using hv
            simp [hib, hne]
        rw [h1, finSum_congr h2, finSum_ite_eq b (fun i => f i.castSucc)]
        ring

private lemma finSum_ite_eq' {K : Type*} [CommRing K] {d : Nat} (a : Fin d) (f : Fin d → K) :
    finSum (fun i => if a = i then f i else 0) = f a := by
  have h : ∀ i, (if a = i then f i else 0) = (if i = a then f i else 0) := by
    intro i
    by_cases hia : i = a
    · subst hia; simp
    · have hne : a ≠ i := Ne.symm hia
      simp [hia, hne]
  rw [finSum_congr h, finSum_ite_eq]

private lemma finSum_ite_val {K : Type*} [CommRing K] {d : Nat} (m : Nat) (hm : m < d)
    (f : Fin d → K) :
    finSum (fun i : Fin d => if i.val = m then f i else 0) = f ⟨m, hm⟩ := by
  have h : ∀ i : Fin d, (if i.val = m then f i else 0) = (if i = ⟨m, hm⟩ then f i else 0) := by
    intro i
    by_cases hi : i.val = m
    · have hEq : i = ⟨m, hm⟩ := Fin.ext hi
      rw [if_pos hi, if_pos hEq, hEq]
    · have : i ≠ ⟨m, hm⟩ := fun h => hi (congrArg Fin.val h)
      simp [this, hi]
  rw [finSum_congr h, finSum_ite_eq]

private lemma finSum_ite_val_out {K : Type*} [CommRing K] {d : Nat} (m : Nat) (hm : d ≤ m)
    (f : Fin d → K) :
    finSum (fun i : Fin d => if i.val = m then f i else 0) = 0 := by
  apply finSum_eq_zero
  intro i
  have : i.val ≠ m := by omega
  simp [this]

private lemma matMul_assoc {d : Nat} {K : Type*} [CommRing K] (A B C : Mat d K) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  calc finSum (fun k => finSum (fun l => A i l * B l k) * C k j)
      = finSum (fun k => finSum (fun l => (A i l * B l k) * C k j)) := by
          apply finSum_congr; intro k; rw [← finSum_mul_right]
    _ = finSum (fun l => finSum (fun k => A i l * (B l k * C k j))) := by
          rw [finSum_comm]
          apply finSum_congr; intro l; apply finSum_congr; intro k; ring
    _ = finSum (fun l => A i l * finSum (fun k => B l k * C k j)) := by
          apply finSum_congr; intro l; rw [← finSum_mul_left]

private lemma matMul_one {d : Nat} {K : Type*} [CommRing K] (A : Mat d K) :
    matMul A matOne = A := by
  funext i j
  simp only [matMul, matOne]
  have h : ∀ k, A i k * (if k = j then (1 : K) else 0) = if k = j then A i k else 0 := by
    intro k; split_ifs <;> ring
  rw [finSum_congr h, finSum_ite_eq]

private lemma matOne_mul {d : Nat} {K : Type*} [CommRing K] (A : Mat d K) :
    matMul matOne A = A := by
  funext i j
  simp only [matMul, matOne]
  have h : ∀ k, (if i = k then (1 : K) else 0) * A k j = if i = k then A k j else 0 := by
    intro k; split_ifs <;> ring
  rw [finSum_congr h, finSum_ite_eq']

private lemma matMul_zero {d : Nat} {K : Type*} [CommRing K] (A : Mat d K) :
    matMul A matZero = matZero := by
  funext i j; simp only [matMul, matZero, mul_zero]; exact finSum_zero

private lemma matZero_mul {d : Nat} {K : Type*} [CommRing K] (A : Mat d K) :
    matMul matZero A = matZero := by
  funext i j; simp only [matMul, matZero, zero_mul]; exact finSum_zero

private lemma matAdd_comm {d : Nat} {K : Type*} [CommRing K] (A B : Mat d K) :
    matAdd A B = matAdd B A := by
  funext i j; simp only [matAdd]; ring

private lemma matAdd_assoc {d : Nat} {K : Type*} [CommRing K] (A B C : Mat d K) :
    matAdd (matAdd A B) C = matAdd A (matAdd B C) := by
  funext i j; simp only [matAdd]; ring

private lemma matAdd_zero {d : Nat} {K : Type*} [CommRing K] (A : Mat d K) :
    matAdd A matZero = A := by
  funext i j; simp only [matAdd, matZero]; ring

private lemma matZero_add {d : Nat} {K : Type*} [CommRing K] (A : Mat d K) :
    matAdd matZero A = A := by
  funext i j; simp only [matAdd, matZero]; ring

private lemma matAdd_mul {d : Nat} {K : Type*} [CommRing K] (A B C : Mat d K) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j
  simp only [matMul, matAdd]
  rw [← finSum_add]
  apply finSum_congr; intro k; ring

private lemma matMul_add {d : Nat} {K : Type*} [CommRing K] (A B C : Mat d K) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j
  simp only [matMul, matAdd]
  rw [← finSum_add]
  apply finSum_congr; intro k; ring

private lemma matSmul_mul {d : Nat} {K : Type*} [CommRing K] (c : K) (A B : Mat d K) :
    matMul (matSmul c A) B = matSmul c (matMul A B) := by
  funext i j
  simp only [matMul, matSmul]
  rw [← finSum_mul_left]
  apply finSum_congr; intro k; ring

private lemma matMul_smul {d : Nat} {K : Type*} [CommRing K] (c : K) (A B : Mat d K) :
    matMul A (matSmul c B) = matSmul c (matMul A B) := by
  funext i j
  simp only [matMul, matSmul]
  rw [← finSum_mul_left]
  apply finSum_congr; intro k; ring

private lemma matNeg_eq_smul {d : Nat} {K : Type*} [CommRing K] (A : Mat d K) :
    matNeg A = matSmul (-1) A := by
  funext i j; simp only [matNeg, matSmul]; ring

private lemma matSmul_add {d : Nat} {K : Type*} [CommRing K] (c : K) (A B : Mat d K) :
    matSmul c (matAdd A B) = matAdd (matSmul c A) (matSmul c B) := by
  funext i j; simp only [matSmul, matAdd]; ring

private lemma matSmul_smul {d : Nat} {K : Type*} [CommRing K] (a b : K) (A : Mat d K) :
    matSmul a (matSmul b A) = matSmul (a * b) A := by
  funext i j; simp only [matSmul]; ring

private lemma matSmul_zero {d : Nat} {K : Type*} [CommRing K] (c : K) :
    matSmul c (matZero : Mat d K) = matZero := by
  funext i j; simp only [matSmul, matZero]; ring

private lemma matZero_smul {d : Nat} {K : Type*} [CommRing K] (A : Mat d K) :
    matSmul (0 : K) A = matZero := by
  funext i j; simp only [matSmul, matZero]; ring

private lemma matOne_smul {d : Nat} {K : Type*} [CommRing K] (A : Mat d K) :
    matSmul (1 : K) A = A := by
  funext i j; simp only [matSmul]; ring

private lemma matAdd_smul {d : Nat} {K : Type*} [CommRing K] (a b : K) (A : Mat d K) :
    matSmul (a + b) A = matAdd (matSmul a A) (matSmul b A) := by
  funext i j; simp only [matSmul, matAdd]; ring

private lemma matPow_succ_left {d : Nat} {K : Type*} [CommRing K] (A : Mat d K) (k : Nat) :
    matPow A (k + 1) = matMul A (matPow A k) := by
  induction k with
  | zero => simp [matPow, matMul_one, matOne_mul]
  | succ m ih =>
      calc matPow A (m + 2)
          = matMul (matPow A (m + 1)) A := rfl
        _ = matMul (matMul A (matPow A m)) A := by rw [ih]
        _ = matMul A (matMul (matPow A m) A) := matMul_assoc _ _ _
        _ = matMul A (matPow A (m + 1)) := rfl

private lemma matPow_add {d : Nat} {K : Type*} [CommRing K] (A : Mat d K) (a b : Nat) :
    matPow A (a + b) = matMul (matPow A a) (matPow A b) := by
  induction b with
  | zero => simp [matPow, matMul_one]
  | succ k ih =>
      rw [Nat.add_succ, matPow, ih, matMul_assoc, ← matPow]

private lemma matPow_smul {d : Nat} {K : Type*} [CommRing K] (c : K) (A : Mat d K) (k : Nat) :
    matPow (matSmul c A) k = matSmul (c ^ k) (matPow A k) := by
  induction k with
  | zero => simp [matPow, matOne_smul]
  | succ m ih =>
      rw [matPow, ih, matSmul_mul, matMul_smul, matSmul_smul, pow_succ, matPow]

private lemma matPow_zero_of_ge {d : Nat} {K : Type*} [CommRing K] {A : Mat d K} {m k : Nat}
    (h : matPow A m = matZero) (hk : m ≤ k) : matPow A k = matZero := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [matPow_add, h, matZero_mul]

private lemma matPow_conj {d : Nat} {K : Type*} [CommRing K] (P Q A : Mat d K)
    (hPQ : matMul P Q = matOne) (hQP : matMul Q P = matOne) (k : Nat) :
    matPow (matMul (matMul P A) Q) k = matMul (matMul P (matPow A k)) Q := by
  induction k with
  | zero => simp only [matPow, matMul_one, hPQ]
  | succ m ih =>
      calc matPow (matMul (matMul P A) Q) (m + 1)
          = matMul (matMul (matMul P (matPow A m)) Q) (matMul (matMul P A) Q) := by rw [matPow, ih]
        _ = matMul (matMul P (matPow A m)) (matMul Q (matMul (matMul P A) Q)) := matMul_assoc _ _ _
        _ = matMul (matMul P (matPow A m)) (matMul (matMul (matMul Q P) A) Q) := by
              rw [← matMul_assoc Q (matMul P A) Q, ← matMul_assoc Q P A]
        _ = matMul (matMul P (matPow A m)) (matMul A Q) := by rw [hQP, matOne_mul]
        _ = matMul (matMul P (matMul (matPow A m) A)) Q := by
              rw [← matMul_assoc (matMul P (matPow A m)) A Q, matMul_assoc P (matPow A m) A]

private def matTrace {d : Nat} {K : Type*} [CommRing K] (A : Mat d K) : K :=
  finSum (fun i : Fin d => A i i)

private lemma matTrace_zero {d : Nat} {K : Type*} [CommRing K] :
    matTrace (matZero : Mat d K) = 0 := finSum_zero

private def ShiftLower {d : Nat} {K : Type*} [CommRing K] (s : Nat) (A : Mat d K) : Prop :=
  ∀ i j : Fin d, i.val < j.val + s → A i j = 0

private lemma shiftLower_add {d : Nat} {K : Type*} [CommRing K] {s : Nat} {A B : Mat d K}
    (hA : ShiftLower s A) (hB : ShiftLower s B) : ShiftLower s (matAdd A B) := by
  intro i j hij
  simp only [matAdd, hA i j hij, hB i j hij, add_zero]

private lemma shiftLower_smul {d : Nat} {K : Type*} [CommRing K] {s : Nat} {c : K} {A : Mat d K}
    (hA : ShiftLower s A) : ShiftLower s (matSmul c A) := by
  intro i j hij
  simp only [matSmul, hA i j hij, mul_zero]

private lemma shiftLower_mul {d : Nat} {K : Type*} [CommRing K] {s₁ s₂ : Nat} {A B : Mat d K}
    (hA : ShiftLower s₁ A) (hB : ShiftLower s₂ B) : ShiftLower (s₁ + s₂) (matMul A B) := by
  intro i j hij
  simp only [matMul]
  apply finSum_eq_zero
  intro k
  by_cases hik : i.val < k.val + s₁
  · rw [hA i k hik, zero_mul]
  · have hkj : k.val < j.val + s₂ := by omega
    rw [hB k j hkj, mul_zero]

private lemma shiftLower_pow {d : Nat} {K : Type*} [CommRing K] {A : Mat d K}
    (hA : ShiftLower 1 A) (k : Nat) : ShiftLower k (matPow A k) := by
  induction k with
  | zero =>
      intro i j hij
      simp only [matPow, matOne]
      have hne : i ≠ j := by intro h; subst h; omega
      simp [hne]
  | succ m ih =>
      rw [matPow]
      exact shiftLower_mul ih hA

private lemma shiftLower_nilpotent {d : Nat} {K : Type*} [CommRing K] {A : Mat d K}
    (hA : ShiftLower 1 A) : matPow A d = matZero := by
  have h := shiftLower_pow hA d
  funext i j
  exact h i j (by have := i.isLt; omega)

private def ShiftUpper {d : Nat} {K : Type*} [CommRing K] (s : Nat) (A : Mat d K) : Prop :=
  ∀ i j : Fin d, j.val < i.val + s → A i j = 0

private lemma shiftUpper_mul {d : Nat} {K : Type*} [CommRing K] {s₁ s₂ : Nat} {A B : Mat d K}
    (hA : ShiftUpper s₁ A) (hB : ShiftUpper s₂ B) : ShiftUpper (s₁ + s₂) (matMul A B) := by
  intro i j hij
  simp only [matMul]
  apply finSum_eq_zero
  intro k
  by_cases hkj : j.val < k.val + s₂
  · rw [hB k j hkj, mul_zero]
  · have hik : k.val < i.val + s₁ := by omega
    rw [hA i k hik, zero_mul]

private lemma shiftUpper_pow {d : Nat} {K : Type*} [CommRing K] {A : Mat d K}
    (hA : ShiftUpper 1 A) (k : Nat) : ShiftUpper k (matPow A k) := by
  induction k with
  | zero =>
      intro i j hij
      simp only [matPow, matOne]
      have hne : i ≠ j := by intro h; subst h; omega
      simp [hne]
  | succ m ih =>
      rw [matPow]
      exact shiftUpper_mul ih hA

private lemma shiftUpper_nilpotent {d : Nat} {K : Type*} [CommRing K] {A : Mat d K}
    (hA : ShiftUpper 1 A) : matPow A d = matZero := by
  have h := shiftUpper_pow hA d
  funext i j
  exact h i j (by have := j.isLt; omega)

/-! ## Section 2: sl_2 Representation Relations and Nilpotent Exponentials -/

private lemma repE_shiftUpper (n : Nat) (K : Type*) [CommRing K] :
    ShiftUpper 1 (repE n K) := by
  intro i j hij
  simp only [repE]
  have : ¬ (i.val + 1 = j.val) := by omega
  simp [this]

private lemma repF_shiftLower (n : Nat) (K : Type*) [CommRing K] :
    ShiftLower 1 (repF n K) := by
  intro i j hij
  simp only [repF]
  have : ¬ (i.val = j.val + 1) := by omega
  simp [this]

private lemma repE_nilpotent (n : Nat) (K : Type*) [CommRing K] :
    matPow (repE n K) (n + 1) = matZero :=
  shiftUpper_nilpotent (repE_shiftUpper n K)

private lemma repF_nilpotent (n : Nat) (K : Type*) [CommRing K] :
    matPow (repF n K) (n + 1) = matZero :=
  shiftLower_nilpotent (repF_shiftLower n K)

private lemma repE_mul_repF (n : Nat) (K : Type*) [CommRing K] :
    matMul (repE n K) (repF n K) =
    fun i j => if i = j then (((i.val + 1) * (n - i.val) : Nat) : K) else 0 := by
  funext i j
  simp only [matMul, repE, repF]
  have h : ∀ k : Fin (n + 1),
      (if i.val + 1 = k.val then ((k.val * (n + 1 - k.val) : Nat) : K) else 0) *
      (if k.val = j.val + 1 then (1 : K) else 0) =
      (if k.val = i.val + 1 then
        if i = j then (((i.val + 1) * (n - i.val) : Nat) : K) else 0
      else 0) := by
    intro k
    by_cases h1 : i.val + 1 = k.val
    · have h1' : k.val = i.val + 1 := h1.symm
      by_cases hij : i = j
      · subst hij
        have hsub : n + 1 - (i.val + 1) = n - i.val := by omega
        rw [if_pos h1, if_pos h1', if_pos h1', if_pos rfl, h1', hsub, mul_one]
      · have hne : ¬ (k.val = j.val + 1) := by
          intro h2; exact hij (Fin.ext (by omega))
        rw [if_pos h1, if_neg hne, if_pos h1', if_neg hij, mul_zero]
    · have h1' : ¬ (k.val = i.val + 1) := fun h => h1 h.symm
      rw [if_neg h1, if_neg h1', zero_mul]
  rw [finSum_congr h]
  by_cases hi : i.val + 1 < n + 1
  · rw [finSum_ite_val (i.val + 1) hi]
  · rw [finSum_ite_val_out (i.val + 1) (by omega)]
    split_ifs with hij
    · have : n - i.val = 0 := by omega
      simp [this]
    · rfl

private lemma repF_mul_repE (n : Nat) (K : Type*) [CommRing K] :
    matMul (repF n K) (repE n K) =
    fun i j => if i = j then ((i.val * (n + 1 - i.val) : Nat) : K) else 0 := by
  funext i j
  simp only [matMul, repE, repF]
  have h : ∀ k : Fin (n + 1),
      (if i.val = k.val + 1 then (1 : K) else 0) *
      (if k.val + 1 = j.val then ((j.val * (n + 1 - j.val) : Nat) : K) else 0) =
      (if k.val + 1 = i.val then
        if i = j then ((i.val * (n + 1 - i.val) : Nat) : K) else 0
      else 0) := by
    intro k
    by_cases h1 : i.val = k.val + 1
    · have h1' : k.val + 1 = i.val := h1.symm
      by_cases hij : i = j
      · subst hij
        rw [if_pos h1, if_pos h1', if_pos h1', if_pos rfl, one_mul]
      · have hne : ¬ (k.val + 1 = j.val) := by
          intro h2; exact hij (Fin.ext (by omega))
        rw [if_pos h1, if_neg hne, if_pos h1', if_neg hij, mul_zero]
    · have h1' : ¬ (k.val + 1 = i.val) := fun h => h1 h.symm
      rw [if_neg h1, if_neg h1', zero_mul]
  rw [finSum_congr h]
  by_cases hi0 : i.val = 0
  · rw [finSum_eq_zero (fun k => if_neg (by omega))]
    split_ifs
    · simp [hi0]
    · rfl
  · have hpred : i.val - 1 < n + 1 := by omega
    have h2 : ∀ k : Fin (n + 1),
        (if k.val + 1 = i.val then
          if i = j then ((i.val * (n + 1 - i.val) : Nat) : K) else 0
        else 0) =
        (if k.val = i.val - 1 then
          if i = j then ((i.val * (n + 1 - i.val) : Nat) : K) else 0
        else 0) := by
      intro k
      have heq : (k.val + 1 = i.val) ↔ (k.val = i.val - 1) := by omega
      simp [heq]
    rw [finSum_congr h2, finSum_ite_val (i.val - 1) hpred]

private lemma rep_comm_EF (n : Nat) (K : Type*) [CommRing K] :
    matMul (repE n K) (repF n K) = matAdd (matMul (repF n K) (repE n K)) (repH n K) := by
  rw [repE_mul_repF, repF_mul_repE]
  funext i j
  simp only [matAdd, repH]
  split_ifs with hij
  · have hi : i.val ≤ n := by omega
    have hnat_gen : ∀ a b : Nat, a ≤ b → (a + 1) * (b - a) + 2 * a = a * (b + 1 - a) + b := by
      intro a b hab
      have h1 : b + 1 - a = (b - a) + 1 := by omega
      have h2 : b = (b - a) + a := by omega
      rw [h1]
      conv_rhs => arg 2; rw [h2]
      ring
    have hnat := hnat_gen i.val n hi
    have hcast : (((i.val + 1) * (n - i.val) : Nat) : K) + 2 * (i.val : K) =
        ((i.val * (n + 1 - i.val) : Nat) : K) + (n : K) := by
      have hc := congrArg (Nat.cast (R := K)) hnat
      simp only [Nat.cast_add] at hc
      have h2m : ((2 * i.val : Nat) : K) = 2 * (i.val : K) := by push_cast; ring
      rw [h2m] at hc
      exact hc
    linear_combination hcast
  · ring

private lemma rep_comm_HE (n : Nat) (K : Type*) [CommRing K] :
    matMul (repH n K) (repE n K) =
    matAdd (matMul (repE n K) (repH n K)) (matSmul 2 (repE n K)) := by
  funext i j
  simp only [matMul, matAdd, matSmul, repH, repE]
  have hL : ∀ k : Fin (n + 1),
      (if i = k then (n : K) - 2 * (i.val : K) else 0) *
      (if k.val + 1 = j.val then ((j.val * (n + 1 - j.val) : Nat) : K) else 0) =
      (if i = k then ((n : K) - 2 * (i.val : K)) *
        (if k.val + 1 = j.val then ((j.val * (n + 1 - j.val) : Nat) : K) else 0) else 0) := by
    intro k; split_ifs <;> ring
  have hR : ∀ k : Fin (n + 1),
      (if i.val + 1 = k.val then ((k.val * (n + 1 - k.val) : Nat) : K) else 0) *
      (if k = j then (n : K) - 2 * (k.val : K) else 0) =
      (if k = j then (if i.val + 1 = k.val then ((k.val * (n + 1 - k.val) : Nat) : K) else 0) *
        ((n : K) - 2 * (k.val : K)) else 0) := by
    intro k; split_ifs <;> ring
  rw [finSum_congr hL, finSum_ite_eq', finSum_congr hR, finSum_ite_eq]
  split_ifs with h
  · have hcast : (j.val : K) = (i.val : K) + 1 := by
      have hc := congrArg (Nat.cast (R := K)) h.symm
      push_cast at hc; exact hc
    rw [hcast]; ring
  · ring

private lemma rep_comm_HF (n : Nat) (K : Type*) [CommRing K] :
    matMul (repH n K) (repF n K) =
    matAdd (matMul (repF n K) (repH n K)) (matSmul (-2) (repF n K)) := by
  funext i j
  simp only [matMul, matAdd, matSmul, repH, repF]
  have hL : ∀ k : Fin (n + 1),
      (if i = k then (n : K) - 2 * (i.val : K) else 0) *
      (if k.val = j.val + 1 then (1 : K) else 0) =
      (if i = k then ((n : K) - 2 * (i.val : K)) *
        (if k.val = j.val + 1 then (1 : K) else 0) else 0) := by
    intro k; split_ifs <;> ring
  have hR : ∀ k : Fin (n + 1),
      (if i.val = k.val + 1 then (1 : K) else 0) *
      (if k = j then (n : K) - 2 * (k.val : K) else 0) =
      (if k = j then (if i.val = k.val + 1 then (1 : K) else 0) *
        ((n : K) - 2 * (k.val : K)) else 0) := by
    intro k; split_ifs <;> ring
  rw [finSum_congr hL, finSum_ite_eq', finSum_congr hR, finSum_ite_eq]
  split_ifs with h
  · have hcast : (i.val : K) = (j.val : K) + 1 := by
      have hc := congrArg (Nat.cast (R := K)) h
      push_cast at hc; exact hc
    rw [hcast]; ring
  · ring

private def fact : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * fact k

private lemma fact_pos : ∀ k : Nat, 0 < fact k
  | 0 => Nat.zero_lt_one
  | k + 1 => Nat.mul_pos (Nat.succ_pos k) (fact_pos k)

private lemma fact_ne_zero {K : Type*} [Field K] [CharZero K] (k : Nat) :
    (fact k : K) ≠ 0 := by
  exact_mod_cast Nat.ne_of_gt (fact_pos k)

private def matSum {d : Nat} {K : Type*} [CommRing K] :
    ∀ {m : Nat}, (Fin m → Mat d K) → Mat d K
  | 0, _ => matZero
  | _ + 1, f => matAdd (matSum (fun i => f i.castSucc)) (f (Fin.last _))

private lemma matSum_apply {d : Nat} {K : Type*} [CommRing K] :
    ∀ {m : Nat} (f : Fin m → Mat d K) (i j : Fin d),
      matSum f i j = finSum (fun k => f k i j)
  | 0, _, _, _ => rfl
  | _ + 1, f, i, j => by
      simp only [matSum, matAdd, finSum, matSum_apply]

private lemma matSum_add {d : Nat} {K : Type*} [CommRing K] {m : Nat}
    (f g : Fin m → Mat d K) :
    matSum (fun k => matAdd (f k) (g k)) = matAdd (matSum f) (matSum g) := by
  funext i j; simp only [matSum_apply, matAdd, finSum_add]

private lemma matSum_congr {d : Nat} {K : Type*} [CommRing K] {m : Nat}
    {f g : Fin m → Mat d K} (h : ∀ k, f k = g k) : matSum f = matSum g := by
  funext i j; simp only [matSum_apply]; apply finSum_congr; intro k; rw [h k]

private lemma matSum_mul_right {d : Nat} {K : Type*} [CommRing K] {m : Nat}
    (f : Fin m → Mat d K) (B : Mat d K) :
    matMul (matSum f) B = matSum (fun k => matMul (f k) B) := by
  induction m with
  | zero => simp [matSum, matZero_mul]
  | succ m ih =>
      simp only [matSum, matAdd_mul, ih]

private lemma matMul_matSum {d : Nat} {K : Type*} [CommRing K] {m : Nat}
    (A : Mat d K) (f : Fin m → Mat d K) :
    matMul A (matSum f) = matSum (fun k => matMul A (f k)) := by
  induction m with
  | zero => simp [matSum, matMul_zero]
  | succ m ih =>
      simp only [matSum, matMul_add, ih]

private def matExp {d : Nat} {K : Type*} [Field K] (m : Nat) (N : Mat d K) : Mat d K :=
  matSum (fun k : Fin m => matSmul ((fact k.val : K)⁻¹) (matPow N k.val))

private lemma matExp_succ {d : Nat} {K : Type*} [Field K] (m : Nat) (N : Mat d K) :
    matExp (m + 1) N = matAdd (matExp m N) (matSmul ((fact m : K)⁻¹) (matPow N m)) := rfl

private lemma matExp_eq_of_nilp {d : Nat} {K : Type*} [Field K] {N : Mat d K} {m : Nat}
    (hN : matPow N m = matZero) :
    ∀ k : Nat, matExp (m + k) N = matExp m N
  | 0 => rfl
  | k + 1 => by
      rw [← Nat.add_assoc, matExp_succ, matPow_zero_of_ge hN (Nat.le_add_right m k),
        matSmul_zero, matAdd_zero, matExp_eq_of_nilp hN k]

private def binomSum {K : Type*} [Field K] (s : Nat) : K :=
  finSum (fun k : Fin (s + 1) =>
    (fact k.val : K)⁻¹ * ((-1 : K) ^ (s - k.val) * (fact (s - k.val) : K)⁻¹))

private lemma binomSum_zero {K : Type*} [Field K] :
    binomSum (K := K) 0 = 1 := by
  simp [binomSum, finSum, fact]

private lemma binomSum_succ {K : Type*} [Field K] [CharZero K] (s : Nat) :
    binomSum (K := K) (s + 1) = 0 := by
  -- Use Pascal identity: s+1 = k + (s+1-k), so (s+1)*term_k = k*term_k + (s+1-k)*term_k
  -- telescopes to 0!
  have hs : ((s + 1 : Nat) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero s
  suffices h : ((s + 1 : Nat) : K) * binomSum (K := K) (s + 1) = 0 by
    rcases mul_eq_zero.mp h with h0 | h1
    · exact absurd h0 hs
    · exact h1
  simp only [binomSum, ← finSum_mul_left]
  -- Write (s+1) * term(k) = g(k) - g(k+1) where g(0) = 0 and g(s+2) = 0
  let g : Nat → K := fun r =>
    if r = 0 then 0
    else if r ≤ s + 1 then
      (fact (r - 1) : K)⁻¹ * ((-1 : K) ^ (s + 1 - r) * (fact (s + 1 - r) : K)⁻¹)
    else 0
  have htel : ∀ k : Fin (s + 2),
      ((s + 1 : Nat) : K) *
        ((fact k.val : K)⁻¹ * ((-1 : K) ^ (s + 1 - k.val) * (fact (s + 1 - k.val) : K)⁻¹)) =
      g k.val - g (k.val + 1) := by
    intro k
    have hk_le : k.val ≤ s + 1 := by omega
    by_cases hk0 : k.val = 0
    · simp only [g, hk0, ↓reduceIte, Nat.sub_zero, Nat.zero_add, Nat.one_ne_zero,
        Nat.succ_le_succ_iff, Nat.zero_le, Nat.sub_self, Nat.add_sub_cancel]
      have hfs : (fact (s + 1) : K) = ((s + 1 : Nat) : K) * (fact s : K) := by
        simp [fact]
      have hf0 : (fact 0 : K) = 1 := by simp [fact]
      have hne1 : (fact s : K) ≠ 0 := fact_ne_zero s
      have hpow : (-1 : K) ^ (s + 1) = - ((-1 : K) ^ s) := by rw [pow_succ]; ring
      rw [hfs, hf0, hpow]
      field_simp [hs, hne1]; ring
    · by_cases hks : k.val = s + 1
      · have hnot : ¬ (s + 1 + 1 ≤ s + 1) := by omega
        simp only [g, hks, Nat.succ_ne_zero, ↓reduceIte, le_refl, hnot, Nat.sub_self,
          pow_zero, sub_zero, Nat.add_sub_cancel]
        have hfs : (fact (s + 1) : K) = ((s + 1 : Nat) : K) * (fact s : K) := by
          simp [fact]
        have hf0 : (fact 0 : K) = 1 := by simp [fact]
        have hne1 : (fact s : K) ≠ 0 := fact_ne_zero s
        rw [hfs, hf0]
        field_simp [hs, hne1]
      · have hk1 : k.val + 1 ≤ s + 1 := by omega
        have hk_sub : s + 1 - k.val = (s + 1 - (k.val + 1)) + 1 := by omega
        have hk_pred : k.val = (k.val - 1) + 1 := by omega
        simp only [g, hk0, hk_le, hk1, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hf1 : (fact k.val : K) = (k.val : K) * (fact (k.val - 1) : K) := by
          conv_lhs => rw [hk_pred]
          simp [fact, hk_pred.symm]
        have hf2 : (fact (s + 1 - k.val) : K) =
            ((s + 1 - k.val : Nat) : K) * (fact (s + 1 - (k.val + 1)) : K) := by
          have hfnat : fact (s + 1 - k.val) = (s + 1 - k.val) * fact (s + 1 - (k.val + 1)) := by
            conv_lhs => rw [hk_sub]
            rw [fact, ← hk_sub]
          exact_mod_cast hfnat
        have hpow : (-1 : K) ^ (s + 1 - k.val) = - ((-1 : K) ^ (s + 1 - (k.val + 1))) := by
          rw [hk_sub, pow_succ]; ring
        have hsum : (k.val : K) + ((s + 1 - k.val : Nat) : K) = ((s + 1 : Nat) : K) := by
          exact_mod_cast Nat.add_sub_of_le hk_le
        have hne_k : (k.val : K) ≠ 0 := by exact_mod_cast hk0
        have hne_s : ((s + 1 - k.val : Nat) : K) ≠ 0 := by exact_mod_cast (show s + 1 - k.val ≠ 0 by omega)
        have hne_f1 : (fact (k.val - 1) : K) ≠ 0 := fact_ne_zero (k.val - 1)
        have hne_f2 : (fact (s + 1 - (k.val + 1)) : K) ≠ 0 := fact_ne_zero (s + 1 - (k.val + 1))
        rw [hf1, hf2, hpow]
        field_simp [hne_k, hne_s, hne_f1, hne_f2]
        linear_combination hsum
  rw [finSum_congr htel]
  -- Telescoping sum of g k - g (k+1) over Fin (s+2) equals g 0 - g (s+2) = 0
  have htele_gen : ∀ m : Nat, finSum (fun k : Fin m => g k.val - g (k.val + 1)) = g 0 - g m := by
    intro m
    induction m with
    | zero => simp [finSum]
    | succ m ih =>
        simp only [finSum, Fin.val_castSucc, Fin.val_last, ih]
        ring
  rw [htele_gen (s + 2)]
  have hnot : ¬ (s + 2 ≤ s + 1) := by omega
  simp [g, hnot]

private lemma matExp_mul_neg {d : Nat} {K : Type*} [Field K] [CharZero K]
    {N : Mat d K} {m : Nat} (hm : 0 < m) (hN : matPow N m = matZero) :
    matMul (matExp m N) (matExp m (matNeg N)) = matOne := by
  -- Expand the double sum and group by total degree s = a + b < m
  simp only [matExp, matSum_mul_right, matMul_matSum]
  funext i j
  simp only [matSum_apply]
  have hterm : ∀ a b : Fin m,
      matMul (matSmul ((fact a.val : K)⁻¹) (matPow N a.val))
        (matSmul ((fact b.val : K)⁻¹) (matPow (matNeg N) b.val)) i j =
      ((fact a.val : K)⁻¹ * ((-1 : K) ^ b.val * (fact b.val : K)⁻¹)) *
        matPow N (a.val + b.val) i j := by
    intro a b
    rw [matNeg_eq_smul, matPow_smul, matSmul_smul, matSmul_mul, matMul_smul, matSmul_smul,
      ← matPow_add]
    simp only [matSmul]
    ring
  have h1 : finSum (fun a : Fin m => finSum (fun b : Fin m =>
      matMul (matSmul ((fact a.val : K)⁻¹) (matPow N a.val))
        (matSmul ((fact b.val : K)⁻¹) (matPow (matNeg N) b.val)) i j)) =
      finSum (fun a : Fin m => finSum (fun b : Fin m =>
        ((fact a.val : K)⁻¹ * ((-1 : K) ^ b.val * (fact b.val : K)⁻¹)) *
          matPow N (a.val + b.val) i j)) := by
    apply finSum_congr; intro a; apply finSum_congr; intro b; exact hterm a b
  rw [finSum_comm, h1]
  -- Rewrite each term as a sum over s : Fin m of (if a + b = s then ... else 0)
  have h2 : ∀ a b : Fin m,
      ((fact a.val : K)⁻¹ * ((-1 : K) ^ b.val * (fact b.val : K)⁻¹)) *
        matPow N (a.val + b.val) i j =
      finSum (fun s : Fin m =>
        if s.val = a.val + b.val then
          ((fact a.val : K)⁻¹ * ((-1 : K) ^ b.val * (fact b.val : K)⁻¹)) *
            matPow N s.val i j
        else 0) := by
    intro a b
    by_cases hab : a.val + b.val < m
    · rw [finSum_ite_val (a.val + b.val) hab]
    · rw [finSum_ite_val_out (a.val + b.val) (by omega)]
      rw [matPow_zero_of_ge hN (by omega)]
      simp [matZero]
  have h3 : finSum (fun a : Fin m => finSum (fun b : Fin m =>
      ((fact a.val : K)⁻¹ * ((-1 : K) ^ b.val * (fact b.val : K)⁻¹)) *
        matPow N (a.val + b.val) i j)) =
      finSum (fun s : Fin m =>
        binomSum (K := K) s.val * matPow N s.val i j) := by
    calc finSum (fun a : Fin m => finSum (fun b : Fin m =>
            ((fact a.val : K)⁻¹ * ((-1 : K) ^ b.val * (fact b.val : K)⁻¹)) *
              matPow N (a.val + b.val) i j))
        = finSum (fun a : Fin m => finSum (fun b : Fin m => finSum (fun s : Fin m =>
            if s.val = a.val + b.val then
              ((fact a.val : K)⁻¹ * ((-1 : K) ^ b.val * (fact b.val : K)⁻¹)) *
                matPow N s.val i j
            else 0))) := by
              apply finSum_congr; intro a; apply finSum_congr; intro b; exact h2 a b
      _ = finSum (fun a : Fin m => finSum (fun s : Fin m => finSum (fun b : Fin m =>
            if s.val = a.val + b.val then
              ((fact a.val : K)⁻¹ * ((-1 : K) ^ b.val * (fact b.val : K)⁻¹)) *
                matPow N s.val i j
            else 0))) := by
              apply finSum_congr; intro a; exact finSum_comm _
      _ = finSum (fun s : Fin m => finSum (fun a : Fin m => finSum (fun b : Fin m =>
            if s.val = a.val + b.val then
              ((fact a.val : K)⁻¹ * ((-1 : K) ^ b.val * (fact b.val : K)⁻¹)) *
                matPow N s.val i j
            else 0))) := finSum_comm _
      _ = finSum (fun s : Fin m => binomSum (K := K) s.val * matPow N s.val i j) := by
          apply finSum_congr; intro s
          have hinner : ∀ a : Fin m,
              finSum (fun b : Fin m =>
                if s.val = a.val + b.val then
                  ((fact a.val : K)⁻¹ * ((-1 : K) ^ b.val * (fact b.val : K)⁻¹)) *
                    matPow N s.val i j
                else 0) =
              (if a.val ≤ s.val then
                ((fact a.val : K)⁻¹ * ((-1 : K) ^ (s.val - a.val) * (fact (s.val - a.val) : K)⁻¹)) *
                  matPow N s.val i j
              else 0) := by
            intro a
            by_cases has : a.val ≤ s.val
            · have hlt : s.val - a.val < m := by omega
              have hcond : ∀ b : Fin m,
                  (if s.val = a.val + b.val then
                    ((fact a.val : K)⁻¹ * ((-1 : K) ^ b.val * (fact b.val : K)⁻¹)) *
                      matPow N s.val i j
                  else 0) =
                  (if b.val = s.val - a.val then
                    ((fact a.val : K)⁻¹ * ((-1 : K) ^ b.val * (fact b.val : K)⁻¹)) *
                      matPow N s.val i j
                  else 0) := by
                intro b; have : (s.val = a.val + b.val) ↔ (b.val = s.val - a.val) := by omega
                simp [this]
              rw [finSum_congr hcond, finSum_ite_val (s.val - a.val) hlt]
              simp [has]
            · simp only [has, ↓reduceIte]
              apply finSum_eq_zero; intro b
              have : s.val ≠ a.val + b.val := by omega
              simp [this]
          rw [finSum_congr hinner]
          -- Compare sum over a : Fin m (if a ≤ s) with sum over a : Fin (s + 1)
          have htrunc : ∀ (r : Nat) (hr : r ≤ m) (f : Nat → K),
              finSum (fun a : Fin m => if a.val < r then f a.val else 0) =
              finSum (fun a : Fin r => f a.val) := by
            intro r hr f
            induction r with
            | zero =>
                simp only [finSum]
                apply finSum_eq_zero; intro a; simp
            | succ r ih =>
                simp only [finSum, Fin.val_castSucc, Fin.val_last]
                rw [← ih (by omega)]
                have hsplit : ∀ a : Fin m,
                    (if a.val < r + 1 then f a.val else 0) =
                    (if a.val < r then f a.val else 0) + (if a.val = r then f a.val else 0) := by
                  intro a
                  by_cases h1 : a.val < r
                  · have h2 : a.val < r + 1 := by omega
                    have h3 : a.val ≠ r := by omega
                    simp [h1, h2, h3]
                  · by_cases h3 : a.val = r
                    · have h2 : a.val < r + 1 := by omega
                      rw [if_pos h2, if_neg h1, if_pos h3, zero_add]
                    · have h2 : ¬ (a.val < r + 1) := by omega
                      simp [h1, h2, h3]
                rw [finSum_congr hsplit, finSum_add, finSum_ite_val r (by omega)]
          have hle_lt : ∀ a : Fin m,
              (if a.val ≤ s.val then
                ((fact a.val : K)⁻¹ * ((-1 : K) ^ (s.val - a.val) * (fact (s.val - a.val) : K)⁻¹)) *
                  matPow N s.val i j
              else 0) =
              (if a.val < s.val + 1 then
                ((fact a.val : K)⁻¹ * ((-1 : K) ^ (s.val - a.val) * (fact (s.val - a.val) : K)⁻¹)) *
                  matPow N s.val i j
              else 0) := by
            intro a; have : (a.val ≤ s.val) ↔ (a.val < s.val + 1) := by omega
            simp [this]
          rw [finSum_congr hle_lt,
            htrunc (s.val + 1) (by omega)
              (fun r => (fact r : K)⁻¹ * ((-1 : K) ^ (s.val - r) * (fact (s.val - r) : K)⁻¹) *
                matPow N s.val i j)]
          simp only [binomSum, finSum_mul_right]
  rw [h3]
  have h4 : ∀ s : Fin m,
      binomSum (K := K) s.val * matPow N s.val i j =
      if s.val = 0 then matOne i j else 0 := by
    intro s
    cases hsv : s.val with
    | zero => simp [binomSum_zero, matPow]
    | succ r => simp [binomSum_succ]
  rw [finSum_congr h4, finSum_ite_val 0 hm]

private lemma pow_mul_of_ad3 {d : Nat} {K : Type*} [Field K] [CharZero K]
    (N X X₁ X₂ : Mat d K)
    (h1 : matMul N X = matAdd (matMul X N) X₁)
    (h2 : matMul N X₁ = matAdd (matMul X₁ N) X₂)
    (h3 : matMul N X₂ = matMul X₂ N) :
    ∀ k : Nat,
      matMul (matPow N k) X =
      matAdd (matAdd (matMul X (matPow N k))
        (matSmul (k : K) (matMul X₁ (matPow N (k - 1)))))
        (matSmul (((k * (k - 1) : Nat) : K) * (2 : K)⁻¹) (matMul X₂ (matPow N (k - 2)))) := by
  intro k
  induction k with
  | zero =>
      simp [matPow, matOne_mul, matMul_one, matZero_smul, matAdd_zero]
  | succ k ih =>
      rw [matPow_succ_left, matMul_assoc, ih]
      rw [matMul_add, matMul_add, matMul_smul, matMul_smul]
      rw [← matMul_assoc N X, h1, matAdd_mul]
      rw [← matMul_assoc N X₁, h2, matAdd_mul, matSmul_add]
      rw [← matMul_assoc N X₂, h3]
      rw [matMul_assoc X N, matMul_assoc X₁ N, matMul_assoc X₂ N]
      rw [← matPow_succ_left N k]
      cases k with
      | zero =>
          simp [matPow, matMul_one, matOne_mul, matZero_smul, matOne_smul, matAdd_zero]
      | succ k' =>
          have hpow1 : matMul N (matPow N k') = matPow N (k' + 1) := (matPow_succ_left N k').symm
          rw [show k' + 1 - 1 = k' by omega, hpow1]
          cases k' with
          | zero =>
              have h2ne : (2 : K) ≠ 0 := by norm_num
              have h0 : matMul X₂ (matPow N 0) = X₂ := matMul_one X₂
              rw [show (0 + 1 + 1 - 2 : Nat) = 0 by omega, h0]
              funext i j
              simp only [matAdd, matSmul, matPow, matOne_mul, matMul_one]
              field_simp [h2ne]; ring
          | succ k'' =>
              have hpow2 : matMul N (matPow N k'') = matPow N (k'' + 1) := (matPow_succ_left N k'').symm
              rw [show k'' + 1 + 1 - 2 = k'' by omega, hpow2]
              rw [show k'' + 1 + 1 + 1 - 1 = k'' + 2 by omega,
                show k'' + 1 + 1 + 1 - 2 = k'' + 1 by omega]
              have h2ne : (2 : K) ≠ 0 := by norm_num
              funext i j
              simp only [matAdd, matSmul]
              push_cast
              field_simp [h2ne]; ring

private lemma matExp_conj_ad3 {d : Nat} {K : Type*} [Field K] [CharZero K]
    (N X X₁ X₂ : Mat d K) {m : Nat} (hm : 0 < m) (hN : matPow N m = matZero)
    (h1 : matMul N X = matAdd (matMul X N) X₁)
    (h2 : matMul N X₁ = matAdd (matMul X₁ N) X₂)
    (h3 : matMul N X₂ = matMul X₂ N) :
    matMul (matMul (matExp m N) X) (matExp m (matNeg N)) =
    matAdd (matAdd X X₁) (matSmul ((2 : K)⁻¹) X₂) := by
  suffices hcomm : matMul (matExp m N) X =
      matMul (matAdd (matAdd X X₁) (matSmul ((2 : K)⁻¹) X₂)) (matExp m N) by
    rw [hcomm, matMul_assoc, matExp_mul_neg hm hN, matMul_one]
  rw [← matExp_eq_of_nilp hN 2]
  simp only [matExp, matSum_mul_right]
  have hstep : ∀ k : Fin (m + 2),
      matMul (matSmul ((fact k.val : K)⁻¹) (matPow N k.val)) X =
      matAdd (matAdd
        (matMul X (matSmul ((fact k.val : K)⁻¹) (matPow N k.val)))
        (if k.val = 0 then matZero else matMul X₁ (matSmul ((fact (k.val - 1) : K)⁻¹) (matPow N (k.val - 1)))))
        (if k.val < 2 then matZero else
          matMul (matSmul ((2 : K)⁻¹) X₂) (matSmul ((fact (k.val - 2) : K)⁻¹) (matPow N (k.val - 2)))) := by
    intro k
    rw [matSmul_mul, pow_mul_of_ad3 N X X₁ X₂ h1 h2 h3 k.val,
      matSmul_add, matSmul_add, matSmul_smul, matSmul_smul, matMul_smul]
    congr 1
    · congr 1
      cases hk : k.val with
      | zero => simp [matZero_smul]
      | succ r =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, matMul_smul]
          have hfr : (fact (r + 1) : K) = ((r + 1 : Nat) : K) * (fact r : K) := by simp [fact]
          have hne1 : ((r + 1 : Nat) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
          have hne2 : (fact r : K) ≠ 0 := fact_ne_zero r
          congr 1
          rw [hfr]
          field_simp [hne1, hne2]
    · cases hk : k.val with
      | zero => simp [matZero_smul]
      | succ r =>
          cases r with
          | zero => simp [matZero_smul]
          | succ r' =>
              have hnot : ¬ (r' + 2 < 2) := by omega
              simp only [hnot, ↓reduceIte, Nat.add_sub_cancel, matSmul_mul, matMul_smul, matSmul_smul]
              have hfr : (fact (r' + 2) : K) =
                  ((r' + 2 : Nat) : K) * (((r' + 1 : Nat) : K) * (fact r' : K)) := by
                have hfn : fact (r' + 2) = (r' + 2) * ((r' + 1) * fact r') := rfl
                exact_mod_cast hfn
              have hne1 : ((r' + 2 : Nat) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (r' + 1)
              have hne2 : ((r' + 1 : Nat) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r'
              have hne3 : (fact r' : K) ≠ 0 := fact_ne_zero r'
              have h2ne : (2 : K) ≠ 0 := by norm_num
              congr 1
              rw [hfr]
              push_cast at hne1 hne2 ⊢
              field_simp [hne1, hne2, hne3, h2ne]; ring
  rw [matSum_congr hstep, matSum_add, matSum_add]
  have hS0 : matSum (fun k : Fin (m + 2) => matMul X (matSmul ((fact k.val : K)⁻¹) (matPow N k.val))) =
      matMul X (matExp m N) := by
    rw [← matMul_matSum]
    change matMul X (matExp (m + 2) N) = matMul X (matExp m N)
    rw [matExp_eq_of_nilp hN 2]
  have hS1 : matSum (fun k : Fin (m + 2) =>
      if k.val = 0 then matZero
      else matMul X₁ (matSmul ((fact (k.val - 1) : K)⁻¹) (matPow N (k.val - 1)))) =
      matMul X₁ (matExp m N) := by
    have hshift : ∀ (r : Nat) (f : Nat → Mat d K),
        matSum (fun k : Fin (r + 1) => if k.val = 0 then matZero else f (k.val - 1)) =
        matSum (fun k : Fin r => f k.val) := by
      intro r f
      induction r with
      | zero => simp [matSum, matZero_add]
      | succ r ih =>
          change matAdd (matSum (fun k : Fin (r + 1) => if k.val = 0 then matZero else f (k.val - 1)))
            (if r + 1 = 0 then matZero else f (r + 1 - 1)) =
            matAdd (matSum (fun k : Fin r => f k.val)) (f r)
          rw [ih]
          simp
    rw [hshift (m + 1) (fun r => matMul X₁ (matSmul ((fact r : K)⁻¹) (matPow N r))), ← matMul_matSum]
    change matMul X₁ (matExp (m + 1) N) = matMul X₁ (matExp m N)
    rw [matExp_eq_of_nilp hN 1]
  have hS2 : matSum (fun k : Fin (m + 2) =>
      if k.val < 2 then matZero
      else matMul (matSmul ((2 : K)⁻¹) X₂) (matSmul ((fact (k.val - 2) : K)⁻¹) (matPow N (k.val - 2)))) =
      matMul (matSmul ((2 : K)⁻¹) X₂) (matExp m N) := by
    have hshift2 : ∀ (r : Nat) (f : Nat → Mat d K),
        matSum (fun k : Fin (r + 2) => if k.val < 2 then matZero else f (k.val - 2)) =
        matSum (fun k : Fin r => f k.val) := by
      intro r f
      induction r with
      | zero => simp [matSum, matZero_add]
      | succ r ih =>
          have hnot : ¬ (r + 2 < 2) := by omega
          change matAdd (matSum (fun k : Fin (r + 2) => if k.val < 2 then matZero else f (k.val - 2)))
            (if r + 2 < 2 then matZero else f (r + 2 - 2)) =
            matAdd (matSum (fun k : Fin r => f k.val)) (f r)
          rw [ih]
          simp [hnot]
    rw [hshift2 m (fun r => matMul (matSmul ((2 : K)⁻¹) X₂) (matSmul ((fact r : K)⁻¹) (matPow N r))),
      ← matMul_matSum]
    rfl
  rw [hS0, hS1, hS2]
  change matAdd (matAdd (matMul X (matExp m N)) (matMul X₁ (matExp m N)))
      (matMul (matSmul 2⁻¹ X₂) (matExp m N)) =
    matMul (matAdd (matAdd X X₁) (matSmul 2⁻¹ X₂)) (matExp (m + 2) N)
  rw [matExp_eq_of_nilp hN 2, matAdd_mul, matAdd_mul]

private lemma sl2_conj_of_gens {K : Type*} [Field K] [CharZero K] (n : Nat) (g : SL2 K)
    (P Q : Mat (n + 1) K) (hPQ : matMul P Q = matOne) (hQP : matMul Q P = matOne)
    (hE : matMul (matMul P (repE n K)) Q = evalRep n (sl2Act g .genE))
    (hH : matMul (matMul P (repH n K)) Q = evalRep n (sl2Act g .genH))
    (hF : matMul (matMul P (repF n K)) Q = evalRep n (sl2Act g .genF)) :
    ∀ x : UExpr K, evalRep n (sl2Act g x) = matMul (matMul P (evalRep n x)) Q := by
  intro x
  induction x with
  | const c =>
      simp only [sl2Act, evalRep, matMul_smul, matSmul_mul, matMul_one, hPQ]
  | genE => exact hE.symm
  | genH => exact hH.symm
  | genF => exact hF.symm
  | add x y ihx ihy =>
      simp only [sl2Act, evalRep, ihx, ihy, matMul_add, matAdd_mul]
  | neg x ih =>
      simp only [sl2Act, evalRep, ih, matNeg_eq_smul, matMul_smul, matSmul_mul]
  | mul x y ihx ihy =>
      simp only [sl2Act, evalRep, ihx, ihy]
      calc matMul (matMul (matMul P (evalRep n x)) Q) (matMul (matMul P (evalRep n y)) Q)
          = matMul (matMul P (evalRep n x)) (matMul Q (matMul (matMul P (evalRep n y)) Q)) :=
              matMul_assoc _ _ _
        _ = matMul (matMul P (evalRep n x)) (matMul (matMul (matMul Q P) (evalRep n y)) Q) := by
              rw [← matMul_assoc Q (matMul P (evalRep n y)) Q, ← matMul_assoc Q P (evalRep n y)]
        _ = matMul (matMul P (evalRep n x)) (matMul (evalRep n y) Q) := by rw [hQP, matOne_mul]
        _ = matMul (matMul P (matMul (evalRep n x) (evalRep n y))) Q := by
              rw [← matMul_assoc (matMul P (evalRep n x)) (evalRep n y) Q, matMul_assoc P]

private def sl2Mul {K : Type*} [CommRing K] (g₁ g₂ : SL2 K) : SL2 K where
  a := g₁.a * g₂.a + g₁.b * g₂.c
  b := g₁.a * g₂.b + g₁.b * g₂.d
  c := g₁.c * g₂.a + g₁.d * g₂.c
  d := g₁.c * g₂.b + g₁.d * g₂.d
  det_eq := by
    have h1 := g₁.det_eq
    have h2 := g₂.det_eq
    linear_combination (g₂.a * g₂.d - g₂.b * g₂.c) * h1 + h2

private lemma evalRep_sl2Act_mul {K : Type*} [CommRing K] (n : Nat) (g₁ g₂ : SL2 K) :
    ∀ x : UExpr K, evalRep n (sl2Act (sl2Mul g₁ g₂) x) = evalRep n (sl2Act g₁ (sl2Act g₂ x)) := by
  intro x
  induction x with
  | const c => rfl
  | genE =>
      simp only [sl2Act, sl2Mul, evalRep, matSmul_mul, matOne_mul]
      funext i j; simp only [matAdd, matSmul]; ring
  | genH =>
      simp only [sl2Act, sl2Mul, evalRep, matSmul_mul, matOne_mul]
      funext i j; simp only [matAdd, matSmul]; ring
  | genF =>
      simp only [sl2Act, sl2Mul, evalRep, matSmul_mul, matOne_mul]
      funext i j; simp only [matAdd, matSmul]; ring
  | add x y ihx ihy => simp only [sl2Act, evalRep, ihx, ihy]
  | neg x ih => simp only [sl2Act, evalRep, ih]
  | mul x y ihx ihy => simp only [sl2Act, evalRep, ihx, ihy]

private lemma sl2_conj_uPlus {K : Type*} [Field K] [CharZero K] (n : Nat) (t : K) :
    let g : SL2 K := ⟨1, t, 0, 1, by ring⟩
    ∃ P Q : Mat (n + 1) K, matMul P Q = matOne ∧ matMul Q P = matOne ∧
      ∀ x : UExpr K, evalRep n (sl2Act g x) = matMul (matMul P (evalRep n x)) Q := by
  intro g
  let N := matSmul t (repE n K)
  have hN : matPow N (n + 1) = matZero := by
    rw [matPow_smul, repE_nilpotent, matSmul_zero]
  have hNneg : matPow (matNeg N) (n + 1) = matZero := by
    rw [matNeg_eq_smul, matPow_smul, hN, matSmul_zero]
  refine ⟨matExp (n + 1) N, matExp (n + 1) (matNeg N),
    matExp_mul_neg (Nat.succ_pos n) hN, ?_, ?_⟩
  · have hnn : matNeg (matNeg N) = N := by funext i j; simp [matNeg]
    simpa [hnn] using matExp_mul_neg (Nat.succ_pos n) hNneg
  · apply sl2_conj_of_gens n g _ _ (matExp_mul_neg (Nat.succ_pos n) hN)
      (by have hnn : matNeg (matNeg N) = N := by funext i j; simp [matNeg]
          simpa [hnn] using matExp_mul_neg (Nat.succ_pos n) hNneg)
    · -- E
      have h := matExp_conj_ad3 N (repE n K) matZero matZero (Nat.succ_pos n) hN
        (by rw [matAdd_zero, matSmul_mul, matMul_smul])
        (by rw [matMul_zero, matZero_mul, matAdd_zero])
        (by rw [matMul_zero, matZero_mul])
      rw [h]
      funext i j
      simp only [sl2Act, g, evalRep, matAdd, matSmul, matZero, matSmul_mul, matOne_mul]
      ring
    · -- H: [tE, H] = -2t E
      have h1 : matMul N (repH n K) = matAdd (matMul (repH n K) N) (matSmul (-2 * t) (repE n K)) := by
        have hHE := rep_comm_HE n K
        funext i j
        have hij := congrFun (congrFun hHE i) j
        simp only [N, matSmul_mul, matMul_smul, matAdd, matSmul] at hij ⊢
        linear_combination -t * hij
      have h := matExp_conj_ad3 N (repH n K) (matSmul (-2 * t) (repE n K)) matZero (Nat.succ_pos n) hN
        h1
        (by rw [matAdd_zero, matSmul_mul, matMul_smul, matSmul_mul, matMul_smul, matSmul_smul, matSmul_smul]; congr 1; ring)
        (by rw [matMul_zero, matZero_mul])
      rw [h]
      funext i j
      simp only [sl2Act, g, evalRep, matAdd, matSmul, matZero, matSmul_mul, matOne_mul]
      ring
    · -- F: [tE, F] = tH, [tE, tH] = -2t^2 E
      have h1 : matMul N (repF n K) = matAdd (matMul (repF n K) N) (matSmul t (repH n K)) := by
        have hEF := rep_comm_EF n K
        funext i j
        have hij := congrFun (congrFun hEF i) j
        simp only [N, matSmul_mul, matMul_smul, matAdd, matSmul] at hij ⊢
        linear_combination t * hij
      have h2 : matMul N (matSmul t (repH n K)) =
          matAdd (matMul (matSmul t (repH n K)) N) (matSmul (-2 * t * t) (repE n K)) := by
        have hHE := rep_comm_HE n K
        funext i j
        have hij := congrFun (congrFun hHE i) j
        simp only [N, matSmul_mul, matMul_smul, matAdd, matSmul] at hij ⊢
        linear_combination -(t * t) * hij
      have h3 : matMul N (matSmul (-2 * t * t) (repE n K)) =
          matMul (matSmul (-2 * t * t) (repE n K)) N := by
        rw [matSmul_mul, matMul_smul, matSmul_mul, matMul_smul, matSmul_smul, matSmul_smul]
        congr 1; ring
      have h := matExp_conj_ad3 N (repF n K) (matSmul t (repH n K)) (matSmul (-2 * t * t) (repE n K))
        (Nat.succ_pos n) hN h1 h2 h3
      rw [h]
      have h2ne : (2 : K) ≠ 0 := by norm_num
      funext i j
      simp only [sl2Act, g, evalRep, matAdd, matSmul, matSmul_mul, matOne_mul]
      field_simp [h2ne]; try ring

private lemma sl2_conj_uMinus {K : Type*} [Field K] [CharZero K] (n : Nat) (t : K) :
    let g : SL2 K := ⟨1, 0, t, 1, by ring⟩
    ∃ P Q : Mat (n + 1) K, matMul P Q = matOne ∧ matMul Q P = matOne ∧
      ∀ x : UExpr K, evalRep n (sl2Act g x) = matMul (matMul P (evalRep n x)) Q := by
  intro g
  let N := matSmul t (repF n K)
  have hN : matPow N (n + 1) = matZero := by
    rw [matPow_smul, repF_nilpotent, matSmul_zero]
  have hNneg : matPow (matNeg N) (n + 1) = matZero := by
    rw [matNeg_eq_smul, matPow_smul, hN, matSmul_zero]
  refine ⟨matExp (n + 1) N, matExp (n + 1) (matNeg N),
    matExp_mul_neg (Nat.succ_pos n) hN, ?_, ?_⟩
  · have hnn : matNeg (matNeg N) = N := by funext i j; simp [matNeg]
    simpa [hnn] using matExp_mul_neg (Nat.succ_pos n) hNneg
  · apply sl2_conj_of_gens n g _ _ (matExp_mul_neg (Nat.succ_pos n) hN)
      (by have hnn : matNeg (matNeg N) = N := by funext i j; simp [matNeg]
          simpa [hnn] using matExp_mul_neg (Nat.succ_pos n) hNneg)
    · -- E: [tF, E] = -tH, [tF, -tH] = -2t^2 F
      have h1 : matMul N (repE n K) = matAdd (matMul (repE n K) N) (matSmul (-t) (repH n K)) := by
        have hEF := rep_comm_EF n K
        funext i j
        have hij := congrFun (congrFun hEF i) j
        simp only [N, matSmul_mul, matMul_smul, matAdd, matSmul] at hij ⊢
        linear_combination -t * hij
      have h2 : matMul N (matSmul (-t) (repH n K)) =
          matAdd (matMul (matSmul (-t) (repH n K)) N) (matSmul (-2 * t * t) (repF n K)) := by
        have hHF := rep_comm_HF n K
        funext i j
        have hij := congrFun (congrFun hHF i) j
        simp only [N, matSmul_mul, matMul_smul, matAdd, matSmul] at hij ⊢
        linear_combination (t * t) * hij
      have h3 : matMul N (matSmul (-2 * t * t) (repF n K)) =
          matMul (matSmul (-2 * t * t) (repF n K)) N := by
        rw [matSmul_mul, matMul_smul, matSmul_mul, matMul_smul, matSmul_smul, matSmul_smul]
        congr 1; ring
      have h := matExp_conj_ad3 N (repE n K) (matSmul (-t) (repH n K)) (matSmul (-2 * t * t) (repF n K))
        (Nat.succ_pos n) hN h1 h2 h3
      rw [h]
      have h2ne : (2 : K) ≠ 0 := by norm_num
      funext i j
      simp only [sl2Act, g, evalRep, matAdd, matSmul, matSmul_mul, matOne_mul]
      field_simp [h2ne]; try ring
    · -- H: [tF, H] = 2t F
      have h1 : matMul N (repH n K) = matAdd (matMul (repH n K) N) (matSmul (2 * t) (repF n K)) := by
        have hHF := rep_comm_HF n K
        funext i j
        have hij := congrFun (congrFun hHF i) j
        simp only [N, matSmul_mul, matMul_smul, matAdd, matSmul] at hij ⊢
        linear_combination -t * hij
      have h := matExp_conj_ad3 N (repH n K) (matSmul (2 * t) (repF n K)) matZero (Nat.succ_pos n) hN
        h1
        (by rw [matAdd_zero, matSmul_mul, matMul_smul, matSmul_mul, matMul_smul, matSmul_smul, matSmul_smul]; congr 1; ring)
        (by rw [matMul_zero, matZero_mul])
      rw [h]
      funext i j
      simp only [sl2Act, g, evalRep, matAdd, matSmul, matZero, matSmul_mul, matOne_mul]
      ring
    · -- F
      have h := matExp_conj_ad3 N (repF n K) matZero matZero (Nat.succ_pos n) hN
        (by rw [matAdd_zero, matSmul_mul, matMul_smul])
        (by rw [matMul_zero, matZero_mul, matAdd_zero])
        (by rw [matMul_zero, matZero_mul])
      rw [h]
      funext i j
      simp only [sl2Act, g, evalRep, matAdd, matSmul, matZero, matSmul_mul, matOne_mul]
      ring

private lemma sl2_conj_diag {K : Type*} [Field K] [CharZero K] (n : Nat) (lam : K) (hlam : lam ≠ 0) :
    let g : SL2 K := ⟨lam, 0, 0, lam⁻¹, by field_simp [hlam]; ring⟩
    ∃ P Q : Mat (n + 1) K, matMul P Q = matOne ∧ matMul Q P = matOne ∧
      ∀ x : UExpr K, evalRep n (sl2Act g x) = matMul (matMul P (evalRep n x)) Q := by
  intro g
  -- Diagonal matrix with P_{i,i} = (lam⁻¹)^(2*i) = lam^(-2i), Q_{i,i} = lam^(2*i)
  let P : Mat (n + 1) K := fun i j => if i = j then (lam⁻¹) ^ (2 * i.val) else 0
  let Q : Mat (n + 1) K := fun i j => if i = j then lam ^ (2 * i.val) else 0
  have hPQ : matMul P Q = matOne := by
    funext i j
    simp only [matMul, P, Q, matOne]
    have h : ∀ k, (if i = k then (lam⁻¹) ^ (2 * i.val) else 0) *
        (if k = j then lam ^ (2 * k.val) else 0) =
        if i = k then (lam⁻¹) ^ (2 * i.val) * (if k = j then lam ^ (2 * k.val) else 0) else 0 := by
      intro k; split_ifs <;> ring
    rw [finSum_congr h, finSum_ite_eq']
    split_ifs with hij
    · rw [← mul_pow, inv_mul_cancel₀ hlam, one_pow]
    · ring
  have hQP : matMul Q P = matOne := by
    funext i j
    simp only [matMul, P, Q, matOne]
    have h : ∀ k, (if i = k then lam ^ (2 * i.val) else 0) *
        (if k = j then (lam⁻¹) ^ (2 * k.val) else 0) =
        if i = k then lam ^ (2 * i.val) * (if k = j then (lam⁻¹) ^ (2 * k.val) else 0) else 0 := by
      intro k; split_ifs <;> ring
    rw [finSum_congr h, finSum_ite_eq']
    split_ifs with hij
    · rw [← mul_pow, mul_inv_cancel₀ hlam, one_pow]
    · ring
  refine ⟨P, Q, hPQ, hQP, sl2_conj_of_gens n g P Q hPQ hQP ?_ ?_ ?_⟩
  · -- E: P_{i,i} * E_{i,j} * Q_{j,j} = lam^(-2i) * lam^(2j) * E_{i,j} = lam^2 * E_{i,j}
    simp only [sl2Act, g, evalRep, matSmul_mul, matOne_mul]
    funext i j
    simp only [matAdd, matSmul, matMul, P, Q, repE]
    have h1 : ∀ k, (finSum (fun l => (if i = l then (lam⁻¹) ^ (2 * i.val) else 0) *
        (if l.val + 1 = k.val then ((k.val * (n + 1 - k.val) : Nat) : K) else 0))) *
        (if k = j then lam ^ (2 * k.val) else 0) =
        if k = j then (finSum (fun l => (if i = l then (lam⁻¹) ^ (2 * i.val) else 0) *
          (if l.val + 1 = k.val then ((k.val * (n + 1 - k.val) : Nat) : K) else 0))) *
          lam ^ (2 * k.val) else 0 := by
      intro k; split_ifs <;> ring
    rw [finSum_congr h1, finSum_ite_eq]
    have h2 : ∀ l, (if i = l then (lam⁻¹) ^ (2 * i.val) else 0) *
        (if l.val + 1 = j.val then ((j.val * (n + 1 - j.val) : Nat) : K) else 0) =
        if i = l then (lam⁻¹) ^ (2 * i.val) *
          (if l.val + 1 = j.val then ((j.val * (n + 1 - j.val) : Nat) : K) else 0) else 0 := by
      intro l; split_ifs <;> ring
    rw [finSum_congr h2, finSum_ite_eq']
    split_ifs with h
    · have hj : 2 * j.val = 2 * i.val + 2 := by omega
      rw [hj, pow_add]
      have hcancel : (lam⁻¹) ^ (2 * i.val) * lam ^ (2 * i.val) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hlam, one_pow]
      linear_combination (lam ^ 2 * ((j.val * (n + 1 - j.val) : Nat) : K)) * hcancel
    · ring
  · -- H
    simp only [sl2Act, g, evalRep, matSmul_mul, matOne_mul]
    funext i j
    simp only [matAdd, matSmul, matMul, P, Q, repH]
    have h1 : ∀ k, (finSum (fun l => (if i = l then (lam⁻¹) ^ (2 * i.val) else 0) *
        (if l = k then (n : K) - 2 * (l.val : K) else 0))) *
        (if k = j then lam ^ (2 * k.val) else 0) =
        if k = j then (finSum (fun l => (if i = l then (lam⁻¹) ^ (2 * i.val) else 0) *
          (if l = k then (n : K) - 2 * (l.val : K) else 0))) *
          lam ^ (2 * k.val) else 0 := by
      intro k; split_ifs <;> ring
    rw [finSum_congr h1, finSum_ite_eq]
    have h2 : ∀ l, (if i = l then (lam⁻¹) ^ (2 * i.val) else 0) *
        (if l = j then (n : K) - 2 * (l.val : K) else 0) =
        if i = l then (lam⁻¹) ^ (2 * i.val) *
          (if l = j then (n : K) - 2 * (l.val : K) else 0) else 0 := by
      intro l; split_ifs <;> ring
    rw [finSum_congr h2, finSum_ite_eq']
    split_ifs with hij
    · subst hij
      have hcancel : (lam⁻¹) ^ (2 * i.val) * lam ^ (2 * i.val) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hlam, one_pow]
      have hcancel2 : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam
      linear_combination ((n : K) - 2 * (i.val : K)) * hcancel - ((n : K) - 2 * (i.val : K)) * hcancel2
    · ring
  · -- F: P_{i,i} * F_{i,j} * Q_{j,j} = lam^(-2i) * lam^(2j) * F_{i,j} = lam^(-2) * F_{i,j}
    simp only [sl2Act, g, evalRep, matSmul_mul, matOne_mul]
    funext i j
    simp only [matAdd, matSmul, matMul, P, Q, repF]
    have h1 : ∀ k, (finSum (fun l => (if i = l then (lam⁻¹) ^ (2 * i.val) else 0) *
        (if l.val = k.val + 1 then (1 : K) else 0))) *
        (if k = j then lam ^ (2 * k.val) else 0) =
        if k = j then (finSum (fun l => (if i = l then (lam⁻¹) ^ (2 * i.val) else 0) *
          (if l.val = k.val + 1 then (1 : K) else 0))) *
          lam ^ (2 * k.val) else 0 := by
      intro k; split_ifs <;> ring
    rw [finSum_congr h1, finSum_ite_eq]
    have h2 : ∀ l, (if i = l then (lam⁻¹) ^ (2 * i.val) else 0) *
        (if l.val = j.val + 1 then (1 : K) else 0) =
        if i = l then (lam⁻¹) ^ (2 * i.val) *
          (if l.val = j.val + 1 then (1 : K) else 0) else 0 := by
      intro l; split_ifs <;> ring
    rw [finSum_congr h2, finSum_ite_eq']
    split_ifs with h
    · have hi : 2 * i.val = 2 * j.val + 2 := by omega
      rw [hi, pow_add]
      have hcancel : (lam⁻¹) ^ (2 * j.val) * lam ^ (2 * j.val) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hlam, one_pow]
      linear_combination ((lam⁻¹) ^ 2) * hcancel
    · ring

private lemma sl2_conj_mul {K : Type*} [Field K] [CharZero K] (n : Nat) (g₁ g₂ : SL2 K)
    (h1 : ∃ P Q : Mat (n + 1) K, matMul P Q = matOne ∧ matMul Q P = matOne ∧
      ∀ x : UExpr K, evalRep n (sl2Act g₁ x) = matMul (matMul P (evalRep n x)) Q)
    (h2 : ∃ P Q : Mat (n + 1) K, matMul P Q = matOne ∧ matMul Q P = matOne ∧
      ∀ x : UExpr K, evalRep n (sl2Act g₂ x) = matMul (matMul P (evalRep n x)) Q) :
    ∃ P Q : Mat (n + 1) K, matMul P Q = matOne ∧ matMul Q P = matOne ∧
      ∀ x : UExpr K, evalRep n (sl2Act (sl2Mul g₁ g₂) x) = matMul (matMul P (evalRep n x)) Q := by
  obtain ⟨P₁, Q₁, hPQ₁, hQP₁, hact₁⟩ := h1
  obtain ⟨P₂, Q₂, hPQ₂, hQP₂, hact₂⟩ := h2
  refine ⟨matMul P₁ P₂, matMul Q₂ Q₁, ?_, ?_, ?_⟩
  · rw [matMul_assoc, ← matMul_assoc P₂ Q₂ Q₁, hPQ₂, matOne_mul, hPQ₁]
  · rw [matMul_assoc, ← matMul_assoc Q₁ P₁ P₂, hQP₁, matOne_mul, hQP₂]
  · intro x
    rw [evalRep_sl2Act_mul, hact₁, hact₂]
    simp only [matMul_assoc]

private lemma sl2_conj_rep {K : Type*} [Field K] [CharZero K] (n : Nat) (g : SL2 K) :
    ∃ P Q : Mat (n + 1) K, matMul P Q = matOne ∧ matMul Q P = matOne ∧
      ∀ x : UExpr K, evalRep n (sl2Act g x) = matMul (matMul P (evalRep n x)) Q := by
  by_cases ha : g.a = 0
  · have hb : g.b ≠ 0 := by
      intro hb0
      have hdet := g.det_eq
      rw [ha, hb0] at hdet
      norm_num at hdet
    -- w = u_+(1)*u_-(-1)*u_+(1) = [[0,1],[-1,0]]
    -- w * diag(b⁻¹, b) * u_+(b⁻¹ * d) = [[0, b],[-b⁻¹, -d]] -> use u_+(-b⁻¹ * d)??
    -- Check: [[0, b],[-b⁻¹, 0]] * [[1, t],[0, 1]] = [[0, b],[-b⁻¹, -b⁻¹ * t]]. To get d, need t = -b * d!
    let w1 : SL2 K := ⟨1, 1, 0, 1, by ring⟩
    let w2 : SL2 K := ⟨1, 0, -1, 1, by ring⟩
    let g2 : SL2 K := ⟨g.b⁻¹, 0, 0, (g.b⁻¹)⁻¹, by field_simp [hb]; ring⟩
    let g3 : SL2 K := ⟨1, -(g.b * g.d), 0, 1, by ring⟩
    have hEq : g = sl2Mul (sl2Mul (sl2Mul (sl2Mul w1 w2) w1) g2) g3 := by
      cases g with | mk a b c d hdet =>
        simp only [sl2Mul, w1, w2, g2, g3] at ha hb hdet ⊢
        congr 1
        · rw [ha]; ring
        · rw [inv_inv]; ring
        · field_simp [hb]; rw [ha] at hdet; linear_combination -hdet
        · rw [inv_inv]; field_simp [hb]; ring
    rw [hEq]
    exact sl2_conj_mul n _ g3
      (sl2_conj_mul n _ g2
        (sl2_conj_mul n _ w1
          (sl2_conj_mul n w1 w2 (sl2_conj_uPlus n 1) (sl2_conj_uMinus n (-1)))
          (sl2_conj_uPlus n 1))
        (sl2_conj_diag n g.b⁻¹ (inv_ne_zero hb)))
      (sl2_conj_uPlus n (-(g.b * g.d)))
  · let g1 : SL2 K := ⟨1, 0, g.c * g.a⁻¹, 1, by ring⟩
    let g2 : SL2 K := ⟨g.a, 0, 0, g.a⁻¹, by field_simp [ha]; ring⟩
    let g3 : SL2 K := ⟨1, g.b * g.a⁻¹, 0, 1, by ring⟩
    have hEq : g = sl2Mul (sl2Mul g1 g2) g3 := by
      cases g with | mk a b c d hdet =>
        simp only [sl2Mul, g1, g2, g3] at ha hdet ⊢
        congr 1
        · ring
        · field_simp [ha]; ring
        · field_simp [ha]; ring
        · field_simp [ha]; linear_combination hdet
    rw [hEq]
    exact sl2_conj_mul n (sl2Mul g1 g2) g3
      (sl2_conj_mul n g1 g2 (sl2_conj_uMinus n (g.c * g.a⁻¹)) (sl2_conj_diag n g.a ha))
      (sl2_conj_uPlus n (g.b * g.a⁻¹))
private lemma u3Counterexample_isNilpotent {K : Type*} [Field K] [CharZero K] :
    IsNilpotent (u3Counterexample (K := K)) := by
  intro n
  let E := repE n K
  let H := repH n K
  let F := repF n K
  let N := matMul F F
  have hN : matPow N (n + 1) = matZero := by
    have hF1 := repF_shiftLower n K
    have hN2 : ShiftLower 2 N := shiftLower_mul hF1 hF1
    have hN1 : ShiftLower 1 N := fun i j hij => hN2 i j (by omega)
    exact shiftLower_nilpotent hN1
  have hNneg : matPow (matNeg N) (n + 1) = matZero := by
    rw [matNeg_eq_smul, matPow_smul, hN, matSmul_zero]
  let X₁ := matAdd (matSmul (-2) (matMul F H)) (matSmul 2 F)
  let X₂ := matSmul (-8) (matMul F (matMul F F))
  have h1 : matMul N E = matAdd (matMul E N) X₁ := by
    have hEF := rep_comm_EF n K
    have hHF := rep_comm_HF n K
    -- F^2 E = F (E F - H) = (E F - H) F - F H = E F^2 - H F - F H = E F^2 - (F H - 2F) - F H = E F^2 - 2 F H + 2 F
    have hFE : matMul F E = matAdd (matMul E F) (matNeg H) := by
      funext i j; have hij := congrFun (congrFun hEF i) j
      simp only [matAdd, matNeg] at hij ⊢; linear_combination -hij
    calc matMul N E
        = matMul F (matMul F E) := matMul_assoc F F E
      _ = matMul F (matAdd (matMul E F) (matNeg H)) := by rw [hFE]
      _ = matAdd (matMul (matMul F E) F) (matMul F (matNeg H)) := by
            rw [matMul_add, ← matMul_assoc F E F]
      _ = matAdd (matMul (matAdd (matMul E F) (matNeg H)) F) (matMul F (matNeg H)) := by rw [hFE]
      _ = matAdd (matAdd (matMul E N) (matMul (matNeg H) F)) (matMul F (matNeg H)) := by
            rw [matAdd_mul, matMul_assoc E F F]
      _ = matAdd (matMul E N) X₁ := by
            funext i j
            have hij := congrFun (congrFun hHF i) j
            simp only [X₁, matAdd, matNeg_eq_smul, matSmul_mul, matMul_smul, matSmul] at hij ⊢
            linear_combination -hij
  have h2 : matMul N X₁ = matAdd (matMul X₁ N) X₂ := by
    have hHF := rep_comm_HF n K
    -- [F^2, -2FH + 2F] = -2 F^2 F H + 2 F H F^2
    -- H F^2 = (F H - 2F) F = F (H F) - 2 F^2 = F (F H - 2F) - 2 F^2 = F^2 H - 4 F^2
    have hHF2 : matMul H N = matAdd (matMul N H) (matSmul (-4) N) := by
      calc matMul H N
          = matMul (matMul H F) F := (matMul_assoc H F F).symm
        _ = matMul (matAdd (matMul F H) (matSmul (-2) F)) F := by rw [hHF]
        _ = matAdd (matMul F (matMul H F)) (matSmul (-2) N) := by
              rw [matAdd_mul, matMul_assoc F H F, matSmul_mul]
        _ = matAdd (matMul F (matAdd (matMul F H) (matSmul (-2) F))) (matSmul (-2) N) := by rw [hHF]
        _ = matAdd (matAdd (matMul N H) (matSmul (-2) N)) (matSmul (-2) N) := by
              rw [matMul_add, ← matMul_assoc F F H, matMul_smul]
        _ = matAdd (matMul N H) (matSmul (-4) N) := by
              funext i j; simp only [matAdd, matSmul]; ring
    have hFHF2 : matMul (matMul F H) N = matAdd (matMul F (matMul N H)) (matSmul (-4) (matMul F N)) := by
      rw [matMul_assoc F H N, hHF2, matMul_add, matMul_smul]
    have hNFH : matMul N (matMul F H) = matMul F (matMul N H) := by
      simp only [N, matMul_assoc]
    have hNF : matMul N F = matMul F N := by
      simp only [N, matMul_assoc]
    calc matMul N X₁
        = matAdd (matSmul (-2) (matMul N (matMul F H))) (matSmul 2 (matMul N F)) := by
            simp only [X₁, matMul_add, matMul_smul]
      _ = matAdd (matSmul (-2) (matMul F (matMul N H))) (matSmul 2 (matMul F N)) := by
            rw [hNFH, hNF]
      _ = matAdd (matMul X₁ N) X₂ := by
            simp only [X₁, X₂, matAdd_mul, matSmul_mul, hFHF2]
            funext i j
            simp only [N, matAdd, matSmul]
            ring
  have h3 : matMul N X₂ = matMul X₂ N := by
    simp only [X₂, matMul_smul, matSmul_mul, N, matMul_assoc]
  have hconj := matExp_conj_ad3 N E X₁ X₂ (Nat.succ_pos n) hN h1 h2 h3
  have heval : evalRep n (u3Counterexample (K := K)) =
      matMul (matMul (matExp (n + 1) N) E) (matExp (n + 1) (matNeg N)) := by
    rw [hconj]
    have h2ne : (2 : K) ≠ 0 := by norm_num
    funext i j
    simp only [u3Counterexample, evalRep, X₁, X₂, E, H, F, matAdd, matSmul, matSmul_mul, matOne_mul]
    field_simp [h2ne]; ring
  refine ⟨n + 1, ?_⟩
  rw [heval, matPow_conj _ _ _ (matExp_mul_neg (Nat.succ_pos n) hN)
    (by have hnn : matNeg (matNeg N) = N := by funext i j; simp [matNeg]
        simpa [hnn] using matExp_mul_neg (Nat.succ_pos n) hNneg)]
  rw [repE_nilpotent, matMul_zero, matZero_mul]

/-! ## Section 3: PBW Normal Form, Unstable -> Nilpotent, and SL2 Compatibility -/

private lemma pow_zero_imp {K : Type*} [Field K] {x : K} : ∀ {n : Nat}, x ^ n = 0 → x = 0
  | 0, h => by simp at h
  | k + 1, h => by
      rw [pow_succ] at h
      rcases mul_eq_zero.mp h with hk | hx
      · exact pow_zero_imp hk
      · exact hx

private def pbwEquiv {K : Type*} [CommRing K] (l₁ l₂ : List (K × Nat × Nat × Nat)) : Prop :=
  ∀ i m j : Nat, coeffOfPBW l₁ i m j = coeffOfPBW l₂ i m j

private lemma pbwEquiv_refl {K : Type*} [CommRing K] (l : List (K × Nat × Nat × Nat)) :
    pbwEquiv l l := fun _ _ _ => rfl

private lemma pbwEquiv_symm {K : Type*} [CommRing K] {l₁ l₂ : List (K × Nat × Nat × Nat)}
    (h : pbwEquiv l₁ l₂) : pbwEquiv l₂ l₁ := fun i m j => (h i m j).symm

private lemma pbwEquiv_trans {K : Type*} [CommRing K] {l₁ l₂ l₃ : List (K × Nat × Nat × Nat)}
    (h₁ : pbwEquiv l₁ l₂) (h₂ : pbwEquiv l₂ l₃) : pbwEquiv l₁ l₃ :=
  fun i m j => (h₁ i m j).trans (h₂ i m j)

private lemma coeffOfPBW_nil {K : Type*} [CommRing K] (i m j : Nat) :
    coeffOfPBW ([] : List (K × Nat × Nat × Nat)) i m j = 0 := rfl

private lemma coeffOfPBW_cons {K : Type*} [CommRing K] (c : K) (i' m' j' i m j : Nat)
    (l : List (K × Nat × Nat × Nat)) :
    coeffOfPBW ((c, i', m', j') :: l) i m j =
    (if i' = i ∧ m' = m ∧ j' = j then c else 0) + coeffOfPBW l i m j := by
  simp only [coeffOfPBW, List.foldr]
  split_ifs <;> ring

private lemma coeffOfPBW_append {K : Type*} [CommRing K] (l₁ l₂ : List (K × Nat × Nat × Nat))
    (i m j : Nat) :
    coeffOfPBW (l₁ ++ l₂) i m j = coeffOfPBW l₁ i m j + coeffOfPBW l₂ i m j := by
  induction l₁ with
  | nil => simp [coeffOfPBW_nil]
  | cons hd tl ih =>
      rcases hd with ⟨c, i', m', j'⟩
      simp only [List.cons_append, coeffOfPBW_cons, ih]
      ring

private lemma coeffOfPBW_scale {K : Type*} [CommRing K] (s : K) (l : List (K × Nat × Nat × Nat))
    (i m j : Nat) :
    coeffOfPBW (scalePBW s l) i m j = s * coeffOfPBW l i m j := by
  induction l with
  | nil => simp [scalePBW, coeffOfPBW_nil]
  | cons hd tl ih =>
      rcases hd with ⟨c, i', m', j'⟩
      have hcons : scalePBW s ((c, i', m', j') :: tl) = (s * c, i', m', j') :: scalePBW s tl := rfl
      rw [hcons, coeffOfPBW_cons, coeffOfPBW_cons, ih]
      split_ifs <;> ring

private lemma coeffOfPBW_filter_ne {K : Type*} [CommRing K] (i₀ m₀ j₀ : Nat)
    (l : List (K × Nat × Nat × Nat)) (i m j : Nat) :
    coeffOfPBW (l.filter (fun t => decide (¬ (t.2.1 = i₀ ∧ t.2.2.1 = m₀ ∧ t.2.2.2 = j₀)))) i m j =
    if i = i₀ ∧ m = m₀ ∧ j = j₀ then 0 else coeffOfPBW l i m j := by
  induction l with
  | nil => simp [coeffOfPBW_nil]
  | cons hd tl ih =>
      rcases hd with ⟨cx, ix, mx, jx⟩
      by_cases h0 : ix = i₀ ∧ mx = m₀ ∧ jx = j₀
      · rw [List.filter_cons, if_neg (by simp [h0]), ih, coeffOfPBW_cons]
        by_cases h1 : i = i₀ ∧ m = m₀ ∧ j = j₀
        · simp only [if_pos h1]
        · have h2 : ¬ (ix = i ∧ mx = m ∧ jx = j) := by
            rintro ⟨rfl, rfl, rfl⟩; exact h1 h0
          simp only [if_neg h1, if_neg h2, zero_add]
      · have ht : decide (¬ (ix = i₀ ∧ mx = m₀ ∧ jx = j₀)) = true := by simp [h0]
        rw [List.filter_cons, if_pos ht, coeffOfPBW_cons, coeffOfPBW_cons, ih]
        by_cases h1 : i = i₀ ∧ m = m₀ ∧ j = j₀
        · have h2 : ¬ (ix = i ∧ mx = m ∧ jx = j) := by
            rintro ⟨rfl, rfl, rfl⟩; exact h0 h1
          simp only [if_pos h1, if_neg h2, zero_add]
        · simp only [if_neg h1]

private lemma pbwLinear_congr {K : Type*} [CommRing K] {M : Type*}
    (zeroM : M) (addM : M → M → M) (smulM : K → M → M)
    (hadd_comm : ∀ a b, addM a b = addM b a)
    (hadd_assoc : ∀ a b c, addM (addM a b) c = addM a (addM b c))
    (hzero_add : ∀ a, addM zeroM a = a)
    (hsmul_add : ∀ a b x, smulM (a + b) x = addM (smulM a x) (smulM b x))
    (hzero_smul : ∀ x, smulM 0 x = zeroM)
    (F : Nat → Nat → Nat → M) :
    ∀ {l₁ l₂ : List (K × Nat × Nat × Nat)},
      pbwEquiv l₁ l₂ →
      l₁.foldr (fun (c, i, m, j) acc => addM (smulM c (F i m j)) acc) zeroM =
      l₂.foldr (fun (c, i, m, j) acc => addM (smulM c (F i m j)) acc) zeroM := by
  have hsplit : ∀ (i₀ m₀ j₀ : Nat) (l : List (K × Nat × Nat × Nat)),
      l.foldr (fun (c, i, m, j) acc => addM (smulM c (F i m j)) acc) zeroM =
      addM (smulM (coeffOfPBW l i₀ m₀ j₀) (F i₀ m₀ j₀))
        ((l.filter (fun t => decide (¬ (t.2.1 = i₀ ∧ t.2.2.1 = m₀ ∧ t.2.2.2 = j₀)))).foldr
          (fun (c, i, m, j) acc => addM (smulM c (F i m j)) acc) zeroM) := by
    intro i₀ m₀ j₀ l
    induction l with
    | nil => simp [coeffOfPBW_nil, hzero_smul, hzero_add]
    | cons hd tl ih =>
        rcases hd with ⟨c, i, m, j⟩
        by_cases heq : i = i₀ ∧ m = m₀ ∧ j = j₀
        · rcases heq with ⟨rfl, rfl, rfl⟩
          rw [List.filter_cons, if_neg (by simp)]
          simp only [List.foldr, coeffOfPBW_cons, and_self, ↓reduceIte]
          rw [ih, hsmul_add, hadd_assoc]
        · have ht : decide (¬ (i = i₀ ∧ m = m₀ ∧ j = j₀)) = true := by simp [heq]
          rw [List.filter_cons, if_pos ht]
          simp only [List.foldr, coeffOfPBW_cons, heq, ↓reduceIte, zero_add]
          rw [ih, ← hadd_assoc, hadd_comm (smulM c (F i m j)), hadd_assoc]
  suffices hgen : ∀ (N : Nat) (l₁ l₂ : List (K × Nat × Nat × Nat)),
      l₁.length + l₂.length ≤ N → pbwEquiv l₁ l₂ →
      l₁.foldr (fun (c, i, m, j) acc => addM (smulM c (F i m j)) acc) zeroM =
      l₂.foldr (fun (c, i, m, j) acc => addM (smulM c (F i m j)) acc) zeroM by
    intro l₁ l₂ h; exact hgen (l₁.length + l₂.length) l₁ l₂ (le_refl _) h
  intro N
  induction N with
  | zero =>
      intro l₁ l₂ hlen _
      cases l₁ with
      | nil =>
          cases l₂ with
          | nil => rfl
          | cons _ _ => simp at hlen
      | cons _ _ => simp at hlen
  | succ N ih =>
      intro l₁ l₂ hlen heq
      cases l₁ with
      | nil =>
          cases l₂ with
          | nil => rfl
          | cons hd tl =>
              rcases hd with ⟨c, i₀, m₀, j₀⟩
              let p : K × Nat × Nat × Nat → Bool :=
                fun t => decide (¬ (t.2.1 = i₀ ∧ t.2.2.1 = m₀ ∧ t.2.2.2 = j₀))
              let l₂' := ((c, i₀, m₀, j₀) :: tl).filter p
              have hp0 : p (c, i₀, m₀, j₀) = false := by simp [p]
              have hlt : l₂'.length < ((c, i₀, m₀, j₀) :: tl).length := by
                have hfl : l₂' = tl.filter p := by simp [l₂', hp0]
                have hle := List.length_filter_le p tl
                rw [hfl, List.length_cons]; omega
              have heq' : pbwEquiv [] l₂' := by
                intro i m j
                rw [coeffOfPBW_filter_ne]
                split_ifs
                · rfl
                · exact heq i m j
              rw [hsplit i₀ m₀ j₀ ((c, i₀, m₀, j₀) :: tl), ← heq i₀ m₀ j₀,
                coeffOfPBW_nil, hzero_smul, hzero_add]
              exact ih [] l₂' (by simp only [List.length_nil] at hlen ⊢; omega) heq'
      | cons hd tl =>
          rcases hd with ⟨c, i₀, m₀, j₀⟩
          let p : K × Nat × Nat × Nat → Bool :=
            fun t => decide (¬ (t.2.1 = i₀ ∧ t.2.2.1 = m₀ ∧ t.2.2.2 = j₀))
          let l₁' := ((c, i₀, m₀, j₀) :: tl).filter p
          let l₂' := l₂.filter p
          have hp0 : p (c, i₀, m₀, j₀) = false := by simp [p]
          have hlt₁ : l₁'.length < ((c, i₀, m₀, j₀) :: tl).length := by
            have hfl : l₁' = tl.filter p := by simp [l₁', hp0]
            have hle := List.length_filter_le p tl
            rw [hfl, List.length_cons]; omega
          have hle₂ : l₂'.length ≤ l₂.length := List.length_filter_le p l₂
          have heq' : pbwEquiv l₁' l₂' := by
            intro i m j
            rw [coeffOfPBW_filter_ne, coeffOfPBW_filter_ne]
            split_ifs
            · rfl
            · exact heq i m j
          rw [hsplit i₀ m₀ j₀ ((c, i₀, m₀, j₀) :: tl), hsplit i₀ m₀ j₀ l₂, heq i₀ m₀ j₀]
          congr 1
          exact ih l₁' l₂' (by omega) heq'

private def evalPBW {K : Type*} [CommRing K] (n : Nat) (l : List (K × Nat × Nat × Nat)) :
    Mat (n + 1) K :=
  l.foldr (fun (c, i, m, j) acc =>
    matAdd (matSmul c (matMul (matPow (repE n K) i)
      (matMul (matPow (repH n K) m) (matPow (repF n K) j)))) acc) matZero

private lemma evalPBW_nil {K : Type*} [CommRing K] (n : Nat) :
    evalPBW (K := K) n [] = matZero := rfl

private lemma evalPBW_cons {K : Type*} [CommRing K] (n : Nat) (c : K) (i m j : Nat)
    (tl : List (K × Nat × Nat × Nat)) :
    evalPBW n ((c, i, m, j) :: tl) =
    matAdd (matSmul c (matMul (matPow (repE n K) i)
      (matMul (matPow (repH n K) m) (matPow (repF n K) j)))) (evalPBW n tl) := rfl

private lemma evalPBW_congr {K : Type*} [CommRing K] (n : Nat)
    {l₁ l₂ : List (K × Nat × Nat × Nat)} (h : pbwEquiv l₁ l₂) :
    evalPBW n l₁ = evalPBW n l₂ :=
  pbwLinear_congr matZero matAdd matSmul matAdd_comm matAdd_assoc matZero_add
    matAdd_smul matZero_smul
    (fun i m j => matMul (matPow (repE n K) i) (matMul (matPow (repH n K) m) (matPow (repF n K) j)))
    h

private lemma evalPBW_append {K : Type*} [CommRing K] (n : Nat)
    (l₁ l₂ : List (K × Nat × Nat × Nat)) :
    evalPBW n (l₁ ++ l₂) = matAdd (evalPBW n l₁) (evalPBW n l₂) := by
  induction l₁ with
  | nil => simp [evalPBW_nil, matZero_add]
  | cons hd tl ih =>
      rcases hd with ⟨c, i, m, j⟩
      rw [List.cons_append, evalPBW_cons, evalPBW_cons, ih, matAdd_assoc]

private lemma evalPBW_scale {K : Type*} [CommRing K] (n : Nat) (s : K)
    (l : List (K × Nat × Nat × Nat)) :
    evalPBW n (scalePBW s l) = matSmul s (evalPBW n l) := by
  induction l with
  | nil => simp [scalePBW, evalPBW_nil, matSmul_zero]
  | cons hd tl ih =>
      rcases hd with ⟨c, i, m, j⟩
      have hcons : scalePBW s ((c, i, m, j) :: tl) = (s * c, i, m, j) :: scalePBW s tl := rfl
      rw [hcons, evalPBW_cons, evalPBW_cons, ih, matSmul_add, matSmul_smul]

private lemma evalPBW_mulByE {K : Type*} [CommRing K] (n : Nat)
    (l : List (K × Nat × Nat × Nat)) :
    evalPBW n (mulPBWByE l) = matMul (repE n K) (evalPBW n l) := by
  induction l with
  | nil => simp [mulPBWByE, evalPBW_nil, matMul_zero]
  | cons hd tl ih =>
      rcases hd with ⟨c, i, m, j⟩
      have hcons : mulPBWByE ((c, i, m, j) :: tl) = (c, i + 1, m, j) :: mulPBWByE tl := rfl
      rw [hcons, evalPBW_cons, evalPBW_cons, ih, matMul_add, matMul_smul,
        matPow_succ_left (repE n K) i, matMul_assoc]

private lemma repH_mul_repE_pow (n : Nat) (K : Type*) [CommRing K] :
    ∀ i : Nat, matMul (repH n K) (matPow (repE n K) i) =
      matAdd (matMul (matPow (repE n K) i) (repH n K))
        (matSmul (2 * (i : K)) (matPow (repE n K) i))
  | 0 => by simp [matPow, matMul_one, matOne_mul, matZero_smul, matAdd_zero]
  | i + 1 => by
      rw [matPow_succ_left, ← matMul_assoc, rep_comm_HE, matAdd_mul, matSmul_mul,
        matMul_assoc (repE n K) (repH n K), repH_mul_repE_pow n K i,
        matMul_add, matMul_smul, ← matMul_assoc (repE n K) (matPow (repE n K) i),
        ← matPow_succ_left]
      funext r c
      simp only [matAdd, matSmul]
      push_cast; ring

private lemma evalPBW_mulByH {K : Type*} [CommRing K] (n : Nat)
    (l : List (K × Nat × Nat × Nat)) :
    evalPBW n (mulPBWByH l) = matMul (repH n K) (evalPBW n l) := by
  induction l with
  | nil => simp [mulPBWByH, evalPBW_nil, matMul_zero]
  | cons hd tl ih =>
      rcases hd with ⟨c, i, m, j⟩
      have hcons : mulPBWByH ((c, i, m, j) :: tl) =
          [(c, i, m + 1, j), (2 * (i : K) * c, i, m, j)] ++ mulPBWByH tl := rfl
      rw [hcons, evalPBW_append, ih, evalPBW_cons, evalPBW_cons, evalPBW_cons, evalPBW_nil,
        matAdd_zero, matMul_add, matMul_smul,
        ← matMul_assoc (repH n K) (matPow (repE n K) i), repH_mul_repE_pow,
        matAdd_mul, matSmul_mul, matMul_assoc (matPow (repE n K) i) (repH n K),
        ← matMul_assoc (repH n K) (matPow (repH n K) m), ← matPow_succ_left,
        matSmul_add, matSmul_smul]
      congr 1; congr 1; congr 1; ring

private lemma repF_mul_repH_pow (n : Nat) (K : Type*) [CommRing K] (c : K) (i j : Nat) :
    ∀ m : Nat,
      evalPBW n (mulPBWFh c i m j) =
      matSmul c (matMul (matPow (repE n K) i)
        (matMul (repF n K) (matMul (matPow (repH n K) m) (matPow (repF n K) j))))
  | 0 => by
      simp only [mulPBWFh, evalPBW_cons, evalPBW_nil, matAdd_zero]
      rw [matPow_succ_left]; simp only [matPow, matOne_mul]
  | m + 1 => by
      have hFH : matMul (repF n K) (repH n K) =
          matAdd (matMul (repH n K) (repF n K)) (matSmul 2 (repF n K)) := by
        have h := rep_comm_HF n K
        funext r s; have hrs := congrFun (congrFun h r) s
        simp only [matAdd, matSmul] at hrs ⊢; linear_combination -hrs
      have hstep : ∀ (u : List (K × Nat × Nat × Nat)),
          (∀ t ∈ u, t.2.1 = i) →
          evalPBW n (u.flatMap (fun (c', i', m', j') => [(c', i', m' + 1, j'), (2 * c', i', m', j')])) =
          matAdd (matMul (repH n K) (evalPBW n u))
            (matSmul (2 - 2 * (i : K)) (evalPBW n u)) := by
        intro u hu
        induction u with
        | nil => simp [evalPBW_nil, matMul_zero, matSmul_zero, matAdd_zero]
        | cons hd tl ihu =>
            rcases hd with ⟨c', i', m', j'⟩
            have hi' : i' = i := hu _ (List.mem_cons_self ..)
            subst hi'
            have htl := ihu (fun t ht => hu t (List.mem_cons_of_mem _ ht))
            rw [List.flatMap_cons, evalPBW_append, htl, evalPBW_cons, evalPBW_cons, evalPBW_cons,
              evalPBW_nil, matAdd_zero, matMul_add, matSmul_add, matMul_smul,
              ← matMul_assoc (repH n K) (matPow (repE n K) i'), repH_mul_repE_pow,
              matAdd_mul, matSmul_mul, matMul_assoc (matPow (repE n K) i') (repH n K),
              ← matMul_assoc (repH n K) (matPow (repH n K) m'), ← matPow_succ_left,
              matSmul_add, matSmul_smul]
            funext r s; simp only [matAdd, matSmul]; ring
      have hmem : ∀ (k : Nat) (t : K × Nat × Nat × Nat), t ∈ mulPBWFh c i k j → t.2.1 = i := by
        intro k
        induction k with
        | zero => intro t ht; simp [mulPBWFh] at ht; rw [ht]
        | succ k ihk =>
            intro t ht
            simp only [mulPBWFh, List.mem_flatMap] at ht
            rcases ht with ⟨⟨c', i', m', j'⟩, h1, h2⟩
            have hi' := ihk _ h1
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
            rcases h2 with rfl | rfl <;> exact hi'
      simp only [mulPBWFh]
      rw [hstep (mulPBWFh c i m j) (hmem m), repF_mul_repH_pow n K c i j m]
      rw [matPow_succ_left (repH n K) m,
        ← matMul_assoc (repF n K) (matMul (repH n K) (matPow (repH n K) m)) (matPow (repF n K) j),
        ← matMul_assoc (repF n K) (repH n K) (matPow (repH n K) m), hFH,
        matAdd_mul, matSmul_mul, matAdd_mul, matSmul_mul, matMul_add, matMul_smul,
        matMul_smul, ← matMul_assoc (repH n K) (matPow (repE n K) i), repH_mul_repE_pow,
        matAdd_mul, matSmul_mul, matMul_assoc (matPow (repE n K) i) (repH n K),
        matSmul_add, matSmul_smul, matSmul_add, matSmul_smul]
      funext r s
      simp only [matAdd, matSmul, matMul_assoc]
      ring

private lemma repF_mul_repE_pow (n : Nat) (K : Type*) [CommRing K] :
    ∀ i : Nat,
      matMul (repF n K) (matPow (repE n K) (i + 1)) =
      matAdd (matMul (matPow (repE n K) (i + 1)) (repF n K))
        (matAdd (matSmul (-((i + 1 : Nat) : K)) (matMul (matPow (repE n K) i) (repH n K)))
          (matSmul (-(((i + 1) * i : Nat) : K)) (matPow (repE n K) i)))
  | 0 => by
      have hEF := rep_comm_EF n K
      funext r s; have hrs := congrFun (congrFun hEF r) s
      simp only [matPow, matOne_mul, matAdd, matSmul] at hrs ⊢
      push_cast; linear_combination -hrs
  | i + 1 => by
      have hFE : matMul (repF n K) (repE n K) =
          matAdd (matMul (repE n K) (repF n K)) (matSmul (-1) (repH n K)) := by
        have hEF := rep_comm_EF n K
        funext r s; have hrs := congrFun (congrFun hEF r) s
        simp only [matAdd, matSmul] at hrs ⊢; linear_combination -hrs
      have hpow : matPow (repE n K) (i + 2) = matMul (matPow (repE n K) (i + 1)) (repE n K) := rfl
      rw [hpow, ← matMul_assoc (repF n K) (matPow (repE n K) (i + 1)) (repE n K),
        repF_mul_repE_pow n K i, matAdd_mul, matAdd_mul, matSmul_mul, matSmul_mul,
        matMul_assoc (matPow (repE n K) (i + 1)) (repF n K) (repE n K), hFE,
        matMul_add, matMul_smul, ← matMul_assoc (matPow (repE n K) (i + 1)) (repE n K) (repF n K),
        matMul_assoc (matPow (repE n K) i) (repH n K) (repE n K), rep_comm_HE,
        matMul_add, matMul_smul, ← matMul_assoc (matPow (repE n K) i) (repE n K) (repH n K),
        matSmul_add, matSmul_smul]
      change matAdd (matAdd (matMul (matPow (repE n K) (i + 2)) (repF n K))
          (matSmul (-1) (matMul (matPow (repE n K) (i + 1)) (repH n K))))
        (matAdd (matAdd (matSmul (-((i + 1 : Nat) : K)) (matMul (matPow (repE n K) (i + 1)) (repH n K)))
            (matSmul (-((i + 1 : Nat) : K) * 2) (matPow (repE n K) (i + 1))))
          (matSmul (-(((i + 1) * i : Nat) : K)) (matPow (repE n K) (i + 1)))) =
        matAdd (matMul (matPow (repE n K) (i + 2)) (repF n K))
          (matAdd (matSmul (-((i + 2 : Nat) : K)) (matMul (matPow (repE n K) (i + 1)) (repH n K)))
            (matSmul (-(((i + 2) * (i + 1) : Nat) : K)) (matPow (repE n K) (i + 1))))
      funext r s
      simp only [matAdd, matSmul]
      push_cast; ring

private lemma evalPBW_mulByF {K : Type*} [CommRing K] (n : Nat)
    (l : List (K × Nat × Nat × Nat)) :
    evalPBW n (mulPBWByF l) = matMul (repF n K) (evalPBW n l) := by
  induction l with
  | nil => simp [mulPBWByF, evalPBW_nil, matMul_zero]
  | cons hd tl ih =>
      rcases hd with ⟨c, i, m, j⟩
      cases i with
      | zero =>
          have hcons : mulPBWByF ((c, 0, m, j) :: tl) = mulPBWFh c 0 m j ++ mulPBWByF tl := rfl
          rw [hcons, evalPBW_append, ih, repF_mul_repH_pow, evalPBW_cons, matMul_add, matMul_smul,
            matPow, matOne_mul, matOne_mul]
      | succ i' =>
          have hcons : mulPBWByF ((c, i' + 1, m, j) :: tl) =
              (mulPBWFh c (i' + 1) m j ++
                [(-((i' + 1 : Nat) : K) * c, i', m + 1, j),
                 (-(((i' + 1) * i' : Nat) : K) * c, i', m, j)]) ++ mulPBWByF tl := rfl
          rw [hcons, evalPBW_append, evalPBW_append, ih, repF_mul_repH_pow,
            evalPBW_cons, evalPBW_cons, evalPBW_cons, evalPBW_nil, matAdd_zero,
            matMul_add, matMul_smul,
            ← matMul_assoc (repF n K) (matPow (repE n K) (i' + 1)), repF_mul_repE_pow,
            matAdd_mul, matAdd_mul, matSmul_mul, matSmul_mul,
            matMul_assoc (matPow (repE n K) (i' + 1)) (repF n K),
            matMul_assoc (matPow (repE n K) i') (repH n K),
            ← matMul_assoc (repH n K) (matPow (repH n K) m), ← matPow_succ_left,
            matSmul_add, matSmul_add, matSmul_smul, matSmul_smul]
          funext r s; simp only [matAdd, matSmul]; ring

private lemma evalPBW_iter {K : Type*} [CommRing K] (n : Nat)
    (step : List (K × Nat × Nat × Nat) → List (K × Nat × Nat × Nat)) (A : Mat (n + 1) K)
    (hstep : ∀ l, evalPBW n (step l) = matMul A (evalPBW n l)) :
    ∀ (k : Nat) (l : List (K × Nat × Nat × Nat)),
      evalPBW n (iterPBW step k l) = matMul (matPow A k) (evalPBW n l)
  | 0, l => by simp [iterPBW, matPow, matOne_mul]
  | k + 1, l => by
      simp only [iterPBW, hstep, evalPBW_iter n step A hstep k l, ← matMul_assoc, ← matPow_succ_left]

private lemma evalPBW_mulPBW {K : Type*} [CommRing K] (n : Nat)
    (u v : List (K × Nat × Nat × Nat)) :
    evalPBW n (mulPBW u v) = matMul (evalPBW n u) (evalPBW n v) := by
  induction u with
  | nil => simp [mulPBW, evalPBW_nil, matZero_mul]
  | cons hd tl ih =>
      rcases hd with ⟨c, i, m, j⟩
      have hcons : mulPBW ((c, i, m, j) :: tl) v =
          scalePBW c (iterPBW mulPBWByE i (iterPBW mulPBWByH m (iterPBW mulPBWByF j v))) ++
          mulPBW tl v := rfl
      rw [hcons, evalPBW_append, ih, evalPBW_scale,
        evalPBW_iter n mulPBWByE (repE n K) (evalPBW_mulByE n),
        evalPBW_iter n mulPBWByH (repH n K) (evalPBW_mulByH n),
        evalPBW_iter n mulPBWByF (repF n K) (evalPBW_mulByF n),
        evalPBW_cons, matAdd_mul, matSmul_mul]
      simp only [matMul_assoc]

private lemma evalPBW_toPBW {K : Type*} [CommRing K] (n : Nat) (x : UExpr K) :
    evalPBW n (toPBW x) = evalRep n x := by
  induction x with
  | const c => simp [toPBW, evalPBW_cons, evalPBW_nil, evalRep, matPow, matOne_mul, matAdd_zero]
  | genE => simp [toPBW, evalPBW_cons, evalPBW_nil, evalRep, matPow, matOne_mul, matMul_one, matOne_smul, matAdd_zero]
  | genH => simp [toPBW, evalPBW_cons, evalPBW_nil, evalRep, matPow, matOne_mul, matMul_one, matOne_smul, matAdd_zero]
  | genF => simp [toPBW, evalPBW_cons, evalPBW_nil, evalRep, matPow, matOne_mul, matOne_smul, matAdd_zero]
  | add x y ihx ihy => simp [toPBW, evalRep, evalPBW_append, ihx, ihy]
  | neg x ih => simp [toPBW, evalRep, evalPBW_scale, ih, matNeg_eq_smul]
  | mul x y ihx ihy => simp [toPBW, evalRep, evalPBW_mulPBW, ihx, ihy]

private lemma pbwMono_shiftLower {K : Type*} [CommRing K] (n i m j : Nat) (hji : j > i) :
    ShiftLower 1 (matMul (matPow (repE n K) i)
      (matMul (matPow (repH n K) m) (matPow (repF n K) j))) := by
  have hE : ∀ k (r c : Fin (n + 1)), r.val + k ≠ c.val → matPow (repE n K) k r c = 0 := by
    intro k
    induction k with
    | zero =>
        intro r c hrc; simp only [matPow, matOne]
        have hne : r ≠ c := by intro h; subst h; omega
        simp [hne]
    | succ k ih =>
        intro r c hrc
        rw [matPow, matMul]
        apply finSum_eq_zero; intro t
        by_cases h1 : t.val + 1 = c.val
        · rw [ih r t (by omega), zero_mul]
        · simp [repE, h1]
  have hH : ∀ k (r c : Fin (n + 1)), r ≠ c → matPow (repH n K) k r c = 0 := by
    intro k
    induction k with
    | zero => intro r c hrc; simp [matPow, matOne, hrc]
    | succ k ih =>
        intro r c hrc
        rw [matPow, matMul]
        apply finSum_eq_zero; intro t
        by_cases htc : t = c
        · subst htc; rw [ih r t hrc, zero_mul]
        · simp [repH, htc]
  have hF : ∀ k (r c : Fin (n + 1)), r.val ≠ c.val + k → matPow (repF n K) k r c = 0 := by
    intro k
    induction k with
    | zero =>
        intro r c hrc; simp only [matPow, matOne]
        have hne : r ≠ c := by intro h; subst h; omega
        simp [hne]
    | succ k ih =>
        intro r c hrc
        rw [matPow, matMul]
        apply finSum_eq_zero; intro t
        by_cases h1 : t.val = c.val + 1
        · rw [ih r t (by omega), zero_mul]
        · simp [repF, h1]
  intro r c hrc
  simp only [matMul]
  apply finSum_eq_zero; intro t₁
  by_cases h1 : r.val + i = t₁.val
  · rw [finSum_eq_zero]
    · ring
    · intro t₂
      by_cases h2 : t₁ = t₂
      · subst h2
        rw [hF j t₁ c (by omega), mul_zero]
      · rw [hH m t₁ t₂ h2, zero_mul]
  · rw [hE i r t₁ h1, zero_mul]

private lemma unstable_imp_nilpotent {K : Type*} [Field K] [CharZero K] (x : UExpr K) :
    IsUnstable x → IsNilpotent x := by
  rintro ⟨g, hneg⟩ n
  let l := toPBW (sl2Act g x)
  let l' := l.filter (fun (_, i, _, j) => decide (j > i))
  have heq : pbwEquiv l l' := by
    intro i m j
    have hf : ∀ (u : List (K × Nat × Nat × Nat)),
        coeffOfPBW (u.filter (fun (_, i', _, j') => decide (j' > i'))) i m j =
        if j > i then coeffOfPBW u i m j else 0 := by
      intro u
      induction u with
      | nil => simp [coeffOfPBW_nil]
      | cons hd tl ih =>
          rcases hd with ⟨c, i', m', j'⟩
          by_cases hji' : j' > i'
          · have ht : decide (j' > i') = true := by simp [hji']
            rw [List.filter_cons, if_pos ht, coeffOfPBW_cons, coeffOfPBW_cons, ih]
            by_cases hji : j > i
            · simp only [if_pos hji]
            · have hne : ¬ (i' = i ∧ m' = m ∧ j' = j) := by
                rintro ⟨rfl, rfl, rfl⟩; exact hji hji'
              simp only [if_neg hji, if_neg hne, zero_add]
          · have hf' : decide (j' > i') = false := by simp [hji']
            rw [List.filter_cons, if_neg (by simp [hf']), ih, coeffOfPBW_cons]
            by_cases hji : j > i
            · have hne : ¬ (i' = i ∧ m' = m ∧ j' = j) := by
                rintro ⟨rfl, rfl, rfl⟩; exact hji' hji
              simp only [if_pos hji, if_neg hne, zero_add]
            · simp only [if_neg hji]
    rw [hf]
    by_cases hji : j > i
    · rw [if_pos hji]
    · rw [if_neg hji]
      exact hneg i m j hji
  have hlow : ShiftLower 1 (evalRep n (sl2Act g x)) := by
    rw [← evalPBW_toPBW n (sl2Act g x), evalPBW_congr n heq]
    have hfold : ∀ (u : List (K × Nat × Nat × Nat)),
        (∀ t ∈ u, t.2.2.2 > t.2.1) → ShiftLower 1 (evalPBW n u) := by
      intro u hu
      induction u with
      | nil => intro i j _; rfl
      | cons hd tl ih =>
          rcases hd with ⟨c, i, m, j⟩
          have h1 := hu _ (List.mem_cons_self ..)
          have h2 := ih (fun t ht => hu t (List.mem_cons_of_mem _ ht))
          exact shiftLower_add (shiftLower_smul (pbwMono_shiftLower n i m j h1)) h2
    exact hfold l' (fun t ht => by
      simp only [l', List.mem_filter, decide_eq_true_eq] at ht
      exact ht.2)
  have hnilp_g : matPow (evalRep n (sl2Act g x)) (n + 1) = matZero :=
    shiftLower_nilpotent hlow
  obtain ⟨P, Q, hPQ, hQP, hconj⟩ := sl2_conj_rep (K := K) n g
  refine ⟨n + 1, ?_⟩
  have hx : evalRep n x = matMul (matMul Q (evalRep n (sl2Act g x))) P := by
    rw [hconj x, ← matMul_assoc Q (matMul P (evalRep n x)) Q, ← matMul_assoc Q P (evalRep n x),
      hQP, matOne_mul, matMul_assoc, hQP, matMul_one]
  rw [hx, matPow_conj Q P _ hQP hPQ, hnilp_g, matMul_zero, matZero_mul]


/-! ## Section 3B: Nilpotent Trace Vanishing and PBW-SL2 Compatibility -/

private def skipIdx {d : Nat} (i₀ : Fin (d + 1)) (j : Fin d) : Fin (d + 1) :=
  if h : j.val < i₀.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩

private lemma skipIdx_ne {d : Nat} (i₀ : Fin (d + 1)) (j : Fin d) : skipIdx i₀ j ≠ i₀ := by
  intro h
  have hv := congrArg Fin.val h
  simp only [skipIdx] at hv
  split_ifs at hv <;> dsimp at hv <;> omega

private lemma skipIdx_injective {d : Nat} (i₀ : Fin (d + 1)) {j₁ j₂ : Fin d}
    (h : skipIdx i₀ j₁ = skipIdx i₀ j₂) : j₁ = j₂ := by
  have hv := congrArg Fin.val h
  simp only [skipIdx] at hv
  apply Fin.ext
  split_ifs at hv <;> dsimp at hv <;> omega

private lemma exists_skipIdx_eq {d : Nat} {i₀ r : Fin (d + 1)} (hr : r ≠ i₀) :
    ∃ j : Fin d, skipIdx i₀ j = r := by
  have hne : r.val ≠ i₀.val := fun h => hr (Fin.ext h)
  by_cases hlt : r.val < i₀.val
  · refine ⟨⟨r.val, by omega⟩, ?_⟩
    apply Fin.ext; simp [skipIdx, hlt]
  · refine ⟨⟨r.val - 1, by omega⟩, ?_⟩
    apply Fin.ext
    have hnot : ¬ (r.val - 1 < i₀.val) := by omega
    simp only [skipIdx, hnot, ↓reduceDIte]
    omega

private lemma finSum_split {K : Type*} [CommRing K] :
    ∀ {d : Nat} (i₀ : Fin (d + 1)) (f : Fin (d + 1) → K),
      finSum f = f i₀ + finSum (fun j : Fin d => f (skipIdx i₀ j))
  | 0, i₀, f => by
      have hi : i₀ = 0 := Fin.ext (by omega)
      subst hi
      simp [finSum]
  | d + 1, i₀, f => by
      refine Fin.lastCases ?_ ?_ i₀
      · have h1 : ∀ j : Fin (d + 1), skipIdx (Fin.last (d + 1)) j = j.castSucc := by
          intro j; apply Fin.ext
          simp only [skipIdx, Fin.val_last, j.isLt, ↓reduceDIte, Fin.val_castSucc]
        rw [finSum, finSum_congr (fun j => congrArg f (h1 j))]
        ring
      · intro b
        have hlast : skipIdx b.castSucc (Fin.last d) = Fin.last (d + 1) := by
          apply Fin.ext
          have hnot : ¬ (d < b.val) := by omega
          simp only [skipIdx, Fin.val_last, Fin.val_castSucc, hnot, ↓reduceDIte]
        have hcast : ∀ j : Fin d, skipIdx b.castSucc j.castSucc = (skipIdx b j).castSucc := by
          intro j; apply Fin.ext
          simp only [skipIdx, Fin.val_castSucc]
          split_ifs <;> rfl
        conv_lhs => rw [finSum]
        conv_rhs => rw [finSum]
        rw [hlast, finSum_congr (fun j => congrArg f (hcast j)),
          finSum_split b (fun i => f i.castSucc)]
        ring

private lemma matTrace_mul_comm {K : Type*} [CommRing K] {d : Nat} (A B : Mat d K) :
    matTrace (matMul A B) = matTrace (matMul B A) := by
  simp only [matTrace, matMul]
  rw [finSum_comm]
  apply finSum_congr; intro i
  apply finSum_congr; intro j
  ring

private lemma matPow_mul {K : Type*} [CommRing K] {d : Nat} (A : Mat d K) (a : Nat) :
    ∀ b : Nat, matPow A (a * b) = matPow (matPow A a) b
  | 0 => by simp [matPow]
  | b + 1 => by
      rw [Nat.mul_succ, matPow_add, matPow, matPow_mul A a b]

private lemma matPow_zero_of_pos {K : Type*} [CommRing K] {d : Nat} {r : Nat} (hr : 1 ≤ r) :
    matPow (matZero (d := d) (K := K)) r = matZero := by
  cases r with
  | zero => omega
  | succ r' => rw [matPow, matMul_zero]

private lemma exists_kernel_vec_of_nilpotent {K : Type*} [Field K] {d : Nat}
    (A : Mat (d + 1) K) :
    ∀ k : Nat, matPow A k = matZero →
      ∃ v : Fin (d + 1) → K, (∃ i, v i ≠ 0) ∧
        ∀ r, finSum (fun c => A r c * v c) = 0
  | 0, h => by
      have h0 := congrFun (congrFun h 0) 0
      simp [matPow, matOne, matZero] at h0
  | k + 1, h => by
      by_cases hk : matPow A k = matZero
      · exact exists_kernel_vec_of_nilpotent A k hk
      · have hne : ∃ i j : Fin (d + 1), matPow A k i j ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hk; funext i j; exact hall i j
        rcases hne with ⟨i, j, hij⟩
        refine ⟨fun r => matPow A k r j, ⟨i, hij⟩, ?_⟩
        intro r
        have hmul : matMul A (matPow A k) = matZero := by
          rw [← matPow_succ_left]; exact h
        exact congrFun (congrFun hmul r) j

private lemma matTrace_eq_zero_of_nilpotent {K : Type*} [Field K] :
    ∀ {d : Nat} (A : Mat d K) (k : Nat), matPow A k = matZero → matTrace A = 0
  | 0, _, _, _ => rfl
  | d + 1, A, k, hnil => by
      obtain ⟨v, ⟨i₀, hi₀⟩, hAv⟩ := exists_kernel_vec_of_nilpotent A k hnil
      let u : Fin (d + 1) → K := fun r => v r / v i₀
      have hui₀ : u i₀ = 1 := div_self hi₀
      have hAu : ∀ r, finSum (fun c => A r c * u c) = 0 := by
        intro r
        have h1 : finSum (fun c => A r c * u c) =
            finSum (fun c => A r c * v c) * (v i₀)⁻¹ := by
          rw [← finSum_mul_right]
          apply finSum_congr; intro c; simp only [u, div_eq_mul_inv]; ring
        rw [h1, hAv r, zero_mul]
      let P : Mat (d + 1) K := fun r c => if c = i₀ then u r else if r = c then 1 else 0
      let Q : Mat (d + 1) K := fun r c =>
        if c = i₀ then (if r = i₀ then 1 else -u r) else if r = c then 1 else 0
      have hPQ : matMul P Q = matOne := by
        funext r c
        simp only [matMul, matOne]
        by_cases hc : c = i₀
        · subst c
          rw [finSum_split i₀]
          have hrest : finSum (fun j : Fin d => P r (skipIdx i₀ j) * Q (skipIdx i₀ j) i₀) =
              if r = i₀ then 0 else -u r := by
            by_cases hr : r = i₀
            · subst r
              rw [if_pos rfl]
              apply finSum_eq_zero; intro j
              have hne : skipIdx i₀ j ≠ i₀ := skipIdx_ne i₀ j
              simp [P, hne, hne.symm]
            · rw [if_neg hr]
              obtain ⟨j₀, hj₀⟩ := exists_skipIdx_eq hr
              have hcongr : ∀ j : Fin d,
                  P r (skipIdx i₀ j) * Q (skipIdx i₀ j) i₀ =
                  if j = j₀ then -u r else 0 := by
                intro j
                have hne : skipIdx i₀ j ≠ i₀ := skipIdx_ne i₀ j
                by_cases hj : j = j₀
                · subst hj; rw [hj₀]; simp [P, Q, hr]
                · have hne2 : r ≠ skipIdx i₀ j := by
                    intro heq; apply hj; exact skipIdx_injective i₀ (hj₀.trans heq).symm
                  simp [P, Q, hne, hne2, hj]
              rw [finSum_congr hcongr, finSum_ite_eq j₀]
          rw [hrest]
          by_cases hr : r = i₀
          · subst r; simp [P, Q, hui₀]
          · simp [P, Q, hr]
        · have hcongr : ∀ t : Fin (d + 1), P r t * Q t c = if t = c then P r c else 0 := by
            intro t
            by_cases ht : t = c
            · subst ht; simp [Q, hc]
            · simp [Q, hc, ht]
          rw [finSum_congr hcongr, finSum_ite_eq c]
          simp [P, hc]
      have hQP : matMul Q P = matOne := by
        funext r c
        simp only [matMul, matOne]
        by_cases hc : c = i₀
        · subst c
          rw [finSum_split i₀]
          have hrest : finSum (fun j : Fin d => Q r (skipIdx i₀ j) * P (skipIdx i₀ j) i₀) =
              if r = i₀ then 0 else u r := by
            by_cases hr : r = i₀
            · subst r
              rw [if_pos rfl]
              apply finSum_eq_zero; intro j
              have hne : skipIdx i₀ j ≠ i₀ := skipIdx_ne i₀ j
              simp [Q, hne, hne.symm]
            · rw [if_neg hr]
              obtain ⟨j₀, hj₀⟩ := exists_skipIdx_eq hr
              have hcongr : ∀ j : Fin d,
                  Q r (skipIdx i₀ j) * P (skipIdx i₀ j) i₀ =
                  if j = j₀ then u r else 0 := by
                intro j
                have hne : skipIdx i₀ j ≠ i₀ := skipIdx_ne i₀ j
                by_cases hj : j = j₀
                · subst hj; rw [hj₀]; simp [P, Q, hr]
                · have hne2 : r ≠ skipIdx i₀ j := by
                    intro heq; apply hj; exact skipIdx_injective i₀ (hj₀.trans heq).symm
                  simp [P, Q, hne, hne2, hj]
              rw [finSum_congr hcongr, finSum_ite_eq j₀]
          rw [hrest]
          by_cases hr : r = i₀
          · subst r; simp [P, Q, hui₀]
          · simp [P, Q, hr, hui₀]
        · have hcongr : ∀ t : Fin (d + 1), Q r t * P t c = if t = c then Q r c else 0 := by
            intro t
            by_cases ht : t = c
            · subst ht; simp [P, hc]
            · simp [P, hc, ht]
          rw [finSum_congr hcongr, finSum_ite_eq c]
          simp [Q, hc]
      let B : Mat (d + 1) K := matMul (matMul Q A) P
      have hBcol : ∀ r, B r i₀ = 0 := by
        intro r
        have hAP : ∀ t, matMul A P t i₀ = 0 := by
          intro t; simp only [matMul, P, ↓reduceIte]; exact hAu t
        have hBass : B = matMul Q (matMul A P) := matMul_assoc Q A P
        rw [hBass, matMul]
        apply finSum_eq_zero; intro t
        rw [hAP t, mul_zero]
      have hBnil : matPow B k = matZero := by
        rw [matPow_conj Q P A hQP hPQ, hnil, matMul_zero, matZero_mul]
      let B' : Mat d K := fun r c => B (skipIdx i₀ r) (skipIdx i₀ c)
      have hBpow : ∀ m (r c : Fin d),
          matPow B m (skipIdx i₀ r) (skipIdx i₀ c) = matPow B' m r c := by
        intro m
        induction m with
        | zero =>
            intro r c
            simp only [matPow, matOne]
            by_cases hrc : r = c
            · subst hrc; simp
            · have hne : skipIdx i₀ r ≠ skipIdx i₀ c := fun h => hrc (skipIdx_injective i₀ h)
              simp [hrc, hne]
        | succ m ih =>
            intro r c
            rw [matPow_succ_left, matPow_succ_left, matMul, matMul, finSum_split i₀]
            rw [hBcol (skipIdx i₀ r), zero_mul, zero_add]
            apply finSum_congr; intro t
            rw [ih t c]
      have hB'nil : matPow B' k = matZero := by
        funext r c
        rw [← hBpow k r c, hBnil]
        rfl
      have htrB' : matTrace B' = 0 := matTrace_eq_zero_of_nilpotent B' k hB'nil
      have htrB : matTrace B = matTrace B' := by
        simp only [matTrace]
        rw [finSum_split i₀, hBcol i₀, zero_add]
      have htrAB : matTrace A = matTrace B := by
        calc matTrace A = matTrace (matMul A matOne) := by rw [matMul_one]
          _ = matTrace (matMul A (matMul P Q)) := by rw [hPQ]
          _ = matTrace (matMul (matMul A P) Q) := by rw [matMul_assoc]
          _ = matTrace (matMul Q (matMul A P)) := matTrace_mul_comm _ _
          _ = matTrace B := by simp only [B, matMul_assoc]
      rw [htrAB, htrB, htrB']

private lemma matTrace_pow_eq_zero_of_nilpotent {K : Type*} [Field K]
    {d : Nat} (A : Mat d K) (k r : Nat) (hr : 1 ≤ r) (h : matPow A k = matZero) :
    matTrace (matPow A r) = 0 := by
  apply matTrace_eq_zero_of_nilpotent (matPow A r) k
  rw [← matPow_mul, Nat.mul_comm, matPow_mul, h, matPow_zero_of_pos hr]

private def evalPoly {K : Type*} [CommRing K] (f : Nat → K) : Nat → K → K
  | 0, _ => f 0
  | D + 1, x => evalPoly f D x + f (D + 1) * x ^ (D + 1)

private def geomSum {K : Type*} [CommRing K] (x x₀ : K) : Nat → K
  | 0 => 1
  | k + 1 => geomSum x x₀ k * x₀ + x ^ (k + 1)

private lemma mul_geomSum {K : Type*} [CommRing K] (x x₀ : K) :
    ∀ k : Nat, (x - x₀) * geomSum x x₀ k = x ^ (k + 1) - x₀ ^ (k + 1)
  | 0 => by simp [geomSum]
  | k + 1 => by
      simp only [geomSum]
      have ih := mul_geomSum x x₀ k
      linear_combination x₀ * ih

private def polyDivSub {K : Type*} [CommRing K] (f : Nat → K) (x₀ : K) : Nat → Nat → K
  | 0, _ => f 1
  | D + 1, t => (if t ≤ D then polyDivSub f x₀ D t else 0) + f (D + 2) * x₀ ^ (D + 1 - t)

private lemma evalPoly_congr {K : Type*} [CommRing K] {f g : Nat → K} :
    ∀ (D : Nat) (x : K), (∀ k ≤ D, f k = g k) → evalPoly f D x = evalPoly g D x
  | 0, _, h => h 0 (Nat.le_refl 0)
  | D + 1, x, h => by
      simp only [evalPoly]
      rw [evalPoly_congr D x (fun k hk => h k (Nat.le_succ_of_le hk)), h (D + 1) (Nat.le_refl _)]

private lemma evalPoly_add {K : Type*} [CommRing K] (f g : Nat → K) :
    ∀ (D : Nat) (x : K), evalPoly (fun k => f k + g k) D x = evalPoly f D x + evalPoly g D x
  | 0, _ => rfl
  | D + 1, x => by simp only [evalPoly, evalPoly_add f g D x]; ring

private lemma evalPoly_geom {K : Type*} [CommRing K] (c x₀ : K) :
    ∀ (D : Nat) (x : K),
      evalPoly (fun t => c * x₀ ^ (D - t)) D x = c * geomSum x x₀ D
  | 0, x => by simp [evalPoly, geomSum]
  | D + 1, x => by
      simp only [evalPoly, geomSum, Nat.sub_self, pow_zero, mul_one]
      have hcongr : evalPoly (fun t => c * x₀ ^ (D + 1 - t)) D x =
          evalPoly (fun t => (c * x₀) * x₀ ^ (D - t)) D x := by
        apply evalPoly_congr; intro k hk
        have hsub : D + 1 - k = (D - k) + 1 := by omega
        rw [hsub, pow_succ]; ring
      rw [hcongr, evalPoly_geom (c * x₀) x₀ D x]
      ring

private lemma mul_evalPoly_divSub {K : Type*} [CommRing K] (f : Nat → K) (x₀ : K) :
    ∀ (D : Nat) (x : K),
      (x - x₀) * evalPoly (polyDivSub f x₀ D) D x = evalPoly f (D + 1) x - evalPoly f (D + 1) x₀
  | 0, x => by simp [evalPoly, polyDivSub]; ring
  | D + 1, x => by
      have hsplit : evalPoly (polyDivSub f x₀ (D + 1)) (D + 1) x =
          evalPoly (fun t => if t ≤ D then polyDivSub f x₀ D t else 0) (D + 1) x +
          evalPoly (fun t => f (D + 2) * x₀ ^ (D + 1 - t)) (D + 1) x :=
        evalPoly_add _ _ (D + 1) x
      have hleft : evalPoly (fun t => if t ≤ D then polyDivSub f x₀ D t else 0) (D + 1) x =
          evalPoly (polyDivSub f x₀ D) D x := by
        simp only [evalPoly, show ¬ (D + 1 ≤ D) by omega, ↓reduceIte, zero_mul, add_zero]
        apply evalPoly_congr; intro k hk; simp [hk]
      rw [hsplit, hleft, evalPoly_geom, mul_add, mul_evalPoly_divSub f x₀ D x,
        ← mul_assoc, mul_comm (x - x₀) (f (D + 2)), mul_assoc, mul_geomSum]
      simp only [evalPoly]; ring

private lemma evalPoly_eq_zero_of_infinite {K : Type*} [Field K] [CharZero K] :
    ∀ (D : Nat) (f : Nat → K) (N : Nat),
      (∀ n : Nat, N ≤ n → evalPoly f D (-(n : K)) = 0) →
      ∀ k ≤ D, f k = 0
  | 0, f, N, h, k, hk => by
      have hk0 : k = 0 := by omega
      subst hk0
      exact h N (Nat.le_refl N)
  | D + 1, f, N, h, k, hk => by
      let x₀ : K := -(N : K)
      have hx₀ : evalPoly f (D + 1) x₀ = 0 := h N (Nat.le_refl N)
      have hdiv : ∀ n : Nat, N + 1 ≤ n → evalPoly (polyDivSub f x₀ D) D (-(n : K)) = 0 := by
        intro n hn
        have hmul := mul_evalPoly_divSub f x₀ D (-(n : K))
        rw [h n (by omega), hx₀, sub_self] at hmul
        have hne : (-(n : K) - x₀) ≠ 0 := by
          intro heq
          have hcast : (n : K) = (N : K) := by
            simp only [x₀] at heq; linear_combination -heq
          have hnat : n = N := Nat.cast_injective hcast
          omega
        exact (mul_eq_zero.mp hmul).resolve_left hne
      have hlead : f (D + 1) = 0 := by
        have hD := evalPoly_eq_zero_of_infinite D (polyDivSub f x₀ D) (N + 1) hdiv D (Nat.le_refl D)
        cases D with
        | zero => exact hD
        | succ D' =>
            simp only [polyDivSub, show ¬ (D' + 1 ≤ D') by omega, ↓reduceIte, zero_add,
              Nat.sub_self, pow_zero, mul_one] at hD
            exact hD
      by_cases hkD : k = D + 1
      · rw [hkD]; exact hlead
      · apply evalPoly_eq_zero_of_infinite D f N
        · intro n hn
          have h1 := h n hn
          simp only [evalPoly, hlead, zero_mul, add_zero] at h1
          exact h1
        · omega

private lemma repF_pow_entry {K : Type*} [CommRing K] (n : Nat) :
    ∀ (j : Nat) (r c : Fin (n + 1)),
      matPow (repF n K) j r c = if r.val = c.val + j then 1 else 0
  | 0, r, c => by
      simp only [matPow, matOne, Nat.add_zero]
      by_cases h : r = c
      · subst h; simp
      · have hv : r.val ≠ c.val := fun hv => h (Fin.ext hv)
        simp [h, hv]
  | j + 1, r, c => by
      rw [matPow, matMul]
      by_cases hlt : c.val + 1 < n + 1
      · have hcongr : ∀ t : Fin (n + 1),
            matPow (repF n K) j r t * repF n K t c =
            if t.val = c.val + 1 then matPow (repF n K) j r t else 0 := by
          intro t; simp only [repF]; split_ifs <;> ring
        rw [finSum_congr hcongr, finSum_ite_val (c.val + 1) hlt, repF_pow_entry n j]
        simp only [Nat.add_assoc]
        by_cases h : r.val = c.val + (1 + j)
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]
      · have hzero : ∀ t : Fin (n + 1), matPow (repF n K) j r t * repF n K t c = 0 := by
          intro t; simp only [repF, show t.val ≠ c.val + 1 by omega, ↓reduceIte, mul_zero]
        rw [finSum_eq_zero hzero, if_neg (by omega)]

private lemma repH_pow_entry {K : Type*} [CommRing K] (n : Nat) :
    ∀ (m : Nat) (r c : Fin (n + 1)),
      matPow (repH n K) m r c = if r = c then ((n : K) - 2 * (r.val : K)) ^ m else 0
  | 0, r, c => by simp [matPow, matOne]
  | m + 1, r, c => by
      rw [matPow, matMul]
      have hcongr : ∀ t : Fin (n + 1),
          matPow (repH n K) m r t * repH n K t c =
          if t = c then matPow (repH n K) m r c * ((n : K) - 2 * (c.val : K)) else 0 := by
        intro t; simp only [repH]; split_ifs with h
        · subst h; rfl
        · ring
      rw [finSum_congr hcongr, finSum_ite_eq c, repH_pow_entry n m r c]
      split_ifs with h
      · subst h; rw [pow_succ]
      · ring

private def repEProd (n : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | i + 1, c => repEProd n i (c - 1) * (c * (n - c + 1))

private lemma repEProd_pos (n : Nat) :
    ∀ (i c : Nat), i ≤ c → c ≤ n → 0 < repEProd n i c
  | 0, _, _, _ => by simp [repEProd]
  | i + 1, c, hic, hcn => by
      simp only [repEProd]
      have h1 : 0 < repEProd n i (c - 1) := repEProd_pos n i (c - 1) (by omega) (by omega)
      have h2 : 0 < c * (n - c + 1) := Nat.mul_pos (by omega) (by omega)
      exact Nat.mul_pos h1 h2

private lemma repE_pow_entry {K : Type*} [CommRing K] (n : Nat) :
    ∀ (i : Nat) (r c : Fin (n + 1)),
      matPow (repE n K) i r c = if r.val + i = c.val then (repEProd n i c.val : K) else 0
  | 0, r, c => by
      simp only [matPow, matOne, Nat.add_zero, repEProd, Nat.cast_one]
      by_cases h : r = c
      · subst h; simp
      · have hv : r.val ≠ c.val := fun hv => h (Fin.ext hv)
        simp [h, hv]
  | i + 1, r, c => by
      rw [matPow, matMul]
      by_cases hc : 1 ≤ c.val
      · have hlt : c.val - 1 < n + 1 := by omega
        have hcongr : ∀ t : Fin (n + 1),
            matPow (repE n K) i r t * repE n K t c =
            if t.val = c.val - 1 then
              matPow (repE n K) i r t * ((c.val * (n - c.val + 1) : Nat) : K)
            else 0 := by
          intro t
          simp only [repE]
          by_cases h1 : t.val + 1 = c.val
          · have h2 : t.val = c.val - 1 := by omega
            have h3 : n + 1 - c.val = n - c.val + 1 := by omega
            rw [if_pos h1, if_pos h2, h3]
          · have h2 : t.val ≠ c.val - 1 := by omega
            rw [if_neg h1, if_neg h2, mul_zero]
        rw [finSum_congr hcongr, finSum_ite_val (c.val - 1) hlt, repE_pow_entry n i]
        simp only [repEProd, Nat.cast_mul]
        by_cases h : r.val + i = c.val - 1
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega), zero_mul]
      · have hzero : ∀ t : Fin (n + 1), matPow (repE n K) i r t * repE n K t c = 0 := by
          intro t; simp only [repE, show t.val + 1 ≠ c.val by omega, ↓reduceIte, mul_zero]
        rw [finSum_eq_zero hzero, if_neg (by omega)]

private lemma pbwMono_entry_bottom {K : Type*} [CommRing K] (n i m j i₀ j₀ : Nat)
    (hi₀ : i₀ ≤ n) (hj₀ : j₀ ≤ n) :
    matMul (matPow (repE n K) i) (matMul (matPow (repH n K) m) (matPow (repF n K) j))
      ⟨n - i₀, by omega⟩ ⟨n - j₀, by omega⟩ =
    if j ≤ j₀ ∧ i + j₀ = j + i₀ then
      (repEProd n i (n - j₀ + j) : K) * ((n : K) - 2 * ((n - j₀ + j : Nat) : K)) ^ m
    else 0 := by
  simp only [matMul]
  by_cases h1 : j ≤ j₀
  · have hlt : n - j₀ + j < n + 1 := by omega
    have hinner : ∀ t₁ : Fin (n + 1),
        finSum (fun t₂ : Fin (n + 1) =>
          matPow (repH n K) m t₁ t₂ * matPow (repF n K) j t₂ ⟨n - j₀, by omega⟩) =
        if t₁.val = n - j₀ + j then ((n : K) - 2 * (t₁.val : K)) ^ m else 0 := by
      intro t₁
      have hc : ∀ t₂ : Fin (n + 1),
          matPow (repH n K) m t₁ t₂ * matPow (repF n K) j t₂ ⟨n - j₀, by omega⟩ =
          if t₂ = t₁ then
            ((n : K) - 2 * (t₁.val : K)) ^ m * (if t₁.val = n - j₀ + j then 1 else 0)
          else 0 := by
        intro t₂
        rw [repH_pow_entry, repF_pow_entry]
        by_cases ht : t₂ = t₁
        · subst ht; simp
        · have ht' : t₁ ≠ t₂ := Ne.symm ht
          simp [ht, ht']
      rw [finSum_congr hc, finSum_ite_eq t₁]
      split_ifs <;> ring
    have houter : ∀ t₁ : Fin (n + 1),
        matPow (repE n K) i ⟨n - i₀, by omega⟩ t₁ *
          finSum (fun t₂ : Fin (n + 1) =>
            matPow (repH n K) m t₁ t₂ * matPow (repF n K) j t₂ ⟨n - j₀, by omega⟩) =
        if t₁.val = n - j₀ + j then
          matPow (repE n K) i ⟨n - i₀, by omega⟩ t₁ * ((n : K) - 2 * (t₁.val : K)) ^ m
        else 0 := by
      intro t₁; rw [hinner t₁]; split_ifs <;> ring
    rw [finSum_congr houter, finSum_ite_val (n - j₀ + j) hlt, repE_pow_entry]
    by_cases h2 : n - i₀ + i = n - j₀ + j
    · have h2' : i + j₀ = j + i₀ := by omega
      rw [if_pos h2, if_pos ⟨h1, h2'⟩]
    · have h2' : ¬ (j ≤ j₀ ∧ i + j₀ = j + i₀) := by omega
      rw [if_neg h2, if_neg h2', zero_mul]
  · have hzero : ∀ t₁ : Fin (n + 1),
        matPow (repE n K) i ⟨n - i₀, by omega⟩ t₁ *
          finSum (fun t₂ : Fin (n + 1) =>
            matPow (repH n K) m t₁ t₂ * matPow (repF n K) j t₂ ⟨n - j₀, by omega⟩) = 0 := by
      intro t₁
      have h0 : finSum (fun t₂ : Fin (n + 1) =>
          matPow (repH n K) m t₁ t₂ * matPow (repF n K) j t₂ ⟨n - j₀, by omega⟩) = 0 := by
        apply finSum_eq_zero; intro t₂
        rw [repF_pow_entry, if_neg (by dsimp; omega), mul_zero]
      rw [h0, mul_zero]
    rw [finSum_eq_zero hzero, if_neg (by omega)]

private def maxMOfPBW {K : Type*} : List (K × Nat × Nat × Nat) → Nat
  | [] => 0
  | (_, _, m, _) :: tl => max m (maxMOfPBW tl)

private lemma coeffOfPBW_eq_zero_of_gt_maxM {K : Type*} [CommRing K] :
    ∀ (l : List (K × Nat × Nat × Nat)) (i m j : Nat),
      maxMOfPBW l < m → coeffOfPBW l i m j = 0
  | [], _, _, _, _ => rfl
  | (_, _, m', _) :: tl, i, m, j, h => by
      simp only [maxMOfPBW] at h
      rw [coeffOfPBW_cons, if_neg (by omega), zero_add]
      exact coeffOfPBW_eq_zero_of_gt_maxM tl i m j (by omega)

private lemma evalPBW_eq_zero_imp_coeff_zero {K : Type*} [Field K] [CharZero K]
    (l : List (K × Nat × Nat × Nat)) (heval : ∀ n : Nat, evalPBW n l = matZero) :
    ∀ i₀ m₀ j₀ : Nat, coeffOfPBW l i₀ m₀ j₀ = 0 := by
  have hstrong : ∀ (i₀ : Nat), ∀ i < i₀, ∀ m j, coeffOfPBW l i m j = 0 := by
    intro i₀
    induction i₀ with
    | zero => intro i hi; omega
    | succ i₀ ih =>
        intro i hi m j
        by_cases hlt : i < i₀
        · exact ih i hlt m j
        · have hi_eq : i = i₀ := by omega
          subst i
          -- Show coeffOfPBW l i₀ m j = 0 for all m
          let D := maxMOfPBW l
          let N := max i₀ j
          have hpoly : ∀ n : Nat, N ≤ n →
              evalPoly (fun m' => coeffOfPBW l i₀ m' j) D (-(n : K)) = 0 := by
            intro n hn
            have hi₀n : i₀ ≤ n := le_trans (Nat.le_max_left i₀ j) hn
            have hjn : j ≤ n := le_trans (Nat.le_max_right i₀ j) hn
            -- Filter l to only terms with (i' = i₀ ∧ j' = j)
            let p : K × Nat × Nat × Nat → Bool :=
              fun t => decide (t.2.1 = i₀ ∧ t.2.2.2 = j)
            have hEntry : ∀ (u : List (K × Nat × Nat × Nat)),
                (∀ i' < i₀, ∀ m' j', coeffOfPBW u i' m' j' = 0) →
                (evalPBW n u) ⟨n - i₀, by omega⟩ ⟨n - j, by omega⟩ =
                (repEProd n i₀ n : K) *
                  evalPoly (fun m' => coeffOfPBW u i₀ m' j) (maxMOfPBW u) (-(n : K)) := by
              intro u hu
              -- Replace u by u' = list of (coeffOfPBW u i₀ m' j, i₀, m', j) for m' ≤ maxMOfPBW u?
              -- Even simpler: prove for u directly? Wait: terms with i' < i₀ cancel across u!
              -- So filter out all terms with i' < i₀ using pbwEquiv!
              let u1 := u.filter (fun t => decide (i₀ ≤ t.2.1))
              have heq1 : pbwEquiv u u1 := by
                intro i' m' j'
                have hf : ∀ (w : List (K × Nat × Nat × Nat)),
                    coeffOfPBW (w.filter (fun t => decide (i₀ ≤ t.2.1))) i' m' j' =
                    if i₀ ≤ i' then coeffOfPBW w i' m' j' else 0 := by
                  intro w
                  induction w with
                  | nil => simp [coeffOfPBW_nil]
                  | cons hd tl ihw =>
                      rcases hd with ⟨c', ix, mx, jx⟩
                      by_cases hx : i₀ ≤ ix
                      · rw [List.filter_cons, if_pos (by simp [hx]), coeffOfPBW_cons,
                          coeffOfPBW_cons, ihw]
                        by_cases hi' : i₀ ≤ i'
                        · simp only [if_pos hi']
                        · have hne : ¬ (ix = i' ∧ mx = m' ∧ jx = j') := by
                            rintro ⟨rfl, rfl, rfl⟩; exact hi' hx
                          simp only [if_neg hi', if_neg hne, zero_add]
                      · rw [List.filter_cons, if_neg (by simp [hx]), ihw, coeffOfPBW_cons]
                        by_cases hi' : i₀ ≤ i'
                        · have hne : ¬ (ix = i' ∧ mx = m' ∧ jx = j') := by
                            rintro ⟨rfl, rfl, rfl⟩; exact hx hi'
                          simp only [if_pos hi', if_neg hne, zero_add]
                        · simp only [if_neg hi']
                rw [hf]
                by_cases hi' : i₀ ≤ i'
                · rw [if_pos hi']
                · rw [if_neg hi']
                  exact hu i' (by omega) m' j'
              rw [evalPBW_congr n heq1]
              have hfold : ∀ (w : List (K × Nat × Nat × Nat)) (M : Nat),
                  (∀ t ∈ w, i₀ ≤ t.2.1 ∧ t.2.2.1 ≤ M) →
                  (evalPBW n w) ⟨n - i₀, by omega⟩ ⟨n - j, by omega⟩ =
                  (repEProd n i₀ n : K) *
                    evalPoly (fun m' => coeffOfPBW w i₀ m' j) M (-(n : K)) := by
                intro w M hw
                induction w with
                | nil =>
                    have hz : ∀ k, evalPoly (fun _ => (0 : K)) k (-(n : K)) = 0 := by
                      intro k; induction k with
                      | zero => rfl
                      | succ k ihk => simp [evalPoly, ihk]
                    simp [evalPBW_nil, matZero, coeffOfPBW_nil, hz]
                | cons hd tl ihw =>
                    rcases hd with ⟨c', ix, mx, jx⟩
                    obtain ⟨hix_ge, hmx_le⟩ := hw _ (List.mem_cons_self ..)
                    dsimp at hix_ge hmx_le
                    have htl := ihw (fun t ht => hw t (List.mem_cons_of_mem _ ht))
                    rw [evalPBW_cons]
                    change c' * matMul (matPow (repE n K) ix)
                      (matMul (matPow (repH n K) mx) (matPow (repF n K) jx))
                      ⟨n - i₀, by omega⟩ ⟨n - j, by omega⟩ +
                      (evalPBW n tl) ⟨n - i₀, by omega⟩ ⟨n - j, by omega⟩ = _
                    rw [htl, pbwMono_entry_bottom n ix mx jx i₀ j hi₀n hjn]
                    have hpoly_cons :
                        evalPoly (fun m' => coeffOfPBW ((c', ix, mx, jx) :: tl) i₀ m' j) M (-(n : K)) =
                        evalPoly (fun m' => if ix = i₀ ∧ mx = m' ∧ jx = j then c' else 0) M (-(n : K)) +
                        evalPoly (fun m' => coeffOfPBW tl i₀ m' j) M (-(n : K)) := by
                      rw [← evalPoly_add]
                      apply evalPoly_congr; intro k _
                      exact coeffOfPBW_cons c' ix mx jx i₀ k j tl
                    rw [hpoly_cons, mul_add]
                    congr 1
                    have hsingle : ∀ (k : Nat),
                        evalPoly (fun m' => if ix = i₀ ∧ mx = m' ∧ jx = j then c' else 0) k (-(n : K)) =
                        if ix = i₀ ∧ jx = j ∧ mx ≤ k then c' * (-(n : K)) ^ mx else 0 := by
                      intro k
                      induction k with
                      | zero =>
                          simp only [evalPoly, Nat.le_zero]
                          by_cases h1 : ix = i₀ ∧ mx = 0 ∧ jx = j
                          · rcases h1 with ⟨rfl, rfl, rfl⟩; simp
                          · have h2 : ¬ (ix = i₀ ∧ jx = j ∧ mx = 0) := by tauto
                            simp [h1, h2]
                      | succ k ihk =>
                          simp only [evalPoly, ihk]
                          by_cases h1 : ix = i₀ ∧ jx = j
                          · rcases h1 with ⟨rfl, rfl⟩
                            by_cases hle : mx ≤ k
                            · have hne : mx ≠ k + 1 := by omega
                              have hle' : mx ≤ k + 1 := by omega
                              simp [hle, hne, hle']
                            · by_cases heq : mx = k + 1
                              · subst heq; simp [hle]
                              · have hle' : ¬ (mx ≤ k + 1) := by omega
                                simp [hle, heq, hle']
                          · have h2 : ¬ (ix = i₀ ∧ jx = j ∧ mx ≤ k) := by tauto
                            have h3 : ¬ (ix = i₀ ∧ mx = k + 1 ∧ jx = j) := by tauto
                            have h4 : ¬ (ix = i₀ ∧ jx = j ∧ mx ≤ k + 1) := by tauto
                            simp [h2, h3, h4]
                    rw [hsingle M]
                    by_cases hcond : jx ≤ j ∧ ix + j = jx + i₀
                    · have hix : ix = i₀ := by omega
                      have hjx : jx = j := by omega
                      subst ix; subst jx
                      have hsub : n - j + j = n := by omega
                      rw [if_pos hcond, if_pos ⟨rfl, rfl, hmx_le⟩, hsub]
                      have hneg : (n : K) - 2 * (n : K) = -(n : K) := by ring
                      rw [hneg]; ring
                    · have hnot : ¬ (ix = i₀ ∧ jx = j ∧ mx ≤ M) := by
                        rintro ⟨rfl, rfl, _⟩; exact hcond ⟨le_refl _, Nat.add_comm _ _⟩
                      rw [if_neg hcond, if_neg hnot]; ring
              have hmem1 : ∀ t ∈ u1, i₀ ≤ t.2.1 ∧ t.2.2.1 ≤ maxMOfPBW u := by
                intro t ht
                simp only [u1, List.mem_filter, decide_eq_true_eq] at ht
                refine ⟨ht.2, ?_⟩
                have hmax : ∀ (w : List (K × Nat × Nat × Nat)), t ∈ w → t.2.2.1 ≤ maxMOfPBW w := by
                  intro w
                  induction w with
                  | nil => intro hm; cases hm
                  | cons hd' tl' ihw =>
                      intro hm
                      simp only [List.mem_cons] at hm
                      rcases hm with rfl | hm
                      · exact Nat.le_max_left _ _
                      · exact le_trans (ihw hm) (Nat.le_max_right _ _)
                exact hmax u ht.1
              rw [hfold u1 (maxMOfPBW u) hmem1]
              congr 1
              apply evalPoly_congr; intro k _
              exact (heq1 i₀ k j).symm
            have h0 : (evalPBW n l) ⟨n - i₀, by omega⟩ ⟨n - j, by omega⟩ = 0 := by
              rw [heval n]; rfl
            rw [hEntry l ih] at h0
            have hpos : (repEProd n i₀ n : K) ≠ 0 := by
              exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (repEProd_pos n i₀ n hi₀n (le_refl n)))
            exact (mul_eq_zero.mp h0).resolve_left hpos
          by_cases hmD : m ≤ D
          · exact evalPoly_eq_zero_of_infinite D (fun m' => coeffOfPBW l i₀ m' j) N hpoly m hmD
          · exact coeffOfPBW_eq_zero_of_gt_maxM l i₀ m j (by omega)
  intro i₀ m₀ j₀
  exact hstrong (i₀ + 1) i₀ (Nat.lt_succ_self i₀) m₀ j₀

private lemma pbwEquiv_of_evalRep_eq {K : Type*} [Field K] [CharZero K]
    (x y : UExpr K) (h : ∀ n : Nat, evalRep n x = evalRep n y) :
    pbwEquiv (toPBW x) (toPBW y) := by
  have heval : ∀ n : Nat, evalPBW n (toPBW x ++ scalePBW (-1) (toPBW y)) = matZero := by
    intro n
    rw [evalPBW_append, evalPBW_scale, evalPBW_toPBW, evalPBW_toPBW, h n]
    funext r c; simp only [matAdd, matSmul, matZero]; ring
  intro i m j
  have h0 := evalPBW_eq_zero_imp_coeff_zero _ heval i m j
  rw [coeffOfPBW_append, coeffOfPBW_scale] at h0
  linear_combination h0

private lemma pbwEquiv_sl2Act {K : Type*} [Field K] [CharZero K]
    (g : SL2 K) {x y : UExpr K} (h : pbwEquiv (toPBW x) (toPBW y)) :
    pbwEquiv (toPBW (sl2Act g x)) (toPBW (sl2Act g y)) := by
  apply pbwEquiv_of_evalRep_eq
  intro n
  obtain ⟨P, Q, _, _, hconj⟩ := sl2_conj_rep (K := K) n g
  rw [hconj x, hconj y, ← evalPBW_toPBW n x, ← evalPBW_toPBW n y, evalPBW_congr n h]


/-! ## Section 4: U_2 Equivalence (Nilpotent implies Unstable) -/

private lemma pbwEquiv_sl2Act_mul {K : Type*} [Field K] [CharZero K]
    (g₂ g₁ : SL2 K) (x : UExpr K) :
    pbwEquiv (toPBW (sl2Act (sl2Mul g₂ g₁) x)) (toPBW (sl2Act g₂ (sl2Act g₁ x))) :=
  pbwEquiv_of_evalRep_eq _ _ (fun n => evalRep_sl2Act_mul n g₂ g₁ x)

private lemma isUnstable_of_pbwEquiv {K : Type*} [Field K] [CharZero K]
    {x y : UExpr K} (h : pbwEquiv (toPBW x) (toPBW y)) (hy : IsUnstable y) :
    IsUnstable x := by
  rcases hy with ⟨g, hg⟩
  refine ⟨g, fun i m j hji => ?_⟩
  have heq := pbwEquiv_sl2Act g h i m j
  change pbwCoeff (sl2Act g x) i m j = pbwCoeff (sl2Act g y) i m j at heq
  rw [heq]
  exact hg i m j hji

private lemma isUnstable_of_sl2Act {K : Type*} [Field K] [CharZero K]
    (g : SL2 K) {x : UExpr K} (h : IsUnstable (sl2Act g x)) :
    IsUnstable x := by
  rcases h with ⟨g₂, hg₂⟩
  refine ⟨sl2Mul g₂ g, fun i m j hji => ?_⟩
  have heq := pbwEquiv_sl2Act_mul g₂ g x i m j
  change pbwCoeff (sl2Act (sl2Mul g₂ g) x) i m j = pbwCoeff (sl2Act g₂ (sl2Act g x)) i m j at heq
  rw [heq]
  exact hg₂ i m j hji

private lemma isNilpotent_of_pbwEquiv {K : Type*} [CommRing K]
    {x y : UExpr K} (h : pbwEquiv (toPBW x) (toPBW y)) (hx : IsNilpotent x) :
    IsNilpotent y := by
  intro n
  rcases hx n with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  rw [← evalPBW_toPBW n y, ← evalPBW_congr n h, evalPBW_toPBW n x]
  exact hk

private lemma isNilpotent_sl2Act {K : Type*} [Field K] [CharZero K]
    (g : SL2 K) {x : UExpr K} (hx : IsNilpotent x) :
    IsNilpotent (sl2Act g x) := by
  intro n
  rcases hx n with ⟨k, hk⟩
  obtain ⟨P, Q, hPQ, hQP, hconj⟩ := sl2_conj_rep (K := K) n g
  refine ⟨k, ?_⟩
  rw [hconj x, matPow_conj P Q _ hPQ hQP, hk, matMul_zero, matZero_mul]

private def u2Form {K : Type*} [CommRing K]
    (a0 beta b c d p4 p2 p0 pm2 pm4 : K) : UExpr K :=
  .add (.add (.add (.add (.const a0)
    (.mul (.const (b + 2 * p2)) .genE))
    (.add (.mul (.const (c - 2 * beta + p0)) .genH)
      (.mul (.const (d + 2 * pm2)) .genF)))
    (.add (.add (.mul (.const p4) (.mul .genE .genE))
      (.mul (.const (2 * p2)) (.mul .genE .genH)))
      (.mul (.const (4 * beta - 2 * p0)) (.mul .genE .genF))))
    (.add (.add (.mul (.const (beta + p0)) (.mul .genH .genH))
      (.mul (.const (2 * pm2)) (.mul .genH .genF)))
      (.mul (.const pm4) (.mul .genF .genF)))

private lemma pbwCoeff_u2Form {K : Type*} [CommRing K]
    (a0 beta b c d p4 p2 p0 pm2 pm4 : K) (i m j : Nat) :
    pbwCoeff (u2Form a0 beta b c d p4 p2 p0 pm2 pm4) i m j =
    (if 0 = i ∧ 0 = m ∧ 0 = j then a0 else 0) +
    (if 1 = i ∧ 0 = m ∧ 0 = j then b + 2 * p2 else 0) +
    (if 0 = i ∧ 1 = m ∧ 0 = j then c - 2 * beta + p0 else 0) +
    (if 0 = i ∧ 0 = m ∧ 1 = j then d + 2 * pm2 else 0) +
    (if 2 = i ∧ 0 = m ∧ 0 = j then p4 else 0) +
    (if 1 = i ∧ 1 = m ∧ 0 = j then 2 * p2 else 0) +
    (if 1 = i ∧ 0 = m ∧ 1 = j then 4 * beta - 2 * p0 else 0) +
    (if 0 = i ∧ 2 = m ∧ 0 = j then beta + p0 else 0) +
    (if 0 = i ∧ 1 = m ∧ 1 = j then 2 * pm2 else 0) +
    (if 0 = i ∧ 0 = m ∧ 2 = j then pm4 else 0) := by
  rw [pbwCoeff, u2Form]
  simp only [toPBW, mulPBW, scalePBW, iterPBW, mulPBWByE, mulPBWByH, mulPBWByF, mulPBWFh,
    List.append_eq, List.cons_append, List.nil_append, List.append_nil, List.map, List.flatMap,
    List.flatten, coeffOfPBW_cons, coeffOfPBW_nil, mul_one]
  ring_nf
  simp only [ite_self]
  ring

private lemma u2Form_pbwEquiv {K : Type*} [Field K] [CharZero K]
    (x : UExpr K) (h2 : InFiltration 2 x) :
    ∃ a0 beta b c d p4 p2 p0 pm2 pm4 : K,
      pbwEquiv (toPBW x) (toPBW (u2Form a0 beta b c d p4 p2 p0 pm2 pm4)) := by
  let c000 := pbwCoeff x 0 0 0
  let c100 := pbwCoeff x 1 0 0
  let c010 := pbwCoeff x 0 1 0
  let c001 := pbwCoeff x 0 0 1
  let c200 := pbwCoeff x 2 0 0
  let c110 := pbwCoeff x 1 1 0
  let c101 := pbwCoeff x 1 0 1
  let c020 := pbwCoeff x 0 2 0
  let c011 := pbwCoeff x 0 1 1
  let c002 := pbwCoeff x 0 0 2
  let a0 := c000
  let beta := (2 * c020 + c101) / 6
  let p0 := (4 * c020 - c101) / 6
  let p4 := c200
  let p2 := c110 / 2
  let pm2 := c011 / 2
  let pm4 := c002
  let b := c100 - c110
  let c := c010 + 2 * beta - p0
  let d := c001 - c011
  refine ⟨a0, beta, b, c, d, p4, p2, p0, pm2, pm4, fun i m j => ?_⟩
  change pbwCoeff x i m j = pbwCoeff (u2Form a0 beta b c d p4 p2 p0 pm2 pm4) i m j
  rw [pbwCoeff_u2Form]
  by_cases hdeg : i + m + j > 2
  · rw [h2 i m j hdeg]
    have h000 : ¬ (0 = i ∧ 0 = m ∧ 0 = j) := by omega
    have h100 : ¬ (1 = i ∧ 0 = m ∧ 0 = j) := by omega
    have h010 : ¬ (0 = i ∧ 1 = m ∧ 0 = j) := by omega
    have h001 : ¬ (0 = i ∧ 0 = m ∧ 1 = j) := by omega
    have h200 : ¬ (2 = i ∧ 0 = m ∧ 0 = j) := by omega
    have h110 : ¬ (1 = i ∧ 1 = m ∧ 0 = j) := by omega
    have h101 : ¬ (1 = i ∧ 0 = m ∧ 1 = j) := by omega
    have h020 : ¬ (0 = i ∧ 2 = m ∧ 0 = j) := by omega
    have h011 : ¬ (0 = i ∧ 1 = m ∧ 1 = j) := by omega
    have h002 : ¬ (0 = i ∧ 0 = m ∧ 2 = j) := by omega
    simp [h000, h100, h010, h001, h200, h110, h101, h020, h011, h002]
  · have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hi with rfl | rfl | rfl <;> rcases hm with rfl | rfl | rfl <;>
      rcases hj with rfl | rfl | rfl <;>
      first
      | omega
      | (simp only [a0, beta, b, c, d, p4, p2, p0, pm2, pm4,
          c000, c100, c010, c001, c200, c110, c101, c020, c011, c002];
         norm_num; try ring)

private def actB {K : Type*} [CommRing K] (g : SL2 K) (b c d : K) : K :=
  g.a ^ 2 * b - 2 * g.a * g.b * c - g.b ^ 2 * d

private def actC {K : Type*} [CommRing K] (g : SL2 K) (b c d : K) : K :=
  -g.a * g.c * b + (g.a * g.d + g.b * g.c) * c + g.b * g.d * d

private def actD {K : Type*} [CommRing K] (g : SL2 K) (b c d : K) : K :=
  -g.c ^ 2 * b + 2 * g.c * g.d * c + g.d ^ 2 * d

private def actP4 {K : Type*} [CommRing K] (g : SL2 K) (p4 p2 p0 pm2 pm4 : K) : K :=
  g.a ^ 4 * p4 - 4 * g.a ^ 3 * g.b * p2 + 6 * g.a ^ 2 * g.b ^ 2 * p0 +
  4 * g.a * g.b ^ 3 * pm2 + g.b ^ 4 * pm4

private def actP2 {K : Type*} [CommRing K] (g : SL2 K) (p4 p2 p0 pm2 pm4 : K) : K :=
  -g.a ^ 3 * g.c * p4 + (g.a ^ 3 * g.d + 3 * g.a ^ 2 * g.b * g.c) * p2 -
  3 * (g.a ^ 2 * g.b * g.d + g.a * g.b ^ 2 * g.c) * p0 -
  (3 * g.a * g.b ^ 2 * g.d + g.b ^ 3 * g.c) * pm2 - g.b ^ 3 * g.d * pm4

private def actP0 {K : Type*} [CommRing K] (g : SL2 K) (p4 p2 p0 pm2 pm4 : K) : K :=
  g.a ^ 2 * g.c ^ 2 * p4 - 2 * (g.a ^ 2 * g.c * g.d + g.a * g.b * g.c ^ 2) * p2 +
  (g.a ^ 2 * g.d ^ 2 + 4 * g.a * g.b * g.c * g.d + g.b ^ 2 * g.c ^ 2) * p0 +
  2 * (g.a * g.b * g.d ^ 2 + g.b ^ 2 * g.c * g.d) * pm2 + g.b ^ 2 * g.d ^ 2 * pm4

private def actPm2 {K : Type*} [CommRing K] (g : SL2 K) (p4 p2 p0 pm2 pm4 : K) : K :=
  g.a * g.c ^ 3 * p4 - (3 * g.a * g.c ^ 2 * g.d + g.b * g.c ^ 3) * p2 +
  3 * (g.a * g.c * g.d ^ 2 + g.b * g.c ^ 2 * g.d) * p0 +
  (g.a * g.d ^ 3 + 3 * g.b * g.c * g.d ^ 2) * pm2 + g.b * g.d ^ 3 * pm4

private def actPm4 {K : Type*} [CommRing K] (g : SL2 K) (p4 p2 p0 pm2 pm4 : K) : K :=
  g.c ^ 4 * p4 - 4 * g.c ^ 3 * g.d * p2 + 6 * g.c ^ 2 * g.d ^ 2 * p0 +
  4 * g.c * g.d ^ 3 * pm2 + g.d ^ 4 * pm4

private lemma sl2Act_u2Form {K : Type*} [Field K] [CharZero K]
    (g : SL2 K) (b c d p4 p2 p0 pm2 pm4 : K) :
    pbwEquiv (toPBW (sl2Act g (u2Form 0 0 b c d p4 p2 p0 pm2 pm4)))
      (toPBW (u2Form 0 0 (actB g b c d) (actC g b c d) (actD g b c d)
        (actP4 g p4 p2 p0 pm2 pm4) (actP2 g p4 p2 p0 pm2 pm4)
        (actP0 g p4 p2 p0 pm2 pm4) (actPm2 g p4 p2 p0 pm2 pm4)
        (actPm4 g p4 p2 p0 pm2 pm4))) := by
  apply pbwEquiv_of_evalRep_eq
  intro n
  have hEF := rep_comm_EF n K
  have hHE := rep_comm_HE n K
  have hHF := rep_comm_HF n K
  have hFE : matMul (repF n K) (repE n K) =
      matAdd (matMul (repE n K) (repF n K)) (matSmul (-1) (repH n K)) := by
    funext r s; have hrs := congrFun (congrFun hEF r) s
    simp only [matAdd, matSmul] at hrs ⊢; linear_combination -hrs
  have hFH : matMul (repF n K) (repH n K) =
      matAdd (matMul (repH n K) (repF n K)) (matSmul 2 (repF n K)) := by
    funext r s; have hrs := congrFun (congrFun hHF r) s
    simp only [matAdd, matSmul] at hrs ⊢; linear_combination -hrs
  have hdet := g.det_eq
  simp only [sl2Act, u2Form, evalRep, actB, actC, actD, actP4, actP2, actP0, actPm2, actPm4]
  simp only [matAdd_mul, matMul_add, matSmul_mul, matMul_smul, matOne_mul,
    matSmul_add, matSmul_smul, hHE, hFE, hFH]
  funext r s
  simp only [matAdd, matSmul]
  linear_combination
    ((-2 * g.a ^ 2 * p2 + 2 * g.a * g.b * p0 + 2 * g.b ^ 2 * pm2) * repE n K r s
     + (2 * g.a * g.c * p2 - g.a * g.d * p0 - g.b * g.c * p0 - 2 * g.b * g.d * pm2) * repH n K r s
     + (2 * g.c ^ 2 * p2 - 2 * g.c * g.d * p0 - 2 * g.d ^ 2 * pm2) * repF n K r s) * hdet

private lemma u2Form_unstable_of_lower {K : Type*} [Field K] [CharZero K] (d pm2 pm4 : K) :
    IsUnstable (u2Form 0 0 0 0 d 0 0 0 pm2 pm4) := by
  let gId : SL2 K := ⟨1, 0, 0, 1, by ring⟩
  refine ⟨gId, fun i m j hji => ?_⟩
  have heq := sl2Act_u2Form gId 0 0 d 0 0 0 pm2 pm4 i m j
  change pbwCoeff (sl2Act gId (u2Form 0 0 0 0 d 0 0 0 pm2 pm4)) i m j =
    pbwCoeff (u2Form 0 0 (actB gId 0 0 d) (actC gId 0 0 d) (actD gId 0 0 d)
      (actP4 gId 0 0 0 pm2 pm4) (actP2 gId 0 0 0 pm2 pm4) (actP0 gId 0 0 0 pm2 pm4)
      (actPm2 gId 0 0 0 pm2 pm4) (actPm4 gId 0 0 0 pm2 pm4)) i m j at heq
  rw [heq, pbwCoeff_u2Form]
  have h1 : ¬ (0 = i ∧ 0 = m ∧ 1 = j) := by omega
  have h2 : ¬ (0 = i ∧ 1 = m ∧ 1 = j) := by omega
  have h3 : ¬ (0 = i ∧ 0 = m ∧ 2 = j) := by omega
  simp [gId, actB, actC, actP4, actP2, actP0, h1, h2, h3]

private lemma trace_v0_u2Form {K : Type*} [CommRing K]
    (a0 beta b c d p4 p2 p0 pm2 pm4 : K) :
    matTrace (evalRep 0 (u2Form a0 beta b c d p4 p2 p0 pm2 pm4)) = a0 := by
  simp only [matTrace, finSum, evalRep, u2Form, matAdd, matMul, matSmul, matOne,
    repE, repH, repF]
  norm_num

private lemma trace_v1_u2Form {K : Type*} [CommRing K]
    (a0 beta b c d p4 p2 p0 pm2 pm4 : K) :
    matTrace (evalRep 1 (u2Form a0 beta b c d p4 p2 p0 pm2 pm4)) = 2 * (a0 + 3 * beta) := by
  simp only [matTrace, finSum, evalRep, u2Form, matAdd, matMul, matSmul, matOne,
    repE, repH, repF]
  norm_num
  ring

private lemma trace_v1_sq_u2Form {K : Type*} [CommRing K]
    (b c d p4 p2 p0 pm2 pm4 : K) :
    matTrace (matPow (evalRep 1 (u2Form 0 0 b c d p4 p2 p0 pm2 pm4)) 2) =
    2 * (b * d + c ^ 2) := by
  simp only [matTrace, finSum, matPow, matMul, matAdd, matSmul, matOne, evalRep, u2Form,
    repE, repH, repF]
  norm_num
  ring

private def evalU2Mat2 {K : Type*} [CommRing K] (b c d p4 p2 p0 pm2 pm4 : K) : Mat 3 K :=
  fun r s => match r.val, s.val with
    | 0, 0 => 2 * c + 2 * p0
    | 0, 1 => 2 * b + 4 * p2
    | 0, 2 => 4 * p4
    | 1, 0 => d + 2 * pm2
    | 1, 1 => -4 * p0
    | 1, 2 => 2 * b - 4 * p2
    | 2, 0 => pm4
    | 2, 1 => d - 2 * pm2
    | 2, 2 => -2 * c + 2 * p0
    | _, _ => 0

private lemma evalRep2_u2Form {K : Type*} [CommRing K] (b c d p4 p2 p0 pm2 pm4 : K) :
    evalRep 2 (u2Form 0 0 b c d p4 p2 p0 pm2 pm4) = evalU2Mat2 b c d p4 p2 p0 pm2 pm4 := by
  funext ⟨r, hr⟩ ⟨s, hs⟩
  rcases r with _ | _ | _ | r <;> rcases s with _ | _ | _ | s <;>
    first
    | omega
    | (simp [evalU2Mat2, evalRep, u2Form, matAdd, matMul, matSmul, matOne,
        repE, repH, repF, finSum]; try ring)

private def evalU2Mat3 {K : Type*} [CommRing K] (b c d p4 p2 p0 pm2 pm4 : K) : Mat 4 K :=
  fun r s => match r.val, s.val with
    | 0, 0 => 3 * c + 6 * p0
    | 0, 1 => 3 * b + 12 * p2
    | 0, 2 => 12 * p4
    | 0, 3 => 0
    | 1, 0 => d + 4 * pm2
    | 1, 1 => c - 6 * p0
    | 1, 2 => 4 * b
    | 1, 3 => 12 * p4
    | 2, 0 => pm4
    | 2, 1 => d
    | 2, 2 => -c - 6 * p0
    | 2, 3 => 3 * b - 12 * p2
    | 3, 0 => 0
    | 3, 1 => pm4
    | 3, 2 => d - 4 * pm2
    | 3, 3 => -3 * c + 6 * p0
    | _, _ => 0

private lemma finSum_three {K : Type*} [CommRing K] (f : Fin 3 → K) :
    finSum f = f 0 + f 1 + f 2 := by
  simp only [finSum]
  have h0 : (Fin.last 0).castSucc.castSucc = (0 : Fin 3) := rfl
  have h1 : (Fin.last 1).castSucc = (1 : Fin 3) := rfl
  have h2 : Fin.last 2 = (2 : Fin 3) := rfl
  rw [h0, h1, h2]
  ring

private lemma finSum_four {K : Type*} [CommRing K] (f : Fin 4 → K) :
    finSum f = f 0 + f 1 + f 2 + f 3 := by
  simp only [finSum]
  have h0 : (Fin.last 0).castSucc.castSucc.castSucc = (0 : Fin 4) := rfl
  have h1 : (Fin.last 1).castSucc.castSucc = (1 : Fin 4) := rfl
  have h2 : (Fin.last 2).castSucc = (2 : Fin 4) := rfl
  have h3 : Fin.last 3 = (3 : Fin 4) := rfl
  rw [h0, h1, h2, h3]
  ring

private lemma fin3_val_0 : (0 : Fin 3).val = 0 := rfl
private lemma fin3_val_1 : (1 : Fin 3).val = 1 := rfl
private lemma fin3_val_2 : (2 : Fin 3).val = 2 := rfl

private lemma fin4_val_0 : (0 : Fin 4).val = 0 := rfl
private lemma fin4_val_1 : (1 : Fin 4).val = 1 := rfl
private lemma fin4_val_2 : (2 : Fin 4).val = 2 := rfl
private lemma fin4_val_3 : (3 : Fin 4).val = 3 := rfl

private lemma evalRep3_u2Form {K : Type*} [CommRing K] (b c d p4 p2 p0 pm2 pm4 : K) :
    evalRep 3 (u2Form 0 0 b c d p4 p2 p0 pm2 pm4) = evalU2Mat3 b c d p4 p2 p0 pm2 pm4 := by
  funext ⟨r, hr⟩ ⟨s, hs⟩
  rcases r with _ | _ | _ | _ | r <;> rcases s with _ | _ | _ | _ | s <;>
    first
    | omega
    | (simp [evalU2Mat3, evalRep, u2Form, matAdd, matMul, matSmul, matOne,
        repE, repH, repF, finSum_four, fin4_val_3]; try ring)

private lemma matPow_two {d : Nat} {K : Type*} [CommRing K] (M : Mat d K) :
    matPow M 2 = matMul M M := by
  rw [matPow, matPow, matPow, matOne_mul]

private lemma matPow_three {d : Nat} {K : Type*} [CommRing K] (M : Mat d K) :
    matPow M 3 = matMul (matMul M M) M := by
  rw [matPow, matPow_two]

private lemma matPow_four {d : Nat} {K : Type*} [CommRing K] (M : Mat d K) :
    matPow M 4 = matMul (matMul M M) (matMul M M) := by
  rw [matPow, matPow_three, matMul_assoc]

private lemma trace_v2_sq_u2Form {K : Type*} [CommRing K]
    (b c d p4 p2 p0 pm2 pm4 : K) :
    matTrace (matPow (evalRep 2 (u2Form 0 0 b c d p4 p2 p0 pm2 pm4)) 2) =
    8 * (b * d + c ^ 2 + 3 * p0 ^ 2 + 4 * p2 * pm2 + p4 * pm4) := by
  rw [evalRep2_u2Form, matPow_two]
  simp only [matTrace, matMul, finSum_three, evalU2Mat2, fin3_val_0, fin3_val_1, fin3_val_2]
  ring

private lemma trace_v2_cube_u2Form {K : Type*} [CommRing K]
    (b c d p4 p2 p0 pm2 pm4 : K) :
    matTrace (matPow (evalRep 2 (u2Form 0 0 b c d p4 p2 p0 pm2 pm4)) 3) =
    -48 * (p0 ^ 3 + 2 * p0 * p2 * pm2 - p0 * p4 * pm4 + p2 ^ 2 * pm4 + p4 * pm2 ^ 2) +
    12 * (b ^ 2 * pm4 + 4 * b * c * pm2 - 2 * b * d * p0 + 4 * c ^ 2 * p0 +
      4 * c * d * p2 + d ^ 2 * p4) := by
  rw [evalRep2_u2Form, matPow_three]
  simp only [matTrace, matMul, finSum_three, evalU2Mat2, fin3_val_0, fin3_val_1, fin3_val_2]
  ring

private lemma trace_v3_cube_u2Form {K : Type*} [CommRing K]
    (b c d p4 p2 p0 pm2 pm4 : K) :
    matTrace (matPow (evalRep 3 (u2Form 0 0 b c d p4 p2 p0 pm2 pm4)) 3) =
    72 * (b ^ 2 * pm4 + 4 * b * c * pm2 - 2 * b * d * p0 + 4 * c ^ 2 * p0 +
      4 * c * d * p2 + d ^ 2 * p4) := by
  rw [evalRep3_u2Form, matPow_three]
  simp only [matTrace, matMul, finSum_four, evalU2Mat3, fin4_val_0, fin4_val_1, fin4_val_2, fin4_val_3]
  ring

private lemma trace_v3_pow4_subcaseC {K : Type*} [CommRing K] (b pm2 : K) :
    matTrace (matPow (evalRep 3 (u2Form 0 0 b 0 0 0 0 0 pm2 0)) 4) =
    576 * b ^ 2 * pm2 ^ 2 := by
  rw [evalRep3_u2Form, matPow_four]
  simp only [matTrace, matMul, finSum_four, evalU2Mat3, fin4_val_0, fin4_val_1, fin4_val_2, fin4_val_3]
  ring

private lemma u2Form_nilpotent_invariants {K : Type*} [Field K] [CharZero K]
    (b c d p4 p2 p0 pm2 pm4 : K)
    (hnil : IsNilpotent (u2Form 0 0 b c d p4 p2 p0 pm2 pm4)) :
    (b * d + c ^ 2 = 0) ∧
    (3 * p0 ^ 2 + 4 * p2 * pm2 + p4 * pm4 = 0) ∧
    (b ^ 2 * pm4 + 4 * b * c * pm2 - 2 * b * d * p0 + 4 * c ^ 2 * p0 +
      4 * c * d * p2 + d ^ 2 * p4 = 0) ∧
    (p0 ^ 3 + 2 * p0 * p2 * pm2 - p0 * p4 * pm4 + p2 ^ 2 * pm4 + p4 * pm2 ^ 2 = 0) := by
  rcases hnil 1 with ⟨k1, hk1⟩
  rcases hnil 2 with ⟨k2, hk2⟩
  rcases hnil 3 with ⟨k3, hk3⟩
  have h12 := matTrace_pow_eq_zero_of_nilpotent _ k1 2 (by omega) hk1
  have h22 := matTrace_pow_eq_zero_of_nilpotent _ k2 2 (by omega) hk2
  have h23 := matTrace_pow_eq_zero_of_nilpotent _ k2 3 (by omega) hk2
  have h33 := matTrace_pow_eq_zero_of_nilpotent _ k3 3 (by omega) hk3
  rw [trace_v1_sq_u2Form] at h12
  rw [trace_v2_sq_u2Form] at h22
  rw [trace_v2_cube_u2Form] at h23
  rw [trace_v3_cube_u2Form] at h33
  have h2ne : (2 : K) ≠ 0 := by norm_num
  have h8ne : (8 : K) ≠ 0 := by norm_num
  have h72ne : (72 : K) ≠ 0 := by norm_num
  have h48ne : (-48 : K) ≠ 0 := by norm_num
  have hQ : b * d + c ^ 2 = 0 := (mul_eq_zero.mp h12).resolve_left h2ne
  have hI2 : 3 * p0 ^ 2 + 4 * p2 * pm2 + p4 * pm4 = 0 := by
    have h1 := (mul_eq_zero.mp h22).resolve_left h8ne
    linear_combination h1 - hQ
  have hJ : b ^ 2 * pm4 + 4 * b * c * pm2 - 2 * b * d * p0 + 4 * c ^ 2 * p0 +
      4 * c * d * p2 + d ^ 2 * p4 = 0 := (mul_eq_zero.mp h33).resolve_left h72ne
  have hI3 : p0 ^ 3 + 2 * p0 * p2 * pm2 - p0 * p4 * pm4 + p2 ^ 2 * pm4 + p4 * pm2 ^ 2 = 0 := by
    rw [hJ, mul_zero, add_zero] at h23
    exact (mul_eq_zero.mp h23).resolve_left h48ne
  exact ⟨hQ, hI2, hJ, hI3⟩

private lemma v4_nullcone_reduce {K : Type*} [Field K] [CharZero K]
    (p4 p2 p0 pm2 pm4 : K)
    (hI2 : 3 * p0 ^ 2 + 4 * p2 * pm2 + p4 * pm4 = 0)
    (hI3 : p0 ^ 3 + 2 * p0 * p2 * pm2 - p0 * p4 * pm4 + p2 ^ 2 * pm4 + p4 * pm2 ^ 2 = 0) :
    ∃ g : SL2 K,
      actP4 g p4 p2 p0 pm2 pm4 = 0 ∧
      actP2 g p4 p2 p0 pm2 pm4 = 0 ∧
      actP0 g p4 p2 p0 pm2 pm4 = 0 := by
  by_cases hp4 : p4 = 0
  · subst hp4
    by_cases hp2 : p2 = 0
    · subst hp2
      have hp0 : p0 = 0 := by
        have h3p0 : 3 * p0 ^ 2 = 0 := by linear_combination hI2
        have h3ne : (3 : K) ≠ 0 := by norm_num
        exact pow_zero_imp ((mul_eq_zero.mp h3p0).resolve_left h3ne)
      subst hp0
      refine ⟨⟨1, 0, 0, 1, by ring⟩, ?_, ?_, ?_⟩ <;>
        simp [actP4, actP2, actP0]
    · have h2p2 : 2 * p2 ≠ 0 := mul_ne_zero (by norm_num) hp2
      let r : K := -p0 / (2 * p2)
      let g : SL2 K := ⟨r, -1, 1, 0, by ring⟩
      refine ⟨g, ?_, ?_, ?_⟩
      · have hmul : (2 * p2) ^ 4 * actP4 g 0 p2 p0 pm2 pm4 =
            16 * p2 ^ 2 * (p0 ^ 3 + 2 * p0 * p2 * pm2 - p0 * 0 * pm4 + p2 ^ 2 * pm4 + 0 * pm2 ^ 2) := by
          simp only [actP4, g, r]
          field_simp [h2p2]
          ring
        rw [hI3, mul_zero] at hmul
        exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 4 h2p2)
      · have hmul : (2 * p2) ^ 3 * actP2 g 0 p2 p0 pm2 pm4 =
            2 * p2 ^ 2 * (3 * p0 ^ 2 + 4 * p2 * pm2 + 0 * pm4) := by
          simp only [actP2, g, r]
          field_simp [h2p2]
          ring
        rw [hI2, mul_zero] at hmul
        exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 h2p2)
      · simp only [actP0, g, r]
        field_simp [h2p2]
        ring
  · let H : K := p2 ^ 2 - p4 * p0
    by_cases hH : H = 0
    · have hsq : (p2 ^ 3 + p4 ^ 2 * pm2) ^ 2 = 0 := by
        linear_combination (p4 ^ 3) * hI3 +
          (p0 ^ 2 * p4 ^ 2 + p0 * p2 ^ 2 * p4 + p2 ^ 4 + 2 * p2 * p4 ^ 2 * pm2 - p4 ^ 3 * pm4) * hH
      have hcub : p2 ^ 3 + p4 ^ 2 * pm2 = 0 := pow_zero_imp hsq
      let r : K := -p2 / p4
      let g : SL2 K := ⟨r, -1, 1, 0, by ring⟩
      refine ⟨g, ?_, ?_, ?_⟩
      · have hmul : p4 ^ 3 * actP4 g p4 p2 p0 pm2 pm4 = 0 := by
          have h1 : p4 ^ 3 * actP4 g p4 p2 p0 pm2 pm4 =
              p4 ^ 2 * (3 * p0 ^ 2 + 4 * p2 * pm2 + p4 * pm4) - 3 * H ^ 2 := by
            simp only [actP4, g, r, H]
            field_simp [hp4]
            ring
          rw [h1, hI2, hH]; ring
        exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 hp4)
      · have hmul : p4 ^ 2 * actP2 g p4 p2 p0 pm2 pm4 = 0 := by
          have h1 : p4 ^ 2 * actP2 g p4 p2 p0 pm2 pm4 =
              (p2 ^ 3 + p4 ^ 2 * pm2) - 3 * p2 * H := by
            simp only [actP2, g, r, H]
            field_simp [hp4]
            ring
          rw [h1, hcub, hH]; ring
        exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hp4)
      · have hmul : p4 * actP0 g p4 p2 p0 pm2 pm4 = 0 := by
          have h1 : p4 * actP0 g p4 p2 p0 pm2 pm4 = -H := by
            simp only [actP0, g, r, H]
            field_simp [hp4]
            ring
          rw [h1, hH]; ring
        exact (mul_eq_zero.mp hmul).resolve_left hp4
    · have h2H : 2 * H ≠ 0 := mul_ne_zero (by norm_num) hH
      let r : K := (-p4 * pm2 - p2 * p0) / (2 * H)
      let g : SL2 K := ⟨r, -1, 1, 0, by ring⟩
      have hE : p4 * (p0 ^ 3 + 2 * p0 * p2 * pm2 - p0 * p4 * pm4 + p2 ^ 2 * pm4 + p4 * pm2 ^ 2) -
          H * (3 * p0 ^ 2 + 4 * p2 * pm2 + p4 * pm4) = 0 := by
        rw [hI3, hI2]; ring
      refine ⟨g, ?_, ?_, ?_⟩
      · have hmul : p4 * (2 * H) ^ 4 * actP4 g p4 p2 p0 pm2 pm4 = 0 := by
          have h1 : p4 * (2 * H) ^ 4 * actP4 g p4 p2 p0 pm2 pm4 =
              16 * H ^ 4 * (3 * p0 ^ 2 + 4 * p2 * pm2 + p4 * pm4) +
              (-12 * p0 ^ 3 * p4 ^ 3 + 45 * p0 ^ 2 * p2 ^ 2 * p4 ^ 2 - 48 * p0 * p2 ^ 4 * p4 +
                6 * p0 * p2 * p4 ^ 3 * pm2 + 16 * p2 ^ 6 - 4 * p2 ^ 3 * p4 ^ 2 * pm2 +
                p4 ^ 4 * pm2 ^ 2) *
              (p4 * (p0 ^ 3 + 2 * p0 * p2 * pm2 - p0 * p4 * pm4 + p2 ^ 2 * pm4 + p4 * pm2 ^ 2) -
                H * (3 * p0 ^ 2 + 4 * p2 * pm2 + p4 * pm4)) := by
            simp only [actP4, g, r]
            field_simp [h2H]
            simp only [H]
            ring
          rw [h1, hE, hI2]; ring
        exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hp4 (pow_ne_zero 4 h2H))
      · have hmul : (2 * H) ^ 3 * actP2 g p4 p2 p0 pm2 pm4 = 0 := by
          have h1 : (2 * H) ^ 3 * actP2 g p4 p2 p0 pm2 pm4 =
              (3 * p0 * p2 * p4 - 2 * p2 ^ 3 + p4 ^ 2 * pm2) *
              (p4 * (p0 ^ 3 + 2 * p0 * p2 * pm2 - p0 * p4 * pm4 + p2 ^ 2 * pm4 + p4 * pm2 ^ 2) -
                H * (3 * p0 ^ 2 + 4 * p2 * pm2 + p4 * pm4)) := by
            simp only [actP2, g, r]
            field_simp [h2H]
            simp only [H]
            ring
          rw [h1, hE]; ring
        exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 h2H)
      · have hmul : (2 * H) ^ 2 * actP0 g p4 p2 p0 pm2 pm4 = 0 := by
          have h1 : (2 * H) ^ 2 * actP0 g p4 p2 p0 pm2 pm4 =
              p4 * (p4 * (p0 ^ 3 + 2 * p0 * p2 * pm2 - p0 * p4 * pm4 + p2 ^ 2 * pm4 + p4 * pm2 ^ 2) -
                H * (3 * p0 ^ 2 + 4 * p2 * pm2 + p4 * pm4)) := by
            simp only [actP0, g, r]
            field_simp [h2H]
            simp only [H]
            ring
          rw [h1, hE]; ring
        exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 h2H)

private lemma u2Form_reduced_unstable {K : Type*} [Field K] [CharZero K]
    (b c d pm2 pm4 : K)
    (hnil : IsNilpotent (u2Form 0 0 b c d 0 0 0 pm2 pm4)) :
    IsUnstable (u2Form 0 0 b c d 0 0 0 pm2 pm4) := by
  obtain ⟨hQ, _, hJ, _⟩ := u2Form_nilpotent_invariants b c d 0 0 0 pm2 pm4 hnil
  by_cases hpm2 : pm2 = 0
  · subst hpm2
    by_cases hpm4 : pm4 = 0
    · subst hpm4
      by_cases hb : b = 0
      · subst hb
        have hc : c = 0 := by
          have hc2 : c ^ 2 = 0 := by linear_combination hQ
          exact pow_zero_imp hc2
        subst hc
        exact u2Form_unstable_of_lower d 0 0
      · let g2 : SL2 K := ⟨c, b, -1 / b, 0, by field_simp [hb]; ring⟩
        apply isUnstable_of_sl2Act g2
        apply isUnstable_of_pbwEquiv (sl2Act_u2Form g2 b c d 0 0 0 0 0)
        have hB : actB g2 b c d = 0 := by
          simp only [actB, g2]; linear_combination -b * hQ
        have hC : actC g2 b c d = 0 := by
          simp only [actC, g2]; field_simp [hb]; ring
        have hP4 : actP4 g2 0 0 0 0 0 = 0 := by simp [actP4]
        have hP2 : actP2 g2 0 0 0 0 0 = 0 := by simp [actP2]
        have hP0 : actP0 g2 0 0 0 0 0 = 0 := by simp [actP0]
        rw [hB, hC, hP4, hP2, hP0]
        exact u2Form_unstable_of_lower _ _ _
    · have hb2 : b ^ 2 * pm4 = 0 := by linear_combination hJ
      have hb : b = 0 := pow_zero_imp ((mul_eq_zero.mp hb2).resolve_right hpm4)
      subst hb
      have hc : c = 0 := by
        have hc2 : c ^ 2 = 0 := by linear_combination hQ
        exact pow_zero_imp hc2
      subst hc
      exact u2Form_unstable_of_lower d 0 pm4
  · let g3 : SL2 K := ⟨1, 0, -pm4 / (4 * pm2), 1, by ring⟩
    apply isUnstable_of_sl2Act g3
    have heq3 := sl2Act_u2Form g3 b c d 0 0 0 pm2 pm4
    apply isUnstable_of_pbwEquiv heq3
    have hnil3 : IsNilpotent (u2Form 0 0 (actB g3 b c d) (actC g3 b c d) (actD g3 b c d)
        (actP4 g3 0 0 0 pm2 pm4) (actP2 g3 0 0 0 pm2 pm4) (actP0 g3 0 0 0 pm2 pm4)
        (actPm2 g3 0 0 0 pm2 pm4) (actPm4 g3 0 0 0 pm2 pm4)) :=
      isNilpotent_of_pbwEquiv heq3 (isNilpotent_sl2Act g3 hnil)
    have hP4 : actP4 g3 0 0 0 pm2 pm4 = 0 := by simp [actP4, g3]
    have hP2 : actP2 g3 0 0 0 pm2 pm4 = 0 := by simp [actP2, g3]
    have hP0 : actP0 g3 0 0 0 pm2 pm4 = 0 := by simp [actP0, g3]
    have hPm2 : actPm2 g3 0 0 0 pm2 pm4 = pm2 := by simp [actPm2, g3]
    have hPm4 : actPm4 g3 0 0 0 pm2 pm4 = 0 := by
      simp only [actPm4, g3]
      have h4 : (4 : K) * pm2 ≠ 0 := mul_ne_zero (by norm_num) hpm2
      field_simp [h4]
      ring
    rw [hP4, hP2, hP0, hPm2, hPm4] at hnil3 ⊢
    obtain ⟨hQ', _, hJ', _⟩ := u2Form_nilpotent_invariants _ _ _ 0 0 0 pm2 0 hnil3
    have hbc : actB g3 b c d * actC g3 b c d = 0 := by
      have h1 : (4 * pm2) * (actB g3 b c d * actC g3 b c d) = 0 := by linear_combination hJ'
      exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (by norm_num) hpm2)
    by_cases hb' : actB g3 b c d = 0
    · have hc' : actC g3 b c d = 0 := by
        rw [hb', zero_mul, zero_add] at hQ'
        exact pow_zero_imp hQ'
      rw [hb', hc']
      exact u2Form_unstable_of_lower _ _ _
    · have hc' : actC g3 b c d = 0 := (mul_eq_zero.mp hbc).resolve_left hb'
      have hd' : actD g3 b c d = 0 := by
        rw [hc'] at hQ'
        have hbd : actB g3 b c d * actD g3 b c d = 0 := by linear_combination hQ'
        exact (mul_eq_zero.mp hbd).resolve_left hb'
      rw [hc', hd'] at hnil3
      rcases hnil3 3 with ⟨k3, hk3⟩
      have htr4 := matTrace_pow_eq_zero_of_nilpotent _ k3 4 (by omega) hk3
      rw [trace_v3_pow4_subcaseC] at htr4
      have h576 : (576 : K) ≠ 0 := by norm_num
      have h1 := (mul_eq_zero.mp htr4).resolve_right (pow_ne_zero 2 hpm2)
      have h2 := (mul_eq_zero.mp h1).resolve_left h576
      exact False.elim (hb' (pow_zero_imp h2))

private lemma u2_nilpotent_imp_unstable {K : Type*} [Field K] [CharZero K]
    (x : UExpr K) (h2 : InFiltration 2 x) (hnil : IsNilpotent x) :
    IsUnstable x := by
  obtain ⟨a0, beta, b, c, d, p4, p2, p0, pm2, pm4, heq⟩ := u2Form_pbwEquiv x h2
  apply isUnstable_of_pbwEquiv heq
  have hnil0 : IsNilpotent (u2Form a0 beta b c d p4 p2 p0 pm2 pm4) :=
    isNilpotent_of_pbwEquiv heq hnil
  have ha0 : a0 = 0 := by
    rcases hnil0 0 with ⟨k0, hk0⟩
    have htr := matTrace_eq_zero_of_nilpotent _ k0 hk0
    rw [trace_v0_u2Form] at htr
    exact htr
  subst ha0
  have hbeta : beta = 0 := by
    rcases hnil0 1 with ⟨k1, hk1⟩
    have htr := matTrace_eq_zero_of_nilpotent _ k1 hk1
    rw [trace_v1_u2Form] at htr
    have h6 : (6 : K) ≠ 0 := by norm_num
    have h1 : 6 * beta = 0 := by linear_combination htr
    exact (mul_eq_zero.mp h1).resolve_left h6
  subst hbeta
  obtain ⟨_, hI2, _, hI3⟩ := u2Form_nilpotent_invariants b c d p4 p2 p0 pm2 pm4 hnil0
  obtain ⟨g, hp4, hp2, hp0⟩ := v4_nullcone_reduce p4 p2 p0 pm2 pm4 hI2 hI3
  apply isUnstable_of_sl2Act g
  have heqg := sl2Act_u2Form g b c d p4 p2 p0 pm2 pm4
  apply isUnstable_of_pbwEquiv heqg
  have hnilg := isNilpotent_of_pbwEquiv heqg (isNilpotent_sl2Act g hnil0)
  rw [hp4, hp2, hp0] at hnilg ⊢
  exact u2Form_reduced_unstable _ _ _ _ _ hnilg

/-! ## Section 5: U_3 Counterexample (InFiltration 3 and Not Unstable) -/

private lemma u3Counterexample_inFiltration3 {K : Type*} [CommRing K] :
    InFiltration 3 (u3Counterexample (K := K)) := by
  intro i m j hdeg
  have h1 : ¬ (1 = i ∧ 0 = m ∧ 0 = j) := by omega
  have h2 : ¬ (0 = i ∧ 1 = m ∧ 1 = j) := by omega
  have h3 : ¬ (0 = i ∧ 0 = m ∧ 1 = j) := by omega
  have h4 : ¬ (0 = i ∧ 0 = m ∧ 3 = j) := by omega
  simp [pbwCoeff, u3Counterexample, toPBW, mulPBW, scalePBW, iterPBW,
    mulPBWByF, mulPBWFh, coeffOfPBW, h1, h2, h3, h4]

private lemma u3Counterexample_not_unstable {K : Type*} [Field K] [CharZero K] :
    ¬ IsUnstable (u3Counterexample (K := K)) := by
  rintro ⟨g, hneg⟩
  have h300 : pbwCoeff (sl2Act g u3Counterexample) 3 0 0 = 0 := hneg 3 0 0 (by omega)
  have h300_val : pbwCoeff (sl2Act g u3Counterexample) 3 0 0 = 4 * g.b ^ 6 := by
    simp [pbwCoeff, u3Counterexample, sl2Act, toPBW, mulPBW, scalePBW, iterPBW,
      mulPBWByE, mulPBWByH, mulPBWByF, mulPBWFh, coeffOfPBW]
    ring
  rw [h300_val] at h300
  have hb : g.b = 0 := by
    have h4ne : (4 : K) ≠ 0 := by norm_num
    exact pow_zero_imp ((mul_eq_zero.mp h300).resolve_left h4ne)
  have h100 : pbwCoeff (sl2Act g u3Counterexample) 1 0 0 = 0 := hneg 1 0 0 (by omega)
  have h100_val : pbwCoeff (sl2Act g u3Counterexample) 1 0 0 = g.a ^ 2 := by
    simp [pbwCoeff, u3Counterexample, sl2Act, hb, toPBW, mulPBW, scalePBW, iterPBW,
      mulPBWByE, mulPBWByH, mulPBWByF, mulPBWFh, coeffOfPBW]
    ring
  rw [h100_val] at h100
  have ha : g.a = 0 := pow_zero_imp h100
  have hdet := g.det_eq
  rw [ha, hb] at hdet
  norm_num at hdet

end OMA.P_mo_347448

theorem OMA.solution : type_of% @OMA.S_mo_347448.main := by
  intro K _ _
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact OMA.P_mo_347448.unstable_imp_nilpotent x hx
  · intro x hx
    exact ⟨OMA.P_mo_347448.u2_nilpotent_imp_unstable x hx,
      OMA.P_mo_347448.unstable_imp_nilpotent x⟩
  · exact ⟨OMA.P_mo_347448.u3Counterexample_inFiltration3,
      OMA.P_mo_347448.u3Counterexample_isNilpotent,
      OMA.P_mo_347448.u3Counterexample_not_unstable⟩
