import OMAStatements.S_mo_270572

namespace OMA.P_mo_270572

open OMA.S_mo_270572

/-! ### Section 1: `finSum` and Matrix Algebra Toolkit -/

private theorem finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h ⟨k, Nat.lt_succ_self k⟩]

private theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum, ih, Int.add_zero]

private theorem finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum, ih]
    omega

private theorem finSum_sub {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum, ih]
    omega

private theorem finSum_neg {n : Nat} (f : Fin n → Int) :
    finSum (fun i => -(f i)) = -(finSum f) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum, ih]
    omega

private theorem finSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum, ih, Int.mul_add]

private theorem finSum_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum, ih, Int.add_mul]

private theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → Int) :
    finSum (fun i => finSum (fun j => f i j)) =
    finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    exact finSum_zero.symm
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j), ← finSum_add]

private theorem finSum_single {n : Nat} (f : Fin n → Int) (i₀ : Fin n)
    (h : ∀ i : Fin n, i ≠ i₀ → f i = 0) :
    finSum f = f i₀ := by
  induction n with
  | zero => exact Fin.elim0 i₀
  | succ k ih =>
    simp only [finSum]
    cases Decidable.em (i₀.val = k) with
    | inl heq =>
      have hi₀ : i₀ = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext heq
      subst hi₀
      have hzero : finSum (fun i : Fin k => f i.castSucc) = 0 := by
        rw [finSum_congr (g := fun _ => 0) (fun i => h i.castSucc (by
          intro h1; have h2 := congrArg Fin.val h1; simp at h2; omega))]
        exact finSum_zero
      rw [hzero, Int.zero_add]
    | inr hne =>
      have hlt : i₀.val < k := by omega
      let j₀ : Fin k := ⟨i₀.val, hlt⟩
      have hj₀ : j₀.castSucc = i₀ := Fin.ext rfl
      have hlast : f ⟨k, Nat.lt_succ_self k⟩ = 0 := h ⟨k, Nat.lt_succ_self k⟩ (by
        intro h1; have h2 := congrArg Fin.val h1; simp at h2; omega)
      rw [hlast, Int.add_zero]
      have hrec := ih (fun i : Fin k => f i.castSucc) j₀ (fun i hi =>
        h i.castSucc (fun h1 => hi (Fin.ext (by have := congrArg Fin.val h1; simp only [Fin.val_castSucc] at this; exact this))))
      rw [hrec, hj₀]

private theorem finSum_pair {n : Nat} (f : Fin n → Int) (i₁ i₂ : Fin n)
    (hne : i₁ ≠ i₂) (h : ∀ i : Fin n, i ≠ i₁ → i ≠ i₂ → f i = 0) :
    finSum f = f i₁ + f i₂ := by
  let g₁ : Fin n → Int := fun i => if i = i₁ then f i else 0
  let g₂ : Fin n → Int := fun i => if i = i₂ then f i else 0
  have hsplit : ∀ i : Fin n, f i = g₁ i + g₂ i := by
    intro i
    dsimp only [g₁, g₂]
    cases Decidable.em (i = i₁) with
    | inl h1 =>
      subst h1
      simp only [↓reduceIte]
      cases Decidable.em (i = i₂) with
      | inl h2 => exact False.elim (hne h2)
      | inr h2 => simp [h2]
    | inr h1 =>
      simp only [h1, ↓reduceIte, Int.zero_add]
      cases Decidable.em (i = i₂) with
      | inl h2 => simp [h2]
      | inr h2 => simp [h2, h i h1 h2]
  rw [finSum_congr hsplit, finSum_add]
  have s1 : finSum g₁ = f i₁ := by
    rw [finSum_single g₁ i₁ (fun i hi => by simp [g₁, hi])]
    simp [g₁]
  have s2 : finSum g₂ = f i₂ := by
    rw [finSum_single g₂ i₂ (fun i hi => by simp [g₂, hi])]
    simp [g₂]
  rw [s1, s2]

private theorem finSum_triple {n : Nat} (f : Fin n → Int) (i₁ i₂ i₃ : Fin n)
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (h : ∀ i : Fin n, i ≠ i₁ → i ≠ i₂ → i ≠ i₃ → f i = 0) :
    finSum f = f i₁ + f i₂ + f i₃ := by
  let g₁ : Fin n → Int := fun i => if i = i₁ then f i else 0
  let g₂ : Fin n → Int := fun i => if i = i₂ then f i else 0
  let g₃ : Fin n → Int := fun i => if i = i₃ then f i else 0
  have hsplit : ∀ i : Fin n, f i = (g₁ i + g₂ i) + g₃ i := by
    intro i
    dsimp only [g₁, g₂, g₃]
    cases Decidable.em (i = i₁) with
    | inl hi1 =>
      subst hi1
      simp [h12, h13]
    | inr hi1 =>
      cases Decidable.em (i = i₂) with
      | inl hi2 =>
        subst hi2
        simp [hi1, h23]
      | inr hi2 =>
        cases Decidable.em (i = i₃) with
        | inl hi3 =>
          subst hi3
          simp [hi1, hi2]
        | inr hi3 =>
          simp [hi1, hi2, hi3, h i hi1 hi2 hi3]
  rw [finSum_congr hsplit, finSum_add, finSum_add]
  have s1 : finSum g₁ = f i₁ := by
    rw [finSum_single g₁ i₁ (fun i hi => by simp [g₁, hi])]; simp [g₁]
  have s2 : finSum g₂ = f i₂ := by
    rw [finSum_single g₂ i₂ (fun i hi => by simp [g₂, hi])]; simp [g₂]
  have s3 : finSum g₃ = f i₃ := by
    rw [finSum_single g₃ i₃ (fun i hi => by simp [g₃, hi])]; simp [g₃]
  rw [s1, s2, s3]

private theorem finSum_split_add {m n : Nat} (f : Fin (m + n) → Int) :
    finSum f =
      finSum (fun i : Fin m => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)⟩) +
      finSum (fun j : Fin n => f ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩) := by
  induction n with
  | zero =>
    simp only [finSum, Int.add_zero]
    exact finSum_congr (fun _ => rfl)
  | succ k ih =>
    change finSum (fun i : Fin (m + k) => f i.castSucc) + f ⟨m + k, Nat.lt_succ_self (m + k)⟩ = _
    rw [ih (fun i : Fin (m + k) => f i.castSucc)]
    have hrhs :
        finSum (fun j : Fin (k + 1) => f ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩) =
        finSum (fun j : Fin k => f ⟨m + j.val, Nat.lt_trans (Nat.add_lt_add_left j.isLt m) (Nat.lt_succ_self (m + k))⟩) +
        f ⟨m + k, Nat.lt_succ_self (m + k)⟩ := rfl
    have hL : finSum (fun i : Fin m => f (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m k)⟩ : Fin (m + k)).castSucc) =
        finSum (fun i : Fin m => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m (k + 1))⟩) :=
      finSum_congr (fun _ => rfl)
    have hR : finSum (fun j : Fin k => f (⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩ : Fin (m + k)).castSucc) =
        finSum (fun j : Fin k => f ⟨m + j.val, Nat.lt_trans (Nat.add_lt_add_left j.isLt m) (Nat.lt_succ_self (m + k))⟩) :=
      finSum_congr (fun _ => rfl)
    rw [hrhs, hL, hR]
    omega

private theorem finSum_cast {m n : Nat} (h : m = n) (f : Fin n → Int) :
    finSum (fun i : Fin m => f ⟨i.val, h ▸ i.isLt⟩) = finSum f := by
  subst h
  exact finSum_congr (fun _ => rfl)

/-- Half-turn involution `k ↦ (k + r) mod (2r)` on `Fin (2r)`. -/
private def shiftHalf (r : Nat) (k : Fin (2 * r)) : Fin (2 * r) :=
  if h : k.val < r then
    ⟨k.val + r, by omega⟩
  else
    ⟨k.val - r, by omega⟩

private theorem shiftHalf_invol (r : Nat) (k : Fin (2 * r)) :
    shiftHalf r (shiftHalf r k) = k := by
  apply Fin.ext
  unfold shiftHalf
  by_cases h : k.val < r
  · simp only [h, ↓reduceDIte]
    have h2 : ¬ (k.val + r < r) := by omega
    simp only [h2, ↓reduceDIte]
    omega
  · simp only [h, ↓reduceDIte]
    have h2 : k.val - r < r := by omega
    simp only [h2, ↓reduceDIte]
    omega

private theorem finSum_shiftHalf (r : Nat) (f : Fin (2 * r) → Int) :
    finSum (fun k : Fin (2 * r) => f (shiftHalf r k)) = finSum f := by
  have heq : r + r = 2 * r := by omega
  rw [← finSum_cast heq f, ← finSum_cast heq (fun k => f (shiftHalf r k))]
  rw [finSum_split_add, finSum_split_add, Int.add_comm]
  congr 1
  · apply finSum_congr
    intro i
    dsimp only [shiftHalf]
    have hge : ¬ (r + i.val < r) := by omega
    simp only [hge, ↓reduceDIte]
    congr 1
    apply Fin.ext
    dsimp only
    omega
  · apply finSum_congr
    intro j
    dsimp only [shiftHalf]
    have hlt : j.val < r := j.isLt
    simp only [hlt, ↓reduceDIte]
    congr 1
    apply Fin.ext
    dsimp only
    omega

private theorem matMul_assoc {n : Nat} (A B C : Mat n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  unfold matMul
  have hl : finSum (fun k => finSum (fun l => A i l * B l k) * C k j) =
      finSum (fun k => finSum (fun l => A i l * B l k * C k j)) := by
    apply finSum_congr
    intro k
    exact (finSum_mul_right _ _).symm
  have hr : finSum (fun l => A i l * finSum (fun k => B l k * C k j)) =
      finSum (fun l => finSum (fun k => A i l * (B l k * C k j))) := by
    apply finSum_congr
    intro l
    exact (finSum_mul_left _ _).symm
  rw [hl, hr, finSum_comm]
  apply finSum_congr
  intro l
  apply finSum_congr
  intro k
  exact Int.mul_assoc _ _ _

private theorem matTrans_trans {n : Nat} (A : Mat n) : matTrans (matTrans A) = A := rfl

private theorem matTrans_mul {n : Nat} (A B : Mat n) :
    matTrans (matMul A B) = matMul (matTrans B) (matTrans A) := by
  funext i j
  unfold matTrans matMul
  apply finSum_congr
  intro k
  exact Int.mul_comm _ _

private theorem matTrace_trans {n : Nat} (A : Mat n) : matTrace (matTrans A) = matTrace A := rfl

private theorem matTrace_neg {n : Nat} (A : Mat n) : matTrace (matNeg A) = -(matTrace A) :=
  finSum_neg _

private theorem matTrace_mul_comm {n : Nat} (A B : Mat n) :
    matTrace (matMul A B) = matTrace (matMul B A) := by
  unfold matTrace matMul
  rw [finSum_comm]
  apply finSum_congr
  intro k
  apply finSum_congr
  intro i
  exact Int.mul_comm _ _

private theorem matMul_neg_left {n : Nat} (A B : Mat n) :
    matMul (matNeg A) B = matNeg (matMul A B) := by
  funext i j
  unfold matMul matNeg
  rw [← finSum_neg]
  apply finSum_congr
  intro k
  exact Int.neg_mul _ _

private theorem matMul_neg_right {n : Nat} (A B : Mat n) :
    matMul A (matNeg B) = matNeg (matMul A B) := by
  funext i j
  unfold matMul matNeg
  rw [← finSum_neg]
  apply finSum_congr
  intro k
  exact Int.mul_neg _ _

private theorem matNeg_neg {n : Nat} (A : Mat n) : matNeg (matNeg A) = A := by
  funext i j
  exact Int.neg_neg (A i j)

private theorem matTrans_neg {n : Nat} (A : Mat n) : matTrans (matNeg A) = matNeg (matTrans A) := rfl

private theorem matMul_sub_left {n : Nat} (A B C : Mat n) :
    matMul (matSub A B) C = matSub (matMul A C) (matMul B C) := by
  funext i j
  unfold matMul matSub
  rw [← finSum_sub]
  apply finSum_congr
  intro k
  exact Int.sub_mul _ _ _

private theorem matMul_sub_right {n : Nat} (A B C : Mat n) :
    matMul A (matSub B C) = matSub (matMul A B) (matMul A C) := by
  funext i j
  unfold matMul matSub
  rw [← finSum_sub]
  apply finSum_congr
  intro k
  exact Int.mul_sub _ _ _

private theorem matTrans_sub {n : Nat} (A B : Mat n) :
    matTrans (matSub A B) = matSub (matTrans A) (matTrans B) := rfl

private theorem matNeg_sub {n : Nat} (A B : Mat n) :
    matNeg (matSub A B) = matSub B A := by
  funext i j
  unfold matNeg matSub
  omega

private theorem matMul_scale_left {n : Nat} (c : Int) (A B : Mat n) :
    matMul (matScale c A) B = matScale c (matMul A B) := by
  funext i j
  unfold matMul matScale
  rw [← finSum_mul_left]
  apply finSum_congr
  intro k
  exact Int.mul_assoc _ _ _

private theorem matMul_scale_right {n : Nat} (c : Int) (A B : Mat n) :
    matMul A (matScale c B) = matScale c (matMul A B) := by
  funext i j
  unfold matMul matScale
  rw [← finSum_mul_left]
  apply finSum_congr
  intro k
  rw [← Int.mul_assoc, Int.mul_comm (A i k) c, Int.mul_assoc]

private theorem matTrace_scale {n : Nat} (c : Int) (A : Mat n) :
    matTrace (matScale c A) = c * matTrace A :=
  finSum_mul_left c _

/-! ### Section 2: Part 1 — Matrix & Loop Involutions `σ`, `τ` and 2-Cocycle Invariance -/

private theorem sympJ_trans (r : Nat) : matTrans (sympJ r) = matNeg (sympJ r) := by
  funext i j
  unfold matTrans matNeg sympJ
  have hi := i.isLt
  have hj := j.isLt
  split_ifs <;> omega

private theorem sympJ_mul_sympJ_mul {r : Nat} (A : Mat (2 * r)) :
    matMul (matMul (sympJ r) (sympJ r)) A = matNeg A := by
  funext i j
  unfold matMul matNeg
  have hsq : ∀ k : Fin (2 * r),
      finSum (fun l : Fin (2 * r) => sympJ r i l * sympJ r l k) =
      if k = i then -1 else 0 := by
    intro k
    let l₀ : Fin (2 * r) := ⟨2 * r - 1 - i.val, by omega⟩
    rw [finSum_single _ l₀]
    · unfold sympJ
      cases Decidable.em (i.val < r) with
      | inl hi =>
        have hl0_ge : ¬ (l₀.val < r) := by dsimp [l₀]; omega
        have hl0_eq : l₀.val ≥ r ∧ i.val + (l₀.val - r) + 1 = r := by dsimp [l₀]; omega
        simp only [hi, hl0_ge, hl0_eq, ↓reduceIte]
        cases Decidable.em (k = i) with
        | inl hki =>
          subst hki
          have hk_eq : k.val < r ∧ (l₀.val - r) + k.val + 1 = r := by dsimp [l₀]; omega
          simp [hk_eq]
        | inr hki =>
          have hk_ne : ¬ (k.val < r ∧ (l₀.val - r) + k.val + 1 = r) := by
            intro hc
            apply hki
            apply Fin.ext
            dsimp [l₀] at hc
            omega
          simp [hki, hk_ne]
      | inr hi =>
        have hl0_lt : l₀.val < r := by dsimp [l₀]; omega
        have hl0_eq : l₀.val < r ∧ (i.val - r) + l₀.val + 1 = r := by dsimp [l₀]; omega
        simp only [hi, hl0_lt, hl0_eq, ↓reduceIte]
        cases Decidable.em (k = i) with
        | inl hki =>
          subst hki
          have hk_eq : k.val ≥ r ∧ l₀.val + (k.val - r) + 1 = r := by dsimp [l₀]; omega
          simp [hk_eq]
        | inr hki =>
          have hk_ne : ¬ (k.val ≥ r ∧ l₀.val + (k.val - r) + 1 = r) := by
            intro hc
            apply hki
            apply Fin.ext
            dsimp [l₀] at hc
            omega
          simp [hki, hk_ne]
    · intro l hl
      have h0 : sympJ r i l = 0 := by
        unfold sympJ
        cases Decidable.em (i.val < r) with
        | inl hi =>
          simp only [hi, ↓reduceIte]
          have hc : ¬ (l.val ≥ r ∧ i.val + (l.val - r) + 1 = r) := by
            intro h1; apply hl; apply Fin.ext; dsimp [l₀]; omega
          simp [hc]
        | inr hi =>
          simp only [hi, ↓reduceIte]
          have hc : ¬ (l.val < r ∧ (i.val - r) + l.val + 1 = r) := by
            intro h1; apply hl; apply Fin.ext; dsimp [l₀]; omega
          simp [hc]
      rw [h0, Int.zero_mul]
  rw [finSum_congr (fun k => congrArg (fun x => x * A k j) (hsq k))]
  rw [finSum_single _ i (fun k hk => by simp [hk])]
  simp

private theorem mul_sympJ_mul_sympJ {r : Nat} (A : Mat (2 * r)) :
    matMul A (matMul (sympJ r) (sympJ r)) = matNeg A := by
  have h1 := congrArg matTrans (sympJ_mul_sympJ_mul (matTrans A))
  rw [matTrans_mul, matTrans_mul, matTrans_trans, sympJ_trans, matTrans_neg, matTrans_trans] at h1
  simp only [matMul_neg_left, matMul_neg_right, matNeg_neg] at h1
  exact h1

private theorem sigma0_invol (r : Nat) (A : Mat (2 * r)) : sigma0 r (sigma0 r A) = A := by
  unfold sigma0
  rw [matTrans_neg, matTrans_trans, matNeg_neg]

private theorem tau0_invol (r : Nat) (A : Mat (2 * r)) : tau0 r (tau0 r A) = A := by
  unfold tau0
  rw [matTrans_mul, matTrans_mul, matTrans_trans, sympJ_trans]
  simp only [matMul_neg_left, matMul_neg_right, matNeg_neg]
  rw [← matMul_assoc (sympJ r), sympJ_mul_sympJ_mul,
      matMul_neg_left, matMul_assoc, mul_sympJ_mul_sympJ, matNeg_neg]

private theorem sigma0_bracket (r : Nat) (A B : Mat (2 * r)) :
    sigma0 r (matBracket A B) = matBracket (sigma0 r A) (sigma0 r B) := by
  unfold sigma0 matBracket
  rw [matTrans_sub, matTrans_mul, matTrans_mul, matNeg_sub,
      matMul_neg_left, matMul_neg_right, matNeg_neg,
      matMul_neg_left, matMul_neg_right, matNeg_neg]

private theorem tau0_bracket (r : Nat) (A B : Mat (2 * r)) :
    tau0 r (matBracket A B) = matBracket (tau0 r A) (tau0 r B) := by
  unfold tau0 matBracket
  rw [matTrans_sub, matTrans_mul, matTrans_mul, matMul_sub_right, matMul_sub_left]
  have hprod : ∀ X Y : Mat (2 * r),
      matMul (matMul (matMul (sympJ r) (matTrans X)) (sympJ r))
             (matMul (matMul (sympJ r) (matTrans Y)) (sympJ r)) =
      matNeg (matMul (matMul (sympJ r) (matMul (matTrans X) (matTrans Y))) (sympJ r)) := by
    intro X Y
    calc
      matMul (matMul (matMul (sympJ r) (matTrans X)) (sympJ r))
             (matMul (matMul (sympJ r) (matTrans Y)) (sympJ r))
        = matMul (matMul (matMul (sympJ r) (matTrans X))
            (matMul (matMul (sympJ r) (sympJ r)) (matTrans Y))) (sympJ r) := by
            rw [← matMul_assoc, matMul_assoc (matMul (sympJ r) (matTrans X)),
                ← matMul_assoc (sympJ r) (sympJ r)]
      _ = matMul (matMul (matMul (sympJ r) (matTrans X)) (matNeg (matTrans Y))) (sympJ r) := by
            rw [sympJ_mul_sympJ_mul]
      _ = matNeg (matMul (matMul (sympJ r) (matMul (matTrans X) (matTrans Y))) (sympJ r)) := by
            rw [matMul_neg_right, matMul_neg_left, matMul_assoc (sympJ r)]
  rw [hprod A B, hprod B A]
  funext i j
  unfold matSub matNeg
  omega

private theorem matTrace_sigma0 (r : Nat) (A : Mat (2 * r)) :
    matTrace (sigma0 r A) = -(matTrace A) := by
  unfold sigma0
  rw [matTrace_neg, matTrace_trans]

private theorem matTrace_tau0 (r : Nat) (A : Mat (2 * r)) :
    matTrace (tau0 r A) = -(matTrace A) := by
  unfold tau0
  rw [matTrace_mul_comm, ← matMul_assoc, sympJ_mul_sympJ_mul, matTrace_neg, matTrace_trans]

private theorem matTrace_sigma0_mul (r : Nat) (A B : Mat (2 * r)) :
    matTrace (matMul (sigma0 r A) (sigma0 r B)) = matTrace (matMul A B) := by
  unfold sigma0
  rw [matMul_neg_left, matMul_neg_right, matNeg_neg, ← matTrans_mul, matTrace_trans,
      matTrace_mul_comm]

private theorem matTrace_tau0_mul (r : Nat) (A B : Mat (2 * r)) :
    matTrace (matMul (tau0 r A) (tau0 r B)) = matTrace (matMul A B) := by
  unfold tau0
  calc
    matTrace (matMul (matMul (matMul (sympJ r) (matTrans A)) (sympJ r))
                     (matMul (matMul (sympJ r) (matTrans B)) (sympJ r)))
      = matTrace (matMul (matMul (matMul (sympJ r) (matTrans A))
          (matMul (matMul (sympJ r) (sympJ r)) (matTrans B))) (sympJ r)) := by
          rw [← matMul_assoc, matMul_assoc (matMul (sympJ r) (matTrans A)),
              ← matMul_assoc (sympJ r) (sympJ r)]
    _ = matTrace (matMul (matNeg (matMul (matMul (sympJ r) (matTrans A)) (matTrans B))) (sympJ r)) := by
          rw [sympJ_mul_sympJ_mul, matMul_neg_right]
    _ = matTrace (matMul (sympJ r) (matNeg (matMul (matMul (sympJ r) (matTrans A)) (matTrans B)))) := by
          rw [matTrace_mul_comm]
    _ = matTrace (matNeg (matMul (matMul (matMul (sympJ r) (sympJ r)) (matTrans A)) (matTrans B))) := by
          rw [matMul_neg_right, ← matMul_assoc (sympJ r), ← matMul_assoc (sympJ r)]
    _ = matTrace (matMul (matTrans A) (matTrans B)) := by
          rw [sympJ_mul_sympJ_mul, matMul_neg_left, matNeg_neg]
    _ = matTrace (matMul A B) := by
          rw [← matTrans_mul, matTrace_trans, matTrace_mul_comm]

private theorem paritySign_mul_self (k : Int) : paritySign k * paritySign k = 1 := by
  unfold paritySign
  cases Decidable.em (k % 2 = 0) with
  | inl h => simp [h]
  | inr h => simp [h]

private theorem paritySign_neg (k : Int) : paritySign (-k) = paritySign k := by
  unfold paritySign
  have h : (-k) % 2 = 0 ↔ k % 2 = 0 := by omega
  cases Decidable.em (k % 2 = 0) with
  | inl hk => simp only [hk, h.mpr hk, ↓reduceIte]
  | inr hk =>
    have hnk : ¬ ((-k) % 2 = 0) := fun hn => hk (h.mp hn)
    simp only [hk, hnk, ↓reduceIte]

private theorem matScale_scale {n : Nat} (c d : Int) (A : Mat n) :
    matScale c (matScale d A) = matScale (c * d) A := by
  funext i j
  unfold matScale
  exact (Int.mul_assoc c d (A i j)).symm

private theorem matScale_one {n : Nat} (A : Mat n) : matScale 1 A = A := by
  funext i j
  unfold matScale
  exact Int.one_mul (A i j)

private theorem sigma0_scale (r : Nat) (c : Int) (A : Mat (2 * r)) :
    sigma0 r (matScale c A) = matScale c (sigma0 r A) := by
  funext i j
  unfold sigma0 matNeg matTrans matScale
  exact (Int.mul_neg c (A j i)).symm

private theorem tau0_scale (r : Nat) (c : Int) (A : Mat (2 * r)) :
    tau0 r (matScale c A) = matScale c (tau0 r A) := by
  unfold tau0
  have ht : matTrans (matScale c A) = matScale c (matTrans A) := rfl
  rw [ht, matMul_scale_right, matMul_scale_left]

private theorem sigmaLoop_invol (r : Nat) (P : LaurentPoly (2 * r)) :
    sigmaLoop r (sigmaLoop r P) = P := by
  induction P with
  | nil => rfl
  | cons p ps ih =>
    simp only [sigmaLoop, List.map_cons] at ih ⊢
    rw [ih, sigma0_scale, sigma0_invol, matScale_scale, paritySign_mul_self, matScale_one]

private theorem tauLoop_invol (r : Nat) (P : LaurentPoly (2 * r)) :
    tauLoop r (tauLoop r P) = P := by
  induction P with
  | nil => rfl
  | cons p ps ih =>
    simp only [tauLoop, List.map_cons] at ih ⊢
    rw [ih, tau0_scale, tau0_invol, matScale_scale, paritySign_mul_self, matScale_one]

private theorem cocycleTerm_pres {r : Nat} (f : Mat (2 * r) → Mat (2 * r))
    (hf : ∀ A B, matTrace (matMul (f A) (f B)) = matTrace (matMul A B))
    (p : Int × Mat (2 * r)) (Q : LaurentPoly (2 * r)) :
    cocycleTerm (p.1, matScale (paritySign p.1) (f p.2))
      (Q.map (fun term => (term.1, matScale (paritySign term.1) (f term.2)))) =
    cocycleTerm p Q := by
  induction Q with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons, cocycleTerm, ih]
    congr 1
    cases Decidable.em (p.1 + q.1 = 0) with
    | inl h0 =>
      simp only [h0, ↓reduceIte]
      have hq : q.1 = -p.1 := by omega
      rw [hq, paritySign_neg, matMul_scale_left, matMul_scale_right,
          matScale_scale, paritySign_mul_self, matScale_one, hf]
    | inr h0 =>
      simp [h0]

private theorem affineCocycle_pres {r : Nat} (f : Mat (2 * r) → Mat (2 * r))
    (hf : ∀ A B, matTrace (matMul (f A) (f B)) = matTrace (matMul A B))
    (P Q : LaurentPoly (2 * r)) :
    affineCocycle
      (P.map (fun term => (term.1, matScale (paritySign term.1) (f term.2))))
      (Q.map (fun term => (term.1, matScale (paritySign term.1) (f term.2)))) =
    affineCocycle P Q := by
  induction P with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, affineCocycle, ih, cocycleTerm_pres f hf]

theorem part1 (r : Nat) (_hr : r ≥ 1) :
    (∀ A : Mat (2 * r), sigma0 r (sigma0 r A) = A ∧ tau0 r (tau0 r A) = A) ∧
    (∀ A B : Mat (2 * r),
      sigma0 r (matBracket A B) = matBracket (sigma0 r A) (sigma0 r B) ∧
      tau0 r (matBracket A B) = matBracket (tau0 r A) (tau0 r B)) ∧
    (∀ A : Mat (2 * r), matTrace A = 0 →
      matTrace (sigma0 r A) = 0 ∧ matTrace (tau0 r A) = 0) ∧
    (∀ A B : Mat (2 * r),
      matTrace (matMul (sigma0 r A) (sigma0 r B)) = matTrace (matMul A B) ∧
      matTrace (matMul (tau0 r A) (tau0 r B)) = matTrace (matMul A B)) ∧
    (∀ P : LaurentPoly (2 * r),
      sigmaLoop r (sigmaLoop r P) = P ∧ tauLoop r (tauLoop r P) = P) ∧
    (∀ P Q : LaurentPoly (2 * r),
      affineCocycle (sigmaLoop r P) (sigmaLoop r Q) = affineCocycle P Q ∧
      affineCocycle (tauLoop r P) (tauLoop r Q) = affineCocycle P Q) := by
  refine ⟨fun A => ⟨sigma0_invol r A, tau0_invol r A⟩,
    fun A B => ⟨sigma0_bracket r A B, tau0_bracket r A B⟩,
    fun A hA => ⟨by rw [matTrace_sigma0, hA]; rfl, by rw [matTrace_tau0, hA]; rfl⟩,
    fun A B => ⟨matTrace_sigma0_mul r A B, matTrace_tau0_mul r A B⟩,
    fun P => ⟨sigmaLoop_invol r P, tauLoop_invol r P⟩,
    fun P Q => ⟨affineCocycle_pres (sigma0 r) (matTrace_sigma0_mul r) P Q,
                affineCocycle_pres (tau0 r) (matTrace_tau0_mul r) P Q⟩⟩

/-! ### Section 3: Part 2 — Exact Twisted Affine Cartan Matrix Pairing -/

private theorem mod_two_mul_succ (r a : Nat) (ha : a < 2 * r) :
    (a + 1) % (2 * r) = if a + 1 < 2 * r then a + 1 else 0 := by
  cases Decidable.em (a + 1 < 2 * r) with
  | inl h =>
    simp only [h, ↓reduceIte]
    exact Nat.mod_eq_of_lt h
  | inr h =>
    simp only [h, ↓reduceIte]
    have heq : a + 1 = 2 * r := by omega
    rw [heq, Nat.mod_self]

private theorem untwistedCartan_eval (r : Nat) (hr : r ≥ 2) (a b : Fin (2 * r)) :
    untwistedCartan r a b =
    if a.val = b.val then 2
    else if (a.val + 1 = b.val) ∨ (b.val + 1 = a.val) ∨
            (a.val = 0 ∧ b.val = 2 * r - 1) ∨ (b.val = 0 ∧ a.val = 2 * r - 1) then -1
    else 0 := by
  unfold untwistedCartan
  rw [mod_two_mul_succ r a.val a.isLt, mod_two_mul_succ r b.val b.isLt]
  have ha := a.isLt
  have hb := b.isLt
  split_ifs <;> omega

private theorem untwistedCartan_shiftHalf (r : Nat) (hr : r ≥ 2) (k l : Fin (2 * r)) :
    untwistedCartan r (shiftHalf r k) (shiftHalf r l) = untwistedCartan r k l := by
  rw [untwistedCartan_eval r hr, untwistedCartan_eval r hr]
  unfold shiftHalf
  have hkLt := k.isLt
  have hlLt := l.isLt
  have hsk : (if h : k.val < r then (⟨k.val + r, by omega⟩ : Fin (2 * r)) else ⟨k.val - r, by omega⟩).val =
      if k.val < r then k.val + r else k.val - r := by
    by_cases h : k.val < r <;> simp [h]
  have hsl : (if h : l.val < r then (⟨l.val + r, by omega⟩ : Fin (2 * r)) else ⟨l.val - r, by omega⟩).val =
      if l.val < r then l.val + r else l.val - r := by
    by_cases h : l.val < r <;> simp [h]
  rw [hsk, hsl]
  split_ifs <;> omega

private theorem corootEmbSigma_shiftHalf (r : Nat) (hr : r ≥ 2)
    (i : Fin (r + 1)) (k : Fin (2 * r)) :
    corootEmbSigma r i (shiftHalf r k) = corootEmbTau r i k := by
  unfold corootEmbSigma corootEmbTau shiftHalf
  have hiLt := i.isLt
  have hkLt := k.isLt
  have hsk : (if h : k.val < r then (⟨k.val + r, by omega⟩ : Fin (2 * r)) else ⟨k.val - r, by omega⟩).val =
      if k.val < r then k.val + r else k.val - r := by
    by_cases h : k.val < r <;> simp [h]
  rw [hsk]
  split_ifs <;> omega

private theorem rootResSigma_shiftHalf (r : Nat) (hr : r ≥ 2)
    (j : Fin (r + 1)) (l : Fin (2 * r)) :
    rootResSigma r j (shiftHalf r l) = rootResTau r j l := by
  unfold rootResSigma rootResTau shiftHalf
  have hjLt := j.isLt
  have hlLt := l.isLt
  have hsl : (if h : l.val < r then (⟨l.val + r, by omega⟩ : Fin (2 * r)) else ⟨l.val - r, by omega⟩).val =
      if l.val < r then l.val + r else l.val - r := by
    by_cases h : l.val < r <;> simp [h]
  rw [hsl]
  split_ifs <;> omega

private theorem pairedCartan_sigma_eq_tau (r : Nat) (hr : r ≥ 2) (i j : Fin (r + 1)) :
    pairedCartan r (corootEmbSigma r) (rootResSigma r) i j =
    pairedCartan r (corootEmbTau r) (rootResTau r) i j := by
  unfold pairedCartan
  rw [← finSum_shiftHalf r]
  apply finSum_congr
  intro k
  rw [corootEmbSigma_shiftHalf r hr i k]
  congr 1
  rw [← finSum_shiftHalf r]
  apply finSum_congr
  intro l
  rw [untwistedCartan_shiftHalf r hr k l, rootResSigma_shiftHalf r hr j l]

private theorem inner_rootResTau (r : Nat) (hr : r ≥ 2) (k : Fin (2 * r)) (j : Fin (r + 1)) :
    finSum (fun l : Fin (2 * r) => untwistedCartan r k l * rootResTau r j l) =
    if j.val = 0 then
      untwistedCartan r k ⟨0, by omega⟩ + untwistedCartan r k ⟨1, by omega⟩
    else
      untwistedCartan r k ⟨j.val, by omega⟩ := by
  cases Decidable.em (j.val = 0) with
  | inl hj0 =>
    simp only [hj0, ↓reduceIte]
    rw [finSum_pair _ ⟨0, by omega⟩ ⟨1, by omega⟩ (by intro h; have := congrArg Fin.val h; simp at this)]
    · simp [rootResTau, hj0]
    · intro l hl0 hl1
      have hne0 : l.val ≠ 0 := fun h => hl0 (Fin.ext h)
      have hne1 : l.val ≠ 1 := fun h => hl1 (Fin.ext h)
      simp [rootResTau, hj0, hne0, hne1]
  | inr hj0 =>
    simp only [hj0, ↓reduceIte]
    rw [finSum_single _ ⟨j.val, by omega⟩]
    · simp [rootResTau, hj0]
    · intro l hlj
      have hne : l.val ≠ j.val := fun h => hlj (Fin.ext h)
      simp [rootResTau, hj0, hne]

private theorem uCartan_of_val (r : Nat) (hr : r ≥ 2) (a b : Fin (2 * r)) :
    untwistedCartan r a b =
    if a.val = b.val then 2
    else if a.val + 1 = b.val then -1
    else if b.val + 1 = a.val then -1
    else if a.val = 0 then (if b.val = 2 * r - 1 then -1 else 0)
    else if b.val = 0 then (if a.val = 2 * r - 1 then -1 else 0)
    else 0 := by
  rw [untwistedCartan_eval r hr]
  split_ifs with h1 h2 <;> try omega

private theorem twistedCartan_rge3_zero (r : Nat) (hr : r ≥ 3) (i j : Fin (r + 1)) (hi : i.val = 0) :
    twistedCartan r i j =
    if j.val = 0 then 2 else if j.val = 2 then -1 else 0 := by
  have hr2 : r ≠ 2 := by omega
  unfold twistedCartan
  rw [hi, if_neg hr2]
  cases Decidable.em (j.val = 0) with
  | inl hj0 =>
    rw [hj0, if_pos rfl, if_pos rfl]
  | inr hj0 =>
    have h0j : ¬ (0 = j.val) := fun h => hj0 h.symm
    rw [if_neg h0j, if_neg hj0]
    cases Decidable.em (j.val = 2) with
    | inl hj2 =>
      have h1 : (0 = 0 ∧ j.val = 2) ∨ (0 = 1 ∧ j.val = 2) := Or.inl ⟨rfl, hj2⟩
      rw [if_pos h1, if_pos hj2]
    | inr hj2 =>
      have h1 : ¬ ((0 = 0 ∧ j.val = 2) ∨ (0 = 1 ∧ j.val = 2)) := by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> omega
      have h2 : ¬ ((0 = 2 ∧ j.val = 0) ∨ (0 = 2 ∧ j.val = 1)) := by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega
      have h3 : ¬ (0 = r - 1 ∧ j.val = r) := by rintro ⟨h, _⟩; omega
      have h4 : ¬ (0 = r ∧ j.val = r - 1) := by rintro ⟨h, _⟩; omega
      have h5 : ¬ (2 ≤ 0 ∧ 0 ≤ r - 1 ∧ 2 ≤ j.val ∧ j.val ≤ r - 1 ∧ (0 + 1 = j.val ∨ j.val + 1 = 0)) := by
        rintro ⟨h, _⟩; omega
      rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg hj2]

private theorem twistedCartan_rge3_one (r : Nat) (hr : r ≥ 3) (i j : Fin (r + 1)) (hi : i.val = 1) :
    twistedCartan r i j =
    if j.val = 1 then 2 else if j.val = 2 then -1 else 0 := by
  have hr2 : r ≠ 2 := by omega
  unfold twistedCartan
  rw [hi, if_neg hr2]
  cases Decidable.em (j.val = 1) with
  | inl hj1 =>
    rw [hj1, if_pos rfl, if_pos rfl]
  | inr hj1 =>
    have h1j : ¬ (1 = j.val) := fun h => hj1 h.symm
    rw [if_neg h1j, if_neg hj1]
    cases Decidable.em (j.val = 2) with
    | inl hj2 =>
      have h1 : (1 = 0 ∧ j.val = 2) ∨ (1 = 1 ∧ j.val = 2) := Or.inr ⟨rfl, hj2⟩
      rw [if_pos h1, if_pos hj2]
    | inr hj2 =>
      have h1 : ¬ ((1 = 0 ∧ j.val = 2) ∨ (1 = 1 ∧ j.val = 2)) := by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> omega
      have h2 : ¬ ((1 = 2 ∧ j.val = 0) ∨ (1 = 2 ∧ j.val = 1)) := by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega
      have h3 : ¬ (1 = r - 1 ∧ j.val = r) := by rintro ⟨h, _⟩; omega
      have h4 : ¬ (1 = r ∧ j.val = r - 1) := by rintro ⟨h, _⟩; omega
      have h5 : ¬ (2 ≤ 1 ∧ 1 ≤ r - 1 ∧ 2 ≤ j.val ∧ j.val ≤ r - 1 ∧ (1 + 1 = j.val ∨ j.val + 1 = 1)) := by
        rintro ⟨h, _⟩; omega
      rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg hj2]

private theorem twistedCartan_rge3_mid (r : Nat) (hr : r ≥ 3) (i j : Fin (r + 1))
    (hi2 : 2 ≤ i.val) (hir : i.val < r) :
    twistedCartan r i j =
    if i.val = j.val then 2
    else if i.val = 2 then (if j.val = 0 then -1 else if j.val = 1 then -1 else if j.val = 3 then (if r = 3 then -2 else -1) else 0)
    else if i.val = r - 1 then (if j.val = r then -2 else if j.val + 1 = i.val then -1 else 0)
    else if i.val + 1 = j.val then -1
    else if j.val + 1 = i.val then -1
    else 0 := by
  have hr2 : r ≠ 2 := by omega
  have hjLt := j.isLt
  unfold twistedCartan
  rw [if_neg hr2]
  cases Decidable.em (i.val = j.val) with
  | inl hij => rw [if_pos hij, if_pos hij]
  | inr hij =>
    rw [if_neg hij, if_neg hij]
    have hA : ¬ ((i.val = 0 ∧ j.val = 2) ∨ (i.val = 1 ∧ j.val = 2)) := by
      rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega
    have h4 : ¬ (i.val = r ∧ j.val = r - 1) := by rintro ⟨h, _⟩; omega
    rw [if_neg hA]
    cases Decidable.em (i.val = 2) with
    | inl h2 =>
      rw [if_pos h2]
      cases Decidable.em (j.val = 0) with
      | inl hj0 =>
        have hB : (i.val = 2 ∧ j.val = 0) ∨ (i.val = 2 ∧ j.val = 1) := Or.inl ⟨h2, hj0⟩
        rw [if_pos hB, if_pos hj0]
      | inr hj0 =>
        rw [if_neg hj0]
        cases Decidable.em (j.val = 1) with
        | inl hj1 =>
          have hB : (i.val = 2 ∧ j.val = 0) ∨ (i.val = 2 ∧ j.val = 1) := Or.inr ⟨h2, hj1⟩
          rw [if_pos hB, if_pos hj1]
        | inr hj1 =>
          have hB : ¬ ((i.val = 2 ∧ j.val = 0) ∨ (i.val = 2 ∧ j.val = 1)) := by
            rintro (⟨_, h⟩ | ⟨_, h⟩) <;> omega
          rw [if_neg hB, if_neg hj1]
          cases Decidable.em (j.val = 3) with
          | inl hj3 =>
            rw [if_pos hj3]
            cases Decidable.em (r = 3) with
            | inl hr3 =>
              have h3 : i.val = r - 1 ∧ j.val = r := by omega
              rw [if_pos h3, if_pos hr3]
            | inr hr3 =>
              have h3 : ¬ (i.val = r - 1 ∧ j.val = r) := by rintro ⟨ha, hb⟩; omega
              have h5 : 2 ≤ i.val ∧ i.val ≤ r - 1 ∧ 2 ≤ j.val ∧ j.val ≤ r - 1 ∧
                  (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by omega
              rw [if_neg h3, if_neg h4, if_pos h5, if_neg hr3]
          | inr hj3 =>
            have h3 : ¬ (i.val = r - 1 ∧ j.val = r) := by rintro ⟨ha, hb⟩; omega
            have h5 : ¬ (2 ≤ i.val ∧ i.val ≤ r - 1 ∧ 2 ≤ j.val ∧ j.val ≤ r - 1 ∧
                (i.val + 1 = j.val ∨ j.val + 1 = i.val)) := by
              rintro ⟨_, _, _, _, h | h⟩ <;> omega
            rw [if_neg h3, if_neg h4, if_neg h5, if_neg hj3]
    | inr h2 =>
      have hB : ¬ ((i.val = 2 ∧ j.val = 0) ∨ (i.val = 2 ∧ j.val = 1)) := by
        rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega
      rw [if_neg hB, if_neg h2]
      cases Decidable.em (i.val = r - 1) with
      | inl hrm =>
        rw [if_pos hrm]
        cases Decidable.em (j.val = r) with
        | inl hjr =>
          have h3 : i.val = r - 1 ∧ j.val = r := ⟨hrm, hjr⟩
          rw [if_pos h3, if_pos hjr]
        | inr hjr =>
          have h3 : ¬ (i.val = r - 1 ∧ j.val = r) := by rintro ⟨_, h⟩; exact hjr h
          rw [if_neg h3, if_neg h4, if_neg hjr]
          cases Decidable.em (j.val + 1 = i.val) with
          | inl hjp =>
            have h5 : 2 ≤ i.val ∧ i.val ≤ r - 1 ∧ 2 ≤ j.val ∧ j.val ≤ r - 1 ∧
                (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by omega
            rw [if_pos h5, if_pos hjp]
          | inr hjp =>
            have h5 : ¬ (2 ≤ i.val ∧ i.val ≤ r - 1 ∧ 2 ≤ j.val ∧ j.val ≤ r - 1 ∧
                (i.val + 1 = j.val ∨ j.val + 1 = i.val)) := by
              rintro ⟨_, _, _, _, h | h⟩ <;> omega
            rw [if_neg h5, if_neg hjp]
      | inr hrm =>
        have h3 : ¬ (i.val = r - 1 ∧ j.val = r) := by rintro ⟨h, _⟩; exact hrm h
        rw [if_neg h3, if_neg h4, if_neg hrm]
        cases Decidable.em (i.val + 1 = j.val) with
        | inl hp =>
          have h5 : 2 ≤ i.val ∧ i.val ≤ r - 1 ∧ 2 ≤ j.val ∧ j.val ≤ r - 1 ∧
              (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by omega
          rw [if_pos h5, if_pos hp]
        | inr hp =>
          rw [if_neg hp]
          cases Decidable.em (j.val + 1 = i.val) with
          | inl hm =>
            have h5 : 2 ≤ i.val ∧ i.val ≤ r - 1 ∧ 2 ≤ j.val ∧ j.val ≤ r - 1 ∧
                (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by omega
            rw [if_pos h5, if_pos hm]
          | inr hm =>
            have h5 : ¬ (2 ≤ i.val ∧ i.val ≤ r - 1 ∧ 2 ≤ j.val ∧ j.val ≤ r - 1 ∧
                (i.val + 1 = j.val ∨ j.val + 1 = i.val)) := by
              rintro ⟨_, _, _, _, h | h⟩ <;> omega
            rw [if_neg h5, if_neg hm]

private theorem twistedCartan_rge3_last (r : Nat) (hr : r ≥ 3) (i j : Fin (r + 1)) (hi : i.val = r) :
    twistedCartan r i j =
    if j.val = r then 2 else if j.val = r - 1 then -1 else 0 := by
  have hr2 : r ≠ 2 := by omega
  unfold twistedCartan
  rw [hi, if_neg hr2]
  cases Decidable.em (j.val = r) with
  | inl hjr =>
    rw [hjr, if_pos rfl, if_pos rfl]
  | inr hjr =>
    have hrj : ¬ (r = j.val) := fun h => hjr h.symm
    have hA : ¬ ((r = 0 ∧ j.val = 2) ∨ (r = 1 ∧ j.val = 2)) := by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega
    have hB : ¬ ((r = 2 ∧ j.val = 0) ∨ (r = 2 ∧ j.val = 1)) := by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega
    have h3 : ¬ (r = r - 1 ∧ j.val = r) := by rintro ⟨h, _⟩; omega
    rw [if_neg hrj, if_neg hA, if_neg hB, if_neg h3, if_neg hjr]
    cases Decidable.em (j.val = r - 1) with
    | inl hjm =>
      have h4 : r = r ∧ j.val = r - 1 := ⟨rfl, hjm⟩
      rw [if_pos h4, if_pos hjm]
    | inr hjm =>
      have h4 : ¬ (r = r ∧ j.val = r - 1) := by rintro ⟨_, h⟩; exact hjm h
      have h5 : ¬ (2 ≤ r ∧ r ≤ r - 1 ∧ 2 ≤ j.val ∧ j.val ≤ r - 1 ∧ (r + 1 = j.val ∨ j.val + 1 = r)) := by
        rintro ⟨_, h, _⟩; omega
      rw [if_neg h4, if_neg h5, if_neg hjm]

private theorem pairedCartan_tau_eq_r2 (i j : Fin 3) :
    pairedCartan 2 (corootEmbTau 2) (rootResTau 2) i j = twistedCartan 2 i j := by
  rcases i with ⟨iv, hi⟩
  rcases j with ⟨jv, hj⟩
  match iv, hi, jv, hj with
  | 0, _, 0, _ => rfl
  | 0, _, 1, _ => rfl
  | 0, _, 2, _ => rfl
  | 1, _, 0, _ => rfl
  | 1, _, 1, _ => rfl
  | 1, _, 2, _ => rfl
  | 2, _, 0, _ => rfl
  | 2, _, 1, _ => rfl
  | 2, _, 2, _ => rfl

private theorem pairedCartan_tau_eq (r : Nat) (hr : r ≥ 2) (i j : Fin (r + 1)) :
    pairedCartan r (corootEmbTau r) (rootResTau r) i j = twistedCartan r i j := by
  cases Decidable.em (r = 2) with
  | inl hr2 =>
    subst hr2
    exact pairedCartan_tau_eq_r2 i j
  | inr hr2 =>
    have hr3 : r ≥ 3 := by omega
    unfold pairedCartan
    rw [finSum_congr (fun k => congrArg (fun x => corootEmbTau r i k * x) (inner_rootResTau r hr k j))]
    have hiLt := i.isLt
    have hjLt := j.isLt
    cases Decidable.em (i.val = 0) with
    | inl hi0 =>
      rw [twistedCartan_rge3_zero r hr3 i j hi0]
      rw [finSum_triple _ ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2 * r - 1, by omega⟩
        (by intro h; have := congrArg Fin.val h; simp at this)
        (by intro h; have := congrArg Fin.val h; simp at this; omega)
        (by intro h; have := congrArg Fin.val h; simp at this; omega)]
      · have h0 : corootEmbTau r i ⟨0, by omega⟩ = 2 := by simp [corootEmbTau, hi0]
        have h1 : corootEmbTau r i ⟨1, by omega⟩ = 1 := by simp [corootEmbTau, hi0]
        have h2 : corootEmbTau r i ⟨2 * r - 1, by omega⟩ = 1 := by
          unfold corootEmbTau
          have hne : 2 * r - 1 ≠ 0 := by omega
          simp [hi0, hne]
        rw [h0, h1, h2]
        cases Decidable.em (j.val = 0) with
        | inl hj0 =>
          simp only [hj0, ↓reduceIte]
          have c00 : untwistedCartan r ⟨0, by omega⟩ ⟨0, by omega⟩ = 2 := by
            rw [uCartan_of_val r hr]; dsimp only; split_ifs <;> omega
          have c01 : untwistedCartan r ⟨0, by omega⟩ ⟨1, by omega⟩ = -1 := by
            rw [uCartan_of_val r hr]; dsimp only; split_ifs <;> omega
          have c10 : untwistedCartan r ⟨1, by omega⟩ ⟨0, by omega⟩ = -1 := by
            rw [uCartan_of_val r hr]; dsimp only; split_ifs <;> omega
          have c11 : untwistedCartan r ⟨1, by omega⟩ ⟨1, by omega⟩ = 2 := by
            rw [uCartan_of_val r hr]; dsimp only; split_ifs <;> omega
          have cm0 : untwistedCartan r ⟨2 * r - 1, by omega⟩ ⟨0, by omega⟩ = -1 := by
            rw [uCartan_of_val r hr]; dsimp only; split_ifs <;> omega
          have cm1 : untwistedCartan r ⟨2 * r - 1, by omega⟩ ⟨1, by omega⟩ = 0 := by
            rw [uCartan_of_val r hr]; dsimp only; split_ifs <;> omega
          rw [c00, c01, c10, c11, cm0, cm1]
          rfl
        | inr hj0 =>
          simp only [hj0, ↓reduceIte]
          have c0j : untwistedCartan r ⟨0, by omega⟩ ⟨j.val, by omega⟩ =
              if j.val = 1 then -1 else 0 := by
            rw [uCartan_of_val r hr]; dsimp only; split_ifs <;> omega
          have c1j : untwistedCartan r ⟨1, by omega⟩ ⟨j.val, by omega⟩ =
              if j.val = 1 then 2 else if j.val = 2 then -1 else 0 := by
            rw [uCartan_of_val r hr]; dsimp only; split_ifs <;> omega
          have cmj : untwistedCartan r ⟨2 * r - 1, by omega⟩ ⟨j.val, by omega⟩ = 0 := by
            rw [uCartan_of_val r hr]; dsimp only; split_ifs <;> omega
          rw [c0j, c1j, cmj]
          split_ifs <;> omega
      · intro k hk0 hk1 hk2
        have hne0 : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
        have hne1 : k.val ≠ 1 := fun h => hk1 (Fin.ext h)
        have hne2 : k.val ≠ 2 * r - 1 := fun h => hk2 (Fin.ext h)
        have hz : corootEmbTau r i k = 0 := by simp [corootEmbTau, hi0, hne0, hne1, hne2]
        rw [hz, Int.zero_mul]
    | inr hi0 =>
      cases Decidable.em (i.val < r) with
      | inl hir =>
        rw [finSum_pair _ ⟨i.val, by omega⟩ ⟨2 * r - i.val, by omega⟩
          (by intro h; have := congrArg Fin.val h; simp at this; omega)]
        · have h1 : corootEmbTau r i ⟨i.val, by omega⟩ = 1 := by simp [corootEmbTau, hi0, hir]
          have h2 : corootEmbTau r i ⟨2 * r - i.val, by omega⟩ = 1 := by simp [corootEmbTau, hi0, hir]
          rw [h1, h2]
          cases Decidable.em (i.val = 1) with
          | inl hi1 =>
            rw [twistedCartan_rge3_one r hr3 i j hi1]
            cases Decidable.em (j.val = 0) with
            | inl hj0 =>
              simp only [hj0, ↓reduceIte]
              have ci0 : untwistedCartan r ⟨i.val, by omega⟩ ⟨0, by omega⟩ = -1 := by
                rw [uCartan_of_val r hr]; dsimp only; split_ifs <;> omega
              have ci1 : untwistedCartan r ⟨i.val, by omega⟩ ⟨1, by omega⟩ = 2 := by
                rw [uCartan_of_val r hr]; dsimp only; split_ifs <;> omega
              have cm0 : untwistedCartan r ⟨2 * r - i.val, by omega⟩ ⟨0, by omega⟩ = -1 := by
                rw [uCartan_of_val r hr]; dsimp only; split_ifs <;> omega
              have cm1 : untwistedCartan r ⟨2 * r - i.val, by omega⟩ ⟨1, by omega⟩ = 0 := by
                rw [uCartan_of_val r hr]; dsimp only; split_ifs <;> omega
              rw [ci0, ci1, cm0, cm1]
              rfl
            | inr hj0 =>
              simp only [hj0, ↓reduceIte]
              have cij : untwistedCartan r ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
                  if j.val = 1 then 2 else if j.val = 2 then -1 else 0 := by
                rw [uCartan_of_val r hr]; dsimp only; split_ifs <;> omega
              have cmj : untwistedCartan r ⟨2 * r - i.val, by omega⟩ ⟨j.val, by omega⟩ = 0 := by
                rw [uCartan_of_val r hr]; dsimp only; split_ifs <;> omega
              rw [cij, cmj]
              split_ifs <;> omega
          | inr hi1 =>
            have hi2 : 2 ≤ i.val := by omega
            rw [twistedCartan_rge3_mid r hr3 i j hi2 hir]
            cases Decidable.em (j.val = 0) with
            | inl hj0 =>
              simp only [hj0, ↓reduceIte]
              have ci0 : untwistedCartan r ⟨i.val, by omega⟩ ⟨0, by omega⟩ = 0 := by
                rw [uCartan_of_val r hr]; dsimp only; split_ifs <;> omega
              have ci1 : untwistedCartan r ⟨i.val, by omega⟩ ⟨1, by omega⟩ =
                  if i.val = 2 then -1 else 0 := by
                rw [uCartan_of_val r hr]; dsimp only; split_ifs <;> omega
              have cm0 : untwistedCartan r ⟨2 * r - i.val, by omega⟩ ⟨0, by omega⟩ = 0 := by
                rw [uCartan_of_val r hr]; dsimp only; split_ifs <;> omega
              have cm1 : untwistedCartan r ⟨2 * r - i.val, by omega⟩ ⟨1, by omega⟩ = 0 := by
                rw [uCartan_of_val r hr]; dsimp only; split_ifs <;> omega
              rw [ci0, ci1, cm0, cm1]
              have hne : i.val ≠ 0 := hi0
              rw [if_neg hne]
              cases Decidable.em (i.val = 2) with
              | inl h2 => rw [if_pos h2, if_pos h2]; rfl
              | inr h2 =>
                rw [if_neg h2, if_neg h2]
                have h0r : ¬ (0 = r) := by omega
                have h01 : ¬ (0 + 1 = i.val) := by omega
                have hi10 : ¬ (i.val + 1 = 0) := by omega
                simp only [h0r, h01, hi10, ↓reduceIte]
                split_ifs <;> rfl
            | inr hj0 =>
              simp only [hj0, ↓reduceIte]
              have cij : untwistedCartan r ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
                  if i.val = j.val then 2
                  else if i.val + 1 = j.val then -1
                  else if j.val + 1 = i.val then -1
                  else 0 := by
                rw [uCartan_of_val r hr]; dsimp only; split_ifs <;> omega
              have cmj : untwistedCartan r ⟨2 * r - i.val, by omega⟩ ⟨j.val, by omega⟩ =
                  if i.val = r - 1 then (if j.val = r then -1 else 0) else 0 := by
                rw [uCartan_of_val r hr]; dsimp only; split_ifs <;> omega
              rw [cij, cmj]
              cases Decidable.em (i.val = j.val) with
              | inl hij =>
                rw [if_pos hij, if_pos hij]
                split_ifs <;> omega
              | inr hij =>
                rw [if_neg hij, if_neg hij]
                cases Decidable.em (i.val = 2) with
                | inl h2 =>
                  rw [if_pos h2]
                  split_ifs <;> omega
                | inr h2 =>
                  rw [if_neg h2]
                  cases Decidable.em (i.val = r - 1) with
                  | inl hrm =>
                    rw [if_pos hrm, if_pos hrm]
                    split_ifs <;> omega
                  | inr hrm =>
                    rw [if_neg hrm, if_neg hrm]
                    split_ifs <;> omega
        · intro k hk1 hk2
          have hne1 : k.val ≠ i.val := fun h => hk1 (Fin.ext h)
          have hne2 : k.val ≠ 2 * r - i.val := fun h => hk2 (Fin.ext h)
          have hz : corootEmbTau r i k = 0 := by simp [corootEmbTau, hi0, hir, hne1, hne2]
          rw [hz, Int.zero_mul]
      | inr hir =>
        have hiEq : i.val = r := by omega
        rw [twistedCartan_rge3_last r hr3 i j hiEq]
        rw [finSum_single _ ⟨r, by omega⟩]
        · have h1 : corootEmbTau r i ⟨r, by omega⟩ = 1 := by simp [corootEmbTau, hi0, hir]
          rw [h1]
          cases Decidable.em (j.val = 0) with
          | inl hj0 =>
            simp only [hj0, ↓reduceIte]
            have cr0 : untwistedCartan r ⟨r, by omega⟩ ⟨0, by omega⟩ = 0 := by
              rw [uCartan_of_val r hr]; dsimp only; split_ifs <;> omega
            have cr1 : untwistedCartan r ⟨r, by omega⟩ ⟨1, by omega⟩ = 0 := by
              rw [uCartan_of_val r hr]; dsimp only; split_ifs <;> omega
            rw [cr0, cr1]
            split_ifs <;> omega
          | inr hj0 =>
            simp only [hj0, ↓reduceIte]
            have crj : untwistedCartan r ⟨r, by omega⟩ ⟨j.val, by omega⟩ =
                if j.val = r then 2 else if j.val + 1 = r then -1 else 0 := by
              rw [uCartan_of_val r hr]; dsimp only; split_ifs <;> omega
            rw [crj]
            split_ifs <;> omega
        · intro k hkr
          have hne : k.val ≠ r := fun h => hkr (Fin.ext h)
          have hz : corootEmbTau r i k = 0 := by simp [corootEmbTau, hi0, hir, hne]
          rw [hz, Int.zero_mul]

theorem part2 (r : Nat) (hr : r ≥ 2) :
    (∀ i j : Fin (r + 1),
      pairedCartan r (corootEmbTau r) (rootResTau r) i j = twistedCartan r i j) ∧
    (∀ i j : Fin (r + 1),
      pairedCartan r (corootEmbSigma r) (rootResSigma r) i j = twistedCartan r i j) :=
  ⟨fun i j => pairedCartan_tau_eq r hr i j,
   fun i j => by rw [pairedCartan_sigma_eq_tau r hr i j, pairedCartan_tau_eq r hr i j]⟩

/-! ### Section 4: Part 3 — Left Nullspaces and Canonical Central Element = `2c` -/

private theorem untwisted_col_sum (r : Nat) (hr : r ≥ 2) (v : Fin (2 * r) → Int) (j : Fin (2 * r)) :
    finSum (fun i : Fin (2 * r) => v i * untwistedCartan r i j) =
    2 * v j -
    v ⟨if j.val + 1 < 2 * r then j.val + 1 else 0, by split_ifs <;> omega⟩ -
    v ⟨if j.val = 0 then 2 * r - 1 else j.val - 1, by split_ifs <;> omega⟩ := by
  let jNext : Fin (2 * r) := ⟨if j.val + 1 < 2 * r then j.val + 1 else 0, by split_ifs <;> omega⟩
  let jPrev : Fin (2 * r) := ⟨if j.val = 0 then 2 * r - 1 else j.val - 1, by split_ifs <;> omega⟩
  have hjLt := j.isLt
  have hjNext_val : jNext.val = if j.val + 1 < 2 * r then j.val + 1 else 0 := rfl
  have hjPrev_val : jPrev.val = if j.val = 0 then 2 * r - 1 else j.val - 1 := rfl
  have h12 : j ≠ jNext := by
    intro h; have hv := congrArg Fin.val h; rw [hjNext_val] at hv; split_ifs at hv <;> omega
  have h13 : j ≠ jPrev := by
    intro h; have hv := congrArg Fin.val h; rw [hjPrev_val] at hv; split_ifs at hv <;> omega
  have h23 : jNext ≠ jPrev := by
    intro h; have hv := congrArg Fin.val h; rw [hjNext_val, hjPrev_val] at hv; split_ifs at hv <;> omega
  rw [finSum_triple _ j jNext jPrev h12 h13 h23]
  · have hc0 : untwistedCartan r j j = 2 := by simp [untwistedCartan]
    have hc1 : untwistedCartan r jNext j = -1 := by
      rw [untwistedCartan_eval r hr]
      have hne : jNext.val ≠ j.val := fun h => h12 (Fin.ext h.symm)
      have hadj : (jNext.val + 1 = j.val) ∨ (j.val + 1 = jNext.val) ∨
          (jNext.val = 0 ∧ j.val = 2 * r - 1) ∨ (j.val = 0 ∧ jNext.val = 2 * r - 1) := by
        rw [hjNext_val]; split_ifs <;> omega
      simp [hne, hadj]
    have hc2 : untwistedCartan r jPrev j = -1 := by
      rw [untwistedCartan_eval r hr]
      have hne : jPrev.val ≠ j.val := fun h => h13 (Fin.ext h.symm)
      have hadj : (jPrev.val + 1 = j.val) ∨ (j.val + 1 = jPrev.val) ∨
          (jPrev.val = 0 ∧ j.val = 2 * r - 1) ∨ (j.val = 0 ∧ jPrev.val = 2 * r - 1) := by
        rw [hjPrev_val]; split_ifs <;> omega
      simp [hne, hadj]
    rw [hc0, hc1, hc2]
    change v j * 2 + v jNext * -1 + v jPrev * -1 = 2 * v j - v jNext - v jPrev
    omega
  · intro i hi1 hi2 hi3
    have h0 : untwistedCartan r i j = 0 := by
      rw [untwistedCartan_eval r hr]
      have hiLt := i.isLt
      have hne1 : i.val ≠ j.val := fun h => hi1 (Fin.ext h)
      have hne2 : i.val ≠ jNext.val := fun h => hi2 (Fin.ext h)
      have hne3 : i.val ≠ jPrev.val := fun h => hi3 (Fin.ext h)
      rw [hjNext_val] at hne2
      rw [hjPrev_val] at hne3
      have hnot : ¬ ((i.val + 1 = j.val) ∨ (j.val + 1 = i.val) ∨
          (i.val = 0 ∧ j.val = 2 * r - 1) ∨ (j.val = 0 ∧ i.val = 2 * r - 1)) := by
        split_ifs at hne2 hne3 <;> omega
      simp [hne1, hnot]
    rw [h0, Int.mul_zero]

private theorem untwisted_leftNull_central (r : Nat) (hr : r ≥ 2) :
    IsLeftNull (untwistedCartan r) (untwistedCentral r) := by
  intro j
  rw [untwisted_col_sum r hr]
  simp [untwistedCentral]

private theorem untwisted_leftNull_const (r : Nat) (hr : r ≥ 2) (v : Fin (2 * r) → Int)
    (hv : IsLeftNull (untwistedCartan r) v) :
    ∀ j : Fin (2 * r),
      v j = v ⟨0, Nat.mul_pos (Nat.succ_pos 1) (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hr)⟩ := by
  let z0 : Fin (2 * r) := ⟨0, by omega⟩
  let z1 : Fin (2 * r) := ⟨1, by omega⟩
  let d : Int := v z1 - v z0
  have hstep : ∀ k : Nat, ∀ hk : k < 2 * r, v ⟨k, hk⟩ = v z0 + (k : Int) * d := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      cases k with
      | zero =>
        change v z0 = v z0 + (0 : Int) * d
        omega
      | succ m =>
        cases m with
        | zero =>
          change v z1 = v z0 + (1 : Int) * d
          dsimp only [d]
          omega
        | succ m' =>
          have hm1 : m' + 1 < 2 * r := by omega
          have hm0 : m' < 2 * r := by omega
          have hcol := hv ⟨m' + 1, hm1⟩
          rw [untwisted_col_sum r hr v ⟨m' + 1, hm1⟩] at hcol
          have hlt1 : m' + 1 + 1 < 2 * r := hk
          have hne0 : m' + 1 ≠ 0 := by omega
          have heq1 : (⟨if m' + 1 + 1 < 2 * r then m' + 1 + 1 else 0, by split_ifs <;> omega⟩ : Fin (2 * r)) =
              ⟨m' + 2, hk⟩ := Fin.ext (by simp [hlt1])
          have heq2 : (⟨if m' + 1 = 0 then 2 * r - 1 else m' + 1 - 1, by split_ifs <;> omega⟩ : Fin (2 * r)) =
              ⟨m', hm0⟩ := Fin.ext (by simp)
          rw [heq1, heq2, ih (m' + 1) (by omega) hm1, ih m' (by omega) hm0] at hcol
          have hcast1 : ((m' + 1 : Nat) : Int) * d = (m' : Int) * d + d := by
            rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
          have hcast2 : ((m' + 2 : Nat) : Int) * d = (m' : Int) * d + d + d := by
            rw [Int.natCast_add, Int.add_mul]
            change (m' : Int) * d + 2 * d = (m' : Int) * d + d + d
            omega
          change v ⟨m' + 2, hk⟩ = v z0 + ((m' + 2 : Nat) : Int) * d
          omega
  have hd0 : d = 0 := by
    have hcol := hv z0
    rw [untwisted_col_sum r hr v z0] at hcol
    have hlt1 : 0 + 1 < 2 * r := by omega
    have heq1 : (⟨if z0.val + 1 < 2 * r then z0.val + 1 else 0, by split_ifs <;> omega⟩ : Fin (2 * r)) = z1 :=
      Fin.ext (by dsimp [z0, z1]; simp [hlt1])
    have heq2 : (⟨if z0.val = 0 then 2 * r - 1 else z0.val - 1, by split_ifs <;> omega⟩ : Fin (2 * r)) =
        ⟨2 * r - 1, by omega⟩ := Fin.ext (by rfl)
    rw [heq1, heq2, hstep (2 * r - 1) (by omega)] at hcol
    have hmul : ((2 * r - 1 : Nat) : Int) * d + d = ((2 * r : Nat) : Int) * d := by
      have h1 : (2 * r - 1 : Nat) + 1 = 2 * r := by omega
      have h2 : (((2 * r - 1 : Nat) + 1 : Nat) : Int) * d = ((2 * r - 1 : Nat) : Int) * d + d := by
        rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
      rw [← h2, h1]
    have hzero : ((2 * r : Nat) : Int) * d = 0 := by dsimp [d] at *; omega
    cases Int.mul_eq_zero.mp hzero with
    | inl h2r => omega
    | inr hd => exact hd
  intro j
  have hj := hstep j.val j.isLt
  rw [hd0, Int.mul_zero, Int.add_zero] at hj
  exact hj

private theorem twisted_col_sum_r2 (w : Fin 3 → Int) (j : Fin 3) :
    finSum (fun i : Fin 3 => w i * twistedCartan 2 i j) =
    if j.val = 0 then 2 * w ⟨0, by omega⟩ - w ⟨2, by omega⟩
    else if j.val = 1 then 2 * w ⟨1, by omega⟩ - w ⟨2, by omega⟩
    else -2 * w ⟨0, by omega⟩ - 2 * w ⟨1, by omega⟩ + 2 * w ⟨2, by omega⟩ := by
  simp only [finSum, Fin.castSucc]
  rcases j with ⟨jv, hj⟩
  match jv, hj with
  | 0, _ => simp [twistedCartan]; omega
  | 1, _ => simp [twistedCartan]; omega
  | 2, _ => simp [twistedCartan]; omega

private theorem twisted_col_sum_rge3 (r : Nat) (hr : r ≥ 3) (w : Fin (r + 1) → Int)
    (j : Fin (r + 1)) :
    finSum (fun i : Fin (r + 1) => w i * twistedCartan r i j) =
    if j.val = 0 then 2 * w ⟨0, by omega⟩ - w ⟨2, by omega⟩
    else if j.val = 1 then 2 * w ⟨1, by omega⟩ - w ⟨2, by omega⟩
    else if j.val = 2 then
      -w ⟨0, by omega⟩ - w ⟨1, by omega⟩ + 2 * w ⟨2, by omega⟩ - w ⟨3, by omega⟩
    else if hjr : j.val < r then
      -w ⟨j.val - 1, by omega⟩ + 2 * w j - w ⟨j.val + 1, by omega⟩
    else
      -2 * w ⟨r - 1, by omega⟩ + 2 * w ⟨r, by omega⟩ := by
  have hr2 : r ≠ 2 := by omega
  cases Decidable.em (j.val = 0) with
  | inl hj0 =>
    simp only [hj0, ↓reduceIte]
    rw [finSum_pair _ ⟨0, by omega⟩ ⟨2, by omega⟩ (by intro h; have := congrArg Fin.val h; simp at this)]
    · have h0 : twistedCartan r ⟨0, by omega⟩ j = 2 := by simp [twistedCartan, hj0]
      have h2 : twistedCartan r ⟨2, by omega⟩ j = -1 := by unfold twistedCartan; dsimp only; split_ifs <;> omega
      rw [h0, h2]; omega
    · intro i hi0 hi2
      have hne0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
      have hne2 : i.val ≠ 2 := fun h => hi2 (Fin.ext h)
      have hz : twistedCartan r i j = 0 := by
        cases Decidable.em (i.val = 1) with
        | inl hi1 => rw [twistedCartan_rge3_one r hr i j hi1]; simp [hj0]
        | inr hi1 =>
          cases Decidable.em (i.val < r) with
          | inl hir =>
            rw [twistedCartan_rge3_mid r hr i j (by omega) hir]
            split_ifs <;> omega
          | inr hir =>
            have hiEq : i.val = r := by have := i.isLt; omega
            rw [twistedCartan_rge3_last r hr i j hiEq]
            split_ifs <;> omega
      rw [hz, Int.mul_zero]
  | inr hj0 =>
    simp only [hj0, ↓reduceIte]
    cases Decidable.em (j.val = 1) with
    | inl hj1 =>
      simp only [hj1, ↓reduceIte]
      rw [finSum_pair _ ⟨1, by omega⟩ ⟨2, by omega⟩ (by intro h; have := congrArg Fin.val h; simp at this)]
      · have h1 : twistedCartan r ⟨1, by omega⟩ j = 2 := by simp [twistedCartan, hj1]
        have h2 : twistedCartan r ⟨2, by omega⟩ j = -1 := by unfold twistedCartan; dsimp only; split_ifs <;> omega
        rw [h1, h2]; omega
      · intro i hi1 hi2
        have hne1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
        have hne2 : i.val ≠ 2 := fun h => hi2 (Fin.ext h)
        have hz : twistedCartan r i j = 0 := by
          unfold twistedCartan
          simp only [hj1, hr2, ↓reduceIte]
          split_ifs <;> omega
        rw [hz, Int.mul_zero]
    | inr hj1 =>
      simp only [hj1, ↓reduceIte]
      cases Decidable.em (j.val = 2) with
      | inl hj2 =>
        simp only [hj2, ↓reduceIte]
        let f : Fin (r + 1) → Int := fun i => w i * twistedCartan r i j
        let f0 : Fin (r + 1) → Int := fun i => if i.val = 0 then f i else 0
        let fRest : Fin (r + 1) → Int := fun i => if i.val = 0 then 0 else f i
        have hsp : ∀ i, f i = f0 i + fRest i := by
          intro i; dsimp only [f0, fRest]
          cases Decidable.em (i.val = 0) with
          | inl h => simp [h]
          | inr h => simp [h]
        change finSum f = _
        rw [finSum_congr hsp, finSum_add]
        have s0 : finSum f0 = -w ⟨0, by omega⟩ := by
          rw [finSum_single f0 ⟨0, by omega⟩ (fun i hi => by
            have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
            simp only [f0, hne, ↓reduceIte])]
          simp only [f0, f, ↓reduceIte]
          have hc : twistedCartan r ⟨0, by omega⟩ j = -1 := by simp [twistedCartan, hr2, hj2]
          rw [hc]; omega
        have sR : finSum fRest = -w ⟨1, by omega⟩ + 2 * w ⟨2, by omega⟩ - w ⟨3, by omega⟩ := by
          rw [finSum_triple fRest ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
            (by intro h; have := congrArg Fin.val h; simp at this)
            (by intro h; have := congrArg Fin.val h; simp at this)
            (by intro h; have := congrArg Fin.val h; simp at this)]
          · simp only [fRest, f]
            have hne1 : (1 : Nat) ≠ 0 := by omega
            have hne2 : (2 : Nat) ≠ 0 := by omega
            have hne3 : (3 : Nat) ≠ 0 := by omega
            simp only [hne1, hne2, hne3, ↓reduceIte]
            have hc1 : twistedCartan r ⟨1, by omega⟩ j = -1 := by simp [twistedCartan, hr2, hj2]
            have hc2 : twistedCartan r ⟨2, by omega⟩ j = 2 := by simp [twistedCartan, hj2]
            have hc3 : twistedCartan r ⟨3, by omega⟩ j = -1 := by
              unfold twistedCartan; dsimp only; split_ifs <;> omega
            rw [hc1, hc2, hc3]; omega
          · intro i hi1 hi2 hi3
            cases Decidable.em (i.val = 0) with
            | inl hi0 => simp only [fRest, hi0, ↓reduceIte]
            | inr hi0 =>
              have hne1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
              have hne2 : i.val ≠ 2 := fun h => hi2 (Fin.ext h)
              have hne3 : i.val ≠ 3 := fun h => hi3 (Fin.ext h)
              have hz : twistedCartan r i j = 0 := by
                unfold twistedCartan
                simp only [hr2, hj2, ↓reduceIte]
                split_ifs <;> omega
              simp only [fRest, f, hi0, hz, ↓reduceIte, Int.mul_zero]
        rw [s0, sR]; omega
      | inr hj2 =>
        simp only [hj2, ↓reduceIte]
        cases Decidable.em (j.val < r) with
        | inl hjr =>
          simp only [hjr, ↓reduceDIte]
          rw [finSum_triple _ ⟨j.val - 1, by omega⟩ j ⟨j.val + 1, by omega⟩
            (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
            (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
            (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
          · have h1 : twistedCartan r ⟨j.val - 1, by omega⟩ j = -1 := by
              unfold twistedCartan; dsimp only; split_ifs <;> omega
            have h2 : twistedCartan r j j = 2 := by simp [twistedCartan]
            have h3 : twistedCartan r ⟨j.val + 1, by omega⟩ j = -1 := by
              unfold twistedCartan; dsimp only; split_ifs <;> omega
            rw [h1, h2, h3]; omega
          · intro i hi1 hi2 hi3
            have hne1 : i.val ≠ j.val - 1 := fun h => hi1 (Fin.ext h)
            have hne2 : i.val ≠ j.val := fun h => hi2 (Fin.ext h)
            have hne3 : i.val ≠ j.val + 1 := fun h => hi3 (Fin.ext h)
            have hz : twistedCartan r i j = 0 := by
              unfold twistedCartan; simp only [hr2, ↓reduceIte]; split_ifs <;> omega
            rw [hz, Int.mul_zero]
        | inr hjr =>
          simp only [hjr, ↓reduceDIte]
          have hjEq : j.val = r := by have := j.isLt; omega
          rw [finSum_pair _ ⟨r - 1, by omega⟩ ⟨r, by omega⟩
            (by intro h; have := congrArg Fin.val h; simp at this; omega)]
          · have h1 : twistedCartan r ⟨r - 1, by omega⟩ j = -2 := by
              unfold twistedCartan; dsimp only; split_ifs <;> omega
            have h2 : twistedCartan r ⟨r, by omega⟩ j = 2 := by
              unfold twistedCartan; dsimp only; split_ifs <;> omega
            rw [h1, h2]; omega
          · intro i hi1 hi2
            have hne1 : i.val ≠ r - 1 := fun h => hi1 (Fin.ext h)
            have hne2 : i.val ≠ r := fun h => hi2 (Fin.ext h)
            have hz : twistedCartan r i j = 0 := by
              cases Decidable.em (i.val = 0) with
              | inl hi0 => rw [twistedCartan_rge3_zero r hr i j hi0]; split_ifs <;> omega
              | inr hi0 =>
                cases Decidable.em (i.val = 1) with
                | inl hi1 => rw [twistedCartan_rge3_one r hr i j hi1]; split_ifs <;> omega
                | inr hi1 =>
                  have hir : i.val < r := by have := i.isLt; omega
                  rw [twistedCartan_rge3_mid r hr i j (by omega) hir]
                  split_ifs <;> omega
            rw [hz, Int.mul_zero]

private theorem twisted_leftNull_kac (r : Nat) (hr : r ≥ 2) :
    IsLeftNull (twistedCartan r) (kacCorootLabels r) := by
  intro j
  cases Decidable.em (r = 2) with
  | inl hr2 =>
    subst hr2
    rw [twisted_col_sum_r2]
    rcases j with ⟨jv, hj⟩
    match jv, hj with
    | 0, _ => simp [kacCorootLabels]
    | 1, _ => simp [kacCorootLabels]
    | 2, _ => simp [kacCorootLabels]
  | inr hr2 =>
    have hr3 : r ≥ 3 := by omega
    rw [twisted_col_sum_rge3 r hr3]
    cases Decidable.em (j.val = 0) with
    | inl hj0 =>
      simp only [hj0, ↓reduceIte, kacCorootLabels]
      split_ifs <;> omega
    | inr hj0 =>
      simp only [hj0, ↓reduceIte]
      cases Decidable.em (j.val = 1) with
      | inl hj1 =>
        simp only [hj1, ↓reduceIte, kacCorootLabels]
        split_ifs <;> omega
      | inr hj1 =>
        simp only [hj1, ↓reduceIte]
        cases Decidable.em (j.val = 2) with
        | inl hj2 =>
          simp only [hj2, ↓reduceIte, kacCorootLabels]
          split_ifs <;> omega
        | inr hj2 =>
          simp only [hj2, ↓reduceIte]
          cases Decidable.em (j.val < r) with
          | inl hjr =>
            simp only [hjr, ↓reduceDIte, kacCorootLabels]
            split_ifs <;> omega
          | inr hjr =>
            simp only [hjr, ↓reduceDIte, kacCorootLabels]
            split_ifs <;> omega

private theorem twisted_leftNull_unique (r : Nat) (hr : r ≥ 2) (w : Fin (r + 1) → Int)
    (hw : IsLeftNull (twistedCartan r) w) :
    ∀ i : Fin (r + 1), w i = w ⟨0, Nat.zero_lt_succ r⟩ * kacCorootLabels r i := by
  cases Decidable.em (r = 2) with
  | inl hr2 =>
    subst hr2
    have h0 := hw ⟨0, by omega⟩; rw [twisted_col_sum_r2] at h0; simp only [↓reduceIte] at h0
    have h1 := hw ⟨1, by omega⟩; rw [twisted_col_sum_r2] at h1
    have h10 : (1 : Nat) ≠ 0 := by omega
    simp only [h10, ↓reduceIte] at h1
    intro i
    rcases i with ⟨iv, hi⟩
    match iv, hi with
    | 0, _ => unfold kacCorootLabels; dsimp only; split_ifs <;> omega
    | 1, _ => unfold kacCorootLabels; dsimp only; split_ifs <;> omega
    | 2, _ => unfold kacCorootLabels; dsimp only; split_ifs <;> omega
  | inr hr2 =>
    have hr3 : r ≥ 3 := by omega
    have h10 : (1 : Nat) ≠ 0 := by omega
    have h20 : (2 : Nat) ≠ 0 := by omega
    have h21 : (2 : Nat) ≠ 1 := by omega
    have hc0 := hw ⟨0, by omega⟩; rw [twisted_col_sum_rge3 r hr3] at hc0; simp only [↓reduceIte] at hc0
    have hc1 := hw ⟨1, by omega⟩; rw [twisted_col_sum_rge3 r hr3] at hc1; simp only [h10, ↓reduceIte] at hc1
    have hc2 := hw ⟨2, by omega⟩; rw [twisted_col_sum_rge3 r hr3] at hc2; simp only [h20, h21, ↓reduceIte] at hc2
    have hge2 : ∀ k : Nat, ∀ hk : k < r + 1, k ≥ 2 → w ⟨k, hk⟩ = 2 * w ⟨0, Nat.zero_lt_succ r⟩ := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hk hk2
        cases Decidable.em (k = 2) with
        | inl h2 =>
          subst h2; omega
        | inr h2 =>
          cases Decidable.em (k = 3) with
          | inl h3 =>
            subst h3; omega
          | inr h3 =>
            have hcol := hw ⟨k - 1, by omega⟩
            rw [twisted_col_sum_rge3 r hr3] at hcol
            have hne0 : k - 1 ≠ 0 := by omega
            have hne1 : k - 1 ≠ 1 := by omega
            have hne2 : k - 1 ≠ 2 := by omega
            have hlt : k - 1 < r := by omega
            simp only [hne0, hne1, hne2, hlt, ↓reduceIte, ↓reduceDIte] at hcol
            have heq_prev : w ⟨k - 1 - 1, by omega⟩ = 2 * w ⟨0, Nat.zero_lt_succ r⟩ :=
              ih (k - 2) (by omega) (by omega) (by omega)
            have heq_cur : w ⟨k - 1, by omega⟩ = 2 * w ⟨0, Nat.zero_lt_succ r⟩ :=
              ih (k - 1) (by omega) (by omega) (by omega)
            have hidx : (⟨k - 1 + 1, by omega⟩ : Fin (r + 1)) = ⟨k, hk⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hidx, heq_prev, heq_cur] at hcol
            omega
    intro i
    unfold kacCorootLabels
    cases Decidable.em (i.val = 0) with
    | inl hi0 =>
      have hi : i = ⟨0, Nat.zero_lt_succ r⟩ := Fin.ext hi0
      rw [hi]; dsimp only; split_ifs <;> omega
    | inr hi0 =>
      cases Decidable.em (i.val = 1) with
      | inl hi1 =>
        have hi : i = ⟨1, by omega⟩ := Fin.ext hi1
        rw [hi]; dsimp only; split_ifs <;> omega
      | inr hi1 =>
        have hlt2 : ¬ (i.val < 2) := by omega
        simp only [hlt2, ↓reduceIte]
        have hi := hge2 i.val i.isLt (by omega)
        have hieq : (⟨i.val, i.isLt⟩ : Fin (r + 1)) = i := Fin.ext rfl
        rw [hieq] at hi
        omega

private theorem embeddedCentral_tau (r : Nat) (hr : r ≥ 2) (j : Fin (2 * r)) :
    embeddedCentral r (corootEmbTau r) j = 2 * untwistedCentral r j := by
  unfold embeddedCentral untwistedCentral
  cases Decidable.em (j.val = 0) with
  | inl hj0 =>
    rw [finSum_single _ ⟨0, by omega⟩]
    · simp [kacCorootLabels, corootEmbTau, hj0]
    · intro i hi0
      have hne : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
      have hz : corootEmbTau r i j = 0 := by
        unfold corootEmbTau
        split_ifs <;> omega
      rw [hz, Int.mul_zero]
  | inr hj0 =>
    cases Decidable.em (j.val = 1 ∨ j.val = 2 * r - 1) with
    | inl hj1 =>
      rw [finSum_pair _ ⟨0, by omega⟩ ⟨1, by omega⟩
        (by intro h; have := congrArg Fin.val h; simp at this)]
      · have h0 : corootEmbTau r ⟨0, by omega⟩ j = 1 := by
          unfold corootEmbTau; simp [hj0, hj1]
        have h1 : corootEmbTau r ⟨1, by omega⟩ j = 1 := by
          unfold corootEmbTau
          have h1r : 1 < r := by omega
          simp [h1r, hj1]
        rw [h0, h1]
        simp [kacCorootLabels]
      · intro i hi0 hi1
        have hne0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
        have hne1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
        have hz : corootEmbTau r i j = 0 := by
          unfold corootEmbTau
          split_ifs <;> omega
        rw [hz, Int.mul_zero]
    | inr hj1 =>
      cases Decidable.em (j.val < r) with
      | inl hjr =>
        rw [finSum_single _ ⟨j.val, by omega⟩]
        · have hk : kacCorootLabels r ⟨j.val, by omega⟩ = 2 := by
            unfold kacCorootLabels; (try dsimp only); split_ifs <;> omega
          have hc : corootEmbTau r ⟨j.val, by omega⟩ j = 1 := by
            unfold corootEmbTau; (try dsimp only); split_ifs <;> omega
          rw [hk, hc]
        · intro i hij
          have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
          have hz : corootEmbTau r i j = 0 := by
            unfold corootEmbTau; split_ifs <;> omega
          rw [hz, Int.mul_zero]
      | inr hjr =>
        cases Decidable.em (j.val = r) with
        | inl hjeq =>
          rw [finSum_single _ ⟨r, by omega⟩]
          · have hk : kacCorootLabels r ⟨r, by omega⟩ = 2 := by
              unfold kacCorootLabels; (try dsimp only); split_ifs <;> omega
            have hc : corootEmbTau r ⟨r, by omega⟩ j = 1 := by
              unfold corootEmbTau; (try dsimp only); split_ifs <;> omega
            rw [hk, hc]
          · intro i hir
            have hne : i.val ≠ r := fun h => hir (Fin.ext h)
            have hz : corootEmbTau r i j = 0 := by
              unfold corootEmbTau; split_ifs <;> omega
            rw [hz, Int.mul_zero]
        | inr hjeq =>
          have hjLt := j.isLt
          rw [finSum_single _ ⟨2 * r - j.val, by omega⟩]
          · have hk : kacCorootLabels r ⟨2 * r - j.val, by omega⟩ = 2 := by
              unfold kacCorootLabels; (try dsimp only); split_ifs <;> omega
            have hc : corootEmbTau r ⟨2 * r - j.val, by omega⟩ j = 1 := by
              unfold corootEmbTau; (try dsimp only); split_ifs <;> omega
            rw [hk, hc]
          · intro i hij
            have hne : i.val ≠ 2 * r - j.val := fun h => hij (Fin.ext h)
            have hz : corootEmbTau r i j = 0 := by
              unfold corootEmbTau; split_ifs <;> omega
            rw [hz, Int.mul_zero]

private theorem embeddedCentral_sigma (r : Nat) (hr : r ≥ 2) (j : Fin (2 * r)) :
    embeddedCentral r (corootEmbSigma r) j = 2 * untwistedCentral r j := by
  have h1 : embeddedCentral r (corootEmbSigma r) j =
      embeddedCentral r (corootEmbTau r) (shiftHalf r j) := by
    unfold embeddedCentral
    apply finSum_congr
    intro i
    have h2 := corootEmbSigma_shiftHalf r hr i (shiftHalf r j)
    rw [shiftHalf_invol] at h2
    rw [h2]
  rw [h1, embeddedCentral_tau r hr (shiftHalf r j)]
  rfl

theorem part3 (r : Nat) (hr : r ≥ 2) :
    IsLeftNull (untwistedCartan r) (untwistedCentral r) ∧
    (∀ v : Fin (2 * r) → Int, IsLeftNull (untwistedCartan r) v →
      ∀ j : Fin (2 * r),
        v j = v ⟨0, Nat.mul_pos (Nat.succ_pos 1) (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hr)⟩) ∧
    IsLeftNull (twistedCartan r) (kacCorootLabels r) ∧
    (∀ w : Fin (r + 1) → Int, IsLeftNull (twistedCartan r) w →
      ∀ i : Fin (r + 1), w i = w ⟨0, Nat.zero_lt_succ r⟩ * kacCorootLabels r i) ∧
    (∀ j : Fin (2 * r),
      embeddedCentral r (corootEmbTau r) j = 2 * untwistedCentral r j ∧
      embeddedCentral r (corootEmbSigma r) j = 2 * untwistedCentral r j) :=
  ⟨untwisted_leftNull_central r hr,
   untwisted_leftNull_const r hr,
   twisted_leftNull_kac r hr,
   twisted_leftNull_unique r hr,
   fun j => ⟨embeddedCentral_tau r hr j, embeddedCentral_sigma r hr j⟩⟩

/-! ### Section 5: Part 4 — Concrete Non-Degenerate Witness at `r = 2` (`sl_4`) -/

private def witnessX : Mat 4 :=
  fun i j =>
    if i.val = 0 ∧ j.val = 1 then 1
    else if i.val = 1 ∧ j.val = 0 then -1
    else 0

theorem part4 :
    (∃ X : Mat 4, matTrace X = 0 ∧ sigma0 2 X = X ∧ tau0 2 X ≠ X) ∧
    embeddedCentral 2 (corootEmbSigma 2) = embeddedCentral 2 (corootEmbTau 2) ∧
    embeddedCentral 2 (corootEmbSigma 2) ≠ untwistedCentral 2 ∧
    embeddedCentral 2 (corootEmbTau 2) ≠ fun _ => 0 := by
  refine ⟨⟨witnessX, rfl, ?_, ?_⟩, ?_, ?_, ?_⟩
  · funext i j
    rcases i with ⟨iv, hi⟩
    rcases j with ⟨jv, hj⟩
    match iv, hi, jv, hj with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
    | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ => rfl
  · intro heq
    have h01 : tau0 2 witnessX ⟨0, by omega⟩ ⟨1, by omega⟩ =
        witnessX ⟨0, by omega⟩ ⟨1, by omega⟩ := congrFun (congrFun heq ⟨0, by omega⟩) ⟨1, by omega⟩
    have hl : tau0 2 witnessX ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 := rfl
    have hr : witnessX ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 := rfl
    omega
  · funext j
    rw [embeddedCentral_sigma 2 (by omega) j, embeddedCentral_tau 2 (by omega) j]
  · intro heq
    have h0 := congrFun heq ⟨0, by omega⟩
    rw [embeddedCentral_sigma 2 (by omega)] at h0
    simp [untwistedCentral] at h0
  · intro heq
    have h0 := congrFun heq ⟨0, by omega⟩
    rw [embeddedCentral_tau 2 (by omega)] at h0
    simp [untwistedCentral] at h0

end OMA.P_mo_270572

theorem OMA.solution : type_of% @OMA.S_mo_270572.main :=
  ⟨fun r hr => OMA.P_mo_270572.part1 r hr,
   fun r hr => OMA.P_mo_270572.part2 r hr,
   fun r hr => OMA.P_mo_270572.part3 r hr,
   OMA.P_mo_270572.part4⟩
