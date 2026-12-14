import Mathlib.Data.Complex.Basic

namespace OMA.S_mo_205922

/-!
# Action of CP^∞ on U(∞)

Explicit construction and characterization of the action of `CP^∞ = P(⊕_{n ∈ ℕ} ℂ)` on
`U(∞) = lim_{N → ∞} U(N)` inducing the tensor-product action of `Pic(X) = [X, CP^∞]`
on `K⁻¹(X) = [X, U(∞)]`, compatible with the H-space structure on `CP^∞` up to
explicit continuous paths in `U(∞)`.
-/

/-- Square-shell pairing bijection `ℕ × ℕ → ℕ`. -/
def sqPair (a b : Nat) : Nat :=
  if a < b then b * b + a else a * a + a + b

/-- Inverse of `sqPair`. -/
def sqUnpair (n : Nat) : Nat × Nat :=
  let s := Nat.sqrt n
  if n - s * s < s then (n - s * s, s) else (s, n - s * s - s)

/-- Finite sum `∑_{k < n} f k` in `ℂ`. -/
def sumC : Nat → (Nat → ℂ) → ℂ
  | 0, _ => 0
  | n + 1, f => sumC n f + f n

/-- Kronecker delta matrix entry in `ℂ`. -/
def kronecker (i j : Nat) : ℂ :=
  if i = j then 1 else 0

/-- Matrix multiplication on the top-left `N × N` block. -/
def matMulN (N : Nat) (A B : Nat → Nat → ℂ) (i j : Nat) : ℂ :=
  sumC N (fun k => A i k * B k j)

/-- Conjugate transpose of an infinite matrix. -/
def adjoint (A : Nat → Nat → ℂ) (i j : Nat) : ℂ :=
  starRingEnd ℂ (A j i)

/-- Standard Hermitian inner product on the first `N` coordinates. -/
def innerProd (N : Nat) (u v : Nat → ℂ) : ℂ :=
  sumC N (fun k => starRingEnd ℂ (u k) * v k)

/-- Tensor product of two sequences `ℕ → ℂ` indexed via `sqUnpair`. -/
def vecTensor (u w : Nat → ℂ) (k : Nat) : ℂ :=
  let p := sqUnpair k
  u p.1 * w p.2

/-- A nonzero finitely supported vector in `⊕_{n ∈ ℕ} ℂ`. -/
structure NonzeroFinVec where
  val : Nat → ℂ
  bound : Nat
  support : ∀ n, bound ≤ n → val n = 0
  nonzero : ∃ k, val k ≠ 0

/-- Projective equivalence of nonzero finitely supported vectors. -/
def LineEquiv (u v : NonzeroFinVec) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∀ n, v.val n = c * u.val n

/-- Setoid of projective lines in `⊕_{n ∈ ℕ} ℂ`. -/
def cpSetoid : Setoid NonzeroFinVec where
  r := LineEquiv
  iseqv := {
    refl := fun u => ⟨1, one_ne_zero, fun n => (one_mul (u.val n)).symm⟩
    symm := fun {u v} ⟨c, hc, h⟩ =>
      ⟨c⁻¹, inv_ne_zero hc, fun n => by rw [h n, inv_mul_cancel_left₀ hc]⟩
    trans := fun {u v w} ⟨c₁, hc₁, h₁⟩ ⟨c₂, hc₂, h₂⟩ =>
      ⟨c₂ * c₁, mul_ne_zero hc₂ hc₁, fun n => by rw [h₂ n, h₁ n, mul_assoc]⟩
  }

/-- Infinite complex projective space `CP^∞ = P(⊕_{n ∈ ℕ} ℂ)`. -/
abbrev CPInf : Type := Quotient cpSetoid

/-- Canonical projection `NonzeroFinVec → CPInf`. -/
def cpMk (v : NonzeroFinVec) : CPInf := Quotient.mk cpSetoid v

/-- Basepoint `[e₀] ∈ CP^∞` corresponding to the trivial line bundle. -/
def cpBase : CPInf :=
  cpMk {
    val := fun k => kronecker k 0
    bound := 1
    support := fun n hn => by
      unfold kronecker
      have hne : n ≠ 0 := by omega
      simp [hne]
    nonzero := ⟨0, by simp [kronecker]⟩
  }

/-- Tensor product of two nonzero finitely supported vectors. -/
def tensorFinVec (u v : NonzeroFinVec) : NonzeroFinVec where
  val := vecTensor u.val v.val
  bound := (max u.bound v.bound) * (max u.bound v.bound)
  support := fun k hk => by
    unfold vecTensor sqUnpair
    dsimp only
    set B := max u.bound v.bound
    set s := Nat.sqrt k
    have hBs : B ≤ s := by
      by_contra hlt
      have h1 : s + 1 ≤ B := by omega
      have h2 : (s + 1) * (s + 1) ≤ B * B := Nat.mul_le_mul h1 h1
      have h3 : k < (s + 1) * (s + 1) := Nat.lt_succ_sqrt k
      omega
    by_cases hlt : k - s * s < s
    · simp only [if_pos hlt]
      rw [v.support s (le_trans (le_max_right _ _) hBs), mul_zero]
    · simp only [if_neg hlt]
      rw [u.support s (le_trans (le_max_left _ _) hBs), zero_mul]
  nonzero := by
    rcases u.nonzero with ⟨a, ha⟩
    rcases v.nonzero with ⟨b, hb⟩
    refine ⟨sqPair a b, ?_⟩
    have hunp : sqUnpair (sqPair a b) = (a, b) := by
      unfold sqPair sqUnpair
      by_cases hab : a < b
      · simp only [if_pos hab]
        have hsq : Nat.sqrt (b * b + a) = b := by
          have hle : b * b ≤ b * b + a := Nat.le_add_right _ _
          have hlt : b * b + a < (b + 1) * (b + 1) := by
            have : (b + 1) * (b + 1) = b * b + 2 * b + 1 := by ring
            omega
          have h1 : b ≤ Nat.sqrt (b * b + a) := Nat.le_sqrt.mpr hle
          have h2 : Nat.sqrt (b * b + a) < b + 1 := Nat.sqrt_lt.mpr hlt
          omega
        rw [hsq]
        have hsub : b * b + a - b * b = a := Nat.add_sub_cancel_left _ _
        rw [hsub, if_pos hab]
      · simp only [if_neg hab]
        have hsq : Nat.sqrt (a * a + a + b) = a := by
          have hle : a * a ≤ a * a + a + b := by omega
          have hlt : a * a + a + b < (a + 1) * (a + 1) := by
            have : (a + 1) * (a + 1) = a * a + 2 * a + 1 := by ring
            omega
          have h1 : a ≤ Nat.sqrt (a * a + a + b) := Nat.le_sqrt.mpr hle
          have h2 : Nat.sqrt (a * a + a + b) < a + 1 := Nat.sqrt_lt.mpr hlt
          omega
        rw [hsq]
        have hsub : a * a + a + b - a * a = a + b := by omega
        have hnot : ¬ (a + b < a) := by omega
        rw [hsub, if_neg hnot]
        have hsub2 : a + b - a = b := by omega
        rw [hsub2]
    unfold vecTensor
    rw [hunp]
    exact mul_ne_zero ha hb

/-- H-space multiplication on `CP^∞` induced by the tensor product of lines. -/
def cpMul : CPInf → CPInf → CPInf :=
  Quotient.lift₂ (fun u v => cpMk (tensorFinVec u v))
    (fun u₁ v₁ u₂ v₂ ⟨c₁, hc₁, h₁⟩ ⟨c₂, hc₂, h₂⟩ =>
      Quotient.sound ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, fun k => by
        change vecTensor u₂.val v₂.val k = c₁ * c₂ * vecTensor u₁.val v₁.val k
        unfold vecTensor
        dsimp only
        rw [h₁, h₂]
        ring⟩)

/-- Predicate that an infinite matrix belongs to `U(∞) = ⋃_{N ≥ 0} U(N)`. -/
def IsUnitaryMat (mat : Nat → Nat → ℂ) : Prop :=
  ∃ N : Nat,
    (∀ i j, N ≤ i ∨ N ≤ j → mat i j = kronecker i j) ∧
    (∀ i j, i < N → j < N → matMulN N (adjoint mat) mat i j = kronecker i j) ∧
    (∀ i j, i < N → j < N → matMulN N mat (adjoint mat) i j = kronecker i j)

/-- The infinite unitary group `U(∞) = ⋃_{N ≥ 0} U(N)`. -/
abbrev UInf : Type := { mat : Nat → Nat → ℂ // IsUnitaryMat mat }

/-- Identity matrix in `U(∞)`. -/
def uId : UInf :=
  ⟨kronecker, 0, fun _ _ _ => rfl, fun _ _ hi _ => (Nat.not_lt_zero _ hi).elim,
    fun _ _ hi _ => (Nat.not_lt_zero _ hi).elim⟩

/-- Adjoint (inverse) of an element of `U(∞)`. -/
def uAdj (U : UInf) : UInf :=
  ⟨adjoint U.1, by
    rcases U.2 with ⟨N, hsupp, hL, hR⟩
    refine ⟨N, ?_, ?_, ?_⟩
    · intro i j hij
      unfold adjoint
      rw [hsupp j i hij.symm]
      unfold kronecker
      by_cases h : j = i
      · subst h; simp
      · have h' : i ≠ j := fun he => h he.symm
        simp [h, h']
    · intro i j hi hj
      have hdd : adjoint (adjoint U.1) = U.1 := by
        funext a b; unfold adjoint; exact starRingEnd_self_apply (U.1 a b)
      rw [hdd]
      exact hR i j hi hj
    · intro i j hi hj
      have hdd : adjoint (adjoint U.1) = U.1 := by
        funext a b; unfold adjoint; exact starRingEnd_self_apply (U.1 a b)
      rw [hdd]
      exact hL i j hi hj⟩

/-- Matrix product relation `W = U · V` in `U(∞)`. -/
def IsMatProd (U V W : UInf) : Prop :=
  ∃ N : Nat,
    (∀ i j, N ≤ i ∨ N ≤ j →
      U.1 i j = kronecker i j ∧ V.1 i j = kronecker i j ∧ W.1 i j = kronecker i j) ∧
    (∀ i j, i < N → j < N → matMulN N U.1 V.1 i j = W.1 i j)

/-- Conjugacy relation `U₁ = W · U₂ · W*` in `U(∞)`. -/
def IsConjBy (W U₁ U₂ : UInf) : Prop :=
  ∃ M : UInf, IsMatProd W U₂ M ∧ IsMatProd M (uAdj W) U₁

/-- Operator application relation `U w = y` on `ℕ → ℂ`. -/
def OpApply (U : UInf) (w y : Nat → ℂ) : Prop :=
  ∃ N : Nat,
    (∀ i j, N ≤ i ∨ N ≤ j → U.1 i j = kronecker i j) ∧
    (∀ i, y i = if i < N then sumC N (fun j => U.1 i j * w j) else w i)

/-- A continuous path `[0, 1] → U(∞)` in the direct-limit topology `lim_{M → ∞} U(M)`:
uniformly supported in some finite stratum `U(M)` and entrywise continuous on `[0, 1]`. -/
def IsContPath (γ : ℝ → UInf) : Prop :=
  (∃ M : Nat, ∀ t i j, M ≤ i ∨ M ≤ j → (γ t).1 i j = kronecker i j) ∧
  (∀ i j (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 → |s - t| < δ →
      Complex.normSq ((γ s).1 i j - (γ t).1 i j) < ε)

/--
There exists a unique action `act : CP^∞ → U(∞) → U(∞)` such that:
1. For every `[v] ∈ CP^∞` and `U ∈ U(∞)`, `act [v] U` acts as `U` on `ℂ v ⊗ H₀`
   and as the identity on `(ℂ v)⊥ ⊗ H₀` (inducing the tensor-product action of
   `Pic(X)` on `K⁻¹(X)`);
2. For each `[v] ∈ CP^∞`, `act [v]` is a unitary group homomorphism on `U(∞)`;
3. On every finite stratum `N`, `act [e₀] U` is conjugate to `U` by a uniform
   unitary `W₀ ∈ U(∞)` connected to `I` by a continuous path in `U(∞)`;
4. On every finite stratum `N`, `act [u] (act [v] U)` is conjugate to
   `act ([u] ⊗ [v]) U` by a uniform unitary `W ∈ U(∞)` connected to `I` by a
   continuous path in `U(∞)`.
-/
theorem main :
    ∃ act : CPInf → UInf → UInf,
      (∀ (v : NonzeroFinVec) (U : UInf) (w y : Nat → ℂ),
        OpApply U w y →
        OpApply (act (cpMk v) U) (vecTensor v.val w) (vecTensor v.val y)) ∧
      (∀ (v : NonzeroFinVec) (U : UInf) (u w : Nat → ℂ),
        innerProd v.bound v.val u = 0 →
        OpApply (act (cpMk v) U) (vecTensor u w) (vecTensor u w)) ∧
      (∀ act' : CPInf → UInf → UInf,
        (∀ (v : NonzeroFinVec) (U : UInf) (w y : Nat → ℂ),
          OpApply U w y →
          OpApply (act' (cpMk v) U) (vecTensor v.val w) (vecTensor v.val y)) →
        (∀ (v : NonzeroFinVec) (U : UInf) (u w : Nat → ℂ),
          innerProd v.bound v.val u = 0 →
          OpApply (act' (cpMk v) U) (vecTensor u w) (vecTensor u w)) →
        act' = act) ∧
      (∀ (x : CPInf), act x uId = uId) ∧
      (∀ (x : CPInf) (U₁ U₂ U₃ : UInf),
        IsMatProd U₁ U₂ U₃ → IsMatProd (act x U₁) (act x U₂) (act x U₃)) ∧
      (∀ (x : CPInf) (U : UInf), act x (uAdj U) = uAdj (act x U)) ∧
      (∀ N : Nat, ∃ (W : UInf) (γ : ℝ → UInf),
        IsContPath γ ∧ γ 0 = uId ∧ γ 1 = W ∧
        ∀ U : UInf, (∀ i j, N ≤ i ∨ N ≤ j → U.1 i j = kronecker i j) →
          IsConjBy W (act cpBase U) U) ∧
      (∀ N : Nat, ∃ (W : UInf) (γ : ℝ → UInf),
        IsContPath γ ∧ γ 0 = uId ∧ γ 1 = W ∧
        ∀ (u v : NonzeroFinVec) (U : UInf),
          u.bound ≤ N → v.bound ≤ N →
          (∀ i j, N ≤ i ∨ N ≤ j → U.1 i j = kronecker i j) →
          IsConjBy W (act (cpMk u) (act (cpMk v) U)) (act (cpMul (cpMk u) (cpMk v)) U)) := by
  sorry

end OMA.S_mo_205922
