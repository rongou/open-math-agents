import Mathlib.Data.Rat.Cast.Order

/-!
# Equivariant line bundles over toric varieties (Borel construction ampleness)

Given an n-dimensional projective toric variety X associated to a complete fan Σ
in ℚ^n and an integral piecewise linear support function ψ on Σ defining a
T-equivariant line bundle L on X (where T ≃ (ℂ*)^n), the Borel mixing space
  𝒳_{N+1} := X ×_T (ℂ^{N+1} \ {0})^n → (ℂℙ^N)^n
and its induced line bundle
  ℒ_{N+1} := L ×_T (ℂ^{N+1} \ {0})^n
are themselves toric, with fan Σ_{N+1} in (ℚ^{N+1})^n whose maximal cones are
indexed by pairs (σ, J) (σ a maximal cone of Σ, J : Fin n → Fin (N + 1) the
omitted ray in each ℂℙ^N factor) and support function
  ψ_{N+1}(u) = ψ(-min_k u_{1,k}, ..., -min_k u_{n,k}).

This file formalizes the exact necessary and sufficient criterion for ampleness
(strict convexity of ψ_{N+1} on Σ_{N+1}):
1. For N ≥ 1 (i.e. N + 1 ≥ 2), ψ_{N+1} is strictly convex on Σ_{N+1} iff ψ is
   strictly convex on Σ AND every maximal-cone slope m_σ ∈ ℤ^n lies in the
   strictly positive orthant (m_{σ,i} > 0 for all σ, i).
2. For N = 0 (𝒳_1 ≃ X), ψ_1 is strictly convex iff ψ is strictly convex.
3. For all N, N' ≥ 1, ampleness of ℒ_{N+1} is independent of N.
4. For any strictly convex ψ on a fan with finitely many maximal cones, there
   exists a T-character linearization shift c ∈ ℤ^n making ℒ_{N+1} ample.
5. On fans whose maximal cones have interior points, positivity of all slopes
   for a strictly convex ψ is equivalent to strict coordinatewise monotonicity.
6. Strict separation on ℙ¹: there exists a strictly convex integral PL function
   on the fan of ℙ¹ whose Borel extension ℒ_2 is not ample.
-/

namespace OMA.S_mo_462382

/-- Finite sum of rational numbers indexed by Fin n. -/
def finSum : {n : Nat} → (Fin n → Rat) → Rat
  | 0, _ => 0
  | _ + 1, f => finSum (fun i => f i.castSucc) + f (Fin.last _)

/-- Standard inner product on ℚ^n. -/
def dot {n : Nat} (m v : Fin n → Rat) : Rat :=
  finSum (fun i => m i * v i)

/-- Minimum of a non-empty tuple of rational numbers indexed by Fin (N + 1). -/
def finMin : {N : Nat} → (Fin (N + 1) → Rat) → Rat
  | 0, f => f 0
  | _ + 1, f => min (finMin (fun k => f k.castSucc)) (f (Fin.last _))

/-- A complete fan F in ℚ^n specified by its maximal cones. -/
structure CompleteFan (n : Nat) where
  ConeIdx : Type
  inCone : ConeIdx → (Fin n → Rat) → Prop
  zero_mem : ∀ σ : ConeIdx, inCone σ (fun _ => 0)
  cone_smul : ∀ (σ : ConeIdx) (c : Rat), 0 ≤ c → ∀ v : Fin n → Rat,
    inCone σ v → inCone σ (fun i => c * v i)
  cone_add : ∀ (σ : ConeIdx) (u v : Fin n → Rat),
    inCone σ u → inCone σ v → inCone σ (fun i => u i + v i)
  complete : ∀ v : Fin n → Rat, ∃ σ : ConeIdx, inCone σ v

/-- An integral piecewise linear (support) function on a complete fan F. -/
structure PLFunction {n : Nat} (F : CompleteFan n) where
  val : (Fin n → Rat) → Rat
  slope : F.ConeIdx → (Fin n → Int)
  linear_on_cone : ∀ (σ : F.ConeIdx) (v : Fin n → Rat),
    F.inCone σ v → val v = dot (fun i => (slope σ i : Rat)) v

/-- Strict convexity of ψ on F (the toric ampleness criterion for L on X_F). -/
def IsStrictlyConvex {n : Nat} {F : CompleteFan n} (ψ : PLFunction F) : Prop :=
  ∀ (σ : F.ConeIdx) (v : Fin n → Rat),
    dot (fun i => (ψ.slope σ i : Rat)) v ≤ ψ.val v ∧
    (ψ.val v = dot (fun i => (ψ.slope σ i : Rat)) v ↔ F.inCone σ v)

/-- Positivity of all maximal-cone slopes m_σ ∈ ℤ^n in every coordinate. -/
def AllSlopesPositive {n : Nat} {F : CompleteFan n} (ψ : PLFunction F) : Prop :=
  ∀ (σ : F.ConeIdx) (i : Fin n), 0 < ψ.slope σ i

/-- Fiber projection (ℚ^{N+1})^n → ℚ^n induced by the Borel quotient e_i = -∑_k f_{i,k}. -/
def borelFiberProj {n N : Nat} (u : Fin n → Fin (N + 1) → Rat) : Fin n → Rat :=
  fun i => -finMin (u i)

/-- Standard inner product on the Borel cocharacter space (ℚ^{N+1})^n. -/
def borelDot {n N : Nat} (m u : Fin n → Fin (N + 1) → Rat) : Rat :=
  finSum (fun i => finSum (fun k => m i k * u i k))

/-- Maximal-cone membership for the Borel toric fan F_{N+1} of 𝒳_{N+1}. -/
def borelInCone {n : Nat} (F : CompleteFan n) (N : Nat)
    (σ : F.ConeIdx) (J : Fin n → Fin (N + 1)) (u : Fin n → Fin (N + 1) → Rat) : Prop :=
  F.inCone σ (borelFiberProj u) ∧ ∀ i : Fin n, u i (J i) = finMin (u i)

/-- Maximal-cone linear character of ℒ_{N+1} on the cone (σ, J) of F_{N+1}. -/
def borelSlope {n : Nat} {F : CompleteFan n} (N : Nat) (ψ : PLFunction F)
    (σ : F.ConeIdx) (J : Fin n → Fin (N + 1)) : Fin n → Fin (N + 1) → Int :=
  fun i k => if k = J i then -ψ.slope σ i else 0

/-- Support function ψ_{N+1} of ℒ_{N+1} on the Borel fan F_{N+1}. -/
def borelVal {n N : Nat} {F : CompleteFan n} (ψ : PLFunction F)
    (u : Fin n → Fin (N + 1) → Rat) : Rat :=
  ψ.val (borelFiberProj u)

/-- Strict convexity of ψ_{N+1} on F_{N+1} (toric ampleness of ℒ_{N+1} on 𝒳_{N+1}). -/
def IsBorelStrictlyConvex {n : Nat} {F : CompleteFan n} (N : Nat) (ψ : PLFunction F) : Prop :=
  ∀ (σ : F.ConeIdx) (J : Fin n → Fin (N + 1)) (u : Fin n → Fin (N + 1) → Rat),
    borelDot (fun i k => (borelSlope N ψ σ J i k : Rat)) u ≤ borelVal ψ u ∧
    (borelVal ψ u = borelDot (fun i k => (borelSlope N ψ σ J i k : Rat)) u ↔
      borelInCone F N σ J u)

/-- Twisting the T-linearization of L by a character c ∈ ℤ^n shifts ψ by ⟨c, ·⟩. -/
def shiftPL {n : Nat} {F : CompleteFan n} (ψ : PLFunction F) (c : Fin n → Int) :
    PLFunction F where
  val v := ψ.val v + dot (fun i => (c i : Rat)) v
  slope σ i := ψ.slope σ i + c i
  linear_on_cone σ v hv := by
    rw [ψ.linear_on_cone σ v hv]
    unfold dot
    have hadd : ∀ {k : Nat} (a b : Fin k → Rat),
        finSum (fun i => a i + b i) = finSum a + finSum b := by
      intro k
      induction k with
      | zero =>
        intro a b
        exact (add_zero (0 : Rat)).symm
      | succ k ih =>
        intro a b
        change finSum (fun i => a i.castSucc + b i.castSucc) + (a (Fin.last k) + b (Fin.last k)) =
          (finSum (fun i => a i.castSucc) + a (Fin.last k)) +
          (finSum (fun i => b i.castSucc) + b (Fin.last k))
        rw [ih]
        exact add_add_add_comm _ _ _ _
    rw [← hadd]
    have hcongr : ∀ {k : Nat} (f g : Fin k → Rat),
        (∀ i, f i = g i) → finSum f = finSum g := by
      intro k
      induction k with
      | zero =>
        intro _ _ _
        rfl
      | succ k ih =>
        intro f g hfg
        change finSum (fun i => f i.castSucc) + f (Fin.last k) =
          finSum (fun i => g i.castSucc) + g (Fin.last k)
        rw [ih _ _ (fun i => hfg i.castSucc), hfg (Fin.last k)]
    apply hcongr
    intro i
    dsimp only
    rw [Int.cast_add, add_mul]

/-- Every maximal cone of F admits a point with positive room in each coordinate direction. -/
def HasInteriorPoints {n : Nat} (F : CompleteFan n) : Prop :=
  ∀ σ : F.ConeIdx, ∃ v : Fin n → Rat, F.inCone σ v ∧
    ∀ i : Fin n, ∃ ε : Rat, 0 < ε ∧
      F.inCone σ (fun j => if j = i then v j + ε else v j)

/-- Strict coordinatewise monotonicity of a function ℚ^n → ℚ. -/
def StrictCoordIncreasing {n : Nat} (f : (Fin n → Rat) → Rat) : Prop :=
  ∀ v w : Fin n → Rat,
    (∀ i : Fin n, v i ≤ w i) → (∃ i : Fin n, v i < w i) → f v < f w

/-- Exact characterization of ampleness of the Borel equivariant line bundle
ℒ_{N+1} = L ×_T (ℂ^{N+1} \ {0})^n over 𝒳_{N+1} = X ×_T (ℂ^{N+1} \ {0})^n. -/
theorem main :
    (∀ (n N : Nat) (F : CompleteFan n) (ψ : PLFunction F),
      1 ≤ N →
      (IsBorelStrictlyConvex N ψ ↔ IsStrictlyConvex ψ ∧ AllSlopesPositive ψ)) ∧
    (∀ (n : Nat) (F : CompleteFan n) (ψ : PLFunction F),
      IsBorelStrictlyConvex 0 ψ ↔ IsStrictlyConvex ψ) ∧
    (∀ (n N N' : Nat) (F : CompleteFan n) (ψ : PLFunction F),
      1 ≤ N → 1 ≤ N' →
      (IsBorelStrictlyConvex N ψ ↔ IsBorelStrictlyConvex N' ψ)) ∧
    (∀ (n m N : Nat) (F : CompleteFan n) (e : Fin m → F.ConeIdx) (ψ : PLFunction F),
      (∀ σ : F.ConeIdx, ∃ k : Fin m, e k = σ) →
      IsStrictlyConvex ψ →
      ∃ c : Fin n → Int, IsBorelStrictlyConvex N (shiftPL ψ c)) ∧
    (∀ (n : Nat) (F : CompleteFan n) (ψ : PLFunction F),
      HasInteriorPoints F → IsStrictlyConvex ψ →
      (AllSlopesPositive ψ ↔ StrictCoordIncreasing ψ.val)) ∧
    (∃ (F : CompleteFan 1) (ψ : PLFunction F),
      IsStrictlyConvex ψ ∧ ¬ IsBorelStrictlyConvex 1 ψ) := by
  sorry

end OMA.S_mo_462382
