import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Complex.Basic

namespace OMA.S_mo_348543

open BoundedContinuousFunction Filter

/-!
# Onto-Resolvent vs. Dense-Range Resolvent for Linear Operators (mo-348543)

We formalize the complete mathematical theory of MathOverflow 348543 comparing
the standard onto-resolvent set rho(T) and the dense-range resolvent set rho_d(T)
for a linear operator T : D_T -> X on a complex normed space X:

1. **Inclusion**: rho(T) is always contained in rho_d(T).
2. **Non-empty onto-resolvent implies closed**: If rho(T) is non-empty, then T
   has a closed graph in X x X (valid in every normed space X).
3. **Equivalence for closed (and hence bounded) operators on Banach spaces**:
   When X is complete and T is closed (in particular, when T is globally defined
   and bounded), rho(T) = rho_d(T).
4. **Separation on the Banach space c_0(N, C)** (Examples 1 and 2 of mo-348543):
   - ex1Op (identity restricted to c_00): 0 in rho_d, 0 not in rho, not closed,
     yet closable.
   - ex2Op (inverse of R g = g - g(0) h restricted to c_00, h_n = 2^{-n}):
     0 in rho_d, rho(ex2Op) is empty, not closed, and not closable.
5. **Sharpness of completeness of X** (Example 3):
   On the incomplete normed space c_00 (with the sup-norm), the globally defined,
   bounded (hence closed) operator (T x)_0 = x_0, (T x)_{n+1} = x_{n+1} - (1/2) x_n
   satisfies 0 in rho_d(T) yet 0 not in rho(T).
-/

/-- A linear operator T : D_T -> X defined on a linear subspace D_T of a complex normed space X. -/
structure LinearOp (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] where
  dom : Submodule ℂ X
  toFun : dom →ₗ[ℂ] X

/-- The shifted operator T - lam * I on D_T. -/
def shiftOp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : LinearOp X) (lam : ℂ) : T.dom →ₗ[ℂ] X :=
  T.toFun - lam • T.dom.subtype

/-- Definition 1 (onto-resolvent): T - lam * I is injective, surjective, with bounded inverse. -/
def InResolventSet {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : LinearOp X) (lam : ℂ) : Prop :=
  Function.Injective (shiftOp T lam) ∧
  Function.Surjective (shiftOp T lam) ∧
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : T.dom, ‖(x : X)‖ ≤ C * ‖shiftOp T lam x‖

/-- Definition 2 (dense-range resolvent): T - lam * I is injective, dense range, bounded inverse. -/
def InDResolventSet {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : LinearOp X) (lam : ℂ) : Prop :=
  Function.Injective (shiftOp T lam) ∧
  Dense (Set.range (shiftOp T lam)) ∧
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : T.dom, ‖(x : X)‖ ≤ C * ‖shiftOp T lam x‖

/-- Graph of a linear operator T in X x X. -/
def opGraph {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (T : LinearOp X) : Set (X × X) :=
  {p : X × X | ∃ h : p.1 ∈ T.dom, T.toFun ⟨p.1, h⟩ = p.2}

/-- A linear operator is closed if its graph is closed in X x X. -/
def IsClosedOp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (T : LinearOp X) : Prop :=
  IsClosed (opGraph T)

/-- A linear operator is closable if the closure of its graph contains no (0, y) with y != 0. -/
def IsClosableOp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (T : LinearOp X) : Prop :=
  ∀ y : X, ((0 : X), y) ∈ closure (opGraph T) → y = 0

/-- The Banach space c_0(N, C) as a submodule of bounded sequences (N ->_b C). -/
def c0Space : Submodule ℂ (ℕ →ᵇ ℂ) where
  carrier := {f : ℕ →ᵇ ℂ | Tendsto f atTop (nhds 0)}
  add_mem' := fun {f g} hf hg => by
    have h : Tendsto (fun n : ℕ => f n + g n) atTop (nhds (0 + 0)) := hf.add hg
    rw [add_zero] at h
    exact h
  zero_mem' := tendsto_const_nhds
  smul_mem' := fun c {f} hf => by
    have h : Tendsto (fun n : ℕ => c * f n) atTop (nhds (c * 0)) := hf.const_mul c
    rw [mul_zero] at h
    exact h

/-- The proper dense subspace c_00 of finitely supported sequences inside c_0(N, C). -/
def c00Submodule : Submodule ℂ c0Space where
  carrier := {f : c0Space | ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (f : ℕ →ᵇ ℂ) n = 0}
  add_mem' := fun {f g} ⟨Nf, hf⟩ ⟨Ng, hg⟩ =>
    ⟨max Nf Ng, fun n hn => by
      change (f : ℕ →ᵇ ℂ) n + (g : ℕ →ᵇ ℂ) n = 0
      rw [hf n (le_trans (le_max_left _ _) hn), hg n (le_trans (le_max_right _ _) hn), add_zero]⟩
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  smul_mem' := fun c {f} ⟨Nf, hf⟩ =>
    ⟨Nf, fun n hn => by
      change c * (f : ℕ →ᵇ ℂ) n = 0
      rw [hf n hn, mul_zero]⟩

/-- Example 1: identity operator on c_0(N, C) restricted to the proper dense subspace c_00. -/
noncomputable def ex1Op : LinearOp c0Space where
  dom := c00Submodule
  toFun := c00Submodule.subtype

/-- The geometric decay vector h_n = (1/2)^n in c_0(N, C). -/
noncomputable def ex2Vec : c0Space :=
  ⟨BoundedContinuousFunction.mkOfBound
      ⟨fun n : ℕ => Complex.ofReal ((1 / 2 : ℝ) ^ n), continuous_of_discreteTopology⟩ 1
      (fun m n => by
        change dist (Complex.ofReal ((1 / 2 : ℝ) ^ m)) (Complex.ofReal ((1 / 2 : ℝ) ^ n)) ≤ 1
        rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
        have hm : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
        have hn : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
        have hm1 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hn1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        constructor <;> linarith),
   by
     have hreal : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
       tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
     have hc : Tendsto (fun n : ℕ => Complex.ofReal ((1 / 2 : ℝ) ^ n)) atTop (nhds (Complex.ofReal 0)) :=
       (Complex.continuous_ofReal.tendsto 0).comp hreal
     rw [Complex.ofReal_zero] at hc
     exact hc⟩

/-- The bounded operator R g = g - g(0) * h on c_0(N, C). -/
noncomputable def ex2R : c0Space →ₗ[ℂ] c0Space where
  toFun g := g - ((g : ℕ →ᵇ ℂ) 0) • ex2Vec
  map_add' g1 g2 := by
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro n
    change (g1 : ℕ →ᵇ ℂ) n + (g2 : ℕ →ᵇ ℂ) n -
           ((g1 : ℕ →ᵇ ℂ) 0 + (g2 : ℕ →ᵇ ℂ) 0) * (ex2Vec : ℕ →ᵇ ℂ) n =
           ((g1 : ℕ →ᵇ ℂ) n - (g1 : ℕ →ᵇ ℂ) 0 * (ex2Vec : ℕ →ᵇ ℂ) n) +
           ((g2 : ℕ →ᵇ ℂ) n - (g2 : ℕ →ᵇ ℂ) 0 * (ex2Vec : ℕ →ᵇ ℂ) n)
    ring
  map_smul' c g := by
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro n
    change c * (g : ℕ →ᵇ ℂ) n - (c * (g : ℕ →ᵇ ℂ) 0) * (ex2Vec : ℕ →ᵇ ℂ) n =
           c * ((g : ℕ →ᵇ ℂ) n - (g : ℕ →ᵇ ℂ) 0 * (ex2Vec : ℕ →ᵇ ℂ) n)
    ring

/-- Example 2: A = (R|_{c_00})^{-1} on D_A = R(c_00) inside c_0(N, C). -/
noncomputable def ex2Op : LinearOp c0Space where
  dom := Submodule.map ex2R c00Submodule
  toFun :=
    { toFun := fun x => Classical.choose x.2
      map_add' := fun x y => by
        have h1 := Classical.choose_spec x.2
        have h2 := Classical.choose_spec y.2
        have h3 := Classical.choose_spec (x + y).2
        have hmem : Classical.choose (x + y).2 - (Classical.choose x.2 + Classical.choose y.2) ∈
            c00Submodule :=
          c00Submodule.sub_mem h3.1 (c00Submodule.add_mem h1.1 h2.1)
        have hker : ex2R (Classical.choose (x + y).2 - (Classical.choose x.2 + Classical.choose y.2)) = 0 := by
          rw [map_sub, map_add, h1.2, h2.2, h3.2]; exact sub_self _
        rcases hmem with ⟨N, hN⟩
        have hg0 : ((Classical.choose (x + y).2 - (Classical.choose x.2 + Classical.choose y.2) :
            c0Space) : ℕ →ᵇ ℂ) 0 = 0 := by
          have hval := congrArg (fun f : c0Space => (f : ℕ →ᵇ ℂ) N) hker
          change ((Classical.choose (x + y).2 - (Classical.choose x.2 + Classical.choose y.2) :
              c0Space) : ℕ →ᵇ ℂ) N -
            ((Classical.choose (x + y).2 - (Classical.choose x.2 + Classical.choose y.2) :
              c0Space) : ℕ →ᵇ ℂ) 0 * Complex.ofReal ((1 / 2 : ℝ) ^ N) = 0 at hval
          rw [hN N (le_refl N), zero_sub, neg_eq_zero] at hval
          have hpow : Complex.ofReal ((1 / 2 : ℝ) ^ N) ≠ 0 := by
            rw [ne_eq, Complex.ofReal_eq_zero]; positivity
          exact (mul_eq_zero.mp hval).resolve_right hpow
        have hdiff : Classical.choose (x + y).2 - (Classical.choose x.2 + Classical.choose y.2) = 0 := by
          apply Subtype.ext
          apply BoundedContinuousFunction.ext
          intro n
          have hval := congrArg (fun f : c0Space => (f : ℕ →ᵇ ℂ) n) hker
          change ((Classical.choose (x + y).2 - (Classical.choose x.2 + Classical.choose y.2) :
              c0Space) : ℕ →ᵇ ℂ) n -
            ((Classical.choose (x + y).2 - (Classical.choose x.2 + Classical.choose y.2) :
              c0Space) : ℕ →ᵇ ℂ) 0 * Complex.ofReal ((1 / 2 : ℝ) ^ n) = 0 at hval
          rw [hg0, zero_mul, sub_zero] at hval
          exact hval
        exact sub_eq_zero.mp hdiff
      map_smul' := fun c x => by
        have h1 := Classical.choose_spec x.2
        have h2 := Classical.choose_spec (c • x).2
        have hmem : Classical.choose (c • x).2 - c • Classical.choose x.2 ∈ c00Submodule :=
          c00Submodule.sub_mem h2.1 (c00Submodule.smul_mem c h1.1)
        have hker : ex2R (Classical.choose (c • x).2 - c • Classical.choose x.2) = 0 := by
          rw [map_sub, map_smul, h1.2, h2.2]; exact sub_self _
        rcases hmem with ⟨N, hN⟩
        have hg0 : ((Classical.choose (c • x).2 - c • Classical.choose x.2 : c0Space) : ℕ →ᵇ ℂ) 0 = 0 := by
          have hval := congrArg (fun f : c0Space => (f : ℕ →ᵇ ℂ) N) hker
          change ((Classical.choose (c • x).2 - c • Classical.choose x.2 : c0Space) : ℕ →ᵇ ℂ) N -
            ((Classical.choose (c • x).2 - c • Classical.choose x.2 : c0Space) : ℕ →ᵇ ℂ) 0 *
              Complex.ofReal ((1 / 2 : ℝ) ^ N) = 0 at hval
          rw [hN N (le_refl N), zero_sub, neg_eq_zero] at hval
          have hpow : Complex.ofReal ((1 / 2 : ℝ) ^ N) ≠ 0 := by
            rw [ne_eq, Complex.ofReal_eq_zero]; positivity
          exact (mul_eq_zero.mp hval).resolve_right hpow
        have hdiff : Classical.choose (c • x).2 - c • Classical.choose x.2 = 0 := by
          apply Subtype.ext
          apply BoundedContinuousFunction.ext
          intro n
          have hval := congrArg (fun f : c0Space => (f : ℕ →ᵇ ℂ) n) hker
          change ((Classical.choose (c • x).2 - c • Classical.choose x.2 : c0Space) : ℕ →ᵇ ℂ) n -
            ((Classical.choose (c • x).2 - c • Classical.choose x.2 : c0Space) : ℕ →ᵇ ℂ) 0 *
              Complex.ofReal ((1 / 2 : ℝ) ^ n) = 0 at hval
          rw [hg0, zero_mul, sub_zero] at hval
          exact hval
        exact sub_eq_zero.mp hdiff }

/-- Example 3: globally defined bounded operator (T x)_0 = x_0, (T x)_{n+1} = x_{n+1} - (1/2) x_n
    on the incomplete normed space c_00. -/
noncomputable def ex3Op : LinearOp c00Submodule where
  dom := ⊤
  toFun :=
    { toFun := fun x =>
        let f : ℕ →ᵇ ℂ := x.1.1.1
        ⟨⟨BoundedContinuousFunction.mkOfBound
            ⟨fun n : ℕ =>
              match n with
              | 0 => f 0
              | k + 1 => f (k + 1) - (1 / 2 : ℂ) * f k,
             continuous_of_discreteTopology⟩
            (3 * ‖f‖)
            (fun m n => by
              have hbd : ∀ k : ℕ,
                  ‖(match k with
                    | 0 => f 0
                    | j + 1 => f (j + 1) - (1 / 2 : ℂ) * f j)‖ ≤ (3 / 2 : ℝ) * ‖f‖ := by
                intro k
                cases k with
                | zero =>
                  have h0 := BoundedContinuousFunction.norm_coe_le_norm f 0
                  have hnn : 0 ≤ ‖f‖ := norm_nonneg _
                  linarith
                | succ j =>
                  have h1 := BoundedContinuousFunction.norm_coe_le_norm f (j + 1)
                  have h2 := BoundedContinuousFunction.norm_coe_le_norm f j
                  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
                  calc
                    ‖f (j + 1) - (1 / 2 : ℂ) * f j‖
                        ≤ ‖f (j + 1)‖ + ‖(1 / 2 : ℂ) * f j‖ := norm_sub_le _ _
                    _ = ‖f (j + 1)‖ + (1 / 2 : ℝ) * ‖f j‖ := by rw [norm_mul, hhalf]
                    _ ≤ (3 / 2 : ℝ) * ‖f‖ := by linarith
              calc
                dist _ _ ≤ ‖_‖ + ‖_‖ := dist_le_norm_add_norm _ _
                _ ≤ (3 / 2 : ℝ) * ‖f‖ + (3 / 2 : ℝ) * ‖f‖ := add_le_add (hbd m) (hbd n)
                _ = 3 * ‖f‖ := by ring),
          by
            have hx : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f n = 0 := x.1.2
            rcases hx with ⟨N, hN⟩
            refine tendsto_atTop_of_eventually_const (i₀ := N + 1) fun n hn => ?_
            cases n with
            | zero => omega
            | succ k =>
              change f (k + 1) - (1 / 2 : ℂ) * f k = 0
              rw [hN (k + 1) (by omega), hN k (by omega), mul_zero, sub_zero]⟩,
         by
           have hx : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f n = 0 := x.1.2
           rcases hx with ⟨N, hN⟩
           refine ⟨N + 1, fun n hn => ?_⟩
           cases n with
           | zero => omega
           | succ k =>
             change f (k + 1) - (1 / 2 : ℂ) * f k = 0
             rw [hN (k + 1) (by omega), hN k (by omega), mul_zero, sub_zero]⟩
      map_add' := fun x y => by
        apply Subtype.ext
        apply Subtype.ext
        apply BoundedContinuousFunction.ext
        intro n
        cases n with
        | zero => rfl
        | succ k =>
          change (x.1.1.1 (k + 1) + y.1.1.1 (k + 1)) -
            (1 / 2 : ℂ) * (x.1.1.1 k + y.1.1.1 k) =
            (x.1.1.1 (k + 1) - (1 / 2 : ℂ) * x.1.1.1 k) +
            (y.1.1.1 (k + 1) - (1 / 2 : ℂ) * y.1.1.1 k)
          ring
      map_smul' := fun c x => by
        apply Subtype.ext
        apply Subtype.ext
        apply BoundedContinuousFunction.ext
        intro n
        cases n with
        | zero => rfl
        | succ k =>
          change c * x.1.1.1 (k + 1) - (1 / 2 : ℂ) * (c * x.1.1.1 k) =
            c * (x.1.1.1 (k + 1) - (1 / 2 : ℂ) * x.1.1.1 k)
          ring }

theorem main :
    -- (1) Onto-resolvent is always contained in dense-range resolvent
    (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (T : LinearOp X) (lam : ℂ),
      InResolventSet T lam → InDResolventSet T lam) ∧
    -- (2) Non-empty onto-resolvent implies closed graph (in any normed space)
    (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (T : LinearOp X),
      (∃ lam : ℂ, InResolventSet T lam) → IsClosedOp T) ∧
    -- (3) On a Banach space, closed (and hence bounded globally-defined) operators have rho = rho_d
    (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (T : LinearOp X),
      IsClosedOp T → ∀ lam : ℂ, InResolventSet T lam ↔ InDResolventSet T lam) ∧
    (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (T : LinearOp X),
      T.dom = ⊤ → (∃ M : ℝ, 0 ≤ M ∧ ∀ x : T.dom, ‖T.toFun x‖ ≤ M * ‖(x : X)‖) →
      IsClosedOp T ∧ ∀ lam : ℂ, InResolventSet T lam ↔ InDResolventSet T lam) ∧
    -- (4) Separation on the Banach space c_0(N, C): Examples 1 (closable) and 2 (non-closable)
    (CompleteSpace c0Space ∧
     (InDResolventSet ex1Op 0 ∧ ¬ InResolventSet ex1Op 0 ∧
      ¬ IsClosedOp ex1Op ∧ IsClosableOp ex1Op) ∧
     (InDResolventSet ex2Op 0 ∧ (∀ lam : ℂ, ¬ InResolventSet ex2Op lam) ∧
      ¬ IsClosedOp ex2Op ∧ ¬ IsClosableOp ex2Op)) ∧
    -- (5) Sharpness of completeness: globally defined bounded closed operator on incomplete c_00
    (ex3Op.dom = ⊤ ∧
     (∃ M : ℝ, 0 ≤ M ∧ ∀ x : ex3Op.dom, ‖ex3Op.toFun x‖ ≤ M * ‖(x : c00Submodule)‖) ∧
     IsClosedOp ex3Op ∧ InDResolventSet ex3Op 0 ∧ ¬ InResolventSet ex3Op 0) := by
  sorry

end OMA.S_mo_348543
