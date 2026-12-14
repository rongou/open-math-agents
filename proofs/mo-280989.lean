import OMAStatements.S_mo_280989
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Abel

/-!
# Proof of MO 280989: Two-Term DGLA Controlling Deformations of Non-Associative Algebras

We construct the canonical two-term DGLA `L` with `L.g0 = Module.End k V` and
`L.g1 = (V →ₗ[k] V →ₗ[k] V)`, develop the formal exponential of commuting degree-raising
linear operators on formal power series over a `ℚ`-algebra `k`, and prove:

1. `DeformEquiv star' star ↔ DGLAGaugeEquiv L (perturb star') (perturb star)`.
2. The order-`r` obstruction in `H¹(L) = L.g1 / range L.d`.
3. Formal rigidity when `L.d` is surjective (`H¹(L) = 0`).
-/

namespace OMA.P_mo_280989

open OMA.S_mo_280989

universe u v

section TwoTermConstruction

variable (k : Type u) [CommRing k] (V : Type v) [AddCommGroup V] [Module k V]

/-- Commutator bracket `[f, g] = f ∘ g - g ∘ f` on `Module.End k V`. -/
def endBracket : Module.End k V →ₗ[k] Module.End k V →ₗ[k] Module.End k V :=
  LinearMap.mk₂ k (fun f g => f.comp g - g.comp f)
    (fun f₁ f₂ g => by ext a; simp; abel)
    (fun c f g => by ext a; simp [smul_sub])
    (fun f g₁ g₂ => by ext a; simp; abel)
    (fun c f g => by ext a; simp [smul_sub])

/-- Adjoint action of `Module.End k V` on bilinear maps `V →ₗ[k] V →ₗ[k] V`:
`([f, x]) a b = f (x a b) - x (f a) b - x a (f b)`. -/
def bilinActionAux (f : Module.End k V) (x : V →ₗ[k] V →ₗ[k] V) : V →ₗ[k] V →ₗ[k] V :=
  LinearMap.mk₂ k (fun a b => f (x a b) - x (f a) b - x a (f b))
    (fun a₁ a₂ b => by simp; abel)
    (fun c a b => by simp [smul_sub])
    (fun a b₁ b₂ => by simp; abel)
    (fun c a b => by simp [smul_sub])

/-- Bilinear map `(f, x) ↦ [f, x]` giving the `g0`-module structure on `g1`. -/
def bilinAction : Module.End k V →ₗ[k] (V →ₗ[k] V →ₗ[k] V) →ₗ[k] (V →ₗ[k] V →ₗ[k] V) :=
  LinearMap.mk₂ k (bilinActionAux k V)
    (fun f₁ f₂ x => by ext a b; simp [bilinActionAux]; abel)
    (fun c f x => by ext a b; simp [bilinActionAux, smul_sub])
    (fun f x₁ x₂ => by ext a b; simp [bilinActionAux]; abel)
    (fun c f x => by ext a b; simp [bilinActionAux, smul_sub])

/-- The canonical two-term DGLA controlling deformations of an arbitrary (not necessarily
associative) bilinear product `μ : V →ₗ[k] V →ₗ[k] V`. -/
abbrev nonAssocDGLA (μ : V →ₗ[k] V →ₗ[k] V) : TwoTermDGLA.{u, v} k where
  g0 := Module.End k V
  g1 := V →ₗ[k] V →ₗ[k] V
  bracket00 := endBracket k V
  bracket01 := bilinAction k V
  d := (bilinAction k V).flip μ
  bracket00_self := fun f => by ext a; simp [endBracket]
  jacobi00 := fun f g h => by ext a; simp [endBracket]; abel
  jacobi01 := fun f g x => by ext a b; simp [endBracket, bilinAction, bilinActionAux]; abel
  d_bracket00 := fun f g => by ext a b; simp [endBracket, bilinAction, bilinActionAux]; abel

end TwoTermConstruction

section DegRaising

variable {k : Type u} [CommRing k]
variable {M : Type v} [AddCommGroup M] [Module k M]

/-- A `k`-linear operator on formal series `ℕ → M` is degree-raising if it shifts vanishing
orders strictly upward. -/
def IsDegRaising (T : (ℕ → M) →ₗ[k] (ℕ → M)) : Prop :=
  ∀ (n : ℕ) (y : ℕ → M), (∀ i < n, y i = 0) → ∀ i ≤ n, T y i = 0

lemma isDegRaising_neg {T : (ℕ → M) →ₗ[k] (ℕ → M)} (hT : IsDegRaising T) :
    IsDegRaising (-T) := by
  intro n y hy i hi
  simp [hT n y hy i hi]

lemma isDegRaising_add {A B : (ℕ → M) →ₗ[k] (ℕ → M)}
    (hA : IsDegRaising A) (hB : IsDegRaising B) : IsDegRaising (A + B) := by
  intro n y hy i hi
  simp [hA n y hy i hi, hB n y hy i hi]

lemma iterate_eq_zero_of_lt_add {T : (ℕ → M) →ₗ[k] (ℕ → M)} (hT : IsDegRaising T) :
    ∀ (r d : ℕ) (y : ℕ → M), (∀ i < d, y i = 0) → ∀ i < d + r, (T^[r] y) i = 0
  | 0, d, y, hy, i, hi => hy i hi
  | r + 1, d, y, hy, i, hi => by
      rw [Function.iterate_succ_apply']
      have hih : ∀ j < d + r, (T^[r] y) j = 0 := iterate_eq_zero_of_lt_add hT r d y hy
      exact hT (d + r) (T^[r] y) hih i (Nat.lt_succ_iff.mp (by omega))

lemma iterate_eq_zero_of_lt {T : (ℕ → M) →ₗ[k] (ℕ → M)} (hT : IsDegRaising T)
    (r : ℕ) (y : ℕ → M) (m : ℕ) (hm : m < r) : (T^[r] y) m = 0 :=
  iterate_eq_zero_of_lt_add hT r 0 y (fun _ h => absurd h (Nat.not_lt_zero _)) m (by omega)

lemma iterate_congr_upto {T : (ℕ → M) →ₗ[k] (ℕ → M)} (hT : IsDegRaising T)
    (r m : ℕ) (y₁ y₂ : ℕ → M) (h : ∀ i ≤ m, y₁ i = y₂ i) :
    (T^[r] y₁) m = (T^[r] y₂) m := by
  have hsub : ∀ i ≤ m, (T^[r] (y₁ - y₂)) i = 0 := by
    have h0 : ∀ i < m + 1, (y₁ - y₂) i = 0 := fun i hi => by
      simp [Pi.sub_apply, h i (Nat.lt_succ_iff.mp hi)]
    intro i hi
    exact iterate_eq_zero_of_lt_add hT r (m + 1) (y₁ - y₂) h0 i (by omega)
  have hlin : ∀ (n : ℕ) (a b : ℕ → M), T^[n] (a - b) = T^[n] a - T^[n] b := by
    intro n
    induction n with
    | zero => intro a b; rfl
    | succ n ih =>
        intro a b
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', ih, map_sub]
  have hz := hsub m le_rfl
  rw [hlin] at hz
  exact sub_eq_zero.mp hz

lemma iterate_linear_sum (T : (ℕ → M) →ₗ[k] (ℕ → M)) :
    ∀ (r : ℕ) {ι : Type*} (s : Finset ι) (f : ι → ℕ → M),
      T^[r] (∑ i ∈ s, f i) = ∑ i ∈ s, T^[r] (f i)
  | 0, _, _, _ => rfl
  | r + 1, _, s, f => by
      rw [Function.iterate_succ_apply', iterate_linear_sum T r s f, map_sum]
      simp only [Function.iterate_succ_apply']

lemma iterate_linear_smul (T : (ℕ → M) →ₗ[k] (ℕ → M)) :
    ∀ (r : ℕ) (c : k) (y : ℕ → M), T^[r] (c • y) = c • T^[r] y
  | 0, _, _ => rfl
  | r + 1, c, y => by
      rw [Function.iterate_succ_apply', iterate_linear_smul T r c y, map_smul]
      simp only [Function.iterate_succ_apply']

lemma iterate_add_comm {A B : (ℕ → M) →ₗ[k] (ℕ → M)} (hAB : ∀ y, A (B y) = B (A y)) :
    ∀ (n : ℕ) (y : ℕ → M),
      (A + B)^[n] y = ∑ r ∈ Finset.range (n + 1), (n.choose r : ℕ) • (A^[r] (B^[n - r] y)) := by
  have hcomm_iter : ∀ (r : ℕ) (y : ℕ → M), A^[r] (B y) = B (A^[r] y) := by
    intro r
    induction r with
    | zero => intro y; rfl
    | succ r ih =>
        intro y
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hAB]
  intro n
  induction n with
  | zero => intro y; simp
  | succ n ih =>
      intro y
      rw [Function.iterate_succ_apply', ih]
      change A (∑ r ∈ Finset.range (n + 1), (n.choose r : ℕ) • (A^[r] (B^[n - r] y))) +
        B (∑ r ∈ Finset.range (n + 1), (n.choose r : ℕ) • (A^[r] (B^[n - r] y))) = _
      rw [map_sum, map_sum]
      have hA : ∑ r ∈ Finset.range (n + 1), A ((n.choose r : ℕ) • (A^[r] (B^[n - r] y))) =
          ∑ r ∈ Finset.range (n + 1), (n.choose r : ℕ) • (A^[r + 1] (B^[n - r] y)) := by
        apply Finset.sum_congr rfl
        intro r _
        rw [map_nsmul, ← Function.iterate_succ_apply' A r]
      have hB : ∑ r ∈ Finset.range (n + 1), B ((n.choose r : ℕ) • (A^[r] (B^[n - r] y))) =
          ∑ r ∈ Finset.range (n + 1), (n.choose r : ℕ) • (A^[r] (B^[n + 1 - r] y)) := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [Finset.mem_range] at hr
        have hsub : n + 1 - r = (n - r) + 1 := by omega
        rw [hsub, map_nsmul, ← hcomm_iter, ← Function.iterate_succ_apply' B (n - r)]
      rw [hA, hB]
      rw [Finset.sum_range_succ' (fun r => (n.choose r : ℕ) • (A^[r] (B^[n + 1 - r] y)))]
      rw [Finset.sum_range_succ (fun r => (n.choose r : ℕ) • (A^[r + 1] (B^[n - r] y)))]
      rw [Finset.sum_range_succ' (fun r => ((n + 1).choose r : ℕ) • (A^[r] (B^[n + 1 - r] y)))]
      rw [Finset.sum_range_succ (fun r => ((n + 1).choose (r + 1) : ℕ) •
        (A^[r + 1] (B^[n + 1 - (r + 1)] y)))]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_self, Nat.sub_zero,
        Nat.succ_sub_succ_eq_sub]
      have hmid :
          (∑ x ∈ Finset.range n, (n.choose x : ℕ) • A^[x + 1] (B^[n - x] y)) +
          (∑ x ∈ Finset.range n, (n.choose (x + 1) : ℕ) • A^[x + 1] (B^[n - x] y)) =
          ∑ x ∈ Finset.range n,
            ((n + 1).choose (x + 1) : ℕ) • A^[x + 1] (B^[n - x] y) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x _
        rw [← add_nsmul, Nat.choose_succ_succ]
      rw [← hmid]
      abel

end DegRaising

section DegRaisingExp

variable {k : Type u} [CommRing k] [Algebra ℚ k]
variable {M : Type v} [AddCommGroup M] [Module k M]

/-- Scalar coefficient `1 / r!` in `k`. -/
noncomputable def invFact (k : Type u) [CommRing k] [Algebra ℚ k] (r : ℕ) : k :=
  algebraMap ℚ k ((r.factorial : ℚ)⁻¹)

lemma invFact_choose (n r : ℕ) (hr : r ≤ n) :
    invFact k n * (n.choose r : k) = invFact k r * invFact k (n - r) := by
  unfold invFact
  have hnat : (n.choose r : ℚ) * (r.factorial : ℚ) * ((n - r).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hr
  have hr0 : (r.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  have hnr0 : ((n - r).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - r)
  have hn0 : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hq : (n.factorial : ℚ)⁻¹ * (n.choose r : ℚ) =
      (r.factorial : ℚ)⁻¹ * ((n - r).factorial : ℚ)⁻¹ := by
    apply mul_left_cancel₀ hn0
    calc
      (n.factorial : ℚ) * ((n.factorial : ℚ)⁻¹ * (n.choose r : ℚ))
          = (n.choose r : ℚ) := by rw [← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
      _ = (n.factorial : ℚ) * ((r.factorial : ℚ)⁻¹ * ((n - r).factorial : ℚ)⁻¹) := by
          rw [← hnat]
          calc
            (n.choose r : ℚ) = (n.choose r : ℚ) * ((r.factorial : ℚ) * (r.factorial : ℚ)⁻¹) *
                (((n - r).factorial : ℚ) * ((n - r).factorial : ℚ)⁻¹) := by
                  rw [mul_inv_cancel₀ hr0, mul_inv_cancel₀ hnr0, mul_one, mul_one]
            _ = (n.choose r : ℚ) * (r.factorial : ℚ) * ((n - r).factorial : ℚ) *
                ((r.factorial : ℚ)⁻¹ * ((n - r).factorial : ℚ)⁻¹) := by
                  simp only [mul_assoc, mul_left_comm]
  have hmap := congrArg (algebraMap ℚ k) hq
  simpa only [map_mul, map_natCast] using hmap

/-- Formal exponential of a linear operator `T` on `ℕ → M`, truncated at degree `m`. -/
noncomputable def expOp (T : (ℕ → M) →ₗ[k] (ℕ → M)) : (ℕ → M) →ₗ[k] (ℕ → M) where
  toFun y m := ∑ r ∈ Finset.range (m + 1), invFact k r • (T^[r] y m)
  map_add' y₁ y₂ := by
    funext m
    have hlin : ∀ (r : ℕ), T^[r] (y₁ + y₂) = T^[r] y₁ + T^[r] y₂ := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih => simp only [Function.iterate_succ_apply', ih, map_add]
    simp only [Pi.add_apply, hlin, smul_add, Finset.sum_add_distrib]
  map_smul' c y := by
    funext m
    have hlin : ∀ (r : ℕ), T^[r] (c • y) = c • T^[r] y := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih => simp only [Function.iterate_succ_apply', ih, map_smul]
    simp only [Pi.smul_apply, hlin, RingHom.id_apply, Finset.smul_sum, smul_comm c]

lemma expOp_zero (y : ℕ → M) : expOp (0 : (ℕ → M) →ₗ[k] (ℕ → M)) y = y := by
  funext m
  simp only [expOp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single 0]
  · simp [invFact]
  · intro r _ hr
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
    simp [Function.iterate_succ_apply']
  · simp

lemma expOp_eq_sum_of_ge {T : (ℕ → M) →ₗ[k] (ℕ → M)} (hT : IsDegRaising T)
    (y : ℕ → M) {m N : ℕ} (hN : m ≤ N) :
    expOp T y m = ∑ r ∈ Finset.range (N + 1), invFact k r • (T^[r] y m) := by
  simp only [expOp, LinearMap.coe_mk, AddHom.coe_mk]
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN))
  intro r hr hrm
  rw [Finset.mem_range] at hr hrm
  rw [iterate_eq_zero_of_lt hT r y m (by omega), smul_zero]

/-- `exp(A + B) = exp(A) ∘ exp(B)` for commuting degree-raising operators on `ℕ → M`. -/
theorem expOp_add {A B : (ℕ → M) →ₗ[k] (ℕ → M)}
    (hA : IsDegRaising A) (hB : IsDegRaising B) (hAB : ∀ y, A (B y) = B (A y))
    (y : ℕ → M) : expOp (A + B) y = expOp A (expOp B y) := by
  funext m
  simp only [expOp, LinearMap.coe_mk, AddHom.coe_mk]
  have hLHS :
      ∑ n ∈ Finset.range (m + 1), invFact k n • ((A + B)^[n] y m) =
      ∑ r ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1 - r),
        invFact k r • (invFact k j • (A^[r] (B^[j] y) m)) := by
    have h1 :
        ∑ n ∈ Finset.range (m + 1), invFact k n • ((A + B)^[n] y m) =
        ∑ n ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (n + 1),
          invFact k r • (invFact k (n - r) • (A^[r] (B^[n - r] y) m)) := by
      apply Finset.sum_congr rfl
      intro n _
      rw [iterate_add_comm hAB n y, Finset.sum_apply, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mem_range] at hr
      rw [Pi.smul_apply, ← Nat.cast_smul_eq_nsmul k (n.choose r), smul_smul,
        invFact_choose n r (Nat.lt_succ_iff.mp hr), mul_smul]
    rw [h1]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      have h2 : p₁.2 = p₂.2 := congrArg Sigma.fst heq
      have h1' : p₁.1 - p₁.2 = p₂.1 - p₂.2 := by
        simpa [Sigma.ext_iff, h2] using heq
      exact Sigma.ext (by omega) (heq_of_eq h2)
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      refine ⟨⟨q.1 + q.2, q.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · simp
    · intro p _
      rfl
  rw [hLHS]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mem_range] at hr
  have hcongr :
      A^[r] (fun p => ∑ j ∈ Finset.range (p + 1), invFact k j • (B^[j] y p)) m =
      A^[r] (fun p => ∑ j ∈ Finset.range (m + 1), invFact k j • (B^[j] y p)) m := by
    apply iterate_congr_upto hA r m
    intro p hp
    exact expOp_eq_sum_of_ge hB y hp
  rw [hcongr]
  have hfun : (fun p => ∑ j ∈ Finset.range (m + 1), invFact k j • (B^[j] y p)) =
      ∑ j ∈ Finset.range (m + 1), invFact k j • (B^[j] y) := by
    funext p
    simp [Finset.sum_apply]
  rw [hfun, iterate_linear_sum A r, Finset.sum_apply, Finset.smul_sum]
  symm
  rw [← Finset.sum_subset (Finset.range_mono (Nat.sub_le (m + 1) r))]
  · apply Finset.sum_congr rfl
    intro j _
    rw [iterate_linear_smul A r, Pi.smul_apply]
  · intro j hj hjm
    rw [Finset.mem_range] at hj hjm
    rw [iterate_linear_smul A r, Pi.smul_apply]
    have hBj : ∀ i < j, (B^[j] y) i = 0 := fun i hi => iterate_eq_zero_of_lt hB j y i hi
    have hABj : (A^[r] (B^[j] y)) m = 0 :=
      iterate_eq_zero_of_lt_add hA r j (B^[j] y) hBj m (by omega)
    rw [hABj, smul_zero, smul_zero]

lemma expOp_neg_cancel {T : (ℕ → M) →ₗ[k] (ℕ → M)} (hT : IsDegRaising T) (y : ℕ → M) :
    expOp (-T) (expOp T y) = y := by
  rw [← expOp_add (isDegRaising_neg hT) hT (fun z => by simp), neg_add_cancel, expOp_zero]

lemma expOp_cancel_neg {T : (ℕ → M) →ₗ[k] (ℕ → M)} (hT : IsDegRaising T) (y : ℕ → M) :
    expOp T (expOp (-T) y) = y := by
  rw [← expOp_add hT (isDegRaising_neg hT) (fun z => by simp), add_neg_cancel, expOp_zero]

end DegRaisingExp

section EndSeries

variable {k : Type u} [CommRing k]
variable {V : Type v} [AddCommGroup V] [Module k V]

/-- Identity formal series `1 + 0·ε + 0·ε² + ⋯` in `End_k(V)[[ε]]`. -/
def oneEnd : ℕ → Module.End k V :=
  fun m => if m = 0 then LinearMap.id else 0

/-- Cauchy composition product in `End_k(V)[[ε]]`. -/
def compEnd (φ ψ : ℕ → Module.End k V) : ℕ → Module.End k V :=
  fun m => ∑ i ∈ Finset.range (m + 1), (φ i).comp (ψ (m - i))

lemma compEnd_one_left (φ : ℕ → Module.End k V) : compEnd oneEnd φ = φ := by
  funext m
  simp only [compEnd]
  rw [Finset.sum_eq_single 0]
  · simp [oneEnd]
  · intro i _ hi; simp [oneEnd, hi]
  · simp

lemma compEnd_one_right (φ : ℕ → Module.End k V) : compEnd φ oneEnd = φ := by
  funext m
  simp only [compEnd]
  rw [Finset.sum_eq_single m]
  · simp [oneEnd]
  · intro i hi hne
    rw [Finset.mem_range] at hi
    have : m - i ≠ 0 := by omega
    simp [oneEnd, this]
  · simp

lemma compEnd_assoc (φ ψ χ : ℕ → Module.End k V) :
    compEnd (compEnd φ ψ) χ = compEnd φ (compEnd ψ χ) := by
  funext m
  ext a
  simp only [compEnd, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, map_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    have h2 : p₁.2 = p₂.2 := congrArg Sigma.fst heq
    have h1' : p₁.1 - p₁.2 = p₂.1 - p₂.2 := by simpa [Sigma.ext_iff, h2] using heq
    exact Sigma.ext (by omega) (heq_of_eq h2)
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    refine ⟨⟨q.1 + q.2, q.1⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · simp
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hsub : m - p.1 = m - p.2 - (p.1 - p.2) := by omega
    dsimp only
    rw [hsub]

/-- Left multiplication operator `f ↦ compEnd α f` on `ℕ → Module.End k V`. -/
def leftMulEnd (α : ℕ → Module.End k V) :
    (ℕ → Module.End k V) →ₗ[k] (ℕ → Module.End k V) where
  toFun := compEnd α
  map_add' f g := by
    funext m; ext a
    simp [compEnd, LinearMap.coe_sum, Finset.sum_apply, Finset.sum_add_distrib]
  map_smul' c f := by
    funext m; ext a
    simp [compEnd, LinearMap.coe_sum, Finset.sum_apply, Finset.smul_sum]

lemma isDegRaising_leftMulEnd {α : ℕ → Module.End k V} (hα : α 0 = 0) :
    IsDegRaising (leftMulEnd α) := by
  intro n y hy m hm
  simp only [leftMulEnd, LinearMap.coe_mk, AddHom.coe_mk, compEnd]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  by_cases hi0 : i = 0
  · subst hi0; simp [hα]
  · rw [hy (m - i) (by omega), LinearMap.comp_zero]

lemma leftMulEnd_iter_comm_right (α : ℕ → Module.End k V) :
    ∀ r : ℕ, compEnd ((leftMulEnd α)^[r] oneEnd) α = (leftMulEnd α)^[r + 1] oneEnd
  | 0 => by
      rw [Function.iterate_zero_apply, Function.iterate_one]
      change compEnd oneEnd α = compEnd α oneEnd
      rw [compEnd_one_left, compEnd_one_right]
  | r + 1 => by
      rw [Function.iterate_succ_apply' (leftMulEnd α) r,
        Function.iterate_succ_apply' (leftMulEnd α) (r + 1)]
      change compEnd (compEnd α ((leftMulEnd α)^[r] oneEnd)) α =
        compEnd α ((leftMulEnd α)^[r + 1] oneEnd)
      rw [compEnd_assoc, leftMulEnd_iter_comm_right α r]

lemma leftMulEnd_iter_one_congr_lt {α₁ α₂ : ℕ → Module.End k V}
    (h1 : α₁ 0 = 0) (h2 : α₂ 0 = 0) (m : ℕ) (h : ∀ i < m, α₁ i = α₂ i) :
    ∀ (r : ℕ) (i : ℕ), i < m →
      (leftMulEnd α₁)^[r] oneEnd i = (leftMulEnd α₂)^[r] oneEnd i
  | 0, _, _ => rfl
  | r + 1, i, hi => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change ∑ j ∈ Finset.range (i + 1), (α₁ j).comp ((leftMulEnd α₁)^[r] oneEnd (i - j)) =
        ∑ j ∈ Finset.range (i + 1), (α₂ j).comp ((leftMulEnd α₂)^[r] oneEnd (i - j))
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [h j (by omega), leftMulEnd_iter_one_congr_lt h1 h2 m h r (i - j) (by omega)]

lemma leftMulEnd_iter_one_congr_ge_two {α₁ α₂ : ℕ → Module.End k V}
    (h1 : α₁ 0 = 0) (h2 : α₂ 0 = 0) (m : ℕ) (h : ∀ i < m, α₁ i = α₂ i) :
    ∀ (r : ℕ), 2 ≤ r →
      (leftMulEnd α₁)^[r] oneEnd m = (leftMulEnd α₂)^[r] oneEnd m := by
  intro r hr
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
  change ∑ j ∈ Finset.range (m + 1), (α₁ j).comp ((leftMulEnd α₁)^[r'] oneEnd (m - j)) =
    ∑ j ∈ Finset.range (m + 1), (α₂ j).comp ((leftMulEnd α₂)^[r'] oneEnd (m - j))
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  by_cases hj0 : j = 0
  · subst hj0; simp [h1, h2]
  · by_cases hjm : j = m
    · rw [hjm]
      have hz1 : (leftMulEnd α₁)^[r'] oneEnd (m - m) = 0 := by
        rw [Nat.sub_self]
        exact iterate_eq_zero_of_lt (isDegRaising_leftMulEnd h1) r' oneEnd 0 (by omega)
      have hz2 : (leftMulEnd α₂)^[r'] oneEnd (m - m) = 0 := by
        rw [Nat.sub_self]
        exact iterate_eq_zero_of_lt (isDegRaising_leftMulEnd h2) r' oneEnd 0 (by omega)
      rw [hz1, hz2, LinearMap.comp_zero, LinearMap.comp_zero]
    · rw [h j (by omega), leftMulEnd_iter_one_congr_lt h1 h2 m h r' (m - j) (by omega)]

/-- Formal exponential `exp(α)` of a series `α : ℕ → Module.End k V` with `α 0 = 0`. -/
noncomputable def expEnd [Algebra ℚ k] (α : ℕ → Module.End k V) : ℕ → Module.End k V :=
  expOp (leftMulEnd α) oneEnd

lemma expEnd_zero [Algebra ℚ k] (α : ℕ → Module.End k V) : expEnd α 0 = LinearMap.id := by
  simp [expEnd, expOp, invFact, oneEnd]

/-- Explicit recursive inverse `log` of `expEnd` on formal automorphisms `φ` (`φ 0 = id`). -/
noncomputable def logEndAux [Algebra ℚ k] (φ : ℕ → Module.End k V) : ℕ → Module.End k V
  | 0 => 0
  | n + 1 =>
      let αPrev : ℕ → Module.End k V := fun i =>
        if _h : i < n + 1 then logEndAux φ i else 0
      φ (n + 1) - ∑ r ∈ Finset.Ico 2 (n + 2), invFact k r • ((leftMulEnd αPrev)^[r] oneEnd (n + 1))

lemma expEnd_surjective [Algebra ℚ k] (φ : ℕ → Module.End k V) (hφ : φ 0 = LinearMap.id) :
    ∃ α : ℕ → Module.End k V, α 0 = 0 ∧ expEnd α = φ := by
  have hlog0 : logEndAux φ 0 = 0 := by simp [logEndAux]
  refine ⟨logEndAux φ, hlog0, ?_⟩
  funext n
  cases n with
  | zero => rw [expEnd_zero, hφ]
  | succ m =>
      simp only [expEnd, expOp, LinearMap.coe_mk, AddHom.coe_mk]
      have hsplit :
          ∑ r ∈ Finset.range (m + 2),
            invFact k r • ((leftMulEnd (logEndAux φ))^[r] oneEnd (m + 1)) =
          invFact k 0 • ((leftMulEnd (logEndAux φ))^[0] oneEnd (m + 1)) +
          invFact k 1 • ((leftMulEnd (logEndAux φ))^[1] oneEnd (m + 1)) +
          ∑ r ∈ Finset.Ico 2 (m + 2),
            invFact k r • ((leftMulEnd (logEndAux φ))^[r] oneEnd (m + 1)) := by
        have h1 : Finset.range (m + 2) = insert 0 (insert 1 (Finset.Ico 2 (m + 2))) := by
          ext r
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
          omega
        rw [h1, Finset.sum_insert, Finset.sum_insert]
        · rw [add_assoc]
        · simp
        · simp
      rw [hsplit]
      have h0 : invFact k 0 • ((leftMulEnd (logEndAux φ))^[0] oneEnd (m + 1)) = 0 := by
        simp [oneEnd]
      have h1 : invFact k 1 • ((leftMulEnd (logEndAux φ))^[1] oneEnd (m + 1)) =
          logEndAux φ (m + 1) := by
        rw [Function.iterate_one]
        have hmul : leftMulEnd (logEndAux φ) oneEnd (m + 1) = logEndAux φ (m + 1) :=
          congrFun (compEnd_one_right (logEndAux φ)) (m + 1)
        rw [hmul]
        simp [invFact]
      rw [h0, zero_add, h1]
      set αPrev : ℕ → Module.End k V := fun i => if i < m + 1 then logEndAux φ i else 0
      have hαPrev0 : αPrev 0 = 0 := by simp [αPrev, logEndAux]
      have hcongr :
          ∑ r ∈ Finset.Ico 2 (m + 2),
            invFact k r • ((leftMulEnd (logEndAux φ))^[r] oneEnd (m + 1)) =
          ∑ r ∈ Finset.Ico 2 (m + 2),
            invFact k r • ((leftMulEnd αPrev)^[r] oneEnd (m + 1)) := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [Finset.mem_Ico] at hr
        congr 1
        exact leftMulEnd_iter_one_congr_ge_two hlog0 hαPrev0 (m + 1)
          (fun i hi => by simp [αPrev, hi]) r hr.1
      rw [hcongr]
      have hdef : logEndAux φ (m + 1) =
          φ (m + 1) - ∑ r ∈ Finset.Ico 2 (m + 2),
            invFact k r • ((leftMulEnd αPrev)^[r] oneEnd (m + 1)) := by
        simp only [logEndAux, αPrev, dite_eq_ite]
      rw [hdef, sub_add_cancel]

end EndSeries

section BilinOperators

variable {k : Type u} [CommRing k]
variable {V : Type v} [AddCommGroup V] [Module k V]

/-- Post-composition `a b ↦ f (x a b)` of a bilinear map `x` with an endomorphism `f`. -/
def compOut (f : Module.End k V) (x : V →ₗ[k] V →ₗ[k] V) : V →ₗ[k] V →ₗ[k] V :=
  LinearMap.mk₂ k (fun a b => f (x a b))
    (fun a₁ a₂ b => by simp)
    (fun c a b => by simp)
    (fun a b₁ b₂ => by simp)
    (fun c a b => by simp)

/-- Pre-composition in the first argument `a b ↦ x (f a) b`. -/
def compIn1 (f : Module.End k V) (x : V →ₗ[k] V →ₗ[k] V) : V →ₗ[k] V →ₗ[k] V :=
  LinearMap.mk₂ k (fun a b => x (f a) b)
    (fun a₁ a₂ b => by simp)
    (fun c a b => by simp)
    (fun a b₁ b₂ => by simp)
    (fun c a b => by simp)

/-- Pre-composition in the second argument `a b ↦ x a (f b)`. -/
def compIn2 (f : Module.End k V) (x : V →ₗ[k] V →ₗ[k] V) : V →ₗ[k] V →ₗ[k] V :=
  LinearMap.mk₂ k (fun a b => x a (f b))
    (fun a₁ a₂ b => by simp)
    (fun c a b => by simp)
    (fun a b₁ b₂ => by simp)
    (fun c a b => by simp)

lemma bilinAction_eq_comp (f : Module.End k V) (x : V →ₗ[k] V →ₗ[k] V) :
    bilinAction k V f x = compOut f x + compIn1 (-f) x + compIn2 (-f) x := by
  ext a b
  simp [bilinAction, bilinActionAux, compOut, compIn1, compIn2]
  abel

/-- Formal series post-composition operator `opL α`. -/
def opL (α : ℕ → Module.End k V) :
    (ℕ → (V →ₗ[k] V →ₗ[k] V)) →ₗ[k] (ℕ → (V →ₗ[k] V →ₗ[k] V)) where
  toFun y m := ∑ i ∈ Finset.range (m + 1), compOut (α i) (y (m - i))
  map_add' y₁ y₂ := by
    funext m; ext a b
    simp [compOut, LinearMap.coe_sum, Finset.sum_apply, Finset.sum_add_distrib]
  map_smul' c y := by
    funext m; ext a b
    simp [compOut, LinearMap.coe_sum, Finset.sum_apply, Finset.smul_sum]

/-- Formal series first-argument pre-composition operator `opR₁ α`. -/
def opR₁ (α : ℕ → Module.End k V) :
    (ℕ → (V →ₗ[k] V →ₗ[k] V)) →ₗ[k] (ℕ → (V →ₗ[k] V →ₗ[k] V)) where
  toFun y m := ∑ i ∈ Finset.range (m + 1), compIn1 (α i) (y (m - i))
  map_add' y₁ y₂ := by
    funext m; ext a b
    simp [compIn1, LinearMap.coe_sum, Finset.sum_apply, Finset.sum_add_distrib]
  map_smul' c y := by
    funext m; ext a b
    simp [compIn1, LinearMap.coe_sum, Finset.sum_apply, Finset.smul_sum]

/-- Formal series second-argument pre-composition operator `opR₂ α`. -/
def opR₂ (α : ℕ → Module.End k V) :
    (ℕ → (V →ₗ[k] V →ₗ[k] V)) →ₗ[k] (ℕ → (V →ₗ[k] V →ₗ[k] V)) where
  toFun y m := ∑ i ∈ Finset.range (m + 1), compIn2 (α i) (y (m - i))
  map_add' y₁ y₂ := by
    funext m; ext a b
    simp [compIn2, LinearMap.coe_sum, Finset.sum_apply, Finset.sum_add_distrib]
  map_smul' c y := by
    funext m; ext a b
    simp [compIn2, LinearMap.coe_sum, Finset.sum_apply, Finset.smul_sum]

lemma opL_neg (α : ℕ → Module.End k V) : opL (-α) = -opL α := by
  ext y m a b
  simp [opL, compOut, LinearMap.coe_sum, Finset.sum_apply]

lemma isDegRaising_opL {α : ℕ → Module.End k V} (hα : α 0 = 0) : IsDegRaising (opL α) := by
  intro n y hy m hm
  ext a b
  simp only [opL, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_sum, Finset.sum_apply,
    compOut, LinearMap.mk₂_apply, LinearMap.zero_apply]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  by_cases hi0 : i = 0
  · subst hi0; simp [hα]
  · rw [hy (m - i) (by omega)]; simp

lemma isDegRaising_opR₁ {α : ℕ → Module.End k V} (hα : α 0 = 0) : IsDegRaising (opR₁ α) := by
  intro n y hy m hm
  ext a b
  simp only [opR₁, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_sum, Finset.sum_apply,
    compIn1, LinearMap.mk₂_apply, LinearMap.zero_apply]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  by_cases hi0 : i = 0
  · subst hi0; simp [hα]
  · rw [hy (m - i) (by omega)]; simp

lemma isDegRaising_opR₂ {α : ℕ → Module.End k V} (hα : α 0 = 0) : IsDegRaising (opR₂ α) := by
  intro n y hy m hm
  ext a b
  simp only [opR₂, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_sum, Finset.sum_apply,
    compIn2, LinearMap.mk₂_apply, LinearMap.zero_apply]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  by_cases hi0 : i = 0
  · subst hi0; simp [hα]
  · rw [hy (m - i) (by omega)]; simp

/-- Helper: swap two nested Cauchy sums `∑ i ≤ m, ∑ j ≤ m - i, f i j`. -/
lemma sum_cauchy_swap {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → ℕ → M) :
    (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1), f i j) =
    (∑ j ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (m - j + 1), f i j) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
  · intro p₁ _ p₂ _ heq
    have h2 : p₁.2 = p₂.2 := congrArg Sigma.fst heq
    have h1 : p₁.1 = p₂.1 := by simpa [Sigma.ext_iff, h2] using heq
    exact Sigma.ext h1 (heq_of_eq h2)
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_range]; omega
  · intro _ _; rfl

lemma opL_opR₁_comm (α β : ℕ → Module.End k V) (y : ℕ → (V →ₗ[k] V →ₗ[k] V)) :
    opL α (opR₁ β y) = opR₁ β (opL α y) := by
  funext m; ext a b
  simp only [opL, opR₁, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_sum, Finset.sum_apply,
    compOut, compIn1, LinearMap.mk₂_apply, map_sum]
  rw [sum_cauchy_swap m]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.sub_right_comm]

lemma opL_opR₂_comm (α β : ℕ → Module.End k V) (y : ℕ → (V →ₗ[k] V →ₗ[k] V)) :
    opL α (opR₂ β y) = opR₂ β (opL α y) := by
  funext m; ext a b
  simp only [opL, opR₂, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_sum, Finset.sum_apply,
    compOut, compIn2, LinearMap.mk₂_apply, map_sum]
  rw [sum_cauchy_swap m]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.sub_right_comm]

lemma opR₁_opR₂_comm (α β : ℕ → Module.End k V) (y : ℕ → (V →ₗ[k] V →ₗ[k] V)) :
    opR₁ α (opR₂ β y) = opR₂ β (opR₁ α y) := by
  funext m; ext a b
  simp only [opR₁, opR₂, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_sum, Finset.sum_apply,
    compIn1, compIn2, LinearMap.mk₂_apply]
  rw [sum_cauchy_swap m]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.sub_right_comm]

/-- Helper: reindex double Cauchy sum `∑ i ≤ m, ∑ j ≤ m - i, g i j (m - i - j)`
by total degree `s = i + j`. -/
lemma sum_cauchy_reindex {M : Type*} [AddCommMonoid M] (m : ℕ) (g : ℕ → ℕ → ℕ → M) :
    (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1), g i j (m - i - j)) =
    (∑ s ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (s + 1), g i (s - i) (m - s)) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
  · intro p₁ _ p₂ _ heq
    have h1 : p₁.1 + p₁.2 = p₂.1 + p₂.2 := congrArg Sigma.fst heq
    have h2 : p₁.1 = p₂.1 := by simpa [Sigma.ext_iff, h1] using heq
    exact Sigma.ext h2 (heq_of_eq (by omega))
  · rintro ⟨q1, q2⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    refine ⟨⟨q2, q1 - q2⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · have hqle : q2 ≤ q1 := by omega
      exact Sigma.ext (Nat.add_sub_of_le hqle) (heq_of_eq rfl)
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    dsimp only
    have h1 : p.1 + p.2 - p.1 = p.2 := Nat.add_sub_cancel_left p.1 p.2
    have h2 : m - p.1 - p.2 = m - (p.1 + p.2) := Nat.sub_sub m p.1 p.2
    rw [h1, h2]

/-- Reverse summation order over `Finset.range (s + 1)`. -/
lemma sum_range_rev {M : Type*} [AddCommMonoid M] (s : ℕ) (f : ℕ → M) :
    (∑ i ∈ Finset.range (s + 1), f (s - i)) = ∑ i ∈ Finset.range (s + 1), f i := by
  refine Finset.sum_bij (fun i _ => s - i) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
  · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_range] at hi₁ hi₂; omega
  · intro j hj
    rw [Finset.mem_range] at hj
    exact ⟨s - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _; rfl

lemma opL_iter (α : ℕ → Module.End k V) :
    ∀ (r : ℕ) (y : ℕ → (V →ₗ[k] V →ₗ[k] V)) (m : ℕ) (a b : V),
      ((opL α)^[r] y m) a b =
        ∑ i ∈ Finset.range (m + 1), ((leftMulEnd α)^[r] oneEnd i) (y (m - i) a b)
  | 0, y, m, a, b => by
      simp only [Function.iterate_zero_apply]
      rw [Finset.sum_eq_single 0]
      · simp [oneEnd]
      · intro i _ hi; simp [oneEnd, hi]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m)) h
  | r + 1, y, m, a, b => by
      rw [Function.iterate_succ_apply' (opL α) r]
      have hstep : (opL α ((opL α)^[r] y) m) a b =
          ∑ i ∈ Finset.range (m + 1), α i (((opL α)^[r] y (m - i)) a b) := by
        simp [opL, compOut, LinearMap.coe_sum, Finset.sum_apply]
      rw [hstep]
      simp_rw [opL_iter α r y _ a b, map_sum]
      rw [sum_cauchy_reindex m (fun i j d => α i (((leftMulEnd α)^[r] oneEnd j) (y d a b)))]
      apply Finset.sum_congr rfl
      intro s _
      rw [Function.iterate_succ_apply' (leftMulEnd α) r]
      simp [leftMulEnd, compEnd, LinearMap.coe_sum, Finset.sum_apply]

lemma opR₁_iter (α : ℕ → Module.End k V) :
    ∀ (r : ℕ) (y : ℕ → (V →ₗ[k] V →ₗ[k] V)) (m : ℕ) (a b : V),
      ((opR₁ α)^[r] y m) a b =
        ∑ i ∈ Finset.range (m + 1), y (m - i) (((leftMulEnd α)^[r] oneEnd i) a) b
  | 0, y, m, a, b => by
      simp only [Function.iterate_zero_apply]
      rw [Finset.sum_eq_single 0]
      · simp [oneEnd]
      · intro i _ hi; simp [oneEnd, hi]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m)) h
  | r + 1, y, m, a, b => by
      rw [Function.iterate_succ_apply' (opR₁ α) r]
      have hstep : (opR₁ α ((opR₁ α)^[r] y) m) a b =
          ∑ i ∈ Finset.range (m + 1), ((opR₁ α)^[r] y (m - i)) (α i a) b := by
        simp [opR₁, compIn1, LinearMap.coe_sum, Finset.sum_apply]
      rw [hstep]
      simp_rw [opR₁_iter α r y _ _ b]
      rw [sum_cauchy_reindex m (fun i j d => y d (((leftMulEnd α)^[r] oneEnd j) (α i a)) b)]
      apply Finset.sum_congr rfl
      intro s _
      rw [← leftMulEnd_iter_comm_right α r]
      simp only [compEnd, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, map_sum]
      rw [← sum_range_rev s (fun c => y (m - s) (((leftMulEnd α)^[r] oneEnd c) (α (s - c) a)) b)]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have hsub2 : s - (s - i) = i := by omega
      rw [hsub2]

lemma opR₂_iter (α : ℕ → Module.End k V) :
    ∀ (r : ℕ) (y : ℕ → (V →ₗ[k] V →ₗ[k] V)) (m : ℕ) (a b : V),
      ((opR₂ α)^[r] y m) a b =
        ∑ i ∈ Finset.range (m + 1), y (m - i) a (((leftMulEnd α)^[r] oneEnd i) b)
  | 0, y, m, a, b => by
      simp only [Function.iterate_zero_apply]
      rw [Finset.sum_eq_single 0]
      · simp [oneEnd]
      · intro i _ hi; simp [oneEnd, hi]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m)) h
  | r + 1, y, m, a, b => by
      rw [Function.iterate_succ_apply' (opR₂ α) r]
      have hstep : (opR₂ α ((opR₂ α)^[r] y) m) a b =
          ∑ i ∈ Finset.range (m + 1), ((opR₂ α)^[r] y (m - i)) a (α i b) := by
        simp [opR₂, compIn2, LinearMap.coe_sum, Finset.sum_apply]
      rw [hstep]
      simp_rw [opR₂_iter α r y _ a _]
      rw [sum_cauchy_reindex m (fun i j d => y d a (((leftMulEnd α)^[r] oneEnd j) (α i b)))]
      apply Finset.sum_congr rfl
      intro s _
      rw [← leftMulEnd_iter_comm_right α r]
      simp only [compEnd, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, map_sum]
      rw [← sum_range_rev s (fun c => y (m - s) a (((leftMulEnd α)^[r] oneEnd c) (α (s - c) b)))]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have hsub2 : s - (s - i) = i := by omega
      rw [hsub2]

lemma expOp_opL_apply [Algebra ℚ k] {α : ℕ → Module.End k V} (hα : α 0 = 0)
    (y : ℕ → (V →ₗ[k] V →ₗ[k] V)) (m : ℕ) (a b : V) :
    (expOp (opL α) y m) a b =
      ∑ i ∈ Finset.range (m + 1), expEnd α i (y (m - i) a b) := by
  simp only [expOp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.smul_apply]
  simp_rw [opL_iter α _ y m a b, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [expEnd, expOp_eq_sum_of_ge (isDegRaising_leftMulEnd hα) oneEnd (Nat.lt_succ_iff.mp hi)]
  simp [LinearMap.coe_sum, Finset.sum_apply]

lemma expOp_opR₁_apply [Algebra ℚ k] {α : ℕ → Module.End k V} (hα : α 0 = 0)
    (y : ℕ → (V →ₗ[k] V →ₗ[k] V)) (m : ℕ) (a b : V) :
    (expOp (opR₁ α) y m) a b =
      ∑ i ∈ Finset.range (m + 1), y (m - i) (expEnd α i a) b := by
  simp only [expOp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.smul_apply]
  simp_rw [opR₁_iter α _ y m a b, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [expEnd, expOp_eq_sum_of_ge (isDegRaising_leftMulEnd hα) oneEnd (Nat.lt_succ_iff.mp hi)]
  simp [LinearMap.coe_sum, Finset.sum_apply]

lemma expOp_opR₂_apply [Algebra ℚ k] {α : ℕ → Module.End k V} (hα : α 0 = 0)
    (y : ℕ → (V →ₗ[k] V →ₗ[k] V)) (m : ℕ) (a b : V) :
    (expOp (opR₂ α) y m) a b =
      ∑ i ∈ Finset.range (m + 1), y (m - i) a (expEnd α i b) := by
  simp only [expOp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.smul_apply]
  simp_rw [opR₂_iter α _ y m a b, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [expEnd, expOp_eq_sum_of_ge (isDegRaising_leftMulEnd hα) oneEnd (Nat.lt_succ_iff.mp hi)]
  simp [LinearMap.coe_sum, Finset.sum_apply]

/-- The linear operator `adSeries (nonAssocDGLA k V μ) α` decomposed as `opL α + opR₁ (-α) + opR₂ (-α)`. -/
def adOp (α : ℕ → Module.End k V) :
    (ℕ → (V →ₗ[k] V →ₗ[k] V)) →ₗ[k] (ℕ → (V →ₗ[k] V →ₗ[k] V)) :=
  opL α + (opR₁ (-α) + opR₂ (-α))

lemma adOp_eq_adSeries (μ : V →ₗ[k] V →ₗ[k] V) (α : ℕ → Module.End k V)
    (y : ℕ → (V →ₗ[k] V →ₗ[k] V)) :
    adOp α y = adSeries (nonAssocDGLA k V μ) α y := by
  funext m; ext a b
  simp only [adOp, LinearMap.add_apply, Pi.add_apply, opL, opR₁, opR₂, LinearMap.coe_mk,
    AddHom.coe_mk, adSeries]
  simp only [LinearMap.coe_sum, Finset.sum_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h := congrArg (fun f : V →ₗ[k] V →ₗ[k] V => f a b) (bilinAction_eq_comp (α i) (y (m - i)))
  simpa [compOut, compIn1, compIn2, add_assoc] using h.symm

lemma expOp_adOp_eq_deform [Algebra ℚ k] (μ : V →ₗ[k] V →ₗ[k] V)
    (α : ℕ → Module.End k V)
    (star : ℕ → (V →ₗ[k] V →ₗ[k] V)) (hstar : star 0 = μ) :
    expOp (adOp α) star =
      trivialDeform μ + dglaGaugeAct (nonAssocDGLA k V μ) α (perturb star) := by
  have hdecomp : star = trivialDeform μ + perturb star := by
    funext m
    by_cases hm : m = 0
    · subst hm; simp [trivialDeform, perturb, hstar]
    · simp [trivialDeform, perturb, hm]
  conv_lhs => rw [hdecomp, map_add]
  funext m
  simp only [Pi.add_apply, dglaGaugeAct]
  have hiter_eq : ∀ (r : ℕ) (y : ℕ → (V →ₗ[k] V →ₗ[k] V)),
      (adOp α)^[r] y = (adSeries (nonAssocDGLA k V μ) α)^[r] y := by
    intro r
    induction r with
    | zero => intro y; rfl
    | succ r ih =>
        intro y
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, adOp_eq_adSeries]
  have h1 : expOp (adOp α) (perturb star) m =
      ∑ r ∈ Finset.range (m + 1),
        algebraMap ℚ k ((r.factorial : ℚ)⁻¹) •
          ((adSeries (nonAssocDGLA k V μ) α)^[r] (perturb star) m) := by
    simp only [expOp, LinearMap.coe_mk, AddHom.coe_mk, invFact, hiter_eq]
  have had_triv : adOp α (trivialDeform μ) = fun i => (nonAssocDGLA k V μ).d (α i) := by
    rw [adOp_eq_adSeries μ α]
    funext i
    simp only [adSeries]
    rw [Finset.sum_eq_single i]
    · simp [trivialDeform]
    · intro j hj hne
      rw [Finset.mem_range] at hj
      have : i - j ≠ 0 := by omega
      simp [trivialDeform, this]
    · simp
  have h2 : expOp (adOp α) (trivialDeform μ) m =
      trivialDeform μ m +
        ∑ r ∈ Finset.range m,
          algebraMap ℚ k (((r + 1).factorial : ℚ)⁻¹) •
            ((adSeries (nonAssocDGLA k V μ) α)^[r] (fun i => (nonAssocDGLA k V μ).d (α i)) m) := by
    simp only [expOp, LinearMap.coe_mk, AddHom.coe_mk, invFact]
    rw [Finset.sum_range_succ']
    rw [add_comm]
    congr 1
    · simp
    · apply Finset.sum_congr rfl
      intro r _
      congr 1
      rw [Function.iterate_succ_apply, had_triv, hiter_eq]
  rw [h1, h2]
  abel

end BilinOperators

section MainParts

variable {k : Type u} [CommRing k]
variable {V : Type v} [AddCommGroup V] [Module k V]

lemma part1_equiv [Algebra ℚ k] (μ : V →ₗ[k] V →ₗ[k] V)
    (star' star : ℕ → (V →ₗ[k] V →ₗ[k] V)) (hstar' : star' 0 = μ) (hstar : star 0 = μ) :
    DeformEquiv star' star ↔
      DGLAGaugeEquiv (nonAssocDGLA k V μ) (perturb star') (perturb star) := by
  have hkey : ∀ (α : ℕ → Module.End k V), α 0 = 0 →
      (perturb star' = dglaGaugeAct (nonAssocDGLA k V μ) α (perturb star) ↔
        ∀ (m : ℕ) (a b : V),
          ∑ i ∈ Finset.range (m + 1), expEnd (-α) i (star' (m - i) a b) =
            ∑ i ∈ Finset.range (m + 1),
              ∑ j ∈ Finset.range (m + 1 - i),
                star (m - i - j) (expEnd (-α) i a) (expEnd (-α) j b)) := by
    intro α hα
    have hnegα : (-α) 0 = 0 := by simp [hα]
    have hL : IsDegRaising (opL α) := isDegRaising_opL hα
    have hR₁ : IsDegRaising (opR₁ (-α)) := isDegRaising_opR₁ hnegα
    have hR₂ : IsDegRaising (opR₂ (-α)) := isDegRaising_opR₂ hnegα
    have hstar'_decomp : star' = trivialDeform μ + perturb star' := by
      funext m
      by_cases hm : m = 0
      · subst hm; simp [trivialDeform, perturb, hstar']
      · simp [trivialDeform, perturb, hm]
    have hstep1 :
        perturb star' = dglaGaugeAct (nonAssocDGLA k V μ) α (perturb star) ↔
          star' = expOp (adOp α) star := by
      rw [expOp_adOp_eq_deform μ α star hstar]
      constructor
      · intro h; rw [hstar'_decomp, h]
      · intro h
        rw [hstar'_decomp] at h
        exact add_left_cancel h
    have hfactor :
        expOp (adOp α) star = expOp (opL α) (expOp (opR₁ (-α)) (expOp (opR₂ (-α)) star)) := by
      unfold adOp
      rw [expOp_add hL (isDegRaising_add hR₁ hR₂)
        (fun y => by simp [opL_opR₁_comm, opL_opR₂_comm])]
      rw [expOp_add hR₁ hR₂ (opR₁_opR₂_comm (-α) (-α))]
    have hstep2 :
        star' = expOp (adOp α) star ↔
          expOp (opL (-α)) star' = expOp (opR₁ (-α)) (expOp (opR₂ (-α)) star) := by
      rw [hfactor]
      constructor
      · intro h
        rw [h, opL_neg, expOp_neg_cancel hL]
      · intro h
        rw [← expOp_cancel_neg hL star', ← opL_neg, h]
    rw [hstep1, hstep2]
    constructor
    · intro h m a b
      have hm := congrArg (fun f : ℕ → (V →ₗ[k] V →ₗ[k] V) => f m a b) h
      rw [expOp_opL_apply hnegα star' m a b, expOp_opR₁_apply hnegα _ m a b] at hm
      simp_rw [expOp_opR₂_apply hnegα star _ _ b] at hm
      convert hm using 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have hsub : m + 1 - i = m - i + 1 := by omega
      rw [hsub]
    · intro h
      funext m; ext a b
      rw [expOp_opL_apply hnegα star' m a b, expOp_opR₁_apply hnegα _ m a b]
      simp_rw [expOp_opR₂_apply hnegα star _ _ b]
      convert h m a b using 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have hsub : m + 1 - i = m - i + 1 := by omega
      rw [hsub]
  constructor
  · rintro ⟨φ, hφ0, hφ⟩
    obtain ⟨β, hβ0, hβ⟩ := expEnd_surjective φ hφ0
    refine ⟨-β, by simp [hβ0], ?_⟩
    rw [hkey (-β) (by simp [hβ0])]
    simpa [neg_neg, hβ] using hφ
  · rintro ⟨α, hα0, hα⟩
    refine ⟨expEnd (-α), expEnd_zero (-α), ?_⟩
    exact (hkey α hα0).mp hα

lemma part2_obstruction (μ : V →ₗ[k] V →ₗ[k] V)
    (r : ℕ) (hr : 1 ≤ r) (star' star : ℕ → (V →ₗ[k] V →ₗ[k] V))
    (hstar' : star' 0 = μ) (hstar : star 0 = μ) (hagree : ∀ i < r, star' i = star i) :
    (∃ φ : ℕ → Module.End k V,
        (∀ i, 0 < i → i < r → φ i = 0) ∧ DeformEquivUpto star' star φ r) ↔
      star' r - star r ∈ LinearMap.range (nonAssocDGLA k V μ).d := by
  have heval_lt : ∀ (φ : ℕ → Module.End k V),
      φ 0 = LinearMap.id → (∀ i, 0 < i → i < r → φ i = 0) →
      ∀ m < r, ∀ a b : V,
        ∑ i ∈ Finset.range (m + 1), φ i (star' (m - i) a b) =
          ∑ i ∈ Finset.range (m + 1),
            ∑ j ∈ Finset.range (m + 1 - i), star (m - i - j) (φ i a) (φ j b) := by
    intro φ hφ0 hφzero m hm a b
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single 0]
        · simp [hφ0, hagree m hm]
        · intro j hj hj0
          rw [Finset.mem_range] at hj
          simp [hφzero j (Nat.pos_of_ne_zero hj0) (by omega)]
        · simp
      · intro i hi hi0
        rw [Finset.mem_range] at hi
        apply Finset.sum_eq_zero
        intro j _
        simp [hφzero i (Nat.pos_of_ne_zero hi0) (by omega)]
      · simp
    · intro i hi hi0
      rw [Finset.mem_range] at hi
      simp [hφzero i (Nat.pos_of_ne_zero hi0) (by omega)]
    · simp
  have heval_r : ∀ (φ : ℕ → Module.End k V),
      φ 0 = LinearMap.id → (∀ i, 0 < i → i < r → φ i = 0) → ∀ a b : V,
        (∑ i ∈ Finset.range (r + 1), φ i (star' (r - i) a b) =
          ∑ i ∈ Finset.range (r + 1),
            ∑ j ∈ Finset.range (r + 1 - i), star (r - i - j) (φ i a) (φ j b)) ↔
        star' r a b - star r a b = (nonAssocDGLA k V μ).d (-φ r) a b := by
    intro φ hφ0 hφzero a b
    have hLHS :
        ∑ i ∈ Finset.range (r + 1), φ i (star' (r - i) a b) =
          star' r a b + φ r (μ a b) := by
      rw [Finset.sum_range_succ, Finset.sum_eq_single 0]
      · simp [hφ0, hstar']
      · intro i hi hi0
        rw [Finset.mem_range] at hi
        simp [hφzero i (Nat.pos_of_ne_zero hi0) hi]
      · simp [Nat.pos_of_ne_zero (by omega : r ≠ 0)]
    have hRHS :
        ∑ i ∈ Finset.range (r + 1),
          ∑ j ∈ Finset.range (r + 1 - i), star (r - i - j) (φ i a) (φ j b) =
          star r a b + μ a (φ r b) + μ (φ r a) b := by
      rw [Finset.sum_range_succ]
      have hlast :
          ∑ j ∈ Finset.range (r + 1 - r), star (r - r - j) (φ r a) (φ j b) =
            μ (φ r a) b := by
        have h1 : r + 1 - r = 1 := by omega
        rw [h1, Finset.sum_range_one]
        simp [hφ0, hstar]
      rw [hlast]
      congr 1
      rw [Finset.sum_eq_single 0]
      · rw [Nat.sub_zero, Finset.sum_range_succ, Finset.sum_eq_single 0]
        · simp [hφ0, hstar]
        · intro j hj hj0
          rw [Finset.mem_range] at hj
          simp [hφzero j (Nat.pos_of_ne_zero hj0) hj]
        · simp [Nat.pos_of_ne_zero (by omega : r ≠ 0)]
      · intro i hi hi0
        rw [Finset.mem_range] at hi
        apply Finset.sum_eq_zero
        intro j _
        simp [hφzero i (Nat.pos_of_ne_zero hi0) hi]
      · simp [Nat.pos_of_ne_zero (by omega : r ≠ 0)]
    rw [hLHS, hRHS]
    simp only [bilinAction, bilinActionAux, LinearMap.flip_apply,
      LinearMap.mk₂_apply, LinearMap.neg_apply, map_neg]
    constructor
    · intro h
      apply sub_eq_zero.mp
      calc
        star' r a b - star r a b - -(φ r (μ a b) - μ (φ r a) b - μ a (φ r b))
          = (star' r a b + φ r (μ a b)) - (star r a b + μ a (φ r b) + μ (φ r a) b) := by abel
        _ = 0 := by rw [h, sub_self]
    · intro h
      apply sub_eq_zero.mp
      calc
        (star' r a b + φ r (μ a b)) - (star r a b + μ a (φ r b) + μ (φ r a) b)
          = (star' r a b - star r a b) - -(φ r (μ a b) - μ (φ r a) b - μ a (φ r b)) := by abel
        _ = 0 := by rw [h, sub_self]
  constructor
  · rintro ⟨φ, hφzero, hφ0, hφeq⟩
    refine ⟨-φ r, ?_⟩
    ext a b
    exact ((heval_r φ hφ0 hφzero a b).mp (hφeq r le_rfl a b)).symm
  · rintro ⟨f, hf⟩
    let φ : ℕ → Module.End k V := fun i =>
      if i = 0 then LinearMap.id else if i = r then -f else 0
    have hφ0 : φ 0 = LinearMap.id := by simp [φ]
    have hφzero : ∀ i, 0 < i → i < r → φ i = 0 := by
      intro i hi1 hi2
      have h1 : i ≠ 0 := by omega
      have h2 : i ≠ r := by omega
      simp [φ, h1, h2]
    refine ⟨φ, hφzero, hφ0, ?_⟩
    intro m hm a b
    rcases lt_or_eq_of_le hm with hlt | hEq
    · exact heval_lt φ hφ0 hφzero m hlt a b
    · subst hEq
      rw [heval_r φ hφ0 hφzero a b]
      have hφm : -φ m = f := by
        have hm0 : m ≠ 0 := by omega
        simp [φ, hm0]
      rw [hφm, hf]
      rfl

/-- Bilinear right-hand side for the inductive rigidity construction. -/
def rigidityRhs (μ : V →ₗ[k] V →ₗ[k] V) (star : ℕ → (V →ₗ[k] V →ₗ[k] V))
    (n : ℕ) (prev : ∀ i < n, Module.End k V) : V →ₗ[k] V →ₗ[k] V :=
  LinearMap.mk₂ k
    (fun a b =>
      (∑ i ∈ Finset.Ico 1 n,
        μ (if h : i < n then prev i h a else 0)
          (if h : n - i < n then prev (n - i) h b else 0)) -
      (∑ i ∈ Finset.range n,
        (if h : i < n then prev i h (star (n - i) a b) else 0)))
    (fun a₁ a₂ b => by
      have h1 :
          ∑ i ∈ Finset.Ico 1 n,
            μ (if h : i < n then prev i h (a₁ + a₂) else 0)
              (if h : n - i < n then prev (n - i) h b else 0) =
          (∑ i ∈ Finset.Ico 1 n,
            μ (if h : i < n then prev i h a₁ else 0)
              (if h : n - i < n then prev (n - i) h b else 0)) +
          (∑ i ∈ Finset.Ico 1 n,
            μ (if h : i < n then prev i h a₂ else 0)
              (if h : n - i < n then prev (n - i) h b else 0)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_Ico] at hi
        simp [hi.2, map_add]
      have h2 :
          ∑ i ∈ Finset.range n,
            (if h : i < n then prev i h (star (n - i) (a₁ + a₂) b) else 0) =
          (∑ i ∈ Finset.range n,
            (if h : i < n then prev i h (star (n - i) a₁ b) else 0)) +
          (∑ i ∈ Finset.range n,
            (if h : i < n then prev i h (star (n - i) a₂ b) else 0)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        simp [hi, map_add]
      rw [h1, h2]; abel)
    (fun c a b => by
      have h1 :
          ∑ i ∈ Finset.Ico 1 n,
            μ (if h : i < n then prev i h (c • a) else 0)
              (if h : n - i < n then prev (n - i) h b else 0) =
          c • ∑ i ∈ Finset.Ico 1 n,
            μ (if h : i < n then prev i h a else 0)
              (if h : n - i < n then prev (n - i) h b else 0) := by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_Ico] at hi
        simp [hi.2]
      have h2 :
          ∑ i ∈ Finset.range n,
            (if h : i < n then prev i h (star (n - i) (c • a) b) else 0) =
          c • ∑ i ∈ Finset.range n,
            (if h : i < n then prev i h (star (n - i) a b) else 0) := by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        simp [hi]
      rw [h1, h2, smul_sub])
    (fun a b₁ b₂ => by
      have h1 :
          ∑ i ∈ Finset.Ico 1 n,
            μ (if h : i < n then prev i h a else 0)
              (if h : n - i < n then prev (n - i) h (b₁ + b₂) else 0) =
          (∑ i ∈ Finset.Ico 1 n,
            μ (if h : i < n then prev i h a else 0)
              (if h : n - i < n then prev (n - i) h b₁ else 0)) +
          (∑ i ∈ Finset.Ico 1 n,
            μ (if h : i < n then prev i h a else 0)
              (if h : n - i < n then prev (n - i) h b₂ else 0)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_Ico] at hi
        have hni : n - i < n := by omega
        simp [hni, map_add]
      have h2 :
          ∑ i ∈ Finset.range n,
            (if h : i < n then prev i h (star (n - i) a (b₁ + b₂)) else 0) =
          (∑ i ∈ Finset.range n,
            (if h : i < n then prev i h (star (n - i) a b₁) else 0)) +
          (∑ i ∈ Finset.range n,
            (if h : i < n then prev i h (star (n - i) a b₂) else 0)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        simp [hi, map_add]
      rw [h1, h2]; abel)
    (fun c a b => by
      have h1 :
          ∑ i ∈ Finset.Ico 1 n,
            μ (if h : i < n then prev i h a else 0)
              (if h : n - i < n then prev (n - i) h (c • b) else 0) =
          c • ∑ i ∈ Finset.Ico 1 n,
            μ (if h : i < n then prev i h a else 0)
              (if h : n - i < n then prev (n - i) h b else 0) := by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_Ico] at hi
        have hni : n - i < n := by omega
        simp [hni]
      have h2 :
          ∑ i ∈ Finset.range n,
            (if h : i < n then prev i h (star (n - i) a (c • b)) else 0) =
          c • ∑ i ∈ Finset.range n,
            (if h : i < n then prev i h (star (n - i) a b) else 0) := by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        simp [hi]
      rw [h1, h2, smul_sub])

/-- Recursive gauge transformation trivializing `star` when `d` is surjective. -/
noncomputable def rigidityGauge (μ : V →ₗ[k] V →ₗ[k] V)
    (hsurj : Function.Surjective (nonAssocDGLA k V μ).d)
    (star : ℕ → (V →ₗ[k] V →ₗ[k] V)) : ℕ → Module.End k V
  | 0 => LinearMap.id
  | n + 1 =>
      Classical.choose (hsurj (rigidityRhs μ star (n + 1)
        (fun i _ => rigidityGauge μ hsurj star i)))

lemma part3_rigidity (μ : V →ₗ[k] V →ₗ[k] V)
    (hsurj : Function.Surjective (nonAssocDGLA k V μ).d)
    (star : ℕ → (V →ₗ[k] V →ₗ[k] V)) (hstar : star 0 = μ) :
    DeformEquiv star (trivialDeform μ) := by
  let φ := rigidityGauge μ hsurj star
  have hφ0 : φ 0 = LinearMap.id := by simp [φ, rigidityGauge]
  refine ⟨φ, hφ0, ?_⟩
  intro m a b
  have hRHS_simp :
      ∑ i ∈ Finset.range (m + 1),
        ∑ j ∈ Finset.range (m + 1 - i), trivialDeform μ (m - i - j) (φ i a) (φ j b) =
      ∑ i ∈ Finset.range (m + 1), μ (φ i a) (φ (m - i) b) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.sum_eq_single (m - i)]
    · simp [trivialDeform]
    · intro j hj hne
      rw [Finset.mem_range] at hj
      have h0 : m - i - j ≠ 0 := by omega
      simp [trivialDeform, h0]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_range]
      omega
  rw [hRHS_simp]
  cases m with
  | zero => simp [φ, rigidityGauge, hstar]
  | succ n =>
      have hφn : (nonAssocDGLA k V μ).d (φ (n + 1)) =
          rigidityRhs μ star (n + 1) (fun i _ => φ i) := by
        have hdef : φ (n + 1) =
            Classical.choose (hsurj (rigidityRhs μ star (n + 1) (fun i _ => φ i))) := by
          simp [φ, rigidityGauge]
        rw [hdef]
        exact Classical.choose_spec (hsurj (rigidityRhs μ star (n + 1) (fun i _ => φ i)))
      have hd := congrArg (fun f : V →ₗ[k] V →ₗ[k] V => f a b) hφn
      change φ (n + 1) (μ a b) - μ (φ (n + 1) a) b - μ a (φ (n + 1) b) =
        (∑ i ∈ Finset.Ico 1 (n + 1),
          μ (if _h : i < n + 1 then φ i a else 0)
            (if _h : n + 1 - i < n + 1 then φ (n + 1 - i) b else 0)) -
        (∑ i ∈ Finset.range (n + 1),
          (if _h : i < n + 1 then φ i (star (n + 1 - i) a b) else 0)) at hd
      have hsum1 :
          ∑ i ∈ Finset.Ico 1 (n + 1),
            μ (if _h : i < n + 1 then φ i a else 0)
              (if _h : n + 1 - i < n + 1 then φ (n + 1 - i) b else 0) =
          ∑ i ∈ Finset.Ico 1 (n + 1), μ (φ i a) (φ (n + 1 - i) b) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_Ico] at hi
        have hni : n + 1 - i < n + 1 := by omega
        rw [dif_pos hi.2, dif_pos hni]
      have hsum2 :
          ∑ i ∈ Finset.range (n + 1),
            (if _h : i < n + 1 then φ i (star (n + 1 - i) a b) else 0) =
          ∑ i ∈ Finset.range (n + 1), φ i (star (n + 1 - i) a b) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        rw [dif_pos hi]
      rw [hsum1, hsum2] at hd
      rw [Finset.sum_range_succ (fun i => φ i (star (n + 1 - i) a b))]
      rw [Finset.sum_range_succ (fun i => μ (φ i a) (φ (n + 1 - i) b))]
      have hsplit_rhs :
          ∑ i ∈ Finset.range (n + 1), μ (φ i a) (φ (n + 1 - i) b) =
          μ a (φ (n + 1) b) + ∑ i ∈ Finset.Ico 1 (n + 1), μ (φ i a) (φ (n + 1 - i) b) := by
        have hset : Finset.range (n + 1) = insert 0 (Finset.Ico 1 (n + 1)) := by
          ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hset, Finset.sum_insert (by simp)]
        simp [φ, rigidityGauge]
      rw [hsplit_rhs]
      simp only [Nat.sub_self, hstar]
      rw [hφ0, LinearMap.id_apply]
      have hgoal :
          (∑ i ∈ Finset.range (n + 1), φ i (star (n + 1 - i) a b)) + φ (n + 1) (μ a b) -
            (μ a (φ (n + 1) b) +
              (∑ i ∈ Finset.Ico 1 (n + 1), μ (φ i a) (φ (n + 1 - i) b)) +
              μ (φ (n + 1) a) b) = 0 := by
        calc
          (∑ i ∈ Finset.range (n + 1), φ i (star (n + 1 - i) a b)) + φ (n + 1) (μ a b) -
              (μ a (φ (n + 1) b) +
                (∑ i ∈ Finset.Ico 1 (n + 1), μ (φ i a) (φ (n + 1 - i) b)) +
                μ (φ (n + 1) a) b)
            = (φ (n + 1) (μ a b) - μ (φ (n + 1) a) b - μ a (φ (n + 1) b)) -
              ((∑ i ∈ Finset.Ico 1 (n + 1), μ (φ i a) (φ (n + 1 - i) b)) -
                ∑ i ∈ Finset.range (n + 1), φ i (star (n + 1 - i) a b)) := by abel
          _ = 0 := by rw [hd, sub_self]
      exact sub_eq_zero.mp hgoal

end MainParts

end OMA.P_mo_280989

/-- Main solution theorem proving `OMA.S_mo_280989.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_280989.main := by
  intro k _ _ V _ _ μ
  refine ⟨OMA.P_mo_280989.nonAssocDGLA k V μ, LinearEquiv.refl k _, LinearEquiv.refl k _, ?_, ?_, ?_, ?_⟩
  · intro star' star hstar' hstar
    exact OMA.P_mo_280989.part1_equiv μ star' star hstar' hstar
  · intro r hr star' star hstar' hstar hagree
    exact OMA.P_mo_280989.part2_obstruction μ r hr star' star hstar' hstar hagree
  · intro hsurj star hstar
    exact OMA.P_mo_280989.part3_rigidity μ hsurj star hstar
  · intro f a b
    rfl
