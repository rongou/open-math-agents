import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Order.Field.Rat

namespace OMA.S_mo_104538

/--
MO 104538 asks why the pullback of a nef and big divisor under a generically finite morphism
is still nef and big.

This theorem formalizes the cone-theoretic characterization and pullback argument from the
answer (in `N¹(X)_ℚ` modeled as a `ℚ`-vector space equipped with cones `Nef`, `Ample`, `Eff`):
1. (Characterization of nef and big divisors) Assume `Nef` is closed under `ℚ_{≥0}`-scaling,
   `Ample` is closed under `ℚ_{>0}`-scaling, `Eff` is closed under `ℚ_{≥0}`-scaling, and
   `Nef + Ample ⊆ Ample`. Then for any `D ∈ Nef`:
   `D` is big (i.e. `∃ (k : ℚ) (A E : V), 0 < k ∧ A ∈ Ample ∧ E ∈ Eff ∧ k • D = A + E`)
   if and only if `∃ (ε : ℚ) (E : V), 0 < ε ∧ E ∈ Eff ∧ D - ε • E ∈ Ample`.
   Moreover, whenever `k • D = A + E` with `0 < k`, `D - (1 / h) • E ∈ Ample` for every `h > k`.
2. (Pullback under finite morphisms in Stein factorization) Any `ℚ`-linear map `pull : V →ₗ[ℚ] W`
   mapping `Nef_V ⊆ Nef_W`, `Ample_V ⊆ Ample_W`, and `Eff_V ⊆ Eff_W` preserves nef and big
   divisors.

Credit: @yhay81
-/
theorem main :
    ∀ (V W : Type) [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
      (NefV AmpleV EffV : Set V) (NefW AmpleW EffW : Set W)
      (_hNefV_smul : ∀ (c : ℚ) (x : V), 0 ≤ c → x ∈ NefV → c • x ∈ NefV)
      (_hAmpleV_smul : ∀ (c : ℚ) (x : V), 0 < c → x ∈ AmpleV → c • x ∈ AmpleV)
      (_hNef_AmpleV : ∀ (x y : V), x ∈ NefV → y ∈ AmpleV → x + y ∈ AmpleV)
      (_hAmpleW_smul : ∀ (c : ℚ) (x : W), 0 < c → x ∈ AmpleW → c • x ∈ AmpleW)
      (_hEffW_smul : ∀ (c : ℚ) (x : W), 0 ≤ c → x ∈ EffW → c • x ∈ EffW)
      (pull : V →ₗ[ℚ] W)
      (_hpull_Nef : ∀ x ∈ NefV, pull x ∈ NefW)
      (_hpull_Ample : ∀ x ∈ AmpleV, pull x ∈ AmpleW)
      (_hpull_Eff : ∀ x ∈ EffV, pull x ∈ EffW),
      (∀ D ∈ NefV,
        (∃ (k : ℚ) (A E : V), 0 < k ∧ A ∈ AmpleV ∧ E ∈ EffV ∧ k • D = A + E) ↔
        (∃ (ε : ℚ) (E : V), 0 < ε ∧ E ∈ EffV ∧ D - ε • E ∈ AmpleV)) ∧
      (∀ (D A E : V) (k h : ℚ),
        D ∈ NefV → A ∈ AmpleV → 0 < k → k < h → k • D = A + E →
        D - (1 / h) • E ∈ AmpleV) ∧
      (∀ D ∈ NefV,
        (∃ (k : ℚ) (A E : V), 0 < k ∧ A ∈ AmpleV ∧ E ∈ EffV ∧ k • D = A + E) →
        pull D ∈ NefW ∧
        ∃ (k : ℚ) (A' E' : W), 0 < k ∧ A' ∈ AmpleW ∧ E' ∈ EffW ∧ k • pull D = A' + E') := by
  sorry

end OMA.S_mo_104538
