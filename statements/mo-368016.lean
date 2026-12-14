import Mathlib.LinearAlgebra.Quotient.Basic

namespace OMA.S_mo_368016

/-!
# Derived Inertia Invariants for Pro-Cyclic Tame Inertia vs. Finite Cyclic Quotients (MO 368016)

Let `E` be a field and `V` an arbitrary `E`-vector space equipped with an inertia generator
`s : V →ₗ[E] V` acting through a finite cyclic quotient (`s ^ m = 1`, `m ≥ 1`).
We resolve the contrast between Scholze's two-term complex `[V^I → V^I(1)]` for the pro-cyclic
tame inertia group `ℤ_ℓ(1)` over `E = ℚ̄_ℓ` and the infinite periodic complex
`0 → V —(s-1)→ V —(N)→ V —(s-1)→ …` for a finite cyclic group `C_m = ⟨s⟩`:

1. **Tame pro-cyclic two-term complex & Tate twist (`(m : E) ≠ 0`)**:
   The invariant and coinvariant subspaces split `V` as a direct sum
   `IsCompl (ker (s - 1)) (range (s - 1))`, so the canonical map
   `tameH0ToH1 s : ker (s - 1) →ₗ[E] V ⧸ range (s - 1)` is a bijection (`H^0 ≅ H^1`).
   Moreover, for any geometric Frobenius `F : V →ₗ[E] V` satisfying `s ∘ F = F ∘ s ^ q`,
   the pair `(F, F ∘ normOp s q)` is a strict cochain endomorphism of `[V —(s-1)→ V]`
   (`(s - 1) ∘ F = (F ∘ normOp s q) ∘ (s - 1)`), preserving `ker (s - 1)` and acting on
   `H^1 ≅ ker (s - 1)` as the cyclotomic Tate twist `v ↦ (q : E) • F v`.
2. **Finite cyclic periodic complex `0 → V —(s-1)→ V —(N_m)→ V → …` (`s ^ m = 1`)**:
   The differentials `cyclicDiff s m k` satisfy `d_{k+1} ∘ d_k = 0` for all `k : ℕ`.
   - When `(m : E) ≠ 0` (e.g. `E = ℚ̄_ℓ`), the complex is exact in all positive degrees:
     `ker (d_k) = range (d_{k-1})` for every `k ≥ 1`, so `H^k(C_m, V) = 0` for all `k ≥ 1`
     (showing why replacing pro-cyclic `ℤ_ℓ(1)` by finite cyclic `C_m` kills `H^1 = V^I(1)`).
   - When `(m : E) = 0` (e.g. `E = 𝔽_ℓ` with `ℓ ∣ m`) and `s = 1` on any nontrivial `V`,
     every differential vanishes (`d_k = 0`), so `range (d_{k-1}) = ⊥ < ⊤ = ker (d_k)` for
     every `k ≥ 1` (unbounded cohomology `H^k(C_m, V) ≅ V ≠ 0` in all degrees, obstructing
     any two-term representation).
-/

/-- The norm operator `N_n(s) = ∑_{j=0}^{n-1} s^j` in `End_E(V)`. -/
def normOp {E V : Type*} [Ring E] [AddCommGroup V] [Module E V]
    (s : V →ₗ[E] V) : ℕ → (V →ₗ[E] V)
  | 0 => 0
  | n + 1 => normOp s n + s ^ n

/-- The periodic cochain differential of the standard resolution for a finite cyclic group
`C_m = ⟨s⟩`: `d_{2j} = s - 1` and `d_{2j+1} = N_m(s)`. -/
def cyclicDiff {E V : Type*} [Ring E] [AddCommGroup V] [Module E V]
    (s : V →ₗ[E] V) (m k : ℕ) : V →ₗ[E] V :=
  if k % 2 = 0 then s - 1 else normOp s m

/-- The canonical comparison map `V^I = ker(s - 1) → V / range(s - 1) = V_I` from `H^0` to `H^1`
of the two-term pro-cyclic tame inertia complex `0 → V —(s-1)→ V → 0`. -/
def tameH0ToH1 {E V : Type*} [Ring E] [AddCommGroup V] [Module E V]
    (s : V →ₗ[E] V) : LinearMap.ker (s - 1) →ₗ[E] V ⧸ LinearMap.range (s - 1) :=
  (Submodule.mkQ (LinearMap.range (s - 1))).comp (LinearMap.ker (s - 1)).subtype

theorem main :
    (∀ {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
      (s : V →ₗ[E] V) (m : ℕ),
      s ^ m = 1 → (m : E) ≠ 0 →
      IsCompl (LinearMap.ker (s - 1)) (LinearMap.range (s - 1)) ∧
      Function.Bijective (tameH0ToH1 s) ∧
      (∀ (F : V →ₗ[E] V) (q : ℕ),
        s.comp F = F.comp (s ^ q) →
        (s - 1).comp F = (F.comp (normOp s q)).comp (s - 1) ∧
        ∀ v ∈ LinearMap.ker (s - 1),
          F v ∈ LinearMap.ker (s - 1) ∧
          (F.comp (normOp s q)) v = (q : E) • F v)) ∧
    (∀ {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
      (s : V →ₗ[E] V) (m : ℕ),
      s ^ m = 1 →
      (∀ k : ℕ, (cyclicDiff s m (k + 1)).comp (cyclicDiff s m k) = 0) ∧
      ((m : E) ≠ 0 →
        ∀ k : ℕ, 1 ≤ k →
          LinearMap.ker (cyclicDiff s m k) = LinearMap.range (cyclicDiff s m (k - 1)))) ∧
    (∀ {E V : Type*} [Field E] [AddCommGroup V] [Module E V] [Nontrivial V]
      (m : ℕ),
      (m : E) = 0 →
      (∀ k : ℕ, cyclicDiff (1 : V →ₗ[E] V) m k = 0) ∧
      (∀ k : ℕ, 1 ≤ k →
        LinearMap.range (cyclicDiff (1 : V →ₗ[E] V) m (k - 1)) <
          LinearMap.ker (cyclicDiff (1 : V →ₗ[E] V) m k))) := by
  sorry

end OMA.S_mo_368016
