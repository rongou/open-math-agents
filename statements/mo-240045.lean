import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.Algebra.Defs

namespace OMA.S_mo_240045

/-- A two-sided ideal predicate on an associative unital ring. -/
def IsTwoSidedIdeal {E : Type*} [Ring E] (I : E → Prop) : Prop :=
  (∀ x y, I x → I y → I (x + y)) ∧
  (∀ x, I x → I (-x)) ∧
  (∀ x y, I x → I (x * y)) ∧
  (∀ x y, I y → I (x * y))

/-- An `n`-dimensional cubic decomposition of a ring `E` into pairs of two-sided ideals. -/
def IsCubicDecomp {E : Type*} [Ring E] {n : ℕ}
    (Ep Em : Fin n → E → Prop) : Prop :=
  ∀ i : Fin n, IsTwoSidedIdeal (Ep i) ∧ IsTwoSidedIdeal (Em i)

/-- A choice of splittings `1 = eᵢ + (1 - eᵢ)` with `eᵢ ∈ Eᵢ⁺` and `1 - eᵢ ∈ Eᵢ⁻`. -/
def IsSplitting {E : Type*} [Ring E] {n : ℕ}
    (Ep Em : Fin n → E → Prop) (e : Fin n → E) : Prop :=
  ∀ i : Fin n, Ep i (e i) ∧ Em i (1 - e i)

/-- The trace ideal `E_tr = ⋂ᵢ (Eᵢ⁺ ∩ Eᵢ⁻)`. -/
def ETr {E : Type*} {n : ℕ}
    (Ep Em : Fin n → E → Prop) (x : E) : Prop :=
  ∀ i : Fin n, Ep i x ∧ Em i x

/-- The ring commutator `[x, y] = x y - y x`. -/
def comm {E : Type*} [Ring E] (x y : E) : E :=
  x * y - y * x

/-- A `k`-linear trace map on `E_tr` vanishing on `[E_tr, E]`. -/
def IsTraceMap {k E : Type*} [CommRing k] [Ring E] [Algebra k E] {n : ℕ}
    (Ep Em : Fin n → E → Prop) (tr : E → k) : Prop :=
  (∀ x y, ETr Ep Em x → ETr Ep Em y → tr (x + y) = tr x + tr y) ∧
  (∀ (c : k) (x : E), ETr Ep Em x → tr (c • x) = c * tr x) ∧
  (∀ x y, ETr Ep Em (x * y) → ETr Ep Em (y * x) → tr (comm x y) = 0)

/-- Ordered noncommutative product `f₀ · [e₀, f_{σ(0)}] · … · [e_{n-1}, f_{σ(n-1)}]`. -/
def orderedCommProd {E : Type*} [Ring E] {n : ℕ}
    (e : Fin n → E) (f : Fin n → E) (σ : Equiv.Perm (Fin n)) (f₀ : E) : E :=
  (List.finRange n).foldl (fun acc i => acc * comm (e i) (f (σ i))) f₀

/-- Explicit `n`-dimensional Tate–Beilinson residue cocycle
    `∑_{σ ∈ Sₙ} sgn(σ) · tr(f₀ · [e₀, f_{σ(0)}] · … · [e_{n-1}, f_{σ(n-1)}])`. -/
def tateBeilinsonRes {k E : Type*} [CommRing k] [Ring E] {n : ℕ}
    (e : Fin n → E) (tr : E → k) (f₀ : E) (f : Fin n → E) : k :=
  ∑ σ : Equiv.Perm (Fin n),
    ((Equiv.Perm.sign σ : ℤ) : k) * tr (orderedCommProd e f σ f₀)

/-- Explicit construction of the `n`-dimensional Tate–Beilinson residue on a cubically
decomposed unital `k`-algebra `E` with a commutative `k`-subalgebra `K ⊆ E`:
1. Every summand `f₀ · ∏ᵢ [eᵢ, f_{σ(i)}]` lies in `E_tr`.
2. The residue `tateBeilinsonRes` is independent of the choice of splittings `e`.
3. It satisfies all universal Kähler `(m+1)`-form identities on `K` (`k`-multilinearity,
   alternating property, vanishing on constants `algebraMap k E c`, and the Leibniz rule),
   hence defines a canonical `k`-linear residue functional `Ω^{m+1}_{K/k} → k`.
4. For `n = 1`, it agrees with Tate's classical formula `tr([f₁, g₁])` for any
   decompositions `f = f₁ + f₂`, `g = g₁ + g₂` with `f₁, g₁ ∈ E⁺` and `f₂, g₂ ∈ E⁻`
   (up to a factor of `2` for arbitrary splittings, and identically for idempotent splittings). -/
theorem main :
    ∀ {k E : Type*} [CommRing k] [Ring E] [Algebra k E]
      (m : ℕ)
      (Ep Em : Fin (m + 1) → E → Prop)
      (tr : E → k)
      (K : E → Prop),
      IsCubicDecomp Ep Em →
      IsTraceMap Ep Em tr →
      (∀ x y, K x → K y → x * y = y * x) →
      (∀ (e : Fin (m + 1) → E), IsSplitting Ep Em e →
        ∀ (f₀ : E) (f : Fin (m + 1) → E) (σ : Equiv.Perm (Fin (m + 1))),
          ETr Ep Em (orderedCommProd e f σ f₀)) ∧
      (∀ (e₁ e₂ : Fin (m + 1) → E), IsSplitting Ep Em e₁ → IsSplitting Ep Em e₂ →
        ∀ (f₀ : E) (f : Fin (m + 1) → E), K f₀ → (∀ j, K (f j)) →
          tateBeilinsonRes e₁ tr f₀ f = tateBeilinsonRes e₂ tr f₀ f) ∧
      (∀ (e : Fin (m + 1) → E), IsSplitting Ep Em e →
        ∀ (f₀ : E) (f : Fin (m + 1) → E), K f₀ → (∀ j, K (f j)) →
          (∀ g₀,
            tateBeilinsonRes e tr (f₀ + g₀) f =
              tateBeilinsonRes e tr f₀ f + tateBeilinsonRes e tr g₀ f) ∧
          (∀ c : k,
            tateBeilinsonRes e tr (c • f₀) f = c * tateBeilinsonRes e tr f₀ f) ∧
          (∀ (r : Fin (m + 1)) (g h : E),
            tateBeilinsonRes e tr f₀ (Function.update f r (g + h)) =
              tateBeilinsonRes e tr f₀ (Function.update f r g) +
              tateBeilinsonRes e tr f₀ (Function.update f r h)) ∧
          (∀ (r : Fin (m + 1)) (c : k) (g : E),
            tateBeilinsonRes e tr f₀ (Function.update f r (c • g)) =
              c * tateBeilinsonRes e tr f₀ (Function.update f r g)) ∧
          (∀ (a b : Fin (m + 1)), a ≠ b → f a = f b →
            tateBeilinsonRes e tr f₀ f = 0) ∧
          (∀ (r : Fin (m + 1)) (c : k), f r = algebraMap k E c →
            tateBeilinsonRes e tr f₀ f = 0) ∧
          (∀ (r : Fin (m + 1)) (g h : E), K g → K h →
            tateBeilinsonRes e tr f₀ (Function.update f r (g * h)) =
              tateBeilinsonRes e tr (f₀ * g) (Function.update f r h) +
              tateBeilinsonRes e tr (f₀ * h) (Function.update f r g))) ∧
      (∀ (Ep₁ Em₁ : Fin 1 → E → Prop) (tr₁ : E → k) (e₁ : Fin 1 → E),
        IsCubicDecomp Ep₁ Em₁ →
        IsTraceMap Ep₁ Em₁ tr₁ →
        IsSplitting Ep₁ Em₁ e₁ →
        ∀ (f g f₁ f₂ g₁ g₂ : E),
          K f → K g →
          Ep₁ 0 f₁ → Em₁ 0 f₂ → f = f₁ + f₂ →
          Ep₁ 0 g₁ → Em₁ 0 g₂ → g = g₁ + g₂ →
          ETr Ep₁ Em₁ (comm f₁ g₁) ∧
          2 * tr₁ (comm f₁ g₁) = 2 * tateBeilinsonRes e₁ tr₁ f (fun _ => g) ∧
          (e₁ 0 * e₁ 0 = e₁ 0 →
            tr₁ (comm f₁ g₁) = tateBeilinsonRes e₁ tr₁ f (fun _ => g))) := by
  sorry

end OMA.S_mo_240045
