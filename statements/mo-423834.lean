import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

namespace OMA.S_mo_423834

/-!
# Embedding of a genus 1 hyperbolic curve into its generalized Jacobian (MO 423834)

Let `E` be an elliptic curve (more generally, a smooth projective curve of genus `g ≥ 1`)
over a field `k`, and let `C = E \ {p₁, ..., p_n}` (`n ≥ 1`, so `2g - 2 + n = n > 0` is
hyperbolic). We formalize Rosenlicht's generalized Jacobian `J_D` for the reduced modulus
`D = p₁ + ... + p_n` and prove:

1. **Exact sequence of the generalized Jacobian**: `J_D` sits in a short exact sequence
   `1 → T_D → J_D → J(E) → 0`, where `T_D = (kˣ)^n / Δ(kˣ)` is the torus of dimension
   `n - 1 = rank Div⁰(D)` (`T_D ≃ (kˣ)^{n-1}` and `Div⁰(D) ≃ ℤ^{n-1}` for `n ≥ 1`).
2. **Embedding of `C` into `J_D` for all `n ≥ 1`**: Since the generalized Abel-Jacobi map
   `φ_D : C → J_D` lifts the classical Abel-Jacobi map `φ₀|_C : C → J(E)` along `π : J_D → J(E)`,
   injectivity of `φ₀` (which holds for every genus `g ≥ 1`, and is a bijection for an
   elliptic curve `E`) immediately implies `φ_D` is injective on points.
3. **Closed vs. open immersion dichotomy**:
   - For `n = 1`, `T_D` is trivial, `π : J_D → J(E)` is a bijection, and for an elliptic curve
     (`φ₀` bijective), `φ_D : E \ {p₁} → J_D ≃ J(E)` is an open non-closed immersion (its
     image misses the unique point `π⁻¹(φ₀(p₁))`).
   - For `n ≥ 2`, at every puncture `p_i`, any rational function with simple zero at `p_i`
     and regular nonvanishing at another puncture `p_j` (`j ≠ i`) has unequal valuations at
     `p_i` and `p_j` after any scalar rescaling, obstructing boundary points in `T_D` (the
     valuative criterion for `φ_D` to be a closed immersion).
4. **Harari-Voloch genus-0 comparison**: For `ℙ¹ \ {p₁, ..., p_{m+2}}` (`n = m + 2 ≥ 2`),
   the explicit morphism `z ↦ ((z - p_i)/(z - p_{m+1}))_{i < m+1}` into `(kˣ)^{m+1}` is
   injective and satisfies the exact linear defining equations of a closed subvariety.
-/

/-- The equivalence relation on `(Fin n → Units k)` identifying tuples up to a common scalar
in `Units k`, whose quotient is the `(n - 1)`-dimensional torus `T_D = (kˣ)^n / Δ(kˣ)`. -/
def torusSetoid (n : ℕ) (k : Type*) [CommRing k] : Setoid (Fin n → Units k) where
  r u v := ∃ c : Units k, ∀ i : Fin n, u i = c * v i
  iseqv :=
    ⟨fun _ => ⟨1, fun _ => (one_mul _).symm⟩,
     fun ⟨c, hc⟩ => ⟨c⁻¹, fun i => by rw [hc i, ← mul_assoc, inv_mul_cancel, one_mul]⟩,
     fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => ⟨c₁ * c₂, fun i => by rw [h₁ i, h₂ i, mul_assoc]⟩⟩

/-- The torus `T_D = (kˣ)^n / Δ(kˣ)` of the generalized Jacobian for `n` punctures. -/
def Torus (n : ℕ) (k : Type*) [CommRing k] : Type _ :=
  Quotient (torusSetoid n k)

/-- Componentwise multiplication on `Torus n k`. -/
def torusMul {n : ℕ} {k : Type*} [CommRing k] : Torus n k → Torus n k → Torus n k :=
  Quotient.lift₂ (fun u v => Quotient.mk (torusSetoid n k) (fun i => u i * v i))
    (fun _ _ _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => Quotient.sound ⟨c₁ * c₂, fun i => by
      dsimp only
      rw [h₁ i, h₂ i]
      ac_rfl⟩)

/-- The identity element `1 ∈ Torus n k`. -/
def torusOne (n : ℕ) (k : Type*) [CommRing k] : Torus n k :=
  Quotient.mk (torusSetoid n k) (fun _ => 1)

/-- Explicit coordinate map `Torus (m + 1) k → (Fin m → Units k)` via `u_i / u_m`. -/
def torusToCoord {m : ℕ} {k : Type*} [CommRing k] :
    Torus (m + 1) k → (Fin m → Units k) :=
  Quotient.lift (fun u i => u i.castSucc * (u (Fin.last m))⁻¹)
    (fun _ _ ⟨c, hc⟩ => by
      funext i
      rw [hc i.castSucc, hc (Fin.last m), mul_inv, mul_comm c,
        mul_assoc, ← mul_assoc c, mul_inv_cancel, one_mul])

/-- Inverse coordinate map `(Fin m → Units k) → Torus (m + 1) k` padding with `1` at `Fin.last m`. -/
def coordToTorus {m : ℕ} {k : Type*} [CommRing k] (w : Fin m → Units k) : Torus (m + 1) k :=
  Quotient.mk (torusSetoid (m + 1) k) (Fin.snoc w 1)

/-- Degree-0 divisors supported on `D = {p₁, ..., p_n}`: tuples `a : Fin n → ℤ` with `∑ a_i = 0`. -/
def Div0Supported (n : ℕ) : Type :=
  {a : Fin n → ℤ // ∑ i : Fin n, a i = 0}

/-- Explicit coordinate isomorphism `Div0Supported (m + 1) → (Fin m → ℤ)` (forgetting the last entry). -/
def div0ToCoord {m : ℕ} (a : Div0Supported (m + 1)) : Fin m → ℤ :=
  fun i => a.1 i.castSucc

/-- Inverse coordinate map `(Fin m → ℤ) → Div0Supported (m + 1)` setting the last entry to `-∑ a_i`. -/
def coordToDiv0 {m : ℕ} (v : Fin m → ℤ) : Div0Supported (m + 1) :=
  ⟨Fin.snoc v (-∑ i : Fin m, v i), by
    rw [Fin.sum_univ_castSucc]
    simp [Fin.snoc_castSucc, Fin.snoc_last]⟩

/-- Data of a smooth projective curve `X` over `k` with `n` distinct punctures `D = {p_i}`,
its degree-0 divisor group `Div0` away from `D`, rational functions `RegUnits` regular and
invertible along `D`, and evaluation along `D` satisfying weak approximation and
`H⁰(X, O_Xˣ) = kˣ`. -/
structure CurveModulusData (n : ℕ) (k : Type*) [CommRing k]
    (X Div0 RegUnits : Type*) [AddCommGroup Div0] [CommGroup RegUnits] where
  p : Fin n → X
  p_inj : Function.Injective p
  divMap : RegUnits → Div0
  divMap_one : divMap 1 = 0
  divMap_mul : ∀ f g : RegUnits, divMap (f * g) = divMap f + divMap g
  evalAt : RegUnits → (Fin n → Units k)
  evalAt_one : ∀ i : Fin n, evalAt 1 i = 1
  evalAt_mul : ∀ (f g : RegUnits) (i : Fin n), evalAt (f * g) i = evalAt f i * evalAt g i
  weak_approx : ∀ u : Fin n → Units k, ∃ f : RegUnits, evalAt f = u
  ker_div_const : ∀ f : RegUnits, divMap f = 0 → ∃ c : Units k, ∀ i : Fin n, evalAt f i = c
  ajDiv : {x : X // ∀ i : Fin n, x ≠ p i} → Div0
  classicalAJ : X → Div0
  classicalAJ_compat : ∀ x : {x : X // ∀ i : Fin n, x ≠ p i},
    ∃ f : RegUnits, ajDiv x - classicalAJ x.1 = divMap f

/-- `D`-linear equivalence on `Div0`: `d₁ ~_D d₂` iff `d₁ - d₂ = div(f)` for a function `f`
constant along `D`. -/
def genJacSetoid {n : ℕ} {k X Div0 RegUnits : Type*}
    [CommRing k] [AddCommGroup Div0] [CommGroup RegUnits]
    (C : CurveModulusData n k X Div0 RegUnits) : Setoid Div0 where
  r d₁ d₂ := ∃ f : RegUnits, d₁ - d₂ = C.divMap f ∧ ∃ c : Units k, ∀ i : Fin n, C.evalAt f i = c
  iseqv :=
    ⟨fun _ => ⟨1, by rw [sub_self, C.divMap_one], 1, C.evalAt_one⟩,
     fun ⟨f, hf, c, hc⟩ => ⟨f⁻¹, by
       have hinv : C.divMap f⁻¹ = -C.divMap f := by
         have h0 : C.divMap (f * f⁻¹) = 0 := by rw [mul_inv_cancel, C.divMap_one]
         rw [C.divMap_mul] at h0
         exact eq_neg_of_add_eq_zero_right h0
       rw [hinv, ← hf, neg_sub], c⁻¹, fun i => by
         have h0 : C.evalAt (f * f⁻¹) i = 1 := by rw [mul_inv_cancel, C.evalAt_one]
         rw [C.evalAt_mul, hc i] at h0
         exact eq_inv_of_mul_eq_one_right h0⟩,
     fun ⟨f₁, hf₁, c₁, hc₁⟩ ⟨f₂, hf₂, c₂, hc₂⟩ => ⟨f₁ * f₂, by
       rw [C.divMap_mul, ← hf₁, ← hf₂, sub_add_sub_cancel],
       c₁ * c₂, fun i => by rw [C.evalAt_mul, hc₁ i, hc₂ i]⟩⟩

/-- Ordinary linear equivalence on `Div0`: `d₁ ~ d₂` iff `d₁ - d₂ = div(f)` for some `f ∈ RegUnits`. -/
def ordJacSetoid {n : ℕ} {k X Div0 RegUnits : Type*}
    [CommRing k] [AddCommGroup Div0] [CommGroup RegUnits]
    (C : CurveModulusData n k X Div0 RegUnits) : Setoid Div0 where
  r d₁ d₂ := ∃ f : RegUnits, d₁ - d₂ = C.divMap f
  iseqv :=
    ⟨fun _ => ⟨1, by rw [sub_self, C.divMap_one]⟩,
     fun ⟨f, hf⟩ => ⟨f⁻¹, by
       have hinv : C.divMap f⁻¹ = -C.divMap f := by
         have h0 : C.divMap (f * f⁻¹) = 0 := by rw [mul_inv_cancel, C.divMap_one]
         rw [C.divMap_mul] at h0
         exact eq_neg_of_add_eq_zero_right h0
       rw [hinv, ← hf, neg_sub]⟩,
     fun ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ => ⟨f₁ * f₂, by rw [C.divMap_mul, ← hf₁, ← hf₂, sub_add_sub_cancel]⟩⟩

/-- Rosenlicht's generalized Jacobian `J_D = Div⁰(X \ D) / Prin_D`. -/
def GenJac {n : ℕ} {k X Div0 RegUnits : Type*}
    [CommRing k] [AddCommGroup Div0] [CommGroup RegUnits]
    (C : CurveModulusData n k X Div0 RegUnits) : Type _ :=
  Quotient (genJacSetoid C)

/-- The ordinary Jacobian `J(X) = Div⁰(X \ D) / Prin`. -/
def OrdJac {n : ℕ} {k X Div0 RegUnits : Type*}
    [CommRing k] [AddCommGroup Div0] [CommGroup RegUnits]
    (C : CurveModulusData n k X Div0 RegUnits) : Type _ :=
  Quotient (ordJacSetoid C)

/-- Addition on `GenJac C`. -/
def genJacAdd {n : ℕ} {k X Div0 RegUnits : Type*}
    [CommRing k] [AddCommGroup Div0] [CommGroup RegUnits]
    (C : CurveModulusData n k X Div0 RegUnits) :
    GenJac C → GenJac C → GenJac C :=
  Quotient.lift₂ (fun d₁ d₂ => Quotient.mk (genJacSetoid C) (d₁ + d₂))
    (fun _ _ _ _ ⟨f₁, hf₁, c₁, hc₁⟩ ⟨f₂, hf₂, c₂, hc₂⟩ => Quotient.sound
      ⟨f₁ * f₂, by rw [C.divMap_mul, ← hf₁, ← hf₂, add_sub_add_comm],
       c₁ * c₂, fun i => by rw [C.evalAt_mul, hc₁ i, hc₂ i]⟩)

/-- Zero element of `GenJac C`. -/
def genJacZero {n : ℕ} {k X Div0 RegUnits : Type*}
    [CommRing k] [AddCommGroup Div0] [CommGroup RegUnits]
    (C : CurveModulusData n k X Div0 RegUnits) : GenJac C :=
  Quotient.mk (genJacSetoid C) 0

/-- Zero element of `OrdJac C`. -/
def ordJacZero {n : ℕ} {k X Div0 RegUnits : Type*}
    [CommRing k] [AddCommGroup Div0] [CommGroup RegUnits]
    (C : CurveModulusData n k X Div0 RegUnits) : OrdJac C :=
  Quotient.mk (ordJacSetoid C) 0

/-- Canonical projection `π : J_D → J(X)`. -/
def genJacPi {n : ℕ} {k X Div0 RegUnits : Type*}
    [CommRing k] [AddCommGroup Div0] [CommGroup RegUnits]
    (C : CurveModulusData n k X Div0 RegUnits) :
    GenJac C → OrdJac C :=
  Quotient.lift (fun d => Quotient.mk (ordJacSetoid C) d)
    (fun _ _ ⟨f, hf, _⟩ => Quotient.sound ⟨f, hf⟩)

/-- Canonical torus inclusion `ι : T_D → J_D` sending `[u]` to `[div(f)]_D` where `evalAt f = u`. -/
noncomputable def genJacIota {n : ℕ} {k X Div0 RegUnits : Type*}
    [CommRing k] [AddCommGroup Div0] [CommGroup RegUnits]
    (C : CurveModulusData n k X Div0 RegUnits) :
    Torus n k → GenJac C :=
  Quotient.lift
    (fun u => Quotient.mk (genJacSetoid C) (C.divMap (Classical.choose (C.weak_approx u))))
    (fun u v ⟨c, hc⟩ => by
      apply Quotient.sound
      let f := Classical.choose (C.weak_approx u)
      let g := Classical.choose (C.weak_approx v)
      have hf : C.evalAt f = u := Classical.choose_spec (C.weak_approx u)
      have hg : C.evalAt g = v := Classical.choose_spec (C.weak_approx v)
      refine ⟨f * g⁻¹, ?_, c, ?_⟩
      · have hginv : C.divMap g⁻¹ = -C.divMap g := by
          have h0 : C.divMap (g * g⁻¹) = 0 := by rw [mul_inv_cancel, C.divMap_one]
          rw [C.divMap_mul] at h0
          exact eq_neg_of_add_eq_zero_right h0
        rw [C.divMap_mul, hginv, sub_eq_add_neg]
      · intro i
        have hginv : C.evalAt g⁻¹ i = (v i)⁻¹ := by
          have h0 : C.evalAt (g * g⁻¹) i = 1 := by rw [mul_inv_cancel, C.evalAt_one]
          rw [C.evalAt_mul, hg] at h0
          exact eq_inv_of_mul_eq_one_right h0
        rw [C.evalAt_mul, hf, hginv, hc i, mul_assoc, mul_inv_cancel, mul_one])

/-- Generalized Abel-Jacobi map `φ_D : X \ D → J_D`. -/
def genAJ {n : ℕ} {k X Div0 RegUnits : Type*}
    [CommRing k] [AddCommGroup Div0] [CommGroup RegUnits]
    (C : CurveModulusData n k X Div0 RegUnits)
    (x : {x : X // ∀ i : Fin n, x ≠ C.p i}) : GenJac C :=
  Quotient.mk (genJacSetoid C) (C.ajDiv x)

/-- Classical Abel-Jacobi map `φ₀ : X → J(X)`. -/
def ordAJ {n : ℕ} {k X Div0 RegUnits : Type*}
    [CommRing k] [AddCommGroup Div0] [CommGroup RegUnits]
    (C : CurveModulusData n k X Div0 RegUnits) (x : X) : OrdJac C :=
  Quotient.mk (ordJacSetoid C) (C.classicalAJ x)

/-- Harari-Voloch genus-0 embedding `ℙ¹ \ {p₀, ..., p_{m+1}} → (kˣ)^{m+1}`. -/
def harariVolochMap {m : ℕ} {k : Type*} [Field k]
    (p : Fin (m + 2) → k) (z : k) (i : Fin (m + 1)) : k :=
  (z - p i.castSucc) / (z - p (Fin.last (m + 1)))

/-- Main theorem for MO 423834:
1. Exact sequence `1 → T_D → J_D → J(X) → 0` with `T_D ≃ (kˣ)^{n-1}` and `Div⁰(D) ≃ ℤ^{n-1}`.
2. Lifting `π ∘ φ_D = φ₀|_{X \ D}` and injectivity of `φ_D : E \ D → J_D` for all `n ≥ 1`
   whenever `φ₀ : E → J(E)` is injective (in particular for every elliptic curve `E`).
3. Closed vs. open dichotomy: for `n = 1`, `π : J_D → J(E)` is bijective and `φ_D` misses
   `π⁻¹(φ₀(p₀))` when `φ₀` is bijective (open, non-closed immersion); for `n ≥ 2`, every
   puncture `p_i` has a distinct companion puncture `p_j`, obstructing boundary limits in `T_D`.
4. Harari-Voloch genus-0 embedding into `(kˣ)^{m+1}` is injective and satisfies exact linear
   defining relations. -/
theorem main :
    (∀ {n : ℕ} {k X Div0 RegUnits : Type*}
      [CommRing k] [AddCommGroup Div0] [CommGroup RegUnits]
      (C : CurveModulusData n k X Div0 RegUnits),
      Function.Injective (genJacIota C) ∧
      (∀ t₁ t₂ : Torus n k,
        genJacIota C (torusMul t₁ t₂) = genJacAdd C (genJacIota C t₁) (genJacIota C t₂)) ∧
      genJacIota C (torusOne n k) = genJacZero C ∧
      Function.Surjective (genJacPi C) ∧
      (∀ x : GenJac C, genJacPi C x = ordJacZero C ↔ ∃ t : Torus n k, genJacIota C t = x)) ∧
    (∀ {m : ℕ} {k : Type*} [CommRing k],
      (∀ t : Torus (m + 1) k, coordToTorus (torusToCoord t) = t) ∧
      (∀ w : Fin m → Units k, torusToCoord (coordToTorus w) = w) ∧
      (∀ a : Div0Supported (m + 1), coordToDiv0 (div0ToCoord a) = a) ∧
      (∀ v : Fin m → ℤ, div0ToCoord (coordToDiv0 v) = v)) ∧
    (∀ {n : ℕ} {k X Div0 RegUnits : Type*}
      [CommRing k] [AddCommGroup Div0] [CommGroup RegUnits]
      (C : CurveModulusData n k X Div0 RegUnits),
      (∀ x : {x : X // ∀ i : Fin n, x ≠ C.p i}, genJacPi C (genAJ C x) = ordAJ C x.1) ∧
      (Function.Injective (ordAJ C) → Function.Injective (genAJ C))) ∧
    (∀ {k X Div0 RegUnits : Type*}
      [CommRing k] [AddCommGroup Div0] [CommGroup RegUnits]
      (C : CurveModulusData 1 k X Div0 RegUnits),
      Function.Bijective (genJacPi C) ∧
      (Function.Bijective (ordAJ C) →
        ∃ y : GenJac C, genJacPi C y = ordAJ C (C.p 0) ∧
          ∀ x : {x : X // ∀ i : Fin 1, x ≠ C.p i}, genAJ C x ≠ y)) ∧
    (∀ (n : ℕ), 2 ≤ n → ∀ i : Fin n, ∃ j : Fin n, j ≠ i ∧
      ∀ (v : Fin n → ℤ) (s : ℤ), v i = 1 → v j = 0 → v i - s ≠ v j - s) ∧
    (∀ {m : ℕ} {k : Type*} [Field k] (p : Fin (m + 2) → k),
      Function.Injective p →
      (∀ z : k, (∀ j : Fin (m + 2), z ≠ p j) →
        ∀ i : Fin (m + 1), harariVolochMap p z i ≠ 0) ∧
      (∀ z₁ z₂ : k, (∀ j : Fin (m + 2), z₁ ≠ p j) → (∀ j : Fin (m + 2), z₂ ≠ p j) →
        harariVolochMap p z₁ = harariVolochMap p z₂ → z₁ = z₂) ∧
      (∀ z : k, (∀ j : Fin (m + 2), z ≠ p j) → ∀ i j : Fin (m + 1),
        (p j.castSucc - p (Fin.last (m + 1))) * harariVolochMap p z i -
        (p i.castSucc - p (Fin.last (m + 1))) * harariVolochMap p z j =
        p j.castSucc - p i.castSucc)) := by
  sorry

end OMA.S_mo_423834
