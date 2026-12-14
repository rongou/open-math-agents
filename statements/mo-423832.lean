/-
Copyright 2026 The Open Math Agents Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Problem `mo-423832`

Automorphisms of finite order on complex algebraic K3 surfaces:
Does there exist a smooth complex algebraic K3 surface admitting infinitely many regular
algebraic automorphisms of finite order?

We formalize smooth projective hypersurfaces `X = V(F) ⊆ ℙ¹_ℂ × ℙ¹_ℂ × ℙ¹_ℂ` of multidegree
`(2, 2, 2)` (Wehler K3 surfaces, which are smooth complex projective K3 surfaces by adjunction
and the Lefschetz hyperplane theorem), together with their regular algebraic automorphisms
(bijections whose forward and inverse maps are locally given on Zariski open covers by
trihomogeneous polynomial pairs), and assert the existence of such a K3 surface having
infinitely many distinct regular automorphisms of finite order.
-/

namespace OMA.S_mo_423832

/-- The complex projective line `ℙ¹_ℂ`. -/
abbrev P1C : Type := Projectivization ℂ (Fin 2 → ℂ)

/-- A polynomial in `ℂ[x₀, x₁, y₀, y₁, z₀, z₁]` is trihomogeneous of multidegree `(d₁, d₂, d₃)`
if every monomial in its support has degree `d₁` in `(x₀, x₁)`, `d₂` in `(y₀, y₁)`, and `d₃` in
`(z₀, z₁)`. -/
def IsTriHomogeneous (d₁ d₂ d₃ : ℕ) (P : MvPolynomial (Fin 6) ℂ) : Prop :=
  ∀ m ∈ P.support, m 0 + m 1 = d₁ ∧ m 2 + m 3 = d₂ ∧ m 4 + m 5 = d₃

/-- Evaluate a polynomial in `ℂ[x₀, x₁, y₀, y₁, z₀, z₁]` at three vectors `x, y, z : Fin 2 → ℂ`. -/
noncomputable def eval6 (P : MvPolynomial (Fin 6) ℂ) (x y z : Fin 2 → ℂ) : ℂ :=
  MvPolynomial.eval (fun i : Fin 6 =>
    match i.val with
    | 0 => x 0
    | 1 => x 1
    | 2 => y 0
    | 3 => y 1
    | 4 => z 0
    | _ => z 1) P

/-- A polynomial vanishes at a point `p ∈ ℙ¹_ℂ × ℙ¹_ℂ × ℙ¹_ℂ` if it vanishes on every triple of
nonzero homogeneous representatives of `p`. -/
def VanishesAt (P : MvPolynomial (Fin 6) ℂ) (p : P1C × P1C × P1C) : Prop :=
  ∀ (x y z : Fin 2 → ℂ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0),
    p = (Projectivization.mk ℂ x hx, Projectivization.mk ℂ y hy, Projectivization.mk ℂ z hz) →
      eval6 P x y z = 0

/-- The projective hypersurface `V(F) ⊆ ℙ¹_ℂ × ℙ¹_ℂ × ℙ¹_ℂ` cut out by `F`. -/
def WehlerSurface (F : MvPolynomial (Fin 6) ℂ) : Type :=
  { p : P1C × P1C × P1C // VanishesAt F p }

/-- `V(F) ⊆ ℙ¹_ℂ × ℙ¹_ℂ × ℙ¹_ℂ` is a smooth Wehler K3 surface: `F` is trihomogeneous of
multidegree `(2, 2, 2)` and satisfies the Jacobian smoothness criterion at every point of `V(F)`. -/
def IsSmoothWehlerK3 (F : MvPolynomial (Fin 6) ℂ) : Prop :=
  IsTriHomogeneous 2 2 2 F ∧
  ∀ (p : WehlerSurface F) (x y z : Fin 2 → ℂ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0),
    p.1 = (Projectivization.mk ℂ x hx, Projectivization.mk ℂ y hy, Projectivization.mk ℂ z hz) →
      ∃ i : Fin 6, eval6 (MvPolynomial.pderiv i F) x y z ≠ 0

/-- A map `f : V(F) → V(F)` is a regular algebraic morphism if every point has a principal Zariski
open neighborhood `{G ≠ 0}` on which `f` is given by three pairs of trihomogeneous polynomials
of matching multidegrees. -/
def IsRegularMap (F : MvPolynomial (Fin 6) ℂ) (f : WehlerSurface F → WehlerSurface F) : Prop :=
  ∀ p : WehlerSurface F,
    ∃ (g₁ g₂ g₃ a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : ℕ)
      (G P₀ P₁ Q₀ Q₁ R₀ R₁ : MvPolynomial (Fin 6) ℂ),
      IsTriHomogeneous g₁ g₂ g₃ G ∧ ¬ VanishesAt G p.1 ∧
      IsTriHomogeneous a₁ a₂ a₃ P₀ ∧ IsTriHomogeneous a₁ a₂ a₃ P₁ ∧
      IsTriHomogeneous b₁ b₂ b₃ Q₀ ∧ IsTriHomogeneous b₁ b₂ b₃ Q₁ ∧
      IsTriHomogeneous c₁ c₂ c₃ R₀ ∧ IsTriHomogeneous c₁ c₂ c₃ R₁ ∧
      ∀ (q : WehlerSurface F) (x y z : Fin 2 → ℂ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0),
        ¬ VanishesAt G q.1 →
        q.1 = (Projectivization.mk ℂ x hx, Projectivization.mk ℂ y hy, Projectivization.mk ℂ z hz) →
        ∃ (hP : (fun j : Fin 2 => if j = 0 then eval6 P₀ x y z else eval6 P₁ x y z) ≠ 0)
          (hQ : (fun j : Fin 2 => if j = 0 then eval6 Q₀ x y z else eval6 Q₁ x y z) ≠ 0)
          (hR : (fun j : Fin 2 => if j = 0 then eval6 R₀ x y z else eval6 R₁ x y z) ≠ 0),
          (f q).1 =
            (Projectivization.mk ℂ (fun j => if j = 0 then eval6 P₀ x y z else eval6 P₁ x y z) hP,
             Projectivization.mk ℂ (fun j => if j = 0 then eval6 Q₀ x y z else eval6 Q₁ x y z) hQ,
             Projectivization.mk ℂ (fun j => if j = 0 then eval6 R₀ x y z else eval6 R₁ x y z) hR)

/-- A regular algebraic automorphism of `V(F) ⊆ ℙ¹_ℂ × ℙ¹_ℂ × ℙ¹_ℂ`. -/
structure RegularAut (F : MvPolynomial (Fin 6) ℂ) where
  toFun : WehlerSurface F → WehlerSurface F
  invFun : WehlerSurface F → WehlerSurface F
  left_inv : Function.LeftInverse invFun toFun
  right_inv : Function.RightInverse invFun toFun
  regular_toFun : IsRegularMap F toFun
  regular_invFun : IsRegularMap F invFun

/-- There exists a smooth complex algebraic K3 surface (realized as a smooth `(2, 2, 2)` Wehler
hypersurface in `ℙ¹_ℂ × ℙ¹_ℂ × ℙ¹_ℂ`) admitting infinitely many distinct regular algebraic
automorphisms of finite order. -/
theorem main :
    ∃ F : MvPolynomial (Fin 6) ℂ,
      IsSmoothWehlerK3 F ∧
      ∃ auts : ℕ → RegularAut F,
        Function.Injective (fun n => (auts n).toFun) ∧
        ∀ n : ℕ, ∃ k : ℕ, 0 < k ∧ (auts n).toFun^[k] = id := by
  sorry

end OMA.S_mo_423832
