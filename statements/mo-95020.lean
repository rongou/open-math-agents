import Mathlib.Algebra.Field.Defs

/-!
# Effective 3-Jet Recognition Criterion for ADE Surface Singularities (MO 95020)

Source: https://mathoverflow.net/questions/95020
Title: How can one determine if a singularity is ADE?

Given a hypersurface surface singularity f(x, y, z) = 0 at the origin 0 ∈ 𝔸_K^3 over a field K
with char(K) ≠ 2, formal isomorphism of completed local rings K[[x, y, z]]/(f) ≅ K[[x, y, z]]/(g)
induces 3-jet contact equivalence (Φ(f) ≡ u · g mod m^4) for an invertible linear part L ∈ GL_3(K),
a homogeneous quadratic map Q : K^3 → K^3, and a unit u = u_0 + u_1 + O(2) with u_0 ≠ 0:
  - degree 2:  f_2(L(v)) = u_0 · g_2(v),
  - degree 3:  B_{f_2}(L(v), Q(v)) + f_3(L(v)) = u_0 · g_3(v) + u_1(v) · g_2(v),
where B_{f_2}(a, b) = f_2(a + b) - f_2(a) - f_2(b) is the polar (Hessian) bilinear form of f_2.

The ADE (du Val / simple) surface singularities fall into six 3-jet normal-form strata:
  - A_1:        x^2 + y^2 + z^2         (Hessian rank 3, corank 0)
  - A_2:        x^2 + y^2 + z^3         (Hessian rank 2, corank 1)
  - A_{n ≥ 3}:  x^2 + y^2 + O(4)        (Hessian rank 2, corank 1)
  - D_4:        x^2 + y^2 z + z^3       (Hessian rank 1, residual binary cubic has 3 simple roots)
  - D_{n ≥ 5}:  x^2 + y^2 z + O(4)      (Hessian rank 1, residual binary cubic has a double root)
  - E_{6,7,8}:  x^2 + y^3 + O(4)        (Hessian rank 1, residual binary cubic has a triple root)

We prove over every field K with (2 : K) ≠ 0:
  (1) Effective necessary criterion for ADE singularities:
      (1a) Multiplicity 2: f_2 cannot vanish identically (ruling out triple and higher points).
      (1b) Rank-1 residual cubic test: if f_2(v) = c · λ(v)^2 with c ≠ 0 and λ linear, then
           f_3 cannot be divisible by λ (equivalently, f_3|_{ker λ} ≠ 0).
  (2) Complete pairwise 3-jet separation of the ADE families:
      (2a) No rank-1 quadratic jet is 3-jet contact equivalent to A_1, A_2, or A_{n ≥ 3}.
      (2b) The three rank-1 strata D_4, D_{n ≥ 5}, and E_{6,7,8} are pairwise non-equivalent
           under 3-jet contact equivalence (in both directions).
  (3) Application to the concrete surface f(x, y, z) = x^2 + x^5 + y^5 + z^5 from MO 95020:
      (3a) The origin (0, 0, 0) is a singular point (f and its partial derivatives vanish at 0).
      (3b) Its homogeneous expansion f(t v) = t^2 x^2 + t^5 (x^5 + y^5 + z^5) has 3-jet (x^2, 0).
      (3c) Its 3-jet (x^2, 0) is NOT 3-jet contact equivalent to any ADE normal form, proving
           that x^2 + x^5 + y^5 + z^5 does NOT have an ADE singularity at the origin.
  (4) Sharpness via nonlinear square-completion:
      (x^2, 2 x y^2 + y^2 z + z^3) is 3-jet contact equivalent to D_4, and
      (x^2, 2 x y^2 + y^3) is 3-jet contact equivalent to E_{6,7,8}, via Q(x, y, z) = (-y^2, 0, 0).
-/

namespace OMA.S_mo_95020

theorem main :
    ∀ (K : Type) [Field K], (2 : K) ≠ 0 →
      let V := K × K × K
      let addV : V → V → V := fun v w => (v.1 + w.1, v.2.1 + w.2.1, v.2.2 + w.2.2)
      let smulV : K → V → V := fun t v => (t * v.1, t * v.2.1, t * v.2.2)
      let IsLin : (V → K) → Prop := fun l =>
        (∀ v w, l (addV v w) = l v + l w) ∧ (∀ t v, l (smulV t v) = t * l v)
      let IsLinMap : (V → V) → Prop := fun L =>
        (∀ v w, L (addV v w) = addV (L v) (L w)) ∧ (∀ t v, L (smulV t v) = smulV t (L v))
      let IsQuadMap : (V → V) → Prop := fun Q =>
        ∀ t v, Q (smulV t v) = smulV (t * t) (Q v)
      let ContactEquiv3 : (V → K) → (V → K) → (V → K) → (V → K) → Prop :=
        fun f2 f3 g2 g3 =>
          ∃ (L Linv Q : V → V) (u0 : K) (u1 : V → K),
            IsLinMap L ∧ IsLinMap Linv ∧ (∀ v, L (Linv v) = v) ∧ (∀ v, Linv (L v) = v) ∧
            IsQuadMap Q ∧ u0 ≠ 0 ∧ IsLin u1 ∧
            (∀ v, f2 (L v) = u0 * g2 v) ∧
            (∀ v, (f2 (addV (L v) (Q v)) - f2 (L v) - f2 (Q v)) + f3 (L v) =
              u0 * g3 v + u1 v * g2 v)
      let jA1 : (V → K) × (V → K) :=
        (fun v => v.1 * v.1 + v.2.1 * v.2.1 + v.2.2 * v.2.2, fun _ => 0)
      let jA2 : (V → K) × (V → K) :=
        (fun v => v.1 * v.1 + v.2.1 * v.2.1, fun v => v.2.2 * v.2.2 * v.2.2)
      let jAge3 : (V → K) × (V → K) :=
        (fun v => v.1 * v.1 + v.2.1 * v.2.1, fun _ => 0)
      let jD4 : (V → K) × (V → K) :=
        (fun v => v.1 * v.1, fun v => v.2.1 * v.2.1 * v.2.2 + v.2.2 * v.2.2 * v.2.2)
      let jDge5 : (V → K) × (V → K) :=
        (fun v => v.1 * v.1, fun v => v.2.1 * v.2.1 * v.2.2)
      let jE : (V → K) × (V → K) :=
        (fun v => v.1 * v.1, fun v => v.2.1 * v.2.1 * v.2.1)
      let IsADE3Jet : (V → K) → (V → K) → Prop := fun f2 f3 =>
        ContactEquiv3 f2 f3 jA1.1 jA1.2 ∨
        ContactEquiv3 f2 f3 jA2.1 jA2.2 ∨
        ContactEquiv3 f2 f3 jAge3.1 jAge3.2 ∨
        ContactEquiv3 f2 f3 jD4.1 jD4.2 ∨
        ContactEquiv3 f2 f3 jDge5.1 jDge5.2 ∨
        ContactEquiv3 f2 f3 jE.1 jE.2
      -- (1) Effective necessary criterion for ADE singularities
      (∀ (f2 f3 : V → K), IsADE3Jet f2 f3 →
        (¬ ∀ v, f2 v = 0) ∧
        (∀ (c : K) (lam : V → K), c ≠ 0 → IsLin lam →
          (∀ v, f2 v = c * (lam v * lam v)) →
          ¬ ∃ h2 : V → K, ∀ v, f3 v = lam v * h2 v)) ∧
      -- (2) Complete pairwise 3-jet separation of ADE strata
      ((∀ (c : K) (lam f3 : V → K), c ≠ 0 → IsLin lam →
          let f2 : V → K := fun v => c * (lam v * lam v)
          ¬ ContactEquiv3 f2 f3 jA1.1 jA1.2 ∧
          ¬ ContactEquiv3 f2 f3 jA2.1 jA2.2 ∧
          ¬ ContactEquiv3 f2 f3 jAge3.1 jAge3.2) ∧
        ¬ ContactEquiv3 jD4.1 jD4.2 jDge5.1 jDge5.2 ∧
        ¬ ContactEquiv3 jDge5.1 jDge5.2 jD4.1 jD4.2 ∧
        ¬ ContactEquiv3 jD4.1 jD4.2 jE.1 jE.2 ∧
        ¬ ContactEquiv3 jE.1 jE.2 jD4.1 jD4.2 ∧
        ¬ ContactEquiv3 jDge5.1 jDge5.2 jE.1 jE.2 ∧
        ¬ ContactEquiv3 jE.1 jE.2 jDge5.1 jDge5.2) ∧
      -- (3) Concrete surface x^2 + x^5 + y^5 + z^5 from MO 95020
      (let fEx : V → K := fun v =>
          v.1 ^ 2 + v.1 ^ 5 + v.2.1 ^ 5 + v.2.2 ^ 5
        let dfx : V → K := fun v => 2 * v.1 + 5 * v.1 ^ 4
        let dfy : V → K := fun v => 5 * v.2.1 ^ 4
        let dfz : V → K := fun v => 5 * v.2.2 ^ 4
        (fEx (0, 0, 0) = 0 ∧ dfx (0, 0, 0) = 0 ∧ dfy (0, 0, 0) = 0 ∧ dfz (0, 0, 0) = 0) ∧
        (∀ (t : K) (v : V),
          fEx (smulV t v) = t ^ 2 * (v.1 * v.1) + t ^ 5 * (v.1 ^ 5 + v.2.1 ^ 5 + v.2.2 ^ 5)) ∧
        ¬ IsADE3Jet (fun v => v.1 * v.1) (fun _ => 0)) ∧
      -- (4) Positive nonlinear recognition via completing the square
      (ContactEquiv3 (fun v => v.1 * v.1)
          (fun v => 2 * v.1 * (v.2.1 * v.2.1) + v.2.1 * v.2.1 * v.2.2 + v.2.2 * v.2.2 * v.2.2)
          jD4.1 jD4.2 ∧
        ContactEquiv3 (fun v => v.1 * v.1)
          (fun v => 2 * v.1 * (v.2.1 * v.2.1) + v.2.1 * v.2.1 * v.2.1)
          jE.1 jE.2) := by
  sorry

end OMA.S_mo_95020
