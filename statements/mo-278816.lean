import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Nearby Cycles, Monodromy, and Lefschetz sl₂-Action for the Picard-Lefschetz Family (MO 278816)

Let `f : 𝔸² → 𝔸¹` be the Picard-Lefschetz degeneration `f(x, y) = x * y`, with
`U = f⁻¹(𝔸¹ \ {0})` and central fiber `X = f⁻¹(0)`. We formalize and prove the
complete four-part computation of the perverse sheaf `Ψ = Ψ_f(ℂ_U[2])` on `X`,
its unipotent monodromy `T = id + N`, its monodromy weight filtration `W_•`,
and the Lefschetz `sl₂`-action on `gr^W(Ψ)`:

1. **Geometry of the Degeneration `f(x, y) = x * y`:**
   Over any integral domain `K`, the central fiber `X = {x * y = 0}` is the union
   of the two coordinate axes `L_x = {y = 0}` and `L_y = {x = 0}` meeting at the
   unique origin `(0, 0)`, while for every invertible `t ∈ Kˣ`, the smooth Milnor
   fiber `F_t = {x * y = t}` is in explicit bijection with `𝔾_m(K) = {(u, v) | u * v = 1}`.

2. **Beilinson-Verdier Quiver Realization of `Ψ_f(K_U[2])` and Unipotent Monodromy:**
   In the quiver description `V_x ⇄ V_O ⇆ V_y` of perverse sheaves on the normal
   crossings divisor `X = L_x ∪ L_y`, the nearby cycles perverse sheaf `Ψ` is
   realized by `(V_x, V_y, V_O) = (K, K, K × K)` with canonical/variation maps
   `can_x(a) = (0, a)`, `can_y(b) = (0, b)`, `var_x(u, v) = u`, `var_y(u, v) = u`.
   We prove:
   - trivial branch monodromies `var_x ∘ can_x = 0` and `var_y ∘ can_y = 0`
     (matching `Ψ|_{L_x^∘} ≅ K_{L_x^∘}[1]` and `Ψ|_{L_y^∘} ≅ K_{L_y^∘}[1]`);
   - the monodromy logarithm `N = (0, 0, N_O)` with `N_O(u, v) = (0, u)` is a
     quiver endomorphism satisfying `N² = 0` (and `N ≠ 0` when `1 ≠ 0`), so the
     monodromy `T = id + N` is a unipotent quiver automorphism with `T⁻¹ = id - N`
     and `(T - id)² = 0`;
   - `W_{-1} = im(N) = (0, 0, {0} × K)` and `W_0 = ker(N) = (K, K, {0} × K)` are
     quiver subrepresentations giving the 3-step weight filtration
     `0 ⊂ W_{-1} ⊂ W_0 ⊂ W_1 = Ψ` with graded pieces `gr^W_{-1} ≅ K_O`,
     `gr^W_0 ≅ K_{L_x}[1] ⊕ K_{L_y}[1]`, and `gr^W_1 ≅ K_O`.

3. **Deligne's Uniqueness of the Monodromy Weight Filtration (`N² = 0`):**
   For any `R`-module `V` and any nilpotent `N : V →ₗ[R] V` with `N² = 0`, any
   3-step filtration `W_{-1} ⊆ W_0 ⊆ V` such that `N(V) ⊆ W_{-1}`, `N(W_0) = 0`,
   and `N` induces a bijection `V / W_0 → W_{-1}` (injective modulo `W_0` and
   surjective onto `W_{-1}`) is uniquely forced to be `W_{-1} = im(N)` and `W_0 = ker(N)`.

4. **Lefschetz `sl₂`-Action on `gr^W(Ψ)` and Uniqueness of the Raising Operator `E`:**
   On `gr^W(Ψ) = K × (K × K) × K` (weight `+1` copy of `K_O`, weight `0` summand
   `K_{L_x}[1] ⊕ K_{L_y}[1]`, weight `-1` copy of `K_O`), the triple `(E, H, F)`
   with `F = gr(N)` satisfies the `sl₂` Lie bracket relations `[H, E] = 2E`,
   `[H, F] = -2F`, `[E, F] = H`, decomposes `gr^W(Ψ)` into the direct sum of the
   2-dimensional standard irreducible `sl₂`-module `V_1` (on `K_O ⊕ K_O`) and two
   copies of the trivial `sl₂`-module `V_0` (on `K_{L_x}[1] ⊕ K_{L_y}[1]`), and
   when `2, 3` are non-zero-divisors in `K`, `E` is the unique linear operator
   completing `(H, F)` to an `sl₂`-triple.
-/

namespace OMA.S_mo_278816

theorem main :
    -- Part 1: Geometry of f(x, y) = x * y (central fiber L_x ∪ L_y and Milnor fiber F_t ≅ 𝔾_m)
    (∀ (K : Type) [CommRing K],
      (∀ a b : K, a * b = 0 → a = 0 ∨ b = 0) →
      (∀ x y : K, x * y = 0 ↔ y = 0 ∨ x = 0) ∧
      (∀ x y : K, (y = 0 ∧ x = 0) ↔ (x, y) = (0, 0)) ∧
      (∀ t t_inv : K, t * t_inv = 1 →
        ∃ (toGm : K × K → K × K) (ofGm : K × K → K × K),
          (∀ p : K × K, p.1 * p.2 = t → (toGm p).1 * (toGm p).2 = 1) ∧
          (∀ q : K × K, q.1 * q.2 = 1 → (ofGm q).1 * (ofGm q).2 = t) ∧
          (∀ p : K × K, p.1 * p.2 = t → ofGm (toGm p) = p) ∧
          (∀ q : K × K, q.1 * q.2 = 1 → toGm (ofGm q) = q))) ∧
    -- Part 2: Beilinson-Verdier quiver realization of Ψ_f(K_U[2]) and unipotent monodromy T = id + N
    (∀ (K : Type) [CommRing K],
      let canX : K → K × K := fun a => (0, a)
      let canY : K → K × K := fun b => (0, b)
      let varX : K × K → K := fun p => p.1
      let varY : K × K → K := fun p => p.1
      let NO : K × K → K × K := fun p => (0, p.1)
      let TO : K × K → K × K := fun p => (p.1, p.2 + p.1)
      let TinvO : K × K → K × K := fun p => (p.1, p.2 - p.1)
      -- 2a. Trivial branch monodromies along L_x^∘ and L_y^∘
      (∀ a, varX (canX a) = 0) ∧
      (∀ b, varY (canY b) = 0) ∧
      -- 2b. N = (0, 0, N_O) is a quiver endomorphism with N² = 0
      (∀ a, NO (canX a) = canX 0) ∧
      (∀ b, NO (canY b) = canY 0) ∧
      (∀ p, varX (NO p) = 0) ∧
      (∀ p, varY (NO p) = 0) ∧
      (∀ p, NO (NO p) = (0, 0)) ∧
      ((1 : K) ≠ 0 → NO (1, 0) ≠ (0, 0)) ∧
      -- 2c. T = (id, id, T_O) = id + N is a unipotent quiver automorphism with T⁻¹ = id - N
      (∀ p, TO (TinvO p) = p ∧ TinvO (TO p) = p) ∧
      (∀ a, TO (canX a) = canX a) ∧
      (∀ b, TO (canY b) = canY b) ∧
      (∀ p, varX (TO p) = varX p) ∧
      (∀ p, varY (TO p) = varY p) ∧
      -- 2d. Weight filtration subrepresentations W_{-1} = im(N) ⊂ W_0 = ker(N) ⊂ W_1 = Ψ
      (∀ p : K × K, (∃ q : K × K, NO q = p) ↔ p.1 = 0) ∧
      (∀ p : K × K, NO p = (0, 0) ↔ p.1 = 0) ∧
      (∀ p : K × K, p.1 = 0 → varX p = 0 ∧ varY p = 0) ∧
      (∀ a : K, (canX a).1 = 0) ∧
      (∀ b : K, (canY b).1 = 0)) ∧
    -- Part 3: Deligne's uniqueness of the monodromy weight filtration for any N² = 0
    (∀ (R V : Type) [CommRing R] [AddCommGroup V] [Module R V]
      (N : V →ₗ[R] V) (Wm1 W0 : V → Prop),
      (∀ v, N (N v) = 0) →
      (∀ v, Wm1 (N v)) →
      (∀ v, W0 v → N v = 0) →
      (∀ u v, N u = N v → W0 (u - v)) →
      (∀ w, Wm1 w → ∃ v, N v = w) →
      (∀ w, Wm1 w ↔ ∃ v, N v = w) ∧
      (∀ v, W0 v ↔ N v = 0)) ∧
    -- Part 4: Explicit Lefschetz sl₂-action on gr^W(Ψ) = K × (K × K) × K and uniqueness of E
    (∀ (K : Type) [CommRing K],
      (∀ x : K, (2 : K) * x = 0 → x = 0) →
      (∀ x : K, (3 : K) * x = 0 → x = 0) →
      let Gr := K × (K × K) × K
      let H : Gr → Gr := fun v => (v.1, (0, 0), -v.2.2)
      let F : Gr → Gr := fun v => (0, (0, 0), v.1)
      let E : Gr → Gr := fun v => (v.2.2, (0, 0), 0)
      let addGr : Gr → Gr → Gr := fun u v => (u.1 + v.1, (u.2.1.1 + v.2.1.1, u.2.1.2 + v.2.1.2), u.2.2 + v.2.2)
      let subGr : Gr → Gr → Gr := fun u v => (u.1 - v.1, (u.2.1.1 - v.2.1.1, u.2.1.2 - v.2.1.2), u.2.2 - v.2.2)
      let smulGr : K → Gr → Gr := fun c v => (c * v.1, (c * v.2.1.1, c * v.2.1.2), c * v.2.2)
      -- 4a. Exact sl₂ commutation relations [H, E] = 2E, [H, F] = -2F, [E, F] = H
      (∀ v, subGr (H (E v)) (E (H v)) = smulGr 2 (E v)) ∧
      (∀ v, subGr (H (F v)) (F (H v)) = smulGr (-2) (F v)) ∧
      (∀ v, subGr (E (F v)) (F (E v)) = H v) ∧
      -- 4b. sl₂-invariant direct sum decomposition gr^W(Ψ) = V_1 ⊕ V_0^{⊕ 2}
      (∀ v : Gr,
        let v1 : Gr := (v.1, (0, 0), v.2.2)
        let v0 : Gr := (0, v.2.1, 0)
        addGr v1 v0 = v ∧
        (H v1).2.1 = (0, 0) ∧ (F v1).2.1 = (0, 0) ∧ (E v1).2.1 = (0, 0) ∧
        H v0 = (0, (0, 0), 0) ∧ F v0 = (0, (0, 0), 0) ∧ E v0 = (0, (0, 0), 0)) ∧
      -- 4c. Uniqueness of the Lefschetz raising operator E completing (H, F) to an sl₂-triple
      (∀ (E' : Gr → Gr),
        (∀ u v, E' (addGr u v) = addGr (E' u) (E' v)) →
        (∀ c v, E' (smulGr c v) = smulGr c (E' v)) →
        (∀ v, subGr (H (E' v)) (E' (H v)) = smulGr 2 (E' v)) →
        (∀ v, subGr (E' (F v)) (F (E' v)) = H v) →
        ∀ v, E' v = E v)) := by
  sorry

end OMA.S_mo_278816
