import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Choose.Basic

namespace OMA.S_mo_484596

/-!
# Moduli Spaces of Higher-Rank Vector Bundles on Graphs

Formalization of MathOverflow 484596:
"Is there any analogue of moduli space of bundles for graphs ? (Generalization
of Sandpile/Jacobian group = rank 1 bundles)"

We formalize both the rank-1 baseline (the graph Laplacian and Sandpile /
Jacobian group) and its higher-rank generalizations to moduli of `H`-bundles,
rank-2 `GL₂(ℚ)`-bundles, and the Belmans-Galkin-Mukhopadhyay (arXiv:2206.11584)
rank-2 theta-graph polytope:

1. **Rank-1 Bundles — Graph Laplacian & Sandpile / Jacobian Group `Jac(G)`**:
   - The graph Laplacian `L` maps every function into degree-0 divisors
     (`∑_v (L f)(v) = 0`), is symmetric, and satisfies the exact Dirichlet
     energy identity `2 ∑_v f(v)(L f)(v) = ∑_{u,v} adj(u,v)(f(u) - f(v))^2 ≥ 0`;
   - On any connected graph, `ker(L)` consists strictly of constant functions;
   - Complete graph `K_n` (`n ≥ 2`): every degree-0 divisor `D` satisfies
     `n · D ∈ im(L)` (exponent divides `n`);
   - Cycle graph `C_n` (`n ≥ 3`): exact isomorphism `Jac(C_n) ≅ ℤ / nℤ` via
     the canonical invariant `D ↦ (∑_i i · D(i)) mod n` (vanishes on `im(L)`,
     its kernel on `Div^0(C_n)` is precisely `im(L)`, and it hits every residue
     class `0 ≤ r < n`).
2. **Higher-Rank Bundles — Moduli `Bun_H(G) = Z^1(G, H) / H^V` & Spanning-Tree
   Trivialization**:
   - For any group `(H, 1, ·, ·⁻¹)`, gauge transformations form a group action
     preserving edge-inversion symmetry `A(v, u) = A(u, v)⁻¹`;
   - Given any rooted spanning tree `(parent, depth)` on `0..n-1` rooted at `r`,
     every `H`-bundle admits a unique normalized gauge (`g(r) = 1`) trivializing
     it on every tree edge;
   - Two tree-trivialized bundles are gauge-equivalent if and only if they are
     simultaneously conjugate by a single `h ∈ H` (identifying
     `Bun_H(G) ≅ H^{E \ T} / Conj(H)`); when `H` is abelian, they are
     gauge-equivalent if and only if they are equal.
3. **Rank-2 Vector Bundles (`GL₂(ℚ)`-Bundles), Determinant Map & Wilson-Loop
   Trace Invariants**:
   - The determinant induces a gauge-equivariant map
     `det : Bun_{GL₂(ℚ)}(G) → Bun_{ℚ×}(G)`;
   - Holonomy along any closed walk transforms by conjugation under gauge
     transformations, so its trace `tr(Hol_γ(A))` is a gauge-invariant
     observable.
4. **Belmans-Galkin-Mukhopadhyay (arXiv:2206.11584) Rank-2 Theta-Graph Polytope
   & Exact Genus-2 Verlinde Count**:
   - On the genus-2 trivalent theta graph `Θ`, level-`k` admissible rank-2 edge
     weights `(a, b, c)` (triangle inequalities, `a + b + c ≤ 2k`, and
     `a + b + c` even) are in exact bijection with the 3-simplex lattice points
     `{(x, y, z) | x + y + z ≤ k}`, and their exact count is `C(k + 3, 3)`
     (matching `dim H^0(M_{g=2}(2, O), L^k) = dim H^0(P^3, O(k))`).
-/

theorem main :
    let sumZ : ℕ → (ℕ → ℤ) → ℤ := fun n f =>
      Nat.rec 0 (fun k acc => acc + f k) n
    let sumN : ℕ → (ℕ → ℕ) → ℕ := fun n f =>
      Nat.rec 0 (fun k acc => acc + f k) n
    let lap : ℕ → (ℕ → ℕ → ℕ) → (ℕ → ℤ) → (ℕ → ℤ) := fun n adj f v =>
      sumZ n (fun u => (adj v u : ℤ) * (f v - f u))
    let adjWalk : ℕ → (ℕ → ℕ → ℕ) → ℕ → List ℕ → ℕ → Prop :=
      fun n adj u w v =>
        List.rec (fun a => a < n ∧ a = v)
          (fun x _ ih a => a < n ∧ 0 < adj a x ∧ ih x) w u
    let adjKn : ℕ → ℕ → ℕ := fun u v => if u = v then 0 else 1
    let adjCn : ℕ → ℕ → ℕ → ℕ := fun n u v =>
      if (u + 1) % n = v ∨ (v + 1) % n = u then 1 else 0
    let mat2Mul : (ℚ × ℚ × ℚ × ℚ) → (ℚ × ℚ × ℚ × ℚ) → (ℚ × ℚ × ℚ × ℚ) :=
      fun A B =>
        (A.1 * B.1 + A.2.1 * B.2.2.1,
         A.1 * B.2.1 + A.2.1 * B.2.2.2,
         A.2.2.1 * B.1 + A.2.2.2 * B.2.2.1,
         A.2.2.1 * B.2.1 + A.2.2.2 * B.2.2.2)
    let mat2One : ℚ × ℚ × ℚ × ℚ := (1, 0, 0, 1)
    let mat2Det : (ℚ × ℚ × ℚ × ℚ) → ℚ := fun A =>
      A.1 * A.2.2.2 - A.2.1 * A.2.2.1
    let mat2Tr : (ℚ × ℚ × ℚ × ℚ) → ℚ := fun A => A.1 + A.2.2.2
    let hol2 : (ℕ → ℕ → ℚ × ℚ × ℚ × ℚ) → ℕ → List ℕ → (ℚ × ℚ × ℚ × ℚ) :=
      fun A u w =>
        List.rec (fun _ => mat2One)
          (fun v _ ih cur => mat2Mul (A cur v) (ih v)) w u
    let admissibleTheta : ℕ → ℕ → ℕ → ℕ → Prop := fun k a b c =>
      a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b ∧ a + b + c ≤ 2 * k ∧ (a + b + c) % 2 = 0
    -- Part 1: Rank-1 bundles — Graph Laplacian and Sandpile / Jacobian group
    ((∀ (n : ℕ) (adj : ℕ → ℕ → ℕ),
        (∀ u v, u < n → v < n → adj u v = adj v u) →
        (∀ f : ℕ → ℤ, sumZ n (lap n adj f) = 0) ∧
        (∀ f g : ℕ → ℤ,
          sumZ n (fun v => f v * lap n adj g v) =
            sumZ n (fun v => g v * lap n adj f v)) ∧
        (∀ f : ℕ → ℤ,
          2 * sumZ n (fun v => f v * lap n adj f v) =
            sumZ n (fun u => sumZ n (fun v =>
              (adj u v : ℤ) * (f u - f v) * (f u - f v))) ∧
          0 ≤ sumZ n (fun v => f v * lap n adj f v)) ∧
        ((∀ u v, u < n → v < n → ∃ w : List ℕ, adjWalk n adj u w v) →
          ∀ f : ℕ → ℤ, (∀ v, v < n → lap n adj f v = 0) →
            ∀ u v, u < n → v < n → f u = f v)) ∧
     (∀ n : ℕ, 2 ≤ n → ∀ D : ℕ → ℤ, sumZ n D = 0 →
        ∃ f : ℕ → ℤ, ∀ v, v < n → lap n adjKn f v = (n : ℤ) * D v) ∧
     (∀ n : ℕ, 3 ≤ n →
        (∀ f : ℕ → ℤ, sumZ n (fun i => (i : ℤ) * lap n (adjCn n) f i) % (n : ℤ) = 0) ∧
        (∀ D : ℕ → ℤ, sumZ n D = 0 →
          sumZ n (fun i => (i : ℤ) * D i) % (n : ℤ) = 0 →
          ∃ f : ℕ → ℤ, ∀ v, v < n → lap n (adjCn n) f v = D v) ∧
        (∀ r : ℕ, r < n →
          ∃ D : ℕ → ℤ, sumZ n D = 0 ∧
            sumZ n (fun i => (i : ℤ) * D i) % (n : ℤ) = (r : ℤ)))) ∧
    -- Part 2: Higher-rank H-bundles and spanning-tree trivialization of Bun_H(G)
    (∀ (H : Type) (one : H) (mul : H → H → H) (inv : H → H),
      (∀ x y z, mul (mul x y) z = mul x (mul y z)) →
      (∀ x, mul one x = x) →
      (∀ x, mul x one = x) →
      (∀ x, mul (inv x) x = one) →
      (∀ x, mul x (inv x) = one) →
      let gaugeAct : (ℕ → H) → (ℕ → ℕ → H) → (ℕ → ℕ → H) :=
        fun g A u v => mul (g u) (mul (A u v) (inv (g v)))
      (∀ (A : ℕ → ℕ → H) (u v : ℕ), gaugeAct (fun _ => one) A u v = A u v) ∧
      (∀ (g1 g2 : ℕ → H) (A : ℕ → ℕ → H) (u v : ℕ),
        gaugeAct (fun w => mul (g1 w) (g2 w)) A u v =
          gaugeAct g1 (gaugeAct g2 A) u v) ∧
      (∀ (n : ℕ) (g : ℕ → H) (A : ℕ → ℕ → H),
        (∀ u v, u < n → v < n → A v u = inv (A u v)) →
        (∀ u v, u < n → v < n → gaugeAct g A v u = inv (gaugeAct g A u v))) ∧
      (∀ (n r : ℕ) (parent depth : ℕ → ℕ),
        (∀ v, v < n → v ≠ r → parent v < n ∧ depth (parent v) < depth v) →
        (∀ A : ℕ → ℕ → H,
          ∃ g : ℕ → H, g r = one ∧
            (∀ v, v < n → v ≠ r → gaugeAct g A v (parent v) = one) ∧
            (∀ g' : ℕ → H, g' r = one →
              (∀ v, v < n → v ≠ r → gaugeAct g' A v (parent v) = one) →
              ∀ v, v < n → g' v = g v)) ∧
        (∀ A1 A2 : ℕ → ℕ → H,
          (∀ v, v < n → v ≠ r → A1 v (parent v) = one) →
          (∀ v, v < n → v ≠ r → A2 v (parent v) = one) →
          ((∃ g : ℕ → H, ∀ u v, u < n → v < n → gaugeAct g A1 u v = A2 u v) ↔
           (∃ h : H, ∀ u v, u < n → v < n → A2 u v = mul h (mul (A1 u v) (inv h))))) ∧
        ((∀ x y, mul x y = mul y x) →
          ∀ A1 A2 : ℕ → ℕ → H,
            (∀ v, v < n → v ≠ r → A1 v (parent v) = one) →
            (∀ v, v < n → v ≠ r → A2 v (parent v) = one) →
            ((∃ g : ℕ → H, ∀ u v, u < n → v < n → gaugeAct g A1 u v = A2 u v) ↔
             (∀ u v, u < n → v < n → A1 u v = A2 u v))))) ∧
    -- Part 3: Rank-2 GL₂(ℚ)-bundles — determinant map and Wilson-loop trace invariants
    (∀ (n : ℕ) (A : ℕ → ℕ → ℚ × ℚ × ℚ × ℚ) (g ginv : ℕ → ℚ × ℚ × ℚ × ℚ),
      (∀ u v, u < n → v < n → mat2Mul (A u v) (A v u) = mat2One) →
      (∀ v, v < n → mat2Mul (g v) (ginv v) = mat2One ∧
                    mat2Mul (ginv v) (g v) = mat2One) →
      let A' : ℕ → ℕ → ℚ × ℚ × ℚ × ℚ :=
        fun u v => mat2Mul (g u) (mat2Mul (A u v) (ginv v))
      (∀ u v, u < n → v < n →
        mat2Mul (A' u v) (A' v u) = mat2One ∧
        mat2Det (A' u v) = mat2Det (g u) * mat2Det (A u v) * mat2Det (ginv v) ∧
        mat2Det (g v) * mat2Det (ginv v) = 1) ∧
      (∀ (u0 : ℕ) (mid : List ℕ),
        u0 < n → (∀ v, v ∈ mid → v < n) →
        hol2 A' u0 (mid ++ [u0]) =
          mat2Mul (g u0) (mat2Mul (hol2 A u0 (mid ++ [u0])) (ginv u0)) ∧
        mat2Tr (hol2 A' u0 (mid ++ [u0])) = mat2Tr (hol2 A u0 (mid ++ [u0])))) ∧
    -- Part 4: Belmans-Galkin-Mukhopadhyay rank-2 theta-graph polytope & Verlinde count
    ((∀ k a b c : ℕ,
        admissibleTheta k a b c ↔
          ∃ x y z : ℕ, x + y + z ≤ k ∧ a = y + z ∧ b = x + z ∧ c = x + y) ∧
     (∀ k : ℕ,
        sumN (k + 1) (fun a =>
          sumN (k + 1) (fun b =>
            sumN (k + 1) (fun c =>
              if admissibleTheta k a b c then 1 else 0))) =
          Nat.choose (k + 3) 3)) := by
  sorry

end OMA.S_mo_484596
