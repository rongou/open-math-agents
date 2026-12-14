import Mathlib.Tactic.Ring

/-!
# Kähler Quotients for Generic $\xi \in \mathfrak{g}^*$ (mo-450038)

We formalize the symplectic shifting trick and the Kirillov–Kostant–Souriau (KKS)
polarization theory governing Kähler quotients at a non-invariant level $\xi \in \mathfrak{g}^*$:

1. **Shifting Trick Quotient Bijection**: For any group $G$ acting on a space $M$ and on a
   dual space $V$ with a $G$-equivariant moment map $\mu : M \to V$, projecting any point
   $(m, \eta) \in \tilde{\mu}^{-1}(0)$ (where $\eta = g \cdot \xi \in \mathcal{O}_\xi$ and
   $\mu(m) = \eta$) via $m' = g^{-1} \cdot m$ lands in $\mu^{-1}(\xi)$, and two points
   $(m_1, \eta_1), (m_2, \eta_2) \in \tilde{\mu}^{-1}(0)$ lie in the same diagonal $G$-orbit
   iff their projections $g_1^{-1} \cdot m_1, g_2^{-1} \cdot m_2 \in \mu^{-1}(\xi)$ lie in
   the same $G_\xi$-orbit.
2. **KKS 2-Form, Symplectic Derivations, and Isotropic Extensions**: For any Lie algebra
   $\mathfrak{g}$ over $\mathbb{Q}$ and linear functional $\xi : \mathfrak{g} \to \mathbb{Q}$,
   the KKS form $\omega_\xi(x, y) = \xi([x, y])$ is alternating, skew-symmetric, and satisfies
   the Chevalley–Eilenberg 2-cocycle identity; its radical $\mathfrak{g}_\xi$ is a Lie
   subalgebra; every $x \in \mathfrak{g}_\xi$ acts as an infinitesimal symplectic derivation
   of $\omega_\xi$; and adding $\mathfrak{g}_\xi$ to any $\omega_\xi$-isotropic subset preserves
   isotropy.
3. **Compact Real Obstruction vs. Borel Polarization**:
   - In the compact real Lie algebra $\mathfrak{so}(3) = (\mathbb{Q}^3, \times)$ with
     generic $\xi(v) = v_2$, the stabilizer is $\mathfrak{g}_\xi = \operatorname{span}(e_3)$,
     and no Lie subalgebra $B \subseteq \mathfrak{so}(3)$ containing $e_3$ with
     $[B, B] \subseteq \ker \xi$ can strictly exceed $\mathfrak{g}_\xi$.
   - In the split/complexified Lie algebra $\mathfrak{sl}_2(\mathbb{Q})$ (traceless $2 \times 2$
     matrices with matrix commutator) with $\xi(X) = \operatorname{tr}(H X) = 2 a$,
     the Borel subalgebra $\mathfrak{b} = \operatorname{span}(H, E)$ is a Lie subalgebra
     satisfying $[\mathfrak{b}, \mathfrak{b}] \subseteq \ker \xi$ that strictly contains
     $\mathfrak{g}_\xi = \operatorname{span}(H)$.
-/

namespace OMA.S_mo_450038

/-- Kirillov–Kostant–Souriau skew-symmetric bilinear form $\omega_\xi(x, y) = \xi([x, y])$. -/
def kksForm {g : Type} (bracket : g → g → g) (xi : g → ℚ) (x y : g) : ℚ :=
  xi (bracket x y)

/-- Lie bracket on $\mathfrak{so}(3) = \mathbb{Q}^3$ given by the 3D cross product. -/
def so3Bracket (u v : Fin 3 → ℚ) : Fin 3 → ℚ
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | 2 => u 0 * v 1 - u 1 * v 0

/-- Generic nonzero functional $\xi = e_3^*$ on $\mathfrak{so}(3)$. -/
def so3Xi (v : Fin 3 → ℚ) : ℚ := v 2

/-- Third standard basis vector $e_3 \in \mathfrak{so}(3)$. -/
def so3E3 : Fin 3 → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 1

/-- Standard $2 \times 2$ matrix multiplication over $\mathbb{Q}$. -/
def mat2Mul (A B : Fin 2 → Fin 2 → ℚ) : Fin 2 → Fin 2 → ℚ :=
  fun i j => A i 0 * B 0 j + A i 1 * B 1 j

/-- Traceless $2 \times 2$ matrix $\begin{pmatrix} a & b \\ c & -a \end{pmatrix}$. -/
def sl2Mat (X : ℚ × ℚ × ℚ) : Fin 2 → Fin 2 → ℚ
  | 0, 0 => X.1
  | 0, 1 => X.2.1
  | 1, 0 => X.2.2
  | 1, 1 => -X.1

/-- Lie bracket on $\mathfrak{sl}_2(\mathbb{Q})$ in $(a, b, c)$ coordinates. -/
def sl2Bracket (X Y : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (X.2.1 * Y.2.2 - X.2.2 * Y.2.1,
   2 * (X.1 * Y.2.1 - X.2.1 * Y.1),
   2 * (X.2.2 * Y.1 - X.1 * Y.2.2))

/-- Generic functional $\xi(X) = \operatorname{tr}(H X) = 2 a$ on $\mathfrak{sl}_2(\mathbb{Q})$. -/
def sl2Xi (X : ℚ × ℚ × ℚ) : ℚ := 2 * X.1

/-- Upper-triangular Borel subalgebra $\mathfrak{b} = \{ (a, b, c) \mid c = 0 \}$. -/
def inBorel (X : ℚ × ℚ × ℚ) : Prop := X.2.2 = 0

theorem main :
    -- Part 1: Shifting trick quotient bijection M //_ξ G ≅ (M × O_ξ^-) //_0 G
    (∀ (G M V : Type)
       (mul : G → G → G) (one : G) (inv : G → G)
       (actM : G → M → M) (actV : G → V → V)
       (mu : M → V) (xi : V),
      (∀ a b c, mul (mul a b) c = mul a (mul b c)) →
      (∀ a, mul one a = a) →
      (∀ a, mul (inv a) a = one) →
      (∀ a, mul a (inv a) = one) →
      (∀ m, actM one m = m) →
      (∀ a b m, actM (mul a b) m = actM a (actM b m)) →
      (∀ v, actV one v = v) →
      (∀ a b v, actV (mul a b) v = actV a (actV b v)) →
      (∀ g m, mu (actM g m) = actV g (mu m)) →
      -- (1a) Every (m, η) in the shifted zero-level set projects into μ⁻¹(ξ) and is diagonally G-equivalent to (m', ξ)
      (∀ m : M, ∀ eta : V, ∀ g : G,
        actV g xi = eta → mu m = eta →
        mu (actM (inv g) m) = xi ∧
        actM g (actM (inv g) m) = m ∧
        actV g xi = eta) ∧
      -- (1b) Diagonal G-equivalence on (M × O_ξ) ∩ {μ(m) = η} iff G_ξ-equivalence of projections in μ⁻¹(ξ)
      (∀ m1 m2 : M, ∀ eta1 eta2 : V, ∀ g1 g2 : G,
        actV g1 xi = eta1 → mu m1 = eta1 →
        actV g2 xi = eta2 → mu m2 = eta2 →
        ((∃ g : G, actM g m1 = m2 ∧ actV g eta1 = eta2) ↔
         (∃ h : G, actV h xi = xi ∧
           actM h (actM (inv g1) m1) = actM (inv g2) m2)))) ∧
    -- Part 2: General KKS 2-form, coadjoint stabilizer subalgebra, symplectic derivations, and isotropic extensions
    (∀ (g : Type) (add : g → g → g) (smul : ℚ → g → g) (bracket : g → g → g) (xi : g → ℚ),
      (∀ x y, xi (add x y) = xi x + xi y) →
      (∀ c x, xi (smul c x) = c * xi x) →
      (∀ x y z, bracket (add x y) z = add (bracket x z) (bracket y z)) →
      (∀ x y z, bracket x (add y z) = add (bracket x y) (bracket x z)) →
      (∀ c x y, bracket (smul c x) y = smul c (bracket x y)) →
      (∀ c x y, bracket x (smul c y) = smul c (bracket x y)) →
      (∀ x y, add (bracket x y) (bracket y x) = smul 0 x) →
      (∀ x, bracket x x = smul 0 x) →
      (∀ x y z, add (add (bracket (bracket x y) z) (bracket (bracket y z) x))
                    (bracket (bracket z x) y) = smul 0 x) →
      (∀ x, kksForm bracket xi x x = 0) ∧
      (∀ x y, kksForm bracket xi x y = -kksForm bracket xi y x) ∧
      (∀ x y z,
        kksForm bracket xi (bracket x y) z +
        kksForm bracket xi (bracket y z) x +
        kksForm bracket xi (bracket z x) y = 0) ∧
      -- Radical g_ξ is a Lie subalgebra
      (∀ x y, (∀ w, kksForm bracket xi x w = 0) → (∀ w, kksForm bracket xi y w = 0) →
        (∀ w, kksForm bracket xi (add x y) w = 0) ∧
        (∀ c w, kksForm bracket xi (smul c x) w = 0) ∧
        (∀ w, kksForm bracket xi (bracket x y) w = 0)) ∧
      -- Every x ∈ g_ξ acts as an infinitesimal symplectic derivation of ω_ξ
      (∀ x y z, (∀ w, kksForm bracket xi x w = 0) →
        kksForm bracket xi (bracket x y) z + kksForm bracket xi y (bracket x z) = 0) ∧
      -- Extending any ω_ξ-isotropic subset by g_ξ preserves ω_ξ-isotropy
      (∀ B : g → Prop,
        (∀ b1 b2, B b1 → B b2 → kksForm bracket xi b1 b2 = 0) →
        ∀ b1 b2 r1 r2, B b1 → B b2 →
          (∀ w, kksForm bracket xi r1 w = 0) →
          (∀ w, kksForm bracket xi r2 w = 0) →
          kksForm bracket xi (add b1 r1) (add b2 r2) = 0)) ∧
    -- Part 3: Compact real obstruction in so(3) vs. Borel polarization in sl_2(ℚ)
    ((∀ u : Fin 3 → ℚ, so3Bracket u u = fun _ => 0) ∧
     (∀ u v w : Fin 3 → ℚ, ∀ i : Fin 3,
       so3Bracket (so3Bracket u v) w i +
       so3Bracket (so3Bracket v w) u i +
       so3Bracket (so3Bracket w u) v i = 0) ∧
     (∀ u : Fin 3 → ℚ,
       (∀ v : Fin 3 → ℚ, kksForm so3Bracket so3Xi u v = 0) ↔ (u 0 = 0 ∧ u 1 = 0)) ∧
     -- No real isotropic Lie subalgebra of so(3) strictly contains g_ξ = span(e_3)
     (∀ B : (Fin 3 → ℚ) → Prop,
       B so3E3 →
       (∀ u v, B u → B v → B (so3Bracket u v)) →
       (∀ u v, B u → B v → so3Xi (so3Bracket u v) = 0) →
       ∀ u, B u → u 0 = 0 ∧ u 1 = 0) ∧
     -- Genuine 2x2 matrix commutator realization of sl_2(ℚ)
     (∀ X Y : ℚ × ℚ × ℚ, ∀ i j : Fin 2,
       mat2Mul (sl2Mat X) (sl2Mat Y) i j - mat2Mul (sl2Mat Y) (sl2Mat X) i j =
       sl2Mat (sl2Bracket X Y) i j) ∧
     (∀ X : ℚ × ℚ × ℚ, sl2Bracket X X = (0, 0, 0)) ∧
     (∀ X Y Z : ℚ × ℚ × ℚ,
       let t1 := sl2Bracket (sl2Bracket X Y) Z
       let t2 := sl2Bracket (sl2Bracket Y Z) X
       let t3 := sl2Bracket (sl2Bracket Z X) Y
       (t1.1 + t2.1 + t3.1, t1.2.1 + t2.2.1 + t3.2.1, t1.2.2 + t2.2.2 + t3.2.2) = (0, 0, 0)) ∧
     (∀ X : ℚ × ℚ × ℚ,
       (∀ Y : ℚ × ℚ × ℚ, kksForm sl2Bracket sl2Xi X Y = 0) ↔ (X.2.1 = 0 ∧ X.2.2 = 0)) ∧
     -- Borel subalgebra strictly contains g_ξ and is ω_ξ-isotropic
     (∀ X Y : ℚ × ℚ × ℚ, inBorel X → inBorel Y →
       inBorel (sl2Bracket X Y) ∧ sl2Xi (sl2Bracket X Y) = 0) ∧
     (∀ X : ℚ × ℚ × ℚ, (∀ Y : ℚ × ℚ × ℚ, kksForm sl2Bracket sl2Xi X Y = 0) → inBorel X) ∧
     (∃ E : ℚ × ℚ × ℚ, inBorel E ∧ ¬(∀ Y : ℚ × ℚ × ℚ, kksForm sl2Bracket sl2Xi E Y = 0))) := by
  sorry

end OMA.S_mo_450038
