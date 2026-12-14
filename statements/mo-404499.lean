import Mathlib.Init

/-!
# Configuration Space of 4 Points, Braid Central Quotients, and Coxeter Finiteness (MO 404499)

For the unordered configuration space $UC_n(\mathbb{C}) \simeq S^{2n-3} \setminus X$ with
fundamental group the braid group $B_n$, quotienting by the circle action (full twist
generating the center $Z(B_n) = \langle \Delta_n^2 \rangle$) yields the orbifold fundamental
group $B_n / Z(B_n)$:
- For $n = 3$, $B_3 / Z(B_3) \cong \langle a, b \mid a^2 = b^3 = 1 \rangle$, and adding
  $\sigma_1^p = 1$ yields the $(2, 3, p)$ triangle orbifold group, which is finite iff $p < 6$.
- For $n = 4$, $B_4 / Z(B_4) \cong \langle a, b \mid a^4 = b^3 = 1,\ a^2 (bab) = (bab) a^2 \rangle$,
  and Coxeter's theorem classifies finite factor groups $B_n / \langle Z(B_n), \sigma_1^p \rangle$
  by the spherical inequality $\frac{1}{n} + \frac{1}{p} > \frac{1}{2}$ (yielding $p \in \{2, 3\}$
  for $n = 4$).

This formalization establishes four core theorems:

1. **Coxeter spherical inequality & $(n, p)$ classification**: For all $n \ge 3, p \ge 2$,
   $2(n + p) > n \cdot p \iff (n - 2)(p - 2) < 4$, which holds for $n = 3$ iff $p \in \{2,3,4,5\}$,
   for $n = 4$ or $n = 5$ iff $p \in \{2, 3\}$, and for $n \ge 6$ iff $p = 2$.
2. **$B_3$ full-twist centrality & universal presentation of $B_3 / Z(B_3)$**:
   In any group `G`, any $B_3$-representation $(\sigma_1, \sigma_2)$ has central full twist
   $\Delta_3^2 = (\sigma_1 \sigma_2 \sigma_1)^2 = (\sigma_1 \sigma_2)^3$, and central-quotient
   $B_3$-representations ($\Delta_3^2 = 1$) are in canonical bijection with pairs $(a, b)$
   satisfying $a^2 = 1, b^3 = 1$.
3. **$B_4$ full-twist centrality & universal presentation of $B_4 / Z(B_4)$**:
   In any group `G`, any $B_4$-representation $(\sigma_1, \sigma_2, \sigma_3)$ has half-twist
   $\Delta_4 = \sigma_1 \sigma_2 \sigma_3 \sigma_1 \sigma_2 \sigma_1$ satisfying
   $\Delta_4 \sigma_1 = \sigma_3 \Delta_4$, $\Delta_4 \sigma_2 = \sigma_2 \Delta_4$,
   $\Delta_4 \sigma_3 = \sigma_1 \Delta_4$, central full twist
   $\Delta_4^2 = a^4 = b^3$ (with $a = \sigma_1 \sigma_2 \sigma_3$, $b = a \sigma_1$), and
   $a^2 (bab) = (bab) a^2$. Moreover, central-quotient $B_4$-representations ($\Delta_4^2 = 1$)
   are in canonical bijection with orbifold presentation pairs $(a, b)$ satisfying
   $a^4 = 1$, $b^3 = 1$, and $a^2 (bab) = (bab) a^2$.
4. **Explicit finite quotient witness ($p = 2$, $S_4$)**: The symmetric group on `Fin 4`
   realizes a nontrivial central-quotient $B_4$-representation with $\sigma_1^2 = 1$
   (hence nontrivial $a, b, a^2$ satisfying the $4$-orbifold presentation).
-/

namespace OMA.S_mo_404499

/-- An abstract group with multiplication, identity, and inversion. -/
structure GroupData where
  Carrier : Type
  mul : Carrier → Carrier → Carrier
  one : Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ x y z : Carrier, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x : Carrier, mul one x = x
  mul_one : ∀ x : Carrier, mul x one = x
  mul_left_inv : ∀ x : Carrier, mul (inv x) x = one

/-- Natural-number power in `GroupData`. -/
def gPow (G : GroupData) (x : G.Carrier) : Nat → G.Carrier
  | 0 => G.one
  | k + 1 => G.mul (gPow G x k) x

/-- A `B_3` Artin braid representation in `G`: two generators satisfying `s₁ s₂ s₁ = s₂ s₁ s₂`. -/
structure B3Rep (G : GroupData) where
  s1 : G.Carrier
  s2 : G.Carrier
  braid12 : G.mul (G.mul s1 s2) s1 = G.mul (G.mul s2 s1) s2

/-- The full twist `Δ₃² = (s₁ s₂)³` of a `B_3`-representation. -/
def b3FullTwist {G : GroupData} (r : B3Rep G) : G.Carrier :=
  gPow G (G.mul r.s1 r.s2) 3

/-- A central-quotient `B_3 / Z(B_3)` representation (`Δ₃² = 1`). -/
structure B3CentralRep (G : GroupData) extends B3Rep G where
  twist_one : gPow G (G.mul s1 s2) 3 = G.one

/-- A `(2, 3, ∞)` orbifold presentation pair `⟨a, b | a² = b³ = 1⟩` in `G`. -/
structure Orb3Rep (G : GroupData) where
  a : G.Carrier
  b : G.Carrier
  ha2 : gPow G a 2 = G.one
  hb3 : gPow G b 3 = G.one

/-- A `B_4` Artin braid representation in `G`. -/
structure B4Rep (G : GroupData) where
  s1 : G.Carrier
  s2 : G.Carrier
  s3 : G.Carrier
  braid12 : G.mul (G.mul s1 s2) s1 = G.mul (G.mul s2 s1) s2
  braid23 : G.mul (G.mul s2 s3) s2 = G.mul (G.mul s3 s2) s3
  comm13 : G.mul s1 s3 = G.mul s3 s1

/-- The Garside half-twist `Δ₄ = s₁ s₂ s₃ s₁ s₂ s₁` in `B_4`. -/
def b4HalfTwist {G : GroupData} (r : B4Rep G) : G.Carrier :=
  G.mul (G.mul (G.mul (G.mul (G.mul r.s1 r.s2) r.s3) r.s1) r.s2) r.s1

/-- The full twist `Δ₄²` in `B_4`. -/
def b4FullTwist {G : GroupData} (r : B4Rep G) : G.Carrier :=
  G.mul (b4HalfTwist r) (b4HalfTwist r)

/-- A central-quotient `B_4 / Z(B_4)` representation (`Δ₄² = 1`). -/
structure B4CentralRep (G : GroupData) extends B4Rep G where
  twist_one : G.mul
    (G.mul (G.mul (G.mul (G.mul (G.mul s1 s2) s3) s1) s2) s1)
    (G.mul (G.mul (G.mul (G.mul (G.mul s1 s2) s3) s1) s2) s1) = G.one

/-- An orbifold presentation pair `⟨a, b | a⁴ = b³ = 1, a²(bab) = (bab)a²⟩` for `B_4 / Z(B_4)`. -/
structure Orb4Rep (G : GroupData) where
  a : G.Carrier
  b : G.Carrier
  ha4 : gPow G a 4 = G.one
  hb3 : gPow G b 3 = G.one
  hcomm :
    G.mul (gPow G a 2) (G.mul (G.mul b a) b) =
      G.mul (G.mul (G.mul b a) b) (gPow G a 2)

/-- Permutations of `Fin 4` packaged with two-sided inverses. -/
structure Perm4 where
  toFun : Fin 4 → Fin 4
  invFun : Fin 4 → Fin 4
  left_inv : ∀ x : Fin 4, invFun (toFun x) = x
  right_inv : ∀ x : Fin 4, toFun (invFun x) = x

/-- The symmetric group `S_4` as a `GroupData`. -/
def sym4Group : GroupData where
  Carrier := Perm4
  mul := fun p q =>
    { toFun := fun x => p.toFun (q.toFun x)
      invFun := fun x => q.invFun (p.invFun x)
      left_inv := fun x => by rw [p.left_inv, q.left_inv]
      right_inv := fun x => by rw [q.right_inv, p.right_inv] }
  one :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  inv := fun p =>
    { toFun := p.invFun
      invFun := p.toFun
      left_inv := p.right_inv
      right_inv := p.left_inv }
  mul_assoc := fun _ _ _ => rfl
  one_mul := fun p => by cases p; rfl
  mul_one := fun p => by cases p; rfl
  mul_left_inv := fun p => by
    cases p with
    | mk f g hl hr =>
      dsimp only
      have h1 : (fun x => g (f x)) = fun x => x := funext hl
      have h2 : (fun x => f (g x)) = fun x => x := funext hr
      congr 1

/--
Main theorem for MO 404499 (*Configuration space of 4 points as an orbifold*):

1. **Coxeter spherical finiteness classification**: For all `n ≥ 3, p ≥ 2`,
   `2 * (n + p) > n * p ↔ (n - 2) * (p - 2) < 4`; specifically:
   - for `n = 3`, this holds iff `p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5` (i.e. `p < 6`);
   - for `n = 4` or `n = 5`, this holds iff `p = 2 ∨ p = 3`;
   - for `n ≥ 6`, this holds iff `p = 2`.
2. **`B_3` full-twist centrality & universal presentation of `B_3 / Z(B_3)`**:
   For every group `G` and `r : B3Rep G`, `b3FullTwist r = gPow G (s₁ s₂ s₁) 2` commutes
   with `r.s1` and `r.s2`; moreover, there is a canonical bijection between `B3CentralRep G`
   and `Orb3Rep G`.
3. **`B_4` full-twist centrality & universal presentation of `B_4 / Z(B_4)`**:
   For every group `G` and `r : B4Rep G`, letting `Δ := b4HalfTwist r`, `a := s₁ s₂ s₃`,
   `b := a s₁`, we have `Δ s₁ = s₃ Δ`, `Δ s₂ = s₂ Δ`, `Δ s₃ = s₁ Δ`, `b4FullTwist r` commutes
   with `s₁, s₂, s₃`, `gPow G a 4 = b4FullTwist r`, `gPow G b 3 = b4FullTwist r`, and
   `a² (bab) = (bab) a²`. Moreover, there is a canonical bijection between `B4CentralRep G`
   and `Orb4Rep G`.
4. **Finite `p = 2` quotient witness in `S_4`**: There exists `r : B4CentralRep sym4Group`
   with `gPow sym4Group r.s1 2 = sym4Group.one`, `r.s1 ≠ sym4Group.one`, and
   `gPow sym4Group (sym4Group.mul (sym4Group.mul r.s1 r.s2) r.s3) 2 ≠ sym4Group.one`.
-/
theorem main :
    (∀ n p : Nat, 3 ≤ n → 2 ≤ p →
      (n * p < 2 * (n + p) ↔ (n - 2) * (p - 2) < 4) ∧
      (n = 3 → (n * p < 2 * (n + p) ↔ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5)) ∧
      (n = 4 → (n * p < 2 * (n + p) ↔ p = 2 ∨ p = 3)) ∧
      (n = 5 → (n * p < 2 * (n + p) ↔ p = 2 ∨ p = 3)) ∧
      (6 ≤ n → (n * p < 2 * (n + p) ↔ p = 2))) ∧
    (∀ G : GroupData,
      (∀ r : B3Rep G,
        b3FullTwist r = gPow G (G.mul (G.mul r.s1 r.s2) r.s1) 2 ∧
        G.mul (b3FullTwist r) r.s1 = G.mul r.s1 (b3FullTwist r) ∧
        G.mul (b3FullTwist r) r.s2 = G.mul r.s2 (b3FullTwist r)) ∧
      (∃ (toOrb : B3CentralRep G → Orb3Rep G) (ofOrb : Orb3Rep G → B3CentralRep G),
        (∀ r : B3CentralRep G, ofOrb (toOrb r) = r) ∧
        (∀ o : Orb3Rep G, toOrb (ofOrb o) = o))) ∧
    (∀ G : GroupData,
      (∀ r : B4Rep G,
        let Δ := b4HalfTwist r
        let a := G.mul (G.mul r.s1 r.s2) r.s3
        let b := G.mul a r.s1
        G.mul Δ r.s1 = G.mul r.s3 Δ ∧
        G.mul Δ r.s2 = G.mul r.s2 Δ ∧
        G.mul Δ r.s3 = G.mul r.s1 Δ ∧
        G.mul (b4FullTwist r) r.s1 = G.mul r.s1 (b4FullTwist r) ∧
        G.mul (b4FullTwist r) r.s2 = G.mul r.s2 (b4FullTwist r) ∧
        G.mul (b4FullTwist r) r.s3 = G.mul r.s3 (b4FullTwist r) ∧
        gPow G a 4 = b4FullTwist r ∧
        gPow G b 3 = b4FullTwist r ∧
        G.mul (gPow G a 2) (G.mul (G.mul b a) b) =
          G.mul (G.mul (G.mul b a) b) (gPow G a 2)) ∧
      (∃ (toOrb : B4CentralRep G → Orb4Rep G) (ofOrb : Orb4Rep G → B4CentralRep G),
        (∀ r : B4CentralRep G, ofOrb (toOrb r) = r) ∧
        (∀ o : Orb4Rep G, toOrb (ofOrb o) = o))) ∧
    (∃ r : B4CentralRep sym4Group,
      gPow sym4Group r.s1 2 = sym4Group.one ∧
      r.s1 ≠ sym4Group.one ∧
      gPow sym4Group (sym4Group.mul (sym4Group.mul r.s1 r.s2) r.s3) 2 ≠ sym4Group.one) := by
  sorry

end OMA.S_mo_404499
