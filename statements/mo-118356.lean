import Mathlib.Data.Int.Basic

/-!
# MathOverflow 118356: Conjugation of homogeneous spaces (Borovoi–Cornulier Counterexample)

Let `X = G/H` where `G` is a connected linear algebraic group over `ℂ` and `H ⊂ G` is a
(possibly disconnected) algebraic subgroup, and let `τ ∈ Aut(ℂ)`. Is it always true that:
(1) `(τ X)(ℂ)` and `X(ℂ)` are homotopy equivalent,
(2) `(τ X)(ℂ)` and `X(ℂ)` are homeomorphic, or
(3) `τ X` and `X` are isomorphic `ℂ`-varieties?

As shown by Borovoi and Cornulier (answering all three questions in the **negative**), even
the topological fundamental groups `π₁(X(ℂ))` and `π₁((τ X)(ℂ))` need **not** be isomorphic.
Specifically, for `G = SL_n(ℂ) × ℂ*` (`n ≥ 5`) and the nonabelian finite subgroup
`H₅₅ = ℤ/11ℤ ⋊₄ ℤ/5ℤ` of order `55` (where `1 ∈ ℤ/5ℤ` acts on `ℤ/11ℤ` by multiplication by
`4`, as `4⁵ = 1024 ≡ 1 (mod 11)`), the universal cover `SL_n(ℂ) × ℂ → SL_n(ℂ) × ℂ*` exhibits
`π₁(X(ℂ))` and `π₁((τ X)(ℂ))` (for `τ(ζ₅) = ζ₅²`) as two central extensions of the same
group `H₅₅` by `π₁(G) = ℤ`:
- `Γ₄ = ℤ/11ℤ ⋊₄ ℤ` (generator of `ℤ` acts by `× 4 mod 11`),
- `Γ₅ = ℤ/11ℤ ⋊₅ ℤ` (generator of `ℤ` acts by `× 5 mod 11`, where `5 ≡ 4² mod 11`).

We formalize and prove:
1. `H₅₅`, `Γ₄`, `Γ₅` are groups with the explicit semidirect product laws, and `H₅₅` is
   nonabelian of order `55`.
2. Both `Γ₄` and `Γ₅` sit in exact central extensions `0 → ℤ → Γ_c → H₅₅ → 1`
   via the conjugate projections `(a, n) ↦ (a, n mod 5)` and `(a, n) ↦ (a, 2n mod 5)`.
3. There is **no** group isomorphism `Γ₄ ≃ Γ₅` (any isomorphism preserves the characteristic
   torsion subgroup `ℤ/11ℤ` and induces `±id` on `Γ/T ≅ ℤ`, forcing `5^ε ≡ 4 (mod 11)` for
   `ε ∈ {1, -1}`, which is impossible since `5 ≢ 4` and `5⁻¹ ≡ 9 ≢ 4`).
4. Consequently, no `π₁`-preserving equivalence (homotopy equivalence, homeomorphism, or
   isomorphism of `ℂ`-varieties) can hold between `X` and `τ X`.
-/

namespace OMA.S_mo_118356

/-- An explicit group structure. -/
structure Grp where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c : Carrier, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : Carrier, mul one a = a
  mul_one : ∀ a : Carrier, mul a one = a
  inv_mul : ∀ a : Carrier, mul (inv a) a = one
  mul_inv : ∀ a : Carrier, mul a (inv a) = one

/-- A homomorphism of explicit groups. -/
structure GrpHom (G H : Grp) where
  toFun : G.Carrier → H.Carrier
  map_one : toFun G.one = H.one
  map_mul : ∀ a b : G.Carrier, toFun (G.mul a b) = H.mul (toFun a) (toFun b)

/-- A group isomorphism given by mutually inverse group homomorphisms. -/
structure GrpIso (G H : Grp) where
  toHom : GrpHom G H
  invHom : GrpHom H G
  left_inv : ∀ x : G.Carrier, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y : H.Carrier, toHom.toFun (invHom.toFun y) = y

/-- Power `c^n mod 11` for an integer exponent `n` and `c ∈ {4, 5}` of order `5` mod `11`. -/
def pow11 (c : Nat) (n : Int) : Nat :=
  match (n % 5).toNat with
  | 0 => 1
  | 1 => c % 11
  | 2 => (c * c) % 11
  | 3 => (c * c * c) % 11
  | _ => (c * c * c * c) % 11

/-- Multiplication in the semidirect product `ℤ/11ℤ ⋊_c ℤ`. -/
def semiMul (c : Nat) (x y : Fin 11 × Int) : Fin 11 × Int :=
  (⟨(x.1.val + pow11 c x.2 * y.1.val) % 11, Nat.mod_lt _ (by omega)⟩, x.2 + y.2)

/-- Inverse in the semidirect product `ℤ/11ℤ ⋊_c ℤ`. -/
def semiInv (c : Nat) (x : Fin 11 × Int) : Fin 11 × Int :=
  (⟨(pow11 c (-x.2) * (11 - x.1.val)) % 11, Nat.mod_lt _ (by omega)⟩, -x.2)

/-- Multiplication in the finite group `H₅₅ = ℤ/11ℤ ⋊₄ ℤ/5ℤ`. -/
def h55Mul (x y : Fin 11 × Fin 5) : Fin 11 × Fin 5 :=
  (⟨(x.1.val + pow11 4 (x.2.val : Int) * y.1.val) % 11, Nat.mod_lt _ (by omega)⟩,
   ⟨(x.2.val + y.2.val) % 5, Nat.mod_lt _ (by omega)⟩)

/-- Inverse in the finite group `H₅₅ = ℤ/11ℤ ⋊₄ ℤ/5ℤ`. -/
def h55Inv (x : Fin 11 × Fin 5) : Fin 11 × Fin 5 :=
  (⟨(pow11 4 (-(x.2.val : Int)) * (11 - x.1.val)) % 11, Nat.mod_lt _ (by omega)⟩,
   ⟨(5 - x.2.val) % 5, Nat.mod_lt _ (by omega)⟩)

/-- Predicate pinning `G` to the exact finite group `H₅₅ = ℤ/11ℤ ⋊₄ ℤ/5ℤ`. -/
def IsH55Grp (G : Grp) : Prop :=
  ∃ h : G.Carrier = (Fin 11 × Fin 5),
    (∀ x y : Fin 11 × Fin 5, h ▸ G.mul (h.symm ▸ x) (h.symm ▸ y) = h55Mul x y) ∧
    (∀ x : Fin 11 × Fin 5, h ▸ G.inv (h.symm ▸ x) = h55Inv x)

/-- Predicate pinning `G` to the exact semidirect product `Γ_c = ℤ/11ℤ ⋊_c ℤ`. -/
def IsGammaGrp (G : Grp) (c : Nat) : Prop :=
  ∃ h : G.Carrier = (Fin 11 × Int),
    (∀ x y : Fin 11 × Int, h ▸ G.mul (h.symm ▸ x) (h.symm ▸ y) = semiMul c x y) ∧
    (∀ x : Fin 11 × Int, h ▸ G.inv (h.symm ▸ x) = semiInv c x)

/-- Exactness of a central extension `0 → (ℤ, +) → E → Q → 1`. -/
def IsCentralZExt (E Q : Grp) (ι : Int → E.Carrier) (π : GrpHom E Q) : Prop :=
  (∀ k l : Int, ι (k + l) = E.mul (ι k) (ι l)) ∧
  (∀ k l : Int, ι k = ι l → k = l) ∧
  (∀ (k : Int) (e : E.Carrier), E.mul (ι k) e = E.mul e (ι k)) ∧
  (∀ q : Q.Carrier, ∃ e : E.Carrier, π.toFun e = q) ∧
  (∀ e : E.Carrier, π.toFun e = Q.one ↔ ∃ k : Int, ι k = e)

/--
Main theorem for MathOverflow 118356 (Borovoi–Cornulier counterexample):
There exist explicit groups `H₅₅` (`ℤ/11ℤ ⋊₄ ℤ/5ℤ`), `Γ₄` (`ℤ/11ℤ ⋊₄ ℤ`), and `Γ₅`
(`ℤ/11ℤ ⋊₅ ℤ`) such that:
1. `H₅₅` is nonabelian of order `55`.
2. Both `Γ₄` and `Γ₅` are exact central extensions of `H₅₅` by `ℤ`.
3. There is **no** group isomorphism `Γ₄ ≃ Γ₅`.
4. Consequently, for any type `Space` with a fundamental-group invariant `π₁ : Space → Grp`
   and any equivalence relation `Equiv` on `Space` preserving isomorphism of `π₁`,
   two spaces `X, Y` with `π₁ X = Γ₄` and `π₁ Y = Γ₅` cannot satisfy `Equiv X Y`
   (refuting (1) homotopy equivalence, (2) homeomorphism, and (3) variety isomorphism).
-/
theorem main :
    ∃ (H₅₅ Γ₄ Γ₅ : Grp),
      IsH55Grp H₅₅ ∧
      IsGammaGrp Γ₄ 4 ∧
      IsGammaGrp Γ₅ 5 ∧
      (∃ x y : H₅₅.Carrier, H₅₅.mul x y ≠ H₅₅.mul y x) ∧
      (∃ (ι₄ : Int → Γ₄.Carrier) (π₄ : GrpHom Γ₄ H₅₅), IsCentralZExt Γ₄ H₅₅ ι₄ π₄) ∧
      (∃ (ι₅ : Int → Γ₅.Carrier) (π₅ : GrpHom Γ₅ H₅₅), IsCentralZExt Γ₅ H₅₅ ι₅ π₅) ∧
      IsEmpty (GrpIso Γ₄ Γ₅) ∧
      (∀ (Space : Type) (π₁ : Space → Grp) (Equiv : Space → Space → Prop),
        (∀ X Y : Space, Equiv X Y → Nonempty (GrpIso (π₁ X) (π₁ Y))) →
        ∀ X Y : Space, π₁ X = Γ₄ → π₁ Y = Γ₅ → ¬ Equiv X Y) := by
  sorry

end OMA.S_mo_118356
