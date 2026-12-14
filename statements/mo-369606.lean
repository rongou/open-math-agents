import Mathlib.Logic.Basic

/-!
# Finite Groups as Automorphism Groups of Distributive Lattices (mo-369606)

We formalize the general structural theory answering `mo-369606`
(*Monster group as automorphism group of a distributive lattice*):

1. **Distributive lattice of order ideals**: For every finite poset `P` on
   `Fin m`, its order ideals `DownSet P` form a bounded distributive lattice.
2. **Birkhoff automorphism duality**: The join-irreducible elements of
   `DownSet P` are precisely the principal down-sets `principal P p`, inducing
   a group isomorphism `PosetAut P ≃* LatticeAut P`.
3. **Orbit-antichain theorem and exponential lower bound**: Every orbit of a
   group of automorphisms of a finite poset `P` is an antichain, and every
   `k`-element antichain in `P` yields an injection `(Fin k → Bool) → DownSet P`
   (i.e. `|L| ≥ 2^k`). Consequently, if a nontrivial finite group `G` acts
   faithfully on `DownSet P` and every non-fixed point of the induced action on
   `P` has orbit size at least `μ` (for example, `μ` = minimal faithful
   permutation degree of a finite simple group such as the Monster group), then
   `(Fin μ → Bool)` embeds injectively into `DownSet P` (`|L| ≥ 2^μ`).
4. **Explicit realization (Birkhoff 1946)**: Every finite group `G` of order
   `n ≥ 1` is isomorphic to `Aut(DownSet P)` for an explicit finite poset `P`
   of size `n² + 3n` constructed directly from `G`.
5. **Sharpness on antichains**: On the `k`-element antichain, `DownSet` is in
   bijection with `Fin k → Bool` (exact order `2^k`) and its lattice
   automorphism group is in bijection with all permutations of `Fin k`.
-/

namespace OMA.S_mo_369606

/-- A finite poset with underlying set `Fin m` and decidable order `le`. -/
structure FinPoset (m : Nat) where
  le : Fin m → Fin m → Bool
  le_refl : ∀ x : Fin m, le x x = true
  le_antisymm : ∀ x y : Fin m, le x y = true → le y x = true → x = y
  le_trans : ∀ x y z : Fin m, le x y = true → le y z = true → le x z = true

/-- A finite group with underlying set `Fin n`. -/
structure FinGroup (n : Nat) where
  one : Fin n
  mul : Fin n → Fin n → Fin n
  inv : Fin n → Fin n
  mul_assoc : ∀ a b c : Fin n, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : Fin n, mul one a = a
  mul_one : ∀ a : Fin n, mul a one = a
  inv_mul : ∀ a : Fin n, mul (inv a) a = one
  mul_inv : ∀ a : Fin n, mul a (inv a) = one

/-- An order ideal (down-set) of a finite poset `P`. -/
structure DownSet {m : Nat} (P : FinPoset m) where
  mem : Fin m → Bool
  closed : ∀ x y : Fin m, P.le x y = true → mem y = true → mem x = true

/-- Bottom element (empty down-set) of `DownSet P`. -/
def dsBot {m : Nat} (P : FinPoset m) : DownSet P :=
  ⟨fun _ => false, fun _ _ _ h => Bool.noConfusion h⟩

/-- Top element (full down-set) of `DownSet P`. -/
def dsTop {m : Nat} (P : FinPoset m) : DownSet P :=
  ⟨fun _ => true, fun _ _ _ _ => rfl⟩

/-- Join (union) in `DownSet P`. -/
def dsJoin {m : Nat} {P : FinPoset m} (A B : DownSet P) : DownSet P :=
  ⟨fun x => A.mem x || B.mem x, fun x y hxy h => by
    cases hA : A.mem y with
    | true => rw [A.closed x y hxy hA]; rfl
    | false =>
      rw [hA, Bool.false_or] at h
      rw [B.closed x y hxy h, Bool.or_true]⟩

/-- Meet (intersection) in `DownSet P`. -/
def dsMeet {m : Nat} {P : FinPoset m} (A B : DownSet P) : DownSet P :=
  ⟨fun x => A.mem x && B.mem x, fun x y hxy h => by
    cases hA : A.mem y with
    | false => rw [hA, Bool.false_and] at h; exact Bool.noConfusion h
    | true =>
      rw [hA, Bool.true_and] at h
      rw [A.closed x y hxy hA, B.closed x y hxy h]; rfl⟩

/-- Principal down-set `↓p = {x | x ≤ p}`. -/
def principal {m : Nat} (P : FinPoset m) (p : Fin m) : DownSet P :=
  ⟨fun x => P.le x p, fun x y hxy hyp => P.le_trans x y p hxy hyp⟩

/-- Join-irreducibility in `DownSet P`. -/
def IsJoinIrred {m : Nat} (P : FinPoset m) (I : DownSet P) : Prop :=
  I ≠ dsBot P ∧ ∀ A B : DownSet P, I = dsJoin A B → I = A ∨ I = B

/-- An order automorphism of a finite poset `P`. -/
structure PosetAut {m : Nat} (P : FinPoset m) where
  toFun : Fin m → Fin m
  invFun : Fin m → Fin m
  left_inv : ∀ x : Fin m, invFun (toFun x) = x
  right_inv : ∀ x : Fin m, toFun (invFun x) = x
  map_le : ∀ x y : Fin m, P.le (toFun x) (toFun y) = P.le x y

/-- Composition of poset automorphisms. -/
def posetAutComp {m : Nat} {P : FinPoset m} (f g : PosetAut P) : PosetAut P :=
  ⟨fun x => f.toFun (g.toFun x),
   fun x => g.invFun (f.invFun x),
   fun x => by rw [f.left_inv, g.left_inv],
   fun x => by rw [g.right_inv, f.right_inv],
   fun x y => by rw [f.map_le, g.map_le]⟩

/-- Identity poset automorphism. -/
def posetAutId {m : Nat} (P : FinPoset m) : PosetAut P :=
  ⟨fun x => x, fun x => x, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- A lattice automorphism of `DownSet P`. -/
structure LatticeAut {m : Nat} (P : FinPoset m) where
  toFun : DownSet P → DownSet P
  invFun : DownSet P → DownSet P
  left_inv : ∀ I : DownSet P, invFun (toFun I) = I
  right_inv : ∀ I : DownSet P, toFun (invFun I) = I
  map_join : ∀ A B : DownSet P, toFun (dsJoin A B) = dsJoin (toFun A) (toFun B)
  map_meet : ∀ A B : DownSet P, toFun (dsMeet A B) = dsMeet (toFun A) (toFun B)

/-- Composition of lattice automorphisms. -/
def latticeAutComp {m : Nat} {P : FinPoset m} (f g : LatticeAut P) : LatticeAut P :=
  ⟨fun I => f.toFun (g.toFun I),
   fun I => g.invFun (f.invFun I),
   fun I => by rw [f.left_inv, g.left_inv],
   fun I => by rw [g.right_inv, f.right_inv],
   fun A B => by rw [g.map_join, f.map_join],
   fun A B => by rw [g.map_meet, f.map_meet]⟩

/-- Identity lattice automorphism. -/
def latticeAutId {m : Nat} (P : FinPoset m) : LatticeAut P :=
  ⟨fun I => I, fun I => I, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- An antichain in `P` of size `k`, given by an injection `e : Fin k → Fin m`. -/
def IsAntichain {m k : Nat} (P : FinPoset m) (e : Fin k → Fin m) : Prop :=
  Function.Injective e ∧ ∀ i j : Fin k, P.le (e i) (e j) = true → i = j

/-- Bijectivity of a function `f : α → β`. -/
def IsBijective {α β : Type _} (f : α → β) : Prop :=
  Function.Injective f ∧ ∀ b : β, ∃ a : α, f a = b

/-- The `k`-element antichain poset on `Fin k`. -/
def antichainPoset (k : Nat) : FinPoset k :=
  ⟨fun x y => decide (x = y),
   fun x => by simp,
   fun x y h _ => of_decide_eq_true h,
   fun x y z h1 h2 => by
     have e1 := of_decide_eq_true h1
     have e2 := of_decide_eq_true h2
     rw [e1, e2]; simp⟩

/-- Main theorem characterizing automorphism groups and orders of finite
distributive lattices (Birkhoff duality, orbit-antichain exponential lower
bound, explicit realization for every finite group, and sharpness). -/
theorem main :
    -- 1. Bounded distributive lattice laws for DownSet P
    (∀ (m : Nat) (P : FinPoset m) (A B C : DownSet P),
      dsJoin A B = dsJoin B A ∧
      dsJoin (dsJoin A B) C = dsJoin A (dsJoin B C) ∧
      dsMeet A B = dsMeet B A ∧
      dsMeet (dsMeet A B) C = dsMeet A (dsMeet B C) ∧
      dsJoin A (dsBot P) = A ∧
      dsMeet A (dsTop P) = A ∧
      dsMeet A (dsJoin A B) = A ∧
      dsMeet A (dsJoin B C) = dsJoin (dsMeet A B) (dsMeet A C)) ∧
    -- 2. Birkhoff automorphism duality: Aut(P) ≅ Aut(DownSet P)
    (∀ (m : Nat) (P : FinPoset m),
      (∀ I : DownSet P, IsJoinIrred P I ↔ ∃ p : Fin m, I = principal P p) ∧
      (∃ Φ : PosetAut P → LatticeAut P,
        IsBijective Φ ∧
        Φ (posetAutId P) = latticeAutId P ∧
        ∀ f g : PosetAut P, Φ (posetAutComp f g) = latticeAutComp (Φ f) (Φ g))) ∧
    -- 3. Orbit-antichain theorem and exponential lower bound |L| ≥ 2^μ
    (∀ (m : Nat) (P : FinPoset m),
      (∀ (f : PosetAut P) (x : Fin m), P.le x (f.toFun x) = true → f.toFun x = x) ∧
      (∀ (k : Nat) (e : Fin k → Fin m),
        IsAntichain P e → ∃ ι : (Fin k → Bool) → DownSet P, Function.Injective ι) ∧
      (∀ (n μ : Nat) (G : FinGroup n) (φ : Fin n → LatticeAut P),
        2 ≤ n →
        (∀ g h : Fin n, φ (G.mul g h) = latticeAutComp (φ g) (φ h)) →
        (∀ g : Fin n, φ g = latticeAutId P → g = G.one) →
        (∀ (act : Fin n → PosetAut P),
          (∀ g : Fin n, ∀ p : Fin m,
            (φ g).toFun (principal P p) = principal P ((act g).toFun p)) →
          (∀ p : Fin m,
            (∃ g : Fin n, (act g).toFun p ≠ p) →
            ∃ e : Fin μ → Fin m, Function.Injective e ∧
              ∀ i : Fin μ, ∃ g : Fin n, e i = (act g).toFun p)) →
        ∃ ι : (Fin μ → Bool) → DownSet P, Function.Injective ι)) ∧
    -- 4. Birkhoff's realization theorem: explicit finite distributive lattice for any G
    (∀ (n : Nat) (G : FinGroup n),
      1 ≤ n →
      ∃ (P : FinPoset (n * n + 3 * n)) (ψ : Fin n → LatticeAut P),
        IsBijective ψ ∧
        ψ G.one = latticeAutId P ∧
        ∀ g h : Fin n, ψ (G.mul g h) = latticeAutComp (ψ g) (ψ h)) ∧
    -- 5. Sharpness on the k-element antichain: |DownSet| = 2^k and Aut ≅ S_k
    (∀ k : Nat,
      (∃ α : DownSet (antichainPoset k) → (Fin k → Bool), IsBijective α) ∧
      (∃ β : PosetAut (antichainPoset k) → LatticeAut (antichainPoset k),
        IsBijective β)) := by
  sorry

end OMA.S_mo_369606
