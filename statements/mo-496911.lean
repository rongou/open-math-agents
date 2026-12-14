import Mathlib.Algebra.Group.Defs
import Mathlib.Logic.Equiv.Defs

/-!
# Nerve of the Symmetric Semicube Categories (MathOverflow 496911)

For a natural number `k`, the `k`-ary symmetric semicube category `□_k` has objects `n : Nat`
(representing finite sets `Fin n`) and morphisms `BoxMorph k m n` consisting of an injection
`fn : Fin m → Fin n` together with a labeling of the complement `Fin n \ im(fn)` by `Fin k`,
encoded as `lab : Fin n → Option (Fin k)` with `(∃ x, fn x = y) ↔ lab y = none`.

We formalize:
1. **Category structure of `□_k`**: `boxId` and `boxComp` satisfy the unit and associativity laws.
2. **Case `k = 0` (`∐_n B S_n`)**: Every morphism `m → n` in `□_0` forces `m = n`, and
   `BoxMorph 0 n n` is isomorphic to the symmetric group `Equiv.Perm (Fin n)` preserving
   identity and composition.
3. **Case `k = 1` (contractible nerve)**: `0` is an initial object of `□_1` (for every `n`,
   there is a unique morphism `0 → n`), so the nerve `N(□_1)` is contractible.
4. **Case `k ≥ 1` (`π₁(N(□_k), 0) ≅ ℤ^{k-1}`)**:
   - Every normalized functor `F : □_k → B G` into a group `G` sends the `k` generating
     morphisms `0 → 1` to pairwise commuting elements of `G` with `F(0) = 1`.
   - Conversely, every tuple `g : Fin k → G` of pairwise commuting elements with `g 0 = 1`
     extends uniquely to a normalized functor `F : □_k → B G`, establishing the universal
     property `π₁(N(□_k), 0) ≅ ℤ^{k-1}`.
   - In particular, for all `k ≥ 2`, `N(□_k)` has a non-trivial fundamental group and is
     therefore not contractible.
-/

namespace OMA.S_mo_496911

/-- A morphism `m → n` in the `k`-ary symmetric semicube category `□_k`: an injection
`fn : Fin m → Fin n` together with a `Fin k`-labeling on `Fin n \ im(fn)`. -/
structure BoxMorph (k m n : Nat) where
  fn : Fin m → Fin n
  inj : Function.Injective fn
  lab : Fin n → Option (Fin k)
  lab_spec : ∀ y : Fin n, (∃ x : Fin m, fn x = y) ↔ lab y = none

/-- The identity morphism on `n` in `□_k`. -/
def boxId (k n : Nat) : BoxMorph k n n where
  fn := id
  inj := fun _ _ h => h
  lab := fun _ => none
  lab_spec := fun y => ⟨fun _ => rfl, fun _ => ⟨y, rfl⟩⟩

/-- Computable certified preimage search for `g : Fin n → Fin p`. -/
def findPreimage {n p : Nat} (g : Fin n → Fin p) (z : Fin p) :
    PSum { y : Fin n // g y = z } (∀ y : Fin n, g y ≠ z) :=
  match n with
  | 0 => PSum.inr (fun y => Fin.elim0 y)
  | m + 1 =>
    if h : g ⟨m, Nat.lt_succ_self m⟩ = z then
      PSum.inl ⟨⟨m, Nat.lt_succ_self m⟩, h⟩
    else
      match findPreimage (fun i : Fin m => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) z with
      | PSum.inl ⟨i, hi⟩ => PSum.inl ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩
      | PSum.inr hnone => PSum.inr (fun y => by
          by_cases hy : y.val = m
          · have : y = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hy
            rw [this]; exact h
          · exact hnone ⟨y.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ y.isLt) hy⟩)

/-- Composition `g ∘ f` in `□_k`. -/
def boxComp {k m n p : Nat} (g : BoxMorph k n p) (f : BoxMorph k m n) : BoxMorph k m p where
  fn := fun x => g.fn (f.fn x)
  inj := fun _ _ h => f.inj (g.inj h)
  lab := fun z =>
    match findPreimage g.fn z with
    | PSum.inl ⟨y, _⟩ => f.lab y
    | PSum.inr _ => g.lab z
  lab_spec := fun z => by
    cases h : findPreimage g.fn z with
    | inl p =>
      rcases p with ⟨y, hy⟩
      constructor
      · rintro ⟨x, hx⟩
        have hxy : y = f.fn x := g.inj (hy.trans hx.symm)
        dsimp only
        rw [hxy]
        exact (f.lab_spec (f.fn x)).mp ⟨x, rfl⟩
      · intro hlab
        rcases (f.lab_spec y).mpr hlab with ⟨x, hx⟩
        exact ⟨x, by rw [hx, hy]⟩
    | inr hnone =>
      constructor
      · rintro ⟨x, hx⟩
        exact absurd hx (hnone (f.fn x))
      · intro hlab
        rcases (g.lab_spec z).mpr hlab with ⟨y, hy⟩
        exact absurd hy (hnone y)

/-- The canonical morphism `0 → n` in `□_k` (`k > 0`) labeling every element by `0 : Fin k`. -/
def allZeroMorph (k : Nat) (hk : 0 < k) (n : Nat) : BoxMorph k 0 n where
  fn := Fin.elim0
  inj := fun x => Fin.elim0 x
  lab := fun _ => some ⟨0, hk⟩
  lab_spec := fun _ => ⟨fun ⟨x, _⟩ => Fin.elim0 x, fun h => nomatch h⟩

/-- The generating morphism `0 → 1` in `□_k` with label `a : Fin k`. -/
def singleLabelMorph (k : Nat) (a : Fin k) : BoxMorph k 0 1 where
  fn := Fin.elim0
  inj := fun x => Fin.elim0 x
  lab := fun _ => some a
  lab_spec := fun _ => ⟨fun ⟨x, _⟩ => Fin.elim0 x, fun h => nomatch h⟩

/-- A functor from `□_k` to the delooping `B G` of a group `G`. -/
structure BoxFunctorToGroup (k : Nat) (G : Type) [Group G] where
  map : ∀ {m n : Nat}, BoxMorph k m n → G
  map_id : ∀ n : Nat, map (boxId k n) = 1
  map_comp : ∀ {m n p : Nat} (g : BoxMorph k n p) (f : BoxMorph k m n),
    map (boxComp g f) = map g * map f

theorem main :
    (∀ (k m n : Nat) (f : BoxMorph k m n),
      boxComp (boxId k n) f = f ∧ boxComp f (boxId k m) = f) ∧
    (∀ (k m n p q : Nat) (h : BoxMorph k p q) (g : BoxMorph k n p) (f : BoxMorph k m n),
      boxComp h (boxComp g f) = boxComp (boxComp h g) f) ∧
    (∀ (m n : Nat), Nonempty (BoxMorph 0 m n) → m = n) ∧
    (∀ (n : Nat),
      ∃ e : BoxMorph 0 n n ≃ Equiv.Perm (Fin n),
        e (boxId 0 n) = Equiv.refl (Fin n) ∧
        ∀ f g : BoxMorph 0 n n, e (boxComp g f) = (e f).trans (e g)) ∧
    (∀ (n : Nat), ∃ f : BoxMorph 1 0 n, ∀ g : BoxMorph 1 0 n, g = f) ∧
    (∀ (k : Nat) (hk : 0 < k) (G : Type) [Group G] (F : BoxFunctorToGroup k G),
      (∀ n, F.map (allZeroMorph k hk n) = 1) →
      F.map (singleLabelMorph k ⟨0, hk⟩) = 1 ∧
      ∀ a b : Fin k,
        F.map (singleLabelMorph k a) * F.map (singleLabelMorph k b) =
        F.map (singleLabelMorph k b) * F.map (singleLabelMorph k a)) ∧
    (∀ (k : Nat) (hk : 0 < k) (G : Type) [Group G] (g : Fin k → G),
      g ⟨0, hk⟩ = 1 →
      (∀ a b : Fin k, g a * g b = g b * g a) →
      ∃! F : BoxFunctorToGroup k G,
        (∀ n, F.map (allZeroMorph k hk n) = 1) ∧
        (∀ a : Fin k, F.map (singleLabelMorph k a) = g a)) ∧
    (∀ (k : Nat) (hk : 2 ≤ k),
      ∃ (G : Type) (_ : Group G) (F : BoxFunctorToGroup k G),
        (∀ n, F.map (allZeroMorph k (Nat.lt_of_lt_of_le (by decide) hk) n) = 1) ∧
        ∃ f : BoxMorph k 0 1, F.map f ≠ 1) := by
  sorry

end OMA.S_mo_496911
