import Mathlib.Algebra.BigOperators.Fin

namespace OMA.S_mo_195987

/-- The fibre of a map `f : X → Y` over a point `y : Y`. -/
abbrev Fiber {X Y : Type} (f : X → Y) (y : Y) : Type :=
  { x : X // f x = y }

/-- The disjoint union of all `n`-fold fibrewise powers `X ×_Y ... ×_Y X` over `Y`,
including the `n = 0` piece canonically identified with `Y`. -/
abbrev RawFiberSP {X Y : Type} (f : X → Y) : Type :=
  Σ (y : Y) (n : ℕ), Fin n → Fiber f y

/-- Generating relations for the fibrewise infinite symmetric power `SP_Y^∞(X, s)`:
permuting coordinates in a fibre and inserting the section basepoint `s y`. -/
inductive FiberSPRel {X Y : Type} (f : X → Y) (s : Y → X)
    (hsec : ∀ y : Y, f (s y) = y) : RawFiberSP f → RawFiberSP f → Prop where
  | perm (y : Y) (n : ℕ) (v : Fin n → Fiber f y) (σ : Equiv.Perm (Fin n)) :
      FiberSPRel f s hsec ⟨y, n, v ∘ σ⟩ ⟨y, n, v⟩
  | snoc_base (y : Y) (n : ℕ) (v : Fin n → Fiber f y) :
      FiberSPRel f s hsec ⟨y, n, v⟩ ⟨y, n + 1, Fin.snoc v ⟨s y, hsec y⟩⟩

/-- The fibrewise infinite symmetric power `SP_Y^∞(X, s)` of a map `f : X → Y`
equipped with a section `s : Y → X`. -/
def FiberSP {X Y : Type} (f : X → Y) (s : Y → X)
    (hsec : ∀ y : Y, f (s y) = y) : Type :=
  Quot (FiberSPRel f s hsec)

/-- The `n = 0` section `Y → SP_Y^∞(X, s)` given by empty tuples over each `y : Y`. -/
def fiberSPZero {X Y : Type} (f : X → Y) (s : Y → X)
    (hsec : ∀ y : Y, f (s y) = y) (y : Y) : FiberSP f s hsec :=
  Quot.mk _ ⟨y, 0, Fin.elim0⟩

/-- Inclusion of a fibre point `x ∈ f⁻¹(y)` as a `1`-tuple in `SP_Y^∞(X, s)`. -/
def fiberSPSingle {X Y : Type} (f : X → Y) (s : Y → X)
    (hsec : ∀ y : Y, f (s y) = y) (y : Y) (x : Fiber f y) : FiberSP f s hsec :=
  Quot.mk _ ⟨y, 1, fun _ => x⟩

/-- The canonical projection `SP_Y^∞(X, s) → Y`. -/
def fiberSPProj {X Y : Type} {f : X → Y} {s : Y → X}
    {hsec : ∀ y : Y, f (s y) = y} : FiberSP f s hsec → Y :=
  Quot.lift (fun p => p.1) (fun _ _ h => by cases h <;> rfl)

/-- Projection `F_+ = Option F → Unit` for a space with a freely adjoined disjoint basepoint. -/
def disjointBaseProj (F : Type) : Option F → Unit := fun _ => ()

/-- Section picking the disjoint basepoint `none` in `F_+ = Option F`. -/
def disjointBaseSec (F : Type) : Unit → Option F := fun _ => none

/-- A zeroless abelian group (abelian heap): a ternary operation `(x, y, z) ↦ x +_y z`
satisfying the right identity, symmetry, and para-associativity axioms. -/
structure ZerolessAbGroup (H : Type) where
  tern : H → H → H → H
  tern_right_id : ∀ x y : H, tern x y y = x
  tern_comm : ∀ x y z : H, tern x y z = tern z y x
  tern_assoc : ∀ x y z t u : H, tern (tern x y z) t u = tern x y (tern z t u)

/-- Raw alternating `(2n + 1)`-tuples `(x_0, y_1, x_1, ..., y_n, x_n)` in `F^{2n+1}`,
represented as a positive `(n + 1)`-tuple `x` and a negative `n`-tuple `y`. -/
abbrev RawFreeHeap (F : Type) : Type :=
  Σ n : ℕ, (Fin (n + 1) → F) × (Fin n → F)

/-- Generating relations for the free zeroless abelian group `(∐_{n ≥ 0} F^{2n+1}) / ~`:
independent permutations of positive and negative entries, and insertion/cancellation
of a repeated pair `(a, a)`. -/
inductive FreeHeapRel (F : Type) : RawFreeHeap F → RawFreeHeap F → Prop where
  | perm_pos (n : ℕ) (x : Fin (n + 1) → F) (y : Fin n → F)
      (σ : Equiv.Perm (Fin (n + 1))) :
      FreeHeapRel F ⟨n, x ∘ σ, y⟩ ⟨n, x, y⟩
  | perm_neg (n : ℕ) (x : Fin (n + 1) → F) (y : Fin n → F)
      (τ : Equiv.Perm (Fin n)) :
      FreeHeapRel F ⟨n, x, y ∘ τ⟩ ⟨n, x, y⟩
  | snoc_pair (n : ℕ) (x : Fin (n + 1) → F) (y : Fin n → F) (a : F) :
      FreeHeapRel F ⟨n, x, y⟩ ⟨n + 1, Fin.snoc x a, Fin.snoc y a⟩

/-- The free zeroless abelian group on `F`, constructed as `(∐_{n ≥ 0} F^{2n+1}) / ~`. -/
def FreeZerolessAb (F : Type) : Type :=
  Quot (FreeHeapRel F)

/-- Canonical inclusion `F → FreeZerolessAb F` sending `a` to the `1`-tuple `(a)`. -/
def freeHeapPure {F : Type} (a : F) : FreeZerolessAb F :=
  Quot.mk _ ⟨0, fun _ => a, Fin.elim0⟩

/--
MathOverflow 195987 (Dold-Thom style construction from a sphere bundle):

1. Fibrewise infinite symmetric power `SP_Y^∞(X, s)`:
   - The `n = 0` piece `Y` embeds as the zero section `fiberSPZero` over `Y` and is
     identified with every `n`-tuple consisting solely of section basepoints `s y`.
   - `SP_Y^∞(X, s)` satisfies the universal property of the fibrewise free commutative
     monoid on `(X, s)` over `Y`: any fibrewise pointed map into a family of commutative
     monoids `M y` extends uniquely to `SP_Y^∞(X, s) → Σ y, M y`.
2. Adjoining a disjoint basepoint `F_+ = Option F` fails to produce a connected space
   like `K(ℤ, n)` (`n ≥ 1`): the non-basepoint multiplicity map `SP^∞(F_+, none) → ℕ`
   is well-defined, invariant under replacing points of `F` by any other points of `F`
   (locally constant on components of `F`), and surjective onto `ℕ` whenever `F` is
   nonempty, yielding infinitely many components (`π_0 ≅ ℕ`).
3. Zeroless abelian groups (heaps) and the basepoint-free construction `FreeZerolessAb F`:
   - Fixing any `y ∈ H` in a zeroless abelian group `H` yields an abelian group with
     addition `x₁ +_y x₂`, zero `y`, and inverse `y +_x y`; different choices `y₁, y₂`
     yield canonically isomorphic abelian groups via `x ↦ x +_{y₁} y₂`.
   - Conversely, every abelian group carries a zeroless abelian group structure via
     `(x, y, z) ↦ x - y + z`.
   - `FreeZerolessAb F = (∐_{n ≥ 0} F^{2n+1}) / ~` carries a `ZerolessAbGroup` structure
     satisfying the free heap universal property, AND for any chosen point `f₀ ∈ F`,
     its `f₀`-based abelian group structure satisfies the exact universal property of the
     reduced/pointed free abelian group on `(F, f₀)` (so basepoint-free `FreeZerolessAb`
     agrees with the pointed Dold-Thom construction once a point is picked, and produces
     a `K(ℤ, n)` from `S^n`).
-/
theorem main :
    -- Part 1: Fibrewise infinite symmetric power over Y with n = 0 piece and universal property
    (∀ {X Y : Type} (f : X → Y) (s : Y → X) (hsec : ∀ y, f (s y) = y),
      (∀ y : Y, fiberSPProj (fiberSPZero f s hsec y) = y) ∧
      (∀ (y : Y) (n : ℕ),
        Quot.mk (FiberSPRel f s hsec) ⟨y, n, fun _ => ⟨s y, hsec y⟩⟩ =
          fiberSPZero f s hsec y) ∧
      (∀ (M : Y → Type) [∀ y, AddCommMonoid (M y)]
          (φ : ∀ y : Y, Fiber f y → M y),
        (∀ y : Y, φ y ⟨s y, hsec y⟩ = 0) →
        ∃! Φ : FiberSP f s hsec → Σ y : Y, M y,
          (∀ (y : Y) (n : ℕ) (v : Fin n → Fiber f y),
            Φ (Quot.mk _ ⟨y, n, v⟩) = ⟨y, ∑ i : Fin n, φ y (v i)⟩) ∧
          (∀ y : Y, Φ (fiberSPZero f s hsec y) = ⟨y, 0⟩) ∧
          (∀ (y : Y) (x : Fiber f y), Φ (fiberSPSingle f s hsec y x) = ⟨y, φ y x⟩))) ∧
    -- Part 2: Disjoint basepoint F_+ gives infinitely many components (π_0 ≅ ℕ)
    (∀ (F : Type),
      ∃ deg : FiberSP (disjointBaseProj F) (disjointBaseSec F) (fun _ => rfl) → ℕ,
        deg (fiberSPZero (disjointBaseProj F) (disjointBaseSec F) (fun _ => rfl) ()) = 0 ∧
        (∀ (n : ℕ) (v : Fin n → Fiber (disjointBaseProj F) ()),
          deg (Quot.mk _ ⟨(), n, v⟩) =
            ∑ i : Fin n, match (v i).1 with | none => 0 | some _ => 1) ∧
        (∀ (n : ℕ) (v w : Fin n → Fiber (disjointBaseProj F) ()),
          (∀ i : Fin n, (v i).1 = none ↔ (w i).1 = none) →
          deg (Quot.mk _ ⟨(), n, v⟩) = deg (Quot.mk _ ⟨(), n, w⟩)) ∧
        (Nonempty F → ∀ k : ℕ, ∃ z, deg z = k)) ∧
    -- Part 3a: Zeroless abelian groups ↔ abelian groups (and canonical change-of-origin iso)
    (∀ (H : Type) (Z : ZerolessAbGroup H),
      (∀ y : H,
        (∀ a b c : H, Z.tern (Z.tern a y b) y c = Z.tern a y (Z.tern b y c)) ∧
        (∀ a b : H, Z.tern a y b = Z.tern b y a) ∧
        (∀ a : H, Z.tern a y y = a ∧ Z.tern y y a = a) ∧
        (∀ a : H, Z.tern a y (Z.tern y a y) = y ∧ Z.tern (Z.tern y a y) y a = y)) ∧
      (∀ y₁ y₂ : H,
        (∀ x : H, Z.tern (Z.tern x y₁ y₂) y₂ y₁ = x) ∧
        (∀ x : H, Z.tern (Z.tern x y₂ y₁) y₁ y₂ = x) ∧
        Z.tern y₁ y₁ y₂ = y₂ ∧
        (∀ a b : H,
          Z.tern (Z.tern a y₁ b) y₁ y₂ =
            Z.tern (Z.tern a y₁ y₂) y₂ (Z.tern b y₁ y₂)))) ∧
    (∀ (A : Type) [AddCommGroup A],
      (∀ x y : A, x - y + y = x) ∧
      (∀ x y z : A, x - y + z = z - y + x) ∧
      (∀ x y z t u : A, (x - y + z) - t + u = x - y + (z - t + u))) ∧
    -- Part 3b: Free zeroless abelian group structure, universal property, and
    -- equivalence with the reduced/pointed free abelian group on (F, f₀)
    (∀ (F : Type),
      ∃ Z : ZerolessAbGroup (FreeZerolessAb F),
        (∀ (H : Type) (ZH : ZerolessAbGroup H) (g : F → H),
          ∃! Φ : FreeZerolessAb F → H,
            (∀ a b c : FreeZerolessAb F,
              Φ (Z.tern a b c) = ZH.tern (Φ a) (Φ b) (Φ c)) ∧
            (∀ x : F, Φ (freeHeapPure x) = g x)) ∧
        (∀ (f₀ : F) (A : Type) [AddCommGroup A] (g : F → A),
          g f₀ = 0 →
          ∃! Ψ : FreeZerolessAb F → A,
            Ψ (freeHeapPure f₀) = 0 ∧
            (∀ a b : FreeZerolessAb F,
              Ψ (Z.tern a (freeHeapPure f₀) b) = Ψ a + Ψ b) ∧
            (∀ x : F, Ψ (freeHeapPure x) = g x) ∧
            (∀ (n : ℕ) (x : Fin (n + 1) → F) (y : Fin n → F),
              Ψ (Quot.mk _ ⟨n, x, y⟩) =
                (∑ i : Fin (n + 1), g (x i)) - (∑ j : Fin n, g (y j))))) := by
  sorry

end OMA.S_mo_195987
