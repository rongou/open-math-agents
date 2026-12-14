import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Defs

/-!
# Abutment Filtration of the Second Spectral Sequence of Hypercohomology (mo-178901)

Given a bounded-below cochain complex `K`, a Cartan-Eilenberg resolution `L` of `K`,
and an additive functor `T`, we formalize:
1. Deligne's decalage filtration `Dec(F)` on a filtered cochain complex `(C, F)`,
   its abutment reindexing `Dec(F)^p H^n(C) = F^{p+n} H^n(C)`, and its spectral
   sequence page shift `E_r^{p, n-p}(C, Dec F) -> E_{r+1}^{p+n, -p}(C, F)` for `r >= 1`.
2. For any first-quadrant bicomplex `A`, the equality between the decalage of the
   second (row) filtration on `Tot(A)` and the horizontal canonical truncation
   `tau_{<= k}^h A`, yielding the abutment filtration
   `''F^p H^n(Tot A) = Im(H^n(Tot(tau_{<= n-p}^h A)) -> H^n(Tot A))`.
3. For any Cartan-Eilenberg resolution `L` of `K` and additive functor `T`,
   both abutment filtrations on hypercohomology `H^n(Tot(T(L)))`:
   `'F^p` via the naive truncation `sigma_{>= p}^h L`, and
   `''F^p` via the canonical truncation `tau_{<= n-p}^h L`.
4. The explicit `E_2`-page identification `E_2^{p,q}(Tot(T(L)), ''F) ~= H^p(T(H_h^q(L)))`.
-/

namespace OMA.S_mo_178901

universe u

/-- A cochain complex of abelian groups concentrated in non-negative degrees. -/
structure CochainComplex where
  obj : ℕ → Type u
  inst : ∀ n : ℕ, AddCommGroup (obj n)
  d : ∀ n : ℕ, @AddMonoidHom (obj n) (obj (n + 1)) (inst n).toAddZero (inst (n + 1)).toAddZero
  d_comp_d : ∀ (n : ℕ) (x : obj n), d (n + 1) (d n x) = 0

instance (C : CochainComplex.{u}) (n : ℕ) : AddCommGroup (C.obj n) := C.inst n

/-- A morphism of cochain complexes. -/
structure CochainMap (C D : CochainComplex.{u}) where
  f : ∀ n : ℕ, C.obj n →+ D.obj n
  comm : ∀ (n : ℕ) (x : C.obj n), f (n + 1) (C.d n x) = D.d n (f n x)

/-- Cocycle predicate in degree `n`. -/
def IsCocycle (C : CochainComplex.{u}) (n : ℕ) (x : C.obj n) : Prop :=
  C.d n x = 0

/-- Coboundary predicate in degree `n`. -/
def IsCoboundary (C : CochainComplex.{u}) : (n : ℕ) → C.obj n → Prop
  | 0, x => x = 0
  | n + 1, x => ∃ y : C.obj n, C.d n y = x

/-- Subtype of `n`-cocycles of `C`. -/
def Cocycle (C : CochainComplex.{u}) (n : ℕ) : Type u :=
  { x : C.obj n // IsCocycle C n x }

/-- Two `n`-cocycles are cohomologous when their difference is a coboundary. -/
def Cohomologous (C : CochainComplex.{u}) (n : ℕ) (x y : Cocycle C n) : Prop :=
  IsCoboundary C n (x.val - y.val)

/-- The `n`-th cohomology group of `C`, defined as the quotient of cocycles by coboundaries. -/
def Cohomology (C : CochainComplex.{u}) (n : ℕ) : Type u :=
  Quot (Cohomologous C n)

/-- Canonical projection from `n`-cocycles to `n`-th cohomology. -/
def cohomologyMk (C : CochainComplex.{u}) (n : ℕ) (x : Cocycle C n) : Cohomology C n :=
  Quot.mk (Cohomologous C n) x

instance (C : CochainComplex.{u}) (n : ℕ) : Zero (Cohomology C n) where
  zero := cohomologyMk C n ⟨0, map_zero (C.d n)⟩

instance (C : CochainComplex.{u}) (n : ℕ) : Add (Cohomology C n) where
  add :=
    Quot.lift
      (fun x =>
        Quot.lift
          (fun y => cohomologyMk C n ⟨x.val + y.val, by
            change C.d n (x.val + y.val) = 0
            rw [map_add, x.property, y.property, add_zero]⟩)
          (fun y₁ y₂ h => Quot.sound (by
            have hsub : (x.val + y₁.val) - (x.val + y₂.val) = y₁.val - y₂.val := by
              rw [sub_eq_add_neg, neg_add_rev, add_comm (-y₂.val), ← add_assoc,
                add_assoc x.val, add_comm y₁.val (-x.val), ← add_assoc, add_neg_cancel,
                zero_add, ← sub_eq_add_neg]
            change IsCoboundary C n ((x.val + y₁.val) - (x.val + y₂.val))
            rw [hsub]; exact h)))
      (fun x₁ x₂ h => by
        funext b
        refine Quot.inductionOn b (fun y => Quot.sound (by
          have hsub : (x₁.val + y.val) - (x₂.val + y.val) = x₁.val - x₂.val := by
            rw [sub_eq_add_neg, neg_add_rev, ← add_assoc, add_assoc x₁.val,
              add_neg_cancel, add_zero, ← sub_eq_add_neg]
          change IsCoboundary C n ((x₁.val + y.val) - (x₂.val + y.val))
          rw [hsub]; exact h)))

instance (C : CochainComplex.{u}) (n : ℕ) : Neg (Cohomology C n) where
  neg :=
    Quot.lift
      (fun x => cohomologyMk C n ⟨-x.val, by
        change C.d n (-x.val) = 0
        rw [map_neg, x.property, neg_zero]⟩)
      (fun x y h => Quot.sound (by
        have hsub : (-x.val) - (-y.val) = -(x.val - y.val) := by
          rw [neg_sub, sub_neg_eq_add, sub_eq_add_neg, add_comm]
        change IsCoboundary C n ((-x.val) - (-y.val))
        rw [hsub]
        cases n with
        | zero =>
          change -(x.val - y.val) = 0
          have hxy : x.val - y.val = 0 := h
          rw [hxy, neg_zero]
        | succ m =>
          rcases h with ⟨w, hw⟩
          exact ⟨-w, by rw [map_neg, hw]⟩))

instance (C : CochainComplex.{u}) (n : ℕ) : AddCommGroup (Cohomology C n) where
  add_assoc a b c := by
    refine Quot.inductionOn a (fun x => Quot.inductionOn b (fun y => Quot.inductionOn c (fun z => ?_)))
    exact congrArg (cohomologyMk C n) (Subtype.ext (add_assoc x.val y.val z.val))
  zero_add a := by
    refine Quot.inductionOn a (fun x => ?_)
    exact congrArg (cohomologyMk C n) (Subtype.ext (zero_add x.val))
  add_zero a := by
    refine Quot.inductionOn a (fun x => ?_)
    exact congrArg (cohomologyMk C n) (Subtype.ext (add_zero x.val))
  add_comm a b := by
    refine Quot.inductionOn a (fun x => Quot.inductionOn b (fun y => ?_))
    exact congrArg (cohomologyMk C n) (Subtype.ext (add_comm x.val y.val))
  neg_add_cancel a := by
    refine Quot.inductionOn a (fun x => ?_)
    exact congrArg (cohomologyMk C n) (Subtype.ext (neg_add_cancel x.val))
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Induced homomorphism on cohomology for a cochain map. -/
def cohomologyMap {C D : CochainComplex.{u}} (φ : CochainMap C D) (n : ℕ) :
    Cohomology C n →+ Cohomology D n where
  toFun :=
    Quot.lift
      (fun x => cohomologyMk D n ⟨φ.f n x.val, by
        change D.d n (φ.f n x.val) = 0
        rw [← φ.comm, x.property, map_zero]⟩)
      (fun x y h => Quot.sound (by
        cases n with
        | zero =>
          change φ.f 0 x.val - φ.f 0 y.val = 0
          rw [← map_sub, h, map_zero]
        | succ m =>
          rcases h with ⟨w, hw⟩
          refine ⟨φ.f m w, ?_⟩
          rw [← φ.comm, hw, map_sub]))
  map_zero' := congrArg (cohomologyMk D n) (Subtype.ext (map_zero (φ.f n)))
  map_add' a b := by
    refine Quot.inductionOn a (fun x => Quot.inductionOn b (fun y => ?_))
    exact congrArg (cohomologyMk D n) (Subtype.ext (map_add (φ.f n) x.val y.val))

/-- A decreasing filtration on a cochain complex. -/
structure CochainFiltration (C : CochainComplex.{u}) where
  mem : ℤ → ∀ n : ℕ, C.obj n → Prop
  zero_mem : ∀ (p : ℤ) (n : ℕ), mem p n 0
  add_mem : ∀ {p : ℤ} {n : ℕ} {x y : C.obj n}, mem p n x → mem p n y → mem p n (x + y)
  neg_mem : ∀ {p : ℤ} {n : ℕ} {x : C.obj n}, mem p n x → mem p n (-x)
  antitone : ∀ {p q : ℤ} {n : ℕ} {x : C.obj n}, p ≤ q → mem q n x → mem p n x
  d_mem : ∀ {p : ℤ} {n : ℕ} {x : C.obj n}, mem p n x → mem p (n + 1) (C.d n x)

/-- The abutment filtration `F^p H^n(C)` induced on cohomology. -/
def abutmentFiltration (C : CochainComplex.{u}) (F : CochainFiltration C)
    (p : ℤ) (n : ℕ) (c : Cohomology C n) : Prop :=
  ∃ z : Cocycle C n, F.mem p n z.val ∧ cohomologyMk C n z = c

/-- Deligne's decalage filtration `Dec(F)^p C^n = { x in F^{p+n} C^n | dx in F^{p+n+1} C^{n+1} }`. -/
def decFiltration (C : CochainComplex.{u}) (F : CochainFiltration C) : CochainFiltration C where
  mem p n x := F.mem (p + (n : ℤ)) n x ∧ F.mem (p + (n : ℤ) + 1) (n + 1) (C.d n x)
  zero_mem p n := ⟨F.zero_mem _ n, by rw [map_zero]; exact F.zero_mem _ (n + 1)⟩
  add_mem hx hy := ⟨F.add_mem hx.1 hy.1, by rw [map_add]; exact F.add_mem hx.2 hy.2⟩
  neg_mem hx := ⟨F.neg_mem hx.1, by rw [map_neg]; exact F.neg_mem hx.2⟩
  antitone hpq hx :=
    ⟨F.antitone (Int.add_le_add_right hpq _) hx.1,
     F.antitone (Int.add_le_add_right (Int.add_le_add_right hpq _) 1) hx.2⟩
  d_mem {p n _} hx :=
    ⟨by
      have hidx : p + ((n + 1 : ℕ) : ℤ) = p + (n : ℤ) + 1 := by omega
      rw [hidx]; exact hx.2,
     by rw [C.d_comp_d]; exact F.zero_mem _ (n + 2)⟩

/-- Spectral sequence `r`-cocycles `Z_r^{p, n-p}(C, F)`. -/
def IsSpectralCycle (C : CochainComplex.{u}) (F : CochainFiltration C)
    (r : ℕ) (p : ℤ) (n : ℕ) (x : C.obj n) : Prop :=
  F.mem p n x ∧ F.mem (p + (r : ℤ)) (n + 1) (C.d n x)

/-- Spectral sequence `r`-coboundaries `B_r^{p, n-p}(C, F)`. -/
def IsSpectralBoundary (C : CochainComplex.{u}) (F : CochainFiltration C)
    (r : ℕ) (p : ℤ) : (n : ℕ) → C.obj n → Prop
  | 0, x => F.mem (p + 1) 0 x
  | n + 1, x =>
    ∃ (y : C.obj (n + 1)) (w : C.obj n),
      F.mem (p + 1) (n + 1) y ∧ F.mem (p - (r : ℤ) + 1) n w ∧ x = y + C.d n w

/-- Subtype of `r`-cocycles `Z_r^{p, n-p}(C, F)`. -/
def SpectralCycle (C : CochainComplex.{u}) (F : CochainFiltration C)
    (r : ℕ) (p : ℤ) (n : ℕ) : Type u :=
  { x : C.obj n // IsSpectralCycle C F r p n x }

/-- Equivalence relation defining the `E_r^{p, n-p}` page of the spectral sequence. -/
def SpectralRel (C : CochainComplex.{u}) (F : CochainFiltration C)
    (r : ℕ) (p : ℤ) (n : ℕ) (x y : SpectralCycle C F r p n) : Prop :=
  IsSpectralBoundary C F r p n (x.val - y.val)

/-- The `E_r^{p, n-p}(C, F)` page of the spectral sequence of a filtered complex. -/
def SpectralPage (C : CochainComplex.{u}) (F : CochainFiltration C)
    (r : ℕ) (p : ℤ) (n : ℕ) : Type u :=
  Quot (SpectralRel C F r p n)

/-- Canonical projection from `Z_r^{p, n-p}` to `E_r^{p, n-p}`. -/
def spectralMk (C : CochainComplex.{u}) (F : CochainFiltration C)
    (r : ℕ) (p : ℤ) (n : ℕ) (x : SpectralCycle C F r p n) : SpectralPage C F r p n :=
  Quot.mk (SpectralRel C F r p n) x

instance (C : CochainComplex.{u}) (F : CochainFiltration C) (r : ℕ) (p : ℤ) (n : ℕ) :
    Zero (SpectralPage C F r p n) where
  zero := spectralMk C F r p n ⟨0, ⟨F.zero_mem p n, by rw [map_zero]; exact F.zero_mem _ (n + 1)⟩⟩

instance (C : CochainComplex.{u}) (F : CochainFiltration C) (r : ℕ) (p : ℤ) (n : ℕ) :
    Add (SpectralPage C F r p n) where
  add :=
    Quot.lift
      (fun x =>
        Quot.lift
          (fun y => spectralMk C F r p n ⟨x.val + y.val,
            ⟨F.add_mem x.property.1 y.property.1, by
              rw [map_add]; exact F.add_mem x.property.2 y.property.2⟩⟩)
          (fun y₁ y₂ h => Quot.sound (by
            have hsub : (x.val + y₁.val) - (x.val + y₂.val) = y₁.val - y₂.val := by
              rw [sub_eq_add_neg, neg_add_rev, add_comm (-y₂.val), ← add_assoc,
                add_assoc x.val, add_comm y₁.val (-x.val), ← add_assoc, add_neg_cancel,
                zero_add, ← sub_eq_add_neg]
            change IsSpectralBoundary C F r p n ((x.val + y₁.val) - (x.val + y₂.val))
            rw [hsub]; exact h)))
      (fun x₁ x₂ h => by
        funext b
        refine Quot.inductionOn b (fun y => Quot.sound (by
          have hsub : (x₁.val + y.val) - (x₂.val + y.val) = x₁.val - x₂.val := by
            rw [sub_eq_add_neg, neg_add_rev, ← add_assoc, add_assoc x₁.val,
              add_neg_cancel, add_zero, ← sub_eq_add_neg]
          change IsSpectralBoundary C F r p n ((x₁.val + y.val) - (x₂.val + y.val))
          rw [hsub]; exact h)))

instance (C : CochainComplex.{u}) (F : CochainFiltration C) (r : ℕ) (p : ℤ) (n : ℕ) :
    Neg (SpectralPage C F r p n) where
  neg :=
    Quot.lift
      (fun x => spectralMk C F r p n ⟨-x.val,
        ⟨F.neg_mem x.property.1, by rw [map_neg]; exact F.neg_mem x.property.2⟩⟩)
      (fun x y h => Quot.sound (by
        have hsub : (-x.val) - (-y.val) = -(x.val - y.val) := by
          rw [neg_sub, sub_neg_eq_add, sub_eq_add_neg, add_comm]
        change IsSpectralBoundary C F r p n ((-x.val) - (-y.val))
        rw [hsub]
        cases n with
        | zero => exact F.neg_mem h
        | succ m =>
          rcases h with ⟨a, w, ha, hw, heq⟩
          refine ⟨-a, -w, F.neg_mem ha, F.neg_mem hw, ?_⟩
          rw [heq, neg_add, map_neg]))

instance (C : CochainComplex.{u}) (F : CochainFiltration C) (r : ℕ) (p : ℤ) (n : ℕ) :
    AddCommGroup (SpectralPage C F r p n) where
  add_assoc a b c := by
    refine Quot.inductionOn a (fun x => Quot.inductionOn b (fun y => Quot.inductionOn c (fun z => ?_)))
    exact congrArg (spectralMk C F r p n) (Subtype.ext (add_assoc x.val y.val z.val))
  zero_add a := by
    refine Quot.inductionOn a (fun x => ?_)
    exact congrArg (spectralMk C F r p n) (Subtype.ext (zero_add x.val))
  add_zero a := by
    refine Quot.inductionOn a (fun x => ?_)
    exact congrArg (spectralMk C F r p n) (Subtype.ext (add_zero x.val))
  add_comm a b := by
    refine Quot.inductionOn a (fun x => Quot.inductionOn b (fun y => ?_))
    exact congrArg (spectralMk C F r p n) (Subtype.ext (add_comm x.val y.val))
  neg_add_cancel a := by
    refine Quot.inductionOn a (fun x => ?_)
    exact congrArg (spectralMk C F r p n) (Subtype.ext (neg_add_cancel x.val))
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Deligne's canonical page-shift homomorphism
`E_r^{p, n-p}(C, Dec F) -> E_{r+1}^{p+n, -p}(C, F)` for `r >= 1`. -/
def decSpectralPageMap (C : CochainComplex.{u}) (F : CochainFiltration C)
    (r : ℕ) (_hr : 1 ≤ r) (p : ℤ) (n : ℕ) :
    SpectralPage C (decFiltration C F) r p n →+ SpectralPage C F (r + 1) (p + (n : ℤ)) n where
  toFun :=
    Quot.lift
      (fun x => spectralMk C F (r + 1) (p + (n : ℤ)) n ⟨x.val,
        ⟨x.property.1.1, by
          have hidx : (p + (n : ℤ)) + ((r + 1 : ℕ) : ℤ) = (p + (r : ℤ)) + ((n + 1 : ℕ) : ℤ) := by omega
          rw [hidx]; exact x.property.2.1⟩⟩)
      (fun x y h => Quot.sound (by
        cases n with
        | zero =>
          change F.mem (p + (0 : ℕ) + 1) 0 (x.val - y.val)
          have hidx : p + (0 : ℕ) + 1 = (p + 1) + (0 : ℕ) := by omega
          rw [hidx]; exact h.1
        | succ m =>
          rcases h with ⟨a, w, ha, hw, heq⟩
          refine ⟨a, w, ?_, ?_, heq⟩
          · have hidx : p + ((m + 1 : ℕ) : ℤ) + 1 = (p + 1) + ((m + 1 : ℕ) : ℤ) := by omega
            rw [hidx]; exact ha.1
          · have hidx : p + ((m + 1 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ) + 1 =
                (p - (r : ℤ) + 1) + (m : ℤ) := by omega
            rw [hidx]; exact hw.1))
  map_zero' := rfl
  map_add' a b := by
    refine Quot.inductionOn a (fun _ => Quot.inductionOn b (fun _ => rfl))

/-- Sign multiplication `(-1)^i * x` in an abelian group. -/
def negPow (i : ℕ) {G : Type u} [AddCommGroup G] (x : G) : G :=
  if i % 2 = 0 then x else -x

/-- A first-quadrant bicomplex of abelian groups with commuting differentials `dh` and `dv`. -/
structure Bicomplex where
  obj : ℕ → ℕ → Type u
  inst : ∀ i j : ℕ, AddCommGroup (obj i j)
  dh : ∀ i j : ℕ, @AddMonoidHom (obj i j) (obj (i + 1) j)
    (inst i j).toAddZero (inst (i + 1) j).toAddZero
  dv : ∀ i j : ℕ, @AddMonoidHom (obj i j) (obj i (j + 1))
    (inst i j).toAddZero (inst i (j + 1)).toAddZero
  dh_dh : ∀ (i j : ℕ) (x : obj i j), dh (i + 1) j (dh i j x) = 0
  dv_dv : ∀ (i j : ℕ) (x : obj i j), dv i (j + 1) (dv i j x) = 0
  dh_dv : ∀ (i j : ℕ) (x : obj i j), dh i (j + 1) (dv i j x) = dv (i + 1) j (dh i j x)

instance (A : Bicomplex.{u}) (i j : ℕ) : AddCommGroup (A.obj i j) := A.inst i j

/-- A morphism of first-quadrant bicomplexes. -/
structure BicomplexMap (A B : Bicomplex.{u}) where
  f : ∀ i j : ℕ, A.obj i j →+ B.obj i j
  comm_h : ∀ (i j : ℕ) (x : A.obj i j), f (i + 1) j (A.dh i j x) = B.dh i j (f i j x)
  comm_v : ∀ (i j : ℕ) (x : A.obj i j), f i (j + 1) (A.dv i j x) = B.dv i j (f i j x)

/-- Degree-`n` objects of the total complex `Tot(A)`. -/
def TotObj (A : Bicomplex.{u}) (n : ℕ) : Type u :=
  ∀ (i j : ℕ), i + j = n → A.obj i j

instance (A : Bicomplex.{u}) (n : ℕ) : Zero (TotObj A n) where
  zero := fun _ _ _ => 0

instance (A : Bicomplex.{u}) (n : ℕ) : Add (TotObj A n) where
  add x y := fun i j h => x i j h + y i j h

instance (A : Bicomplex.{u}) (n : ℕ) : Neg (TotObj A n) where
  neg x := fun i j h => -x i j h

instance (A : Bicomplex.{u}) (n : ℕ) : Sub (TotObj A n) where
  sub x y := fun i j h => x i j h - y i j h

instance (A : Bicomplex.{u}) (n : ℕ) : AddCommGroup (TotObj A n) where
  sub_eq_add_neg x y := funext fun i => funext fun j => funext fun h => sub_eq_add_neg (x i j h) (y i j h)
  add_assoc x y z := funext fun i => funext fun j => funext fun h => add_assoc (x i j h) (y i j h) (z i j h)
  zero_add x := funext fun i => funext fun j => funext fun h => zero_add (x i j h)
  add_zero x := funext fun i => funext fun j => funext fun h => add_zero (x i j h)
  add_comm x y := funext fun i => funext fun j => funext fun h => add_comm (x i j h) (y i j h)
  neg_add_cancel x := funext fun i => funext fun j => funext fun h => neg_add_cancel (x i j h)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Total differential `d_Tot : Tot^n(A) -> Tot^{n+1}(A)` with Koszul sign `(-1)^i` on `dv`. -/
def totDiff (A : Bicomplex.{u}) (n : ℕ) : TotObj A n →+ TotObj A (n + 1) where
  toFun x i j h :=
    match i, j, h with
    | 0, 0, h => absurd h (by omega)
    | 0, j + 1, h => A.dv 0 j (x 0 j (by omega))
    | i + 1, 0, h => A.dh i 0 (x i 0 (by omega))
    | i + 1, j + 1, h =>
      A.dh i (j + 1) (x i (j + 1) (by omega)) +
        negPow (i + 1) (A.dv (i + 1) j (x (i + 1) j (by omega)))
  map_zero' := by
    funext i j h
    match i, j, h with
    | 0, 0, h => exact absurd h (by omega)
    | 0, j + 1, _ => exact map_zero (A.dv 0 j)
    | i + 1, 0, _ => exact map_zero (A.dh i 0)
    | i + 1, j + 1, _ =>
      show A.dh i (j + 1) 0 + negPow (i + 1) (A.dv (i + 1) j 0) = 0
      rw [map_zero, map_zero, zero_add]
      unfold negPow
      split_ifs
      · rfl
      · exact neg_zero
  map_add' x y := by
    funext i j h
    match i, j, h with
    | 0, 0, h => exact absurd h (by omega)
    | 0, j + 1, _ => exact map_add (A.dv 0 j) _ _
    | i + 1, 0, _ => exact map_add (A.dh i 0) _ _
    | i + 1, j + 1, _ =>
      show A.dh i (j + 1) (x i (j + 1) _ + y i (j + 1) _) +
          negPow (i + 1) (A.dv (i + 1) j (x (i + 1) j _ + y (i + 1) j _)) =
        (A.dh i (j + 1) (x i (j + 1) _) + negPow (i + 1) (A.dv (i + 1) j (x (i + 1) j _))) +
        (A.dh i (j + 1) (y i (j + 1) _) + negPow (i + 1) (A.dv (i + 1) j (y (i + 1) j _)))
      rw [map_add, map_add]
      have hnp : ∀ (a b : A.obj (i + 1) (j + 1)),
          negPow (i + 1) (a + b) = negPow (i + 1) a + negPow (i + 1) b := by
        intro a b; unfold negPow; split_ifs
        · rfl
        · exact neg_add a b
      rw [hnp]
      rw [add_assoc, ← add_assoc (A.dh i (j + 1) (y i (j + 1) _)),
        add_comm (A.dh i (j + 1) (y i (j + 1) _)), add_assoc, ← add_assoc]

/-- The total cochain complex `Tot(A)` of a first-quadrant bicomplex `A`. -/
def totalComplex (A : Bicomplex.{u}) : CochainComplex.{u} where
  obj := TotObj A
  inst _ := inferInstance
  d := totDiff A
  d_comp_d n x := by
    funext i j h
    have hnp_dv : ∀ (k : ℕ) {G H : Type u} [AddCommGroup G] [AddCommGroup H]
        (f : G →+ H) (a : G), f (negPow k a) = negPow k (f a) := by
      intro k G H _ _ f a; unfold negPow; split_ifs
      · rfl
      · exact map_neg f a
    have hnp_cancel : ∀ (k : ℕ) {G : Type u} [AddCommGroup G] (a : G),
        negPow k a + negPow (k + 1) a = 0 := by
      intro k G _ a; unfold negPow
      by_cases h1 : k % 2 = 0
      · have h2 : ¬((k + 1) % 2 = 0) := by omega
        simp only [h1, h2, ↓reduceIte]; exact add_neg_cancel a
      · have h2 : (k + 1) % 2 = 0 := by omega
        simp only [h1, h2, ↓reduceIte]; exact neg_add_cancel a
    have hnp_zero : ∀ (k : ℕ) {G : Type u} [AddCommGroup G], negPow k (0 : G) = 0 := by
      intro k G _; unfold negPow; split_ifs
      · rfl
      · exact neg_zero
    match i, j, h with
    | 0, 0, h => exact absurd h (by omega)
    | 0, 1, h => exact absurd h (by omega)
    | 0, j + 2, _ => exact A.dv_dv 0 j _
    | 1, 0, h => exact absurd h (by omega)
    | 1, 1, _ =>
      change A.dh 0 1 (A.dv 0 0 _) + negPow 1 (A.dv 1 0 (A.dh 0 0 _)) = 0
      rw [A.dh_dv 0 0]
      exact hnp_cancel 0 _
    | 1, j + 2, _ =>
      change A.dh 0 (j + 2) (A.dv 0 (j + 1) _) +
        negPow 1 (A.dv 1 (j + 1) (A.dh 0 (j + 1) _ + negPow 1 (A.dv 1 j _))) = 0
      rw [map_add, hnp_dv, A.dv_dv 1 j, hnp_zero, add_zero, A.dh_dv 0 (j + 1)]
      exact hnp_cancel 0 _
    | i + 2, 0, _ => exact A.dh_dh i 0 _
    | i + 2, 1, _ =>
      change A.dh (i + 1) 1 (A.dh i 1 _ + negPow (i + 1) (A.dv (i + 1) 0 _)) +
        negPow (i + 2) (A.dv (i + 2) 0 (A.dh (i + 1) 0 _)) = 0
      rw [map_add, A.dh_dh i 1, zero_add, hnp_dv, A.dh_dv (i + 1) 0]
      exact hnp_cancel (i + 1) _
    | i + 2, j + 2, _ =>
      change A.dh (i + 1) (j + 2) (A.dh i (j + 2) _ + negPow (i + 1) (A.dv (i + 1) (j + 1) _)) +
        negPow (i + 2) (A.dv (i + 2) (j + 1) (A.dh (i + 1) (j + 1) _ + negPow (i + 2) (A.dv (i + 2) j _))) = 0
      rw [map_add, A.dh_dh i (j + 2), zero_add, hnp_dv, A.dh_dv (i + 1) (j + 1),
        map_add, hnp_dv, A.dv_dv (i + 2) j, hnp_zero, add_zero]
      exact hnp_cancel (i + 1) _

/-- Induced cochain map `Tot(A) -> Tot(B)` from a morphism of bicomplexes. -/
def totalComplexMap {A B : Bicomplex.{u}} (φ : BicomplexMap A B) :
    CochainMap (totalComplex A) (totalComplex B) where
  f n :=
    { toFun := fun x i j h => φ.f i j (x i j h)
      map_zero' := funext fun i => funext fun j => funext fun _ => map_zero (φ.f i j)
      map_add' := fun x y => funext fun i => funext fun j => funext fun h =>
        map_add (φ.f i j) (x i j h) (y i j h) }
  comm n x := by
    funext i j h
    match i, j, h with
    | 0, 0, h => exact absurd h (by omega)
    | 0, j + 1, _ => exact φ.comm_v 0 j _
    | i + 1, 0, _ => exact φ.comm_h i 0 _
    | i + 1, j + 1, _ =>
      show φ.f (i + 1) (j + 1) (A.dh i (j + 1) _ + negPow (i + 1) (A.dv (i + 1) j _)) =
        B.dh i (j + 1) (φ.f i (j + 1) _) + negPow (i + 1) (B.dv (i + 1) j (φ.f (i + 1) j _))
      rw [map_add, φ.comm_h, ← φ.comm_v]
      congr 1
      unfold negPow
      split_ifs
      · rfl
      · exact map_neg (φ.f (i + 1) (j + 1)) _

/-- First (column) filtration `'F^p Tot^n(A)`: components with `i < p` vanish. -/
def firstFiltration (A : Bicomplex.{u}) : CochainFiltration (totalComplex A) where
  mem p n x := ∀ (i j : ℕ) (h : i + j = n), (i : ℤ) < p → x i j h = 0
  zero_mem _ _ _ _ _ _ := rfl
  add_mem {_ _ x y} hx hy i j h hi := by
    show x i j h + y i j h = 0
    rw [hx i j h hi, hy i j h hi, add_zero]
  neg_mem {_ _ x} hx i j h hi := by
    show -x i j h = 0
    rw [hx i j h hi, neg_zero]
  antitone hpq hx i j h hi := hx i j h (Int.lt_of_lt_of_le hi hpq)
  d_mem {p n x} hx i j h hi := by
    match i, j, h with
    | 0, 0, h => exact absurd h (by omega)
    | 0, j + 1, _ =>
      show A.dv 0 j (x 0 j _) = 0
      rw [hx 0 j _ hi, map_zero]
    | i + 1, 0, _ =>
      show A.dh i 0 (x i 0 _) = 0
      rw [hx i 0 _ (by omega), map_zero]
    | i + 1, j + 1, _ =>
      show A.dh i (j + 1) (x i (j + 1) _) + negPow (i + 1) (A.dv (i + 1) j (x (i + 1) j _)) = 0
      rw [hx i (j + 1) _ (by omega), map_zero, zero_add, hx (i + 1) j _ hi, map_zero]
      unfold negPow; split_ifs
      · rfl
      · exact neg_zero

/-- Second (row) filtration `''F^p Tot^n(A)`: components with `j < p` vanish. -/
def secondFiltration (A : Bicomplex.{u}) : CochainFiltration (totalComplex A) where
  mem p n x := ∀ (i j : ℕ) (h : i + j = n), (j : ℤ) < p → x i j h = 0
  zero_mem _ _ _ _ _ _ := rfl
  add_mem {_ _ x y} hx hy i j h hj := by
    show x i j h + y i j h = 0
    rw [hx i j h hj, hy i j h hj, add_zero]
  neg_mem {_ _ x} hx i j h hj := by
    show -x i j h = 0
    rw [hx i j h hj, neg_zero]
  antitone hpq hx i j h hj := hx i j h (Int.lt_of_lt_of_le hj hpq)
  d_mem {p n x} hx i j h hj := by
    match i, j, h with
    | 0, 0, h => exact absurd h (by omega)
    | 0, j + 1, _ =>
      show A.dv 0 j (x 0 j _) = 0
      rw [hx 0 j _ (by omega), map_zero]
    | i + 1, 0, _ =>
      show A.dh i 0 (x i 0 _) = 0
      rw [hx i 0 _ hj, map_zero]
    | i + 1, j + 1, _ =>
      show A.dh i (j + 1) (x i (j + 1) _) + negPow (i + 1) (A.dv (i + 1) j (x (i + 1) j _)) = 0
      rw [hx i (j + 1) _ hj, map_zero, zero_add, hx (i + 1) j _ (by omega), map_zero]
      unfold negPow; split_ifs
      · rfl
      · exact neg_zero

/-- Objects of the horizontal naive truncation `sigma_{>= p}^h A`. -/
def NaiveTruncObj (A : Bicomplex.{u}) (p : ℤ) (i j : ℕ) : Type u :=
  { x : A.obj i j // (i : ℤ) < p → x = 0 }

instance (A : Bicomplex.{u}) (p : ℤ) (i j : ℕ) : Zero (NaiveTruncObj A p i j) where
  zero := ⟨0, fun _ => rfl⟩

instance (A : Bicomplex.{u}) (p : ℤ) (i j : ℕ) : Add (NaiveTruncObj A p i j) where
  add x y := ⟨x.val + y.val, fun h => by rw [x.property h, y.property h, add_zero]⟩

instance (A : Bicomplex.{u}) (p : ℤ) (i j : ℕ) : Neg (NaiveTruncObj A p i j) where
  neg x := ⟨-x.val, fun h => by rw [x.property h, neg_zero]⟩

instance (A : Bicomplex.{u}) (p : ℤ) (i j : ℕ) : AddCommGroup (NaiveTruncObj A p i j) where
  add_assoc x y z := Subtype.ext (add_assoc x.val y.val z.val)
  zero_add x := Subtype.ext (zero_add x.val)
  add_zero x := Subtype.ext (add_zero x.val)
  add_comm x y := Subtype.ext (add_comm x.val y.val)
  neg_add_cancel x := Subtype.ext (neg_add_cancel x.val)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Horizontal naive truncation `sigma_{>= p}^h A` of a bicomplex `A`. -/
def naiveTruncBicomplex (A : Bicomplex.{u}) (p : ℤ) : Bicomplex.{u} where
  obj := NaiveTruncObj A p
  inst _ _ := inferInstance
  dh i j :=
    { toFun := fun x => ⟨A.dh i j x.val, fun h => by rw [x.property (by omega), map_zero]⟩
      map_zero' := Subtype.ext (map_zero (A.dh i j))
      map_add' := fun x y => Subtype.ext (map_add (A.dh i j) x.val y.val) }
  dv i j :=
    { toFun := fun x => ⟨A.dv i j x.val, fun h => by rw [x.property h, map_zero]⟩
      map_zero' := Subtype.ext (map_zero (A.dv i j))
      map_add' := fun x y => Subtype.ext (map_add (A.dv i j) x.val y.val) }
  dh_dh i j x := Subtype.ext (A.dh_dh i j x.val)
  dv_dv i j x := Subtype.ext (A.dv_dv i j x.val)
  dh_dv i j x := Subtype.ext (A.dh_dv i j x.val)

/-- Canonical inclusion `sigma_{>= p}^h A -> A`. -/
def naiveTruncIncl (A : Bicomplex.{u}) (p : ℤ) :
    BicomplexMap (naiveTruncBicomplex A p) A where
  f _ _ :=
    { toFun := Subtype.val
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  comm_h _ _ _ := rfl
  comm_v _ _ _ := rfl

/-- Objects of the horizontal canonical truncation `tau_{<= k}^h A`. -/
def CanonTruncObj (A : Bicomplex.{u}) (k : ℤ) (i j : ℕ) : Type u :=
  { x : A.obj i j // ((i : ℤ) = k → A.dh i j x = 0) ∧ (k < (i : ℤ) → x = 0) }

instance (A : Bicomplex.{u}) (k : ℤ) (i j : ℕ) : Zero (CanonTruncObj A k i j) where
  zero := ⟨0, ⟨fun _ => map_zero (A.dh i j), fun _ => rfl⟩⟩

instance (A : Bicomplex.{u}) (k : ℤ) (i j : ℕ) : Add (CanonTruncObj A k i j) where
  add x y := ⟨x.val + y.val,
    ⟨fun h => by rw [map_add, x.property.1 h, y.property.1 h, add_zero],
     fun h => by rw [x.property.2 h, y.property.2 h, add_zero]⟩⟩

instance (A : Bicomplex.{u}) (k : ℤ) (i j : ℕ) : Neg (CanonTruncObj A k i j) where
  neg x := ⟨-x.val,
    ⟨fun h => by rw [map_neg, x.property.1 h, neg_zero],
     fun h => by rw [x.property.2 h, neg_zero]⟩⟩

instance (A : Bicomplex.{u}) (k : ℤ) (i j : ℕ) : AddCommGroup (CanonTruncObj A k i j) where
  add_assoc x y z := Subtype.ext (add_assoc x.val y.val z.val)
  zero_add x := Subtype.ext (zero_add x.val)
  add_zero x := Subtype.ext (add_zero x.val)
  add_comm x y := Subtype.ext (add_comm x.val y.val)
  neg_add_cancel x := Subtype.ext (neg_add_cancel x.val)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Horizontal canonical truncation `tau_{<= k}^h A` of a bicomplex `A`. -/
def canonTruncBicomplex (A : Bicomplex.{u}) (k : ℤ) : Bicomplex.{u} where
  obj := CanonTruncObj A k
  inst _ _ := inferInstance
  dh i j :=
    { toFun := fun x => ⟨A.dh i j x.val,
        ⟨fun _ => A.dh_dh i j x.val,
         fun h => by
           by_cases heq : (i : ℤ) = k
           · exact x.property.1 heq
           · rw [x.property.2 (by omega), map_zero]⟩⟩
      map_zero' := Subtype.ext (map_zero (A.dh i j))
      map_add' := fun x y => Subtype.ext (map_add (A.dh i j) x.val y.val) }
  dv i j :=
    { toFun := fun x => ⟨A.dv i j x.val,
        ⟨fun h => by rw [A.dh_dv, x.property.1 h, map_zero],
         fun h => by rw [x.property.2 h, map_zero]⟩⟩
      map_zero' := Subtype.ext (map_zero (A.dv i j))
      map_add' := fun x y => Subtype.ext (map_add (A.dv i j) x.val y.val) }
  dh_dh i j x := Subtype.ext (A.dh_dh i j x.val)
  dv_dv i j x := Subtype.ext (A.dv_dv i j x.val)
  dh_dv i j x := Subtype.ext (A.dh_dv i j x.val)

/-- Canonical inclusion `tau_{<= k}^h A -> A`. -/
def canonTruncIncl (A : Bicomplex.{u}) (k : ℤ) :
    BicomplexMap (canonTruncBicomplex A k) A where
  f _ _ :=
    { toFun := Subtype.val
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  comm_h _ _ _ := rfl
  comm_v _ _ _ := rfl

/-- Pointwise sum of two group homomorphisms. -/
def addHom {G H : Type u} [AddCommGroup G] [AddCommGroup H] (f g : G →+ H) : G →+ H where
  toFun x := f x + g x
  map_zero' := by rw [map_zero, map_zero, add_zero]
  map_add' x y := by
    rw [map_add, map_add, add_assoc, ← add_assoc (f y), add_comm (f y) (g x), add_assoc, ← add_assoc]

/-- An additive functor on abelian groups. -/
structure AdditiveFunctor where
  obj : ∀ (G : Type u) [AddCommGroup G], Type u
  inst : ∀ (G : Type u) [AddCommGroup G], AddCommGroup (obj G)
  map : ∀ {G H : Type u} [AddCommGroup G] [AddCommGroup H],
    (G →+ H) → @AddMonoidHom (obj G) (obj H) (inst G).toAddZero (inst H).toAddZero
  map_id : ∀ {G : Type u} [AddCommGroup G] (x : obj G), map (AddMonoidHom.id G) x = x
  map_comp : ∀ {G H K : Type u} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K]
    (g : H →+ K) (f : G →+ H) (x : obj G), map (g.comp f) x = map g (map f x)
  map_add : ∀ {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    (f g : G →+ H) (x : obj G),
    map (addHom f g) x = @HAdd.hAdd _ _ _ (@instHAdd _ (inst H).toAdd) (map f x) (map g x)
  map_zero : ∀ {G H : Type u} [AddCommGroup G] [AddCommGroup H] (x : obj G),
    map (0 : G →+ H) x = @OfNat.ofNat _ 0 (inst H).toZero.toOfNat0

instance (T : AdditiveFunctor.{u}) (G : Type u) [AddCommGroup G] :
    AddCommGroup (T.obj G) := T.inst G

/-- Applying an additive functor `T` degreewise to a cochain complex. -/
def mapCochainComplex (T : AdditiveFunctor.{u}) (C : CochainComplex.{u}) : CochainComplex.{u} where
  obj n := T.obj (C.obj n)
  inst n := T.inst (C.obj n)
  d n := T.map (C.d n)
  d_comp_d n x := by
    rw [← T.map_comp]
    have h0 : (C.d (n + 1)).comp (C.d n) = 0 := AddMonoidHom.ext (C.d_comp_d n)
    rw [h0]
    exact T.map_zero x

/-- Applying an additive functor `T` degreewise to a bicomplex. -/
def mapBicomplex (T : AdditiveFunctor.{u}) (A : Bicomplex.{u}) : Bicomplex.{u} where
  obj i j := T.obj (A.obj i j)
  inst i j := T.inst (A.obj i j)
  dh i j := T.map (A.dh i j)
  dv i j := T.map (A.dv i j)
  dh_dh i j x := by
    rw [← T.map_comp]
    have h0 : (A.dh (i + 1) j).comp (A.dh i j) = 0 := AddMonoidHom.ext (A.dh_dh i j)
    rw [h0]
    exact T.map_zero x
  dv_dv i j x := by
    rw [← T.map_comp]
    have h0 : (A.dv i (j + 1)).comp (A.dv i j) = 0 := AddMonoidHom.ext (A.dv_dv i j)
    rw [h0]
    exact T.map_zero x
  dh_dv i j x := by
    rw [← T.map_comp, ← T.map_comp]
    have hEq : (A.dh i (j + 1)).comp (A.dv i j) = (A.dv (i + 1) j).comp (A.dh i j) :=
      AddMonoidHom.ext (A.dh_dv i j)
    rw [hEq]

/-- Applying an additive functor `T` to a morphism of bicomplexes. -/
def mapBicomplexMap (T : AdditiveFunctor.{u}) {A B : Bicomplex.{u}} (φ : BicomplexMap A B) :
    BicomplexMap (mapBicomplex T A) (mapBicomplex T B) where
  f i j := T.map (φ.f i j)
  comm_h i j x := by
    have hEq : (φ.f (i + 1) j).comp (A.dh i j) = (B.dh i j).comp (φ.f i j) :=
      AddMonoidHom.ext (φ.comm_h i j)
    calc T.map (φ.f (i + 1) j) (T.map (A.dh i j) x)
        = T.map ((φ.f (i + 1) j).comp (A.dh i j)) x := (T.map_comp _ _ x).symm
      _ = T.map ((B.dh i j).comp (φ.f i j)) x := by rw [hEq]
      _ = T.map (B.dh i j) (T.map (φ.f i j) x) := T.map_comp _ _ x
  comm_v i j x := by
    have hEq : (φ.f i (j + 1)).comp (A.dv i j) = (B.dv i j).comp (φ.f i j) :=
      AddMonoidHom.ext (φ.comm_v i j)
    calc T.map (φ.f i (j + 1)) (T.map (A.dv i j) x)
        = T.map ((φ.f i (j + 1)).comp (A.dv i j)) x := (T.map_comp _ _ x).symm
      _ = T.map ((B.dv i j).comp (φ.f i j)) x := by rw [hEq]
      _ = T.map (B.dv i j) (T.map (φ.f i j) x) := T.map_comp _ _ x

/-- The `j`-th horizontal row of a bicomplex `A`, viewed as a cochain complex. -/
def horizRow (A : Bicomplex.{u}) (j : ℕ) : CochainComplex.{u} where
  obj i := A.obj i j
  inst i := A.inst i j
  d i := A.dh i j
  d_comp_d i x := A.dh_dh i j x

/-- The vertical cochain complex `j |-> H_h^q(A^{., j})` of `q`-th horizontal cohomology groups. -/
def horizCohomComplex (A : Bicomplex.{u}) (q : ℕ) : CochainComplex.{u} where
  obj j := Cohomology (horizRow A j) q
  inst _ := inferInstance
  d j := cohomologyMap
    { f := fun i => A.dv i j
      comm := fun i x => (A.dh_dv i j x).symm } q
  d_comp_d j c := by
    refine Quot.inductionOn c (fun x => ?_)
    exact congrArg (cohomologyMk (horizRow A (j + 2)) q) (Subtype.ext (A.dv_dv q j x.val))

/-- Canonical `E_2`-page homomorphism `E_2^{p,q}(Tot A, ''F) -> H^p(H_h^q(A^{., .}))`
sending `[x]` to the vertical cohomology class of the horizontal cohomology class `[x_{q,p}]`. -/
def secondSpectralE2Map (A : Bicomplex.{u}) (p q : ℕ) :
    SpectralPage (totalComplex A) (secondFiltration A) 2 (p : ℤ) (q + p) →+
      Cohomology (horizCohomComplex A q) p where
  toFun :=
    Quot.lift
      (fun x =>
        let zq : Cocycle (horizRow A p) q :=
          ⟨x.val q p rfl, by
            cases p with
            | zero =>
              exact x.property.2 (q + 1) 0 (by omega) (by omega)
            | succ p' =>
              have hd := x.property.2 (q + 1) (p' + 1) (by omega) (by omega)
              have h0 : x.val (q + 1) p' (by omega) = 0 :=
                x.property.1 (q + 1) p' (by omega) (by omega)
              change A.dh q (p' + 1) (x.val q (p' + 1) _) +
                negPow (q + 1) (A.dv (q + 1) p' (x.val (q + 1) p' _)) = 0 at hd
              rw [h0, map_zero] at hd
              have hnp0 : negPow (q + 1) (0 : A.obj (q + 1) (p' + 1)) = 0 := by
                unfold negPow; split_ifs
                · rfl
                · exact neg_zero
              rw [hnp0, add_zero] at hd
              exact hd⟩
        cohomologyMk (horizCohomComplex A q) p ⟨cohomologyMk (horizRow A p) q zq, by
          change cohomologyMk (horizRow A (p + 1)) q ⟨A.dv q p zq.val, _⟩ =
            cohomologyMk (horizRow A (p + 1)) q ⟨0, map_zero _⟩
          apply Quot.sound
          have hd := x.property.2 q (p + 1) (by omega) (by omega)
          cases q with
          | zero =>
            change A.dv 0 p (x.val 0 p _) - 0 = 0
            rw [sub_zero]; exact hd
          | succ q' =>
            change ∃ y : A.obj q' (p + 1), A.dh q' (p + 1) y = A.dv (q' + 1) p (x.val (q' + 1) p _) - 0
            rw [sub_zero]
            change A.dh q' (p + 1) (x.val q' (p + 1) _) +
              negPow (q' + 1) (A.dv (q' + 1) p (x.val (q' + 1) p _)) = 0 at hd
            refine ⟨negPow (q' + 2) (x.val q' (p + 1) (by omega)), ?_⟩
            unfold negPow at hd ⊢
            by_cases h1 : (q' + 1) % 2 = 0
            · have h2 : ¬((q' + 2) % 2 = 0) := by omega
              simp only [h1, h2, ↓reduceIte] at hd ⊢
              rw [map_neg]
              exact eq_of_sub_eq_zero (by
                rw [sub_eq_add_neg, ← neg_add, hd, neg_zero])
            · have h2 : (q' + 2) % 2 = 0 := by omega
              simp only [h1, h2, ↓reduceIte] at hd ⊢
              exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact hd)⟩)
      (fun x y h => Quot.sound (by
        cases p with
        | zero =>
          change cohomologyMk (horizRow A 0) q _ - cohomologyMk (horizRow A 0) q _ = 0
          have hsub : cohomologyMk (horizRow A 0) q
              ⟨x.val q 0 rfl, x.property.2 (q + 1) 0 (by omega) (by omega)⟩ -
              cohomologyMk (horizRow A 0) q
              ⟨y.val q 0 rfl, y.property.2 (q + 1) 0 (by omega) (by omega)⟩ =
            cohomologyMk (horizRow A 0) q
              ⟨x.val q 0 rfl - y.val q 0 rfl, by
                change A.dh q 0 _ = 0
                rw [map_sub]
                have hx := x.property.2 (q + 1) 0 (by omega) (by omega)
                have hy := y.property.2 (q + 1) 0 (by omega) (by omega)
                change A.dh q 0 _ = 0 at hx hy
                rw [hx, hy, sub_self]⟩ := by
            rw [sub_eq_add_neg]
            exact congrArg (cohomologyMk (horizRow A 0) q) (Subtype.ext (sub_eq_add_neg _ _).symm)
          rw [hsub]
          apply Quot.sound
          cases q with
          | zero =>
            change (x.val 0 0 _ - y.val 0 0 _) - 0 = 0
            rw [sub_zero]
            exact h 0 0 rfl (by omega)
          | succ q' =>
            change ∃ u : A.obj q' 0, A.dh q' 0 u = (x.val (q' + 1) 0 _ - y.val (q' + 1) 0 _) - 0
            rw [sub_zero]
            rcases h with ⟨a, w, ha, _, heq⟩
            have hcomp := congrFun (congrFun (congrFun heq (q' + 1)) 0) (by omega)
            have ha0 : a (q' + 1) 0 (by omega) = 0 := ha (q' + 1) 0 (by omega) (by omega)
            refine ⟨w q' 0 (by omega), ?_⟩
            change x.val (q' + 1) 0 _ - y.val (q' + 1) 0 _ =
              a (q' + 1) 0 _ + A.dh q' 0 (w q' 0 _) at hcomp
            rw [ha0, zero_add] at hcomp
            exact hcomp.symm
        | succ p' =>
          rcases h with ⟨a, w, ha, hw, heq⟩
          change SpectralCycle (totalComplex A) (secondFiltration A) 2 (↑(p' + 1)) (q + p' + 1) at x y
          change TotObj A (q + p' + 1) at a
          change (secondFiltration A).mem (↑(p' + 1) + 1) (q + p' + 1) a at ha
          change TotObj A (q + p') at w
          change (secondFiltration A).mem (↑(p' + 1) - ↑2 + 1) (q + p') w at hw
          change x.val - y.val = a + totDiff A (q + p') w at heq
          have hw_dh : A.dh q p' (w q p' (by omega)) = 0 := by
            have hcomp := congrFun (congrFun (congrFun heq (q + 1)) p') (by omega)
            have hx0 : x.val (q + 1) p' (by omega) = 0 := x.property.1 (q + 1) p' (by omega) (by omega)
            have hy0 : y.val (q + 1) p' (by omega) = 0 := y.property.1 (q + 1) p' (by omega) (by omega)
            have ha0 : a (q + 1) p' (by omega) = 0 := ha (q + 1) p' (by omega) (by omega)
            cases p' with
            | zero =>
              change x.val (q + 1) 0 _ - y.val (q + 1) 0 _ =
                a (q + 1) 0 _ + A.dh q 0 (w q 0 _) at hcomp
              rw [hx0, hy0, sub_self, ha0, zero_add] at hcomp
              exact hcomp.symm
            | succ p'' =>
              have hw0 : w (q + 1) p'' (by omega) = 0 := hw (q + 1) p'' (by omega) (by omega)
              change x.val (q + 1) (p'' + 1) _ - y.val (q + 1) (p'' + 1) _ =
                a (q + 1) (p'' + 1) _ + (A.dh q (p'' + 1) (w q (p'' + 1) _) +
                  negPow (q + 1) (A.dv (q + 1) p'' (w (q + 1) p'' _))) at hcomp
              rw [hx0, hy0, sub_self, ha0, zero_add, hw0, map_zero] at hcomp
              have hnp0 : negPow (q + 1) (0 : A.obj (q + 1) (p'' + 1)) = 0 := by
                unfold negPow; split_ifs
                · rfl
                · exact neg_zero
              rw [hnp0, add_zero] at hcomp
              exact hcomp.symm
          refine ⟨cohomologyMk (horizRow A p') q ⟨negPow q (w q p' (by omega)), by
            change A.dh q p' (negPow q (w q p' _)) = 0
            unfold negPow; split_ifs
            · exact hw_dh
            · rw [map_neg, hw_dh, neg_zero]⟩, ?_⟩
          have hcomp := congrFun (congrFun (congrFun heq q) (p' + 1)) (by omega)
          have ha0 : a q (p' + 1) (by omega) = 0 := ha q (p' + 1) (by omega) (by omega)
          have hx_dh : A.dh q (p' + 1) (x.val q (p' + 1) (by omega)) = 0 := by
            have hx := x.property.2 (q + 1) (p' + 1) (by omega) (by omega)
            have hx0 : x.val (q + 1) p' (by omega) = 0 := x.property.1 (q + 1) p' (by omega) (by omega)
            change A.dh q (p' + 1) _ + negPow (q + 1) (A.dv (q + 1) p' (x.val (q + 1) p' _)) = 0 at hx
            rw [hx0, map_zero] at hx
            have hnp0 : negPow (q + 1) (0 : A.obj (q + 1) (p' + 1)) = 0 := by
              unfold negPow; split_ifs
              · rfl
              · exact neg_zero
            rw [hnp0, add_zero] at hx
            exact hx
          have hy_dh : A.dh q (p' + 1) (y.val q (p' + 1) (by omega)) = 0 := by
            have hy := y.property.2 (q + 1) (p' + 1) (by omega) (by omega)
            have hy0 : y.val (q + 1) p' (by omega) = 0 := y.property.1 (q + 1) p' (by omega) (by omega)
            change A.dh q (p' + 1) _ + negPow (q + 1) (A.dv (q + 1) p' (y.val (q + 1) p' _)) = 0 at hy
            rw [hy0, map_zero] at hy
            have hnp0 : negPow (q + 1) (0 : A.obj (q + 1) (p' + 1)) = 0 := by
              unfold negPow; split_ifs
              · rfl
              · exact neg_zero
            rw [hnp0, add_zero] at hy
            exact hy
          have hsub : cohomologyMk (horizRow A (p' + 1)) q
              ⟨x.val q (p' + 1) (by omega), hx_dh⟩ -
              cohomologyMk (horizRow A (p' + 1)) q
              ⟨y.val q (p' + 1) (by omega), hy_dh⟩ =
            cohomologyMk (horizRow A (p' + 1)) q
              ⟨x.val q (p' + 1) (by omega) - y.val q (p' + 1) (by omega), by
                change A.dh q (p' + 1) _ = 0
                rw [map_sub, hx_dh, hy_dh, sub_self]⟩ := by
            rw [sub_eq_add_neg]
            exact congrArg (cohomologyMk (horizRow A (p' + 1)) q) (Subtype.ext (sub_eq_add_neg _ _).symm)
          refine Eq.trans ?_ hsub.symm
          apply Quot.sound
          cases q with
          | zero =>
            change A.dv 0 p' (negPow 0 (w 0 p' _)) - (x.val 0 (p' + 1) _ - y.val 0 (p' + 1) _) = 0
            change x.val 0 (p' + 1) _ - y.val 0 (p' + 1) _ =
              a 0 (p' + 1) _ + A.dv 0 p' (w 0 p' _) at hcomp
            rw [ha0, zero_add] at hcomp
            unfold negPow; simp only [Nat.zero_mod, ↓reduceIte, hcomp, sub_self]
          | succ q' =>
            change ∃ u : A.obj q' (p' + 1),
              A.dh q' (p' + 1) u = A.dv (q' + 1) p' (negPow (q' + 1) (w (q' + 1) p' _)) -
                (x.val (q' + 1) (p' + 1) _ - y.val (q' + 1) (p' + 1) _)
            change x.val (q' + 1) (p' + 1) _ - y.val (q' + 1) (p' + 1) _ =
              a (q' + 1) (p' + 1) _ + (A.dh q' (p' + 1) (w q' (p' + 1) _) +
                negPow (q' + 1) (A.dv (q' + 1) p' (w (q' + 1) p' _))) at hcomp
            rw [ha0, zero_add] at hcomp
            refine ⟨-w q' (p' + 1) (by omega), ?_⟩
            rw [hcomp, map_neg]
            have hnp_dv : A.dv (q' + 1) p' (negPow (q' + 1) (w (q' + 1) p' (by omega))) =
                negPow (q' + 1) (A.dv (q' + 1) p' (w (q' + 1) p' (by omega))) := by
              unfold negPow; split_ifs
              · rfl
              · exact map_neg (A.dv (q' + 1) p') _
            rw [hnp_dv, sub_eq_add_neg, neg_add, add_comm (-A.dh q' (p' + 1) _),
              ← add_assoc, add_neg_cancel, zero_add]))
  map_zero' := rfl
  map_add' a b := by
    refine Quot.inductionOn a (fun _ => Quot.inductionOn b (fun _ => rfl))

/-- Horizontal cocycle subtype `Z_h^i(A^{., j})`. -/
def HorizCocycle (A : Bicomplex.{u}) (i j : ℕ) : Type u :=
  { x : A.obj i j // A.dh i j x = 0 }

instance (A : Bicomplex.{u}) (i j : ℕ) : Zero (HorizCocycle A i j) where
  zero := ⟨0, map_zero (A.dh i j)⟩

instance (A : Bicomplex.{u}) (i j : ℕ) : Add (HorizCocycle A i j) where
  add x y := ⟨x.val + y.val, by rw [map_add, x.property, y.property, add_zero]⟩

instance (A : Bicomplex.{u}) (i j : ℕ) : Neg (HorizCocycle A i j) where
  neg x := ⟨-x.val, by rw [map_neg, x.property, neg_zero]⟩

instance (A : Bicomplex.{u}) (i j : ℕ) : AddCommGroup (HorizCocycle A i j) where
  add_assoc x y z := Subtype.ext (add_assoc x.val y.val z.val)
  zero_add x := Subtype.ext (zero_add x.val)
  add_zero x := Subtype.ext (add_zero x.val)
  add_comm x y := Subtype.ext (add_comm x.val y.val)
  neg_add_cancel x := Subtype.ext (neg_add_cancel x.val)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- A Cartan-Eilenberg resolution `L` of a cochain complex `K`, equipped with
its augmentation and the horizontal splittings coming from injectivity of
horizontal cocycles, coboundaries, and cohomology. -/
structure CartanEilenbergResolution (K : CochainComplex.{u}) where
  L : Bicomplex.{u}
  aug : ∀ i : ℕ, K.obj i →+ L.obj i 0
  aug_dv : ∀ (i : ℕ) (x : K.obj i), L.dv i 0 (aug i x) = 0
  aug_dh : ∀ (i : ℕ) (x : K.obj i), L.dh i 0 (aug i x) = aug (i + 1) (K.d i x)
  aug_inj : ∀ (i : ℕ) (x : K.obj i), aug i x = 0 → x = 0
  col_exact_zero : ∀ (i : ℕ) (y : L.obj i 0), L.dv i 0 y = 0 → ∃ x : K.obj i, aug i x = y
  col_exact_succ : ∀ (i j : ℕ) (y : L.obj i (j + 1)), L.dv i (j + 1) y = 0 →
    ∃ z : L.obj i j, L.dv i j z = y
  splitRetract : ∀ i j : ℕ, L.obj i j →+ HorizCocycle L i j
  splitSection : ∀ i j : ℕ, L.obj (i + 1) j →+ L.obj i j
  retract_incl : ∀ (i j : ℕ) (z : HorizCocycle L i j), splitRetract i j z.val = z
  dh_section_on_im : ∀ (i j : ℕ) (x : L.obj i j),
    L.dh i j (splitSection i j (L.dh i j x)) = L.dh i j x
  split_decomp : ∀ (i j : ℕ) (x : L.obj i j),
    (splitRetract i j x).val + splitSection i j (L.dh i j x) = x
  cohomSection : ∀ i j : ℕ, Cohomology (horizRow L j) i →+ L.obj i j
  cohomSection_dh : ∀ (i j : ℕ) (c : Cohomology (horizRow L j) i),
    L.dh i j (cohomSection i j c) = 0
  cohomSection_right_inv : ∀ (i j : ℕ) (c : Cohomology (horizRow L j) i),
    cohomologyMk (horizRow L j) i ⟨cohomSection i j c, cohomSection_dh i j c⟩ = c
  cohom_split_coboundary : ∀ (i j : ℕ), HorizCocycle L (i + 1) j →+ L.obj i j
  cohom_split_eq : ∀ (i j : ℕ) (z : HorizCocycle L (i + 1) j),
    z.val = cohomSection (i + 1) j (cohomologyMk (horizRow L j) (i + 1) z) +
      L.dh i j (cohom_split_coboundary i j z)

/-- Canonical comparison map `T(H_h^q(L^{., .})) -> H_h^q(T(L)^{., .})`
induced by the horizontal splitting of a Cartan-Eilenberg resolution `L`. -/
def ceHorizCohomMap {K : CochainComplex.{u}} (CE : CartanEilenbergResolution K)
    (T : AdditiveFunctor.{u}) (q : ℕ) :
    CochainMap (mapCochainComplex T (horizCohomComplex CE.L q))
      (horizCohomComplex (mapBicomplex T CE.L) q) where
  f j :=
    { toFun := fun t =>
        cohomologyMk (horizRow (mapBicomplex T CE.L) j) q
          ⟨T.map (CE.cohomSection q j) t, by
            have h0 : (CE.L.dh q j).comp (CE.cohomSection q j) = 0 :=
              AddMonoidHom.ext (CE.cohomSection_dh q j)
            calc T.map (CE.L.dh q j) (T.map (CE.cohomSection q j) t)
                = T.map ((CE.L.dh q j).comp (CE.cohomSection q j)) t := (T.map_comp _ _ t).symm
              _ = T.map (0 : Cohomology (horizRow CE.L j) q →+ CE.L.obj (q + 1) j) t := by rw [h0]
              _ = 0 := T.map_zero t⟩
      map_zero' := congrArg (cohomologyMk (horizRow (mapBicomplex T CE.L) j) q)
        (Subtype.ext (map_zero (T.map (CE.cohomSection q j))))
      map_add' := fun a b => congrArg (cohomologyMk (horizRow (mapBicomplex T CE.L) j) q)
        (Subtype.ext (map_add (T.map (CE.cohomSection q j)) a b)) }
  comm j t := by
    change cohomologyMk (horizRow (mapBicomplex T CE.L) (j + 1)) q
        ⟨T.map (CE.cohomSection q (j + 1)) (T.map ((horizCohomComplex CE.L q).d j) t), _⟩ =
      cohomologyMk (horizRow (mapBicomplex T CE.L) (j + 1)) q
        ⟨T.map (CE.L.dv q j) (T.map (CE.cohomSection q j) t), _⟩
    apply Quot.sound
    cases q with
    | zero =>
      change T.map (CE.cohomSection 0 (j + 1)) (T.map ((horizCohomComplex CE.L 0).d j) t) -
        T.map (CE.L.dv 0 j) (T.map (CE.cohomSection 0 j) t) = 0
      have hEq : (CE.cohomSection 0 (j + 1)).comp ((horizCohomComplex CE.L 0).d j) =
          (CE.L.dv 0 j).comp (CE.cohomSection 0 j) := by
        apply AddMonoidHom.ext; intro c
        change Cohomology (horizRow CE.L j) 0 at c
        have h1 : cohomologyMk (horizRow CE.L (j + 1)) 0
            ⟨CE.cohomSection 0 (j + 1) ((horizCohomComplex CE.L 0).d j c),
             CE.cohomSection_dh 0 (j + 1) _⟩ =
          cohomologyMk (horizRow CE.L (j + 1)) 0
            ⟨CE.L.dv 0 j (CE.cohomSection 0 j c),
             by change CE.L.dh 0 (j + 1) (CE.L.dv 0 j (CE.cohomSection 0 j c)) = 0
                rw [CE.L.dh_dv, CE.cohomSection_dh, map_zero]⟩ := by
          exact (CE.cohomSection_right_inv 0 (j + 1) ((horizCohomComplex CE.L 0).d j c)).trans
            (congrArg ((horizCohomComplex CE.L 0).d j) (CE.cohomSection_right_inv 0 j c)).symm
        have h2 : ∀ (u v : Cocycle (horizRow CE.L (j + 1)) 0),
            cohomologyMk (horizRow CE.L (j + 1)) 0 u =
            cohomologyMk (horizRow CE.L (j + 1)) 0 v → u.val = v.val := by
          intro u v huv
          exact congrArg (Quot.lift (fun z : Cocycle (horizRow CE.L (j + 1)) 0 => z.val)
              (fun a b hab => eq_of_sub_eq_zero hab)) huv
        exact h2 _ _ h1
      have hT : T.map (CE.cohomSection 0 (j + 1)) (T.map ((horizCohomComplex CE.L 0).d j) t) =
          T.map (CE.L.dv 0 j) (T.map (CE.cohomSection 0 j) t) := by
        calc T.map (CE.cohomSection 0 (j + 1)) (T.map ((horizCohomComplex CE.L 0).d j) t)
            = T.map ((CE.cohomSection 0 (j + 1)).comp ((horizCohomComplex CE.L 0).d j)) t := (T.map_comp _ _ t).symm
          _ = T.map ((CE.L.dv 0 j).comp (CE.cohomSection 0 j)) t := congrArg (fun f => T.map f t) hEq
          _ = T.map (CE.L.dv 0 j) (T.map (CE.cohomSection 0 j) t) := T.map_comp _ _ t
      rw [hT, sub_self]
    | succ q' =>
      let diffToCocycle : Cohomology (horizRow CE.L j) (q' + 1) →+
          HorizCocycle CE.L (q' + 1) (j + 1) :=
        { toFun := fun c =>
            ⟨CE.L.dv (q' + 1) j (CE.cohomSection (q' + 1) j c),
              by rw [CE.L.dh_dv, CE.cohomSection_dh, map_zero]⟩
          map_zero' := Subtype.ext (show CE.L.dv (q' + 1) j (CE.cohomSection (q' + 1) j 0) = 0 by
            rw [map_zero, map_zero])
          map_add' := fun a b => Subtype.ext (show CE.L.dv (q' + 1) j (CE.cohomSection (q' + 1) j (a + b)) =
            CE.L.dv (q' + 1) j (CE.cohomSection (q' + 1) j a) +
              CE.L.dv (q' + 1) j (CE.cohomSection (q' + 1) j b) by
            rw [map_add, map_add]) }
      refine ⟨-T.map ((CE.cohom_split_coboundary q' (j + 1)).comp diffToCocycle) t, ?_⟩
      change T.map (CE.L.dh q' (j + 1)) (-T.map ((CE.cohom_split_coboundary q' (j + 1)).comp diffToCocycle) t) =
        T.map (CE.cohomSection (q' + 1) (j + 1)) (T.map ((horizCohomComplex CE.L (q' + 1)).d j) t) -
        T.map (CE.L.dv (q' + 1) j) (T.map (CE.cohomSection (q' + 1) j) t)
      have hEq : (CE.L.dv (q' + 1) j).comp (CE.cohomSection (q' + 1) j) =
          addHom ((CE.cohomSection (q' + 1) (j + 1)).comp ((horizCohomComplex CE.L (q' + 1)).d j))
            ((CE.L.dh q' (j + 1)).comp ((CE.cohom_split_coboundary q' (j + 1)).comp diffToCocycle)) := by
        apply AddMonoidHom.ext; intro c
        have hsp := CE.cohom_split_eq q' (j + 1) (diffToCocycle c)
        have hco : cohomologyMk (horizRow CE.L (j + 1)) (q' + 1) (diffToCocycle c) =
            (horizCohomComplex CE.L (q' + 1)).d j c :=
          congrArg ((horizCohomComplex CE.L (q' + 1)).d j) (CE.cohomSection_right_inv (q' + 1) j c)
        rw [hco] at hsp
        exact hsp
      have hT : T.map (CE.L.dv (q' + 1) j) (T.map (CE.cohomSection (q' + 1) j) t) =
          T.map (CE.cohomSection (q' + 1) (j + 1)) (T.map ((horizCohomComplex CE.L (q' + 1)).d j) t) +
          T.map (CE.L.dh q' (j + 1)) (T.map ((CE.cohom_split_coboundary q' (j + 1)).comp diffToCocycle) t) := by
        calc T.map (CE.L.dv (q' + 1) j) (T.map (CE.cohomSection (q' + 1) j) t)
            = T.map ((CE.L.dv (q' + 1) j).comp (CE.cohomSection (q' + 1) j)) t := (T.map_comp _ _ t).symm
          _ = T.map (addHom ((CE.cohomSection (q' + 1) (j + 1)).comp ((horizCohomComplex CE.L (q' + 1)).d j))
                ((CE.L.dh q' (j + 1)).comp ((CE.cohom_split_coboundary q' (j + 1)).comp diffToCocycle))) t :=
              congrArg (fun f => T.map f t) hEq
          _ = T.map ((CE.cohomSection (q' + 1) (j + 1)).comp ((horizCohomComplex CE.L (q' + 1)).d j)) t +
              T.map ((CE.L.dh q' (j + 1)).comp ((CE.cohom_split_coboundary q' (j + 1)).comp diffToCocycle)) t :=
              T.map_add _ _ t
          _ = T.map (CE.cohomSection (q' + 1) (j + 1)) (T.map ((horizCohomComplex CE.L (q' + 1)).d j) t) +
              T.map (CE.L.dh q' (j + 1)) (T.map ((CE.cohom_split_coboundary q' (j + 1)).comp diffToCocycle) t) :=
              congrArg₂ (· + ·) (T.map_comp _ _ t) (T.map_comp _ _ t)
      rw [map_neg, hT, sub_eq_add_neg, neg_add, ← add_assoc, add_neg_cancel, zero_add]

/-- Main theorem for mo-178901:
1. Deligne's decalage theorem for arbitrary filtered cochain complexes (abutment reindexing
   and spectral sequence page shift `E_r^{p, n-p}(C, Dec F) ~= E_{r+1}^{p+n, -p}(C, F)`).
2. Identification of `Dec(''F)` with horizontal canonical truncation on any first-quadrant
   bicomplex `A`, giving `''F^p H^n(Tot A) = Im(H^n(Tot(tau_{<= n-p}^h A)) -> H^n(Tot A))`.
3. Illusie's abutment formulas for both hypercohomology spectral sequences of `T(L)`
   (naive truncation `sigma_{>= p}^h L` for the first, canonical truncation `tau_{<= n-p}^h L`
   for the second), for any cochain complex `K`, Cartan-Eilenberg resolution `L`, and
   additive functor `T`.
4. Explicit `E_2`-page identification `E_2^{p,q}(Tot(T(L)), ''F) ~= H^p(T(H_h^q(L)))`. -/
theorem main :
    (∀ (C : CochainComplex.{u}) (F : CochainFiltration C) (p : ℤ) (n : ℕ) (c : Cohomology C n),
      abutmentFiltration C (decFiltration C F) p n c ↔
        abutmentFiltration C F (p + (n : ℤ)) n c) ∧
    (∀ (C : CochainComplex.{u}) (F : CochainFiltration C) (r : ℕ) (hr : 1 ≤ r) (p : ℤ) (n : ℕ),
      Function.Bijective (decSpectralPageMap C F r hr p n)) ∧
    (∀ (A : Bicomplex.{u}) (k : ℤ) (n : ℕ) (x : (totalComplex A).obj n),
      (decFiltration (totalComplex A) (secondFiltration A)).mem (-k) n x ↔
        ∃ y : (totalComplex (canonTruncBicomplex A k)).obj n,
          (totalComplexMap (canonTruncIncl A k)).f n y = x) ∧
    (∀ (A : Bicomplex.{u}) (p : ℤ) (n : ℕ) (c : Cohomology (totalComplex A) n),
      abutmentFiltration (totalComplex A) (secondFiltration A) p n c ↔
        ∃ c' : Cohomology (totalComplex (canonTruncBicomplex A ((n : ℤ) - p))) n,
          cohomologyMap (totalComplexMap (canonTruncIncl A ((n : ℤ) - p))) n c' = c) ∧
    (∀ (K : CochainComplex.{u}) (CE : CartanEilenbergResolution K) (T : AdditiveFunctor.{u})
        (p : ℤ) (n : ℕ) (c : Cohomology (totalComplex (mapBicomplex T CE.L)) n),
      abutmentFiltration (totalComplex (mapBicomplex T CE.L))
        (firstFiltration (mapBicomplex T CE.L)) p n c ↔
        ∃ c' : Cohomology (totalComplex (mapBicomplex T (naiveTruncBicomplex CE.L p))) n,
          cohomologyMap (totalComplexMap (mapBicomplexMap T (naiveTruncIncl CE.L p))) n c' = c) ∧
    (∀ (K : CochainComplex.{u}) (CE : CartanEilenbergResolution K) (T : AdditiveFunctor.{u})
        (p : ℤ) (n : ℕ) (c : Cohomology (totalComplex (mapBicomplex T CE.L)) n),
      abutmentFiltration (totalComplex (mapBicomplex T CE.L))
        (secondFiltration (mapBicomplex T CE.L)) p n c ↔
        ∃ c' : Cohomology (totalComplex (mapBicomplex T (canonTruncBicomplex CE.L ((n : ℤ) - p)))) n,
          cohomologyMap (totalComplexMap (mapBicomplexMap T (canonTruncIncl CE.L ((n : ℤ) - p)))) n c' = c) ∧
    (∀ (A : Bicomplex.{u}) (p q : ℕ),
      Function.Bijective (secondSpectralE2Map A p q)) ∧
    (∀ (K : CochainComplex.{u}) (CE : CartanEilenbergResolution K) (T : AdditiveFunctor.{u})
        (p q : ℕ),
      Function.Bijective (cohomologyMap (ceHorizCohomMap CE T q) p)) := by
  sorry

end OMA.S_mo_178901
