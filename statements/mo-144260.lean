import Mathlib.Algebra.Lie.Cochain
import Mathlib.Algebra.Lie.Quotient
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Field.Rat

namespace OMA.S_mo_144260

open LieModule.Cohomology

/-- The degree-0 coboundary map `d01 : M →ₗ[R] oneCochain R L M` sending `m` to `x ↦ ⁅x, m⁆`. -/
def d01 (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M] :
    M →ₗ[R] oneCochain R L M where
  toFun m :=
    { toFun := fun x => ⁅x, m⁆
      map_add' := fun _ _ => add_lie _ _ _
      map_smul' := fun _ _ => smul_lie _ _ _ }
  map_add' _ _ := LinearMap.ext fun _ => lie_add _ _ _
  map_smul' _ _ := LinearMap.ext fun _ => lie_smul _ _ _

/-- The space of 0-cocycles (invariant elements) `Z^0(L, M)`. -/
def Z0 (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M] :
    Submodule R M :=
  LinearMap.ker (d01 R L M)

/-- The space of 1-cocycles `Z^1(L, M)`. -/
def Z1 (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M] :
    Submodule R (oneCochain R L M) :=
  LinearMap.ker (d₁₂ R L M)

/-- The space of 1-coboundaries `B^1(L, M)`. -/
def B1 (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M] :
    Submodule R (oneCochain R L M) :=
  LinearMap.range (d01 R L M)

/-- The first Lie algebra cohomology `H^1(L, M) = Z^1(L, M) / (B^1(L, M) ∩ Z^1(L, M))`. -/
abbrev H1 (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M] : Type _ :=
  Z1 R L M ⧸ (B1 R L M).comap (Z1 R L M).subtype

/-- Canonical embedding of `twoCochain R L M` as alternating 2-forms `L [⋀^Fin 2]→ₗ[R] M`. -/
def twoCochainToAlt (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M] :
    twoCochain R L M →ₗ[R] (L [⋀^Fin 2]→ₗ[R] M) where
  toFun c :=
    { toFun := fun v => c.1 (v 0) (v 1)
      map_update_add' := fun v i x y =>
        Fin.cases
          ((congrArg₂ (fun a b => c.1 a b)
            (Function.update_self 0 (x + y) v)
            (Function.update_of_ne Fin.zero_ne_one.symm (x + y) v)).trans
          ((congrArg (fun f : L →ₗ[R] M => f (v 1)) (LinearMap.map_add c.1 x y)).trans
          (congrArg₂ (· + ·)
            (congrArg₂ (fun a b => c.1 a b)
              (Function.update_self 0 x v).symm
              (Function.update_of_ne Fin.zero_ne_one.symm x v).symm)
            (congrArg₂ (fun a b => c.1 a b)
              (Function.update_self 0 y v).symm
              (Function.update_of_ne Fin.zero_ne_one.symm y v).symm))))
          (fun j =>
            (congrArg (fun k : Fin 1 =>
              c.1 (Function.update v k.succ (x + y) 0) (Function.update v k.succ (x + y) 1))
              (Subsingleton.elim j 0)).trans
            ((congrArg₂ (fun a b => c.1 a b)
              (Function.update_of_ne Fin.zero_ne_one (x + y) v)
              (Function.update_self 1 (x + y) v)).trans
            ((LinearMap.map_add (c.1 (v 0)) x y).trans
            (congrArg₂ (· + ·)
              ((congrArg₂ (fun a b => c.1 a b)
                (Function.update_of_ne Fin.zero_ne_one x v).symm
                (Function.update_self 1 x v).symm).trans
                (congrArg (fun k : Fin 1 =>
                  c.1 (Function.update v k.succ x 0) (Function.update v k.succ x 1))
                  (Subsingleton.elim 0 j)))
              ((congrArg₂ (fun a b => c.1 a b)
                (Function.update_of_ne Fin.zero_ne_one y v).symm
                (Function.update_self 1 y v).symm).trans
                (congrArg (fun k : Fin 1 =>
                  c.1 (Function.update v k.succ y 0) (Function.update v k.succ y 1))
                  (Subsingleton.elim 0 j)))))))
          i
      map_update_smul' := fun v i r x =>
        Fin.cases
          ((congrArg₂ (fun a b => c.1 a b)
            (Function.update_self 0 (r • x) v)
            (Function.update_of_ne Fin.zero_ne_one.symm (r • x) v)).trans
          ((congrArg (fun f : L →ₗ[R] M => f (v 1)) (LinearMap.map_smul c.1 r x)).trans
          (congrArg (r • ·)
            (congrArg₂ (fun a b => c.1 a b)
              (Function.update_self 0 x v).symm
              (Function.update_of_ne Fin.zero_ne_one.symm x v).symm))))
          (fun j =>
            (congrArg (fun k : Fin 1 =>
              c.1 (Function.update v k.succ (r • x) 0) (Function.update v k.succ (r • x) 1))
              (Subsingleton.elim j 0)).trans
            ((congrArg₂ (fun a b => c.1 a b)
              (Function.update_of_ne Fin.zero_ne_one (r • x) v)
              (Function.update_self 1 (r • x) v)).trans
            ((LinearMap.map_smul (c.1 (v 0)) r x).trans
            (congrArg (r • ·)
              ((congrArg₂ (fun a b => c.1 a b)
                (Function.update_of_ne Fin.zero_ne_one x v).symm
                (Function.update_self 1 x v).symm).trans
                (congrArg (fun k : Fin 1 =>
                  c.1 (Function.update v k.succ x 0) (Function.update v k.succ x 1))
                  (Subsingleton.elim 0 j)))))))
          i
      map_eq_zero_of_eq' := fun v i j hv hij =>
        Fin.cases
          (fun j => Fin.cases
            (fun hij => absurd rfl hij)
            (fun k _ hv =>
              (congrArg (c.1 (v 0)) ((congrArg (fun t : Fin 1 => v t.succ) (Subsingleton.elim k 0)).symm.trans hv.symm)).trans
                (twoCochain_alt c (v 0)))
            j)
          (fun i' j => Fin.cases
            (fun _ hv =>
              (congrArg (fun a => c.1 a (v 1)) ((congrArg (fun t : Fin 1 => v t.succ) (Subsingleton.elim i' 0)).symm.trans hv).symm).trans
                (twoCochain_alt c (v 1)))
            (fun k hij _ => absurd (congrArg Fin.succ (Subsingleton.elim i' k)) hij)
            j)
          i j hij hv }
  map_add' _ _ := AlternatingMap.ext fun _ => rfl
  map_smul' _ _ := AlternatingMap.ext fun _ => rfl

/-- The space of 2-cocycles `Z^2(L, M)` embedded in `L [⋀^Fin 2]→ₗ[R] M`. -/
def Z2 (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M] :
    Submodule R (L [⋀^Fin 2]→ₗ[R] M) :=
  (twoCocycle R L M).map (twoCochainToAlt R L M)

/-- The space of 2-coboundaries `B^2(L, M)` embedded in `L [⋀^Fin 2]→ₗ[R] M`. -/
def B2 (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M] :
    Submodule R (L [⋀^Fin 2]→ₗ[R] M) :=
  (LinearMap.range (d₁₂ R L M)).map (twoCochainToAlt R L M)

/-- The second Lie algebra cohomology `H^2(L, M) = Z^2(L, M) / (B^2(L, M) ∩ Z^2(L, M))`. -/
abbrev H2 (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M] : Type _ :=
  Z2 R L M ⧸ (B2 R L M).comap (Z2 R L M).subtype

/-- Post-composition of 1-cochains by a `LieModuleHom`. -/
def cochainMap1 {R L M N : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
    (f : M →ₗ⁅R,L⁆ N) : oneCochain R L M →ₗ[R] oneCochain R L N :=
  LinearMap.llcomp R L M N f.toLinearMap

/-- Post-composition of 2-cochains by a `LieModuleHom`. -/
def cochainMap2 {R L M N : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
    (f : M →ₗ⁅R,L⁆ N) : twoCochain R L M →ₗ[R] twoCochain R L N where
  toFun c :=
    { val := LinearMap.llcomp R L (L →ₗ[R] M) (L →ₗ[R] N) (LinearMap.llcomp R L M N f.toLinearMap) c.1
      property := fun x => (congrArg f (c.2 x)).trans f.map_zero }
  map_add' a b := Subtype.ext (LinearMap.map_add (LinearMap.llcomp R L (L →ₗ[R] M) (L →ₗ[R] N)
    (LinearMap.llcomp R L M N f.toLinearMap)) a.1 b.1)
  map_smul' r c := Subtype.ext (LinearMap.map_smul (LinearMap.llcomp R L (L →ₗ[R] M) (L →ₗ[R] N)
    (LinearMap.llcomp R L M N f.toLinearMap)) r c.1)

/-- Characterization of the short exact sequence `0 → Z → L → L/Z → 0` in Lie algebra cohomology:
1. Triviality of the `L`-action on its center `Z`, collapsing `B^1(L, Z)` to `0` and `d₁₂` to `-f ∘ [·,·]`.
2. Degree-wise short exactness of `0 → C^n(L, Z) → C^n(L, L) → C^n(L, L/Z) → 0` (`n = 0, 1, 2`)
   and compatibility with coboundaries over any field `K`.
3. Exactness of the induced long exact sequence `0 → H^0(L,Z) → H^0(L,L) → H^0(L,L/Z) → H^1(L,Z)
   → H^1(L,L) → H^1(L,L/Z) → H^2(L,Z) → H^2(L,L)` with `H^0(L,Z) ≃ H^0(L,L)`, `π_*^0 = 0`,
   and `δ^0` injective.
4. Exact necessary and sufficient criterion for `π_*^1 : H^1(L, L) → H^1(L, L/Z)` to be bijective
   (`δ^0` surjective and `ι_*^2` injective), plus centerless and perfect Lie algebra cases.
5. Explicit 3-dimensional Heisenberg Lie algebra witness over `ℚ` where `Z ≠ ⊥`, `H^1(L, Z) ≠ 0`,
   and `H^2(L, Z) ≠ 0`, yet `δ^0` is bijective (`ι_*^1 = 0`) and `δ^1 = 0`, so `π_*^1` is bijective. -/
theorem main :
    (∀ (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L],
      LieModule.IsTrivial L (LieAlgebra.center R L) ∧
      Z0 R L (LieAlgebra.center R L) = ⊤ ∧
      B1 R L (LieAlgebra.center R L) = ⊥ ∧
      ∀ (f : oneCochain R L (LieAlgebra.center R L)) (x y : L),
        d₁₂ R L (LieAlgebra.center R L) f x y = -f ⁅x, y⁆) ∧
    (∀ (K L : Type) [Field K] [LieRing L] [LieAlgebra K L],
      let Z := LieAlgebra.center K L
      let ι : Z →ₗ⁅K,L⁆ L := LieSubmodule.incl Z
      let π : L →ₗ⁅K,L⁆ L ⧸ Z := LieSubmodule.Quotient.mk' Z
      Function.Injective ι ∧
      Function.Surjective π ∧
      LinearMap.range ι.toLinearMap = LinearMap.ker π.toLinearMap ∧
      Function.Injective (cochainMap1 ι) ∧
      Function.Surjective (cochainMap1 π) ∧
      LinearMap.range (cochainMap1 ι) = LinearMap.ker (cochainMap1 π) ∧
      Function.Injective (cochainMap2 ι) ∧
      Function.Surjective (cochainMap2 π) ∧
      LinearMap.range (cochainMap2 ι) = LinearMap.ker (cochainMap2 π) ∧
      cochainMap1 ι ∘ₗ d01 K L Z = d01 K L L ∘ₗ ι.toLinearMap ∧
      cochainMap1 π ∘ₗ d01 K L L = d01 K L (L ⧸ Z) ∘ₗ π.toLinearMap ∧
      cochainMap2 ι ∘ₗ d₁₂ K L Z = d₁₂ K L L ∘ₗ cochainMap1 ι ∧
      cochainMap2 π ∘ₗ d₁₂ K L L = d₁₂ K L (L ⧸ Z) ∘ₗ cochainMap1 π ∧
      (∀ (a : twoCochain K L Z) (x y z : L),
        ι (d₂₃ K L Z a x y z) = d₂₃ K L L (cochainMap2 ι a) x y z) ∧
      (∀ (a : twoCochain K L L) (x y z : L),
        π (d₂₃ K L L a x y z) = d₂₃ K L (L ⧸ Z) (cochainMap2 π a) x y z)) ∧
    (∀ (K L : Type) [Field K] [LieRing L] [LieAlgebra K L],
      let Z := LieAlgebra.center K L
      let ι : Z →ₗ⁅K,L⁆ L := LieSubmodule.incl Z
      let π : L →ₗ⁅K,L⁆ L ⧸ Z := LieSubmodule.Quotient.mk' Z
      ∃ (ι0 : Z0 K L Z →ₗ[K] Z0 K L L)
        (π0 : Z0 K L L →ₗ[K] Z0 K L (L ⧸ Z))
        (δ0 : Z0 K L (L ⧸ Z) →ₗ[K] H1 K L Z)
        (ι1 : H1 K L Z →ₗ[K] H1 K L L)
        (π1 : H1 K L L →ₗ[K] H1 K L (L ⧸ Z))
        (δ1 : H1 K L (L ⧸ Z) →ₗ[K] H2 K L Z)
        (ι2 : H2 K L Z →ₗ[K] H2 K L L),
        (∀ z : Z0 K L Z, (ι0 z : L) = ι z.1) ∧
        (∀ x : Z0 K L L, (π0 x : L ⧸ Z) = π x.1) ∧
        (∀ (q : Z0 K L (L ⧸ Z)) (x : L) (c : Z1 K L Z),
          π x = q.1 → cochainMap1 ι c.1 = d01 K L L x →
          δ0 q = Submodule.Quotient.mk c) ∧
        (∀ (f : Z1 K L Z) (hf : cochainMap1 ι f.1 ∈ Z1 K L L),
          ι1 (Submodule.Quotient.mk f) = Submodule.Quotient.mk ⟨cochainMap1 ι f.1, hf⟩) ∧
        (∀ (f : Z1 K L L) (hf : cochainMap1 π f.1 ∈ Z1 K L (L ⧸ Z)),
          π1 (Submodule.Quotient.mk f) = Submodule.Quotient.mk ⟨cochainMap1 π f.1, hf⟩) ∧
        (∀ (f : Z1 K L (L ⧸ Z)) (g : oneCochain K L L) (c : twoCochain K L Z)
          (hc : twoCochainToAlt K L Z c ∈ Z2 K L Z),
          cochainMap1 π g = f.1 → cochainMap2 ι c = d₁₂ K L L g →
          δ1 (Submodule.Quotient.mk f) = Submodule.Quotient.mk ⟨twoCochainToAlt K L Z c, hc⟩) ∧
        (∀ (a : twoCochain K L Z) (ha : twoCochainToAlt K L Z a ∈ Z2 K L Z)
          (ha' : twoCochainToAlt K L L (cochainMap2 ι a) ∈ Z2 K L L),
          ι2 (Submodule.Quotient.mk ⟨twoCochainToAlt K L Z a, ha⟩) =
            Submodule.Quotient.mk ⟨twoCochainToAlt K L L (cochainMap2 ι a), ha'⟩) ∧
        Function.Bijective ι0 ∧
        π0 = 0 ∧
        Function.Injective δ0 ∧
        LinearMap.range δ0 = LinearMap.ker ι1 ∧
        LinearMap.range ι1 = LinearMap.ker π1 ∧
        LinearMap.range π1 = LinearMap.ker δ1 ∧
        LinearMap.range δ1 = LinearMap.ker ι2 ∧
        (Function.Bijective π1 ↔ Function.Surjective δ0 ∧ Function.Injective ι2) ∧
        (Function.Bijective π1 ↔ ι1 = 0 ∧ δ1 = 0)) ∧
    (∀ (K L : Type) [Field K] [LieRing L] [LieAlgebra K L],
      LieAlgebra.center K L = ⊥ →
      Subsingleton (Z0 K L (LieAlgebra.center K L)) ∧
      Subsingleton (H1 K L (LieAlgebra.center K L)) ∧
      Subsingleton (H2 K L (LieAlgebra.center K L))) ∧
    (∀ (K L : Type) [Field K] [LieRing L] [LieAlgebra K L],
      ⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ = ⊤ →
      Subsingleton (H1 K L (LieAlgebra.center K L))) ∧
    (∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra ℚ L),
      let Z := LieAlgebra.center ℚ L
      let ι : Z →ₗ⁅ℚ,L⁆ L := LieSubmodule.incl Z
      let π : L →ₗ⁅ℚ,L⁆ L ⧸ Z := LieSubmodule.Quotient.mk' Z
      Z ≠ ⊥ ∧
      Nontrivial (H1 ℚ L Z) ∧
      Nontrivial (H2 ℚ L Z) ∧
      ∃ (δ0 : Z0 ℚ L (L ⧸ Z) →ₗ[ℚ] H1 ℚ L Z)
        (ι1 : H1 ℚ L Z →ₗ[ℚ] H1 ℚ L L)
        (π1 : H1 ℚ L L →ₗ[ℚ] H1 ℚ L (L ⧸ Z))
        (δ1 : H1 ℚ L (L ⧸ Z) →ₗ[ℚ] H2 ℚ L Z),
        (∀ (f : Z1 ℚ L Z) (hf : cochainMap1 ι f.1 ∈ Z1 ℚ L L),
          ι1 (Submodule.Quotient.mk f) = Submodule.Quotient.mk ⟨cochainMap1 ι f.1, hf⟩) ∧
        (∀ (f : Z1 ℚ L L) (hf : cochainMap1 π f.1 ∈ Z1 ℚ L (L ⧸ Z)),
          π1 (Submodule.Quotient.mk f) = Submodule.Quotient.mk ⟨cochainMap1 π f.1, hf⟩) ∧
        Function.Bijective δ0 ∧
        ι1 = 0 ∧
        δ1 = 0 ∧
        Function.Bijective π1) := by
  sorry

end OMA.S_mo_144260
