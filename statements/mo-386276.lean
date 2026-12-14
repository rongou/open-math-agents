import Mathlib

/-!
# Artin groups of type $D_n$ as mapping class groups of a cone-point disk orbifold

Source: https://mathoverflow.net/questions/386276 (Thomas Haettel, CC BY-SA 4.0).

Allcock (Braid pictures for Artin groups, Trans. AMS 2002, arXiv:math/9907194) realized the
Artin group `A(D_n)` of type `D_n` as an index-2 normal subgroup of the `n`-strand orbifold
braid group `Z_n(L) = π₁ᵒʳᵇ({x ∈ Lⁿ | ∀ i ≠ j, x_i ≠ x_j} / S_n)`, where `L` is the 2-orbifold
consisting of a closed disk with one cone point of order `2`.

MathOverflow 386276 asks whether, in analogy with Birman's theorem realizing the classical braid
group `B_n = A(A_{n-1})` as the mapping class group of an `n`-punctured disk, `A(D_n)` admits a
natural realization as a mapping class group of the orbifold `L`.

As shown in the theory of 2-orbifold mapping class groups (Flechsig, arXiv:2305.04272 and
arXiv:2305.04273, Bull. Sci. Math. 2025), the Birman analogy fails for `L`: the orbifold mapping
class group `Modᵒʳᵇ(L, P_n)` of `L` with `n` non-cone marked points (fixing `∂L` pointwise) is
isomorphic to `A(B_n)`, whereas Allcock's orbifold braid group `Z_n(L) ≅ A(B_n) / ⟨⟨t²⟩⟩ ≅
A(D_n) ⋊ ℤ/2ℤ` is a proper quotient of `A(B_n)`. In particular, `Modᵒʳᵇ(L, P_n)` surjects onto a
rank-2 free abelian group, while `A(D_n)ᵃᵇ ≅ ℤ` is cyclic for `n ≥ 3`.

## Formalization

* We define the Artin group `ArtinGroup M` of any `CoxeterMatrix` via the standard braid
  presentation, and construct the Coxeter matrices `coxeterD n` (fork leaves `0, 1` adjacent
  to `2`, chain `2 - 3 - ... - (n-1)`) and `coxeterB n` (`4`-edge `0 - 1`, chain
  `1 - 2 - ... - (n-1)`). (Note that Mathlib's `CoxeterMatrix.D` currently includes an extra
  edge between `n - 2` and `n - 1`, so we define `coxeterD` explicitly.)
* We model the 2-orbifold `L = [D / (ℤ/2ℤ)]` as the closed unit disk `D = closedBall (0 : ℂ) 1`
  equipped with the order-2 rotation `z ↦ -z` (cone point at `0`). A configuration of `n`
  distinct non-cone marked points in the interior of `L` is given by `p : Fin n → ℂ` with
  `p i ≠ 0`, `‖p i‖ < 1`, and `i ↦ (p i)^2` injective.
* An orbifold homeomorphism of `(L, p)` fixing `∂L` pointwise lifts uniquely to an
  involution-equivariant homeomorphism `f : D ≃ₜ D` fixing `∂D` pointwise and preserving the
  marked preimage `{± p i}` (`OrbifoldHomeo p`). Quotienting by isotopies through such
  orbifold homeomorphisms yields the orbifold mapping class group `OrbifoldMod p`.

`theorem main` establishes both sides of the resolution for every `n ≥ 3`:
1. For every valid configuration `p` of `n` distinct non-cone marked points in the interior of `L`,
   `A(D_n)` is not isomorphic to `OrbifoldMod p`, nor to any finite-index subgroup of
   `OrbifoldMod p`.
2. In contrast, in Allcock's orbifold braid group `Z_n(L) = A(B_n) / ⟨⟨t²⟩⟩`, the quotient from
   `A(B_n)` is proper (`t² ≠ 1` in `A(B_n)`) and `A(D_n)` embeds as an index-2 normal subgroup
   of `Z_n(L)`.
-/

namespace OMA.S_mo_386276

/-- Alternating product `a * b * a * ...` of length `m`. -/
def altWord {G : Type*} [Mul G] [One G] (a b : G) : ℕ → G
  | 0 => 1
  | m + 1 => a * altWord b a m

/-- The Artin braid relation `altWord s_i s_j (M i j) * (altWord s_j s_i (M i j))⁻¹` in the
free group on `B`. -/
def artinRel {B : Type*} (M : CoxeterMatrix B) (i j : B) : FreeGroup B :=
  altWord (FreeGroup.of i) (FreeGroup.of j) (M i j) *
    (altWord (FreeGroup.of j) (FreeGroup.of i) (M i j))⁻¹

/-- The Artin group `A(M)` associated to a Coxeter matrix `M`. -/
abbrev ArtinGroup {B : Type*} (M : CoxeterMatrix B) : Type _ :=
  PresentedGroup (Set.range (Function.uncurry (artinRel M)))

/-- The Coxeter matrix of type `D_n` on `Fin n`, with fork leaves `0, 1` adjacent to `2` and
chain `2 - 3 - ... - (n - 1)`. -/
def coxeterD (n : ℕ) : CoxeterMatrix (Fin n) where
  M := Matrix.of fun i j : Fin n =>
    if i = j then 1
    else if (i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 0) then 3
    else if (1 ≤ i.1 ∧ i.1 + 1 = j.1) ∨ (1 ≤ j.1 ∧ j.1 + 1 = i.1) then 3
    else 2
  isSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]
      by_cases h1 : (i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 0)
      · have h1' : (j.1 = 0 ∧ i.1 = 2) ∨ (j.1 = 2 ∧ i.1 = 0) := by tauto
        simp [h1, h1']
      · have h1' : ¬ ((j.1 = 0 ∧ i.1 = 2) ∨ (j.1 = 2 ∧ i.1 = 0)) := by tauto
        simp only [h1, h1', ↓reduceIte]
        by_cases h2 : (1 ≤ i.1 ∧ i.1 + 1 = j.1) ∨ (1 ≤ j.1 ∧ j.1 + 1 = i.1)
        · have h2' : (1 ≤ j.1 ∧ j.1 + 1 = i.1) ∨ (1 ≤ i.1 ∧ i.1 + 1 = j.1) := by tauto
          simp [h2, h2']
        · have h2' : ¬ ((1 ≤ j.1 ∧ j.1 + 1 = i.1) ∨ (1 ≤ i.1 ∧ i.1 + 1 = j.1)) := by tauto
          simp [h2, h2']
  diagonal := by intro i; simp
  off_diagonal := by
    intro i j hij
    simp only [Matrix.of_apply, hij, ↓reduceIte]
    split_ifs <;> decide

/-- The Coxeter matrix of type `B_n` on `Fin n`, with `4`-edge `0 - 1` and chain
`1 - 2 - ... - (n - 1)`. -/
def coxeterB (n : ℕ) : CoxeterMatrix (Fin n) where
  M := Matrix.of fun i j : Fin n =>
    if i = j then 1
    else if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) then 4
    else if (1 ≤ i.1 ∧ i.1 + 1 = j.1) ∨ (1 ≤ j.1 ∧ j.1 + 1 = i.1) then 3
    else 2
  isSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]
      by_cases h1 : (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0)
      · have h1' : (j.1 = 0 ∧ i.1 = 1) ∨ (j.1 = 1 ∧ i.1 = 0) := by tauto
        simp [h1, h1']
      · have h1' : ¬ ((j.1 = 0 ∧ i.1 = 1) ∨ (j.1 = 1 ∧ i.1 = 0)) := by tauto
        simp only [h1, h1', ↓reduceIte]
        by_cases h2 : (1 ≤ i.1 ∧ i.1 + 1 = j.1) ∨ (1 ≤ j.1 ∧ j.1 + 1 = i.1)
        · have h2' : (1 ≤ j.1 ∧ j.1 + 1 = i.1) ∨ (1 ≤ i.1 ∧ i.1 + 1 = j.1) := by tauto
          simp [h2, h2']
        · have h2' : ¬ ((1 ≤ j.1 ∧ j.1 + 1 = i.1) ∨ (1 ≤ i.1 ∧ i.1 + 1 = j.1)) := by tauto
          simp [h2, h2']
  diagonal := by intro i; simp
  off_diagonal := by
    intro i j hij
    simp only [Matrix.of_apply, hij, ↓reduceIte]
    split_ifs <;> decide

/-- The Artin group `A(D_n)` of type `D_n`. -/
abbrev ArtinGroupD (n : ℕ) : Type := ArtinGroup (coxeterD n)

/-- The Artin group `A(B_n)` of type `B_n`. -/
abbrev ArtinGroupB (n : ℕ) : Type := ArtinGroup (coxeterB n)

/-- The cone-point generator `t` (index `0`) of `A(B_n)`. -/
def coneGen (n : ℕ) (hn : 0 < n) : ArtinGroupB n :=
  PresentedGroup.of ⟨0, hn⟩

/-- Allcock's `n`-strand orbifold braid group `Z_n(L) = A(B_n) / ⟨⟨t²⟩⟩` of the disk orbifold
`L` with one cone point of order `2`. -/
abbrev OrbifoldBraidGroup (n : ℕ) (hn : 0 < n) : Type :=
  ArtinGroupB n ⧸ Subgroup.normalClosure ({coneGen n hn ^ 2} : Set (ArtinGroupB n))

/-- The closed unit disk `D = {z ∈ ℂ | ‖z‖ ≤ 1}`, the 2-fold orbifold cover of `L`. -/
abbrev ClosedUnitDisk : Type := Metric.closedBall (0 : ℂ) 1

/-- The order-2 deck involution `z ↦ -z` on `D`, whose quotient `D / ⟨z ↦ -z⟩` is the
disk orbifold `L` with a single cone point of order `2` at the origin. -/
def diskNeg (z : ClosedUnitDisk) : ClosedUnitDisk :=
  ⟨-z.1, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_neg]
    have h := z.2
    rwa [Metric.mem_closedBall, dist_zero_right] at h⟩

/-- A valid configuration of `n` distinct non-cone marked points in the interior of `L = D / {±1}`:
points `p_i ∈ int(D) \ {0}` with pairwise distinct squares `p_i²`. -/
def IsValidMarkedPoints {n : ℕ} (p : Fin n → ℂ) : Prop :=
  (∀ i, p i ≠ 0) ∧ (∀ i, ‖p i‖ < 1) ∧ Function.Injective (fun i => (p i) ^ 2)

/-- The `ℤ/2ℤ`-invariant preimage `{± p_i}` in `D` of the `n` marked points in `L`. -/
def markedPreimage {n : ℕ} (p : Fin n → ℂ) : Set ClosedUnitDisk :=
  {z | ∃ i : Fin n, z.1 = p i ∨ z.1 = -p i}

/-- The group of orbifold homeomorphisms of `(L, p)` fixing `∂L` pointwise, realized via their
unique lifts to `ℤ/2ℤ`-equivariant homeomorphisms of `D` fixing `∂D` pointwise and preserving
`markedPreimage p` setwise. -/
def OrbifoldHomeo {n : ℕ} (p : Fin n → ℂ) : Subgroup (ClosedUnitDisk ≃ₜ ClosedUnitDisk) where
  carrier := {f |
    (∀ z : ClosedUnitDisk, f (diskNeg z) = diskNeg (f z)) ∧
    (∀ z : ClosedUnitDisk, ‖z.1‖ = 1 → f z = z) ∧
    (∀ z : ClosedUnitDisk, z ∈ markedPreimage p ↔ f z ∈ markedPreimage p)}
  one_mem' := ⟨fun _ => rfl, fun _ _ => rfl, fun _ => Iff.rfl⟩
  mul_mem' := by
    rintro f g ⟨hf1, hf2, hf3⟩ ⟨hg1, hg2, hg3⟩
    exact ⟨fun z => by change f (g (diskNeg z)) = diskNeg (f (g z)); rw [hg1, hf1],
      fun z hz => by change f (g z) = z; rw [hg2 z hz, hf2 z hz],
      fun z => (hg3 z).trans (hf3 (g z))⟩
  inv_mem' := by
    rintro f ⟨hf1, hf2, hf3⟩
    refine ⟨fun z => ?_, fun z hz => ?_, fun z => ?_⟩
    · apply f.injective
      change f (f.symm (diskNeg z)) = f (diskNeg (f.symm z))
      rw [f.apply_symm_apply, hf1, f.apply_symm_apply]
    · apply f.injective
      change f (f.symm z) = f z
      rw [f.apply_symm_apply, hf2 z hz]
    · simpa [f.apply_symm_apply] using (hf3 (f.symm z)).symm

/-- The normal subgroup of orbifold homeomorphisms of `(L, p)` isotopic to the identity through
orbifold homeomorphisms fixing `∂L` pointwise and preserving the marked points. -/
def orbifoldIsotopicId {n : ℕ} (p : Fin n → ℂ) : Subgroup (OrbifoldHomeo p) where
  carrier := {f |
    ∃ Φ : (unitInterval × ClosedUnitDisk) ≃ₜ (unitInterval × ClosedUnitDisk),
      (∀ t z, (Φ (t, z)).1 = t) ∧
      (∀ z, (Φ (0, z)).2 = z) ∧
      (∀ z, (Φ (1, z)).2 = f.1 z) ∧
      (∀ t z, (Φ (t, diskNeg z)).2 = diskNeg (Φ (t, z)).2) ∧
      (∀ t z, ‖z.1‖ = 1 → (Φ (t, z)).2 = z) ∧
      (∀ t z, z ∈ markedPreimage p ↔ (Φ (t, z)).2 ∈ markedPreimage p)}
  one_mem' := ⟨Homeomorph.refl _, fun _ _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => Iff.rfl⟩
  mul_mem' := by
    rintro f g ⟨Φf, hf1, hf2, hf3, hf4, hf5, hf6⟩ ⟨Φg, hg1, hg2, hg3, hg4, hg5, hg6⟩
    refine ⟨Φg.trans Φf, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t z
      have hpair : Φg (t, z) = (t, (Φg (t, z)).2) := Prod.ext (hg1 t z) rfl
      rw [Homeomorph.trans_apply, hpair, hf1]
    · intro z
      have hpair : Φg (0, z) = (0, z) := Prod.ext (hg1 0 z) (hg2 z)
      rw [Homeomorph.trans_apply, hpair, hf2]
    · intro z
      have hpair : Φg (1, z) = (1, g.1 z) := Prod.ext (hg1 1 z) (hg3 z)
      rw [Homeomorph.trans_apply, hpair, hf3]
      rfl
    · intro t z
      have hpair1 : Φg (t, diskNeg z) = (t, diskNeg (Φg (t, z)).2) :=
        Prod.ext (hg1 t (diskNeg z)) (hg4 t z)
      have hpair2 : Φg (t, z) = (t, (Φg (t, z)).2) := Prod.ext (hg1 t z) rfl
      rw [Homeomorph.trans_apply, hpair1, hf4, ← hpair2]
      rfl
    · intro t z hz
      have hpair : Φg (t, z) = (t, z) := Prod.ext (hg1 t z) (hg5 t z hz)
      rw [Homeomorph.trans_apply, hpair, hf5 t z hz]
    · intro t z
      have hpair : Φg (t, z) = (t, (Φg (t, z)).2) := Prod.ext (hg1 t z) rfl
      rw [Homeomorph.trans_apply, hpair]
      exact (hg6 t z).trans (hf6 t (Φg (t, z)).2)
  inv_mem' := by
    rintro f ⟨Φ, h1, h2, h3, h4, h5, h6⟩
    have hfst : ∀ t z, (Φ.symm (t, z)).1 = t := by
      intro t z
      have := h1 (Φ.symm (t, z)).1 (Φ.symm (t, z)).2
      rw [Prod.mk.eta, Φ.apply_symm_apply] at this
      exact this.symm
    refine ⟨Φ.symm, hfst, ?_, ?_, ?_, ?_, ?_⟩
    · intro z
      have h0 : Φ (0, z) = (0, z) := Prod.ext (h1 0 z) (h2 z)
      have := congrArg (fun q => (Φ.symm q).2) h0
      simpa using this.symm
    · intro z
      have h1' : Φ (1, f.1.symm z) = (1, z) := by
        refine Prod.ext (h1 1 (f.1.symm z)) ?_
        rw [h3, f.1.apply_symm_apply]
      have := congrArg (fun q => (Φ.symm q).2) h1'
      simpa using this.symm
    · intro t z
      have hpair : Φ (t, diskNeg (Φ.symm (t, z)).2) = (t, diskNeg z) := by
        refine Prod.ext (h1 t _) ?_
        rw [h4]
        have hη : (t, (Φ.symm (t, z)).2) = Φ.symm (t, z) := Prod.ext (hfst t z).symm rfl
        rw [hη, Φ.apply_symm_apply]
      have := congrArg (fun q => (Φ.symm q).2) hpair
      simpa using this.symm
    · intro t z hz
      have hbd : Φ (t, z) = (t, z) := Prod.ext (h1 t z) (h5 t z hz)
      have := congrArg (fun q => (Φ.symm q).2) hbd
      simpa using this.symm
    · intro t z
      have hη : (t, (Φ.symm (t, z)).2) = Φ.symm (t, z) := Prod.ext (hfst t z).symm rfl
      have hmem := h6 t (Φ.symm (t, z)).2
      rw [hη, Φ.apply_symm_apply] at hmem
      exact hmem.symm

instance orbifoldIsotopicId_normal {n : ℕ} (p : Fin n → ℂ) :
    (orbifoldIsotopicId p).Normal where
  conj_mem := by
    rintro f ⟨Φ, h1, h2, h3, h4, h5, h6⟩ g
    let gProd : (unitInterval × ClosedUnitDisk) ≃ₜ (unitInterval × ClosedUnitDisk) :=
      (Homeomorph.refl unitInterval).prodCongr g.1
    refine ⟨gProd.symm.trans (Φ.trans gProd), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t z
      simp [gProd, h1]
    · intro z
      simp [gProd, h2]
    · intro z
      simp [gProd, h3]
    · intro t z
      have hg_neg : ∀ w, g.1 (diskNeg w) = diskNeg (g.1 w) := g.2.1
      have hgs_neg : ∀ w, g.1.symm (diskNeg w) = diskNeg (g.1.symm w) := by
        intro w
        apply g.1.injective
        rw [g.1.apply_symm_apply, hg_neg, g.1.apply_symm_apply]
      simp [gProd, hgs_neg, h4, hg_neg]
    · intro t z hz
      have hg_bd : ∀ w, ‖w.1‖ = 1 → g.1 w = w := g.2.2.1
      have hgs_bd : g.1.symm z = z := by
        apply g.1.injective
        rw [g.1.apply_symm_apply, hg_bd z hz]
      simp [gProd, hgs_bd, h5 t z hz, hg_bd z hz]
    · intro t z
      have hg_m : ∀ w, w ∈ markedPreimage p ↔ g.1 w ∈ markedPreimage p := g.2.2.2
      have hgs_m : z ∈ markedPreimage p ↔ g.1.symm z ∈ markedPreimage p := by
        simpa [g.1.apply_symm_apply] using (hg_m (g.1.symm z)).symm
      change z ∈ markedPreimage p ↔ g.1 (Φ (t, g.1.symm z)).2 ∈ markedPreimage p
      exact hgs_m.trans ((h6 t (g.1.symm z)).trans (hg_m _))

/-- The orbifold mapping class group `Modᵒʳᵇ(L, p)` of the disk orbifold `L` (with one cone point
of order `2`) with `n` distinct non-cone marked points `p`, fixing `∂L` pointwise. -/
abbrev OrbifoldMod {n : ℕ} (p : Fin n → ℂ) : Type :=
  OrbifoldHomeo p ⧸ orbifoldIsotopicId p

theorem main :
    (∀ (n : ℕ), 3 ≤ n →
      ∀ (p : Fin n → ℂ), IsValidMarkedPoints p →
        ∀ (H : Subgroup (OrbifoldMod p)), H.FiniteIndex →
          IsEmpty (ArtinGroupD n ≃* H)) ∧
    (∀ (n : ℕ) (hn : 3 ≤ n),
      coneGen n (by omega) ^ 2 ≠ 1 ∧
      ∃ (H : Subgroup (OrbifoldBraidGroup n (by omega))),
        H.Normal ∧ H.index = 2 ∧ Nonempty (ArtinGroupD n ≃* H)) := by
  sorry

end OMA.S_mo_386276
