import OMAStatements.S_mo_249258

/-!
# Reduction R3 for mo-249258: finite 2-groups versus the rest

Credit: @bigdegenenergy

The target asks whether every finite group `G` acting by isometries on a nonempty
proper uniquely geodesic metric space `X` has a common fixed point.

## Normal form (no loss of generality)

A proper metric space is second countable, hence separable, so by the Kuratowski
embedding it is isometric to a subset `S` of `ℓ^∞(ℕ, ℝ) = lp (fun _ : ℕ => ℝ) ⊤`.
Only the image `K` of `G` in the isometry group `S ≃ᵢ S` matters for fixed points,
and `K` is a finite subgroup. So the hypotheses are stated for a nonempty proper
uniquely geodesic `S ⊆ ℓ^∞` and a finite subgroup `K` of its isometry group. (This
also keeps `H1`, `H2` universe-monomorphic, so they apply at every universe level
of the target.)

## The split

We split according to whether `K` is a 2-group (`IsPGroup 2 K`).

* `H1` (provable now, classical): the statement for finite 2-groups of isometries.
  Sketch. For an involution `σ` and any `x`, let `γ` be the unique geodesic from `x`
  to `σ x`, of length `d`. Then `t ↦ σ (γ (d - t))` is again a distance-parametrized
  geodesic from `x` to `σ x` (since `σ² = 1` and `σ` is an isometry), so by uniqueness
  it equals `γ`. Hence the midpoint `γ (d/2)` is fixed by `σ`. For a general
  nontrivial finite 2-group, pick a central subgroup `Z = ⟨σ⟩` of order 2. `Fix(Z)` is
  nonempty (by the above) and closed, hence proper. It is geodesically convex: if
  `p, q` are fixed, then `σ ∘ γ` is a geodesic from `p` to `q`, so it equals `γ`.
  Hence `Fix(Z)` is uniquely geodesic. It is `K`-invariant because `Z` is central.
  `K ⧸ Z` acts on it by isometries, and induction on `|K|` finishes.
* `H2` (open remainder): the statement for finite isometry groups that are not
  2-groups, i.e. whose order has an odd prime divisor.

## Combination

Given `G` acting on `X`, embed `X` isometrically onto `S = range (kuratowskiEmbedding X)`.
Transport properness and unique geodesicity along the isometry `X ≃ᵢ S`, and let
`K = range ρ`, where `ρ : G →* (S ≃ᵢ S)` is the conjugated action. Apply `H1` or `H2`
according to whether `K` is a 2-group. A fixed point `a ∈ S` of `K` pulls back to a
`G`-fixed point of `X`.
-/

namespace OMA.R_mo_249258_R3

/-- Special case: finite 2-groups of isometries have a common fixed point. -/
def H1 : Prop :=
  ∀ (S : Set (lp (fun _ : ℕ => ℝ) ⊤)) [ProperSpace S] [Nonempty S] (K : Subgroup (S ≃ᵢ S)),
    Finite K → IsPGroup 2 K → OMA.S_mo_249258.UniquelyGeodesic S →
      ∃ x : S, ∀ g ∈ K, g x = x

/-- Open remainder: finite isometry groups which are not 2-groups. -/
def H2 : Prop :=
  ∀ (S : Set (lp (fun _ : ℕ => ℝ) ⊤)) [ProperSpace S] [Nonempty S] (K : Subgroup (S ≃ᵢ S)),
    Finite K → ¬ IsPGroup 2 K → OMA.S_mo_249258.UniquelyGeodesic S →
      ∃ x : S, ∀ g ∈ K, g x = x

/-- Unique geodesics with the length given as a separate variable. -/
lemma ug_len {X : Type*} [MetricSpace X] (h : OMA.S_mo_249258.UniquelyGeodesic X)
    (x y : X) (r : ℝ) (hr : dist x y = r) (h0 : 0 ≤ r) :
    ∃! γ : Set.Icc (0 : ℝ) r → X,
      Isometry γ ∧ γ ⟨0, le_rfl, h0⟩ = x ∧ γ ⟨r, h0, le_rfl⟩ = y := by
  subst hr
  exact h x y

/-- Unique geodesicity is invariant under isometric equivalence. -/
lemma ug_transfer {X Y : Type*} [MetricSpace X] [MetricSpace Y] (φ : X ≃ᵢ Y)
    (h : OMA.S_mo_249258.UniquelyGeodesic X) : OMA.S_mo_249258.UniquelyGeodesic Y := by
  intro a b
  obtain ⟨γ, ⟨hγi, hγ0, hγ1⟩, huniq⟩ :=
    ug_len h (φ.symm a) (φ.symm b) (dist a b) (φ.symm.dist_eq a b) dist_nonneg
  refine ⟨φ ∘ γ, ⟨φ.isometry.comp hγi, ?_, ?_⟩, ?_⟩
  · simp [hγ0]
  · simp [hγ1]
  · rintro δ ⟨hδi, hδ0, hδ1⟩
    have hδ := huniq (φ.symm ∘ δ) ⟨φ.symm.isometry.comp hδi, by simp [hδ0], by simp [hδ1]⟩
    funext t
    rw [← hδ]
    simp

theorem main : H1 → H2 → type_of% @OMA.S_mo_249258.main := by
  intro h1 h2 G _ _ X _ _ _ _ hU hI
  have he : Isometry (kuratowskiEmbedding X) := kuratowskiEmbedding.isometry X
  let S : Set (lp (fun _ : ℕ => ℝ) ⊤) := Set.range (kuratowskiEmbedding X)
  let φ : X ≃ᵢ S := he.isometryEquivOnRange
  haveI : ProperSpace S := ⟨fun a r => by
    have hc := (isCompact_closedBall (φ.symm a) r).image φ.continuous
    rwa [φ.image_closedBall, φ.apply_symm_apply] at hc⟩
  haveI : Nonempty S := ⟨φ (Classical.arbitrary X)⟩
  have hUS : OMA.S_mo_249258.UniquelyGeodesic S := ug_transfer φ hU
  let σ : G → (X ≃ᵢ X) := fun g => IsometryEquiv.mk (MulAction.toPerm g) (hI g)
  have hσ : ∀ g x, σ g x = g • x := fun _ _ => rfl
  let ρ : G →* (S ≃ᵢ S) :=
    { toFun := fun g => (φ.symm.trans (σ g)).trans φ
      map_one' := by
        ext x
        simp [hσ]
      map_mul' := by
        intro g h
        ext x
        simp [hσ, mul_smul] }
  haveI : Finite ρ.range := Finite.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
  have key : ∀ a : S, (∀ k ∈ ρ.range, k a = a) → ∃ x : X, ∀ g : G, g • x = x := by
    intro a ha
    refine ⟨φ.symm a, fun g => ?_⟩
    have hk := congrArg φ.symm (ha (ρ g) ⟨g, rfl⟩)
    rw [← hσ]
    simpa [ρ] using hk
  by_cases hp : IsPGroup 2 ρ.range
  · obtain ⟨a, ha⟩ := h1 S ρ.range inferInstance hp hUS
    exact key a ha
  · obtain ⟨a, ha⟩ := h2 S ρ.range inferInstance hp hUS
    exact key a ha

end OMA.R_mo_249258_R3
