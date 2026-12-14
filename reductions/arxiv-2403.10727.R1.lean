import OMAStatements.S_arxiv_2403_10727
import Mathlib

/-!
# Reduction of Existence of Gorenstein Projective Precovers (`arxiv-2403.10727`)

Credit: @bigdegenenergy

We reduce the existence of Gorenstein projective precovers over arbitrary rings to two
independent homological statements:

* `H1` (Holm 2004, Prop. 2.27): Over any ring `R`, every Gorenstein projective left `R`-module
  of finite projective dimension is projective.
* `H2` (Open Gorenstein-nontrivial remainder): Over any ring `R` that admits a Gorenstein
  projective left `R`-module of infinite projective dimension, every left `R`-module admits a
  Gorenstein projective precover.

In this reduction file we prove constructively that every projective left `R`-module `G` is
Gorenstein projective via the periodic split complete projective resolution
`... → G × G → G × G → G × G → ...` with differential `(x, y) ↦ (y, 0)`, and that whenever
every Gorenstein projective left `R`-module over `R` is projective, the canonical free
presentation `Finsupp.linearCombination R id : (M →₀ R) →ₗ[R] M` is a Gorenstein projective
precover of `M`. Combining this with `H1` resolves Gorenstein projective precovers for all
rings over which every Gorenstein projective left `R`-module has finite projective dimension
(including all rings of finite left global dimension such as fields, semisimple rings, PIDs,
Dedekind domains, hereditary rings, and polynomial rings over fields, as well as CM-free rings),
leaving `H2` as the complementary open remainder.
-/

namespace OMA.R_arxiv_2403_10727_R1

/-- Holm's theorem: over any ring `R`, every Gorenstein projective left `R`-module of finite
projective dimension is projective. -/
def H1 : Prop :=
  ∀ (R : Type) [Ring R] (G : Type) [AddCommGroup G] [Module R G],
    OMA.S_arxiv_2403_10727.IsGorensteinProjective R G →
    (∃ n : ℕ, CategoryTheory.HasProjectiveDimensionLE (ModuleCat.of R G) n) →
    Module.Projective R G

/-- Open remainder: every left `R`-module admits a Gorenstein projective precover whenever `R`
possesses a Gorenstein projective left `R`-module of infinite projective dimension. -/
def H2 : Prop :=
  ∀ (R : Type) [Ring R],
    (∃ N : ModuleCat.{0} R,
      OMA.S_arxiv_2403_10727.IsGorensteinProjective R N ∧
      ∀ n : ℕ, ¬ CategoryTheory.HasProjectiveDimensionLE N n) →
    ∀ (M : Type) [AddCommGroup M] [Module R M],
      OMA.S_arxiv_2403_10727.HasGorensteinProjectivePrecover R M

/-- Every projective left `R`-module `G` is Gorenstein projective, witnessed by the 1-periodic
split complete projective resolution `... → G × G → G × G → ...` with `d (x, y) = (y, 0)`. -/
lemma isGorensteinProjective_of_projective (R : Type) [Ring R]
    (G : Type) [AddCommGroup G] [Module R G] [Module.Projective R G] :
    OMA.S_arxiv_2403_10727.IsGorensteinProjective R G := by
  let δ : (G × G) →ₗ[R] (G × G) := (LinearMap.inl R G G).comp (LinearMap.snd R G G)
  have hδ_ker : ∀ z : G × G, z ∈ LinearMap.ker δ ↔ z.2 = 0 := by
    rintro ⟨x, y⟩
    simp [δ, LinearMap.mem_ker, Prod.ext_iff]
  let C : OMA.S_arxiv_2403_10727.CompleteProjectiveResolution R :=
    { P := fun _ => G × G
      addCommGroup := fun _ => inferInstance
      module := fun _ => inferInstance
      projective := fun _ => inferInstance
      d := fun _ => δ
      exact := fun _ => by
        ext ⟨x, y⟩
        simp only [hδ_ker, LinearMap.mem_range]
        constructor
        · intro hy
          exact ⟨(0, x), by simp [δ, hy]⟩
        · rintro ⟨⟨u, v⟩, h⟩
          simp only [δ, LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.inl_apply,
            Prod.mk.injEq] at h
          exact h.2.symm
      hom_exact := fun Q _ _ _ _ f hf => by
        refine ⟨(f.comp (LinearMap.inr R G G)).comp (LinearMap.fst R G G), ?_⟩
        apply LinearMap.ext
        rintro ⟨x, y⟩
        simp only [δ, LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.snd_apply,
          LinearMap.fst_apply, LinearMap.inr_apply]
        have hfx0 : f (x, 0) = 0 := by
          have h0 := LinearMap.congr_fun hf (0, x)
          simpa [δ] using h0
        have hsplit : (x, y) = (x, (0 : G)) + ((0 : G), y) := by
          ext <;> simp
        rw [hsplit, f.map_add, hfx0, zero_add] }
  refine ⟨C, ⟨{
    toFun := fun x => ⟨(x, 0), (hδ_ker (x, 0)).mpr rfl⟩
    map_add' := fun x y => by ext <;> simp [C]
    map_smul' := fun r x => by ext <;> simp [C]
    invFun := fun z => z.1.1
    left_inv := fun _ => rfl
    right_inv := fun ⟨⟨x, y⟩, hz⟩ => by
      have hy : y = 0 := (hδ_ker (x, y)).mp hz
      subst hy
      rfl
  }⟩⟩

/-- Over any ring `R` in which every Gorenstein projective left `R`-module is projective, the
canonical surjection `(M →₀ R) →ₗ[R] M` is a Gorenstein projective precover of `M`. -/
lemma hasGorensteinProjectivePrecover_of_forall_projective (R : Type) [Ring R]
    (hproj : ∀ (G' : Type) [AddCommGroup G'] [Module R G'],
      OMA.S_arxiv_2403_10727.IsGorensteinProjective R G' → Module.Projective R G')
    (M : Type) [AddCommGroup M] [Module R M] :
    OMA.S_arxiv_2403_10727.HasGorensteinProjectivePrecover R M := by
  refine ⟨M →₀ R, inferInstance, inferInstance,
    isGorensteinProjective_of_projective R (M →₀ R),
    Finsupp.linearCombination R (id : M → M), ?_⟩
  intro G' _ _ hG' f
  have : Module.Projective R G' := hproj G' hG'
  exact Module.projective_lifting_property
    (Finsupp.linearCombination R (id : M → M)) f
    (fun m => ⟨Finsupp.single m 1, by simp⟩)

/-- Under `H1`, any ring `R` over which every Gorenstein projective left `R`-module has finite
projective dimension admits Gorenstein projective precovers for all left `R`-modules. -/
lemma hasGorensteinProjectivePrecover_of_forall_finite_projDim (h1 : H1)
    (R : Type) [Ring R]
    (hfin : ∀ (G' : Type) [AddCommGroup G'] [Module R G'],
      OMA.S_arxiv_2403_10727.IsGorensteinProjective R G' →
      ∃ n : ℕ, CategoryTheory.HasProjectiveDimensionLE (ModuleCat.of R G') n)
    (M : Type) [AddCommGroup M] [Module R M] :
    OMA.S_arxiv_2403_10727.HasGorensteinProjectivePrecover R M :=
  hasGorensteinProjectivePrecover_of_forall_projective R
    (fun G' _ _ hG' => h1 R G' hG' (hfin G' hG')) M

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2403_10727.main := by
  intro h1 h2 R _ M _ _
  by_cases h : ∃ N : ModuleCat.{0} R,
      OMA.S_arxiv_2403_10727.IsGorensteinProjective R N ∧
      ∀ n : ℕ, ¬ CategoryTheory.HasProjectiveDimensionLE N n
  · exact h2 R h M
  · refine hasGorensteinProjectivePrecover_of_forall_finite_projDim h1 R ?_ M
    intro G' _ _ hG'
    by_contra hinf
    exact h ⟨ModuleCat.of R G', hG', fun n hn => hinf ⟨n, hn⟩⟩

end OMA.R_arxiv_2403_10727_R1
