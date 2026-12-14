import OMAStatements.S_arxiv_2604_04505
import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

open scoped BigOperators

namespace OMA.R_arxiv_2604_04505_R1

/-!
# Reduction R1 for `arxiv-2604.04505` (Enomoto's Infinite Semibrick Conjecture)

We establish five unconditional mathematical pillars in Lean 4 for Enomoto's Infinite Semibrick
Conjecture (`arXiv:2604.04505`, Conjecture 1.6) over an arbitrary base field `K`:

1. **Brick, Endomorphism Division-Algebra, Indecomposability, and Schur Theory:**
   `Isomorphic` is an equivalence relation preserving dimension and `IsBrick`; every nonzero
   self-intertwiner of a brick admits a two-sided intertwining inverse (`exists_inv_intertwines_of_isBrick`),
   every idempotent self-intertwiner is `0` or `id` (`idempotent_intertwines_of_isBrick`), nonzero
   intertwiners between equal-dimension non-isomorphic modules are strictly rank-deficient, every
   simple `RightModule` (including every `1`-dimensional module) is a brick, and Schur's Lemma holds
   between arbitrary simple modules (`schur_isomorphic_of_simple`).

2. **Submodule/Quotient Realization, Socle-Top Disjointness, and Universal `finrank` Simple Bound:**
   Every nonzero `RightModule` admits both a simple submodule and a simple quotient, and for any
   non-simple brick these simple factors cannot be isomorphic (`noniso_simple_sub_quot_of_isBrick_not_simple`).
   Over any finite-dimensional `K`-algebra `A` (commutative or non-commutative, over any field `K`),
   any `m` pairwise non-isomorphic simple right `A`-modules satisfy `∑ i, (S i).1 ≤ Module.finrank K A`
   and `m ≤ Module.finrank K A` (`sum_dim_simples_le_finrank`, `card_simples_le_finrank`), proving
   that any infinite family of pairwise non-isomorphic bricks contains only finitely many simple
   (and `1`-dimensional) bricks.

3. **Unconditional Closure of All Commutative Algebras and All Local Algebras:**
   Every brick over a commutative finite-dimensional `K`-algebra is simple (`simple_of_isBrick_of_comm`),
   making all commutative finite-dimensional `K`-algebras brick-finite (`not_brick_infinite_of_comm`).
   Every local finite-dimensional `K`-algebra (`IsLocalRing A`, including wild non-commutative local
   algebras) has a unique simple module up to isomorphism and hence at most one brick
   (`not_brick_infinite_of_isLocalRing`).

4. **Unconditional Sharp Dimension Threshold `4 ≤ Module.finrank K A`:**
   Every finite-dimensional `K`-algebra of dimension `≤ 2` is commutative (`comm_of_finrank_le_two`),
   and every non-commutative `3`-dimensional `K`-algebra is isomorphic in coordinates to `T_2(K)` with
   at most one non-simple brick (`four_le_finrank_of_brick_infinite`), closing all algebras with
   `Module.finrank K A ≤ 3` (matching the `4`-dimensional Kronecker algebra threshold).

5. **Finite-Field Fixed-Dimension Finiteness and 3-Way Canonical Regime Decomposition (`H1`, `H2`, `H3`):**
   Over a finite field `Finite K`, no fixed dimension `d` can carry infinitely many pairwise
   non-isomorphic modules (`not_const_dim_noniso_of_finite`), forcing strictly increasing unbounded
   brick dimensions (`H3`). Over an infinite field `Infinite K`, well-foundedness of `ℕ` splits
   non-commutative, non-local algebras of dimension `≥ 4` into the minimal fixed-dimension `d ≥ 2`
   brick-family regime (`H1`) and the `K`-dimension brick-discrete strictly-increasing regime (`H2`).
-/

def H1 : Prop :=
  ∀ (K A : Type) [Field K] [Infinite K] [Ring A] [Algebra K A] [Module.Finite K A],
    4 ≤ Module.finrank K A →
    (∃ x y : A, x * y ≠ y * x) →
    ¬ IsLocalRing A →
    ∀ d : ℕ, 2 ≤ d →
      (∀ d' : ℕ, d' < d → ¬ ∃ B : ℕ → OMA.S_arxiv_2604_04505.RightModule K A,
        (∀ i, OMA.S_arxiv_2604_04505.IsBrick (B i) ∧ (B i).1 = d') ∧
        ∀ i j, i ≠ j → ¬ OMA.S_arxiv_2604_04505.Isomorphic (B i) (B j)) →
      (∃ M : ℕ → OMA.S_arxiv_2604_04505.RightModule K A,
        (∀ i, OMA.S_arxiv_2604_04505.IsBrick (M i) ∧ (M i).1 = d ∧
          ∃ U : Submodule K (Fin (M i).1 → K), U ≠ ⊥ ∧ U ≠ ⊤ ∧
            ∀ (a : Aᵐᵒᵖ) (v : Fin (M i).1 → K), v ∈ U → (M i).2 a v ∈ U) ∧
        ∀ i j, i ≠ j → ¬ OMA.S_arxiv_2604_04505.Isomorphic (M i) (M j)) →
      ∃ N : ℕ → OMA.S_arxiv_2604_04505.RightModule K A,
        (∀ i, OMA.S_arxiv_2604_04505.IsBrick (N i)) ∧
        ∀ i j, i ≠ j →
          ∀ f : (Fin (N i).1 → K) →ₗ[K] (Fin (N j).1 → K),
            OMA.S_arxiv_2604_04505.Intertwines (N i) (N j) f → f = 0

def H2 : Prop :=
  ∀ (K A : Type) [Field K] [Infinite K] [Ring A] [Algebra K A] [Module.Finite K A],
    4 ≤ Module.finrank K A →
    (∃ x y : A, x * y ≠ y * x) →
    ¬ IsLocalRing A →
    (∀ d : ℕ, ¬ ∃ B : ℕ → OMA.S_arxiv_2604_04505.RightModule K A,
      (∀ i, OMA.S_arxiv_2604_04505.IsBrick (B i) ∧ (B i).1 = d) ∧
      ∀ i j, i ≠ j → ¬ OMA.S_arxiv_2604_04505.Isomorphic (B i) (B j)) →
    (∃ M : ℕ → OMA.S_arxiv_2604_04505.RightModule K A,
      (∀ i, OMA.S_arxiv_2604_04505.IsBrick (M i) ∧ 2 ≤ (M i).1 ∧
        ∃ U : Submodule K (Fin (M i).1 → K), U ≠ ⊥ ∧ U ≠ ⊤ ∧
          ∀ (a : Aᵐᵒᵖ) (v : Fin (M i).1 → K), v ∈ U → (M i).2 a v ∈ U) ∧
      StrictMono (fun i => (M i).1) ∧
      ∀ i j, i ≠ j → ¬ OMA.S_arxiv_2604_04505.Isomorphic (M i) (M j)) →
    ∃ N : ℕ → OMA.S_arxiv_2604_04505.RightModule K A,
      (∀ i, OMA.S_arxiv_2604_04505.IsBrick (N i)) ∧
      ∀ i j, i ≠ j →
        ∀ f : (Fin (N i).1 → K) →ₗ[K] (Fin (N j).1 → K),
          OMA.S_arxiv_2604_04505.Intertwines (N i) (N j) f → f = 0

def H3 : Prop :=
  ∀ (K A : Type) [Field K] [Finite K] [Ring A] [Algebra K A] [Module.Finite K A],
    4 ≤ Module.finrank K A →
    (∃ x y : A, x * y ≠ y * x) →
    ¬ IsLocalRing A →
    (∃ M : ℕ → OMA.S_arxiv_2604_04505.RightModule K A,
      (∀ i, OMA.S_arxiv_2604_04505.IsBrick (M i) ∧ 2 ≤ (M i).1 ∧
        ∃ U : Submodule K (Fin (M i).1 → K), U ≠ ⊥ ∧ U ≠ ⊤ ∧
          ∀ (a : Aᵐᵒᵖ) (v : Fin (M i).1 → K), v ∈ U → (M i).2 a v ∈ U) ∧
      StrictMono (fun i => (M i).1) ∧
      ∀ i j, i ≠ j → ¬ OMA.S_arxiv_2604_04505.Isomorphic (M i) (M j)) →
    ∃ N : ℕ → OMA.S_arxiv_2604_04505.RightModule K A,
      (∀ i, OMA.S_arxiv_2604_04505.IsBrick (N i)) ∧
      ∀ i j, i ≠ j →
        ∀ f : (Fin (N i).1 → K) →ₗ[K] (Fin (N j).1 → K),
          OMA.S_arxiv_2604_04505.Intertwines (N i) (N j) f → f = 0

/-! ### Pillar 1: Brick, Isomorphism, Division-Algebra Endomorphisms, and Schur Theory -/

lemma intertwines_id {K A : Type} [Field K] [Ring A] [Algebra K A]
    (M : OMA.S_arxiv_2604_04505.RightModule K A) :
    OMA.S_arxiv_2604_04505.Intertwines M M LinearMap.id := by
  intro a x
  rfl

lemma intertwines_zero {K A : Type} [Field K] [Ring A] [Algebra K A]
    (M N : OMA.S_arxiv_2604_04505.RightModule K A) :
    OMA.S_arxiv_2604_04505.Intertwines M N 0 := by
  intro a x
  simp

lemma intertwines_comp {K A : Type} [Field K] [Ring A] [Algebra K A]
    {L M N : OMA.S_arxiv_2604_04505.RightModule K A}
    {f : (Fin L.1 → K) →ₗ[K] (Fin M.1 → K)}
    {g : (Fin M.1 → K) →ₗ[K] (Fin N.1 → K)}
    (hf : OMA.S_arxiv_2604_04505.Intertwines L M f)
    (hg : OMA.S_arxiv_2604_04505.Intertwines M N g) :
    OMA.S_arxiv_2604_04505.Intertwines L N (g.comp f) := by
  intro a x
  simp only [LinearMap.comp_apply, hf a x, hg a (f x)]

lemma intertwines_symm {K A : Type} [Field K] [Ring A] [Algebra K A]
    {M N : OMA.S_arxiv_2604_04505.RightModule K A}
    (e : (Fin M.1 → K) ≃ₗ[K] (Fin N.1 → K))
    (he : OMA.S_arxiv_2604_04505.Intertwines M N e.toLinearMap) :
    OMA.S_arxiv_2604_04505.Intertwines N M e.symm.toLinearMap := by
  intro a y
  apply e.injective
  have h1 : e (e.symm (N.2 a y)) = N.2 a y := e.apply_symm_apply _
  have h2 : e (M.2 a (e.symm y)) = N.2 a (e (e.symm y)) := he a (e.symm y)
  simp only [LinearEquiv.coe_toLinearMap, h1, h2, e.apply_symm_apply]

lemma isomorphic_refl {K A : Type} [Field K] [Ring A] [Algebra K A]
    (M : OMA.S_arxiv_2604_04505.RightModule K A) :
    OMA.S_arxiv_2604_04505.Isomorphic M M :=
  ⟨LinearEquiv.refl K _, intertwines_id M⟩

lemma isomorphic_symm {K A : Type} [Field K] [Ring A] [Algebra K A]
    {M N : OMA.S_arxiv_2604_04505.RightModule K A}
    (h : OMA.S_arxiv_2604_04505.Isomorphic M N) :
    OMA.S_arxiv_2604_04505.Isomorphic N M := by
  rcases h with ⟨e, he⟩
  exact ⟨e.symm, intertwines_symm e he⟩

lemma isomorphic_trans {K A : Type} [Field K] [Ring A] [Algebra K A]
    {L M N : OMA.S_arxiv_2604_04505.RightModule K A}
    (h1 : OMA.S_arxiv_2604_04505.Isomorphic L M)
    (h2 : OMA.S_arxiv_2604_04505.Isomorphic M N) :
    OMA.S_arxiv_2604_04505.Isomorphic L N := by
  rcases h1 with ⟨e1, he1⟩
  rcases h2 with ⟨e2, he2⟩
  exact ⟨e1.trans e2, intertwines_comp he1 he2⟩

lemma dim_eq_of_isomorphic {K A : Type} [Field K] [Ring A] [Algebra K A]
    {M N : OMA.S_arxiv_2604_04505.RightModule K A}
    (h : OMA.S_arxiv_2604_04505.Isomorphic M N) :
    M.1 = N.1 := by
  rcases h with ⟨e, _⟩
  have hfr := LinearEquiv.finrank_eq e
  simpa [Module.finrank_fin_fun] using hfr

lemma isBrick_of_isomorphic {K A : Type} [Field K] [Ring A] [Algebra K A]
    {M N : OMA.S_arxiv_2604_04505.RightModule K A}
    (hMN : OMA.S_arxiv_2604_04505.Isomorphic M N)
    (hM : OMA.S_arxiv_2604_04505.IsBrick M) :
    OMA.S_arxiv_2604_04505.IsBrick N := by
  have hdim : M.1 = N.1 := dim_eq_of_isomorphic hMN
  rcases hMN with ⟨e, he⟩
  refine ⟨hdim ▸ hM.1, ?_⟩
  intro g hg hg0
  let f : Module.End K (Fin M.1 → K) := (e.symm.toLinearMap.comp g).comp e.toLinearMap
  have hf_int : OMA.S_arxiv_2604_04505.Intertwines M M f :=
    intertwines_comp he (intertwines_comp hg (intertwines_symm e he))
  have hf_ne : f ≠ 0 := by
    intro hf0
    apply hg0
    refine LinearMap.ext fun y => ?_
    have hy : f (e.symm y) = 0 := by rw [hf0]; rfl
    have hy2 : e.symm (g y) = 0 := by
      simpa [f, LinearMap.comp_apply] using hy
    simpa using congrArg e hy2
  have hbij : Function.Bijective f := hM.2 f hf_int hf_ne
  have hg_eq : g = (e.toLinearMap.comp f).comp e.symm.toLinearMap :=
    LinearMap.ext fun y => by simp [f, LinearMap.comp_apply]
  rw [hg_eq]
  exact e.bijective.comp (hbij.comp e.symm.bijective)

lemma exists_inv_intertwines_of_isBrick {K A : Type} [Field K] [Ring A] [Algebra K A]
    {M : OMA.S_arxiv_2604_04505.RightModule K A}
    (hM : OMA.S_arxiv_2604_04505.IsBrick M)
    {f : Module.End K (Fin M.1 → K)}
    (hf : OMA.S_arxiv_2604_04505.Intertwines M M f) (hf0 : f ≠ 0) :
    ∃ g : Module.End K (Fin M.1 → K),
      OMA.S_arxiv_2604_04505.Intertwines M M g ∧
      f.comp g = LinearMap.id ∧ g.comp f = LinearMap.id := by
  let e := LinearEquiv.ofBijective f (hM.2 f hf hf0)
  have he : OMA.S_arxiv_2604_04505.Intertwines M M e.toLinearMap := hf
  exact ⟨e.symm.toLinearMap, intertwines_symm e he,
    LinearMap.ext fun x => e.apply_symm_apply x,
    LinearMap.ext fun x => e.symm_apply_apply x⟩

lemma idempotent_intertwines_of_isBrick {K A : Type} [Field K] [Ring A] [Algebra K A]
    {M : OMA.S_arxiv_2604_04505.RightModule K A}
    (hM : OMA.S_arxiv_2604_04505.IsBrick M)
    {p : Module.End K (Fin M.1 → K)}
    (hp : OMA.S_arxiv_2604_04505.Intertwines M M p)
    (hidem : p.comp p = p) :
    p = 0 ∨ p = LinearMap.id := by
  by_cases hp0 : p = 0
  · exact Or.inl hp0
  · right
    have hbij := hM.2 p hp hp0
    refine LinearMap.ext fun x => hbij.1 ?_
    simpa [LinearMap.comp_apply] using congrFun (congrArg DFunLike.coe hidem) x

lemma finrank_range_lt_of_intertwines_eq_dim_noniso {K A : Type} [Field K] [Ring A] [Algebra K A]
    {M N : OMA.S_arxiv_2604_04505.RightModule K A}
    (hdim : M.1 = N.1)
    (hnoniso : ¬ OMA.S_arxiv_2604_04505.Isomorphic M N)
    {f : (Fin M.1 → K) →ₗ[K] (Fin N.1 → K)}
    (hf : OMA.S_arxiv_2604_04505.Intertwines M N f) (hf0 : f ≠ 0) :
    0 < Module.finrank K (LinearMap.range f) ∧ Module.finrank K (LinearMap.range f) < M.1 := by
  constructor
  · refine Nat.pos_of_ne_zero fun h0 => hf0 ?_
    exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h0)
  · have hle : Module.finrank K (LinearMap.range f) ≤ N.1 := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range f)
    have hne : Module.finrank K (LinearMap.range f) ≠ N.1 := by
      intro heq
      have htop : LinearMap.range f = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        simpa [Module.finrank_fin_fun] using heq
      have hsurj : Function.Surjective f := LinearMap.range_eq_top.mp htop
      have hfr_eq : Module.finrank K (Fin M.1 → K) = Module.finrank K (Fin N.1 → K) := by
        simp [hdim]
      have hinj : Function.Injective f :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr_eq).mpr hsurj
      exact hnoniso ⟨LinearEquiv.ofBijective f ⟨hinj, hsurj⟩, hf⟩
    omega

/-! ### Pillar 2: Submodules, Quotients, Simplicity, Socle-Top Disjointness, and Simple Bound -/

lemma ker_invariant_of_intertwines {K A : Type} [Field K] [Ring A] [Algebra K A]
    {M N : OMA.S_arxiv_2604_04505.RightModule K A}
    {f : (Fin M.1 → K) →ₗ[K] (Fin N.1 → K)}
    (hf : OMA.S_arxiv_2604_04505.Intertwines M N f) :
    ∀ (a : Aᵐᵒᵖ) (x : Fin M.1 → K), x ∈ LinearMap.ker f → M.2 a x ∈ LinearMap.ker f := by
  intro a x hx
  rw [LinearMap.mem_ker] at hx ⊢
  rw [hf a x, hx, map_zero]

lemma range_invariant_of_intertwines {K A : Type} [Field K] [Ring A] [Algebra K A]
    {M N : OMA.S_arxiv_2604_04505.RightModule K A}
    {f : (Fin M.1 → K) →ₗ[K] (Fin N.1 → K)}
    (hf : OMA.S_arxiv_2604_04505.Intertwines M N f) :
    ∀ (a : Aᵐᵒᵖ) (y : Fin N.1 → K), y ∈ LinearMap.range f → N.2 a y ∈ LinearMap.range f := by
  rintro a _ ⟨x, rfl⟩
  exact ⟨M.2 a x, hf a x⟩

lemma isBrick_of_simple {K A : Type} [Field K] [Ring A] [Algebra K A]
    {M : OMA.S_arxiv_2604_04505.RightModule K A}
    (hpos : 0 < M.1)
    (hsim : ∀ U : Submodule K (Fin M.1 → K),
      (∀ (a : Aᵐᵒᵖ) (x : Fin M.1 → K), x ∈ U → M.2 a x ∈ U) → U = ⊥ ∨ U = ⊤) :
    OMA.S_arxiv_2604_04505.IsBrick M := by
  refine ⟨hpos, ?_⟩
  intro f hf hf0
  rcases hsim (LinearMap.ker f) (ker_invariant_of_intertwines hf) with hbot | htop
  · have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp hbot
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  · exact False.elim (hf0 (LinearMap.ker_eq_top.mp htop))

lemma schur_isomorphic_of_simple {K A : Type} [Field K] [Ring A] [Algebra K A]
    {M N : OMA.S_arxiv_2604_04505.RightModule K A}
    (hsimM : ∀ U : Submodule K (Fin M.1 → K),
      (∀ (a : Aᵐᵒᵖ) (x : Fin M.1 → K), x ∈ U → M.2 a x ∈ U) → U = ⊥ ∨ U = ⊤)
    (hsimN : ∀ U : Submodule K (Fin N.1 → K),
      (∀ (a : Aᵐᵒᵖ) (x : Fin N.1 → K), x ∈ U → N.2 a x ∈ U) → U = ⊥ ∨ U = ⊤)
    {f : (Fin M.1 → K) →ₗ[K] (Fin N.1 → K)}
    (hf : OMA.S_arxiv_2604_04505.Intertwines M N f) (hf0 : f ≠ 0) :
    OMA.S_arxiv_2604_04505.Isomorphic M N := by
  have hker : LinearMap.ker f = ⊥ := by
    rcases hsimM (LinearMap.ker f) (ker_invariant_of_intertwines hf) with hbot | htop
    · exact hbot
    · exact False.elim (hf0 (LinearMap.ker_eq_top.mp htop))
  have hran : LinearMap.range f = ⊤ := by
    rcases hsimN (LinearMap.range f) (range_invariant_of_intertwines hf) with hbot | htop
    · exact False.elim (hf0 (LinearMap.range_eq_bot.mp hbot))
    · exact htop
  exact ⟨LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hran⟩, hf⟩

lemma simple_of_dim_one {K A : Type} [Field K] [Ring A] [Algebra K A]
    {M : OMA.S_arxiv_2604_04505.RightModule K A} (h1 : M.1 = 1) :
    ∀ U : Submodule K (Fin M.1 → K),
      (∀ (a : Aᵐᵒᵖ) (x : Fin M.1 → K), x ∈ U → M.2 a x ∈ U) → U = ⊥ ∨ U = ⊤ := by
  intro U _
  have hle : Module.finrank K U ≤ 1 := by
    have := Submodule.finrank_le U
    simpa [Module.finrank_fin_fun, h1] using this
  interval_cases hfr : Module.finrank K U
  · left; exact Submodule.finrank_eq_zero.mp hfr
  · right
    apply Submodule.eq_top_of_finrank_eq
    simp [h1, hfr]

lemma exists_sub_rightModule {K A : Type} [Field K] [Ring A] [Algebra K A]
    (M : OMA.S_arxiv_2604_04505.RightModule K A)
    (U : Submodule K (Fin M.1 → K))
    (hinv : ∀ (a : Aᵐᵒᵖ) (x : Fin M.1 → K), x ∈ U → M.2 a x ∈ U) :
    ∃ (S : OMA.S_arxiv_2604_04505.RightModule K A)
      (ι : (Fin S.1 → K) →ₗ[K] (Fin M.1 → K)),
      S.1 = Module.finrank K U ∧
      Function.Injective ι ∧
      LinearMap.range ι = U ∧
      OMA.S_arxiv_2604_04505.Intertwines S M ι := by
  let d := Module.finrank K U
  let e : U ≃ₗ[K] (Fin d → K) := (Module.finBasis K U).equivFun
  let act : Aᵐᵒᵖ →ₐ[K] Module.End K (Fin d → K) :=
    { toFun := fun a =>
        (e.toLinearMap.comp ((M.2 a).restrict (fun x hx => hinv a x hx))).comp e.symm.toLinearMap
      map_one' := LinearMap.ext fun v => by
        apply e.symm.injective
        ext
        simp
      map_mul' := fun a b => LinearMap.ext fun v => by
        apply e.symm.injective
        ext
        simp [Module.End.mul_apply]
      map_zero' := LinearMap.ext fun v => by
        apply e.symm.injective
        ext
        simp
      map_add' := fun a b => LinearMap.ext fun v => by
        apply e.symm.injective
        ext
        simp
      commutes' := fun r => LinearMap.ext fun v => by
        apply e.symm.injective
        ext
        simp [LinearMap.comp_apply, Algebra.algebraMap_eq_smul_one] }
  let S : OMA.S_arxiv_2604_04505.RightModule K A := ⟨d, act⟩
  let ι : (Fin d → K) →ₗ[K] (Fin M.1 → K) := U.subtype.comp e.symm.toLinearMap
  refine ⟨S, ι, rfl, U.injective_subtype.comp e.symm.injective, ?_, ?_⟩
  · ext x
    simp only [ι, LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨v, rfl⟩; exact (e.symm v).2
    · intro hx; exact ⟨e ⟨x, hx⟩, by simp⟩
  · intro a v
    simp only [S, act, ι, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e.symm_apply_apply]
    rfl

lemma exists_quot_rightModule {K A : Type} [Field K] [Ring A] [Algebra K A]
    (M : OMA.S_arxiv_2604_04505.RightModule K A)
    (U : Submodule K (Fin M.1 → K))
    (hinv : ∀ (a : Aᵐᵒᵖ) (x : Fin M.1 → K), x ∈ U → M.2 a x ∈ U) :
    ∃ (Q : OMA.S_arxiv_2604_04505.RightModule K A)
      (π : (Fin M.1 → K) →ₗ[K] (Fin Q.1 → K)),
      Q.1 = Module.finrank K ((Fin M.1 → K) ⧸ U) ∧
      Function.Surjective π ∧
      LinearMap.ker π = U ∧
      OMA.S_arxiv_2604_04505.Intertwines M Q π := by
  let d := Module.finrank K ((Fin M.1 → K) ⧸ U)
  let e : ((Fin M.1 → K) ⧸ U) ≃ₗ[K] (Fin d → K) :=
    (Module.finBasis K ((Fin M.1 → K) ⧸ U)).equivFun
  have hmap_le : ∀ a : Aᵐᵒᵖ, U ≤ U.comap (M.2 a) := fun a x hx => hinv a x hx
  let act : Aᵐᵒᵖ →ₐ[K] Module.End K (Fin d → K) :=
    { toFun := fun a => (e.toLinearMap.comp (Submodule.mapQ U U (M.2 a) (hmap_le a))).comp
        e.symm.toLinearMap
      map_one' := LinearMap.ext fun v => by
        obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective U (e.symm v)
        apply e.symm.injective
        simp [LinearMap.comp_apply, ← hx]
      map_mul' := fun a b => LinearMap.ext fun v => by
        obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective U (e.symm v)
        apply e.symm.injective
        simp [Module.End.mul_apply, LinearMap.comp_apply, ← hx]
      map_zero' := LinearMap.ext fun v => by
        apply e.symm.injective
        simp
      map_add' := fun a b => LinearMap.ext fun v => by
        obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective U (e.symm v)
        apply e.symm.injective
        simp [LinearMap.comp_apply, ← hx]
      commutes' := fun r => LinearMap.ext fun v => by
        obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective U (e.symm v)
        apply e.symm.injective
        simp [LinearMap.comp_apply, ← hx, Algebra.algebraMap_eq_smul_one] }
  let Q : OMA.S_arxiv_2604_04505.RightModule K A := ⟨d, act⟩
  let π : (Fin M.1 → K) →ₗ[K] (Fin d → K) := e.toLinearMap.comp U.mkQ
  refine ⟨Q, π, rfl, e.surjective.comp (Submodule.Quotient.mk_surjective U), ?_, ?_⟩
  · ext x; simp [π]
  · intro a x; simp [Q, act, π, LinearMap.comp_apply]

lemma exists_simple_sub {K A : Type} [Field K] [Ring A] [Algebra K A]
    (M : OMA.S_arxiv_2604_04505.RightModule K A) (hpos : 0 < M.1) :
    ∃ (S : OMA.S_arxiv_2604_04505.RightModule K A)
      (ι : (Fin S.1 → K) →ₗ[K] (Fin M.1 → K)),
      0 < S.1 ∧
      (∀ W : Submodule K (Fin S.1 → K),
        (∀ (a : Aᵐᵒᵖ) (x : Fin S.1 → K), x ∈ W → S.2 a x ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      Function.Injective ι ∧
      OMA.S_arxiv_2604_04505.Intertwines S M ι := by
  classical
  have hex : ∃ d : ℕ, 0 < d ∧ ∃ U : Submodule K (Fin M.1 → K),
      Module.finrank K U = d ∧ ∀ (a : Aᵐᵒᵖ) (x : Fin M.1 → K), x ∈ U → M.2 a x ∈ U := by
    refine ⟨M.1, hpos, ⊤, ?_, fun _ _ _ => trivial⟩
    simp
  let d₀ := Nat.find hex
  obtain ⟨hd₀_pos, U, hU_dim, hU_inv⟩ := Nat.find_spec hex
  have hmin : ∀ d < d₀, ¬ (0 < d ∧ ∃ V : Submodule K (Fin M.1 → K),
      Module.finrank K V = d ∧ ∀ (a : Aᵐᵒᵖ) (x : Fin M.1 → K), x ∈ V → M.2 a x ∈ V) :=
    fun d hd => Nat.find_min hex hd
  obtain ⟨S, ι, hS_dim, hι_inj, _, hι_int⟩ := exists_sub_rightModule M U hU_inv
  have hS_pos : 0 < S.1 := by omega
  refine ⟨S, ι, hS_pos, ?_, hι_inj, hι_int⟩
  intro W hW_inv
  by_cases hW_bot : W = ⊥
  · exact Or.inl hW_bot
  · right
    let ιW : W →ₗ[K] (Fin M.1 → K) := ι.comp W.subtype
    have hιW_inj : Function.Injective ιW := hι_inj.comp W.injective_subtype
    let V : Submodule K (Fin M.1 → K) := LinearMap.range ιW
    have hV_inv : ∀ (a : Aᵐᵒᵖ) (y : Fin M.1 → K), y ∈ V → M.2 a y ∈ V := by
      rintro a _ ⟨⟨x, hx⟩, rfl⟩
      exact ⟨⟨S.2 a x, hW_inv a x hx⟩, hι_int a x⟩
    have hV_dim : Module.finrank K V = Module.finrank K W :=
      (LinearEquiv.finrank_eq (LinearEquiv.ofInjective ιW hιW_inj)).symm
    have hW_pos : 0 < Module.finrank K W :=
      Nat.pos_of_ne_zero fun h0 => hW_bot (Submodule.finrank_eq_zero.mp h0)
    have hW_le : Module.finrank K W ≤ S.1 := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le W
    have hnot_lt : ¬ Module.finrank K W < d₀ :=
      fun hlt => hmin (Module.finrank K W) hlt ⟨hW_pos, V, hV_dim, hV_inv⟩
    have heq : Module.finrank K W = S.1 := by omega
    apply Submodule.eq_top_of_finrank_eq
    simpa [Module.finrank_fin_fun] using heq

lemma exists_simple_quot {K A : Type} [Field K] [Ring A] [Algebra K A]
    (M : OMA.S_arxiv_2604_04505.RightModule K A) (hpos : 0 < M.1) :
    ∃ (Q : OMA.S_arxiv_2604_04505.RightModule K A)
      (π : (Fin M.1 → K) →ₗ[K] (Fin Q.1 → K)),
      0 < Q.1 ∧
      (∀ W : Submodule K (Fin Q.1 → K),
        (∀ (a : Aᵐᵒᵖ) (x : Fin Q.1 → K), x ∈ W → Q.2 a x ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      Function.Surjective π ∧
      OMA.S_arxiv_2604_04505.Intertwines M Q π := by
  classical
  have hex : ∃ q : ℕ, 0 < q ∧ ∃ U : Submodule K (Fin M.1 → K),
      Module.finrank K ((Fin M.1 → K) ⧸ U) = q ∧
      ∀ (a : Aᵐᵒᵖ) (x : Fin M.1 → K), x ∈ U → M.2 a x ∈ U := by
    refine ⟨M.1, hpos, ⊥, ?_, ?_⟩
    · have hrr := Submodule.finrank_quotient_add_finrank (⊥ : Submodule K (Fin M.1 → K))
      simp at hrr
      exact hrr
    · intro a x hx
      rw [Submodule.mem_bot] at hx ⊢
      rw [hx, map_zero]
  let q₀ := Nat.find hex
  obtain ⟨hq₀_pos, U, hU_qdim, hU_inv⟩ := Nat.find_spec hex
  have hmin : ∀ q < q₀, ¬ (0 < q ∧ ∃ V : Submodule K (Fin M.1 → K),
      Module.finrank K ((Fin M.1 → K) ⧸ V) = q ∧
      ∀ (a : Aᵐᵒᵖ) (x : Fin M.1 → K), x ∈ V → M.2 a x ∈ V) :=
    fun q hq => Nat.find_min hex hq
  obtain ⟨Q, π, hQ_dim, hπ_surj, _, hπ_int⟩ := exists_quot_rightModule M U hU_inv
  have hQ_pos : 0 < Q.1 := by omega
  refine ⟨Q, π, hQ_pos, ?_, hπ_surj, hπ_int⟩
  intro W hW_inv
  by_cases hW_top : W = ⊤
  · exact Or.inr hW_top
  · left
    let V : Submodule K (Fin M.1 → K) := W.comap π
    have hV_inv : ∀ (a : Aᵐᵒᵖ) (x : Fin M.1 → K), x ∈ V → M.2 a x ∈ V := by
      intro a x hx
      rw [Submodule.mem_comap] at hx ⊢
      rw [hπ_int a x]
      exact hW_inv a (π x) hx
    let πW : (Fin M.1 → K) →ₗ[K] ((Fin Q.1 → K) ⧸ W) := W.mkQ.comp π
    have hπW_surj : Function.Surjective πW :=
      (Submodule.Quotient.mk_surjective W).comp hπ_surj
    have hπW_ker : LinearMap.ker πW = V := by
      ext x; simp [πW, V]
    have hquot_eq : Module.finrank K ((Fin M.1 → K) ⧸ V) =
        Module.finrank K ((Fin Q.1 → K) ⧸ W) := by
      rw [← hπW_ker]
      exact LinearEquiv.finrank_eq (πW.quotKerEquivOfSurjective hπW_surj)
    have hWQ_add := Submodule.finrank_quotient_add_finrank W
    rw [Module.finrank_fin_fun] at hWQ_add
    have hW_lt : Module.finrank K W < Q.1 := by
      apply lt_of_le_of_ne (by omega)
      intro heq
      apply hW_top
      apply Submodule.eq_top_of_finrank_eq
      simpa [Module.finrank_fin_fun] using heq
    have hq_pos : 0 < Module.finrank K ((Fin Q.1 → K) ⧸ W) := by omega
    by_contra hW_ne_bot
    have hW_pos : 0 < Module.finrank K W :=
      Nat.pos_of_ne_zero fun h0 => hW_ne_bot (Submodule.finrank_eq_zero.mp h0)
    have hq_lt : Module.finrank K ((Fin Q.1 → K) ⧸ W) < q₀ := by omega
    exact hmin _ hq_lt ⟨hq_pos, V, hquot_eq, hV_inv⟩

lemma noniso_simple_sub_quot_of_isBrick_not_simple {K A : Type} [Field K] [Ring A] [Algebra K A]
    {M S Q : OMA.S_arxiv_2604_04505.RightModule K A}
    (hM : OMA.S_arxiv_2604_04505.IsBrick M)
    (hnot_sim : ∃ U : Submodule K (Fin M.1 → K),
      U ≠ ⊥ ∧ U ≠ ⊤ ∧ ∀ (a : Aᵐᵒᵖ) (x : Fin M.1 → K), x ∈ U → M.2 a x ∈ U)
    {ι : (Fin S.1 → K) →ₗ[K] (Fin M.1 → K)}
    (hS_pos : 0 < S.1)
    (hS_sim : ∀ W : Submodule K (Fin S.1 → K),
      (∀ (a : Aᵐᵒᵖ) (x : Fin S.1 → K), x ∈ W → S.2 a x ∈ W) → W = ⊥ ∨ W = ⊤)
    (hι_inj : Function.Injective ι)
    (hι_int : OMA.S_arxiv_2604_04505.Intertwines S M ι)
    {π : (Fin M.1 → K) →ₗ[K] (Fin Q.1 → K)}
    (hπ_surj : Function.Surjective π)
    (hπ_int : OMA.S_arxiv_2604_04505.Intertwines M Q π) :
    ¬ OMA.S_arxiv_2604_04505.Isomorphic S Q := by
  rintro ⟨e, he⟩
  let f : Module.End K (Fin M.1 → K) := ι.comp (e.symm.toLinearMap.comp π)
  have hf_int : OMA.S_arxiv_2604_04505.Intertwines M M f :=
    intertwines_comp (intertwines_comp hπ_int (intertwines_symm e he)) hι_int
  have hf0 : f ≠ 0 := by
    let v : Fin S.1 → K := Pi.single ⟨0, hS_pos⟩ (1 : K)
    have hv : v ≠ 0 := by
      intro h0
      have h1 : (1 : K) = 0 := by simpa [v] using congrFun h0 ⟨0, hS_pos⟩
      exact one_ne_zero h1
    obtain ⟨m, hm⟩ := hπ_surj (e v)
    intro hf_eq
    have hfm : f m = 0 := by rw [hf_eq]; rfl
    have : ι v = 0 := by simpa [f, LinearMap.comp_apply, hm] using hfm
    exact hv (hι_inj (by simpa using this))
  have hbij := hM.2 f hf_int hf0
  have hι_surj : Function.Surjective ι := Function.Surjective.of_comp hbij.2
  rcases hnot_sim with ⟨U, hU_bot, hU_top, hU_inv⟩
  let W : Submodule K (Fin S.1 → K) := U.comap ι
  have hW_inv : ∀ (a : Aᵐᵒᵖ) (x : Fin S.1 → K), x ∈ W → S.2 a x ∈ W := by
    intro a x hx
    rw [Submodule.mem_comap] at hx ⊢
    rw [hι_int a x]
    exact hU_inv a (ι x) hx
  rcases hS_sim W hW_inv with hW_bot | hW_top
  · apply hU_bot
    ext y
    obtain ⟨x, rfl⟩ := hι_surj y
    simp only [Submodule.mem_bot]
    constructor
    · intro hx
      have hxW : x ∈ W := hx
      rw [hW_bot, Submodule.mem_bot] at hxW
      simp [hxW]
    · intro hy0
      rw [hy0]
      exact U.zero_mem
  · apply hU_top
    ext y
    obtain ⟨x, rfl⟩ := hι_surj y
    simp only [Submodule.mem_top, iff_true]
    have hxW : x ∈ W := by rw [hW_top]; trivial
    exact hxW

lemma surjective_orbit_of_simple {K A : Type} [Field K] [Ring A] [Algebra K A]
    {S : OMA.S_arxiv_2604_04505.RightModule K A}
    (hsim : ∀ W : Submodule K (Fin S.1 → K),
      (∀ (a : Aᵐᵒᵖ) (x : Fin S.1 → K), x ∈ W → S.2 a x ∈ W) → W = ⊥ ∨ W = ⊤)
    {v : Fin S.1 → K} (hv : v ≠ 0) :
    Function.Surjective
      ({ toFun := fun a : A => S.2 (MulOpposite.op a) v
         map_add' := fun a b => by simp [MulOpposite.op_add]
         map_smul' := fun (r : K) (a : A) => by
           rw [MulOpposite.op_smul, map_smul, LinearMap.smul_apply]
           rfl } : A →ₗ[K] (Fin S.1 → K)) := by
  let π : A →ₗ[K] (Fin S.1 → K) :=
    { toFun := fun a : A => S.2 (MulOpposite.op a) v
      map_add' := fun a b => by simp [MulOpposite.op_add]
      map_smul' := fun (r : K) (a : A) => by
        rw [MulOpposite.op_smul, map_smul, LinearMap.smul_apply]
        rfl }
  have hinv : ∀ (b : Aᵐᵒᵖ) (y : Fin S.1 → K), y ∈ LinearMap.range π → S.2 b y ∈ LinearMap.range π := by
    rintro b _ ⟨a, rfl⟩
    refine ⟨a * MulOpposite.unop b, ?_⟩
    change S.2 (MulOpposite.op (a * MulOpposite.unop b)) v = S.2 b (S.2 (MulOpposite.op a) v)
    rw [MulOpposite.op_mul, MulOpposite.op_unop, map_mul, Module.End.mul_apply]
  rcases hsim (LinearMap.range π) hinv with hbot | htop
  · exfalso
    have h1 : π 1 ∈ (⊥ : Submodule K (Fin S.1 → K)) := hbot ▸ LinearMap.mem_range_self π 1
    rw [Submodule.mem_bot] at h1
    exact hv (by simpa [π] using h1)
  · exact LinearMap.range_eq_top.mp htop

lemma surjective_pi_orbit_of_pairwise_noniso_simples {K A : Type} [Field K] [Ring A] [Algebra K A] :
    ∀ (m : ℕ) (S : Fin m → OMA.S_arxiv_2604_04505.RightModule K A),
      (∀ i, 0 < (S i).1) →
      (∀ i (W : Submodule K (Fin (S i).1 → K)),
        (∀ (a : Aᵐᵒᵖ) (x : Fin (S i).1 → K), x ∈ W → (S i).2 a x ∈ W) → W = ⊥ ∨ W = ⊤) →
      (∀ i j, i ≠ j → ¬ OMA.S_arxiv_2604_04505.Isomorphic (S i) (S j)) →
      ∀ (v : ∀ i, Fin (S i).1 → K),
      (∀ i, v i ≠ 0) →
      Function.Surjective (LinearMap.pi fun i : Fin m =>
        ({ toFun := fun a : A => (S i).2 (MulOpposite.op a) (v i)
           map_add' := fun a b => by simp [MulOpposite.op_add]
           map_smul' := fun (r : K) (a : A) => by
             rw [MulOpposite.op_smul, map_smul, LinearMap.smul_apply]
             rfl } : A →ₗ[K] (Fin (S i).1 → K))) := by
  intro m
  induction m with
  | zero =>
    intro S _ _ _ _ _ y
    refine ⟨0, ?_⟩
    funext i
    exact Fin.elim0 i
  | succ m ih =>
    intro S hpos hsim hnoniso v hv
    let π : ∀ i : Fin (m + 1), A →ₗ[K] (Fin (S i).1 → K) := fun i =>
      { toFun := fun a : A => (S i).2 (MulOpposite.op a) (v i)
        map_add' := fun a b => by simp [MulOpposite.op_add]
        map_smul' := fun (r : K) (a : A) => by
          rw [MulOpposite.op_smul, map_smul, LinearMap.smul_apply]
          rfl }
    have hπ_mul : ∀ (i : Fin (m + 1)) (a b : A),
        π i (a * b) = (S i).2 (MulOpposite.op b) (π i a) := by
      intro i a b
      change (S i).2 (MulOpposite.op b * MulOpposite.op a) (v i) =
        (S i).2 (MulOpposite.op b) ((S i).2 (MulOpposite.op a) (v i))
      rw [map_mul, Module.End.mul_apply]
    let P_init : A →ₗ[K] (∀ i : Fin m, Fin (S i.castSucc).1 → K) :=
      LinearMap.pi fun i : Fin m => π i.castSucc
    have hP_surj : Function.Surjective P_init :=
      ih (fun i => S i.castSucc) (fun i => hpos i.castSucc)
        (fun i => hsim i.castSucc)
        (fun i j hij => hnoniso i.castSucc j.castSucc ((Fin.castSucc_injective m).ne hij))
        (fun i => v i.castSucc) (fun i => hv i.castSucc)
    let πL : A →ₗ[K] (Fin (S (Fin.last m)).1 → K) := π (Fin.last m)
    let K_init : Submodule K A := LinearMap.ker P_init
    let W : Submodule K (Fin (S (Fin.last m)).1 → K) := K_init.map πL
    have hW_inv : ∀ (b : Aᵐᵒᵖ) (z : Fin (S (Fin.last m)).1 → K),
        z ∈ W → (S (Fin.last m)).2 b z ∈ W := by
      rintro b _ ⟨a, ha, rfl⟩
      refine ⟨a * MulOpposite.unop b, ?_, ?_⟩
      · have ha' : P_init a = 0 := ha
        show P_init (a * MulOpposite.unop b) = 0
        funext i
        have hi : π i.castSucc a = 0 := congrFun ha' i
        change π i.castSucc (a * MulOpposite.unop b) = 0
        rw [hπ_mul, hi, map_zero]
      · change π (Fin.last m) (a * MulOpposite.unop b) =
          (S (Fin.last m)).2 b (π (Fin.last m) a)
        rw [hπ_mul, MulOpposite.op_unop]
    rcases hsim (Fin.last m) W hW_inv with hW_bot | hW_top
    · exfalso
      have hker_le : K_init ≤ LinearMap.ker πL := by
        intro a ha
        have : πL a ∈ W := ⟨a, ha, rfl⟩
        rwa [hW_bot, Submodule.mem_bot] at this
      let eQ := P_init.quotKerEquivOfSurjective hP_surj
      let Φ : (∀ i : Fin m, Fin (S i.castSucc).1 → K) →ₗ[K] (Fin (S (Fin.last m)).1 → K) :=
        (Submodule.liftQ K_init πL hker_le).comp eQ.symm.toLinearMap
      have hΦ_comp : ∀ a : A, Φ (P_init a) = πL a := by
        intro a
        have h1 : eQ.symm (P_init a) = Submodule.Quotient.mk a := by
          apply eQ.injective
          simp [eQ]
        simp [Φ, h1]
      have hΦ_single_zero : ∀ (j : Fin m) (x : Fin (S j.castSucc).1 → K),
          Φ (Pi.single j x) = 0 := by
        intro j
        let Φj : (Fin (S j.castSucc).1 → K) →ₗ[K] (Fin (S (Fin.last m)).1 → K) :=
          Φ.comp (LinearMap.single K (fun i : Fin m => Fin (S i.castSucc).1 → K) j)
        have hΦj_int : OMA.S_arxiv_2604_04505.Intertwines (S j.castSucc) (S (Fin.last m)) Φj := by
          intro b x
          let target_vec : ∀ k : Fin m, Fin (S k.castSucc).1 → K := Pi.single j x
          obtain ⟨a, ha⟩ := hP_surj target_vec
          have hab : P_init (a * MulOpposite.unop b) =
              Pi.single j ((S j.castSucc).2 b x) := by
            funext i
            change π i.castSucc (a * MulOpposite.unop b) = _
            rw [hπ_mul, MulOpposite.op_unop]
            have hai : π i.castSucc a = target_vec i := congrFun ha i
            rw [hai]
            by_cases hij : i = j
            · subst hij; simp [target_vec]
            · simp [target_vec, Pi.single_eq_of_ne hij]
          calc
            Φj ((S j.castSucc).2 b x)
                = Φ (Pi.single j ((S j.castSucc).2 b x)) := rfl
            _ = Φ (P_init (a * MulOpposite.unop b)) := by rw [← hab]
            _ = πL (a * MulOpposite.unop b) := hΦ_comp _
            _ = (S (Fin.last m)).2 b (πL a) := by
                  change π (Fin.last m) (a * MulOpposite.unop b) = _
                  rw [hπ_mul, MulOpposite.op_unop]
            _ = (S (Fin.last m)).2 b (Φ (P_init a)) := by rw [hΦ_comp]
            _ = (S (Fin.last m)).2 b (Φj x) := by rw [ha]; rfl
        have hΦj_zero : Φj = 0 := by
          by_contra hne
          exact hnoniso j.castSucc (Fin.last m) (Fin.castSucc_lt_last j).ne
            (schur_isomorphic_of_simple (hsim j.castSucc) (hsim (Fin.last m)) hΦj_int hne)
        intro x
        simpa [Φj] using congrFun (congrArg DFunLike.coe hΦj_zero) x
      have hπL_one : πL 1 = 0 := by
        rw [← hΦ_comp 1]
        have hsum : P_init 1 = ∑ j : Fin m, Pi.single j (P_init 1 j) := by
          funext i; simp
        rw [hsum, map_sum]
        exact Finset.sum_eq_zero fun j _ => hΦ_single_zero j (P_init 1 j)
      have hv_zero : v (Fin.last m) = 0 := by
        simpa [πL, π] using hπL_one
      exact hv (Fin.last m) hv_zero
    · intro y
      obtain ⟨a₀, ha₀⟩ := hP_surj (fun i : Fin m => y i.castSucc)
      have hmem : y (Fin.last m) - πL a₀ ∈ W := by rw [hW_top]; trivial
      rcases hmem with ⟨k, hkK, hkL⟩
      refine ⟨a₀ + k, ?_⟩
      funext i
      refine Fin.lastCases ?_ ?_ i
      · change πL (a₀ + k) = y (Fin.last m)
        rw [map_add, hkL, add_sub_cancel]
      · intro j
        change π j.castSucc (a₀ + k) = y j.castSucc
        have hk0 : π j.castSucc k = 0 := congrFun (LinearMap.mem_ker.mp hkK) j
        have ha0j : π j.castSucc a₀ = y j.castSucc := congrFun ha₀ j
        rw [map_add, ha0j, hk0, add_zero]

lemma sum_dim_simples_le_finrank {K A : Type} [Field K] [Ring A] [Algebra K A]
    [Module.Finite K A]
    {m : ℕ} (S : Fin m → OMA.S_arxiv_2604_04505.RightModule K A)
    (hpos : ∀ i, 0 < (S i).1)
    (hsim : ∀ i (W : Submodule K (Fin (S i).1 → K)),
      (∀ (a : Aᵐᵒᵖ) (x : Fin (S i).1 → K), x ∈ W → (S i).2 a x ∈ W) → W = ⊥ ∨ W = ⊤)
    (hnoniso : ∀ i j, i ≠ j → ¬ OMA.S_arxiv_2604_04505.Isomorphic (S i) (S j)) :
    (∑ i : Fin m, (S i).1) ≤ Module.finrank K A := by
  let v : ∀ i : Fin m, Fin (S i).1 → K := fun i => Pi.single ⟨0, hpos i⟩ (1 : K)
  have hv : ∀ i : Fin m, v i ≠ 0 := by
    intro i h0
    have : (1 : K) = 0 := by simpa [v] using congrFun h0 ⟨0, hpos i⟩
    exact one_ne_zero this
  let P_map : A →ₗ[K] (∀ i : Fin m, Fin (S i).1 → K) :=
    LinearMap.pi fun i : Fin m =>
      { toFun := fun a : A => (S i).2 (MulOpposite.op a) (v i)
        map_add' := fun a b => by simp [MulOpposite.op_add]
        map_smul' := fun (r : K) (a : A) => by
          rw [MulOpposite.op_smul, map_smul, LinearMap.smul_apply]
          rfl }
  have hsurj : Function.Surjective P_map :=
    surjective_pi_orbit_of_pairwise_noniso_simples m S hpos hsim hnoniso v hv
  have hle : Module.finrank K (∀ i : Fin m, Fin (S i).1 → K) ≤ Module.finrank K A :=
    LinearMap.finrank_le_finrank_of_surjective hsurj
  simpa [Module.finrank_pi_fintype, Module.finrank_fin_fun] using hle

lemma card_simples_le_finrank {K A : Type} [Field K] [Ring A] [Algebra K A]
    [Module.Finite K A]
    {m : ℕ} (S : Fin m → OMA.S_arxiv_2604_04505.RightModule K A)
    (hpos : ∀ i, 0 < (S i).1)
    (hsim : ∀ i (W : Submodule K (Fin (S i).1 → K)),
      (∀ (a : Aᵐᵒᵖ) (x : Fin (S i).1 → K), x ∈ W → (S i).2 a x ∈ W) → W = ⊥ ∨ W = ⊤)
    (hnoniso : ∀ i j, i ≠ j → ¬ OMA.S_arxiv_2604_04505.Isomorphic (S i) (S j)) :
    m ≤ Module.finrank K A := by
  have h1 : m ≤ ∑ i : Fin m, (S i).1 := by
    calc
      m = ∑ _i : Fin m, 1 := by simp
      _ ≤ ∑ i : Fin m, (S i).1 := Finset.sum_le_sum fun i _ => hpos i
  exact le_trans h1 (sum_dim_simples_le_finrank S hpos hsim hnoniso)

lemma finite_simples_in_noniso_seq {K A : Type} [Field K] [Ring A] [Algebra K A]
    [Module.Finite K A]
    (M : ℕ → OMA.S_arxiv_2604_04505.RightModule K A)
    (hpos : ∀ i, 0 < (M i).1)
    (hnoniso : ∀ i j, i ≠ j → ¬ OMA.S_arxiv_2604_04505.Isomorphic (M i) (M j)) :
    Set.Finite {i : ℕ | ∀ W : Submodule K (Fin (M i).1 → K),
      (∀ (a : Aᵐᵒᵖ) (x : Fin (M i).1 → K), x ∈ W → (M i).2 a x ∈ W) → W = ⊥ ∨ W = ⊤} := by
  by_contra hinf
  have hinf' : Set.Infinite {i : ℕ | ∀ W : Submodule K (Fin (M i).1 → K),
      (∀ (a : Aᵐᵒᵖ) (x : Fin (M i).1 → K), x ∈ W → (M i).2 a x ∈ W) → W = ⊥ ∨ W = ⊤} :=
    Set.not_finite.mp hinf
  let emb := hinf'.natEmbedding
  let m := Module.finrank K A + 1
  let S : Fin m → OMA.S_arxiv_2604_04505.RightModule K A := fun k => M (emb k).1
  have hle : m ≤ Module.finrank K A :=
    card_simples_le_finrank S (fun k => hpos (emb k).1) (fun k => (emb k).2)
      (fun k1 k2 hk => hnoniso _ _ fun heq => hk (Fin.ext (emb.injective (Subtype.ext heq))))
  omega

lemma exists_shift_nonSimple {K A : Type} [Field K] [Ring A] [Algebra K A]
    [Module.Finite K A]
    (M : ℕ → OMA.S_arxiv_2604_04505.RightModule K A)
    (hbrick : ∀ i, OMA.S_arxiv_2604_04505.IsBrick (M i))
    (hnoniso : ∀ i j, i ≠ j → ¬ OMA.S_arxiv_2604_04505.Isomorphic (M i) (M j)) :
    ∃ N₀ : ℕ, ∀ i : ℕ, 2 ≤ (M (i + N₀)).1 ∧
      ∃ U : Submodule K (Fin (M (i + N₀)).1 → K), U ≠ ⊥ ∧ U ≠ ⊤ ∧
        ∀ (a : Aᵐᵒᵖ) (v : Fin (M (i + N₀)).1 → K), v ∈ U → (M (i + N₀)).2 a v ∈ U := by
  classical
  have hfin := finite_simples_in_noniso_seq M (fun i => (hbrick i).1) hnoniso
  obtain ⟨B, hB⟩ := hfin.bddAbove
  refine ⟨B + 1, fun i => ?_⟩
  have hnot : ¬ (∀ W : Submodule K (Fin (M (i + (B + 1))).1 → K),
      (∀ (a : Aᵐᵒᵖ) (x : Fin (M (i + (B + 1))).1 → K), x ∈ W → (M (i + (B + 1))).2 a x ∈ W) →
        W = ⊥ ∨ W = ⊤) := by
    intro hmem
    have : i + (B + 1) ≤ B := hB hmem
    omega
  obtain ⟨U, hU⟩ := not_forall.mp hnot
  have hU_inv : ∀ (a : Aᵐᵒᵖ) (x : Fin (M (i + (B + 1))).1 → K),
      x ∈ U → (M (i + (B + 1))).2 a x ∈ U := by
    by_contra hni
    exact hU fun h => False.elim (hni h)
  have hnot_or : ¬ (U = ⊥ ∨ U = ⊤) := fun hor => hU fun _ => hor
  have hU_bot : U ≠ ⊥ := fun hb => hnot_or (Or.inl hb)
  have hU_top : U ≠ ⊤ := fun ht => hnot_or (Or.inr ht)
  refine ⟨?_, U, hU_bot, hU_top, hU_inv⟩
  have hpos := (hbrick (i + (B + 1))).1
  by_contra hlt
  have h1 : (M (i + (B + 1))).1 = 1 := by omega
  rcases simple_of_dim_one h1 U hU_inv with rfl | rfl
  · exact hU_bot rfl
  · exact hU_top rfl

/-! ### Pillar 3: Unconditional Closure of Commutative Algebras and Local Algebras -/

lemma isomorphic_of_orbit_ker_eq {K A : Type} [Field K] [Ring A] [Algebra K A]
    {S₁ S₂ : OMA.S_arxiv_2604_04505.RightModule K A}
    {v₁ : Fin S₁.1 → K} {v₂ : Fin S₂.1 → K}
    {π₁ : A →ₗ[K] (Fin S₁.1 → K)} {π₂ : A →ₗ[K] (Fin S₂.1 → K)}
    (hπ₁ : ∀ a : A, π₁ a = S₁.2 (MulOpposite.op a) v₁)
    (hπ₂ : ∀ a : A, π₂ a = S₂.2 (MulOpposite.op a) v₂)
    (hsurj₁ : Function.Surjective π₁)
    (hsurj₂ : Function.Surjective π₂)
    (hker : LinearMap.ker π₁ = LinearMap.ker π₂) :
    OMA.S_arxiv_2604_04505.Isomorphic S₁ S₂ := by
  let e₁ := π₁.quotKerEquivOfSurjective hsurj₁
  let e₂ := π₂.quotKerEquivOfSurjective hsurj₂
  let eqQ := Submodule.quotEquivOfEq (LinearMap.ker π₁) (LinearMap.ker π₂) hker
  let e := (e₁.symm.trans eqQ).trans e₂
  have he_orb : ∀ a : A, e (π₁ a) = π₂ a := by
    intro a
    have h1 : e₁.symm (π₁ a) = Submodule.Quotient.mk a := by
      apply e₁.injective
      simp [e₁]
    simp [e, h1, eqQ, e₂]
  refine ⟨e, ?_⟩
  intro b x
  obtain ⟨a, rfl⟩ := hsurj₁ x
  have hm₁ : S₁.2 b (π₁ a) = π₁ (a * MulOpposite.unop b) := by
    rw [hπ₁, hπ₁, MulOpposite.op_mul, MulOpposite.op_unop, map_mul, Module.End.mul_apply]
  have hm₂ : S₂.2 b (π₂ a) = π₂ (a * MulOpposite.unop b) := by
    rw [hπ₂, hπ₂, MulOpposite.op_mul, MulOpposite.op_unop, map_mul, Module.End.mul_apply]
  simp only [LinearEquiv.coe_toLinearMap]
  rw [hm₁, he_orb, ← hm₂, he_orb]

lemma simple_of_isBrick_of_action_comm {K A : Type} [Field K] [Ring A] [Algebra K A]
    {M : OMA.S_arxiv_2604_04505.RightModule K A}
    (hM : OMA.S_arxiv_2604_04505.IsBrick M)
    (hcomm : ∀ a b : Aᵐᵒᵖ, M.2 a * M.2 b = M.2 b * M.2 a) :
    ∀ U : Submodule K (Fin M.1 → K),
      (∀ (a : Aᵐᵒᵖ) (x : Fin M.1 → K), x ∈ U → M.2 a x ∈ U) → U = ⊥ ∨ U = ⊤ := by
  classical
  by_contra hnot
  obtain ⟨U, hU⟩ := not_forall.mp hnot
  have hU_inv : ∀ (a : Aᵐᵒᵖ) (x : Fin M.1 → K), x ∈ U → M.2 a x ∈ U := by
    by_contra hni
    exact hU fun h => False.elim (hni h)
  have hnot_or : ¬ (U = ⊥ ∨ U = ⊤) := fun hor => hU fun _ => hor
  have hU_bot : U ≠ ⊥ := fun hb => hnot_or (Or.inl hb)
  have hU_top : U ≠ ⊤ := fun ht => hnot_or (Or.inr ht)
  obtain ⟨S, ι, hS_pos, hS_sim, hι_inj, hι_int⟩ := exists_simple_sub M hM.1
  obtain ⟨Q, π, hQ_pos, hQ_sim, hπ_surj, hπ_int⟩ := exists_simple_quot M hM.1
  have hnoniso := noniso_simple_sub_quot_of_isBrick_not_simple hM
    ⟨U, hU_bot, hU_top, hU_inv⟩ hS_pos hS_sim hι_inj hι_int hπ_surj hπ_int
  let vS : Fin S.1 → K := Pi.single ⟨0, hS_pos⟩ (1 : K)
  let vQ : Fin Q.1 → K := Pi.single ⟨0, hQ_pos⟩ (1 : K)
  have hvS : vS ≠ 0 := by
    intro h0
    have h1 : (1 : K) = 0 := by simpa [vS] using congrFun h0 ⟨0, hS_pos⟩
    exact one_ne_zero h1
  have hvQ : vQ ≠ 0 := by
    intro h0
    have h1 : (1 : K) = 0 := by simpa [vQ] using congrFun h0 ⟨0, hQ_pos⟩
    exact one_ne_zero h1
  have hsurjS := surjective_orbit_of_simple hS_sim hvS
  have hsurjQ := surjective_orbit_of_simple hQ_sim hvQ
  have hM_int : ∀ a : A, OMA.S_arxiv_2604_04505.Intertwines M M (M.2 (MulOpposite.op a)) := by
    intro a b x
    have hc := congrFun (congrArg DFunLike.coe (hcomm (MulOpposite.op a) b)) x
    simpa [Module.End.mul_apply] using hc
  apply hnoniso
  refine isomorphic_of_orbit_ker_eq (fun _ => rfl) (fun _ => rfl) hsurjS hsurjQ ?_
  ext a
  simp only [LinearMap.mem_ker]
  change S.2 (MulOpposite.op a) vS = 0 ↔ Q.2 (MulOpposite.op a) vQ = 0
  by_cases ha0 : M.2 (MulOpposite.op a) = 0
  · constructor <;> intro _
    · obtain ⟨m, hm⟩ := hπ_surj vQ
      rw [← hm, ← hπ_int (MulOpposite.op a) m, ha0, LinearMap.zero_apply, map_zero]
    · apply hι_inj
      rw [hι_int (MulOpposite.op a) vS, ha0, LinearMap.zero_apply, map_zero]
  · have hbij := hM.2 (M.2 (MulOpposite.op a)) (hM_int a) ha0
    have hS_ne : S.2 (MulOpposite.op a) vS ≠ 0 := by
      intro h0
      have : M.2 (MulOpposite.op a) (ι vS) = 0 := by rw [← hι_int, h0, map_zero]
      exact hvS (hι_inj (by simpa using hbij.1 (by simpa using this)))
    have hQ_ne : Q.2 (MulOpposite.op a) vQ ≠ 0 := by
      intro h0
      obtain ⟨m, hm⟩ := hπ_surj vQ
      let Kπ := LinearMap.ker π
      have hK_inv := ker_invariant_of_intertwines hπ_int (MulOpposite.op a)
      let TK : Kπ →ₗ[K] Kπ := (M.2 (MulOpposite.op a)).restrict fun x hx => hK_inv x hx
      have hTK_inj : Function.Injective TK := by
        intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
        exact Subtype.ext (hbij.1 (congrArg Subtype.val hxy))
      have hTK_surj : Function.Surjective TK := LinearMap.injective_iff_surjective.mp hTK_inj
      have hTm : M.2 (MulOpposite.op a) m ∈ Kπ := by
        rw [LinearMap.mem_ker, hπ_int (MulOpposite.op a) m, hm, h0]
      obtain ⟨⟨u, hu⟩, hu_eq⟩ := hTK_surj ⟨M.2 (MulOpposite.op a) m, hTm⟩
      have hmu : u = m := hbij.1 (congrArg Subtype.val hu_eq)
      rw [← hmu] at hm
      exact hvQ (by rw [← hm, LinearMap.mem_ker.mp hu])
    exact ⟨fun h => False.elim (hS_ne h), fun h => False.elim (hQ_ne h)⟩

theorem simple_of_isBrick_of_comm {K A : Type} [Field K] [Ring A] [Algebra K A]
    (hcomm : ∀ x y : A, x * y = y * x)
    {M : OMA.S_arxiv_2604_04505.RightModule K A}
    (hM : OMA.S_arxiv_2604_04505.IsBrick M) :
    ∀ U : Submodule K (Fin M.1 → K),
      (∀ (a : Aᵐᵒᵖ) (x : Fin M.1 → K), x ∈ U → M.2 a x ∈ U) → U = ⊥ ∨ U = ⊤ := by
  refine simple_of_isBrick_of_action_comm hM fun a b => ?_
  rw [← map_mul, ← map_mul]
  congr 1
  exact MulOpposite.unop_injective (hcomm b.unop a.unop)

theorem not_brick_infinite_of_comm {K A : Type} [Field K] [Ring A] [Algebra K A]
    [Module.Finite K A]
    (hcomm : ∀ x y : A, x * y = y * x) :
    ¬ ∃ M : ℕ → OMA.S_arxiv_2604_04505.RightModule K A,
      (∀ i, OMA.S_arxiv_2604_04505.IsBrick (M i)) ∧
      ∀ i j, i ≠ j → ¬ OMA.S_arxiv_2604_04505.Isomorphic (M i) (M j) := by
  rintro ⟨M, hbrick, hnoniso⟩
  obtain ⟨N₀, hN₀⟩ := exists_shift_nonSimple M hbrick hnoniso
  rcases (hN₀ 0).2 with ⟨U, hU_bot, hU_top, hU_inv⟩
  rcases simple_of_isBrick_of_comm hcomm (hbrick (0 + N₀)) U hU_inv with rfl | rfl
  · exact hU_bot rfl
  · exact hU_top rfl

lemma isUnit_of_mul_isUnit_left {K A : Type} [Field K] [Ring A] [Algebra K A]
    [Module.Finite K A] {b x : A} (hbx : IsUnit (b * x)) : IsUnit b := by
  rcases hbx with ⟨u, hu⟩
  let y : A := x * ↑u⁻¹
  have hby : b * y = 1 := by
    calc
      b * (x * ↑u⁻¹) = (b * x) * ↑u⁻¹ := (mul_assoc b x _).symm
      _ = ↑u * ↑u⁻¹ := by rw [← hu]
      _ = 1 := Units.mul_inv u
  let Lb : A →ₗ[K] A := LinearMap.mulLeft K b
  have hLb_surj : Function.Surjective Lb := fun z =>
    ⟨y * z, by change b * (y * z) = z; rw [← mul_assoc, hby, one_mul]⟩
  have hLb_inj : Function.Injective Lb := LinearMap.injective_iff_surjective.mpr hLb_surj
  have hyb : y * b = 1 := by
    apply sub_eq_zero.mp
    apply hLb_inj
    change b * (y * b - 1) = b * 0
    rw [mul_zero, mul_sub, ← mul_assoc, hby, one_mul, mul_one, sub_self]
  exact ⟨⟨b, y, hby, hyb⟩, rfl⟩

theorem isomorphic_simples_of_isLocalRing {K A : Type} [Field K] [Ring A] [Algebra K A]
    [Module.Finite K A] [IsLocalRing A]
    {S₁ S₂ : OMA.S_arxiv_2604_04505.RightModule K A}
    (hpos₁ : 0 < S₁.1)
    (hsim₁ : ∀ W : Submodule K (Fin S₁.1 → K),
      (∀ (a : Aᵐᵒᵖ) (x : Fin S₁.1 → K), x ∈ W → S₁.2 a x ∈ W) → W = ⊥ ∨ W = ⊤)
    (hpos₂ : 0 < S₂.1)
    (hsim₂ : ∀ W : Submodule K (Fin S₂.1 → K),
      (∀ (a : Aᵐᵒᵖ) (x : Fin S₂.1 → K), x ∈ W → S₂.2 a x ∈ W) → W = ⊥ ∨ W = ⊤) :
    OMA.S_arxiv_2604_04505.Isomorphic S₁ S₂ := by
  let v₁ : Fin S₁.1 → K := Pi.single ⟨0, hpos₁⟩ (1 : K)
  let v₂ : Fin S₂.1 → K := Pi.single ⟨0, hpos₂⟩ (1 : K)
  have hv₁ : v₁ ≠ 0 := by
    intro h0
    have h1 : (1 : K) = 0 := by simpa [v₁] using congrFun h0 ⟨0, hpos₁⟩
    exact one_ne_zero h1
  have hv₂ : v₂ ≠ 0 := by
    intro h0
    have h1 : (1 : K) = 0 := by simpa [v₂] using congrFun h0 ⟨0, hpos₂⟩
    exact one_ne_zero h1
  have hsurj₁ := surjective_orbit_of_simple hsim₁ hv₁
  have hsurj₂ := surjective_orbit_of_simple hsim₂ hv₂
  have hker_char : ∀ (S : OMA.S_arxiv_2604_04505.RightModule K A)
      (hsim : ∀ W : Submodule K (Fin S.1 → K),
        (∀ (a : Aᵐᵒᵖ) (x : Fin S.1 → K), x ∈ W → S.2 a x ∈ W) → W = ⊥ ∨ W = ⊤)
      (v : Fin S.1 → K) (_ : v ≠ 0) (b : A),
      S.2 (MulOpposite.op b) v = 0 ↔ ¬ IsUnit b := by
    intro S hsim v hv b
    constructor
    · rintro hb0 ⟨u, rfl⟩
      apply hv
      calc
        v = S.2 1 v := by simp
        _ = S.2 (MulOpposite.op (↑u⁻¹ : A) * MulOpposite.op (↑u : A)) v := by
              rw [← MulOpposite.op_mul, Units.mul_inv, MulOpposite.op_one]
        _ = S.2 (MulOpposite.op (↑u⁻¹ : A)) (S.2 (MulOpposite.op (↑u : A)) v) := by
              rw [map_mul, Module.End.mul_apply]
        _ = 0 := by rw [hb0, map_zero]
    · intro hnot_unit
      by_contra hb_ne
      have hsurj_b := surjective_orbit_of_simple hsim hb_ne
      obtain ⟨x, hx⟩ := hsurj_b v
      have hbx : S.2 (MulOpposite.op (b * x)) v = v := by
        change S.2 (MulOpposite.op x * MulOpposite.op b) v = v
        rw [map_mul, Module.End.mul_apply]
        exact hx
      have h1sub : S.2 (MulOpposite.op (1 - b * x)) v = 0 := by
        rw [MulOpposite.op_sub, map_sub, LinearMap.sub_apply, MulOpposite.op_one, map_one,
          Module.End.one_apply, hbx, sub_self]
      have hnot_1sub : ¬ IsUnit (1 - b * x) := by
        rintro ⟨u, hu⟩
        apply hv
        calc
          v = S.2 (MulOpposite.op (↑u⁻¹ : A) * MulOpposite.op (↑u : A)) v := by
                rw [← MulOpposite.op_mul, Units.mul_inv, MulOpposite.op_one, map_one]; rfl
          _ = S.2 (MulOpposite.op (↑u⁻¹ : A)) (S.2 (MulOpposite.op (1 - b * x)) v) := by
                rw [map_mul, Module.End.mul_apply, hu]
          _ = 0 := by rw [h1sub, map_zero]
      rcases IsLocalRing.isUnit_or_isUnit_of_add_one (add_sub_cancel (b * x) 1) with hbu | h1u
      · exact hnot_unit (isUnit_of_mul_isUnit_left (K := K) hbu)
      · exact hnot_1sub h1u
  refine isomorphic_of_orbit_ker_eq (fun _ => rfl) (fun _ => rfl) hsurj₁ hsurj₂ ?_
  ext b
  simp only [LinearMap.mem_ker]
  exact (hker_char S₁ hsim₁ v₁ hv₁ b).trans (hker_char S₂ hsim₂ v₂ hv₂ b).symm

theorem not_brick_infinite_of_isLocalRing {K A : Type} [Field K] [Ring A] [Algebra K A]
    [Module.Finite K A] [IsLocalRing A] :
    ¬ ∃ M : ℕ → OMA.S_arxiv_2604_04505.RightModule K A,
      (∀ i, OMA.S_arxiv_2604_04505.IsBrick (M i)) ∧
      ∀ i j, i ≠ j → ¬ OMA.S_arxiv_2604_04505.Isomorphic (M i) (M j) := by
  rintro ⟨M, hbrick, hnoniso⟩
  obtain ⟨N₀, hN₀⟩ := exists_shift_nonSimple M hbrick hnoniso
  let M₀ := M (0 + N₀)
  obtain ⟨S, ι, hS_pos, hS_sim, hι_inj, hι_int⟩ := exists_simple_sub M₀ (hbrick (0 + N₀)).1
  obtain ⟨Q, π, hQ_pos, hQ_sim, hπ_surj, hπ_int⟩ := exists_simple_quot M₀ (hbrick (0 + N₀)).1
  exact noniso_simple_sub_quot_of_isBrick_not_simple (hbrick (0 + N₀)) (hN₀ 0).2
    hS_pos hS_sim hι_inj hι_int hπ_surj hπ_int
    (isomorphic_simples_of_isLocalRing hS_pos hS_sim hQ_pos hQ_sim)

/-! ### Pillar 4: Unconditional Sharp Dimension Threshold `4 ≤ Module.finrank K A` -/

lemma three_le_finrank_of_noncomm {K R : Type} [Field K] [Ring R] [Algebra K R]
    [Module.Finite K R] {x y : R} (hxy : x * y ≠ y * x) :
    3 ≤ Module.finrank K R := by
  have hli : LinearIndependent K ![1, x, y] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    change g 0 • (1 : R) + g 1 • x + g 2 • y = 0 at hg
    have hg2 : g 2 = 0 := by
      by_contra h2
      have hy : g 2 • y = -(g 0 • (1 : R) + g 1 • x) := by
        calc
          g 2 • y = (g 0 • (1 : R) + g 1 • x + g 2 • y) - (g 0 • (1 : R) + g 1 • x) := by abel
          _ = -(g 0 • (1 : R) + g 1 • x) := by rw [hg, zero_sub]
      have hcomm2 : g 2 • (x * y - y * x) = 0 := by
        calc
          g 2 • (x * y - y * x) = x * (g 2 • y) - (g 2 • y) * x := by
            rw [smul_sub, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
          _ = x * -(g 0 • (1 : R) + g 1 • x) - -(g 0 • (1 : R) + g 1 • x) * x := by rw [hy]
          _ = 0 := by simp [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      exact hxy (sub_eq_zero.mp ((smul_eq_zero.mp hcomm2).resolve_left h2))
    rw [hg2, zero_smul, add_zero] at hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      have hx : g 1 • x = -(g 0 • (1 : R)) := by
        calc
          g 1 • x = (g 0 • (1 : R) + g 1 • x) - g 0 • (1 : R) := by abel
          _ = -(g 0 • (1 : R)) := by rw [hg, zero_sub]
      have hcomm1 : g 1 • (x * y - y * x) = 0 := by
        calc
          g 1 • (x * y - y * x) = (g 1 • x) * y - y * (g 1 • x) := by
            rw [smul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
          _ = -(g 0 • (1 : R)) * y - y * -(g 0 • (1 : R)) := by rw [hx]
          _ = 0 := by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      exact hxy (sub_eq_zero.mp ((smul_eq_zero.mp hcomm1).resolve_left h1))
    rw [hg1, zero_smul, add_zero] at hg
    have hg0 : g 0 = 0 := by
      by_contra h0
      have hone : (1 : R) = 0 := (smul_eq_zero.mp hg).resolve_left h0
      apply hxy
      rw [← mul_one (x * y), ← mul_one (y * x), hone, mul_zero, mul_zero]
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
    · exact hg2
  simpa using hli.fintype_card_le_finrank

theorem comm_of_finrank_le_two {K R : Type} [Field K] [Ring R] [Algebra K R]
    [Module.Finite K R] (hle : Module.finrank K R ≤ 2) :
    ∀ x y : R, x * y = y * x := by
  intro x y
  by_contra hne
  have h3 := three_le_finrank_of_noncomm (K := K) hne
  omega

lemma end_comm_of_finrank_range_le_two {K A : Type} [Field K] [Ring A] [Algebra K A]
    [Module.Finite K A]
    (S : OMA.S_arxiv_2604_04505.RightModule K A)
    (hle : Module.finrank K (LinearMap.range S.2.toLinearMap) ≤ 2) :
    ∀ a b : A, S.2 (MulOpposite.op (a * b)) = S.2 (MulOpposite.op (b * a)) := by
  let Rsub : Subalgebra K (Module.End K (Fin S.1 → K)) := S.2.range
  have hsub_eq : Subalgebra.toSubmodule Rsub = LinearMap.range S.2.toLinearMap := by
    ext f; rfl
  have hfr : Module.finrank K Rsub ≤ 2 := by
    change Module.finrank K (Subalgebra.toSubmodule Rsub) ≤ 2
    rwa [hsub_eq]
  intro a b
  let x : Rsub := ⟨S.2 (MulOpposite.op a), ⟨MulOpposite.op a, rfl⟩⟩
  let y : Rsub := ⟨S.2 (MulOpposite.op b), ⟨MulOpposite.op b, rfl⟩⟩
  have hxy : y * x = x * y := comm_of_finrank_le_two hfr y x
  have hval : S.2 (MulOpposite.op b) * S.2 (MulOpposite.op a) =
      S.2 (MulOpposite.op a) * S.2 (MulOpposite.op b) := congrArg Subtype.val hxy
  calc
    S.2 (MulOpposite.op (a * b)) = S.2 (MulOpposite.op b) * S.2 (MulOpposite.op a) := by
          rw [MulOpposite.op_mul, map_mul]
    _ = S.2 (MulOpposite.op a) * S.2 (MulOpposite.op b) := hval
    _ = S.2 (MulOpposite.op (b * a)) := by rw [← map_mul, ← MulOpposite.op_mul]

lemma t2_nonSimple_brick_coord {K A : Type} [Field K] [Ring A] [Algebra K A]
    {e₀ j : A}
    (hspan : ∀ a : A, ∃ r₁ r₂ r₃ : K, a = r₁ • (1 : A) + r₂ • e₀ + r₃ • j)
    (he₀_idem : e₀ * e₀ = e₀) (he₀j : e₀ * j = j) (hje₀ : j * e₀ = 0) (hjj : j * j = 0)
    {M : OMA.S_arxiv_2604_04505.RightModule K A}
    (hM : OMA.S_arxiv_2604_04505.IsBrick M)
    (hnot_sim : ∃ U : Submodule K (Fin M.1 → K),
      U ≠ ⊥ ∧ U ≠ ⊤ ∧ ∀ (a : Aᵐᵒᵖ) (v : Fin M.1 → K), v ∈ U → M.2 a v ∈ U) :
    ∃ eM : (Fin 2 → K) ≃ₗ[K] (Fin M.1 → K),
      (∀ c : Fin 2 → K, M.2 (MulOpposite.op e₀) (eM c) = eM ![c 0, 0]) ∧
      (∀ c : Fin 2 → K, M.2 (MulOpposite.op j) (eM c) = eM ![0, c 0]) := by
  let E : Module.End K (Fin M.1 → K) := M.2 (MulOpposite.op e₀)
  let T : Module.End K (Fin M.1 → K) := M.2 (MulOpposite.op j)
  have hEE : E.comp E = E := by
    change M.2 (MulOpposite.op e₀) * M.2 (MulOpposite.op e₀) = E
    rw [← map_mul, ← MulOpposite.op_mul, he₀_idem]
  have hTE : T.comp E = T := by
    change M.2 (MulOpposite.op j) * M.2 (MulOpposite.op e₀) = T
    rw [← map_mul, ← MulOpposite.op_mul, he₀j]
  have hET : E.comp T = 0 := by
    change M.2 (MulOpposite.op e₀) * M.2 (MulOpposite.op j) = 0
    rw [← map_mul, ← MulOpposite.op_mul, hje₀, MulOpposite.op_zero, map_zero]
  have hTT : T.comp T = 0 := by
    change M.2 (MulOpposite.op j) * M.2 (MulOpposite.op j) = 0
    rw [← map_mul, ← MulOpposite.op_mul, hjj, MulOpposite.op_zero, map_zero]
  have hT_ne : T ≠ 0 := by
    intro hT0
    have hact_comm : ∀ a b : Aᵐᵒᵖ, M.2 a * M.2 b = M.2 b * M.2 a := by
      intro a b
      obtain ⟨r₁, r₂, r₃, ha⟩ := hspan a.unop
      obtain ⟨s₁, s₂, s₃, hb⟩ := hspan b.unop
      have hop_a : a = r₁ • (1 : Aᵐᵒᵖ) + r₂ • MulOpposite.op e₀ + r₃ • MulOpposite.op j :=
        MulOpposite.unop_injective (by simpa using ha)
      have hop_b : b = s₁ • (1 : Aᵐᵒᵖ) + s₂ • MulOpposite.op e₀ + s₃ • MulOpposite.op j :=
        MulOpposite.unop_injective (by simpa using hb)
      have hMa : M.2 a = r₁ • (1 : Module.End K (Fin M.1 → K)) + r₂ • E := by
        rw [hop_a, map_add, map_add, map_smul, map_smul, map_smul, map_one]
        change _ + _ + r₃ • T = _
        rw [hT0, smul_zero, add_zero]
      have hMb : M.2 b = s₁ • (1 : Module.End K (Fin M.1 → K)) + s₂ • E := by
        rw [hop_b, map_add, map_add, map_smul, map_smul, map_smul, map_one]
        change _ + _ + s₃ • T = _
        rw [hT0, smul_zero, add_zero]
      rw [hMa, hMb]
      refine LinearMap.ext fun x => ?_
      ext idx
      simp only [Module.End.mul_apply, Module.End.one_apply, LinearMap.add_apply,
        LinearMap.smul_apply, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mul_add, ← mul_assoc]
      rw [mul_comm s₁ r₁, mul_comm s₁ r₂, mul_comm s₂ r₁, mul_comm s₂ r₂]
      abel
    rcases hnot_sim with ⟨U, hU_bot, hU_top, hU_inv⟩
    rcases simple_of_isBrick_of_action_comm hM hact_comm U hU_inv with rfl | rfl
    · exact hU_bot rfl
    · exact hU_top rfl
  obtain ⟨w, hw⟩ : ∃ w : Fin M.1 → K, T w ≠ 0 := by
    by_contra hall
    exact hT_ne (LinearMap.ext fun x => not_ne_iff.mp fun hnx => hall ⟨x, hnx⟩)
  let u₁ : Fin M.1 → K := E w
  let u₀ : Fin M.1 → K := T w
  have hTu₁ : T u₁ = u₀ := by simpa [u₁, u₀, LinearMap.comp_apply] using congrFun (congrArg DFunLike.coe hTE) w
  have hEu₁ : E u₁ = u₁ := by simpa [u₁, LinearMap.comp_apply] using congrFun (congrArg DFunLike.coe hEE) w
  have hEu₀ : E u₀ = 0 := by simpa [u₀, LinearMap.comp_apply] using congrFun (congrArg DFunLike.coe hET) w
  have hTu₀ : T u₀ = 0 := by simpa [u₀, LinearMap.comp_apply] using congrFun (congrArg DFunLike.coe hTT) w
  have hu₁_ne : u₁ ≠ 0 := by
    intro h0
    have hu₀_zero : u₀ = 0 := by rw [← hTu₁, h0, map_zero]
    exact hw hu₀_zero
  obtain ⟨k, hk⟩ : ∃ k : Fin M.1, u₀ k ≠ 0 := Function.ne_iff.mp hw
  let φ₀ : (Fin M.1 → K) →ₗ[K] K := (u₀ k)⁻¹ • LinearMap.proj k
  have hφ₀_u₀ : φ₀ u₀ = 1 := by simp [φ₀, inv_mul_cancel₀ hk]
  let ψ : (Fin M.1 → K) →ₗ[K] K := φ₀.comp (LinearMap.id - E)
  have hψ_u₀ : ψ u₀ = 1 := by simp [ψ, LinearMap.sub_apply, hEu₀, hφ₀_u₀]
  have hψ_E : ∀ x : Fin M.1 → K, ψ (E x) = 0 := by
    intro x
    have hEEx : E (E x) = E x := congrFun (congrArg DFunLike.coe hEE) x
    change φ₀ (E x - E (E x)) = 0
    rw [hEEx, sub_self, map_zero]
  have hψ_u₁ : ψ u₁ = 0 := hψ_E w
  let P : Module.End K (Fin M.1 → K) :=
    (LinearMap.smulRight (ψ.comp T) u₁) + (LinearMap.smulRight ψ u₀)
  have hP_apply : ∀ x, P x = ψ (T x) • u₁ + ψ x • u₀ := fun _ => rfl
  have hP_E : ∀ x, P (E x) = E (P x) := by
    intro x
    have hTEx : T (E x) = T x := congrFun (congrArg DFunLike.coe hTE) x
    rw [hP_apply, hP_apply, hTEx, hψ_E, zero_smul, add_zero, map_add, map_smul, map_smul,
      hEu₁, hEu₀, smul_zero, add_zero]
  have hP_T : ∀ x, P (T x) = T (P x) := by
    intro x
    have hTTx : T (T x) = 0 := congrFun (congrArg DFunLike.coe hTT) x
    rw [hP_apply, hP_apply, hTTx, map_zero, zero_smul, zero_add, map_add, map_smul, map_smul,
      hTu₁, hTu₀, smul_zero, add_zero]
  have hP_int : OMA.S_arxiv_2604_04505.Intertwines M M P := by
    intro a x
    obtain ⟨r₁, r₂, r₃, ha⟩ := hspan a.unop
    have hop_a : a = r₁ • (1 : Aᵐᵒᵖ) + r₂ • MulOpposite.op e₀ + r₃ • MulOpposite.op j :=
      MulOpposite.unop_injective (by simpa using ha)
    have hMa : M.2 a x = r₁ • x + r₂ • E x + r₃ • T x := by
      rw [hop_a, map_add, map_add, map_smul, map_smul, map_smul, map_one]
      rfl
    have hMaP : M.2 a (P x) = r₁ • P x + r₂ • E (P x) + r₃ • T (P x) := by
      rw [hop_a, map_add, map_add, map_smul, map_smul, map_smul, map_one]
      rfl
    rw [hMa, hMaP, map_add, map_add, map_smul, map_smul, map_smul, hP_E, hP_T]
  have hP_u₁ : P u₁ = u₁ := by rw [hP_apply, hTu₁, hψ_u₀, hψ_u₁, one_smul, zero_smul, add_zero]
  have hP_u₀ : P u₀ = u₀ := by rw [hP_apply, hTu₀, map_zero, hψ_u₀, zero_smul, one_smul, zero_add]
  have hP_idem : P.comp P = P := LinearMap.ext fun x => by
    rw [LinearMap.comp_apply, hP_apply x, map_add, map_smul, map_smul, hP_u₁, hP_u₀]
  have hP_ne : P ≠ 0 := fun h0 => hu₁_ne (by rw [← hP_u₁, h0]; rfl)
  have hP_id : P = LinearMap.id :=
    (idempotent_intertwines_of_isBrick hM hP_int hP_idem).resolve_left hP_ne
  let fwd : (Fin 2 → K) →ₗ[K] (Fin M.1 → K) :=
    (LinearMap.smulRight (LinearMap.proj 0) u₁) + (LinearMap.smulRight (LinearMap.proj 1) u₀)
  let bwd : (Fin M.1 → K) →ₗ[K] (Fin 2 → K) :=
    LinearMap.pi ![ψ.comp T, ψ]
  let eM : (Fin 2 → K) ≃ₗ[K] (Fin M.1 → K) :=
    { toLinearMap := fwd
      invFun := bwd
      left_inv := fun c => by
        funext i
        fin_cases i
        · change ψ (T (c 0 • u₁ + c 1 • u₀)) = c 0
          rw [map_add, map_smul, map_smul, hTu₁, hTu₀, smul_zero, add_zero, map_smul, hψ_u₀,
            smul_eq_mul, mul_one]
        · change ψ (c 0 • u₁ + c 1 • u₀) = c 1
          rw [map_add, map_smul, map_smul, hψ_u₁, hψ_u₀, smul_zero, zero_add, smul_eq_mul,
            mul_one]
      right_inv := fun x => by
        change ψ (T x) • u₁ + ψ x • u₀ = x
        simpa [hP_apply] using congrFun (congrArg DFunLike.coe hP_id) x }
  refine ⟨eM, ?_, ?_⟩
  · intro c
    change E (c 0 • u₁ + c 1 • u₀) = (c 0 : K) • u₁ + (0 : K) • u₀
    rw [map_add, map_smul, map_smul, hEu₁, hEu₀, smul_zero, zero_smul]
  · intro c
    change T (c 0 • u₁ + c 1 • u₀) = (0 : K) • u₁ + (c 0 : K) • u₀
    rw [map_add, map_smul, map_smul, hTu₁, hTu₀, smul_zero, add_zero, zero_smul, zero_add]

theorem four_le_finrank_of_brick_infinite {K A : Type} [Field K] [Ring A] [Algebra K A]
    [Module.Finite K A]
    (hbrick_inf : ∃ M : ℕ → OMA.S_arxiv_2604_04505.RightModule K A,
      (∀ i, OMA.S_arxiv_2604_04505.IsBrick (M i)) ∧
      ∀ i j, i ≠ j → ¬ OMA.S_arxiv_2604_04505.Isomorphic (M i) (M j)) :
    4 ≤ Module.finrank K A := by
  classical
  by_contra hlt4
  have hnoncomm : ∃ x y : A, x * y ≠ y * x := by
    by_contra hno
    exact not_brick_infinite_of_comm (fun x y => not_ne_iff.mp fun hne => hno ⟨x, y, hne⟩)
      hbrick_inf
  rcases hnoncomm with ⟨x₀, y₀, hx₀y₀⟩
  have h3 : 3 ≤ Module.finrank K A := three_le_finrank_of_noncomm (K := K) hx₀y₀
  have hfr3 : Module.finrank K A = 3 := by omega
  rcases hbrick_inf with ⟨M, hbrick, hnoniso⟩
  obtain ⟨N₀, hN₀⟩ := exists_shift_nonSimple M hbrick hnoniso
  let M₀ := M (0 + N₀)
  obtain ⟨S₁, ι₁, hS₁_pos, hS₁_sim, hι₁_inj, hι₁_int⟩ :=
    exists_simple_sub M₀ (hbrick (0 + N₀)).1
  obtain ⟨S₂, π₂, hS₂_pos, hS₂_sim, hπ₂_surj, hπ₂_int⟩ :=
    exists_simple_quot M₀ (hbrick (0 + N₀)).1
  have hS₁₂_noniso : ¬ OMA.S_arxiv_2604_04505.Isomorphic S₁ S₂ :=
    noniso_simple_sub_quot_of_isBrick_not_simple (hbrick (0 + N₀)) (hN₀ 0).2
      hS₁_pos hS₁_sim hι₁_inj hι₁_int hπ₂_surj hπ₂_int
  let S_pair : Fin 2 → OMA.S_arxiv_2604_04505.RightModule K A := ![S₁, S₂]
  have hpair_pos : ∀ i : Fin 2, 0 < (S_pair i).1 := by
    intro i; fin_cases i <;> assumption
  have hpair_sim : ∀ (i : Fin 2) (W : Submodule K (Fin (S_pair i).1 → K)),
      (∀ (a : Aᵐᵒᵖ) (x : Fin (S_pair i).1 → K), x ∈ W → (S_pair i).2 a x ∈ W) → W = ⊥ ∨ W = ⊤ := by
    intro i; fin_cases i <;> assumption
  have hpair_noniso : ∀ i j : Fin 2, i ≠ j →
      ¬ OMA.S_arxiv_2604_04505.Isomorphic (S_pair i) (S_pair j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact hS₁₂_noniso
    · exact fun h => hS₁₂_noniso (isomorphic_symm h)
    · exact False.elim (hij rfl)
  have hsum_le : S₁.1 + S₂.1 ≤ 3 := by
    have hs := sum_dim_simples_le_finrank S_pair hpair_pos hpair_sim hpair_noniso
    simpa [S_pair, Fin.sum_univ_two, hfr3] using hs
  let v_pair : ∀ i : Fin 2, Fin (S_pair i).1 → K := fun i => Pi.single ⟨0, hpair_pos i⟩ (1 : K)
  have hv_pair : ∀ i : Fin 2, v_pair i ≠ 0 := by
    intro i h0
    have h1 : (1 : K) = 0 := by simpa [v_pair] using congrFun h0 ⟨0, hpair_pos i⟩
    exact one_ne_zero h1
  let P_pair : A →ₗ[K] (∀ i : Fin 2, Fin (S_pair i).1 → K) :=
    LinearMap.pi fun i : Fin 2 =>
      { toFun := fun a : A => (S_pair i).2 (MulOpposite.op a) (v_pair i)
        map_add' := fun a b => by simp [MulOpposite.op_add]
        map_smul' := fun (r : K) (a : A) => by
          rw [MulOpposite.op_smul, map_smul, LinearMap.smul_apply]; rfl }
  have hP_surj : Function.Surjective P_pair :=
    surjective_pi_orbit_of_pairwise_noniso_simples 2 S_pair hpair_pos hpair_sim hpair_noniso
      v_pair hv_pair
  by_cases hsum3 : S₁.1 + S₂.1 = 3
  · have hcod_fr : Module.finrank K (∀ i : Fin 2, Fin (S_pair i).1 → K) = Module.finrank K A := by
      simp [Module.finrank_pi_fintype, S_pair, Fin.sum_univ_two, hsum3, hfr3]
    have hP_inj : Function.Injective P_pair :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hcod_fr.symm).mpr hP_surj
    let eP : A ≃ₗ[K] (∀ i : Fin 2, Fin (S_pair i).1 → K) :=
      LinearEquiv.ofBijective P_pair ⟨hP_inj, hP_surj⟩
    have heP_apply : ∀ a : A, eP a = P_pair a := fun _ => rfl
    have hP_mul : ∀ (a b : A) (i : Fin 2),
        P_pair (a * b) i = (S_pair i).2 (MulOpposite.op b) (P_pair a i) := by
      intro a b i
      change (S_pair i).2 (MulOpposite.op b * MulOpposite.op a) (v_pair i) = _
      rw [map_mul, Module.End.mul_apply]
      rfl
    have hker_eq : ∀ i : Fin 2, ∀ a : A, P_pair a i = 0 → (S_pair i).2 (MulOpposite.op a) = 0 := by
      intro i a hai
      let j : Fin 2 := 1 - i
      have hij : j ≠ i := by fin_cases i <;> decide
      have hji_zero : ∀ c : A, ∀ x : Fin (S_pair j).1 → K,
          P_pair (c * eP.symm (Pi.single j x)) i = 0 := by
        intro c
        let Fc : (Fin (S_pair j).1 → K) →ₗ[K] (Fin (S_pair i).1 → K) :=
          (LinearMap.proj i).comp (P_pair.comp
            ((LinearMap.mulLeft K c).comp
              (eP.symm.toLinearMap.comp
                (LinearMap.single K (fun k : Fin 2 => Fin (S_pair k).1 → K) j))))
        have hFc_int : OMA.S_arxiv_2604_04505.Intertwines (S_pair j) (S_pair i) Fc := by
          intro b x
          let a₀ : A := eP.symm (Pi.single j x)
          have ha₀ : P_pair a₀ = Pi.single j x := eP.apply_symm_apply _
          have ha₀b : eP.symm (Pi.single j ((S_pair j).2 b x)) = a₀ * b.unop := by
            apply eP.injective
            rw [eP.apply_symm_apply, heP_apply]
            funext k
            rw [hP_mul, MulOpposite.op_unop, ha₀]
            by_cases hkj : k = j
            · subst hkj; simp
            · simp [Pi.single_eq_of_ne hkj]
          calc
            Fc ((S_pair j).2 b x)
                = P_pair (c * eP.symm (Pi.single j ((S_pair j).2 b x))) i := rfl
            _ = P_pair (c * (a₀ * b.unop)) i := by rw [ha₀b]
            _ = P_pair ((c * a₀) * b.unop) i := by rw [mul_assoc]
            _ = (S_pair i).2 b (P_pair (c * a₀) i) := by
                  simpa using hP_mul (c * a₀) b.unop i
            _ = (S_pair i).2 b (Fc x) := rfl
        have hFc0 : Fc = 0 := by
          by_contra hne
          exact hpair_noniso j i hij
            (schur_isomorphic_of_simple (hpair_sim j) (hpair_sim i) hFc_int hne)
        intro x
        simpa [Fc] using congrFun (congrArg DFunLike.coe hFc0) x
      have ha_eq : a = eP.symm (Pi.single j (P_pair a j)) := by
        apply eP.injective
        rw [eP.apply_symm_apply, heP_apply]
        funext k
        by_cases hkj : k = j
        · subst hkj; simp
        · have hki : k = i := by fin_cases i <;> fin_cases k <;> simp_all [j]
          subst hki
          simp [hai, Pi.single_eq_of_ne hij.symm]
      refine LinearMap.ext fun z => ?_
      have hsurj_i := surjective_orbit_of_simple (hpair_sim i) (hv_pair i)
      obtain ⟨c, rfl⟩ := hsurj_i z
      change (S_pair i).2 (MulOpposite.op a) (P_pair c i) = 0
      rw [← hP_mul c a i, ha_eq]
      exact hji_zero c (P_pair a j)
    have hcomm_i : ∀ i : Fin 2, ∀ a b : A,
        (S_pair i).2 (MulOpposite.op (a * b)) = (S_pair i).2 (MulOpposite.op (b * a)) := by
      intro i
      let φi : A →ₗ[K] Module.End K (Fin (S_pair i).1 → K) :=
        { toFun := fun a => (S_pair i).2 (MulOpposite.op a)
          map_add' := fun a b => by simp [MulOpposite.op_add]
          map_smul' := fun (r : K) (a : A) => by rw [MulOpposite.op_smul, map_smul]; rfl }
      let πi : A →ₗ[K] (Fin (S_pair i).1 → K) := (LinearMap.proj i).comp P_pair
      have hπi_surj : Function.Surjective πi := by
        intro y
        obtain ⟨a, ha⟩ := hP_surj (Pi.single i y)
        exact ⟨a, by simp [πi, ha]⟩
      have hker_φπ : LinearMap.ker φi = LinearMap.ker πi := by
        ext a
        constructor
        · intro ha
          have ha' : φi a = 0 := ha
          show P_pair a i = 0
          change (φi a) (v_pair i) = 0
          rw [ha', LinearMap.zero_apply]
        · intro ha
          exact hker_eq i a ha
      have hrr_φ := LinearMap.finrank_range_add_finrank_ker φi
      have hrr_π := LinearMap.finrank_range_add_finrank_ker πi
      have hran_π : Module.finrank K (LinearMap.range πi) = (S_pair i).1 := by
        rw [LinearMap.range_eq_top.mpr hπi_surj]
        simp
      have hfr_φ : Module.finrank K (LinearMap.range φi) = (S_pair i).1 := by
        rw [hker_φπ] at hrr_φ
        omega
      have hran_eq : LinearMap.range (S_pair i).2.toLinearMap = LinearMap.range φi := by
        ext f
        simp only [LinearMap.mem_range, AlgHom.toLinearMap_apply, φi, LinearMap.coe_mk,
          AddHom.coe_mk]
        exact ⟨fun ⟨a, ha⟩ => ⟨a.unop, by simpa using ha⟩, fun ⟨a, ha⟩ => ⟨MulOpposite.op a, ha⟩⟩
      have hle2 : Module.finrank K (LinearMap.range (S_pair i).2.toLinearMap) ≤ 2 := by
        rw [hran_eq, hfr_φ]
        fin_cases i <;> simp [S_pair] <;> omega
      exact end_comm_of_finrank_range_le_two (S_pair i) hle2
    apply hx₀y₀
    apply hP_inj
    funext i
    change (S_pair i).2 (MulOpposite.op (x₀ * y₀)) (v_pair i) =
      (S_pair i).2 (MulOpposite.op (y₀ * x₀)) (v_pair i)
    rw [hcomm_i i x₀ y₀]
  · have hS₁_one : S₁.1 = 1 := by omega
    have hS₂_one : S₂.1 = 1 := by omega
    have hv_eq_one : ∀ (i : Fin 2) (x : Fin (S_pair i).1 → K),
        x = (x ⟨0, hpair_pos i⟩) • v_pair i := by
      intro i x
      ext ⟨k, hk⟩
      have hk0 : k = 0 := by fin_cases i <;> simp [S_pair, hS₁_one, hS₂_one] at hk <;> omega
      subst hk0
      simp [v_pair]
    have hker_ideal : ∀ j ∈ LinearMap.ker P_pair, ∀ b : A,
        b * j ∈ LinearMap.ker P_pair ∧ j * b ∈ LinearMap.ker P_pair := by
      intro j hj b
      rw [LinearMap.mem_ker] at hj ⊢
      have hj_act : ∀ i : Fin 2, (S_pair i).2 (MulOpposite.op j) = 0 := by
        intro i
        refine LinearMap.ext fun x => ?_
        rw [hv_eq_one i x, map_smul, show (S_pair i).2 (MulOpposite.op j) (v_pair i) = 0 from
          congrFun hj i, smul_zero, LinearMap.zero_apply]
      constructor
      · funext i
        change (S_pair i).2 (MulOpposite.op j * MulOpposite.op b) (v_pair i) = 0
        rw [map_mul, Module.End.mul_apply, hj_act i, LinearMap.zero_apply]
      · funext i
        change (S_pair i).2 (MulOpposite.op b * MulOpposite.op j) (v_pair i) = 0
        rw [map_mul, Module.End.mul_apply, hj_act i, LinearMap.zero_apply, map_zero]
    have hran_fr : Module.finrank K (LinearMap.range P_pair) = 2 := by
      rw [LinearMap.range_eq_top.mpr hP_surj]
      simp [Module.finrank_pi_fintype, S_pair, Fin.sum_univ_two, hS₁_one, hS₂_one]
    have hker_fr : Module.finrank K (LinearMap.ker P_pair) = 1 := by
      have hrr := LinearMap.finrank_range_add_finrank_ker P_pair
      omega
    let bJ := Module.finBasis K (LinearMap.ker P_pair)
    let j : A := (bJ ⟨0, by rw [hker_fr]; omega⟩).1
    have hj_mem : j ∈ LinearMap.ker P_pair := (bJ ⟨0, by rw [hker_fr]; omega⟩).2
    have hj_ne : j ≠ 0 := Subtype.coe_ne_coe.mpr (bJ.ne_zero ⟨0, by rw [hker_fr]; omega⟩)
    have hker_span : ∀ k ∈ LinearMap.ker P_pair, ∃ c : K, k = c • j := by
      intro k hk
      let c := (bJ.repr ⟨k, hk⟩) ⟨0, by rw [hker_fr]; omega⟩
      refine ⟨c, ?_⟩
      have hsum := bJ.sum_repr ⟨k, hk⟩
      have huniv : (Finset.univ : Finset (Fin (Module.finrank K (LinearMap.ker P_pair)))) =
          {⟨0, by rw [hker_fr]; omega⟩} := by
        ext ⟨idx, hidx⟩
        simp only [Finset.mem_univ, Finset.mem_singleton, Fin.ext_iff, true_iff]
        omega
      rw [huniv, Finset.sum_singleton] at hsum
      exact (congrArg Subtype.val hsum).symm
    obtain ⟨e, he⟩ := hP_surj (Pi.single 0 (v_pair 0))
    have hspan_ej : ∀ a : A, ∃ r₁ r₂ r₃ : K, a = r₁ • (1 : A) + r₂ • e + r₃ • j := by
      intro a
      let c₁ : K := (P_pair a 0) ⟨0, hpair_pos 0⟩
      let c₂ : K := (P_pair a 1) ⟨0, hpair_pos 1⟩
      have hdiff : a - (c₂ • (1 : A) + (c₁ - c₂) • e) ∈ LinearMap.ker P_pair := by
        rw [LinearMap.mem_ker]
        funext i
        simp only [map_sub, map_add, map_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
          Pi.zero_apply]
        have hP1 : P_pair 1 i = v_pair i := by simp [P_pair]
        rw [hP1, he]
        fin_cases i
        · simp only [Fin.zero_eta, Pi.single_eq_same]
          rw [← add_smul, add_sub_cancel]
          exact sub_eq_zero.mpr (hv_eq_one 0 (P_pair a 0))
        · simp only [Fin.mk_one, Pi.single_eq_of_ne one_ne_zero, smul_zero, add_zero]
          exact sub_eq_zero.mpr (hv_eq_one 1 (P_pair a 1))
      obtain ⟨c₃, hc₃⟩ := hker_span _ hdiff
      exact ⟨c₂, c₁ - c₂, c₃, by rw [← hc₃]; abel⟩
    obtain ⟨μ₁, hμ₁⟩ := hker_span (e * j) (hker_ideal j hj_mem e).1
    obtain ⟨μ₂, hμ₂⟩ := hker_span (j * e) (hker_ideal j hj_mem e).2
    obtain ⟨cj, hjj_c⟩ := hker_span (j * j) (hker_ideal j hj_mem j).1
    have hμ_ne : μ₁ ≠ μ₂ := by
      intro hμ_eq
      have hej_comm : j * e = e * j := by rw [hμ₂, hμ₁, hμ_eq]
      apply hx₀y₀
      obtain ⟨r₁, r₂, r₃, hx⟩ := hspan_ej x₀
      obtain ⟨s₁, s₂, s₃, hy⟩ := hspan_ej y₀
      rw [hx, hy]
      simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one,
        one_mul, hej_comm, smul_add, smul_smul]
      rw [mul_comm s₁ r₁, mul_comm s₁ r₂, mul_comm s₁ r₃, mul_comm s₂ r₁, mul_comm s₂ r₂,
        mul_comm s₂ r₃, mul_comm s₃ r₁, mul_comm s₃ r₂, mul_comm s₃ r₃]
      abel
    have hjj : j * j = 0 := by
      have hassoc : (j * e) * j = j * (e * j) := mul_assoc j e j
      rw [hμ₂, hμ₁, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hjj_c, smul_smul, smul_smul] at hassoc
      have hsub : ((μ₂ - μ₁) * cj) • j = 0 := by rw [sub_mul, sub_smul, hassoc, sub_self]
      rcases smul_eq_zero.mp hsub with hmul0 | hj0
      · have hc0 : cj = 0 := (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hμ_ne.symm)
        rw [hjj_c, hc0, zero_smul]
      · exact False.elim (hj_ne hj0)
    have hee_mem : e * e - e ∈ LinearMap.ker P_pair := by
      rw [LinearMap.mem_ker]
      funext i
      have hmul_e : P_pair (e * e) i = (S_pair i).2 (MulOpposite.op e) (P_pair e i) := by
        change (S_pair i).2 (MulOpposite.op e * MulOpposite.op e) (v_pair i) = _
        rw [map_mul, Module.End.mul_apply]
        rfl
      simp only [map_sub, Pi.sub_apply, Pi.zero_apply, hmul_e, he]
      fin_cases i
      · simp only [Fin.zero_eta, Pi.single_eq_same]
        have he0 : P_pair e 0 = v_pair 0 := by simpa using congrFun he 0
        exact sub_eq_zero.mpr he0
      · simp
    obtain ⟨α, hα⟩ := hker_span (e * e - e) hee_mem
    have hee : e * e = e := by
      have hcomm_ee : e * (e * e - e) - (e * e - e) * e = 0 := by
        rw [mul_sub, sub_mul, mul_assoc, sub_self]
      rw [hα, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hμ₁, hμ₂, smul_smul, smul_smul,
        ← sub_smul, ← mul_sub] at hcomm_ee
      rcases smul_eq_zero.mp hcomm_ee with hα0 | hj0
      · have hα_zero : α = 0 := (mul_eq_zero.mp hα0).resolve_right (sub_ne_zero.mpr hμ_ne)
        exact sub_eq_zero.mp (by rw [hα, hα_zero, zero_smul])
      · exact False.elim (hj_ne hj0)
    have hμ₁_idem : μ₁ * μ₁ = μ₁ := by
      have h1 : (e * e) * j = e * (e * j) := mul_assoc e e j
      rw [hee, hμ₁, Algebra.mul_smul_comm, hμ₁, smul_smul] at h1
      have hsub : (μ₁ * μ₁ - μ₁) • j = 0 := by rw [sub_smul, h1, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hj_ne)
    have hμ₂_idem : μ₂ * μ₂ = μ₂ := by
      have h1 : (j * e) * e = j * (e * e) := mul_assoc j e e
      rw [hee, hμ₂, Algebra.smul_mul_assoc, hμ₂, smul_smul] at h1
      have hsub : (μ₂ * μ₂ - μ₂) • j = 0 := by rw [sub_smul, h1, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hj_ne)
    have hμ₁_01 : μ₁ = 0 ∨ μ₁ = 1 := by
      have hprod : μ₁ * (μ₁ - 1) = 0 := by rw [mul_sub, mul_one, hμ₁_idem, sub_self]
      rcases mul_eq_zero.mp hprod with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    have hμ₂_01 : μ₂ = 0 ∨ μ₂ = 1 := by
      have hprod : μ₂ * (μ₂ - 1) = 0 := by rw [mul_sub, mul_one, hμ₂_idem, sub_self]
      rcases mul_eq_zero.mp hprod with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    have hex_t2 : ∃ e₀ : A,
        (∀ a : A, ∃ r₁ r₂ r₃ : K, a = r₁ • (1 : A) + r₂ • e₀ + r₃ • j) ∧
        e₀ * e₀ = e₀ ∧ e₀ * j = j ∧ j * e₀ = 0 := by
      rcases hμ₁_01 with rfl | rfl <;> rcases hμ₂_01 with rfl | rfl
      · exact False.elim (hμ_ne rfl)
      · refine ⟨1 - e, ?_, ?_, ?_, ?_⟩
        · intro a
          obtain ⟨r₁, r₂, r₃, ha⟩ := hspan_ej a
          refine ⟨r₁ + r₂, -r₂, r₃, ?_⟩
          rw [ha, add_smul, smul_sub, neg_smul, neg_smul, sub_neg_eq_add]
          abel
        · rw [mul_sub, sub_mul, sub_mul, mul_one, mul_one, one_mul, hee, sub_self, sub_zero]
        · rw [sub_mul, one_mul, hμ₁, zero_smul, sub_zero]
        · rw [mul_sub, mul_one, hμ₂, one_smul, sub_self]
      · exact ⟨e, hspan_ej, hee, by simpa using hμ₁, by simpa using hμ₂⟩
      · exact False.elim (hμ_ne rfl)
    rcases hex_t2 with ⟨e₀, hspan₀, he₀_idem, he₀j, hje₀⟩
    obtain ⟨eM₀, heM₀_e, heM₀_j⟩ :=
      t2_nonSimple_brick_coord hspan₀ he₀_idem he₀j hje₀ hjj (hbrick (0 + N₀)) (hN₀ 0).2
    obtain ⟨eM₁, heM₁_e, heM₁_j⟩ :=
      t2_nonSimple_brick_coord hspan₀ he₀_idem he₀j hje₀ hjj (hbrick (1 + N₀)) (hN₀ 1).2
    apply hnoniso (0 + N₀) (1 + N₀) (by omega)
    refine ⟨eM₀.symm.trans eM₁, ?_⟩
    intro a x
    obtain ⟨r₁, r₂, r₃, ha⟩ := hspan₀ a.unop
    have hop_a : a = r₁ • (1 : Aᵐᵒᵖ) + r₂ • MulOpposite.op e₀ + r₃ • MulOpposite.op j :=
      MulOpposite.unop_injective (by simpa using ha)
    let c : Fin 2 → K := eM₀.symm x
    have hx_eq : x = eM₀ c := (eM₀.apply_symm_apply x).symm
    rw [hx_eq, hop_a, map_add, map_add, map_smul, map_smul, map_smul, map_one,
      map_add, map_add, map_smul, map_smul, map_smul, map_one]
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, LinearMap.add_apply,
      LinearMap.smul_apply, Module.End.one_apply, map_add, map_smul, heM₀_e, heM₀_j,
      eM₀.symm_apply_apply, heM₁_e, heM₁_j]

/-! ### Pillar 5: Finite-Field Fixed-Dimension Finiteness and Subsequence Reductions -/

theorem not_const_dim_noniso_of_finite {K A : Type} [Field K] [Finite K] [Ring A] [Algebra K A]
    [Module.Finite K A] (d : ℕ) :
    ¬ ∃ B : ℕ → OMA.S_arxiv_2604_04505.RightModule K A,
      (∀ i, OMA.S_arxiv_2604_04505.IsBrick (B i) ∧ (B i).1 = d) ∧
      ∀ i j, i ≠ j → ¬ OMA.S_arxiv_2604_04505.Isomorphic (B i) (B j) := by
  rintro ⟨B, hBd, hnoniso⟩
  have : Finite A := Finite.of_surjective _ (Module.finBasis K A).equivFun.symm.surjective
  have : Finite Aᵐᵒᵖ := Finite.of_surjective _ MulOpposite.op_surjective
  let ρ : ℕ → (Aᵐᵒᵖ → (Fin d → K) → (Fin d → K)) := fun i a v k =>
    (B i).2 a (fun m => v (Fin.cast (hBd i).2 m)) (Fin.cast (hBd i).2.symm k)
  have hρ_inj : Function.Injective ρ := by
    intro i j hij
    by_contra hne
    apply hnoniso i j hne
    have hdi := (hBd i).2
    have hdj := (hBd j).2
    let e : (Fin (B i).1 → K) ≃ₗ[K] (Fin (B j).1 → K) :=
      { toFun := fun x m => x (Fin.cast (hdj.trans hdi.symm) m)
        invFun := fun y l => y (Fin.cast (hdi.trans hdj.symm) l)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun x => by ext l; simp
        right_inv := fun y => by ext m; simp }
    refine ⟨e, ?_⟩
    intro a x
    ext m
    have hstep := congrFun (congrFun (congrFun hij a)
      (fun k => x (Fin.cast hdi.symm k))) (Fin.cast hdj m)
    simpa [ρ, e] using hstep
  exact not_injective_infinite_finite ρ hρ_inj

lemma exists_strictMono_nonSimple_of_no_const_dim {K A : Type} [Field K] [Ring A] [Algebra K A]
    [Module.Finite K A]
    (M : ℕ → OMA.S_arxiv_2604_04505.RightModule K A)
    (hbrick : ∀ i, OMA.S_arxiv_2604_04505.IsBrick (M i))
    (hnoniso : ∀ i j, i ≠ j → ¬ OMA.S_arxiv_2604_04505.Isomorphic (M i) (M j))
    (hno_const : ∀ d : ℕ, ¬ ∃ B : ℕ → OMA.S_arxiv_2604_04505.RightModule K A,
      (∀ i, OMA.S_arxiv_2604_04505.IsBrick (B i) ∧ (B i).1 = d) ∧
      ∀ i j, i ≠ j → ¬ OMA.S_arxiv_2604_04505.Isomorphic (B i) (B j)) :
    ∃ M' : ℕ → OMA.S_arxiv_2604_04505.RightModule K A,
      (∀ i, OMA.S_arxiv_2604_04505.IsBrick (M' i) ∧ 2 ≤ (M' i).1 ∧
        ∃ U : Submodule K (Fin (M' i).1 → K), U ≠ ⊥ ∧ U ≠ ⊤ ∧
          ∀ (a : Aᵐᵒᵖ) (v : Fin (M' i).1 → K), v ∈ U → (M' i).2 a v ∈ U) ∧
      StrictMono (fun i => (M' i).1) ∧
      ∀ i j, i ≠ j → ¬ OMA.S_arxiv_2604_04505.Isomorphic (M' i) (M' j) := by
  classical
  obtain ⟨N₀, hN₀⟩ := exists_shift_nonSimple M hbrick hnoniso
  let MS : ℕ → OMA.S_arxiv_2604_04505.RightModule K A := fun i => M (i + N₀)
  have hMS_brick : ∀ i, OMA.S_arxiv_2604_04505.IsBrick (MS i) := fun i => hbrick (i + N₀)
  have hMS_noniso : ∀ i j, i ≠ j → ¬ OMA.S_arxiv_2604_04505.Isomorphic (MS i) (MS j) :=
    fun i j hij => hnoniso _ _ (by omega)
  have hfin_eq : ∀ d : ℕ, Set.Finite {i : ℕ | (MS i).1 = d} := by
    intro d
    by_contra hinf
    have hinf' : Set.Infinite {i : ℕ | (MS i).1 = d} := Set.not_finite.mp hinf
    let emb := hinf'.natEmbedding
    exact hno_const d ⟨fun k => MS (emb k).1,
      fun k => ⟨hMS_brick (emb k).1, (emb k).2⟩,
      fun i j hij => hMS_noniso _ _ fun heq => hij (emb.injective (Subtype.ext heq))⟩
  have hfin_le : ∀ B : ℕ, Set.Finite {i : ℕ | (MS i).1 ≤ B} := by
    intro B
    have hsub : {i : ℕ | (MS i).1 ≤ B} ⊆ ⋃ d ∈ Finset.range (B + 1), {i : ℕ | (MS i).1 = d} := by
      intro i hi
      have hi' : (MS i).1 ≤ B := hi
      simp only [Set.mem_iUnion, Finset.mem_range]
      exact ⟨(MS i).1, by omega, rfl⟩
    exact (Set.Finite.biUnion (Finset.finite_toSet _) fun d _ => hfin_eq d).subset hsub
  have hunbdd : ∀ B : ℕ, ∃ k : ℕ, B < (MS k).1 := by
    intro B
    by_contra hall
    have huniv : (Set.univ : Set ℕ) ⊆ {i : ℕ | (MS i).1 ≤ B} := fun i _ =>
      Nat.le_of_not_lt fun hlt => hall ⟨i, hlt⟩
    exact Set.infinite_univ ((hfin_le B).subset huniv)
  let φ : ℕ → ℕ := fun n =>
    Nat.recOn n 0 (fun _ prev => Classical.choose (hunbdd (MS prev).1))
  have hφ_step : ∀ n : ℕ, (MS (φ n)).1 < (MS (φ (n + 1))).1 := fun n =>
    Classical.choose_spec (hunbdd (MS (φ n)).1)
  have hstrict : StrictMono (fun n => (MS (φ n)).1) := strictMono_nat_of_lt_succ hφ_step
  refine ⟨fun n => MS (φ n), ?_, hstrict, ?_⟩
  · intro n
    exact ⟨hMS_brick (φ n), (hN₀ (φ n)).1, (hN₀ (φ n)).2⟩
  · intro i j hij h_iso
    exact hij (hstrict.injective (dim_eq_of_isomorphic h_iso))

/-! ### Main Reduction Assembly -/

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2604_04505.main := by
  classical
  intro h1 h2 h3 K A _ _ _ _ ⟨M, hbrick, hnoniso⟩
  have h4 : 4 ≤ Module.finrank K A :=
    four_le_finrank_of_brick_infinite ⟨M, hbrick, hnoniso⟩
  have hnoncomm : ∃ x y : A, x * y ≠ y * x := by
    by_contra hno
    exact not_brick_infinite_of_comm (fun x y => not_ne_iff.mp fun hne => hno ⟨x, y, hne⟩)
      ⟨M, hbrick, hnoniso⟩
  have hnlocal : ¬ IsLocalRing A := fun hloc =>
    @not_brick_infinite_of_isLocalRing K A _ _ _ _ hloc ⟨M, hbrick, hnoniso⟩
  by_cases hfinK : Finite K
  · have hno_const : ∀ d : ℕ, ¬ ∃ B : ℕ → OMA.S_arxiv_2604_04505.RightModule K A,
        (∀ i, OMA.S_arxiv_2604_04505.IsBrick (B i) ∧ (B i).1 = d) ∧
        ∀ i j, i ≠ j → ¬ OMA.S_arxiv_2604_04505.Isomorphic (B i) (B j) :=
      fun d => @not_const_dim_noniso_of_finite K A _ hfinK _ _ _ d
    obtain ⟨M', hM'_prop, hM'_mono, hM'_noniso⟩ :=
      exists_strictMono_nonSimple_of_no_const_dim M hbrick hnoniso hno_const
    exact @h3 K A _ hfinK _ _ _ h4 hnoncomm hnlocal ⟨M', hM'_prop, hM'_mono, hM'_noniso⟩
  · have : Infinite K := not_finite_iff_infinite.mp hfinK
    by_cases hex_const : ∃ d : ℕ, ∃ B : ℕ → OMA.S_arxiv_2604_04505.RightModule K A,
        (∀ i, OMA.S_arxiv_2604_04505.IsBrick (B i) ∧ (B i).1 = d) ∧
        ∀ i j, i ≠ j → ¬ OMA.S_arxiv_2604_04505.Isomorphic (B i) (B j)
    · let d₀ := Nat.find hex_const
      obtain ⟨B, hBd₀, hB_noniso⟩ := Nat.find_spec hex_const
      have hmin : ∀ d' < d₀, ¬ ∃ B' : ℕ → OMA.S_arxiv_2604_04505.RightModule K A,
          (∀ i, OMA.S_arxiv_2604_04505.IsBrick (B' i) ∧ (B' i).1 = d') ∧
          ∀ i j, i ≠ j → ¬ OMA.S_arxiv_2604_04505.Isomorphic (B' i) (B' j) :=
        fun d' hd' => Nat.find_min hex_const hd'
      obtain ⟨N₀, hBN₀⟩ := exists_shift_nonSimple B (fun i => (hBd₀ i).1) hB_noniso
      have hd₀_ge2 : 2 ≤ d₀ := by
        have := (hBN₀ 0).1
        have := (hBd₀ (0 + N₀)).2
        omega
      refine h1 K A h4 hnoncomm hnlocal d₀ hd₀_ge2 hmin
        ⟨fun i => B (i + N₀), ?_, fun i j hij => hB_noniso _ _ (by omega)⟩
      intro i
      exact ⟨(hBd₀ (i + N₀)).1, (hBd₀ (i + N₀)).2, (hBN₀ i).2⟩
    · have hno_const : ∀ d : ℕ, ¬ ∃ B : ℕ → OMA.S_arxiv_2604_04505.RightModule K A,
          (∀ i, OMA.S_arxiv_2604_04505.IsBrick (B i) ∧ (B i).1 = d) ∧
          ∀ i j, i ≠ j → ¬ OMA.S_arxiv_2604_04505.Isomorphic (B i) (B j) :=
        fun d hB => hex_const ⟨d, hB⟩
      obtain ⟨M', hM'_prop, hM'_mono, hM'_noniso⟩ :=
        exists_strictMono_nonSimple_of_no_const_dim M hbrick hnoniso hno_const
      exact h2 K A h4 hnoncomm hnlocal hno_const ⟨M', hM'_prop, hM'_mono, hM'_noniso⟩

end OMA.R_arxiv_2604_04505_R1
