import OMAStatements.S_mo_476766

namespace OMA.P_mo_476766

open scoped BigOperators
open OMA.S_mo_476766

/-!
# Proof of MO 476766: Derksen-Kemper Orbit Boundary Ideal & Closedness Algorithm

We prove all four parts of `OMA.S_mo_476766.main` with zero additional imports beyond the
statement module:
1. Elimination / graph ideal characterization `comap ι₂ I_Γ = ker ψ = I(G · x)`.
2. Exact orbit boundary ideal `V(I(G · x) + ⟨G · h⟩) = ∂(G · x)` and closedness criteria.
3. Algorithmic finite generation via evaluation-duality for `K`-linearly independent coaction
   coefficient functions `c : Fin m → G → K`.
4. Worked verification on `𝔾_m ↷ 𝔸²` (closed orbit of `(1, 1)` and non-closed orbit of `(1, 0)`)
   and `SL₂ ↷ 𝔸²` (non-closed orbit of `(1, 0)`), including a self-contained univariate root bound
   over any infinite field `K`.
-/

/-! ## Section 1: Basic properties of `ptAct`, `zeroLocus`, `vanishingIdeal`, `orbit` -/

private lemma ptAct_apply {K G R : Type*} [Field K] [Group G] [CommRing R] [Algebra K R]
    (A : AlgAction K G R) (g : G) (y : R →ₐ[K] K) (f : R) :
    ptAct A g y f = y (A.act g⁻¹ f) :=
  rfl

private lemma ptAct_one {K G R : Type*} [Field K] [Group G] [CommRing R] [Algebra K R]
    (A : AlgAction K G R) (y : R →ₐ[K] K) :
    ptAct A 1 y = y := by
  ext f
  simp only [ptAct_apply, inv_one, A.act_one]

private lemma ptAct_mul {K G R : Type*} [Field K] [Group G] [CommRing R] [Algebra K R]
    (A : AlgAction K G R) (g₁ g₂ : G) (y : R →ₐ[K] K) :
    ptAct A (g₁ * g₂) y = ptAct A g₁ (ptAct A g₂ y) := by
  ext f
  simp only [ptAct_apply, mul_inv_rev, A.act_mul]

private lemma orbit_subset_zariskiClosure {K G R : Type*} [Field K] [Group G]
    [CommRing R] [Algebra K R] (A : AlgAction K G R) (x : R →ₐ[K] K) :
    orbit A x ⊆ zariskiClosure (orbit A x) := by
  intro y hy f hf
  exact hf y hy

private lemma ptAct_mem_orbit {K G R : Type*} [Field K] [Group G] [CommRing R] [Algebra K R]
    (A : AlgAction K G R) (x y : R →ₐ[K] K) (g : G) (hy : y ∈ orbit A x) :
    ptAct A g y ∈ orbit A x := by
  rcases hy with ⟨g₁, rfl⟩
  exact ⟨g * g₁, ptAct_mul A g g₁ x⟩

private lemma act_mem_vanishingIdeal_orbit {K G R : Type*} [Field K] [Group G]
    [CommRing R] [Algebra K R] (A : AlgAction K G R) (x : R →ₐ[K] K) (g : G) {f : R}
    (hf : f ∈ vanishingIdeal (orbit A x)) :
    A.act g f ∈ vanishingIdeal (orbit A x) := by
  intro y hy
  have hy' : ptAct A g⁻¹ y ∈ orbit A x := ptAct_mem_orbit A x y g⁻¹ hy
  have h0 : ptAct A g⁻¹ y f = 0 := hf (ptAct A g⁻¹ y) hy'
  simpa only [ptAct_apply, inv_inv] using h0

private lemma ptAct_mem_zariskiClosure_orbit {K G R : Type*} [Field K] [Group G]
    [CommRing R] [Algebra K R] (A : AlgAction K G R) (x y : R →ₐ[K] K) (g : G)
    (hy : y ∈ zariskiClosure (orbit A x)) :
    ptAct A g y ∈ zariskiClosure (orbit A x) := by
  intro f hf
  exact hy (A.act g⁻¹ f) (act_mem_vanishingIdeal_orbit A x g⁻¹ hf)

private lemma mem_zeroLocus_sup {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (I J : Ideal R) (y : R →ₐ[K] K) :
    y ∈ zeroLocus (I ⊔ J) ↔ y ∈ zeroLocus I ∧ y ∈ zeroLocus J := by
  constructor
  · intro hy
    exact ⟨fun f hf => hy f (Ideal.mem_sup_left hf), fun f hf => hy f (Ideal.mem_sup_right hf)⟩
  · rintro ⟨hyI, hyJ⟩ f hf
    rw [Submodule.mem_sup] at hf
    rcases hf with ⟨a, ha, b, hb, rfl⟩
    rw [map_add, hyI a ha, hyJ b hb, add_zero]

private lemma mem_zeroLocus_span {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (S : Set R) (y : R →ₐ[K] K) :
    y ∈ zeroLocus (Ideal.span S) ↔ ∀ f ∈ S, y f = 0 := by
  constructor
  · intro hy f hf
    exact hy f (Ideal.subset_span hf)
  · intro hy f hf
    have hle : Ideal.span S ≤ RingHom.ker y.toRingHom := by
      rw [Ideal.span_le]
      intro r hr
      exact hy r hr
    exact hle hf

private lemma mem_zeroLocus_orbitIdeal {K G R : Type*} [Field K] [Group G]
    [CommRing R] [Algebra K R] (A : AlgAction K G R) (h : R) (y : R →ₐ[K] K) :
    y ∈ zeroLocus (orbitIdeal A h) ↔ ∀ g : G, y (A.act g h) = 0 := by
  rw [orbitIdeal, mem_zeroLocus_span]
  constructor
  · intro hy g
    exact hy (A.act g h) ⟨g, rfl⟩
  · rintro hy r ⟨g, rfl⟩
    exact hy g

private lemma fin2_univ : (Finset.univ : Finset (Fin 2)) = {0, 1} := by
  ext i
  rcases i with ⟨_ | _ | n, hn⟩
  · have hi : (⟨0, hn⟩ : Fin 2) = 0 := rfl
    rw [hi]; simp
  · have hi : (⟨1, hn⟩ : Fin 2) = 1 := rfl
    rw [hi]; simp
  · omega

private lemma sum_univ_fin2 {M : Type*} [AddCommMonoid M] (f : Fin 2 → M) :
    (∑ i : Fin 2, f i) = f 0 + f 1 := by
  rw [fin2_univ, Finset.sum_pair (by decide)]

private lemma prod_univ_fin2 {M : Type*} [CommMonoid M] (f : Fin 2 → M) :
    (∏ i : Fin 2, f i) = f 0 * f 1 := by
  rw [fin2_univ, Finset.prod_pair (by decide)]

private lemma sum_univ_succAbove_fin {M : Type*} [AddCommMonoid M] {m : ℕ}
    (i₀ : Fin (m + 1)) (f : Fin (m + 1) → M) :
    (∑ j : Fin (m + 1), f j) = f i₀ + ∑ k : Fin m, f (i₀.succAbove k) := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)]
  congr 1
  have hImg : (Finset.univ : Finset (Fin (m + 1))).erase i₀ =
      Finset.univ.image i₀.succAbove := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
    exact ⟨fun h => Fin.exists_succAbove_eq h, fun ⟨k, hk⟩ => hk ▸ Fin.succAbove_ne i₀ k⟩
  rw [hImg, Finset.sum_image (fun a _ b _ h => Fin.succAbove_right_injective h)]

/-! ## Section 2: Part 1 — Elimination / Graph Ideal Characterization -/

private lemma part1
    (K G R H T : Type) [Field K] [Group G]
    [CommRing R] [Algebra K R] [CommRing H] [Algebra K H] [CommRing T] [Algebra K T]
    (A : AlgAction K G R) (x : R →ₐ[K] K)
    (psi : R →ₐ[K] H) (evalG : G → (H →ₐ[K] K))
    (ι₁ : H →ₐ[K] T) (ι₂ : R →ₐ[K] T) (μ : T →ₐ[K] H)
    (hμ₁ : ∀ u : H, μ (ι₁ u) = u)
    (hμ₂ : ∀ f : R, μ (ι₂ f) = psi f)
    (heval : ∀ (g : G) (f : R), evalG g (psi f) = ptAct A g x f) :
    Ideal.comap ι₂.toRingHom (graphIdeal ι₁ ι₂ psi) = RingHom.ker psi.toRingHom ∧
    ((∀ u : H, (∀ g : G, evalG g u = 0) → u = 0) →
      RingHom.ker psi.toRingHom = vanishingIdeal (orbit A x) ∧
      zeroLocus (RingHom.ker psi.toRingHom) = zariskiClosure (orbit A x)) := by
  have hGraphLeKer : graphIdeal ι₁ ι₂ psi ≤ RingHom.ker μ.toRingHom := by
    rw [graphIdeal, Ideal.span_le]
    rintro t ⟨f, rfl⟩
    change μ (ι₂ f - ι₁ (psi f)) = 0
    rw [map_sub, hμ₂ f, hμ₁ (psi f), sub_self]
  have hComap : Ideal.comap ι₂.toRingHom (graphIdeal ι₁ ι₂ psi) = RingHom.ker psi.toRingHom := by
    ext f
    simp only [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    constructor
    · intro hf
      have hμf : μ (ι₂ f) = 0 := hGraphLeKer hf
      rwa [hμ₂ f] at hμf
    · intro hf
      have hmem : ι₂ f - ι₁ (psi f) ∈ graphIdeal ι₁ ι₂ psi :=
        Ideal.subset_span ⟨f, rfl⟩
      rw [hf, map_zero, sub_zero] at hmem
      exact hmem
  refine ⟨hComap, ?_⟩
  intro hsep
  have hKer : RingHom.ker psi.toRingHom = vanishingIdeal (orbit A x) := by
    ext f
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    constructor
    · intro hf y hy
      rcases hy with ⟨g, rfl⟩
      rw [← heval g f, hf, map_zero]
    · intro hf
      apply hsep (psi f)
      intro g
      rw [heval g f]
      exact hf (ptAct A g x) ⟨g, rfl⟩
  refine ⟨hKer, ?_⟩
  rw [hKer]
  rfl

/-! ## Section 3: Part 2 — Exact Orbit Boundary Ideal & Closedness Criterion -/

private lemma part2
    (K G R : Type) [Field K] [Group G] [CommRing R] [Algebra K R]
    (A : AlgAction K G R) (x : R →ₐ[K] K) (h : R)
    (hnonvan : ∃ g₀ : G, ptAct A g₀ x h ≠ 0)
    (hopen : basicOpen h ∩ zariskiClosure (orbit A x) ⊆ orbit A x) :
    zeroLocus (boundaryIdeal A x h) = orbitBoundary A x ∧
    (orbit A x = zariskiClosure (orbit A x) ↔ zeroLocus (K := K) (boundaryIdeal A x h) = ∅) ∧
    ((1 : R) ∈ boundaryIdeal A x h → orbit A x = zariskiClosure (orbit A x)) := by
  have hLocus : zeroLocus (boundaryIdeal A x h) = orbitBoundary A x := by
    ext y
    rw [boundaryIdeal, mem_zeroLocus_sup, mem_zeroLocus_orbitIdeal]
    change (y ∈ zariskiClosure (orbit A x) ∧ ∀ g : G, y (A.act g h) = 0) ↔
      y ∈ zariskiClosure (orbit A x) ∧ y ∉ orbit A x
    constructor
    · rintro ⟨hyClos, hyOrb⟩
      refine ⟨hyClos, ?_⟩
      rintro ⟨g₁, rfl⟩
      rcases hnonvan with ⟨g₀, hg₀⟩
      have h0 : ptAct A g₁ x (A.act (g₁ * g₀⁻¹) h) = 0 := hyOrb (g₁ * g₀⁻¹)
      have hEq : ptAct A g₁ x (A.act (g₁ * g₀⁻¹) h) = ptAct A g₀ x h := by
        simp only [ptAct_apply, ← A.act_mul, inv_mul_cancel_left]
      exact hg₀ (hEq ▸ h0)
    · rintro ⟨hyClos, hyNotOrb⟩
      refine ⟨hyClos, ?_⟩
      intro g
      by_contra hne
      let z : R →ₐ[K] K := ptAct A g⁻¹ y
      have hzOpen : z ∈ basicOpen h := by
        change ptAct A g⁻¹ y h ≠ 0
        simpa only [ptAct_apply, inv_inv] using hne
      have hzClos : z ∈ zariskiClosure (orbit A x) :=
        ptAct_mem_zariskiClosure_orbit A x y g⁻¹ hyClos
      have hzOrb : z ∈ orbit A x := hopen ⟨hzOpen, hzClos⟩
      have hyOrb : ptAct A g z ∈ orbit A x := ptAct_mem_orbit A x z g hzOrb
      have hyEq : ptAct A g z = y := by
        change ptAct A g (ptAct A g⁻¹ y) = y
        rw [← ptAct_mul, mul_inv_cancel, ptAct_one]
      rw [hyEq] at hyOrb
      exact hyNotOrb hyOrb
  have hClosedIff :
      orbit A x = zariskiClosure (orbit A x) ↔ zeroLocus (K := K) (boundaryIdeal A x h) = ∅ := by
    rw [hLocus, orbitBoundary]
    constructor
    · intro hEq
      rw [← hEq, Set.sdiff_self]
    · intro hEmpty
      apply Set.Subset.antisymm (orbit_subset_zariskiClosure A x)
      intro y hy
      by_contra hyNot
      have hmem : y ∈ zariskiClosure (orbit A x) \ orbit A x := ⟨hy, hyNot⟩
      rw [hEmpty] at hmem
      exact hmem
  refine ⟨hLocus, hClosedIff, ?_⟩
  intro h1
  rw [hClosedIff]
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  have h0 : y 1 = 0 := hy 1 h1
  rw [map_one] at h0
  exact one_ne_zero h0

/-! ## Section 4: Part 3 — Evaluation-Duality & Algorithmic Finite Generation -/

/-- Weighted evaluation of a function `φ : G → K` on a finite list of `(g, weight)` pairs. -/
private def evalComb {K G : Type*} [Field K] (L : List (G × K)) (φ : G → K) : K :=
  (L.map (fun p => p.2 * φ p.1)).sum

private lemma evalComb_cons {K G : Type*} [Field K] (p : G × K) (L : List (G × K)) (φ : G → K) :
    evalComb (p :: L) φ = p.2 * φ p.1 + evalComb L φ :=
  rfl

private lemma evalComb_append {K G : Type*} [Field K] (L₁ L₂ : List (G × K)) (φ : G → K) :
    evalComb (L₁ ++ L₂) φ = evalComb L₁ φ + evalComb L₂ φ := by
  simp only [evalComb, List.map_append, List.sum_append]

private lemma evalComb_scale {K G : Type*} [Field K] (s : K) (L : List (G × K)) (φ : G → K) :
    evalComb (L.map (fun p => (p.1, s * p.2))) φ = s * evalComb L φ := by
  induction L with
  | nil => simp [evalComb]
  | cons p L ih =>
    simp only [List.map_cons, evalComb_cons, ih]
    ring

private lemma evalComb_flatMap {K G α : Type*} [Field K] (xs : List α)
    (F : α → List (G × K)) (φ : G → K) :
    evalComb (xs.flatMap F) φ = (xs.map (fun a => evalComb (F a) φ)).sum := by
  induction xs with
  | nil => simp [evalComb]
  | cons a xs ih =>
    simp only [List.flatMap_cons, evalComb_append, List.map_cons, List.sum_cons, ih]

private lemma toList_map_sum {α M : Type*} [AddCommMonoid M] (s : Finset α) (f : α → M) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

/-- Artin / evaluation-duality lemma: for any `K`-linearly independent family `c : Fin m → G → K`
and any index `i₀ : Fin m`, there exists a finite weighted evaluation list `L : List (G × K)`
dual to `c i₀`. -/
private lemma exists_dual_eval_list {K G : Type*} [Field K] :
    ∀ (m : ℕ) (c : Fin m → G → K), LinIndepFun c →
      ∀ i₀ : Fin m, ∃ L : List (G × K),
        ∀ i : Fin m, evalComb L (c i) = if i = i₀ then 1 else 0 := by
  intro m
  induction m with
  | zero =>
    intro _ _ i₀
    exact Fin.elim0 i₀
  | succ m ih =>
    intro c hc i₀
    let c' : Fin m → G → K := fun k => c (i₀.succAbove k)
    have hc' : LinIndepFun c' := by
      intro a ha
      let b : Fin (m + 1) → K := i₀.insertNth 0 a
      have hb : ∀ g : G, (∑ j : Fin (m + 1), b j * c j g) = 0 := by
        intro g
        rw [sum_univ_succAbove_fin i₀]
        simp only [b, Fin.insertNth_apply_same, zero_mul, zero_add,
          Fin.insertNth_apply_succAbove]
        exact ha g
      have hb0 := hc b hb
      intro k
      have hk := hb0 (i₀.succAbove k)
      simpa only [b, Fin.insertNth_apply_succAbove] using hk
    have hDual : ∀ k : Fin m, ∃ L : List (G × K),
        ∀ l : Fin m, evalComb L (c' l) = if l = k then 1 else 0 :=
      fun k => ih c' hc' k
    choose Lsub hLsub using hDual
    have hExistsG : ∃ g₀ : G,
        c i₀ g₀ - ∑ k : Fin m, c' k g₀ * evalComb (Lsub k) (c i₀) ≠ 0 := by
      by_contra hAll
      push Not at hAll
      let b : Fin (m + 1) → K :=
        i₀.insertNth 1 (fun k => -evalComb (Lsub k) (c i₀))
      have hb : ∀ g : G, (∑ j : Fin (m + 1), b j * c j g) = 0 := by
        intro g
        rw [sum_univ_succAbove_fin i₀]
        simp only [b, Fin.insertNth_apply_same, one_mul, Fin.insertNth_apply_succAbove,
          neg_mul, Finset.sum_neg_distrib]
        have hg := hAll g
        calc c i₀ g + -(∑ k : Fin m, evalComb (Lsub k) (c i₀) * c (i₀.succAbove k) g)
            = c i₀ g - ∑ k : Fin m, c' k g * evalComb (Lsub k) (c i₀) := by
                rw [sub_eq_add_neg]
                congr 2
                refine Finset.sum_congr rfl (fun k _ => mul_comm _ _)
          _ = 0 := hg
      have hb0 := hc b hb i₀
      simp only [b, Fin.insertNth_apply_same] at hb0
      exact one_ne_zero hb0
    rcases hExistsG with ⟨g₀, hα⟩
    set α : K := c i₀ g₀ - ∑ k : Fin m, c' k g₀ * evalComb (Lsub k) (c i₀)
    let Lraw : List (G × K) :=
      (g₀, 1) :: (Finset.univ : Finset (Fin m)).toList.flatMap (fun k =>
        (Lsub k).map (fun p => (p.1, (-c' k g₀) * p.2)))
    let L : List (G × K) := Lraw.map (fun p => (p.1, α⁻¹ * p.2))
    refine ⟨L, ?_⟩
    have hRaw : ∀ φ : G → K,
        evalComb Lraw φ = φ g₀ - ∑ k : Fin m, c' k g₀ * evalComb (Lsub k) φ := by
      intro φ
      simp only [Lraw, evalComb_cons, one_mul, evalComb_flatMap, evalComb_scale]
      rw [toList_map_sum]
      simp only [neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
    intro i
    rw [evalComb_scale, hRaw]
    by_cases hi : i = i₀
    · subst hi
      rw [if_pos rfl]
      exact inv_mul_cancel₀ hα
    · rw [if_neg hi]
      rcases Fin.exists_succAbove_eq hi with ⟨l, rfl⟩
      have hSub : ∑ k : Fin m, c' k g₀ * evalComb (Lsub k) (c (i₀.succAbove l)) = c' l g₀ := by
        have hTerm : ∀ k : Fin m,
            c' k g₀ * evalComb (Lsub k) (c (i₀.succAbove l)) =
            if k = l then c' l g₀ else 0 := by
          intro k
          change c' k g₀ * evalComb (Lsub k) (c' l) = _
          rw [hLsub k l]
          by_cases hkl : l = k
          · subst hkl; simp
          · have hlk : k ≠ l := fun h => hkl h.symm
            rw [if_neg hkl, if_neg hlk, mul_zero]
        simp only [hTerm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hSub]
      change α⁻¹ * (c' l g₀ - c' l g₀) = 0
      rw [sub_self, mul_zero]

/-- Weighted sum of group translates `∑ (g, w) ∈ L, w • (g · h)` in `R`. -/
private def actComb {K G R : Type*} [Field K] [Group G] [CommRing R] [Algebra K R]
    (A : AlgAction K G R) (h : R) (L : List (G × K)) : R :=
  (L.map (fun p => p.2 • A.act p.1 h)).sum

private lemma actComb_mem_orbitIdeal {K G R : Type*} [Field K] [Group G]
    [CommRing R] [Algebra K R] (A : AlgAction K G R) (h : R) (L : List (G × K)) :
    actComb A h L ∈ orbitIdeal A h := by
  induction L with
  | nil =>
    exact (orbitIdeal A h).zero_mem
  | cons p L ih =>
    simp only [actComb, List.map_cons, List.sum_cons]
    refine (orbitIdeal A h).add_mem ?_ ih
    rw [Algebra.smul_def]
    exact (orbitIdeal A h).mul_mem_left _ (Ideal.subset_span ⟨p.1, rfl⟩)

private lemma actComb_coaction {K G R : Type*} [Field K] [Group G]
    [CommRing R] [Algebra K R] (A : AlgAction K G R) (h : R)
    {m : ℕ} (c : Fin m → G → K) (f : Fin m → R)
    (hco : ∀ g : G, A.act g h = ∑ i : Fin m, c i g • f i)
    (L : List (G × K)) :
    actComb A h L = ∑ i : Fin m, evalComb L (c i) • f i := by
  induction L with
  | nil =>
    simp [actComb, evalComb]
  | cons p L ih =>
    change p.2 • A.act p.1 h + actComb A h L = _
    rw [ih, hco p.1, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [evalComb_cons, add_smul, smul_smul]

private lemma part3
    (K G R : Type) [Field K] [Group G] [CommRing R] [Algebra K R]
    (A : AlgAction K G R) (x : R →ₐ[K] K) (h : R)
    (m : ℕ) (c : Fin m → G → K) (f : Fin m → R)
    (hnonvan : ∃ g₀ : G, ptAct A g₀ x h ≠ 0)
    (hopen : basicOpen h ∩ zariskiClosure (orbit A x) ⊆ orbit A x)
    (hc : LinIndepFun c)
    (hco : ∀ g : G, A.act g h = ∑ i : Fin m, c i g • f i) :
    orbitIdeal A h = Ideal.span (Set.range f) ∧
    coactionBoundaryIdeal (vanishingIdeal (orbit A x)) f = boundaryIdeal A x h ∧
    zeroLocus (coactionBoundaryIdeal (vanishingIdeal (orbit A x)) f) = orbitBoundary A x := by
  have hOrbEq : orbitIdeal A h = Ideal.span (Set.range f) := by
    apply le_antisymm
    · rw [orbitIdeal, Ideal.span_le]
      rintro r ⟨g, rfl⟩
      rw [hco g]
      refine Submodule.sum_mem _ (fun i _ => ?_)
      rw [Algebra.smul_def]
      exact (Ideal.span (Set.range f)).mul_mem_left _ (Ideal.subset_span ⟨i, rfl⟩)
    · rw [Ideal.span_le]
      rintro r ⟨i₀, rfl⟩
      rcases exists_dual_eval_list m c hc i₀ with ⟨L, hL⟩
      have hMem : actComb A h L ∈ orbitIdeal A h := actComb_mem_orbitIdeal A h L
      rw [actComb_coaction A h c f hco L] at hMem
      have hSum : (∑ i : Fin m, evalComb L (c i) • f i) = f i₀ := by
        have hTerm : ∀ i : Fin m, evalComb L (c i) • f i = if i = i₀ then f i₀ else 0 := by
          intro i
          rw [hL i]
          by_cases hi : i = i₀
          · subst hi; simp
          · rw [if_neg hi, if_neg hi, zero_smul]
        simp only [hTerm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hSum] at hMem
      exact hMem
  have hBdryEq : coactionBoundaryIdeal (vanishingIdeal (orbit A x)) f = boundaryIdeal A x h := by
    rw [coactionBoundaryIdeal, boundaryIdeal, hOrbEq]
  refine ⟨hOrbEq, hBdryEq, ?_⟩
  rw [hBdryEq]
  exact (part2 K G R A x h hnonvan hopen).1

/-! ## Section 5: Self-Contained Univariate Root Bound Over Infinite Fields -/

private lemma geom_diff_identity {K : Type*} [Field K] (u r : K) :
    ∀ k : ℕ, (u - r) * (∑ j ∈ Finset.range (k + 1), u ^ j * r ^ (k - j)) =
      u ^ (k + 1) - r ^ (k + 1) := by
  intro k
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, mul_add]
    have hShift :
        ∑ j ∈ Finset.range (k + 1), u ^ j * r ^ (k + 1 - j) =
        r * ∑ j ∈ Finset.range (k + 1), u ^ j * r ^ (k - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hSub : k + 1 - j = (k - j) + 1 := by omega
      rw [hSub, pow_succ]
      ring
    rw [hShift]
    calc (u - r) * (r * ∑ j ∈ Finset.range (k + 1), u ^ j * r ^ (k - j)) +
          (u - r) * u ^ (k + 1)
        = r * ((u - r) * ∑ j ∈ Finset.range (k + 1), u ^ j * r ^ (k - j)) +
          (u - r) * u ^ (k + 1) := by ring
      _ = r * (u ^ (k + 1) - r ^ (k + 1)) + (u - r) * u ^ (k + 1) := by rw [ih]
      _ = u ^ (k + 1 + 1) - r ^ (k + 1 + 1) := by rw [pow_succ, pow_succ]; ring

private lemma poly_vanish_of_cofinite {K : Type*} [Field K] [Infinite K] :
    ∀ (n : ℕ) (a : ℕ → K) (S : Finset K),
      (∀ u : K, u ∉ S → (∑ k ∈ Finset.range n, a k * u ^ k) = 0) →
      ∀ k < n, a k = 0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro _ _ _ k hk
    omega
  | succ n ih =>
    intro a S hvan
    obtain ⟨r, hrS⟩ := Infinite.exists_notMem_finset S
    have hr0 : (∑ k ∈ Finset.range (n + 1), a k * r ^ k) = 0 := hvan r hrS
    let b : ℕ → K := fun j => ∑ k ∈ Finset.Ico j n, a (k + 1) * r ^ (k - j)
    have hbVan : ∀ u : K, u ∉ insert r S → (∑ j ∈ Finset.range n, b j * u ^ j) = 0 := by
      intro u hu
      have hur : u ≠ r := fun h => hu (Finset.mem_insert.mpr (Or.inl h))
      have huS : u ∉ S := fun h => hu (Finset.mem_insert.mpr (Or.inr h))
      have hu0 : (∑ k ∈ Finset.range (n + 1), a k * u ^ k) = 0 := hvan u huS
      have hMul : (u - r) * (∑ j ∈ Finset.range n, b j * u ^ j) = 0 := by
        have hDouble :
            ∑ j ∈ Finset.range n, b j * u ^ j =
            ∑ k ∈ Finset.range n, a (k + 1) * (∑ j ∈ Finset.range (k + 1), u ^ j * r ^ (k - j)) := by
          simp only [b, Finset.sum_mul, Finset.mul_sum]
          trans (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
            if j ≤ k then a (k + 1) * (u ^ j * r ^ (k - j)) else 0)
          · refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun k _ => by ring)
            ext k
            simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
            tauto
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun k hk => ?_)
            have hkn : k < n := Finset.mem_range.mp hk
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext j
            simp only [Finset.mem_filter, Finset.mem_range]
            omega
        rw [hDouble, Finset.mul_sum]
        have hStep :
            ∑ k ∈ Finset.range n, (u - r) * (a (k + 1) * ∑ j ∈ Finset.range (k + 1), u ^ j * r ^ (k - j)) =
            ∑ k ∈ Finset.range n, a (k + 1) * (u ^ (k + 1) - r ^ (k + 1)) := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [← mul_assoc, mul_comm (u - r) (a (k + 1)), mul_assoc, geom_diff_identity u r k]
        rw [hStep]
        have hDiff :
            ∑ k ∈ Finset.range n, a (k + 1) * (u ^ (k + 1) - r ^ (k + 1)) =
            (∑ k ∈ Finset.range (n + 1), a k * u ^ k) -
            (∑ k ∈ Finset.range (n + 1), a k * r ^ k) := by
          rw [Finset.sum_range_succ', Finset.sum_range_succ']
          simp only [pow_zero, mul_one, mul_sub, Finset.sum_sub_distrib]
          ring
        rw [hDiff, hu0, hr0, sub_self]
      have hne : u - r ≠ 0 := sub_ne_zero.mpr hur
      exact (mul_eq_zero.mp hMul).resolve_left hne
    have hb0 : ∀ j < n, b j = 0 := ih b (insert r S) hbVan
    have haSucc : ∀ j < n, a (j + 1) = 0 := by
      intro j hj
      have hbj : b j = 0 := hb0 j hj
      have hSplit : b j = a (j + 1) + r * b (j + 1) := by
        simp only [b]
        rw [Finset.sum_eq_sum_Ico_succ_bot hj, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hjk : j + 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have hSub : k - j = (k - (j + 1)) + 1 := by omega
        rw [hSub, pow_succ]
        ring
      by_cases hj1 : j + 1 < n
      · rw [hSplit, hb0 (j + 1) hj1, mul_zero, add_zero] at hbj
        exact hbj
      · have hEmpty : Finset.Ico (j + 1) n = ∅ := Finset.Ico_eq_empty (by omega)
        have hbj1 : b (j + 1) = 0 := by simp only [b, hEmpty, Finset.sum_empty]
        rw [hSplit, hbj1, mul_zero, add_zero] at hbj
        exact hbj
    intro k hk
    rcases k with _ | k
    · rw [Finset.sum_range_succ'] at hr0
      have hRest : (∑ j ∈ Finset.range n, a (j + 1) * r ^ (j + 1)) = 0 := by
        refine Finset.sum_eq_zero (fun j hj => ?_)
        rw [haSucc j (Finset.mem_range.mp hj), zero_mul]
      rw [hRest, zero_add, pow_zero, mul_one] at hr0
      exact hr0
    · exact haSucc k (Nat.lt_of_succ_lt_succ hk)

/-- Any polynomial `p ∈ K[X₀, X₁]` over an infinite field `K` that vanishes on `{(u, 0) | u ≠ 0}`
also vanishes at the origin `(0, 0)`. -/
private lemma pt2_zero_of_vanish_axis {K : Type*} [Field K] [Infinite K]
    (p : MvPolynomial (Fin 2) K)
    (hp : ∀ u : K, u ≠ 0 → pt2 u 0 p = 0) :
    pt2 0 0 p = 0 := by
  let N : ℕ := p.support.sup (fun d => d 0) + 1
  let a : ℕ → K := fun k =>
    ∑ d ∈ p.support.filter (fun d => d 1 = 0 ∧ d 0 = k), p.coeff d
  have hEval : ∀ u : K, pt2 u 0 p = ∑ k ∈ Finset.range N, a k * u ^ k := by
    intro u
    rw [pt2, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    have hProd : ∀ d : Fin 2 →₀ ℕ,
        (∏ i : Fin 2, (if i = 0 then u else (0 : K)) ^ d i) =
        if d 1 = 0 then u ^ d 0 else 0 := by
      intro d
      rw [prod_univ_fin2]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [ite_true, if_neg h10]
      by_cases h1 : d 1 = 0
      · rw [if_pos h1, h1, pow_zero, mul_one]
      · rw [if_neg h1, zero_pow h1, mul_zero]
    simp only [hProd, Algebra.algebraMap_self, RingHom.id_apply, mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    have hFiber :
        ∑ d ∈ p.support.filter (fun d => d 1 = 0), p.coeff d * u ^ d 0 =
        ∑ k ∈ Finset.range N,
          ∑ d ∈ (p.support.filter (fun d => d 1 = 0)).filter (fun d => d 0 = k),
            p.coeff d * u ^ d 0 := by
      symm
      refine Finset.sum_fiberwise_of_maps_to (fun d hd => ?_) _
      rw [Finset.mem_range]
      have hdSupp : d ∈ p.support := (Finset.mem_filter.mp hd).1
      have hle : d 0 ≤ p.support.sup (fun d => d 0) :=
        Finset.le_sup (f := fun d : Fin 2 →₀ ℕ => d 0) hdSupp
      omega
    rw [hFiber]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [a, Finset.sum_mul, Finset.filter_filter]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hk : d 0 = k := (Finset.mem_filter.mp hd).2.2
    rw [hk]
  have ha0 : ∀ k < N, a k = 0 := by
    refine poly_vanish_of_cofinite N a {0} (fun u hu => ?_)
    have hne : u ≠ 0 := fun h => hu (Finset.mem_singleton.mpr h)
    rw [← hEval u]
    exact hp u hne
  rw [hEval 0]
  refine Finset.sum_eq_zero (fun k hk => ?_)
  rw [ha0 k (Finset.mem_range.mp hk), zero_mul]

/-! ## Section 6: Part 4 — Worked Verification on `𝔾_m ↷ 𝔸²` and `SL₂ ↷ 𝔸²` -/

private lemma pt2_X0 {K : Type*} [Field K] (u v : K) :
    pt2 u v (MvPolynomial.X 0) = u := by
  simp [pt2]

private lemma pt2_X1 {K : Type*} [Field K] (u v : K) :
    pt2 u v (MvPolynomial.X 1) = v := by
  simp [pt2]

private lemma pt2_eq_of_eval {K : Type*} [Field K] (y : MvPolynomial (Fin 2) K →ₐ[K] K) :
    y = pt2 (y (MvPolynomial.X 0)) (y (MvPolynomial.X 1)) := by
  apply MvPolynomial.algHom_ext
  intro i
  rcases i with ⟨_ | _ | n, hn⟩
  · have hi : (⟨0, hn⟩ : Fin 2) = 0 := rfl
    rw [hi, pt2_X0]
  · have hi : (⟨1, hn⟩ : Fin 2) = 1 := rfl
    rw [hi, pt2_X1]
  · omega

private lemma gmAct_ptAct {K : Type*} [Field K] (t : Kˣ) (u v : K) :
    ptAct (gmAct K) t (pt2 u v) = pt2 ((t : K) * u) (((t⁻¹ : Kˣ) : K) * v) := by
  apply MvPolynomial.algHom_ext
  intro i
  rcases i with ⟨_ | _ | n, hn⟩
  · have hi : (⟨0, hn⟩ : Fin 2) = 0 := rfl
    rw [hi, ptAct_apply, pt2_X0]
    simp [gmAct, pt2]
  · have hi : (⟨1, hn⟩ : Fin 2) = 1 := rfl
    rw [hi, ptAct_apply, pt2_X1]
    simp [gmAct, pt2]
  · omega

private lemma sl2Act_ptAct {K : Type*} [Field K] (g : SL2 K) (u v : K) :
    ptAct (sl2Act K) g (pt2 u v) = pt2 (g.a * u + g.b * v) (g.c * u + g.d * v) := by
  apply MvPolynomial.algHom_ext
  intro i
  rcases i with ⟨_ | _ | n, hn⟩
  · have hi : (⟨0, hn⟩ : Fin 2) = 0 := rfl
    rw [hi, ptAct_apply, pt2_X0]
    simp [sl2Act, pt2]
    change g.a * u - (-g.b) * v = g.a * u + g.b * v
    ring
  · have hi : (⟨1, hn⟩ : Fin 2) = 1 := rfl
    rw [hi, ptAct_apply, pt2_X1]
    simp [sl2Act, pt2]
    change -(-g.c * u) + g.d * v = g.c * u + g.d * v
    ring
  · omega

private lemma part4_gm_closed (K : Type) [Field K] :
    let I_clos : Ideal (MvPolynomial (Fin 2) K) :=
      Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - 1}
    let J_alg := coactionBoundaryIdeal I_clos ![MvPolynomial.X 0]
    (1 : MvPolynomial (Fin 2) K) ∈ J_alg ∧
    zeroLocus (K := K) J_alg = ∅ ∧
    orbitBoundary (gmAct K) (pt2 1 1) = ∅ ∧
    orbit (gmAct K) (pt2 1 1) = zariskiClosure (orbit (gmAct K) (pt2 1 1)) := by
  intro I_clos J_alg
  have h1 : (1 : MvPolynomial (Fin 2) K) ∈ J_alg := by
    have hX0 : MvPolynomial.X 0 ∈ J_alg :=
      Ideal.mem_sup_right (Ideal.subset_span ⟨0, rfl⟩)
    have hRel : MvPolynomial.X 0 * MvPolynomial.X 1 - 1 ∈ J_alg :=
      Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))
    have hProd : MvPolynomial.X 0 * MvPolynomial.X 1 ∈ J_alg :=
      J_alg.mul_mem_right (MvPolynomial.X 1) hX0
    have hSub : (MvPolynomial.X 0 * MvPolynomial.X 1) -
        (MvPolynomial.X 0 * MvPolynomial.X 1 - 1) ∈ J_alg :=
      J_alg.sub_mem hProd hRel
    simpa only [sub_sub_cancel] using hSub
  have hLocusEmpty : zeroLocus (K := K) J_alg = ∅ := by
    ext y
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hy
    have h0 : y 1 = 0 := hy 1 h1
    rw [map_one] at h0
    exact one_ne_zero h0
  have hClosed : orbit (gmAct K) (pt2 1 1) = zariskiClosure (orbit (gmAct K) (pt2 1 1)) := by
    apply Set.Subset.antisymm (orbit_subset_zariskiClosure (gmAct K) (pt2 1 1))
    intro y hy
    have hRelMem : MvPolynomial.X 0 * MvPolynomial.X 1 - 1 ∈
        vanishingIdeal (orbit (gmAct K) (pt2 1 1)) := by
      rintro z ⟨t, rfl⟩
      rw [gmAct_ptAct, mul_one, mul_one, map_sub, map_mul, map_one, pt2_X0, pt2_X1,
        Units.mul_inv, sub_self]
    have hyRel : y (MvPolynomial.X 0 * MvPolynomial.X 1 - 1) = 0 := hy _ hRelMem
    rw [map_sub, map_mul, map_one, sub_eq_zero] at hyRel
    have hu0 : y (MvPolynomial.X 0) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hyRel
      exact zero_ne_one hyRel
    let t : Kˣ := Units.mk0 (y (MvPolynomial.X 0)) hu0
    refine ⟨t, ?_⟩
    rw [gmAct_ptAct, mul_one, mul_one]
    have hv : ((t⁻¹ : Kˣ) : K) = y (MvPolynomial.X 1) := by
      apply mul_left_cancel₀ hu0
      change (t : K) * ((t⁻¹ : Kˣ) : K) = y (MvPolynomial.X 0) * y (MvPolynomial.X 1)
      rw [Units.mul_inv, hyRel]
    rw [hv]
    exact (pt2_eq_of_eval y).symm
  have hBdryEmpty : orbitBoundary (gmAct K) (pt2 1 1) = ∅ := by
    rw [orbitBoundary, ← hClosed, Set.sdiff_self]
  exact ⟨h1, hLocusEmpty, hBdryEmpty, hClosed⟩

private lemma part4_gm_nonclosed (K : Type) [Field K] [Infinite K] :
    let I_clos : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {MvPolynomial.X 1}
    let J_alg := coactionBoundaryIdeal I_clos ![MvPolynomial.X 0]
    zeroLocus (K := K) J_alg = {pt2 0 0} ∧
    orbitBoundary (gmAct K) (pt2 1 0) = {pt2 0 0} ∧
    orbit (gmAct K) (pt2 1 0) ≠ zariskiClosure (orbit (gmAct K) (pt2 1 0)) := by
  intro I_clos J_alg
  have hJ : zeroLocus (K := K) J_alg = {pt2 0 0} := by
    ext y
    dsimp only [J_alg, I_clos, coactionBoundaryIdeal]
    rw [mem_zeroLocus_sup, mem_zeroLocus_span, mem_zeroLocus_span]
    simp only [Set.mem_singleton_iff, forall_eq, Set.mem_range, forall_exists_index,
      forall_apply_eq_imp_iff]
    constructor
    · rintro ⟨hy1, hy0⟩
      have h0 : y (MvPolynomial.X 0) = 0 := hy0 0
      rw [pt2_eq_of_eval y, h0, hy1]
    · rintro rfl
      refine ⟨pt2_X1 0 0, fun i => ?_⟩
      fin_cases i
      exact pt2_X0 0 0
  have hOriginClos : pt2 (K := K) 0 0 ∈ zariskiClosure (orbit (gmAct K) (pt2 1 0)) := by
    intro p hp
    apply pt2_zero_of_vanish_axis p
    intro u hu
    let t : Kˣ := Units.mk0 u hu
    have hmem : pt2 u 0 ∈ orbit (gmAct K) (pt2 1 0) := by
      refine ⟨t, ?_⟩
      rw [gmAct_ptAct, mul_one, mul_zero]
      rfl
    exact hp (pt2 u 0) hmem
  have hOriginNotOrb : pt2 (K := K) 0 0 ∉ orbit (gmAct K) (pt2 1 0) := by
    rintro ⟨t, ht⟩
    have h0 := AlgHom.congr_fun ht (MvPolynomial.X 0)
    rw [gmAct_ptAct, mul_one, pt2_X0, pt2_X0] at h0
    exact t.ne_zero h0
  have hBdry : orbitBoundary (gmAct K) (pt2 1 0) = {pt2 0 0} := by
    ext y
    simp only [orbitBoundary, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hyClos, hyNotOrb⟩
      have hX1Mem : MvPolynomial.X 1 ∈ vanishingIdeal (orbit (gmAct K) (pt2 1 0)) := by
        rintro z ⟨t, rfl⟩
        rw [gmAct_ptAct, mul_zero, pt2_X1]
      have hy1 : y (MvPolynomial.X 1) = 0 := hyClos _ hX1Mem
      have hy0 : y (MvPolynomial.X 0) = 0 := by
        by_contra hne
        let t : Kˣ := Units.mk0 (y (MvPolynomial.X 0)) hne
        apply hyNotOrb
        refine ⟨t, ?_⟩
        rw [gmAct_ptAct, mul_one, mul_zero]
        change pt2 (y (MvPolynomial.X 0)) 0 = y
        rw [← hy1]
        exact (pt2_eq_of_eval y).symm
      rw [pt2_eq_of_eval y, hy0, hy1]
    · rintro rfl
      exact ⟨hOriginClos, hOriginNotOrb⟩
  have hNe : orbit (gmAct K) (pt2 1 0) ≠ zariskiClosure (orbit (gmAct K) (pt2 1 0)) := by
    intro hEq
    exact hOriginNotOrb (hEq ▸ hOriginClos)
  exact ⟨hJ, hBdry, hNe⟩

private lemma part4_sl2_nonclosed (K : Type) [Field K] [Infinite K] :
    let x₀ := pt2 (K := K) 1 0
    let J_alg := coactionBoundaryIdeal (vanishingIdeal (orbit (sl2Act K) x₀))
      ![MvPolynomial.X 0, MvPolynomial.X 1]
    J_alg = boundaryIdeal (sl2Act K) x₀ (MvPolynomial.X 0) ∧
    zeroLocus (K := K) J_alg = {pt2 0 0} ∧
    orbitBoundary (sl2Act K) x₀ = {pt2 0 0} := by
  intro x₀ J_alg
  have hOrbChar : ∀ y : MvPolynomial (Fin 2) K →ₐ[K] K,
      y ∈ orbit (sl2Act K) x₀ ↔ y ≠ pt2 0 0 := by
    intro y
    constructor
    · rintro ⟨g, rfl⟩ h0
      have ha : g.a = 0 := by
        have h := AlgHom.congr_fun h0 (MvPolynomial.X 0)
        simpa only [x₀, sl2Act_ptAct, mul_one, mul_zero, add_zero, pt2_X0] using h
      have hc : g.c = 0 := by
        have h := AlgHom.congr_fun h0 (MvPolynomial.X 1)
        simpa only [x₀, sl2Act_ptAct, mul_one, mul_zero, add_zero, pt2_X1] using h
      have hdet := g.det_one
      rw [ha, hc, zero_mul, mul_zero, sub_self] at hdet
      exact zero_ne_one hdet
    · intro hne
      by_cases hu : y (MvPolynomial.X 0) ≠ 0
      · let g : SL2 K :=
          { a := y (MvPolynomial.X 0)
            b := 0
            c := y (MvPolynomial.X 1)
            d := (y (MvPolynomial.X 0))⁻¹
            det_one := by rw [mul_inv_cancel₀ hu, zero_mul, sub_zero] }
        refine ⟨g, ?_⟩
        rw [sl2Act_ptAct, mul_one, mul_zero, add_zero, mul_one, mul_zero, add_zero]
        exact (pt2_eq_of_eval y).symm
      · push Not at hu
        have hv : y (MvPolynomial.X 1) ≠ 0 := by
          intro hv0
          apply hne
          rw [pt2_eq_of_eval y, hu, hv0]
        let g : SL2 K :=
          { a := 0
            b := -(y (MvPolynomial.X 1))⁻¹
            c := y (MvPolynomial.X 1)
            d := 0
            det_one := by
              rw [mul_zero, zero_sub, neg_mul, neg_neg, inv_mul_cancel₀ hv] }
        refine ⟨g, ?_⟩
        rw [sl2Act_ptAct, mul_one, mul_zero, add_zero, mul_one, mul_zero, add_zero]
        change pt2 0 (y (MvPolynomial.X 1)) = y
        rw [← hu]
        exact (pt2_eq_of_eval y).symm
  have hOriginClos : pt2 (K := K) 0 0 ∈ zariskiClosure (orbit (sl2Act K) x₀) := by
    intro p hp
    apply pt2_zero_of_vanish_axis p
    intro u hu
    have hne : pt2 u 0 ≠ pt2 0 0 := by
      intro hEq
      have h := AlgHom.congr_fun hEq (MvPolynomial.X 0)
      rw [pt2_X0, pt2_X0] at h
      exact hu h
    exact hp (pt2 u 0) ((hOrbChar (pt2 u 0)).mpr hne)
  have hBdry : orbitBoundary (sl2Act K) x₀ = {pt2 0 0} := by
    ext y
    simp only [orbitBoundary, Set.mem_sdiff, Set.mem_singleton_iff, hOrbChar, not_not]
    constructor
    · exact fun ⟨_, h⟩ => h
    · rintro rfl
      exact ⟨hOriginClos, rfl⟩
  let c : Fin 2 → SL2 K → K := ![fun g => g.d, fun g => -g.b]
  have hcIndep : LinIndepFun c := by
    intro a ha
    have h1 := ha 1
    rw [sum_univ_fin2] at h1
    have ha0 : a 0 = 0 := by
      change a 0 * (1 : K) + a 1 * -(0 : K) = 0 at h1
      simpa using h1
    let g₁ : SL2 K := { a := 1, b := -1, c := 0, d := 1, det_one := by ring }
    have h2 := ha g₁
    rw [sum_univ_fin2] at h2
    have ha1 : a 1 = 0 := by
      change a 0 * (1 : K) + a 1 * -(-1 : K) = 0 at h2
      rw [ha0] at h2
      simpa using h2
    intro i
    fin_cases i
    · exact ha0
    · exact ha1
  have hCoact : ∀ g : SL2 K,
      (sl2Act K).act g (MvPolynomial.X 0) =
      ∑ i : Fin 2, c i g • (![MvPolynomial.X 0, MvPolynomial.X 1] : Fin 2 → MvPolynomial (Fin 2) K) i := by
    intro g
    rw [sum_univ_fin2]
    simp [sl2Act, c, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    ring
  have hNonvan : ∃ g₀ : SL2 K, ptAct (sl2Act K) g₀ x₀ (MvPolynomial.X 0) ≠ 0 := by
    refine ⟨1, ?_⟩
    rw [ptAct_one]
    change pt2 (K := K) 1 0 (MvPolynomial.X 0) ≠ 0
    rw [pt2_X0]
    exact one_ne_zero
  have hOpen : basicOpen (MvPolynomial.X 0) ∩ zariskiClosure (orbit (sl2Act K) x₀) ⊆
      orbit (sl2Act K) x₀ := by
    rintro y ⟨hyOpen, _⟩
    rw [hOrbChar]
    intro h0
    apply hyOpen
    rw [h0, pt2_X0]
  have hP3 := part3 K (SL2 K) (MvPolynomial (Fin 2) K) (sl2Act K) x₀ (MvPolynomial.X 0)
    2 c ![MvPolynomial.X 0, MvPolynomial.X 1] hNonvan hOpen hcIndep hCoact
  refine ⟨hP3.2.1, ?_, hBdry⟩
  rw [hP3.2.2, hBdry]

end OMA.P_mo_476766

theorem OMA.solution : type_of% @OMA.S_mo_476766.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K G R H T _ _ _ _ _ _ _ _ A x psi evalG ι₁ ι₂ μ hμ₁ hμ₂ heval
    exact OMA.P_mo_476766.part1 K G R H T A x psi evalG ι₁ ι₂ μ hμ₁ hμ₂ heval
  · intro K G R _ _ _ _ A x h hnonvan hopen
    exact OMA.P_mo_476766.part2 K G R A x h hnonvan hopen
  · intro K G R _ _ _ _ A x h m c f hnonvan hopen hc hco
    exact OMA.P_mo_476766.part3 K G R A x h m c f hnonvan hopen hc hco
  · refine ⟨?_, ?_, ?_⟩
    · intro K _
      exact OMA.P_mo_476766.part4_gm_closed K
    · intro K _ _
      exact OMA.P_mo_476766.part4_gm_nonclosed K
    · intro K _ _
      exact OMA.P_mo_476766.part4_sl2_nonclosed K
