import OMAReductions.R_mo_195557_R1
import Mathlib

/-!
# Foster upper bound per vertex on finite-by-Z Cayley graphs

This file proves `OMA.R_mo_195557_R1.H2`: for every finite-by-`ℤ` group `G` and symmetric
generating set `S`, the sum of free effective resistances over edges incident to `1` satisfies
`∑ s ∈ S, freeR S 1 s ≤ 2`.

## Proof Strategy

1. **Left-invariance**: translating a current by `g` on the left preserves `unitFlow` and `energy`,
   giving `freeR S (g * x) (g * y) = freeR S x y`. Moreover `freeR S u v ≥ 0` for every edge
   `u⁻¹ * v ∈ S`.
2. **Finite Foster bound via spectral decomposition**: for any finite vertex set `V : Finset G`,
   the induced graph Laplacian `L` on `EuclideanSpace ℝ V` is symmetric with quadratic form
   `inner ℝ φ (L ψ) = (1 / 2) * ∑_{u, v ∈ V, u⁻¹ v ∈ S} (φ u - φ v) * (ψ u - ψ v)`.
   Using `LinearMap.IsSymmetric.eigenvectorBasis`, every `0`-eigenvector is constant along every
   edge in `V`, hence orthogonal to `b_{uv} = e_u - e_v`. Defining the pseudoinverse potential
   `φ = ∑_{λ_k ≠ 0} (λ_k⁻¹ * inner (e_k) b_{uv}) • e_k` solves `L φ = b_{uv}`, producing a valid
   unit flow supported on `V × V` with energy `∑_{λ_k ≠ 0} λ_k⁻¹ * (e_k u - e_k v)^2`.
   Summing over all directed edges `(u, v)` in `V` and swapping the finite sums yields
   `∑_{u, v ∈ V, u⁻¹ v ∈ S} freeR S u v ≤ ∑_{λ_k ≠ 0} 2 ≤ 2 * V.card`.
3. **Strip exhaustion**: using a surjective homomorphism `π : G →* Multiplicative ℤ` with finite
   kernel `K` of cardinality `M ≥ 1`, every height fiber `π⁻¹(m)` has cardinality `M`. Letting
   `D := max_{s ∈ S} |toAdd (π s)|`, the strip `V_N = ⋃_{m ∈ [0, N]} fiber m` has `(N + 1) * M`
   vertices and contains every edge `(u, u * s)` with `u ∈ ⋃_{m ∈ [D, N - D]} fiber m`.
   Comparing the interior edge sum with `2 * V_N.card` gives
   `(N + 1 - 2 * D) * (∑ s ∈ S, freeR S 1 s) ≤ 2 * (N + 1)` for all `N ≥ 2 * D`, forcing
   `∑ s ∈ S, freeR S 1 s ≤ 2`.
-/

namespace OMA.Proof_mo_195557_R1_H2

open OMA.S_mo_195557 OMA.R_mo_195557_R1

private lemma freeR_nonneg_of_mem {G : Type} [Group G] (S : Finset G) (hm : marking S)
    (u v : G) (huv : u⁻¹ * v ∈ S) : 0 ≤ freeR S u v := by
  classical
  have huv_ne : u ≠ v := by
    intro h; subst h; rw [inv_mul_cancel] at huv; exact hm.1 huv
  let f₀ : Current G := Finsupp.single (u, v) (1 : ℝ) - Finsupp.single (v, u) (1 : ℝ)
  have hf₀_apply : ∀ a b : G, f₀ (a, b) = (if (a, b) = (u, v) then 1 else 0) -
      (if (a, b) = (v, u) then 1 else 0) := by
    intro a b; simp [f₀, Finsupp.single_apply, eq_comm]
  have hf₀_supp : f₀.support ⊆ {(u, v), (v, u)} := by
    intro e he
    have hne : f₀ e ≠ 0 := Finsupp.mem_support_iff.mp he
    rcases e with ⟨a, b⟩
    rw [hf₀_apply] at hne
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hnot
    push Not at hnot
    simp [hnot.1, hnot.2] at hne
  have hpair_ne : (u, v) ≠ (v, u) := fun h => huv_ne (Prod.mk.inj h).1
  have hne : (energies S u v fun _ => True).Nonempty := by
    refine ⟨energy f₀, f₀, ⟨?_, ?_, ?_⟩, trivial, rfl⟩
    · intro a b
      rw [hf₀_apply, hf₀_apply]
      have h1 : ((a, b) = (u, v)) ↔ ((b, a) = (v, u)) := by simp [Prod.ext_iff, and_comm]
      have h2 : ((a, b) = (v, u)) ↔ ((b, a) = (u, v)) := by simp [Prod.ext_iff, and_comm]
      simp only [h1, h2]; ring
    · intro e he
      rcases Finset.mem_insert.mp (hf₀_supp he) with rfl | he'
      · exact huv
      · rw [Finset.mem_singleton.mp he']
        have hinv : (u⁻¹ * v)⁻¹ ∈ S := hm.2.1 _ huv
        simpa [mul_inv_rev] using hinv
    · intro w
      unfold net
      rw [Finsupp.sum_of_support_subset f₀ hf₀_supp _ (fun _ _ => by simp)]
      rw [Finset.sum_pair hpair_ne, hf₀_apply, hf₀_apply]
      simp only [↓reduceIte, hpair_ne, hpair_ne.symm, sub_zero, zero_sub]
      by_cases hwu : w = u
      · subst hwu; simp [huv_ne, huv_ne.symm]
      · by_cases hwv : w = v
        · subst hwv; simp [huv_ne, huv_ne.symm]
        · simp [hwu, hwv, Ne.symm hwu, Ne.symm hwv]
  refine le_csInf hne ?_
  rintro _ ⟨f, -, -, rfl⟩
  unfold energy Finsupp.sum
  positivity

private lemma freeR_mul_left {G : Type} [Group G] (S : Finset G) (g x y : G) :
    freeR S (g * x) (g * y) = freeR S x y := by
  classical
  let eL : (G × G) ≃ (G × G) :=
    { toFun := fun p => (g * p.1, g * p.2)
      invFun := fun p => (g⁻¹ * p.1, g⁻¹ * p.2)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ⟨a, b⟩ => by simp }
  have hshift : ∀ (h : G) (a b : G) (f : Current G),
      unitFlow S a b f →
        ∃ f' : Current G, unitFlow S (h * a) (h * b) f' ∧ energy f' = energy f := by
    intro h a b f ⟨hf_anti, hf_supp, hf_net⟩
    let eH : (G × G) ≃ (G × G) :=
      { toFun := fun p => (h * p.1, h * p.2)
        invFun := fun p => (h⁻¹ * p.1, h⁻¹ * p.2)
        left_inv := fun ⟨u, v⟩ => by simp
        right_inv := fun ⟨u, v⟩ => by simp }
    let f' : Current G := f.equivMapDomain eH
    have hf'_apply : ∀ u v : G, f' (u, v) = f (h⁻¹ * u, h⁻¹ * v) := fun u v =>
      Finsupp.equivMapDomain_apply eH f (u, v)
    refine ⟨f', ⟨?_, ?_, ?_⟩, ?_⟩
    · intro u v
      rw [hf'_apply, hf'_apply, hf_anti]
    · intro p hp
      have hne : f' p ≠ 0 := Finsupp.mem_support_iff.mp hp
      rcases p with ⟨u, v⟩
      rw [hf'_apply] at hne
      have hmem : (h⁻¹ * u, h⁻¹ * v) ∈ f.support := Finsupp.mem_support_iff.mpr hne
      have hs := hf_supp _ hmem
      simpa [mul_inv_rev, mul_assoc] using hs
    · intro w
      have hnet1 : net f' w = net f (h⁻¹ * w) := by
        unfold net
        rw [Finsupp.sum_equivMapDomain]
        refine Finsupp.sum_congr fun p _ => ?_
        have heq : (h * p.1 = w) ↔ (p.1 = h⁻¹ * w) := by
          constructor
          · intro hp; rw [← hp, inv_mul_cancel_left]
          · intro hp; rw [hp, mul_inv_cancel_left]
        by_cases hcond : p.1 = h⁻¹ * w
        · simp [eH, hcond]
        · simp [eH, hcond, mt heq.mp hcond]
      rw [hnet1, hf_net (h⁻¹ * w)]
      have h1 : (h⁻¹ * w = a) ↔ (w = h * a) := by
        constructor
        · intro hw; rw [← hw, mul_inv_cancel_left]
        · intro hw; rw [hw, inv_mul_cancel_left]
      have h2 : (h⁻¹ * w = b) ↔ (w = h * b) := by
        constructor
        · intro hw; rw [← hw, mul_inv_cancel_left]
        · intro hw; rw [hw, inv_mul_cancel_left]
      simp only [h1, h2]
    · unfold energy
      congr 1
      rw [Finsupp.sum_equivMapDomain]
  have hsets : energies S (g * x) (g * y) (fun _ => True) = energies S x y (fun _ => True) := by
    ext t
    constructor
    · rintro ⟨f, hf, -, rfl⟩
      obtain ⟨f', hf', he⟩ := hshift g⁻¹ (g * x) (g * y) f hf
      rw [inv_mul_cancel_left, inv_mul_cancel_left] at hf'
      exact ⟨f', hf', trivial, he⟩
    · rintro ⟨f, hf, -, rfl⟩
      obtain ⟨f', hf', he⟩ := hshift g x y f hf
      exact ⟨f', hf', trivial, he⟩
  unfold freeR
  rw [hsets]

open Classical in
private lemma foster_finite_bound {G : Type} [Group G] (S : Finset G) (hm : marking S)
    (V : Finset G) :
    (∑ u ∈ V, ∑ v ∈ V, if u⁻¹ * v ∈ S then freeR S u v else 0) ≤ 2 * (V.card : ℝ) := by
  let E := EuclideanSpace ℝ V
  let adj : V → V → Prop := fun u v => u.1⁻¹ * v.1 ∈ S
  have hadj_symm : ∀ u v : V, adj u v ↔ adj v u := by
    intro u v
    constructor
    · intro h
      have hinv := hm.2.1 _ h
      simpa [adj, mul_inv_rev] using hinv
    · intro h
      have hinv := hm.2.1 _ h
      simpa [adj, mul_inv_rev] using hinv
  let L : E →ₗ[ℝ] E :=
    { toFun := fun φ => (WithLp.equiv 2 (V → ℝ)).symm fun u =>
        ∑ v : V, if adj u v then φ u - φ v else 0
      map_add' := fun φ ψ => by
        ext u
        change (∑ v : V, if adj u v then (φ u + ψ u) - (φ v + ψ v) else 0) =
          (∑ v : V, if adj u v then φ u - φ v else 0) + (∑ v : V, if adj u v then ψ u - ψ v else 0)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs <;> ring
      map_smul' := fun r φ => by
        ext u
        change (∑ v : V, if adj u v then r * φ u - r * φ v else 0) =
          r * (∑ v : V, if adj u v then φ u - φ v else 0)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs <;> ring }
  have hL_apply : ∀ (φ : E) (u : V), (L φ) u = ∑ v : V, if adj u v then φ u - φ v else 0 :=
    fun _ _ => rfl
  have hquad : ∀ φ ψ : E,
      inner ℝ φ (L ψ) = (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
        if adj u v then (φ u - φ v) * (ψ u - ψ v) else 0 := by
    intro φ ψ
    have hinner : inner ℝ φ (L ψ) = ∑ u : V, (L ψ u) * (φ u) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct]
    have hsum1 : ∑ u : V, (L ψ u) * (φ u) =
        ∑ u : V, ∑ v : V, if adj u v then φ u * (ψ u - ψ v) else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hL_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> ring
    have hsum2 : ∑ u : V, ∑ v : V, (if adj u v then φ u * (ψ u - ψ v) else 0) =
        ∑ u : V, ∑ v : V, if adj u v then (-φ v) * (ψ u - ψ v) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases h : adj u v
      · rw [if_pos ((hadj_symm u v).mp h), if_pos h]; ring
      · rw [if_neg (mt (hadj_symm v u).mp h), if_neg h]
    have hadd : (∑ u : V, ∑ v : V, if adj u v then (φ u - φ v) * (ψ u - ψ v) else 0) =
        2 * inner ℝ φ (L ψ) := by
      rw [hinner, hsum1, two_mul]
      nth_rw 2 [hsum2]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> ring
    linarith
  have hL_symm : L.IsSymmetric := by
    intro φ ψ
    rw [real_inner_comm, hquad ψ φ, hquad φ ψ]
    congr 1
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  have hker_edge : ∀ φ : E, L φ = 0 → ∀ u v : V, adj u v → φ u = φ v := by
    intro φ hφ0 u v huv
    have hq : ∑ a : V, ∑ b : V, (if adj a b then (φ a - φ b) ^ 2 else 0) = 0 := by
      have h1 := hquad φ φ
      rw [hφ0, inner_zero_right] at h1
      have h2 : ∑ a : V, ∑ b : V, (if adj a b then (φ a - φ b) * (φ a - φ b) else 0) = 0 := by
        linarith
      simpa [sq] using h2
    have hnn_outer : ∀ a ∈ (Finset.univ : Finset V),
        0 ≤ ∑ b : V, if adj a b then (φ a - φ b) ^ 2 else 0 := fun a _ =>
      Finset.sum_nonneg fun b _ => by split_ifs <;> positivity
    have ha0 := (Finset.sum_eq_zero_iff_of_nonneg hnn_outer).mp hq u (Finset.mem_univ u)
    have hnn_inner : ∀ b ∈ (Finset.univ : Finset V),
        0 ≤ if adj u b then (φ u - φ b) ^ 2 else 0 := fun b _ => by split_ifs <;> positivity
    have hab0 := (Finset.sum_eq_zero_iff_of_nonneg hnn_inner).mp ha0 v (Finset.mem_univ v)
    rw [if_pos huv] at hab0
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hab0)
  have hdim : Module.finrank ℝ E = Fintype.card V := finrank_euclideanSpace
  let e : OrthonormalBasis (Fin (Fintype.card V)) ℝ E := hL_symm.eigenvectorBasis hdim
  let lam : Fin (Fintype.card V) → ℝ := hL_symm.eigenvalues hdim
  have he_eig : ∀ k, L (e k) = lam k • e k := hL_symm.apply_eigenvectorBasis hdim
  have he_norm : ∀ k, inner ℝ (e k) (e k) = 1 := fun k => by
    rw [real_inner_self_eq_norm_sq, e.orthonormal.1 k, one_pow]
  have hfreeR_le : ∀ u v : V, adj u v →
      freeR S u.1 v.1 ≤ ∑ k : Fin (Fintype.card V),
        if lam k = 0 then 0 else (lam k)⁻¹ * (e k u - e k v) ^ 2 := by
    intro u v huv
    let b : E := EuclideanSpace.single u (1 : ℝ) - EuclideanSpace.single v (1 : ℝ)
    have hb_inner : ∀ x : E, inner ℝ x b = x u - x v := by
      intro x
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [b, dotProduct, sub_mul, Finset.sum_sub_distrib]
    let φ : E := ∑ k : Fin (Fintype.card V),
      (if lam k = 0 then 0 else (lam k)⁻¹ * inner ℝ (e k) b) • e k
    have hLφ : L φ = b := by
      have h1 : L φ = ∑ k : Fin (Fintype.card V), (inner ℝ (e k) b) • e k := by
        simp only [φ, map_sum, map_smul, he_eig, smul_smul]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : lam k = 0
        · have hLe0 : L (e k) = 0 := by rw [he_eig k, hk, zero_smul]
          have hconst := hker_edge (e k) hLe0 u v huv
          have hzero : inner ℝ (e k) b = 0 := by rw [hb_inner, hconst, sub_self]
          simp [hk, hzero]
        · rw [if_neg hk]
          congr 1
          field_simp [hk]
      rw [h1]
      exact e.sum_repr' b
    -- Build finite current f on V × V from potential φ
    let valFn : G × G → ℝ := fun p =>
      if h1 : p.1 ∈ V then
        if h2 : p.2 ∈ V then
          if adj ⟨p.1, h1⟩ ⟨p.2, h2⟩ then φ ⟨p.1, h1⟩ - φ ⟨p.2, h2⟩ else 0
        else 0
      else 0
    let f : Current G := Finsupp.onFinset (V ×ˢ V) valFn (by
      intro p hp
      refine Finset.mem_product.mpr ?_
      by_contra hnot
      apply hp
      dsimp only [valFn]
      by_cases h1 : p.1 ∈ V
      · have h2 : p.2 ∉ V := fun h2 => hnot ⟨h1, h2⟩
        simp [h1, h2]
      · simp [h1])
    have hf_apply : ∀ a b' : G, f (a, b') = valFn (a, b') := fun _ _ => rfl
    have hf_supp_sub : f.support ⊆ V ×ˢ V := Finsupp.support_onFinset_subset
    have hf_unit : unitFlow S u.1 v.1 f := by
      refine ⟨?_, ?_, ?_⟩
      · intro a b'
        rw [hf_apply, hf_apply]
        dsimp only [valFn]
        by_cases ha : a ∈ V
        · by_cases hb' : b' ∈ V
          · simp only [dif_pos ha, dif_pos hb', hadj_symm ⟨b', hb'⟩ ⟨a, ha⟩]
            split_ifs <;> ring
          · simp [ha, hb']
        · simp [ha]
      · intro p hp
        have hne : f p ≠ 0 := Finsupp.mem_support_iff.mp hp
        rcases p with ⟨a, b'⟩
        rw [hf_apply] at hne
        dsimp only [valFn] at hne
        by_cases ha : a ∈ V
        · by_cases hb' : b' ∈ V
          · simp only [dif_pos ha, dif_pos hb'] at hne
            by_cases hstep : adj ⟨a, ha⟩ ⟨b', hb'⟩
            · exact hstep
            · simp [hstep] at hne
          · simp [ha, hb'] at hne
        · simp [ha] at hne
      · intro w
        unfold net
        rw [Finsupp.sum_of_support_subset f hf_supp_sub _ (fun _ _ => by simp)]
        rw [Finset.sum_product]
        have houter : ∀ a ∈ V, (∑ b' ∈ V, if a = w then f (a, b') else 0) =
            if a = w then ∑ b' ∈ V, f (a, b') else 0 := by
          intro a _; split_ifs <;> simp
        rw [Finset.sum_congr rfl houter, Finset.sum_ite_eq']
        by_cases hw : w ∈ V
        · rw [if_pos hw]
          have hsum_L : ∑ b' ∈ V, f (w, b') = (L φ) ⟨w, hw⟩ := by
            rw [hL_apply, ← Finset.sum_attach V (fun b' => f (w, b'))]
            refine Finset.sum_congr rfl fun b' _ => ?_
            rw [hf_apply]
            simp [valFn, hw, b'.2]
          rw [hsum_L, hLφ]
          have hb_val : b ⟨w, hw⟩ = (if w = u.1 then (1 : ℝ) else 0) - (if w = v.1 then 1 else 0) := by
            simp only [b, PiLp.sub_apply, EuclideanSpace.single, PiLp.single_apply, Subtype.ext_iff, eq_comm]
          exact hb_val
        · rw [if_neg hw]
          have hne_u : w ≠ u.1 := fun h => hw (h ▸ u.2)
          have hne_v : w ≠ v.1 := fun h => hw (h ▸ v.2)
          simp [hne_u, hne_v]
    have hf_energy : energy f = ∑ k : Fin (Fintype.card V),
        if lam k = 0 then 0 else (lam k)⁻¹ * (e k u - e k v) ^ 2 := by
      have hE1 : energy f = inner ℝ φ (L φ) := by
        unfold energy
        rw [Finsupp.sum_of_support_subset f hf_supp_sub _ (fun _ _ => by simp)]
        rw [Finset.sum_product, hquad φ φ]
        have hsq : ∑ a ∈ V, ∑ b' ∈ V, (f (a, b')) ^ 2 =
            ∑ a : V, ∑ b' : V, if adj a b' then (φ a - φ b') * (φ a - φ b') else 0 := by
          rw [← Finset.sum_attach V]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_attach V]
          refine Finset.sum_congr rfl fun b' _ => ?_
          rw [hf_apply]
          simp only [valFn, dif_pos a.2, dif_pos b'.2]
          split_ifs <;> ring
        rw [hsq]
        ring
      rw [hE1, hLφ]
      dsimp only [φ]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [real_inner_smul_left, hb_inner (e k)]
      split_ifs <;> ring
    exact (csInf_le (bounded S u.1 v.1 _) ⟨f, hf_unit, trivial, hf_energy⟩)
  -- Sum the Foster bound over all directed edges in V
  calc (∑ u ∈ V, ∑ v ∈ V, if u⁻¹ * v ∈ S then freeR S u v else 0)
      = ∑ u : V, ∑ v : V, if adj u v then freeR S u.1 v.1 else 0 := by
        rw [← Finset.sum_attach V]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_attach V]
        rfl
    _ ≤ ∑ u : V, ∑ v : V, if adj u v then
          (∑ k : Fin (Fintype.card V), if lam k = 0 then 0 else (lam k)⁻¹ * (e k u - e k v) ^ 2)
        else 0 := by
        refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
        split_ifs with h
        · exact hfreeR_le u v h
        · exact le_rfl
    _ = ∑ k : Fin (Fintype.card V),
          if lam k = 0 then 0 else
            (lam k)⁻¹ * (∑ u : V, ∑ v : V, if adj u v then (e k u - e k v) ^ 2 else 0) := by
        have hmove : ∀ u v : V,
            (if adj u v then
              (∑ k : Fin (Fintype.card V), if lam k = 0 then 0 else (lam k)⁻¹ * (e k u - e k v) ^ 2)
            else 0) =
            ∑ k : Fin (Fintype.card V),
              if lam k = 0 then 0 else if adj u v then (lam k)⁻¹ * (e k u - e k v) ^ 2 else 0 := by
          intro u v
          split_ifs with h
          · rfl
          · simp
        simp_rw [hmove]
        rw [Finset.sum_comm]
        trans (∑ u : V, ∑ k : Fin (Fintype.card V), ∑ v : V,
            if lam k = 0 then 0 else if adj u v then (lam k)⁻¹ * (e k u - e k v) ^ 2 else 0)
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : lam k = 0
          · simp [hk]
          · simp only [hk, ↓reduceIte, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            split_ifs <;> ring
    _ = ∑ k : Fin (Fintype.card V), if lam k = 0 then 0 else (2 : ℝ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : lam k = 0
        · simp [hk]
        · simp only [hk, ↓reduceIte]
          have hq := hquad (e k) (e k)
          rw [he_eig k, real_inner_smul_right, he_norm k, mul_one] at hq
          have hsum_eq : (∑ u : V, ∑ v : V, if adj u v then (e k u - e k v) ^ 2 else 0) =
              2 * lam k := by
            have h1 : (∑ u : V, ∑ v : V, if adj u v then (e k u - e k v) * (e k u - e k v) else 0) =
                2 * lam k := by linarith
            simpa [sq] using h1
          rw [hsum_eq]
          field_simp [hk]
    _ ≤ ∑ _k : Fin (Fintype.card V), (2 : ℝ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        split_ifs <;> norm_num
    _ = 2 * (V.card : ℝ) := by
        simp [Fintype.card_coe, mul_comm]

private lemma main_H2 : OMA.R_mo_195557_R1.H2 := by
  classical
  intro G _ S hm hZ
  rcases hZ with ⟨π, hπ_surj, hker_fin⟩
  let h : G → ℤ := fun g => Multiplicative.toAdd (π g)
  have hh_mul : ∀ a b : G, h (a * b) = h a + h b := fun a b => by
    simp only [h, map_mul, toAdd_mul]
  obtain ⟨t, ht⟩ := hπ_surj (Multiplicative.ofAdd (1 : ℤ))
  have hht : h t = 1 := by simp [h, ht]
  have hht_zpow : ∀ m : ℤ, h (t ^ m) = m := fun m => by
    simp [h, map_zpow, ht, toAdd_ofAdd]
  let K : Finset G := hker_fin.toFinset
  have hK_mem : ∀ g : G, g ∈ K ↔ h g = 0 := by
    intro g
    simp only [K, Set.Finite.mem_toFinset, SetLike.mem_coe, MonoidHom.mem_ker, h]
    constructor
    · intro hg; rw [hg, toAdd_one]
    · intro hg
      have := congrArg Multiplicative.ofAdd hg
      simpa using this
  have hK_pos : 0 < K.card := Finset.card_pos.mpr ⟨1, (hK_mem 1).mpr (by simp [h])⟩
  let fiber : ℤ → Finset G := fun m => K.image (· * t ^ m)
  have hfiber_mem : ∀ (m : ℤ) (g : G), g ∈ fiber m ↔ h g = m := by
    intro m g
    simp only [fiber, Finset.mem_image]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rw [hh_mul, (hK_mem k).mp hk, hht_zpow, zero_add]
    · intro hg
      refine ⟨g * (t ^ m)⁻¹, (hK_mem _).mpr ?_, inv_mul_cancel_right g (t ^ m)⟩
      rw [hh_mul, show h (t ^ m)⁻¹ = -m by
        have h1 := hh_mul (t ^ m) (t ^ m)⁻¹
        rw [mul_inv_cancel, show h 1 = 0 by simp [h], hht_zpow] at h1
        linarith, hg, add_neg_cancel]
  have hfiber_card : ∀ m : ℤ, (fiber m).card = K.card := fun m =>
    Finset.card_image_of_injective K (mul_left_injective (t ^ m))
  let D : ℕ := S.sup fun s => (h s).natAbs
  have hD_bound : ∀ s ∈ S, |(h s)| ≤ (D : ℤ) := by
    intro s hs
    have hle : (h s).natAbs ≤ D := Finset.le_sup (f := fun s => (h s).natAbs) hs
    have habs : |(h s)| = ((h s).natAbs : ℤ) := Int.abs_eq_natAbs (h s)
    rw [habs]
    exact Int.ofNat_le.mpr hle
  let Rsum : ℝ := ∑ s ∈ S, freeR S 1 s
  have hstrip_ineq : ∀ N : ℕ, 2 * D ≤ N →
      ((N + 1 - 2 * D : ℕ) : ℝ) * Rsum ≤ 2 * ((N + 1 : ℕ) : ℝ) := by
    intro N hN
    let V : Finset G := (Finset.Icc (0 : ℤ) (N : ℤ)).biUnion fiber
    let I : Finset G := (Finset.Icc (D : ℤ) ((N : ℤ) - (D : ℤ))).biUnion fiber
    have hdisj : ∀ A : Finset ℤ, (A : Set ℤ).PairwiseDisjoint fiber := by
      intro A m₁ _ m₂ _ hne
      refine Finset.disjoint_left.mpr fun g hg₁ hg₂ => hne ?_
      exact ((hfiber_mem m₁ g).mp hg₁).symm.trans ((hfiber_mem m₂ g).mp hg₂)
    have hV_card : V.card = (N + 1) * K.card := by
      rw [Finset.card_biUnion (hdisj _)]
      simp only [hfiber_card, Finset.sum_const, Int.card_Icc, sub_zero, smul_eq_mul]
      congr 1
    have hI_card : I.card = (N + 1 - 2 * D) * K.card := by
      rw [Finset.card_biUnion (hdisj _)]
      simp only [hfiber_card, Finset.sum_const, Int.card_Icc, smul_eq_mul]
      congr 1
      omega
    have hI_sub_V : I ⊆ V := by
      intro g hg
      rcases Finset.mem_biUnion.mp hg with ⟨m, hm, hgf⟩
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
      exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hgf⟩
    have hI_step : ∀ u ∈ I, ∀ s ∈ S, u * s ∈ V := by
      intro u hu s hs
      rcases Finset.mem_biUnion.mp hu with ⟨m, hm, huf⟩
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
      have hhu : h u = m := (hfiber_mem m u).mp huf
      have hhs := abs_le.mp (hD_bound s hs)
      refine Finset.mem_biUnion.mpr ⟨m + h s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      exact (hfiber_mem (m + h s) (u * s)).mpr (by rw [hh_mul, hhu])
    have hinner_le : ∀ u ∈ I, Rsum ≤ ∑ v ∈ V, if u⁻¹ * v ∈ S then freeR S u v else 0 := by
      intro u hu
      have hR_eq : Rsum = ∑ s ∈ S, freeR S u (u * s) :=
        Finset.sum_congr rfl fun s _ => by rw [← freeR_mul_left S u 1 s, mul_one]
      rw [hR_eq]
      let T : Finset G := S.image (u * ·)
      have hT_sub : T ⊆ V := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨s, hs, rfl⟩
        exact hI_step u hu s hs
      have hT_sum : ∑ s ∈ S, freeR S u (u * s) = ∑ v ∈ T, if u⁻¹ * v ∈ S then freeR S u v else 0 := by
        rw [Finset.sum_image (fun s₁ _ s₂ _ h => mul_left_cancel h)]
        refine Finset.sum_congr rfl fun s hs => ?_
        simp [hs]
      rw [hT_sum]
      refine Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun v _ _ => ?_
      split_ifs with hstep
      · exact freeR_nonneg_of_mem S hm u v hstep
      · exact le_rfl
    have hsum_I_le : (I.card : ℝ) * Rsum ≤ 2 * (V.card : ℝ) := by
      calc (I.card : ℝ) * Rsum
          = ∑ _u ∈ I, Rsum := by simp
        _ ≤ ∑ u ∈ I, ∑ v ∈ V, if u⁻¹ * v ∈ S then freeR S u v else 0 :=
            Finset.sum_le_sum hinner_le
        _ ≤ ∑ u ∈ V, ∑ v ∈ V, if u⁻¹ * v ∈ S then freeR S u v else 0 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hI_sub_V fun u _ _ =>
              Finset.sum_nonneg fun v _ => ?_
            split_ifs with hstep
            · exact freeR_nonneg_of_mem S hm u v hstep
            · exact le_rfl
        _ ≤ 2 * (V.card : ℝ) := foster_finite_bound S hm V
    rw [hI_card, hV_card, Nat.cast_mul, Nat.cast_mul] at hsum_I_le
    have hK_rpos : (0 : ℝ) < (K.card : ℝ) := Nat.cast_pos.mpr hK_pos
    nlinarith
  by_contra hgt
  push Not at hgt
  let δ : ℝ := Rsum - 2
  have hδ_pos : 0 < δ := sub_pos.mpr hgt
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 * (D : ℝ) * Rsum) / δ)
  let N : ℕ := max (2 * D) N₀
  have h1 := hstrip_ineq N (le_max_left _ _)
  have hN_ge : (2 * (D : ℝ) * Rsum) / δ < (N : ℝ) :=
    lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_max_right _ _))
  have h2 : 2 * (D : ℝ) * Rsum < (N : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN_ge
  have hsub_cast : ((N + 1 - 2 * D : ℕ) : ℝ) = (N : ℝ) + 1 - 2 * (D : ℝ) := by
    have hle : 2 * D ≤ N + 1 := by omega
    rw [Nat.cast_sub hle]
    push_cast
    ring
  rw [hsub_cast] at h1
  push_cast at h1
  have hR_eq : Rsum = 2 + δ := by simp [δ]
  nlinarith

end OMA.Proof_mo_195557_R1_H2

theorem OMA.solution : OMA.R_mo_195557_R1.H2 :=
  OMA.Proof_mo_195557_R1_H2.main_H2
