import OMAStatements.S_mo_257327

/-!
# Proof of MathOverflow 257327

Source: https://mathoverflow.net/questions/257327
Credit: @Andyi955

We prove that if `G` is an abelian Hausdorff topological group with a closed subgroup `N ≃ₜ+ ℝ`
such that `G ⧸ N ≃ₜ+ (ℕ → ℝ)`, then `G ≃ₜ+ (ℕ → ℝ)`.

## Proof outline

Let `q : G →+ (ℕ → ℝ)` be the continuous, open, surjective quotient homomorphism with kernel `N`,
and let `ι : ℝ →+ G` be the continuous embedding identifying `ℝ` with `N`.

1. **Tail section (`exists_tail_section`)**: Choose a symmetric open neighborhood `V` of `0` in
   `G` whose triple sum `V + V + V` meets `N` inside `ι '' (-1, 1)`. Since `q '' V` is open in
   `ℕ → ℝ`, it contains the tail subgroup `{y | ∀ k < n, y k = 0}` for some `n : ℕ`. Picking
   lifts `u y ∈ V` of `shift n y` yields a bounded `2`-cocycle `δ x y ∈ (-1, 1)` on `ℕ → ℝ`.
   Hyers' doubling average `d k x = (u (2^k • x) - 2^k • u x) / 2^k` converges in `ℝ` to a
   bounded map `b` with `|b x| ≤ 1`, making `s_tail x = u x + ι (b x)` an additive section of
   `shift n`. Continuity of `s_tail` at `0` follows by scaling a small lift `w` by `K : ℕ` so
   `K • w ∈ V`, giving `|K * r| ≤ 2` and hence `|r| ≤ 2 / K`.

2. **Coordinate sections (`exists_coord_section`)**: Since both `N ≃+ ℝ` and `G ⧸ N ≃+ (ℕ → ℝ)`
   are uniquely divisible, so is `G`. Lifting `Pi.single i 1` yields a `ℚ`-linear section
   `s₀ : ℚ →+ G` of `Pi.single i`. For any neighborhood `W` of `0`, choosing local lifts on
   `[-ε, ε]` gives a defect `ρ` satisfying `|ρ y| ≤ (1/2) |ρ (T y)| + B` under the doubling map
   `T` on `[0, ε]`. Because `T` preserves denominators `d`, taking the maximum over `{0/d, ..., d/d}`
   yields a uniform bound `|ρ y| ≤ 2B`, after which repeated halving shrinks `|ρ x|` arbitrarily
   close to `0`, proving continuity of `s₀`. Using completeness of `N ≃ₜ+ ℝ` on the filter
   `ι⁻¹(ℱ + 𝓝 0)`, every rational neighborhood filter `comap Rat.cast (𝓝 t)` converges under `s₀`
   in `G`, so `s₀` extends by density to a continuous homomorphism `s_i : ℝ →+ G` lifting
   `Pi.single i`.

3. **Splitting**: Summing `s_0, ..., s_{n-1}` with `s_tail` yields a continuous global section
   `s : (ℕ → ℝ) →+ G` of `q`, hence `G ≃ₜ+ (ℝ × (ℕ → ℝ)) ≃ₜ+ (ℕ → ℝ)`.
-/

namespace MO257327

open Filter Topology Pointwise

section NeighborhoodHelpers

variable {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]

private lemma exists_symm_open_triple {O : Set G} (hO : O ∈ 𝓝 (0 : G)) :
    ∃ V : Set G, IsOpen V ∧ (0 : G) ∈ V ∧ (∀ x ∈ V, -x ∈ V) ∧
      ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, a + b + c ∈ O := by
  have hcont : Continuous (fun p : G × G × G => p.1 + p.2.1 + p.2.2) := by
    fun_prop
  have hpre : (fun p : G × G × G => p.1 + p.2.1 + p.2.2) ⁻¹' O ∈ 𝓝 ((0 : G), ((0 : G), (0 : G))) := by
    apply hcont.continuousAt.preimage_mem_nhds
    simpa using hO
  rw [nhds_prod_eq, nhds_prod_eq] at hpre
  rcases Filter.mem_prod_iff.mp hpre with ⟨U₁, hU₁, U₂₃, hU₂₃, hsub1⟩
  rcases Filter.mem_prod_iff.mp hU₂₃ with ⟨U₂, hU₂, U₃, hU₃, hsub2⟩
  let W : Set G := interior (U₁ ∩ U₂ ∩ U₃)
  have hW_mem : W ∈ 𝓝 (0 : G) :=
    interior_mem_nhds.mpr (Filter.inter_mem (Filter.inter_mem hU₁ hU₂) hU₃)
  refine ⟨W ∩ (-W), isOpen_interior.inter (isOpen_interior.preimage continuous_neg), ?_, ?_, ?_⟩
  · exact ⟨mem_of_mem_nhds hW_mem, by simpa using mem_of_mem_nhds hW_mem⟩
  · intro x hx
    exact ⟨hx.2, by simpa using hx.1⟩
  · intro a ha b hb c hc
    have ha' : a ∈ U₁ := (interior_subset ha.1).1.1
    have hb' : b ∈ U₂ := (interior_subset hb.1).1.2
    have hc' : c ∈ U₃ := (interior_subset hc.1).2
    exact hsub1 (Set.mk_mem_prod ha' (hsub2 (Set.mk_mem_prod hb' hc')))

private lemma exists_symm_open_add {W V₀ : Set G} (hW : W ∈ 𝓝 (0 : G)) (hV₀ : V₀ ∈ 𝓝 (0 : G)) :
    ∃ U : Set G, IsOpen U ∧ (0 : G) ∈ U ∧ (∀ x ∈ U, -x ∈ U) ∧ U ⊆ V₀ ∧
      ∀ a ∈ U, ∀ b ∈ U, a + b ∈ W := by
  have hcont : Continuous (fun p : G × G => p.1 + p.2) := continuous_add
  have hpre : (fun p : G × G => p.1 + p.2) ⁻¹' W ∈ 𝓝 ((0 : G), (0 : G)) := by
    apply hcont.continuousAt.preimage_mem_nhds
    simpa using hW
  rw [nhds_prod_eq] at hpre
  rcases Filter.mem_prod_iff.mp hpre with ⟨U₁, hU₁, U₂, hU₂, hsub⟩
  let S : Set G := interior (U₁ ∩ U₂ ∩ V₀)
  have hS_mem : S ∈ 𝓝 (0 : G) :=
    interior_mem_nhds.mpr (Filter.inter_mem (Filter.inter_mem hU₁ hU₂) hV₀)
  refine ⟨S ∩ (-S), isOpen_interior.inter (isOpen_interior.preimage continuous_neg), ?_, ?_, ?_, ?_⟩
  · exact ⟨mem_of_mem_nhds hS_mem, by simpa using mem_of_mem_nhds hS_mem⟩
  · intro x hx
    exact ⟨hx.2, by simpa using hx.1⟩
  · intro x hx
    exact (interior_subset hx.1).2
  · intro a ha b hb
    exact hsub (Set.mk_mem_prod (interior_subset ha.1).1.1 (interior_subset hb.1).1.2)

omit [IsTopologicalAddGroup G] in
private lemma exists_open_inter_N {N : AddSubgroup G} (eN : N ≃ₜ+ ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ O : Set G, IsOpen O ∧ (0 : G) ∈ O ∧ ∀ x ∈ O, ∀ hx : x ∈ N, |eN ⟨x, hx⟩| < c := by
  have hopen : IsOpen (eN ⁻¹' Set.Ioo (-c) c) := isOpen_Ioo.preimage eN.continuous
  rcases isOpen_induced_iff.mp hopen with ⟨O, hO_open, hO_eq⟩
  refine ⟨O, hO_open, ?_, ?_⟩
  · have h0 : (0 : N) ∈ ((↑) : N → G) ⁻¹' O := by
      rw [hO_eq]
      simp [hc]
    exact h0
  · intro x hx hxN
    have hmem : (⟨x, hxN⟩ : N) ∈ ((↑) : N → G) ⁻¹' O := hx
    rw [hO_eq] at hmem
    exact abs_lt.mpr hmem

omit [IsTopologicalAddGroup G] in
private lemma exists_pos_ι_Icc_subset {N : AddSubgroup G} (eN : N ≃ₜ+ ℝ)
    {U : Set G} (hU : U ∈ 𝓝 (0 : G)) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, |r| ≤ C → ((eN.symm r : N) : G) ∈ U := by
  have hcont : Continuous (fun r : ℝ => ((eN.symm r : N) : G)) :=
    continuous_subtype_val.comp eN.symm.continuous
  have hpre : (fun r : ℝ => ((eN.symm r : N) : G)) ⁻¹' U ∈ 𝓝 (0 : ℝ) := by
    apply hcont.continuousAt.preimage_mem_nhds
    simpa using hU
  rcases Metric.mem_nhds_iff.mp hpre with ⟨δ, hδ, hsub⟩
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  intro r hr
  apply hsub
  rw [Metric.mem_ball, Real.dist_eq, sub_zero]
  linarith

private lemma continuous_nsmul_const (K : ℕ) : Continuous (fun w : G => K • w) := by
  induction K with
  | zero =>
    simpa using (continuous_const : Continuous (fun _ : G => (0 : G)))
  | succ m ih =>
    have heq : (fun w : G => (m + 1) • w) = fun w => m • w + w := funext fun w => succ_nsmul w m
    rw [heq]
    exact ih.add continuous_id

end NeighborhoodHelpers

section TailSection

private def shiftHom (n : ℕ) : (ℕ → ℝ) →+ (ℕ → ℝ) where
  toFun y k := if k < n then 0 else y (k - n)
  map_zero' := by
    ext k
    simp
  map_add' x y := by
    ext k
    dsimp
    split_ifs <;> simp

private lemma continuous_shiftHom (n : ℕ) : Continuous (shiftHom n) := by
  refine continuous_pi fun k => ?_
  dsimp [shiftHom]
  split_ifs
  · exact continuous_const
  · exact continuous_apply (k - n)

private lemma exists_tail_section
    {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    (N : AddSubgroup G) (eN : N ≃ₜ+ ℝ)
    (q : G →+ (ℕ → ℝ)) (hq_open : IsOpenMap q)
    (hq_ker : ∀ x : G, q x = 0 ↔ x ∈ N) :
    ∃ (n : ℕ) (s : (ℕ → ℝ) →+ G),
      Continuous s ∧ ∀ y : ℕ → ℝ, q (s y) = shiftHom n y := by
  classical
  let ι : ℝ →+ G := N.subtype.comp eN.symm.toAddEquiv.toAddMonoidHom
  have hι_mem : ∀ r : ℝ, ι r ∈ N := fun r => (eN.symm r).2
  have hι_eN : ∀ (x : G) (hx : x ∈ N), ι (eN ⟨x, hx⟩) = x := fun x hx => by
    change ((eN.symm (eN ⟨x, hx⟩) : N) : G) = x
    simp
  have hq_ι : ∀ r : ℝ, q (ι r) = 0 := fun r => (hq_ker _).mpr (hι_mem r)
  rcases exists_open_inter_N eN one_pos with ⟨O₀, hO₀_open, hO₀_zero, hO₀_bound⟩
  rcases exists_symm_open_triple (hO₀_open.mem_nhds hO₀_zero) with
    ⟨V, hV_open, hV_zero, hV_symm, hV_triple⟩
  have hqV_nhds : q '' V ∈ 𝓝 (0 : ℕ → ℝ) := by
    have hmem : (0 : ℕ → ℝ) ∈ q '' V := ⟨0, hV_zero, q.map_zero⟩
    exact (hq_open V hV_open).mem_nhds hmem
  rw [nhds_pi] at hqV_nhds
  rcases Filter.mem_pi.mp hqV_nhds with ⟨I, hI_fin, t, ht_nhds, ht_sub⟩
  let n : ℕ := hI_fin.toFinset.sup (· + 1)
  have hshift_mem : ∀ y : ℕ → ℝ, shiftHom n y ∈ q '' V := by
    intro y
    apply ht_sub
    intro i hi
    have hi_lt : i < n := by
      have hle : i + 1 ≤ n := Finset.le_sup (f := (· + 1)) (hI_fin.mem_toFinset.mpr hi)
      omega
    have hzero : shiftHom n y i = 0 := by simp [shiftHom, hi_lt]
    rw [hzero]
    exact mem_of_mem_nhds (ht_nhds i)
  let u : (ℕ → ℝ) → G := fun y => Classical.choose (hshift_mem y)
  have hu_mem : ∀ y, u y ∈ V := fun y => (Classical.choose_spec (hshift_mem y)).1
  have hu_q : ∀ y, q (u y) = shiftHom n y := fun y => (Classical.choose_spec (hshift_mem y)).2
  have hcocycle_mem : ∀ x y : ℕ → ℝ, u (x + y) - u x - u y ∈ N := by
    intro x y
    rw [← hq_ker]
    simp [map_sub, hu_q, map_add]
  let δ : (ℕ → ℝ) → (ℕ → ℝ) → ℝ := fun x y => eN ⟨u (x + y) - u x - u y, hcocycle_mem x y⟩
  have hδ_bound : ∀ x y : ℕ → ℝ, |δ x y| ≤ 1 := by
    intro x y
    have hO : u (x + y) - u x - u y ∈ O₀ := by
      have h1 := hV_triple (u (x + y)) (hu_mem _) (-u x) (hV_symm _ (hu_mem _))
        (-u y) (hV_symm _ (hu_mem _))
      simpa [sub_eq_add_neg, add_assoc] using h1
    exact le_of_lt (hO₀_bound _ hO (hcocycle_mem x y))
  have hdiff_mem : ∀ (k : ℕ) (x : ℕ → ℝ), u ((2 ^ k : ℕ) • x) - (2 ^ k : ℕ) • u x ∈ N := by
    intro k x
    rw [← hq_ker, map_sub, map_nsmul, hu_q, hu_q, map_nsmul, sub_self]
  let d : ℕ → (ℕ → ℝ) → ℝ := fun k x =>
    eN ⟨u ((2 ^ k : ℕ) • x) - (2 ^ k : ℕ) • u x, hdiff_mem k x⟩ / (2 : ℝ) ^ k
  have hd_zero : ∀ x, d 0 x = 0 := by
    intro x
    simp [d]
  have hd_step : ∀ (k : ℕ) (x : ℕ → ℝ),
      d (k + 1) x - d k x = δ ((2 ^ k : ℕ) • x) ((2 ^ k : ℕ) • x) / (2 : ℝ) ^ (k + 1) := by
    intro k x
    have hpow : (2 : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    apply mul_left_cancel₀ hpow
    have h1 : (2 : ℝ) ^ (k + 1) * d (k + 1) x =
        eN ⟨u ((2 ^ (k + 1) : ℕ) • x) - (2 ^ (k + 1) : ℕ) • u x, hdiff_mem (k + 1) x⟩ := by
      dsimp [d]
      field_simp [hpow]
    have h2 : (2 : ℝ) ^ (k + 1) * d k x =
        (2 : ℝ) * eN ⟨u ((2 ^ k : ℕ) • x) - (2 ^ k : ℕ) • u x, hdiff_mem k x⟩ := by
      dsimp [d]
      rw [pow_succ']
      field_simp [pow_ne_zero k (two_ne_zero : (2 : ℝ) ≠ 0)]
    have h3 : (2 : ℝ) ^ (k + 1) * (δ ((2 ^ k : ℕ) • x) ((2 ^ k : ℕ) • x) / (2 : ℝ) ^ (k + 1)) =
        δ ((2 ^ k : ℕ) • x) ((2 ^ k : ℕ) • x) := by
      field_simp [hpow]
    rw [mul_sub, h1, h2, h3]
    have hmul2 : (2 : ℝ) * eN ⟨u ((2 ^ k : ℕ) • x) - (2 ^ k : ℕ) • u x, hdiff_mem k x⟩ =
        eN (2 • (⟨u ((2 ^ k : ℕ) • x) - (2 ^ k : ℕ) • u x, hdiff_mem k x⟩ : N)) := by
      symm
      rw [map_nsmul eN 2 _, nsmul_eq_mul]
      norm_num
    rw [hmul2, ← map_sub]
    congr 1
    apply Subtype.ext
    change (u ((2 ^ (k + 1) : ℕ) • x) - (2 ^ (k + 1) : ℕ) • u x) -
        (2 : ℕ) • (u ((2 ^ k : ℕ) • x) - (2 ^ k : ℕ) • u x) =
      u ((2 ^ k : ℕ) • x + (2 ^ k : ℕ) • x) - u ((2 ^ k : ℕ) • x) - u ((2 ^ k : ℕ) • x)
    have h2pow : (2 ^ (k + 1) : ℕ) • x = (2 ^ k : ℕ) • x + (2 ^ k : ℕ) • x := by
      rw [pow_succ', two_mul, add_nsmul]
    have h2u : (2 ^ (k + 1) : ℕ) • u x = (2 : ℕ) • ((2 ^ k : ℕ) • u x) := by
      rw [pow_succ, mul_nsmul]
    rw [h2pow, h2u, smul_sub, two_nsmul]
    abel
  have hd_cauchy : ∀ x : ℕ → ℝ, CauchySeq (fun k => d k x) := by
    intro x
    refine cauchySeq_of_le_geometric (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) ?_
    intro k
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := pow_pos two_pos (k + 1)
    rw [Real.dist_eq, abs_sub_comm, hd_step k x, abs_div, abs_of_pos h2pos]
    have hbd := hδ_bound ((2 ^ k : ℕ) • x) ((2 ^ k : ℕ) • x)
    have hpow : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k = 1 / (2 : ℝ) ^ (k + 1) := by
      rw [pow_succ', one_div_pow, one_div_mul_one_div]
    rw [hpow]
    exact div_le_div_of_nonneg_right hbd (le_of_lt h2pos)
  have hd_tendsto : ∀ x : ℕ → ℝ,
      Tendsto (fun k => d k x) atTop (𝓝 (limUnder atTop (fun k => d k x))) := by
    intro x
    rcases cauchySeq_tendsto_of_complete (hd_cauchy x) with ⟨L, hL⟩
    rw [hL.limUnder_eq]
    exact hL
  let b : (ℕ → ℝ) → ℝ := fun x => limUnder atTop (fun k => d k x)
  have hd_abs_le : ∀ (k : ℕ) (x : ℕ → ℝ), |d k x| ≤ 1 - (1 / 2 : ℝ) ^ k := by
    intro k x
    induction k with
    | zero =>
      simp [hd_zero]
    | succ k ih =>
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := pow_pos two_pos (k + 1)
      have hstep : |d (k + 1) x - d k x| ≤ (1 / 2 : ℝ) ^ (k + 1) := by
        rw [hd_step k x, abs_div, abs_of_pos h2pos, one_div_pow]
        exact div_le_div_of_nonneg_right (hδ_bound _ _) (le_of_lt h2pos)
      have htri : |d (k + 1) x| ≤ |d k x| + |d (k + 1) x - d k x| := by
        have := abs_add_le (d k x) (d (k + 1) x - d k x)
        simpa using this
      have hpow : (1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ (k + 1) := by
        rw [pow_succ]
        ring
      linarith
  have hb_bound : ∀ x : ℕ → ℝ, |b x| ≤ 1 := by
    intro x
    have ht : Tendsto (fun k => |d k x|) atTop (𝓝 |b x|) := (hd_tendsto x).abs
    refine le_of_tendsto ht (Eventually.of_forall fun k => ?_)
    have h1 := hd_abs_le k x
    have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
    linarith
  let sFun : (ℕ → ℝ) → G := fun x => u x + ι (b x)
  have hs_q : ∀ x, q (sFun x) = shiftHom n x := by
    intro x
    simp [sFun, map_add, hu_q, hq_ι]
  have hs_add : ∀ x y : ℕ → ℝ, sFun (x + y) = sFun x + sFun y := by
    intro x y
    have hmem : sFun (x + y) - sFun x - sFun y ∈ N := by
      rw [← hq_ker]
      simp [map_sub, map_add, hs_q]
    suffices h0 : eN ⟨sFun (x + y) - sFun x - sFun y, hmem⟩ = 0 by
      have hsub : (⟨sFun (x + y) - sFun x - sFun y, hmem⟩ : N) = 0 := eN.injective (by simpa using h0)
      have hsub' : sFun (x + y) - sFun x - sFun y = 0 := congrArg Subtype.val hsub
      exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg, neg_add]; simpa [sub_eq_add_neg, add_assoc] using hsub')
    have hval : eN ⟨sFun (x + y) - sFun x - sFun y, hmem⟩ = δ x y + b (x + y) - b x - b y := by
      have heq : (⟨sFun (x + y) - sFun x - sFun y, hmem⟩ : N) =
          ⟨u (x + y) - u x - u y, hcocycle_mem x y⟩ +
          eN.symm (b (x + y)) - eN.symm (b x) - eN.symm (b y) := by
        apply Subtype.ext
        change (u (x + y) + ι (b (x + y))) - (u x + ι (b x)) - (u y + ι (b y)) =
          (u (x + y) - u x - u y) + ι (b (x + y)) - ι (b x) - ι (b y)
        abel
      rw [heq, map_sub, map_sub, map_add, eN.apply_symm_apply, eN.apply_symm_apply,
        eN.apply_symm_apply]
    rw [hval]
    have ht1 : Tendsto (fun k => δ x y + d k (x + y) - d k x - d k y) atTop
        (𝓝 (δ x y + b (x + y) - b x - b y)) := by
      exact ((tendsto_const_nhds.add (hd_tendsto (x + y))).sub (hd_tendsto x)).sub (hd_tendsto y)
    have hident : ∀ k : ℕ,
        δ x y + d k (x + y) - d k x - d k y =
          δ ((2 ^ k : ℕ) • x) ((2 ^ k : ℕ) • y) / (2 : ℝ) ^ k := by
      intro k
      have hpow : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
      apply mul_left_cancel₀ hpow
      have hm : ∀ z, (2 : ℝ) ^ k * d k z =
          eN ⟨u ((2 ^ k : ℕ) • z) - (2 ^ k : ℕ) • u z, hdiff_mem k z⟩ := by
        intro z
        dsimp [d]
        field_simp [hpow]
      have hmulδ : (2 : ℝ) ^ k * δ x y =
          eN ((2 ^ k : ℕ) • (⟨u (x + y) - u x - u y, hcocycle_mem x y⟩ : N)) := by
        symm
        rw [map_nsmul eN (2 ^ k) _, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hrhs : (2 : ℝ) ^ k * (δ ((2 ^ k : ℕ) • x) ((2 ^ k : ℕ) • y) / (2 : ℝ) ^ k) =
          δ ((2 ^ k : ℕ) • x) ((2 ^ k : ℕ) • y) := by
        field_simp [hpow]
      rw [mul_sub, mul_sub, mul_add, hm, hm, hm, hmulδ, hrhs, ← map_add, ← map_sub, ← map_sub]
      congr 1
      apply Subtype.ext
      change (2 ^ k : ℕ) • (u (x + y) - u x - u y) +
          (u ((2 ^ k : ℕ) • (x + y)) - (2 ^ k : ℕ) • u (x + y)) -
          (u ((2 ^ k : ℕ) • x) - (2 ^ k : ℕ) • u x) -
          (u ((2 ^ k : ℕ) • y) - (2 ^ k : ℕ) • u y) =
        u ((2 ^ k : ℕ) • x + (2 ^ k : ℕ) • y) - u ((2 ^ k : ℕ) • x) - u ((2 ^ k : ℕ) • y)
      rw [smul_add, smul_sub, smul_sub]
      abel
    have ht2 : Tendsto (fun k => δ x y + d k (x + y) - d k x - d k y) atTop (𝓝 0) := by
      have hzero : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      refine squeeze_zero_norm (a := fun k => (1 / 2 : ℝ) ^ k) (fun k => ?_) hzero
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos two_pos k
      rw [hident k, Real.norm_eq_abs, abs_div, abs_of_pos h2pos, one_div_pow]
      exact div_le_div_of_nonneg_right (hδ_bound _ _) (le_of_lt h2pos)
    exact tendsto_nhds_unique ht1 ht2
  let s : (ℕ → ℝ) →+ G := AddMonoidHom.mk' sFun hs_add
  have hs_cont0 : ContinuousAt s 0 := by
    rw [ContinuousAt, map_zero]
    intro W hW
    rw [Filter.mem_map]
    rcases exists_symm_open_add hW (hV_open.mem_nhds hV_zero) with
      ⟨U₁, hU₁_open, hU₁_zero, hU₁_symm, hU₁_subV, hU₁_add⟩
    rcases exists_pos_ι_Icc_subset eN (hU₁_open.mem_nhds hU₁_zero) with ⟨C₁, hC₁_pos, hC₁_sub⟩
    rcases exists_nat_gt (2 / C₁) with ⟨K, hK_gt⟩
    have hK_pos : 0 < K := by
      by_contra hK0
      have hK_eq : K = 0 := Nat.eq_zero_of_not_pos hK0
      rw [hK_eq, Nat.cast_zero] at hK_gt
      have : (0 : ℝ) < 2 / C₁ := div_pos two_pos hC₁_pos
      linarith
    have h2K_le : 2 / (K : ℝ) ≤ C₁ := by
      have hK_real : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
      rw [div_le_iff₀ hK_real]
      have := (div_lt_iff₀ hC₁_pos).mp hK_gt
      linarith
    have hnsmul_pre : (fun w : G => K • w) ⁻¹' U₁ ∈ 𝓝 (0 : G) := by
      apply (continuous_nsmul_const K).continuousAt.preimage_mem_nhds
      simpa using hU₁_open.mem_nhds hU₁_zero
    let U₂ : Set G := interior (U₁ ∩ ((fun w : G => K • w) ⁻¹' U₁))
    have hU₂_open : IsOpen U₂ := isOpen_interior
    have hU₂_zero : (0 : G) ∈ U₂ := mem_of_mem_nhds
      (interior_mem_nhds.mpr (Filter.inter_mem (hU₁_open.mem_nhds hU₁_zero) hnsmul_pre))
    have hqU₂_nhds : q '' U₂ ∈ 𝓝 (0 : ℕ → ℝ) :=
      (hq_open U₂ hU₂_open).mem_nhds ⟨0, hU₂_zero, q.map_zero⟩
    have hpre : shiftHom n ⁻¹' (q '' U₂) ∈ 𝓝 (0 : ℕ → ℝ) := by
      apply (continuous_shiftHom n).continuousAt.preimage_mem_nhds
      simpa using hqU₂_nhds
    refine Filter.mem_of_superset hpre ?_
    intro x hx
    rcases hx with ⟨w, hwU₂, hw_q⟩
    have hwU₁ : w ∈ U₁ := (interior_subset hwU₂).1
    have hKwU₁ : K • w ∈ U₁ := (interior_subset hwU₂).2
    have hr_mem : s x - w ∈ N := by
      rw [← hq_ker, map_sub]
      change q (sFun x) - q w = 0
      rw [hs_q, hw_q, sub_self]
    let r : ℝ := eN ⟨s x - w, hr_mem⟩
    have hKr_mem : u (K • x) - K • w ∈ N := by
      rw [← hq_ker, map_sub, map_nsmul, hu_q, hw_q, map_nsmul, sub_self]
    have hKr_eq : (K : ℝ) * r = eN ⟨u (K • x) - K • w, hKr_mem⟩ + b (K • x) := by
      have h1 : (K : ℝ) * r = eN (K • (⟨s x - w, hr_mem⟩ : N)) := by
        symm
        rw [map_nsmul eN K _, nsmul_eq_mul]
      rw [h1]
      have h2 : K • (⟨s x - w, hr_mem⟩ : N) =
          ⟨u (K • x) - K • w, hKr_mem⟩ + eN.symm (b (K • x)) := by
        apply Subtype.ext
        change K • (s x - w) = (u (K • x) - K • w) + ι (b (K • x))
        rw [smul_sub, ← map_nsmul]
        change u (K • x) + ι (b (K • x)) - K • w = (u (K • x) - K • w) + ι (b (K • x))
        abel
      rw [h2, map_add, eN.apply_symm_apply]
    have hKr_O₀ : u (K • x) - K • w ∈ O₀ := by
      have h1 := hV_triple (u (K • x)) (hu_mem _) (-(K • w)) (hV_symm _ (hU₁_subV hKwU₁))
        0 hV_zero
      simpa [sub_eq_add_neg] using h1
    have hKr_bd1 : |eN ⟨u (K • x) - K • w, hKr_mem⟩| < 1 := hO₀_bound _ hKr_O₀ hKr_mem
    have hKr_bd2 : |b (K • x)| ≤ 1 := hb_bound _
    have hKr_abs : |(K : ℝ) * r| ≤ 2 := by
      rw [hKr_eq]
      calc |eN ⟨u (K • x) - K • w, hKr_mem⟩ + b (K • x)|
          ≤ |eN ⟨u (K • x) - K • w, hKr_mem⟩| + |b (K • x)| := abs_add_le _ _
        _ ≤ 1 + 1 := by linarith
        _ = 2 := by norm_num
    have hr_abs : |r| ≤ C₁ := by
      have hK_real : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
      rw [abs_mul, abs_of_pos hK_real] at hKr_abs
      have hr_le : |r| ≤ 2 / (K : ℝ) := (le_div_iff₀' hK_real).mpr hKr_abs
      exact le_trans hr_le h2K_le
    have hιr : ι r ∈ U₁ := hC₁_sub r hr_abs
    have hsx_eq : s x = w + ι r := by
      have hsub : ι r = s x - w := hι_eN (s x - w) hr_mem
      rw [hsub]
      abel
    change s x ∈ W
    rw [hsx_eq]
    exact hU₁_add w hwU₁ (ι r) hιr
  exact ⟨n, s, continuous_of_continuousAt_zero s hs_cont0, hs_q⟩

end TailSection

section CoordinateSection

private lemma unique_divisible
    {G : Type} [AddCommGroup G]
    (N : AddSubgroup G) (eN : N ≃+ ℝ)
    (q : G →+ (ℕ → ℝ)) (hq_surj : Function.Surjective q)
    (hq_ker : ∀ x : G, q x = 0 ↔ x ∈ N) :
    (∀ (m : ℕ), 0 < m → ∀ x : G, ∃ y : G, m • y = x) ∧
    (∀ (m : ℕ), 0 < m → ∀ x y : G, m • x = m • y → x = y) := by
  have hm_ne : ∀ m : ℕ, 0 < m → (m : ℝ) ≠ 0 := fun m hm => Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  constructor
  · intro m hm x
    rcases hq_surj (fun k => q x k / (m : ℝ)) with ⟨z, hz⟩
    have hrem : x - m • z ∈ N := by
      rw [← hq_ker, map_sub, map_nsmul, hz]
      ext k
      simp [nsmul_eq_mul, mul_div_cancel₀ _ (hm_ne m hm)]
    let r : N := eN.symm (eN ⟨x - m • z, hrem⟩ / (m : ℝ))
    refine ⟨z + r, ?_⟩
    rw [smul_add]
    have hmr : m • (r : G) = x - m • z := by
      have hmrN : m • r = ⟨x - m • z, hrem⟩ := by
        apply eN.injective
        rw [map_nsmul, nsmul_eq_mul, eN.apply_symm_apply, mul_div_cancel₀ _ (hm_ne m hm)]
      exact congrArg Subtype.val hmrN
    rw [hmr]
    abel
  · intro m hm x y hxy
    have hdiff : m • (x - y) = 0 := by rw [smul_sub, hxy, sub_self]
    have hq0 : q (x - y) = 0 := by
      have h1 : m • q (x - y) = 0 := by rw [← map_nsmul, hdiff, map_zero]
      ext k
      have hk := congrFun h1 k
      simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul] at hk
      exact (mul_eq_zero.mp hk).resolve_left (hm_ne m hm)
    have hmem : x - y ∈ N := (hq_ker _).mp hq0
    have hN0 : (⟨x - y, hmem⟩ : N) = 0 := by
      apply eN.injective
      have h1 : m • eN ⟨x - y, hmem⟩ = 0 := by
        rw [← map_nsmul]
        have : m • (⟨x - y, hmem⟩ : N) = 0 := Subtype.ext (by simpa using hdiff)
        rw [this, map_zero]
      rw [nsmul_eq_mul] at h1
      simpa using (mul_eq_zero.mp h1).resolve_left (hm_ne m hm)
    exact sub_eq_zero.mp (congrArg Subtype.val hN0)

private lemma exists_rat_section
    {G : Type} [AddCommGroup G]
    (N : AddSubgroup G) (eN : N ≃+ ℝ)
    (q : G →+ (ℕ → ℝ)) (hq_surj : Function.Surjective q)
    (hq_ker : ∀ x : G, q x = 0 ↔ x ∈ N)
    (i : ℕ) :
    ∃ s₀ : ℚ →+ G, ∀ r : ℚ, q (s₀ r) = Pi.single i (r : ℝ) := by
  classical
  rcases unique_divisible N eN q hq_surj hq_ker with ⟨hdiv, hinj⟩
  rcases hq_surj (Pi.single i (1 : ℝ)) with ⟨g₁, hg₁⟩
  let f : ℚ → G := fun r => Classical.choose (hdiv r.den r.den_pos (r.num • g₁))
  have hf_spec : ∀ r : ℚ, r.den • f r = r.num • g₁ := fun r =>
    Classical.choose_spec (hdiv r.den r.den_pos (r.num • g₁))
  have hnum_eq : ∀ r : ℚ, (r.num : ℚ) = r * (r.den : ℚ) := by
    intro r
    have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    symm
    exact (eq_div_iff hden_ne).mp (Rat.num_div_den r).symm
  have hf_add : ∀ a b : ℚ, f (a + b) = f a + f b := by
    intro a b
    let D : ℕ := (a + b).den * a.den * b.den
    have hD_pos : 0 < D := mul_pos (mul_pos (a + b).den_pos a.den_pos) b.den_pos
    apply hinj D hD_pos
    have hrat : ((a + b).num : ℚ) * (a.den : ℚ) * (b.den : ℚ) =
        ((a.num : ℚ) * (b.den : ℚ) + (b.num : ℚ) * (a.den : ℚ)) * ((a + b).den : ℚ) := by
      rw [hnum_eq a, hnum_eq b, hnum_eq (a + b)]
      ring
    have hint : (a + b).num * (a.den : ℤ) * (b.den : ℤ) =
        (a.num * (b.den : ℤ) + b.num * (a.den : ℤ)) * ((a + b).den : ℤ) := by
      exact_mod_cast hrat
    have hlhs : D • f (a + b) = ((a + b).num * (a.den : ℤ) * (b.den : ℤ)) • g₁ := by
      calc D • f (a + b)
          = (a.den * b.den) • ((a + b).den • f (a + b)) := by
            rw [← mul_nsmul]; congr 1; ring
        _ = (a.den * b.den) • ((a + b).num • g₁) := by rw [hf_spec]
        _ = ((a.den * b.den : ℕ) : ℤ) • ((a + b).num • g₁) := by rw [natCast_zsmul]
        _ = ((a + b).num * (a.den : ℤ) * (b.den : ℤ)) • g₁ := by
            rw [← mul_zsmul]; congr 1; push_cast; ring
    have hrhs1 : D • f a = (a.num * (b.den : ℤ) * ((a + b).den : ℤ)) • g₁ := by
      calc D • f a
          = ((a + b).den * b.den) • (a.den • f a) := by
            rw [← mul_nsmul]; congr 1; ring
        _ = ((a + b).den * b.den) • (a.num • g₁) := by rw [hf_spec]
        _ = (((a + b).den * b.den : ℕ) : ℤ) • (a.num • g₁) := by rw [natCast_zsmul]
        _ = (a.num * (b.den : ℤ) * ((a + b).den : ℤ)) • g₁ := by
            rw [← mul_zsmul]; congr 1; push_cast; ring
    have hrhs2 : D • f b = (b.num * (a.den : ℤ) * ((a + b).den : ℤ)) • g₁ := by
      calc D • f b
          = ((a + b).den * a.den) • (b.den • f b) := by
            rw [← mul_nsmul]; congr 1; ring
        _ = ((a + b).den * a.den) • (b.num • g₁) := by rw [hf_spec]
        _ = (((a + b).den * a.den : ℕ) : ℤ) • (b.num • g₁) := by rw [natCast_zsmul]
        _ = (b.num * (a.den : ℤ) * ((a + b).den : ℤ)) • g₁ := by
            rw [← mul_zsmul]; congr 1; push_cast; ring
    rw [hlhs, smul_add, hrhs1, hrhs2, ← add_zsmul, hint]
    congr 1
    ring
  refine ⟨AddMonoidHom.mk' f hf_add, ?_⟩
  intro r
  have h1 : r.den • q (f r) = r.num • Pi.single i (1 : ℝ) := by
    rw [← map_nsmul, hf_spec, map_zsmul, hg₁]
  ext k
  have hk := congrFun h1 k
  simp only [Pi.smul_apply, nsmul_eq_mul, zsmul_eq_mul] at hk
  have hden_ne : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  by_cases hki : k = i
  · subst hki
    simp only [Pi.single_eq_same, mul_one] at hk ⊢
    rw [Rat.cast_def, eq_div_iff hden_ne, mul_comm]
    exact hk
  · simp only [Pi.single_eq_of_ne hki, mul_zero] at hk ⊢
    exact (mul_eq_zero.mp hk).resolve_left hden_ne

private lemma continuous_single_coord (i : ℕ) :
    Continuous (fun t : ℝ => Pi.single (M := fun _ : ℕ => ℝ) i t) := by
  refine continuous_pi fun k => ?_
  by_cases hki : k = i
  · subst hki
    simp only [Pi.single_eq_same]
    exact continuous_id
  · simp [Pi.single_eq_of_ne hki, continuous_const]

private lemma continuous_rat_section
    {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    (N : AddSubgroup G) (eN : N ≃ₜ+ ℝ)
    (q : G →+ (ℕ → ℝ)) (hq_open : IsOpenMap q)
    (hq_ker : ∀ x : G, q x = 0 ↔ x ∈ N)
    (i : ℕ) (s₀ : ℚ →+ G) (hs₀ : ∀ r : ℚ, q (s₀ r) = Pi.single i (r : ℝ)) :
    Continuous s₀ := by
  classical
  let ι : ℝ →+ G := N.subtype.comp eN.symm.toAddEquiv.toAddMonoidHom
  have hι_eN : ∀ (x : G) (hx : x ∈ N), ι (eN ⟨x, hx⟩) = x := fun x hx => by
    change ((eN.symm (eN ⟨x, hx⟩) : N) : G) = x
    simp
  apply continuous_of_continuousAt_zero s₀
  rw [ContinuousAt, map_zero]
  intro W hW
  rw [Filter.mem_map]
  rcases exists_symm_open_add hW Filter.univ_mem with
    ⟨U₁, hU₁_open, hU₁_zero, hU₁_symm, _, hU₁_add⟩
  rcases exists_pos_ι_Icc_subset eN (hU₁_open.mem_nhds hU₁_zero) with ⟨C₁, hC₁_pos, hC₁_sub⟩
  rcases exists_open_inter_N eN (half_pos hC₁_pos) with ⟨O₁, hO₁_open, hO₁_zero, hO₁_bound⟩
  rcases exists_symm_open_triple (hO₁_open.mem_nhds hO₁_zero) with
    ⟨V₀, hV₀_open, hV₀_zero, hV₀_symm, hV₀_triple⟩
  let V₁ : Set G := V₀ ∩ U₁
  have hV₁_open : IsOpen V₁ := hV₀_open.inter hU₁_open
  have hV₁_zero : (0 : G) ∈ V₁ := ⟨hV₀_zero, hU₁_zero⟩
  have hV₁_symm : ∀ x ∈ V₁, -x ∈ V₁ := fun x hx => ⟨hV₀_symm _ hx.1, hU₁_symm _ hx.2⟩
  have hV₁_triple : ∀ a ∈ V₁, ∀ b ∈ V₁, ∀ c ∈ V₁, a + b + c ∈ O₁ :=
    fun a ha b hb c hc => hV₀_triple a ha.1 b hb.1 c hc.1
  have hqV₁_nhds : q '' V₁ ∈ 𝓝 (0 : ℕ → ℝ) :=
    (hq_open V₁ hV₁_open).mem_nhds ⟨0, hV₁_zero, q.map_zero⟩
  have hpre_single : (fun t : ℝ => Pi.single (M := fun _ : ℕ => ℝ) i t) ⁻¹' (q '' V₁) ∈ 𝓝 (0 : ℝ) := by
    apply (continuous_single_coord i).continuousAt.preimage_mem_nhds
    simpa using hqV₁_nhds
  rcases Metric.mem_nhds_iff.mp hpre_single with ⟨η, hη_pos, hη_sub⟩
  rcases exists_nat_gt (2 / η) with ⟨m₀, hm₀⟩
  have hm₀_pos : 0 < m₀ := by
    by_contra hm0
    have hm_eq : m₀ = 0 := Nat.eq_zero_of_not_pos hm0
    rw [hm_eq, Nat.cast_zero] at hm₀
    have : (0 : ℝ) < 2 / η := div_pos two_pos hη_pos
    linarith
  let ε : ℚ := 1 / (m₀ : ℚ)
  have hε_pos : (0 : ℚ) < ε := one_div_pos.mpr (Nat.cast_pos.mpr hm₀_pos)
  have hε_real_lt : (ε : ℝ) < η := by
    have hm_real : (0 : ℝ) < m₀ := Nat.cast_pos.mpr hm₀_pos
    rw [show (ε : ℝ) = 1 / (m₀ : ℝ) by simp [ε]]
    rw [div_lt_iff₀ hm_real]
    have := (div_lt_iff₀ hη_pos).mp hm₀
    linarith
  have hlift : ∀ x : ℚ, 0 ≤ x → x ≤ ε → ∃ u ∈ V₁, q u = Pi.single i (x : ℝ) := by
    intro x hx0 hxε
    have hx_ball : (x : ℝ) ∈ Metric.ball (0 : ℝ) η := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (by exact_mod_cast hx0)]
      exact lt_of_le_of_lt (by exact_mod_cast hxε) hε_real_lt
    exact hη_sub hx_ball
  let u : ℚ → G := fun x =>
    if h : 0 ≤ x ∧ x ≤ ε then Classical.choose (hlift x h.1 h.2) else 0
  have hu_mem : ∀ x : ℚ, 0 ≤ x → x ≤ ε → u x ∈ V₁ := by
    intro x hx0 hxε
    dsimp [u]
    rw [dif_pos ⟨hx0, hxε⟩]
    exact (Classical.choose_spec (hlift x hx0 hxε)).1
  have hu_q : ∀ x : ℚ, 0 ≤ x → x ≤ ε → q (u x) = Pi.single i (x : ℝ) := by
    intro x hx0 hxε
    dsimp [u]
    rw [dif_pos ⟨hx0, hxε⟩]
    exact (Classical.choose_spec (hlift x hx0 hxε)).2
  have hρ_mem : ∀ x : ℚ, 0 ≤ x → x ≤ ε → s₀ x - u x ∈ N := by
    intro x hx0 hxε
    rw [← hq_ker, map_sub, hs₀, hu_q x hx0 hxε, sub_self]
  let ρ : ℚ → ℝ := fun x =>
    if h : 0 ≤ x ∧ x ≤ ε then eN ⟨s₀ x - u x, hρ_mem x h.1 h.2⟩ else 0
  have hρ_eq : ∀ x : ℚ, (hx0 : 0 ≤ x) → (hxε : x ≤ ε) →
      ρ x = eN ⟨s₀ x - u x, hρ_mem x hx0 hxε⟩ := by
    intro x hx0 hxε
    dsimp [ρ]
    rw [dif_pos ⟨hx0, hxε⟩]
  have hρ_add : ∀ x y : ℚ, 0 ≤ x → 0 ≤ y → x + y ≤ ε →
      |ρ (x + y) - ρ x - ρ y| ≤ C₁ / 2 := by
    intro x y hx0 hy0 hxyε
    have hxε : x ≤ ε := by linarith
    have hyε : y ≤ ε := by linarith
    have hxy0 : 0 ≤ x + y := by linarith
    have hN_err : u x + u y - u (x + y) ∈ N := by
      rw [← hq_ker, map_sub, map_add, hu_q x hx0 hxε, hu_q y hy0 hyε, hu_q (x + y) hxy0 hxyε]
      ext k
      by_cases hki : k = i
      · subst hki; simp
      · simp [Pi.single_eq_of_ne hki]
    rw [hρ_eq (x + y) hxy0 hxyε, hρ_eq x hx0 hxε, hρ_eq y hy0 hyε, ← map_sub, ← map_sub]
    have hsubN : (⟨s₀ (x + y) - u (x + y), hρ_mem (x + y) hxy0 hxyε⟩ : N) -
        ⟨s₀ x - u x, hρ_mem x hx0 hxε⟩ - ⟨s₀ y - u y, hρ_mem y hy0 hyε⟩ =
        ⟨u x + u y - u (x + y), hN_err⟩ := by
      apply Subtype.ext
      change (s₀ (x + y) - u (x + y)) - (s₀ x - u x) - (s₀ y - u y) = u x + u y - u (x + y)
      rw [map_add]
      abel
    rw [hsubN]
    have hO : u x + u y - u (x + y) ∈ O₁ := by
      have := hV₁_triple (u x) (hu_mem x hx0 hxε) (u y) (hu_mem y hy0 hyε)
        (-u (x + y)) (hV₁_symm _ (hu_mem (x + y) hxy0 hxyε))
      simpa [sub_eq_add_neg] using this
    exact le_of_lt (hO₁_bound _ hO hN_err)
  have hρ_half : ∀ x : ℚ, 0 ≤ x → 2 * x ≤ ε → |ρ x| ≤ |ρ (2 * x)| / 2 + C₁ / 4 := by
    intro x hx0 h2x
    have h1 := hρ_add x x hx0 hx0 (by linarith)
    rw [show x + x = 2 * x by ring] at h1
    have htri : |2 * ρ x| ≤ |ρ (2 * x)| + |ρ (2 * x) - ρ x - ρ x| := by
      have heq : 2 * ρ x = ρ (2 * x) - (ρ (2 * x) - ρ x - ρ x) := by ring
      calc |2 * ρ x| = |ρ (2 * x) - (ρ (2 * x) - ρ x - ρ x)| := congrArg abs heq
        _ ≤ |ρ (2 * x)| + |ρ (2 * x) - ρ x - ρ x| := abs_sub _ _
    rw [abs_mul, abs_of_pos two_pos] at htri
    linarith
  let B : ℝ := |ρ (ε / 2)| + C₁
  have hB_nonneg : 0 ≤ B := add_nonneg (abs_nonneg _) (le_of_lt hC₁_pos)
  have hρ_doubling : ∀ y : ℚ, 0 ≤ y → y ≤ ε →
      (y ≤ ε / 2 → |ρ y| ≤ |ρ (2 * y)| / 2 + B) ∧
      (ε / 2 ≤ y → |ρ y| ≤ |ρ (2 * y - ε)| / 2 + B) := by
    intro y hy0 hyε
    constructor
    · intro hle
      have h1 := hρ_half y hy0 (by linarith)
      have : 0 ≤ |ρ (ε / 2)| := abs_nonneg _
      linarith
    · intro hge
      let z : ℚ := y - ε / 2
      have hz0 : 0 ≤ z := by dsimp [z]; linarith
      have h2z : 2 * z ≤ ε := by dsimp [z]; linarith
      have hzeq : z + ε / 2 = y := by dsimp [z]; ring
      have h2zeq : 2 * z = 2 * y - ε := by dsimp [z]; ring
      have h1 := hρ_add z (ε / 2) hz0 (by linarith) (by linarith)
      rw [hzeq] at h1
      have h2 := hρ_half z hz0 h2z
      rw [h2zeq] at h2
      have htri : |ρ y| ≤ |ρ z| + |ρ (ε / 2)| + |ρ y - ρ z - ρ (ε / 2)| := by
        have heq : ρ y = (ρ z + ρ (ε / 2)) + (ρ y - ρ z - ρ (ε / 2)) := by ring
        calc |ρ y| = |(ρ z + ρ (ε / 2)) + (ρ y - ρ z - ρ (ε / 2))| := congrArg abs heq
          _ ≤ |ρ z + ρ (ε / 2)| + |ρ y - ρ z - ρ (ε / 2)| := abs_add_le _ _
          _ ≤ (|ρ z| + |ρ (ε / 2)|) + |ρ y - ρ z - ρ (ε / 2)| := by linarith [abs_add_le (ρ z) (ρ (ε / 2))]
      linarith
  have hρ_unif : ∀ y : ℚ, 0 ≤ y → y ≤ ε → |ρ y| ≤ 2 * B := by
    intro y hy0 hyε
    let r : ℚ := y / ε
    have hr0 : 0 ≤ r := div_nonneg hy0 (le_of_lt hε_pos)
    have hr1 : r ≤ 1 := (div_le_one hε_pos).mpr hyε
    have hrnum0 : 0 ≤ r.num := Rat.num_nonneg.mpr hr0
    let d : ℕ := r.den
    have hd_pos : 0 < d := r.den_pos
    let p₀ : ℕ := r.num.toNat
    have hp₀_le : p₀ ≤ d := by
      have h1 : (r.num : ℚ) ≤ (d : ℚ) := by
        have h2 := hr1
        rw [← Rat.num_div_den r, div_le_one (Nat.cast_pos.mpr hd_pos)] at h2
        exact h2
      have h2 : r.num ≤ (d : ℤ) := by exact_mod_cast h1
      omega
    have hy_eq : y = ((p₀ : ℚ) / (d : ℚ)) * ε := by
      have hp₀_cast : (p₀ : ℚ) = (r.num : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg hrnum0
      rw [hp₀_cast, Rat.num_div_den r]
      dsimp [r]
      exact (div_mul_cancel₀ y (ne_of_gt hε_pos)).symm
    let S : Finset ℕ := Finset.range (d + 1)
    have hS_ne : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos d)⟩
    let T : Finset ℝ := S.image (fun p : ℕ => |ρ (((p : ℚ) / (d : ℚ)) * ε)|)
    let M : ℝ := T.max' (hS_ne.image _)
    have hM_ge : ∀ p : ℕ, p ≤ d → |ρ (((p : ℚ) / (d : ℚ)) * ε)| ≤ M := by
      intro p hp
      exact Finset.le_max' T _ (Finset.mem_image.mpr ⟨p, Finset.mem_range.mpr (Nat.lt_succ_of_le hp), rfl⟩)
    have hM_le : M ≤ M / 2 + B := by
      apply Finset.max'_le
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨p, hpS, rfl⟩
      have hp_le : p ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hpS)
      let yp : ℚ := ((p : ℚ) / (d : ℚ)) * ε
      have hyp0 : 0 ≤ yp := by
        dsimp [yp]
        exact mul_nonneg (div_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg d)) (le_of_lt hε_pos)
      have hypε : yp ≤ ε := by
        dsimp [yp]
        have hpd : (p : ℚ) / (d : ℚ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hd_pos)).mpr (by exact_mod_cast hp_le)
        nlinarith
      by_cases h2p : 2 * p ≤ d
      · have hle : yp ≤ ε / 2 := by
          dsimp [yp]
          have h1 : (p : ℚ) / (d : ℚ) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (Nat.cast_pos.mpr hd_pos) two_pos]
            have : (2 * p : ℚ) ≤ (d : ℚ) := by exact_mod_cast h2p
            linarith
          nlinarith
        have h2eq : 2 * yp = (((2 * p : ℕ) : ℚ) / (d : ℚ)) * ε := by
          dsimp [yp]; push_cast; ring
        have h1 := (hρ_doubling yp hyp0 hypε).1 hle
        rw [h2eq] at h1
        have h2 := hM_ge (2 * p) h2p
        linarith
      · have h2p_gt : d < 2 * p := Nat.lt_of_not_ge h2p
        have hge : ε / 2 ≤ yp := by
          dsimp [yp]
          have h1 : (1 : ℚ) / 2 ≤ (p : ℚ) / (d : ℚ) := by
            rw [div_le_div_iff₀ two_pos (Nat.cast_pos.mpr hd_pos)]
            have : (d : ℚ) ≤ (2 * p : ℚ) := by exact_mod_cast le_of_lt h2p_gt
            linarith
          nlinarith
        have h2eq : 2 * yp - ε = (((2 * p - d : ℕ) : ℚ) / (d : ℚ)) * ε := by
          dsimp [yp]
          have hsub : ((2 * p - d : ℕ) : ℚ) = 2 * (p : ℚ) - (d : ℚ) := by
            rw [Nat.cast_sub (le_of_lt h2p_gt)]; push_cast; ring
          rw [hsub]
          have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
          field_simp [hd_ne]
        have h1 := (hρ_doubling yp hyp0 hypε).2 hge
        rw [h2eq] at h1
        have h2 := hM_ge (2 * p - d) (by omega)
        linarith
    have hM_bd : M ≤ 2 * B := by linarith
    rw [hy_eq]
    exact le_trans (hM_ge p₀ hp₀_le) hM_bd
  have hρ_shrink : ∀ (k : ℕ) (x : ℚ), 0 ≤ x → x ≤ ε / (2 : ℚ) ^ k →
      |ρ x| ≤ (2 * B) / (2 : ℝ) ^ k + C₁ / 2 := by
    intro k
    induction k with
    | zero =>
      intro x hx0 hxε
      have h1 := hρ_unif x hx0 (by simpa using hxε)
      simp only [pow_zero, div_one]
      linarith
    | succ k ih =>
      intro x hx0 hxε
      have h2x_le : 2 * x ≤ ε / (2 : ℚ) ^ k := by
        rw [pow_succ'] at hxε
        have hpow : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
        rw [le_div_iff₀ hpow]
        have := (le_div_iff₀ (mul_pos two_pos hpow)).mp hxε
        linarith
      have h2x_ε : 2 * x ≤ ε := by
        have hpow : (1 : ℚ) ≤ (2 : ℚ) ^ k := one_le_pow₀ (by norm_num)
        exact le_trans h2x_le (div_le_self (le_of_lt hε_pos) hpow)
      have h1 := hρ_half x hx0 h2x_ε
      have h2 := ih (2 * x) (by linarith) h2x_le
      have hpow : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * 2 := pow_succ (2 : ℝ) k
      rw [hpow, ← div_div]
      linarith
  rcases exists_pow_lt_of_lt_one (div_pos (half_pos hC₁_pos) (by linarith : (0 : ℝ) < 2 * B + 1))
      (by norm_num : (1 / 2 : ℝ) < 1) with ⟨k, hk⟩
  have h2B_lt : (2 * B) / (2 : ℝ) ^ k ≤ C₁ / 2 := by
    have h1 : (2 * B + 1) * (1 / 2 : ℝ) ^ k < C₁ / 2 := by
      exact (lt_div_iff₀' (by linarith : (0 : ℝ) < 2 * B + 1)).mp hk
    have hpow : (2 * B) / (2 : ℝ) ^ k = (2 * B) * (1 / 2 : ℝ) ^ k := by
      rw [one_div_pow, div_eq_mul_inv, one_div]
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    rw [hpow]
    linarith
  let δ : ℚ := ε / (2 : ℚ) ^ k
  have hδ_pos : (0 : ℚ) < δ := div_pos hε_pos (by positivity)
  have hmem_nhds : {r : ℚ | |r| < δ} ∈ 𝓝 (0 : ℚ) := by
    rw [Metric.mem_nhds_iff]
    refine ⟨(δ : ℝ), by exact_mod_cast hδ_pos, ?_⟩
    intro r hr
    simp only [Metric.mem_ball, Rat.dist_eq, Rat.cast_zero, sub_zero] at hr
    exact_mod_cast hr
  refine Filter.mem_of_superset hmem_nhds ?_
  intro r hr
  have hnonneg_case : ∀ x : ℚ, 0 ≤ x → x ≤ δ → s₀ x ∈ U₁ + U₁ := by
    intro x hx0 hxδ
    have hxε : x ≤ ε := le_trans hxδ (div_le_self (le_of_lt hε_pos) (one_le_pow₀ (by norm_num)))
    have hρx : |ρ x| ≤ C₁ := le_trans (hρ_shrink k x hx0 hxδ) (by linarith)
    have hιρ : ι (ρ x) ∈ U₁ := hC₁_sub (ρ x) hρx
    have hux : u x ∈ U₁ := (hu_mem x hx0 hxε).2
    have hsx : s₀ x = u x + ι (ρ x) := by
      rw [hρ_eq x hx0 hxε, hι_eN (s₀ x - u x) (hρ_mem x hx0 hxε)]
      abel
    rw [hsx]
    exact Set.add_mem_add hux hιρ
  change s₀ r ∈ W
  rcases le_total 0 r with hr0 | hr0
  · have hmem := hnonneg_case r hr0 (le_of_lt (by simpa [abs_of_nonneg hr0] using hr))
    rcases Set.mem_add.mp hmem with ⟨a, ha, b, hb, hab⟩
    rw [← hab]
    exact hU₁_add a ha b hb
  · have hmem := hnonneg_case (-r) (neg_nonneg.mpr hr0)
      (le_of_lt (by simpa [abs_of_nonpos hr0] using hr))
    rcases Set.mem_add.mp hmem with ⟨a, ha, b, hb, hab⟩
    have hsr : s₀ r = -a + -b := by
      have : -s₀ r = a + b := by rw [← map_neg, hab]
      calc s₀ r = -(-s₀ r) := (neg_neg _).symm
        _ = -(a + b) := by rw [this]
        _ = -a + -b := by abel
    rw [hsr]
    exact hU₁_add (-a) (hU₁_symm a ha) (-b) (hU₁_symm b hb)

private lemma exists_coord_section
    {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G]
    (N : AddSubgroup G) (eN : N ≃ₜ+ ℝ)
    (q : G →+ (ℕ → ℝ)) (hq_cont : Continuous q) (hq_open : IsOpenMap q)
    (hq_surj : Function.Surjective q) (hq_ker : ∀ x : G, q x = 0 ↔ x ∈ N)
    (i : ℕ) :
    ∃ s : ℝ →+ G, Continuous s ∧ ∀ t : ℝ, q (s t) = Pi.single i t := by
  classical
  let ι : ℝ →+ G := N.subtype.comp eN.symm.toAddEquiv.toAddMonoidHom
  have hι_cont : Continuous ι := continuous_subtype_val.comp eN.symm.continuous
  have hι_mem : ∀ a : ℝ, ι a ∈ N := fun a => (eN.symm a).2
  have heN_ι : ∀ a : ℝ, eN ⟨ι a, hι_mem a⟩ = a := fun a => eN.apply_symm_apply a
  rcases exists_rat_section N eN.toAddEquiv q hq_surj hq_ker i with ⟨s₀, hs₀_q⟩
  have hs₀_cont : Continuous s₀ := continuous_rat_section N eN q hq_open hq_ker i s₀ hs₀_q
  have di : IsDenseInducing (Rat.cast : ℚ → ℝ) := Rat.isDenseEmbedding_coe_real.isDenseInducing
  have hconv : ∀ t : ℝ, ∃ c : G, Tendsto s₀ (comap (Rat.cast : ℚ → ℝ) (𝓝 t)) (𝓝 c) := by
    intro t
    rcases hq_surj (Pi.single i t) with ⟨g, hg⟩
    let ℱ₀ : Filter ℚ := comap (Rat.cast : ℚ → ℝ) (𝓝 t)
    have hℱ₀_ne : ℱ₀.NeBot := di.comap_nhds_neBot t
    let ℱ : Filter G := map (fun r : ℚ => s₀ r - g) ℱ₀
    have hℱ_ne : ℱ.NeBot := hℱ₀_ne.map _
    have hℱ_cauchy : ∀ U ∈ 𝓝 (0 : G), ∃ F ∈ ℱ, ∀ x ∈ F, ∀ y ∈ F, x - y ∈ U := by
      intro U hU
      have hpre : s₀ ⁻¹' U ∈ 𝓝 (0 : ℚ) := by
        apply hs₀_cont.continuousAt.preimage_mem_nhds
        simpa using hU
      rcases Metric.mem_nhds_iff.mp hpre with ⟨δ, hδ_pos, hδ_sub⟩
      let S : Set ℚ := Rat.cast ⁻¹' Metric.ball t (δ / 2)
      have hS_mem : S ∈ ℱ₀ := preimage_mem_comap (Metric.ball_mem_nhds t (half_pos hδ_pos))
      refine ⟨(fun r : ℚ => s₀ r - g) '' S, image_mem_map hS_mem, ?_⟩
      rintro _ ⟨r₁, hr₁, rfl⟩ _ ⟨r₂, hr₂, rfl⟩
      have hdiff : (s₀ r₁ - g) - (s₀ r₂ - g) = s₀ (r₁ - r₂) := by rw [map_sub]; abel
      rw [hdiff]
      apply hδ_sub
      simp only [Metric.mem_ball, Rat.dist_eq, Rat.cast_zero, sub_zero]
      have h1 : |(r₁ : ℝ) - t| < δ / 2 := by simpa [S, Metric.mem_ball, Real.dist_eq] using hr₁
      have h2 : |(r₂ : ℝ) - t| < δ / 2 := by simpa [S, Metric.mem_ball, Real.dist_eq] using hr₂
      have htri : |((r₁ - r₂ : ℚ) : ℝ)| = |((r₁ : ℝ) - t) - ((r₂ : ℝ) - t)| := by
        push_cast; ring_nf
      rw [htri]
      calc |((r₁ : ℝ) - t) - ((r₂ : ℝ) - t)|
          ≤ |(r₁ : ℝ) - t| + |(r₂ : ℝ) - t| := abs_sub _ _
        _ < δ / 2 + δ / 2 := add_lt_add h1 h2
        _ = δ := add_halves δ
    have hℱ_q : Tendsto q ℱ (𝓝 (0 : ℕ → ℝ)) := by
      rw [Tendsto, Filter.map_map]
      have hsingle_cont : Continuous (fun s : ℝ => Pi.single (M := fun _ : ℕ => ℝ) i (s - t)) :=
        (continuous_single_coord i).comp (continuous_id.sub continuous_const)
      have hcomp : q ∘ (fun r : ℚ => s₀ r - g) =
          (fun s : ℝ => Pi.single (M := fun _ : ℕ => ℝ) i (s - t)) ∘ Rat.cast := by
        funext r
        dsimp
        rw [map_sub, hs₀_q, hg]
        ext k
        by_cases hki : k = i
        · subst hki; simp
        · simp [Pi.single_eq_of_ne hki]
      rw [hcomp, ← Filter.map_map]
      have htend_real : Tendsto (fun s : ℝ => Pi.single (M := fun _ : ℕ => ℝ) i (s - t)) (𝓝 t) (𝓝 0) := by
        simpa [sub_self] using (hsingle_cont.continuousAt (x := t)).tendsto
      exact htend_real.mono_left Filter.map_comap_le
    let 𝒢 : Filter ℝ := comap ι (ℱ + 𝓝 (0 : G))
    have h𝒢_nonempty : ∀ F ∈ ℱ, ∀ U ∈ 𝓝 (0 : G), (ι ⁻¹' (F + U)).Nonempty := by
      intro F hF U hU
      let U' : Set G := interior (U ∩ (-U))
      have hU'_open : IsOpen U' := isOpen_interior
      have hU'_zero : (0 : G) ∈ U' := mem_of_mem_nhds
        (interior_mem_nhds.mpr (Filter.inter_mem hU (by simpa using neg_mem_nhds_zero G hU)))
      have hqU' : q '' U' ∈ 𝓝 (0 : ℕ → ℝ) :=
        (hq_open U' hU'_open).mem_nhds ⟨0, hU'_zero, q.map_zero⟩
      have hFq : F ∩ q ⁻¹' (q '' U') ∈ ℱ := Filter.inter_mem hF (hℱ_q hqU')
      rcases hℱ_ne.nonempty_of_mem hFq with ⟨x, hxF, u, huU', hqu⟩
      have hmemN : x + (-u) ∈ N := by
        rw [← hq_ker, map_add, map_neg, hqu, add_neg_cancel]
      refine ⟨eN ⟨x + (-u), hmemN⟩, ?_⟩
      change ι (eN ⟨x + (-u), hmemN⟩) ∈ F + U
      have hιeq : ι (eN ⟨x + (-u), hmemN⟩) = x + (-u) := by
        change ((eN.symm (eN ⟨x + (-u), hmemN⟩) : N) : G) = x + (-u)
        simp
      rw [hιeq]
      have hnegu : -u ∈ U := by
        have h1 : u ∈ -U := (interior_subset huU').2
        simpa using h1
      exact Set.add_mem_add hxF hnegu
    have h𝒢_ne : 𝒢.NeBot := by
      rw [Filter.comap_neBot_iff]
      intro A hA
      rcases Filter.mem_add.mp hA with ⟨F, hF, U, hU, hFU⟩
      rcases h𝒢_nonempty F hF U hU with ⟨a, ha⟩
      exact ⟨a, hFU ha⟩
    have h𝒢_cauchy : Cauchy 𝒢 := by
      rw [Metric.cauchy_iff]
      refine ⟨h𝒢_ne, ?_⟩
      intro ε hε
      rcases exists_open_inter_N eN hε with ⟨O, hO_open, hO_zero, hO_bound⟩
      rcases exists_symm_open_triple (hO_open.mem_nhds hO_zero) with
        ⟨U, hU_open, hU_zero, hU_symm, hU_triple⟩
      rcases hℱ_cauchy U (hU_open.mem_nhds hU_zero) with ⟨F, hF, hF_diff⟩
      refine ⟨ι ⁻¹' (F + U), preimage_mem_comap (Filter.add_mem_add hF (hU_open.mem_nhds hU_zero)), ?_⟩
      intro a ha b hb
      rcases Set.mem_add.mp ha with ⟨x₁, hx₁, u₁, hu₁, h₁⟩
      rcases Set.mem_add.mp hb with ⟨x₂, hx₂, u₂, hu₂, h₂⟩
      rw [Real.dist_eq]
      have hO_mem : ι (a - b) ∈ O := by
        have hsub : ι (a - b) = (x₁ - x₂) + u₁ + (-u₂) := by
          rw [map_sub, ← h₁, ← h₂]; abel
        rw [hsub]
        exact hU_triple (x₁ - x₂) (hF_diff x₁ hx₁ x₂ hx₂) u₁ hu₁ (-u₂) (hU_symm u₂ hu₂)
      have hbd := hO_bound (ι (a - b)) hO_mem (hι_mem (a - b))
      rwa [heN_ι] at hbd
    rcases CompleteSpace.complete h𝒢_cauchy with ⟨a₀, ha₀⟩
    have hℱ_tendsto : ℱ ≤ 𝓝 (ι a₀) := by
      intro W hW
      have hW0 : (fun x : G => x + ι a₀) ⁻¹' W ∈ 𝓝 (0 : G) := by
        apply (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
        simpa using hW
      rcases exists_symm_open_triple hW0 with ⟨U, hU_open, hU_zero, hU_symm, hU_triple⟩
      have hU_nhds : U ∈ 𝓝 (0 : G) := hU_open.mem_nhds hU_zero
      have ha₀_pre : (fun a : ℝ => ι a - ι a₀) ⁻¹' U ∈ 𝓝 a₀ := by
        apply (hι_cont.sub continuous_const).continuousAt.preimage_mem_nhds
        simpa using hU_nhds
      have hmem𝒢 : (fun a : ℝ => ι a - ι a₀) ⁻¹' U ∈ 𝒢 := ha₀ ha₀_pre
      rcases Filter.mem_comap.mp hmem𝒢 with ⟨A, hA, hA_sub⟩
      rcases Filter.mem_add.mp hA with ⟨F₂, hF₂, U₂, hU₂, hFU₂⟩
      rcases hℱ_cauchy U hU_nhds with ⟨F₁, hF₁, hF₁_diff⟩
      let F : Set G := F₁ ∩ F₂
      let U' : Set G := U ∩ U₂
      have hF_mem : F ∈ ℱ := Filter.inter_mem hF₁ hF₂
      have hU'_mem : U' ∈ 𝓝 (0 : G) := Filter.inter_mem hU_nhds hU₂
      rcases h𝒢_nonempty F hF_mem U' hU'_mem with ⟨a, ha⟩
      rcases Set.mem_add.mp ha with ⟨x₀, hx₀, u₀, hu₀, hιa_eq⟩
      have hιa_close : ι a - ι a₀ ∈ U := by
        apply hA_sub
        exact hFU₂ (Set.add_mem_add hx₀.2 hu₀.2 |> fun h => by rwa [hιa_eq] at h)
      refine Filter.mem_of_superset hF_mem ?_
      intro x hx
      have hdiff : x - ι a₀ ∈ (fun z : G => z + ι a₀) ⁻¹' W := by
        have hdecomp : x - ι a₀ = (x - x₀) + (ι a - ι a₀) + (-u₀) := by
          rw [← hιa_eq]; abel
        rw [hdecomp]
        exact hU_triple (x - x₀) (hF₁_diff x hx.1 x₀ hx₀.1) (ι a - ι a₀) hιa_close
          (-u₀) (hU_symm u₀ hu₀.1)
      simpa [sub_add_cancel] using hdiff
    refine ⟨ι a₀ + g, ?_⟩
    have hadd : Tendsto (fun z : G => z + g) ℱ (𝓝 (ι a₀ + g)) :=
      (continuous_id.add continuous_const).continuousAt.tendsto.mono_left hℱ_tendsto
    simpa [ℱ, Function.comp_def, sub_add_cancel] using hadd
  let sFun : ℝ → G := di.extend s₀
  have hs_cont : Continuous sFun := di.continuous_extend hconv
  have hs_rat : ∀ r : ℚ, sFun (r : ℝ) = s₀ r := di.extend_eq hs₀_cont
  have hdense : DenseRange (Rat.cast : ℚ → ℝ) := di.dense
  have hs_add_rat_left : ∀ (r : ℚ) (y : ℝ), sFun ((r : ℝ) + y) = sFun (r : ℝ) + sFun y := by
    intro r
    have heq : (fun y : ℝ => sFun ((r : ℝ) + y)) = (fun y : ℝ => sFun (r : ℝ) + sFun y) := by
      apply DenseRange.equalizer hdense
      · exact hs_cont.comp (continuous_const.add continuous_id)
      · exact continuous_const.add hs_cont
      · funext q'
        dsimp
        rw [← Rat.cast_add, hs_rat, hs_rat, hs_rat, map_add]
    exact congrFun heq
  have hs_add : ∀ x y : ℝ, sFun (x + y) = sFun x + sFun y := by
    intro x y
    have heq : (fun z : ℝ => sFun (z + y)) = (fun z : ℝ => sFun z + sFun y) := by
      apply DenseRange.equalizer hdense
      · exact hs_cont.comp (continuous_id.add continuous_const)
      · exact hs_cont.add continuous_const
      · funext r
        exact hs_add_rat_left r y
    exact congrFun heq x
  have hs_q : ∀ t : ℝ, q (sFun t) = Pi.single i t := by
    have heq : (fun t : ℝ => q (sFun t)) = (fun t : ℝ => Pi.single (M := fun _ : ℕ => ℝ) i t) := by
      apply DenseRange.equalizer hdense (hq_cont.comp hs_cont) (continuous_single_coord i)
      funext r
      dsimp
      rw [hs_rat, hs₀_q]
    exact congrFun heq
  exact ⟨AddMonoidHom.mk' sFun hs_add, hs_cont, hs_q⟩

end CoordinateSection

section Splitting

private def prodSeqEquiv : (ℝ × (ℕ → ℝ)) ≃ₜ+ (ℕ → ℝ) where
  toFun p k := match k with
    | 0 => p.1
    | m + 1 => p.2 m
  invFun f := (f 0, fun m => f (m + 1))
  left_inv p := by
    cases p
    rfl
  right_inv f := by
    ext k
    cases k <;> rfl
  map_add' p₁ p₂ := by
    ext k
    cases k <;> rfl
  continuous_toFun := by
    refine continuous_pi fun k => ?_
    cases k with
    | zero => exact continuous_fst
    | succ m => exact (continuous_apply m).comp continuous_snd
  continuous_invFun := by
    refine Continuous.prodMk (continuous_apply 0) ?_
    exact continuous_pi fun m => continuous_apply (m + 1)

private def splitOfSection
    {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    (N : AddSubgroup G) (eN : N ≃ₜ+ ℝ)
    (q : G →+ (ℕ → ℝ)) (hq_cont : Continuous q)
    (hq_ker : ∀ x : G, q x = 0 ↔ x ∈ N)
    (s : (ℕ → ℝ) →+ G) (hs_cont : Continuous s)
    (hs_sec : ∀ y : ℕ → ℝ, q (s y) = y) :
    G ≃ₜ+ (ℝ × (ℕ → ℝ)) where
  toFun g := (eN ⟨g - s (q g), by rw [← hq_ker, map_sub, hs_sec, sub_self]⟩, q g)
  invFun p := ((eN.symm p.1 : N) : G) + s p.2
  left_inv g := by
    change ((eN.symm (eN ⟨g - s (q g), _⟩) : N) : G) + s (q g) = g
    simp
  right_inv p := by
    rcases p with ⟨r, y⟩
    have hq_inv : q (((eN.symm r : N) : G) + s y) = y := by
      rw [map_add, (hq_ker _).mpr (eN.symm r).2, hs_sec, zero_add]
    apply Prod.ext
    · dsimp
      have heq : (⟨((eN.symm r : N) : G) + s y - s (q (((eN.symm r : N) : G) + s y)),
          by rw [← hq_ker, map_sub, hs_sec, sub_self]⟩ : N) = eN.symm r := by
        apply Subtype.ext
        change ((eN.symm r : N) : G) + s y - s (q (((eN.symm r : N) : G) + s y)) = ((eN.symm r : N) : G)
        rw [hq_inv]
        abel
      rw [heq, eN.apply_symm_apply]
    · exact hq_inv
  map_add' g₁ g₂ := by
    apply Prod.ext
    · dsimp
      rw [← map_add]
      congr 1
      apply Subtype.ext
      change (g₁ + g₂) - s (q (g₁ + g₂)) = (g₁ - s (q g₁)) + (g₂ - s (q g₂))
      rw [map_add, map_add]
      abel
    · exact map_add q g₁ g₂
  continuous_toFun := by
    refine Continuous.prodMk ?_ hq_cont
    exact eN.continuous.comp
      ((continuous_id.sub (hs_cont.comp hq_cont)).subtype_mk _)
  continuous_invFun :=
    (continuous_subtype_val.comp (eN.symm.continuous.comp continuous_fst)).add
      (hs_cont.comp continuous_snd)

end Splitting

end MO257327

theorem OMA.solution : type_of% @OMA.S_mo_257327.main := by
  intro G _ _ _ _ N _ ⟨eN⟩ ⟨eQ⟩
  let q : G →+ (ℕ → ℝ) := eQ.toAddEquiv.toAddMonoidHom.comp (QuotientAddGroup.mk' N)
  have hq_cont : Continuous q := eQ.continuous.comp QuotientAddGroup.continuous_mk
  have hq_open : IsOpenMap q := eQ.isOpenMap.comp QuotientAddGroup.isOpenMap_coe
  have hq_surj : Function.Surjective q := eQ.surjective.comp QuotientAddGroup.mk_surjective
  have hq_ker : ∀ x : G, q x = 0 ↔ x ∈ N := by
    intro x
    change eQ (QuotientAddGroup.mk x) = 0 ↔ x ∈ N
    rw [map_eq_zero_iff eQ eQ.injective]
    exact QuotientAddGroup.eq_zero_iff x
  rcases MO257327.exists_tail_section N eN q hq_open hq_ker with ⟨n, sTail, hsTail_cont, hsTail_q⟩
  have hcoord : ∀ i : Fin n, ∃ s : ℝ →+ G, Continuous s ∧ ∀ t : ℝ, q (s t) = Pi.single i.1 t :=
    fun i => MO257327.exists_coord_section N eN q hq_cont hq_open hq_surj hq_ker i.1
  choose sCoord hsCoord_cont hsCoord_q using hcoord
  let dropN : (ℕ → ℝ) →+ (ℕ → ℝ) :=
    { toFun := fun y k => y (k + n)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hdropN_cont : Continuous dropN := continuous_pi fun k => continuous_apply (k + n)
  let s : (ℕ → ℝ) →+ G :=
    (∑ i : Fin n, (sCoord i).comp (Pi.evalAddMonoidHom (fun _ : ℕ => ℝ) i.1)) +
      sTail.comp dropN
  have hs_cont : Continuous s := by
    have hsum_cont : Continuous (fun y : ℕ → ℝ => ∑ i : Fin n, sCoord i (y i.1)) :=
      continuous_finsetSum _ fun i _ => (hsCoord_cont i).comp (continuous_apply i.1)
    have hfun : (s : (ℕ → ℝ) → G) =
        fun y => (∑ i : Fin n, sCoord i (y i.1)) + sTail (dropN y) := by
      funext y
      simp [s]
    rw [hfun]
    exact hsum_cont.add (hsTail_cont.comp hdropN_cont)
  have hs_sec : ∀ y : ℕ → ℝ, q (s y) = y := by
    intro y
    have hsy : s y = (∑ i : Fin n, sCoord i (y i.1)) + sTail (dropN y) := by
      simp [s]
    rw [hsy, map_add, map_sum, hsTail_q]
    ext k
    simp only [Pi.add_apply, Finset.sum_apply, hsCoord_q]
    change (∑ i : Fin n, Pi.single (M := fun _ : ℕ => ℝ) i.1 (y i.1) k) +
      (if k < n then 0 else y (k - n + n)) = y k
    by_cases hk : k < n
    · simp only [hk, ↓reduceIte, add_zero]
      rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin n)]
      · simp
      · intro j _ hjk
        have hne : k ≠ j.1 := fun h => hjk (Fin.ext h.symm)
        simp [Pi.single_eq_of_ne hne]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    · simp only [hk, ↓reduceIte, Nat.sub_add_cancel (Nat.le_of_not_lt hk)]
      have hsum0 : (∑ i : Fin n, Pi.single (M := fun _ : ℕ => ℝ) i.1 (y i.1) k) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have hne : k ≠ i.1 := by omega
        simp [Pi.single_eq_of_ne hne]
      rw [hsum0, zero_add]
  exact ⟨(MO257327.splitOfSection N eN q hq_cont hq_ker s hs_cont hs_sec).trans
    MO257327.prodSeqEquiv⟩
