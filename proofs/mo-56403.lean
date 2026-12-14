import OMAStatements.S_mo_56403

namespace OMA.P_mo_56403

open OMA.S_mo_56403

section GeneralCriterion

private lemma deriv_eq_zero_on_adjoin {k B M : Type} [CommRing k] [CommRing B] [Algebra k B]
    [AddCommGroup M] [Module k M] [Module B M] [IsScalarTower k B M]
    (d : Derivation k B M) {s : Set B} (hs : ∀ x ∈ s, d x = 0) :
    ∀ p ∈ Algebra.adjoin k s, d p = 0 := by
  intro p hp
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hp
  · intro x hx; exact hs x hx
  · intro r; exact d.map_algebraMap r
  · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
  · intro x y _ _ hx hy; rw [d.leibniz, hx, hy, smul_zero, smul_zero, add_zero]

private lemma deriv_mem_pow_smul {k B M : Type} [CommRing k] [CommRing B] [Algebra k B]
    [AddCommGroup M] [Module k M] [Module B M] [IsScalarTower k B M]
    (d : Derivation k B M) (I : Ideal B) :
    ∀ (r : ℕ) (g : B), g ∈ I ^ (r + 1) → d g ∈ (I ^ r) • (⊤ : Submodule B M)
  | 0, _, _ => by
    rw [pow_zero, Ideal.one_eq_top]
    have htop : (⊤ : Ideal B) • (⊤ : Submodule B M) = ⊤ := by
      rw [eq_top_iff]
      intro m _
      rw [← one_smul B m]
      exact Submodule.smul_mem_smul Submodule.mem_top Submodule.mem_top
    rw [htop]
    exact Submodule.mem_top
  | r + 1, g, hg => by
    rw [pow_succ] at hg
    refine Submodule.mul_induction_on hg ?_ ?_
    · intro a ha b hb
      rw [d.leibniz]
      refine Submodule.add_mem _ ?_ ?_
      · exact Submodule.smul_mem_smul ha Submodule.mem_top
      · have hda : d a ∈ (I ^ r) • (⊤ : Submodule B M) := deriv_mem_pow_smul d I r a ha
        have hmem : b • d a ∈ I • ((I ^ r) • (⊤ : Submodule B M)) :=
          Submodule.smul_mem_smul hb hda
        rwa [← mul_smul, mul_comm, ← pow_succ] at hmem
    · intro x y hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy

private theorem part1_vanishing {k B : Type} [CommRing k] [CommRing B] [Algebra k B]
    [IsNoetherianRing B] (n : ℕ) (x : Fin n → B)
    (hgen : ∀ m : Ideal B, m.IsMaximal → ∀ r : ℕ, ∀ f : B,
      ∃ p ∈ Algebra.adjoin k (Set.range x), f - p ∈ m ^ r)
    {M : Type} [AddCommGroup M] [Module k M] [Module B M] [IsScalarTower k B M]
    [Module.Finite B M] (d₂ : Derivation k B M) (hx : ∀ i : Fin n, d₂ (x i) = 0) :
    (∀ m : Ideal B, m.IsMaximal → ∀ r : ℕ, ∀ f : B,
      d₂ f ∈ (m ^ r) • (⊤ : Submodule B M)) ∧ d₂ = 0 := by
  have hmem : ∀ m : Ideal B, m.IsMaximal → ∀ r : ℕ, ∀ f : B,
      d₂ f ∈ (m ^ r) • (⊤ : Submodule B M) := by
    intro m hm r f
    obtain ⟨p, hp, hfp⟩ := hgen m hm (r + 1) f
    have hdp : d₂ p = 0 := deriv_eq_zero_on_adjoin d₂ (by
      rintro _ ⟨i, rfl⟩; exact hx i) p hp
    have hsub : d₂ (f - p) = d₂ f := by rw [map_sub, hdp, sub_zero]
    rw [← hsub]
    exact deriv_mem_pow_smul d₂ m r (f - p) hfp
  refine ⟨hmem, ?_⟩
  ext f
  change d₂ f = 0
  let J : Ideal B :=
    { carrier := {a : B | a • d₂ f = 0}
      add_mem' := fun {a b} ha hb => by
        show (a + b) • d₂ f = 0
        rw [add_smul, ha, hb, add_zero]
      zero_mem' := zero_smul B (d₂ f)
      smul_mem' := fun c {a} ha => by
        show (c * a) • d₂ f = 0
        rw [mul_smul, ha, smul_zero] }
  have hJ : J = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J hne
    have hinf : d₂ f ∈ (⨅ r : ℕ, (m ^ r) • (⊤ : Submodule B M)) :=
      (Submodule.mem_iInf _).mpr fun r => hmem m hm r f
    obtain ⟨s, hs⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff m (d₂ f)).mp hinf
    have h1s_mem : 1 - s.1 ∈ J := by
      show (1 - s.1) • d₂ f = 0
      rw [sub_smul, one_smul, hs, sub_self]
    have h1_mem : (1 : B) ∈ m := by
      have := m.add_mem (hJm h1s_mem) s.2
      rwa [sub_add_cancel] at this
    exact hm.ne_top (Ideal.eq_top_of_isUnit_mem m h1_mem isUnit_one)
  have h1 : (1 : B) ∈ J := by rw [hJ]; trivial
  change (1 : B) • d₂ f = 0 at h1
  rwa [one_smul] at h1

private theorem part1_universal {k B : Type} [CommRing k] [CommRing B] [Algebra k B]
    [IsNoetherianRing B] (n : ℕ) (x : Fin n → B)
    (hgen : ∀ m : Ideal B, m.IsMaximal → ∀ r : ℕ, ∀ f : B,
      ∃ p ∈ Algebra.adjoin k (Set.range x), f - p ∈ m ^ r)
    (D : Fin n → Derivation k B B)
    (hD : ∀ i j : Fin n, D i (x j) = if i = j then 1 else 0) :
    ∃ d : Derivation k B (Fin n → B),
      (∀ f i, d f i = D i f) ∧ IsUniversalFiniteDiff k B (Fin n → B) d := by
  let d : Derivation k B (Fin n → B) :=
    { toFun := fun f i => D i f
      map_add' := fun f g => funext fun i => map_add (D i) f g
      map_smul' := fun c f => funext fun i => (D i).map_smul c f
      map_one_eq_zero' := funext fun i => (D i).map_one_eq_zero
      leibniz' := fun f g => funext fun i => (D i).leibniz f g }
  refine ⟨d, fun _ _ => rfl, inferInstance, ?_⟩
  intro M _ _ _ _ _ d'
  let φ : (Fin n → B) →ₗ[B] M :=
    { toFun := fun v => ∑ i : Fin n, v i • d' (x i)
      map_add' := fun v w => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun b v => by
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_smul, Finset.smul_sum] }
  let d₂ : Derivation k B M :=
    { toFun := fun b => d' b - φ (d b)
      map_add' := fun a b => by
        simp only [map_add]
        abel
      map_smul' := fun c a => by
        simp only [RingHom.id_apply, smul_sub]
        rw [d'.map_smul c a, d.map_smul c a]
        have hcomp : φ (c • d a) = c • φ (d a) := by
          rw [← algebraMap_smul B c (d a), map_smul, algebraMap_smul]
        rw [hcomp]
      map_one_eq_zero' := by
        change d' 1 - φ (d 1) = 0
        rw [d'.map_one_eq_zero, d.map_one_eq_zero, map_zero, sub_self]
      leibniz' := fun a b => by
        change d' (a * b) - φ (d (a * b)) = a • (d' b - φ (d b)) + b • (d' a - φ (d a))
        rw [d'.leibniz, d.leibniz, map_add, map_smul, map_smul, smul_sub, smul_sub]
        abel }
  have hd₂x : ∀ j : Fin n, d₂ (x j) = 0 := by
    intro j
    show d' (x j) - ∑ i : Fin n, D i (x j) • d' (x i) = 0
    have hsum : ∑ i : Fin n, D i (x j) • d' (x i) = d' (x j) := by
      rw [Finset.sum_eq_single j]
      · rw [hD j j, if_pos rfl, one_smul]
      · intro i _ hij
        rw [hD i j, if_neg hij, zero_smul]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsum, sub_self]
  have hd₂_zero : d₂ = 0 := (part1_vanishing n x hgen d₂ hd₂x).2
  refine ⟨φ, fun b => ?_, fun ψ hψ => ?_⟩
  · have hb : d₂ b = 0 := congrArg (fun f : Derivation k B M => f b) hd₂_zero
    exact (sub_eq_zero.mp hb).symm
  · refine LinearMap.ext fun v => ?_
    have hv : v = ∑ j : Fin n, v j • d (x j) := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · change v i = v i * D i (x i)
        rw [hD i i, if_pos rfl, mul_one]
      · intro j _ hji
        change v j * D i (x j) = 0
        rw [hD i j, if_neg hji.symm, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hψ (x j)]

end GeneralCriterion

section TateAlgebra

variable {k : Type} [NontriviallyNormedField k] [IsUltrametricDist k]

private lemma tate_ext {f g : TateAlgebra1 k} (h : f.coeff = g.coeff) : f = g := by
  cases f; cases g; cases h; rfl

private lemma ultra_norm_sum_le {ι : Type} (s : Finset ι) (u : ι → k) {M : ℝ}
    (hM : 0 ≤ M) (hu : ∀ i ∈ s, ‖u i‖ ≤ M) : ‖∑ i ∈ s, u i‖ ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hu x (Finset.mem_insert_self _ _))
        (ih fun i hi => hu i (Finset.mem_insert_of_mem hi)))

private lemma ultra_norm_add_eq_left {x y : k} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  apply le_antisymm
  · exact (IsUltrametricDist.norm_add_le_max x y).trans (max_le le_rfl h.le)
  · have h1 : ‖x‖ ≤ max ‖x + y‖ ‖-y‖ := by
      simpa [add_neg_cancel_right] using IsUltrametricDist.norm_add_le_max (x + y) (-y)
    rw [norm_neg] at h1
    rcases le_max_iff.mp h1 with hle | hle
    · exact hle
    · exact absurd hle (not_le_of_gt h)

private lemma tate_exists_max_index (f : TateAlgebra1 k) (hf : f ≠ 0) :
    ∃ d : ℕ, 0 < ‖f.coeff d‖ ∧ (∀ n, ‖f.coeff n‖ ≤ ‖f.coeff d‖) ∧
      (∀ n, d < n → ‖f.coeff n‖ < ‖f.coeff d‖) := by
  have hex : ∃ n₀ : ℕ, f.coeff n₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hf (tate_ext (funext hall))
  obtain ⟨n₀, hn₀⟩ := hex
  have hpos : 0 < ‖f.coeff n₀‖ := norm_pos_iff.mpr hn₀
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp f.tendsto_zero ‖f.coeff n₀‖ hpos
  let N' := max N (n₀ + 1)
  have hne : (Finset.range N').Nonempty := ⟨n₀, Finset.mem_range.mpr (by omega)⟩
  let M := (Finset.range N').sup' hne (fun n => ‖f.coeff n‖)
  obtain ⟨m, hm_mem, hm_eq⟩ := Finset.exists_mem_eq_sup' hne (fun n => ‖f.coeff n‖)
  have hM_ge : ‖f.coeff n₀‖ ≤ M :=
    Finset.le_sup' (fun n => ‖f.coeff n‖) (Finset.mem_range.mpr (by omega))
  have hM_pos : 0 < M := lt_of_lt_of_le hpos hM_ge
  let S := (Finset.range N').filter (fun n => ‖f.coeff n‖ = M)
  have hS_ne : S.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hm_mem, hm_eq.symm⟩⟩
  let d := S.max' hS_ne
  have hd_mem : d ∈ S := Finset.max'_mem S hS_ne
  have hd_eq : ‖f.coeff d‖ = M := (Finset.mem_filter.mp hd_mem).2
  refine ⟨d, by rw [hd_eq]; exact hM_pos, ?_, ?_⟩
  · intro n
    rw [hd_eq]
    by_cases hn : n < N'
    · exact Finset.le_sup' (fun j => ‖f.coeff j‖) (Finset.mem_range.mpr hn)
    · have hlt := hN n (by omega)
      rw [dist_zero_right] at hlt
      exact le_trans hlt.le hM_ge
  · intro n hdn
    rw [hd_eq]
    by_cases hn : n < N'
    · have hle : ‖f.coeff n‖ ≤ M :=
        Finset.le_sup' (fun j => ‖f.coeff j‖) (Finset.mem_range.mpr hn)
      refine lt_of_le_of_ne hle fun heq => ?_
      have hnS : n ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, heq⟩
      have hnd : n ≤ d := Finset.le_max' S n hnS
      omega
    · have hlt := hN n (by omega)
      rw [dist_zero_right] at hlt
      exact lt_of_lt_of_le hlt hM_ge

private noncomputable def weierDeg (f : TateAlgebra1 k) (hf : f ≠ 0) : ℕ :=
  Classical.choose (tate_exists_max_index f hf)

private lemma weierDeg_pos (f : TateAlgebra1 k) (hf : f ≠ 0) :
    0 < ‖f.coeff (weierDeg f hf)‖ :=
  (Classical.choose_spec (tate_exists_max_index f hf)).1

private lemma weierDeg_le (f : TateAlgebra1 k) (hf : f ≠ 0) (n : ℕ) :
    ‖f.coeff n‖ ≤ ‖f.coeff (weierDeg f hf)‖ :=
  (Classical.choose_spec (tate_exists_max_index f hf)).2.1 n

private lemma weierDeg_lt (f : TateAlgebra1 k) (hf : f ≠ 0) {n : ℕ} (hn : weierDeg f hf < n) :
    ‖f.coeff n‖ < ‖f.coeff (weierDeg f hf)‖ :=
  (Classical.choose_spec (tate_exists_max_index f hf)).2.2 n hn

private noncomputable def tateNorm (f : TateAlgebra1 k) : ℝ :=
  @dite _ (f = 0) (Classical.dec _) (fun _ => 0) (fun h => ‖f.coeff (weierDeg f h)‖)

private lemma tateNorm_of_ne_zero {f : TateAlgebra1 k} (hf : f ≠ 0) :
    tateNorm f = ‖f.coeff (weierDeg f hf)‖ := by
  unfold tateNorm
  exact dif_neg hf

private lemma tateNorm_nonneg (f : TateAlgebra1 k) : 0 ≤ tateNorm f := by
  unfold tateNorm
  split_ifs
  · exact le_rfl
  · exact norm_nonneg _

private lemma coeff_norm_le_tateNorm (f : TateAlgebra1 k) (n : ℕ) :
    ‖f.coeff n‖ ≤ tateNorm f := by
  unfold tateNorm
  split_ifs with h
  · subst h; simp; rfl
  · exact weierDeg_le f h n

private lemma tateNorm_le_iff {f : TateAlgebra1 k} {M : ℝ} (hM : 0 ≤ M) :
    tateNorm f ≤ M ↔ ∀ n, ‖f.coeff n‖ ≤ M := by
  constructor
  · intro h n; exact le_trans (coeff_norm_le_tateNorm f n) h
  · intro h
    unfold tateNorm
    split_ifs
    · exact hM
    · exact h _

private lemma tateNorm_zero : tateNorm (0 : TateAlgebra1 k) = 0 := by
  simp [tateNorm]

private lemma tateNorm_add_le (f g : TateAlgebra1 k) :
    tateNorm (f + g) ≤ max (tateNorm f) (tateNorm g) := by
  rw [tateNorm_le_iff (le_max_of_le_left (tateNorm_nonneg f))]
  intro n
  change ‖f.coeff n + g.coeff n‖ ≤ max (tateNorm f) (tateNorm g)
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le_max (coeff_norm_le_tateNorm f n) (coeff_norm_le_tateNorm g n))

private lemma tateNorm_sub_le (f g : TateAlgebra1 k) :
    tateNorm (f - g) ≤ max (tateNorm f) (tateNorm g) := by
  rw [tateNorm_le_iff (le_max_of_le_left (tateNorm_nonneg f))]
  intro n
  change ‖f.coeff n - g.coeff n‖ ≤ max (tateNorm f) (tateNorm g)
  rw [sub_eq_add_neg]
  calc ‖f.coeff n + -g.coeff n‖
      ≤ max ‖f.coeff n‖ ‖-g.coeff n‖ := IsUltrametricDist.norm_add_le_max _ _
    _ = max ‖f.coeff n‖ ‖g.coeff n‖ := by rw [norm_neg]
    _ ≤ max (tateNorm f) (tateNorm g) :=
        max_le_max (coeff_norm_le_tateNorm f n) (coeff_norm_le_tateNorm g n)

private lemma tateNorm_mul_le (f g : TateAlgebra1 k) :
    tateNorm (f * g) ≤ tateNorm f * tateNorm g := by
  rw [tateNorm_le_iff (mul_nonneg (tateNorm_nonneg f) (tateNorm_nonneg g))]
  intro n
  change ‖∑ i ∈ Finset.range (n + 1), f.coeff i * g.coeff (n - i)‖ ≤ tateNorm f * tateNorm g
  refine ultra_norm_sum_le _ _ (mul_nonneg (tateNorm_nonneg f) (tateNorm_nonneg g)) fun i _ => ?_
  rw [norm_mul]
  exact mul_le_mul (coeff_norm_le_tateNorm f i) (coeff_norm_le_tateNorm g (n - i))
    (norm_nonneg _) (tateNorm_nonneg f)

private lemma tateNorm_smul (c : k) (f : TateAlgebra1 k) :
    tateNorm (c • f) = ‖c‖ * tateNorm f := by
  by_cases hc : c = 0
  · subst hc; simp [tateNorm_zero]
  · by_cases hf : f = 0
    · subst hf; simp [tateNorm_zero]
    · apply le_antisymm
      · rw [tateNorm_le_iff (mul_nonneg (norm_nonneg c) (tateNorm_nonneg f))]
        intro n
        change ‖c * f.coeff n‖ ≤ ‖c‖ * tateNorm f
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (coeff_norm_le_tateNorm f n) (norm_nonneg c)
      · have hle := coeff_norm_le_tateNorm (c • f) (weierDeg f hf)
        change ‖c * f.coeff (weierDeg f hf)‖ ≤ tateNorm (c • f) at hle
        rw [norm_mul] at hle
        have hfn : tateNorm f = ‖f.coeff (weierDeg f hf)‖ := tateNorm_of_ne_zero hf
        rwa [hfn]

private lemma tate_mul_ne_zero {f g : TateAlgebra1 k} (hf : f ≠ 0) (hg : g ≠ 0) :
    f * g ≠ 0 := by
  let df := weierDeg f hf
  let dg := weierDeg g hg
  have hpos : 0 < ‖f.coeff df * g.coeff dg‖ := by
    rw [norm_mul]
    exact mul_pos (weierDeg_pos f hf) (weierDeg_pos g hg)
  have hmem : df ∈ Finset.range (df + dg + 1) := Finset.mem_range.mpr (by omega)
  have hsplit : (f * g).coeff (df + dg) =
      f.coeff df * g.coeff dg +
        ∑ i ∈ (Finset.range (df + dg + 1)).erase df, f.coeff i * g.coeff (df + dg - i) := by
    change ∑ i ∈ Finset.range (df + dg + 1), f.coeff i * g.coeff (df + dg - i) = _
    rw [← Finset.add_sum_erase _ _ hmem, Nat.add_sub_cancel_left]
  have hrest : ‖∑ i ∈ (Finset.range (df + dg + 1)).erase df,
      f.coeff i * g.coeff (df + dg - i)‖ < ‖f.coeff df * g.coeff dg‖ := by
    have hlt_each : ∀ i ∈ (Finset.range (df + dg + 1)).erase df,
        ‖f.coeff i * g.coeff (df + dg - i)‖ < ‖f.coeff df * g.coeff dg‖ := by
      intro i hi
      have hne : i ≠ df := (Finset.mem_erase.mp hi).1
      rw [norm_mul, norm_mul]
      by_cases hgt : df < i
      · calc ‖f.coeff i‖ * ‖g.coeff (df + dg - i)‖
            ≤ ‖f.coeff i‖ * ‖g.coeff dg‖ :=
              mul_le_mul_of_nonneg_left (weierDeg_le g hg _) (norm_nonneg _)
          _ < ‖f.coeff df‖ * ‖g.coeff dg‖ :=
              mul_lt_mul_of_pos_right (weierDeg_lt f hf hgt) (weierDeg_pos g hg)
      · have hgt2 : dg < df + dg - i := by omega
        calc ‖f.coeff i‖ * ‖g.coeff (df + dg - i)‖
            ≤ ‖f.coeff df‖ * ‖g.coeff (df + dg - i)‖ :=
              mul_le_mul_of_nonneg_right (weierDeg_le f hf i) (norm_nonneg _)
          _ < ‖f.coeff df‖ * ‖g.coeff dg‖ :=
              mul_lt_mul_of_pos_left (weierDeg_lt g hg hgt2) (weierDeg_pos f hf)
    have hsum_lt : ∀ s : Finset ℕ,
        (∀ i ∈ s, ‖f.coeff i * g.coeff (df + dg - i)‖ < ‖f.coeff df * g.coeff dg‖) →
        ‖∑ i ∈ s, f.coeff i * g.coeff (df + dg - i)‖ < ‖f.coeff df * g.coeff dg‖ := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simpa using hpos
      | @insert x s hx ih =>
        intro hlt
        rw [Finset.sum_insert hx]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
          (max_lt (hlt x (Finset.mem_insert_self _ _))
            (ih fun i hi => hlt i (Finset.mem_insert_of_mem hi)))
    exact hsum_lt _ hlt_each
  have hnorm : ‖(f * g).coeff (df + dg)‖ = ‖f.coeff df * g.coeff dg‖ := by
    rw [hsplit]
    exact ultra_norm_add_eq_left hrest
  intro hzero
  rw [hzero] at hnorm
  have h0 : (0 : TateAlgebra1 k).coeff (df + dg) = 0 := rfl
  rw [h0, norm_zero] at hnorm
  linarith

private lemma tate_pow_ne_zero {g : TateAlgebra1 k} (hg : g ≠ 0) : ∀ r : ℕ, g ^ r ≠ 0
  | 0 => by
    intro h
    have h0 := congrArg (fun u : TateAlgebra1 k => u.coeff 0) h
    change (1 : k) = 0 at h0
    exact one_ne_zero h0
  | r + 1 => by
    rw [pow_succ]
    exact tate_mul_ne_zero (tate_pow_ne_zero hg r) hg

private lemma tateX_pow_coeff (m n : ℕ) :
    ((tateX k) ^ m).coeff n = if n = m then 1 else 0 := by
  induction m generalizing n with
  | zero =>
    rw [pow_zero]; rfl
  | succ m ih =>
    rw [pow_succ]
    change ∑ i ∈ Finset.range (n + 1), ((tateX k) ^ m).coeff i * (tateX k).coeff (n - i) = _
    simp_rw [ih]
    change ∑ i ∈ Finset.range (n + 1), (if i = m then (1 : k) else 0) *
      (if n - i = 1 then 1 else 0) = if n = m + 1 then 1 else 0
    by_cases hnm : m < n + 1
    · rw [Finset.sum_eq_single m]
      · by_cases heq : n = m + 1
        · subst heq; simp
        · have hne : n - m ≠ 1 := by omega
          simp [heq, hne]
      · intro i _ him; simp [him]
      · intro hm; exact absurd (Finset.mem_range.mpr hnm) hm
    · have hne : n ≠ m + 1 := by omega
      rw [if_neg hne]
      refine Finset.sum_eq_zero fun i hi => ?_
      have him : i ≠ m := by have := Finset.mem_range.mp hi; omega
      simp [him]

private def polyToTate (c : ℕ → k) (N : ℕ) : TateAlgebra1 k :=
  ⟨fun n => if n < N then c n else 0,
    tendsto_atTop_of_eventually_const (i₀ := N) fun _ hn => if_neg (by omega)⟩

private lemma polyToTate_eq_sum (c : ℕ → k) (N : ℕ) :
    polyToTate c N = ∑ i ∈ Finset.range N, (c i) • (tateX k) ^ i := by
  refine tate_ext <| funext fun n => ?_
  have hsum_coeff : ∀ s : Finset ℕ, (∑ i ∈ s, (c i) • (tateX k) ^ i).coeff n =
      ∑ i ∈ s, c i * ((tateX k) ^ i).coeff n := by
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg (c a * ((tateX k) ^ a).coeff n + ·) ih
  rw [hsum_coeff]
  simp_rw [tateX_pow_coeff]
  change (if n < N then c n else 0) = ∑ i ∈ Finset.range N, c i * if n = i then 1 else 0
  by_cases hn : n < N
  · rw [if_pos hn, Finset.sum_eq_single n]
    · simp
    · intro i _ hin; simp [Ne.symm hin]
    · intro h; exact absurd (Finset.mem_range.mpr hn) h
  · rw [if_neg hn]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    have hni : n ≠ i := by have := Finset.mem_range.mp hi; omega
    simp [hni]

private lemma polyToTate_mem_adjoin (c : ℕ → k) (N : ℕ) :
    polyToTate c N ∈ Algebra.adjoin k ({tateX k} : Set (TateAlgebra1 k)) := by
  rw [polyToTate_eq_sum]
  refine Subalgebra.sum_mem _ fun i _ => ?_
  refine Subalgebra.smul_mem _ ?_ _
  exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) i

private lemma poly_div_norm (P : TateAlgebra1 k) (d : ℕ)
    (hPd : P.coeff d = 1) (hPle : ∀ i, ‖P.coeff i‖ ≤ 1) (hPgt : ∀ i, d < i → P.coeff i = 0) :
    ∀ (N : ℕ) (F : TateAlgebra1 k), (∀ i, N ≤ i → F.coeff i = 0) →
      ∃ Q R : TateAlgebra1 k, F = Q * P + R ∧ (∀ i, d ≤ i → R.coeff i = 0) ∧
        tateNorm Q ≤ tateNorm F ∧ tateNorm R ≤ tateNorm F := by
  intro N
  induction N with
  | zero =>
    intro F hF
    have hF0 : F = 0 := tate_ext <| funext fun i => hF i (Nat.zero_le i)
    refine ⟨0, 0, by simp [hF0], fun _ _ => rfl, by rw [tateNorm_zero]; exact tateNorm_nonneg F, by rw [tateNorm_zero]; exact tateNorm_nonneg F⟩
  | succ m ih =>
    intro F hF
    by_cases hmd : m < d
    · refine ⟨0, F, by simp, fun i hi => hF i (by omega),
        by rw [tateNorm_zero]; exact tateNorm_nonneg F, le_rfl⟩
    · let a := F.coeff m
      let Q₁ : TateAlgebra1 k := a • (tateX k) ^ (m - d)
      let F' : TateAlgebra1 k := F - Q₁ * P
      have hQ₁_norm : tateNorm Q₁ ≤ tateNorm F := by
        rw [tateNorm_smul]
        have hX_norm : tateNorm ((tateX k) ^ (m - d)) ≤ 1 := by
          rw [tateNorm_le_iff zero_le_one]
          intro i
          rw [tateX_pow_coeff]
          split_ifs <;> simp
        calc ‖a‖ * tateNorm ((tateX k) ^ (m - d))
            ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hX_norm (norm_nonneg a)
          _ = ‖a‖ := mul_one _
          _ ≤ tateNorm F := coeff_norm_le_tateNorm F m
      have hP_norm : tateNorm P ≤ 1 := (tateNorm_le_iff zero_le_one).mpr hPle
      have hQ₁P_norm : tateNorm (Q₁ * P) ≤ tateNorm F := by
        calc tateNorm (Q₁ * P) ≤ tateNorm Q₁ * tateNorm P := tateNorm_mul_le Q₁ P
          _ ≤ tateNorm F * 1 := mul_le_mul hQ₁_norm hP_norm (tateNorm_nonneg P) (tateNorm_nonneg F)
          _ = tateNorm F := mul_one _
      have hF'_norm : tateNorm F' ≤ tateNorm F :=
        (tateNorm_sub_le F (Q₁ * P)).trans (max_le le_rfl hQ₁P_norm)
      have hQ₁P_coeff : ∀ i, (Q₁ * P).coeff i = if m - d ≤ i then a * P.coeff (i - (m - d)) else 0 := by
        intro i
        change ∑ j ∈ Finset.range (i + 1), (a * ((tateX k) ^ (m - d)).coeff j) * P.coeff (i - j) = _
        simp_rw [tateX_pow_coeff]
        by_cases hi : m - d ≤ i
        · rw [if_pos hi, Finset.sum_eq_single (m - d)]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        · rw [if_neg hi]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hne : j ≠ m - d := by have := Finset.mem_range.mp hj; omega
          simp [hne]
      have hF'_van : ∀ i, m ≤ i → F'.coeff i = 0 := by
        intro i hi
        change F.coeff i - (Q₁ * P).coeff i = 0
        rw [hQ₁P_coeff, if_pos (by omega)]
        by_cases him : i = m
        · subst him
          have hsub : i - (i - d) = d := by omega
          rw [hsub, hPd, mul_one, sub_self]
        · have hgt : d < i - (m - d) := by omega
          rw [hPgt _ hgt, mul_zero, hF i (by omega), sub_self]
      obtain ⟨Q', R, hEq, hR_van, hQ'_norm, hR_norm⟩ := ih F' hF'_van
      refine ⟨Q₁ + Q', R, ?_, hR_van, ?_, le_trans hR_norm hF'_norm⟩
      · calc F = Q₁ * P + F' := by simp [F']
          _ = Q₁ * P + (Q' * P + R) := by rw [hEq]
          _ = (Q₁ + Q') * P + R := by ring
      · exact (tateNorm_add_le Q₁ Q').trans (max_le hQ₁_norm (le_trans hQ'_norm hF'_norm))

private theorem weierstrass_division [CompleteSpace k] (g : TateAlgebra1 k) (hg : g ≠ 0) (f : TateAlgebra1 k) :
    ∃ (q r : TateAlgebra1 k), f = q * g + r ∧
      (∀ i, weierDeg g hg ≤ i → r.coeff i = 0) := by
  let d := weierDeg g hg
  have hgd_ne : g.coeff d ≠ 0 := norm_pos_iff.mp (weierDeg_pos g hg)
  let c := (g.coeff d)⁻¹
  let g₁ : TateAlgebra1 k := c • g
  have hg₁_d : g₁.coeff d = 1 := by
    change (g.coeff d)⁻¹ * g.coeff d = 1
    exact inv_mul_cancel₀ hgd_ne
  have hg₁_le : ∀ i, ‖g₁.coeff i‖ ≤ 1 := by
    intro i
    change ‖(g.coeff d)⁻¹ * g.coeff i‖ ≤ 1
    rw [norm_mul, norm_inv]
    have hpos : 0 < ‖g.coeff d‖ := weierDeg_pos g hg
    rw [inv_mul_le_iff₀ hpos, mul_one]
    exact weierDeg_le g hg i
  have hg₁_lt : ∀ i, d < i → ‖g₁.coeff i‖ < 1 := by
    intro i hi
    change ‖(g.coeff d)⁻¹ * g.coeff i‖ < 1
    rw [norm_mul, norm_inv]
    have hpos : 0 < ‖g.coeff d‖ := weierDeg_pos g hg
    rw [inv_mul_lt_iff₀ hpos, mul_one]
    exact weierDeg_lt g hg hi
  let P : TateAlgebra1 k := polyToTate g₁.coeff (d + 1)
  let η : TateAlgebra1 k := g₁ - P
  have hPd : P.coeff d = 1 := by
    change (if d < d + 1 then g₁.coeff d else 0) = 1
    rw [if_pos (Nat.lt_succ_self d), hg₁_d]
  have hPle : ∀ i, ‖P.coeff i‖ ≤ 1 := by
    intro i
    change ‖if i < d + 1 then g₁.coeff i else 0‖ ≤ 1
    split_ifs
    · exact hg₁_le i
    · simp
  have hPgt : ∀ i, d < i → P.coeff i = 0 := by
    intro i hi
    change (if i < d + 1 then g₁.coeff i else 0) = 0
    rw [if_neg (by omega)]
  have hη_lt : tateNorm η < 1 := by
    by_cases hη0 : η = 0
    · rw [hη0, tateNorm_zero]; exact zero_lt_one
    · have hEq : tateNorm η = ‖η.coeff (weierDeg η hη0)‖ := tateNorm_of_ne_zero hη0
      rw [hEq]
      have hpos := weierDeg_pos η hη0
      have hgt : d < weierDeg η hη0 := by
        by_contra hle
        have hlt : weierDeg η hη0 < d + 1 := by omega
        have h0 : η.coeff (weierDeg η hη0) = 0 := by
          change g₁.coeff (weierDeg η hη0) - (if weierDeg η hη0 < d + 1 then g₁.coeff (weierDeg η hη0) else 0) = 0
          rw [if_pos hlt, sub_self]
        rw [h0, norm_zero] at hpos
        exact lt_irrefl 0 hpos
      have hη_coeff : η.coeff (weierDeg η hη0) = g₁.coeff (weierDeg η hη0) := by
        change g₁.coeff (weierDeg η hη0) - (if weierDeg η hη0 < d + 1 then g₁.coeff (weierDeg η hη0) else 0) = _
        rw [if_neg (by omega), sub_zero]
      rw [hη_coeff]
      exact hg₁_lt _ hgt
  let ρ : ℝ := max (1 / 2) (tateNorm η)
  have hρ_pos : 0 < ρ := lt_max_of_lt_left (by norm_num)
  have hρ_lt : ρ < 1 := max_lt (by norm_num) hη_lt
  have hη_le_ρ : tateNorm η ≤ ρ := le_max_right _ _
  have hstep : ∀ u : TateAlgebra1 k, ∃ q r : TateAlgebra1 k,
      (∀ i, d ≤ i → r.coeff i = 0) ∧
      tateNorm q ≤ tateNorm u ∧ tateNorm r ≤ tateNorm u ∧
      tateNorm (u - (q * g₁ + r)) ≤ ρ * tateNorm u := by
    intro u
    by_cases hu0 : u = 0
    · refine ⟨0, 0, fun _ _ => rfl, by rw [tateNorm_zero]; exact tateNorm_nonneg u, by rw [tateNorm_zero]; exact tateNorm_nonneg u, ?_⟩
      simp [hu0, tateNorm_zero]
    · have hu_pos : 0 < tateNorm u := by
        rw [tateNorm_of_ne_zero hu0]
        exact weierDeg_pos u hu0
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp u.tendsto_zero (ρ * tateNorm u) (mul_pos hρ_pos hu_pos)
      let uT := polyToTate u.coeff N
      have huT_van : ∀ i, N ≤ i → uT.coeff i = 0 := fun i hi => if_neg (by omega)
      have huT_norm : tateNorm uT ≤ tateNorm u := by
        rw [tateNorm_le_iff (tateNorm_nonneg u)]
        intro i
        change ‖if i < N then u.coeff i else 0‖ ≤ tateNorm u
        split_ifs
        · exact coeff_norm_le_tateNorm u i
        · simp [tateNorm_nonneg]
      have htail_norm : tateNorm (u - uT) ≤ ρ * tateNorm u := by
        rw [tateNorm_le_iff (mul_nonneg hρ_pos.le (tateNorm_nonneg u))]
        intro i
        change ‖u.coeff i - (if i < N then u.coeff i else 0)‖ ≤ ρ * tateNorm u
        split_ifs with hi
        · simp [mul_nonneg hρ_pos.le (tateNorm_nonneg u)]
        · rw [sub_zero]
          have := hN i (by omega)
          rw [dist_zero_right] at this
          exact this.le
      obtain ⟨q, r, hdiv, hr_van, hq_norm, hr_norm⟩ := poly_div_norm P d hPd hPle hPgt N uT huT_van
      have hq_u : tateNorm q ≤ tateNorm u := le_trans hq_norm huT_norm
      have hr_u : tateNorm r ≤ tateNorm u := le_trans hr_norm huT_norm
      have hrem_eq : u - (q * g₁ + r) = (u - uT) - q * η := by
        have hg₁_eq : g₁ = P + η := by simp [η]
        rw [hg₁_eq, mul_add]
        calc u - (q * P + q * η + r) = u - ((q * P + r) + q * η) := by ring
          _ = u - (uT + q * η) := by rw [← hdiv]
          _ = (u - uT) - q * η := by ring
      refine ⟨q, r, hr_van, hq_u, hr_u, ?_⟩
      rw [hrem_eq]
      refine (tateNorm_sub_le _ _).trans (max_le htail_norm ?_)
      calc tateNorm (q * η) ≤ tateNorm q * tateNorm η := tateNorm_mul_le q η
        _ ≤ tateNorm u * ρ := mul_le_mul hq_u hη_le_ρ (tateNorm_nonneg η) (tateNorm_nonneg u)
        _ = ρ * tateNorm u := mul_comm _ _
  choose stepQ stepR hstepR_van hstepQ_norm hstepR_norm hstep_rem using hstep
  let seqU : ℕ → TateAlgebra1 k := fun m => Nat.recOn m f (fun _ u => u - (stepQ u * g₁ + stepR u))
  have hseqU_norm : ∀ m, tateNorm (seqU m) ≤ ρ ^ m * tateNorm f := by
    intro m
    induction m with
    | zero => simp [seqU]
    | succ m ih =>
      calc tateNorm (seqU (m + 1)) ≤ ρ * tateNorm (seqU m) := hstep_rem (seqU m)
        _ ≤ ρ * (ρ ^ m * tateNorm f) := mul_le_mul_of_nonneg_left ih hρ_pos.le
        _ = ρ ^ (m + 1) * tateNorm f := by rw [pow_succ]; ring
  let qm : ℕ → TateAlgebra1 k := fun m => stepQ (seqU m)
  let rm : ℕ → TateAlgebra1 k := fun m => stepR (seqU m)
  have hqm_norm : ∀ m, tateNorm (qm m) ≤ ρ ^ m * tateNorm f :=
    fun m => le_trans (hstepQ_norm (seqU m)) (hseqU_norm m)
  have hrm_norm : ∀ m, tateNorm (rm m) ≤ ρ ^ m * tateNorm f :=
    fun m => le_trans (hstepR_norm (seqU m)) (hseqU_norm m)
  have hsum_id : ∀ M : ℕ, f = (∑ m ∈ Finset.range M, qm m) * g₁ +
      (∑ m ∈ Finset.range M, rm m) + seqU M := by
    intro M
    induction M with
    | zero => simp [seqU]
    | succ M ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, add_mul]
      have hsucc : seqU (M + 1) = seqU M - (qm M * g₁ + rm M) := rfl
      rw [hsucc]
      calc f = (∑ m ∈ Finset.range M, qm m) * g₁ + (∑ m ∈ Finset.range M, rm m) + seqU M := ih
        _ = (∑ m ∈ Finset.range M, qm m) * g₁ + qm M * g₁ +
            ((∑ m ∈ Finset.range M, rm m) + rm M) + (seqU M - (qm M * g₁ + rm M)) := by ring
  have hgeom_tendsto : Filter.Tendsto (fun m : ℕ => ρ ^ m * tateNorm f) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hδ_pos : 0 < ρ⁻¹ - 1 := by
      have h1 : 1 < ρ⁻¹ := one_lt_inv₀ hρ_pos |>.mpr hρ_lt
      linarith
    have hbern : ∀ m : ℕ, 1 + (m : ℝ) * (ρ⁻¹ - 1) ≤ (ρ⁻¹) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Nat.cast_succ]
        have hnonneg : 0 ≤ (m : ℝ) * (ρ⁻¹ - 1) := mul_nonneg (Nat.cast_nonneg m) hδ_pos.le
        have h1 : (1 + (m : ℝ) * (ρ⁻¹ - 1)) * ρ⁻¹ ≤ (ρ⁻¹) ^ m * ρ⁻¹ :=
          mul_le_mul_of_nonneg_right ih (inv_pos.mpr hρ_pos).le
        have h2 : 1 + ((m : ℝ) + 1) * (ρ⁻¹ - 1) ≤ (1 + (m : ℝ) * (ρ⁻¹ - 1)) * ρ⁻¹ := by
          have : (1 + (m : ℝ) * (ρ⁻¹ - 1)) * ρ⁻¹ - (1 + ((m : ℝ) + 1) * (ρ⁻¹ - 1)) =
              (m : ℝ) * (ρ⁻¹ - 1) ^ 2 := by ring
          nlinarith [sq_nonneg (ρ⁻¹ - 1), Nat.cast_nonneg (α := ℝ) m]
        exact le_trans h2 h1
    obtain ⟨N, hN⟩ := exists_nat_gt (tateNorm f / (ε * (ρ⁻¹ - 1)))
    refine ⟨N, fun m hm => ?_⟩
    rw [dist_zero_right, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hρ_pos.le m) (tateNorm_nonneg f))]
    have hden_pos : 0 < 1 + (m : ℝ) * (ρ⁻¹ - 1) := by positivity
    have hpow_pos : 0 < (ρ⁻¹) ^ m := pow_pos (inv_pos.mpr hρ_pos) m
    have hle1 : ρ ^ m ≤ (1 + (m : ℝ) * (ρ⁻¹ - 1))⁻¹ := by
      have hinv : ρ ^ m = ((ρ⁻¹) ^ m)⁻¹ := by rw [inv_pow, inv_inv]
      rw [hinv]
      exact inv_anti₀ hden_pos (hbern m)
    have hlt2 : tateNorm f < ε * (1 + (m : ℝ) * (ρ⁻¹ - 1)) := by
      have hm_gt : tateNorm f / (ε * (ρ⁻¹ - 1)) < (m : ℝ) :=
        lt_of_lt_of_le hN (Nat.cast_le.mpr hm)
      have hmul : tateNorm f < (m : ℝ) * (ε * (ρ⁻¹ - 1)) :=
        (div_lt_iff₀ (mul_pos hε hδ_pos)).mp hm_gt
      linarith
    calc ρ ^ m * tateNorm f
        ≤ (1 + (m : ℝ) * (ρ⁻¹ - 1))⁻¹ * tateNorm f :=
          mul_le_mul_of_nonneg_right hle1 (tateNorm_nonneg f)
      _ < (1 + (m : ℝ) * (ρ⁻¹ - 1))⁻¹ * (ε * (1 + (m : ℝ) * (ρ⁻¹ - 1))) :=
          mul_lt_mul_of_pos_left hlt2 (inv_pos.mpr hden_pos)
      _ = ε := by rw [mul_left_comm, inv_mul_cancel₀ hden_pos.ne', mul_one]
  have hcauchy_of_bound : ∀ (a : ℕ → ℕ → k), (∀ m n, ‖a m n‖ ≤ ρ ^ m * tateNorm f) →
      ∀ n, CauchySeq (fun M => ∑ m ∈ Finset.range M, a m n) := by
    intro a ha n
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hgeom_tendsto ε hε
    refine ⟨N, fun M₁ hM₁ M₂ hM₂ => ?_⟩
    wlog hle : M₁ ≤ M₂ generalizing M₁ M₂
    · rw [dist_comm]; exact this M₂ hM₂ M₁ hM₁ (le_of_not_ge hle)
    rw [dist_eq_norm, ← neg_sub, norm_neg]
    have hdiff : ∑ m ∈ Finset.range M₂, a m n - ∑ m ∈ Finset.range M₁, a m n =
        ∑ m ∈ Finset.Ico M₁ M₂, a m n := by
      rw [← Finset.sum_range_add_sum_Ico (f := fun m => a m n) hle, add_sub_cancel_left]
    rw [hdiff]
    have hN_lt : ρ ^ M₁ * tateNorm f < ε := by
      have := hN M₁ hM₁
      rw [dist_zero_right, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hρ_pos.le M₁) (tateNorm_nonneg f))] at this
      exact this
    refine lt_of_le_of_lt (ultra_norm_sum_le _ _ (mul_nonneg (pow_nonneg hρ_pos.le M₁) (tateNorm_nonneg f)) fun m hm => ?_) hN_lt
    have hm1 : M₁ ≤ m := (Finset.mem_Ico.mp hm).1
    calc ‖a m n‖ ≤ ρ ^ m * tateNorm f := ha m n
      _ ≤ ρ ^ M₁ * tateNorm f := mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hρ_pos.le hρ_lt.le hm1) (tateNorm_nonneg f)
  have hq_cauchy : ∀ n, CauchySeq (fun M => ∑ m ∈ Finset.range M, (qm m).coeff n) :=
    hcauchy_of_bound (fun m n => (qm m).coeff n) fun m n =>
      le_trans (coeff_norm_le_tateNorm (qm m) n) (hqm_norm m)
  have hr_cauchy : ∀ n, CauchySeq (fun M => ∑ m ∈ Finset.range M, (rm m).coeff n) :=
    hcauchy_of_bound (fun m n => (rm m).coeff n) fun m n =>
      le_trans (coeff_norm_le_tateNorm (rm m) n) (hrm_norm m)
  choose q_coeff hq_lim using fun n => cauchySeq_tendsto_of_complete (hq_cauchy n)
  choose r_coeff hr_lim using fun n => cauchySeq_tendsto_of_complete (hr_cauchy n)
  have hsum_coeff_tate : ∀ (u : ℕ → TateAlgebra1 k) (M n : ℕ),
      (∑ m ∈ Finset.range M, u m).coeff n = ∑ m ∈ Finset.range M, (u m).coeff n := by
    intro u M n
    induction M with
    | zero => rfl
    | succ M ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      exact congrArg (· + (u M).coeff n) ih
  have hq_tendsto : Filter.Tendsto q_coeff Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hgeom_tendsto ε hε
    have hM_lt : ρ ^ M * tateNorm f < ε := by
      have := hM M le_rfl
      rw [dist_zero_right, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hρ_pos.le M) (tateNorm_nonneg f))] at this
      exact this
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (∑ m ∈ Finset.range M, qm m).tendsto_zero ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_zero_right]
    have hhead : ‖∑ m ∈ Finset.range M, (qm m).coeff n‖ < ε := by
      rw [← hsum_coeff_tate]
      have := hN n hn
      rwa [dist_zero_right] at this
    have htail : ‖q_coeff n - ∑ m ∈ Finset.range M, (qm m).coeff n‖ ≤ ρ ^ M * tateNorm f := by
      have htend : Filter.Tendsto
          (fun L => ‖(∑ m ∈ Finset.range L, (qm m).coeff n) - ∑ m ∈ Finset.range M, (qm m).coeff n‖)
          Filter.atTop (nhds ‖q_coeff n - ∑ m ∈ Finset.range M, (qm m).coeff n‖) :=
        ((hq_lim n).sub_const _).norm
      refine le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨M, fun L hL => ?_⟩)
      have hdiff : ∑ m ∈ Finset.range L, (qm m).coeff n - ∑ m ∈ Finset.range M, (qm m).coeff n =
          ∑ m ∈ Finset.Ico M L, (qm m).coeff n := by
        rw [← Finset.sum_range_add_sum_Ico (f := fun m => (qm m).coeff n) hL, add_sub_cancel_left]
      rw [hdiff]
      refine ultra_norm_sum_le _ _ (mul_nonneg (pow_nonneg hρ_pos.le M) (tateNorm_nonneg f)) fun m hm => ?_
      calc ‖(qm m).coeff n‖ ≤ ρ ^ m * tateNorm f :=
            le_trans (coeff_norm_le_tateNorm (qm m) n) (hqm_norm m)
        _ ≤ ρ ^ M * tateNorm f := mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one hρ_pos.le hρ_lt.le (Finset.mem_Ico.mp hm).1) (tateNorm_nonneg f)
    calc ‖q_coeff n‖ = ‖(q_coeff n - ∑ m ∈ Finset.range M, (qm m).coeff n) +
          ∑ m ∈ Finset.range M, (qm m).coeff n‖ := by rw [sub_add_cancel]
      _ ≤ max ‖q_coeff n - ∑ m ∈ Finset.range M, (qm m).coeff n‖
          ‖∑ m ∈ Finset.range M, (qm m).coeff n‖ := IsUltrametricDist.norm_add_le_max _ _
      _ < ε := max_lt (lt_of_le_of_lt htail hM_lt) hhead
  have hr_van : ∀ n, d ≤ n → r_coeff n = 0 := by
    intro n hn
    have h0 : ∀ M, ∑ m ∈ Finset.range M, (rm m).coeff n = 0 := fun M =>
      Finset.sum_eq_zero fun m _ => hstepR_van (seqU m) n hn
    have hlim0 : Filter.Tendsto (fun M => ∑ m ∈ Finset.range M, (rm m).coeff n)
        Filter.atTop (nhds 0) := by
      simp_rw [h0]; exact tendsto_const_nhds
    exact tendsto_nhds_unique (hr_lim n) hlim0
  have hr_tendsto : Filter.Tendsto r_coeff Filter.atTop (nhds 0) :=
    tendsto_atTop_of_eventually_const (i₀ := d) hr_van
  let q : TateAlgebra1 k := ⟨q_coeff, hq_tendsto⟩
  let r : TateAlgebra1 k := ⟨r_coeff, hr_tendsto⟩
  have hfg₁ : f = q * g₁ + r := by
    refine tate_ext <| funext fun n => ?_
    have hlim_rhs : Filter.Tendsto
        (fun M => ((∑ m ∈ Finset.range M, qm m) * g₁ + (∑ m ∈ Finset.range M, rm m) + seqU M).coeff n)
        Filter.atTop (nhds ((q * g₁ + r).coeff n)) := by
      have hmul_c : ∀ (u : ℕ → k) (L c : k),
          Filter.Tendsto u Filter.atTop (nhds L) →
          Filter.Tendsto (fun M => u M * c) Filter.atTop (nhds (L * c)) := by
        intro u L c hu
        rw [Metric.tendsto_atTop] at hu ⊢
        intro ε hε
        by_cases hc : c = 0
        · exact ⟨0, fun _ _ => by simp [hc, hε]⟩
        · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
          obtain ⟨N, hN⟩ := hu (ε / ‖c‖) (div_pos hε hcpos)
          refine ⟨N, fun M hM => ?_⟩
          rw [dist_eq_norm, ← sub_mul, norm_mul]
          have h1 := hN M hM
          rw [dist_eq_norm] at h1
          calc ‖u M - L‖ * ‖c‖ < (ε / ‖c‖) * ‖c‖ := mul_lt_mul_of_pos_right h1 hcpos
            _ = ε := div_mul_cancel₀ ε hcpos.ne'
      have h1 : Filter.Tendsto
          (fun M => ∑ i ∈ Finset.range (n + 1), (∑ m ∈ Finset.range M, (qm m).coeff i) * g₁.coeff (n - i))
          Filter.atTop (nhds (∑ i ∈ Finset.range (n + 1), q_coeff i * g₁.coeff (n - i))) :=
        tendsto_finsetSum _ fun i _ => hmul_c _ _ (g₁.coeff (n - i)) (hq_lim i)
      have h1' : Filter.Tendsto
          (fun M => ((∑ m ∈ Finset.range M, qm m) * g₁).coeff n)
          Filter.atTop (nhds ((q * g₁).coeff n)) := by
        have hfeq : (fun M => ((∑ m ∈ Finset.range M, qm m) * g₁).coeff n) =
            fun M => ∑ i ∈ Finset.range (n + 1), (∑ m ∈ Finset.range M, (qm m).coeff i) * g₁.coeff (n - i) := by
          funext M
          change ∑ i ∈ Finset.range (n + 1), (∑ m ∈ Finset.range M, qm m).coeff i * g₁.coeff (n - i) = _
          simp_rw [hsum_coeff_tate]
        rw [hfeq]
        exact h1
      have h2 : Filter.Tendsto (fun M => (∑ m ∈ Finset.range M, rm m).coeff n)
          Filter.atTop (nhds (r.coeff n)) := by
        simpa only [hsum_coeff_tate] using hr_lim n
      have h3 : Filter.Tendsto (fun M => (seqU M).coeff n) Filter.atTop (nhds 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hgeom_tendsto ε hε
        refine ⟨N, fun M hM => ?_⟩
        rw [dist_zero_right]
        have hlt := hN M hM
        rw [dist_zero_right, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hρ_pos.le M) (tateNorm_nonneg f))] at hlt
        exact lt_of_le_of_lt (le_trans (coeff_norm_le_tateNorm (seqU M) n) (hseqU_norm M)) hlt
      have hall := (h1'.add h2).add h3
      rw [add_zero] at hall
      exact hall
    have hconst : Filter.Tendsto
        (fun M => ((∑ m ∈ Finset.range M, qm m) * g₁ + (∑ m ∈ Finset.range M, rm m) + seqU M).coeff n)
        Filter.atTop (nhds (f.coeff n)) := by
      have : (fun M => ((∑ m ∈ Finset.range M, qm m) * g₁ + (∑ m ∈ Finset.range M, rm m) + seqU M).coeff n) =
          fun _ => f.coeff n := funext fun M => congrArg (fun u => u.coeff n) (hsum_id M).symm
      rw [this]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hconst hlim_rhs
  refine ⟨c • q, r, ?_, hr_van⟩
  calc f = q * (c • g) + r := hfg₁
    _ = (c • q) * g + r := by rw [mul_smul_comm, smul_mul_assoc]

private theorem tate1_isNoetherianRing [CompleteSpace k] : IsNoetherianRing (TateAlgebra1 k) := by
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  by_cases hI : I = ⊥
  · rw [hI]; exact Submodule.fg_bot
  · have hex : ∃ d : ℕ, ∃ g ∈ I, ∃ hg : g ≠ 0, weierDeg g hg = d := by
      have hne : ∃ g ∈ I, g ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hI ((Submodule.eq_bot_iff _).mpr hall)
      obtain ⟨g, hgI, hg0⟩ := hne
      exact ⟨weierDeg g hg0, g, hgI, hg0, rfl⟩
    classical
    let d := Nat.find hex
    obtain ⟨g, hgI, hg0, hgd⟩ := Nat.find_spec hex
    have hI_eq : I = Ideal.span {g} := by
      refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).mpr hgI)
      intro f hfI
      obtain ⟨q, r, hdiv, hr_van⟩ := weierstrass_division g hg0 f
      have hrI : r ∈ I := by
        have hqg : q * g ∈ I := I.mul_mem_left q hgI
        have hr_eq : r = f - q * g := by rw [hdiv]; ring
        rw [hr_eq]
        exact I.sub_mem hfI hqg
      have hr0 : r = 0 := by
        by_contra hr_ne
        have hlt : weierDeg r hr_ne < d := by
          by_contra hge
          have h0 := hr_van (weierDeg r hr_ne) (by omega)
          have hpos := weierDeg_pos r hr_ne
          rw [h0, norm_zero] at hpos
          exact lt_irrefl 0 hpos
        exact Nat.find_min hex hlt ⟨r, hrI, hr_ne, rfl⟩
      rw [hr0, add_zero] at hdiv
      rw [hdiv]
      exact Ideal.mem_span_singleton.mpr ⟨q, mul_comm q g⟩
    rw [hI_eq]
    exact Submodule.fg_span_singleton g

private theorem tate1_poly_mod_maximal [CompleteSpace k] (m : Ideal (TateAlgebra1 k)) (hm : m.IsMaximal)
    (r : ℕ) (f : TateAlgebra1 k) :
    ∃ p ∈ Algebra.adjoin k ({tateX k} : Set (TateAlgebra1 k)), f - p ∈ m ^ r := by
  by_cases hr : r = 0
  · subst hr
    refine ⟨0, Subalgebra.zero_mem _, ?_⟩
    rw [pow_zero, Ideal.one_eq_top]
    trivial
  · have hm_ne_bot : m ≠ ⊥ := by
      intro hbot
      have hX_ne : tateX k ≠ 0 := by
        intro h
        have h1 := congrArg (fun u : TateAlgebra1 k => u.coeff 1) h
        change (1 : k) = 0 at h1
        exact one_ne_zero h1
      have hX_not_mem : tateX k ∉ m := by rw [hbot]; exact hX_ne
      have htop : m ⊔ Ideal.span {tateX k} = ⊤ := by
        by_contra hne
        have heq := hm.eq_of_le hne le_sup_left
        have hmem : tateX k ∈ m ⊔ Ideal.span {tateX k} :=
          (le_sup_right : Ideal.span {tateX k} ≤ m ⊔ Ideal.span {tateX k}) (Ideal.mem_span_singleton_self _)
        rw [← heq] at hmem
        exact hX_not_mem hmem
      have h1 : (1 : TateAlgebra1 k) ∈ Ideal.span {tateX k} := by
        rw [hbot, bot_sup_eq] at htop
        rw [htop]
        trivial
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp h1
      have h0 := congrArg (fun u : TateAlgebra1 k => u.coeff 0) hq
      change (1 : k) = ∑ i ∈ Finset.range 1, (tateX k).coeff i * q.coeff (0 - i) at h0
      simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_self] at h0
      have hX0 : (tateX k).coeff 0 = 0 := by change (if (0 : ℕ) = 1 then (1 : k) else 0) = 0; simp
      rw [hX0, zero_mul] at h0
      exact one_ne_zero h0
    have hex : ∃ g ∈ m, g ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hm_ne_bot ((Submodule.eq_bot_iff _).mpr hall)
    obtain ⟨g, hgm, hg0⟩ := hex
    have hgr0 : g ^ r ≠ 0 := tate_pow_ne_zero hg0 r
    obtain ⟨q, p, hdiv, hp_van⟩ := weierstrass_division (g ^ r) hgr0 f
    have hp_eq : p = polyToTate p.coeff (weierDeg (g ^ r) hgr0) := by
      refine tate_ext <| funext fun i => ?_
      change p.coeff i = if i < weierDeg (g ^ r) hgr0 then p.coeff i else 0
      split_ifs with hi
      · rfl
      · exact hp_van i (by omega)
    refine ⟨p, hp_eq ▸ polyToTate_mem_adjoin p.coeff (weierDeg (g ^ r) hgr0), ?_⟩
    have hsub : f - p = q * g ^ r := by rw [hdiv]; ring
    rw [hsub]
    exact (m ^ r).mul_mem_left q (Ideal.pow_mem_pow hgm r)

private theorem tate1_universal [CompleteSpace k] :
    IsUniversalFiniteDiff k (TateAlgebra1 k) (TateAlgebra1 k) (tateDeriv1 k) := by
  have : IsNoetherianRing (TateAlgebra1 k) := tate1_isNoetherianRing
  have hgen : ∀ m : Ideal (TateAlgebra1 k), m.IsMaximal → ∀ r : ℕ, ∀ f : TateAlgebra1 k,
      ∃ p ∈ Algebra.adjoin k (Set.range (fun _ : Fin 1 => tateX k)), f - p ∈ m ^ r := by
    intro m hm r f
    have hrange : Set.range (fun _ : Fin 1 => tateX k) = {tateX k} := by
      ext y; simp
    rw [hrange]
    exact tate1_poly_mod_maximal m hm r f
  have hDX : tateDeriv1 k (tateX k) = 1 := by
    refine tate_ext <| funext fun n => ?_
    change (n + 1 : ℕ) • (if n + 1 = 1 then (1 : k) else 0) = if n = 0 then 1 else 0
    by_cases hn : n = 0
    · subst hn; simp
    · simp [hn]
  obtain ⟨d, hd_eq, _, hd_univ⟩ :=
    part1_universal (k := k) (B := TateAlgebra1 k) 1 (fun _ => tateX k) hgen
      (fun _ => tateDeriv1 k) (fun i j => by
        fin_cases i; fin_cases j; simpa using hDX)
  refine ⟨Module.Finite.self (TateAlgebra1 k), ?_⟩
  intro M _ _ _ _ _ d'
  obtain ⟨φ, hφ, hφ_uniq⟩ := hd_univ M d'
  let e : (TateAlgebra1 k) →ₗ[TateAlgebra1 k] (Fin 1 → TateAlgebra1 k) :=
    { toFun := fun a _ => a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let eInv : (Fin 1 → TateAlgebra1 k) →ₗ[TateAlgebra1 k] (TateAlgebra1 k) :=
    { toFun := fun v => v 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨φ.comp e, fun b => ?_, fun ψ hψ => ?_⟩
  · have hdb : e (tateDeriv1 k b) = d b := funext fun i => (hd_eq b i).symm
    change φ (e (tateDeriv1 k b)) = d' b
    rw [hdb, hφ b]
  · have hψ' : ∀ b : TateAlgebra1 k, (ψ.comp eInv) (d b) = d' b := fun b => by
      change ψ (d b 0) = d' b
      rw [hd_eq b 0, hψ b]
    have heq := hφ_uniq (ψ.comp eInv) hψ'
    refine LinearMap.ext fun a => ?_
    have ha := congrArg (fun L : (Fin 1 → TateAlgebra1 k) →ₗ[TateAlgebra1 k] M => L (e a)) heq
    exact ha

end TateAlgebra

end OMA.P_mo_56403

theorem OMA.solution : type_of% @OMA.S_mo_56403.main := by
  refine ⟨?_, ?_⟩
  · intro k B _ _ _ _ n x hgen
    refine ⟨?_, ?_⟩
    · intro M _ _ _ _ _ d₂ hx
      exact OMA.P_mo_56403.part1_vanishing n x hgen d₂ hx
    · intro D hD
      exact OMA.P_mo_56403.part1_universal n x hgen D hD
  · intro k _ _ _
    exact ⟨OMA.P_mo_56403.tate1_isNoetherianRing,
      OMA.P_mo_56403.tate1_poly_mod_maximal,
      OMA.P_mo_56403.tate1_universal⟩
