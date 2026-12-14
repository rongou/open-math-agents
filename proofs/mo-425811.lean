import OMAStatements.S_mo_425811

/- Crux (the disjoint-set step in Grothendieck's theorem).
For every sequence f : ℕ → StrongDual ℝ (ℕ →ᵇ ℝ), if for every bounded
real sequence x we have f n x → 0, then for every pairwise disjoint
family A : ℕ → Set ℕ and every ε > 0 there exists N : ℕ such that for
every k ≥ N and every n : ℕ, ‖f n ∘ P_(A k)‖ ≤ ε, where
P_S x is x on S and zero off S. -/

open Filter Function Set Topology
open scoped BoundedContinuousFunction

namespace OMA.Mo425811

noncomputable section

private abbrev B := ℕ →ᵇ ℝ
private abbrev D := StrongDual ℝ B

local instance realDualNormed : NormedAddCommGroup D :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (E := B) (F := ℝ)

local instance realDualSpace : NormedSpace ℝ D :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (E := B) (F := ℝ)

local instance realBidualNorm : Norm (StrongDual ℝ D) :=
  ContinuousLinearMap.hasOpNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := D) (F := ℝ)

local instance realBidualNormed : NormedAddCommGroup (StrongDual ℝ D) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (E := D) (F := ℝ)

private def bounded (x : ℕ → ℝ) (C : ℝ) (h : ∀ j, ‖x j‖ ≤ C) : B :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete x C h

@[simp] private theorem bounded_apply (x : ℕ → ℝ) (C : ℝ) (h) (j : ℕ) :
    bounded x C h j = x j := rfl

private def cutFun (S : Set ℕ) (x : B) : B := by
  classical
  refine bounded (fun j => if j ∈ S then x j else 0) ‖x‖ (fun j => ?_)
  split_ifs
  · exact x.norm_coe_le_norm j
  · simpa using norm_nonneg x

open scoped Classical in
private theorem cutFun_apply (S : Set ℕ) (x : B) (j : ℕ) :
    cutFun S x j = if j ∈ S then x j else 0 := rfl

private theorem norm_cutFun_le (S : Set ℕ) (x : B) : ‖cutFun S x‖ ≤ ‖x‖ := by
  classical
  refine (BoundedContinuousFunction.norm_le (norm_nonneg x)).2 fun j => ?_
  rw [cutFun_apply]
  split_ifs
  · exact x.norm_coe_le_norm j
  · simpa using norm_nonneg x

private def cut (S : Set ℕ) : B →L[ℝ] B :=
  LinearMap.mkContinuous
    { toFun := cutFun S
      map_add' := by
        classical
        intro x y
        ext j
        by_cases hj : j ∈ S <;> simp [cutFun_apply, hj]
      map_smul' := by
        classical
        intro c x
        ext j
        by_cases hj : j ∈ S <;> simp [cutFun_apply, hj] }
    1 (by simpa using norm_cutFun_le S)

open scoped Classical in
private theorem cut_apply (S : Set ℕ) (x : B) (j : ℕ) :
    cut S x j = if j ∈ S then x j else 0 := cutFun_apply S x j

private theorem norm_cut_le (S : Set ℕ) (x : B) : ‖cut S x‖ ≤ ‖x‖ :=
  norm_cutFun_le S x

private def variation (f : D) (S : Set ℕ) : ℝ := ‖f.comp (cut S)‖

private theorem variation_nonneg (f : D) (S : Set ℕ) : 0 ≤ variation f S :=
  norm_nonneg (f.comp (cut S))

private theorem apply_cut_le (f : D) (S : Set ℕ) (x : B) :
    ‖f (cut S x)‖ ≤ variation f S * ‖x‖ :=
  (f.comp (cut S)).le_opNorm x

private theorem variation_mono (f : D) {S T : Set ℕ} (h : S ⊆ T) :
    variation f S ≤ variation f T := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ (variation_nonneg f T)
  intro x
  change ‖f (cut S x)‖ ≤ variation f T * ‖x‖
  have he : cut T (cut S x) = cut S x := by
    ext j
    by_cases hj : j ∈ S
    · simp [cut_apply, hj, h hj]
    · simp [cut_apply, hj]
  rw [← he]
  exact (apply_cut_le f T _).trans
    (mul_le_mul_of_nonneg_left (norm_cut_le S x) (variation_nonneg f T))

private theorem variation_union_le (f : D) (S T : Set ℕ) :
    variation f (S ∪ T) ≤ variation f S + variation f T := by
  classical
  have he : f.comp (cut (S ∪ T)) = f.comp (cut S) + f.comp (cut (T \ S)) := by
    ext x
    change f (cut (S ∪ T) x) = f (cut S x) + f (cut (T \ S) x)
    rw [← map_add]
    congr 1
    ext j
    by_cases hs : j ∈ S <;> by_cases ht : j ∈ T <;> simp [cut_apply, hs, ht]
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (variation_nonneg f S)
    (variation_nonneg f T))
  intro x
  rw [he]
  change ‖f (cut S x) + f (cut (T \ S) x)‖ ≤ _
  calc
    _ ≤ ‖f (cut S x)‖ + ‖f (cut (T \ S) x)‖ := norm_add_le _ _
    _ ≤ variation f S * ‖x‖ + variation f T * ‖x‖ :=
      add_le_add (apply_cut_le f S x) ((apply_cut_le f (T \ S) x).trans
        (mul_le_mul_of_nonneg_right (variation_mono f diff_subset) (norm_nonneg x)))
    _ = _ := (add_mul _ _ _).symm

private def paste {ι : Type*} (A : ι → Set ℕ) (x : ι → B)
    (hx : ∀ i, ‖x i‖ ≤ 1) : B := by
  classical
  refine bounded (fun j => if h : ∃ i, j ∈ A i then x h.choose j else 0) 1 fun j => ?_
  split
  · exact ((x _).norm_coe_le_norm j).trans (hx _)
  · simp

private theorem norm_paste_le {ι : Type*} (A : ι → Set ℕ) (x : ι → B)
    (hx : ∀ i, ‖x i‖ ≤ 1) : ‖paste A x hx‖ ≤ 1 := by
  classical
  apply (BoundedContinuousFunction.norm_le zero_le_one).2
  intro j
  change ‖(if h : ∃ i, j ∈ A i then x h.choose j else 0)‖ ≤ 1
  split
  · exact ((x _).norm_coe_le_norm j).trans (hx _)
  · simp

private theorem paste_apply_of_mem {ι : Type*} {A : ι → Set ℕ}
    (hd : Pairwise (Disjoint on A)) (x : ι → B) (hx : ∀ i, ‖x i‖ ≤ 1)
    {i : ι} {j : ℕ} (hj : j ∈ A i) : paste A x hx j = x i j := by
  classical
  have h : ∃ i, j ∈ A i := ⟨i, hj⟩
  change (if h' : ∃ i, j ∈ A i then x h'.choose j else 0) = x i j
  rw [dif_pos h]
  have he : h.choose = i := by
    by_contra hne
    exact Set.disjoint_left.mp (hd hne) h.choose_spec hj
  rw [he]

private theorem paste_apply_of_notMem {ι : Type*} {A : ι → Set ℕ}
    (x : ι → B) (hx : ∀ i, ‖x i‖ ≤ 1) {j : ℕ}
    (hj : ¬ ∃ i, j ∈ A i) : paste A x hx j = 0 := by
  classical
  change (if h : ∃ i, j ∈ A i then x h.choose j else 0) = 0
  rw [dif_neg hj]

private theorem variation_witness (f : D) (S : Set ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) (h : ε < variation f S) :
    ∃ x : B, ‖x‖ ≤ 1 ∧ ε < f (cut S x) := by
  have hex : ∃ x : B, ‖x‖ = 1 ∧ ε < ‖f (cut S x)‖ := by
    by_contra! hn
    exact (not_le_of_gt h) (ContinuousLinearMap.opNorm_le_of_unit_norm hε hn)
  obtain ⟨x, hx, hfx⟩ := hex
  rw [Real.norm_eq_abs, lt_abs] at hfx
  rcases hfx with hpos | hneg
  · exact ⟨x, hx.le, hpos⟩
  · refine ⟨-x, by simp [hx], ?_⟩
    simp only [map_neg]
    exact hneg

private theorem paste_eq_sum {ι : Type*} [Fintype ι] (A : ι → Set ℕ)
    (hd : Pairwise (Disjoint on A)) (x : ι → B) (hx : ∀ i, ‖x i‖ ≤ 1) :
    paste A x hx = ∑ i, cut (A i) (x i) := by
  classical
  ext j
  simp only [BoundedContinuousFunction.sum_apply]
  by_cases h : ∃ i, j ∈ A i
  · obtain ⟨i, hi⟩ := h
    rw [paste_apply_of_mem hd x hx hi, Finset.sum_eq_single i]
    · simp [cut_apply, hi]
    · intro k _ hk
      have hj : j ∉ A k := fun hj => Set.disjoint_left.mp (hd hk) hj hi
      simp [cut_apply, hj]
    · simp
  · rw [paste_apply_of_notMem x hx h]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hj : j ∉ A i := fun hj => h ⟨i, hj⟩
    simp [cut_apply, hj]

private theorem variation_exhaustive (f : D) (A : ℕ → Set ℕ)
    (hd : Pairwise (Disjoint on A)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k ≥ N, variation f (A k) ≤ ε := by
  classical
  by_contra! h
  obtain ⟨u, hu, hu'⟩ := Nat.exists_strictMono_subsequence
    (fun N => by
      obtain ⟨k, hk, hbad⟩ := h (N + 1)
      exact ⟨k, by omega, hbad⟩)
  obtain ⟨M, hM⟩ := exists_nat_gt (‖f‖ / ε)
  have hM' : ‖f‖ < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM
  let A' : Fin M → Set ℕ := fun i => A (u i)
  have hd' : Pairwise (Disjoint on A') :=
    fun i j hij => hd (fun hEq => hij (Fin.ext (hu.injective hEq)))
  choose x hx hx' using fun i : Fin M => variation_witness f (A' i) hε.le (hu' i)
  have hsum : (M : ℝ) * ε ≤ f (paste A' x hx) := by
    rw [paste_eq_sum A' hd' x hx, map_sum]
    calc
      (M : ℝ) * ε = ∑ _i : Fin M, ε := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => (hx' i).le
  exact (not_lt_of_ge ((f.unit_le_opNorm _ (norm_paste_le A' x hx)).trans'
    (le_abs_self _))) (hsum.trans_lt' hM')

private def regions (A : ℕ → Set ℕ) (S : Set ℕ) : Set ℕ :=
  ⋃ i ∈ S, A i

private theorem regions_mono (A : ℕ → Set ℕ) {S T : Set ℕ} (h : S ⊆ T) :
    regions A S ⊆ regions A T := by
  simp only [regions, mem_iUnion, exists_prop, subset_def]
  exact fun _ ⟨i, hi, hj⟩ => ⟨i, h hi, hj⟩

private theorem regions_disjoint {A : ℕ → Set ℕ} (hd : Pairwise (Disjoint on A))
    {S T : Set ℕ} (hst : Disjoint S T) : Disjoint (regions A S) (regions A T) := by
  rw [Set.disjoint_left]
  intro j
  simp only [regions, mem_iUnion, exists_prop]
  rintro ⟨i, hi, hji⟩ ⟨k, hk, hjk⟩
  have hne : i ≠ k := fun h => Set.disjoint_left.mp hst hi (h ▸ hk)
  exact Set.disjoint_left.mp (hd hne) hji hjk

private def pasteOn (A : ℕ → Set ℕ) (x : ℕ → B) (hx : ∀ i, ‖x i‖ ≤ 1)
    (S : Set ℕ) : B :=
  paste (fun i : S => A i) (fun i => x i) (fun i => hx i)

open scoped Classical in
private theorem pasteOn_apply_mem {A : ℕ → Set ℕ} (hd : Pairwise (Disjoint on A))
    (x : ℕ → B) (hx : ∀ i, ‖x i‖ ≤ 1) (S : Set ℕ) {i j : ℕ} (hj : j ∈ A i) :
    pasteOn A x hx S j = if i ∈ S then x i j else 0 := by
  classical
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    exact paste_apply_of_mem (A := fun k : S => A k)
      (fun k l hne => hd (fun he => hne (Subtype.ext he))) _ _ (i := ⟨i, hi⟩) hj
  · rw [if_neg hi]
    apply paste_apply_of_notMem
    rintro ⟨k, hk⟩
    have hne : (k : ℕ) ≠ i := fun h => hi (h ▸ k.property)
    exact Set.disjoint_left.mp (hd hne) hk hj

private theorem pasteOn_apply_notMem {A : ℕ → Set ℕ} (x : ℕ → B)
    (hx : ∀ i, ‖x i‖ ≤ 1) (S : Set ℕ) {j : ℕ} (hj : ¬ ∃ i, j ∈ A i) :
    pasteOn A x hx S j = 0 :=
  paste_apply_of_notMem _ _ (fun ⟨i, hi⟩ => hj ⟨i, hi⟩)

private theorem pasteOn_union {A : ℕ → Set ℕ} (hd : Pairwise (Disjoint on A))
    (x : ℕ → B) (hx : ∀ i, ‖x i‖ ≤ 1) {S T : Set ℕ} (hst : Disjoint S T) :
    pasteOn A x hx (S ∪ T) = pasteOn A x hx S + pasteOn A x hx T := by
  classical
  ext j
  by_cases hj : ∃ i, j ∈ A i
  · obtain ⟨i, hi⟩ := hj
    simp only [BoundedContinuousFunction.add_apply, pasteOn_apply_mem hd x hx _ hi, mem_union]
    by_cases hs : i ∈ S
    · have ht : i ∉ T := fun ht => Set.disjoint_left.mp hst hs ht
      simp [hs, ht]
    · simp [hs]
  · simp [pasteOn_apply_notMem x hx _ hj]

private theorem pasteOn_singleton {A : ℕ → Set ℕ} (hd : Pairwise (Disjoint on A))
    (x : ℕ → B) (hx : ∀ i, ‖x i‖ ≤ 1) (i : ℕ) :
    pasteOn A x hx {i} = cut (A i) (x i) := by
  classical
  ext j
  by_cases h : ∃ k, j ∈ A k
  · obtain ⟨k, hk⟩ := h
    by_cases hki : k = i
    · subst k
      simp [pasteOn_apply_mem hd x hx _ hk, cut_apply, hk]
    · have hj : j ∉ A i := fun hj => Set.disjoint_left.mp (hd hki) hk hj
      simp [pasteOn_apply_mem hd x hx _ hk, cut_apply, hki, hj]
  · have hj : j ∉ A i := fun hj => h ⟨i, hj⟩
    simp [pasteOn_apply_notMem x hx _ h, cut_apply, hj]

private theorem pasteOn_supported {A : ℕ → Set ℕ} (x : ℕ → B)
    (hx : ∀ i, ‖x i‖ ≤ 1) {S T : Set ℕ} (hst : S ⊆ T) :
    cut (regions A T) (pasteOn A x hx S) = pasteOn A x hx S := by
  classical
  ext j
  by_cases hj : j ∈ regions A T
  · simp [cut_apply, hj]
  · rw [cut_apply, if_neg hj]
    symm
    apply paste_apply_of_notMem
    rintro ⟨i, hi⟩
    apply hj
    simp only [regions, mem_iUnion, exists_prop]
    exact ⟨i, hst i.property, hi⟩

private theorem infinite_reservoir (g : D) {A : ℕ → Set ℕ}
    (hd : Pairwise (Disjoint on A)) {R : Set ℕ} (hR : R.Infinite)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ T ⊆ R, T.Infinite ∧ variation g (regions A T) ≤ δ := by
  let e := hR.natEmbedding R
  let part : ℕ → Set ℕ := fun k => Set.range fun j => (e (Nat.pair k j)).val
  have hp : ∀ k, part k ⊆ R := by
    rintro k _ ⟨j, rfl⟩
    exact (e (Nat.pair k j)).property
  have hi : ∀ k, (part k).Infinite := by
    intro k
    apply Set.infinite_range_of_injective
    intro i j h
    have he := e.injective (Subtype.ext h)
    have hh := congrArg (fun m => (Nat.unpair m).2) he
    simpa only [Nat.unpair_pair] using hh
  have hpd : Pairwise (Disjoint on part) := by
    intro i j hne
    change Disjoint (part i) (part j)
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ ⟨l, hl⟩
    have he := e.injective (Subtype.ext hl)
    apply hne
    have hh := congrArg (fun m => (Nat.unpair m).1) he
    simpa only [Nat.unpair_pair] using hh.symm
  obtain ⟨N, hN⟩ := variation_exhaustive g (fun k => regions A (part k))
    (fun _ _ h => regions_disjoint hd (hpd h)) hδ
  exact ⟨part N, hp N, hi N, hN N le_rfl⟩

private theorem variation_uniform_exhaustive (f : ℕ → D)
    (hnull : ∀ x : B, Tendsto (fun n => f n x) atTop (𝓝 0))
    (A : ℕ → Set ℕ) (hd : Pairwise (Disjoint on A))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ n, variation (f n) (A k) ≤ ε := by
  classical
  by_contra! hbad
  obtain ⟨u, hu, hbad'⟩ := Nat.exists_strictMono_subsequence
    (P := fun k => ∃ n, ε < variation (f n) (A k))
    (fun N => by
      obtain ⟨k, hk, n, hn⟩ := hbad (N + 1)
      exact ⟨k, by omega, n, hn⟩)
  let C : ℕ → Set ℕ := fun i => A (u i)
  have hC : Pairwise (Disjoint on C) := fun _ _ h => hd (hu.injective.ne h)
  choose r hr using hbad'
  choose x hx hx' using fun i => variation_witness (f (r i)) (C i) hε.le (hr i)
  have hrlarge : ∀ m : ℕ, ∃ N, ∀ i ≥ N, m ≤ r i := by
    intro m
    induction m with
    | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨M, hM⟩ := variation_exhaustive (f m) C hC hε
      refine ⟨max N M, fun i hi => ?_⟩
      have hle := hN i ((le_max_left _ _).trans hi)
      have hne : r i ≠ m := by
        intro he
        have hh := hr i
        rw [he] at hh
        exact (not_lt_of_ge (hM i ((le_max_right _ _).trans hi))) hh
      omega
  obtain ⟨pick, next, hmem, hlarge, hpast, hinf, hsub, hsmall⟩ :
      ∃ (pick : ℕ → Set ℕ → {R : Set ℕ // R.Infinite} → ℕ)
        (next : ℕ → Set ℕ → {R : Set ℕ // R.Infinite} → Set ℕ),
      (∀ k P (R : {R : Set ℕ // R.Infinite}), pick k P R ∈ (R : Set ℕ)) ∧
      (∀ k P (R : {R : Set ℕ // R.Infinite}), k ≤ r (pick k P R)) ∧
      (∀ k P (R : {R : Set ℕ // R.Infinite}),
        ‖f (r (pick k P R)) (pasteOn C x hx P)‖ < ε / 4) ∧
      (∀ k P (R : {R : Set ℕ // R.Infinite}), (next k P R).Infinite) ∧
      (∀ k P (R : {R : Set ℕ // R.Infinite}),
        next k P R ⊆ (R : Set ℕ) \ {pick k P R}) ∧
      (∀ k P (R : {R : Set ℕ // R.Infinite}),
        variation (f (r (pick k P R))) (regions C (next k P R)) ≤ ε / 4) := by
    have he : ∀ (k : ℕ) (P : Set ℕ) (R : {R : Set ℕ // R.Infinite}),
        ∃ i T, i ∈ (R : Set ℕ) ∧ k ≤ r i ∧
          ‖f (r i) (pasteOn C x hx P)‖ < ε / 4 ∧
          T.Infinite ∧ T ⊆ (R : Set ℕ) \ {i} ∧
          variation (f (r i)) (regions C T) ≤ ε / 4 := by
      intro k P R
      obtain ⟨M, hM⟩ := eventually_atTop.mp
        ((tendsto_zero_iff_norm_tendsto_zero.mp (hnull (pasteOn C x hx P))).eventually_lt_const
          (show 0 < ε / 4 by positivity))
      obtain ⟨N, hN⟩ := hrlarge (max k M)
      obtain ⟨i, hi, hNi⟩ := R.property.exists_gt N
      have hm := hN i hNi.le
      obtain ⟨T, hT, hTi, hTs⟩ := infinite_reservoir (f (r i)) hC
        (R.property.diff (Set.finite_singleton i)) (show 0 < ε / 4 by positivity)
      exact ⟨i, T, hi, (le_max_left _ _).trans hm, hM _ ((le_max_right _ _).trans hm),
        hTi, hT, hTs⟩
    choose p t h₁ h₂ h₃ h₄ h₅ h₆ using he
    exact ⟨p, t, h₁, h₂, h₃, h₄, h₅, h₆⟩
  let state : ℕ → Set ℕ × {R : Set ℕ // R.Infinite} :=
    Nat.rec (∅, ⟨Set.univ, Set.infinite_univ⟩) fun k s =>
      (s.1 ∪ {pick k s.1 s.2}, ⟨next k s.1 s.2, hinf k s.1 s.2⟩)
  let P : ℕ → Set ℕ := fun k => (state k).1
  let R : ℕ → Set ℕ := fun k => (state k).2.val
  let i : ℕ → ℕ := fun k => pick k (P k) (state k).2
  have hP (k : ℕ) : P (k + 1) = P k ∪ {i k} := rfl
  have hi (k : ℕ) : i k ∈ R k := hmem k (P k) (state k).2
  have hR (k : ℕ) : R (k + 1) ⊆ R k \ {i k} := hsub k (P k) (state k).2
  have hmP : Monotone P := monotone_nat_of_le_succ fun k => by rw [hP]; exact subset_union_left
  have haR : Antitone R := antitone_nat_of_succ_le fun k => (hR k).trans diff_subset
  have hPR (k : ℕ) : Disjoint (P k) (R k) := by
    induction k with
    | zero =>
      rw [Set.disjoint_left]
      exact fun _ h _ => h
    | succ k ih =>
      rw [hP, Set.disjoint_union_left]
      refine ⟨ih.mono_right (haR (Nat.le_succ k)), ?_⟩
      rw [Set.disjoint_left]
      intro j hj hj'
      exact (hR k hj').2 hj
  let S := ⋃ k, P k
  have hPS (k : ℕ) : P k ⊆ S := subset_iUnion P k
  have htail (k : ℕ) : S \ P k ⊆ R k := by
    intro j hj
    obtain ⟨m, hm⟩ := mem_iUnion.mp hj.1
    have aux (a : ℕ) : P (k + a) ⊆ P k ∪ R k := by
      induction a with
      | zero => simpa using (subset_union_left : P k ⊆ P k ∪ R k)
      | succ a ih =>
        rw [show k + (a + 1) = (k + a) + 1 by omega, hP]
        refine union_subset ih ?_
        rw [singleton_subset_iff]
        exact Or.inr (haR (by omega : k ≤ k + a) (hi (k + a)))
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ m by
      by_contra! hlt
      exact hj.2 (hmP hlt.le hm))
    exact (aux a hm).resolve_left hj.2
  let z := pasteOn C x hx S
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_zero_iff_norm_tendsto_zero.mp (hnull z)).eventually_lt_const
      (show 0 < ε / 2 by positivity))
  let k := M
  have hclose : ‖f (r (i k)) z‖ < ε / 2 := hM _ (hlarge k (P k) (state k).2)
  have hsplit : S = (P k ∪ {i k}) ∪ (S \ P (k + 1)) := by
    rw [← hP]
    ext j
    change j ∈ S ↔ j ∈ P (k + 1) ∨ j ∈ S ∧ j ∉ P (k + 1)
    constructor
    · intro hj
      by_cases hp : j ∈ P (k + 1)
      · exact Or.inl hp
      · exact Or.inr ⟨hj, hp⟩
    · rintro (hp | ⟨hj, _⟩)
      · exact hPS (k + 1) hp
      · exact hj
  have hdisj : Disjoint (P k) ({i k} : Set ℕ) :=
    (hPR k).mono_right (singleton_subset_iff.mpr (hi k))
  have hdif : Disjoint (P k ∪ {i k}) (S \ P (k + 1)) := by
    rw [← hP, Set.disjoint_left]
    exact fun _ ha hb => hb.2 ha
  have heq : z = pasteOn C x hx (P k) + cut (C (i k)) (x (i k)) +
      pasteOn C x hx (S \ P (k + 1)) := by
    change pasteOn C x hx S = _
    conv_lhs => rw [hsplit]
    rw [pasteOn_union hC x hx hdif, pasteOn_union hC x hx hdisj, pasteOn_singleton hC]
  have htailbound : ‖f (r (i k)) (pasteOn C x hx (S \ P (k + 1)))‖ ≤ ε / 4 := by
    rw [← pasteOn_supported x hx (htail (k + 1))]
    exact (apply_cut_le _ _ _).trans ((mul_le_of_le_one_right (variation_nonneg _ _)
      (norm_paste_le _ _ _)).trans (hsmall k (P k) (state k).2))
  have hpastbound := hpast k (P k) (state k).2
  have hmid := hx' (i k)
  rw [heq, map_add, map_add, Real.norm_eq_abs] at hclose
  rw [Real.norm_eq_abs] at hpastbound htailbound
  have hupper := (abs_lt.mp hclose).2
  have hlower₁ := (abs_lt.mp hpastbound).1
  have hlower₂ := (abs_le.mp htailbound).1
  linarith

private theorem variation_empty (f : D) : variation f ∅ = 0 := by
  have he : cut ∅ = 0 := by
    ext x j
    simp [cut_apply]
  rw [variation, he, ContinuousLinearMap.comp_zero]
  exact ContinuousLinearMap.opNorm_zero

private theorem variation_increasing (f : ℕ → D)
    (hnull : ∀ x : B, Tendsto (fun n => f n x) atTop (𝓝 0))
    (U : ℕ → Set ℕ) (hU : Monotone U) {ε : ℝ} (hε : 0 < ε) :
    ∃ K, ∀ m ≥ K, ∀ n, variation (f n) (U m \ U K) ≤ ε := by
  classical
  by_contra! h
  choose next hle row hbad using h
  have hlt (k : ℕ) : k < next k := by
    refine lt_of_le_of_ne (hle k) ?_
    intro he
    have hh := hbad k
    rw [← he, diff_self, variation_empty] at hh
    linarith
  let u : ℕ → ℕ := Nat.rec 0 (fun _ a => next a)
  have hu (k : ℕ) : u (k + 1) = next (u k) := rfl
  have hm : StrictMono u := strictMono_nat_of_lt_succ fun k => hlt (u k)
  let A : ℕ → Set ℕ := fun k => U (u (k + 1)) \ U (u k)
  have hd : Pairwise (Disjoint on A) := by
    have aux : ∀ i j, i < j → Disjoint (A i) (A j) := by
      intro i j hij
      rw [Set.disjoint_left]
      exact fun x hi hj => hj.2 (hU (hm.monotone hij) hi.1)
    intro i j hne
    rcases lt_or_gt_of_ne hne with he | he
    · exact aux i j he
    · exact (aux j i he).symm
  obtain ⟨K, hK⟩ := variation_uniform_exhaustive f hnull A hd hε
  exact (not_lt_of_ge (hK K le_rfl (row (u K)))) (hbad (u K))

private theorem variation_decreasing (f : ℕ → D)
    (hnull : ∀ x : B, Tendsto (fun n => f n x) atTop (𝓝 0))
    (U : ℕ → Set ℕ) (hU : Antitone U) {ε : ℝ} (hε : 0 < ε) :
    ∃ K, ∀ m ≥ K, ∀ n, variation (f n) (U K \ U m) ≤ ε := by
  obtain ⟨K, hK⟩ := variation_increasing f hnull (fun m => (U m)ᶜ)
    (fun _ _ h => compl_subset_compl.mpr (hU h)) hε
  refine ⟨K, fun m hm n => ?_⟩
  have he : (U m)ᶜ \ (U K)ᶜ = U K \ U m := by
    ext j
    simp only [mem_diff, mem_compl_iff, not_not]
    exact and_comm
  simpa only [he] using hK m hm n

private theorem variation_finset_union_le (f : D) (A : ℕ → Set ℕ) (s : Finset ℕ) :
    variation f (⋃ j ∈ s, A j) ≤ ∑ j ∈ s, variation f (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [variation_empty]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.set_biUnion_insert]
    exact (variation_union_le f _ _).trans (add_le_add_right ih _)

private theorem variation_finite_control (f : ℕ → D)
    (hnull : ∀ x : B, Tendsto (fun n => f n x) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ δ > 0, ∀ A : Set ℕ,
      (∀ i ≤ N, variation (f i) A ≤ δ) → ∀ n, variation (f n) A ≤ ε := by
  classical
  by_contra! h
  let q : ℕ → ℝ := fun k => (1 / 2) ^ k
  have hq (k : ℕ) : 0 < q k := by dsimp [q]; positivity
  choose A hA r hr using fun k => h k (q k) (hq k)
  let U : ℕ → ℕ → Set ℕ := fun k m => ⋃ j ∈ Finset.Ico k m, A j
  have hU (k : ℕ) : Monotone (U k) := by
    intro l m hl x hx
    simp only [U, mem_iUnion, Finset.mem_Ico, exists_prop] at hx ⊢
    obtain ⟨j, ⟨hk, hj⟩, hx⟩ := hx
    exact ⟨j, ⟨hk, hj.trans_le hl⟩, hx⟩
  choose K hK using fun k => variation_increasing f hnull (U k) (hU k)
    (show 0 < ε / 4 * q k from mul_pos (by positivity) (hq k))
  let C (k : ℕ) := U k (K k)
  have hC (k j : ℕ) (hkj : k ≤ j) (n : ℕ) :
      variation (f n) (A j \ C k) ≤ ε / 4 * q k := by
    refine (variation_mono _ (T := U k (max (K k) (j + 1)) \ C k) ?_).trans
      (hK k _ (le_max_left _ _) n)
    intro x hx
    refine ⟨?_, hx.2⟩
    simp only [U, mem_iUnion, Finset.mem_Ico, exists_prop]
    exact ⟨j, ⟨hkj, (Nat.lt_succ_self j).trans_le (le_max_right _ _)⟩, hx.1⟩
  let F : ℕ → Set ℕ := Nat.rec (C 0) (fun k s => s ∩ C (k + 1))
  have hF (k : ℕ) : F (k + 1) = F k ∩ C (k + 1) := rfl
  have hFm : Antitone F := antitone_nat_of_succ_le fun k => by rw [hF]; exact inter_subset_left
  have hFC (k : ℕ) : F k ⊆ C k := by
    cases k with
    | zero => exact subset_rfl
    | succ k => rw [hF]; exact inter_subset_right
  have hFA (k : ℕ) : ∀ j ≥ k, ∀ n,
      variation (f n) (A j \ F k) ≤ ∑ i ∈ Finset.range (k + 1), ε / 4 * q i := by
    induction k with
    | zero => intro j hj n; simpa [F] using hC 0 j hj n
    | succ k ih =>
      intro j hj n
      rw [hF, Set.sdiff_inter, Finset.sum_range_succ]
      exact (variation_union_le _ _ _).trans
        (add_le_add (ih j (Nat.le_of_succ_le hj) n) (hC (k + 1) j hj n))
  have sum_q (a b : ℕ) : ∑ i ∈ Finset.Ico a b, q i ≤ 2 * q a := by
    have hh := geom_sum_Ico_le_of_lt_one (m := a) (n := b)
      (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have he : (1 / 2 : ℝ) ^ a / (1 - 1 / 2) = 2 * q a := by dsimp [q]; ring
    exact he ▸ hh
  have hfLarge (k : ℕ) : ε / 2 < variation (f (r k)) (F k) := by
    have hb : variation (f (r k)) (A k \ F k) ≤ ε / 2 := by
      refine (hFA k k le_rfl (r k)).trans ?_
      rw [← Finset.mul_sum, ← Nat.Ico_zero_eq_range]
      have hh := mul_le_mul_of_nonneg_left (sum_q 0 (k + 1)) (by positivity : 0 ≤ ε / 4)
      have hq0 : q 0 = 1 := pow_zero _
      rw [hq0] at hh
      linarith
    have hsubset : A k ⊆ F k ∪ (A k \ F k) :=
      Set.sdiff_subset_iff.mp Subset.rfl
    have hh := (variation_mono (f (r k)) hsubset).trans (variation_union_le _ _ _)
    linarith [hr k]
  have hfSmall (n k : ℕ) (hnk : n ≤ k) : variation (f n) (F k) ≤ 2 * q k := by
    refine (variation_mono _ (hFC k)).trans ((variation_finset_union_le _ _ _).trans ?_)
    refine (Finset.sum_le_sum fun j hj => hA j n (hnk.trans (Finset.mem_Ico.mp hj).1)).trans
      (sum_q k (K k))
  obtain ⟨k, hk⟩ := variation_decreasing f hnull F hFm (show 0 < ε / 4 by positivity)
  have hq_lim : Tendsto q atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  obtain ⟨L, hL⟩ := eventually_atTop.mp (hq_lim.eventually_lt_const (show 0 < ε / 8 by positivity))
  let m := max k (max (r k) L)
  have hkm : k ≤ m := le_max_left _ _
  have hrm : r k ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hLm : L ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hsplit : F k ⊆ F m ∪ (F k \ F m) :=
    Set.sdiff_subset_iff.mp Subset.rfl
  have hh := (variation_mono (f (r k)) hsplit).trans (variation_union_le _ _ _)
  linarith [hfLarge k, hfSmall (r k) m hrm, hk m hkm (r k), hL m hLm]

private def indicator (S : Set ℕ) : B := cut S 1

open scoped Classical in
private theorem indicator_apply (S : Set ℕ) (j : ℕ) :
    indicator S j = if j ∈ S then 1 else 0 := by
  simp [indicator, cut_apply]

private theorem norm_indicator_le (S : Set ℕ) : ‖indicator S‖ ≤ 1 := by
  classical
  apply (BoundedContinuousFunction.norm_le zero_le_one).2
  intro j
  rw [indicator_apply]
  split_ifs <;> simp

private def positiveValues (f : D) (a : B) : Set ℝ :=
  {r | ∃ x : B, (∀ j, |x j| ≤ a j) ∧ f x = r}

private def modulus (f : D) (a : B) : ℝ := sSup (positiveValues f a)

private theorem positiveValues_upper (f : D) (a : B) :
    ∀ r ∈ positiveValues f a, r ≤ ‖f‖ * ‖a‖ := by
  rintro _ ⟨x, hx, rfl⟩
  have hn : ‖x‖ ≤ ‖a‖ := (BoundedContinuousFunction.norm_le (norm_nonneg a)).mpr
    fun j => (by
      rw [Real.norm_eq_abs]
      exact (hx j).trans ((le_abs_self (a j)).trans (a.norm_coe_le_norm j)))
  exact (le_abs_self _).trans
    ((f.le_opNorm x).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg f)))

private theorem positiveValues_bdd (f : D) (a : B) :
    BddAbove (positiveValues f a) :=
  ⟨‖f‖ * ‖a‖, positiveValues_upper f a⟩

private theorem positiveValues_nonempty (f : D) {a : B} (ha : ∀ j, 0 ≤ a j) :
    (positiveValues f a).Nonempty :=
  ⟨0, 0, fun j => by simpa using ha j, map_zero f⟩

private theorem modulus_mono (f : D) {a b : B} (ha : ∀ j, 0 ≤ a j)
    (h : ∀ j, a j ≤ b j) : modulus f a ≤ modulus f b :=
  csSup_le_csSup (positiveValues_bdd f b) (positiveValues_nonempty f ha)
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, fun j => (hx j).trans (h j), rfl⟩)

private theorem modulus_nonneg (f : D) {a : B} (ha : ∀ j, 0 ≤ a j) :
    0 ≤ modulus f a :=
  le_csSup (positiveValues_bdd f a) ⟨0, fun j => by simpa using ha j, map_zero f⟩

private theorem modulus_le (f : D) {a : B} (ha : ∀ j, 0 ≤ a j) :
    modulus f a ≤ ‖f‖ * ‖a‖ :=
  csSup_le (positiveValues_nonempty f ha) (positiveValues_upper f a)

private theorem modulus_add (f : D) {a b : B}
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) :
    modulus f (a + b) = modulus f a + modulus f b := by
  have hn : ∀ j, 0 ≤ (a + b) j := fun j => add_nonneg (ha j) (hb j)
  apply le_antisymm
  · apply csSup_le (positiveValues_nonempty f hn)
    rintro _ ⟨x, hx, rfl⟩
    let p : ℕ → ℝ := fun j => max (-(a j)) (min (a j) (x j))
    have hp (j : ℕ) : |p j| ≤ a j := by
      exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [ha j]) (min_le_left _ _)⟩
    have hrem (j : ℕ) : |x j - p j| ≤ b j := by
      have hh := abs_le.mp (hx j)
      change -(a j + b j) ≤ x j ∧ x j ≤ a j + b j at hh
      dsimp [p]
      by_cases h₁ : x j ≤ a j
      · rw [min_eq_right h₁]
        by_cases h₂ : -(a j) ≤ x j
        · rw [max_eq_right h₂, sub_self, abs_zero]
          exact hb j
        · rw [max_eq_left (le_of_not_ge h₂)]
          exact abs_le.mpr ⟨by linarith [hh.1], by linarith [hb j]⟩
      · rw [min_eq_left (le_of_not_ge h₁), max_eq_right (by linarith [ha j])]
        exact abs_le.mpr ⟨by linarith [hb j], by linarith [hh.2]⟩
    let y : B := bounded p ‖a‖ fun j =>
      (hp j).trans ((le_abs_self _).trans (a.norm_coe_le_norm j))
    let z := x - y
    have hy : f y ≤ modulus f a := le_csSup (positiveValues_bdd f a) ⟨y, hp, rfl⟩
    have hz : f z ≤ modulus f b := le_csSup (positiveValues_bdd f b) ⟨z, hrem, rfl⟩
    have he : y + z = x := by dsimp [z]; abel
    rw [← he, map_add]
    exact add_le_add hy hz
  · refine add_le_of_le_sub_right ?_
    apply csSup_le (positiveValues_nonempty f ha)
    rintro _ ⟨x, hx, rfl⟩
    apply le_sub_iff_add_le.mpr
    rw [add_comm]
    apply le_sub_iff_add_le.mp
    apply csSup_le (positiveValues_nonempty f hb)
    rintro _ ⟨y, hy, rfl⟩
    apply le_sub_iff_add_le.mpr
    rw [add_comm, ← map_add]
    exact le_csSup (positiveValues_bdd f (a + b)) ⟨x + y,
      fun j => (abs_add_le (x j) (y j)).trans (add_le_add (hx j) (hy j)), rfl⟩

private theorem variation_le_modulus (f : D) (S : Set ℕ) :
    variation f S ≤ modulus f (indicator S) := by
  classical
  have hi (j : ℕ) : 0 ≤ indicator S j := by rw [indicator_apply]; split_ifs <;> norm_num
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (modulus_nonneg f hi)
  intro x hx
  change |f (cut S x)| ≤ modulus f (indicator S)
  apply abs_le'.mpr
  have h : ∀ j, |cut S x j| ≤ indicator S j := by
    intro j
    rw [indicator_apply, cut_apply]
    split_ifs with hj
    · simpa [hx, Real.norm_eq_abs] using x.norm_coe_le_norm j
    · exact le_of_eq abs_zero
  refine ⟨le_csSup (positiveValues_bdd f _) ⟨cut S x, h, rfl⟩, ?_⟩
  exact le_csSup (positiveValues_bdd f _)
    ⟨-(cut S x), fun j => by simpa using h j, map_neg _ _⟩

private theorem goldstine_finite (Ψ : StrongDual ℝ D) (f : ℕ → D)
    {C δ : ℝ} (hC : ‖Ψ‖ < C) (hδ : 0 < δ) (m : ℕ) :
    ∃ x : B, ‖x‖ ≤ C ∧ ∀ i ≤ m, |f i x - Ψ (f i)| < δ := by
  classical
  have hC0 : 0 < C := (norm_nonneg Ψ).trans_lt hC
  let F : B →L[ℝ] (Fin (m + 1) → ℝ) := ContinuousLinearMap.pi fun i => f i
  let y : Fin (m + 1) → ℝ := fun i => Ψ (f i)
  let U : Set B := Metric.closedBall 0 C
  have hmem : y ∈ closure (F '' U) := by
    by_contra hy
    have hc : Convex ℝ (closure (F '' U)) :=
      ((convex_closedBall (0 : B) C).linear_image F.toLinearMap).closure
    obtain ⟨θ, t, hθ, ht⟩ := geometric_hahn_banach_closed_point hc isClosed_closure hy
    let a : Fin (m + 1) → ℝ := fun i => θ (Pi.single i (1 : ℝ))
    have hθ_apply (z : Fin (m + 1) → ℝ) : θ z = ∑ i, z i * a i := by
      conv_lhs => rw [pi_eq_sum_univ' z]
      simp only [map_sum, map_smul, smul_eq_mul, a]
    let g : D := ∑ i : Fin (m + 1), a i • f i
    have hg (x : B) : g x = θ (F x) := by
      rw [hθ_apply]
      simp only [g, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
        smul_eq_mul, ContinuousLinearMap.pi_apply, F, mul_comm]
    have hgΨ : Ψ g = θ y := by
      rw [hθ_apply]
      simp only [g, map_sum, map_smul, smul_eq_mul, y, mul_comm]
    have hb (x : B) (hx : ‖x‖ ≤ C) : g x < t := by
      rw [hg]
      exact hθ _ (subset_closure ⟨x, by simpa [U, Metric.mem_closedBall, dist_zero_right], rfl⟩)
    have ht0 : 0 < t := by simpa using hb 0 (by simpa using hC0.le)
    have hgn : ‖g‖ ≤ t / C := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg ht0.le hC0.le)
      intro x hx
      have hu : ‖C • x‖ ≤ C := by simp [norm_smul, hx, Real.norm_eq_abs, abs_of_pos hC0]
      have hv : ‖C • (-x)‖ ≤ C := by simpa [smul_neg] using hu
      have h₁ := hb (C • x) hu
      have h₂ := hb (C • (-x)) hv
      rw [map_smul, smul_eq_mul] at h₁
      rw [map_smul, map_neg, smul_eq_mul] at h₂
      rw [Real.norm_eq_abs, le_div_iff₀ hC0, mul_comm, ← abs_of_pos hC0, ← abs_mul, abs_le']
      constructor <;> linarith
    have hle : Ψ g ≤ t := calc
      _ ≤ ‖Ψ g‖ := le_abs_self _
      _ ≤ ‖Ψ‖ * ‖g‖ := Ψ.le_opNorm g
      _ ≤ C * ‖g‖ := mul_le_mul_of_nonneg_right hC.le (norm_nonneg _)
      _ ≤ C * (t / C) := mul_le_mul_of_nonneg_left hgn hC0.le
      _ = t := by field_simp
    exact (not_lt_of_ge hle) (hgΨ ▸ ht)
  obtain ⟨z, ⟨x, hx, rfl⟩, hz⟩ := Metric.mem_closure_iff.mp hmem δ hδ
  refine ⟨x, by simpa [U, Metric.mem_closedBall, dist_zero_right] using hx, ?_⟩
  intro i hi
  let j : Fin (m + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
  have hj := dist_le_pi_dist (F x) y j
  rw [dist_comm] at hz
  have hh := hj.trans_lt hz
  simpa [F, y, j, Real.dist_eq] using hh

private theorem weak_null (f : ℕ → D)
    (hnull : ∀ x : B, Tendsto (fun n => f n x) atTop (𝓝 0))
    (Ψ : StrongDual ℝ D) : Tendsto (fun n => Ψ (f n)) atTop (𝓝 0) := by
  classical
  obtain ⟨M₀, hM₀⟩ := banach_steinhaus (g := f) fun x => by
    obtain ⟨c, hc⟩ := (hnull x).norm.bddAbove_range
    exact ⟨c, fun i => hc (mem_range_self i)⟩
  let M := max 1 M₀
  have hM : ∀ n, ‖f n‖ ≤ M := fun n => (hM₀ n).trans (le_max_right _ _)
  have hMpos : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  let C : ℝ := ‖Ψ‖ + 1
  have hC : ‖Ψ‖ < C := lt_add_of_pos_right _ zero_lt_one
  have hCpos : 0 < C := (norm_nonneg Ψ).trans_lt hC
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, δ, hδ, hctrl⟩ :=
    variation_finite_control f hnull (show 0 < ε / (16 * C) by positivity)
  let η := ε / (8 * M)
  have hη : 0 < η := by dsimp [η]; positivity
  let mass : B → ℝ := fun a => ∑ i ∈ Finset.range (N + 1), modulus (f i) a
  have hmass_add {a b : B} (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) :
      mass (a + b) = mass a + mass b := by
    simp only [mass, modulus_add _ ha hb, Finset.sum_add_distrib]
  have hmass_mono {a b : B} (ha : ∀ j, 0 ≤ a j) (hab : ∀ j, a j ≤ b j) :
      mass a ≤ mass b :=
    Finset.sum_le_sum fun i _ => modulus_mono (f i) ha hab
  let Q : B → ℝ := fun x => mass (x ^ 2)
  have hsq (x : B) (j : ℕ) : 0 ≤ (x ^ 2) j := by
    rw [BoundedContinuousFunction.pow_apply]
    exact sq_nonneg _
  have hQnonneg (x : B) : 0 ≤ Q x :=
    Finset.sum_nonneg fun i _ => modulus_nonneg (f i) (hsq x)
  have hQbound (x : B) (hx : ‖x‖ ≤ C) :
      Q x ≤ ∑ i ∈ Finset.range (N + 1), ‖f i‖ * C ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    refine (modulus_le (f i) (hsq x)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hx _)
  have hpar (x y : B) :
      Q (x - y) + 4 * Q ((1 / 2 : ℝ) • (x + y)) = 2 * Q x + 2 * Q y := by
    let z := ((1 / 2 : ℝ) • (x + y)) ^ 2
    have hpos : ∀ j, 0 ≤ (z + z) j := fun j => add_nonneg (hsq _ j) (hsq _ j)
    have hpos' : ∀ j, 0 ≤ ((z + z) + (z + z)) j := fun j => add_nonneg (hpos j) (hpos j)
    have hxpos : ∀ j, 0 ≤ (x ^ 2 + x ^ 2) j := fun j => add_nonneg (hsq _ j) (hsq _ j)
    have hypos : ∀ j, 0 ≤ (y ^ 2 + y ^ 2) j := fun j => add_nonneg (hsq _ j) (hsq _ j)
    have he : (x - y) ^ 2 + ((z + z) + (z + z)) = (x ^ 2 + x ^ 2) + (y ^ 2 + y ^ 2) := by
      ext j
      simp only [z, BoundedContinuousFunction.pow_apply, BoundedContinuousFunction.add_apply,
        BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.smul_apply, smul_eq_mul]
      ring
    have hp := congrArg mass he
    rw [hmass_add (hsq _) hpos', hmass_add hxpos hypos, hmass_add hpos hpos,
      hmass_add (hsq _) (hsq _), hmass_add (hsq x) (hsq x), hmass_add (hsq y) (hsq y)] at hp
    change Q (x - y) + ((Q _ + Q _) + (Q _ + Q _)) = _ at hp
    linarith only [hp]
  have hclose (x y : B) (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ C)
      (hq : Q (x - y) < δ * η ^ 2) (n : ℕ) : |f n (x - y)| ≤ ε / 4 := by
    let z := x - y
    let A : Set ℕ := {j | η ≤ |z j|}
    have hA : ∀ i ≤ N, variation (f i) A ≤ δ := by
      intro i hi
      have hs : ∀ j, 0 ≤ (z ^ 2 + z ^ 2) j := fun j => add_nonneg (hsq z j) (hsq z j)
      have hscaled : ∀ j, indicator A j ≤ ((η ^ 2)⁻¹ • z ^ 2) j := by
        intro j
        rw [indicator_apply, BoundedContinuousFunction.smul_apply,
          BoundedContinuousFunction.pow_apply, smul_eq_mul]
        have he : 0 < η ^ 2 := by positivity
        by_cases h : j ∈ A
        · rw [if_pos h, ← div_eq_inv_mul, le_div_iff₀ he, one_mul]
          change η ≤ |z j| at h
          nlinarith [pow_le_pow_left₀ hη.le h 2, sq_abs (z j)]
        · rw [if_neg h]
          positivity
      have hmodscale (p : D) (a : B) (r : ℝ) (hr : 0 < r)
          (ha : ∀ j, 0 ≤ a j) : modulus p (r • a) ≤ r * modulus p a := by
        apply csSup_le (positiveValues_nonempty p (fun j => mul_nonneg hr.le (ha j)))
        rintro _ ⟨v, hv, rfl⟩
        have hb : ∀ j, |(r⁻¹ • v) j| ≤ a j := by
          intro j
          rw [BoundedContinuousFunction.smul_apply, smul_eq_mul, abs_mul,
            abs_of_pos (inv_pos.mpr hr), ← div_eq_inv_mul, div_le_iff₀ hr, mul_comm]
          exact hv j
        have ht := le_csSup (positiveValues_bdd p a)
          (show p (r⁻¹ • v) ∈ positiveValues p a from ⟨_, hb, rfl⟩)
        rw [map_smul, smul_eq_mul, ← div_eq_inv_mul, div_le_iff₀ hr] at ht
        simpa only [modulus, mul_comm, mul_one] using ht
      have hiQ : modulus (f i) (z ^ 2) ≤ Q z :=
        Finset.single_le_sum (fun j _ => modulus_nonneg (f j) (hsq z))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
      have hp : 0 < η ^ 2 := by positivity
      calc
        _ ≤ modulus (f i) (indicator A) := variation_le_modulus _ _
        _ ≤ modulus (f i) ((η ^ 2)⁻¹ • z ^ 2) :=
          modulus_mono _ (fun j => by rw [indicator_apply]; split_ifs <;> norm_num) hscaled
        _ ≤ (η ^ 2)⁻¹ * modulus (f i) (z ^ 2) := hmodscale _ _ _ (inv_pos.mpr hp) (hsq z)
        _ ≤ (η ^ 2)⁻¹ * Q z := mul_le_mul_of_nonneg_left hiQ (by positivity)
        _ ≤ δ := by rw [← div_eq_inv_mul, div_le_iff₀ hp]; exact hq.le
    have hz : z = cut A z + cut Aᶜ z := by
      ext j
      by_cases hj : j ∈ A <;> simp [cut_apply, hj]
    have hzn : ‖z‖ ≤ 2 * C := by linarith [norm_sub_le x y]
    have hcomp : ‖cut Aᶜ z‖ ≤ η := by
      apply (BoundedContinuousFunction.norm_le hη.le).2
      intro j
      rw [cut_apply]
      by_cases hj : j ∈ A
      · simpa [hj] using hη.le
      · have hh : |z j| < η := lt_of_not_ge hj
        simpa [hj, Real.norm_eq_abs] using hh.le
    change ‖f n z‖ ≤ _
    conv_lhs => rw [hz, map_add]
    have h₁ := (apply_cut_le (f n) A z).trans (mul_le_mul
      (hctrl A hA n) hzn (norm_nonneg _) (by positivity : 0 ≤ ε / (16 * C)))
    have h₂ := ((f n).le_opNorm (cut Aᶜ z)).trans
      (mul_le_mul (hM n) hcomp (norm_nonneg _) hMpos.le)
    have he₁ : ε / (16 * C) * (2 * C) = ε / 8 := by field_simp [hCpos.ne'] <;> ring
    have he₂ : M * η = ε / 8 := by dsimp [η]; field_simp [hMpos.ne'] <;> ring
    rw [he₁] at h₁
    rw [he₂] at h₂
    linarith only [norm_add_le (f n (cut A z)) (f n (cut Aᶜ z)), h₁, h₂]
  let V : ℕ → Set B := fun k =>
    {x | ‖x‖ ≤ C ∧ ∀ i ≤ k, |f i x - Ψ (f i)| ≤ ε / 4}
  have hV (m : ℕ) : (V m).Nonempty := by
    obtain ⟨x, hx, hxx⟩ := goldstine_finite Ψ f hC (show 0 < ε / 4 by positivity) m
    exact ⟨x, hx, fun i hi => (hxx i hi).le⟩
  have hmid {m : ℕ} {x y : B} (hx : x ∈ V m) (hy : y ∈ V m) :
      (1 / 2 : ℝ) • (x + y) ∈ V m := by
    refine ⟨?_, fun i hi => ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (1 / 2 : ℝ))]
      linarith [norm_add_le x y, hx.1, hy.1]
    · rw [map_smul, map_add, smul_eq_mul]
      have hx' := abs_le.mp (hx.2 i hi)
      have hy' := abs_le.mp (hy.2 i hi)
      exact abs_le.mpr ⟨by linarith [hx'.1, hy'.1], by linarith [hx'.2, hy'.2]⟩
  have hlow (m : ℕ) : BddBelow (Q '' V m) :=
    ⟨0, by rintro _ ⟨x, _, rfl⟩; exact hQnonneg x⟩
  let a := fun m => sInf (Q '' V m)
  have habd : BddAbove (range a) := by
    refine ⟨∑ i ∈ Finset.range (N + 1), ‖f i‖ * C ^ 2, ?_⟩
    rintro _ ⟨m, rfl⟩
    obtain ⟨x, hx⟩ := hV m
    exact (csInf_le (hlow m) ⟨x, hx, rfl⟩).trans (hQbound x hx.1)
  let t := sSup (range a)
  let e := δ * η ^ 2 / 16
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := exists_lt_of_lt_csSup (range_nonempty a) (show t - e < t by linarith)
  have approx (m : ℕ) : ∃ x ∈ V m, Q x < t + e := by
    have hm : a m ≤ t := le_csSup habd (mem_range_self m)
    obtain ⟨_, ⟨x, hx, rfl⟩, hq⟩ :=
      exists_lt_of_csInf_lt ((hV m).image Q) (show a m < t + e by linarith)
    exact ⟨x, hx, hq⟩
  obtain ⟨x, hx, hqx⟩ := approx k
  have hall (n : ℕ) : |Ψ (f n) - f n x| ≤ ε / 2 := by
    obtain ⟨y, hy, hqy⟩ := approx (max k n)
    have hyk : y ∈ V k := ⟨hy.1, fun i hi => hy.2 i (hi.trans (le_max_left _ _))⟩
    have hqm : a k ≤ Q ((1 / 2 : ℝ) • (x + y)) :=
      csInf_le (hlow k) ⟨_, hmid hx hyk, rfl⟩
    have hqc : Q (x - y) < δ * η ^ 2 := by
      have hε₀ : 0 < δ * η ^ 2 := by positivity
      dsimp only [e] at hqx hqy hk
      linarith only [hpar x y, hqm, hqx, hqy, hk, hε₀]
    have hh := hclose x y hx.1 hy.1 hqc n
    rw [map_sub] at hh
    have hn := hy.2 n (le_max_right _ _)
    simpa only [abs_sub_comm] using
      (show |f n x - Ψ (f n)| ≤ ε / 2 by
        have habs := abs_add_le (f n x - f n y) (f n y - Ψ (f n))
        rw [sub_add_sub_cancel] at habs
        linarith only [habs, hh, hn])
  have hxlim := (tendsto_zero_iff_norm_tendsto_zero.mp (hnull x)).eventually_lt_const
    (show 0 < ε / 2 by positivity)
  filter_upwards [hxlim] with n hn
  rw [Real.dist_eq, sub_zero]
  have ht := abs_add_le (Ψ (f n) - f n x) (f n x)
  rw [sub_add_cancel] at ht
  rw [Real.norm_eq_abs] at hn
  linarith only [ht, hall n, hn]

private theorem ws_iff (K E : Type*) [RCLike K] [NormedAddCommGroup E] [NormedSpace K E] :
    OMA.S_mo_425811.HasWS K E ↔
    ∀ (f : ℕ → StrongDual K E) (g : StrongDual K E),
      (∀ Ψ : StrongDual K (StrongDual K E), Tendsto (fun n => Ψ (f n)) atTop (𝓝 (Ψ g))) ↔
      (∀ x : E, Tendsto (fun n => f n x) atTop (𝓝 (g x))) := by
  let p := (topDualPairing K (StrongDual K E)).flip
  have hp : Injective p := fun a b h =>
    (SeparatingDual.eq_iff_forall_dual_eq (R := K)).2 fun g =>
      congrArg (fun l : StrongDual K (StrongDual K E) →ₗ[K] K => l g) h
  unfold OMA.S_mo_425811.HasWS
  apply forall_congr' (fun f => forall_congr' (fun g => ?_))
  have hw := WeakBilin.tendsto_iff_forall_eval_tendsto p (l := atTop)
    (f := fun n => toWeakSpace K (StrongDual K E) (f n)) (x := toWeakSpace K _ g) hp
  have hs := tendsto_iff_forall_eval_tendsto_topDualPairing
    (f := fun n => StrongDual.toWeakDual (f n)) (x := StrongDual.toWeakDual g) (l := atTop)
  exact iff_congr hw hs

private theorem ws : OMA.S_mo_425811.HasWS ℝ B := by
  apply (ws_iff ℝ B).2
  intro f g
  constructor
  · intro h x
    exact h (NormedSpace.inclusionInDoubleDual ℝ B x)
  · intro h Ψ
    have hl (x : B) : Tendsto (fun n => (f n - g) x) atTop (𝓝 0) := by
      simpa only [ContinuousLinearMap.sub_apply, sub_self] using (h x).sub (tendsto_const_nhds (x := g x) (f := atTop))
    have hΨ := (weak_null (fun n => f n - g) hl Ψ).add
      (tendsto_const_nhds (x := Ψ g) (f := atTop))
    simpa only [map_sub, sub_add_cancel, zero_add] using hΨ

private theorem indicator_dist {S T : Set ℕ} (h : S ≠ T) :
    1 ≤ dist (indicator S) (indicator T) := by
  classical
  have he : ∃ j, ¬ (j ∈ S ↔ j ∈ T) := by
    by_contra! he
    exact h (Set.ext he)
  obtain ⟨j, hj⟩ := he
  have hnorm := (indicator S - indicator T).norm_coe_le_norm j
  rw [dist_eq_norm]
  by_cases hs : j ∈ S <;> by_cases ht : j ∈ T
  · exact (hj (iff_of_true hs ht)).elim
  · simpa [BoundedContinuousFunction.sub_apply, indicator_apply, hs, ht] using hnorm
  · simpa [BoundedContinuousFunction.sub_apply, indicator_apply, hs, ht] using hnorm
  · exact (hj (iff_of_false hs ht)).elim

private theorem notSeparable : ¬ TopologicalSpace.SeparableSpace B := by
  intro h
  let U : Set ℕ → Set B := fun S => Metric.ball (indicator S) (1 / 3)
  have hd : Pairwise (Disjoint on U) := by
    intro S T hne
    change Disjoint (U S) (U T)
    rw [Set.disjoint_left]
    intro z hS hT
    have hs := Metric.mem_ball.mp hS
    have ht := Metric.mem_ball.mp hT
    rw [dist_comm z (indicator S)] at hs
    have htri := dist_triangle (indicator S) z (indicator T)
    linarith [indicator_dist hne]
  haveI : Countable (Set ℕ) := hd.countable_of_isOpen_disjoint
    (fun _ => Metric.isOpen_ball) (fun _ => ⟨_, Metric.mem_ball_self (by norm_num)⟩)
  obtain ⟨u, hu⟩ := exists_injective_nat (Set ℕ)
  exact Function.cantor_injective u hu

private def coord (j : ℕ) : D :=
  LinearMap.mkContinuous
    { toFun := fun x : B => x j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    1 (by simpa using fun x : B => x.norm_coe_le_norm j)

private theorem norm_coord_le (j : ℕ) : ‖coord j‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by
    intro x
    change ‖x j‖ ≤ 1 * ‖x‖
    simpa using x.norm_coe_le_norm j)

private theorem ultrafilter_weak_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Ultrafilter ℕ) (a : ℕ → StrongDual ℝ E) (ha : ∀ n, ‖a n‖ ≤ 1) :
    ∃ g : StrongDual ℝ E, ∀ x : E, Tendsto (fun n => a n x) u (𝓝 (g x)) := by
  let b := fun n => StrongDual.toWeakDual (a n)
  obtain ⟨z, _, hz⟩ := IsCompact.ultrafilter_le_nhds
    (WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) 1) (u.map b) (by
      change Filter.map b (↑u : Filter ℕ) ≤ 𝓟 _
      rw [le_principal_iff, Filter.mem_map]
      exact Eventually.of_forall (fun n => by
        change a n ∈ Metric.closedBall (0 : StrongDual ℝ E) 1
        simpa [Metric.mem_closedBall, dist_zero_right] using ha n))
  have hb : Tendsto b (↑u : Filter ℕ) (𝓝 z) := hz
  exact ⟨WeakDual.toStrongDual z, fun x => (WeakDual.eval_continuous x).continuousAt.tendsto.comp hb⟩

private theorem notReflexive :
    ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ B) := by
  classical
  intro h
  obtain ⟨u, hu⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  obtain ⟨g, hg⟩ := ultrafilter_weak_limit (E := B) u coord norm_coord_le
  let t : ℕ → B := fun m => indicator (Ici m)
  have ht (m : ℕ) : g (t m) = 1 := by
    apply tendsto_nhds_unique (f := fun n : ℕ => coord n (t m)) (hg (t m))
    apply tendsto_const_nhds.congr'
    apply Filter.Eventually.filter_mono hu
    exact eventually_atTop.2 ⟨m, fun n hn => by
      change 1 = indicator (Ici m) n
      simp [indicator_apply, hn]⟩
  obtain ⟨Ψ, hΨ⟩ := ultrafilter_weak_limit (E := D) u
    (NormedSpace.inclusionInDoubleDual ℝ B ∘ t)
    (fun m => (NormedSpace.double_dual_bound ℝ B (t m)).trans (norm_indicator_le _))
  obtain ⟨x, hx⟩ := h Ψ
  have hx0 : x = 0 := by
    ext j
    change coord j x = 0
    change NormedSpace.inclusionInDoubleDual ℝ B x (coord j) = 0
    rw [hx]
    apply tendsto_nhds_unique (f := fun m : ℕ => (NormedSpace.inclusionInDoubleDual ℝ B
      (t m)) (coord j)) (hΨ (coord j))
    apply tendsto_const_nhds.congr'
    apply Filter.Eventually.filter_mono hu
    exact eventually_atTop.2 ⟨j + 1, fun m hm => by
      change 0 = indicator (Ici m) j
      have hlt : ¬ m ≤ j := by omega
      simp [indicator_apply, hlt]⟩
  have hΨg : Ψ g = 1 := by
    apply tendsto_nhds_unique (hΨ g)
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun m => (ht m).symm
  rw [← hx, hx0, NormedSpace.dual_def, map_zero] at hΨg
  norm_num at hΨg

private abbrev LiftR.{u} := ULift.{u} ℝ
private abbrev LiftB.{v} := ULift.{v} B

local instance : NormedField LiftR where
  dist_eq x y := NormedField.dist_eq x.down y.down
  norm_mul x y := norm_mul x.down y.down

local instance : StarRing LiftR where
  star := id
  star_involutive _ := rfl
  star_mul x y := mul_comm x y
  star_add _ _ := rfl

local instance liftRCLike.{u} : RCLike LiftR.{u} where
  lt_norm_lt a b ha hab := by
    obtain ⟨c, hc, hcc⟩ := DenselyNormedField.lt_norm_lt (α := ℝ) a b ha hab
    exact ⟨⟨c⟩, hc, hcc⟩
  re := ULift.ringEquiv.toAddMonoidHom
  im := 0
  I := 0
  I_re_ax := rfl
  I_mul_I_ax := Or.inl rfl
  re_add_im_ax z := by
    change (ULift.up z.down : LiftR.{u}) + 0 * 0 = z
    rw [mul_zero, add_zero]
  ofReal_re_ax _ := rfl
  ofReal_im_ax _ := rfl
  mul_re_ax z w := by
    change z.down * w.down = z.down * w.down - 0 * 0
    ring
  mul_im_ax z w := by
    change (0 : ℝ) = z.down * 0 + 0 * w.down
    ring
  conj_re_ax _ := rfl
  conj_im_ax _ := by change (0 : ℝ) = -0; simp
  conj_I_ax := by change (0 : LiftR) = -0; simp
  norm_sq_eq_def_ax z := by
    change ‖z.down‖ ^ 2 = z.down * z.down + 0 * 0
    simp only [Real.norm_eq_abs, sq, ← abs_mul, abs_mul_self, mul_zero, add_zero]
  mul_im_I_ax _ := by change (0 : ℝ) * 0 = 0; simp
  le_iff_re_im := (and_iff_left rfl).symm

local instance liftNormedSpace.{u,v} : NormedSpace LiftR.{u} LiftB.{v} where
  norm_smul_le c x := norm_smul_le c.down x.down

private abbrev LiftD.{u,v} := StrongDual LiftR.{u} LiftB.{v}

local instance liftedDualNormed : NormedAddCommGroup LiftD.{u,v} :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := LiftR) (𝕜₂ := LiftR)
    (E := LiftB) (F := LiftR)

local instance liftedDualSpace : NormedSpace LiftR.{u} LiftD.{u,v} :=
  ContinuousLinearMap.toNormedSpace (𝕜 := LiftR) (𝕜₂ := LiftR)
    (E := LiftB) (F := LiftR)

local instance liftedBidualNorm : Norm (StrongDual LiftR.{u} LiftD.{u,v}) :=
  ContinuousLinearMap.hasOpNorm (𝕜 := LiftR) (𝕜₂ := LiftR) (E := LiftD) (F := LiftR)

private def dualUp.{u,v} (f : D) : LiftD.{u,v} :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨f x.down⟩
      map_add' := fun x y => ULift.down_injective (map_add f x.down y.down)
      map_smul' := fun c x => ULift.down_injective (map_smul f c.down x.down) }
    ‖f‖ (fun x => f.le_opNorm x.down)

private def dualDown.{u,v} (f : LiftD.{u,v}) : D :=
  LinearMap.mkContinuous
    { toFun := fun x => (f ⟨x⟩).down
      map_add' := fun x y => congrArg ULift.down (map_add f ⟨x⟩ ⟨y⟩)
      map_smul' := fun c x => congrArg ULift.down (map_smul f ⟨c⟩ ⟨x⟩) }
    ‖f‖ (fun x => f.le_opNorm ⟨x⟩)

private theorem norm_dualUp.{u,v} (f : D) : ‖dualUp.{u,v} f‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun x => f.le_opNorm x.down

private theorem norm_dualDown.{u,v} (f : LiftD.{u,v}) : ‖dualDown f‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun x => f.le_opNorm ⟨x⟩

private theorem dualUp_down.{u,v} (f : LiftD.{u,v}) : dualUp (dualDown f) = f := by
  ext x
  rfl

private theorem dualDown_up.{u,v} (f : D) : dualDown (dualUp.{u,v} f) = f := by
  ext x
  rfl

private def bidualUp.{u,v} (Φ : StrongDual ℝ D) : StrongDual LiftR.{u} LiftD.{u,v} :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨Φ (dualDown f)⟩
      map_add' := fun f g => by
        apply ULift.down_injective
        change Φ (dualDown (f + g)) = Φ (dualDown f) + Φ (dualDown g)
        rw [← map_add]
        congr 1
      map_smul' := fun c f => by
        apply ULift.down_injective
        change Φ (dualDown (c • f)) = c.down • Φ (dualDown f)
        rw [← map_smul]
        congr 1 }
    ‖Φ‖ (fun f => (Φ.le_opNorm (dualDown f)).trans
      (mul_le_mul_of_nonneg_left (norm_dualDown f) (norm_nonneg Φ)))

private def bidualDown.{u,v} (Φ : StrongDual LiftR.{u} LiftD.{u,v}) : StrongDual ℝ D :=
  LinearMap.mkContinuous
    { toFun := fun f => (Φ (dualUp.{u,v} f)).down
      map_add' := fun f g => by
        change (Φ (dualUp (f + g))).down = (Φ (dualUp f)).down + (Φ (dualUp g)).down
        have he : dualUp.{u,v} (f + g) = dualUp f + dualUp g := by ext x; rfl
        rw [he, map_add]
        rfl
      map_smul' := fun c f => by
        change (Φ (dualUp (c • f))).down = c • (Φ (dualUp f)).down
        have he : dualUp.{u,v} (c • f) = (⟨c⟩ : LiftR.{u}) • dualUp f := by ext x; rfl
        rw [he, map_smul]
        rfl }
    ‖Φ‖ (fun f => (Φ.le_opNorm (dualUp.{u,v} f)).trans
      (mul_le_mul_of_nonneg_left (norm_dualUp f) (norm_nonneg Φ)))

private theorem lifted_ws.{u,v} : OMA.S_mo_425811.HasWS LiftR.{u} LiftB.{v} := by
  apply (ws_iff LiftR LiftB).2
  intro f g
  constructor
  · intro h x
    exact h (NormedSpace.inclusionInDoubleDual LiftR LiftB x)
  · intro h Φ
    have hd (x : B) : Tendsto (fun n => dualDown (f n) x) atTop (𝓝 (dualDown g x)) :=
      continuous_uliftDown.continuousAt.tendsto.comp (h ⟨x⟩)
    have hΦ := ((ws_iff ℝ B).1 ws _ _).2 hd (bidualDown Φ)
    have he (a : LiftD.{u,v}) : ULift.up (bidualDown Φ (dualDown a)) = Φ a := by
      change ULift.up ((Φ (dualUp (dualDown a))).down) = Φ a
      rw [dualUp_down]
    have hh : Tendsto (fun n => ULift.up (bidualDown Φ (dualDown (f n)))) atTop
        (𝓝 (ULift.up (bidualDown Φ (dualDown g)))) :=
      continuous_uliftUp.continuousAt.tendsto.comp hΦ
    rw [he g] at hh
    exact hh.congr' (Eventually.of_forall fun n => he (f n))

private theorem lifted_nonseparable.{v} : ¬ TopologicalSpace.SeparableSpace LiftB.{v} := by
  intro h
  apply notSeparable
  have hs : Surjective (ULift.down : LiftB.{v} → B) := fun x => ⟨⟨x⟩, rfl⟩
  exact hs.denseRange.separableSpace continuous_uliftDown

private theorem lifted_nonreflexive.{u,v} :
    ¬ Surjective (NormedSpace.inclusionInDoubleDual LiftR.{u} LiftB.{v}) := by
  intro h
  apply notReflexive
  intro Φ
  obtain ⟨x, hx⟩ := h (bidualUp.{u,v} Φ)
  refine ⟨x.down, ?_⟩
  ext f
  have he := congrArg (fun g : StrongDual LiftR.{u} LiftD.{u,v} => (g (dualUp f)).down) hx
  change f x.down = Φ (dualDown (dualUp.{u,v} f)) at he
  simpa only [NormedSpace.dual_def, dualDown_up] using he

end

end OMA.Mo425811

open OMA.Mo425811 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_425811.main) := by
  intro h
  letI := liftRCLike
  letI := liftNormedSpace
  exact lifted_nonreflexive (h LiftR LiftB lifted_nonseparable lifted_ws)
