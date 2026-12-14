import OMAStatements.S_mo_325476

namespace OMA.P_mo_325476

open OMA.S_mo_325476

/-! ### Linear-algebraic helpers -/

private lemma eq_of_mulVecLin_eq {K : Type*} [Field K] {m n : ℕ}
    {A B : Matrix (Fin m) (Fin n) K} (h : A.mulVecLin = B.mulVecLin) : A = B := by
  ext a b
  have h1 := congr_fun (congr_arg (fun f => f (Pi.single b (1 : K))) h) a
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using h1

private lemma sq_zero_iff_range_le_ker {K : Type*} [Field K] {w : ℕ}
    (X : Matrix (Fin w) (Fin w) K) :
    X * X = 0 ↔ LinearMap.range X.mulVecLin ≤ LinearMap.ker X.mulVecLin := by
  constructor
  · intro hsq y hy
    rcases hy with ⟨u, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, hsq,
      Matrix.mulVecLin_zero, LinearMap.zero_apply]
  · intro hle
    apply eq_of_mulVecLin_eq
    apply LinearMap.ext
    intro u
    have hmem : X.mulVecLin u ∈ LinearMap.ker X.mulVecLin := hle ⟨u, rfl⟩
    rw [LinearMap.mem_ker] at hmem
    simpa [Matrix.mulVecLin_mul, LinearMap.comp_apply] using hmem

private lemma rank_add_finrank_ker {K : Type*} [Field K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) :
    A.rank + Module.finrank K (LinearMap.ker A.mulVecLin) = n := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fin_fun] at h
  exact h

private lemma sq_zero_two_mul_rank_le {K : Type*} [Field K] {w : ℕ}
    {X : Matrix (Fin w) (Fin w) K} (hsq : X * X = 0) :
    2 * X.rank ≤ w := by
  have hle : LinearMap.range X.mulVecLin ≤ LinearMap.ker X.mulVecLin :=
    (sq_zero_iff_range_le_ker X).mp hsq
  have hfin : X.rank ≤ Module.finrank K (LinearMap.ker X.mulVecLin) :=
    Submodule.finrank_mono hle
  have hsum : X.rank + Module.finrank K (LinearMap.ker X.mulVecLin) = w :=
    rank_add_finrank_ker X
  omega

private lemma exists_submodule_between {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] {U V : Submodule K E} (hUV : U ≤ V) {k : ℕ}
    (hUk : Module.finrank K U ≤ k) (hkV : k ≤ Module.finrank K V) :
    ∃ W : Submodule K E, U ≤ W ∧ W ≤ V ∧ Module.finrank K W = k := by
  let U' : Submodule K V := U.comap V.subtype
  have hU'_fin : Module.finrank K U' = Module.finrank K U := by
    let eU : U' ≃ₗ[K] U :=
      { toFun := fun x => ⟨x.val.val, x.property⟩
        invFun := fun y => ⟨⟨y.val, hUV y.property⟩, y.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact LinearEquiv.finrank_eq eU
  rcases Submodule.exists_isCompl U' with ⟨C', hcompl⟩
  have hC'_sum : Module.finrank K U' + Module.finrank K C' = Module.finrank K V := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq U' C'
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h
    exact h.symm
  set m : ℕ := k - Module.finrank K U
  have hm_le : m ≤ Module.finrank K C' := by omega
  let b := Module.finBasis K C'
  let f : Fin m → E := fun t => ((b ⟨t.val, lt_of_lt_of_le t.isLt hm_le⟩ : C') : V)
  have hf_indep : LinearIndependent K f := by
    have hinj : Function.Injective (fun t : Fin m =>
        (⟨t.val, lt_of_lt_of_le t.isLt hm_le⟩ : Fin (Module.finrank K C'))) := by
      intro t₁ t₂ ht
      exact Fin.ext (by simpa using congr_arg Fin.val ht)
    have h1 : LinearIndependent K (fun t : Fin m => b ⟨t.val, lt_of_lt_of_le t.isLt hm_le⟩) :=
      b.linearIndependent.comp _ hinj
    have h2 : LinearIndependent K (fun t : Fin m =>
        ((b ⟨t.val, lt_of_lt_of_le t.isLt hm_le⟩ : C') : V)) :=
      h1.map' C'.subtype C'.ker_subtype
    exact h2.map' V.subtype V.ker_subtype
  let C : Submodule K E := Submodule.span K (Set.range f)
  have hC_fin : Module.finrank K C = m := by
    rw [finrank_span_eq_card hf_indep, Fintype.card_fin]
  have hC_le_C' : C ≤ C'.map V.subtype := by
    rw [Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    exact ⟨(b ⟨t.val, lt_of_lt_of_le t.isLt hm_le⟩ : C'),
      (b ⟨t.val, lt_of_lt_of_le t.isLt hm_le⟩).property, rfl⟩
  have hdisj : U ⊓ C = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxU, hxC⟩
    have hxC' : x ∈ C'.map V.subtype := hC_le_C' hxC
    rcases hxC' with ⟨y, hyC', rfl⟩
    have hyU' : y ∈ U' := hxU
    have hybot : y ∈ U' ⊓ C' := ⟨hyU', hyC'⟩
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hybot
    simp [hybot]
  refine ⟨U ⊔ C, le_sup_left, sup_le hUV (le_trans hC_le_C' (by
    rintro x ⟨y, _, rfl⟩; exact y.property)), ?_⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq U C
  rw [hdisj, finrank_bot, add_zero, hC_fin] at hsup
  omega

private lemma inM1Pos_iff_exists_submodule {K : Type*} [Field K] {v w : ℕ}
    (X : Matrix (Fin w) (Fin w) K) :
    InM1Pos v w X ↔
      ∃ W : Submodule K (Fin w → K),
        Module.finrank K W = v ∧
        LinearMap.range X.mulVecLin ≤ W ∧
        W ≤ LinearMap.ker X.mulVecLin := by
  constructor
  · rintro ⟨i, j, hij, hji, hj_inj⟩
    refine ⟨LinearMap.range j.mulVecLin, ?_, ?_, ?_⟩
    · have hker : LinearMap.ker j.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hj_inj
      have hsum := rank_add_finrank_ker j
      rw [hker, finrank_bot, add_zero] at hsum
      exact hsum
    · rintro y ⟨u, rfl⟩
      rw [← hji, Matrix.mulVecLin_mul, LinearMap.comp_apply]
      exact ⟨i.mulVecLin u, rfl⟩
    · rintro y ⟨u, rfl⟩
      rw [LinearMap.mem_ker, ← hji, Matrix.mulVecLin_mul, LinearMap.comp_apply,
        ← LinearMap.comp_apply (f := i.mulVecLin), ← Matrix.mulVecLin_mul, hij,
        Matrix.mulVecLin_zero, LinearMap.zero_apply, LinearMap.map_zero]
  · rintro ⟨W, hW_fin, hrange, hker⟩
    have hdim : Module.finrank K (Fin v → K) = Module.finrank K W := by
      rw [Module.finrank_fin_fun, hW_fin]
    let e : (Fin v → K) ≃ₗ[K] W := LinearEquiv.ofFinrankEq _ _ hdim
    let J : (Fin v → K) →ₗ[K] (Fin w → K) := W.subtype.comp e.toLinearMap
    let I : (Fin w → K) →ₗ[K] (Fin v → K) :=
      e.symm.toLinearMap.comp (X.mulVecLin.codRestrict W (fun u => hrange ⟨u, rfl⟩))
    let j : Matrix (Fin w) (Fin v) K := LinearMap.toMatrix' J
    let i : Matrix (Fin v) (Fin w) K := LinearMap.toMatrix' I
    have hj_lin : j.mulVecLin = J := Matrix.toLin'_toMatrix' J
    have hi_lin : i.mulVecLin = I := Matrix.toLin'_toMatrix' I
    refine ⟨i, j, ?_, ?_, ?_⟩
    · apply eq_of_mulVecLin_eq
      apply LinearMap.ext
      intro u
      rw [Matrix.mulVecLin_mul, hi_lin, hj_lin, Matrix.mulVecLin_zero, LinearMap.comp_apply,
        LinearMap.zero_apply]
      have hXJ : X.mulVecLin (J u) = 0 := hker (e u).property
      have hcod : X.mulVecLin.codRestrict W (fun x => hrange ⟨x, rfl⟩) (J u) = 0 := by
        apply Subtype.ext
        simpa using hXJ
      simp [I, hcod]
    · apply eq_of_mulVecLin_eq
      apply LinearMap.ext
      intro u
      rw [Matrix.mulVecLin_mul, hj_lin, hi_lin, LinearMap.comp_apply]
      simp [J, I]
    · intro u₁ u₂ hu
      have h1 : J u₁ = J u₂ := by
        rw [← hj_lin]
        exact hu
      have h2 : e u₁ = e u₂ := Subtype.ext h1
      exact e.injective h2

private lemma inM1Pos_iff_nilp {K : Type*} [Field K] {v w : ℕ} (hvw : v ≤ w)
    (X : Matrix (Fin w) (Fin w) K) :
    InM1Pos v w X ↔ InNilpOrbitClosure w (min v (w - v)) X := by
  rw [inM1Pos_iff_exists_submodule]
  constructor
  · rintro ⟨W, hW_fin, hrange, hker⟩
    have hsq : X * X = 0 := (sq_zero_iff_range_le_ker X).mpr (le_trans hrange hker)
    have hr1 : X.rank ≤ v := by
      rw [← hW_fin]
      exact Submodule.finrank_mono hrange
    have hr2 : X.rank ≤ w - v := by
      have hW_le : v ≤ Module.finrank K (LinearMap.ker X.mulVecLin) := by
        rw [← hW_fin]
        exact Submodule.finrank_mono hker
      have hsum := rank_add_finrank_ker X
      omega
    exact ⟨hsq, le_min hr1 hr2⟩
  · rintro ⟨hsq, hrank⟩
    have hUV : LinearMap.range X.mulVecLin ≤ LinearMap.ker X.mulVecLin :=
      (sq_zero_iff_range_le_ker X).mp hsq
    have hUk : Module.finrank K (LinearMap.range X.mulVecLin) ≤ v := le_trans hrank (min_le_left _ _)
    have hkV : v ≤ Module.finrank K (LinearMap.ker X.mulVecLin) := by
      have hsum := rank_add_finrank_ker X
      have hr2 : X.rank ≤ w - v := le_trans hrank (min_le_right _ _)
      omega
    rcases exists_submodule_between hUV hUk hkV with ⟨W, hUW, hWV, hWfin⟩
    exact ⟨W, hWfin, hUW, hWV⟩

private lemma not_inM1Pos_of_gt {K : Type*} [Field K] {v w : ℕ} (hwv : w < v)
    (X : Matrix (Fin w) (Fin w) K) : ¬ InM1Pos v w X := by
  rw [inM1Pos_iff_exists_submodule]
  rintro ⟨W, hW_fin, _, _⟩
  have hle : Module.finrank K W ≤ w := by
    have h := Submodule.finrank_le W
    rwa [Module.finrank_fin_fun] at h
  omega

private lemma surj_iff_transpose_inj {K : Type*} [Field K] {v w : ℕ}
    (A : Matrix (Fin v) (Fin w) K) :
    Function.Surjective A.mulVec ↔ Function.Injective A.transpose.mulVec := by
  have h1 : Function.Surjective A.mulVec ↔ A.rank = v := by
    constructor
    · intro hsurj
      have htop : LinearMap.range A.mulVecLin = ⊤ := LinearMap.range_eq_top.mpr hsurj
      show Module.finrank K (LinearMap.range A.mulVecLin) = v
      rw [htop, finrank_top, Module.finrank_fin_fun]
    · intro hrank
      have htop : LinearMap.range A.mulVecLin = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hrank)
      exact LinearMap.range_eq_top.mp htop
  have h2 : Function.Injective A.transpose.mulVec ↔ A.transpose.rank = v := by
    have hsum := rank_add_finrank_ker A.transpose
    constructor
    · intro hinj
      have hbot : LinearMap.ker A.transpose.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hinj
      rw [hbot, finrank_bot, add_zero] at hsum
      exact hsum
    · intro hrank
      have hker0 : Module.finrank K (LinearMap.ker A.transpose.mulVecLin) = 0 := by omega
      have hbot : LinearMap.ker A.transpose.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hker0
      exact LinearMap.ker_eq_bot.mp hbot
  rw [h1, h2, Matrix.rank_transpose]

private lemma inM1Neg_iff_inM1Pos_transpose {K : Type*} [Field K] {v w : ℕ}
    (X : Matrix (Fin w) (Fin w) K) :
    InM1Neg v w X ↔ InM1Pos v w X.transpose := by
  constructor
  · rintro ⟨i, j, hij, hji, hsurj⟩
    refine ⟨j.transpose, i.transpose, ?_, ?_, (surj_iff_transpose_inj i).mp hsurj⟩
    · rw [← Matrix.transpose_mul, hij, Matrix.transpose_zero]
    · rw [← Matrix.transpose_mul, hji]
  · rintro ⟨i, j, hij, hji, hinj⟩
    refine ⟨j.transpose, i.transpose, ?_, ?_, (surj_iff_transpose_inj j.transpose).mpr (by simpa using hinj)⟩
    · rw [← Matrix.transpose_mul, hij, Matrix.transpose_zero]
    · rw [← Matrix.transpose_mul, hji, Matrix.transpose_transpose]

private lemma nilp_transpose_iff {K : Type*} [Field K] {w r : ℕ}
    (X : Matrix (Fin w) (Fin w) K) :
    InNilpOrbitClosure w r X.transpose ↔ InNilpOrbitClosure w r X := by
  unfold InNilpOrbitClosure
  rw [Matrix.rank_transpose]
  constructor
  · rintro ⟨hsq, hr⟩
    refine ⟨?_, hr⟩
    have h := congr_arg Matrix.transpose hsq
    simpa [Matrix.transpose_mul] using h
  · rintro ⟨hsq, hr⟩
    refine ⟨?_, hr⟩
    rw [← Matrix.transpose_mul, hsq, Matrix.transpose_zero]

private lemma inM0_iff_nilp {K : Type*} [Field K] {v w : ℕ}
    (X : Matrix (Fin w) (Fin w) K) :
    InM0 v w X ↔ InNilpOrbitClosure w (min v (w / 2)) X := by
  constructor
  · rintro ⟨i, j, hij, hji⟩
    have hsq : X * X = 0 := by
      calc X * X = (j * i) * (j * i) := by rw [hji]
        _ = j * (i * j) * i := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hij, Matrix.mul_zero, Matrix.zero_mul]
    have hr1 : X.rank ≤ v := by
      rw [← hji]
      exact le_trans (Matrix.rank_mul_le_left j i) (Matrix.rank_le_width j)
    have hr2 : X.rank ≤ w / 2 := by
      have h2 := sq_zero_two_mul_rank_le hsq
      omega
    exact ⟨hsq, le_min hr1 hr2⟩
  · rintro ⟨hsq, hrank⟩
    set r : ℕ := X.rank
    have hrv : r ≤ v := le_trans hrank (min_le_left _ _)
    have hr2 : 2 * r ≤ w := sq_zero_two_mul_rank_le hsq
    have hrw : r ≤ w := by omega
    have hrm1 : InM1Pos r w X := (inM1Pos_iff_nilp hrw X).mpr ⟨hsq, by omega⟩
    rcases hrm1 with ⟨i₀, j₀, hij₀, hji₀, _⟩
    let i : Matrix (Fin v) (Fin w) K := Matrix.of fun a b =>
      if h : a.val < r then i₀ ⟨a.val, h⟩ b else 0
    let j : Matrix (Fin w) (Fin v) K := Matrix.of fun a b =>
      if h : b.val < r then j₀ a ⟨b.val, h⟩ else 0
    refine ⟨i, j, ?_, ?_⟩
    · ext a b
      simp only [Matrix.mul_apply, Matrix.zero_apply, i, j, Matrix.of_apply]
      by_cases ha : a.val < r
      · by_cases hb : b.val < r
        · simp only [dif_pos ha, dif_pos hb]
          have h := congr_fun (congr_fun hij₀ ⟨a.val, ha⟩) ⟨b.val, hb⟩
          simpa [Matrix.mul_apply] using h
        · simp [dif_pos ha, dif_neg hb]
      · simp [dif_neg ha]
    · ext a b
      simp only [Matrix.mul_apply, i, j, Matrix.of_apply]
      have hsum : ∑ c : Fin v,
            (if h : c.val < r then j₀ a ⟨c.val, h⟩ else 0) *
            (if h : c.val < r then i₀ ⟨c.val, h⟩ b else 0) =
          ∑ c : Fin r, j₀ a c * i₀ c b := by
        let emb : Fin r → Fin v := fun c => ⟨c.val, lt_of_lt_of_le c.isLt hrv⟩
        have hinj : Function.Injective emb := fun c₁ c₂ hc => Fin.ext (by simpa [emb] using congr_arg Fin.val hc)
        have hsub : Finset.univ.image emb ⊆ (Finset.univ : Finset (Fin v)) := Finset.subset_univ _
        have hzero : ∀ c ∈ (Finset.univ : Finset (Fin v)), c ∉ Finset.univ.image emb →
            (if h : c.val < r then j₀ a ⟨c.val, h⟩ else 0) *
            (if h : c.val < r then i₀ ⟨c.val, h⟩ b else 0) = 0 := by
          intro c _ hnot
          have hge : ¬ c.val < r := by
            intro hlt
            apply hnot
            exact Finset.mem_image.mpr ⟨⟨c.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
          simp [dif_neg hge]
        rw [← Finset.sum_subset hsub hzero, Finset.sum_image (fun x _ y _ h => hinj h)]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp [emb, c.isLt]
      rw [hsum]
      have h := congr_fun (congr_fun hji₀ a) b
      simpa [Matrix.mul_apply] using h

private lemma stdNilp_sq_and_rank (K : Type*) [Field K] {w r : ℕ} (h2r : 2 * r ≤ w) :
    stdNilp K w r * stdNilp K w r = 0 ∧ (stdNilp K w r).rank = r := by
  have hsq : stdNilp K w r * stdNilp K w r = 0 := by
    ext a c
    simp only [Matrix.mul_apply, Matrix.zero_apply, stdNilp, Matrix.of_apply]
    apply Finset.sum_eq_zero
    intro b _
    by_cases h1 : a.val < r ∧ b.val = a.val + r
    · have h2 : ¬ (b.val < r ∧ c.val = b.val + r) := by omega
      simp [if_pos h1, if_neg h2]
    · simp [if_neg h1]
  have hmulVec : ∀ (u : Fin w → K) (a : Fin w),
      (stdNilp K w r).mulVecLin u a =
        if h : a.val < r then u ⟨a.val + r, by omega⟩ else 0 := by
    intro u a
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, stdNilp, Matrix.of_apply]
    by_cases ha : a.val < r
    · rw [dif_pos ha]
      let b₀ : Fin w := ⟨a.val + r, by omega⟩
      rw [Finset.sum_eq_single b₀]
      · simp [b₀, ha]
      · intro b _ hb
        have hne : b.val ≠ a.val + r := fun heq => hb (Fin.ext heq)
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ b₀) hnot
    · rw [dif_neg ha]
      apply Finset.sum_eq_zero
      intro b _
      simp [ha]
  let e : (Fin r → K) →ₗ[K] LinearMap.range (stdNilp K w r).mulVecLin :=
    { toFun := fun z =>
        ⟨fun a => if h : a.val < r then z ⟨a.val, h⟩ else 0, by
          refine ⟨fun b => if h : r ≤ b.val ∧ b.val < 2 * r then z ⟨b.val - r, by omega⟩ else 0, ?_⟩
          funext a
          rw [hmulVec]
          by_cases ha : a.val < r
          · have hcond : r ≤ a.val + r ∧ a.val + r < 2 * r := by omega
            simp only [dif_pos ha, dif_pos hcond]
            congr 1; exact Fin.ext (by simp)
          · simp [dif_neg ha]⟩
      map_add' := fun z₁ z₂ => by
        apply Subtype.ext; funext a
        by_cases ha : a.val < r <;> simp [ha]
      map_smul' := fun c z => by
        apply Subtype.ext; funext a
        by_cases ha : a.val < r <;> simp [ha] }
  have he_bij : Function.Bijective e := by
    constructor
    · intro z₁ z₂ hz
      funext k
      have hk : (e z₁ : Fin w → K) ⟨k.val, by omega⟩ = (e z₂ : Fin w → K) ⟨k.val, by omega⟩ :=
        congr_fun (congr_arg Subtype.val hz) ⟨k.val, by omega⟩
      simpa [e, k.isLt] using hk
    · rintro ⟨y, ⟨u, rfl⟩⟩
      refine ⟨fun k => u ⟨k.val + r, by omega⟩, ?_⟩
      apply Subtype.ext; funext a
      change (if h : a.val < r then u ⟨a.val + r, by omega⟩ else 0) =
        (stdNilp K w r).mulVecLin u a
      rw [hmulVec]
  have hrank : (stdNilp K w r).rank = r := by
    have hfin := LinearEquiv.finrank_eq (LinearEquiv.ofBijective e he_bij)
    rw [Module.finrank_fin_fun] at hfin
    exact hfin.symm
  exact ⟨hsq, hrank⟩

/-! ### Parts 1–4 of `main` -/

private lemma part1 {K : Type*} [Field K] (v w : ℕ) (X : Matrix (Fin w) (Fin w) K) :
    (InM0 v w X ↔ InNilpOrbitClosure w (min v (w / 2)) X) ∧
    (v ≤ w → (InM1Pos v w X ↔ InNilpOrbitClosure w (min v (w - v)) X)) ∧
    (w < v → ¬ InM1Pos v w X) ∧
    (v ≤ w → (InM1Neg v w X ↔ InNilpOrbitClosure w (min v (w - v)) X)) ∧
    (w < v → ¬ InM1Neg v w X) ∧
    (v ≤ w → (InM1Pos v w X ↔ InM1Neg v w X)) ∧
    (v ≤ w → (InM1Pos v w X ↔ InM0 (min v (w - v)) w X)) := by
  have hm0 := inM0_iff_nilp (v := v) (w := w) X
  have hm1p : v ≤ w → (InM1Pos v w X ↔ InNilpOrbitClosure w (min v (w - v)) X) :=
    fun hvw => inM1Pos_iff_nilp hvw X
  have hnotp : w < v → ¬ InM1Pos v w X := fun hwv => not_inM1Pos_of_gt hwv X
  have hm1n : v ≤ w → (InM1Neg v w X ↔ InNilpOrbitClosure w (min v (w - v)) X) := by
    intro hvw
    rw [inM1Neg_iff_inM1Pos_transpose, inM1Pos_iff_nilp hvw, nilp_transpose_iff]
  have hnotn : w < v → ¬ InM1Neg v w X := by
    intro hwv
    rw [inM1Neg_iff_inM1Pos_transpose]
    exact not_inM1Pos_of_gt hwv X.transpose
  refine ⟨hm0, hm1p, hnotp, hm1n, hnotn, ?_, ?_⟩
  · intro hvw
    rw [hm1p hvw, hm1n hvw]
  · intro hvw
    rw [hm1p hvw, inM0_iff_nilp]
    have hmin : min (min v (w - v)) (w / 2) = min v (w - v) := by omega
    rw [hmin]

private lemma part2 {K : Type*} [Field K] (v w : ℕ) :
    ((∀ X : Matrix (Fin w) (Fin w) K, InM1Pos v w X ↔ InM0 v w X) ↔ 2 * v ≤ w + 1) ∧
    (∀ r : ℕ, 2 * r ≤ w →
      stdNilp K w r * stdNilp K w r = 0 ∧ (stdNilp K w r).rank = r) := by
  refine ⟨?_, fun r h2r => stdNilp_sq_and_rank K h2r⟩
  constructor
  · intro hall
    by_contra hgt
    have hlt : w + 1 < 2 * v := by omega
    by_cases hvw : v ≤ w
    · have hhalf : 2 * (w / 2) ≤ w := by omega
      have hstd := stdNilp_sq_and_rank K hhalf
      have hin0 : InM0 v w (stdNilp K w (w / 2)) := by
        rw [inM0_iff_nilp]
        exact ⟨hstd.1, by rw [hstd.2]; omega⟩
      have hin1 : InM1Pos v w (stdNilp K w (w / 2)) := (hall _).mpr hin0
      rw [inM1Pos_iff_nilp hvw] at hin1
      have hrle : w / 2 ≤ min v (w - v) := by rw [← hstd.2]; exact hin1.2
      omega
    · have hwv : w < v := by omega
      have hin0 : InM0 v w (0 : Matrix (Fin w) (Fin w) K) := by
        rw [inM0_iff_nilp]
        exact ⟨by simp, by simp⟩
      exact not_inM1Pos_of_gt hwv 0 ((hall 0).mpr hin0)
  · intro h2v X
    have hvw : v ≤ w := by omega
    rw [inM1Pos_iff_nilp hvw, inM0_iff_nilp]
    have hmin : min v (w - v) = min v (w / 2) := by omega
    rw [hmin]

private lemma part3 {K : Type*} [Field K] (v w : ℕ) (X : Matrix (Fin w) (Fin w) K) (hvw : v ≤ w) :
    (InM1Pos v w X ↔ InM1Neg (w - v) w X) ∧
    (w ≤ 2 * v →
      (InM1Pos v w X ↔ InM0 (w - v) w X) ∧
      (InM1Pos (w - v) w X ↔ InM0 (w - v) w X)) ∧
    (InM1Pos v w X ↔
      ∃ W : Submodule K (Fin w → K),
        Module.finrank K W = v ∧
        LinearMap.range X.mulVecLin ≤ W ∧
        W ≤ LinearMap.ker X.mulVecLin) := by
  have hwv' : w - v ≤ w := Nat.sub_le w v
  refine ⟨?_, ?_, inM1Pos_iff_exists_submodule X⟩
  · rw [(part1 v w X).2.1 hvw, (part1 (w - v) w X).2.2.2.1 hwv']
    have hmin : min v (w - v) = min (w - v) (w - (w - v)) := by omega
    rw [hmin]
  · intro hw2v
    constructor
    · rw [(part1 v w X).2.1 hvw, inM0_iff_nilp]
      have hmin : min v (w - v) = min (w - v) (w / 2) := by omega
      rw [hmin]
    · exact (part2 (K := K) (w - v) w).1.mpr (by omega) X

private lemma part4 {K : Type*} [Field K] :
    (∀ X : Matrix (Fin 6) (Fin 6) K, InM0 4 6 X ↔ InNilpOrbitClosure 6 3 X) ∧
    (∀ X : Matrix (Fin 6) (Fin 6) K, InM1Pos 4 6 X ↔ InNilpOrbitClosure 6 2 X) ∧
    (InM0 4 6 (stdNilp K 6 3) ∧ ¬ InM1Pos 4 6 (stdNilp K 6 3)) ∧
    (∀ X : Matrix (Fin 6) (Fin 6) K,
      (InM1Pos 4 6 X ↔ InM1Neg 2 6 X) ∧ (InM1Neg 2 6 X ↔ InM0 2 6 X)) := by
  have h46_0 : ∀ X : Matrix (Fin 6) (Fin 6) K, InM0 4 6 X ↔ InNilpOrbitClosure 6 3 X :=
    fun X => (part1 4 6 X).1
  have h46_1 : ∀ X : Matrix (Fin 6) (Fin 6) K, InM1Pos 4 6 X ↔ InNilpOrbitClosure 6 2 X :=
    fun X => (part1 4 6 X).2.1 (by omega)
  refine ⟨h46_0, h46_1, ?_, ?_⟩
  · have hstd := stdNilp_sq_and_rank K (w := 6) (r := 3) (by omega)
    constructor
    · exact (h46_0 _).mpr ⟨hstd.1, le_of_eq hstd.2⟩
    · intro h1
      have hle := ((h46_1 _).mp h1).2
      rw [hstd.2] at hle
      omega
  · intro X
    have hrefl : InM1Pos 4 6 X ↔ InM1Neg 2 6 X := (part3 4 6 X (by omega)).1
    have h26 : InM1Neg 2 6 X ↔ InM0 2 6 X := by
      rw [← (part1 2 6 X).2.2.2.2.2.1 (by omega)]
      exact (part2 (K := K) 2 6).1.mpr (by omega) X
    exact ⟨hrefl, h26⟩

end OMA.P_mo_325476

theorem OMA.solution : type_of% @OMA.S_mo_325476.main :=
  ⟨fun v w X => OMA.P_mo_325476.part1 v w X,
   fun v w => OMA.P_mo_325476.part2 v w,
   fun v w X hvw => OMA.P_mo_325476.part3 v w X hvw,
   OMA.P_mo_325476.part4⟩
