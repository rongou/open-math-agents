import OMAStatements.S_mo_35795

namespace OMA.P_mo_35795

open OMA.S_mo_35795

private theorem finset_sum_mul {ι K : Type*} [NonUnitalNonAssocSemiring K]
    (s : Finset ι) (f : ι → K) (a : K) :
    (∑ i ∈ s, f i) * a = ∑ i ∈ s, f i * a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => simp [Finset.sum_insert hx, add_mul, ih]

private theorem finset_mul_sum {ι K : Type*} [NonUnitalNonAssocSemiring K]
    (s : Finset ι) (f : ι → K) (a : K) :
    a * (∑ i ∈ s, f i) = ∑ i ∈ s, a * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => simp [Finset.sum_insert hx, mul_add, ih]

private theorem finset_sum_le_sum {ι K : Type*} [Field K] [LinearOrder K]
    [IsOrderedRing K]
    {s : Finset ι} {f g : ι → K} (h : ∀ i ∈ s, f i ≤ g i) :
    ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact add_le_add (h x (Finset.mem_insert_self x s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private theorem finset_prod_nonneg {ι K : Type*} [CommSemiring K] [LinearOrder K]
    [IsStrictOrderedRing K]
    {s : Finset ι} {f : ι → K} (h : ∀ i ∈ s, 0 ≤ f i) :
    0 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx]
    exact mul_nonneg (h x (Finset.mem_insert_self x s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private theorem finset_sum_inter_add_sdiff {ι K : Type*} [DecidableEq ι] [AddCommMonoid K]
    (s t : Finset ι) (f : ι → K) :
    (∑ i ∈ s ∩ t, f i) + (∑ i ∈ s \ t, f i) = ∑ i ∈ s, f i := by
  have hdisj : Disjoint (s ∩ t) (s \ t) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  have hunion : (s ∩ t) ∪ (s \ t) = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases ht : x ∈ t <;> simp [ht]
  rw [← Finset.sum_union hdisj, hunion]

/-! ### Section 1: Subset Sum Bound for Dominant Weights and Part 1 -/

private theorem card_filter_lt {m k : ℕ} (hk : k ≤ m) :
    (Finset.univ.filter (fun j : Fin m => j.1 < k)).card = k := by
  have hbij : (Finset.univ.filter (fun j : Fin m => j.1 < k)).card =
      (Finset.univ : Finset (Fin k)).card := by
    refine Finset.card_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ hab
      exact Fin.ext (by simpa using congrArg Fin.val hab)
    · intro t _
      refine ⟨⟨t.1, lt_of_lt_of_le t.2 hk⟩, ?_, rfl⟩
      simp [t.2]
  rw [hbij, Finset.card_univ, Fintype.card_fin]

private theorem sum_subset_le_prefix_sum {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    {m : ℕ} {lam : Weight K m} (hdom : IsDominant lam) (S : Finset (Fin m)) :
    ∑ i ∈ S, lam i ≤ ∑ j : Fin m, if j.1 < S.card then lam j else 0 := by
  classical
  let P : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => j.1 < S.card)
  have hP_sum : (∑ j : Fin m, if j.1 < S.card then lam j else 0) = ∑ j ∈ P, lam j := by
    rw [Finset.sum_filter]
  rw [hP_sum]
  by_cases hSc : S.card = 0
  · have hS0 : S = ∅ := Finset.card_eq_zero.mp hSc
    have hP0 : P = ∅ := by
      ext j; simp [P, hSc]
    rw [hS0, hP0]
  · have hSpos : 0 < S.card := Nat.pos_of_ne_zero hSc
    have hSm : S.card ≤ m := by
      simpa [Fintype.card_fin] using Finset.card_le_univ S
    have hP_card : P.card = S.card := card_filter_lt hSm
    have hcard_diff : (S \ P).card = (P \ S).card := by
      have h1 := Finset.card_inter_add_card_sdiff S P
      have h2 := Finset.card_inter_add_card_sdiff P S
      rw [Finset.inter_comm] at h2
      omega
    have hS_split := (finset_sum_inter_add_sdiff S P lam).symm
    have hP_split := (finset_sum_inter_add_sdiff P S lam).symm
    rw [Finset.inter_comm] at hP_split
    rw [hS_split, hP_split]
    let piv : Fin m := ⟨S.card - 1, by omega⟩
    have hle : ∑ i ∈ S \ P, lam i ≤ ∑ _ ∈ S \ P, lam piv := by
      refine finset_sum_le_sum (fun i hi => ?_)
      have hnotP : ¬ (i.1 < S.card) := by
        intro hlt
        exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
      have hpiv_le : piv ≤ i := by
        change S.card - 1 ≤ i.1; omega
      exact hdom piv i hpiv_le
    have hge : ∑ _ ∈ P \ S, lam piv ≤ ∑ j ∈ P \ S, lam j := by
      refine finset_sum_le_sum (fun j hj => ?_)
      have hltP : j.1 < S.card := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2
      have hj_le : j ≤ piv := by
        change j.1 ≤ S.card - 1; omega
      exact hdom j piv hj_le
    have hconst : (∑ _ ∈ S \ P, lam piv) = ∑ _ ∈ P \ S, lam piv := by
      rw [Finset.sum_const, Finset.sum_const, hcard_diff]
    exact add_le_add le_rfl (le_trans hle (hconst ▸ hge))

private theorem part1_weyl_majorized {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    {m : ℕ} (lam mu : Weight K m) (hdom : IsDominant lam) (hconv : InWeylConvHull lam mu) :
    IsMajorized mu lam := by
  classical
  rcases hconv with ⟨k, c, σ, hc_nonneg, hc_sum, hmu⟩
  constructor
  · calc ∑ i : Fin m, mu i
        = ∑ i : Fin m, ∑ t : Fin k, c t * lam (σ t i) := by
            refine Finset.sum_congr rfl (fun i _ => hmu i)
      _ = ∑ t : Fin k, ∑ i : Fin m, c t * lam (σ t i) := Finset.sum_comm
      _ = ∑ t : Fin k, c t * ∑ i : Fin m, lam (σ t i) := by
            refine Finset.sum_congr rfl (fun t _ => (finset_mul_sum _ _ _).symm)
      _ = ∑ t : Fin k, c t * ∑ i : Fin m, lam i := by
            refine Finset.sum_congr rfl (fun t _ => ?_)
            rw [Fintype.sum_equiv (σ t) (fun i => lam (σ t i)) lam (fun _ => rfl)]
      _ = (∑ t : Fin k, c t) * ∑ i : Fin m, lam i := (finset_sum_mul _ _ _).symm
      _ = ∑ i : Fin m, lam i := by rw [hc_sum, one_mul]
  · intro S
    let rhs : K := ∑ j : Fin m, if j.1 < S.card then lam j else 0
    calc ∑ i ∈ S, mu i
        = ∑ i ∈ S, ∑ t : Fin k, c t * lam (σ t i) := by
            refine Finset.sum_congr rfl (fun i _ => hmu i)
      _ = ∑ t : Fin k, ∑ i ∈ S, c t * lam (σ t i) := Finset.sum_comm
      _ = ∑ t : Fin k, c t * ∑ i ∈ S, lam (σ t i) := by
            refine Finset.sum_congr rfl (fun t _ => (finset_mul_sum _ _ _).symm)
      _ ≤ ∑ t : Fin k, c t * rhs := by
            refine finset_sum_le_sum (fun t _ => ?_)
            refine mul_le_mul_of_nonneg_left ?_ (hc_nonneg t)
            have himg : (∑ i ∈ S, lam (σ t i)) = ∑ j ∈ S.image (σ t), lam j := by
              rw [Finset.sum_image (fun a _ b _ h => (σ t).injective h)]
            rw [himg]
            have hcard : (S.image (σ t)).card = S.card :=
              Finset.card_image_of_injective S (σ t).injective
            have hbound := sum_subset_le_prefix_sum hdom (S.image (σ t))
            simpa [rhs, hcard] using hbound
      _ = (∑ t : Fin k, c t) * rhs := (finset_sum_mul _ _ _).symm
      _ = rhs := by rw [hc_sum, one_mul]

/-! ### Section 2: Part 2 — General Rank-$n$ Levi Branching Sandwich and Box Vertices -/

private theorem sum_fin_succ {K : Type*} [AddCommMonoid K] {n : ℕ} (f : Fin (n + 1) → K) :
    ∑ j : Fin (n + 1), f j = (∑ i : Fin n, f i.castSucc) + f (Fin.last n) := by
  classical
  have huniv : (Finset.univ : Finset (Fin (n + 1))) =
      insert (Fin.last n) (Finset.univ.image Fin.castSucc) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
    refine Fin.lastCases (Or.inl rfl) (fun k => Or.inr ⟨k, rfl⟩) j
  have hnotmem : Fin.last n ∉ Finset.univ.image (Fin.castSucc : Fin n → Fin (n + 1)) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun k hk => Fin.castSucc_ne_last k hk
  rw [huniv, Finset.sum_insert hnotmem, Finset.sum_image (fun a _ b _ h => Fin.castSucc_inj.mp h),
      add_comm]

private theorem sum_fin_succAbove {K : Type*} [AddCommMonoid K] {n : ℕ}
    (f : Fin (n + 1) → K) (k : Fin (n + 1)) :
    (∑ i : Fin n, f (k.succAbove i)) + f k = ∑ j : Fin (n + 1), f j := by
  classical
  have huniv : (Finset.univ : Finset (Fin (n + 1))) =
      insert k (Finset.univ.image k.succAbove) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
    by_cases hjk : j = k
    · exact Or.inl hjk
    · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hjk
      exact Or.inr ⟨i, hi⟩
  have hnotmem : k ∉ Finset.univ.image k.succAbove := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun i => Fin.succAbove_ne k i
  rw [huniv, Finset.sum_insert hnotmem,
      Finset.sum_image (fun a _ b _ h => Fin.succAbove_right_injective h), add_comm]

private theorem minimalCosetRep_dom_interlacing {K : Type*} [Field K] [LinearOrder K]
    [IsOrderedRing K] {n : ℕ} {lam : Weight K (n + 1)} (hdom : IsDominant lam) (k : Fin (n + 1)) :
    IsLeviDominant (minimalCosetRep lam k) ∧ IsInterlacing (minimalCosetRep lam k) lam := by
  constructor
  · intro i j hij
    simp only [minimalCosetRep, Fin.snoc_castSucc]
    exact hdom (k.succAbove i) (k.succAbove j) (Fin.succAbove_le_succAbove_iff.mpr hij)
  · constructor
    · rw [sum_fin_succ]
      simp only [minimalCosetRep, Fin.snoc_castSucc, Fin.snoc_last]
      exact sum_fin_succAbove lam k
    · intro i
      simp only [minimalCosetRep, Fin.snoc_castSucc]
      by_cases hik : i.castSucc < k
      · have h1 : k.succAbove i = i.castSucc := Fin.succAbove_of_castSucc_lt k i hik
        rw [h1]
        exact ⟨hdom i.castSucc i.succ (Fin.le_of_lt (Fin.castSucc_lt_succ)), le_rfl⟩
      · have h1 : k.succAbove i = i.succ := Fin.succAbove_of_le_castSucc k i (le_of_not_gt hik)
        rw [h1]
        exact ⟨le_rfl, hdom i.castSucc i.succ (Fin.le_of_lt (Fin.castSucc_lt_succ))⟩

private theorem minCosetConvHull_interlacing {K : Type*} [Field K] [LinearOrder K]
    [IsOrderedRing K] {n : ℕ} {lam mu : Weight K (n + 1)} (hdom : IsDominant lam)
    (hconv : InMinCosetConvHull lam mu) : IsInterlacing mu lam := by
  rcases hconv with ⟨c, hc_nonneg, hc_sum, hmu⟩
  constructor
  · calc ∑ i : Fin (n + 1), mu i
        = ∑ i : Fin (n + 1), ∑ k : Fin (n + 1), c k * minimalCosetRep lam k i := by
            refine Finset.sum_congr rfl (fun i _ => hmu i)
      _ = ∑ k : Fin (n + 1), ∑ i : Fin (n + 1), c k * minimalCosetRep lam k i := Finset.sum_comm
      _ = ∑ k : Fin (n + 1), c k * ∑ i : Fin (n + 1), minimalCosetRep lam k i := by
            refine Finset.sum_congr rfl (fun k _ => (finset_mul_sum _ _ _).symm)
      _ = ∑ k : Fin (n + 1), c k * ∑ i : Fin (n + 1), lam i := by
            refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [(minimalCosetRep_dom_interlacing hdom k).2.1]
      _ = (∑ k : Fin (n + 1), c k) * ∑ i : Fin (n + 1), lam i := (finset_sum_mul _ _ _).symm
      _ = ∑ i : Fin (n + 1), lam i := by rw [hc_sum, one_mul]
  · intro i
    constructor
    · calc lam i.succ
          = (∑ k : Fin (n + 1), c k) * lam i.succ := by rw [hc_sum, one_mul]
        _ = ∑ k : Fin (n + 1), c k * lam i.succ := finset_sum_mul _ _ _
        _ ≤ ∑ k : Fin (n + 1), c k * minimalCosetRep lam k i.castSucc := by
            refine finset_sum_le_sum (fun k _ =>
              mul_le_mul_of_nonneg_left ((minimalCosetRep_dom_interlacing hdom k).2.2 i).1 (hc_nonneg k))
        _ = mu i.castSucc := (hmu i.castSucc).symm
    · calc mu i.castSucc
          = ∑ k : Fin (n + 1), c k * minimalCosetRep lam k i.castSucc := hmu i.castSucc
        _ ≤ ∑ k : Fin (n + 1), c k * lam i.castSucc := by
            refine finset_sum_le_sum (fun k _ =>
              mul_le_mul_of_nonneg_left ((minimalCosetRep_dom_interlacing hdom k).2.2 i).2 (hc_nonneg k))
        _ = (∑ k : Fin (n + 1), c k) * lam i.castSucc := (finset_sum_mul _ _ _).symm
        _ = lam i.castSucc := by rw [hc_sum, one_mul]

private theorem interlacing_leviDom_and_majorized {K : Type*} [Field K] [LinearOrder K]
    [IsOrderedRing K] {n : ℕ} {lam mu : Weight K (n + 1)} (hdom : IsDominant lam)
    (hint : IsInterlacing mu lam) : IsLeviDominant mu ∧ IsMajorized mu lam := by
  classical
  constructor
  · intro i j hij
    by_cases heq : i = j
    · subst heq; exact le_rfl
    · have hlt : i < j := lt_of_le_of_ne hij heq
      have hsucc_le : i.succ ≤ j.castSucc := by
        change i.1 + 1 ≤ j.1; exact hlt
      exact le_trans (hint.2 j).2 (le_trans (hdom i.succ j.castSucc hsucc_le) (hint.2 i).1)
  · refine ⟨hint.1, fun S => ?_⟩
    by_cases hlast : Fin.last n ∈ S
    · let T : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => k.castSucc ∉ S)
      have hSc_eq : Finset.univ \ S = T.image Fin.castSucc := by
        ext j
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, T,
          Finset.mem_filter]
        constructor
        · intro hj
          refine Fin.lastCases (fun h => False.elim (h hlast)) (fun k hk => ⟨k, hk, rfl⟩) j hj
        · rintro ⟨k, hk, rfl⟩; exact hk
      have hsum_split : (∑ i ∈ S, mu i) + (∑ i ∈ Finset.univ \ S, mu i) = ∑ i : Fin (n + 1), mu i := by
        rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
      have hSc_sum : (∑ i ∈ Finset.univ \ S, mu i) = ∑ k ∈ T, mu k.castSucc := by
        rw [hSc_eq, Finset.sum_image (fun a _ b _ h => Fin.castSucc_inj.mp h)]
      have hSc_ge : ∑ k ∈ T, lam k.succ ≤ ∑ k ∈ T, mu k.castSucc :=
        finset_sum_le_sum (fun k _ => (hint.2 k).1)
      let U : Finset (Fin (n + 1)) := Finset.univ \ (T.image Fin.succ)
      have hU_split : (∑ j ∈ T.image Fin.succ, lam j) + (∑ j ∈ U, lam j) =
          ∑ j : Fin (n + 1), lam j := by
        rw [add_comm, Finset.sum_sdiff (Finset.subset_univ (T.image Fin.succ))]
      have hT_succ_sum : (∑ j ∈ T.image Fin.succ, lam j) = ∑ k ∈ T, lam k.succ := by
        rw [Finset.sum_image (fun a _ b _ h => Fin.succ_inj.mp h)]
      have hle_U : ∑ i ∈ S, mu i ≤ ∑ j ∈ U, lam j := by
        have h1 : ∑ i ∈ S, mu i = (∑ i : Fin (n + 1), mu i) - ∑ k ∈ T, mu k.castSucc := by
          rw [← hsum_split, hSc_sum, add_sub_cancel_right]
        have h2 : ∑ j ∈ U, lam j = (∑ j : Fin (n + 1), lam j) - ∑ k ∈ T, lam k.succ := by
          rw [← hU_split, hT_succ_sum, add_sub_cancel_left]
        rw [h1, h2, hint.1]
        exact sub_le_sub_left hSc_ge _
      have hU_card : U.card = S.card := by
        have h1 : (Finset.univ \ S).card + S.card = n + 1 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
          have : S.card ≤ n + 1 := by simpa [Fintype.card_fin] using Finset.card_le_univ S
          omega
        have h2 : (Finset.univ \ S).card = T.card := by
          rw [hSc_eq, Finset.card_image_of_injective _ (Fin.castSucc_injective n)]
        have h3 : U.card + (T.image Fin.succ).card = n + 1 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
          have : (T.image Fin.succ).card ≤ n + 1 := by
            simpa [Fintype.card_fin] using Finset.card_le_univ (T.image Fin.succ)
          omega
        have h4 : (T.image Fin.succ).card = T.card :=
          Finset.card_image_of_injective _ (Fin.succ_injective n)
        omega
      have hbound := sum_subset_le_prefix_sum hdom U
      rw [hU_card] at hbound
      exact le_trans hle_U hbound
    · have hS_le : ∑ i ∈ S, mu i ≤ ∑ i ∈ S, lam i := by
        refine finset_sum_le_sum (fun i hi => ?_)
        refine Fin.lastCases (fun h => False.elim (hlast h)) (fun k _ => (hint.2 k).2) i hi
      exact le_trans hS_le (sum_subset_le_prefix_sum hdom S)

private theorem sum_prod_bool {K : Type*} [CommSemiring K] :
    ∀ {n : ℕ} (a b : Fin n → K),
      (∑ ε : Fin n → Bool, ∏ i : Fin n, if ε i then a i else b i) =
      ∏ i : Fin n, (a i + b i)
  | 0, a, b => by
      simp
  | n + 1, a, b => by
      let e : (Fin n → Bool) × Bool ≃ (Fin (n + 1) → Bool) :=
        { toFun := fun p => Fin.snoc (α := fun _ => Bool) p.1 p.2
          invFun := fun ε => (Fin.init ε, ε (Fin.last n))
          left_inv := fun ⟨T, c⟩ => Prod.ext (by simp) (by simp)
          right_inv := fun ε => Fin.snoc_init_self ε }
      rw [← Fintype.sum_equiv e (fun p => ∏ i : Fin (n + 1), if e p i then a i else b i) _ (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      have hprod_split : ∀ (f : Fin (n + 1) → K),
          (∏ i : Fin (n + 1), f i) = (∏ i : Fin n, f i.castSucc) * f (Fin.last n) := by
        intro f
        classical
        have huniv : (Finset.univ : Finset (Fin (n + 1))) =
            insert (Fin.last n) (Finset.univ.image Fin.castSucc) := by
          ext j
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
          refine Fin.lastCases (Or.inl rfl) (fun k => Or.inr ⟨k, rfl⟩) j
        have hnotmem : Fin.last n ∉ Finset.univ.image (Fin.castSucc : Fin n → Fin (n + 1)) := by
          simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
          exact fun k hk => Fin.castSucc_ne_last k hk
        rw [huniv, Finset.prod_insert hnotmem,
            Finset.prod_image (fun x _ y _ h => Fin.castSucc_inj.mp h), mul_comm]
      have hterm : ∀ T : Fin n → Bool,
          (∑ c : Bool, ∏ i : Fin (n + 1), if e (T, c) i then a i else b i) =
          (∏ i : Fin n, if T i then a i.castSucc else b i.castSucc) *
            (a (Fin.last n) + b (Fin.last n)) := by
        intro T
        rw [Fintype.sum_bool]
        rw [hprod_split, hprod_split]
        simp only [e, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last, ↓reduceIte,
          Bool.false_eq_true]
        rw [← mul_add]
      simp_rw [hterm]
      rw [← finset_sum_mul, sum_prod_bool (fun i => a i.castSucc) (fun i => b i.castSucc)]
      exact (hprod_split (fun i => a i + b i)).symm

private theorem sum_prod_bool_eval {K : Type*} [CommSemiring K] {n : ℕ}
    (t s u v : Fin n → K) (ht : ∀ j, t j + s j = 1) (i : Fin n) :
    (∑ ε : Fin n → Bool, (∏ j : Fin n, if ε j then t j else s j) *
      (if ε i then u i else v i)) = t i * u i + s i * v i := by
  classical
  have hmerge : ∀ ε : Fin n → Bool,
      (∏ j : Fin n, if ε j then t j else s j) * (if ε i then u i else v i) =
      ∏ j : Fin n, if ε j then (if j = i then t j * u j else t j) else (if j = i then s j * v j else s j) := by
    intro ε
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest : (∏ x ∈ Finset.univ.erase i, if ε x then t x else s x) =
        ∏ x ∈ Finset.univ.erase i,
          if ε x then (if x = i then t x * u x else t x) else (if x = i then s x * v x else s x) := by
      refine Finset.prod_congr rfl (fun x hx => ?_)
      have hne : x ≠ i := (Finset.mem_erase.mp hx).1
      simp [hne]
    rw [hrest, mul_right_comm]
    congr 1
    cases ε i <;> simp
  simp_rw [hmerge]
  rw [sum_prod_bool]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have h1 : (∏ x ∈ Finset.univ.erase i,
      ((if x = i then t x * u x else t x) + (if x = i then s x * v x else s x))) = 1 := by
    refine Finset.prod_eq_one (fun x hx => ?_)
    have hne : x ≠ i := (Finset.mem_erase.mp hx).1
    simp [hne, ht x]
  rw [h1, mul_one]
  simp

private theorem part2_box_vertex_decomp {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    {n : ℕ} {lam mu : Weight K (n + 1)} (hdom : IsDominant lam) (hint : IsInterlacing mu lam) :
    ∃ w : (Fin n → Bool) → K,
      (∀ ε, 0 ≤ w ε) ∧
      (∑ ε : Fin n → Bool, w ε = 1) ∧
      (∀ ε, IsInterlacing (boxVertex lam ε) lam) ∧
      ∀ i : Fin (n + 1), mu i = ∑ ε : Fin n → Bool, w ε * boxVertex lam ε i := by
  let t : Fin n → K := fun i =>
    if lam i.castSucc = lam i.succ then 1
    else (mu i.castSucc - lam i.succ) / (lam i.castSucc - lam i.succ)
  let s : Fin n → K := fun i => 1 - t i
  have hts : ∀ i, t i + s i = 1 := fun i => add_sub_cancel (t i) 1
  have ht_nonneg : ∀ i, 0 ≤ t i := by
    intro i
    dsimp only [t]
    by_cases h : lam i.castSucc = lam i.succ
    · rw [if_pos h]; exact zero_le_one
    · rw [if_neg h]
      have hle : lam i.succ ≤ lam i.castSucc :=
        hdom i.castSucc i.succ (Fin.le_of_lt (Fin.castSucc_lt_succ))
      have hnum : 0 ≤ mu i.castSucc - lam i.succ := sub_nonneg.mpr (hint.2 i).1
      have hden : 0 ≤ lam i.castSucc - lam i.succ := sub_nonneg.mpr hle
      exact div_nonneg hnum hden
  have hs_nonneg : ∀ i, 0 ≤ s i := by
    intro i
    dsimp only [s, t]
    by_cases h : lam i.castSucc = lam i.succ
    · rw [if_pos h, sub_self]
    · rw [if_neg h]
      have hle : lam i.succ ≤ lam i.castSucc :=
        hdom i.castSucc i.succ (Fin.le_of_lt (Fin.castSucc_lt_succ))
      have hlt : lam i.succ < lam i.castSucc := lt_of_le_of_ne hle (Ne.symm h)
      have hden_pos : 0 < lam i.castSucc - lam i.succ := sub_pos.mpr hlt
      have hle1 : (mu i.castSucc - lam i.succ) / (lam i.castSucc - lam i.succ) ≤ 1 := by
        rw [div_le_one hden_pos]
        exact sub_le_sub_right (hint.2 i).2 _
      exact sub_nonneg.mpr hle1
  have hcomb : ∀ i : Fin n, t i * lam i.castSucc + s i * lam i.succ = mu i.castSucc := by
    intro i
    dsimp only [s, t]
    by_cases h : lam i.castSucc = lam i.succ
    · rw [if_pos h, sub_self, one_mul, zero_mul, add_zero]
      exact le_antisymm (h ▸ (hint.2 i).1) (hint.2 i).2
    · rw [if_neg h]
      have hden : lam i.castSucc - lam i.succ ≠ 0 := sub_ne_zero.mpr h
      calc (mu i.castSucc - lam i.succ) / (lam i.castSucc - lam i.succ) * lam i.castSucc +
            (1 - (mu i.castSucc - lam i.succ) / (lam i.castSucc - lam i.succ)) * lam i.succ
          = (mu i.castSucc - lam i.succ) / (lam i.castSucc - lam i.succ) *
              (lam i.castSucc - lam i.succ) + lam i.succ := by
            rw [sub_mul, one_mul, mul_sub]; simp only [sub_eq_add_neg]; ac_rfl
        _ = (mu i.castSucc - lam i.succ) + lam i.succ := by rw [div_mul_cancel₀ _ hden]
        _ = mu i.castSucc := sub_add_cancel _ _
  let w : (Fin n → Bool) → K := fun ε => ∏ i : Fin n, if ε i then t i else s i
  have hw_nonneg : ∀ ε, 0 ≤ w ε := fun ε =>
    finset_prod_nonneg (fun i _ => by cases ε i <;> simp [ht_nonneg i, hs_nonneg i])
  have hw_sum : ∑ ε : Fin n → Bool, w ε = 1 := by
    dsimp only [w]
    rw [sum_prod_bool]
    exact Finset.prod_eq_one (fun i _ => hts i)
  have hbox_int : ∀ ε : Fin n → Bool, IsInterlacing (boxVertex lam ε) lam := by
    intro ε
    constructor
    · rw [sum_fin_succ]
      simp only [boxVertex, Fin.snoc_castSucc, Fin.snoc_last, add_sub_cancel]
    · intro i
      simp only [boxVertex, Fin.snoc_castSucc]
      have hle : lam i.succ ≤ lam i.castSucc :=
        hdom i.castSucc i.succ (Fin.le_of_lt (Fin.castSucc_lt_succ))
      cases ε i <;> simp [hle]
  have hcast : ∀ i : Fin n, mu i.castSucc = ∑ ε : Fin n → Bool, w ε * boxVertex lam ε i.castSucc := by
    intro i
    simp only [w, boxVertex, Fin.snoc_castSucc]
    rw [sum_prod_bool_eval t s (fun j => lam j.castSucc) (fun j => lam j.succ) hts i]
    exact (hcomb i).symm
  refine ⟨w, hw_nonneg, hw_sum, hbox_int, fun j => ?_⟩
  refine Fin.lastCases ?_ hcast j
  have hsum_mu := sum_fin_succ mu
  have hsum_box : ∀ ε, (∑ i : Fin n, boxVertex lam ε i.castSucc) + boxVertex lam ε (Fin.last n) =
      ∑ j : Fin (n + 1), lam j := fun ε => by
    rw [← sum_fin_succ, (hbox_int ε).1]
  have hlast_eq : ∀ ε, boxVertex lam ε (Fin.last n) =
      (∑ j : Fin (n + 1), lam j) - ∑ i : Fin n, boxVertex lam ε i.castSucc := fun ε =>
    eq_sub_of_add_eq' (hsum_box ε)
  have hmu_last : mu (Fin.last n) = (∑ j : Fin (n + 1), lam j) - ∑ i : Fin n, mu i.castSucc :=
    eq_sub_of_add_eq' (hsum_mu.symm.trans hint.1)
  rw [hmu_last]
  calc (∑ j : Fin (n + 1), lam j) - ∑ i : Fin n, mu i.castSucc
      = (∑ ε : Fin n → Bool, w ε) * (∑ j : Fin (n + 1), lam j) -
        ∑ i : Fin n, ∑ ε : Fin n → Bool, w ε * boxVertex lam ε i.castSucc := by
          rw [hw_sum, one_mul]
          congr 1
          exact Finset.sum_congr rfl (fun i _ => hcast i)
    _ = (∑ ε : Fin n → Bool, w ε * ∑ j : Fin (n + 1), lam j) -
        ∑ ε : Fin n → Bool, w ε * ∑ i : Fin n, boxVertex lam ε i.castSucc := by
          rw [finset_sum_mul]
          congr 1
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun ε _ => (finset_mul_sum _ _ _).symm)
    _ = ∑ ε : Fin n → Bool, w ε * ((∑ j : Fin (n + 1), lam j) -
          ∑ i : Fin n, boxVertex lam ε i.castSucc) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun ε _ => (mul_sub _ _ _).symm)
    _ = ∑ ε : Fin n → Bool, w ε * boxVertex lam ε (Fin.last n) := by
          exact Finset.sum_congr rfl (fun ε _ => by rw [← hlast_eq ε])

/-! ### Section 3: Part 3 — Exact $\mathrm{GL}_3 \downarrow \mathrm{GL}_2 \times \mathrm{GL}_1$ Containment and Two-Sided Strictness -/

private theorem fin3_sum {K : Type*} [AddCommMonoid K] (f : Fin 3 → K) :
    ∑ i : Fin 3, f i = f 0 + f 1 + f 2 := by
  rw [sum_fin_succ, sum_fin_succ]
  have h1 : (∑ i : Fin 1, f i.castSucc.castSucc) = f 0 := by
    rw [Finset.univ_unique, Finset.sum_singleton]; rfl
  rw [h1]; rfl

private theorem fin4_sum {K : Type*} [AddCommMonoid K] (f : Fin 4 → K) :
    ∑ i : Fin 4, f i = f 0 + f 1 + f 2 + f 3 := by
  rw [sum_fin_succ, fin3_sum]; rfl

private theorem fin2_bool_sum {K : Type*} [AddCommMonoid K] (f : (Fin 2 → Bool) → K) :
    ∑ ε : Fin 2 → Bool, f ε =
    f (fun i => if i.1 = 0 then true else true) +
    f (fun i => if i.1 = 0 then true else false) +
    f (fun i => if i.1 = 0 then false else true) +
    f (fun i => if i.1 = 0 then false else false) := by
  let e : Bool × Bool ≃ (Fin 2 → Bool) :=
    { toFun := fun p i => if i.1 = 0 then p.1 else p.2
      invFun := fun ε => (ε 0, ε 1)
      left_inv := fun ⟨a, b⟩ => rfl
      right_inv := fun ε => by
        funext i
        rcases i with ⟨v, hv⟩
        have hv01 : v = 0 ∨ v = 1 := by omega
        rcases hv01 with rfl | rfl <;> rfl }
  rw [← Fintype.sum_equiv e (fun p => f (e p)) f (fun _ => rfl)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [e, Equiv.coe_fn_mk]
  ac_rfl

private theorem part3_gl3_weyl_hull {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    (lam mu : Weight K 3) (hdom : IsDominant lam) (hint : IsInterlacing mu lam) :
    InWeylConvHull lam mu ∧ IsLeviDominant mu := by
  refine ⟨?_, (interlacing_leviDom_and_majorized hdom hint).1⟩
  obtain ⟨w, hw_nonneg, hw_sum, _, hmu_box⟩ := part2_box_vertex_decomp hdom hint
  let εTT : Fin 2 → Bool := fun i => if i.1 = 0 then true else true
  let εTF : Fin 2 → Bool := fun i => if i.1 = 0 then true else false
  let εFT : Fin 2 → Bool := fun i => if i.1 = 0 then false else true
  let εFF : Fin 2 → Bool := fun i => if i.1 = 0 then false else false
  have hsum_w : w εTT + w εTF + w εFT + w εFF = 1 := by
    rw [← fin2_bool_sum w, hw_sum]
  let a := lam 0
  let b := lam 1
  let c := lam 2
  have hab : b ≤ a := hdom 0 1 (by decide)
  have hbc : c ≤ b := hdom 1 2 (by decide)
  have hac : c ≤ a := le_trans hbc hab
  let t : K := if a = c then 1 else (b - c) / (a - c)
  have ht0 : 0 ≤ t := by
    dsimp only [t]
    by_cases h : a = c
    · rw [if_pos h]; exact zero_le_one
    · rw [if_neg h]; exact div_nonneg (sub_nonneg.mpr hbc) (sub_nonneg.mpr hac)
  have ht1 : 0 ≤ 1 - t := by
    dsimp only [t]
    by_cases h : a = c
    · rw [if_pos h, sub_self]
    · rw [if_neg h]
      have hpos : 0 < a - c := sub_pos.mpr (lt_of_le_of_ne hac (Ne.symm h))
      exact sub_nonneg.mpr ((div_le_one hpos).mpr (sub_le_sub_right hab c))
  have ht_eval : t * a + (1 - t) * c = b := by
    dsimp only [t]
    by_cases h : a = c
    · rw [if_pos h, sub_self, one_mul, zero_mul, add_zero]
      exact le_antisymm (h ▸ hbc) hab
    · rw [if_neg h]
      have hne : a - c ≠ 0 := sub_ne_zero.mpr h
      calc (b - c) / (a - c) * a + (1 - (b - c) / (a - c)) * c
          = (b - c) / (a - c) * (a - c) + c := by
            rw [sub_mul, one_mul, mul_sub]; simp only [sub_eq_add_neg]; ac_rfl
        _ = (b - c) + c := by rw [div_mul_cancel₀ _ hne]
        _ = b := sub_add_cancel b c
  have ht_eval2 : t * c + (1 - t) * a = a + c - b := by
    have hsum : (t * a + (1 - t) * c) + (t * c + (1 - t) * a) = a + c := by
      calc (t * a + (1 - t) * c) + (t * c + (1 - t) * a)
          = (t + (1 - t)) * a + (t + (1 - t)) * c := by
            rw [add_mul, add_mul]; ac_rfl
        _ = a + c := by rw [add_sub_cancel, one_mul, one_mul]
    rw [ht_eval] at hsum
    exact eq_sub_of_add_eq' hsum
  let cyc : Equiv.Perm (Fin 3) := (Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 0 2)
  have hcyc0 : cyc 0 = 1 := by decide
  have hcyc1 : cyc 1 = 2 := by decide
  have hcyc2 : cyc 2 = 0 := by decide
  let coeffs : Fin 4 → K
    | ⟨0, _⟩ => w εTT + w εFT * t
    | ⟨1, _⟩ => w εTF
    | ⟨2, _⟩ => w εFF
    | ⟨3, _⟩ => w εFT * (1 - t)
  let perms : Fin 4 → Equiv.Perm (Fin 3)
    | ⟨0, _⟩ => Equiv.refl (Fin 3)
    | ⟨1, _⟩ => Equiv.swap 1 2
    | ⟨2, _⟩ => cyc
    | ⟨3, _⟩ => Equiv.swap 0 2
  refine ⟨4, coeffs, perms, ?_, ?_, ?_⟩
  · intro j
    rcases j with ⟨v, hv⟩
    have hv03 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
    rcases hv03 with rfl | rfl | rfl | rfl
    · exact add_nonneg (hw_nonneg εTT) (mul_nonneg (hw_nonneg εFT) ht0)
    · exact hw_nonneg εTF
    · exact hw_nonneg εFF
    · exact mul_nonneg (hw_nonneg εFT) ht1
  · rw [fin4_sum]
    change (w εTT + w εFT * t) + w εTF + w εFF + w εFT * (1 - t) = 1
    calc (w εTT + w εFT * t) + w εTF + w εFF + w εFT * (1 - t)
        = w εTT + w εTF + (w εFT * (t + (1 - t))) + w εFF := by rw [mul_add]; ac_rfl
      _ = w εTT + w εTF + w εFT + w εFF := by rw [add_sub_cancel, mul_one]
      _ = 1 := hsum_w
  · intro i
    rw [hmu_box i, fin2_bool_sum, fin4_sum]
    have hbox_sum : ∀ ε, boxVertex lam ε 2 = a + b + c - (boxVertex lam ε 0 + boxVertex lam ε 1) := by
      intro ε
      have h1 : ∑ j : Fin 3, lam j = a + b + c := fin3_sum lam
      have h2 : ∑ j : Fin 2, (if ε j then lam j.castSucc else lam j.succ) =
          boxVertex lam ε 0 + boxVertex lam ε 1 := by
        rw [sum_fin_succ]
        have h0 : (∑ j : Fin 1, (if ε j.castSucc then lam j.castSucc.castSucc else lam j.castSucc.succ)) =
            boxVertex lam ε 0 := by
          rw [Finset.univ_unique, Finset.sum_singleton]; rfl
        rw [h0]; rfl
      change (∑ j : Fin 3, lam j) - ∑ j : Fin 2, (if ε j then lam j.castSucc else lam j.succ) = _
      rw [h1, h2]
    rcases i with ⟨v, hv⟩
    have hv02 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases hv02 with rfl | rfl | rfl
    · change w εTT * a + w εTF * a + w εFT * b + w εFF * b =
          (w εTT + w εFT * t) * lam (perms 0 0) + w εTF * lam (perms 1 0) +
          w εFF * lam (perms 2 0) + w εFT * (1 - t) * lam (perms 3 0)
      have hp0 : perms 0 0 = 0 := rfl
      have hp1 : perms 1 0 = 0 := by decide
      have hp2 : perms 2 0 = 1 := hcyc0
      have hp3 : perms 3 0 = 2 := by decide
      rw [hp0, hp1, hp2, hp3]
      change w εTT * a + w εTF * a + w εFT * b + w εFF * b =
          (w εTT + w εFT * t) * a + w εTF * a + w εFF * b + w εFT * (1 - t) * c
      have hft : w εFT * b = w εFT * t * a + w εFT * (1 - t) * c := by
        rw [← ht_eval, mul_add, mul_assoc, mul_assoc]
      rw [hft, add_mul]; ac_rfl
    · change w εTT * b + w εTF * c + w εFT * b + w εFF * c =
          (w εTT + w εFT * t) * lam (perms 0 1) + w εTF * lam (perms 1 1) +
          w εFF * lam (perms 2 1) + w εFT * (1 - t) * lam (perms 3 1)
      have hp0 : perms 0 1 = 1 := rfl
      have hp1 : perms 1 1 = 2 := by decide
      have hp2 : perms 2 1 = 2 := hcyc1
      have hp3 : perms 3 1 = 1 := by decide
      rw [hp0, hp1, hp2, hp3]
      change w εTT * b + w εTF * c + w εFT * b + w εFF * c =
          (w εTT + w εFT * t) * b + w εTF * c + w εFF * c + w εFT * (1 - t) * b
      have h1 : w εFT * t * b + w εFT * (1 - t) * b = w εFT * b := by
        calc w εFT * t * b + w εFT * (1 - t) * b
            = w εFT * ((t + (1 - t)) * b) := by rw [add_mul, mul_add, mul_assoc, mul_assoc]
          _ = w εFT * b := by rw [add_sub_cancel, one_mul]
      rw [add_mul]
      calc w εTT * b + w εTF * c + w εFT * b + w εFF * c
          = w εTT * b + w εTF * c + (w εFT * t * b + w εFT * (1 - t) * b) + w εFF * c := by rw [h1]
        _ = w εTT * b + w εFT * t * b + w εTF * c + w εFF * c + w εFT * (1 - t) * b := by ac_rfl
    · change w εTT * boxVertex lam εTT 2 + w εTF * boxVertex lam εTF 2 +
          w εFT * boxVertex lam εFT 2 + w εFF * boxVertex lam εFF 2 =
          (w εTT + w εFT * t) * lam (perms 0 2) + w εTF * lam (perms 1 2) +
          w εFF * lam (perms 2 2) + w εFT * (1 - t) * lam (perms 3 2)
      rw [hbox_sum εTT, hbox_sum εTF, hbox_sum εFT, hbox_sum εFF]
      have hbTT : a + b + c - (boxVertex lam εTT 0 + boxVertex lam εTT 1) = c := by
        change a + b + c - (a + b) = c; rw [add_sub_cancel_left]
      have hbTF : a + b + c - (boxVertex lam εTF 0 + boxVertex lam εTF 1) = b := by
        change a + b + c - (a + c) = b
        rw [add_right_comm, add_sub_cancel_left]
      have hbFT : a + b + c - (boxVertex lam εFT 0 + boxVertex lam εFT 1) = a + c - b := by
        change a + b + c - (b + b) = a + c - b
        rw [add_right_comm, sub_add_eq_sub_sub, add_sub_cancel_right]
      have hbFF : a + b + c - (boxVertex lam εFF 0 + boxVertex lam εFF 1) = a := by
        change a + b + c - (b + c) = a
        rw [add_assoc, add_sub_cancel_right]
      rw [hbTT, hbTF, hbFT, hbFF]
      have hp0 : perms 0 2 = 2 := rfl
      have hp1 : perms 1 2 = 1 := by decide
      have hp2 : perms 2 2 = 0 := hcyc2
      have hp3 : perms 3 2 = 0 := by decide
      rw [hp0, hp1, hp2, hp3]
      change w εTT * c + w εTF * b + w εFT * (a + c - b) + w εFF * a =
          (w εTT + w εFT * t) * c + w εTF * b + w εFF * a + w εFT * (1 - t) * a
      have hft : w εFT * (a + c - b) = w εFT * t * c + w εFT * (1 - t) * a := by
        rw [← ht_eval2, mul_add, mul_assoc, mul_assoc]
      rw [hft, add_mul]; ac_rfl

private theorem part3_upper_strict {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K] :
    let lam : Weight K 3 := vec3 2 0 0
    let mu : Weight K 3 := vec3 1 1 0
    IsDominant lam ∧ IsLeviDominant mu ∧ InWeylConvHull lam mu ∧
    IsMajorized mu lam ∧ ¬ IsInterlacing mu lam := by
  let lam : Weight K 3 := vec3 2 0 0
  let mu : Weight K 3 := vec3 1 1 0
  have hdom : IsDominant lam := by
    intro i j hij
    rcases i with ⟨vi, hvi⟩; rcases j with ⟨vj, hvj⟩
    have hvi2 : vi = 0 ∨ vi = 1 ∨ vi = 2 := by omega
    have hvj2 : vj = 0 ∨ vj = 1 ∨ vj = 2 := by omega
    have hle : vi ≤ vj := hij
    rcases hvi2 with rfl | rfl | rfl <;> rcases hvj2 with rfl | rfl | rfl
    all_goals try omega
    all_goals simp [lam, vec3]
  have hlevi : IsLeviDominant mu := by
    intro i j hij
    rcases i with ⟨vi, hvi⟩; rcases j with ⟨vj, hvj⟩
    have hvi1 : vi = 0 ∨ vi = 1 := by omega
    have hvj1 : vj = 0 ∨ vj = 1 := by omega
    rcases hvi1 with rfl | rfl <;> rcases hvj1 with rfl | rfl <;> simp [mu, vec3]
  have h2pos : (0 : K) < 2 := by
    rw [← one_add_one_eq_two]
    exact add_pos zero_lt_one zero_lt_one
  have h2ne0 : (2 : K) ≠ 0 := ne_of_gt h2pos
  have hhalf_nonneg : (0 : K) ≤ 1 / 2 :=
    div_nonneg zero_le_one (le_of_lt h2pos)
  have hhalf_sum : (1 : K) / 2 + 1 / 2 = 1 := by
    rw [← add_div, one_add_one_eq_two, div_self h2ne0]
  have hconv : InWeylConvHull lam mu := by
    let c : Fin 2 → K := fun _ => 1 / 2
    let σ : Fin 2 → Equiv.Perm (Fin 3)
      | ⟨0, _⟩ => Equiv.refl (Fin 3)
      | ⟨1, _⟩ => Equiv.swap 0 1
    refine ⟨2, c, σ, fun _ => hhalf_nonneg, ?_, ?_⟩
    · rw [sum_fin_succ]
      have h0 : (∑ i : Fin 1, c i.castSucc) = 1 / 2 := by
        rw [Finset.univ_unique, Finset.sum_singleton]
      rw [h0]; exact hhalf_sum
    · intro i
      rw [sum_fin_succ]
      have h0 : (∑ t : Fin 1, c t.castSucc * lam (σ t.castSucc i)) = (1 / 2) * lam (σ 0 i) := by
        rw [Finset.univ_unique, Finset.sum_singleton]; rfl
      rw [h0]
      change mu i = (1 / 2) * lam (σ 0 i) + (1 / 2) * lam (σ 1 i)
      rcases i with ⟨v, hv⟩
      have hv02 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases hv02 with rfl | rfl | rfl
      · change mu 0 = (1 / 2) * lam (σ 0 0) + (1 / 2) * lam (σ 1 0)
        have hs0 : σ 0 0 = 0 := rfl
        have hs1 : σ 1 0 = 1 := by decide
        rw [hs0, hs1]
        change (1 : K) = (1 / 2) * 2 + (1 / 2) * 0
        rw [mul_zero, add_zero, one_div_mul_cancel h2ne0]
      · change mu 1 = (1 / 2) * lam (σ 0 1) + (1 / 2) * lam (σ 1 1)
        have hs0 : σ 0 1 = 1 := rfl
        have hs1 : σ 1 1 = 0 := by decide
        rw [hs0, hs1]
        change (1 : K) = (1 / 2) * 0 + (1 / 2) * 2
        rw [mul_zero, zero_add, one_div_mul_cancel h2ne0]
      · change mu 2 = (1 / 2) * lam (σ 0 2) + (1 / 2) * lam (σ 1 2)
        have hs0 : σ 0 2 = 2 := rfl
        have hs1 : σ 1 2 = 2 := by decide
        rw [hs0, hs1]
        change (0 : K) = (1 / 2) * 0 + (1 / 2) * 0
        simp
  have hnot_int : ¬ IsInterlacing mu lam := by
    intro hint
    have h1 := (hint.2 1).2
    change (1 : K) ≤ 0 at h1
    exact not_lt_of_ge h1 zero_lt_one
  exact ⟨hdom, hlevi, hconv, part1_weyl_majorized lam mu hdom hconv, hnot_int⟩

private theorem part3_lower_strict {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K] :
    let lam : Weight K 3 := vec3 2 1 0
    let mu : Weight K 3 := vec3 1 1 1
    IsDominant lam ∧ IsInterlacing mu lam ∧ ¬ InMinCosetConvHull lam mu := by
  let lam : Weight K 3 := vec3 2 1 0
  let mu : Weight K 3 := vec3 1 1 1
  have h12 : (1 : K) ≤ 2 := by
    rw [← one_add_one_eq_two]
    exact le_add_of_nonneg_right zero_le_one
  have h02 : (0 : K) ≤ 2 := le_trans zero_le_one h12
  have hdom : IsDominant lam := by
    intro i j hij
    rcases i with ⟨vi, hvi⟩; rcases j with ⟨vj, hvj⟩
    have hvi2 : vi = 0 ∨ vi = 1 ∨ vi = 2 := by omega
    have hvj2 : vj = 0 ∨ vj = 1 ∨ vj = 2 := by omega
    have hle : vi ≤ vj := hij
    rcases hvi2 with rfl | rfl | rfl <;> rcases hvj2 with rfl | rfl | rfl
    all_goals try omega
    all_goals simp [lam, vec3, h12, h02]
  have hint : IsInterlacing mu lam := by
    constructor
    · rw [fin3_sum, fin3_sum]
      change (1 : K) + 1 + 1 = 2 + 1 + 0
      rw [add_zero, one_add_one_eq_two]
    · intro i
      rcases i with ⟨v, hv⟩
      have hv01 : v = 0 ∨ v = 1 := by omega
      rcases hv01 with rfl | rfl
      · change (1 : K) ≤ 1 ∧ (1 : K) ≤ 2
        exact ⟨le_rfl, h12⟩
      · change (0 : K) ≤ 1 ∧ (1 : K) ≤ 1
        exact ⟨zero_le_one, le_rfl⟩
  have hnot_min : ¬ InMinCosetConvHull lam mu := by
    rintro ⟨c, hc_nonneg, hc_sum, hmu⟩
    have hsum_c : c 0 + c 1 + c 2 = 1 := by rw [← fin3_sum c, hc_sum]
    have h0 := hmu 0
    have h1 := hmu 1
    rw [fin3_sum] at h0 h1
    have hr00 : minimalCosetRep lam 0 0 = 1 := rfl
    have hr10 : minimalCosetRep lam 1 0 = 2 := rfl
    have hr20 : minimalCosetRep lam 2 0 = 2 := rfl
    have hr01 : minimalCosetRep lam 0 1 = 0 := rfl
    have hr11 : minimalCosetRep lam 1 1 = 0 := rfl
    have hr21 : minimalCosetRep lam 2 1 = 1 := rfl
    rw [hr00, hr10, hr20] at h0
    rw [hr01, hr11, hr21] at h1
    have h2K : (2 : K) = 1 + 1 := (one_add_one_eq_two).symm
    have hdiff : mu 0 - mu 1 = (c 0 + c 1 + c 2) + c 1 := by
      rw [h0, h1, mul_one, mul_zero, mul_zero, add_zero, zero_add, mul_one,
          h2K, mul_add, mul_add]
      simp only [mul_one]
      rw [sub_eq_add_neg, add_assoc, add_assoc, add_assoc, add_neg_cancel_right]
      ac_rfl
    have hmu01 : mu 0 - mu 1 = 0 := sub_self (1 : K)
    rw [hmu01, hsum_c] at hdiff
    have hge1 : (1 : K) ≤ 1 + c 1 := le_add_of_nonneg_right (hc_nonneg 1)
    rw [← hdiff] at hge1
    exact not_lt_of_ge hge1 zero_lt_one
  exact ⟨hdom, hint, hnot_min⟩

end OMA.P_mo_35795

open OMA.S_mo_35795 in
theorem OMA.solution : type_of% @OMA.S_mo_35795.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ _ _ m lam mu hdom hconv
    exact OMA.P_mo_35795.part1_weyl_majorized lam mu hdom hconv
  · intro K _ _ _ n lam hdom
    refine ⟨fun k => OMA.P_mo_35795.minimalCosetRep_dom_interlacing hdom k,
            fun mu hconv => OMA.P_mo_35795.minCosetConvHull_interlacing hdom hconv,
            fun mu hint => OMA.P_mo_35795.interlacing_leviDom_and_majorized hdom hint,
            fun mu hint => OMA.P_mo_35795.part2_box_vertex_decomp hdom hint⟩
  · intro K _ _ _
    exact ⟨fun lam mu hdom hint => OMA.P_mo_35795.part3_gl3_weyl_hull lam mu hdom hint,
           OMA.P_mo_35795.part3_upper_strict,
           OMA.P_mo_35795.part3_lower_strict⟩
