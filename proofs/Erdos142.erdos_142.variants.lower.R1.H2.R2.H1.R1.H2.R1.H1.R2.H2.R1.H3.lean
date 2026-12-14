import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R1_H1_R2_H2_R1
import Mathlib

/-!
# A set with few three-term progressions is a union of `2k` progression-free sets (step `H3`)

Let `T` be the set of three-term progressions `{a, a + d, a + 2d} ⊆ S` (`d > 0`) and `2 |T| ≤ k^3 (k + 1)`.

* Averaging (`exists_colouring`). For a progression `A` and a colour `j`, exactly `k^(|S| - 3)` of the `k^|S|`
  colourings `c : S → Fin k` are constantly `j` on `A` (`card_const_on`). So the colourings have on average at
  most `|T| / k^2` monochromatic progressions, and one colouring `c` has at most `|T| / k^2 ≤ k (k + 1) / 2`.
* Take one point from each monochromatic progression of `c`: a set `R` with `2 |R| ≤ k (k + 1)`. The `k` colour
  classes of `S \ R` are progression-free.
* Greedy (`greedy`): go through a finite set in increasing order and keep `x` unless `x = 2b - a` for kept
  `a < b`. The kept set `C` is progression-free and every rejected point is `2b - a` for a pair of `C`, so
  `|R| ≤ |C| + C(|C|, 2)`, that is `2 |R| ≤ |C| (|C| + 1)` (`greedy_card`). By induction on `m`, a set with
  `2 |R| ≤ m (m + 1)` is a union of `m` progression-free subsets (`cover`): remove `C` and note that
  `2 |R \ C| ≤ (m - 1) m`.

Together: `k` colour classes and `k` sets covering `R`.

The lemma `apFree_iff` is taken from the merged proof of
`Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R1.H2.R3.H1` (credit: @DPS0340).
-/

namespace E142Cover

open Erdos142

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x; simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]; exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]; rintro _ ⟨i, -, rfl⟩; simp
        · apply Set.singleton_subset_iff.mpr; simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma free_to_ap (C : Finset ℕ)
    (h : ¬ ∃ a d : ℕ, 0 < d ∧ a ∈ C ∧ a + d ∈ C ∧ a + 2 * d ∈ C) :
    (C : Set ℕ).IsAPOfLengthFree ((3 : ℕ) : ℕ∞) := by
  rw [apFree_iff (by norm_num)]
  rintro ⟨a, d, hd, hi⟩
  refine h ⟨a, d, hd, ?_, ?_, ?_⟩
  · have h0 := hi 0 (by norm_num)
    simpa using h0
  · have h1 := hi 1 (by norm_num)
    simpa using h1
  · have h2 := hi 2 (by norm_num)
    simpa using h2

/-- The increasing-order greedy choice. -/
lemma greedy (R : Finset ℕ) : ∃ C : Finset ℕ, C ⊆ R ∧
    (¬ ∃ a d : ℕ, 0 < d ∧ a ∈ C ∧ a + d ∈ C ∧ a + 2 * d ∈ C) ∧
    ∀ x ∈ R, x ∉ C → ∃ a ∈ C, ∃ b ∈ C, a < b ∧ x + a = 2 * b := by
  induction R using Finset.induction_on_max with
  | empty =>
    refine ⟨∅, Finset.Subset.refl _, ?_, ?_⟩
    · rintro ⟨a, d, -, ha, -⟩
      exact absurd ha (Finset.notMem_empty a)
    · intro x hx
      exact absurd hx (Finset.notMem_empty x)
  | insert x R hx ih =>
    obtain ⟨C, hCR, hfree, hcov⟩ := ih
    have hlt : ∀ y ∈ C, y < x := fun y hy => hx y (hCR hy)
    by_cases hrej : ∃ a ∈ C, ∃ b ∈ C, a < b ∧ x + a = 2 * b
    · refine ⟨C, hCR.trans (Finset.subset_insert _ _), hfree, ?_⟩
      intro y hy hyC
      rcases Finset.mem_insert.mp hy with hyx | hyR
      · rw [hyx]
        exact hrej
      · exact hcov y hyR hyC
    · refine ⟨insert x C, Finset.insert_subset_insert _ hCR, ?_, ?_⟩
      · rintro ⟨a, d, hd, ha, hb, hc⟩
        rcases Finset.mem_insert.mp ha with hax | haC
        · rcases Finset.mem_insert.mp hb with h | h
          · omega
          · have h' := hlt _ h
            omega
        · rcases Finset.mem_insert.mp hb with hbx | hbC
          · rcases Finset.mem_insert.mp hc with h | h
            · omega
            · have h' := hlt _ h
              omega
          · rcases Finset.mem_insert.mp hc with hcx | hcC
            · exact hrej ⟨a, haC, a + d, hbC, by omega, by omega⟩
            · exact hfree ⟨a, d, hd, haC, hbC, hcC⟩
      · intro y hy hyC
        rcases Finset.mem_insert.mp hy with hyx | hyR
        · rw [hyx] at hyC
          exact absurd (Finset.mem_insert_self _ _) hyC
        · have hyC' : y ∉ C := fun h => hyC (Finset.mem_insert_of_mem h)
          obtain ⟨a, ha, b, hb, hab, he⟩ := hcov y hyR hyC'
          exact ⟨a, Finset.mem_insert_of_mem ha, b, Finset.mem_insert_of_mem hb, hab, he⟩

lemma greedy_card (R : Finset ℕ) : ∃ C : Finset ℕ, C ⊆ R ∧
    (¬ ∃ a d : ℕ, 0 < d ∧ a ∈ C ∧ a + d ∈ C ∧ a + 2 * d ∈ C) ∧
    2 * R.card ≤ C.card * (C.card + 1) := by
  obtain ⟨C, hCR, hfree, hcov⟩ := greedy R
  refine ⟨C, hCR, hfree, ?_⟩
  have hsub : R \ C ⊆ (C.powersetCard 2).image (fun P => 3 * P.sup id - P.sum id) := by
    intro x hx
    obtain ⟨hxR, hxC⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨a, ha, b, hb, hab, he⟩ := hcov x hxR hxC
    refine Finset.mem_image.mpr
      ⟨{a, b}, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hab.ne⟩, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with hya | hyb
      · rw [hya]
        exact ha
      · rw [Finset.mem_singleton.mp hyb]
        exact hb
    · rw [Finset.sum_pair hab.ne, Finset.sup_insert, Finset.sup_singleton]
      simp only [id_eq]
      have hmax : a ⊔ b = b := sup_eq_right.mpr hab.le
      rw [hmax]
      omega
  have h1 : (R \ C).card ≤ C.card.choose 2 := by
    calc (R \ C).card ≤ ((C.powersetCard 2).image (fun P => 3 * P.sup id - P.sum id)).card :=
          Finset.card_le_card hsub
      _ ≤ (C.powersetCard 2).card := Finset.card_image_le
      _ = C.card.choose 2 := Finset.card_powersetCard 2 C
  have h2 := Finset.card_sdiff_add_card_eq_card hCR
  have h3 : 2 * C.card.choose 2 ≤ C.card * (C.card - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_le _ 2
  have h4 : C.card * (C.card - 1) + 2 * C.card = C.card * (C.card + 1) := by
    rcases Nat.eq_zero_or_pos C.card with h | h
    · rw [h]
    · obtain ⟨n, hn⟩ : ∃ n, C.card = n + 1 := ⟨C.card - 1, by omega⟩
      rw [hn, Nat.add_sub_cancel]
      ring
  omega

lemma cover : ∀ (m : ℕ) (R : Finset ℕ), 2 * R.card ≤ m * (m + 1) →
    ∃ B : Fin m → Finset ℕ, R ⊆ Finset.univ.biUnion B ∧
      ∀ i, B i ⊆ R ∧ ¬ ∃ a d : ℕ, 0 < d ∧ a ∈ B i ∧ a + d ∈ B i ∧ a + 2 * d ∈ B i := by
  intro m
  induction m with
  | zero =>
    intro R hR
    have hR0 : R = ∅ := Finset.card_eq_zero.mp (by omega)
    refine ⟨fun _ => ∅, ?_, fun i => i.elim0⟩
    rw [hR0]
    exact Finset.empty_subset _
  | succ m ih =>
    intro R hR
    obtain ⟨C, hCR, hfree, hcard⟩ := greedy_card R
    have h2 := Finset.card_sdiff_add_card_eq_card hCR
    have hR' : 2 * (R \ C).card ≤ m * (m + 1) := by
      by_cases hCm : C.card ≤ m
      · have h3 : C.card * (C.card + 1) ≤ m * (m + 1) := Nat.mul_le_mul hCm (by omega)
        omega
      · have h3 : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
        omega
    obtain ⟨B', hcov', hB'⟩ := ih (R \ C) hR'
    refine ⟨Fin.cons C B', ?_, ?_⟩
    · intro x hx
      by_cases hxC : x ∈ C
      · exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, by rw [Fin.cons_zero]; exact hxC⟩
      · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp (hcov' (Finset.mem_sdiff.mpr ⟨hx, hxC⟩))
        exact Finset.mem_biUnion.mpr
          ⟨i.succ, Finset.mem_univ _, by rw [Fin.cons_succ]; exact hi⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Fin.cons_zero]
        exact ⟨hCR, hfree⟩
      · rw [Fin.cons_succ]
        exact ⟨(hB' j).1.trans Finset.sdiff_subset, (hB' j).2⟩

/-- Colourings that are constantly `j` on a three-point subset `A` of `S`. -/
lemma card_const_on (S : Finset ℕ) (k : ℕ) (A : Finset ℕ) (hA : A ⊆ S) (hA3 : A.card = 3)
    (j : Fin k) :
    ((Finset.univ : Finset (↥S → Fin k)).filter
      (fun c => ∀ i : ↥S, (i : ℕ) ∈ A → c i = j)).card * k ^ 3 = k ^ S.card := by
  have hset : (Finset.univ : Finset (↥S → Fin k)).filter
      (fun c => ∀ i : ↥S, (i : ℕ) ∈ A → c i = j) =
      Fintype.piFinset
        (fun i : ↥S => if (i : ℕ) ∈ A then ({j} : Finset (Fin k)) else Finset.univ) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun i => ?_
    by_cases h : (i : ℕ) ∈ A
    · simp [h]
    · simp [h]
  rw [hset, Fintype.card_piFinset]
  have h1 : ∀ i : ↥S,
      (if (i : ℕ) ∈ A then ({j} : Finset (Fin k)) else Finset.univ).card =
      if (i : ℕ) ∈ A then 1 else k := by
    intro i
    by_cases h : (i : ℕ) ∈ A
    · simp [h]
    · simp [h]
  simp only [h1]
  have h2a : ∏ i : ↥S, (if (i : ℕ) ∈ A then k else 1) = ∏ x ∈ S, (if x ∈ A then k else 1) :=
    Finset.prod_coe_sort S (fun x => if x ∈ A then k else 1)
  have h2 : ∏ i : ↥S, (if (i : ℕ) ∈ A then k else 1) = k ^ 3 := by
    rw [h2a, Finset.prod_ite_mem, Finset.inter_eq_right.mpr hA, Finset.prod_const, hA3]
  rw [← h2, ← Finset.prod_mul_distrib]
  have h3 : ∀ i : ↥S,
      (if (i : ℕ) ∈ A then 1 else k) * (if (i : ℕ) ∈ A then k else 1) = k := by
    intro i
    by_cases h : (i : ℕ) ∈ A
    · simp [h]
    · simp [h]
  simp only [h3, Finset.prod_const, Finset.card_univ, Fintype.card_coe]

/-- Averaging over all colourings. -/
lemma exists_colouring (S : Finset ℕ) (k : ℕ) (hk : 0 < k) (T : Finset (Finset ℕ))
    (hT : ∀ A ∈ T, A ⊆ S ∧ A.card = 3) :
    ∃ c : ↥S → Fin k,
      (T.filter (fun A => ∃ j : Fin k, ∀ i : ↥S, (i : ℕ) ∈ A → c i = j)).card * k ^ 2 ≤ T.card := by
  have : NeZero k := ⟨Nat.pos_iff_ne_zero.mp hk⟩
  have hA : ∀ A ∈ T, ((Finset.univ : Finset (↥S → Fin k)).filter
      (fun c => ∃ j : Fin k, ∀ i : ↥S, (i : ℕ) ∈ A → c i = j)).card * k ^ 3 ≤ k * k ^ S.card := by
    intro A hAT
    obtain ⟨hAS, hA3⟩ := hT A hAT
    have hsub : (Finset.univ : Finset (↥S → Fin k)).filter
        (fun c => ∃ j : Fin k, ∀ i : ↥S, (i : ℕ) ∈ A → c i = j) ⊆
        (Finset.univ : Finset (Fin k)).biUnion (fun j =>
          (Finset.univ : Finset (↥S → Fin k)).filter
            (fun c => ∀ i : ↥S, (i : ℕ) ∈ A → c i = j)) := by
      intro c hc
      obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hc).2
      exact Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    calc ((Finset.univ : Finset (↥S → Fin k)).filter
          (fun c => ∃ j : Fin k, ∀ i : ↥S, (i : ℕ) ∈ A → c i = j)).card * k ^ 3
        ≤ (∑ j : Fin k, ((Finset.univ : Finset (↥S → Fin k)).filter
            (fun c => ∀ i : ↥S, (i : ℕ) ∈ A → c i = j)).card) * k ^ 3 :=
          Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
      _ = ∑ _j : Fin k, k ^ S.card := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => card_const_on S k A hAS hA3 j
      _ = k * k ^ S.card := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hswap : ∑ c : ↥S → Fin k,
        (T.filter (fun A => ∃ j : Fin k, ∀ i : ↥S, (i : ℕ) ∈ A → c i = j)).card =
      ∑ A ∈ T, ((Finset.univ : Finset (↥S → Fin k)).filter
        (fun c => ∃ j : Fin k, ∀ i : ↥S, (i : ℕ) ∈ A → c i = j)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have htot : ∑ c : ↥S → Fin k,
        (T.filter (fun A => ∃ j : Fin k, ∀ i : ↥S, (i : ℕ) ∈ A → c i = j)).card * k ^ 3 ≤
      ∑ _c : ↥S → Fin k, T.card * k := by
    have e2 : ∑ _c : ↥S → Fin k, T.card * k = k ^ S.card * (T.card * k) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_coe, smul_eq_mul]
    rw [← Finset.sum_mul, hswap, Finset.sum_mul, e2]
    calc ∑ A ∈ T, ((Finset.univ : Finset (↥S → Fin k)).filter
          (fun c => ∃ j : Fin k, ∀ i : ↥S, (i : ℕ) ∈ A → c i = j)).card * k ^ 3
        ≤ ∑ _A ∈ T, k * k ^ S.card := Finset.sum_le_sum hA
      _ = k ^ S.card * (T.card * k) := by
          rw [Finset.sum_const, smul_eq_mul]
          ring
  obtain ⟨c, -, hc⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty htot
  refine ⟨c, ?_⟩
  have h5 : (T.filter (fun A => ∃ j : Fin k, ∀ i : ↥S, (i : ℕ) ∈ A → c i = j)).card * k ^ 2 * k ≤
      T.card * k := by
    calc (T.filter (fun A => ∃ j : Fin k, ∀ i : ↥S, (i : ℕ) ∈ A → c i = j)).card * k ^ 2 * k
        = (T.filter (fun A => ∃ j : Fin k, ∀ i : ↥S, (i : ℕ) ∈ A → c i = j)).card * k ^ 3 := by
          ring
      _ ≤ T.card * k := hc
  exact Nat.le_of_mul_le_mul_right h5 hk

open scoped Classical in
theorem h3_main : ∀ (S : Finset ℕ) (k : ℕ), 0 < k →
    2 * ((S.powersetCard 3).filter (fun A => ∃ a d : ℕ, 0 < d ∧ A = {a, a + d, a + 2 * d})).card ≤ k ^ 3 * (k + 1) →
    ∃ B : Fin (k + k) → Finset ℕ, S ⊆ Finset.univ.biUnion B ∧
      ∀ i, B i ⊆ S ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
  intro S k hk hcount
  obtain ⟨T, hTdef⟩ : ∃ T : Finset (Finset ℕ), T = (S.powersetCard 3).filter
      (fun A => ∃ a d : ℕ, 0 < d ∧ A = {a, a + d, a + 2 * d}) := ⟨_, rfl⟩
  rw [← hTdef] at hcount
  have hTmem : ∀ A, A ∈ T ↔ (A ⊆ S ∧ A.card = 3) ∧
      ∃ a d : ℕ, 0 < d ∧ A = {a, a + d, a + 2 * d} := by
    intro A
    rw [hTdef, Finset.mem_filter, Finset.mem_powersetCard]
  obtain ⟨c, hc⟩ := exists_colouring S k hk T (fun A hA => ((hTmem A).mp hA).1)
  obtain ⟨M, hMdef⟩ : ∃ M : Finset (Finset ℕ), M =
      T.filter (fun A => ∃ j : Fin k, ∀ i : ↥S, (i : ℕ) ∈ A → c i = j) := ⟨_, rfl⟩
  rw [← hMdef] at hc
  have hM2 : 2 * M.card ≤ k * (k + 1) := by
    have h1 : 2 * (M.card * k ^ 2) ≤ k ^ 3 * (k + 1) := by omega
    have h2 : 2 * M.card * k ^ 2 ≤ k * (k + 1) * k ^ 2 := by
      calc 2 * M.card * k ^ 2 = 2 * (M.card * k ^ 2) := by ring
        _ ≤ k ^ 3 * (k + 1) := h1
        _ = k * (k + 1) * k ^ 2 := by ring
    exact Nat.le_of_mul_le_mul_right h2 (by positivity)
  obtain ⟨pt, hpt⟩ : ∃ pt : Finset ℕ → ℕ, ∀ A : Finset ℕ, A.Nonempty → pt A ∈ A :=
    ⟨fun A => if h : A.Nonempty then A.min' h else 0, fun A h => by
      simp only [dif_pos h]
      exact Finset.min'_mem A h⟩
  obtain ⟨R, hRdef⟩ : ∃ R : Finset ℕ, R = M.image pt := ⟨_, rfl⟩
  have hRcard : 2 * R.card ≤ k * (k + 1) := by
    have h : R.card ≤ M.card := by
      rw [hRdef]
      exact Finset.card_image_le
    omega
  obtain ⟨B₂, hB₂cov, hB₂⟩ := cover k R hRcard
  have hMT : ∀ A ∈ M, A ∈ T := fun A hA => by
    rw [hMdef] at hA
    exact (Finset.mem_filter.mp hA).1
  have hRS : R ⊆ S := by
    intro x hx
    rw [hRdef] at hx
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hx
    have hAT := (hTmem A).mp (hMT A hA)
    have hne : A.Nonempty := Finset.card_pos.mp (by rw [hAT.1.2]; norm_num)
    exact hAT.1.1 (hpt A hne)
  obtain ⟨B₁, hB₁def⟩ : ∃ B₁ : Fin k → Finset ℕ, ∀ j, B₁ j =
      (S \ R).filter (fun x => ∃ h : x ∈ S, c ⟨x, h⟩ = j) := ⟨_, fun _ => rfl⟩
  have hB₁free : ∀ j, ¬ ∃ a d : ℕ, 0 < d ∧ a ∈ B₁ j ∧ a + d ∈ B₁ j ∧ a + 2 * d ∈ B₁ j := by
    rintro j ⟨a, d, hd, h0, h1, h2⟩
    rw [hB₁def] at h0 h1 h2
    obtain ⟨h0S, h0', e0⟩ := Finset.mem_filter.mp h0
    obtain ⟨h1S, h1', e1⟩ := Finset.mem_filter.mp h1
    obtain ⟨h2S, h2', e2⟩ := Finset.mem_filter.mp h2
    have h0R := (Finset.mem_sdiff.mp h0S).2
    have h1R := (Finset.mem_sdiff.mp h1S).2
    have h2R := (Finset.mem_sdiff.mp h2S).2
    obtain ⟨A, hAdef⟩ : ∃ A : Finset ℕ, A = {a, a + d, a + 2 * d} := ⟨_, rfl⟩
    have hAmem : ∀ x, x ∈ A ↔ x = a ∨ x = a + d ∨ x = a + 2 * d := by
      intro x
      rw [hAdef]
      simp
    have hAS : A ⊆ S := by
      intro x hx
      rcases (hAmem x).mp hx with h | h | h
      · rw [h]
        exact h0'
      · rw [h]
        exact h1'
      · rw [h]
        exact h2'
    have hA3 : A.card = 3 :=
      Finset.card_eq_three.mpr ⟨a, a + d, a + 2 * d, by omega, by omega, by omega, hAdef⟩
    have hAT : A ∈ T := (hTmem A).mpr ⟨⟨hAS, hA3⟩, a, d, hd, hAdef⟩
    have hAM : A ∈ M := by
      rw [hMdef]
      refine Finset.mem_filter.mpr ⟨hAT, j, fun i hi => ?_⟩
      rcases (hAmem _).mp hi with h | h | h
      · have hi' : i = ⟨a, h0'⟩ := Subtype.ext h
        rw [hi']
        exact e0
      · have hi' : i = ⟨a + d, h1'⟩ := Subtype.ext h
        rw [hi']
        exact e1
      · have hi' : i = ⟨a + 2 * d, h2'⟩ := Subtype.ext h
        rw [hi']
        exact e2
    have hptR : pt A ∈ R := by
      rw [hRdef]
      exact Finset.mem_image_of_mem pt hAM
    have hptA : pt A ∈ A := hpt A (Finset.card_pos.mp (by rw [hA3]; norm_num))
    rcases (hAmem _).mp hptA with h | h | h
    · rw [h] at hptR
      exact h0R hptR
    · rw [h] at hptR
      exact h1R hptR
    · rw [h] at hptR
      exact h2R hptR
  refine ⟨Fin.append B₁ B₂, ?_, ?_⟩
  · intro x hx
    by_cases hxR : x ∈ R
    · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp (hB₂cov hxR)
      exact Finset.mem_biUnion.mpr
        ⟨Fin.natAdd k i, Finset.mem_univ _, by rw [Fin.append_right]; exact hi⟩
    · refine Finset.mem_biUnion.mpr ⟨Fin.castAdd k (c ⟨x, hx⟩), Finset.mem_univ _, ?_⟩
      rw [Fin.append_left, hB₁def]
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hx, hxR⟩, hx, rfl⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      refine ⟨?_, free_to_ap _ (hB₁free j)⟩
      rw [hB₁def]
      exact (Finset.filter_subset _ _).trans Finset.sdiff_subset
    · rw [Fin.append_right]
      exact ⟨(hB₂ j).1.trans hRS, free_to_ap _ (hB₂ j).2⟩

end E142Cover

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R1_H1_R2_H2_R1.H3 :=
  E142Cover.h3_main
