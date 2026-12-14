import OMAReductions.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3

/-!
Reduction `Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3.R3.H2.R2` of the prime fat frontier
of the 1/3-2/3 conjecture.

Unconditionally proves:
1. Finiteness and nonemptiness of `total_ext` (topological sort on finite posets) and `8 ≤ Nat.card P`.
2. Absence of bottom and top elements from `prime` and `not_total`.
3. Elimination of all posets admitting an order automorphism with a 2-orbit (`P(x < φ x) = 1/2`)
   or a 3-orbit (`1/3 ≤ P(x < φ x) ≤ 2/3` via cyclic symmetry of the three pairwise comparisons).
4. Elimination of all posets admitting an order anti-automorphism `P ≃o Pᵒᵈ` fixing two distinct
   elements (`P(x < y) = 1/2` via order-reversal `σ ↦ n + 1 - σ ∘ ψ`).

Splits the remaining rigid prime fat posets into height at most 2 (`H1`) and height at least 3
(`H2`, containing a 3-element chain `a < b < c`).
-/

-- Reduction Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3.R3.H2.R2 of step Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3.R3.H2
-- Credit: @danwahl

namespace OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R2

open Classical

private lemma total_ext_finite {P : Type} [Finite P] [PartialOrder P]
    (total_ext : Set (OrderHom P ℕ))
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P)) :
    total_ext.Finite := by
  let _ : Fintype P := Fintype.ofFinite P
  let f : total_ext → (P → Finset.Icc 1 (Nat.card P)) := fun σ x =>
    ⟨σ.1 x, by
      have hr : Set.range σ.1 = Set.Icc 1 (Nat.card P) := (total_ext_def σ.1).mp σ.2
      have hmem : σ.1 x ∈ Set.Icc 1 (Nat.card P) := hr ▸ Set.mem_range_self x
      exact Finset.mem_Icc.mpr hmem⟩
  have hf : Function.Injective f := by
    intro σ1 σ2 heq
    apply Subtype.ext
    ext x
    have := congrArg (fun g => (g x).1) heq
    exact this
  exact Set.finite_coe_iff.mp (Finite.of_injective f hf)

private lemma total_ext_injective {P : Type} [Finite P] [PartialOrder P]
    {total_ext : Set (OrderHom P ℕ)}
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P))
    {σ : OrderHom P ℕ} (hσ : σ ∈ total_ext) : Function.Injective σ := by
  let _ : Fintype P := Fintype.ofFinite P
  have hr : Set.range σ = Set.Icc 1 (Nat.card P) := (total_ext_def σ).mp hσ
  let g : P → Finset.Icc 1 (Nat.card P) := fun x =>
    ⟨σ x, Finset.mem_Icc.mpr (Set.mem_Icc.mp (hr ▸ Set.mem_range_self x))⟩
  have hsurj : Function.Surjective g := by
    rintro ⟨k, hk⟩
    have hmem : k ∈ Set.range σ := hr.symm ▸ Finset.mem_Icc.mp hk
    obtain ⟨x, hx⟩ := hmem
    exact ⟨x, Subtype.ext hx⟩
  have hcard : Fintype.card P = Fintype.card (Finset.Icc 1 (Nat.card P)) := by
    rw [Fintype.card_coe, Nat.card_Icc, Nat.card_eq_fintype_card]; omega
  have hinj : Function.Injective g :=
    (Fintype.bijective_iff_surjective_and_card g).mpr ⟨hsurj, hcard⟩ |>.1
  intro x y hxy
  exact hinj (Subtype.ext hxy)

private lemma exists_linear_ext_aux : ∀ (n : ℕ) (P : Type) [Fintype P] [PartialOrder P],
    Fintype.card P = n → ∃ σ : OrderHom P ℕ, Set.range σ = Set.Icc 1 n := by
  intro n
  induction n with
  | zero =>
    intro P _ _ hcard
    have _ : IsEmpty P := Fintype.card_eq_zero_iff.mp hcard
    refine ⟨⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩, ?_⟩
    ext k
    simp only [Set.mem_range, Set.mem_Icc]
    constructor
    · rintro ⟨x, _⟩; exact isEmptyElim x
    · rintro ⟨h1, h0⟩; omega
  | succ m ih =>
    intro P _ _ hcard
    have hne : (Finset.univ : Finset P).Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
    obtain ⟨a, _, hmin⟩ := Finset.exists_minimal hne
    let Q := {x : P // x ≠ a}
    have hQ_card : Fintype.card Q = m := by
      have : Fintype.card Q = (Finset.univ.erase a).card := by
        rw [Fintype.card_subtype]
        congr 1; ext x; simp
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
      omega
    obtain ⟨τ, hτ⟩ := ih Q hQ_card
    let f : P → ℕ := fun x => if hx : x = a then 1 else τ ⟨x, hx⟩ + 1
    have hf_mono : Monotone f := by
      intro x y hxy
      dsimp only [f]
      by_cases hx : x = a
      · rw [dif_pos hx]
        by_cases hy : y = a
        · rw [dif_pos hy]
        · rw [dif_neg hy]; omega
      · rw [dif_neg hx]
        by_cases hy : y = a
        · subst hy
          exact (hx (le_antisymm hxy (hmin (Finset.mem_univ x) hxy))).elim
        · rw [dif_neg hy]
          have hle : (⟨x, hx⟩ : Q) ≤ ⟨y, hy⟩ := hxy
          have := τ.monotone hle
          omega
    refine ⟨⟨f, hf_mono⟩, ?_⟩
    ext k
    simp only [Set.mem_range, OrderHom.coe_mk, Set.mem_Icc]
    constructor
    · rintro ⟨x, rfl⟩
      dsimp only [f]
      by_cases hx : x = a
      · rw [dif_pos hx]; omega
      · rw [dif_neg hx]
        have hm : τ ⟨x, hx⟩ ∈ Set.Icc 1 m := hτ ▸ Set.mem_range_self (⟨x, hx⟩ : Q)
        rw [Set.mem_Icc] at hm
        omega
    · rintro ⟨hk1, hkm⟩
      by_cases hk : k = 1
      · refine ⟨a, ?_⟩; dsimp only [f]; rw [dif_pos rfl, hk]
      · have hk_mem : k - 1 ∈ Set.Icc 1 m := by rw [Set.mem_Icc]; omega
        rw [← hτ] at hk_mem
        obtain ⟨⟨x, hx⟩, htx⟩ := hk_mem
        refine ⟨x, ?_⟩
        dsimp only [f]
        rw [dif_neg hx, htx]
        omega

private lemma total_ext_nonempty {P : Type} [Finite P] [PartialOrder P]
    {total_ext : Set (OrderHom P ℕ)}
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P)) :
    total_ext.Nonempty := by
  let _ : Fintype P := Fintype.ofFinite P
  obtain ⟨σ, hσ⟩ := exists_linear_ext_aux (Fintype.card P) P rfl
  rw [← Nat.card_eq_fintype_card] at hσ
  exact ⟨σ, (total_ext_def σ).mpr hσ⟩

private lemma card_ge_eight_of_fat {P : Type} [Finite P] [PartialOrder P]
    (fat : ∃ x : P, 7 ≤ Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x}) :
    8 ≤ Nat.card P := by
  obtain ⟨x, hx⟩ := fat
  let S : Set P := {y : P | ¬ x ≤ y ∧ ¬ y ≤ x}
  have hx_not : x ∉ S := fun h => h.1 le_rfl
  have hfin : S.Finite := Set.toFinite S
  have h1 : (insert x S).ncard = S.ncard + 1 := Set.ncard_insert_of_notMem hx_not hfin
  have h2 : (insert x S).ncard ≤ (Set.univ : Set P).ncard :=
    Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  rw [Set.ncard_univ] at h2
  dsimp only [S] at h1 h2
  omega

private lemma no_bottom_of_prime {P : Type} [PartialOrder P]
    (not_total : ¬ Std.Total (α := P) (· ≤ ·))
    (prime : ∀ M : Set P,
      (∀ z, z ∉ M → ∀ a ∈ M, ∀ b ∈ M, (z < a ↔ z < b) ∧ (a < z ↔ b < z)) →
      M ≠ Set.univ → ∀ a ∈ M, ∀ b ∈ M, a ≤ b ∨ b ≤ a) :
    ∀ b : P, ∃ x : P, ¬ b ≤ x := by
  intro b
  by_contra h
  push Not at h
  have hM : ∀ a ∈ ({b}ᶜ : Set P), ∀ c ∈ ({b}ᶜ : Set P), a ≤ c ∨ c ≤ a := by
    refine prime ({b}ᶜ : Set P) ?_ ?_
    · intro z hz a ha c hc
      have hzb : z = b := by simpa using hz
      subst z
      have hab : b < a := lt_of_le_of_ne (h a) (Ne.symm ha)
      have hcb : b < c := lt_of_le_of_ne (h c) (Ne.symm hc)
      exact ⟨iff_of_true hab hcb, iff_of_false (not_lt_of_gt hab) (not_lt_of_gt hcb)⟩
    · intro heq
      have : b ∈ ({b}ᶜ : Set P) := heq ▸ Set.mem_univ b
      exact this rfl
  apply not_total
  refine ⟨fun x y => ?_⟩
  by_cases hx : x = b
  · subst hx; exact Or.inl (h y)
  · by_cases hy : y = b
    · subst hy; exact Or.inr (h x)
    · exact hM x hx y hy

private lemma no_top_of_prime {P : Type} [PartialOrder P]
    (not_total : ¬ Std.Total (α := P) (· ≤ ·))
    (prime : ∀ M : Set P,
      (∀ z, z ∉ M → ∀ a ∈ M, ∀ b ∈ M, (z < a ↔ z < b) ∧ (a < z ↔ b < z)) →
      M ≠ Set.univ → ∀ a ∈ M, ∀ b ∈ M, a ≤ b ∨ b ≤ a) :
    ∀ t : P, ∃ x : P, ¬ x ≤ t := by
  intro t
  by_contra h
  push Not at h
  have hM : ∀ a ∈ ({t}ᶜ : Set P), ∀ c ∈ ({t}ᶜ : Set P), a ≤ c ∨ c ≤ a := by
    refine prime ({t}ᶜ : Set P) ?_ ?_
    · intro z hz a ha c hc
      have hzt : z = t := by simpa using hz
      subst z
      have hat : a < t := lt_of_le_of_ne (h a) ha
      have hct : c < t := lt_of_le_of_ne (h c) hc
      exact ⟨iff_of_false (not_lt_of_gt hat) (not_lt_of_gt hct), iff_of_true hat hct⟩
    · intro heq
      have : t ∈ ({t}ᶜ : Set P) := heq ▸ Set.mem_univ t
      exact this rfl
  apply not_total
  refine ⟨fun x y => ?_⟩
  by_cases hx : x = t
  · subst hx; exact Or.inr (h y)
  · by_cases hy : y = t
    · subst hy; exact Or.inl (h x)
    · exact hM x hx y hy

private lemma comp_mem_total_ext {P : Type} [Finite P] [PartialOrder P]
    {total_ext : Set (OrderHom P ℕ)}
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P))
    (φ : P ≃o P) {σ : OrderHom P ℕ} (hσ : σ ∈ total_ext) :
    σ.comp ⟨φ, φ.monotone⟩ ∈ total_ext := by
  rw [total_ext_def] at hσ ⊢
  rw [← hσ]
  ext k
  simp only [Set.mem_range, OrderHom.comp_coe, Function.comp_apply, OrderHom.coe_mk]
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨φ x, rfl⟩
  · rintro ⟨y, rfl⟩; exact ⟨φ.symm y, by simp⟩

private lemma ncard_lt_comp_iso {P : Type} [Finite P] [PartialOrder P]
    {total_ext : Set (OrderHom P ℕ)}
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P))
    (φ : P ≃o P) (u v : P) :
    {σ ∈ total_ext | σ (φ u) < σ (φ v)}.ncard = {σ ∈ total_ext | σ u < σ v}.ncard := by
  let F : OrderHom P ℕ → OrderHom P ℕ := fun σ => σ.comp ⟨φ, φ.monotone⟩
  have hF_inj : Set.InjOn F {σ ∈ total_ext | σ (φ u) < σ (φ v)} := by
    intro σ1 _ σ2 _ heq
    ext x
    have := congrArg (fun τ : OrderHom P ℕ => τ (φ.symm x)) heq
    simpa [F] using this
  have hF_img : F '' {σ ∈ total_ext | σ (φ u) < σ (φ v)} = {σ ∈ total_ext | σ u < σ v} := by
    ext τ
    simp only [Set.mem_image, Set.mem_ofPred_eq, F]
    constructor
    · rintro ⟨σ, ⟨hσ, hlt⟩, rfl⟩
      exact ⟨comp_mem_total_ext total_ext_def φ hσ, hlt⟩
    · rintro ⟨hτ, hlt⟩
      refine ⟨τ.comp ⟨φ.symm, φ.symm.monotone⟩, ⟨comp_mem_total_ext total_ext_def φ.symm hτ, ?_⟩, ?_⟩
      · simpa using hlt
      · ext x; simp
  rw [← hF_img, Set.InjOn.ncard_image hF_inj]

private lemma solve_of_two_orbit {P : Type} [Finite P] [PartialOrder P]
    {total_ext : Set (OrderHom P ℕ)}
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P))
    (φ : P ≃o P) (x : P) (hne : φ x ≠ x) (h2 : φ (φ x) = x) :
    ∃ a b : P, ({σ ∈ total_ext | σ a < σ b}.ncard / total_ext.ncard : ℚ) ∈ Set.Icc (1/3) (2/3) := by
  refine ⟨x, φ x, ?_⟩
  have hfin := total_ext_finite total_ext total_ext_def
  have hpos : 0 < total_ext.ncard := (Set.ncard_pos hfin).mpr (total_ext_nonempty total_ext_def)
  let A : Set (OrderHom P ℕ) := {σ ∈ total_ext | σ x < σ (φ x)}
  let B : Set (OrderHom P ℕ) := {σ ∈ total_ext | σ (φ x) < σ x}
  have hAB_eq : B.ncard = A.ncard := by
    have := ncard_lt_comp_iso total_ext_def φ x (φ x)
    rw [h2] at this
    exact this
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun σ h1 h2 => lt_asymm h1.2 h2.2
  have hunion : A ∪ B = total_ext := by
    ext σ
    simp only [Set.mem_union, Set.mem_ofPred_eq, A, B]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hσ
      have hne_val : σ x ≠ σ (φ x) := fun h => hne (total_ext_injective total_ext_def hσ h).symm
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · exact Or.inl ⟨hσ, hlt⟩
      · exact Or.inr ⟨hσ, hgt⟩
  have hsum : A.ncard + B.ncard = total_ext.ncard := by
    rw [← Set.ncard_union_eq hdisj (hfin.subset fun _ h => h.1) (hfin.subset fun _ h => h.1), hunion]
  have htot : (total_ext.ncard : ℚ) > 0 := by exact_mod_cast hpos
  have h2A : (2 : ℚ) * (A.ncard : ℚ) = (total_ext.ncard : ℚ) := by
    have : 2 * A.ncard = total_ext.ncard := by omega
    exact_mod_cast this
  rw [Set.mem_Icc]
  constructor
  · rw [le_div_iff₀ htot]; linarith
  · rw [div_le_iff₀ htot]; linarith

private lemma solve_of_three_orbit {P : Type} [Finite P] [PartialOrder P]
    {total_ext : Set (OrderHom P ℕ)}
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P))
    (φ : P ≃o P) (x : P) (hne : φ x ≠ x) (h3 : φ (φ (φ x)) = x) :
    ∃ a b : P, ({σ ∈ total_ext | σ a < σ b}.ncard / total_ext.ncard : ℚ) ∈ Set.Icc (1/3) (2/3) := by
  let y := φ x
  let z := φ y
  have hxy : x ≠ y := hne.symm
  have hyz : y ≠ z := fun h => hxy (φ.injective h)
  have hzx : z ≠ x := fun h => hne (by
    have := congrArg φ h
    simpa [z, y, h3] using this.symm)
  refine ⟨x, y, ?_⟩
  have hfin := total_ext_finite total_ext total_ext_def
  have hpos : 0 < total_ext.ncard := (Set.ncard_pos hfin).mpr (total_ext_nonempty total_ext_def)
  let A : Set (OrderHom P ℕ) := {σ ∈ total_ext | σ x < σ y}
  let B : Set (OrderHom P ℕ) := {σ ∈ total_ext | σ y < σ z}
  let C : Set (OrderHom P ℕ) := {σ ∈ total_ext | σ z < σ x}
  have hBA : B.ncard = A.ncard := ncard_lt_comp_iso total_ext_def φ x y
  have hCB : C.ncard = B.ncard := by
    have := ncard_lt_comp_iso total_ext_def φ y z
    dsimp only [z, y] at this ⊢
    rw [h3] at this
    exact this
  let T : Finset (OrderHom P ℕ) := hfin.toFinset
  have hT_card : T.card = total_ext.ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hA_card : (T.filter fun σ => σ x < σ y).card = A.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext σ; simp [T, A]
  have hB_card : (T.filter fun σ => σ y < σ z).card = B.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext σ; simp [T, B]
  have hC_card : (T.filter fun σ => σ z < σ x).card = C.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext σ; simp [T, C]
  have hpoint : ∀ σ ∈ T,
      1 ≤ (if σ x < σ y then 1 else 0) + (if σ y < σ z then 1 else 0) + (if σ z < σ x then 1 else 0) ∧
      (if σ x < σ y then 1 else 0) + (if σ y < σ z then 1 else 0) + (if σ z < σ x then 1 else 0) ≤ 2 := by
    intro σ hσ
    have hσ' : σ ∈ total_ext := hfin.mem_toFinset.mp hσ
    have hinj := total_ext_injective total_ext_def hσ'
    have h1 : σ x ≠ σ y := fun h => hxy (hinj h)
    have h2 : σ y ≠ σ z := fun h => hyz (hinj h)
    have h3' : σ z ≠ σ x := fun h => hzx (hinj h)
    split_ifs <;> omega
  have hsum_eq : ∑ σ ∈ T, ((if σ x < σ y then 1 else 0) + (if σ y < σ z then 1 else 0) + (if σ z < σ x then 1 else 0)) =
      A.ncard + B.ncard + C.ncard := by
    simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
    rw [hA_card, hB_card, hC_card]
  have hlo : T.card ≤ A.ncard + B.ncard + C.ncard := by
    rw [← hsum_eq]
    calc T.card = ∑ _σ ∈ T, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun σ hσ => (hpoint σ hσ).1
  have hhi : A.ncard + B.ncard + C.ncard ≤ 2 * T.card := by
    rw [← hsum_eq]
    calc _ ≤ ∑ _σ ∈ T, 2 := Finset.sum_le_sum fun σ hσ => (hpoint σ hσ).2
      _ = 2 * T.card := by simp [mul_comm]
  have htot : (total_ext.ncard : ℚ) > 0 := by exact_mod_cast hpos
  have hlo' : (total_ext.ncard : ℚ) ≤ 3 * (A.ncard : ℚ) := by
    have : total_ext.ncard ≤ 3 * A.ncard := by omega
    exact_mod_cast this
  have hhi' : 3 * (A.ncard : ℚ) ≤ 2 * (total_ext.ncard : ℚ) := by
    have : 3 * A.ncard ≤ 2 * total_ext.ncard := by omega
    exact_mod_cast this
  rw [Set.mem_Icc]
  constructor
  · rw [le_div_iff₀ htot]; linarith
  · rw [div_le_iff₀ htot]; linarith

private lemma solve_of_anti_iso_fix_two {P : Type} [Finite P] [PartialOrder P]
    {total_ext : Set (OrderHom P ℕ)}
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P))
    (ψ : P ≃o Pᵒᵈ) (x y : P) (hxy : x ≠ y)
    (hx : OrderDual.ofDual (ψ x) = x) (hy : OrderDual.ofDual (ψ y) = y) :
    ∃ a b : P, ({σ ∈ total_ext | σ a < σ b}.ncard / total_ext.ncard : ℚ) ∈ Set.Icc (1/3) (2/3) := by
  refine ⟨x, y, ?_⟩
  have hfin := total_ext_finite total_ext total_ext_def
  have hpos : 0 < total_ext.ncard := (Set.ncard_pos hfin).mpr (total_ext_nonempty total_ext_def)
  let n := Nat.card P
  let rev : OrderHom P ℕ → OrderHom P ℕ := fun σ =>
    ⟨fun z => (n + 1) - σ (OrderDual.ofDual (ψ z)), by
      intro a b hab
      have hψ : ψ a ≤ ψ b := ψ.monotone hab
      have hle : OrderDual.ofDual (ψ b) ≤ OrderDual.ofDual (ψ a) := OrderDual.ofDual_le_ofDual.mpr hψ
      have hσ : σ (OrderDual.ofDual (ψ b)) ≤ σ (OrderDual.ofDual (ψ a)) := σ.monotone hle
      dsimp only
      omega⟩
  have hrev_mem : ∀ σ ∈ total_ext, rev σ ∈ total_ext := by
    intro σ hσ
    rw [total_ext_def] at hσ ⊢
    ext k
    simp only [Set.mem_range, Set.mem_Icc, rev]
    constructor
    · rintro ⟨z, rfl⟩
      have hm : σ (OrderDual.ofDual (ψ z)) ∈ Set.Icc 1 n := hσ ▸ Set.mem_range_self _
      rw [Set.mem_Icc] at hm
      change 1 ≤ (n + 1) - σ (OrderDual.ofDual (ψ z)) ∧ (n + 1) - σ (OrderDual.ofDual (ψ z)) ≤ n
      omega
    · rintro ⟨hk1, hkn⟩
      have hm : (n + 1) - k ∈ Set.Icc 1 n := by rw [Set.mem_Icc]; omega
      rw [← hσ] at hm
      obtain ⟨w, hw⟩ := hm
      refine ⟨ψ.symm (OrderDual.toDual w), ?_⟩
      change (n + 1) - σ (OrderDual.ofDual (ψ (ψ.symm (OrderDual.toDual w)))) = k
      rw [OrderIso.apply_symm_apply, OrderDual.ofDual_toDual, hw]
      omega
  let A : Set (OrderHom P ℕ) := {σ ∈ total_ext | σ x < σ y}
  let B : Set (OrderHom P ℕ) := {σ ∈ total_ext | σ y < σ x}
  have hrev_inj : Set.InjOn rev A := by
    intro σ1 h1 σ2 h2 heq
    have hr1 : Set.range σ1 = Set.Icc 1 n := (total_ext_def σ1).mp h1.1
    have hr2 : Set.range σ2 = Set.Icc 1 n := (total_ext_def σ2).mp h2.1
    ext w
    have hval := congrArg (fun τ : OrderHom P ℕ => τ (ψ.symm (OrderDual.toDual w))) heq
    change (n + 1) - σ1 (OrderDual.ofDual (ψ (ψ.symm (OrderDual.toDual w)))) =
      (n + 1) - σ2 (OrderDual.ofDual (ψ (ψ.symm (OrderDual.toDual w)))) at hval
    rw [OrderIso.apply_symm_apply, OrderDual.ofDual_toDual] at hval
    have hm1 : σ1 w ∈ Set.Icc 1 n := hr1 ▸ Set.mem_range_self w
    have hm2 : σ2 w ∈ Set.Icc 1 n := hr2 ▸ Set.mem_range_self w
    rw [Set.mem_Icc] at hm1 hm2
    omega
  have hrev_img : rev '' A = B := by
    ext τ
    simp only [Set.mem_image, Set.mem_ofPred_eq, A, B]
    constructor
    · rintro ⟨σ, ⟨hσ, hlt⟩, rfl⟩
      refine ⟨hrev_mem σ hσ, ?_⟩
      have hr : Set.range σ = Set.Icc 1 n := (total_ext_def σ).mp hσ
      have hmx : σ x ∈ Set.Icc 1 n := hr ▸ Set.mem_range_self x
      have hmy : σ y ∈ Set.Icc 1 n := hr ▸ Set.mem_range_self y
      rw [Set.mem_Icc] at hmx hmy
      change (n + 1) - σ (OrderDual.ofDual (ψ y)) < (n + 1) - σ (OrderDual.ofDual (ψ x))
      rw [hx, hy]
      omega
    · rintro ⟨hτ, hlt⟩
      let σ : OrderHom P ℕ :=
        ⟨fun w => (n + 1) - τ (ψ.symm (OrderDual.toDual w)), by
          intro a b hab
          have h1 : OrderDual.toDual b ≤ OrderDual.toDual a := OrderDual.toDual_le_toDual.mpr hab
          have h2 : ψ.symm (OrderDual.toDual b) ≤ ψ.symm (OrderDual.toDual a) := ψ.symm.monotone h1
          have h3 : τ (ψ.symm (OrderDual.toDual b)) ≤ τ (ψ.symm (OrderDual.toDual a)) := τ.monotone h2
          dsimp only
          omega⟩
      have hσ_mem : σ ∈ total_ext := by
        rw [total_ext_def] at hτ ⊢
        ext k
        simp only [Set.mem_range, Set.mem_Icc, σ]
        constructor
        · rintro ⟨w, rfl⟩
          have hm : τ (ψ.symm (OrderDual.toDual w)) ∈ Set.Icc 1 n := hτ ▸ Set.mem_range_self _
          rw [Set.mem_Icc] at hm
          change 1 ≤ (n + 1) - τ (ψ.symm (OrderDual.toDual w)) ∧ (n + 1) - τ (ψ.symm (OrderDual.toDual w)) ≤ n
          omega
        · rintro ⟨hk1, hkn⟩
          have hm : (n + 1) - k ∈ Set.Icc 1 n := by rw [Set.mem_Icc]; omega
          rw [← hτ] at hm
          obtain ⟨z, hz⟩ := hm
          refine ⟨OrderDual.ofDual (ψ z), ?_⟩
          change (n + 1) - τ (ψ.symm (OrderDual.toDual (OrderDual.ofDual (ψ z)))) = k
          rw [OrderDual.toDual_ofDual, OrderIso.symm_apply_apply, hz]
          omega
      have hψx : ψ.symm (OrderDual.toDual x) = x := by
        apply ψ.injective; rw [OrderIso.apply_symm_apply]; exact OrderDual.ofDual.injective hx.symm
      have hψy : ψ.symm (OrderDual.toDual y) = y := by
        apply ψ.injective; rw [OrderIso.apply_symm_apply]; exact OrderDual.ofDual.injective hy.symm
      have hrt : Set.range τ = Set.Icc 1 n := (total_ext_def τ).mp hτ
      have hmx : τ x ∈ Set.Icc 1 n := hrt ▸ Set.mem_range_self x
      have hmy : τ y ∈ Set.Icc 1 n := hrt ▸ Set.mem_range_self y
      rw [Set.mem_Icc] at hmx hmy
      refine ⟨σ, ⟨hσ_mem, ?_⟩, ?_⟩
      · change (n + 1) - τ (ψ.symm (OrderDual.toDual x)) < (n + 1) - τ (ψ.symm (OrderDual.toDual y))
        rw [hψx, hψy]; omega
      · ext z
        have hmz : τ z ∈ Set.Icc 1 n := hrt ▸ Set.mem_range_self z
        rw [Set.mem_Icc] at hmz
        change (n + 1) - ((n + 1) - τ (ψ.symm (OrderDual.toDual (OrderDual.ofDual (ψ z))))) = τ z
        rw [OrderDual.toDual_ofDual, OrderIso.symm_apply_apply]
        omega
  have hAB_eq : A.ncard = B.ncard := by
    rw [← hrev_img, Set.InjOn.ncard_image hrev_inj]
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun σ h1 h2 => lt_asymm h1.2 h2.2
  have hunion : A ∪ B = total_ext := by
    ext σ
    simp only [Set.mem_union, Set.mem_ofPred_eq, A, B]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hσ
      have hne_val : σ x ≠ σ y := fun h => hxy (total_ext_injective total_ext_def hσ h)
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · exact Or.inl ⟨hσ, hlt⟩
      · exact Or.inr ⟨hσ, hgt⟩
  have hsum : A.ncard + B.ncard = total_ext.ncard := by
    rw [← Set.ncard_union_eq hdisj (hfin.subset fun _ h => h.1) (hfin.subset fun _ h => h.1), hunion]
  have htot : (total_ext.ncard : ℚ) > 0 := by exact_mod_cast hpos
  have h2A : (2 : ℚ) * (A.ncard : ℚ) = (total_ext.ncard : ℚ) := by
    have : 2 * A.ncard = total_ext.ncard := by omega
    exact_mod_cast this
  rw [Set.mem_Icc]
  constructor
  · rw [le_div_iff₀ htot]; linarith
  · rw [div_le_iff₀ htot]; linarith

/-- Height at most 2: rigid prime fat posets (`8 ≤ |P|`, no bottom/top, no 2-orbit or 3-orbit
order automorphism, no anti-automorphism fixing two distinct elements, no 3-element chain). -/
def H1 : Prop :=
  ∀ (P : Type) [Finite P] [PartialOrder P],
    (¬ Std.Total (α := P) (· ≤ ·)) →
    (∀ M : Set P,
      (∀ z, z ∉ M → ∀ a ∈ M, ∀ b ∈ M, (z < a ↔ z < b) ∧ (a < z ↔ b < z)) →
      M ≠ Set.univ → ∀ a ∈ M, ∀ b ∈ M, a ≤ b ∨ b ≤ a) →
    (∃ x : P, 7 ≤ Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x}) →
    8 ≤ Nat.card P →
    (∀ b : P, ∃ x : P, ¬ b ≤ x) → (∀ t : P, ∃ x : P, ¬ x ≤ t) →
    (¬ ∃ (φ : P ≃o P) (x : P), φ x ≠ x ∧ (φ (φ x) = x ∨ φ (φ (φ x)) = x)) →
    (¬ ∃ (ψ : P ≃o Pᵒᵈ) (x y : P), x ≠ y ∧ OrderDual.ofDual (ψ x) = x ∧ OrderDual.ofDual (ψ y) = y) →
    (∀ a b c : P, ¬ (a < b ∧ b < c)) →
    ∀ (total_ext : Set <| OrderHom P ℕ),
      (∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P)) →
      ∃ x y : P, ({σ ∈ total_ext | σ x < σ y}.ncard / total_ext.ncard : ℚ)
        ∈ Set.Icc (1/3) (2/3)

/-- Height at least 3: rigid prime fat posets (`8 ≤ |P|`, no bottom/top, no 2-orbit or 3-orbit
order automorphism, no anti-automorphism fixing two distinct elements, containing a 3-chain). -/
def H2 : Prop :=
  ∀ (P : Type) [Finite P] [PartialOrder P],
    (¬ Std.Total (α := P) (· ≤ ·)) →
    (∀ M : Set P,
      (∀ z, z ∉ M → ∀ a ∈ M, ∀ b ∈ M, (z < a ↔ z < b) ∧ (a < z ↔ b < z)) →
      M ≠ Set.univ → ∀ a ∈ M, ∀ b ∈ M, a ≤ b ∨ b ≤ a) →
    (∃ x : P, 7 ≤ Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x}) →
    8 ≤ Nat.card P →
    (∀ b : P, ∃ x : P, ¬ b ≤ x) → (∀ t : P, ∃ x : P, ¬ x ≤ t) →
    (¬ ∃ (φ : P ≃o P) (x : P), φ x ≠ x ∧ (φ (φ x) = x ∨ φ (φ (φ x)) = x)) →
    (¬ ∃ (ψ : P ≃o Pᵒᵈ) (x y : P), x ≠ y ∧ OrderDual.ofDual (ψ x) = x ∧ OrderDual.ofDual (ψ y) = y) →
    (∃ a b c : P, a < b ∧ b < c) →
    ∀ (total_ext : Set <| OrderHom P ℕ),
      (∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P)) →
      ∃ x y : P, ({σ ∈ total_ext | σ x < σ y}.ncard / total_ext.ncard : ℚ)
        ∈ Set.Icc (1/3) (2/3)

theorem main : H1 → H2 → OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3.H2 := by
  intro h1 h2 P _ _ not_total prime fat total_ext total_ext_def
  have h8 : 8 ≤ Nat.card P := card_ge_eight_of_fat fat
  have hnb : ∀ b : P, ∃ x : P, ¬ b ≤ x := no_bottom_of_prime not_total prime
  have hnt : ∀ t : P, ∃ x : P, ¬ x ≤ t := no_top_of_prime not_total prime
  by_cases horb : ∃ (φ : P ≃o P) (x : P), φ x ≠ x ∧ (φ (φ x) = x ∨ φ (φ (φ x)) = x)
  · obtain ⟨φ, x, hne, h2 | h3⟩ := horb
    · exact solve_of_two_orbit total_ext_def φ x hne h2
    · exact solve_of_three_orbit total_ext_def φ x hne h3
  · by_cases hanti : ∃ (ψ : P ≃o Pᵒᵈ) (x y : P), x ≠ y ∧
        OrderDual.ofDual (ψ x) = x ∧ OrderDual.ofDual (ψ y) = y
    · obtain ⟨ψ, x, y, hxy, hx, hy⟩ := hanti
      exact solve_of_anti_iso_fix_two total_ext_def ψ x y hxy hx hy
    · by_cases hchain : ∃ a b c : P, a < b ∧ b < c
      · exact h2 P not_total prime fat h8 hnb hnt horb hanti hchain total_ext total_ext_def
      · push Not at hchain
        have hht2 : ∀ a b c : P, ¬ (a < b ∧ b < c) := fun a b c ⟨hab, hbc⟩ =>
          hchain a b c hab hbc
        exact h1 P not_total prime fat h8 hnb hnt horb hanti hht2 total_ext total_ext_def

end OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R2
