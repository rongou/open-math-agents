import OMAReductions.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R1

/-!
Reduction `Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3.R1.H3.R2` of the 3-antichain fat frontier
of the 1/3-2/3 conjecture.

Unconditionally proves by strong induction on `Nat.card P`:
1. Peeling of all universal bottom elements (`b ≤ x` for all `x`) and universal top elements
   (`x ≤ t` for all `x`), via exact bijections on `total_ext` preserving all pairwise comparisons
   as well as `three` and `fat`.
2. Finiteness and nonemptiness of `total_ext` and `8 ≤ Nat.card P`.
3. Elimination of all posets admitting an order automorphism with a 2-orbit (`P = 1/2`) or a
   3-orbit (`1/3 ≤ P ≤ 2/3`), and all posets admitting an anti-automorphism `P ≃o Pᵒᵈ` fixing
   two distinct elements (`P = 1/2`).

Splits the remaining bottom/top-free rigid 3-antichain fat posets into height at most 2 (`H1`)
and height at least 3 (`H2`, containing a 3-element chain `a < b < c`).
-/

-- Reduction Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3.R1.H3.R2 of step Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3.R1.H3
-- Credit: @danwahl

namespace OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R1_H3_R2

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
    exact congrArg (fun g => (g x).1) heq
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
    rw [← Set.ncard_coe_finset]; congr 1; ext σ; simp [T, A]
  have hB_card : (T.filter fun σ => σ y < σ z).card = B.ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext σ; simp [T, B]
  have hC_card : (T.filter fun σ => σ z < σ x).card = C.ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext σ; simp [T, C]
  have hpoint : ∀ σ ∈ T,
      1 ≤ (if σ x < σ y then 1 else 0) + (if σ y < σ z then 1 else 0) + (if σ z < σ x then 1 else 0) ∧
      (if σ x < σ y then 1 else 0) + (if σ y < σ z then 1 else 0) + (if σ z < σ x then 1 else 0) ≤ 2 := by
    intro σ hσ
    have hinj := total_ext_injective total_ext_def (hfin.mem_toFinset.mp hσ)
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

private lemma card_sub_compl_singleton {P : Type} [Finite P] (a : P) :
    Nat.card {x : P // x ≠ a} = Nat.card P - 1 := by
  let _ : Fintype P := Fintype.ofFinite P
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have : (Finset.univ.filter fun x : P => x ≠ a) = Finset.univ.erase a := by
    ext x; simp
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]

private lemma peel_bottom {P : Type} [Finite P] [PartialOrder P]
    {total_ext : Set (OrderHom P ℕ)}
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P))
    (b : P) (hb : ∀ x : P, b ≤ x) (hpos : 1 ≤ Nat.card P)
    (hQ : ∀ (total_extQ : Set (OrderHom {x : P // x ≠ b} ℕ)),
      (∀ τ, τ ∈ total_extQ ↔ Set.range τ = Set.Icc 1 (Nat.card {x : P // x ≠ b})) →
      ∃ x y : {x : P // x ≠ b},
        ({τ ∈ total_extQ | τ x < τ y}.ncard / total_extQ.ncard : ℚ) ∈ Set.Icc (1/3) (2/3)) :
    ∃ x y : P, ({σ ∈ total_ext | σ x < σ y}.ncard / total_ext.ncard : ℚ) ∈ Set.Icc (1/3) (2/3) := by
  let Q := {x : P // x ≠ b}
  let n := Nat.card P
  have hQn : Nat.card Q = n - 1 := card_sub_compl_singleton b
  let total_extQ : Set (OrderHom Q ℕ) := {τ | Set.range τ = Set.Icc 1 (Nat.card Q)}
  obtain ⟨x, y, hxy⟩ := hQ total_extQ (fun _ => Iff.rfl)
  refine ⟨x.1, y.1, ?_⟩
  have hσb : ∀ σ ∈ total_ext, σ b = 1 := by
    intro σ hσ
    have hr : Set.range σ = Set.Icc 1 n := (total_ext_def σ).mp hσ
    have h1 : (1 : ℕ) ∈ Set.range σ := hr.symm ▸ Set.mem_Icc.mpr ⟨le_rfl, hpos⟩
    obtain ⟨z, hz⟩ := h1
    have hle : σ b ≤ σ z := σ.monotone (hb z)
    have hge : 1 ≤ σ b := (Set.mem_Icc.mp (hr ▸ Set.mem_range_self b)).1
    omega
  let peel : OrderHom P ℕ → OrderHom Q ℕ := fun σ =>
    ⟨fun q => σ q.1 - 1, fun p q hpq => Nat.sub_le_sub_right (σ.monotone hpq) 1⟩
  have hpeel_inj : Set.InjOn peel total_ext := by
    intro σ1 h1 σ2 h2 heq
    have hr1 : Set.range σ1 = Set.Icc 1 n := (total_ext_def σ1).mp h1
    have hr2 : Set.range σ2 = Set.Icc 1 n := (total_ext_def σ2).mp h2
    ext z
    by_cases hzb : z = b
    · rw [hzb, hσb σ1 h1, hσb σ2 h2]
    · have hval := congrArg (fun τ : OrderHom Q ℕ => τ ⟨z, hzb⟩) heq
      change σ1 z - 1 = σ2 z - 1 at hval
      have hm1 : 1 ≤ σ1 z := (Set.mem_Icc.mp (hr1 ▸ Set.mem_range_self z)).1
      have hm2 : 1 ≤ σ2 z := (Set.mem_Icc.mp (hr2 ▸ Set.mem_range_self z)).1
      omega
  have hpeel_mem : ∀ σ ∈ total_ext, peel σ ∈ total_extQ := by
    intro σ hσ
    have hr : Set.range σ = Set.Icc 1 n := (total_ext_def σ).mp hσ
    have hinj := total_ext_injective total_ext_def hσ
    have h1 : σ b = 1 := hσb σ hσ
    show Set.range (peel σ) = Set.Icc 1 (Nat.card Q)
    rw [hQn]
    ext k
    simp only [Set.mem_range, Set.mem_Icc, peel]
    constructor
    · rintro ⟨q, rfl⟩
      have hm : σ q.1 ∈ Set.Icc 1 n := hr ▸ Set.mem_range_self q.1
      rw [Set.mem_Icc] at hm
      have hne1 : σ q.1 ≠ 1 := fun h => q.2 (hinj (h.trans h1.symm))
      change 1 ≤ σ q.1 - 1 ∧ σ q.1 - 1 ≤ n - 1
      omega
    · rintro ⟨hk1, hkn⟩
      have hm : k + 1 ∈ Set.range σ := hr.symm ▸ Set.mem_Icc.mpr ⟨by omega, by omega⟩
      obtain ⟨z, hz⟩ := hm
      have hzb : z ≠ b := fun h => by rw [h, h1] at hz; omega
      refine ⟨⟨z, hzb⟩, ?_⟩
      change σ z - 1 = k; omega
  have hpeel_surj : peel '' total_ext = total_extQ := by
    ext τ
    simp only [Set.mem_image]
    constructor
    · rintro ⟨σ, hσ, rfl⟩; exact hpeel_mem σ hσ
    · intro hτ
      have hr : Set.range τ = Set.Icc 1 (n - 1) := hQn ▸ hτ
      let σ : OrderHom P ℕ :=
        ⟨fun z => if hz : z = b then 1 else τ ⟨z, hz⟩ + 1, by
          intro u v huv
          dsimp only
          by_cases hu : u = b
          · rw [dif_pos hu]
            by_cases hv : v = b
            · rw [dif_pos hv]
            · rw [dif_neg hv]; omega
          · rw [dif_neg hu]
            by_cases hv : v = b
            · subst hv; exact (hu (le_antisymm huv (hb u))).elim
            · rw [dif_neg hv]
              have hle : (⟨u, hu⟩ : Q) ≤ ⟨v, hv⟩ := huv
              have := τ.monotone hle
              omega⟩
      have hσ_mem : σ ∈ total_ext := by
        rw [total_ext_def]
        ext k
        simp only [Set.mem_range, Set.mem_Icc, σ]
        constructor
        · rintro ⟨z, rfl⟩
          change 1 ≤ (if hz : z = b then 1 else τ ⟨z, hz⟩ + 1) ∧
            (if hz : z = b then 1 else τ ⟨z, hz⟩ + 1) ≤ n
          by_cases hz : z = b
          · rw [dif_pos hz]; omega
          · rw [dif_neg hz]
            have hm : τ ⟨z, hz⟩ ∈ Set.Icc 1 (n - 1) := hr ▸ Set.mem_range_self (⟨z, hz⟩ : Q)
            rw [Set.mem_Icc] at hm; omega
        · rintro ⟨hk1, hkn⟩
          by_cases hk : k = 1
          · refine ⟨b, ?_⟩; change (if hz : b = b then 1 else _) = k; rw [dif_pos rfl, hk]
          · have hm : k - 1 ∈ Set.range τ := hr.symm ▸ Set.mem_Icc.mpr ⟨by omega, by omega⟩
            obtain ⟨⟨z, hz⟩, htz⟩ := hm
            refine ⟨z, ?_⟩
            change (if h : z = b then 1 else τ ⟨z, h⟩ + 1) = k
            rw [dif_neg hz, htz]; omega
      refine ⟨σ, hσ_mem, ?_⟩
      ext q
      change (if h : q.1 = b then 1 else τ ⟨q.1, h⟩ + 1) - 1 = τ q
      rw [dif_neg q.2]
      have hq : (⟨q.1, q.2⟩ : Q) = q := Subtype.eta q q.2
      rw [hq]; omega
  have hpeel_lt : peel '' {σ ∈ total_ext | σ x.1 < σ y.1} = {τ ∈ total_extQ | τ x < τ y} := by
    ext τ
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨σ, ⟨hσ, hlt⟩, rfl⟩
      have hr : Set.range σ = Set.Icc 1 n := (total_ext_def σ).mp hσ
      have hmx : 1 ≤ σ x.1 := (Set.mem_Icc.mp (hr ▸ Set.mem_range_self x.1)).1
      have hmy : 1 ≤ σ y.1 := (Set.mem_Icc.mp (hr ▸ Set.mem_range_self y.1)).1
      refine ⟨hpeel_mem σ hσ, ?_⟩
      change σ x.1 - 1 < σ y.1 - 1; omega
    · rintro ⟨hτ, hlt⟩
      have hmem : τ ∈ peel '' total_ext := hpeel_surj.symm ▸ hτ
      obtain ⟨σ, hσ, rfl⟩ := hmem
      refine ⟨σ, ⟨hσ, ?_⟩, rfl⟩
      change σ x.1 - 1 < σ y.1 - 1 at hlt
      omega
  have hcard1 : total_ext.ncard = total_extQ.ncard := by
    rw [← hpeel_surj, Set.InjOn.ncard_image hpeel_inj]
  have hcard2 : {σ ∈ total_ext | σ x.1 < σ y.1}.ncard = {τ ∈ total_extQ | τ x < τ y}.ncard := by
    rw [← hpeel_lt, Set.InjOn.ncard_image (hpeel_inj.mono fun _ h => h.1)]
  rw [hcard1, hcard2]
  exact hxy

private lemma peel_top {P : Type} [Finite P] [PartialOrder P]
    {total_ext : Set (OrderHom P ℕ)}
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P))
    (t : P) (ht : ∀ x : P, x ≤ t) (hpos : 1 ≤ Nat.card P)
    (hQ : ∀ (total_extQ : Set (OrderHom {x : P // x ≠ t} ℕ)),
      (∀ τ, τ ∈ total_extQ ↔ Set.range τ = Set.Icc 1 (Nat.card {x : P // x ≠ t})) →
      ∃ x y : {x : P // x ≠ t},
        ({τ ∈ total_extQ | τ x < τ y}.ncard / total_extQ.ncard : ℚ) ∈ Set.Icc (1/3) (2/3)) :
    ∃ x y : P, ({σ ∈ total_ext | σ x < σ y}.ncard / total_ext.ncard : ℚ) ∈ Set.Icc (1/3) (2/3) := by
  let Q := {x : P // x ≠ t}
  let n := Nat.card P
  have hQn : Nat.card Q = n - 1 := card_sub_compl_singleton t
  let total_extQ : Set (OrderHom Q ℕ) := {τ | Set.range τ = Set.Icc 1 (Nat.card Q)}
  obtain ⟨x, y, hxy⟩ := hQ total_extQ (fun _ => Iff.rfl)
  refine ⟨x.1, y.1, ?_⟩
  have hσt : ∀ σ ∈ total_ext, σ t = n := by
    intro σ hσ
    have hr : Set.range σ = Set.Icc 1 n := (total_ext_def σ).mp hσ
    have hn : n ∈ Set.range σ := hr.symm ▸ Set.mem_Icc.mpr ⟨hpos, le_rfl⟩
    obtain ⟨z, hz⟩ := hn
    have hge : σ z ≤ σ t := σ.monotone (ht z)
    have hle : σ t ≤ n := (Set.mem_Icc.mp (hr ▸ Set.mem_range_self t)).2
    omega
  let peel : OrderHom P ℕ → OrderHom Q ℕ := fun σ =>
    ⟨fun q => σ q.1, fun p q hpq => σ.monotone hpq⟩
  have hpeel_inj : Set.InjOn peel total_ext := by
    intro σ1 h1 σ2 h2 heq
    ext z
    by_cases hzt : z = t
    · rw [hzt, hσt σ1 h1, hσt σ2 h2]
    · exact congrArg (fun τ : OrderHom Q ℕ => τ ⟨z, hzt⟩) heq
  have hpeel_mem : ∀ σ ∈ total_ext, peel σ ∈ total_extQ := by
    intro σ hσ
    have hr : Set.range σ = Set.Icc 1 n := (total_ext_def σ).mp hσ
    have hinj := total_ext_injective total_ext_def hσ
    have htop : σ t = n := hσt σ hσ
    show Set.range (peel σ) = Set.Icc 1 (Nat.card Q)
    rw [hQn]
    ext k
    simp only [Set.mem_range, Set.mem_Icc, peel]
    constructor
    · rintro ⟨q, rfl⟩
      have hm : σ q.1 ∈ Set.Icc 1 n := hr ▸ Set.mem_range_self q.1
      rw [Set.mem_Icc] at hm
      have hnen : σ q.1 ≠ n := fun h => q.2 (hinj (h.trans htop.symm))
      change 1 ≤ σ q.1 ∧ σ q.1 ≤ n - 1
      omega
    · rintro ⟨hk1, hkn⟩
      have hm : k ∈ Set.range σ := hr.symm ▸ Set.mem_Icc.mpr ⟨hk1, by omega⟩
      obtain ⟨z, hz⟩ := hm
      have hzt : z ≠ t := fun h => by rw [h, htop] at hz; omega
      exact ⟨⟨z, hzt⟩, hz⟩
  have hpeel_surj : peel '' total_ext = total_extQ := by
    ext τ
    simp only [Set.mem_image]
    constructor
    · rintro ⟨σ, hσ, rfl⟩; exact hpeel_mem σ hσ
    · intro hτ
      have hr : Set.range τ = Set.Icc 1 (n - 1) := hQn ▸ hτ
      let σ : OrderHom P ℕ :=
        ⟨fun z => if hz : z = t then n else τ ⟨z, hz⟩, by
          intro u v huv
          dsimp only
          by_cases hv : v = t
          · rw [dif_pos hv]
            by_cases hu : u = t
            · rw [dif_pos hu]
            · rw [dif_neg hu]
              have hm : τ ⟨u, hu⟩ ∈ Set.Icc 1 (n - 1) := hr ▸ Set.mem_range_self (⟨u, hu⟩ : Q)
              rw [Set.mem_Icc] at hm; omega
          · rw [dif_neg hv]
            by_cases hu : u = t
            · subst hu; exact (hv (le_antisymm (ht v) huv)).elim
            · rw [dif_neg hu]
              exact τ.monotone (show (⟨u, hu⟩ : Q) ≤ ⟨v, hv⟩ from huv)⟩
      have hσ_mem : σ ∈ total_ext := by
        rw [total_ext_def]
        ext k
        simp only [Set.mem_range, Set.mem_Icc, σ]
        constructor
        · rintro ⟨z, rfl⟩
          change 1 ≤ (if hz : z = t then n else τ ⟨z, hz⟩) ∧
            (if hz : z = t then n else τ ⟨z, hz⟩) ≤ n
          by_cases hz : z = t
          · rw [dif_pos hz]; omega
          · rw [dif_neg hz]
            have hm : τ ⟨z, hz⟩ ∈ Set.Icc 1 (n - 1) := hr ▸ Set.mem_range_self (⟨z, hz⟩ : Q)
            rw [Set.mem_Icc] at hm; omega
        · rintro ⟨hk1, hkn⟩
          by_cases hk : k = n
          · refine ⟨t, ?_⟩; change (if hz : t = t then n else _) = k; rw [dif_pos rfl, hk]
          · have hm : k ∈ Set.range τ := hr.symm ▸ Set.mem_Icc.mpr ⟨hk1, by omega⟩
            obtain ⟨⟨z, hz⟩, htz⟩ := hm
            refine ⟨z, ?_⟩
            change (if h : z = t then n else τ ⟨z, h⟩) = k
            rw [dif_neg hz, htz]
      refine ⟨σ, hσ_mem, ?_⟩
      ext q
      change (if h : q.1 = t then n else τ ⟨q.1, h⟩) = τ q
      rw [dif_neg q.2]
  have hpeel_lt : peel '' {σ ∈ total_ext | σ x.1 < σ y.1} = {τ ∈ total_extQ | τ x < τ y} := by
    ext τ
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨σ, ⟨hσ, hlt⟩, rfl⟩; exact ⟨hpeel_mem σ hσ, hlt⟩
    · rintro ⟨hτ, hlt⟩
      have hmem : τ ∈ peel '' total_ext := hpeel_surj.symm ▸ hτ
      obtain ⟨σ, hσ, rfl⟩ := hmem
      exact ⟨σ, ⟨hσ, hlt⟩, rfl⟩
  have hcard1 : total_ext.ncard = total_extQ.ncard := by
    rw [← hpeel_surj, Set.InjOn.ncard_image hpeel_inj]
  have hcard2 : {σ ∈ total_ext | σ x.1 < σ y.1}.ncard = {τ ∈ total_extQ | τ x < τ y}.ncard := by
    rw [← hpeel_lt, Set.InjOn.ncard_image (hpeel_inj.mono fun _ h => h.1)]
  rw [hcard1, hcard2]
  exact hxy

/-- Height at most 2: bottom/top-free rigid 3-antichain fat posets (`8 ≤ |P|`, no 2-orbit or
3-orbit order automorphism, no anti-automorphism fixing two distinct elements, no 3-chain). -/
def H1 : Prop :=
  ∀ (P : Type) [Finite P] [PartialOrder P],
    (¬ Std.Total (α := P) (· ≤ ·)) →
    (∃ a b c : P, ¬ a ≤ b ∧ ¬ b ≤ a ∧ ¬ a ≤ c ∧ ¬ c ≤ a ∧ ¬ b ≤ c ∧ ¬ c ≤ b) →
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

/-- Height at least 3: bottom/top-free rigid 3-antichain fat posets (`8 ≤ |P|`, no 2-orbit or
3-orbit order automorphism, no anti-automorphism fixing two distinct elements, containing a 3-chain). -/
def H2 : Prop :=
  ∀ (P : Type) [Finite P] [PartialOrder P],
    (¬ Std.Total (α := P) (· ≤ ·)) →
    (∃ a b c : P, ¬ a ≤ b ∧ ¬ b ≤ a ∧ ¬ a ≤ c ∧ ¬ c ≤ a ∧ ¬ b ≤ c ∧ ¬ c ≤ b) →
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

theorem main : H1 → H2 → OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R1.H3 := by
  intro h1 h2 P _ _ not_total three fat total_ext total_ext_def
  generalize hn : Nat.card P = n
  induction n using Nat.strongRecOn generalizing P with
  | ind n ih =>
    have h8 : 8 ≤ Nat.card P := card_ge_eight_of_fat fat
    by_cases hbot : ∃ b : P, ∀ x : P, b ≤ x
    · obtain ⟨b, hb⟩ := hbot
      refine peel_bottom total_ext_def b hb (by omega) fun total_extQ hdefQ => ?_
      have hQn : Nat.card {x : P // x ≠ b} = n - 1 := by rw [card_sub_compl_singleton b, hn]
      obtain ⟨a, c, d, hac, hca, had, hda, hcd, hdc⟩ := three
      have hab : a ≠ b := fun h => hac (h ▸ hb c)
      have hcb : c ≠ b := fun h => hca (h ▸ hb a)
      have hdb : d ≠ b := fun h => hda (h ▸ hb a)
      have hthreeQ : ∃ a' b' c' : {x : P // x ≠ b},
          ¬ a' ≤ b' ∧ ¬ b' ≤ a' ∧ ¬ a' ≤ c' ∧ ¬ c' ≤ a' ∧ ¬ b' ≤ c' ∧ ¬ c' ≤ b' :=
        ⟨⟨a, hab⟩, ⟨c, hcb⟩, ⟨d, hdb⟩, hac, hca, had, hda, hcd, hdc⟩
      have hnot_totalQ : ¬ Std.Total (α := {x : P // x ≠ b}) (· ≤ ·) := fun htot =>
        (htot.total ⟨a, hab⟩ ⟨c, hcb⟩).elim hac hca
      obtain ⟨x0, hx0⟩ := fat
      have hne0 : ∃ y, ¬ x0 ≤ y ∧ ¬ y ≤ x0 := by
        have hne_set : ({y : P | ¬ x0 ≤ y ∧ ¬ y ≤ x0}).Nonempty :=
          (Set.ncard_pos (Set.toFinite _)).mp (by omega)
        exact hne_set
      obtain ⟨y0, hy0⟩ := hne0
      have hx0b : x0 ≠ b := fun h => hy0.1 (h ▸ hb y0)
      have hfatQ : ∃ x' : {x : P // x ≠ b}, 7 ≤ Set.ncard {y : {x : P // x ≠ b} | ¬ x' ≤ y ∧ ¬ y ≤ x'} := by
        refine ⟨⟨x0, hx0b⟩, ?_⟩
        have himg : Subtype.val '' {y : {x : P // x ≠ b} | ¬ (⟨x0, hx0b⟩ : {x : P // x ≠ b}) ≤ y ∧ ¬ y ≤ ⟨x0, hx0b⟩} =
            {y : P | ¬ x0 ≤ y ∧ ¬ y ≤ x0} := by
          ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨⟨z, _⟩, hz, rfl⟩; exact hz
          · intro hy
            have hyb : y ≠ b := fun h => hy.2 (h ▸ hb x0)
            exact ⟨⟨y, hyb⟩, hy, rfl⟩
        have hcard_eq : ({y : {x : P // x ≠ b} | ¬ (⟨x0, hx0b⟩ : {x : P // x ≠ b}) ≤ y ∧ ¬ y ≤ ⟨x0, hx0b⟩}).ncard =
            ({y : P | ¬ x0 ≤ y ∧ ¬ y ≤ x0}).ncard := by
          rw [← himg, Set.InjOn.ncard_image Subtype.val_injective.injOn]
        omega
      exact ih (n - 1) (by omega) {x : P // x ≠ b} hnot_totalQ hthreeQ hfatQ total_extQ hdefQ hQn
    · push Not at hbot
      by_cases htop : ∃ t : P, ∀ x : P, x ≤ t
      · obtain ⟨t, ht⟩ := htop
        refine peel_top total_ext_def t ht (by omega) fun total_extQ hdefQ => ?_
        have hQn : Nat.card {x : P // x ≠ t} = n - 1 := by rw [card_sub_compl_singleton t, hn]
        obtain ⟨a, c, d, hac, hca, had, hda, hcd, hdc⟩ := three
        have hat : a ≠ t := fun h => hca (h ▸ ht c)
        have hct : c ≠ t := fun h => hac (h ▸ ht a)
        have hdt : d ≠ t := fun h => had (h ▸ ht a)
        have hthreeQ : ∃ a' b' c' : {x : P // x ≠ t},
            ¬ a' ≤ b' ∧ ¬ b' ≤ a' ∧ ¬ a' ≤ c' ∧ ¬ c' ≤ a' ∧ ¬ b' ≤ c' ∧ ¬ c' ≤ b' :=
          ⟨⟨a, hat⟩, ⟨c, hct⟩, ⟨d, hdt⟩, hac, hca, had, hda, hcd, hdc⟩
        have hnot_totalQ : ¬ Std.Total (α := {x : P // x ≠ t}) (· ≤ ·) := fun htot =>
          (htot.total ⟨a, hat⟩ ⟨c, hct⟩).elim hac hca
        obtain ⟨x0, hx0⟩ := fat
        have hne0 : ∃ y, ¬ x0 ≤ y ∧ ¬ y ≤ x0 := by
          have hne_set : ({y : P | ¬ x0 ≤ y ∧ ¬ y ≤ x0}).Nonempty :=
            (Set.ncard_pos (Set.toFinite _)).mp (by omega)
          exact hne_set
        obtain ⟨y0, hy0⟩ := hne0
        have hx0t : x0 ≠ t := fun h => hy0.2 (h ▸ ht y0)
        have hfatQ : ∃ x' : {x : P // x ≠ t}, 7 ≤ Set.ncard {y : {x : P // x ≠ t} | ¬ x' ≤ y ∧ ¬ y ≤ x'} := by
          refine ⟨⟨x0, hx0t⟩, ?_⟩
          have himg : Subtype.val '' {y : {x : P // x ≠ t} | ¬ (⟨x0, hx0t⟩ : {x : P // x ≠ t}) ≤ y ∧ ¬ y ≤ ⟨x0, hx0t⟩} =
              {y : P | ¬ x0 ≤ y ∧ ¬ y ≤ x0} := by
            ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]
            constructor
            · rintro ⟨⟨z, _⟩, hz, rfl⟩; exact hz
            · intro hy
              have hyt : y ≠ t := fun h => hy.1 (h ▸ ht x0)
              exact ⟨⟨y, hyt⟩, hy, rfl⟩
          have hcard_eq : ({y : {x : P // x ≠ t} | ¬ (⟨x0, hx0t⟩ : {x : P // x ≠ t}) ≤ y ∧ ¬ y ≤ ⟨x0, hx0t⟩}).ncard =
              ({y : P | ¬ x0 ≤ y ∧ ¬ y ≤ x0}).ncard := by
            rw [← himg, Set.InjOn.ncard_image Subtype.val_injective.injOn]
          omega
        exact ih (n - 1) (by omega) {x : P // x ≠ t} hnot_totalQ hthreeQ hfatQ total_extQ hdefQ hQn
      · push Not at htop
        by_cases horb : ∃ (φ : P ≃o P) (x : P), φ x ≠ x ∧ (φ (φ x) = x ∨ φ (φ (φ x)) = x)
        · obtain ⟨φ, x, hne, h2 | h3⟩ := horb
          · exact solve_of_two_orbit total_ext_def φ x hne h2
          · exact solve_of_three_orbit total_ext_def φ x hne h3
        · by_cases hanti : ∃ (ψ : P ≃o Pᵒᵈ) (x y : P), x ≠ y ∧
              OrderDual.ofDual (ψ x) = x ∧ OrderDual.ofDual (ψ y) = y
          · obtain ⟨ψ, x, y, hxy, hx, hy⟩ := hanti
            exact solve_of_anti_iso_fix_two total_ext_def ψ x y hxy hx hy
          · by_cases hchain : ∃ a b c : P, a < b ∧ b < c
            · exact h2 P not_total three fat h8 hbot htop horb hanti hchain total_ext total_ext_def
            · push Not at hchain
              have hht2 : ∀ a b c : P, ¬ (a < b ∧ b < c) := fun a b c ⟨hab, hbc⟩ =>
                hchain a b c hab hbc
              exact h1 P not_total three fat h8 hbot htop horb hanti hht2 total_ext total_ext_def

end OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R1_H3_R2
