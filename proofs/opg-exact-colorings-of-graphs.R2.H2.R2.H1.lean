import OMAReductions.R_opg_exact_colorings_of_graphs_R2_H2_R2

-- Step opg-exact-colorings-of-graphs.R2.H2.R2.H1: hypothesis H1 of reduction opg-exact-colorings-of-graphs.R2.H2.R2
-- Credit: @aleph-rho

open scoped Sym2

namespace OMA.P_opg_exact_colorings_R2_H2_R2_H1

/-- The colours seen on a vertex set containing the marked vertex. -/
def colorOf {n c : ℕ} (code : Sym2 (Option (Fin n)) → Fin c) (U : Finset (Option (Fin n))) :
    Finset (Fin c) :=
  insert (code s(none, none))
    (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => code s(p.1, p.2))

theorem mem_colorOf {n c : ℕ} (code : Sym2 (Option (Fin n)) → Fin c)
    (U : Finset (Option (Fin n))) (x : Fin c) :
    x ∈ colorOf code U ↔
      x = code s(none, none) ∨ ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ code s(a, b) = x := by
  unfold colorOf
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Prod.exists]
  constructor
  · rintro (h | ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨a, ha, b, hb, hab, h⟩
  · rintro (h | ⟨a, ha, b, hb, hab, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, h⟩

/-! ### The case `m = 3`: a star with distinct spoke colours -/

/-- Colour (as a natural number) of a pair of vertices of the star construction. -/
def starRaw {n : ℕ} : Option (Fin n) → Option (Fin n) → ℕ
  | none, none => 0
  | none, some j => j.val + 1
  | some i, none => i.val + 1
  | some i, some j => if min i.val j.val ≠ 0 then 1 else if max i.val j.val ≠ 1 then 2 else 3

theorem starRaw_comm {n : ℕ} (x y : Option (Fin n)) : starRaw x y = starRaw y x := by
  cases x <;> cases y <;> simp [starRaw, min_comm, max_comm]

/-- The star colouring with `n` ordinary vertices and `n + 1` colours. -/
def starCode (n : ℕ) (z : Sym2 (Option (Fin n))) : Fin (n + 1) :=
  ⟨min (Sym2.lift ⟨starRaw, starRaw_comm⟩ z) n, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem starCode_val (n : ℕ) (hn : 3 ≤ n) (x y : Option (Fin n)) :
    (starCode n s(x, y)).val = starRaw x y := by
  simp only [starCode, Sym2.lift_mk]
  apply min_eq_left
  cases x with
  | none =>
    cases y with
    | none => simp [starRaw]
    | some j => have := j.isLt; simp only [starRaw]; omega
  | some i =>
    cases y with
    | none => have := i.isLt; simp only [starRaw]; omega
    | some j => simp only [starRaw]; split_ifs <;> omega

theorem star_case (n : ℕ) (hn : 10 ≤ n) :
    colorOf (starCode n) Finset.univ = Finset.univ ∧
      ∀ U, none ∈ U → (colorOf (starCode n) U).card ≠ 3 := by
  have hv := starCode_val n (by omega)
  constructor
  · apply Finset.eq_univ_of_forall
    intro x
    rw [mem_colorOf]
    by_cases hx : x.val = 0
    · left
      apply Fin.ext
      rw [hv]
      simp [starRaw, hx]
    · right
      have := x.isLt
      refine ⟨none, Finset.mem_univ _, some ⟨x.val - 1, by omega⟩, Finset.mem_univ _,
        by simp, ?_⟩
      apply Fin.ext
      rw [hv]
      simp only [starRaw]
      omega
  · intro U hU
    by_cases h : ∃ i j : Fin n, i ≠ j ∧ some i ∈ U ∧ some j ∈ U
    · obtain ⟨i, j, hij, hi, hj⟩ := h
      have hij' : i.val ≠ j.val := fun e => hij (Fin.ext e)
      have h0 : (starCode n s(none, none)).val = 0 := by rw [hv]; rfl
      have h1 : (starCode n s(none, some i)).val = i.val + 1 := by rw [hv]; rfl
      have h2 : (starCode n s(none, some j)).val = j.val + 1 := by rw [hv]; rfl
      have h3 : 1 ≤ (starCode n s(some i, some j)).val ∧
          (starCode n s(some i, some j)).val ≠ i.val + 1 ∧
          (starCode n s(some i, some j)).val ≠ j.val + 1 := by
        rw [hv]
        simp only [starRaw]
        split_ifs <;> omega
      have hsub : ({starCode n s(none, none), starCode n s(none, some i),
          starCode n s(none, some j), starCode n s(some i, some j)} : Finset (Fin (n + 1))) ⊆
          colorOf (starCode n) U := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [mem_colorOf]
        rcases hx with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr ⟨none, hU, some i, hi, by simp, rfl⟩
        · exact Or.inr ⟨none, hU, some j, hj, by simp, rfl⟩
        · exact Or.inr ⟨some i, hi, some j, hj, by simpa using hij, rfl⟩
      have hcard : ({starCode n s(none, none), starCode n s(none, some i),
          starCode n s(none, some j), starCode n s(some i, some j)} :
            Finset (Fin (n + 1))).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
        · intro e
          have := congrArg Fin.val e
          omega
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨fun e => ?_, fun e => ?_⟩ <;> have := congrArg Fin.val e <;> omega
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> have := congrArg Fin.val e <;> omega
      have := Finset.card_le_card hsub
      omega
    · push Not at h
      have hsub : colorOf (starCode n) U ⊆ U.image (fun x => starCode n s(none, x)) := by
        intro x hx
        rw [mem_colorOf] at hx
        rw [Finset.mem_image]
        rcases hx with rfl | ⟨a, ha, b, hb, hab, rfl⟩
        · exact ⟨none, hU, rfl⟩
        · cases a with
          | none =>
            cases b with
            | none => exact absurd rfl hab
            | some j => exact ⟨some j, hb, rfl⟩
          | some i =>
            cases b with
            | none => exact ⟨some i, ha, congrArg _ Sym2.eq_swap⟩
            | some j =>
              exact absurd hb (h i j (fun e => hab (by rw [e])) ha)
      have hU2 : U.card ≤ 2 := by
        by_cases hs : ∃ i, some i ∈ U
        · obtain ⟨i₀, hi₀⟩ := hs
          have hsub' : U ⊆ {none, some i₀} := by
            intro x hx
            cases x with
            | none => simp
            | some j =>
              by_cases e : j = i₀
              · simp [e]
              · exact absurd hi₀ (h j i₀ e hx)
          exact (Finset.card_le_card hsub').trans (Finset.card_le_two)
        · push Not at hs
          have hsub' : U ⊆ {none} := by
            intro x hx
            cases x with
            | none => simp
            | some j => exact absurd hx (hs j)
          exact (Finset.card_le_card hsub').trans (by simp)
      have := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hU2)
      omega

/-! ### The clique case: every pair of ordinary vertices gets its own colour -/

/-- An enumeration of the off-diagonal unordered pairs of `Fin k`. -/
noncomputable def eK (k : ℕ) : {w : Sym2 (Fin k) // ¬ w.IsDiag} ≃ Fin (k.choose 2) :=
  Fintype.equivFinOfCardEq (by rw [Sym2.card_subtype_not_diag, Fintype.card_fin])

open Classical in
/-- Pairs of ordinary vertices get distinct nonzero colours; pairs touching the mark get `0`. -/
noncomputable def cliqueCode (k : ℕ) (z : Sym2 (Option (Fin k))) : Fin (k.choose 2 + 1) :=
  if h : ∃ w : {w : Sym2 (Fin k) // ¬ w.IsDiag}, w.1.map some = z then (eK k h.choose).succ
  else 0

theorem cliqueCode_map (k : ℕ) (w : Sym2 (Fin k)) (hw : ¬ w.IsDiag) :
    cliqueCode k (w.map some) = (eK k ⟨w, hw⟩).succ := by
  have h : ∃ w' : {w : Sym2 (Fin k) // ¬ w.IsDiag}, w'.1.map some = w.map some :=
    ⟨⟨w, hw⟩, rfl⟩
  rw [cliqueCode, dif_pos h]
  rw [show h.choose = ⟨w, hw⟩ from
    Subtype.ext (Sym2.map.injective (Option.some_injective _) h.choose_spec)]

theorem cliqueCode_none (k : ℕ) (z : Sym2 (Option (Fin k))) (hz : none ∈ z) :
    cliqueCode k z = 0 := by
  rw [cliqueCode, dif_neg]
  rintro ⟨w, rfl⟩
  obtain ⟨a, -, ha⟩ := Sym2.mem_map.1 hz
  exact Option.some_ne_none a ha

theorem clique_card (k : ℕ) (U : Finset (Option (Fin k))) :
    (colorOf (cliqueCode k) U).card =
      (Finset.univ.filter fun i : Fin k => some i ∈ U).card.choose 2 + 1 := by
  set A := Finset.univ.filter fun i : Fin k => some i ∈ U with hA
  set B := A.offDiag.image Sym2.mk.uncurry with hB
  have hmemB : ∀ w, w ∈ B ↔ ∃ i j, some i ∈ U ∧ some j ∈ U ∧ i ≠ j ∧ s(i, j) = w := by
    intro w
    simp [hB, hA, Finset.mem_offDiag, and_assoc]
  have hBnd : ∀ w ∈ B, ¬ w.IsDiag := by
    intro w hw
    obtain ⟨i, j, -, -, hij, rfl⟩ := (hmemB w).1 hw
    exact Sym2.mk_isDiag_iff.not.2 hij
  let g : Sym2 (Fin k) → Fin (k.choose 2 + 1) := fun w => cliqueCode k (w.map some)
  have heq : colorOf (cliqueCode k) U = insert 0 (B.image g) := by
    ext x
    rw [mem_colorOf, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro (rfl | ⟨a, ha, b, hb, hab, rfl⟩)
      · left
        exact cliqueCode_none k _ (Sym2.mem_mk_left _ _)
      · cases a with
        | none =>
          left
          exact cliqueCode_none k _ (Sym2.mem_mk_left _ _)
        | some i =>
          cases b with
          | none =>
            left
            exact cliqueCode_none k _ (Sym2.mem_mk_right _ _)
          | some j =>
            right
            exact ⟨s(i, j), (hmemB _).2 ⟨i, j, ha, hb, fun e => hab (by rw [e]), rfl⟩, rfl⟩
    · rintro (rfl | ⟨w, hw, rfl⟩)
      · left
        exact (cliqueCode_none k _ (Sym2.mem_mk_left _ _)).symm
      · right
        obtain ⟨i, j, hi, hj, hij, rfl⟩ := (hmemB w).1 hw
        exact ⟨some i, hi, some j, hj, by simpa using hij, rfl⟩
  have h0 : (0 : Fin (k.choose 2 + 1)) ∉ B.image g := by
    rw [Finset.mem_image]
    rintro ⟨w, hw, h⟩
    simp only [g, cliqueCode_map k w (hBnd w hw)] at h
    exact Fin.succ_ne_zero _ h
  have hinj : Set.InjOn g B := by
    intro w₁ h₁ w₂ h₂ h
    simp only [g, cliqueCode_map k _ (hBnd _ h₁), cliqueCode_map k _ (hBnd _ h₂)] at h
    exact congrArg Subtype.val ((eK k).injective (Fin.succ_injective _ h))
  rw [heq, Finset.card_insert_of_notMem h0, Finset.card_image_of_injOn hinj, hB,
    Sym2.card_image_offDiag]

theorem clique_case (k m : ℕ) (hm : ∀ s ≤ k, s * (s - 1) / 2 + 1 ≠ m) :
    colorOf (cliqueCode k) Finset.univ = Finset.univ ∧
      ∀ U, none ∈ U → (colorOf (cliqueCode k) U).card ≠ m := by
  constructor
  · apply Finset.eq_univ_of_card
    rw [clique_card k _]
    simp
  · intro U hU
    rw [clique_card k U, Nat.choose_two_right]
    exact hm _ ((Finset.card_le_univ _).trans (by simp))

end OMA.P_opg_exact_colorings_R2_H2_R2_H1

open OMA.P_opg_exact_colorings_R2_H2_R2_H1 in
theorem OMA.solution : OMA.R_opg_exact_colorings_of_graphs_R2_H2_R2.H1 := by
  unfold OMA.R_opg_exact_colorings_of_graphs_R2_H2_R2.H1
  intro c m hc hm h2m hcase
  rcases hcase with rfl | ⟨k, hk, hck, hmk⟩
  · obtain ⟨n, rfl⟩ : ∃ n, c = n + 1 := ⟨c - 1, by omega⟩
    obtain ⟨h1, h2⟩ := star_case n (by omega)
    exact ⟨n, by omega, starCode n, h1, h2⟩
  · have hc' : c = k.choose 2 + 1 := by rw [hck, Nat.choose_two_right]
    subst hc'
    obtain ⟨h1, h2⟩ := clique_case k m hmk
    refine ⟨k, ?_, cliqueCode k, h1, h2⟩
    have h2k : k * 2 ≤ k * (k - 1) := Nat.mul_le_mul_left k (by omega)
    have : k ≤ k * (k - 1) / 2 := (Nat.le_div_iff_mul_le (by norm_num)).2 h2k
    rw [Nat.choose_two_right]
    omega
