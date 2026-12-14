import OMAStatements.S_mo_481106
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_481106

section Val
variable {K : Type} [Field K] (V : NonArchVal K)

theorem v_one_481106 : V.val 1 = 0 := by
  have := V.val_mul 1 1 one_ne_zero one_ne_zero
  simp at this; linarith

theorem v_negone_481106 : V.val (-1) = 0 := by
  have h : (-1 : K) ≠ 0 := by simp
  have := V.val_mul (-1) (-1) h h
  simp [v_one_481106] at this; linarith

theorem v_neg_481106 (x : K) (hx : x ≠ 0) : V.val (-x) = V.val x := by
  have h : (-1 : K) ≠ 0 := by simp
  have := V.val_mul (-1) x h hx
  rw [v_negone_481106] at this; simpa using this

theorem v_pow_481106 (x : K) (hx : x ≠ 0) : ∀ n : ℕ, V.val (x ^ n) = n * V.val x
  | 0 => by simp [v_one_481106]
  | n + 1 => by
    rw [pow_succ, V.val_mul _ _ (pow_ne_zero _ hx) hx, v_pow_481106 x hx n]; push_cast; ring

/-- y is zero or has valuation strictly above M -/
def Big (M : ℤ) (y : K) : Prop := y ≠ 0 → M < V.val y

/-- y is zero or has valuation at least M -/
def Ge (M : ℤ) (y : K) : Prop := y ≠ 0 → M ≤ V.val y

theorem big_zero_481106 (M : ℤ) : Big V M (0 : K) := fun h => absurd rfl h

theorem big_add_481106 (M : ℤ) (x y : K) (hx : Big V M x) (hy : Big V M y) :
    Big V M (x + y) := by
  intro hxy
  by_cases h1 : x = 0
  · subst h1; simp at hxy ⊢; exact hy hxy
  by_cases h2 : y = 0
  · subst h2; simp at hxy ⊢; exact hx hxy
  have := V.val_add x y h1 h2 hxy
  have := hx h1; have := hy h2
  omega

theorem big_neg_481106 (M : ℤ) (x : K) (hx : Big V M x) : Big V M (-x) := by
  intro h
  have h' : x ≠ 0 := by simpa using h
  rw [v_neg_481106 V x h']; exact hx h'

theorem big_sum_481106 {ι : Type} (s : Finset ι) (f : ι → K) (M : ℤ)
    (h : ∀ i ∈ s, Big V M (f i)) : Big V M (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using big_zero_481106 V M
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact big_add_481106 V M _ _ (h a (Finset.mem_cons_self a s))
      (ih (fun i hi => h i (Finset.mem_cons_of_mem hi)))

theorem strict_481106 (M : ℤ) (x y : K) (hx : x ≠ 0) (hxv : V.val x = M) (hy : Big V M y) :
    x + y ≠ 0 ∧ V.val (x + y) = M := by
  by_cases h0 : y = 0
  · subst h0; simp [hx, hxv]
  have hyv := hy h0
  have hne : x + y ≠ 0 := by
    intro h
    have : y = -x := by linear_combination h
    rw [this, v_neg_481106 V x hx] at hyv; omega
  refine ⟨hne, ?_⟩
  have h1 := V.val_add x y hx h0 hne
  by_contra hc
  have hgt : M < V.val (x + y) := by omega
  have hb : Big V M ((x + y) + -y) :=
    big_add_481106 V M _ _ (fun _ => hgt) (big_neg_481106 V M y hy)
  have : (x + y) + -y = x := by ring
  rw [this] at hb
  have := hb hx; omega

theorem ge_zero_481106 (M : ℤ) : Ge V M (0 : K) := fun h => absurd rfl h

theorem ge_add_481106 (M : ℤ) (x y : K) (hx : Ge V M x) (hy : Ge V M y) :
    Ge V M (x + y) := by
  intro hxy
  by_cases h1 : x = 0
  · subst h1; simp at hxy ⊢; exact hy hxy
  by_cases h2 : y = 0
  · subst h2; simp at hxy ⊢; exact hx hxy
  have := V.val_add x y h1 h2 hxy
  have := hx h1; have := hy h2
  omega

theorem ge_neg_481106 (M : ℤ) (x : K) (hx : Ge V M x) : Ge V M (-x) := by
  intro h
  have h' : x ≠ 0 := by simpa using h
  rw [v_neg_481106 V x h']; exact hx h'

theorem ge_sub_481106 (M : ℤ) (x y : K) (hx : Ge V M x) (hy : Ge V M y) :
    Ge V M (x - y) := by
  rw [sub_eq_add_neg]; exact ge_add_481106 V M _ _ hx (ge_neg_481106 V M _ hy)

theorem ge_mul_481106 (M : ℤ) (a x : K) (ha : a ≠ 0) (hx : Ge V M x) :
    Ge V (V.val a + M) (a * x) := by
  intro h
  have hx0 : x ≠ 0 := by rintro rfl; simp at h
  rw [V.val_mul a x ha hx0]; have := hx hx0; omega

theorem ge_mono_481106 (M N : ℤ) (x : K) (h : N ≤ M) (hx : Ge V M x) : Ge V N x :=
  fun h0 => le_trans h (hx h0)

theorem big_of_ge_481106 (M N : ℤ) (x : K) (h : N < M) (hx : Ge V M x) : Big V N x :=
  fun h0 => lt_of_lt_of_le h (hx h0)

end Val

theorem part1_481106 : ∀ {K : Type} [Field K] (V : NonArchVal K) (a : ℕ → K) (d : ℕ) (r : K),
      a 0 = 1 → polyEval a d r = 0 →
      r ≠ 0 ∧
      ∃ j₁ j₂ : Fin (d + 1), j₁ ≠ j₂ ∧ a j₁.1 ≠ 0 ∧ a j₂.1 ≠ 0 ∧
        V.val (a j₁.1) + (j₁.1 : ℤ) * V.val r = V.val (a j₂.1) + (j₂.1 : ℤ) * V.val r ∧
        (∀ j : Fin (d + 1), a j.1 ≠ 0 →
          V.val (a j₁.1) + (j₁.1 : ℤ) * V.val r ≤ V.val (a j.1) + (j.1 : ℤ) * V.val r) := by
  classical
  intro K _ V a d r h0 hev
  have hr : r ≠ 0 := by
    rintro rfl
    rw [polyEval, Fin.sum_univ_succ] at hev
    simp [h0] at hev
  refine ⟨hr, ?_⟩
  set T := Finset.univ.filter (fun j : Fin (d + 1) => a j.1 ≠ 0) with hT
  have hTne : T.Nonempty := ⟨0, by simp [hT, h0]⟩
  obtain ⟨j₁, hj₁T, hmin⟩ := Finset.exists_min_image T
    (fun j : Fin (d + 1) => V.val (a j.1) + (j.1 : ℤ) * V.val r) hTne
  have ha1 : a j₁.1 ≠ 0 := by simpa [hT] using hj₁T
  by_contra hcon
  push Not at hcon
  have hcon' : ∀ j₂ : Fin (d + 1), j₂ ≠ j₁ → a j₂.1 ≠ 0 →
      V.val (a j₁.1) + (j₁.1 : ℤ) * V.val r < V.val (a j₂.1) + (j₂.1 : ℤ) * V.val r := by
    intro j₂ hne ha2
    have hle := hmin j₂ (by simp [hT, ha2])
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso
      obtain ⟨j, hj, hlt⟩ := hcon j₁ j₂ (Ne.symm hne) ha1 ha2 h
      have := hmin j (by simp [hT, hj])
      omega
  set M := V.val (a j₁.1) + (j₁.1 : ℤ) * V.val r
  have hx : a j₁.1 * r ^ j₁.1 ≠ 0 := mul_ne_zero ha1 (pow_ne_zero _ hr)
  have hxv : V.val (a j₁.1 * r ^ j₁.1) = M := by
    rw [V.val_mul _ _ ha1 (pow_ne_zero _ hr), v_pow_481106 V r hr]
  have hrest : Big V M (∑ j ∈ Finset.univ.erase j₁, a j.1 * r ^ j.1) := by
    apply big_sum_481106
    intro j hj
    have hne : j ≠ j₁ := Finset.ne_of_mem_erase hj
    intro h
    have ha2 : a j.1 ≠ 0 := left_ne_zero_of_mul h
    rw [V.val_mul _ _ ha2 (pow_ne_zero _ hr), v_pow_481106 V r hr]
    exact hcon' j hne ha2
  have := (strict_481106 V M _ _ hx hxv hrest).1
  apply this
  rw [Finset.add_sum_erase _ (fun j : Fin (d + 1) => a j.1 * r ^ j.1) (Finset.mem_univ j₁)]
  exact hev

theorem part3a_481106 : ∀ {K : Type} [Field K] (V : NonArchVal K) (u : ℕ → K) (m : ℤ),
      u 0 = 1 →
      (∀ j : ℕ, 1 ≤ j → u j ≠ 0 → (j : ℤ) * m < V.val (u j)) →
      ∀ (N : ℕ) (x : K), (x = 0 ∨ -m ≤ V.val x) →
        polyEval u N x ≠ 0 ∧ V.val (polyEval u N x) = 0 := by
  intro K _ V u m h0 hu N x hx
  rw [polyEval, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, h0, mul_one, Fin.val_succ]
  apply strict_481106 V 0 1 _ one_ne_zero (v_one_481106 V)
  apply big_sum_481106
  intro j _
  intro h
  have hu0 : u (j.1 + 1) ≠ 0 := left_ne_zero_of_mul h
  have hx0 : x ≠ 0 := by
    intro hx0; subst hx0; simp at h
  rw [V.val_mul _ _ hu0 (pow_ne_zero _ hx0), v_pow_481106 V x hx0]
  have h1 := hu (j.1 + 1) (by omega) hu0
  rcases hx with hx | hx
  · exact absurd hx hx0
  · have : ((j.1 + 1 : ℕ) : ℤ) * (-m) ≤ ((j.1 + 1 : ℕ) : ℤ) * V.val x :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    push_cast at h1 this ⊢
    nlinarith

open Polynomial in
theorem coeffP_481106 {K : Type} [Field K] : ∀ (d : ℕ) (α : Fin d → K) (j : ℕ),
    polyCoeff α j = (∏ t, (1 - C (α t) * X)).coeff j
  | 0, α, j => by simp [polyCoeff, coeff_one]
  | d + 1, α, j => by
    rw [Fin.prod_univ_castSucc]
    cases j with
    | zero =>
      simp only [polyCoeff, if_true]
      rw [coeff_zero_eq_eval_zero]
      simp [eval_prod]
    | succ j =>
      simp only [polyCoeff, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      rw [coeffP_481106 d (Fin.init α) (j + 1), coeffP_481106 d (Fin.init α) j]
      simp only [mul_sub, mul_one, coeff_sub]
      rw [show ∀ q : K[X], q * (C (α (Fin.last d)) * X) = C (α (Fin.last d)) * (q * X) by
        intro q; ring]
      rw [coeff_C_mul, coeff_mul_X]
      rfl

theorem pc_zero_481106 {K : Type} [Field K] : ∀ {d : ℕ} (α : Fin d → K), polyCoeff α 0 = 1
  | 0, _ => by simp [polyCoeff]
  | _ + 1, _ => by simp [polyCoeff]

theorem pc_big_481106 {K : Type} [Field K] : ∀ (d : ℕ) (α : Fin d → K) (j : ℕ), d < j →
    polyCoeff α j = 0
  | 0, _, j, h => by simp [polyCoeff]; omega
  | d + 1, α, j, h => by
    rw [polyCoeff, if_neg (by omega), pc_big_481106 d _ j (by omega),
      pc_big_481106 d _ (j - 1) (by omega)]
    ring

open Polynomial in
theorem eval_481106 {K : Type} [Field K] (d : ℕ) (α : Fin d → K) (x : K) :
    polyEval (polyCoeff α) d x = ∏ t : Fin d, (1 - α t * x) := by
  have hdeg : (∏ t, (1 - C (α t) * X)).natDegree < d + 1 := by
    have h1 : (∏ t, (1 - C (α t) * X)).natDegree ≤ ∑ t : Fin d, (1 - C (α t) * X).natDegree :=
      natDegree_prod_le _ _
    have h2 : ∀ t : Fin d, (1 - C (α t) * X).natDegree ≤ 1 := by
      intro t
      refine (natDegree_sub_le _ _).trans ?_
      simp only [natDegree_one, zero_le, max_le_iff, true_and]
      exact (natDegree_C_mul_le _ _).trans natDegree_X_le
    have h3 : ∑ t : Fin d, (1 - C (α t) * X).natDegree ≤ ∑ _t : Fin d, 1 :=
      Finset.sum_le_sum (fun t _ => h2 t)
    simp at h3
    omega
  rw [polyEval]
  simp only [coeffP_481106]
  have hs := Fin.sum_univ_eq_sum_range (fun j => (∏ t, (1 - C (α t) * X)).coeff j * x ^ j) (d + 1)
  rw [hs, ← eval_eq_sum_range' hdeg]
  simp [eval_prod]

/-- prefix sum of the first j weights -/
def ssum {d : ℕ} (w : Fin d → ℤ) (j : ℕ) : ℤ := ∑ t, if t.1 < j then w t else 0

theorem ssum_zero_481106 {d : ℕ} (w : Fin d → ℤ) : ssum w 0 = 0 := by
  simp [ssum]

theorem ssum_succ_481106 {d : ℕ} (w : Fin d → ℤ) (j : ℕ) :
    ssum w (j + 1) = ssum w j + (if h : j < d then w ⟨j, h⟩ else 0) := by
  by_cases h : j < d
  · rw [dif_pos h, ← sub_eq_iff_eq_add', ssum, ssum, ← Finset.sum_sub_distrib]
    have : ∀ t : Fin d, ((if t.1 < j + 1 then w t else 0) - (if t.1 < j then w t else 0)) =
        (if t = ⟨j, h⟩ then w t else 0) := by
      intro t
      have e : t = ⟨j, h⟩ ↔ t.1 = j := Fin.ext_iff
      by_cases h1 : t.1 = j
      · rw [if_pos (by omega), if_neg (by omega), if_pos (e.mpr h1)]; ring
      · rw [if_neg (fun h2 => h1 (e.mp h2))]
        by_cases h2 : t.1 < j
        · rw [if_pos (by omega), if_pos h2]; ring
        · rw [if_neg (by omega), if_neg h2]; ring
    rw [Finset.sum_congr rfl (fun t _ => this t), Finset.sum_ite_eq']
    simp
  · rw [dif_neg h, add_zero, ssum, ssum]
    apply Finset.sum_congr rfl
    intro t _
    have := t.2
    by_cases h1 : t.1 < j
    · rw [if_pos (by omega), if_pos h1]
    · rw [if_neg (by omega), if_neg h1]

theorem ssum_cs_481106 {K : Type} [Field K] (V : NonArchVal K) {d : ℕ} (α : Fin (d + 1) → K)
    (j : ℕ) : ssum (fun t => V.val (α t)) j =
      ssum (fun t => V.val (Fin.init α t)) j + (if d < j then V.val (α (Fin.last d)) else 0) := by
  rw [ssum, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  rfl

theorem pc_succ_481106 {K : Type} [Field K] {d : ℕ} (α : Fin (d + 1) → K) (j : ℕ) :
    polyCoeff α (j + 1) = polyCoeff (Fin.init α) (j + 1) - α (Fin.last d) * polyCoeff (Fin.init α) j := by
  rw [polyCoeff, if_neg (by omega)]
  simp

theorem lb_481106 {K : Type} [Field K] (V : NonArchVal K) : ∀ (d : ℕ) (α : Fin d → K),
    (∀ t, α t ≠ 0) → (∀ t₁ t₂ : Fin d, t₁ ≤ t₂ → V.val (α t₁) ≤ V.val (α t₂)) →
    ∀ j, j ≤ d → Ge V (ssum (fun t => V.val (α t)) j) (polyCoeff α j)
  | 0, α, _, _, j, hj => by
    have : j = 0 := by omega
    subst this
    rw [pc_zero_481106, ssum_zero_481106]
    intro _; rw [v_one_481106]
  | d + 1, α, hne, hs, j, hj => by
    have hne' : ∀ t, Fin.init α t ≠ 0 := fun t => hne _
    have hs' : ∀ t₁ t₂ : Fin d, t₁ ≤ t₂ → V.val (Fin.init α t₁) ≤ V.val (Fin.init α t₂) :=
      fun t₁ t₂ h => hs _ _ (Fin.castSucc_le_castSucc_iff.mpr h)
    have IH := lb_481106 V d (Fin.init α) hne' hs'
    cases j with
    | zero =>
      rw [pc_zero_481106, ssum_zero_481106]
      intro _; rw [v_one_481106]
    | succ j =>
      rw [pc_succ_481106, ssum_cs_481106]
      by_cases hjd : j < d
      · rw [if_neg (by omega), add_zero, ssum_succ_481106, dif_pos hjd]
        apply ge_sub_481106
        · have := IH (j + 1) (by omega)
          rw [ssum_succ_481106, dif_pos hjd] at this
          exact this
        · apply ge_mono_481106 V _ _ _ _ (ge_mul_481106 V _ _ _ (hne _) (IH j (by omega)))
          have : V.val (Fin.init α ⟨j, hjd⟩) ≤ V.val (α (Fin.last d)) :=
            hs _ _ (Fin.le_last _)
          omega
      · have hj' : j = d := by omega
        subst hj'
        rw [if_pos (by omega), pc_big_481106 j _ (j + 1) (by omega), ssum_succ_481106,
          dif_neg (by omega), add_zero]
        apply ge_sub_481106 V _ _ _ (ge_zero_481106 V _)
        have := ge_mul_481106 V _ _ _ (hne (Fin.last j)) (IH j le_rfl)
        apply ge_mono_481106 V _ _ _ _ this
        omega

theorem ex_481106 {K : Type} [Field K] (V : NonArchVal K) : ∀ (d : ℕ) (α : Fin d → K),
    (∀ t, α t ≠ 0) → (∀ t₁ t₂ : Fin d, t₁ ≤ t₂ → V.val (α t₁) ≤ V.val (α t₂)) →
    ∀ j, j ≤ d →
      (j = 0 ∨ j = d ∨
          ∃ (h1 : j - 1 < d) (h2 : j < d), V.val (α ⟨j - 1, h1⟩) < V.val (α ⟨j, h2⟩)) →
      polyCoeff α j ≠ 0 ∧ V.val (polyCoeff α j) = ssum (fun t => V.val (α t)) j
  | 0, α, _, _, j, hj, _ => by
    have : j = 0 := by omega
    subst this
    rw [pc_zero_481106, ssum_zero_481106, v_one_481106]; exact ⟨one_ne_zero, rfl⟩
  | d + 1, α, hne, hs, j, hj, hbr => by
    have hne' : ∀ t, Fin.init α t ≠ 0 := fun t => hne _
    have hs' : ∀ t₁ t₂ : Fin d, t₁ ≤ t₂ → V.val (Fin.init α t₁) ≤ V.val (Fin.init α t₂) :=
      fun t₁ t₂ h => hs _ _ (Fin.castSucc_le_castSucc_iff.mpr h)
    have IH := ex_481106 V d (Fin.init α) hne' hs'
    have LB := lb_481106 V d (Fin.init α) hne' hs'
    cases j with
    | zero =>
      rw [pc_zero_481106, ssum_zero_481106, v_one_481106]; exact ⟨one_ne_zero, rfl⟩
    | succ j =>
      rw [pc_succ_481106, ssum_cs_481106]
      by_cases hjd : j < d
      · rw [if_neg (by omega), add_zero]
        obtain ⟨h1, h2, hlt⟩ : ∃ (h1 : j < d + 1) (h2 : j + 1 < d + 1),
            V.val (α ⟨j, h1⟩) < V.val (α ⟨j + 1, h2⟩) := by
          rcases hbr with h | h | ⟨h1, h2, h3⟩
          · omega
          · omega
          · exact ⟨by omega, h2, by simpa using h3⟩
        have hlast : V.val (α ⟨j + 1, h2⟩) ≤ V.val (α (Fin.last d)) := hs _ _ (Fin.le_last _)
        have hbr' : (j + 1 = 0 ∨ j + 1 = d ∨ ∃ (h1 : j + 1 - 1 < d) (h2 : j + 1 < d),
            V.val (Fin.init α ⟨j + 1 - 1, h1⟩) < V.val (Fin.init α ⟨j + 1, h2⟩)) := by
          by_cases hjd2 : j + 1 = d
          · exact Or.inr (Or.inl hjd2)
          · refine Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)
            have hs1 := hs (Fin.castSucc ⟨j + 1, by omega⟩) ⟨j + 1, h2⟩ le_rfl
            have hs2 := hs ⟨j + 1, h2⟩ (Fin.castSucc ⟨j + 1, by omega⟩) le_rfl
            show V.val (α (Fin.castSucc ⟨j + 1 - 1, _⟩)) < V.val (α (Fin.castSucc ⟨j + 1, _⟩))
            have e1 : V.val (α (Fin.castSucc ⟨j + 1 - 1, by omega⟩)) = V.val (α ⟨j, h1⟩) := by
              congr 2
            omega
        obtain ⟨hc1, hv1⟩ := IH (j + 1) (by omega) hbr'
        rw [ssum_succ_481106, dif_pos hjd] at hv1
        have hbig : Big V (V.val (polyCoeff (Fin.init α) (j + 1)))
            (-(α (Fin.last d) * polyCoeff (Fin.init α) j)) := by
          apply big_neg_481106
          apply big_of_ge_481106 V _ _ _ _ (ge_mul_481106 V _ _ _ (hne _) (LB j (by omega)))
          have : V.val (Fin.init α ⟨j, hjd⟩) = V.val (α ⟨j, h1⟩) := rfl
          omega
        have := strict_481106 V _ _ _ hc1 rfl hbig
        rw [← sub_eq_add_neg] at this
        refine ⟨this.1, ?_⟩
        rw [this.2, hv1, ssum_succ_481106, dif_pos hjd]
      · have hj' : j = d := by omega
        subst hj'
        rw [if_pos (by omega), pc_big_481106 j _ (j + 1) (by omega), ssum_succ_481106,
          dif_neg (by omega), add_zero, zero_sub]
        obtain ⟨hc, hv⟩ := IH j le_rfl (Or.inr (Or.inl rfl))
        have hm : α (Fin.last j) * polyCoeff (Fin.init α) j ≠ 0 := mul_ne_zero (hne _) hc
        refine ⟨neg_ne_zero.mpr hm, ?_⟩
        rw [v_neg_481106 V _ hm, V.val_mul _ _ (hne _) hc, hv]; ring

theorem down_481106 {d : ℕ} (P : Fin d → Prop) [DecidablePred P]
    (hP : ∀ t₁ t₂ : Fin d, t₁ ≤ t₂ → P t₂ → P t₁) (t : Fin d) :
    P t ↔ t.1 < (Finset.univ.filter P).card := by
  constructor
  · intro ht
    have hsub : Finset.Iic t ⊆ Finset.univ.filter P := by
      intro x hx
      simp only [Finset.mem_Iic] at hx
      simp [hP x t hx ht]
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega
  · intro hlt
    by_contra ht
    have hsub : Finset.univ.filter P ⊆ Finset.Iio t := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_Iio]
      by_contra hc
      exact ht (hP t x (not_lt.mp hc) hx)
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega

theorem ssum_const_481106 {d : ℕ} (μ : ℤ) : ∀ j, j ≤ d → ssum (fun _ : Fin d => μ) j = j * μ
  | 0, _ => by rw [ssum_zero_481106]; simp
  | j + 1, h => by
    rw [ssum_succ_481106, ssum_const_481106 μ j (by omega), dif_pos (by omega)]; push_cast; ring

theorem part2_481106 : ∀ {K : Type} [Field K] (V : NonArchVal K) {d : ℕ} (α : Fin d → K),
      (∀ t : Fin d, α t ≠ 0) →
      (∀ t₁ t₂ : Fin d, t₁ ≤ t₂ → V.val (α t₁) ≤ V.val (α t₂)) →
      (∀ x : K, polyEval (polyCoeff α) d x = ∏ t : Fin d, (1 - α t * x)) ∧
      polyCoeff α 0 = 1 ∧
      (∀ j : ℕ, j ≤ d → polyCoeff α j ≠ 0 →
        (∑ t : Fin d, if t.1 < j then V.val (α t) else 0) ≤ V.val (polyCoeff α j)) ∧
      (∀ j : ℕ, j ≤ d →
        (j = 0 ∨ j = d ∨
          ∃ (h1 : j - 1 < d) (h2 : j < d), V.val (α ⟨j - 1, h1⟩) < V.val (α ⟨j, h2⟩)) →
        polyCoeff α j ≠ 0 ∧
        V.val (polyCoeff α j) = ∑ t : Fin d, if t.1 < j then V.val (α t) else 0) ∧
      (∀ μ : ℤ,
        let j₁ : ℕ := (Finset.univ.filter (fun t : Fin d => V.val (α t) < μ)).card
        let j₂ : ℕ := (Finset.univ.filter (fun t : Fin d => V.val (α t) ≤ μ)).card
        j₁ ≤ j₂ ∧ j₂ ≤ d ∧
        j₂ - j₁ = (Finset.univ.filter (fun t : Fin d => V.val (α t) = μ)).card ∧
        polyCoeff α j₁ ≠ 0 ∧ polyCoeff α j₂ ≠ 0 ∧
        V.val (polyCoeff α j₂) - V.val (polyCoeff α j₁) = ((j₂ - j₁ : ℕ) : ℤ) * μ ∧
        (∀ j : ℕ, j ≤ d → polyCoeff α j ≠ 0 →
          V.val (polyCoeff α j₁) + ((j : ℤ) - (j₁ : ℤ)) * μ ≤ V.val (polyCoeff α j))) := by
  intro K _ V d α hne hs
  have LB := lb_481106 V d α hne hs
  have EX := ex_481106 V d α hne hs
  refine ⟨eval_481106 d α, pc_zero_481106 α, fun j hj hc => LB j hj hc, EX, ?_⟩
  intro μ
  dsimp only
  set w : Fin d → ℤ := fun t => V.val (α t) with hw
  set j₁ := (Finset.univ.filter (fun t : Fin d => V.val (α t) < μ)).card with hj₁
  set j₂ := (Finset.univ.filter (fun t : Fin d => V.val (α t) ≤ μ)).card with hj₂
  have D1 : ∀ t : Fin d, V.val (α t) < μ ↔ t.1 < j₁ :=
    down_481106 _ (fun t₁ t₂ h h2 => lt_of_le_of_lt (hs t₁ t₂ h) h2)
  have D2 : ∀ t : Fin d, V.val (α t) ≤ μ ↔ t.1 < j₂ :=
    down_481106 _ (fun t₁ t₂ h h2 => le_trans (hs t₁ t₂ h) h2)
  have h12 : j₁ ≤ j₂ := Finset.card_le_card (fun t ht => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact le_of_lt ht)
  have h2d : j₂ ≤ d := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin d)) (fun t : Fin d => V.val (α t) ≤ μ)
    simpa using this
  have h1d : j₁ ≤ d := le_trans h12 h2d
  have hcard : j₂ - j₁ = (Finset.univ.filter (fun t : Fin d => V.val (α t) = μ)).card := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter
      (fun t : Fin d => V.val (α t) ≤ μ)) (fun t : Fin d => V.val (α t) < μ)
    rw [Finset.filter_filter, Finset.filter_filter] at this
    have e1 : Finset.univ.filter (fun t : Fin d => V.val (α t) ≤ μ ∧ V.val (α t) < μ) =
        Finset.univ.filter (fun t : Fin d => V.val (α t) < μ) := by
      apply Finset.filter_congr; intro t _; constructor
      · exact fun h => h.2
      · exact fun h => ⟨le_of_lt h, h⟩
    have e2 : Finset.univ.filter (fun t : Fin d => V.val (α t) ≤ μ ∧ ¬ V.val (α t) < μ) =
        Finset.univ.filter (fun t : Fin d => V.val (α t) = μ) := by
      apply Finset.filter_congr; intro t _; omega
    rw [e1, e2] at this
    omega
  have B1 : j₁ = 0 ∨ j₁ = d ∨
      ∃ (h1 : j₁ - 1 < d) (h2 : j₁ < d), V.val (α ⟨j₁ - 1, h1⟩) < V.val (α ⟨j₁, h2⟩) := by
    by_cases a : j₁ = 0
    · exact Or.inl a
    by_cases b : j₁ = d
    · exact Or.inr (Or.inl b)
    refine Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)
    have x1 := (D1 ⟨j₁ - 1, by omega⟩).mpr (by simp; omega)
    have x2 : ¬ V.val (α ⟨j₁, by omega⟩) < μ := fun h => by
      have := (D1 _).mp h; simp at this
    omega
  have B2 : j₂ = 0 ∨ j₂ = d ∨
      ∃ (h1 : j₂ - 1 < d) (h2 : j₂ < d), V.val (α ⟨j₂ - 1, h1⟩) < V.val (α ⟨j₂, h2⟩) := by
    by_cases a : j₂ = 0
    · exact Or.inl a
    by_cases b : j₂ = d
    · exact Or.inr (Or.inl b)
    refine Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)
    have x1 := (D2 ⟨j₂ - 1, by omega⟩).mpr (by simp; omega)
    have x2 : ¬ V.val (α ⟨j₂, by omega⟩) ≤ μ := fun h => by
      have := (D2 _).mp h; simp at this
    omega
  obtain ⟨c1, v1⟩ := EX j₁ h1d B1
  obtain ⟨c2, v2⟩ := EX j₂ h2d B2
  refine ⟨h12, h2d, hcard, c1, c2, ?_, ?_⟩
  · rw [v1, v2]
    show ssum w j₂ - ssum w j₁ = _
    rw [ssum, ssum, ← Finset.sum_sub_distrib]
    have : ∀ t : Fin d, ((if t.1 < j₂ then w t else 0) - (if t.1 < j₁ then w t else 0)) =
        (if t.1 < j₂ ∧ ¬ t.1 < j₁ then μ else 0) := by
      intro t
      have a1 := D1 t; have a2 := D2 t
      simp only [hw] at a1 a2 ⊢
      split_ifs <;> omega
    rw [Finset.sum_congr rfl (fun t _ => this t), Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.sum_const, nsmul_eq_mul]
    congr 2
    rw [hcard]
    apply congrArg
    apply Finset.filter_congr
    intro t _
    have a1 := D1 t; have a2 := D2 t
    omega
  · intro j hj hc
    have hl := LB j hj hc
    rw [v1]
    show ssum w j₁ + ((j : ℤ) - (j₁ : ℤ)) * μ ≤ _
    refine le_trans ?_ hl
    show _ ≤ ssum w j
    have hj1 := ssum_const_481106 (d := d) μ j hj
    have hj2 := ssum_const_481106 (d := d) μ j₁ h1d
    have key : ssum w j - ssum w j₁ ≥ ssum (fun _ : Fin d => μ) j - ssum (fun _ : Fin d => μ) j₁ := by
      rw [ssum, ssum, ssum, ssum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro t _
      have a1 := D1 t
      simp only [hw] at a1 ⊢
      split_ifs <;> omega
    rw [hj1, hj2] at key
    linarith

theorem part3b_481106 : ∀ {K : Type} [Field K] (V : NonArchVal K) (p : ℕ) (α : K),
      2 ≤ p → (∀ x : K, (p : K) * x = 0) → α ≠ 0 →
      polyCoeff (fun _ : Fin p => α) 0 = 1 ∧
      polyCoeff (fun _ : Fin p => α) p ≠ 0 ∧
      V.val (polyCoeff (fun _ : Fin p => α) p) = (p : ℤ) * V.val α := by
  intro K _ V p α _ _ hα
  obtain ⟨c, v⟩ := ex_481106 V p (fun _ : Fin p => α) (fun _ => hα) (fun _ _ _ => le_rfl) p le_rfl
    (Or.inr (Or.inl rfl))
  refine ⟨pc_zero_481106 _, c, ?_⟩
  rw [v]
  exact ssum_const_481106 (d := p) (V.val α) p le_rfl

end OMA.S_mo_481106

theorem OMA.solution : type_of% @OMA.S_mo_481106.main :=
  ⟨OMA.S_mo_481106.part1_481106, OMA.S_mo_481106.part2_481106, OMA.S_mo_481106.part3a_481106,
    OMA.S_mo_481106.part3b_481106⟩

