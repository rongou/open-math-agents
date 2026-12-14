import OMAStatements.S_mo_180458

open OMA.S_mo_180458

namespace OMA.P_mo_180458

/-! ## Helper lemmas for lists and `ℚ[t]` -/

private lemma foldl_add_const {α : Type*} (l : List α) (f : α → ℝ) (init : ℝ)
    (hf : ∀ x ∈ l, f x = 0) :
    l.foldl (fun acc x => acc + f x) init = init := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    have ha : f a = 0 := hf a (by simp)
    rw [ha, add_zero]
    exact ih init (fun x hx => hf x (by simp [hx]))

private lemma foldl_add_const_rat {α : Type*} (l : List α) (f : α → ℚ) (init : ℚ)
    (hf : ∀ x ∈ l, f x = 0) :
    l.foldl (fun acc x => acc + f x) init = init := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    have ha : f a = 0 := hf a (by simp)
    rw [ha, add_zero]
    exact ih init (fun x hx => hf x (by simp [hx]))

private lemma foldl_add_shift_rat {α : Type*} (l : List α) (f : α → ℚ) (init : ℚ) :
    l.foldl (fun acc x => acc + f x) init =
      init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (init + f a), ih (f a), add_assoc]

private lemma foldl_add_single_rat (n i₀ : ℕ) (f : ℕ → ℚ) (hi₀ : i₀ < n)
    (hf : ∀ i < n, i ≠ i₀ → f i = 0) :
    (List.range n).foldl (fun acc i => acc + f i) 0 = f i₀ := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases h : i₀ = m
    · subst h
      have h0 : (List.range i₀).foldl (fun acc i => acc + f i) 0 = 0 :=
        foldl_add_const_rat _ _ _ (fun i hi => by
          rw [List.mem_range] at hi
          exact hf i (by omega) (by omega))
      rw [h0, zero_add]
    · have h1 : f m = 0 := hf m (by omega) (Ne.symm h)
      rw [h1, add_zero]
      exact ih (by omega) (fun i hi hne => hf i (by omega) hne)

private lemma foldl_add_congr_rat {α : Type*} (l : List α) (f g : α → ℚ) (init : ℚ)
    (h : ∀ x ∈ l, f x = g x) :
    l.foldl (fun acc x => acc + f x) init = l.foldl (fun acc x => acc + g x) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [h a (by simp)]
    exact ih _ (fun x hx => h x (by simp [hx]))

private lemma foldl_add_add_rat {α : Type*} (l : List α) (f g : α → ℚ) :
    l.foldl (fun acc x => acc + (f x + g x)) 0 =
      l.foldl (fun acc x => acc + f x) 0 + l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, zero_add]
    rw [foldl_add_shift_rat t (fun x => f x + g x),
      foldl_add_shift_rat t f, foldl_add_shift_rat t g, ih]
    ring

private lemma foldl_add_mul_left_rat {α : Type*} (l : List α) (c : ℚ) (f : α → ℚ) :
    l.foldl (fun acc x => acc + c * f x) 0 =
      c * l.foldl (fun acc x => acc + f x) 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, zero_add]
    rw [foldl_add_shift_rat t (fun x => c * f x), foldl_add_shift_rat t f, ih]
    ring

private lemma polyMul_congr {f₁ f₂ g₁ g₂ : ℕ → ℚ}
    (hf : ∀ k, f₁ k = f₂ k) (hg : ∀ k, g₁ k = g₂ k) (k : ℕ) :
    polyMul f₁ g₁ k = polyMul f₂ g₂ k := by
  unfold polyMul
  exact foldl_add_congr_rat _ _ _ _ (fun i _ => by rw [hf, hg])

private lemma polyMul_zero_left (g : ℕ → ℚ) (k : ℕ) :
    polyMul (constPoly 0) g k = 0 := by
  unfold polyMul constPoly
  exact foldl_add_const_rat _ _ _ (fun i _ => by split_ifs <;> ring)

private lemma polyMul_eq_zero_right {f g : ℕ → ℚ} (hg : ∀ k, g k = 0) (k : ℕ) :
    polyMul f g k = 0 := by
  unfold polyMul
  exact foldl_add_const_rat _ _ _ (fun i _ => by rw [hg, mul_zero])

private lemma polyMul_zero_right (f : ℕ → ℚ) (k : ℕ) :
    polyMul f (constPoly 0) k = 0 := by
  unfold polyMul constPoly
  exact foldl_add_const_rat _ _ _ (fun i _ => by split_ifs <;> ring)

private lemma polyMul_const_left (c : ℚ) (g : ℕ → ℚ) (k : ℕ) :
    polyMul (constPoly c) g k = c * g k := by
  unfold polyMul
  rw [foldl_add_single_rat (k + 1) 0 _ (by omega)]
  · simp [constPoly]
  · intro i _ hne
    simp [constPoly, hne]

private lemma polyMul_const_right (f : ℕ → ℚ) (c : ℚ) (k : ℕ) :
    polyMul f (constPoly c) k = f k * c := by
  unfold polyMul
  rw [foldl_add_single_rat (k + 1) k _ (by omega)]
  · simp [constPoly]
  · intro i hi hne
    have hsub : k - i ≠ 0 := by omega
    simp [constPoly, hsub]

private lemma polyMul_monom_left (n : ℕ) (c : ℚ) (g : ℕ → ℚ) (k : ℕ) :
    polyMul (monomPoly n c) g k = if n ≤ k then c * g (k - n) else 0 := by
  unfold polyMul
  split_ifs with h
  · rw [foldl_add_single_rat (k + 1) n _ (by omega)]
    · simp [monomPoly]
    · intro i _ hne
      simp [monomPoly, hne]
  · exact foldl_add_const_rat _ _ _ (fun i hi => by
      rw [List.mem_range] at hi
      have hne : i ≠ n := by omega
      simp [monomPoly, hne])

private lemma polyMul_add_left (f₁ f₂ g : ℕ → ℚ) (k : ℕ) :
    polyMul (polyAdd f₁ f₂) g k = polyMul f₁ g k + polyMul f₂ g k := by
  unfold polyMul polyAdd
  rw [← foldl_add_add_rat]
  exact foldl_add_congr_rat _ _ _ _ (fun i _ => by ring)

private lemma polyMul_add_right (f g₁ g₂ : ℕ → ℚ) (k : ℕ) :
    polyMul f (polyAdd g₁ g₂) k = polyMul f g₁ k + polyMul f g₂ k := by
  unfold polyMul polyAdd
  rw [← foldl_add_add_rat]
  exact foldl_add_congr_rat _ _ _ _ (fun i _ => by ring)

private lemma polyMul_neg_right (f g : ℕ → ℚ) (k : ℕ) :
    polyMul f (fun i => -g i) k = -polyMul f g k := by
  unfold polyMul
  rw [foldl_add_congr_rat _ _ (fun i => (-1 : ℚ) * (f i * g (k - i))) 0 (fun i _ => by ring),
    foldl_add_mul_left_rat]
  ring

private lemma polyDeriv_zero (k : ℕ) : polyDeriv (constPoly 0) k = 0 := by
  simp [polyDeriv, constPoly]

private lemma polyDeriv_neg (f : ℕ → ℚ) (k : ℕ) :
    polyDeriv (fun i => -f i) k = -polyDeriv f k := by
  simp only [polyDeriv]; ring

private lemma polyDeriv_monom2 (g : ℕ → ℚ) (k : ℕ) :
    polyDeriv (polyMul (monomPoly 2 1) g) k =
      polyMul (monomPoly 1 2) g k + polyMul (monomPoly 2 1) (polyDeriv g) k := by
  simp only [polyDeriv, polyMul_monom_left]
  cases k with
  | zero => simp
  | succ m =>
    cases m with
    | zero =>
      simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.sub_self, one_mul,
        show ¬ (2 ≤ 1) by omega]
      push_cast
      ring
    | succ r =>
      have h1 : 2 ≤ r + 2 + 1 := by omega
      have h2 : 1 ≤ r + 2 := by omega
      have h3 : 2 ≤ r + 2 := by omega
      have hs1 : r + 2 + 1 - 2 = r + 1 := by omega
      have hs2 : r + 2 - 1 = r + 1 := by omega
      have hs3 : r + 2 - 2 = r := by omega
      simp only [h1, h2, h3, ↓reduceIte, hs1, hs2, hs3]
      push_cast
      ring

private lemma isPoly_const (c : ℚ) : isPoly (constPoly c) :=
  ⟨0, fun k hk => by simp [constPoly, show k ≠ 0 by omega]⟩

private lemma exists_poly_deg {f : ℕ → ℚ} (hf : isPoly f) (hne : ∃ k, f k ≠ 0) :
    ∃ d : ℕ, f d ≠ 0 ∧ ∀ k, d < k → f k = 0 := by
  rcases hf with ⟨D, hD⟩
  induction D with
  | zero =>
    refine ⟨0, ?_, hD⟩
    intro h0
    rcases hne with ⟨k, hk⟩
    cases k with
    | zero => exact hk h0
    | succ m => exact hk (hD (m + 1) (by omega))
  | succ m ih =>
    by_cases hm : f (m + 1) = 0
    · exact ih (fun k hk => by
        by_cases hkm : k = m + 1
        · subst hkm; exact hm
        · exact hD k (by omega))
    · exact ⟨m + 1, hm, hD⟩

private lemma polyMul_deg {f g : ℕ → ℚ} {df dg : ℕ}
    (hf1 : f df ≠ 0) (hf2 : ∀ k, df < k → f k = 0)
    (hg1 : g dg ≠ 0) (hg2 : ∀ k, dg < k → g k = 0) :
    polyMul f g (df + dg) = f df * g dg ∧
      polyMul f g (df + dg) ≠ 0 ∧
      ∀ k, df + dg < k → polyMul f g k = 0 := by
  have hlead : polyMul f g (df + dg) = f df * g dg := by
    unfold polyMul
    rw [foldl_add_single_rat (df + dg + 1) df _ (by omega)]
    · simp
    · intro i hi hne
      by_cases h1 : df < i
      · rw [hf2 i h1, zero_mul]
      · rw [hg2 (df + dg - i) (by omega), mul_zero]
  refine ⟨hlead, ?_, ?_⟩
  · rw [hlead]
    exact mul_ne_zero hf1 hg1
  · intro k hk
    unfold polyMul
    exact foldl_add_const_rat _ _ _ (fun i hi => by
      rw [List.mem_range] at hi
      by_cases h1 : df < i
      · rw [hf2 i h1, zero_mul]
      · rw [hg2 (k - i) (by omega), mul_zero])

private lemma polyMul_ne_zero {f g : ℕ → ℚ} (hf : isPoly f) (hg : isPoly g)
    (hfne : ∃ k, f k ≠ 0) (hgne : ∃ k, g k ≠ 0) :
    ∃ k, polyMul f g k ≠ 0 := by
  rcases exists_poly_deg hf hfne with ⟨df, hdf1, hdf2⟩
  rcases exists_poly_deg hg hgne with ⟨dg, hdg1, hdg2⟩
  exact ⟨df + dg, (polyMul_deg hdf1 hdf2 hdg1 hdg2).2.1⟩

/-! ## Helper lemmas for `ℚ[t][D]` operators -/

private lemma getD_opAdd (P Q : List (ℕ → ℚ)) (j k : ℕ) :
    (opAdd P Q).getD j (constPoly 0) k =
      P.getD j (constPoly 0) k + Q.getD j (constPoly 0) k := by
  induction P generalizing Q j with
  | nil => simp [opAdd, constPoly]
  | cons a P ih =>
    cases Q with
    | nil => simp [opAdd, constPoly]
    | cons b Q =>
      cases j with
      | zero => simp [opAdd, polyAdd]
      | succ j' => simpa [opAdd] using ih Q j'

private lemma getD_opNeg (P : List (ℕ → ℚ)) (j k : ℕ) :
    (opNeg P).getD j (constPoly 0) k = -(P.getD j (constPoly 0) k) := by
  induction P generalizing j with
  | nil => simp [opNeg, constPoly]
  | cons a P ih =>
    cases j with
    | zero => simp [opNeg]
    | succ j' => simpa [opNeg] using ih j'

private lemma getD_opScale (c : ℕ → ℚ) (Q : List (ℕ → ℚ)) (j k : ℕ) :
    (opScale c Q).getD j (constPoly 0) k =
      polyMul c (Q.getD j (constPoly 0)) k := by
  induction Q generalizing j with
  | nil => simp [opScale, constPoly, polyMul_zero_right]
  | cons b Q ih =>
    cases j with
    | zero => simp [opScale]
    | succ j' => simpa [opScale] using ih j'

private lemma getD_map_polyDeriv (Q : List (ℕ → ℚ)) (j k : ℕ) :
    (Q.map polyDeriv).getD j (constPoly 0) k =
      polyDeriv (Q.getD j (constPoly 0)) k := by
  induction Q generalizing j with
  | nil => simp [polyDeriv_zero, constPoly]
  | cons b Q ih =>
    cases j with
    | zero => simp
    | succ j' => simpa using ih j'

private lemma getD_opLeftD (Q : List (ℕ → ℚ)) (j k : ℕ) :
    (opLeftD Q).getD j (constPoly 0) k =
      polyDeriv (Q.getD j (constPoly 0)) k +
        if j = 0 then 0 else Q.getD (j - 1) (constPoly 0) k := by
  unfold opLeftD
  rw [getD_opAdd, getD_map_polyDeriv]
  cases j with
  | zero => simp [constPoly]
  | succ j' => simp

private lemma opIsPoly_getD {P : List (ℕ → ℚ)} (hP : opIsPoly P) (j : ℕ) :
    isPoly (P.getD j (constPoly 0)) := by
  induction P generalizing j with
  | nil => exact isPoly_const 0
  | cons a P ih =>
    cases j with
    | zero => exact hP a (by simp)
    | succ j' => exact ih (fun f hf => hP f (by simp [hf])) j'

private lemma opMul_zero_left_all {P Q : List (ℕ → ℚ)}
    (hP : ∀ j k, P.getD j (constPoly 0) k = 0) :
    ∀ j k, (opMul P Q).getD j (constPoly 0) k = 0 := by
  induction P generalizing Q with
  | nil => intro j k; simp [opMul, constPoly]
  | cons a P ih =>
    intro j k
    simp only [opMul]
    rw [getD_opAdd, getD_opScale]
    have ha : ∀ t, a t = 0 := fun t => hP 0 t
    have h1 : polyMul a (Q.getD j (constPoly 0)) k = 0 := by
      unfold polyMul
      exact foldl_add_const_rat _ _ _ (fun i _ => by rw [ha, zero_mul])
    have h2 : (opMul P (opLeftD Q)).getD j (constPoly 0) k = 0 :=
      ih (fun j' k' => hP (j' + 1) k') j k
    rw [h1, h2, add_zero]

private lemma opMul_zero_right_all {P Q : List (ℕ → ℚ)}
    (hQ : ∀ j k, Q.getD j (constPoly 0) k = 0) :
    ∀ j k, (opMul P Q).getD j (constPoly 0) k = 0 := by
  induction P generalizing Q with
  | nil => intro j k; simp [opMul, constPoly]
  | cons a P ih =>
    intro j k
    simp only [opMul]
    rw [getD_opAdd, getD_opScale]
    have h1 : polyMul a (Q.getD j (constPoly 0)) k = 0 :=
      polyMul_eq_zero_right (hQ j) k
    have hQ' : ∀ j' k', (opLeftD Q).getD j' (constPoly 0) k' = 0 := by
      intro j' k'
      rw [getD_opLeftD]
      have hd : polyDeriv (Q.getD j' (constPoly 0)) k' = 0 := by
        simp [polyDeriv, hQ j' (k' + 1)]
      rw [hd, zero_add]
      split_ifs
      · rfl
      · exact hQ (j' - 1) k'
    rw [h1, ih hQ' j k, add_zero]

private lemma exists_op_deg (P : List (ℕ → ℚ))
    (hne : ∃ j k, P.getD j (constPoly 0) k ≠ 0) :
    ∃ p : ℕ, (∃ k, P.getD p (constPoly 0) k ≠ 0) ∧
      ∀ j, p < j → ∀ k, P.getD j (constPoly 0) k = 0 := by
  have hbound : ∀ j, P.length ≤ j → ∀ k, P.getD j (constPoly 0) k = 0 := by
    intro j hj k
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hj]
    simp [constPoly]
  suffices ∀ D : ℕ, (∀ j, D < j → ∀ k, P.getD j (constPoly 0) k = 0) →
      ∃ p : ℕ, (∃ k, P.getD p (constPoly 0) k ≠ 0) ∧
        ∀ j, p < j → ∀ k, P.getD j (constPoly 0) k = 0 by
    exact this P.length (fun j hj => hbound j (by omega))
  intro D hD
  induction D with
  | zero =>
    refine ⟨0, ?_, hD⟩
    by_contra h0
    push Not at h0
    rcases hne with ⟨j, k, hjk⟩
    cases j with
    | zero => exact hjk (h0 k)
    | succ m => exact hjk (hD (m + 1) (by omega) k)
  | succ m ih =>
    by_cases hm : ∀ k, P.getD (m + 1) (constPoly 0) k = 0
    · exact ih (fun j hj k => by
        by_cases hjm : j = m + 1
        · subst hjm; exact hm k
        · exact hD j (by omega) k)
    · push Not at hm
      exact ⟨m + 1, hm, hD⟩

private lemma opMul_deg_lead (P Q : List (ℕ → ℚ)) (p q : ℕ)
    (hp2 : ∀ j, p < j → ∀ k, P.getD j (constPoly 0) k = 0)
    (hq2 : ∀ j, q < j → ∀ k, Q.getD j (constPoly 0) k = 0) :
    (∀ j, p + q < j → ∀ k, (opMul P Q).getD j (constPoly 0) k = 0) ∧
      ∀ k, (opMul P Q).getD (p + q) (constPoly 0) k =
        polyMul (P.getD p (constPoly 0)) (Q.getD q (constPoly 0)) k := by
  induction P generalizing Q p q with
  | nil =>
    constructor
    · intro j _ k; simp [opMul, constPoly]
    · intro k; simp [opMul, constPoly, polyMul_zero_left]
  | cons a P' ih =>
    cases p with
    | zero =>
      have hP'0 : ∀ j k, P'.getD j (constPoly 0) k = 0 :=
        fun j k => hp2 (j + 1) (by omega) k
      constructor
      · intro j hj k
        simp only [opMul]
        rw [getD_opAdd, getD_opScale, opMul_zero_left_all hP'0, add_zero]
        exact polyMul_eq_zero_right (hq2 j (by omega)) k
      · intro k
        simp only [opMul, zero_add]
        rw [getD_opAdd, getD_opScale, opMul_zero_left_all hP'0, add_zero]
        rfl
    | succ p' =>
      have hq'2 : ∀ j, q + 1 < j → ∀ k, (opLeftD Q).getD j (constPoly 0) k = 0 := by
        intro j hj k
        rw [getD_opLeftD]
        have hd : polyDeriv (Q.getD j (constPoly 0)) k = 0 := by
          simp [polyDeriv, hq2 j (by omega) (k + 1)]
        rw [hd, zero_add]
        split_ifs
        · rfl
        · exact hq2 (j - 1) (by omega) k
      have hq'lead : ∀ k, (opLeftD Q).getD (q + 1) (constPoly 0) k =
          Q.getD q (constPoly 0) k := by
        intro k
        rw [getD_opLeftD]
        have hd : polyDeriv (Q.getD (q + 1) (constPoly 0)) k = 0 := by
          simp [polyDeriv, hq2 (q + 1) (by omega) (k + 1)]
        rw [hd, zero_add]
        simp
      have hrec := ih (opLeftD Q) p' (q + 1)
        (fun j hj k => hp2 (j + 1) (by omega) k) hq'2
      constructor
      · intro j hj k
        simp only [opMul]
        rw [getD_opAdd, getD_opScale]
        have h1 : polyMul a (Q.getD j (constPoly 0)) k = 0 :=
          polyMul_eq_zero_right (hq2 j (by omega)) k
        have h2 : (opMul P' (opLeftD Q)).getD j (constPoly 0) k = 0 :=
          hrec.1 j (by omega) k
        rw [h1, h2, add_zero]
      · intro k
        simp only [opMul]
        rw [getD_opAdd, getD_opScale]
        have h1 : polyMul a (Q.getD (p' + 1 + q) (constPoly 0)) k = 0 :=
          polyMul_eq_zero_right (hq2 (p' + 1 + q) (by omega)) k
        rw [h1, zero_add]
        have heq : p' + 1 + q = p' + (q + 1) := by omega
        rw [heq, hrec.2 k]
        exact polyMul_congr (fun _ => rfl) hq'lead k

/-! ## Part 1: Cartan prolongation and `solCurve` -/

private lemma part1_cartan_and_system :
    (∀ (c c' : (ℕ → Fin 3 → ℝ) → ℝ) (r : ℕ) (j : Fin 3),
      lieCartan (scaleForm c' (basisForm r j)) (scaleForm c (basisForm r j)) =
        addForm (scaleForm c' (basisForm r j)) (scaleForm c (basisForm (r + 1) j))) ∧
    (∀ u v w : ℝ, ∀ k : ℕ,
      sysF1 k (solCurve u v w) = 0 ∧ sysF2 k (solCurve u v w) = 0) ∧
    (∀ c₁ c₂ : ℝ, c₁ * 1 + c₂ * 0 = 0 → c₁ * 0 + c₂ * 1 = 0 → c₁ = 0 ∧ c₂ = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c c' r j
    funext r' j' p
    simp only [lieCartan, scaleForm, basisForm, addForm]
    cases r' with
    | zero => simp
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Nat.add_right_cancel_iff]
  · intro u v w k
    constructor
    · cases k with
      | zero => simp [sysF1, solCurve]
      | succ m => simp [sysF1, solCurve]
    · cases k with
      | zero => simp [sysF2, solCurve, List.range_succ]; ring
      | succ m =>
        unfold sysF2
        have hhead : solCurve u v w (m + 2) 2 = 0 := by simp [solCurve]
        rw [hhead, zero_sub]
        have hfold :
            (List.range (m + 2)).foldl
              (fun acc i => acc + (Nat.choose (m + 1) i : ℝ) *
                solCurve u v w i 1 * solCurve u v w (m + 1 - i) 1) 0 = 0 := by
          apply foldl_add_const
          intro i hi
          rw [List.mem_range] at hi
          cases i with
          | zero =>
            have h2 : solCurve u v w (m + 1) 1 = 0 := by simp [solCurve]
            simp [h2]
          | succ i' =>
            have h1 : solCurve u v w (i' + 1) 1 = 0 := by simp [solCurve]
            simp [h1]
        rw [hfold, neg_zero]
  · intro c₁ c₂ h1 h2
    constructor <;> linarith

/-! ## Part 2: Sharp order bound `N = 0` for `m = 1` in `ℚ[t][D]` -/

private lemma part2_unimodular_m1 :
    ∀ P : List (ℕ → ℚ), opIsPoly P →
      ((∃ Q : List (ℕ → ℚ), opIsPoly Q ∧
          opEq (opMul P Q) [constPoly 1] ∧ opEq (opMul Q P) [constPoly 1]) ↔
        (∃ c : ℚ, c ≠ 0 ∧ opEq P [constPoly c])) := by
  intro P hP
  constructor
  · rintro ⟨Q, hQ, hPQ, _⟩
    have hPne : ∃ j k, P.getD j (constPoly 0) k ≠ 0 := by
      by_contra h0
      push Not at h0
      have h1 := hPQ 0 0
      rw [opMul_zero_left_all h0] at h1
      norm_num [constPoly] at h1
    have hQne : ∃ j k, Q.getD j (constPoly 0) k ≠ 0 := by
      by_contra h0
      push Not at h0
      have h1 := hPQ 0 0
      rw [opMul_zero_right_all h0] at h1
      norm_num [constPoly] at h1
    rcases exists_op_deg P hPne with ⟨p, hp1, hp2⟩
    rcases exists_op_deg Q hQne with ⟨q, hq1, hq2⟩
    have hlead := (opMul_deg_lead P Q p q hp2 hq2).2
    have hne_lead : ∃ k, polyMul (P.getD p (constPoly 0)) (Q.getD q (constPoly 0)) k ≠ 0 :=
      polyMul_ne_zero (opIsPoly_getD hP p) (opIsPoly_getD hQ q) hp1 hq1
    rcases hne_lead with ⟨k₀, hk₀⟩
    have hpq0 : p + q = 0 := by
      by_contra hne
      have h1 := hPQ (p + q) k₀
      rw [hlead k₀] at h1
      have h2 : ([constPoly 1] : List (ℕ → ℚ)).getD (p + q) (constPoly 0) k₀ = 0 := by
        cases h : p + q with
        | zero => exact (hne h).elim
        | succ m => simp [constPoly]
      exact hk₀ (h1.trans h2)
    have hp0 : p = 0 := by omega
    have hq0 : q = 0 := by omega
    subst hp0; subst hq0
    rcases exists_poly_deg (opIsPoly_getD hP 0) hp1 with ⟨dp, hdp1, hdp2⟩
    rcases exists_poly_deg (opIsPoly_getD hQ 0) hq1 with ⟨dq, hdq1, hdq2⟩
    have hpmul := polyMul_deg hdp1 hdp2 hdq1 hdq2
    have hdpq0 : dp + dq = 0 := by
      by_contra hne
      have h1 := hPQ 0 (dp + dq)
      rw [show (0 : ℕ) = 0 + 0 from rfl, hlead (dp + dq)] at h1
      have h2 : ([constPoly 1] : List (ℕ → ℚ)).getD 0 (constPoly 0) (dp + dq) = 0 := by
        simp only [List.getD_cons_zero, constPoly, if_neg hne]
      exact hpmul.2.1 (h1.trans h2)
    have hdp0 : dp = 0 := by omega
    subst hdp0
    refine ⟨P.getD 0 (constPoly 0) 0, hdp1, ?_⟩
    intro j k
    cases j with
    | zero =>
      cases k with
      | zero => simp [constPoly]
      | succ m => simp [constPoly, hdp2 (m + 1) (by omega)]
    | succ j' =>
      simp [constPoly, hp2 (j' + 1) (by omega) k]
  · rintro ⟨c, hc, hPc⟩
    refine ⟨[constPoly c⁻¹], ?_, ?_, ?_⟩
    · intro f hf
      simp only [List.mem_singleton] at hf
      subst hf
      exact isPoly_const c⁻¹
    · intro j k
      have hP0 : ∀ j', 0 < j' → ∀ k', P.getD j' (constPoly 0) k' = 0 := by
        intro j' hj' k'
        rw [hPc j' k']
        cases j' with
        | zero => omega
        | succ m => simp [constPoly]
      have hQ0 : ∀ j', 0 < j' → ∀ k', ([constPoly c⁻¹] : List (ℕ → ℚ)).getD j' (constPoly 0) k' = 0 := by
        intro j' hj' k'
        cases j' with
        | zero => omega
        | succ m => simp [constPoly]
      have hdeg := opMul_deg_lead P [constPoly c⁻¹] 0 0 hP0 hQ0
      cases j with
      | zero =>
        rw [show (0 : ℕ) = 0 + 0 from rfl, hdeg.2 k]
        rw [polyMul_congr (fun t => hPc 0 t) (fun _ => rfl)]
        simp [polyMul_const_left, constPoly, hc]
      | succ j' =>
        rw [hdeg.1 (j' + 1) (by omega) k]
        simp [constPoly]
    · intro j k
      simp only [opMul, List.getD_eq_getElem?_getD]
      have h0 : (opMul ([] : List (ℕ → ℚ)) (opLeftD P)).getD j (constPoly 0) k = 0 := by
        simp [opMul, constPoly]
      have h1 : (opAdd (opScale (constPoly c⁻¹) P) (opMul [] (opLeftD P))).getD j (constPoly 0) k =
          polyMul (constPoly c⁻¹) (P.getD j (constPoly 0)) k := by
        rw [getD_opAdd, getD_opScale, h0, add_zero]
      change (opAdd (opScale (constPoly c⁻¹) P) (opMul [] (opLeftD P))).getD j (constPoly 0) k =
        ([constPoly 1] : List (ℕ → ℚ)).getD j (constPoly 0) k
      rw [h1, polyMul_const_left, hPc j k]
      cases j with
      | zero =>
        cases k with
        | zero => simp [constPoly, inv_mul_cancel₀ hc]
        | succ m => simp [constPoly]
      | succ j' => simp [constPoly]

/-! ## Part 3: `m = 2` arbitrary order & two-sided failure of naive determinant -/

private lemma opMul_one_left (X : List (ℕ → ℚ)) (j k : ℕ) :
    (opMul [constPoly 1] X).getD j (constPoly 0) k = X.getD j (constPoly 0) k := by
  simp only [opMul]
  rw [getD_opAdd, getD_opScale]
  simp [polyMul_const_left, constPoly]

private lemma opMul_one_right (X : List (ℕ → ℚ)) (j k : ℕ) :
    (opMul X [constPoly 1]).getD j (constPoly 0) k = X.getD j (constPoly 0) k := by
  induction X generalizing j with
  | nil => simp [opMul, constPoly]
  | cons a X' ih =>
    simp only [opMul]
    rw [getD_opAdd, getD_opScale]
    cases j with
    | zero =>
      have h0 : ∀ m, (opMul X' (opLeftD [constPoly 1])).getD 0 (constPoly 0) m = 0 := by
        have hstep : ∀ (Y : List (ℕ → ℚ)) (n : ℕ),
            (∀ j' < n, ∀ t, Y.getD j' (constPoly 0) t = 0) →
            ∀ (Z : List (ℕ → ℚ)) (j' : ℕ), j' < n → ∀ t,
              (opMul Z Y).getD j' (constPoly 0) t = 0 := by
          intro Y n hY Z
          induction Z generalizing Y n with
          | nil => intro j' _ t; simp [opMul, constPoly]
          | cons b Z ihZ =>
            intro j' hj' t
            simp only [opMul]
            rw [getD_opAdd, getD_opScale]
            have hb : polyMul b (Y.getD j' (constPoly 0)) t = 0 :=
              polyMul_eq_zero_right (hY j' hj') t
            have hY' : ∀ j'' < n, ∀ s, (opLeftD Y).getD j'' (constPoly 0) s = 0 := by
              intro j'' hj'' s
              rw [getD_opLeftD]
              have hd : polyDeriv (Y.getD j'' (constPoly 0)) s = 0 := by
                simp [polyDeriv, hY j'' hj'' (s + 1)]
              rw [hd, zero_add]
              split_ifs
              · rfl
              · exact hY (j'' - 1) (by omega) s
            rw [hb, ihZ (opLeftD Y) n hY' j' hj' t, add_zero]
        apply hstep (opLeftD [constPoly 1]) 1 _ X' 0 (by omega)
        intro j' hj' t
        have hj0 : j' = 0 := by omega
        subst hj0
        rw [getD_opLeftD]
        simp [polyDeriv, constPoly]
      rw [h0 k, add_zero]
      simp only [List.getD_cons_zero]
      rw [polyMul_const_right, mul_one]
    | succ j' =>
      have h1 : polyMul a (([constPoly 1] : List (ℕ → ℚ)).getD (j' + 1) (constPoly 0)) k = 0 := by
        simp [polyMul_zero_right]
      rw [h1, zero_add]
      have hshift : ∀ (Z Y : List (ℕ → ℚ)) (i t : ℕ),
          (∀ s, Y.getD 0 (constPoly 0) s = 0) →
          (opMul Z Y).getD (i + 1) (constPoly 0) t =
            (opMul Z (Y.drop 1)).getD i (constPoly 0) t := by
        intro Z
        induction Z with
        | nil => intro Y i t _; simp [opMul, constPoly]
        | cons b Z ihZ =>
          intro Y i t hY0
          simp only [opMul]
          rw [getD_opAdd, getD_opAdd, getD_opScale, getD_opScale]
          have hget : ∀ (L : List (ℕ → ℚ)) m s, (L.drop 1).getD m (constPoly 0) s =
              L.getD (m + 1) (constPoly 0) s := by
            intro L m s
            cases L with
            | nil => simp [constPoly]
            | cons y0 L' => simp
          have hscale : polyMul b (Y.getD (i + 1) (constPoly 0)) t =
              polyMul b ((Y.drop 1).getD i (constPoly 0)) t :=
            polyMul_congr (fun _ => rfl) (fun s => (hget Y i s).symm) t
          have hLY0 : ∀ s, (opLeftD Y).getD 0 (constPoly 0) s = 0 := by
            intro s
            rw [getD_opLeftD]
            simp [polyDeriv, hY0 (s + 1)]
          have hdrop : ∀ m s, ((opLeftD Y).drop 1).getD m (constPoly 0) s =
              (opLeftD (Y.drop 1)).getD m (constPoly 0) s := by
            intro m s
            rw [hget (opLeftD Y) m s, getD_opLeftD, getD_opLeftD]
            have h1' : polyDeriv (Y.getD (m + 1) (constPoly 0)) s =
                polyDeriv ((Y.drop 1).getD m (constPoly 0)) s := by
              simp [polyDeriv]
            rw [h1']
            cases m with
            | zero => simp [hY0 s]
            | succ m' => simp
          have hcongr : ∀ (W A B : List (ℕ → ℚ)),
              (∀ m s, A.getD m (constPoly 0) s = B.getD m (constPoly 0) s) →
              ∀ m s, (opMul W A).getD m (constPoly 0) s = (opMul W B).getD m (constPoly 0) s := by
            intro W
            induction W with
            | nil => intro A B _ m s; simp [opMul]
            | cons c W ihW =>
              intro A B hAB m s
              simp only [opMul]
              rw [getD_opAdd, getD_opAdd, getD_opScale, getD_opScale]
              have hs1 : polyMul c (A.getD m (constPoly 0)) s =
                  polyMul c (B.getD m (constPoly 0)) s :=
                polyMul_congr (fun _ => rfl) (fun u => hAB m u) s
              have hAB' : ∀ m' s', (opLeftD A).getD m' (constPoly 0) s' =
                  (opLeftD B).getD m' (constPoly 0) s' := by
                intro m' s'
                rw [getD_opLeftD, getD_opLeftD]
                have hd : polyDeriv (A.getD m' (constPoly 0)) s' =
                    polyDeriv (B.getD m' (constPoly 0)) s' := by
                  simp [polyDeriv, hAB m' (s' + 1)]
                rw [hd]
                split_ifs
                · rfl
                · rw [hAB (m' - 1) s']
              rw [hs1, ihW (opLeftD A) (opLeftD B) hAB' m s]
          rw [hscale, ihZ (opLeftD Y) i t hLY0, hcongr Z ((opLeftD Y).drop 1) (opLeftD (Y.drop 1)) hdrop i t]
      rw [hshift X' (opLeftD [constPoly 1]) j' k (by
        intro s; rw [getD_opLeftD]; simp [polyDeriv, constPoly])]
      have hdrop1 : (opLeftD [constPoly 1]).drop 1 = [constPoly 1] := by
        simp [opLeftD, opAdd]
      rw [hdrop1]
      exact ih j'

private lemma opMul_D_left (Q : List (ℕ → ℚ)) (j k : ℕ) :
    (opMul [constPoly 0, constPoly 1] Q).getD j (constPoly 0) k =
      (opLeftD Q).getD j (constPoly 0) k := by
  simp only [opMul]
  rw [getD_opAdd, getD_opScale, polyMul_zero_left, zero_add]
  rw [getD_opAdd, getD_opScale]
  simp [polyMul_const_left, constPoly]

private lemma opMul_two_left (a b : ℕ → ℚ) (Q : List (ℕ → ℚ)) (j k : ℕ) :
    (opMul [a, b] Q).getD j (constPoly 0) k =
      polyMul a (Q.getD j (constPoly 0)) k +
        polyMul b ((opLeftD Q).getD j (constPoly 0)) k := by
  simp only [opMul]
  rw [getD_opAdd, getD_opScale, getD_opAdd, getD_opScale]
  simp [constPoly]

private lemma opMul_one_entry_left (a : ℕ → ℚ) (Q : List (ℕ → ℚ)) (j k : ℕ) :
    (opMul [a] Q).getD j (constPoly 0) k =
      polyMul a (Q.getD j (constPoly 0)) k := by
  simp only [opMul]
  rw [getD_opAdd, getD_opScale]
  simp [constPoly]

private lemma commOpMul_two_one (a b c : ℕ → ℚ) (j k : ℕ) :
    (commOpMul [a, b] [c]).getD j (constPoly 0) k =
      if j = 0 then polyMul a c k
      else if j = 1 then polyMul b c k
      else 0 := by
  cases j with
  | zero =>
    simp [commOpMul, opAdd, opScale, polyAdd, constPoly]
  | succ j' =>
    cases j' with
    | zero =>
      simp [commOpMul, opAdd, opScale, polyAdd, constPoly]
    | succ j'' =>
      simp [commOpMul, opAdd, opScale, constPoly]

private lemma part3_m2_unimodular_and_det :
    (∀ N : ℕ,
      opMat2IsId (opMat2Mul [constPoly 1] (opPowD N) [] [constPoly 1]
        [constPoly 1] (opNeg (opPowD N)) [] [constPoly 1]) ∧
      opMat2IsId (opMat2Mul [constPoly 1] (opNeg (opPowD N)) [] [constPoly 1]
        [constPoly 1] (opPowD N) [] [constPoly 1])) ∧
    (let p11 := [polyAdd (constPoly 1) (monomPoly 1 2), monomPoly 2 1]
     let p12 := [constPoly 0, constPoly 1]
     let p21 := [monomPoly 2 1]
     let p22 := [constPoly 1]
     let inv11 := [constPoly 1]
     let inv12 := opNeg [constPoly 0, constPoly 1]
     let inv21 := opNeg [monomPoly 2 1]
     let inv22 := [constPoly 1, monomPoly 2 1]
     opMat2IsId (opMat2Mul p11 p12 p21 p22 inv11 inv12 inv21 inv22) ∧
     opMat2IsId (opMat2Mul inv11 inv12 inv21 inv22 p11 p12 p21 p22) ∧
     opEq (commDet2 p11 p12 p21 p22) [polyAdd (constPoly 1) (monomPoly 1 2)] ∧
     ¬ ∃ g : ℕ → ℚ, isPoly g ∧
         ∀ k, polyMul (polyAdd (constPoly 1) (monomPoly 1 2)) g k = constPoly 1 k) ∧
    (let q11 := [constPoly 1, monomPoly 2 1]
     let q12 := [constPoly 0, constPoly 1]
     let q21 := [monomPoly 2 1]
     let q22 := [constPoly 1]
     opEq (commDet2 q11 q12 q21 q22) [constPoly 1] ∧
     ¬ ∃ R11 R12 R21 R22 : List (ℕ → ℚ),
         opIsPoly R11 ∧ opIsPoly R12 ∧ opIsPoly R21 ∧ opIsPoly R22 ∧
         opMat2IsId (opMat2Mul q11 q12 q21 q22 R11 R12 R21 R22)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- (3a) Arbitrary order N unimodular shear
    intro N
    constructor
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro j k
        simp only [opMat2Mul]
        rw [getD_opAdd, opMul_one_left, opMul_zero_right_all (fun _ _ => by simp [constPoly]), add_zero]
      · intro j k
        simp only [opMat2Mul]
        rw [getD_opAdd, opMul_one_left, opMul_one_right, getD_opNeg]
        simp [constPoly]
      · intro j k
        simp only [opMat2Mul]
        rw [getD_opAdd, opMul_zero_left_all (fun _ _ => by simp [constPoly]),
          opMul_zero_right_all (fun _ _ => by simp [constPoly])]
        simp [constPoly]
      · intro j k
        simp only [opMat2Mul]
        rw [getD_opAdd, opMul_zero_left_all (fun _ _ => by simp [constPoly]), opMul_one_left, zero_add]
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro j k
        simp only [opMat2Mul]
        rw [getD_opAdd, opMul_one_left, opMul_zero_right_all (fun _ _ => by simp [constPoly]), add_zero]
      · intro j k
        simp only [opMat2Mul]
        rw [getD_opAdd, opMul_one_left, opMul_one_right, getD_opNeg]
        simp [constPoly]
      · intro j k
        simp only [opMat2Mul]
        rw [getD_opAdd, opMul_zero_left_all (fun _ _ => by simp [constPoly]),
          opMul_zero_right_all (fun _ _ => by simp [constPoly])]
        simp [constPoly]
      · intro j k
        simp only [opMat2Mul]
        rw [getD_opAdd, opMul_zero_left_all (fun _ _ => by simp [constPoly]), opMul_one_left, zero_add]
  · -- (3b) Explicit unimodular P with non-unit naive determinant 1 + 2t
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- P * P_inv = I₂
      have hdm2 : ∀ k, polyDeriv (monomPoly 2 1) k = monomPoly 1 2 k := by
        intro k
        simp only [polyDeriv, monomPoly]
        cases k with
        | zero => simp
        | succ r =>
          cases r with
          | zero => norm_num
          | succ _ => simp
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j k
        simp only [opMat2Mul]
        rw [getD_opAdd, opMul_two_left, opMul_D_left, getD_opLeftD]
        cases j with
        | zero =>
          simp only [List.getD_cons_zero, ↓reduceIte, add_zero]
          have hLD0 : (opLeftD [constPoly 1]).getD 0 (constPoly 0) = constPoly 0 := by
            funext t; rw [getD_opLeftD]; simp [polyDeriv, constPoly]
          rw [hLD0, polyMul_zero_right, add_zero, polyMul_add_left,
            polyMul_const_right, polyMul_const_right, mul_one, mul_one]
          have hd : polyDeriv ((opNeg [monomPoly 2 1]).getD 0 (constPoly 0)) k =
              -monomPoly 1 2 k := by
            simp only [opNeg, List.map_cons, List.getD_cons_zero, polyDeriv_neg, hdm2]
          rw [hd]
          simp only [constPoly, monomPoly]
          split_ifs <;> ring
        | succ j' =>
          cases j' with
          | zero =>
            simp only [List.getD_cons_succ, List.getD_nil, Nat.add_eq_zero_iff,
              one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
            have hLD1 : (opLeftD [constPoly 1]).getD 1 (constPoly 0) = constPoly 1 := by
              funext t; rw [getD_opLeftD]; simp [polyDeriv, constPoly]
            rw [hLD1, polyMul_zero_right, zero_add, polyMul_const_right, mul_one]
            have hneg : (opNeg [monomPoly 2 1]).getD 0 (constPoly 0) k = -monomPoly 2 1 k := by
              simp [opNeg]
            have hd : polyDeriv ((opNeg [monomPoly 2 1]).getD 1 (constPoly 0)) k = 0 := by
              simp [opNeg, polyDeriv_zero]
            rw [hd, zero_add, hneg]
            simp [constPoly]
          | succ j'' =>
            have hLD2 : (opLeftD [constPoly 1]).getD (j'' + 2) (constPoly 0) = constPoly 0 := by
              funext t; rw [getD_opLeftD]; simp [polyDeriv, constPoly]
            rw [hLD2]
            simp [polyMul_zero_right, polyDeriv_zero, opNeg, constPoly]
      · intro j k
        simp only [opMat2Mul]
        rw [getD_opAdd, opMul_two_left, opMul_D_left]
        have hnegD : ∀ j' k', (opNeg [constPoly 0, constPoly 1]).getD j' (constPoly 0) k' =
            if j' = 1 then -(constPoly 1 k') else 0 := by
          intro j' k'
          rw [getD_opNeg]
          cases j' with
          | zero => simp [constPoly]
          | succ m =>
            cases m with
            | zero => simp
            | succ _ => simp [constPoly]
        have hLD_negD : ∀ j' k', (opLeftD (opNeg [constPoly 0, constPoly 1])).getD j' (constPoly 0) k' =
            if j' = 2 then -(constPoly 1 k') else 0 := by
          intro j' k'
          rw [getD_opLeftD]
          have hd : polyDeriv ((opNeg [constPoly 0, constPoly 1]).getD j' (constPoly 0)) k' = 0 := by
            simp [polyDeriv, hnegD j' (k' + 1), constPoly]
          rw [hd, zero_add]
          cases j' with
          | zero => simp
          | succ m =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel, hnegD m k']
            cases m with
            | zero => simp
            | succ r =>
              cases r with
              | zero => simp
              | succ _ => simp
        have hLD_22 : ∀ j' k', (opLeftD [constPoly 1, monomPoly 2 1]).getD j' (constPoly 0) k' =
            if j' = 1 then polyAdd (constPoly 1) (monomPoly 1 2) k'
            else if j' = 2 then monomPoly 2 1 k'
            else 0 := by
          intro j' k'
          rw [getD_opLeftD]
          cases j' with
          | zero => simp [polyDeriv, constPoly]
          | succ m =>
            cases m with
            | zero =>
              simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.add_eq_zero_iff,
                one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, polyAdd, hdm2]
              ring
            | succ r =>
              cases r with
              | zero => simp [polyDeriv, constPoly]
              | succ _ => simp [polyDeriv, constPoly]
        rw [polyMul_congr (fun _ => rfl) (fun t => hnegD j t),
          polyMul_congr (fun _ => rfl) (fun t => hLD_negD j t), hLD_22 j k]
        cases j with
        | zero =>
          simp only [zero_ne_one, ↓reduceIte, OfNat.zero_ne_ofNat, List.getD_nil]
          have h0 : polyMul (polyAdd (constPoly 1) (monomPoly 1 2)) (fun _ => 0) k = 0 := by
            rw [polyMul_congr (fun _ => rfl) (fun t => show (0 : ℚ) = constPoly 0 t by simp [constPoly])]
            exact polyMul_zero_right _ _
          have h0' : polyMul (monomPoly 2 1) (fun _ => 0) k = 0 := by
            rw [polyMul_congr (fun _ => rfl) (fun t => show (0 : ℚ) = constPoly 0 t by simp [constPoly])]
            exact polyMul_zero_right _ _
          rw [h0, h0']; simp [constPoly]
        | succ m =>
          cases m with
          | zero =>
            simp only [↓reduceIte, Nat.reduceEqDiff, List.getD_nil]
            have h1 : polyMul (polyAdd (constPoly 1) (monomPoly 1 2)) (fun t => -constPoly 1 t) k =
                -(polyAdd (constPoly 1) (monomPoly 1 2) k) := by
              rw [polyMul_neg_right, polyMul_const_right, mul_one]
            have h2 : polyMul (monomPoly 2 1) (fun _ => 0) k = 0 := by
              rw [polyMul_congr (fun _ => rfl) (fun t => show (0 : ℚ) = constPoly 0 t by simp [constPoly])]
              exact polyMul_zero_right _ _
            rw [h1, h2]; simp [constPoly]
          | succ r =>
            cases r with
            | zero =>
              simp only [Nat.reduceEqDiff, ↓reduceIte, List.getD_nil]
              have h1 : polyMul (polyAdd (constPoly 1) (monomPoly 1 2)) (fun _ => 0) k = 0 := by
                rw [polyMul_congr (fun _ => rfl) (fun t => show (0 : ℚ) = constPoly 0 t by simp [constPoly])]
                exact polyMul_zero_right _ _
              have h2 : polyMul (monomPoly 2 1) (fun t => -constPoly 1 t) k = -(monomPoly 2 1 k) := by
                rw [polyMul_neg_right, polyMul_const_right, mul_one]
              rw [h1, h2]; simp [constPoly]
            | succ n =>
              simp only [show ¬ (n + 1 + 1 + 1 = 1) by omega, show ¬ (n + 1 + 1 + 1 = 2) by omega,
                ↓reduceIte, List.getD_nil]
              have h1 : polyMul (polyAdd (constPoly 1) (monomPoly 1 2)) (fun _ => 0) k = 0 := by
                rw [polyMul_congr (fun _ => rfl) (fun t => show (0 : ℚ) = constPoly 0 t by simp [constPoly])]
                exact polyMul_zero_right _ _
              have h2 : polyMul (monomPoly 2 1) (fun _ => 0) k = 0 := by
                rw [polyMul_congr (fun _ => rfl) (fun t => show (0 : ℚ) = constPoly 0 t by simp [constPoly])]
                exact polyMul_zero_right _ _
              rw [h1, h2]; simp [constPoly]
      · intro j k
        simp only [opMat2Mul]
        rw [getD_opAdd, opMul_one_entry_left, opMul_one_left, getD_opNeg]
        cases j with
        | zero =>
          simp only [List.getD_cons_zero, List.getD_nil]
          rw [polyMul_const_right, mul_one]; simp [constPoly]
        | succ _ =>
          simp [polyMul_zero_right, constPoly]
      · intro j k
        simp only [opMat2Mul]
        rw [getD_opAdd, opMul_one_entry_left, opMul_one_left]
        cases j with
        | zero =>
          simp only [opNeg, List.map_cons, List.getD_cons_zero]
          rw [polyMul_neg_right, polyMul_zero_right, neg_zero, zero_add]
        | succ m =>
          cases m with
          | zero =>
            simp only [opNeg, List.map_cons, List.getD_cons_succ, List.getD_cons_zero,
              List.getD_nil]
            rw [polyMul_neg_right, polyMul_const_right, mul_one]; simp [constPoly]
          | succ _ =>
            simp [opNeg, polyMul_zero_right, constPoly]
    · -- P_inv * P = I₂
      have hnegD_mul : ∀ Q j' k',
          (opMul (opNeg [constPoly 0, constPoly 1]) Q).getD j' (constPoly 0) k' =
            -((opLeftD Q).getD j' (constPoly 0) k') := by
        intro Q j' k'
        simp only [opNeg, List.map_cons, List.map_nil, opMul]
        rw [getD_opAdd, getD_opScale, getD_opAdd, getD_opScale]
        have h0 : polyMul (fun t => -constPoly 0 t) (Q.getD j' (constPoly 0)) k' = 0 := by
          rw [polyMul_congr (fun t => show -constPoly 0 t = constPoly 0 t by simp [constPoly]) (fun _ => rfl)]
          exact polyMul_zero_left _ _
        have h1 : polyMul (fun t => -constPoly 1 t) ((opLeftD Q).getD j' (constPoly 0)) k' =
            -((opLeftD Q).getD j' (constPoly 0) k') := by
          rw [polyMul_congr (fun t => show -constPoly 1 t = constPoly (-1) t by simp only [constPoly]; split_ifs <;> ring) (fun _ => rfl),
            polyMul_const_left]
          ring
        rw [h0, zero_add, h1]; simp [constPoly]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j k
        simp only [opMat2Mul]
        rw [getD_opAdd, opMul_one_left, hnegD_mul, getD_opLeftD]
        cases j with
        | zero =>
          simp only [List.getD_cons_zero, ↓reduceIte, add_zero, polyAdd]
          have hdm2 : polyDeriv (monomPoly 2 1) k = monomPoly 1 2 k := by
            simp only [polyDeriv, monomPoly]
            cases k with
            | zero => simp
            | succ r =>
              cases r with
              | zero => norm_num
              | succ _ => simp
          rw [hdm2]; ring
        | succ m =>
          cases m with
          | zero => simp [polyDeriv_zero, constPoly]
          | succ _ => simp [polyDeriv_zero, constPoly]
      · intro j k
        simp only [opMat2Mul]
        rw [getD_opAdd, opMul_one_left, hnegD_mul, getD_opLeftD]
        cases j with
        | zero => simp [polyDeriv, constPoly]
        | succ m =>
          cases m with
          | zero => simp [polyDeriv, constPoly]
          | succ _ => simp [polyDeriv, constPoly]
      · intro j k
        simp only [opMat2Mul]
        rw [getD_opAdd, opMul_two_left]
        simp only [opNeg, List.map_cons, List.map_nil]
        rw [opMul_one_entry_left]
        have hneg_mul : polyMul (fun t => -monomPoly 2 1 t)
            (([polyAdd (constPoly 1) (monomPoly 1 2), monomPoly 2 1] : List (ℕ → ℚ)).getD j (constPoly 0)) k =
            -polyMul (monomPoly 2 1)
              (([polyAdd (constPoly 1) (monomPoly 1 2), monomPoly 2 1] : List (ℕ → ℚ)).getD j (constPoly 0)) k := by
          have : ∀ f, polyMul (fun t => -monomPoly 2 1 t) f k = -polyMul (monomPoly 2 1) f k := by
            intro f
            rw [polyMul_congr (fun t => show -monomPoly 2 1 t = monomPoly 2 (-1) t by simp only [monomPoly]; split_ifs <;> ring) (fun _ => rfl),
              polyMul_monom_left, polyMul_monom_left]
            split_ifs <;> ring
          exact this _
        rw [hneg_mul]
        cases j with
        | zero =>
          simp only [List.getD_cons_zero, List.getD_nil]
          rw [polyMul_add_right, polyMul_const_right, mul_one, polyMul_const_left, one_mul]
          have hLD : (opLeftD [monomPoly 2 1]).getD 0 (constPoly 0) = monomPoly 1 2 := by
            funext t
            rw [getD_opLeftD]
            simp only [List.getD_cons_zero, ↓reduceIte, add_zero, polyDeriv, monomPoly]
            cases t with
            | zero => simp
            | succ r =>
              cases r with
              | zero => norm_num
              | succ _ => simp
          rw [hLD]; simp [constPoly]
        | succ m =>
          cases m with
          | zero =>
            simp only [List.getD_cons_succ, List.getD_cons_zero, List.getD_nil]
            rw [polyMul_zero_right, zero_add]
            have hLD : (opLeftD [monomPoly 2 1]).getD 1 (constPoly 0) = monomPoly 2 1 := by
              funext t
              rw [getD_opLeftD]
              simp [polyDeriv_zero]
            rw [hLD]; simp [constPoly]
          | succ n =>
            simp only [List.getD_cons_succ, List.getD_nil]
            have hLD : (opLeftD [monomPoly 2 1]).getD (n + 2) (constPoly 0) = constPoly 0 := by
              funext t
              rw [getD_opLeftD]
              simp [polyDeriv_zero, constPoly]
            rw [hLD, polyMul_zero_right, polyMul_zero_right]; simp [constPoly]
      · intro j k
        simp only [opMat2Mul]
        rw [getD_opAdd, opMul_two_left]
        simp only [opNeg, List.map_cons, List.map_nil]
        rw [opMul_one_entry_left]
        cases j with
        | zero =>
          simp only [List.getD_cons_zero]
          have hLD : (opLeftD [constPoly 1]).getD 0 (constPoly 0) = constPoly 0 := by
            funext t; rw [getD_opLeftD]; simp [polyDeriv, constPoly]
          rw [hLD, polyMul_zero_right, polyMul_zero_right, polyMul_const_left, one_mul]
          simp [constPoly]
        | succ m =>
          cases m with
          | zero =>
            simp only [List.getD_cons_succ, List.getD_cons_zero, List.getD_nil]
            have h1 : polyMul (fun t => -monomPoly 2 1 t) (constPoly 1) k = -monomPoly 2 1 k := by
              rw [polyMul_const_right, mul_one]
            have hLD : (opLeftD [constPoly 1]).getD 1 (constPoly 0) = constPoly 1 := by
              funext t; rw [getD_opLeftD]; simp [polyDeriv, constPoly]
            rw [h1, hLD, polyMul_zero_right, zero_add, polyMul_const_right, mul_one]
            simp [constPoly]
          | succ n =>
            simp only [List.getD_cons_succ, List.getD_nil]
            have hLD : (opLeftD [constPoly 1]).getD (n + 2) (constPoly 0) = constPoly 0 := by
              funext t; rw [getD_opLeftD]; simp [polyDeriv, constPoly]
            rw [hLD, polyMul_zero_right, polyMul_zero_right, polyMul_zero_right]
            simp [constPoly]
    · -- commDet2 P = [1 + 2t]
      intro j k
      unfold commDet2
      rw [getD_opAdd, getD_opNeg, commOpMul_two_one, commOpMul_two_one]
      cases j with
      | zero =>
        simp only [↓reduceIte, List.getD_cons_zero]
        rw [polyMul_const_right, mul_one, polyMul_zero_left]
        ring
      | succ m =>
        cases m with
        | zero =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            List.getD_cons_succ, List.getD_nil, constPoly]
          rw [polyMul_const_right, mul_one, polyMul_const_left, one_mul]
          simp
        | succ _ =>
          simp [constPoly]
    · -- 1 + 2t is not a unit in ℚ[t]
      rintro ⟨g, hg, hmul⟩
      have hgne : ∃ k, g k ≠ 0 := by
        by_contra h0
        push Not at h0
        have h1 := hmul 0
        rw [polyMul_congr (fun _ => rfl) (fun t => show _ = constPoly 0 t by rw [h0 t]; simp [constPoly]),
          polyMul_zero_right] at h1
        norm_num [constPoly] at h1
      rcases exists_poly_deg hg hgne with ⟨dg, hdg1, hdg2⟩
      have hf1 : polyAdd (constPoly 1) (monomPoly 1 2) 1 ≠ 0 := by
        norm_num [polyAdd, constPoly, monomPoly]
      have hf2 : ∀ k, 1 < k → polyAdd (constPoly 1) (monomPoly 1 2) k = 0 := by
        intro k hk
        simp [polyAdd, constPoly, monomPoly, show k ≠ 0 by omega, show k ≠ 1 by omega]
      have hdeg := (polyMul_deg hf1 hf2 hdg1 hdg2).2.1
      rw [hmul (1 + dg)] at hdeg
      have h0 : constPoly 1 (1 + dg) = 0 := by
        simp [constPoly]
      exact hdeg h0
  · -- (3c) Explicit non-unimodular Q with naive determinant 1
    dsimp only
    constructor
    · -- commDet2 Q = [1]
      intro j k
      unfold commDet2
      rw [getD_opAdd, getD_opNeg, commOpMul_two_one, commOpMul_two_one]
      cases j with
      | zero =>
        simp only [↓reduceIte, List.getD_cons_zero]
        rw [polyMul_const_right, mul_one, polyMul_zero_left]
        ring
      | succ m =>
        cases m with
        | zero =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            List.getD_cons_succ, List.getD_nil, constPoly]
          rw [polyMul_const_right, mul_one, polyMul_const_left, one_mul]
          simp
        | succ _ =>
          simp [constPoly]
    · -- Q has no polynomial operator inverse R
      rintro ⟨R11, R12, R21, R22, hR11, _, _, _, hId⟩
      have h11 := hId.1
      have h21 := hId.2.2.1
      -- From row 2, col 1: t² * R11 + R21 = 0, so R21 = -(t² * R11)
      have hR21 : ∀ j k, R21.getD j (constPoly 0) k =
          -polyMul (monomPoly 2 1) (R11.getD j (constPoly 0)) k := by
        intro j k
        have h := h21 j k
        simp only [opMat2Mul] at h
        rw [getD_opAdd, opMul_one_entry_left, opMul_one_left] at h
        have h0 : ([] : List (ℕ → ℚ)).getD j (constPoly 0) k = 0 := by simp [constPoly]
        rw [h0] at h
        linarith
      -- Substitute into row 1, col 1 at j = 0:
      -- (1 - 2t) * R11_0 = 1
      have hrow1 : ∀ k, polyMul (polyAdd (constPoly 1) (monomPoly 1 (-2)))
          (R11.getD 0 (constPoly 0)) k = constPoly 1 k := by
        intro k
        have h := h11 0 k
        simp only [opMat2Mul] at h
        rw [getD_opAdd, opMul_two_left, opMul_D_left, getD_opLeftD] at h
        simp only [↓reduceIte, add_zero, List.getD_cons_zero] at h
        rw [polyMul_const_left, one_mul,
          polyMul_congr (fun _ => rfl) (fun t => show (opLeftD R11).getD 0 (constPoly 0) t = polyDeriv (R11.getD 0 (constPoly 0)) t by rw [getD_opLeftD]; simp)] at h
        have hdR21 : polyDeriv (R21.getD 0 (constPoly 0)) k =
            -polyDeriv (polyMul (monomPoly 2 1) (R11.getD 0 (constPoly 0))) k := by
          simp only [polyDeriv, hR21 0 (k + 1)]; ring
        rw [hdR21, polyDeriv_monom2] at h
        rw [polyMul_add_left, polyMul_const_left, one_mul]
        have hm : polyMul (monomPoly 1 (-2)) (R11.getD 0 (constPoly 0)) k =
            -polyMul (monomPoly 1 2) (R11.getD 0 (constPoly 0)) k := by
          rw [polyMul_monom_left, polyMul_monom_left]
          split_ifs <;> ring
        rw [hm]
        linarith
      have hne : ∃ k, R11.getD 0 (constPoly 0) k ≠ 0 := by
        by_contra h0
        push Not at h0
        have h1 := hrow1 0
        rw [polyMul_congr (fun _ => rfl) (fun t => show _ = constPoly 0 t by rw [h0 t]; simp [constPoly]),
          polyMul_zero_right] at h1
        norm_num [constPoly] at h1
      rcases exists_poly_deg (opIsPoly_getD hR11 0) hne with ⟨d, hd1, hd2⟩
      have hf1 : polyAdd (constPoly 1) (monomPoly 1 (-2)) 1 ≠ 0 := by
        norm_num [polyAdd, constPoly, monomPoly]
      have hf2 : ∀ k, 1 < k → polyAdd (constPoly 1) (monomPoly 1 (-2)) k = 0 := by
        intro k hk
        simp [polyAdd, constPoly, monomPoly, show k ≠ 0 by omega, show k ≠ 1 by omega]
      have hdeg := (polyMul_deg hf1 hf2 hd1 hd2).2.1
      rw [hrow1 (1 + d)] at hdeg
      have h0 : constPoly 1 (1 + d) = 0 := by
        simp [constPoly]
      exact hdeg h0

/-! ## Part 4: All-orders non-integrability obstruction (`m = 1`) -/

private lemma part4_nonintegrability :
    (∀ a₀ : ℝ, a₀ ≠ 0 → a₀ * a₀ ≠ 0) ∧
    (∀ (a₀ h : (ℕ → Fin 3 → ℝ) → ℝ),
      (∀ p, a₀ p ≠ 0) →
      ¬ (∀ u v w : ℝ,
          HasDerivAt (fun u' => h (solCurve u' v w)) (-w * a₀ (solCurve u v w)) u ∧
          HasDerivAt (fun v' => h (solCurve u v' w)) (a₀ (solCurve u v w)) v ∧
          HasDerivAt (fun w' => h (solCurve u v w')) 0 w)) := by
  refine ⟨fun a₀ ha => mul_ne_zero ha ha, ?_⟩
  intro a₀ h ha₀ hderiv
  have hconst : ∀ u : ℝ, h (solCurve u 0 1) = h (solCurve u 0 0) := by
    intro u
    exact is_const_of_deriv_eq_zero
      (fun w => (hderiv u 0 w).2.2.differentiableAt)
      (fun w => (hderiv u 0 w).2.2.deriv) 1 0
  have hfn : (fun u' => h (solCurve u' 0 1)) = (fun u' => h (solCurve u' 0 0)) :=
    funext hconst
  have hd1 := (hderiv 0 0 1).1
  have hd0 := (hderiv 0 0 0).1
  rw [hfn] at hd1
  have heq : -(1 : ℝ) * a₀ (solCurve 0 0 1) = -(0 : ℝ) * a₀ (solCurve 0 0 0) :=
    hd1.unique hd0
  have hzero : a₀ (solCurve 0 0 1) = 0 := by linarith
  exact ha₀ (solCurve 0 0 1) hzero

/-! ## Part 5: Dynamic prolongation breakthrough (`m = 2`, `N = 1` vs `N = 0`) -/

private lemma part5_dynamic_breakthrough :
    (∀ a11 a12 a21 a22 : ℝ, a11 * a22 - a12 * a21 ≠ 0 →
      a11 * (a11 * a22 - a12 * a21) ≠ 0 ∨ a21 * (a11 * a22 - a12 * a21) ≠ 0) ∧
    (let h1 : ℝ → ℝ → ℝ → ℝ → ℝ := fun x1 _ x3 dx2 => x1 + x3 * dx2
     let h2 : ℝ → ℝ → ℝ → ℝ → ℝ := fun _ x2 _ _ => x2
     ∀ x1 x2 x3 dx2 : ℝ,
       HasDerivAt (fun t => h1 t x2 x3 dx2) 1 x1 ∧
       HasDerivAt (fun t => h1 x1 t x3 dx2) 0 x2 ∧
       HasDerivAt (fun t => h1 x1 x2 t dx2) dx2 x3 ∧
       HasDerivAt (fun t => h1 x1 x2 x3 t) x3 dx2 ∧
       HasDerivAt (fun t => h2 t x2 x3 dx2) 0 x1 ∧
       HasDerivAt (fun t => h2 x1 t x3 dx2) 1 x2 ∧
       HasDerivAt (fun t => h2 x1 x2 t dx2) 0 x3 ∧
       HasDerivAt (fun t => h2 x1 x2 x3 t) 0 dx2) := by
  constructor
  · intro a11 a12 a21 a22 hdet
    by_cases h1 : a11 = 0
    · right
      have h21 : a21 ≠ 0 := by
        intro h2
        apply hdet
        rw [h1, h2]
        ring
      exact mul_ne_zero h21 hdet
    · left
      exact mul_ne_zero h1 hdet
  · dsimp only
    intro x1 x2 x3 dx2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hasDerivAt_id x1).add_const (x3 * dx2)
    · exact hasDerivAt_const x2 (x1 + x3 * dx2)
    · have h := (hasDerivAt_id x3).mul_const dx2
      rw [one_mul] at h
      exact h.const_add x1
    · have h := (hasDerivAt_id dx2).const_mul x3
      rw [mul_one] at h
      exact h.const_add x1
    · exact hasDerivAt_const x1 x2
    · exact hasDerivAt_id x2
    · exact hasDerivAt_const x3 x2
    · exact hasDerivAt_const dx2 x2

end OMA.P_mo_180458

theorem OMA.solution : type_of% @OMA.S_mo_180458.main :=
  ⟨OMA.P_mo_180458.part1_cartan_and_system,
   OMA.P_mo_180458.part2_unimodular_m1,
   OMA.P_mo_180458.part3_m2_unimodular_and_det,
   OMA.P_mo_180458.part4_nonintegrability,
   OMA.P_mo_180458.part5_dynamic_breakthrough⟩
