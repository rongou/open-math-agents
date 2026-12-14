import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1

/-! # Perturbed conic square core with `2a - 1` independent normal lines

Perturbing a single entry `y (0, inr 0) (some 1) := 1` of the `LastSliceTwo` conic construction
yields `2a - 1` marked points with pairwise non-collinear row factors and linearly independent
normal lines for every `a ≥ 4`.
-/

namespace OMA.PerturbedConicH3

/-- A real lacunary polynomial with strictly increasing exponents that vanishes at
`n` strictly increasing positive real numbers must have all coefficients zero. -/
lemma lacunary_real_zero :
    ∀ (n : ℕ) (d : Fin n → ℕ) (_hd : StrictMono d)
      (xs : Fin n → ℝ) (_hxs : StrictMono xs) (_hpos : ∀ i, 0 < xs i)
      (c : Fin n → ℝ),
      (∀ i : Fin n, (∑ j : Fin n, c j * (xs i) ^ (d j)) = 0) →
      c = 0
  | 0, _, _, _, _, _, _, _ => by
      funext j; exact j.elim0
  | n + 1, d, hd, xs, hxs, hpos, c, hvan => by
      let f : ℝ → ℝ := fun t => ∑ j : Fin (n + 1), c j * t ^ (d j - d 0)
      have hf_zero : ∀ i : Fin (n + 1), f (xs i) = 0 := by
        intro i
        have hmul : (xs i) ^ (d 0) * f (xs i) = 0 := by
          dsimp only [f]
          rw [Finset.mul_sum]
          have hterm : ∀ j : Fin (n + 1),
              (xs i) ^ (d 0) * (c j * (xs i) ^ (d j - d 0)) = c j * (xs i) ^ (d j) := by
            intro j
            have hle : d 0 ≤ d j := hd.monotone (Fin.zero_le j)
            rw [show (xs i) ^ (d 0) * (c j * (xs i) ^ (d j - d 0)) =
              c j * ((xs i) ^ (d 0) * (xs i) ^ (d j - d 0)) by ring, ← pow_add,
              Nat.add_sub_of_le hle]
          simp_rw [hterm]
          exact hvan i
        exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ (ne_of_gt (hpos i)))
      let df : ℝ → ℝ := fun t =>
        ∑ k : Fin n, ((d k.succ - d 0 : ℕ) : ℝ) * c k.succ * t ^ (d k.succ - d 0 - 1)
      have hderiv : ∀ t : ℝ, HasDerivAt f (df t) t := by
        intro t
        have hsum : HasDerivAt f
            (∑ j : Fin (n + 1), c j * (((d j - d 0 : ℕ) : ℝ) * t ^ (d j - d 0 - 1))) t := by
          dsimp only [f]
          simpa using HasDerivAt.fun_sum (u := Finset.univ)
            (fun j _ => (hasDerivAt_pow (d j - d 0) t).const_mul (c j))
        have hEq : (∑ j : Fin (n + 1), c j * (((d j - d 0 : ℕ) : ℝ) * t ^ (d j - d 0 - 1))) = df t := by
          rw [Fin.sum_univ_succ]
          grind
        grind
      have hrolle : ∀ i : Fin n, ∃ y : ℝ, xs i.castSucc < y ∧ y < xs i.succ ∧ df y = 0 := by
        intro i
        have hlt : xs i.castSucc < xs i.succ := hxs Fin.castSucc_lt_succ
        have hcont : ContinuousOn f (Set.Icc (xs i.castSucc) (xs i.succ)) :=
          (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
        have hd_open : ∀ t ∈ Set.Ioo (xs i.castSucc) (xs i.succ), HasDerivAt f (df t) t :=
          fun t _ => hderiv t
        obtain ⟨y, hy_mem, hy_zero⟩ :=
          exists_hasDerivAt_eq_zero hlt hcont ((hf_zero i.castSucc).trans (hf_zero i.succ).symm) hd_open
        grind
      choose ys hys_lo hys_hi hys_zero using hrolle
      let d' : Fin n → ℕ := fun k => d k.succ - d 0 - 1
      have hd' : StrictMono d' := by
        intro a b hab
        dsimp only [d']
        have h0a : d 0 < d a.succ := hd (Fin.succ_pos a)
        have hab' : d a.succ < d b.succ := hd (Fin.succ_lt_succ_iff.mpr hab)
        omega
      have hys_mono : StrictMono ys := by
        intro a b hab
        have hle : xs a.succ ≤ xs b.castSucc :=
          hxs.monotone (Fin.succ_le_castSucc_iff.mpr hab)
        grind
      have hys_pos : ∀ i : Fin n, 0 < ys i := fun i => lt_trans (hpos i.castSucc) (hys_lo i)
      let c' : Fin n → ℝ := fun k => ((d k.succ - d 0 : ℕ) : ℝ) * c k.succ
      have hc' : c' = 0 := lacunary_real_zero n d' hd' ys hys_mono hys_pos c' hys_zero
      have hsucc : ∀ k : Fin n, c k.succ = 0 := by
        intro k
        have hk := congrFun hc' k
        dsimp only [c', Pi.zero_apply] at hk
        have hpos_d : (0 : ℝ) < ((d k.succ - d 0 : ℕ) : ℝ) := by aesop
        grind
      have hc0 : c 0 = 0 := by
        have h0 := hf_zero 0
        dsimp only [f] at h0
        rw [Fin.sum_univ_succ] at h0
        simp only [Nat.sub_self, pow_zero, mul_one, hsucc, zero_mul, Finset.sum_const_zero,
          add_zero] at h0
        omega
      funext j
      refine Fin.cases hc0 hsucc j

/-- Column-space version over `ℂ` for any real generalized Vandermonde matrix with
strictly increasing exponents and strictly increasing positive real nodes. -/
lemma lacunary_complex_col_zero {n : ℕ} (d : Fin n → ℕ) (hd : StrictMono d)
    (xs : Fin n → ℝ) (hxs : StrictMono xs) (hpos : ∀ i, 0 < xs i)
    (q : Fin n → ℂ)
    (hvan : ∀ r : Fin n, (∑ k : Fin n, q k * (xs k : ℂ) ^ (d r)) = 0) :
    q = 0 := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun r k => (xs k) ^ (d r))
  have hker : LinearMap.ker (Matrix.mulVecLin M.transpose) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    apply lacunary_real_zero n d hd xs hxs hpos c
    intro i
    have hi := congrFun hc i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.of_apply, M, Pi.zero_apply] at hi
    grind
  have hdet_t : M.transpose.det ≠ 0 := by
    intro h0
    have hnot : ¬ LinearMap.ker (Matrix.mulVecLin M.transpose) = ⊥ := by
      intro hbot
      have hinj : Function.Injective (Matrix.mulVecLin M.transpose) :=
        LinearMap.ker_eq_bot.mp hbot
      have hunit : IsUnit M.transpose := Matrix.mulVec_injective_iff_isUnit.mp hinj
      exact (Matrix.isUnit_iff_isUnit_det M.transpose).mp hunit |>.ne_zero h0
    grind
  have hdet : M.det ≠ 0 := by simp_all
  let MC : Matrix (Fin n) (Fin n) ℂ := Complex.ofRealHom.mapMatrix M
  have hdetC : MC.det ≠ 0 := by
    dsimp only [MC]
    rw [← RingHom.map_det Complex.ofRealHom M]
    exact Complex.ofReal_ne_zero.mpr hdet
  have hmul : MC.mulVec q = 0 := by
    funext r
    simp only [Matrix.mulVec, dotProduct, MC, M, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_pow, Pi.zero_apply]
    simpa only [mul_comm] using hvan r
  have hunitC : IsUnit MC := (Matrix.isUnit_iff_isUnit_det MC).mpr (isUnit_iff_ne_zero.mpr hdetC)
  have hinjC : Function.Injective MC.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hunitC
  exact hinjC (hmul.trans (Matrix.mulVec_zero MC).symm)

section Model

abbrev B (A : ℕ) : ℕ := A + 2
abbrev Row (A : ℕ) := Fin 3 ⊕ Fin A
abbrev Col (A : ℕ) := Option (Fin (B A))
abbrev Pts (A : ℕ) := Fin (B A) × (Fin 2 ⊕ Fin A)
abbrev Marks (A : ℕ) := Fin (B A) ⊕ Fin (B A) ⊕ Unit

def zeroB (A : ℕ) : Fin (B A) := ⟨0, by unfold B; omega⟩
def oneB (A : ℕ) : Fin (B A) := ⟨1, by unfold B; omega⟩
def zeroA {A : ℕ} (hA : 1 ≤ A) : Fin A := ⟨0, by omega⟩

def lam (A : ℕ) : Fin 2 ⊕ Fin A → ℂ :=
  Sum.elim (fun v => if v = 0 then 1 else 0) (fun _ => 2)

def xVec (A : ℕ) (p : Pts A) : Row A → ℂ :=
  match p.2 with
  | .inl v => Sum.elim (if v = 0 then ![1, (p.1.val : ℂ), (p.1.val : ℂ) ^ 2] else ![0, 1, 2 * (p.1.val : ℂ)]) 0
  | .inr l => Sum.elim ![0, 0, -((p.1.val : ℂ) ^ (l.val + 3))] (fun u => if u = l then 1 else 0)

def yVec {A : ℕ} (hA : 1 ≤ A) (p : Pts A) : Col A → ℂ
  | none => lam A p.2
  | some j =>
      if j = p.1 then 1
      else if p = (zeroB A, .inr (zeroA hA)) ∧ j = oneB A then 1
      else 0

def labelEmb {A : ℕ} (hA : 1 ≤ A) : Marks A ↪ Pts A where
  toFun
    | .inl i => (i, .inl 0)
    | .inr (.inl i) => (i, .inl 1)
    | .inr (.inr ()) => (zeroB A, .inr (zeroA hA))
  inj' := by
    rintro (i | i | u) (j | j | v) h
    · grind
    · grind
    · grind
    · grind
    · grind
    · grind
    · grind
    · grind
    · cases u; cases v; rfl

lemma second_action_std {A : ℕ} (hA : 1 ≤ A) (p : Pts A)
    (hp : p ≠ (zeroB A, .inr (zeroA hA))) (w : Col A → ℂ) :
    (∑ k, yVec hA p k * w k) = lam A p.2 * w none + w (some p.1) := by
  rw [Fintype.sum_option]
  simp only [yVec, hp, false_and, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

lemma second_action_star {A : ℕ} (hA : 1 ≤ A) (w : Col A → ℂ) :
    (∑ k, yVec hA (zeroB A, .inr (zeroA hA)) k * w k) =
      2 * w none + w (some (zeroB A)) + w (some (oneB A)) := by
  rw [Fintype.sum_option]
  have hne : oneB A ≠ zeroB A := by
    intro h; have := congrArg Fin.val h; simp [oneB, zeroB] at this
  have hsum : (∑ j : Fin (B A), yVec hA (zeroB A, .inr (zeroA hA)) (some j) * w (some j)) =
      w (some (zeroB A)) + w (some (oneB A)) := by
    have hsplit : ∀ j : Fin (B A),
        yVec hA (zeroB A, .inr (zeroA hA)) (some j) * w (some j) =
          (if j = zeroB A then w (some j) else 0) + (if j = oneB A then w (some j) else 0) := by
      intro j
      dsimp only [yVec]
      by_cases h0 : j = zeroB A
      · subst h0; simp [hne.symm]
      · grind
    simp_rw [hsplit]
    simp [Finset.sum_add_distrib]
  rw [hsum]
  simp only [yVec, lam, Sum.elim_inr]
  ring

lemma product_action_std {A : ℕ} (hA : 1 ≤ A) (p : Pts A)
    (hp : p ≠ (zeroB A, .inr (zeroA hA))) (H : Row A × Col A → ℂ) :
    (∑ ij, (xVec A p ij.1 * yVec hA p ij.2) * H ij) =
      ∑ u, xVec A p u * (lam A p.2 * H (u, none) + H (u, some p.1)) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  rw [← second_action_std hA p hp (fun k => H (u, k)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma product_action_star {A : ℕ} (hA : 1 ≤ A) (H : Row A × Col A → ℂ) :
    (∑ ij, (xVec A (zeroB A, .inr (zeroA hA)) ij.1 *
        yVec hA (zeroB A, .inr (zeroA hA)) ij.2) * H ij) =
      2 * H (.inr (zeroA hA), none) + H (.inr (zeroA hA), some (zeroB A)) +
        H (.inr (zeroA hA), some (oneB A)) := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ u : Row A,
      (∑ k, (xVec A (zeroB A, .inr (zeroA hA)) u *
          yVec hA (zeroB A, .inr (zeroA hA)) k) * H (u, k)) =
        xVec A (zeroB A, .inr (zeroA hA)) u *
          (2 * H (u, none) + H (u, some (zeroB A)) + H (u, some (oneB A))) := by
    intro u
    rw [← second_action_star hA (fun k => H (u, k)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp_rw [hinner]
  rw [Fintype.sum_sum_type]
  have hleft : (∑ k : Fin 3, xVec A (zeroB A, .inr (zeroA hA)) (.inl k) *
      (2 * H (.inl k, none) + H (.inl k, some (zeroB A)) + H (.inl k, some (oneB A)))) = 0 := by
    simp [Fin.sum_univ_three, xVec, zeroB]
  have hright : (∑ u : Fin A, xVec A (zeroB A, .inr (zeroA hA)) (.inr u) *
      (2 * H (.inr u, none) + H (.inr u, some (zeroB A)) + H (.inr u, some (oneB A)))) =
      2 * H (.inr (zeroA hA), none) + H (.inr (zeroA hA), some (zeroB A)) +
        H (.inr (zeroA hA), some (oneB A)) := by
    simp [xVec, ite_mul]
  rw [hleft, zero_add, hright]

lemma first_action {A : ℕ} (j : Fin (B A)) (w : Row A → ℂ) :
    (∑ u, xVec A (j, .inl 0) u * w u) =
      w (.inl 0) + (j.val : ℂ) * w (.inl 1) + (j.val : ℂ) ^ 2 * w (.inl 2) := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_three, xVec, Matrix.cons_val_two]

lemma slope_action {A : ℕ} (j : Fin (B A)) (w : Row A → ℂ) :
    (∑ u, xVec A (j, .inl 1) u * w u) =
      w (.inl 1) + 2 * (j.val : ℂ) * w (.inl 2) := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_three, xVec, Matrix.cons_val_two]

lemma extra_action {A : ℕ} (j : Fin (B A)) (l : Fin A) (w : Row A → ℂ) :
    (∑ u, xVec A (j, .inr l) u * w u) =
      w (.inr l) - (j.val : ℂ) ^ (l.val + 3) * w (.inl 2) := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_three, xVec, Matrix.cons_val_two, ite_mul,
    Finset.sum_ite_eq']
  ring

lemma anchor_eq {A : ℕ} (hA : 1 ≤ A) (H : Row A × Col A → ℂ)
    (prod : ∀ p, ∑ ij, (xVec A p ij.1 * yVec hA p ij.2) * H ij = 0) (j : Fin (B A)) :
    (H (.inl 0, none) + H (.inl 0, some j)) +
      (j.val : ℂ) * (H (.inl 1, none) + H (.inl 1, some j)) +
      (j.val : ℂ) ^ 2 * (H (.inl 2, none) + H (.inl 2, some j)) = 0 := by
  have hp : (j, (.inl 0 : Fin 2 ⊕ Fin A)) ≠ (zeroB A, .inr (zeroA hA)) := by simp
  apply (first_action j (fun u => H (u, none) + H (u, some j))).symm.trans
  simpa only [lam, Sum.elim_inl, if_true, one_mul] using
    (product_action_std hA (j, .inl 0) hp H).symm.trans (prod (j, .inl 0))

lemma slope_eq {A : ℕ} (hA : 1 ≤ A) (H : Row A × Col A → ℂ)
    (prod : ∀ p, ∑ ij, (xVec A p ij.1 * yVec hA p ij.2) * H ij = 0) (j : Fin (B A)) :
    H (.inl 1, some j) + 2 * (j.val : ℂ) * H (.inl 2, some j) = 0 := by
  have hp : (j, (.inl 1 : Fin 2 ⊕ Fin A)) ≠ (zeroB A, .inr (zeroA hA)) := by simp
  apply (slope_action j (fun u => H (u, some j))).symm.trans
  simpa [lam] using (product_action_std hA (j, .inl 1) hp H).symm.trans (prod (j, .inl 1))

lemma extra_eq {A : ℕ} (hA : 1 ≤ A) (H : Row A × Col A → ℂ)
    (prod : ∀ p, ∑ ij, (xVec A p ij.1 * yVec hA p ij.2) * H ij = 0)
    (j : Fin (B A)) (l : Fin A) (hne : ¬(j = zeroB A ∧ l = zeroA hA)) :
    (2 * H (.inr l, none) + H (.inr l, some j)) -
      (j.val : ℂ) ^ (l.val + 3) * (2 * H (.inl 2, none) + H (.inl 2, some j)) = 0 := by
  have hp : (j, (.inr l : Fin 2 ⊕ Fin A)) ≠ (zeroB A, .inr (zeroA hA)) := by grind
  apply (extra_action j l (fun u => 2 * H (u, none) + H (u, some j))).symm.trans
  simpa only [lam, Sum.elim_inr] using
    (product_action_std hA (j, .inr l) hp H).symm.trans (prod (j, .inr l))

lemma extra00_eq {A : ℕ} (hA : 1 ≤ A) (H : Row A × Col A → ℂ)
    (prod : ∀ p, ∑ ij, (xVec A p ij.1 * yVec hA p ij.2) * H ij = 0) :
    2 * H (.inr (zeroA hA), none) + H (.inr (zeroA hA), some (zeroB A)) +
      H (.inr (zeroA hA), some (oneB A)) = 0 :=
  (product_action_star hA H).symm.trans (prod (zeroB A, .inr (zeroA hA)))

lemma zero_of_none_and_two {A : ℕ} (hA : 1 ≤ A) (H : Row A × Col A → ℂ)
    (prod : ∀ p, ∑ ij, (xVec A p ij.1 * yVec hA p ij.2) * H ij = 0)
    (hnone : ∀ u, H (u, none) = 0) (htwo : ∀ j, H (.inl 2, some j) = 0) :
    H = 0 := by
  have h1 (j : Fin (B A)) : H (.inl 1, some j) = 0 := by
    have hs := slope_eq hA H prod j
    grind
  have h0 (j : Fin (B A)) : H (.inl 0, some j) = 0 := by
    have ha := anchor_eq hA H prod j
    grind
  have hne10 : oneB A ≠ zeroB A := by
    intro h; have := congrArg Fin.val h; simp [oneB, zeroB] at this
  have hrinr (j : Fin (B A)) (l : Fin A) (hne : ¬(j = zeroB A ∧ l = zeroA hA)) :
      H (.inr l, some j) = 0 := by
    have he := extra_eq hA H prod j l hne
    rw [hnone (.inr l), hnone (.inl 2), htwo j] at he
    linear_combination he
  have h00 : H (.inr (zeroA hA), some (zeroB A)) = 0 := by
    have he := extra00_eq hA H prod
    grind
  funext ⟨u, k⟩
  cases k with
  | none => exact hnone u
  | some j =>
      rcases u with r | l
      · fin_cases r
        · exact h0 j
        · exact h1 j
        · exact htwo j
      · by_cases hjl : j = zeroB A ∧ l = zeroA hA
        · aesop
        · exact hrinr j l hjl

lemma formula_inl0 {A : ℕ} (hA : 1 ≤ A) (i : Fin (B A)) (H : Row A × Col A → ℂ)
    (prod : ∀ p, ∑ ij, (xVec A p ij.1 * yVec hA p ij.2) * H ij = 0)
    (row : ∀ u, ∑ k, yVec hA (i, .inl 0) k * H (u, k) = 0)
    (col : ∀ k, ∑ u, xVec A (i, .inl 0) u * H (u, k) = 0) :
    let s := H (.inl 2, none)
    (∀ j, H (.inl 2, some j) = if i = j then -s else s) ∧ (s = 0 → H = 0) := by
  intro s
  let I : ℂ := i.val
  have hp : (i, (.inl 0 : Fin 2 ⊕ Fin A)) ≠ (zeroB A, .inr (zeroA hA)) := by simp
  have selected (u : Row A) : H (u, none) + H (u, some i) = 0 := by
    have h := (second_action_std hA (i, .inl 0) hp (fun k => H (u, k))).symm.trans (row u)
    simpa only [lam, Sum.elim_inl, if_true, one_mul] using h
  have Xarm (k : Col A) : H (.inl 0, k) + I * H (.inl 1, k) + I ^ 2 * H (.inl 2, k) = 0 :=
    (first_action i (fun u => H (u, k))).symm.trans (col k)
  have lastSlope : H (.inl 1, none) + 2 * I * s = 0 := by
    linear_combination selected (.inl 1) + 2 * I * selected (.inl 2) - slope_eq hA H prod i
  have last₁ : H (.inl 1, none) = -2 * I * s := by grind
  have last₀ : H (.inl 0, none) = I ^ 2 * s := by grind
  have old₁ (j : Fin (B A)) : H (.inl 1, some j) = -2 * (j.val : ℂ) * H (.inl 2, some j) := by
    linear_combination slope_eq hA H prod j
  have old₀ (j : Fin (B A)) : H (.inl 0, some j) = (j.val : ℂ) ^ 2 * H (.inl 2, some j) -
      (H (.inl 0, none) + (j.val : ℂ) * H (.inl 1, none) + (j.val : ℂ) ^ 2 * s) := by
    linear_combination anchor_eq hA H prod j - (j.val : ℂ) * slope_eq hA H prod j
  have signs (j : Fin (B A)) : H (.inl 2, some j) = if i = j then -s else s := by
    by_cases h : i = j
    · grind
    · rw [if_neg h]
      have diff : (j.val : ℂ) ≠ I := by
        intro eq; apply h; apply Fin.ext; dsimp only [I] at eq; exact_mod_cast eq.symm
      have fact : ((j.val : ℂ) - I) ^ 2 * (s - H (.inl 2, some j)) = 0 := by grind
      exact (sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_left
        (pow_ne_zero _ (sub_ne_zero.mpr diff)))).symm
  refine ⟨signs, fun hs => ?_⟩
  apply zero_of_none_and_two hA H prod
  · intro u
    rcases u with r | l
    · fin_cases r
      · grind
      · grind
      · exact hs
    · by_cases hil : i = zeroB A ∧ l = zeroA hA
      · rcases hil with ⟨rfl, rfl⟩
        have hne10 : oneB A ≠ zeroB A := by
          intro h; have := congrArg Fin.val h; simp [oneB, zeroB] at this
        have hsel := selected (.inr (zeroA hA))
        have he1 := extra_eq hA H prod (oneB A) (zeroA hA) (fun h => hne10 h.1)
        have he0 := extra00_eq hA H prod
        have hs1 : H (.inl 2, some (oneB A)) = 0 := by grind
        have hs' : H (.inl 2, none) = 0 := hs
        rw [hs', hs1] at he1
        linear_combination he1 - he0 + hsel
      · have he := extra_eq hA H prod i l hil
        have hsel_l := selected (.inr l)
        have hsel_2 := selected (.inl 2)
        have hs' : H (.inl 2, none) = 0 := hs
        rw [hs'] at he hsel_2
        linear_combination he - hsel_l + (i.val : ℂ) ^ (l.val + 3) * hsel_2
  · grind

lemma formula_inl1_ne {A : ℕ} (hA : 1 ≤ A) (i : Fin (B A)) (hi : i ≠ zeroB A)
    (H : Row A × Col A → ℂ)
    (prod : ∀ p, ∑ ij, (xVec A p ij.1 * yVec hA p ij.2) * H ij = 0)
    (row : ∀ u, ∑ k, yVec hA (i, .inl 1) k * H (u, k) = 0)
    (col : ∀ k, ∑ u, xVec A (i, .inl 1) u * H (u, k) = 0) :
    let q := H (.inl 2, none)
    (∀ j, H (.inl 2, some j) = 0) ∧
    (H (.inl 1, none) = -2 * (i.val : ℂ) * q) ∧
    (H (.inl 2, none) = q) ∧
    (∀ l : Fin A, H (.inr l, none) = (i.val : ℂ) ^ (l.val + 3) * q) ∧
    (q = 0 → H = 0) := by
  intro q
  let I : ℂ := i.val
  have hp : (i, (.inl 1 : Fin 2 ⊕ Fin A)) ≠ (zeroB A, .inr (zeroA hA)) := by simp
  have selected (u : Row A) : H (u, some i) = 0 := by
    have h := (second_action_std hA (i, .inl 1) hp (fun k => H (u, k))).symm.trans (row u)
    simpa [lam] using h
  have Darm (k : Col A) : H (.inl 1, k) + 2 * I * H (.inl 2, k) = 0 :=
    (slope_action i (fun u => H (u, k))).symm.trans (col k)
  have last₁ : H (.inl 1, none) = -2 * I * q := by grind
  have last₀ : H (.inl 0, none) = I ^ 2 * q := by
    have ha := anchor_eq hA H prod i
    grind
  have signs (j : Fin (B A)) : H (.inl 2, some j) = 0 := by
    by_cases h : i = j
    · grind
    · have diff : (j.val : ℂ) ≠ I := by
        intro eq; apply h; apply Fin.ext; dsimp only [I] at eq; exact_mod_cast eq.symm
      have fact : (2 * (I - (j.val : ℂ))) * H (.inl 2, some j) = 0 := by
        linear_combination Darm (some j) - slope_eq hA H prod j
      exact (mul_eq_zero.mp fact).resolve_left
        (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (Ne.symm diff)))
  have lastExtra (l : Fin A) : H (.inr l, none) = I ^ (l.val + 3) * q := by
    have he := extra_eq hA H prod i l (fun h => hi h.1)
    grind
  refine ⟨signs, last₁, rfl, lastExtra, fun hq => ?_⟩
  apply zero_of_none_and_two hA H prod _ signs
  intro u
  rcases u with r | l
  · fin_cases r
    · change H (.inl (0 : Fin 3), none) = 0; rw [last₀, hq, mul_zero]
    · change H (.inl (1 : Fin 3), none) = 0; rw [last₁, hq, mul_zero]
    · exact hq
  · rw [lastExtra l, hq, mul_zero]

lemma formula_inl1_zero {A : ℕ} (hA : 1 ≤ A) (H : Row A × Col A → ℂ)
    (prod : ∀ p, ∑ ij, (xVec A p ij.1 * yVec hA p ij.2) * H ij = 0)
    (row : ∀ u, ∑ k, yVec hA (zeroB A, .inl 1) k * H (u, k) = 0)
    (col : ∀ k, ∑ u, xVec A (zeroB A, .inl 1) u * H (u, k) = 0) :
    let q0 := H (.inr (zeroA hA), none)
    (∀ j, H (.inl 2, some j) = 0) ∧
    (∀ u : Row A, H (u, none) = if u = .inr (zeroA hA) then q0 else 0) ∧
    (q0 = 0 → H = 0) := by
  intro q0
  have hp : (zeroB A, (.inl 1 : Fin 2 ⊕ Fin A)) ≠ (zeroB A, .inr (zeroA hA)) := by simp
  have selected (u : Row A) : H (u, some (zeroB A)) = 0 := by
    have h := (second_action_std hA (zeroB A, .inl 1) hp (fun k => H (u, k))).symm.trans (row u)
    simpa [lam] using h
  have Darm (k : Col A) : H (.inl 1, k) = 0 := by
    have h := (slope_action (zeroB A) (fun u => H (u, k))).symm.trans (col k)
    simpa [zeroB] using h
  have signs (j : Fin (B A)) : H (.inl 2, some j) = 0 := by
    by_cases h : j = zeroB A
    · grind
    · have hne : (j.val : ℂ) ≠ 0 := by
        intro eq; apply h; apply Fin.ext
        have : j.val = 0 := by exact_mod_cast eq
        simpa [zeroB] using this
      have hs := slope_eq hA H prod j
      rw [Darm (some j), zero_add] at hs
      exact (mul_eq_zero.mp hs).resolve_left (mul_ne_zero (by norm_num) hne)
  have h2none : H (.inl 2, none) = 0 := by
    have hne10 : oneB A ≠ zeroB A := by
      intro h; have := congrArg Fin.val h; simp [oneB, zeroB] at this
    have he1 := extra_eq hA H prod (oneB A) (zeroA hA) (fun h => hne10 h.1)
    have he0 := extra00_eq hA H prod
    rw [selected (.inr (zeroA hA))] at he0
    rw [signs (oneB A)] at he1
    have h1v : ((oneB A).val : ℂ) = 1 := by simp [oneB]
    rw [h1v, one_pow, one_mul, add_zero] at he1
    grind
  have h0none : H (.inl 0, none) = 0 := by
    have ha := anchor_eq hA H prod (zeroB A)
    grind
  have hnone (u : Row A) : H (u, none) = if u = .inr (zeroA hA) then q0 else 0 := by
    rcases u with r | l
    · fin_cases r
      · simp [h0none]
      · simp [Darm none]
      · simp [h2none]
    · by_cases hl : l = zeroA hA
      · subst hl; simp [q0]
      · rw [if_neg (by intro h; exact hl (Sum.inr.inj h))]
        have he := extra_eq hA H prod (zeroB A) l (fun h => hl h.2)
        rw [selected (.inr l), h2none, signs (zeroB A)] at he
        linear_combination he / 2
  refine ⟨signs, hnone, fun hq => ?_⟩
  apply zero_of_none_and_two hA H prod _ signs
  intro u; rw [hnone u, hq, ite_self]

lemma formula_star {A : ℕ} (hA : 1 ≤ A) (H : Row A × Col A → ℂ)
    (prod : ∀ p, ∑ ij, (xVec A p ij.1 * yVec hA p ij.2) * H ij = 0)
    (row : ∀ u, ∑ k, yVec hA (zeroB A, .inr (zeroA hA)) k * H (u, k) = 0)
    (col : ∀ k, ∑ u, xVec A (zeroB A, .inr (zeroA hA)) u * H (u, k) = 0) :
    let c := H (.inl 0, none)
    (∀ j, H (.inl 2, some j) = 0) ∧
    (∀ u : Row A, H (u, none) = if u = .inl 0 then c else 0) ∧
    (c = 0 → H = 0) := by
  intro c
  have hne10 : oneB A ≠ zeroB A := by
    intro h; have := congrArg Fin.val h; simp [oneB, zeroB] at this
  have hrow (u : Row A) :
      2 * H (u, none) + H (u, some (zeroB A)) + H (u, some (oneB A)) = 0 :=
    (second_action_star hA (fun k => H (u, k))).symm.trans (row u)
  have hcol (k : Col A) : H (.inr (zeroA hA), k) = 0 := by
    have h := (extra_action (zeroB A) (zeroA hA) (fun u => H (u, k))).symm.trans (col k)
    simpa [zeroB] using h
  have h2ne (j : Fin (B A)) (hj : j ≠ zeroB A) : H (.inl 2, some j) = -2 * H (.inl 2, none) := by
    have he := extra_eq hA H prod j (zeroA hA) (fun h => hj h.1)
    rw [hcol none, hcol (some j)] at he
    have hj_ne : (j.val : ℂ) ≠ 0 := by aesop
    have hfact : (j.val : ℂ) ^ ((zeroA hA).val + 3) * (2 * H (.inl 2, none) + H (.inl 2, some j)) = 0 := by grind
    have hsum := (mul_eq_zero.mp hfact).resolve_left (pow_ne_zero _ hj_ne)
    grind
  have h1_0 : H (.inl 1, some (zeroB A)) = 0 := by
    have hs := slope_eq hA H prod (zeroB A)
    grind
  have h0v : ((zeroB A).val : ℂ) = 0 := by simp [zeroB]
  have h1v : ((oneB A).val : ℂ) = 1 := by simp [oneB]
  have h1_1 : H (.inl 1, some (oneB A)) = 4 * H (.inl 2, none) := by
    have hs := slope_eq hA H prod (oneB A)
    grind
  have h1_none : H (.inl 1, none) = -2 * H (.inl 2, none) := by grind
  have h0_0 : H (.inl 0, some (zeroB A)) = -H (.inl 0, none) := by
    have ha := anchor_eq hA H prod (zeroB A)
    grind
  have h0_1 : H (.inl 0, some (oneB A)) = -H (.inl 0, none) - H (.inl 2, none) := by
    have ha := anchor_eq hA H prod (oneB A)
    grind
  have h2_none : H (.inl 2, none) = 0 := by grind
  have signs (j : Fin (B A)) : H (.inl 2, some j) = 0 := by grind
  have hnone (u : Row A) : H (u, none) = if u = .inl 0 then c else 0 := by
    rcases u with r | l
    · fin_cases r
      · simp [c]
      · simp [h1_none, h2_none]
      · simp [h2_none]
    · rw [if_neg (by intro h; exact Sum.inr_ne_inl h)]
      by_cases hl : l = zeroA hA
      · subst hl; exact hcol none
      · have hr := hrow (.inr l)
        have he0 := extra_eq hA H prod (zeroB A) l (fun h => hl h.2)
        have he1 := extra_eq hA H prod (oneB A) l (fun h => hne10 h.1)
        rw [h2_none, signs (zeroB A)] at he0
        rw [h2_none, signs (oneB A)] at he1
        linear_combination (he0 + he1 - hr) / 2
  refine ⟨signs, hnone, fun hc => ?_⟩
  apply zero_of_none_and_two hA H prod _ signs
  intro u; rw [hnone u, hc, ite_self]

lemma signed_zero {n : ℕ} (hn : n ≠ 2) (s : Fin n → ℂ)
    (h : ∀ j : Fin n, (∑ i : Fin n, if i = j then -s i else s i) = 0) :
    s = 0 := by
  have hrew (j : Fin n) : (∑ i : Fin n, s i) - 2 * s j = 0 := by
    have hj := h j
    have hpt (i : Fin n) : (if i = j then -s i else s i) = s i - (if i = j then 2 * s i else 0) := by grind
    simp_rw [hpt] at hj
    simp [Finset.sum_sub_distrib] at hj
    omega
  have htot : ((n : ℂ) - 2) * (∑ i : Fin n, s i) = 0 := by
    have hsum : (∑ j : Fin n, ((∑ i : Fin n, s i) - 2 * s j)) = 0 :=
      Finset.sum_eq_zero fun j _ => hrew j
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum] at hsum
    grind
  have hne : ((n : ℂ) - 2) ≠ 0 := by
    intro eq
    have : (n : ℂ) = 2 := sub_eq_zero.mp eq
    exact hn (by exact_mod_cast this)
  have hS : (∑ i : Fin n, s i) = 0 := (mul_eq_zero.mp htot).resolve_left hne
  funext j
  have hj := hrew j
  rw [hS] at hj
  change s j = 0
  linear_combination -hj / 2

theorem model_direct {A : ℕ} (hA : 1 ≤ A) :
    (∀ H : Marks A → Row A × Col A → ℂ,
      (∀ t p, ∑ ij, (xVec A p ij.1 * yVec hA p ij.2) * H t ij = 0) →
      (∀ t u, ∑ k, yVec hA (labelEmb hA t) k * H t (u, k) = 0) →
      (∀ t k, ∑ u, xVec A (labelEmb hA t) u * H t (u, k) = 0) →
      (∑ t, H t) = 0 → H = 0) ∧
    (∀ t, xVec A (labelEmb hA t) ≠ 0) ∧
    (∀ s t, s ≠ t → xVec A (labelEmb hA s) ∉ Submodule.span ℂ {xVec A (labelEmb hA t)}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro H outer rows cols total
    let s : Fin (B A) → ℂ := fun i => H (.inl i) (.inl 2, none)
    have h0 (i : Fin (B A)) :=
      formula_inl0 hA i (H (.inl i)) (outer (.inl i)) (rows (.inl i)) (cols (.inl i))
    have h1ne (i : Fin (B A)) (hi : i ≠ zeroB A) :=
      formula_inl1_ne hA i hi (H (.inr (.inl i))) (outer (.inr (.inl i)))
        (rows (.inr (.inl i))) (cols (.inr (.inl i)))
    have h1z :=
      formula_inl1_zero hA (H (.inr (.inl (zeroB A)))) (outer (.inr (.inl (zeroB A))))
        (rows (.inr (.inl (zeroB A)))) (cols (.inr (.inl (zeroB A))))
    have hst :=
      formula_star hA (H (.inr (.inr ()))) (outer (.inr (.inr ())))
        (rows (.inr (.inr ()))) (cols (.inr (.inr ())))
    have h1_signs (i : Fin (B A)) (j : Fin (B A)) : H (.inr (.inl i)) (.inl 2, some j) = 0 := by grind
    have hsigned : ∀ j : Fin (B A), (∑ i : Fin (B A), if i = j then -s i else s i) = 0 := by
      intro j
      have he := congrFun total (.inl 2, some j)
      simp only [Finset.sum_apply, Pi.zero_apply, Fintype.sum_sum_type, Fintype.sum_unique] at he
      have hL : ∀ i : Fin (B A), H (.inl i) (.inl 2, some j) = if i = j then -s i else s i :=
        fun i => (h0 i).1 j
      simp only [hL, h1_signs, hst.1, Finset.sum_const_zero, add_zero] at he
      omega
    have hs0 : s = 0 := signed_zero (by unfold B; omega) s hsigned
    have hH0 (i : Fin (B A)) : H (.inl i) = 0 := (h0 i).2 (congrFun hs0 i)
    -- Now solve for q_k (k : Fin (A + 1)), corresponding to i = k.succ != zeroB A!
    let q : Fin (A + 1) → ℂ := fun k => H (.inr (.inl k.succ)) (.inl 2, none)
    have hsucc_ne (k : Fin (A + 1)) : (k.succ : Fin (B A)) ≠ zeroB A := by
      intro h; have := congrArg Fin.val h; simp [zeroB] at this
    have htotal_none (u : Row A) :
        H (.inr (.inl (zeroB A))) (u, none) +
          (∑ k : Fin (A + 1), H (.inr (.inl k.succ)) (u, none)) +
          H (.inr (.inr ())) (u, none) = 0 := by
      have he := congrFun total (u, none)
      simp only [Finset.sum_apply, Pi.zero_apply, Fintype.sum_sum_type, Fintype.sum_unique,
        hH0, Finset.sum_const_zero, zero_add] at he
      have hsplit : (∑ i : Fin (B A), H (.inr (.inl i)) (u, none)) =
          H (.inr (.inl (zeroB A))) (u, none) +
            ∑ k : Fin (A + 1), H (.inr (.inl k.succ)) (u, none) := by
        simpa [B, zeroB] using Fin.sum_univ_succ (fun i : Fin (A + 2) => H (.inr (.inl i)) (u, none))
      rw [hsplit] at he
      exact he
    let d : Fin (A + 1) → ℕ := fun r =>
      if r.val = 0 then 0 else if r.val = 1 then 1 else r.val + 2
    have hd : StrictMono d := by
      intro r1 r2 hlt
      grind
    let xs : Fin (A + 1) → ℝ := fun k => (k.val + 1 : ℝ)
    have hxs : StrictMono xs := by
      intro k1 k2 hlt; dsimp only [xs]; exact_mod_cast (show k1.val + 1 < k2.val + 1 by omega)
    have hpos : ∀ k : Fin (A + 1), 0 < xs k := by grind
    have hq_zero : q = 0 := by
      apply lacunary_complex_col_zero d hd xs hxs hpos q
      intro r
      by_cases hr0 : r.val = 0
      · have hdr : d r = 0 := by dsimp only [d]; rw [if_pos hr0]
        rw [hdr]
        have he := htotal_none (.inl 2)
        have hz : H (.inr (.inl (zeroB A))) (.inl 2, none) = 0 := by grind
        have hstz : H (.inr (.inr ())) (.inl 2, none) = 0 := by grind
        rw [hz, hstz, zero_add, add_zero] at he
        simpa [q] using he
      · by_cases hr1 : r.val = 1
        · have hdr : d r = 1 := by dsimp only [d]; rw [if_neg hr0, if_pos hr1]
          rw [hdr]
          have he := htotal_none (.inl 1)
          have hz : H (.inr (.inl (zeroB A))) (.inl 1, none) = 0 := by grind
          have hstz : H (.inr (.inr ())) (.inl 1, none) = 0 := by grind
          rw [hz, hstz, zero_add, add_zero] at he
          have hterm : ∀ k : Fin (A + 1),
              H (.inr (.inl k.succ)) (.inl 1, none) =
                (-2 : ℂ) * (q k * (xs k : ℂ) ^ 1) := by
            intro k
            rw [(h1ne k.succ (hsucc_ne k)).2.1]
            dsimp only [q, xs]; simp only [Fin.val_succ]; push_cast; ring
          simp_rw [hterm, ← Finset.mul_sum] at he
          exact (mul_eq_zero.mp he).resolve_left (by norm_num)
        · have hdr : d r = r.val + 2 := by dsimp only [d]; rw [if_neg hr0, if_neg hr1]
          rw [hdr]
          have hrl : r.val - 1 < A := by omega
          let l : Fin A := ⟨r.val - 1, hrl⟩
          have hl_ne : l ≠ zeroA hA := by
            intro h; have := congrArg Fin.val h; simp [l, zeroA] at this; omega
          have he := htotal_none (.inr l)
          have hz : H (.inr (.inl (zeroB A))) (.inr l, none) = 0 := by grind
          have hstz : H (.inr (.inr ())) (.inr l, none) = 0 := by grind
          rw [hz, hstz, zero_add, add_zero] at he
          have hterm : ∀ k : Fin (A + 1),
              H (.inr (.inl k.succ)) (.inr l, none) = q k * (xs k : ℂ) ^ (r.val + 2) := by
            intro k
            rw [(h1ne k.succ (hsucc_ne k)).2.2.2.1 l]
            have hexp : l.val + 3 = r.val + 2 := by grind
            rw [hexp]
            dsimp only [q, xs]; simp only [Fin.val_succ]; push_cast; ring
          simpa only [hterm] using he
    have hH1ne (k : Fin (A + 1)) : H (.inr (.inl k.succ)) = 0 :=
      (h1ne k.succ (hsucc_ne k)).2.2.2.2 (congrFun hq_zero k)
    have hq0_zero : H (.inr (.inl (zeroB A))) (.inr (zeroA hA), none) = 0 := by
      have he := htotal_none (.inr (zeroA hA))
      have hstz : H (.inr (.inr ())) (.inr (zeroA hA), none) = 0 := by grind
      simp only [hH1ne, Pi.zero_apply, Finset.sum_const_zero, add_zero, hstz] at he
      omega
    have hH1z : H (.inr (.inl (zeroB A))) = 0 := h1z.2.2 hq0_zero
    have hc_zero : H (.inr (.inr ())) (.inl 0, none) = 0 := by grind
    have hHst : H (.inr (.inr ())) = 0 := hst.2.2 hc_zero
    funext t
    rcases t with i | i | u
    · exact hH0 i
    · refine Fin.cases hH1z hH1ne i
    · cases u; exact hHst
  · rintro (i | i | u) he
    · exact one_ne_zero (congrFun he (.inl (0 : Fin 3)))
    · exact one_ne_zero (congrFun he (.inl (1 : Fin 3)))
    · cases u
      have h := congrFun he (.inr (zeroA hA))
      change (if zeroA hA = zeroA hA then (1 : ℂ) else 0) = 0 at h
      simp at h
  · intro s t hne hmem
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    -- hc : c • xVec A (labelEmb hA t) = xVec A (labelEmb hA s)
    have he : xVec A (labelEmb hA s) = c • xVec A (labelEmb hA t) := hc.symm
    rcases s with i | i | u <;> rcases t with j | j | v
    · have h0 := congrFun he (.inl (0 : Fin 3))
      have h1 := congrFun he (.inl (1 : Fin 3))
      change (1 : ℂ) = c * 1 at h0
      change (i.val : ℂ) = c * (j.val : ℂ) at h1
      rw [mul_one] at h0; rw [← h0, one_mul] at h1
      exact hne (congrArg Sum.inl (Fin.ext (by exact_mod_cast h1)))
    · have h0 := congrFun he (.inl (0 : Fin 3))
      change (1 : ℂ) = c * 0 at h0
      exact one_ne_zero (h0.trans (mul_zero c))
    · cases v
      have h0 := congrFun he (.inl (0 : Fin 3))
      change (1 : ℂ) = c * 0 at h0
      exact one_ne_zero (h0.trans (mul_zero c))
    · have h0 := congrFun he (.inl (0 : Fin 3))
      have h1 := congrFun he (.inl (1 : Fin 3))
      change (0 : ℂ) = c * 1 at h0
      change (1 : ℂ) = c * (j.val : ℂ) at h1
      rw [mul_one] at h0; rw [← h0, zero_mul] at h1
      exact one_ne_zero h1
    · have h1 := congrFun he (.inl (1 : Fin 3))
      have h2 := congrFun he (.inl (2 : Fin 3))
      change (1 : ℂ) = c * 1 at h1
      change 2 * (i.val : ℂ) = c * (2 * (j.val : ℂ)) at h2
      rw [mul_one] at h1; rw [← h1, one_mul] at h2
      have h : (i.val : ℂ) = (j.val : ℂ) := by grind
      exact hne (congrArg (fun k => Sum.inr (Sum.inl k)) (Fin.ext (by exact_mod_cast h)))
    · cases v
      have h1 := congrFun he (.inl (1 : Fin 3))
      change (1 : ℂ) = c * 0 at h1
      exact one_ne_zero (h1.trans (mul_zero c))
    · cases u
      have h := congrFun he (.inr (zeroA hA))
      change (if zeroA hA = zeroA hA then (1 : ℂ) else 0) = c * 0 at h
      simp at h
    · cases u
      have h := congrFun he (.inr (zeroA hA))
      change (if zeroA hA = zeroA hA then (1 : ℂ) else 0) = c * 0 at h
      simp at h
    · grind

end Model

end OMA.PerturbedConicH3

theorem OMA.solution :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
  classical
  intro a ha
  obtain ⟨A, rfl⟩ : ∃ A, a = A + 3 := ⟨a - 3, by omega⟩
  have hA : 1 ≤ A := by omega
  let ea : OMA.PerturbedConicH3.Row A ≃ Fin (A + 3) :=
    finSumFinEquiv.trans (finCongr (Nat.add_comm 3 A))
  let eb : OMA.PerturbedConicH3.Col A ≃ Fin (A + 3) :=
    (finSuccEquiv (A + 2)).symm
  have hP : Fintype.card (OMA.PerturbedConicH3.Pts A) = (A + 3 - 1) * (A + 3 - 1) := by
    simp [OMA.PerturbedConicH3.Pts, OMA.PerturbedConicH3.B]; omega
  have hQ : Fintype.card (OMA.PerturbedConicH3.Marks A) = 2 * (A + 3) - 1 := by
    simp [OMA.PerturbedConicH3.Marks, OMA.PerturbedConicH3.B]; omega
  let ep : OMA.PerturbedConicH3.Pts A ≃ Fin ((A + 3 - 1) * (A + 3 - 1)) :=
    (Fintype.equivFin _).trans (finCongr hP)
  let eq : OMA.PerturbedConicH3.Marks A ≃ Fin (2 * (A + 3) - 1) :=
    (Fintype.equivFin _).trans (finCongr hQ)
  obtain ⟨hdirect, hnz, hsep⟩ := OMA.PerturbedConicH3.model_direct hA
  let mark : Fin (2 * (A + 3) - 1) ↪ Fin ((A + 3 - 1) * (A + 3 - 1)) :=
    (eq.symm.toEmbedding.trans (OMA.PerturbedConicH3.labelEmb hA)).trans ep.toEmbedding
  let X (s : Fin ((A + 3 - 1) * (A + 3 - 1))) (i : Fin (A + 3)) : ℂ :=
    OMA.PerturbedConicH3.xVec A (ep.symm s) (ea.symm i)
  let Y (s : Fin ((A + 3 - 1) * (A + 3 - 1))) (j : Fin (A + 3)) : ℂ :=
    OMA.PerturbedConicH3.yVec hA (ep.symm s) (eb.symm j)
  refine ⟨mark, X, Y, ?_, ?_, ?_⟩
  · intro t he
    apply hnz (eq.symm t)
    funext u
    have h := congrFun he (ea u)
    simpa [X, mark] using h
  · intro s t hne hmem
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    apply hsep (eq.symm s) (eq.symm t) (fun h => hne (eq.symm.injective h))
    rw [Submodule.mem_span_singleton]
    refine ⟨c, ?_⟩
    funext u
    have h := congrFun hc (ea u)
    simpa [X, mark] using h
  · intro F prods rows cols total
    let G (t : OMA.PerturbedConicH3.Marks A)
        (ij : OMA.PerturbedConicH3.Row A × OMA.PerturbedConicH3.Col A) : ℂ :=
      F (eq t) (ea ij.1, eb ij.2)
    have hprod (t : OMA.PerturbedConicH3.Marks A) (p : OMA.PerturbedConicH3.Pts A) :
        ∑ ij, (OMA.PerturbedConicH3.xVec A p ij.1 * OMA.PerturbedConicH3.yVec hA p ij.2) * G t ij = 0 := by
      have h := prods (eq t) (ep p)
      rw [← (ea.prodCongr eb).sum_comp] at h
      simpa [X, Y, G, Equiv.prodCongr_apply, Prod.map] using h
    have hrows (t : OMA.PerturbedConicH3.Marks A) (u : OMA.PerturbedConicH3.Row A) :
        ∑ k, OMA.PerturbedConicH3.yVec hA (OMA.PerturbedConicH3.labelEmb hA t) k * G t (u, k) = 0 := by
      have h := rows (eq t) (ea u)
      rw [← eb.sum_comp] at h
      simpa [mark, Y, G] using h
    have hcols (t : OMA.PerturbedConicH3.Marks A) (k : OMA.PerturbedConicH3.Col A) :
        ∑ u, OMA.PerturbedConicH3.xVec A (OMA.PerturbedConicH3.labelEmb hA t) u * G t (u, k) = 0 := by
      have h := cols (eq t) (eb k)
      rw [← ea.sum_comp] at h
      simpa [mark, X, G] using h
    have htotal : (∑ t, G t) = 0 := by
      rw [← eq.sum_comp] at total
      funext ij
      simpa [G, Finset.sum_apply] using congrFun total (ea ij.1, eb ij.2)
    have hz := hdirect G hprod hrows hcols htotal
    funext t ij
    simpa [G] using congrFun (congrFun hz (eq.symm t)) (ea.symm ij.1, eb.symm ij.2)
