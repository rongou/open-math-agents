import OMAStatements.S_arxiv_1801_08751

namespace OMA.MipCounter
open Matrix Finset OMA.S_arxiv_1801_08751
open scoped BigOperators

lemma rowStep {d b : ℕ} (M : Matrix (Fin (d+1)) (Fin (d+1)) ℤ)
    (i j : Fin (d+1)) (h : ∀ l ≠ j, M i l = 0)
    (h₁ : (M i j).natAbs ≤ b)
    (h₂ : (M.submatrix i.succAbove j.succAbove).det.natAbs ≤ 1) :
    M.det.natAbs ≤ b := by
  rw [Matrix.det_succ_row _ i, Finset.sum_eq_single j]
  · simpa [Int.natAbs_mul, Int.natAbs_pow] using Nat.mul_le_mul h₁ h₂
  · intro l _ hl
    simp [h l hl]
  · simp

lemma colStep {d : ℕ} (M : Matrix (Fin (d+1)) (Fin (d+1)) ℤ)
    (i j : Fin (d+1)) (h : ∀ l ≠ i, M l j = 0)
    (h₁ : (M i j).natAbs ≤ 1)
    (h₂ : (M.submatrix i.succAbove j.succAbove).det.natAbs ≤ 1) :
    M.det.natAbs ≤ 1 := by
  rw [Matrix.det_succ_column _ j, Finset.sum_eq_single i]
  · simpa [Int.natAbs_mul, Int.natAbs_pow] using Nat.mul_le_mul h₁ h₂
  · intro l _ hl
    simp [h l hl]
  · simp

def parity (a : ℕ) : ℤ := if a % 2 = 0 then 0 else 1

def alt (a : ℕ) : ℤ := parity (a+1) - parity a

lemma altCases (a : ℕ) : (alt a = 1 ∧ parity (a+1) = 1) ∨
    (alt a = -1 ∧ parity (a+1) = 0) := by
  by_cases h : a % 2 = 0
  · left
    have h' : (a+1) % 2 ≠ 0 := by omega
    norm_num [alt, parity, h, h']
  · right
    have h' : (a+1) % 2 = 0 := by omega
    norm_num [alt, parity, h, h']

def edge (a b : ℕ) : ℤ := (if a = b then 1 else 0) - (if a = b+1 then 1 else 0)

lemma edgeAbs (a b : ℕ) : (edge a b).natAbs ≤ 1 := by
  unfold edge
  split <;> split <;> decide

lemma edgeSparse {d : ℕ} (r : Fin (d+1) → ℕ) (hr : Function.Injective r) (a : ℕ) :
    (∃ i, ∀ l ≠ i, edge (r l) a = 0) ∨ (∃ i j, r i = a ∧ r j = a+1) := by
  by_cases ha : ∃ i, r i = a
  · obtain ⟨i, hi⟩ := ha
    by_cases hb : ∃ j, r j = a+1
    · obtain ⟨j, hj⟩ := hb
      exact Or.inr ⟨i,j,hi,hj⟩
    · exact Or.inl ⟨i, fun l hl => by
        simp [edge, show r l ≠ a from fun e => hl (hr (e.trans hi.symm)),
          show r l ≠ a+1 from fun e => hb ⟨l,e⟩]⟩
  · by_cases hb : ∃ j, r j = a+1
    · obtain ⟨j, hj⟩ := hb
      exact Or.inl ⟨j, fun l hl => by
        simp [edge, show r l ≠ a+1 from fun e => hl (hr (e.trans hj.symm)),
          show r l ≠ a from fun e => ha ⟨l,e⟩]⟩
    · exact Or.inl ⟨0, fun l _ => by
        simp [edge, show r l ≠ a from fun e => ha ⟨l,e⟩,
          show r l ≠ a+1 from fun e => hb ⟨l,e⟩]⟩

lemma edgeSum {d : ℕ} (r : Fin d → ℕ) (hr : Function.Injective r) {a : ℕ}
    (h : ∃ i j, r i = a ∧ r j = a+1) : ∑ l, edge (r l) a = 0 := by
  obtain ⟨i,j,hi,hj⟩ := h
  have e (b : ℕ) (p : Fin d) (hp : r p = b) :
      (∑ l : Fin d, if r l = b then (1:ℤ) else 0) = 1 := by
    simp [← hp, hr.eq_iff]
  simp only [edge, Finset.sum_sub_distrib, e a i hi, e (a+1) j hj, sub_self]

lemma altSum {d : ℕ} (r : Fin (d+1) → ℕ) (s : Fin (d+1) → Option ℕ)
    (hr : Function.Injective r) (hs : Function.Injective s) (t : Fin (d+1))
    (ht : s t = none)
    (h : ∀ j a, s j = some a → ∃ i i', r i = a ∧ r i' = a+1) :
    (∑ i, alt (r i)).natAbs ≤ 1 := by
  let S := Finset.univ.image r
  have hS : S.Nonempty := ⟨r 0, Finset.mem_image_of_mem _ (by simp)⟩
  let hi := S.max' hS
  let lo := S.min' hS
  have hhi : hi ∈ S := Finset.max'_mem _ _
  have hlo : lo ∈ S := Finset.min'_mem _ _
  let T := (Finset.univ.erase t).image (fun j => (s j).getD 0)
  have reg (j : Fin (d+1)) (hj : j ≠ t) : s j = some ((s j).getD 0) := by
    cases e : s j with
    | none => exact (hj (hs (e.trans ht.symm))).elim
    | some a => rfl
  have hT : T ⊆ S.erase hi := by
    intro a ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨i,i',e,e'⟩ := h j _ (reg j (Finset.mem_erase.mp hj).1)
    have hm : (s j).getD 0 + 1 ∈ S := Finset.mem_image.mpr ⟨i', by simp, e'⟩
    exact Finset.mem_erase.mpr ⟨by have := Finset.le_max' _ _ hm; omega,
      Finset.mem_image.mpr ⟨i, by simp, e⟩⟩
  have eqT : T = S.erase hi := by
    apply Finset.eq_of_subset_of_card_le hT
    have hSc : S.card = d+1 := by simp [S, Finset.card_image_of_injective _ hr]
    have hTc : T.card = d := by
      dsimp [T]
      rw [Finset.card_image_of_injOn]
      · simp
      · intro x hx y hy he
        apply hs
        rw [reg x (Finset.mem_erase.mp hx).1, reg y (Finset.mem_erase.mp hy).1]
        exact congrArg some he
    rw [Finset.card_erase_of_mem hhi, hSc, hTc]
    omega
  have hnext (a : ℕ) (ha : a ∈ S) (hne : a ≠ hi) : a+1 ∈ S := by
    have hmem : a ∈ T := by rw [eqT]; exact Finset.mem_erase.mpr ⟨hne,ha⟩
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hmem
    obtain ⟨i,i',_,e'⟩ := h j _ (reg j (Finset.mem_erase.mp hj).1)
    exact Finset.mem_image.mpr ⟨i',by simp,e'⟩
  have hinterval : S = Finset.Icc lo hi := by
    ext a
    simp only [Finset.mem_Icc]
    constructor
    · intro ha
      exact ⟨Finset.min'_le _ _ ha, Finset.le_max' _ _ ha⟩
    · intro ha
      induction a with
      | zero =>
        have e : lo = 0 := by omega
        exact e ▸ hlo
      | succ a ih =>
        by_cases e : a+1 = lo
        · exact e.symm ▸ hlo
        · exact hnext a (ih ⟨by omega, by omega⟩) (by omega)
  have hsum : ∑ i, alt (r i) = parity (hi+1) - parity lo := by
    have hh : ∑ i ∈ S, alt i = ∑ i, alt (r i) := Finset.sum_image (fun _ _ _ _ hh => hr hh)
    rw [← hh, hinterval]
    exact Finset.sum_Icc_sub (Finset.min'_le _ _ hhi) parity
  rw [hsum]
  unfold parity
  split <;> split <;> decide

def ordinary (a : ℕ) (j : Option ℕ) : ℤ := j.elim (alt a) (edge a)

def small {d : ℕ} (r : Fin d → ℕ) (s : Fin d → Option ℕ) : Matrix (Fin d) (Fin d) ℤ :=
  fun i j => ordinary (r i) (s j)

lemma smallDet (d : ℕ) (r : Fin d → ℕ) (s : Fin d → Option ℕ)
    (hr : Function.Injective r) (hs : Function.Injective s) : (small r s).det.natAbs ≤ 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    let M := small r s
    have minor (i j : Fin (d+1)) : (M.submatrix i.succAbove j.succAbove).det.natAbs ≤ 1 :=
      ih (r ∘ i.succAbove) (s ∘ j.succAbove) (hr.comp Fin.succAbove_right_injective)
        (hs.comp Fin.succAbove_right_injective)
    change M.det.natAbs ≤ 1
    by_cases h : ∃ j a i, s j = some a ∧ ∀ l ≠ i, edge (r l) a = 0
    · obtain ⟨j,a,i,he,hz⟩ := h
      apply colStep M i j _ _ (minor i j)
      · intro l hl
        simpa [M, small, ordinary, he] using hz l hl
      · simpa [M, small, ordinary, he] using edgeAbs (r i) a
    · have both (j : Fin (d+1)) (a : ℕ) (he : s j = some a) : ∃ i i', r i = a ∧ r i' = a+1 := by
        rcases edgeSparse r hr a with ⟨i, hi⟩ | H
        · exact (h ⟨j,a,i,he,hi⟩).elim
        · exact H
      have zsum (j : Fin (d+1)) (a : ℕ) (he : s j = some a) : ∑ i, M i j = 0 := by
        simpa [M, small, ordinary, he] using edgeSum r hr (both j a he)
      by_cases hn : ∃ t, s t = none
      · obtain ⟨t, ht⟩ := hn
        have hz (j : Fin (d+1)) (hj : j ≠ t) : ∑ i, M i j = 0 := by
          cases e : s j with
          | none => exact (hj (hs (e.trans ht.symm))).elim
          | some a => exact zsum j a e
        have ht' : (∑ i, M i t).natAbs ≤ 1 := by
          simpa [M, small, ordinary, ht] using altSum r s hr hs t ht both
        rw [Matrix.det_eq_sum_column_mul_submatrix_succAbove_succAbove_det M 0 t hz]
        simpa [Int.natAbs_mul, Int.natAbs_pow] using Nat.mul_le_mul ht' (minor 0 t)
      · have hz (j : Fin (d+1)) : ∑ i, M i j = 0 := by
          cases e : s j with
          | none => exact (hn ⟨j,e⟩).elim
          | some a => exact zsum j a e
        rw [Matrix.det_eq_sum_column_mul_submatrix_succAbove_succAbove_det M 0 0 (fun j _ => hz j), hz 0]
        simp

def coef (a : ℕ) (j : Option ℕ) : ℤ :=
  if a = 0 then j.elim 2 (fun _ => 0)
  else if a = 1 then j.elim (-2) (fun _ => 0)
  else ordinary (a-2) j

def large {d : ℕ} (r : Fin d → ℕ) (s : Fin d → Option ℕ) : Matrix (Fin d) (Fin d) ℤ :=
  fun i j => coef (r i) (s j)

lemma regular {d : ℕ} (r : Fin d → ℕ) (s : Fin d → Option ℕ)
    (hr : Function.Injective r) (hs : Function.Injective s) (h : ∀ i, 2 ≤ r i) :
    (large r s).det.natAbs ≤ 1 := by
  have he : large r s = small (fun i => r i - 2) s := by
    ext i j
    simp [large, small, coef, show r i ≠ 0 by have := h i; omega,
      show r i ≠ 1 by have := h i; omega]
  rw [he]
  refine smallDet d _ s (fun x y e => hr ?_) hs
  have := h x
  have := h y
  omega

lemma exceptionalZero {a : ℕ} {j : Option ℕ} (ha : a < 2) (hj : j ≠ none) : coef a j = 0 := by
  cases j with
  | none => contradiction
  | some j =>
    have h : a = 0 ∨ a = 1 := by omega
    rcases h with rfl | rfl <;> rfl

lemma largeDet {d : ℕ} (r : Fin d → ℕ) (s : Fin d → Option ℕ)
    (hr : Function.Injective r) (hs : Function.Injective s) : (large r s).det.natAbs ≤ 2 := by
  cases d with
  | zero => simp
  | succ d =>
    by_cases h : ∃ i, r i < 2
    · obtain ⟨i, hi⟩ := h
      by_cases h : ∃ j, s j = none
      · obtain ⟨j, hj⟩ := h
        have hz (l : Fin (d+1)) (hl : l ≠ j) : s l ≠ none :=
          fun e => hl (hs (e.trans hj.symm))
        apply rowStep (large r s) i j (fun l hl => exceptionalZero hi (hz l hl))
        · change (coef (r i) (s j)).natAbs ≤ 2
          have he : r i = 0 ∨ r i = 1 := by omega
          rcases he with h0 | h1
          · simp [coef, hj, h0]
          · simp [coef, hj, h1]
        · let r' := r ∘ i.succAbove
          let s' := s ∘ j.succAbove
          change (large r' s').det.natAbs ≤ 1
          by_cases h' : ∃ i', r' i' < 2
          · obtain ⟨i',hi'⟩ := h'
            rw [Matrix.det_eq_zero_of_row_eq_zero i' (fun l => exceptionalZero hi' (hz _ (Fin.succAbove_ne j l)))]
            simp
          · exact regular r' s' (hr.comp Fin.succAbove_right_injective)
              (hs.comp Fin.succAbove_right_injective) (fun l => by by_contra! e; exact h' ⟨l,e⟩)
      · rw [Matrix.det_eq_zero_of_row_eq_zero i (fun l => exceptionalZero hi (fun e => h ⟨l,e⟩))]
        simp
    · exact (regular r s hr hs (fun l => by by_contra! e; exact h ⟨l,e⟩)).trans (by decide)

def code {N : ℕ} : Fin (N+1) → Option ℕ := Fin.cases none (fun j => some j.val)

lemma codeInj {N : ℕ} : Function.Injective (@code N) := by
  intro x y
  refine Fin.cases ?_ (fun a => ?_) x <;> refine Fin.cases ?_ (fun b => ?_) y <;>
    simp [code, Fin.ext_iff]

def mat (N : ℕ) : Matrix (Fin (N+2)) (Fin (N+1)) ℤ := fun i j => coef i.val (code j)

lemma maxDet (N : ℕ) : delta (mat N) = 2 := by
  unfold delta
  let D : Set ℕ := {d | ∃ (k : ℕ) (rows : Fin k ↪ Fin (N+2)) (cols : Fin k ↪ Fin (N+1)),
    ((mat N).submatrix rows cols).det.natAbs = d}
  change sSup D = 2
  have hmem : (2 : ℕ) ∈ D := by
    let r : Fin 1 ↪ Fin (N+2) := ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩
    let s : Fin 1 ↪ Fin (N+1) := ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩
    change ∃ (k : ℕ) (rows : Fin k ↪ Fin (N+2)) (cols : Fin k ↪ Fin (N+1)),
      ((mat N).submatrix rows cols).det.natAbs = 2
    refine ⟨1, r, s, ?_⟩
    rw [Matrix.det_fin_one]
    rfl
  have hbound : (2 : ℕ) ∈ upperBounds D := by
    intro b hb
    obtain ⟨d,r,s,rfl⟩ := hb
    exact largeDet (fun i => (r i).val) (fun j => code (s j))
      (fun _ _ e => r.injective (Fin.ext e)) (codeInj.comp s.injective)
  exact le_antisymm (csSup_le ⟨2, hmem⟩ hbound) (le_csSup ⟨2, hbound⟩ hmem)

def rhs (N : ℕ) (i : Fin (N+2)) : ℤ :=
  if i.val = 0 then 1 else if i.val = 1 then -1 else parity (i.val-1)

def obj (N : ℕ) (j : Fin (N+1)) : ℝ := if j = Fin.last N then 1 else 0

def px {N : ℕ} (x : Fin (N+1) → ℝ) (u : ℕ) : ℝ :=
  if h : 0 < u ∧ u ≤ N then x ⟨u, by omega⟩ else 0

lemma evalHit {N : ℕ} (x : Fin (N+1) → ℝ) {a : ℕ} (ha : a < N) :
    (∑ j : Fin N, if a = j.val then x j.succ else 0) = px x (a+1) := by
  rw [Finset.sum_eq_single (⟨a,ha⟩ : Fin N)]
  · simp [px, show a+1 ≤ N by omega, Fin.succ]
  · intro j _ hj
    have hh : a ≠ j.val := fun e => hj (Fin.ext e.symm)
    simp [hh]
  · simp

lemma edgeEval {N : ℕ} (x : Fin (N+1) → ℝ) {a : ℕ} (ha : a < N) :
    (∑ j : Fin N, (edge a j.val : ℝ) * x j.succ) = px x (a+1) - px x a := by
  have h (j : Fin N) : (edge a j.val : ℝ) * x j.succ =
      (if a = j.val then x j.succ else 0) - (if a = j.val+1 then x j.succ else 0) := by
    unfold edge
    split <;> split <;> norm_num
  simp only [h, Finset.sum_sub_distrib, evalHit x ha]
  cases a with
  | zero => simp [px]
  | succ a => simpa only [Nat.succ_eq_add_one, Nat.add_right_cancel_iff] using
      congrArg (fun t => px x (a+1+1) - t) (evalHit x (a := a) (by omega))

lemma eval0 {N : ℕ} (x : Fin (N+1) → ℝ) :
    ((mat N).map (fun a : ℤ => (a : ℝ))).mulVec x ⟨0, by omega⟩ = 2 * x 0 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, mat, coef, code]

lemma eval1 {N : ℕ} (x : Fin (N+1) → ℝ) :
    ((mat N).map (fun a : ℤ => (a : ℝ))).mulVec x ⟨1, by omega⟩ = -2 * x 0 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, mat, coef, code]

lemma evalPath {N : ℕ} (x : Fin (N+1) → ℝ) {a : ℕ} (ha : a < N) :
    ((mat N).map (fun a : ℤ => (a : ℝ))).mulVec x ⟨a+2, by omega⟩ =
    (alt a : ℝ) * x 0 + (px x (a+1) - px x a) := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, mat, coef, code, ordinary,
    show a+2 ≠ 1 by omega, edgeEval x ha]

lemma evalObj {N : ℕ} (x : Fin (N+1) → ℝ) : dotProduct (obj N) x = x (Fin.last N) := by
  simp [dotProduct, obj]

lemma constraints {N : ℕ} (x : Fin (N+1) → ℝ) :
    (∀ i, ((mat N).map (fun a : ℤ => (a : ℝ))).mulVec x i ≤ (rhs N i : ℝ)) ↔
      x 0 = 1/2 ∧ ∀ a < N, px x (a+1) - px x a ≤ 1/2 := by
  constructor
  · intro h
    have h₀ := h ⟨0, by omega⟩
    have h₁ := h ⟨1, by omega⟩
    rw [eval0] at h₀
    rw [eval1] at h₁
    simp [rhs] at h₀ h₁
    have ht : x 0 = 1/2 := by linarith
    refine ⟨ht, fun a ha => ?_⟩
    have hp := h ⟨a+2, by omega⟩
    rw [evalPath x ha, ht] at hp
    simp [rhs, show a+2 ≠ 1 by omega, show a+2-1 = a+1 by omega] at hp
    rcases altCases a with ⟨hA,hB⟩ | ⟨hA,hB⟩ <;> rw [hA, hB] at hp <;> norm_num at hp <;> linarith
  · rintro ⟨ht,h⟩ ⟨i,hi⟩
    by_cases h0 : i = 0
    · subst i
      rw [eval0, ht]
      norm_num [rhs]
    by_cases h1 : i = 1
    · subst i
      rw [eval1, ht]
      norm_num [rhs]
    let a := i-2
    have ha : a < N := by dsimp [a]; omega
    have he : a+2 = i := by dsimp [a]; omega
    have he' : (⟨a+2, by omega⟩ : Fin (N+2)) = ⟨i,hi⟩ := Fin.ext he
    rw [← he', evalPath x ha, ht]
    have hh := h a ha
    simp [rhs, show a+2 ≠ 1 by omega, show a+2-1 = a+1 by omega]
    rcases altCases a with ⟨hA,hB⟩ | ⟨hA,hB⟩ <;> rw [hA,hB] <;> norm_num <;> linarith

def indices (N : ℕ) : Set (Fin (N+1)) := {j | j ≠ 0}

def point (N : ℕ) (t q : ℝ) (j : Fin (N+1)) : ℝ := if j = 0 then t else (j.val : ℝ) * q

lemma pxPoint {N a : ℕ} (t q : ℝ) (ha : a ≤ N) : px (point N t q) a = (a : ℝ) * q := by
  by_cases h : a = 0
  · subst a
    simp [px]
  · simp [px, point, ha, Nat.pos_of_ne_zero h, Fin.ext_iff, h]

lemma pxLast {N : ℕ} (x : Fin (N+1) → ℝ) (hN : 0 < N) : px x N = x (Fin.last N) := by
  simp [px, hN, Fin.last]

lemma pointConstraints {N : ℕ} {q : ℝ} (hq : q ≤ 1/2) :
    ∀ i, ((mat N).map (fun a : ℤ => (a : ℝ))).mulVec (point N (1/2) q) i ≤ (rhs N i : ℝ) := by
  apply (constraints _).2
  refine ⟨by simp [point], fun a ha => ?_⟩
  rw [pxPoint _ q (by omega), pxPoint _ q (by omega)]
  push_cast
  linarith

lemma endBound {N : ℕ} (x : Fin (N+1) → ℝ) (q : ℝ) (hN : 0 < N)
    (h : ∀ a < N, px x (a+1) - px x a ≤ q) : x (Fin.last N) ≤ (N : ℝ) * q := by
  have hp (a : ℕ) (ha : a ≤ N) : px x a ≤ (a : ℝ) * q := by
    induction a with
    | zero => simp [px]
    | succ a ih =>
      have he := h a (by omega)
      have h' := ih (by omega)
      push_cast
      linarith
  simpa only [pxLast x hN] using hp N le_rfl

lemma mixedBound {N : ℕ} (x : Fin (N+1) → ℝ) (hN : 0 < N)
    (hx : x ∈ feasible (mat N) (rhs N) (indices N)) : x (Fin.last N) ≤ 0 := by
  have hr := ((constraints x).1 hx.1).2
  have hi (a : ℕ) : ∃ k : ℤ, (k : ℝ) = px x a := by
    unfold px
    split
    · rename_i h
      obtain ⟨k, hk⟩ := hx.2 ⟨a, by omega⟩ (show (⟨a, by omega⟩ : Fin (N+1)) ≠ 0 from by
        intro e
        have h0 := congrArg Fin.val e
        change a = 0 at h0
        omega)
      exact ⟨k, hk.symm⟩
    · exact ⟨0, by simp⟩
  suffices h : ∀ a < N, px x (a+1) - px x a ≤ 0 by simpa using endBound x 0 hN h
  intro a ha
  obtain ⟨u, hu⟩ := hi (a+1)
  obtain ⟨v, hv⟩ := hi a
  have hh := hr a ha
  rw [← hu, ← hv] at hh ⊢
  have hc : ((u-v : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
  have hc' : u-v < 1 := by exact_mod_cast hc
  have hh' : u-v ≤ 0 := by omega
  exact_mod_cast hh'

lemma lpOptimal {N : ℕ} (hN : 0 < N) :
    IsOptimal (obj N) (feasible (mat N) (rhs N) ∅) (point N (1/2) (1/2)) := by
  refine ⟨⟨pointConstraints le_rfl, by simp⟩, ?_⟩
  intro x hx
  change dotProduct (obj N) x ≤ dotProduct (obj N) (point N (1/2) (1/2))
  rw [evalObj, evalObj, ← pxLast (point N (1/2) (1/2)) hN, pxPoint _ _ le_rfl]
  exact endBound x (1/2) hN ((constraints x).1 hx.1).2

lemma mipOptimal {N : ℕ} (hN : 0 < N) :
    IsOptimal (obj N) (feasible (mat N) (rhs N) (indices N)) (point N (1/2) 0) := by
  refine ⟨⟨pointConstraints (by norm_num), ?_⟩, ?_⟩
  · intro j hj
    exact ⟨0, by simp [point, show j ≠ 0 from hj]⟩
  · intro x hx
    change dotProduct (obj N) x ≤ dotProduct (obj N) (point N (1/2) 0)
    rw [evalObj, evalObj, ← pxLast (point N (1/2) 0) hN, pxPoint _ _ le_rfl, mul_zero]
    exact mixedBound x hN hx

end OMA.MipCounter

open OMA.MipCounter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1801_08751.main) := by
  rintro ⟨f,hf⟩
  obtain ⟨k,hk⟩ := exists_nat_gt (2 * f ⟨2, by decide⟩)
  let N := k+1
  have hN : 0 < N := by dsimp [N]; omega
  have hdpos : 0 < OMA.S_arxiv_1801_08751.delta (mat N) := by rw [maxDet]; decide
  obtain ⟨z, hz, hd⟩ := hf (N+2) (N+1) (mat N) (rhs N) (obj N) ∅ (indices N)
    hdpos ⟨point N (1/2) 0, mipOptimal hN⟩ (point N (1/2) (1/2)) (lpOptimal hN)
  have he : (⟨OMA.S_arxiv_1801_08751.delta (mat N), hdpos⟩ : {d : ℕ // 0 < d}) = ⟨2, by decide⟩ :=
    Subtype.ext (maxDet N)
  rw [he] at hd
  have hzb := mixedBound z hN hz.1
  have hcoord := norm_le_pi_norm (point N (1/2) (1/2) - z) (Fin.last N)
  have hp : point N (1/2) (1/2) (Fin.last N) = (N : ℝ) * (1/2) := by
    rw [← pxLast (point N (1/2) (1/2)) hN, pxPoint _ _ le_rfl]
  rw [Pi.sub_apply, Real.norm_eq_abs, hp] at hcoord
  have hb := (le_abs_self _).trans (hcoord.trans hd)
  have hkN : (k : ℝ) < (N : ℝ) := by
    change (k : ℝ) < ((k+1 : ℕ) : ℝ)
    exact_mod_cast (Nat.lt_succ_self k)
  linarith only [hb, hzb, hkN, hk]
