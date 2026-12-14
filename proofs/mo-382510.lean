import OMAStatements.S_mo_382510

/- Crux: for every n : ℕ, twice the rank of differential n over ℚ equals
the cardinality of {u : Word n // ∃ i : Fin n, ∃ h : i.val + 1 < n,
  firstColor (u i) ↔ firstColor (u ⟨i.val + 1, h⟩)}.
On these words, choose an eligible index using only the colors. Pair the
words with bit false at their chosen index with the words obtained by
setting that bit to true. The resulting submatrix is diagonal with
entries ±1, and square-zero on the restricted matrix gives the upper
rank bound. -/

namespace OMA.Mo382510

open S_mo_382510
open scoped BigOperators

private def colors {n : ℕ} (u : Word n) : Fin n → Fin 3 :=
  fun i => (u i).1

private def edge {n : ℕ} (c : Fin n → Fin 3) (i : Fin n) : Prop :=
  ∃ h : i.val + 1 < n, (c i = 0 ↔ c ⟨i.val + 1, h⟩ = 0)

private def mark {n : ℕ} (u : Word n) (i : Fin n) : Word n :=
  Function.update u i ((u i).1, true)

private theorem mark_bit {n : ℕ} (u : Word n) (i : Fin n) :
    (mark u i i).2 = true := by simp [mark]

private theorem colors_mark {n : ℕ} (u : Word n) (i : Fin n) :
    colors (mark u i) = colors u := by
  funext j
  by_cases h : j = i
  · subst j
    simp [colors, mark]
  · simp [colors, mark, Function.update_of_ne h]

private theorem mark_comm {n : ℕ} (u : Word n) {i j : Fin n} (h : i ≠ j) :
    mark (mark u i) j = mark (mark u j) i := by
  unfold mark
  rw [Function.update_of_ne h.symm, Function.update_of_ne h]
  exact Function.update_comm h _ _ _

private theorem prefix_mark {n : ℕ} (u : Word n) (i j : Fin n) (h : (u i).2 = false) :
    prefixDegree (mark u i) j = prefixDegree u j + if i < j then 1 else 0 := by
  classical
  have he : (∑ k : Fin n, if k = i then (if i < j then 1 else 0 : ℕ) else 0) =
      (if i < j then 1 else 0) := by simp
  rw [← he]
  unfold prefixDegree
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k = i
  · subst k
    by_cases hij : i < j <;> simp [hij, degree, mark_bit, h]
  · simp [hk, mark, Function.update_of_ne hk]

private def ready {n : ℕ} (u : Word n) (i : Fin n) : Prop :=
  edge (colors u) i ∧ (u i).2 = false

private theorem ready_mark {n : ℕ} (u : Word n) {i j : Fin n} (h : j ≠ i) :
    ready (mark u i) j ↔ ready u j := by
  unfold ready
  rw [colors_mark]
  simp [mark, Function.update_of_ne h]

open Classical in
private noncomputable def coeff {n : ℕ} (u : Word n) (i : Fin n) : ℚ :=
  if ready u i then (-1 : ℚ) ^ prefixDegree u i else 0

open Classical in
private noncomputable def step {n : ℕ} (i : Fin n) : Matrix (Word n) (Word n) ℚ :=
  Matrix.of fun v u => if v = mark u i then coeff u i else 0

private theorem differential_steps (n : ℕ) : differential n = ∑ i : Fin n, step i := by
  classical
  ext v u
  simp only [differential, Matrix.of_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i.val + 1 < n
  · by_cases hv : v = mark u i <;>
      simp [step, coeff, ready, edge, colors, firstColor, mark] at hv ⊢ <;>
      simp [h, hv, and_comm, and_left_comm]
  · simp [h, step, coeff, ready, edge]

private theorem step_mul {n : ℕ} (i j : Fin n) (v u : Word n) :
    (step j * step i) v u =
      if v = mark (mark u i) j then coeff (mark u i) j * coeff u i else 0 := by
  classical
  simp [Matrix.mul_apply, step, mul_ite, ite_mul]

private theorem step_square {n : ℕ} (i : Fin n) : step i * step i = 0 := by
  classical
  ext v u
  rw [step_mul]
  simp [coeff, ready, mark_bit]

private theorem step_swap_of_lt {n : ℕ} {i j : Fin n} (h : i < j) :
    step j * step i = -(step i * step j) := by
  classical
  ext v u
  rw [Matrix.neg_apply, step_mul, step_mul, mark_comm u (ne_of_lt h)]
  by_cases hv : v = mark (mark u j) i
  · simp only [if_pos hv]
    by_cases hi : ready u i <;> by_cases hj : ready u j <;>
      simp [coeff, ready_mark u (ne_of_gt h), ready_mark u (ne_of_lt h), hi, hj]
    rw [prefix_mark u i j hi.2, prefix_mark u j i hj.2]
    simp [h, not_lt_of_gt h, pow_succ]
    ring
  · simp [hv]

private theorem step_swap {n : ℕ} (i j : Fin n) :
    step j * step i = -(step i * step j) := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact step_swap_of_lt h
  · rw [step_square, neg_zero]
  · rw [step_swap_of_lt h, neg_neg]

private theorem differential_square (n : ℕ) : differential n * differential n = 0 := by
  classical
  rw [differential_steps, Finset.sum_mul]
  simp only [Finset.mul_sum]
  have h : (∑ j : Fin n, ∑ i : Fin n, step j * step i) =
      -(∑ j : Fin n, ∑ i : Fin n, step j * step i) := by
    calc
      _ = ∑ j : Fin n, ∑ i : Fin n, -(step i * step j) := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        exact step_swap i j
      _ = _ := by rw [Finset.sum_comm]; simp
  ext v u
  have hh := congrArg (fun M : Matrix (Word n) (Word n) ℚ => M v u) h
  simp only [Matrix.neg_apply] at hh
  change _ = (0 : ℚ)
  linarith

end OMA.Mo382510

namespace OMA.Mo382510

open S_mo_382510
open scoped BigOperators
open Classical

private def active {n : ℕ} (u : Word n) : Prop :=
  ∃ i, edge (colors u) i

private abbrev Active (n : ℕ) := {u : Word n // active u}

private theorem active_mark {n : ℕ} (u : Word n) (i : Fin n) :
    active (mark u i) ↔ active u := by simp [active, colors_mark]

private theorem differential_support {n : ℕ} {v u : Word n} (h : differential n v u ≠ 0) :
    active v ∧ active u := by
  rw [differential_steps, Matrix.sum_apply] at h
  by_contra hn
  apply h
  apply Finset.sum_eq_zero
  intro i _
  by_cases hh : v = mark u i ∧ ready u i
  · obtain ⟨rfl, hi⟩ := hh
    exact (hn ⟨(active_mark u i).mpr ⟨i, hi.1⟩, ⟨i, hi.1⟩⟩).elim
  · simp [step, coeff, ← ite_and, hh]

private noncomputable def restricted (n : ℕ) : Matrix (Active n) (Active n) ℚ :=
  (differential n).submatrix Subtype.val Subtype.val

private theorem restricted_square (n : ℕ) : restricted n * restricted n = 0 := by
  classical
  ext v u
  simp only [Matrix.mul_apply, restricted, Matrix.submatrix_apply, Matrix.zero_apply]
  have h := congrArg (fun M : Matrix (Word n) (Word n) ℚ => M v.val u.val)
    (differential_square n)
  simp only [Matrix.mul_apply, Matrix.zero_apply] at h
  rw [← Fintype.sum_subtype_add_sum_subtype
    (fun w : Word n => active w) (fun w => differential n v.val w * differential n w u.val)] at h
  have hz : (∑ w : {x : Word n // ¬active x},
      differential n v.val w.val * differential n w.val u.val) = 0 := by
    apply Finset.sum_eq_zero
    intro w _
    exact mul_eq_zero_of_left (not_not.mp (fun hn => w.2 (differential_support hn).2)) _
  rw [hz, add_zero] at h
  exact h

private theorem square_rank_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℚ) (h : M * M = 0) :
    2 * M.rank ≤ Fintype.card ι := by
  have hh : M.mulVecLin.comp M.mulVecLin = 0 := by
    rw [← Matrix.mulVecLin_mul, h]
    simp
  have hr := Submodule.finrank_mono (LinearMap.range_le_ker_iff.mpr hh)
  have hk := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hk
  change 2 * Module.finrank ℚ (LinearMap.range M.mulVecLin) ≤ _
  omega

private noncomputable def embedActive (n : ℕ) : Matrix (Word n) (Active n) ℚ :=
  Matrix.of fun v a => if v = a.val then 1 else 0

private theorem embed_mul {n : ℕ} {ι : Type} (M : Matrix (Active n) ι ℚ)
    (v : Word n) (u : ι) :
    (embedActive n * M) v u = if hv : active v then M ⟨v, hv⟩ u else 0 := by
  classical
  by_cases hv : active v
  · let w : Active n := ⟨v, hv⟩
    have he (a : Active n) : (v = a.val) ↔ a = w := by
      constructor
      · intro h
        exact Subtype.ext h.symm
      · intro h
        rw [h]
    simp [Matrix.mul_apply, embedActive, he, ite_mul, hv, w]
  · have he (a : Active n) : v ≠ a.val := by
      intro h
      exact hv (h ▸ a.2)
    simp [Matrix.mul_apply, embedActive, he, hv]

private theorem restricted_rank (n : ℕ) : (differential n).rank = (restricted n).rank := by
  classical
  refine le_antisymm ?_ (Matrix.rank_submatrix_le _ _ _)
  have h : embedActive n * restricted n * (embedActive n).transpose = differential n := by
    ext v u
    rw [Matrix.mul_apply]
    by_cases hu : active u
    · let w : Active n := ⟨u, hu⟩
      have he (a : Active n) : (u = a.val) ↔ a = w := by
        constructor
        · intro hh
          exact Subtype.ext hh.symm
        · intro hh
          rw [hh]
      simp only [Matrix.transpose_apply, embedActive, Matrix.of_apply, he, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      change (embedActive n * restricted n) v w = _
      rw [embed_mul]
      split
      · rfl
      · exact (not_not.mp (fun hh => ‹¬active v› (differential_support hh).1)).symm
    · have he (a : Active n) : u ≠ a.val := by
        intro hh
        exact hu (hh ▸ a.2)
      simp [embedActive, he, show differential n v u = 0 from
        not_not.mp (fun hh => hu (differential_support hh).2)]
  rw [← h]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

private noncomputable def pivotC {n : ℕ} (c : Fin n → Fin 3) (h : ∃ i, edge c i) : Fin n :=
  Classical.choose h

private noncomputable def pivot {n : ℕ} (u : Active n) : Fin n :=
  pivotC (colors u.val) u.2

private theorem pivot_edge {n : ℕ} (u : Active n) : edge (colors u.val) (pivot u) :=
  Classical.choose_spec u.2

private theorem pivot_eq {n : ℕ} {u v : Active n} (h : colors u.val = colors v.val) :
    pivot u = pivot v := by
  have aux (c d : Fin n → Fin 3) (hc : ∃ i, edge c i) (hd : ∃ i, edge d i)
      (he : c = d) : pivotC c hc = pivotC d hd := by subst d; rfl
  exact aux _ _ _ _ h

private def lowBit {n : ℕ} (u : Active n) : Prop :=
  (u.val (pivot u)).2 = false

private abbrev Low (n : ℕ) := {u : Active n // lowBit u}
private abbrev High (n : ℕ) := {u : Active n // ¬lowBit u}

private noncomputable def up {n : ℕ} (u : Active n) : Active n :=
  ⟨mark u.val (pivot u), (active_mark _ _).mpr u.2⟩

private def unmark {n : ℕ} (u : Word n) (i : Fin n) : Word n :=
  Function.update u i ((u i).1, false)

private theorem colors_unmark {n : ℕ} (u : Word n) (i : Fin n) :
    colors (unmark u i) = colors u := by
  funext j
  by_cases h : j = i
  · subst j
    simp [colors, unmark]
  · simp [colors, unmark, Function.update_of_ne h]

private noncomputable def down {n : ℕ} (u : Active n) : Active n :=
  ⟨unmark u.val (pivot u), by simpa [active, colors_unmark] using u.2⟩

private theorem pivot_up {n : ℕ} (u : Active n) : pivot (up u) = pivot u :=
  pivot_eq (colors_mark _ _)

private theorem pivot_down {n : ℕ} (u : Active n) : pivot (down u) = pivot u :=
  pivot_eq (colors_unmark _ _)

private theorem undo_mark {n : ℕ} (u : Word n) (i : Fin n) (h : (u i).2 = false) :
    unmark (mark u i) i = u := by
  funext j
  by_cases hj : j = i
  · subst j
    simp only [mark, unmark, Function.update_self]
    exact Prod.ext rfl h.symm
  · simp [mark, unmark, Function.update_of_ne hj]

private theorem undo_unmark {n : ℕ} (u : Word n) (i : Fin n) (h : (u i).2 = true) :
    mark (unmark u i) i = u := by
  funext j
  by_cases hj : j = i
  · subst j
    simp only [mark, unmark, Function.update_self]
    exact Prod.ext rfl h.symm
  · simp [mark, unmark, Function.update_of_ne hj]

private noncomputable def lowHigh (n : ℕ) : Low n ≃ High n where
  toFun u := ⟨up u.val, by
    unfold lowBit
    rw [pivot_up]
    change (mark u.val.val (pivot u.val) (pivot u.val)).2 ≠ false
    simp [mark_bit]⟩
  invFun u := ⟨down u.val, by
    unfold lowBit
    rw [pivot_down]
    change (unmark u.val.val (pivot u.val) (pivot u.val)).2 = false
    simp [unmark]⟩
  left_inv u := by
    apply Subtype.ext
    apply Subtype.ext
    change unmark (mark u.val.val (pivot u.val)) (pivot (up u.val)) = _
    rw [pivot_up, undo_mark _ _ u.2]
  right_inv u := by
    apply Subtype.ext
    apply Subtype.ext
    change mark (unmark u.val.val (pivot u.val)) (pivot (down u.val)) = _
    have h : (u.val.val (pivot u.val)).2 = true := by
      cases hb : (u.val.val (pivot u.val)).2
      · exact (u.2 hb).elim
      · rfl
    rw [pivot_down, undo_unmark _ _ h]

private theorem card_active (n : ℕ) : Fintype.card (Active n) = 2 * Fintype.card (Low n) := by
  classical
  have h : Fintype.card (Low n) + Fintype.card (High n) = Fintype.card (Active n) := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl (@lowBit n))
  have hh : Fintype.card (Low n) = Fintype.card (High n) := Fintype.card_congr (lowHigh n)
  omega

private theorem pivot_match {n : ℕ} (x y : Low n) (i : Fin n)
    (h : mark y.val.val (pivot y.val) = mark x.val.val i) :
    i = pivot x.val ∧ y = x := by
  have hc : colors y.val.val = colors x.val.val := by
    simpa only [colors_mark] using congrArg colors h
  have hp := pivot_eq hc
  have hi : i = pivot x.val := by
    by_contra hn
    have hh := congrArg (fun u : Word n => (u (pivot x.val)).2) h
    rw [hp, mark_bit] at hh
    have hx : (x.val.val (pivot x.val)).2 = false := x.2
    simp [mark, Function.update_of_ne (Ne.symm hn), hx] at hh
  refine ⟨hi, ?_⟩
  have hh := congrArg (fun u => unmark u (pivot x.val)) h
  rw [hp, hi, undo_mark _ _ x.2, undo_mark _ _ (hp ▸ y.2)] at hh
  exact Subtype.ext (Subtype.ext hh)

private theorem pivot_matrix (n : ℕ) :
    (restricted n).submatrix (fun y : Low n => up y.val) (fun x : Low n => x.val) =
      Matrix.diagonal (fun x : Low n => (-1 : ℚ) ^ prefixDegree x.val.val (pivot x.val)) := by
  classical
  ext y x
  simp only [Matrix.submatrix_apply, restricted, differential_steps, Matrix.sum_apply]
  change (∑ i : Fin n, step i (mark y.val.val (pivot y.val)) x.val.val) = _
  by_cases h : y = x
  · subst y
    rw [Matrix.diagonal_apply_eq, Finset.sum_eq_single (pivot x.val)]
    · have hr : ready x.val.val (pivot x.val) := ⟨pivot_edge _, x.2⟩
      simp [step, coeff, hr]
    · intro i _ hi
      have he : mark x.val.val (pivot x.val) ≠ mark x.val.val i :=
        fun hh => hi (pivot_match x x i hh).1
      simp [step, he]
    · simp
  · rw [Matrix.diagonal_apply_ne _ h]
    apply Finset.sum_eq_zero
    intro i _
    have he : mark y.val.val (pivot y.val) ≠ mark x.val.val i :=
      fun hh => h (pivot_match x y i hh).2
    simp [step, he]

private theorem rank_crux (n : ℕ) : 2 * (differential n).rank = Fintype.card (Active n) := by
  classical
  rw [restricted_rank]
  have hup := square_rank_bound _ (restricted_square n)
  have hlo := Matrix.rank_submatrix_le (restricted n)
    (fun y : Low n => up y.val) (fun x : Low n => x.val)
  rw [pivot_matrix, Matrix.rank_diagonal] at hlo
  have hne (x : Low n) : (-1 : ℚ) ^ prefixDegree x.val.val (pivot x.val) ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  simp [hne] at hlo
  rw [card_active] at hup ⊢
  omega

private theorem homology_complement (n : ℕ) :
    homologyDimension n = Fintype.card {u : Word n // ¬active u} := by
  classical
  rw [homologyDimension, rank_crux, Fintype.card_subtype_compl]

end OMA.Mo382510

namespace OMA.Mo382510

open S_mo_382510
open Classical

private abbrev Good (n : ℕ) := {u : Word n // ¬active u}

private def tag (l : Letter) : Bool := decide (l.1 = 0)

private abbrev Head (b : Bool) := {l : Letter // tag l = b}

private abbrev Group (n : ℕ) (b : Bool) :=
  {u : Word (n + 1) // ¬active u ∧ tag (u 0) = b}

private noncomputable def groupCount (n : ℕ) (b : Bool) : ℕ :=
  Fintype.card (Group n b)

private noncomputable def goodCount (n : ℕ) : ℕ :=
  Fintype.card (Good n)

private theorem head_count (b : Bool) : Fintype.card (Head b) = if b then 2 else 4 := by
  cases b <;> decide

private theorem no_edge_one (u : Word 1) : ¬active u := by
  rintro ⟨i, h, _⟩
  have hi := i.isLt
  omega

private theorem edge_cons_succ {n : ℕ} (l : Letter) (u : Word n) (i : Fin n) :
    edge (colors (Fin.cons l u)) i.succ ↔ edge (colors u) i := by
  constructor
  · rintro ⟨h, he⟩
    have hi : i.val + 1 < n := by
      change i.val + 1 + 1 < n + 1 at h
      omega
    refine ⟨hi, ?_⟩
    change (colors (Fin.cons l u) i.succ = 0 ↔
      colors (Fin.cons l u) (Fin.succ ⟨i.val + 1, hi⟩) = 0) at he
    simpa only [colors, Fin.cons_succ, Fin.cons_zero] using he
  · rintro ⟨h, he⟩
    have hi : i.succ.val + 1 < n + 1 := by
      change i.val + 1 + 1 < n + 1
      omega
    refine ⟨hi, ?_⟩
    change (colors (Fin.cons l u) i.succ = 0 ↔
      colors (Fin.cons l u) (Fin.succ ⟨i.val + 1, h⟩) = 0)
    simpa only [colors, Fin.cons_succ, Fin.cons_zero] using he

private theorem edge_cons_zero {n : ℕ} (l : Letter) (u : Word (n + 1)) :
    edge (colors (Fin.cons l u)) 0 ↔ (l.1 = 0 ↔ (u 0).1 = 0) := by
  have hl : (0 : Fin (n + 2)).val + 1 < n + 2 := by simp
  unfold edge
  constructor
  · rintro ⟨h, he⟩
    change (colors (Fin.cons l u) 0 = 0 ↔ colors (Fin.cons l u) (Fin.succ 0) = 0) at he
    simpa only [colors, Fin.cons_succ, Fin.cons_zero] using he
  · intro he
    refine ⟨hl, ?_⟩
    change (colors (Fin.cons l u) 0 = 0 ↔ colors (Fin.cons l u) (Fin.succ 0) = 0)
    simpa only [colors, Fin.cons_succ, Fin.cons_zero] using he

private theorem good_cons {n : ℕ} (l : Letter) (u : Word (n + 1)) :
    ¬active (Fin.cons l u) ↔ tag (u 0) = !tag l ∧ ¬active u := by
  have hz : ¬edge (colors (Fin.cons l u)) 0 ↔ tag (u 0) = !tag l := by
    rw [edge_cons_zero]
    by_cases h₁ : l.1 = 0 <;> by_cases h₂ : (u 0).1 = 0 <;> simp [tag, h₁, h₂]
  simp only [active, not_exists]
  constructor
  · intro h
    exact ⟨hz.mp (h 0), fun i hi => h i.succ ((edge_cons_succ l u i).mpr hi)⟩
  · rintro ⟨h₀, hs⟩ i
    induction i using Fin.cases with
    | zero => exact hz.mpr h₀
    | succ j => exact fun h => hs j ((edge_cons_succ l u j).mp h)

private theorem word_cons_tail {n : ℕ} (u : Word (n + 1)) :
    Fin.cons (u 0) (fun i : Fin n => u i.succ) = u := by
  funext i
  induction i using Fin.cases <;> simp

private noncomputable def groupZero (b : Bool) : Head b ≃ Group 0 b where
  toFun l := ⟨fun _ => l.val, no_edge_one _, l.2⟩
  invFun u := ⟨u.val 0, u.2.2⟩
  left_inv _ := rfl
  right_inv u := by
    apply Subtype.ext
    funext i
    have hi : i = 0 := by
      apply Fin.ext
      have h := i.isLt
      change i.val = 0
      omega
    rw [hi]

private noncomputable def groupSucc (n : ℕ) (b : Bool) :
    Head b × Group n (!b) ≃ Group (n + 1) b where
  toFun p := ⟨Fin.cons p.1.val p.2.val,
    (good_cons _ _).mpr ⟨by simpa only [p.1.2] using p.2.2.2, p.2.2.1⟩, by simpa using p.1.2⟩
  invFun u :=
    let h := (good_cons (u.val 0) (fun i : Fin (n + 1) => u.val i.succ)).mp
      (by rw [word_cons_tail]; exact u.2.1)
    (⟨u.val 0, u.2.2⟩, ⟨fun i => u.val i.succ, h.2, by simpa only [u.2.2] using h.1⟩)
  left_inv p := by
    apply Prod.ext <;> apply Subtype.ext <;> simp
  right_inv u := Subtype.ext (word_cons_tail u.val)

private theorem group_count_zero (b : Bool) : groupCount 0 b = if b then 2 else 4 := by
  rw [groupCount, ← Fintype.card_congr (groupZero b), head_count]

private theorem group_count_succ (n : ℕ) (b : Bool) :
    groupCount (n + 1) b = (if b then 2 else 4) * groupCount n (!b) := by
  rw [groupCount, ← Fintype.card_congr (groupSucc n b), Fintype.card_prod, head_count, groupCount]

private noncomputable def goodSplit (n : ℕ) : Group n true ⊕ Group n false ≃ Good (n + 1) where
  toFun := Sum.elim (fun u => ⟨u.val, u.2.1⟩) (fun u => ⟨u.val, u.2.1⟩)
  invFun u := if h : tag (u.val 0) = true then Sum.inl ⟨u.val, u.2, h⟩
    else Sum.inr ⟨u.val, u.2, by cases ht : tag (u.val 0) <;> simp_all⟩
  left_inv u := by
    rcases u with u | u
    · simp [u.2.2]
    · simp [u.2.2]
  right_inv u := by
    by_cases h : tag (u.val 0) = true <;> simp [h]

private theorem good_count_split (n : ℕ) :
    goodCount (n + 1) = groupCount n true + groupCount n false := by
  rw [goodCount, ← Fintype.card_congr (goodSplit n), Fintype.card_sum]
  rfl

private theorem group_count_step (n : ℕ) (b : Bool) :
    groupCount (n + 2) b = 8 * groupCount n b := by
  rw [group_count_succ, group_count_succ]
  cases b <;> simp <;> omega

private theorem good_count_step (n : ℕ) :
    goodCount (n + 2 + 1) = 8 * goodCount (n + 1) := by
  rw [good_count_split, good_count_split, group_count_step, group_count_step]
  omega

private theorem good_count_formula (n : ℕ) :
    goodCount (n + 1) =
      if (n + 1) % 2 = 0 then 2 * 8 ^ ((n + 1) / 2) else 6 * 8 ^ ((n + 1) / 2) := by
  match n with
  | 0 => norm_num [good_count_split, group_count_zero]
  | 1 => norm_num [good_count_split, group_count_succ, group_count_zero]
  | n + 2 =>
    rw [good_count_step, good_count_formula n,
      show (n + 2 + 1) % 2 = (n + 1) % 2 by omega,
      show (n + 2 + 1) / 2 = (n + 1) / 2 + 1 by omega, pow_succ]
    split <;> ring

end OMA.Mo382510

namespace OMA.Mo382510

open S_mo_382510 Filter Asymptotics
open scoped Topology

private noncomputable abbrev H (n : ℕ) : ℝ := (homologyDimension n : ℝ)

private theorem no_equivalent
    (form : ∀ n : ℕ, 0 < n → homologyDimension n =
      if n % 2 = 0 then 2 * 8 ^ (n / 2) else 6 * 8 ^ (n / 2)) :
    ¬ ∃ (C a : ℝ) (b : ℤ), 0 < C ∧ 0 < a ∧ IsAlgebraic ℚ a ∧
      IsEquivalent atTop (fun n : ℕ => H n) (fun n : ℕ => C * a ^ n * (n : ℝ) ^ b) := by
  rintro ⟨C, a, b, hC, ha, _, he⟩
  let g (n : ℕ) : ℝ := C * a ^ n * (n : ℝ) ^ b
  have hpos : ∀ n : ℕ, 1 ≤ n → 0 < g n := by
    intro n hn
    have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    dsimp [g]
    positivity
  have hg : ∀ᶠ n : ℕ in atTop, g n ≠ 0 :=
    (eventually_ge_atTop 1).mono fun n hn => (hpos n hn).ne'
  have ht : Tendsto (fun n : ℕ => H n / g n) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one hg).mp he
  have hs := ht.comp (tendsto_add_atTop_nat 1)
  have hf : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hfrac : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have h₀ : Tendsto (fun n : ℕ => 1 + (n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add hf
    apply h₀.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    push_cast
    rw [add_div, div_self hn', one_div]
  have hz : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) / n) ^ b) atTop (𝓝 1) := by
    simpa only [one_zpow] using hfrac.zpow₀ b (Or.inl one_ne_zero)
  have hsg : Tendsto (fun n : ℕ => g (n + 1) / g n) atTop (𝓝 a) := by
    have h₀ : Tendsto (fun n : ℕ => a * ((((n + 1 : ℕ) : ℝ) / n) ^ b)) atTop (𝓝 a) := by
      simpa only [mul_one] using tendsto_const_nhds.mul hz
    apply h₀.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    dsimp [g]
    rw [pow_succ, div_zpow]
    have hp : a ^ n ≠ 0 := pow_ne_zero _ ha.ne'
    have hq : (n : ℝ) ^ b ≠ 0 := zpow_ne_zero _ hn'
    field_simp
  have hratio : Tendsto (fun n : ℕ => H (n + 1) / H n) atTop (𝓝 a) := by
    have h₀ : Tendsto
        (fun n : ℕ => ((H (n + 1) / g (n + 1)) / (H n / g n)) * (g (n + 1) / g n))
        atTop (𝓝 a) := by
      simpa only [Function.comp_apply, Pi.div_apply, div_self one_ne_zero, one_mul]
        using (hs.div ht one_ne_zero).mul hsg
    apply h₀.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hgn := (hpos n hn).ne'
    have hgs := (hpos (n + 1) (by omega)).ne'
    have hH : H n ≠ 0 := by
      simp only [H, form n (by omega : 0 < n)]
      split <;> positivity
    field_simp
  have heven : Tendsto (fun k : ℕ => 2 * k) atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    exact (eventually_ge_atTop m).mono fun k hk => by omega
  have hodd : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp heven
  have h₃ : Tendsto (fun k : ℕ => H (2 * k + 1) / H (2 * k)) atTop (𝓝 3) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    simp only [H, form (2 * k + 1) (by omega), form (2 * k) (by omega),
      show (2 * k + 1) % 2 ≠ 0 by omega, show (2 * k) % 2 = 0 by omega,
      if_true, if_false, show (2 * k + 1) / 2 = k by omega, show (2 * k) / 2 = k by omega,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hk' : (8 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
    norm_num
  have h₈ : Tendsto (fun k : ℕ => H (2 * k + 1 + 1) / H (2 * k + 1)) atTop (𝓝 (8 / 3)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    simp only [H, form (2 * k + 1 + 1) (by omega), form (2 * k + 1) (by omega),
      show (2 * k + 1 + 1) % 2 = 0 by omega, show (2 * k + 1) % 2 ≠ 0 by omega,
      if_true, if_false, show (2 * k + 1 + 1) / 2 = k + 1 by omega,
      show (2 * k + 1) / 2 = k by omega, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
    have hk' : (8 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
    <;> ring
  have ha₃ : a = 3 := tendsto_nhds_unique (hratio.comp heven) h₃
  have ha₈ : a = 8 / 3 := tendsto_nhds_unique (hratio.comp hodd) h₈
  linarith

end OMA.Mo382510

open OMA.S_mo_382510 OMA.Mo382510 in
theorem OMA.solution : type_of% @OMA.S_mo_382510.main := by
  have hform (n : ℕ) (hn : 0 < n) :
      homologyDimension n =
        if n % 2 = 0 then 2 * 8 ^ (n / 2) else 6 * 8 ^ (n / 2) := by
    cases n with
    | zero => omega
    | succ n =>
      rw [homology_complement]
      exact good_count_formula n
  exact ⟨differential_square, hform, no_equivalent hform⟩
