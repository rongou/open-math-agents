import OMAReductions.R_wpc_dynamic_optimality_R3
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.List.Pairwise
import Mathlib.Order.Compare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Proof of step wpc-dynamic-optimality.R3.H1 (Sleator-Tarjan Static Optimality Theorem)
-- Credit: @bigdegenenergy

open OMA.S_wpc_dynamic_optimality

namespace SplayStaticOptimality

/-- Reconstruct the full tree from a focused subtree and its ancestor zipper. -/
private def q0 {α : Type} :
    OMA.S_wpc_dynamic_optimality.Tree α → List (Frame α) → OMA.S_wpc_dynamic_optimality.Tree α
  | t, [] => t
  | t, .fromLeft p s :: rest => q0 (.node t p s) rest
  | t, .fromRight s p :: rest => q0 (.node s p t) rest

/-- Total weight of all nodes in a tree. -/
private def q1 {α : Type} (w : α → ℝ) : OMA.S_wpc_dynamic_optimality.Tree α → ℝ
  | .empty => 0
  | .node l k r => q1 w l + w k + q1 w r

/-- Sleator-Tarjan logarithmic potential of a tree (using natural log). -/
private noncomputable def q2 {α : Type} (w : α → ℝ) :
    OMA.S_wpc_dynamic_optimality.Tree α → ℝ
  | .empty => 0
  | .node l k r => q2 w l + q2 w r + Real.log (q1 w (.node l k r))

/-- Search depth of a key starting from an ancestor list (0 if not found). -/
private def q3 {n : ℕ} (t : OMA.S_wpc_dynamic_optimality.Tree (Fin n))
    (anc : List (Frame (Fin n))) (x : Fin n) : ℕ :=
  ((search x t anc).map fun hit => hit.ancestors.length).getD 0

private lemma q4 {α : Type} :
    ∀ (rest : List (Frame α)) (a b : OMA.S_wpc_dynamic_optimality.Tree α),
      a.inorder = b.inorder → (q0 a rest).inorder = (q0 b rest).inorder
  | [], _, _, h => h
  | .fromLeft p s :: rest, a, b, h => by
      apply q4 rest
      simp [OMA.S_wpc_dynamic_optimality.Tree.inorder, h]
  | .fromRight s p :: rest, a, b, h => by
      apply q4 rest
      simp [OMA.S_wpc_dynamic_optimality.Tree.inorder, h]

private lemma q5 {α : Type} (key : α) :
    ∀ (anc : List (Frame α)) (l r : OMA.S_wpc_dynamic_optimality.Tree α),
      (splayUp key l r anc).inorder = (q0 (.node l key r) anc).inorder := by
  intro anc
  induction hlen : anc.length using Nat.strong_induction_on generalizing anc with
  | h k ih =>
    intro l r
    match anc with
    | [] => rfl
    | [.fromLeft p s] =>
      simp [splayUp, q0, OMA.S_wpc_dynamic_optimality.Tree.inorder, List.append_assoc]
    | [.fromRight s p] =>
      simp [splayUp, q0, OMA.S_wpc_dynamic_optimality.Tree.inorder, List.append_assoc]
    | .fromLeft p s :: .fromLeft g u :: rest =>
      simp only [splayUp, q0]
      rw [ih rest.length (by subst hlen; simp) rest rfl]
      apply q4
      simp [OMA.S_wpc_dynamic_optimality.Tree.inorder, List.append_assoc]
    | .fromRight s p :: .fromRight u g :: rest =>
      simp only [splayUp, q0]
      rw [ih rest.length (by subst hlen; simp) rest rfl]
      apply q4
      simp [OMA.S_wpc_dynamic_optimality.Tree.inorder, List.append_assoc]
    | .fromLeft p s :: .fromRight u g :: rest =>
      simp only [splayUp, q0]
      rw [ih rest.length (by subst hlen; simp) rest rfl]
      apply q4
      simp [OMA.S_wpc_dynamic_optimality.Tree.inorder, List.append_assoc]
    | .fromRight s p :: .fromLeft g u :: rest =>
      simp only [splayUp, q0]
      rw [ih rest.length (by subst hlen; simp) rest rfl]
      apply q4
      simp [OMA.S_wpc_dynamic_optimality.Tree.inorder, List.append_assoc]

private lemma q6 {α : Type} [Ord α] (target : α) :
    ∀ (t : OMA.S_wpc_dynamic_optimality.Tree α) (anc : List (Frame α)) (hit : SearchHit α),
      search target t anc = some hit →
      q0 (.node hit.left hit.key hit.right) hit.ancestors = q0 t anc
  | .empty, _, _, h => by simp [search] at h
  | .node l k r, anc, hit, h => by
      simp only [search] at h
      cases hcmp : compare target k with
      | lt =>
        rw [hcmp] at h
        exact q6 target l (.fromLeft k r :: anc) hit h
      | eq =>
        rw [hcmp] at h
        cases h
        rfl
      | gt =>
        rw [hcmp] at h
        exact q6 target r (.fromRight l k :: anc) hit h

private lemma q7 {n : ℕ} (target : Fin n) :
    ∀ (t : OMA.S_wpc_dynamic_optimality.Tree (Fin n)) (anc : List (Frame (Fin n)))
      (hit : SearchHit (Fin n)),
      search target t anc = some hit → hit.key = target
  | .empty, _, _, h => by simp [search] at h
  | .node l k r, anc, hit, h => by
      simp only [search] at h
      cases hcmp : compare target k with
      | lt =>
        rw [hcmp] at h
        exact q7 target l (.fromLeft k r :: anc) hit h
      | eq =>
        rw [hcmp] at h
        cases h
        exact (compare_eq_iff_eq.mp hcmp).symm
      | gt =>
        rw [hcmp] at h
        exact q7 target r (.fromRight l k :: anc) hit h

private lemma q8 (n : ℕ) : (List.finRange n).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_finRange, Fin.lt_def]
  exact hij

private lemma q9 {n : ℕ} (target : Fin n) :
    ∀ (t : OMA.S_wpc_dynamic_optimality.Tree (Fin n)),
      t.inorder.Pairwise (· < ·) → target ∈ t.inorder →
      ∀ anc : List (Frame (Fin n)), ∃ hit, search target t anc = some hit
  | .empty, _, hmem, _ => by simp [OMA.S_wpc_dynamic_optimality.Tree.inorder] at hmem
  | .node l k r, hsort, hmem, anc => by
      simp only [OMA.S_wpc_dynamic_optimality.Tree.inorder] at hsort hmem
      rw [List.pairwise_append] at hsort
      rcases hsort with ⟨hl_sort, hkr_sort, hl_lt_kr⟩
      rw [List.pairwise_cons] at hkr_sort
      rcases hkr_sort with ⟨hk_lt_r, hr_sort⟩
      rcases lt_trichotomy target k with hlt | heq | hgt
      · have hcmp : compare target k = .lt := compare_lt_iff_lt.mpr hlt
        have hmem_l : target ∈ l.inorder := by
          rcases List.mem_append.mp hmem with hl | hkr
          · exact hl
          · rcases List.mem_cons.mp hkr with rfl | hr
            · exact absurd hlt (lt_irrefl _)
            · exact absurd (lt_trans hlt (hk_lt_r target hr)) (lt_irrefl _)
        obtain ⟨hit, hhit⟩ := q9 target l hl_sort hmem_l (.fromLeft k r :: anc)
        exact ⟨hit, by simp only [search, hcmp]; exact hhit⟩
      · have hcmp : compare target k = .eq := compare_eq_iff_eq.mpr heq
        exact ⟨⟨l, k, r, anc⟩, by simp only [search, hcmp]⟩
      · have hcmp : compare target k = .gt := compare_gt_iff_gt.mpr hgt
        have hmem_r : target ∈ r.inorder := by
          rcases List.mem_append.mp hmem with hl | hkr
          · have htk : target < k := hl_lt_kr target hl k List.mem_cons_self
            exact absurd (lt_trans hgt htk) (lt_irrefl _)
          · rcases List.mem_cons.mp hkr with rfl | hr
            · exact absurd hgt (lt_irrefl _)
            · exact hr
        obtain ⟨hit, hhit⟩ := q9 target r hr_sort hmem_r (.fromRight l k :: anc)
        exact ⟨hit, by simp only [search, hcmp]; exact hhit⟩

private lemma q10 {n : ℕ} :
    ∀ (t : OMA.S_wpc_dynamic_optimality.Tree (Fin n)),
      t.inorder.Pairwise (· < ·) →
      ∀ anc : List (Frame (Fin n)),
        (t.inorder.map fun x => (1 / 4 : ℝ) ^ q3 t anc x).sum ≤
          2 * (1 / 4 : ℝ) ^ anc.length
  | .empty, _, anc => by
      simp only [OMA.S_wpc_dynamic_optimality.Tree.inorder, List.map_nil, List.sum_nil]
      positivity
  | .node l k r, hsort, anc => by
      simp only [OMA.S_wpc_dynamic_optimality.Tree.inorder] at hsort ⊢
      rw [List.pairwise_append] at hsort
      rcases hsort with ⟨hl_sort, hkr_sort, hl_lt_kr⟩
      rw [List.pairwise_cons] at hkr_sort
      rcases hkr_sort with ⟨hk_lt_r, hr_sort⟩
      have hl_map :
          l.inorder.map (fun x => (1 / 4 : ℝ) ^ q3 (.node l k r) anc x) =
          l.inorder.map (fun x => (1 / 4 : ℝ) ^ q3 l (.fromLeft k r :: anc) x) := by
        apply List.map_congr_left
        intro x hx
        have hlt : x < k := hl_lt_kr x hx k List.mem_cons_self
        have hcmp : compare x k = .lt := compare_lt_iff_lt.mpr hlt
        simp [q3, search, hcmp]
      have hr_map :
          r.inorder.map (fun x => (1 / 4 : ℝ) ^ q3 (.node l k r) anc x) =
          r.inorder.map (fun x => (1 / 4 : ℝ) ^ q3 r (.fromRight l k :: anc) x) := by
        apply List.map_congr_left
        intro x hx
        have hgt : k < x := hk_lt_r x hx
        have hcmp : compare x k = .gt := compare_gt_iff_gt.mpr hgt
        simp [q3, search, hcmp]
      have hk_depth : q3 (.node l k r) anc k = anc.length := by
        simp [q3, search]
      have ihl := q10 l hl_sort (.fromLeft k r :: anc)
      have ihr := q10 r hr_sort (.fromRight l k :: anc)
      simp only [List.length_cons] at ihl ihr
      rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        hl_map, hr_map, hk_depth]
      have hpow : (1 / 4 : ℝ) ^ (anc.length + 1) = (1 / 4 : ℝ) ^ anc.length * (1 / 4 : ℝ) :=
        pow_succ _ _
      linarith

private lemma q11 {α : Type} (w : α → ℝ) :
    ∀ t : OMA.S_wpc_dynamic_optimality.Tree α, q1 w t = (t.inorder.map w).sum
  | .empty => rfl
  | .node l k r => by
      simp [q1, OMA.S_wpc_dynamic_optimality.Tree.inorder,
        q11 w l, q11 w r, add_assoc]

private lemma q12 {α : Type} (w : α → ℝ) (hw : ∀ x, 0 < w x) :
    ∀ t : OMA.S_wpc_dynamic_optimality.Tree α, 0 ≤ q1 w t
  | .empty => le_refl 0
  | .node l k r => by
      have hl := q12 w hw l
      have hr := q12 w hw r
      have hk := hw k
      simp only [q1]
      linarith

private lemma q13 {α : Type} (w : α → ℝ) (hw : ∀ x, 0 < w x)
    (l : OMA.S_wpc_dynamic_optimality.Tree α) (k : α) (r : OMA.S_wpc_dynamic_optimality.Tree α) :
    0 < q1 w (.node l k r) := by
  have hl := q12 w hw l
  have hr := q12 w hw r
  have hk := hw k
  simp only [q1]
  linarith

private lemma q14 {α : Type} (w : α → ℝ) (hw : ∀ x, 0 < w x) :
    ∀ (anc : List (Frame α)) (t : OMA.S_wpc_dynamic_optimality.Tree α),
      q1 w t ≤ q1 w (q0 t anc)
  | [], _ => le_refl _
  | .fromLeft p s :: rest, t => by
      have h1 : q1 w t ≤ q1 w (.node t p s) := by
        simp only [q1]
        linarith [hw p, q12 w hw s]
      exact le_trans h1 (q14 w hw rest (.node t p s))
  | .fromRight s p :: rest, t => by
      have h1 : q1 w t ≤ q1 w (.node s p t) := by
        simp only [q1]
        linarith [hw p, q12 w hw s]
      exact le_trans h1 (q14 w hw rest (.node s p t))

private lemma q15 {α : Type} (w : α → ℝ) :
    ∀ (rest : List (Frame α)) (a b : OMA.S_wpc_dynamic_optimality.Tree α),
      q1 w b = q1 w a →
      q1 w (q0 b rest) = q1 w (q0 a rest)
  | [], _, _, h => h
  | .fromLeft p s :: rest, a, b, h => by
      apply q15 w rest
      simp [q1, h]
  | .fromRight s p :: rest, a, b, h => by
      apply q15 w rest
      simp [q1, h]

private lemma q16 {α : Type} (w : α → ℝ) :
    ∀ (rest : List (Frame α)) (a b : OMA.S_wpc_dynamic_optimality.Tree α),
      q1 w b = q1 w a →
      q2 w (q0 b rest) - q2 w (q0 a rest) = q2 w b - q2 w a
  | [], _, _, _ => rfl
  | .fromLeft p s :: rest, a, b, h => by
      have hnode : q1 w (.node b p s) = q1 w (.node a p s) := by
        simp [q1, h]
      rw [q0, q0, q16 w rest (.node a p s) (.node b p s) hnode]
      simp only [q2, hnode]
      ring
  | .fromRight s p :: rest, a, b, h => by
      have hnode : q1 w (.node s p b) = q1 w (.node s p a) := by
        simp [q1, h]
      rw [q0, q0, q16 w rest (.node s p a) (.node s p b) hnode]
      simp only [q2, hnode]
      ring

private lemma q17 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a + b ≤ c) :
    Real.log a + Real.log b ≤ 2 * Real.log c - 2 * Real.log 2 := by
  have hc : 0 < c := by linarith
  have hsq : 4 * (a * b) ≤ c ^ 2 := by
    have h1 : 4 * (a * b) ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
    have h2 : (a + b) ^ 2 ≤ c ^ 2 := by nlinarith
    linarith
  have hlog : Real.log (4 * (a * b)) ≤ Real.log (c ^ 2) :=
    Real.log_le_log (by positivity) hsq
  have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
  rw [h4, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (ne_of_gt ha) (ne_of_gt hb),
    Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma q18 {α : Type} (w : α → ℝ) (hw : ∀ x, 0 < w x)
    (l r s u : OMA.S_wpc_dynamic_optimality.Tree α) (key p g : α) :
    let A : OMA.S_wpc_dynamic_optimality.Tree α := .node (.node (.node l key r) p s) g u
    let B : OMA.S_wpc_dynamic_optimality.Tree α := .node l key (.node r p (.node s g u))
    q2 w B - q2 w A ≤
      3 * (Real.log (q1 w B) - Real.log (q1 w (.node l key r))) -
        2 * Real.log 2 := by
  intro A B
  set X : OMA.S_wpc_dynamic_optimality.Tree α := .node l key r
  set P : OMA.S_wpc_dynamic_optimality.Tree α := .node X p s
  set G' : OMA.S_wpc_dynamic_optimality.Tree α := .node s g u
  set P' : OMA.S_wpc_dynamic_optimality.Tree α := .node r p G'
  have hBA : q1 w B = q1 w A := by
    simp only [A, B, q1]; ring
  have hXpos : 0 < q1 w X := q13 w hw l key r
  have hG'pos : 0 < q1 w G' := q13 w hw s g u
  have hP'pos : 0 < q1 w P' := q13 w hw r p G'
  have hXP : q1 w X ≤ q1 w P := by
    simp only [P, q1]; linarith [hw p, q12 w hw s]
  have hP'B : q1 w P' ≤ q1 w B := by
    simp only [B, P', G', q1]; linarith [hw key, q12 w hw l]
  have hXG'B : q1 w X + q1 w G' ≤ q1 w B := by
    simp only [X, G', B, q1]; linarith [hw p]
  have hlog_amgm := q17 hXpos hG'pos hXG'B
  have hlog_XP : Real.log (q1 w X) ≤ Real.log (q1 w P) :=
    Real.log_le_log hXpos hXP
  have hlog_P'B : Real.log (q1 w P') ≤ Real.log (q1 w B) :=
    Real.log_le_log hP'pos hP'B
  have hdiff :
      q2 w B - q2 w A =
        Real.log (q1 w G') + Real.log (q1 w P') -
          Real.log (q1 w X) - Real.log (q1 w P) := by
    change q2 w (.node l key P') - q2 w (.node P g u) = _
    simp only [q2, P, P', G', X]
    have hBA' : q1 w (.node l key (.node r p (.node s g u))) =
        q1 w (.node (.node (.node l key r) p s) g u) := hBA
    rw [hBA']
    ring
  linarith

private lemma q19 {α : Type} (w : α → ℝ) (hw : ∀ x, 0 < w x)
    (l r s u : OMA.S_wpc_dynamic_optimality.Tree α) (key p g : α) :
    let A : OMA.S_wpc_dynamic_optimality.Tree α := .node u g (.node s p (.node l key r))
    let B : OMA.S_wpc_dynamic_optimality.Tree α := .node (.node (.node u g s) p l) key r
    q2 w B - q2 w A ≤
      3 * (Real.log (q1 w B) - Real.log (q1 w (.node l key r))) -
        2 * Real.log 2 := by
  intro A B
  set X : OMA.S_wpc_dynamic_optimality.Tree α := .node l key r
  set P : OMA.S_wpc_dynamic_optimality.Tree α := .node s p X
  set G' : OMA.S_wpc_dynamic_optimality.Tree α := .node u g s
  set P' : OMA.S_wpc_dynamic_optimality.Tree α := .node G' p l
  have hBA : q1 w B = q1 w A := by
    simp only [A, B, q1]; ring
  have hXpos : 0 < q1 w X := q13 w hw l key r
  have hG'pos : 0 < q1 w G' := q13 w hw u g s
  have hP'pos : 0 < q1 w P' := q13 w hw G' p l
  have hXP : q1 w X ≤ q1 w P := by
    simp only [P, q1]; linarith [hw p, q12 w hw s]
  have hP'B : q1 w P' ≤ q1 w B := by
    simp only [B, P', G', q1]; linarith [hw key, q12 w hw r]
  have hXG'B : q1 w X + q1 w G' ≤ q1 w B := by
    simp only [X, G', B, q1]; linarith [hw p]
  have hlog_amgm := q17 hXpos hG'pos hXG'B
  have hlog_XP : Real.log (q1 w X) ≤ Real.log (q1 w P) :=
    Real.log_le_log hXpos hXP
  have hlog_P'B : Real.log (q1 w P') ≤ Real.log (q1 w B) :=
    Real.log_le_log hP'pos hP'B
  have hdiff :
      q2 w B - q2 w A =
        Real.log (q1 w G') + Real.log (q1 w P') -
          Real.log (q1 w X) - Real.log (q1 w P) := by
    change q2 w (.node P' key r) - q2 w (.node u g P) = _
    simp only [q2, P, P', G', X]
    have hBA' : q1 w (.node (.node (.node u g s) p l) key r) =
        q1 w (.node u g (.node s p (.node l key r))) := hBA
    rw [hBA']
    ring
  linarith

private lemma q20 {α : Type} (w : α → ℝ) (hw : ∀ x, 0 < w x)
    (l r s u : OMA.S_wpc_dynamic_optimality.Tree α) (key p g : α) :
    let A : OMA.S_wpc_dynamic_optimality.Tree α := .node u g (.node (.node l key r) p s)
    let B : OMA.S_wpc_dynamic_optimality.Tree α := .node (.node u g l) key (.node r p s)
    q2 w B - q2 w A ≤
      3 * (Real.log (q1 w B) - Real.log (q1 w (.node l key r))) -
        2 * Real.log 2 := by
  intro A B
  set X : OMA.S_wpc_dynamic_optimality.Tree α := .node l key r
  set P : OMA.S_wpc_dynamic_optimality.Tree α := .node X p s
  set G' : OMA.S_wpc_dynamic_optimality.Tree α := .node u g l
  set P' : OMA.S_wpc_dynamic_optimality.Tree α := .node r p s
  have hBA : q1 w B = q1 w A := by
    simp only [A, B, q1]; ring
  have hXpos : 0 < q1 w X := q13 w hw l key r
  have hG'pos : 0 < q1 w G' := q13 w hw u g l
  have hP'pos : 0 < q1 w P' := q13 w hw r p s
  have hXP : q1 w X ≤ q1 w P := by
    simp only [P, q1]; linarith [hw p, q12 w hw s]
  have hXB : q1 w X ≤ q1 w B := by
    simp only [X, B, q1]
    linarith [hw p, hw g, q12 w hw u, q12 w hw s]
  have hG'P'B : q1 w G' + q1 w P' ≤ q1 w B := by
    simp only [G', P', B, q1]; linarith [hw key]
  have hlog_amgm := q17 hG'pos hP'pos hG'P'B
  have hlog_XP : Real.log (q1 w X) ≤ Real.log (q1 w P) :=
    Real.log_le_log hXpos hXP
  have hlog_XB : Real.log (q1 w X) ≤ Real.log (q1 w B) :=
    Real.log_le_log hXpos hXB
  have hdiff :
      q2 w B - q2 w A =
        Real.log (q1 w G') + Real.log (q1 w P') -
          Real.log (q1 w X) - Real.log (q1 w P) := by
    change q2 w (.node G' key P') - q2 w (.node u g P) = _
    simp only [q2, P, P', G', X]
    have hBA' : q1 w (.node (.node u g l) key (.node r p s)) =
        q1 w (.node u g (.node (.node l key r) p s)) := hBA
    rw [hBA']
    ring
  linarith

private lemma q21 {α : Type} (w : α → ℝ) (hw : ∀ x, 0 < w x)
    (l r s u : OMA.S_wpc_dynamic_optimality.Tree α) (key p g : α) :
    let A : OMA.S_wpc_dynamic_optimality.Tree α := .node (.node s p (.node l key r)) g u
    let B : OMA.S_wpc_dynamic_optimality.Tree α := .node (.node s p l) key (.node r g u)
    q2 w B - q2 w A ≤
      3 * (Real.log (q1 w B) - Real.log (q1 w (.node l key r))) -
        2 * Real.log 2 := by
  intro A B
  set X : OMA.S_wpc_dynamic_optimality.Tree α := .node l key r
  set P : OMA.S_wpc_dynamic_optimality.Tree α := .node s p X
  set P' : OMA.S_wpc_dynamic_optimality.Tree α := .node s p l
  set G' : OMA.S_wpc_dynamic_optimality.Tree α := .node r g u
  have hBA : q1 w B = q1 w A := by
    simp only [A, B, q1]; ring
  have hXpos : 0 < q1 w X := q13 w hw l key r
  have hP'pos : 0 < q1 w P' := q13 w hw s p l
  have hG'pos : 0 < q1 w G' := q13 w hw r g u
  have hXP : q1 w X ≤ q1 w P := by
    simp only [P, q1]; linarith [hw p, q12 w hw s]
  have hXB : q1 w X ≤ q1 w B := by
    simp only [X, B, q1]
    linarith [hw p, hw g, q12 w hw u, q12 w hw s]
  have hP'G'B : q1 w P' + q1 w G' ≤ q1 w B := by
    simp only [P', G', B, q1]; linarith [hw key]
  have hlog_amgm := q17 hP'pos hG'pos hP'G'B
  have hlog_XP : Real.log (q1 w X) ≤ Real.log (q1 w P) :=
    Real.log_le_log hXpos hXP
  have hlog_XB : Real.log (q1 w X) ≤ Real.log (q1 w B) :=
    Real.log_le_log hXpos hXB
  have hdiff :
      q2 w B - q2 w A =
        Real.log (q1 w P') + Real.log (q1 w G') -
          Real.log (q1 w X) - Real.log (q1 w P) := by
    change q2 w (.node P' key G') - q2 w (.node P g u) = _
    simp only [q2, P, P', G', X]
    have hBA' : q1 w (.node (.node s p l) key (.node r g u)) =
        q1 w (.node (.node s p (.node l key r)) g u) := hBA
    rw [hBA']
    ring
  linarith

/-- Sleator-Tarjan Access Lemma for `splayUp` (multiplied by `Real.log 2`). -/
private lemma q22 {α : Type} (w : α → ℝ) (hw : ∀ x, 0 < w x) (key : α) :
    ∀ (anc : List (Frame α)) (l r : OMA.S_wpc_dynamic_optimality.Tree α),
      (2 * anc.length : ℝ) * Real.log 2 +
        2 * (q2 w (splayUp key l r anc) - q2 w (q0 (.node l key r) anc)) ≤
      6 * (Real.log (q1 w (q0 (.node l key r) anc)) -
            Real.log (q1 w (.node l key r))) +
        2 * Real.log 2 := by
  intro anc
  induction hlen : anc.length using Nat.strong_induction_on generalizing anc with
  | h k ih =>
    intro l r
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    match anc with
    | [] =>
      subst hlen
      simp only [List.length_nil, Nat.cast_zero, mul_zero, zero_mul, splayUp, q0, sub_self,
        zero_add]
      linarith
    | [.fromLeft p s] =>
      subst hlen
      simp only [List.length_singleton, Nat.cast_one, mul_one, splayUp, q0]
      set X : OMA.S_wpc_dynamic_optimality.Tree α := .node l key r
      set P : OMA.S_wpc_dynamic_optimality.Tree α := .node X p s
      set P' : OMA.S_wpc_dynamic_optimality.Tree α := .node r p s
      set X' : OMA.S_wpc_dynamic_optimality.Tree α := .node l key P'
      have hX'P : q1 w X' = q1 w P := by
        simp only [X', P', P, X, q1]; ring
      have hXpos : 0 < q1 w X := q13 w hw l key r
      have hP'pos : 0 < q1 w P' := q13 w hw r p s
      have hXP : q1 w X ≤ q1 w P := by
        simp only [P, q1]; linarith [hw p, q12 w hw s]
      have hP'P : q1 w P' ≤ q1 w P := by
        rw [← hX'P]; simp only [X', q1]; linarith [hw key, q12 w hw l]
      have hlog_XP : Real.log (q1 w X) ≤ Real.log (q1 w P) :=
        Real.log_le_log hXpos hXP
      have hlog_P'P : Real.log (q1 w P') ≤ Real.log (q1 w P) :=
        Real.log_le_log hP'pos hP'P
      have hdiff : q2 w X' - q2 w P = Real.log (q1 w P') - Real.log (q1 w X) := by
        simp only [X', P, P', X, q2]
        have hX'P' : q1 w (.node l key (.node r p s)) =
            q1 w (.node (.node l key r) p s) := hX'P
        rw [hX'P']
        ring
      linarith
    | [.fromRight s p] =>
      subst hlen
      simp only [List.length_singleton, Nat.cast_one, mul_one, splayUp, q0]
      set X : OMA.S_wpc_dynamic_optimality.Tree α := .node l key r
      set P : OMA.S_wpc_dynamic_optimality.Tree α := .node s p X
      set P' : OMA.S_wpc_dynamic_optimality.Tree α := .node s p l
      set X' : OMA.S_wpc_dynamic_optimality.Tree α := .node P' key r
      have hX'P : q1 w X' = q1 w P := by
        simp only [X', P', P, X, q1]; ring
      have hXpos : 0 < q1 w X := q13 w hw l key r
      have hP'pos : 0 < q1 w P' := q13 w hw s p l
      have hXP : q1 w X ≤ q1 w P := by
        simp only [P, q1]; linarith [hw p, q12 w hw s]
      have hP'P : q1 w P' ≤ q1 w P := by
        rw [← hX'P]; simp only [X', q1]; linarith [hw key, q12 w hw r]
      have hlog_XP : Real.log (q1 w X) ≤ Real.log (q1 w P) :=
        Real.log_le_log hXpos hXP
      have hlog_P'P : Real.log (q1 w P') ≤ Real.log (q1 w P) :=
        Real.log_le_log hP'pos hP'P
      have hdiff : q2 w X' - q2 w P = Real.log (q1 w P') - Real.log (q1 w X) := by
        simp only [X', P, P', X, q2]
        have hX'P' : q1 w (.node (.node s p l) key r) =
            q1 w (.node s p (.node l key r)) := hX'P
        rw [hX'P']
        ring
      linarith
    | .fromLeft p s :: .fromLeft g u :: rest =>
      subst hlen
      set A : OMA.S_wpc_dynamic_optimality.Tree α := .node (.node (.node l key r) p s) g u
      set B : OMA.S_wpc_dynamic_optimality.Tree α := .node l key (.node r p (.node s g u))
      have hBA : q1 w B = q1 w A := by simp only [A, B, q1]; ring
      have hstep := q18 w hw l r s u key p g
      have hplug_sub := q16 w rest A B hBA
      have hplug_w := q15 w rest A B hBA
      have hih := ih rest.length (by simp) rest rfl l (.node r p (.node s g u))
      simp only [splayUp, q0, List.length_cons, Nat.cast_add, Nat.cast_one]
      change (2 * (rest.length + 1 + 1 : ℝ)) * Real.log 2 +
        2 * (q2 w (splayUp key l (.node r p (.node s g u)) rest) - q2 w (q0 A rest)) ≤
        6 * (Real.log (q1 w (q0 A rest)) - Real.log (q1 w (.node l key r))) +
        2 * Real.log 2
      change (2 * (rest.length : ℝ)) * Real.log 2 +
        2 * (q2 w (splayUp key l (.node r p (.node s g u)) rest) - q2 w (q0 B rest)) ≤
        6 * (Real.log (q1 w (q0 B rest)) - Real.log (q1 w B)) +
        2 * Real.log 2 at hih
      rw [hplug_w] at hih
      linarith
    | .fromRight s p :: .fromRight u g :: rest =>
      subst hlen
      set A : OMA.S_wpc_dynamic_optimality.Tree α := .node u g (.node s p (.node l key r))
      set B : OMA.S_wpc_dynamic_optimality.Tree α := .node (.node (.node u g s) p l) key r
      have hBA : q1 w B = q1 w A := by simp only [A, B, q1]; ring
      have hstep := q19 w hw l r s u key p g
      have hplug_sub := q16 w rest A B hBA
      have hplug_w := q15 w rest A B hBA
      have hih := ih rest.length (by simp) rest rfl (.node (.node u g s) p l) r
      simp only [splayUp, q0, List.length_cons, Nat.cast_add, Nat.cast_one]
      change (2 * (rest.length + 1 + 1 : ℝ)) * Real.log 2 +
        2 * (q2 w (splayUp key (.node (.node u g s) p l) r rest) - q2 w (q0 A rest)) ≤
        6 * (Real.log (q1 w (q0 A rest)) - Real.log (q1 w (.node l key r))) +
        2 * Real.log 2
      change (2 * (rest.length : ℝ)) * Real.log 2 +
        2 * (q2 w (splayUp key (.node (.node u g s) p l) r rest) - q2 w (q0 B rest)) ≤
        6 * (Real.log (q1 w (q0 B rest)) - Real.log (q1 w B)) +
        2 * Real.log 2 at hih
      rw [hplug_w] at hih
      linarith
    | .fromLeft p s :: .fromRight u g :: rest =>
      subst hlen
      set A : OMA.S_wpc_dynamic_optimality.Tree α := .node u g (.node (.node l key r) p s)
      set B : OMA.S_wpc_dynamic_optimality.Tree α := .node (.node u g l) key (.node r p s)
      have hBA : q1 w B = q1 w A := by simp only [A, B, q1]; ring
      have hstep := q20 w hw l r s u key p g
      have hplug_sub := q16 w rest A B hBA
      have hplug_w := q15 w rest A B hBA
      have hih := ih rest.length (by simp) rest rfl (.node u g l) (.node r p s)
      simp only [splayUp, q0, List.length_cons, Nat.cast_add, Nat.cast_one]
      change (2 * (rest.length + 1 + 1 : ℝ)) * Real.log 2 +
        2 * (q2 w (splayUp key (.node u g l) (.node r p s) rest) - q2 w (q0 A rest)) ≤
        6 * (Real.log (q1 w (q0 A rest)) - Real.log (q1 w (.node l key r))) +
        2 * Real.log 2
      change (2 * (rest.length : ℝ)) * Real.log 2 +
        2 * (q2 w (splayUp key (.node u g l) (.node r p s) rest) - q2 w (q0 B rest)) ≤
        6 * (Real.log (q1 w (q0 B rest)) - Real.log (q1 w B)) +
        2 * Real.log 2 at hih
      rw [hplug_w] at hih
      linarith
    | .fromRight s p :: .fromLeft g u :: rest =>
      subst hlen
      set A : OMA.S_wpc_dynamic_optimality.Tree α := .node (.node s p (.node l key r)) g u
      set B : OMA.S_wpc_dynamic_optimality.Tree α := .node (.node s p l) key (.node r g u)
      have hBA : q1 w B = q1 w A := by simp only [A, B, q1]; ring
      have hstep := q21 w hw l r s u key p g
      have hplug_sub := q16 w rest A B hBA
      have hplug_w := q15 w rest A B hBA
      have hih := ih rest.length (by simp) rest rfl (.node s p l) (.node r g u)
      simp only [splayUp, q0, List.length_cons, Nat.cast_add, Nat.cast_one]
      change (2 * (rest.length + 1 + 1 : ℝ)) * Real.log 2 +
        2 * (q2 w (splayUp key (.node s p l) (.node r g u) rest) - q2 w (q0 A rest)) ≤
        6 * (Real.log (q1 w (q0 A rest)) - Real.log (q1 w (.node l key r))) +
        2 * Real.log 2
      change (2 * (rest.length : ℝ)) * Real.log 2 +
        2 * (q2 w (splayUp key (.node s p l) (.node r g u) rest) - q2 w (q0 B rest)) ≤
        6 * (Real.log (q1 w (q0 B rest)) - Real.log (q1 w B)) +
        2 * Real.log 2 at hih
      rw [hplug_w] at hih
      linarith

private lemma q23 {α : Type} (w : α → ℝ) (hw : ∀ x, 0 < w x) (W : ℝ) :
    ∀ t : OMA.S_wpc_dynamic_optimality.Tree α, q1 w t ≤ W →
      q2 w t ≤ (t.inorder.length : ℝ) * Real.log W
  | .empty, _ => by simp [q2, OMA.S_wpc_dynamic_optimality.Tree.inorder]
  | .node l k r, hle => by
      have hl_le : q1 w l ≤ W := by
        simp only [q1] at hle
        linarith [hw k, q12 w hw r]
      have hr_le : q1 w r ≤ W := by
        simp only [q1] at hle
        linarith [hw k, q12 w hw l]
      have ihl := q23 w hw W l hl_le
      have ihr := q23 w hw W r hr_le
      have hlog : Real.log (q1 w (.node l k r)) ≤ Real.log W :=
        Real.log_le_log (q13 w hw l k r) hle
      simp only [q2, OMA.S_wpc_dynamic_optimality.Tree.inorder, List.length_append,
        List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

private lemma q24 {α : Type} (w : α → ℝ) (hw : ∀ x, 0 < w x) :
    ∀ t : OMA.S_wpc_dynamic_optimality.Tree α,
      (t.inorder.map fun x => Real.log (w x)).sum ≤ q2 w t
  | .empty => by simp [q2, OMA.S_wpc_dynamic_optimality.Tree.inorder]
  | .node l k r => by
      have ihl := q24 w hw l
      have ihr := q24 w hw r
      have hk_le : w k ≤ q1 w (.node l k r) := by
        simp only [q1]
        linarith [q12 w hw l, q12 w hw r]
      have hlog : Real.log (w k) ≤ Real.log (q1 w (.node l k r)) :=
        Real.log_le_log (hw k) hk_le
      simp only [OMA.S_wpc_dynamic_optimality.Tree.inorder, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons, q2]
      linarith

private lemma q25 {n : ℕ} (w : Fin n → ℝ) (hw : ∀ x, 0 < w x)
    (hW : ((List.finRange n).map w).sum ≤ 2) :
    ∀ (requests : List (Fin n)) (t : OMA.S_wpc_dynamic_optimality.Tree (Fin n)) (cost : ℕ),
      IsBST t → splayCost requests t = some cost →
      ∃ finalTree : OMA.S_wpc_dynamic_optimality.Tree (Fin n), IsBST finalTree ∧
        (cost : ℝ) * Real.log 2 + 2 * (q2 w finalTree - q2 w t) ≤
          (requests.map fun x => 3 * Real.log 2 + 6 * (Real.log 2 - Real.log (w x))).sum
  | [], t, cost, hbst, hcost => by
      simp only [splayCost, Option.some.injEq] at hcost
      subst hcost
      exact ⟨t, hbst, by simp⟩
  | target :: rest, t, cost, hbst, hcost => by
      cases hsearch : search target t [] with
      | none => simp [splayCost, hsearch] at hcost
      | some hit =>
        set next := splayUp hit.key hit.left hit.right hit.ancestors
        cases hrem : splayCost rest next with
        | none => simp [splayCost, hsearch, hrem, next] at hcost
        | some rem =>
          simp [splayCost, hsearch, hrem, next] at hcost
          have hplug : q0 (.node hit.left hit.key hit.right) hit.ancestors = t :=
            q6 target t [] hit hsearch
          have hkey : hit.key = target := q7 target t [] hit hsearch
          have hnext_bst : IsBST next := by
            unfold IsBST
            rw [q5, hplug]
            exact hbst
          obtain ⟨finalTree, hfinal_bst, hih⟩ :=
            q25 w hw hW rest next rem hnext_bst hrem
          have hacc := q22 w hw hit.key hit.ancestors hit.left hit.right
          rw [hplug] at hacc
          have ht_weight : q1 w t ≤ 2 := by
            rw [q11, hbst]
            exact hW
          have hXpos : 0 < q1 w (.node hit.left hit.key hit.right) :=
            q13 w hw hit.left hit.key hit.right
          have ht_pos : 0 < q1 w t := by
            rw [← hplug]
            exact lt_of_lt_of_le hXpos (q14 w hw hit.ancestors _)
          have hlog_t : Real.log (q1 w t) ≤ Real.log 2 :=
            Real.log_le_log ht_pos ht_weight
          have hkey_le : w target ≤ q1 w (.node hit.left hit.key hit.right) := by
            rw [← hkey]
            simp only [q1]
            linarith [q12 w hw hit.left, q12 w hw hit.right]
          have hlog_key : Real.log (w target) ≤ Real.log (q1 w (.node hit.left hit.key hit.right)) :=
            Real.log_le_log (hw target) hkey_le
          refine ⟨finalTree, hfinal_bst, ?_⟩
          rw [← hcost]
          simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
            Nat.cast_ofNat]
          linarith

private lemma q26 {α : Type} [DecidableEq α] (f : α → ℕ) :
    ∀ (l req : List α), l.Nodup → (∀ x ∈ l, x ∈ req) →
      (l.map f).sum ≤ (req.map f).sum
  | [], req, _, _ => by simp
  | a :: l', req, hnd, hsub => by
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨ha_not_mem, hl'_nd⟩
      have ha_req : a ∈ req := hsub a List.mem_cons_self
      have hsub' : ∀ x ∈ l', x ∈ req.erase a := by
        intro x hx
        have hne : x ≠ a := fun heq => ha_not_mem (heq ▸ hx)
        exact List.mem_erase_of_ne hne |>.mpr (hsub x (List.mem_cons_of_mem a hx))
      have hih := q26 f l' (req.erase a) hl'_nd hsub'
      have herase_sum : (req.map f).sum = f a + ((req.erase a).map f).sum := by
        have hperm : req.Perm (a :: req.erase a) := List.perm_cons_erase ha_req
        simpa [List.map_cons, List.sum_cons] using (hperm.map f).sum_eq
      simp only [List.map_cons, List.sum_cons]
      omega

private lemma q27 (d : ℕ) :
    Real.log ((1 / 4 : ℝ) ^ d) = -(2 * (d : ℝ)) * Real.log 2 := by
  rw [Real.log_pow]
  have h14 : (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ := by norm_num
  rw [h14, Real.log_inv, Real.log_pow]
  push_cast
  ring

private lemma q28 {α : Type} (f g : α → ℝ) (l : List α)
    (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a List.mem_cons_self
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    linarith

private lemma q29 {α : Type} (f : α → ℝ) (c : ℝ) (l : List α) :
    (l.map fun x => f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private lemma q30 {α : Type} (f g : α → ℝ) (l : List α) :
    (l.map fun x => f x - g x).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private lemma q31 {α : Type} (f : α → ℕ) (l : List α) :
    (l.map fun x => (f x : ℝ)).sum = ((l.map f).sum : ℝ) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.cast_add]

end SplayStaticOptimality

open SplayStaticOptimality in
theorem OMA.solution : OMA.R_wpc_dynamic_optimality_R3.H1 := by
  refine ⟨16, 0, by norm_num, ?_⟩
  intro n initial staticTree requests cost hinit hstat hsurj hcost
  let d : Fin n → ℕ := q3 staticTree []
  let w : Fin n → ℝ := fun x => (1 / 4 : ℝ) ^ d x
  have hw : ∀ x : Fin n, 0 < w x := fun x => by dsimp [w]; positivity
  have hstat_sort : staticTree.inorder.Pairwise (· < ·) := by
    rw [hstat]
    exact q8 n
  have hW : ((List.finRange n).map w).sum ≤ 2 := by
    have hk := q10 staticTree hstat_sort []
    rw [hstat] at hk
    simpa [w, d] using hk
  obtain ⟨finalTree, hfinal_bst, hamort⟩ :=
    q25 w hw hW requests initial cost hinit hcost
  have hpot_init : q2 w initial ≤ (n : ℝ) * Real.log 2 := by
    have hle := q23 w hw 2 initial (by rw [q11, hinit]; exact hW)
    rw [hinit, List.length_finRange] at hle
    exact hle
  have hpot_final : ((List.finRange n).map fun x => Real.log (w x)).sum ≤ q2 w finalTree := by
    have hle := q24 w hw finalTree
    rw [hfinal_bst] at hle
    exact hle
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpot_diff :
      2 * (q2 w initial - q2 w finalTree) ≤
        4 * (((List.finRange n).map fun x => 1 + d x).sum : ℝ) * Real.log 2 := by
    have hconst : ((List.finRange n).map fun _ => Real.log 2).sum = (n : ℝ) * Real.log 2 := by
      simp [List.sum_replicate, nsmul_eq_mul]
    have h1 : q2 w initial - q2 w finalTree ≤
        ((List.finRange n).map fun x => Real.log 2 - Real.log (w x)).sum := by
      rw [q30, hconst]
      linarith
    have h2 :
        ((List.finRange n).map fun x => Real.log 2 - Real.log (w x)).sum ≤
          ((List.finRange n).map fun x => (2 * ((1 + d x : ℕ) : ℝ)) * Real.log 2).sum := by
      apply q28
      intro x _
      dsimp [w]
      rw [q27]
      push_cast
      nlinarith
    have h3 :
        ((List.finRange n).map fun x => (2 * ((1 + d x : ℕ) : ℝ)) * Real.log 2).sum =
          2 * (((List.finRange n).map fun x => 1 + d x).sum : ℝ) * Real.log 2 := by
      rw [q29]
      have hpull :
          ((List.finRange n).map fun x => 2 * ((1 + d x : ℕ) : ℝ)).sum =
            2 * ((List.finRange n).map fun x => ((1 + d x : ℕ) : ℝ)).sum := by
        have := q29 (fun x => ((1 + d x : ℕ) : ℝ)) 2 (List.finRange n)
        simpa [mul_comm] using this
      rw [hpull, q31]
    linarith
  have hreq_sum :
      (requests.map fun x => 3 * Real.log 2 + 6 * (Real.log 2 - Real.log (w x))).sum ≤
        12 * ((requests.map fun x => 1 + d x).sum : ℝ) * Real.log 2 := by
    have h1 :
        (requests.map fun x => 3 * Real.log 2 + 6 * (Real.log 2 - Real.log (w x))).sum ≤
          (requests.map fun x => (12 * ((1 + d x : ℕ) : ℝ)) * Real.log 2).sum := by
      apply q28
      intro x _
      dsimp [w]
      rw [q27]
      push_cast
      nlinarith
    have h2 :
        (requests.map fun x => (12 * ((1 + d x : ℕ) : ℝ)) * Real.log 2).sum =
          12 * ((requests.map fun x => 1 + d x).sum : ℝ) * Real.log 2 := by
      rw [q29]
      have hpull :
          (requests.map fun x => 12 * ((1 + d x : ℕ) : ℝ)).sum =
            12 * (requests.map fun x => ((1 + d x : ℕ) : ℝ)).sum := by
        have := q29 (fun x => ((1 + d x : ℕ) : ℝ)) 12 requests
        simpa [mul_comm] using this
      rw [hpull, q31]
    linarith
  have hfin_le_req :
      ((List.finRange n).map fun x => 1 + d x).sum ≤ (requests.map fun x => 1 + d x).sum :=
    q26 (fun x => 1 + d x) (List.finRange n) requests
      (List.nodup_finRange n) (fun x _ => hsurj x)
  have hfin_le_req_real :
      (((List.finRange n).map fun x => 1 + d x).sum : ℝ) ≤
        ((requests.map fun x => 1 + d x).sum : ℝ) := by
    exact_mod_cast hfin_le_req
  have hstatic_eq :
      (requests.map fun x =>
        ((search x staticTree []).map fun hit => 1 + hit.ancestors.length).getD 0).sum =
      (requests.map fun x => 1 + d x).sum := by
    congr 1
    apply List.map_congr_left
    intro x _
    have hmem : x ∈ staticTree.inorder := by rw [hstat]; exact List.mem_finRange x
    obtain ⟨hit, hhit⟩ := q9 x staticTree hstat_sort hmem []
    simp [d, q3, hhit]
  have hreal :
      (cost : ℝ) * Real.log 2 ≤
        16 * ((requests.map fun x => 1 + d x).sum : ℝ) * Real.log 2 := by
    nlinarith
  have hreal' : (cost : ℝ) ≤ (16 * (requests.map fun x => 1 + d x).sum : ℝ) := by
    have : (cost : ℝ) ≤ 16 * ((requests.map fun x => 1 + d x).sum : ℝ) :=
      le_of_mul_le_mul_right hreal hlog2
    simpa [Nat.cast_mul] using this
  have hnat : cost ≤ 16 * (requests.map fun x => 1 + d x).sum := by
    exact_mod_cast hreal'
  rw [hstatic_eq]
  omega
