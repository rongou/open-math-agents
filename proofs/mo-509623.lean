import OMAStatements.S_mo_509623

-- Problem: To find an Algorithm to partition a given convex polygon into n convex pieces all of same diameter
-- Upstream: formal-conjectures statements/mo-509623.lean:0 (declaration OMA.S_mo_509623.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
-- The target is the exact upstream statement.

namespace OMA.S_mo_509623.Aux
open OMA.S_mo_509623

/-- The trivial partition: for `n = 1` the polygon itself is an equal-diameter partition. -/
theorem single_piece (v : List Plane) (hv : IsInputPolygon v) :
    EqualDiameterPartition v 1 (fun _ => v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Set.iUnion_const _
  · intro _
    exact hv.2.1
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  · intro _ _
    rfl

/-- The diameter of a polygon equals the diameter of its finite vertex set. -/
theorem diam_hull (v : List Plane) :
    Metric.diam (hull v) = Metric.diam {p | p ∈ v} := by
  unfold hull
  exact convexHull_diam _

/-- Running `a + b` steps is running `a` steps and then `b` steps. -/
theorem run_add (program : List Instruction) (a b : ℕ) (s : State) :
    run program (a + b) s = (run program a s).bind (run program b) := by
  induction a generalizing s with
  | zero => simp [run]
  | succ a ih =>
    rw [Nat.add_right_comm]
    simp only [run]
    cases h : step program s with
    | none => simp
    | some s' => simpa using ih s'

/-- Larger budgets preserve `ComputesWithin`. -/
theorem computesWithin_mono {program : List Instruction} {input output : List ℝ}
    {b b' : ℕ} (hb : b ≤ b') (h : ComputesWithin program input output b) :
    ComputesWithin program input output b' := by
  obtain ⟨t, ht, s, hs⟩ := h
  exact ⟨t, ht.trans hb, s, hs⟩

def copyProg : List Instruction :=
  [.right, .arithmetic .add (-1) 0 0, .constant (-2) 1, .arithmetic .add (-1) (-1) (-2),
   .emit 0, .right, .constant (-1) 1, .arithmetic .sub (-1) (-2) (-1),
   .constant (-2) (1/2), .arithmetic .sub (-2) (-1) (-2), .negative (-2) 11 4, .halt]

theorem loop_step (s : State) (hpc : s.pc = 4) :
    ∃ s', run copyProg 7 s = some s' ∧ s'.head = s.head + 1 ∧
      (∀ j : ℕ, s'.tape (s'.head + j) = s.tape (s.head + 1 + j)) ∧
      s'.tape (s'.head - 1) = s.tape (s.head - 1) - 1 ∧
      s'.outputRev = s.tape s.head :: s.outputRev ∧
      s'.pc = (if s.tape (s.head - 1) - 1 - 1/2 < 0 then 11 else 4) := by
  obtain ⟨pc, h, T, o⟩ := s
  simp only at hpc
  subst hpc
  have e1 : h + 1 + -2 = h - 1 := by ring
  have e2 : h - 1 ≠ h := by omega
  have e3 : h ≠ h - 1 := by omega
  simp [run, step, copyProg, writeCell, readCell, scalarOp, Function.update_apply, e1, e2, e3]
  intro j
  have f1 : h + 1 + (j : ℤ) ≠ h - 1 := by omega
  have f2 : h + 1 + (j : ℤ) ≠ h := by omega
  simp [f1, f2]

theorem take_succ_rev (W : List ℝ) (k : ℕ) (hk : k < W.length) :
    W.getD k 0 :: (W.take k).reverse = (W.take (k + 1)).reverse := by
  rw [List.take_add_one, List.reverse_append]
  simp [List.getElem?_eq_getElem hk]

theorem loop (W : List ℝ) : ∀ (r k : ℕ) (s : State), s.pc = 4 →
    (∀ j : ℕ, s.tape (s.head + j) = W.getD (k + j) 0) →
    s.tape (s.head - 1) = (W.length : ℝ) - k →
    s.outputRev = (W.take k).reverse → k + r + 1 = W.length →
    ∃ s', run copyProg (7 * (r + 1)) s = some s' ∧ s'.pc = 11 ∧ s'.outputRev = W.reverse := by
  intro r
  induction r with
  | zero =>
    intro k s hpc hT hc ho hk
    obtain ⟨s', hrun, hh, hT', hc', ho', hpc'⟩ := loop_step s hpc
    refine ⟨s', by simpa using hrun, ?_, ?_⟩
    · rw [hpc', hc]
      have : (W.length : ℝ) = k + 1 := by exact_mod_cast hk.symm
      rw [if_pos (by rw [this]; norm_num)]
    · rw [ho', ho]
      have h0 := hT 0
      simp only [Nat.cast_zero, add_zero] at h0
      rw [h0, take_succ_rev W k (by omega), hk, List.take_length]
  | succ r ih =>
    intro k s hpc hT hc ho hk
    obtain ⟨s', hrun, hh, hT', hc', ho', hpc'⟩ := loop_step s hpc
    have hk1 : k < W.length := by omega
    have h0 := hT 0
    simp only [Nat.cast_zero, add_zero] at h0
    obtain ⟨s'', h2, h3, h4⟩ := ih (k + 1) s' (by
        rw [hpc', hc]
        have : (W.length : ℝ) ≥ k + 2 := by exact_mod_cast (show W.length ≥ k + 2 by omega)
        rw [if_neg (by push_cast; linarith)])
      (by
        intro j
        rw [hT', show s.head + 1 + (j : ℤ) = s.head + ((1 + j : ℕ) : ℤ) by push_cast; ring, hT]
        congr 1; omega)
      (by rw [hc', hc]; push_cast; ring)
      (by rw [ho', h0, ho, take_succ_rev W k hk1])
      (by omega)
    refine ⟨s'', ?_, h3, h4⟩
    rw [show 7 * (r + 1 + 1) = 7 + 7 * (r + 1) by ring, run_add, hrun]
    simpa using h2

theorem setup (a b : ℝ) (rest : List ℝ) : ∃ s, run copyProg 4 (initial (a :: b :: rest)) = some s ∧
    s.pc = 4 ∧ (∀ j : ℕ, s.tape (s.head + j) = (b :: rest).getD j 0) ∧
    s.tape (s.head - 1) = b + b + 1 ∧ s.outputRev = [] := by
  simp [run, step, copyProg, writeCell, readCell, scalarOp, initial, Function.update_apply]
  intro j
  have h1 : (1 : ℤ) + j ≠ 0 := by omega
  have h2 : (1 : ℤ) + j ≠ -1 := by omega
  have h3 : (0 : ℤ) ≤ 1 + j := by omega
  have h4 : ((1 : ℤ) + j).toNat = j + 1 := by omega
  simp [h1, h2, h3, h4]

theorem vertices_length (v : List Plane) : (vertices v).length = 2 * v.length + 1 := by
  induction v with
  | nil => simp [vertices]
  | cons p v ih =>
    simp [vertices] at ih ⊢
    omega

theorem copy_correct (a b : ℝ) (rest : List ℝ) (hlen : ((b :: rest).length : ℝ) = b + b + 1) :
    ComputesWithin copyProg (a :: b :: rest) (b :: rest) (4 + 7 * (b :: rest).length) := by
  obtain ⟨s, hs, hpc, hT, hc, ho⟩ := setup a b rest
  obtain ⟨s', h1, h2, h3⟩ := loop (b :: rest) rest.length 0 s hpc
    (by intro j; rw [hT]; simp) (by rw [hc, hlen]; simp) (by rw [ho]; simp) (by simp)
  refine ⟨4 + 7 * (rest.length + 1), by simp, s', ?_, ?_, ?_⟩
  · rw [run_add, hs]
    simpa using h1
  · rw [h2]; rfl
  · rw [h3, List.reverse_reverse]

theorem main_n1 : ∃ (program : List Instruction) (C k : ℕ), ∀ (v : List Plane),
    IsInputPolygon v → ∃ pieces : Fin 1 → List Plane,
      EqualDiameterPartition v 1 pieces ∧
      ComputesWithin program (((1 : ℕ) : ℝ) :: vertices v)
        ((List.ofFn pieces).flatMap vertices) (C * (v.length + 1 + 1) ^ k) := by
  refine ⟨copyProg, 25, 1, fun v hv => ⟨fun _ => v, single_piece v hv, ?_⟩⟩
  have hout : (List.ofFn (fun _ : Fin 1 => v)).flatMap vertices = vertices v := by simp
  rw [hout]
  have hc := copy_correct ((1 : ℕ) : ℝ) (v.length : ℝ) (v.flatMap (fun p => [p 0, p 1])) (by
    have := vertices_length v
    simp only [vertices] at this
    rw [this]; push_cast; ring)
  refine computesWithin_mono ?_ hc
  have := vertices_length v
  simp only [vertices] at this
  rw [this]
  nlinarith

def shiftI (d : ℕ) : Instruction → Instruction
  | .negative a y n => .negative a (y + d) (n + d)
  | i => i

def shiftS (d : ℕ) (s : State) : State := { s with pc := s.pc + d }

theorem comb_get (L Q R : List Instruction) (i : ℕ) (ins : Instruction) (h : Q[i]? = some ins) :
    (L ++ Q.map (shiftI L.length) ++ R)[i + L.length]? = some (shiftI L.length ins) := by
  have hi : i < Q.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at h
    exact absurd h (by simp)
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel,
    List.getElem?_append_left (by simpa using hi)]
  simp [h]

theorem step_shift (L Q R : List Instruction) (s s' : State) (h : step Q s = some s') :
    step (L ++ Q.map (shiftI L.length) ++ R) (shiftS L.length s) = some (shiftS L.length s') := by
  obtain ⟨pc, hd, T, o⟩ := s
  cases hq : Q[pc]? with
  | none => simp [step, hq] at h
  | some ins =>
    have hc := comb_get L Q R pc ins hq
    simp only [shiftS] at hc ⊢
    simp only [step, hc, Option.bind_some]
    simp only [step, hq, Option.bind_some] at h
    cases ins with
    | constant d q =>
      simp at h; subst h
      simp [shiftI, writeCell, Nat.add_right_comm]
    | arithmetic op d x y =>
      cases hr : scalarOp op (readCell ⟨pc, hd, T, o⟩ x) (readCell ⟨pc, hd, T, o⟩ y) with
      | none => simp [hr] at h
      | some r =>
        simp [hr] at h; subst h
        simp [shiftI, writeCell, readCell, Nat.add_right_comm] at hr ⊢
        simp [hr]
    | root d cs i =>
      cases hr : indexedRoot (cs.map (readCell ⟨pc, hd, T, o⟩)) i with
      | none => simp [hr] at h
      | some r =>
        simp [hr] at h; subst h
        have : cs.map (readCell ⟨pc + L.length, hd, T, o⟩) = cs.map (readCell ⟨pc, hd, T, o⟩) := rfl
        simp [shiftI, writeCell, Nat.add_right_comm, this, hr]
    | negative x y n =>
      simp at h; subst h
      simp only [shiftI, readCell, Option.some.injEq, State.mk.injEq]
      by_cases hneg : T (hd + x) < 0 <;> simp [hneg]
    | left =>
      simp at h; subst h
      simp [shiftI, Nat.add_right_comm]
    | right =>
      simp at h; subst h
      simp [shiftI, Nat.add_right_comm]
    | emit x =>
      simp at h; subst h
      simp [shiftI, readCell, Nat.add_right_comm]
    | halt => simp at h


theorem run_shift (L Q R : List Instruction) : ∀ (t : ℕ) (s s' : State), run Q t s = some s' →
    run (L ++ Q.map (shiftI L.length) ++ R) t (shiftS L.length s) = some (shiftS L.length s') := by
  intro t
  induction t with
  | zero =>
    intro s s' h
    simp only [run, Option.some.injEq] at h ⊢
    rw [h]
  | succ t ih =>
    intro s s' h
    simp only [run] at h ⊢
    cases hs : step Q s with
    | none => simp [hs] at h
    | some s1 =>
      rw [hs, Option.bind_some] at h
      rw [step_shift L Q R s s1 hs, Option.bind_some]
      exact ih s1 s' h

theorem computes_shift (L Q R : List Instruction) (input output : List ℝ) (b c : ℕ)
    (hpre : run (L ++ Q.map (shiftI L.length) ++ R) c (initial input) =
      some (shiftS L.length (initial input)))
    (h : ComputesWithin Q input output b) :
    ComputesWithin (L ++ Q.map (shiftI L.length) ++ R) input output (c + b) := by
  obtain ⟨t, ht, s, hrun, hhalt, hout⟩ := h
  refine ⟨c + t, by omega, shiftS L.length s, ?_, ?_, hout⟩
  · rw [run_add, hpre, Option.bind_some]
    exact run_shift L Q R t _ _ hrun
  · have := comb_get L Q R s.pc .halt hhalt
    simpa [shiftS, shiftI] using this

def pre : List Instruction :=
  [.constant (-1) (3/2), .arithmetic .sub (-1) 0 (-1), .negative (-1) 3 5, .constant (-1) 0,
   .negative 0 7 7, .constant (-1) 0, .negative 0 19 19]

def preCopy : List Instruction := pre ++ copyProg.map (shiftI pre.length)

theorem preCopy_length : preCopy.length = 19 := by
  simp [preCopy, pre, copyProg]

def combProg (P : List Instruction) : List Instruction :=
  preCopy ++ P.map (shiftI preCopy.length)

theorem pre_one (P : List Instruction) (x : ℝ) (rest : List ℝ) (hx : x - 3/2 < 0) :
    run (combProg P) 5 (initial (x :: rest)) = some (shiftS 7 (initial (x :: rest))) := by
  simp [run, step, combProg, preCopy, pre, writeCell, readCell, scalarOp, shiftS, hx, initial]

theorem pre_two (P : List Instruction) (x : ℝ) (rest : List ℝ) (hx : ¬ x - 3/2 < 0) :
    run (combProg P) 5 (initial (x :: rest)) = some (shiftS 19 (initial (x :: rest))) := by
  simp [run, step, combProg, preCopy, pre, writeCell, readCell, scalarOp, shiftS, hx, initial]


theorem combProg_eq (P : List Instruction) :
    combProg P = preCopy ++ P.map (shiftI preCopy.length) ++ [] := by
  simp [combProg]

/-- Reduction: the full statement follows from the `n ≥ 2` case. -/
theorem reduce_to_two
    (H : ∃ (program : List Instruction) (C k : ℕ), ∀ (v : List Plane) (n : ℕ),
      IsInputPolygon v → 2 ≤ n → ∃ pieces : Fin n → List Plane,
        EqualDiameterPartition v n pieces ∧
        ComputesWithin program ((n : ℝ) :: vertices v)
          ((List.ofFn pieces).flatMap vertices) (C * (v.length + n + 1) ^ k)) :
    ∃ (program : List Instruction) (C k : ℕ), ∀ (v : List Plane) (n : ℕ),
      IsInputPolygon v → 0 < n → ∃ pieces : Fin n → List Plane,
        EqualDiameterPartition v n pieces ∧
        ComputesWithin program ((n : ℝ) :: vertices v)
          ((List.ofFn pieces).flatMap vertices) (C * (v.length + n + 1) ^ k) := by
  obtain ⟨P, C, k, hP⟩ := H
  refine ⟨combProg P, C + 30, k + 1, fun v n hv hn => ?_⟩
  have hB : 1 ≤ v.length + n + 1 := by omega
  have hk1 : (v.length + n + 1) ^ k ≤ (v.length + n + 1) ^ (k + 1) :=
    Nat.pow_le_pow_right hB (by omega)
  have hk2 : (v.length + n + 1) ^ 1 ≤ (v.length + n + 1) ^ (k + 1) :=
    Nat.pow_le_pow_right hB (by omega)
  rw [pow_one] at hk2
  rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
  · refine ⟨fun _ => v, single_piece v hv, ?_⟩
    have hout : (List.ofFn (fun _ : Fin 1 => v)).flatMap vertices = vertices v := by simp
    rw [hout]
    have hlen := vertices_length v
    simp only [vertices] at hlen
    have hc := copy_correct ((1 : ℕ) : ℝ) (v.length : ℝ) (v.flatMap (fun p => [p 0, p 1])) (by
      rw [hlen]; push_cast; ring)
    have hs := computes_shift pre copyProg (P.map (shiftI preCopy.length)) _ _ _ 5
      (pre_one P _ _ (by norm_num)) hc
    have hcp : pre ++ copyProg.map (shiftI pre.length) ++ P.map (shiftI preCopy.length) =
        combProg P := rfl
    rw [hcp] at hs
    refine computesWithin_mono ?_ hs
    rw [hlen]
    nlinarith
  · obtain ⟨pieces, hpart, hcomp⟩ := hP v n hv h2
    refine ⟨pieces, hpart, ?_⟩
    have hx : ¬ ((n : ℕ) : ℝ) - 3/2 < 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast h2
      linarith
    have hpre := pre_two P (n : ℝ) (vertices v) hx
    rw [combProg_eq, ← preCopy_length] at hpre
    have hs := computes_shift preCopy P [] _ _ _ 5 hpre hcomp
    rw [← combProg_eq] at hs
    refine computesWithin_mono ?_ hs
    nlinarith

/-- Diameter certificate for a piece: an attained vertex pair at distance `D` and no longer pair. -/
theorem diam_hull_eq_of_pair (w : List Plane) (D : ℝ) (p q : Plane) (hp : p ∈ w) (hq : q ∈ w)
    (hpq : dist p q = D) (hle : ∀ a ∈ w, ∀ b ∈ w, dist a b ≤ D) :
    Metric.diam (hull w) = D := by
  rw [diam_hull]
  have hfin : ({x | x ∈ w} : Set Plane).Finite := w.finite_toSet
  apply le_antisymm
  · exact Metric.diam_le_of_forall_dist_le (hpq ▸ dist_nonneg) (fun a ha b hb => hle a ha b hb)
  · rw [← hpq]
    exact Metric.dist_le_diam_of_mem hfin.isBounded hp hq


open Set

noncomputable def mix (x y : Plane) (t : ℝ) : Plane := (1-t) • x + t • y

@[simp] theorem mix_zero (x y : Plane) : mix x y 0 = x := by simp [mix]
@[simp] theorem mix_one (x y : Plane) : mix x y 1 = y := by simp [mix]

theorem mix_mem {s : Set Plane} (hs : Convex ℝ s) {x y : Plane} (hx : x ∈ s) (hy : y ∈ s)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : mix x y t ∈ s :=
  hs hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

noncomputable def side (a b x : Plane) : ℝ :=
  (b 0 - a 0) * (x 1 - a 1) - (b 1 - a 1) * (x 0 - a 0)

@[simp] theorem side_l (a b : Plane) : side a b a = 0 := by simp [side]
@[simp] theorem side_r (a b : Plane) : side a b b = 0 := by unfold side; ring
@[simp] theorem side_self (a b : Plane) : side a a b = 0 := by simp [side]
theorem side_rev (a b c : Plane) : side b a c = -side a b c := by unfold side; ring
theorem side_rot (a b c : Plane) : side b c a = side a b c := by unfold side; ring

theorem side_mix (a b x y : Plane) (t : ℝ) :
    side a b (mix x y t) = (1-t) * side a b x + t * side a b y := by
  simp [side, mix]
  ring

theorem side_mix_l (x y a b : Plane) (t : ℝ) :
    side (mix x y t) a b = (1-t) * side x a b + t * side y a b := by
  simp [side, mix]
  ring

theorem side_mix_r (a x y b : Plane) (t : ℝ) :
    side a (mix x y t) b = (1-t) * side a x b + t * side a y b := by
  simp [side, mix]
  ring

theorem side_cont (a b : Plane) : Continuous (side a b) := by
  unfold side
  fun_prop

theorem side_conv (a b : Plane) : Convex ℝ {x | side a b x ≤ 0} := by
  intro x hx y hy s t hs ht hst
  change side a b x ≤ 0 at hx
  change side a b y ≤ 0 at hy
  change side a b (s • x + t • y) ≤ 0
  rw [show s • x + t • y = mix x y t by unfold mix; rw [show 1-t = s by linarith],
    side_mix, show 1-t = s by linarith]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hs hx) (mul_nonpos_of_nonneg_of_nonpos ht hy)

theorem side_hull {a b : Plane} {s : Set Plane} (h : ∀ x ∈ s, side a b x ≤ 0) :
    ∀ x ∈ convexHull ℝ s, side a b x ≤ 0 :=
  fun _ hx => convexHull_min (fun x hx => h x hx) (side_conv a b) hx

theorem flat_mix {a b x : Plane} (hab : a ≠ b) (hx : side a b x = 0) :
    ∃ t, mix a b t = x := by
  unfold side at hx
  by_cases h0 : b 0 - a 0 = 0
  · have h1 : b 1 - a 1 ≠ 0 := by
      intro h1
      apply hab
      ext i
      fin_cases i
      · exact (sub_eq_zero.mp h0).symm
      · exact (sub_eq_zero.mp h1).symm
    rw [h0, zero_mul, zero_sub, neg_eq_zero] at hx
    have he := (mul_eq_zero.mp hx).resolve_left h1
    refine ⟨(x 1 - a 1) / (b 1 - a 1), ?_⟩
    ext i
    fin_cases i
    · simp [mix, sub_eq_zero.mp h0, sub_eq_zero.mp he]
      <;> ring
    · simp [mix]
      field_simp
      <;> ring
  · refine ⟨(x 0 - a 0) / (b 0 - a 0), ?_⟩
    ext i
    fin_cases i
    · simp [mix]
      field_simp
      <;> ring
    · simp [mix]
      field_simp
      <;> linarith

structure Chord (s : Set Plane) (a b : Plane) : Prop where
  left : a ∈ s
  right : b ∈ s
  ne : a ≠ b
  span : ∀ x ∈ s, side a b x = 0 → x ∈ segment ℝ a b

theorem chord_of_support {s : Set Plane} {a b u v w z : Plane}
    (ha : a ∈ s) (hb : b ∈ s)
    (hL : ∀ x ∈ s, side u v x ≤ 0) (hR : ∀ x ∈ s, side w z x ≤ 0)
    (h1 : side u v a = 0) (h2 : side u v b < 0)
    (h3 : side w z b = 0) (h4 : side w z a < 0) : Chord s a b := by
  have hn : a ≠ b := by rintro rfl; linarith
  refine ⟨ha, hb, hn, ?_⟩
  intro x hx he
  obtain ⟨t, rfl⟩ := flat_mix hn he
  have l := hL _ hx
  have r := hR _ hx
  rw [side_mix, h1] at l
  rw [side_mix, h3] at r
  rw [segment_eq_image]
  refine ⟨t, ⟨?_, ?_⟩, rfl⟩
  · by_contra! h
    linarith [mul_pos_of_neg_of_neg h h2]
  · by_contra! h
    linarith [mul_pos_of_neg_of_neg (show 1-t < 0 by linarith) h4]


theorem mix_prefix {x y : Plane} {t u : ℝ} (hu : 0 ≤ u) (htu : u ≤ t) :
    mix x y u ∈ segment ℝ x (mix x y t) := by
  by_cases ht : t = 0
  · have : u = 0 := by linarith
    simp [this, ht]
  have ht' : 0 < t := lt_of_le_of_ne (hu.trans htu) (Ne.symm ht)
  rw [segment_eq_image]
  refine ⟨u/t, ⟨div_nonneg hu ht'.le, (div_le_one ht').mpr htu⟩, ?_⟩
  change mix x (mix x y t) (u/t) = _
  ext i
  simp [mix]
  field_simp
  ring

theorem mix_swap (x y : Plane) (t : ℝ) : mix y x (1-t) = mix x y t := by
  simp [mix, add_comm]

theorem split_segment {x y z : Plane} (hz : z ∈ segment ℝ x y) :
    segment ℝ x y ⊆ segment ℝ x z ∪ segment ℝ z y := by
  rw [segment_eq_image] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  intro p hp
  rw [segment_eq_image] at hp
  obtain ⟨u, hu, rfl⟩ := hp
  change mix x y u ∈ segment ℝ x (mix x y t) ∪ segment ℝ (mix x y t) y
  rcases le_total u t with h|h
  · exact Or.inl (mix_prefix hu.1 h)
  · right
    rw [segment_symm, ← mix_swap x y t, ← mix_swap x y u]
    exact mix_prefix (sub_nonneg.mpr hu.2) (by linarith)

theorem no_flat_open {s : Set Plane} {a b y : Plane} (h : ∀ x ∈ s, side a b x = 0)
    (hy : side a b y ≠ 0) : ¬ (interior s).Nonempty := by
  rintro ⟨x,hx⟩
  have hx0 := h x (interior_subset hx)
  have hc : Continuous (mix x y) := by unfold mix; fun_prop
  have ho : IsOpen (mix x y ⁻¹' interior s) := isOpen_interior.preimage hc
  have hz : (0:ℝ) ∈ mix x y ⁻¹' interior s := by simpa using hx
  obtain ⟨ε, he, hb⟩ := Metric.isOpen_iff.mp ho _ hz
  have hp : mix x y (ε/2) ∈ interior s := by
    apply hb
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < ε/2)]
    linarith
  have hz' := h _ (interior_subset hp)
  rw [side_mix, hx0, mul_zero, zero_add] at hz'
  exact hy ((mul_eq_zero.mp hz').resolve_left (by positivity))

structure Split (s l r : Set Plane) : Prop where
  cover : l ∪ r = s
  disj : Disjoint (interior l) (interior r)
  fullL : (interior l).Nonempty
  fullR : (interior r).Nonempty

theorem Split.subL {s l r : Set Plane} (h : Split s l r) : l ⊆ s :=
  h.cover ▸ subset_union_left
theorem Split.subR {s l r : Set Plane} (h : Split s l r) : r ⊆ s :=
  h.cover ▸ subset_union_right

theorem full_cut {s l r : Set Plane} {a b : Plane} (hc : Convex ℝ s)
    (hs : (interior s).Nonempty) (he : l ∪ r = s)
    (hr : ∀ x ∈ r, side b a x ≤ 0) (hl : ∃ x ∈ l, side a b x < 0) :
    (interior l).Nonempty := by
  obtain ⟨x,hx,h⟩ := hl
  have hh : x ∈ closure (interior s) := by
    rw [hc.closure_interior_eq_closure_of_nonempty_interior hs]
    exact subset_closure (he ▸ (show x ∈ l ∪ r from Or.inl hx))
  have ho : IsOpen {p | side a b p < 0} := isOpen_lt (side_cont _ _) continuous_const
  have ht : {p | side a b p < 0} ∩ interior s ⊆ l := by
    rintro p ⟨hp,hp'⟩
    have hps := interior_subset hp'
    rw [← he] at hps
    exact hps.resolve_right (fun hp'' => by
      have h' := hr p hp''
      rw [side_rev] at h'
      exact not_lt_of_ge (neg_nonpos.mp h') hp)
  exact (mem_closure_iff.mp hh _ ho h).mono (interior_maximal ht (ho.inter isOpen_interior))

theorem chord_cut {s l r : Set Plane} {a b : Plane}
    (hs : (interior (convexHull ℝ s)).Nonempty) (hc : Chord (convexHull ℝ s) a b)
    (hcov : s ⊆ l ∪ r) (hsub : l ∪ r ⊆ convexHull ℝ s)
    (ha : a ∈ l ∩ r) (hb : b ∈ l ∩ r)
    (hl : ∀ x ∈ l, side a b x ≤ 0) (hr : ∀ x ∈ r, side b a x ≤ 0)
    (hL : ∃ x ∈ l, side a b x < 0) (hR : ∃ x ∈ r, side b a x < 0) :
    Split (convexHull ℝ s) (convexHull ℝ l) (convexHull ℝ r) := by
  have cs := convex_convexHull ℝ s
  have cl := convex_convexHull ℝ l
  have cr := convex_convexHull ℝ r
  have sl : convexHull ℝ l ⊆ convexHull ℝ s :=
    convexHull_min (subset_union_left.trans hsub) cs
  have sr : convexHull ℝ r ⊆ convexHull ℝ s :=
    convexHull_min (subset_union_right.trans hsub) cs
  have hle := side_hull hl
  have hre := side_hull hr
  have he : convexHull ℝ l ∪ convexHull ℝ r = convexHull ℝ s := by
    refine Subset.antisymm (union_subset sl sr) ?_
    intro p hp
    have hh := convexHull_mono (𝕜 := ℝ) hcov hp
    rw [convexHull_union ⟨a,ha.1⟩ ⟨a,ha.2⟩, mem_convexJoin] at hh
    obtain ⟨x,hx,y,hy,hp'⟩ := hh
    have h1 := hle x hx
    have h2 := hre y hy
    rw [side_rev] at h2
    have ht : Continuous fun t => side a b (mix x y t) :=
      (side_cont a b).comp (show Continuous (mix x y) by unfold mix; fun_prop)
    obtain ⟨t, ht', h0⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
      ht.continuousOn (show 0 ∈ Icc (side a b (mix x y 0)) (side a b (mix x y 1)) by
        simpa using And.intro h1 (neg_nonpos.mp h2))
    have hm : mix x y t ∈ segment ℝ x y := by rw [segment_eq_image]; exact ⟨t,ht',rfl⟩
    have hz := hc.span _ (cs.segment_subset (sl hx) (sr hy) hm) h0
    exact union_subset_union
      (cl.segment_subset hx (segment_subset_convexHull ha.1 hb.1 hz))
      (cr.segment_subset (segment_subset_convexHull ha.2 hb.2 hz) hy) (split_segment hm hp')
  have hL' : ∃ x ∈ convexHull ℝ l, side a b x < 0 := by
    obtain ⟨x,hx,h⟩ := hL
    exact ⟨x,subset_convexHull ℝ _ hx,h⟩
  have hR' : ∃ x ∈ convexHull ℝ r, side b a x < 0 := by
    obtain ⟨x,hx,h⟩ := hR
    exact ⟨x,subset_convexHull ℝ _ hx,h⟩
  refine ⟨he, ?_, full_cut cs hs he hre hL', full_cut cs hs ((union_comm _ _).trans he) hle hR'⟩
  obtain ⟨x,_,hx⟩ := hL
  rw [Set.disjoint_iff]
  intro p hp
  apply no_flat_open (s := convexHull ℝ l ∩ convexHull ℝ r) (a := a) (b := b) _ hx.ne
  · exact ⟨p, by rwa [interior_inter]⟩
  · rintro z ⟨hz,hz'⟩
    have h := hre _ hz'
    rw [side_rev] at h
    exact le_antisymm (hle _ hz) (neg_nonpos.mp h)


noncomputable def ds (a b : Plane) : ℝ := dist a b ^ 2

theorem ds_eq (a b : Plane) :
    ds a b = (a 0 - b 0)^2 + (a 1 - b 1)^2 := by
  simp [ds, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

@[simp] theorem ds_self (a : Plane) : ds a a = 0 := by simp [ds]
theorem ds_comm (a b : Plane) : ds a b = ds b a := by rw [ds, dist_comm]; rfl
theorem ds_pos {a b : Plane} (h : a ≠ b) : 0 < ds a b := pow_pos (dist_pos.mpr h) _
theorem ds_nn (a b : Plane) : 0 ≤ ds a b := sq_nonneg _

theorem ds_mix (x y z : Plane) (t : ℝ) :
    ds (mix x y t) z = (1-t) * ds x z + t * ds y z - t * (1-t) * ds x y := by
  simp [ds_eq, mix]
  ring

theorem ds_le_mix {x y z : Plane} {d t : ℝ} (hx : ds x z ≤ d) (hy : ds y z ≤ d)
    (ht : t ∈ Icc (0:ℝ) 1) : ds (mix x y t) z ≤ d := by
  rw [ds_mix]
  have hu := sub_nonneg.mpr ht.2
  nlinarith only [mul_le_mul_of_nonneg_left hx hu, mul_le_mul_of_nonneg_left hy ht.1,
    mul_nonneg (mul_nonneg ht.1 hu) (ds_nn x y)]

theorem ds_lt_mix {x y z : Plane} {d t : ℝ} (hx : ds x z ≤ d) (hy : ds y z ≤ d)
    (hne : x ≠ y) (ht : t ∈ Ioo (0:ℝ) 1) : ds (mix x y t) z < d := by
  rw [ds_mix]
  have hu := sub_pos.mpr ht.2
  nlinarith only [mul_le_mul_of_nonneg_left hx hu.le, mul_le_mul_of_nonneg_left hy ht.1.le,
    mul_pos (mul_pos ht.1 hu) (ds_pos hne)]

noncomputable def along (a b x : Plane) : ℝ :=
  (b 0 - a 0) * (x 0 - a 0) + (b 1 - a 1) * (x 1 - a 1)

@[simp] theorem along_l (a b : Plane) : along a b a = 0 := by simp [along]
@[simp] theorem along_r (a b : Plane) : along a b b = ds a b := by
  rw [ds_eq]; unfold along; ring

theorem along_pos {a b x : Plane} (h : ds b x ≤ ds a b) (hne : x ≠ a) :
    0 < along a b x := by
  have he : 2 * along a b x = ds a b + ds x a - ds b x := by
    simp only [ds_eq, along]; ring
  linarith [ds_pos hne]

theorem along_flip (a b x : Plane) : along b a x = ds a b - along a b x := by
  simp only [ds_eq, along]; ring

theorem area_id (a b x y : Plane) :
    ds a b * side a x y = along a b x * side a b y - along a b y * side a b x := by
  simp only [ds_eq, side, along]
  ring

theorem along_ds (a b x y : Plane) :
    ds a b * ds x y = (along a b y - along a b x)^2 + (side a b y - side a b x)^2 := by
  simp only [ds_eq, side, along]
  ring

theorem closer_aux {u v h k : ℝ} (hu : 0 < u) (hv : u ≤ v)
    (hh : 0 ≤ h*k) (h1 : h^2 ≤ k^2) : (v-u)^2 + (k-h)^2 < v^2 + k^2 := by
  have : h^2 ≤ h*k := by
    by_cases hp : 0 ≤ h
    · by_cases hz : h = 0
      · simp [hz]
      have hk : 0 ≤ k := nonneg_of_mul_nonneg_right hh (lt_of_le_of_ne hp (Ne.symm hz))
      have : h ≤ k := by nlinarith
      nlinarith
    · have hn : k ≤ 0 := by
        by_contra! hn
        exact not_le.mpr (mul_neg_of_neg_of_pos (not_le.mp hp) hn) hh
      have : k ≤ h := by nlinarith
      nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hv hu.le]

structure DiamPair (s : Set Plane) (a b : Plane) : Prop where
  ha : a ∈ s
  hb : b ∈ s
  ne : a ≠ b
  bound : ∀ x ∈ s, ∀ y ∈ s, ds x y ≤ ds a b

variable {s : Set Plane} {a b : Plane}

theorem DiamPair.symm (h : DiamPair s a b) : DiamPair s b a :=
  ⟨h.hb,h.ha,h.ne.symm,by rw [ds_comm b a]; exact h.bound⟩

theorem DiamPair.proj (h : DiamPair s a b) {x : Plane} (hx : x ∈ s) (hne : x ≠ a) :
    0 < along a b x := along_pos (h.bound _ h.hb _ hx) hne

theorem DiamPair.lt_half (h : DiamPair s a b) {x y : Plane}
    (hx : x ∈ s) (hy : y ∈ s) (xa : x ≠ a) (xb : x ≠ b) (ya : y ≠ a) (yb : y ≠ b)
    (hh : 0 ≤ side a b x * side a b y) : ds x y < ds a b := by
  have aux : ∀ {x y : Plane}, x ∈ s → y ∈ s → x ≠ a → y ≠ b →
      0 ≤ side a b x * side a b y → along a b x ≤ along a b y → ds x y < ds a b := by
    intro x y hx hy xa yb hxy hlo
    apply lt_of_mul_lt_mul_left _ (ds_nn a b)
    rw [along_ds]
    rcases le_total (side a b x ^ 2) (side a b y ^ 2) with ht|ht
    · have ha := mul_le_mul_of_nonneg_left (h.bound _ h.ha _ hy) (ds_nn a b)
      rw [along_ds, along_l, side_l, sub_zero, sub_zero] at ha
      exact (closer_aux (h.proj hx xa) hlo hxy ht).trans_le ha
    · have hb := mul_le_mul_of_nonneg_left (h.bound _ hx _ h.hb) (ds_nn a b)
      rw [along_ds, along_r, side_r, zero_sub, neg_sq] at hb
      have ht' := h.symm.proj hy yb
      rw [along_flip] at ht'
      have he := closer_aux ht' (sub_le_sub_left hlo (ds a b))
        (show 0 ≤ side a b y * side a b x by rwa [mul_comm]) ht
      nlinarith only [he,hb]
  rcases le_total (along a b x) (along a b y) with ht|ht
  · exact aux hx hy xa yb hh ht
  · rw [ds_comm]
    exact aux hy hx ya xb (by rwa [mul_comm]) ht


theorem DiamPair.extrema (h : DiamPair s a b) (hf : s.Finite) {t : Set Plane}
    (ht : t ⊆ s) (htn : t.Nonempty) (ht' : a ∉ t) :
    (∃ p ∈ t, ∀ x ∈ t, side a p x ≤ 0) ∧
    (∃ p ∈ t, ∀ x ∈ t, side a x p ≤ 0) := by
  let f := fun x => side a b x / along a b x
  have aux : ∀ x ∈ t, ∀ y ∈ t, f x ≤ f y → side a y x ≤ 0 := by
    intro x hx y hy he
    have px := h.proj (ht hx) (fun hxa => ht' (hxa ▸ hx))
    have py := h.proj (ht hy) (fun hya => ht' (hya ▸ hy))
    have hh := (div_le_div_iff₀ px py).mp he
    apply nonpos_of_mul_nonpos_right _ (ds_pos h.ne)
    rw [area_id]
    linarith
  obtain ⟨p,hp,hm⟩ := exists_max_image t f (hf.subset ht) htn
  obtain ⟨q,hq,hn⟩ := exists_min_image t f (hf.subset ht) htn
  exact ⟨⟨p,hp,fun x hx => aux x hx p hp (hm x hx)⟩,
    ⟨q,hq,fun x hx => aux q hq x hx (hn x hx)⟩⟩

theorem DiamPair.support (h : DiamPair s a b) (hf : s.Finite) :
    ∃ p ∈ s, p ≠ a ∧ (∀ x ∈ s, side a p x ≤ 0) ∧ (0 < side a b p ∨ p = b) := by
  obtain ⟨p,⟨hp,hpa⟩,hm⟩ := (h.extrema hf (t := {x ∈ s | x ≠ a})
    (fun _ hx => hx.1) ⟨b,h.hb,h.ne.symm⟩ (by simp)).1
  have hle : ∀ x ∈ s, side a p x ≤ 0 := by
    intro x hx
    by_cases he : x = a
    · simp [he]
    exact hm _ ⟨hx,he⟩
  by_cases ht : 0 < side a b p
  · exact ⟨p,hp,hpa,hle,Or.inl ht⟩
  refine ⟨b,h.hb,h.ne.symm,?_,Or.inr rfl⟩
  intro x hx
  by_cases he : x = a
  · simp [he]
  have hm' := mul_nonpos_of_nonneg_of_nonpos (ds_nn a b) (hle x hx)
  rw [area_id] at hm'
  exact nonpos_of_mul_nonpos_right
    ((sub_nonpos.mp hm').trans (mul_nonpos_of_nonneg_of_nonpos (h.proj hx he).le (le_of_not_gt ht)))
    (h.proj hp hpa)

theorem DiamPair.offline (h : DiamPair s a b) (hi : (interior (convexHull ℝ s)).Nonempty) :
    ∃ x ∈ s, side a b x ≠ 0 := by
  by_contra! he
  have hh : ∀ x ∈ convexHull ℝ s, side a b x = 0 := by
    intro x hx
    have hl := side_hull (a:=a) (b:=b) (s:=s) (fun z hz => (he z hz).le) x hx
    have hr := side_hull (a:=b) (b:=a) (s:=s)
      (fun z hz => by rw [side_rev, he z hz]; simp) x hx
    rw [side_rev] at hr
    exact le_antisymm hl (neg_nonpos.mp hr)
  let y : Plane := !₂[a 0 - (b 1-a 1), a 1 + (b 0-a 0)]
  have hy : side a b y = ds a b := by simp [y, side, ds_eq]; ring
  exact no_flat_open hh (by rw [hy]; exact (ds_pos h.ne).ne') hi

theorem choose_diam (hf : s.Finite) (hi : (interior (convexHull ℝ s)).Nonempty) :
    ∃ a b, DiamPair s a b ∧ ∀ x ∈ s, ds a x = ds a b → 0 ≤ side a b x := by
  have hs : s.Nonempty := (convexHull_nonempty_iff (𝕜:=ℝ)).mp (hi.mono interior_subset)
  obtain ⟨⟨a,c⟩,⟨ha,hc⟩,hm⟩ := exists_max_image (s ×ˢ s)
    (fun p => ds p.1 p.2) (hf.prod hf) (hs.prod hs)
  have hd : ∀ x ∈ s, ∀ y ∈ s, ds x y ≤ ds a c := fun x hx y hy => hm (x,y) ⟨hx,hy⟩
  have hn : a ≠ c := by
    rintro rfl
    have hh : s ⊆ {a} := by
      intro x hx
      by_contra hxa
      exact (ds_pos hxa).not_ge ((hd _ hx _ ha).trans_eq (ds_self a))
    have hh' := hi.mono (interior_mono (convexHull_mono (𝕜:=ℝ) hh))
    simpa using hh'
  have h : DiamPair s a c := ⟨ha,hc,hn,hd⟩
  obtain ⟨b,⟨hb,hb'⟩,hm'⟩ := (h.extrema hf (t := {x ∈ s | ds a x = ds a c})
    (fun _ hx => hx.1) ⟨c,hc,rfl⟩ (by simp [ne_of_lt (ds_pos hn)])).2
  refine ⟨a,b,⟨ha,hb,?_,by rwa [hb']⟩,?_⟩
  · intro he
    rw [← he,ds_self] at hb'
    exact (ds_pos hn).ne hb'
  · intro x hx he
    have hh := hm' _ ⟨hx,he.trans hb'⟩
    rw [show side a x b = -side a b x by unfold side; ring] at hh
    exact neg_nonpos.mp hh


theorem swap_end (a b c : Plane) : side a c b = -side a b c := by unfold side; ring

theorem DiamPair.not_flat (h : DiamPair s a b) {x : Plane}
    (hx : x ∈ s) (he : x ∈ (convexHull ℝ s).extremePoints ℝ) (xa : x ≠ a) (xb : x ≠ b) :
    side a b x ≠ 0 := by
  intro hz
  obtain ⟨t, rfl⟩ := flat_mix h.ne hz
  have hl := h.proj hx xa
  have hr := h.symm.proj hx xb
  have hm : along a b (mix a b t) = t * ds a b := by
    simp [along, mix, ds_eq]; ring
  rw [along_flip,hm,← one_sub_mul] at hr
  rw [hm] at hl
  have ht₁ := pos_of_mul_pos_left hr (ds_nn _ _)
  have ht₂ := pos_of_mul_pos_left hl (ds_nn _ _)
  exact xa ((mem_extremePoints_iff_left.mp he).2 a (subset_convexHull ℝ _ h.ha)
    b (subset_convexHull ℝ _ h.hb) ⟨1-t,t,ht₁,ht₂,sub_add_cancel _ _,rfl⟩).symm

theorem mix_ne_extreme {x p y : Plane} (hx : x ∈ s) (hp : p ∈ s) (hy : y ∈ s.extremePoints ℝ)
    (hne : x ≠ y) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : mix x p t ≠ y := by
  intro he
  rcases ht.1.eq_or_lt with hz|hz
  · apply hne; simpa [← hz] using he
  exact hne ((mem_extremePoints_iff_left.mp hy).2 x hx p hp
    ⟨1-t,t,sub_pos.mpr ht.2,hz,sub_add_cancel _ _,he⟩)

theorem Chord.not_flat {x : Plane} (hc : Chord s a b) (he : x ∈ s.extremePoints ℝ)
    (ha : a ≠ x) (hb : b ≠ x) : side a b x ≠ 0 := by
  intro hz
  have hx := hc.span x (mem_extremePoints.mp he).1 hz
  rw [segment_eq_image] at hx
  obtain ⟨t,ht,hm⟩ := hx
  change mix a b t = x at hm
  rcases ht.2.eq_or_lt with ht'|ht'
  · exact hb (by simpa [ht'] using hm)
  exact mix_ne_extreme hc.left hc.right he ha ⟨ht.1,ht'⟩ hm

theorem slide_sign {u v : ℝ → Plane} (hu : Continuous u) (hv : Continuous v)
    {x : Plane} (hn : ∀ t ∈ Ioc (0:ℝ) 1, side (u t) (v t) x ≠ 0)
    (h : side (u 0) (v 0) x < 0) : side (u 1) (v 1) x < 0 := by
  by_contra! h'
  have hc : Continuous (fun t => side (u t) (v t) x) := by unfold side; fun_prop
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) hc.continuousOn
    (show (0:ℝ) ∈ Icc (side (u 0) (v 0) x) (side (u 1) (v 1) x) from ⟨h.le,h'⟩)
  rcases ht.1.eq_or_lt with rfl|hp
  · exact h.ne ht'
  exact hn _ ⟨hp,ht.2⟩ ht'

theorem move_sign {p q x : Plane} {t u : ℝ}
    (ha : a ∈ s) (hp : p ∈ s) (hb : b ∈ s) (hq : q ∈ s)
    (he : x ∈ s.extremePoints ℝ) (ht : t ∈ Ico (0:ℝ) 1) (hu : u ∈ Ico (0:ℝ) 1)
    (hc : ∀ k ∈ Ioc (0:ℝ) 1, Chord s (mix a p (k*t)) (mix b q (k*u)))
    (h : side a b x < 0) : side (mix a p t) (mix b q u) x < 0 := by
  have aux : ∀ {k z : ℝ}, k ∈ Ioc (0:ℝ) 1 → z ∈ Ico (0:ℝ) 1 → k*z ∈ Ico (0:ℝ) 1 :=
    fun {k z} hk hz => ⟨mul_nonneg hk.1.le hz.1,
      lt_of_le_of_lt (mul_le_of_le_one_left hz.1 hk.2) hz.2⟩
  have HH := slide_sign (u:=fun k => mix a p (k*t)) (v:=fun k => mix b q (k*u))
    (by unfold mix; fun_prop) (by unfold mix; fun_prop) (x:=x) (fun k hk =>
      (hc k hk).not_flat he
        (mix_ne_extreme ha hp he (fun eq => by subst x; simp at h) (aux hk ht))
        (mix_ne_extreme hb hq he (fun eq => by subst x; simp at h) (aux hk hu)))
    (by simpa using h)
  simpa using HH

theorem Chord.symm (hc : Chord s a b) : Chord s b a := by
  refine ⟨hc.right,hc.left,hc.ne.symm,?_⟩
  intro x hx h
  rw [segment_symm]
  rw [side_rev,neg_eq_zero] at h
  exact hc.span _ hx h

theorem side_at_start (a p v : Plane) (t : ℝ) :
    side (mix a p t) v a = t * side a p v := by
  rw [side_mix_l,side_l,side_rot a p v]; ring

theorem side_at_later (a p v : Plane) (t u : ℝ) :
    side (mix a p t) v (mix a p u) = (t-u) * side a p v := by
  simp [mix,side]; ring

structure Rails (s : Set Plane) (a b p q : Plane) : Prop where
  ha : a ∈ s
  hb : b ∈ s
  hp : p ∈ s
  hq : q ∈ s
  l : ∀ x ∈ s, side a p x ≤ 0
  r : ∀ x ∈ s, side b q x ≤ 0
  crossL : side a p b < 0 ∨ side a p q < 0
  crossR : side b q a < 0 ∨ side b q p < 0

variable {p q : Plane}

theorem Rails.symm (h : Rails s a b p q) : Rails s b a q p :=
  ⟨h.hb,h.ha,h.hq,h.hp,h.r,h.l,h.crossR,h.crossL⟩

theorem Rails.str (h : Rails s a b p q) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    side a p (mix b q u) < 0 := by
  rw [side_mix]
  rcases h.crossL with he|he
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr hu.2) he)
      (mul_nonpos_of_nonneg_of_nonpos hu.1.le (h.l _ h.hq))
  · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu.2.le)
      (h.l _ h.hb)) (mul_neg_of_pos_of_neg hu.1 he)

theorem Rails.chord (h : Rails s a b p q) (hs : Convex ℝ s)
    {t u : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1) :
    Chord s (mix a p t) (mix b q u) :=
  chord_of_support (mix_mem hs h.ha h.hp (Ioo_subset_Icc_self ht))
    (mix_mem hs h.hb h.hq (Ioo_subset_Icc_self hu)) h.l h.r
    (by simp [side_mix]) (h.str hu) (by simp [side_mix]) (h.symm.str ht)

theorem Rails.neg (h : Rails s a b p q) (hs : Convex ℝ s)
    {t u : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1)
    {x : Plane} (hx : x ∈ s.extremePoints ℝ) (hneg : side a b x < 0) :
    side (mix a p t) (mix b q u) x < 0 := by
  apply move_sign h.ha h.hp h.hb h.hq hx ⟨ht.1.le,ht.2⟩ ⟨hu.1.le,hu.2⟩ _ hneg
  intro k hk
  exact h.chord hs
    ⟨mul_pos hk.1 ht.1,lt_of_le_of_lt (mul_le_of_le_one_left ht.1.le hk.2) ht.2⟩
    ⟨mul_pos hk.1 hu.1,lt_of_le_of_lt (mul_le_of_le_one_left hu.1.le hk.2) hu.2⟩


def pts (w : List Plane) : Set Plane := {x | x ∈ w}

@[simp] theorem pts_cons (x : Plane) (w : List Plane) : pts (x :: w) = insert x (pts w) := by
  ext; simp [pts]

@[simp] theorem pts_nil : pts [] = ∅ := by ext; simp [pts]

def Wide (s : Set Plane) (d : ℝ) := ∀ x ∈ s, ∀ y ∈ s, ds x y ≤ d

def Near (x : Plane) (s : Set Plane) (d : ℝ) := ∀ z ∈ s, ds x z ≤ d

def Touch (x : Plane) (s : Set Plane) (d : ℝ) :=
  Near x s d ∧ ∃ z ∈ s, ds x z = d

def ExactD (s : Set Plane) (d : ℝ) :=
  Wide s d ∧ ∃ x ∈ s, ∃ y ∈ s, ds x y = d

variable {d : ℝ} {l r : Set Plane} {x y : Plane}

theorem Near.ins (h : Near x s d) (hy : ds x y ≤ d) : Near x (insert y s) d := by
  rintro z (rfl|hz)
  · exact hy
  exact h _ hz

theorem Near.mix {t : ℝ} (hx : Near x s d) (hy : Near y s d) (ht : t ∈ Icc (0:ℝ) 1) :
    Near (Aux.mix x y t) s d := fun z hz => ds_le_mix (hx _ hz) (hy _ hz) ht

theorem Wide.ins (hw : Wide s d) (hx : Near x s d) (hd : 0 ≤ d) : Wide (insert x s) d := by
  rintro z (rfl|hz) w (rfl|hw')
  · simpa
  · exact hx _ hw'
  · rw [ds_comm]; exact hx _ hz
  exact hw _ hz _ hw'

theorem ExactD.ins (h : ExactD s d) (hx : Near x s d) : ExactD (insert x s) d := by
  obtain ⟨h,y,hy,z,hz,he⟩ := h
  exact ⟨h.ins hx ((ds_nn _ _).trans_eq he), y, Or.inr hy,z,Or.inr hz,he⟩

theorem Touch.exactD (h : Touch x s d) (hw : Wide s d) : ExactD (insert x s) d := by
  obtain ⟨h,y,hy,he⟩ := h
  exact ⟨hw.ins h ((ds_nn _ _).trans_eq he), x,Or.inl rfl,y,Or.inr hy,he⟩

theorem ExactD.diam {w : List Plane} (he : ExactD (pts w) d) :
    Metric.diam (hull w) = Real.sqrt d := by
  obtain ⟨hw,x,hx,y,hy,he⟩ := he
  rw [← he, ds, Real.sqrt_sq dist_nonneg]
  apply diam_hull_eq_of_pair w _ x y hx hy rfl
  intro a ha b hb
  have ht := (hw a ha b hb).trans_eq he.symm
  unfold ds at ht
  nlinarith [dist_nonneg (x:=x) (y:=y)]

def Tiling (s : Set Plane) (d : ℝ) (n : ℕ) (out : List ℝ) : Prop :=
  ∃ w : Fin n → List Plane, (List.ofFn w).flatMap vertices = out ∧
    (⋃ i, hull (w i)) = s ∧
    (∀ i, (interior (hull (w i))).Nonempty) ∧
    (∀ i j, i ≠ j → Disjoint (interior (hull (w i))) (interior (hull (w j)))) ∧
    ∀ i, Metric.diam (hull (w i)) = Real.sqrt d

theorem tile_one (w : List Plane) (hi : (interior (hull w)).Nonempty) (he : ExactD (pts w) d) :
    Tiling (hull w) d 1 (vertices w) := by
  refine ⟨fun _ => w,by simp,Set.iUnion_const _,fun _ => hi,?_,fun _ => he.diam⟩
  exact fun i j h => (h (Subsingleton.elim _ _)).elim

theorem tile_cons {n : ℕ} {out : List ℝ} (w : List Plane)
    (h : Split s (hull w) r) (he : ExactD (pts w) d) (ht : Tiling r d n out) :
    Tiling s d (n+1) (vertices w ++ out) := by
  obtain ⟨f,rfl,hf,hi,hj,hd⟩ := ht
  have hdis (i : Fin n) : Disjoint (interior (hull w)) (interior (hull (f i))) := by
    apply h.disj.mono_right
    apply interior_mono
    rw [← hf]
    exact subset_iUnion (fun j => hull (f j)) i
  refine ⟨Fin.cons w f,?_,?_,?_,?_,?_⟩
  · simp [List.ofFn_succ]
  · rw [← h.cover, ← hf]
    ext x
    simp only [mem_iUnion, mem_union, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]
  · intro i
    cases i using Fin.cases with
    | zero => exact h.fullL
    | succ i => simpa using hi i
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> intro hij
    · exact (hij rfl).elim
    · simp only [Fin.cons_zero, Fin.cons_succ]; exact hdis _
    · simp only [Fin.cons_zero, Fin.cons_succ]; exact (hdis _).symm
    · simp only [Fin.cons_succ]
      exact hj _ _ (fun e => hij (congrArg Fin.succ e))
  · intro i
    cases i using Fin.cases with
    | zero => exact he.diam
    | succ i => simpa using hd i


noncomputable def lowRoot (A B C : ℝ) : ℝ := (B - Real.sqrt (B^2-4*A*C))/(2*A)

theorem lowRoot_spec {A B C : ℝ} (hA : 0 < A) (hC : 0 < C) (h : A-B+C < 0) :
    lowRoot A B C ∈ Ioo (0:ℝ) 1 ∧ A*(lowRoot A B C)^2-B*lowRoot A B C+C = 0 := by
  have hb : 0 < B := by linarith
  have hh : (B-2*A)^2 < B^2-4*A*C := by nlinarith [mul_neg_of_pos_of_neg hA h]
  have hd := Real.sq_sqrt ((sq_nonneg _).trans hh.le)
  have hlo : Real.sqrt (B^2-4*A*C) < B := by nlinarith [mul_pos hA hC]
  have hup : B-2*A < Real.sqrt (B^2-4*A*C) := by nlinarith [Real.sqrt_nonneg (B^2-4*A*C)]
  unfold lowRoot
  refine ⟨⟨div_pos (sub_pos.mpr hlo) (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩,?_⟩
  set D := Real.sqrt (B^2-4*A*C)
  field_simp
  nlinarith only [hd]

noncomputable def entry (a p z : Plane) (d : ℝ) : ℝ :=
  lowRoot (ds a p) (ds a z + ds a p - ds p z) (ds a z - d)

theorem entry_spec {z : Plane} (h : d < ds a z) (hp : ds p z < d) :
    entry a p z d ∈ Ioo (0:ℝ) 1 ∧ ds (mix a p (entry a p z d)) z = d := by
  have hn : a ≠ p := by rintro rfl; linarith
  obtain ⟨ht,he⟩ := lowRoot_spec (B:= ds a z + ds a p - ds p z)
    (ds_pos hn) (sub_pos.mpr h) (by linarith)
  unfold entry
  refine ⟨ht,?_⟩
  rw [ds_mix]
  linarith only [he]

theorem move_lt {t u : ℝ} {z : Plane}
    (ht : t ∈ Icc (0:ℝ) 1) (hu : u ≤ 1) (htu : t < u)
    (hx : ds (mix a p t) z ≤ d) (hp : ds p z < d) : ds (mix a p u) z < d := by
  have hq := sub_pos.mpr (htu.trans_le hu)
  let k := (u-t)/(1-t)
  have hk : 0 < k := div_pos (sub_pos.mpr htu) hq
  have hk' : k ≤ 1 := (div_le_one hq).mpr (by linarith)
  have he : mix (mix a p t) p k = mix a p u := by
    ext i
    simp [mix,k]
    field_simp
    ring
  rw [← he,ds_mix]
  have h0 := sub_nonneg.mpr hk'
  nlinarith only [mul_le_mul_of_nonneg_left hx h0, mul_lt_mul_of_pos_left hp hk,
    mul_nonneg (mul_nonneg hk.le h0) (ds_nn (mix a p t) p)]

theorem move_le {t u : ℝ} {z : Plane}
    (ht : t ∈ Icc (0:ℝ) 1) (hu : u ≤ 1) (htu : t ≤ u)
    (hx : ds (mix a p t) z ≤ d) (hp : ds p z < d) : ds (mix a p u) z ≤ d := by
  rcases htu.eq_or_lt with rfl|h
  · exact hx
  exact (move_lt ht hu h hx hp).le

theorem contact (hf : s.Finite) (hx : ∃ z ∈ s, d < ds a z) (hp : ∀ z ∈ s, ds p z < d) :
    ∃ z ∈ s, d < ds a z ∧ entry a p z d ∈ Ioo (0:ℝ) 1 ∧ Touch (mix a p (entry a p z d)) s d := by
  let t := {z ∈ s | d < ds a z}
  have ht : t.Nonempty := by obtain ⟨x,hx,h⟩ := hx; exact ⟨x,hx,h⟩
  obtain ⟨z,⟨hz,hz'⟩,hm⟩ := exists_max_image t (fun x => entry a p x d)
    (hf.subset (fun _ h => h.1)) ht
  obtain ⟨he,ha⟩ := entry_spec hz' (hp _ hz)
  refine ⟨z,hz,hz',he,?_,z,hz,ha⟩
  intro x hx
  rcases le_or_gt (ds a x) d with h|h
  · exact ds_le_mix h (hp _ hx).le (Ioo_subset_Icc_self he)
  obtain ⟨hi,hi'⟩ := entry_spec h (hp _ hx)
  exact move_le (Ioo_subset_Icc_self hi) he.2.le (hm _ ⟨hx,h⟩) hi'.le (hp _ hx)


def region (L R : List Plane) : Set Plane := convexHull ℝ (pts L ∪ pts R)

structure Deck (s : Set Plane) (L R : List Plane) (a b p q : Plane) (d : ℝ) : Prop where
  full : (interior s).Nonempty
  eq : region L R = s
  rails : Rails s a b p q
  aL : a ∈ pts L
  bR : b ∈ pts R
  pR : p ∈ pts R
  low : ∀ t ∈ Ioo (0:ℝ) 1, ∀ u ∈ Ioo (0:ℝ) 1, ∀ x ∈ pts L, side (mix a p t) (mix b q u) x < 0
  high : ∀ t ∈ Ioo (0:ℝ) 1, ∀ u ∈ Ioo (0:ℝ) 1, ∀ x ∈ pts R, side (mix b q u) (mix a p t) x < 0
  wideL : Wide (pts L) d
  wideR : Wide (pts R) d
  shortP : ∀ x ∈ s, ds p x < d
  shortQ : ∀ x ∈ s, ds q x < d
  far : d < ds a b

variable {L R : List Plane}

theorem Deck.conv (h : Deck s L R a b p q d) : Convex ℝ s :=
  h.eq ▸ convex_convexHull ℝ _

theorem Deck.left (h : Deck s L R a b p q d) : pts L ⊆ s := by
  rw [← h.eq]
  exact subset_union_left.trans (subset_convexHull _ _)

theorem Deck.right (h : Deck s L R a b p q d) : pts R ⊆ s := by
  rw [← h.eq]
  exact subset_union_right.trans (subset_convexHull _ _)

theorem Deck.sweep (h : Deck s L R a b p q d)
    {T : List Plane} (hi : (interior (region T R)).Nonempty) (hs : region T R ⊆ s)
    {t u : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1)
    (ha : mix a p t ∈ region T R) (hb : mix b q u ∈ region T R)
    (htn : (pts T).Nonempty)
    (hl : ∀ x ∈ pts T, side (mix a p t) (mix b q u) x < 0) :
    Split (region T R) (hull (mix a p t :: mix b q u :: T)) (hull (mix a p t :: mix b q u :: R)) := by
  let x := mix a p t
  let y := mix b q u
  have hc := h.rails.chord h.conv ht hu
  have hc' : Chord (region T R) x y := ⟨ha,hb,hc.ne,fun z hz => hc.span _ (hs hz)⟩
  change Split _ (convexHull ℝ (pts (x :: y :: T))) (convexHull ℝ (pts (x :: y :: R)))
  rw [pts_cons,pts_cons,pts_cons,pts_cons]
  have hcov : pts T ∪ pts R ⊆ insert x (insert y (pts T)) ∪ insert x (insert y (pts R)) := by
    intro z hz
    exact hz.imp (fun h => Or.inr (Or.inr h)) (fun h => Or.inr (Or.inr h))
  have hsub : insert x (insert y (pts T)) ∪ insert x (insert y (pts R)) ⊆ region T R := by
    exact union_subset (insert_subset ha (insert_subset hb (subset_union_left.trans
      (subset_convexHull ℝ _)))) (insert_subset ha (insert_subset hb (subset_union_right.trans
      (subset_convexHull ℝ _))))
  refine chord_cut hi hc' hcov hsub (by simp) (by simp) ?_ ?_ ?_ ?_
  · rintro z (rfl|rfl|hz)
    · simp
    · simp
    exact (hl _ hz).le
  · rintro z (rfl|rfl|hz)
    · simp
    · simp
    exact (h.high t ht u hu _ hz).le
  · obtain ⟨z,hz⟩ := htn
    exact ⟨z,Or.inr (Or.inr hz),hl _ hz⟩
  exact ⟨b,Or.inr (Or.inr h.bR),h.high t ht u hu _ h.bR⟩

theorem Deck.first (h : Deck s L R a b p q d) {t u : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1) :
    Split s (hull (mix a p t :: mix b q u :: L)) (hull (mix a p t :: mix b q u :: R)) := by
  rw [← h.eq]
  apply h.sweep (by rw [h.eq]; exact h.full) h.eq.subset ht hu _ _ ⟨a,h.aL⟩ (h.low t ht u hu)
  · rw [h.eq]; exact mix_mem h.conv h.rails.ha h.rails.hp (Ioo_subset_Icc_self ht)
  · rw [h.eq]; exact mix_mem h.conv h.rails.hb h.rails.hq (Ioo_subset_Icc_self hu)

theorem pair_region (x y : Plane) (R : List Plane) : region [x,y] R = hull (x :: y :: R) := by
  change convexHull ℝ (pts [x,y] ∪ pts R) = convexHull ℝ (pts (x :: y :: R))
  simp [insert_union]

theorem Deck.next (h : Deck s L R a b p q d) {t u t' u' : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1)
    (ht' : t' ∈ Ioo (0:ℝ) 1) (hu' : u' ∈ Ioo (0:ℝ) 1) (hts : t < t') (hus : u' < u) :
    Split (hull (mix a p t :: mix b q u :: R))
      (hull [mix a p t', mix b q u', mix a p t, mix b q u])
      (hull (mix a p t' :: mix b q u' :: R)) := by
  have hf := h.first ht hu
  rw [← pair_region _ _ R] at hf ⊢
  refine h.sweep hf.fullR hf.subR ht' hu' ?_ ?_ ⟨mix a p t, by simp [pts]⟩ ?_
  · rw [pair_region]
    have hseg : mix a p t' ∈ segment ℝ p (mix a p t) := by
      rw [← mix_swap a p t', ← mix_swap a p t]
      exact mix_prefix (sub_nonneg.mpr ht'.2.le) (by linarith)
    exact segment_subset_convexHull (𝕜:=ℝ) (s:=pts (mix a p t :: mix b q u :: R))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h.pR))
      (List.mem_cons_self) hseg
  · rw [pair_region]
    exact segment_subset_convexHull (𝕜:=ℝ) (s:=pts (mix a p t :: mix b q u :: R))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h.bR))
      (List.mem_cons_of_mem _ List.mem_cons_self) (mix_prefix (t:=u) hu'.1.le hus.le)
  · intro z hz
    simp [pts] at hz
    rcases hz with rfl|rfl
    · rw [side_at_later]
      exact mul_neg_of_pos_of_neg (sub_pos.mpr hts) (h.rails.str hu')
    · rw [side_rev,side_at_later]
      exact neg_neg_of_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hus) (h.rails.symm.str ht'))


theorem Deck.finalL (h : Deck s L R a b p q d) {t u : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hu : u ∈ Ioo (0:ℝ) 1) (he : Touch (mix b q u) (pts L) d) :
    ExactD (pts (mix a p t :: mix b q u :: L)) d := by
  rw [pts_cons,pts_cons]
  apply (he.exactD h.wideL).ins
  apply Near.mix _ _ (Ioo_subset_Icc_self ht)
  · apply Near.ins (h.wideL _ h.aL)
    rw [ds_comm]
    exact he.1 _ h.aL
  · exact Near.ins (fun x hx => (h.shortP _ (h.left hx)).le)
      (h.shortP _ (mix_mem h.conv h.rails.hb h.rails.hq (Ioo_subset_Icc_self hu))).le

theorem Deck.finalR (h : Deck s L R a b p q d) {t u : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hu : u ∈ Ioo (0:ℝ) 1) (he : Touch (mix a p t) (pts R) d) :
    ExactD (pts (mix a p t :: mix b q u :: R)) d := by
  rw [pts_cons,pts_cons,insert_comm]
  apply (he.exactD h.wideR).ins
  apply Near.mix _ _ (Ioo_subset_Icc_self hu)
  · apply Near.ins (h.wideR _ h.bR)
    rw [ds_comm]
    exact he.1 _ h.bR
  · exact Near.ins (fun x hx => (h.shortQ _ (h.right hx)).le)
      (h.shortQ _ (mix_mem h.conv h.rails.ha h.rails.hp (Ioo_subset_Icc_self ht))).le

theorem Deck.band (h : Deck s L R a b p q d) {t u t' u' : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1)
    (ht' : t' ∈ Ioo (0:ℝ) 1) (hu' : u' ∈ Ioo (0:ℝ) 1) (hts : t < t') (hus : u' < u)
    (he : ds (mix b q u') (mix a p t) = d) :
    ExactD (pts [mix a p t', mix b q u', mix a p t, mix b q u]) d := by
  let X := mix a p t
  let Y := mix b q u
  let X' := mix a p t'
  let Y' := mix b q u'
  have hd : 0 ≤ d := (ds_nn _ _).trans_eq he
  have hx := mix_mem h.conv h.rails.ha h.rails.hp (Ioo_subset_Icc_self ht)
  have hy := mix_mem h.conv h.rails.hb h.rails.hq (Ioo_subset_Icc_self hu)
  have hy' := mix_mem h.conv h.rails.hb h.rails.hq (Ioo_subset_Icc_self hu')
  have yx : ds Y X ≤ d :=
    move_le (Ioo_subset_Icc_self hu') hu.2.le hus.le he.le (h.shortQ _ hx)
  have xy : ds X Y ≤ d := (ds_comm _ _).le.trans yx
  have wy : Wide {Y} d := by simp [Wide,hd]
  have wxy : Wide (insert X {Y}) d := wy.ins (by simpa [Near] using xy) hd
  have y'y : ds Y' Y ≤ d := by
    apply ds_le_mix _ (h.shortQ _ hy).le (Ioo_subset_Icc_self hu')
    rw [ds_comm]
    exact ds_le_mix (by simpa) (h.shortQ _ h.rails.hb).le (Ioo_subset_Icc_self hu)
  have hp' : Touch Y' (insert X {Y}) d :=
    ⟨Near.ins (by simpa [Near] using y'y) he.le,X,Or.inl rfl,he⟩
  simp only [pts_cons, pts_nil, insert_empty_eq]
  apply (hp'.exactD wxy).ins
  apply Near.ins
  · apply Near.ins
    · simp only [Near,mem_singleton_iff,forall_eq]
      exact move_le (Ioo_subset_Icc_self ht) ht'.2.le hts.le xy (h.shortP _ hy)
    · apply ds_le_mix _ (h.shortP _ hx).le (Ioo_subset_Icc_self ht')
      rw [ds_comm]
      exact ds_le_mix (by simpa) (h.shortP _ h.rails.ha).le (Ioo_subset_Icc_self ht)
  · have he' := (ds_comm _ _).le.trans he.le
    exact move_le (Ioo_subset_Icc_self ht) ht'.2.le hts.le he' (h.shortP _ hy')


def rows (f : ℕ → List ℝ) : ℕ → ℕ → List ℝ
  | _, 0 => []
  | i, n+1 => f i ++ rows f (i+1) n

def bands (L R : List Plane) (X Y : ℕ → Plane) (k : ℕ) : List ℝ :=
  vertices (X 0 :: Y 0 :: L) ++
    (rows (fun i => vertices [X (i+1), Y (i+1), X i, Y i]) 0 k ++ vertices (X k :: Y k :: R))

theorem Deck.tiles (h : Deck s L R a b p q d) (k : ℕ) (t u : ℕ → ℝ)
    (ht : ∀ i ≤ k, t i ∈ Ioo (0:ℝ) 1)
    (hu : ∀ i ≤ k, u i ∈ Ioo (0:ℝ) 1)
    (hts : ∀ i < k, t i < t (i+1)) (hus : ∀ i < k, u (i+1) < u i)
    (he : ∀ i < k, ds (mix b q (u (i+1))) (mix a p (t i)) = d)
    (hl : Touch (mix b q (u 0)) (pts L) d) (hr : Touch (mix a p (t k)) (pts R) d) :
    Tiling s d (k+2) (bands L R (fun i => mix a p (t i)) (fun i => mix b q (u i)) k) := by
  let X := fun i => mix a p (t i)
  let Y := fun i => mix b q (u i)
  let f := fun i => vertices [X (i+1), Y (i+1), X i, Y i]
  have aux : ∀ n i : ℕ, i + n = k →
      Tiling (hull (X i :: Y i :: R)) d (n+1) (rows f i n ++ vertices (X k :: Y k :: R)) := by
    intro n
    induction n with
    | zero =>
      intro i hi
      simp only [Nat.add_zero] at hi
      subst i
      simpa only [rows, List.nil_append] using
        tile_one _ (h.first (ht k le_rfl) (hu k le_rfl)).fullR (h.finalR (ht k le_rfl) (hu k le_rfl) hr)
    | succ n ih =>
      intro i hi
      have h1 := ht i (by omega)
      have h2 := hu i (by omega)
      have h3 := ht (i+1) (by omega)
      have h4 := hu (i+1) (by omega)
      have h5 := hts i (by omega)
      have h6 := hus i (by omega)
      rw [rows, List.append_assoc]
      exact tile_cons _ (h.next h1 h2 h3 h4 h5 h6) (h.band h1 h2 h3 h4 h5 h6 (he _ (by omega)))
        (ih (i+1) (by omega))
  exact tile_cons _ (h.first (ht 0 (Nat.zero_le _)) (hu 0 (Nat.zero_le _)))
    (h.finalL (ht 0 (Nat.zero_le _)) (hu 0 (Nat.zero_le _)) hl) (aux k 0 (by omega))


noncomputable def fromA (a p b : Plane) (d e : ℝ) (k i : ℕ) : ℝ :=
  if i < k then (((i:ℝ)+1)/((k:ℝ)+1)) * entry a p b d else e

noncomputable def fromB (a p b q : Plane) (d e f : ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => f
  | i+1 => entry b q (mix a p (fromA a p b d e k i)) d

noncomputable def strips (L R : List Plane) (a b p q : Plane) (d e f : ℝ) (k : ℕ) : List ℝ :=
  bands L R (fun i => mix a p (fromA a p b d e k i))
    (fun i => mix b q (fromB a p b q d e f k i)) k

theorem Deck.solve (h : Deck s L R a b p q d) (k : ℕ) {e f : ℝ}
    (he : e ∈ Ioo (0:ℝ) 1) (hf : f ∈ Ioo (0:ℝ) 1)
    (hE : Touch (mix a p e) (pts R) d) (hF : Touch (mix b q f) (pts L) d) :
    Tiling s d (k+2) (strips L R a b p q d e f k) := by
  let t := fromA a p b d e k
  let u := fromB a p b q d e f k
  have h0 := h.shortP _ h.rails.hb
  obtain ⟨hr,hr'⟩ := entry_spec h.far h0
  have hle : entry a p b d ≤ e := by
    by_contra! hn
    exact hr'.not_lt (move_lt (Ioo_subset_Icc_self he) hr.2.le hn (hE.1 _ h.bR) h0)
  have hb : ∀ i < k, t i ∈ Ioo (0:ℝ) (entry a p b d) := by
    intro i hi
    simp only [t,fromA,if_pos hi,mem_Ioo]
    have h1 := hr.1
    refine ⟨by positivity, mul_lt_of_lt_one_left h1 ?_⟩
    exact (div_lt_one (by positivity)).mpr (by exact_mod_cast Nat.succ_lt_succ hi)
  have hk : t k = e := if_neg (lt_irrefl k)
  have ht : ∀ i ≤ k, t i ∈ Ioo (0:ℝ) 1 := by
    intro i hi
    rcases hi.eq_or_lt with rfl|hi
    · rwa [hk]
    exact ⟨(hb i hi).1, (hb i hi).2.trans hr.2⟩
  have hts : ∀ i < k, t i < t (i+1) := by
    intro i hi
    rcases (show i + 1 ≤ k by omega).eq_or_lt with h'|h'
    · rw [h',hk]
      exact (hb i hi).2.trans_le hle
    simp only [t,fromA,if_pos hi,if_pos h']
    apply mul_lt_mul_of_pos_right _ hr.1
    apply div_lt_div_of_pos_right _ (by positivity)
    exact_mod_cast Nat.succ_lt_succ (Nat.lt_succ_self i)
  have hu1 : ∀ i < k, u (i+1) ∈ Ioo (0:ℝ) 1 ∧ ds (mix b q (u (i+1))) (mix a p (t i)) = d := by
    intro i hi
    have hh : d < ds b (mix a p (t i)) := by
      rw [ds_comm]
      by_contra! hle'
      exact hr'.not_lt (move_lt (Ioo_subset_Icc_self (ht _ hi.le)) hr.2.le (hb _ hi).2 hle' h0)
    exact entry_spec hh (h.shortQ _ (mix_mem h.conv h.rails.ha h.rails.hp (Ioo_subset_Icc_self (ht i hi.le))))
  have hu : ∀ i ≤ k, u i ∈ Ioo (0:ℝ) 1 := by
    rintro (_|i) hi
    · exact hf
    exact (hu1 _ (by omega)).1
  have hus : ∀ i < k, u (i+1) < u i := by
    intro i hi
    have hy := mix_mem h.conv h.rails.hb h.rails.hq (Ioo_subset_Icc_self (hu i hi.le))
    have hlt : ds (mix a p (t i)) (mix b q (u i)) < d := by
      cases i with
      | zero =>
        have hh := hF.1 a h.aL
        rw [ds_comm, ← mix_zero a p] at hh
        exact move_lt ⟨le_rfl,zero_le_one⟩ (ht _ hi.le).2.le (ht _ hi.le).1 hh (h.shortP _ hy)
      | succ j =>
        have hh := (hu1 j (by omega)).2
        rw [ds_comm] at hh
        exact move_lt (Ioo_subset_Icc_self (ht j (by omega))) (ht _ hi.le).2.le
          (hts j (by omega)) hh.le (h.shortP _ hy)
    rw [ds_comm] at hlt
    by_contra! hle'
    rcases hle'.eq_or_lt with hh|hh
    · rw [hh] at hlt
      exact (hu1 i hi).2.not_lt hlt
    have hx := mix_mem h.conv h.rails.ha h.rails.hp (Ioo_subset_Icc_self (ht i hi.le))
    exact (hu1 i hi).2.not_lt (move_lt (Ioo_subset_Icc_self (hu i hi.le)) (hu1 i hi).1.2.le
      hh hlt.le (h.shortQ _ hx))
  exact h.tiles k t u ht hu hts hus (fun i hi => (hu1 i hi).2) hF (by rw [hk]; exact hE)


theorem Deck.has (h : Deck s L R a b p q d) (k : ℕ) :
    ∃ out, Tiling s d (k+2) out := by
  obtain ⟨x,_,_,ht,he⟩ := contact (s:=pts R) R.finite_toSet (a:=a) (d:=d)
    ⟨b,h.bR,h.far⟩ (fun _ hz => h.shortP _ (h.right hz))
  obtain ⟨y,_,_,hu,hf⟩ := contact (s:=pts L) L.finite_toSet (a:=b) (d:=d)
    ⟨a,h.aL,by rw [ds_comm]; exact h.far⟩ (fun _ hz => h.shortQ _ (h.left hz))
  exact ⟨_,h.solve k ht hu he hf⟩


noncomputable def half (a b : Plane) := mix a b (1/2)

def samples (s : Set Plane) : Set Plane := s ∪ (fun z : Plane × Plane => half z.1 z.2) '' (s ×ˢ s)

def Gap (s : Set Plane) (a b : Plane) (d : ℝ) : Prop :=
  d < ds a b ∧ ∀ x ∈ samples s, ∀ y ∈ s, ds x y < ds a b → ds x y < d

theorem choose_gap (h : DiamPair s a b) (hf : s.Finite) :
    ∃ x ∈ samples s, ∃ y ∈ s, ds x y < ds a b ∧ Gap s a b ((ds x y + ds a b)/2) := by
  let t := {z ∈ samples s ×ˢ s | ds z.1 z.2 < ds a b}
  have ht : t.Finite := ((hf.union ((hf.prod hf).image _)).prod hf).subset
    (fun _ hz => hz.1)
  have hn : t.Nonempty := ⟨(a,a),⟨Or.inl h.ha,h.ha⟩,by simpa using ds_pos h.ne⟩
  obtain ⟨⟨x,y⟩,⟨⟨hx,hy⟩,hxy⟩,hm⟩ := exists_max_image t (fun z => ds z.1 z.2) ht hn
  change ds x y < ds a b at hxy
  refine ⟨x,hx,y,hy,hxy,by linarith,?_⟩
  intro z hz w hw hw'
  exact lt_of_le_of_lt (hm (z,w) ⟨⟨hz,hw⟩,hw'⟩) (show ds x y < (ds x y + ds a b)/2 by linarith)

theorem Gap.short (g : Gap s a b d) (h : DiamPair s a b) {x y : Plane}
    (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) :
    ∀ z ∈ convexHull ℝ s, ds (half x y) z < d := by
  have hh : half x y ∈ samples s := Or.inr ⟨(x,y),⟨hx,hy⟩,rfl⟩
  have h0 : s ⊆ {z | ds z (half x y) < d} := by
    intro z hz
    change ds z _ < _
    rw [ds_comm]
    exact g.2 _ hh _ hz (ds_lt_mix (h.bound _ hx _ hz) (h.bound _ hy _ hz) hne (by
      norm_num [mem_Ioo]))
  have hc : Convex ℝ {z | ds z (half x y) < d} := by
    intro z hz w hw t u ht hu htu
    change ds z _ < _ at hz
    change ds w _ < _ at hw
    change ds (t • z + u • w) _ < _
    rw [show t • z + u • w = mix z w u by unfold mix; rw [show 1-u=t by linarith]]
    exact lt_of_le_of_lt (ds_le_mix (le_max_left _ _) (le_max_right _ _) ⟨hu,by linarith⟩)
      (max_lt hz hw)
  intro z hz
  rw [ds_comm]
  exact convexHull_min h0 hc hz

theorem half_mem {x y : Plane} (hx : x ∈ s) (hy : y ∈ s) : half x y ∈ convexHull ℝ s :=
  mix_mem (convex_convexHull ℝ s) (subset_convexHull _ _ hx) (subset_convexHull _ _ hy)
    (by norm_num [mem_Icc])

theorem side_half (a b x : Plane) : side a (half a b) x = side a b x / 2 := by
  simp [half,side_mix_r]; ring

structure Setup (s : Set Plane) (a b p q : Plane) (d : ℝ) : Prop where
  hi : (interior (convexHull ℝ s)).Nonempty
  ext : ∀ x ∈ s, x ∈ (convexHull ℝ s).extremePoints ℝ
  diam : DiamPair s a b
  gap : Gap s a b d
  one : ∀ x ∈ s, ds a x = ds a b → 0 ≤ side a b x
  rail : Rails (convexHull ℝ s) a b p q
  hp : ∀ z ∈ convexHull ℝ s, ds p z < d
  hq : ∀ z ∈ convexHull ℝ s, ds q z < d

theorem make_setup (h : DiamPair s a b) (hg : Gap s a b d)
    (hi : (interior (convexHull ℝ s)).Nonempty)
    (hx : ∀ x ∈ s, x ∈ (convexHull ℝ s).extremePoints ℝ)
    (ho : ∀ x ∈ s, ds a x = ds a b → 0 ≤ side a b x)
    (hp : p ∈ s) (hpa : p ≠ a) (hpl : ∀ x ∈ s, side a p x ≤ 0)
    (hp' : 0 < side a b p ∨ p = b)
    (hq : q ∈ s) (hqb : q ≠ b) (hql : ∀ x ∈ s, side b q x ≤ 0)
    (hq' : 0 < side b a q ∨ q = a) :
    Setup s a b (half a p) (half b q) d := by
  have hpL : side a p b < 0 ∨ p = b := by rw [swap_end a b p,neg_lt_zero]; exact hp'
  have hqL : side b q a < 0 ∨ q = a := by rw [swap_end b a q,neg_lt_zero]; exact hq'
  have hn : p = b → q ≠ a := by
    rintro rfl rfl
    obtain ⟨x,hx',hne⟩ := h.offline hi
    have ht := hql _ hx'
    rw [side_rev] at ht
    exact hne (le_antisymm (hpl _ hx') (neg_nonpos.mp ht))
  refine ⟨hi,hx,h,hg,ho,?_,hg.short h h.ha hp hpa.symm,hg.short h h.hb hq hqb.symm⟩
  refine ⟨subset_convexHull _ _ h.ha,subset_convexHull _ _ h.hb,half_mem h.ha hp,half_mem h.hb hq,
    ?_,?_,?_,?_⟩
  · intro z hz
    rw [side_half]
    exact div_nonpos_of_nonpos_of_nonneg (side_hull hpl _ hz) (by norm_num)
  · intro z hz
    rw [side_half]
    exact div_nonpos_of_nonpos_of_nonneg (side_hull hql _ hz) (by norm_num)
  · rcases hpL with h1|rfl
    · left; rw [side_half]; linarith
    right
    have h2 := hq'.resolve_right (hn rfl)
    rw [side_rev] at h2
    rw [side_half, half, side_mix,side_r]
    linarith
  · rcases hqL with h1|rfl
    · left; rw [side_half]; linarith
    right
    have h2 := hp'.resolve_right (fun he => hn he rfl)
    rw [side_half, half, side_mix,side_r,side_rev]
    linarith


noncomputable def below (v : List Plane) (a b : Plane) :=
  v.filter (fun x => decide (side a b x < 0))

theorem below_iff {v : List Plane} :
    x ∈ pts (below v a b) ↔ x ∈ pts v ∧ side a b x < 0 := by
  simp [below,pts]

theorem below_sub {v : List Plane} : pts (below v a b) ⊆ pts v :=
  fun _ hx => (below_iff.mp hx).1

theorem off_ne (hh : side a b x < 0) : x ≠ a ∧ x ≠ b :=
  ⟨fun h => by simp [h] at hh, fun h => by simp [h] at hh⟩

variable {v : List Plane}

theorem Setup.parts (h : Setup (pts v) a b p q d) :
    pts v ⊆ insert a (pts (below v a b)) ∪ insert b (pts (below v b a)) := by
  intro z hz
  by_cases ha : z = a
  · exact Or.inl (Or.inl ha)
  by_cases hb : z = b
  · exact Or.inr (Or.inl hb)
  rcases lt_or_gt_of_ne (h.diam.not_flat hz (h.ext _ hz) ha hb) with hn|hn
  · exact Or.inl (Or.inr (below_iff.mpr ⟨hz,hn⟩))
  exact Or.inr (Or.inr (below_iff.mpr ⟨hz,by rw [side_rev]; linarith⟩))

theorem half_wide (h : DiamPair (pts v) a b) (g : Gap (pts v) a b d) :
    Wide (pts (below v a b)) d := by
  intro x hx y hy
  obtain ⟨h1,h2⟩ := below_iff.mp hx
  obtain ⟨h3,h4⟩ := below_iff.mp hy
  obtain ⟨ha,hb⟩ := off_ne h2
  obtain ⟨hc,hd⟩ := off_ne h4
  exact (g.2 _ (Or.inl h1) _ h3
    (h.lt_half h1 h3 ha hb hc hd (mul_nonneg_of_nonpos_of_nonpos h2.le h4.le))).le

theorem cap_wide (h : DiamPair (pts v) a b) (g : Gap (pts v) a b d)
    (ho : ∀ x ∈ pts v, ds a x = ds a b → 0 ≤ side a b x) :
    Wide (insert a (pts (below v a b))) d := by
  have hd : 0 < d := by
    have hh := g.2 _ (Or.inl h.ha) _ h.ha (by simpa using ds_pos h.ne)
    simpa using hh
  refine (half_wide h g).ins ?_ hd.le
  intro z hz
  obtain ⟨hz,hz'⟩ := below_iff.mp hz
  exact (g.2 _ (Or.inl h.ha) _ hz (lt_of_le_of_ne (h.bound _ h.ha _ hz)
    (fun he => hz'.not_ge (ho _ hz he)))).le


noncomputable def lowerCap (v : List Plane) (a b q : Plane) := q :: a :: below v a b
def upperCap (U : List Plane) (b p : Plane) := p :: b :: U

theorem Setup.okR (h : Setup (pts v) a b p q d)
    {t u : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1) :
    ∀ z ∈ insert b (pts (below v b a)), side (mix b q u) (mix a p t) z < 0 := by
  rintro z (rfl|hz)
  · rw [side_at_start]; exact mul_neg_of_pos_of_neg hu.1 (h.rail.symm.str ht)
  obtain ⟨hz,hz'⟩ := below_iff.mp hz
  exact h.rail.symm.neg (convex_convexHull _ _) hu ht (h.ext z hz) hz'

theorem Setup.mkDeck (h : Setup (pts v) a b p q d) (U : List Plane)
    (hU : pts U ⊆ convexHull ℝ (pts v))
    (hI : (interior (region (lowerCap v a b q) (upperCap U b p))).Nonempty)
    (hW : Wide (insert b (pts U)) d)
    (hS : ∀ t ∈ Ioo (0:ℝ) 1, ∀ u ∈ Ioo (0:ℝ) 1, ∀ z ∈ pts U,
      side (mix b q u) (mix a p t) z < 0) :
    Deck (region (lowerCap v a b q) (upperCap U b p)) (lowerCap v a b q) (upperCap U b p)
      a b p q d := by
  let K := convexHull ℝ (pts v)
  let W := region (lowerCap v a b q) (upperCap U b p)
  have hl : insert a (pts (below v a b)) ⊆ K :=
    insert_subset h.rail.ha (below_sub.trans (subset_convexHull _ _))
  have hr : insert b (pts U) ⊆ K := insert_subset h.rail.hb hU
  have hsub : W ⊆ K := by
    apply convexHull_min _ (convex_convexHull ℝ _)
    simp only [lowerCap,upperCap,pts_cons]
    exact union_subset (insert_subset h.rail.hq hl) (insert_subset h.rail.hp hr)
  have hr' : Rails W a b p q := by
    have ha : a ∈ W := subset_convexHull ℝ _ (Or.inl (by simp [lowerCap,pts]))
    have hb : b ∈ W := subset_convexHull ℝ _ (Or.inr (by simp [upperCap,pts]))
    have hp : p ∈ W := subset_convexHull ℝ _ (Or.inr (by simp [upperCap,pts]))
    have hq : q ∈ W := subset_convexHull ℝ _ (Or.inl (by simp [lowerCap,pts]))
    exact ⟨ha,hb,hp,hq,fun x hx => h.rail.l _ (hsub hx),fun x hx => h.rail.r _ (hsub hx),
      h.rail.crossL,h.rail.crossR⟩
  have hd : 0 ≤ d := (ds_nn _ _).trans (h.hp _ h.rail.ha).le
  refine ⟨hI,rfl,hr',by simp [lowerCap,pts],by simp [upperCap,pts],by simp [upperCap,pts],
    ?_,?_,?_,?_,fun x hx => h.hp _ (hsub hx),fun x hx => h.hq _ (hsub hx),h.gap.1⟩
  · intro t ht u hu z hz
    simp only [lowerCap,pts_cons,mem_insert_iff] at hz
    rcases hz with rfl|rfl|hz
    · rw [side_rev,side_mix_l,side_l,swap_end b, mul_zero,add_zero]
      exact neg_neg_of_pos (mul_pos (sub_pos.mpr hu.2) (neg_pos.mpr (h.rail.symm.str ht)))
    · rw [side_at_start]; exact mul_neg_of_pos_of_neg ht.1 (h.rail.str hu)
    obtain ⟨hz,hz'⟩ := below_iff.mp hz
    exact h.rail.neg (convex_convexHull _ _) ht hu (h.ext z hz) hz'
  · intro t ht u hu z hz
    simp only [upperCap,pts_cons,mem_insert_iff] at hz
    rcases hz with rfl|rfl|hz
    · rw [side_rev,side_mix_l,side_l,swap_end a, mul_zero,add_zero]
      exact neg_neg_of_pos (mul_pos (sub_pos.mpr ht.2) (neg_pos.mpr (h.rail.str hu)))
    · rw [side_at_start]; exact mul_neg_of_pos_of_neg hu.1 (h.rail.symm.str ht)
    exact hS t ht u hu _ hz
  · simp only [lowerCap,pts_cons]
    exact (cap_wide h.diam h.gap h.one).ins (fun z hz => (h.hq _ (hl hz)).le) hd
  · simp only [upperCap,pts_cons]
    exact hW.ins (fun z hz => (h.hp _ (hr hz)).le) hd

theorem Setup.normal (h : Setup (pts v) a b p q d)
    (ho : ∀ x ∈ pts v, ds b x = ds a b → 0 ≤ side b a x) :
    Deck (convexHull ℝ (pts v)) (lowerCap v a b q) (upperCap (below v b a) b p) a b p q d := by
  have hg : Gap (pts v) b a d := by unfold Gap; rw [ds_comm b a]; exact h.gap
  have hw := cap_wide h.diam.symm hg (by rw [ds_comm b a]; exact ho)
  have he : region (lowerCap v a b q) (upperCap (below v b a) b p) = convexHull ℝ (pts v) := by
    simp only [region,lowerCap,upperCap,pts_cons]
    refine Subset.antisymm (convexHull_min (union_subset ?_ ?_) (convex_convexHull _ _))
      (convexHull_mono (h.parts.trans (union_subset_union (subset_insert _ _) (subset_insert _ _))))
    · exact insert_subset h.rail.hq (insert_subset h.rail.ha (below_sub.trans (subset_convexHull _ _)))
    · exact insert_subset h.rail.hp (insert_subset h.rail.hb (below_sub.trans (subset_convexHull _ _)))
  have hd := h.mkDeck (below v b a) (below_sub.trans (subset_convexHull _ _))
    (by rw [he]; exact h.hi) hw (fun _ ht _ hu z hz => h.okR ht hu z (Or.inr hz))
  rwa [he] at hd


structure Corner (v : List Plane) (a b m q r : Plane) (d : ℝ) : Prop where
  base : Setup (pts v) a b (half a m) q d
  belowQ : q ∈ convexHull ℝ (insert a (insert b {x ∈ pts v | side a b x < 0}))
  hm : m ∈ pts v
  above : side a b m > 0
  supM : ∀ z ∈ pts v, side a m z ≤ 0
  hr : r ∈ pts v
  aboveR : side b a r < 0
  supR : ∀ z ∈ pts v, side b z r ≤ 0
  matchR : ∃ z ∈ pts (below v b a), ds b z = ds a b

variable {m c : Plane}

theorem corner_of_conflict (h : Setup (pts v) a b (half a m) q d)
    (hq : q ∈ convexHull ℝ (insert a (insert b {x ∈ pts v | side a b x < 0})))
    (hm : m ∈ pts v) (hl : ∀ x ∈ pts v, side a m x ≤ 0)
    (hm' : 0 < side a b m ∨ m = b)
    (hc : c ∈ pts v) (he : ds b c = ds a b) (hc' : side b a c < 0) :
    ∃ r, Corner v a b m q r d := by
  have h1 : 0 < side a b m := hm'.resolve_right (by
    rintro rfl
    have hh := hl _ hc
    rw [side_rev] at hc'
    linarith)
  have h2 := h.diam.symm
  obtain ⟨r,⟨hr,hrb⟩,hs⟩ := (h2.extrema v.finite_toSet (t:={x ∈ pts v | x ≠ b})
    (fun _ hx => hx.1) ⟨a,h2.hb,h2.ne.symm⟩ (by simp)).2
  have hle : ∀ x ∈ pts v, side b x r ≤ 0 := by
    intro x hx
    by_cases hb : x = b
    · simp [hb]
    exact hs _ ⟨hx,hb⟩
  refine ⟨r,h,hq,hm,h1,hl,hr,?_,hle,c,below_iff.mpr ⟨hc,hc'⟩,he⟩
  have hh := mul_nonpos_of_nonneg_of_nonpos (ds_nn b a) (hle _ hc)
  rw [area_id] at hh
  exact neg_of_mul_neg_right (lt_of_le_of_lt (sub_nonpos.mp hh)
    (mul_neg_of_pos_of_neg (h2.proj hr hrb) hc')) (h2.proj hc (off_ne hc').1).le

theorem Corner.supports (h : Corner v a b m q c d) :
    (∀ z ∈ convexHull ℝ (pts v), side a m z ≤ 0) ∧
    (∀ z ∈ convexHull ℝ (pts v), side c b z ≤ 0) := by
  refine ⟨side_hull h.supM,side_hull ?_⟩
  intro z hz
  rw [← side_rot c b z]
  exact h.supR z hz

theorem Corner.chord (h : Corner v a b m q c d) {t u : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ico (0:ℝ) 1) :
    Chord (convexHull ℝ (pts v)) (mix a m t) (mix b (half b c) u) := by
  have hb := half_mem h.base.diam.hb h.hr
  refine chord_of_support (mix_mem (convex_convexHull _ _) h.base.rail.ha
    (subset_convexHull _ _ h.hm) (Ioo_subset_Icc_self ht))
    (mix_mem (convex_convexHull _ _) h.base.rail.hb hb ⟨hu.1,hu.2.le⟩)
    h.supports.1 h.supports.2 (by simp [side_mix]) ?_ (by simp [half,side_mix]) ?_
  · rw [side_mix,swap_end a b m]
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr hu.2) (neg_lt_zero.mpr h.above))
      (mul_nonpos_of_nonneg_of_nonpos hu.1 (h.supports.1 _ hb))
  · rw [side_mix,← side_rot c b a]
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr ht.2) h.aboveR)
      (mul_nonpos_of_nonneg_of_nonpos ht.1.le (h.supports.2 _ (subset_convexHull _ _ h.hm)))

theorem Corner.cut (h : Corner v a b m q c d) {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) :
    let p := half a m
    let w := mix b (half b c) u
    Split (convexHull ℝ (pts v))
      (region (lowerCap v a b q) (upperCap [w] b p))
      (hull (w :: p :: below v b a)) := by
  intro p w
  let K := convexHull ℝ (pts v)
  have hm : m ∈ K := subset_convexHull _ _ h.hm
  have hb : half b c ∈ K := half_mem h.base.diam.hb h.hr
  have hw : w ∈ K := mix_mem (convex_convexHull _ _) h.base.rail.hb hb ⟨hu.1,hu.2.le⟩
  have hk : ∀ k ∈ Ioc (0:ℝ) 1,
      Chord K (mix a m (k*(1/2))) (mix b (half b c) (k*u)) := by
    intro k hk
    exact h.chord ⟨by exact mul_pos hk.1 (by norm_num), by linarith [hk.2]⟩
      ⟨mul_nonneg hk.1.le hu.1,lt_of_le_of_lt (mul_le_of_le_one_left hu.1 hk.2) hu.2⟩
  have hl : ∀ z ∈ pts (below v a b), side p w z < 0 := by
    intro z hz
    obtain ⟨hz,hs⟩ := below_iff.mp hz
    exact move_sign h.base.rail.ha hm h.base.rail.hb hb (h.base.ext _ hz)
      (by norm_num [mem_Ico]) hu hk hs
  have hr : ∀ z ∈ pts (below v b a), side w p z < 0 := by
    intro z hz
    obtain ⟨hz,hs⟩ := below_iff.mp hz
    exact move_sign h.base.rail.hb hb h.base.rail.ha hm (h.base.ext _ hz)
      hu (by norm_num [mem_Ico]) (fun k hk' => (hk k hk').symm) hs
  have ha : side p w a < 0 := by
    rw [show p = mix a m (1/2) by rfl, side_at_start]
    apply mul_neg_of_pos_of_neg (by norm_num)
    unfold w
    rw [side_mix,swap_end a b m]
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr hu.2) (neg_lt_zero.mpr h.above))
      (mul_nonpos_of_nonneg_of_nonpos hu.1 (h.supports.1 _ hb))
  have hb' : side p w b ≤ 0 := by
    unfold w
    rw [side_rev,side_at_start,side_half,side_rev c b p]
    have hh := h.supports.2 _ h.base.rail.hp
    exact neg_nonpos.mpr (mul_nonneg hu.1 (by unfold p; linarith))
  have hq : side p w q ≤ 0 := by
    have hh := side_hull (a:=p) (b:=w) (s:=insert a (insert b (pts (below v a b)))) (by
      rintro z (rfl|rfl|hz)
      · exact ha.le
      · exact hb'
      exact (hl _ hz).le)
    exact hh _ (by
      apply convexHull_mono _ h.belowQ
      intro x hx
      rcases hx with hxa|hxb|⟨hx,hhx⟩
      · exact Or.inl hxa
      · exact Or.inr (Or.inl hxb)
      exact Or.inr (Or.inr (below_iff.mpr ⟨hx,hhx⟩)))
  change Split _ (convexHull ℝ (pts (lowerCap v a b q) ∪ pts (upperCap [w] b p)))
    (convexHull ℝ (pts (w :: p :: below v b a)))
  simp only [lowerCap,upperCap,pts_cons,pts_nil,insert_empty_eq]
  have hsub1 : pts (below v a b) ⊆ K := below_sub.trans (subset_convexHull _ _)
  have hsub2 : pts (below v b a) ⊆ K := below_sub.trans (subset_convexHull _ _)
  refine chord_cut h.base.hi (a:=p) (b:=w) (h.chord (by norm_num [mem_Ioo]) hu)
    ?_ ?_ (by simp) (by simp) ?_ ?_ ⟨a,by simp,ha⟩ ?_
  · intro z hz
    rcases h.base.parts hz with (hz|hz)|(hz|hz)
    · exact Or.inl (Or.inl (Or.inr (Or.inl hz)))
    · exact Or.inl (Or.inl (Or.inr (Or.inr hz)))
    · exact Or.inl (Or.inr (Or.inr (Or.inl hz)))
    exact Or.inr (Or.inr (Or.inr hz))
  · exact union_subset (union_subset (insert_subset h.base.rail.hq (insert_subset h.base.rail.ha hsub1))
      (insert_subset h.base.rail.hp (insert_subset h.base.rail.hb (singleton_subset_iff.mpr hw))))
      (insert_subset hw (insert_subset h.base.rail.hp hsub2))
  · rintro z ((rfl|rfl|hz)|(rfl|rfl|hz))
    · exact hq
    · exact ha.le
    · exact (hl _ hz).le
    · simp
    · exact hb'
    · rw [mem_singleton_iff] at hz
      rw [hz,side_r]
  · rintro z (rfl|rfl|hz)
    · simp
    · simp
    exact (hr _ hz).le
  · obtain ⟨z,hz,_⟩ := h.matchR
    exact ⟨z,Or.inr (Or.inr hz),hr _ hz⟩


theorem Corner.rest (h : Corner v a b m q c d) {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) :
    let p := half a m
    let w := mix b (half b c) u
    Deck (region (lowerCap v a b q) (upperCap [w] b p))
      (lowerCap v a b q) (upperCap [w] b p) a b p q d := by
  intro p w
  have hv : half b c ∈ convexHull ℝ (pts v) := half_mem h.base.diam.hb h.hr
  have hw : w ∈ convexHull ℝ (pts v) :=
    mix_mem (convex_convexHull _ _) h.base.rail.hb hv ⟨hu.1,hu.2.le⟩
  have hd : 0 ≤ d := (ds_nn _ _).trans (h.base.hp _ hw).le
  have hs := h.base.gap.short h.base.diam h.base.diam.hb h.hr (off_ne h.aboveR).1.symm
  have hw' : ds w b ≤ d := ds_le_mix (by simpa) (hs _ h.base.rail.hb).le ⟨hu.1,hu.2.le⟩
  apply h.base.mkDeck [w] (by simpa [pts] using hw) (h.cut hu).fullL
  · rw [pts_cons,pts_nil,insert_empty_eq]
    apply Wide.ins _ _ hd
    · simp [Wide,hd]
    simpa [Near,ds_comm b w] using hw'
  · intro t ht z hz x hx
    simp [pts] at hx
    subst x
    have h1 := h.base.okR ht hz b (Or.inl rfl)
    have h2 := h.base.okR ht hz c (Or.inr (below_iff.mpr ⟨h.hr,h.aboveR⟩))
    unfold half at h1 h2
    unfold w half
    rw [side_mix,side_mix]
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr hu.2) h1)
      (mul_nonpos_of_nonneg_of_nonpos hu.1 (by linarith))

theorem Gap.flip (h : Gap s a b d) : Gap s b a d := by unfold Gap; rw [ds_comm b a]; exact h

theorem Corner.top (h : Corner v a b m q c d) {u : ℝ}
    (hu : u ∈ Ico (0:ℝ) 1) (ht : Touch (mix b (half b c) u) (pts (below v b a)) d) :
    ExactD (pts (mix b (half b c) u :: half a m :: below v b a)) d := by
  rw [pts_cons,pts_cons,insert_comm]
  have hw := half_wide h.base.diam.symm h.base.gap.flip
  apply (ht.exactD hw).ins
  intro y hy
  rcases hy with rfl|hy
  · exact (h.base.hp _ (mix_mem (convex_convexHull _ _) h.base.rail.hb
      (half_mem h.base.diam.hb h.hr) ⟨hu.1,hu.2.le⟩)).le
  exact (h.base.hp _ (subset_convexHull _ _ (below_sub hy))).le


theorem Split.flip (h : Split s l r) : Split s r l :=
  ⟨(union_comm _ _).trans h.cover,h.disj.symm,h.fullR,h.fullL⟩

theorem region_append (l r : List Plane) : region l r = hull (l ++ r) := by
  unfold region hull
  congr 1
  ext x
  simp [pts]

theorem diam_inside (h : DiamPair (pts v) a b) {T : List Plane}
    (ht : hull T ⊆ convexHull ℝ (pts v)) (x y : Plane) (hx : x ∈ T) (hy : y ∈ T)
    (he : ds x y = ds a b) : ExactD (pts T) (ds a b) := by
  refine ⟨?_,x,hx,y,hy,he⟩
  have aux : ∀ z, (∀ w ∈ pts v, ds w z ≤ ds a b) →
      ∀ w ∈ convexHull ℝ (pts v), ds w z ≤ ds a b := by
    intro z hh w hw
    have hc : Convex ℝ {u | ds u z ≤ ds a b} := by
      intro x hx y hy t u ht' hu htu
      change ds (t • x + u • y) z ≤ ds a b
      rw [show t • x + u • y = mix x y u by unfold mix; rw [show 1-u=t by linarith]]
      exact ds_le_mix hx hy ⟨hu,by linarith⟩
    exact convexHull_min (fun x hx => hh x hx) hc hw
  intro z hz w hw
  apply aux w _ z (ht (subset_convexHull ℝ (pts T) hz))
  intro u hu
  rw [ds_comm]
  exact aux u (fun x hx => h.bound _ hx _ hu) w (ht (subset_convexHull ℝ (pts T) hw))

noncomputable def duo (v : List Plane) (a b p q : Plane) :=
  vertices (b :: p :: below v b a) ++ vertices (lowerCap v a b q ++ upperCap [b] b p)

theorem Corner.two (h : Corner v a b m q c d) :
    Tiling (convexHull ℝ (pts v)) (ds a b) 2 (duo v a b (half a m) q) := by
  have hs := h.cut (u:=0) (by norm_num [mem_Ico])
  simp only [mix_zero,region_append] at hs
  obtain ⟨z,hz,he⟩ := h.matchR
  refine tile_cons _ hs.flip (diam_inside h.base.diam hs.subR b z (by simp)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)) he) ?_
  exact tile_one _ hs.fullL (diam_inside h.base.diam hs.subL a b
    (by simp [lowerCap]) (by simp [upperCap]) rfl)

theorem Corner.many (h : Corner v a b m q c d) (k : ℕ) :
    ∃ out, Tiling (convexHull ℝ (pts v)) d (k+3) out := by
  obtain ⟨z,hz,he⟩ := h.matchR
  have hs := h.base.gap.short h.base.diam h.base.diam.hb h.hr (off_ne h.aboveR).1.symm
  obtain ⟨x,_,_,hu,hh⟩ := contact (s:=pts (below v b a)) (below v b a).finite_toSet
    (a:=b) (d:=d) ⟨z,hz,by rw [he]; exact h.base.gap.1⟩
    (fun y hy => hs _ (subset_convexHull _ _ (below_sub hy)))
  have hu' := Ioo_subset_Ico_self hu
  obtain ⟨out,ht⟩ := (h.rest hu').has k
  exact ⟨_,tile_cons _ (h.cut hu').flip (h.top hu' hh) ht⟩


theorem make_tiling (hv : IsInputPolygon v) (k : ℕ) :
    ∃ d out, Tiling (hull v) d (k+2) out := by
  have hi : (interior (convexHull ℝ (pts v))).Nonempty := hv.2.1
  have hf : (pts v).Finite := v.finite_toSet
  obtain ⟨a,b,h,ho⟩ := choose_diam hf hi
  obtain ⟨x,_,y,_,_,hg⟩ := choose_gap h hf
  obtain ⟨m,hm,hma,hl,hp'⟩ := h.support hf
  obtain ⟨r,hr,hrb,hrl,hr'⟩ := h.symm.support hf
  have hs := make_setup h hg hi hv.2.2 ho hm hma hl hp' hr hrb hrl hr'
  by_cases hn : ∀ z ∈ pts v, ds b z = ds a b → 0 ≤ side b a z
  · exact ⟨_,(hs.normal hn).has k⟩
  push Not at hn
  obtain ⟨c,hc,he,hc'⟩ := hn
  have hq : half b r ∈ convexHull ℝ (insert a (insert b {z ∈ pts v | side a b z < 0})) := by
    apply half_mem (Or.inr (Or.inl rfl))
    rcases hr' with ht|ht
    · rw [side_rev] at ht
      exact Or.inr (Or.inr ⟨hr,by linarith⟩)
    exact Or.inl ht
  obtain ⟨z,hz⟩ := corner_of_conflict hs hq hm hl hp' hc he hc'
  cases k with
  | zero => exact ⟨_,_,hz.two⟩
  | succ k => exact ⟨_,hz.many k⟩

theorem Tiling.partition {n : ℕ} {out : List ℝ} (h : Tiling (hull v) d n out) :
    ∃ pieces : Fin n → List Plane, EqualDiameterPartition v n pieces ∧
      (List.ofFn pieces).flatMap vertices = out := by
  obtain ⟨w,ho,hu,hi,hj,hd⟩ := h
  exact ⟨w,⟨hu,hi,hj,fun i j => (hd i).trans (hd j).symm⟩,ho⟩


namespace RAM

abbrev Tape := ℤ → ℝ
abbrev Prog := List Instruction

structure Block where
  len : ℕ
  code : ℕ → Prog
  size : ∀ pc, (code pc).length = len

def AtPC (P : Prog) (pc : ℕ) (C : Prog) : Prop :=
  ∀ i ins, C[i]? = some ins → P[pc+i]? = some ins

variable {P A B : Prog} {j : ℕ}

theorem AtPC.left (h : AtPC P j (A ++ B)) : AtPC P j A := by
  intro i x hx
  apply h i x
  have hi : i < A.length := by
    by_contra! hh
    rw [List.getElem?_eq_none hh] at hx
    cases hx
  rwa [List.getElem?_append_left hi]

theorem AtPC.right (h : AtPC P j (A ++ B)) : AtPC P (j + A.length) B := by
  intro i x hx
  rw [Nat.add_assoc]
  apply h
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  exact hx

theorem AtPC.first {x : Instruction} (h : AtPC P j (x :: A)) : P[j]? = some x := h 0 _ rfl

theorem AtPC.tail {x : Instruction} (h : AtPC P j (x :: A)) : AtPC P (j+1) A :=
  AtPC.right (A:=[x]) h

def Walk (P : Prog) (i j : ℕ) (T U : Tape) (o : List ℝ) (cost : ℕ) : Prop :=
  ∀ s : State, s.pc = i → readCell s = T → ∃ t ≤ cost, ∃ s', run P t s = some s' ∧
    s'.pc = j ∧ readCell s' = U ∧ s'.outputRev = o.reverse ++ s.outputRev

variable {i k t u : ℕ} {T U V : Tape} {o w : List ℝ}

theorem Walk.trans (h : Walk P i j T U o t) (g : Walk P j k U V w u) :
    Walk P i k T V (o ++ w) (t+u) := by
  intro s hs hr
  obtain ⟨n,hn,s',h',hp,ht,ho⟩ := h s hs hr
  obtain ⟨m,hm,r,hrun,hpc,hT,hO⟩ := g s' hp ht
  exact ⟨n+m, Nat.add_le_add hn hm,r,by rw [run_add,h',Option.bind_some,hrun],hpc,hT,
    by rw [hO,ho,List.reverse_append,List.append_assoc]⟩

theorem Walk.one (h : ∀ s : State, s.pc = i → readCell s = T →
    ∃ s', step P s = some s' ∧ s'.pc = j ∧ readCell s' = U ∧ s'.outputRev = o.reverse ++ s.outputRev) :
    Walk P i j T U o 1 := by
  intro s hs hr
  obtain ⟨s',ha,hb⟩ := h s hs hr
  exact ⟨1,le_rfl,s',by simp [run,ha],hb⟩

theorem walkTest {a : ℤ} {x y : ℕ} (h : P[i]? = some (.negative a x y)) :
    Walk P i (if T a < 0 then x else y) T T [] 1 := by
  apply Walk.one
  intro s hs hr
  simp [step,hs,h,hr]
  exact hr

theorem walkGoto (h : P[i]? = some (.negative 0 j j)) : Walk P i j T T [] 1 := by
  simpa using walkTest (T:=T) h

def Does (b : Block) (T U : Tape) (o : List ℝ) (cost : ℕ) :=
  ∀ P i, AtPC P i (b.code i) → Walk P i (i+b.len) T U o cost

variable {b c : Block}

theorem Does.mono (h : Does b T U o t) (hu : t ≤ u) : Does b T U o u := by
  intro P i hp s hs hr
  obtain ⟨n,hn,ha⟩ := h P i hp s hs hr
  exact ⟨n,hn.trans hu,ha⟩

def seqB (b c : Block) : Block :=
  ⟨b.len+c.len, fun i => b.code i ++ c.code (i+b.len), by simp [Block.size]⟩

theorem Does.seq (hb : Does b T U o t) (hc : Does c U V w u) :
    Does (seqB b c) T V (o ++ w) (t+u) := by
  intro P i hp
  change AtPC P i (b.code i ++ c.code (i+b.len)) at hp
  have h2 := hp.right
  rw [b.size] at h2
  change Walk P i (i+(b.len+c.len)) _ _ _ _
  rw [← Nat.add_assoc]
  exact (hb _ _ hp.left).trans (hc _ _ h2)

def single (x : Instruction) : Block := ⟨1,fun _ => [x],fun _ => rfl⟩

def wr (T : Tape) (a : ℤ) (r : ℝ) : Tape := Function.update T a r

theorem read_write (s : State) (a : ℤ) (r : ℝ) :
    readCell (writeCell {s with pc := s.pc + 1} a r) = wr (readCell s) a r := by
  funext z
  simp [readCell,writeCell,wr,Function.update_apply]

theorem constant (a : ℤ) (r : ℚ) : Does (single (.constant a r)) T (wr T a r) [] 1 := by
  intro P i h
  apply Walk.one
  intro s hs ht
  have hh := h.first
  refine ⟨writeCell {s with pc := s.pc + 1} a r,?_,?_,?_,rfl⟩
  · simp [step,hs,hh]
  · simp [writeCell,hs,single]
  rw [read_write,ht]

theorem arith (op : Arithmetic) (a m n : ℤ) (r : ℝ)
    (he : scalarOp op (T m) (T n) = some r) :
    Does (single (.arithmetic op a m n)) T (wr T a r) [] 1 := by
  intro P i h
  apply Walk.one
  intro s hs ht
  have hh := h.first
  refine ⟨writeCell {s with pc := s.pc + 1} a r,?_,?_,?_,rfl⟩
  · simp [step,hs,hh,ht,he]
  · simp [writeCell,hs,single]
  rw [read_write,ht]

theorem root (a : ℤ) (ms : List ℤ) (j : ℕ) (r : ℝ)
    (he : indexedRoot (ms.map T) j = some r) :
    Does (single (.root a ms j)) T (wr T a r) [] 1 := by
  intro P i h
  apply Walk.one
  intro s hs ht
  have hh := h.first
  refine ⟨writeCell {s with pc := s.pc + 1} a r,?_,?_,?_,rfl⟩
  · simp [step,hs,hh,ht,he]
  · simp [writeCell,hs,single]
  rw [read_write,ht]

theorem emit (a : ℤ) : Does (single (.emit a)) T T [T a] 1 := by
  intro P i h
  apply Walk.one
  intro s hs ht
  refine ⟨{s with pc := s.pc + 1, outputRev := T a :: s.outputRev},?_,by simp [single,hs],ht,rfl⟩
  simp [step,hs,h.first,ht]

def slide (T : Tape) (a : ℤ) : Tape := fun z => T (a + z)

theorem right : Does (single .right) T (slide T 1) [] 1 := by
  intro P i h
  apply Walk.one
  intro s hs ht
  refine ⟨{s with pc := s.pc + 1, head := s.head + 1},?_,by simp [single,hs],?_,rfl⟩
  · simp [step,hs,h.first]
  rw [← ht]; funext z; simp [readCell,slide,add_assoc]

theorem left : Does (single .left) T (slide T (-1)) [] 1 := by
  intro P i h
  apply Walk.one
  intro s hs ht
  refine ⟨{s with pc := s.pc + 1, head := s.head - 1},?_,by simp [single,hs],?_,rfl⟩
  · simp [step,hs,h.first]
  rw [← ht]; funext z; simp [readCell,slide,sub_eq_add_neg,add_assoc]


def forkB (a : ℤ) (b c : Block) : Block :=
  ⟨1+b.len+1+c.len,fun i =>
    .negative a (i+1) (i+1+b.len+1) :: (b.code (i+1) ++
    (.negative 0 (i+(1+b.len+1+c.len)) (i+(1+b.len+1+c.len)) :: c.code (i+1+b.len+1))),
    by intro i; simp [Block.size]; omega⟩

theorem branchL {a : ℤ} (hn : T a < 0) (hb : Does b T U o t) :
    Does (forkB a b c) T U o (1+t+1) := by
  intro P i hp
  unfold forkB at hp ⊢
  dsimp only at hp ⊢
  have h1 := walkTest (T:=T) hp.first
  rw [if_pos hn] at h1
  have h2 := hb _ _ hp.tail.left
  have h3 := hp.tail.right.first
  rw [b.size] at h3
  simpa only [List.nil_append,List.append_nil] using ((h1.trans h2).trans (walkGoto h3))

theorem branchR {a : ℤ} (hn : ¬ T a < 0) (hc : Does c T U o t) :
    Does (forkB a b c) T U o (1+t) := by
  intro P i hp
  unfold forkB at hp ⊢
  dsimp only at hp ⊢
  have h1 := walkTest (T:=T) hp.first
  rw [if_neg hn] at h1
  have h2 := hp.tail.right.tail
  rw [b.size] at h2
  simpa only [List.nil_append,Nat.add_assoc] using h1.trans (hc _ _ h2)

def loopB (a : ℤ) (b : Block) : Block :=
  ⟨1+b.len+1,fun i =>
    .negative a (i+1) (i+(1+b.len+1)) :: (b.code (i+1) ++ [.negative 0 i i]),
    by intro i; simp [Block.size]; omega⟩

theorem loopDone {a : ℤ} (hn : ¬ T a < 0) : Does (loopB a b) T T [] 1 := by
  intro P i hp
  unfold loopB at hp ⊢
  dsimp only at hp ⊢
  simpa only [if_neg hn] using walkTest (T:=T) hp.first

theorem loopMore {a : ℤ} (hn : T a < 0) (hb : Does b T U o t)
    (hc : Does (loopB a b) U V w u) : Does (loopB a b) T V (o ++ w) (1+t+1+u) := by
  intro P i hp
  have h4 := hc _ _ hp
  unfold loopB at hp
  dsimp only at hp
  have h1 := walkTest (T:=T) hp.first
  rw [if_pos hn] at h1
  have h2 := hb _ _ hp.tail.left
  have h3 := hp.tail.right.first
  rw [b.size] at h3
  simpa only [List.nil_append,List.append_nil] using (((h1.trans h2).trans (walkGoto h3)).trans h4)


def act (op : Arithmetic) (d a b : ℤ) := single (.arithmetic op d a b)
def lit (d : ℤ) (v : ℚ) := single (.constant d v)

def forward (a : ℤ) :=
  seqB (lit (a-4) 0) (seqB (act .add (a-4) a (a-4)) (seqB (lit a 1)
    (seqB (act .sub (a-1) (a-2) a) (seqB (act .add (a-2) (a-3) a) (single .right)))))

def backward (a : ℤ) :=
  seqB (act .add (a-2) (a-2) (a-1)) (seqB (act .add (a-1) (a-5) (a-3))
    (seqB (act .add (a-5) (a-4) (a-3)) (seqB (lit (a-4) 0)
      (seqB (act .add (a-3) (a-2) (a-4)) (seqB (lit (a-2) 1) (single .left))))))

structure Moving (a : ℤ) (T : Tape) (n : ℕ) (U : Tape) : Prop where
  more : ∀ z : ℤ, a ≤ z → U z = T (z+n)
  less : ∀ z : ℤ, a-4-n ≤ z → z < a-4 → U z = T (z+4+n)

def Adv (a : ℤ) (T : Tape) (n m : ℕ) (U : Tape) :=
  Moving a T n U ∧ U (a-3) = -(m:ℝ) ∧ U (a-2) = -(n:ℝ)

def Ret (a : ℤ) (T : Tape) (n : ℕ) (v : ℝ) (U : Tape) :=
  Moving a T n U ∧ U (a-4) = v ∧ U (a-3) = 0 ∧ U (a-2) = -(n:ℝ) ∧ U (a-1) = 1

variable {a : ℤ} {m n : ℕ} {v : ℝ}

theorem forward_ok (h : Adv a T n (m+1) U) :
    ∃ V, Does (forward a) U V [] 6 ∧ Adv a T (n+1) m V := by
  have gg := (constant (T:=U) (a-4) 0).seq ((arith .add (a-4) a (a-4) _ rfl).seq
    ((constant a 1).seq ((arith .sub (a-1) (a-2) a _ rfl).seq
      ((arith .add (a-2) (a-3) a _ rfl).seq right))))
  refine ⟨_,gg,⟨?_,?_⟩,?_,?_⟩
  · intro z hz
    have h1 : 1+z ≠ a-2 := by omega
    have h2 : 1+z ≠ a-1 := by omega
    have h3 : 1+z ≠ a := by omega
    have h4 : 1+z ≠ a-4 := by omega
    simp [slide,wr,Function.update_apply,h1,h2,h3,h4]
    rw [h.1.more _ (by omega)]
    congr 1
    omega
  · intro z hz hz'
    by_cases he : 1+z = a-4
    · simp [slide,wr,Function.update_apply,he,show z+4+((n:ℤ)+1) = a+n by omega, show a ≠ a-4 by omega,
        h.1.more a le_rfl]
    have h1 : 1+z ≠ a-2 := by omega
    have h2 : 1+z ≠ a-1 := by omega
    have h3 : 1+z ≠ a := by omega
    simp [slide,wr,Function.update_apply,h1,h2,h3,he]
    rw [h.1.less _ (by omega) (by omega)]
    congr 1
    omega
  · simp [slide,wr,Function.update_apply,show 1+(a-3)=a-2 by omega,h.2.1,show a ≠ a-1 by omega]
    <;> ring
  · simp [slide,wr,Function.update_apply,show 1+(a-2)=a-1 by omega,h.2.2]
    <;> ring

theorem backward_ok (h : Ret a T (n+1) v U) :
    ∃ V, Does (backward a) U V [] 7 ∧ Ret a T n v V := by
  have gg := (arith (T:=U) .add (a-2) (a-2) (a-1) _ rfl).seq
    ((arith .add (a-1) (a-5) (a-3) _ rfl).seq
      ((arith .add (a-5) (a-4) (a-3) _ rfl).seq ((constant (a-4) 0).seq
        ((arith .add (a-3) (a-2) (a-4) _ rfl).seq ((constant (a-2) 1).seq left)))))
  obtain ⟨hm,h4,h3,h2,h1⟩ := h
  refine ⟨_,gg,⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro z hz
    by_cases he : z = a
    · subst z
      have he := hm.less (a-5) (by omega) (by omega)
      rw [show a-5+4+(↑(n+1):ℤ) = a+n by omega] at he
      simp [slide,wr,Function.update_apply,show -1+a=a-1 by omega,he,h3]
    have e2 : -1+z ≠ a-2 := by omega
    have e3 : -1+z ≠ a-3 := by omega
    have e4 : -1+z ≠ a-4 := by omega
    have e5 : -1+z ≠ a-5 := by omega
    have e1 : -1+z ≠ a-1 := by omega
    simp [slide,wr,Function.update_apply,e1,e2,e3,e4,e5]
    rw [hm.more _ (by omega)]
    congr 1
    omega
  · intro z hz hz'
    have e2 : -1+z ≠ a-2 := by omega
    have e3 : -1+z ≠ a-3 := by omega
    have e4 : -1+z ≠ a-4 := by omega
    have e5 : -1+z ≠ a-5 := by omega
    have e1 : -1+z ≠ a-1 := by omega
    simp [slide,wr,Function.update_apply,e1,e2,e3,e4,e5]
    rw [hm.less _ (by omega) (by omega)]
    congr 1
    omega
  · simp [slide,wr,Function.update_apply,show -1+(a-4)=a-5 by omega,h4,h3]
  · simp [slide,wr,Function.update_apply,show -1+(a-3)=a-4 by omega]
  · simp [slide,wr,Function.update_apply,show -1+(a-2)=a-3 by omega,h2,h1]
    <;> ring
  · simp [slide,wr,Function.update_apply,show -1+(a-1)=a-2 by omega]


theorem scan_go (h : Adv a T n m U) :
    ∃ V, Does (loopB (a-3) (forward a)) U V [] (8*m+1) ∧ Adv a T (n+m) 0 V := by
  induction m generalizing U n with
  | zero =>
    exact ⟨U,loopDone (by simp [h.2.1]),h⟩
  | succ m ih =>
    obtain ⟨V,hv,hs⟩ := forward_ok h
    obtain ⟨W,hw,hr⟩ := ih hs
    rw [show n+1+m = n+(m+1) by omega] at hr
    exact ⟨W,(loopMore (by rw [h.2.1]; exact neg_lt_zero.mpr (by positivity)) hv hw).mono (by omega),hr⟩

theorem scan_back (h : Ret a T n v U) :
    ∃ V, Does (loopB (a-2) (backward a)) U V [] (9*n+1) ∧ Ret a T 0 v V := by
  induction n generalizing U with
  | zero =>
    exact ⟨U,loopDone (by simp [h.2.2.2.1]),h⟩
  | succ n ih =>
    obtain ⟨V,hv,hs⟩ := backward_ok h
    obtain ⟨W,hw,hr⟩ := ih hs
    exact ⟨W,(loopMore (by rw [h.2.2.2.1]; exact neg_lt_zero.mpr (by positivity)) hv hw).mono (by omega),hr⟩

def lookup (a : ℤ) :=
  seqB (seqB (lit (a-3) a) (seqB (act .sub (a-3) (a-3) (a-1)) (lit (a-2) 0)))
    (seqB (loopB (a-3) (forward a)) (seqB (seqB (act .add (a-4) a (a-3)) (lit (a-1) 1))
      (seqB (loopB (a-2) (backward a)) (act .add (a-1) (a-4) (a-3)))))

theorem lookup_ok {z : ℕ} (ha : a ≤ 0) (hz : T (a-1) = (z:ℝ)) :
    ∃ V, Does (lookup a) T V [] (17*(z+a.natAbs)+8) ∧ V (a-1) = T z ∧
      ∀ j, a ≤ j → V j = T j := by
  let m := z + a.natAbs
  let B := wr (wr (wr T (a-3) (a:ℝ)) (a-3) ((a:ℝ) - T (a-1))) (a-2) 0
  have hB : Does (seqB (lit (a-3) a) (seqB (act .sub (a-3) (a-3) (a-1)) (lit (a-2) 0)))
      T B [] 3 := by
    have hh := (constant (T:=T) (a-3) (a:ℚ)).seq
      ((arith .sub (a-3) (a-3) (a-1) _ rfl).seq (constant (a-2) 0))
    simpa [B,lit,act,wr] using hh
  have hm : Adv a T 0 m B := by
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro j hj
      simp [B,wr,Function.update_apply,show j≠a-3 by omega,show j≠a-2 by omega]
    · intro j hj hj'; omega
    · have he : (a.natAbs:ℝ) = -(a:ℝ) := by
        have h := congrArg (fun z : ℤ => (z:ℝ)) (show (a.natAbs:ℤ) = -a by omega)
        simpa using h
      simp [B,wr,hz,m,he]
      <;> ring
    · simp [B,wr]
  obtain ⟨U,hU,hu⟩ := scan_go hm
  rw [zero_add] at hu
  have hu0 := hu.1.more a le_rfl
  rw [show a + (m:ℤ) = z by unfold m; omega] at hu0
  let C := wr (wr U (a-4) (T z)) (a-1) 1
  have hc : Ret a T m (T z) C := by
    refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
    · intro j hj
      simp [C,wr,Function.update_apply,show j≠a-4 by omega,show j≠a-1 by omega,hu.1.more j hj]
    · intro j hj hj'
      simp [C,wr,Function.update_apply,show j≠a-4 by omega,show j≠a-1 by omega,hu.1.less j hj hj']
    · simp [C,wr]
    · simp [C,wr,hu.2.1]
    · simp [C,wr,hu.2.2]
    · simp [C,wr]
  obtain ⟨V,hV,hv⟩ := scan_back hc
  have hg := (arith (T:=U) .add (a-4) a (a-3) (T z) (by simp [scalarOp,hu0,hu.2.1])).seq
    (constant (a-1) 1)
  have hg' : Does (seqB (act .add (a-4) a (a-3)) (lit (a-1) 1)) U C [] 2 := by
    simpa [C,act,lit] using hg
  have he := hB.seq (hU.seq (hg'.seq (hV.seq (arith .add (a-1) (a-4) (a-3) (T z)
    (by simp [scalarOp,hv.2.1,hv.2.2.1])))))
  refine ⟨_,he.mono (by unfold m; omega),by simp [wr],?_⟩
  intro j hj
  simp [wr,Function.update_apply,show j≠a-1 by omega,hv.1.more j hj]


structure Context (α : Type) where
  N : α → ℕ
  big : ∀ x, 2 ≤ N x
  lo : ℤ
  neg : lo ≤ 0
  mem : α → Tape

variable {α β γ : Type} {X : Context α} {Y : Context β} {Z : Context γ}

def Ext (X : Context α) (Y : Context β) (p : β → α) :=
  Y.lo ≤ X.lo ∧ (∀ y, Y.N y = X.N (p y)) ∧ ∀ y j, X.lo ≤ j → Y.mem y j = X.mem (p y) j

theorem Ext.refl (X : Context α) : Ext X X id := ⟨le_rfl, fun _ => rfl,fun _ _ _ => rfl⟩
theorem Ext.trans {p : β → α} {q : γ → β} (h : Ext X Y p) (g : Ext Y Z q) :
    Ext X Z (p ∘ q) :=
  ⟨g.1.trans h.1, fun z => (g.2.1 z).trans (h.2.1 _),
    fun z i hi => (g.2.2 z i (h.1.trans hi)).trans (h.2.2 _ _ hi)⟩

def Context.pull (X : Context α) (p : β → α) : Context β :=
  ⟨X.N ∘ p,fun _ => X.big _, X.lo,X.neg,X.mem ∘ p⟩

theorem extPull (X : Context α) (p : β → α) : Ext X (X.pull p) p :=
  ⟨le_rfl,fun _ => rfl,fun _ _ _ => rfl⟩

def Context.push (X : Context α) (f : α → ℝ) : Context α :=
  ⟨X.N,X.big,X.lo-1,by linarith [X.neg],fun x => wr (X.mem x) (X.lo-1) (f x)⟩

theorem extPush (X : Context α) (f : α → ℝ) : Ext X (X.push f) id :=
  ⟨by simp [Context.push], fun _ => rfl, by
    intro x j hj
    simp [Context.push,wr,Function.update_apply,show j ≠ X.lo-1 by omega]⟩

def Models (X : Context α) (x : α) (T : Tape) := ∀ j, X.lo ≤ j → T j = X.mem x j

theorem Models.project {p : β → α} {y : β} (h : Models Y y T) (e : Ext X Y p) :
    Models X (p y) T := fun j hj => (h j (e.1.trans hj)).trans (e.2.2 y j hj)

variable {x : α} {f g : α → ℝ} {out : α → List ℝ}

theorem Models.push (h : Models X x T) (hr : U (X.lo-1) = f x)
    (hk : ∀ j, X.lo ≤ j → U j = T j) : Models (X.push f) x U := by
  intro j hj
  change X.lo-1 ≤ j at hj
  by_cases he : j = X.lo-1
  · simp [Context.push,wr,he,hr]
  have hh : X.lo ≤ j := by omega
  simp [Context.push,wr,Function.update_apply,he,hk j hh,h j hh]

theorem Models.write (h : Models X x T) : Models (X.push f) x (wr T (X.lo-1) (f x)) :=
  h.push (by simp [wr]) (fun j hj => by simp [wr,Function.update_apply,show j ≠ X.lo-1 by omega])

theorem Models.top (h : Models (X.push f) x T) : T (X.lo-1) = f x := by
  simpa [Context.push,wr] using h (X.lo-1) le_rfl

theorem Models.pop (h : Models (X.push f) x T) : Models X x T := h.project (extPush X f)

theorem Models.replace (h : Models (X.push f) x T) :
    Models (X.push g) x (wr T (X.lo-1) (g x)) := h.pop.write

def Realize (X : Context α) (f : α → ℝ) (out : α → List ℝ) : Prop :=
  ∃ (b : Block) (k : ℕ), ∀ (x : α) T, Models X x T →
    ∃ U, Does b T U (out x) (X.N x ^ k) ∧ Models (X.push f) x U

def Can (X : Context α) (f : α → ℝ) (out : α → List ℝ) : Prop :=
  ∀ ⦃β : Type⦄ (Y : Context β) (p : β → α), Ext X Y p → Realize Y (f ∘ p) (out ∘ p)

abbrev Val (X : Context α) (f : α → ℝ) := Can X f (fun _ => [])
abbrev Print (X : Context α) (out : α → List ℝ) := Can X (fun _ => 0) out

theorem Can.lift (h : Can X f out) {p : β → α} (e : Ext X Y p) :
    Can Y (fun y => f (p y)) (fun y => out (p y)) :=
  fun _ Z q hq => h Z (p ∘ q) (e.trans hq)

theorem Can.run (h : Can X f out) : Realize X f out := h X id (Ext.refl X)

theorem Can.eq {out' : α → List ℝ} (h : Can X f out) (hf : ∀ x, f x = g x)
    (ho : ∀ x, out x = out' x) : Can X g out' := by
  rwa [← funext hf, ← funext ho]

theorem Val.eq (h : Val X f) (hf : ∀ x, f x = g x) : Val X g := Can.eq h hf (fun _ => rfl)
theorem Print.eq {out' : α → List ℝ} (h : Print X out) (ho : ∀ x, out x = out' x) :
    Print X out' := Can.eq h (fun _ => rfl) ho

theorem sum_exp {N : ℕ} (hN : 2 ≤ N) (k l : ℕ) :
    N^k + N^l ≤ N^(k+l+1) := by
  rw [pow_succ]
  have hn : 1 ≤ N := by omega
  have h1 := Nat.pow_le_pow_right hn (show k ≤ k+l by omega)
  have h2 := Nat.pow_le_pow_right hn (show l ≤ k+l by omega)
  exact le_trans (Nat.add_le_add h1 h2) (by rw [← mul_two]; exact Nat.mul_le_mul_left _ hN)

theorem inc_exp {N : ℕ} (hN : 2 ≤ N) (k : ℕ) : N^k + 1 ≤ N^(k+1) :=
  by simpa using sum_exp hN k 0

theorem valRat (X : Context α) (r : ℚ) : Val X (fun _ => (r:ℝ)) := by
  intro β Y p hp
  refine ⟨lit (Y.lo-1) r,0,fun y T ht => ⟨_,?_,ht.write⟩⟩
  rw [pow_zero]
  exact constant _ _

theorem valZero (X : Context α) : Val X (fun _ => 0) :=
  Val.eq (valRat X 0) (by simp)
theorem valOne (X : Context α) : Val X (fun _ => 1) :=
  Val.eq (valRat X 1) (by simp)

theorem valReg (X : Context α) (j : ℤ) (hj : X.lo ≤ j) :
    Val X (fun x => X.mem x j) := by
  intro β Y p hp
  refine ⟨seqB (lit (Y.lo-1) 0) (act .add (Y.lo-1) j (Y.lo-1)),1,?_⟩
  intro y T hT
  have h0 := hT.project hp j hj
  have h1 : j ≠ Y.lo-1 := by have := hp.1; omega
  have hr := (constant (T:=T) (Y.lo-1) 0).seq (arith .add (Y.lo-1) j (Y.lo-1)
    (X.mem (p y) j) (by simp [wr,scalarOp,Function.update_apply,h1,h0]))
  exact ⟨_,hr.mono (by simpa using Y.big y),
    (hT.write (f:=fun _ => ((0:ℚ):ℝ))).replace⟩

theorem valTop (X : Context α) (f : α → ℝ) : Val (X.push f) f :=
  Val.eq (valReg (X.push f) (X.lo-1) le_rfl) (by simp [Context.push,wr])

theorem Val.lift (h : Val X f) {p : β → α} (e : Ext X Y p) :
    Val Y (fun y => f (p y)) := Can.lift h e
theorem Print.lift (h : Print X out) {p : β → α} (e : Ext X Y p) :
    Print Y (fun y => out (p y)) := Can.lift h e


theorem combine (op : Arithmetic) (hf : Val X f) (hg : Val X g) {r : α → ℝ}
    (h : ∀ x, scalarOp op (f x) (g x) = some (r x)) : Val X r := by
  intro β Y p hp
  obtain ⟨b,k,hb⟩ := hf Y p hp
  obtain ⟨c,l,hc⟩ := hg (Y.push (f ∘ p)) p (hp.trans (extPush _ _))
  refine ⟨seqB b (seqB c (act op (Y.lo-1) (Y.lo-1) (Y.lo-1-1))),k+(l+1)+1,?_⟩
  intro y T ht
  obtain ⟨U,hU,hu⟩ := hb y T ht
  obtain ⟨V,hV,hv⟩ := hc y U hu
  have hh : V (Y.lo-1-1) = g (p y) := hv.top
  have he := arith (T:=V) op (Y.lo-1) (Y.lo-1) (Y.lo-1-1) (r (p y))
    (by rw [hh,hv.pop.top]; exact h _)
  refine ⟨_,(hU.seq (hV.seq he)).mono ?_,hv.pop.replace⟩
  exact le_trans (Nat.add_le_add le_rfl (inc_exp (Y.big y) l)) (sum_exp (Y.big y) k (l+1))

theorem Val.add (hf : Val X f) (hg : Val X g) : Val X (fun x => f x + g x) :=
  combine .add hf hg (fun _ => rfl)

theorem Val.sub (hf : Val X f) (hg : Val X g) : Val X (fun x => f x - g x) :=
  combine .sub hf hg (fun _ => rfl)

theorem Val.mul (hf : Val X f) (hg : Val X g) : Val X (fun x => f x * g x) :=
  combine .mul hf hg (fun _ => rfl)

theorem Val.divNZ (hf : Val X f) (hg : Val X g) (hn : ∀ x, g x ≠ 0) :
    Val X (fun x => f x / g x) :=
  combine .div hf hg (by intro x; simp [scalarOp,hn x])

theorem Val.neg (hf : Val X f) : Val X (fun x => -f x) :=
  Val.eq ((valZero X).sub hf) (by simp)
theorem Val.sq (hf : Val X f) : Val X (fun x => f x ^ 2) :=
  Val.eq (hf.mul hf) (by simp [pow_two])

theorem Print.nil (X : Context α) : Print X (fun _ => []) := valZero X

theorem Val.emit (hf : Val X f) : Print X (fun x => [f x]) := by
  intro β Y p hp
  obtain ⟨b,k,hb⟩ := hf Y p hp
  refine ⟨seqB b (seqB (single (.emit (Y.lo-1))) (lit (Y.lo-1) 0)),k+1+1,?_⟩
  intro y T ht
  obtain ⟨U,hU,hu⟩ := hb y T ht
  have he : Does (single (.emit (Y.lo-1))) U U [f (p y)] 1 := by
    have := RAM.emit (T:=U) (Y.lo-1)
    rw [hu.top] at this
    exact this
  have hg := hU.seq (he.seq (constant (Y.lo-1) 0))
  rw [Rat.cast_zero] at hg
  exact ⟨_,hg.mono (by have hi := inc_exp (Y.big y) k; have := inc_exp (Y.big y) (k+1); omega),
    hu.replace⟩

theorem Print.append {out' : α → List ℝ} (h : Print X out) (h' : Print X out') :
    Print X (fun x => out x ++ out' x) := by
  intro β Y p hp
  obtain ⟨b,k,hb⟩ := h Y p hp
  obtain ⟨c,l,hc⟩ := h' Y p hp
  refine ⟨seqB b c,k+l+1,?_⟩
  intro y T ht
  obtain ⟨U,hU,hu⟩ := hb y T ht
  obtain ⟨V,hV,hv⟩ := hc y U hu.pop
  exact ⟨V,(hU.seq hV).mono (sum_exp (Y.big y) k l),hv⟩

theorem branch {P : α → Prop} (hg : Val X g) (test : ∀ x, g x < 0 ↔ P x)
    (ht : Can (X.pull (@Subtype.val α P)) (fun x => f x.val) (fun x => out x.val))
    (he : Can (X.pull (@Subtype.val α (fun x => ¬ P x))) (fun x => f x.val) (fun x => out x.val)) :
    Can X f out := by
  intro β Y p hp
  obtain ⟨b,k,hb⟩ := hg Y p hp
  let s := fun y => P (p y)
  let w := fun y => ¬ P (p y)
  have e1 : Ext (X.pull (@Subtype.val α P)) (Y.pull (@Subtype.val β s))
      (fun y => ⟨p y.val,y.property⟩) := ⟨hp.1,fun y => hp.2.1 _,fun y => hp.2.2 _⟩
  have e2 : Ext (X.pull (@Subtype.val α (fun x => ¬ P x))) (Y.pull (@Subtype.val β w))
      (fun y => ⟨p y.val,y.property⟩) := ⟨hp.1,fun y => hp.2.1 _,fun y => hp.2.2 _⟩
  obtain ⟨c,l,hc⟩ := (ht.lift e1).run
  obtain ⟨r,m,hr⟩ := (he.lift e2).run
  refine ⟨seqB b (forkB (Y.lo-1) c r),k+((l+m+1)+1+1)+1,?_⟩
  intro y T hT
  obtain ⟨U,hU,hu⟩ := hb y T hT
  have hbnd : Y.N y ^ k + (1+(Y.N y ^ l + Y.N y ^ m)+1) ≤ Y.N y^(k+((l+m+1)+1+1)+1) := by
    have h1 := sum_exp (Y.big y) l m
    have h2 := inc_exp (Y.big y) (l+m+1)
    have h3 := inc_exp (Y.big y) (l+m+1+1)
    have h4 := sum_exp (Y.big y) k (l+m+1+1+1)
    omega
  have htest : U (Y.lo-1) < 0 ↔ P (p y) := by rw [hu.top]; exact test _
  by_cases hy : P (p y)
  · obtain ⟨V,hV,hv⟩ := hc ⟨y,hy⟩ U hu.pop
    change Does c U V (out (p y)) (Y.N y ^ l) at hV
    exact ⟨V,(hU.seq (branchL (htest.mpr hy) hV)).mono (by omega),hv⟩
  · obtain ⟨V,hV,hv⟩ := hr ⟨y,hy⟩ U hu.pop
    change Does r U V (out (p y)) (Y.N y ^ m) at hV
    exact ⟨V,(hU.seq (branchR (mt htest.mp hy) hV)).mono (by omega),hv⟩


def Test (X : Context α) (P : α → Prop) := ∃ g, Val X g ∧ ∀ x, g x < 0 ↔ P x

variable {P Q : α → Prop}

theorem Test.lift (h : Test X P) {p : β → α} (e : Ext X Y p) : Test Y (fun y => P (p y)) := by
  obtain ⟨f,hf,hh⟩ := h
  exact ⟨_,hf.lift e,fun y => hh _⟩

theorem Test.iff (h : Test X P) (he : ∀ x, P x ↔ Q x) : Test X Q := by
  rwa [← funext (fun x => propext (he x))]

theorem Test.cases (h : Test X P)
    (ht : Can (X.pull (@Subtype.val α P)) (fun x => f x.val) (fun x => out x.val))
    (he : Can (X.pull (@Subtype.val α (fun x => ¬ P x))) (fun x => f x.val) (fun x => out x.val)) :
    Can X f out := by
  obtain ⟨_,hf,hh⟩ := h
  exact branch hf hh ht he

noncomputable def mark (p : Prop) : ℝ := by classical exact if p then -1 else 0

theorem Test.flag (h : Test X P) : Val X (fun x => mark (P x)) := by
  apply h.cases
  · exact Val.eq (valOne _).neg (fun x => by simp [mark,x.property])
  exact Val.eq (valZero _) (fun x => by simp [mark,x.property])

theorem ofMark (h : Val X (fun x => mark (P x))) : Test X P :=
  ⟨_,h,by intro x; by_cases hh : P x <;> simp [mark,hh]⟩

theorem Val.lt (hf : Val X f) (hg : Val X g) : Test X (fun x => f x < g x) :=
  ⟨_,hf.sub hg,by simp⟩

theorem Test.not (h : Test X P) : Test X (fun x => ¬ P x) := by
  apply ofMark
  exact Val.eq ((valOne X).neg.sub h.flag) (by intro x; by_cases hh : P x <;> simp [mark,hh])

theorem Test.and (h : Test X P) (hq : Test X Q) : Test X (fun x => P x ∧ Q x) := by
  apply ofMark
  exact Val.eq (h.flag.mul hq.flag).neg (by
    intro x
    by_cases hp : P x <;> by_cases hh : Q x <;> simp [mark,hp,hh])

theorem Test.or (h : Test X P) (hq : Test X Q) : Test X (fun x => P x ∨ Q x) :=
  (h.not.and hq.not).not.iff (by intro; tauto)

theorem Test.imp (h : Test X P) (hq : Test X Q) : Test X (fun x => P x → Q x) :=
  (h.not.or hq).iff (by intro; tauto)

theorem Val.le (hf : Val X f) (hg : Val X g) : Test X (fun x => f x ≤ g x) :=
  (hg.lt hf).not.iff (by simp)

theorem Val.equal (hf : Val X f) (hg : Val X g) : Test X (fun x => f x = g x) :=
  ((hf.le hg).and (hg.le hf)).iff (fun _ => le_antisymm_iff.symm)

theorem Val.div (hf : Val X f) (hg : Val X g) : Val X (fun x => f x / g x) := by
  apply (hg.equal (valZero X)).cases
  · exact Val.eq (valZero _) (fun x => by simp [x.property])
  exact (hf.lift (extPull X (@Subtype.val α (fun x => ¬ g x = 0)))).divNZ (hg.lift (extPull _ _)) (fun x => x.property)

theorem Test.ite [DecidablePred P] (hp : Test X P) (hf : Val X f) (hg : Val X g) :
    Val X (fun x => if P x then f x else g x) := by
  apply hp.cases
  · exact Val.eq (hf.lift (extPull _ _)) (fun x => by rw [if_pos x.property])
  exact Val.eq (hg.lift (extPull _ _)) (fun x => by rw [if_neg x.property])


open Polynomial in
theorem posRoot {x : ℝ} (hx : 0 < x) :
    indexedRoot [-x,0,1] 1 = some (Real.sqrt x) := by
  let r := Real.sqrt x
  have hr : 0 < r := Real.sqrt_pos.mpr hx
  have hs : r^2 = x := Real.sq_sqrt hx.le
  have hn : (Polynomial.X - C (-r)) * (Polynomial.X - C r) ≠ (0 : Polynomial ℝ) :=
    mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
  have he : C (-x) + Polynomial.X * (C 0 + Polynomial.X * (C 1 + Polynomial.X * 0)) = (Polynomial.X - C (-r)) * (Polynomial.X - C r) := by
    rw [← hs]
    simp
    <;> ring
  unfold indexedRoot
  simp only [List.foldr,he,if_neg hn,roots_mul hn,roots_X_sub_C]
  have hh : (({ -r } + {r} : Multiset ℝ).toFinset) = insert (-r) ({r} : Finset ℝ) := by
    ext z
    simp
  rw [hh,Finset.sort_insert (s:={r}) (a:=-r) (· ≤ ·) (by simp; linarith) (by simp; linarith)]
  simp [r]

theorem Val.sqrtPos (h : Val X f) (hp : ∀ x, 0 < f x) :
    Val X (fun x => Real.sqrt (f x)) := by
  intro β Y p he
  obtain ⟨b,k,hb⟩ := h.neg Y p he
  let a := Y.lo-1
  refine ⟨seqB b (seqB (lit (a-1) 0) (seqB (lit (a-2) 1)
    (single (.root a [a,a-1,a-2] 1)))),k+1+1+1,?_⟩
  intro y T ht
  obtain ⟨U,hU,hu⟩ := hb y T ht
  have ht' : U a = -f (p y) := hu.top
  let V := wr (wr U (a-1) ((0:ℚ):ℝ)) (a-2) ((1:ℚ):ℝ)
  have hh := root (T:=V) a [a,a-1,a-2] 1 (Real.sqrt (f (p y))) (by
    simp [V,wr,Function.update_apply,show a ≠ a-1 by omega,show a ≠ a-2 by omega,ht']
    exact posRoot (hp _))
  have hg := hU.seq ((constant (a-1) 0).seq ((constant (a-2) 1).seq hh))
  refine ⟨_,hg.mono ?_, ht.push (by simp [a,wr]) ?_⟩
  · have h1 := inc_exp (Y.big y) k
    have h2 := inc_exp (Y.big y) (k+1)
    have h3 := inc_exp (Y.big y) (k+1+1)
    omega
  intro j hj
  have h1 : j ≠ a := by unfold a; omega
  have h2 : j ≠ a-1 := by unfold a; omega
  have h3 : j ≠ a-2 := by unfold a; omega
  simp [V,wr,Function.update_apply,h1,h2,h3,hu.pop j hj,ht j hj]

theorem Val.sqrt (h : Val X f) : Val X (fun x => Real.sqrt (f x)) := by
  apply ((valZero X).lt h).cases
  · exact (h.lift (extPull X (@Subtype.val α (fun x => 0 < f x)))).sqrtPos (fun x => x.property)
  exact Val.eq (valZero _) (fun x => (Real.sqrt_eq_zero_of_nonpos (le_of_not_gt x.property)).symm)


theorem readAt {i : α → ℕ} (h : Val X (fun x => (i x : ℝ))) (hi : ∀ x, i x ≤ 2*X.N x) :
    Val X (fun x => X.mem x (i x)) := by
  intro β Y p hp
  obtain ⟨b,k,hb⟩ := h Y p hp
  let L := 34 + 17*Y.lo.natAbs + 8
  refine ⟨seqB b (lookup Y.lo),k+(L+1)+1,?_⟩
  intro y T ht
  obtain ⟨U,hU,hu⟩ := hb y T ht
  obtain ⟨V,hv,hr,hk⟩ := lookup_ok (z:=i (p y)) Y.neg hu.top
  refine ⟨V,(hU.seq hv).mono ?_,hu.pop.push ?_ hk⟩
  · have hbig := Y.big y
    have h1 := hi (p y)
    rw [← hp.2.1] at h1
    have h2 : L ≤ Y.N y^L := le_trans (Nat.lt_two_pow_self (n:=L)).le (Nat.pow_le_pow_left hbig _)
    apply le_trans _ (sum_exp hbig k (L+1))
    apply Nat.add_le_add_left
    rw [pow_succ]
    apply le_trans _ (Nat.mul_le_mul_right _ h2)
    unfold L
    rw [Nat.add_mul,Nat.add_mul]
    have h3 := Nat.mul_le_mul_left (17*Y.lo.natAbs) hbig
    omega
  · exact hr.trans (hu.pop.project hp _ (X.neg.trans (Int.natCast_nonneg _)))


def idx (a : ℤ) := a-1-1
def unit (a : ℤ) := idx a-1
def gate (a : ℤ) := unit a-1

def setupB (a : ℤ) :=
  seqB (lit (idx a) 0) (seqB (lit (unit a) 1)
    (seqB (act .sub (gate a) (idx a) (a-1)) (lit (a-1) 0)))
def tick (a : ℤ) :=
  seqB (lit (a-1) 0) (seqB (act .add (a-1) (gate a-1) (a-1))
    (seqB (act .add (idx a) (idx a) (unit a)) (act .add (gate a) (gate a) (unit a))))

def Frame (X : Context α) (x : α) (n i : ℕ) (v : ℝ) (T : Tape) :=
  Models X x T ∧ T (X.lo-1) = v ∧ T (idx X.lo) = i ∧ T (unit X.lo) = 1 ∧
    T (gate X.lo) = (i:ℝ)-n

theorem setupB_ok (ht : Models X x T) (hn : T (X.lo-1) = (n:ℝ)) :
    ∃ V, Does (setupB X.lo) T V [] 4 ∧ Frame X x n 0 0 V := by
  let a := X.lo
  have gg := (constant (T:=T) (idx a) 0).seq ((constant (unit a) 1).seq
    ((arith .sub (gate a) (idx a) (a-1) _ rfl).seq (constant (a-1) 0)))
  refine ⟨_,gg,?_,?_,?_,?_,?_⟩
  · intro j hj
    simp [wr,Function.update_apply,show j≠a-1 by unfold a; omega,
      show j≠gate a by unfold gate unit idx a; omega,show j≠unit a by unfold unit idx a; omega,
      show j≠idx a by unfold idx a; omega,ht j hj]
  all_goals norm_num [a,gate,unit,idx,sub_sub,wr,Function.update_apply,hn]

theorem tick_ok {r : ℝ} (h : Frame X x n i v U) (hv : V (gate X.lo-1) = r)
    (hV : ∀ j, gate X.lo ≤ j → V j = U j) :
    ∃ W, Does (tick X.lo) V W [] 4 ∧ Frame X x n (i+1) r W := by
  let a := X.lo
  have gg := (constant (T:=V) (a-1) 0).seq ((arith .add (a-1) (gate a-1) (a-1) _ rfl).seq
    ((arith .add (idx a) (idx a) (unit a) _ rfl).seq
    (arith .add (gate a) (gate a) (unit a) _ rfl)))
  obtain ⟨hm,_,hi,ho,hg⟩ := h
  have h1 := (hV _ (show gate X.lo ≤ idx X.lo by unfold gate unit; omega)).trans hi
  have h2 := (hV _ (show gate X.lo ≤ unit X.lo by unfold gate; omega)).trans ho
  have h3 := (hV _ le_rfl).trans hg
  refine ⟨_,gg,?_,?_,?_,?_,?_⟩
  · intro j hj
    simp [wr,Function.update_apply,show j≠a-1 by unfold a; omega,
      show j≠gate a by unfold gate unit idx a; omega,show j≠idx a by unfold idx a; omega,
      hV j (by unfold gate unit idx; omega),hm j hj]
  all_goals
    norm_num [gate,unit,idx,sub_sub] at h1 h2 h3 hv
    norm_num [a,gate,unit,idx,sub_sub,wr,Function.update_apply,h1,h2,h3,hv]
    <;> ring


def iterCtx (Y : Context β) (count : β → ℕ) (acc : β → ℕ → ℝ) :
    Context (Σ y, Fin (count y)) :=
  ((((Y.pull Sigma.fst).push (fun z => acc z.1 z.2.val)).push (fun z => z.2.val)).push
    (fun _ => 1)).push (fun z => (z.2.val:ℝ) - count z.1)

theorem Frame.model {count : α → ℕ} {acc : α → ℕ → ℝ} (h : Frame X x (count x) i (acc x i) T)
    (hi : i < count x) : Models (iterCtx X count acc) ⟨x,⟨i,hi⟩⟩ T := by
  obtain ⟨hm,h1,h2,h3,h4⟩ := h
  apply Models.push (T:=T) _ h4 (fun _ _ => rfl)
  apply Models.push (T:=T) _ h3 (fun _ _ => rfl)
  apply Models.push (T:=T) _ h2 (fun _ _ => rfl)
  exact Models.push (T:=T) hm h1 (fun _ _ => rfl)

theorem loopBound {N m : ℕ} (hn : 2 ≤ N) (hm : m ≤ N) (k : ℕ) :
    4+((N^k+6)*m+1) ≤ N^(k+6+1+5) := by
  have hu : ∀ j : ℕ, N^k + j ≤ N^(k+j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => exact (Nat.succ_le_succ ih).trans (inc_exp hn _)
  have hv : (N^k+6)*m ≤ N^(k+6+1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul (hu 6) hm
  have hh : ∀ j : ℕ, N^(k+6+1) + j ≤ N^(k+6+1+j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => exact (Nat.succ_le_succ ih).trans (inc_exp hn _)
  have := hh 5
  omega

theorem loopExec {cnt : ℕ} {r : ℕ → ℝ} {f : ℕ → List ℝ}
    (hbody : ∀ i < cnt, ∀ T, Frame X x cnt i (r i) T →
      ∃ U, Does b T U (f i) (X.N x ^ k) ∧ U (gate X.lo-1) = r (i+1) ∧
        ∀ j, gate X.lo ≤ j → U j = T j)
    (len i : ℕ) (he : i+len = cnt) (hT : Frame X x cnt i (r i) T) :
    ∃ V, Does (loopB (gate X.lo) (seqB b (tick X.lo))) T V
      (rows f i len) ((X.N x ^ k+6)*len+1) ∧ Frame X x cnt cnt (r cnt) V := by
  induction len generalizing i T with
  | zero =>
    simp only [Nat.add_zero] at he
    subst i
    exact ⟨T,by simpa only [Nat.mul_zero,Nat.zero_add,rows] using
      (loopDone (b:=seqB b (tick X.lo)) (a:=gate X.lo) (T:=T) (by rw [hT.2.2.2.2]; simp)),hT⟩
  | succ len ih =>
    have hi : i < cnt := by omega
    obtain ⟨U,hu,hr,hk⟩ := hbody i hi T hT
    obtain ⟨W,hw,hfr⟩ := tick_ok hT hr hk
    obtain ⟨V,hv,hf⟩ := ih (i+1) (by omega) hfr
    have hlt : T (gate X.lo) < 0 := by rw [hT.2.2.2.2]; exact sub_neg.mpr (by exact_mod_cast hi)
    have hy := loopMore hlt (hu.seq hw) hv
    rw [List.append_nil] at hy
    exact ⟨V,hy.mono (by rw [Nat.mul_succ];omega),hf⟩

theorem iterate (cnt : α → ℕ) (r : α → ℕ → ℝ) (o : α → ℕ → List ℝ)
    (hc : Val X (fun x => (cnt x:ℝ))) (hn : ∀ x, cnt x ≤ X.N x) (hz : ∀ x, r x 0 = 0)
    (hstep : ∀ ⦃β : Type⦄ (Y : Context β) (p : β → α), Ext X Y p →
      ∀ i : β → ℕ, (∀ y, i y < cnt (p y)) → Val Y (fun y => (i y:ℝ)) →
        Val Y (fun y => r (p y) (i y)) →
          Can Y (fun y => r (p y) (i y + 1)) (fun y => o (p y) (i y))) :
    Can X (fun x => r x (cnt x)) (fun x => rows (o x) 0 (cnt x)) := by
  intro β Y p hp
  let c := fun y => cnt (p y)
  let a := fun y => r (p y)
  let Z := iterCtx Y c a
  let I := (Σ y, Fin (c y))
  let m : I → β := Sigma.fst
  let j : I → ℕ := fun z => z.2.val
  let Y0 := Y.pull m
  let Y1 := Y0.push (fun z => a (m z) (j z))
  let Y2 := Y1.push (fun z => (j z:ℝ))
  let Y3 := Y2.push (fun _ => 1)
  have e0 : Ext Y Y0 m := extPull Y m
  have e1 : Ext Y0 Y1 id := extPush _ _
  have e2 : Ext Y1 Y2 id := extPush _ _
  have e3 : Ext Y2 Y3 id := extPush _ _
  have e4 : Ext Y3 Z id := extPush _ _
  have e : Ext X Z (fun z => p (m z)) := hp.trans (e0.trans (e1.trans (e2.trans (e3.trans e4))))
  have hi : Val Z (fun z => (j z:ℝ)) := (valTop Y1 (fun z => (j z:ℝ))).lift (e3.trans e4)
  have hr : Val Z (fun z => a (m z) (j z)) :=
    (valTop Y0 (fun z => a (m z) (j z))).lift (e2.trans (e3.trans e4))
  obtain ⟨b,k,hb⟩ := (hstep Z _ e j (fun z => z.2.isLt) hi hr).run
  obtain ⟨b0,l,hb0⟩ := hc Y p hp
  refine ⟨seqB b0 (seqB (setupB Y.lo) (loopB (gate Y.lo) (seqB b (tick Y.lo)))),
    l+(k+6+1+5)+1,?_⟩
  intro y T ht
  obtain ⟨U,hu,hU⟩ := hb0 y T ht
  obtain ⟨W,hw,hW⟩ := setupB_ok (n:=c y) hU.pop hU.top
  have hs : Frame Y y (c y) 0 (a y 0) W := by unfold a; rw [hz]; exact hW
  have hbody : ∀ i < c y, ∀ T, Frame Y y (c y) i (a y i) T →
      ∃ U, Does b T U (o (p y) i) (Y.N y ^ k) ∧ U (gate Y.lo-1) = a y (i+1) ∧
        ∀ j, gate Y.lo ≤ j → U j = T j := by
    intro i hi T ht
    have ht' := ht.model (count:=c) (acc:=a) hi
    obtain ⟨V,hv,hf⟩ := hb ⟨y,⟨i,hi⟩⟩ T ht'
    exact ⟨V,hv,hf.top,fun j hj => (hf.pop j hj).trans (ht' j hj).symm⟩
  obtain ⟨V,hv,hf⟩ := loopExec hbody (c y) 0 (by omega) hs
  have hh : c y ≤ Y.N y := by rw [hp.2.1]; exact hn _
  exact ⟨V,(hu.seq (hw.seq hv)).mono ((Nat.add_le_add le_rfl (loopBound (Y.big y) hh k)).trans
    (sum_exp (Y.big y) l _)),hf.1.push (T:=V) hf.2.1 (fun _ _ => rfl)⟩


theorem foldVal (cnt : α → ℕ) (r : α → ℕ → ℝ)
    (hc : Val X (fun x => (cnt x:ℝ))) (hn : ∀ x, cnt x ≤ X.N x) (hz : ∀ x, r x 0 = 0)
    (hstep : ∀ ⦃β : Type⦄ (Y : Context β) (p : β → α), Ext X Y p →
      ∀ i : β → ℕ, (∀ y, i y < cnt (p y)) → Val Y (fun y => (i y:ℝ)) →
        Val Y (fun y => r (p y) (i y)) →
          Val Y (fun y => r (p y) (i y + 1))) :
    Val X (fun x => r x (cnt x)) := by
  have hh : ∀ i n, rows (fun _ => []) i n = [] := by
    intro i n
    induction n generalizing i with
    | zero => rfl
    | succ n ih => simp [rows,ih]
  exact Can.eq (iterate cnt r (fun _ _ => []) hc hn hz
    (fun _ Y p e i hi hj hr => hstep Y p e i hi hj hr)) (fun _ => rfl) (fun _ => hh _ _)

theorem printRows (cnt : α → ℕ) (o : α → ℕ → List ℝ)
    (hc : Val X (fun x => (cnt x:ℝ))) (hn : ∀ x, cnt x ≤ X.N x)
    (hstep : ∀ ⦃β : Type⦄ (Y : Context β) (p : β → α), Ext X Y p →
      ∀ i : β → ℕ, (∀ y, i y < cnt (p y)) → Val Y (fun y => (i y:ℝ)) →
          Print Y (fun y => o (p y) (i y))) :
    Print X (fun x => rows (o x) 0 (cnt x)) :=
  iterate cnt (fun _ _ => 0) o hc hn (fun _ => rfl) (fun _ Y p e i hi hj _ => hstep Y p e i hi hj)

noncomputable def lastHit (P : ℕ → Prop) : ℕ → ℕ
  | 0 => 0
  | n+1 => by classical exact if P n then n+1 else lastHit P n

theorem lastHit_iff {P : ℕ → Prop} (n : ℕ) : 0 < lastHit P n ↔ ∃ i < n, P i := by
  classical
  induction n with
  | zero => simp [lastHit]
  | succ n ih =>
    rw [lastHit]
    by_cases h : P n
    · simp [h]; exact ⟨n,by omega,h⟩
    rw [if_neg h,ih]
    exact ⟨fun ⟨i,hi,hp⟩ => ⟨i,by omega,hp⟩,
      fun ⟨i,hi,hp⟩ => ⟨i,lt_of_le_of_ne (by omega) (by rintro rfl; contradiction),hp⟩⟩

theorem lastHit_spec {P : ℕ → Prop} {n : ℕ} (h : 0 < lastHit P n) :
    lastHit P n - 1 < n ∧ P (lastHit P n - 1) := by
  classical
  induction n with
  | zero => simp [lastHit] at h
  | succ n ih =>
    rw [lastHit] at h ⊢
    split at h <;> rename_i hh
    · simp [hh]
    simp [hh, (ih h).2]
    have hh' := (ih h).1
    omega

theorem valLast (cnt : α → ℕ) (P : α → ℕ → Prop)
    (hc : Val X (fun x => (cnt x:ℝ))) (hn : ∀ x, cnt x ≤ X.N x)
    (hstep : ∀ ⦃β : Type⦄ (Y : Context β) (p : β → α), Ext X Y p →
      ∀ i : β → ℕ, (∀ y, i y < cnt (p y)) → Val Y (fun y => (i y:ℝ)) →
          Test Y (fun y => P (p y) (i y))) :
    Val X (fun x => (lastHit (P x) (cnt x):ℝ)) := by
  classical
  refine foldVal cnt (fun x i => (lastHit (P x) i:ℝ)) hc hn (by simp [lastHit]) ?_
  intro β Y p e i hi hV hr
  exact Val.eq ((hstep Y p e i hi hV).ite (hV.add (valOne Y)) hr) (by
    intro y
    by_cases hh : P (p y) (i y) <;> simp [hh,lastHit])


def Pt (X : Context α) (z : α → Plane) :=
  Val X (fun x => z x 0) ∧ Val X (fun x => z x 1)

variable {A B C D : α → Plane}

theorem Pt.lift (h : Pt X A) {p : β → α} (e : Ext X Y p) : Pt Y (fun y => A (p y)) :=
  ⟨h.1.lift e,h.2.lift e⟩

theorem Pt.eq (h : Pt X A) (he : ∀ x, A x = B x) : Pt X B := by rwa [← funext he]

theorem Pt.ds (h : Pt X A) (g : Pt X B) : Val X (fun x => Aux.ds (A x) (B x)) :=
  Val.eq ((h.1.sub g.1).sq.add (h.2.sub g.2).sq) (fun x => (ds_eq _ _).symm)

theorem Pt.side (h : Pt X A) (g : Pt X B) (l : Pt X C) :
    Val X (fun x => Aux.side (A x) (B x) (C x)) :=
  ((g.1.sub h.1).mul (l.2.sub h.2)).sub ((g.2.sub h.2).mul (l.1.sub h.1))

theorem Pt.equal (h : Pt X A) (g : Pt X B) : Test X (fun x => A x = B x) := by
  apply ((h.1.equal g.1).and (h.2.equal g.2)).iff
  intro x
  constructor
  · intro he
    ext i; fin_cases i
    · exact he.1
    exact he.2
  intro hh; simp [hh]

theorem Pt.mix (h : Pt X A) (g : Pt X B) (ht : Val X f) : Pt X (fun x => Aux.mix (A x) (B x) (f x)) := by
  exact ⟨Val.eq ((((valOne X).sub ht).mul h.1).add (ht.mul g.1)) (by simp [Aux.mix]),
    Val.eq ((((valOne X).sub ht).mul h.2).add (ht.mul g.2)) (by simp [Aux.mix])⟩

theorem valNum (X : Context α) (i : ℕ) : Val X (fun _ => (i:ℝ)) :=
  Val.eq (valRat X i) (by simp)

theorem twoVal (X : Context α) : Val X (fun _ => 2) :=
  Val.eq (valNum X 2) (by norm_num)
theorem fourVal (X : Context α) : Val X (fun _ => 4) :=
  Val.eq (valNum X 4) (by norm_num)

theorem Pt.half (h : Pt X A) (g : Pt X B) : Pt X (fun x => Aux.half (A x) (B x)) :=
  h.mix g ((valOne X).div (twoVal X))

theorem Val.low {l : α → ℝ} (hf : Val X f) (hg : Val X g) (hl : Val X l) :
    Val X (fun x => lowRoot (f x) (g x) (l x)) :=
  (hg.sub (hg.sq.sub (((fourVal X).mul hf).mul hl)).sqrt).div ((twoVal X).mul hf)

theorem Pt.entry (h : Pt X A) (k : Pt X B) (g : Pt X C) (hd : Val X f) :
    Val X (fun x => Aux.entry (A x) (B x) (C x) (f x)) :=
  (h.ds k).low (((h.ds g).add (h.ds k)).sub (k.ds g)) ((h.ds g).sub hd)

theorem Pt.emit (h : Pt X A) : Print X (fun x => [A x 0,A x 1]) := h.1.emit.append h.2.emit

def Access (X : Context α) (v : α → List Plane) : Prop :=
  Val X (fun x => ((v x).length:ℝ)) ∧ (∀ x, (v x).length ≤ X.N x) ∧
  ∀ ⦃β : Type⦄ (Y : Context β) (p : β → α), Ext X Y p → ∀ i : β → ℕ,
    (hi : ∀ y, i y < (v (p y)).length) → Val Y (fun y => (i y:ℝ)) →
      Pt Y (fun y => (v (p y))[i y]'(hi y))

variable {V W : α → List Plane}

theorem Access.lift (h : Access X V) {p : β → α} (e : Ext X Y p) :
    Access Y (fun y => V (p y)) :=
  ⟨h.1.lift e,fun y => by rw [e.2.1]; exact h.2.1 _,fun _ Z q hq => h.2.2 Z _ (e.trans hq)⟩


def Check (X : Context α) (F : α → Plane → Prop) :=
  ∀ ⦃β : Type⦄ (Y : Context β) (p : β → α), Ext X Y p →
    ∀ z : β → Plane, Pt Y z → Test Y (fun y => F (p y) (z y))

def Search (X : Context α) (S : α → Set Plane) (F : α → Plane → Prop) :=
  Test X (fun x => ∃ z ∈ S x, F x z) ∧
    ∃ Z : α → Plane, Pt X Z ∧ ∀ x, (∃ z ∈ S x, F x z) → Z x ∈ S x ∧ F x (Z x)

def Pool (X : Context α) (S : α → Set Plane) :=
  ∀ ⦃β : Type⦄ (Y : Context β) (p : β → α), Ext X Y p →
    ∀ F : β → Plane → Prop, Check Y F → Search Y (fun y => S (p y)) F

variable {S Dm : α → Set Plane} {F G : α → Plane → Prop}

theorem Pool.lift (h : Pool X S) {p : β → α} (e : Ext X Y p) :
    Pool Y (fun y => S (p y)) := fun _ Z q eq => h Z _ (e.trans eq)

theorem Check.lift (h : Check X F) {p : β → α} (e : Ext X Y p) :
    Check Y (fun y => F (p y)) := fun _ Z q eq => h Z _ (e.trans eq)

theorem Pool.search (h : Pool X S) (hF : Check X F) : Search X S F :=
  h X id (Ext.refl X) F hF

theorem Pool.ex (h : Pool X S) (F : α → Plane → Prop) (hF : Check X F) :
    Test X (fun x => ∃ z ∈ S x, F x z) := (h.search hF).1

theorem Pool.all (h : Pool X S) (F : α → Plane → Prop) (hF : Check X F) :
    Test X (fun x => ∀ z ∈ S x, F x z) := by
  have hh := h.ex (fun x z => ¬ F x z) (fun _ Y p e z hz => (hF Y p e z hz).not)
  exact hh.not.iff (by simp)

theorem Pool.pick (h : Pool X S) (F : α → Plane → Prop) (hF : Check X F)
    (he : ∀ x, ∃ z ∈ S x, F x z) : ∃ Z, Pt X Z ∧ ∀ x, Z x ∈ S x ∧ F x (Z x) := by
  obtain ⟨Z,hZ,h⟩ := (h.search hF).2
  exact ⟨Z,hZ,fun x => h x (he x)⟩

theorem Pool.sub (h : Pool X S) (hF : Check X F) :
    Pool X (fun x => {z ∈ S x | F x z}) := by
  intro β Y p e G hG
  have hh := (h.lift e).search (F:=fun y z => F (p y) z ∧ G y z)
    (fun _ Z q eq z hz => (hF Z _ (e.trans eq) z hz).and (hG Z q eq z hz))
  have he : ∀ y, (∃ z ∈ S (p y), F (p y) z ∧ G y z) ↔
      ∃ z ∈ {z ∈ S (p y) | F (p y) z}, G y z := by simp [and_assoc]
  obtain ⟨ht,z,hz,hv⟩ := hh
  refine ⟨ht.iff he,z,hz,?_⟩
  intro y hy
  obtain ⟨ha,hb,hc⟩ := hv y ((he y).mpr hy)
  exact ⟨⟨ha,hb⟩,hc⟩

theorem Pt.ite [DecidablePred P] (ht : Test X P) (ha : Pt X A) (hb : Pt X B) :
    Pt X (fun x => if P x then A x else B x) := by
  constructor
  · exact Val.eq (ht.ite ha.1 hb.1) (fun x => by by_cases hh : P x <;> simp [hh])
  exact Val.eq (ht.ite ha.2 hb.2) (fun x => by by_cases hh : P x <;> simp [hh])

theorem Pool.union (h : Pool X S) (g : Pool X Dm) :
    Pool X (fun x => S x ∪ Dm x) := by
  classical
  intro β Y p e F hF
  obtain ⟨hp,z,hz,hh⟩ := h Y p e F hF
  obtain ⟨hq,w,hw,hk⟩ := g Y p e F hF
  have he : ∀ y, ((∃ z ∈ S (p y), F y z) ∨ (∃ z ∈ Dm (p y), F y z)) ↔
      (∃ z ∈ S (p y) ∪ Dm (p y), F y z) := by
    intro y; simp only [Set.mem_union]; grind
  refine ⟨(hp.or hq).iff he,_,Pt.ite hp hz hw,?_⟩
  intro y hy
  by_cases hs : ∃ z ∈ S (p y), F y z
  · rw [if_pos hs]; exact ⟨Or.inl (hh y hs).1,(hh y hs).2⟩
  rw [if_neg hs]
  have hd := hk y (((he y).mpr hy).resolve_left hs)
  exact ⟨Or.inr hd.1,hd.2⟩

theorem Pt.pool (h : Pt X A) : Pool X (fun x => {A x}) := by
  intro β Y p e F hF
  have hh := h.lift e
  refine ⟨(hF Y id (Ext.refl Y) _ hh).iff (by simp),_,hh,?_⟩
  simp

theorem Pool.ins (h : Pool X S) (ha : Pt X A) :
    Pool X (fun x => insert (A x) (S x)) := by
  simpa only [Set.singleton_union] using ha.pool.union h

theorem Pool.pairs (h : Pool X S) :
    Pool X (fun x => (fun z : Plane × Plane => half z.1 z.2) '' (S x ×ˢ S x)) := by
  intro β Y p e F hF
  let A := fun y z => ∃ w ∈ S (p y), F y (half z w)
  have hA : Check Y A := by
    intro γ Z q eq z hz
    exact (h.lift (e.trans eq)).ex (fun u w => F (q u) (half (z u) w))
      (fun _ W l el w hw => hF W _ (eq.trans el) _ ((hz.lift el).half hw))
  obtain ⟨ht,z,hz,hz'⟩ := (h.lift e).search hA
  obtain ⟨_,w,hw,hw'⟩ := (h.lift e).search (F:=fun y w => F y (half (z y) w))
    (fun _ W l el w hw => hF W l el _ ((hz.lift el).half hw))
  have he : ∀ y, (∃ z ∈ S (p y), A y z) ↔
      ∃ z ∈ (fun z : Plane × Plane => half z.1 z.2) '' (S (p y) ×ˢ S (p y)), F y z := by
    intro y
    constructor
    · rintro ⟨a,ha,b,hb,hf⟩; exact ⟨_,⟨(a,b),⟨ha,hb⟩,rfl⟩,hf⟩
    rintro ⟨_,⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩,hf⟩; exact ⟨a,ha,b,hb,hf⟩
  refine ⟨ht.iff he,_,hz.half hw,?_⟩
  intro y hy
  have hz1 := hz' y ((he y).mpr hy)
  have hw1 := hw' y hz1.2
  exact ⟨⟨(z y,w y),⟨hz1.1,hw1.1⟩,rfl⟩,hw1.2⟩


theorem Access.pool (h : Access X V) : Pool X (fun x => pts (V x)) := by
  classical
  intro β Y p e F hF
  let W := fun y => V (p y)
  let prop := fun y (i : ℕ) => ∃ hi : i < (W y).length, F y ((W y)[i]'hi)
  let count := fun y => (W y).length
  let k := fun y => lastHit (prop y) (count y)
  have hv := h.lift e
  have hk : Val Y (fun y => (k y:ℝ)) := by
    refine valLast count prop hv.1 hv.2.1 ?_
    intro γ Z q eq i hi hi'
    have ht := hF Z q eq _ (hv.2.2 Z q eq i hi hi')
    apply ht.iff
    intro z
    exact ⟨fun hh => ⟨hi z,hh⟩,fun ⟨_,hh⟩ => hh⟩
  have he : ∀ y, (0 < k y) ↔ (∃ z ∈ pts (W y), F y z) := by
    intro y
    unfold k
    rw [lastHit_iff]
    constructor
    · rintro ⟨i,hi,hi',hh⟩
      exact ⟨_,List.getElem_mem _,hh⟩
    rintro ⟨z,hz,hz'⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hz
    exact ⟨i,hi,hi,hz'⟩
  have ht := (valZero Y).lt hk
  have hx : ∀ y : {y // (0:ℝ) < k y}, k y.val - 1 < count y.val :=
    fun y => (lastHit_spec (P:=prop y.val) (n:=count y.val) (by exact_mod_cast y.property)).1
  let z : β → Plane := fun y => if hy : 0 < k y then
    (W y)[k y - 1]'(lastHit_spec (P:=prop y) (n:=count y) hy).1 else 0
  have hg : Pt Y z := by
    let sub := @Subtype.val β (fun y => (0:ℝ) < k y)
    have hj : Val (Y.pull sub) (fun y => ((k y.val-1:ℕ):ℝ)) := by
      apply Val.eq ((hk.lift (extPull Y sub)).sub (valOne _))
      intro y
      have hh : 1 ≤ k y.val := Nat.succ_le_of_lt (by exact_mod_cast y.property : 0 < k y.val)
      simp [sub,Nat.cast_sub hh]
    have hpt := hv.2.2 _ sub (extPull _ _) (fun y => k y.val-1) hx hj
    constructor
    · apply ht.cases
      · exact Val.eq hpt.1 (fun y => by
          have hh : 0 < k y.val := by exact_mod_cast y.property
          simp [z,hh,sub,W])
      exact Val.eq (valZero _) (fun y => by
        have hh : ¬ 0 < k y.val := by exact_mod_cast y.property
        simp [z,hh])
    · apply ht.cases
      · exact Val.eq hpt.2 (fun y => by
          have hh : 0 < k y.val := by exact_mod_cast y.property
          simp [z,hh,sub,W])
      exact Val.eq (valZero _) (fun y => by
        have hh : ¬ 0 < k y.val := by exact_mod_cast y.property
        simp [z,hh])
  refine ⟨ht.iff (fun y => by rw [Nat.cast_pos]; exact he y),z,hg,?_⟩
  intro y hy
  have hn := (he y).mpr hy
  obtain ⟨_,hh⟩ := (lastHit_spec (P:=prop y) (n:=count y) hn).2
  unfold z
  rw [dif_pos hn]
  exact ⟨List.getElem_mem _,hh⟩


theorem pairPick (h : Pool X S) (g : Pool X Dm) (F : α → Plane → Plane → Prop)
    (ht : ∀ ⦃β : Type⦄ (Y : Context β) (p : β → α), Ext X Y p → ∀ a b : β → Plane,
      Pt Y a → Pt Y b → Test Y (fun y => F (p y) (a y) (b y)))
    (he : ∀ x, ∃ a ∈ S x, ∃ b ∈ Dm x, F x a b) :
    ∃ a b, Pt X a ∧ Pt X b ∧ ∀ x, a x ∈ S x ∧ b x ∈ Dm x ∧ F x (a x) (b x) := by
  obtain ⟨a,ha,ha'⟩ := h.pick (fun x z => ∃ w ∈ Dm x, F x z w)
    (fun _ Y p e z hz => (g.lift e).ex _ (fun _ Z q eq w hw =>
      ht Z _ (e.trans eq) _ _ (hz.lift eq) hw)) he
  obtain ⟨b,hb,hb'⟩ := g.pick (fun x z => F x (a x) z)
    (fun _ Y p e z hz => ht Y p e _ z (ha.lift e) hz) (fun x => (ha' x).2)
  exact ⟨a,b,ha,hb,fun x => ⟨(ha' x).1,hb' x⟩⟩

theorem isPair (h : Pool X S) (g : Pool X Dm) (ha : Pt X A) (hb : Pt X B)
    (F : α → Plane → Plane → Prop)
    (ht : ∀ ⦃β : Type⦄ (Y : Context β) (p : β → α), Ext X Y p → ∀ a b : β → Plane,
      Pt Y a → Pt Y b → Test Y (fun y => F (p y) (a y) (b y))) :
    Test X (fun x => ∀ a ∈ S x, ∀ b ∈ Dm x, F x a b) := by
  refine h.all _ ?_
  intro β Y p e z hz
  exact (g.lift e).all _ (fun _ W q eq w hw => ht W _ (e.trans eq) _ w (hz.lift eq) hw)

theorem Access.diam (h : Access X V) (hv : ∀ x, IsInputPolygon (V x)) :
    ∃ A B, Pt X A ∧ Pt X B ∧ ∀ x, DiamPair (pts (V x)) (A x) (B x) ∧
      ∀ z ∈ pts (V x), ds (A x) z = ds (A x) (B x) → 0 ≤ side (A x) (B x) z := by
  let F := fun x a b => a ≠ b ∧ (∀ z ∈ pts (V x), ∀ w ∈ pts (V x), ds z w ≤ ds a b) ∧
    (∀ z ∈ pts (V x), ds a z = ds a b → 0 ≤ side a b z)
  have hc : ∀ ⦃β : Type⦄ (Y : Context β) (p : β → α), Ext X Y p → ∀ a b : β → Plane,
      Pt Y a → Pt Y b → Test Y (fun y => F (p y) (a y) (b y)) := by
    intro β Y p e a b ha hb
    have hy := h.pool.lift e
    have hd := ha.ds hb
    refine (ha.equal hb).not.and ((isPair hy hy ha hb
      (fun y z w => ds z w ≤ ds (a y) (b y)) ?_).and ?_)
    · exact fun _ _ _ eq z w hz hw => (hz.ds hw).le (hd.lift eq)
    exact hy.all _ (fun _ Z q eq z hz => (((ha.lift eq).ds hz).equal (hd.lift eq)).imp
      ((valZero Z).le ((ha.lift eq).side (hb.lift eq) hz)))
  obtain ⟨a,b,ha,hb,hh⟩ := pairPick h.pool h.pool F hc (by
    intro x
    obtain ⟨a,b,hd,ho⟩ := choose_diam (s:=pts (V x)) (V x).finite_toSet (hv x).2.1
    exact ⟨a,hd.ha,b,hd.hb,hd.ne,hd.bound,ho⟩)
  exact ⟨a,b,ha,hb,fun x => ⟨⟨(hh x).1,(hh x).2.1,(hh x).2.2.1,(hh x).2.2.2.1⟩,
    (hh x).2.2.2.2⟩⟩

theorem Access.gap (h : Access X V) (ha : Pt X A) (hb : Pt X B)
    (hd : ∀ x, DiamPair (pts (V x)) (A x) (B x)) :
    ∃ d, Val X d ∧ ∀ x, Gap (pts (V x)) (A x) (B x) (d x) := by
  have hs : Pool X (fun x => samples (pts (V x))) := h.pool.union h.pool.pairs
  let F := fun x z w => ds z w < ds (A x) (B x) ∧
    Gap (pts (V x)) (A x) (B x) ((ds z w + ds (A x) (B x))/2)
  have he : ∀ x, ∃ z ∈ samples (pts (V x)), ∃ w ∈ pts (V x), F x z w :=
    fun x => choose_gap (hd x) (V x).finite_toSet
  have hc : ∀ ⦃β : Type⦄ (Y : Context β) (p : β → α), Ext X Y p → ∀ a b : β → Plane,
      Pt Y a → Pt Y b → Test Y (fun y => F (p y) (a y) (b y)) := by
    intro β Y p e a b hx hy
    have hD := (ha.ds hb).lift e
    have hg := ((hx.ds hy).add hD).div (twoVal _)
    refine ((hx.ds hy).lt hD).and ((hg.lt hD).and ?_)
    exact isPair (hs.lift e) (h.pool.lift e) hx hy _
      (fun _ Z q eq z w hz hw => ((hz.ds hw).lt (hD.lift eq)).imp ((hz.ds hw).lt (hg.lift eq)))
  obtain ⟨z,w,hz,hw,hh⟩ := pairPick hs h.pool F hc he
  exact ⟨_,((hz.ds hw).add (ha.ds hb)).div (twoVal _),fun x => (hh x).2.2.2⟩

theorem Access.rail (h : Access X V) (ha : Pt X A) (hb : Pt X B)
    (hd : ∀ x, DiamPair (pts (V x)) (A x) (B x)) :
    ∃ m, Pt X m ∧ ∀ x, m x ∈ pts (V x) ∧ m x ≠ A x ∧
      (∀ z ∈ pts (V x), side (A x) (m x) z ≤ 0) ∧ (0 < side (A x) (B x) (m x) ∨ m x = B x) := by
  refine h.pool.pick (fun x m => m ≠ A x ∧ (∀ z ∈ pts (V x), side (A x) m z ≤ 0) ∧
    (0 < side (A x) (B x) m ∨ m = B x)) ?_ (fun x => (hd x).support (V x).finite_toSet)
  intro β Y p e z hz
  refine (hz.equal (ha.lift e)).not.and (Test.and ?_ (((valZero Y).lt
    ((ha.lift e).side (hb.lift e) hz)).or (hz.equal (hb.lift e))))
  exact (h.pool.lift e).all _ (fun _ Z q eq w hw =>
    ((ha.lift (e.trans eq)).side (hz.lift eq) hw).le (valZero _))


def coords (w : List Plane) := w.flatMap (fun p => [p 0,p 1])

structure Writable (X : Context α) (V : α → List Plane) : Prop where
  len : Val X (fun x => ((V x).length : ℝ))
  data : Print X (fun x => coords (V x))

theorem Writable.emit (h : Writable X V) : Print X (fun x => vertices (V x)) :=
  h.len.emit.append h.data

theorem Writable.nil (X : Context α) : Writable X (fun _ => []) :=
  ⟨Val.eq (valZero X) (by simp), Print.nil X⟩

theorem Writable.cons (h : Writable X V) (ha : Pt X A) :
    Writable X (fun x => A x :: V x) :=
  ⟨Val.eq (h.len.add (valOne X)) (by simp),ha.emit.append h.data⟩

theorem Writable.append (h : Writable X V) (hw : Writable X W) :
    Writable X (fun x => V x ++ W x) :=
  ⟨Val.eq (h.len.add hw.len) (by simp),Print.eq (h.data.append hw.data) (by simp [coords])⟩

theorem Writable.lift (h : Writable X V) {p : β → α} (e : Ext X Y p) :
    Writable Y (fun y => V (p y)) :=
  ⟨h.len.lift e,h.data.lift e⟩

theorem rows_eq (w : List Plane) (F : Plane → List ℝ) (i n : ℕ) (hi : i+n ≤ w.length) :
    rows (fun j => F (w[j]?.getD 0)) i n = ((w.drop i).take n).flatMap F := by
  induction n generalizing i with
  | zero => simp [rows]
  | succ n ih =>
    rw [rows,ih (i+1) (by omega),List.getElem?_eq_getElem (show i < w.length by omega)]
    rw [List.drop_eq_getElem_cons (show i < w.length by omega)]
    simp only [List.take_succ_cons,Option.getD_some,List.flatMap_cons]

theorem Access.filter (h : Access X V) (P : α → Plane → Bool)
    (hp : Check X (fun x z => P x z = true)) :
    Writable X (fun x => (V x).filter (P x)) := by
  let r := fun x i => ((((V x).take i).filter (P x)).length:ℝ)
  have hl : Val X (fun x => r x (V x).length) := by
    refine foldVal _ r h.1 h.2.1 (by simp [r]) ?_
    intro β Y p e i hi hv hr
    have ht := hp _ _ e _ (h.2.2 Y p e i hi hv)
    apply Val.eq (ht.ite (hr.add (valOne _)) hr)
    intro y
    unfold r
    rw [List.take_add_one,List.getElem?_eq_getElem (hi y),List.filter_append]
    by_cases hq : P (p y) ((V (p y))[i y]'(hi y)) = true
    · simp [hq]
    · simp [Bool.eq_false_iff.mpr hq]
  refine ⟨Val.eq hl (by simp [r]),?_⟩
  let o := fun x (i : ℕ) => let z := (V x)[i]?.getD 0
                      if P x z then [z 0,z 1] else []
  have hw : Print X (fun x => rows (o x) 0 (V x).length) := by
    refine printRows _ o h.1 h.2.1 ?_
    intro β Y p e i hi hv
    have hz := h.2.2 Y p e i hi hv
    have ht := hp _ _ e _ hz
    apply ht.cases
    · exact Print.eq (hz.emit.lift (extPull _ _)) (fun y => by simp [o,List.getElem?_eq_getElem (hi y.val),y.property])
    exact Print.eq (Print.nil _) (fun y => by simp [o,List.getElem?_eq_getElem (hi y.val),y.property])
  apply Print.eq hw
  intro x
  let f := fun z : Plane => if P x z then [z 0,z 1] else []
  change rows (fun j => f ((V x)[j]?.getD 0)) 0 (V x).length = _
  rw [rows_eq _ _ _ _ (by omega),List.drop_zero,List.take_length]
  generalize V x = l
  induction l with
  | nil => rfl
  | cons z l ih =>
    unfold coords at ih ⊢
    cases hz : P x z <;> simp only [List.filter_cons,hz,List.flatMap_cons, Bool.false_eq_true, if_false,if_true,ih] <;> simp [f,hz]


theorem valA {d e : α → ℝ} {k i : α → ℕ} (ha : Pt X A) (hp : Pt X C) (hb : Pt X B)
    (hd : Val X d) (he : Val X e)
    (hk : Val X (fun x => (k x : ℝ))) (hi : Val X (fun x => (i x : ℝ))) :
    Val X (fun x => fromA (A x) (C x) (B x) (d x) (e x) (k x) (i x)) := by
  have ht : Test X (fun x => i x < k x) := (hi.lt hk).iff (by simp)
  exact ht.ite (((hi.add (valOne _)).div (hk.add (valOne _))).mul (ha.entry hp hb hd)) he

theorem valB {d e f : α → ℝ} {k i : α → ℕ} (ha : Pt X A) (hp : Pt X C)
    (hb : Pt X B) (hq : Pt X D) (hd : Val X d) (he : Val X e) (hf : Val X f)
    (hk : Val X (fun x => (k x : ℝ))) (hi : Val X (fun x => (i x : ℝ))) :
    Val X (fun x => fromB (A x) (C x) (B x) (D x) (d x) (e x) (f x) (k x) (i x)) := by
  have ht : Test X (fun x => i x = 0) := (hi.equal (valZero _)).iff (by simp)
  apply ht.cases
  · refine Val.eq (hf.lift (extPull X (@Subtype.val α (fun x => i x = 0)))) ?_
    intro x
    rw [x.property,fromB]
  let p := @Subtype.val α (fun x => ¬ i x = 0)
  have hx := extPull X p
  have hj : Val (X.pull p) (fun x => ((i x.val-1 : ℕ):ℝ)) := by
    apply Val.eq ((hi.lift hx).sub (valOne _))
    intro x
    have h1 := Nat.one_le_iff_ne_zero.mpr x.property
    simp [p,Nat.cast_sub h1]
  have hw := valA (ha.lift hx) (hp.lift hx) (hb.lift hx) (hd.lift hx) (he.lift hx) (hk.lift hx) hj
  refine Val.eq ((hb.lift hx).entry (hq.lift hx) ((ha.lift hx).mix (hp.lift hx) hw) (hd.lift hx)) ?_
  intro x
  have hh := x.property
  dsimp [p]
  cases hn : i x.val with
  | zero => contradiction
  | succ n => simp [fromB]

theorem printBands {V W : α → List Plane} {k : α → ℕ} {U Z : α → ℕ → Plane}
    (hl : Writable X V) (hr : Writable X W)
    (hk : Val X (fun x => (k x:ℝ))) (hn : ∀ x, k x ≤ X.N x)
    (hpt : ∀ ⦃β : Type⦄ (Y : Context β) (p : β → α), Ext X Y p →
      ∀ i : β → ℕ, Val Y (fun y => (i y:ℝ)) →
      Pt Y (fun y => U (p y) (i y)) ∧ Pt Y (fun y => Z (p y) (i y))) :
    Print X (fun x => bands (V x) (W x) (U x) (Z x) (k x)) := by
  obtain ⟨ha,hb⟩ := hpt X id (Ext.refl X) (fun _ => 0) (valNum X 0)
  obtain ⟨hc,hd⟩ := hpt X id (Ext.refl X) k hk
  let o := fun x i => vertices [U x (i+1),Z x (i+1),U x i,Z x i]
  have hh : Print X (fun x => rows (o x) 0 (k x)) := by
    refine printRows k o hk hn ?_
    intro β Y p e i _ hi
    obtain ⟨h1,h2⟩ := hpt Y p e i hi
    obtain ⟨h3,h4⟩ := hpt Y p e (fun y => i y + 1)
      (Val.eq (hi.add (valOne _)) (by simp))
    exact (((((Writable.nil _).cons h2).cons h1).cons h4).cons h3).emit
  exact ((hl.cons hb).cons ha).emit.append (hh.append ((hr.cons hd).cons hc).emit)

theorem printStrips {d e f : α → ℝ} {k : α → ℕ} (hl : Writable X V) (hr : Writable X W)
    (ha : Pt X A) (hb : Pt X B) (hp : Pt X C) (hq : Pt X D)
    (hd : Val X d) (he : Val X e) (hf : Val X f)
    (hk : Val X (fun x => (k x:ℝ))) (hn : ∀ x, k x ≤ X.N x) :
    Print X (fun x => strips (V x) (W x) (A x) (B x) (C x) (D x) (d x) (e x) (f x) (k x)) := by
  unfold strips
  refine printBands hl hr hk hn ?_
  intro β Y p ex i hi
  exact ⟨(ha.lift ex).mix (hp.lift ex) (valA (ha.lift ex) (hp.lift ex) (hb.lift ex)
    (hd.lift ex) (he.lift ex) (hk.lift ex) hi),
    (hb.lift ex).mix (hq.lift ex) (valB (ha.lift ex) (hp.lift ex) (hb.lift ex) (hq.lift ex)
    (hd.lift ex) (he.lift ex) (hf.lift ex) (hk.lift ex) hi)⟩


structure Stream (X : Context α) (V : α → List Plane) : Prop where
  write : Writable X V
  pool : Pool X (fun x => pts (V x))

theorem Stream.lift (h : Stream X V) {p : β → α} (e : Ext X Y p) :
    Stream Y (fun y => V (p y)) := ⟨h.write.lift e,h.pool.lift e⟩

theorem Stream.cons (h : Stream X V) (ha : Pt X A) : Stream X (fun x => A x :: V x) :=
  ⟨h.write.cons ha,by simp only [pts_cons]; exact h.pool.ins ha⟩

theorem streamOne (ha : Pt X A) : Stream X (fun x => [A x]) :=
  ⟨(Writable.nil X).cons ha,by simp only [pts_cons,pts_nil,insert_empty_eq]; exact ha.pool⟩

theorem Access.below (h : Access X V) (ha : Pt X A) (hb : Pt X B) :
    Stream X (fun x => Aux.below (V x) (A x) (B x)) := by
  have ht : Check X (fun x z => side (A x) (B x) z < 0) :=
    fun _ Y p e z hz => ((ha.lift e).side (hb.lift e) hz).lt (valZero Y)
  refine ⟨h.filter (fun x z => decide (side (A x) (B x) z < 0)) ?_,?_⟩
  · exact fun _ Y p e z hz => (ht Y p e z hz).iff (by simp)
  have he : (fun x => pts (Aux.below (V x) (A x) (B x))) =
      fun x => {z ∈ pts (V x) | side (A x) (B x) z < 0} := by
    funext x
    ext z
    exact below_iff
  rw [he]
  exact h.pool.sub ht

theorem Stream.contact (h : Stream X V) (ha : Pt X A) (hp : Pt X B) (hd : Val X f)
    (hx : ∀ x, ∃ z ∈ pts (V x), f x < ds (A x) z) (hw : ∀ x, ∀ z ∈ pts (V x), ds (B x) z < f x) :
    ∃ t, Val X t ∧ ∀ x, t x ∈ Ioo (0:ℝ) 1 ∧ Touch (mix (A x) (B x) (t x)) (pts (V x)) (f x) := by
  let F := fun x z => f x < ds (A x) z ∧ entry (A x) (B x) z (f x) ∈ Ioo (0:ℝ) 1 ∧
    Touch (mix (A x) (B x) (entry (A x) (B x) z (f x))) (pts (V x)) (f x)
  have hh : Check X F := by
    intro β Y p e z hz
    have t := (ha.lift e).entry (hp.lift e) hz (hd.lift e)
    have pt := (ha.lift e).mix (hp.lift e) t
    refine ((hd.lift e).lt ((ha.lift e).ds hz)).and
      ((((valZero Y).lt t).and (t.lt (valOne Y))).and (Test.and ?_ ?_))
    · exact (h.pool.lift e).all _ (fun _ Z q eq w hW => ((pt.lift eq).ds hW).le (hd.lift (e.trans eq)))
    exact (h.pool.lift e).ex _ (fun _ Z q eq w hW => ((pt.lift eq).ds hW).equal (hd.lift (e.trans eq)))
  obtain ⟨z,hz,hz'⟩ := h.pool.pick F hh (fun x => Aux.contact (V x).finite_toSet (hx x) (hw x))
  exact ⟨_,ha.entry hp hz hd,fun x => (hz' x).2.2⟩

theorem deckPrint {k : α → ℕ} (hl : Stream X V) (hr : Stream X W)
    (ha : Pt X A) (hb : Pt X B) (hp : Pt X C) (hq : Pt X D) (hd : Val X f)
    (hk : Val X (fun x => (k x:ℝ))) (hn : ∀ x, k x ≤ X.N x) {s : α → Set Plane}
    (hs : ∀ x, Deck (s x) (V x) (W x) (A x) (B x) (C x) (D x) (f x)) :
    ∃ o, Print X o ∧ ∀ x, Tiling (s x) (f x) (k x + 2) (o x) := by
  obtain ⟨e,he,he'⟩ := hr.contact ha hp hd (fun x => ⟨_,(hs x).bR,(hs x).far⟩)
    (fun x _ hz => (hs x).shortP _ ((hs x).right hz))
  obtain ⟨g,hg,hg'⟩ := hl.contact hb hq hd (fun x =>
      ⟨_,(hs x).aL,by rw [ds_comm]; exact (hs x).far⟩)
    (fun x _ hz => (hs x).shortQ _ ((hs x).left hz))
  exact ⟨_,printStrips hl.write hr.write ha hb hp hq hd he hg hk hn,
    fun x => (hs x).solve (k x) (he' x).1 (hg' x).1 (he' x).2 (hg' x).2⟩


def Plan (X : Context α) (V : α → List Plane) (N : α → ℕ) :=
  ∃ o, Print X o ∧ ∀ x, ∃ d, Tiling (hull (V x)) d (N x) (o x)

theorem planCase {N : α → ℕ} (ht : Test X P)
    (h1 : Plan (X.pull (@Subtype.val α P)) (fun x => V x.val) (fun x => N x.val))
    (h2 : Plan (X.pull (@Subtype.val α (fun x => ¬P x))) (fun x => V x.val) (fun x => N x.val)) :
    Plan X V N := by
  classical
  obtain ⟨o,ho,h⟩ := h1
  obtain ⟨w,hw,g⟩ := h2
  let z := fun x => if he : P x then o ⟨x,he⟩ else w ⟨x,he⟩
  refine ⟨z,ht.cases ?_ ?_,?_⟩
  · exact Print.eq ho (fun x => by simp [z,x.property])
  · exact Print.eq hw (fun x => by simp [z,x.property])
  intro x
  unfold z
  split
  · rename_i hh; exact h ⟨x,hh⟩
  · rename_i hh; exact g ⟨x,hh⟩

variable {N : α → ℕ} {M : α → Plane}

theorem subNum (hn : Val X (fun x => (N x:ℝ))) (i : ℕ) (hi : ∀ x, i ≤ N x) :
    Val X (fun x => ((N x-i:ℕ):ℝ)) :=
  Val.eq (hn.sub (valNum X i)) (fun x => by rw [Nat.cast_sub (hi x)])

theorem planMany (h : Access X V) (hn : Val X (fun x => (N x:ℝ)))
    (he : ∀ x, 3 ≤ N x) (hs : ∀ x, N x ≤ X.N x)
    (ha : Pt X A) (hb : Pt X B) (hm : Pt X M) (hq : Pt X D) (hc : Pt X C) (hd : Val X f)
    (hco : ∀ x, Corner (V x) (A x) (B x) (M x) (D x) (C x) (f x)) :
    Plan X V N := by
  have hl := ((h.below ha hb).cons ha).cons hq
  have hu := h.below hb ha
  have hp := ha.half hm
  obtain ⟨u,hv,hu'⟩ := hu.contact hb (hb.half hc) hd (by
    intro x
    obtain ⟨z,hz,he⟩ := (hco x).matchR
    exact ⟨z,hz,by rw [he]; exact (hco x).base.gap.1⟩) (by
    intro x z hz
    have g := hco x
    exact g.base.gap.short g.base.diam g.base.diam.hb g.hr (off_ne g.aboveR).1.symm z
      (subset_convexHull _ _ (below_sub hz)))
  have hw := hb.mix (hb.half hc) hv
  have hr := ((streamOne hw).cons hb).cons hp
  obtain ⟨o,ho,hh⟩ := deckPrint hl hr ha hb hp hq hd (subNum hn 3 he)
    (fun x => (Nat.sub_le _ _).trans (hs x))
    (s:=fun x => region (lowerCap (V x) (A x) (B x) (D x))
      (upperCap [mix (B x) (half (B x) (C x)) (u x)] (B x) (half (A x) (M x))))
    (fun x => (hco x).rest (Ioo_subset_Ico_self (hu' x).1))
  refine ⟨_,(((hu.write.cons hp).cons hw).emit.append ho),fun x => ⟨f x,?_⟩⟩
  have hI := Ioo_subset_Ico_self (hu' x).1
  have htile := tile_cons _ ((hco x).cut hI).flip ((hco x).top hI (hu' x).2) (hh x)
  rwa [show N x-3+2+1=N x by have := he x; omega] at htile

theorem planCorner (h : Access X V) (hn : Val X (fun x => (N x:ℝ)))
    (he : ∀ x, 2 ≤ N x) (hs : ∀ x, N x ≤ X.N x)
    (ha : Pt X A) (hb : Pt X B) (hm : Pt X M) (hq : Pt X D) (hc : Pt X C) (hd : Val X f)
    (hco : ∀ x, Corner (V x) (A x) (B x) (M x) (D x) (C x) (f x)) :
    Plan X V N := by
  have ht : Test X (fun x => N x = 2) := (hn.equal (valNum X 2)).iff (by intro x; exact Nat.cast_inj)
  apply planCase ht
  · have e := extPull X (@Subtype.val α (fun x => N x = 2))
    have hp := ha.half hm
    have hu := (((h.below hb ha).write.cons hp).cons hb).emit
    have hl := ((h.below ha hb).write.cons ha).cons hq
    have hr := (((Writable.nil _).cons hb).cons hb).cons hp
    refine ⟨_,(hu.append (hl.append hr).emit).lift e,fun x => ⟨ds (A x.val) (B x.val),?_⟩⟩
    change Tiling _ _ (N x.val) _
    rw [x.property]
    exact (hco x.val).two
  · have e := extPull X (@Subtype.val α (fun x => ¬ N x = 2))
    exact planMany (h.lift e) (hn.lift e) (fun x => by
        have := he x.val; have := x.property; omega)
      (fun x => hs x.val) (ha.lift e) (hb.lift e) (hm.lift e) (hq.lift e) (hc.lift e)
      (hd.lift e) (fun x => hco x.val)


theorem planConflict (h : Access X V) (hn : Val X (fun x => (N x:ℝ)))
    (he : ∀ x, 2 ≤ N x) (hs : ∀ x, N x ≤ X.N x)
    (ha : Pt X A) (hb : Pt X B) (hm : Pt X M) (hq : Pt X D) (hd : Val X f)
    (hconf : ∀ x, ∃ c, Corner (V x) (A x) (B x) (M x) (D x) c (f x)) :
    Plan X V N := by
  let F := fun x c => side (B x) (A x) c < 0 ∧ ∀ z ∈ pts (V x), side (B x) z c ≤ 0
  have ht : Check X F := by
    intro β Y p e c hc
    exact (((hb.lift e).side (ha.lift e) hc).lt (valZero _)).and
      ((h.pool.lift e).all _ (fun _ Z q eq w hw =>
        ((hb.lift (e.trans eq)).side hw (hc.lift eq)).le (valZero _)))
  obtain ⟨c,hc,hc'⟩ := h.pool.pick F ht (by
    intro x
    obtain ⟨r,hr⟩ := hconf x
    exact ⟨r,hr.hr,hr.aboveR,hr.supR⟩)
  refine planCorner h hn he hs ha hb hm hq hc hd ?_
  intro x
  obtain ⟨r,hr⟩ := hconf x
  exact ⟨hr.base,hr.belowQ,hr.hm,hr.above,hr.supM,(hc' x).1,(hc' x).2.1,(hc' x).2.2,hr.matchR⟩

theorem solvePlan (h : Access X V) (hn : Val X (fun x => (N x:ℝ)))
    (he : ∀ x, 2 ≤ N x) (hs : ∀ x, N x ≤ X.N x)
    (hv : ∀ x, IsInputPolygon (V x)) : Plan X V N := by
  obtain ⟨a,b,ha,hb,hab⟩ := h.diam hv
  obtain ⟨d,hd,hg⟩ := h.gap ha hb (fun x => (hab x).1)
  obtain ⟨m,hm,hm'⟩ := h.rail ha hb (fun x => (hab x).1)
  obtain ⟨r,hr,hr'⟩ := h.rail hb ha (fun x => (hab x).1.symm)
  have setup : ∀ x, Setup (pts (V x)) (a x) (b x) (half (a x) (m x)) (half (b x) (r x)) (d x) :=
    fun x => make_setup (hab x).1 (hg x) (hv x).2.1 (hv x).2.2 (hab x).2
      (hm' x).1 (hm' x).2.1 (hm' x).2.2.1 (hm' x).2.2.2
      (hr' x).1 (hr' x).2.1 (hr' x).2.2.1 (hr' x).2.2.2
  let P := fun x => ∀ z ∈ pts (V x), ds (b x) z = ds (a x) (b x) → 0 ≤ side (b x) (a x) z
  have ht : Test X P := h.pool.all _ (fun _ Y p e z hz =>
    (((hb.lift e).ds hz).equal ((ha.ds hb).lift e)).imp
      ((valZero _).le ((hb.lift e).side (ha.lift e) hz)))
  apply planCase ht
  · let p := @Subtype.val α P
    have e := extPull X p
    have hl := ((h.below ha hb).cons ha).cons (hb.half hr)
    have hu := ((h.below hb ha).cons hb).cons (ha.half hm)
    obtain ⟨o,ho,hz⟩ := deckPrint (hl.lift e) (hu.lift e) (ha.lift e) (hb.lift e)
      ((ha.half hm).lift e) ((hb.half hr).lift e) (hd.lift e) ((subNum hn 2 he).lift e)
      (fun x => (Nat.sub_le _ _).trans (hs (p x))) (s:=fun x => hull (V (p x)))
      (fun x => (setup (p x)).normal x.property)
    refine ⟨o,ho,fun x => ⟨d (p x),?_⟩⟩
    have hh := hz x
    rw [Nat.sub_add_cancel (he (p x))] at hh
    exact hh
  · let p := @Subtype.val α (fun x => ¬P x)
    have e := extPull X p
    refine planConflict (h.lift e) (hn.lift e) (fun x => he (p x)) (fun x => hs (p x))
      (ha.lift e) (hb.lift e) (hm.lift e) ((hb.half hr).lift e) (hd.lift e) ?_
    intro x
    have hh : ¬ P (p x) := x.property
    unfold P at hh
    push Not at hh
    obtain ⟨c,hc,he,hc'⟩ := hh
    refine corner_of_conflict (setup (p x)) ?_ (hm' _).1 (hm' _).2.2.1 (hm' _).2.2.2 hc he hc'
    apply half_mem (Or.inr (Or.inl rfl))
    rcases (hr' (p x)).2.2.2 with ht|ht
    · rw [side_rev] at ht
      exact Or.inr (Or.inr ⟨(hr' _).1,neg_pos.mp ht⟩)
    exact Or.inl ht


structure Input where
  poly : List Plane
  num : ℕ
  valid : IsInputPolygon poly
  enough : 2 ≤ num

def Input.data (z : Input) : List ℝ := (z.num:ℝ) :: vertices z.poly

def start : Context Input :=
  ⟨fun z => z.poly.length + z.num + 1,fun z => by have := z.enough; omega,
    0,le_rfl,fun z => readCell (initial z.data)⟩

theorem coords_nth (v : List Plane) (i : ℕ) (hi : i < v.length) :
    (coords v)[2*i]? = some (v[i] 0) ∧ (coords v)[2*i+1]? = some (v[i] 1) := by
  induction v generalizing i with
  | nil => simp at hi
  | cons x v ih =>
    cases i with
    | zero => simp [coords]
    | succ i =>
      have hh := ih i (by simpa using hi)
      simp only [coords] at hh
      simp [coords,Nat.mul_succ,hh]

theorem start_access : Access start Input.poly := by
  refine ⟨Val.eq (valReg start 1 (by change (0:ℤ) ≤ 1; decide))
    (by intro x; simp [start,readCell,initial,Input.data,vertices]),
    fun x => by simp [start];omega,?_⟩
  intro β Y p e i hi hv
  have h2 : Val Y (fun y => ((2*i y+2:ℕ):ℝ)) :=
    Val.eq (((twoVal Y).mul hv).add (twoVal Y)) (by simp)
  have h3 : Val Y (fun y => ((2*i y+3:ℕ):ℝ)) :=
    Val.eq (((twoVal Y).mul hv).add (valNum Y 3)) (by simp)
  have hb : ∀ y, 2*i y + 3 ≤ 2*Y.N y := by
    intro y; rw [e.2.1]; change _ ≤ 2*((p y).poly.length+(p y).num+1)
    have := hi y; omega
  have h0 (y : β) (j : ℕ) : Y.mem y (↑(j+2:ℕ)) = ((coords (p y).poly)[j]?).getD 0 := by
    rw [e.2.2 y _ (by change (0:ℤ) ≤ _; positivity)]
    simp only [start,initial,Input.data,readCell,vertices,zero_add,Int.natCast_nonneg,if_true,
      Int.toNat_natCast,List.getElem?_cons_succ]
    <;> rfl
  constructor
  · refine Val.eq (readAt h2 (fun y => by have := hb y; omega)) ?_
    intro y
    rw [h0, (coords_nth _ _ (hi y)).1]
    rfl
  refine Val.eq (readAt h3 hb) ?_
  intro y
  rw [show 2*i y + 3 = (2*i y+1)+2 by omega,h0, (coords_nth _ _ (hi y)).2]
  rfl

theorem finished :
    ∃ (program : List Instruction) (k : ℕ), ∀ z : Input, ∃ pieces : Fin z.num → List Plane,
        EqualDiameterPartition z.poly z.num pieces ∧
        ComputesWithin program z.data ((List.ofFn pieces).flatMap vertices) (start.N z ^ k) := by
  have hn : Val start (fun z => (z.num:ℝ)) := Val.eq (valReg start 0 le_rfl)
    (by intro z; simp [start,Input.data,initial,readCell])
  obtain ⟨o,ho,h⟩ := solvePlan start_access hn Input.enough
    (fun x => by change x.num ≤ x.poly.length+x.num+1;omega) Input.valid
  obtain ⟨b,k,hb⟩ := Can.run ho
  let P := b.code 0 ++ [Instruction.halt]
  have hp : AtPC P 0 (b.code 0 ++ [.halt]) := by intro i ins hi; simpa [P] using hi
  refine ⟨P,k,?_⟩
  intro z
  obtain ⟨_,hh⟩ := h z
  obtain ⟨w,hw,he⟩ := hh.partition
  obtain ⟨U,hu,_⟩ := hb z (readCell (initial z.data)) (fun _ _ => rfl)
  obtain ⟨t,ht,s,hs,hpc,_,hout⟩ := hu P 0 hp.left (initial z.data) rfl rfl
  refine ⟨w,hw,t,ht,s,hs,?_,?_⟩
  · rw [hpc,← b.size 0]; exact hp.right.first
  · rw [hout,he]; simp [initial]

end RAM


/-- Existence half (known, non-constructive: Avvakumov-Akopyan-Karasev; also via parallel
cuts and a continuity argument): every convex polygon has an equal-diameter partition into
`n ≥ 2` convex pieces with nonempty interiors. -/
theorem partition_exists (v : List Plane) (n : ℕ) (hv : IsInputPolygon v) (hn : 2 ≤ n) :
    ∃ pieces : Fin n → List Plane, EqualDiameterPartition v n pieces := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
  obtain ⟨_,_,h⟩ := make_tiling hv k
  obtain ⟨w,hw,_⟩ := h.partition
  exact ⟨w,hw⟩

/-- Algorithmic half (the open MathOverflow question in the exact real-RAM model): one fixed
polynomial-time program that outputs an equal-diameter partition whenever one exists. -/
theorem partition_algorithm :
    ∃ (program : List Instruction) (C k : ℕ), ∀ (v : List Plane) (n : ℕ),
      IsInputPolygon v → 2 ≤ n → (∃ pieces : Fin n → List Plane, EqualDiameterPartition v n pieces) →
      ∃ pieces : Fin n → List Plane,
        EqualDiameterPartition v n pieces ∧
        ComputesWithin program ((n : ℝ) :: vertices v)
          ((List.ofFn pieces).flatMap vertices) (C * (v.length + n + 1) ^ k) := by
  obtain ⟨P,k,h⟩ := RAM.finished
  refine ⟨P,1,k,?_⟩
  intro v n hv hn _
  rw [one_mul]
  exact h ⟨v,n,hv,hn⟩

/-- The `n ≥ 2` core, from the two halves above. -/
theorem equal_diameter_two :
    ∃ (program : List Instruction) (C k : ℕ), ∀ (v : List Plane) (n : ℕ),
      IsInputPolygon v → 2 ≤ n → ∃ pieces : Fin n → List Plane,
        EqualDiameterPartition v n pieces ∧
        ComputesWithin program ((n : ℝ) :: vertices v)
          ((List.ofFn pieces).flatMap vertices) (C * (v.length + n + 1) ^ k) := by
  obtain ⟨program, C, k, h⟩ := partition_algorithm
  exact ⟨program, C, k, fun v n hv hn => h v n hv hn (partition_exists v n hv hn)⟩

end OMA.S_mo_509623.Aux

theorem OMA.solution : type_of% @OMA.S_mo_509623.main := by
  exact OMA.S_mo_509623.Aux.reduce_to_two OMA.S_mo_509623.Aux.equal_diameter_two
