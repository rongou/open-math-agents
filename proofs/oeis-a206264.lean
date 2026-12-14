import OMAStatements.S_oeis_a206264

namespace OMAUnpack
def u (a : Nat) : List (Nat × Nat) → Nat
  | [] => a
  | (s, 0) :: r => u (Nat.shiftLeft a s) r
  | (s, 1) :: r => u (Nat.lor (Nat.shiftLeft a s) (Nat.sub (Nat.shiftLeft 1 s) 1)) r
  | (s, v) :: r => u (Nat.lor (Nat.shiftLeft a s) v) r
end OMAUnpack

namespace OMA.S_oeis_a206264

open PowerSeries Finset



/-! ## Rows, the conditions on pairs and triples of rows -/

/-- A row. -/
abbrev Row := Fin 6 → Fin 2

/-- The conditions between two consecutive rows r (above) and s (below). -/
def Qpair (r s : Row) : Prop :=
  (∀ j j' j'' : Fin 6, j'.val = j.val + 1 → j''.val = j'.val + 1 → incr (r j) (r j') (s j) (s j') = incr (r j') (r j'') (s j') (s j''))

/-- The conditions on three consecutive rows r, s, t. -/
def Ttrip (r s t : Row) : Prop :=
  (∀ j j' : Fin 6, j'.val = j.val + 1 → incr (r j) (r j') (s j) (s j') = incr (s j) (s j') (t j) (t j'))

instance : DecidableRel Qpair := fun r s => by unfold Qpair; infer_instance

instance (r s t : Row) : Decidable (Ttrip r s t) := by unfold Ttrip; infer_instance

/-- Consecutive pairs and triples of rows satisfy the conditions. -/
def Valid {m : ℕ} (x : Fin m → Row) : Prop :=
  (∀ i i' : Fin m, i'.val = i.val + 1 → Qpair (x i) (x i')) ∧
    ∀ i i' i'' : Fin m, i'.val = i.val + 1 → i''.val = i'.val + 1 → Ttrip (x i) (x i') (x i'')

instance {m : ℕ} : DecidablePred (@Valid m) := fun x => by unfold Valid; infer_instance

/-- The number of valid arrays with n + 1 rows. -/
def cnt (n : ℕ) : ℕ := ((univ : Finset (Fin (n + 1) → Row)).filter Valid).card

lemma a_eq (n : ℕ) : a n = cnt n := by
  unfold a cnt
  exact congrArg Finset.card (Finset.filter_congr (fun x _ => Iff.rfl))

lemma pair_cons {m : ℕ} (r : Row) (g : Fin (m + 1) → Row) :
    (∀ i i' : Fin (m + 2), i'.val = i.val + 1 →
      Qpair ((Fin.cons r g : Fin (m + 2) → Row) i) ((Fin.cons r g : Fin (m + 2) → Row) i')) ↔
      Qpair r (g 0) ∧ ∀ i i' : Fin (m + 1), i'.val = i.val + 1 → Qpair (g i) (g i') := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := h 0 1 (by simp)
      simpa using this
    · intro i j hij
      have := h i.succ j.succ (by simp [hij])
      simpa using this
  · rintro ⟨h0, hg⟩ i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simp at hij
      | succ j =>
        have hj : j = 0 := by ext; simp at hij; omega
        subst hj
        simpa using h0
    | succ i =>
      induction j using Fin.cases with
      | zero => simp at hij
      | succ j =>
        simp only [Fin.cons_succ]
        exact hg i j (by simp at hij; omega)

lemma trip_cons {m : ℕ} (r : Row) (g : Fin (m + 2) → Row) :
    (∀ i i' i'' : Fin (m + 3), i'.val = i.val + 1 → i''.val = i'.val + 1 →
      Ttrip ((Fin.cons r g : Fin (m + 3) → Row) i) ((Fin.cons r g : Fin (m + 3) → Row) i')
        ((Fin.cons r g : Fin (m + 3) → Row) i'')) ↔
      Ttrip r (g 0) (g 1) ∧ ∀ i i' i'' : Fin (m + 2), i'.val = i.val + 1 → i''.val = i'.val + 1 →
        Ttrip (g i) (g i') (g i'') := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := h 0 (Fin.succ 0) (Fin.succ (Fin.succ 0))
        (by simp only [Fin.val_succ, Fin.val_zero]) (by simp only [Fin.val_succ, Fin.val_zero])
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.succ_zero_eq_one] at this
      exact this
    · intro i i' i'' h1 h2
      have := h i.succ i'.succ i''.succ (by simp [h1]) (by simp [h2])
      simpa using this
  · rintro ⟨h0, hg⟩ i i' i'' h1 h2
    induction i using Fin.cases with
    | zero =>
      have e1 : i' = Fin.succ 0 := Fin.ext (by simp only [Fin.val_succ, Fin.val_zero] at h1 ⊢; omega)
      have e2 : i'' = Fin.succ (Fin.succ 0) := Fin.ext (by
        rw [e1] at h2; simp only [Fin.val_succ, Fin.val_zero] at h2 ⊢; omega)
      rw [e1, e2]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.succ_zero_eq_one]
      exact h0
    | succ i =>
      induction i' using Fin.cases with
      | zero => simp at h1
      | succ i' =>
        induction i'' using Fin.cases with
        | zero => simp at h2
        | succ i'' =>
          simp only [Fin.cons_succ]
          exact hg i i' i'' (by simp at h1; omega) (by simp at h2; omega)

lemma valid_cons {m : ℕ} (r : Row) (g : Fin (m + 2) → Row) :
    Valid (Fin.cons r g : Fin (m + 3) → Row) ↔ Qpair r (g 0) ∧ Ttrip r (g 0) (g 1) ∧ Valid g := by
  unfold Valid
  rw [pair_cons, trip_cons]
  tauto

/-- W(n, r, s): valid arrays with n + 2 rows whose first two rows are r, s. -/
def W (n : ℕ) (r s : Row) : ℕ :=
  ((univ : Finset (Fin (n + 2) → Row)).filter (fun x => Valid x ∧ x 0 = r ∧ x 1 = s)).card

lemma W_zero (r s : Row) : W 0 r s = if Qpair r s then 1 else 0 := by
  unfold W
  split_ifs with hq
  · rw [Finset.card_eq_one]
    refine ⟨![r, s], ?_⟩
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨_, h0, h1⟩
      funext i
      fin_cases i
      · simpa using h0
      · simpa using h1
    · rintro rfl
      refine ⟨⟨?_, ?_⟩, rfl, rfl⟩
      · intro i i' h
        fin_cases i <;> fin_cases i' <;> simp at h ⊢
        exact hq
      · intro i i' i'' h1 h2
        have := i''.isLt
        omega
  · rw [Finset.card_eq_zero]
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨⟨hp, _⟩, h0, h1⟩
    have := hp 0 1 rfl
    rw [h0, h1] at this
    exact hq this

/-- Prepending the row r. -/
def consEmb (n : ℕ) (r : Row) : (Fin (n + 2) → Row) ↪ (Fin (n + 3) → Row) where
  toFun g := Fin.cons r g
  inj' g g' h := by
    funext i
    have := congrFun h i.succ
    simpa using this

lemma consEmb_apply (n : ℕ) (r : Row) (g : Fin (n + 2) → Row) :
    consEmb n r g = Fin.cons r g := rfl

lemma W_succ (n : ℕ) (r s : Row) :
    W (n + 1) r s = if Qpair r s then ∑ t : Row, (if Ttrip r s t then W n s t else 0) else 0 := by
  have e : ((univ : Finset (Fin (n + 3) → Row)).filter (fun x => Valid x ∧ x 0 = r ∧ x 1 = s)) =
      (((univ : Finset (Fin (n + 2) → Row)).filter
        (fun y => (Qpair r (y 0) ∧ Ttrip r (y 0) (y 1)) ∧ (Valid y ∧ y 0 = s))).map
          (consEmb n r)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, consEmb_apply]
    constructor
    · rintro ⟨hv, h0, h1⟩
      refine ⟨Fin.tail x, ?_, ?_⟩
      · have hx : x = Fin.cons r (Fin.tail x) := by
          rw [← h0]; exact (Fin.cons_self_tail x).symm
        rw [hx, valid_cons] at hv
        have hs : Fin.tail x 0 = s := by
          rw [← h1]; rfl
        exact ⟨⟨hv.1, hv.2.1⟩, hv.2.2, hs⟩
      · rw [← h0]; exact Fin.cons_self_tail x
    · rintro ⟨y, ⟨⟨hq, ht⟩, hv, hy0⟩, rfl⟩
      exact ⟨(valid_cons r y).2 ⟨hq, ht, hv⟩, by simp, by simpa using hy0⟩
  unfold W
  rw [e, Finset.card_map]
  split_ifs with hq
  · rw [Finset.card_eq_sum_card_fiberwise (f := fun y => y 1) (t := univ) (by simp)]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    split_ifs with ht
    · congr 1
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, hv, h0⟩, h1⟩
        exact ⟨hv, h0, h1⟩
      · rintro ⟨hv, h0, h1⟩
        exact ⟨⟨⟨by rw [h0]; exact hq, by rw [h0, h1]; exact ht⟩, hv, h0⟩, h1⟩
    · rw [Finset.card_eq_zero]
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨⟨⟨_, ht'⟩, _, h0⟩, h1⟩
      rw [h0, h1] at ht'
      exact ht ht'
  · rw [Finset.card_eq_zero]
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨⟨hq', _⟩, _, h0⟩
    rw [h0] at hq'
    exact hq hq'

lemma cnt_sum (n : ℕ) : cnt (n + 1) = ∑ r : Row, ∑ s : Row, W n r s := by
  unfold cnt W
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => x 0) (t := univ) (by simp)]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => x 1) (t := univ) (by simp)]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  congr 1
  ext x
  simp [and_assoc]

lemma sum_cons {m : ℕ} (f : (Fin (m + 1) → Fin 2) → ℕ) :
    ∑ s : Fin (m + 1) → Fin 2, f s = ∑ x : Fin 2, ∑ t : Fin m → Fin 2, f (Fin.cons x t) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 2).symm _ _
    (fun s => by simp [Fin.consEquiv, Fin.cons_self_tail])

lemma sum_row (f : Row → ℕ) :
    ∑ s : Row, f s = ∑ x0 : Fin 2, ∑ x1 : Fin 2, ∑ x2 : Fin 2, ∑ x3 : Fin 2, ∑ x4 : Fin 2, ∑ x5 : Fin 2, f ![x0, x1, x2, x3, x4, x5] := by
  rw [sum_cons]
  refine Finset.sum_congr rfl (fun x0 _ => ?_)
  rw [sum_cons]
  refine Finset.sum_congr rfl (fun x1 _ => ?_)
  rw [sum_cons]
  refine Finset.sum_congr rfl (fun x2 _ => ?_)
  rw [sum_cons]
  refine Finset.sum_congr rfl (fun x3 _ => ?_)
  rw [sum_cons]
  refine Finset.sum_congr rfl (fun x4 _ => ?_)
  rw [sum_cons]
  refine Finset.sum_congr rfl (fun x5 _ => ?_)
  rw [Fintype.sum_unique]
  exact congrArg f (by funext j; fin_cases j <;> rfl)

/-! ## The kernel's numeric form -/

/-- The H3 condition on numbers, as a bit of a mask. -/
def gH3 (a b c d e f : ℕ) : Bool := Nat.beq (15085102003281517705 >>> (((((a * 2 + b) * 2 + c) * 2 + d) * 2 + e) * 2 + f) % 2) 1

lemma H3_iff : ∀ a b c d e f : Fin 2, (incr a b d e = incr b c e f) ↔ gH3 a.val b.val c.val d.val e.val f.val = true := by
  decide +kernel

/-- The V2 condition on numbers, as a bit of a mask. -/
def gV2 (a b c d e f : ℕ) : Bool := Nat.beq (15353094253029099745 >>> (((((a * 2 + b) * 2 + c) * 2 + d) * 2 + e) * 2 + f) % 2) 1

lemma V2_iff : ∀ a b c d e f : Fin 2, (incr a b c d = incr c d e f) ↔ gV2 a.val b.val c.val d.val e.val f.val = true := by
  decide +kernel

lemma Qpair_explicit (r s : Row) : Qpair r s ↔ (incr (r 0) (r 1) (s 0) (s 1) = incr (r 1) (r 2) (s 1) (s 2)) ∧ (incr (r 1) (r 2) (s 1) (s 2) = incr (r 2) (r 3) (s 2) (s 3)) ∧ (incr (r 2) (r 3) (s 2) (s 3) = incr (r 3) (r 4) (s 3) (s 4)) ∧ (incr (r 3) (r 4) (s 3) (s 4) = incr (r 4) (r 5) (s 4) (s 5)) := by
  unfold Qpair
  constructor
  · intro h0
    exact ⟨h0 0 1 2 rfl rfl, h0 1 2 3 rfl rfl, h0 2 3 4 rfl rfl, h0 3 4 5 rfl rfl⟩
  · rintro ⟨k0, k1, k2, k3⟩
    intro j j' j'' hj hj'
    rcases j with ⟨j, hj0⟩; rcases j' with ⟨j', hj1⟩; rcases j'' with ⟨j'', hj2⟩
    simp only at hj hj'; subst hj; subst hj'
    have hjw : j < 4 := by omega
    interval_cases j
    · exact k0
    · exact k1
    · exact k2
    · exact k3

/-- Qpair on the entries of the two rows. -/
def QB (r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 : ℕ) : Bool := gH3 r0 r1 r2 s0 s1 s2 && gH3 r1 r2 r3 s1 s2 s3 && gH3 r2 r3 r4 s2 s3 s4 && gH3 r3 r4 r5 s3 s4 s5

lemma Q_iff (r s : Row) : Qpair r s ↔ QB (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val (r 5).val (s 0).val (s 1).val (s 2).val (s 3).val (s 4).val (s 5).val = true := by
  rw [Qpair_explicit]
  simp only [QB, Bool.and_eq_true, and_assoc, H3_iff]

lemma Ttrip_explicit (r s t : Row) : Ttrip r s t ↔ (incr (r 0) (r 1) (s 0) (s 1) = incr (s 0) (s 1) (t 0) (t 1)) ∧ (incr (r 1) (r 2) (s 1) (s 2) = incr (s 1) (s 2) (t 1) (t 2)) ∧ (incr (r 2) (r 3) (s 2) (s 3) = incr (s 2) (s 3) (t 2) (t 3)) ∧ (incr (r 3) (r 4) (s 3) (s 4) = incr (s 3) (s 4) (t 3) (t 4)) ∧ (incr (r 4) (r 5) (s 4) (s 5) = incr (s 4) (s 5) (t 4) (t 5)) := by
  unfold Ttrip
  constructor
  · intro h0
    exact ⟨h0 0 1 rfl, h0 1 2 rfl, h0 2 3 rfl, h0 3 4 rfl, h0 4 5 rfl⟩
  · rintro ⟨k0, k1, k2, k3, k4⟩
    intro j j' hj
    rcases j with ⟨j, hj0⟩; rcases j' with ⟨j', hj1⟩
    simp only at hj; subst hj
    have hjw : j < 5 := by omega
    interval_cases j
    · exact k0
    · exact k1
    · exact k2
    · exact k3
    · exact k4

/-- The sum of f over 0, ..., 1. -/
def sumK (f : ℕ → ℕ) : ℕ := f 0 + f 1

lemma sumK_fin (f : ℕ → ℕ) : ∑ x : Fin 2, f x.val = sumK f := by
  rw [Fin.sum_univ_eq_sum_range (fun x => f x) 2]
  simp [Finset.sum_range_succ, sumK]

/-- The concatenation of f over 0, ..., 1. -/
def catK (f : ℕ → List ℕ) : List ℕ := f 0 ++ f 1

/-- The code of a row: its entries as base-K digits, r 0 the most significant. -/
def code (r : Row) : ℕ := (((((r 0).val * 2 + (r 1).val) * 2 + (r 2).val) * 2 + (r 3).val) * 2 + (r 4).val) * 2 + (r 5).val

lemma code_lt (r : Row) : code r < 64 := by
  unfold code; have h0 := (r 0).isLt; have h1 := (r 1).isLt; have h2 := (r 2).isLt; have h3 := (r 3).isLt; have h4 := (r 4).isLt; have h5 := (r 5).isLt; omega

lemma dig0 (r : Row) : code r / 32 % 2 = (r 0).val := by
  unfold code; have h0 := (r 0).isLt; have h1 := (r 1).isLt; have h2 := (r 2).isLt; have h3 := (r 3).isLt; have h4 := (r 4).isLt; have h5 := (r 5).isLt; omega

lemma dig1 (r : Row) : code r / 16 % 2 = (r 1).val := by
  unfold code; have h0 := (r 0).isLt; have h1 := (r 1).isLt; have h2 := (r 2).isLt; have h3 := (r 3).isLt; have h4 := (r 4).isLt; have h5 := (r 5).isLt; omega

lemma dig2 (r : Row) : code r / 8 % 2 = (r 2).val := by
  unfold code; have h0 := (r 0).isLt; have h1 := (r 1).isLt; have h2 := (r 2).isLt; have h3 := (r 3).isLt; have h4 := (r 4).isLt; have h5 := (r 5).isLt; omega

lemma dig3 (r : Row) : code r / 4 % 2 = (r 3).val := by
  unfold code; have h0 := (r 0).isLt; have h1 := (r 1).isLt; have h2 := (r 2).isLt; have h3 := (r 3).isLt; have h4 := (r 4).isLt; have h5 := (r 5).isLt; omega

lemma dig4 (r : Row) : code r / 2 % 2 = (r 4).val := by
  unfold code; have h0 := (r 0).isLt; have h1 := (r 1).isLt; have h2 := (r 2).isLt; have h3 := (r 3).isLt; have h4 := (r 4).isLt; have h5 := (r 5).isLt; omega

lemma dig5 (r : Row) : code r % 2 = (r 5).val := by
  unfold code; have h0 := (r 0).isLt; have h1 := (r 1).isLt; have h2 := (r 2).isLt; have h3 := (r 3).isLt; have h4 := (r 4).isLt; have h5 := (r 5).isLt; omega

/-- The sum of g over all row codes. -/
def Ts (g : ℕ → ℕ) : ℕ := sumK (fun x0 => sumK (fun x1 => sumK (fun x2 => sumK (fun x3 => sumK (fun x4 => sumK (fun x5 => g (((((x0 * 2 + x1) * 2 + x2) * 2 + x3) * 2 + x4) * 2 + x5)))))))

lemma total (g : ℕ → ℕ) : (∑ s : Row, g (code s)) = Ts g := by
  rw [sum_row]
  simp only [code, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_succ]
  unfold Ts
  simp only [← sumK_fin]

def N5 (g : ℕ → ℕ) (r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 : ℕ) (p2 p1 acc : ℕ) : ℕ :=
  sumK (fun x => bif gV2 r4 r5 s4 s5 p1 x then g (acc * 2 + x) else 0)

def N4 (g : ℕ → ℕ) (r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 : ℕ) (p2 p1 acc : ℕ) : ℕ :=
  sumK (fun x => bif gV2 r3 r4 s3 s4 p1 x then N5 g r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 p1 x (acc * 2 + x) else 0)

def N3 (g : ℕ → ℕ) (r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 : ℕ) (p2 p1 acc : ℕ) : ℕ :=
  sumK (fun x => bif gV2 r2 r3 s2 s3 p1 x then N4 g r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 p1 x (acc * 2 + x) else 0)

def N2 (g : ℕ → ℕ) (r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 : ℕ) (p2 p1 acc : ℕ) : ℕ :=
  sumK (fun x => bif gV2 r1 r2 s1 s2 p1 x then N3 g r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 p1 x (acc * 2 + x) else 0)

def N1 (g : ℕ → ℕ) (r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 : ℕ) (p2 p1 acc : ℕ) : ℕ :=
  sumK (fun x => bif gV2 r0 r1 s0 s1 p1 x then N2 g r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 p1 x (acc * 2 + x) else 0)

def M5 (r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 : ℕ) (p2 p1 acc : ℕ) : List ℕ :=
  catK (fun x => bif gV2 r4 r5 s4 s5 p1 x then [acc * 2 + x] else [])

def M4 (r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 : ℕ) (p2 p1 acc : ℕ) : List ℕ :=
  catK (fun x => bif gV2 r3 r4 s3 s4 p1 x then M5 r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 p1 x (acc * 2 + x) else [])

def M3 (r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 : ℕ) (p2 p1 acc : ℕ) : List ℕ :=
  catK (fun x => bif gV2 r2 r3 s2 s3 p1 x then M4 r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 p1 x (acc * 2 + x) else [])

def M2 (r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 : ℕ) (p2 p1 acc : ℕ) : List ℕ :=
  catK (fun x => bif gV2 r1 r2 s1 s2 p1 x then M3 r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 p1 x (acc * 2 + x) else [])

def M1 (r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 : ℕ) (p2 p1 acc : ℕ) : List ℕ :=
  catK (fun x => bif gV2 r0 r1 s0 s1 p1 x then M2 r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 p1 x (acc * 2 + x) else [])

/-- The sum of g over the codes of the rows t with T r s t. -/
def Tn (g : ℕ → ℕ) (r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 : ℕ) : ℕ := sumK (fun x => N1 g r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 0 x x)

/-- The codes of the rows t with T r s t. -/
def Tl (r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 : ℕ) : List ℕ := catK (fun x => M1 r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 0 x x)

lemma N5_list (g : ℕ → ℕ) (r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 p2 p1 acc : ℕ) :
    N5 g r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 p2 p1 acc = ((M5 r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 p2 p1 acc).map g).sum := by
  unfold N5 M5 sumK catK
  simp only [Bool.cond_eq_ite, List.map_append, List.sum_append, apply_ite (List.map g), apply_ite List.sum, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, add_zero]

lemma N4_list (g : ℕ → ℕ) (r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 p2 p1 acc : ℕ) :
    N4 g r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 p2 p1 acc = ((M4 r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 p2 p1 acc).map g).sum := by
  unfold N4 M4 sumK catK
  simp only [Bool.cond_eq_ite, List.map_append, List.sum_append, apply_ite (List.map g), apply_ite List.sum, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, add_zero, N5_list]

lemma N3_list (g : ℕ → ℕ) (r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 p2 p1 acc : ℕ) :
    N3 g r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 p2 p1 acc = ((M3 r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 p2 p1 acc).map g).sum := by
  unfold N3 M3 sumK catK
  simp only [Bool.cond_eq_ite, List.map_append, List.sum_append, apply_ite (List.map g), apply_ite List.sum, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, add_zero, N4_list]

lemma N2_list (g : ℕ → ℕ) (r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 p2 p1 acc : ℕ) :
    N2 g r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 p2 p1 acc = ((M2 r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 p2 p1 acc).map g).sum := by
  unfold N2 M2 sumK catK
  simp only [Bool.cond_eq_ite, List.map_append, List.sum_append, apply_ite (List.map g), apply_ite List.sum, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, add_zero, N3_list]

lemma N1_list (g : ℕ → ℕ) (r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 p2 p1 acc : ℕ) :
    N1 g r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 p2 p1 acc = ((M1 r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 p2 p1 acc).map g).sum := by
  unfold N1 M1 sumK catK
  simp only [Bool.cond_eq_ite, List.map_append, List.sum_append, apply_ite (List.map g), apply_ite List.sum, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, add_zero, N2_list]

lemma Tn_list (g : ℕ → ℕ) (r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 : ℕ) : Tn g r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 = ((Tl r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5).map g).sum := by
  unfold Tn Tl sumK catK
  simp only [List.map_append, List.sum_append, N1_list]

lemma bridge (g : ℕ → ℕ) (r s : Row) :
    (∑ t : Row, if Ttrip r s t then g (code t) else 0) = Tn g (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val (r 5).val (s 0).val (s 1).val (s 2).val (s 3).val (s 4).val (s 5).val := by
  rw [sum_row]
  simp only [Ttrip_explicit, V2_iff, code, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_succ]
  simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero]
  unfold Tn N1 N2 N3 N4 N5
  simp only [Bool.cond_eq_ite, ← sumK_fin]

/-- The code of a pair of rows. -/
def pc (r s : Row) : ℕ := code r * 64 + code s

lemma pc_lt (r s : Row) : pc r s < 4096 := by
  unfold pc; have := code_lt r; have := code_lt s; nlinarith

lemma pc_div (r s : Row) : pc r s / 64 = code r := by
  unfold pc; have := code_lt s; omega

lemma pc_mod (r s : Row) : pc r s % 64 = code s := by
  unfold pc; have := code_lt s; omega

lemma total2 (g : ℕ → ℕ) :
    (∑ r : Row, ∑ s : Row, g (code r * 64 + code s)) = Ts (fun x => Ts (fun y => g (x * 64 + y))) := by
  have h : ∀ r : Row, (∑ s : Row, g (code r * 64 + code s)) = Ts (fun y => g (code r * 64 + y)) :=
    fun r => total (fun y => g (code r * 64 + y))
  simp only [h]
  exact total (fun x => Ts (fun y => g (x * 64 + y)))

/-- W(0, r, s) for every pair, packed: base 2^1 digit number pc r s. -/
def L0 : ℕ := (_root_.OMAUnpack.u 0 [(128,0xd1010001000000015101000100000001),(128,0x1101000100000001),(256,0x101000100000001),(296,2),(216,0x1000100000001),(364,2),(64,12),(64,8),(100,8),(88,12),(64,8),(124,2),(64,12),(92,0x180000001),(435,0),(1,1),(228,12),(64,8),(124,2),(64,12),(64,8),(264,4),(272,0x2000000020000000c0000000c0000000800000008),(252,0xc0000000c0000000800000008),(280,0x2000000020000000c0000000c00000008000000080000001)])

def tab0 (c : ℕ) : ℕ := L0 / 2 ^ (1 * c) % 2 ^ 1

def t0 (r s : Row) : ℕ := tab0 (pc r s)

/-- W(1, r, s) for every pair, packed: base 2^3 digit number pc r s. -/
def L1 : ℕ := (_root_.OMAUnpack.u 0 [(48,0xf85004000003),(48,2),(144,0x1185004000003),(48,2),(95,0),(1,1),(240,0x5004000003),(48,2),(95,0),(1,1),(624,0x4000003),(48,2),(95,0),(1,1),(888,8),(504,3),(48,2),(95,0),(1,1),(1087,0),(1,1),(680,2),(1208,2),(95,0),(1,1),(1307,0),(1,1),(680,4),(1740,4),(431,0),(1,1),(1983,0),(1,1)])

def tab1 (c : ℕ) : ℕ := L1 / 2 ^ (3 * c) % 2 ^ 3

def t1 (r s : Row) : ℕ := tab1 (pc r s)

/-- W(2, r, s) for every pair, packed: base 2^5 digit number pc r s. -/
def L2 : ℕ := (_root_.OMAUnpack.u 0 [(40,0xe540f0000a),(40,6),(80,3),(200,0x10540f0000a),(40,6),(80,3),(159,0),(1,1),(360,0xf0000a),(40,6),(80,3),(159,0),(1,1),(1000,10),(40,6),(80,3),(159,0),(1,1),(1476,2),(844,6),(80,3),(159,0),(1,1),(1816,2),(1132,8),(2012,3),(159,0),(1,1),(2179,0),(1,1),(1132,8),(2900,4),(724,2),(3303,0),(1,1)])

def tab2 (c : ℕ) : ℕ := L2 / 2 ^ (5 * c) % 2 ^ 5

def t2 (r s : Row) : ℕ := tab2 (pc r s)

/-- W(3, r, s) for every pair, packed: base 2^7 digit number pc r s. -/
def L3 : ℕ := (_root_.OMAUnpack.u 0 [(56,0xa8e00230000014),(56,10),(112,4),(280,0x100e00230000014),(56,10),(112,4),(223,0),(1,1),(504,0x230000014),(56,10),(112,4),(223,0),(1,1),(1400,0x14),(56,10),(112,4),(223,0),(1,1),(2068,8),(1180,10),(112,4),(223,0),(1,1),(2539,0),(1,1),(1584,2),(2820,4),(223,0),(1,1),(3051,0),(1,1),(1584,4),(4060,4),(1011,0),(1,1),(4627,0),(1,1)])

def tab3 (c : ℕ) : ℕ := L3 / 2 ^ (7 * c) % 2 ^ 7

def t3 (r s : Row) : ℕ := tab3 (pc r s)

/-- W(4, r, s) for every pair, packed: base 2^8 digit number pc r s. -/
def L4 : ℕ := (_root_.OMAUnpack.u 0 [(64,0xd27e004600000023),(64,15),(128,5),(320,0x1007e004600000023),(64,15),(128,5),(255,0),(1,1),(576,0x4600000023),(64,15),(128,5),(255,0),(1,1),(1600,0x23),(64,15),(128,5),(255,0),(1,1),(2359,0),(1,1),(1352,15),(128,5),(255,0),(1,1),(2903,0),(1,1),(1807,0),(1,1),(3224,5),(255,0),(1,1),(3487,0),(1,1),(1808,2),(4639,0),(1,1),(1159,0),(1,1),(5287,0),(1,1)])

def tab4 (c : ℕ) : ℕ := L4 / 2 ^ (8 * c) % 2 ^ 8

def t4 (r s : Row) : ℕ := tab4 (pc r s)

/-- W(5, r, s) for every pair, packed: base 2^9 digit number pc r s. -/
def L5 : ℕ := (_root_.OMAUnpack.u 0 [(72,0xe73f0007e000000038),(72,0x15),(144,6),(360,0x1003f0007e000000038),(72,0x15),(144,6),(287,0),(1,1),(648,0x7e000000038),(72,0x15),(144,6),(287,0),(1,1),(1800,0x38),(72,0x15),(144,6),(287,0),(1,1),(2656,2),(1520,0x15),(144,6),(287,0),(1,1),(3268,4),(2036,8),(3624,6),(287,0),(1,1),(3923,0),(1,1),(2036,4),(5220,4),(1304,4),(5947,0),(1,1)])

def tab5 (c : ℕ) : ℕ := L5 / 2 ^ (9 * c) % 2 ^ 9

def t5 (r s : Row) : ℕ := tab5 (pc r s)

/-- W(6, r, s) for every pair, packed: base 2^10 digit number pc r s. -/
def L6 : ℕ := (_root_.OMAUnpack.u 0 [(40,0xe71ce000d2),(40,0x54),(80,0x1c),(160,7),(360,0x1001ce000d2),(40,0x54),(80,0x1c),(160,7),(319,0),(1,1),(680,0xd2),(40,0x54),(80,0x1c),(160,7),(319,0),(1,1),(2000,0x54),(80,0x1c),(160,7),(319,0),(1,1),(2952,4),(1688,0x1c),(160,7),(319,0),(1,1),(3632,4),(2260,4),(4028,7),(319,0),(1,1),(4359,0),(1,1),(2260,2),(5799,0),(1,1),(1452,4),(6607,0),(1,1)])

def tab6 (c : ℕ) : ℕ := L6 / 2 ^ (10 * c) % 2 ^ 10

def t6 (r s : Row) : ℕ := tab6 (pc r s)

/-- W(7, r, s) for every pair, packed: base 2^11 digit number pc r s. -/
def L7 : ℕ := (_root_.OMAUnpack.u 0 [(44,0xd68c600014a),(44,0x78),(88,0x24),(176,8),(396,0x1000c600014a),(44,0x78),(88,0x24),(176,8),(351,0),(1,1),(748,0x14a),(44,0x78),(88,0x24),(176,8),(351,0),(1,1),(2200,0x78),(88,0x24),(176,8),(351,0),(1,1),(3248,8),(1856,0x24),(176,8),(351,0),(1,1),(3991,0),(1,1),(2488,2),(4432,8),(351,0),(1,1),(4795,0),(1,1),(2488,4),(6380,4),(1591,0),(1,1),(7271,0),(1,1)])

def tab7 (c : ℕ) : ℕ := L7 / 2 ^ (11 * c) % 2 ^ 11

def t7 (r s : Row) : ℕ := tab7 (pc r s)

/-- W(8, r, s) for every pair, packed: base 2^12 digit number pc r s. -/
def L8 : ℕ := (_root_.OMAUnpack.u 0 [(48,0xbbb5070001ef),(48,0xa5),(96,0x2d),(192,9),(432,0x10005070001ef),(48,0xa5),(96,0x2d),(192,9),(383,0),(1,1),(816,0x1ef),(48,0xa5),(96,0x2d),(192,9),(383,0),(1,1),(2400,0xa5),(96,0x2d),(192,9),(383,0),(1,1),(3539,0),(1,1),(2028,0x2d),(192,9),(383,0),(1,1),(4355,0),(1,1),(2711,0),(1,1),(4836,9),(383,0),(1,1),(5231,0),(1,1),(2712,2),(6959,0),(1,1),(1739,0),(1,1),(7931,0),(1,1)])

def tab8 (c : ℕ) : ℕ := L8 / 2 ^ (12 * c) % 2 ^ 12

def t8 (r s : Row) : ℕ := tab8 (pc r s)

def step0 (c : ℕ) : Bool := tab0 c == (bif QB (c / 64 / 32 % 2) (c / 64 / 16 % 2) (c / 64 / 8 % 2) (c / 64 / 4 % 2) (c / 64 / 2 % 2) (c / 64 % 2) (c % 64 / 32 % 2) (c % 64 / 16 % 2) (c % 64 / 8 % 2) (c % 64 / 4 % 2) (c % 64 / 2 % 2) (c % 64 % 2) then 1 else 0)

def step1 (c : ℕ) : Bool := tab1 c ==
  (bif QB (c / 64 / 32 % 2) (c / 64 / 16 % 2) (c / 64 / 8 % 2) (c / 64 / 4 % 2) (c / 64 / 2 % 2) (c / 64 % 2) (c % 64 / 32 % 2) (c % 64 / 16 % 2) (c % 64 / 8 % 2) (c % 64 / 4 % 2) (c % 64 / 2 % 2) (c % 64 % 2) then ((Tl (c / 64 / 32 % 2) (c / 64 / 16 % 2) (c / 64 / 8 % 2) (c / 64 / 4 % 2) (c / 64 / 2 % 2) (c / 64 % 2) (c % 64 / 32 % 2) (c % 64 / 16 % 2) (c % 64 / 8 % 2) (c % 64 / 4 % 2) (c % 64 / 2 % 2) (c % 64 % 2)).map (fun t => tab0 (c % 64 * 64 + t))).sum else 0)

def step2 (c : ℕ) : Bool := tab2 c ==
  (bif QB (c / 64 / 32 % 2) (c / 64 / 16 % 2) (c / 64 / 8 % 2) (c / 64 / 4 % 2) (c / 64 / 2 % 2) (c / 64 % 2) (c % 64 / 32 % 2) (c % 64 / 16 % 2) (c % 64 / 8 % 2) (c % 64 / 4 % 2) (c % 64 / 2 % 2) (c % 64 % 2) then ((Tl (c / 64 / 32 % 2) (c / 64 / 16 % 2) (c / 64 / 8 % 2) (c / 64 / 4 % 2) (c / 64 / 2 % 2) (c / 64 % 2) (c % 64 / 32 % 2) (c % 64 / 16 % 2) (c % 64 / 8 % 2) (c % 64 / 4 % 2) (c % 64 / 2 % 2) (c % 64 % 2)).map (fun t => tab1 (c % 64 * 64 + t))).sum else 0)

def step3 (c : ℕ) : Bool := tab3 c ==
  (bif QB (c / 64 / 32 % 2) (c / 64 / 16 % 2) (c / 64 / 8 % 2) (c / 64 / 4 % 2) (c / 64 / 2 % 2) (c / 64 % 2) (c % 64 / 32 % 2) (c % 64 / 16 % 2) (c % 64 / 8 % 2) (c % 64 / 4 % 2) (c % 64 / 2 % 2) (c % 64 % 2) then ((Tl (c / 64 / 32 % 2) (c / 64 / 16 % 2) (c / 64 / 8 % 2) (c / 64 / 4 % 2) (c / 64 / 2 % 2) (c / 64 % 2) (c % 64 / 32 % 2) (c % 64 / 16 % 2) (c % 64 / 8 % 2) (c % 64 / 4 % 2) (c % 64 / 2 % 2) (c % 64 % 2)).map (fun t => tab2 (c % 64 * 64 + t))).sum else 0)

def step4 (c : ℕ) : Bool := tab4 c ==
  (bif QB (c / 64 / 32 % 2) (c / 64 / 16 % 2) (c / 64 / 8 % 2) (c / 64 / 4 % 2) (c / 64 / 2 % 2) (c / 64 % 2) (c % 64 / 32 % 2) (c % 64 / 16 % 2) (c % 64 / 8 % 2) (c % 64 / 4 % 2) (c % 64 / 2 % 2) (c % 64 % 2) then ((Tl (c / 64 / 32 % 2) (c / 64 / 16 % 2) (c / 64 / 8 % 2) (c / 64 / 4 % 2) (c / 64 / 2 % 2) (c / 64 % 2) (c % 64 / 32 % 2) (c % 64 / 16 % 2) (c % 64 / 8 % 2) (c % 64 / 4 % 2) (c % 64 / 2 % 2) (c % 64 % 2)).map (fun t => tab3 (c % 64 * 64 + t))).sum else 0)

def step5 (c : ℕ) : Bool := tab5 c ==
  (bif QB (c / 64 / 32 % 2) (c / 64 / 16 % 2) (c / 64 / 8 % 2) (c / 64 / 4 % 2) (c / 64 / 2 % 2) (c / 64 % 2) (c % 64 / 32 % 2) (c % 64 / 16 % 2) (c % 64 / 8 % 2) (c % 64 / 4 % 2) (c % 64 / 2 % 2) (c % 64 % 2) then ((Tl (c / 64 / 32 % 2) (c / 64 / 16 % 2) (c / 64 / 8 % 2) (c / 64 / 4 % 2) (c / 64 / 2 % 2) (c / 64 % 2) (c % 64 / 32 % 2) (c % 64 / 16 % 2) (c % 64 / 8 % 2) (c % 64 / 4 % 2) (c % 64 / 2 % 2) (c % 64 % 2)).map (fun t => tab4 (c % 64 * 64 + t))).sum else 0)

def step6 (c : ℕ) : Bool := tab6 c ==
  (bif QB (c / 64 / 32 % 2) (c / 64 / 16 % 2) (c / 64 / 8 % 2) (c / 64 / 4 % 2) (c / 64 / 2 % 2) (c / 64 % 2) (c % 64 / 32 % 2) (c % 64 / 16 % 2) (c % 64 / 8 % 2) (c % 64 / 4 % 2) (c % 64 / 2 % 2) (c % 64 % 2) then ((Tl (c / 64 / 32 % 2) (c / 64 / 16 % 2) (c / 64 / 8 % 2) (c / 64 / 4 % 2) (c / 64 / 2 % 2) (c / 64 % 2) (c % 64 / 32 % 2) (c % 64 / 16 % 2) (c % 64 / 8 % 2) (c % 64 / 4 % 2) (c % 64 / 2 % 2) (c % 64 % 2)).map (fun t => tab5 (c % 64 * 64 + t))).sum else 0)

def step7 (c : ℕ) : Bool := tab7 c ==
  (bif QB (c / 64 / 32 % 2) (c / 64 / 16 % 2) (c / 64 / 8 % 2) (c / 64 / 4 % 2) (c / 64 / 2 % 2) (c / 64 % 2) (c % 64 / 32 % 2) (c % 64 / 16 % 2) (c % 64 / 8 % 2) (c % 64 / 4 % 2) (c % 64 / 2 % 2) (c % 64 % 2) then ((Tl (c / 64 / 32 % 2) (c / 64 / 16 % 2) (c / 64 / 8 % 2) (c / 64 / 4 % 2) (c / 64 / 2 % 2) (c / 64 % 2) (c % 64 / 32 % 2) (c % 64 / 16 % 2) (c % 64 / 8 % 2) (c % 64 / 4 % 2) (c % 64 / 2 % 2) (c % 64 % 2)).map (fun t => tab6 (c % 64 * 64 + t))).sum else 0)

def step8 (c : ℕ) : Bool := tab8 c ==
  (bif QB (c / 64 / 32 % 2) (c / 64 / 16 % 2) (c / 64 / 8 % 2) (c / 64 / 4 % 2) (c / 64 / 2 % 2) (c / 64 % 2) (c % 64 / 32 % 2) (c % 64 / 16 % 2) (c % 64 / 8 % 2) (c % 64 / 4 % 2) (c % 64 / 2 % 2) (c % 64 % 2) then ((Tl (c / 64 / 32 % 2) (c / 64 / 16 % 2) (c / 64 / 8 % 2) (c / 64 / 4 % 2) (c / 64 / 2 % 2) (c / 64 % 2) (c % 64 / 32 % 2) (c % 64 / 16 % 2) (c % 64 / 8 % 2) (c % 64 / 4 % 2) (c % 64 / 2 % 2) (c % 64 % 2)).map (fun t => tab7 (c % 64 * 64 + t))).sum else 0)

/-- The relation on the tables at the pair code c. -/
def relB (c : ℕ) : Bool := (bif QB (c / 64 / 32 % 2) (c / 64 / 16 % 2) (c / 64 / 8 % 2) (c / 64 / 4 % 2) (c / 64 / 2 % 2) (c / 64 % 2) (c % 64 / 32 % 2) (c % 64 / 16 % 2) (c % 64 / 8 % 2) (c % 64 / 4 % 2) (c % 64 / 2 % 2) (c % 64 % 2) then ((Tl (c / 64 / 32 % 2) (c / 64 / 16 % 2) (c / 64 / 8 % 2) (c / 64 / 4 % 2) (c / 64 / 2 % 2) (c / 64 % 2) (c % 64 / 32 % 2) (c % 64 / 16 % 2) (c % 64 / 8 % 2) (c % 64 / 4 % 2) (c % 64 / 2 % 2) (c % 64 % 2)).map (fun t => tab8 ((c % 64) * 64 + t))).sum else 0) + 14 * tab7 c + 14 * tab4 c + 6 * tab2 c == 6 * tab8 c + 14 * tab6 c + 14 * tab3 c + tab1 c

def rowB (c : ℕ) : Bool := step0 c && step1 c && step2 c && step3 c && step4 c && step5 c && step6 c && step7 c && step8 c && relB c

lemma chunk0_ok : (List.range' 0 1024).all rowB = true := by
  decide +kernel

lemma chunk1_ok : (List.range' 1024 1024).all rowB = true := by
  decide +kernel

lemma chunk2_ok : (List.range' 2048 1024).all rowB = true := by
  decide +kernel

lemma chunk3_ok : (List.range' 3072 1024).all rowB = true := by
  decide +kernel

def allB : Bool := (Ts (fun x => Ts (fun y => tab0 (x * 64 + y))) == 72) && (Ts (fun x => Ts (fun y => tab1 (x * 64 + y))) == 93) && (Ts (fun x => Ts (fun y => tab2 (x * 64 + y))) == 218) && (Ts (fun x => Ts (fun y => tab3 (x * 64 + y))) == 471) && (Ts (fun x => Ts (fun y => tab4 (x * 64 + y))) == 932) && (Ts (fun x => Ts (fun y => tab5 (x * 64 + y))) == 1725) && (Ts (fun x => Ts (fun y => tab6 (x * 64 + y))) == 3011) && (Ts (fun x => Ts (fun y => tab7 (x * 64 + y))) == 5014) && (Ts (fun x => Ts (fun y => tab8 (x * 64 + y))) == 8016)

lemma all_ok : allB = true := by
  decide +kernel

lemma all_parts : (Ts (fun x => Ts (fun y => tab0 (x * 64 + y))) == 72) = true ∧ (Ts (fun x => Ts (fun y => tab1 (x * 64 + y))) == 93) = true ∧ (Ts (fun x => Ts (fun y => tab2 (x * 64 + y))) == 218) = true ∧ (Ts (fun x => Ts (fun y => tab3 (x * 64 + y))) == 471) = true ∧ (Ts (fun x => Ts (fun y => tab4 (x * 64 + y))) == 932) = true ∧ (Ts (fun x => Ts (fun y => tab5 (x * 64 + y))) == 1725) = true ∧ (Ts (fun x => Ts (fun y => tab6 (x * 64 + y))) == 3011) = true ∧ (Ts (fun x => Ts (fun y => tab7 (x * 64 + y))) == 5014) = true ∧ (Ts (fun x => Ts (fun y => tab8 (x * 64 + y))) == 8016) = true := by
  have h := all_ok
  unfold allB at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

lemma row_ok (c : ℕ) (hc : c < 4096) : step0 c = true ∧ step1 c = true ∧ step2 c = true ∧ step3 c = true ∧ step4 c = true ∧ step5 c = true ∧ step6 c = true ∧ step7 c = true ∧ step8 c = true ∧ relB c = true := by
  have h : rowB c = true := by
    by_cases h0 : c < 1024
    · exact List.all_eq_true.mp chunk0_ok c (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    by_cases h1 : c < 2048
    · exact List.all_eq_true.mp chunk1_ok c (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    by_cases h2 : c < 3072
    · exact List.all_eq_true.mp chunk2_ok c (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    by_cases h3 : c < 4096
    · exact List.all_eq_true.mp chunk3_ok c (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    omega
  unfold rowB at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

lemma pc_digits (r s : Row) :
    (pc r s / 64 / 32 % 2) = (r 0).val ∧ (pc r s / 64 / 16 % 2) = (r 1).val ∧ (pc r s / 64 / 8 % 2) = (r 2).val ∧ (pc r s / 64 / 4 % 2) = (r 3).val ∧ (pc r s / 64 / 2 % 2) = (r 4).val ∧ (pc r s / 64 % 2) = (r 5).val ∧ (pc r s % 64 / 32 % 2) = (s 0).val ∧ (pc r s % 64 / 16 % 2) = (s 1).val ∧ (pc r s % 64 / 8 % 2) = (s 2).val ∧ (pc r s % 64 / 4 % 2) = (s 3).val ∧ (pc r s % 64 / 2 % 2) = (s 4).val ∧ (pc r s % 64 % 2) = (s 5).val := by
  rw [pc_div, pc_mod]
  exact ⟨dig0 r, dig1 r, dig2 r, dig3 r, dig4 r, dig5 r, dig0 s, dig1 s, dig2 s, dig3 s, dig4 s, dig5 s⟩

lemma W0f (r s : Row) : W 0 r s = t0 r s := by
  rw [W_zero]
  have h := (row_ok (pc r s) (pc_lt r s)).1
  unfold step0 at h
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := pc_digits r s
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11] at h
  rw [Bool.cond_eq_ite] at h
  simp only [Q_iff]
  exact (beq_iff_eq.mp h).symm

lemma W1f (r s : Row) : W 1 r s = t1 r s := by
  rw [W_succ]
  simp only [W0f, t0, pc]
  rw [bridge (fun t => tab0 (code s * 64 + t)) r s, Tn_list]
  have h := (row_ok (pc r s) (pc_lt r s)).2.1
  unfold step1 at h
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := pc_digits r s
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, pc_mod] at h
  rw [Bool.cond_eq_ite] at h
  simp only [Q_iff]
  exact (beq_iff_eq.mp h).symm

lemma W2f (r s : Row) : W 2 r s = t2 r s := by
  rw [W_succ]
  simp only [W1f, t1, pc]
  rw [bridge (fun t => tab1 (code s * 64 + t)) r s, Tn_list]
  have h := (row_ok (pc r s) (pc_lt r s)).2.2.1
  unfold step2 at h
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := pc_digits r s
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, pc_mod] at h
  rw [Bool.cond_eq_ite] at h
  simp only [Q_iff]
  exact (beq_iff_eq.mp h).symm

lemma W3f (r s : Row) : W 3 r s = t3 r s := by
  rw [W_succ]
  simp only [W2f, t2, pc]
  rw [bridge (fun t => tab2 (code s * 64 + t)) r s, Tn_list]
  have h := (row_ok (pc r s) (pc_lt r s)).2.2.2.1
  unfold step3 at h
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := pc_digits r s
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, pc_mod] at h
  rw [Bool.cond_eq_ite] at h
  simp only [Q_iff]
  exact (beq_iff_eq.mp h).symm

lemma W4f (r s : Row) : W 4 r s = t4 r s := by
  rw [W_succ]
  simp only [W3f, t3, pc]
  rw [bridge (fun t => tab3 (code s * 64 + t)) r s, Tn_list]
  have h := (row_ok (pc r s) (pc_lt r s)).2.2.2.2.1
  unfold step4 at h
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := pc_digits r s
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, pc_mod] at h
  rw [Bool.cond_eq_ite] at h
  simp only [Q_iff]
  exact (beq_iff_eq.mp h).symm

lemma W5f (r s : Row) : W 5 r s = t5 r s := by
  rw [W_succ]
  simp only [W4f, t4, pc]
  rw [bridge (fun t => tab4 (code s * 64 + t)) r s, Tn_list]
  have h := (row_ok (pc r s) (pc_lt r s)).2.2.2.2.2.1
  unfold step5 at h
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := pc_digits r s
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, pc_mod] at h
  rw [Bool.cond_eq_ite] at h
  simp only [Q_iff]
  exact (beq_iff_eq.mp h).symm

lemma W6f (r s : Row) : W 6 r s = t6 r s := by
  rw [W_succ]
  simp only [W5f, t5, pc]
  rw [bridge (fun t => tab5 (code s * 64 + t)) r s, Tn_list]
  have h := (row_ok (pc r s) (pc_lt r s)).2.2.2.2.2.2.1
  unfold step6 at h
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := pc_digits r s
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, pc_mod] at h
  rw [Bool.cond_eq_ite] at h
  simp only [Q_iff]
  exact (beq_iff_eq.mp h).symm

lemma W7f (r s : Row) : W 7 r s = t7 r s := by
  rw [W_succ]
  simp only [W6f, t6, pc]
  rw [bridge (fun t => tab6 (code s * 64 + t)) r s, Tn_list]
  have h := (row_ok (pc r s) (pc_lt r s)).2.2.2.2.2.2.2.1
  unfold step7 at h
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := pc_digits r s
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, pc_mod] at h
  rw [Bool.cond_eq_ite] at h
  simp only [Q_iff]
  exact (beq_iff_eq.mp h).symm

lemma W8f (r s : Row) : W 8 r s = t8 r s := by
  rw [W_succ]
  simp only [W7f, t7, pc]
  rw [bridge (fun t => tab7 (code s * 64 + t)) r s, Tn_list]
  have h := (row_ok (pc r s) (pc_lt r s)).2.2.2.2.2.2.2.2.1
  unfold step8 at h
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := pc_digits r s
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, pc_mod] at h
  rw [Bool.cond_eq_ite] at h
  simp only [Q_iff]
  exact (beq_iff_eq.mp h).symm

lemma rel_at (r s : Row) : (if QB (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val (r 5).val (s 0).val (s 1).val (s 2).val (s 3).val (s 4).val (s 5).val = true then ((Tl (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val (r 5).val (s 0).val (s 1).val (s 2).val (s 3).val (s 4).val (s 5).val).map (fun t => tab8 ((code s) * 64 + t))).sum else 0) + 14 * tab7 (pc r s) + 14 * tab4 (pc r s) + 6 * tab2 (pc r s) = 6 * tab8 (pc r s) + 14 * tab6 (pc r s) + 14 * tab3 (pc r s) + tab1 (pc r s) := by
  have h := (row_ok (pc r s) (pc_lt r s)).2.2.2.2.2.2.2.2.2
  unfold relB at h
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := pc_digits r s
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, pc_mod] at h
  simp only [Bool.cond_eq_ite] at h
  exact beq_iff_eq.mp h

lemma W_rec (k : ℕ) : ∀ r s : Row, W (k + 9) r s + 14 * W (k + 7) r s + 14 * W (k + 4) r s + 6 * W (k + 2) r s = 6 * W (k + 8) r s + 14 * W (k + 6) r s + 14 * W (k + 3) r s + W (k + 1) r s := by
  induction k with
  | zero =>
    intro r s
    simp only [Nat.zero_add, W1f, W2f, W3f, W4f, W6f, W7f, W8f, t1, t2, t3, t4, t6, t7, t8]
    rw [W_succ]
    simp only [W8f, t8, pc]
    rw [bridge (fun t => tab8 (code s * 64 + t)) r s, Tn_list]
    simp only [Q_iff]
    exact rel_at r s
  | succ k ih =>
    intro r s
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, show k + 1 + 2 = (k + 2) + 1 from rfl, show k + 1 + 3 = (k + 3) + 1 from rfl, show k + 1 + 4 = (k + 4) + 1 from rfl, show k + 1 + 6 = (k + 6) + 1 from rfl, show k + 1 + 7 = (k + 7) + 1 from rfl, show k + 1 + 8 = (k + 8) + 1 from rfl, show k + 1 + 9 = (k + 9) + 1 from rfl]
    rw [W_succ (k + 1), W_succ (k + 2), W_succ (k + 3), W_succ (k + 4), W_succ (k + 6), W_succ (k + 7), W_succ (k + 8), W_succ (k + 9)]
    split_ifs with hq
    · simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      split_ifs
      · exact ih s t
      · simp
    · simp

lemma cnt_rec (k : ℕ) : cnt (k + 10) + 14 * cnt (k + 8) + 14 * cnt (k + 5) + 6 * cnt (k + 3) = 6 * cnt (k + 9) + 14 * cnt (k + 7) + 14 * cnt (k + 4) + cnt (k + 2) := by
  rw [show k + 2 = (k + 1) + 1 from rfl, show k + 3 = (k + 2) + 1 from rfl, show k + 4 = (k + 3) + 1 from rfl, show k + 5 = (k + 4) + 1 from rfl, show k + 7 = (k + 6) + 1 from rfl, show k + 8 = (k + 7) + 1 from rfl, show k + 9 = (k + 8) + 1 from rfl, show k + 10 = (k + 9) + 1 from rfl]
  simp only [cnt_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_))
  exact W_rec k r s

lemma cnt1 : cnt 1 = 72 := by
  rw [cnt_sum]
  simp only [W0f, t0, pc]
  rw [total2 tab0]
  exact beq_iff_eq.mp all_parts.1

lemma cnt2 : cnt 2 = 93 := by
  rw [cnt_sum]
  simp only [W1f, t1, pc]
  rw [total2 tab1]
  exact beq_iff_eq.mp all_parts.2.1

lemma cnt3 : cnt 3 = 218 := by
  rw [cnt_sum]
  simp only [W2f, t2, pc]
  rw [total2 tab2]
  exact beq_iff_eq.mp all_parts.2.2.1

lemma cnt4 : cnt 4 = 471 := by
  rw [cnt_sum]
  simp only [W3f, t3, pc]
  rw [total2 tab3]
  exact beq_iff_eq.mp all_parts.2.2.2.1

lemma cnt5 : cnt 5 = 932 := by
  rw [cnt_sum]
  simp only [W4f, t4, pc]
  rw [total2 tab4]
  exact beq_iff_eq.mp all_parts.2.2.2.2.1

lemma cnt6 : cnt 6 = 1725 := by
  rw [cnt_sum]
  simp only [W5f, t5, pc]
  rw [total2 tab5]
  exact beq_iff_eq.mp all_parts.2.2.2.2.2.1

lemma cnt7 : cnt 7 = 3011 := by
  rw [cnt_sum]
  simp only [W6f, t6, pc]
  rw [total2 tab6]
  exact beq_iff_eq.mp all_parts.2.2.2.2.2.2.1

lemma cnt8 : cnt 8 = 5014 := by
  rw [cnt_sum]
  simp only [W7f, t7, pc]
  rw [total2 tab7]
  exact beq_iff_eq.mp all_parts.2.2.2.2.2.2.2.1

lemma cnt9 : cnt 9 = 8016 := by
  rw [cnt_sum]
  simp only [W8f, t8, pc]
  rw [total2 tab8]
  exact beq_iff_eq.mp all_parts.2.2.2.2.2.2.2.2

lemma cnt10 : cnt 10 = 12385 := by
  have h := cnt_rec 0
  simp only [Nat.zero_add] at h
  rw [cnt2, cnt3, cnt4, cnt5, cnt7, cnt8, cnt9] at h
  generalize cnt 10 = x at h ⊢
  omega

lemma a_cast (n : ℕ) : (a n : ℚ) = (cnt n : ℚ) := by
  rw [a_eq]

lemma a_rec (k : ℕ) : (a (k + 10) : ℚ) + 14 * (a (k + 8) : ℚ) + 14 * (a (k + 5) : ℚ) + 6 * (a (k + 3) : ℚ) = 6 * (a (k + 9) : ℚ) + 14 * (a (k + 7) : ℚ) + 14 * (a (k + 4) : ℚ) + (a (k + 2) : ℚ) := by
  simp only [a_cast]
  have h : cnt (k + 10) + 14 * cnt (k + 8) + 14 * cnt (k + 5) + 6 * cnt (k + 3) = 6 * cnt (k + 9) + 14 * cnt (k + 7) + 14 * cnt (k + 4) + cnt (k + 2) := by simpa only [Nat.add_assoc, Nat.reduceAdd] using cnt_rec (k + 0)
  have h' : ((cnt (k + 10) : ℕ) : ℚ) + 14 * ((cnt (k + 8) : ℕ) : ℚ) + 14 * ((cnt (k + 5) : ℕ) : ℚ) + 6 * ((cnt (k + 3) : ℕ) : ℚ) = 6 * ((cnt (k + 9) : ℕ) : ℚ) + 14 * ((cnt (k + 7) : ℕ) : ℚ) + 14 * ((cnt (k + 4) : ℕ) : ℚ) + ((cnt (k + 2) : ℕ) : ℚ) := by exact_mod_cast h
  linear_combination h'

lemma a1 : (a 1 : ℚ) = 72 := by
  rw [a_cast, cnt1]
  norm_num

lemma a2 : (a 2 : ℚ) = 93 := by
  rw [a_cast, cnt2]
  norm_num

lemma a3 : (a 3 : ℚ) = 218 := by
  rw [a_cast, cnt3]
  norm_num

lemma a4 : (a 4 : ℚ) = 471 := by
  rw [a_cast, cnt4]
  norm_num

lemma a5 : (a 5 : ℚ) = 932 := by
  rw [a_cast, cnt5]
  norm_num

lemma a6 : (a 6 : ℚ) = 1725 := by
  rw [a_cast, cnt6]
  norm_num

lemma a7 : (a 7 : ℚ) = 3011 := by
  rw [a_cast, cnt7]
  norm_num

lemma a8 : (a 8 : ℚ) = 5014 := by
  rw [a_cast, cnt8]
  norm_num

lemma a9 : (a 9 : ℚ) = 8016 := by
  rw [a_cast, cnt9]
  norm_num

lemma a10 : (a 10 : ℚ) = 12385 := by
  rw [a_cast, cnt10]
  norm_num

/-- The g.f. as stated. -/
theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
    ((1 - X) ^ 7 * (1 + X)) =
      X * (72 - 339 * X + 668 * X ^ 2 - 543 * X ^ 3 - 144 * X ^ 4 + 683 * X ^ 5 - 591 * X ^ 6 +
        232 * X ^ 7 - 36 * X ^ 8) := by
  set A := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) with hA
  have e1 : A * ((1 - X) ^ 7 * (1 + X)) = A - C (6 : ℚ) * (A * X ^ 1) + C (14 : ℚ) * (A * X ^ 2) - C (14 : ℚ) * (A * X ^ 3) + C (14 : ℚ) * (A * X ^ 5) - C (14 : ℚ) * (A * X ^ 6) + C (6 : ℚ) * (A * X ^ 7) - (A * X ^ 8) := by
    rw [show (C (6 : ℚ) : ℚ⟦X⟧) = 6 from map_ofNat C 6, show (C (14 : ℚ) : ℚ⟦X⟧) = 14 from map_ofNat C 14]
    ring
  have e2 : (X * (72 - 339 * X + 668 * X ^ 2 - 543 * X ^ 3 - 144 * X ^ 4 + 683 * X ^ 5 - 591 * X ^ 6 +
        232 * X ^ 7 - 36 * X ^ 8) : ℚ⟦X⟧) = C (72 : ℚ) * X ^ 1 - C (339 : ℚ) * X ^ 2 + C (668 : ℚ) * X ^ 3 - C (543 : ℚ) * X ^ 4 - C (144 : ℚ) * X ^ 5 + C (683 : ℚ) * X ^ 6 - C (591 : ℚ) * X ^ 7 + C (232 : ℚ) * X ^ 8 - C (36 : ℚ) * X ^ 9 := by
    rw [show (C (36 : ℚ) : ℚ⟦X⟧) = 36 from map_ofNat C 36, show (C (72 : ℚ) : ℚ⟦X⟧) = 72 from map_ofNat C 72, show (C (144 : ℚ) : ℚ⟦X⟧) = 144 from map_ofNat C 144, show (C (232 : ℚ) : ℚ⟦X⟧) = 232 from map_ofNat C 232, show (C (339 : ℚ) : ℚ⟦X⟧) = 339 from map_ofNat C 339, show (C (543 : ℚ) : ℚ⟦X⟧) = 543 from map_ofNat C 543, show (C (591 : ℚ) : ℚ⟦X⟧) = 591 from map_ofNat C 591, show (C (668 : ℚ) : ℚ⟦X⟧) = 668 from map_ofNat C 668, show (C (683 : ℚ) : ℚ⟦X⟧) = 683 from map_ofNat C 683]
    ring
  rw [e1, e2]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, coeff_C, hA,
    coeff_mk]
  rcases Nat.lt_or_ge n 10 with hn | hn
  · interval_cases n <;> norm_num only [a1, a2, a3, a4, a5, a6, a7, a8, a9, if_true, if_false]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
    have h' := (show (a (k + 10) : ℚ) + 14 * (a (k + 8) : ℚ) + 14 * (a (k + 5) : ℚ) + 6 * (a (k + 3) : ℚ) = 6 * (a (k + 9) : ℚ) + 14 * (a (k + 7) : ℚ) + 14 * (a (k + 4) : ℚ) + (a (k + 2) : ℚ) by simpa only [Nat.add_assoc, Nat.reduceAdd] using a_rec (k + 0))
    simp only [show k + 10 - 1 = k + 9 by omega, show k + 10 - 2 = k + 8 by omega, show k + 10 - 3 = k + 7 by omega, show k + 10 - 4 = k + 6 by omega, show k + 10 - 5 = k + 5 by omega, show k + 10 - 6 = k + 4 by omega, show k + 10 - 7 = k + 3 by omega, show k + 10 - 8 = k + 2 by omega, show k + 10 - 9 = k + 1 by omega, show ¬ (k + 10 = 0) by omega, show ¬ (k + 9 = 0) by omega, show ¬ (k + 8 = 0) by omega, show ¬ (k + 7 = 0) by omega, show ¬ (k + 6 = 0) by omega, show ¬ (k + 5 = 0) by omega, show ¬ (k + 4 = 0) by omega, show ¬ (k + 3 = 0) by omega, show ¬ (k + 2 = 0) by omega, show ¬ (k + 1 = 0) by omega, show 1 ≤ k + 10 by omega, show 2 ≤ k + 10 by omega, show 3 ≤ k + 10 by omega, show 4 ≤ k + 10 by omega, show 5 ≤ k + 10 by omega, show 6 ≤ k + 10 by omega, show 7 ≤ k + 10 by omega, show 8 ≤ k + 10 by omega, show 9 ≤ k + 10 by omega, show ¬ (k + 10 = 0) by omega, show ¬ (k + 10 = 1) by omega, show ¬ (k + 10 = 2) by omega, show ¬ (k + 10 = 3) by omega, show ¬ (k + 10 = 4) by omega, show ¬ (k + 10 = 5) by omega, show ¬ (k + 10 = 6) by omega, show ¬ (k + 10 = 7) by omega, show ¬ (k + 10 = 8) by omega, show ¬ (k + 10 = 9) by omega, if_true, if_false]
    linear_combination h'

def closed_Q (n : ℕ) : ℚ := if n % 2 = 0 then (11520 + 8028 * n + 5104 * n ^ 2 + 1665 * n ^ 3 + 295 * n ^ 4 + 27 * n ^ 5 + n ^ 6) / 720 else (10800 + 8028 * n + 5104 * n ^ 2 + 1665 * n ^ 3 + 295 * n ^ 4 + 27 * n ^ 5 + n ^ 6) / 720

lemma closed_Q_rec (m : ℕ) (hm : 1 ≤ m) : closed_Q (m + 8) - 6 * closed_Q (m + 7) + 14 * closed_Q (m + 6) - 14 * closed_Q (m + 5) + 14 * closed_Q (m + 3) - 14 * closed_Q (m + 2) + 6 * closed_Q (m + 1) - 1 * closed_Q (m + 0) = 0 := by
  obtain ⟨t, rfl | rfl⟩ : ∃ t, m = 2 * t + 1 ∨ m = 2 * t + 2 := ⟨(m - 1) / 2, by omega⟩
  · unfold closed_Q
    rw [if_neg (show (2 * t + 1 + 8) % 2 ≠ 0 by omega), if_pos (show (2 * t + 1 + 7) % 2 = 0 by omega), if_neg (show (2 * t + 1 + 6) % 2 ≠ 0 by omega), if_pos (show (2 * t + 1 + 5) % 2 = 0 by omega), if_pos (show (2 * t + 1 + 3) % 2 = 0 by omega), if_neg (show (2 * t + 1 + 2) % 2 ≠ 0 by omega), if_pos (show (2 * t + 1 + 1) % 2 = 0 by omega), if_neg (show (2 * t + 1 + 0) % 2 ≠ 0 by omega)]
    push_cast
    ring
  · unfold closed_Q
    rw [if_pos (show (2 * t + 2 + 8) % 2 = 0 by omega), if_neg (show (2 * t + 2 + 7) % 2 ≠ 0 by omega), if_pos (show (2 * t + 2 + 6) % 2 = 0 by omega), if_neg (show (2 * t + 2 + 5) % 2 ≠ 0 by omega), if_neg (show (2 * t + 2 + 3) % 2 ≠ 0 by omega), if_pos (show (2 * t + 2 + 2) % 2 = 0 by omega), if_neg (show (2 * t + 2 + 1) % 2 ≠ 0 by omega), if_pos (show (2 * t + 2 + 0) % 2 = 0 by omega)]
    push_cast
    ring

lemma closed_key (n : ℕ) (hn : 2 ≤ n) : (a n : ℚ) = closed_Q n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 10 with h | h
    · interval_cases n
      · have hk : (a 2 : ℚ) = 93 := by exact_mod_cast a2
        rw [hk]
        unfold closed_Q
        norm_num
      · have hk : (a 3 : ℚ) = 218 := by exact_mod_cast a3
        rw [hk]
        unfold closed_Q
        norm_num
      · have hk : (a 4 : ℚ) = 471 := by exact_mod_cast a4
        rw [hk]
        unfold closed_Q
        norm_num
      · have hk : (a 5 : ℚ) = 932 := by exact_mod_cast a5
        rw [hk]
        unfold closed_Q
        norm_num
      · have hk : (a 6 : ℚ) = 1725 := by exact_mod_cast a6
        rw [hk]
        unfold closed_Q
        norm_num
      · have hk : (a 7 : ℚ) = 3011 := by exact_mod_cast a7
        rw [hk]
        unfold closed_Q
        norm_num
      · have hk : (a 8 : ℚ) = 5014 := by exact_mod_cast a8
        rw [hk]
        unfold closed_Q
        norm_num
      · have hk : (a 9 : ℚ) = 8016 := by exact_mod_cast a9
        rw [hk]
        unfold closed_Q
        norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
      have hR := (show (a (m + 10) : ℚ) + 14 * (a (m + 8) : ℚ) + 14 * (a (m + 5) : ℚ) + 6 * (a (m + 3) : ℚ) = 6 * (a (m + 9) : ℚ) + 14 * (a (m + 7) : ℚ) + 14 * (a (m + 4) : ℚ) + (a (m + 2) : ℚ) by simpa only [Nat.add_assoc, Nat.reduceAdd] using a_rec (m + 0))
      have hR' : (a (m + 10) : ℚ) + 14 * (a (m + 8) : ℚ) + 14 * (a (m + 5) : ℚ) + 6 * (a (m + 3) : ℚ) = 6 * (a (m + 9) : ℚ) + 14 * (a (m + 7) : ℚ) + 14 * (a (m + 4) : ℚ) + (a (m + 2) : ℚ) := by exact_mod_cast hR
      have h1 := ih (m + 9) (by omega) (by omega)
      have h2 := ih (m + 8) (by omega) (by omega)
      have h3 := ih (m + 7) (by omega) (by omega)
      have h4 := ih (m + 6) (by omega) (by omega)
      have h5 := ih (m + 5) (by omega) (by omega)
      have h6 := ih (m + 4) (by omega) (by omega)
      have h7 := ih (m + 3) (by omega) (by omega)
      have h8 := ih (m + 2) (by omega) (by omega)
      have hG := closed_Q_rec (m + 2) (by omega)
      simp only [show m + 2 + 8 = m + 10 from rfl, show m + 2 + 7 = m + 9 from rfl, show m + 2 + 6 = m + 8 from rfl, show m + 2 + 5 = m + 7 from rfl, show m + 2 + 4 = m + 6 from rfl, show m + 2 + 3 = m + 5 from rfl, show m + 2 + 2 = m + 4 from rfl, show m + 2 + 1 = m + 3 from rfl, show m + 2 + 0 = m + 2 from rfl] at hG
      linear_combination hR' + (-(-6 : ℚ)) * h1 + (-(14 : ℚ)) * h2 + (-(-14 : ℚ)) * h3 + (-(14 : ℚ)) * h5 + (-(-14 : ℚ)) * h6 + (-(6 : ℚ)) * h7 + (-(-1 : ℚ)) * h8 + (-1 : ℚ) * hG

theorem closed_even : ∀ n : ℕ, 1 < n → n % 2 = 0 → (a n : ℚ) = (11520 + 8028 * n + 5104 * n ^ 2 + 1665 * n ^ 3 + 295 * n ^ 4 + 27 * n ^ 5 + n ^ 6) / 720 := by
  intro n hn hp
  rw [closed_key n (by omega), closed_Q, if_pos (by omega)]

theorem closed_odd : ∀ n : ℕ, 1 < n → n % 2 = 1 → (a n : ℚ) = (10800 + 8028 * n + 5104 * n ^ 2 + 1665 * n ^ 3 + 295 * n ^ 4 + 27 * n ^ 5 + n ^ 6) / 720 := by
  intro n hn hp
  rw [closed_key n (by omega), closed_Q, if_neg (by omega)]

/-- Controls: the entry's data. -/
theorem controls : a 1 = 72 ∧ a 2 = 93 ∧ a 3 = 218 ∧ a 4 = 471 ∧ a 5 = 932 ∧ a 6 = 1725 ∧ a 7 = 3011 ∧ a 8 = 5014 ∧ a 9 = 8016 ∧ a 10 = 12385 ∧ a 11 = 18572 ∧ a 12 = 27141 ∧ a 13 = 38768 ∧ a 14 = 54273 ∧ a 15 = 74621 ∧ a 16 = 100956 := by
  have v11 : (a 11 : ℚ) = 18572 := by
    have h := a_rec 1
    simp only [Nat.reduceAdd] at h
    rw [a3, a4, a5, a6, a8, a9, a10] at h
    linarith
  have v12 : (a 12 : ℚ) = 27141 := by
    have h := a_rec 2
    simp only [Nat.reduceAdd] at h
    rw [a4, a5, a6, a7, a9, a10, v11] at h
    linarith
  have v13 : (a 13 : ℚ) = 38768 := by
    have h := a_rec 3
    simp only [Nat.reduceAdd] at h
    rw [a5, a6, a7, a8, a10, v11, v12] at h
    linarith
  have v14 : (a 14 : ℚ) = 54273 := by
    have h := a_rec 4
    simp only [Nat.reduceAdd] at h
    rw [a6, a7, a8, a9, v11, v12, v13] at h
    linarith
  have v15 : (a 15 : ℚ) = 74621 := by
    have h := a_rec 5
    simp only [Nat.reduceAdd] at h
    rw [a7, a8, a9, a10, v12, v13, v14] at h
    linarith
  have v16 : (a 16 : ℚ) = 100956 := by
    have h := a_rec 6
    simp only [Nat.reduceAdd] at h
    rw [a8, a9, a10, v11, v13, v14, v15] at h
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast a1
  · exact_mod_cast a2
  · exact_mod_cast a3
  · exact_mod_cast a4
  · exact_mod_cast a5
  · exact_mod_cast a6
  · exact_mod_cast a7
  · exact_mod_cast a8
  · exact_mod_cast a9
  · exact_mod_cast a10
  · exact_mod_cast v11
  · exact_mod_cast v12
  · exact_mod_cast v13
  · exact_mod_cast v14
  · exact_mod_cast v15
  · exact_mod_cast v16

/-- The conjunction stated as `main`. -/
theorem conjecture :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
      ((1 - X) ^ 7 * (1 + X)) =
        X * (72 - 339 * X + 668 * X ^ 2 - 543 * X ^ 3 - 144 * X ^ 4 + 683 * X ^ 5 - 591 * X ^ 6 +
            232 * X ^ 7 - 36 * X ^ 8) ∧
      (∀ n : ℕ, 1 < n → n % 2 = 0 → (a n : ℚ) = (11520 + 8028 * n + 5104 * n ^ 2 + 1665 * n ^ 3 + 295 * n ^ 4 + 27 * n ^ 5 + n ^ 6) / 720) ∧
      (∀ n : ℕ, 1 < n → n % 2 = 1 → (a n : ℚ) = (10800 + 8028 * n + 5104 * n ^ 2 + 1665 * n ^ 3 + 295 * n ^ 4 + 27 * n ^ 5 + n ^ 6) / 720) :=
  ⟨gf, closed_even, closed_odd⟩

end OMA.S_oeis_a206264

theorem OMA.solution : type_of% @OMA.S_oeis_a206264.main :=
  OMA.S_oeis_a206264.conjecture
