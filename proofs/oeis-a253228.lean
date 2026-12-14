import OMAStatements.S_oeis_a253228

namespace OMAUnpack
def u (a : Nat) : List (Nat × Nat) → Nat
  | [] => a
  | (s, 0) :: r => u (Nat.shiftLeft a s) r
  | (s, 1) :: r => u (Nat.lor (Nat.shiftLeft a s) (Nat.sub (Nat.shiftLeft 1 s) 1)) r
  | (s, v) :: r => u (Nat.lor (Nat.shiftLeft a s) v) r
end OMAUnpack

namespace OMA.S_oeis_a253228

open PowerSeries Finset


/-! ## Rows, the conditions on pairs and triples of rows -/

/-- A row. -/
abbrev Row := Fin 6 → Fin 2

/-- The conditions between two consecutive rows r (above) and s (below). -/
def Qpair (r s : Row) : Prop :=
  (∀ j j' j'' : Fin 6, j'.val = j.val + 1 → j''.val = j'.val + 1 → (min ((r j).val : ℤ) ((s j').val : ℤ) - min ((r j').val : ℤ) ((s j).val : ℤ) ≤
          min ((r j').val : ℤ) ((s j'').val : ℤ) - min ((r j'').val : ℤ) ((s j').val : ℤ)))

/-- The conditions on three consecutive rows r, s, t. -/
def Ttrip (r s t : Row) : Prop :=
  (∀ j j' : Fin 6, j'.val = j.val + 1 → (max ((r j).val : ℤ) ((s j').val : ℤ) - max ((r j').val : ℤ) ((s j).val : ℤ) ≤
          max ((s j).val : ℤ) ((t j').val : ℤ) - max ((s j').val : ℤ) ((t j).val : ℤ)))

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
def gH3 (a b c d e f : ℕ) : Bool := Nat.beq (12969015850307630079 >>> (((((a * 2 + b) * 2 + c) * 2 + d) * 2 + e) * 2 + f) % 2) 1

lemma H3_iff : ∀ a b c d e f : Fin 2, ((min (a.val : ℤ) (e.val : ℤ) - min (b.val : ℤ) (d.val : ℤ) ≤
          min (b.val : ℤ) (f.val : ℤ) - min (c.val : ℤ) (e.val : ℤ))) ↔ gH3 a.val b.val c.val d.val e.val f.val = true := by
  decide +kernel

/-- The V2 condition on numbers, as a bit of a mask. -/
def gV2 (a b c d e f : ℕ) : Bool := Nat.beq (18423099089033887499 >>> (((((a * 2 + b) * 2 + c) * 2 + d) * 2 + e) * 2 + f) % 2) 1

lemma V2_iff : ∀ a b c d e f : Fin 2, ((max (a.val : ℤ) (d.val : ℤ) - max (b.val : ℤ) (c.val : ℤ) ≤
          max (c.val : ℤ) (f.val : ℤ) - max (d.val : ℤ) (e.val : ℤ))) ↔ gV2 a.val b.val c.val d.val e.val f.val = true := by
  decide +kernel

lemma Qpair_explicit (r s : Row) : Qpair r s ↔ ((min ((r 0).val : ℤ) ((s 1).val : ℤ) - min ((r 1).val : ℤ) ((s 0).val : ℤ) ≤
          min ((r 1).val : ℤ) ((s 2).val : ℤ) - min ((r 2).val : ℤ) ((s 1).val : ℤ))) ∧ ((min ((r 1).val : ℤ) ((s 2).val : ℤ) - min ((r 2).val : ℤ) ((s 1).val : ℤ) ≤
          min ((r 2).val : ℤ) ((s 3).val : ℤ) - min ((r 3).val : ℤ) ((s 2).val : ℤ))) ∧ ((min ((r 2).val : ℤ) ((s 3).val : ℤ) - min ((r 3).val : ℤ) ((s 2).val : ℤ) ≤
          min ((r 3).val : ℤ) ((s 4).val : ℤ) - min ((r 4).val : ℤ) ((s 3).val : ℤ))) ∧ ((min ((r 3).val : ℤ) ((s 4).val : ℤ) - min ((r 4).val : ℤ) ((s 3).val : ℤ) ≤
          min ((r 4).val : ℤ) ((s 5).val : ℤ) - min ((r 5).val : ℤ) ((s 4).val : ℤ))) := by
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

lemma Ttrip_explicit (r s t : Row) : Ttrip r s t ↔ ((max ((r 0).val : ℤ) ((s 1).val : ℤ) - max ((r 1).val : ℤ) ((s 0).val : ℤ) ≤
          max ((s 0).val : ℤ) ((t 1).val : ℤ) - max ((s 1).val : ℤ) ((t 0).val : ℤ))) ∧ ((max ((r 1).val : ℤ) ((s 2).val : ℤ) - max ((r 2).val : ℤ) ((s 1).val : ℤ) ≤
          max ((s 1).val : ℤ) ((t 2).val : ℤ) - max ((s 2).val : ℤ) ((t 1).val : ℤ))) ∧ ((max ((r 2).val : ℤ) ((s 3).val : ℤ) - max ((r 3).val : ℤ) ((s 2).val : ℤ) ≤
          max ((s 2).val : ℤ) ((t 3).val : ℤ) - max ((s 3).val : ℤ) ((t 2).val : ℤ))) ∧ ((max ((r 3).val : ℤ) ((s 4).val : ℤ) - max ((r 4).val : ℤ) ((s 3).val : ℤ) ≤
          max ((s 3).val : ℤ) ((t 4).val : ℤ) - max ((s 4).val : ℤ) ((t 3).val : ℤ))) ∧ ((max ((r 4).val : ℤ) ((s 5).val : ℤ) - max ((r 5).val : ℤ) ((s 4).val : ℤ) ≤
          max ((s 4).val : ℤ) ((t 5).val : ℤ) - max ((s 5).val : ℤ) ((t 4).val : ℤ))) := by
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
def L0 : ℕ := 0x8000000300000003c000000b0000000b300000030000000330000003000000030b00000b0000000b0f00000f0000000f03000003000000030f00000f0000000f008300830000008300cb00cb000000cb00330033000000330033003300000033000b000b0000000b000f000f0000000f003300330000003300ff00ff000000ff00008003000080030000c00b0000c00b0000300300003003000030030000300300000b0b00000b0b00000f0f00000f0f000003030000030300000f0f00000f0f0000008300000083000000cb000000cb0000003300000033000000330000003300000b0b00000b0b00000f0f00000f0f00003333000033330000ffff0000ffff8003000380000003c00b000bc000000b300300033000000330030003300000030b0b000b0b00000b0f0f000f0f00000f03030003030000030f0f000f0f00000f008300830083008300cb00cb00cb00cb00330033003300330033003300330033000b000b000b000b000f000f000f000f003300330033003300ff00ff00ff00ff00008003000080030000c00b0000c00b0000300300003003000030030000300300000b0b00000b0b00000f0f00000f0f000003030000030300000f0f00000f0f008300830083008300cb00cb00cb00cb003300330033003300330033003300330b0b0b0b0b0b0b0b0f0f0f0f0f0f0f0f3333333333333333ffffffffffffffff

def tab0 (c : ℕ) : ℕ := L0 / 2 ^ (1 * c) % 2 ^ 1

def t0 (r s : Row) : ℕ := tab0 (pc r s)

/-- W(1, r, s) for every pair, packed: base 2^5 digit number pc r s. -/
def L1 : ℕ := (_root_.OMAUnpack.u 0 [(8,0x28),(152,0x4a),(168,0x272a),(152,0x10002),(180,0x800100066),(140,4),(180,0x200006),(140,2),(200,0x10000018069),(120,0x46),(200,0x230000019803),(120,2),(159,0),(1,1),(40,0x6c),(120,4),(160,2),(40,9),(120,2),(159,0),(1,1),(80,0x180000006c),(80,0x48),(160,0x24),(80,0x1980018003),(80,0x10002),(160,0x8001),(80,0x6600006),(80,4),(160,2),(80,0x600003),(80,2),(159,0),(1,1),(80,0x180d2),(80,0x46),(160,0x23),(80,0x19806),(80,2),(159,0),(1,1),(80,0x72),(80,4),(160,2),(80,12),(80,2),(159,0),(1,1),(83,0),(1,1),(76,0x4a),(160,0x25),(88,0x11),(72,0x10002),(160,0x8001),(100,0x44),(60,4),(160,2),(100,4),(60,2),(159,0),(1,1),(120,0x10046),(40,0x46),(160,0x23),(120,0x11002),(40,2),(159,0),(1,1),(120,0x48),(40,4),(160,2),(120,6),(40,2),(159,0),(1,1),(156,0x100000009),(164,0x24),(160,0x1100020004),(160,0x8001),(160,0x4400008),(160,2),(160,0x400004),(159,0),(1,1),(160,0x100d2),(160,0x23),(160,0x11006),(159,0),(1,1),(156,5),(164,2),(160,10),(168,0x128),(72,0x6c),(84,0x4a2),(164,0x4c2a),(72,0x18003),(92,0x1000221c),(168,0x1000200066),(60,6),(100,0x400066),(160,0x400006),(60,3),(100,0x200006),(180,0x20000018069),(40,0x69),(120,0x460000018069),(160,0x460000019803),(40,3),(120,0x20000019803),(120,2),(40,0x6c),(40,6),(80,4),(40,0x6c),(120,4),(40,9),(40,3),(80,2),(40,9),(120,2),(80,0x180000006c),(80,0x48),(80,0x1000000048),(80,0x48),(80,0x1980018003),(80,0x10002),(80,0x1100010002),(80,0x10002),(80,0x6600006),(80,4),(80,0x4400004),(80,4),(80,0x600003),(80,2),(80,0x400002),(80,2),(80,0x180d2),(80,0x46),(80,0x1008c),(80,0x46),(80,0x19806),(80,2),(80,0x11004),(80,2),(80,0x72),(80,4),(80,0x4c),(80,4),(80,12),(80,2),(80,8),(80,2),(83,0),(1,1),(76,0x4a),(88,8),(72,0x6f),(88,0x11),(72,0x10002),(92,0x88),(68,0x18003),(100,0x44),(60,4),(100,0x22),(60,6),(100,4),(60,2),(100,2),(60,3),(120,0x10046),(40,0x46),(120,0x8023),(40,0x69),(120,0x11002),(40,2),(120,0x8801),(40,3),(120,0x48),(40,4),(120,0x24),(40,6),(120,6),(40,2),(120,3),(40,3),(80,0x180000006c),(76,0x100000009),(160,0x80000009),(84,0x1980018003),(80,0x1100020004),(160,0x880020004),(80,0x6600006),(80,0x4400008),(160,0x2200008),(80,0x600003),(80,0x400004),(240,0x200004000001806900000180d2),(80,0x100d2),(240,0x80af00000198030000019806),(80,0x11006),(200,0x8805000660006c),(40,0x72),(76,5),(204,0x2c2a00600009),(40,12),(80,10),(160,7)])

def tab1 (c : ℕ) : ℕ := L1 / 2 ^ (5 * c) % 2 ^ 5

def t1 (r s : Row) : ℕ := tab1 (pc r s)

/-- W(2, r, s) for every pair, packed: base 2^5 digit number pc r s. -/
def L2 : ℕ := (_root_.OMAUnpack.u 0 [(8,0xc8),(152,0x4b),(172,0x2cccc),(131,0),(1,1),(196,0x800000069),(320,9),(340,0x1806c),(312,0x1a4),(328,0x6c),(320,12),(360,0x180000006f),(308,0x1a40018),(312,0x66),(320,6),(340,0x1806f),(312,0x1a4),(328,0x6f),(320,15),(323,0),(1,1),(76,0x4b),(252,0x118),(51,0),(1,1),(276,0x44),(320,4),(340,0x10046),(312,0x118),(328,0x46),(320,6),(360,0x100000004b),(304,0x118001),(316,0x44),(320,4),(340,0x1004b),(312,0x118),(328,0x4b),(320,11),(168,0xc8),(72,0x6f),(84,0x4bc),(168,0x76ccc),(56,0x18),(104,0x10000c78),(168,0x1800000069),(160,0xcf),(160,9),(160,15),(180,0x1806c),(160,0x300d5),(152,0x1a4),(160,0x348),(168,0x6c),(160,0xd5),(160,12),(160,0x15),(200,0x180000006f),(160,0x28000000b4),(148,0x1a40018),(160,0x2bc0028),(152,0x66),(160,0xaa),(160,6),(160,10),(180,0x1806f),(160,0x280b4),(152,0x1a4),(160,0x2bc),(168,0x6f),(160,0xb4),(160,15),(160,0x14),(163,0),(1,1),(76,0x4b),(88,8),(72,0x98),(92,0x118),(51,0),(1,1),(108,0x8c),(52,2),(116,0x44),(160,0x22),(160,4),(160,2),(180,0x10046),(160,0x8023),(152,0x118),(160,0x8c),(168,0x46),(160,0x23),(160,6),(160,3),(120,0x180000006f),(80,0x100000004b),(160,0x800000095),(68,0x1a40018),(76,0x118001),(160,0x8c002),(76,0x66),(80,0x44),(160,0x22),(80,6),(80,4),(160,2),(100,0x1806c000001806f),(80,0x1004b),(232,0x8092000001a400000001a4),(80,0x118),(208,0x8c00000690006c),(40,0x6f),(80,0x4b),(200,0x34ccc090000c),(40,15),(80,11),(160,12)])

def tab2 (c : ℕ) : ℕ := L2 / 2 ^ (5 * c) % 2 ^ 5

def t2 (r s : Row) : ℕ := tab2 (pc r s)

/-- W(3, r, s) for every pair, packed: base 2^7 digit number pc r s. -/
def L3 : ℕ := (_root_.OMAUnpack.u 0 [(8,0x66),(216,0x10b),(240,0xa566bc),(188,4),(224,2),(48,0x189),(448,9),(476,0x60018c),(432,0x63),(464,0x18c),(448,12),(456,6),(48,0x18f),(428,0x63000006),(440,0x186),(448,6),(476,0x60018f),(432,0x63),(464,0x18f),(448,15),(456,4),(104,0x10b),(348,0x42),(80,4),(384,0x104),(448,4),(476,0x400106),(432,0x42),(464,0x106),(448,6),(456,4),(48,0x10b),(428,0x42000004),(440,0x104),(448,4),(476,0x40010b),(432,0x42),(464,0x10b),(448,11),(232,0x66),(104,0x18f),(120,0x10b86),(232,0x1b066bc),(76,6),(148,0x4000008794),(188,6),(48,0x189),(224,0x498),(224,9),(224,0x18),(252,0x60018c),(224,0x12004a1),(208,0x63),(224,0x129),(240,0x18c),(224,0x4a1),(224,12),(224,0x21),(232,6),(48,0x18f),(171,0),(1,1),(52,0x423),(204,0x63000006),(220,0x10800001),(220,0x186),(220,0x41),(228,6),(219,0),(1,1),(256,0x60018f),(224,0x1000423),(208,0x63),(224,0x108),(240,0x18f),(224,0x423),(224,15),(224,0x23),(232,4),(104,0x10b),(120,2),(104,0x234),(124,0x42),(80,4),(144,0x21),(80,8),(160,0x104),(224,0x82),(224,4),(224,2),(252,0x400106),(224,0x200083),(208,0x42),(224,0x21),(240,0x106),(224,0x83),(224,6),(224,3),(120,6),(48,0x18f),(64,4),(48,0x10b),(176,2),(48,0x231),(92,0x63000006),(112,0x42000004),(224,0x21000008),(104,0x186),(112,0x104),(224,0x82),(112,6),(112,4),(224,2),(84,0x60018c),(56,0x60018f),(112,0x40010b),(224,0x20022e),(40,0x63),(56,0x63),(112,0x42),(224,0x21),(72,0x189000018c),(56,0x18f),(112,0x10b),(280,0xb866bc009000000c),(56,15),(112,11),(224,0x25)])

def tab3 (c : ℕ) : ℕ := L3 / 2 ^ (7 * c) % 2 ^ 7

def t3 (r s : Row) : ℕ := tab3 (pc r s)

/-- W(4, r, s) for every pair, packed: base 2^9 digit number pc r s. -/
def L4 : ℕ := (_root_.OMAUnpack.u 0 [(8,0x33),(280,0x40b),(308,0x25833194),(239,0),(1,1),(292,8),(60,0x609),(576,9),(612,0x1800060c),(560,0x183c),(592,0x60c),(576,12),(588,0x18),(60,0x60f),(552,0x183c0000018),(564,0x606),(576,6),(612,0x1800060f),(560,0x183c),(592,0x60f),(576,15),(583,0),(1,1),(136,0x40b),(452,0x1028),(95,0),(1,1),(496,0x404),(576,4),(612,0x10000406),(560,0x1028),(592,0x406),(576,6),(583,0),(1,1),(64,0x40b),(548,0x1028000001),(568,0x404),(576,4),(612,0x1000040b),(560,0x1028),(592,0x40b),(576,11),(296,0x33),(136,0x60f),(152,0x40b44),(300,0x66333194),(100,0x18),(188,0x1000000044434),(244,0x18),(60,0x609),(288,0x1821),(288,9),(288,0x21),(324,0x1800060c),(288,0x6000182d),(272,0x183c),(284,0x60f),(308,0x60c),(288,0x182d),(288,12),(288,0x2d),(300,0x18),(60,0x60f),(228,0x58),(60,0x1632),(264,0x183c0000018),(288,0x58dc0000058),(276,0x606),(288,0x1616),(288,6),(288,0x16),(324,0x1800060f),(288,0x58001632),(272,0x183c),(288,0x58dc),(304,0x60f),(288,0x1632),(288,15),(288,0x32),(295,0),(1,1),(136,0x40b),(156,8),(132,0x867),(164,0x1028),(95,0),(1,1),(192,0x814),(96,2),(208,0x404),(288,0x202),(288,4),(288,2),(324,0x10000406),(288,0x8000203),(272,0x1028),(288,0x814),(304,0x406),(288,0x203),(288,6),(288,3),(156,0x18),(60,0x60f),(79,0),(1,1),(64,0x40b),(228,8),(60,0x864),(120,0x183c0000018),(140,0x1028000001),(288,0x814000002),(136,0x606),(144,0x404),(288,0x202),(144,6),(144,4),(288,2),(108,0x1800060c),(72,0x1800060f),(144,0x1000040b),(288,0x8000861),(56,0x183c),(72,0x183c),(144,0x1028),(288,0x814),(88,0x60900000060c),(72,0x60f),(144,0x40b),(324,0x287331940009),(36,12),(72,15),(144,11),(288,0x58)])

def tab4 (c : ℕ) : ℕ := L4 / 2 ^ (9 * c) % 2 ^ 9

def t4 (r s : Row) : ℕ := tab4 (pc r s)

/-- W(5, r, s) for every pair, packed: base 2^10 digit number pc r s. -/
def L5 : ℕ := (_root_.OMAUnpack.u 0 [(8,0x33),(312,0x80b),(340,0x4be330ce),(272,8),(320,4),(68,0xc09),(640,9),(680,0xc0000c0c),(620,0xc12),(660,0xc0c),(640,12),(652,12),(68,0xc0f),(612,0xc120000000c),(628,0xc06),(640,6),(680,0xc0000c0f),(620,0xc12),(660,0xc0f),(640,15),(652,8),(148,0x80b),(500,0x80c),(112,8),(548,0x804),(640,4),(680,0x80000806),(620,0x80c),(660,0x806),(640,6),(652,8),(68,0x80b),(612,0x80c00000008),(628,0x804),(640,4),(680,0x8000080b),(620,0x80c),(660,0x80b),(640,11),(328,0x33),(152,0xc0f),(164,0x80b4),(336,0xcc9330ce),(112,12),(208,0x8000000040263),(272,12),(68,0xc09),(320,0x3c2a),(320,9),(320,0x2a),(360,0xc0000c0c),(320,0x3c0003c39),(300,0xc12),(320,0x3c5a),(340,0xc0c),(320,0x3c39),(320,12),(320,0x39),(332,12),(68,0xc0f),(252,0x38),(68,0x3841),(292,0xc120000000c),(320,0x385400000038),(308,0xc06),(320,0x381c),(320,6),(320,0x1c),(360,0xc0000c0f),(320,0x380003841),(300,0xc12),(320,0x3854),(340,0xc0f),(320,0x3841),(320,15),(320,0x41),(332,8),(148,0x80b),(172,4),(148,0x10cd),(180,0x80c),(112,8),(208,0x406),(107,0),(1,1),(232,0x804),(320,0x402),(320,4),(320,2),(360,0x80000806),(320,0x40000403),(300,0x80c),(320,0x406),(340,0x806),(320,0x403),(320,6),(320,3),(172,12),(68,0xc0f),(92,8),(68,0x80b),(252,4),(68,0x10ca),(132,0xc120000000c),(160,0x80c00000008),(316,0x4060000001),(152,0xc06),(160,0x804),(320,0x402),(160,6),(160,4),(320,2),(120,0xc0000c0c),(80,0xc0000c0f),(160,0x8000080b),(320,0x400010c7),(60,0xc12),(80,0xc12),(160,0x80c),(320,0x406),(100,0xc090000000c0c),(80,0xc0f),(160,0x80b),(360,0x523330ce00009),(40,12),(80,15),(160,11),(320,0xbe)])

def tab5 (c : ℕ) : ℕ := L5 / 2 ^ (10 * c) % 2 ^ 10

def t5 (r s : Row) : ℕ := tab5 (pc r s)

/-- W(6, r, s) for every pair, packed: base 2^11 digit number pc r s. -/
def L6 : ℕ := (_root_.OMAUnpack.u 0 [(8,0x33),(344,0x100b),(376,0x98a330674),(296,4),(352,2),(76,0x1809),(704,9),(748,0x60000180c),(684,0x6054),(724,0x180c),(704,12),(716,6),(76,0x180f),(672,0x605400000006),(692,0x1806),(704,6),(748,0x60000180f),(684,0x6054),(724,0x180f),(704,15),(716,4),(164,0x100b),(552,0x4038),(120,4),(604,0x1004),(704,4),(748,0x400001006),(684,0x4038),(724,0x1006),(704,6),(716,4),(76,0x100b),(672,0x403800000004),(692,0x1004),(704,4),(748,0x40000100b),(684,0x4038),(724,0x100b),(704,11),(360,0x33),(168,0x180f),(188,0x100b3bc),(364,0x1995330674),(120,6),(176,4),(48,0x3bd4),(304,6),(76,0x1809),(352,0x9033),(352,9),(352,0x33),(396,0x60000180c),(352,0x2400009045),(332,0x6054),(352,0x241f8),(372,0x180c),(352,0x9045),(352,12),(352,0x45),(364,6),(76,0x180f),(276,0x22),(72,0x885),(324,0x605400000006),(352,0x221dc00000022),(340,0x1806),(352,0x8822),(352,6),(352,0x22),(396,0x60000180f),(348,0x220000885),(336,0x6054),(352,0x221dc),(372,0x180f),(348,0x885),(356,15),(348,5),(368,4),(164,0x100b),(188,2),(164,0x2199),(200,0x4038),(120,4),(232,0x201c),(120,8),(252,0x1004),(352,0x802),(352,4),(352,2),(396,0x400001006),(352,0x200000803),(332,0x4038),(352,0x201c),(372,0x1006),(352,0x803),(352,6),(352,3),(188,6),(76,0x180f),(100,4),(76,0x100b),(276,2),(76,0x2196),(144,0x605400000006),(176,0x403800000004),(352,0x201c00000008),(164,0x1806),(176,0x1004),(352,0x802),(176,6),(176,4),(352,2),(132,0x60000180c),(88,0x60000180f),(176,0x40000100b),(352,0x200002193),(68,0x6054),(88,0x6054),(176,0x4038),(352,0x201c),(108,0x18090000000180c),(88,0x180f),(176,0x100b),(396,0xa5833067400009),(44,12),(88,15),(176,11),(352,0x18a)])

def tab6 (c : ℕ) : ℕ := L6 / 2 ^ (11 * c) % 2 ^ 11

def t6 (r s : Row) : ℕ := tab6 (pc r s)

/-- W(7, r, s) for every pair, packed: base 2^12 digit number pc r s. -/
def L7 : ℕ := (_root_.OMAUnpack.u 0 [(8,0x33),(376,0x200b),(408,0x1322330338),(324,2),(383,0),(1,1),(84,0x3009),(768,9),(816,0x300000300c),(744,0x3018),(792,0x300c),(768,12),(780,3),(84,0x300f),(696,0x3018),(36,3),(756,0x3006),(768,6),(816,0x300000300f),(744,0x3018),(792,0x300f),(768,15),(780,2),(180,0x200b),(596,0x201),(136,2),(660,0x2004),(768,4),(816,0x2000002006),(740,0x201),(796,0x2006),(768,6),(780,2),(84,0x200b),(692,0x201),(40,2),(756,0x2004),(768,4),(816,0x200000200b),(740,0x201),(796,0x200b),(768,11),(392,0x33),(184,0x300f),(204,0x200b388),(396,0x332d330338),(132,3),(192,2),(60,0x388a16),(324,3),(84,0x3009),(384,0x1503c),(384,9),(384,0x3c),(432,0x300000300c),(384,0x15000015051),(360,0x3018),(384,0x150a8),(408,0x300c),(384,0x15051),(384,12),(384,0x51),(396,3),(84,0x300f),(300,0x14),(84,0x1405f),(312,0x3018),(36,3),(344,0x140a),(40,0x14),(372,0x3006),(384,0x14028),(384,6),(384,0x28),(432,0x300000300f),(384,0x1400001405f),(360,0x3018),(380,0x140a),(412,0x300f),(384,0x1405f),(384,15),(384,0x5f),(396,2),(180,0x200b),(203,0),(1,1),(180,0x4331),(212,0x201),(136,2),(252,0x1008),(132,4),(276,0x2004),(384,0x1002),(384,4),(384,2),(432,0x2000002006),(384,0x1000001003),(356,0x201),(388,0x1008),(408,0x2006),(384,0x1003),(384,6),(384,3),(204,3),(84,0x300f),(108,2),(84,0x200b),(299,0),(1,1),(84,0x432e),(120,0x3018),(36,3),(152,0x201),(40,2),(348,0x1008),(36,4),(180,0x3006),(192,0x2004),(384,0x1002),(192,6),(192,4),(384,2),(144,0x300000300c),(96,0x300000300f),(192,0x200000200b),(384,0x100000432b),(72,0x3018),(96,0x3018),(188,0x201),(388,0x1008),(72,0x3009),(48,0x300c),(96,0x300f),(192,0x200b),(432,0x14bf330338000009),(48,12),(96,15),(192,11),(384,0x322)])

def tab7 (c : ℕ) : ℕ := L7 / 2 ^ (12 * c) % 2 ^ 12

def t7 (r s : Row) : ℕ := tab7 (pc r s)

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

/-- The relation on the tables at the pair code c. -/
def relB (c : ℕ) : Bool := (bif QB (c / 64 / 32 % 2) (c / 64 / 16 % 2) (c / 64 / 8 % 2) (c / 64 / 4 % 2) (c / 64 / 2 % 2) (c / 64 % 2) (c % 64 / 32 % 2) (c % 64 / 16 % 2) (c % 64 / 8 % 2) (c % 64 / 4 % 2) (c % 64 / 2 % 2) (c % 64 % 2) then ((Tl (c / 64 / 32 % 2) (c / 64 / 16 % 2) (c / 64 / 8 % 2) (c / 64 / 4 % 2) (c / 64 / 2 % 2) (c / 64 % 2) (c % 64 / 32 % 2) (c % 64 / 16 % 2) (c % 64 / 8 % 2) (c % 64 / 4 % 2) (c % 64 / 2 % 2) (c % 64 % 2)).map (fun t => tab7 ((c % 64) * 64 + t))).sum else 0) + 9 * tab6 c + 2 * tab4 c == 5 * tab7 c + 7 * tab5 c

def rowB (c : ℕ) : Bool := step0 c && step1 c && step2 c && step3 c && step4 c && step5 c && step6 c && step7 c && relB c

lemma chunk0_ok : (List.range' 0 512).all rowB = true := by
  decide +kernel

lemma chunk1_ok : (List.range' 512 512).all rowB = true := by
  decide +kernel

lemma chunk2_ok : (List.range' 1024 512).all rowB = true := by
  decide +kernel

lemma chunk3_ok : (List.range' 1536 512).all rowB = true := by
  decide +kernel

lemma chunk4_ok : (List.range' 2048 512).all rowB = true := by
  decide +kernel

lemma chunk5_ok : (List.range' 2560 512).all rowB = true := by
  decide +kernel

lemma chunk6_ok : (List.range' 3072 512).all rowB = true := by
  decide +kernel

lemma chunk7_ok : (List.range' 3584 512).all rowB = true := by
  decide +kernel

def allB : Bool := (Ts (fun x => Ts (fun y => tab0 (x * 64 + y))) == 907) && (Ts (fun x => Ts (fun y => tab1 (x * 64 + y))) == 1775) && (Ts (fun x => Ts (fun y => tab2 (x * 64 + y))) == 1709) && (Ts (fun x => Ts (fun y => tab3 (x * 64 + y))) == 2543) && (Ts (fun x => Ts (fun y => tab4 (x * 64 + y))) == 3936) && (Ts (fun x => Ts (fun y => tab5 (x * 64 + y))) == 6414) && (Ts (fun x => Ts (fun y => tab6 (x * 64 + y))) == 11022) && (Ts (fun x => Ts (fun y => tab7 (x * 64 + y))) == 19851)

lemma all_ok : allB = true := by
  decide +kernel

lemma all_parts : (Ts (fun x => Ts (fun y => tab0 (x * 64 + y))) == 907) = true ∧ (Ts (fun x => Ts (fun y => tab1 (x * 64 + y))) == 1775) = true ∧ (Ts (fun x => Ts (fun y => tab2 (x * 64 + y))) == 1709) = true ∧ (Ts (fun x => Ts (fun y => tab3 (x * 64 + y))) == 2543) = true ∧ (Ts (fun x => Ts (fun y => tab4 (x * 64 + y))) == 3936) = true ∧ (Ts (fun x => Ts (fun y => tab5 (x * 64 + y))) == 6414) = true ∧ (Ts (fun x => Ts (fun y => tab6 (x * 64 + y))) == 11022) = true ∧ (Ts (fun x => Ts (fun y => tab7 (x * 64 + y))) == 19851) = true := by
  have h := all_ok
  unfold allB at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

lemma row_ok (c : ℕ) (hc : c < 4096) : step0 c = true ∧ step1 c = true ∧ step2 c = true ∧ step3 c = true ∧ step4 c = true ∧ step5 c = true ∧ step6 c = true ∧ step7 c = true ∧ relB c = true := by
  have h : rowB c = true := by
    by_cases h0 : c < 512
    · exact List.all_eq_true.mp chunk0_ok c (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    by_cases h1 : c < 1024
    · exact List.all_eq_true.mp chunk1_ok c (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    by_cases h2 : c < 1536
    · exact List.all_eq_true.mp chunk2_ok c (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    by_cases h3 : c < 2048
    · exact List.all_eq_true.mp chunk3_ok c (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    by_cases h4 : c < 2560
    · exact List.all_eq_true.mp chunk4_ok c (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    by_cases h5 : c < 3072
    · exact List.all_eq_true.mp chunk5_ok c (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    by_cases h6 : c < 3584
    · exact List.all_eq_true.mp chunk6_ok c (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    by_cases h7 : c < 4096
    · exact List.all_eq_true.mp chunk7_ok c (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    omega
  unfold rowB at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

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

lemma rel_at (r s : Row) : (if QB (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val (r 5).val (s 0).val (s 1).val (s 2).val (s 3).val (s 4).val (s 5).val = true then ((Tl (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val (r 5).val (s 0).val (s 1).val (s 2).val (s 3).val (s 4).val (s 5).val).map (fun t => tab7 ((code s) * 64 + t))).sum else 0) + 9 * tab6 (pc r s) + 2 * tab4 (pc r s) = 5 * tab7 (pc r s) + 7 * tab5 (pc r s) := by
  have h := (row_ok (pc r s) (pc_lt r s)).2.2.2.2.2.2.2.2
  unfold relB at h
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := pc_digits r s
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, pc_mod] at h
  simp only [Bool.cond_eq_ite] at h
  exact beq_iff_eq.mp h

lemma W_rec (k : ℕ) : ∀ r s : Row, W (k + 8) r s + 9 * W (k + 6) r s + 2 * W (k + 4) r s = 5 * W (k + 7) r s + 7 * W (k + 5) r s := by
  induction k with
  | zero =>
    intro r s
    simp only [Nat.zero_add, W4f, W5f, W6f, W7f, t4, t5, t6, t7]
    rw [W_succ]
    simp only [W7f, t7, pc]
    rw [bridge (fun t => tab7 (code s * 64 + t)) r s, Tn_list]
    simp only [Q_iff]
    exact rel_at r s
  | succ k ih =>
    intro r s
    rw [show k + 1 + 4 = (k + 4) + 1 from rfl, show k + 1 + 5 = (k + 5) + 1 from rfl, show k + 1 + 6 = (k + 6) + 1 from rfl, show k + 1 + 7 = (k + 7) + 1 from rfl, show k + 1 + 8 = (k + 8) + 1 from rfl]
    rw [W_succ (k + 4), W_succ (k + 5), W_succ (k + 6), W_succ (k + 7), W_succ (k + 8)]
    split_ifs with hq
    · simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      split_ifs
      · exact ih s t
      · simp
    · simp

lemma cnt_rec (k : ℕ) : cnt (k + 9) + 9 * cnt (k + 7) + 2 * cnt (k + 5) = 5 * cnt (k + 8) + 7 * cnt (k + 6) := by
  rw [show k + 5 = (k + 4) + 1 from rfl, show k + 6 = (k + 5) + 1 from rfl, show k + 7 = (k + 6) + 1 from rfl, show k + 8 = (k + 7) + 1 from rfl, show k + 9 = (k + 8) + 1 from rfl]
  simp only [cnt_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_))
  exact W_rec k r s

lemma cnt1 : cnt 1 = 907 := by
  rw [cnt_sum]
  simp only [W0f, t0, pc]
  rw [total2 tab0]
  exact beq_iff_eq.mp all_parts.1

lemma cnt2 : cnt 2 = 1775 := by
  rw [cnt_sum]
  simp only [W1f, t1, pc]
  rw [total2 tab1]
  exact beq_iff_eq.mp all_parts.2.1

lemma cnt3 : cnt 3 = 1709 := by
  rw [cnt_sum]
  simp only [W2f, t2, pc]
  rw [total2 tab2]
  exact beq_iff_eq.mp all_parts.2.2.1

lemma cnt4 : cnt 4 = 2543 := by
  rw [cnt_sum]
  simp only [W3f, t3, pc]
  rw [total2 tab3]
  exact beq_iff_eq.mp all_parts.2.2.2.1

lemma cnt5 : cnt 5 = 3936 := by
  rw [cnt_sum]
  simp only [W4f, t4, pc]
  rw [total2 tab4]
  exact beq_iff_eq.mp all_parts.2.2.2.2.1

lemma cnt6 : cnt 6 = 6414 := by
  rw [cnt_sum]
  simp only [W5f, t5, pc]
  rw [total2 tab5]
  exact beq_iff_eq.mp all_parts.2.2.2.2.2.1

lemma cnt7 : cnt 7 = 11022 := by
  rw [cnt_sum]
  simp only [W6f, t6, pc]
  rw [total2 tab6]
  exact beq_iff_eq.mp all_parts.2.2.2.2.2.2.1

lemma cnt8 : cnt 8 = 19851 := by
  rw [cnt_sum]
  simp only [W7f, t7, pc]
  rw [total2 tab7]
  exact beq_iff_eq.mp all_parts.2.2.2.2.2.2.2

lemma cnt9 : cnt 9 = 37083 := by
  have h := cnt_rec 0
  simp only [Nat.zero_add] at h
  rw [cnt5, cnt6, cnt7, cnt8] at h
  generalize cnt 9 = x at h ⊢
  omega

lemma a_cast (n : ℕ) : (a n : ℚ) = (cnt n : ℚ) := by
  rw [a_eq]

lemma a_rec (k : ℕ) : (a (k + 9) : ℚ) + 9 * (a (k + 7) : ℚ) + 2 * (a (k + 5) : ℚ) = 5 * (a (k + 8) : ℚ) + 7 * (a (k + 6) : ℚ) := by
  simp only [a_cast]
  have h : cnt (k + 9) + 9 * cnt (k + 7) + 2 * cnt (k + 5) = 5 * cnt (k + 8) + 7 * cnt (k + 6) := by simpa only [Nat.add_assoc, Nat.reduceAdd] using cnt_rec (k + 0)
  have h' : ((cnt (k + 9) : ℕ) : ℚ) + 9 * ((cnt (k + 7) : ℕ) : ℚ) + 2 * ((cnt (k + 5) : ℕ) : ℚ) = 5 * ((cnt (k + 8) : ℕ) : ℚ) + 7 * ((cnt (k + 6) : ℕ) : ℚ) := by exact_mod_cast h
  linear_combination h'

lemma a1 : (a 1 : ℚ) = 907 := by
  rw [a_cast, cnt1]
  norm_num

lemma a2 : (a 2 : ℚ) = 1775 := by
  rw [a_cast, cnt2]
  norm_num

lemma a3 : (a 3 : ℚ) = 1709 := by
  rw [a_cast, cnt3]
  norm_num

lemma a4 : (a 4 : ℚ) = 2543 := by
  rw [a_cast, cnt4]
  norm_num

lemma a5 : (a 5 : ℚ) = 3936 := by
  rw [a_cast, cnt5]
  norm_num

lemma a6 : (a 6 : ℚ) = 6414 := by
  rw [a_cast, cnt6]
  norm_num

lemma a7 : (a 7 : ℚ) = 11022 := by
  rw [a_cast, cnt7]
  norm_num

lemma a8 : (a 8 : ℚ) = 19851 := by
  rw [a_cast, cnt8]
  norm_num

lemma a9 : (a 9 : ℚ) = 37083 := by
  rw [a_cast, cnt9]
  norm_num

/-- The g.f. as stated. -/
theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
    ((1 - X) ^ 3 * (1 - 2 * X)) =
      X * (907 - 2760 * X + 997 * X ^ 2 + 3624 * X ^ 3 - 4009 * X ^ 4 + 1208 * X ^ 5 - 7 * X ^ 6 + X ^ 7) := by
  set A := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) with hA
  have e1 : A * ((1 - X) ^ 3 * (1 - 2 * X)) = A - C (5 : ℚ) * (A * X ^ 1) + C (9 : ℚ) * (A * X ^ 2) - C (7 : ℚ) * (A * X ^ 3) + C (2 : ℚ) * (A * X ^ 4) := by
    rw [show (C (2 : ℚ) : ℚ⟦X⟧) = 2 from map_ofNat C 2, show (C (5 : ℚ) : ℚ⟦X⟧) = 5 from map_ofNat C 5, show (C (7 : ℚ) : ℚ⟦X⟧) = 7 from map_ofNat C 7, show (C (9 : ℚ) : ℚ⟦X⟧) = 9 from map_ofNat C 9]
    ring
  have e2 : (X * (907 - 2760 * X + 997 * X ^ 2 + 3624 * X ^ 3 - 4009 * X ^ 4 + 1208 * X ^ 5 - 7 * X ^ 6 + X ^ 7) : ℚ⟦X⟧) = C (907 : ℚ) * X ^ 1 - C (2760 : ℚ) * X ^ 2 + C (997 : ℚ) * X ^ 3 + C (3624 : ℚ) * X ^ 4 - C (4009 : ℚ) * X ^ 5 + C (1208 : ℚ) * X ^ 6 - C (7 : ℚ) * X ^ 7 + X ^ 8 := by
    rw [show (C (7 : ℚ) : ℚ⟦X⟧) = 7 from map_ofNat C 7, show (C (907 : ℚ) : ℚ⟦X⟧) = 907 from map_ofNat C 907, show (C (997 : ℚ) : ℚ⟦X⟧) = 997 from map_ofNat C 997, show (C (1208 : ℚ) : ℚ⟦X⟧) = 1208 from map_ofNat C 1208, show (C (2760 : ℚ) : ℚ⟦X⟧) = 2760 from map_ofNat C 2760, show (C (3624 : ℚ) : ℚ⟦X⟧) = 3624 from map_ofNat C 3624, show (C (4009 : ℚ) : ℚ⟦X⟧) = 4009 from map_ofNat C 4009]
    ring
  rw [e1, e2]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, coeff_C, hA,
    coeff_mk]
  rcases Nat.lt_or_ge n 9 with hn | hn
  · interval_cases n <;> norm_num only [a1, a2, a3, a4, a5, a6, a7, a8, if_true, if_false]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    have h' := (show (a (k + 9) : ℚ) + 9 * (a (k + 7) : ℚ) + 2 * (a (k + 5) : ℚ) = 5 * (a (k + 8) : ℚ) + 7 * (a (k + 6) : ℚ) by simpa only [Nat.add_assoc, Nat.reduceAdd] using a_rec (k + 0))
    simp only [show k + 9 - 1 = k + 8 by omega, show k + 9 - 2 = k + 7 by omega, show k + 9 - 3 = k + 6 by omega, show k + 9 - 4 = k + 5 by omega, show k + 9 - 5 = k + 4 by omega, show k + 9 - 6 = k + 3 by omega, show k + 9 - 7 = k + 2 by omega, show k + 9 - 8 = k + 1 by omega, show ¬ (k + 9 = 0) by omega, show ¬ (k + 8 = 0) by omega, show ¬ (k + 7 = 0) by omega, show ¬ (k + 6 = 0) by omega, show ¬ (k + 5 = 0) by omega, show ¬ (k + 4 = 0) by omega, show ¬ (k + 3 = 0) by omega, show ¬ (k + 2 = 0) by omega, show ¬ (k + 1 = 0) by omega, show 1 ≤ k + 9 by omega, show 2 ≤ k + 9 by omega, show 3 ≤ k + 9 by omega, show 4 ≤ k + 9 by omega, show 5 ≤ k + 9 by omega, show 6 ≤ k + 9 by omega, show 7 ≤ k + 9 by omega, show 8 ≤ k + 9 by omega, show ¬ (k + 9 = 0) by omega, show ¬ (k + 9 = 1) by omega, show ¬ (k + 9 = 2) by omega, show ¬ (k + 9 = 3) by omega, show ¬ (k + 9 = 4) by omega, show ¬ (k + 9 = 5) by omega, show ¬ (k + 9 = 6) by omega, show ¬ (k + 9 = 7) by omega, show ¬ (k + 9 = 8) by omega, if_true, if_false]
    linear_combination h'

def closed_Q (n : ℕ) : ℚ := (3 / 32) * (5280 + 697 * 2 ^ n + 1840 * n + 208 * n ^ 2)

lemma closed_Q_rec (m : ℕ) : closed_Q (m + 4) - 5 * closed_Q (m + 3) + 9 * closed_Q (m + 2) - 7 * closed_Q (m + 1) + 2 * closed_Q (m + 0) = 0 := by
  unfold closed_Q
  push_cast
  ring

lemma closed_key (n : ℕ) (hn : 5 ≤ n) : (a n : ℚ) = closed_Q n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 9 with h | h
    · interval_cases n
      · have hk : (a 5 : ℚ) = 3936 := by exact_mod_cast a5
        rw [hk]
        unfold closed_Q
        norm_num
      · have hk : (a 6 : ℚ) = 6414 := by exact_mod_cast a6
        rw [hk]
        unfold closed_Q
        norm_num
      · have hk : (a 7 : ℚ) = 11022 := by exact_mod_cast a7
        rw [hk]
        unfold closed_Q
        norm_num
      · have hk : (a 8 : ℚ) = 19851 := by exact_mod_cast a8
        rw [hk]
        unfold closed_Q
        norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
      have hR := (show (a (m + 9) : ℚ) + 9 * (a (m + 7) : ℚ) + 2 * (a (m + 5) : ℚ) = 5 * (a (m + 8) : ℚ) + 7 * (a (m + 6) : ℚ) by simpa only [Nat.add_assoc, Nat.reduceAdd] using a_rec (m + 0))
      have hR' : (a (m + 9) : ℚ) + 9 * (a (m + 7) : ℚ) + 2 * (a (m + 5) : ℚ) = 5 * (a (m + 8) : ℚ) + 7 * (a (m + 6) : ℚ) := by exact_mod_cast hR
      have h1 := ih (m + 8) (by omega) (by omega)
      have h2 := ih (m + 7) (by omega) (by omega)
      have h3 := ih (m + 6) (by omega) (by omega)
      have h4 := ih (m + 5) (by omega) (by omega)
      have hG := closed_Q_rec (m + 5)
      simp only [show m + 5 + 4 = m + 9 from rfl, show m + 5 + 3 = m + 8 from rfl, show m + 5 + 2 = m + 7 from rfl, show m + 5 + 1 = m + 6 from rfl, show m + 5 + 0 = m + 5 from rfl] at hG
      linear_combination hR' + (-(-5 : ℚ)) * h1 + (-(9 : ℚ)) * h2 + (-(-7 : ℚ)) * h3 + (-(2 : ℚ)) * h4 + (-1 : ℚ) * hG

theorem closed : ∀ n : ℕ, 4 < n → (a n : ℚ) = (3 / 32) * (5280 + 697 * 2 ^ n + 1840 * n + 208 * n ^ 2) := fun n hn => closed_key n hn

/-- Controls: the entry's data. -/
theorem controls : a 1 = 907 ∧ a 2 = 1775 ∧ a 3 = 1709 ∧ a 4 = 2543 ∧ a 5 = 3936 ∧ a 6 = 6414 ∧ a 7 = 11022 ∧ a 8 = 19851 ∧ a 9 = 37083 ∧ a 10 = 71082 ∧ a 11 = 138576 ∧ a 12 = 273021 ∧ a 13 = 541329 ∧ a 14 = 1077324 ∧ a 15 = 2148654 ∧ a 16 = 4290615 ∧ a 17 = 8573799 ∧ a 18 = 17139390 ∧ a 19 = 34269756 ∧ a 20 = 68529633 ∧ a 21 = 137048493 ∧ a 22 = 274085280 ∧ a 23 = 548157882 ∧ a 24 = 1096302075 ∧ a 25 = 2192589411 ∧ a 26 = 4385162994 := by
  have v10 : (a 10 : ℚ) = 71082 := by
    have h := a_rec 1
    simp only [Nat.reduceAdd] at h
    rw [a6, a7, a8, a9] at h
    linarith
  have v11 : (a 11 : ℚ) = 138576 := by
    have h := a_rec 2
    simp only [Nat.reduceAdd] at h
    rw [a7, a8, a9, v10] at h
    linarith
  have v12 : (a 12 : ℚ) = 273021 := by
    have h := a_rec 3
    simp only [Nat.reduceAdd] at h
    rw [a8, a9, v10, v11] at h
    linarith
  have v13 : (a 13 : ℚ) = 541329 := by
    have h := a_rec 4
    simp only [Nat.reduceAdd] at h
    rw [a9, v10, v11, v12] at h
    linarith
  have v14 : (a 14 : ℚ) = 1077324 := by
    have h := a_rec 5
    simp only [Nat.reduceAdd] at h
    rw [v10, v11, v12, v13] at h
    linarith
  have v15 : (a 15 : ℚ) = 2148654 := by
    have h := a_rec 6
    simp only [Nat.reduceAdd] at h
    rw [v11, v12, v13, v14] at h
    linarith
  have v16 : (a 16 : ℚ) = 4290615 := by
    have h := a_rec 7
    simp only [Nat.reduceAdd] at h
    rw [v12, v13, v14, v15] at h
    linarith
  have v17 : (a 17 : ℚ) = 8573799 := by
    have h := a_rec 8
    simp only [Nat.reduceAdd] at h
    rw [v13, v14, v15, v16] at h
    linarith
  have v18 : (a 18 : ℚ) = 17139390 := by
    have h := a_rec 9
    simp only [Nat.reduceAdd] at h
    rw [v14, v15, v16, v17] at h
    linarith
  have v19 : (a 19 : ℚ) = 34269756 := by
    have h := a_rec 10
    simp only [Nat.reduceAdd] at h
    rw [v15, v16, v17, v18] at h
    linarith
  have v20 : (a 20 : ℚ) = 68529633 := by
    have h := a_rec 11
    simp only [Nat.reduceAdd] at h
    rw [v16, v17, v18, v19] at h
    linarith
  have v21 : (a 21 : ℚ) = 137048493 := by
    have h := a_rec 12
    simp only [Nat.reduceAdd] at h
    rw [v17, v18, v19, v20] at h
    linarith
  have v22 : (a 22 : ℚ) = 274085280 := by
    have h := a_rec 13
    simp only [Nat.reduceAdd] at h
    rw [v18, v19, v20, v21] at h
    linarith
  have v23 : (a 23 : ℚ) = 548157882 := by
    have h := a_rec 14
    simp only [Nat.reduceAdd] at h
    rw [v19, v20, v21, v22] at h
    linarith
  have v24 : (a 24 : ℚ) = 1096302075 := by
    have h := a_rec 15
    simp only [Nat.reduceAdd] at h
    rw [v20, v21, v22, v23] at h
    linarith
  have v25 : (a 25 : ℚ) = 2192589411 := by
    have h := a_rec 16
    simp only [Nat.reduceAdd] at h
    rw [v21, v22, v23, v24] at h
    linarith
  have v26 : (a 26 : ℚ) = 4385162994 := by
    have h := a_rec 17
    simp only [Nat.reduceAdd] at h
    rw [v22, v23, v24, v25] at h
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast a1
  · exact_mod_cast a2
  · exact_mod_cast a3
  · exact_mod_cast a4
  · exact_mod_cast a5
  · exact_mod_cast a6
  · exact_mod_cast a7
  · exact_mod_cast a8
  · exact_mod_cast a9
  · exact_mod_cast v10
  · exact_mod_cast v11
  · exact_mod_cast v12
  · exact_mod_cast v13
  · exact_mod_cast v14
  · exact_mod_cast v15
  · exact_mod_cast v16
  · exact_mod_cast v17
  · exact_mod_cast v18
  · exact_mod_cast v19
  · exact_mod_cast v20
  · exact_mod_cast v21
  · exact_mod_cast v22
  · exact_mod_cast v23
  · exact_mod_cast v24
  · exact_mod_cast v25
  · exact_mod_cast v26

/-- The conjunction stated as `main`. -/
theorem conjecture :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
      ((1 - X) ^ 3 * (1 - 2 * X)) =
        X * (907 - 2760 * X + 997 * X ^ 2 + 3624 * X ^ 3 - 4009 * X ^ 4 + 1208 * X ^ 5 - 7 * X ^ 6 + X ^ 7) ∧
      ∀ n : ℕ, 4 < n → (a n : ℚ) = (3 / 32) * (5280 + 697 * 2 ^ n + 1840 * n + 208 * n ^ 2) :=
  ⟨gf, closed⟩

end OMA.S_oeis_a253228

theorem OMA.solution : type_of% @OMA.S_oeis_a253228.main :=
  OMA.S_oeis_a253228.conjecture
