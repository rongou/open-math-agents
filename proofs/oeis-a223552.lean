import OMAStatements.S_oeis_a223552
set_option maxHeartbeats 4000000 in
section
open Fin
open Real

namespace OMA.S_oeis_a223552

open PowerSeries Finset

/-- Rows valid and consecutive rows compatible. -/
def Valid {n : ℕ} (f : Fin n → Fin 6 × Fin 6 × Fin 6 × Fin 6) : Prop :=
  (∀ i, hrow (f i)) ∧ ∀ i j : Fin n, j.val = i.val + 1 → ok (f i) (f j)

instance {n : ℕ} : DecidablePred (@Valid n) := fun f => by unfold Valid; infer_instance

/-- W(n, r): valid arrays with n + 1 rows whose first row is r. -/
def W (n : ℕ) (r : Fin 6 × Fin 6 × Fin 6 × Fin 6) : ℕ :=
  ((univ : Finset (Fin (n + 1) → Fin 6 × Fin 6 × Fin 6 × Fin 6)).filter (fun f => Valid f ∧ f 0 = r)).card

lemma valid_cons {n : ℕ} (x : Fin 6 × Fin 6 × Fin 6 × Fin 6) (g : Fin (n + 1) → Fin 6 × Fin 6 × Fin 6 × Fin 6) :
    Valid (Fin.cons x g : Fin (n + 2) → Fin 6 × Fin 6 × Fin 6 × Fin 6) ↔
      hrow x ∧ ok x (g 0) ∧ Valid g := by
  constructor
  · rintro ⟨hr, h⟩
    refine ⟨by simpa using hr 0, ?_, fun i => by simpa using hr i.succ, ?_⟩
    · have := h 0 1 (by simp)
      simpa using this
    · intro i j hij
      have := h i.succ j.succ (by simp [hij])
      simpa using this
  · rintro ⟨hx, h0, hg, hgo⟩
    refine ⟨?_, ?_⟩
    · intro i
      induction i using Fin.cases with
      | zero => simpa using hx
      | succ i => simpa using hg i
    · intro i j hij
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
          simp only [cons_succ]
          exact hgo i j (by simp at hij; omega)

lemma a_succ (n : ℕ) : a (n + 1) = ∑ r : Fin 6 × Fin 6 × Fin 6 × Fin 6, if r.1 = 0 then W n r else 0 := by
  unfold a W
  rw [card_eq_sum_card_fiberwise (f := fun f => f 0) (t := univ) (by simp)]
  refine sum_congr rfl (fun r _ => ?_)
  split_ifs with hr
  · congr 1
    ext f
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, h2, _⟩, h4⟩
      exact ⟨⟨h1, h2⟩, h4⟩
    · rintro ⟨⟨h1, h2⟩, h4⟩
      refine ⟨⟨h1, h2, fun i hi => ?_⟩, h4⟩
      have : i = 0 := Fin.ext hi
      rw [this, h4, hr]
  · rw [card_eq_zero]
    ext f
    simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
    rintro ⟨⟨_, _, h3⟩, h4⟩
    exact hr (h4 ▸ h3 0 rfl)

lemma W_zero (r : Fin 6 × Fin 6 × Fin 6 × Fin 6) : W 0 r = if hrow r then 1 else 0 := by
  unfold W
  split_ifs with hr
  · rw [card_eq_one]
    refine ⟨fun _ => r, ?_⟩
    ext f
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨_, hf⟩
      funext i
      rw [fin_one_eq_zero i, hf]
    · rintro rfl
      refine ⟨⟨fun _ => hr, ?_⟩, rfl⟩
      intro i j hij
      have := j.isLt
      omega
  · rw [card_eq_zero]
    ext f
    simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
    rintro ⟨⟨h1, _⟩, h0⟩
    exact hr (h0 ▸ h1 0)

/-- Prepending the row r to an array with n + 1 rows. -/
def consEmb (n : ℕ) (r : Fin 6 × Fin 6 × Fin 6 × Fin 6) :
    (Fin (n + 1) → Fin 6 × Fin 6 × Fin 6 × Fin 6) ↪ (Fin (n + 2) → Fin 6 × Fin 6 × Fin 6 × Fin 6) where
  toFun g := Fin.cons r g
  inj' g g' h := by
    funext i
    have := congrFun h i.succ
    simpa using this

lemma consEmb_apply (n : ℕ) (r : Fin 6 × Fin 6 × Fin 6 × Fin 6) (g : Fin (n + 1) → Fin 6 × Fin 6 × Fin 6 × Fin 6) :
    consEmb n r g = Fin.cons r g := rfl

lemma W_succ (n : ℕ) (r : Fin 6 × Fin 6 × Fin 6 × Fin 6) :
    W (n + 1) r = ∑ s : Fin 6 × Fin 6 × Fin 6 × Fin 6, if hrow r ∧ ok r s then W n s else 0 := by
  have e : ((univ : Finset (Fin (n + 2) → Fin 6 × Fin 6 × Fin 6 × Fin 6)).filter
      (fun f => Valid f ∧ f 0 = r)) =
      (((univ : Finset (Fin (n + 1) → Fin 6 × Fin 6 × Fin 6 × Fin 6)).filter
        (fun g => (hrow r ∧ ok r (g 0)) ∧ Valid g)).map (consEmb n r)) := by
    ext f
    simp only [mem_filter, mem_univ, true_and, mem_map, consEmb_apply]
    constructor
    · rintro ⟨hv, h0⟩
      refine ⟨tail f, ?_, ?_⟩
      · have hf : f = Fin.cons r (tail f) := by
          rw [← h0]; exact (cons_self_tail f).symm
        rw [hf, valid_cons] at hv
        exact ⟨⟨hv.1, hv.2.1⟩, hv.2.2⟩
      · rw [← h0]; exact cons_self_tail f
    · rintro ⟨g, ⟨⟨h1, h2⟩, hg⟩, rfl⟩
      exact ⟨(valid_cons r g).2 ⟨h1, h2, hg⟩, by simp⟩
  unfold W
  rw [e, card_map]
  rw [card_eq_sum_card_fiberwise (f := fun g => g 0) (t := univ) (by simp)]
  refine sum_congr rfl (fun s _ => ?_)
  split_ifs with hrs
  · congr 1
    ext g
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, hg⟩, h0⟩
      exact ⟨hg, h0⟩
    · rintro ⟨hg, h0⟩
      exact ⟨⟨⟨hrs.1, h0 ▸ hrs.2⟩, hg⟩, h0⟩
  · rw [card_eq_zero]
    ext g
    simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
    rintro ⟨⟨⟨h1, h2⟩, _⟩, h0⟩
    exact hrs ⟨h1, h0 ▸ h2⟩

/-- The adjacency as one bit mask: y is adjacent to x when bit 6 x + y of `MASK` is set. -/
def MASK : ℕ := 30782403918

/-- Fast adjacency. -/
def adjB (x y : Fin 6) : Bool := Nat.testBit MASK (6 * x.val + y.val)

lemma adj_iff : ∀ x y : Fin 6, adj x y ↔ adjB x y = true := by
  decide +kernel

/-- Fast row test. -/
def hrowB (r : Fin 6 × Fin 6 × Fin 6 × Fin 6) : Bool := adjB r.1 r.2.1 && (adjB r.2.1 r.2.2.1 && (adjB r.2.2.1 r.2.2.2))

/-- Fast compatibility test. -/
def okB (r s : Fin 6 × Fin 6 × Fin 6 × Fin 6) : Bool :=
  adjB r.2.1 s.1 && (adjB r.2.2.1 s.2.1 && (adjB r.2.2.2 s.2.2.1))

lemma hrow_iff (r : Fin 6 × Fin 6 × Fin 6 × Fin 6) : hrow r ↔ hrowB r = true := by
  simp only [hrow, hrowB, adj_iff, Bool.and_eq_true]

lemma ok_iff (r s : Fin 6 × Fin 6 × Fin 6 × Fin 6) : ok r s ↔ okB r s = true := by
  simp only [ok, okB, adj_iff, Bool.and_eq_true]

lemma W_invalid (n : ℕ) (r : Fin 6 × Fin 6 × Fin 6 × Fin 6) (h : hrowB r = false) : W n r = 0 := by
  unfold W
  rw [card_eq_zero]
  ext f
  simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
  rintro ⟨⟨h1, _⟩, h0⟩
  have h2 := (hrow_iff r).1 (h0 ▸ h1 0)
  rw [h] at h2
  exact Bool.false_ne_true h2

lemma W_zeroB (r : Fin 6 × Fin 6 × Fin 6 × Fin 6) : W 0 r = if hrowB r = true then 1 else 0 := by
  rw [W_zero]
  by_cases hr : hrowB r = true
  · rw [if_pos hr, if_pos ((hrow_iff r).2 hr)]
  · rw [if_neg hr, if_neg (fun h => hr ((hrow_iff r).1 h))]

/-- The labels adjacent to c. -/
def N (c : Fin 6) : Finset (Fin 6) := univ.filter (fun y => adjB c y = true)

lemma sum_N (c : Fin 6) (F : Fin 6 → ℕ) :
    ∑ y ∈ N c, F y = ∑ y : Fin 6, if adjB c y = true then F y else 0 :=
  sum_filter _ _

lemma ite_and (b1 b2 : Bool) (X : ℕ) :
    (if b1 = true then (if b2 = true then X else 0) else 0) = if (b1 && b2) = true then X else 0 := by
  cases b1 <;> cases b2 <;> rfl

/-- The sum of g over the valid rows allowed below r, enumerated entry by entry: each entry runs
over the neighbors of the entry before it (the first over the neighbors of an entry of r), and
the other conditions on it are tested. -/
def succSum (r : Fin 6 × Fin 6 × Fin 6 × Fin 6) (g : Fin 6 × Fin 6 × Fin 6 × Fin 6 → ℕ) : ℕ :=
  ∑ x ∈ N r.2.1, ∑ y ∈ N x, (if adjB r.2.2.1 y = true then ∑ z ∈ N y, (if adjB r.2.2.2 z = true then ∑ u ∈ N z, g (x, y, z, u) else 0) else 0)

lemma cond_split (r : Fin 6 × Fin 6 × Fin 6 × Fin 6) (x y z u : Fin 6) :
    (okB r (x, y, z, u) && hrowB (x, y, z, u)) = (adjB r.2.1 x && ((adjB x y && (adjB r.2.2.1 y)) && ((adjB y z && (adjB r.2.2.2 z)) && (adjB z u)))) := by
  simp only [okB, hrowB]
  generalize adjB r.2.1 x = b0
  generalize adjB r.2.2.1 y = b1
  generalize adjB r.2.2.2 z = b2
  generalize adjB x y = b3
  generalize adjB y z = b4
  generalize adjB z u = b5
  revert b0 b1 b2 b3 b4 b5
  decide

lemma succ_eq (r : Fin 6 × Fin 6 × Fin 6 × Fin 6) (hr : hrowB r = true) (g : Fin 6 × Fin 6 × Fin 6 × Fin 6 → ℕ)
    (hg : ∀ s, hrowB s = false → g s = 0) :
    (∑ s : Fin 6 × Fin 6 × Fin 6 × Fin 6, if hrow r ∧ ok r s then g s else 0) = succSum r g := by
  have e1 : ∀ s : Fin 6 × Fin 6 × Fin 6 × Fin 6, (if hrow r ∧ ok r s then g s else 0) =
      if (okB r s && hrowB s) = true then g s else 0 := by
    intro s
    by_cases hs : hrowB s = true
    · simp [hrow_iff, ok_iff, hr, hs]
    · have h0 : g s = 0 := hg s (by simpa using hs)
      simp [h0]
  rw [sum_congr rfl (fun s _ => e1 s)]
  simp only [Fintype.sum_prod_type]
  unfold succSum
  simp only [sum_N, ite_and]
  refine sum_congr rfl (fun x _ => ?_)
  by_cases h0 : adjB r.2.1 x = true
  · rw [if_pos h0]
    refine sum_congr rfl (fun y _ => ?_)
    by_cases h1 : (adjB x y && (adjB r.2.2.1 y)) = true
    · rw [if_pos h1]
      refine sum_congr rfl (fun z _ => ?_)
      by_cases h2 : (adjB y z && (adjB r.2.2.2 z)) = true
      · rw [if_pos h2]
        refine sum_congr rfl (fun u _ => ?_)
        by_cases h3 : adjB z u = true
        · rw [if_pos h3]
          simp [cond_split, h0, h1, h2, h3]
        · rw [if_neg h3]
          simp [cond_split, h0, h1, h2, h3]
      · rw [if_neg h2]
        refine sum_eq_zero (fun u _ => ?_)
        simp [cond_split, h0, h1, h2]
    · rw [if_neg h1]
      refine sum_eq_zero (fun z _ => sum_eq_zero (fun u _ => ?_))
      simp [cond_split, h0, h1]
  · rw [if_neg h0]
    refine sum_eq_zero (fun y _ => sum_eq_zero (fun z _ => sum_eq_zero (fun u _ => ?_)))
    simp [cond_split, h0]
def z : Fin 6 → ℕ := 0
def ra (x y z : ℕ) : Fin 6 → ℕ := ![0, x, y, z, 0, 0]
def rb (x y z : ℕ) : Fin 6 → ℕ := ![x, y, 0, 0, 0, z]
def rc (x y z : ℕ) : Fin 6 → ℕ := ![0, x, 0, y, 0, z]
def rd (x y z : ℕ) : Fin 6 → ℕ := ![x, 0, y, 0, z, 0]
def re (x y z : ℕ) : Fin 6 → ℕ := ![0, 0, x, y, z, 0]
def rf (x y z : ℕ) : Fin 6 → ℕ := ![x, 0, 0, 0, y, z]

abbrev v : Fin 6 → Fin 6 → ℕ := ![z, z, z, z, z, z]

/-- W(1, r) as a table (0 for an invalid row). -/
def tab1 : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℕ :=
  ![![v,
      ![ra 42 30 42, z, rb 30 42 42, z, rc 51 42 42, z],
      ![ra 30 42 42, rd 30 42 42, z, z, z, re 51 42 42],
      ![ra 42 42 51, z, z, z, rc 42 42 30, re 42 42 30],
      v,
      v],
    ![![z, rd 42 30 42, rb 42 30 42, rf 51 42 42, z, z],
      v,
      ![ra 30 42 42, rd 30 42 42, z, z, z, re 51 42 42],
      v,
      ![z, rd 42 42 51, z, rf 42 42 30, z, re 42 30 42],
      v],
    ![![z, rd 42 30 42, rb 42 30 42, rf 51 42 42, z, z],
      ![ra 42 30 42, z, rb 30 42 42, z, rc 51 42 42, z],
      v,
      v,
      v,
      ![z, z, rb 42 42 51, rf 42 30 42, rc 42 30 42, z]],
    ![![z, rd 42 30 42, rb 42 30 42, rf 51 42 42, z, z],
      v,
      v,
      v,
      ![z, rd 42 42 51, z, rf 42 42 30, z, re 42 30 42],
      ![z, z, rb 42 42 51, rf 42 30 42, rc 42 30 42, z]],
    ![v,
      ![ra 42 30 42, z, rb 30 42 42, z, rc 51 42 42, z],
      v,
      ![ra 42 42 51, z, z, z, rc 42 42 30, re 42 42 30],
      v,
      ![z, z, rb 42 42 51, rf 42 30 42, rc 42 30 42, z]],
    ![v,
      v,
      ![ra 30 42 42, rd 30 42 42, z, z, z, re 51 42 42],
      ![ra 42 42 51, z, z, z, rc 42 42 30, re 42 42 30],
      ![z, rd 42 42 51, z, rf 42 42 30, z, re 42 30 42],
      v]]

/-- W(2, r) as a table (0 for an invalid row). -/
def tab2 : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℕ :=
  ![![v,
      ![ra 1701 1203 1722, z, rb 1203 1701 1722, z, rc 2085 1701 1701, z],
      ![ra 1203 1701 1722, rd 1203 1701 1722, z, z, z, re 2085 1701 1701],
      ![ra 1701 1701 2085, z, z, z, rc 1722 1701 1203, re 1722 1701 1203],
      v,
      v],
    ![![z, rd 1701 1203 1722, rb 1701 1203 1722, rf 2085 1701 1701, z, z],
      v,
      ![ra 1203 1701 1722, rd 1203 1701 1722, z, z, z, re 2085 1701 1701],
      v,
      ![z, rd 1701 1701 2085, z, rf 1722 1701 1203, z, re 1722 1203 1701],
      v],
    ![![z, rd 1701 1203 1722, rb 1701 1203 1722, rf 2085 1701 1701, z, z],
      ![ra 1701 1203 1722, z, rb 1203 1701 1722, z, rc 2085 1701 1701, z],
      v,
      v,
      v,
      ![z, z, rb 1701 1701 2085, rf 1722 1203 1701, rc 1722 1203 1701, z]],
    ![![z, rd 1701 1203 1722, rb 1701 1203 1722, rf 2085 1701 1701, z, z],
      v,
      v,
      v,
      ![z, rd 1701 1701 2085, z, rf 1722 1701 1203, z, re 1722 1203 1701],
      ![z, z, rb 1701 1701 2085, rf 1722 1203 1701, rc 1722 1203 1701, z]],
    ![v,
      ![ra 1701 1203 1722, z, rb 1203 1701 1722, z, rc 2085 1701 1701, z],
      v,
      ![ra 1701 1701 2085, z, z, z, rc 1722 1701 1203, re 1722 1701 1203],
      v,
      ![z, z, rb 1701 1701 2085, rf 1722 1203 1701, rc 1722 1203 1701, z]],
    ![v,
      v,
      ![ra 1203 1701 1722, rd 1203 1701 1722, z, z, z, re 2085 1701 1701],
      ![ra 1701 1701 2085, z, z, z, rc 1722 1701 1203, re 1722 1701 1203],
      ![z, rd 1701 1701 2085, z, rf 1722 1701 1203, z, re 1722 1203 1701],
      v]]

/-- W(1, r). -/
def dtab (r : Fin 6 × Fin 6 × Fin 6 × Fin 6) : ℕ := if hrowB r = true then tab1 r.1 r.2.1 r.2.2.1 r.2.2.2 else 0

/-- W(2, r). -/
def dtab2 (r : Fin 6 × Fin 6 × Fin 6 × Fin 6) : ℕ := if hrowB r = true then tab2 r.1 r.2.1 r.2.2.1 r.2.2.2 else 0

lemma one_check : ∀ x y : Fin 6, adjB x y = true → ∀ z : Fin 6, adjB y z = true →
    ∀ u : Fin 6, adjB z u = true →
    succSum (x, y, z, u) (fun s => if hrowB s = true then 1 else 0) = dtab (x, y, z, u) := by
  decide +kernel

lemma two_check : ∀ x y : Fin 6, adjB x y = true → ∀ z : Fin 6, adjB y z = true →
    ∀ u : Fin 6, adjB z u = true → succSum (x, y, z, u) dtab = dtab2 (x, y, z, u) := by
  decide +kernel

lemma base_check : ∀ x y : Fin 6, adjB x y = true → ∀ z : Fin 6, adjB y z = true →
    ∀ u : Fin 6, adjB z u = true →
    succSum (x, y, z, u) dtab2 + 16 * dtab (x, y, z, u) = 41 * dtab2 (x, y, z, u) := by
  decide +kernel

lemma W_zero_fun : W 0 = fun s => if hrowB s = true then 1 else 0 := funext W_zeroB

lemma W_one (r : Fin 6 × Fin 6 × Fin 6 × Fin 6) : W 1 r = dtab r := by
  by_cases hr : hrowB r = true
  · rw [W_succ, succ_eq r hr (W 0) (W_invalid 0), W_zero_fun]
    obtain ⟨x, y, z, u⟩ := r
    have h := hr
    simp only [hrowB, Bool.and_eq_true] at h
    exact one_check x y h.1 z h.2.1 u h.2.2
  · have hf : hrowB r = false := by simpa using hr
    rw [W_invalid 1 r hf]
    simp [dtab, hf]

lemma W_one_fun : W 1 = dtab := funext W_one

lemma W_two (r : Fin 6 × Fin 6 × Fin 6 × Fin 6) : W 2 r = dtab2 r := by
  by_cases hr : hrowB r = true
  · rw [show W 2 r = W (1 + 1) r from rfl, W_succ, succ_eq r hr (W 1) (W_invalid 1), W_one_fun]
    obtain ⟨x, y, z, u⟩ := r
    have h := hr
    simp only [hrowB, Bool.and_eq_true] at h
    exact two_check x y h.1 z h.2.1 u h.2.2
  · have hf : hrowB r = false := by simpa using hr
    rw [W_invalid 2 r hf]
    simp [dtab2, hf]

lemma W_two_fun : W 2 = dtab2 := funext W_two

lemma W_rec (n : ℕ) (r : Fin 6 × Fin 6 × Fin 6 × Fin 6) : W (n + 3) r + 16 * W (n + 1) r = 41 * W (n + 2) r := by
  induction n generalizing r with
  | zero =>
    by_cases hr : hrowB r = true
    · rw [show W (0 + 3) r = W (2 + 1) r from rfl, W_succ 2 r, succ_eq r hr (W 2) (W_invalid 2),
        show W (0 + 1) r = W 1 r from rfl, show W (0 + 2) r = W 2 r from rfl, W_two_fun, W_one]
      obtain ⟨x, y, z, u⟩ := r
      have h := hr
      simp only [hrowB, Bool.and_eq_true] at h
      exact base_check x y h.1 z h.2.1 u h.2.2
    · have hf : hrowB r = false := by simpa using hr
      rw [W_invalid _ r hf, W_invalid _ r hf, W_invalid _ r hf]
  | succ n ih =>
    rw [W_succ (n + 3), W_succ (n + 1), W_succ (n + 2)]
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl (fun s _ => ?_)
    by_cases hc : hrow r ∧ ok r s
    · simp only [if_pos hc]
      exact ih s
    · simp [hc]

lemma a_rec (n : ℕ) : a (n + 4) + 16 * a (n + 2) = 41 * a (n + 3) := by
  rw [a_succ, a_succ, a_succ, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun r _ => ?_)
  by_cases hc : r.1 = 0
  · simp only [if_pos hc]
    exact W_rec n r
  · simp [hc]

lemma a_one : a 1 = 27 := by
  rw [a_succ]
  simp only [W_zeroB]
  decide +kernel

lemma a_two : a 2 = 1089 := by
  rw [a_succ]
  simp only [W_one]
  decide +kernel

lemma a_three : a 3 = 44217 := by
  rw [a_succ]
  simp only [W_two]
  decide +kernel

/-- a(n + 3) = 41 a(n + 2) - 16 a(n + 1) for every n. -/
lemma a_rec' (k : ℕ) : (a (k + 3) : ℤ) = 41 * a (k + 2) - 16 * a (k + 1) := by
  rcases k with _ | k
  · simp only [Nat.zero_add, a_one, a_two, a_three]
    norm_num
  · have h := a_rec k
    have hz : ((a (k + 4) : ℕ) : ℤ) + 16 * a (k + 2) = 41 * a (k + 3) := mod_cast h
    rw [show k + 1 + 3 = k + 4 from rfl, show k + 1 + 2 = k + 3 from rfl,
      show k + 1 + 1 = k + 2 from rfl]
    linarith

/-- Barker's g.f.: Sum_{n >= 1} a(n) x^n = 9x(3 - 2x)/(1 - 41x + 16x^2). -/
theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
    (1 - 41 * X + 16 * X ^ 2) = 9 * X * (3 - 2 * X) := by
  set A := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) with hA
  have e1 : A * (1 - 41 * X + 16 * X ^ 2) = A - A * X ^ 1 * C 41 + A * X ^ 2 * C 16 := by
    rw [show (C (41 : ℚ) : ℚ⟦X⟧) = 41 from map_ofNat C 41,
      show (C (16 : ℚ) : ℚ⟦X⟧) = 16 from map_ofNat C 16]
    ring
  have e2 : (9 : ℚ⟦X⟧) * X * (3 - 2 * X) = X ^ 1 * C 27 - X ^ 2 * C 18 := by
    rw [show (C (27 : ℚ) : ℚ⟦X⟧) = 27 from map_ofNat C 27,
      show (C (18 : ℚ) : ℚ⟦X⟧) = 18 from map_ofNat C 18]
    ring
  rw [e1, e2]
  ext n
  simp only [map_sub, map_add, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, hA, coeff_mk]
  rcases n with _ | _ | _ | n
  · simp
  · simp [a_one]
  · simp [a_one, a_two] <;> norm_num
  · have h := a_rec' n
    have hq : ((a (n + 3) : ℕ) : ℚ) = 41 * a (n + 2) - 16 * a (n + 1) := mod_cast h
    simp only [show ¬ (n + 3 = 0) by omega, show ¬ (n + 3 - 1 = 0) by omega, if_false,
      show 1 ≤ n + 3 by omega, show 2 ≤ n + 3 by omega, if_true, show ¬ (n + 3 = 1) by omega,
      show ¬ (n + 3 = 2) by omega, show n + 3 - 1 = n + 2 by omega,
      show n + 3 - 2 = n + 1 by omega, show ¬ (n + 2 = 0) by omega,
      show ¬ (n + 1 = 0) by omega]
    linear_combination hq

/-- The bracket of Barker's closed form. -/
noncomputable def Gf (n : ℕ) : ℝ :=
  (41 - 7 * sqrt 33) ^ n * (-1 + sqrt 33) + (1 + sqrt 33) * (41 + 7 * sqrt 33) ^ n

lemma Gf_rec (n : ℕ) : Gf (n + 2) = 82 * Gf (n + 1) - 64 * Gf n := by
  have s2 : sqrt 33 ^ 2 = 33 := sq_sqrt (by norm_num)
  unfold Gf
  have h1 : (41 - 7 * sqrt 33) ^ 2 = 82 * (41 - 7 * sqrt 33) - 64 := by
    linear_combination 49 * s2
  have h2 : (41 + 7 * sqrt 33) ^ 2 = 82 * (41 + 7 * sqrt 33) - 64 := by
    linear_combination 49 * s2
  rw [show (41 - 7 * sqrt 33) ^ (n + 2) = (41 - 7 * sqrt 33) ^ n *
      (41 - 7 * sqrt 33) ^ 2 by ring,
    show (41 + 7 * sqrt 33) ^ (n + 2) = (41 + 7 * sqrt 33) ^ n *
      (41 + 7 * sqrt 33) ^ 2 by ring, h1, h2]
  ring

lemma Gf_zero : Gf 0 = 2 * sqrt 33 := by
  unfold Gf
  ring

lemma Gf_one : Gf 1 = 96 * sqrt 33 := by
  unfold Gf
  ring

lemma Gf_two : Gf 2 = 7744 * sqrt 33 := by
  rw [show Gf 2 = Gf (0 + 2) from rfl, Gf_rec, show Gf (0 + 1) = Gf 1 from rfl, Gf_one, Gf_zero]
  ring

/-- Barker's closed form, for n >= 1. -/
theorem closed_form : ∀ n : ℕ, 1 ≤ n → (a n : ℝ) =
      3 * sqrt (3 / 11) * 2 ^ (-4 - (n : ℤ)) *
        ((41 - 7 * sqrt 33) ^ n * (-1 + sqrt 33) +
        (1 + sqrt 33) * (41 + 7 * sqrt 33) ^ n) := by
  have hm : sqrt (3 / 11) * sqrt 33 = 3 := by
    rw [← sqrt_mul (by norm_num), show (3 / 11 : ℝ) * 33 = 3 ^ 2 by norm_num,
      sqrt_sq (by norm_num)]
  have key : ∀ k, (a (k + 1) : ℝ) * 2 ^ (k + 5) * sqrt 33 = 9 * Gf (k + 1) ∧
      (a (k + 2) : ℝ) * 2 ^ (k + 6) * sqrt 33 = 9 * Gf (k + 2) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [a_one, Gf_one]; push_cast; ring
      · rw [a_two, Gf_two]; push_cast; ring
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hr : ((a (k + 3) : ℕ) : ℝ) = 41 * a (k + 2) - 16 * a (k + 1) := by
        exact_mod_cast a_rec' k
      have hg := Gf_rec (k + 1)
      rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega] at hg
      show (a (k + 3) : ℝ) * 2 ^ (k + 7) * sqrt 33 = 9 * Gf (k + 3)
      linear_combination (2 ^ (k + 7) * sqrt 33) * hr + 82 * ih.2 - 64 * ih.1 - 9 * hg
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk := (key k).1
  have hz : (2 : ℝ) ^ (-4 - ((k + 1 : ℕ) : ℤ)) = 1 / 2 ^ (k + 5) := by
    rw [show -4 - ((k + 1 : ℕ) : ℤ) = -((k + 5 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
      zpow_natCast, one_div]
  show (a (k + 1) : ℝ) = 3 * sqrt (3 / 11) * 2 ^ (-4 - ((k + 1 : ℕ) : ℤ)) * Gf (k + 1)
  rw [hz]
  have hPs : (2 : ℝ) ^ (k + 5) * sqrt 33 ≠ 0 := by positivity
  apply mul_right_cancel₀ hPs
  rw [show 3 * sqrt (3 / 11) * (1 / 2 ^ (k + 5)) * Gf (k + 1) * (2 ^ (k + 5) * sqrt 33) =
      3 * (sqrt (3 / 11) * sqrt 33) * Gf (k + 1) * (2 ^ (k + 5) / 2 ^ (k + 5)) by ring,
    hm, div_self (by positivity)]
  linear_combination hk

/-- Both of Barker's conjectures. -/
theorem conjecture :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
      (1 - 41 * X + 16 * X ^ 2) = 9 * X * (3 - 2 * X) ∧
    ∀ n : ℕ, 1 ≤ n → (a n : ℝ) =
      3 * sqrt (3 / 11) * 2 ^ (-4 - (n : ℤ)) *
        ((41 - 7 * sqrt 33) ^ n * (-1 + sqrt 33) +
        (1 + sqrt 33) * (41 + 7 * sqrt 33) ^ n) :=
  ⟨gf, closed_form⟩

end OMA.S_oeis_a223552

theorem OMA.solution : type_of% @OMA.S_oeis_a223552.main :=
  OMA.S_oeis_a223552.conjecture
