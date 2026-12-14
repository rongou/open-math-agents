import OMAStatements.S_oeis_a253130
import Mathlib
open PowerSeries

namespace Med253130
open Finset
def cnt (m : ℕ) (Q : (Fin m → ℕ) → Prop) [DecidablePred Q] (k : ℕ) : ℕ :=
  (univ.filter fun y : Fin m → Fin k => Function.Surjective y ∧ Q (fun i => (y i).val)).card

theorem fib (m N : ℕ) (Q : (Fin m → ℕ) → Prop) [DecidablePred Q]
    (hQ : ∀ x y : Fin m → ℕ, (∀ i j, x i < x j ↔ y i < y j) → (Q x ↔ Q y))
    (S : Finset (Fin N)) :
    cnt m Q S.card =
    ((univ.filter fun x : Fin m → Fin N => Q (fun i => (x i).val)).filter
      fun x => univ.image x = S).card := by
  have hlt : ∀ a b : Fin S.card,
      ((S.orderEmbOfFin rfl a : Fin N).val < (S.orderEmbOfFin rfl b : Fin N).val) ↔
        a.val < b.val := by
    intro a b
    show (S.orderEmbOfFin rfl a) < (S.orderEmbOfFin rfl b) ↔ a < b
    exact OrderEmbedding.lt_iff_lt _
  unfold cnt
  refine Finset.card_bij (fun y _ i => S.orderEmbOfFin rfl (y i)) ?_ ?_ ?_
  · intro y hy
    obtain ⟨-, hsurj, hq⟩ := Finset.mem_filter.1 hy
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · exact (hQ (fun i => ((S.orderEmbOfFin rfl (y i) : Fin N)).val) (fun i => (y i).val)
        (fun i j => hlt (y i) (y j))).2 hq
    · ext s
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact Finset.orderEmbOfFin_mem S rfl (y i)
      · intro hs
        have h2 : s ∈ Set.range (S.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hs
        obtain ⟨j, rfl⟩ := h2
        obtain ⟨i, rfl⟩ := hsurj j
        exact ⟨i, rfl⟩
  · intro y1 _ y2 _ h
    funext i
    exact (S.orderEmbOfFin rfl).injective (congrFun h i)
  · intro x hx
    obtain ⟨hx1, himg⟩ := Finset.mem_filter.1 hx
    obtain ⟨-, hq⟩ := Finset.mem_filter.1 hx1
    have hmem : ∀ i, ∃ j, S.orderEmbOfFin rfl j = x i := by
      intro i
      have h1 : x i ∈ S := by
        rw [← himg]; exact Finset.mem_image_of_mem x (Finset.mem_univ i)
      have h2 : x i ∈ Set.range (S.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact h1
      exact h2
    choose y hy using hmem
    refine ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, funext hy⟩
    · intro j
      have h1 : S.orderEmbOfFin rfl j ∈ univ.image x := by
        rw [himg]; exact Finset.orderEmbOfFin_mem S rfl j
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h1
      exact ⟨i, (S.orderEmbOfFin rfl).injective ((hy i).trans hi)⟩
    · refine (hQ (fun i => (x i).val) (fun i => (y i).val) (fun i j => ?_)).1 hq
      have h3 := hlt (y i) (y j)
      rw [hy i, hy j] at h3
      exact h3

/-- an order-pattern property is counted by a sum of binomials -/
theorem pattern_count (m N : ℕ) (Q : (Fin m → ℕ) → Prop) [DecidablePred Q]
    (hQ : ∀ x y : Fin m → ℕ, (∀ i j, x i < x j ↔ y i < y j) → (Q x ↔ Q y)) :
    (univ.filter fun x : Fin m → Fin N => Q (fun i => (x i).val)).card =
      ∑ k ∈ range (N + 1), N.choose k * cnt m Q k := by
  have h1 := Finset.card_eq_sum_card_fiberwise (f := fun x : Fin m → Fin N => univ.image x)
    (s := univ.filter fun x : Fin m → Fin N => Q (fun i => (x i).val))
    (t := (univ : Finset (Fin N)).powerset)
    (fun x _ => Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.subset_univ _)))
  rw [h1]
  have h2 : ∀ S ∈ (univ : Finset (Fin N)).powerset,
      ((univ.filter fun x : Fin m → Fin N => Q (fun i => (x i).val)).filter
        fun x => univ.image x = S).card = cnt m Q S.card :=
    fun S _ => (fib m N Q hQ S).symm
  rw [Finset.sum_congr rfl h2, Finset.sum_powerset_apply_card]
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem cnt_zero (m : ℕ) (Q : (Fin m → ℕ) → Prop) [DecidablePred Q] (k : ℕ) (hk : m < k) :
    cnt m Q k = 0 := by
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro y - ⟨hs, -⟩
  have h := Fintype.card_le_of_surjective y hs
  simp only [Fintype.card_fin] at h
  omega


/-- a plain sum `f 0 + ... + f (k - 1)`, cheap for the kernel to evaluate -/
def sumTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumTo f k + f k

theorem sumTo_eq (f : ℕ → ℕ) (k : ℕ) : sumTo f k = ∑ a ∈ range k, f a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Finset.sum_range_succ, ← ih]; rfl

/-- number of lists of `m` values below `k` passing the test `B`, by direct recursion -/
def cntL : (m : ℕ) → (k : ℕ) → (B : List ℕ → Bool) → ℕ
  | 0, _, B => cond (B []) 1 0
  | m + 1, k, B => sumTo (fun a => cntL m k (fun l => B (a :: l))) k

theorem linkL : ∀ (m k : ℕ) (B : List ℕ → Bool),
    (univ.filter fun x : Fin m → Fin k => B (List.ofFn fun i => (x i).val) = true).card =
      cntL m k B
  | 0, k, B => by
    cases h : B [] <;> simp [cntL, h]
  | m + 1, k, B => by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Fin (m + 1) → Fin k => x 0)
      (t := univ) (fun x _ => Finset.mem_coe.2 (Finset.mem_univ _))]
    have hf : ∀ b : Fin k,
        (filter (fun x => x 0 = b)
          (univ.filter fun x : Fin (m + 1) → Fin k =>
            B (List.ofFn fun i => (x i).val) = true)).card =
        cntL m k (fun l => B (b.val :: l)) := by
      intro b
      rw [← linkL m k (fun l => B (b.val :: l))]
      refine Finset.card_bij (fun x _ => fun i => x i.succ) ?_ ?_ ?_
      · intro x hx
        obtain ⟨hx1, hx0⟩ := Finset.mem_filter.1 hx
        obtain ⟨-, hp⟩ := Finset.mem_filter.1 hx1
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rw [List.ofFn_succ, hx0] at hp
        exact hp
      · intro x1 h1 x2 h2 h
        have a1 := (Finset.mem_filter.1 h1).2
        have a2 := (Finset.mem_filter.1 h2).2
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact a1.trans a2.symm
        · exact congrFun h j
      · intro t ht
        obtain ⟨-, hp⟩ := Finset.mem_filter.1 ht
        refine ⟨Fin.cons b t, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩, ?_⟩
        · rw [List.ofFn_succ]
          simpa using hp
        · simp
        · funext i
          simp
    rw [Finset.sum_congr rfl (fun b _ => hf b)]
    show _ = sumTo _ k
    rw [sumTo_eq,
      ← Fin.sum_univ_eq_sum_range (fun a => cntL m k (fun l => B (a :: l))) k]



def medN (a b c : ℕ) : ℕ := max (min a b) (min (max a b) c)

/-- the position of the median among three positions -/
def medI (x : Fin 4 → ℕ) (i j k : Fin 4) : Fin 4 :=
  if (x j ≤ x i ∧ x i ≤ x k) ∨ (x k ≤ x i ∧ x i ≤ x j) then i
  else if (x i ≤ x j ∧ x j ≤ x k) ∨ (x k ≤ x j ∧ x j ≤ x i) then j else k

theorem med_eq (x : Fin 4 → ℕ) (i j k : Fin 4) : medN (x i) (x j) (x k) = x (medI x i j k) := by
  unfold medN medI
  split_ifs <;> omega

def Q (x : Fin 4 → ℕ) : Prop := medN (x 0) (x 1) (x 2) = medN (x 1) (x 2) (x 3)

instance Q_dec : DecidablePred Q := fun x => by
  unfold Q
  infer_instance

theorem hQ (x y : Fin 4 → ℕ) (h : ∀ i j, x i < x j ↔ y i < y j) : Q x ↔ Q y := by
  have hl : ∀ i j, x i ≤ x j ↔ y i ≤ y j := fun i j => by
    have := h j i
    omega
  have he : ∀ i j, x i = x j ↔ y i = y j := fun i j => by
    have h1 := h i j
    have h2 := h j i
    omega
  have hI : ∀ i j k, medI x i j k = medI y i j k := fun i j k => by
    unfold medI
    simp only [hl]
  unfold Q
  rw [med_eq x 0 1 2, med_eq x 1 2 3, med_eq y 0 1 2, med_eq y 1 2 3, hI 0 1 2, hI 1 2 3]
  exact he _ _

def K (N : ℕ) : ℕ := (univ.filter fun x : Fin 4 → Fin N => Q (fun i => (x i).val)).card

theorem med_val {q : ℕ} (a b c : Fin q) :
    (OMA.S_oeis_a253130.median a b c).val = medN a.val b.val c.val := by
  unfold OMA.S_oeis_a253130.median medN
  have hmx : ∀ u v : Fin q, (max u v).val = max u.val v.val :=
    fun u v => (Fin.val_strictMono.monotone).map_max
  have hmn : ∀ u v : Fin q, (min u v).val = min u.val v.val :=
    fun u v => (Fin.val_strictMono.monotone).map_min
  simp only [hmx, hmn]

theorem acc_iff {q : ℕ} (w : Fin 4 → Fin q) : OMA.S_oeis_a253130.accepted w = true ↔ Q (fun i => (w i).val) := by
  unfold OMA.S_oeis_a253130.accepted
  rw [decide_eq_true_eq]
  show _ ↔ medN (w 0).val (w 1).val (w 2).val = medN (w 1).val (w 2).val (w 3).val
  constructor
  · intro h
    have h' := congrArg Fin.val h
    rw [med_val, med_val] at h'
    exact h'
  · intro h
    apply Fin.ext
    rw [med_val, med_val]
    exact h

theorem count_eq (n : ℕ) : OMA.S_oeis_a253130.count n = ((K (n + 1) : ℕ) : ℚ) := by
  unfold OMA.S_oeis_a253130.count OMA.S_oeis_a253130.words K
  exact congrArg (fun s : Finset (Fin 4 → Fin (n + 1)) => ((s.card : ℕ) : ℚ))
    (Finset.filter_congr (fun w _ => acc_iff w))

def B : List ℕ → Bool
  | [a, b, c, d] => decide (medN a b c = medN b c d)
  | _ => false

theorem hQB (x : Fin 4 → ℕ) : Q x ↔ B (List.ofFn x) = true := by
  have e : List.ofFn x = [x 0, x 1, x 2, x 3] := by
    rfl
  rw [e]
  show Q x ↔ decide (medN (x 0) (x 1) (x 2) = medN (x 1) (x 2) (x 3)) = true
  rw [decide_eq_true_eq]
  exact Iff.rfl

theorem Kt (N : ℕ) : K N = cntL 4 N B := by
  rw [← linkL]
  unfold K
  exact congrArg Finset.card (Finset.filter_congr fun x _ => hQB _)

theorem KS (N : ℕ) : K N = ∑ k ∈ range (N + 1), N.choose k * cnt 4 Q k :=
  pattern_count 4 N Q hQ

theorem A0 : cntL 4 0 B = 0 := by decide +kernel
theorem A1 : cntL 4 1 B = 1 := by decide +kernel
theorem A2 : cntL 4 2 B = 12 := by decide +kernel
theorem A3 : cntL 4 3 B = 53 := by decide +kernel
theorem A4 : cntL 4 4 B = 152 := by decide +kernel

theorem cg0 : cnt 4 Q 0 = 0 := by
  have h := KS 0
  rw [show K 0 = 0 from (Kt 0).trans A0] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, show Nat.choose 0 0 = 1 from by decide] at h
  omega

theorem cg1 : cnt 4 Q 1 = 1 := by
  have h := KS 1
  rw [show K 1 = 1 from (Kt 1).trans A1] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0, show Nat.choose 1 0 = 1 from by decide, show Nat.choose 1 1 = 1 from by decide] at h
  omega

theorem cg2 : cnt 4 Q 2 = 10 := by
  have h := KS 2
  rw [show K 2 = 12 from (Kt 2).trans A2] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0, cg1, show Nat.choose 2 0 = 1 from by decide, show Nat.choose 2 1 = 2 from by decide, show Nat.choose 2 2 = 1 from by decide] at h
  omega

theorem cg3 : cnt 4 Q 3 = 20 := by
  have h := KS 3
  rw [show K 3 = 53 from (Kt 3).trans A3] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0, cg1, cg2, show Nat.choose 3 0 = 1 from by decide, show Nat.choose 3 1 = 3 from by decide, show Nat.choose 3 2 = 3 from by decide, show Nat.choose 3 3 = 1 from by decide] at h
  omega

theorem cg4 : cnt 4 Q 4 = 8 := by
  have h := KS 4
  rw [show K 4 = 152 from (Kt 4).trans A4] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0, cg1, cg2, cg3, show Nat.choose 4 0 = 1 from by decide, show Nat.choose 4 1 = 4 from by decide, show Nat.choose 4 2 = 6 from by decide, show Nat.choose 4 3 = 4 from by decide, show Nat.choose 4 4 = 1 from by decide] at h
  omega

theorem K_sum (N : ℕ) : K N = N.choose 0 * 0 + N.choose 1 * 1 + N.choose 2 * 10 + N.choose 3 * 20 + N.choose 4 * 8 := by
  rw [KS]
  have e1 : ∑ k ∈ range (N + 1), N.choose k * cnt 4 Q k =
      ∑ k ∈ range (N + 6), N.choose k * cnt 4 Q k := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) (fun k _ hk => ?_)
    have hk' : N < k := by
      have := mt Finset.mem_range.2 hk
      omega
    rw [Nat.choose_eq_zero_of_lt hk', Nat.zero_mul]
  have e2 : ∑ k ∈ range 5, N.choose k * cnt 4 Q k =
      ∑ k ∈ range (N + 6), N.choose k * cnt 4 Q k := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) (fun k _ hk => ?_)
    have hk' : 4 < k := by
      have := mt Finset.mem_range.2 hk
      omega
    rw [cnt_zero 4 Q k hk', Nat.mul_zero]
  rw [e1, ← e2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0, cg1, cg2, cg3, cg4]
  ring

theorem ch1 (N : ℕ) : (1 : ℤ) * (N.choose 1 : ℤ) = N := by
  rw [Nat.choose_one_right, one_mul]

theorem ch2 (N : ℕ) : 2 * (N.choose 2 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (N + 1).choose 2 = N.choose 1 + N.choose 2 := Nat.choose_succ_succ' N 1
    have h1 := ch1 N
    rw [e]
    push_cast
    linarith

theorem ch3 (N : ℕ) : 6 * (N.choose 3 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (N + 1).choose 3 = N.choose 2 + N.choose 3 := Nat.choose_succ_succ' N 2
    have h1 := ch2 N
    rw [e]
    push_cast
    linarith

theorem ch4 (N : ℕ) : 24 * (N.choose 4 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) * ((N : ℤ) - 3) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (N + 1).choose 4 = N.choose 3 + N.choose 4 := Nat.choose_succ_succ' N 3
    have h1 := ch3 N
    rw [e]
    push_cast
    linarith

theorem hF (N : ℕ) : 24 * ((K N : ℕ) : ℤ) =
    0 + 24 * ((N : ℤ)) + 120 * ((N : ℤ) * ((N : ℤ) - 1)) + 80 * ((N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2)) + 8 * ((N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) * ((N : ℤ) - 3)) := by
  have ha : ((K N : ℕ) : ℤ) = (N.choose 0 : ℤ) * 0 + (N.choose 1 : ℤ) * 1 + (N.choose 2 : ℤ) * 10 + (N.choose 3 : ℤ) * 20 + (N.choose 4 : ℤ) * 8 := by
    rw [K_sum]
    push_cast
    ring
  have h0 : (N.choose 0 : ℤ) = 1 := by simp
  linear_combination 24 * ha + 0 * h0 + 24 * ch1 N + 120 * ch2 N + 80 * ch3 N + 8 * ch4 N

theorem hc (n : ℕ) : OMA.S_oeis_a253130.count n = ((n : ℚ) ^ 4 + 8 * n ^ 3 + 14 * n ^ 2 + 10 * n + 3) / 3 := by
  rw [count_eq]
  have h' := congrArg (Int.cast : ℤ → ℚ) (hF (n + 1))
  push_cast at h' ⊢
  linear_combination (1 / 24 : ℚ) * h'

theorem ht (m : ℕ) : OMA.S_oeis_a253130.terms (m + 1) = OMA.S_oeis_a253130.count (m + 1) := rfl

theorem t0 : OMA.S_oeis_a253130.terms 0 = 0 := rfl

theorem hrec (n : ℕ) : OMA.S_oeis_a253130.terms (n + 6) = 5 * OMA.S_oeis_a253130.terms (n + 5) - 10 * OMA.S_oeis_a253130.terms (n + 4) +
    10 * OMA.S_oeis_a253130.terms (n + 3) - 5 * OMA.S_oeis_a253130.terms (n + 2) + OMA.S_oeis_a253130.terms (n + 1) := by
  rw [show n + 6 = n + 5 + 1 from rfl, show n + 5 = n + 4 + 1 from rfl, show n + 4 = n + 3 + 1 from rfl,
    show n + 3 = n + 2 + 1 from rfl, show n + 2 = n + 1 + 1 from rfl]
  simp only [ht, hc]
  push_cast
  ring

theorem t1 : OMA.S_oeis_a253130.terms 1 = 12 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, ht, hc]
  norm_num
theorem t2 : OMA.S_oeis_a253130.terms 2 = 53 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, ht, hc]
  norm_num
theorem t3 : OMA.S_oeis_a253130.terms 3 = 152 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, ht, hc]
  norm_num
theorem t4 : OMA.S_oeis_a253130.terms 4 = 345 := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, ht, hc]
  norm_num
theorem t5 : OMA.S_oeis_a253130.terms 5 = 676 := by
  rw [show (5 : ℕ) = 4 + 1 from rfl, ht, hc]
  norm_num

theorem key (n : ℕ) : OMA.S_oeis_a253130.terms n
      + (-5) * (if 1 ≤ n then OMA.S_oeis_a253130.terms (n - 1) else 0)
      + (10) * (if 2 ≤ n then OMA.S_oeis_a253130.terms (n - 2) else 0)
      + (-10) * (if 3 ≤ n then OMA.S_oeis_a253130.terms (n - 3) else 0)
      + (5) * (if 4 ≤ n then OMA.S_oeis_a253130.terms (n - 4) else 0)
      + (-1) * (if 5 ≤ n then OMA.S_oeis_a253130.terms (n - 5) else 0)
      = (12) * (if n = 1 then 1 else 0) + (-7) * (if n = 2 then 1 else 0) + (7) * (if n = 3 then 1 else 0) + (-5) * (if n = 4 then 1 else 0) + (1) * (if n = 5 then 1 else 0) := by
  by_cases hn : n < 6
  · obtain rfl | rfl | rfl | rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    · norm_num [t0]
    · norm_num [t1, t0]
    · norm_num [t2, t1, t0]
    · norm_num [t3, t2, t1, t0]
    · norm_num [t4, t3, t2, t1, t0]
    · norm_num [t5, t4, t3, t2, t1, t0]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    simp only [if_pos (show 1 ≤ m + 6 by omega), if_pos (show 2 ≤ m + 6 by omega), if_pos (show 3 ≤ m + 6 by omega), if_pos (show 4 ≤ m + 6 by omega), if_pos (show 5 ≤ m + 6 by omega), if_neg (show ¬m + 6 = 1 by omega), if_neg (show ¬m + 6 = 2 by omega), if_neg (show ¬m + 6 = 3 by omega), if_neg (show ¬m + 6 = 4 by omega), if_neg (show ¬m + 6 = 5 by omega)]
    rw [show m + 6 - 1 = m + 5 from by omega, show m + 6 - 2 = m + 4 from by omega, show m + 6 - 3 = m + 3 from by omega, show m + 6 - 4 = m + 2 from by omega, show m + 6 - 5 = m + 1 from by omega]
    linear_combination hrec m

end Med253130

theorem OMA.solution : type_of% @OMA.S_oeis_a253130.main := by
  refine ⟨Med253130.hc, Med253130.hrec, ?_⟩
  show (1 - X) ^ 5 * mk OMA.S_oeis_a253130.terms = (X * (3 - X) * (4 - X + 2 * X ^ 2 - X ^ 3) : PowerSeries ℚ)
  have km10 : (C (-10 : ℚ) : PowerSeries ℚ) = (-10 : PowerSeries ℚ) := by
    rw [map_neg]
    first
      | exact congrArg Neg.neg (map_ofNat _ _)
      | exact congrArg Neg.neg (map_ofNat C _)
      | exact_mod_cast congrArg Neg.neg (map_natCast (C (R := ℚ)) 10)
      | norm_num
  have km7 : (C (-7 : ℚ) : PowerSeries ℚ) = (-7 : PowerSeries ℚ) := by
    rw [map_neg]
    first
      | exact congrArg Neg.neg (map_ofNat _ _)
      | exact congrArg Neg.neg (map_ofNat C _)
      | exact_mod_cast congrArg Neg.neg (map_natCast (C (R := ℚ)) 7)
      | norm_num
  have km5 : (C (-5 : ℚ) : PowerSeries ℚ) = (-5 : PowerSeries ℚ) := by
    rw [map_neg]
    first
      | exact congrArg Neg.neg (map_ofNat _ _)
      | exact congrArg Neg.neg (map_ofNat C _)
      | exact_mod_cast congrArg Neg.neg (map_natCast (C (R := ℚ)) 5)
      | norm_num
  have km1 : (C (-1 : ℚ) : PowerSeries ℚ) = (-1 : PowerSeries ℚ) := by simp
  have k1 : (C (1 : ℚ) : PowerSeries ℚ) = (1 : PowerSeries ℚ) := by simp
  have k5 : (C (5 : ℚ) : PowerSeries ℚ) = (5 : PowerSeries ℚ) := by
    first
      | exact map_ofNat _ _
      | exact map_ofNat C _
      | exact_mod_cast map_natCast (C (R := ℚ)) 5
      | norm_num
  have k7 : (C (7 : ℚ) : PowerSeries ℚ) = (7 : PowerSeries ℚ) := by
    first
      | exact map_ofNat _ _
      | exact map_ofNat C _
      | exact_mod_cast map_natCast (C (R := ℚ)) 7
      | norm_num
  have k10 : (C (10 : ℚ) : PowerSeries ℚ) = (10 : PowerSeries ℚ) := by
    first
      | exact map_ofNat _ _
      | exact map_ofNat C _
      | exact_mod_cast map_natCast (C (R := ℚ)) 10
      | norm_num
  have k12 : (C (12 : ℚ) : PowerSeries ℚ) = (12 : PowerSeries ℚ) := by
    first
      | exact map_ofNat _ _
      | exact map_ofNat C _
      | exact_mod_cast map_natCast (C (R := ℚ)) 12
      | norm_num
  have el : (1 - X) ^ 5 * mk OMA.S_oeis_a253130.terms
      = C (1 : ℚ) * mk OMA.S_oeis_a253130.terms
      + C (-5 : ℚ) * (mk OMA.S_oeis_a253130.terms * X ^ 1)
      + C (10 : ℚ) * (mk OMA.S_oeis_a253130.terms * X ^ 2)
      + C (-10 : ℚ) * (mk OMA.S_oeis_a253130.terms * X ^ 3)
      + C (5 : ℚ) * (mk OMA.S_oeis_a253130.terms * X ^ 4)
      + C (-1 : ℚ) * (mk OMA.S_oeis_a253130.terms * X ^ 5) := by
    simp only [km10, km7, km5, km1, k1, k5, k7, k10, k12]
    ring
  have er : (X * (3 - X) * (4 - X + 2 * X ^ 2 - X ^ 3) : PowerSeries ℚ)
      = C (12 : ℚ) * X ^ 1 + C (-7 : ℚ) * X ^ 2 + C (7 : ℚ) * X ^ 3 + C (-5 : ℚ) * X ^ 4 + C (1 : ℚ) * X ^ 5 := by
    simp only [km10, km7, km5, km1, k1, k5, k7, k10, k12]
    ring
  rw [el, er]
  ext n
  simp only [map_add, coeff_C_mul]
  simp only [coeff_mul_X_pow', coeff_mk, coeff_X_pow]
  linear_combination Med253130.key n
