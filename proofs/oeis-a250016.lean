import OMAStatements.S_oeis_a250016
import Mathlib



namespace Mine.S_oeis_a250016

/-- `ilt x v` is `1` when `x < v`, else `0`. -/
def ilt (x v : ℕ) : ℕ := if x < v then 1 else 0

/-- `ile x v` is `1` when `x ≤ v`, else `0`. -/
def ile (x v : ℕ) : ℕ := if x ≤ v then 1 else 0

/-- `PP6 w.. v`: at most 2 of the window's values are below `v` and at least 4 are at most `v`. -/
def PP6 (w0 w1 w2 w3 w4 w5 v : ℕ) : Prop :=
  ilt w0 v + ilt w1 v + ilt w2 v + ilt w3 v + ilt w4 v + ilt w5 v ≤ 2 ∧
    4 ≤ ile w0 v + ile w1 v + ile w2 v + ile w3 v + ile w4 v + ile w5 v

instance (w0 w1 w2 w3 w4 w5 v : ℕ) : Decidable (PP6 w0 w1 w2 w3 w4 w5 v) :=
  inferInstanceAs (Decidable (ilt w0 v + ilt w1 v + ilt w2 v + ilt w3 v + ilt w4 v + ilt w5 v ≤ 2 ∧
    4 ≤ ile w0 v + ile w1 v + ile w2 v + ile w3 v + ile w4 v + ile w5 v))

/-- the window is not a hit: no entry `v` of it satisfies `PP6` -/
def GP (w0 w1 w2 w3 w4 w5 : ℕ) : Prop :=
  ¬PP6 w0 w1 w2 w3 w4 w5 w0 ∧
    ¬PP6 w0 w1 w2 w3 w4 w5 w1 ∧
    ¬PP6 w0 w1 w2 w3 w4 w5 w2 ∧
    ¬PP6 w0 w1 w2 w3 w4 w5 w3 ∧
    ¬PP6 w0 w1 w2 w3 w4 w5 w4 ∧
    ¬PP6 w0 w1 w2 w3 w4 w5 w5

instance (w0 w1 w2 w3 w4 w5 : ℕ) : Decidable (GP w0 w1 w2 w3 w4 w5) :=
  inferInstanceAs (Decidable (¬PP6 w0 w1 w2 w3 w4 w5 w0 ∧
    ¬PP6 w0 w1 w2 w3 w4 w5 w1 ∧
    ¬PP6 w0 w1 w2 w3 w4 w5 w2 ∧
    ¬PP6 w0 w1 w2 w3 w4 w5 w3 ∧
    ¬PP6 w0 w1 w2 w3 w4 w5 w4 ∧
    ¬PP6 w0 w1 w2 w3 w4 w5 w5))

/-- the array condition, window by window -/
def Q (x : Fin 7 → ℕ) : Prop :=
  GP (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧
    GP (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)

instance : DecidablePred Q := fun x => by unfold Q; infer_instance

/-- `a n` = number of arrays `x : Fin 7 → Fin (n + 1)` in which no window of 6 consecutive
entries is a hit. -/
def a (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin 7 → Fin (n + 1))).filter fun x =>
    Q (fun i => (x i).val)).card

/-- The closed form and Colin Barker's conjectures for A250016: the closed form, the linear
recurrence for `n > 8`, and the g.f.
`x*(20 + 360*x + 1600*x^2 + 2200*x^3 + 780*x^4 + 80*x^5 + 0*x^6 + 0*x^7) / (1 - x)^8`. -/
def MainProp : Prop :=
    (∀ n : ℕ, 5040 * (a n : ℤ) =
      5040 * (n : ℤ) ^ 7 + 10080 * (n : ℤ) ^ 6 + 20160 * (n : ℤ) ^ 5 + 25200 * (n : ℤ) ^ 4 + 28560 * (n : ℤ) ^ 3 + 15120 * (n : ℤ) ^ 2 + -3360 * (n : ℤ) + 0) ∧
    (∀ n : ℕ, 8 < n →
      (a n : ℤ) = 8 * a (n - 1) - 28 * a (n - 2) + 56 * a (n - 3) - 70 * a (n - 4) + 56 * a (n - 5) - 28 * a (n - 6) + 8 * a (n - 7) - a (n - 8)) ∧
    (1 - PowerSeries.X) ^ 8 * PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) =
      PowerSeries.X * (20 + 360 * PowerSeries.X + 1600 * PowerSeries.X ^ 2 + 2200 * PowerSeries.X ^ 3 + 780 * PowerSeries.X ^ 4 + 80 * PowerSeries.X ^ 5 + 0 * PowerSeries.X ^ 6 + 0 * PowerSeries.X ^ 7)


end Mine.S_oeis_a250016


namespace A250016
open Finset
/-- number of surjective arrays onto `Fin k` with the property `Q` -/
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


/-- the pattern condition -/
def Q (x : Fin 7 → ℕ) : Prop := Mine.S_oeis_a250016.Q x

instance : DecidablePred Q := fun x => by unfold Q; infer_instance

open Mine.S_oeis_a250016 (ile ilt PP6 GP)

theorem hQ (x y : Fin 7 → ℕ) (h : ∀ i j, x i < x j ↔ y i < y j) : Q x ↔ Q y := by
  unfold Q Mine.S_oeis_a250016.Q GP PP6 ile ilt
  simp only [← not_lt, h]

theorem char (n : ℕ) (x : Fin 7 → Fin (n + 1)) :
    (Mine.S_oeis_a250016.Q (fun i => (x i).val)) ↔
      Q (fun i => (x i).val) := Iff.rfl

theorem ieq (x v : ℕ) (h : ¬v = x) : ile x v = ilt x v := by
  unfold ile ilt
  split_ifs <;> omega

theorem cand6 (w0 w1 w2 w3 w4 w5 v : ℕ) (h : PP6 w0 w1 w2 w3 w4 w5 v) :
    v = w0 ∨ v = w1 ∨ v = w2 ∨ v = w3 ∨ v = w4 ∨ v = w5 := by
  by_contra hn
  simp only [not_or] at hn
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hn
  have e0 := ieq w0 v h0
  have e1 := ieq w1 v h1
  have e2 := ieq w2 v h2
  have e3 := ieq w3 v h3
  have e4 := ieq w4 v h4
  have e5 := ieq w5 v h5
  unfold PP6 at h
  omega

theorem GP_iff (w0 w1 w2 w3 w4 w5 : ℕ) : GP w0 w1 w2 w3 w4 w5 ↔ ∀ v, ¬PP6 w0 w1 w2 w3 w4 w5 v := by
  constructor
  · intro hG v hv
    unfold GP at hG
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hG
    rcases cand6 w0 w1 w2 w3 w4 w5 v hv with e | e | e | e | e | e
    · rw [e] at hv; exact h0 hv
    · rw [e] at hv; exact h1 hv
    · rw [e] at hv; exact h2 hv
    · rw [e] at hv; exact h3 hv
    · rw [e] at hv; exact h4 hv
    · rw [e] at hv; exact h5 hv
  · intro h
    unfold GP
    exact ⟨h _, h _, h _, h _, h _, h _⟩

/-- the same counts with boolean tests, for the kernel -/
def bl (x v : ℕ) : ℕ := cond (Nat.blt x v) 1 0
def be (x v : ℕ) : ℕ := cond (Nat.ble x v) 1 0

theorem bl_eq (x v : ℕ) : bl x v = ilt x v := by
  unfold bl ilt
  by_cases h : x < v
  · have e : Nat.blt x v = true := by rw [Nat.blt_eq]; exact h
    rw [if_pos h, e]
    rfl
  · have e : Nat.blt x v = false := by rw [← Bool.not_eq_true, Nat.blt_eq]; exact h
    rw [if_neg h, e]
    rfl

theorem be_eq (x v : ℕ) : be x v = ile x v := by
  unfold be ile
  by_cases h : x ≤ v
  · have e : Nat.ble x v = true := by rw [Nat.ble_eq]; exact h
    rw [if_pos h, e]
    rfl
  · have e : Nat.ble x v = false := by rw [← Bool.not_eq_true, Nat.ble_eq]; exact h
    rw [if_neg h, e]
    rfl

def pb (a b c d e f v : ℕ) : Bool :=
  Nat.ble (bl a v + bl b v + bl c v + bl d v + bl e v + bl f v) 2 &&
    Nat.ble 4 (be a v + be b v + be c v + be d v + be e v + be f v)

theorem pb_iff (a b c d e f v : ℕ) : pb a b c d e f v = true ↔ PP6 a b c d e f v := by
  unfold pb PP6
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]
  simp only [bl_eq, be_eq]

/-- the window is a hit (boolean) -/
def hitb (a b c d e f : ℕ) : Bool :=
  pb a b c d e f a || pb a b c d e f b || pb a b c d e f c || pb a b c d e f d || pb a b c d e f e || pb a b c d e f f

theorem hitb_iff (a b c d e f : ℕ) : hitb a b c d e f = true ↔ ¬GP a b c d e f := by
  unfold hitb GP
  simp only [Bool.or_eq_true, pb_iff]
  tauto

/-- the window is forbidden (boolean) -/
def bad (a b c d e f : ℕ) : Bool := hitb a b c d e f

theorem bad_iff (a b c d e f : ℕ) : bad a b c d e f = false ↔ GP a b c d e f := by
  unfold bad
  rw [← Bool.not_eq_true, hitb_iff, not_not]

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

/-- which lists of values are still allowed after the 5 elements before them -/
def R : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | _, _, _, _, _, [] => true
  | s0, s1, s2, s3, s4, d :: t => !(bad s0 s1 s2 s3 s4 d) && R s1 s2 s3 s4 d t

/-- the test on a whole list -/
def B0 : List ℕ → Bool
  | s0 :: s1 :: s2 :: s3 :: s4 :: t => R s0 s1 s2 s3 s4 t
  | _ => true

theorem sumTo_congr (f g : ℕ → ℕ) (k : ℕ) (h : ∀ a, a < k → f a = g a) : sumTo f k = sumTo g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show sumTo f k + f k = sumTo g k + g k
    rw [ih (fun a ha => h a (Nat.lt_succ_of_lt ha)), h k (Nat.lt_succ_self k)]

theorem sumTo_zero (k : ℕ) : sumTo (fun _ => 0) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ihk => show sumTo (fun _ => 0) k + 0 = 0; rw [ihk]

theorem cntL_false (m k : ℕ) : cntL m k (fun _ => false) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show sumTo (fun _ => cntL m k (fun _ => false)) k = 0
    rw [ih]
    exact sumTo_zero k

/-- a table of depth 5 built from a function -/
def mkT (k : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : List (List (List (List (List ℕ)))) :=
  (List.range k).map fun s0 => (List.range k).map fun s1 => (List.range k).map fun s2 => (List.range k).map fun s3 => (List.range k).map fun s4 => f s0 s1 s2 s3 s4

def look (T : List (List (List (List (List ℕ))))) (s0 s1 s2 s3 s4 : ℕ) : ℕ := (((((T.getD s0 []).getD s1 []).getD s2 []).getD s3 []).getD s4 0)

theorem look_mkT (k : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (s0 s1 s2 s3 s4 : ℕ) (hs0 : s0 < k) (hs1 : s1 < k) (hs2 : s2 < k) (hs3 : s3 < k) (hs4 : s4 < k) :
    look (mkT k f) s0 s1 s2 s3 s4 = f s0 s1 s2 s3 s4 := by
  simp [look, mkT, List.getD_eq_getElem?_getD, hs0, hs1, hs2, hs3, hs4]

/-- the table of counts -/
def tab (k : ℕ) : ℕ → List (List (List (List (List ℕ))))
  | 0 => mkT k fun _ _ _ _ _ => 1
  | m + 1 => mkT k fun s0 s1 s2 s3 s4 => sumTo (fun d => cond (bad s0 s1 s2 s3 s4 d) 0 (look (tab k m) s1 s2 s3 s4 d)) k

theorem dp (k : ℕ) : ∀ (m s0 s1 s2 s3 s4 : ℕ), s0 < k → s1 < k → s2 < k → s3 < k → s4 < k →
    cntL m k (R s0 s1 s2 s3 s4) = look (tab k m) s0 s1 s2 s3 s4
  | 0, s0, s1, s2, s3, s4, hs0, hs1, hs2, hs3, hs4 => by
    rw [show tab k 0 = mkT k fun _ _ _ _ _ => 1 from rfl, look_mkT k _ s0 s1 s2 s3 s4 hs0 hs1 hs2 hs3 hs4]
    rfl
  | m + 1, s0, s1, s2, s3, s4, hs0, hs1, hs2, hs3, hs4 => by
    rw [show tab k (m + 1) = mkT k fun s0 s1 s2 s3 s4 =>
      sumTo (fun d => cond (bad s0 s1 s2 s3 s4 d) 0 (look (tab k m) s1 s2 s3 s4 d)) k from rfl,
      look_mkT k _ s0 s1 s2 s3 s4 hs0 hs1 hs2 hs3 hs4]
    show sumTo (fun d => cntL m k (fun t => R s0 s1 s2 s3 s4 (d :: t))) k = _
    refine sumTo_congr _ _ k (fun d hd => ?_)
    show cntL m k (fun t => !(bad s0 s1 s2 s3 s4 d) && R s1 s2 s3 s4 d t) = _
    cases bad s0 s1 s2 s3 s4 d
    · show cntL m k (fun t => R s1 s2 s3 s4 d t) = look (tab k m) s1 s2 s3 s4 d
      exact dp k m s1 s2 s3 s4 d hs1 hs2 hs3 hs4 hd
    · exact cntL_false m k

/-- the total read off the table -/
def tot (k m : ℕ) : ℕ :=
  sumTo (fun s0 => sumTo (fun s1 => sumTo (fun s2 => sumTo (fun s3 => sumTo (fun s4 => look (tab k m) s0 s1 s2 s3 s4) k) k) k) k) k

theorem cnt_total (m k : ℕ) : cntL (m + 5) k B0 = tot k m := by
  show sumTo (fun s0 => sumTo (fun s1 => sumTo (fun s2 => sumTo (fun s3 => sumTo (fun s4 => cntL m k (fun t => R s0 s1 s2 s3 s4 t)) k) k) k) k) k = _
  exact sumTo_congr _ _ k (fun s0 hs0 => sumTo_congr _ _ k (fun s1 hs1 => sumTo_congr _ _ k (fun s2 hs2 => sumTo_congr _ _ k (fun s3 hs3 => sumTo_congr _ _ k (fun s4 hs4 => dp k m s0 s1 s2 s3 s4 hs0 hs1 hs2 hs3 hs4)))))

theorem hQB (x : Fin 7 → ℕ) : Q x ↔ B0 (List.ofFn x) = true := by
  have e : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5, x 6] := by
    rfl
  rw [e]
  simp only [B0, R, Bool.and_eq_true, Bool.not_eq_true', bad_iff, and_true]
  exact Iff.rfl

theorem linkQ (k : ℕ) :
    (univ.filter fun x : Fin 7 → Fin k => Q (fun i => (x i).val)).card = cntL 7 k B0 := by
  rw [← linkL]
  exact congrArg Finset.card (Finset.filter_congr fun x _ => hQB _)

theorem cnt_totalQ (k : ℕ) :
    cntL 7 k B0 = tot k 2 :=
  cnt_total 2 k

theorem A0 : tot 0 2 = 0 := by decide +kernel
theorem A1 : tot 1 2 = 0 := by decide +kernel
theorem A2 : tot 2 2 = 20 := by decide +kernel
theorem A3 : tot 3 2 = 520 := by decide +kernel
theorem A4 : tot 4 2 = 5200 := by decide +kernel
theorem A5 : tot 5 2 = 30360 := by decide +kernel
theorem A6 : tot 6 2 = 125780 := by decide +kernel
theorem A7 : tot 7 2 = 412160 := by decide +kernel

theorem hQcnt (N : ℕ) : cntL 7 N B0 = ∑ j ∈ range (N + 1), N.choose j * cnt 7 Q j :=
  (linkQ N).symm.trans (pattern_count 7 N Q hQ)

theorem cg0 (f : ℕ → ℕ) (hf : ∀ N, cntL 7 N B0 = ∑ j ∈ range (N + 1), N.choose j * f j) : f 0 = 0 := by
  have h := hf 0
  rw [cnt_totalQ 0, A0] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.choose] at h
  omega

theorem cg1 (f : ℕ → ℕ) (hf : ∀ N, cntL 7 N B0 = ∑ j ∈ range (N + 1), N.choose j * f j) : f 1 = 0 := by
  have h := hf 1
  rw [cnt_totalQ 1, A1] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf,] at h
  norm_num [Nat.choose] at h
  omega

theorem cg2 (f : ℕ → ℕ) (hf : ∀ N, cntL 7 N B0 = ∑ j ∈ range (N + 1), N.choose j * f j) : f 2 = 20 := by
  have h := hf 2
  rw [cnt_totalQ 2, A2] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, cg1 f hf,] at h
  norm_num [Nat.choose] at h
  omega

theorem cg3 (f : ℕ → ℕ) (hf : ∀ N, cntL 7 N B0 = ∑ j ∈ range (N + 1), N.choose j * f j) : f 3 = 460 := by
  have h := hf 3
  rw [cnt_totalQ 3, A3] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, cg1 f hf, cg2 f hf,] at h
  norm_num [Nat.choose] at h
  omega

theorem cg4 (f : ℕ → ℕ) (hf : ∀ N, cntL 7 N B0 = ∑ j ∈ range (N + 1), N.choose j * f j) : f 4 = 3240 := by
  have h := hf 4
  rw [cnt_totalQ 4, A4] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, cg1 f hf, cg2 f hf, cg3 f hf,] at h
  norm_num [Nat.choose] at h
  omega

theorem cg5 (f : ℕ → ℕ) (hf : ∀ N, cntL 7 N B0 = ∑ j ∈ range (N + 1), N.choose j * f j) : f 5 = 9360 := by
  have h := hf 5
  rw [cnt_totalQ 5, A5] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, cg1 f hf, cg2 f hf, cg3 f hf, cg4 f hf,] at h
  norm_num [Nat.choose] at h
  omega

theorem cg6 (f : ℕ → ℕ) (hf : ∀ N, cntL 7 N B0 = ∑ j ∈ range (N + 1), N.choose j * f j) : f 6 = 11520 := by
  have h := hf 6
  rw [cnt_totalQ 6, A6] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, cg1 f hf, cg2 f hf, cg3 f hf, cg4 f hf, cg5 f hf,] at h
  norm_num [Nat.choose] at h
  omega

theorem cg7 (f : ℕ → ℕ) (hf : ∀ N, cntL 7 N B0 = ∑ j ∈ range (N + 1), N.choose j * f j) : f 7 = 5040 := by
  have h := hf 7
  rw [cnt_totalQ 7, A7] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, cg1 f hf, cg2 f hf, cg3 f hf, cg4 f hf, cg5 f hf, cg6 f hf,] at h
  norm_num [Nat.choose] at h
  omega

theorem c0 : cnt 7 Q 0 = 0 := cg0 (cnt 7 Q) hQcnt

theorem c1 : cnt 7 Q 1 = 0 := cg1 (cnt 7 Q) hQcnt

theorem c2 : cnt 7 Q 2 = 20 := cg2 (cnt 7 Q) hQcnt

theorem c3 : cnt 7 Q 3 = 460 := cg3 (cnt 7 Q) hQcnt

theorem c4 : cnt 7 Q 4 = 3240 := cg4 (cnt 7 Q) hQcnt

theorem c5 : cnt 7 Q 5 = 9360 := cg5 (cnt 7 Q) hQcnt

theorem c6 : cnt 7 Q 6 = 11520 := cg6 (cnt 7 Q) hQcnt

theorem c7 : cnt 7 Q 7 = 5040 := cg7 (cnt 7 Q) hQcnt


theorem a_sum (n : ℕ) : Mine.S_oeis_a250016.a n =
    (n + 1).choose 1 * 0 + (n + 1).choose 2 * 20 + (n + 1).choose 3 * 460 + (n + 1).choose 4 * 3240 + (n + 1).choose 5 * 9360 + (n + 1).choose 6 * 11520 + (n + 1).choose 7 * 5040 := by
  have h : Mine.S_oeis_a250016.a n =
      (univ.filter fun x : Fin 7 → Fin (n + 1) => Q (fun i => (x i).val)).card := by
    unfold Mine.S_oeis_a250016.a
    exact congrArg Finset.card (Finset.filter_congr (fun x _ => char n x))
  rw [h, pattern_count 7 (n + 1) Q hQ]
  have e1 : ∑ k ∈ range (n + 1 + 1), (n + 1).choose k * cnt 7 Q k =
      ∑ k ∈ range (n + 10), (n + 1).choose k * cnt 7 Q k := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) (fun k _ hk => ?_)
    have hk' : n + 1 < k := by
      have := mt Finset.mem_range.2 hk
      omega
    rw [Nat.choose_eq_zero_of_lt hk', Nat.zero_mul]
  have e2 : ∑ k ∈ range 8, (n + 1).choose k * cnt 7 Q k =
      ∑ k ∈ range (n + 10), (n + 1).choose k * cnt 7 Q k := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) (fun k _ hk => ?_)
    have hk' : 7 < k := by
      have := mt Finset.mem_range.2 hk
      omega
    rw [cnt_zero 7 Q k hk', Nat.mul_zero]
  rw [e1, ← e2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0, c1, c2, c3, c4, c5, c6, c7]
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

theorem ch5 (N : ℕ) : 120 * (N.choose 5 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) * ((N : ℤ) - 3) * ((N : ℤ) - 4) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (N + 1).choose 5 = N.choose 4 + N.choose 5 := Nat.choose_succ_succ' N 4
    have h1 := ch4 N
    rw [e]
    push_cast
    linarith

theorem ch6 (N : ℕ) : 720 * (N.choose 6 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) * ((N : ℤ) - 3) * ((N : ℤ) - 4) * ((N : ℤ) - 5) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (N + 1).choose 6 = N.choose 5 + N.choose 6 := Nat.choose_succ_succ' N 5
    have h1 := ch5 N
    rw [e]
    push_cast
    linarith

theorem ch7 (N : ℕ) : 5040 * (N.choose 7 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) * ((N : ℤ) - 3) * ((N : ℤ) - 4) * ((N : ℤ) - 5) * ((N : ℤ) - 6) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (N + 1).choose 7 = N.choose 6 + N.choose 7 := Nat.choose_succ_succ' N 6
    have h1 := ch6 N
    rw [e]
    push_cast
    linarith

theorem hF (n : ℕ) : 5040 * (Mine.S_oeis_a250016.a n : ℤ) =
    0 * (((n : ℤ) + 1)) + 50400 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1)) + 386400 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2)) + 680400 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3)) + 393120 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4)) + 80640 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5)) + 5040 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) * (((n : ℤ) + 1) - 6)) := by
  have ha : (Mine.S_oeis_a250016.a n : ℤ) =
      ((n + 1).choose 1 : ℤ) * 0 + ((n + 1).choose 2 : ℤ) * 20 + ((n + 1).choose 3 : ℤ) * 460 + ((n + 1).choose 4 : ℤ) * 3240 + ((n + 1).choose 5 : ℤ) * 9360 + ((n + 1).choose 6 : ℤ) * 11520 + ((n + 1).choose 7 : ℤ) * 5040 := by
    rw [a_sum]
    push_cast
    ring
  have h1 : 1 * ((n + 1).choose 1 : ℤ) = ((n : ℤ) + 1) := by
    have := ch1 (n + 1)
    push_cast at this
    linear_combination this
  have h2 : 2 * ((n + 1).choose 2 : ℤ) = ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) := by
    have := ch2 (n + 1)
    push_cast at this
    linear_combination this
  have h3 : 6 * ((n + 1).choose 3 : ℤ) = ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) := by
    have := ch3 (n + 1)
    push_cast at this
    linear_combination this
  have h4 : 24 * ((n + 1).choose 4 : ℤ) = ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) := by
    have := ch4 (n + 1)
    push_cast at this
    linear_combination this
  have h5 : 120 * ((n + 1).choose 5 : ℤ) = ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) := by
    have := ch5 (n + 1)
    push_cast at this
    linear_combination this
  have h6 : 720 * ((n + 1).choose 6 : ℤ) = ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) := by
    have := ch6 (n + 1)
    push_cast at this
    linear_combination this
  have h7 : 5040 * ((n + 1).choose 7 : ℤ) = ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) * (((n : ℤ) + 1) - 6) := by
    have := ch7 (n + 1)
    push_cast at this
    linear_combination this
  linear_combination 5040 * ha + 0 * h1 + 50400 * h2 + 386400 * h3 + 680400 * h4 + 393120 * h5 + 80640 * h6 + 5040 * h7

theorem a_val (n : ℕ) (v : ℤ)
    (h : 0 * (((n : ℤ) + 1)) + 50400 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1)) + 386400 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2)) + 680400 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3)) + 393120 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4)) + 80640 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5)) + 5040 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) * (((n : ℤ) + 1) - 6)) = 5040 * v) :
    (Mine.S_oeis_a250016.a n : ℤ) = v := by
  have := hF n
  linarith

/-- the coefficients of the entry's generating function (offset 1) -/
def b (n : ℕ) : ℤ := if n = 0 then (0 : ℤ) else (Mine.S_oeis_a250016.a n : ℤ)

end A250016

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem Mine.sol : Mine.S_oeis_a250016.MainProp := by
  unfold Mine.S_oeis_a250016.MainProp
  have hrec : ∀ n : ℕ, 8 < n →
      (Mine.S_oeis_a250016.a n : ℤ) = 8 * Mine.S_oeis_a250016.a (n - 1) - 28 * Mine.S_oeis_a250016.a (n - 2) + 56 * Mine.S_oeis_a250016.a (n - 3) - 70 * Mine.S_oeis_a250016.a (n - 4) + 56 * Mine.S_oeis_a250016.a (n - 5) - 28 * Mine.S_oeis_a250016.a (n - 6) + 8 * Mine.S_oeis_a250016.a (n - 7) - Mine.S_oeis_a250016.a (n - 8) := by
    intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 9 := ⟨n - 9, by omega⟩
    have e1 : j + 9 - 1 = j + 8 := by omega
    have e2 : j + 9 - 2 = j + 7 := by omega
    have e3 : j + 9 - 3 = j + 6 := by omega
    have e4 : j + 9 - 4 = j + 5 := by omega
    have e5 : j + 9 - 5 = j + 4 := by omega
    have e6 : j + 9 - 6 = j + 3 := by omega
    have e7 : j + 9 - 7 = j + 2 := by omega
    have e8 : j + 9 - 8 = j + 1 := by omega
    rw [e1, e2, e3, e4, e5, e6, e7, e8]
    have g0 := A250016.hF (j + 9)
    have g1 := A250016.hF (j + 8)
    have g2 := A250016.hF (j + 7)
    have g3 := A250016.hF (j + 6)
    have g4 := A250016.hF (j + 5)
    have g5 := A250016.hF (j + 4)
    have g6 := A250016.hF (j + 3)
    have g7 := A250016.hF (j + 2)
    have g8 := A250016.hF (j + 1)
    push_cast at g0 g1 g2 g3 g4 g5 g6 g7 g8
    have keyF : 5040 * (Mine.S_oeis_a250016.a (j + 9) : ℤ) =
        5040 * (8 * (Mine.S_oeis_a250016.a (j + 8) : ℤ) - 28 * (Mine.S_oeis_a250016.a (j + 7) : ℤ) + 56 * (Mine.S_oeis_a250016.a (j + 6) : ℤ) - 70 * (Mine.S_oeis_a250016.a (j + 5) : ℤ) + 56 * (Mine.S_oeis_a250016.a (j + 4) : ℤ) - 28 * (Mine.S_oeis_a250016.a (j + 3) : ℤ) + 8 * (Mine.S_oeis_a250016.a (j + 2) : ℤ) - (Mine.S_oeis_a250016.a (j + 1) : ℤ)) := by
      linear_combination g0 - 8 * g1 + 28 * g2 - 56 * g3 + 70 * g4 - 56 * g5 + 28 * g6 - 8 * g7 + g8
    linarith
  have hcf : ∀ n : ℕ, 5040 * (Mine.S_oeis_a250016.a n : ℤ) =
      5040 * (n : ℤ) ^ 7 + 10080 * (n : ℤ) ^ 6 + 20160 * (n : ℤ) ^ 5 + 25200 * (n : ℤ) ^ 4 + 28560 * (n : ℤ) ^ 3 + 15120 * (n : ℤ) ^ 2 + -3360 * (n : ℤ) + 0 := by
    intro n
    linear_combination A250016.hF n
  refine ⟨hcf, hrec, ?_⟩
  have v1 : (Mine.S_oeis_a250016.a 1 : ℤ) = 20 := A250016.a_val 1 20 (by norm_num)
  have v2 : (Mine.S_oeis_a250016.a 2 : ℤ) = 520 := A250016.a_val 2 520 (by norm_num)
  have v3 : (Mine.S_oeis_a250016.a 3 : ℤ) = 5200 := A250016.a_val 3 5200 (by norm_num)
  have v4 : (Mine.S_oeis_a250016.a 4 : ℤ) = 30360 := A250016.a_val 4 30360 (by norm_num)
  have v5 : (Mine.S_oeis_a250016.a 5 : ℤ) = 125780 := A250016.a_val 5 125780 (by norm_num)
  have v6 : (Mine.S_oeis_a250016.a 6 : ℤ) = 412160 := A250016.a_val 6 412160 (by norm_num)
  have v7 : (Mine.S_oeis_a250016.a 7 : ℤ) = 1140160 := A250016.a_val 7 1140160 (by norm_num)
  have v8 : (Mine.S_oeis_a250016.a 8 : ℤ) = 2776080 := A250016.a_val 8 2776080 (by norm_num)
  have hb : ∀ m : ℕ, 0 < m → A250016.b m = (Mine.S_oeis_a250016.a m : ℤ) :=
    fun m hm => if_neg (by omega)
  have keyG : ∀ f : ℕ → ℤ, f 0 = 0 → f 1 = 20 → f 2 = 520 → f 3 = 5200 → f 4 = 30360 → f 5 = 125780 → f 6 = 412160 → f 7 = 1140160 → f 8 = 2776080 →
      (∀ n : ℕ, 8 < n → f n = 8 * f (n - 1) - 28 * f (n - 2) + 56 * f (n - 3) - 70 * f (n - 4) + 56 * f (n - 5) - 28 * f (n - 6) + 8 * f (n - 7) - f (n - 8)) →
      ∀ n : ℕ, f n
      - 8 * (if 1 ≤ n then f (n - 1) else 0)
      + 28 * (if 2 ≤ n then f (n - 2) else 0)
      - 56 * (if 3 ≤ n then f (n - 3) else 0)
      + 70 * (if 4 ≤ n then f (n - 4) else 0)
      - 56 * (if 5 ≤ n then f (n - 5) else 0)
      + 28 * (if 6 ≤ n then f (n - 6) else 0)
      - 8 * (if 7 ≤ n then f (n - 7) else 0)
      + (if 8 ≤ n then f (n - 8) else 0)
      = 20 * (if n = 1 then 1 else 0) + 360 * (if n = 2 then 1 else 0) + 1600 * (if n = 3 then 1 else 0) + 2200 * (if n = 4 then 1 else 0) + 780 * (if n = 5 then 1 else 0) + 80 * (if n = 6 then 1 else 0) := by
    intro f w0 w1 w2 w3 w4 w5 w6 w7 w8 hr n
    by_cases hn : n < 9
    · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
      all_goals (simp [w0, w1, w2, w3, w4, w5, w6, w7, w8] <;> norm_num)
    · have h := hr n (by omega)
      rewrite [if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega), if_pos (show 3 ≤ n by omega), if_pos (show 4 ≤ n by omega), if_pos (show 5 ≤ n by omega), if_pos (show 6 ≤ n by omega), if_pos (show 7 ≤ n by omega), if_pos (show 8 ≤ n by omega), if_neg (show ¬ n = 1 by omega), if_neg (show ¬ n = 2 by omega), if_neg (show ¬ n = 3 by omega), if_neg (show ¬ n = 4 by omega), if_neg (show ¬ n = 5 by omega), if_neg (show ¬ n = 6 by omega)]
      linear_combination h
  have hrb : ∀ n : ℕ, 8 < n → A250016.b n = 8 * A250016.b (n - 1) - 28 * A250016.b (n - 2) + 56 * A250016.b (n - 3) - 70 * A250016.b (n - 4) + 56 * A250016.b (n - 5) - 28 * A250016.b (n - 6) + 8 * A250016.b (n - 7) - A250016.b (n - 8) := by
    intro n hn
    have h := hrec n hn
    have e0 := hb n (by omega)
    have e1 := hb (n - 1) (by omega)
    have e2 := hb (n - 2) (by omega)
    have e3 := hb (n - 3) (by omega)
    have e4 := hb (n - 4) (by omega)
    have e5 := hb (n - 5) (by omega)
    have e6 := hb (n - 6) (by omega)
    have e7 := hb (n - 7) (by omega)
    have e8 := hb (n - 8) (by omega)
    linear_combination h + e0 - 8 * e1 + 28 * e2 - 56 * e3 + 70 * e4 - 56 * e5 + 28 * e6 - 8 * e7 + e8
  have key : ∀ n : ℕ, A250016.b n
      - 8 * (if 1 ≤ n then A250016.b (n - 1) else 0)
      + 28 * (if 2 ≤ n then A250016.b (n - 2) else 0)
      - 56 * (if 3 ≤ n then A250016.b (n - 3) else 0)
      + 70 * (if 4 ≤ n then A250016.b (n - 4) else 0)
      - 56 * (if 5 ≤ n then A250016.b (n - 5) else 0)
      + 28 * (if 6 ≤ n then A250016.b (n - 6) else 0)
      - 8 * (if 7 ≤ n then A250016.b (n - 7) else 0)
      + (if 8 ≤ n then A250016.b (n - 8) else 0)
      = 20 * (if n = 1 then 1 else 0) + 360 * (if n = 2 then 1 else 0) + 1600 * (if n = 3 then 1 else 0) + 2200 * (if n = 4 then 1 else 0) + 780 * (if n = 5 then 1 else 0) + 80 * (if n = 6 then 1 else 0) :=
    keyG A250016.b (if_pos rfl) ((hb 1 (by decide)).trans v1) ((hb 2 (by decide)).trans v2) ((hb 3 (by decide)).trans v3) ((hb 4 (by decide)).trans v4) ((hb 5 (by decide)).trans v5) ((hb 6 (by decide)).trans v6) ((hb 7 (by decide)).trans v7) ((hb 8 (by decide)).trans v8) hrb
  have k8 : (PowerSeries.C (8 : ℤ)) = 8 := map_ofNat _ 8
  have k20 : (PowerSeries.C (20 : ℤ)) = 20 := map_ofNat _ 20
  have k28 : (PowerSeries.C (28 : ℤ)) = 28 := map_ofNat _ 28
  have k56 : (PowerSeries.C (56 : ℤ)) = 56 := map_ofNat _ 56
  have k70 : (PowerSeries.C (70 : ℤ)) = 70 := map_ofNat _ 70
  have k80 : (PowerSeries.C (80 : ℤ)) = 80 := map_ofNat _ 80
  have k360 : (PowerSeries.C (360 : ℤ)) = 360 := map_ofNat _ 360
  have k780 : (PowerSeries.C (780 : ℤ)) = 780 := map_ofNat _ 780
  have k1600 : (PowerSeries.C (1600 : ℤ)) = 1600 := map_ofNat _ 1600
  have k2200 : (PowerSeries.C (2200 : ℤ)) = 2200 := map_ofNat _ 2200
  show (1 - PowerSeries.X) ^ 8 * PowerSeries.mk A250016.b =
      PowerSeries.X * (20 + 360 * PowerSeries.X + 1600 * PowerSeries.X ^ 2 + 2200 * PowerSeries.X ^ 3 + 780 * PowerSeries.X ^ 4 + 80 * PowerSeries.X ^ 5 + 0 * PowerSeries.X ^ 6 + 0 * PowerSeries.X ^ 7)
  have el : (1 - PowerSeries.X) ^ 8 * PowerSeries.mk A250016.b
      = PowerSeries.mk A250016.b
        - PowerSeries.C (8 : ℤ) * (PowerSeries.mk A250016.b * PowerSeries.X ^ 1)
        + PowerSeries.C (28 : ℤ) * (PowerSeries.mk A250016.b * PowerSeries.X ^ 2)
        - PowerSeries.C (56 : ℤ) * (PowerSeries.mk A250016.b * PowerSeries.X ^ 3)
        + PowerSeries.C (70 : ℤ) * (PowerSeries.mk A250016.b * PowerSeries.X ^ 4)
        - PowerSeries.C (56 : ℤ) * (PowerSeries.mk A250016.b * PowerSeries.X ^ 5)
        + PowerSeries.C (28 : ℤ) * (PowerSeries.mk A250016.b * PowerSeries.X ^ 6)
        - PowerSeries.C (8 : ℤ) * (PowerSeries.mk A250016.b * PowerSeries.X ^ 7)
        + PowerSeries.mk A250016.b * PowerSeries.X ^ 8 := by
    rw [k8, k28, k56, k70]
    ring
  have er : (PowerSeries.X : PowerSeries ℤ) * (20 + 360 * PowerSeries.X + 1600 * PowerSeries.X ^ 2 + 2200 * PowerSeries.X ^ 3 + 780 * PowerSeries.X ^ 4 + 80 * PowerSeries.X ^ 5 + 0 * PowerSeries.X ^ 6 + 0 * PowerSeries.X ^ 7)
      = PowerSeries.C (20 : ℤ) * PowerSeries.X ^ 1 + PowerSeries.C (360 : ℤ) * PowerSeries.X ^ 2 + PowerSeries.C (1600 : ℤ) * PowerSeries.X ^ 3 + PowerSeries.C (2200 : ℤ) * PowerSeries.X ^ 4 + PowerSeries.C (780 : ℤ) * PowerSeries.X ^ 5 + PowerSeries.C (80 : ℤ) * PowerSeries.X ^ 6 := by
    rw [k20, k80, k360, k780, k1600, k2200]
    ring
  rw [el, er]
  ext n
  have hC : ∀ (k : ℕ) (c : ℤ) (m : ℕ),
      (if k ≤ m then (if m - k = 0 then c else 0) else 0) = c * (if m = k then 1 else 0) := by
    intro k c m
    split_ifs <;> omega
  simp only [map_add, map_sub, map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_mk, PowerSeries.coeff_X_pow, PowerSeries.coeff_C, hC]
  exact key n


theorem Mine.cardlt (g : Fin 6 → ℕ) (v : ℕ) :
    (Finset.univ.filter fun t : Fin 6 => g t < v).card =
      Mine.S_oeis_a250016.ilt (g 0) v + Mine.S_oeis_a250016.ilt (g 1) v + Mine.S_oeis_a250016.ilt (g 2) v + Mine.S_oeis_a250016.ilt (g 3) v + Mine.S_oeis_a250016.ilt (g 4) v + Mine.S_oeis_a250016.ilt (g 5) v := by
  rw [Finset.card_filter, Fin.sum_univ_six]
  rfl

theorem Mine.cardle (g : Fin 6 → ℕ) (v : ℕ) :
    (Finset.univ.filter fun t : Fin 6 => g t ≤ v).card =
      Mine.S_oeis_a250016.ile (g 0) v + Mine.S_oeis_a250016.ile (g 1) v + Mine.S_oeis_a250016.ile (g 2) v + Mine.S_oeis_a250016.ile (g 3) v + Mine.S_oeis_a250016.ile (g 4) v + Mine.S_oeis_a250016.ile (g 5) v := by
  rw [Finset.card_filter, Fin.sum_univ_six]
  rfl

theorem Mine.win6 (N : ℕ) (g : Fin 6 → ℕ) (hg : ∀ t, g t < N) :
    (∃ S ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3, ∃ v < N, (∀ t ∈ S, g t ≤ v) ∧ (∃ t ∈ S, g t = v) ∧ (∀ t ∉ S, v ≤ g t) ∧ (∃ t ∉ S, g t = v)) ↔
      ¬Mine.S_oeis_a250016.GP (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) := by
  rw [A250016.GP_iff]
  constructor
  · rintro ⟨S, hS, v, -, h1, ⟨t1, ht1, e1⟩, h3, ⟨t2, ht2, e2⟩⟩ hall
    have hc2 := (Finset.mem_powersetCard.1 hS).2
    refine hall v ?_
    unfold Mine.S_oeis_a250016.PP6
    rw [← Mine.cardlt g v, ← Mine.cardle g v]
    constructor
    · have hsub : (Finset.univ.filter fun t : Fin 6 => g t < v) ⊆ S.erase t1 := by
        intro t ht
        have h' := (Finset.mem_filter.1 ht).2
        refine Finset.mem_erase.2 ⟨?_, ?_⟩
        · intro htt
          rw [htt] at h'
          omega
        · by_contra hns
          have := h3 t hns
          omega
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem ht1, hc2] at hc
      omega
    · have hsub : insert t2 S ⊆ (Finset.univ.filter fun t : Fin 6 => g t ≤ v) := by
        intro t ht
        rcases Finset.mem_insert.1 ht with htt | hts
        · rw [htt]
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1 t hts⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem ht2, hc2] at hc
      omega
  · intro hng
    obtain ⟨v, hv⟩ := not_forall_not.1 hng
    unfold Mine.S_oeis_a250016.PP6 at hv
    rw [← Mine.cardlt g v, ← Mine.cardle g v] at hv
    obtain ⟨hlt, hle⟩ := hv
    have hLF : (Finset.univ.filter fun t : Fin 6 => g t < v) ⊆
        (Finset.univ.filter fun t : Fin 6 => g t ≤ v) := by
      intro t ht
      have h' := (Finset.mem_filter.1 ht).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
    obtain ⟨S, hLS, hSF, hSc⟩ := Finset.exists_subsuperset_card_eq (n := 3) hLF (by omega) (by omega)
    have ex1 : ∃ t ∈ S, t ∉ (Finset.univ.filter fun t : Fin 6 => g t < v) := by
      by_contra hcon
      have hsub : S ⊆ (Finset.univ.filter fun t : Fin 6 => g t < v) := by
        intro t ht
        by_contra hnt
        exact hcon ⟨t, ht, hnt⟩
      have := Finset.card_le_card hsub
      omega
    have ex2 : ∃ t ∈ (Finset.univ.filter fun t : Fin 6 => g t ≤ v), t ∉ S := by
      by_contra hcon
      have hsub : (Finset.univ.filter fun t : Fin 6 => g t ≤ v) ⊆ S := by
        intro t ht
        by_contra hnt
        exact hcon ⟨t, ht, hnt⟩
      have := Finset.card_le_card hsub
      omega
    obtain ⟨t1, ht1S, ht1L⟩ := ex1
    obtain ⟨t2, ht2F, ht2S⟩ := ex2
    have e1 : g t1 = v := by
      have a := (Finset.mem_filter.1 (hSF ht1S)).2
      have b : ¬g t1 < v := fun h => ht1L (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      omega
    have e2 : g t2 = v := by
      have a := (Finset.mem_filter.1 ht2F).2
      have b : ¬g t2 < v := fun h => ht2S (hLS (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
      omega
    have hvN : v < N := by
      have := hg t1
      omega
    refine ⟨S, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hSc⟩, v, hvN,
      fun t ht => (Finset.mem_filter.1 (hSF ht)).2, ⟨t1, ht1S, e1⟩, fun t ht => ?_, ⟨t2, ht2S, e2⟩⟩
    by_contra hlt2
    exact ht (hLS (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩))

theorem Mine.get_lt {n : ℕ} (x : Fin 7 → Fin (n + 1)) (k : ℕ) : OMA.S_oeis_a250016.get x k < n + 1 := by
  unfold OMA.S_oeis_a250016.get
  split
  · exact (x _).isLt
  · omega

theorem Mine.goodQ {n : ℕ} (x : Fin 7 → Fin (n + 1)) :
    OMA.S_oeis_a250016.good x = true ↔ Mine.S_oeis_a250016.Q (fun i => (x i).val) := by
  unfold OMA.S_oeis_a250016.good
  rw [decide_eq_true_eq]
  have W : ∀ i : ℕ, (∃ S ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3, ∃ v < n + 1,
      (∀ t ∈ S, OMA.S_oeis_a250016.get x (i + t) ≤ v) ∧ (∃ t ∈ S, OMA.S_oeis_a250016.get x (i + t) = v) ∧
      (∀ t ∉ S, v ≤ OMA.S_oeis_a250016.get x (i + t)) ∧ (∃ t ∉ S, OMA.S_oeis_a250016.get x (i + t) = v)) ↔
      ¬Mine.S_oeis_a250016.GP (OMA.S_oeis_a250016.get x i) (OMA.S_oeis_a250016.get x (i + 1)) (OMA.S_oeis_a250016.get x (i + 2)) (OMA.S_oeis_a250016.get x (i + 3)) (OMA.S_oeis_a250016.get x (i + 4)) (OMA.S_oeis_a250016.get x (i + 5)) :=
    fun i => Mine.win6 (n + 1) (fun t => OMA.S_oeis_a250016.get x (i + t)) (fun t => Mine.get_lt x _)
  simp only [W, not_not]
  constructor
  · intro h
    exact ⟨h 0 (by norm_num), h 1 (by norm_num)⟩
  · rintro ⟨q0, q1⟩ i hi
    interval_cases i
    · exact q0
    · exact q1

theorem Mine.aeq (n : ℕ) : OMA.S_oeis_a250016.a n = (Mine.S_oeis_a250016.a n : ℤ) := by
  unfold OMA.S_oeis_a250016.a Mine.S_oeis_a250016.a
  exact congrArg (fun s : Finset (Fin 7 → Fin (n + 1)) => (s.card : ℤ))
    (Finset.filter_congr (fun x _ => Mine.goodQ x))

theorem OMA.solution : type_of% @OMA.S_oeis_a250016.main := by
  have hm : Mine.S_oeis_a250016.MainProp := Mine.sol
  unfold Mine.S_oeis_a250016.MainProp at hm
  obtain ⟨-, hrec, hgf⟩ := hm
  have hmk : PowerSeries.map (Int.castRingHom ℚ)
      (PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (Mine.S_oeis_a250016.a n : ℤ)) =
      PowerSeries.mk fun n => if n < 1 then 0 else (OMA.S_oeis_a250016.a n : ℚ) := by
    ext n
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    by_cases hn : n = 0
    · subst hn
      simp
    · rw [if_neg hn, if_neg (by omega), Mine.aeq n]
      simp
  have h := congrArg (PowerSeries.map (Int.castRingHom ℚ)) hgf
  simp only [map_mul, map_pow, map_sub, map_add, map_one, map_zero, map_ofNat, PowerSeries.map_X, hmk] at h
  refine ⟨by linear_combination h, ?_⟩
  intro n hn
  rw [Mine.aeq n, Mine.aeq (n - 1), Mine.aeq (n - 2), Mine.aeq (n - 3), Mine.aeq (n - 4), Mine.aeq (n - 5), Mine.aeq (n - 6), Mine.aeq (n - 7), Mine.aeq (n - 8)]
  have h2 := hrec n (by omega)
  exact_mod_cast h2
