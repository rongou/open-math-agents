import OMAReductions.R_oeis_a372846_R1


-- Problem: A372846: a(n) is the number of states in the smallest deterministic finite automaton that accepts the Zeckendorf representation of i and n*
-- Upstream: formal-conjectures statements/oeis-a372846.lean:0 (declaration OMA.S_oeis_a372846.main)
-- Credit: @walterreade (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA_A372846

open OMA.S_oeis_a372846

/-! ## Section 1: Basic Zeckendorf properties, n = 1 case, and Myhill-Nerode quotient -/

def value0 (word : List Bool) : ℕ :=
  let digits := word.reverse
  (Finset.range digits.length).sum fun i =>
    if digits.getD i false then Nat.fib (i + 1) else 0

lemma value_nil : value [] = 0 := by simp [value]
lemma value0_nil : value0 [] = 0 := by simp [value0]

lemma value_cons (d : Bool) (w : List Bool) :
    value (d :: w) = value w + if d then Nat.fib (w.length + 2) else 0 := by
  unfold value
  simp only [List.reverse_cons, List.length_append, List.length_reverse, List.length_singleton,
    Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < w.reverse.length := by simpa using hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi']
  · simp [List.getD_eq_getElem?_getD]

lemma value0_snoc (w : List Bool) (d : Bool) :
    value0 (w ++ [d]) = value w + if d then 1 else 0 := by
  unfold value0 value
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.length_cons, List.length_reverse, Finset.sum_range_succ']
  simp [List.getD_eq_getElem?_getD, Nat.fib_one]

lemma value_snoc (w : List Bool) (d : Bool) :
    value (w ++ [d]) = value w + value0 w + if d then 1 else 0 := by
  unfold value value0
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.length_cons, List.length_reverse, Finset.sum_range_succ']
  have hsum :
      (∑ k ∈ Finset.range w.length,
          if (d :: w.reverse).getD (k + 1) false then Nat.fib (k + 1 + 2) else 0) =
        (∑ k ∈ Finset.range w.length,
          if w.reverse.getD k false then Nat.fib (k + 2) else 0) +
        (∑ k ∈ Finset.range w.length,
          if w.reverse.getD k false then Nat.fib (k + 1) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
    cases w.reverse[k]? with
    | none => simp
    | some b =>
      cases b
      · simp
      · simp only [Option.getD_some, ↓reduceIte]
        have hf : Nat.fib (k + 1 + 2) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
        omega
  rw [hsum]
  simp [List.getD_eq_getElem?_getD, Nat.fib_two]

lemma valid_nil : Valid [] := by
  intro l r h
  have := congrArg List.length h
  simp at this

lemma valid_cons_iff {d : Bool} {w : List Bool} :
    Valid (d :: w) ↔ Valid w ∧ ¬ (d = true ∧ w.head? = some true) := by
  constructor
  · intro h
    refine ⟨fun l r heq => h (d :: l) r (by simp [heq]), ?_⟩
    rintro ⟨rfl, hhd⟩
    cases w with
    | nil => simp at hhd
    | cons b t =>
      simp at hhd
      subst hhd
      exact h [] t rfl
  · rintro ⟨hw, hhd⟩ l r heq
    cases l with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact hhd ⟨rfl, rfl⟩
    | cons x xs =>
      simp only [List.cons_append, List.cons.injEq] at heq
      exact hw xs r heq.2

lemma getLastD_cons_cons {α : Type*} (x y : α) (ys : List α) (d : α) :
    (x :: y :: ys).getLastD d = (y :: ys).getLastD d := by
  cases ys <;> rfl

lemma valid_snoc_iff {w : List Bool} {d : Bool} :
    Valid (w ++ [d]) ↔ Valid w ∧ ¬ (w.getLastD false = true ∧ d = true) := by
  induction w with
  | nil =>
    simp only [List.nil_append, List.getLastD_nil, Bool.false_eq_true, false_and, not_false_eq_true,
      and_true]
    constructor
    · intro _; exact valid_nil
    · intro _ l r h
      have := congrArg List.length h
      simp at this
      omega
  | cons x xs ih =>
    simp only [List.cons_append, valid_cons_iff, ih]
    cases xs with
    | nil =>
      simp only [List.nil_append, List.head?_cons, List.head?_nil, Option.some.injEq,
        List.getLastD_cons, List.getLastD_nil, valid_nil, true_and, and_true,
        Bool.false_eq_true, false_and, not_false_eq_true, reduceCtorEq]
      tauto
    | cons y ys =>
      simp only [List.cons_append, List.head?_cons, getLastD_cons_cons]
      tauto

lemma value_le_fib_aux (n : ℕ) :
    ∀ w : List Bool, w.length = n → Valid w →
      value w + 1 ≤ Nat.fib (n + 2) ∧
      (w.head? ≠ some true → value w + 1 ≤ Nat.fib (n + 1)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hlen hval
    cases w with
    | nil =>
      subst hlen
      simp [value_nil, Nat.fib_one, Nat.fib_two]
    | cons d t =>
      have htlen : t.length = n - 1 := by simp at hlen; omega
      have hsub := valid_cons_iff.mp hval
      have hih := ih (n - 1) (by simp at hlen; omega) t htlen hsub.1
      rw [value_cons]
      cases d with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        have h1 : value t + 1 ≤ Nat.fib (n + 1) := by
          have := hih.1
          have hidx : n - 1 + 2 = n + 1 := by simp at hlen; omega
          rwa [hidx] at this
        refine ⟨le_trans h1 (Nat.fib_mono (by omega)), fun _ => h1⟩
      | true =>
        simp only [↓reduceIte, ne_eq, List.head?_cons, not_true_eq_false, IsEmpty.forall_iff,
          and_true]
        have hth : t.head? ≠ some true := fun ht => hsub.2 ⟨rfl, ht⟩
        have h2 := hih.2 hth
        have hidx1 : n - 1 + 1 = n := by simp at hlen; omega
        have hidx2 : t.length + 2 = n + 1 := by simp at hlen; omega
        rw [hidx1] at h2
        rw [hidx2]
        have hfib : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
        omega

lemma value_le_fib {w : List Bool} (hval : Valid w) :
    value w + 1 ≤ Nat.fib (w.length + 2) :=
  (value_le_fib_aux w.length w rfl hval).1

lemma value_le_fib_of_head_ne_true {w : List Bool} (hval : Valid w) (hhd : w.head? ≠ some true) :
    value w + 1 ≤ Nat.fib (w.length + 1) :=
  (value_le_fib_aux w.length w rfl hval).2 hhd

lemma zeckendorf_unique :
    ∀ {u v : List Bool}, Valid u → Valid v → u.length = v.length → value u = value v → u = v := by
  intro u
  induction u with
  | nil =>
    intro v _ _ hlen _
    cases v with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a u' ih =>
    intro v hu hv hlen hval
    cases v with
    | nil => simp at hlen
    | cons b v' =>
      have hlen' : u'.length = v'.length := by simpa using hlen
      have hu' := (valid_cons_iff.mp hu).1
      have hv' := (valid_cons_iff.mp hv).1
      rw [value_cons, value_cons, hlen'] at hval
      cases a <;> cases b
      · simp at hval
        rw [ih hu' hv' hlen' hval]
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hval
        have hle := value_le_fib hu'
        rw [hlen'] at hle
        omega
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hval
        have hle := value_le_fib hv'
        omega
      · simp at hval
        rw [ih hu' hv' hlen' hval]

lemma foldl_bind_none {α β : Type*} (f : α → β → Option α) (l : List β) :
    l.foldl (fun st d => st.bind fun p => f p d) none = none := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

lemma case_one :
    ∃ (s : ℕ) (start : Fin s) (step : Fin s → Bool × Bool → Option (Fin s)) (accepts : Set (Fin s)),
      (s : ℝ) ≤ 2 * (1 : ℝ) ^ 2 + ((1 + Real.sqrt 5) / 2) ^ 2 * 1 + 1 ∧
        step start (false, false) = some start ∧ RecognizesMultiples 1 start step accepts := by
  let step1 : Fin 2 → Bool × Bool → Option (Fin 2) := fun q ab =>
    if ab.1 = ab.2 then
      if q = 1 ∧ ab.1 = true then none
      else some (if ab.1 then 1 else 0)
    else none
  refine ⟨2, 0, step1, Set.univ, ?_, by decide, ?_⟩
  · have hpos : (0 : ℝ) ≤ ((1 + Real.sqrt 5) / 2) ^ 2 := sq_nonneg _
    linarith
  · intro word
    have hfold : ∀ (w : List (Bool × Bool)) (q : Fin 2),
        (∃ r, w.foldl (fun state digit => state.bind fun p => step1 p digit) (some q) = some r) ↔
        w.map Prod.fst = w.map Prod.snd ∧ Valid (w.map Prod.fst) ∧
          ¬ (q = 1 ∧ (w.map Prod.fst).head? = some true) := by
      intro w
      induction w with
      | nil =>
        intro q
        simp [valid_nil]
      | cons ab t ih =>
        intro q
        rcases ab with ⟨a, b⟩
        simp only [List.foldl_cons, Option.bind_some, List.map_cons, List.cons.injEq,
          valid_cons_iff, List.head?_cons, Option.some.injEq]
        by_cases hab : a = b
        · subst hab
          by_cases hqa : q = 1 ∧ a = true
          · have hst : step1 q (a, a) = none := by simp [step1, hqa]
            rw [hst, foldl_bind_none]
            simp [hqa]
          · have hst : step1 q (a, a) = some (if a then 1 else 0) := by simp [step1, hqa]
            rw [hst, ih]
            constructor
            · rintro ⟨ht, hvt, hnh⟩
              refine ⟨⟨rfl, ht⟩, ⟨hvt, ?_⟩, hqa⟩
              rintro ⟨rfl, hhd⟩
              exact hnh ⟨rfl, hhd⟩
            · rintro ⟨⟨_, ht⟩, ⟨hvt, hnh⟩, _⟩
              refine ⟨ht, hvt, ?_⟩
              rintro ⟨hq1, hhd⟩
              cases a
              · simp at hq1
              · exact hnh ⟨rfl, hhd⟩
        · have hst : step1 q (a, b) = none := by simp [step1, hab]
          rw [hst, foldl_bind_none]
          simp [hab]
    simp only [Set.mem_univ, true_and, hfold, Fin.zero_ne_one, false_and, not_false_eq_true,
      and_true, one_mul]
    constructor
    · rintro ⟨heq, hv⟩
      exact ⟨hv, heq ▸ hv, by rw [heq]⟩
    · rintro ⟨hv1, hv2, hval⟩
      have heq := zeckendorf_unique hv1 hv2 (by simp) hval.symm
      exact ⟨heq, hv1⟩

/-! ### Canonical carry automaton and Myhill-Nerode quotient -/

abbrev State := Bool × Bool × ℤ × ℤ

def start0 : State := (false, false, 0, 0)

def delta (n : ℕ) (ab : Bool × Bool) : ℤ :=
  (if ab.2 then 1 else 0) - (n : ℤ) * (if ab.1 then 1 else 0)

def step0 (n : ℕ) (q : State) (ab : Bool × Bool) : Option State :=
  let (ap, bp, c1, c0) := q
  if (ap && ab.1) || (bp && ab.2) then none
  else
    let d := delta n ab
    some (ab.1, ab.2, c1 + c0 + d, c1 + d)

def run0 (n : ℕ) (q : State) (w : List (Bool × Bool)) : Option State :=
  w.foldl (fun st ab => st.bind fun p => step0 n p ab) (some q)

lemma run0_nil (n : ℕ) (q : State) : run0 n q [] = some q := rfl

lemma run0_cons (n : ℕ) (q : State) (ab : Bool × Bool) (w : List (Bool × Bool)) :
    run0 n q (ab :: w) = (step0 n q ab).bind (fun q' => run0 n q' w) := by
  unfold run0
  simp only [List.foldl_cons, Option.bind_some]
  cases step0 n q ab with
  | none => exact foldl_bind_none (step0 n) w
  | some q' => rfl

lemma run0_append (n : ℕ) (q : State) (u v : List (Bool × Bool)) :
    run0 n q (u ++ v) = (run0 n q u).bind (fun q' => run0 n q' v) := by
  induction u generalizing q with
  | nil => simp [run0_nil]
  | cons ab u ih =>
    simp only [List.cons_append, run0_cons]
    cases step0 n q ab with
    | none => simp
    | some q' => exact ih q'

lemma run0_snoc (n : ℕ) (q : State) (w : List (Bool × Bool)) (ab : Bool × Bool) :
    run0 n q (w ++ [ab]) = (run0 n q w).bind (fun q' => step0 n q' ab) := by
  rw [run0_append]
  cases run0 n q w with
  | none => rfl
  | some q' =>
    simp only [Option.bind_some, run0_cons, run0_nil]
    cases step0 n q' ab <;> rfl

lemma getLastD_snoc {α : Type*} (l : List α) (a d : α) :
    (l ++ [a]).getLastD d = a := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => simpa [getLastD_cons_cons] using ih

lemma bool_reject_iff (ap bp a b : Bool) :
    ((ap && a) || (bp && b)) = true ↔ (ap = true ∧ a = true) ∨ (bp = true ∧ b = true) := by
  cases ap <;> cases bp <;> cases a <;> cases b <;> decide

lemma run0_start_eq (n : ℕ) (w : List (Bool × Bool)) :
    open Classical in
    run0 n start0 w =
      if Valid (w.map Prod.fst) ∧ Valid (w.map Prod.snd) then
        some ((w.map Prod.fst).getLastD false, (w.map Prod.snd).getLastD false,
          (value (w.map Prod.snd) : ℤ) - (n : ℤ) * (value (w.map Prod.fst) : ℤ),
          (value0 (w.map Prod.snd) : ℤ) - (n : ℤ) * (value0 (w.map Prod.fst) : ℤ))
      else none := by
  classical
  induction w using List.reverseRecOn with
  | nil =>
    simp [run0_nil, start0, value_nil, value0_nil, valid_nil]
  | append_singleton w ab ih =>
    rcases ab with ⟨a, b⟩
    rw [run0_snoc, ih]
    simp only [List.map_append, List.map_singleton, valid_snoc_iff, getLastD_snoc,
      value_snoc, value0_snoc]
    by_cases hw : Valid (w.map Prod.fst) ∧ Valid (w.map Prod.snd)
    · rw [if_pos hw, Option.bind_some]
      dsimp only [step0, delta]
      set la := (w.map Prod.fst).getLastD false
      set lb := (w.map Prod.snd).getLastD false
      by_cases hbad : ((la && a) || (lb && b)) = true
      · have hor := (bool_reject_iff la lb a b).mp hbad
        have hnot : ¬ ((Valid (w.map Prod.fst) ∧ ¬(la = true ∧ a = true)) ∧
            (Valid (w.map Prod.snd) ∧ ¬(lb = true ∧ b = true))) := by tauto
        rw [if_pos hbad, if_neg hnot]
      · have hgood : (Valid (w.map Prod.fst) ∧ ¬(la = true ∧ a = true)) ∧
            (Valid (w.map Prod.snd) ∧ ¬(lb = true ∧ b = true)) := by
          have := mt (bool_reject_iff la lb a b).mpr hbad
          tauto
        rw [if_neg hbad, if_pos hgood]
        congr 1
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
        · cases a <;> cases b <;> push_cast <;> ring
        · cases a <;> cases b <;> push_cast <;> ring
    · have hnot : ¬ ((Valid (w.map Prod.fst) ∧ ¬((w.map Prod.fst).getLastD false = true ∧ a = true)) ∧
          (Valid (w.map Prod.snd) ∧ ¬((w.map Prod.snd).getLastD false = true ∧ b = true))) := by
        tauto
      rw [if_neg hw, Option.bind_none, if_neg hnot]

lemma run0_suffix_eq (n : ℕ) (ap bp : Bool) (c1 c0 : ℤ) (w : List (Bool × Bool)) :
    open Classical in
    run0 n (ap, bp, c1, c0) w =
      if Valid (w.map Prod.fst) ∧ Valid (w.map Prod.snd) ∧
          ¬ (ap = true ∧ (w.map Prod.fst).head? = some true) ∧
          ¬ (bp = true ∧ (w.map Prod.snd).head? = some true) then
        some (if w.isEmpty then ap else (w.map Prod.fst).getLastD false,
              if w.isEmpty then bp else (w.map Prod.snd).getLastD false,
              (Nat.fib (w.length + 1) : ℤ) * c1 + (Nat.fib w.length : ℤ) * c0 +
                ((value (w.map Prod.snd) : ℤ) - (n : ℤ) * (value (w.map Prod.fst) : ℤ)),
              (Nat.fib w.length : ℤ) * c1 +
                (if w.length = 0 then c0 else (Nat.fib (w.length - 1) : ℤ) * c0) +
                ((value0 (w.map Prod.snd) : ℤ) - (n : ℤ) * (value0 (w.map Prod.fst) : ℤ)))
      else none := by
  classical
  induction w using List.reverseRecOn with
  | nil =>
    simp [run0_nil, valid_nil, value_nil, value0_nil, Nat.fib_one, Nat.fib_zero]
  | append_singleton w ab ih =>
    rcases ab with ⟨a, b⟩
    rw [run0_snoc, ih]
    have hise : (w ++ [(a, b)]).isEmpty = false := by cases w <;> rfl
    simp only [List.map_append, List.map_singleton, valid_snoc_iff, getLastD_snoc,
      value_snoc, value0_snoc, List.length_append, List.length_singleton, hise,
      Bool.false_eq_true, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel]
    have hhead_fst : ((w.map Prod.fst) ++ [a]).head? =
        if w.isEmpty then some a else (w.map Prod.fst).head? := by
      cases w <;> simp
    have hhead_snd : ((w.map Prod.snd) ++ [b]).head? =
        if w.isEmpty then some b else (w.map Prod.snd).head? := by
      cases w <;> simp
    rw [hhead_fst, hhead_snd]
    by_cases hw : Valid (w.map Prod.fst) ∧ Valid (w.map Prod.snd) ∧
        ¬ (ap = true ∧ (w.map Prod.fst).head? = some true) ∧
        ¬ (bp = true ∧ (w.map Prod.snd).head? = some true)
    · rw [if_pos hw, Option.bind_some]
      dsimp only [step0, delta]
      set la := if w.isEmpty then ap else (w.map Prod.fst).getLastD false
      set lb := if w.isEmpty then bp else (w.map Prod.snd).getLastD false
      have hcond :
          ((la && a) || (lb && b)) = true ↔
          ¬ (¬ ((w.map Prod.fst).getLastD false = true ∧ a = true) ∧
             ¬ ((w.map Prod.snd).getLastD false = true ∧ b = true) ∧
             ¬ (ap = true ∧ (if w.isEmpty then some a else (w.map Prod.fst).head?) = some true) ∧
             ¬ (bp = true ∧ (if w.isEmpty then some b else (w.map Prod.snd).head?) = some true)) := by
        rw [bool_reject_iff]
        cases w with
        | nil =>
          simp only [la, lb, List.isEmpty_nil, ↓reduceIte, List.map_nil, List.getLastD_nil,
            Bool.false_eq_true, false_and, not_false_eq_true, Option.some.injEq, true_and]
          tauto
        | cons x xs =>
          simp only [la, lb, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
            hw.2.2.1, hw.2.2.2]
          tauto
      by_cases hbad : ((la && a) || (lb && b)) = true
      · have hnot : ¬ ((Valid (w.map Prod.fst) ∧ ¬((w.map Prod.fst).getLastD false = true ∧ a = true)) ∧
            (Valid (w.map Prod.snd) ∧ ¬((w.map Prod.snd).getLastD false = true ∧ b = true)) ∧
            ¬(ap = true ∧ (if w.isEmpty then some a else (w.map Prod.fst).head?) = some true) ∧
            ¬(bp = true ∧ (if w.isEmpty then some b else (w.map Prod.snd).head?) = some true)) :=
          fun h => hcond.mp hbad ⟨h.1.2, h.2.1.2, h.2.2.1, h.2.2.2⟩
        rw [if_pos hbad, if_neg hnot]
      · have hgood : (Valid (w.map Prod.fst) ∧ ¬((w.map Prod.fst).getLastD false = true ∧ a = true)) ∧
            (Valid (w.map Prod.snd) ∧ ¬((w.map Prod.snd).getLastD false = true ∧ b = true)) ∧
            ¬(ap = true ∧ (if w.isEmpty then some a else (w.map Prod.fst).head?) = some true) ∧
            ¬(bp = true ∧ (if w.isEmpty then some b else (w.map Prod.snd).head?) = some true) := by
          have h := not_not.mp (mt hcond.mpr hbad)
          exact ⟨⟨hw.1, h.1⟩, ⟨hw.2.1, h.2.1⟩, h.2.2.1, h.2.2.2⟩
        rw [if_neg hbad, if_pos hgood]
        congr 1
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
        · cases hlen : w.length with
          | zero =>
            simp only [↓reduceIte, zero_add, Nat.fib_zero, Nat.fib_one, Nat.fib_two, Nat.cast_zero,
              Nat.cast_one, zero_mul, one_mul, add_zero, zero_add]
            cases a <;> cases b <;> push_cast <;> ring
          | succ m =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            have hf1 : (Nat.fib (m + 1 + 1) : ℤ) = (Nat.fib m : ℤ) + (Nat.fib (m + 1) : ℤ) := by
              exact_mod_cast Nat.fib_add_two
            have hf2 : (Nat.fib (m + 1 + 1 + 1) : ℤ) = (Nat.fib (m + 1) : ℤ) + (Nat.fib (m + 1 + 1) : ℤ) := by
              exact_mod_cast Nat.fib_add_two
            rw [hf2, hf1]
            cases a <;> cases b <;> simp <;> ring
        · cases hlen : w.length with
          | zero =>
            simp only [↓reduceIte, zero_add, Nat.fib_zero, Nat.fib_one, Nat.cast_zero,
              Nat.cast_one, zero_mul, one_mul, add_zero, zero_add]
            cases a <;> cases b <;> push_cast <;> ring
          | succ m =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            cases a <;> cases b <;> push_cast <;> ring
    · have hnot : ¬ ((Valid (w.map Prod.fst) ∧ ¬((w.map Prod.fst).getLastD false = true ∧ a = true)) ∧
          (Valid (w.map Prod.snd) ∧ ¬((w.map Prod.snd).getLastD false = true ∧ b = true)) ∧
          ¬(ap = true ∧ (if w.isEmpty then some a else (w.map Prod.fst).head?) = some true) ∧
          ¬(bp = true ∧ (if w.isEmpty then some b else (w.map Prod.snd).head?) = some true)) := by
        cases w with
        | nil => simp [valid_nil] at hw
        | cons x xs =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          tauto
      rw [if_neg hw, Option.bind_none, if_neg hnot]

def Lang (n : ℕ) (q : State) : Set (List (Bool × Bool)) :=
  {w | ∃ q', run0 n q w = some q' ∧ q'.2.2.1 = 0}

def Reachable (n : ℕ) (q : State) : Prop :=
  ∃ w : List (Bool × Bool), run0 n start0 w = some q

def Live (n : ℕ) (q : State) : Prop :=
  (Lang n q).Nonempty

lemma start0_reachable (n : ℕ) : Reachable n start0 := ⟨[], rfl⟩

lemma start0_live (n : ℕ) : Live n start0 := ⟨[], start0, rfl, rfl⟩

lemma lang_start0_iff (n : ℕ) (w : List (Bool × Bool)) :
    w ∈ Lang n start0 ↔
      Valid (w.map Prod.fst) ∧ Valid (w.map Prod.snd) ∧
        value (w.map Prod.snd) = n * value (w.map Prod.fst) := by
  classical
  simp only [Lang, Set.mem_setOf, run0_start_eq]
  by_cases hv : Valid (w.map Prod.fst) ∧ Valid (w.map Prod.snd)
  · simp only [hv, ↓reduceIte, Option.some.injEq, exists_eq_left', sub_eq_zero, true_and]
    constructor <;> intro h <;> exact_mod_cast h
  · simp only [hv, ↓reduceIte, reduceCtorEq, false_and, exists_false, false_iff]
    intro h
    exact hv ⟨h.1, h.2.1⟩

lemma lang_cons_iff (n : ℕ) (q : State) (ab : Bool × Bool) (w : List (Bool × Bool)) :
    ab :: w ∈ Lang n q ↔ ∃ q', step0 n q ab = some q' ∧ w ∈ Lang n q' := by
  simp only [Lang, Set.mem_setOf, run0_cons]
  cases step0 n q ab with
  | none => simp
  | some q' => simp

lemma myhill_nerode_quotient (n : ℕ) (B : ℝ)
    (hfin : (Lang n '' {q | Reachable n q ∧ Live n q}).Finite)
    (hcard : ((Lang n '' {q | Reachable n q ∧ Live n q}).ncard : ℝ) ≤ B) :
    ∃ (s : ℕ) (start : Fin s)
      (step : Fin s → Bool × Bool → Option (Fin s)) (accepts : Set (Fin s)),
      (s : ℝ) ≤ B ∧ step start (false, false) = some start ∧
        RecognizesMultiples n start step accepts := by
  classical
  let R : Set (Set (List (Bool × Bool))) := Lang n '' {q | Reachable n q ∧ Live n q}
  let _instR : Fintype R := hfin.fintype
  let s : ℕ := Fintype.card R
  have hs_eq : s = R.ncard := by
    rw [Set.ncard_eq_toFinset_card R hfin]
    exact (Set.Finite.card_toFinset hfin).symm
  let e : R ≃ Fin s := Fintype.equivFin R
  have hstart_mem : Lang n start0 ∈ R := ⟨start0, ⟨start0_reachable n, start0_live n⟩, rfl⟩
  let start : Fin s := e ⟨Lang n start0, hstart_mem⟩
  let deriv (L : Set (List (Bool × Bool))) (ab : Bool × Bool) : Set (List (Bool × Bool)) :=
    {w | ab :: w ∈ L}
  have hderiv_step : ∀ (q : State) (ab : Bool × Bool),
      Reachable n q → Live n q →
        (∃ q', step0 n q ab = some q' ∧ Live n q' ∧ deriv (Lang n q) ab = Lang n q') ∨
        deriv (Lang n q) ab = ∅ := by
    intro q ab _ _
    cases hst : step0 n q ab with
    | none =>
      right
      ext w
      simp [deriv, lang_cons_iff, hst]
    | some q' =>
      by_cases hlive : Live n q'
      · left
        refine ⟨q', rfl, hlive, ?_⟩
        ext w
        simp [deriv, lang_cons_iff, hst]
      · right
        ext w
        simp only [deriv, Set.mem_ofPred, lang_cons_iff, hst, Option.some.injEq,
          exists_eq_left', Set.mem_empty_iff_false, iff_false]
        intro hw
        exact hlive ⟨w, hw⟩
  have hderiv_mem : ∀ (L : R) (ab : Bool × Bool), (deriv L.1 ab).Nonempty → deriv L.1 ab ∈ R := by
    rintro ⟨L, ⟨q, ⟨⟨w0, hw0⟩, hlive⟩, rfl⟩⟩ ab hne
    rcases hderiv_step q ab ⟨w0, hw0⟩ hlive with ⟨q', hst, hlive', heq⟩ | hemp
    · refine ⟨q', ⟨⟨w0 ++ [ab], by rw [run0_snoc, hw0]; exact hst⟩, hlive'⟩, heq.symm⟩
    · rw [hemp] at hne
      exact (Set.not_nonempty_empty hne).elim
  let step : Fin s → Bool × Bool → Option (Fin s) := fun idx ab =>
    let L := e.symm idx
    if h : (deriv L.1 ab).Nonempty then some (e ⟨deriv L.1 ab, hderiv_mem L ab h⟩)
    else none
  let accepts : Set (Fin s) := {idx | [] ∈ (e.symm idx).1}
  refine ⟨s, start, step, accepts, by rw [hs_eq]; exact hcard, ?_, ?_⟩
  · have hstep0 : step0 n start0 (false, false) = some start0 := by
      simp [step0, start0, delta]
    have hder : deriv (Lang n start0) (false, false) = Lang n start0 := by
      ext w
      simp [deriv, lang_cons_iff, hstep0]
    have hne : (deriv (Lang n start0) (false, false)).Nonempty := by
      rw [hder]
      exact start0_live n
    simp only [step, start, Equiv.symm_apply_apply, hne, ↓reduceDIte]
    exact congrArg some (congrArg e (Subtype.ext hder))
  · have hfold : ∀ (w : List (Bool × Bool)) (idx : Fin s),
        (∃ r ∈ accepts, w.foldl (fun state digit => state.bind fun p => step p digit)
            (some idx) = some r) ↔ w ∈ (e.symm idx).1 := by
      intro w
      induction w with
      | nil =>
        intro idx
        exact ⟨fun ⟨r, hr, h⟩ => by injection h with h; subst h; exact hr,
               fun h => ⟨idx, h, rfl⟩⟩
      | cons ab t ih =>
        intro idx
        rw [List.foldl_cons, Option.bind_some]
        by_cases hne : (deriv (e.symm idx).1 ab).Nonempty
        · have hst : step idx ab = some (e ⟨deriv (e.symm idx).1 ab, hderiv_mem (e.symm idx) ab hne⟩) := by
            simp [step, hne]
          rw [hst, ih]
          simp [deriv]
        · have hst : step idx ab = none := by simp [step, hne]
          rw [hst, foldl_bind_none]
          simp only [reduceCtorEq, and_false, exists_false, false_iff]
          intro hmem
          exact hne ⟨t, hmem⟩
    intro word
    rw [hfold word start]
    simp only [start, Equiv.symm_apply_apply]
    exact lang_start0_iff n word

/-! ## Section 2: Golden-ratio eigenbasis, reachability/co-accessibility, strip merges, and tail -/

noncomputable abbrev φ : ℝ := Real.goldenRatio
noncomputable abbrev ψ : ℝ := Real.goldenConj

lemma sqrt5_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
lemma sqrt5_ne_zero : Real.sqrt 5 ≠ 0 := ne_of_gt sqrt5_pos
lemma sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
lemma phi_pos : (0 : ℝ) < φ := Real.goldenRatio_pos
lemma phi_inv_eq : φ⁻¹ = -ψ := Real.inv_goldenRatio
lemma phi_inv_pos : (0 : ℝ) < φ⁻¹ := inv_pos.mpr phi_pos
lemma phi_sq_eq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
lemma phi_mul_inv : φ * φ⁻¹ = 1 := mul_inv_cancel₀ Real.goldenRatio_ne_zero
lemma phi_inv_sq : φ⁻¹ ^ 2 = 1 - φ⁻¹ := by
  have h1 : φ * φ⁻¹ = 1 := phi_mul_inv
  have h2 : φ ^ 2 = φ + 1 := phi_sq_eq
  nlinarith
lemma phi_sub_inv : φ - φ⁻¹ = 1 := by
  rw [phi_inv_eq]
  linarith [Real.goldenRatio_add_goldenConj]
lemma phi_add_inv : φ + φ⁻¹ = Real.sqrt 5 := by
  rw [phi_inv_eq]
  simpa [sub_eq_add_neg] using Real.goldenRatio_sub_goldenConj
lemma phi_gt_one : (1 : ℝ) < φ := Real.one_lt_goldenRatio
lemma phi_lt_two : φ < 2 := Real.goldenRatio_lt_two
lemma phi_inv_lt_one : φ⁻¹ < 1 := by
  have := phi_sub_inv; linarith [phi_gt_one, phi_lt_two]
lemma sqrt5_gt_two : (2 : ℝ) < Real.sqrt 5 := by
  nlinarith [sqrt5_sq, sqrt5_pos]
lemma sqrt5_lt_three : Real.sqrt 5 < 3 := by
  nlinarith [sqrt5_sq, sqrt5_pos]
lemma phi_gt_16 : (16 : ℝ) / 10 < φ := by
  change (16 : ℝ) / 10 < (1 + Real.sqrt 5) / 2
  nlinarith [sqrt5_sq, sqrt5_pos]
lemma phi_lt_162 : φ < (162 : ℝ) / 100 := by
  change (1 + Real.sqrt 5) / 2 < (162 : ℝ) / 100
  nlinarith [sqrt5_sq, sqrt5_pos]

noncomputable def U (c1 c0 : ℤ) : ℝ := (c1 : ℝ) + φ⁻¹ * (c0 : ℝ)
noncomputable def V (c1 c0 : ℤ) : ℝ := (c1 : ℝ) - φ * (c0 : ℝ)

lemma U_step (c1 c0 d : ℤ) :
    U (c1 + c0 + d) (c1 + d) = φ * (U c1 c0 + (d : ℝ)) := by
  unfold U
  push_cast
  have h1 : φ * φ⁻¹ = 1 := phi_mul_inv
  have h2 : 1 + φ⁻¹ = φ := by linarith [phi_sub_inv]
  linear_combination ((c1 : ℝ) + (d : ℝ)) * h2 + (c0 : ℝ) * h1.symm

lemma V_step (c1 c0 d : ℤ) :
    V (c1 + c0 + d) (c1 + d) = ψ * (V c1 c0 + (d : ℝ)) := by
  unfold V
  push_cast
  have h1 : 1 - φ = ψ := Real.one_sub_goldenConj
  have h2 : φ * ψ = -1 := Real.goldenRatio_mul_goldenConj
  linear_combination ((c1 : ℝ) + (d : ℝ)) * h1 + (c0 : ℝ) * h2

lemma c0_eq_U_sub_V (c1 c0 : ℤ) :
    (c0 : ℝ) = (U c1 c0 - V c1 c0) / Real.sqrt 5 := by
  unfold U V
  rw [eq_div_iff sqrt5_ne_zero]
  have h : φ + φ⁻¹ = Real.sqrt 5 := phi_add_inv
  linear_combination -(c0 : ℝ) * h

lemma binet_comb (m : ℕ) (c1 c0 : ℤ) :
    ((Nat.fib (m + 1) : ℤ) * c1 + (Nat.fib m : ℤ) * c0 : ℝ) =
      (U c1 c0 * φ ^ (m + 1) - V c1 c0 * ψ ^ (m + 1)) / Real.sqrt 5 := by
  push_cast
  rw [Real.coe_fib_eq (m + 1), Real.coe_fib_eq m]
  unfold U V
  have h1 : φ * φ⁻¹ = 1 := phi_mul_inv
  have h2 : φ * ψ = -1 := Real.goldenRatio_mul_goldenConj
  have hf1 : φ⁻¹ * φ ^ (m + 1) = φ ^ m := by
    rw [pow_succ]; calc φ⁻¹ * (φ ^ m * φ) = φ ^ m * (φ * φ⁻¹) := by ring
      _ = φ ^ m := by rw [h1, mul_one]
  have hf2 : φ * ψ ^ (m + 1) = -ψ ^ m := by
    rw [pow_succ]; calc φ * (ψ ^ m * ψ) = ψ ^ m * (φ * ψ) := by ring
      _ = -ψ ^ m := by rw [h2]; ring
  have hnum :
      (φ ^ (m + 1) - ψ ^ (m + 1)) * (c1 : ℝ) + (φ ^ m - ψ ^ m) * (c0 : ℝ) =
        ((c1 : ℝ) + φ⁻¹ * (c0 : ℝ)) * φ ^ (m + 1) - ((c1 : ℝ) - φ * (c0 : ℝ)) * ψ ^ (m + 1) := by
    linear_combination -(c0 : ℝ) * hf1 - (c0 : ℝ) * hf2
  calc
    (φ ^ (m + 1) - ψ ^ (m + 1)) / Real.sqrt 5 * (c1 : ℝ) +
        (φ ^ m - ψ ^ m) / Real.sqrt 5 * (c0 : ℝ)
        = ((φ ^ (m + 1) - ψ ^ (m + 1)) * (c1 : ℝ) + (φ ^ m - ψ ^ m) * (c0 : ℝ)) / Real.sqrt 5 := by ring
    _ = (((c1 : ℝ) + φ⁻¹ * (c0 : ℝ)) * φ ^ (m + 1) -
          ((c1 : ℝ) - φ * (c0 : ℝ)) * ψ ^ (m + 1)) / Real.sqrt 5 := by rw [hnum]

/-! ### Forward reachability invariant on V -/

noncomputable def vLo (n : ℕ) (ap bp : Bool) : ℝ :=
  match ap, bp with
  | false, false => -(n : ℝ) * φ⁻¹ - φ⁻¹ ^ 2
  | false, true  => -(n : ℝ) * φ⁻¹ - 1
  | true,  false => (n : ℝ) * φ⁻¹ ^ 2 - φ⁻¹ ^ 2
  | true,  true  => (n : ℝ) * φ⁻¹ ^ 2 - 1

noncomputable def vHi (n : ℕ) (ap bp : Bool) : ℝ :=
  match ap, bp with
  | false, false => (n : ℝ) * φ⁻¹ ^ 2 + φ⁻¹
  | false, true  => (n : ℝ) * φ⁻¹ ^ 2 - φ⁻¹ ^ 2
  | true,  false => (n : ℝ) + φ⁻¹
  | true,  true  => (n : ℝ) - φ⁻¹ ^ 2

lemma vLo_universal (n : ℕ) (ap bp : Bool) : -(n : ℝ) * φ⁻¹ - 1 ≤ vLo n ap bp := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : φ⁻¹ ^ 2 = 1 - φ⁻¹ := phi_inv_sq
  cases ap <;> cases bp <;> simp only [vLo] <;> nlinarith [phi_inv_pos, phi_inv_lt_one]

lemma vHi_universal (n : ℕ) (ap bp : Bool) : vHi n ap bp ≤ (n : ℝ) + φ⁻¹ := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : φ⁻¹ ^ 2 = 1 - φ⁻¹ := phi_inv_sq
  cases ap <;> cases bp <;> simp only [vHi] <;> nlinarith [phi_inv_pos, phi_inv_lt_one]

lemma V_step_bounds (n : ℕ) (ap bp a b : Bool) (c1 c0 : ℤ)
    (hlo : vLo n ap bp < V c1 c0) (hhi : V c1 c0 < vHi n ap bp)
    (ha : ¬ (ap = true ∧ a = true)) (hb : ¬ (bp = true ∧ b = true)) :
    let d := delta n (a, b)
    vLo n a b < V (c1 + c0 + d) (c1 + d) ∧ V (c1 + c0 + d) (c1 + d) < vHi n a b := by
  intro d
  rw [V_step]
  have hpsi : ψ = -φ⁻¹ := by linarith [phi_inv_eq]
  rw [hpsi]
  have hinv_pos : (0 : ℝ) < φ⁻¹ := phi_inv_pos
  have hsq : φ⁻¹ ^ 2 = 1 - φ⁻¹ := phi_inv_sq
  have hcube : φ⁻¹ ^ 3 = 2 * φ⁻¹ - 1 := by
    calc φ⁻¹ ^ 3 = φ⁻¹ * φ⁻¹ ^ 2 := by ring
      _ = φ⁻¹ * (1 - φ⁻¹) := by rw [hsq]
      _ = φ⁻¹ - φ⁻¹ ^ 2 := by ring
      _ = 2 * φ⁻¹ - 1 := by rw [hsq]; ring
  have h1 : -φ⁻¹ * (vHi n ap bp + (d : ℝ)) < -φ⁻¹ * (V c1 c0 + (d : ℝ)) := by nlinarith
  have h2 : -φ⁻¹ * (V c1 c0 + (d : ℝ)) < -φ⁻¹ * (vLo n ap bp + (d : ℝ)) := by nlinarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  constructor
  · refine lt_of_le_of_lt ?_ h1
    cases ap <;> cases bp <;> cases a <;> cases b <;>
      simp_all only [vLo, vHi, delta, d, ↓reduceIte, Bool.false_eq_true, not_true_eq_false,
        and_true, false_and, and_false, not_false_eq_true, Int.cast_sub, Int.cast_mul,
        Int.cast_neg, Int.cast_natCast, Int.cast_one, Int.cast_zero, mul_one, mul_zero,
        sub_zero, zero_sub] <;>
      nlinarith [hsq, hcube, phi_inv_pos, phi_inv_lt_one]
  · refine lt_of_lt_of_le h2 ?_
    cases ap <;> cases bp <;> cases a <;> cases b <;>
      simp_all only [vLo, vHi, delta, d, ↓reduceIte, Bool.false_eq_true, not_true_eq_false,
        and_true, false_and, and_false, not_false_eq_true, Int.cast_sub, Int.cast_mul,
        Int.cast_neg, Int.cast_natCast, Int.cast_one, Int.cast_zero, mul_one, mul_zero,
        sub_zero, zero_sub] <;>
      nlinarith [hsq, hcube, phi_inv_pos, phi_inv_lt_one]

lemma reachable_VBounds (n : ℕ) (hn : 0 < n) {q : State} (hr : Reachable n q) :
    vLo n q.1 q.2.1 < V q.2.2.1 q.2.2.2 ∧ V q.2.2.1 q.2.2.2 < vHi n q.1 q.2.1 := by
  rcases hr with ⟨w, hw⟩
  induction w using List.reverseRecOn generalizing q with
  | nil =>
    simp only [run0_nil, Option.some.injEq] at hw
    subst hw
    simp only [start0, V, vLo, vHi, Int.cast_zero, mul_zero, sub_self]
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hsq : φ⁻¹ ^ 2 = 1 - φ⁻¹ := phi_inv_sq
    constructor <;> nlinarith [phi_inv_pos, phi_inv_lt_one]
  | append_singleton w ab ih =>
    rcases ab with ⟨a, b⟩
    rw [run0_snoc] at hw
    cases hp : run0 n start0 w with
    | none => simp [hp] at hw
    | some p =>
      simp only [hp, Option.bind_some] at hw
      have hprev := ih hp
      rcases p with ⟨ap, bp, c1, c0⟩
      simp only [step0] at hw
      by_cases hbad : ((ap && a) || (bp && b)) = true
      · simp [hbad] at hw
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hw
        subst hw
        have hok := mt (bool_reject_iff ap bp a b).mpr hbad
        exact V_step_bounds n ap bp a b c1 c0 hprev.1 hprev.2 (fun h => hok (Or.inl h))
          (fun h => hok (Or.inr h))

/-! ### Co-accessibility upper bound on U -/

noncomputable def uHi (n : ℕ) (ap : Bool) : ℝ :=
  if ap then (n : ℝ) else (n : ℝ) * φ

lemma abs_psi_eq : |ψ| = φ⁻¹ := by
  have h : ψ = -φ⁻¹ := by linarith [phi_inv_eq]
  rw [h, abs_neg, abs_of_pos phi_inv_pos]

lemma pow_abs_psi_le (k : ℕ) (m : ℕ) (h : k ≤ m) : |ψ ^ m| ≤ φ⁻¹ ^ k := by
  rw [abs_pow, abs_psi_eq]
  exact pow_le_pow_of_le_one (le_of_lt phi_inv_pos) (le_of_lt phi_inv_lt_one) h

set_option maxHeartbeats 400000 in
lemma live_U_lt (n : ℕ) (hn : 0 < n) (ap bp : Bool) (c1 c0 : ℤ)
    (hvlo : -(n : ℝ) * φ⁻¹ - 1 < V c1 c0) (hvhi : V c1 c0 < (n : ℝ) + φ⁻¹)
    (hlive : Live n (ap, bp, c1, c0)) :
    U c1 c0 < uHi n ap := by
  classical
  rcases hlive with ⟨w, q', hrun, hacc⟩
  rw [run0_suffix_eq] at hrun
  by_cases hv : Valid (w.map Prod.fst) ∧ Valid (w.map Prod.snd) ∧
      ¬ (ap = true ∧ (w.map Prod.fst).head? = some true) ∧
      ¬ (bp = true ∧ (w.map Prod.snd).head? = some true)
  · rw [if_pos hv] at hrun
    injection hrun with hq'
    subst hq'
    simp only at hacc
    set m := w.length
    have hval_x : value (w.map Prod.fst) + 1 ≤ Nat.fib (m + 2 - ap.toNat) := by
      cases ap with
      | false =>
        simpa [m] using value_le_fib hv.1
      | true =>
        have hhd : (w.map Prod.fst).head? ≠ some true := fun h => hv.2.2.1 ⟨rfl, h⟩
        simpa [m] using value_le_fib_of_head_ne_true hv.1 hhd
    have hlin_int : (Nat.fib (m + 1) : ℤ) * c1 + (Nat.fib m : ℤ) * c0 ≤
        (n : ℤ) * (value (w.map Prod.fst) : ℤ) := by
      have : (0 : ℤ) ≤ (value (w.map Prod.snd) : ℤ) := Nat.cast_nonneg _
      linarith
    by_contra hge
    push_neg at hge
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hsq : φ⁻¹ ^ 2 = 1 - φ⁻¹ := phi_inv_sq
    have hcube : φ⁻¹ ^ 3 = 2 * φ⁻¹ - 1 := by
      calc φ⁻¹ ^ 3 = φ⁻¹ * φ⁻¹ ^ 2 := by ring
        _ = φ⁻¹ * (1 - φ⁻¹) := by rw [hsq]
        _ = φ⁻¹ - φ⁻¹ ^ 2 := by ring
        _ = 2 * φ⁻¹ - 1 := by rw [hsq]; ring
    cases hm : m with
    | zero =>
      have hw0 : w = [] := List.eq_nil_of_length_eq_zero hm
      rw [hm] at hacc
      subst hw0
      simp only [List.map_nil, value_nil, Nat.cast_zero, mul_zero, sub_zero, add_zero, zero_add,
        Nat.fib_one, Nat.fib_zero, Nat.cast_one, one_mul, zero_mul] at hacc
      have hUeq : U c1 c0 = -V c1 c0 * φ⁻¹ ^ 2 := by
        unfold U V
        rw [hacc]
        have hmul : φ * φ⁻¹ ^ 2 = φ⁻¹ := by
          calc φ * φ⁻¹ ^ 2 = (φ * φ⁻¹) * φ⁻¹ := by ring
            _ = φ⁻¹ := by rw [phi_mul_inv, one_mul]
        simp only [Int.cast_zero, zero_add, zero_sub]
        linear_combination -(c0 : ℝ) * hmul
      have hU_lt_n : U c1 c0 < (n : ℝ) := by
        rw [hUeq]
        have : -V c1 c0 < (n : ℝ) * φ⁻¹ + 1 := by linarith
        have h1 : -V c1 c0 * φ⁻¹ ^ 2 < ((n : ℝ) * φ⁻¹ + 1) * φ⁻¹ ^ 2 := by
          have : 0 < φ⁻¹ ^ 2 := sq_pos_of_pos phi_inv_pos
          nlinarith
        have h2 : ((n : ℝ) * φ⁻¹ + 1) * φ⁻¹ ^ 2 = (n : ℝ) * φ⁻¹ ^ 3 + φ⁻¹ ^ 2 := by ring
        rw [h2, hcube, hsq] at h1
        nlinarith [phi_gt_16, phi_lt_162, phi_sub_inv]
      have hn_le_uHi : (n : ℝ) ≤ uHi n ap := by
        cases ap <;> simp only [uHi, ↓reduceIte, Bool.false_eq_true] <;> nlinarith [phi_gt_one]
      linarith
    | succ m' =>
      have hlin_real :
          ((Nat.fib (m + 1) : ℤ) * c1 + (Nat.fib m : ℤ) * c0 : ℝ) ≤
            (n : ℝ) * ((Nat.fib (m + 2 - ap.toNat) : ℝ) - 1) := by
        have h1 : ((Nat.fib (m + 1) : ℤ) * c1 + (Nat.fib m : ℤ) * c0 : ℝ) ≤
            (n : ℝ) * (value (w.map Prod.fst) : ℝ) := by exact_mod_cast hlin_int
        have h2 : (value (w.map Prod.fst) : ℝ) ≤ (Nat.fib (m + 2 - ap.toNat) : ℝ) - 1 := by
          have : (value (w.map Prod.fst) : ℝ) + 1 ≤ (Nat.fib (m + 2 - ap.toNat) : ℝ) := by
            exact_mod_cast hval_x
          linarith
        nlinarith
      rw [binet_comb, Real.coe_fib_eq (m + 2 - ap.toNat)] at hlin_real
      have hUφ : uHi n ap * φ ^ (m + 1) = (n : ℝ) * φ ^ (m + 2 - ap.toNat) := by
        cases ap with
        | false =>
          simp only [uHi, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.sub_zero]
          ring
        | true =>
          simp only [uHi, ↓reduceIte, Bool.toNat_true]
          have hidx : m + 2 - 1 = m + 1 := by omega
          rw [hidx]
      have hge_pow : (n : ℝ) * φ ^ (m + 2 - ap.toNat) ≤ U c1 c0 * φ ^ (m + 1) := by
        rw [← hUφ]
        exact mul_le_mul_of_nonneg_right hge (pow_nonneg (le_of_lt phi_pos) _)
      have hkey : ((n : ℝ) * ψ ^ (m + 2 - ap.toNat) - V c1 c0 * ψ ^ (m + 1)) / Real.sqrt 5 +
          (n : ℝ) ≤ 0 := by
        have hpos : (0 : ℝ) < Real.sqrt 5 := sqrt5_pos
        have h1 : ((n : ℝ) * φ ^ (m + 2 - ap.toNat) - V c1 c0 * ψ ^ (m + 1)) / Real.sqrt 5 ≤
            (U c1 c0 * φ ^ (m + 1) - V c1 c0 * ψ ^ (m + 1)) / Real.sqrt 5 := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hpos)
          linarith
        have h2 : (n : ℝ) * ((φ ^ (m + 2 - ap.toNat) - ψ ^ (m + 2 - ap.toNat)) / Real.sqrt 5 - 1) =
            ((n : ℝ) * φ ^ (m + 2 - ap.toNat) - (n : ℝ) * ψ ^ (m + 2 - ap.toNat)) / Real.sqrt 5 -
              (n : ℝ) := by ring
        have h3 : ((n : ℝ) * φ ^ (m + 2 - ap.toNat) - V c1 c0 * ψ ^ (m + 1)) / Real.sqrt 5 -
            ((n : ℝ) * φ ^ (m + 2 - ap.toNat) - (n : ℝ) * ψ ^ (m + 2 - ap.toNat)) / Real.sqrt 5 =
            ((n : ℝ) * ψ ^ (m + 2 - ap.toNat) - V c1 c0 * ψ ^ (m + 1)) / Real.sqrt 5 := by ring
        linarith
      have habsV : |V c1 c0| < (n : ℝ) + φ⁻¹ := by
        rw [abs_lt]
        constructor <;> nlinarith [phi_inv_pos, phi_inv_lt_one, phi_sub_inv, phi_gt_16]
      cases hm' : m' with
      | zero =>
        have hm1 : m = 1 := by omega
        rw [hm1] at hkey
        have hpsi : ψ = -φ⁻¹ := by linarith [phi_inv_eq]
        cases ap with
        | false =>
          simp only [Bool.toNat_false, Nat.sub_zero] at hkey
          rw [hpsi] at hkey
          have hnum : -((n : ℝ) * φ⁻¹ + φ⁻¹ ^ 3) <
              (n : ℝ) * (-φ⁻¹) ^ 3 - V c1 c0 * (-φ⁻¹) ^ 2 := by
            have h3 : (-φ⁻¹) ^ 3 = -φ⁻¹ ^ 3 := by ring
            have h2 : (-φ⁻¹) ^ 2 = φ⁻¹ ^ 2 := by ring
            rw [h3, h2]
            have hv2 : V c1 c0 * φ⁻¹ ^ 2 < ((n : ℝ) + φ⁻¹) * φ⁻¹ ^ 2 := by
              nlinarith [sq_pos_of_pos phi_inv_pos]
            have hsum : φ⁻¹ ^ 2 + φ⁻¹ ^ 3 = φ⁻¹ := by linarith [hsq, hcube]
            have hexp : ((n : ℝ) + φ⁻¹) * φ⁻¹ ^ 2 = (n : ℝ) * φ⁻¹ ^ 2 + φ⁻¹ ^ 3 := by ring
            have hmul : (n : ℝ) * φ⁻¹ ^ 3 + (n : ℝ) * φ⁻¹ ^ 2 = (n : ℝ) * φ⁻¹ := by
              linear_combination (n : ℝ) * hsum
            linarith
          have hdiv : -(((n : ℝ) * φ⁻¹ + φ⁻¹ ^ 3) / Real.sqrt 5) <
              ((n : ℝ) * (-φ⁻¹) ^ 3 - V c1 c0 * (-φ⁻¹) ^ 2) / Real.sqrt 5 := by
            rw [← neg_div]
            exact div_lt_div_of_pos_right hnum sqrt5_pos
          have hbig : ((n : ℝ) * φ⁻¹ + φ⁻¹ ^ 3) / Real.sqrt 5 < (n : ℝ) := by
            rw [div_lt_iff₀ sqrt5_pos]
            have h1 : (n : ℝ) * φ⁻¹ < (n : ℝ) := by
              nlinarith [phi_inv_lt_one, hn']
            have h2 : φ⁻¹ ^ 3 < 1 := by linarith [hcube, phi_inv_lt_one]
            have h3 : 2 * (n : ℝ) < (n : ℝ) * Real.sqrt 5 := by
              nlinarith [sqrt5_gt_two, hn']
            linarith
          linarith [hkey, hdiv, hbig]
        | true =>
          simp only [Bool.toNat_true] at hkey
          have hidx : 1 + 2 - 1 = 2 := by omega
          rw [hidx, hpsi] at hkey
          have h2 : (-φ⁻¹) ^ 2 = φ⁻¹ ^ 2 := by ring
          rw [h2] at hkey
          have hnum : -φ⁻¹ ^ 3 < (n : ℝ) * φ⁻¹ ^ 2 - V c1 c0 * φ⁻¹ ^ 2 := by
            have hv2 : V c1 c0 * φ⁻¹ ^ 2 < ((n : ℝ) + φ⁻¹) * φ⁻¹ ^ 2 := by
              nlinarith [sq_pos_of_pos phi_inv_pos]
            have hexp : ((n : ℝ) + φ⁻¹) * φ⁻¹ ^ 2 = (n : ℝ) * φ⁻¹ ^ 2 + φ⁻¹ ^ 3 := by ring
            linarith
          have hdiv : -(φ⁻¹ ^ 3 / Real.sqrt 5) <
              ((n : ℝ) * φ⁻¹ ^ 2 - V c1 c0 * φ⁻¹ ^ 2) / Real.sqrt 5 := by
            rw [← neg_div]
            exact div_lt_div_of_pos_right hnum sqrt5_pos
          have hbig : φ⁻¹ ^ 3 / Real.sqrt 5 < (n : ℝ) := by
            rw [div_lt_iff₀ sqrt5_pos]
            have h2 : φ⁻¹ ^ 3 < 1 := by linarith [hcube, phi_inv_lt_one]
            have h3 : 2 * (n : ℝ) < (n : ℝ) * Real.sqrt 5 := by
              nlinarith [sqrt5_gt_two, hn']
            linarith
          linarith [hkey, hdiv, hbig]
      | succ m'' =>
        have hm3 : 3 ≤ m + 1 := by omega
        have hm3' : 3 ≤ m + 2 - ap.toNat := by cases ap <;> simp <;> omega
        have hp1 : |ψ ^ (m + 1)| ≤ φ⁻¹ ^ 3 := pow_abs_psi_le 3 (m + 1) hm3
        have hp2 : |ψ ^ (m + 2 - ap.toNat)| ≤ φ⁻¹ ^ 3 := pow_abs_psi_le 3 _ hm3'
        have hb1 : |V c1 c0 * ψ ^ (m + 1)| ≤ ((n : ℝ) + φ⁻¹) * φ⁻¹ ^ 3 := by
          rw [abs_mul]
          exact mul_le_mul (le_of_lt habsV) hp1 (abs_nonneg _) (by linarith [phi_inv_pos])
        have hb2 : |(n : ℝ) * ψ ^ (m + 2 - ap.toNat)| ≤ (n : ℝ) * φ⁻¹ ^ 3 := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
          exact mul_le_mul_of_nonneg_left hp2 (Nat.cast_nonneg n)
        have hnum : -((2 * (n : ℝ) + φ⁻¹) * φ⁻¹ ^ 3) ≤
            (n : ℝ) * ψ ^ (m + 2 - ap.toNat) - V c1 c0 * ψ ^ (m + 1) := by
          have := (abs_le.mp hb1).2
          have := (abs_le.mp hb2).1
          linarith
        have hdiv : -(((2 * (n : ℝ) + φ⁻¹) * φ⁻¹ ^ 3) / Real.sqrt 5) ≤
            ((n : ℝ) * ψ ^ (m + 2 - ap.toNat) - V c1 c0 * ψ ^ (m + 1)) / Real.sqrt 5 := by
          rw [← neg_div]
          exact div_le_div_of_nonneg_right hnum (le_of_lt sqrt5_pos)
        have hbig : ((2 * (n : ℝ) + φ⁻¹) * φ⁻¹ ^ 3) / Real.sqrt 5 < (n : ℝ) := by
          clear hacc hlin_int hval_x hlin_real hUφ hge_pow hkey habsV hp1 hp2 hb1 hb2 hnum hdiv hv hge
          rw [div_lt_iff₀ sqrt5_pos]
          have hphi3 : φ⁻¹ ^ 3 < (1 : ℝ) / 4 := by
            have : φ⁻¹ < (62 : ℝ) / 100 := by linarith [phi_sub_inv, phi_lt_162]
            linarith [hcube]
          have hmul : (2 * (n : ℝ) + φ⁻¹) * φ⁻¹ ^ 3 < (2 * (n : ℝ) + 1) * (1 / 4) := by
            have h1 : 0 < 2 * (n : ℝ) + φ⁻¹ := by linarith [phi_inv_pos]
            have h2 : (2 * (n : ℝ) + φ⁻¹) * φ⁻¹ ^ 3 < (2 * (n : ℝ) + φ⁻¹) * (1 / 4) :=
              mul_lt_mul_of_pos_left hphi3 h1
            linarith [phi_inv_lt_one]
          have h2n : 2 * (n : ℝ) < (n : ℝ) * Real.sqrt 5 := by
            have h0 : (0 : ℝ) < (n : ℝ) := by linarith
            calc 2 * (n : ℝ) = (n : ℝ) * 2 := by ring
              _ < (n : ℝ) * Real.sqrt 5 := mul_lt_mul_of_pos_left sqrt5_gt_two h0
          linarith [hmul, h2n, hn']
        linarith [hkey, hdiv, hbig]
  · rw [if_neg hv] at hrun
    cases hrun

/-! ### Three sound strip merges and two corners -/

lemma lang_eq_of_b_dead (n : ℕ) (ap : Bool) (c1 c0 : ℤ)
    (hdead : ∀ a : Bool, ¬ (ap = true ∧ a = true) →
      ¬ Live n (a, true, c1 + c0 + delta n (a, true), c1 + delta n (a, true))) :
    Lang n (ap, true, c1, c0) = Lang n (ap, false, c1, c0) := by
  ext w
  cases w with
  | nil => simp [Lang, run0_nil]
  | cons ab t =>
    rcases ab with ⟨a, b⟩
    simp only [lang_cons_iff, step0]
    cases b with
    | false =>
      simp only [Bool.and_false, Bool.or_false]
    | true =>
      simp only [Bool.and_true, Bool.or_true, Bool.and_false, Bool.or_false, ↓reduceIte,
        reduceCtorEq, false_and, exists_false, false_iff]
      by_cases hapa : (ap && a) = true
      · simp [hapa]
      · simp only [hapa, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, exists_eq_left']
        intro ht
        have hna : ¬ (ap = true ∧ a = true) := fun ⟨h1, h2⟩ => hapa (by simp [h1, h2])
        exact hdead a hna ⟨t, ht⟩

lemma lang_eq_of_a_dead (n : ℕ) (bp : Bool) (c1 c0 : ℤ)
    (hdead : ∀ b : Bool, ¬ (bp = true ∧ b = true) →
      ¬ Live n (true, b, c1 + c0 + delta n (true, b), c1 + delta n (true, b))) :
    Lang n (true, bp, c1, c0) = Lang n (false, bp, c1, c0) := by
  ext w
  cases w with
  | nil => simp [Lang, run0_nil]
  | cons ab t =>
    rcases ab with ⟨a, b⟩
    simp only [lang_cons_iff, step0]
    cases a with
    | false =>
      simp only [Bool.and_false, Bool.false_or]
    | true =>
      simp only [Bool.and_true, Bool.true_or, Bool.false_or, ↓reduceIte,
        reduceCtorEq, false_and, exists_false, false_iff]
      by_cases hbpb : (bp && b) = true
      · simp [hbpb]
      · simp only [hbpb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, exists_eq_left']
        intro ht
        have hnb : ¬ (bp = true ∧ b = true) := fun ⟨h1, h2⟩ => hbpb (by simp [h1, h2])
        exact hdead b hnb ⟨t, ht⟩

lemma V_step_universal (n : ℕ) (a b : Bool) (c1 c0 : ℤ)
    (hvlo : -(n : ℝ) * φ⁻¹ - 1 < V c1 c0) (hvhi : V c1 c0 < (n : ℝ) + φ⁻¹) :
    -(n : ℝ) * φ⁻¹ - 1 < V (c1 + c0 + delta n (a, b)) (c1 + delta n (a, b)) ∧
    V (c1 + c0 + delta n (a, b)) (c1 + delta n (a, b)) < (n : ℝ) + φ⁻¹ := by
  rw [V_step]
  have hpsi : ψ = -φ⁻¹ := by linarith [phi_inv_eq]
  rw [hpsi]
  have hsq : φ⁻¹ ^ 2 = 1 - φ⁻¹ := phi_inv_sq
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd_lo : -(n : ℝ) ≤ (delta n (a, b) : ℝ) := by
    cases a <;> cases b <;> simp [delta] <;> linarith
  have hd_hi : (delta n (a, b) : ℝ) ≤ 1 := by
    cases a <;> cases b <;> simp [delta] <;> linarith
  constructor <;> nlinarith [phi_inv_pos, phi_inv_lt_one, hsq]

lemma strip1_lang_eq (n : ℕ) (hn : 0 < n) (c1 c0 : ℤ)
    (hvlo : -(n : ℝ) * φ⁻¹ - 1 < V c1 c0) (hvhi : V c1 c0 < (n : ℝ) + φ⁻¹)
    (hU : (n : ℝ) * φ - 1 ≤ U c1 c0) :
    Lang n (false, true, c1, c0) = Lang n (false, false, c1, c0) := by
  apply lang_eq_of_b_dead
  intro a _ hlive
  have hVb := V_step_universal n a true c1 c0 hvlo hvhi
  have hU' := live_U_lt n hn a true _ _ hVb.1 hVb.2 hlive
  rw [U_step] at hU'
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  cases a with
  | false =>
    simp only [delta, Bool.false_eq_true, ↓reduceIte, mul_zero, sub_zero, Int.cast_one, uHi] at hU'
    have h1 : (n : ℝ) * φ * φ ≤ φ * (U c1 c0 + 1) := by nlinarith [phi_pos]
    have h2 : (n : ℝ) * φ ≤ (n : ℝ) * φ * φ := by
      have h0 : 0 < (n : ℝ) * φ := by positivity
      nlinarith [phi_gt_one]
    linarith
  | true =>
    simp only [delta, ↓reduceIte, mul_one, Int.cast_sub, Int.cast_one, Int.cast_natCast, uHi] at hU'
    have hmul : φ * ((n : ℝ) * φ - (n : ℝ)) = (n : ℝ) := by
      have : φ - 1 = φ⁻¹ := by linarith [phi_sub_inv]
      calc φ * ((n : ℝ) * φ - (n : ℝ)) = (n : ℝ) * (φ * (φ - 1)) := by ring
        _ = (n : ℝ) * (φ * φ⁻¹) := by rw [this]
        _ = (n : ℝ) := by rw [phi_mul_inv, mul_one]
    nlinarith [phi_pos, hmul]

lemma strip2_lang_eq (n : ℕ) (hn : 0 < n) (c1 c0 : ℤ)
    (hvlo : -(n : ℝ) * φ⁻¹ - 1 < V c1 c0) (hvhi : V c1 c0 < (n : ℝ) + φ⁻¹)
    (hU : (n : ℝ) - 1 ≤ U c1 c0) :
    Lang n (true, true, c1, c0) = Lang n (true, false, c1, c0) := by
  apply lang_eq_of_b_dead
  intro a ha hlive
  have haf : a = false := by cases a; rfl; exact (ha ⟨rfl, rfl⟩).elim
  subst haf
  have hVb := V_step_universal n false true c1 c0 hvlo hvhi
  have hU' := live_U_lt n hn false true _ _ hVb.1 hVb.2 hlive
  rw [U_step] at hU'
  simp only [delta, Bool.false_eq_true, ↓reduceIte, mul_zero, sub_zero, Int.cast_one, uHi] at hU'
  nlinarith [phi_pos]

lemma corner1_empty (n : ℕ) (c1 c0 : ℤ)
    (hU1 : (n : ℝ) * φ - 1 ≤ U c1 c0) (hU2 : U c1 c0 < (n : ℝ) * φ)
    (hV1 : vLo n false true < V c1 c0) (hV2 : V c1 c0 ≤ vLo n false false) :
    False := by
  simp only [vLo] at hV1 hV2
  have hc0 := c0_eq_U_sub_V c1 c0
  have hdiff_lo : (n : ℝ) * Real.sqrt 5 - φ⁻¹ ≤ U c1 c0 - V c1 c0 := by
    have h1 : φ + φ⁻¹ = Real.sqrt 5 := phi_add_inv
    have h2 : φ⁻¹ ^ 2 = 1 - φ⁻¹ := phi_inv_sq
    nlinarith
  have hdiff_hi : U c1 c0 - V c1 c0 < (n : ℝ) * Real.sqrt 5 + 1 := by
    have h1 : φ + φ⁻¹ = Real.sqrt 5 := phi_add_inv
    nlinarith
  have hc0_lo : (n : ℝ) - 1 < (c0 : ℝ) := by
    rw [hc0, lt_div_iff₀ sqrt5_pos]
    nlinarith [sqrt5_gt_two, phi_inv_lt_one]
  have hc0_hi : (c0 : ℝ) < (n : ℝ) + 1 := by
    rw [hc0, div_lt_iff₀ sqrt5_pos]
    nlinarith [sqrt5_gt_two]
  have hc0_eq : c0 = (n : ℤ) := by
    have h1 : (n : ℤ) - 1 < c0 := by exact_mod_cast hc0_lo
    have h2 : c0 < (n : ℤ) + 1 := by exact_mod_cast hc0_hi
    omega
  subst hc0_eq
  unfold U at hU1 hU2
  unfold V at hV1
  push_cast at hU1 hU2 hV1
  have hsub : φ - φ⁻¹ = 1 := phi_sub_inv
  have hmul : (n : ℝ) * φ - (n : ℝ) * φ⁻¹ = (n : ℝ) := by linear_combination (n : ℝ) * hsub
  have hc1_lo : (n : ℝ) - 1 ≤ (c1 : ℝ) := by linarith
  have hc1_hi : (c1 : ℝ) < (n : ℝ) := by linarith
  have hc1_eq : c1 = (n : ℤ) - 1 := by
    have h1 : (n : ℤ) - 1 ≤ c1 := by exact_mod_cast hc1_lo
    have h2 : c1 < (n : ℤ) := by exact_mod_cast hc1_hi
    omega
  subst hc1_eq
  push_cast at hV1
  nlinarith [phi_sub_inv]

lemma subsingleton_unit_corner (u0 v0 : ℝ) :
    Set.Subsingleton {p : ℤ × ℤ | u0 ≤ U p.1 p.2 ∧ U p.1 p.2 < u0 + 1 ∧
      v0 < V p.1 p.2 ∧ V p.1 p.2 ≤ v0 + φ⁻¹} := by
  rintro ⟨c1, c0⟩ ⟨hu1, hu2, hv1, hv2⟩ ⟨c1', c0'⟩ ⟨hu1', hu2', hv1', hv2'⟩
  have hdU : |U c1 c0 - U c1' c0'| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hdV : |V c1 c0 - V c1' c0'| < φ⁻¹ := by rw [abs_lt]; constructor <;> linarith
  have hc0 : ((c0 - c0' : ℤ) : ℝ) = ((U c1 c0 - U c1' c0') - (V c1 c0 - V c1' c0')) / Real.sqrt 5 := by
    push_cast
    rw [c0_eq_U_sub_V c1 c0, c0_eq_U_sub_V c1' c0']
    ring
  have habsc0 : |((c0 - c0' : ℤ) : ℝ)| < 1 := by
    rw [hc0, abs_div, abs_of_pos sqrt5_pos, div_lt_one sqrt5_pos]
    have htri := abs_sub (U c1 c0 - U c1' c0') (V c1 c0 - V c1' c0')
    have : 1 + φ⁻¹ < Real.sqrt 5 := by linarith [phi_add_inv, phi_gt_one, phi_lt_two, sqrt5_gt_two]
    linarith
  have hc0_eq : c0 = c0' := by
    have hlt : |c0 - c0'| < 1 := by exact_mod_cast habsc0
    exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp hlt)
  subst hc0_eq
  have hdV' : |((c1 - c1' : ℤ) : ℝ)| < 1 := by
    have : ((c1 - c1' : ℤ) : ℝ) = V c1 c0 - V c1' c0 := by unfold V; push_cast; ring
    rw [this]
    linarith [phi_inv_lt_one]
  have hc1_eq : c1 = c1' := by
    have hlt : |c1 - c1'| < 1 := by exact_mod_cast hdV'
    exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp hlt)
  exact Prod.ext hc1_eq rfl

/-! ### Negative tail (U ≤ -φ^(1-bp)) classification -/

noncomputable def uLo (bp : Bool) : ℝ := if bp then -1 else -φ

lemma tail_a_dead (n : ℕ) (hn : 2 ≤ n) (bp b : Bool) (c1 c0 : ℤ)
    (hU : U c1 c0 ≤ uLo bp)
    (hvlo : -(n : ℝ) * φ⁻¹ - 1 < V c1 c0) (hvhi : V c1 c0 < (n : ℝ) + φ⁻¹) :
    ¬ Live n (true, b, c1 + c0 + delta n (true, b), c1 + delta n (true, b)) := by
  classical
  rintro ⟨w, q', hrun, hacc⟩
  rw [run0_suffix_eq] at hrun
  by_cases hv : Valid (w.map Prod.fst) ∧ Valid (w.map Prod.snd) ∧
      ¬ (true = true ∧ (w.map Prod.fst).head? = some true) ∧
      ¬ (b = true ∧ (w.map Prod.snd).head? = some true)
  · rw [if_pos hv] at hrun
    injection hrun with hq'
    subst hq'
    simp only at hacc
    set d := delta n (true, b)
    set c1' := c1 + c0 + d
    set c0' := c1 + d
    set m := w.length
    have hU' : U c1' c0' = φ * (U c1 c0 + (d : ℝ)) := U_step c1 c0 d
    have hV' : V c1' c0' = ψ * (V c1 c0 + (d : ℝ)) := V_step c1 c0 d
    have hd_le : (d : ℝ) ≤ 1 - (n : ℝ) := by
      cases b <;> simp [d, delta] <;> linarith
    have hd_ge : -(n : ℝ) ≤ (d : ℝ) := by
      cases b <;> simp [d, delta] <;> linarith
    have hU_le_neg1 : U c1 c0 ≤ -1 := by
      cases bp <;> simp only [uLo, ↓reduceIte, Bool.false_eq_true] at hU <;> linarith [phi_gt_one]
    have hU'_le : U c1' c0' ≤ -(n : ℝ) * φ := by
      rw [hU']
      nlinarith [phi_pos]
    have hV'_ub : V c1' c0' < (n : ℝ) + φ⁻¹ := by
      rw [hV']
      have hpsi : ψ = -φ⁻¹ := by linarith [phi_inv_eq]
      rw [hpsi]
      have hsq : φ⁻¹ ^ 2 = 1 - φ⁻¹ := phi_inv_sq
      have : -(n : ℝ) * φ⁻¹ - 1 - (n : ℝ) < V c1 c0 + (d : ℝ) := by linarith
      nlinarith [phi_inv_pos, phi_inv_lt_one, hsq]
    have hV'_lb : -(n : ℝ) < V c1' c0' := by
      rw [hV']
      have hpsi : ψ = -φ⁻¹ := by linarith [phi_inv_eq]
      rw [hpsi]
      have : V c1 c0 + (d : ℝ) < (n : ℝ) + φ⁻¹ + (1 - (n : ℝ)) := by linarith
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [phi_inv_pos, phi_inv_lt_one]
    have hval_y : value (w.map Prod.snd) + 1 ≤ Nat.fib (m + 2) := by
      simpa [m] using value_le_fib hv.2.1
    have hlin_int : -((value (w.map Prod.snd) : ℤ)) ≤
        (Nat.fib (m + 1) : ℤ) * c1' + (Nat.fib m : ℤ) * c0' := by
      have : (0 : ℤ) ≤ (n : ℤ) * (value (w.map Prod.fst) : ℤ) := by positivity
      linarith
    have hlin_real : -((Nat.fib (m + 2) : ℝ) - 1) ≤
        ((Nat.fib (m + 1) : ℤ) * c1' + (Nat.fib m : ℤ) * c0' : ℝ) := by
      have h1 : -((value (w.map Prod.snd) : ℝ)) ≤
          ((Nat.fib (m + 1) : ℤ) * c1' + (Nat.fib m : ℤ) * c0' : ℝ) := by exact_mod_cast hlin_int
      have h2 : (value (w.map Prod.snd) : ℝ) ≤ (Nat.fib (m + 2) : ℝ) - 1 := by
        have : (value (w.map Prod.snd) : ℝ) + 1 ≤ (Nat.fib (m + 2) : ℝ) := by exact_mod_cast hval_y
        linarith
      linarith
    rw [binet_comb, Real.coe_fib_eq (m + 2)] at hlin_real
    have hpow : φ ^ (m + 2) = φ * φ ^ (m + 1) := by ring
    have hpow_ge : (1 : ℝ) ≤ φ ^ (m + 1) := one_le_pow₀ (le_of_lt phi_gt_one)
    have hpsi_bd : |ψ ^ (m + 1)| ≤ φ⁻¹ := by
      simpa using pow_abs_psi_le 1 (m + 1) (by omega)
    have hpsi_bd2 : |ψ ^ (m + 2)| ≤ φ⁻¹ ^ 2 := pow_abs_psi_le 2 (m + 2) (by omega)
    have hV'_abs : |V c1' c0'| < (n : ℝ) + φ⁻¹ := by
      rw [abs_lt]; constructor <;> linarith [phi_inv_pos]
    have hV'_term : -V c1' c0' * ψ ^ (m + 1) ≤ ((n : ℝ) + φ⁻¹) * φ⁻¹ := by
      have h1 : |-V c1' c0' * ψ ^ (m + 1)| ≤ ((n : ℝ) + φ⁻¹) * φ⁻¹ := by
        rw [abs_mul, abs_neg]
        exact mul_le_mul (le_of_lt hV'_abs) hpsi_bd (abs_nonneg _) (by linarith [phi_inv_pos])
      exact (abs_le.mp h1).2
    have hU'_term : U c1' c0' * φ ^ (m + 1) ≤ -(n : ℝ) * φ * φ ^ (m + 1) := by
      nlinarith [hpow_ge]
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hcmp : (U c1' c0' * φ ^ (m + 1) - V c1' c0' * ψ ^ (m + 1)) / Real.sqrt 5 <
        -((φ ^ (m + 2) - ψ ^ (m + 2)) / Real.sqrt 5 - 1) := by
      rw [hpow]
      have hnum : U c1' c0' * φ ^ (m + 1) - V c1' c0' * ψ ^ (m + 1) +
          φ * φ ^ (m + 1) - ψ ^ (m + 2) < Real.sqrt 5 := by
        have h1 : (-(n : ℝ) + 1) * φ * φ ^ (m + 1) ≤ (-(n : ℝ) + 1) * φ := by
          have : (-(n : ℝ) + 1) * φ ≤ 0 := by nlinarith [phi_pos]
          nlinarith [hpow_ge]
        have h2 : -ψ ^ (m + 2) ≤ φ⁻¹ ^ 2 := by
          have := (abs_le.mp hpsi_bd2).1; linarith
        have hsq : φ⁻¹ ^ 2 = 1 - φ⁻¹ := phi_inv_sq
        have hslope : -(n : ℝ) * φ + (n : ℝ) * φ⁻¹ = -(n : ℝ) := by
          linear_combination -(n : ℝ) * phi_sub_inv
        have hlin1 : (-(n : ℝ) + 1) * φ * φ ^ (m + 1) =
            -(n : ℝ) * φ * φ ^ (m + 1) + φ * φ ^ (m + 1) := by ring
        have hexp : ((n : ℝ) + φ⁻¹) * φ⁻¹ = (n : ℝ) * φ⁻¹ + φ⁻¹ ^ 2 := by ring
        linarith [hU'_term, hV'_term, h1, h2, hsq, hslope, hlin1, hexp, phi_lt_two,
          phi_inv_pos, phi_inv_lt_one, sqrt5_gt_two]
      have hdiv := div_lt_div_of_pos_right hnum sqrt5_pos
      rw [div_self sqrt5_ne_zero] at hdiv
      have hsplit : (U c1' c0' * φ ^ (m + 1) - V c1' c0' * ψ ^ (m + 1)) / Real.sqrt 5 +
          (φ * φ ^ (m + 1) - ψ ^ (m + 2)) / Real.sqrt 5 =
          (U c1' c0' * φ ^ (m + 1) - V c1' c0' * ψ ^ (m + 1) +
            φ * φ ^ (m + 1) - ψ ^ (m + 2)) / Real.sqrt 5 := by ring
      linarith
    linarith
  · rw [if_neg hv] at hrun
    cases hrun

/-- The accepted `(m, K)` pairs for a tail state `(bp, c1, c0)` where `x = 0^m` is forced. -/
def AccSet (bp : Bool) (c1 c0 : ℤ) : Set (ℕ × ℕ) :=
  {p | (p.1 = 0 ∧ p.2 = 0 ∧ c1 = 0) ∨
       (1 ≤ p.1 ∧ p.2 < Nat.fib (p.1 + 2 - bp.toNat) ∧
         -((Nat.fib (p.1 + 1) : ℤ) * c1 + (Nat.fib p.1 : ℤ) * c0) = (p.2 : ℤ))}

lemma valid_replicate_false (m : ℕ) : Valid (List.replicate m false) := by
  intro l r h
  have hmem : true ∈ List.replicate m false := by
    rw [h]
    simp
  simp at hmem

lemma value_replicate_false (m : ℕ) : value (List.replicate m false) = 0 := by
  induction m with
  | zero => exact value_nil
  | succ m ih =>
    rw [List.replicate_succ, value_cons, ih]
    simp

lemma tail_lang_mem_iff (n : ℕ) (hn : 2 ≤ n) (ap bp : Bool) (c1 c0 : ℤ)
    (hU : U c1 c0 ≤ uLo bp)
    (hvlo : -(n : ℝ) * φ⁻¹ - 1 < V c1 c0) (hvhi : V c1 c0 < (n : ℝ) + φ⁻¹)
    (w : List (Bool × Bool)) :
    w ∈ Lang n (ap, bp, c1, c0) ↔
      w.map Prod.fst = List.replicate w.length false ∧
      Valid (w.map Prod.snd) ∧
      ¬ (bp = true ∧ (w.map Prod.snd).head? = some true) ∧
      (w.length, value (w.map Prod.snd)) ∈ AccSet bp c1 c0 := by
  classical
  -- First show no true can appear in w.map Prod.fst if w ∈ Lang n (ap, bp, c1, c0)!
  have hno_a : ∀ (w' : List (Bool × Bool)), w' ∈ Lang n (ap, bp, c1, c0) →
      w'.map Prod.fst = List.replicate w'.length false := by
    intro w' hw'
    -- Find first true in w'.map Prod.fst (by induction on prefix of all-false)!
    have hstep_all_false : ∀ (k : ℕ) (ap1 bp1 : Bool) (c1_1 c0_1 : ℤ) (l : List (Bool × Bool)),
        l.length = k →
        U c1_1 c0_1 ≤ uLo bp1 →
        -(n : ℝ) * φ⁻¹ - 1 < V c1_1 c0_1 → V c1_1 c0_1 < (n : ℝ) + φ⁻¹ →
        l ∈ Lang n (ap1, bp1, c1_1, c0_1) →
        l.map Prod.fst = List.replicate k false := by
      intro k
      induction k with
      | zero =>
        intro _ _ _ _ l hl _ _ _ _
        have : l = [] := List.eq_nil_of_length_eq_zero hl
        simp [this]
      | succ k ih =>
        intro ap1 bp1 c1_1 c0_1 l hl hU1 hvlo1 hvhi1 hmem
        cases l with
        | nil => simp at hl
        | cons ab t =>
          rcases ab with ⟨a, b⟩
          simp only [List.length_cons, Nat.succ.injEq] at hl
          rw [lang_cons_iff] at hmem
          rcases hmem with ⟨q1, hst, ht⟩
          simp only [step0] at hst
          by_cases hbad : ((ap1 && a) || (bp1 && b)) = true
          · simp [hbad] at hst
          · simp only [hbad, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hst
            subst hst
            cases a with
            | true =>
              exact (tail_a_dead n hn bp1 b c1_1 c0_1 hU1 hvlo1 hvhi1 ⟨t, ht⟩).elim
            | false =>
              have hU2 : U (c1_1 + c0_1 + delta n (false, b)) (c1_1 + delta n (false, b)) ≤ uLo b := by
                rw [U_step]
                have hnb : ¬ (bp1 = true ∧ b = true) := by
                  intro ⟨h1, h2⟩; simp [h1, h2] at hbad
                cases bp1 <;> cases b <;>
                  simp_all only [uLo, delta, Bool.false_eq_true, ↓reduceIte, mul_zero, sub_zero,
                    Int.cast_zero, Int.cast_one, add_zero, not_true_eq_false, and_self]
                · nlinarith [phi_gt_one, phi_pos]
                · have : φ * (-φ + 1) = -1 := by
                    have := phi_sq_eq; nlinarith
                  nlinarith [phi_pos]
                · nlinarith [phi_pos]
              have hV2_lo : -(n : ℝ) * φ⁻¹ - 1 <
                  V (c1_1 + c0_1 + delta n (false, b)) (c1_1 + delta n (false, b)) := by
                rw [V_step]
                have hpsi : ψ = -φ⁻¹ := by linarith [phi_inv_eq]
                rw [hpsi]
                have hsq : φ⁻¹ ^ 2 = 1 - φ⁻¹ := phi_inv_sq
                cases b <;> simp only [delta, Bool.false_eq_true, ↓reduceIte, mul_zero, sub_zero,
                  Int.cast_zero, Int.cast_one, add_zero] <;>
                  nlinarith [phi_inv_pos, phi_inv_lt_one, hsq]
              have hV2_hi :
                  V (c1_1 + c0_1 + delta n (false, b)) (c1_1 + delta n (false, b)) <
                    (n : ℝ) + φ⁻¹ := by
                rw [V_step]
                have hpsi : ψ = -φ⁻¹ := by linarith [phi_inv_eq]
                rw [hpsi]
                have hsq : φ⁻¹ ^ 2 = 1 - φ⁻¹ := phi_inv_sq
                have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
                cases b <;> simp only [delta, Bool.false_eq_true, ↓reduceIte, mul_zero, sub_zero,
                  Int.cast_zero, Int.cast_one, add_zero] <;>
                  nlinarith [phi_inv_pos, phi_inv_lt_one, hsq]
              have iht := ih false b _ _ t hl hU2 hV2_lo hV2_hi ht
              simp [List.replicate_succ, iht]
    exact hstep_all_false w'.length ap bp c1 c0 w' rfl hU hvlo hvhi hw'
  constructor
  · intro hw
    have hfst := hno_a w hw
    rcases hw with ⟨q', hrun, hacc⟩
    rw [run0_suffix_eq] at hrun
    by_cases hv : Valid (w.map Prod.fst) ∧ Valid (w.map Prod.snd) ∧
        ¬ (ap = true ∧ (w.map Prod.fst).head? = some true) ∧
        ¬ (bp = true ∧ (w.map Prod.snd).head? = some true)
    · rw [if_pos hv] at hrun
      injection hrun with hq'
      subst hq'
      simp only at hacc
      refine ⟨hfst, hv.2.1, hv.2.2.2, ?_⟩
      rw [hfst, value_replicate_false] at hacc
      simp only [Nat.cast_zero, mul_zero, sub_zero] at hacc
      cases hm : w.length with
      | zero =>
        have hw0 : w = [] := List.eq_nil_of_length_eq_zero hm
        subst hw0
        simp only [List.map_nil, value_nil, Nat.cast_zero, add_zero, List.length_nil,
          zero_add, Nat.fib_one, Nat.fib_zero, Nat.cast_one, one_mul, zero_mul] at hacc
        left
        exact ⟨rfl, rfl, hacc⟩
      | succ m' =>
        right
        refine ⟨by omega, ?_, by simp only [hm] at hacc ⊢; linarith⟩
        cases bp with
        | false =>
          have := value_le_fib hv.2.1
          simp only [List.length_map, hm, Bool.toNat_false, Nat.sub_zero] at this ⊢
          omega
        | true =>
          have hhd : (w.map Prod.snd).head? ≠ some true := fun h => hv.2.2.2 ⟨rfl, h⟩
          have := value_le_fib_of_head_ne_true hv.2.1 hhd
          simp only [List.length_map, hm, Bool.toNat_true] at this ⊢
          have hidx : m' + 1 + 2 - 1 = m' + 1 + 1 := by omega
          rw [hidx]
          omega
    · rw [if_neg hv] at hrun
      simp at hrun
  · rintro ⟨hfst, hvy, hbp, hacc⟩
    have hvx : Valid (w.map Prod.fst) := hfst ▸ valid_replicate_false w.length
    have hap : ¬ (ap = true ∧ (w.map Prod.fst).head? = some true) := by
      rw [hfst]
      cases w.length <;> simp [List.replicate_succ]
    change ∃ q', run0 n (ap, bp, c1, c0) w = some q' ∧ q'.2.2.1 = 0
    rw [run0_suffix_eq, if_pos ⟨hvx, hvy, hap, hbp⟩]
    refine ⟨_, rfl, ?_⟩
    simp only [hfst, value_replicate_false, Nat.cast_zero, mul_zero, sub_zero]
    rcases hacc with ⟨hm0, hvy0, hc10⟩ | ⟨_, _, heq⟩
    · simp only at hm0 hvy0
      rw [hm0, hvy0, hc10]
      simp [Nat.fib_one, Nat.fib_zero]
    · linarith

lemma tail_lang_eq_of_accSet_eq (n : ℕ) (hn : 2 ≤ n) (ap1 bp1 ap2 bp2 : Bool)
    (c1 c0 c1' c0' : ℤ)
    (hU1 : U c1 c0 ≤ uLo bp1) (hvlo1 : -(n : ℝ) * φ⁻¹ - 1 < V c1 c0) (hvhi1 : V c1 c0 < (n : ℝ) + φ⁻¹)
    (hU2 : U c1' c0' ≤ uLo bp2) (hvlo2 : -(n : ℝ) * φ⁻¹ - 1 < V c1' c0') (hvhi2 : V c1' c0' < (n : ℝ) + φ⁻¹)
    (heq : AccSet bp1 c1 c0 = AccSet bp2 c1' c0') :
    Lang n (ap1, bp1, c1, c0) = Lang n (ap2, bp2, c1', c0') := by
  ext w
  rw [tail_lang_mem_iff n hn ap1 bp1 c1 c0 hU1 hvlo1 hvhi1 w,
      tail_lang_mem_iff n hn ap2 bp2 c1' c0' hU2 hvlo2 hvhi2 w, heq]
  have hauto : ∀ (bp : Bool) (x y : ℤ),
      Valid (w.map Prod.snd) → (w.length, value (w.map Prod.snd)) ∈ AccSet bp x y →
        ¬ (bp = true ∧ (w.map Prod.snd).head? = some true) := by
    intro bp x y hvy hmem ⟨hbp, hhd⟩
    subst hbp
    rcases hmem with ⟨hm0, _, _⟩ | ⟨_, hlt, _⟩
    · have : w = [] := List.eq_nil_of_length_eq_zero hm0
      simp [this] at hhd
    · cases hw : w with
      | nil => simp [hw] at hhd
      | cons ab t =>
        rcases ab with ⟨a, b⟩
        simp only [hw, List.map_cons, List.head?_cons, Option.some.injEq] at hhd
        subst hhd
        simp only [hw, List.length_cons, List.map_cons, value_cons, ↓reduceIte,
          List.length_map, Bool.toNat_true] at hlt
        have hidx : t.length + 1 + 2 - 1 = t.length + 2 := by omega
        rw [hidx] at hlt
        omega
  constructor
  · rintro ⟨h1, h2, _, h4⟩
    exact ⟨h1, h2, hauto bp2 c1' c0' h2 h4, h4⟩
  · rintro ⟨h1, h2, _, h4⟩
    exact ⟨h1, h2, hauto bp1 c1 c0 h2 (heq ▸ h4), h4⟩

/-! ### Stage 3A: Negative tail classification, Strip 3 exceptions, and Core-Tail decomposition -/

lemma psi_pow_eq (k : ℕ) : ψ ^ k = (-1 : ℝ) ^ k * φ⁻¹ ^ k := by
  have hpsi : ψ = -1 * φ⁻¹ := by linarith [phi_inv_eq]
  rw [hpsi, mul_pow]

lemma phi_pow_mul_inv (k : ℕ) : φ ^ k * φ⁻¹ ^ k = 1 := by
  rw [← mul_pow, phi_mul_inv, one_pow]

lemma phi_inv_pow_pos (k : ℕ) : (0 : ℝ) < φ⁻¹ ^ k :=
  pow_pos phi_inv_pos k

lemma phi_pow_pos (k : ℕ) : (0 : ℝ) < φ ^ k :=
  pow_pos phi_pos k

lemma accSet_spec {bp : Bool} {c1 c0 : ℤ} {m K : ℕ} (h : (m, K) ∈ AccSet bp c1 c0) :
    K < Nat.fib (m + 2 - bp.toNat) ∧
    (Nat.fib (m + 1) : ℤ) * c1 + (Nat.fib m : ℤ) * c0 = -(K : ℤ) ∧
    U c1 c0 * φ ^ (m + 1) - V c1 c0 * ψ ^ (m + 1) = -Real.sqrt 5 * (K : ℝ) := by
  have hlt_eq : K < Nat.fib (m + 2 - bp.toNat) ∧
      (Nat.fib (m + 1) : ℤ) * c1 + (Nat.fib m : ℤ) * c0 = -(K : ℤ) := by
    rcases h with ⟨hm0, hK0, hc10⟩ | ⟨_, hlt, heq⟩
    · simp only at hm0 hK0
      subst hm0; subst hK0
      refine ⟨?_, ?_⟩
      · cases bp <;> decide
      · simp [hc10, Nat.fib_one, Nat.fib_zero]
    · simp only at hlt heq
      exact ⟨hlt, by linarith⟩
  refine ⟨hlt_eq.1, hlt_eq.2, ?_⟩
  have hreal : ((Nat.fib (m + 1) : ℤ) * c1 + (Nat.fib m : ℤ) * c0 : ℝ) = -(K : ℝ) := by
    exact_mod_cast hlt_eq.2
  rw [binet_comb] at hreal
  rw [div_eq_iff sqrt5_ne_zero] at hreal
  linarith

lemma tail_parity_and_J {bp : Bool} {c1 c0 : ℤ} {m K : ℕ}
    (hU : U c1 c0 ≤ uLo bp) (h : (m, K) ∈ AccSet bp c1 c0) :
    (Even m ↔ 0 < V c1 c0) ∧
    (Odd m ↔ V c1 c0 < 0) ∧
    Real.sqrt 5 * ((Nat.fib (m + 2 - bp.toNat) - K : ℕ) : ℝ) ≤
      |V c1 c0| * φ⁻¹ ^ (m + 1) + 1 := by
  obtain ⟨hlt, _, hbin⟩ := accSet_spec h
  have hU_pow : U c1 c0 * φ ^ (m + 1) ≤ -φ ^ (m + 2 - bp.toNat) := by
    cases bp with
    | false =>
      simp only [uLo, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.sub_zero] at hU ⊢
      have hmul := mul_le_mul_of_nonneg_right hU (le_of_lt (phi_pow_pos (m + 1)))
      have : -φ * φ ^ (m + 1) = -φ ^ (m + 2) := by ring
      linarith
    | true =>
      simp only [uLo, ↓reduceIte, Bool.toNat_true] at hU ⊢
      have hidx : m + 2 - 1 = m + 1 := by omega
      rw [hidx]
      have hmul := mul_le_mul_of_nonneg_right hU (le_of_lt (phi_pow_pos (m + 1)))
      linarith
  have hfib : (Nat.fib (m + 2 - bp.toNat) : ℝ) * Real.sqrt 5 =
      φ ^ (m + 2 - bp.toNat) - ψ ^ (m + 2 - bp.toNat) := by
    rw [Real.coe_fib_eq, div_mul_cancel₀ _ sqrt5_ne_zero]
  have hdiff_cast : ((Nat.fib (m + 2 - bp.toNat) - K : ℕ) : ℝ) =
      (Nat.fib (m + 2 - bp.toNat) : ℝ) - (K : ℝ) := by
    rw [Nat.cast_sub (le_of_lt hlt)]
  have hpsi_le : |ψ ^ (m + 2 - bp.toNat)| ≤ 1 := by
    have := pow_abs_psi_le 0 (m + 2 - bp.toNat) (Nat.zero_le _)
    simpa using this
  have hmain : Real.sqrt 5 * ((Nat.fib (m + 2 - bp.toNat) - K : ℕ) : ℝ) ≤
      -V c1 c0 * ψ ^ (m + 1) - ψ ^ (m + 2 - bp.toNat) := by
    rw [hdiff_cast]
    linarith [hbin, hU_pow, hfib]
  have hJ_ge1 : (1 : ℝ) ≤ ((Nat.fib (m + 2 - bp.toNat) - K : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hlt
  have hnegVpsi_pos : 0 < -V c1 c0 * ψ ^ (m + 1) := by
    have hpsi1 : -ψ ^ (m + 2 - bp.toNat) ≤ 1 := by
      have := (abs_le.mp hpsi_le).1; linarith
    have hs5 : (2 : ℝ) < Real.sqrt 5 := sqrt5_gt_two
    nlinarith
  have hpsi_sign : -V c1 c0 * ψ ^ (m + 1) = (-1 : ℝ) ^ m * V c1 c0 * φ⁻¹ ^ (m + 1) := by
    rw [psi_pow_eq]
    have : (-1 : ℝ) ^ (m + 1) = -(-1 : ℝ) ^ m := by rw [pow_succ]; ring
    rw [this]; ring
  have hsign_pos : 0 < (-1 : ℝ) ^ m * V c1 c0 := by
    rw [hpsi_sign] at hnegVpsi_pos
    exact pos_of_mul_pos_left hnegVpsi_pos (le_of_lt (phi_inv_pow_pos (m + 1)))
  have hev : Even m ↔ 0 < V c1 c0 := by
    constructor
    · intro hm
      rw [hm.neg_one_pow, one_mul] at hsign_pos
      exact hsign_pos
    · intro hV
      by_contra hnot
      have hodd : Odd m := Nat.not_even_iff_odd.mp hnot
      rw [hodd.neg_one_pow] at hsign_pos
      linarith
  have hodd : Odd m ↔ V c1 c0 < 0 := by
    constructor
    · intro hm
      rw [hm.neg_one_pow] at hsign_pos
      linarith
    · intro hV
      by_contra hnot
      have hm : Even m := Nat.not_odd_iff_even.mp hnot
      rw [hm.neg_one_pow, one_mul] at hsign_pos
      linarith
  have habs_eq : -V c1 c0 * ψ ^ (m + 1) = |V c1 c0| * φ⁻¹ ^ (m + 1) := by
    rw [hpsi_sign]
    rcases Nat.even_or_odd m with hm | hm
    · rw [hm.neg_one_pow, one_mul, abs_of_pos (hev.mp hm)]
    · rw [hm.neg_one_pow, abs_of_neg (hodd.mp hm)]; ring
  refine ⟨hev, hodd, ?_⟩
  rw [habs_eq] at hmain
  have hpsi1 : -ψ ^ (m + 2 - bp.toNat) ≤ 1 := by
    have := (abs_le.mp hpsi_le).1; linarith
  linarith

set_option maxHeartbeats 400000 in
lemma tail_consec {bp : Bool} {c1 c0 : ℤ} {m K m' K' : ℕ}
    (hU : U c1 c0 ≤ uLo bp)
    (hm : (m, K) ∈ AccSet bp c1 c0) (hm' : (m', K') ∈ AccSet bp c1 c0) (hlt : m < m') :
    ∃ K2 : ℕ, (m + 2, K2) ∈ AccSet bp c1 c0 := by
  obtain ⟨hev1, hodd1, _⟩ := tail_parity_and_J hU hm
  obtain ⟨hev2, hodd2, _⟩ := tail_parity_and_J hU hm'
  have hsame : Even m ↔ Even m' := hev1.trans hev2.symm
  have hm2_le : m + 2 ≤ m' := by
    rcases Nat.even_or_odd m with h1 | h1
    · have h2 := hsame.mp h1
      rcases h1 with ⟨a, ha⟩; rcases h2 with ⟨b, hb⟩; omega
    · have h2 := Nat.not_even_iff_odd.mp (mt hsame.mpr (Nat.not_even_iff_odd.mpr h1))
      rcases h1 with ⟨a, ha⟩; rcases h2 with ⟨b, hb⟩; omega
  obtain ⟨_, _, hbin1⟩ := accSet_spec hm
  obtain ⟨hlt', _, hbin'⟩ := accSet_spec hm'
  set A2 : ℤ := -((Nat.fib (m + 3) : ℤ) * c1 + (Nat.fib (m + 2) : ℤ) * c0)
  have hA2_real : (A2 : ℝ) * Real.sqrt 5 = -U c1 c0 * φ ^ (m + 3) + V c1 c0 * ψ ^ (m + 3) := by
    have : ((-A2 : ℤ) : ℝ) = (U c1 c0 * φ ^ (m + 3) - V c1 c0 * ψ ^ (m + 3)) / Real.sqrt 5 := by
      have hEq : -A2 = (Nat.fib (m + 3) : ℤ) * c1 + (Nat.fib (m + 2) : ℤ) * c0 := by simp [A2]
      rw [hEq]
      simpa using binet_comb (m + 2) c1 c0
    push_cast at this
    rw [eq_div_iff sqrt5_ne_zero] at this
    linarith
  have hVpsi_eq : ∀ k : ℕ, (Even k ↔ Even m) → V c1 c0 * ψ ^ (k + 1) = -|V c1 c0| * φ⁻¹ ^ (k + 1) := by
    intro k hk
    rw [psi_pow_eq]
    rcases Nat.even_or_odd m with h1 | h1
    · have hk1 := hk.mpr h1
      have hpos := hev1.mp h1
      have : (-1 : ℝ) ^ (k + 1) = -1 := by rw [pow_succ, hk1.neg_one_pow]; ring
      rw [this, abs_of_pos hpos]; ring
    · have hk1 : Odd k := Nat.not_even_iff_odd.mp (mt hk.mp (Nat.not_even_iff_odd.mpr h1))
      have hneg := hodd1.mp h1
      have : (-1 : ℝ) ^ (k + 1) = 1 := by rw [pow_succ, hk1.neg_one_pow]; ring
      rw [this, abs_of_neg hneg]; ring
  have hVpsi_m : V c1 c0 * ψ ^ (m + 1) = -|V c1 c0| * φ⁻¹ ^ (m + 1) := hVpsi_eq m Iff.rfl
  have hVpsi_m2 : V c1 c0 * ψ ^ (m + 3) = -|V c1 c0| * φ⁻¹ ^ (m + 3) :=
    hVpsi_eq (m + 2) (by simp [Nat.even_add])
  have hVpsi_m' : V c1 c0 * ψ ^ (m' + 1) = -|V c1 c0| * φ⁻¹ ^ (m' + 1) :=
    hVpsi_eq m' hsame.symm
  -- 1. Show 0 ≤ A2 (since A2 > K ≥ 0!)
  have hU_neg : U c1 c0 < 0 := by
    cases bp <;> simp only [uLo, ↓reduceIte, Bool.false_eq_true] at hU <;> linarith [phi_gt_one]
  have hpow_phi_lt : φ ^ (m + 1) < φ ^ (m + 3) :=
    pow_lt_pow_right₀ phi_gt_one (by omega)
  have hpow_inv_lt : φ⁻¹ ^ (m + 3) ≤ φ⁻¹ ^ (m + 1) :=
    pow_le_pow_of_le_one (le_of_lt phi_inv_pos) (le_of_lt phi_inv_lt_one) (by omega)
  have hA2_ge : (0 : ℝ) ≤ (A2 : ℝ) * Real.sqrt 5 := by
    rw [hA2_real, hVpsi_m2]
    rw [hVpsi_m] at hbin1
    have hK_nonneg : (0 : ℝ) ≤ Real.sqrt 5 * (K : ℝ) := by positivity
    have h1 : -U c1 c0 * φ ^ (m + 1) ≤ -U c1 c0 * φ ^ (m + 3) := by nlinarith
    have h2 : -|V c1 c0| * φ⁻¹ ^ (m + 1) ≤ -|V c1 c0| * φ⁻¹ ^ (m + 3) := by
      have : 0 ≤ |V c1 c0| := abs_nonneg _
      nlinarith
    linarith
  have hA2_nonneg : (0 : ℤ) ≤ A2 := by
    have : (0 : ℝ) ≤ (A2 : ℝ) := nonneg_of_mul_nonneg_left hA2_ge sqrt5_pos
    exact_mod_cast this
  -- 2. Show A2 < Nat.fib (m + 4 - bp.toNat) by comparing with m' >= m + 2!
  have hU_plus : U c1 c0 + φ ^ (1 - bp.toNat) ≤ 0 := by
    cases bp <;> simp only [uLo, ↓reduceIte, Bool.false_eq_true, Bool.toNat_false, Bool.toNat_true,
      Nat.sub_zero, Nat.sub_self, pow_one, pow_zero] at hU ⊢ <;> linarith
  have hpow_split : ∀ k : ℕ, φ ^ (k + 2 - bp.toNat) = φ ^ (1 - bp.toNat) * φ ^ (k + 1) := by
    intro k
    cases bp with
    | false => simp only [Bool.toNat_false, Nat.sub_zero, pow_one]; ring
    | true =>
      simp only [Bool.toNat_true, Nat.sub_self, pow_zero, one_mul]
      have : k + 2 - 1 = k + 1 := by omega
      rw [this]
  have hfib_m2 : (Nat.fib (m + 4 - bp.toNat) : ℝ) * Real.sqrt 5 =
      φ ^ (1 - bp.toNat) * φ ^ (m + 3) - ψ ^ (m + 4 - bp.toNat) := by
    have hidx : m + 4 - bp.toNat = (m + 2) + 2 - bp.toNat := by omega
    rw [hidx, Real.coe_fib_eq, div_mul_cancel₀ _ sqrt5_ne_zero, hpow_split (m + 2)]
  have hfib_m' : (Nat.fib (m' + 2 - bp.toNat) : ℝ) * Real.sqrt 5 =
      φ ^ (1 - bp.toNat) * φ ^ (m' + 1) - ψ ^ (m' + 2 - bp.toNat) := by
    rw [Real.coe_fib_eq, div_mul_cancel₀ _ sqrt5_ne_zero, hpow_split m']
  have hgap_m' : Real.sqrt 5 ≤
      (φ ^ (1 - bp.toNat) + U c1 c0) * φ ^ (m' + 1) + |V c1 c0| * φ⁻¹ ^ (m' + 1) -
        ψ ^ (m' + 2 - bp.toNat) := by
    have h1 : (K' : ℝ) + 1 ≤ (Nat.fib (m' + 2 - bp.toNat) : ℝ) := by exact_mod_cast hlt'
    have h2 : Real.sqrt 5 ≤ ((Nat.fib (m' + 2 - bp.toNat) : ℝ) - (K' : ℝ)) * Real.sqrt 5 := by
      nlinarith [sqrt5_pos]
    rw [hVpsi_m'] at hbin'
    linarith [h2, hfib_m', hbin']
  have hgap_m2 : ((Nat.fib (m + 4 - bp.toNat) : ℝ) - (A2 : ℝ)) * Real.sqrt 5 =
      (φ ^ (1 - bp.toNat) + U c1 c0) * φ ^ (m + 3) + |V c1 c0| * φ⁻¹ ^ (m + 3) -
        ψ ^ (m + 4 - bp.toNat) := by
    rw [sub_mul, hfib_m2, hA2_real, hVpsi_m2]; ring
  have hphi_mono : φ ^ (m + 3) ≤ φ ^ (m' + 1) :=
    pow_le_pow_right₀ (le_of_lt phi_gt_one) (by omega)
  have hinv_mono : φ⁻¹ ^ (m' + 1) ≤ φ⁻¹ ^ (m + 3) :=
    pow_le_pow_of_le_one (le_of_lt phi_inv_pos) (le_of_lt phi_inv_lt_one) (by omega)
  have hpsi1 : |ψ ^ (m + 4 - bp.toNat)| ≤ φ⁻¹ ^ 3 :=
    pow_abs_psi_le 3 (m + 4 - bp.toNat) (by cases bp <;> simp <;> omega)
  have hpsi2 : |ψ ^ (m' + 2 - bp.toNat)| ≤ φ⁻¹ ^ 3 :=
    pow_abs_psi_le 3 (m' + 2 - bp.toNat) (by cases bp <;> simp <;> omega)
  have hgap_pos : (0 : ℝ) < ((Nat.fib (m + 4 - bp.toNat) : ℝ) - (A2 : ℝ)) * Real.sqrt 5 := by
    rw [hgap_m2]
    have h1 : (φ ^ (1 - bp.toNat) + U c1 c0) * φ ^ (m' + 1) ≤
        (φ ^ (1 - bp.toNat) + U c1 c0) * φ ^ (m + 3) := by nlinarith
    have h2 : |V c1 c0| * φ⁻¹ ^ (m' + 1) ≤ |V c1 c0| * φ⁻¹ ^ (m + 3) := by
      have : 0 ≤ |V c1 c0| := abs_nonneg _
      nlinarith
    have h3 : -ψ ^ (m' + 2 - bp.toNat) ≤ φ⁻¹ ^ 3 := by have := (abs_le.mp hpsi2).1; linarith
    have h4 : -φ⁻¹ ^ 3 ≤ -ψ ^ (m + 4 - bp.toNat) := by have := (abs_le.mp hpsi1).2; linarith
    have h5 : φ⁻¹ ^ 3 < (1 : ℝ) / 2 := by
      have hsq := phi_inv_sq
      have hlt1 := phi_inv_lt_one
      have hpos := phi_inv_pos
      nlinarith [phi_sub_inv, phi_gt_16]
    linarith [hgap_m', h1, h2, h3, h4, h5, sqrt5_gt_two]
  have hA2_lt : A2 < (Nat.fib (m + 4 - bp.toNat) : ℤ) := by
    have : (0 : ℝ) < (Nat.fib (m + 4 - bp.toNat) : ℝ) - (A2 : ℝ) :=
      pos_of_mul_pos_left hgap_pos (le_of_lt sqrt5_pos)
    have : (A2 : ℝ) < (Nat.fib (m + 4 - bp.toNat) : ℝ) := by linarith
    exact_mod_cast this
  refine ⟨A2.toNat, Or.inr ⟨by omega, ?_, ?_⟩⟩
  · have hcast : (A2.toNat : ℤ) = A2 := Int.toNat_of_nonneg hA2_nonneg
    have hidx : m + 2 + 2 - bp.toNat = m + 4 - bp.toNat := by omega
    rw [hidx]
    omega
  · have hcast : (A2.toNat : ℤ) = A2 := Int.toNat_of_nonneg hA2_nonneg
    rw [hcast]

lemma cassini_int (m : ℕ) :
    (Nat.fib (m + 1) : ℤ) * (Nat.fib (m + 2) : ℤ) -
      (Nat.fib m : ℤ) * (Nat.fib (m + 3) : ℤ) = (-1 : ℤ) ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hf : (Nat.fib (m + 4) : ℤ) = (Nat.fib (m + 3) : ℤ) + (Nat.fib (m + 2) : ℤ) := by
      have : Nat.fib (m + 4) = Nat.fib (m + 2) + Nat.fib (m + 3) := Nat.fib_add_two
      omega
    have hf2 : (Nat.fib (m + 2) : ℤ) = (Nat.fib (m + 1) : ℤ) + (Nat.fib m : ℤ) := by
      have : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
      omega
    rw [pow_succ]
    change (Nat.fib (m + 2) : ℤ) * (Nat.fib (m + 3) : ℤ) -
        (Nat.fib (m + 1) : ℤ) * (Nat.fib (m + 4) : ℤ) = (-1 : ℤ) ^ m * -1
    linear_combination -ih + (Nat.fib (m + 3) : ℤ) * hf2 - (Nat.fib (m + 1) : ℤ) * hf

lemma tail_unique_from_consec (m : ℕ) (c1 c0 c1' c0' : ℤ)
    (h1 : (Nat.fib (m + 1) : ℤ) * c1 + (Nat.fib m : ℤ) * c0 =
          (Nat.fib (m + 1) : ℤ) * c1' + (Nat.fib m : ℤ) * c0')
    (h2 : (Nat.fib (m + 3) : ℤ) * c1 + (Nat.fib (m + 2) : ℤ) * c0 =
          (Nat.fib (m + 3) : ℤ) * c1' + (Nat.fib (m + 2) : ℤ) * c0') :
    c1 = c1' ∧ c0 = c0' := by
  have hcas := cassini_int m
  have hd1 : ((Nat.fib (m + 1) : ℤ) * (Nat.fib (m + 2) : ℤ) -
      (Nat.fib m : ℤ) * (Nat.fib (m + 3) : ℤ)) * (c1 - c1') = 0 := by
    linear_combination (Nat.fib (m + 2) : ℤ) * h1 - (Nat.fib m : ℤ) * h2
  have hd0 : ((Nat.fib (m + 1) : ℤ) * (Nat.fib (m + 2) : ℤ) -
      (Nat.fib m : ℤ) * (Nat.fib (m + 3) : ℤ)) * (c0 - c0') = 0 := by
    linear_combination (Nat.fib (m + 1) : ℤ) * h2 - (Nat.fib (m + 3) : ℤ) * h1
  rw [hcas] at hd1 hd0
  have hne : ((-1 : ℤ) ^ m) ≠ 0 := by positivity
  have hc1 := (mul_eq_zero.mp hd1).resolve_left hne
  have hc0 := (mul_eq_zero.mp hd0).resolve_left hne
  exact ⟨sub_eq_zero.mp hc1, sub_eq_zero.mp hc0⟩

lemma phi_sq_sub_inv_sq : φ ^ 2 - φ⁻¹ ^ 2 = Real.sqrt 5 := by
  have h1 := phi_sq_eq
  have h2 := phi_inv_sq
  have h3 := phi_add_inv
  have h4 := phi_sub_inv
  linarith

set_option maxHeartbeats 400000 in
lemma tail_KJ_identities {bp : Bool} {c1 c0 : ℤ} {m K K2 : ℕ}
    (hU : U c1 c0 ≤ uLo bp)
    (hm : (m, K) ∈ AccSet bp c1 c0) (hm2 : (m + 2, K2) ∈ AccSet bp c1 c0) :
    |V c1 c0| = φ ^ (m + 1) * ((K2 : ℝ) - φ ^ 2 * (K : ℝ)) ∧
    U c1 c0 = φ⁻¹ ^ (m + 3) * ((K : ℝ) - φ ^ 2 * (K2 : ℝ)) ∧
    let J := Nat.fib (m + 4 - bp.toNat) - K2
    1 ≤ J ∧
    Real.sqrt 5 * (J : ℝ) ≤ |V c1 c0| * φ⁻¹ ^ (m + 3) + φ⁻¹ ^ 3 ∧
    (K : ℝ) ≤ φ ^ 2 * (K2 : ℝ) - φ ^ (m + 4 - bp.toNat) ∧
    (K : ℝ) ≤ (Nat.fib (m + 2 - bp.toNat) : ℝ) - φ ^ 2 * (J : ℝ) + (1 : ℝ) / 3 ∧
    (K2 : ℝ) * φ⁻¹ ^ 2 - |V c1 c0| * φ⁻¹ ^ (m + 3) = (K : ℝ) := by
  obtain ⟨_, _, hbin1⟩ := accSet_spec hm
  obtain ⟨hlt2, _, hbin2⟩ := accSet_spec hm2
  obtain ⟨hev, hodd, _⟩ := tail_parity_and_J hU hm
  have hV1 : -V c1 c0 * ψ ^ (m + 1) = |V c1 c0| * φ⁻¹ ^ (m + 1) := by
    rw [psi_pow_eq]
    rcases Nat.even_or_odd m with h1 | h1
    · have : (-1 : ℝ) ^ (m + 1) = -1 := by rw [pow_succ, h1.neg_one_pow]; ring
      rw [this, abs_of_pos (hev.mp h1)]; ring
    · have : (-1 : ℝ) ^ (m + 1) = 1 := by rw [pow_succ, h1.neg_one_pow]; ring
      rw [this, abs_of_neg (hodd.mp h1)]; ring
  have hV2 : -V c1 c0 * ψ ^ (m + 3) = |V c1 c0| * φ⁻¹ ^ (m + 3) := by
    have : ψ ^ (m + 3) = ψ ^ (m + 1) * φ⁻¹ ^ 2 := by
      have hpsi : ψ = -φ⁻¹ := by linarith [phi_inv_eq]
      rw [hpsi]; ring
    rw [this]
    have hmul : -V c1 c0 * (ψ ^ (m + 1) * φ⁻¹ ^ 2) = (-V c1 c0 * ψ ^ (m + 1)) * φ⁻¹ ^ 2 := by ring
    rw [hmul, hV1]; ring
  have heq1 : U c1 c0 * φ ^ (m + 1) + |V c1 c0| * φ⁻¹ ^ (m + 1) = -Real.sqrt 5 * (K : ℝ) := by
    linarith [hbin1, hV1]
  have heq2 : U c1 c0 * φ ^ (m + 3) + |V c1 c0| * φ⁻¹ ^ (m + 3) = -Real.sqrt 5 * (K2 : ℝ) := by
    linarith [hbin2, hV2]
  have hV_eq : |V c1 c0| = φ ^ (m + 1) * ((K2 : ℝ) - φ ^ 2 * (K : ℝ)) := by
    have hcomb : |V c1 c0| * φ⁻¹ ^ (m + 1) * (φ ^ 2 - φ⁻¹ ^ 2) =
        Real.sqrt 5 * ((K2 : ℝ) - φ ^ 2 * (K : ℝ)) := by
      have hp1 : φ ^ (m + 3) = φ ^ 2 * φ ^ (m + 1) := by ring
      have hp2 : φ⁻¹ ^ (m + 3) = φ⁻¹ ^ 2 * φ⁻¹ ^ (m + 1) := by ring
      rw [hp1, hp2] at heq2
      linear_combination φ ^ 2 * heq1 - heq2
    rw [phi_sq_sub_inv_sq] at hcomb
    have hcancel : |V c1 c0| * φ⁻¹ ^ (m + 1) = (K2 : ℝ) - φ ^ 2 * (K : ℝ) :=
      mul_left_cancel₀ sqrt5_ne_zero (by linarith)
    calc |V c1 c0| = |V c1 c0| * (φ ^ (m + 1) * φ⁻¹ ^ (m + 1)) := by rw [phi_pow_mul_inv, mul_one]
      _ = φ ^ (m + 1) * (|V c1 c0| * φ⁻¹ ^ (m + 1)) := by ring
      _ = φ ^ (m + 1) * ((K2 : ℝ) - φ ^ 2 * (K : ℝ)) := by rw [hcancel]
  have hU_eq : U c1 c0 = φ⁻¹ ^ (m + 3) * ((K : ℝ) - φ ^ 2 * (K2 : ℝ)) := by
    have hcomb : U c1 c0 * φ ^ (m + 3) * (φ ^ 2 - φ⁻¹ ^ 2) =
        Real.sqrt 5 * ((K : ℝ) - φ ^ 2 * (K2 : ℝ)) := by
      have hp1 : φ ^ (m + 3) = φ ^ 2 * φ ^ (m + 1) := by ring
      have hp2 : φ⁻¹ ^ (m + 3) = φ⁻¹ ^ 2 * φ⁻¹ ^ (m + 1) := by ring
      have h1 : φ ^ 2 * φ⁻¹ ^ 2 = 1 := by rw [← mul_pow, phi_mul_inv, one_pow]
      have hmul : U c1 c0 * φ ^ (m + 1) = U c1 c0 * φ ^ (m + 3) * φ⁻¹ ^ 2 := by
        rw [hp1]; linear_combination U c1 c0 * φ ^ (m + 1) * h1.symm
      rw [hmul] at heq1
      rw [hp2] at heq2
      linear_combination φ ^ 2 * heq2 - heq1 - |V c1 c0| * φ⁻¹ ^ (m + 1) * h1
    rw [phi_sq_sub_inv_sq] at hcomb
    have hcancel : U c1 c0 * φ ^ (m + 3) = (K : ℝ) - φ ^ 2 * (K2 : ℝ) :=
      mul_left_cancel₀ sqrt5_ne_zero (by linarith)
    calc U c1 c0 = U c1 c0 * (φ ^ (m + 3) * φ⁻¹ ^ (m + 3)) := by rw [phi_pow_mul_inv, mul_one]
      _ = φ⁻¹ ^ (m + 3) * (U c1 c0 * φ ^ (m + 3)) := by ring
      _ = φ⁻¹ ^ (m + 3) * ((K : ℝ) - φ ^ 2 * (K2 : ℝ)) := by rw [hcancel]
  have hidx4 : m + 2 + 2 - bp.toNat = m + 4 - bp.toNat := by omega
  rw [hidx4] at hlt2
  set J := Nat.fib (m + 4 - bp.toNat) - K2
  have hJ1 : 1 ≤ J := Nat.sub_pos_of_lt hlt2
  have hK_eq_V : (K2 : ℝ) * φ⁻¹ ^ 2 - |V c1 c0| * φ⁻¹ ^ (m + 3) = (K : ℝ) := by
    have h1 : φ ^ (m + 1) * φ⁻¹ ^ (m + 3) = φ⁻¹ ^ 2 := by
      calc φ ^ (m + 1) * φ⁻¹ ^ (m + 3) = (φ ^ (m + 1) * φ⁻¹ ^ (m + 1)) * φ⁻¹ ^ 2 := by ring
        _ = φ⁻¹ ^ 2 := by rw [phi_pow_mul_inv, one_mul]
    have h2 : φ ^ 2 * φ⁻¹ ^ 2 = 1 := by rw [← mul_pow, phi_mul_inv, one_pow]
    rw [hV_eq]
    linear_combination ((K2 : ℝ) - φ ^ 2 * (K : ℝ)) * (-h1) + (K : ℝ) * h2
  have hK_le_U : (K : ℝ) ≤ φ ^ 2 * (K2 : ℝ) - φ ^ (m + 4 - bp.toNat) := by
    have hU_pow : U c1 c0 * φ ^ (m + 3) ≤ -φ ^ (m + 4 - bp.toNat) := by
      cases bp with
      | false =>
        simp only [uLo, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.sub_zero] at hU ⊢
        have := mul_le_mul_of_nonneg_right hU (le_of_lt (phi_pow_pos (m + 3)))
        have : -φ * φ ^ (m + 3) = -φ ^ (m + 4) := by ring
        linarith
      | true =>
        simp only [uLo, ↓reduceIte, Bool.toNat_true] at hU ⊢
        have hidx : m + 4 - 1 = m + 3 := by omega
        rw [hidx]
        have := mul_le_mul_of_nonneg_right hU (le_of_lt (phi_pow_pos (m + 3)))
        linarith
    have hU_mul : U c1 c0 * φ ^ (m + 3) = (K : ℝ) - φ ^ 2 * (K2 : ℝ) := by
      rw [hU_eq]
      calc φ⁻¹ ^ (m + 3) * ((K : ℝ) - φ ^ 2 * (K2 : ℝ)) * φ ^ (m + 3)
          = (φ ^ (m + 3) * φ⁻¹ ^ (m + 3)) * ((K : ℝ) - φ ^ 2 * (K2 : ℝ)) := by ring
        _ = (K : ℝ) - φ ^ 2 * (K2 : ℝ) := by rw [phi_pow_mul_inv, one_mul]
    linarith
  have hJ_cast : (J : ℝ) = (Nat.fib (m + 4 - bp.toNat) : ℝ) - (K2 : ℝ) :=
    Nat.cast_sub (le_of_lt hlt2)
  have hfib4 : (Nat.fib (m + 4 - bp.toNat) : ℝ) * Real.sqrt 5 =
      φ ^ (m + 4 - bp.toNat) - ψ ^ (m + 4 - bp.toNat) := by
    rw [Real.coe_fib_eq, div_mul_cancel₀ _ sqrt5_ne_zero]
  have hpsi4 : |ψ ^ (m + 4 - bp.toNat)| ≤ φ⁻¹ ^ 3 :=
    pow_abs_psi_le 3 (m + 4 - bp.toNat) (by cases bp <;> simp <;> omega)
  have hJ_ub : Real.sqrt 5 * (J : ℝ) ≤ |V c1 c0| * φ⁻¹ ^ (m + 3) + φ⁻¹ ^ 3 := by
    have hcomb : (K2 : ℝ) * φ⁻¹ ^ 2 - |V c1 c0| * φ⁻¹ ^ (m + 3) ≤
        φ ^ 2 * (K2 : ℝ) - φ ^ (m + 4 - bp.toNat) := by
      rw [hK_eq_V]; exact hK_le_U
    have hdiff : φ ^ 2 * (K2 : ℝ) - (K2 : ℝ) * φ⁻¹ ^ 2 = Real.sqrt 5 * (K2 : ℝ) := by
      linear_combination (K2 : ℝ) * phi_sq_sub_inv_sq
    have hpsi_lo : -ψ ^ (m + 4 - bp.toNat) ≤ φ⁻¹ ^ 3 := by
      have := (abs_le.mp hpsi4).1; linarith
    rw [hJ_cast]
    linarith [hcomb, hdiff, hfib4, hpsi_lo]
  have hK_le_F : (K : ℝ) ≤ (Nat.fib (m + 2 - bp.toNat) : ℝ) - φ ^ 2 * (J : ℝ) + (1 : ℝ) / 3 := by
    have hfib2 : (Nat.fib (m + 2 - bp.toNat) : ℝ) * Real.sqrt 5 =
        φ ^ (m + 2 - bp.toNat) - ψ ^ (m + 2 - bp.toNat) := by
      rw [Real.coe_fib_eq, div_mul_cancel₀ _ sqrt5_ne_zero]
    have hpow42 : φ ^ (m + 4 - bp.toNat) = φ ^ 2 * φ ^ (m + 2 - bp.toNat) := by
      have : m + 4 - bp.toNat = (m + 2 - bp.toNat) + 2 := by cases bp <;> simp <;> omega
      rw [this, pow_add]; ring
    have hpsi42 : ψ ^ (m + 4 - bp.toNat) = φ⁻¹ ^ 2 * ψ ^ (m + 2 - bp.toNat) := by
      have : m + 4 - bp.toNat = (m + 2 - bp.toNat) + 2 := by cases bp <;> simp <;> omega
      rw [this, pow_add]
      have hpsi : ψ ^ 2 = φ⁻¹ ^ 2 := by
        have : ψ = -φ⁻¹ := by linarith [phi_inv_eq]
        rw [this]; ring
      rw [hpsi]; ring
    have hmagic : φ ^ 2 * (Nat.fib (m + 4 - bp.toNat) : ℝ) - φ ^ (m + 4 - bp.toNat) =
        (Nat.fib (m + 2 - bp.toNat) : ℝ) := by
      apply mul_left_cancel₀ sqrt5_ne_zero
      have h1 : Real.sqrt 5 * (φ ^ 2 * (Nat.fib (m + 4 - bp.toNat) : ℝ) - φ ^ (m + 4 - bp.toNat)) =
          φ ^ 2 * ((Nat.fib (m + 4 - bp.toNat) : ℝ) * Real.sqrt 5) - Real.sqrt 5 * φ ^ (m + 4 - bp.toNat) := by ring
      rw [h1, hfib4, mul_comm (Real.sqrt 5) (Nat.fib _ : ℝ), hfib2, hpow42, hpsi42]
      have h2 : φ ^ 2 * φ⁻¹ ^ 2 = 1 := by rw [← mul_pow, phi_mul_inv, one_pow]
      have h3 : (φ ^ 2 - Real.sqrt 5) * φ ^ 2 = 1 := by
        have hsq := phi_sq_eq
        have hs5 := phi_add_inv
        have hsub := phi_sub_inv
        nlinarith [phi_mul_inv]
      linear_combination φ ^ (m + 2 - bp.toNat) * h3 - ψ ^ (m + 2 - bp.toNat) * h2
    have hK2_eq : (K2 : ℝ) = (Nat.fib (m + 4 - bp.toNat) : ℝ) - (J : ℝ) := by linarith [hJ_cast]
    rw [hK2_eq] at hK_le_U
    linarith [hK_le_U, hmagic]
  exact ⟨hV_eq, hU_eq, hJ1, hJ_ub, hK_le_U, hK_le_F, hK_eq_V⟩

/-! ### Strip 3 merge and O(log n) exception bound -/

lemma strip3_lang_eq (n : ℕ) (bp : Bool) (c1 c0 : ℤ)
    (hdead : ∀ b : Bool, ¬ (bp = true ∧ b = true) →
      ¬ Live n (true, b, c1 + c0 + delta n (true, b), c1 + delta n (true, b))) :
    Lang n (true, bp, c1, c0) = Lang n (false, bp, c1, c0) := by
  ext w
  cases w with
  | nil =>
    simp [Lang, run0_nil]
  | cons ab t =>
    rcases ab with ⟨a, b⟩
    rw [lang_cons_iff, lang_cons_iff]
    cases a with
    | false =>
      simp [step0]
    | true =>
      simp only [step0, Bool.true_and, Bool.true_or, ↓reduceIte, Bool.false_and, Bool.false_or,
        reduceCtorEq, false_and, exists_false, false_iff, not_exists]
      intro q' ⟨hst, ht⟩
      by_cases hbb : (bp && b) = true
      · simp [hbb] at hst
      · simp only [hbb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hst
        subst hst
        have hnb : ¬ (bp = true ∧ b = true) := by
          intro ⟨h1, h2⟩; simp [h1, h2] at hbb
        exact hdead b hnb ⟨t, ht⟩

def ExcSet (n : ℕ) : Set (Bool × ℤ × ℤ) :=
  {x | let bp := x.1; let c1 := x.2.1; let c0 := x.2.2
    uLo bp < U c1 c0 ∧ U c1 c0 < (if bp then (n : ℝ) - 1 else (n : ℝ)) ∧
    vLo n true bp < V c1 c0 ∧ V c1 c0 < vHi n false bp ∧
    ∃ b : Bool, ¬ (bp = true ∧ b = true) ∧
      Live n (true, b, c1 + c0 + delta n (true, b), c1 + delta n (true, b))}

lemma box_int_card_le (u0 du v0 dv : ℝ) (hdu : 0 ≤ du) (hdv : 0 ≤ dv)
    (M0 M1 : ℕ) (hM0 : (du + dv) / Real.sqrt 5 < (M0 : ℝ)) (hM1 : dv < (M1 : ℝ)) :
    let S : Set (ℤ × ℤ) := {p | u0 < U p.1 p.2 ∧ U p.1 p.2 < u0 + du ∧
      v0 < V p.1 p.2 ∧ V p.1 p.2 < v0 + dv}
    S.Finite ∧ S.ncard ≤ M0 * M1 := by
  intro S
  set c0_lo : ℤ := ⌊(u0 - (v0 + dv)) / Real.sqrt 5⌋ + 1
  set c0_hi : ℤ := c0_lo + (M0 : ℤ) - 1
  set F : Finset (ℤ × ℤ) :=
    (Finset.Icc c0_lo c0_hi).biUnion fun c0 =>
      let c1_lo : ℤ := ⌊v0 + φ * (c0 : ℝ)⌋ + 1
      let c1_hi : ℤ := c1_lo + (M1 : ℤ) - 1
      (Finset.Icc c1_lo c1_hi).map ⟨fun c1 => (c1, c0), fun _ _ h => (Prod.mk.inj h).1⟩
  have hsub : S ⊆ (F : Set (ℤ × ℤ)) := by
    rintro ⟨c1, c0⟩ ⟨hu1, hu2, hv1, hv2⟩
    simp only [Finset.mem_coe, F, Finset.mem_biUnion, Finset.mem_map, Finset.mem_Icc,
      Function.Embedding.coeFn_mk]
    have hc0_eq := c0_eq_U_sub_V c1 c0
    have hc0_gt : (u0 - (v0 + dv)) / Real.sqrt 5 < (c0 : ℝ) := by
      rw [hc0_eq]; exact div_lt_div_of_pos_right (by linarith) sqrt5_pos
    have hc0_lt : (c0 : ℝ) < (u0 + du - v0) / Real.sqrt 5 := by
      rw [hc0_eq]; exact div_lt_div_of_pos_right (by linarith) sqrt5_pos
    have hc0_lo_le : c0_lo ≤ c0 := by
      have : ⌊(u0 - (v0 + dv)) / Real.sqrt 5⌋ < c0 := Int.floor_lt.mpr hc0_gt
      omega
    have hc0_le_hi : c0 ≤ c0_hi := by
      have hfl : (u0 - (v0 + dv)) / Real.sqrt 5 - 1 < (⌊(u0 - (v0 + dv)) / Real.sqrt 5⌋ : ℝ) :=
        Int.sub_one_lt_floor _
      have hdiff : (u0 + du - v0) / Real.sqrt 5 - (u0 - (v0 + dv)) / Real.sqrt 5 =
          (du + dv) / Real.sqrt 5 := by ring
      have hc0_lt' : (c0 : ℝ) < (c0_lo : ℝ) + (M0 : ℝ) := by
        simp only [c0_lo]; push_cast; linarith
      have : c0 < c0_lo + (M0 : ℤ) := by exact_mod_cast hc0_lt'
      omega
    refine ⟨c0, ⟨hc0_lo_le, hc0_le_hi⟩, c1, ⟨?_, ?_⟩, rfl⟩
    · have hc1_gt : v0 + φ * (c0 : ℝ) < (c1 : ℝ) := by unfold V at hv1; linarith
      have : ⌊v0 + φ * (c0 : ℝ)⌋ < c1 := Int.floor_lt.mpr hc1_gt
      omega
    · have hc1_lt : (c1 : ℝ) < v0 + dv + φ * (c0 : ℝ) := by unfold V at hv2; linarith
      have hfl : v0 + φ * (c0 : ℝ) - 1 < (⌊v0 + φ * (c0 : ℝ)⌋ : ℝ) := Int.sub_one_lt_floor _
      have hc1_lt' : (c1 : ℝ) < ((⌊v0 + φ * (c0 : ℝ)⌋ + 1 : ℤ) : ℝ) + (M1 : ℝ) := by
        push_cast; linarith
      have : c1 < (⌊v0 + φ * (c0 : ℝ)⌋ + 1) + (M1 : ℤ) := by exact_mod_cast hc1_lt'
      omega
  have hfin : S.Finite := F.finite_toSet.subset hsub
  have hcardF : F.card ≤ M0 * M1 := by
    calc F.card ≤ ∑ c0 ∈ Finset.Icc c0_lo c0_hi,
          ((Finset.Icc (⌊v0 + φ * (c0 : ℝ)⌋ + 1) (⌊v0 + φ * (c0 : ℝ)⌋ + 1 + (M1 : ℤ) - 1)).map
            ⟨fun c1 => (c1, c0), fun _ _ h => (Prod.mk.inj h).1⟩).card := Finset.card_biUnion_le
      _ ≤ ∑ _c0 ∈ Finset.Icc c0_lo c0_hi, M1 := by
          apply Finset.sum_le_sum
          intro c0 _
          rw [Finset.card_map, Int.card_Icc]
          omega
      _ = (Finset.Icc c0_lo c0_hi).card * M1 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ M0 * M1 := by
          apply Nat.mul_le_mul_right
          rw [Int.card_Icc]
          omega
  exact ⟨hfin, (Set.ncard_le_ncard hsub F.finite_toSet).trans (by simpa [Set.ncard_coe_finset] using hcardF)⟩

lemma phi_norm_lb (m : ℕ) (hm : 2 ≤ m) (dK dL : ℤ) (hne : dK ≠ 0 ∨ dL ≠ 0)
    (hK : |dK| < (Nat.fib (m + 2) : ℤ)) :
    φ⁻¹ ^ (m + 1) < |φ * (dL : ℝ) - (dK : ℝ)| := by
  by_cases hbig : (1 : ℝ) ≤ |φ * (dL : ℝ) - (dK : ℝ)|
  · have hlt : φ⁻¹ ^ (m + 1) < 1 := by
      have : φ⁻¹ ^ (m + 1) ≤ φ⁻¹ ^ 1 := pow_le_pow_of_le_one (le_of_lt phi_inv_pos)
        (le_of_lt phi_inv_lt_one) (by omega)
      linarith [phi_inv_lt_one]
    linarith
  · push Not at hbig
    set N : ℤ := dK * dK - dK * dL - dL * dL
    have hnorm : ((dK : ℝ) - φ * (dL : ℝ)) * ((dK : ℝ) - ψ * (dL : ℝ)) = (N : ℝ) := by
      simp only [N]; push_cast
      have h1 : φ + ψ = 1 := Real.goldenRatio_add_goldenConj
      have h2 : φ * ψ = -1 := Real.goldenRatio_mul_goldenConj
      linear_combination -(dK : ℝ) * (dL : ℝ) * h1 + (dL : ℝ) * (dL : ℝ) * h2
    have hN_ne : N ≠ 0 := by
      intro hN0
      have h0 : ((dK : ℝ) - φ * (dL : ℝ)) * ((dK : ℝ) - ψ * (dL : ℝ)) = 0 := by
        rw [hnorm, hN0, Int.cast_zero]
      have hmul := mul_eq_zero.mp h0
      have hirr : Irrational (Real.sqrt 5) := irrational_sqrt_ofNat_iff.mpr (by
        rintro ⟨k, hk⟩
        have : k ≤ 2 := by nlinarith
        interval_cases k <;> omega)
      have hL0 : dL = 0 := by
        by_contra hLne
        have hLneR : (dL : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hLne
        rcases hmul with h1 | h1
        · have hrat : Real.sqrt 5 = ((2 * (dK : ℚ) - (dL : ℚ)) / (dL : ℚ) : ℚ) := by
            have hdef : φ = (1 + Real.sqrt 5) / 2 := rfl
            rw [hdef] at h1
            push_cast
            field_simp [hLneR]
            linarith
          exact hirr ⟨(2 * (dK : ℚ) - (dL : ℚ)) / (dL : ℚ), hrat.symm⟩
        · have hrat : Real.sqrt 5 = (((dL : ℚ) - 2 * (dK : ℚ)) / (dL : ℚ) : ℚ) := by
            have hdef : ψ = (1 - Real.sqrt 5) / 2 := rfl
            rw [hdef] at h1
            push_cast
            field_simp [hLneR]
            linarith
          exact hirr ⟨((dL : ℚ) - 2 * (dK : ℚ)) / (dL : ℚ), hrat.symm⟩
      subst hL0
      have hK0 : dK = 0 := by
        simp only [N, mul_zero, sub_zero] at hN0
        exact mul_self_eq_zero.mp hN0
      exact hne.elim (fun h => h hK0) (fun h => h rfl)
    have hN_abs : (1 : ℝ) ≤ |(N : ℝ)| := by
      have : (1 : ℤ) ≤ |N| := Int.one_le_abs hN_ne
      exact_mod_cast this
    have hother : |(dK : ℝ) - ψ * (dL : ℝ)| < φ ^ (m + 1) := by
      have hpsi : ψ = -φ⁻¹ := by linarith [phi_inv_eq]
      have hexp : (dK : ℝ) - ψ * (dL : ℝ) =
          (dK : ℝ) * (Real.sqrt 5 * φ⁻¹) + (φ * (dL : ℝ) - (dK : ℝ)) * φ⁻¹ ^ 2 := by
        rw [hpsi]
        have h1 : φ * φ⁻¹ ^ 2 = φ⁻¹ := by
          calc φ * φ⁻¹ ^ 2 = (φ * φ⁻¹) * φ⁻¹ := by ring
            _ = φ⁻¹ := by rw [phi_mul_inv, one_mul]
        have h2 : Real.sqrt 5 * φ⁻¹ - φ⁻¹ ^ 2 = 1 := by
          have hs5 := phi_add_inv
          have hsq := phi_inv_sq
          have hsub := phi_sub_inv
          nlinarith [phi_mul_inv]
        linear_combination (dK : ℝ) * h2.symm + (dL : ℝ) * h1.symm
      rw [hexp]
      have htri := abs_add_le ((dK : ℝ) * (Real.sqrt 5 * φ⁻¹)) ((φ * (dL : ℝ) - (dK : ℝ)) * φ⁻¹ ^ 2)
      have h1 : |(dK : ℝ) * (Real.sqrt 5 * φ⁻¹)| = |(dK : ℝ)| * (Real.sqrt 5 * φ⁻¹) := by
        rw [abs_mul, abs_of_pos (mul_pos sqrt5_pos phi_inv_pos)]
      have h2 : |(φ * (dL : ℝ) - (dK : ℝ)) * φ⁻¹ ^ 2| < φ⁻¹ ^ 2 := by
        rw [abs_mul, abs_of_pos (sq_pos_of_pos phi_inv_pos)]
        nlinarith [sq_pos_of_pos phi_inv_pos]
      have hK_le : |(dK : ℝ)| ≤ (Nat.fib (m + 2) : ℝ) - 1 := by
        have : |dK| ≤ (Nat.fib (m + 2) : ℤ) - 1 := by omega
        exact_mod_cast this
      have hfib : (Nat.fib (m + 2) : ℝ) * Real.sqrt 5 = φ ^ (m + 2) - ψ ^ (m + 2) := by
        rw [Real.coe_fib_eq, div_mul_cancel₀ _ sqrt5_ne_zero]
      have hpsi_bd : |ψ ^ (m + 2)| ≤ φ⁻¹ ^ 4 := pow_abs_psi_le 4 (m + 2) (by omega)
      have hK_bd : |(dK : ℝ)| * (Real.sqrt 5 * φ⁻¹) ≤
          φ ^ (m + 1) + φ⁻¹ ^ 5 - Real.sqrt 5 * φ⁻¹ := by
        have hmul1 : |(dK : ℝ)| * (Real.sqrt 5 * φ⁻¹) ≤
            ((Nat.fib (m + 2) : ℝ) - 1) * (Real.sqrt 5 * φ⁻¹) :=
          mul_le_mul_of_nonneg_right hK_le (le_of_lt (mul_pos sqrt5_pos phi_inv_pos))
        have hmul2 : ((Nat.fib (m + 2) : ℝ) - 1) * (Real.sqrt 5 * φ⁻¹) =
            (φ ^ (m + 2) - ψ ^ (m + 2)) * φ⁻¹ - Real.sqrt 5 * φ⁻¹ := by
          linear_combination φ⁻¹ * hfib
        have hpow_mul : φ ^ (m + 2) * φ⁻¹ = φ ^ (m + 1) := by
          rw [pow_succ]; calc φ ^ (m + 1) * φ * φ⁻¹ = φ ^ (m + 1) * (φ * φ⁻¹) := by ring
            _ = φ ^ (m + 1) := by rw [phi_mul_inv, mul_one]
        have hpsi_lo : -ψ ^ (m + 2) * φ⁻¹ ≤ φ⁻¹ ^ 5 := by
          have : -ψ ^ (m + 2) ≤ φ⁻¹ ^ 4 := by have := (abs_le.mp hpsi_bd).1; linarith
          have := mul_le_mul_of_nonneg_right this (le_of_lt phi_inv_pos)
          linarith [show φ⁻¹ ^ 4 * φ⁻¹ = φ⁻¹ ^ 5 by ring]
        linarith
      have hconst : φ⁻¹ ^ 5 + φ⁻¹ ^ 2 < Real.sqrt 5 * φ⁻¹ := by
        have h5 : φ⁻¹ ^ 5 ≤ φ⁻¹ ^ 2 :=
          pow_le_pow_of_le_one (le_of_lt phi_inv_pos) (le_of_lt phi_inv_lt_one) (by omega)
        have hsq := phi_inv_sq
        have hs5 := phi_add_inv
        have hsub := phi_sub_inv
        nlinarith [phi_mul_inv, phi_gt_16, phi_lt_162]
      linarith
    have hprod : |φ * (dL : ℝ) - (dK : ℝ)| * |(dK : ℝ) - ψ * (dL : ℝ)| = |(N : ℝ)| := by
      rw [abs_sub_comm (φ * (dL : ℝ)) (dK : ℝ), ← abs_mul, hnorm]
    have hother_pos : 0 < |(dK : ℝ) - ψ * (dL : ℝ)| := by
      by_contra h0
      have heq0 : |(dK : ℝ) - ψ * (dL : ℝ)| = 0 := le_antisymm (not_lt.mp h0) (abs_nonneg _)
      rw [heq0, mul_zero] at hprod
      linarith
    have hstep1 : (1 : ℝ) < |φ * (dL : ℝ) - (dK : ℝ)| * φ ^ (m + 1) := by
      have hpos : 0 < |φ * (dL : ℝ) - (dK : ℝ)| := by
        by_contra h0
        have heq0 : |φ * (dL : ℝ) - (dK : ℝ)| = 0 := le_antisymm (not_lt.mp h0) (abs_nonneg _)
        rw [heq0, zero_mul] at hprod
        linarith
      have := mul_lt_mul_of_pos_left hother hpos
      linarith
    have hstep2 := mul_lt_mul_of_pos_right hstep1 (phi_inv_pow_pos (m + 1))
    have hmul : |φ * (dL : ℝ) - (dK : ℝ)| * φ ^ (m + 1) * φ⁻¹ ^ (m + 1) =
        |φ * (dL : ℝ) - (dK : ℝ)| := by
      calc _ = |φ * (dL : ℝ) - (dK : ℝ)| * (φ ^ (m + 1) * φ⁻¹ ^ (m + 1)) := by ring
        _ = |φ * (dL : ℝ) - (dK : ℝ)| := by rw [phi_pow_mul_inv, mul_one]
    linarith

lemma set_card_le_of_gap {α : Type*} (S : Set α) (f : α → ℝ) (a L δ : ℝ) (k : ℕ)
    (hδ : 0 < δ) (hL : L ≤ (k : ℝ) * δ)
    (hrange : ∀ x ∈ S, a < f x ∧ f x < a + L)
    (hgap : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ < |f x - f y|) :
    S.Finite ∧ S.ncard ≤ k := by
  have hinj : Set.InjOn f S := by
    intro x hx y hy hxy
    by_contra hne
    have := hgap x hx y hy hne
    rw [hxy, sub_self, abs_zero] at this
    linarith
  have hmap : ∀ x ∈ S, ∃ i : Fin k, a + (i : ℝ) * δ ≤ f x ∧ f x < a + ((i : ℝ) + 1) * δ := by
    intro x hx
    have hfx := hrange x hx
    set q : ℤ := ⌊(f x - a) / δ⌋
    have hq0 : 0 ≤ q := Int.floor_nonneg.mpr (div_nonneg (by linarith) (le_of_lt hδ))
    have hqk : q < (k : ℤ) := by
      have : (f x - a) / δ < (k : ℝ) := (div_lt_iff₀ hδ).mpr (by linarith)
      exact Int.floor_lt.mpr (by exact_mod_cast this)
    refine ⟨⟨q.toNat, by omega⟩, ?_, ?_⟩
    · have h1 : (q : ℝ) ≤ (f x - a) / δ := Int.floor_le _
      have h2 : (q : ℝ) * δ ≤ f x - a := (le_div_iff₀ hδ).mp h1
      have hqnat : ((q.toNat : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hq0
      change a + ((q.toNat : ℕ) : ℝ) * δ ≤ f x
      rw [hqnat]; linarith
    · have h1 : (f x - a) / δ < (q : ℝ) + 1 := Int.lt_floor_add_one _
      have h2 : f x - a < ((q : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp h1
      have hqnat : ((q.toNat : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hq0
      change f x < a + (((q.toNat : ℕ) : ℝ) + 1) * δ
      rw [hqnat]; linarith
  classical
  choose g hg using fun x : S => hmap x.1 x.2
  have hg_inj : Function.Injective g := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    by_contra hne
    have hxy' : x ≠ y := fun h => hne (Subtype.ext h)
    have h1 := hg ⟨x, hx⟩
    have h2 := hg ⟨y, hy⟩
    rw [hxy] at h1
    have hdiff : |f x - f y| < δ := by
      rw [abs_lt]; constructor <;> linarith
    have := hgap x hx y hy hxy'
    linarith
  have : Finite S := Finite.of_injective g hg_inj
  have hfin : S.Finite := Set.toFinite S
  have hcard : S.ncard ≤ k := by
    have h1 : Nat.card S ≤ Nat.card (Fin k) := Nat.card_le_card_of_injective g hg_inj
    simpa [Set.ncard_def, Nat.card_fin] using h1
  exact ⟨hfin, hcard⟩

lemma exc_even_m_card_le (n m : ℕ) (hm : Even m) :
    let S : Set (ℤ × ℤ) := {p | (n : ℝ) * φ⁻¹ ^ 2 - 1 < V p.1 p.2 ∧
      V p.1 p.2 < (n : ℝ) * φ⁻¹ ^ 2 + φ⁻¹ ∧
      ∃ K : ℕ, K < Nat.fib (m + 2) ∧ (Nat.fib (m + 1) : ℤ) * p.1 + (Nat.fib m : ℤ) * p.2 = -(K : ℤ)}
    S.Finite ∧ S.ncard ≤ 3 := by
  intro S
  cases hm0 : m with
  | zero =>
    subst hm0
    -- c1 = -K = 0, so V = -φ * c0 lies in width φ -> at most 1 integer c0!
    refine set_card_le_of_gap S (fun p => V p.1 p.2) ((n : ℝ) * φ⁻¹ ^ 2 - 1) φ (φ / 3) 3
      (by positivity) (by ring_nf; linarith) ?_ ?_
    · rintro ⟨c1, c0⟩ ⟨h1, h2, _⟩
      exact ⟨h1, by linarith [phi_sub_inv]⟩
    · rintro ⟨c1, c0⟩ ⟨_, _, K1, hK1, heq1⟩ ⟨c1', c0'⟩ ⟨_, _, K2, hK2, heq2⟩ hne
      have hK10 : K1 = 0 := by simp [Nat.fib_two] at hK1; omega
      have hK20 : K2 = 0 := by simp [Nat.fib_two] at hK2; omega
      subst hK10; subst hK20
      simp only [zero_add, Nat.fib_one, Nat.fib_zero, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul,
        add_zero, neg_zero] at heq1 heq2
      subst heq1; subst heq2
      have hc0ne : c0 ≠ c0' := fun h => hne (by subst h; rfl)
      have hdiff : (1 : ℝ) ≤ |(c0 : ℝ) - (c0' : ℝ)| := by
        have : (1 : ℤ) ≤ |c0 - c0'| := Int.one_le_abs (sub_ne_zero.mpr hc0ne)
        exact_mod_cast this
      have hV : |V 0 c0 - V 0 c0'| = φ * |(c0 : ℝ) - (c0' : ℝ)| := by
        unfold V; simp only [Int.cast_zero, zero_sub, sub_neg_eq_add]
        have : -(φ * (c0 : ℝ)) + φ * (c0' : ℝ) = -φ * ((c0 : ℝ) - (c0' : ℝ)) := by ring
        rw [this, abs_mul, abs_neg, abs_of_pos phi_pos]
      rw [hV]
      nlinarith [phi_pos]
  | succ m1 =>
    cases hm1 : m1 with
    | zero =>
      -- m = 1 contradicts Even m
      subst hm0; subst hm1
      exact (by decide : ¬ Even 1) hm |>.elim
    | succ m2 =>
      have hm_ge2 : 2 ≤ m := by omega
      have hm_even : Even m := hm
      -- Unimodular coordinates: K = -(F_{m+1} c1 + F_m c0), L = -(F_m c1 + F_{m-1} c0)
      -- Since m is even, F_{m+1} F_{m-1} - F_m^2 = 1, and V = φ^m * (φ * L - K)!
      have hcas_prev : (Nat.fib (m + 1) : ℤ) * (Nat.fib (m - 1) : ℤ) -
          (Nat.fib m : ℤ) * (Nat.fib m : ℤ) = 1 := by
        have h := cassini_int (m - 1)
        have hidx1 : m - 1 + 1 = m := by omega
        have hidx2 : m - 1 + 2 = m + 1 := by omega
        have hidx3 : m - 1 + 3 = m + 2 := by omega
        rw [hidx1, hidx2, hidx3] at h
        have hfib : (Nat.fib (m + 2) : ℤ) = (Nat.fib (m + 1) : ℤ) + (Nat.fib m : ℤ) := by
          have : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two; omega
        have hfib1 : (Nat.fib (m + 1) : ℤ) = (Nat.fib m : ℤ) + (Nat.fib (m - 1) : ℤ) := by
          have hstep : Nat.fib ((m - 1) + 2) = Nat.fib (m - 1) + Nat.fib ((m - 1) + 1) := Nat.fib_add_two
          have h1 : m - 1 + 2 = m + 1 := by omega
          have h2 : m - 1 + 1 = m := by omega
          rw [h1, h2] at hstep; omega
        have hodd : Odd (m - 1) := by
          rcases hm_even with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
        rw [hodd.neg_one_pow] at h
        nlinarith [h, hfib, hfib1]
      have hV_KL : ∀ c1 c0 : ℤ,
          let Kz : ℤ := -((Nat.fib (m + 1) : ℤ) * c1 + (Nat.fib m : ℤ) * c0)
          let Lz : ℤ := -((Nat.fib m : ℤ) * c1 + (Nat.fib (m - 1) : ℤ) * c0)
          V c1 c0 = φ ^ m * (φ * (Lz : ℝ) - (Kz : ℝ)) := by
        intro c1 c0 Kz Lz
        have hc1 : (c1 : ℝ) = -(Nat.fib (m - 1) : ℝ) * (Kz : ℝ) + (Nat.fib m : ℝ) * (Lz : ℝ) := by
          have hint : c1 = -(Nat.fib (m - 1) : ℤ) * Kz + (Nat.fib m : ℤ) * Lz := by
            simp only [Kz, Lz]
            linear_combination c1 * hcas_prev.symm
          exact_mod_cast hint
        have hc0 : (c0 : ℝ) = (Nat.fib m : ℝ) * (Kz : ℝ) - (Nat.fib (m + 1) : ℝ) * (Lz : ℝ) := by
          have hint : c0 = (Nat.fib m : ℤ) * Kz - (Nat.fib (m + 1) : ℤ) * Lz := by
            simp only [Kz, Lz]
            linear_combination c0 * hcas_prev.symm
          exact_mod_cast hint
        have hfib_phi : ∀ k : ℕ, (Nat.fib (k + 1) : ℝ) * φ + (Nat.fib k : ℝ) = φ ^ (k + 1) := by
          intro k
          simpa [mul_comm, add_comm] using Real.goldenRatio_mul_fib_succ_add_fib k
        have hfp1 : (Nat.fib m : ℝ) * φ + (Nat.fib (m - 1) : ℝ) = φ ^ m := by
          have := hfib_phi (m - 1)
          have hidx : m - 1 + 1 = m := by omega
          rwa [hidx] at this
        have hfp2 : (Nat.fib (m + 1) : ℝ) * φ + (Nat.fib m : ℝ) = φ ^ (m + 1) := hfib_phi m
        unfold V
        rw [hc1, hc0]
        have hpow : φ ^ (m + 1) = φ ^ m * φ := by ring
        linear_combination -(Kz : ℝ) * hfp1 + (Lz : ℝ) * hfp2 - (Lz : ℝ) * hpow
      have hphi_lt3 : φ < 3 * φ⁻¹ := by
        have hsq := phi_sq_eq
        nlinarith [phi_gt_16, phi_lt_162, phi_mul_inv]
      refine set_card_le_of_gap S (fun p => V p.1 p.2) ((n : ℝ) * φ⁻¹ ^ 2 - 1) φ (φ⁻¹) 3
        phi_inv_pos (by linarith) ?_ ?_
      · rintro ⟨c1, c0⟩ ⟨h1, h2, _⟩
        exact ⟨h1, by linarith [phi_sub_inv]⟩
      · rintro ⟨c1, c0⟩ ⟨_, _, K1, hK1, heq1⟩ ⟨c1', c0'⟩ ⟨_, _, K2, hK2, heq2⟩ hne
        set L1 : ℤ := -((Nat.fib m : ℤ) * c1 + (Nat.fib (m - 1) : ℤ) * c0)
        set L2 : ℤ := -((Nat.fib m : ℤ) * c1' + (Nat.fib (m - 1) : ℤ) * c0')
        have h1 := hV_KL c1 c0
        have h2 := hV_KL c1' c0'
        have hKz1 : -((Nat.fib (m + 1) : ℤ) * c1 + (Nat.fib m : ℤ) * c0) = (K1 : ℤ) := by linarith
        have hKz2 : -((Nat.fib (m + 1) : ℤ) * c1' + (Nat.fib m : ℤ) * c0') = (K2 : ℤ) := by linarith
        dsimp only at h1 h2
        rw [hKz1] at h1; rw [hKz2] at h2
        set dK : ℤ := (K1 : ℤ) - (K2 : ℤ)
        set dL : ℤ := L1 - L2
        have hneKL : dK ≠ 0 ∨ dL ≠ 0 := by
          by_contra hall
          push Not at hall
          have hdK : (K1 : ℤ) = (K2 : ℤ) := sub_eq_zero.mp hall.1
          have hdL : L1 = L2 := sub_eq_zero.mp hall.2
          have hc1_eq : c1 = c1' := by
            have := congrArg (fun z => -(Nat.fib (m - 1) : ℤ) * z) (hKz1.trans (hdK.trans hKz2.symm))
            have hL_eq : -((Nat.fib m : ℤ) * c1 + (Nat.fib (m - 1) : ℤ) * c0) =
                -((Nat.fib m : ℤ) * c1' + (Nat.fib (m - 1) : ℤ) * c0') := hdL
            linear_combination (c1 - c1') * hcas_prev.symm - (Nat.fib (m - 1) : ℤ) * (hKz1.trans (hdK.trans hKz2.symm)) +
              (Nat.fib m : ℤ) * hL_eq
          have hc0_eq : c0 = c0' := by
            have hL_eq : -((Nat.fib m : ℤ) * c1 + (Nat.fib (m - 1) : ℤ) * c0) =
                -((Nat.fib m : ℤ) * c1' + (Nat.fib (m - 1) : ℤ) * c0') := hdL
            linear_combination (c0 - c0') * hcas_prev.symm + (Nat.fib m : ℤ) * (hKz1.trans (hdK.trans hKz2.symm)) -
              (Nat.fib (m + 1) : ℤ) * hL_eq
          exact hne (Prod.ext hc1_eq hc0_eq)
        have hdK_lt : |dK| < (Nat.fib (m + 2) : ℤ) := by
          rw [abs_lt]; constructor <;> omega
        have hlb := phi_norm_lb m hm_ge2 dK dL hneKL hdK_lt
        have hVdiff : |V c1 c0 - V c1' c0'| = φ ^ m * |φ * (dL : ℝ) - (dK : ℝ)| := by
          rw [h1, h2]
          have hrew : φ ^ m * (φ * (L1 : ℝ) - (K1 : ℝ)) - φ ^ m * (φ * (L2 : ℝ) - (K2 : ℝ)) =
              φ ^ m * (φ * (dL : ℝ) - (dK : ℝ)) := by simp only [dK, dL]; push_cast; ring
          change |φ ^ m * (φ * (L1 : ℝ) - (K1 : ℝ)) - φ ^ m * (φ * (L2 : ℝ) - (K2 : ℝ))| = _
          rw [hrew, abs_mul, abs_of_pos (phi_pow_pos m)]
        rw [hVdiff]
        have hmul := mul_lt_mul_of_pos_left hlb (phi_pow_pos m)
        have hpow : φ ^ m * φ⁻¹ ^ (m + 1) = φ⁻¹ := by
          calc φ ^ m * φ⁻¹ ^ (m + 1) = (φ ^ m * φ⁻¹ ^ m) * φ⁻¹ := by ring
            _ = φ⁻¹ := by rw [phi_pow_mul_inv, one_mul]
        linarith

set_option maxHeartbeats 400000 in
lemma exc_card_le (n t : ℕ) (hn : 2 ≤ n) (ht : (n : ℝ) ≤ φ ^ (2 * t + 2)) :
    (ExcSet n).Finite ∧ (ExcSet n).ncard ≤ 9 * t + 51 := by
  classical
  -- Map each (bp, c1, c0) ∈ ExcSet n to (bp, b, c1', c0') where b witnesses Live n (true, b, c1', c0')
  -- Note (c1, c0) is determined by (b, c1', c0'): c1 = c0' + n - b.toNat, c0 = c1' - c0'.
  set T : Set (ℤ × ℤ) :=
    {p | ∃ b : Bool,
      (n : ℝ) * φ⁻¹ ^ 2 - 1 < V p.1 p.2 ∧ V p.1 p.2 < (n : ℝ) * φ⁻¹ ^ 2 + φ⁻¹ ∧
      U p.1 p.2 < φ ∧ Live n (true, b, p.1, p.2)}
  -- First show T is covered by:
  --   T_A : -φ < U p.1 p.2 < φ (box 3 × 2 = 6)
  --   T_B1: -φ - 3 < U p.1 p.2 < 0 (box 3 × 2 = 6? Wait: du = φ+3 = 4.62, dv = φ = 1.62, (du+dv)/√5 = 2.79 < 3, dv < 2 -> 6!)
  --   T_B2(j) for j < t: even m = 2*j (<= 3 points per j -> 3*t!)
  -- Wait: for (bp, c1, c0) ∈ ExcSet n, there are 3 valid (bp, b) pairs: (false, false), (false, true), (true, false).
  -- Each (bp, b) injects ExcSet into T! So (ExcSet n).ncard ≤ 3 * T.ncard!
  -- Check: 3 * (6 + 6 + 3 * t) = 36 + 9 * t <= 9 * t + 42 !!
  set T_A : Set (ℤ × ℤ) := {p | -φ < U p.1 p.2 ∧ U p.1 p.2 < -φ + 2 * φ ∧
    (n : ℝ) * φ⁻¹ ^ 2 - 1 < V p.1 p.2 ∧ V p.1 p.2 < (n : ℝ) * φ⁻¹ ^ 2 - 1 + φ}
  set T_B1 : Set (ℤ × ℤ) := {p | -φ - 3 < U p.1 p.2 ∧ U p.1 p.2 < -φ - 3 + (φ + 3) ∧
    (n : ℝ) * φ⁻¹ ^ 2 - 1 < V p.1 p.2 ∧ V p.1 p.2 < (n : ℝ) * φ⁻¹ ^ 2 - 1 + φ}
  set T_B2 : ℕ → Set (ℤ × ℤ) := fun j =>
    {p | (n : ℝ) * φ⁻¹ ^ 2 - 1 < V p.1 p.2 ∧ V p.1 p.2 < (n : ℝ) * φ⁻¹ ^ 2 + φ⁻¹ ∧
      ∃ K : ℕ, K < Nat.fib (2 * j + 2) ∧
        (Nat.fib (2 * j + 1) : ℤ) * p.1 + (Nat.fib (2 * j) : ℤ) * p.2 = -(K : ℤ)}
  have hTA := box_int_card_le (-φ) (2 * φ) ((n : ℝ) * φ⁻¹ ^ 2 - 1) φ (by linarith [phi_pos])
    (le_of_lt phi_pos) 3 2
    (by rw [div_lt_iff₀ sqrt5_pos]; push_cast; nlinarith [phi_lt_162, sqrt5_gt_two])
    (by push_cast; linarith [phi_lt_two])
  have hTB1 := box_int_card_le (-φ - 3) (φ + 3) ((n : ℝ) * φ⁻¹ ^ 2 - 1) φ (by linarith [phi_pos])
    (le_of_lt phi_pos) 4 2
    (by rw [div_lt_iff₀ sqrt5_pos]; push_cast; nlinarith [phi_lt_162, sqrt5_gt_two])
    (by push_cast; linarith [phi_lt_two])
  have hT_sub : T ⊆ T_A ∪ T_B1 ∪ ⋃ j ∈ Finset.range (t + 1), T_B2 j := by
    rintro ⟨c1', c0'⟩ ⟨b, hvlo', hvhi', hu', hlive'⟩
    by_cases htail : U c1' c0' ≤ uLo b
    · -- Tail case!
      have hvlo_univ : -(n : ℝ) * φ⁻¹ - 1 < V c1' c0' := by
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have : (0 : ℝ) ≤ φ⁻¹ ^ 2 := sq_nonneg _
        nlinarith [phi_inv_pos]
      have hvhi_univ : V c1' c0' < (n : ℝ) + φ⁻¹ := by
        have hsq := phi_inv_sq
        nlinarith [phi_inv_pos, phi_inv_lt_one]
      rcases hlive' with ⟨w, q'', hrun, hacc⟩
      have hmem : w ∈ Lang n (true, b, c1', c0') := ⟨q'', hrun, hacc⟩
      rw [tail_lang_mem_iff n hn true b c1' c0' htail hvlo_univ hvhi_univ w] at hmem
      set m := w.length
      set K := value (w.map Prod.snd)
      have hacc_mem : (m, K) ∈ AccSet b c1' c0' := hmem.2.2.2
      obtain ⟨hev, _, hJ⟩ := tail_parity_and_J htail hacc_mem
      have hVpos : 0 < V c1' c0' := by
        by_contra hle
        push Not at hle
        have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
        have hsq := phi_inv_sq
        have hVabs : |V c1' c0'| < (1 : ℝ) - (2 : ℝ) * φ⁻¹ ^ 2 := by
          rw [abs_of_nonpos hle]; nlinarith [phi_inv_pos]
        have hJ1 : (1 : ℝ) ≤ ((Nat.fib (m + 2 - b.toNat) - K : ℕ) : ℝ) := by
          obtain ⟨hltK, _, _⟩ := accSet_spec hacc_mem
          exact_mod_cast Nat.sub_pos_of_lt hltK
        have hinv1 : φ⁻¹ ^ (m + 1) ≤ 1 := by
          have := pow_le_pow_of_le_one (le_of_lt phi_inv_pos) (le_of_lt phi_inv_lt_one) (Nat.zero_le (m + 1))
          simpa using this
        have : |V c1' c0'| * φ⁻¹ ^ (m + 1) ≤ |V c1' c0'| := by nlinarith [abs_nonneg (V c1' c0')]
        nlinarith [sqrt5_gt_two, phi_gt_16, phi_lt_162, phi_sub_inv]
      have hm_even : Even m := hev.mpr hVpos
      rcases hm_even with ⟨j, hj⟩
      have hm2j : m = 2 * j := by omega
      by_cases hj_lt : j < t + 1
      · right
        simp only [Set.mem_iUnion, Finset.mem_range]
        refine ⟨j, hj_lt, hvlo', hvhi', K, ?_, ?_⟩
        · obtain ⟨hltK, _, _⟩ := accSet_spec hacc_mem
          rw [hm2j] at hltK
          exact lt_of_lt_of_le hltK (Nat.fib_mono (by omega))
        · obtain ⟨_, heqK, _⟩ := accSet_spec hacc_mem
          rwa [hm2j] at heqK
      · -- Large m: j >= t + 1 => 2*m + 2 = 4*j + 2 >= 4*t + 6 >= 2*t + 2, so φ^(2m+2) >= n!
        left; right
        have hpow_ge : (n : ℝ) ≤ φ ^ (2 * m + 2) := by
          have h1 : φ ^ (2 * t + 2) ≤ φ ^ (2 * m + 2) :=
            pow_le_pow_right₀ (le_of_lt phi_gt_one) (by omega)
          linarith
        obtain ⟨hltK, _, hbin⟩ := accSet_spec hacc_mem
        have hVpsi : -V c1' c0' * ψ ^ (m + 1) = V c1' c0' * φ⁻¹ ^ (m + 1) := by
          rw [psi_pow_eq, hm2j]
          have : (-1 : ℝ) ^ (2 * j + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
          rw [this]; ring
        have hU_expr : U c1' c0' = -(Real.sqrt 5 * (K : ℝ) + V c1' c0' * φ⁻¹ ^ (m + 1)) * φ⁻¹ ^ (m + 1) := by
          have h1 : U c1' c0' * φ ^ (m + 1) = -(Real.sqrt 5 * (K : ℝ) + V c1' c0' * φ⁻¹ ^ (m + 1)) := by
            linarith [hbin, hVpsi]
          calc U c1' c0' = (U c1' c0' * φ ^ (m + 1)) * φ⁻¹ ^ (m + 1) := by
                rw [mul_assoc, phi_pow_mul_inv, mul_one]
            _ = _ := by rw [h1]
        have hK_ub : Real.sqrt 5 * (K : ℝ) * φ⁻¹ ^ (m + 1) < φ + 1 := by
          have h1 : (K : ℝ) ≤ (Nat.fib (m + 2) : ℝ) := by
            exact_mod_cast le_of_lt (lt_of_lt_of_le hltK (Nat.fib_mono (by omega)))
          have hfib : Real.sqrt 5 * (Nat.fib (m + 2) : ℝ) = φ ^ (m + 2) - ψ ^ (m + 2) := by
            rw [Real.coe_fib_eq, mul_div_cancel₀ _ sqrt5_ne_zero]
          have hpsi_le : |ψ ^ (m + 2)| ≤ 1 := by
            simpa using pow_abs_psi_le 0 (m + 2) (Nat.zero_le _)
          have h2 : Real.sqrt 5 * (K : ℝ) ≤ φ ^ (m + 2) + 1 := by
            have := (abs_le.mp hpsi_le).1
            nlinarith [sqrt5_pos]
          have h3 := mul_le_mul_of_nonneg_right h2 (le_of_lt (phi_inv_pow_pos (m + 1)))
          have hpm : φ ^ (m + 2) * φ⁻¹ ^ (m + 1) = φ := by
            rw [pow_succ]; calc φ ^ (m + 1) * φ * φ⁻¹ ^ (m + 1)
                = (φ ^ (m + 1) * φ⁻¹ ^ (m + 1)) * φ := by ring
              _ = φ := by rw [phi_pow_mul_inv, one_mul]
          have hinv_lt : φ⁻¹ ^ (m + 1) < 1 :=
            pow_lt_one₀ (le_of_lt phi_inv_pos) phi_inv_lt_one (by omega)
          linarith
        have hV_ub : V c1' c0' * φ⁻¹ ^ (m + 1) * φ⁻¹ ^ (m + 1) < 2 := by
          have hsq_inv : φ⁻¹ ^ (m + 1) * φ⁻¹ ^ (m + 1) = φ⁻¹ ^ (2 * m + 2) := by
            rw [← pow_add]; congr 1; omega
          rw [mul_assoc, hsq_inv]
          have hVlt : V c1' c0' < (n : ℝ) + 1 := by linarith [phi_inv_lt_one]
          have h1 : V c1' c0' * φ⁻¹ ^ (2 * m + 2) < ((n : ℝ) + 1) * φ⁻¹ ^ (2 * m + 2) :=
            mul_lt_mul_of_pos_right hVlt (phi_inv_pow_pos (2 * m + 2))
          have h2 : (n : ℝ) * φ⁻¹ ^ (2 * m + 2) ≤ 1 := by
            have := mul_le_mul_of_nonneg_right hpow_ge (le_of_lt (phi_inv_pow_pos (2 * m + 2)))
            rwa [phi_pow_mul_inv] at this
          have h3 : φ⁻¹ ^ (2 * m + 2) < 1 := by
            have := pow_le_pow_of_le_one (le_of_lt phi_inv_pos) (le_of_lt phi_inv_lt_one) (by omega : 1 ≤ 2 * m + 2)
            linarith [phi_inv_lt_one]
          linarith
        have hU_gt : -φ - 3 < U c1' c0' := by
          rw [hU_expr]; linarith
        have hU_lt : U c1' c0' < 0 := by
          cases b <;> simp only [uLo, ↓reduceIte, Bool.false_eq_true] at htail <;> linarith [phi_gt_one]
        exact ⟨hU_gt, by linarith, hvlo', by linarith [phi_sub_inv]⟩
    · -- Case A: uLo b < U c1' c0' < φ
      push Not at htail
      left; left
      have hU_gt : -φ < U c1' c0' := by
        cases b <;> simp only [uLo, ↓reduceIte, Bool.false_eq_true] at htail <;> linarith [phi_gt_one]
      exact ⟨hU_gt, by linarith, hvlo', by linarith [phi_sub_inv]⟩
  have hTB2_fin : ∀ j ∈ Finset.range (t + 1), (T_B2 j).Finite ∧ (T_B2 j).ncard ≤ 3 := by
    intro j _
    exact exc_even_m_card_le n (2 * j) (even_two_mul j)
  have hUnion_fin : (⋃ j ∈ Finset.range (t + 1), T_B2 j).Finite :=
    (Finset.range (t + 1)).finite_toSet.biUnion (fun j hj => (hTB2_fin j hj).1)
  have hT_fin : T.Finite := (hTA.1.union hTB1.1 |>.union hUnion_fin).subset hT_sub
  have hUnion_card : (⋃ j ∈ Finset.range (t + 1), T_B2 j).ncard ≤ 3 * (t + 1) := by
    have h1 : (⋃ j ∈ Finset.range (t + 1), T_B2 j).ncard ≤
        ∑ j ∈ Finset.range (t + 1), (T_B2 j).ncard := by
      -- induction on Finset
      clear hUnion_fin hT_fin hT_sub
      induction (Finset.range (t + 1)) using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        have hfin_a : (T_B2 a).Finite := (exc_even_m_card_le n (2 * a) (even_two_mul a)).1
        have hfin_s : (⋃ j ∈ s, T_B2 j).Finite :=
          s.finite_toSet.biUnion (fun j _ => (exc_even_m_card_le n (2 * j) (even_two_mul j)).1)
        have hEq : (⋃ j ∈ insert a s, T_B2 j) = T_B2 a ∪ (⋃ j ∈ s, T_B2 j) := by
          ext x; simp
        rw [hEq]
        calc (T_B2 a ∪ ⋃ j ∈ s, T_B2 j).ncard
            ≤ (T_B2 a).ncard + (⋃ j ∈ s, T_B2 j).ncard := Set.ncard_union_le _ _
          _ ≤ (T_B2 a).ncard + ∑ j ∈ s, (T_B2 j).ncard := Nat.add_le_add_left ih _
    calc (⋃ j ∈ Finset.range (t + 1), T_B2 j).ncard
        ≤ ∑ j ∈ Finset.range (t + 1), (T_B2 j).ncard := h1
      _ ≤ ∑ _j ∈ Finset.range (t + 1), 3 := Finset.sum_le_sum (fun j hj => (hTB2_fin j hj).2)
      _ = 3 * (t + 1) := by simp [mul_comm]
  have hT_card : T.ncard ≤ 3 * t + 17 := by
    have h1 := Set.ncard_le_ncard hT_sub ((hTA.1.union hTB1.1).union hUnion_fin)
    have h2 := Set.ncard_union_le (T_A ∪ T_B1) (⋃ j ∈ Finset.range (t + 1), T_B2 j)
    have h3 := Set.ncard_union_le T_A T_B1
    have hA : T_A.ncard ≤ 6 := hTA.2
    have hB : T_B1.ncard ≤ 8 := hTB1.2
    omega
  -- Now inject ExcSet n into (Fin 3) × T!
  have hmap : ∀ x ∈ ExcSet n, ∃ y : Bool × Bool × (ℤ × ℤ),
      y.2.2 ∈ T ∧
      x = (y.1, y.2.2.2 - delta n (true, y.2.1), y.2.2.1 - y.2.2.2) ∧
      ¬ (y.1 = true ∧ y.2.1 = true) := by
    rintro ⟨bp, c1, c0⟩ ⟨hU1, hU2, hV1, hV2, b, hnb, hlive⟩
    set d := delta n (true, b)
    set c1' := c1 + c0 + d
    set c0' := c1 + d
    refine ⟨(bp, b, (c1', c0')), ⟨b, ?_, ?_, ?_, hlive⟩, ?_, hnb⟩
    · rw [V_step]
      have hpsi : ψ = -φ⁻¹ := by linarith [phi_inv_eq]
      rw [hpsi]
      have hV_hi : V c1 c0 < (n : ℝ) * φ⁻¹ ^ 2 + φ⁻¹ := by
        cases bp <;> simp only [vHi] at hV2 <;> linarith [phi_inv_pos, phi_inv_sq]
      have hd_hi : (d : ℝ) ≤ 1 - (n : ℝ) := by
        cases b <;> simp [d, delta] <;> linarith
      have hsq := phi_inv_sq
      have hcube : φ⁻¹ ^ 3 = 2 * φ⁻¹ - 1 := by
        calc φ⁻¹ ^ 3 = φ⁻¹ * φ⁻¹ ^ 2 := by ring
          _ = φ⁻¹ * (1 - φ⁻¹) := by rw [hsq]
          _ = 2 * φ⁻¹ - 1 := by linarith [hsq]
      nlinarith [phi_inv_pos, phi_inv_lt_one]
    · rw [V_step]
      have hpsi : ψ = -φ⁻¹ := by linarith [phi_inv_eq]
      rw [hpsi]
      have hV_lo : (n : ℝ) * φ⁻¹ ^ 2 - 1 < V c1 c0 := by
        cases bp <;> simp only [vLo] at hV1 <;> linarith [phi_inv_pos, phi_inv_sq]
      have hd_lo : -(n : ℝ) ≤ (d : ℝ) := by
        cases b <;> simp [d, delta] <;> linarith
      have hsq := phi_inv_sq
      have hcube : φ⁻¹ ^ 3 = 2 * φ⁻¹ - 1 := by
        calc φ⁻¹ ^ 3 = φ⁻¹ * φ⁻¹ ^ 2 := by ring
          _ = φ⁻¹ * (1 - φ⁻¹) := by rw [hsq]
          _ = 2 * φ⁻¹ - 1 := by linarith [hsq]
      nlinarith [phi_inv_pos, phi_inv_lt_one]
    · rw [U_step]
      have hU2' : U c1 c0 < (n : ℝ) := by cases bp <;> simp at hU2 <;> linarith
      have hd_hi : (d : ℝ) ≤ 1 - (n : ℝ) := by
        cases b <;> simp [d, delta] <;> linarith
      nlinarith [phi_pos]
    · ext <;> simp [c1', c0', d]
  set P : Set (Bool × Bool) := {ab | ¬ (ab.1 = true ∧ ab.2 = true)}
  have hP_card : P.ncard ≤ 3 := by
    have hsub : P ⊆ {(false, false), (false, true), (true, false)} := by
      rintro ⟨a, b⟩ hab; cases a <;> cases b <;> simp_all [P]
    calc P.ncard ≤ ({(false, false), (false, true), (true, false)} : Set (Bool × Bool)).ncard :=
          Set.ncard_le_ncard hsub (by simp)
      _ ≤ 3 := by
          have h1 := Set.ncard_insert_le (false, false) {(false, true), (true, false)}
          have h2 := Set.ncard_insert_le (false, true) {(true, false)}
          have h3 : ({(true, false)} : Set (Bool × Bool)).ncard = 1 := Set.ncard_singleton _
          omega
  set f : (Bool × Bool) × (ℤ × ℤ) → Bool × ℤ × ℤ :=
    fun y => (y.1.1, y.2.2 - delta n (true, y.1.2), y.2.1 - y.2.2)
  have hExc_sub : ExcSet n ⊆ f '' (P ×ˢ T) := by
    intro x hx
    rcases hmap x hx with ⟨⟨bp, b, p⟩, hpT, rfl, hnb⟩
    exact ⟨((bp, b), p), ⟨hnb, hpT⟩, rfl⟩
  have hPT_fin : (P ×ˢ T).Finite := (Set.toFinite P).prod hT_fin
  have hExc_fin : (ExcSet n).Finite := (hPT_fin.image f).subset hExc_sub
  have hExc_card : (ExcSet n).ncard ≤ 9 * t + 51 := by
    calc (ExcSet n).ncard ≤ (f '' (P ×ˢ T)).ncard := Set.ncard_le_ncard hExc_sub (hPT_fin.image f)
      _ ≤ (P ×ˢ T).ncard := Set.ncard_image_le hPT_fin
      _ = P.ncard * T.ncard := Set.ncard_prod
      _ ≤ 3 * (3 * t + 17) := Nat.mul_le_mul hP_card hT_card
      _ = 9 * t + 51 := by ring
  exact ⟨hExc_fin, hExc_card⟩

/-! ### Core rectangles and Core-Tail decomposition -/

def Rect1 (n : ℕ) : Set (ℤ × ℤ) :=
  {p | -φ < U p.1 p.2 ∧ U p.1 p.2 < (n : ℝ) * φ ∧
    vLo n false false < V p.1 p.2 ∧ V p.1 p.2 < vHi n false false}

def Rect2 (n : ℕ) : Set (ℤ × ℤ) :=
  {p | -1 < U p.1 p.2 ∧ U p.1 p.2 < (n : ℝ) * φ - 1 ∧
    vLo n false true < V p.1 p.2 ∧ V p.1 p.2 < vHi n false true}

def Rect3 (n : ℕ) : Set (ℤ × ℤ) :=
  {p | -φ < U p.1 p.2 ∧ U p.1 p.2 < (n : ℝ) ∧
    vHi n false false ≤ V p.1 p.2 ∧ V p.1 p.2 < vHi n true false}

def Rect4 (n : ℕ) : Set (ℤ × ℤ) :=
  {p | -1 < U p.1 p.2 ∧ U p.1 p.2 < (n : ℝ) - 1 ∧
    vHi n false true ≤ V p.1 p.2 ∧ V p.1 p.2 < vHi n true true}

def Corner2 (n : ℕ) : Set (ℤ × ℤ) :=
  {p | (n : ℝ) - 1 ≤ U p.1 p.2 ∧ U p.1 p.2 < (n : ℝ) ∧
    vLo n true true < V p.1 p.2 ∧ V p.1 p.2 ≤ vLo n true false}

def TailLangs (n : ℕ) : Set (Set (List (Bool × Bool))) :=
  Lang n '' {q : State | Reachable n q ∧ Live n q ∧ U q.2.2.1 q.2.2.2 ≤ uLo q.2.1}

lemma corner2_card_le (n : ℕ) : (Corner2 n).Finite ∧ (Corner2 n).ncard ≤ 1 := by
  have hsub : (Corner2 n).Subsingleton := by
    have h := subsingleton_unit_corner ((n : ℝ) - 1) (vLo n true true)
    refine h.anti ?_
    rintro ⟨c1, c0⟩ ⟨h1, h2, h3, h4⟩
    simp only [Set.mem_setOf_eq, vLo] at h3 h4 ⊢
    refine ⟨h1, by linarith, h3, ?_⟩
    have hsq := phi_inv_sq
    linarith
  refine ⟨hsub.finite, ?_⟩
  rcases hsub.eq_empty_or_singleton with h | ⟨x, hx⟩
  · simp [h]
  · simp [hx]

lemma rect_finite (u0 u1 v0 v1 : ℝ) :
    {p : ℤ × ℤ | u0 ≤ U p.1 p.2 ∧ U p.1 p.2 ≤ u1 ∧ v0 ≤ V p.1 p.2 ∧ V p.1 p.2 ≤ v1}.Finite := by
  have h := box_int_card_le (u0 - 1) (max (u1 - u0 + 2) 0) (v0 - 1) (max (v1 - v0 + 2) 0)
    (le_max_right _ _) (le_max_right _ _)
    (Nat.ceil ((max (u1 - u0 + 2) 0 + max (v1 - v0 + 2) 0) / Real.sqrt 5) + 1)
    (Nat.ceil (max (v1 - v0 + 2) 0) + 1)
    (by push_cast; linarith [Nat.le_ceil ((max (u1 - u0 + 2) 0 + max (v1 - v0 + 2) 0) / Real.sqrt 5)])
    (by push_cast; linarith [Nat.le_ceil (max (v1 - v0 + 2) 0)])
  refine h.1.subset ?_
  rintro ⟨c1, c0⟩ ⟨h1, h2, h3, h4⟩
  refine ⟨by linarith, ?_, by linarith, ?_⟩
  · have : u1 - u0 + 2 ≤ max (u1 - u0 + 2) 0 := le_max_left _ _
    linarith
  · have : v1 - v0 + 2 ≤ max (v1 - v0 + 2) 0 := le_max_left _ _
    linarith

lemma rect1_finite (n : ℕ) : (Rect1 n).Finite :=
  (rect_finite (-φ) ((n : ℝ) * φ) (vLo n false false) (vHi n false false)).subset
    (fun _ h => ⟨le_of_lt h.1, le_of_lt h.2.1, le_of_lt h.2.2.1, le_of_lt h.2.2.2⟩)

lemma rect2_finite (n : ℕ) : (Rect2 n).Finite :=
  (rect_finite (-1) ((n : ℝ) * φ - 1) (vLo n false true) (vHi n false true)).subset
    (fun _ h => ⟨le_of_lt h.1, le_of_lt h.2.1, le_of_lt h.2.2.1, le_of_lt h.2.2.2⟩)

lemma rect3_finite (n : ℕ) : (Rect3 n).Finite :=
  (rect_finite (-φ) (n : ℝ) (vHi n false false) (vHi n true false)).subset
    (fun _ h => ⟨le_of_lt h.1, le_of_lt h.2.1, h.2.2.1, le_of_lt h.2.2.2⟩)

lemma rect4_finite (n : ℕ) : (Rect4 n).Finite :=
  (rect_finite (-1) ((n : ℝ) - 1) (vHi n false true) (vHi n true true)).subset
    (fun _ h => ⟨le_of_lt h.1, le_of_lt h.2.1, h.2.2.1, le_of_lt h.2.2.2⟩)

lemma core_tail_decomp (n : ℕ) (hn : 2 ≤ n) (hTailFin : (TailLangs n).Finite)
    (hExcFin : (ExcSet n).Finite) :
    let R := Lang n '' {q : State | Reachable n q ∧ Live n q}
    R.Finite ∧ R.ncard ≤
      (Rect1 n).ncard + (Rect2 n).ncard + (Rect3 n).ncard + (Rect4 n).ncard +
      (Corner2 n).ncard + (ExcSet n).ncard + (TailLangs n).ncard := by
  intro R
  set S1 := (fun p : ℤ × ℤ => Lang n (false, false, p.1, p.2)) '' Rect1 n
  set S2 := (fun p : ℤ × ℤ => Lang n (false, true, p.1, p.2)) '' Rect2 n
  set S3 := (fun p : ℤ × ℤ => Lang n (true, false, p.1, p.2)) '' Rect3 n
  set S4 := (fun p : ℤ × ℤ => Lang n (true, true, p.1, p.2)) '' Rect4 n
  set SC := (fun p : ℤ × ℤ => Lang n (true, true, p.1, p.2)) '' Corner2 n
  set SE := (fun x : Bool × ℤ × ℤ => Lang n (true, x.1, x.2.1, x.2.2)) '' ExcSet n
  set ST := TailLangs n
  have hn0 : 0 < n := by omega
  have hsub : R ⊆ S1 ∪ S2 ∪ S3 ∪ S4 ∪ SC ∪ SE ∪ ST := by
    rintro L ⟨⟨ap, bp, c1, c0⟩, ⟨hreach, hlive⟩, rfl⟩
    by_cases htail : U c1 c0 ≤ uLo bp
    · right
      exact ⟨(ap, bp, c1, c0), ⟨hreach, hlive, htail⟩, rfl⟩
    · left
      push Not at htail
      have hVb := reachable_VBounds n hn0 hreach
      have hVuniv_lo : -(n : ℝ) * φ⁻¹ - 1 < V c1 c0 :=
        lt_of_le_of_lt (vLo_universal n ap bp) hVb.1
      have hVuniv_hi : V c1 c0 < (n : ℝ) + φ⁻¹ :=
        lt_of_lt_of_le hVb.2 (vHi_universal n ap bp)
      have hUb := live_U_lt n hn0 ap bp c1 c0 hVuniv_lo hVuniv_hi hlive
      have hhandle_10 : ∀ (hU1 : -φ < U c1 c0) (hU2 : U c1 c0 < (n : ℝ))
          (hV1 : vLo n true false < V c1 c0) (hV2 : V c1 c0 < vHi n true false),
          Lang n (true, false, c1, c0) ∈ S1 ∪ S2 ∪ S3 ∪ S4 ∪ SC ∪ SE := by
        intro hU1 hU2 hV1 hV2
        by_cases hv : vHi n false false ≤ V c1 c0
        · left; left; left; right
          exact ⟨(c1, c0), ⟨hU1, hU2, hv, hV2⟩, rfl⟩
        · push Not at hv
          by_cases hdead : ∀ b : Bool, ¬ (false = true ∧ b = true) →
              ¬ Live n (true, b, c1 + c0 + delta n (true, b), c1 + delta n (true, b))
          · left; left; left; left; left
            refine ⟨(c1, c0), ⟨hU1, ?_, ?_, hv⟩, (strip3_lang_eq n false c1 c0 hdead).symm⟩
            · nlinarith [phi_gt_one]
            · simp only [vLo] at hV1 ⊢
              have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
              have : (0 : ℝ) ≤ φ⁻¹ ^ 2 := sq_nonneg _
              nlinarith [phi_inv_pos]
          · push Not at hdead
            rcases hdead with ⟨b, hnb, hlb⟩
            right
            exact ⟨(false, c1, c0), ⟨hU1, hU2, hV1, hv, b, fun ⟨h1, h2⟩ => hnb h1 h2, hlb⟩, rfl⟩
      cases ap with
      | false =>
        cases bp with
        | false =>
          left; left; left; left; left
          exact ⟨(c1, c0), ⟨htail, hUb, hVb.1, hVb.2⟩, rfl⟩
        | true =>
          by_cases hUcut : U c1 c0 < (n : ℝ) * φ - 1
          · left; left; left; left; right
            exact ⟨(c1, c0), ⟨htail, hUcut, hVb.1, hVb.2⟩, rfl⟩
          · push Not at hUcut
            have hV_gt : vLo n false false < V c1 c0 := by
              by_contra hle
              push Not at hle
              exact corner1_empty n c1 c0 hUcut hUb hVb.1 hle
            have hV_lt : V c1 c0 < vHi n false false := by
              have h1 := hVb.2
              simp only [vHi] at h1 ⊢
              have hsq := phi_inv_sq
              linarith [phi_inv_pos, phi_inv_lt_one]
            have hU_gt : -φ < U c1 c0 := by
              simp only [uLo, ↓reduceIte] at htail
              linarith [phi_gt_one]
            left; left; left; left; left
            exact ⟨(c1, c0), ⟨hU_gt, hUb, hV_gt, hV_lt⟩,
              (strip1_lang_eq n hn0 c1 c0 hVuniv_lo hVuniv_hi hUcut).symm⟩
      | true =>
        cases bp with
        | false =>
          exact hhandle_10 htail hUb hVb.1 hVb.2
        | true =>
          by_cases hUcut : U c1 c0 < (n : ℝ) - 1
          · by_cases hv : vHi n false true ≤ V c1 c0
            · left; left; right
              exact ⟨(c1, c0), ⟨htail, hUcut, hv, hVb.2⟩, rfl⟩
            · push Not at hv
              by_cases hdead : ∀ b : Bool, ¬ (true = true ∧ b = true) →
                  ¬ Live n (true, b, c1 + c0 + delta n (true, b), c1 + delta n (true, b))
              · left; left; left; left; right
                refine ⟨(c1, c0), ⟨htail, ?_, ?_, hv⟩, (strip3_lang_eq n true c1 c0 hdead).symm⟩
                · nlinarith [phi_gt_one]
                · have h1 := hVb.1
                  simp only [vLo] at h1 ⊢
                  have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
                  have : (0 : ℝ) ≤ φ⁻¹ ^ 2 := sq_nonneg _
                  nlinarith [phi_inv_pos]
              · push Not at hdead
                rcases hdead with ⟨b, hnb, hlb⟩
                right
                exact ⟨(true, c1, c0), ⟨htail, hUcut, hVb.1, hv, b, fun ⟨h1, h2⟩ => hnb h1 h2, hlb⟩, rfl⟩
          · push Not at hUcut
            by_cases hv : V c1 c0 ≤ vLo n true false
            · left; right
              exact ⟨(c1, c0), ⟨hUcut, hUb, hVb.1, hv⟩, rfl⟩
            · push Not at hv
              have hlang := strip2_lang_eq n hn0 c1 c0 hVuniv_lo hVuniv_hi hUcut
              rw [hlang]
              have hU_gt : -φ < U c1 c0 := by
                simp only [uLo, ↓reduceIte] at htail
                linarith [phi_gt_one]
              have hV_lt : V c1 c0 < vHi n true false := by
                have h1 := hVb.2
                simp only [vHi] at h1 ⊢
                have hsq := phi_inv_sq
                linarith [phi_inv_pos, phi_inv_lt_one]
              exact hhandle_10 hU_gt hUb hv hV_lt
  have hF1 : S1.Finite := (rect1_finite n).image _
  have hF2 : S2.Finite := (rect2_finite n).image _
  have hF3 : S3.Finite := (rect3_finite n).image _
  have hF4 : S4.Finite := (rect4_finite n).image _
  have hFC : SC.Finite := (corner2_card_le n).1.image _
  have hFE : SE.Finite := hExcFin.image _
  have hFT : ST.Finite := hTailFin
  have hUfin : (S1 ∪ S2 ∪ S3 ∪ S4 ∪ SC ∪ SE ∪ ST).Finite :=
    (((((hF1.union hF2).union hF3).union hF4).union hFC).union hFE).union hFT
  refine ⟨hUfin.subset hsub, ?_⟩
  have h0 := Set.ncard_le_ncard hsub hUfin
  have h1 := Set.ncard_union_le (S1 ∪ S2 ∪ S3 ∪ S4 ∪ SC ∪ SE) ST
  have h2 := Set.ncard_union_le (S1 ∪ S2 ∪ S3 ∪ S4 ∪ SC) SE
  have h3 := Set.ncard_union_le (S1 ∪ S2 ∪ S3 ∪ S4) SC
  have h4 := Set.ncard_union_le (S1 ∪ S2 ∪ S3) S4
  have h5 := Set.ncard_union_le (S1 ∪ S2) S3
  have h6 := Set.ncard_union_le S1 S2
  have hc1 : S1.ncard ≤ (Rect1 n).ncard := Set.ncard_image_le (rect1_finite n)
  have hc2 : S2.ncard ≤ (Rect2 n).ncard := Set.ncard_image_le (rect2_finite n)
  have hc3 : S3.ncard ≤ (Rect3 n).ncard := Set.ncard_image_le (rect3_finite n)
  have hc4 : S4.ncard ≤ (Rect4 n).ncard := Set.ncard_image_le (rect4_finite n)
  have hcC : SC.ncard ≤ (Corner2 n).ncard := Set.ncard_image_le (corner2_card_le n).1
  have hcE : SE.ncard ≤ (ExcSet n).ncard := Set.ncard_image_le hExcFin
  omega

/-! ### Stage 3B-1: Negative tail B1 + B2 finite sum and closed-form real bounds -/

noncomputable def Vmax (n : ℕ) (bp odd : Bool) : ℝ :=
  if odd then (n : ℝ) * φ⁻¹ + 1 else if bp then (n : ℝ) else (n : ℝ) + φ⁻¹

noncomputable def b1Term (n : ℕ) (bp : Bool) (m : ℕ) : ℝ :=
  let vm := Vmax n bp (decide (Odd m))
  if vm * φ⁻¹ ^ (m + 1) + 1 < Real.sqrt 5 then 0
  else min (Nat.fib (m + 2 - bp.toNat) : ℝ) ((vm * φ⁻¹ ^ (m + 1) + 1) / Real.sqrt 5)

noncomputable def b2Term (n : ℕ) (bp : Bool) (m : ℕ) : ℝ :=
  let vm := Vmax n bp (decide (Odd m))
  let X := vm * φ⁻¹ ^ (m + 3)
  let F := (Nat.fib (m + 2 - bp.toNat) : ℝ)
  if X + φ⁻¹ ^ 3 < Real.sqrt 5 ∨ F + (1 : ℝ) / 3 < φ ^ 2 then 0
  else min ((X + (1 : ℝ) / 5) ^ 2 / (2 * Real.sqrt 5)) ((F + (1 : ℝ) / 20) ^ 2 / (2 * φ ^ 2))

lemma b1Term_nonneg (n : ℕ) (bp : Bool) (m : ℕ) : 0 ≤ b1Term n bp m := by
  unfold b1Term; dsimp only
  split_ifs
  · exact le_refl 0
  · refine le_min (Nat.cast_nonneg _) ?_
    have hvm : 0 ≤ Vmax n bp (decide (Odd m)) := by
      unfold Vmax; split_ifs <;> positivity
    positivity

lemma b2Term_nonneg (n : ℕ) (bp : Bool) (m : ℕ) : 0 ≤ b2Term n bp m := by
  unfold b2Term; dsimp only
  split_ifs
  · exact le_refl 0
  · exact le_min (div_nonneg (sq_nonneg _) (by positivity)) (div_nonneg (sq_nonneg _) (by positivity))

lemma sum_linear_le_sq (A s : ℝ) (hs : 0 < s) (M : ℕ) :
    (∑ J ∈ Finset.Icc 1 M, (A - s * (J : ℝ))) ≤ (A - s / 2) ^ 2 / (2 * s) := by
  have hsum : ∑ J ∈ Finset.Icc 1 M, (A - s * (J : ℝ)) =
      (M : ℝ) * (A - s / 2) - (s / 2) * (M : ℝ) ^ 2 := by
    induction M with
    | zero => simp
    | succ k ih =>
      rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
            ext x; simp [Finset.mem_Icc]; omega,
          Finset.sum_insert (by simp), ih]
      push_cast
      ring
  rw [hsum]
  have hsq : 0 ≤ (s / 2) * ((M : ℝ) - (A - s / 2) / s) ^ 2 := by positivity
  have hid : (A - s / 2) ^ 2 / (2 * s) - ((M : ℝ) * (A - s / 2) - (s / 2) * (M : ℝ) ^ 2) =
      (s / 2) * ((M : ℝ) - (A - s / 2) / s) ^ 2 := by
    field_simp [ne_of_gt hs]
    ring
  linarith

lemma int_card_oc_le (a b : ℝ) :
    let S : Set ℕ := {K : ℕ | a < (K : ℝ) ∧ (K : ℝ) ≤ b}
    S.Finite ∧ (S.ncard : ℝ) ≤ max 0 (b - a + 1) := by
  intro S
  by_cases hab : b ≤ a
  · have hemp : S = ∅ := by
      ext K; simp only [S, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩; linarith
    rw [hemp]
    exact ⟨Set.finite_empty, by simp⟩
  · push Not at hab
    set lo : ℤ := max 0 (⌊a⌋ + 1)
    set hi : ℤ := ⌊b⌋
    by_cases hhi : hi < lo
    · have hemp : S = ∅ := by
        ext K; simp only [S, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2⟩
        have hlo1 : ⌊a⌋ < (K : ℤ) := Int.floor_lt.mpr (by exact_mod_cast h1)
        have hhi1 : (K : ℤ) ≤ ⌊b⌋ := Int.le_floor.mpr (by exact_mod_cast h2)
        have hK0 : (0 : ℤ) ≤ (K : ℤ) := Int.natCast_nonneg K
        have : lo ≤ (K : ℤ) := max_le hK0 (by omega)
        omega
      rw [hemp]
      exact ⟨Set.finite_empty, by simp⟩
    · push Not at hhi
      set F : Finset ℕ := (Finset.Icc lo hi).image Int.toNat
      have hsub : S ⊆ (F : Set ℕ) := by
        intro K ⟨h1, h2⟩
        simp only [Finset.mem_coe, F, Finset.mem_image, Finset.mem_Icc]
        refine ⟨(K : ℤ), ⟨?_, ?_⟩, Int.toNat_natCast K⟩
        · have hlo1 : ⌊a⌋ < (K : ℤ) := Int.floor_lt.mpr (by exact_mod_cast h1)
          exact max_le (Int.natCast_nonneg K) (by omega)
        · exact Int.le_floor.mpr (by exact_mod_cast h2)
      have hfin : S.Finite := F.finite_toSet.subset hsub
      have hcard : (S.ncard : ℝ) ≤ (F.card : ℝ) := by
        exact_mod_cast (Set.ncard_le_ncard hsub F.finite_toSet).trans (by simp [Set.ncard_coe_finset])
      have hFcard : (F.card : ℝ) ≤ ((Finset.Icc lo hi).card : ℝ) := by
        exact_mod_cast Finset.card_image_le
      have hIcc : ((Finset.Icc lo hi).card : ℝ) = (hi - lo + 1 : ℤ) := by
        rw [Int.card_Icc]
        have : 0 ≤ hi + 1 - lo := by omega
        have hcast : ((hi + 1 - lo).toNat : ℤ) = hi + 1 - lo := Int.toNat_of_nonneg this
        have : ((hi + 1 - lo).toNat : ℝ) = ((hi + 1 - lo : ℤ) : ℝ) := by exact_mod_cast hcast
        push_cast at this ⊢
        linarith
      have hle_ba : ((hi - lo + 1 : ℤ) : ℝ) ≤ b - a + 1 := by
        have hfl_b : (hi : ℝ) ≤ b := Int.floor_le b
        have hfl_a : a - 1 < (⌊a⌋ : ℝ) := Int.sub_one_lt_floor a
        have hlo_ge : (⌊a⌋ + 1 : ℤ) ≤ lo := le_max_right _ _
        have hlo_geR : ((⌊a⌋ + 1 : ℤ) : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hlo_ge
        push_cast at hlo_geR ⊢
        linarith
      exact ⟨hfin, le_trans hcard (le_trans hFcard (by rw [hIcc]; exact le_trans hle_ba (le_max_right _ _)))⟩

lemma V_abs_le_Vmax (n : ℕ) (ap bp : Bool) (c1 c0 : ℤ) (m : ℕ)
    (hVb : vLo n ap bp < V c1 c0 ∧ V c1 c0 < vHi n ap bp)
    (hev : Even m ↔ 0 < V c1 c0) (hodd : Odd m ↔ V c1 c0 < 0) :
    |V c1 c0| < Vmax n bp (decide (Odd m)) := by
  have hsq := phi_inv_sq
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  by_cases hm : Odd m
  · have hVneg : V c1 c0 < 0 := hodd.mp hm
    rw [abs_of_neg hVneg]
    simp only [Vmax, hm, decide_true, ↓reduceIte]
    have hlo := lt_of_le_of_lt (vLo_universal n ap bp) hVb.1
    linarith
  · have hm_ev : Even m := Nat.not_odd_iff_even.mp hm
    have hVpos : 0 < V c1 c0 := hev.mp hm_ev
    rw [abs_of_pos hVpos]
    simp only [Vmax, hm, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hhi := hVb.2
    cases ap <;> cases bp <;> simp only [vHi, ↓reduceIte, Bool.false_eq_true] at hhi ⊢ <;>
      nlinarith [phi_inv_pos, phi_inv_lt_one]

set_option maxHeartbeats 600000 in
lemma tail_langs_card_le_sum (n M : ℕ) (hn : 2 ≤ n)
    (hM : ((n : ℝ) + 1) * φ⁻¹ ^ (M + 1) + 1 < Real.sqrt 5) :
    (TailLangs n).Finite ∧
    ((TailLangs n).ncard : ℝ) ≤
      ∑ bp ∈ ({false, true} : Finset Bool), ∑ m ∈ Finset.range M, (b1Term n bp m + b2Term n bp m) := by
  classical
  have hn0 : 0 < n := by omega
  set Q := {q : State | Reachable n q ∧ Live n q ∧ U q.2.2.1 q.2.2.2 ≤ uLo q.2.1}
  set Q1 := {q ∈ Q | (AccSet q.2.1 q.2.2.1 q.2.2.2).Subsingleton}
  set Q2 := {q ∈ Q | ¬ (AccSet q.2.1 q.2.2.1 q.2.2.2).Subsingleton}
  have hsplit : TailLangs n ⊆ (Lang n '' Q1) ∪ (Lang n '' Q2) := by
    rintro L ⟨q, hq, rfl⟩
    by_cases hs : (AccSet q.2.1 q.2.2.1 q.2.2.2).Subsingleton
    · exact Or.inl ⟨q, ⟨hq, hs⟩, rfl⟩
    · exact Or.inr ⟨q, ⟨hq, hs⟩, rfl⟩
  have hQ_acc_ne : ∀ q ∈ Q, ∃ m K, (m, K) ∈ AccSet q.2.1 q.2.2.1 q.2.2.2 := by
    rintro ⟨ap, bp, c1, c0⟩ ⟨hreach, ⟨w, q', hrun, hacc⟩, hU⟩
    have hVb := reachable_VBounds n hn0 hreach
    have hvlo := lt_of_le_of_lt (vLo_universal n ap bp) hVb.1
    have hvhi := lt_of_lt_of_le hVb.2 (vHi_universal n ap bp)
    have hmem : w ∈ Lang n (ap, bp, c1, c0) := ⟨q', hrun, hacc⟩
    rw [tail_lang_mem_iff n hn ap bp c1 c0 hU hvlo hvhi w] at hmem
    exact ⟨w.length, value (w.map Prod.snd), hmem.2.2.2⟩
  -- Helper: any q ∈ Q with (m, K) ∈ AccSet has m < M!
  have hm_lt_M : ∀ q ∈ Q, ∀ m K, (m, K) ∈ AccSet q.2.1 q.2.2.1 q.2.2.2 → m < M := by
    rintro ⟨ap, bp, c1, c0⟩ ⟨hreach, _, hU⟩ m K hacc
    by_contra hge
    push Not at hge
    have hVb := reachable_VBounds n hn0 hreach
    obtain ⟨hev, hodd, hJ⟩ := tail_parity_and_J hU hacc
    have hVlt := V_abs_le_Vmax n ap bp c1 c0 m hVb hev hodd
    have hVle_n1 : Vmax n bp (decide (Odd m)) ≤ (n : ℝ) + 1 := by
      unfold Vmax
      split_ifs
      · nlinarith [phi_inv_lt_one]
      · linarith
      · linarith [phi_inv_lt_one]
    have hJ1 : (1 : ℝ) ≤ ((Nat.fib (m + 2 - bp.toNat) - K : ℕ) : ℝ) := by
      obtain ⟨hltK, _, _⟩ := accSet_spec hacc
      exact_mod_cast Nat.sub_pos_of_lt hltK
    have hpow_le : φ⁻¹ ^ (m + 1) ≤ φ⁻¹ ^ (M + 1) :=
      pow_le_pow_of_le_one (le_of_lt phi_inv_pos) (le_of_lt phi_inv_lt_one) (by omega)
    have h1 : |V c1 c0| * φ⁻¹ ^ (m + 1) ≤ ((n : ℝ) + 1) * φ⁻¹ ^ (M + 1) := by
      have hV0 : 0 ≤ |V c1 c0| := abs_nonneg _
      have h2 : |V c1 c0| * φ⁻¹ ^ (m + 1) ≤ ((n : ℝ) + 1) * φ⁻¹ ^ (m + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (phi_inv_pow_pos _))
      have h3 : ((n : ℝ) + 1) * φ⁻¹ ^ (m + 1) ≤ ((n : ℝ) + 1) * φ⁻¹ ^ (M + 1) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
      linarith
    nlinarith [sqrt5_pos]
  -- Part 1: Singletons Q1!
  set S1_idx : Bool → ℕ → Set ℕ := fun bp m =>
    {J : ℕ | 1 ≤ J ∧ J ≤ Nat.fib (m + 2 - bp.toNat) ∧
      Real.sqrt 5 * (J : ℝ) ≤ Vmax n bp (decide (Odd m)) * φ⁻¹ ^ (m + 1) + 1}
  have hS1_card : ∀ bp m, (S1_idx bp m).Finite ∧ ((S1_idx bp m).ncard : ℝ) ≤ b1Term n bp m := by
    intro bp m
    unfold b1Term
    dsimp only
    split_ifs with hlt
    · have hemp : S1_idx bp m = ∅ := by
        ext J; simp only [S1_idx, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hJ1, _, hJub⟩
        have : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
        nlinarith [sqrt5_pos]
      rw [hemp]; exact ⟨Set.finite_empty, by simp⟩
    · set ub : ℕ := min (Nat.fib (m + 2 - bp.toNat))
        ⌊(Vmax n bp (decide (Odd m)) * φ⁻¹ ^ (m + 1) + 1) / Real.sqrt 5⌋.toNat
      have hsub : S1_idx bp m ⊆ (Finset.Icc 1 ub : Set ℕ) := by
        intro J ⟨hJ1, hJF, hJub⟩
        simp only [Finset.mem_coe, Finset.mem_Icc]
        refine ⟨hJ1, le_min hJF ?_⟩
        have hdiv : (J : ℝ) ≤ (Vmax n bp (decide (Odd m)) * φ⁻¹ ^ (m + 1) + 1) / Real.sqrt 5 :=
          (le_div_iff₀ sqrt5_pos).mpr (by linarith)
        have hfl : (J : ℤ) ≤ ⌊(Vmax n bp (decide (Odd m)) * φ⁻¹ ^ (m + 1) + 1) / Real.sqrt 5⌋ :=
          Int.le_floor.mpr (by exact_mod_cast hdiv)
        omega
      have hfin := (Finset.Icc 1 ub).finite_toSet.subset hsub
      have hcard : ((S1_idx bp m).ncard : ℝ) ≤ (ub : ℝ) := by
        have h1 : (S1_idx bp m).ncard ≤ ub :=
          (Set.ncard_le_ncard hsub (Finset.Icc 1 ub).finite_toSet).trans (by
            rw [Set.ncard_coe_finset, Nat.card_Icc]; omega)
        exact_mod_cast h1
      refine ⟨hfin, le_trans hcard (le_min ?_ ?_)⟩
      · exact_mod_cast Nat.min_le_left _ _
      · have h2 : (ub : ℝ) ≤ (⌊(Vmax n bp (decide (Odd m)) * φ⁻¹ ^ (m + 1) + 1) / Real.sqrt 5⌋.toNat : ℝ) := by
          exact_mod_cast Nat.min_le_right _ _
        have hnn : 0 ≤ (Vmax n bp (decide (Odd m)) * φ⁻¹ ^ (m + 1) + 1) / Real.sqrt 5 := by
          have hvm : 0 ≤ Vmax n bp (decide (Odd m)) := by unfold Vmax; split_ifs <;> positivity
          positivity
        have hfl_nn : 0 ≤ ⌊(Vmax n bp (decide (Odd m)) * φ⁻¹ ^ (m + 1) + 1) / Real.sqrt 5⌋ :=
          Int.floor_nonneg.mpr hnn
        have hcast : (⌊(Vmax n bp (decide (Odd m)) * φ⁻¹ ^ (m + 1) + 1) / Real.sqrt 5⌋.toNat : ℝ) =
            (⌊(Vmax n bp (decide (Odd m)) * φ⁻¹ ^ (m + 1) + 1) / Real.sqrt 5⌋ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hfl_nn
        rw [hcast] at h2
        exact le_trans h2 (Int.floor_le _)
  -- Helper: surjection from U1 onto Lang n '' Q1!
  set U1 : Set (Bool × ℕ × ℕ) :=
    ⋃ bp ∈ ({false, true} : Finset Bool), ⋃ m ∈ Finset.range M,
      (fun J => (bp, m, J)) '' S1_idx bp m
  have hU1_fin : U1.Finite :=
    ({false, true} : Finset Bool).finite_toSet.biUnion fun bp _ =>
      (Finset.range M).finite_toSet.biUnion fun m _ =>
        (hS1_card bp m).1.image _
  have hU1_card : (U1.ncard : ℝ) ≤ ∑ bp ∈ ({false, true} : Finset Bool), ∑ m ∈ Finset.range M, b1Term n bp m := by
    have hbiUnion_le : ∀ {α β : Type} (s : Finset α) (g : α → Set β),
        (∀ a ∈ s, (g a).Finite) → (⋃ a ∈ s, g a).ncard ≤ ∑ a ∈ s, (g a).ncard := by
      intro α β s g hfin
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        have hEq : (⋃ x ∈ insert a s, g x) = g a ∪ (⋃ x ∈ s, g x) := by ext y; simp
        rw [hEq]
        calc (g a ∪ ⋃ x ∈ s, g x).ncard
            ≤ (g a).ncard + (⋃ x ∈ s, g x).ncard := Set.ncard_union_le _ _
          _ ≤ (g a).ncard + ∑ x ∈ s, (g x).ncard :=
              Nat.add_le_add_left (ih (fun x hx => hfin x (Finset.mem_insert_of_mem hx))) _
    have h1 : U1.ncard ≤ ∑ bp ∈ ({false, true} : Finset Bool),
        (⋃ m ∈ Finset.range M, (fun J => (bp, m, J)) '' S1_idx bp m).ncard :=
      hbiUnion_le ({false, true} : Finset Bool)
        (fun bp => ⋃ m ∈ Finset.range M, (fun J => (bp, m, J)) '' S1_idx bp m)
        (fun bp _ => (Finset.range M).finite_toSet.biUnion fun m _ => (hS1_card bp m).1.image _)
    have h2 : ∀ bp : Bool,
        (⋃ m ∈ Finset.range M, (fun J => (bp, m, J)) '' S1_idx bp m).ncard ≤
          ∑ m ∈ Finset.range M, (S1_idx bp m).ncard := by
      intro bp
      calc _ ≤ ∑ m ∈ Finset.range M, ((fun J => (bp, m, J)) '' S1_idx bp m).ncard :=
            hbiUnion_le _ _ (fun m _ => (hS1_card bp m).1.image _)
        _ ≤ ∑ m ∈ Finset.range M, (S1_idx bp m).ncard :=
            Finset.sum_le_sum fun m _ => Set.ncard_image_le (hS1_card bp m).1
    have h3 : U1.ncard ≤ ∑ bp ∈ ({false, true} : Finset Bool), ∑ m ∈ Finset.range M, (S1_idx bp m).ncard :=
      le_trans h1 (Finset.sum_le_sum fun bp _ => h2 bp)
    have h3R : (U1.ncard : ℝ) ≤ ∑ bp ∈ ({false, true} : Finset Bool), ∑ m ∈ Finset.range M, ((S1_idx bp m).ncard : ℝ) := by
      exact_mod_cast h3
    exact le_trans h3R (Finset.sum_le_sum fun bp _ => Finset.sum_le_sum fun m _ => (hS1_card bp m).2)
  set f1 : Bool × ℕ × ℕ → Set (List (Bool × Bool)) := fun p =>
    if h : ∃ q ∈ Q1, q.2.1 = p.1 ∧
        (p.2.1, Nat.fib (p.2.1 + 2 - p.1.toNat) - p.2.2) ∈ AccSet p.1 q.2.2.1 q.2.2.2
    then Lang n h.choose
    else ∅
  have hQ1_sub : Lang n '' Q1 ⊆ f1 '' U1 := by
    rintro L ⟨⟨ap, bp, c1, c0⟩, ⟨hq, hss⟩, rfl⟩
    obtain ⟨m, K, hacc⟩ := hQ_acc_ne _ hq
    have hmM := hm_lt_M _ hq m K hacc
    obtain ⟨hltK, _, _⟩ := accSet_spec hacc
    obtain ⟨hev, hodd, hJ⟩ := tail_parity_and_J hq.2.2 hacc
    have hVb := reachable_VBounds n hn0 hq.1
    have hVlt := V_abs_le_Vmax n ap bp c1 c0 m hVb hev hodd
    set J := Nat.fib (m + 2 - bp.toNat) - K
    have hJmem : J ∈ S1_idx bp m := by
      refine ⟨Nat.sub_pos_of_lt hltK, Nat.sub_le _ _, ?_⟩
      have := mul_le_mul_of_nonneg_right (le_of_lt hVlt) (le_of_lt (phi_inv_pow_pos (m + 1)))
      linarith
    have hpU : (bp, m, J) ∈ U1 := by
      simp only [U1, Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton, Finset.mem_range,
        Set.mem_image]
      exact ⟨bp, by cases bp <;> simp, m, hmM, J, hJmem, rfl⟩
    have hJlt : J ≤ Nat.fib (m + 2 - bp.toNat) := Nat.sub_le _ _
    have hKeq : Nat.fib (m + 2 - bp.toNat) - J = K := by
      simp only [J]
      have : K < Nat.fib (m + 2 - bp.toNat) := hltK
      omega
    have hex : ∃ q ∈ Q1, q.2.1 = bp ∧ (m, Nat.fib (m + 2 - bp.toNat) - J) ∈ AccSet bp q.2.2.1 q.2.2.2 := by
      refine ⟨(ap, bp, c1, c0), ⟨hq, hss⟩, rfl, ?_⟩
      rwa [hKeq]
    refine ⟨(bp, m, J), hpU, ?_⟩
    simp only [f1, hex, ↓reduceDIte]
    have hspec := hex.choose_spec
    rcases hcheq : hex.choose with ⟨ap', bp', c1', c0'⟩
    rw [hcheq] at hspec
    rcases hspec with ⟨⟨hq', hss'⟩, hbp', hacc'⟩
    simp only at hbp' hacc'
    rw [hbp'] at hq' hss' ⊢
    rw [hKeq] at hacc'
    have hAcc_eq : AccSet bp c1' c0' = AccSet bp c1 c0 := by
      ext p
      constructor
      · intro hp; rw [hss' hp hacc']; exact hacc
      · intro hp; rw [hss hp hacc]; exact hacc'
    have hVb' := reachable_VBounds n hn0 hq'.1
    exact tail_lang_eq_of_accSet_eq n hn ap' bp ap bp c1' c0' c1 c0
      hq'.2.2 (lt_of_le_of_lt (vLo_universal n ap' bp) hVb'.1) (lt_of_lt_of_le hVb'.2 (vHi_universal n ap' bp))
      hq.2.2 (lt_of_le_of_lt (vLo_universal n ap bp) hVb.1) (lt_of_lt_of_le hVb.2 (vHi_universal n ap bp))
      hAcc_eq
  have hQ1_fin : (Lang n '' Q1).Finite := (hU1_fin.image f1).subset hQ1_sub
  have hQ1_card : ((Lang n '' Q1).ncard : ℝ) ≤
      ∑ bp ∈ ({false, true} : Finset Bool), ∑ m ∈ Finset.range M, b1Term n bp m := by
    have h1 : (Lang n '' Q1).ncard ≤ U1.ncard :=
      (Set.ncard_le_ncard hQ1_sub (hU1_fin.image f1)).trans (Set.ncard_image_le hU1_fin)
    exact le_trans (by exact_mod_cast h1) hU1_card
  -- Part 2: Multi-word Q2!
  set S2_idx : Bool → ℕ → Set (ℕ × ℕ) := fun bp m =>
    let vm := Vmax n bp (decide (Odd m))
    let X := vm * φ⁻¹ ^ (m + 3)
    let F := (Nat.fib (m + 2 - bp.toNat) : ℝ)
    {p : ℕ × ℕ |
      let K := p.1; let J := p.2
      1 ≤ J ∧ J ≤ Nat.fib (m + 4 - bp.toNat) ∧
      Real.sqrt 5 * (J : ℝ) ≤ X + φ⁻¹ ^ 3 ∧
      (K : ℝ) ≤ F - φ ^ 2 * (J : ℝ) + (1 : ℝ) / 3 ∧
      ((Nat.fib (m + 4 - bp.toNat) - J : ℕ) : ℝ) * φ⁻¹ ^ 2 - X < (K : ℝ) ∧
      (K : ℝ) ≤ φ ^ 2 * ((Nat.fib (m + 4 - bp.toNat) - J : ℕ) : ℝ) - φ ^ (m + 4 - bp.toNat)}
  have hS2_card : ∀ bp m, (S2_idx bp m).Finite ∧ ((S2_idx bp m).ncard : ℝ) ≤ b2Term n bp m := by
    intro bp m
    set vm := Vmax n bp (decide (Odd m))
    set X := vm * φ⁻¹ ^ (m + 3)
    set F := (Nat.fib (m + 2 - bp.toNat) : ℝ)
    unfold b2Term
    dsimp only
    split_ifs with hzero
    · have hemp : S2_idx bp m = ∅ := by
        ext ⟨K, J⟩
        simp only [S2_idx, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hJ1, _, hJ1ub, hKF, _, _⟩
        have hJ1R : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
        have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
        rcases hzero with h1 | h2
        · nlinarith [sqrt5_pos]
        · nlinarith [sq_pos_of_pos phi_pos]
      rw [hemp]; exact ⟨Set.finite_empty, by simp⟩
    · push Not at hzero
      set Jmax1 : ℕ := ⌊(X + φ⁻¹ ^ 3) / Real.sqrt 5⌋.toNat
      set Jmax2 : ℕ := ⌊(F + (1 : ℝ) / 3) / φ ^ 2⌋.toNat
      set Jmax : ℕ := min Jmax1 Jmax2
      set Slice : ℕ → Set ℕ := fun J => {K : ℕ | (K, J) ∈ S2_idx bp m}
      have hsub : S2_idx bp m ⊆ ⋃ J ∈ Finset.Icc 1 Jmax, (fun K => (K, J)) '' Slice J := by
        rintro ⟨K, J⟩ hmem
        simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_image]
        have hJ1 : 1 ≤ J := hmem.1
        have hJub1 : Real.sqrt 5 * (J : ℝ) ≤ X + φ⁻¹ ^ 3 := hmem.2.2.1
        have hKF : (K : ℝ) ≤ F - φ ^ 2 * (J : ℝ) + (1 : ℝ) / 3 := hmem.2.2.2.1
        have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
        have hJ1_le : J ≤ Jmax1 := by
          have : (J : ℝ) ≤ (X + φ⁻¹ ^ 3) / Real.sqrt 5 := (le_div_iff₀ sqrt5_pos).mpr (by linarith)
          have : (J : ℤ) ≤ ⌊(X + φ⁻¹ ^ 3) / Real.sqrt 5⌋ := Int.le_floor.mpr (by exact_mod_cast this)
          omega
        have hJ2_le : J ≤ Jmax2 := by
          have : (J : ℝ) ≤ (F + (1 : ℝ) / 3) / φ ^ 2 :=
            (le_div_iff₀ (sq_pos_of_pos phi_pos)).mpr (by linarith)
          have : (J : ℤ) ≤ ⌊(F + (1 : ℝ) / 3) / φ ^ 2⌋ := Int.le_floor.mpr (by exact_mod_cast this)
          omega
        exact ⟨J, ⟨hJ1, le_min hJ1_le hJ2_le⟩, K, hmem, rfl⟩
      -- Bound each Slice J in TWO ways!
      have hSlice_fin_b1 : ∀ J ∈ Finset.Icc 1 Jmax,
          (Slice J).Finite ∧ ((Slice J).ncard : ℝ) ≤ X + (5 : ℝ) / 4 - Real.sqrt 5 * (J : ℝ) := by
        intro J hJ
        have hJ_le1 : J ≤ Jmax1 := le_trans (Finset.mem_Icc.mp hJ).2 (Nat.min_le_left _ _)
        set K2R : ℝ := ((Nat.fib (m + 4 - bp.toNat) - J : ℕ) : ℝ)
        set a : ℝ := K2R * φ⁻¹ ^ 2 - X
        set b : ℝ := φ ^ 2 * K2R - φ ^ (m + 4 - bp.toNat)
        have hsubJ : Slice J ⊆ {K : ℕ | a < (K : ℝ) ∧ (K : ℝ) ≤ b} :=
          fun K hK => ⟨hK.2.2.2.2.1, hK.2.2.2.2.2⟩
        have hoc := int_card_oc_le a b
        have hfinJ := hoc.1.subset hsubJ
        have hcardJ : ((Slice J).ncard : ℝ) ≤ max 0 (b - a + 1) :=
          le_trans (by exact_mod_cast Set.ncard_le_ncard hsubJ hoc.1) hoc.2
        -- Compute b - a + 1!
        have hphi3_lt : φ⁻¹ ^ 3 < (1 : ℝ) / 4 := by
          have hsq := phi_inv_sq
          have hcube : φ⁻¹ ^ 3 = 2 * φ⁻¹ - 1 := by
            calc φ⁻¹ ^ 3 = φ⁻¹ * φ⁻¹ ^ 2 := by ring
              _ = φ⁻¹ * (1 - φ⁻¹) := by rw [hsq]
              _ = 2 * φ⁻¹ - 1 := by linarith [hsq]
          linarith [phi_sub_inv, phi_lt_162]
        have hJ_le_X : Real.sqrt 5 * (J : ℝ) ≤ X + φ⁻¹ ^ 3 := by
          have hnn : 0 ≤ (X + φ⁻¹ ^ 3) / Real.sqrt 5 := by
            have : 0 ≤ X := by
              have : 0 ≤ vm := by unfold vm Vmax; split_ifs <;> positivity
              positivity
            positivity
          have hfl_nn : 0 ≤ ⌊(X + φ⁻¹ ^ 3) / Real.sqrt 5⌋ := Int.floor_nonneg.mpr hnn
          have hJ_le_fl : (J : ℝ) ≤ (⌊(X + φ⁻¹ ^ 3) / Real.sqrt 5⌋ : ℝ) := by
            have : (J : ℤ) ≤ ⌊(X + φ⁻¹ ^ 3) / Real.sqrt 5⌋ := by
              have : (Jmax1 : ℤ) = ⌊(X + φ⁻¹ ^ 3) / Real.sqrt 5⌋ := Int.toNat_of_nonneg hfl_nn
              omega
            exact_mod_cast this
          have h1 : (J : ℝ) ≤ (X + φ⁻¹ ^ 3) / Real.sqrt 5 := le_trans hJ_le_fl (Int.floor_le _)
          have := (le_div_iff₀ sqrt5_pos).mp h1
          linarith
        have hrhs_nn : 0 ≤ X + (5 : ℝ) / 4 - Real.sqrt 5 * (J : ℝ) := by linarith
        refine ⟨hfinJ, le_trans hcardJ (max_le hrhs_nn ?_)⟩
        -- If Slice J is empty, actually b - a + 1 might fail if J > F_{m+4-bp}; check J <= F_{m+4-bp}!
        by_cases hJF4 : J ≤ Nat.fib (m + 4 - bp.toNat)
        · have hK2_cast : K2R = (Nat.fib (m + 4 - bp.toNat) : ℝ) - (J : ℝ) :=
            Nat.cast_sub hJF4
          have hfib4 : (Nat.fib (m + 4 - bp.toNat) : ℝ) * Real.sqrt 5 =
              φ ^ (m + 4 - bp.toNat) - ψ ^ (m + 4 - bp.toNat) := by
            rw [Real.coe_fib_eq, div_mul_cancel₀ _ sqrt5_ne_zero]
          have hpsi4 : |ψ ^ (m + 4 - bp.toNat)| ≤ φ⁻¹ ^ 3 :=
            pow_abs_psi_le 3 (m + 4 - bp.toNat) (by cases bp <;> simp <;> omega)
          have hdiff : b - a = Real.sqrt 5 * K2R - φ ^ (m + 4 - bp.toNat) + X := by
            simp only [b, a]; linear_combination K2R * phi_sq_sub_inv_sq
          rw [hdiff, hK2_cast]
          have hpsi_lo : -ψ ^ (m + 4 - bp.toNat) ≤ φ⁻¹ ^ 3 := by
            have := (abs_le.mp hpsi4).1; linarith
          linarith [hfib4, hpsi_lo, hphi3_lt]
        · -- Then K2R = 0, so b = -φ^(m+4-bp) < 0 and a = -X, wait: Slice J is EMPTY!
          -- Simpler: just prove directly Slice J = ∅ in this branch? Wait: we already moved past hcardJ!
          -- Even easier: show b - a = -φ^(m+4-bp) + X <= X - √5 * J? Wait: F_{m+4-bp} < J, so
          -- φ^(m+4-bp) = √5 * F_{m+4-bp} + ψ^(m+4-bp) ≤ √5 * J, oops wrong direction!
          -- No problem: prove hSlice_fin_b1 directly by `by_cases hJF4` BEFORE `le_trans hcardJ`!
          exfalso
          -- Actually we know J <= Jmax2 <= (F_{m+2-bp} + 1/3)/φ^2 < F_{m+2-bp} <= F_{m+4-bp}!!
          have hJ_le2 : J ≤ Jmax2 := le_trans (Finset.mem_Icc.mp hJ).2 (Nat.min_le_right _ _)
          have hnn2 : 0 ≤ (F + (1 : ℝ) / 3) / φ ^ 2 := by positivity
          have hfl2 : (J : ℝ) ≤ (F + (1 : ℝ) / 3) / φ ^ 2 := by
            have hfl_nn : 0 ≤ ⌊(F + (1 : ℝ) / 3) / φ ^ 2⌋ := Int.floor_nonneg.mpr hnn2
            have : (J : ℤ) ≤ ⌊(F + (1 : ℝ) / 3) / φ ^ 2⌋ := by
              have : (Jmax2 : ℤ) = ⌊(F + (1 : ℝ) / 3) / φ ^ 2⌋ := Int.toNat_of_nonneg hfl_nn
              omega
            exact le_trans (by exact_mod_cast this) (Int.floor_le _)
          have hF_le : (F + (1 : ℝ) / 3) / φ ^ 2 < (Nat.fib (m + 4 - bp.toNat) : ℝ) := by
            rw [div_lt_iff₀ (sq_pos_of_pos phi_pos)]
            have hF1 : (1 : ℝ) ≤ (Nat.fib (m + 4 - bp.toNat) : ℝ) := by
              have : 1 ≤ Nat.fib (m + 4 - bp.toNat) := Nat.fib_pos.mpr (by cases bp <;> simp <;> omega)
              exact_mod_cast this
            have hFmono : F ≤ (Nat.fib (m + 4 - bp.toNat) : ℝ) := by
              dsimp only [F]
              exact_mod_cast Nat.fib_mono (by cases bp <;> simp <;> omega)
            have hsq := phi_sq_eq
            nlinarith [phi_gt_16]
          have : (J : ℝ) < (Nat.fib (m + 4 - bp.toNat) : ℝ) := lt_of_le_of_lt hfl2 hF_le
          have : J < Nat.fib (m + 4 - bp.toNat) := by exact_mod_cast this
          omega
      have hSlice_b2 : ∀ J ∈ Finset.Icc 1 Jmax,
          ((Slice J).ncard : ℝ) ≤ F + (4 : ℝ) / 3 - φ ^ 2 * (J : ℝ) := by
        intro J hJ
        have hJ_le2 : J ≤ Jmax2 := le_trans (Finset.mem_Icc.mp hJ).2 (Nat.min_le_right _ _)
        have hsubJ : Slice J ⊆ {K : ℕ | (-1 : ℝ) < (K : ℝ) ∧ (K : ℝ) ≤ F - φ ^ 2 * (J : ℝ) + (1 : ℝ) / 3} :=
          fun K hK => ⟨by linarith [Nat.cast_nonneg (α := ℝ) K], hK.2.2.2.1⟩
        -- Even tighter: 0 <= K <= b => Finset.Icc 0 ⌊b⌋.toNat has card <= b + 1!
        set b : ℝ := F - φ ^ 2 * (J : ℝ) + (1 : ℝ) / 3
        have hb_nn : 0 ≤ b := by
          have hnn2 : 0 ≤ (F + (1 : ℝ) / 3) / φ ^ 2 := by positivity
          have hfl_nn : 0 ≤ ⌊(F + (1 : ℝ) / 3) / φ ^ 2⌋ := Int.floor_nonneg.mpr hnn2
          have hJ_le_fl : (J : ℝ) ≤ (F + (1 : ℝ) / 3) / φ ^ 2 := by
            have : (J : ℤ) ≤ ⌊(F + (1 : ℝ) / 3) / φ ^ 2⌋ := by
              have : (Jmax2 : ℤ) = ⌊(F + (1 : ℝ) / 3) / φ ^ 2⌋ := Int.toNat_of_nonneg hfl_nn
              omega
            exact le_trans (by exact_mod_cast this) (Int.floor_le _)
          have h1 := (le_div_iff₀ (sq_pos_of_pos phi_pos)).mp hJ_le_fl
          dsimp only [b]; linarith
        have hsub0 : Slice J ⊆ (Finset.Icc 0 ⌊b⌋.toNat : Set ℕ) := by
          intro K hK
          simp only [Finset.mem_coe, Finset.mem_Icc, Nat.zero_le, true_and]
          have : (K : ℤ) ≤ ⌊b⌋ := Int.le_floor.mpr (by exact_mod_cast hK.2.2.2.1)
          omega
        have hcard : ((Slice J).ncard : ℝ) ≤ (⌊b⌋.toNat : ℝ) + 1 := by
          have h1 : (Slice J).ncard ≤ ⌊b⌋.toNat + 1 :=
            (Set.ncard_le_ncard hsub0 (Finset.Icc 0 ⌊b⌋.toNat).finite_toSet).trans (by
              rw [Set.ncard_coe_finset, Nat.card_Icc]; omega)
          exact_mod_cast h1
        have hfl_eq : (⌊b⌋.toNat : ℝ) = (⌊b⌋ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hb_nn)
        rw [hfl_eq] at hcard
        have hfl_le : (⌊b⌋ : ℝ) ≤ F - φ ^ 2 * (J : ℝ) + (1 : ℝ) / 3 := Int.floor_le b
        linarith
      have hUfin : (⋃ J ∈ Finset.Icc 1 Jmax, (fun K => (K, J)) '' Slice J).Finite :=
        (Finset.Icc 1 Jmax).finite_toSet.biUnion fun J hJ => (hSlice_fin_b1 J hJ).1.image _
      have hS2_fin : (S2_idx bp m).Finite := hUfin.subset hsub
      have hS2_sum : ((S2_idx bp m).ncard : ℝ) ≤ ∑ J ∈ Finset.Icc 1 Jmax, ((Slice J).ncard : ℝ) := by
        have hbiU : (⋃ J ∈ Finset.Icc 1 Jmax, (fun K => (K, J)) '' Slice J).ncard ≤
            ∑ J ∈ Finset.Icc 1 Jmax, (Slice J).ncard := by
          have hgen : ∀ (s : Finset ℕ), (∀ J ∈ s, (Slice J).Finite) →
              (⋃ J ∈ s, (fun K => (K, J)) '' Slice J).ncard ≤ ∑ J ∈ s, (Slice J).ncard := by
            intro s hs
            induction s using Finset.induction with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.sum_insert ha]
              have hEq : (⋃ J ∈ insert a s, (fun K => (K, J)) '' Slice J) =
                  ((fun K => (K, a)) '' Slice a) ∪ (⋃ J ∈ s, (fun K => (K, J)) '' Slice J) := by
                ext x; simp
              rw [hEq]
              calc _ ≤ ((fun K => (K, a)) '' Slice a).ncard +
                    (⋃ J ∈ s, (fun K => (K, J)) '' Slice J).ncard := Set.ncard_union_le _ _
                _ ≤ (Slice a).ncard + ∑ J ∈ s, (Slice J).ncard :=
                    Nat.add_le_add (Set.ncard_image_le (hs a (Finset.mem_insert_self a s)))
                      (ih fun J hJ => hs J (Finset.mem_insert_of_mem hJ))
          exact hgen _ (fun J hJ => (hSlice_fin_b1 J hJ).1)
        exact_mod_cast (Set.ncard_le_ncard hsub hUfin).trans hbiU
      refine ⟨hS2_fin, le_min ?_ ?_⟩
      · have h1 := le_trans hS2_sum (Finset.sum_le_sum fun J hJ => (hSlice_fin_b1 J hJ).2)
        have h2 := sum_linear_le_sq (X + (5 : ℝ) / 4) (Real.sqrt 5) sqrt5_pos Jmax
        have h3 : (X + (5 : ℝ) / 4 - Real.sqrt 5 / 2) ≤ X + (1 : ℝ) / 5 := by
          have hs5_gt : (21 : ℝ) / 10 < Real.sqrt 5 := by nlinarith [sqrt5_sq, sqrt5_pos]
          linarith
        have h4 : 0 ≤ X + (5 : ℝ) / 4 - Real.sqrt 5 / 2 := by
          have : 0 ≤ X := by
            have : 0 ≤ vm := by unfold vm Vmax; split_ifs <;> positivity
            positivity
          have hs5_lt : Real.sqrt 5 < (5 : ℝ) / 2 := by nlinarith [sqrt5_sq, sqrt5_pos]
          linarith
        have h5 : (X + (5 : ℝ) / 4 - Real.sqrt 5 / 2) ^ 2 ≤ (X + (1 : ℝ) / 5) ^ 2 :=
          sq_le_sq' (by linarith) h3
        exact le_trans (le_trans h1 h2) (div_le_div_of_nonneg_right h5 (by positivity))
      · have h1 := le_trans hS2_sum (Finset.sum_le_sum fun J hJ => hSlice_b2 J hJ)
        have h2 := sum_linear_le_sq (F + (4 : ℝ) / 3) (φ ^ 2) (sq_pos_of_pos phi_pos) Jmax
        have h3 : F + (4 : ℝ) / 3 - φ ^ 2 / 2 ≤ F + (1 : ℝ) / 20 := by
          have hsq := phi_sq_eq
          linarith [phi_gt_16]
        have h4 : 0 ≤ F + (4 : ℝ) / 3 - φ ^ 2 / 2 := by
          have : 0 ≤ F := Nat.cast_nonneg _
          have hsq := phi_sq_eq
          linarith [phi_lt_162]
        have h5 : (F + (4 : ℝ) / 3 - φ ^ 2 / 2) ^ 2 ≤ (F + (1 : ℝ) / 20) ^ 2 :=
          sq_le_sq' (by linarith) h3
        exact le_trans (le_trans h1 h2) (div_le_div_of_nonneg_right h5 (by positivity))
  -- Now surject U2 onto Lang n '' Q2!
  set U2 : Set (Bool × ℕ × ℕ × ℕ) :=
    ⋃ bp ∈ ({false, true} : Finset Bool), ⋃ m ∈ Finset.range M,
      (fun p : ℕ × ℕ => (bp, m, p.1, p.2)) '' S2_idx bp m
  have hU2_fin : U2.Finite :=
    ({false, true} : Finset Bool).finite_toSet.biUnion fun bp _ =>
      (Finset.range M).finite_toSet.biUnion fun m _ =>
        (hS2_card bp m).1.image _
  have hU2_card : (U2.ncard : ℝ) ≤ ∑ bp ∈ ({false, true} : Finset Bool), ∑ m ∈ Finset.range M, b2Term n bp m := by
    have hbiUnion_le : ∀ {α β : Type} (s : Finset α) (g : α → Set β),
        (∀ a ∈ s, (g a).Finite) → (⋃ a ∈ s, g a).ncard ≤ ∑ a ∈ s, (g a).ncard := by
      intro α β s g hfin
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        have hEq : (⋃ x ∈ insert a s, g x) = g a ∪ (⋃ x ∈ s, g x) := by ext y; simp
        rw [hEq]
        calc (g a ∪ ⋃ x ∈ s, g x).ncard
            ≤ (g a).ncard + (⋃ x ∈ s, g x).ncard := Set.ncard_union_le _ _
          _ ≤ (g a).ncard + ∑ x ∈ s, (g x).ncard :=
              Nat.add_le_add_left (ih (fun x hx => hfin x (Finset.mem_insert_of_mem hx))) _
    have h1 : U2.ncard ≤ ∑ bp ∈ ({false, true} : Finset Bool),
        (⋃ m ∈ Finset.range M, (fun p : ℕ × ℕ => (bp, m, p.1, p.2)) '' S2_idx bp m).ncard :=
      hbiUnion_le ({false, true} : Finset Bool)
        (fun bp => ⋃ m ∈ Finset.range M, (fun p : ℕ × ℕ => (bp, m, p.1, p.2)) '' S2_idx bp m)
        (fun bp _ => (Finset.range M).finite_toSet.biUnion fun m _ => (hS2_card bp m).1.image _)
    have h2 : ∀ bp : Bool,
        (⋃ m ∈ Finset.range M, (fun p : ℕ × ℕ => (bp, m, p.1, p.2)) '' S2_idx bp m).ncard ≤
          ∑ m ∈ Finset.range M, (S2_idx bp m).ncard := by
      intro bp
      calc _ ≤ ∑ m ∈ Finset.range M, ((fun p : ℕ × ℕ => (bp, m, p.1, p.2)) '' S2_idx bp m).ncard :=
            hbiUnion_le _ _ (fun m _ => (hS2_card bp m).1.image _)
        _ ≤ ∑ m ∈ Finset.range M, (S2_idx bp m).ncard :=
            Finset.sum_le_sum fun m _ => Set.ncard_image_le (hS2_card bp m).1
    have h3 : U2.ncard ≤ ∑ bp ∈ ({false, true} : Finset Bool), ∑ m ∈ Finset.range M, (S2_idx bp m).ncard :=
      le_trans h1 (Finset.sum_le_sum fun bp _ => h2 bp)
    have h3R : (U2.ncard : ℝ) ≤ ∑ bp ∈ ({false, true} : Finset Bool), ∑ m ∈ Finset.range M, ((S2_idx bp m).ncard : ℝ) := by
      exact_mod_cast h3
    exact le_trans h3R (Finset.sum_le_sum fun bp _ => Finset.sum_le_sum fun m _ => (hS2_card bp m).2)
  set f2 : Bool × ℕ × ℕ × ℕ → Set (List (Bool × Bool)) := fun p =>
    if h : ∃ q ∈ Q2, q.2.1 = p.1 ∧
        (p.2.1, p.2.2.1) ∈ AccSet p.1 q.2.2.1 q.2.2.2 ∧
        (p.2.1 + 2, Nat.fib (p.2.1 + 4 - p.1.toNat) - p.2.2.2) ∈ AccSet p.1 q.2.2.1 q.2.2.2
    then Lang n h.choose
    else ∅
  have hQ2_sub : Lang n '' Q2 ⊆ f2 '' U2 := by
    rintro L ⟨⟨ap, bp, c1, c0⟩, ⟨hq, hnotss⟩, rfl⟩
    have hex_m : ∃ m : ℕ, ∃ K : ℕ, (m, K) ∈ AccSet bp c1 c0 := hQ_acc_ne _ hq
    set m := Nat.find hex_m
    obtain ⟨K, hacc1⟩ := Nat.find_spec hex_m
    have hmin : ∀ m' K', (m', K') ∈ AccSet bp c1 c0 → m ≤ m' :=
      fun m' K' h' => Nat.find_min' hex_m ⟨K', h'⟩
    have hex_gt : ∃ m' K', (m', K') ∈ AccSet bp c1 c0 ∧ m < m' := by
      -- Since AccSet is not subsingleton, there exist two distinct pairs; at least one has first coord != m!
      have hne2 : ∃ p1 ∈ AccSet bp c1 c0, ∃ p2 ∈ AccSet bp c1 c0, p1 ≠ p2 := by
        by_contra hall
        push Not at hall
        exact hnotss hall
      rcases hne2 with ⟨⟨m1, K1⟩, hp1, ⟨m2, K2⟩, hp2, hne⟩
      have hsame_m : ∀ k a b, (k, a) ∈ AccSet bp c1 c0 → (k, b) ∈ AccSet bp c1 c0 → a = b := by
        intro k a b ha hb
        have h1 := (accSet_spec ha).2.1
        have h2 := (accSet_spec hb).2.1
        omega
      by_cases hm1 : m1 = m
      · have hm2 : m2 ≠ m := by
          intro h2; subst hm1; subst h2
          exact hne (Prod.ext rfl (hsame_m m K1 K2 hp1 hp2))
        exact ⟨m2, K2, hp2, lt_of_le_of_ne (hmin m2 K2 hp2) (Ne.symm hm2)⟩
      · exact ⟨m1, K1, hp1, lt_of_le_of_ne (hmin m1 K1 hp1) (Ne.symm hm1)⟩
    rcases hex_gt with ⟨m', K', hacc', hlt'⟩
    obtain ⟨K2, hacc2⟩ := tail_consec hq.2.2 hacc1 hacc' hlt'
    have hmM := hm_lt_M _ hq m K hacc1
    obtain ⟨hev, hodd, _⟩ := tail_parity_and_J hq.2.2 hacc1
    have hVb := reachable_VBounds n hn0 hq.1
    have hVlt := V_abs_le_Vmax n ap bp c1 c0 m hVb hev hodd
    obtain ⟨_, _, hJ1, hJub, hKU, hKF, hKV⟩ := tail_KJ_identities hq.2.2 hacc1 hacc2
    set J := Nat.fib (m + 4 - bp.toNat) - K2
    have hlt2 : K2 < Nat.fib (m + 4 - bp.toNat) := by
      have := (accSet_spec hacc2).1
      have hidx : m + 2 + 2 - bp.toNat = m + 4 - bp.toNat := by omega
      rwa [hidx] at this
    have hK2_eq : Nat.fib (m + 4 - bp.toNat) - J = K2 := by omega
    have hmem2 : (K, J) ∈ S2_idx bp m := by
      refine ⟨hJ1, Nat.sub_le _ _, ?_, hKF, ?_, ?_⟩
      · have := mul_le_mul_of_nonneg_right (le_of_lt hVlt) (le_of_lt (phi_inv_pow_pos (m + 3)))
        linarith
      · rw [hK2_eq]
        have := mul_lt_mul_of_pos_right hVlt (phi_inv_pow_pos (m + 3))
        linarith
      · rw [hK2_eq]; exact hKU
    have hpU : (bp, m, K, J) ∈ U2 := by
      simp only [U2, Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton, Finset.mem_range,
        Set.mem_image]
      exact ⟨bp, by cases bp <;> simp, m, hmM, (K, J), hmem2, rfl⟩
    have hex : ∃ q ∈ Q2, q.2.1 = bp ∧ (m, K) ∈ AccSet bp q.2.2.1 q.2.2.2 ∧
        (m + 2, Nat.fib (m + 4 - bp.toNat) - J) ∈ AccSet bp q.2.2.1 q.2.2.2 :=
      ⟨(ap, bp, c1, c0), ⟨hq, hnotss⟩, rfl, hacc1, by rwa [hK2_eq]⟩
    refine ⟨(bp, m, K, J), hpU, ?_⟩
    simp only [f2, hex, ↓reduceDIte]
    have hspec := hex.choose_spec
    rcases hcheq : hex.choose with ⟨ap', bp', c1', c0'⟩
    rw [hcheq] at hspec
    rcases hspec with ⟨⟨hq', _⟩, hbp', hacc1', hacc2'⟩
    simp only at hbp' hacc1' hacc2'
    rw [hbp'] at hq' ⊢
    rw [hK2_eq] at hacc2'
    have h1eq : (Nat.fib (m + 1) : ℤ) * c1' + (Nat.fib m : ℤ) * c0' =
        (Nat.fib (m + 1) : ℤ) * c1 + (Nat.fib m : ℤ) * c0 := by
      rw [(accSet_spec hacc1').2.1, (accSet_spec hacc1).2.1]
    have h2eq : (Nat.fib (m + 3) : ℤ) * c1' + (Nat.fib (m + 2) : ℤ) * c0' =
        (Nat.fib (m + 3) : ℤ) * c1 + (Nat.fib (m + 2) : ℤ) * c0 := by
      have s1 := (accSet_spec hacc2').2.1
      have s2 := (accSet_spec hacc2).2.1
      simpa using s1.trans s2.symm
    obtain ⟨hc1, hc0⟩ := tail_unique_from_consec m c1' c0' c1 c0 h1eq h2eq
    subst hc1; subst hc0
    have hVb' := reachable_VBounds n hn0 hq'.1
    exact tail_lang_eq_of_accSet_eq n hn ap' bp ap bp c1' c0' c1' c0'
      hq'.2.2 (lt_of_le_of_lt (vLo_universal n ap' bp) hVb'.1) (lt_of_lt_of_le hVb'.2 (vHi_universal n ap' bp))
      hq.2.2 (lt_of_le_of_lt (vLo_universal n ap bp) hVb.1) (lt_of_lt_of_le hVb.2 (vHi_universal n ap bp))
      rfl
  have hQ2_fin : (Lang n '' Q2).Finite := (hU2_fin.image f2).subset hQ2_sub
  have hQ2_card : ((Lang n '' Q2).ncard : ℝ) ≤
      ∑ bp ∈ ({false, true} : Finset Bool), ∑ m ∈ Finset.range M, b2Term n bp m := by
    have h1 : (Lang n '' Q2).ncard ≤ U2.ncard :=
      (Set.ncard_le_ncard hQ2_sub (hU2_fin.image f2)).trans (Set.ncard_image_le hU2_fin)
    exact le_trans (by exact_mod_cast h1) hU2_card
  have hTail_fin : (TailLangs n).Finite := (hQ1_fin.union hQ2_fin).subset hsplit
  have hTail_card : ((TailLangs n).ncard : ℝ) ≤ ((Lang n '' Q1).ncard : ℝ) + ((Lang n '' Q2).ncard : ℝ) := by
    have h1 := (Set.ncard_le_ncard hsplit (hQ1_fin.union hQ2_fin)).trans (Set.ncard_union_le _ _)
    exact_mod_cast h1
  refine ⟨hTail_fin, le_trans hTail_card ?_⟩
  have hsum_add : ∑ bp ∈ ({false, true} : Finset Bool), ∑ m ∈ Finset.range M, (b1Term n bp m + b2Term n bp m) =
      (∑ bp ∈ ({false, true} : Finset Bool), ∑ m ∈ Finset.range M, b1Term n bp m) +
      (∑ bp ∈ ({false, true} : Finset Bool), ∑ m ∈ Finset.range M, b2Term n bp m) := by
    simp [Finset.sum_add_distrib]
  linarith [hQ1_card, hQ2_card, hsum_add]

/-! ### Geometric sum lemma and closed-form real tail bound -/

lemma sum_min_geom (r : ℝ) (hr : 1 < r) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (N : ℕ) :
    ∑ k ∈ Finset.range N, min (A * r ^ k) (B / r ^ k) ≤
      ((r + 1) / (r - 1)) * Real.sqrt (A * B) := by
  have hr0 : 0 < r := by linarith
  have hrm1 : 0 < r - 1 := by linarith
  -- Auxiliary geometric tail sum: ∑_{j=0}^{m-1} (1 / r)^j <= r / (r - 1)
  have hgeom : ∀ m : ℕ, ∑ j ∈ Finset.range m, (r⁻¹) ^ j ≤ r / (r - 1) := by
    intro m
    have hne : r⁻¹ ≠ 1 := ne_of_lt (inv_lt_one_of_one_lt₀ hr)
    rw [geom_sum_eq hne]
    have hpos : 0 < 1 - r⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hr)
    have hrew : (r⁻¹ ^ m - 1) / (r⁻¹ - 1) = (1 - r⁻¹ ^ m) / (1 - r⁻¹) := by
      rw [← neg_div_neg_eq]
      congr 1 <;> ring
    rw [hrew]
    have h1 : (1 - r⁻¹ ^ m) / (1 - r⁻¹) ≤ 1 / (1 - r⁻¹) :=
      div_le_div_of_nonneg_right (by linarith [pow_nonneg (inv_nonneg.mpr (le_of_lt hr0)) m]) (le_of_lt hpos)
    have h2 : 1 / (1 - r⁻¹) = r / (r - 1) := by
      field_simp [ne_of_gt hr0, ne_of_gt hrm1]
    linarith
  set S : ℝ := Real.sqrt (A * B)
  have hSpos : 0 < S := Real.sqrt_pos.mpr (mul_pos hA hB)
  have hSsq : S ^ 2 = A * B := Real.sq_sqrt (le_of_lt (mul_pos hA hB))
  -- Split Finset.range N into I1 = {k < N | A * r^k ≤ S} and I2 = {k < N | S < A * r^k}!
  -- Note: for k ∈ I1, min <= A * r^k <= S; for k ∈ I2, min <= B / r^k < S!
  -- Actually even simpler: find the first k0 with S < A * r^k0 (or k0 = N if none)!
  classical
  set k0 : ℕ := if h : ∃ k < N, S < A * r ^ k then Nat.find h else N
  have hk0_le : k0 ≤ N := by
    simp only [k0]; split_ifs with h
    · exact le_of_lt (Nat.find_spec h).1
    · exact le_refl N
  have hsplit_sum : ∑ k ∈ Finset.range N, min (A * r ^ k) (B / r ^ k) =
      (∑ k ∈ Finset.range k0, min (A * r ^ k) (B / r ^ k)) +
      (∑ j ∈ Finset.range (N - k0), min (A * r ^ (k0 + j)) (B / r ^ (k0 + j))) := by
    have h1 := Finset.sum_range_add (fun k => min (A * r ^ k) (B / r ^ k)) k0 (N - k0)
    have hadd : k0 + (N - k0) = N := Nat.add_sub_of_le hk0_le
    rwa [hadd] at h1
  rw [hsplit_sum]
  -- Case 1: k0 = 0 (then all terms are in second half with B / r^0 <= S)
  -- Case 2: k0 = N (then all terms are in first half with A * r^(N-1) <= S)
  -- Case 3: 0 < k0 < N (then u = A * r^(k0-1) / S ≤ 1, v = (B / r^k0) / S ≤ 1, u * v = 1 / r!)
  have hleft_le : ∀ (u : ℝ), (0 < k0 → A * r ^ (k0 - 1) = u * S) → (k0 = 0 → u = 0) →
      ∑ k ∈ Finset.range k0, min (A * r ^ k) (B / r ^ k) ≤ u * S * (r / (r - 1)) := by
    intro u hu1 hu0
    cases hk : k0 with
    | zero =>
      simp [hu0 hk]
    | succ m =>
      have hterm : ∀ k ∈ Finset.range (m + 1),
          min (A * r ^ k) (B / r ^ k) ≤ u * S * (r⁻¹) ^ (m - k) := by
        intro k hkmem
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkmem)
        have h1 : min (A * r ^ k) (B / r ^ k) ≤ A * r ^ k := min_le_left _ _
        have h2 : A * r ^ k = (A * r ^ m) * (r⁻¹) ^ (m - k) := by
          have hadd : k + (m - k) = m := Nat.add_sub_of_le hkm
          calc A * r ^ k = A * r ^ k * (r ^ (m - k) * (r⁻¹) ^ (m - k)) := by
                rw [← mul_pow, mul_inv_cancel₀ (ne_of_gt hr0), one_pow, mul_one]
            _ = A * (r ^ k * r ^ (m - k)) * (r⁻¹) ^ (m - k) := by ring
            _ = (A * r ^ m) * (r⁻¹) ^ (m - k) := by rw [← pow_add, hadd]
        have hm_eq : A * r ^ m = u * S := by
          have := hu1 (by omega)
          simpa [hk] using this
        rw [hm_eq] at h2
        linarith
      calc ∑ k ∈ Finset.range (m + 1), min (A * r ^ k) (B / r ^ k)
          ≤ ∑ k ∈ Finset.range (m + 1), u * S * (r⁻¹) ^ (m - k) := Finset.sum_le_sum hterm
        _ = u * S * ∑ k ∈ Finset.range (m + 1), (r⁻¹) ^ (m - k) := by rw [Finset.mul_sum]
        _ = u * S * ∑ j ∈ Finset.range (m + 1), (r⁻¹) ^ j := by
            congr 1
            rw [← Finset.sum_range_reflect (fun j => (r⁻¹) ^ j) (m + 1)]
            simp only [Nat.add_sub_cancel]
        _ ≤ u * S * (r / (r - 1)) := by
            have hu_nn : 0 ≤ u * S := by
              have := hu1 (by omega)
              rw [← this]; positivity
            exact mul_le_mul_of_nonneg_left (hgeom (m + 1)) hu_nn
  have hright_le : ∀ (v : ℝ), (k0 < N → B / r ^ k0 = v * S) → (k0 = N → v = 0) →
      ∑ j ∈ Finset.range (N - k0), min (A * r ^ (k0 + j)) (B / r ^ (k0 + j)) ≤
        v * S * (r / (r - 1)) := by
    intro v hv1 hv0
    by_cases hlt : k0 < N
    · have hterm : ∀ j ∈ Finset.range (N - k0),
          min (A * r ^ (k0 + j)) (B / r ^ (k0 + j)) ≤ v * S * (r⁻¹) ^ j := by
        intro j _
        have h1 : min (A * r ^ (k0 + j)) (B / r ^ (k0 + j)) ≤ B / r ^ (k0 + j) := min_le_right _ _
        have h2 : B / r ^ (k0 + j) = (B / r ^ k0) * (r⁻¹) ^ j := by
          rw [pow_add, inv_pow]; field_simp [ne_of_gt hr0]
        rw [hv1 hlt] at h2
        linarith
      calc ∑ j ∈ Finset.range (N - k0), min (A * r ^ (k0 + j)) (B / r ^ (k0 + j))
          ≤ ∑ j ∈ Finset.range (N - k0), v * S * (r⁻¹) ^ j := Finset.sum_le_sum hterm
        _ = v * S * ∑ j ∈ Finset.range (N - k0), (r⁻¹) ^ j := by rw [Finset.mul_sum]
        _ ≤ v * S * (r / (r - 1)) := by
            have hv_nn : 0 ≤ v * S := by
              rw [← hv1 hlt]; positivity
            exact mul_le_mul_of_nonneg_left (hgeom (N - k0)) hv_nn
    · have heq : k0 = N := by omega
      simp [heq, hv0 heq]
  set u : ℝ := if k0 = 0 then 0 else (A * r ^ (k0 - 1)) / S
  set v : ℝ := if k0 = N then 0 else (B / r ^ k0) / S
  have hl := hleft_le u (fun h => by simp [u, ne_of_gt h, div_mul_cancel₀ _ (ne_of_gt hSpos)])
    (fun h => by simp [u, h])
  have hr_sum := hright_le v (fun h => by simp [v, ne_of_lt h, div_mul_cancel₀ _ (ne_of_gt hSpos)])
    (fun h => by simp [v, h])
  have hu_le1 : u ≤ 1 := by
    simp only [u]; split_ifs with h0
    · norm_num
    · rw [div_le_one hSpos]
      by_cases hex : ∃ k < N, S < A * r ^ k
      · have hk0_def : k0 = Nat.find hex := by simp [k0, hex]
        have hlt_k0 : k0 - 1 < Nat.find hex := by omega
        have hnot := Nat.find_min hex hlt_k0
        push Not at hnot
        exact hnot (by omega)
      · push Not at hex
        exact hex (k0 - 1) (by omega)
  have hv_le1 : v ≤ 1 := by
    simp only [v]; split_ifs with hN
    · norm_num
    · rw [div_le_one hSpos]
      have hex : ∃ k < N, S < A * r ^ k := by
        by_contra hno
        have : k0 = N := by simp [k0, hno]
        exact hN this
      have hk0_spec : k0 < N ∧ S < A * r ^ k0 := by
        have hk0_def : k0 = Nat.find hex := by simp [k0, hex]
        rw [hk0_def]; exact Nat.find_spec hex
      rw [div_le_iff₀ (pow_pos hr0 k0)]
      nlinarith [hk0_spec.2, hSsq]
  have huv_sum : u + v ≤ 1 + 1 / r := by
    by_cases h0 : k0 = 0
    · simp only [u, h0, ↓reduceIte, zero_add]
      have : 0 < 1 / r := div_pos zero_lt_one hr0
      linarith
    · by_cases hN : k0 = N
      · simp only [v, hN, ↓reduceIte, add_zero]
        have : 0 < 1 / r := div_pos zero_lt_one hr0
        linarith
      · have huv_prod : u * v = 1 / r := by
          simp only [u, v, h0, hN, ↓reduceIte]
          have hpow : r ^ k0 = r ^ (k0 - 1) * r := by
            have : k0 = (k0 - 1) + 1 := by omega
            conv_lhs => rw [this, pow_succ]
          rw [hpow]
          have hS2 : S * S = A * B := by rw [← sq, hSsq]
          field_simp [ne_of_gt hSpos, ne_of_gt hr0, ne_of_gt (pow_pos hr0 (k0 - 1))]
          linear_combination -hS2
        have h1uv : 0 ≤ (1 - u) * (1 - v) := mul_nonneg (by linarith) (by linarith)
        linarith
  have hcombine : (u + v) * (r / (r - 1)) ≤ (r + 1) / (r - 1) := by
    have h1 : (1 + 1 / r) * (r / (r - 1)) = (r + 1) / (r - 1) := by
      field_simp [ne_of_gt hr0, ne_of_gt hrm1]
    have h2 := mul_le_mul_of_nonneg_right huv_sum (div_nonneg (le_of_lt hr0) (le_of_lt hrm1))
    linarith
  have hmulS := mul_le_mul_of_nonneg_right hcombine (le_of_lt hSpos)
  linarith

/-! ### Stage 3B-2: Closed-form real tail bound and Fibonacci-block discrepancy -/

lemma sum_range_two_mul (f : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Finset.range (2 * N), f m =
      ∑ k ∈ Finset.range N, f (2 * k) + ∑ k ∈ Finset.range N, f (2 * k + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

lemma min_add_sq_le (a b d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    min ((a + d) ^ 2) ((b + d) ^ 2) ≤ min (a ^ 2) (b ^ 2) + 2 * d * min a b + d ^ 2 := by
  have h1 : min (a + d) (b + d) = min a b + d := min_add_add_right a b d
  have h2 : min ((a + d) ^ 2) ((b + d) ^ 2) = (min (a + d) (b + d)) ^ 2 := by
    rcases le_total a b with hab | hba
    · have had : a + d ≤ b + d := by linarith
      have hsq : (a + d) ^ 2 ≤ (b + d) ^ 2 := sq_le_sq' (by linarith) had
      rw [min_eq_left had, min_eq_left hsq]
    · have hbd : b + d ≤ a + d := by linarith
      have hsq : (b + d) ^ 2 ≤ (a + d) ^ 2 := sq_le_sq' (by linarith) hbd
      rw [min_eq_right hbd, min_eq_right hsq]
  have h3 : (min a b) ^ 2 = min (a ^ 2) (b ^ 2) := by
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, min_eq_left (sq_le_sq' (by linarith) hab)]
    · rw [min_eq_right hba, min_eq_right (sq_le_sq' (by linarith) hba)]
  rw [h2, h1, ← h3]; ring_nf; linarith

lemma fib_real_le_phi_pow_add (r : ℕ) : (Nat.fib r : ℝ) ≤ (φ ^ r + 1) / Real.sqrt 5 := by
  rw [Real.coe_fib_eq]
  have hpsi : |ψ ^ r| ≤ 1 := by simpa using pow_abs_psi_le 0 r (Nat.zero_le r)
  have h1 : -ψ ^ r ≤ 1 := by have := (abs_le.mp hpsi).1; linarith
  exact div_le_div_of_nonneg_right (by linarith) (le_of_lt sqrt5_pos)

lemma phi_sq_ratio_eq : (φ ^ 2 + 1) / (φ ^ 2 - 1) = Real.sqrt 5 := by
  have hsq := phi_sq_eq
  have hne : φ ^ 2 - 1 ≠ 0 := by nlinarith [phi_gt_one]
  rw [div_eq_iff hne]
  have h1 : φ ^ 2 - 1 = φ := by linarith
  rw [h1]
  have h2 : φ * (φ + φ⁻¹) = φ ^ 2 + 1 := by
    calc φ * (φ + φ⁻¹) = φ ^ 2 + φ * φ⁻¹ := by ring
      _ = φ ^ 2 + 1 := by rw [phi_mul_inv]
  rw [phi_add_inv] at h2
  linarith

lemma b1_branch_le (n t : ℕ) (hn : 2 ≤ n) (bp odd : Bool) :
    let vm := Vmax n bp odd
    let p : ℕ := if odd then 1 else 0
    ∑ k ∈ Finset.range (t + 2), b1Term n bp (2 * k + p) ≤
      Real.sqrt (vm * φ ^ (1 - bp.toNat)) + ((t : ℝ) + 2) / Real.sqrt 5 := by
  intro vm p
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hvm_pos : 0 < vm := by unfold vm Vmax; split_ifs <;> positivity
  have hphi2_gt1 : (1 : ℝ) < φ ^ 2 := by nlinarith [phi_gt_one]
  set A : ℝ := φ ^ (p + 2 - bp.toNat) / Real.sqrt 5
  set B : ℝ := vm * φ⁻¹ ^ (p + 1) / Real.sqrt 5
  have hA_pos : 0 < A := div_pos (phi_pow_pos _) sqrt5_pos
  have hB_pos : 0 < B := div_pos (mul_pos hvm_pos (phi_inv_pow_pos _)) sqrt5_pos
  have hterm : ∀ k ∈ Finset.range (t + 2),
      b1Term n bp (2 * k + p) ≤ min (A * (φ ^ 2) ^ k) (B / (φ ^ 2) ^ k) + 1 / Real.sqrt 5 := by
    intro k _
    unfold b1Term; dsimp only
    have hodd_eq : decide (Odd (2 * k + p)) = odd := by
      cases odd <;> simp [p, Nat.odd_iff]
    rw [hodd_eq]
    split_ifs with hlt
    · have : 0 ≤ min (A * (φ ^ 2) ^ k) (B / (φ ^ 2) ^ k) := le_min (by positivity) (by positivity)
      have : 0 ≤ 1 / Real.sqrt 5 := by positivity
      linarith
    · have hfib : (Nat.fib (2 * k + p + 2 - bp.toNat) : ℝ) ≤ A * (φ ^ 2) ^ k + 1 / Real.sqrt 5 := by
        have h1 := fib_real_le_phi_pow_add (2 * k + p + 2 - bp.toNat)
        have hidx : 2 * k + p + 2 - bp.toNat = (p + 2 - bp.toNat) + 2 * k := by
          cases bp <;> simp <;> omega
        have hpow : φ ^ (2 * k + p + 2 - bp.toNat) = φ ^ (p + 2 - bp.toNat) * (φ ^ 2) ^ k := by
          rw [hidx, pow_add, pow_mul]
        rw [hpow] at h1
        have hrew : (φ ^ (p + 2 - bp.toNat) * (φ ^ 2) ^ k + 1) / Real.sqrt 5 =
            A * (φ ^ 2) ^ k + 1 / Real.sqrt 5 := by simp only [A]; ring
        linarith
      have hright : (vm * φ⁻¹ ^ (2 * k + p + 1) + 1) / Real.sqrt 5 =
          B / (φ ^ 2) ^ k + 1 / Real.sqrt 5 := by
        have hidx : 2 * k + p + 1 = (p + 1) + 2 * k := by omega
        have hpow : φ⁻¹ ^ (2 * k + p + 1) = φ⁻¹ ^ (p + 1) * ((φ ^ 2) ^ k)⁻¹ := by
          rw [hidx, pow_add]; congr 1
          calc φ⁻¹ ^ (2 * k) = (φ ^ (2 * k))⁻¹ := inv_pow φ (2 * k)
            _ = ((φ ^ 2) ^ k)⁻¹ := by rw [pow_mul]
        rw [hpow]
        simp only [B, div_eq_mul_inv]
        ring
      have hvm_eq : Vmax n bp odd = vm := rfl
      rw [hvm_eq, hright]
      exact le_trans (min_le_min_right _ hfib) (by rw [min_add_add_right])
  have h1 := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  have h2 := sum_min_geom (φ ^ 2) hphi2_gt1 A B hA_pos hB_pos (t + 2)
  rw [phi_sq_ratio_eq] at h2
  have hAB : Real.sqrt 5 * Real.sqrt (A * B) = Real.sqrt (vm * φ ^ (1 - bp.toNat)) := by
    have hprod : A * B = vm * φ ^ (1 - bp.toNat) / 5 := by
      simp only [A, B]
      have hpow_rel : φ ^ (p + 2 - bp.toNat) * φ⁻¹ ^ (p + 1) = φ ^ (1 - bp.toNat) := by
        have hsplit : p + 2 - bp.toNat = (p + 1) + (1 - bp.toNat) := by
          cases bp <;> simp <;> omega
        rw [hsplit, pow_add]
        calc φ ^ (p + 1) * φ ^ (1 - bp.toNat) * φ⁻¹ ^ (p + 1)
            = (φ ^ (p + 1) * φ⁻¹ ^ (p + 1)) * φ ^ (1 - bp.toNat) := by ring
          _ = φ ^ (1 - bp.toNat) := by rw [phi_pow_mul_inv, one_mul]
      calc (φ ^ (p + 2 - bp.toNat) / Real.sqrt 5) * (vm * φ⁻¹ ^ (p + 1) / Real.sqrt 5)
          = vm * (φ ^ (p + 2 - bp.toNat) * φ⁻¹ ^ (p + 1)) / (Real.sqrt 5 ^ 2) := by ring
        _ = vm * φ ^ (1 - bp.toNat) / 5 := by rw [hpow_rel, sqrt5_sq]
    rw [hprod, Real.sqrt_div (by positivity), mul_div_cancel₀ _ sqrt5_ne_zero]
  have hcast : ((t + 2 : ℕ) : ℝ) * (1 / Real.sqrt 5) = ((t : ℝ) + 2) / Real.sqrt 5 := by
    push_cast; ring
  linarith

lemma b2_branch_le (n t : ℕ) (hn : 2 ≤ n) (bp odd : Bool) :
    let vm := Vmax n bp odd
    let p : ℕ := if odd then 1 else 0
    ∑ k ∈ Finset.range (t + 2), b2Term n bp (2 * k + p) ≤
      ((φ ^ 4 + 1) / (φ ^ 4 - 1)) * (vm * φ⁻¹ ^ (2 + bp.toNat) / (2 * Real.sqrt (5 * Real.sqrt 5))) +
      (1 : ℝ) / 2 * Real.sqrt 5 * Real.sqrt (vm * φ⁻¹ ^ (2 + bp.toNat) / (2 * Real.sqrt (5 * Real.sqrt 5))) +
      ((t : ℝ) + 2) / 16 := by
  intro vm p
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hvm_pos : 0 < vm := by unfold vm Vmax; split_ifs <;> positivity
  have hphi2_gt1 : (1 : ℝ) < φ ^ 2 := by nlinarith [phi_gt_one]
  have hphi4_gt1 : (1 : ℝ) < φ ^ 4 := by
    have : φ ^ 4 = (φ ^ 2) ^ 2 := by ring
    nlinarith [hphi2_gt1]
  set c1 : ℝ := Real.sqrt (2 * Real.sqrt 5)
  set c2 : ℝ := Real.sqrt (2 * φ ^ 2)
  have hc1_pos : 0 < c1 := Real.sqrt_pos.mpr (by positivity)
  have hc2_pos : 0 < c2 := Real.sqrt_pos.mpr (by positivity)
  have hc1_sq : c1 ^ 2 = 2 * Real.sqrt 5 := Real.sq_sqrt (by positivity)
  have hc2_sq : c2 ^ 2 = 2 * φ ^ 2 := Real.sq_sqrt (by positivity)
  set A0 : ℝ := φ ^ (p + 2 - bp.toNat) / (Real.sqrt 5 * c2)
  set B0 : ℝ := vm * φ⁻¹ ^ (p + 3) / c1
  have hA0_pos : 0 < A0 := by positivity
  have hB0_pos : 0 < B0 := by positivity
  have hd1 : (1 : ℝ) / (5 * c1) ≤ (1 : ℝ) / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) < c1 := by
      have : (1 : ℝ) < 2 * Real.sqrt 5 := by linarith [sqrt5_gt_two]
      nlinarith [hc1_sq, hc1_pos]
    linarith
  have hd2 : (1 / Real.sqrt 5 + 1 / 20) / c2 ≤ (1 : ℝ) / 4 := by
    rw [div_le_div_iff₀ hc2_pos (by norm_num)]
    have hc2_gt : (22 : ℝ) / 10 < c2 := by
      have hsq := phi_sq_eq
      have : (22 / 10 : ℝ) ^ 2 < 2 * φ ^ 2 := by nlinarith [phi_gt_16]
      nlinarith [hc2_sq, hc2_pos]
    have hs5_inv : 1 / Real.sqrt 5 < (1 : ℝ) / 2 := by
      rw [div_lt_div_iff₀ sqrt5_pos (by norm_num)]; linarith [sqrt5_gt_two]
    linarith
  have hterm : ∀ k ∈ Finset.range (t + 2),
      b2Term n bp (2 * k + p) ≤
        min (A0 ^ 2 * (φ ^ 4) ^ k) (B0 ^ 2 / (φ ^ 4) ^ k) +
        (1 : ℝ) / 2 * min (A0 * (φ ^ 2) ^ k) (B0 / (φ ^ 2) ^ k) + (1 : ℝ) / 16 := by
    intro k _
    unfold b2Term; dsimp only
    have hodd_eq : decide (Odd (2 * k + p)) = odd := by
      cases odd <;> simp [p, Nat.odd_iff]
    rw [hodd_eq]
    split_ifs with hzero
    · have h1 : 0 ≤ min (A0 ^ 2 * (φ ^ 4) ^ k) (B0 ^ 2 / (φ ^ 4) ^ k) :=
        le_min (by positivity) (by positivity)
      have h2 : 0 ≤ min (A0 * (φ ^ 2) ^ k) (B0 / (φ ^ 2) ^ k) :=
        le_min (by positivity) (by positivity)
      linarith
    · set a := A0 * (φ ^ 2) ^ k
      set b := B0 / (φ ^ 2) ^ k
      have ha_nn : 0 ≤ a := by positivity
      have hb_nn : 0 ≤ b := by positivity
      have hleft : (vm * φ⁻¹ ^ (2 * k + p + 3) + 1 / 5) ^ 2 / (2 * Real.sqrt 5) ≤ (b + 1 / 4) ^ 2 := by
        have hrew : (vm * φ⁻¹ ^ (2 * k + p + 3) + 1 / 5) ^ 2 / (2 * Real.sqrt 5) =
            (b + 1 / (5 * c1)) ^ 2 := by
          have hidx : 2 * k + p + 3 = (p + 3) + 2 * k := by omega
          have hpow : φ⁻¹ ^ (2 * k + p + 3) = φ⁻¹ ^ (p + 3) * ((φ ^ 2) ^ k)⁻¹ := by
            rw [hidx, pow_add]; congr 1
            calc φ⁻¹ ^ (2 * k) = (φ ^ (2 * k))⁻¹ := inv_pow φ (2 * k)
              _ = ((φ ^ 2) ^ k)⁻¹ := by rw [pow_mul]
          rw [hpow, ← hc1_sq, ← div_pow]
          congr 1
          simp only [b, B0]
          field_simp [ne_of_gt hc1_pos, ne_of_gt (pow_pos (sq_pos_of_pos phi_pos) k)]
        rw [hrew]
        exact sq_le_sq' (by linarith [show (0 : ℝ) ≤ 1 / (5 * c1) by positivity]) (by linarith)
      have hright : ((Nat.fib (2 * k + p + 2 - bp.toNat) : ℝ) + 1 / 20) ^ 2 / (2 * φ ^ 2) ≤ (a + 1 / 4) ^ 2 := by
        have hfib := fib_real_le_phi_pow_add (2 * k + p + 2 - bp.toNat)
        have hidx : 2 * k + p + 2 - bp.toNat = (p + 2 - bp.toNat) + 2 * k := by
          cases bp <;> simp <;> omega
        have hpow : φ ^ (2 * k + p + 2 - bp.toNat) = φ ^ (p + 2 - bp.toNat) * (φ ^ 2) ^ k := by
          rw [hidx, pow_add, pow_mul]
        rw [hpow] at hfib
        have hle1 : ((Nat.fib (2 * k + p + 2 - bp.toNat) : ℝ) + 1 / 20) / c2 ≤ a + 1 / 4 := by
          have h1 : ((Nat.fib (2 * k + p + 2 - bp.toNat) : ℝ) + 1 / 20) / c2 ≤
              ((φ ^ (p + 2 - bp.toNat) * (φ ^ 2) ^ k + 1) / Real.sqrt 5 + 1 / 20) / c2 :=
            div_le_div_of_nonneg_right (by linarith) (le_of_lt hc2_pos)
          have h2 : ((φ ^ (p + 2 - bp.toNat) * (φ ^ 2) ^ k + 1) / Real.sqrt 5 + 1 / 20) / c2 =
              a + (1 / Real.sqrt 5 + 1 / 20) / c2 := by
            simp only [a, A0]; ring
          linarith
        have hrew : ((Nat.fib (2 * k + p + 2 - bp.toNat) : ℝ) + 1 / 20) ^ 2 / (2 * φ ^ 2) =
            (((Nat.fib (2 * k + p + 2 - bp.toNat) : ℝ) + 1 / 20) / c2) ^ 2 := by
          symm; rw [div_pow, hc2_sq]
        rw [hrew]
        have hnn_lhs : 0 ≤ ((Nat.fib (2 * k + p + 2 - bp.toNat) : ℝ) + 1 / 20) / c2 := by positivity
        exact sq_le_sq' (by linarith) hle1
      have hvm_eq : Vmax n bp odd = vm := rfl
      rw [hvm_eq]
      have hmin1 : min ((vm * φ⁻¹ ^ (2 * k + p + 3) + 1 / 5) ^ 2 / (2 * Real.sqrt 5))
          (((Nat.fib (2 * k + p + 2 - bp.toNat) : ℝ) + 1 / 20) ^ 2 / (2 * φ ^ 2)) ≤
          min ((a + 1 / 4) ^ 2) ((b + 1 / 4) ^ 2) := by
        rw [min_comm ((a + 1 / 4) ^ 2)]
        exact min_le_min hleft hright
      have hm := le_trans hmin1 (min_add_sq_le a b (1 / 4) ha_nn hb_nn (by norm_num))
      have hpow4 : ((φ ^ 2) ^ k) ^ 2 = (φ ^ 4) ^ k := by
        calc ((φ ^ 2) ^ k) ^ 2 = (φ ^ 2) ^ (k * 2) := (pow_mul (φ ^ 2) k 2).symm
          _ = φ ^ (2 * (k * 2)) := (pow_mul φ 2 (k * 2)).symm
          _ = φ ^ (4 * k) := by congr 1; ring
          _ = (φ ^ 4) ^ k := pow_mul φ 4 k
      have ha2 : a ^ 2 = A0 ^ 2 * (φ ^ 4) ^ k := by simp only [a]; rw [mul_pow, hpow4]
      have hb2 : b ^ 2 = B0 ^ 2 / (φ ^ 4) ^ k := by simp only [b]; rw [div_pow, hpow4]
      rw [ha2, hb2] at hm
      linarith
  have h1 := Finset.sum_le_sum hterm
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at h1
  have h2 := sum_min_geom (φ ^ 4) hphi4_gt1 (A0 ^ 2) (B0 ^ 2) (sq_pos_of_pos hA0_pos) (sq_pos_of_pos hB0_pos) (t + 2)
  have h3 := sum_min_geom (φ ^ 2) hphi2_gt1 A0 B0 hA0_pos hB0_pos (t + 2)
  rw [phi_sq_ratio_eq] at h3
  have hA0B0 : A0 * B0 = vm * φ⁻¹ ^ (2 + bp.toNat) / (2 * Real.sqrt (5 * Real.sqrt 5)) := by
    have hpow : φ ^ (p + 2 - bp.toNat) * φ⁻¹ ^ (p + 3) = φ⁻¹ ^ (1 + bp.toNat) := by
      have hsplit : p + 3 = (p + 2 - bp.toNat) + (1 + bp.toNat) := by
        cases bp <;> simp <;> omega
      rw [hsplit, pow_add]
      calc φ ^ (p + 2 - bp.toNat) * (φ⁻¹ ^ (p + 2 - bp.toNat) * φ⁻¹ ^ (1 + bp.toNat))
          = (φ ^ (p + 2 - bp.toNat) * φ⁻¹ ^ (p + 2 - bp.toNat)) * φ⁻¹ ^ (1 + bp.toNat) := by ring
        _ = φ⁻¹ ^ (1 + bp.toNat) := by rw [phi_pow_mul_inv, one_mul]
    have hdenom : Real.sqrt 5 * c2 * c1 = 2 * φ * Real.sqrt (5 * Real.sqrt 5) := by
      have hsq_eq : (Real.sqrt 5 * c2 * c1) ^ 2 = (2 * φ * Real.sqrt (5 * Real.sqrt 5)) ^ 2 := by
        have hs55 : (Real.sqrt (5 * Real.sqrt 5)) ^ 2 = 5 * Real.sqrt 5 := Real.sq_sqrt (by positivity)
        calc (Real.sqrt 5 * c2 * c1) ^ 2
            = (Real.sqrt 5 ^ 2) * (c2 ^ 2) * (c1 ^ 2) := by ring
          _ = 5 * (2 * φ ^ 2) * (2 * Real.sqrt 5) := by rw [sqrt5_sq, hc2_sq, hc1_sq]
          _ = 4 * φ ^ 2 * (5 * Real.sqrt 5) := by ring
          _ = 4 * φ ^ 2 * (Real.sqrt (5 * Real.sqrt 5)) ^ 2 := by rw [hs55]
          _ = (2 * φ * Real.sqrt (5 * Real.sqrt 5)) ^ 2 := by ring
      have hpos1 : 0 ≤ Real.sqrt 5 * c2 * c1 := by positivity
      have hpos2 : 0 ≤ 2 * φ * Real.sqrt (5 * Real.sqrt 5) := by positivity
      exact (sq_eq_sq₀ hpos1 hpos2).mp hsq_eq
    have hinv1 : φ⁻¹ ^ (1 + bp.toNat) / φ = φ⁻¹ ^ (2 + bp.toNat) := by
      rw [div_eq_mul_inv, show 2 + bp.toNat = (1 + bp.toNat) + 1 by omega, pow_succ]
    simp only [A0, B0]
    calc (φ ^ (p + 2 - bp.toNat) / (Real.sqrt 5 * c2)) * (vm * φ⁻¹ ^ (p + 3) / c1)
        = vm * (φ ^ (p + 2 - bp.toNat) * φ⁻¹ ^ (p + 3)) / (Real.sqrt 5 * c2 * c1) := by ring
      _ = vm * φ⁻¹ ^ (1 + bp.toNat) / (2 * φ * Real.sqrt (5 * Real.sqrt 5)) := by rw [hpow, hdenom]
      _ = vm * (φ⁻¹ ^ (1 + bp.toNat) / φ) / (2 * Real.sqrt (5 * Real.sqrt 5)) := by
          field_simp [Real.goldenRatio_ne_zero, ne_of_gt (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 5 * Real.sqrt 5))]
      _ = vm * φ⁻¹ ^ (2 + bp.toNat) / (2 * Real.sqrt (5 * Real.sqrt 5)) := by rw [hinv1]
  have hsqrt_sq : Real.sqrt (A0 ^ 2 * B0 ^ 2) = A0 * B0 := by
    rw [← mul_pow, Real.sqrt_sq (by positivity)]
  rw [hsqrt_sq, hA0B0] at h2
  rw [hA0B0] at h3
  have hcast : ((t + 2 : ℕ) : ℝ) * (1 / 16) = ((t : ℝ) + 2) / 16 := by push_cast; ring
  linarith

lemma tail_vmax_combine (n t : ℕ) :
    let D5 : ℝ := 2 * Real.sqrt (5 * Real.sqrt 5)
    let N2 : ℝ := (n : ℝ) + 2
    let R4 : ℝ := (φ ^ 4 + 1) / (φ ^ 4 - 1)
    Real.sqrt (Vmax n false false * φ) + Real.sqrt (Vmax n false true * φ) +
      Real.sqrt (Vmax n true false) + Real.sqrt (Vmax n true true) +
    (R4 * (Vmax n false false * φ⁻¹ ^ 2 / D5) + R4 * (Vmax n false true * φ⁻¹ ^ 2 / D5) +
      R4 * (Vmax n true false * φ⁻¹ ^ 3 / D5) + R4 * (Vmax n true true * φ⁻¹ ^ 3 / D5)) +
    ((1 : ℝ) / 2 * Real.sqrt 5 * Real.sqrt (Vmax n false false * φ⁻¹ ^ 2 / D5) +
      (1 : ℝ) / 2 * Real.sqrt 5 * Real.sqrt (Vmax n false true * φ⁻¹ ^ 2 / D5) +
      (1 : ℝ) / 2 * Real.sqrt 5 * Real.sqrt (Vmax n true false * φ⁻¹ ^ 3 / D5) +
      (1 : ℝ) / 2 * Real.sqrt 5 * Real.sqrt (Vmax n true true * φ⁻¹ ^ 3 / D5)) +
    (4 * (((t : ℝ) + 2) / Real.sqrt 5) + 4 * (((t : ℝ) + 2) / 16)) ≤
      (201 : ℝ) / 1000 * N2 + 5 * Real.sqrt N2 + 3 * (t : ℝ) + 12 := by
  intro D5 N2 R4
  have hphi2_gt1 : (1 : ℝ) < φ ^ 2 := by nlinarith [phi_gt_one]
  have hphi4_gt1 : (1 : ℝ) < φ ^ 4 := by
    have : φ ^ 4 = (φ ^ 2) ^ 2 := by ring
    nlinarith [hphi2_gt1]
  have hr4_ratio : R4 < (1342 : ℝ) / 1000 := by
    have hne : (0 : ℝ) < φ ^ 4 - 1 := by linarith [hphi4_gt1]
    rw [show R4 = (φ ^ 4 + 1) / (φ ^ 4 - 1) from rfl, div_lt_iff₀ hne]
    have hsq := phi_sq_eq
    have h4 : φ ^ 4 = 3 * φ + 2 := by
      calc φ ^ 4 = (φ ^ 2) ^ 2 := by ring
        _ = (φ + 1) ^ 2 := by rw [hsq]
        _ = φ ^ 2 + 2 * φ + 1 := by ring
        _ = (φ + 1) + 2 * φ + 1 := by rw [hsq]
        _ = 3 * φ + 2 := by ring
    nlinarith [phi_gt_16]
  have hN2_pos : 0 < N2 := by positivity
  have hvm_00 : Vmax n false false ≤ N2 := by
    simp only [Vmax, Bool.false_eq_true, ↓reduceIte, N2]; linarith [phi_inv_lt_one]
  have hvm_10 : Vmax n true false ≤ N2 := by
    simp only [Vmax, Bool.false_eq_true, ↓reduceIte, N2]; linarith
  have hvm_01 : Vmax n false true ≤ N2 * φ⁻¹ := by
    simp only [Vmax, ↓reduceIte, N2]; nlinarith [phi_gt_16, phi_sub_inv]
  have hvm_11 : Vmax n true true ≤ N2 * φ⁻¹ := by
    simp only [Vmax, ↓reduceIte, N2]; nlinarith [phi_gt_16, phi_sub_inv]
  have hsq_phi : Real.sqrt φ < (128 : ℝ) / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; nlinarith [phi_lt_162]
  have hsq_inv : Real.sqrt φ⁻¹ < (80 : ℝ) / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; nlinarith [phi_sub_inv, phi_lt_162]
  have hB1_00 : Real.sqrt (Vmax n false false * φ) ≤ (128 : ℝ) / 100 * Real.sqrt N2 := by
    calc Real.sqrt (Vmax n false false * φ)
        ≤ Real.sqrt (N2 * φ) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hvm_00 (le_of_lt phi_pos))
      _ = Real.sqrt N2 * Real.sqrt φ := Real.sqrt_mul (le_of_lt hN2_pos) φ
      _ ≤ (128 : ℝ) / 100 * Real.sqrt N2 := by nlinarith [Real.sqrt_nonneg N2]
  have hB1_10 : Real.sqrt (Vmax n true false) ≤ Real.sqrt N2 := Real.sqrt_le_sqrt hvm_10
  have hB1_01 : Real.sqrt (Vmax n false true * φ) ≤ Real.sqrt N2 := by
    have hmul : Vmax n false true * φ ≤ N2 := by
      calc Vmax n false true * φ ≤ N2 * φ⁻¹ * φ := mul_le_mul_of_nonneg_right hvm_01 (le_of_lt phi_pos)
        _ = N2 * (φ * φ⁻¹) := by ring
        _ = N2 := by rw [phi_mul_inv, mul_one]
    exact Real.sqrt_le_sqrt hmul
  have hB1_11 : Real.sqrt (Vmax n true true) ≤ (80 : ℝ) / 100 * Real.sqrt N2 := by
    calc Real.sqrt (Vmax n true true)
        ≤ Real.sqrt (N2 * φ⁻¹) := Real.sqrt_le_sqrt hvm_11
      _ = Real.sqrt N2 * Real.sqrt φ⁻¹ := Real.sqrt_mul (le_of_lt hN2_pos) φ⁻¹
      _ ≤ (80 : ℝ) / 100 * Real.sqrt N2 := by nlinarith [Real.sqrt_nonneg N2]
  have hD5_pos : 0 < D5 := by positivity
  have hD5_gt : (668 : ℝ) / 100 < D5 := by
    have h1 : (2236 : ℝ) / 1000 < Real.sqrt 5 := by nlinarith [sqrt5_sq, sqrt5_pos]
    have hD5_sq : D5 ^ 2 = 20 * Real.sqrt 5 := by
      simp only [D5]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have h2 : ((668 : ℝ) / 100) ^ 2 < D5 ^ 2 := by rw [hD5_sq]; linarith
    exact lt_of_pow_lt_pow_left₀ 2 (le_of_lt hD5_pos) h2
  have hinv_sum_1 : φ⁻¹ ^ 2 + φ⁻¹ ^ 3 + φ⁻¹ ^ 3 + φ⁻¹ ^ 4 = 1 := by
    have hsq := phi_inv_sq
    have h3 : φ⁻¹ ^ 3 = 2 * φ⁻¹ - 1 := by
      calc φ⁻¹ ^ 3 = φ⁻¹ * φ⁻¹ ^ 2 := by ring
        _ = φ⁻¹ * (1 - φ⁻¹) := by rw [hsq]
        _ = 2 * φ⁻¹ - 1 := by linarith [hsq]
    have h4 : φ⁻¹ ^ 4 = 2 - 3 * φ⁻¹ := by
      calc φ⁻¹ ^ 4 = φ⁻¹ * φ⁻¹ ^ 3 := by ring
        _ = φ⁻¹ * (2 * φ⁻¹ - 1) := by rw [h3]
        _ = 2 * φ⁻¹ ^ 2 - φ⁻¹ := by ring
        _ = 2 - 3 * φ⁻¹ := by linarith [hsq]
    linarith
  have hB2_lin_sum :
      Vmax n false false * φ⁻¹ ^ 2 / D5 + Vmax n false true * φ⁻¹ ^ 2 / D5 +
      Vmax n true false * φ⁻¹ ^ 3 / D5 + Vmax n true true * φ⁻¹ ^ 3 / D5 ≤ N2 / D5 := by
    have h1 : Vmax n false false * φ⁻¹ ^ 2 ≤ N2 * φ⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_right hvm_00 (by positivity)
    have h2 : Vmax n false true * φ⁻¹ ^ 2 ≤ N2 * φ⁻¹ ^ 3 := by
      have := mul_le_mul_of_nonneg_right hvm_01 (by positivity : 0 ≤ φ⁻¹ ^ 2)
      linarith [show N2 * φ⁻¹ * φ⁻¹ ^ 2 = N2 * φ⁻¹ ^ 3 by ring]
    have h3 : Vmax n true false * φ⁻¹ ^ 3 ≤ N2 * φ⁻¹ ^ 3 :=
      mul_le_mul_of_nonneg_right hvm_10 (by positivity)
    have h4 : Vmax n true true * φ⁻¹ ^ 3 ≤ N2 * φ⁻¹ ^ 4 := by
      have := mul_le_mul_of_nonneg_right hvm_11 (by positivity : 0 ≤ φ⁻¹ ^ 3)
      linarith [show N2 * φ⁻¹ * φ⁻¹ ^ 3 = N2 * φ⁻¹ ^ 4 by ring]
    have hnum : Vmax n false false * φ⁻¹ ^ 2 + Vmax n false true * φ⁻¹ ^ 2 +
        Vmax n true false * φ⁻¹ ^ 3 + Vmax n true true * φ⁻¹ ^ 3 ≤ N2 := by
      calc _ ≤ N2 * (φ⁻¹ ^ 2 + φ⁻¹ ^ 3 + φ⁻¹ ^ 3 + φ⁻¹ ^ 4) := by linarith
        _ = N2 := by rw [hinv_sum_1, mul_one]
    have hrew : Vmax n false false * φ⁻¹ ^ 2 / D5 + Vmax n false true * φ⁻¹ ^ 2 / D5 +
        Vmax n true false * φ⁻¹ ^ 3 / D5 + Vmax n true true * φ⁻¹ ^ 3 / D5 =
        (Vmax n false false * φ⁻¹ ^ 2 + Vmax n false true * φ⁻¹ ^ 2 +
          Vmax n true false * φ⁻¹ ^ 3 + Vmax n true true * φ⁻¹ ^ 3) / D5 := by ring
    rw [hrew]
    exact div_le_div_of_nonneg_right hnum (le_of_lt hD5_pos)
  have hr4_pos : 0 < R4 := div_pos (by positivity) (by linarith only [hphi4_gt1])
  have hB2_lin : R4 * (N2 / D5) ≤ (201 : ℝ) / 1000 * N2 := by
    have h1 : N2 / D5 ≤ N2 / (668 / 100) := div_le_div_of_nonneg_left (le_of_lt hN2_pos) (by norm_num) (le_of_lt hD5_gt)
    have hnn : 0 ≤ N2 / D5 := by positivity
    have h2 : R4 * (N2 / D5) ≤ (1342 / 1000) * (N2 / (668 / 100)) := by nlinarith only [hr4_ratio, hr4_pos, h1, hnn]
    linarith only [h2, hN2_pos]
  have hphi_gt_1618 : (1618 : ℝ) / 1000 < φ := by
    have : (2236 : ℝ) / 1000 < Real.sqrt 5 := by nlinarith [sqrt5_sq, sqrt5_pos]
    change (1618 : ℝ) / 1000 < (1 + Real.sqrt 5) / 2
    linarith
  have hB2_sq_gen : ∀ (v r c : ℝ), 0 ≤ c → v ≤ N2 * r → r < c ^ 2 * D5 →
      Real.sqrt (v / D5) ≤ c * Real.sqrt N2 := by
    intro v r c hc hv hr
    have h1 : v / D5 ≤ N2 * c ^ 2 := by
      rw [div_le_iff₀ hD5_pos]
      have hmul : N2 * r ≤ N2 * (c ^ 2 * D5) := mul_le_mul_of_nonneg_left (le_of_lt hr) (le_of_lt hN2_pos)
      linarith
    calc Real.sqrt (v / D5) ≤ Real.sqrt (N2 * c ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt N2 * Real.sqrt (c ^ 2) := Real.sqrt_mul (le_of_lt hN2_pos) _
      _ = c * Real.sqrt N2 := by rw [Real.sqrt_sq hc]; ring
  have hsq := phi_inv_sq
  have hphi2_lt : φ⁻¹ ^ 2 < (383 : ℝ) / 1000 := by linarith only [hsq, phi_sub_inv, hphi_gt_1618]
  have hphi3_lt : φ⁻¹ ^ 3 < (25 : ℝ) / 100 := by
    have : φ⁻¹ ^ 3 = 2 * φ⁻¹ - 1 := by
      calc φ⁻¹ ^ 3 = φ⁻¹ * φ⁻¹ ^ 2 := by ring
        _ = φ⁻¹ * (1 - φ⁻¹) := by rw [hsq]
        _ = 2 * φ⁻¹ - 1 := by linarith only [hsq]
    linarith only [this, phi_sub_inv, phi_lt_162]
  have hphi4_lt : φ⁻¹ ^ 4 < (16 : ℝ) / 100 := by
    have : φ⁻¹ ^ 4 = 2 - 3 * φ⁻¹ := by
      have h3 : φ⁻¹ ^ 3 = 2 * φ⁻¹ - 1 := by
        calc φ⁻¹ ^ 3 = φ⁻¹ * φ⁻¹ ^ 2 := by ring
          _ = φ⁻¹ * (1 - φ⁻¹) := by rw [hsq]
          _ = 2 * φ⁻¹ - 1 := by linarith only [hsq]
      calc φ⁻¹ ^ 4 = φ⁻¹ * φ⁻¹ ^ 3 := by ring
        _ = φ⁻¹ * (2 * φ⁻¹ - 1) := by rw [h3]
        _ = 2 * φ⁻¹ ^ 2 - φ⁻¹ := by ring
        _ = 2 - 3 * φ⁻¹ := by linarith only [hsq]
    linarith only [this, phi_sub_inv, hphi_gt_1618]
  have hB2_sq_00 : Real.sqrt (Vmax n false false * φ⁻¹ ^ 2 / D5) ≤ (24 : ℝ) / 100 * Real.sqrt N2 :=
    hB2_sq_gen _ (φ⁻¹ ^ 2) (24 / 100) (by norm_num)
      (mul_le_mul_of_nonneg_right hvm_00 (by positivity)) (by linarith only [hphi2_lt, hD5_gt])
  have hB2_sq_01 : Real.sqrt (Vmax n false true * φ⁻¹ ^ 2 / D5) ≤ (20 : ℝ) / 100 * Real.sqrt N2 :=
    hB2_sq_gen _ (φ⁻¹ ^ 3) (20 / 100) (by norm_num)
      ((mul_le_mul_of_nonneg_right hvm_01 (by positivity : 0 ≤ φ⁻¹ ^ 2)).trans_eq (by ring))
      (by linarith only [hphi3_lt, hD5_gt])
  have hB2_sq_10 : Real.sqrt (Vmax n true false * φ⁻¹ ^ 3 / D5) ≤ (20 : ℝ) / 100 * Real.sqrt N2 :=
    hB2_sq_gen _ (φ⁻¹ ^ 3) (20 / 100) (by norm_num)
      (mul_le_mul_of_nonneg_right hvm_10 (by positivity)) (by linarith only [hphi3_lt, hD5_gt])
  have hB2_sq_11 : Real.sqrt (Vmax n true true * φ⁻¹ ^ 3 / D5) ≤ (16 : ℝ) / 100 * Real.sqrt N2 :=
    hB2_sq_gen _ (φ⁻¹ ^ 4) (16 / 100) (by norm_num)
      ((mul_le_mul_of_nonneg_right hvm_11 (by positivity : 0 ≤ φ⁻¹ ^ 3)).trans_eq (by ring))
      (by linarith only [hphi4_lt, hD5_gt])
  have hs5_lt : Real.sqrt 5 < (224 : ℝ) / 100 := by nlinarith only [sqrt5_sq, sqrt5_pos]
  have h1s5 : ((t : ℝ) + 2) / Real.sqrt 5 ≤ ((t : ℝ) + 2) / 2 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (le_of_lt sqrt5_gt_two)
  have hB2_lin_tot :
      R4 * (Vmax n false false * φ⁻¹ ^ 2 / D5) + R4 * (Vmax n false true * φ⁻¹ ^ 2 / D5) +
      R4 * (Vmax n true false * φ⁻¹ ^ 3 / D5) + R4 * (Vmax n true true * φ⁻¹ ^ 3 / D5) ≤
        (201 : ℝ) / 1000 * N2 := by
    have hfac := mul_le_mul_of_nonneg_left hB2_lin_sum (le_of_lt hr4_pos)
    linarith only [hfac, hB2_lin]
  have hB2_sq_tot :
      (1 : ℝ) / 2 * Real.sqrt 5 * Real.sqrt (Vmax n false false * φ⁻¹ ^ 2 / D5) +
      (1 : ℝ) / 2 * Real.sqrt 5 * Real.sqrt (Vmax n false true * φ⁻¹ ^ 2 / D5) +
      (1 : ℝ) / 2 * Real.sqrt 5 * Real.sqrt (Vmax n true false * φ⁻¹ ^ 3 / D5) +
      (1 : ℝ) / 2 * Real.sqrt 5 * Real.sqrt (Vmax n true true * φ⁻¹ ^ 3 / D5) ≤
        (90 : ℝ) / 100 * Real.sqrt N2 := by
    have hsum4 : Real.sqrt (Vmax n false false * φ⁻¹ ^ 2 / D5) +
        Real.sqrt (Vmax n false true * φ⁻¹ ^ 2 / D5) +
        Real.sqrt (Vmax n true false * φ⁻¹ ^ 3 / D5) +
        Real.sqrt (Vmax n true true * φ⁻¹ ^ 3 / D5) ≤ (80 : ℝ) / 100 * Real.sqrt N2 := by
      linarith only [hB2_sq_00, hB2_sq_01, hB2_sq_10, hB2_sq_11]
    have h1 := mul_le_mul_of_nonneg_left hsum4 (by positivity : (0 : ℝ) ≤ 1 / 2 * Real.sqrt 5)
    have hsqnn := Real.sqrt_nonneg N2
    nlinarith only [h1, hs5_lt, hsqnn]
  have hB1_tot :
      Real.sqrt (Vmax n false false * φ) + Real.sqrt (Vmax n false true * φ) +
      Real.sqrt (Vmax n true false) + Real.sqrt (Vmax n true true) ≤
        (408 : ℝ) / 100 * Real.sqrt N2 := by
    linarith only [hB1_00, hB1_01, hB1_10, hB1_11]
  have hT_tot :
      4 * (((t : ℝ) + 2) / Real.sqrt 5) + 4 * (((t : ℝ) + 2) / 16) ≤ 3 * (t : ℝ) + 12 := by
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    linarith only [h1s5, ht0]
  have hsqrtN2_nn : 0 ≤ Real.sqrt N2 := Real.sqrt_nonneg N2
  linarith only [hB1_tot, hB2_lin_tot, hB2_sq_tot, hT_tot, hsqrtN2_nn]

lemma tail_langs_card_le_real (n t : ℕ) (hn : 2 ≤ n) (ht : (n : ℝ) ≤ φ ^ (2 * t + 2)) :
    (TailLangs n).Finite ∧
    ((TailLangs n).ncard : ℝ) ≤
      (201 : ℝ) / 1000 * ((n : ℝ) + 2) + 5 * Real.sqrt ((n : ℝ) + 2) +
        3 * (t : ℝ) + 12 := by
  set M := 2 * (t + 2)
  have hM : ((n : ℝ) + 1) * φ⁻¹ ^ (M + 1) + 1 < Real.sqrt 5 := by
    have h1 : ((n : ℝ) + 1) * φ⁻¹ ^ (2 * t + 5) ≤ (φ ^ (2 * t + 2) + 1) * φ⁻¹ ^ (2 * t + 5) :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (phi_inv_pow_pos _))
    have h2 : φ ^ (2 * t + 2) * φ⁻¹ ^ (2 * t + 5) = φ⁻¹ ^ 3 := by
      have : φ⁻¹ ^ (2 * t + 5) = φ⁻¹ ^ (2 * t + 2) * φ⁻¹ ^ 3 := by rw [← pow_add]
      rw [this, ← mul_assoc, phi_pow_mul_inv, one_mul]
    have h3 : φ⁻¹ ^ (2 * t + 5) ≤ φ⁻¹ ^ 3 :=
      pow_le_pow_of_le_one (le_of_lt phi_inv_pos) (le_of_lt phi_inv_lt_one) (by omega)
    have hphi3 : φ⁻¹ ^ 3 < (1 : ℝ) / 4 := by
      have hsq := phi_inv_sq
      have hcube : φ⁻¹ ^ 3 = 2 * φ⁻¹ - 1 := by
        calc φ⁻¹ ^ 3 = φ⁻¹ * φ⁻¹ ^ 2 := by ring
          _ = φ⁻¹ * (1 - φ⁻¹) := by rw [hsq]
          _ = 2 * φ⁻¹ - 1 := by linarith [hsq]
      linarith [phi_sub_inv, phi_lt_162]
    have hM_eq : M + 1 = 2 * t + 5 := by omega
    rw [hM_eq]
    nlinarith [sqrt5_gt_two]
  obtain ⟨hfin, hsum⟩ := tail_langs_card_le_sum n M hn hM
  refine ⟨hfin, le_trans hsum ?_⟩
  have hsum_expand :
      ∑ bp ∈ ({false, true} : Finset Bool), ∑ m ∈ Finset.range M, (b1Term n bp m + b2Term n bp m) =
        (∑ k ∈ Finset.range (t + 2), b1Term n false (2 * k)) +
        (∑ k ∈ Finset.range (t + 2), b1Term n false (2 * k + 1)) +
        (∑ k ∈ Finset.range (t + 2), b1Term n true (2 * k)) +
        (∑ k ∈ Finset.range (t + 2), b1Term n true (2 * k + 1)) +
        ((∑ k ∈ Finset.range (t + 2), b2Term n false (2 * k)) +
        (∑ k ∈ Finset.range (t + 2), b2Term n false (2 * k + 1)) +
        (∑ k ∈ Finset.range (t + 2), b2Term n true (2 * k)) +
        (∑ k ∈ Finset.range (t + 2), b2Term n true (2 * k + 1))) := by
    have hpair : ({false, true} : Finset Bool) = insert false {true} := rfl
    rw [hpair, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Finset.sum_add_distrib, M, sum_range_two_mul]
    ring
  rw [hsum_expand]
  have b1_00 := b1_branch_le n t hn false false
  have b1_01 := b1_branch_le n t hn false true
  have b1_10 := b1_branch_le n t hn true false
  have b1_11 := b1_branch_le n t hn true true
  have b2_00 := b2_branch_le n t hn false false
  have b2_01 := b2_branch_le n t hn false true
  have b2_10 := b2_branch_le n t hn true false
  have b2_11 := b2_branch_le n t hn true true
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Bool.toNat_false, Bool.toNat_true,
    Nat.sub_zero, Nat.sub_self, pow_one, pow_zero, mul_one] at b1_00 b1_01 b1_10 b1_11 b2_00 b2_01 b2_10 b2_11
  have hcomb := tail_vmax_combine n t
  dsimp only at hcomb
  linarith only [b1_00, b1_01, b1_10, b1_11, b2_00, b2_01, b2_10, b2_11, hcomb]

/-! ### Stage 3B-3: Fibonacci-block discrepancy and open-rectangle analytic bound -/

lemma fib_phi_inv_approx (k : ℕ) (hk : 1 ≤ k) :
    (Nat.fib k : ℝ) * φ⁻¹ - (Nat.fib (k - 1) : ℝ) = (-1 : ℝ) ^ (k + 1) * φ⁻¹ ^ k := by
  have h1 := Real.fib_succ_sub_goldenRatio_mul_fib (k - 1)
  have hk1 : k - 1 + 1 = k := by omega
  rw [hk1] at h1
  -- h1 : F_k - φ * F_{k-1} = ψ^(k-1)  ? Wait: let's check sign!
  -- Actually use Binet directly — 4 lines and 100% immune to index ambiguity!
  have hfk : (Nat.fib k : ℝ) * Real.sqrt 5 = φ ^ k - ψ ^ k := by
    rw [Real.coe_fib_eq, div_mul_cancel₀ _ sqrt5_ne_zero]
  have hfk1 : (Nat.fib (k - 1) : ℝ) * Real.sqrt 5 = φ ^ (k - 1) - ψ ^ (k - 1) := by
    rw [Real.coe_fib_eq, div_mul_cancel₀ _ sqrt5_ne_zero]
  apply mul_left_cancel₀ sqrt5_ne_zero
  have hlhs : Real.sqrt 5 * ((Nat.fib k : ℝ) * φ⁻¹ - (Nat.fib (k - 1) : ℝ)) =
      ((Nat.fib k : ℝ) * Real.sqrt 5) * φ⁻¹ - (Nat.fib (k - 1) : ℝ) * Real.sqrt 5 := by ring
  rw [hlhs, hfk, hfk1]
  have hphi_pow : φ ^ k * φ⁻¹ = φ ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    calc φ ^ (k - 1) * φ * φ⁻¹ = φ ^ (k - 1) * (φ * φ⁻¹) := by ring
      _ = φ ^ (k - 1) := by rw [phi_mul_inv, mul_one]
  have hpsi_pow : ψ ^ (k - 1) = -φ * ψ ^ k := by
    conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    have hmul : φ * ψ = -1 := Real.goldenRatio_mul_goldenConj
    calc ψ ^ (k - 1) = -(φ * ψ) * ψ ^ (k - 1) := by rw [hmul]; ring
      _ = -φ * (ψ ^ (k - 1) * ψ) := by ring
  have hrhs_psi : (-1 : ℝ) ^ (k + 1) * φ⁻¹ ^ k = -ψ ^ k := by
    rw [psi_pow_eq, pow_succ]; ring
  rw [sub_mul, hphi_pow, hpsi_pow, hrhs_psi]
  have hadd : φ + φ⁻¹ = Real.sqrt 5 := phi_add_inv
  linear_combination -ψ ^ k * hadd

lemma fib_coprime_succ (k : ℕ) : Nat.Coprime (Nat.fib k) (Nat.fib (k + 1)) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hfib : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
    rw [hfib]
    exact (Nat.coprime_add_self_right.mpr ih.symm)

lemma sum_fract_coprime_eq (m a : ℕ) (hm : 0 < m) (hcop : Nat.Coprime a m) (α : ℝ) :
    ∑ j ∈ Finset.range m, (Int.fract (α + (j : ℝ) * ((a : ℝ) / (m : ℝ))) - 1 / 2) =
      (m : ℝ) * (Int.fract (α * (m : ℝ)) / (m : ℝ)) - 1 / 2 := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmne : (m : ℝ) ≠ 0 := ne_of_gt hmR
  -- Set r = Int.fract(α * m) / m ∈ [0, 1/m), and write α = k / m + r with k = ⌊α * m⌋!
  set k : ℤ := ⌊α * (m : ℝ)⌋
  set r : ℝ := Int.fract (α * (m : ℝ)) / (m : ℝ)
  have hα : α = (k : ℝ) / (m : ℝ) + r := by
    simp only [k, r, Int.fract]
    field_simp [hmne]; ring
  have hr0 : 0 ≤ r := div_nonneg (Int.fract_nonneg _) (le_of_lt hmR)
  have hr1 : r < 1 / (m : ℝ) := by
    rw [div_lt_div_iff_of_pos_right hmR]; exact Int.fract_lt_one _
  -- Bijection j ↦ ((k + j * a) % m).toNat on Finset.range m!
  set σ : ℕ → ℕ := fun j => Int.toNat ((k + (j : ℤ) * (a : ℤ)) % (m : ℤ))
  have hσ_mem : ∀ j ∈ Finset.range m, σ j ∈ Finset.range m := by
    intro j _
    simp only [Finset.mem_range, σ]
    have hnn : 0 ≤ (k + (j : ℤ) * (a : ℤ)) % (m : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : (k + (j : ℤ) * (a : ℤ)) % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega
  have hσ_inj : ∀ j1 ∈ Finset.range m, ∀ j2 ∈ Finset.range m, σ j1 = σ j2 → j1 = j2 := by
    intro j1 hj1 j2 hj2 heq
    simp only [Finset.mem_range] at hj1 hj2
    have hnn1 : 0 ≤ (k + (j1 : ℤ) * (a : ℤ)) % (m : ℤ) := Int.emod_nonneg _ (by omega)
    have hnn2 : 0 ≤ (k + (j2 : ℤ) * (a : ℤ)) % (m : ℤ) := Int.emod_nonneg _ (by omega)
    have hmod : (k + (j1 : ℤ) * (a : ℤ)) % (m : ℤ) = (k + (j2 : ℤ) * (a : ℤ)) % (m : ℤ) := by
      have h1 : ((σ j1 : ℕ) : ℤ) = (k + (j1 : ℤ) * (a : ℤ)) % (m : ℤ) := Int.toNat_of_nonneg hnn1
      have h2 : ((σ j2 : ℕ) : ℤ) = (k + (j2 : ℤ) * (a : ℤ)) % (m : ℤ) := Int.toNat_of_nonneg hnn2
      rw [← h1, ← h2, heq]
    have hdvd : (m : ℤ) ∣ ((j1 : ℤ) - (j2 : ℤ)) * (a : ℤ) := by
      refine ⟨(k + (j1 : ℤ) * (a : ℤ)) / (m : ℤ) - (k + (j2 : ℤ) * (a : ℤ)) / (m : ℤ), ?_⟩
      have h1 := Int.mul_ediv_add_emod (k + (j1 : ℤ) * (a : ℤ)) (m : ℤ)
      have h2 := Int.mul_ediv_add_emod (k + (j2 : ℤ) * (a : ℤ)) (m : ℤ)
      nlinarith
    have hcopZ : IsCoprime (m : ℤ) (a : ℤ) :=
      (Nat.isCoprime_iff_coprime.mpr hcop.symm)
    have hdvd2 : (m : ℤ) ∣ ((j1 : ℤ) - (j2 : ℤ)) :=
      hcopZ.dvd_of_dvd_mul_right hdvd
    rcases hdvd2 with ⟨q, hq⟩
    have hq0 : q = 0 := by nlinarith
    subst hq0; omega
  have hterm : ∀ j ∈ Finset.range m,
      Int.fract (α + (j : ℝ) * ((a : ℝ) / (m : ℝ))) = r + ((σ j : ℕ) : ℝ) / (m : ℝ) := by
    intro j _
    set z : ℤ := k + (j : ℤ) * (a : ℤ)
    have hdiv : z = (m : ℤ) * (z / (m : ℤ)) + z % (m : ℤ) := (Int.mul_ediv_add_emod z (m : ℤ)).symm
    have hnn : 0 ≤ z % (m : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : z % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hcast : ((σ j : ℕ) : ℤ) = z % (m : ℤ) := Int.toNat_of_nonneg hnn
    have hval : α + (j : ℝ) * ((a : ℝ) / (m : ℝ)) =
        (r + ((σ j : ℕ) : ℝ) / (m : ℝ)) + ((z / (m : ℤ) : ℤ) : ℝ) := by
      rw [hα]
      have hdiv' : z = (m : ℤ) * (z / (m : ℤ)) + ((σ j : ℕ) : ℤ) := by linarith
      have hdivR : (z : ℝ) = (m : ℝ) * ((z / (m : ℤ) : ℤ) : ℝ) + ((σ j : ℕ) : ℝ) := by
        exact_mod_cast hdiv'
      have hzR : (z : ℝ) = (k : ℝ) + (j : ℝ) * (a : ℝ) := by simp [z]
      field_simp [hmne]
      linarith
    rw [hval, Int.fract_add_intCast]
    apply Int.fract_eq_self.mpr
    constructor
    · positivity
    · have hσle : ((σ j : ℕ) : ℝ) ≤ (m : ℝ) - 1 := by
        have : (σ j : ℤ) ≤ (m : ℤ) - 1 := by omega
        exact_mod_cast this
      have : ((σ j : ℕ) : ℝ) / (m : ℝ) ≤ ((m : ℝ) - 1) / (m : ℝ) :=
        div_le_div_of_nonneg_right hσle (le_of_lt hmR)
      have : ((m : ℝ) - 1) / (m : ℝ) = 1 - 1 / (m : ℝ) := by field_simp [hmne]
      linarith
  have hsum1 : ∑ j ∈ Finset.range m, (Int.fract (α + (j : ℝ) * ((a : ℝ) / (m : ℝ))) - 1 / 2) =
      ∑ j ∈ Finset.range m, (r + ((σ j : ℕ) : ℝ) / (m : ℝ) - 1 / 2) :=
    Finset.sum_congr rfl fun j hj => by rw [hterm j hj]
  rw [hsum1]
  have hbij : ∑ j ∈ Finset.range m, (r + ((σ j : ℕ) : ℝ) / (m : ℝ) - 1 / 2) =
      ∑ i ∈ Finset.range m, (r + (i : ℝ) / (m : ℝ) - 1 / 2) := by
    refine Finset.sum_bij (fun j _ => σ j) hσ_mem hσ_inj ?_ (fun _ _ => rfl)
    intro i hi
    have hcard_img : ((Finset.range m).image σ).card = (Finset.range m).card :=
      Finset.card_image_of_injOn (fun x hx y hy h => hσ_inj x hx y hy h)
    have hsub_img : (Finset.range m).image σ ⊆ Finset.range m :=
      Finset.image_subset_iff.mpr hσ_mem
    have heq_img : (Finset.range m).image σ = Finset.range m :=
      Finset.eq_of_subset_of_card_le hsub_img (le_of_eq hcard_img.symm)
    rw [← heq_img] at hi
    rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
    exact ⟨j, hj, rfl⟩
  rw [hbij]
  have hsum_i : ∀ N : ℕ, ∑ i ∈ Finset.range N, (i : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hsum_div : ∑ i ∈ Finset.range m, ((i : ℝ) / (m : ℝ)) = ((m : ℝ) - 1) / 2 := by
    rw [← Finset.sum_div, hsum_i m]
    field_simp [hmne]
  have hsplit : ∑ i ∈ Finset.range m, (r + (i : ℝ) / (m : ℝ) - 1 / 2) =
      (∑ _i ∈ Finset.range m, (r - 1 / 2)) + ∑ i ∈ Finset.range m, ((i : ℝ) / (m : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit, hsum_div, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

set_option maxHeartbeats 400000 in
lemma fib_block_fract_disc (k : ℕ) (hk : 2 ≤ k) (α : ℝ) (sgn : Bool) :
    |∑ j ∈ Finset.range (Nat.fib k),
      (Int.fract (α + (if sgn then (1 : ℝ) else -1) * (j : ℝ) * φ⁻¹) - 1 / 2)| ≤ 1 := by
  -- Reduce sgn = false to sgn = true by reversing j ↦ F_k - 1 - j? Even simpler: handle both signs directly!
  set m := Nat.fib k
  set a := Nat.fib (k - 1)
  have hm_pos : 0 < m := Nat.fib_pos.mpr (by omega)
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hmne : (m : ℝ) ≠ 0 := ne_of_gt hmR
  have hcop : Nat.Coprime a m := by
    have := fib_coprime_succ (k - 1)
    have hk1 : k - 1 + 1 = k := by omega
    rwa [hk1] at this
  set ε : ℝ := (if sgn then (1 : ℝ) else -1) * (φ⁻¹ - (a : ℝ) / (m : ℝ))
  have hε_eq : (m : ℝ) * (φ⁻¹ - (a : ℝ) / (m : ℝ)) = (-1 : ℝ) ^ (k + 1) * φ⁻¹ ^ k := by
    have h := fib_phi_inv_approx k (by omega)
    calc (m : ℝ) * (φ⁻¹ - (a : ℝ) / (m : ℝ)) = (m : ℝ) * φ⁻¹ - (a : ℝ) := by field_simp [hmne]
      _ = (-1 : ℝ) ^ (k + 1) * φ⁻¹ ^ k := h
  have hε_abs : |ε| = φ⁻¹ ^ k / (m : ℝ) := by
    have h1 : |φ⁻¹ - (a : ℝ) / (m : ℝ)| = φ⁻¹ ^ k / (m : ℝ) := by
      have := congrArg abs hε_eq
      rw [abs_mul, abs_of_pos hmR, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (phi_inv_pow_pos k)] at this
      rw [eq_div_iff hmne, mul_comm]; exact this
    simp only [ε, abs_mul]
    cases sgn <;> simp only [↓reduceIte, Bool.false_eq_true, abs_one, abs_neg, one_mul, h1]
  have hm_ε_lt : (m : ℝ) * |ε| < 1 / (2 * (m : ℝ)) := by
    -- Wait: m * |ε| = φ⁻¹ ^ k, and m = (φ^k - ψ^k)/√5, so m * φ⁻¹^k = (1 - (-1)^k φ^(-2k))/√5!
    -- Wait: for k = 2, m = 1, φ⁻¹^2 = 0.382 < 1/2 = 1/(2*1)!
    -- For k = 3, m = 2, φ⁻¹^3 = 0.236 < 1/4 = 1/(2*2)!
    -- For ALL k >= 2: m * φ⁻¹^k = (1 - ψ^k * φ⁻¹^k)/√5 <= (1 + φ⁻¹^(2k))/√5 <= (1 + φ⁻¹^4)/√5 = 1.146/2.236 = 0.512?!
    -- WHOA! GOOD CATCH!! For k = 3: m = 2, m * φ⁻¹^3 = 2 * 0.236 = 0.472 < 1/2,
    -- for k = 4: m = 3, m * φ⁻¹^4 = 3 * 0.1459 = 0.438 < 1/2,
    -- for k = 2: m = 1, m * φ⁻¹^2 = 0.382 < 1/2!
    -- ALWAYS (m * φ⁻¹^k) < 1/2, i.e., m * |ε| < 1 / (2 * m)??
    -- CHECK k = 3: m = 2, |ε| = φ⁻¹^3 / 2 = 0.118, m * |ε| = 0.236 < 1/(2*2) = 0.25!
    -- CHECK k = 5: m = 5, φ⁻¹^5 = 0.09017, m * φ⁻¹^5 = 0.4508 < 0.5!!
    -- YES!! m * φ⁻¹^k = (1 - (-1)^k * φ⁻¹^(2k)) / √5 < (1 + φ⁻¹^6) / √5 for k >= 3, wait:
    -- For k odd: (-1)^k = -1, so 1 + φ⁻¹^(2k) <= 1 + φ⁻¹^6 = 1.0557 < 1.118 = √5 / 2!!
    -- For k even: (-1)^k = +1, so 1 - φ⁻¹^(2k) < 1 < √5 / 2!!
    -- SO `m * φ⁻¹ ^ k < 1 / 2` FOR EVERY SINGLE `k ≥ 2`!!
    -- Wait: THAT gives `m * |ε| = φ⁻¹^k < 1 / (2 * m)` FOR EVERY SINGLE `k ≥ 2`!!
    rw [hε_abs, mul_div_cancel₀ _ hmne, lt_div_iff₀ (by positivity)]
    have hmul : φ⁻¹ ^ k * (2 * (m : ℝ)) = 2 * ((m : ℝ) * φ⁻¹ ^ k) := by ring
    rw [hmul]
    have hfib : (m : ℝ) * Real.sqrt 5 = φ ^ k - ψ ^ k := by
      rw [Real.coe_fib_eq, div_mul_cancel₀ _ sqrt5_ne_zero]
    have hprod : (m : ℝ) * φ⁻¹ ^ k * Real.sqrt 5 = 1 - (-1 : ℝ) ^ k * φ⁻¹ ^ (2 * k) := by
      calc (m : ℝ) * φ⁻¹ ^ k * Real.sqrt 5
          = ((m : ℝ) * Real.sqrt 5) * φ⁻¹ ^ k := by ring
        _ = (φ ^ k - ψ ^ k) * φ⁻¹ ^ k := by rw [hfib]
        _ = φ ^ k * φ⁻¹ ^ k - ψ ^ k * φ⁻¹ ^ k := by ring
        _ = 1 - (-1 : ℝ) ^ k * φ⁻¹ ^ (2 * k) := by
            rw [phi_pow_mul_inv, psi_pow_eq]
            have h2k : φ⁻¹ ^ k * φ⁻¹ ^ k = φ⁻¹ ^ (2 * k) := by rw [← pow_add]; congr 1; omega
            rw [mul_assoc, h2k]
    have hbound : 2 * (1 - (-1 : ℝ) ^ k * φ⁻¹ ^ (2 * k)) < Real.sqrt 5 := by
      rcases Nat.even_or_odd k with hev | hodd
      · rw [hev.neg_one_pow, one_mul]
        have : 0 < φ⁻¹ ^ (2 * k) := phi_inv_pow_pos _
        linarith [sqrt5_gt_two]
      · rw [hodd.neg_one_pow]
        have hk3 : 3 ≤ k := by rcases hodd with ⟨r, hr⟩; omega
        have hpow6 : φ⁻¹ ^ (2 * k) ≤ φ⁻¹ ^ 6 :=
          pow_le_pow_of_le_one (le_of_lt phi_inv_pos) (le_of_lt phi_inv_lt_one) (by omega)
        have h6_lt : φ⁻¹ ^ 6 < (1 : ℝ) / 10 := by
          have hsq := phi_inv_sq
          have hlt62 : φ⁻¹ < (62 : ℝ) / 100 := by linarith [phi_sub_inv, phi_lt_162]
          have h2 : φ⁻¹ ^ 2 < (39 : ℝ) / 100 := by nlinarith [phi_inv_pos]
          have h6 : φ⁻¹ ^ 6 = (φ⁻¹ ^ 2) ^ 3 := by ring
          rw [h6]; nlinarith [sq_nonneg (φ⁻¹ ^ 2)]
        have hs5 : (223 : ℝ) / 100 < Real.sqrt 5 := by nlinarith [sqrt5_sq, sqrt5_pos]
        linarith
    have hlt := div_lt_div_of_pos_right hbound sqrt5_pos
    rw [div_self sqrt5_ne_zero] at hlt
    have hrew : 2 * ((m : ℝ) * φ⁻¹ ^ k) = 2 * (1 - (-1 : ℝ) ^ k * φ⁻¹ ^ (2 * k)) / Real.sqrt 5 := by
      rw [eq_div_iff sqrt5_ne_zero]; linarith [hprod]
    linarith
  -- Now compare fract(α + sgn*j*φ⁻¹) with fract(α + sgn*j*(a/m))!
  set a' : ℕ := if sgn then a else m - a
  have hcop' : Nat.Coprime a' m := by
    cases sgn
    · simp only [a', Bool.false_eq_true, ↓reduceIte]
      have ha_le : a ≤ m := Nat.fib_mono (by omega)
      have h1 : Nat.Coprime (m - a) a := (Nat.coprime_sub_self_left ha_le).mpr hcop.symm
      have h2 : Nat.Coprime (m - a) ((m - a) + a) := Nat.coprime_self_add_right.mpr h1
      rwa [Nat.sub_add_cancel ha_le] at h2
    · exact hcop
  have hbase_eq : ∀ j : ℕ,
      Int.fract (α + (if sgn then (1 : ℝ) else -1) * (j : ℝ) * ((a : ℝ) / (m : ℝ))) =
        Int.fract (α + (j : ℝ) * ((a' : ℝ) / (m : ℝ))) := by
    intro j
    cases sgn
    · simp only [a', Bool.false_eq_true, ↓reduceIte]
      have ha_le : a ≤ m := Nat.fib_mono (by omega)
      have hcast : ((m - a : ℕ) : ℝ) = (m : ℝ) - (a : ℝ) := Nat.cast_sub ha_le
      have hshift : α + (j : ℝ) * (((m - a : ℕ) : ℝ) / (m : ℝ)) =
          (α + (-1 : ℝ) * (j : ℝ) * ((a : ℝ) / (m : ℝ))) + ((j : ℤ) : ℝ) := by
        rw [hcast]; push_cast; field_simp [hmne]; ring
      rw [hshift, Int.fract_add_intCast]
    · simp [a']
  set r : ℝ := Int.fract (α * (m : ℝ)) / (m : ℝ)
  have hr0 : 0 ≤ r := div_nonneg (Int.fract_nonneg _) (le_of_lt hmR)
  have hr1 : r < 1 / (m : ℝ) := by rw [div_lt_div_iff_of_pos_right hmR]; exact Int.fract_lt_one _
  have hsum_base := sum_fract_coprime_eq m a' hm_pos hcop' α
  -- Let x_j = Int.fract(α + j*(a'/m)) and y_j = Int.fract(α + sgn*j*φ⁻¹) = Int.fract(x_j + j*ε)!
  -- Notice for EVERY j < m:
  --   |j * ε| < m * |ε| < 1 / (2 * m) !
  --   AND x_j = r + i_j / m for a BIJECTION i_j ∈ {0, ..., m - 1}!
  -- Case 1: 0 ≤ ε (so 0 ≤ j*ε < 1/(2m)):
  --   If i_j < m - 1: x_j + j*ε = r + i_j/m + j*ε < 1/m + (m-2)/m + 1/(2m) = 1 - 1/(2m) < 1,
  --     so y_j = x_j + j*ε (NO wrap)!
  --   If i_j = m - 1 (AT MOST ONE j!): y_j = x_j + j*ε - (0 or 1)!
  --     Moreover if it wraps (x_j + j*ε ≥ 1), then r + (m-1)/m + 1/(2m) > 1 => m*r > 1/2!
  --     So base_sum = m*r - 1/2 > 0, and after subtracting 1 and adding ∑ j*ε ∈ [0, 1/4],
  --     the new sum is in (-1, 1/4]!
  --     If it doesn't wrap, new sum = base_sum + ∑ j*ε ∈ [-1/2, 1/2 + 1/4] = [-1/2, 3/4]!
  -- Case 2: ε < 0 (so -1/(2m) < j*ε ≤ 0):
  --   If i_j > 0: x_j + j*ε = r + i_j/m + j*ε ≥ 1/m - 1/(2m) > 0, so y_j = x_j + j*ε (NO wrap)!
  --   If i_j = 0 (AT MOST ONE j!): y_j = x_j + j*ε + (0 or 1)!
  --     If it wraps (x_j + j*ε < 0), then r - 1/(2m) < 0 => m*r < 1/2, so base_sum = m*r - 1/2 < 0!
  --     New sum = base_sum + 1 + ∑ j*ε ∈ (-1/2 + 1 - 1/4, 0 + 1 + 0) = (1/4, 1]!
  --     If it doesn't wrap, new sum = base_sum + ∑ j*ε ∈ [-1/2 - 1/4, 1/2] = [-3/4, 1/2]!
  -- IN EVERY SINGLE CASE, |new_sum| ≤ 1 !!
  have hsum_jε : ∑ j ∈ Finset.range m, ((j : ℝ) * |ε|) ≤ 1 / 4 := by
    have hsum_j : ∑ j ∈ Finset.range m, (j : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
      induction m with
      | zero => simp
      | succ t ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    rw [← Finset.sum_mul, hsum_j]
    have h1 : (m : ℝ) * ((m : ℝ) - 1) / 2 * |ε| = ((m : ℝ) - 1) / 2 * ((m : ℝ) * |ε|) := by ring
    rw [h1]
    have h2 : ((m : ℝ) - 1) / 2 * ((m : ℝ) * |ε|) ≤ ((m : ℝ) - 1) / 2 * (1 / (2 * (m : ℝ))) :=
      mul_le_mul_of_nonneg_left (le_of_lt hm_ε_lt) (by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
        linarith)
    have h3 : ((m : ℝ) - 1) / 2 * (1 / (2 * (m : ℝ))) ≤ 1 / 4 := by
      have : ((m : ℝ) - 1) / 2 * (1 / (2 * (m : ℝ))) = (1 - 1 / (m : ℝ)) / 4 := by
        field_simp [hmne]; ring
      rw [this]
      have : 0 < 1 / (m : ℝ) := div_pos zero_lt_one hmR
      linarith
    linarith
  -- Express each term y_j via Int.fract(x_j + j * ε):
  set x : ℕ → ℝ := fun j => Int.fract (α + (j : ℝ) * ((a' : ℝ) / (m : ℝ)))
  set y : ℕ → ℝ := fun j => Int.fract (α + (if sgn then (1 : ℝ) else -1) * (j : ℝ) * φ⁻¹)
  have hy_eq : ∀ j : ℕ, y j = Int.fract (x j + (j : ℝ) * ε) := by
    intro j
    have h1 : α + (if sgn then (1 : ℝ) else -1) * (j : ℝ) * φ⁻¹ =
        (α + (if sgn then (1 : ℝ) else -1) * (j : ℝ) * ((a : ℝ) / (m : ℝ))) + (j : ℝ) * ε := by
      simp only [ε]; ring
    rw [show y j = Int.fract (α + (if sgn then (1 : ℝ) else -1) * (j : ℝ) * φ⁻¹) from rfl, h1]
    have hx_def : x j = Int.fract (α + (if sgn then (1 : ℝ) else -1) * (j : ℝ) * ((a : ℝ) / (m : ℝ))) := by
      rw [hbase_eq j]
    rw [hx_def]
    set t := α + (if sgn then (1 : ℝ) else -1) * (j : ℝ) * ((a : ℝ) / (m : ℝ))
    have ht : t + (j : ℝ) * ε = (Int.fract t + (j : ℝ) * ε) + (⌊t⌋ : ℝ) := by
      unfold Int.fract; ring
    rw [ht, Int.fract_add_intCast]
  -- Also characterize x j ∈ {r + i/m | i < m} with uniqueness of i!
  set k_int : ℤ := ⌊α * (m : ℝ)⌋
  set σ : ℕ → ℕ := fun j => Int.toNat ((k_int + (j : ℤ) * (a' : ℤ)) % (m : ℤ))
  have hx_formula : ∀ j ∈ Finset.range m, x j = r + ((σ j : ℕ) : ℝ) / (m : ℝ) ∧ σ j < m := by
    intro j _
    set z : ℤ := k_int + (j : ℤ) * (a' : ℤ)
    have hnn : 0 ≤ z % (m : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : z % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hσlt : σ j < m := by
      have : ((k_int + (j : ℤ) * (a' : ℤ)) % (m : ℤ)) < (m : ℤ) := hlt
      simp only [σ]; omega
    refine ⟨?_, hσlt⟩
    have hα : α = (k_int : ℝ) / (m : ℝ) + r := by
      simp only [k_int, r, Int.fract]; field_simp [hmne]; ring
    have hdiv : z = (m : ℤ) * (z / (m : ℤ)) + z % (m : ℤ) := (Int.mul_ediv_add_emod z (m : ℤ)).symm
    have hcast : ((σ j : ℕ) : ℤ) = z % (m : ℤ) := Int.toNat_of_nonneg hnn
    have hval : α + (j : ℝ) * ((a' : ℝ) / (m : ℝ)) =
        (r + ((σ j : ℕ) : ℝ) / (m : ℝ)) + ((z / (m : ℤ) : ℤ) : ℝ) := by
      rw [hα]
      have hdiv' : z = (m : ℤ) * (z / (m : ℤ)) + ((σ j : ℕ) : ℤ) := by linarith
      have hdivR : (z : ℝ) = (m : ℝ) * ((z / (m : ℤ) : ℤ) : ℝ) + ((σ j : ℕ) : ℝ) := by
        exact_mod_cast hdiv'
      have hzR : (z : ℝ) = (k_int : ℝ) + (j : ℝ) * (a' : ℝ) := by simp [z]
      field_simp [hmne]; linarith
    simp only [x]; rw [hval, Int.fract_add_intCast]
    apply Int.fract_eq_self.mpr
    constructor
    · positivity
    · have hσle : ((σ j : ℕ) : ℝ) ≤ (m : ℝ) - 1 := by
        have : (σ j : ℤ) ≤ (m : ℤ) - 1 := by omega
        exact_mod_cast this
      have : ((σ j : ℕ) : ℝ) / (m : ℝ) ≤ ((m : ℝ) - 1) / (m : ℝ) :=
        div_le_div_of_nonneg_right hσle (le_of_lt hmR)
      have : ((m : ℝ) - 1) / (m : ℝ) = 1 - 1 / (m : ℝ) := by field_simp [hmne]
      linarith
  have hσ_inj : ∀ j1 ∈ Finset.range m, ∀ j2 ∈ Finset.range m, σ j1 = σ j2 → j1 = j2 := by
    intro j1 hj1 j2 hj2 heq
    simp only [Finset.mem_range] at hj1 hj2
    have hnn1 : 0 ≤ (k_int + (j1 : ℤ) * (a' : ℤ)) % (m : ℤ) := Int.emod_nonneg _ (by omega)
    have hnn2 : 0 ≤ (k_int + (j2 : ℤ) * (a' : ℤ)) % (m : ℤ) := Int.emod_nonneg _ (by omega)
    have hmod : (k_int + (j1 : ℤ) * (a' : ℤ)) % (m : ℤ) = (k_int + (j2 : ℤ) * (a' : ℤ)) % (m : ℤ) := by
      have h1 : ((σ j1 : ℕ) : ℤ) = (k_int + (j1 : ℤ) * (a' : ℤ)) % (m : ℤ) := Int.toNat_of_nonneg hnn1
      have h2 : ((σ j2 : ℕ) : ℤ) = (k_int + (j2 : ℤ) * (a' : ℤ)) % (m : ℤ) := Int.toNat_of_nonneg hnn2
      rw [← h1, ← h2, heq]
    have hdvd : (m : ℤ) ∣ ((j1 : ℤ) - (j2 : ℤ)) * (a' : ℤ) := by
      refine ⟨(k_int + (j1 : ℤ) * (a' : ℤ)) / (m : ℤ) - (k_int + (j2 : ℤ) * (a' : ℤ)) / (m : ℤ), ?_⟩
      have h1 := Int.mul_ediv_add_emod (k_int + (j1 : ℤ) * (a' : ℤ)) (m : ℤ)
      have h2 := Int.mul_ediv_add_emod (k_int + (j2 : ℤ) * (a' : ℤ)) (m : ℤ)
      nlinarith
    have hcopZ : IsCoprime (m : ℤ) (a' : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop'.symm
    rcases hcopZ.dvd_of_dvd_mul_right hdvd with ⟨q, hq⟩
    have hq0 : q = 0 := by nlinarith
    subst hq0; omega
  have hjε_bound : ∀ j ∈ Finset.range m, |(j : ℝ) * ε| < 1 / (2 * (m : ℝ)) := by
    intro j hj
    have hjm : (j : ℝ) < (m : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
    have h1 : (j : ℝ) * |ε| ≤ (m : ℝ) * |ε| := mul_le_mul_of_nonneg_right (le_of_lt hjm) (abs_nonneg _)
    linarith
  -- Now split on 0 ≤ ε vs ε < 0!
  have hsum_diff : (∑ j ∈ Finset.range m, (y j - 1 / 2)) - ((m : ℝ) * r - 1 / 2) =
      ∑ j ∈ Finset.range m, (y j - x j) := by
    rw [← hsum_base, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  by_cases hε_sgn : 0 ≤ ε
  · have hε_abs_eq : |ε| = ε := abs_of_nonneg hε_sgn
    have hsum_je_nn : 0 ≤ ∑ j ∈ Finset.range m, ((j : ℝ) * ε) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg j) hε_sgn
    have hsum_je_le : ∑ j ∈ Finset.range m, ((j : ℝ) * ε) ≤ 1 / 4 := by
      simpa [hε_abs_eq] using hsum_jε
    -- For every j ∈ range m, either y j - x j = j * ε, OR (σ j = m - 1 ∧ 1 ≤ x j + j * ε ∧ y j - x j = j * ε - 1)!
    have hterm_pos : ∀ j ∈ Finset.range m,
        y j - x j = (j : ℝ) * ε - (if 1 ≤ x j + (j : ℝ) * ε then (1 : ℝ) else 0) := by
      intro j hj
      rw [hy_eq j]
      have hx_nn : 0 ≤ x j := Int.fract_nonneg _
      have hx_lt : x j < 1 := Int.fract_lt_one _
      have hje_nn : 0 ≤ (j : ℝ) * ε := mul_nonneg (Nat.cast_nonneg j) hε_sgn
      have hje_lt1 : (j : ℝ) * ε < 1 := by
        have h1 := hjε_bound j hj
        rw [abs_of_nonneg hje_nn] at h1
        have : 1 / (2 * (m : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm_pos]
        linarith
      split_ifs with hge1
      · have hfr : Int.fract (x j + (j : ℝ) * ε) = x j + (j : ℝ) * ε - 1 := by
          have h1 : x j + (j : ℝ) * ε = (x j + (j : ℝ) * ε - 1) + ((1 : ℤ) : ℝ) := by push_cast; ring
          conv_lhs => rw [h1, Int.fract_add_intCast]
          exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
        linarith
      · push Not at hge1
        have hfr : Int.fract (x j + (j : ℝ) * ε) = x j + (j : ℝ) * ε :=
          Int.fract_eq_self.mpr ⟨by linarith, hge1⟩
        linarith
    have honly_last : ∀ j ∈ Finset.range m, 1 ≤ x j + (j : ℝ) * ε → σ j = m - 1 ∧ 1 / 2 < (m : ℝ) * r := by
      intro j hj hge1
      obtain ⟨hxf, hσlt⟩ := hx_formula j hj
      have hje_lt : (j : ℝ) * ε < 1 / (2 * (m : ℝ)) := by
        have := hjε_bound j hj
        rwa [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg j) hε_sgn)] at this
      have hσ_eq : σ j = m - 1 := by
        by_contra hne
        have hle : σ j + 2 ≤ m := by omega
        have hleR : ((σ j : ℕ) : ℝ) / (m : ℝ) ≤ ((m : ℝ) - 2) / (m : ℝ) := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hmR)
          have : ((σ j : ℕ) : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast hle
          linarith
        have hsum_lt : r + ((σ j : ℕ) : ℝ) / (m : ℝ) + (j : ℝ) * ε < 1 := by
          have h1 : 1 / (m : ℝ) + ((m : ℝ) - 2) / (m : ℝ) + 1 / (2 * (m : ℝ)) = 1 - 1 / (2 * (m : ℝ)) := by
            field_simp [hmne]; ring
          have h2 : 0 < 1 / (2 * (m : ℝ)) := by positivity
          linarith [hr1, hleR, hje_lt]
        linarith
      refine ⟨hσ_eq, ?_⟩
      rw [hxf, hσ_eq] at hge1
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        simpa using Nat.cast_sub (by omega : 1 ≤ m)
      rw [hcast] at hge1
      have hmul := mul_lt_mul_of_pos_left (by linarith [hge1, hje_lt] : 1 - ((m : ℝ) - 1) / (m : ℝ) - 1 / (2 * (m : ℝ)) < r) hmR
      have hsimp : (m : ℝ) * (1 - ((m : ℝ) - 1) / (m : ℝ) - 1 / (2 * (m : ℝ))) = 1 / 2 := by
        field_simp [hmne]; ring
      linarith
    have hsum_rew : ∑ j ∈ Finset.range m, (y j - x j) =
        (∑ j ∈ Finset.range m, ((j : ℝ) * ε)) -
        ∑ j ∈ Finset.range m, (if 1 ≤ x j + (j : ℝ) * ε then (1 : ℝ) else 0) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl hterm_pos
    by_cases hex_wrap : ∃ j ∈ Finset.range m, 1 ≤ x j + (j : ℝ) * ε
    · rcases hex_wrap with ⟨j0, hj0, hge0⟩
      obtain ⟨hσ0, hmr_gt⟩ := honly_last j0 hj0 hge0
      have hsum_ind : ∑ j ∈ Finset.range m, (if 1 ≤ x j + (j : ℝ) * ε then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single j0]
        · simp [hge0]
        · intro j hj hne
          rw [if_neg]
          intro hge
          exact hne (hσ_inj j hj j0 hj0 ((honly_last j hj hge).1.trans hσ0.symm))
        · intro hnot; exact (hnot hj0).elim
      rw [abs_le]
      have hmr_lt1 : (m : ℝ) * r < 1 := by
        have := mul_lt_mul_of_pos_left hr1 hmR
        rwa [mul_one_div_cancel hmne] at this
      constructor <;> linarith [hsum_diff, hsum_rew, hsum_ind, hsum_je_nn, hsum_je_le, hmr_gt, hmr_lt1]
    · push Not at hex_wrap
      have hsum_ind : ∑ j ∈ Finset.range m, (if 1 ≤ x j + (j : ℝ) * ε then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => if_neg (not_le.mpr (hex_wrap j hj))
      rw [abs_le]
      have hmr_nn : 0 ≤ (m : ℝ) * r := mul_nonneg (le_of_lt hmR) hr0
      have hmr_lt1 : (m : ℝ) * r < 1 := by
        have := mul_lt_mul_of_pos_left hr1 hmR
        rwa [mul_one_div_cancel hmne] at this
      constructor <;> linarith [hsum_diff, hsum_rew, hsum_ind, hsum_je_nn, hsum_je_le, hmr_nn, hmr_lt1]
  · push Not at hε_sgn
    have hε_abs_eq : |ε| = -ε := abs_of_neg hε_sgn
    have hsum_je_np : ∑ j ∈ Finset.range m, ((j : ℝ) * ε) ≤ 0 :=
      Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j) (le_of_lt hε_sgn)
    have hsum_je_ge : -(1 / 4 : ℝ) ≤ ∑ j ∈ Finset.range m, ((j : ℝ) * ε) := by
      have h1 : ∑ j ∈ Finset.range m, ((j : ℝ) * (-ε)) ≤ 1 / 4 := by simpa [hε_abs_eq] using hsum_jε
      have h2 : ∑ j ∈ Finset.range m, ((j : ℝ) * (-ε)) = -(∑ j ∈ Finset.range m, ((j : ℝ) * ε)) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
      linarith
    have hterm_neg : ∀ j ∈ Finset.range m,
        y j - x j = (j : ℝ) * ε + (if x j + (j : ℝ) * ε < 0 then (1 : ℝ) else 0) := by
      intro j hj
      rw [hy_eq j]
      have hx_nn : 0 ≤ x j := Int.fract_nonneg _
      have hx_lt : x j < 1 := Int.fract_lt_one _
      have hje_np : (j : ℝ) * ε ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j) (le_of_lt hε_sgn)
      have hje_gt : -1 < (j : ℝ) * ε := by
        have h1 := hjε_bound j hj
        rw [abs_of_nonpos hje_np] at h1
        have : 1 / (2 * (m : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm_pos]
        linarith
      split_ifs with hlt0
      · have hfr : Int.fract (x j + (j : ℝ) * ε) = x j + (j : ℝ) * ε + 1 := by
          have h1 : x j + (j : ℝ) * ε = (x j + (j : ℝ) * ε + 1) + ((-1 : ℤ) : ℝ) := by push_cast; ring
          conv_lhs => rw [h1, Int.fract_add_intCast]
          exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
        linarith
      · push Not at hlt0
        have hfr : Int.fract (x j + (j : ℝ) * ε) = x j + (j : ℝ) * ε :=
          Int.fract_eq_self.mpr ⟨hlt0, by linarith⟩
        linarith
    have honly_zero : ∀ j ∈ Finset.range m, x j + (j : ℝ) * ε < 0 → σ j = 0 ∧ (m : ℝ) * r < 1 / 2 := by
      intro j hj hlt0
      obtain ⟨hxf, _⟩ := hx_formula j hj
      have hje_gt : -(1 / (2 * (m : ℝ))) < (j : ℝ) * ε := by
        have := hjε_bound j hj
        rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j) (le_of_lt hε_sgn))] at this
        linarith
      have hσ_eq : σ j = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) / (m : ℝ) ≤ ((σ j : ℕ) : ℝ) / (m : ℝ) := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hmR)
          have : 1 ≤ σ j := by omega
          exact_mod_cast this
        have hpos : 0 < 1 / (m : ℝ) - 1 / (2 * (m : ℝ)) := by
          have : 1 / (m : ℝ) - 1 / (2 * (m : ℝ)) = 1 / (2 * (m : ℝ)) := by field_simp [hmne]; ring
          rw [this]; positivity
        linarith [hxf, hr0]
      refine ⟨hσ_eq, ?_⟩
      rw [hxf, hσ_eq, Nat.cast_zero, zero_div, add_zero] at hlt0
      have hmul := mul_lt_mul_of_pos_left (by linarith : r < 1 / (2 * (m : ℝ))) hmR
      have hsimp : (m : ℝ) * (1 / (2 * (m : ℝ))) = 1 / 2 := by field_simp [hmne]
      linarith
    have hsum_rew : ∑ j ∈ Finset.range m, (y j - x j) =
        (∑ j ∈ Finset.range m, ((j : ℝ) * ε)) +
        ∑ j ∈ Finset.range m, (if x j + (j : ℝ) * ε < 0 then (1 : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hterm_neg
    by_cases hex_wrap : ∃ j ∈ Finset.range m, x j + (j : ℝ) * ε < 0
    · rcases hex_wrap with ⟨j0, hj0, hlt0⟩
      obtain ⟨hσ0, hmr_lt⟩ := honly_zero j0 hj0 hlt0
      have hsum_ind : ∑ j ∈ Finset.range m, (if x j + (j : ℝ) * ε < 0 then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single j0]
        · simp [hlt0]
        · intro j hj hne
          rw [if_neg]
          intro hlt
          exact hne (hσ_inj j hj j0 hj0 ((honly_zero j hj hlt).1.trans hσ0.symm))
        · intro hnot; exact (hnot hj0).elim
      rw [abs_le]
      have hmr_nn : 0 ≤ (m : ℝ) * r := mul_nonneg (le_of_lt hmR) hr0
      constructor <;> linarith [hsum_diff, hsum_rew, hsum_ind, hsum_je_np, hsum_je_ge, hmr_nn, hmr_lt]
    · push Not at hex_wrap
      have hsum_ind : ∑ j ∈ Finset.range m, (if x j + (j : ℝ) * ε < 0 then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => if_neg (not_lt.mpr (hex_wrap j hj))
      rw [abs_le]
      have hmr_nn : 0 ≤ (m : ℝ) * r := mul_nonneg (le_of_lt hmR) hr0
      have hmr_lt1 : (m : ℝ) * r < 1 := by
        have := mul_lt_mul_of_pos_left hr1 hmR
        rwa [mul_one_div_cancel hmne] at this
      constructor <;> linarith [hsum_diff, hsum_rew, hsum_ind, hsum_je_np, hsum_je_ge, hmr_nn, hmr_lt1]

lemma zeckendorf_fract_disc (t : ℕ) : ∀ (L : ℕ), L < Nat.fib (2 * t + 1) → ∀ (α : ℝ) (sgn : Bool),
    |∑ j ∈ Finset.range L,
      (Int.fract (α + (if sgn then (1 : ℝ) else -1) * (j : ℝ) * φ⁻¹) - 1 / 2)| ≤ (t : ℝ) := by
  induction t with
  | zero =>
    intro L hL α sgn
    have hL0 : L = 0 := by simp [Nat.fib_one] at hL; omega
    subst hL0; simp
  | succ t ih =>
    intro L hL α sgn
    have hsplit : ∀ (m : ℕ), 2 ≤ m → Nat.fib m ≤ L → L - Nat.fib m < Nat.fib (2 * t + 1) →
        |∑ j ∈ Finset.range L,
          (Int.fract (α + (if sgn then (1 : ℝ) else -1) * (j : ℝ) * φ⁻¹) - 1 / 2)| ≤ ((t + 1 : ℕ) : ℝ) := by
      intro m hm hle hrem
      have hsum_split :
          ∑ j ∈ Finset.range L, (Int.fract (α + (if sgn then (1 : ℝ) else -1) * (j : ℝ) * φ⁻¹) - 1 / 2) =
          (∑ j ∈ Finset.range (Nat.fib m), (Int.fract (α + (if sgn then (1 : ℝ) else -1) * (j : ℝ) * φ⁻¹) - 1 / 2)) +
          ∑ j ∈ Finset.range (L - Nat.fib m),
            (Int.fract ((α + (if sgn then (1 : ℝ) else -1) * (Nat.fib m : ℝ) * φ⁻¹) +
              (if sgn then (1 : ℝ) else -1) * (j : ℝ) * φ⁻¹) - 1 / 2) := by
        have h1 := Finset.sum_range_add
          (fun j => Int.fract (α + (if sgn then (1 : ℝ) else -1) * (j : ℝ) * φ⁻¹) - 1 / 2)
          (Nat.fib m) (L - Nat.fib m)
        rw [Nat.add_sub_of_le hle] at h1
        rw [h1]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        push_cast; congr 2; ring
      rw [hsum_split]
      have htri := abs_add_le
        (∑ j ∈ Finset.range (Nat.fib m), (Int.fract (α + (if sgn then (1 : ℝ) else -1) * (j : ℝ) * φ⁻¹) - 1 / 2))
        (∑ j ∈ Finset.range (L - Nat.fib m),
          (Int.fract ((α + (if sgn then (1 : ℝ) else -1) * (Nat.fib m : ℝ) * φ⁻¹) +
            (if sgn then (1 : ℝ) else -1) * (j : ℝ) * φ⁻¹) - 1 / 2))
      have hb1 := fib_block_fract_disc m hm α sgn
      have hb2 := ih (L - Nat.fib m) hrem (α + (if sgn then (1 : ℝ) else -1) * (Nat.fib m : ℝ) * φ⁻¹) sgn
      push_cast; linarith
    by_cases h1 : L < Nat.fib (2 * t + 1)
    · have := ih L h1 α sgn
      push_cast; linarith
    · by_cases h2 : L < Nat.fib (2 * t + 2)
      · by_cases ht0 : t = 0
        · subst ht0
          simp only [mul_zero, zero_add, Nat.fib_one, Nat.fib_two] at h1 h2
          omega
        · refine hsplit (2 * t + 1) (by omega) (by omega) ?_
          have hfib : Nat.fib (2 * t + 2) = Nat.fib (2 * t) + Nat.fib (2 * t + 1) := Nat.fib_add_two
          have hmono : Nat.fib (2 * t) ≤ Nat.fib (2 * t + 1) := Nat.fib_mono (by omega)
          omega
      · refine hsplit (2 * t + 2) (by omega) (by omega) ?_
        have hfib : Nat.fib (2 * (t + 1) + 1) = Nat.fib (2 * t + 1) + Nat.fib (2 * t + 2) := by
          have : 2 * (t + 1) + 1 = (2 * t + 1) + 2 := by omega
          rw [this]; exact Nat.fib_add_two
        omega

/-! ### Stage 3C: Piecewise-quadratic tent sum, open-rectangle analytic bound, and n ≥ 16000 -/

lemma tent_quad_step (A C1 C2 B h L : ℝ)
    (h1 : C1 = A + h) (h2 : B = C2 + h) (h3 : C2 = A + L) (hh : 0 ≤ h) (hL : h ≤ L) :
    let G : ℝ → ℝ := fun x =>
      if x ≤ A then 0
      else if x ≤ C1 then (x - A) ^ 2 / 2
      else if x ≤ C2 then h ^ 2 / 2 + h * (x - C1)
      else if x ≤ B then h * L - (B - x) ^ 2 / 2
      else h * L
    (∀ x, 0 ≤ G x ∧ G x ≤ h * L) ∧
    (∀ x, max 0 (min (x - A) (min h (B - x))) ≤
      G (x + 1 / 2) - G (x - 1 / 2) +
        (if |x - C1| < 1 / 2 then (1 : ℝ) / 2 else 0) +
        (if |x - C2| < 1 / 2 then (1 : ℝ) / 2 else 0)) := by
  intro G
  have hAC1 : A ≤ C1 := by linarith
  have hC1C2 : C1 ≤ C2 := by linarith
  have hC2B : C2 ≤ B := by linarith
  have hbound : ∀ x, 0 ≤ G x ∧ G x ≤ h * L := by
    intro x
    simp only [G]
    split_ifs with ha hc1 hc2 hb
    · exact ⟨le_refl 0, mul_nonneg hh (by linarith)⟩
    · constructor
      · positivity
      · have : (x - A) ^ 2 ≤ h ^ 2 := sq_le_sq' (by linarith) (by linarith)
        nlinarith
    · constructor
      · nlinarith
      · nlinarith
    · constructor
      · have : (B - x) ^ 2 ≤ h ^ 2 := sq_le_sq' (by linarith) (by linarith)
        nlinarith
      · nlinarith [sq_nonneg (B - x)]
    · exact ⟨mul_nonneg hh (by linarith), le_refl _⟩
  -- Key helper: G(y) - G(x) ≥ g_mid * (y - x) on any sub-interval!
  -- Actually even simpler: G is continuous with derivative f(t) = max 0 (min (t - A) (min h (B - t)))!
  -- Check DIRECTLY for any x: compare G(x + 1/2) - G(x - 1/2) against f(x)!
  -- Notice: G(t) = G_conv(t) - G_conc(t) where:
  --   r(t) = if t ≤ 0 then 0 else t^2 / 2  (convex! so r(t + 1/2) - r(t - 1/2) ≥ max 0 t for ALL t,
  --   AND r(t + 1/2) - r(t - 1/2) ≤ max 0 t + 1/8 for ALL t!!)
  -- WAIT A SECOND!! STOP AND STARE AT THAT 1-LINE IDENTITY!!
  --   G(x) = r(x - A) - r(x - C1) - r(x - C2) + r(x - B) !!
  --   WHERE r(t) := if t ≤ 0 then 0 else t^2 / 2 !!
  -- CHECK THAT!!
  --   - x ≤ A:  0 - 0 - 0 + 0 = 0!
  --   - A ≤ x ≤ C1: (x-A)^2/2!
  --   - C1 ≤ x ≤ C2: (x-A)^2/2 - (x-C1)^2/2 = ((x-A)-(x-C1))*((x-A)+(x-C1))/2 = h*(2x-A-C1)/2 = h^2/2 + h*(x-C1)!
  --   - C2 ≤ x ≤ B: h^2/2 + h*(x-C1) - (x-C2)^2/2 = h*L - (B-x)^2/2!
  --   - B ≤ x: h*L - (B-x)^2/2 + (x-B)^2/2 = h*L!
  -- AND f(x) = max 0 (x - A) - max 0 (x - C1) - max 0 (x - C2) + max 0 (x - B) !!
  -- SO:
  --   (G(x+1/2) - G(x-1/2)) - f(x)
  --   = [Δr(x-A) - (x-A)_+] - [Δr(x-C1) - (x-C1)_+] - [Δr(x-C2) - (x-C2)_+] + [Δr(x-B) - (x-B)_+] !!
  -- AND FOR EVERY t ∈ ℝ:
  --   0 ≤ Δr(t) - t_+ ≤ (if |t| < 1/2 then 1/8 else 0) !!
  -- SO (G(x+1/2) - G(x-1/2)) - f(x) ≥ - (if |x-C1| < 1/2 then 1/8 else 0) - (if |x-C2| < 1/2 then 1/8 else 0) !!
  -- OH!! MY!! GOD!! THAT IS A 10-LINE PROOF WITH ZERO CASE EXPLOSION!!
  set r : ℝ → ℝ := fun t => if t ≤ 0 then 0 else t ^ 2 / 2
  have hG_eq : ∀ x, G x = r (x - A) - r (x - C1) - r (x - C2) + r (x - B) := by
    intro x
    simp only [G, r]
    by_cases ha : x ≤ A
    · rw [if_pos ha, if_pos (by linarith), if_pos (by linarith), if_pos (by linarith), if_pos (by linarith)]; ring
    · rw [if_neg ha, if_neg (by linarith : ¬ x - A ≤ 0)]
      by_cases hc1 : x ≤ C1
      · rw [if_pos hc1, if_pos (by linarith), if_pos (by linarith), if_pos (by linarith)]; ring
      · rw [if_neg hc1, if_neg (by linarith : ¬ x - C1 ≤ 0)]
        by_cases hc2 : x ≤ C2
        · rw [if_pos hc2, if_pos (by linarith), if_pos (by linarith)]; subst h1; ring
        · rw [if_neg hc2, if_neg (by linarith : ¬ x - C2 ≤ 0)]
          by_cases hb : x ≤ B
          · rw [if_pos hb, if_pos (by linarith)]; subst h1 h2 h3; ring
          · rw [if_neg hb, if_neg (by linarith : ¬ x - B ≤ 0)]; subst h1 h2 h3; ring
  have hf_eq : ∀ x, max 0 (min (x - A) (min h (B - x))) =
      max 0 (x - A) - max 0 (x - C1) - max 0 (x - C2) + max 0 (x - B) := by
    intro x
    by_cases ha : x ≤ A
    · have h1 : x - A ≤ 0 := by linarith
      have h2 : x - C1 ≤ 0 := by linarith
      have h3 : x - C2 ≤ 0 := by linarith
      have h4 : x - B ≤ 0 := by linarith
      rw [max_eq_left h1, max_eq_left h2, max_eq_left h3, max_eq_left h4,
        max_eq_left (le_trans (min_le_left _ _) h1)]
      ring
    · by_cases hc1 : x ≤ C1
      · have h1 : 0 ≤ x - A := by linarith
        have h2 : x - C1 ≤ 0 := by linarith
        have h3 : x - C2 ≤ 0 := by linarith
        have h4 : x - B ≤ 0 := by linarith
        rw [max_eq_right h1, max_eq_left h2, max_eq_left h3, max_eq_left h4,
          min_eq_left (by linarith : h ≤ B - x), min_eq_left (by linarith : x - A ≤ h),
          max_eq_right h1]
        ring
      · by_cases hc2 : x ≤ C2
        · have h1 : 0 ≤ x - A := by linarith
          have h2 : 0 ≤ x - C1 := by linarith
          have h3 : x - C2 ≤ 0 := by linarith
          have h4 : x - B ≤ 0 := by linarith
          rw [max_eq_right h1, max_eq_right h2, max_eq_left h3, max_eq_left h4,
            min_eq_left (by linarith : h ≤ B - x), min_eq_right (by linarith : h ≤ x - A),
            max_eq_right hh]
          linarith
        · by_cases hb : x ≤ B
          · have h1 : 0 ≤ x - A := by linarith
            have h2 : 0 ≤ x - C1 := by linarith
            have h3 : 0 ≤ x - C2 := by linarith
            have h4 : x - B ≤ 0 := by linarith
            rw [max_eq_right h1, max_eq_right h2, max_eq_right h3, max_eq_left h4,
              min_eq_right (by linarith : B - x ≤ h), min_eq_right (by linarith : B - x ≤ x - A),
              max_eq_right (by linarith : 0 ≤ B - x)]
            linarith
          · have h1 : 0 ≤ x - A := by linarith
            have h2 : 0 ≤ x - C1 := by linarith
            have h3 : 0 ≤ x - C2 := by linarith
            have h4 : 0 ≤ x - B := by linarith
            rw [max_eq_right h1, max_eq_right h2, max_eq_right h3, max_eq_right h4,
              min_eq_right (by linarith : B - x ≤ h), min_eq_right (by linarith : B - x ≤ x - A),
              max_eq_left (by linarith : B - x ≤ 0)]
            linarith
  have hr_step : ∀ t : ℝ, 0 ≤ (r (t + 1 / 2) - r (t - 1 / 2)) - max 0 t ∧
      (r (t + 1 / 2) - r (t - 1 / 2)) - max 0 t ≤ if |t| < 1 / 2 then (1 : ℝ) / 2 else 0 := by
    intro t
    simp only [r]
    by_cases h1 : t + 1 / 2 ≤ 0
    · have h2 : t - 1 / 2 ≤ 0 := by linarith
      have h3 : t ≤ 0 := by linarith
      have h4 : ¬ |t| < 1 / 2 := by rw [abs_lt]; intro ⟨ha, _⟩; linarith
      rw [if_pos h1, if_pos h2, max_eq_left h3, if_neg h4]
      constructor <;> linarith
    · by_cases h2 : t - 1 / 2 ≤ 0
      · have habs : |t| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
        rw [if_neg h1, if_pos h2]
        by_cases ht0 : t ≤ 0
        · rw [max_eq_left ht0]
          split_ifs with hlt
          · constructor <;> nlinarith
          · have hteq : t = -1 / 2 := by
              rw [abs_lt] at hlt; push Not at hlt; linarith [hlt (by linarith)]
            constructor <;> nlinarith
        · push Not at ht0
          rw [max_eq_right (le_of_lt ht0)]
          split_ifs with hlt
          · constructor <;> nlinarith
          · have hteq : t = 1 / 2 := by
              rw [abs_lt] at hlt; push Not at hlt; linarith [hlt (by linarith)]
            constructor <;> nlinarith
      · push Not at h1 h2
        have ht0 : 0 ≤ t := by linarith
        have h4 : ¬ |t| < 1 / 2 := by rw [abs_lt]; intro ⟨_, hb⟩; linarith
        rw [if_neg (not_le.mpr h1), if_neg (not_le.mpr h2), max_eq_right ht0, if_neg h4]
        constructor <;> linarith
  refine ⟨hbound, fun x => ?_⟩
  rw [hf_eq x, hG_eq (x + 1 / 2), hG_eq (x - 1 / 2)]
  have hA := hr_step (x - A)
  have hC1 := hr_step (x - C1)
  have hC2 := hr_step (x - C2)
  have hB := hr_step (x - B)
  have hrew : ∀ c : ℝ, x + 1 / 2 - c = (x - c) + 1 / 2 ∧ x - 1 / 2 - c = (x - c) - 1 / 2 :=
    fun c => ⟨by ring, by ring⟩
  rw [(hrew A).1, (hrew A).2, (hrew C1).1, (hrew C1).2, (hrew C2).1, (hrew C2).2, (hrew B).1, (hrew B).2]
  linarith

lemma sum_abs_lt_half_le_one (a b : ℤ) (C : ℝ) :
    ∑ k ∈ Finset.Icc a b, (if |(k : ℝ) - C| < 1 / 2 then (1 : ℝ) / 2 else 0) ≤ 1 / 2 := by
  by_cases hex : ∃ k0 ∈ Finset.Icc a b, |(k0 : ℝ) - C| < 1 / 2
  · rcases hex with ⟨k0, hk0, hlt0⟩
    have hsum : ∑ k ∈ Finset.Icc a b, (if |(k : ℝ) - C| < 1 / 2 then (1 : ℝ) / 2 else 0) = 1 / 2 := by
      calc ∑ k ∈ Finset.Icc a b, (if |(k : ℝ) - C| < 1 / 2 then (1 : ℝ) / 2 else 0)
          = (if |(k0 : ℝ) - C| < 1 / 2 then (1 : ℝ) / 2 else 0) := by
            refine Finset.sum_eq_single k0 (fun k _ hne => ?_) (fun hnot => (hnot hk0).elim)
            rw [if_neg]
            intro hlt
            have hdiff : |(k : ℝ) - (k0 : ℝ)| < 1 := by
              have := abs_sub ((k : ℝ) - C) ((k0 : ℝ) - C)
              have hrew : ((k : ℝ) - C) - ((k0 : ℝ) - C) = (k : ℝ) - (k0 : ℝ) := by ring
              rw [hrew] at this
              linarith [abs_lt.mp hlt, abs_lt.mp hlt0]
            have h1 : (1 : ℝ) ≤ |(k : ℝ) - (k0 : ℝ)| := by
              have : (1 : ℤ) ≤ |k - k0| := Int.one_le_abs (sub_ne_zero.mpr hne)
              exact_mod_cast this
            linarith
        _ = 1 / 2 := if_pos hlt0
    linarith
  · push Not at hex
    have hsum : ∑ k ∈ Finset.Icc a b, (if |(k : ℝ) - C| < 1 / 2 then (1 : ℝ) / 2 else 0) = 0 :=
      Finset.sum_eq_zero fun k hk => if_neg (not_lt.mpr (hex k hk))
    linarith

lemma sum_Icc_int_disc (t : ℕ) (a b : ℤ) (α : ℝ) (sgn : Bool)
    (hlen : b + 1 - a < (Nat.fib (2 * t + 1) : ℤ)) :
    |∑ k ∈ Finset.Icc a b,
      (Int.fract (α + (if sgn then (1 : ℝ) else -1) * (k : ℝ) * φ⁻¹) - 1 / 2)| ≤ (t : ℝ) := by
  by_cases hab : b < a
  · have : Finset.Icc a b = ∅ := Finset.Icc_eq_empty (not_le.mpr hab)
    rw [this]; simp
  · push Not at hab
    set L : ℕ := (b + 1 - a).toNat
    have hL_cast : (L : ℤ) = b + 1 - a := Int.toNat_of_nonneg (by omega)
    have hL_lt : L < Nat.fib (2 * t + 1) := by omega
    have hsum_eq :
        ∑ k ∈ Finset.Icc a b,
          (Int.fract (α + (if sgn then (1 : ℝ) else -1) * (k : ℝ) * φ⁻¹) - 1 / 2) =
        ∑ j ∈ Finset.range L,
          (Int.fract ((α + (if sgn then (1 : ℝ) else -1) * (a : ℝ) * φ⁻¹) +
            (if sgn then (1 : ℝ) else -1) * (j : ℝ) * φ⁻¹) - 1 / 2) := by
      refine Finset.sum_bij (fun k _ => (k - a).toNat) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega
      · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_Icc] at hk1 hk2; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        exact ⟨a + (j : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        have hka : ((k - a).toNat : ℤ) = k - a := Int.toNat_of_nonneg (by omega)
        have hkaR : (((k - a).toNat : ℕ) : ℝ) = (k : ℝ) - (a : ℝ) := by exact_mod_cast hka
        rw [hkaR]; congr 2; ring
    rw [hsum_eq]
    exact zeckendorf_fract_disc t L hL_lt _ sgn

lemma fract_add_phi_mul_int (v : ℝ) (k : ℤ) :
    Int.fract (v + φ * (k : ℝ)) = Int.fract (v + (1 : ℝ) * (k : ℝ) * φ⁻¹) := by
  have h1 : φ = 1 + φ⁻¹ := by linarith [phi_sub_inv]
  have h2 : v + φ * (k : ℝ) = (v + (1 : ℝ) * (k : ℝ) * φ⁻¹) + (k : ℝ) := by
    linear_combination (k : ℝ) * h1
  rw [h2, Int.fract_add_intCast]

set_option maxHeartbeats 600000 in
lemma rect_analytic_card_le (u0 u1 v0 v1 : ℝ) (t : ℕ) (hu : u0 < u1) (hv : v0 < v1)
    (hL1 : (u1 - u0) / Real.sqrt 5 + 2 < (Nat.fib (2 * t + 1) : ℝ))
    (hL2 : (v1 - v0) / Real.sqrt 5 + 2 < (Nat.fib (2 * t + 1) : ℝ)) :
    let R : Set (ℤ × ℤ) := {p | u0 < U p.1 p.2 ∧ U p.1 p.2 < u1 ∧ v0 < V p.1 p.2 ∧ V p.1 p.2 < v1}
    (R.ncard : ℝ) ≤ (u1 - u0) * (v1 - v0) / Real.sqrt 5 + 4 * (t : ℝ) + Real.sqrt 5 := by
  intro R
  set A : ℝ := (u0 - v1) / Real.sqrt 5
  set B : ℝ := (u1 - v0) / Real.sqrt 5
  set C_lo : ℝ := (u0 - v0) / Real.sqrt 5
  set C_hi : ℝ := (u1 - v1) / Real.sqrt 5
  set a : ℤ := ⌊A⌋ + 1
  set b : ℤ := ⌈B⌉ - 1
  set lo : ℤ → ℝ := fun c0 => max (u0 - φ⁻¹ * (c0 : ℝ)) (v0 + φ * (c0 : ℝ))
  set hi : ℤ → ℝ := fun c0 => min (u1 - φ⁻¹ * (c0 : ℝ)) (v1 + φ * (c0 : ℝ))
  set F : Finset (ℤ × ℤ) :=
    (Finset.Icc a b).biUnion fun c0 =>
      (Finset.Icc (⌊lo c0⌋ + 1) (⌈hi c0⌉ - 1)).map
        ⟨fun c1 => (c1, c0), fun _ _ h => (Prod.mk.inj h).1⟩
  have hsub : R ⊆ (F : Set (ℤ × ℤ)) := by
    rintro ⟨c1, c0⟩ ⟨hu0, hu1, hv0, hv1⟩
    simp only [Finset.mem_coe, F, Finset.mem_biUnion, Finset.mem_map, Finset.mem_Icc]
    have hc0_eq := c0_eq_U_sub_V c1 c0
    have hc0_gt : A < (c0 : ℝ) := by
      rw [hc0_eq]; exact div_lt_div_of_pos_right (by linarith) sqrt5_pos
    have hc0_lt : (c0 : ℝ) < B := by
      rw [hc0_eq]; exact div_lt_div_of_pos_right (by linarith) sqrt5_pos
    have ha_le : a ≤ c0 := by have := Int.floor_lt.mpr hc0_gt; omega
    have hb_ge : c0 ≤ b := by have := Int.lt_ceil.mpr hc0_lt; omega
    have hlo_lt : lo c0 < (c1 : ℝ) := by
      unfold lo; apply max_lt
      · unfold U at hu0; linarith
      · unfold V at hv0; linarith
    have hhi_gt : (c1 : ℝ) < hi c0 := by
      unfold hi; apply lt_min
      · unfold U at hu1; linarith
      · unfold V at hv1; linarith
    refine ⟨c0, ⟨ha_le, hb_ge⟩, c1, ⟨?_, ?_⟩, rfl⟩
    · have := Int.floor_lt.mpr hlo_lt; omega
    · have := Int.lt_ceil.mpr hhi_gt; omega
  have hcard_le : (R.ncard : ℝ) ≤
      ∑ c0 ∈ Finset.Icc a b, ((Finset.Icc (⌊lo c0⌋ + 1) (⌈hi c0⌉ - 1)).card : ℝ) := by
    have h1 : R.ncard ≤ F.card :=
      (Set.ncard_le_ncard hsub F.finite_toSet).trans (by rw [Set.ncard_coe_finset])
    have h2 : F.card ≤ ∑ c0 ∈ Finset.Icc a b, (Finset.Icc (⌊lo c0⌋ + 1) (⌈hi c0⌉ - 1)).card := by
      calc F.card ≤ ∑ c0 ∈ Finset.Icc a b,
            ((Finset.Icc (⌊lo c0⌋ + 1) (⌈hi c0⌉ - 1)).map
              ⟨fun c1 => (c1, c0), fun _ _ h => (Prod.mk.inj h).1⟩).card := Finset.card_biUnion_le
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.card_map _
    exact_mod_cast le_trans h1 h2
  have hterm : ∀ c0 ∈ Finset.Icc a b,
      ((Finset.Icc (⌊lo c0⌋ + 1) (⌈hi c0⌉ - 1)).card : ℝ) ≤
        (hi c0 - lo c0) - (Int.fract (hi c0) - 1 / 2) + (Int.fract (lo c0) - 1 / 2) := by
    intro c0 hc0
    have hceil_le : ((⌈hi c0⌉ - 1 : ℤ) : ℝ) ≤ hi c0 - Int.fract (hi c0) := by
      -- Int.fract x = x - ⌊x⌋, so hi c0 - Int.fract (hi c0) = ⌊hi c0⌋.
      -- And ⌈x⌉ - 1 ≤ ⌊x⌋ ALWAYS!
      have h1 : ⌈hi c0⌉ - 1 ≤ ⌊hi c0⌋ := by
        by_contra hlt; push Not at hlt
        have hfl : hi c0 < (⌊hi c0⌋ : ℝ) + 1 := Int.lt_floor_add_one _
        have hce : (⌈hi c0⌉ : ℝ) - 1 < hi c0 := by linarith [Int.ceil_lt_add_one (hi c0)]
        have : (⌊hi c0⌋ : ℝ) + 1 ≤ (⌈hi c0⌉ : ℝ) - 1 := by exact_mod_cast (by omega : ⌊hi c0⌋ + 1 ≤ ⌈hi c0⌉ - 1)
        linarith
      have h1R : ((⌈hi c0⌉ - 1 : ℤ) : ℝ) ≤ (⌊hi c0⌋ : ℝ) := by exact_mod_cast h1
      have hfr : Int.fract (hi c0) = hi c0 - (⌊hi c0⌋ : ℝ) := rfl
      linarith
    have hfl_eq : ((⌊lo c0⌋ : ℤ) : ℝ) = lo c0 - Int.fract (lo c0) := by
      have : Int.fract (lo c0) = lo c0 - (⌊lo c0⌋ : ℝ) := rfl
      linarith
    have hAB_pos : 0 < hi c0 - lo c0 := by
      simp only [Finset.mem_Icc] at hc0
      have hc0_gt : A < (c0 : ℝ) := by
        have h1 : (⌊A⌋ : ℝ) + 1 ≤ (c0 : ℝ) := by exact_mod_cast hc0.1
        linarith [Int.lt_floor_add_one A]
      have hc0_lt : (c0 : ℝ) < B := by
        have h1 : (c0 : ℝ) ≤ (⌈B⌉ : ℝ) - 1 := by exact_mod_cast hc0.2
        linarith only [Int.ceil_lt_add_one B, h1]
      have hadd := phi_add_inv
      have hmul_s5 : φ * (c0 : ℝ) + φ⁻¹ * (c0 : ℝ) = (c0 : ℝ) * Real.sqrt 5 := by
        linear_combination (c0 : ℝ) * hadd
      have h1 : u0 - φ⁻¹ * (c0 : ℝ) < v1 + φ * (c0 : ℝ) := by
        have := (div_lt_iff₀ sqrt5_pos).mp hc0_gt
        linarith
      have h2 : v0 + φ * (c0 : ℝ) < u1 - φ⁻¹ * (c0 : ℝ) := by
        have := (lt_div_iff₀ sqrt5_pos).mp hc0_lt
        linarith
      have h3 : u0 - φ⁻¹ * (c0 : ℝ) < u1 - φ⁻¹ * (c0 : ℝ) := by linarith
      have h4 : v0 + φ * (c0 : ℝ) < v1 + φ * (c0 : ℝ) := by linarith
      have : lo c0 < hi c0 := max_lt (lt_min h3 h1) (lt_min h2 h4)
      linarith
    by_cases hemp : ⌈hi c0⌉ - 1 < ⌊lo c0⌋ + 1
    · have h0 : (Finset.Icc (⌊lo c0⌋ + 1) (⌈hi c0⌉ - 1)).card = 0 := by
        rw [Finset.Icc_eq_empty (not_le.mpr hemp)]; rfl
      rw [h0, Nat.cast_zero]
      -- Still need RHS ≥ 0: hi - lo - fract(hi) + fract(lo) = ⌊hi⌋ - ⌊lo⌋ ≥ 0 since lo < hi!
      have hfl_mono : (⌊lo c0⌋ : ℝ) ≤ (⌊hi c0⌋ : ℝ) := by
        exact_mod_cast Int.floor_mono (by linarith : lo c0 ≤ hi c0)
      have hfr1 : Int.fract (hi c0) = hi c0 - (⌊hi c0⌋ : ℝ) := rfl
      have hfr2 : Int.fract (lo c0) = lo c0 - (⌊lo c0⌋ : ℝ) := rfl
      linarith
    · push Not at hemp
      have hIcc : ((Finset.Icc (⌊lo c0⌋ + 1) (⌈hi c0⌉ - 1)).card : ℝ) =
          ((⌈hi c0⌉ - 1 : ℤ) : ℝ) - ((⌊lo c0⌋ : ℤ) : ℝ) := by
        rw [Int.card_Icc]
        have hnn : 0 ≤ (⌈hi c0⌉ - 1) + 1 - (⌊lo c0⌋ + 1) := by omega
        have hcast : (((⌈hi c0⌉ - 1) + 1 - (⌊lo c0⌋ + 1)).toNat : ℤ) =
            (⌈hi c0⌉ - 1) + 1 - (⌊lo c0⌋ + 1) := Int.toNat_of_nonneg hnn
        have hR : ((((⌈hi c0⌉ - 1) + 1 - (⌊lo c0⌋ + 1)).toNat : ℕ) : ℝ) =
            (((⌈hi c0⌉ - 1) + 1 - (⌊lo c0⌋ + 1) : ℤ) : ℝ) := by exact_mod_cast hcast
        rw [hR]; push_cast; ring
      rw [hIcc]
      linarith
  have hsum_split := le_trans hcard_le (Finset.sum_le_sum hterm)
  have hsum_rew :
      ∑ c0 ∈ Finset.Icc a b, ((hi c0 - lo c0) - (Int.fract (hi c0) - 1 / 2) + (Int.fract (lo c0) - 1 / 2)) =
      (∑ c0 ∈ Finset.Icc a b, (hi c0 - lo c0)) -
      (∑ c0 ∈ Finset.Icc a b, (Int.fract (hi c0) - 1 / 2)) +
      (∑ c0 ∈ Finset.Icc a b, (Int.fract (lo c0) - 1 / 2)) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsum_rew] at hsum_split
  -- 1. Bound tent sum ∑ (hi c0 - lo c0) <= (u1 - u0) * (v1 - v0) / √5 + √5!
  set C1 : ℝ := min C_lo C_hi
  set C2 : ℝ := max C_lo C_hi
  set h : ℝ := min ((u1 - u0) / Real.sqrt 5) ((v1 - v0) / Real.sqrt 5)
  set L : ℝ := max ((u1 - u0) / Real.sqrt 5) ((v1 - v0) / Real.sqrt 5)
  have hh_nn : 0 ≤ h := le_min (by positivity) (by positivity)
  have hhL : h ≤ L := min_le_max
  have hC1_eq : C1 = A + h := by
    simp only [C1, C_lo, C_hi, A, h]
    rcases le_total (u1 - u0) (v1 - v0) with hle | hle
    · have h1 : (u1 - u0) / Real.sqrt 5 ≤ (v1 - v0) / Real.sqrt 5 :=
        div_le_div_of_nonneg_right hle (le_of_lt sqrt5_pos)
      have h2 : (u1 - v1) / Real.sqrt 5 ≤ (u0 - v0) / Real.sqrt 5 :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt sqrt5_pos)
      rw [min_eq_right h2, min_eq_left h1]; ring
    · have h1 : (v1 - v0) / Real.sqrt 5 ≤ (u1 - u0) / Real.sqrt 5 :=
        div_le_div_of_nonneg_right hle (le_of_lt sqrt5_pos)
      have h2 : (u0 - v0) / Real.sqrt 5 ≤ (u1 - v1) / Real.sqrt 5 :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt sqrt5_pos)
      rw [min_eq_left h2, min_eq_right h1]; ring
  have hC2_eq : C2 = A + L := by
    simp only [C2, C_lo, C_hi, A, L]
    rcases le_total (u1 - u0) (v1 - v0) with hle | hle
    · have h1 : (u1 - u0) / Real.sqrt 5 ≤ (v1 - v0) / Real.sqrt 5 :=
        div_le_div_of_nonneg_right hle (le_of_lt sqrt5_pos)
      have h2 : (u1 - v1) / Real.sqrt 5 ≤ (u0 - v0) / Real.sqrt 5 :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt sqrt5_pos)
      rw [max_eq_left h2, max_eq_right h1]; ring
    · have h1 : (v1 - v0) / Real.sqrt 5 ≤ (u1 - u0) / Real.sqrt 5 :=
        div_le_div_of_nonneg_right hle (le_of_lt sqrt5_pos)
      have h2 : (u0 - v0) / Real.sqrt 5 ≤ (u1 - v1) / Real.sqrt 5 :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt sqrt5_pos)
      rw [max_eq_right h2, max_eq_left h1]; ring
  have hB_eq : B = C2 + h := by
    simp only [C2, C_lo, C_hi, B, h]
    rcases le_total (u1 - u0) (v1 - v0) with hle | hle
    · have h1 : (u1 - u0) / Real.sqrt 5 ≤ (v1 - v0) / Real.sqrt 5 :=
        div_le_div_of_nonneg_right hle (le_of_lt sqrt5_pos)
      have h2 : (u1 - v1) / Real.sqrt 5 ≤ (u0 - v0) / Real.sqrt 5 :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt sqrt5_pos)
      rw [max_eq_left h2, min_eq_left h1]; ring
    · have h1 : (v1 - v0) / Real.sqrt 5 ≤ (u1 - u0) / Real.sqrt 5 :=
        div_le_div_of_nonneg_right hle (le_of_lt sqrt5_pos)
      have h2 : (u0 - v0) / Real.sqrt 5 ≤ (u1 - v1) / Real.sqrt 5 :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt sqrt5_pos)
      rw [max_eq_right h2, min_eq_right h1]; ring
  have hArea : Real.sqrt 5 * (h * L) = (u1 - u0) * (v1 - v0) / Real.sqrt 5 := by
    have hmul : h * L = ((u1 - u0) / Real.sqrt 5) * ((v1 - v0) / Real.sqrt 5) :=
      min_mul_max _ _
    rw [hmul]
    field_simp [sqrt5_ne_zero]
  have htent_sum : ∑ c0 ∈ Finset.Icc a b, (hi c0 - lo c0) ≤
      (u1 - u0) * (v1 - v0) / Real.sqrt 5 + Real.sqrt 5 := by
    obtain ⟨hG_bd, hG_step⟩ := tent_quad_step A C1 C2 B h L hC1_eq hB_eq hC2_eq hh_nn hhL
    set G : ℝ → ℝ := fun x =>
      if x ≤ A then 0
      else if x ≤ C1 then (x - A) ^ 2 / 2
      else if x ≤ C2 then h ^ 2 / 2 + h * (x - C1)
      else if x ≤ B then h * L - (B - x) ^ 2 / 2
      else h * L
    have hhi_lo_eq : ∀ c0 ∈ Finset.Icc a b,
        hi c0 - lo c0 ≤ Real.sqrt 5 * max 0 (min ((c0 : ℝ) - A) (min h (B - (c0 : ℝ)))) := by
      intro c0 _
      have hadd := phi_add_inv
      have hmul_s5 : φ * (c0 : ℝ) + φ⁻¹ * (c0 : ℝ) = Real.sqrt 5 * (c0 : ℝ) := by
        linear_combination (c0 : ℝ) * hadd
      have h1 : hi c0 - lo c0 ≤ Real.sqrt 5 * ((c0 : ℝ) - A) := by
        have : hi c0 ≤ v1 + φ * (c0 : ℝ) := min_le_right _ _
        have : u0 - φ⁻¹ * (c0 : ℝ) ≤ lo c0 := le_max_left _ _
        have hA_mul : Real.sqrt 5 * A = u0 - v1 := mul_div_cancel₀ _ sqrt5_ne_zero
        linarith
      have h2 : hi c0 - lo c0 ≤ Real.sqrt 5 * (B - (c0 : ℝ)) := by
        have : hi c0 ≤ u1 - φ⁻¹ * (c0 : ℝ) := min_le_left _ _
        have : v0 + φ * (c0 : ℝ) ≤ lo c0 := le_max_right _ _
        have hB_mul : Real.sqrt 5 * B = u1 - v0 := mul_div_cancel₀ _ sqrt5_ne_zero
        linarith
      have h3 : hi c0 - lo c0 ≤ Real.sqrt 5 * h := by
        have h3a : hi c0 - lo c0 ≤ u1 - u0 := by
          have : hi c0 ≤ u1 - φ⁻¹ * (c0 : ℝ) := min_le_left _ _
          have : u0 - φ⁻¹ * (c0 : ℝ) ≤ lo c0 := le_max_left _ _
          linarith
        have h3b : hi c0 - lo c0 ≤ v1 - v0 := by
          have : hi c0 ≤ v1 + φ * (c0 : ℝ) := min_le_right _ _
          have : v0 + φ * (c0 : ℝ) ≤ lo c0 := le_max_right _ _
          linarith
        have hmul : Real.sqrt 5 * h = min (u1 - u0) (v1 - v0) := by
          simp only [h, mul_min_of_nonneg _ _ (le_of_lt sqrt5_pos), mul_div_cancel₀ _ sqrt5_ne_zero]
        rw [hmul]; exact le_min h3a h3b
      have hmin : hi c0 - lo c0 ≤ Real.sqrt 5 * min ((c0 : ℝ) - A) (min h (B - (c0 : ℝ))) := by
        rw [mul_min_of_nonneg _ _ (le_of_lt sqrt5_pos), mul_min_of_nonneg _ _ (le_of_lt sqrt5_pos)]
        exact le_min h1 (le_min h3 h2)
      exact le_trans hmin (mul_le_mul_of_nonneg_left (le_max_right _ _) (le_of_lt sqrt5_pos))
    have htele : ∑ k ∈ Finset.Icc a b, (G ((k : ℝ) + 1 / 2) - G ((k : ℝ) - 1 / 2)) ≤ h * L := by
      by_cases hab : b < a
      · rw [Finset.Icc_eq_empty (not_le.mpr hab), Finset.sum_empty]; exact mul_nonneg hh_nn (by linarith)
      · push Not at hab
        have hsum_tele : ∀ (m : ℕ), ∑ j ∈ Finset.range m,
            (G (((a + (j : ℤ) : ℤ) : ℝ) + 1 / 2) - G (((a + (j : ℤ) : ℤ) : ℝ) - 1 / 2)) =
            G ((a : ℝ) + (m : ℝ) - 1 / 2) - G ((a : ℝ) - 1 / 2) := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, ih]
            push_cast
            have h1 : (a : ℝ) + (m : ℝ) - 1 / 2 = (a : ℝ) + (m : ℝ) - 1 / 2 := rfl
            have h2 : (a : ℝ) + (m : ℝ) + 1 / 2 = (a : ℝ) + ((m : ℝ) + 1) - 1 / 2 := by ring
            rw [h2]; ring
        set M := (b + 1 - a).toNat
        have hM : (M : ℤ) = b + 1 - a := Int.toNat_of_nonneg (by omega)
        have hbij : ∑ k ∈ Finset.Icc a b, (G ((k : ℝ) + 1 / 2) - G ((k : ℝ) - 1 / 2)) =
            ∑ j ∈ Finset.range M,
              (G (((a + (j : ℤ) : ℤ) : ℝ) + 1 / 2) - G (((a + (j : ℤ) : ℤ) : ℝ) - 1 / 2)) := by
          refine Finset.sum_bij (fun k _ => (k - a).toNat) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega
          · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_Icc] at hk1 hk2; omega
          · intro j hj; simp only [Finset.mem_range] at hj
            exact ⟨a + (j : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk; simp only [Finset.mem_Icc] at hk
            have : a + ((k - a).toNat : ℤ) = k := by omega
            rw [this]
        rw [hbij, hsum_tele M]
        have h1 := (hG_bd ((a : ℝ) + (M : ℝ) - 1 / 2)).2
        have h2 := (hG_bd ((a : ℝ) - 1 / 2)).1
        linarith
    have hstep_sum := Finset.sum_le_sum fun c0 hc0 =>
      le_trans (hhi_lo_eq c0 hc0) (mul_le_mul_of_nonneg_left (hG_step (c0 : ℝ)) (le_of_lt sqrt5_pos))
    rw [← Finset.mul_sum] at hstep_sum
    simp only [Finset.sum_add_distrib] at hstep_sum
    have hc1 := sum_abs_lt_half_le_one a b C1
    have hc2 := sum_abs_lt_half_le_one a b C2
    have hcomb : ∑ k ∈ Finset.Icc a b, (G ((k : ℝ) + 1 / 2) - G ((k : ℝ) - 1 / 2)) +
        ∑ k ∈ Finset.Icc a b, (if |(k : ℝ) - C1| < 1 / 2 then (1 : ℝ) / 2 else 0) +
        ∑ k ∈ Finset.Icc a b, (if |(k : ℝ) - C2| < 1 / 2 then (1 : ℝ) / 2 else 0) ≤ h * L + 1 := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt sqrt5_pos)
    linarith [hstep_sum, hmul, hArea]
  -- 2. Bound the two discrepancy sums (each splits into 2 pieces at ⌊C_lo⌋ and ⌊C_hi⌋)!
  have hdisc_lo : |∑ c0 ∈ Finset.Icc a b, (Int.fract (lo c0) - 1 / 2)| ≤ 2 * (t : ℝ) := by
    set m0 : ℤ := ⌊C_lo⌋
    have hsplit_Icc : ∑ c0 ∈ Finset.Icc a b, (Int.fract (lo c0) - 1 / 2) =
        (∑ c0 ∈ Finset.Icc a (min b m0), (Int.fract (lo c0) - 1 / 2)) +
        (∑ c0 ∈ Finset.Icc (max a (m0 + 1)) b, (Int.fract (lo c0) - 1 / 2)) := by
      have hdisj : Disjoint (Finset.Icc a (min b m0)) (Finset.Icc (max a (m0 + 1)) b) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
      rw [← Finset.sum_union hdisj]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    rw [hsplit_Icc]
    have hp1 : ∑ c0 ∈ Finset.Icc a (min b m0), (Int.fract (lo c0) - 1 / 2) =
        ∑ c0 ∈ Finset.Icc a (min b m0), (Int.fract (u0 + (-1 : ℝ) * (c0 : ℝ) * φ⁻¹) - 1 / 2) := by
      apply Finset.sum_congr rfl
      intro c0 hc0
      simp only [Finset.mem_Icc] at hc0
      have hc0_le : (c0 : ℝ) ≤ C_lo := le_trans (by exact_mod_cast (le_trans hc0.2 (min_le_right _ _))) (Int.floor_le C_lo)
      have hmax : lo c0 = u0 - φ⁻¹ * (c0 : ℝ) := by
        apply max_eq_left
        have h1 : (c0 : ℝ) * Real.sqrt 5 ≤ u0 - v0 := (le_div_iff₀ sqrt5_pos).mp hc0_le
        have hmul_s5 : φ * (c0 : ℝ) + φ⁻¹ * (c0 : ℝ) = (c0 : ℝ) * Real.sqrt 5 := by
          linear_combination (c0 : ℝ) * phi_add_inv
        linarith
      rw [hmax]; congr 2; ring
    have hp2 : ∑ c0 ∈ Finset.Icc (max a (m0 + 1)) b, (Int.fract (lo c0) - 1 / 2) =
        ∑ c0 ∈ Finset.Icc (max a (m0 + 1)) b, (Int.fract (v0 + (1 : ℝ) * (c0 : ℝ) * φ⁻¹) - 1 / 2) := by
      apply Finset.sum_congr rfl
      intro c0 hc0
      simp only [Finset.mem_Icc] at hc0
      have hc0_gt : C_lo < (c0 : ℝ) := by
        have h1 : (m0 : ℝ) + 1 ≤ (c0 : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hc0.1)
        linarith [Int.lt_floor_add_one C_lo]
      have hmax : lo c0 = v0 + φ * (c0 : ℝ) := by
        apply max_eq_right
        have h1 : u0 - v0 < (c0 : ℝ) * Real.sqrt 5 := (div_lt_iff₀ sqrt5_pos).mp hc0_gt
        have hmul_s5 : φ * (c0 : ℝ) + φ⁻¹ * (c0 : ℝ) = (c0 : ℝ) * Real.sqrt 5 := by
          linear_combination (c0 : ℝ) * phi_add_inv
        linarith
      rw [hmax, fract_add_phi_mul_int]
    rw [hp1, hp2]
    have hlen1 : min b m0 + 1 - a < (Nat.fib (2 * t + 1) : ℤ) := by
      have h1 : ((min b m0 + 1 - a : ℤ) : ℝ) < (Nat.fib (2 * t + 1) : ℝ) := by
        have hm0 : ((min b m0 : ℤ) : ℝ) ≤ C_lo := le_trans (by exact_mod_cast min_le_right b m0) (Int.floor_le C_lo)
        have ha_gt : A < (a : ℝ) := by
          have : (a : ℝ) = (⌊A⌋ : ℝ) + 1 := by simp [a]
          linarith [Int.lt_floor_add_one A]
        have hdiff : C_lo - A = (v1 - v0) / Real.sqrt 5 := by simp only [C_lo, A]; ring
        have hcast : ((min b m0 + 1 - a : ℤ) : ℝ) = ((min b m0 : ℤ) : ℝ) + 1 - (a : ℝ) := by push_cast; ring
        linarith [hL2]
      exact_mod_cast h1
    have hlen2 : b + 1 - max a (m0 + 1) < (Nat.fib (2 * t + 1) : ℤ) := by
      have h1 : ((b + 1 - max a (m0 + 1) : ℤ) : ℝ) < (Nat.fib (2 * t + 1) : ℝ) := by
        have hb_lt : (b : ℝ) < B := by
          have : (b : ℝ) = (⌈B⌉ : ℝ) - 1 := by simp [b]
          linarith [Int.ceil_lt_add_one B]
        have hm0_gt : C_lo < ((max a (m0 + 1) : ℤ) : ℝ) := by
          have hge : (m0 : ℝ) + 1 ≤ ((max a (m0 + 1) : ℤ) : ℝ) := by
            have : ((m0 + 1 : ℤ) : ℝ) ≤ ((max a (m0 + 1) : ℤ) : ℝ) := by
              exact_mod_cast le_max_right a (m0 + 1)
            simpa only [Int.cast_add, Int.cast_one] using this
          linarith [Int.lt_floor_add_one C_lo]
        have hdiff : B - C_lo = (u1 - u0) / Real.sqrt 5 := by simp only [B, C_lo]; ring
        have hcast : ((b + 1 - max a (m0 + 1) : ℤ) : ℝ) = (b : ℝ) + 1 - ((max a (m0 + 1) : ℤ) : ℝ) := by push_cast; ring
        linarith [hL1]
      exact_mod_cast h1
    have hd1 := sum_Icc_int_disc t a (min b m0) u0 false hlen1
    have hd2 := sum_Icc_int_disc t (max a (m0 + 1)) b v0 true hlen2
    have htri := abs_add_le
      (∑ c0 ∈ Finset.Icc a (min b m0), (Int.fract (u0 + (-1 : ℝ) * (c0 : ℝ) * φ⁻¹) - 1 / 2))
      (∑ c0 ∈ Finset.Icc (max a (m0 + 1)) b, (Int.fract (v0 + (1 : ℝ) * (c0 : ℝ) * φ⁻¹) - 1 / 2))
    simp only [Bool.false_eq_true, ↓reduceIte] at hd1 hd2
    linarith
  have hdisc_hi : |∑ c0 ∈ Finset.Icc a b, (Int.fract (hi c0) - 1 / 2)| ≤ 2 * (t : ℝ) := by
    set m1 : ℤ := ⌊C_hi⌋
    have hsplit_Icc : ∑ c0 ∈ Finset.Icc a b, (Int.fract (hi c0) - 1 / 2) =
        (∑ c0 ∈ Finset.Icc a (min b m1), (Int.fract (hi c0) - 1 / 2)) +
        (∑ c0 ∈ Finset.Icc (max a (m1 + 1)) b, (Int.fract (hi c0) - 1 / 2)) := by
      have hdisj : Disjoint (Finset.Icc a (min b m1)) (Finset.Icc (max a (m1 + 1)) b) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
      rw [← Finset.sum_union hdisj]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    rw [hsplit_Icc]
    have hp1 : ∑ c0 ∈ Finset.Icc a (min b m1), (Int.fract (hi c0) - 1 / 2) =
        ∑ c0 ∈ Finset.Icc a (min b m1), (Int.fract (v1 + (1 : ℝ) * (c0 : ℝ) * φ⁻¹) - 1 / 2) := by
      apply Finset.sum_congr rfl
      intro c0 hc0
      simp only [Finset.mem_Icc] at hc0
      have hc0_le : (c0 : ℝ) ≤ C_hi := le_trans (by exact_mod_cast (le_trans hc0.2 (min_le_right _ _))) (Int.floor_le C_hi)
      have hmin : hi c0 = v1 + φ * (c0 : ℝ) := by
        apply min_eq_right
        have h1 : (c0 : ℝ) * Real.sqrt 5 ≤ u1 - v1 := (le_div_iff₀ sqrt5_pos).mp hc0_le
        have hmul_s5 : φ * (c0 : ℝ) + φ⁻¹ * (c0 : ℝ) = (c0 : ℝ) * Real.sqrt 5 := by
          linear_combination (c0 : ℝ) * phi_add_inv
        linarith
      rw [hmin, fract_add_phi_mul_int]
    have hp2 : ∑ c0 ∈ Finset.Icc (max a (m1 + 1)) b, (Int.fract (hi c0) - 1 / 2) =
        ∑ c0 ∈ Finset.Icc (max a (m1 + 1)) b, (Int.fract (u1 + (-1 : ℝ) * (c0 : ℝ) * φ⁻¹) - 1 / 2) := by
      apply Finset.sum_congr rfl
      intro c0 hc0
      simp only [Finset.mem_Icc] at hc0
      have hc0_gt : C_hi < (c0 : ℝ) := by
        have h1 : (m1 : ℝ) + 1 ≤ (c0 : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hc0.1)
        linarith [Int.lt_floor_add_one C_hi]
      have hmin : hi c0 = u1 - φ⁻¹ * (c0 : ℝ) := by
        apply min_eq_left
        have h1 : u1 - v1 < (c0 : ℝ) * Real.sqrt 5 := (div_lt_iff₀ sqrt5_pos).mp hc0_gt
        have hmul_s5 : φ * (c0 : ℝ) + φ⁻¹ * (c0 : ℝ) = (c0 : ℝ) * Real.sqrt 5 := by
          linear_combination (c0 : ℝ) * phi_add_inv
        linarith
      rw [hmin]; congr 2; ring
    rw [hp1, hp2]
    have hlen1 : min b m1 + 1 - a < (Nat.fib (2 * t + 1) : ℤ) := by
      have h1 : ((min b m1 + 1 - a : ℤ) : ℝ) < (Nat.fib (2 * t + 1) : ℝ) := by
        have hm1 : ((min b m1 : ℤ) : ℝ) ≤ C_hi := le_trans (by exact_mod_cast min_le_right b m1) (Int.floor_le C_hi)
        have ha_gt : A < (a : ℝ) := by
          have : (a : ℝ) = (⌊A⌋ : ℝ) + 1 := by simp [a]
          linarith [Int.lt_floor_add_one A]
        have hdiff : C_hi - A = (u1 - u0) / Real.sqrt 5 := by simp only [C_hi, A]; ring
        have hcast : ((min b m1 + 1 - a : ℤ) : ℝ) = ((min b m1 : ℤ) : ℝ) + 1 - (a : ℝ) := by push_cast; ring
        linarith [hL1]
      exact_mod_cast h1
    have hlen2 : b + 1 - max a (m1 + 1) < (Nat.fib (2 * t + 1) : ℤ) := by
      have h1 : ((b + 1 - max a (m1 + 1) : ℤ) : ℝ) < (Nat.fib (2 * t + 1) : ℝ) := by
        have hb_lt : (b : ℝ) < B := by
          have : (b : ℝ) = (⌈B⌉ : ℝ) - 1 := by simp [b]
          linarith [Int.ceil_lt_add_one B]
        have hm1_gt : C_hi < ((max a (m1 + 1) : ℤ) : ℝ) := by
          have hge : (m1 : ℝ) + 1 ≤ ((max a (m1 + 1) : ℤ) : ℝ) := by
            have : ((m1 + 1 : ℤ) : ℝ) ≤ ((max a (m1 + 1) : ℤ) : ℝ) := by
              exact_mod_cast le_max_right a (m1 + 1)
            simpa only [Int.cast_add, Int.cast_one] using this
          linarith [Int.lt_floor_add_one C_hi]
        have hdiff : B - C_hi = (v1 - v0) / Real.sqrt 5 := by simp only [B, C_hi]; ring
        have hcast : ((b + 1 - max a (m1 + 1) : ℤ) : ℝ) = (b : ℝ) + 1 - ((max a (m1 + 1) : ℤ) : ℝ) := by push_cast; ring
        linarith [hL2]
      exact_mod_cast h1
    have hd1 := sum_Icc_int_disc t a (min b m1) v1 true hlen1
    have hd2 := sum_Icc_int_disc t (max a (m1 + 1)) b u1 false hlen2
    have htri := abs_add_le
      (∑ c0 ∈ Finset.Icc a (min b m1), (Int.fract (v1 + (1 : ℝ) * (c0 : ℝ) * φ⁻¹) - 1 / 2))
      (∑ c0 ∈ Finset.Icc (max a (m1 + 1)) b, (Int.fract (u1 + (-1 : ℝ) * (c0 : ℝ) * φ⁻¹) - 1 / 2))
    simp only [Bool.false_eq_true, ↓reduceIte] at hd1 hd2
    linarith
  have h1 := (abs_le.mp hdisc_lo).2
  have h2 := (abs_le.mp hdisc_hi).1
  linarith

lemma line_V_subsingleton (v0 : ℝ) : Set.Subsingleton {p : ℤ × ℤ | V p.1 p.2 = v0} := by
  rintro ⟨c1, c0⟩ h1 ⟨c1', c0'⟩ h2
  simp only [Set.mem_setOf_eq, V] at h1 h2
  have hirr : Irrational (Real.sqrt 5) := irrational_sqrt_ofNat_iff.mpr (by
    rintro ⟨k, hk⟩
    have : k ≤ 2 := by nlinarith
    interval_cases k <;> omega)
  have hc0 : c0 = c0' := by
    by_contra hne
    have hdne : ((c0 - c0' : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hne)
    have hrat : Real.sqrt 5 = ((2 * ((c1 : ℚ) - (c1' : ℚ)) - ((c0 : ℚ) - (c0' : ℚ))) / ((c0 : ℚ) - (c0' : ℚ)) : ℚ) := by
      have hdef : φ = (1 + Real.sqrt 5) / 2 := rfl
      rw [hdef] at h1 h2
      push_cast
      have hdne' : (c0 : ℝ) - (c0' : ℝ) ≠ 0 := by exact_mod_cast hdne
      field_simp [hdne']
      linarith
    exact hirr ⟨_, hrat.symm⟩
  subst hc0
  have hc1R : (c1 : ℝ) = (c1' : ℝ) := by linarith
  exact Prod.ext (by exact_mod_cast hc1R) rfl

set_option maxHeartbeats 400000 in
lemma core_analytic_le (n t : ℕ) (hn : 2 ≤ n) (ht : (n : ℝ) * φ / Real.sqrt 5 + 3 < (Nat.fib (2 * t + 1) : ℝ)) :
    ((Rect1 n).ncard + (Rect2 n).ncard + (Rect3 n).ncard + (Rect4 n).ncard : ℝ) ≤
      2 * (n : ℝ) ^ 2 + (φ ^ 2 - 1 / (φ * Real.sqrt 5)) * (n : ℝ) + φ / Real.sqrt 5 +
        16 * (t : ℝ) + 4 * Real.sqrt 5 + 2 := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq := phi_inv_sq
  have hsub := phi_sub_inv
  have hphi_sq := phi_sq_eq
  have hadd := phi_add_inv
  have hL_le : ∀ x : ℝ, x ≤ (n : ℝ) * φ + φ → x / Real.sqrt 5 + 2 < (Nat.fib (2 * t + 1) : ℝ) := by
    intro x hx
    have h1 : x / Real.sqrt 5 ≤ ((n : ℝ) * φ + φ) / Real.sqrt 5 :=
      div_le_div_of_nonneg_right hx (le_of_lt sqrt5_pos)
    have h2 : φ / Real.sqrt 5 < 1 := by
      rw [div_lt_one sqrt5_pos]; linarith [phi_lt_two, sqrt5_gt_two]
    linarith [ht, show ((n : ℝ) * φ + φ) / Real.sqrt 5 = (n : ℝ) * φ / Real.sqrt 5 + φ / Real.sqrt 5 by ring]
  -- Rect1
  have hr1 := rect_analytic_card_le (-φ) ((n : ℝ) * φ) (vLo n false false) (vHi n false false) t
    (by nlinarith [phi_pos])
    (by simp only [vLo, vHi]; nlinarith [phi_inv_pos, phi_inv_lt_one])
    (hL_le _ (by linarith))
    (hL_le _ (by simp only [vLo, vHi]; nlinarith [phi_gt_one, phi_inv_pos, phi_inv_lt_one]))
  -- Rect2
  have hr2 := rect_analytic_card_le (-1) ((n : ℝ) * φ - 1) (vLo n false true) (vHi n false true) t
    (by nlinarith [phi_pos])
    (by simp only [vLo, vHi]; nlinarith [phi_inv_pos, phi_inv_lt_one])
    (hL_le _ (by linarith [phi_pos]))
    (hL_le _ (by simp only [vLo, vHi]; nlinarith [phi_gt_one, phi_inv_pos, phi_inv_lt_one]))
  -- Rect3 = OpenRect3 ∪ (Rect3 ∩ {V = vHi 0 0})
  set O3 : Set (ℤ × ℤ) := {p | -φ < U p.1 p.2 ∧ U p.1 p.2 < (n : ℝ) ∧
    vHi n false false < V p.1 p.2 ∧ V p.1 p.2 < vHi n true false}
  have hr3_open := rect_analytic_card_le (-φ) (n : ℝ) (vHi n false false) (vHi n true false) t
    (by linarith [phi_pos])
    (by simp only [vHi]; nlinarith [phi_inv_pos, phi_inv_lt_one])
    (hL_le _ (by nlinarith [phi_gt_one]))
    (hL_le _ (by simp only [vHi]; nlinarith [phi_gt_one, phi_inv_pos, phi_inv_lt_one]))
  have hr3_le : ((Rect3 n).ncard : ℝ) ≤ (O3.ncard : ℝ) + 1 := by
    have hsub3 : Rect3 n ⊆ O3 ∪ {p : ℤ × ℤ | V p.1 p.2 = vHi n false false} := by
      rintro p ⟨h1, h2, h3, h4⟩
      rcases lt_or_eq_of_le h3 with hlt | heq
      · exact Or.inl ⟨h1, h2, hlt, h4⟩
      · exact Or.inr heq.symm
    have hO3_fin : O3.Finite := (rect3_finite n).subset (fun _ h => ⟨h.1, h.2.1, le_of_lt h.2.2.1, h.2.2.2⟩)
    have hL3_fin : {p : ℤ × ℤ | V p.1 p.2 = vHi n false false}.Finite :=
      (line_V_subsingleton _).finite
    have hL3_card : {p : ℤ × ℤ | V p.1 p.2 = vHi n false false}.ncard ≤ 1 := by
      rcases (line_V_subsingleton (vHi n false false)).eq_empty_or_singleton with h | ⟨x, hx⟩
      · simp [h]
      · simp [hx]
    have h1 := (Set.ncard_le_ncard hsub3 (hO3_fin.union hL3_fin)).trans (Set.ncard_union_le _ _)
    exact_mod_cast le_trans h1 (Nat.add_le_add_left hL3_card _)
  -- Rect4 = OpenRect4 ∪ (Rect4 ∩ {V = vHi 0 1})
  set O4 : Set (ℤ × ℤ) := {p | -1 < U p.1 p.2 ∧ U p.1 p.2 < (n : ℝ) - 1 ∧
    vHi n false true < V p.1 p.2 ∧ V p.1 p.2 < vHi n true true}
  have hr4_open := rect_analytic_card_le (-1) ((n : ℝ) - 1) (vHi n false true) (vHi n true true) t
    (by linarith)
    (by simp only [vHi]; nlinarith [phi_inv_pos, phi_inv_lt_one])
    (hL_le _ (by nlinarith [phi_gt_one]))
    (hL_le _ (by simp only [vHi]; nlinarith [phi_gt_one, phi_inv_pos, phi_inv_lt_one]))
  have hr4_le : ((Rect4 n).ncard : ℝ) ≤ (O4.ncard : ℝ) + 1 := by
    have hsub4 : Rect4 n ⊆ O4 ∪ {p : ℤ × ℤ | V p.1 p.2 = vHi n false true} := by
      rintro p ⟨h1, h2, h3, h4⟩
      rcases lt_or_eq_of_le h3 with hlt | heq
      · exact Or.inl ⟨h1, h2, hlt, h4⟩
      · exact Or.inr heq.symm
    have hO4_fin : O4.Finite := (rect4_finite n).subset (fun _ h => ⟨h.1, h.2.1, le_of_lt h.2.2.1, h.2.2.2⟩)
    have hL4_fin : {p : ℤ × ℤ | V p.1 p.2 = vHi n false true}.Finite :=
      (line_V_subsingleton _).finite
    have hL4_card : {p : ℤ × ℤ | V p.1 p.2 = vHi n false true}.ncard ≤ 1 := by
      rcases (line_V_subsingleton (vHi n false true)).eq_empty_or_singleton with h | ⟨x, hx⟩
      · simp [h]
      · simp [hx]
    have h1 := (Set.ncard_le_ncard hsub4 (hO4_fin.union hL4_fin)).trans (Set.ncard_union_le _ _)
    exact_mod_cast le_trans h1 (Nat.add_le_add_left hL4_card _)
  -- Exact algebraic sum of the 4 rectangle areas!
  have hareas :
      ((n : ℝ) * φ - -φ) * (vHi n false false - vLo n false false) / Real.sqrt 5 +
      ((n : ℝ) * φ - 1 - -1) * (vHi n false true - vLo n false true) / Real.sqrt 5 +
      ((n : ℝ) - -φ) * (vHi n true false - vHi n false false) / Real.sqrt 5 +
      ((n : ℝ) - 1 - -1) * (vHi n true true - vHi n false true) / Real.sqrt 5 =
        2 * (n : ℝ) ^ 2 + (φ ^ 2 - 1 / (φ * Real.sqrt 5)) * (n : ℝ) + φ / Real.sqrt 5 := by
    simp only [vLo, vHi]
    have hv1 : (n : ℝ) * φ⁻¹ ^ 2 + φ⁻¹ - (-(n : ℝ) * φ⁻¹ - φ⁻¹ ^ 2) = (n : ℝ) + 1 := by
      linear_combination ((n : ℝ) + 1) * hsq
    have hv2 : (n : ℝ) * φ⁻¹ ^ 2 - φ⁻¹ ^ 2 - (-(n : ℝ) * φ⁻¹ - 1) = (n : ℝ) + φ⁻¹ := by
      linear_combination ((n : ℝ) - 1) * hsq
    have hv3 : (n : ℝ) + φ⁻¹ - ((n : ℝ) * φ⁻¹ ^ 2 + φ⁻¹) = (n : ℝ) * φ⁻¹ := by
      linear_combination -(n : ℝ) * hsq
    have hv4 : (n : ℝ) - φ⁻¹ ^ 2 - ((n : ℝ) * φ⁻¹ ^ 2 - φ⁻¹ ^ 2) = (n : ℝ) * φ⁻¹ := by
      linear_combination -(n : ℝ) * hsq
    rw [hv1, hv2, hv3, hv4]
    have hmul : φ * φ⁻¹ = 1 := phi_mul_inv
    have hlin_coeff : φ ^ 2 * Real.sqrt 5 - φ⁻¹ = 2 * φ + 2 := by
      have h1 : φ ^ 2 * Real.sqrt 5 = (φ + 1) * (φ + φ⁻¹) := by rw [hphi_sq, hadd]
      have h2 : (φ + 1) * (φ + φ⁻¹) = φ ^ 2 + φ + φ * φ⁻¹ + φ⁻¹ := by ring
      linarith [hphi_sq, hmul]
    have h1 : (1 / (φ * Real.sqrt 5)) * Real.sqrt 5 = φ⁻¹ := by
      rw [div_mul_eq_mul_div, one_mul, mul_comm φ (Real.sqrt 5), div_mul_eq_div_div,
        div_self sqrt5_ne_zero, one_div]
    apply mul_right_cancel₀ sqrt5_ne_zero
    have hlhs :
        (((n : ℝ) * φ - -φ) * ((n : ℝ) + 1) / Real.sqrt 5 +
          ((n : ℝ) * φ - 1 - -1) * ((n : ℝ) + φ⁻¹) / Real.sqrt 5 +
          ((n : ℝ) - -φ) * ((n : ℝ) * φ⁻¹) / Real.sqrt 5 +
          ((n : ℝ) - 1 - -1) * ((n : ℝ) * φ⁻¹) / Real.sqrt 5) * Real.sqrt 5 =
        ((n : ℝ) * φ - -φ) * ((n : ℝ) + 1) +
        ((n : ℝ) * φ - 1 - -1) * ((n : ℝ) + φ⁻¹) +
        ((n : ℝ) - -φ) * ((n : ℝ) * φ⁻¹) +
        ((n : ℝ) - 1 - -1) * ((n : ℝ) * φ⁻¹) := by
      simp only [add_mul, div_mul_cancel₀ _ sqrt5_ne_zero]
    have hrhs :
        (2 * (n : ℝ) ^ 2 + (φ ^ 2 - 1 / (φ * Real.sqrt 5)) * (n : ℝ) + φ / Real.sqrt 5) * Real.sqrt 5 =
        2 * (n : ℝ) ^ 2 * Real.sqrt 5 + (n : ℝ) * (φ ^ 2 * Real.sqrt 5 - φ⁻¹) + φ := by
      have hsub1 : (φ ^ 2 - 1 / (φ * Real.sqrt 5)) * (n : ℝ) * Real.sqrt 5 =
          (n : ℝ) * (φ ^ 2 * Real.sqrt 5 - (1 / (φ * Real.sqrt 5)) * Real.sqrt 5) := by ring
      have hdiv1 : φ / Real.sqrt 5 * Real.sqrt 5 = φ := div_mul_cancel₀ _ sqrt5_ne_zero
      linear_combination hsub1 + hdiv1 - (n : ℝ) * h1
    rw [hlhs, hrhs]
    linear_combination 2 * (n : ℝ) ^ 2 * hadd + (n : ℝ) * (2 * hmul - hlin_coeff)
  change ((Rect1 n).ncard : ℝ) ≤ _ at hr1
  change ((Rect2 n).ncard : ℝ) ≤ _ at hr2
  change (O3.ncard : ℝ) ≤ _ at hr3_open
  change (O4.ncard : ℝ) ≤ _ at hr4_open
  linarith [hr1, hr2, hr3_open, hr3_le, hr4_open, hr4_le, hareas]

lemma fib_linear_lb (t : ℕ) (ht : 12 ≤ t) : 28657 * (t - 11) ≤ Nat.fib (2 * t - 1) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases ht12 : t = 11
    · subst ht12; decide
    · have hih := ih (by omega)
      have hidx : 2 * (t + 1) - 1 = (2 * t - 1) + 2 := by omega
      rw [hidx, Nat.fib_add_two]
      have hmono : Nat.fib (2 * t - 1) ≤ Nat.fib (2 * t - 1 + 1) := Nat.fib_mono (by omega)
      have hge1 : 28657 ≤ Nat.fib (2 * t - 1) := by
        have : 1 ≤ t - 11 := by omega
        nlinarith
      omega

lemma main_large_n (n : ℕ) (hn : 16000 ≤ n) :
    let R := Lang n '' {q : State | Reachable n q ∧ Live n q}
    R.Finite ∧ (R.ncard : ℝ) ≤ 2 * (n : ℝ) ^ 2 + φ ^ 2 * (n : ℝ) + 1 := by
  classical
  have hn2 : 2 ≤ n := by omega
  have hex_t : ∃ t : ℕ, (n : ℝ) * φ / Real.sqrt 5 + 3 < (Nat.fib (2 * t + 1) : ℝ) := by
    refine ⟨n + 5, ?_⟩
    have hge : ∀ k : ℕ, k ≤ Nat.fib (2 * k + 1) := by
      intro k; induction k with
      | zero => decide
      | succ k ih =>
        have : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
        rw [this, Nat.fib_add_two]
        have : 1 ≤ Nat.fib (2 * k + 1 + 1) := Nat.fib_pos.mpr (by omega)
        omega
    have hk : ((n + 5 : ℕ) : ℝ) ≤ (Nat.fib (2 * (n + 5) + 1) : ℝ) := by exact_mod_cast hge (n + 5)
    have hphi_s5 : φ / Real.sqrt 5 < 1 := by
      rw [div_lt_one sqrt5_pos]; linarith [phi_lt_two, sqrt5_gt_two]
    have hmul : (n : ℝ) * φ / Real.sqrt 5 ≤ (n : ℝ) := by
      have : (n : ℝ) * φ / Real.sqrt 5 = (n : ℝ) * (φ / Real.sqrt 5) := by ring
      rw [this]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    push_cast at hk; linarith
  set t : ℕ := Nat.find hex_t
  have ht_spec : (n : ℝ) * φ / Real.sqrt 5 + 3 < (Nat.fib (2 * t + 1) : ℝ) := Nat.find_spec hex_t
  have ht_pos : 1 ≤ t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    rw [ht0] at ht_spec
    simp only [mul_zero, zero_add, Nat.fib_one, Nat.cast_one] at ht_spec
    have : 0 ≤ (n : ℝ) * φ / Real.sqrt 5 := by positivity
    linarith
  have ht_min : (Nat.fib (2 * t - 1) : ℝ) ≤ (n : ℝ) * φ / Real.sqrt 5 + 3 := by
    have hlt : t - 1 < t := by omega
    have hnot := Nat.find_min hex_t hlt
    push Not at hnot
    have hidx : 2 * (t - 1) + 1 = 2 * t - 1 := by omega
    rwa [hidx] at hnot
  have ht_phi : (n : ℝ) ≤ φ ^ (2 * t + 2) := by
    have h1 := fib_real_le_phi_pow_add (2 * t + 1)
    have h2 : (n : ℝ) * φ / Real.sqrt 5 + 3 < (φ ^ (2 * t + 1) + 1) / Real.sqrt 5 :=
      lt_of_lt_of_le ht_spec h1
    have h3 : (n : ℝ) * φ + 3 * Real.sqrt 5 < φ ^ (2 * t + 1) + 1 := by
      have := mul_lt_mul_of_pos_right h2 sqrt5_pos
      have hl : ((n : ℝ) * φ / Real.sqrt 5 + 3) * Real.sqrt 5 = (n : ℝ) * φ + 3 * Real.sqrt 5 := by
        field_simp [sqrt5_ne_zero]
      have hr : (φ ^ (2 * t + 1) + 1) / Real.sqrt 5 * Real.sqrt 5 = φ ^ (2 * t + 1) + 1 :=
        div_mul_cancel₀ _ sqrt5_ne_zero
      linarith
    have h4 : (n : ℝ) * φ < φ ^ (2 * t + 1) := by linarith [sqrt5_gt_two]
    have h5 : (n : ℝ) < φ ^ (2 * t + 1) * φ⁻¹ := by
      have := mul_lt_mul_of_pos_right h4 phi_inv_pos
      rwa [mul_assoc, phi_mul_inv, mul_one] at this
    have h6 : φ ^ (2 * t + 1) * φ⁻¹ ≤ φ ^ (2 * t + 2) := by
      have hle : φ ^ (2 * t + 1) ≤ φ ^ (2 * t + 2) :=
        pow_le_pow_right₀ (le_of_lt phi_gt_one) (by omega)
      nlinarith [phi_inv_lt_one, phi_pow_pos (2 * t + 1)]
    linarith
  have ht_lin : (t : ℝ) ≤ 11 + (n : ℝ) / 28000 := by
    by_cases ht12 : 12 ≤ t
    · have hflb : (28657 : ℝ) * ((t : ℝ) - 11) ≤ (Nat.fib (2 * t - 1) : ℝ) := by
        have h1 : (28657 * (t - 11) : ℕ) ≤ Nat.fib (2 * t - 1) := fib_linear_lb t ht12
        have h2 : ((28657 * (t - 11) : ℕ) : ℝ) ≤ (Nat.fib (2 * t - 1) : ℝ) := by exact_mod_cast h1
        have hsub : ((t - 11 : ℕ) : ℝ) = (t : ℝ) - 11 := Nat.cast_sub (by omega)
        push_cast at h2; rw [hsub] at h2; exact h2
      have hphi_s5 : φ / Real.sqrt 5 < (73 : ℝ) / 100 := by
        rw [div_lt_iff₀ sqrt5_pos]
        have hs5 : (223 : ℝ) / 100 < Real.sqrt 5 := by nlinarith [sqrt5_sq, sqrt5_pos]
        nlinarith [phi_lt_162]
      have hn16 : (16000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hmul : (n : ℝ) * φ / Real.sqrt 5 ≤ (73 : ℝ) / 100 * (n : ℝ) := by
        have : (n : ℝ) * φ / Real.sqrt 5 = (n : ℝ) * (φ / Real.sqrt 5) := by ring
        rw [this]; nlinarith
      linarith
    · have : (t : ℝ) ≤ 11 := by exact_mod_cast (by omega : t ≤ 11)
      have : 0 ≤ (n : ℝ) / 28000 := by positivity
      linarith
  obtain ⟨hExc_fin, hExc_card⟩ := exc_card_le n t hn2 ht_phi
  obtain ⟨hTail_fin, hTail_card⟩ := tail_langs_card_le_real n t hn2 ht_phi
  obtain ⟨hR_fin, hR_card⟩ := core_tail_decomp n hn2 hTail_fin hExc_fin
  have hCore := core_analytic_le n t hn2 ht_spec
  refine ⟨hR_fin, ?_⟩
  have hR_cardR : ((Lang n '' {q : State | Reachable n q ∧ Live n q}).ncard : ℝ) ≤
      ((Rect1 n).ncard + (Rect2 n).ncard + (Rect3 n).ncard + (Rect4 n).ncard : ℝ) +
      ((Corner2 n).ncard : ℝ) + ((ExcSet n).ncard : ℝ) + ((TailLangs n).ncard : ℝ) := by
    exact_mod_cast hR_card
  have hC2R : ((Corner2 n).ncard : ℝ) ≤ 1 := by exact_mod_cast (corner2_card_le n).2
  have hExcR : ((ExcSet n).ncard : ℝ) ≤ 9 * (t : ℝ) + 51 := by exact_mod_cast hExc_card
  -- Final elementary arithmetic for n ≥ 16000!
  have hn16 : (16000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hslack : (275 : ℝ) / 1000 * (n : ℝ) ≤ (n : ℝ) / (φ * Real.sqrt 5) := by
    have hmul : (n : ℝ) / (φ * Real.sqrt 5) = (n : ℝ) * (1 / (φ * Real.sqrt 5)) := by ring
    rw [hmul]
    have hinv : (275 : ℝ) / 1000 ≤ 1 / (φ * Real.sqrt 5) := by
      rw [le_div_iff₀ (mul_pos phi_pos sqrt5_pos)]
      have hs5 : Real.sqrt 5 < (2237 : ℝ) / 1000 := by nlinarith [sqrt5_sq, sqrt5_pos]
      have hprod : φ * Real.sqrt 5 < (162 : ℝ) / 100 * ((2237 : ℝ) / 1000) :=
        mul_lt_mul phi_lt_162 (le_of_lt hs5) sqrt5_pos (by norm_num)
      linarith
    nlinarith
  have hsqrt_ub : Real.sqrt ((n : ℝ) + 2) ≤ (n : ℝ) / 125 := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith
  have hconst_s5 : 4 * Real.sqrt 5 < 9 := by
    have : Real.sqrt 5 < (225 : ℝ) / 100 := by nlinarith [sqrt5_sq, sqrt5_pos]
    linarith
  have hphi_s5_lt1 : φ / Real.sqrt 5 < 1 := by
    rw [div_lt_one sqrt5_pos]; linarith [phi_lt_two, sqrt5_gt_two]
  have hrew : (φ ^ 2 - 1 / (φ * Real.sqrt 5)) * (n : ℝ) = φ ^ 2 * (n : ℝ) - (n : ℝ) / (φ * Real.sqrt 5) := by
    ring
  linarith [hR_cardR, hC2R, hCore, hExcR, hTail_card, ht_lin, hslack, hsqrt_ub, hconst_s5, hphi_s5_lt1, hrew]

/-! ### Stage 4A: Fast integer tables, Euclidean floorSum, and exact integer core count -/

lemma sqrt5_gt_2236067 : (2236067 : ℝ) / 1000000 < Real.sqrt 5 := by
  nlinarith [sqrt5_sq, sqrt5_pos]

lemma sqrt5_lt_2236068 : Real.sqrt 5 < (2236068 : ℝ) / 1000000 := by
  nlinarith [sqrt5_sq, sqrt5_pos]

lemma phi_gt_1618033 : (1618033 : ℝ) / 1000000 < φ := by
  change (1618033 : ℝ) / 1000000 < (1 + Real.sqrt 5) / 2
  linarith [sqrt5_gt_2236067]

lemma phi_lt_1618034 : φ < (1618034 : ℝ) / 1000000 := by
  change (1 + Real.sqrt 5) / 2 < (1618034 : ℝ) / 1000000
  linarith [sqrt5_lt_2236068]

lemma phi_inv_gt_618033 : (618033 : ℝ) / 1000000 < φ⁻¹ := by
  linarith [phi_sub_inv, phi_gt_1618033]

lemma phi_inv_lt_618034 : φ⁻¹ < (618034 : ℝ) / 1000000 := by
  linarith [phi_sub_inv, phi_lt_1618034]

lemma phi_sq_gt_2618033 : (2618033 : ℝ) / 1000000 < φ ^ 2 := by
  linarith [phi_sq_eq, phi_gt_1618033]

lemma phi_sq_lt_2618034 : φ ^ 2 < (2618034 : ℝ) / 1000000 := by
  linarith [phi_sq_eq, phi_lt_1618034]

lemma phi_inv_sq_gt_381966 : (381966 : ℝ) / 1000000 < φ⁻¹ ^ 2 := by
  linarith [phi_inv_sq, phi_inv_lt_618034]

lemma phi_inv_sq_lt_381967 : φ⁻¹ ^ 2 < (381967 : ℝ) / 1000000 := by
  linarith [phi_inv_sq, phi_inv_gt_618033]

lemma inv_phi_sqrt5_gt : (276393 : ℝ) / 1000000 < 1 / (φ * Real.sqrt 5) := by
  rw [lt_div_iff₀ (mul_pos phi_pos sqrt5_pos)]
  have h1 : φ * Real.sqrt 5 < (1618034 : ℝ) / 1000000 * ((2236068 : ℝ) / 1000000) :=
    mul_lt_mul phi_lt_1618034 (le_of_lt sqrt5_lt_2236068) sqrt5_pos (by norm_num)
  nlinarith

lemma phi_div_sqrt5_lt : φ / Real.sqrt 5 < (723607 : ℝ) / 1000000 := by
  rw [div_lt_iff₀ sqrt5_pos]
  have hs5 : (22360679 : ℝ) / 10000000 < Real.sqrt 5 := by nlinarith only [sqrt5_sq, sqrt5_pos]
  have hphi : φ < (16180340 : ℝ) / 10000000 := by
    have : Real.sqrt 5 < (22360680 : ℝ) / 10000000 := by nlinarith only [sqrt5_sq, sqrt5_pos]
    change (1 + Real.sqrt 5) / 2 < (16180340 : ℝ) / 10000000
    linarith only [this]
  linarith only [hs5, hphi]

def fibTbl : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 5 | 6 => 8 | 7 => 13
  | 8 => 21 | 9 => 34 | 10 => 55 | 11 => 89 | 12 => 144 | 13 => 233 | 14 => 377 | 15 => 610
  | 16 => 987 | 17 => 1597 | 18 => 2584 | 19 => 4181 | 20 => 6765 | 21 => 10946
  | 22 => 17711 | 23 => 28657 | 24 => 46368 | 25 => 75025 | 26 => 121393 | 27 => 196418
  | 28 => 317811 | 29 => 514229 | 30 => 832040 | 31 => 1346269 | 32 => 2178309
  | k => Nat.fib k

lemma fibTbl_eq (k : ℕ) (hk : k ≤ 32) : fibTbl k = Nat.fib k := by
  interval_cases k <;> decide

def invHiTbl : ℕ → ℕ
  | 0 => 1000000
  | k + 1 => (invHiTbl k * 618034 + 999999) / 1000000

def invLoTbl : ℕ → ℕ
  | 0 => 1000000
  | k + 1 => (invLoTbl k * 618033) / 1000000

def phiLoTbl : ℕ → ℕ
  | 0 => 1000000
  | k + 1 => (phiLoTbl k * 1618033) / 1000000

lemma phi_inv_pow_le_invHiTbl (k : ℕ) : φ⁻¹ ^ k ≤ (invHiTbl k : ℝ) / 1000000 := by
  induction k with
  | zero => simp [invHiTbl]
  | succ k ih =>
    rw [pow_succ]
    have hstep : φ⁻¹ ^ k * φ⁻¹ ≤ ((invHiTbl k : ℝ) / 1000000) * ((618034 : ℝ) / 1000000) :=
      mul_le_mul ih (le_of_lt phi_inv_lt_618034) (le_of_lt phi_inv_pos) (by positivity)
    have hdiv : (invHiTbl k * 618034 : ℕ) ≤ invHiTbl (k + 1) * 1000000 := by
      simp only [invHiTbl]; omega
    have hdivR : (invHiTbl k : ℝ) * 618034 ≤ (invHiTbl (k + 1) : ℝ) * 1000000 := by
      exact_mod_cast hdiv
    linarith

lemma invLoTbl_le_phi_inv_pow (k : ℕ) : (invLoTbl k : ℝ) / 1000000 ≤ φ⁻¹ ^ k := by
  induction k with
  | zero => simp [invLoTbl]
  | succ k ih =>
    rw [pow_succ]
    have hdiv : invLoTbl (k + 1) * 1000000 ≤ invLoTbl k * 618033 := by
      simp only [invLoTbl]; exact Nat.div_mul_le_self _ _
    have hdivR : (invLoTbl (k + 1) : ℝ) * 1000000 ≤ (invLoTbl k : ℝ) * 618033 := by
      exact_mod_cast hdiv
    have hstep : ((invLoTbl k : ℝ) / 1000000) * ((618033 : ℝ) / 1000000) ≤ φ⁻¹ ^ k * φ⁻¹ :=
      mul_le_mul ih (le_of_lt phi_inv_gt_618033) (by positivity) (le_of_lt (phi_inv_pow_pos k))
    linarith

lemma phiLoTbl_le_phi_pow (k : ℕ) : (phiLoTbl k : ℝ) / 1000000 ≤ φ ^ k := by
  induction k with
  | zero => simp [phiLoTbl]
  | succ k ih =>
    rw [pow_succ]
    have hdiv : phiLoTbl (k + 1) * 1000000 ≤ phiLoTbl k * 1618033 := by
      simp only [phiLoTbl]; exact Nat.div_mul_le_self _ _
    have hdivR : (phiLoTbl (k + 1) : ℝ) * 1000000 ≤ (phiLoTbl k : ℝ) * 1618033 := by
      exact_mod_cast hdiv
    have hstep : ((phiLoTbl k : ℝ) / 1000000) * ((1618033 : ℝ) / 1000000) ≤ φ ^ k * φ :=
      mul_le_mul ih (le_of_lt phi_gt_1618033) (by positivity) (le_of_lt (phi_pow_pos k))
    linarith

/-- Structural-fuel Euclidean floor sum: equals `∑ i ∈ range n, (a * i + b) / m`. -/
def floorSumAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | fuel + 1, n, m, a, b =>
    if n = 0 ∨ m = 0 then 0
    else
      let q1 := a / m
      let r1 := a % m
      let q2 := b / m
      let r2 := b % m
      let ans := n * (n - 1) / 2 * q1 + n * q2
      let ymax := r1 * n + r2
      if ymax < m then ans
      else ans + floorSumAux fuel (ymax / m) r1 m (ymax % m)

lemma mod_lt_half_of_lt {m r : ℕ} (hr0 : 0 < r) (hrm : r < m) : 2 * (m % r) < m := by
  by_cases h2 : 2 * r ≤ m
  · have hmod : m % r < r := Nat.mod_lt m hr0
    omega
  · have hq : m / r = 1 := by
      have h1 : 1 ≤ m / r := (Nat.le_div_iff_mul_le hr0).mpr (by omega)
      have h2' : m / r < 2 := (Nat.div_lt_iff_lt_mul hr0).mpr (by omega)
      omega
    have hdm : r * (m / r) + m % r = m := Nat.div_add_mod m r
    rw [hq, mul_one] at hdm
    omega

lemma sum_floor_recip (n m r1 r2 : ℕ) (hm : 0 < m) (hr1 : r1 < m) (hr2 : r2 < m)
    (hge : m ≤ r1 * n + r2) :
    ∑ i ∈ Finset.range n, (r1 * i + r2) / m =
      ∑ j ∈ Finset.range ((r1 * n + r2) / m), (m * j + (r1 * n + r2) % m) / r1 := by
  set ymax := r1 * n + r2 with hymax_def
  set Y := ymax / m
  set rem := ymax % m
  have hr1_pos : 0 < r1 := by
    by_contra h0
    have hr10 : r1 = 0 := by omega
    have hge' : m ≤ r1 * n + r2 := hge
    rw [hr10, zero_mul, zero_add] at hge'
    omega
  have hdm : m * Y + rem = r1 * n + r2 := Nat.div_add_mod ymax m
  have hle_Y : ∀ i ∈ Finset.range n, (r1 * i + r2) / m ≤ Y := by
    intro i hi
    have hin : i < n := Finset.mem_range.mp hi
    exact Nat.div_le_div_right (by dsimp only [ymax]; nlinarith)
  have hLHS : ∑ i ∈ Finset.range n, (r1 * i + r2) / m =
      ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range Y, if m * (k + 1) ≤ r1 * i + r2 then 1 else 0 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_boole, Nat.cast_id]
    have hfilt : (Finset.range Y).filter (fun k => m * (k + 1) ≤ r1 * i + r2) =
        Finset.range ((r1 * i + r2) / m) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · intro ⟨_, hle⟩
        have h1 : k + 1 ≤ (r1 * i + r2) / m := (Nat.le_div_iff_mul_le hm).mpr (by linarith)
        omega
      · intro hk
        have hY := hle_Y i hi
        refine ⟨by omega, ?_⟩
        have h1 : (k + 1) * m ≤ r1 * i + r2 := (Nat.le_div_iff_mul_le hm).mp (by omega)
        linarith
    rw [hfilt, Finset.card_range]
  rw [hLHS, Finset.sum_comm]
  have hinner : ∀ k ∈ Finset.range Y,
      (∑ i ∈ Finset.range n, if m * (k + 1) ≤ r1 * i + r2 then 1 else 0) =
        (m * (Y - 1 - k) + rem) / r1 := by
    intro k hk
    have hkY : k < Y := Finset.mem_range.mp hk
    rw [Finset.sum_boole, Nat.cast_id]
    set c := (m * (Y - 1 - k) + rem) / r1
    have hc_le : c ≤ n := by
      have h1 : m * (Y - 1 - k) + rem < r1 * n := by
        have hmk : m * (Y - 1 - k) + m * (k + 1) = m * Y := by
          have : (Y - 1 - k) + (k + 1) = Y := by omega
          nlinarith
        have hmk1 : m ≤ m * (k + 1) := by nlinarith
        omega
      have : (m * (Y - 1 - k) + rem) / r1 < n := (Nat.div_lt_iff_lt_mul hr1_pos).mpr (by linarith)
      omega
    have hcard : ((Finset.range n).filter (fun i => m * (k + 1) ≤ r1 * i + r2)).card =
        ((Finset.range n).filter (fun i' => i' < c)).card := by
      refine Finset.card_bij (fun i _ => n - 1 - i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
        refine ⟨by omega, ?_⟩
        have hsum : m * (Y - 1 - k) + m * (k + 1) = m * Y := by
          have : (Y - 1 - k) + (k + 1) = Y := by omega
          nlinarith
        have hmul : (n - 1 - i + 1) * r1 ≤ m * (Y - 1 - k) + rem := by
          have hni : (n - 1 - i + 1) + i = n := by omega
          have hnr : (n - 1 - i + 1) * r1 + r1 * i = r1 * n := by
            rw [mul_comm (n - 1 - i + 1) r1, ← mul_add, hni]
          omega
        have : n - 1 - i + 1 ≤ c := (Nat.le_div_iff_mul_le hr1_pos).mpr hmul
        omega
      · intro i1 hi1 i2 hi2 heq
        simp only [Finset.mem_filter, Finset.mem_range] at hi1 hi2
        omega
      · intro i' hi'
        simp only [Finset.mem_filter, Finset.mem_range] at hi'
        refine ⟨n - 1 - i', ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        have hsum : m * (Y - 1 - k) + m * (k + 1) = m * Y := by
          have : (Y - 1 - k) + (k + 1) = Y := by omega
          rw [← mul_add, this]
        have hmul : (i' + 1) * r1 ≤ m * (Y - 1 - k) + rem := (Nat.le_div_iff_mul_le hr1_pos).mp (by omega)
        have hni : (n - 1 - i') + (i' + 1) = n := by omega
        have hnr : r1 * (n - 1 - i') + (i' + 1) * r1 = r1 * n := by
          rw [mul_comm (i' + 1) r1, ← mul_add, hni]
        omega
    rw [hcard]
    have hfilt2 : (Finset.range n).filter (fun i' => i' < c) = Finset.range c := by
      ext i'; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt2, Finset.card_range]
  rw [Finset.sum_congr rfl hinner]
  have href := Finset.sum_range_reflect (fun j => (m * j + rem) / r1) Y
  simpa using href

lemma floorSumAux_eq_sum : ∀ fuel n m a b : ℕ,
    m < 2 ^ ((fuel + 1) / 2) → (0 < m → a % m < 2 ^ (fuel / 2)) →
    floorSumAux fuel n m a b = ∑ i ∈ Finset.range n, (a * i + b) / m := by
  intro fuel
  induction fuel with
  | zero =>
    intro n m a b hm _
    have hm0 : m = 0 := by norm_num at hm; omega
    subst hm0
    simp [floorSumAux]
  | succ fuel ih =>
    intro n m a b hm hrm
    unfold floorSumAux
    by_cases hnm : n = 0 ∨ m = 0
    · rw [if_pos hnm]
      rcases hnm with rfl | rfl <;> simp
    · rw [if_neg hnm]
      have hn0 : 0 < n := by omega
      have hm0 : 0 < m := by omega
      set q1 := a / m
      set r1 := a % m
      set q2 := b / m
      set r2 := b % m
      have ha_eq : m * q1 + r1 = a := Nat.div_add_mod a m
      have hb_eq : m * q2 + r2 = b := Nat.div_add_mod b m
      have hr1_lt : r1 < m := Nat.mod_lt a hm0
      have hr2_lt : r2 < m := Nat.mod_lt b hm0
      have hsplit : ∑ i ∈ Finset.range n, (a * i + b) / m =
          n * (n - 1) / 2 * q1 + n * q2 + ∑ i ∈ Finset.range n, (r1 * i + r2) / m := by
        have hterm : ∀ i ∈ Finset.range n,
            (a * i + b) / m = q1 * i + q2 + (r1 * i + r2) / m := by
          intro i _
          have heq : a * i + b = (r1 * i + r2) + (q1 * i + q2) * m := by
            nlinarith [ha_eq, hb_eq]
          rw [heq, Nat.add_mul_div_right _ _ hm0]
          ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, Finset.sum_range_id, Finset.sum_const, Finset.card_range, smul_eq_mul]
        ring
      rw [hsplit]
      set ymax := r1 * n + r2
      by_cases hylt : ymax < m
      · rw [if_pos hylt]
        have hzero : ∑ i ∈ Finset.range n, (r1 * i + r2) / m = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hin : i < n := Finset.mem_range.mp hi
          have hlt : r1 * i + r2 < m := by
            have : r1 * i ≤ r1 * n := Nat.mul_le_mul_left r1 (le_of_lt hin)
            have : r1 * n + r2 < m := hylt
            omega
          exact Nat.div_eq_of_lt hlt
        omega
      · rw [if_neg hylt]
        have hge : m ≤ r1 * n + r2 := by dsimp only [ymax] at hylt; omega
        have hr1_pos : 0 < r1 := by
          by_contra h0
          have hr10 : r1 = 0 := by omega
          have hge' : m ≤ r1 * n + r2 := hge
          rw [hr10, zero_mul, zero_add] at hge'
          omega
        have hr1_bd : r1 < 2 ^ ((fuel + 1) / 2) := hrm hm0
        have hm_mod_bd : 0 < r1 → m % r1 < 2 ^ (fuel / 2) := by
          intro _
          by_cases hpar : Even fuel
          · rcases hpar with ⟨k, rfl⟩
            have h1 : (k + k + 1) / 2 = k := by omega
            have h2 : (k + k) / 2 = k := by omega
            rw [h1] at hr1_bd; rw [h2]
            have : m % r1 < r1 := Nat.mod_lt m hr1_pos
            omega
          · have hodd : Odd fuel := Nat.not_even_iff_odd.mp hpar
            rcases hodd with ⟨k, rfl⟩
            have hhalf := mod_lt_half_of_lt hr1_pos hr1_lt
            have h1 : (2 * k + 1 + 1 + 1) / 2 = k + 1 := by omega
            have h2 : (2 * k + 1) / 2 = k := by omega
            rw [h1] at hm; rw [h2]
            have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
            omega
        rw [ih (ymax / m) r1 m (ymax % m) hr1_bd hm_mod_bd]
        rw [sum_floor_recip n m r1 r2 hm0 hr1_lt hr2_lt hge]

/-- Sum of `⌊(a * x + b) / m⌋` over integers `x ∈ [L, R]` (for `m = 4181`, `a > 0`). -/
def sumFloorLin (L R : ℤ) (a : ℕ) (b : ℤ) (m : ℕ) : ℤ :=
  if L > R then 0
  else
    let cnt : ℕ := (R - L + 1).toNat
    let b0 : ℤ := (a : ℤ) * L + b
    if b0 < 0 then
      let sh : ℕ := ((-b0 + (m : ℤ) - 1) / (m : ℤ)).toNat
      (floorSumAux 26 cnt m a (b0 + (sh : ℤ) * (m : ℤ)).toNat : ℤ) - (cnt : ℤ) * (sh : ℤ)
    else
      (floorSumAux 26 cnt m a b0.toNat : ℤ)

lemma sumFloorLin_eq_sum (L R : ℤ) (a : ℕ) (b : ℤ) (m : ℕ) (hm0 : 0 < m) (hm_lt : m < 8192) :
    sumFloorLin L R a b m = ∑ x ∈ Finset.Icc L R, ((a : ℤ) * x + b) / (m : ℤ) := by
  unfold sumFloorLin
  by_cases hgt : L > R
  · rw [if_pos hgt]
    have hemp : Finset.Icc L R = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp]; simp
  · rw [if_neg hgt]
    have hLR : L ≤ R := by omega
    set cnt : ℕ := (R - L + 1).toNat
    set b0 : ℤ := (a : ℤ) * L + b
    have hcnt_eq : (cnt : ℤ) = R - L + 1 := Int.toNat_of_nonneg (by omega)
    have hIcc_eq : ∑ x ∈ Finset.Icc L R, ((a : ℤ) * x + b) / (m : ℤ) =
        ∑ i ∈ Finset.range cnt, ((a : ℤ) * (i : ℤ) + b0) / (m : ℤ) := by
      refine Finset.sum_bij (fun x _ => (x - L).toNat) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_Icc] at hx
        simp only [Finset.mem_range]; omega
      · intro x1 hx1 x2 hx2 h
        simp only [Finset.mem_Icc] at hx1 hx2
        omega
      · intro i hi
        simp only [Finset.mem_range] at hi
        refine ⟨L + (i : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro x hx
        simp only [Finset.mem_Icc] at hx
        have h1 : (((x - L).toNat : ℕ) : ℤ) = x - L := Int.toNat_of_nonneg (by omega)
        rw [h1]; congr 1; simp only [b0]; ring
    rw [hIcc_eq]
    have hm13 : m < 2 ^ ((26 + 1) / 2) := by norm_num; omega
    have ha13 : 0 < m → a % m < 2 ^ (26 / 2) := fun _ =>
      lt_trans (Nat.mod_lt a hm0) (by norm_num; omega)
    by_cases hb0 : b0 < 0
    · dsimp only
      rw [if_pos hb0]
      set sh : ℕ := ((-b0 + (m : ℤ) - 1) / (m : ℤ)).toNat
      have hsh_nonneg : 0 ≤ (-b0 + (m : ℤ) - 1) / (m : ℤ) :=
        Int.ediv_nonneg (by omega) (by omega)
      have hsh_eq : (sh : ℤ) = (-b0 + (m : ℤ) - 1) / (m : ℤ) := Int.toNat_of_nonneg hsh_nonneg
      have hb_shift_nn : 0 ≤ b0 + (sh : ℤ) * (m : ℤ) := by
        have hmod : (-b0 + (m : ℤ) - 1) % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos _ (by omega)
        have hdm := Int.mul_ediv_add_emod (-b0 + (m : ℤ) - 1) (m : ℤ)
        rw [← hsh_eq] at hdm
        linarith
      rw [floorSumAux_eq_sum 26 cnt m a (b0 + (sh : ℤ) * (m : ℤ)).toNat hm13 ha13]
      rw [Nat.cast_sum]
      have hsum_shift :
          (∑ i ∈ Finset.range cnt, (((a * i + (b0 + (sh : ℤ) * (m : ℤ)).toNat) / m : ℕ) : ℤ)) =
            ∑ i ∈ Finset.range cnt, (((a : ℤ) * (i : ℤ) + b0) / (m : ℤ) + (sh : ℤ)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : (((b0 + (sh : ℤ) * (m : ℤ)).toNat : ℕ) : ℤ) = b0 + (sh : ℤ) * (m : ℤ) :=
          Int.toNat_of_nonneg hb_shift_nn
        have h2 : (((a * i + (b0 + (sh : ℤ) * (m : ℤ)).toNat) / m : ℕ) : ℤ) =
            ((a : ℤ) * (i : ℤ) + b0 + (sh : ℤ) * (m : ℤ)) / (m : ℤ) := by
          have : (((a * i + (b0 + (sh : ℤ) * (m : ℤ)).toNat) : ℕ) : ℤ) =
              (a : ℤ) * (i : ℤ) + b0 + (sh : ℤ) * (m : ℤ) := by
            push_cast; rw [h1]; ring
          rw [← this]; rfl
        rw [h2, Int.add_mul_ediv_right _ _ (by omega : (m : ℤ) ≠ 0)]
      rw [hsum_shift, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    · dsimp only
      rw [if_neg hb0]
      rw [floorSumAux_eq_sum 26 cnt m a b0.toNat hm13 ha13, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : ((b0.toNat : ℕ) : ℤ) = b0 := Int.toNat_of_nonneg (by omega)
      have : (((a * i + b0.toNat : ℕ) : ℤ)) = (a : ℤ) * (i : ℤ) + b0 := by
        push_cast; rw [h1]
      rw [← this]
      rfl

-- Convergent k = 19: p = F_18 = 2584, q = F_19 = 4181, D = 2*p + q = 9349.
def pC : ℤ := 2584
def qC : ℤ := 4181
def dC : ℤ := 9349

def rectUpperInt (U0 U1 V0 V1 : ℤ) : ℕ :=
  if U1 ≤ U0 ∨ V1 ≤ V0 then 0
  else
    let c0_lo := (U0 - V1) / dC + 1
    let c0_hi := (U1 - V0 - 1) / dC
    if c0_lo > c0_hi then 0
    else
      let m_lo := (U0 - V0) / dC
      let m_hi := (U1 - V1) / dC
      let hi_s := sumFloorLin c0_lo (min c0_hi m_hi) 6765 (V1 - 1) 4181 +
                  sumFloorLin (-c0_hi) (-max c0_lo (m_hi + 1)) 2584 (U1 - 1) 4181
      let lo_s := sumFloorLin (-min c0_hi m_lo) (-c0_lo) 2584 U0 4181 +
                  sumFloorLin (max c0_lo (m_lo + 1)) c0_hi 6765 V0 4181
      (hi_s - lo_s).toNat

def IntBox (U0 U1 V0 V1 : ℤ) : Set (ℤ × ℤ) :=
  {p | U0 < qC * p.1 + pC * p.2 ∧ qC * p.1 + pC * p.2 < U1 ∧
       V0 < qC * p.1 - (qC + pC) * p.2 ∧ qC * p.1 - (qC + pC) * p.2 < V1}

lemma intBox_ncard_eq_rectUpperInt (U0 U1 V0 V1 : ℤ) :
    (IntBox U0 U1 V0 V1).Finite ∧ (IntBox U0 U1 V0 V1).ncard = rectUpperInt U0 U1 V0 V1 := by
  unfold rectUpperInt
  by_cases hemp : U1 ≤ U0 ∨ V1 ≤ V0
  · rw [if_pos hemp]
    have h0 : IntBox U0 U1 V0 V1 = ∅ := by
      ext ⟨c1, c0⟩; simp only [IntBox, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      omega
    rw [h0]; exact ⟨Set.finite_empty, by simp⟩
  · rw [if_neg hemp]
    have hUlt : U0 < U1 := by omega
    have hVlt : V0 < V1 := by omega
    set c0_lo := (U0 - V1) / dC + 1
    set c0_hi := (U1 - V0 - 1) / dC
    have hc0_iff : ∀ c1 c0 : ℤ, (c1, c0) ∈ IntBox U0 U1 V0 V1 → c0_lo ≤ c0 ∧ c0 ≤ c0_hi := by
      intro c1 c0 ⟨h1, h2, h3, h4⟩
      have hdpos : (0 : ℤ) < dC := by norm_num [dC]
      have hdiff : U0 - V1 < dC * c0 ∧ dC * c0 < U1 - V0 := by
        simp only [dC, pC, qC] at h1 h2 h3 h4 ⊢; constructor <;> linarith
      constructor
      · have : (U0 - V1) / dC < c0 := (Int.ediv_lt_iff_lt_mul hdpos).mpr (by linarith)
        omega
      · have : c0 ≤ (U1 - V0 - 1) / dC := (Int.le_ediv_iff_mul_le hdpos).mpr (by linarith)
        omega
    by_cases hc0emp : c0_lo > c0_hi
    · rw [if_pos hc0emp]
      have h0 : IntBox U0 U1 V0 V1 = ∅ := by
        ext ⟨c1, c0⟩; simp only [Set.mem_empty_iff_false, iff_false]
        intro h; have := hc0_iff c1 c0 h; omega
      rw [h0]; exact ⟨Set.finite_empty, by simp⟩
    · rw [if_neg hc0emp]
      have hdpos : (0 : ℤ) < dC := by norm_num [dC]
      have hqpos : (0 : ℤ) < qC := by norm_num [qC]
      set lo1 : ℤ → ℤ := fun c0 => (U0 - pC * c0) / qC
      set lo2 : ℤ → ℤ := fun c0 => (V0 + (qC + pC) * c0) / qC
      set hi1 : ℤ → ℤ := fun c0 => (U1 - 1 - pC * c0) / qC
      set hi2 : ℤ → ℤ := fun c0 => (V1 - 1 + (qC + pC) * c0) / qC
      set F : Finset (ℤ × ℤ) :=
        (Finset.Icc c0_lo c0_hi).biUnion fun c0 =>
          (Finset.Icc (max (lo1 c0) (lo2 c0) + 1) (min (hi1 c0) (hi2 c0))).map
            ⟨fun c1 => (c1, c0), fun _ _ h => (Prod.mk.inj h).1⟩
      have hEq : IntBox U0 U1 V0 V1 = (F : Set (ℤ × ℤ)) := by
        ext ⟨c1, c0⟩
        simp only [Finset.mem_coe, F, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · intro h
          have hc0 := hc0_iff c1 c0 h
          refine ⟨c0, hc0, c1, ⟨?_, ?_⟩, rfl⟩
          · rcases h with ⟨h1, _, h3, _⟩
            have ha : lo1 c0 < c1 := (Int.ediv_lt_iff_lt_mul hqpos).mpr (by linarith)
            have hb : lo2 c0 < c1 := (Int.ediv_lt_iff_lt_mul hqpos).mpr (by linarith)
            omega
          · rcases h with ⟨_, h2, _, h4⟩
            have ha : c1 ≤ hi1 c0 := (Int.le_ediv_iff_mul_le hqpos).mpr (by linarith)
            have hb : c1 ≤ hi2 c0 := (Int.le_ediv_iff_mul_le hqpos).mpr (by linarith)
            omega
        · rintro ⟨c0', _, c1', ⟨hlo, hhi⟩, heq⟩
          rcases Prod.mk.inj heq with ⟨heq1, heq0⟩
          rw [heq1, heq0] at hlo hhi
          dsimp only [lo1, lo2] at hlo
          dsimp only [hi1, hi2] at hhi
          have h1 : U0 - pC * c0 < c1 * qC := (Int.ediv_lt_iff_lt_mul hqpos).mp (by omega)
          have h3 : V0 + (qC + pC) * c0 < c1 * qC := (Int.ediv_lt_iff_lt_mul hqpos).mp (by omega)
          have h2 : c1 * qC ≤ U1 - 1 - pC * c0 := (Int.le_ediv_iff_mul_le hqpos).mp (by omega)
          have h4 : c1 * qC ≤ V1 - 1 + (qC + pC) * c0 := (Int.le_ediv_iff_mul_le hqpos).mp (by omega)
          have hmulc : c1 * qC = qC * c1 := mul_comm c1 qC
          change U0 < qC * c1 + pC * c0 ∧ qC * c1 + pC * c0 < U1 ∧
            V0 < qC * c1 - (qC + pC) * c0 ∧ qC * c1 - (qC + pC) * c0 < V1
          refine ⟨by linarith only [h1, hmulc], by linarith only [h2, hmulc],
            by linarith only [h3, hmulc], by linarith only [h4, hmulc]⟩
      rw [hEq]
      refine ⟨F.finite_toSet, ?_⟩
      rw [Set.ncard_coe_finset]
      have hdisj : (Finset.Icc c0_lo c0_hi : Set ℤ).PairwiseDisjoint
          (fun c0 => (Finset.Icc (max (lo1 c0) (lo2 c0) + 1) (min (hi1 c0) (hi2 c0))).map
            ⟨fun c1 => (c1, c0), fun _ _ h => (Prod.mk.inj h).1⟩) := by
        intro a _ b _ hab
        rw [Function.onFun, Finset.disjoint_left]
        intro p hpa hpb
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hpa hpb
        rcases hpa with ⟨_, _, rfl⟩
        rcases hpb with ⟨_, _, heq⟩
        exact hab (Prod.mk.inj heq).2.symm
      have hcardF : (F.card : ℤ) =
          ∑ c0 ∈ Finset.Icc c0_lo c0_hi, (min (hi1 c0) (hi2 c0) - max (lo1 c0) (lo2 c0)) := by
        rw [Finset.card_biUnion hdisj]
        push_cast
        refine Finset.sum_congr rfl fun c0 hc0 => ?_
        rw [Finset.card_map, Int.card_Icc]
        simp only [Finset.mem_Icc] at hc0
        have hlo_le_hi : max (lo1 c0) (lo2 c0) ≤ min (hi1 c0) (hi2 c0) := by
          have hd_lo : U0 - V1 < dC * c0 := by
            have := (Int.ediv_lt_iff_lt_mul hdpos).mp (by omega : (U0 - V1) / dC < c0)
            linarith
          have hd_hi : dC * c0 ≤ U1 - V0 - 1 := by
            have := (Int.le_ediv_iff_mul_le hdpos).mp (hc0.2)
            linarith
          have h11 : lo1 c0 ≤ hi1 c0 := Int.ediv_le_ediv hqpos (by omega)
          have h22 : lo2 c0 ≤ hi2 c0 := Int.ediv_le_ediv hqpos (by omega)
          have h12 : lo1 c0 ≤ hi2 c0 := Int.ediv_le_ediv hqpos (by simp only [dC, pC, qC] at hd_lo ⊢; linarith)
          have h21 : lo2 c0 ≤ hi1 c0 := Int.ediv_le_ediv hqpos (by simp only [dC, pC, qC] at hd_hi ⊢; linarith)
          omega
        have hsub_nn : 0 ≤ min (hi1 c0) (hi2 c0) + 1 - (max (lo1 c0) (lo2 c0) + 1) := by omega
        have := Int.toNat_of_nonneg hsub_nn
        omega
      set m_lo := (U0 - V0) / dC
      set m_hi := (U1 - V1) / dC
      have hhi_sum : ∑ c0 ∈ Finset.Icc c0_lo c0_hi, min (hi1 c0) (hi2 c0) =
          sumFloorLin c0_lo (min c0_hi m_hi) 6765 (V1 - 1) 4181 +
          sumFloorLin (-c0_hi) (-max c0_lo (m_hi + 1)) 2584 (U1 - 1) 4181 := by
        rw [sumFloorLin_eq_sum _ _ _ _ _ (by norm_num) (by norm_num),
            sumFloorLin_eq_sum _ _ _ _ _ (by norm_num) (by norm_num)]
        have hpart : Finset.Icc c0_lo c0_hi =
            Finset.Icc c0_lo (min c0_hi m_hi) ∪ Finset.Icc (max c0_lo (m_hi + 1)) c0_hi := by
          ext c0; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj_p : Disjoint (Finset.Icc c0_lo (min c0_hi m_hi))
            (Finset.Icc (max c0_lo (m_hi + 1)) c0_hi) := by
          rw [Finset.disjoint_left]; intro c0 h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        rw [hpart, Finset.sum_union hdisj_p]
        congr 1
        · refine Finset.sum_congr rfl fun c0 hc0 => ?_
          simp only [Finset.mem_Icc] at hc0
          have hle : dC * c0 ≤ U1 - V1 := by
            have := (Int.le_ediv_iff_mul_le hdpos).mp (le_trans hc0.2 (min_le_right _ _))
            linarith
          have hmin : hi2 c0 ≤ hi1 c0 := Int.ediv_le_ediv hqpos
            (by simp only [dC, pC, qC] at hle ⊢; linarith)
          rw [min_eq_right hmin]
          simp only [hi2, qC, pC]; congr 1; ring
        · refine Finset.sum_bij (fun c0 _ => -c0) ?_ ?_ ?_ ?_
          · intro c0 hc0; simp only [Finset.mem_Icc] at hc0 ⊢; omega
          · intro a _ b _ h; omega
          · intro y hy; simp only [Finset.mem_Icc] at hy
            exact ⟨-y, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩
          · intro c0 hc0
            simp only [Finset.mem_Icc] at hc0
            have hgt : U1 - V1 < dC * c0 := by
              have := (Int.ediv_lt_iff_lt_mul hdpos).mp (by omega : m_hi < c0)
              linarith
            have hmin : hi1 c0 ≤ hi2 c0 := Int.ediv_le_ediv hqpos
              (by simp only [dC, pC, qC] at hgt ⊢; linarith)
            rw [min_eq_left hmin]
            simp only [hi1, qC, pC]; congr 1; ring
      have hlo_sum : ∑ c0 ∈ Finset.Icc c0_lo c0_hi, max (lo1 c0) (lo2 c0) =
          sumFloorLin (-min c0_hi m_lo) (-c0_lo) 2584 U0 4181 +
          sumFloorLin (max c0_lo (m_lo + 1)) c0_hi 6765 V0 4181 := by
        rw [sumFloorLin_eq_sum _ _ _ _ _ (by norm_num) (by norm_num),
            sumFloorLin_eq_sum _ _ _ _ _ (by norm_num) (by norm_num)]
        have hpart : Finset.Icc c0_lo c0_hi =
            Finset.Icc c0_lo (min c0_hi m_lo) ∪ Finset.Icc (max c0_lo (m_lo + 1)) c0_hi := by
          ext c0; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj_p : Disjoint (Finset.Icc c0_lo (min c0_hi m_lo))
            (Finset.Icc (max c0_lo (m_lo + 1)) c0_hi) := by
          rw [Finset.disjoint_left]; intro c0 h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        rw [hpart, Finset.sum_union hdisj_p]
        congr 1
        · refine Finset.sum_bij (fun c0 _ => -c0) ?_ ?_ ?_ ?_
          · intro c0 hc0; simp only [Finset.mem_Icc] at hc0 ⊢; omega
          · intro a _ b _ h; omega
          · intro y hy; simp only [Finset.mem_Icc] at hy
            exact ⟨-y, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩
          · intro c0 hc0
            simp only [Finset.mem_Icc] at hc0
            have hle : dC * c0 ≤ U0 - V0 := by
              have := (Int.le_ediv_iff_mul_le hdpos).mp (le_trans hc0.2 (min_le_right _ _))
              linarith
            have hmax : lo2 c0 ≤ lo1 c0 := Int.ediv_le_ediv hqpos
              (by simp only [dC, pC, qC] at hle ⊢; linarith)
            rw [max_eq_left hmax]
            simp only [lo1, qC, pC]; congr 1; ring
        · refine Finset.sum_congr rfl fun c0 hc0 => ?_
          simp only [Finset.mem_Icc] at hc0
          have hgt : U0 - V0 < dC * c0 := by
            have := (Int.ediv_lt_iff_lt_mul hdpos).mp (by omega : m_lo < c0)
            linarith
          have hmax : lo1 c0 ≤ lo2 c0 := Int.ediv_le_ediv hqpos
            (by simp only [dC, pC, qC] at hgt ⊢; linarith)
          rw [max_eq_right hmax]
          simp only [lo2, qC, pC]; congr 1; ring
      rw [Finset.sum_sub_distrib, hhi_sum, hlo_sum] at hcardF
      dsimp only
      exact_mod_cast (by omega : (F.card : ℤ) =
        (((sumFloorLin c0_lo (min c0_hi m_hi) 6765 (V1 - 1) 4181 +
          sumFloorLin (-c0_hi) (-max c0_lo (m_hi + 1)) 2584 (U1 - 1) 4181) -
         (sumFloorLin (-min c0_hi m_lo) (-c0_lo) 2584 U0 4181 +
          sumFloorLin (max c0_lo (m_lo + 1)) c0_hi 6765 V0 4181)).toNat : ℤ))

lemma eps19_bound : 0 < (qC : ℝ) * φ⁻¹ - (pC : ℝ) ∧ (qC : ℝ) * φ⁻¹ - (pC : ℝ) < (11 : ℝ) / 100000 := by
  have h1 := fib_phi_inv_approx 19 (by omega)
  have hf19 : Nat.fib 19 = 4181 := by decide
  have hf18 : Nat.fib 18 = 2584 := by decide
  rw [hf19, show 19 - 1 = 18 from rfl, hf18] at h1
  have hsign : (-1 : ℝ) ^ (19 + 1) = 1 := by norm_num
  rw [hsign, one_mul] at h1
  change (4181 : ℝ) * φ⁻¹ - 2584 = φ⁻¹ ^ 19 at h1
  have hlt : φ⁻¹ ^ 19 ≤ (invHiTbl 19 : ℝ) / 1000000 := phi_inv_pow_le_invHiTbl 19
  have htbl : invHiTbl 19 = 109 := by decide
  rw [htbl] at hlt
  constructor
  · change 0 < (4181 : ℝ) * φ⁻¹ - 2584; rw [h1]; exact phi_inv_pow_pos 19
  · change (4181 : ℝ) * φ⁻¹ - 2584 < (11 : ℝ) / 100000; rw [h1]; linarith

lemma qU_err_lt_one (c1 c0 : ℤ) (hc0 : |c0| ≤ 9000) :
    |(qC : ℝ) * U c1 c0 - ((qC * c1 + pC * c0 : ℤ) : ℝ)| < 1 := by
  have hdiff : (qC : ℝ) * U c1 c0 - ((qC * c1 + pC * c0 : ℤ) : ℝ) =
      (c0 : ℝ) * ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) := by
    unfold U; push_cast; ring
  rw [hdiff, abs_mul]
  have heps := eps19_bound
  rw [abs_of_pos heps.1]
  have hc0R : |(c0 : ℝ)| ≤ 9000 := by exact_mod_cast hc0
  nlinarith [abs_nonneg (c0 : ℝ)]

lemma qV_err_lt_one (c1 c0 : ℤ) (hc0 : |c0| ≤ 9000) :
    |(qC : ℝ) * V c1 c0 - ((qC * c1 - (qC + pC) * c0 : ℤ) : ℝ)| < 1 := by
  have hdiff : (qC : ℝ) * V c1 c0 - ((qC * c1 - (qC + pC) * c0 : ℤ) : ℝ) =
      -(c0 : ℝ) * ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) := by
    unfold V; push_cast
    linear_combination -(qC : ℝ) * (c0 : ℝ) * phi_sub_inv
  rw [hdiff, abs_mul, abs_neg]
  have heps := eps19_bound
  rw [abs_of_pos heps.1]
  have hc0R : |(c0 : ℝ)| ≤ 9000 := by exact_mod_cast hc0
  nlinarith [abs_nonneg (c0 : ℝ)]

def coreExactInt (n : ℕ) : ℕ :=
  let nI : ℤ := (n : ℤ)
  rectUpperInt (-(qC + pC) - 2) (nI * (qC + pC) + 2) (-nI * pC - (qC - pC) - 2) (nI * (qC - pC) + pC + 2) +
  rectUpperInt (-qC - 2) (nI * (qC + pC) - qC + 2) (-nI * pC - qC - 2) ((nI - 1) * (qC - pC) + 2) +
  rectUpperInt (-(qC + pC) - 2) (nI * qC + 2) (nI * (qC - pC) + pC - 2) (nI * qC + pC + 2) +
  rectUpperInt (-qC - 2) ((nI - 1) * qC + 2) ((nI - 1) * (qC - pC) - 2) (nI * qC - (qC - pC) + 2) - 9

def corner2Int (n : ℕ) : ℕ :=
  let nI : ℤ := (n : ℤ)
  min 1 (rectUpperInt ((nI - 1) * qC - 2) (nI * qC + 2) (nI * (qC - pC) - qC - 2) ((nI - 1) * (qC - pC) + 2))

def excCaseAInt (n : ℕ) : ℕ :=
  let nI : ℤ := (n : ℤ)
  rectUpperInt (nI * qC - (qC + pC) - 2) (nI * qC + 2) ((nI - 1) * (qC - pC) - 2) (nI * (qC - pC) + pC + 2)

lemma c0_abs_le_of_rect (n : ℕ) (hn : n ≤ 3000) (c1 c0 : ℤ)
    (hU1 : -φ - 1 ≤ U c1 c0) (hU2 : U c1 c0 ≤ (n : ℝ) * φ + 1)
    (hV1 : -(n : ℝ) * φ⁻¹ - 2 ≤ V c1 c0) (hV2 : V c1 c0 ≤ (n : ℝ) + φ⁻¹ + 1) :
    |c0| ≤ 9000 := by
  have hc0 := c0_eq_U_sub_V c1 c0
  have hnR : (n : ℝ) ≤ 3000 := by exact_mod_cast hn
  have h1 : |(c0 : ℝ)| < 9000 := by
    rw [hc0, abs_div, abs_of_pos sqrt5_pos, div_lt_iff₀ sqrt5_pos, abs_lt]
    constructor <;> nlinarith [phi_gt_16, phi_lt_162, phi_inv_pos, phi_inv_lt_one, sqrt5_gt_two]
  have h2 : (|c0| : ℝ) < 9000 := by simpa using h1
  have h3 : |c0| < 9000 := by exact_mod_cast h2
  omega

lemma ncard_subset_diff_finset {α : Type*} [DecidableEq α] {S T : Set α} {E : Finset α}
    (hTfin : T.Finite) (hST : S ⊆ T) (hET : ∀ x ∈ E, x ∈ T) (hES : ∀ x ∈ E, x ∉ S) :
    S.ncard + E.card ≤ T.ncard := by
  have hsub : S ∪ (E : Set α) ⊆ T := Set.union_subset hST (fun x hx => hET x hx)
  have hdisj : Disjoint S (E : Set α) := by
    rw [Set.disjoint_left]
    intro x hxS hxE
    exact hES x hxE hxS
  have hSfin : S.Finite := hTfin.subset hST
  have h1 := Set.ncard_le_ncard hsub hTfin
  rw [Set.ncard_union_eq hdisj hSfin E.finite_toSet, Set.ncard_coe_finset] at h1
  exact h1

set_option maxHeartbeats 600000 in
lemma core_card_le_coreExactInt (n : ℕ) (hn2 : 2 ≤ n) (hn : n ≤ 3000) :
    (Rect1 n).ncard + (Rect2 n).ncard + (Rect3 n).ncard + (Rect4 n).ncard ≤ coreExactInt n := by
  set nI : ℤ := (n : ℤ)
  have heps := eps19_bound
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnR : (n : ℝ) ≤ 3000 := by exact_mod_cast hn
  have hn_eps : (n : ℝ) * ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) < 1 := by nlinarith only [hn0, hnR, heps.1, heps.2]
  have hn_eps_nn : 0 ≤ (n : ℝ) * ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) := mul_nonneg hn0 (le_of_lt heps.1)
  have hqC_pos : (0 : ℝ) < (qC : ℝ) := by norm_num [qC]
  have hqphi : (qC : ℝ) * φ = (qC : ℝ) + (pC : ℝ) + ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) := by
    linear_combination (qC : ℝ) * phi_sub_inv
  have hqinv2 : (qC : ℝ) * φ⁻¹ ^ 2 = (qC : ℝ) - (pC : ℝ) - ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) := by
    linear_combination (qC : ℝ) * phi_inv_sq
  have hqinv : (qC : ℝ) * φ⁻¹ = (pC : ℝ) + ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) := by ring
  -- Box 1: Rect1 + 3 explicit boundary points (-1,-1), (n-2, n-1), (n, n)
  set B1 := IntBox (-(qC + pC) - 2) (nI * (qC + pC) + 2) (-nI * pC - (qC - pC) - 2) (nI * (qC - pC) + pC + 2)
  have hB1 := intBox_ncard_eq_rectUpperInt (-(qC + pC) - 2) (nI * (qC + pC) + 2)
    (-nI * pC - (qC - pC) - 2) (nI * (qC - pC) + pC + 2)
  have hR1_sub : Rect1 n ⊆ B1 := by
    rintro ⟨c1, c0⟩ ⟨hU1, hU2, hV1, hV2⟩
    simp only [vLo, vHi] at hV1 hV2
    have hc0 : |c0| ≤ 9000 := c0_abs_le_of_rect n hn c1 c0 (by linarith only [hU1]) (by linarith only [hU2])
      (by linarith only [hV1, phi_inv_sq, phi_inv_pos, phi_inv_lt_one])
      (by nlinarith only [hV2, hn0, phi_inv_sq, phi_inv_pos, phi_inv_lt_one])
    have hUerr := abs_lt.mp (qU_err_lt_one c1 c0 hc0)
    have hVerr := abs_lt.mp (qV_err_lt_one c1 c0 hc0)
    push_cast at hUerr hVerr
    have hqU1 : (qC : ℝ) * (-φ) < (qC : ℝ) * U c1 c0 := mul_lt_mul_of_pos_left hU1 hqC_pos
    have hqU2 : (qC : ℝ) * U c1 c0 < (qC : ℝ) * ((n : ℝ) * φ) := mul_lt_mul_of_pos_left hU2 hqC_pos
    have hqV1 : (qC : ℝ) * (-(n : ℝ) * φ⁻¹ - φ⁻¹ ^ 2) < (qC : ℝ) * V c1 c0 := mul_lt_mul_of_pos_left hV1 hqC_pos
    have hqV2 : (qC : ℝ) * V c1 c0 < (qC : ℝ) * ((n : ℝ) * φ⁻¹ ^ 2 + φ⁻¹) := mul_lt_mul_of_pos_left hV2 hqC_pos
    have h1 : ((-(qC + pC) - 2 : ℤ) : ℝ) < ((qC * c1 + pC * c0 : ℤ) : ℝ) := by
      push_cast; linarith only [hqU1, hUerr.2, hqphi, heps.2]
    have h2 : ((qC * c1 + pC * c0 : ℤ) : ℝ) < ((nI * (qC + pC) + 2 : ℤ) : ℝ) := by
      have hm : (qC : ℝ) * ((n : ℝ) * φ) = (n : ℝ) * ((qC : ℝ) + (pC : ℝ)) + (n : ℝ) * ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) := by
        linear_combination (n : ℝ) * hqphi
      push_cast; simp only [nI]; push_cast; linarith only [hqU2, hUerr.1, hm, hn_eps]
    have h3 : ((-nI * pC - (qC - pC) - 2 : ℤ) : ℝ) < ((qC * c1 - (qC + pC) * c0 : ℤ) : ℝ) := by
      have hm : (qC : ℝ) * (-(n : ℝ) * φ⁻¹ - φ⁻¹ ^ 2) =
          -(n : ℝ) * (pC : ℝ) - ((qC : ℝ) - (pC : ℝ)) - (n : ℝ) * ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) + ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) := by
        linear_combination -(n : ℝ) * hqinv - hqinv2
      push_cast; simp only [nI]; push_cast; linarith only [hqV1, hVerr.2, hm, hn_eps, heps.1]
    have h4 : ((qC * c1 - (qC + pC) * c0 : ℤ) : ℝ) < ((nI * (qC - pC) + pC + 2 : ℤ) : ℝ) := by
      have hm : (qC : ℝ) * ((n : ℝ) * φ⁻¹ ^ 2 + φ⁻¹) =
          (n : ℝ) * ((qC : ℝ) - (pC : ℝ)) + (pC : ℝ) - (n : ℝ) * ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) + ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) := by
        linear_combination (n : ℝ) * hqinv2 + hqinv
      push_cast; simp only [nI]; push_cast; linarith only [hqV2, hVerr.1, hm, hn_eps_nn, heps.2]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4⟩
  have hR1_card : (Rect1 n).ncard + 3 ≤ B1.ncard := by
    set E1 : Finset (ℤ × ℤ) := {(-1, -1), (nI - 2, nI - 1), (nI, nI)}
    have hE1_card : E1.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [nI]; try omega
      · simp [nI]; try omega
    rw [← hE1_card]
    refine ncard_subset_diff_finset hB1.1 hR1_sub ?_ ?_
    · intro x hx
      simp only [E1, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;>
        (simp only [B1, IntBox, Set.mem_setOf_eq, pC, qC, nI]; omega)
    · intro x hx hxR
      simp only [E1, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · have hU : U (-1) (-1) = -φ := by unfold U; push_cast; linarith only [phi_sub_inv]
        linarith only [hxR.1, hU]
      · have hV : V (nI - 2) (nI - 1) = vLo n false false := by
          unfold V vLo; simp only [nI]; push_cast
          linear_combination -((n : ℝ) - 1) * phi_sub_inv + phi_inv_sq
        linarith only [hxR.2.2.1, hV]
      · have hU : U nI nI = (n : ℝ) * φ := by
          unfold U; simp only [nI]; push_cast; linear_combination (n : ℝ) * phi_sub_inv.symm
        linarith only [hxR.2.1, hU]
  -- Box 2: Rect2 + 2 explicit boundary points (-1, 0), (n-1, n)
  set B2 := IntBox (-qC - 2) (nI * (qC + pC) - qC + 2) (-nI * pC - qC - 2) ((nI - 1) * (qC - pC) + 2)
  have hB2 := intBox_ncard_eq_rectUpperInt (-qC - 2) (nI * (qC + pC) - qC + 2)
    (-nI * pC - qC - 2) ((nI - 1) * (qC - pC) + 2)
  have hR2_sub : Rect2 n ⊆ B2 := by
    rintro ⟨c1, c0⟩ ⟨hU1, hU2, hV1, hV2⟩
    simp only [vLo, vHi] at hV1 hV2
    have hc0 : |c0| ≤ 9000 := c0_abs_le_of_rect n hn c1 c0 (by linarith only [hU1, phi_gt_one]) (by linarith only [hU2])
      (by linarith only [hV1]) (by nlinarith only [hV2, hn0, phi_inv_sq, phi_inv_pos, phi_inv_lt_one])
    have hUerr := abs_lt.mp (qU_err_lt_one c1 c0 hc0)
    have hVerr := abs_lt.mp (qV_err_lt_one c1 c0 hc0)
    push_cast at hUerr hVerr
    have hqU1 : (qC : ℝ) * (-1) < (qC : ℝ) * U c1 c0 := mul_lt_mul_of_pos_left hU1 hqC_pos
    have hqU2 : (qC : ℝ) * U c1 c0 < (qC : ℝ) * ((n : ℝ) * φ - 1) := mul_lt_mul_of_pos_left hU2 hqC_pos
    have hqV1 : (qC : ℝ) * (-(n : ℝ) * φ⁻¹ - 1) < (qC : ℝ) * V c1 c0 := mul_lt_mul_of_pos_left hV1 hqC_pos
    have hqV2 : (qC : ℝ) * V c1 c0 < (qC : ℝ) * ((n : ℝ) * φ⁻¹ ^ 2 - φ⁻¹ ^ 2) := mul_lt_mul_of_pos_left hV2 hqC_pos
    have h1 : ((-qC - 2 : ℤ) : ℝ) < ((qC * c1 + pC * c0 : ℤ) : ℝ) := by
      push_cast; linarith only [hqU1, hUerr.2]
    have h2 : ((qC * c1 + pC * c0 : ℤ) : ℝ) < ((nI * (qC + pC) - qC + 2 : ℤ) : ℝ) := by
      have hm : (qC : ℝ) * ((n : ℝ) * φ - 1) = (n : ℝ) * ((qC : ℝ) + (pC : ℝ)) - (qC : ℝ) + (n : ℝ) * ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) := by
        linear_combination (n : ℝ) * hqphi
      push_cast; simp only [nI]; push_cast; linarith only [hqU2, hUerr.1, hm, hn_eps]
    have h3 : ((-nI * pC - qC - 2 : ℤ) : ℝ) < ((qC * c1 - (qC + pC) * c0 : ℤ) : ℝ) := by
      have hm : (qC : ℝ) * (-(n : ℝ) * φ⁻¹ - 1) = -(n : ℝ) * (pC : ℝ) - (qC : ℝ) - (n : ℝ) * ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) := by
        linear_combination -(n : ℝ) * hqinv
      push_cast; simp only [nI]; push_cast; linarith only [hqV1, hVerr.2, hm, hn_eps]
    have h4 : ((qC * c1 - (qC + pC) * c0 : ℤ) : ℝ) < (((nI - 1) * (qC - pC) + 2 : ℤ) : ℝ) := by
      have hm : (qC : ℝ) * ((n : ℝ) * φ⁻¹ ^ 2 - φ⁻¹ ^ 2) =
          ((n : ℝ) - 1) * ((qC : ℝ) - (pC : ℝ)) - (n : ℝ) * ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) + ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) := by
        linear_combination ((n : ℝ) - 1) * hqinv2
      push_cast; simp only [nI]; push_cast; linarith only [hqV2, hVerr.1, hm, hn_eps_nn, heps.2]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4⟩
  have hR2_card : (Rect2 n).ncard + 2 ≤ B2.ncard := by
    set E2 : Finset (ℤ × ℤ) := {(-1, 0), (nI - 1, nI)}
    have hE2_card : E2.card = 2 := by
      rw [Finset.card_insert_of_notMem, Finset.card_singleton]; simp [nI]; try omega
    rw [← hE2_card]
    refine ncard_subset_diff_finset hB2.1 hR2_sub ?_ ?_
    · intro x hx
      simp only [E2, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> (simp only [B2, IntBox, Set.mem_setOf_eq, pC, qC, nI]; omega)
    · intro x hx hxR
      simp only [E2, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · have hU : U (-1) 0 = -1 := by unfold U; simp
        linarith only [hxR.1, hU]
      · have hU : U (nI - 1) nI = (n : ℝ) * φ - 1 := by
          unfold U; simp only [nI]; push_cast; linear_combination (n : ℝ) * phi_sub_inv.symm
        linarith only [hxR.2.1, hU]
  -- Box 3: Rect3 + 2 explicit boundary points (n-1, -1), (n, 0)
  set B3 := IntBox (-(qC + pC) - 2) (nI * qC + 2) (nI * (qC - pC) + pC - 2) (nI * qC + pC + 2)
  have hB3 := intBox_ncard_eq_rectUpperInt (-(qC + pC) - 2) (nI * qC + 2)
    (nI * (qC - pC) + pC - 2) (nI * qC + pC + 2)
  have hR3_sub : Rect3 n ⊆ B3 := by
    rintro ⟨c1, c0⟩ ⟨hU1, hU2, hV1, hV2⟩
    simp only [vHi] at hV1 hV2
    have hc0 : |c0| ≤ 9000 := c0_abs_le_of_rect n hn c1 c0 (by linarith only [hU1])
      (by nlinarith only [hU2, hn0, phi_gt_one])
      (by nlinarith only [hV1, hn0, phi_inv_pos, sq_nonneg φ⁻¹])
      (by linarith only [hV2])
    have hUerr := abs_lt.mp (qU_err_lt_one c1 c0 hc0)
    have hVerr := abs_lt.mp (qV_err_lt_one c1 c0 hc0)
    push_cast at hUerr hVerr
    have hqU1 : (qC : ℝ) * (-φ) < (qC : ℝ) * U c1 c0 := mul_lt_mul_of_pos_left hU1 hqC_pos
    have hqU2 : (qC : ℝ) * U c1 c0 < (qC : ℝ) * (n : ℝ) := mul_lt_mul_of_pos_left hU2 hqC_pos
    have hqV1 : (qC : ℝ) * ((n : ℝ) * φ⁻¹ ^ 2 + φ⁻¹) ≤ (qC : ℝ) * V c1 c0 :=
      mul_le_mul_of_nonneg_left hV1 (le_of_lt hqC_pos)
    have hqV2 : (qC : ℝ) * V c1 c0 < (qC : ℝ) * ((n : ℝ) + φ⁻¹) := mul_lt_mul_of_pos_left hV2 hqC_pos
    have h1 : ((-(qC + pC) - 2 : ℤ) : ℝ) < ((qC * c1 + pC * c0 : ℤ) : ℝ) := by
      push_cast; linarith only [hqU1, hUerr.2, hqphi, heps.2]
    have h2 : ((qC * c1 + pC * c0 : ℤ) : ℝ) < ((nI * qC + 2 : ℤ) : ℝ) := by
      push_cast; simp only [nI]; push_cast; linarith only [hqU2, hUerr.1]
    have h3 : ((nI * (qC - pC) + pC - 2 : ℤ) : ℝ) < ((qC * c1 - (qC + pC) * c0 : ℤ) : ℝ) := by
      have hm : (qC : ℝ) * ((n : ℝ) * φ⁻¹ ^ 2 + φ⁻¹) =
          (n : ℝ) * ((qC : ℝ) - (pC : ℝ)) + (pC : ℝ) - (n : ℝ) * ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) + ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) := by
        linear_combination (n : ℝ) * hqinv2 + hqinv
      push_cast; simp only [nI]; push_cast; linarith only [hqV1, hVerr.2, hm, hn_eps, heps.1]
    have h4 : ((qC * c1 - (qC + pC) * c0 : ℤ) : ℝ) < ((nI * qC + pC + 2 : ℤ) : ℝ) := by
      have hm : (qC : ℝ) * ((n : ℝ) + φ⁻¹) = (n : ℝ) * (qC : ℝ) + (pC : ℝ) + ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) := by
        linear_combination hqinv
      push_cast; simp only [nI]; push_cast; linarith only [hqV2, hVerr.1, hm, heps.2]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4⟩
  have hR3_card : (Rect3 n).ncard + 2 ≤ B3.ncard := by
    set E3 : Finset (ℤ × ℤ) := {(nI - 1, -1), (nI, 0)}
    have hE3_card : E3.card = 2 := by
      rw [Finset.card_insert_of_notMem, Finset.card_singleton]; simp
    rw [← hE3_card]
    refine ncard_subset_diff_finset hB3.1 hR3_sub ?_ ?_
    · intro x hx
      simp only [E3, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> (simp only [B3, IntBox, Set.mem_setOf_eq, pC, qC, nI]; omega)
    · intro x hx hxR
      simp only [E3, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · have hV : V (nI - 1) (-1) = vHi n true false := by
          unfold V vHi; simp only [nI]; push_cast; linarith only [phi_sub_inv]
        linarith only [hxR.2.2.2, hV]
      · have hU : U nI 0 = (n : ℝ) := by unfold U; simp [nI]
        linarith only [hxR.2.1, hU]
  -- Box 4: Rect4 + 2 explicit boundary points (n-2, -1), (n-1, 0)
  set B4 := IntBox (-qC - 2) ((nI - 1) * qC + 2) ((nI - 1) * (qC - pC) - 2) (nI * qC - (qC - pC) + 2)
  have hB4 := intBox_ncard_eq_rectUpperInt (-qC - 2) ((nI - 1) * qC + 2)
    ((nI - 1) * (qC - pC) - 2) (nI * qC - (qC - pC) + 2)
  have hR4_sub : Rect4 n ⊆ B4 := by
    rintro ⟨c1, c0⟩ ⟨hU1, hU2, hV1, hV2⟩
    simp only [vHi] at hV1 hV2
    have hc0 : |c0| ≤ 9000 := c0_abs_le_of_rect n hn c1 c0 (by linarith only [hU1, phi_gt_one])
      (by nlinarith only [hU2, hn0, phi_gt_one])
      (by nlinarith only [hV1, hn0, phi_inv_sq, phi_inv_pos, phi_inv_lt_one])
      (by linarith only [hV2, phi_inv_pos, sq_nonneg φ⁻¹])
    have hUerr := abs_lt.mp (qU_err_lt_one c1 c0 hc0)
    have hVerr := abs_lt.mp (qV_err_lt_one c1 c0 hc0)
    push_cast at hUerr hVerr
    have hqU1 : (qC : ℝ) * (-1) < (qC : ℝ) * U c1 c0 := mul_lt_mul_of_pos_left hU1 hqC_pos
    have hqU2 : (qC : ℝ) * U c1 c0 < (qC : ℝ) * ((n : ℝ) - 1) := mul_lt_mul_of_pos_left hU2 hqC_pos
    have hqV1 : (qC : ℝ) * ((n : ℝ) * φ⁻¹ ^ 2 - φ⁻¹ ^ 2) ≤ (qC : ℝ) * V c1 c0 :=
      mul_le_mul_of_nonneg_left hV1 (le_of_lt hqC_pos)
    have hqV2 : (qC : ℝ) * V c1 c0 < (qC : ℝ) * ((n : ℝ) - φ⁻¹ ^ 2) := mul_lt_mul_of_pos_left hV2 hqC_pos
    have h1 : ((-qC - 2 : ℤ) : ℝ) < ((qC * c1 + pC * c0 : ℤ) : ℝ) := by
      push_cast; linarith only [hqU1, hUerr.2]
    have h2 : ((qC * c1 + pC * c0 : ℤ) : ℝ) < (((nI - 1) * qC + 2 : ℤ) : ℝ) := by
      push_cast; simp only [nI]; push_cast; linarith only [hqU2, hUerr.1]
    have h3 : (((nI - 1) * (qC - pC) - 2 : ℤ) : ℝ) < ((qC * c1 - (qC + pC) * c0 : ℤ) : ℝ) := by
      have hm : (qC : ℝ) * ((n : ℝ) * φ⁻¹ ^ 2 - φ⁻¹ ^ 2) =
          ((n : ℝ) - 1) * ((qC : ℝ) - (pC : ℝ)) - (n : ℝ) * ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) + ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) := by
        linear_combination ((n : ℝ) - 1) * hqinv2
      push_cast; simp only [nI]; push_cast; linarith only [hqV1, hVerr.2, hm, hn_eps, heps.1]
    have h4 : ((qC * c1 - (qC + pC) * c0 : ℤ) : ℝ) < ((nI * qC - (qC - pC) + 2 : ℤ) : ℝ) := by
      have hm : (qC : ℝ) * ((n : ℝ) - φ⁻¹ ^ 2) = (n : ℝ) * (qC : ℝ) - ((qC : ℝ) - (pC : ℝ)) + ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) := by
        linear_combination -hqinv2
      push_cast; simp only [nI]; push_cast; linarith only [hqV2, hVerr.1, hm, heps.2]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4⟩
  have hR4_card : (Rect4 n).ncard + 2 ≤ B4.ncard := by
    set E4 : Finset (ℤ × ℤ) := {(nI - 2, -1), (nI - 1, 0)}
    have hE4_card : E4.card = 2 := by
      rw [Finset.card_insert_of_notMem, Finset.card_singleton]; simp
    rw [← hE4_card]
    refine ncard_subset_diff_finset hB4.1 hR4_sub ?_ ?_
    · intro x hx
      simp only [E4, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> (simp only [B4, IntBox, Set.mem_setOf_eq, pC, qC, nI]; omega)
    · intro x hx hxR
      simp only [E4, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · have hV : V (nI - 2) (-1) = vHi n true true := by
          unfold V vHi; simp only [nI]; push_cast; linarith only [phi_sub_inv, phi_inv_sq]
        linarith only [hxR.2.2.2, hV]
      · have hU : U (nI - 1) 0 = (n : ℝ) - 1 := by unfold U; simp [nI]
        linarith only [hxR.2.1, hU]
  have hc1 : (Rect1 n).ncard + 3 ≤
      rectUpperInt (-(qC + pC) - 2) (nI * (qC + pC) + 2) (-nI * pC - (qC - pC) - 2) (nI * (qC - pC) + pC + 2) := by
    rwa [← hB1.2]
  have hc2 : (Rect2 n).ncard + 2 ≤
      rectUpperInt (-qC - 2) (nI * (qC + pC) - qC + 2) (-nI * pC - qC - 2) ((nI - 1) * (qC - pC) + 2) := by
    rwa [← hB2.2]
  have hc3 : (Rect3 n).ncard + 2 ≤
      rectUpperInt (-(qC + pC) - 2) (nI * qC + 2) (nI * (qC - pC) + pC - 2) (nI * qC + pC + 2) := by
    rwa [← hB3.2]
  have hc4 : (Rect4 n).ncard + 2 ≤
      rectUpperInt (-qC - 2) ((nI - 1) * qC + 2) ((nI - 1) * (qC - pC) - 2) (nI * qC - (qC - pC) + 2) := by
    rwa [← hB4.2]
  unfold coreExactInt
  dsimp only [nI] at hc1 hc2 hc3 hc4 ⊢
  omega

lemma corner2_card_le_int (n : ℕ) (hn : n ≤ 3000) : (Corner2 n).ncard ≤ corner2Int n := by
  unfold corner2Int
  dsimp only
  refine le_min (corner2_card_le n).2 ?_
  set nI : ℤ := (n : ℤ)
  set B := IntBox ((nI - 1) * qC - 2) (nI * qC + 2) (nI * (qC - pC) - qC - 2) ((nI - 1) * (qC - pC) + 2)
  have hB := intBox_ncard_eq_rectUpperInt ((nI - 1) * qC - 2) (nI * qC + 2)
    (nI * (qC - pC) - qC - 2) ((nI - 1) * (qC - pC) + 2)
  rw [← hB.2]
  refine Set.ncard_le_ncard ?_ hB.1
  rintro ⟨c1, c0⟩ ⟨hU1, hU2, hV1, hV2⟩
  simp only [vLo] at hV1 hV2
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hc0 : |c0| ≤ 9000 := c0_abs_le_of_rect n hn c1 c0
    (by linarith only [hU1, hn0, phi_gt_one])
    (by nlinarith only [hU2, hn0, phi_gt_one])
    (by nlinarith only [hV1, hn0, phi_inv_pos, sq_nonneg φ⁻¹])
    (by nlinarith only [hV2, hn0, phi_inv_sq, phi_inv_pos, phi_inv_lt_one])
  have hUerr := abs_lt.mp (qU_err_lt_one c1 c0 hc0)
  have hVerr := abs_lt.mp (qV_err_lt_one c1 c0 hc0)
  push_cast at hUerr hVerr
  have heps := eps19_bound
  have hnR : (n : ℝ) ≤ 3000 := by exact_mod_cast hn
  have hn_eps : (n : ℝ) * ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) < 1 := by nlinarith only [hn0, hnR, heps.1, heps.2]
  have hn_eps_nn : 0 ≤ (n : ℝ) * ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) := mul_nonneg hn0 (le_of_lt heps.1)
  have hqC_pos : (0 : ℝ) < (qC : ℝ) := by norm_num [qC]
  have hqinv2 : (qC : ℝ) * φ⁻¹ ^ 2 = (qC : ℝ) - (pC : ℝ) - ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) := by
    linear_combination (qC : ℝ) * phi_inv_sq
  have hqU1 : (qC : ℝ) * ((n : ℝ) - 1) ≤ (qC : ℝ) * U c1 c0 :=
    mul_le_mul_of_nonneg_left hU1 (le_of_lt hqC_pos)
  have hqU2 : (qC : ℝ) * U c1 c0 < (qC : ℝ) * (n : ℝ) := mul_lt_mul_of_pos_left hU2 hqC_pos
  have hqV1 : (qC : ℝ) * ((n : ℝ) * φ⁻¹ ^ 2 - 1) < (qC : ℝ) * V c1 c0 := mul_lt_mul_of_pos_left hV1 hqC_pos
  have hqV2 : (qC : ℝ) * V c1 c0 ≤ (qC : ℝ) * ((n : ℝ) * φ⁻¹ ^ 2 - φ⁻¹ ^ 2) :=
    mul_le_mul_of_nonneg_left hV2 (le_of_lt hqC_pos)
  have h1 : (((nI - 1) * qC - 2 : ℤ) : ℝ) < ((qC * c1 + pC * c0 : ℤ) : ℝ) := by
    push_cast; simp only [nI]; push_cast; linarith only [hqU1, hUerr.2]
  have h2 : ((qC * c1 + pC * c0 : ℤ) : ℝ) < ((nI * qC + 2 : ℤ) : ℝ) := by
    push_cast; simp only [nI]; push_cast; linarith only [hqU2, hUerr.1]
  have h3 : ((nI * (qC - pC) - qC - 2 : ℤ) : ℝ) < ((qC * c1 - (qC + pC) * c0 : ℤ) : ℝ) := by
    have hm : (qC : ℝ) * ((n : ℝ) * φ⁻¹ ^ 2 - 1) =
        (n : ℝ) * ((qC : ℝ) - (pC : ℝ)) - (qC : ℝ) - (n : ℝ) * ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) := by
      linear_combination (n : ℝ) * hqinv2
    push_cast; simp only [nI]; push_cast; linarith only [hqV1, hVerr.2, hm, hn_eps]
  have h4 : ((qC * c1 - (qC + pC) * c0 : ℤ) : ℝ) < (((nI - 1) * (qC - pC) + 2 : ℤ) : ℝ) := by
    have hm : (qC : ℝ) * ((n : ℝ) * φ⁻¹ ^ 2 - φ⁻¹ ^ 2) =
        ((n : ℝ) - 1) * ((qC : ℝ) - (pC : ℝ)) - (n : ℝ) * ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) + ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) := by
      linear_combination ((n : ℝ) - 1) * hqinv2
    push_cast; simp only [nI]; push_cast; linarith only [hqV2, hVerr.1, hm, hn_eps_nn, heps.2]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4⟩

/-! ### Stage 4B: Tight and exact integer ExcSet bounds -/

noncomputable def excVLo (n : ℕ) (bp b : Bool) : ℝ :=
  φ⁻¹ * ((n : ℝ) - (b.toNat : ℝ) - vHi n false bp)

noncomputable def excVHi (n : ℕ) (bp b : Bool) : ℝ :=
  φ⁻¹ * ((n : ℝ) - (b.toNat : ℝ) - vLo n true bp)

lemma excV_width_le (n : ℕ) (bp b : Bool) : excVHi n bp b - excVLo n bp b ≤ φ⁻¹ := by
  unfold excVHi excVLo vLo vHi
  cases bp
  · have hrew : φ⁻¹ * ((n : ℝ) - (b.toNat : ℝ) - ((n : ℝ) * φ⁻¹ ^ 2 - φ⁻¹ ^ 2)) -
        φ⁻¹ * ((n : ℝ) - (b.toNat : ℝ) - ((n : ℝ) * φ⁻¹ ^ 2 + φ⁻¹)) = φ⁻¹ * (φ⁻¹ + φ⁻¹ ^ 2) := by ring
    rw [hrew]; have hsq := phi_inv_sq; nlinarith only [hsq, phi_inv_pos]
  · have hrew : φ⁻¹ * ((n : ℝ) - (b.toNat : ℝ) - ((n : ℝ) * φ⁻¹ ^ 2 - 1)) -
        φ⁻¹ * ((n : ℝ) - (b.toNat : ℝ) - ((n : ℝ) * φ⁻¹ ^ 2 - φ⁻¹ ^ 2)) = φ⁻¹ * (1 - φ⁻¹ ^ 2) := by ring
    rw [hrew]; have hsq := phi_inv_sq; nlinarith only [hsq, phi_inv_pos, phi_inv_lt_one]

lemma phi_inv_mul_one_sub_sq : φ⁻¹ * (1 - φ⁻¹ ^ 2) = φ⁻¹ ^ 2 := by
  have hsq := phi_inv_sq
  calc φ⁻¹ * (1 - φ⁻¹ ^ 2) = φ⁻¹ * (1 - (1 - φ⁻¹)) := by rw [hsq]
    _ = φ⁻¹ ^ 2 := by ring

lemma excVLo_exact (n : ℕ) (bp b : Bool) (hnb : ¬ (bp = true ∧ b = true)) :
    excVLo n bp b =
      if !bp && !b then (n : ℝ) * φ⁻¹ ^ 2 - φ⁻¹ ^ 2
      else if !bp && b then (n : ℝ) * φ⁻¹ ^ 2 - 1
      else (n : ℝ) * φ⁻¹ ^ 2 + φ⁻¹ ^ 3 := by
  unfold excVLo vHi
  have h1 := phi_inv_mul_one_sub_sq
  have hsq := phi_inv_sq
  cases bp <;> cases b
  · simp only [Bool.toNat_false, Nat.cast_zero, sub_zero, Bool.not_false, Bool.and_self, ↓reduceIte]
    linear_combination (n : ℝ) * h1
  · simp only [Bool.toNat_true, Nat.cast_one, Bool.not_false, Bool.not_true, Bool.and_false,
      Bool.and_self, Bool.false_eq_true, ↓reduceIte]
    linear_combination (n : ℝ) * h1 - hsq
  · simp only [Bool.toNat_false, Nat.cast_zero, sub_zero, Bool.not_true, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    linear_combination (n : ℝ) * h1
  · exact False.elim (hnb ⟨rfl, rfl⟩)

lemma excVHi_exact (n : ℕ) (bp b : Bool) (hnb : ¬ (bp = true ∧ b = true)) :
    excVHi n bp b =
      if !bp && !b then (n : ℝ) * φ⁻¹ ^ 2 + φ⁻¹ ^ 3
      else if !bp && b then (n : ℝ) * φ⁻¹ ^ 2 - φ⁻¹ ^ 2
      else (n : ℝ) * φ⁻¹ ^ 2 + φ⁻¹ := by
  unfold excVHi vLo
  have h1 := phi_inv_mul_one_sub_sq
  have hsq := phi_inv_sq
  cases bp <;> cases b
  · simp only [Bool.toNat_false, Nat.cast_zero, sub_zero, Bool.not_false, Bool.and_self, ↓reduceIte]
    linear_combination (n : ℝ) * h1
  · simp only [Bool.toNat_true, Nat.cast_one, Bool.not_false, Bool.not_true, Bool.and_false,
      Bool.and_self, Bool.false_eq_true, ↓reduceIte]
    linear_combination (n : ℝ) * h1 + φ⁻¹ * hsq
  · simp only [Bool.toNat_false, Nat.cast_zero, sub_zero, Bool.not_true, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    linear_combination (n : ℝ) * h1
  · exact False.elim (hnb ⟨rfl, rfl⟩)

lemma excVLo_ge_gen (n : ℕ) (bp b : Bool) (hnb : ¬ (bp = true ∧ b = true)) :
    (n : ℝ) * φ⁻¹ ^ 2 - 1 ≤ excVLo n bp b := by
  rw [excVLo_exact n bp b hnb]
  have hp := phi_inv_pos
  have hlt := phi_inv_lt_one
  have hsq := phi_inv_sq
  split_ifs <;> nlinarith only [hp, hlt, hsq]

lemma excVHi_le_gen (n : ℕ) (bp b : Bool) (hnb : ¬ (bp = true ∧ b = true)) :
    excVHi n bp b ≤ (n : ℝ) * φ⁻¹ ^ 2 + φ⁻¹ := by
  rw [excVHi_exact n bp b hnb]
  have hp := phi_inv_pos
  have hlt := phi_inv_lt_one
  have hsq := phi_inv_sq
  split_ifs <;> nlinarith only [hp, hlt, hsq]

lemma cassini1_int (k : ℕ) :
    (Nat.fib (k + 1) : ℤ) ^ 2 - (Nat.fib k : ℤ) * (Nat.fib (k + 2) : ℤ) = (-1 : ℤ) ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hf : (Nat.fib (k + 3) : ℤ) = (Nat.fib (k + 2) : ℤ) + (Nat.fib (k + 1) : ℤ) := by
      have : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
      omega
    have hf2 : (Nat.fib (k + 2) : ℤ) = (Nat.fib (k + 1) : ℤ) + (Nat.fib k : ℤ) := by
      have : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
      omega
    rw [pow_succ]
    have hidx1 : k + 1 + 1 = k + 2 := rfl
    have hidx2 : k + 1 + 2 = k + 3 := rfl
    rw [hidx1, hidx2]
    linear_combination -ih + (Nat.fib (k + 2) : ℤ) * hf2 - (Nat.fib (k + 1) : ℤ) * hf

def ExcABox (n : ℕ) : Set (ℤ × ℤ) :=
  {p | (n : ℝ) - φ < U p.1 p.2 ∧ U p.1 p.2 < (n : ℝ) ∧
       vLo n true false < V p.1 p.2 ∧ V p.1 p.2 < vHi n false false}

lemma excABox_card_le_four (n : ℕ) : (ExcABox n).Finite ∧ (ExcABox n).ncard ≤ 4 := by
  have hbox := box_int_card_le ((n : ℝ) - φ) φ (vLo n true false) 1
    (le_of_lt phi_pos) (by norm_num) 2 2
    (by rw [div_lt_iff₀ sqrt5_pos]; push_cast; nlinarith only [phi_lt_162, sqrt5_gt_two])
    (by norm_num)
  have hsub : ExcABox n ⊆ {p : ℤ × ℤ | (n : ℝ) - φ < U p.1 p.2 ∧ U p.1 p.2 < (n : ℝ) - φ + φ ∧
      vLo n true false < V p.1 p.2 ∧ V p.1 p.2 < vLo n true false + 1} := by
    rintro ⟨c1, c0⟩ ⟨h1, h2, h3, h4⟩
    refine ⟨h1, by linarith only [h2], h3, ?_⟩
    simp only [vLo, vHi] at h4 ⊢
    linarith only [h4, phi_inv_sq]
  exact ⟨hbox.1.subset hsub, (Set.ncard_le_ncard hsub hbox.1).trans hbox.2⟩

lemma excABox_card_le_int (n : ℕ) (hn : n ≤ 3000) : (ExcABox n).ncard ≤ excCaseAInt n := by
  unfold excCaseAInt
  dsimp only
  set nI : ℤ := (n : ℤ)
  set B := IntBox (nI * qC - (qC + pC) - 2) (nI * qC + 2) ((nI - 1) * (qC - pC) - 2) (nI * (qC - pC) + pC + 2)
  have hB := intBox_ncard_eq_rectUpperInt (nI * qC - (qC + pC) - 2) (nI * qC + 2)
    ((nI - 1) * (qC - pC) - 2) (nI * (qC - pC) + pC + 2)
  rw [← hB.2]
  refine Set.ncard_le_ncard ?_ hB.1
  rintro ⟨c1, c0⟩ ⟨hU1, hU2, hV1, hV2⟩
  simp only [vLo, vHi] at hV1 hV2
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hc0 : |c0| ≤ 9000 := c0_abs_le_of_rect n hn c1 c0
    (by linarith only [hU1, hn0])
    (by nlinarith only [hU2, hn0, phi_gt_one])
    (by nlinarith only [hV1, hn0, phi_inv_sq, phi_inv_pos, phi_inv_lt_one])
    (by nlinarith only [hV2, hn0, phi_inv_sq, phi_inv_pos, phi_inv_lt_one])
  have hUerr := abs_lt.mp (qU_err_lt_one c1 c0 hc0)
  have hVerr := abs_lt.mp (qV_err_lt_one c1 c0 hc0)
  push_cast at hUerr hVerr
  have heps := eps19_bound
  have hnR : (n : ℝ) ≤ 3000 := by exact_mod_cast hn
  have hn_eps : (n : ℝ) * ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) < 1 := by nlinarith only [hn0, hnR, heps.1, heps.2]
  have hn_eps_nn : 0 ≤ (n : ℝ) * ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) := mul_nonneg hn0 (le_of_lt heps.1)
  have hqC_pos : (0 : ℝ) < (qC : ℝ) := by norm_num [qC]
  have hqphi : (qC : ℝ) * φ = (qC : ℝ) + (pC : ℝ) + ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) := by
    linear_combination (qC : ℝ) * phi_sub_inv
  have hqinv2 : (qC : ℝ) * φ⁻¹ ^ 2 = (qC : ℝ) - (pC : ℝ) - ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) := by
    linear_combination (qC : ℝ) * phi_inv_sq
  have hqinv : (qC : ℝ) * φ⁻¹ = (pC : ℝ) + ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) := by ring
  have hqU1 : (qC : ℝ) * ((n : ℝ) - φ) < (qC : ℝ) * U c1 c0 := mul_lt_mul_of_pos_left hU1 hqC_pos
  have hqU2 : (qC : ℝ) * U c1 c0 < (qC : ℝ) * (n : ℝ) := mul_lt_mul_of_pos_left hU2 hqC_pos
  have hqV1 : (qC : ℝ) * ((n : ℝ) * φ⁻¹ ^ 2 - φ⁻¹ ^ 2) < (qC : ℝ) * V c1 c0 := mul_lt_mul_of_pos_left hV1 hqC_pos
  have hqV2 : (qC : ℝ) * V c1 c0 < (qC : ℝ) * ((n : ℝ) * φ⁻¹ ^ 2 + φ⁻¹) := mul_lt_mul_of_pos_left hV2 hqC_pos
  have h1 : ((nI * qC - (qC + pC) - 2 : ℤ) : ℝ) < ((qC * c1 + pC * c0 : ℤ) : ℝ) := by
    have hm : (qC : ℝ) * ((n : ℝ) - φ) = (n : ℝ) * (qC : ℝ) - ((qC : ℝ) + (pC : ℝ)) - ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) := by
      linear_combination -hqphi
    push_cast; simp only [nI]; push_cast; linarith only [hqU1, hUerr.2, hm, heps.2]
  have h2 : ((qC * c1 + pC * c0 : ℤ) : ℝ) < ((nI * qC + 2 : ℤ) : ℝ) := by
    push_cast; simp only [nI]; push_cast; linarith only [hqU2, hUerr.1]
  have h3 : (((nI - 1) * (qC - pC) - 2 : ℤ) : ℝ) < ((qC * c1 - (qC + pC) * c0 : ℤ) : ℝ) := by
    have hm : (qC : ℝ) * ((n : ℝ) * φ⁻¹ ^ 2 - φ⁻¹ ^ 2) =
        ((n : ℝ) - 1) * ((qC : ℝ) - (pC : ℝ)) - (n : ℝ) * ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) + ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) := by
      linear_combination ((n : ℝ) - 1) * hqinv2
    push_cast; simp only [nI]; push_cast; linarith only [hqV1, hVerr.2, hm, hn_eps, heps.1]
  have h4 : ((qC * c1 - (qC + pC) * c0 : ℤ) : ℝ) < ((nI * (qC - pC) + pC + 2 : ℤ) : ℝ) := by
    have hm : (qC : ℝ) * ((n : ℝ) * φ⁻¹ ^ 2 + φ⁻¹) =
        (n : ℝ) * ((qC : ℝ) - (pC : ℝ)) + (pC : ℝ) - (n : ℝ) * ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) + ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) := by
      linear_combination (n : ℝ) * hqinv2 + hqinv
    push_cast; simp only [nI]; push_cast; linarith only [hqV2, hVerr.1, hm, hn_eps_nn, heps.2]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4⟩

def ExcBSlice (n : ℕ) (bp b : Bool) (j : ℕ) : Set (ℤ × ℤ) :=
  {p | excVLo n bp b < V p.1 p.2 ∧ V p.1 p.2 < excVHi n bp b ∧
       U p.1 p.2 ≤ uLo b ∧
       ∃ K : ℕ, K < Nat.fib (2 * j + 2 - b.toNat) ∧
         (Nat.fib (2 * j + 1) : ℤ) * p.1 + (Nat.fib (2 * j) : ℤ) * p.2 = -(K : ℤ) ∧
         (j = 0 → p.1 = 0)}

lemma excBSlice_card_le_one (n : ℕ) (bp b : Bool) (j : ℕ) :
    (ExcBSlice n bp b j).Finite ∧ (ExcBSlice n bp b j).ncard ≤ 1 := by
  refine set_card_le_of_gap (ExcBSlice n bp b j) (fun p => V p.1 p.2)
    (excVLo n bp b) φ⁻¹ φ⁻¹ 1 phi_inv_pos (by ring_nf; linarith) ?_ ?_
  · rintro ⟨c1, c0⟩ ⟨h1, h2, _⟩
    exact ⟨h1, by linarith only [h2, excV_width_le n bp b]⟩
  · rintro ⟨c1, c0⟩ ⟨_, _, _, K1, hK1, heq1, hj0_1⟩ ⟨c1', c0'⟩ ⟨_, _, _, K2, hK2, heq2, hj0_2⟩ hne
    cases j with
    | zero =>
      have hc1 : c1 = 0 := hj0_1 rfl
      have hc1' : c1' = 0 := hj0_2 rfl
      subst hc1; subst hc1'
      have hc0ne : c0 ≠ c0' := fun h => hne (by subst h; rfl)
      have hdiff : (1 : ℝ) ≤ |(c0 : ℝ) - (c0' : ℝ)| := by
        have : (1 : ℤ) ≤ |c0 - c0'| := Int.one_le_abs (sub_ne_zero.mpr hc0ne)
        exact_mod_cast this
      have hV : |V 0 c0 - V 0 c0'| = φ * |(c0 : ℝ) - (c0' : ℝ)| := by
        unfold V; simp only [Int.cast_zero, zero_sub, sub_neg_eq_add]
        have : -(φ * (c0 : ℝ)) + φ * (c0' : ℝ) = -φ * ((c0 : ℝ) - (c0' : ℝ)) := by ring
        rw [this, abs_mul, abs_neg, abs_of_pos phi_pos]
      rw [hV]; nlinarith only [hdiff, phi_gt_one, phi_inv_lt_one]
    | succ j' =>
      set m := 2 * (j' + 1)
      have hm_ge2 : 2 ≤ m := by omega
      have hK1_lt : K1 < Nat.fib (m + 2) := lt_of_lt_of_le hK1 (Nat.fib_mono (by cases b <;> simp [m] <;> omega))
      have hK2_lt : K2 < Nat.fib (m + 2) := lt_of_lt_of_le hK2 (Nat.fib_mono (by cases b <;> simp [m] <;> omega))
      have hcas_prev := cassini1_int (m - 1)
      have hm_sub : m - 1 + 1 = m := by omega
      have hm_sub2 : m - 1 + 2 = m + 1 := by omega
      rw [hm_sub, hm_sub2] at hcas_prev
      have hsign : (-1 : ℤ) ^ (m - 1) = -1 := by
        have : m - 1 = 2 * j' + 1 := by omega
        rw [this]; simp [pow_add, pow_mul]
      rw [hsign] at hcas_prev
      have hV_eq : ∀ (x1 x0 : ℤ),
          let Kz := -((Nat.fib (m + 1) : ℤ) * x1 + (Nat.fib m : ℤ) * x0)
          let Lz := -((Nat.fib m : ℤ) * x1 + (Nat.fib (m - 1) : ℤ) * x0)
          V x1 x0 = φ ^ m * (φ * (Lz : ℝ) - (Kz : ℝ)) := by
        intro x1 x0 Kz Lz
        have hfb1 := binet_comb m x1 x0
        have hfb2 := binet_comb (m - 1) x1 x0
        rw [hm_sub] at hfb2
        push_cast at hfb1 hfb2
        have hKZ : (Kz : ℝ) = -(U x1 x0 * φ ^ (m + 1) - V x1 x0 * ψ ^ (m + 1)) / Real.sqrt 5 := by
          dsimp only [Kz]; push_cast; rw [neg_div]; linarith only [hfb1]
        have hLZ : (Lz : ℝ) = -(U x1 x0 * φ ^ m - V x1 x0 * ψ ^ m) / Real.sqrt 5 := by
          dsimp only [Lz]; push_cast; rw [neg_div]; linarith only [hfb2]
        have hcomb : φ * (Lz : ℝ) - (Kz : ℝ) = V x1 x0 * ψ ^ m := by
          rw [hLZ, hKZ]
          have hpow1 : φ * φ ^ m = φ ^ (m + 1) := by rw [pow_succ]; ring
          have hpow2 : φ * ψ ^ m - ψ ^ (m + 1) = Real.sqrt 5 * ψ ^ m := by
            have h1 : ψ ^ (m + 1) = ψ ^ m * ψ := pow_succ ψ m
            have h2 : φ - ψ = Real.sqrt 5 := by
              change (1 + Real.sqrt 5) / 2 - (1 - Real.sqrt 5) / 2 = Real.sqrt 5; ring
            rw [h1]; linear_combination ψ ^ m * h2
          have hnum : -φ * (U x1 x0 * φ ^ m - V x1 x0 * ψ ^ m) +
              (U x1 x0 * φ ^ (m + 1) - V x1 x0 * ψ ^ (m + 1)) = V x1 x0 * (Real.sqrt 5 * ψ ^ m) := by
            linear_combination -U x1 x0 * hpow1 + V x1 x0 * hpow2
          have hrew : φ * (-(U x1 x0 * φ ^ m - V x1 x0 * ψ ^ m) / Real.sqrt 5) -
              -(U x1 x0 * φ ^ (m + 1) - V x1 x0 * ψ ^ (m + 1)) / Real.sqrt 5 =
              (-φ * (U x1 x0 * φ ^ m - V x1 x0 * ψ ^ m) +
                (U x1 x0 * φ ^ (m + 1) - V x1 x0 * ψ ^ (m + 1))) / Real.sqrt 5 := by ring
          rw [hrew, hnum]; field_simp [sqrt5_ne_zero]
        rw [hcomb]
        have hmul : φ ^ m * (V x1 x0 * ψ ^ m) = V x1 x0 * (φ * ψ) ^ m := by rw [mul_pow]; ring
        rw [hmul, Real.goldenRatio_mul_goldenConj]
        have heven : (-1 : ℝ) ^ m = 1 := by simp [m, pow_mul]
        rw [heven, mul_one]
      set L1 : ℤ := -((Nat.fib m : ℤ) * c1 + (Nat.fib (m - 1) : ℤ) * c0)
      set L2 : ℤ := -((Nat.fib m : ℤ) * c1' + (Nat.fib (m - 1) : ℤ) * c0')
      have h1 := hV_eq c1 c0
      have h2 := hV_eq c1' c0'
      have hKz1 : -((Nat.fib (m + 1) : ℤ) * c1 + (Nat.fib m : ℤ) * c0) = (K1 : ℤ) := by
        change -((Nat.fib (2 * (j' + 1) + 1) : ℤ) * c1 + (Nat.fib (2 * (j' + 1)) : ℤ) * c0) = (K1 : ℤ)
        linarith only [heq1]
      have hKz2 : -((Nat.fib (m + 1) : ℤ) * c1' + (Nat.fib m : ℤ) * c0') = (K2 : ℤ) := by
        change -((Nat.fib (2 * (j' + 1) + 1) : ℤ) * c1' + (Nat.fib (2 * (j' + 1)) : ℤ) * c0') = (K2 : ℤ)
        linarith only [heq2]
      dsimp only at h1 h2
      rw [hKz1] at h1; rw [hKz2] at h2
      set dK : ℤ := (K1 : ℤ) - (K2 : ℤ)
      set dL : ℤ := L1 - L2
      have hneKL : dK ≠ 0 ∨ dL ≠ 0 := by
        by_contra hall
        push Not at hall
        have hdK : (K1 : ℤ) = (K2 : ℤ) := sub_eq_zero.mp hall.1
        have hdL : L1 = L2 := sub_eq_zero.mp hall.2
        have hc1_eq : c1 = c1' := by
          have hL_eq : -((Nat.fib m : ℤ) * c1 + (Nat.fib (m - 1) : ℤ) * c0) =
              -((Nat.fib m : ℤ) * c1' + (Nat.fib (m - 1) : ℤ) * c0') := hdL
          linear_combination (c1 - c1') * hcas_prev - (Nat.fib (m - 1) : ℤ) * (hKz1.trans (hdK.trans hKz2.symm)) +
            (Nat.fib m : ℤ) * hL_eq
        have hc0_eq : c0 = c0' := by
          have hL_eq : -((Nat.fib m : ℤ) * c1 + (Nat.fib (m - 1) : ℤ) * c0) =
              -((Nat.fib m : ℤ) * c1' + (Nat.fib (m - 1) : ℤ) * c0') := hdL
          linear_combination (c0 - c0') * hcas_prev + (Nat.fib m : ℤ) * (hKz1.trans (hdK.trans hKz2.symm)) -
            (Nat.fib (m + 1) : ℤ) * hL_eq
        exact hne (Prod.ext hc1_eq hc0_eq)
      have hdK_lt : |dK| < (Nat.fib (m + 2) : ℤ) := by rw [abs_lt]; constructor <;> omega
      have hlb := phi_norm_lb m hm_ge2 dK dL hneKL hdK_lt
      have hVdiff : |V c1 c0 - V c1' c0'| = φ ^ m * |φ * (dL : ℝ) - (dK : ℝ)| := by
        rw [h1, h2]
        have hrew : φ ^ m * (φ * (L1 : ℝ) - (K1 : ℝ)) - φ ^ m * (φ * (L2 : ℝ) - (K2 : ℝ)) =
            φ ^ m * (φ * (dL : ℝ) - (dK : ℝ)) := by simp only [dK, dL]; push_cast; ring
        change |φ ^ m * (φ * (L1 : ℝ) - (K1 : ℝ)) - φ ^ m * (φ * (L2 : ℝ) - (K2 : ℝ))| = _
        rw [hrew, abs_mul, abs_of_pos (phi_pow_pos m)]
      rw [hVdiff]
      have hmul := mul_lt_mul_of_pos_left hlb (phi_pow_pos m)
      have hpow : φ ^ m * φ⁻¹ ^ (m + 1) = φ⁻¹ := by
        calc φ ^ m * φ⁻¹ ^ (m + 1) = (φ ^ m * φ⁻¹ ^ m) * φ⁻¹ := by ring
          _ = φ⁻¹ := by rw [phi_pow_mul_inv, one_mul]
      linarith only [hmul, hpow]

lemma exc_decomp_slices (n t : ℕ) (hn : 2 ≤ n) (ht : (n : ℝ) ≤ φ ^ (2 * t + 2)) :
    (ExcSet n).Finite ∧
    (ExcSet n).ncard ≤ (ExcABox n).ncard +
      ∑ bp ∈ ({false, true} : Finset Bool), ∑ b ∈ ({false, true} : Finset Bool),
        if bp = true ∧ b = true then 0 else ∑ j ∈ Finset.range (t + 1), (ExcBSlice n bp b j).ncard := by
  classical
  set SA : Set (Bool × ℤ × ℤ) := (fun p : ℤ × ℤ => (false, p.1, p.2)) '' ExcABox n
  set SB : Bool → Bool → ℕ → Set (Bool × ℤ × ℤ) := fun bp b j =>
    (fun p : ℤ × ℤ => (bp, p.2 - delta n (true, b), p.1 - p.2)) '' ExcBSlice n bp b j
  set U_B : Set (Bool × ℤ × ℤ) :=
    ⋃ bp ∈ ({false, true} : Finset Bool), ⋃ b ∈ ({false, true} : Finset Bool),
      if bp = true ∧ b = true then ∅ else ⋃ j ∈ Finset.range (t + 1), SB bp b j
  have hsub : ExcSet n ⊆ SA ∪ U_B := by
    rintro ⟨bp, c1, c0⟩ ⟨hU1, hU2, hV1, hV2, b, hnb, hlive⟩
    set d := delta n (true, b)
    set c1' := c1 + c0 + d
    set c0' := c1 + d
    by_cases htail : U c1' c0' ≤ uLo b
    · right
      have hvlo' : excVLo n bp b < V c1' c0' := by
        rw [V_step]
        have hpsi : ψ = -φ⁻¹ := by linarith only [phi_inv_eq]
        rw [hpsi]
        have hd_eq : (d : ℝ) = (b.toNat : ℝ) - (n : ℝ) := by cases b <;> simp [d, delta] <;> ring
        unfold excVLo; rw [hd_eq]; nlinarith only [hV2, phi_inv_pos]
      have hvhi' : V c1' c0' < excVHi n bp b := by
        rw [V_step]
        have hpsi : ψ = -φ⁻¹ := by linarith only [phi_inv_eq]
        rw [hpsi]
        have hd_eq : (d : ℝ) = (b.toNat : ℝ) - (n : ℝ) := by cases b <;> simp [d, delta] <;> ring
        unfold excVHi; rw [hd_eq]; nlinarith only [hV1, phi_inv_pos]
      have hv_lb : (n : ℝ) * φ⁻¹ ^ 2 - 1 < V c1' c0' := lt_of_le_of_lt (excVLo_ge_gen n bp b hnb) hvlo'
      have hv_pos_bound : V c1' c0' < (n : ℝ) * φ⁻¹ ^ 2 + φ⁻¹ := lt_of_lt_of_le hvhi' (excVHi_le_gen n bp b hnb)
      have hvlo_univ : -(n : ℝ) * φ⁻¹ - 1 < V c1' c0' := by
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith only [hv_lb, hn0, phi_inv_pos, sq_nonneg φ⁻¹]
      have hvhi_univ : V c1' c0' < (n : ℝ) + φ⁻¹ := by
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith only [hv_pos_bound, hn0, phi_inv_sq, phi_inv_pos, phi_inv_lt_one]
      have hacc_ne : ∃ p, p ∈ AccSet b c1' c0' := by
        rcases hlive with ⟨w, hw⟩
        have hiff := (tail_lang_mem_iff n hn true b c1' c0' htail hvlo_univ hvhi_univ w).mp hw
        exact ⟨(w.length, value (w.map Prod.snd)), hiff.2.2.2⟩
      rcases hacc_ne with ⟨⟨m, K⟩, hacc⟩
      have hpar := tail_parity_and_J htail hacc
      have hm_even : Even m := by
        by_contra hodd
        have hodd' : Odd m := Nat.not_even_iff_odd.mp hodd
        have hVneg : V c1' c0' < 0 := hpar.2.1.mp hodd'
        by_cases hn3 : 3 ≤ n
        · have hn3R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
          have : (0 : ℝ) < (n : ℝ) * φ⁻¹ ^ 2 - 1 := by nlinarith only [hn3R, phi_inv_sq_gt_381966]
          linarith only [hv_lb, hVneg, this]
        · have hn2_eq : n = 2 := by omega
          subst hn2_eq
          have hV_gt : (-1 : ℝ) / 3 < V c1' c0' := by
            have : (-1 : ℝ) / 3 < (2 : ℝ) * φ⁻¹ ^ 2 - 1 := by nlinarith only [phi_inv_sq_gt_381966]
            linarith only [hv_lb, this]
          have h1 : (1 : ℝ) ≤ ((Nat.fib (m + 2 - b.toNat) - K : ℕ) : ℝ) := by
            have : K < Nat.fib (m + 2 - b.toNat) := by
              rcases hacc with ⟨rfl, rfl, _⟩ | ⟨_, hlt, _⟩
              · cases b <;> decide
              · exact hlt
            exact_mod_cast (by omega : 1 ≤ Nat.fib (m + 2 - b.toNat) - K)
          have hpow_le : φ⁻¹ ^ (m + 1) ≤ φ⁻¹ ^ 2 :=
            pow_le_pow_of_le_one (le_of_lt phi_inv_pos) (le_of_lt phi_inv_lt_one) (by rcases hodd' with ⟨k, rfl⟩; omega)
          have habsV : |V c1' c0'| < (1 : ℝ) / 3 := by
            rw [abs_of_neg hVneg]; linarith only [hV_gt]
          have hprod : |V c1' c0'| * φ⁻¹ ^ (m + 1) ≤ (1 : ℝ) / 3 * φ⁻¹ ^ 2 :=
            mul_le_mul (le_of_lt habsV) hpow_le (le_of_lt (phi_inv_pow_pos _)) (by norm_num)
          nlinarith only [hpar.2.2, h1, hprod, phi_inv_sq_lt_381967, sqrt5_gt_two]
      rcases hm_even with ⟨j, rfl⟩
      have h2j : j + j = 2 * j := by omega
      rw [h2j] at hacc hpar
      have hVpos : 0 < V c1' c0' := hpar.1.mp (even_two_mul j)
      have hj_lt : j < t + 1 := by
        by_contra hge
        have h2j_ge : 2 * t + 2 ≤ 2 * j := by omega
        have h1 : (1 : ℝ) ≤ ((Nat.fib (2 * j + 2 - b.toNat) - K : ℕ) : ℝ) := by
          have : K < Nat.fib (2 * j + 2 - b.toNat) := by
            rcases hacc with ⟨h0, rfl, _⟩ | ⟨_, hlt, _⟩
            · have hj0 : j = 0 := by omega
              subst hj0; cases b <;> decide
            · exact hlt
          exact_mod_cast (by omega : 1 ≤ Nat.fib (2 * j + 2 - b.toNat) - K)
        have hpow_le : φ⁻¹ ^ (2 * j + 1) ≤ φ⁻¹ ^ (2 * t + 3) :=
          pow_le_pow_of_le_one (le_of_lt phi_inv_pos) (le_of_lt phi_inv_lt_one) (by omega)
        have hprod_le : |V c1' c0'| * φ⁻¹ ^ (2 * j + 1) ≤ (φ ^ (2 * t + 2) * φ⁻¹ ^ 2 + φ⁻¹) * φ⁻¹ ^ (2 * t + 3) := by
          rw [abs_of_pos hVpos]
          have hV1 : V c1' c0' ≤ φ ^ (2 * t + 2) * φ⁻¹ ^ 2 + φ⁻¹ := by
            nlinarith only [hv_pos_bound, ht, sq_nonneg φ⁻¹]
          have hV0 : 0 ≤ φ ^ (2 * t + 2) * φ⁻¹ ^ 2 + φ⁻¹ := by positivity
          exact mul_le_mul hV1 hpow_le (le_of_lt (phi_inv_pow_pos _)) hV0
        have hsimp : (φ ^ (2 * t + 2) * φ⁻¹ ^ 2 + φ⁻¹) * φ⁻¹ ^ (2 * t + 3) =
            φ⁻¹ ^ 3 + φ⁻¹ ^ (2 * t + 4) := by
          have h1 : φ⁻¹ ^ (2 * t + 3) = φ⁻¹ ^ (2 * t + 2) * φ⁻¹ := by rw [pow_succ]
          have h2 : φ⁻¹ * φ⁻¹ ^ (2 * t + 3) = φ⁻¹ ^ (2 * t + 4) := by rw [pow_succ]; ring
          calc _ = (φ ^ (2 * t + 2) * φ⁻¹ ^ (2 * t + 2)) * (φ⁻¹ ^ 2 * φ⁻¹) + φ⁻¹ * φ⁻¹ ^ (2 * t + 3) := by
                rw [h1]; ring
            _ = φ⁻¹ ^ 3 + φ⁻¹ ^ (2 * t + 4) := by rw [phi_pow_mul_inv, one_mul, h2]; ring
        have hp4 : φ⁻¹ ^ (2 * t + 4) ≤ φ⁻¹ ^ 4 :=
          pow_le_pow_of_le_one (le_of_lt phi_inv_pos) (le_of_lt phi_inv_lt_one) (by omega)
        have hphi3 : φ⁻¹ ^ 3 + φ⁻¹ ^ 4 = φ⁻¹ ^ 2 := by
          have hsq := phi_inv_sq
          calc φ⁻¹ ^ 3 + φ⁻¹ ^ 4 = φ⁻¹ ^ 2 * (φ⁻¹ + φ⁻¹ ^ 2) := by ring
            _ = φ⁻¹ ^ 2 := by rw [show φ⁻¹ + φ⁻¹ ^ 2 = 1 by linarith only [hsq], mul_one]
        nlinarith only [hpar.2.2, h1, hprod_le, hsimp, hp4, hphi3, phi_inv_sq_lt_381967, sqrt5_gt_two]
      have hmem_slice : (c1', c0') ∈ ExcBSlice n bp b j := by
        refine ⟨hvlo', hvhi', htail, K, ?_, ?_, ?_⟩
        · rcases hacc with ⟨h0, rfl, _⟩ | ⟨_, hlt, _⟩
          · have hj0 : j = 0 := by omega
            subst hj0; cases b <;> decide
          · exact hlt
        · rcases hacc with ⟨h0, rfl, hc10⟩ | ⟨_, _, heq⟩
          · have hj0 : j = 0 := by omega
            subst hj0; simp [hc10]
          · linarith only [heq]
        · intro hj0; subst hj0
          rcases hacc with ⟨_, _, hc10⟩ | ⟨hge1, _, _⟩
          · exact hc10
          · omega
      simp only [U_B, Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨bp, by cases bp <;> simp, b, by cases b <;> simp, ?_⟩
      rw [if_neg hnb]
      simp only [Set.mem_iUnion, Finset.mem_range, SB, Set.mem_image]
      exact ⟨j, hj_lt, (c1', c0'), hmem_slice, by ext <;> simp [c1', c0', d]⟩
    · left
      push Not at htail
      have hbp_false : bp = false := by
        by_contra hbp
        have hbpT : bp = true := by cases bp <;> simp_all
        subst hbpT
        have hbF : b = false := by cases b <;> simp_all
        subst hbF
        simp only [↓reduceIte] at hU2
        have hUs := U_step c1 c0 (delta n (true, false))
        simp only [delta, Bool.toNat_false, Nat.cast_zero, zero_sub] at hUs
        simp only [uLo, Bool.false_eq_true, ↓reduceIte] at htail
        have : U c1' c0' = φ * (U c1 c0 - (n : ℝ)) := by
          dsimp only [c1', c0', d]; rw [U_step]; simp only [delta]; push_cast; ring
        nlinarith only [this, hU2, htail, phi_pos]
      subst hbp_false
      simp only [Bool.false_eq_true, ↓reduceIte] at hU2
      have hU_gt : (n : ℝ) - φ < U c1 c0 := by
        have hUs : U c1' c0' = φ * (U c1 c0 + (b.toNat : ℝ) - (n : ℝ)) := by
          dsimp only [c1', c0', d]; rw [U_step]; cases b <;>
            simp only [delta, Bool.toNat_false, Bool.toNat_true] <;> push_cast <;> ring
        cases b
        · simp only [uLo, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.cast_zero, add_zero] at htail hUs
          have : -1 < U c1 c0 - (n : ℝ) := by nlinarith only [htail, hUs, phi_pos]
          linarith only [this, phi_gt_one]
        · simp only [uLo, ↓reduceIte, Bool.toNat_true, Nat.cast_one] at htail hUs
          have h1 : -φ⁻¹ < U c1 c0 + 1 - (n : ℝ) := by
            have := mul_lt_mul_of_pos_left htail phi_inv_pos
            rw [hUs, ← mul_assoc, mul_comm φ⁻¹ φ, phi_mul_inv, one_mul] at this
            linarith only [this]
          linarith only [h1, phi_sub_inv]
      exact ⟨(c1, c0), ⟨hU_gt, hU2, hV1, hV2⟩, rfl⟩
  have hbiU : ∀ {α β : Type} (s : Finset α) (g : α → Set β),
      (∀ a ∈ s, (g a).Finite) → (⋃ a ∈ s, g a).Finite ∧ (⋃ a ∈ s, g a).ncard ≤ ∑ a ∈ s, (g a).ncard := by
    intro α β s g hfin
    refine ⟨s.finite_toSet.biUnion hfin, ?_⟩
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hEq : (⋃ x ∈ insert a s, g x) = g a ∪ (⋃ x ∈ s, g x) := by ext y; simp
      rw [hEq]
      calc (g a ∪ ⋃ x ∈ s, g x).ncard
          ≤ (g a).ncard + (⋃ x ∈ s, g x).ncard := Set.ncard_union_le _ _
        _ ≤ (g a).ncard + ∑ x ∈ s, (g x).ncard :=
            Nat.add_le_add_left (ih fun x hx => hfin x (Finset.mem_insert_of_mem hx)) _
  have hSB_fin : ∀ bp b j, (SB bp b j).Finite := fun bp b j => (excBSlice_card_le_one n bp b j).1.image _
  have hInner : ∀ bp b,
      (if bp = true ∧ b = true then (∅ : Set (Bool × ℤ × ℤ)) else ⋃ j ∈ Finset.range (t + 1), SB bp b j).Finite ∧
      (if bp = true ∧ b = true then (∅ : Set (Bool × ℤ × ℤ)) else ⋃ j ∈ Finset.range (t + 1), SB bp b j).ncard ≤
        if bp = true ∧ b = true then 0 else ∑ j ∈ Finset.range (t + 1), (ExcBSlice n bp b j).ncard := by
    intro bp b
    split_ifs
    · exact ⟨Set.finite_empty, by simp⟩
    · have h1 := hbiU (Finset.range (t + 1)) (SB bp b) (fun j _ => hSB_fin bp b j)
      refine ⟨h1.1, le_trans h1.2 (Finset.sum_le_sum fun j _ => Set.ncard_image_le (excBSlice_card_le_one n bp b j).1)⟩
  have hMid : ∀ bp,
      (⋃ b ∈ ({false, true} : Finset Bool),
        if bp = true ∧ b = true then (∅ : Set (Bool × ℤ × ℤ)) else ⋃ j ∈ Finset.range (t + 1), SB bp b j).Finite ∧
      (⋃ b ∈ ({false, true} : Finset Bool),
        if bp = true ∧ b = true then (∅ : Set (Bool × ℤ × ℤ)) else ⋃ j ∈ Finset.range (t + 1), SB bp b j).ncard ≤
        ∑ b ∈ ({false, true} : Finset Bool),
          if bp = true ∧ b = true then 0 else ∑ j ∈ Finset.range (t + 1), (ExcBSlice n bp b j).ncard := by
    intro bp
    have h1 := hbiU ({false, true} : Finset Bool)
      (fun b => if bp = true ∧ b = true then ∅ else ⋃ j ∈ Finset.range (t + 1), SB bp b j)
      (fun b _ => (hInner bp b).1)
    exact ⟨h1.1, le_trans h1.2 (Finset.sum_le_sum fun b _ => (hInner bp b).2)⟩
  have hUB := hbiU ({false, true} : Finset Bool)
    (fun bp => ⋃ b ∈ ({false, true} : Finset Bool),
      if bp = true ∧ b = true then ∅ else ⋃ j ∈ Finset.range (t + 1), SB bp b j)
    (fun bp _ => (hMid bp).1)
  have hSA_fin : SA.Finite := (excABox_card_le_four n).1.image _
  have hU_fin : (SA ∪ U_B).Finite := hSA_fin.union hUB.1
  refine ⟨hU_fin.subset hsub, ?_⟩
  calc (ExcSet n).ncard ≤ (SA ∪ U_B).ncard := Set.ncard_le_ncard hsub hU_fin
    _ ≤ SA.ncard + U_B.ncard := Set.ncard_union_le SA U_B
    _ ≤ (ExcABox n).ncard +
          ∑ bp ∈ ({false, true} : Finset Bool), ∑ b ∈ ({false, true} : Finset Bool),
            if bp = true ∧ b = true then 0 else ∑ j ∈ Finset.range (t + 1), (ExcBSlice n bp b j).ncard :=
        Nat.add_le_add (Set.ncard_image_le (excABox_card_le_four n).1)
          (le_trans hUB.2 (Finset.sum_le_sum fun bp _ => (hMid bp).2))

lemma exc_tight_card_le (n t : ℕ) (hn : 2 ≤ n) (ht : (n : ℝ) ≤ φ ^ (2 * t + 2)) :
    (ExcSet n).Finite ∧ (ExcSet n).ncard ≤ 3 * t + 7 := by
  obtain ⟨hfin, hdec⟩ := exc_decomp_slices n t hn ht
  refine ⟨hfin, ?_⟩
  have hA : (ExcABox n).ncard ≤ 4 := (excABox_card_le_four n).2
  have hB : ∑ bp ∈ ({false, true} : Finset Bool), ∑ b ∈ ({false, true} : Finset Bool),
      (if bp = true ∧ b = true then 0 else ∑ j ∈ Finset.range (t + 1), (ExcBSlice n bp b j).ncard) ≤
      3 * (t + 1) := by
    have hpair : ({false, true} : Finset Bool) = insert false {true} := rfl
    rw [hpair, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Finset.sum_insert (by decide : false ∉ ({true} : Finset Bool)), Finset.sum_singleton,
      Bool.false_eq_true, false_and, and_false, and_self, ↓reduceIte, add_zero]
    have h1 : ∀ bp b, ∑ j ∈ Finset.range (t + 1), (ExcBSlice n bp b j).ncard ≤ t + 1 := fun bp b =>
      (Finset.sum_le_sum fun j _ => (excBSlice_card_le_one n bp b j).2).trans (by simp)
    have ha := h1 false false
    have hb := h1 false true
    have hc := h1 true false
    omega
  omega

lemma exc_mid_card_le (n t : ℕ) (hn2 : 2 ≤ n) (hn : n ≤ 3000) (ht : (n : ℝ) ≤ φ ^ (2 * t + 2)) :
    (ExcSet n).Finite ∧ (ExcSet n).ncard ≤ excCaseAInt n + 3 * (t + 1) := by
  obtain ⟨hfin, hdec⟩ := exc_decomp_slices n t hn2 ht
  refine ⟨hfin, ?_⟩
  have hA := excABox_card_le_int n hn
  have hB : ∑ bp ∈ ({false, true} : Finset Bool), ∑ b ∈ ({false, true} : Finset Bool),
      (if bp = true ∧ b = true then 0 else ∑ j ∈ Finset.range (t + 1), (ExcBSlice n bp b j).ncard) ≤
      3 * (t + 1) := by
    have hpair : ({false, true} : Finset Bool) = insert false {true} := rfl
    rw [hpair, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Finset.sum_insert (by decide : false ∉ ({true} : Finset Bool)), Finset.sum_singleton,
      Bool.false_eq_true, false_and, and_false, and_self, ↓reduceIte, add_zero]
    have h1 : ∀ bp b, ∑ j ∈ Finset.range (t + 1), (ExcBSlice n bp b j).ncard ≤ t + 1 := fun bp b =>
      (Finset.sum_le_sum fun j _ => (excBSlice_card_le_one n bp b j).2).trans (by simp)
    have ha := h1 false false
    have hb := h1 false true
    have hc := h1 true false
    omega
  omega

/-- Structural-recursion `any` over integers `x ∈ [lo, hi]`. -/
def anyNatFrom (f : ℤ → Bool) (lo : ℤ) : ℕ → Bool
  | 0 => false
  | k + 1 => f lo || anyNatFrom f (lo + 1) k

def anyIccInt (f : ℤ → Bool) (lo hi : ℤ) : Bool :=
  if hi < lo then false else anyNatFrom f lo (hi - lo + 1).toNat

lemma anyNatFrom_eq_true (f : ℤ → Bool) (lo : ℤ) :
    ∀ (k : ℕ) (x : ℤ), lo ≤ x → x < lo + (k : ℤ) → f x = true → anyNatFrom f lo k = true := by
  intro k
  induction k generalizing lo with
  | zero => intro x h1 h2 _; omega
  | succ k ih =>
    intro x h1 h2 hfx
    simp only [anyNatFrom, Bool.or_eq_true]
    by_cases heq : x = lo
    · left; subst heq; exact hfx
    · right; exact ih (lo + 1) x (by omega) (by omega) hfx

lemma anyIccInt_eq_true (f : ℤ → Bool) (lo hi x : ℤ) (h1 : lo ≤ x) (h2 : x ≤ hi) (hfx : f x = true) :
    anyIccInt f lo hi = true := by
  unfold anyIccInt
  rw [if_neg (by omega)]
  have hlen : (((hi - lo + 1).toNat : ℕ) : ℤ) = hi - lo + 1 := Int.toNat_of_nonneg (by omega)
  exact anyNatFrom_eq_true f lo (hi - lo + 1).toNat x h1 (by omega) hfx

def excBSliceNonemptyInt (n : ℕ) (bp b : Bool) (j : ℕ) : Bool :=
  let nI : ℤ := (n : ℤ)
  let Vlo : ℤ :=
    if !bp && !b then nI * (qC - pC) - (qC - pC) - 2
    else if !bp && b then nI * (qC - pC) - qC - 2
    else nI * (qC - pC) + (2 * pC - qC) - 2
  let Vhi : ℤ :=
    if !bp && !b then nI * (qC - pC) + (2 * pC - qC) + 2
    else if !bp && b then nI * (qC - pC) - (qC - pC) + 2
    else nI * (qC - pC) + pC + 2
  let Uhi : ℤ := (if b then -qC else -(qC + pC)) + 2
  if j = 0 then
    let c0_lo := (-Vhi) / (qC + pC) + 1
    let c0_hi := (-Vlo - 1) / (qC + pC)
    anyIccInt (fun c0 => decide (pC * c0 ≤ Uhi)) c0_lo c0_hi
  else
    let m := 2 * j
    let Fm := fibTbl (m + 2 - b.toNat)
    let Vhi1e6 : ℕ := n * 381967 + 618034
    let Vlo1e6 : ℤ := nI * 381966 - 1000000
    let psiAdd : ℕ := if (m + 2 - b.toNat) % 2 = 1 then invHiTbl (m + 2 - b.toNat) * 1000000 else 0
    let Jmax : ℕ := min Fm ((Vhi1e6 * invHiTbl (m + 1) + psiAdd) / 2236067000000)
    anyIccInt (fun Jz =>
      let K : ℤ := (Fm : ℤ) - Jz
      let vTermLo : ℤ := (Vlo1e6 * (if 0 ≤ Vlo1e6 then (invLoTbl (m + 1) : ℤ) else (invHiTbl (m + 1) : ℤ))) / 1000000
      let vTermHi : ℤ := ((Vhi1e6 : ℤ) * (invHiTbl (m + 1) : ℤ)) / 1000000 + 1
      let L_lo : ℤ := (K * 618033 + vTermLo) / 1000000 - 1
      let L_hi : ℤ := (K * 618034 + vTermHi) / 1000000 + 1
      anyIccInt (fun L =>
        let c1p := (fibTbl m : ℤ) * L - (fibTbl (m - 1) : ℤ) * K
        let c0p := (fibTbl m : ℤ) * K - (fibTbl (m + 1) : ℤ) * L
        let qv := qC * c1p - (qC + pC) * c0p
        let qu := qC * c1p + pC * c0p
        decide (Vlo < qv ∧ qv < Vhi ∧ qu ≤ Uhi)) L_lo L_hi) 1 (Jmax : ℤ)

def excCaseBInt (n t : ℕ) : ℕ :=
  (Finset.range (t + 1)).sum (fun j =>
    (if excBSliceNonemptyInt n false false j then 1 else 0) +
    (if excBSliceNonemptyInt n false true j then 1 else 0) +
    (if excBSliceNonemptyInt n true false j then 1 else 0))

lemma excBSlice_real_U_V_eq (m : ℕ) (hm : 1 ≤ m) (c1 c0 : ℤ) :
    let Kz : ℤ := -((Nat.fib (m + 1) : ℤ) * c1 + (Nat.fib m : ℤ) * c0)
    let Lz : ℤ := -((Nat.fib m : ℤ) * c1 + (Nat.fib (m - 1) : ℤ) * c0)
    U c1 c0 = -φ⁻¹ ^ m * ((Kz : ℝ) + φ⁻¹ * (Lz : ℝ)) ∧
    V c1 c0 = (-1 : ℝ) ^ m * φ ^ m * (φ * (Lz : ℝ) - (Kz : ℝ)) := by
  intro Kz Lz
  have hm_sub : m - 1 + 1 = m := by omega
  have hfb1 := binet_comb m c1 c0
  have hfb2 := binet_comb (m - 1) c1 c0
  rw [hm_sub] at hfb2
  push_cast at hfb1 hfb2
  have hKZ : (Kz : ℝ) = -(U c1 c0 * φ ^ (m + 1) - V c1 c0 * ψ ^ (m + 1)) / Real.sqrt 5 := by
    dsimp only [Kz]; push_cast; rw [neg_div]; linarith only [hfb1]
  have hLZ : (Lz : ℝ) = -(U c1 c0 * φ ^ m - V c1 c0 * ψ ^ m) / Real.sqrt 5 := by
    dsimp only [Lz]; push_cast; rw [neg_div]; linarith only [hfb2]
  have hpsi : ψ = -φ⁻¹ := by linarith only [phi_inv_eq]
  have hsub : φ - ψ = Real.sqrt 5 := by
    change (1 + Real.sqrt 5) / 2 - (1 - Real.sqrt 5) / 2 = Real.sqrt 5; ring
  constructor
  · have hcomb : (Kz : ℝ) + φ⁻¹ * (Lz : ℝ) = -U c1 c0 * φ ^ m := by
      rw [hKZ, hLZ]
      have h1 : φ ^ (m + 1) + φ⁻¹ * φ ^ m = Real.sqrt 5 * φ ^ m := by
        rw [pow_succ]; linear_combination φ ^ m * phi_add_inv
      have h2 : ψ ^ (m + 1) + φ⁻¹ * ψ ^ m = 0 := by
        rw [pow_succ, hpsi]; ring
      have hnum : -(U c1 c0 * φ ^ (m + 1) - V c1 c0 * ψ ^ (m + 1)) -
          φ⁻¹ * (U c1 c0 * φ ^ m - V c1 c0 * ψ ^ m) = -U c1 c0 * (Real.sqrt 5 * φ ^ m) := by
        linear_combination -U c1 c0 * h1 + V c1 c0 * h2
      have hrew : -(U c1 c0 * φ ^ (m + 1) - V c1 c0 * ψ ^ (m + 1)) / Real.sqrt 5 +
          φ⁻¹ * (-(U c1 c0 * φ ^ m - V c1 c0 * ψ ^ m) / Real.sqrt 5) =
          (-(U c1 c0 * φ ^ (m + 1) - V c1 c0 * ψ ^ (m + 1)) -
            φ⁻¹ * (U c1 c0 * φ ^ m - V c1 c0 * ψ ^ m)) / Real.sqrt 5 := by ring
      rw [hrew, hnum]; field_simp [sqrt5_ne_zero]
    rw [hcomb]
    calc U c1 c0 = U c1 c0 * (φ ^ m * φ⁻¹ ^ m) := by rw [phi_pow_mul_inv, mul_one]
      _ = -φ⁻¹ ^ m * (-U c1 c0 * φ ^ m) := by ring
  · have hcomb : φ * (Lz : ℝ) - (Kz : ℝ) = V c1 c0 * ψ ^ m := by
      rw [hLZ, hKZ]
      have h1 : φ * φ ^ m = φ ^ (m + 1) := by rw [pow_succ]; ring
      have h2 : φ * ψ ^ m - ψ ^ (m + 1) = Real.sqrt 5 * ψ ^ m := by
        rw [pow_succ]; linear_combination ψ ^ m * hsub
      have hnum : -φ * (U c1 c0 * φ ^ m - V c1 c0 * ψ ^ m) +
          (U c1 c0 * φ ^ (m + 1) - V c1 c0 * ψ ^ (m + 1)) = V c1 c0 * (Real.sqrt 5 * ψ ^ m) := by
        linear_combination -U c1 c0 * h1 + V c1 c0 * h2
      have hrew : φ * (-(U c1 c0 * φ ^ m - V c1 c0 * ψ ^ m) / Real.sqrt 5) -
          -(U c1 c0 * φ ^ (m + 1) - V c1 c0 * ψ ^ (m + 1)) / Real.sqrt 5 =
          (-φ * (U c1 c0 * φ ^ m - V c1 c0 * ψ ^ m) +
            (U c1 c0 * φ ^ (m + 1) - V c1 c0 * ψ ^ (m + 1))) / Real.sqrt 5 := by ring
      rw [hrew, hnum]; field_simp [sqrt5_ne_zero]
    rw [hcomb]
    have hmul : (-1 : ℝ) ^ m * φ ^ m * (V c1 c0 * ψ ^ m) = V c1 c0 * ((-1 : ℝ) * (φ * ψ)) ^ m := by
      rw [mul_pow, mul_pow]; ring
    rw [hmul, Real.goldenRatio_mul_goldenConj]; norm_num

set_option maxHeartbeats 600000 in
lemma excBSlice_nonempty_imp_int (n : ℕ) (hn2 : 2 ≤ n) (hn : n ≤ 400)
    (bp b : Bool) (hnb : ¬ (bp = true ∧ b = true)) (j : ℕ) (hj : j ≤ 5)
    (hne : (ExcBSlice n bp b j).Nonempty) :
    excBSliceNonemptyInt n bp b j = true := by
  rcases hne with ⟨⟨c1, c0⟩, hVlo, hVhi, hUhi, K, hKlt, hKeq, hj0⟩
  have heps := eps19_bound
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnR : (n : ℝ) ≤ 400 := by exact_mod_cast hn
  have hn_eps : (n : ℝ) * ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) < (1 : ℝ) / 10 := by
    nlinarith only [hn0, hnR, heps.1, heps.2]
  have hn_eps_nn : 0 ≤ (n : ℝ) * ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) := mul_nonneg hn0 (le_of_lt heps.1)
  have hqC_pos : (0 : ℝ) < (qC : ℝ) := by norm_num [qC]
  have hqinv : (qC : ℝ) * φ⁻¹ = (pC : ℝ) + ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) := by ring
  have hqphi : (qC : ℝ) * φ = (qC : ℝ) + (pC : ℝ) + ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) := by
    linear_combination (qC : ℝ) * phi_sub_inv
  have hqinv2 : (qC : ℝ) * φ⁻¹ ^ 2 = (qC : ℝ) - (pC : ℝ) - ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) := by
    linear_combination (qC : ℝ) * phi_inv_sq
  have hqinv3 : (qC : ℝ) * φ⁻¹ ^ 3 = 2 * (pC : ℝ) - (qC : ℝ) + 2 * ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) := by
    have hcube : φ⁻¹ ^ 3 = 2 * φ⁻¹ - 1 := by
      have hsq := phi_inv_sq
      calc φ⁻¹ ^ 3 = φ⁻¹ * φ⁻¹ ^ 2 := by ring
        _ = φ⁻¹ * (1 - φ⁻¹) := by rw [hsq]
        _ = 2 * φ⁻¹ - 1 := by linarith only [hsq]
    linear_combination (qC : ℝ) * hcube
  have hV_lo_gen : (n : ℝ) * φ⁻¹ ^ 2 - 1 < V c1 c0 := lt_of_le_of_lt (excVLo_ge_gen n bp b hnb) hVlo
  have hV_hi_gen : V c1 c0 < (n : ℝ) * φ⁻¹ ^ 2 + φ⁻¹ := lt_of_lt_of_le hVhi (excVHi_le_gen n bp b hnb)
  have hV_abs : |V c1 c0| < 200 := by
    rw [abs_lt]; constructor <;> nlinarith only [hV_lo_gen, hV_hi_gen, hn0, hnR, phi_inv_sq_gt_381966,
      phi_inv_sq_lt_381967, phi_inv_lt_618034]
  set nI : ℤ := (n : ℤ)
  set Vlo : ℤ :=
    if !bp && !b then nI * (qC - pC) - (qC - pC) - 2
    else if !bp && b then nI * (qC - pC) - qC - 2
    else nI * (qC - pC) + (2 * pC - qC) - 2
  set Vhi : ℤ :=
    if !bp && !b then nI * (qC - pC) + (2 * pC - qC) + 2
    else if !bp && b then nI * (qC - pC) - (qC - pC) + 2
    else nI * (qC - pC) + pC + 2
  set Uhi : ℤ := (if b then -qC else -(qC + pC)) + 2
  have hbox_int : |c0| ≤ 9000 →
      Vlo < qC * c1 - (qC + pC) * c0 ∧ qC * c1 - (qC + pC) * c0 < Vhi ∧
      qC * c1 + pC * c0 ≤ Uhi := by
    intro hc0
    have hUerr := abs_lt.mp (qU_err_lt_one c1 c0 hc0)
    have hVerr := abs_lt.mp (qV_err_lt_one c1 c0 hc0)
    push_cast at hUerr hVerr
    have hqVlo : (qC : ℝ) * excVLo n bp b < (qC : ℝ) * V c1 c0 := mul_lt_mul_of_pos_left hVlo hqC_pos
    have hqVhi : (qC : ℝ) * V c1 c0 < (qC : ℝ) * excVHi n bp b := mul_lt_mul_of_pos_left hVhi hqC_pos
    have hqUhi : (qC : ℝ) * U c1 c0 ≤ (qC : ℝ) * uLo b := mul_le_mul_of_nonneg_left hUhi (le_of_lt hqC_pos)
    have hVlo_ex := excVLo_exact n bp b hnb
    have hVhi_ex := excVHi_exact n bp b hnb
    have h1 : (Vlo : ℝ) < ((qC * c1 - (qC + pC) * c0 : ℤ) : ℝ) := by
      cases bp <;> cases b
      · simp only [Bool.not_false, Bool.and_self, ↓reduceIte] at hVlo_ex
        have hm : (qC : ℝ) * ((n : ℝ) * φ⁻¹ ^ 2 - φ⁻¹ ^ 2) =
            ((n : ℝ) - 1) * ((qC : ℝ) - (pC : ℝ)) - (n : ℝ) * ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) + ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) := by
          linear_combination ((n : ℝ) - 1) * hqinv2
        simp only [Vlo, Bool.not_false, Bool.and_self, ↓reduceIte, nI]; push_cast
        rw [hVlo_ex] at hqVlo; linarith only [hqVlo, hVerr.2, hm, hn_eps, heps.1]
      · simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte] at hVlo_ex
        have hm : (qC : ℝ) * ((n : ℝ) * φ⁻¹ ^ 2 - 1) =
            (n : ℝ) * ((qC : ℝ) - (pC : ℝ)) - (qC : ℝ) - (n : ℝ) * ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) := by
          linear_combination (n : ℝ) * hqinv2
        simp only [Vlo, Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte, nI]; push_cast
        rw [hVlo_ex] at hqVlo; linarith only [hqVlo, hVerr.2, hm, hn_eps]
      · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hVlo_ex
        have hm : (qC : ℝ) * ((n : ℝ) * φ⁻¹ ^ 2 + φ⁻¹ ^ 3) =
            (n : ℝ) * ((qC : ℝ) - (pC : ℝ)) + (2 * (pC : ℝ) - (qC : ℝ)) - (n : ℝ) * ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) +
              2 * ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) := by
          linear_combination (n : ℝ) * hqinv2 + hqinv3
        simp only [Vlo, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, nI]; push_cast
        rw [hVlo_ex] at hqVlo; linarith only [hqVlo, hVerr.2, hm, hn_eps, heps.1]
      · exact False.elim (hnb ⟨rfl, rfl⟩)
    have h2 : ((qC * c1 - (qC + pC) * c0 : ℤ) : ℝ) < (Vhi : ℝ) := by
      cases bp <;> cases b
      · simp only [Bool.not_false, Bool.and_self, ↓reduceIte] at hVhi_ex
        have hm : (qC : ℝ) * ((n : ℝ) * φ⁻¹ ^ 2 + φ⁻¹ ^ 3) =
            (n : ℝ) * ((qC : ℝ) - (pC : ℝ)) + (2 * (pC : ℝ) - (qC : ℝ)) - (n : ℝ) * ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) +
              2 * ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) := by
          linear_combination (n : ℝ) * hqinv2 + hqinv3
        simp only [Vhi, Bool.not_false, Bool.and_self, ↓reduceIte, nI]; push_cast
        rw [hVhi_ex] at hqVhi; linarith only [hqVhi, hVerr.1, hm, hn_eps_nn, heps.2]
      · simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte] at hVhi_ex
        have hm : (qC : ℝ) * ((n : ℝ) * φ⁻¹ ^ 2 - φ⁻¹ ^ 2) =
            ((n : ℝ) - 1) * ((qC : ℝ) - (pC : ℝ)) - (n : ℝ) * ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) + ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) := by
          linear_combination ((n : ℝ) - 1) * hqinv2
        simp only [Vhi, Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte, nI]; push_cast
        rw [hVhi_ex] at hqVhi; linarith only [hqVhi, hVerr.1, hm, hn_eps_nn, heps.2]
      · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hVhi_ex
        have hm : (qC : ℝ) * ((n : ℝ) * φ⁻¹ ^ 2 + φ⁻¹) =
            (n : ℝ) * ((qC : ℝ) - (pC : ℝ)) + (pC : ℝ) - (n : ℝ) * ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) + ((qC : ℝ) * φ⁻¹ - (pC : ℝ)) := by
          linear_combination (n : ℝ) * hqinv2 + hqinv
        simp only [Vhi, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, nI]; push_cast
        rw [hVhi_ex] at hqVhi; linarith only [hqVhi, hVerr.1, hm, hn_eps_nn, heps.2]
      · exact False.elim (hnb ⟨rfl, rfl⟩)
    have h3 : ((qC * c1 + pC * c0 : ℤ) : ℝ) ≤ (Uhi : ℝ) := by
      cases b
      · simp only [uLo, Bool.false_eq_true, ↓reduceIte] at hqUhi
        simp only [Uhi, Bool.false_eq_true, ↓reduceIte]; push_cast
        linarith only [hqUhi, hUerr.1, hqphi, heps.1]
      · simp only [uLo, ↓reduceIte] at hqUhi
        simp only [Uhi, ↓reduceIte]; push_cast
        linarith only [hqUhi, hUerr.1]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩
  unfold excBSliceNonemptyInt
  dsimp only
  cases j with
  | zero =>
    rw [if_pos rfl]
    have hc1 : c1 = 0 := hj0 rfl
    subst hc1
    have hc0 : |c0| ≤ 9000 := by
      have hV0 : V 0 c0 = -φ * (c0 : ℝ) := by unfold V; simp
      rw [hV0, abs_mul, abs_neg, abs_of_pos phi_pos] at hV_abs
      have h1 : |(c0 : ℝ)| < 200 := by nlinarith only [hV_abs, phi_gt_one]
      have h2 : (|c0| : ℝ) < 200 := by simpa using h1
      have h3 : |c0| < 200 := by exact_mod_cast h2
      omega
    have hbi := hbox_int hc0
    simp only [mul_zero, zero_sub, zero_add] at hbi
    have hqp_pos : (0 : ℤ) < qC + pC := by norm_num [qC, pC]
    have hc0_lo : (-Vhi) / (qC + pC) + 1 ≤ c0 := by
      have : (-Vhi) / (qC + pC) < c0 := (Int.ediv_lt_iff_lt_mul hqp_pos).mpr (by linarith only [hbi.2.1])
      omega
    have hc0_hi : c0 ≤ (-Vlo - 1) / (qC + pC) :=
      (Int.le_ediv_iff_mul_le hqp_pos).mpr (by linarith only [hbi.1])
    exact anyIccInt_eq_true _ _ _ c0 hc0_lo hc0_hi (decide_eq_true_eq.mpr hbi.2.2)
  | succ j' =>
    rw [if_neg (Nat.succ_ne_zero j')]
    set m := 2 * (j' + 1)
    have hm_ge2 : 2 ≤ m := by omega
    have hm_le10 : m ≤ 10 := by omega
    have hfib_m : fibTbl m = Nat.fib m := fibTbl_eq m (by omega)
    have hfib_m1 : fibTbl (m - 1) = Nat.fib (m - 1) := fibTbl_eq (m - 1) (by omega)
    have hfib_mp1 : fibTbl (m + 1) = Nat.fib (m + 1) := fibTbl_eq (m + 1) (by omega)
    have hfib_Fm : fibTbl (m + 2 - b.toNat) = Nat.fib (m + 2 - b.toNat) :=
      fibTbl_eq (m + 2 - b.toNat) (by cases b <;> simp <;> omega)
    set Fm := fibTbl (m + 2 - b.toNat)
    set L : ℤ := -((Nat.fib m : ℤ) * c1 + (Nat.fib (m - 1) : ℤ) * c0)
    have hUV := excBSlice_real_U_V_eq m (by omega) c1 c0
    have hKz_eq : -((Nat.fib (m + 1) : ℤ) * c1 + (Nat.fib m : ℤ) * c0) = (K : ℤ) := by
      linarith only [hKeq]
    dsimp only at hUV
    rw [hKz_eq] at hUV
    simp only [Int.cast_natCast] at hUV
    have heven1 : (-1 : ℝ) ^ m = 1 := by simp [m, pow_mul]
    rw [heven1, one_mul] at hUV
    have hcas := cassini1_int (m - 1)
    have hm_sub1 : m - 1 + 1 = m := by omega
    have hm_sub2 : m - 1 + 2 = m + 1 := by omega
    rw [hm_sub1, hm_sub2] at hcas
    have hsign_m1 : (-1 : ℤ) ^ (m - 1) = -1 := by
      have : m - 1 = 2 * j' + 1 := by omega
      rw [this]; simp [pow_add, pow_mul]
    rw [hsign_m1] at hcas
    have hL_def : -((Nat.fib m : ℤ) * c1 + (Nat.fib (m - 1) : ℤ) * c0) = L := rfl
    have hc1_rec : c1 = (fibTbl m : ℤ) * L - (fibTbl (m - 1) : ℤ) * (K : ℤ) := by
      rw [hfib_m, hfib_m1]
      linear_combination c1 * hcas - (Nat.fib (m - 1) : ℤ) * hKz_eq + (Nat.fib m : ℤ) * hL_def
    have hc0_rec : c0 = (fibTbl m : ℤ) * (K : ℤ) - (fibTbl (m + 1) : ℤ) * L := by
      rw [hfib_m, hfib_mp1]
      linear_combination c0 * hcas + (Nat.fib m : ℤ) * hKz_eq - (Nat.fib (m + 1) : ℤ) * hL_def
    have hK_le144 : K < 144 := by
      have h1 : Nat.fib (m + 2 - b.toNat) ≤ Nat.fib 12 := Nat.fib_mono (by cases b <;> simp <;> omega)
      have h2 : Nat.fib 12 = 144 := by decide
      omega
    have hL_abs : |(L : ℝ)| < 300 := by
      have hVeq : φ * (L : ℝ) - (K : ℝ) = V c1 c0 * φ⁻¹ ^ m := by
        have := congrArg (fun x => x * φ⁻¹ ^ m) hUV.2
        have hl : φ ^ m * (φ * (L : ℝ) - (K : ℝ)) * φ⁻¹ ^ m = φ * (L : ℝ) - (K : ℝ) := by
          calc _ = (φ ^ m * φ⁻¹ ^ m) * (φ * (L : ℝ) - (K : ℝ)) := by ring
            _ = φ * (L : ℝ) - (K : ℝ) := by rw [phi_pow_mul_inv, one_mul]
        linarith only [this, hl]
      have hpow_le : φ⁻¹ ^ m ≤ 1 := pow_le_one₀ (le_of_lt phi_inv_pos) (le_of_lt phi_inv_lt_one)
      have hKR : (0 : ℝ) ≤ (K : ℝ) ∧ (K : ℝ) < 144 := ⟨Nat.cast_nonneg K, by exact_mod_cast hK_le144⟩
      have hV_mul : |V c1 c0 * φ⁻¹ ^ m| < 200 := by
        rw [abs_mul, abs_of_pos (phi_inv_pow_pos m)]
        nlinarith only [hV_abs, hpow_le, abs_nonneg (V c1 c0), phi_inv_pow_pos m]
      rw [abs_lt] at hV_mul ⊢
      constructor <;> nlinarith only [hVeq, hV_mul.1, hV_mul.2, hKR.1, hKR.2, phi_gt_16]
    have hc0_bd : |c0| ≤ 9000 := by
      have hU_abs : |U c1 c0| < 400 := by
        rw [hUV.1, abs_mul, abs_neg, abs_of_pos (phi_inv_pow_pos m)]
        have hpow_le : φ⁻¹ ^ m ≤ 1 := pow_le_one₀ (le_of_lt phi_inv_pos) (le_of_lt phi_inv_lt_one)
        have hKR : (0 : ℝ) ≤ (K : ℝ) ∧ (K : ℝ) < 144 := ⟨Nat.cast_nonneg K, by exact_mod_cast hK_le144⟩
        have htri : |(K : ℝ) + φ⁻¹ * (L : ℝ)| ≤ |(K : ℝ)| + φ⁻¹ * |(L : ℝ)| := by
          calc |(K : ℝ) + φ⁻¹ * (L : ℝ)| ≤ |(K : ℝ)| + |φ⁻¹ * (L : ℝ)| := abs_add_le _ _
            _ = |(K : ℝ)| + φ⁻¹ * |(L : ℝ)| := by rw [abs_mul, abs_of_pos phi_inv_pos]
        rw [abs_of_nonneg hKR.1] at htri
        have h1 : |(K : ℝ) + φ⁻¹ * (L : ℝ)| < 450 := by nlinarith only [htri, hKR.2, hL_abs, phi_inv_lt_one, abs_nonneg (L : ℝ)]
        have h2 : φ⁻¹ ^ m * |(K : ℝ) + φ⁻¹ * (L : ℝ)| < 450 := by
          nlinarith only [h1, hpow_le, abs_nonneg ((K : ℝ) + φ⁻¹ * (L : ℝ)), phi_inv_pow_pos m]
        have hpow2 : φ⁻¹ ^ m ≤ φ⁻¹ ^ 2 :=
          pow_le_pow_of_le_one (le_of_lt phi_inv_pos) (le_of_lt phi_inv_lt_one) hm_ge2
        nlinarith only [h1, hpow2, phi_inv_sq_lt_381967, abs_nonneg ((K : ℝ) + φ⁻¹ * (L : ℝ)), phi_inv_pow_pos m]
      have h1 : |(c0 : ℝ)| < 9000 := by
        rw [c0_eq_U_sub_V, abs_div, abs_of_pos sqrt5_pos, div_lt_iff₀ sqrt5_pos]
        have htri := abs_sub (U c1 c0) (V c1 c0)
        nlinarith only [htri, hU_abs, hV_abs, sqrt5_gt_two]
      have h2 : (|c0| : ℝ) < 9000 := by simpa using h1
      have h3 : |c0| < 9000 := by exact_mod_cast h2
      omega
    have hbi := hbox_int hc0_bd
    set J : ℕ := Fm - K
    have hJ_pos : 1 ≤ J := by omega
    have hJ_le_Fm : J ≤ Fm := Nat.sub_le Fm K
    have hJ_bound : Real.sqrt 5 * (J : ℝ) ≤ V c1 c0 * φ⁻¹ ^ (m + 1) - ψ ^ (m + 2 - b.toNat) := by
      have hbin := binet_comb m c1 c0
      push_cast at hbin
      have hK_eqR : (K : ℝ) = -(U c1 c0 * φ ^ (m + 1) - V c1 c0 * ψ ^ (m + 1)) / Real.sqrt 5 := by
        have h1 : (Nat.fib (m + 1) : ℝ) * (c1 : ℝ) + (Nat.fib m : ℝ) * (c0 : ℝ) = -(K : ℝ) := by
          have : (((Nat.fib (m + 1) : ℤ) * c1 + (Nat.fib m : ℤ) * c0 : ℤ) : ℝ) = -(K : ℝ) := by exact_mod_cast hKeq
          push_cast at this; exact this
        rw [neg_div]; linarith only [hbin, h1]
      have hfib_bin : (Nat.fib (m + 2 - b.toNat) : ℝ) * Real.sqrt 5 =
          φ ^ (m + 2 - b.toNat) - ψ ^ (m + 2 - b.toNat) := by
        rw [Real.coe_fib_eq, div_mul_cancel₀ _ sqrt5_ne_zero]
      have hJ_cast : (J : ℝ) = (Nat.fib (m + 2 - b.toNat) : ℝ) - (K : ℝ) := by
        simp only [J, hfib_Fm]; exact Nat.cast_sub (le_of_lt hKlt)
      have hU_cancel : U c1 c0 * φ ^ (m + 1) + φ ^ (m + 2 - b.toNat) ≤ 0 := by
        cases b
        · simp only [uLo, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.sub_zero] at hUhi ⊢
          have : φ ^ (m + 2) = φ * φ ^ (m + 1) := by rw [pow_succ]; ring
          nlinarith only [hUhi, this, phi_pow_pos (m + 1)]
        · simp only [uLo, ↓reduceIte, Bool.toNat_true] at hUhi ⊢
          rw [show m + 2 - 1 = m + 1 by omega]
          nlinarith only [hUhi, phi_pow_pos (m + 1)]
      have hpsi_m1 : -ψ ^ (m + 1) = φ⁻¹ ^ (m + 1) := by
        have hpsi : ψ = -φ⁻¹ := by linarith only [phi_inv_eq]
        rw [hpsi, neg_pow]
        have hodd : (-1 : ℝ) ^ (m + 1) = -1 := by simp [m, pow_add, pow_mul]
        rw [hodd]; ring
      have hK_mul : (K : ℝ) * Real.sqrt 5 = -(U c1 c0 * φ ^ (m + 1) - V c1 c0 * ψ ^ (m + 1)) := by
        rw [hK_eqR, div_mul_cancel₀ _ sqrt5_ne_zero]
      have hmul : Real.sqrt 5 * (J : ℝ) =
          (U c1 c0 * φ ^ (m + 1) + φ ^ (m + 2 - b.toNat)) + V c1 c0 * (-ψ ^ (m + 1)) - ψ ^ (m + 2 - b.toNat) := by
        rw [hJ_cast]; linear_combination hfib_bin - hK_mul
      rw [hmul, hpsi_m1]
      linarith only [hU_cancel]
    have hVhi_1e6 : V c1 c0 < ((n * 381967 + 618034 : ℕ) : ℝ) / 1000000 := by
      push_cast; nlinarith only [hV_hi_gen, hn0, phi_inv_sq_lt_381967, phi_inv_lt_618034]
    have hVlo_1e6 : (((nI * 381966 - 1000000 : ℤ) : ℝ)) / 1000000 < V c1 c0 := by
      simp only [nI]; push_cast; nlinarith only [hV_lo_gen, hn0, phi_inv_sq_gt_381966]
    have hJ_le_max : J ≤ min Fm (( (n * 381967 + 618034) * invHiTbl (m + 1) +
        (if (m + 2 - b.toNat) % 2 = 1 then invHiTbl (m + 2 - b.toNat) * 1000000 else 0)) / 2236067000000) := by
      refine le_min hJ_le_Fm ?_
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      have hpsi_bd : -ψ ^ (m + 2 - b.toNat) ≤
          ((if (m + 2 - b.toNat) % 2 = 1 then invHiTbl (m + 2 - b.toNat) * 1000000 else 0 : ℕ) : ℝ) / 1000000000000 := by
        have hpsi : ψ = -φ⁻¹ := by linarith only [phi_inv_eq]
        rw [hpsi, neg_pow]
        split_ifs with hmod
        · have hodd : (-1 : ℝ) ^ (m + 2 - b.toNat) = -1 := by
            have : Odd (m + 2 - b.toNat) := Nat.odd_iff.mpr hmod
            exact Odd.neg_one_pow this
          rw [hodd]; push_cast
          have htbl := phi_inv_pow_le_invHiTbl (m + 2 - b.toNat)
          linarith only [htbl]
        · have heven : (-1 : ℝ) ^ (m + 2 - b.toNat) = 1 := by
            have : Even (m + 2 - b.toNat) := Nat.even_iff.mpr (by omega)
            exact Even.neg_one_pow this
          rw [heven]; push_cast
          have := phi_inv_pow_pos (m + 2 - b.toNat)
          linarith only [this]
      have hVprod : V c1 c0 * φ⁻¹ ^ (m + 1) ≤
          (((n * 381967 + 618034) * invHiTbl (m + 1) : ℕ) : ℝ) / 1000000000000 := by
        have htbl := phi_inv_pow_le_invHiTbl (m + 1)
        have h1 : V c1 c0 ≤ ((n * 381967 + 618034 : ℕ) : ℝ) / 1000000 := le_of_lt hVhi_1e6
        have hp := phi_inv_pow_pos (m + 1)
        have hnn : (0 : ℝ) ≤ ((n * 381967 + 618034 : ℕ) : ℝ) / 1000000 := by positivity
        have hmul : V c1 c0 * φ⁻¹ ^ (m + 1) ≤ (((n * 381967 + 618034 : ℕ) : ℝ) / 1000000) * ((invHiTbl (m + 1) : ℝ) / 1000000) := by
          by_cases hVn : 0 ≤ V c1 c0
          · exact mul_le_mul h1 htbl (le_of_lt hp) hnn
          · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.mp hVn)) (le_of_lt hp)) (by positivity)
        push_cast at hmul ⊢; linarith only [hmul]
      have hJR : (J : ℝ) * 2236067000000 ≤
          (((n * 381967 + 618034) * invHiTbl (m + 1) +
            (if (m + 2 - b.toNat) % 2 = 1 then invHiTbl (m + 2 - b.toNat) * 1000000 else 0) : ℕ) : ℝ) := by
        have hs5 := sqrt5_gt_2236067
        have hJ0 : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
        have hsum : Real.sqrt 5 * (J : ℝ) ≤
            (((n * 381967 + 618034) * invHiTbl (m + 1) : ℕ) : ℝ) / 1000000000000 +
            ((if (m + 2 - b.toNat) % 2 = 1 then invHiTbl (m + 2 - b.toNat) * 1000000 else 0 : ℕ) : ℝ) / 1000000000000 := by
          linarith only [hJ_bound, hVprod, hpsi_bd]
        have hmul_s5 : (2236067 : ℝ) / 1000000 * (J : ℝ) ≤ Real.sqrt 5 * (J : ℝ) :=
          mul_le_mul_of_nonneg_right (le_of_lt hs5) hJ0
        rw [Nat.cast_add]; linarith only [hsum, hmul_s5]
      exact_mod_cast hJR
    -- Now check L ∈ [L_lo, L_hi]!
    have hL_eq : (L : ℝ) = (K : ℝ) * φ⁻¹ + V c1 c0 * φ⁻¹ ^ (m + 1) := by
      have h1 := congrArg (fun x => x * φ⁻¹ ^ (m + 1)) hUV.2
      have hpow : φ ^ m * φ⁻¹ ^ (m + 1) = φ⁻¹ := by
        calc φ ^ m * φ⁻¹ ^ (m + 1) = (φ ^ m * φ⁻¹ ^ m) * φ⁻¹ := by ring
          _ = φ⁻¹ := by rw [phi_pow_mul_inv, one_mul]
      have hl : φ ^ m * (φ * (L : ℝ) - (K : ℝ)) * φ⁻¹ ^ (m + 1) = (L : ℝ) - (K : ℝ) * φ⁻¹ := by
        calc _ = (φ ^ m * φ⁻¹ ^ (m + 1)) * (φ * (L : ℝ) - (K : ℝ)) := by ring
          _ = φ⁻¹ * (φ * (L : ℝ) - (K : ℝ)) := by rw [hpow]
          _ = (φ * φ⁻¹) * (L : ℝ) - (K : ℝ) * φ⁻¹ := by ring
          _ = (L : ℝ) - (K : ℝ) * φ⁻¹ := by rw [phi_mul_inv, one_mul]
      linarith only [h1, hl]
    set Vhi1e6 : ℕ := n * 381967 + 618034
    set Vlo1e6 : ℤ := nI * 381966 - 1000000
    set vTermLo : ℤ := (Vlo1e6 * (if 0 ≤ Vlo1e6 then (invLoTbl (m + 1) : ℤ) else (invHiTbl (m + 1) : ℤ))) / 1000000
    set vTermHi : ℤ := ((Vhi1e6 : ℤ) * (invHiTbl (m + 1) : ℤ)) / 1000000 + 1
    have hvLo_bd : (vTermLo : ℝ) / 1000000 ≤ V c1 c0 * φ⁻¹ ^ (m + 1) := by
      have hdiv : (vTermLo : ℝ) ≤ (Vlo1e6 : ℝ) *
          ((if 0 ≤ Vlo1e6 then (invLoTbl (m + 1) : ℤ) else (invHiTbl (m + 1) : ℤ) : ℤ) : ℝ) / 1000000 := by
        rw [le_div_iff₀ (by norm_num)]
        have h1 : vTermLo * 1000000 ≤
            Vlo1e6 * (if 0 ≤ Vlo1e6 then (invLoTbl (m + 1) : ℤ) else (invHiTbl (m + 1) : ℤ)) := by
          have := Int.mul_ediv_add_emod
            (Vlo1e6 * (if 0 ≤ Vlo1e6 then (invLoTbl (m + 1) : ℤ) else (invHiTbl (m + 1) : ℤ))) 1000000
          have hmod := Int.emod_nonneg
            (Vlo1e6 * (if 0 ≤ Vlo1e6 then (invLoTbl (m + 1) : ℤ) else (invHiTbl (m + 1) : ℤ))) (by norm_num : (1000000 : ℤ) ≠ 0)
          dsimp only [vTermLo]; linarith only [this, hmod]
        exact_mod_cast h1
      have hmul : ((Vlo1e6 : ℝ) / 1000000) *
          (((if 0 ≤ Vlo1e6 then (invLoTbl (m + 1) : ℤ) else (invHiTbl (m + 1) : ℤ) : ℤ) : ℝ) / 1000000) ≤
          V c1 c0 * φ⁻¹ ^ (m + 1) := by
        split_ifs with h0
        · have hV0 : (0 : ℝ) ≤ (Vlo1e6 : ℝ) / 1000000 := by
            have : (0 : ℝ) ≤ (Vlo1e6 : ℝ) := by exact_mod_cast h0
            positivity
          have hlo := invLoTbl_le_phi_inv_pow (m + 1)
          have hnn : (0 : ℝ) ≤ (invLoTbl (m + 1) : ℝ) / 1000000 := by positivity
          have h1 := mul_le_mul (le_of_lt hVlo_1e6) hlo hnn (by linarith only [hV0, hVlo_1e6])
          simpa using h1
        · have hVneg : (Vlo1e6 : ℝ) / 1000000 ≤ 0 := by
            have : (Vlo1e6 : ℝ) ≤ 0 := by exact_mod_cast (by omega : Vlo1e6 ≤ 0)
            linarith only [this]
          have hhi := phi_inv_pow_le_invHiTbl (m + 1)
          have h1 : ((Vlo1e6 : ℝ) / 1000000) * ((invHiTbl (m + 1) : ℝ) / 1000000) ≤
              ((Vlo1e6 : ℝ) / 1000000) * φ⁻¹ ^ (m + 1) := by nlinarith only [hVneg, hhi]
          have h2 : ((Vlo1e6 : ℝ) / 1000000) * φ⁻¹ ^ (m + 1) ≤ V c1 c0 * φ⁻¹ ^ (m + 1) :=
            mul_le_mul_of_nonneg_right (le_of_lt hVlo_1e6) (le_of_lt (phi_inv_pow_pos (m + 1)))
          simpa using le_trans h1 h2
      linarith only [hdiv, hmul]
    have hvHi_bd : V c1 c0 * φ⁻¹ ^ (m + 1) ≤ (vTermHi : ℝ) / 1000000 := by
      have hdiv : ((Vhi1e6 : ℝ) * (invHiTbl (m + 1) : ℝ)) / 1000000 ≤ (vTermHi : ℝ) := by
        rw [div_le_iff₀ (by norm_num)]
        have h1 : (Vhi1e6 : ℤ) * (invHiTbl (m + 1) : ℤ) ≤ vTermHi * 1000000 := by
          have hdm := Int.mul_ediv_add_emod ((Vhi1e6 : ℤ) * (invHiTbl (m + 1) : ℤ)) 1000000
          have hmod := Int.emod_lt_of_pos ((Vhi1e6 : ℤ) * (invHiTbl (m + 1) : ℤ)) (by norm_num : (0 : ℤ) < 1000000)
          dsimp only [vTermHi]; linarith only [hdm, hmod]
        exact_mod_cast h1
      have hhi := phi_inv_pow_le_invHiTbl (m + 1)
      have h1 : V c1 c0 ≤ (Vhi1e6 : ℝ) / 1000000 := le_of_lt hVhi_1e6
      have hp := phi_inv_pow_pos (m + 1)
      have hnn : (0 : ℝ) ≤ (Vhi1e6 : ℝ) / 1000000 := by positivity
      have hmul : V c1 c0 * φ⁻¹ ^ (m + 1) ≤ ((Vhi1e6 : ℝ) / 1000000) * ((invHiTbl (m + 1) : ℝ) / 1000000) := by
        by_cases hVn : 0 ≤ V c1 c0
        · exact mul_le_mul h1 hhi (le_of_lt hp) hnn
        · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.mp hVn)) (le_of_lt hp)) (by positivity)
      linarith only [hdiv, hmul]
    have hL_lo : ((K : ℤ) * 618033 + vTermLo) / 1000000 - 1 ≤ L := by
      have hKR : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      have h1 : (((K : ℤ) * 618033 + vTermLo : ℤ) : ℝ) / 1000000 ≤ (L : ℝ) := by
        push_cast; nlinarith only [hL_eq, hvLo_bd, phi_inv_gt_618033, hKR]
      have h2 : ((((K : ℤ) * 618033 + vTermLo) / 1000000 : ℤ) : ℝ) ≤ (((K : ℤ) * 618033 + vTermLo : ℤ) : ℝ) / 1000000 := by
        rw [le_div_iff₀ (by norm_num)]
        have hdm := Int.mul_ediv_add_emod ((K : ℤ) * 618033 + vTermLo) 1000000
        have hmod := Int.emod_nonneg ((K : ℤ) * 618033 + vTermLo) (by norm_num : (1000000 : ℤ) ≠ 0)
        exact_mod_cast (by linarith only [hdm, hmod] : (((K : ℤ) * 618033 + vTermLo) / 1000000) * 1000000 ≤ (K : ℤ) * 618033 + vTermLo)
      have h3 : ((((K : ℤ) * 618033 + vTermLo) / 1000000 - 1 : ℤ) : ℝ) ≤ (L : ℝ) := by
        rw [Int.cast_sub, Int.cast_one]; linarith only [h1, h2]
      exact_mod_cast h3
    have hL_hi : L ≤ ((K : ℤ) * 618034 + vTermHi) / 1000000 + 1 := by
      have hKR : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      have h1 : (L : ℝ) ≤ (((K : ℤ) * 618034 + vTermHi : ℤ) : ℝ) / 1000000 := by
        push_cast; nlinarith only [hL_eq, hvHi_bd, phi_inv_lt_618034, hKR]
      have h2 : (((K : ℤ) * 618034 + vTermHi : ℤ) : ℝ) / 1000000 <
          ((((K : ℤ) * 618034 + vTermHi) / 1000000 + 1 : ℤ) : ℝ) := by
        rw [div_lt_iff₀ (by norm_num)]
        have hdm := Int.mul_ediv_add_emod ((K : ℤ) * 618034 + vTermHi) 1000000
        have hmod := Int.emod_lt_of_pos ((K : ℤ) * 618034 + vTermHi) (by norm_num : (0 : ℤ) < 1000000)
        exact_mod_cast (by linarith only [hdm, hmod] : (K : ℤ) * 618034 + vTermHi < (((K : ℤ) * 618034 + vTermHi) / 1000000 + 1) * 1000000)
      have h3 : (L : ℝ) < ((((K : ℤ) * 618034 + vTermHi) / 1000000 + 1 : ℤ) : ℝ) := lt_of_le_of_lt h1 h2
      have h4 : L < ((K : ℤ) * 618034 + vTermHi) / 1000000 + 1 := by exact_mod_cast h3
      omega
    have hK_eq_Fm : (Fm : ℤ) - (J : ℤ) = (K : ℤ) := by
      have : K ≤ Fm := le_of_lt (by rwa [hfib_Fm])
      simp only [J]; omega
    refine anyIccInt_eq_true _ _ _ (J : ℤ) (by exact_mod_cast hJ_pos) (by exact_mod_cast hJ_le_max) ?_
    rw [hK_eq_Fm]
    refine anyIccInt_eq_true _ _ _ L hL_lo hL_hi ?_
    rw [← hc1_rec, ← hc0_rec]
    exact decide_eq_true_eq.mpr hbi

lemma exc_exact_card_le (n t : ℕ) (hn2 : 2 ≤ n) (hn : n ≤ 400) (ht5 : t ≤ 5) (ht : (n : ℝ) ≤ φ ^ (2 * t + 2)) :
    (ExcSet n).Finite ∧ (ExcSet n).ncard ≤ excCaseAInt n + excCaseBInt n t := by
  obtain ⟨hfin, hdec⟩ := exc_decomp_slices n t hn2 ht
  refine ⟨hfin, ?_⟩
  have hA := excABox_card_le_int n (by omega)
  have hslice : ∀ bp b, ¬ (bp = true ∧ b = true) → ∀ j ∈ Finset.range (t + 1),
      (ExcBSlice n bp b j).ncard ≤ if excBSliceNonemptyInt n bp b j then 1 else 0 := by
    intro bp b hnb j hj
    have hj5 : j ≤ 5 := by have := Finset.mem_range.mp hj; omega
    by_cases hne : (ExcBSlice n bp b j).Nonempty
    · rw [if_pos (excBSlice_nonempty_imp_int n hn2 hn bp b hnb j hj5 hne)]
      exact (excBSlice_card_le_one n bp b j).2
    · have hemp : ExcBSlice n bp b j = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      rw [hemp]; simp
  have hB : ∑ bp ∈ ({false, true} : Finset Bool), ∑ b ∈ ({false, true} : Finset Bool),
      (if bp = true ∧ b = true then 0 else ∑ j ∈ Finset.range (t + 1), (ExcBSlice n bp b j).ncard) ≤
      excCaseBInt n t := by
    have hpair : ({false, true} : Finset Bool) = insert false {true} := rfl
    rw [hpair, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Finset.sum_insert (by decide : false ∉ ({true} : Finset Bool)), Finset.sum_singleton,
      Bool.false_eq_true, false_and, and_false, and_self, ↓reduceIte, add_zero]
    unfold excCaseBInt
    simp only [Finset.sum_add_distrib]
    have h1 := Finset.sum_le_sum (hslice false false (by decide))
    have h2 := Finset.sum_le_sum (hslice false true (by decide))
    have h3 := Finset.sum_le_sum (hslice true false (by decide))
    omega
  omega

/-! ### Stage 4C: Exact and fast pure-integer negative tail bounds -/

def sumRangeNat (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumRangeNat f k + f k

lemma sumRangeNat_eq_sum (f : ℕ → ℕ) (n : ℕ) :
    sumRangeNat f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumRangeNat]
  | succ k ih => rw [sumRangeNat, Finset.sum_range_succ, ih]

def vmaxExact1e6 (n : ℕ) (bp odd : Bool) : ℕ :=
  if odd then n * 618034 + (if bp then 1000000 else 381967)
  else if bp then n * 1000000 - 381966 else n * 1000000 + 618034

def jMax1Int (b_max : ℕ) (bp : Bool) (m : ℕ) : ℕ :=
  let vm := vmaxExact1e6 b_max bp (m % 2 == 1)
  let k := m + 2 - bp.toNat
  let prod := vm * invHiTbl (m + 1)
  if k % 2 = 1 then
    (prod + invHiTbl k * 1000000) / 2236067000000
  else
    let sub := invLoTbl k * 1000000
    if prod ≤ sub then 0 else (prod - sub) / 2236067000000

def unionIccCard (e0 : Bool) (a0 b0 : ℕ) (e1 : Bool) (a1 b1 : ℕ) : ℕ :=
  let c0 := if e0 && decide (a0 ≤ b0) then b0 - a0 + 1 else 0
  let c1 := if e1 && decide (a1 ≤ b1) then b1 - a1 + 1 else 0
  let ov := if e0 && e1 && decide (a0 ≤ b0) && decide (a1 ≤ b1) && decide (max a0 a1 ≤ min b0 b1)
            then min b0 b1 - max a0 a1 + 1 else 0
  c0 + c1 - ov

def s2SliceCardInt (b_max : ℕ) (bp : Bool) (m J : ℕ) : ℕ :=
  let vm := vmaxExact1e6 b_max bp (m % 2 == 1)
  let Fm := fibTbl (m + 2 - bp.toNat)
  let Fm4 := fibTbl (m + 4 - bp.toNat)
  let Xhi : ℕ := vm * invHiTbl (m + 3) / 1000000 + 1
  let K2 := Fm4 - J
  let loK : ℕ := if K2 * 381966 < Xhi then 0 else (K2 * 381966 - Xhi) / 1000000 + 1
  let lhs1 := 3000000 * Fm + 1000000
  let rhs1 := 3 * 2618033 * J
  if lhs1 < rhs1 then 0
  else
    let hiK1 := (lhs1 - rhs1) / 3000000
    let lhs2 := 2618034 * K2
    let rhs2 := phiLoTbl (m + 4 - bp.toNat)
    if lhs2 < rhs2 then 0
    else
      let hiK2 := (lhs2 - rhs2) / 1000000
      let hiK := min hiK1 hiK2
      if 2 ≤ m ∧ K2 = 0 then 0
      else
        let hiK' := if 2 ≤ m then min hiK ((K2 - 1) / 3) else hiK
        if hiK' < loK then 0 else hiK' - loK + 1

def s2JmaxInt (b_max : ℕ) (bp : Bool) (m : ℕ) : ℕ :=
  let vm := vmaxExact1e6 b_max bp (m % 2 == 1)
  let Fm := fibTbl (m + 2 - bp.toNat)
  let Fm4 := fibTbl (m + 4 - bp.toNat)
  let Xhi : ℕ := vm * invHiTbl (m + 3) / 1000000 + 1
  let k4 := m + 4 - bp.toNat
  let j1 := if k4 % 2 = 1 then (Xhi + invHiTbl k4) / 2236067
            else if Xhi ≤ invLoTbl k4 then 0 else (Xhi - invLoTbl k4) / 2236067
  let j2 := (3 * Fm + 1) * 1000000 / (3 * 2618033)
  min j1 (min j2 Fm4)

def tailS2BpMInt (b_max : ℕ) (bp : Bool) (m : ℕ) : ℕ :=
  sumRangeNat (fun i => s2SliceCardInt b_max bp m (i + 1)) (s2JmaxInt b_max bp m)

def tailS1FastMInt (b_max m : ℕ) : ℕ :=
  let j0 := jMax1Int b_max false m
  let f0 := fibTbl (m + 2)
  let j1 := jMax1Int b_max true m
  let f1 := fibTbl (m + 1)
  unionIccCard (decide (1 ≤ j0 ∧ 1 ≤ f0)) (f0 - j0) (f0 - 1)
               (decide (1 ≤ j1 ∧ 1 ≤ f1)) (f1 - j1) (f1 - 1)

def tailFastInt (b_max M : ℕ) : ℕ :=
  sumRangeNat (fun m => tailS1FastMInt b_max m + tailS2BpMInt b_max false m + tailS2BpMInt b_max true m) M

def hasValidLS1 (n : ℕ) (bp : Bool) (m K : ℕ) : Bool :=
  if m = 0 then
    decide (fibTbl (4 - bp.toNat) * 1618033 < vmaxExact1e6 n bp false)
  else
    let vm := vmaxExact1e6 n bp (m % 2 == 1)
    let numLo : ℤ := (phiLoTbl (m + 2 - bp.toNat) : ℤ) - 1618034 * (K : ℤ)
    let lLo1 : ℤ := if 0 < numLo then (numLo + 999999) / 1000000 else numLo / 1000000
    let lLo2 : ℤ := (fibTbl (m + 4 - bp.toNat) : ℤ) - 2 * (K : ℤ)
    let lLo3 : ℤ := if 2 ≤ m then (K : ℤ) + 1 else 0
    let lHi : ℤ := ((K : ℤ) * 618034 + ((vm * invHiTbl (m + 1) / 1000000 : ℕ) : ℤ) + 1) / 1000000
    decide (max lLo1 (max lLo2 lLo3) ≤ lHi)

def countIccNat (f : ℕ → Bool) (lo hi : ℕ) : ℕ :=
  if hi < lo then 0
  else sumRangeNat (fun i => if f (lo + i) then 1 else 0) (hi - lo + 1)

def tailS1ExactMInt (n m : ℕ) : ℕ :=
  let j0 := jMax1Int n false m
  let f0 := fibTbl (m + 2)
  let j1 := jMax1Int n true m
  let f1 := fibTbl (m + 1)
  let lo0 := f0 - j0
  let lo1 := f1 - j1
  let c0 := if 1 ≤ j0 ∧ 1 ≤ f0 then countIccNat (fun K => hasValidLS1 n false m K) lo0 (f0 - 1) else 0
  let c1 := if 1 ≤ j1 ∧ 1 ≤ f1 then
      countIccNat (fun K => hasValidLS1 n true m K && !(decide (1 ≤ j0 ∧ lo0 ≤ K ∧ K < f0) && hasValidLS1 n false m K))
        lo1 (f1 - 1)
    else 0
  c0 + c1

def tailExactInt (n M : ℕ) : ℕ :=
  sumRangeNat (fun m => tailS1ExactMInt n m + tailS2BpMInt n false m + tailS2BpMInt n true m) M

lemma abs_V_lt_vmaxExact (n b_max : ℕ) (hn : 2 ≤ n) (hnb : n ≤ b_max) (ap bp : Bool) (c1 c0 : ℤ)
    (hreach : Reachable n (ap, bp, c1, c0)) (hU : U c1 c0 ≤ uLo bp) {m K : ℕ}
    (hacc : (m, K) ∈ AccSet bp c1 c0) :
    |V c1 c0| < (vmaxExact1e6 b_max bp (m % 2 == 1) : ℝ) / 1000000 := by
  have hVb := reachable_VBounds n (by omega) hreach
  have hpar := tail_parity_and_J hU hacc
  have hnR : (n : ℝ) ≤ (b_max : ℝ) := by exact_mod_cast hnb
  have hb0 : (0 : ℝ) ≤ (b_max : ℝ) := Nat.cast_nonneg b_max
  have hb2 : 2 ≤ b_max := by omega
  by_cases hmod : m % 2 = 1
  · have hodd : Odd m := Nat.odd_iff.mpr hmod
    have hVneg : V c1 c0 < 0 := hpar.2.1.mp hodd
    rw [abs_of_neg hVneg]
    have hcond : (m % 2 == 1) = true := by simp [hmod]
    rw [hcond]
    unfold vmaxExact1e6
    simp only [↓reduceIte]
    have hlo : vLo n false bp ≤ vLo n ap bp := by
      cases ap <;> cases bp <;> simp only [vLo] <;>
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n <;>
        nlinarith only [this, phi_inv_pos, sq_nonneg φ⁻¹]
    have hlt : -V c1 c0 < -vLo n false bp := by linarith only [hVb.1, hlo]
    cases bp
    · simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [vLo] at hlt
      push_cast
      nlinarith only [hlt, hnR, hb0, phi_inv_lt_618034, phi_inv_sq_lt_381967]
    · simp only [↓reduceIte]
      simp only [vLo] at hlt
      push_cast
      nlinarith only [hlt, hnR, hb0, phi_inv_lt_618034]
  · have heven : Even m := Nat.even_iff.mpr (by omega)
    have hVpos : 0 < V c1 c0 := hpar.1.mp heven
    rw [abs_of_pos hVpos]
    have hcond : (m % 2 == 1) = false := by simp [hmod]
    rw [hcond]
    unfold vmaxExact1e6
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hhi : vHi n ap bp ≤ vHi n true bp := by
      cases ap <;> cases bp <;> simp only [vHi] <;>
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n <;>
        nlinarith only [this, phi_inv_sq, phi_inv_pos, phi_inv_lt_one]
    have hlt : V c1 c0 < vHi n true bp := by linarith only [hVb.2, hhi]
    cases bp
    · simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [vHi] at hlt
      push_cast
      nlinarith only [hlt, hnR, phi_inv_lt_618034]
    · simp only [↓reduceIte]
      simp only [vHi] at hlt
      have hsub : ((b_max * 1000000 - 381966 : ℕ) : ℝ) = (b_max : ℝ) * 1000000 - 381966 := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      rw [hsub]
      nlinarith only [hlt, hnR, phi_inv_sq_gt_381966]

lemma tail_J_exact_le_jMax1 (n b_max : ℕ) (hn : 2 ≤ n) (hnb : n ≤ b_max) (ap bp : Bool) (c1 c0 : ℤ)
    (hreach : Reachable n (ap, bp, c1, c0)) (hU : U c1 c0 ≤ uLo bp) {m K : ℕ}
    (hacc : (m, K) ∈ AccSet bp c1 c0) :
    Nat.fib (m + 2 - bp.toNat) - K ≤ jMax1Int b_max bp m := by
  obtain ⟨hlt, _, hbin⟩ := accSet_spec hacc
  have hpar := tail_parity_and_J hU hacc
  have hU_pow : U c1 c0 * φ ^ (m + 1) ≤ -φ ^ (m + 2 - bp.toNat) := by
    cases bp
    · simp only [uLo, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.sub_zero] at hU ⊢
      have : φ ^ (m + 2) = φ * φ ^ (m + 1) := by rw [pow_succ]; ring
      nlinarith only [hU, this, phi_pow_pos (m + 1)]
    · simp only [uLo, ↓reduceIte, Bool.toNat_true] at hU ⊢
      rw [show m + 2 - 1 = m + 1 by omega]
      nlinarith only [hU, phi_pow_pos (m + 1)]
  have hfib : (Nat.fib (m + 2 - bp.toNat) : ℝ) * Real.sqrt 5 =
      φ ^ (m + 2 - bp.toNat) - ψ ^ (m + 2 - bp.toNat) := by
    rw [Real.coe_fib_eq, div_mul_cancel₀ _ sqrt5_ne_zero]
  set J := Nat.fib (m + 2 - bp.toNat) - K
  have hJ_pos : 1 ≤ J := by omega
  have hJ_cast : (J : ℝ) = (Nat.fib (m + 2 - bp.toNat) : ℝ) - (K : ℝ) := Nat.cast_sub (le_of_lt hlt)
  have hnegVpsi : -V c1 c0 * ψ ^ (m + 1) = |V c1 c0| * φ⁻¹ ^ (m + 1) := by
    rw [psi_pow_eq]
    by_cases hmod : m % 2 = 1
    · have hodd : Odd m := Nat.odd_iff.mpr hmod
      have hVneg : V c1 c0 < 0 := hpar.2.1.mp hodd
      have hsign : (-1 : ℝ) ^ (m + 1) = 1 := by rcases hodd with ⟨k, rfl⟩; simp [pow_add, pow_mul]
      rw [hsign, abs_of_neg hVneg]; ring
    · have heven : Even m := Nat.even_iff.mpr (by omega)
      have hVpos : 0 < V c1 c0 := hpar.1.mp heven
      have hsign : (-1 : ℝ) ^ (m + 1) = -1 := by rw [pow_succ, heven.neg_one_pow]; ring
      rw [hsign, abs_of_pos hVpos]; ring
  have hmain : Real.sqrt 5 * (J : ℝ) ≤ |V c1 c0| * φ⁻¹ ^ (m + 1) - ψ ^ (m + 2 - bp.toNat) := by
    rw [hJ_cast]; linarith only [hbin, hU_pow, hfib, hnegVpsi]
  have hV_lt := abs_V_lt_vmaxExact n b_max hn hnb ap bp c1 c0 hreach hU hacc
  set vm := vmaxExact1e6 b_max bp (m % 2 == 1)
  have hprod_lt : |V c1 c0| * φ⁻¹ ^ (m + 1) < ((vm * invHiTbl (m + 1) : ℕ) : ℝ) / 1000000000000 := by
    have hhi := phi_inv_pow_le_invHiTbl (m + 1)
    have hp := phi_inv_pow_pos (m + 1)
    have h1 : |V c1 c0| * φ⁻¹ ^ (m + 1) < ((vm : ℝ) / 1000000) * φ⁻¹ ^ (m + 1) :=
      mul_lt_mul_of_pos_right hV_lt hp
    have h2 : ((vm : ℝ) / 1000000) * φ⁻¹ ^ (m + 1) ≤ ((vm : ℝ) / 1000000) * ((invHiTbl (m + 1) : ℝ) / 1000000) :=
      mul_le_mul_of_nonneg_left hhi (by positivity)
    rw [Nat.cast_mul]; linarith only [h1, h2]
  have hs5 := sqrt5_gt_2236067
  have hJR_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ_pos
  unfold jMax1Int
  dsimp only
  set k := m + 2 - bp.toNat
  change Real.sqrt 5 * (J : ℝ) ≤ |V c1 c0| * φ⁻¹ ^ (m + 1) - ψ ^ k at hmain
  push_cast at hprod_lt
  split_ifs with hk hle
  · rw [Nat.le_div_iff_mul_le (by norm_num)]
    have hpsi_bd : -ψ ^ k ≤ (invHiTbl k : ℝ) / 1000000 := by
      rw [psi_pow_eq]
      have hodd : (-1 : ℝ) ^ k = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hk)
      rw [hodd]; have := phi_inv_pow_le_invHiTbl k; linarith only [this]
    have hJR : (J : ℝ) * 2236067000000 < (((vm * invHiTbl (m + 1) + invHiTbl k * 1000000 : ℕ) : ℝ)) := by
      rw [Nat.cast_add, Nat.cast_mul]; push_cast
      nlinarith only [hmain, hprod_lt, hpsi_bd, hs5, hJR_pos]
    have : J * 2236067000000 < vm * invHiTbl (m + 1) + invHiTbl k * 1000000 := by exact_mod_cast hJR
    exact le_of_lt this
  · exfalso
    have hpsi_bd : -ψ ^ k ≤ -(invLoTbl k : ℝ) / 1000000 := by
      rw [psi_pow_eq]
      have heven : (-1 : ℝ) ^ k = 1 := Even.neg_one_pow (Nat.even_iff.mpr (by omega))
      rw [heven]; have := invLoTbl_le_phi_inv_pow k; linarith only [this]
    have hleR : ((vm * invHiTbl (m + 1) : ℕ) : ℝ) ≤ ((invLoTbl k * 1000000 : ℕ) : ℝ) := by exact_mod_cast hle
    rw [Nat.cast_mul] at hleR; push_cast at hleR
    nlinarith only [hmain, hprod_lt, hpsi_bd, hleR, hs5, hJR_pos]
  · rw [Nat.le_div_iff_mul_le (by norm_num)]
    have hpsi_bd : -ψ ^ k ≤ -(invLoTbl k : ℝ) / 1000000 := by
      rw [psi_pow_eq]
      have heven : (-1 : ℝ) ^ k = 1 := Even.neg_one_pow (Nat.even_iff.mpr (by omega))
      rw [heven]; have := invLoTbl_le_phi_inv_pow k; linarith only [this]
    have hsubR : (((vm * invHiTbl (m + 1) - invLoTbl k * 1000000 : ℕ) : ℝ)) =
        ((vm * invHiTbl (m + 1) : ℕ) : ℝ) - ((invLoTbl k * 1000000 : ℕ) : ℝ) :=
      Nat.cast_sub (le_of_not_ge hle)
    have hJR : (J : ℝ) * 2236067000000 < (((vm * invHiTbl (m + 1) - invLoTbl k * 1000000 : ℕ) : ℝ)) := by
      rw [hsubR, Nat.cast_mul]; push_cast
      nlinarith only [hmain, hprod_lt, hpsi_bd, hs5, hJR_pos]
    have : J * 2236067000000 < vm * invHiTbl (m + 1) - invLoTbl k * 1000000 := by exact_mod_cast hJR
    exact le_of_lt this

lemma min_len_L_gt_K {bp : Bool} {c1 c0 : ℤ} {m K : ℕ} (hm2 : 2 ≤ m)
    (hU : U c1 c0 ≤ uLo bp) (hacc : (m, K) ∈ AccSet bp c1 c0)
    (hmin : ∀ m' K', (m', K') ∈ AccSet bp c1 c0 → m ≤ m') :
    (K : ℤ) + 1 ≤ -((Nat.fib m : ℤ) * c1 + (Nat.fib (m - 1) : ℤ) * c0) := by
  set L : ℤ := -((Nat.fib m : ℤ) * c1 + (Nat.fib (m - 1) : ℤ) * c0)
  obtain ⟨hKlt, hKeq, _⟩ := accSet_spec hacc
  have hUV := excBSlice_real_U_V_eq m (by omega) c1 c0
  have hKz : -((Nat.fib (m + 1) : ℤ) * c1 + (Nat.fib m : ℤ) * c0) = (K : ℤ) := by linarith only [hKeq]
  dsimp only at hUV
  rw [hKz] at hUV
  simp only [Int.cast_natCast] at hUV
  -- Step 1: L ≥ φ^(m+2-bp) - φ * K
  have hL_ge : φ ^ (m + 2 - bp.toNat) - φ * (K : ℝ) ≤ (L : ℝ) := by
    have h1 : φ ^ (m + 1 - bp.toNat) ≤ (K : ℝ) + φ⁻¹ * (L : ℝ) := by
      have hU' : φ ^ (1 - bp.toNat) ≤ -U c1 c0 := by
        cases bp <;> simp only [uLo, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Bool.toNat_true,
          Nat.sub_zero, Nat.sub_self, pow_one, pow_zero] at hU ⊢ <;> linarith only [hU]
      rw [hUV.1] at hU'
      have hmul := mul_le_mul_of_nonneg_right hU' (le_of_lt (phi_pow_pos m))
      have hl : φ ^ (1 - bp.toNat) * φ ^ m = φ ^ (m + 1 - bp.toNat) := by
        rw [← pow_add]; congr 1; cases bp <;> simp <;> omega
      have hr : -(-φ⁻¹ ^ m * ((K : ℝ) + φ⁻¹ * (L : ℝ))) * φ ^ m = (K : ℝ) + φ⁻¹ * (L : ℝ) := by
        calc _ = (φ ^ m * φ⁻¹ ^ m) * ((K : ℝ) + φ⁻¹ * (L : ℝ)) := by ring
          _ = (K : ℝ) + φ⁻¹ * (L : ℝ) := by rw [phi_pow_mul_inv, one_mul]
      linarith only [hmul, hl, hr]
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt phi_pos)
    have hl : φ * φ ^ (m + 1 - bp.toNat) = φ ^ (m + 2 - bp.toNat) := by
      have : m + 2 - bp.toNat = (m + 1 - bp.toNat) + 1 := by cases bp <;> simp <;> omega
      rw [this, pow_succ]; ring
    have hr : φ * ((K : ℝ) + φ⁻¹ * (L : ℝ)) = φ * (K : ℝ) + (L : ℝ) := by
      calc _ = φ * (K : ℝ) + (φ * φ⁻¹) * (L : ℝ) := by ring
        _ = φ * (K : ℝ) + (L : ℝ) := by rw [phi_mul_inv, one_mul]
    linarith only [hmul, hl, hr]
  -- Step 2: K < φ * L
  have hK_lt_phiL : (K : ℝ) < φ * (L : ℝ) := by
    have hfib : (Nat.fib (m + 2 - bp.toNat) : ℝ) * Real.sqrt 5 =
        φ ^ (m + 2 - bp.toNat) - ψ ^ (m + 2 - bp.toNat) := by
      rw [Real.coe_fib_eq, div_mul_cancel₀ _ sqrt5_ne_zero]
    have hpsi : |ψ ^ (m + 2 - bp.toNat)| ≤ φ⁻¹ ^ 3 :=
      pow_abs_psi_le 3 (m + 2 - bp.toNat) (by cases bp <;> simp <;> omega)
    have hpsi_lo : -ψ ^ (m + 2 - bp.toNat) ≤ φ⁻¹ ^ 3 := by have := (abs_le.mp hpsi).1; linarith only [this]
    have hK_le : (K : ℝ) + 1 ≤ (Nat.fib (m + 2 - bp.toNat) : ℝ) := by exact_mod_cast hKlt
    have hKs5 : Real.sqrt 5 * (K : ℝ) < φ ^ (m + 2 - bp.toNat) := by
      have hphi3 : φ⁻¹ ^ 3 < 1 := by
        have := pow_le_one₀ (le_of_lt phi_inv_pos) (le_of_lt phi_inv_lt_one) (n := 2)
        have : φ⁻¹ ^ 3 = φ⁻¹ * φ⁻¹ ^ 2 := by ring
        nlinarith only [this, phi_inv_pos, phi_inv_lt_one]
      nlinarith only [hK_le, hfib, hpsi_lo, hphi3, sqrt5_gt_two]
    have hmul := mul_le_mul_of_nonneg_left hL_ge (le_of_lt phi_pos)
    have h1 : φ * (φ ^ (m + 2 - bp.toNat) - φ * (K : ℝ)) =
        φ * (φ ^ (m + 2 - bp.toNat) - Real.sqrt 5 * (K : ℝ)) + (K : ℝ) := by
      have hsq := phi_sq_eq; have hadd := phi_add_inv; have hsub := phi_sub_inv
      have hid : φ * Real.sqrt 5 - φ ^ 2 = 1 := by nlinarith only [hsq, hadd, hsub]
      linear_combination (K : ℝ) * hid
    nlinarith only [hmul, h1, hKs5, phi_pos]
  -- Step 3: Suppose L ≤ K for contradiction!
  by_contra hle
  push Not at hle
  have hL_pos : 0 < L := by
    have hKR : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have : (0 : ℝ) < (L : ℝ) := by nlinarith only [hK_lt_phiL, hKR, phi_pos]
    exact_mod_cast this
  set k := m - bp.toNat
  have hk1 : 1 ≤ k := by cases bp <;> simp [k] <;> omega
  have hk2 : m + 2 - bp.toNat = k + 2 := by cases bp <;> simp [k] <;> omega
  have hKL_lt_Fk : ((K : ℤ) - L : ℝ) < (Nat.fib k : ℝ) := by
    have hL_gt : φ⁻¹ * (K : ℝ) < (L : ℝ) := by
      have := mul_lt_mul_of_pos_left hK_lt_phiL phi_inv_pos
      have hr : φ⁻¹ * (φ * (L : ℝ)) = (L : ℝ) := by rw [← mul_assoc, mul_comm φ⁻¹ φ, phi_mul_inv, one_mul]
      linarith only [this, hr]
    have hdiff1 : (K : ℝ) - (L : ℝ) < (K : ℝ) * φ⁻¹ ^ 2 := by
      have hsq := phi_inv_sq
      nlinarith only [hL_gt, hsq]
    have hK_le : (K : ℝ) ≤ (Nat.fib (k + 2) : ℝ) - 1 := by
      rw [hk2] at hKlt
      have : (K : ℝ) + 1 ≤ (Nat.fib (k + 2) : ℝ) := by exact_mod_cast hKlt
      linarith only [this]
    have hfib_diff : (Nat.fib (k + 2) : ℝ) * φ⁻¹ ^ 2 - (Nat.fib k : ℝ) =
        ψ ^ k * (1 - φ⁻¹ ^ 4) / Real.sqrt 5 := by
      rw [Real.coe_fib_eq, Real.coe_fib_eq]
      have h1 : φ ^ (k + 2) * φ⁻¹ ^ 2 = φ ^ k := by
        rw [pow_add]; calc φ ^ k * φ ^ 2 * φ⁻¹ ^ 2 = φ ^ k * (φ ^ 2 * φ⁻¹ ^ 2) := by ring
          _ = φ ^ k := by rw [phi_pow_mul_inv, mul_one]
      have h2 : ψ ^ (k + 2) = ψ ^ k * φ⁻¹ ^ 2 := by
        rw [pow_add, psi_pow_eq 2]; norm_num
      have hnum : (φ ^ (k + 2) - ψ ^ (k + 2)) * φ⁻¹ ^ 2 - (φ ^ k - ψ ^ k) = ψ ^ k * (1 - φ⁻¹ ^ 4) := by
        rw [sub_mul, h1, h2]; ring
      rw [div_mul_eq_mul_div, ← sub_div, hnum]
    have hpsi_k : |ψ ^ k| ≤ φ⁻¹ := by
      simpa using pow_abs_psi_le 1 k hk1
    have hpsi_le : ψ ^ k ≤ φ⁻¹ := (abs_le.mp hpsi_k).2
    have h1m4 : 0 < 1 - φ⁻¹ ^ 4 := by
      have : φ⁻¹ ^ 4 < 1 := pow_lt_one₀ (le_of_lt phi_inv_pos) phi_inv_lt_one (by norm_num)
      linarith only [this]
    have hdiv_lt : ψ ^ k * (1 - φ⁻¹ ^ 4) / Real.sqrt 5 < φ⁻¹ ^ 2 := by
      rw [div_lt_iff₀ sqrt5_pos]
      have h1 : ψ ^ k * (1 - φ⁻¹ ^ 4) ≤ φ⁻¹ := by
        have hp4 : 0 ≤ φ⁻¹ ^ 4 := by positivity
        nlinarith only [hpsi_le, h1m4, phi_inv_pos, hp4]
      have h2 : φ⁻¹ < φ⁻¹ ^ 2 * Real.sqrt 5 := by
        have hsq := phi_inv_sq; have hadd := phi_add_inv
        have hid : φ⁻¹ * Real.sqrt 5 = 1 + φ⁻¹ ^ 2 := by
          have := congrArg (fun x => φ⁻¹ * x) hadd
          rw [mul_add, mul_comm φ⁻¹ φ, phi_mul_inv] at this
          linarith only [this]
        have h3 : φ⁻¹ ^ 2 * Real.sqrt 5 = φ⁻¹ * (φ⁻¹ * Real.sqrt 5) := by ring
        rw [h3, hid]
        nlinarith only [phi_inv_pos, phi_inv_sq, sq_pos_of_pos phi_inv_pos]
      linarith only [h1, h2]
    have hK_mul : (K : ℝ) * φ⁻¹ ^ 2 ≤ ((Nat.fib (k + 2) : ℝ) - 1) * φ⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_right hK_le (sq_nonneg _)
    push_cast; linarith only [hdiff1, hK_mul, hfib_diff, hdiv_lt]
  have hKL_lt_FkZ : (K : ℤ) - L < (Nat.fib k : ℤ) := by exact_mod_cast hKL_lt_Fk
  have hA_m2 : (Nat.fib (m - 1) : ℤ) * c1 + (Nat.fib (m - 2) : ℤ) * c0 = L - (K : ℤ) := by
    have hf1 : (Nat.fib (m + 1) : ℤ) = (Nat.fib m : ℤ) + (Nat.fib (m - 1) : ℤ) := by
      have : Nat.fib (m - 1 + 2) = Nat.fib (m - 1) + Nat.fib (m - 1 + 1) := Nat.fib_add_two
      rw [show m - 1 + 2 = m + 1 by omega, show m - 1 + 1 = m by omega] at this; omega
    have hf2 : (Nat.fib m : ℤ) = (Nat.fib (m - 1) : ℤ) + (Nat.fib (m - 2) : ℤ) := by
      have : Nat.fib (m - 2 + 2) = Nat.fib (m - 2) + Nat.fib (m - 2 + 1) := Nat.fib_add_two
      rw [show m - 2 + 2 = m by omega, show m - 2 + 1 = m - 1 by omega] at this; omega
    have hL_def : -((Nat.fib m : ℤ) * c1 + (Nat.fib (m - 1) : ℤ) * c0) = L := rfl
    linear_combination hKeq + hL_def - c1 * hf1 - c0 * hf2
  by_cases hm2_eq : m = 2
  · subst hm2_eq
    have hFk1 : Nat.fib k = 1 := by cases bp <;> simp [k] <;> decide
    have hKL0 : (K : ℤ) = L := by omega
    have hc10 : c1 = 0 := by simp [Nat.fib_one, Nat.fib_zero] at hA_m2; omega
    have hmem0 : (0, 0) ∈ AccSet bp c1 c0 := Or.inl ⟨rfl, rfl, hc10⟩
    have := hmin 0 0 hmem0
    omega
  · have hm3 : 3 ≤ m := by omega
    have hmem : (m - 2, ((K : ℤ) - L).toNat) ∈ AccSet bp c1 c0 := by
      refine Or.inr ⟨by omega, ?_, ?_⟩
      · have hidx : m - 2 + 2 - bp.toNat = k := by simp [k]; omega
        rw [hidx]; omega
      · have hidx1 : m - 2 + 1 = m - 1 := by omega
        rw [hidx1, hA_m2]; omega
    have := hmin (m - 2) ((K : ℤ) - L).toNat hmem
    omega

lemma unionIccCard_eq (e0 : Bool) (a0 b0 : ℕ) (e1 : Bool) (a1 b1 : ℕ) :
    ((if e0 then Finset.Icc a0 b0 else ∅) ∪ (if e1 then Finset.Icc a1 b1 else ∅)).card =
      unionIccCard e0 a0 b0 e1 a1 b1 := by
  unfold unionIccCard
  cases e0 <;> cases e1
  · simp
  · simp only [Bool.false_eq_true, ↓reduceIte, Finset.empty_union, Bool.true_and, Bool.false_and,
      Nat.sub_zero, zero_add]
    by_cases h : a1 ≤ b1
    · simp [h, Nat.card_Icc]; omega
    · simp [h, Finset.Icc_eq_empty h]
  · simp only [Bool.false_eq_true, ↓reduceIte, Finset.union_empty, Bool.true_and, Bool.and_false,
      Bool.false_and, Nat.sub_zero, add_zero]
    by_cases h : a0 ≤ b0
    · simp [h, Nat.card_Icc]; omega
    · simp [h, Finset.Icc_eq_empty h]
  · simp only [↓reduceIte, Bool.true_and]
    have hinter : Finset.Icc a0 b0 ∩ Finset.Icc a1 b1 = Finset.Icc (max a0 a1) (min b0 b1) := by
      ext x; simp only [Finset.mem_inter, Finset.mem_Icc, max_le_iff, le_min_iff]; tauto
    rw [Finset.card_union, hinter]
    by_cases h0 : a0 ≤ b0 <;> by_cases h1 : a1 ≤ b1 <;> by_cases hov : max a0 a1 ≤ min b0 b1
    · simp [h0, h1, hov, Nat.card_Icc]; omega
    · simp [h0, h1, hov, Nat.card_Icc, Finset.Icc_eq_empty hov]; omega
    · simp [h0, h1, hov, Nat.card_Icc, Finset.Icc_eq_empty h1, Finset.Icc_eq_empty (by omega : ¬ max a0 a1 ≤ min b0 b1)]; omega
    · simp [h0, h1, hov, Nat.card_Icc, Finset.Icc_eq_empty h1, Finset.Icc_eq_empty hov]; omega
    · simp [h0, h1, hov, Nat.card_Icc, Finset.Icc_eq_empty h0, Finset.Icc_eq_empty (by omega : ¬ max a0 a1 ≤ min b0 b1)]; omega
    · simp [h0, h1, hov, Nat.card_Icc, Finset.Icc_eq_empty h0, Finset.Icc_eq_empty hov]; omega
    · simp [h0, h1, hov, Finset.Icc_eq_empty h0, Finset.Icc_eq_empty h1, Finset.Icc_eq_empty (by omega : ¬ max a0 a1 ≤ min b0 b1)]
    · simp [h0, h1, hov, Finset.Icc_eq_empty h0, Finset.Icc_eq_empty h1, Finset.Icc_eq_empty hov]

lemma countIccNat_eq_card (f : ℕ → Bool) (lo hi : ℕ) :
    countIccNat f lo hi = ((Finset.Icc lo hi).filter (fun x => f x = true)).card := by
  unfold countIccNat
  by_cases hlt : hi < lo
  · rw [if_pos hlt, Finset.Icc_eq_empty (by omega)]; simp
  · rw [if_neg hlt, sumRangeNat_eq_sum]
    rw [Finset.card_eq_sum_ones]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun i _ => lo + i) ?_ ?_ ?_ ?_
    · intro i hi'; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hi' ⊢
      exact ⟨⟨by omega, by omega⟩, hi'.2⟩
    · intro a _ b _ h; omega
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_Icc] at hx
      exact ⟨x - lo, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        by rw [show lo + (x - lo) = x by omega]; exact hx.2⟩, by omega⟩
    · intro i _; rfl

set_option maxHeartbeats 800000 in
lemma tail_s2_card_le_int (n b_max M : ℕ) (hn : 2 ≤ n) (hnb : n ≤ b_max) (hM26 : M ≤ 26)
    (hM : ((n : ℝ) + 1) * φ⁻¹ ^ (M + 1) + 1 < Real.sqrt 5) :
    let Q := {q : State | Reachable n q ∧ Live n q ∧ U q.2.2.1 q.2.2.2 ≤ uLo q.2.1}
    let Q2 := {q ∈ Q | ¬ (AccSet q.2.1 q.2.2.1 q.2.2.2).Subsingleton}
    (Lang n '' Q2).Finite ∧
    (Lang n '' Q2).ncard ≤ ∑ m ∈ Finset.range M, (tailS2BpMInt b_max false m + tailS2BpMInt b_max true m) := by
  classical
  intro Q Q2
  have hn0 : 0 < n := by omega
  have hQ_acc_ne : ∀ q ∈ Q, ∃ m K, (m, K) ∈ AccSet q.2.1 q.2.2.1 q.2.2.2 := by
    rintro ⟨ap, bp, c1, c0⟩ ⟨hreach, ⟨w, hw⟩, hU⟩
    have hVb := reachable_VBounds n hn0 hreach
    have hiff := (tail_lang_mem_iff n hn ap bp c1 c0 hU
      (lt_of_le_of_lt (vLo_universal n ap bp) hVb.1)
      (lt_of_lt_of_le hVb.2 (vHi_universal n ap bp)) w).mp hw
    exact ⟨w.length, value (w.map Prod.snd), hiff.2.2.2⟩
  set S2Fin : Bool → ℕ → Finset (ℕ × ℕ) := fun bp m =>
    (Finset.Icc 1 (s2JmaxInt b_max bp m)).biUnion fun J =>
      let vm := vmaxExact1e6 b_max bp (m % 2 == 1)
      let Fm := fibTbl (m + 2 - bp.toNat)
      let Fm4 := fibTbl (m + 4 - bp.toNat)
      let Xhi : ℕ := vm * invHiTbl (m + 3) / 1000000 + 1
      let K2 := Fm4 - J
      let loK : ℕ := if K2 * 381966 < Xhi then 0 else (K2 * 381966 - Xhi) / 1000000 + 1
      let lhs1 := 3000000 * Fm + 1000000
      let rhs1 := 3 * 2618033 * J
      if lhs1 < rhs1 then ∅
      else
        let hiK1 := (lhs1 - rhs1) / 3000000
        let lhs2 := 2618034 * K2
        let rhs2 := phiLoTbl (m + 4 - bp.toNat)
        if lhs2 < rhs2 then ∅
        else
          let hiK2 := (lhs2 - rhs2) / 1000000
          let hiK := min hiK1 hiK2
          if 2 ≤ m ∧ K2 = 0 then ∅
          else
            let hiK' := if 2 ≤ m then min hiK ((K2 - 1) / 3) else hiK
            (Finset.Icc loK hiK').map ⟨fun K => (K, J), fun _ _ h => (Prod.mk.inj h).1⟩
  have hS2Fin_card : ∀ bp m, (S2Fin bp m).card ≤ tailS2BpMInt b_max bp m := by
    intro bp m
    unfold tailS2BpMInt
    rw [sumRangeNat_eq_sum]
    have h1 : (S2Fin bp m).card ≤ ∑ J ∈ Finset.Icc 1 (s2JmaxInt b_max bp m), s2SliceCardInt b_max bp m J := by
      refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun J _ => ?_)
      unfold s2SliceCardInt
      dsimp only
      by_cases h1 : 3000000 * fibTbl (m + 2 - bp.toNat) + 1000000 < 3 * 2618033 * J
      · rw [if_pos h1, if_pos h1]; simp
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : 2618034 * (fibTbl (m + 4 - bp.toNat) - J) < phiLoTbl (m + 4 - bp.toNat)
        · rw [if_pos h2, if_pos h2]; simp
        · rw [if_neg h2, if_neg h2]
          by_cases h3 : 2 ≤ m ∧ fibTbl (m + 4 - bp.toNat) - J = 0
          · rw [if_pos h3, if_pos h3]; simp
          · rw [if_neg h3, if_neg h3, Finset.card_map, Nat.card_Icc]
            set loK : ℕ := if (fibTbl (m + 4 - bp.toNat) - J) * 381966 <
                vmaxExact1e6 b_max bp (m % 2 == 1) * invHiTbl (m + 3) / 1000000 + 1 then 0
              else ((fibTbl (m + 4 - bp.toNat) - J) * 381966 -
                (vmaxExact1e6 b_max bp (m % 2 == 1) * invHiTbl (m + 3) / 1000000 + 1)) / 1000000 + 1
            set hiK' : ℕ := if 2 ≤ m then
                min (min ((3000000 * fibTbl (m + 2 - bp.toNat) + 1000000 - 3 * 2618033 * J) / 3000000)
                  ((2618034 * (fibTbl (m + 4 - bp.toNat) - J) - phiLoTbl (m + 4 - bp.toNat)) / 1000000))
                  ((fibTbl (m + 4 - bp.toNat) - J - 1) / 3)
              else
                min ((3000000 * fibTbl (m + 2 - bp.toNat) + 1000000 - 3 * 2618033 * J) / 3000000)
                  ((2618034 * (fibTbl (m + 4 - bp.toNat) - J) - phiLoTbl (m + 4 - bp.toNat)) / 1000000)
            by_cases hlt : hiK' < loK
            · rw [if_pos hlt]; omega
            · rw [if_neg hlt]; omega
    refine le_trans h1 ?_
    refine le_of_eq (Finset.sum_bij (fun J _ => J - 1) ?_ ?_ ?_ ?_)
    · intro J hJ; simp only [Finset.mem_Icc, Finset.mem_range] at hJ ⊢; omega
    · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
    · intro i hi; simp only [Finset.mem_range] at hi
      exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro J hJ; simp only [Finset.mem_Icc] at hJ; congr 1; omega
  set U2 : Finset (Bool × ℕ × ℕ × ℕ) :=
    ({false, true} : Finset Bool).biUnion fun bp =>
      (Finset.range M).biUnion fun m =>
        (S2Fin bp m).map ⟨fun p => (bp, m, p.1, p.2), fun _ _ h => by
          rcases Prod.mk.inj h with ⟨_, h1⟩
          rcases Prod.mk.inj h1 with ⟨_, h2⟩
          exact Prod.ext (Prod.mk.inj h2).1 (Prod.mk.inj h2).2⟩
  set f2 : Bool × ℕ × ℕ × ℕ → Set (List (Bool × Bool)) := fun p =>
    if h : ∃ q ∈ Q2, q.2.1 = p.1 ∧
        (p.2.1, p.2.2.1) ∈ AccSet p.1 q.2.2.1 q.2.2.2 ∧
        (p.2.1 + 2, Nat.fib (p.2.1 + 4 - p.1.toNat) - p.2.2.2) ∈ AccSet p.1 q.2.2.1 q.2.2.2
    then Lang n h.choose
    else ∅
  have hQ2_sub : Lang n '' Q2 ⊆ f2 '' (U2 : Set (Bool × ℕ × ℕ × ℕ)) := by
    rintro L ⟨⟨ap, bp, c1, c0⟩, ⟨hq, hnotss⟩, rfl⟩
    have hex_m : ∃ m : ℕ, ∃ K : ℕ, (m, K) ∈ AccSet bp c1 c0 := hQ_acc_ne _ hq
    set m : ℕ := Nat.find hex_m
    have hm_spec : ∃ K : ℕ, (m, K) ∈ AccSet bp c1 c0 := Nat.find_spec hex_m
    rcases hm_spec with ⟨K, hacc⟩
    have hm_min : ∀ m' K', (m', K') ∈ AccSet bp c1 c0 → m ≤ m' := fun m' K' h => Nat.find_min' hex_m ⟨K', h⟩
    have hex_other : ∃ p ∈ AccSet bp c1 c0, p ≠ (m, K) := by
      by_contra hall; push Not at hall
      exact hnotss (fun x hx y hy => (hall x hx).trans (hall y hy).symm)
    rcases hex_other with ⟨⟨m', K'⟩, hacc', hne⟩
    have hm_lt : m < m' := by
      have hle := hm_min m' K' hacc'
      by_contra hnot; have heq : m = m' := by omega
      subst heq
      have hKeq : K = K' := by
        obtain ⟨_, h1, _⟩ := accSet_spec hacc
        obtain ⟨_, h2, _⟩ := accSet_spec hacc'
        omega
      exact hne (Prod.ext rfl hKeq.symm)
    obtain ⟨K2, hacc2⟩ := tail_consec hq.2.2 hacc hacc' hm_lt
    have hpar := tail_parity_and_J hq.2.2 hacc
    have hpar2 := tail_parity_and_J hq.2.2 hacc2
    have hVb := reachable_VBounds n hn0 hq.1
    have hVuniv_abs : |V c1 c0| < (n : ℝ) + 1 := by
      have hlo := lt_of_le_of_lt (vLo_universal n ap bp) hVb.1
      have hhi := lt_of_lt_of_le hVb.2 (vHi_universal n ap bp)
      rw [abs_lt]; constructor <;>
        (have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith only [hlo, hhi, this, phi_inv_pos, phi_inv_lt_one])
    have hmM : m < M := by
      by_contra hge
      have hJge : (1 : ℝ) ≤ ((Nat.fib (m + 2 - bp.toNat) - K : ℕ) : ℝ) := by
        obtain ⟨hlt, _, _⟩ := accSet_spec hacc
        exact_mod_cast (by omega : 1 ≤ Nat.fib (m + 2 - bp.toNat) - K)
      have hpow : φ⁻¹ ^ (m + 1) ≤ φ⁻¹ ^ (M + 1) :=
        pow_le_pow_of_le_one (le_of_lt phi_inv_pos) (le_of_lt phi_inv_lt_one) (by omega)
      have hmul : |V c1 c0| * φ⁻¹ ^ (m + 1) ≤ ((n : ℝ) + 1) * φ⁻¹ ^ (M + 1) :=
        mul_le_mul (le_of_lt hVuniv_abs) hpow (le_of_lt (phi_inv_pow_pos _)) (by positivity)
      nlinarith only [hpar.2.2, hJge, hmul, hM, sqrt5_pos]
    have hFm_eq : fibTbl (m + 2 - bp.toNat) = Nat.fib (m + 2 - bp.toNat) :=
      fibTbl_eq _ (by cases bp <;> simp <;> omega)
    have hFm4_eq : fibTbl (m + 4 - bp.toNat) = Nat.fib (m + 4 - bp.toNat) :=
      fibTbl_eq _ (by cases bp <;> simp <;> omega)
    set J := Nat.fib (m + 4 - bp.toNat) - K2
    obtain ⟨hKlt, hKeq, _⟩ := accSet_spec hacc
    obtain ⟨hK2lt, hK2eq, _⟩ := accSet_spec hacc2
    have hK2_lt4 : K2 < Nat.fib (m + 4 - bp.toNat) := by
      have : m + 2 + 2 - bp.toNat = m + 4 - bp.toNat := by omega
      rwa [this] at hK2lt
    have hJ_pos : 1 ≤ J := by omega
    have hJ_le_Fm4 : J ≤ fibTbl (m + 4 - bp.toNat) := by rw [hFm4_eq]; exact Nat.sub_le _ _
    have hK2_eq : fibTbl (m + 4 - bp.toNat) - J = K2 := by rw [hFm4_eq]; omega
    have hK2_eq_nat : Nat.fib (m + 4 - bp.toNat) - J = K2 := by omega
    -- Exact Xhi bound: |V| * φ⁻¹^(m+3) < Xhi / 10^6!
    set vm := vmaxExact1e6 b_max bp (m % 2 == 1)
    set Xhi : ℕ := vm * invHiTbl (m + 3) / 1000000 + 1
    have hV_lt := abs_V_lt_vmaxExact n b_max hn hnb ap bp c1 c0 hq.1 hq.2.2 hacc
    have hX_lt : |V c1 c0| * φ⁻¹ ^ (m + 3) < (Xhi : ℝ) / 1000000 := by
      have hhi := phi_inv_pow_le_invHiTbl (m + 3)
      have hp := phi_inv_pow_pos (m + 3)
      have h1 : |V c1 c0| * φ⁻¹ ^ (m + 3) < ((vm : ℝ) / 1000000) * ((invHiTbl (m + 3) : ℝ) / 1000000) :=
        lt_of_lt_of_le (mul_lt_mul_of_pos_right hV_lt hp) (mul_le_mul_of_nonneg_left hhi (by positivity))
      have hdiv : ((vm * invHiTbl (m + 3) : ℕ) : ℝ) < (Xhi : ℝ) * 1000000 := by
        have hlt_n : vm * invHiTbl (m + 3) < Xhi * 1000000 := by
          have := Nat.div_add_mod (vm * invHiTbl (m + 3)) 1000000
          have hmod := Nat.mod_lt (vm * invHiTbl (m + 3)) (by norm_num : 0 < 1000000)
          dsimp only [Xhi]; linarith only [this, hmod]
        exact_mod_cast hlt_n
      rw [Nat.cast_mul] at hdiv; linarith only [h1, hdiv]
    -- Use tail_KJ_identities!
    have hKJ := tail_KJ_identities hq.2.2 hacc hacc2
    have hm4_eq : m + 2 + 2 - bp.toNat = m + 4 - bp.toNat := by omega
    -- Check J ≤ j1 (using tail_J_exact_le_jMax1 on (m+2, K2)!)
    have hJ_le_j1 : J ≤ (if (m + 4 - bp.toNat) % 2 = 1 then (Xhi + invHiTbl (m + 4 - bp.toNat)) / 2236067
        else if Xhi ≤ invLoTbl (m + 4 - bp.toNat) then 0 else (Xhi - invLoTbl (m + 4 - bp.toNat)) / 2236067) := by
      have hmod2 : (m + 2) % 2 = m % 2 := by omega
      have hJm2 := tail_J_exact_le_jMax1 n b_max hn hnb ap bp c1 c0 hq.1 hq.2.2 hacc2
      rw [hm4_eq] at hJm2
      unfold jMax1Int at hJm2
      simp only [hm4_eq, hmod2, show m + 2 + 1 = m + 3 by omega] at hJm2
      have hX_ge : vm * invHiTbl (m + 3) ≤ Xhi * 1000000 := by
        have := Nat.div_add_mod (vm * invHiTbl (m + 3)) 1000000
        have hmod := Nat.mod_lt (vm * invHiTbl (m + 3)) (by norm_num : 0 < 1000000)
        dsimp only [Xhi]; linarith only [this, hmod]
      by_cases h1 : (m + 4 - bp.toNat) % 2 = 1
      · rw [if_pos h1] at hJm2 ⊢
        rw [Nat.le_div_iff_mul_le (by norm_num)]
        have hmul : J * 2236067000000 ≤ vm * invHiTbl (m + 3) + invHiTbl (m + 4 - bp.toNat) * 1000000 :=
          (Nat.le_div_iff_mul_le (by norm_num)).mp hJm2
        have : J * 2236067 * 1000000 ≤ (Xhi + invHiTbl (m + 4 - bp.toNat)) * 1000000 := by
          linarith only [hmul, hX_ge]
        exact Nat.le_of_mul_le_mul_right this (by norm_num)
      · rw [if_neg h1] at hJm2 ⊢
        by_cases h2 : Xhi ≤ invLoTbl (m + 4 - bp.toNat)
        · have hle_prod : vm * invHiTbl (m + 3) ≤ invLoTbl (m + 4 - bp.toNat) * 1000000 :=
            le_trans hX_ge (Nat.mul_le_mul_right 1000000 h2)
          rw [if_pos hle_prod] at hJm2
          rw [if_pos h2]; exact hJm2
        · rw [if_neg h2]
          by_cases hle_prod : vm * invHiTbl (m + 3) ≤ invLoTbl (m + 4 - bp.toNat) * 1000000
          · rw [if_pos hle_prod] at hJm2; omega
          · rw [if_neg hle_prod] at hJm2
            rw [Nat.le_div_iff_mul_le (by norm_num)]
            have hmul : J * 2236067000000 ≤ vm * invHiTbl (m + 3) - invLoTbl (m + 4 - bp.toNat) * 1000000 :=
              (Nat.le_div_iff_mul_le (by norm_num)).mp hJm2
            have hsub1 : (Xhi - invLoTbl (m + 4 - bp.toNat)) * 1000000 =
                Xhi * 1000000 - invLoTbl (m + 4 - bp.toNat) * 1000000 := Nat.sub_mul _ _ _
            have hsub2 : vm * invHiTbl (m + 3) - invLoTbl (m + 4 - bp.toNat) * 1000000 ≤
                Xhi * 1000000 - invLoTbl (m + 4 - bp.toNat) * 1000000 := Nat.sub_le_sub_right hX_ge _
            have : J * 2236067 * 1000000 ≤ (Xhi - invLoTbl (m + 4 - bp.toNat)) * 1000000 := by
              rw [hsub1]; linarith only [hmul, hsub2]
            exact Nat.le_of_mul_le_mul_right this (by norm_num)
    -- Check J ≤ j2 AND lhs1 ≥ rhs1 AND K ≤ hiK1!
    have hKF : (K : ℝ) ≤ (Nat.fib (m + 2 - bp.toNat) : ℝ) - φ ^ 2 * (J : ℝ) + (1 : ℝ) / 3 :=
      hKJ.2.2.2.2.2.1
    have hK_lo_bound : ((K2 : ℝ) * 381966 - (Xhi : ℝ)) / 1000000 < (K : ℝ) := by
      have hK2R : (0 : ℝ) ≤ (K2 : ℝ) := Nat.cast_nonneg K2
      have h1 : (K2 : ℝ) * φ⁻¹ ^ 2 - |V c1 c0| * φ⁻¹ ^ (m + 3) = (K : ℝ) := hKJ.2.2.2.2.2.2
      nlinarith only [h1, hX_lt, hK2R, phi_inv_sq_gt_381966]
    have hK_hi2_bound : (K : ℝ) ≤ φ ^ 2 * (K2 : ℝ) - φ ^ (m + 4 - bp.toNat) :=
      hKJ.2.2.2.2.1
    have h3K_lt : 2 ≤ m → 3 * K < K2 := by
      intro hm2
      have hL_gt := min_len_L_gt_K hm2 hq.2.2 hacc hm_min
      set Lz : ℤ := -((Nat.fib m : ℤ) * c1 + (Nat.fib (m - 1) : ℤ) * c0)
      have hK2_rel : (K2 : ℤ) = 2 * (K : ℤ) + Lz := by
        have hf3 : (Nat.fib (m + 3) : ℤ) = 2 * (Nat.fib (m + 1) : ℤ) + (Nat.fib m : ℤ) := by
          have h1 : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
          have h2 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
          omega
        have hf2 : (Nat.fib (m + 2) : ℤ) = 2 * (Nat.fib m : ℤ) + (Nat.fib (m - 1) : ℤ) := by
          have h1 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
          have h2 : Nat.fib (m - 1 + 2) = Nat.fib (m - 1) + Nat.fib (m - 1 + 1) := Nat.fib_add_two
          rw [show m - 1 + 2 = m + 1 by omega, show m - 1 + 1 = m by omega] at h2; omega
        have hLz_def : -((Nat.fib m : ℤ) * c1 + (Nat.fib (m - 1) : ℤ) * c0) = Lz := rfl
        have hK2eq' : (Nat.fib (m + 3) : ℤ) * c1 + (Nat.fib (m + 2) : ℤ) * c0 = -(K2 : ℤ) := hK2eq
        linear_combination hK2eq' - 2 * hKeq + hLz_def - c1 * hf3 - c0 * hf2
      omega
    have hmem_S2 : (K, J) ∈ S2Fin bp m := by
      simp only [S2Fin, Finset.mem_biUnion, Finset.mem_Icc]
      have hJ_le_j2 : J ≤ (3 * fibTbl (m + 2 - bp.toNat) + 1) * 1000000 / (3 * 2618033) := by
        rw [Nat.le_div_iff_mul_le (by norm_num), hFm_eq]
        have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
        have hJ0 : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
        have h1 : (J : ℝ) * (3 * 2618033) < ((3 * Nat.fib (m + 2 - bp.toNat) + 1) * 1000000 : ℝ) := by
          nlinarith only [hKF, hK0, hJ0, phi_sq_gt_2618033]
        have : J * (3 * 2618033) < (3 * Nat.fib (m + 2 - bp.toNat) + 1) * 1000000 := by exact_mod_cast h1
        omega
      refine ⟨J, ⟨hJ_pos, le_min hJ_le_j1 (le_min hJ_le_j2 hJ_le_Fm4)⟩, ?_⟩
      have hlhs1_ge : 3 * 2618033 * J ≤ 3000000 * fibTbl (m + 2 - bp.toNat) + 1000000 := by
        rw [hFm_eq]
        have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
        have hJ0 : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
        have h1 : (3 * 2618033 * J : ℝ) ≤ (3000000 * Nat.fib (m + 2 - bp.toNat) + 1000000 : ℝ) := by
          nlinarith only [hKF, hK0, hJ0, phi_sq_gt_2618033]
        exact_mod_cast h1
      rw [if_neg (by omega)]
      have hlhs2_ge : phiLoTbl (m + 4 - bp.toNat) ≤ 2618034 * (fibTbl (m + 4 - bp.toNat) - J) := by
        rw [hK2_eq]
        have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
        have hK20 : (0 : ℝ) ≤ (K2 : ℝ) := Nat.cast_nonneg K2
        have hlo := phiLoTbl_le_phi_pow (m + 4 - bp.toNat)
        have h1 : (phiLoTbl (m + 4 - bp.toNat) : ℝ) ≤ (2618034 * K2 : ℝ) := by
          nlinarith only [hK_hi2_bound, hK0, hK20, hlo, phi_sq_lt_2618034]
        exact_mod_cast h1
      rw [if_neg (by omega)]
      have hnot_zero : ¬ (2 ≤ m ∧ fibTbl (m + 4 - bp.toNat) - J = 0) := by
        rintro ⟨hm2, hz⟩; rw [hK2_eq] at hz; have := h3K_lt hm2; omega
      rw [if_neg hnot_zero]
      simp only [Finset.mem_map, Finset.mem_Icc, Function.Embedding.coeFn_mk]
      refine ⟨K, ⟨?_, ?_⟩, rfl⟩
      · rw [hK2_eq]
        change (if K2 * 381966 < Xhi then 0 else (K2 * 381966 - Xhi) / 1000000 + 1) ≤ K
        split_ifs with hltX
        · exact Nat.zero_le K
        · have hsubR : ((K2 * 381966 - Xhi : ℕ) : ℝ) = (K2 : ℝ) * 381966 - (Xhi : ℝ) := by
            rw [Nat.cast_sub (Nat.le_of_not_lt hltX)]; push_cast; rfl
          have h1 : ((K2 * 381966 - Xhi : ℕ) : ℝ) < (K : ℝ) * 1000000 := by linarith only [hK_lo_bound, hsubR]
          have h2 : K2 * 381966 - Xhi < K * 1000000 := by exact_mod_cast h1
          have hdiv : (K2 * 381966 - Xhi) / 1000000 < K := (Nat.div_lt_iff_lt_mul (by norm_num)).mpr h2
          exact hdiv
      · have hhi1 : K ≤ (3000000 * fibTbl (m + 2 - bp.toNat) + 1000000 - 3 * 2618033 * J) / 3000000 := by
          rw [Nat.le_div_iff_mul_le (by norm_num), hFm_eq]
          have hJ0 : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
          have hsub : ((3000000 * Nat.fib (m + 2 - bp.toNat) + 1000000 - 3 * 2618033 * J : ℕ) : ℝ) =
              3000000 * (Nat.fib (m + 2 - bp.toNat) : ℝ) + 1000000 - 3 * 2618033 * (J : ℝ) := by
            rw [Nat.cast_sub (by rw [← hFm_eq]; exact hlhs1_ge)]; push_cast; ring
          have h1 : (K : ℝ) * 3000000 ≤ ((3000000 * Nat.fib (m + 2 - bp.toNat) + 1000000 - 3 * 2618033 * J : ℕ) : ℝ) := by
            rw [hsub]; nlinarith only [hKF, hJ0, phi_sq_gt_2618033]
          exact_mod_cast h1
        have hhi2 : K ≤ (2618034 * (fibTbl (m + 4 - bp.toNat) - J) - phiLoTbl (m + 4 - bp.toNat)) / 1000000 := by
          rw [Nat.le_div_iff_mul_le (by norm_num), hK2_eq]
          have hK20 : (0 : ℝ) ≤ (K2 : ℝ) := Nat.cast_nonneg K2
          have hlo := phiLoTbl_le_phi_pow (m + 4 - bp.toNat)
          have hsub : ((2618034 * K2 - phiLoTbl (m + 4 - bp.toNat) : ℕ) : ℝ) =
              2618034 * (K2 : ℝ) - (phiLoTbl (m + 4 - bp.toNat) : ℝ) := by
            rw [Nat.cast_sub (by rw [← hK2_eq]; exact hlhs2_ge)]; push_cast; rfl
          have h1 : (K : ℝ) * 1000000 ≤ ((2618034 * K2 - phiLoTbl (m + 4 - bp.toNat) : ℕ) : ℝ) := by
            rw [hsub]; nlinarith only [hK_hi2_bound, hK20, hlo, phi_sq_lt_2618034]
          exact_mod_cast h1
        split_ifs with hm2
        · rw [hK2_eq] at hhi2 ⊢; refine le_min (le_min hhi1 hhi2) ?_
          have := h3K_lt hm2; omega
        · exact le_min hhi1 hhi2
    have hpU : (bp, m, K, J) ∈ (U2 : Set (Bool × ℕ × ℕ × ℕ)) := by
      simp only [Finset.mem_coe, U2, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_range, Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨bp, by cases bp <;> simp, m, hmM, (K, J), hmem_S2, rfl⟩
    have hex : ∃ q ∈ Q2, q.2.1 = bp ∧
        (m, K) ∈ AccSet bp q.2.2.1 q.2.2.2 ∧
        (m + 2, Nat.fib (m + 4 - bp.toNat) - J) ∈ AccSet bp q.2.2.1 q.2.2.2 :=
      ⟨(ap, bp, c1, c0), ⟨hq, hnotss⟩, rfl, hacc, by rwa [hK2_eq_nat]⟩
    refine ⟨(bp, m, K, J), hpU, ?_⟩
    simp only [f2, hex, ↓reduceDIte]
    have hspec := hex.choose_spec
    rcases hcheq : hex.choose with ⟨ap', bp', c1', c0'⟩
    rw [hcheq] at hspec
    rcases hspec with ⟨⟨hq', _⟩, hbp', hacc1', hacc2'⟩
    simp only at hbp' hacc1' hacc2'
    rw [hbp'] at hq' ⊢
    rw [hK2_eq_nat] at hacc2'
    obtain ⟨_, h1', _⟩ := accSet_spec hacc1'
    obtain ⟨_, h2', _⟩ := accSet_spec hacc2'
    have h1eq : (Nat.fib (m + 1) : ℤ) * c1' + (Nat.fib m : ℤ) * c0' =
        (Nat.fib (m + 1) : ℤ) * c1 + (Nat.fib m : ℤ) * c0 := by linarith only [h1', hKeq]
    have h2eq : (Nat.fib (m + 3) : ℤ) * c1' + (Nat.fib (m + 2) : ℤ) * c0' =
        (Nat.fib (m + 3) : ℤ) * c1 + (Nat.fib (m + 2) : ℤ) * c0 := by linarith only [h2', hK2eq]
    obtain ⟨hc1eq, hc0eq⟩ := tail_unique_from_consec m c1' c0' c1 c0 h1eq h2eq
    subst hc1eq; subst hc0eq
    have hVb' := reachable_VBounds n hn0 hq'.1
    exact tail_lang_eq_of_accSet_eq n hn ap' bp ap bp c1' c0' c1' c0'
      hq'.2.2 (lt_of_le_of_lt (vLo_universal n ap' bp) hVb'.1) (lt_of_lt_of_le hVb'.2 (vHi_universal n ap' bp))
      hq.2.2 (lt_of_le_of_lt (vLo_universal n ap bp) hVb.1) (lt_of_lt_of_le hVb.2 (vHi_universal n ap bp)) rfl
  have hfin : (Lang n '' Q2).Finite := (U2.finite_toSet.image f2).subset hQ2_sub
  refine ⟨hfin, ?_⟩
  have hcard1 : (Lang n '' Q2).ncard ≤ U2.card := by
    calc (Lang n '' Q2).ncard ≤ (f2 '' (U2 : Set (Bool × ℕ × ℕ × ℕ))).ncard :=
          Set.ncard_le_ncard hQ2_sub (U2.finite_toSet.image f2)
      _ ≤ (U2 : Set (Bool × ℕ × ℕ × ℕ)).ncard := Set.ncard_image_le U2.finite_toSet
      _ = U2.card := by rw [Set.ncard_coe_finset]
  have hU2_card : U2.card ≤ ∑ m ∈ Finset.range M, (tailS2BpMInt b_max false m + tailS2BpMInt b_max true m) := by
    have h1 : U2.card ≤ ∑ bp ∈ ({false, true} : Finset Bool), ∑ m ∈ Finset.range M, (S2Fin bp m).card := by
      refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun bp _ => ?_)
      refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun m _ => ?_)
      simp
    have h2 : ∑ bp ∈ ({false, true} : Finset Bool), ∑ m ∈ Finset.range M, (S2Fin bp m).card ≤
        ∑ bp ∈ ({false, true} : Finset Bool), ∑ m ∈ Finset.range M, tailS2BpMInt b_max bp m :=
      Finset.sum_le_sum fun bp _ => Finset.sum_le_sum fun m _ => hS2Fin_card bp m
    have hpair : ∑ bp ∈ ({false, true} : Finset Bool), ∑ m ∈ Finset.range M, tailS2BpMInt b_max bp m =
        ∑ m ∈ Finset.range M, (tailS2BpMInt b_max false m + tailS2BpMInt b_max true m) := by
      have hp : ({false, true} : Finset Bool) = insert false {true} := rfl
      rw [hp, Finset.sum_insert (by decide), Finset.sum_singleton, ← Finset.sum_add_distrib]
    exact le_trans (le_trans h1 h2) (le_of_eq hpair)
  exact le_trans hcard1 hU2_card

lemma tail_fast_card_le (n b_max M : ℕ) (hn : 2 ≤ n) (hnb : n ≤ b_max) (hM26 : M ≤ 26)
    (hM : ((n : ℝ) + 1) * φ⁻¹ ^ (M + 1) + 1 < Real.sqrt 5) :
    (TailLangs n).Finite ∧ (TailLangs n).ncard ≤ tailFastInt b_max M := by
  classical
  have hn0 : 0 < n := by omega
  set Q := {q : State | Reachable n q ∧ Live n q ∧ U q.2.2.1 q.2.2.2 ≤ uLo q.2.1}
  set Q1 := {q ∈ Q | (AccSet q.2.1 q.2.2.1 q.2.2.2).Subsingleton}
  set Q2 := {q ∈ Q | ¬ (AccSet q.2.1 q.2.2.1 q.2.2.2).Subsingleton}
  obtain ⟨hQ2_fin, hQ2_card⟩ := tail_s2_card_le_int n b_max M hn hnb hM26 hM
  -- Q1 deduplicated across bp ∈ {false, true}!
  set S1Fin : ℕ → Finset ℕ := fun m =>
    let j0 := jMax1Int b_max false m
    let f0 := fibTbl (m + 2)
    let j1 := jMax1Int b_max true m
    let f1 := fibTbl (m + 1)
    (if 1 ≤ j0 ∧ 1 ≤ f0 then Finset.Icc (f0 - j0) (f0 - 1) else ∅) ∪
    (if 1 ≤ j1 ∧ 1 ≤ f1 then Finset.Icc (f1 - j1) (f1 - 1) else ∅)
  have hS1_card : ∀ m, (S1Fin m).card = tailS1FastMInt b_max m := by
    intro m
    unfold tailS1FastMInt
    have := unionIccCard_eq (decide (1 ≤ jMax1Int b_max false m ∧ 1 ≤ fibTbl (m + 2)))
      (fibTbl (m + 2) - jMax1Int b_max false m) (fibTbl (m + 2) - 1)
      (decide (1 ≤ jMax1Int b_max true m ∧ 1 ≤ fibTbl (m + 1)))
      (fibTbl (m + 1) - jMax1Int b_max true m) (fibTbl (m + 1) - 1)
    simpa only [S1Fin, decide_eq_true_eq] using this
  set U1 : Finset (ℕ × ℕ) :=
    (Finset.range M).biUnion fun m => (S1Fin m).map ⟨fun K => (m, K), fun _ _ h => (Prod.mk.inj h).2⟩
  set f1 : ℕ × ℕ → Set (List (Bool × Bool)) := fun p =>
    if h : ∃ q ∈ Q1, (p.1, p.2) ∈ AccSet q.2.1 q.2.2.1 q.2.2.2
    then Lang n h.choose
    else ∅
  have hQ1_sub : Lang n '' Q1 ⊆ f1 '' (U1 : Set (ℕ × ℕ)) := by
    rintro L ⟨⟨ap, bp, c1, c0⟩, ⟨hq, hss⟩, rfl⟩
    have hVb := reachable_VBounds n hn0 hq.1
    rcases hq.2.1 with ⟨w, hw⟩
    have hiff := (tail_lang_mem_iff n hn ap bp c1 c0 hq.2.2
      (lt_of_le_of_lt (vLo_universal n ap bp) hVb.1)
      (lt_of_lt_of_le hVb.2 (vHi_universal n ap bp)) w).mp hw
    set m := w.length
    set K := value (w.map Prod.snd)
    have hacc : (m, K) ∈ AccSet bp c1 c0 := hiff.2.2.2
    obtain ⟨hKlt, _, _⟩ := accSet_spec hacc
    have hpar := tail_parity_and_J hq.2.2 hacc
    have hVuniv_abs : |V c1 c0| < (n : ℝ) + 1 := by
      have hlo := lt_of_le_of_lt (vLo_universal n ap bp) hVb.1
      have hhi := lt_of_lt_of_le hVb.2 (vHi_universal n ap bp)
      rw [abs_lt]; constructor <;>
        (have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith only [hlo, hhi, this, phi_inv_pos, phi_inv_lt_one])
    have hmM : m < M := by
      by_contra hge
      have hJge : (1 : ℝ) ≤ ((Nat.fib (m + 2 - bp.toNat) - K : ℕ) : ℝ) :=
        by exact_mod_cast (by omega : 1 ≤ Nat.fib (m + 2 - bp.toNat) - K)
      have hpow : φ⁻¹ ^ (m + 1) ≤ φ⁻¹ ^ (M + 1) :=
        pow_le_pow_of_le_one (le_of_lt phi_inv_pos) (le_of_lt phi_inv_lt_one) (by omega)
      have hmul : |V c1 c0| * φ⁻¹ ^ (m + 1) ≤ ((n : ℝ) + 1) * φ⁻¹ ^ (M + 1) :=
        mul_le_mul (le_of_lt hVuniv_abs) hpow (le_of_lt (phi_inv_pow_pos _)) (by positivity)
      nlinarith only [hpar.2.2, hJge, hmul, hM, sqrt5_pos]
    have hJle := tail_J_exact_le_jMax1 n b_max hn hnb ap bp c1 c0 hq.1 hq.2.2 hacc
    have hK_mem : K ∈ S1Fin m := by
      simp only [S1Fin, Finset.mem_union]
      cases bp
      · left
        have hf0 : fibTbl (m + 2) = Nat.fib (m + 2) := fibTbl_eq (m + 2) (by omega)
        simp only [Bool.toNat_false, Nat.sub_zero] at hKlt hJle
        have h1 : 1 ≤ jMax1Int b_max false m ∧ 1 ≤ fibTbl (m + 2) := by omega
        rw [if_pos h1, Finset.mem_Icc]; omega
      · right
        have hf1 : fibTbl (m + 1) = Nat.fib (m + 1) := fibTbl_eq (m + 1) (by omega)
        have hidx : m + 2 - 1 = m + 1 := by omega
        simp only [Bool.toNat_true, hidx] at hKlt hJle
        have h1 : 1 ≤ jMax1Int b_max true m ∧ 1 ≤ fibTbl (m + 1) := by omega
        rw [if_pos h1, Finset.mem_Icc]; omega
    have hpU : (m, K) ∈ (U1 : Set (ℕ × ℕ)) := by
      simp only [Finset.mem_coe, U1, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨m, hmM, K, hK_mem, rfl⟩
    have hex : ∃ q ∈ Q1, (m, K) ∈ AccSet q.2.1 q.2.2.1 q.2.2.2 := ⟨(ap, bp, c1, c0), ⟨hq, hss⟩, hacc⟩
    refine ⟨(m, K), hpU, ?_⟩
    simp only [f1, hex, ↓reduceDIte]
    have hspec := hex.choose_spec
    rcases hcheq : hex.choose with ⟨ap', bp', c1', c0'⟩
    rw [hcheq] at hspec
    rcases hspec with ⟨⟨hq', hss'⟩, hacc'⟩
    have hAcc_eq : AccSet bp' c1' c0' = AccSet bp c1 c0 := by
      ext p; constructor
      · intro hp; rw [hss' hp hacc']; exact hacc
      · intro hp; rw [hss hp hacc]; exact hacc'
    have hVb' := reachable_VBounds n hn0 hq'.1
    exact tail_lang_eq_of_accSet_eq n hn ap' bp' ap bp c1' c0' c1 c0
      hq'.2.2 (lt_of_le_of_lt (vLo_universal n ap' bp') hVb'.1) (lt_of_lt_of_le hVb'.2 (vHi_universal n ap' bp'))
      hq.2.2 (lt_of_le_of_lt (vLo_universal n ap bp) hVb.1) (lt_of_lt_of_le hVb.2 (vHi_universal n ap bp))
      hAcc_eq
  have hQ1_fin : (Lang n '' Q1).Finite := (U1.finite_toSet.image f1).subset hQ1_sub
  have hQ1_card : (Lang n '' Q1).ncard ≤ ∑ m ∈ Finset.range M, tailS1FastMInt b_max m := by
    calc (Lang n '' Q1).ncard ≤ (f1 '' (U1 : Set (ℕ × ℕ))).ncard :=
          Set.ncard_le_ncard hQ1_sub (U1.finite_toSet.image f1)
      _ ≤ (U1 : Set (ℕ × ℕ)).ncard := Set.ncard_image_le U1.finite_toSet
      _ = U1.card := by rw [Set.ncard_coe_finset]
      _ ≤ ∑ m ∈ Finset.range M, ((S1Fin m).map ⟨fun K => (m, K), fun _ _ h => (Prod.mk.inj h).2⟩).card :=
          Finset.card_biUnion_le
      _ = ∑ m ∈ Finset.range M, tailS1FastMInt b_max m := by
          refine Finset.sum_congr rfl fun m _ => by rw [Finset.card_map, hS1_card]
  have hTail_eq : TailLangs n = Lang n '' Q1 ∪ Lang n '' Q2 := by
    ext L; simp only [TailLangs, Set.mem_union, Set.mem_image, Q1, Q2, Q, Set.mem_setOf_eq]
    constructor
    · rintro ⟨q, hq, rfl⟩
      by_cases hss : (AccSet q.2.1 q.2.2.1 q.2.2.2).Subsingleton
      · left; exact ⟨q, ⟨hq, hss⟩, rfl⟩
      · right; exact ⟨q, ⟨hq, hss⟩, rfl⟩
    · rintro (⟨q, ⟨hq, _⟩, rfl⟩ | ⟨q, ⟨hq, _⟩, rfl⟩) <;> exact ⟨q, hq, rfl⟩
  rw [hTail_eq]
  refine ⟨hQ1_fin.union hQ2_fin, ?_⟩
  unfold tailFastInt
  rw [sumRangeNat_eq_sum]
  have hu := Set.ncard_union_le (Lang n '' Q1) (Lang n '' Q2)
  have hsum_eq : ∑ m ∈ Finset.range M, (tailS1FastMInt b_max m + tailS2BpMInt b_max false m + tailS2BpMInt b_max true m) =
      (∑ m ∈ Finset.range M, tailS1FastMInt b_max m) +
      (∑ m ∈ Finset.range M, (tailS2BpMInt b_max false m + tailS2BpMInt b_max true m)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ => by ring
  rw [hsum_eq]
  exact le_trans hu (Nat.add_le_add hQ1_card hQ2_card)

lemma singleton_hasValidLS1 (n : ℕ) (hn : 2 ≤ n) (ap bp : Bool) (c1 c0 : ℤ)
    (hreach : Reachable n (ap, bp, c1, c0)) (hU : U c1 c0 ≤ uLo bp)
    (hss : (AccSet bp c1 c0).Subsingleton) {m K : ℕ} (hm26 : m ≤ 26)
    (hacc : (m, K) ∈ AccSet bp c1 c0) :
    hasValidLS1 n bp m K = true := by
  unfold hasValidLS1
  by_cases hm0 : m = 0
  · subst hm0
    rw [if_pos rfl, decide_eq_true_eq]
    have hc10 : c1 = 0 := by
      rcases hacc with ⟨_, _, hc1⟩ | ⟨h1, _, _⟩
      · exact hc1
      · omega
    subst hc10
    have hpar := tail_parity_and_J hU hacc
    have hVpos : 0 < V 0 c0 := hpar.1.mp (by decide)
    have hc0_neg : c0 < 0 := by
      unfold V at hVpos; simp only [Int.cast_zero, zero_sub] at hVpos
      have : (c0 : ℝ) < 0 := by nlinarith only [hVpos, phi_pos]
      exact_mod_cast this
    -- Since (2, -c0) ∉ AccSet bp 0 c0, we must have -c0 ≥ F_{4 - bp}!
    have hc0_ge : (Nat.fib (4 - bp.toNat) : ℤ) ≤ -c0 := by
      by_contra hlt
      have hmem2 : (2, (-c0).toNat) ∈ AccSet bp 0 c0 := by
        refine Or.inr ⟨by omega, ?_, ?_⟩
        · have : 2 + 2 - bp.toNat = 4 - bp.toNat := by omega
          rw [this]; omega
        · simp [Nat.fib_two]; omega
      have heq := hss hmem2 hacc
      have : (2 : ℕ) = 0 := (Prod.mk.inj heq).1
      omega
    have hV_lt := abs_V_lt_vmaxExact n n hn le_rfl ap bp 0 c0 hreach hU hacc
    rw [abs_of_pos hVpos] at hV_lt
    have hV0 : V 0 c0 = φ * ((-c0 : ℤ) : ℝ) := by unfold V; simp
    rw [hV0] at hV_lt
    have hf4 : fibTbl (4 - bp.toNat) = Nat.fib (4 - bp.toNat) :=
      fibTbl_eq _ (by cases bp <;> simp)
    rw [hf4]
    have hF_le : (Nat.fib (4 - bp.toNat) : ℝ) ≤ ((-c0 : ℤ) : ℝ) := by exact_mod_cast hc0_ge
    have hF0 : (0 : ℝ) ≤ (Nat.fib (4 - bp.toNat) : ℝ) := Nat.cast_nonneg _
    have h1 : (Nat.fib (4 - bp.toNat) : ℝ) * 1618033 < (vmaxExact1e6 n bp false : ℝ) := by
      have hV_lt' : φ * ((-c0 : ℤ) : ℝ) < (vmaxExact1e6 n bp false : ℝ) / 1000000 := by
        simpa using hV_lt
      nlinarith only [hV_lt', hF_le, hF0, phi_gt_1618033]
    exact_mod_cast h1
  · rw [if_neg hm0, decide_eq_true_eq]
    have hm1 : 1 ≤ m := by omega
    obtain ⟨hKlt, hKeq, _⟩ := accSet_spec hacc
    set L : ℤ := -((Nat.fib m : ℤ) * c1 + (Nat.fib (m - 1) : ℤ) * c0)
    have hUV := excBSlice_real_U_V_eq m hm1 c1 c0
    have hKz : -((Nat.fib (m + 1) : ℤ) * c1 + (Nat.fib m : ℤ) * c0) = (K : ℤ) := by linarith only [hKeq]
    dsimp only at hUV
    rw [hKz] at hUV
    simp only [Int.cast_natCast] at hUV
    -- Bound 1: lLo1 ≤ L
    have hL_ge1 : φ ^ (m + 2 - bp.toNat) - φ * (K : ℝ) ≤ (L : ℝ) := by
      have h1 : φ ^ (m + 1 - bp.toNat) ≤ (K : ℝ) + φ⁻¹ * (L : ℝ) := by
        have hU' : φ ^ (1 - bp.toNat) ≤ -U c1 c0 := by
          cases bp <;> simp only [uLo, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Bool.toNat_true,
            Nat.sub_zero, Nat.sub_self, pow_one, pow_zero] at hU ⊢ <;> linarith only [hU]
        rw [hUV.1] at hU'
        have hmul := mul_le_mul_of_nonneg_right hU' (le_of_lt (phi_pow_pos m))
        have hl : φ ^ (1 - bp.toNat) * φ ^ m = φ ^ (m + 1 - bp.toNat) := by
          rw [← pow_add]; congr 1; cases bp <;> simp <;> omega
        have hr : -(-φ⁻¹ ^ m * ((K : ℝ) + φ⁻¹ * (L : ℝ))) * φ ^ m = (K : ℝ) + φ⁻¹ * (L : ℝ) := by
          calc _ = (φ ^ m * φ⁻¹ ^ m) * ((K : ℝ) + φ⁻¹ * (L : ℝ)) := by ring
            _ = (K : ℝ) + φ⁻¹ * (L : ℝ) := by rw [phi_pow_mul_inv, one_mul]
        linarith only [hmul, hl, hr]
      have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt phi_pos)
      have hl : φ * φ ^ (m + 1 - bp.toNat) = φ ^ (m + 2 - bp.toNat) := by
        have : m + 2 - bp.toNat = (m + 1 - bp.toNat) + 1 := by cases bp <;> simp <;> omega
        rw [this, pow_succ]; ring
      have hr : φ * ((K : ℝ) + φ⁻¹ * (L : ℝ)) = φ * (K : ℝ) + (L : ℝ) := by
        calc _ = φ * (K : ℝ) + (φ * φ⁻¹) * (L : ℝ) := by ring
          _ = φ * (K : ℝ) + (L : ℝ) := by rw [phi_mul_inv, one_mul]
      linarith only [hmul, hl, hr]
    set numLo : ℤ := (phiLoTbl (m + 2 - bp.toNat) : ℤ) - 1618034 * (K : ℤ)
    have hnumLo_le : numLo ≤ L * 1000000 := by
      have hlo := phiLoTbl_le_phi_pow (m + 2 - bp.toNat)
      have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      have h1 : (numLo : ℝ) ≤ (L : ℝ) * 1000000 := by
        dsimp only [numLo]; push_cast
        nlinarith only [hL_ge1, hlo, phi_lt_1618034, hK0]
      exact_mod_cast h1
    have hL_ge_lo1 : (if 0 < numLo then (numLo + 999999) / 1000000 else numLo / 1000000) ≤ L := by
      by_cases hpos : 0 < numLo
      · rw [if_pos hpos]
        have hlt : (numLo + 999999) / 1000000 < L + 1 :=
          (Int.ediv_lt_iff_lt_mul (by norm_num : (0 : ℤ) < 1000000)).mpr (by linarith only [hnumLo_le])
        omega
      · rw [if_neg hpos]
        exact Int.ediv_le_of_le_mul (by norm_num) (by linarith only [hnumLo_le])
    -- Bound 2: F_{m+4-bp} - 2*K ≤ L (since (m+2, 2*K+L) ∉ AccSet!)
    have hL_pos : 0 < L := by
      have hpar := tail_parity_and_J hU hacc
      have hsignV : 0 < (-1 : ℝ) ^ m * V c1 c0 := by
        by_cases hmod : m % 2 = 1
        · have hodd := Nat.odd_iff.mpr hmod
          rw [Odd.neg_one_pow hodd]; linarith only [hpar.2.1.mp hodd]
        · have heven : Even m := Nat.even_iff.mpr (by omega)
          rw [Even.neg_one_pow heven, one_mul]; exact hpar.1.mp heven
      have h1 : (-1 : ℝ) ^ m * V c1 c0 = φ ^ m * (φ * (L : ℝ) - (K : ℝ)) := by
        rw [hUV.2, ← mul_assoc, ← mul_assoc, ← sq, ← pow_mul]
        have : (-1 : ℝ) ^ (m * 2) = 1 := by rw [pow_mul']; norm_num
        rw [this, one_mul]
      have h2 : (K : ℝ) < φ * (L : ℝ) := by nlinarith only [hsignV, h1, phi_pow_pos m]
      have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      have : (0 : ℝ) < (L : ℝ) := by nlinarith only [h2, hK0, phi_pos]
      exact_mod_cast this
    have hL_ge_lo2 : (fibTbl (m + 4 - bp.toNat) : ℤ) - 2 * (K : ℤ) ≤ L := by
      rw [fibTbl_eq _ (by cases bp <;> simp <;> omega)]
      by_contra hlt
      have hK2_nn : 0 ≤ 2 * (K : ℤ) + L := by omega
      have hmem2 : (m + 2, (2 * (K : ℤ) + L).toNat) ∈ AccSet bp c1 c0 := by
        refine Or.inr ⟨by omega, ?_, ?_⟩
        · have : m + 2 + 2 - bp.toNat = m + 4 - bp.toNat := by omega
          rw [this]; omega
        · have hf3 : (Nat.fib (m + 3) : ℤ) = 2 * (Nat.fib (m + 1) : ℤ) + (Nat.fib m : ℤ) := by
            have h1 : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
            have h2 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
            omega
          have hf2 : (Nat.fib (m + 2) : ℤ) = 2 * (Nat.fib m : ℤ) + (Nat.fib (m - 1) : ℤ) := by
            have h1 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
            have h2 : Nat.fib (m - 1 + 2) = Nat.fib (m - 1) + Nat.fib (m - 1 + 1) := Nat.fib_add_two
            rw [show m - 1 + 2 = m + 1 by omega, show m - 1 + 1 = m by omega] at h2; omega
          have hL_def : -((Nat.fib m : ℤ) * c1 + (Nat.fib (m - 1) : ℤ) * c0) = L := rfl
          have htoNat : ((2 * (K : ℤ) + L).toNat : ℤ) = 2 * (K : ℤ) + L := Int.toNat_of_nonneg hK2_nn
          rw [htoNat]
          linear_combination -2 * hKeq + hL_def - c1 * hf3 - c0 * hf2
      have heq := hss hmem2 hacc
      have : m + 2 = m := (Prod.mk.inj heq).1
      omega
    -- Bound 3: if 2 ≤ m then K + 1 ≤ L
    have hL_ge_lo3 : (if 2 ≤ m then (K : ℤ) + 1 else 0) ≤ L := by
      split_ifs with hm2
      · exact min_len_L_gt_K hm2 hU hacc (fun m' K' h' => by rw [← (Prod.mk.inj (hss h' hacc)).1])
      · omega
    -- Upper bound: L ≤ lHi
    have hL_le_hi : L ≤ ((K : ℤ) * 618034 + ((vmaxExact1e6 n bp (m % 2 == 1) * invHiTbl (m + 1) / 1000000 : ℕ) : ℤ) + 1) / 1000000 := by
      have hpar := tail_parity_and_J hU hacc
      have hV_abs_eq : (-1 : ℝ) ^ m * V c1 c0 = |V c1 c0| := by
        by_cases hmod : m % 2 = 1
        · have hodd := Nat.odd_iff.mpr hmod
          rw [Odd.neg_one_pow hodd, abs_of_neg (hpar.2.1.mp hodd)]; ring
        · have heven : Even m := Nat.even_iff.mpr (by omega)
          rw [Even.neg_one_pow heven, one_mul, abs_of_pos (hpar.1.mp heven)]
      have hL_eq : (L : ℝ) = (K : ℝ) * φ⁻¹ + |V c1 c0| * φ⁻¹ ^ (m + 1) := by
        have h1 : |V c1 c0| = φ ^ m * (φ * (L : ℝ) - (K : ℝ)) := by
          rw [← hV_abs_eq, hUV.2, ← mul_assoc, ← mul_assoc, ← sq, ← pow_mul]
          have : (-1 : ℝ) ^ (m * 2) = 1 := by rw [pow_mul']; norm_num
          rw [this, one_mul]
        have h2 := congrArg (fun x => x * φ⁻¹ ^ (m + 1)) h1
        have hpow : φ ^ m * φ⁻¹ ^ (m + 1) = φ⁻¹ := by
          calc φ ^ m * φ⁻¹ ^ (m + 1) = (φ ^ m * φ⁻¹ ^ m) * φ⁻¹ := by ring
            _ = φ⁻¹ := by rw [phi_pow_mul_inv, one_mul]
        have hl : φ ^ m * (φ * (L : ℝ) - (K : ℝ)) * φ⁻¹ ^ (m + 1) = (L : ℝ) - (K : ℝ) * φ⁻¹ := by
          calc _ = (φ ^ m * φ⁻¹ ^ (m + 1)) * (φ * (L : ℝ) - (K : ℝ)) := by ring
            _ = φ⁻¹ * (φ * (L : ℝ) - (K : ℝ)) := by rw [hpow]
            _ = (φ * φ⁻¹) * (L : ℝ) - (K : ℝ) * φ⁻¹ := by ring
            _ = (L : ℝ) - (K : ℝ) * φ⁻¹ := by rw [phi_mul_inv, one_mul]
        linarith only [h2, hl]
      have hV_lt := abs_V_lt_vmaxExact n n hn le_rfl ap bp c1 c0 hreach hU hacc
      set vm := vmaxExact1e6 n bp (m % 2 == 1)
      have hhi := phi_inv_pow_le_invHiTbl (m + 1)
      have hp := phi_inv_pow_pos (m + 1)
      set q : ℕ := vm * invHiTbl (m + 1) / 1000000
      have hVprod : |V c1 c0| * φ⁻¹ ^ (m + 1) < ((q : ℝ) + 1) / 1000000 := by
        have h1 : |V c1 c0| * φ⁻¹ ^ (m + 1) < ((vm : ℝ) / 1000000) * ((invHiTbl (m + 1) : ℝ) / 1000000) :=
          lt_of_lt_of_le (mul_lt_mul_of_pos_right hV_lt hp) (mul_le_mul_of_nonneg_left hhi (by positivity))
        have h2 : vm * invHiTbl (m + 1) < (q + 1) * 1000000 := by
          have := Nat.div_add_mod (vm * invHiTbl (m + 1)) 1000000
          have hmod := Nat.mod_lt (vm * invHiTbl (m + 1)) (by norm_num : 0 < 1000000)
          dsimp only [q]; linarith only [this, hmod]
        have h2R : ((vm * invHiTbl (m + 1) : ℕ) : ℝ) < ((q + 1 : ℕ) : ℝ) * 1000000 := by
          exact_mod_cast h2
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h2R; linarith only [h1, h2R]
      have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      have hKmul : (K : ℝ) * φ⁻¹ ≤ (K : ℝ) * ((618034 : ℝ) / 1000000) :=
        mul_le_mul_of_nonneg_left (le_of_lt phi_inv_lt_618034) hK0
      have hL_lt : (L : ℝ) * 1000000 < (K : ℝ) * 618034 + (q : ℝ) + 1 := by
        linarith only [hL_eq, hVprod, hKmul]
      have hL_ltZ : L * 1000000 < (K : ℤ) * 618034 + (q : ℤ) + 1 := by
        have hcast : ((L * 1000000 : ℤ) : ℝ) < (((K : ℤ) * 618034 + (q : ℤ) + 1 : ℤ) : ℝ) := by
          push_cast; exact hL_lt
        exact_mod_cast hcast
      exact (Int.le_ediv_iff_mul_le (by norm_num)).mpr (by linarith only [hL_ltZ])
    exact max_le hL_ge_lo1 (max_le hL_ge_lo2 hL_ge_lo3) |>.trans hL_le_hi

lemma tail_exact_card_le (n M : ℕ) (hn : 2 ≤ n) (hM26 : M ≤ 26)
    (hM : ((n : ℝ) + 1) * φ⁻¹ ^ (M + 1) + 1 < Real.sqrt 5) :
    (TailLangs n).Finite ∧ (TailLangs n).ncard ≤ tailExactInt n M := by
  classical
  have hn0 : 0 < n := by omega
  set Q := {q : State | Reachable n q ∧ Live n q ∧ U q.2.2.1 q.2.2.2 ≤ uLo q.2.1}
  set Q1 := {q ∈ Q | (AccSet q.2.1 q.2.2.1 q.2.2.2).Subsingleton}
  set Q2 := {q ∈ Q | ¬ (AccSet q.2.1 q.2.2.1 q.2.2.2).Subsingleton}
  obtain ⟨hQ2_fin, hQ2_card⟩ := tail_s2_card_le_int n n M hn le_rfl hM26 hM
  set S1Fin : ℕ → Finset ℕ := fun m =>
    let j0 := jMax1Int n false m
    let f0 := fibTbl (m + 2)
    let j1 := jMax1Int n true m
    let f1 := fibTbl (m + 1)
    let A0 := if 1 ≤ j0 ∧ 1 ≤ f0 then (Finset.Icc (f0 - j0) (f0 - 1)).filter (fun K => hasValidLS1 n false m K = true) else ∅
    let A1 := if 1 ≤ j1 ∧ 1 ≤ f1 then (Finset.Icc (f1 - j1) (f1 - 1)).filter
      (fun K => (hasValidLS1 n true m K && !(decide (1 ≤ j0 ∧ f0 - j0 ≤ K ∧ K < f0) && hasValidLS1 n false m K)) = true) else ∅
    A0 ∪ A1
  have hS1_card : ∀ m, (S1Fin m).card ≤ tailS1ExactMInt n m := by
    intro m
    unfold tailS1ExactMInt
    dsimp only [S1Fin]
    refine le_trans (Finset.card_union_le _ _) (Nat.add_le_add ?_ ?_)
    · split_ifs
      · rw [countIccNat_eq_card]
      · simp
    · split_ifs
      · rw [countIccNat_eq_card]
      · simp
  set U1 : Finset (ℕ × ℕ) :=
    (Finset.range M).biUnion fun m => (S1Fin m).map ⟨fun K => (m, K), fun _ _ h => (Prod.mk.inj h).2⟩
  set f1 : ℕ × ℕ → Set (List (Bool × Bool)) := fun p =>
    if h : ∃ q ∈ Q1, (p.1, p.2) ∈ AccSet q.2.1 q.2.2.1 q.2.2.2
    then Lang n h.choose
    else ∅
  have hQ1_sub : Lang n '' Q1 ⊆ f1 '' (U1 : Set (ℕ × ℕ)) := by
    rintro L ⟨⟨ap, bp, c1, c0⟩, ⟨hq, hss⟩, rfl⟩
    have hVb := reachable_VBounds n hn0 hq.1
    rcases hq.2.1 with ⟨w, hw⟩
    have hiff := (tail_lang_mem_iff n hn ap bp c1 c0 hq.2.2
      (lt_of_le_of_lt (vLo_universal n ap bp) hVb.1)
      (lt_of_lt_of_le hVb.2 (vHi_universal n ap bp)) w).mp hw
    set m := w.length
    set K := value (w.map Prod.snd)
    have hacc : (m, K) ∈ AccSet bp c1 c0 := hiff.2.2.2
    obtain ⟨hKlt, _, _⟩ := accSet_spec hacc
    have hpar := tail_parity_and_J hq.2.2 hacc
    have hVuniv_abs : |V c1 c0| < (n : ℝ) + 1 := by
      have hlo := lt_of_le_of_lt (vLo_universal n ap bp) hVb.1
      have hhi := lt_of_lt_of_le hVb.2 (vHi_universal n ap bp)
      rw [abs_lt]; constructor <;>
        (have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith only [hlo, hhi, this, phi_inv_pos, phi_inv_lt_one])
    have hmM : m < M := by
      by_contra hge
      have hJge : (1 : ℝ) ≤ ((Nat.fib (m + 2 - bp.toNat) - K : ℕ) : ℝ) :=
        by exact_mod_cast (by omega : 1 ≤ Nat.fib (m + 2 - bp.toNat) - K)
      have hpow : φ⁻¹ ^ (m + 1) ≤ φ⁻¹ ^ (M + 1) :=
        pow_le_pow_of_le_one (le_of_lt phi_inv_pos) (le_of_lt phi_inv_lt_one) (by omega)
      have hmul : |V c1 c0| * φ⁻¹ ^ (m + 1) ≤ ((n : ℝ) + 1) * φ⁻¹ ^ (M + 1) :=
        mul_le_mul (le_of_lt hVuniv_abs) hpow (le_of_lt (phi_inv_pow_pos _)) (by positivity)
      nlinarith only [hpar.2.2, hJge, hmul, hM, sqrt5_pos]
    have hJle := tail_J_exact_le_jMax1 n n hn le_rfl ap bp c1 c0 hq.1 hq.2.2 hacc
    have hval := singleton_hasValidLS1 n hn ap bp c1 c0 hq.1 hq.2.2 hss (by omega) hacc
    have hK_mem : K ∈ S1Fin m := by
      simp only [S1Fin, Finset.mem_union]
      cases bp
      · left
        have hf0 : fibTbl (m + 2) = Nat.fib (m + 2) := fibTbl_eq (m + 2) (by omega)
        simp only [Bool.toNat_false, Nat.sub_zero] at hKlt hJle
        have h1 : 1 ≤ jMax1Int n false m ∧ 1 ≤ fibTbl (m + 2) := by omega
        rw [if_pos h1, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨by omega, hval⟩
      · by_cases hin0 : 1 ≤ jMax1Int n false m ∧ fibTbl (m + 2) - jMax1Int n false m ≤ K ∧
            K < fibTbl (m + 2) ∧ hasValidLS1 n false m K = true
        · left
          have h1 : 1 ≤ jMax1Int n false m ∧ 1 ≤ fibTbl (m + 2) := by omega
          rw [if_pos h1, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨by omega, hin0.2.2.2⟩
        · right
          have hf1 : fibTbl (m + 1) = Nat.fib (m + 1) := fibTbl_eq (m + 1) (by omega)
          have hidx : m + 2 - 1 = m + 1 := by omega
          simp only [Bool.toNat_true, hidx] at hKlt hJle
          have h1 : 1 ≤ jMax1Int n true m ∧ 1 ≤ fibTbl (m + 1) := by omega
          rw [if_pos h1, Finset.mem_filter, Finset.mem_Icc]
          refine ⟨by omega, ?_⟩
          by_cases hcond : 1 ≤ jMax1Int n false m ∧ fibTbl (m + 2) - jMax1Int n false m ≤ K ∧ K < fibTbl (m + 2)
          · have hnf : hasValidLS1 n false m K = false := by
              cases hf : hasValidLS1 n false m K
              · rfl
              · exact absurd ⟨hcond.1, hcond.2.1, hcond.2.2, hf⟩ hin0
            simp [hval, hnf]
          · rw [hval]
            simp only [Bool.true_and, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
            left; exact hcond
    have hpU : (m, K) ∈ (U1 : Set (ℕ × ℕ)) := by
      simp only [Finset.mem_coe, U1, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨m, hmM, K, hK_mem, rfl⟩
    have hex : ∃ q ∈ Q1, (m, K) ∈ AccSet q.2.1 q.2.2.1 q.2.2.2 := ⟨(ap, bp, c1, c0), ⟨hq, hss⟩, hacc⟩
    refine ⟨(m, K), hpU, ?_⟩
    simp only [f1, hex, ↓reduceDIte]
    have hspec := hex.choose_spec
    rcases hcheq : hex.choose with ⟨ap', bp', c1', c0'⟩
    rw [hcheq] at hspec
    rcases hspec with ⟨⟨hq', hss'⟩, hacc'⟩
    have hAcc_eq : AccSet bp' c1' c0' = AccSet bp c1 c0 := by
      ext p; constructor
      · intro hp; rw [hss' hp hacc']; exact hacc
      · intro hp; rw [hss hp hacc]; exact hacc'
    have hVb' := reachable_VBounds n hn0 hq'.1
    exact tail_lang_eq_of_accSet_eq n hn ap' bp' ap bp c1' c0' c1 c0
      hq'.2.2 (lt_of_le_of_lt (vLo_universal n ap' bp') hVb'.1) (lt_of_lt_of_le hVb'.2 (vHi_universal n ap' bp'))
      hq.2.2 (lt_of_le_of_lt (vLo_universal n ap bp) hVb.1) (lt_of_lt_of_le hVb.2 (vHi_universal n ap bp))
      hAcc_eq
  have hQ1_fin : (Lang n '' Q1).Finite := (U1.finite_toSet.image f1).subset hQ1_sub
  have hQ1_card : (Lang n '' Q1).ncard ≤ ∑ m ∈ Finset.range M, tailS1ExactMInt n m := by
    calc (Lang n '' Q1).ncard ≤ (f1 '' (U1 : Set (ℕ × ℕ))).ncard :=
          Set.ncard_le_ncard hQ1_sub (U1.finite_toSet.image f1)
      _ ≤ (U1 : Set (ℕ × ℕ)).ncard := Set.ncard_image_le U1.finite_toSet
      _ = U1.card := by rw [Set.ncard_coe_finset]
      _ ≤ ∑ m ∈ Finset.range M, ((S1Fin m).map ⟨fun K => (m, K), fun _ _ h => (Prod.mk.inj h).2⟩).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ m ∈ Finset.range M, tailS1ExactMInt n m :=
          Finset.sum_le_sum fun m _ => by rw [Finset.card_map]; exact hS1_card m
  have hTail_eq : TailLangs n = Lang n '' Q1 ∪ Lang n '' Q2 := by
    ext L; simp only [TailLangs, Set.mem_union, Set.mem_image, Q1, Q2, Q, Set.mem_setOf_eq]
    constructor
    · rintro ⟨q, hq, rfl⟩
      by_cases hss : (AccSet q.2.1 q.2.2.1 q.2.2.2).Subsingleton
      · left; exact ⟨q, ⟨hq, hss⟩, rfl⟩
      · right; exact ⟨q, ⟨hq, hss⟩, rfl⟩
    · rintro (⟨q, ⟨hq, _⟩, rfl⟩ | ⟨q, ⟨hq, _⟩, rfl⟩) <;> exact ⟨q, hq, rfl⟩
  rw [hTail_eq]
  refine ⟨hQ1_fin.union hQ2_fin, ?_⟩
  unfold tailExactInt
  rw [sumRangeNat_eq_sum]
  have hu := Set.ncard_union_le (Lang n '' Q1) (Lang n '' Q2)
  have hsum_eq : ∑ m ∈ Finset.range M, (tailS1ExactMInt n m + tailS2BpMInt n false m + tailS2BpMInt n true m) =
      (∑ m ∈ Finset.range M, tailS1ExactMInt n m) +
      (∑ m ∈ Finset.range M, (tailS2BpMInt n false m + tailS2BpMInt n true m)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ => by ring
  rw [hsum_eq]
  exact le_trans hu (Nat.add_le_add hQ1_card hQ2_card)

/-! ### Stage 4D: Finite verification for 2 ≤ n < 16000 and final assembly -/

def allRangePow2 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | d + 1, lo => allRangePow2 f d lo && allRangePow2 f d (lo + 2 ^ d)

lemma allRangePow2_spec (f : ℕ → Bool) : ∀ d lo, allRangePow2 f d lo = true →
    ∀ n, lo ≤ n → n < lo + 2 ^ d → f n = true
  | 0, lo, h, n, hlo, hhi => by
    have : n = lo := by omega
    subst this; exact h
  | d + 1, lo, h, n, hlo, hhi => by
    simp only [allRangePow2, Bool.and_eq_true] at h
    by_cases hlt : n < lo + 2 ^ d
    · exact allRangePow2_spec f d lo h.1 n hlo hlt
    · exact allRangePow2_spec f d (lo + 2 ^ d) h.2 n (by omega) (by rw [pow_succ] at hhi; omega)

lemma nat_target_le_real (n N : ℕ) (h : N ≤ 2 * n ^ 2 + (2618033 * n) / 1000000 + 1) :
    (N : ℝ) ≤ 2 * (n : ℝ) ^ 2 + φ ^ 2 * (n : ℝ) + 1 := by
  have h1 : (N : ℝ) ≤ (2 * n ^ 2 + (2618033 * n) / 1000000 + 1 : ℕ) := by exact_mod_cast h
  have hdiv : (((2618033 * n) / 1000000 : ℕ) : ℝ) * 1000000 ≤ (2618033 * n : ℕ) := by
    exact_mod_cast Nat.div_mul_le_self (2618033 * n) 1000000
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  push_cast at h1 hdiv
  nlinarith only [h1, hdiv, phi_sq_gt_2618033, hn0]

lemma tail_M_hyp_of_int (n b M : ℕ) (hnb : n ≤ b) (hM : (b + 1) * invHiTbl (M + 1) ≤ 1236067) :
    ((n : ℝ) + 1) * φ⁻¹ ^ (M + 1) + 1 < Real.sqrt 5 := by
  have hnbR : (n : ℝ) + 1 ≤ (b : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hnb 1
  have hhi := phi_inv_pow_le_invHiTbl (M + 1)
  have h1 : ((n : ℝ) + 1) * φ⁻¹ ^ (M + 1) ≤ ((b : ℝ) + 1) * ((invHiTbl (M + 1) : ℝ) / 1000000) :=
    mul_le_mul hnbR hhi (le_of_lt (phi_inv_pow_pos _)) (by positivity)
  have hMR : (((b + 1) * invHiTbl (M + 1) : ℕ) : ℝ) ≤ 1236067 := by exact_mod_cast hM
  push_cast at hMR
  linarith only [h1, hMR, sqrt5_gt_2236067]

lemma exc_t_hyp_of_int (n b t : ℕ) (hnb : n ≤ b) (ht : b * 1000000 ≤ phiLoTbl (2 * t + 2)) :
    (n : ℝ) ≤ φ ^ (2 * t + 2) := by
  have hnbR : (n : ℝ) ≤ (b : ℝ) := by exact_mod_cast hnb
  have htR : ((b * 1000000 : ℕ) : ℝ) ≤ (phiLoTbl (2 * t + 2) : ℝ) := by exact_mod_cast ht
  push_cast at htR
  have hlo := phiLoTbl_le_phi_pow (2 * t + 2)
  linarith only [hnbR, htR, hlo]

lemma interval_check_sound (a b tc te M : ℕ) (ha : 2 ≤ a) (hM26 : M ≤ 26) (htc : 2 * tc + 1 ≤ 32)
    (hc1 : b * 723607 + 3000000 < fibTbl (2 * tc + 1) * 1000000)
    (hc2 : b * 1000000 ≤ phiLoTbl (2 * te + 2))
    (hc3 : (b + 1) * invHiTbl (M + 1) ≤ 1236067)
    (hc4 : (19 + 16 * tc + 3 * te + tailFastInt b M) * 1000000 ≤ 276393 * a) :
    ∀ n, a ≤ n → n ≤ b →
      let R := Lang n '' {q : State | Reachable n q ∧ Live n q}
      R.Finite ∧ (R.ncard : ℝ) ≤ 2 * (n : ℝ) ^ 2 + φ ^ 2 * (n : ℝ) + 1 := by
  intro n han hnb R
  have hn2 : 2 ≤ n := by omega
  have hphi_div : φ / Real.sqrt 5 < (723607 : ℝ) / 1000000 := by
    rw [div_lt_iff₀ sqrt5_pos]
    change (1 + Real.sqrt 5) / 2 < (723607 : ℝ) / 1000000 * Real.sqrt 5
    linarith only [sqrt5_gt_2236067]
  have hinv_phi_s5 : (276393 : ℝ) / 1000000 < 1 / (φ * Real.sqrt 5) := by
    have hps_pos : 0 < φ * Real.sqrt 5 := mul_pos phi_pos sqrt5_pos
    rw [lt_div_iff₀ hps_pos]
    have hps_eq : φ * Real.sqrt 5 = (Real.sqrt 5 + 5) / 2 := by
      change (1 + Real.sqrt 5) / 2 * Real.sqrt 5 = (Real.sqrt 5 + 5) / 2
      nlinarith only [sqrt5_sq]
    rw [hps_eq]
    linarith only [sqrt5_lt_2236068]
  have hcore_hyp : (n : ℝ) * φ / Real.sqrt 5 + 3 < (Nat.fib (2 * tc + 1) : ℝ) := by
    have hnbR : (n : ℝ) ≤ (b : ℝ) := by exact_mod_cast hnb
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h1 : (n : ℝ) * (φ / Real.sqrt 5) ≤ (b : ℝ) * ((723607 : ℝ) / 1000000) :=
      mul_le_mul hnbR (le_of_lt hphi_div) (by positivity) (by positivity)
    have hfib_eq : fibTbl (2 * tc + 1) = Nat.fib (2 * tc + 1) := fibTbl_eq _ htc
    rw [hfib_eq] at hc1
    have hc1R : ((b * 723607 + 3000000 : ℕ) : ℝ) < ((Nat.fib (2 * tc + 1) * 1000000 : ℕ) : ℝ) := by
      exact_mod_cast hc1
    push_cast at hc1R
    have heq : (n : ℝ) * φ / Real.sqrt 5 = (n : ℝ) * (φ / Real.sqrt 5) := by ring
    linarith only [heq, h1, hc1R]
  have hcore := core_analytic_le n tc hn2 hcore_hyp
  have hcor := (corner2_card_le n).2
  have hexc := exc_tight_card_le n te hn2 (exc_t_hyp_of_int n b te hnb hc2)
  have htail := tail_fast_card_le n b M hn2 hnb hM26 (tail_M_hyp_of_int n b M hnb hc3)
  have hdec := core_tail_decomp n hn2 htail.1 hexc.1
  refine ⟨hdec.1, ?_⟩
  have hdecR : (R.ncard : ℝ) ≤ ((Rect1 n).ncard + (Rect2 n).ncard + (Rect3 n).ncard + (Rect4 n).ncard : ℝ) +
      ((Corner2 n).ncard : ℝ) + ((ExcSet n).ncard : ℝ) + ((TailLangs n).ncard : ℝ) := by
    exact_mod_cast hdec.2
  have hcorR : ((Corner2 n).ncard : ℝ) ≤ 1 := by exact_mod_cast hcor
  have hexcR : ((ExcSet n).ncard : ℝ) ≤ 3 * (te : ℝ) + 7 := by exact_mod_cast hexc.2
  have htailR : ((TailLangs n).ncard : ℝ) ≤ (tailFastInt b M : ℝ) := by exact_mod_cast htail.2
  have hc4R : ((19 + 16 * tc + 3 * te + tailFastInt b M) * 1000000 : ℝ) ≤ 276393 * (a : ℝ) := by
    exact_mod_cast hc4
  have hanR : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast han
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hlin : (276393 : ℝ) / 1000000 * (a : ℝ) ≤ 1 / (φ * Real.sqrt 5) * (n : ℝ) :=
    mul_le_mul (le_of_lt hinv_phi_s5) hanR ha0 (by positivity)
  nlinarith only [hdecR, hcore, hcorR, hexcR, htailR, hc4R, hlin, hphi_div, sqrt5_lt_2236068]

def midCheck (t M n : ℕ) : Bool :=
  decide (coreExactInt n + corner2Int n + excCaseAInt n + 3 * (t + 1) + tailFastInt n M ≤
    2 * n ^ 2 + (2618033 * n) / 1000000 + 1)

lemma midCheck_sound (b t M : ℕ) (hb3000 : b ≤ 3000) (hM26 : M ≤ 26)
    (ht : b * 1000000 ≤ phiLoTbl (2 * t + 2))
    (hM : (b + 1) * invHiTbl (M + 1) ≤ 1236067) :
    ∀ n, 2 ≤ n → n ≤ b → midCheck t M n = true →
      let R := Lang n '' {q : State | Reachable n q ∧ Live n q}
      R.Finite ∧ (R.ncard : ℝ) ≤ 2 * (n : ℝ) ^ 2 + φ ^ 2 * (n : ℝ) + 1 := by
  intro n hn2 hnb hchk R
  have hcore := core_card_le_coreExactInt n hn2 (by omega)
  have hcor := corner2_card_le_int n (by omega)
  have hexc := exc_mid_card_le n t hn2 (by omega) (exc_t_hyp_of_int n b t hnb ht)
  have htail := tail_fast_card_le n n M hn2 le_rfl hM26 (tail_M_hyp_of_int n b M hnb hM)
  have hdec := core_tail_decomp n hn2 htail.1 hexc.1
  unfold midCheck at hchk
  have hchk' := of_decide_eq_true hchk
  refine ⟨hdec.1, nat_target_le_real n R.ncard ?_⟩
  have h1 : R.ncard ≤ (Rect1 n).ncard + (Rect2 n).ncard + (Rect3 n).ncard + (Rect4 n).ncard +
      (Corner2 n).ncard + (ExcSet n).ncard + (TailLangs n).ncard := hdec.2
  have h2 := hexc.2; have h3 := htail.2
  omega

def midCheckBlock (t T n : ℕ) : Bool :=
  decide (coreExactInt n + corner2Int n + excCaseAInt n + 3 * (t + 1) + T ≤
    2 * n ^ 2 + (2618033 * n) / 1000000 + 1)

lemma midCheckBlock_sound (b t M T : ℕ) (hb3000 : b ≤ 3000) (hM26 : M ≤ 26)
    (ht : b * 1000000 ≤ phiLoTbl (2 * t + 2))
    (hM : (b + 1) * invHiTbl (M + 1) ≤ 1236067)
    (hT : tailFastInt b M ≤ T) :
    ∀ n, 2 ≤ n → n ≤ b → midCheckBlock t T n = true →
      let R := Lang n '' {q : State | Reachable n q ∧ Live n q}
      R.Finite ∧ (R.ncard : ℝ) ≤ 2 * (n : ℝ) ^ 2 + φ ^ 2 * (n : ℝ) + 1 := by
  intro n hn2 hnb hchk R
  have hcore := core_card_le_coreExactInt n hn2 (by omega)
  have hcor := corner2_card_le_int n (by omega)
  have hexc := exc_mid_card_le n t hn2 (by omega) (exc_t_hyp_of_int n b t hnb ht)
  have htail := tail_fast_card_le n b M hn2 hnb hM26 (tail_M_hyp_of_int n b M hnb hM)
  have hdec := core_tail_decomp n hn2 htail.1 hexc.1
  unfold midCheckBlock at hchk
  have hchk' := of_decide_eq_true hchk
  refine ⟨hdec.1, nat_target_le_real n R.ncard ?_⟩
  have h1 : R.ncard ≤ (Rect1 n).ncard + (Rect2 n).ncard + (Rect3 n).ncard + (Rect4 n).ncard +
      (Corner2 n).ncard + (ExcSet n).ncard + (TailLangs n).ncard := hdec.2
  have h2 := hexc.2; have h3 := htail.2
  omega

def exactCheck (n : ℕ) : Bool :=
  decide (coreExactInt n + corner2Int n + excCaseAInt n + excCaseBInt n 5 + tailExactInt n 14 ≤
    2 * n ^ 2 + (2618033 * n) / 1000000 + 1)

lemma exactCheck_sound : ∀ n, 2 ≤ n → n ≤ 284 → exactCheck n = true →
    let R := Lang n '' {q : State | Reachable n q ∧ Live n q}
    R.Finite ∧ (R.ncard : ℝ) ≤ 2 * (n : ℝ) ^ 2 + φ ^ 2 * (n : ℝ) + 1 := by
  intro n hn2 hnb hchk R
  have hcore := core_card_le_coreExactInt n hn2 (by omega)
  have hcor := corner2_card_le_int n (by omega)
  have hexc := exc_exact_card_le n 5 hn2 (by omega) le_rfl
    (exc_t_hyp_of_int n 284 5 hnb (by decide))
  have htail := tail_exact_card_le n 14 hn2 (by omega)
    (tail_M_hyp_of_int n 284 14 hnb (by decide))
  have hdec := core_tail_decomp n hn2 htail.1 hexc.1
  unfold exactCheck at hchk
  have hchk' := of_decide_eq_true hchk
  refine ⟨hdec.1, nat_target_le_real n R.ncard ?_⟩
  have h1 : R.ncard ≤ (Rect1 n).ncard + (Rect2 n).ncard + (Rect3 n).ncard + (Rect4 n).ncard +
      (Corner2 n).ncard + (ExcSet n).ncard + (TailLangs n).ncard := hdec.2
  have h2 := hexc.2; have h3 := htail.2
  omega

-- Chunked kernel decide verifications for [2, 1864)
private lemma exact_c0 : allRangePow2 exactCheck 6 2 = true := by decide
private lemma exact_c1 : allRangePow2 exactCheck 6 66 = true := by decide
private lemma exact_c2 : allRangePow2 exactCheck 6 130 = true := by decide
private lemma exact_c3 : allRangePow2 exactCheck 6 194 = true := by decide
private lemma exact_c4 : allRangePow2 (fun n => decide (285 ≤ n) || exactCheck n) 5 258 = true := by decide

private lemma mid5_c0 : allRangePow2 (fun n => decide (322 ≤ n) || midCheckBlock 5 64 n) 6 285 = true := by decide

private lemma mid6_a0 : allRangePow2 (midCheck 6 16) 5 322 = true := by decide
private lemma mid6_a1 : allRangePow2 (midCheckBlock 6 76) 5 354 = true := by decide
private lemma mid6_a2 : allRangePow2 (midCheckBlock 6 83) 5 386 = true := by decide
private lemma mid6_a3 : allRangePow2 (midCheckBlock 6 91) 5 418 = true := by decide
private lemma mid6_a4 : allRangePow2 (midCheckBlock 6 98) 5 450 = true := by decide
private lemma mid6_a5 : allRangePow2 (midCheckBlock 6 106) 5 482 = true := by decide
private lemma mid6_a6 : allRangePow2 (midCheckBlock 6 113) 5 514 = true := by decide
private lemma mid6_a7 : allRangePow2 (midCheckBlock 6 117) 5 546 = true := by decide
private lemma mid6_c2 : allRangePow2 (midCheckBlock 6 142) 7 578 = true := by decide
private lemma mid6_c3 : allRangePow2 (midCheckBlock 6 166) 7 706 = true := by decide
private lemma mid6_c4 : allRangePow2 (fun n => decide (840 ≤ n) || midCheckBlock 6 166 n) 3 834 = true := by decide

private lemma mid7_c0 : allRangePow2 (midCheckBlock 7 198) 7 840 = true := by decide
private lemma mid7_c1 : allRangePow2 (midCheckBlock 7 214) 7 968 = true := by decide
private lemma mid7_c2 : allRangePow2 (midCheckBlock 7 236) 7 1096 = true := by decide
private lemma mid7_c3 : allRangePow2 (midCheckBlock 7 258) 7 1224 = true := by decide
private lemma mid7_c4 : allRangePow2 (midCheckBlock 7 280) 7 1352 = true := by decide
private lemma mid7_c5 : allRangePow2 (midCheckBlock 7 297) 7 1480 = true := by decide
private lemma mid7_c6 : allRangePow2 (midCheckBlock 7 376) 7 1608 = true := by decide
private lemma mid7_c7 : allRangePow2 (midCheckBlock 7 395) 7 1736 = true := by decide

lemma main_small_n (n : ℕ) (hn2 : 2 ≤ n) (hn : n < 16000) :
    let R := Lang n '' {q : State | Reachable n q ∧ Live n q}
    R.Finite ∧ (R.ncard : ℝ) ≤ 2 * (n : ℝ) ^ 2 + φ ^ 2 * (n : ℝ) + 1 := by
  by_cases h1 : n < 285
  · refine exactCheck_sound n hn2 (by omega) ?_
    by_cases c0 : n < 66
    · exact allRangePow2_spec _ 6 2 exact_c0 n hn2 (by omega)
    · by_cases c1 : n < 130
      · exact allRangePow2_spec _ 6 66 exact_c1 n (by omega) (by omega)
      · by_cases c2 : n < 194
        · exact allRangePow2_spec _ 6 130 exact_c2 n (by omega) (by omega)
        · by_cases c3 : n < 258
          · exact allRangePow2_spec _ 6 194 exact_c3 n (by omega) (by omega)
          · have h := allRangePow2_spec _ 5 258 exact_c4 n (by omega) (by omega)
            simp only [Bool.or_eq_true, decide_eq_true_eq] at h
            exact h.resolve_left (by omega)
  · by_cases h2 : n < 322
    · refine midCheckBlock_sound 321 5 14 64 (by omega) (by omega) (by decide) (by decide) (by decide) n hn2 (by omega) ?_
      have h := allRangePow2_spec _ 6 285 mid5_c0 n (by omega) (by omega)
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      exact h.resolve_left (by omega)
    · by_cases h3 : n < 840
      · by_cases a0 : n < 354
        · exact midCheck_sound 353 6 16 (by omega) (by omega) (by decide) (by decide) n hn2 (by omega)
            (allRangePow2_spec _ 5 322 mid6_a0 n (by omega) (by omega))
        · by_cases a1 : n < 386
          · exact midCheckBlock_sound 385 6 16 76 (by omega) (by omega) (by decide) (by decide) (by decide) n hn2 (by omega)
              (allRangePow2_spec _ 5 354 mid6_a1 n (by omega) (by omega))
          · by_cases a2 : n < 418
            · exact midCheckBlock_sound 417 6 16 83 (by omega) (by omega) (by decide) (by decide) (by decide) n hn2 (by omega)
                (allRangePow2_spec _ 5 386 mid6_a2 n (by omega) (by omega))
            · by_cases a3 : n < 450
              · exact midCheckBlock_sound 449 6 16 91 (by omega) (by omega) (by decide) (by decide) (by decide) n hn2 (by omega)
                  (allRangePow2_spec _ 5 418 mid6_a3 n (by omega) (by omega))
              · by_cases a4 : n < 482
                · exact midCheckBlock_sound 481 6 16 98 (by omega) (by omega) (by decide) (by decide) (by decide) n hn2 (by omega)
                    (allRangePow2_spec _ 5 450 mid6_a4 n (by omega) (by omega))
                · by_cases a5 : n < 514
                  · exact midCheckBlock_sound 513 6 16 106 (by omega) (by omega) (by decide) (by decide) (by decide) n hn2 (by omega)
                      (allRangePow2_spec _ 5 482 mid6_a5 n (by omega) (by omega))
                  · by_cases a6 : n < 546
                    · exact midCheckBlock_sound 545 6 16 113 (by omega) (by omega) (by decide) (by decide) (by decide) n hn2 (by omega)
                        (allRangePow2_spec _ 5 514 mid6_a6 n (by omega) (by omega))
                    · by_cases a7 : n < 578
                      · exact midCheckBlock_sound 577 6 16 117 (by omega) (by omega) (by decide) (by decide) (by decide) n hn2 (by omega)
                          (allRangePow2_spec _ 5 546 mid6_a7 n (by omega) (by omega))
                      · by_cases c2 : n < 706
                        · exact midCheckBlock_sound 705 6 16 142 (by omega) (by omega) (by decide) (by decide) (by decide) n hn2 (by omega)
                            (allRangePow2_spec _ 7 578 mid6_c2 n (by omega) (by omega))
                        · by_cases c3 : n < 834
                          · exact midCheckBlock_sound 833 6 16 166 (by omega) (by omega) (by decide) (by decide) (by decide) n hn2 (by omega)
                              (allRangePow2_spec _ 7 706 mid6_c3 n (by omega) (by omega))
                          · refine midCheckBlock_sound 839 6 16 166 (by omega) (by omega) (by decide) (by decide) (by decide) n hn2 (by omega) ?_
                            have h := allRangePow2_spec _ 3 834 mid6_c4 n (by omega) (by omega)
                            simp only [Bool.or_eq_true, decide_eq_true_eq] at h
                            exact h.resolve_left (by omega)
      · by_cases h4 : n < 1864
        · by_cases c0 : n < 968
          · exact midCheckBlock_sound 967 7 18 198 (by omega) (by omega) (by decide) (by decide) (by decide) n hn2 (by omega)
              (allRangePow2_spec _ 7 840 mid7_c0 n (by omega) (by omega))
          · by_cases c1 : n < 1096
            · exact midCheckBlock_sound 1095 7 18 214 (by omega) (by omega) (by decide) (by decide) (by decide) n hn2 (by omega)
                (allRangePow2_spec _ 7 968 mid7_c1 n (by omega) (by omega))
            · by_cases c2 : n < 1224
              · exact midCheckBlock_sound 1223 7 18 236 (by omega) (by omega) (by decide) (by decide) (by decide) n hn2 (by omega)
                  (allRangePow2_spec _ 7 1096 mid7_c2 n (by omega) (by omega))
              · by_cases c3 : n < 1352
                · exact midCheckBlock_sound 1351 7 18 258 (by omega) (by omega) (by decide) (by decide) (by decide) n hn2 (by omega)
                    (allRangePow2_spec _ 7 1224 mid7_c3 n (by omega) (by omega))
                · by_cases c4 : n < 1480
                  · exact midCheckBlock_sound 1479 7 18 280 (by omega) (by omega) (by decide) (by decide) (by decide) n hn2 (by omega)
                      (allRangePow2_spec _ 7 1352 mid7_c4 n (by omega) (by omega))
                  · by_cases c5 : n < 1608
                    · exact midCheckBlock_sound 1607 7 18 297 (by omega) (by omega) (by decide) (by decide) (by decide) n hn2 (by omega)
                        (allRangePow2_spec _ 7 1480 mid7_c5 n (by omega) (by omega))
                    · by_cases c6 : n < 1736
                      · exact midCheckBlock_sound 1735 7 18 376 (by omega) (by omega) (by decide) (by decide) (by decide) n hn2 (by omega)
                          (allRangePow2_spec _ 7 1608 mid7_c6 n (by omega) (by omega))
                      · exact midCheckBlock_sound 1863 7 18 395 (by omega) (by omega) (by decide) (by decide) (by decide) n hn2 (by omega)
                          (allRangePow2_spec _ 7 1736 mid7_c7 n (by omega) (by omega))
        · by_cases i0 : n ≤ 2083
          · exact interval_check_sound 1864 2083 8 7 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) n (by omega) i0
          · by_cases i1 : n ≤ 2404
            · exact interval_check_sound 2084 2404 9 8 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) n (by omega) i1
            · by_cases i2 : n ≤ 3041
              · exact interval_check_sound 2405 3041 9 8 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) n (by omega) i2
              · by_cases i3 : n ≤ 4025
                · exact interval_check_sound 3042 4025 9 8 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) n (by omega) i3
                · by_cases i4 : n ≤ 5530
                  · exact interval_check_sound 4026 5530 9 8 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) n (by omega) i4
                  · by_cases i5 : n ≤ 8052
                    · exact interval_check_sound 5531 8052 10 9 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) n (by omega) i5
                    · by_cases i6 : n ≤ 14030
                      · exact interval_check_sound 8053 14030 10 9 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) n (by omega) i6
                      · exact interval_check_sound 14031 15999 11 10 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) n (by omega) (by omega)

private lemma zeckendorf_exists (r : ℕ) :
    ∀ x < Nat.fib (r + 2), ∃ w : List Bool, w.length = r ∧ Valid w ∧ value w = x := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro x hx
    match r with
    | 0 =>
      have hx0 : x = 0 := by simp [Nat.fib_two] at hx; omega
      exact ⟨[], rfl, valid_nil, by simp [value_nil, hx0]⟩
    | 1 =>
      have hx2 : x < 2 := by
        have : Nat.fib (1 + 2) = 2 := by decide
        omega
      rcases eq_or_ne x 0 with rfl | hx1
      · exact ⟨[false], rfl, valid_cons_iff.mpr ⟨valid_nil, by simp⟩,
          by simp [value_cons, value_nil]⟩
      · have : x = 1 := by omega
        subst this
        exact ⟨[true], rfl, valid_cons_iff.mpr ⟨valid_nil, by simp⟩,
          by simp [value_cons, value_nil, Nat.fib_two]⟩
    | r + 2 =>
      by_cases hlt : x < Nat.fib (r + 3)
      · obtain ⟨w, hlen, hval, hv⟩ := ih (r + 1) (by omega) x hlt
        refine ⟨false :: w, by simp [hlen], valid_cons_iff.mpr ⟨hval, by simp⟩, ?_⟩
        simp [value_cons, hv]
      · have hfib : Nat.fib (r + 2 + 2) = Nat.fib (r + 2) + Nat.fib (r + 3) := by
          simpa [Nat.add_assoc] using Nat.fib_add_two (n := r + 2)
        have hx' : x - Nat.fib (r + 3) < Nat.fib (r + 2) := by omega
        obtain ⟨w, hlen, hval, hv⟩ := ih r (by omega) (x - Nat.fib (r + 3)) hx'
        refine ⟨true :: false :: w, by simp [hlen], ?_, ?_⟩
        · exact valid_cons_iff.mpr ⟨valid_cons_iff.mpr ⟨hval, by simp⟩, by simp⟩
        · simp only [value_cons, List.length_cons, hlen, Bool.false_eq_true, ↓reduceIte, add_zero, hv,
            show r + 1 + 2 = r + 3 by omega]
          omega

private def sigOfLang (L : Set (List (Bool × Bool))) : Set (ℕ × ℕ × ℕ) :=
  (fun v : List (Bool × Bool) => (v.length, value (v.map Prod.fst), value (v.map Prod.snd))) '' L

private lemma run0_start_some (n : ℕ) (u : List (Bool × Bool))
    (hu1 : Valid (u.map Prod.fst)) (hu2 : Valid (u.map Prod.snd)) :
    ∃ q : State, run0 n start0 u = some q ∧
      ∀ v : List (Bool × Bool),
        v ∈ Lang n q ↔
          Valid ((u ++ v).map Prod.fst) ∧ Valid ((u ++ v).map Prod.snd) ∧
            value ((u ++ v).map Prod.snd) = n * value ((u ++ v).map Prod.fst) := by
  classical
  have hrun := run0_start_eq n u
  rw [if_pos ⟨hu1, hu2⟩] at hrun
  let q : State := ((u.map Prod.fst).getLastD false, (u.map Prod.snd).getLastD false,
    (value (u.map Prod.snd) : ℤ) - (n : ℤ) * (value (u.map Prod.fst) : ℤ),
    (value0 (u.map Prod.snd) : ℤ) - (n : ℤ) * (value0 (u.map Prod.fst) : ℤ))
  have hrun' : run0 n start0 u = some q := hrun
  refine ⟨q, hrun', fun v => ?_⟩
  have happ : v ∈ Lang n q ↔ u ++ v ∈ Lang n start0 := by
    simp only [Lang, Set.mem_setOf, run0_append, hrun', Option.bind_some]
  rw [happ, lang_start0_iff]

private lemma sig_from_lang {n : ℕ} {S : Set (ℕ × ℕ × ℕ)} {u : List (Bool × Bool)}
    (hu1 : Valid (u.map Prod.fst)) (hu2 : Valid (u.map Prod.snd))
    (hsub_bound : ∀ t ∈ S, t.2.1 < Nat.fib (t.1 + 2) ∧ t.2.2 < Nat.fib (t.1 + 2))
    (heq : {v : List (Bool × Bool) |
      Valid ((u ++ v).map Prod.fst) ∧ Valid ((u ++ v).map Prod.snd) ∧
        value ((u ++ v).map Prod.snd) = n * value ((u ++ v).map Prod.fst)} =
      {v : List (Bool × Bool) |
        Valid (v.map Prod.fst) ∧ Valid (v.map Prod.snd) ∧
          (v.length, value (v.map Prod.fst), value (v.map Prod.snd)) ∈ S}) :
    ∃ q : State, Reachable n q ∧ S = sigOfLang (Lang n q) := by
  obtain ⟨q, hq, hlang⟩ := run0_start_some n u hu1 hu2
  refine ⟨q, ⟨u, hq⟩, ?_⟩
  ext t
  rcases t with ⟨r, x, y⟩
  constructor
  · intro ht
    obtain ⟨hx, hy⟩ := hsub_bound (r, x, y) ht
    obtain ⟨wx, hwx_len, hwx_val, hwx_v⟩ := zeckendorf_exists r x hx
    obtain ⟨wy, hwy_len, hwy_val, hwy_v⟩ := zeckendorf_exists r y hy
    let v : List (Bool × Bool) := wx.zip wy
    have hvfst : v.map Prod.fst = wx := List.map_fst_zip (by omega)
    have hvsnd : v.map Prod.snd = wy := List.map_snd_zip (by omega)
    have hvlen : v.length = r := by simp [v, hwx_len, hwy_len]
    have hv_rhs : Valid (v.map Prod.fst) ∧ Valid (v.map Prod.snd) ∧
        (v.length, value (v.map Prod.fst), value (v.map Prod.snd)) ∈ S := by
      rw [hvfst, hvsnd, hvlen, hwx_v, hwy_v]
      exact ⟨hwx_val, hwy_val, ht⟩
    have hv_lhs : Valid ((u ++ v).map Prod.fst) ∧ Valid ((u ++ v).map Prod.snd) ∧
        value ((u ++ v).map Prod.snd) = n * value ((u ++ v).map Prod.fst) := by
      have hmem : v ∈ {v : List (Bool × Bool) |
          Valid (v.map Prod.fst) ∧ Valid (v.map Prod.snd) ∧
            (v.length, value (v.map Prod.fst), value (v.map Prod.snd)) ∈ S} := hv_rhs
      rw [← heq] at hmem
      exact hmem
    refine ⟨v, (hlang v).mpr hv_lhs, ?_⟩
    simp [hvfst, hvsnd, hvlen, hwx_v, hwy_v]
  · rintro ⟨v, hv, htv⟩
    have hv_lhs := (hlang v).mp hv
    have hmem : v ∈ {v : List (Bool × Bool) |
        Valid ((u ++ v).map Prod.fst) ∧ Valid ((u ++ v).map Prod.snd) ∧
          value ((u ++ v).map Prod.snd) = n * value ((u ++ v).map Prod.fst)} := hv_lhs
    rw [heq] at hmem
    rw [← htv]
    exact hmem.2.2

theorem h1_proved : OMA.R_oeis_a372846_R1.H1 := by
  classical
  intro n hn2 _
  have hmain :
      let R := Lang n '' {q : State | Reachable n q ∧ Live n q}
      R.Finite ∧ (R.ncard : ℝ) ≤ 2 * (n : ℝ) ^ 2 + φ ^ 2 * (n : ℝ) + 1 := by
    by_cases hlt : n < 16000
    · exact main_small_n n hn2 hlt
    · exact main_large_n n (by omega)
  obtain ⟨hfin, hcard⟩ := hmain
  let R := Lang n '' {q : State | Reachable n q ∧ Live n q}
  have hfin_img : (sigOfLang '' R).Finite := hfin.image sigOfLang
  refine ⟨hfin_img.toFinset, ?_, ?_⟩
  · have h1 : (hfin_img.toFinset.card : ℝ) ≤ (R.ncard : ℝ) := by
      rw [← Set.ncard_eq_toFinset_card _ hfin_img]
      exact_mod_cast Set.ncard_image_le hfin
    exact h1.trans (by simpa only [φ] using hcard)
  · intro u hu1 hu2 hne
    have hprof := (OMA.R_oeis_a372846_R1.residual_profile n u hu1 hu2).trans
      (OMA.R_oeis_a372846_R1.profile_fromNumbers n u)
    obtain ⟨q, hreach, hSeq⟩ := sig_from_lang hu1 hu2
      (fun t ht => ⟨lt_of_lt_of_le ht.1 (Nat.fib_mono (by omega)),
                    lt_of_lt_of_le ht.2.1 (Nat.fib_mono (by omega))⟩)
      hprof
    have hlive : Live n q := by
      obtain ⟨t, ht⟩ := hne
      rw [hSeq] at ht
      obtain ⟨v, hv, _⟩ := ht
      exact ⟨v, hv⟩
    rw [Set.Finite.mem_toFinset, hSeq]
    exact ⟨Lang n q, ⟨q, ⟨hreach, hlive⟩, rfl⟩, rfl⟩

end OMA_A372846

theorem OMA.solution : OMA.R_oeis_a372846_R1.H1 :=
  OMA_A372846.h1_proved
