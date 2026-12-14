import OMAStatements.S_oeis_a105216

namespace OMA.S_oeis_a105216

/-- 2x2 natural-number matrices represented as nested pairs `((a, b), (c, d))`. -/
abbrev q0 := (ℕ × ℕ) × (ℕ × ℕ)

def q1 (A B : q0) : q0 :=
  ((A.1.1 * B.1.1 + A.1.2 * B.2.1, A.1.1 * B.1.2 + A.1.2 * B.2.2),
   (A.2.1 * B.1.1 + A.2.2 * B.2.1, A.2.1 * B.1.2 + A.2.2 * B.2.2))

def q2 (A : q0) : q0 := ((A.1.1, A.2.1), (A.1.2, A.2.2))

def q3 : q0 := ((1, 0), (0, 1))

def q4 (x : ℕ) : q0 := ((x, 1), (1, 0))

def q5 : List ℕ → q0
  | [] => q3
  | x :: xs => q1 (q4 x) (q5 xs)

/-- The continuant `q6(x_1, ..., x_k)`. -/
def q6 (xs : List ℕ) : ℕ := (q5 xs).1.1

lemma q7 (A : q0) : q1 q3 A = A := by
  rcases A with ⟨⟨a, b⟩, ⟨c, d⟩⟩; simp [q1, q3]

lemma q8 (A : q0) : q1 A q3 = A := by
  rcases A with ⟨⟨a, b⟩, ⟨c, d⟩⟩; simp [q1, q3]

lemma q9 (A B C : q0) : q1 (q1 A B) C = q1 A (q1 B C) := by
  rcases A with ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩
  rcases B with ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩
  rcases C with ⟨⟨c1, c2⟩, ⟨c3, c4⟩⟩
  simp only [q1, Prod.mk.injEq]
  refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

lemma q10 (A B : q0) : q2 (q1 A B) = q1 (q2 B) (q2 A) := by
  rcases A with ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩
  rcases B with ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩
  simp only [q1, q2, Prod.mk.injEq]
  refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

lemma q11 (u v : List ℕ) : q5 (u ++ v) = q1 (q5 u) (q5 v) := by
  induction u with
  | nil => simp [q5, q7]
  | cons x u ih => simp [q5, ih, q9]

lemma q12 (v : List ℕ) : q5 v.reverse = q2 (q5 v) := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    rw [List.reverse_cons, q11, ih, q5, q5, q8]
    simp only [q5, q10]
    rfl

lemma q13 (xs : List ℕ) : q6 xs.reverse = q6 xs := by
  unfold q6; rw [q12]; rfl

lemma q14 (x : ℕ) (xs : List ℕ) :
    (q5 (x :: xs)).1.1 = x * (q5 xs).1.1 + (q5 xs).2.1 := by
  simp [q5, q1, q4]

lemma q15 (x : ℕ) (xs : List ℕ) :
    (q5 (x :: xs)).2.1 = (q5 xs).1.1 := by
  simp [q5, q1, q4]

lemma q16 (xs : List ℕ) (x : ℕ) :
    (q5 (xs ++ [x])).1.1 = x * (q5 xs).1.1 + (q5 xs).1.2 := by
  rw [q11]; simp [q5, q1, q4, q3]; ring

lemma q17 (xs : List ℕ) (x : ℕ) :
    (q5 (xs ++ [x])).1.2 = (q5 xs).1.1 := by
  rw [q11]; simp [q5, q1, q4, q3]

lemma q18 (x y : ℕ) (xs : List ℕ) : q6 (x :: y :: xs) = x * q6 (y :: xs) + q6 xs := by
  unfold q6; rw [q14, q15]

lemma q19 (u v : List ℕ) (c d : ℕ) (hcd : c ≤ d) :
    q6 (u ++ c :: v) ≤ q6 (u ++ d :: v) := by
  unfold q6
  rw [q11, q11]
  simp only [q5, q1, q4]
  have hmul : c * ((q5 u).1.1 * (q5 v).1.1) ≤ d * ((q5 u).1.1 * (q5 v).1.1) :=
    Nat.mul_le_mul_right _ hcd
  calc (q5 u).1.1 * (c * (q5 v).1.1 + 1 * (q5 v).2.1) +
        (q5 u).1.2 * (1 * (q5 v).1.1 + 0 * (q5 v).2.1)
      = c * ((q5 u).1.1 * (q5 v).1.1) +
          ((q5 u).1.1 * (q5 v).2.1 + (q5 u).1.2 * (q5 v).1.1) := by ring
    _ ≤ d * ((q5 u).1.1 * (q5 v).1.1) +
          ((q5 u).1.1 * (q5 v).2.1 + (q5 u).1.2 * (q5 v).1.1) := by linarith
    _ = (q5 u).1.1 * (d * (q5 v).1.1 + 1 * (q5 v).2.1) +
          (q5 u).1.2 * (1 * (q5 v).1.1 + 0 * (q5 v).2.1) := by ring

lemma q20 (xs : List ℕ) (hpos : ∀ x ∈ xs, 1 ≤ x) : 1 ≤ q6 xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    unfold q6 at ih ⊢
    rw [q14]
    have hx := hpos x (by simp)
    have hxs := ih (fun y hy => hpos y (by simp [hy]))
    nlinarith

lemma q21 (xs : List ℕ) (hpos : ∀ x ∈ xs, 1 ≤ x) :
    (q5 xs).2.1 ≤ (q5 xs).1.1 := by
  cases xs with
  | nil => decide
  | cons x xs =>
    rw [q14, q15]
    have hx := hpos x (by simp)
    have hxs := q20 xs (fun y hy => hpos y (by simp [hy]))
    unfold q6 at hxs
    nlinarith

lemma q22 (x : ℕ) (xs : List ℕ) (hpos : ∀ y ∈ x :: xs, 1 ≤ y)
    (h : 2 ≤ x ∨ xs ≠ []) : (q5 (x :: xs)).2.1 < (q5 (x :: xs)).1.1 := by
  rw [q14, q15]
  have hx := hpos x (by simp)
  have hxs := q20 xs (fun y hy => hpos y (by simp [hy]))
  unfold q6 at hxs
  rcases h with hx2 | hne
  · nlinarith
  · cases xs with
    | nil => exact absurd rfl hne
    | cons y rest =>
      rw [q15]
      have hrest := q20 rest (fun z hz => hpos z (by simp [hz]))
      unfold q6 at hrest
      nlinarith

lemma q23 (xs : List ℕ) (hne : xs ≠ []) (hpos : ∀ x ∈ xs, 1 ≤ x) :
    1 ≤ (q5 xs).2.1 := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons x xs =>
    rw [q15]
    exact q20 xs (fun y hy => hpos y (by simp [hy]))

lemma q24 (xs : List ℕ) (hne : xs ≠ []) (hpos : ∀ x ∈ xs, 1 ≤ x) :
    1 ≤ (q5 xs).1.2 := by
  have h : (q5 xs).1.2 = (q5 xs.reverse).2.1 := by rw [q12]; rfl
  rw [h]
  exact q23 xs.reverse (by simp [hne]) (fun y hy => hpos y (List.mem_reverse.mp hy))

lemma q25 (xs : List ℕ) (hne : xs ≠ []) (hpos : ∀ x ∈ xs, 1 ≤ x) :
    cfVal xs = ((q5 xs).1.1 : ℚ) / ((q5 xs).2.1 : ℚ) ∧
    Nat.Coprime (q5 xs).1.1 (q5 xs).2.1 := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil =>
      refine ⟨?_, ?_⟩
      · simp [cfVal, q5, q1, q4, q3]
      · simp [q5, q1, q4, q3]
    | cons y rest =>
      obtain ⟨hval, hcop⟩ := ih (by simp) (fun z hz => hpos z (by simp [hz]))
      have hp1 : 1 ≤ (q5 (y :: rest)).1.1 := q20 _ (fun z hz => hpos z (by simp [hz]))
      have hp2 : 1 ≤ (q5 (y :: rest)).2.1 := q23 _ (by simp) (fun z hz => hpos z (by simp [hz]))
      refine ⟨?_, ?_⟩
      · rw [show cfVal (x :: y :: rest) = (x : ℚ) + (cfVal (y :: rest))⁻¹ from rfl,
          hval, q14 x (y :: rest), q15 x (y :: rest)]
        have h1q : ((q5 (y :: rest)).1.1 : ℚ) ≠ 0 := by positivity
        have h2q : ((q5 (y :: rest)).2.1 : ℚ) ≠ 0 := by positivity
        push_cast
        field_simp
      · rw [q14 x (y :: rest), q15 x (y :: rest), add_comm, mul_comm x]
        exact (Nat.coprime_add_mul_left_left _ _ _).mpr hcop.symm

lemma q26 (x : ℕ) (xs : List ℕ) (hpos : ∀ y ∈ x :: xs, 1 ≤ y) :
    (cfVal (x :: xs)).den = q6 xs := by
  obtain ⟨hval, hcop⟩ := q25 (x :: xs) (by simp) hpos
  have hp1 : 1 ≤ (q5 (x :: xs)).1.1 := q20 (x :: xs) hpos
  have hp2 : 1 ≤ (q5 (x :: xs)).2.1 := q23 (x :: xs) (by simp) hpos
  have hnum_eq : ((cfVal (x :: xs)).num : ℚ) / ((cfVal (x :: xs)).den : ℚ) =
      ((q5 (x :: xs)).1.1 : ℚ) / ((q5 (x :: xs)).2.1 : ℚ) := by
    rw [Rat.num_div_den, hval]
  have hcross : (cfVal (x :: xs)).num * ((q5 (x :: xs)).2.1 : ℤ) =
      ((q5 (x :: xs)).1.1 : ℤ) * ((cfVal (x :: xs)).den : ℤ) := by
    have hq : ((cfVal (x :: xs)).num : ℚ) * ((q5 (x :: xs)).2.1 : ℚ) =
        ((q5 (x :: xs)).1.1 : ℚ) * ((cfVal (x :: xs)).den : ℚ) := by
      have hd1 : ((cfVal (x :: xs)).den : ℚ) ≠ 0 := by exact_mod_cast (cfVal (x :: xs)).den_nz
      have hd2 : ((q5 (x :: xs)).2.1 : ℚ) ≠ 0 := by positivity
      field_simp at hnum_eq
      linarith
    exact_mod_cast hq
  have hnonneg : 0 ≤ (cfVal (x :: xs)).num := by
    have : (0 : ℤ) ≤ ((q5 (x :: xs)).1.1 : ℤ) * ((cfVal (x :: xs)).den : ℤ) := by positivity
    have h2 : (0 : ℤ) < ((q5 (x :: xs)).2.1 : ℤ) := by omega
    nlinarith
  have hnat : (cfVal (x :: xs)).num.natAbs * (q5 (x :: xs)).2.1 =
      (q5 (x :: xs)).1.1 * (cfVal (x :: xs)).den := by
    zify
    rw [abs_of_nonneg hnonneg]
    exact hcross
  have hdvd1 : (q5 (x :: xs)).2.1 ∣ (cfVal (x :: xs)).den :=
    hcop.symm.dvd_of_dvd_mul_left ⟨(cfVal (x :: xs)).num.natAbs, by linarith⟩
  have hdvd2 : (cfVal (x :: xs)).den ∣ (q5 (x :: xs)).2.1 :=
    (cfVal (x :: xs)).reduced.symm.dvd_of_dvd_mul_left ⟨(q5 (x :: xs)).1.1, by linarith⟩
  have heq : (cfVal (x :: xs)).den = (q5 (x :: xs)).2.1 := Nat.dvd_antisymm hdvd2 hdvd1
  rw [heq, q15]
  rfl

/-- Master reversal identity: reversing a subword `v` inside `u ++ v ++ w`. -/
lemma q27 (u v w : List ℕ) :
    (q6 (u ++ v.reverse ++ w) : ℤ) - (q6 (u ++ v ++ w) : ℤ) =
      (((q5 u).1.1 : ℤ) * ((q5 w).2.1 : ℤ) - ((q5 u).1.2 : ℤ) * ((q5 w).1.1 : ℤ)) *
      (((q5 v).2.1 : ℤ) - ((q5 v).1.2 : ℤ)) := by
  unfold q6
  rw [q11, q11, q11, q11, q12]
  simp only [q1, q2]
  push_cast
  ring

lemma q28 (L : List ℕ) (M : ℕ) (hne : L ≠ []) (hpos : ∀ y ∈ L, 1 ≤ y)
    (hlt : ∀ y ∈ L, y < M) :
    (q5 (L ++ [M])).1.2 < (q5 (L ++ [M])).2.1 := by
  cases L with
  | nil => exact absurd rfl hne
  | cons x L' =>
    rw [q17 (x :: L') M, List.cons_append, q15 x (L' ++ [M]),
      q14 x L', q16 L' M]
    have hx : x < M := hlt x (by simp)
    have hLpos : ∀ y ∈ L', 1 ≤ y := fun y hy => hpos y (by simp [hy])
    have h11 : 1 ≤ (q5 L').1.1 := q20 L' hLpos
    have h21 : (q5 L').2.1 ≤ (q5 L').1.1 := q21 L' hLpos
    cases L' with
    | nil => simp [q5, q3]; omega
    | cons z rest =>
      have h12 : 1 ≤ (q5 (z :: rest)).1.2 := q24 _ (by simp) hLpos
      nlinarith

lemma q29 (R : List ℕ) (M : ℕ) (hne : R ≠ []) (hpos : ∀ y ∈ R, 1 ≤ y)
    (hlt : ∀ y ∈ R, y < M) :
    (q5 (M :: R)).2.1 < (q5 (M :: R)).1.2 := by
  have h := q28 R.reverse M (by simp [hne])
    (fun y hy => hpos y (List.mem_reverse.mp hy))
    (fun y hy => hlt y (List.mem_reverse.mp hy))
  have hr : R.reverse ++ [M] = (M :: R).reverse := by simp
  rw [hr, q12] at h
  exact h

lemma q30 (u' : List ℕ) (x y : ℕ) (rest : List ℕ)
    (hu : ∀ z ∈ u' ++ [x], 1 ≤ z) (hw : ∀ z ∈ y :: rest, 1 ≤ z)
    (hxy : y + 2 ≤ x ∨ (y + 1 ≤ x ∧ (rest = [] ∨ ∀ z ∈ rest, 2 ≤ z))) :
    (q5 (u' ++ [x])).1.2 * (q5 (y :: rest)).1.1 <
      (q5 (u' ++ [x])).1.1 * (q5 (y :: rest)).2.1 := by
  rw [q16 u' x, q17 u' x, q14 y rest, q15 y rest]
  have hU11 : 1 ≤ (q5 u').1.1 := q20 u' (fun z hz => hu z (by simp [hz]))
  have hR11 : 1 ≤ (q5 rest).1.1 := q20 rest (fun z hz => hw z (by simp [hz]))
  have hR21 : (q5 rest).2.1 ≤ (q5 rest).1.1 :=
    q21 rest (fun z hz => hw z (by simp [hz]))
  rcases hxy with h2 | ⟨h1, hrest⟩
  · have hposP : 1 ≤ (q5 u').1.1 * (q5 rest).1.1 := Nat.mul_pos hU11 hR11
    have hmul : (y + 2) * ((q5 u').1.1 * (q5 rest).1.1) ≤
        x * ((q5 u').1.1 * (q5 rest).1.1) := Nat.mul_le_mul_right _ h2
    have hleR : (q5 u').1.1 * (q5 rest).2.1 ≤ (q5 u').1.1 * (q5 rest).1.1 :=
      Nat.mul_le_mul_left _ hR21
    calc (q5 u').1.1 * (y * (q5 rest).1.1 + (q5 rest).2.1)
        = y * ((q5 u').1.1 * (q5 rest).1.1) + (q5 u').1.1 * (q5 rest).2.1 := by ring
      _ ≤ y * ((q5 u').1.1 * (q5 rest).1.1) + (q5 u').1.1 * (q5 rest).1.1 := by linarith
      _ < (y + 2) * ((q5 u').1.1 * (q5 rest).1.1) := by linarith
      _ ≤ x * ((q5 u').1.1 * (q5 rest).1.1) := hmul
      _ ≤ (x * (q5 u').1.1 + (q5 u').1.2) * (q5 rest).1.1 := by
          have : 0 ≤ (q5 u').1.2 * (q5 rest).1.1 := Nat.zero_le _
          linarith [show (x * (q5 u').1.1 + (q5 u').1.2) * (q5 rest).1.1 =
            x * ((q5 u').1.1 * (q5 rest).1.1) + (q5 u').1.2 * (q5 rest).1.1 by ring]
  · have hstrict : (q5 rest).2.1 < (q5 rest).1.1 := by
      rcases hrest with rfl | hge2
      · decide
      · cases rest with
        | nil => decide
        | cons z rest' =>
          exact q22 z rest' (fun t ht => hw t (by simp [ht])) (Or.inl (hge2 z (by simp)))
    have hmul : (y + 1) * ((q5 u').1.1 * (q5 rest).1.1) ≤
        x * ((q5 u').1.1 * (q5 rest).1.1) := Nat.mul_le_mul_right _ h1
    have hltR : (q5 u').1.1 * (q5 rest).2.1 < (q5 u').1.1 * (q5 rest).1.1 :=
      Nat.mul_lt_mul_of_pos_left hstrict hU11
    calc (q5 u').1.1 * (y * (q5 rest).1.1 + (q5 rest).2.1)
        = y * ((q5 u').1.1 * (q5 rest).1.1) + (q5 u').1.1 * (q5 rest).2.1 := by ring
      _ < y * ((q5 u').1.1 * (q5 rest).1.1) + (q5 u').1.1 * (q5 rest).1.1 := by linarith
      _ = (y + 1) * ((q5 u').1.1 * (q5 rest).1.1) := by ring
      _ ≤ x * ((q5 u').1.1 * (q5 rest).1.1) := hmul
      _ ≤ (x * (q5 u').1.1 + (q5 u').1.2) * (q5 rest).1.1 := by
          have : 0 ≤ (q5 u').1.2 * (q5 rest).1.1 := Nat.zero_le _
          linarith [show (x * (q5 u').1.1 + (q5 u').1.2) * (q5 rest).1.1 =
            x * ((q5 u').1.1 * (q5 rest).1.1) + (q5 u').1.2 * (q5 rest).1.1 by ring]

/-- Optimal arrangement of a strictly descending list `S`. -/
def q31 : List ℕ → List ℕ
  | [] => []
  | x :: xs => x :: (q31 xs).reverse

lemma q32 (S : List ℕ) : (q31 S).Perm S := by
  induction S with
  | nil => simp [q31]
  | cons x S ih =>
    simp only [q31]
    exact ((List.reverse_perm _).trans ih).cons x

lemma q33 (a b c d : ℕ) (rest : List ℕ) :
    q6 (q31 (a :: b :: c :: d :: rest)) =
      a * q6 (q31 (b :: c :: d :: rest)) + b * q6 (q31 (d :: rest)) + q6 (q31 rest) := by
  have h1 : q31 (a :: b :: c :: d :: rest) = a :: c :: ((q31 (d :: rest)).reverse ++ [b]) := by
    simp [q31]
  have h2 : (q31 (d :: rest)).reverse ++ [b] = (b :: q31 (d :: rest)).reverse := by simp
  have h3 : (q31 (b :: c :: d :: rest)).reverse = c :: ((q31 (d :: rest)).reverse ++ [b]) := by
    simp [q31]
  rw [h1, q18, ← h3, q13, h2, q13]
  have h4 : q31 (d :: rest) = d :: (q31 rest).reverse := rfl
  conv_lhs => rw [h4]
  rw [q18, q13, ← h4]
  ring

/-- Existence of a maximizer among permutations of `S`. -/
lemma q34 (f : List ℕ → ℕ) (S : List ℕ) :
    ∃ p, p.Perm S ∧ ∀ q, q.Perm S → f q ≤ f p := by
  have hne : S.permutations ≠ [] := by
    intro h
    have : S ∈ S.permutations := List.mem_permutations.mpr (List.Perm.refl S)
    rw [h] at this; simp at this
  have hex : ∀ l : List (List ℕ), l ≠ [] → ∃ p ∈ l, ∀ q ∈ l, f q ≤ f p := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons x l ih =>
      intro _
      cases l with
      | nil => exact ⟨x, by simp, fun q hq => by simp at hq; rw [hq]⟩
      | cons y l' =>
        obtain ⟨p, hp, hmax⟩ := ih (by simp)
        by_cases hfx : f x ≤ f p
        · refine ⟨p, List.mem_cons_of_mem x hp, fun q hq => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact hfx
          · exact hmax q hq'
        · refine ⟨x, List.mem_cons_self, fun q hq => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact le_rfl
          · exact le_trans (hmax q hq') (by omega)
  obtain ⟨p, hp, hmax⟩ := hex S.permutations hne
  exact ⟨p, List.mem_permutations.mp hp, fun q hq => hmax q (List.mem_permutations.mpr hq)⟩

/-- Core induction: when `u = u' ++ [x]` and `w = y :: w'` lie strictly above `S` with `y < x`,
`q31 S` maximizes `q6 (u ++ mid ++ w)` over all `mid.Perm S`. -/
lemma q35 : ∀ n : ℕ, ∀ S : List ℕ, S.length = n → S.Pairwise (· > ·) →
    (∀ t ∈ S, 1 ≤ t) →
    ∀ u' : List ℕ, ∀ x y : ℕ, ∀ w' : List ℕ,
      y < x →
      (∀ z ∈ u' ++ [x], 1 ≤ z) → (∀ z ∈ y :: w', 1 ≤ z) →
      (∀ z ∈ u' ++ [x], ∀ t ∈ S, t < z) → (∀ z ∈ y :: w', ∀ t ∈ S, t < z) →
      ∀ mid : List ℕ, mid.Perm S →
        q6 ((u' ++ [x]) ++ mid ++ (y :: w')) ≤ q6 ((u' ++ [x]) ++ q31 S ++ (y :: w')) := by
  intro n
  induction n with
  | zero =>
    intro S hlen _ _ u' x y w' _ _ _ _ _ mid hperm
    have hS : S = [] := List.eq_nil_of_length_eq_zero hlen
    subst hS
    rw [← List.Perm.nil_eq hperm.symm]; rfl
  | succ n ih =>
    intro S hlen hpw hpos u' x y w' hyx hu hw huS hwS mid hperm
    cases S with
    | nil => simp at hlen
    | cons M S' =>
      obtain ⟨hMgt, hpw'⟩ := List.pairwise_cons.mp hpw
      have hMpos : 1 ≤ M := hpos M (by simp)
      have hS'pos : ∀ t ∈ S', 1 ≤ t := fun t ht => hpos t (by simp [ht])
      obtain ⟨m, hm_perm, hm_max⟩ :=
        q34 (fun q => q6 ((u' ++ [x]) ++ q ++ (y :: w'))) (M :: S')
      refine le_trans (hm_max mid hperm) ?_
      have hMmem : M ∈ m := hm_perm.mem_iff.mpr (by simp)
      obtain ⟨L, R, hm_eq⟩ := List.append_of_mem hMmem
      have hL_nil : L = [] := by
        by_contra hLne
        have hLpos : ∀ t ∈ L, 1 ≤ t := fun t ht =>
          hpos t (hm_perm.mem_iff.mp (by rw [hm_eq]; simp [ht]))
        have hLlt : ∀ t ∈ L, t < M := by
          intro t ht
          have hnodup : m.Nodup := hm_perm.nodup_iff.mpr (hpw.imp (fun h => ne_of_gt h))
          rw [hm_eq] at hnodup
          have hneM : t ≠ M := by
            intro he; subst he
            have := List.nodup_append.mp hnodup
            exact this.2.2 t ht t List.mem_cons_self rfl
          have htS : t ∈ M :: S' := hm_perm.mem_iff.mp (by rw [hm_eq]; simp [ht])
          rcases List.mem_cons.mp htS with rfl | htS'
          · exact absurd rfl hneM
          · exact hMgt t htS'
        have hRpos : ∀ t ∈ R ++ (y :: w'), 1 ≤ t := by
          intro t ht
          rcases List.mem_append.mp ht with htR | htw
          · exact hpos t (hm_perm.mem_iff.mp (by rw [hm_eq]; simp [htR]))
          · exact hw t htw
        have hside : (q5 (u' ++ [x])).1.2 * (q5 (R ++ (y :: w'))).1.1 <
            (q5 (u' ++ [x])).1.1 * (q5 (R ++ (y :: w'))).2.1 := by
          cases R with
          | nil =>
            simp only [List.nil_append]
            exact q30 u' x y w' hu hw
              (Or.inr ⟨by omega, Or.inr (fun z hz => by have := hwS z (by simp [hz]) M (by simp); omega)⟩)
          | cons r R' =>
            simp only [List.cons_append]
            have hrM : r < M := by
              have hnodup : m.Nodup := hm_perm.nodup_iff.mpr (hpw.imp (fun h => ne_of_gt h))
              rw [hm_eq] at hnodup
              have hneM : r ≠ M := by
                intro he; subst he
                have := (List.nodup_append.mp hnodup).2.1
                exact (List.nodup_cons.mp this).1 (by simp)
              have hrS : r ∈ M :: S' := hm_perm.mem_iff.mp (by rw [hm_eq]; simp)
              rcases List.mem_cons.mp hrS with rfl | hrS'
              · exact absurd rfl hneM
              · exact hMgt r hrS'
            have hMx : M < x := huS x (by simp) M (by simp)
            exact q30 u' x r (R' ++ y :: w') hu hRpos (Or.inl (by omega))
        have hrev := q28 L M hLne hLpos hLlt
        have hdiff := q27 (u' ++ [x]) (L ++ [M]) (R ++ (y :: w'))
        have hpos_diff : 0 < (q6 ((u' ++ [x]) ++ (L ++ [M]).reverse ++ (R ++ (y :: w'))) : ℤ) -
            (q6 ((u' ++ [x]) ++ (L ++ [M]) ++ (R ++ (y :: w'))) : ℤ) := by
          rw [hdiff]
          have h1 : (0 : ℤ) < ((q5 (u' ++ [x])).1.1 : ℤ) * ((q5 (R ++ (y :: w'))).2.1 : ℤ) -
              ((q5 (u' ++ [x])).1.2 : ℤ) * ((q5 (R ++ (y :: w'))).1.1 : ℤ) := by
            have : (q5 (u' ++ [x])).1.2 * (q5 (R ++ (y :: w'))).1.1 <
                (q5 (u' ++ [x])).1.1 * (q5 (R ++ (y :: w'))).2.1 := hside
            omega
          have h2 : (0 : ℤ) < ((q5 (L ++ [M])).2.1 : ℤ) - ((q5 (L ++ [M])).1.2 : ℤ) := by
            omega
          exact mul_pos h1 h2
        have hperm' : ((L ++ [M]).reverse ++ R).Perm (M :: S') := by
          have : ((L ++ [M]).reverse ++ R).Perm ((L ++ [M]) ++ R) :=
            List.Perm.append_right R (List.reverse_perm _)
          rw [List.append_assoc, List.singleton_append, ← hm_eq] at this
          exact this.trans hm_perm
        have hle := hm_max ((L ++ [M]).reverse ++ R) hperm'
        have heq1 : (u' ++ [x]) ++ (L ++ [M]).reverse ++ (R ++ (y :: w')) =
            (u' ++ [x]) ++ ((L ++ [M]).reverse ++ R) ++ (y :: w') := by simp [List.append_assoc]
        have heq2 : (u' ++ [x]) ++ (L ++ [M]) ++ (R ++ (y :: w')) =
            (u' ++ [x]) ++ m ++ (y :: w') := by rw [hm_eq]; simp [List.append_assoc]
        rw [heq1, heq2] at hpos_diff
        omega
      subst hL_nil
      simp only [List.nil_append] at hm_eq
      subst hm_eq
      have hRperm : R.Perm S' := (List.perm_cons M).mp hm_perm
      have hMy : M < y := hwS y (by simp) M (by simp)
      have hrev_le := ih S' (by simp at hlen; omega) hpw' hS'pos
        w'.reverse y M (u' ++ [x]).reverse hMy
        (fun z hz => hw z (by
          simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at hz
          rcases hz with hz' | rfl
          · exact List.mem_cons_of_mem y hz'
          · exact List.mem_cons_self))
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hMpos
          · exact hu z (List.mem_reverse.mp hz'))
        (fun z hz t ht => hwS z (by
          simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at hz
          rcases hz with hz' | rfl
          · exact List.mem_cons_of_mem y hz'
          · exact List.mem_cons_self) t (by simp [ht]))
        (fun z hz t ht => by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hMgt t ht
          · exact huS z (List.mem_reverse.mp hz') t (by simp [ht]))
        R.reverse ((List.reverse_perm R).trans hRperm)
      have hLHS : ((u' ++ [x]) ++ (M :: R) ++ (y :: w')).reverse =
          (w'.reverse ++ [y]) ++ R.reverse ++ (M :: (u' ++ [x]).reverse) := by
        simp [List.append_assoc]
      have hRHS : ((u' ++ [x]) ++ q31 (M :: S') ++ (y :: w')).reverse =
          (w'.reverse ++ [y]) ++ q31 S' ++ (M :: (u' ++ [x]).reverse) := by
        simp [q31, List.append_assoc]
      rw [← q13 ((u' ++ [x]) ++ (M :: R) ++ (y :: w')),
        ← q13 ((u' ++ [x]) ++ q31 (M :: S') ++ (y :: w')), hLHS, hRHS]
      exact hrev_le

lemma q36 (M : ℕ) (S : List ℕ) (hpw : (M :: S).Pairwise (· > ·))
    (hpos : ∀ t ∈ M :: S, 1 ≤ t) (mid : List ℕ) (hperm : mid.Perm S) :
    q6 (M :: mid) ≤ q6 (q31 (M :: S)) := by
  cases S with
  | nil =>
    rw [← List.Perm.nil_eq hperm.symm]; rfl
  | cons M2 S' =>
    obtain ⟨hMgt, hpw'⟩ := List.pairwise_cons.mp hpw
    obtain ⟨hM2gt, hpw''⟩ := List.pairwise_cons.mp hpw'
    obtain ⟨m, hm_perm, hm_max⟩ := q34 (fun q => q6 (M :: q)) (M2 :: S')
    refine le_trans (hm_max mid hperm) ?_
    have hM2mem : M2 ∈ m := hm_perm.mem_iff.mpr (by simp)
    obtain ⟨L, R, hm_eq⟩ := List.append_of_mem hM2mem
    have hR_nil : R = [] := by
      by_contra hRne
      have hRpos : ∀ t ∈ R, 1 ≤ t := fun t ht =>
        hpos t (List.mem_cons_of_mem M (hm_perm.mem_iff.mp (by rw [hm_eq]; simp [ht])))
      have hRlt : ∀ t ∈ R, t < M2 := by
        intro t ht
        have hnodup : m.Nodup := hm_perm.nodup_iff.mpr (hpw'.imp (fun h => ne_of_gt h))
        rw [hm_eq] at hnodup
        have hneM2 : t ≠ M2 := by
          intro he; subst he
          exact (List.nodup_cons.mp (List.nodup_append.mp hnodup).2.1).1 ht
        have htS : t ∈ M2 :: S' := hm_perm.mem_iff.mp (by rw [hm_eq]; simp [ht])
        rcases List.mem_cons.mp htS with rfl | htS'
        · exact absurd rfl hneM2
        · exact hM2gt t htS'
      have hrev := q29 R M2 hRne hRpos hRlt
      have hdiff := q27 (M :: L) (M2 :: R) []
      have hMLpos : ∀ t ∈ M :: L, 1 ≤ t := by
        intro t ht
        rcases List.mem_cons.mp ht with rfl | htL
        · exact hpos _ (by simp)
        · exact hpos t (List.mem_cons_of_mem M (hm_perm.mem_iff.mp (by rw [hm_eq]; simp [htL])))
      have h12 : 1 ≤ (q5 (M :: L)).1.2 := q24 (M :: L) (by simp) hMLpos
      have hpos_diff : 0 < (q6 ((M :: L) ++ (M2 :: R).reverse ++ []) : ℤ) -
          (q6 ((M :: L) ++ (M2 :: R) ++ []) : ℤ) := by
        rw [hdiff]
        have hid : q5 [] = q3 := rfl
        rw [hid]; simp only [q3]
        have h1 : ((q5 (M :: L)).1.1 : ℤ) * 0 - ((q5 (M :: L)).1.2 : ℤ) * 1 < 0 := by omega
        have h2 : ((q5 (M2 :: R)).2.1 : ℤ) - ((q5 (M2 :: R)).1.2 : ℤ) < 0 := by omega
        exact mul_pos_of_neg_of_neg h1 h2
      have hperm' : (L ++ (M2 :: R).reverse).Perm (M2 :: S') := by
        have : (L ++ (M2 :: R).reverse).Perm (L ++ (M2 :: R)) :=
          List.Perm.append_left L (List.reverse_perm _)
        rw [← hm_eq] at this
        exact this.trans hm_perm
      have hle := hm_max (L ++ (M2 :: R).reverse) hperm'
      have heq1 : (M :: L) ++ (M2 :: R).reverse ++ [] = M :: (L ++ (M2 :: R).reverse) := by simp
      have heq2 : (M :: L) ++ (M2 :: R) ++ [] = M :: m := by rw [hm_eq]; simp
      rw [heq1, heq2] at hpos_diff
      omega
    subst hR_nil
    have hLperm : L.Perm S' := by
      have : (M2 :: L).Perm (M2 :: S') := by
        have h1 : (M2 :: L).Perm (L ++ [M2]) := List.perm_append_singleton M2 L |>.symm
        exact h1.trans (by simpa [hm_eq] using hm_perm)
      exact (List.perm_cons M2).mp this
    have hlr := q35 S'.length S' rfl hpw''
      (fun t ht => hpos t (by simp [ht]))
      [] M M2 [] (hMgt M2 (by simp))
      (fun z hz => by simp at hz; subst hz; exact hpos _ (by simp))
      (fun z hz => by simp at hz; subst hz; exact hpos _ (by simp))
      (fun z hz t ht => by simp at hz; subst hz; exact hMgt t (by simp [ht]))
      (fun z hz t ht => by simp at hz; subst hz; exact hM2gt t ht)
      L hLperm
    have hopt : ([] ++ [M]) ++ q31 S' ++ [M2] = q31 (M :: M2 :: S') := by simp [q31]
    have hsrc : ([] ++ [M]) ++ L ++ [M2] = M :: m := by rw [hm_eq]; simp
    rw [hopt, hsrc] at hlr
    exact hlr

/-- General maximizer theorem: for any strictly descending list `S` of positive integers,
`q31 S` maximizes `q6` over all permutations of `S`. -/
lemma q37 (S : List ℕ) (hpw : S.Pairwise (· > ·)) (hpos : ∀ t ∈ S, 1 ≤ t)
    (p : List ℕ) (hperm : p.Perm S) : q6 p ≤ q6 (q31 S) := by
  cases S with
  | nil => rw [← List.Perm.nil_eq hperm.symm]; rfl
  | cons M S' =>
    obtain ⟨hMgt, hpw'⟩ := List.pairwise_cons.mp hpw
    obtain ⟨m, hm_perm, hm_max⟩ := q34 q6 (M :: S')
    refine le_trans (hm_max p hperm) ?_
    have hMmem : M ∈ m := hm_perm.mem_iff.mpr (by simp)
    obtain ⟨L, R, hm_eq⟩ := List.append_of_mem hMmem
    by_cases hL : L = []
    · subst hL; simp only [List.nil_append] at hm_eq; subst hm_eq
      exact q36 M S' hpw hpos R ((List.perm_cons M).mp hm_perm)
    · by_cases hR : R = []
      · subst hR
        rw [← q13 m, hm_eq]
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.singleton_append]
        have hLperm : L.reverse.Perm S' := by
          have h1 : (M :: L.reverse).Perm (M :: S') := by
            have : (M :: L.reverse).Perm (L ++ [M]) := by
              rw [show M :: L.reverse = (L ++ [M]).reverse by simp]
              exact List.reverse_perm _
            exact this.trans (by simpa [hm_eq] using hm_perm)
          exact (List.perm_cons M).mp h1
        exact q36 M S' hpw hpos L.reverse hLperm
      · exfalso
        have hLpos : ∀ t ∈ L, 1 ≤ t := fun t ht =>
          hpos t (hm_perm.mem_iff.mp (by rw [hm_eq]; simp [ht]))
        have hLlt : ∀ t ∈ L, t < M := by
          intro t ht
          have hnodup : m.Nodup := hm_perm.nodup_iff.mpr (hpw.imp (fun h => ne_of_gt h))
          rw [hm_eq] at hnodup
          have hneM : t ≠ M := by
            intro he; subst he
            exact (List.nodup_append.mp hnodup).2.2 t ht t List.mem_cons_self rfl
          have htS : t ∈ M :: S' := hm_perm.mem_iff.mp (by rw [hm_eq]; simp [ht])
          rcases List.mem_cons.mp htS with rfl | htS'
          · exact absurd rfl hneM
          · exact hMgt t htS'
        have hRpos : ∀ t ∈ R, 1 ≤ t := fun t ht =>
          hpos t (hm_perm.mem_iff.mp (by rw [hm_eq]; simp [ht]))
        have hrev := q28 L M hL hLpos hLlt
        have hR21 : 1 ≤ (q5 R).2.1 := q23 R hR hRpos
        have hdiff := q27 [] (L ++ [M]) R
        have hpos_diff : 0 < (q6 ([] ++ (L ++ [M]).reverse ++ R) : ℤ) -
            (q6 ([] ++ (L ++ [M]) ++ R) : ℤ) := by
          rw [hdiff]
          have hid : q5 [] = q3 := rfl
          rw [hid]; simp only [q3]
          have h1 : (0 : ℤ) < 1 * ((q5 R).2.1 : ℤ) - 0 * ((q5 R).1.1 : ℤ) := by omega
          have h2 : (0 : ℤ) < ((q5 (L ++ [M])).2.1 : ℤ) - ((q5 (L ++ [M])).1.2 : ℤ) := by omega
          exact mul_pos h1 h2
        have hperm' : ((L ++ [M]).reverse ++ R).Perm (M :: S') := by
          have : ((L ++ [M]).reverse ++ R).Perm ((L ++ [M]) ++ R) :=
            List.Perm.append_right R (List.reverse_perm _)
          rw [List.append_assoc, List.singleton_append, ← hm_eq] at this
          exact this.trans hm_perm
        have hle := hm_max ((L ++ [M]).reverse ++ R) hperm'
        have heq1 : [] ++ (L ++ [M]).reverse ++ R = (L ++ [M]).reverse ++ R := by simp
        have heq2 : [] ++ (L ++ [M]) ++ R = m := by rw [hm_eq]; simp
        rw [heq1, heq2] at hpos_diff
        omega

/-- Descending list `[n, n-1, ..., 2]` (empty for `n <= 1`). -/
def q38 : ℕ → List ℕ
  | 0 => []
  | 1 => []
  | n + 2 => (n + 2) :: q38 (n + 1)

lemma q39 (n : ℕ) (hn : 1 ≤ n) :
    q38 n = (List.range' 2 (n - 1)).reverse := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : k + 1 + 1 - 1 = (k + 1 - 1) + 1 := by omega
    rw [h1, List.range'_concat, List.reverse_append, List.reverse_singleton, List.singleton_append]
    have h2 : 2 + 1 * (k + 1 - 1) = k + 2 := by omega
    rw [h2, ← ih (by omega)]
    rfl

lemma q40 (n : ℕ) (hn : 1 ≤ n) :
    (1 :: q38 n).Perm (List.range' 1 n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [q39 (k + 1) (by omega)]
  have hr : List.range' 1 (k + 1) = 1 :: List.range' 2 k := by
    rw [List.range'_succ]
  rw [hr]
  have hsub : k + 1 - 1 = k := by omega
  rw [hsub]
  exact (List.reverse_perm _).cons 1

lemma q41 {n t : ℕ} : t ∈ q38 n ↔ 2 ≤ t ∧ t ≤ n := by
  induction n with
  | zero => simp [q38]; omega
  | succ n ih =>
    cases n with
    | zero => simp [q38]; omega
    | succ m => simp [q38, ih]; omega

lemma q42 (n : ℕ) : (q38 n).Pairwise (· > ·) := by
  induction n with
  | zero => simp [q38]
  | succ n ih =>
    cases n with
    | zero => simp [q38]
    | succ m =>
      simp only [q38, List.pairwise_cons]
      exact ⟨fun t ht => by have := q41.mp ht; omega, ih⟩

lemma q43 (l : List ℕ) (M : ℕ) (h : ∀ x ∈ l, x ≤ M) : l.foldr max 0 ≤ M := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldr_cons]
    exact max_le (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

lemma q44 (l : List ℕ) (x : ℕ) (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_max_left _ _
    · exact le_trans (ih hx') (le_max_right _ _)

lemma q45 (n : ℕ) (hn : 1 ≤ n) : a n = q6 (q31 (q38 n)) := by
  unfold a
  apply le_antisymm
  · apply q43
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨p, hp, rfl⟩ := hy
    have hperm : p.Perm (List.range' 1 n) := List.mem_permutations.mp hp
    have hperm1 : p.Perm (1 :: q38 n) := hperm.trans (q40 n hn).symm
    cases p with
    | nil =>
      have := hperm.length_eq; simp at this; omega
    | cons x xs =>
      have hpos : ∀ t ∈ x :: xs, 1 ≤ t := by
        intro t ht
        rcases List.mem_cons.mp (hperm1.mem_iff.mp ht) with rfl | ht2
        · omega
        · have := q41.mp ht2; omega
      rw [q26 x xs hpos]
      have hx_pos : 1 ≤ x := hpos x (by simp)
      by_cases hx1 : x = 1
      · subst hx1
        have hxs_perm : xs.Perm (q38 n) := (List.perm_cons 1).mp hperm1
        exact q37 (q38 n) (q42 n)
          (fun t ht => by have := q41.mp ht; omega) xs hxs_perm
      · have h1mem : 1 ∈ xs := by
          have h1in : 1 ∈ x :: xs := hperm1.mem_iff.mpr (by simp)
          rcases List.mem_cons.mp h1in with heq | hmem
          · exact absurd heq.symm hx1
          · exact hmem
        obtain ⟨u, v, hxs_eq⟩ := List.append_of_mem h1mem
        have hmono : q6 (u ++ 1 :: v) ≤ q6 (u ++ x :: v) := q19 u v 1 x hx_pos
        rw [← hxs_eq] at hmono
        have hswap : (1 :: (u ++ x :: v)).Perm (x :: (u ++ 1 :: v)) := by
          calc (1 :: (u ++ x :: v)).Perm (1 :: (x :: (u ++ v))) :=
                List.perm_middle.cons 1
            _ ≈ x :: (1 :: (u ++ v)) := List.Perm.swap x 1 (u ++ v)
            _ ≈ x :: (u ++ 1 :: v) := List.perm_middle.symm.cons x
        have huxv_perm : (u ++ x :: v).Perm (q38 n) := by
          have : (1 :: (u ++ x :: v)).Perm (1 :: q38 n) :=
            hswap.trans (by rw [← hxs_eq]; exact hperm1)
          exact (List.perm_cons 1).mp this
        exact le_trans hmono (q37 (q38 n) (q42 n)
          (fun t ht => by have := q41.mp ht; omega) (u ++ x :: v) huxv_perm)
  · have hperm : (1 :: q31 (q38 n)).Perm (List.range' 1 n) :=
      ((q32 (q38 n)).cons 1).trans (q40 n hn)
    have hpos : ∀ t ∈ 1 :: q31 (q38 n), 1 ≤ t := by
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht2
      · omega
      · have := q41.mp ((q32 (q38 n)).mem_iff.mp ht2); omega
    rw [← q26 1 (q31 (q38 n)) hpos]
    apply q44
    exact List.mem_map.mpr ⟨1 :: q31 (q38 n), List.mem_permutations.mpr hperm, rfl⟩

lemma main_proved : ∀ n : ℕ, 5 ≤ n →
    a n = n * a (n - 1) + (n - 1) * a (n - 3) + a (n - 4) := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  rw [show k + 5 - 1 = k + 4 by omega, show k + 5 - 3 = k + 2 by omega,
    show k + 5 - 4 = k + 1 by omega,
    q45 (k + 5) (by omega), q45 (k + 4) (by omega),
    q45 (k + 2) (by omega), q45 (k + 1) (by omega)]
  exact q33 (k + 5) (k + 4) (k + 3) (k + 2) (q38 (k + 1))

-- Control checks against listed OEIS A105216 terms: 1, 2, 7, 31, 164, 1021
lemma q46 :
    a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 7 ∧ a 4 = 31 ∧ a 5 = 164 ∧ a 6 = 1021 := by
  rw [q45 1 (by omega), q45 2 (by omega), q45 3 (by omega),
    q45 4 (by omega), q45 5 (by omega), q45 6 (by omega)]
  decide

end OMA.S_oeis_a105216

theorem OMA.solution : type_of% @OMA.S_oeis_a105216.main := OMA.S_oeis_a105216.main_proved
