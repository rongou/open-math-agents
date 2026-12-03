import OMAStatements.S_oeis_a223687
import Mathlib

namespace OMA.Proof_oeis_a223687
open OMA.S_oeis_a223687

def neighbors (x : Fin 16) : List (Fin 16) :=
  match x.val with
  | 0 => [1, 7, 8]
  | 1 => [0, 2, 9]
  | 2 => [1, 3, 10]
  | 3 => [2, 4, 11]
  | 4 => [3, 5, 12]
  | 5 => [4, 6, 13]
  | 6 => [5, 7, 14]
  | 7 => [0, 6, 15]
  | 8 => [0, 10, 14]
  | 9 => [1, 11, 15]
  | 10 => [2, 8, 12]
  | 11 => [3, 9, 13]
  | 12 => [4, 10, 14]
  | 13 => [5, 11, 15]
  | 14 => [6, 8, 12]
  | 15 => [7, 9, 13]
  | _ => []

def cls (b c : Fin 16) : Fin 4 :=
  if 16 * b.val + c.val ∈ ([138, 142, 155, 159, 168, 172, 185, 189, 202, 206, 219, 223, 232, 236, 249, 253] : List ℕ) then 0 else
  if 16 * b.val + c.val ∈ ([128, 145, 162, 179, 196, 213, 230, 247] : List ℕ) then 1 else
  if 16 * b.val + c.val ∈ ([8, 25, 42, 59, 76, 93, 110, 127] : List ℕ) then 2 else
  3

theorem neighbors_correct : ∀ x y : Fin 16, y ∈ neighbors x ↔ adj x y := by decide +kernel

def mat (i j : Fin 4) : ℕ := ![![10,5,1,2], ![6,3,2,4], ![4,2,3,6], ![2,1,4,8]] i j

def weights (i : Fin 4) : ℤ := ![48, 24, 24, 48] i

theorem initial_weights : ∀ k : Fin 4,
    (3 * (((Finset.univ : Finset (Fin 16 × Fin 16)).filter
      (fun bc => adj bc.1 bc.2 ∧ cls bc.1 bc.2 = k)).card) : ℤ) = weights k := by
  decide +kernel


open Finset PowerSeries

private abbrev Row := Fin 16 × Fin 16 × Fin 16

private def RowsGood {n : ℕ} (w : Fin n → Row) : Prop :=
  (∀ i, hrow (w i)) ∧ ∀ i j : Fin n, j.val = i.val + 1 → ok (w i) (w j)

private def Followers {n : ℕ} (r : Row) (w : Fin n → Row) : Prop :=
  RowsGood w ∧ ∀ i : Fin n, i.val = 0 → ok r (w i)

private theorem rows_cons {n : ℕ} (r : Row) (w : Fin n → Row) :
    RowsGood (Fin.cons r w) ↔ hrow r ∧ Followers r w := by
  constructor
  · rintro ⟨hv, he⟩
    refine ⟨hv 0, ⟨⟨fun i => hv i.succ, ?_⟩, ?_⟩⟩
    · intro i j hij
      exact he i.succ j.succ (by simp [hij])
    · intro i hi
      exact he 0 i.succ (by simp [hi])
  · rintro ⟨hr, ⟨hv, he⟩, hfirst⟩
    refine ⟨?_, ?_⟩
    · intro i
      exact Fin.cases hr hv i
    · intro i j
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases ?_ ?_ j
        · simp
        · intro k hk
          exact hfirst k (by simpa using hk)
      · intro k
        refine Fin.cases ?_ ?_ j
        · simp
        · intro l hl
          exact he k l (by simpa using hl)

private theorem follows_cons {n : ℕ} (r s : Row) (w : Fin n → Row) :
    Followers r (Fin.cons s w) ↔ (hrow s ∧ ok r s) ∧ Followers s w := by
  have hf : (∀ i : Fin (n + 1), i.val = 0 → ok r ((Fin.cons s w : Fin (n + 1) → Row) i)) ↔ ok r s := by
    constructor
    · intro h
      exact h 0 rfl
    · intro h i
      refine Fin.cases (fun _ => h) ?_ i
      intro j
      simp
  unfold Followers at *
  rw [rows_cons, hf]
  unfold Followers
  tauto

private theorem split_words {n : ℕ} (f : (Fin (n + 1) → Row) → ℕ) :
    (∑ w, f w) = ∑ r : Row, ∑ w : Fin n → Row, f (Fin.cons r w) := by
  calc
    _ = ∑ p : Row × (Fin n → Row), f (Fin.cons p.1 p.2) :=
      (Fintype.sum_equiv (Fin.consEquiv (fun _ => Row))
        (fun p => f (Fin.cons p.1 p.2)) f (fun _ => rfl)).symm
    _ = _ := Fintype.sum_prod_type (fun p : Row × (Fin n → Row) => f (Fin.cons p.1 p.2))

private noncomputable def followersCount (n : ℕ) (r : Row) : ℕ := by
  classical
  exact ∑ w : Fin n → Row, if Followers r w then 1 else 0

private theorem count_next (n : ℕ) (r : Row) :
    followersCount (n + 1) r = ∑ s : Row, if hrow s ∧ ok r s then followersCount n s else 0 := by
  classical
  unfold followersCount
  rw [split_words]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : hrow s ∧ ok r s <;> simp [follows_cons, h]

private theorem count_rows (n : ℕ) :
    a (n + 1) = ∑ r : Row, if hrow r then followersCount n r else 0 := by
  classical
  have he : a (n + 1) = ∑ w : Fin (n + 1) → Row, if RowsGood w then (1 : ℕ) else 0 := by
    unfold a
    have hfilter : ((univ : Finset (Fin (n + 1) → Row)).filter
        (fun w => (∀ i, hrow (w i)) ∧ ∀ i j : Fin (n + 1), j.val = i.val + 1 → ok (w i) (w j))) =
        ((univ : Finset (Fin (n + 1) → Row)).filter (fun w => RowsGood w)) := by
      ext w
      constructor
      · intro hw
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩
      · intro hw
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩
    rw [hfilter]
    exact (Finset.sum_boole (R := ℕ) (fun w => RowsGood w) Finset.univ).symm
  rw [he, split_words]
  unfold followersCount
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : hrow r <;> simp [rows_cons, h]



private def rowClass (r : Row) : Fin 4 := cls r.2.1 r.2.2

private def classCount (P : Row → Prop) [DecidablePred P] (c : Fin 4) : ℕ :=
  ((Finset.univ.filter P).filter (fun r => rowClass r = c)).card

private def choices (b c : Fin 16) : Finset Row :=
  (neighbors b).toFinset.product ((neighbors c).toFinset.product Finset.univ)

private def count' (b c : Fin 16) (k : Fin 4) : ℕ :=
  ((choices b c).filter (fun r => hrow r ∧ rowClass r = k)).card

private theorem classCount_eq (r : Row) (k : Fin 4) :
    classCount (fun s => hrow s ∧ ok r s) k = count' r.2.1 r.2.2 k := by
  unfold classCount count'
  apply congrArg Finset.card
  ext ⟨u, v, w⟩
  simp [choices, rowClass, hrow, ok, neighbors_correct, and_assoc, and_left_comm, and_comm]

private theorem countprime_0 : ∀ b c : Fin 16, b.val = 0 → adj b c → ∀ k, count' b c k = mat (cls b c) k := by decide +kernel

private theorem countprime_1 : ∀ b c : Fin 16, b.val = 1 → adj b c → ∀ k, count' b c k = mat (cls b c) k := by decide +kernel

private theorem countprime_2 : ∀ b c : Fin 16, b.val = 2 → adj b c → ∀ k, count' b c k = mat (cls b c) k := by decide +kernel

private theorem countprime_3 : ∀ b c : Fin 16, b.val = 3 → adj b c → ∀ k, count' b c k = mat (cls b c) k := by decide +kernel

private theorem countprime_4 : ∀ b c : Fin 16, b.val = 4 → adj b c → ∀ k, count' b c k = mat (cls b c) k := by decide +kernel

private theorem countprime_5 : ∀ b c : Fin 16, b.val = 5 → adj b c → ∀ k, count' b c k = mat (cls b c) k := by decide +kernel

private theorem countprime_6 : ∀ b c : Fin 16, b.val = 6 → adj b c → ∀ k, count' b c k = mat (cls b c) k := by decide +kernel

private theorem countprime_7 : ∀ b c : Fin 16, b.val = 7 → adj b c → ∀ k, count' b c k = mat (cls b c) k := by decide +kernel

private theorem countprime_8 : ∀ b c : Fin 16, b.val = 8 → adj b c → ∀ k, count' b c k = mat (cls b c) k := by decide +kernel

private theorem countprime_9 : ∀ b c : Fin 16, b.val = 9 → adj b c → ∀ k, count' b c k = mat (cls b c) k := by decide +kernel

private theorem countprime_10 : ∀ b c : Fin 16, b.val = 10 → adj b c → ∀ k, count' b c k = mat (cls b c) k := by decide +kernel

private theorem countprime_11 : ∀ b c : Fin 16, b.val = 11 → adj b c → ∀ k, count' b c k = mat (cls b c) k := by decide +kernel

private theorem countprime_12 : ∀ b c : Fin 16, b.val = 12 → adj b c → ∀ k, count' b c k = mat (cls b c) k := by decide +kernel

private theorem countprime_13 : ∀ b c : Fin 16, b.val = 13 → adj b c → ∀ k, count' b c k = mat (cls b c) k := by decide +kernel

private theorem countprime_14 : ∀ b c : Fin 16, b.val = 14 → adj b c → ∀ k, count' b c k = mat (cls b c) k := by decide +kernel

private theorem countprime_15 : ∀ b c : Fin 16, b.val = 15 → adj b c → ∀ k, count' b c k = mat (cls b c) k := by decide +kernel


private theorem class_sum (P : Row → Prop) [DecidablePred P] (f : Fin 4 → ℕ) :
    (∑ r : Row, if P r then f (rowClass r) else 0) = ∑ c : Fin 4, classCount P c * f c := by
  rw [← Finset.sum_filter]
  have h : ∀ r ∈ (Finset.univ : Finset Row).filter P, rowClass r ∈ (Finset.univ : Finset (Fin 4)) :=
    fun _ _ => Finset.mem_univ _
  simpa only [classCount, Finset.sum_const, Nat.nsmul_eq_mul] using
    (Finset.sum_fiberwise_of_maps_to' h f).symm

private theorem transition_table (r : Row) (hr : hrow r) (k : Fin 4) :
    classCount (fun s => hrow s ∧ ok r s) k = mat (rowClass r) k := by
  rw [classCount_eq]
  obtain ⟨a,b,c⟩ := r
  have h : adj b c := hr.2
  fin_cases b
  · exact countprime_0 _ c rfl h k
  · exact countprime_1 _ c rfl h k
  · exact countprime_2 _ c rfl h k
  · exact countprime_3 _ c rfl h k
  · exact countprime_4 _ c rfl h k
  · exact countprime_5 _ c rfl h k
  · exact countprime_6 _ c rfl h k
  · exact countprime_7 _ c rfl h k
  · exact countprime_8 _ c rfl h k
  · exact countprime_9 _ c rfl h k
  · exact countprime_10 _ c rfl h k
  · exact countprime_11 _ c rfl h k
  · exact countprime_12 _ c rfl h k
  · exact countprime_13 _ c rfl h k
  · exact countprime_14 _ c rfl h k
  · exact countprime_15 _ c rfl h k

private theorem initial_expand (k : Fin 4) :
    classCount hrow k = ∑ a : Fin 16, ∑ b : Fin 16, ∑ c : Fin 16,
      if adj a b ∧ adj b c ∧ cls b c = k then 1 else 0 := by
  unfold classCount
  rw [Finset.filter_filter]
  calc
    _ = ∑ r : Row, if hrow r ∧ rowClass r = k then (1 : ℕ) else 0 :=
      (Finset.sum_boole (R := ℕ) (fun r : Row => hrow r ∧ rowClass r = k) Finset.univ).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type, hrow, rowClass, and_assoc]


private theorem degree_three (b : Fin 16) : (∑ a : Fin 16, if adj a b then 1 else 0) = 3 := by
  revert b
  decide +kernel

private theorem initial_compact (k : Fin 4) : classCount hrow k =
    3 * (((Finset.univ : Finset (Fin 16 × Fin 16)).filter
      (fun bc => adj bc.1 bc.2 ∧ cls bc.1 bc.2 = k)).card) := by
  have he : (((Finset.univ : Finset (Fin 16 × Fin 16)).filter
      (fun bc => adj bc.1 bc.2 ∧ cls bc.1 bc.2 = k)).card) =
      ∑ b : Fin 16, ∑ c : Fin 16, if adj b c ∧ cls b c = k then 1 else 0 := by
    calc
      _ = ∑ bc : Fin 16 × Fin 16, if adj bc.1 bc.2 ∧ cls bc.1 bc.2 = k then (1 : ℕ) else 0 :=
        (Finset.sum_boole (R := ℕ) (fun bc : Fin 16 × Fin 16 => adj bc.1 bc.2 ∧ cls bc.1 bc.2 = k) Finset.univ).symm
      _ = _ := by rw [Fintype.sum_prod_type]
  rw [initial_expand, he, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : adj b c ∧ cls b c = k
  · have hd : ((Finset.univ : Finset (Fin 16)).filter (fun a => adj a b)).card = 3 := by
      simpa using degree_three b
    simp [h, hd]
  · simp [h]


private def vectors : ℕ → Fin 4 → ℕ
  | 0 => fun _ => 1
  | n + 1 => fun c => ∑ d : Fin 4, mat c d * vectors n d

private theorem followers_vector (n : ℕ) (r : Row) (hr : hrow r) :
    followersCount n r = vectors n (rowClass r) := by
  classical
  induction n generalizing r with
  | zero => simp [followersCount, Followers, RowsGood, vectors]
  | succ n ih =>
    rw [count_next]
    have hf : (∑ s : Row, if hrow s ∧ ok r s then followersCount n s else 0) =
        ∑ s : Row, if hrow s ∧ ok r s then vectors n (rowClass s) else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : hrow s ∧ ok r s
      · simp [h, ih s h.1]
      · simp [h]
    rw [hf, class_sum]
    simp_rw [transition_table r hr]
    rfl

private def weightsN (i : Fin 4) : ℕ := ![48,24,24,48] i

private theorem initial_classes (i : Fin 4) : classCount hrow i = weightsN i := by
  rw [initial_compact]
  have h := initial_weights i
  have hw : (weightsN i : ℤ) = weights i := by fin_cases i <;> decide
  rw [← hw] at h
  exact_mod_cast h

private theorem row_vector (n : ℕ) :
    a (n + 1) = ∑ c : Fin 4, weightsN c * vectors n c := by
  classical
  rw [count_rows]
  have hf : (∑ r : Row, if hrow r then followersCount n r else 0) =
      ∑ r : Row, if hrow r then vectors n (rowClass r) else 0 := by
    apply Finset.sum_congr rfl
    intro r _
    by_cases h : hrow r <;> simp [h, followers_vector]
  rw [hf, class_sum]
  simp_rw [initial_classes]

private theorem a_recurrence (n : ℕ) :
    a (n + 3) + 127 * a (n + 1) = 24 * a (n + 2) := by
  simp only [row_vector]
  simp [vectors, weightsN, mat, Fin.sum_univ_succ]
  omega


private theorem a_one : a 1 = 144 := by norm_num [row_vector, vectors, weightsN, Fin.sum_univ_succ]
private theorem a_two : a 2 = 2304 := by norm_num [row_vector, vectors, weightsN, mat, Fin.sum_univ_succ]

private theorem series_identity :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
      (1 - 24 * X + 127 * X ^ 2) = 144 * X * (1 - 8 * X) := by
  have hd : (1 - 24 * X + 127 * X ^ 2 : ℚ⟦X⟧) = 1 - X ^ 1 * C 24 + X ^ 2 * C 127 := by
    simp only [pow_one, map_ofNat]
    ring
  have hn : (144 * X * (1 - 8 * X) : ℚ⟦X⟧) = X ^ 1 * C 144 - X ^ 2 * C 1152 := by
    simp only [pow_one, map_ofNat]
    ring
  rw [hd, hn]
  ext n
  simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub, coeff_mul_C,
    coeff_mul_X_pow', coeff_mk, coeff_X_pow]
  obtain (_ | _ | _ | k) := n
  · norm_num
  · norm_num [a_one]
  · norm_num [a_one, a_two]
  · simp only [if_pos (show 1 ≤ k + 3 by omega), if_pos (show 2 ≤ k + 3 by omega),
      show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega,
      if_neg (show k + 3 ≠ 0 by omega), if_neg (show k + 2 ≠ 0 by omega),
      if_neg (show k + 1 ≠ 0 by omega), if_neg (show k + 3 ≠ 1 by omega),
      if_neg (show k + 3 ≠ 2 by omega), zero_mul, sub_zero, add_zero]
    have hr : (a (k + 3) : ℚ) + 127 * (a (k + 1) : ℚ) = 24 * (a (k + 2) : ℚ) := by
      exact_mod_cast a_recurrence k
    linarith


noncomputable def radical (n : ℕ) : ℝ :=
  (72 * ((12 - Real.sqrt 17) ^ n * (-31 + 8 * Real.sqrt 17) +
    (12 + Real.sqrt 17) ^ n * (31 + 8 * Real.sqrt 17))) / (127 * Real.sqrt 17)

theorem radical_rec (n : ℕ) : radical (n+3) + 127 * radical (n+1) = 24 * radical (n+2) := by
  have hs : (Real.sqrt 17) ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hleft : (12 - Real.sqrt 17) * (12 - Real.sqrt 17) + 127 = 24 * (12 - Real.sqrt 17) := by nlinarith
  have hright : (12 + Real.sqrt 17) * (12 + Real.sqrt 17) + 127 = 24 * (12 + Real.sqrt 17) := by nlinarith
  have hpoly (x p : ℝ) (hx : x*x+127=24*x) :
      p*x^(n+3)+127*p*x^(n+1)=24*p*x^(n+2) := by
    calc
      _ = p*x^(n+1)*(x*x+127) := by simp only [pow_succ]; ring
      _ = _ := by rw [hx]; simp only [pow_succ]; ring
  have ha := hpoly (12 - Real.sqrt 17) (-31 + 8 * Real.sqrt 17) hleft
  have hb := hpoly (12 + Real.sqrt 17) (31 + 8 * Real.sqrt 17) hright
  unfold radical
  linear_combination (72 / (127 * Real.sqrt 17)) * (ha + hb)

theorem radical_one : radical 1 = 144 := by
  have hs : (Real.sqrt 17) ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 17 := Real.sqrt_pos.2 (by norm_num)
  unfold radical
  field_simp
  nlinarith

theorem radical_two : radical 2 = 2304 := by
  have hs : (Real.sqrt 17) ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 17 := Real.sqrt_pos.2 (by norm_num)
  unfold radical
  field_simp
  nlinarith


private theorem closed_formula (n : ℕ) (hn : 1 ≤ n) : (a n : ℝ) = radical n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain (_ | _ | _ | k) := n
    · omega
    · simpa [a_one] using radical_one.symm
    · simpa [a_two] using radical_two.symm
    · have hr : (a (k + 3) : ℝ) + 127 * (a (k + 1) : ℝ) = 24 * (a (k + 2) : ℝ) := by
        exact_mod_cast a_recurrence k
      rw [ih (k + 1) (by omega) (by omega), ih (k + 2) (by omega) (by omega)] at hr
      linarith [radical_rec k]

end OMA.Proof_oeis_a223687

open OMA.S_oeis_a223687 OMA.Proof_oeis_a223687 in
theorem OMA.solution : type_of% @OMA.S_oeis_a223687.main := by
  refine ⟨series_identity, ?_⟩
  intro n hn
  exact closed_formula n hn