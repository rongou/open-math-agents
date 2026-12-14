import OMAStatements.S_oeis_a282523
import Mathlib

/-!
# oeis-a282523: counting n X 3 arrays row by row

`F m p r` counts the ways to continue a top row `r` (below an optional row `p`) by `m` more rows; it
satisfies a linear recursion over the next row. The defect of the conjectured recurrence satisfies
the same recursion; it vanishes at `m = 0` for all 72 states by one kernel computation of a
memoised copy `Fc` of `F`, so it vanishes identically. Summing over the top row gives the
recurrence for `a`, and the generating function follows by comparing coefficients.
-/

namespace OMA.P_oeis_a282523

open OMA.S_oeis_a282523

abbrev R := Fin 3 → Fin 2

/-- The entry of an optional row at column `j`, `0` outside. -/
def rv (p : Option R) (j : ℤ) : ℕ :=
  match p with
  | none => 0
  | some r => if h : 0 ≤ j ∧ j < 3 then (r ⟨j.toNat, by omega⟩ : ℕ) else 0

/-- Row `i` of `x`, if it exists. -/
def orow {n : ℕ} (x : Fin n → R) (i : ℤ) : Option R :=
  if h : 0 ≤ i ∧ i < n then some (x ⟨i.toNat, by omega⟩) else none

lemma get_eq {n : ℕ} (x : Fin n → R) (i j : ℤ) : S_oeis_a282523.get x i j = rv (orow x i) j := by
  unfold S_oeis_a282523.get rv orow
  by_cases hi : 0 ≤ i ∧ i < n
  · rw [dif_pos hi]
    dsimp only
    by_cases hj : 0 ≤ j ∧ j < 3
    · rw [dif_pos ⟨hi.1, hi.2, hj.1, hj.2⟩, dif_pos hj]
    · rw [dif_neg (by tauto), dif_neg hj]
  · rw [dif_neg (by tauto), dif_neg hi]

/-- King-move ones around column `j` of row `r`, with rows `p` above and `s` below. -/
def kc (p : Option R) (r : R) (s : Option R) (j : ℤ) : ℕ :=
  rv p (j - 1) + rv p j + rv p (j + 1) + (rv (some r) (j - 1) + rv (some r) (j + 1)) +
    (rv s (j - 1) + rv s j + rv s (j + 1))

/-- The condition on row `r` between rows `p` and `s`. -/
def W (p : Option R) (r : R) (s : Option R) : Prop := ∀ j : Fin 3, r j = 1 → kc p r s j ≤ 2

instance (p : Option R) (r : R) (s : Option R) : Decidable (W p r s) := by
  unfold W; infer_instance

lemma orow_self {n : ℕ} (x : Fin n → R) (i : Fin n) : orow x (i : ℕ) = some (x i) := by
  unfold orow; rw [dif_pos (by omega)]; congr

lemma kingOnes_eq {n : ℕ} (x : Fin n → R) (i : Fin n) (j : Fin 3) :
    kingOnes x (i : ℕ) (j : ℕ) = kc (orow x ((i : ℕ) - 1)) (x i) (orow x ((i : ℕ) + 1)) (j : ℕ) := by
  unfold kingOnes kc
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, get_eq]
  simp only [show ((0 : Fin 3) = 1) ↔ False by decide, show ((2 : Fin 3) = 1) ↔ False by decide,
    false_and, and_false, and_self, if_false, if_true]
  simp only [add_zero, show ∀ z : ℤ, z + 1 - 1 = z from fun z => by ring,
    show ∀ z : ℤ, z + 2 - 1 = z + 1 from fun z => by ring,
    orow_self]
  try ring

lemma valid_iff {n : ℕ} (x : Fin n → R) :
    Valid x ↔ ∀ i : Fin n, W (orow x ((i : ℕ) - 1)) (x i) (orow x ((i : ℕ) + 1)) := by
  unfold Valid W
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [kingOnes_eq]

/-- The window conditions, row by row, with `p` the row above the first one. -/
def G : (m : ℕ) → Option R → (Fin m → R) → Prop
  | 0, _, _ => True
  | m + 1, p, y => W p (y 0) (orow (Fin.tail y) 0) ∧ G m (some (y 0)) (Fin.tail y)

instance decG : ∀ (m : ℕ) (p : Option R) (y : Fin m → R), Decidable (G m p y)
  | 0, _, _ => isTrue trivial
  | m + 1, p, y => by
    unfold G
    haveI := decG m (some (y 0)) (Fin.tail y)
    infer_instance

lemma orow_tail {m : ℕ} (y : Fin (m + 1) → R) (t : ℤ) (ht : 0 ≤ t) :
    orow (Fin.tail y) t = orow y (t + 1) := by
  unfold orow
  by_cases h : 0 ≤ t ∧ t < m
  · rw [dif_pos h, dif_pos (by omega)]
    simp only [Fin.tail, Option.some.injEq]
    congr 1; ext; simp only [Fin.val_succ]; omega
  · rw [dif_neg h, dif_neg (by omega)]

lemma G_iff : ∀ (m : ℕ) (p : Option R) (y : Fin m → R),
    G m p y ↔ ∀ i : Fin m, W (if (i : ℕ) = 0 then p else orow y ((i : ℕ) - 1)) (y i) (orow y ((i : ℕ) + 1)) := by
  intro m
  induction m with
  | zero => intro p y; exact ⟨fun _ i => i.elim0, fun _ => trivial⟩
  | succ m ih =>
    intro p y
    rw [G, ih, Fin.forall_fin_succ]
    apply and_congr
    · simp only [Fin.val_zero, if_true, Nat.cast_zero, zero_add]
      rw [orow_tail y 0 le_rfl, zero_add]
    · refine forall_congr' fun i => ?_
      have e1 : orow (Fin.tail y) ((i : ℕ) + 1) = orow y (((i.succ : Fin (m + 1)) : ℕ) + 1) := by
        rw [orow_tail y _ (by omega)]; simp
      have e2 : (if (i : ℕ) = 0 then some (y 0) else orow (Fin.tail y) ((i : ℕ) - 1)) =
          orow y (((i.succ : Fin (m + 1)) : ℕ) - 1) := by
        split_ifs with h
        · have : ((i.succ : Fin (m + 1)) : ℕ) = 1 := by simp [h]
          rw [this]; unfold orow; rw [dif_pos (by omega)]; rfl
        · rw [orow_tail y _ (by omega)]; congr 1; (try simp)
      rw [e1, e2, if_neg (by simp)]
      rfl

lemma valid_iff_G {n : ℕ} (x : Fin n → R) : Valid x ↔ G n none x := by
  rw [valid_iff, G_iff]
  refine forall_congr' fun i => ?_
  split_ifs with h
  · rw [h]; unfold orow; rw [dif_neg (by omega)]
  · rfl

/-- Ways to continue a first row `r` (below an optional row `p`) by `m` more rows. -/
def F (m : ℕ) (p : Option R) (r : R) : ℕ :=
  (Finset.univ.filter fun y : Fin m → R => G (m + 1) p (Fin.cons r y)).card

lemma card_succ (m : ℕ) (P : (Fin (m + 1) → R) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = ∑ r : R, (Finset.univ.filter fun y : Fin m → R => P (Fin.cons r y)).card := by
  simp only [Finset.card_filter]
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => R)).sum_comp, Fintype.sum_prod_type]
  rfl

lemma a_eq (m : ℕ) : a (m + 1) = ∑ r : R, F m none r := by
  unfold a F
  rw [card_succ]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact congrArg Finset.card (Finset.filter_congr fun y _ => valid_iff_G _)

lemma orow_nil (y : Fin 0 → R) (t : ℤ) : orow y t = none := by
  unfold orow; rw [dif_neg (by omega)]

lemma orow_cons0 {m : ℕ} (s : R) (y : Fin m → R) : orow (Fin.cons s y : Fin (m + 1) → R) 0 = some s := by
  unfold orow; rw [dif_pos (by omega)]; rfl

lemma F_zero (p : Option R) (r : R) : F 0 p r = if W p r none then 1 else 0 := by
  unfold F
  have := orow_nil (Fin.tail (Fin.cons r (Fin.elim0 : Fin 0 → R) : Fin 1 → R)) 0
  split_ifs with h
  · rw [Finset.card_eq_one]; refine ⟨Fin.elim0, ?_⟩
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _; funext i; exact i.elim0
    · intro hy; subst hy; refine ⟨?_, trivial⟩; simpa [this, orow_nil] using h
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y _ hy
    apply h
    have hy0 := hy.1
    have : y = Fin.elim0 := funext fun i => i.elim0
    subst this
    simpa [this, orow_nil] using hy0

lemma F_succ (m : ℕ) (p : Option R) (r : R) :
    F (m + 1) p r = ∑ s : R, if W p r (some s) then F m (some r) s else 0 := by
  unfold F
  rw [card_succ]
  refine Finset.sum_congr rfl fun s _ => ?_
  have e : ∀ y : Fin m → R, G (m + 1 + 1) p (Fin.cons r (Fin.cons s y)) ↔
      W p r (some s) ∧ G (m + 1) (some r) (Fin.cons s y) := by
    intro y
    rw [G]
    simp only [Fin.cons_zero, Fin.tail_cons, orow_cons0]
  simp only [e]
  split_ifs with h
  · simp [h]
  · simp [h]

lemma sumR {M : Type*} [AddCommMonoid M] (g : R → M) :
    ∑ s : R, g s = ∑ y0 : Fin 2, ∑ y1 : Fin 2, ∑ y2 : Fin 2, g ![y0, y1, y2] := by
  let e : Fin 2 × Fin 2 × Fin 2 ≃ R :=
    ⟨fun q => ![q.1, q.2.1, q.2.2], fun f => (f 0, f 1, f 2), fun q => by simp,
      fun f => by ext i; fin_cases i <;> rfl⟩
  rw [← e.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

lemma eR (q : R) : q = ![q 0, q 1, q 2] := by ext j; fin_cases j <;> rfl

def rs : List R := [![0,0,0], ![0,0,1], ![0,1,0], ![0,1,1], ![1,0,0], ![1,0,1], ![1,1,0], ![1,1,1]]

lemma rs_sum {M : Type*} [AddCommMonoid M] (g : R → M) : ∑ s : R, g s = (rs.map g).sum := by
  rw [sumR]; simp [Fin.sum_univ_two, rs, add_assoc]

/-- `F` computed by recursion over the row list `rs`. -/
noncomputable def Fc (m : ℕ) : Option R → R → ℕ :=
  Nat.rec (motive := fun _ => Option R → R → ℕ) (fun p r => if W p r none then 1 else 0)
    (fun _ f p r => (rs.map fun s => if W p r (some s) then f (some r) s else 0).sum) m

lemma FF (m : ℕ) : F m = Fc m := by
  induction m with
  | zero => funext p r; rw [F_zero]; rfl
  | succ m ih => funext p r; rw [F_succ, rs_sum, ih]; rfl

/-- The defect of the recurrence for the counts from a given state. -/
def D (m : ℕ) (p : Option R) (r : R) : ℤ := (F (m + 8) p r : ℤ) - ((5 : ℤ) * (F (m + 7) p r : ℤ) + (2 : ℤ) * (F (m + 6) p r : ℤ) + (-1 : ℤ) * (F (m + 5) p r : ℤ) + (-24 : ℤ) * (F (m + 4) p r : ℤ) + (13 : ℤ) * (F (m + 3) p r : ℤ) + (0 : ℤ) * (F (m + 2) p r : ℤ) + (-2 : ℤ) * (F (m + 1) p r : ℤ) + (6 : ℤ) * (F (m + 0) p r : ℤ))

lemma D_succ (m : ℕ) (p : Option R) (r : R) :
    D (m + 1) p r = ∑ s : R, if W p r (some s) then D m (some r) s else 0 := by
  unfold D
  rw [show m + 1 + 0 = (m + 0) + 1 by omega, show m + 1 + 1 = (m + 1) + 1 by omega, show m + 1 + 2 = (m + 2) + 1 by omega, show m + 1 + 3 = (m + 3) + 1 by omega, show m + 1 + 4 = (m + 4) + 1 by omega, show m + 1 + 5 = (m + 5) + 1 by omega, show m + 1 + 6 = (m + 6) + 1 by omega, show m + 1 + 7 = (m + 7) + 1 by omega, show m + 1 + 8 = (m + 8) + 1 by omega]
  rw [F_succ (m + 0), F_succ (m + 1), F_succ (m + 2), F_succ (m + 3), F_succ (m + 4), F_succ (m + 5), F_succ (m + 6), F_succ (m + 7), F_succ (m + 8)]
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> ring

lemma D_zero (p : Option R) (r : R) : D 0 p r = 0 := by
  have hr : ∀ r : R, r ∈ rs := fun r => by
    rw [eR r]; generalize r 0 = a, r 1 = b, r 2 = c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  have key : ∀ p ∈ none :: rs.map some, ∀ r ∈ rs, Fc 8 p r + Fc 5 p r + 24 * Fc 4 p r +
      2 * Fc 1 p r = 5 * Fc 7 p r + 2 * Fc 6 p r + 13 * Fc 3 p r + 6 * Fc 0 p r := by
    decide +kernel
  have := key p (by cases p <;> simp [hr]) r (hr r)
  unfold D; simp only [FF, zero_add]; omega

lemma D_all (m : ℕ) : ∀ p r, D m p r = 0 := by
  induction m with
  | zero => exact D_zero
  | succ m ih => intro p r; rw [D_succ]; simp only [ih, ite_self, Finset.sum_const_zero]

theorem a_rec (m : ℕ) : (a (m + 9) : ℤ) = (5 : ℤ) * (a (m + 8) : ℤ) + (2 : ℤ) * (a (m + 7) : ℤ) + (-1 : ℤ) * (a (m + 6) : ℤ) + (-24 : ℤ) * (a (m + 5) : ℤ) + (13 : ℤ) * (a (m + 4) : ℤ) + (0 : ℤ) * (a (m + 3) : ℤ) + (-2 : ℤ) * (a (m + 2) : ℤ) + (6 : ℤ) * (a (m + 1) : ℤ) := by
  have h1 : (a (m + 1) : ℤ) = ∑ r : R, (F (m + 0) none r : ℤ) := by
    rw [show m + 1 = (m + 0) + 1 from rfl, a_eq]; push_cast; rfl
  have h2 : (a (m + 2) : ℤ) = ∑ r : R, (F (m + 1) none r : ℤ) := by
    rw [show m + 2 = (m + 1) + 1 from rfl, a_eq]; push_cast; rfl
  have h3 : (a (m + 3) : ℤ) = ∑ r : R, (F (m + 2) none r : ℤ) := by
    rw [show m + 3 = (m + 2) + 1 from rfl, a_eq]; push_cast; rfl
  have h4 : (a (m + 4) : ℤ) = ∑ r : R, (F (m + 3) none r : ℤ) := by
    rw [show m + 4 = (m + 3) + 1 from rfl, a_eq]; push_cast; rfl
  have h5 : (a (m + 5) : ℤ) = ∑ r : R, (F (m + 4) none r : ℤ) := by
    rw [show m + 5 = (m + 4) + 1 from rfl, a_eq]; push_cast; rfl
  have h6 : (a (m + 6) : ℤ) = ∑ r : R, (F (m + 5) none r : ℤ) := by
    rw [show m + 6 = (m + 5) + 1 from rfl, a_eq]; push_cast; rfl
  have h7 : (a (m + 7) : ℤ) = ∑ r : R, (F (m + 6) none r : ℤ) := by
    rw [show m + 7 = (m + 6) + 1 from rfl, a_eq]; push_cast; rfl
  have h8 : (a (m + 8) : ℤ) = ∑ r : R, (F (m + 7) none r : ℤ) := by
    rw [show m + 8 = (m + 7) + 1 from rfl, a_eq]; push_cast; rfl
  have h9 : (a (m + 9) : ℤ) = ∑ r : R, (F (m + 8) none r : ℤ) := by
    rw [show m + 9 = (m + 8) + 1 from rfl, a_eq]; push_cast; rfl
  rw [h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hf : ∀ r, (F (m + 8) none r : ℤ) = (5 : ℤ) * (F (m + 7) none r : ℤ) + (2 : ℤ) * (F (m + 6) none r : ℤ) + (-1 : ℤ) * (F (m + 5) none r : ℤ) + (-24 : ℤ) * (F (m + 4) none r : ℤ) + (13 : ℤ) * (F (m + 3) none r : ℤ) + (0 : ℤ) * (F (m + 2) none r : ℤ) + (-2 : ℤ) * (F (m + 1) none r : ℤ) + (6 : ℤ) * (F (m + 0) none r : ℤ) := fun r => by
    have := D_all m none r; unfold D at this; linarith
  simp only [hf, Finset.sum_add_distrib, ← Finset.mul_sum]

lemma ha (k : ℕ) : a (k + 1) = (rs.map fun r => Fc k none r).sum := by rw [a_eq, rs_sum, FF]

lemma a18 : a 1 = 8 ∧ a 2 = 43 ∧ a 3 = 206 ∧ a 4 = 1097 ∧ a 5 = 5675 ∧ a 6 = 29433 ∧
    a 7 = 153037 ∧ a 8 = 794716 := by
  refine ⟨(ha 0).trans ?_, (ha 1).trans ?_, (ha 2).trans ?_, (ha 3).trans ?_, (ha 4).trans ?_,
    (ha 5).trans ?_, (ha 6).trans ?_, (ha 7).trans ?_⟩ <;> decide +kernel

open PowerSeries in
theorem full :
    (∀ n : ℕ, 8 < n → (a n : ℤ) = 5 * a (n - 1) + 2 * a (n - 2) - a (n - 3) - 24 * a (n - 4) +
      13 * a (n - 5) - 2 * a (n - 7) + 6 * a (n - 8)) ∧
    (PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) *
        (1 - 5 * X - 2 * X ^ 2 + X ^ 3 + 24 * X ^ 4 - 13 * X ^ 5 + 2 * X ^ 7 - 6 * X ^ 8) =
      X * (8 + 3 * X - 25 * X ^ 2 - 11 * X ^ 3 + 13 * X ^ 4 - 2 * X ^ 5 + 4 * X ^ 6 + 6 * X ^ 7)) := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    rw [a_rec m]
    simp only [show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega,
      show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega,
      show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
    ring
  · set b := PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) with hb
    have hL : b * (1 - 5 * X - 2 * X ^ 2 + X ^ 3 + 24 * X ^ 4 - 13 * X ^ 5 + 2 * X ^ 7 - 6 * X ^ 8) =
        b + C (-5 : ℤ) * (b * X ^ 1) + C (-2 : ℤ) * (b * X ^ 2) + C (1 : ℤ) * (b * X ^ 3) +
          C (24 : ℤ) * (b * X ^ 4) + C (-13 : ℤ) * (b * X ^ 5) + C (2 : ℤ) * (b * X ^ 7) +
          C (-6 : ℤ) * (b * X ^ 8) := by
      simp only [map_neg, map_ofNat, map_one, neg_mul, one_mul]; ring
    have hR : (X * (8 + 3 * X - 25 * X ^ 2 - 11 * X ^ 3 + 13 * X ^ 4 - 2 * X ^ 5 + 4 * X ^ 6 +
        6 * X ^ 7) : PowerSeries ℤ) = C (8 : ℤ) * X ^ 1 + C (3 : ℤ) * X ^ 2 + C (-25 : ℤ) * X ^ 3 +
          C (-11 : ℤ) * X ^ 4 + C (13 : ℤ) * X ^ 5 + C (-2 : ℤ) * X ^ 6 + C (4 : ℤ) * X ^ 7 +
          C (6 : ℤ) * X ^ 8 := by
      simp only [map_neg, map_ofNat, neg_mul]; ring
    rw [hL, hR]
    ext c
    simp only [map_add, coeff_C_mul, coeff_mul_X_pow', hb, coeff_mk, coeff_C]
    rcases Nat.lt_or_ge c 9 with h | h
    · interval_cases c <;> simp [a18]
    · obtain ⟨m, rfl⟩ : ∃ m, c = m + 9 := ⟨c - 9, by omega⟩
      have hr := a_rec m
      simp (disch := omega) only [if_pos, if_neg, show m + 9 - 1 = m + 8 by omega,
        show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega,
        show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega,
        show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      linarith

end OMA.P_oeis_a282523

theorem OMA.solution : type_of% @OMA.S_oeis_a282523.main := OMA.P_oeis_a282523.full
