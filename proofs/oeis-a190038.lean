import OMAStatements.S_oeis_a190038

/-!
OEIS A190038 (R. H. Hardin, May 04 2011): Number of nondecreasing arrangements of n+2 numbers in 0..6 with the last equal to 6 and each after the second equal to the sum of one or two of the preceding three.
Conjectures from Colin Barker, May 04 2018: G.f.: x*(10 - 12*x + 6*x^2 + x^3 + 3*x^4 + 2*x^5 - x^6 - x^7) / (1 - x)^3. a(n) = 3*a(n-1) - 3*a(n-2) + a(n-3) for n>8.

Proof. Prefixes are counted by their last three entries: pref(m, p, q, r) counts the prefixes of
length m + 3 that are nondecreasing and satisfy the condition at every entry after the second,
ending with p, q, r; appending an entry d (Fin.snoc) gives pref(m + 1, q, r, d) = sum over p of [r
<= d and d is one of p, q, r or the sum of two of them] pref(m, p, q, r) (`pg_snoc`, `pref_succ`).
The continuation counts Gv satisfy the transposed recursion, so a(m + 1) = sum over the starts s of
pref(0, s) Gv(m, s) (`a_dual`). Tables of Gv for m <= 11, checked level by level on the
nondecreasing states (`g1_eq`, ...), give the small values and the vanishing of the third difference
of Gv at m = 8 (`vec_id`), which propagates to every later m by linearity (`R_zero`). Hence the
third difference of a vanishes from n = 6 on (`rec_a`), and the g.f. and the recurrence follow by
comparing coefficients.
-/

namespace OMA.S_oeis_a190038

open PowerSeries Finset


/-- The entry d may follow the entries p, q, r. -/
def okc (p q r d : ℕ) : Prop := d = p ∨ d = q ∨ d = r ∨ d = p + q ∨ d = p + r ∨ d = q + r

instance (p q r d : ℕ) : Decidable (okc p q r d) := by unfold okc; infer_instance

/-- The conditions on a prefix: nondecreasing, and every entry after the second is the sum of one or
two of the preceding three. -/
def pg {L : ℕ} (y : Fin L → Fin 7) : Prop := Monotone y ∧ ∀ i : Fin L, 2 ≤ (i : ℕ) → okAt y i

instance {L : ℕ} : DecidablePred (@pg L) := fun y => by unfold pg okAt Monotone; infer_instance

lemma snoc_lt {m : ℕ} (y : Fin (m + 3) → Fin 7) (d : Fin 7) (j : ℕ) (hj : j < m + 4) (h : j < m + 3) :
    (Fin.snoc y d : Fin (m + 4) → Fin 7) ⟨j, hj⟩ = y ⟨j, h⟩ := by
  simp [Fin.snoc, h]

lemma mono_snoc {m : ℕ} (y : Fin (m + 3) → Fin 7) (d : Fin 7) :
    Monotone (Fin.snoc y d : Fin (m + 4) → Fin 7) ↔ Monotone y ∧ y (Fin.last (m + 2)) ≤ d := by
  rw [Fin.monotone_iff_le_succ, Fin.monotone_iff_le_succ, Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, Fin.succ_castSucc]

lemma ok_snoc_cs {m : ℕ} (y : Fin (m + 3) → Fin 7) (d : Fin 7) (i : Fin (m + 3)) :
    okAt (Fin.snoc y d : Fin (m + 4) → Fin 7) i.castSucc ↔ okAt y i := by
  unfold okAt
  constructor
  · rintro ⟨⟨j, hjb⟩, ⟨l, hlb⟩, hj, hl, hj3, hl3, hv⟩
    simp only [Fin.lt_def, Fin.val_castSucc] at hj hl hj3 hl3
    have hji : j < m + 3 := by have := i.isLt; omega
    have hli : l < m + 3 := by have := i.isLt; omega
    rw [Fin.snoc_castSucc, snoc_lt y d j hjb hji, snoc_lt y d l hlb hli] at hv
    refine ⟨⟨j, hji⟩, ⟨l, hli⟩, by simp only [Fin.lt_def]; exact hj, by simp only [Fin.lt_def]; exact hl,
      hj3, hl3, ?_⟩
    simpa only [ne_eq, Fin.mk.injEq] using hv
  · rintro ⟨⟨j, hjb⟩, ⟨l, hlb⟩, hj, hl, hj3, hl3, hv⟩
    simp only [Fin.lt_def] at hj hl
    refine ⟨⟨j, by omega⟩, ⟨l, by omega⟩, by simp only [Fin.lt_def, Fin.val_castSucc]; exact hj,
      by simp only [Fin.lt_def, Fin.val_castSucc]; exact hl, by simpa using hj3, by simpa using hl3, ?_⟩
    rw [Fin.snoc_castSucc, snoc_lt y d j (by omega) hjb, snoc_lt y d l (by omega) hlb]
    simpa only [ne_eq, Fin.mk.injEq] using hv

lemma ok_snoc_last {m : ℕ} (y : Fin (m + 3) → Fin 7) (d : Fin 7) :
    okAt (Fin.snoc y d : Fin (m + 4) → Fin 7) (Fin.last (m + 3)) ↔
      okc (y ⟨m, by omega⟩) (y ⟨m + 1, by omega⟩) (y ⟨m + 2, by omega⟩) d := by
  unfold okAt okc
  rw [Fin.snoc_last]
  constructor
  · rintro ⟨⟨j, hjb⟩, ⟨l, hlb⟩, hj, hl, hj3, hl3, hv⟩
    simp only [Fin.lt_def, Fin.val_last] at hj hl hj3 hl3
    rw [snoc_lt y d j hjb hj, snoc_lt y d l hlb hl] at hv
    simp only [ne_eq, Fin.mk.injEq] at hv
    have hj' : j = m ∨ j = m + 1 ∨ j = m + 2 := by omega
    have hl' : l = m ∨ l = m + 1 ∨ l = m + 2 := by omega
    rcases hj' with rfl | rfl | rfl <;> rcases hl' with rfl | rfl | rfl <;> omega
  · have e0 := snoc_lt y d m (by omega) (by omega)
    have e1 := snoc_lt y d (m + 1) (by omega) (by omega)
    have e2 := snoc_lt y d (m + 2) (by omega) (by omega)
    intro h
    rcases h with h | h | h | h | h | h
    · exact ⟨⟨m, by omega⟩, ⟨m, by omega⟩, by simp [Fin.lt_def], by simp [Fin.lt_def], by simp, by simp,
        Or.inl (by rw [e0]; exact h)⟩
    · exact ⟨⟨m + 1, by omega⟩, ⟨m + 1, by omega⟩, by simp [Fin.lt_def], by simp [Fin.lt_def], by simp,
        by simp, Or.inl (by rw [e1]; exact h)⟩
    · exact ⟨⟨m + 2, by omega⟩, ⟨m + 2, by omega⟩, by simp [Fin.lt_def], by simp [Fin.lt_def], by simp,
        by simp, Or.inl (by rw [e2]; exact h)⟩
    · exact ⟨⟨m, by omega⟩, ⟨m + 1, by omega⟩, by simp [Fin.lt_def], by simp [Fin.lt_def], by simp,
        by simp, Or.inr ⟨by simp, by rw [e0, e1]; exact h⟩⟩
    · exact ⟨⟨m, by omega⟩, ⟨m + 2, by omega⟩, by simp [Fin.lt_def], by simp [Fin.lt_def], by simp,
        by simp, Or.inr ⟨by simp, by rw [e0, e2]; exact h⟩⟩
    · exact ⟨⟨m + 1, by omega⟩, ⟨m + 2, by omega⟩, by simp [Fin.lt_def], by simp [Fin.lt_def], by simp,
        by simp, Or.inr ⟨by simp, by rw [e1, e2]; exact h⟩⟩

lemma pg_snoc {m : ℕ} (y : Fin (m + 3) → Fin 7) (d : Fin 7) :
    pg (Fin.snoc y d : Fin (m + 4) → Fin 7) ↔
      pg y ∧ y (Fin.last (m + 2)) ≤ d ∧
        okc (y ⟨m, by omega⟩) (y ⟨m + 1, by omega⟩) (y ⟨m + 2, by omega⟩) d := by
  unfold pg
  rw [mono_snoc, Fin.forall_fin_succ']
  simp only [Fin.val_castSucc, ok_snoc_cs, Fin.val_last, ok_snoc_last, show 2 ≤ m + 3 by omega,
    true_implies]
  tauto

/-- The prefixes of length m + 3 ending with p, q, r. -/
def pref (m : ℕ) (p q r : Fin 7) : ℕ :=
  ((univ : Finset (Fin (m + 3) → Fin 7)).filter (fun y => pg y ∧
    y ⟨m, by omega⟩ = p ∧ y ⟨m + 1, by omega⟩ = q ∧ y ⟨m + 2, by omega⟩ = r)).card

lemma pref_succ (m : ℕ) (q r d : Fin 7) :
    pref (m + 1) q r d = ∑ p : Fin 7, if r ≤ d ∧ okc p q r d then pref m p q r else 0 := by
  have h1 : pref (m + 1) q r d = ((univ : Finset (Fin (m + 3) → Fin 7)).filter (fun y => pg y ∧
      y ⟨m + 1, by omega⟩ = q ∧ y ⟨m + 2, by omega⟩ = r ∧ r ≤ d ∧
        okc (y ⟨m, by omega⟩) q r d)).card := by
    show ((univ : Finset (Fin (m + 4) → Fin 7)).filter (fun x => pg x ∧
      x ⟨m + 1, by omega⟩ = q ∧ x ⟨m + 2, by omega⟩ = r ∧ x ⟨m + 3, by omega⟩ = d)).card = _
    refine card_bij' (fun x _ => Fin.init x) (fun y _ => Fin.snoc y d) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      obtain ⟨hpg, h1, h2, h3⟩ := hx
      have e : x = Fin.snoc (Fin.init x) d := by
        rw [← h3]
        exact (Fin.snoc_init_self x).symm
      rw [e, pg_snoc] at hpg
      obtain ⟨hp, hd, hc⟩ := hpg
      refine ⟨hp, h1, h2, ?_, ?_⟩
      · rw [← h2]
        exact hd
      · rw [← h1, ← h2]
        exact hc
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      obtain ⟨hp, h1, h2, hd, hc⟩ := hy
      refine ⟨(pg_snoc y d).mpr ⟨hp, ?_, ?_⟩, ?_, ?_, ?_⟩
      · rw [show (Fin.last (m + 2) : Fin (m + 3)) = ⟨m + 2, by omega⟩ from rfl, h2]
        exact hd
      · rw [h1, h2]
        exact hc
      · rw [snoc_lt y d (m + 1) (by omega) (by omega)]
        exact h1
      · rw [snoc_lt y d (m + 2) (by omega) (by omega)]
        exact h2
      · exact Fin.snoc_last (α := fun _ => Fin 7) d y
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      rw [← hx.2.2.2]
      exact Fin.snoc_init_self x
    · intro y _
      simp
  rw [h1, card_eq_sum_card_fiberwise (f := fun y => y ⟨m, by omega⟩) (t := univ) (by simp)]
  refine sum_congr rfl (fun p _ => ?_)
  rw [filter_filter]
  unfold pref
  split_ifs with hc
  · congr 1
    ext y
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hp, h1, h2, _, _⟩, h0⟩
      exact ⟨hp, h0, h1, h2⟩
    · rintro ⟨hp, h0, h1, h2⟩
      refine ⟨⟨hp, h1, h2, hc.1, ?_⟩, h0⟩
      rw [h0]
      exact hc.2
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro y - ⟨⟨_, _, _, hd, hok⟩, h0⟩
    rw [h0] at hok
    exact hc ⟨hd, hok⟩

lemma pg3 : ∀ p q r : Fin 7, pg ![p, q, r] ↔
    (p ≤ q ∧ q ≤ r ∧ ((r : ℕ) = p ∨ (r : ℕ) = q ∨ (r : ℕ) = p + q)) := by
  decide +kernel

lemma pref_zero (p q r : Fin 7) :
    pref 0 p q r = if p ≤ q ∧ q ≤ r ∧ ((r : ℕ) = p ∨ (r : ℕ) = q ∨ (r : ℕ) = p + q) then 1 else 0 := by
  unfold pref
  have e : ∀ y : Fin 3 → Fin 7, y = ![y 0, y 1, y 2] := fun y => by
    funext i
    fin_cases i <;> rfl
  split_ifs with hc
  · rw [card_eq_one]
    refine ⟨![p, q, r], ?_⟩
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨_, h0, h1, h2⟩
      have h0' : y 0 = p := h0
      have h1' : y 1 = q := h1
      have h2' : y 2 = r := h2
      rw [e y, h0', h1', h2']
    · rintro rfl
      exact ⟨(pg3 p q r).mpr hc, rfl, rfl, rfl⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro y - ⟨hp, h0, h1, h2⟩
    apply hc
    rw [e y] at hp
    have := (pg3 (y 0) (y 1) (y 2)).mp hp
    rw [show y 0 = p from h0, show y 1 = q from h1, show y 2 = r from h2] at this
    exact this

lemma a_eq (m : ℕ) : a (m + 1) = ∑ p : Fin 7, ∑ q : Fin 7, pref m p q ⟨6, by norm_num⟩ := by
  unfold a pref
  have hg : ∀ x : Fin (m + 3) → Fin 7, good x ↔ pg x ∧ x ⟨m + 2, by omega⟩ = ⟨6, by norm_num⟩ := by
    intro x
    unfold good pg
    rw [Fin.ext_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h3⟩, h2⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩
      exact ⟨h1, h2, h3⟩
  rw [filter_congr (fun x _ => hg x)]
  rw [card_eq_sum_card_fiberwise (f := fun x : Fin (m + 3) → Fin 7 => x ⟨m, by omega⟩) (t := univ) (by simp)]
  refine sum_congr rfl (fun p _ => ?_)
  rw [filter_filter,
    card_eq_sum_card_fiberwise (f := fun x : Fin (m + 3) → Fin 7 => x ⟨m + 1, by omega⟩) (t := univ) (by simp)]
  refine sum_congr rfl (fun q _ => ?_)
  rw [filter_filter]
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and]
  tauto

/-! Continuations: Gv m s counts the ways to continue m more entries from the last three entries s
and end with 6. -/

/-- The continuation counts. -/
def Gv : ℕ → Fin 7 → Fin 7 → Fin 7 → ℕ
  | 0, _, _, r => if (r : ℕ) = 6 then 1 else 0
  | m + 1, p, q, r => ∑ d : Fin 7, if r ≤ d ∧ okc p q r d then Gv m q r d else 0

lemma Gv_succ (m : ℕ) (p q r : Fin 7) :
    Gv (m + 1) p q r = ∑ d : Fin 7, if r ≤ d ∧ okc p q r d then Gv m q r d else 0 := rfl

lemma shift (m j : ℕ) :
    ∑ p : Fin 7, ∑ q : Fin 7, ∑ r : Fin 7, pref (m + 1) p q r * Gv j p q r =
      ∑ p : Fin 7, ∑ q : Fin 7, ∑ r : Fin 7, pref m p q r * Gv (j + 1) p q r := by
  simp only [pref_succ, Gv_succ, sum_mul, mul_sum, ite_mul, mul_ite, zero_mul, mul_zero]
  calc ∑ q : Fin 7, ∑ r : Fin 7, ∑ d : Fin 7, ∑ p : Fin 7,
        (if r ≤ d ∧ okc p q r d then pref m p q r * Gv j q r d else 0)
      = ∑ q : Fin 7, ∑ r : Fin 7, ∑ p : Fin 7, ∑ d : Fin 7,
        (if r ≤ d ∧ okc p q r d then pref m p q r * Gv j q r d else 0) :=
          sum_congr rfl (fun q _ => sum_congr rfl (fun r _ => Finset.sum_comm))
    _ = ∑ q : Fin 7, ∑ p : Fin 7, ∑ r : Fin 7, ∑ d : Fin 7,
        (if r ≤ d ∧ okc p q r d then pref m p q r * Gv j q r d else 0) :=
          sum_congr rfl (fun q _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

lemma a_dual (m : ℕ) :
    (a (m + 1) : ℤ) = ∑ p : Fin 7, ∑ q : Fin 7, ∑ r : Fin 7,
      (if p ≤ q ∧ q ≤ r ∧ ((r : ℕ) = p ∨ (r : ℕ) = q ∨ (r : ℕ) = p + q) then (1 : ℤ) else 0) *
        (Gv m p q r : ℤ) := by
  have h0 : a (m + 1) = ∑ p : Fin 7, ∑ q : Fin 7, ∑ r : Fin 7, pref m p q r * Gv 0 p q r := by
    rw [a_eq]
    refine sum_congr rfl (fun p _ => sum_congr rfl (fun q _ => ?_))
    have hk : ∀ r : Fin 7, ((r : ℕ) = 6) ↔ r = ⟨6, by norm_num⟩ := fun r => by rw [Fin.ext_iff]
    simp only [Gv, mul_ite, mul_one, mul_zero, hk, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hs : ∀ i j : ℕ, ∑ p : Fin 7, ∑ q : Fin 7, ∑ r : Fin 7, pref i p q r * Gv j p q r =
      ∑ p : Fin 7, ∑ q : Fin 7, ∑ r : Fin 7, pref 0 p q r * Gv (i + j) p q r := by
    intro i
    induction i with
    | zero => intro j; simp
    | succ i ih =>
      intro j
      rw [shift, ih, show i + (j + 1) = i + 1 + j by ring]
  rw [h0, hs, add_zero]
  push_cast
  simp only [pref_zero]
  push_cast
  rfl

/-! `Gv` is a computable function; the small values are computed directly. -/


/-- The weights of the starts: the arrangements of length 3. -/
def w (p q r : Fin 7) : ℤ :=
  if p ≤ q ∧ q ≤ r ∧ ((r : ℕ) = p ∨ (r : ℕ) = q ∨ (r : ℕ) = p + q) then 1 else 0

lemma a_S (m : ℕ) : (a (m + 1) : ℤ) = ∑ p : Fin 7, ∑ q : Fin 7, ∑ r : Fin 7, w p q r * (Gv m p q r : ℤ) :=
  a_dual m

lemma w_congr (f g : Fin 7 → Fin 7 → Fin 7 → ℕ) (h : ∀ p q r : Fin 7, p ≤ q → q ≤ r → f p q r = g p q r) :
    ∑ p : Fin 7, ∑ q : Fin 7, ∑ r : Fin 7, w p q r * (f p q r : ℤ) =
      ∑ p : Fin 7, ∑ q : Fin 7, ∑ r : Fin 7, w p q r * (g p q r : ℤ) := by
  refine sum_congr rfl (fun p _ => sum_congr rfl (fun q _ => sum_congr rfl (fun r _ => ?_)))
  unfold w
  split_ifs with hc
  · rw [h p q r hc.1 hc.2.1]
  · simp

lemma a1 : (a 1 : ℤ) = 10 := by
  rw [a_S]
  decide +kernel

lemma a2 : (a 2 : ℤ) = 18 := by
  rw [a_S]
  decide +kernel

lemma a3 : (a 3 : ℤ) = 30 := by
  rw [a_S]
  decide +kernel

lemma a4 : (a 4 : ℤ) = 47 := by
  rw [a_S]
  decide +kernel

lemma a5 : (a 5 : ℤ) = 72 := by
  rw [a_S]
  decide +kernel

lemma a6 : (a 6 : ℤ) = 107 := by
  rw [a_S]
  decide +kernel

lemma a7 : (a 7 : ℤ) = 151 := by
  rw [a_S]
  decide +kernel

lemma a8 : (a 8 : ℤ) = 203 := by
  rw [a_S]
  decide +kernel

lemma a9 : (a 9 : ℤ) = 263 := by
  rw [a_S]
  decide +kernel

lemma a10 : (a 10 : ℤ) = 331 := by
  rw [a_S]
  decide +kernel

lemma a11 : (a 11 : ℤ) = 407 := by
  rw [a_S]
  decide +kernel

/-- The third difference of the continuation counts. -/
def R (m : ℕ) (p q r : Fin 7) : ℤ := (Gv (m + 3) p q r : ℤ) - 3 * (Gv (m + 2) p q r : ℤ) + 3 * (Gv (m + 1) p q r : ℤ) - (Gv m p q r : ℤ)

lemma R_succ (m : ℕ) (p q r : Fin 7) :
    R (m + 1) p q r = ∑ d : Fin 7, if r ≤ d ∧ okc p q r d then R m q r d else 0 := by
  unfold R
  rw [show m + 1 + 1 = m + 1 + 1 by ring, show m + 1 + 2 = m + 2 + 1 by ring, show m + 1 + 3 = m + 3 + 1 by ring]
  rw [Gv_succ (m + 3), Gv_succ (m + 2), Gv_succ (m + 1), Gv_succ m]
  push_cast
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl (fun d _ => ?_)
  split_ifs <;> ring

lemma vec_id : ∀ p q r : Fin 7, p ≤ q → q ≤ r → (Gv 11 p q r : ℤ) - 3 * (Gv 10 p q r : ℤ) + 3 * (Gv 9 p q r : ℤ) - (Gv 8 p q r : ℤ) = 0 := by
  decide +kernel

lemma R_zero (m : ℕ) (hm : 8 ≤ m) : ∀ p q r : Fin 7, p ≤ q → q ≤ r → R m p q r = 0 := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro p q r hpq hqr
    unfold R
    exact vec_id p q r hpq hqr
  | succ m hm ih =>
    intro p q r hpq hqr
    rw [R_succ]
    refine sum_eq_zero (fun d _ => ?_)
    split_ifs with hc
    · exact ih q r d hqr hc.1
    · rfl

lemma rec_a (n : ℕ) (hn : 6 ≤ n) : (a (n + 3) : ℤ) - 3 * (a (n + 2) : ℤ) + 3 * (a (n + 1) : ℤ) - (a n : ℤ) = 0 := by
  rcases Nat.lt_or_ge n 9 with h | h
  · interval_cases n
    · rw [a9, a8, a7, a6]
      norm_num
    · rw [a10, a9, a8, a7]
      norm_num
    · rw [a11, a10, a9, a8]
      norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [show m + 1 + 1 = m + 1 + 1 by ring, show m + 1 + 2 = m + 2 + 1 by ring, show m + 1 + 3 = m + 3 + 1 by ring]
    simp only [a_S]
    have hR := R_zero m (by omega)
    unfold R at hR
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_eq_zero (fun p _ => sum_eq_zero (fun q _ => sum_eq_zero (fun r _ => ?_)))
    by_cases hc : p ≤ q ∧ q ≤ r
    · linear_combination (w p q r) * hR p q r hc.1 hc.2
    · have hw : w p q r = 0 := by
        unfold w
        rw [if_neg (fun h => hc ⟨h.1, h.2.1⟩)]
      rw [hw]
      ring

/-- Barker's g.f. -/
theorem gf :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 3 =
      X * (10 - 12 * X + 6 * X ^ 2 + X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 - X ^ 6 - X ^ 7) := by
  have v1 : (a 1 : ℚ) = 10 := by exact_mod_cast a1
  have v2 : (a 2 : ℚ) = 18 := by exact_mod_cast a2
  have v3 : (a 3 : ℚ) = 30 := by exact_mod_cast a3
  have v4 : (a 4 : ℚ) = 47 := by exact_mod_cast a4
  have v5 : (a 5 : ℚ) = 72 := by exact_mod_cast a5
  have v6 : (a 6 : ℚ) = 107 := by exact_mod_cast a6
  have v7 : (a 7 : ℚ) = 151 := by exact_mod_cast a7
  have v8 : (a 8 : ℚ) = 203 := by exact_mod_cast a8
  set A := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) with hA
  have e1 : A * (1 - X) ^ 3 = A - C (3 : ℚ) * (A * X ^ 1) + C (3 : ℚ) * (A * X ^ 2) - A * X ^ 3 := by
    simp only [map_ofNat]
    ring
  have e2 : (X * (10 - 12 * X + 6 * X ^ 2 + X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 - X ^ 6 - X ^ 7) : ℚ⟦X⟧) = X ^ 1 * C (10 : ℚ) - X ^ 2 * C (12 : ℚ) + X ^ 3 * C (6 : ℚ) + X ^ 4 + X ^ 5 * C (3 : ℚ) + X ^ 6 * C (2 : ℚ) - X ^ 7 - X ^ 8 := by
    simp only [map_ofNat]
    ring
  rw [e1, e2]
  ext n
  simp only [map_sub, map_add, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, hA, coeff_mk,
    coeff_C_mul]
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | m
  · simp
  · simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceEqDiff, if_true,
      if_false, v1]
    all_goals norm_num
  · simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceEqDiff, if_true,
      if_false, v1, v2]
    all_goals norm_num
  · simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceEqDiff, if_true,
      if_false, v1, v2, v3]
    all_goals norm_num
  · simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceEqDiff, if_true,
      if_false, v1, v2, v3, v4]
    all_goals norm_num
  · simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceEqDiff, if_true,
      if_false, v2, v3, v4, v5]
    all_goals norm_num
  · simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceEqDiff, if_true,
      if_false, v3, v4, v5, v6]
    all_goals norm_num
  · simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceEqDiff, if_true,
      if_false, v4, v5, v6, v7]
    all_goals norm_num
  · simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceEqDiff, if_true,
      if_false, v5, v6, v7, v8]
    all_goals norm_num
  · simp only [show ¬ (m + 9 = 0) by omega,
      show 1 ≤ m + 9 by omega,
      show m + 9 - 1 = m + 8 by omega,
      show ¬ (m + 8 = 0) by omega,
      show 2 ≤ m + 9 by omega,
      show m + 9 - 2 = m + 7 by omega,
      show ¬ (m + 7 = 0) by omega,
      show 3 ≤ m + 9 by omega,
      show m + 9 - 3 = m + 6 by omega,
      show ¬ (m + 6 = 0) by omega,
      show ¬ (m + 9 = 1) by omega,
      show ¬ (m + 9 = 2) by omega,
      show ¬ (m + 9 = 3) by omega,
      show ¬ (m + 9 = 4) by omega,
      show ¬ (m + 9 = 5) by omega,
      show ¬ (m + 9 = 6) by omega,
      show ¬ (m + 9 = 7) by omega,
      show ¬ (m + 9 = 8) by omega, if_true, if_false]
    have h := rec_a (m + 6) (by omega)
    rw [show m + 6 + 1 = m + 7 by ring, show m + 6 + 2 = m + 8 by ring, show m + 6 + 3 = m + 9 by ring] at h
    have hq : (a (m + 9) : ℚ) - 3 * (a (m + 8) : ℚ) + 3 * (a (m + 7) : ℚ) - (a (m + 6) : ℚ) = 0 := by exact_mod_cast h
    linear_combination hq

/-- Barker's recurrence. -/
theorem recur : ∀ n : ℕ, 8 < n → (a n : ℤ) = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
  rw [show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega]
  have h := rec_a (m + 6) (by omega)
  rw [show m + 6 + 1 = m + 7 by ring, show m + 6 + 2 = m + 8 by ring, show m + 6 + 3 = m + 9 by ring] at h
  linear_combination h

/-- Barker's conjectures. -/
theorem conjecture :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 3 =
      X * (10 - 12 * X + 6 * X ^ 2 + X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 - X ^ 6 - X ^ 7) ∧
    ∀ n : ℕ, 8 < n → (a n : ℤ) = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) :=
  ⟨gf, recur⟩

end OMA.S_oeis_a190038

theorem OMA.solution : type_of% @OMA.S_oeis_a190038.main :=
  OMA.S_oeis_a190038.conjecture
