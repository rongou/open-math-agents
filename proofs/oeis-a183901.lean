import OMAStatements.S_oeis_a183901

/-!
Proof of Barker's conjectures for A183901 (nondecreasing arrangements of n+3 numbers in 0..6 with
each number being the sum mod 7 of three others).

* Whether the condition holds at a position `i` depends only on the value `f i` and on the
  counts `cnt f w = #{k | f k = w}`: three other positions exist iff some values `x, y, z` with
  `x + y + z ≡ f i (mod 7)` fit into the counts together with `f i` (`E_iff`). In explicit form
  this is membership of a threshold vector in the table `tab` (`Qg_iff`), so
  `Good f ↔ Monotone f ∧ P' (cnt f)` (`good_iff`).
* A nondecreasing arrangement is determined by its counts, so the good arrangements of length `N`
  are in bijection with the count vectors `c : Fin 7 → ℕ` of sum `N` that satisfy `P'`
  (`card_good`). There are `C(N + 6, 6)` count vectors in all (`card_anti`).
* `P'` only sees each count capped at 4. The bad vectors are sorted by their capped pattern
  (`bad_card`); a bad pattern has at most three entries equal to 4 (`bad_facts`, a finite check),
  and then the number of vectors of sum `N` with that pattern is explicit (`fibK`). Summing up
  gives twice the number of bad vectors as `0 N^2 + 462 N + 3394 - 0 N - 4524` for `N ≥ 7`
  (`bd_eq`), hence the closed form `a_closedZ` for `n ≥ 4`; the earlier values are computed
  directly.
* The recurrence and the generating function follow by comparing coefficients.

Controls proved from the definition: `a(1) = 1`, `a(2) = 1`, `a(3) = 136`, `a(4) = 664`, `a(5) = 1720`, `a(6) = 3491`, `a(7) = 6263`, `a(8) = 10400`, `a(9) = 16357`, `a(10) = 24694`.
-/

namespace OMA.Helpers

open OMA.S_oeis_a183901 Finset

/-- Indicator of `v = w`. -/
def ind (v w : Fin 7) : ℕ := if v = w then 1 else 0

/-- The number of positions holding `w`. -/
def cnt {N : ℕ} (f : Fin N → Fin 7) (w : Fin 7) : ℕ := #{k | f k = w}

/-- The existential of the definition, at the position `i`. -/
def E {N : ℕ} (x : Fin N → Fin 7) (i : Fin N) : Prop :=
  ∃ j₁ j₂ j₃ : Fin N, j₁ ≠ i ∧ j₂ ≠ i ∧ j₃ ≠ i ∧ j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ ∧
    ((x j₁ : ℕ) + (x j₂ : ℕ) + (x j₃ : ℕ)) % 7 = (x i : ℕ)

theorem good_iff_E {N : ℕ} (x : Fin N → Fin 7) : Good x ↔ Monotone x ∧ ∀ i, E x i := Iff.rfl

theorem finC : ∀ v : Fin 7, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by decide

/-- Four distinct positions: the values there are counted with multiplicity. -/
theorem cnt_ge {N : ℕ} (f : Fin N → Fin 7) (i j₁ j₂ j₃ : Fin N) (h1 : j₁ ≠ i) (h2 : j₂ ≠ i)
    (h3 : j₃ ≠ i) (h12 : j₁ ≠ j₂) (h13 : j₁ ≠ j₃) (h23 : j₂ ≠ j₃) (w : Fin 7) :
    ind (f i) w + ind (f j₁) w + ind (f j₂) w + ind (f j₃) w ≤ #{k | f k = w} := by
  have hsub : ({i, j₁, j₂, j₃} : Finset (Fin N)).filter (fun k => f k = w) ⊆
      univ.filter (fun k => f k = w) := filter_subset_filter _ (subset_univ _)
  refine le_trans (le_of_eq ?_) (card_le_card hsub)
  rw [card_filter, sum_insert, sum_insert, sum_insert, sum_singleton]
  · simp only [ind, add_assoc]
  · simpa using h23
  · simp [h12, h13]
  · simp [h1.symm, h2.symm, h3.symm]

/-- Erasing a position from a set of positions holding `w` loses at most one element, and only
when that position holds `w`. -/
theorem card_erase_ge {N : ℕ} (f : Fin N → Fin 7) (w : Fin 7) (s : Finset (Fin N))
    (hs : ∀ k ∈ s, f k = w) (a : Fin N) : #s ≤ #(s.erase a) + ind (f a) w := by
  by_cases h : a ∈ s
  · rw [card_erase_of_mem h, ind, if_pos (hs a h)]
    have := card_pos.2 ⟨a, h⟩
    omega
  · rw [erase_eq_of_notMem h]
    omega

/-- Picking three other positions holding `x, y, z`, when the counts allow it. -/
theorem pick {N : ℕ} (f : Fin N → Fin 7) (i : Fin N) (x y z : Fin 7)
    (hs : ((x : ℕ) + (y : ℕ) + (z : ℕ)) % 7 = (f i : ℕ))
    (hx : 1 + ind (f i) x ≤ #{k | f k = x})
    (hy : 1 + ind (f i) y + ind x y ≤ #{k | f k = y})
    (hz : 1 + ind (f i) z + ind x z + ind y z ≤ #{k | f k = z}) : E f i := by
  have hX := card_erase_ge f x (univ.filter (fun k => f k = x)) (by simp) i
  obtain ⟨j₁, hj₁⟩ := card_pos.1 (show 0 < #((univ.filter (fun k => f k = x)).erase i) by omega)
  rw [mem_erase, mem_filter] at hj₁
  obtain ⟨h1, -, hf1⟩ := hj₁
  have hY1 := card_erase_ge f y (univ.filter (fun k => f k = y)) (by simp) i
  have hY2 := card_erase_ge f y ((univ.filter (fun k => f k = y)).erase i)
    (fun k hk => by simp only [mem_erase, mem_filter] at hk; exact hk.2.2) j₁
  rw [hf1] at hY2
  obtain ⟨j₂, hj₂⟩ := card_pos.1
    (show 0 < #(((univ.filter (fun k => f k = y)).erase i).erase j₁) by omega)
  rw [mem_erase, mem_erase, mem_filter] at hj₂
  obtain ⟨h12, h2, -, hf2⟩ := hj₂
  have hZ1 := card_erase_ge f z (univ.filter (fun k => f k = z)) (by simp) i
  have hZ2 := card_erase_ge f z ((univ.filter (fun k => f k = z)).erase i)
    (fun k hk => by simp only [mem_erase, mem_filter] at hk; exact hk.2.2) j₁
  have hZ3 := card_erase_ge f z (((univ.filter (fun k => f k = z)).erase i).erase j₁)
    (fun k hk => by simp only [mem_erase, mem_filter] at hk; exact hk.2.2.2) j₂
  rw [hf1] at hZ2
  rw [hf2] at hZ3
  obtain ⟨j₃, hj₃⟩ := card_pos.1
    (show 0 < #((((univ.filter (fun k => f k = z)).erase i).erase j₁).erase j₂) by omega)
  rw [mem_erase, mem_erase, mem_erase, mem_filter] at hj₃
  obtain ⟨h23, h13, h3, -, hf3⟩ := hj₃
  refine ⟨j₁, j₂, j₃, h1, h2, h3, fun h => h12 h.symm, fun h => h13 h.symm,
    fun h => h23 h.symm, ?_⟩
  rw [hf1, hf2, hf3]
  exact hs

/-- The condition at a position holding `v`, in terms of the count function: three values with the
right sum that fit into the counts together with `v`. -/
def Qg (v : Fin 7) (c : Fin 7 → ℕ) : Prop :=
  ∃ x y z : Fin 7, ((x : ℕ) + (y : ℕ) + (z : ℕ)) % 7 = (v : ℕ) ∧
    ∀ w : Fin 7, ind v w + ind x w + ind y w + ind z w ≤ c w

/-- The existential at `i` holds iff the counts satisfy the condition for `f i`. -/
theorem E_iff {N : ℕ} (f : Fin N → Fin 7) (i : Fin N) : E f i ↔ Qg (f i) (cnt f) := by
  constructor
  · rintro ⟨j₁, j₂, j₃, h1, h2, h3, h12, h13, h23, hs⟩
    exact ⟨f j₁, f j₂, f j₃, hs, fun w => cnt_ge f i j₁ j₂ j₃ h1 h2 h3 h12 h13 h23 w⟩
  · rintro ⟨x, y, z, hs, hw⟩
    have hx := hw x
    have hy := hw y
    have hz := hw z
    have e1 : ind x x = 1 := if_pos rfl
    have e2 : ind y y = 1 := if_pos rfl
    have e3 : ind z z = 1 := if_pos rfl
    unfold cnt at hx hy hz
    exact pick f i x y z hs (by omega) (by omega) (by omega)

theorem all_iff {N : ℕ} (f : Fin N → Fin 7) :
    (∀ i, Qg (f i) (cnt f)) ↔ ∀ v : Fin 7, 1 ≤ cnt f v → Qg v (cnt f) := by
  constructor
  · intro h v hv
    unfold cnt at hv
    obtain ⟨k, hk⟩ := card_pos.1 (show 0 < #{k | f k = v} by omega)
    rw [mem_filter] at hk
    have := h k
    rw [hk.2] at this
    exact this
  · intro h i
    have h1 : 0 < #{k | f k = f i} := card_pos.2 ⟨i, by rw [mem_filter]; exact ⟨mem_univ _, rfl⟩⟩
    have h2 : 1 ≤ cnt f (f i) := by
      unfold cnt
      omega
    exact h (f i) h2

/-- For the value `v`: the count vectors of the multisets `{v, x, y, z}` with `x + y + z ≡ v`
modulo 7. -/
def tab : ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
  | 0 => [(4, 0, 0, 0, 0, 0, 0), (2, 1, 0, 0, 0, 0, 1), (2, 0, 1, 0, 0, 1, 0),
      (2, 0, 0, 1, 1, 0, 0), (1, 2, 0, 0, 0, 1, 0), (1, 1, 1, 0, 1, 0, 0),
      (1, 1, 0, 2, 0, 0, 0), (1, 0, 2, 1, 0, 0, 0), (1, 0, 1, 0, 0, 0, 2),
      (1, 0, 0, 1, 0, 1, 1), (1, 0, 0, 0, 2, 0, 1), (1, 0, 0, 0, 1, 2, 0)]
  | 1 => [(2, 2, 0, 0, 0, 0, 0), (1, 1, 1, 0, 0, 0, 1), (1, 1, 0, 1, 0, 1, 0),
      (1, 1, 0, 0, 2, 0, 0), (0, 3, 0, 0, 0, 0, 1), (0, 2, 1, 0, 0, 1, 0),
      (0, 2, 0, 1, 1, 0, 0), (0, 1, 2, 0, 1, 0, 0), (0, 1, 1, 2, 0, 0, 0),
      (0, 1, 0, 1, 0, 0, 2), (0, 1, 0, 0, 1, 1, 1), (0, 1, 0, 0, 0, 3, 0)]
  | 2 => [(2, 0, 2, 0, 0, 0, 0), (1, 2, 1, 0, 0, 0, 0), (1, 0, 1, 1, 0, 0, 1),
      (1, 0, 1, 0, 1, 1, 0), (0, 1, 2, 0, 0, 0, 1), (0, 1, 1, 1, 0, 1, 0),
      (0, 1, 1, 0, 2, 0, 0), (0, 0, 3, 0, 0, 1, 0), (0, 0, 2, 1, 1, 0, 0),
      (0, 0, 1, 3, 0, 0, 0), (0, 0, 1, 0, 1, 0, 2), (0, 0, 1, 0, 0, 2, 1)]
  | 3 => [(2, 0, 0, 2, 0, 0, 0), (1, 1, 1, 1, 0, 0, 0), (1, 0, 0, 1, 1, 0, 1),
      (1, 0, 0, 1, 0, 2, 0), (0, 3, 0, 1, 0, 0, 0), (0, 1, 0, 2, 0, 0, 1),
      (0, 1, 0, 1, 1, 1, 0), (0, 0, 2, 1, 0, 0, 1), (0, 0, 1, 2, 0, 1, 0),
      (0, 0, 1, 1, 2, 0, 0), (0, 0, 0, 3, 1, 0, 0), (0, 0, 0, 1, 0, 1, 2)]
  | 4 => [(2, 0, 0, 0, 2, 0, 0), (1, 1, 0, 1, 1, 0, 0), (1, 0, 2, 0, 1, 0, 0),
      (1, 0, 0, 0, 1, 1, 1), (0, 2, 1, 0, 1, 0, 0), (0, 1, 0, 0, 2, 0, 1),
      (0, 1, 0, 0, 1, 2, 0), (0, 0, 1, 1, 1, 0, 1), (0, 0, 1, 0, 2, 1, 0),
      (0, 0, 0, 2, 1, 1, 0), (0, 0, 0, 1, 3, 0, 0), (0, 0, 0, 0, 1, 0, 3)]
  | 5 => [(2, 0, 0, 0, 0, 2, 0), (1, 1, 0, 0, 1, 1, 0), (1, 0, 1, 1, 0, 1, 0),
      (1, 0, 0, 0, 0, 1, 2), (0, 2, 0, 1, 0, 1, 0), (0, 1, 2, 0, 0, 1, 0),
      (0, 1, 0, 0, 0, 2, 1), (0, 0, 1, 0, 1, 1, 1), (0, 0, 1, 0, 0, 3, 0),
      (0, 0, 0, 2, 0, 1, 1), (0, 0, 0, 1, 1, 2, 0), (0, 0, 0, 0, 3, 1, 0)]
  | _ => [(2, 0, 0, 0, 0, 0, 2), (1, 1, 0, 0, 0, 1, 1), (1, 0, 1, 0, 1, 0, 1),
      (1, 0, 0, 2, 0, 0, 1), (0, 2, 0, 0, 1, 0, 1), (0, 1, 1, 1, 0, 0, 1),
      (0, 1, 0, 0, 0, 0, 3), (0, 0, 3, 0, 0, 0, 1), (0, 0, 1, 0, 0, 1, 2),
      (0, 0, 0, 1, 1, 0, 2), (0, 0, 0, 1, 0, 2, 1), (0, 0, 0, 0, 2, 1, 1)]

/-- The condition at a position holding `v`, in terms of the counts. -/
def Qe (v y0 y1 y2 y3 y4 y5 y6 : ℕ) : Prop :=
  ∃ t ∈ tab v, t.1 ≤ y0 ∧ t.2.1 ≤ y1 ∧ t.2.2.1 ≤ y2 ∧ t.2.2.2.1 ≤ y3 ∧ t.2.2.2.2.1 ≤ y4 ∧ t.2.2.2.2.2.1 ≤ y5 ∧ t.2.2.2.2.2.2 ≤ y6

instance (v y0 y1 y2 y3 y4 y5 y6 : ℕ) : Decidable (Qe v y0 y1 y2 y3 y4 y5 y6) :=
  inferInstanceAs (Decidable (∃ t ∈ tab v, t.1 ≤ y0 ∧ t.2.1 ≤ y1 ∧ t.2.2.1 ≤ y2 ∧ t.2.2.2.1 ≤ y3 ∧ t.2.2.2.2.1 ≤ y4 ∧ t.2.2.2.2.2.1 ≤ y5 ∧ t.2.2.2.2.2.2 ≤ y6))

/-- The whole arrangement is good when the condition holds for every value that occurs. -/
def P (y0 y1 y2 y3 y4 y5 y6 : ℕ) : Prop :=
  (1 ≤ y0 → Qe 0 y0 y1 y2 y3 y4 y5 y6) ∧
    (1 ≤ y1 → Qe 1 y0 y1 y2 y3 y4 y5 y6) ∧
    (1 ≤ y2 → Qe 2 y0 y1 y2 y3 y4 y5 y6) ∧
    (1 ≤ y3 → Qe 3 y0 y1 y2 y3 y4 y5 y6) ∧
    (1 ≤ y4 → Qe 4 y0 y1 y2 y3 y4 y5 y6) ∧
    (1 ≤ y5 → Qe 5 y0 y1 y2 y3 y4 y5 y6) ∧
    (1 ≤ y6 → Qe 6 y0 y1 y2 y3 y4 y5 y6)

instance (y0 y1 y2 y3 y4 y5 y6 : ℕ) : Decidable (P y0 y1 y2 y3 y4 y5 y6) := inferInstanceAs (Decidable (_ ∧ _))

/-- The count vector of the multiset `{v, x, y, z}`. -/
def needT (v x y z : Fin 7) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (ind v 0 + ind x 0 + ind y 0 + ind z 0,
    ind v 1 + ind x 1 + ind y 1 + ind z 1,
    ind v 2 + ind x 2 + ind y 2 + ind z 2,
    ind v 3 + ind x 3 + ind y 3 + ind z 3,
    ind v 4 + ind x 4 + ind y 4 + ind z 4,
    ind v 5 + ind x 5 + ind y 5 + ind z 5,
    ind v 6 + ind x 6 + ind y 6 + ind z 6)

theorem key_fin : ∀ v x y z : Fin 7, ((x : ℕ) + (y : ℕ) + (z : ℕ)) % 7 = (v : ℕ) →
    needT v x y z ∈ tab (v : ℕ) := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem tab_sound : ∀ v : Fin 7, ∀ t ∈ tab (v : ℕ), ∃ x y z : Fin 7,
    ((x : ℕ) + (y : ℕ) + (z : ℕ)) % 7 = (v : ℕ) ∧ needT v x y z = t := by
  decide +kernel

theorem Qg_iff (v : Fin 7) (c : Fin 7 → ℕ) :
    Qg v c ↔ Qe (v : ℕ) (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) := by
  constructor
  · rintro ⟨x, y, z, hs, hw⟩
    exact ⟨needT v x y z, key_fin v x y z hs, hw 0, hw 1, hw 2, hw 3, hw 4, hw 5, hw 6⟩
  · rintro ⟨t, ht, h0, h1, h2, h3, h4, h5, h6⟩
    obtain ⟨x, y, z, hs, rfl⟩ := tab_sound v t ht
    refine ⟨x, y, z, hs, fun w => ?_⟩
    rcases finC w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h0, h1, h2, h3, h4, h5, h6]

/-- `P` for a count function. -/
def P' (c : Fin 7 → ℕ) : Prop := P (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6)

instance (c : Fin 7 → ℕ) : Decidable (P' c) := inferInstanceAs (Decidable (P _ _ _ _ _ _ _))

theorem P'_iff (c : Fin 7 → ℕ) : (∀ v : Fin 7, 1 ≤ c v → Qg v c) ↔ P' c := by
  unfold P' P
  constructor
  · intro h
    exact ⟨fun h0 => (Qg_iff 0 c).1 (h 0 h0), fun h1 => (Qg_iff 1 c).1 (h 1 h1), fun h2 => (Qg_iff 2 c).1 (h 2 h2), fun h3 => (Qg_iff 3 c).1 (h 3 h3), fun h4 => (Qg_iff 4 c).1 (h 4 h4), fun h5 => (Qg_iff 5 c).1 (h 5 h5), fun h6 => (Qg_iff 6 c).1 (h 6 h6)⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6⟩ v hv
    rw [Qg_iff]
    rcases finC v with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h0 hv, h1 hv, h2 hv, h3 hv, h4 hv, h5 hv, h6 hv]

/-- Whether an arrangement is good depends only on monotonicity and on the counts. -/
theorem good_iff {N : ℕ} (f : Fin N → Fin 7) : Good f ↔ Monotone f ∧ P' (cnt f) := by
  rw [good_iff_E]
  exact and_congr Iff.rfl
    ((forall_congr' fun i => E_iff f i).trans ((all_iff f).trans (P'_iff (cnt f))))

theorem fin_le0 : ∀ v : Fin 7, v ≤ 0 ↔ v = 0 := by decide
theorem fin_le1 : ∀ v : Fin 7, v ≤ 1 ↔ v ≤ 0 ∨ v = 1 := by decide
theorem fin_le2 : ∀ v : Fin 7, v ≤ 2 ↔ v ≤ 1 ∨ v = 2 := by decide
theorem fin_le3 : ∀ v : Fin 7, v ≤ 3 ↔ v ≤ 2 ∨ v = 3 := by decide
theorem fin_le4 : ∀ v : Fin 7, v ≤ 4 ↔ v ≤ 3 ∨ v = 4 := by decide
theorem fin_le5 : ∀ v : Fin 7, v ≤ 5 ↔ v ≤ 4 ∨ v = 5 := by decide
theorem fin_not_le : ∀ v : Fin 7, v = 6 ↔ ¬ v ≤ 5 := by decide
theorem fin_ite : ∀ v : Fin 7,
    (if v ≤ 0 then 0 else if v ≤ 1 then 1 else if v ≤ 2 then 2 else if v ≤ 3 then 3 else if v ≤ 4 then 4 else if v ≤ 5 then 5 else 6) = v := by
  decide

theorem card_le_step {N : ℕ} (f : Fin N → Fin 7) (u v : Fin 7)
    (h : ∀ x : Fin 7, x ≤ v ↔ x ≤ u ∨ x = v) (hn : ¬ v ≤ u) :
    #{k | f k ≤ v} = #{k | f k ≤ u} + #{k | f k = v} := by
  rw [filter_congr (fun k _ => h (f k)), filter_or, card_union_of_disjoint]
  rw [disjoint_filter]
  intro k _ h1 h2
  rw [h2] at h1
  exact hn h1

/-- The cumulative counts in terms of the counts. -/
theorem cum {N : ℕ} (f : Fin N → Fin 7) :
    #{k | f k ≤ 0} = cnt f 0 ∧
      #{k | f k ≤ 1} = cnt f 0 + cnt f 1 ∧
      #{k | f k ≤ 2} = cnt f 0 + cnt f 1 + cnt f 2 ∧
      #{k | f k ≤ 3} = cnt f 0 + cnt f 1 + cnt f 2 + cnt f 3 ∧
      #{k | f k ≤ 4} = cnt f 0 + cnt f 1 + cnt f 2 + cnt f 3 + cnt f 4 ∧
      #{k | f k ≤ 5} = cnt f 0 + cnt f 1 + cnt f 2 + cnt f 3 + cnt f 4 + cnt f 5 ∧
      cnt f 0 + cnt f 1 + cnt f 2 + cnt f 3 + cnt f 4 + cnt f 5 + cnt f 6 = N := by
  have h0 : #{k | f k ≤ 0} = #{k | f k = 0} := by rw [filter_congr (fun k _ => fin_le0 (f k))]
  have h1 := card_le_step f 0 1 fin_le1 (by decide)
  have h2 := card_le_step f 1 2 fin_le2 (by decide)
  have h3 := card_le_step f 2 3 fin_le3 (by decide)
  have h4 := card_le_step f 3 4 fin_le4 (by decide)
  have h5 := card_le_step f 4 5 fin_le5 (by decide)
  have hlast : #{k | f k ≤ 5} + #{k | f k = 6} = N := by
    rw [filter_congr (fun k _ => fin_not_le (f k)), card_filter_add_card_filter_not, card_univ,
      Fintype.card_fin]
  unfold cnt
  omega

/-- The arrangement with `c 0` zeros, then `c 1` ones, and so on. -/
def g (N : ℕ) (c : Fin 7 → ℕ) : Fin N → Fin 7 := fun k =>
  if (k : ℕ) < c 0 then 0
  else if (k : ℕ) < c 0 + c 1 then 1
  else if (k : ℕ) < c 0 + c 1 + c 2 then 2
  else if (k : ℕ) < c 0 + c 1 + c 2 + c 3 then 3
  else if (k : ℕ) < c 0 + c 1 + c 2 + c 3 + c 4 then 4
  else if (k : ℕ) < c 0 + c 1 + c 2 + c 3 + c 4 + c 5 then 5
  else 6

theorem g_le (N : ℕ) (c : Fin 7 → ℕ) (k : Fin N) :
    (g N c k ≤ 0 ↔ (k : ℕ) < c 0) ∧
      (g N c k ≤ 1 ↔ (k : ℕ) < c 0 + c 1) ∧
      (g N c k ≤ 2 ↔ (k : ℕ) < c 0 + c 1 + c 2) ∧
      (g N c k ≤ 3 ↔ (k : ℕ) < c 0 + c 1 + c 2 + c 3) ∧
      (g N c k ≤ 4 ↔ (k : ℕ) < c 0 + c 1 + c 2 + c 3 + c 4) ∧
      (g N c k ≤ 5 ↔ (k : ℕ) < c 0 + c 1 + c 2 + c 3 + c 4 + c 5) := by
  unfold g
  split_ifs
  all_goals
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
    all_goals omega

theorem g_mono (N : ℕ) (c : Fin 7 → ℕ) : Monotone (g N c) := by
  intro k l hkl
  have hkl' : (k : ℕ) ≤ l := hkl
  unfold g
  split_ifs <;> first | decide | (exfalso; omega)

theorem card_g {N : ℕ} (c : Fin 7 → ℕ) (hc : c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 = N) :
    #{k | g N c k ≤ 0} = c 0 ∧
      #{k | g N c k ≤ 1} = c 0 + c 1 ∧
      #{k | g N c k ≤ 2} = c 0 + c 1 + c 2 ∧
      #{k | g N c k ≤ 3} = c 0 + c 1 + c 2 + c 3 ∧
      #{k | g N c k ≤ 4} = c 0 + c 1 + c 2 + c 3 + c 4 ∧
      #{k | g N c k ≤ 5} = c 0 + c 1 + c 2 + c 3 + c 4 + c 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [filter_congr (fun k _ => (g_le N c k).1), Fin.card_filter_val_lt]
    omega
  · rw [filter_congr (fun k _ => (g_le N c k).2.1), Fin.card_filter_val_lt]
    omega
  · rw [filter_congr (fun k _ => (g_le N c k).2.2.1), Fin.card_filter_val_lt]
    omega
  · rw [filter_congr (fun k _ => (g_le N c k).2.2.2.1), Fin.card_filter_val_lt]
    omega
  · rw [filter_congr (fun k _ => (g_le N c k).2.2.2.2.1), Fin.card_filter_val_lt]
    omega
  · rw [filter_congr (fun k _ => (g_le N c k).2.2.2.2.2), Fin.card_filter_val_lt]
    omega

theorem cnt_g {N : ℕ} (c : Fin 7 → ℕ) (hc : c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 = N) :
    cnt (g N c) = c := by
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := card_g c hc
  obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := cum (g N c)
  funext w
  rcases finC w with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem g_inv {N : ℕ} (f : Fin N → Fin 7) (hf : Monotone f) : g N (cnt f) = f := by
  obtain ⟨b0, b1, b2, b3, b4, b5, -⟩ := cum f
  funext k
  have h0 := Tuple.lt_card_le_iff_apply_le_of_monotone (j := k) (a := (0 : Fin 7)) hf
  have h1 := Tuple.lt_card_le_iff_apply_le_of_monotone (j := k) (a := (1 : Fin 7)) hf
  have h2 := Tuple.lt_card_le_iff_apply_le_of_monotone (j := k) (a := (2 : Fin 7)) hf
  have h3 := Tuple.lt_card_le_iff_apply_le_of_monotone (j := k) (a := (3 : Fin 7)) hf
  have h4 := Tuple.lt_card_le_iff_apply_le_of_monotone (j := k) (a := (4 : Fin 7)) hf
  have h5 := Tuple.lt_card_le_iff_apply_le_of_monotone (j := k) (a := (5 : Fin 7)) hf
  unfold g
  rw [← b5, ← b4, ← b3, ← b2, ← b1, ← b0]
  simp only [h0, h1, h2, h3, h4, h5]
  exact fin_ite (f k)

/-- The count vectors of the good arrangements of length `N`. -/
def T (N : ℕ) : Finset (Fin 7 → ℕ) := (Finset.Nat.antidiagonalTuple 7 N).filter (fun c => P' c)

/-- The count vectors of sum `N` that fail the condition. -/
def Bd (N : ℕ) : Finset (Fin 7 → ℕ) :=
  (Finset.Nat.antidiagonalTuple 7 N).filter (fun c => ¬ P' c)

theorem mem_T (N : ℕ) (c : Fin 7 → ℕ) :
    c ∈ T N ↔ c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 = N ∧ P' c := by
  rw [T, mem_filter, Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_seven]

theorem card_good (N : ℕ) [DecidablePred (fun f : Fin N → Fin 7 => Good f)] :
    #(univ.filter (fun f : Fin N → Fin 7 => Good f)) = #(T N) := by
  apply card_nbij' (cnt (N := N)) (g N)
  · intro f hf
    rw [mem_coe, mem_filter] at hf
    obtain ⟨-, hP⟩ := (good_iff f).1 hf.2
    obtain ⟨-, -, -, -, -, -, blast⟩ := cum f
    rw [mem_coe, mem_T]
    exact ⟨blast, hP⟩
  · intro c hc
    rw [mem_coe, mem_T] at hc
    rw [mem_coe, mem_filter]
    refine ⟨mem_univ _, (good_iff _).2 ⟨g_mono N c, ?_⟩⟩
    rw [cnt_g c hc.1]
    exact hc.2
  · intro f hf
    rw [mem_coe, mem_filter] at hf
    exact g_inv f ((good_iff f).1 hf.2).1
  · intro c hc
    rw [mem_coe, mem_T] at hc
    exact cnt_g c hc.1

theorem a_eq (n : ℕ) : a n = #(T (n + 3)) := by
  classical
  rw [a, Nat.card_eq_fintype_card, Fintype.card_subtype, card_good]

/-- Stars and bars: the number of count vectors of sum `N`. -/
theorem card_anti (N : ℕ) : #(Finset.Nat.antidiagonalTuple 7 N) = (N + 6).choose 6 := by
  rw [← Finset.piAntidiag_univ_fin_eq_antidiagonalTuple N 7, ← Finset.map_sym_eq_piAntidiag,
    card_map, sym_univ, card_univ, Sym.card_sym_eq_choose, Fintype.card_fin]
  have e : 7 + N - 1 = N + 6 := by omega
  rw [e]
  exact Nat.choose_symm_add

theorem T_add_Bd (N : ℕ) : #(T N) + #(Bd N) = (N + 6).choose 6 := by
  have h := card_filter_add_card_filter_not (s := Finset.Nat.antidiagonalTuple 7 N)
    (fun c : Fin 7 → ℕ => P' c)
  rw [card_anti] at h
  exact h

theorem choose2 (N : ℕ) : 2 * (N + 2).choose 2 = (N + 1) * (N + 2) := by
  induction N with
  | zero => decide
  | succ N ih =>
    have h : (N + 3).choose 2 = (N + 2).choose 1 + (N + 2).choose 2 :=
      Nat.choose_succ_succ' (N + 2) 1
    have h1 : (N + 2).choose 1 = N + 2 := by simp
    show 2 * (N + 3).choose 2 = (N + 2) * (N + 3)
    rw [h, h1]
    linarith

theorem choose3 (N : ℕ) : 6 * (N + 3).choose 3 = (N + 1) * (N + 2) * (N + 3) := by
  induction N with
  | zero => decide
  | succ N ih =>
    have h : (N + 4).choose 3 = (N + 3).choose 2 + (N + 3).choose 3 :=
      Nat.choose_succ_succ' (N + 3) 2
    have h1 : 2 * (N + 3).choose 2 = (N + 2) * (N + 3) := choose2 (N + 1)
    show 6 * (N + 4).choose 3 = (N + 2) * (N + 3) * (N + 4)
    rw [h]
    linarith

theorem choose4 (N : ℕ) : 24 * (N + 4).choose 4 = (N + 1) * (N + 2) * (N + 3) * (N + 4) := by
  induction N with
  | zero => decide
  | succ N ih =>
    have h : (N + 5).choose 4 = (N + 4).choose 3 + (N + 4).choose 4 :=
      Nat.choose_succ_succ' (N + 4) 3
    have h1 : 6 * (N + 4).choose 3 = (N + 2) * (N + 3) * (N + 4) := choose3 (N + 1)
    show 24 * (N + 5).choose 4 = (N + 2) * (N + 3) * (N + 4) * (N + 5)
    rw [h]
    linarith

theorem choose5 (N : ℕ) : 120 * (N + 5).choose 5 = (N + 1) * (N + 2) * (N + 3) * (N + 4) * (N + 5) := by
  induction N with
  | zero => decide
  | succ N ih =>
    have h : (N + 6).choose 5 = (N + 5).choose 4 + (N + 5).choose 5 :=
      Nat.choose_succ_succ' (N + 5) 4
    have h1 : 24 * (N + 5).choose 4 = (N + 2) * (N + 3) * (N + 4) * (N + 5) := choose4 (N + 1)
    show 120 * (N + 6).choose 5 = (N + 2) * (N + 3) * (N + 4) * (N + 5) * (N + 6)
    rw [h]
    linarith

theorem choose6 (N : ℕ) : 720 * (N + 6).choose 6 = (N + 1) * (N + 2) * (N + 3) * (N + 4) * (N + 5) * (N + 6) := by
  induction N with
  | zero => decide
  | succ N ih =>
    have h : (N + 7).choose 6 = (N + 6).choose 5 + (N + 6).choose 6 :=
      Nat.choose_succ_succ' (N + 6) 5
    have h1 : 120 * (N + 6).choose 5 = (N + 2) * (N + 3) * (N + 4) * (N + 5) * (N + 6) := choose5 (N + 1)
    show 720 * (N + 7).choose 6 = (N + 2) * (N + 3) * (N + 4) * (N + 5) * (N + 6) * (N + 7)
    rw [h]
    linarith

/-- The count vectors of sum `N` whose counts capped at 4 are `t`. -/
def Fib (t : Fin 7 → ℕ) (N : ℕ) : Finset (Fin 7 → ℕ) :=
  (Finset.Nat.antidiagonalTuple 7 N).filter (fun c => ∀ w, min (c w) 4 = t w)

theorem mem_Fib (t : Fin 7 → ℕ) (N : ℕ) (c : Fin 7 → ℕ) :
    c ∈ Fib t N ↔ ∑ w, c w = N ∧ ∀ w, min (c w) 4 = t w := by
  rw [Fib, mem_filter, Finset.Nat.mem_antidiagonalTuple]

theorem sum1 (c : Fin 7 → ℕ) (i : Fin 7) : ∑ w, c w = c i + ∑ w ∈ univ.erase i, c w :=
  (add_sum_erase univ c (mem_univ i)).symm

theorem sum2 (c : Fin 7 → ℕ) (i j : Fin 7) (hij : i ≠ j) :
    ∑ w, c w = c i + c j + ∑ w ∈ (univ.erase i).erase j, c w := by
  have h1 := add_sum_erase univ c (mem_univ i)
  have h2 := add_sum_erase (univ.erase i) c (mem_erase.2 ⟨hij.symm, mem_univ j⟩)
  omega

theorem sum3 (c : Fin 7 → ℕ) (i j l : Fin 7) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ∑ w, c w = c i + c j + c l + ∑ w ∈ ((univ.erase i).erase j).erase l, c w := by
  have h1 := add_sum_erase univ c (mem_univ i)
  have h2 := add_sum_erase (univ.erase i) c (mem_erase.2 ⟨hij.symm, mem_univ j⟩)
  have h3 := add_sum_erase ((univ.erase i).erase j) c
    (mem_erase.2 ⟨hjl.symm, mem_erase.2 ⟨hil.symm, mem_univ l⟩⟩)
  omega

theorem rest1_congr (c t : Fin 7 → ℕ) (i : Fin 7) (h : ∀ w, w ≠ i → c w = t w) :
    ∑ w ∈ univ.erase i, c w = ∑ w ∈ univ.erase i, t w :=
  sum_congr rfl (fun w hw => h w (mem_erase.1 hw).1)

theorem rest2_congr (c t : Fin 7 → ℕ) (i j : Fin 7) (h : ∀ w, w ≠ i → w ≠ j → c w = t w) :
    ∑ w ∈ (univ.erase i).erase j, c w = ∑ w ∈ (univ.erase i).erase j, t w :=
  sum_congr rfl (fun w hw => h w (mem_erase.1 (mem_erase.1 hw).2).1 (mem_erase.1 hw).1)

theorem rest3_congr (c t : Fin 7 → ℕ) (i j l : Fin 7)
    (h : ∀ w, w ≠ i → w ≠ j → w ≠ l → c w = t w) :
    ∑ w ∈ ((univ.erase i).erase j).erase l, c w = ∑ w ∈ ((univ.erase i).erase j).erase l, t w :=
  sum_congr rfl (fun w hw => h w (mem_erase.1 (mem_erase.1 (mem_erase.1 hw).2).2).1
    (mem_erase.1 (mem_erase.1 hw).2).1 (mem_erase.1 hw).1)

/-- No count reaches 4: the pattern is the vector itself. -/
theorem fib0 (t : Fin 7 → ℕ) (N : ℕ) (h : ∀ w, t w < 4) :
    #(Fib t N) = if ∑ w, t w = N then 1 else 0 := by
  split_ifs with hN
  · rw [card_eq_one]
    refine ⟨t, ?_⟩
    ext c
    rw [mem_Fib, mem_singleton]
    constructor
    · rintro ⟨-, hc⟩
      funext w
      have := hc w
      have := h w
      omega
    · intro hct
      rw [hct]
      exact ⟨hN, fun w => by have := h w; omega⟩
  · unfold Fib
    rw [card_eq_zero, filter_eq_empty_iff]
    intro c hc hcap
    rw [Finset.Nat.mem_antidiagonalTuple] at hc
    apply hN
    rw [← hc]
    exact sum_congr rfl (fun w _ => by have := hcap w; have := h w; omega)

/-- The vector with pattern `t` and sum `N` when only the count at `i` is capped. -/
def cand1 (t : Fin 7 → ℕ) (i : Fin 7) (N : ℕ) : Fin 7 → ℕ :=
  fun w => if w = i then N + 4 - (∑ w, t w) else t w

/-- Exactly one count is capped: it is determined by the sum. -/
theorem fib1 (t : Fin 7 → ℕ) (N : ℕ) (i : Fin 7) (hi : t i = 4) (h : ∀ w, w ≠ i → t w < 4) :
    #(Fib t N) = if ∑ w, t w ≤ N then 1 else 0 := by
  have hst := sum1 t i
  have ci : cand1 t i N i = N + 4 - (∑ w, t w) := by simp [cand1]
  have cn : ∀ w, w ≠ i → cand1 t i N w = t w := fun w hw => by simp [cand1, hw]
  split_ifs with hN
  · rw [card_eq_one]
    refine ⟨cand1 t i N, ?_⟩
    ext c
    rw [mem_Fib, mem_singleton]
    constructor
    · rintro ⟨hs, hc⟩
      have hsc := sum1 c i
      have hr := rest1_congr c t i (fun w hw => by have := hc w; have := h w hw; omega)
      have hci := hc i
      funext w
      by_cases hw : w = i
      · rw [hw, ci]
        omega
      · rw [cn w hw]
        have := hc w
        have := h w hw
        omega
    · intro hcc
      rw [hcc]
      refine ⟨?_, fun w => ?_⟩
      · have e := sum1 (cand1 t i N) i
        have hr := rest1_congr (cand1 t i N) t i cn
        omega
      · by_cases hw : w = i
        · rw [hw, ci]
          omega
        · rw [cn w hw]
          have := h w hw
          omega
  · unfold Fib
    rw [card_eq_zero, filter_eq_empty_iff]
    intro c hc hcap
    rw [Finset.Nat.mem_antidiagonalTuple] at hc
    have hsc := sum1 c i
    have hr := rest1_congr c t i (fun w hw => by have := hcap w; have := h w hw; omega)
    have hci := hcap i
    omega

/-- The vectors with pattern `t` and sum `N` when the counts at `i` and `j` are capped. -/
def cand2 (t : Fin 7 → ℕ) (i j : Fin 7) (N u : ℕ) : Fin 7 → ℕ :=
  fun w => if w = i then 4 + u else if w = j then N + 4 - (∑ w, t w) - u else t w

/-- Exactly two counts are capped: one of them is free. -/
theorem fib2 (t : Fin 7 → ℕ) (N : ℕ) (i j : Fin 7) (hij : i ≠ j) (hi : t i = 4) (hj : t j = 4)
    (h : ∀ w, w ≠ i → w ≠ j → t w < 4) : #(Fib t N) = N + 1 - ∑ w, t w := by
  have hst := sum2 t i j hij
  have ci : ∀ u, cand2 t i j N u i = 4 + u := fun u => by simp [cand2]
  have cj : ∀ u, cand2 t i j N u j = N + 4 - (∑ w, t w) - u := fun u => by
    simp [cand2, hij.symm]
  have cn : ∀ u w, w ≠ i → w ≠ j → cand2 t i j N u w = t w := fun u w h1 h2 => by
    simp [cand2, h1, h2]
  rw [← card_range (N + 1 - ∑ w, t w)]
  apply card_nbij' (fun c => c i - 4) (cand2 t i j N)
  · intro c hc
    rw [mem_coe, mem_Fib] at hc
    obtain ⟨hs, hc⟩ := hc
    have hsc := sum2 c i j hij
    have hr := rest2_congr c t i j (fun w h1 h2 => by have := hc w; have := h w h1 h2; omega)
    have hci := hc i
    have hcj := hc j
    show c i - 4 ∈ range (N + 1 - ∑ w, t w)
    rw [mem_range]
    omega
  · intro u hu
    rw [mem_coe, mem_range] at hu
    rw [mem_coe, mem_Fib]
    refine ⟨?_, fun w => ?_⟩
    · have e := sum2 (cand2 t i j N u) i j hij
      have hr := rest2_congr (cand2 t i j N u) t i j (cn u)
      have e1 := ci u
      have e2 := cj u
      omega
    · by_cases h1 : w = i
      · rw [h1, ci]
        omega
      · by_cases h2 : w = j
        · rw [h2, cj]
          omega
        · rw [cn u w h1 h2]
          have := h w h1 h2
          omega
  · intro c hc
    rw [mem_coe, mem_Fib] at hc
    obtain ⟨hs, hc⟩ := hc
    have hsc := sum2 c i j hij
    have hr := rest2_congr c t i j (fun w h1 h2 => by have := hc w; have := h w h1 h2; omega)
    have hci := hc i
    have hcj := hc j
    show cand2 t i j N (c i - 4) = c
    funext w
    by_cases h1 : w = i
    · rw [h1, ci]
      omega
    · by_cases h2 : w = j
      · rw [h2, cj]
        omega
      · rw [cn _ w h1 h2]
        have := hc w
        have := h w h1 h2
        omega
  · intro u hu
    show cand2 t i j N u i - 4 = u
    rw [ci]
    omega

/-- Pairs `p ≤ q ≤ M`. -/
def V (M : ℕ) : Finset (ℕ × ℕ) := ((range (M + 1)) ×ˢ (range (M + 1))).filter (fun x => x.1 ≤ x.2)

theorem card_V (M : ℕ) : 2 * #(V M) = (M + 1) * (M + 2) := by
  induction M with
  | zero => decide
  | succ M ih =>
    have h : V (M + 1) = V M ∪ (range (M + 2)) ×ˢ {M + 1} := by
      ext ⟨p, q⟩
      simp only [V, mem_filter, mem_product, mem_range, mem_union, mem_singleton]
      omega
    have hd : Disjoint (V M) ((range (M + 2)) ×ˢ {M + 1}) := by
      rw [disjoint_left]
      rintro ⟨p, q⟩ h1 h2
      simp only [V, mem_filter, mem_product, mem_range, mem_singleton] at h1 h2
      omega
    rw [h, card_union_of_disjoint hd, card_product, card_range, card_singleton, mul_add, ih]
    ring

/-- The triangular numbers `(M + 1)(M + 2)/2`. -/
def tri : ℕ → ℕ
  | 0 => 1
  | (M + 1) => tri M + (M + 2)

theorem two_tri (M : ℕ) : 2 * tri M = (M + 1) * (M + 2) := by
  induction M with
  | zero => decide
  | succ M ih =>
    show 2 * (tri M + (M + 2)) = (M + 1 + 1) * (M + 1 + 2)
    linarith

theorem card_V_tri (M : ℕ) : #(V M) = tri M := by
  have h1 := card_V M
  have h2 := two_tri M
  omega

/-- The vectors with pattern `t` and sum `N` when the counts at `i`, `j` and `l` are capped. -/
def cand3 (t : Fin 7 → ℕ) (i j l : Fin 7) (N : ℕ) (x : ℕ × ℕ) : Fin 7 → ℕ :=
  fun w => if w = i then 4 + x.1 else if w = j then 4 + (x.2 - x.1)
    else if w = l then N + 4 - (∑ w, t w) - x.2 else t w

/-- Exactly three counts are capped: two of them are free. -/
theorem fib3 (t : Fin 7 → ℕ) (N : ℕ) (i j l : Fin 7) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hi : t i = 4) (hj : t j = 4) (hl : t l = 4) (h : ∀ w, w ≠ i → w ≠ j → w ≠ l → t w < 4) :
    #(Fib t N) = if ∑ w, t w ≤ N then tri (N - ∑ w, t w) else 0 := by
  have hst := sum3 t i j l hij hil hjl
  split_ifs with hN
  · rw [← card_V_tri]
    have ci : ∀ x, cand3 t i j l N x i = 4 + x.1 := fun x => by simp [cand3]
    have cj : ∀ x, cand3 t i j l N x j = 4 + (x.2 - x.1) := fun x => by simp [cand3, hij.symm]
    have cl : ∀ x, cand3 t i j l N x l = N + 4 - (∑ w, t w) - x.2 := fun x => by
      simp [cand3, hil.symm, hjl.symm]
    have cn : ∀ x w, w ≠ i → w ≠ j → w ≠ l → cand3 t i j l N x w = t w :=
      fun x w h1 h2 h3 => by simp [cand3, h1, h2, h3]
    apply card_nbij' (fun c => (c i - 4, c i - 4 + (c j - 4))) (cand3 t i j l N)
    · intro c hc
      rw [mem_coe, mem_Fib] at hc
      obtain ⟨hs, hc⟩ := hc
      have hsc := sum3 c i j l hij hil hjl
      have hr := rest3_congr c t i j l
        (fun w h1 h2 h3 => by have := hc w; have := h w h1 h2 h3; omega)
      have hci := hc i
      have hcj := hc j
      have hcl := hc l
      show (c i - 4, c i - 4 + (c j - 4)) ∈ V (N - ∑ w, t w)
      simp only [V, mem_filter, mem_product, mem_range]
      omega
    · intro x hx
      have hx' : x ∈ V (N - ∑ w, t w) := hx
      simp only [V, mem_filter, mem_product, mem_range] at hx'
      rw [mem_coe, mem_Fib]
      refine ⟨?_, fun w => ?_⟩
      · have e := sum3 (cand3 t i j l N x) i j l hij hil hjl
        have hr := rest3_congr (cand3 t i j l N x) t i j l (cn x)
        have e1 := ci x
        have e2 := cj x
        have e3 := cl x
        omega
      · by_cases h1 : w = i
        · rw [h1, ci]
          omega
        · by_cases h2 : w = j
          · rw [h2, cj]
            omega
          · by_cases h3 : w = l
            · rw [h3, cl]
              omega
            · rw [cn x w h1 h2 h3]
              have := h w h1 h2 h3
              omega
    · intro c hc
      rw [mem_coe, mem_Fib] at hc
      obtain ⟨hs, hc⟩ := hc
      have hsc := sum3 c i j l hij hil hjl
      have hr := rest3_congr c t i j l
        (fun w h1 h2 h3 => by have := hc w; have := h w h1 h2 h3; omega)
      have hci := hc i
      have hcj := hc j
      have hcl := hc l
      show cand3 t i j l N (c i - 4, c i - 4 + (c j - 4)) = c
      funext w
      by_cases h1 : w = i
      · rw [h1, ci]
        show 4 + (c i - 4) = c i
        omega
      · by_cases h2 : w = j
        · rw [h2, cj]
          show 4 + (c i - 4 + (c j - 4) - (c i - 4)) = c j
          omega
        · by_cases h3 : w = l
          · rw [h3, cl]
            show N + 4 - (∑ w, t w) - (c i - 4 + (c j - 4)) = c l
            omega
          · rw [cn _ w h1 h2 h3]
            have := hc w
            have := h w h1 h2 h3
            omega
    · intro x hx
      have hx' : x ∈ V (N - ∑ w, t w) := hx
      simp only [V, mem_filter, mem_product, mem_range] at hx'
      show (cand3 t i j l N x i - 4, cand3 t i j l N x i - 4 + (cand3 t i j l N x j - 4)) = x
      rw [ci, cj]
      refine Prod.ext ?_ ?_
      · show 4 + x.1 - 4 = x.1
        omega
      · show 4 + x.1 - 4 + (4 + (x.2 - x.1) - 4) = x.2
        omega
  · unfold Fib
    rw [card_eq_zero, filter_eq_empty_iff]
    intro c hc hcap
    rw [Finset.Nat.mem_antidiagonalTuple] at hc
    have hsc := sum3 c i j l hij hil hjl
    have hr := rest3_congr c t i j l
      (fun w h1 h2 h3 => by have := hcap w; have := h w h1 h2 h3; omega)
    have hci := hcap i
    have hcj := hcap j
    have hcl := hcap l
    omega

/-- The number of capped counts of a pattern. -/
def kf (t : Fin 7 → ℕ) : ℕ := #(univ.filter (fun w : Fin 7 => t w = 4))

/-- The number of vectors of sum `N` with pattern `t`, when at most three counts are capped. -/
def Fv (t : Fin 7 → ℕ) (N : ℕ) : ℕ :=
  if kf t = 0 then (if ∑ w, t w = N then 1 else 0)
  else if kf t = 1 then (if ∑ w, t w ≤ N then 1 else 0)
  else if kf t = 2 then N + 1 - ∑ w, t w
  else (if ∑ w, t w ≤ N then tri (N - ∑ w, t w) else 0)

theorem fibK (t : Fin 7 → ℕ) (N : ℕ) (h4 : ∀ w, t w ≤ 4) (hk : kf t ≤ 3) :
    #(Fib t N) = Fv t N := by
  have ne4 : ∀ w, t w ≠ 4 → t w < 4 := fun w hw => by have := h4 w; omega
  unfold Fv
  obtain h | h | h | h : kf t = 0 ∨ kf t = 1 ∨ kf t = 2 ∨ kf t = 3 := by omega
  · rw [if_pos h]
    have h' : #(univ.filter (fun w : Fin 7 => t w = 4)) = 0 := h
    have h0 := filter_eq_empty_iff.1 (card_eq_zero.1 h')
    exact fib0 t N (fun w => ne4 w (h0 (mem_univ w)))
  · rw [if_neg (show ¬ kf t = 0 by omega), if_pos h]
    have h' : #(univ.filter (fun w : Fin 7 => t w = 4)) = 1 := h
    obtain ⟨i, hi⟩ := card_eq_one.1 h'
    have hi' : i ∈ univ.filter (fun w : Fin 7 => t w = 4) := by
      rw [hi]
      exact mem_singleton_self i
    refine fib1 t N i (mem_filter.1 hi').2 (fun w hw => ne4 w (fun hw4 => hw ?_))
    have hm : w ∈ univ.filter (fun w : Fin 7 => t w = 4) := mem_filter.2 ⟨mem_univ w, hw4⟩
    rw [hi, mem_singleton] at hm
    exact hm
  · rw [if_neg (show ¬ kf t = 0 by omega), if_neg (show ¬ kf t = 1 by omega), if_pos h]
    have h' : #(univ.filter (fun w : Fin 7 => t w = 4)) = 2 := h
    obtain ⟨i, j, hij, hB⟩ := card_eq_two.1 h'
    have hi' : i ∈ univ.filter (fun w : Fin 7 => t w = 4) := by
      rw [hB]
      exact mem_insert_self i _
    have hj' : j ∈ univ.filter (fun w : Fin 7 => t w = 4) := by
      rw [hB]
      exact mem_insert_of_mem (mem_singleton_self j)
    refine fib2 t N i j hij (mem_filter.1 hi').2 (mem_filter.1 hj').2
      (fun w h1 h2 => ne4 w (fun hw4 => ?_))
    have hm : w ∈ univ.filter (fun w : Fin 7 => t w = 4) := mem_filter.2 ⟨mem_univ w, hw4⟩
    rw [hB, mem_insert, mem_singleton] at hm
    rcases hm with hm | hm
    · exact h1 hm
    · exact h2 hm
  · rw [if_neg (show ¬ kf t = 0 by omega), if_neg (show ¬ kf t = 1 by omega),
      if_neg (show ¬ kf t = 2 by omega)]
    have h' : #(univ.filter (fun w : Fin 7 => t w = 4)) = 3 := h
    obtain ⟨i, j, l, hij, hil, hjl, hB⟩ := card_eq_three.1 h'
    have hi' : i ∈ univ.filter (fun w : Fin 7 => t w = 4) := by
      rw [hB]
      exact mem_insert_self i _
    have hj' : j ∈ univ.filter (fun w : Fin 7 => t w = 4) := by
      rw [hB]
      exact mem_insert_of_mem (mem_insert_self j _)
    have hl' : l ∈ univ.filter (fun w : Fin 7 => t w = 4) := by
      rw [hB]
      exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self l))
    refine fib3 t N i j l hij hil hjl (mem_filter.1 hi').2 (mem_filter.1 hj').2
      (mem_filter.1 hl').2 (fun w h1 h2 h3 => ne4 w (fun hw4 => ?_))
    have hm : w ∈ univ.filter (fun w : Fin 7 => t w = 4) := mem_filter.2 ⟨mem_univ w, hw4⟩
    rw [hB, mem_insert, mem_insert, mem_singleton] at hm
    rcases hm with hm | hm | hm
    · exact h1 hm
    · exact h2 hm
    · exact h3 hm

/-- The pattern of a count vector: every count capped at 4. -/
def capT (c : Fin 7 → ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (min (c 0) 4, min (c 1) 4, min (c 2) 4, min (c 3) 4, min (c 4) 4, min (c 5) 4, min (c 6) 4)

/-- All patterns of the last counts. -/
def R' : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := range 5 ×ˢ range 5 ×ˢ range 5 ×ˢ range 5 ×ˢ range 5 ×ˢ range 5

/-- All patterns. -/
def R : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := range 5 ×ˢ R'

/-- A pattern as a function. -/
def vec (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Fin 7 → ℕ := fun w =>
  if w = 0 then x.1 else if w = 1 then x.2.1 else if w = 2 then x.2.2.1 else if w = 3 then x.2.2.2.1 else if w = 4 then x.2.2.2.2.1 else if w = 5 then x.2.2.2.2.2.1
  else x.2.2.2.2.2.2

/-- `P` for a pattern. -/
def Pt (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Prop := P x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2

instance (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Decidable (Pt x) := inferInstanceAs (Decidable (P _ _ _ _ _ _ _))

/-- The number of capped counts of a pattern. -/
def kT (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  (if x.1 = 4 then 1 else 0) +
    (if x.2.1 = 4 then 1 else 0) +
    (if x.2.2.1 = 4 then 1 else 0) +
    (if x.2.2.2.1 = 4 then 1 else 0) +
    (if x.2.2.2.2.1 = 4 then 1 else 0) +
    (if x.2.2.2.2.2.1 = 4 then 1 else 0) +
    (if x.2.2.2.2.2.2 = 4 then 1 else 0)

/-- The sum of a pattern. -/
def sT (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ := x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.1 + x.2.2.2.2.2.1 + x.2.2.2.2.2.2

/-- The number of vectors of sum `N` with the pattern `x`. -/
def FT (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (N : ℕ) : ℕ :=
  if kT x = 0 then (if sT x = N then 1 else 0)
  else if kT x = 1 then (if sT x ≤ N then 1 else 0)
  else if kT x = 2 then N + 1 - sT x
  else (if sT x ≤ N then tri (N - sT x) else 0)

theorem kf_vec (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : kf (vec x) = kT x := by
  unfold kf kT
  rw [card_filter, Fin.sum_univ_seven]
  rfl

theorem sum_vec (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ∑ w, vec x w = sT x := by
  rw [Fin.sum_univ_seven]
  rfl

theorem Fv_vec (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (N : ℕ) : Fv (vec x) N = FT x N := by
  unfold Fv FT
  rw [kf_vec, sum_vec]

theorem vec_le (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (hx : x ∈ R) (w : Fin 7) : vec x w ≤ 4 := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6⟩ := x
  simp only [R, R', mem_product, mem_range] at hx
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hx
  rcases finC w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · show x0 ≤ 4
    omega
  · show x1 ≤ 4
    omega
  · show x2 ≤ 4
    omega
  · show x3 ≤ 4
    omega
  · show x4 ≤ 4
    omega
  · show x5 ≤ 4
    omega
  · show x6 ≤ 4
    omega

theorem capT_eq_iff (c : Fin 7 → ℕ) (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :
    capT c = x ↔ ∀ w, min (c w) 4 = vec x w := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6⟩ := x
  constructor
  · intro h
    simp only [capT, Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
    intro w
    rcases finC w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h0, h1, h2, h3, h4, h5, h6]
  · intro h
    simp only [capT, Prod.mk.injEq]
    exact ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6⟩

theorem tab_le : ∀ v < 7, ∀ t ∈ tab v,
    t.1 ≤ 4 ∧ t.2.1 ≤ 4 ∧ t.2.2.1 ≤ 4 ∧ t.2.2.2.1 ≤ 4 ∧ t.2.2.2.2.1 ≤ 4 ∧ t.2.2.2.2.2.1 ≤ 4 ∧ t.2.2.2.2.2.2 ≤ 4 := by
  decide +kernel

theorem Qe_cap (v : ℕ) (hv : v < 7) (y0 y1 y2 y3 y4 y5 y6 : ℕ) :
    Qe v (min y0 4) (min y1 4) (min y2 4) (min y3 4) (min y4 4) (min y5 4) (min y6 4) ↔ Qe v y0 y1 y2 y3 y4 y5 y6 := by
  constructor
  · rintro ⟨t, ht, h0, h1, h2, h3, h4, h5, h6⟩
    exact ⟨t, ht, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨t, ht, h0, h1, h2, h3, h4, h5, h6⟩
    obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := tab_le v hv t ht
    exact ⟨t, ht, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- The condition only sees the counts capped at 4. -/
theorem P_cap (y0 y1 y2 y3 y4 y5 y6 : ℕ) :
    P (min y0 4) (min y1 4) (min y2 4) (min y3 4) (min y4 4) (min y5 4) (min y6 4) ↔ P y0 y1 y2 y3 y4 y5 y6 := by
  have e1 : ∀ x : ℕ, 1 ≤ min x 4 ↔ 1 ≤ x := fun x => by omega
  unfold P
  rw [Qe_cap 0 (by norm_num), Qe_cap 1 (by norm_num), Qe_cap 2 (by norm_num), Qe_cap 3 (by norm_num), Qe_cap 4 (by norm_num), Qe_cap 5 (by norm_num), Qe_cap 6 (by norm_num),
    e1 y0, e1 y1, e1 y2, e1 y3, e1 y4, e1 y5, e1 y6]

/-- Coefficient of `N * N` in twice the number of vectors with a bad pattern, for large `N`. -/
def q2 (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ := if kT x = 3 then 1 else 0

/-- Coefficient of `N`. -/
def q1 (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ := if kT x = 2 then 2 else 0

/-- Constant term. -/
def q0 (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  if kT x = 1 then 2 else if kT x = 2 then 2 else if kT x = 3 then (sT x - 1) * (sT x - 2) else 0

/-- Coefficient of `N` in what is subtracted. -/
def r1 (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ := if kT x = 3 then 2 * sT x - 3 else 0

/-- Constant term of what is subtracted. -/
def r0 (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ := if kT x = 2 then 2 * sT x else 0

/-- What a bad pattern satisfies: at most three capped counts, and a small sum. -/
def BF (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  ¬ Pt x → kT x ≤ 3 ∧ 4 * kT x ≤ sT x ∧ sT x ≤ 11 ∧ (1 ≤ kT x ∨ sT x < 11)

instance (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Decidable (BF x) :=
  inferInstanceAs (Decidable (¬ Pt x → kT x ≤ 3 ∧ 4 * kT x ≤ sT x ∧ sT x ≤ 11 ∧
    (1 ≤ kT x ∨ sT x < 11)))

/-- A sum over `0..n-1` by structural recursion, cheap for the kernel. -/
def sumTo : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | (n + 1), f => sumTo n f + f n

theorem sum_range_eq (n : ℕ) (f : ℕ → ℕ) : ∑ k ∈ range n, f k = sumTo n f := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    rw [sum_range_succ, ih]
    rfl

/-- The sum over all patterns of the last counts, as nested structural sums. -/
def nsum' (G : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ) : ℕ :=
  sumTo 5 (fun x1 => sumTo 5 (fun x2 => sumTo 5 (fun x3 => sumTo 5 (fun x4 => sumTo 5 (fun x5 => sumTo 5 (fun x6 => G (x1, x2, x3, x4, x5, x6)))))))

theorem sumR' (G : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ) : ∑ y ∈ R', G y = nsum' G := by
  unfold R' nsum'
  simp only [sum_product, sum_range_eq]

/-- The sum over all patterns, cut by the first count. -/
theorem sumR (F : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ) : ∑ x ∈ R, F x = nsum' (fun y => F (0, y)) + nsum' (fun y => F (1, y)) + nsum' (fun y => F (2, y)) + nsum' (fun y => F (3, y)) + nsum' (fun y => F (4, y)) := by
  unfold R
  rw [sum_product]
  simp only [sumR']
  simp only [sum_range_succ, sum_range_zero, zero_add]

/-- The sum over the patterns of all counts but the first two, as nested structural sums. -/
def nsum'' (H : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ) : ℕ :=
  sumTo 5 (fun x2 => sumTo 5 (fun x3 => sumTo 5 (fun x4 => sumTo 5 (fun x5 => sumTo 5 (fun x6 => H (x2, x3, x4, x5, x6))))))

theorem sumTo5 (f : ℕ → ℕ) : sumTo 5 f = f 0 + f 1 + f 2 + f 3 + f 4 := by
  have h : sumTo 5 f = 0 + f 0 + f 1 + f 2 + f 3 + f 4 := rfl
  rw [h, zero_add]

theorem nsum'_cut (G : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ) : nsum' G = nsum'' (fun z => G (0, z)) + nsum'' (fun z => G (1, z)) + nsum'' (fun z => G (2, z)) + nsum'' (fun z => G (3, z)) + nsum'' (fun z => G (4, z)) := by
  have h : nsum' G = sumTo 5 (fun x1 => nsum'' (fun z => G (x1, z))) := rfl
  exact h.trans (sumTo5 _)

/-- The sum over the patterns of all counts but the first three, as nested structural sums. -/
def nsum''' (K : ℕ × ℕ × ℕ × ℕ → ℕ) : ℕ :=
  sumTo 5 (fun x3 => sumTo 5 (fun x4 => sumTo 5 (fun x5 => sumTo 5 (fun x6 => K (x3, x4, x5, x6)))))

/-- Bad-pattern count with the first three counts fixed. -/
def nB (a b c : ℕ) : ℕ :=
  nsum''' (fun u => if BF (a, b, c, u) then 0 else 1)

/-- `FT`-sum with the first three counts fixed. -/
def nT (a b c k : ℕ) : ℕ :=
  nsum''' (fun u => if Pt (a, b, c, u) then 0 else FT (a, b, c, u) k)

/-- `q2`-sum with the first three counts fixed. -/
def nQ2 (a b c : ℕ) : ℕ :=
  nsum''' (fun u => if Pt (a, b, c, u) then 0 else q2 (a, b, c, u))

/-- `q1`-sum with the first three counts fixed. -/
def nQ1 (a b c : ℕ) : ℕ :=
  nsum''' (fun u => if Pt (a, b, c, u) then 0 else q1 (a, b, c, u))

/-- `q0`-sum with the first three counts fixed. -/
def nQ0 (a b c : ℕ) : ℕ :=
  nsum''' (fun u => if Pt (a, b, c, u) then 0 else q0 (a, b, c, u))

/-- `r1`-sum with the first three counts fixed. -/
def nR1 (a b c : ℕ) : ℕ :=
  nsum''' (fun u => if Pt (a, b, c, u) then 0 else r1 (a, b, c, u))

/-- `r0`-sum with the first three counts fixed. -/
def nR0 (a b c : ℕ) : ℕ :=
  nsum''' (fun u => if Pt (a, b, c, u) then 0 else r0 (a, b, c, u))

/-- The `k`-th conjunct of a thirteen-fold conjunction under `PLift`. -/
theorem sel1 {a b c d e f g h i j k l m : Prop}
    (s : PLift (a ∧ b ∧ c ∧ d ∧ e ∧ f ∧ g ∧ h ∧ i ∧ j ∧ k ∧ l ∧ m)) : a := s.down.1
theorem sel2 {a b c d e f g h i j k l m : Prop}
    (s : PLift (a ∧ b ∧ c ∧ d ∧ e ∧ f ∧ g ∧ h ∧ i ∧ j ∧ k ∧ l ∧ m)) : b := s.down.2.1
theorem sel3 {a b c d e f g h i j k l m : Prop}
    (s : PLift (a ∧ b ∧ c ∧ d ∧ e ∧ f ∧ g ∧ h ∧ i ∧ j ∧ k ∧ l ∧ m)) : c := s.down.2.2.1
theorem sel4 {a b c d e f g h i j k l m : Prop}
    (s : PLift (a ∧ b ∧ c ∧ d ∧ e ∧ f ∧ g ∧ h ∧ i ∧ j ∧ k ∧ l ∧ m)) : d := s.down.2.2.2.1
theorem sel5 {a b c d e f g h i j k l m : Prop}
    (s : PLift (a ∧ b ∧ c ∧ d ∧ e ∧ f ∧ g ∧ h ∧ i ∧ j ∧ k ∧ l ∧ m)) : e := s.down.2.2.2.2.1
theorem sel6 {a b c d e f g h i j k l m : Prop}
    (s : PLift (a ∧ b ∧ c ∧ d ∧ e ∧ f ∧ g ∧ h ∧ i ∧ j ∧ k ∧ l ∧ m)) : f := s.down.2.2.2.2.2.1
theorem sel7 {a b c d e f g h i j k l m : Prop}
    (s : PLift (a ∧ b ∧ c ∧ d ∧ e ∧ f ∧ g ∧ h ∧ i ∧ j ∧ k ∧ l ∧ m)) : g := s.down.2.2.2.2.2.2.1
theorem sel8 {a b c d e f g h i j k l m : Prop}
    (s : PLift (a ∧ b ∧ c ∧ d ∧ e ∧ f ∧ g ∧ h ∧ i ∧ j ∧ k ∧ l ∧ m)) : h := s.down.2.2.2.2.2.2.2.1
theorem sel9 {a b c d e f g h i j k l m : Prop}
    (s : PLift (a ∧ b ∧ c ∧ d ∧ e ∧ f ∧ g ∧ h ∧ i ∧ j ∧ k ∧ l ∧ m)) : i := s.down.2.2.2.2.2.2.2.2.1
theorem sel10 {a b c d e f g h i j k l m : Prop}
    (s : PLift (a ∧ b ∧ c ∧ d ∧ e ∧ f ∧ g ∧ h ∧ i ∧ j ∧ k ∧ l ∧ m)) : j := s.down.2.2.2.2.2.2.2.2.2.1
theorem sel11 {a b c d e f g h i j k l m : Prop}
    (s : PLift (a ∧ b ∧ c ∧ d ∧ e ∧ f ∧ g ∧ h ∧ i ∧ j ∧ k ∧ l ∧ m)) : k := s.down.2.2.2.2.2.2.2.2.2.2.1
theorem sel12 {a b c d e f g h i j k l m : Prop}
    (s : PLift (a ∧ b ∧ c ∧ d ∧ e ∧ f ∧ g ∧ h ∧ i ∧ j ∧ k ∧ l ∧ m)) : l := s.down.2.2.2.2.2.2.2.2.2.2.2.1
theorem sel13 {a b c d e f g h i j k l m : Prop}
    (s : PLift (a ∧ b ∧ c ∧ d ∧ e ∧ f ∧ g ∧ h ∧ i ∧ j ∧ k ∧ l ∧ m)) : m := s.down.2.2.2.2.2.2.2.2.2.2.2.2

theorem nsum''_cut (H : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ) : nsum'' H = nsum''' (fun u => H (0, u)) + nsum''' (fun u => H (1, u)) + nsum''' (fun u => H (2, u)) + nsum''' (fun u => H (3, u)) + nsum''' (fun u => H (4, u)) := by
  have h : nsum'' H = sumTo 5 (fun x2 => nsum''' (fun u => H (x2, u))) := rfl
  exact h.trans (sumTo5 _)

/-- The sum over all patterns from the 125 sums cut by the first three counts. Stated with the
values as variables, so that no closed term has to be evaluated when it is used. -/
theorem sumR125 (F : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ)
    (v000 v001 v002 v003 v004 v010 v011 v012 v013 v014 v020 v021 v022 v023 v024 v030 v031 v032 v033 v034 v040 v041 v042 v043 v044
    v100 v101 v102 v103 v104 v110 v111 v112 v113 v114 v120 v121 v122 v123 v124 v130 v131 v132 v133 v134 v140 v141 v142 v143 v144
    v200 v201 v202 v203 v204 v210 v211 v212 v213 v214 v220 v221 v222 v223 v224 v230 v231 v232 v233 v234 v240 v241 v242 v243 v244
    v300 v301 v302 v303 v304 v310 v311 v312 v313 v314 v320 v321 v322 v323 v324 v330 v331 v332 v333 v334 v340 v341 v342 v343 v344
    v400 v401 v402 v403 v404 v410 v411 v412 v413 v414 v420 v421 v422 v423 v424 v430 v431 v432 v433 v434 v440 v441 v442 v443 v444 : ℕ)
    (h000 : nsum''' (fun u => F (0, 0, 0, u)) = v000) (h001 : nsum''' (fun u => F (0, 0, 1, u)) = v001) (h002 : nsum''' (fun u => F (0, 0, 2, u)) = v002) (h003 : nsum''' (fun u => F (0, 0, 3, u)) = v003) (h004 : nsum''' (fun u => F (0, 0, 4, u)) = v004)
    (h010 : nsum''' (fun u => F (0, 1, 0, u)) = v010) (h011 : nsum''' (fun u => F (0, 1, 1, u)) = v011) (h012 : nsum''' (fun u => F (0, 1, 2, u)) = v012) (h013 : nsum''' (fun u => F (0, 1, 3, u)) = v013) (h014 : nsum''' (fun u => F (0, 1, 4, u)) = v014)
    (h020 : nsum''' (fun u => F (0, 2, 0, u)) = v020) (h021 : nsum''' (fun u => F (0, 2, 1, u)) = v021) (h022 : nsum''' (fun u => F (0, 2, 2, u)) = v022) (h023 : nsum''' (fun u => F (0, 2, 3, u)) = v023) (h024 : nsum''' (fun u => F (0, 2, 4, u)) = v024)
    (h030 : nsum''' (fun u => F (0, 3, 0, u)) = v030) (h031 : nsum''' (fun u => F (0, 3, 1, u)) = v031) (h032 : nsum''' (fun u => F (0, 3, 2, u)) = v032) (h033 : nsum''' (fun u => F (0, 3, 3, u)) = v033) (h034 : nsum''' (fun u => F (0, 3, 4, u)) = v034)
    (h040 : nsum''' (fun u => F (0, 4, 0, u)) = v040) (h041 : nsum''' (fun u => F (0, 4, 1, u)) = v041) (h042 : nsum''' (fun u => F (0, 4, 2, u)) = v042) (h043 : nsum''' (fun u => F (0, 4, 3, u)) = v043) (h044 : nsum''' (fun u => F (0, 4, 4, u)) = v044)
    (h100 : nsum''' (fun u => F (1, 0, 0, u)) = v100) (h101 : nsum''' (fun u => F (1, 0, 1, u)) = v101) (h102 : nsum''' (fun u => F (1, 0, 2, u)) = v102) (h103 : nsum''' (fun u => F (1, 0, 3, u)) = v103) (h104 : nsum''' (fun u => F (1, 0, 4, u)) = v104)
    (h110 : nsum''' (fun u => F (1, 1, 0, u)) = v110) (h111 : nsum''' (fun u => F (1, 1, 1, u)) = v111) (h112 : nsum''' (fun u => F (1, 1, 2, u)) = v112) (h113 : nsum''' (fun u => F (1, 1, 3, u)) = v113) (h114 : nsum''' (fun u => F (1, 1, 4, u)) = v114)
    (h120 : nsum''' (fun u => F (1, 2, 0, u)) = v120) (h121 : nsum''' (fun u => F (1, 2, 1, u)) = v121) (h122 : nsum''' (fun u => F (1, 2, 2, u)) = v122) (h123 : nsum''' (fun u => F (1, 2, 3, u)) = v123) (h124 : nsum''' (fun u => F (1, 2, 4, u)) = v124)
    (h130 : nsum''' (fun u => F (1, 3, 0, u)) = v130) (h131 : nsum''' (fun u => F (1, 3, 1, u)) = v131) (h132 : nsum''' (fun u => F (1, 3, 2, u)) = v132) (h133 : nsum''' (fun u => F (1, 3, 3, u)) = v133) (h134 : nsum''' (fun u => F (1, 3, 4, u)) = v134)
    (h140 : nsum''' (fun u => F (1, 4, 0, u)) = v140) (h141 : nsum''' (fun u => F (1, 4, 1, u)) = v141) (h142 : nsum''' (fun u => F (1, 4, 2, u)) = v142) (h143 : nsum''' (fun u => F (1, 4, 3, u)) = v143) (h144 : nsum''' (fun u => F (1, 4, 4, u)) = v144)
    (h200 : nsum''' (fun u => F (2, 0, 0, u)) = v200) (h201 : nsum''' (fun u => F (2, 0, 1, u)) = v201) (h202 : nsum''' (fun u => F (2, 0, 2, u)) = v202) (h203 : nsum''' (fun u => F (2, 0, 3, u)) = v203) (h204 : nsum''' (fun u => F (2, 0, 4, u)) = v204)
    (h210 : nsum''' (fun u => F (2, 1, 0, u)) = v210) (h211 : nsum''' (fun u => F (2, 1, 1, u)) = v211) (h212 : nsum''' (fun u => F (2, 1, 2, u)) = v212) (h213 : nsum''' (fun u => F (2, 1, 3, u)) = v213) (h214 : nsum''' (fun u => F (2, 1, 4, u)) = v214)
    (h220 : nsum''' (fun u => F (2, 2, 0, u)) = v220) (h221 : nsum''' (fun u => F (2, 2, 1, u)) = v221) (h222 : nsum''' (fun u => F (2, 2, 2, u)) = v222) (h223 : nsum''' (fun u => F (2, 2, 3, u)) = v223) (h224 : nsum''' (fun u => F (2, 2, 4, u)) = v224)
    (h230 : nsum''' (fun u => F (2, 3, 0, u)) = v230) (h231 : nsum''' (fun u => F (2, 3, 1, u)) = v231) (h232 : nsum''' (fun u => F (2, 3, 2, u)) = v232) (h233 : nsum''' (fun u => F (2, 3, 3, u)) = v233) (h234 : nsum''' (fun u => F (2, 3, 4, u)) = v234)
    (h240 : nsum''' (fun u => F (2, 4, 0, u)) = v240) (h241 : nsum''' (fun u => F (2, 4, 1, u)) = v241) (h242 : nsum''' (fun u => F (2, 4, 2, u)) = v242) (h243 : nsum''' (fun u => F (2, 4, 3, u)) = v243) (h244 : nsum''' (fun u => F (2, 4, 4, u)) = v244)
    (h300 : nsum''' (fun u => F (3, 0, 0, u)) = v300) (h301 : nsum''' (fun u => F (3, 0, 1, u)) = v301) (h302 : nsum''' (fun u => F (3, 0, 2, u)) = v302) (h303 : nsum''' (fun u => F (3, 0, 3, u)) = v303) (h304 : nsum''' (fun u => F (3, 0, 4, u)) = v304)
    (h310 : nsum''' (fun u => F (3, 1, 0, u)) = v310) (h311 : nsum''' (fun u => F (3, 1, 1, u)) = v311) (h312 : nsum''' (fun u => F (3, 1, 2, u)) = v312) (h313 : nsum''' (fun u => F (3, 1, 3, u)) = v313) (h314 : nsum''' (fun u => F (3, 1, 4, u)) = v314)
    (h320 : nsum''' (fun u => F (3, 2, 0, u)) = v320) (h321 : nsum''' (fun u => F (3, 2, 1, u)) = v321) (h322 : nsum''' (fun u => F (3, 2, 2, u)) = v322) (h323 : nsum''' (fun u => F (3, 2, 3, u)) = v323) (h324 : nsum''' (fun u => F (3, 2, 4, u)) = v324)
    (h330 : nsum''' (fun u => F (3, 3, 0, u)) = v330) (h331 : nsum''' (fun u => F (3, 3, 1, u)) = v331) (h332 : nsum''' (fun u => F (3, 3, 2, u)) = v332) (h333 : nsum''' (fun u => F (3, 3, 3, u)) = v333) (h334 : nsum''' (fun u => F (3, 3, 4, u)) = v334)
    (h340 : nsum''' (fun u => F (3, 4, 0, u)) = v340) (h341 : nsum''' (fun u => F (3, 4, 1, u)) = v341) (h342 : nsum''' (fun u => F (3, 4, 2, u)) = v342) (h343 : nsum''' (fun u => F (3, 4, 3, u)) = v343) (h344 : nsum''' (fun u => F (3, 4, 4, u)) = v344)
    (h400 : nsum''' (fun u => F (4, 0, 0, u)) = v400) (h401 : nsum''' (fun u => F (4, 0, 1, u)) = v401) (h402 : nsum''' (fun u => F (4, 0, 2, u)) = v402) (h403 : nsum''' (fun u => F (4, 0, 3, u)) = v403) (h404 : nsum''' (fun u => F (4, 0, 4, u)) = v404)
    (h410 : nsum''' (fun u => F (4, 1, 0, u)) = v410) (h411 : nsum''' (fun u => F (4, 1, 1, u)) = v411) (h412 : nsum''' (fun u => F (4, 1, 2, u)) = v412) (h413 : nsum''' (fun u => F (4, 1, 3, u)) = v413) (h414 : nsum''' (fun u => F (4, 1, 4, u)) = v414)
    (h420 : nsum''' (fun u => F (4, 2, 0, u)) = v420) (h421 : nsum''' (fun u => F (4, 2, 1, u)) = v421) (h422 : nsum''' (fun u => F (4, 2, 2, u)) = v422) (h423 : nsum''' (fun u => F (4, 2, 3, u)) = v423) (h424 : nsum''' (fun u => F (4, 2, 4, u)) = v424)
    (h430 : nsum''' (fun u => F (4, 3, 0, u)) = v430) (h431 : nsum''' (fun u => F (4, 3, 1, u)) = v431) (h432 : nsum''' (fun u => F (4, 3, 2, u)) = v432) (h433 : nsum''' (fun u => F (4, 3, 3, u)) = v433) (h434 : nsum''' (fun u => F (4, 3, 4, u)) = v434)
    (h440 : nsum''' (fun u => F (4, 4, 0, u)) = v440) (h441 : nsum''' (fun u => F (4, 4, 1, u)) = v441) (h442 : nsum''' (fun u => F (4, 4, 2, u)) = v442) (h443 : nsum''' (fun u => F (4, 4, 3, u)) = v443) (h444 : nsum''' (fun u => F (4, 4, 4, u)) = v444) :
    ∑ x ∈ R, F x =
      ((v000 + v001 + v002 + v003 + v004) + (v010 + v011 + v012 + v013 + v014) + (v020 + v021 + v022 + v023 + v024) + (v030 + v031 + v032 + v033 + v034) + (v040 + v041 + v042 + v043 + v044)) +
      ((v100 + v101 + v102 + v103 + v104) + (v110 + v111 + v112 + v113 + v114) + (v120 + v121 + v122 + v123 + v124) + (v130 + v131 + v132 + v133 + v134) + (v140 + v141 + v142 + v143 + v144)) +
      ((v200 + v201 + v202 + v203 + v204) + (v210 + v211 + v212 + v213 + v214) + (v220 + v221 + v222 + v223 + v224) + (v230 + v231 + v232 + v233 + v234) + (v240 + v241 + v242 + v243 + v244)) +
      ((v300 + v301 + v302 + v303 + v304) + (v310 + v311 + v312 + v313 + v314) + (v320 + v321 + v322 + v323 + v324) + (v330 + v331 + v332 + v333 + v334) + (v340 + v341 + v342 + v343 + v344)) +
      ((v400 + v401 + v402 + v403 + v404) + (v410 + v411 + v412 + v413 + v414) + (v420 + v421 + v422 + v423 + v424) + (v430 + v431 + v432 + v433 + v434) + (v440 + v441 + v442 + v443 + v444)) := by
  rw [sumR, nsum'_cut, nsum'_cut, nsum'_cut, nsum'_cut, nsum'_cut]
  rw [nsum''_cut, nsum''_cut, nsum''_cut, nsum''_cut, nsum''_cut, nsum''_cut, nsum''_cut,
    nsum''_cut, nsum''_cut, nsum''_cut, nsum''_cut, nsum''_cut, nsum''_cut, nsum''_cut, nsum''_cut,
    nsum''_cut, nsum''_cut, nsum''_cut, nsum''_cut, nsum''_cut, nsum''_cut, nsum''_cut, nsum''_cut,
    nsum''_cut, nsum''_cut]
  rw [h000, h001, h002, h003, h004, h010, h011, h012, h013, h014, h020, h021, h022, h023, h024, h030, h031, h032, h033, h034, h040, h041, h042, h043, h044,
    h100, h101, h102, h103, h104, h110, h111, h112, h113, h114, h120, h121, h122, h123, h124, h130, h131, h132, h133, h134, h140, h141, h142, h143, h144,
    h200, h201, h202, h203, h204, h210, h211, h212, h213, h214, h220, h221, h222, h223, h224, h230, h231, h232, h233, h234, h240, h241, h242, h243, h244,
    h300, h301, h302, h303, h304, h310, h311, h312, h313, h314, h320, h321, h322, h323, h324, h330, h331, h332, h333, h334, h340, h341, h342, h343, h344,
    h400, h401, h402, h403, h404, h410, h411, h412, h413, h414, h420, h421, h422, h423, h424, h430, h431, h432, h433, h434, h440, h441, h442, h443, h444]

/-- All the finite checks for the patterns whose first three counts are 0, 0 and 0, in
one pass. A definition, so that these checks are done one after another. -/
def slice000 : PLift (
    nB 0 0 0 = 0 ∧
    nT 0 0 0 4 = 35 ∧
    nT 0 0 0 5 = 56 ∧
    nT 0 0 0 6 = 80 ∧
    nT 0 0 0 7 = 101 ∧
    nT 0 0 0 8 = 120 ∧
    nT 0 0 0 9 = 139 ∧
    nT 0 0 0 10 = 158 ∧
    nQ2 0 0 0 = 0 ∧
    nQ1 0 0 0 = 38 ∧
    nQ0 0 0 0 = 282 ∧
    nR1 0 0 0 = 0 ∧
    nR0 0 0 0 = 346) :=
  ⟨by decide +kernel⟩

theorem bad_count000 : nB 0 0 0 = 0 :=
  (sel1 slice000)

/-- All the finite checks for the patterns whose first three counts are 0, 0 and 1, in
one pass. A definition, so that these checks are done one after another. -/
def slice001 : PLift (
    nB 0 0 1 = 0 ∧
    nT 0 0 1 4 = 20 ∧
    nT 0 0 1 5 = 35 ∧
    nT 0 0 1 6 = 49 ∧
    nT 0 0 1 7 = 57 ∧
    nT 0 0 1 8 = 63 ∧
    nT 0 0 1 9 = 69 ∧
    nT 0 0 1 10 = 75 ∧
    nQ2 0 0 1 = 0 ∧
    nQ1 0 0 1 = 12 ∧
    nQ0 0 0 1 = 146 ∧
    nR1 0 0 1 = 0 ∧
    nR0 0 0 1 = 116) :=
  ⟨by decide +kernel⟩

theorem bad_count001 : nB 0 0 1 = 0 :=
  (sel1 slice001)

/-- All the finite checks for the patterns whose first three counts are 0, 0 and 2, in
one pass. A definition, so that these checks are done one after another. -/
def slice002 : PLift (
    nB 0 0 2 = 0 ∧
    nT 0 0 2 4 = 10 ∧
    nT 0 0 2 5 = 20 ∧
    nT 0 0 2 6 = 33 ∧
    nT 0 0 2 7 = 39 ∧
    nT 0 0 2 8 = 43 ∧
    nT 0 0 2 9 = 47 ∧
    nT 0 0 2 10 = 51 ∧
    nQ2 0 0 2 = 0 ∧
    nQ1 0 0 2 = 8 ∧
    nQ0 0 0 2 = 104 ∧
    nR1 0 0 2 = 0 ∧
    nR0 0 0 2 = 82) :=
  ⟨by decide +kernel⟩

theorem bad_count002 : nB 0 0 2 = 0 :=
  (sel1 slice002)

/-- All the finite checks for the patterns whose first three counts are 0, 0 and 3, in
one pass. A definition, so that these checks are done one after another. -/
def slice003 : PLift (
    nB 0 0 3 = 0 ∧
    nT 0 0 3 4 = 4 ∧
    nT 0 0 3 5 = 10 ∧
    nT 0 0 3 6 = 18 ∧
    nT 0 0 3 7 = 23 ∧
    nT 0 0 3 8 = 22 ∧
    nT 0 0 3 9 = 22 ∧
    nT 0 0 3 10 = 22 ∧
    nQ2 0 0 3 = 0 ∧
    nQ1 0 0 3 = 0 ∧
    nQ0 0 0 3 = 44 ∧
    nR1 0 0 3 = 0 ∧
    nR0 0 0 3 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count003 : nB 0 0 3 = 0 :=
  (sel1 slice003)

/-- All the finite checks for the patterns whose first three counts are 0, 0 and 4, in
one pass. A definition, so that these checks are done one after another. -/
def slice004 : PLift (
    nB 0 0 4 = 0 ∧
    nT 0 0 4 4 = 1 ∧
    nT 0 0 4 5 = 5 ∧
    nT 0 0 4 6 = 15 ∧
    nT 0 0 4 7 = 33 ∧
    nT 0 0 4 8 = 56 ∧
    nT 0 0 4 9 = 78 ∧
    nT 0 0 4 10 = 100 ∧
    nQ2 0 0 4 = 0 ∧
    nQ1 0 0 4 = 44 ∧
    nQ0 0 0 4 = 180 ∧
    nR1 0 0 4 = 0 ∧
    nR0 0 0 4 = 420) :=
  ⟨by decide +kernel⟩

theorem bad_count004 : nB 0 0 4 = 0 :=
  (sel1 slice004)

/-- All the finite checks for the patterns whose first three counts are 0, 1 and 0, in
one pass. A definition, so that these checks are done one after another. -/
def slice010 : PLift (
    nB 0 1 0 = 0 ∧
    nT 0 1 0 4 = 20 ∧
    nT 0 1 0 5 = 35 ∧
    nT 0 1 0 6 = 50 ∧
    nT 0 1 0 7 = 57 ∧
    nT 0 1 0 8 = 64 ∧
    nT 0 1 0 9 = 71 ∧
    nT 0 1 0 10 = 78 ∧
    nQ2 0 1 0 = 0 ∧
    nQ1 0 1 0 = 14 ∧
    nQ0 0 1 0 = 152 ∧
    nR1 0 1 0 = 0 ∧
    nR0 0 1 0 = 136) :=
  ⟨by decide +kernel⟩

theorem bad_count010 : nB 0 1 0 = 0 :=
  (sel1 slice010)

/-- All the finite checks for the patterns whose first three counts are 0, 1 and 1, in
one pass. A definition, so that these checks are done one after another. -/
def slice011 : PLift (
    nB 0 1 1 = 0 ∧
    nT 0 1 1 4 = 10 ∧
    nT 0 1 1 5 = 20 ∧
    nT 0 1 1 6 = 31 ∧
    nT 0 1 1 7 = 31 ∧
    nT 0 1 1 8 = 32 ∧
    nT 0 1 1 9 = 33 ∧
    nT 0 1 1 10 = 34 ∧
    nQ2 0 1 1 = 0 ∧
    nQ1 0 1 1 = 2 ∧
    nQ0 0 1 1 = 68 ∧
    nR1 0 1 1 = 0 ∧
    nR0 0 1 1 = 20) :=
  ⟨by decide +kernel⟩

theorem bad_count011 : nB 0 1 1 = 0 :=
  (sel1 slice011)

/-- All the finite checks for the patterns whose first three counts are 0, 1 and 2, in
one pass. A definition, so that these checks are done one after another. -/
def slice012 : PLift (
    nB 0 1 2 = 0 ∧
    nT 0 1 2 4 = 4 ∧
    nT 0 1 2 5 = 10 ∧
    nT 0 1 2 6 = 15 ∧
    nT 0 1 2 7 = 16 ∧
    nT 0 1 2 8 = 14 ∧
    nT 0 1 2 9 = 14 ∧
    nT 0 1 2 10 = 14 ∧
    nQ2 0 1 2 = 0 ∧
    nQ1 0 1 2 = 0 ∧
    nQ0 0 1 2 = 28 ∧
    nR1 0 1 2 = 0 ∧
    nR0 0 1 2 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count012 : nB 0 1 2 = 0 :=
  (sel1 slice012)

/-- All the finite checks for the patterns whose first three counts are 0, 1 and 3, in
one pass. A definition, so that these checks are done one after another. -/
def slice013 : PLift (
    nB 0 1 3 = 0 ∧
    nT 0 1 3 4 = 1 ∧
    nT 0 1 3 5 = 4 ∧
    nT 0 1 3 6 = 10 ∧
    nT 0 1 3 7 = 12 ∧
    nT 0 1 3 8 = 10 ∧
    nT 0 1 3 9 = 8 ∧
    nT 0 1 3 10 = 8 ∧
    nQ2 0 1 3 = 0 ∧
    nQ1 0 1 3 = 0 ∧
    nQ0 0 1 3 = 16 ∧
    nR1 0 1 3 = 0 ∧
    nR0 0 1 3 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count013 : nB 0 1 3 = 0 :=
  (sel1 slice013)

/-- All the finite checks for the patterns whose first three counts are 0, 1 and 4, in
one pass. A definition, so that these checks are done one after another. -/
def slice014 : PLift (
    nB 0 1 4 = 0 ∧
    nT 0 1 4 4 = 0 ∧
    nT 0 1 4 5 = 1 ∧
    nT 0 1 4 6 = 5 ∧
    nT 0 1 4 7 = 15 ∧
    nT 0 1 4 8 = 27 ∧
    nT 0 1 4 9 = 37 ∧
    nT 0 1 4 10 = 45 ∧
    nQ2 0 1 4 = 0 ∧
    nQ1 0 1 4 = 16 ∧
    nQ0 0 1 4 = 88 ∧
    nR1 0 1 4 = 0 ∧
    nR0 0 1 4 = 158) :=
  ⟨by decide +kernel⟩

theorem bad_count014 : nB 0 1 4 = 0 :=
  (sel1 slice014)

/-- All the finite checks for the patterns whose first three counts are 0, 2 and 0, in
one pass. A definition, so that these checks are done one after another. -/
def slice020 : PLift (
    nB 0 2 0 = 0 ∧
    nT 0 2 0 4 = 10 ∧
    nT 0 2 0 5 = 20 ∧
    nT 0 2 0 6 = 32 ∧
    nT 0 2 0 7 = 39 ∧
    nT 0 2 0 8 = 41 ∧
    nT 0 2 0 9 = 44 ∧
    nT 0 2 0 10 = 47 ∧
    nQ2 0 2 0 = 0 ∧
    nQ1 0 2 0 = 6 ∧
    nQ0 0 2 0 = 96 ∧
    nR1 0 2 0 = 0 ∧
    nR0 0 2 0 = 62) :=
  ⟨by decide +kernel⟩

theorem bad_count020 : nB 0 2 0 = 0 :=
  (sel1 slice020)

/-- All the finite checks for the patterns whose first three counts are 0, 2 and 1, in
one pass. A definition, so that these checks are done one after another. -/
def slice021 : PLift (
    nB 0 2 1 = 0 ∧
    nT 0 2 1 4 = 4 ∧
    nT 0 2 1 5 = 10 ∧
    nT 0 2 1 6 = 17 ∧
    nT 0 2 1 7 = 17 ∧
    nT 0 2 1 8 = 16 ∧
    nT 0 2 1 9 = 17 ∧
    nT 0 2 1 10 = 18 ∧
    nQ2 0 2 1 = 0 ∧
    nQ1 0 2 1 = 2 ∧
    nQ0 0 2 1 = 38 ∧
    nR1 0 2 1 = 0 ∧
    nR0 0 2 1 = 22) :=
  ⟨by decide +kernel⟩

theorem bad_count021 : nB 0 2 1 = 0 :=
  (sel1 slice021)

/-- All the finite checks for the patterns whose first three counts are 0, 2 and 2, in
one pass. A definition, so that these checks are done one after another. -/
def slice022 : PLift (
    nB 0 2 2 = 0 ∧
    nT 0 2 2 4 = 1 ∧
    nT 0 2 2 5 = 4 ∧
    nT 0 2 2 6 = 8 ∧
    nT 0 2 2 7 = 7 ∧
    nT 0 2 2 8 = 6 ∧
    nT 0 2 2 9 = 6 ∧
    nT 0 2 2 10 = 6 ∧
    nQ2 0 2 2 = 0 ∧
    nQ1 0 2 2 = 0 ∧
    nQ0 0 2 2 = 12 ∧
    nR1 0 2 2 = 0 ∧
    nR0 0 2 2 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count022 : nB 0 2 2 = 0 :=
  (sel1 slice022)

/-- All the finite checks for the patterns whose first three counts are 0, 2 and 3, in
one pass. A definition, so that these checks are done one after another. -/
def slice023 : PLift (
    nB 0 2 3 = 0 ∧
    nT 0 2 3 4 = 0 ∧
    nT 0 2 3 5 = 1 ∧
    nT 0 2 3 6 = 3 ∧
    nT 0 2 3 7 = 5 ∧
    nT 0 2 3 8 = 4 ∧
    nT 0 2 3 9 = 3 ∧
    nT 0 2 3 10 = 3 ∧
    nQ2 0 2 3 = 0 ∧
    nQ1 0 2 3 = 0 ∧
    nQ0 0 2 3 = 6 ∧
    nR1 0 2 3 = 0 ∧
    nR0 0 2 3 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count023 : nB 0 2 3 = 0 :=
  (sel1 slice023)

/-- All the finite checks for the patterns whose first three counts are 0, 2 and 4, in
one pass. A definition, so that these checks are done one after another. -/
def slice024 : PLift (
    nB 0 2 4 = 0 ∧
    nT 0 2 4 4 = 0 ∧
    nT 0 2 4 5 = 0 ∧
    nT 0 2 4 6 = 1 ∧
    nT 0 2 4 7 = 4 ∧
    nT 0 2 4 8 = 9 ∧
    nT 0 2 4 9 = 13 ∧
    nT 0 2 4 10 = 16 ∧
    nQ2 0 2 4 = 0 ∧
    nQ1 0 2 4 = 6 ∧
    nQ0 0 2 4 = 34 ∧
    nR1 0 2 4 = 0 ∧
    nR0 0 2 4 = 62) :=
  ⟨by decide +kernel⟩

theorem bad_count024 : nB 0 2 4 = 0 :=
  (sel1 slice024)

/-- All the finite checks for the patterns whose first three counts are 0, 3 and 0, in
one pass. A definition, so that these checks are done one after another. -/
def slice030 : PLift (
    nB 0 3 0 = 0 ∧
    nT 0 3 0 4 = 4 ∧
    nT 0 3 0 5 = 10 ∧
    nT 0 3 0 6 = 18 ∧
    nT 0 3 0 7 = 23 ∧
    nT 0 3 0 8 = 23 ∧
    nT 0 3 0 9 = 22 ∧
    nT 0 3 0 10 = 22 ∧
    nQ2 0 3 0 = 0 ∧
    nQ1 0 3 0 = 0 ∧
    nQ0 0 3 0 = 44 ∧
    nR1 0 3 0 = 0 ∧
    nR0 0 3 0 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count030 : nB 0 3 0 = 0 :=
  (sel1 slice030)

/-- All the finite checks for the patterns whose first three counts are 0, 3 and 1, in
one pass. A definition, so that these checks are done one after another. -/
def slice031 : PLift (
    nB 0 3 1 = 0 ∧
    nT 0 3 1 4 = 1 ∧
    nT 0 3 1 5 = 4 ∧
    nT 0 3 1 6 = 9 ∧
    nT 0 3 1 7 = 12 ∧
    nT 0 3 1 8 = 10 ∧
    nT 0 3 1 9 = 8 ∧
    nT 0 3 1 10 = 8 ∧
    nQ2 0 3 1 = 0 ∧
    nQ1 0 3 1 = 0 ∧
    nQ0 0 3 1 = 16 ∧
    nR1 0 3 1 = 0 ∧
    nR0 0 3 1 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count031 : nB 0 3 1 = 0 :=
  (sel1 slice031)

/-- All the finite checks for the patterns whose first three counts are 0, 3 and 2, in
one pass. A definition, so that these checks are done one after another. -/
def slice032 : PLift (
    nB 0 3 2 = 0 ∧
    nT 0 3 2 4 = 0 ∧
    nT 0 3 2 5 = 1 ∧
    nT 0 3 2 6 = 4 ∧
    nT 0 3 2 7 = 5 ∧
    nT 0 3 2 8 = 3 ∧
    nT 0 3 2 9 = 3 ∧
    nT 0 3 2 10 = 3 ∧
    nQ2 0 3 2 = 0 ∧
    nQ1 0 3 2 = 0 ∧
    nQ0 0 3 2 = 6 ∧
    nR1 0 3 2 = 0 ∧
    nR0 0 3 2 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count032 : nB 0 3 2 = 0 :=
  (sel1 slice032)

/-- All the finite checks for the patterns whose first three counts are 0, 3 and 3, in
one pass. A definition, so that these checks are done one after another. -/
def slice033 : PLift (
    nB 0 3 3 = 0 ∧
    nT 0 3 3 4 = 0 ∧
    nT 0 3 3 5 = 0 ∧
    nT 0 3 3 6 = 1 ∧
    nT 0 3 3 7 = 2 ∧
    nT 0 3 3 8 = 1 ∧
    nT 0 3 3 9 = 0 ∧
    nT 0 3 3 10 = 0 ∧
    nQ2 0 3 3 = 0 ∧
    nQ1 0 3 3 = 0 ∧
    nQ0 0 3 3 = 0 ∧
    nR1 0 3 3 = 0 ∧
    nR0 0 3 3 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count033 : nB 0 3 3 = 0 :=
  (sel1 slice033)

/-- All the finite checks for the patterns whose first three counts are 0, 3 and 4, in
one pass. A definition, so that these checks are done one after another. -/
def slice034 : PLift (
    nB 0 3 4 = 0 ∧
    nT 0 3 4 4 = 0 ∧
    nT 0 3 4 5 = 0 ∧
    nT 0 3 4 6 = 0 ∧
    nT 0 3 4 7 = 1 ∧
    nT 0 3 4 8 = 3 ∧
    nT 0 3 4 9 = 4 ∧
    nT 0 3 4 10 = 4 ∧
    nQ2 0 3 4 = 0 ∧
    nQ1 0 3 4 = 0 ∧
    nQ0 0 3 4 = 8 ∧
    nR1 0 3 4 = 0 ∧
    nR0 0 3 4 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count034 : nB 0 3 4 = 0 :=
  (sel1 slice034)

/-- All the finite checks for the patterns whose first three counts are 0, 4 and 0, in
one pass. A definition, so that these checks are done one after another. -/
def slice040 : PLift (
    nB 0 4 0 = 0 ∧
    nT 0 4 0 4 = 1 ∧
    nT 0 4 0 5 = 5 ∧
    nT 0 4 0 6 = 15 ∧
    nT 0 4 0 7 = 33 ∧
    nT 0 4 0 8 = 56 ∧
    nT 0 4 0 9 = 79 ∧
    nT 0 4 0 10 = 101 ∧
    nQ2 0 4 0 = 0 ∧
    nQ1 0 4 0 = 44 ∧
    nQ0 0 4 0 = 182 ∧
    nR1 0 4 0 = 0 ∧
    nR0 0 4 0 = 420) :=
  ⟨by decide +kernel⟩

theorem bad_count040 : nB 0 4 0 = 0 :=
  (sel1 slice040)

/-- All the finite checks for the patterns whose first three counts are 0, 4 and 1, in
one pass. A definition, so that these checks are done one after another. -/
def slice041 : PLift (
    nB 0 4 1 = 0 ∧
    nT 0 4 1 4 = 0 ∧
    nT 0 4 1 5 = 1 ∧
    nT 0 4 1 6 = 5 ∧
    nT 0 4 1 7 = 14 ∧
    nT 0 4 1 8 = 26 ∧
    nT 0 4 1 9 = 36 ∧
    nT 0 4 1 10 = 44 ∧
    nQ2 0 4 1 = 0 ∧
    nQ1 0 4 1 = 16 ∧
    nQ0 0 4 1 = 84 ∧
    nR1 0 4 1 = 0 ∧
    nR0 0 4 1 = 156) :=
  ⟨by decide +kernel⟩

theorem bad_count041 : nB 0 4 1 = 0 :=
  (sel1 slice041)

/-- All the finite checks for the patterns whose first three counts are 0, 4 and 2, in
one pass. A definition, so that these checks are done one after another. -/
def slice042 : PLift (
    nB 0 4 2 = 0 ∧
    nT 0 4 2 4 = 0 ∧
    nT 0 4 2 5 = 0 ∧
    nT 0 4 2 6 = 1 ∧
    nT 0 4 2 7 = 5 ∧
    nT 0 4 2 8 = 10 ∧
    nT 0 4 2 9 = 13 ∧
    nT 0 4 2 10 = 16 ∧
    nQ2 0 4 2 = 0 ∧
    nQ1 0 4 2 = 6 ∧
    nQ0 0 4 2 = 36 ∧
    nR1 0 4 2 = 0 ∧
    nR0 0 4 2 = 64) :=
  ⟨by decide +kernel⟩

theorem bad_count042 : nB 0 4 2 = 0 :=
  (sel1 slice042)

/-- All the finite checks for the patterns whose first three counts are 0, 4 and 3, in
one pass. A definition, so that these checks are done one after another. -/
def slice043 : PLift (
    nB 0 4 3 = 0 ∧
    nT 0 4 3 4 = 0 ∧
    nT 0 4 3 5 = 0 ∧
    nT 0 4 3 6 = 0 ∧
    nT 0 4 3 7 = 1 ∧
    nT 0 4 3 8 = 3 ∧
    nT 0 4 3 9 = 4 ∧
    nT 0 4 3 10 = 4 ∧
    nQ2 0 4 3 = 0 ∧
    nQ1 0 4 3 = 0 ∧
    nQ0 0 4 3 = 8 ∧
    nR1 0 4 3 = 0 ∧
    nR0 0 4 3 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count043 : nB 0 4 3 = 0 :=
  (sel1 slice043)

/-- All the finite checks for the patterns whose first three counts are 0, 4 and 4, in
one pass. A definition, so that these checks are done one after another. -/
def slice044 : PLift (
    nB 0 4 4 = 0 ∧
    nT 0 4 4 4 = 0 ∧
    nT 0 4 4 5 = 0 ∧
    nT 0 4 4 6 = 0 ∧
    nT 0 4 4 7 = 0 ∧
    nT 0 4 4 8 = 1 ∧
    nT 0 4 4 9 = 4 ∧
    nT 0 4 4 10 = 8 ∧
    nQ2 0 4 4 = 0 ∧
    nQ1 0 4 4 = 8 ∧
    nQ0 0 4 4 = 8 ∧
    nR1 0 4 4 = 0 ∧
    nR0 0 4 4 = 72) :=
  ⟨by decide +kernel⟩

theorem bad_count044 : nB 0 4 4 = 0 :=
  (sel1 slice044)

/-- All the finite checks for the patterns whose first three counts are 1, 0 and 0, in
one pass. A definition, so that these checks are done one after another. -/
def slice100 : PLift (
    nB 1 0 0 = 0 ∧
    nT 1 0 0 4 = 20 ∧
    nT 1 0 0 5 = 35 ∧
    nT 1 0 0 6 = 47 ∧
    nT 1 0 0 7 = 55 ∧
    nT 1 0 0 8 = 64 ∧
    nT 1 0 0 9 = 73 ∧
    nT 1 0 0 10 = 82 ∧
    nQ2 1 0 0 = 0 ∧
    nQ1 1 0 0 = 18 ∧
    nQ0 1 0 0 = 152 ∧
    nR1 1 0 0 = 0 ∧
    nR0 1 0 0 = 168) :=
  ⟨by decide +kernel⟩

theorem bad_count100 : nB 1 0 0 = 0 :=
  (sel1 slice100)

/-- All the finite checks for the patterns whose first three counts are 1, 0 and 1, in
one pass. A definition, so that these checks are done one after another. -/
def slice101 : PLift (
    nB 1 0 1 = 0 ∧
    nT 1 0 1 4 = 10 ∧
    nT 1 0 1 5 = 20 ∧
    nT 1 0 1 6 = 24 ∧
    nT 1 0 1 7 = 27 ∧
    nT 1 0 1 8 = 31 ∧
    nT 1 0 1 9 = 35 ∧
    nT 1 0 1 10 = 39 ∧
    nQ2 1 0 1 = 0 ∧
    nQ1 1 0 1 = 8 ∧
    nQ0 1 0 1 = 80 ∧
    nR1 1 0 1 = 0 ∧
    nR0 1 0 1 = 82) :=
  ⟨by decide +kernel⟩

theorem bad_count101 : nB 1 0 1 = 0 :=
  (sel1 slice101)

/-- All the finite checks for the patterns whose first three counts are 1, 0 and 2, in
one pass. A definition, so that these checks are done one after another. -/
def slice102 : PLift (
    nB 1 0 2 = 0 ∧
    nT 1 0 2 4 = 4 ∧
    nT 1 0 2 5 = 10 ∧
    nT 1 0 2 6 = 16 ∧
    nT 1 0 2 7 = 12 ∧
    nT 1 0 2 8 = 11 ∧
    nT 1 0 2 9 = 11 ∧
    nT 1 0 2 10 = 11 ∧
    nQ2 1 0 2 = 0 ∧
    nQ1 1 0 2 = 0 ∧
    nQ0 1 0 2 = 22 ∧
    nR1 1 0 2 = 0 ∧
    nR0 1 0 2 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count102 : nB 1 0 2 = 0 :=
  (sel1 slice102)

/-- All the finite checks for the patterns whose first three counts are 1, 0 and 3, in
one pass. A definition, so that these checks are done one after another. -/
def slice103 : PLift (
    nB 1 0 3 = 0 ∧
    nT 1 0 3 4 = 1 ∧
    nT 1 0 3 5 = 4 ∧
    nT 1 0 3 6 = 9 ∧
    nT 1 0 3 7 = 11 ∧
    nT 1 0 3 8 = 8 ∧
    nT 1 0 3 9 = 7 ∧
    nT 1 0 3 10 = 7 ∧
    nQ2 1 0 3 = 0 ∧
    nQ1 1 0 3 = 0 ∧
    nQ0 1 0 3 = 14 ∧
    nR1 1 0 3 = 0 ∧
    nR0 1 0 3 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count103 : nB 1 0 3 = 0 :=
  (sel1 slice103)

/-- All the finite checks for the patterns whose first three counts are 1, 0 and 4, in
one pass. A definition, so that these checks are done one after another. -/
def slice104 : PLift (
    nB 1 0 4 = 0 ∧
    nT 1 0 4 4 = 0 ∧
    nT 1 0 4 5 = 1 ∧
    nT 1 0 4 6 = 5 ∧
    nT 1 0 4 7 = 14 ∧
    nT 1 0 4 8 = 25 ∧
    nT 1 0 4 9 = 33 ∧
    nT 1 0 4 10 = 40 ∧
    nQ2 1 0 4 = 0 ∧
    nQ1 1 0 4 = 14 ∧
    nQ0 1 0 4 = 72 ∧
    nR1 1 0 4 = 0 ∧
    nR0 1 0 4 = 132) :=
  ⟨by decide +kernel⟩

theorem bad_count104 : nB 1 0 4 = 0 :=
  (sel1 slice104)

/-- All the finite checks for the patterns whose first three counts are 1, 1 and 0, in
one pass. A definition, so that these checks are done one after another. -/
def slice110 : PLift (
    nB 1 1 0 = 0 ∧
    nT 1 1 0 4 = 10 ∧
    nT 1 1 0 5 = 20 ∧
    nT 1 1 0 6 = 24 ∧
    nT 1 1 0 7 = 26 ∧
    nT 1 1 0 8 = 28 ∧
    nT 1 1 0 9 = 30 ∧
    nT 1 1 0 10 = 32 ∧
    nQ2 1 1 0 = 0 ∧
    nQ1 1 1 0 = 4 ∧
    nQ0 1 1 0 = 64 ∧
    nR1 1 1 0 = 0 ∧
    nR0 1 1 0 = 40) :=
  ⟨by decide +kernel⟩

theorem bad_count110 : nB 1 1 0 = 0 :=
  (sel1 slice110)

/-- All the finite checks for the patterns whose first three counts are 1, 1 and 1, in
one pass. A definition, so that these checks are done one after another. -/
def slice111 : PLift (
    nB 1 1 1 = 0 ∧
    nT 1 1 1 4 = 4 ∧
    nT 1 1 1 5 = 10 ∧
    nT 1 1 1 6 = 9 ∧
    nT 1 1 1 7 = 6 ∧
    nT 1 1 1 8 = 6 ∧
    nT 1 1 1 9 = 6 ∧
    nT 1 1 1 10 = 6 ∧
    nQ2 1 1 1 = 0 ∧
    nQ1 1 1 1 = 0 ∧
    nQ0 1 1 1 = 12 ∧
    nR1 1 1 1 = 0 ∧
    nR0 1 1 1 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count111 : nB 1 1 1 = 0 :=
  (sel1 slice111)

/-- All the finite checks for the patterns whose first three counts are 1, 1 and 2, in
one pass. A definition, so that these checks are done one after another. -/
def slice112 : PLift (
    nB 1 1 2 = 0 ∧
    nT 1 1 2 4 = 1 ∧
    nT 1 1 2 5 = 4 ∧
    nT 1 1 2 6 = 4 ∧
    nT 1 1 2 7 = 2 ∧
    nT 1 1 2 8 = 2 ∧
    nT 1 1 2 9 = 2 ∧
    nT 1 1 2 10 = 2 ∧
    nQ2 1 1 2 = 0 ∧
    nQ1 1 1 2 = 0 ∧
    nQ0 1 1 2 = 4 ∧
    nR1 1 1 2 = 0 ∧
    nR0 1 1 2 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count112 : nB 1 1 2 = 0 :=
  (sel1 slice112)

/-- All the finite checks for the patterns whose first three counts are 1, 1 and 3, in
one pass. A definition, so that these checks are done one after another. -/
def slice113 : PLift (
    nB 1 1 3 = 0 ∧
    nT 1 1 3 4 = 0 ∧
    nT 1 1 3 5 = 1 ∧
    nT 1 1 3 6 = 4 ∧
    nT 1 1 3 7 = 3 ∧
    nT 1 1 3 8 = 2 ∧
    nT 1 1 3 9 = 2 ∧
    nT 1 1 3 10 = 2 ∧
    nQ2 1 1 3 = 0 ∧
    nQ1 1 1 3 = 0 ∧
    nQ0 1 1 3 = 4 ∧
    nR1 1 1 3 = 0 ∧
    nR0 1 1 3 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count113 : nB 1 1 3 = 0 :=
  (sel1 slice113)

/-- All the finite checks for the patterns whose first three counts are 1, 1 and 4, in
one pass. A definition, so that these checks are done one after another. -/
def slice114 : PLift (
    nB 1 1 4 = 0 ∧
    nT 1 1 4 4 = 0 ∧
    nT 1 1 4 5 = 0 ∧
    nT 1 1 4 6 = 1 ∧
    nT 1 1 4 7 = 5 ∧
    nT 1 1 4 8 = 8 ∧
    nT 1 1 4 9 = 10 ∧
    nT 1 1 4 10 = 12 ∧
    nQ2 1 1 4 = 0 ∧
    nQ1 1 1 4 = 4 ∧
    nQ0 1 1 4 = 26 ∧
    nR1 1 1 4 = 0 ∧
    nR0 1 1 4 = 42) :=
  ⟨by decide +kernel⟩

theorem bad_count114 : nB 1 1 4 = 0 :=
  (sel1 slice114)

/-- All the finite checks for the patterns whose first three counts are 1, 2 and 0, in
one pass. A definition, so that these checks are done one after another. -/
def slice120 : PLift (
    nB 1 2 0 = 0 ∧
    nT 1 2 0 4 = 4 ∧
    nT 1 2 0 5 = 10 ∧
    nT 1 2 0 6 = 16 ∧
    nT 1 2 0 7 = 14 ∧
    nT 1 2 0 8 = 14 ∧
    nT 1 2 0 9 = 14 ∧
    nT 1 2 0 10 = 14 ∧
    nQ2 1 2 0 = 0 ∧
    nQ1 1 2 0 = 0 ∧
    nQ0 1 2 0 = 28 ∧
    nR1 1 2 0 = 0 ∧
    nR0 1 2 0 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count120 : nB 1 2 0 = 0 :=
  (sel1 slice120)

/-- All the finite checks for the patterns whose first three counts are 1, 2 and 1, in
one pass. A definition, so that these checks are done one after another. -/
def slice121 : PLift (
    nB 1 2 1 = 0 ∧
    nT 1 2 1 4 = 1 ∧
    nT 1 2 1 5 = 4 ∧
    nT 1 2 1 6 = 4 ∧
    nT 1 2 1 7 = 0 ∧
    nT 1 2 1 8 = 0 ∧
    nT 1 2 1 9 = 0 ∧
    nT 1 2 1 10 = 0 ∧
    nQ2 1 2 1 = 0 ∧
    nQ1 1 2 1 = 0 ∧
    nQ0 1 2 1 = 0 ∧
    nR1 1 2 1 = 0 ∧
    nR0 1 2 1 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count121 : nB 1 2 1 = 0 :=
  (sel1 slice121)

/-- All the finite checks for the patterns whose first three counts are 1, 2 and 2, in
one pass. A definition, so that these checks are done one after another. -/
def slice122 : PLift (
    nB 1 2 2 = 0 ∧
    nT 1 2 2 4 = 0 ∧
    nT 1 2 2 5 = 1 ∧
    nT 1 2 2 6 = 2 ∧
    nT 1 2 2 7 = 1 ∧
    nT 1 2 2 8 = 0 ∧
    nT 1 2 2 9 = 0 ∧
    nT 1 2 2 10 = 0 ∧
    nQ2 1 2 2 = 0 ∧
    nQ1 1 2 2 = 0 ∧
    nQ0 1 2 2 = 0 ∧
    nR1 1 2 2 = 0 ∧
    nR0 1 2 2 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count122 : nB 1 2 2 = 0 :=
  (sel1 slice122)

/-- All the finite checks for the patterns whose first three counts are 1, 2 and 3, in
one pass. A definition, so that these checks are done one after another. -/
def slice123 : PLift (
    nB 1 2 3 = 0 ∧
    nT 1 2 3 4 = 0 ∧
    nT 1 2 3 5 = 0 ∧
    nT 1 2 3 6 = 1 ∧
    nT 1 2 3 7 = 2 ∧
    nT 1 2 3 8 = 0 ∧
    nT 1 2 3 9 = 0 ∧
    nT 1 2 3 10 = 0 ∧
    nQ2 1 2 3 = 0 ∧
    nQ1 1 2 3 = 0 ∧
    nQ0 1 2 3 = 0 ∧
    nR1 1 2 3 = 0 ∧
    nR0 1 2 3 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count123 : nB 1 2 3 = 0 :=
  (sel1 slice123)

/-- All the finite checks for the patterns whose first three counts are 1, 2 and 4, in
one pass. A definition, so that these checks are done one after another. -/
def slice124 : PLift (
    nB 1 2 4 = 0 ∧
    nT 1 2 4 4 = 0 ∧
    nT 1 2 4 5 = 0 ∧
    nT 1 2 4 6 = 0 ∧
    nT 1 2 4 7 = 1 ∧
    nT 1 2 4 8 = 3 ∧
    nT 1 2 4 9 = 3 ∧
    nT 1 2 4 10 = 3 ∧
    nQ2 1 2 4 = 0 ∧
    nQ1 1 2 4 = 0 ∧
    nQ0 1 2 4 = 6 ∧
    nR1 1 2 4 = 0 ∧
    nR0 1 2 4 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count124 : nB 1 2 4 = 0 :=
  (sel1 slice124)

/-- All the finite checks for the patterns whose first three counts are 1, 3 and 0, in
one pass. A definition, so that these checks are done one after another. -/
def slice130 : PLift (
    nB 1 3 0 = 0 ∧
    nT 1 3 0 4 = 1 ∧
    nT 1 3 0 5 = 4 ∧
    nT 1 3 0 6 = 9 ∧
    nT 1 3 0 7 = 10 ∧
    nT 1 3 0 8 = 9 ∧
    nT 1 3 0 9 = 9 ∧
    nT 1 3 0 10 = 9 ∧
    nQ2 1 3 0 = 0 ∧
    nQ1 1 3 0 = 0 ∧
    nQ0 1 3 0 = 18 ∧
    nR1 1 3 0 = 0 ∧
    nR0 1 3 0 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count130 : nB 1 3 0 = 0 :=
  (sel1 slice130)

/-- All the finite checks for the patterns whose first three counts are 1, 3 and 1, in
one pass. A definition, so that these checks are done one after another. -/
def slice131 : PLift (
    nB 1 3 1 = 0 ∧
    nT 1 3 1 4 = 0 ∧
    nT 1 3 1 5 = 1 ∧
    nT 1 3 1 6 = 4 ∧
    nT 1 3 1 7 = 4 ∧
    nT 1 3 1 8 = 0 ∧
    nT 1 3 1 9 = 0 ∧
    nT 1 3 1 10 = 0 ∧
    nQ2 1 3 1 = 0 ∧
    nQ1 1 3 1 = 0 ∧
    nQ0 1 3 1 = 0 ∧
    nR1 1 3 1 = 0 ∧
    nR0 1 3 1 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count131 : nB 1 3 1 = 0 :=
  (sel1 slice131)

/-- All the finite checks for the patterns whose first three counts are 1, 3 and 2, in
one pass. A definition, so that these checks are done one after another. -/
def slice132 : PLift (
    nB 1 3 2 = 0 ∧
    nT 1 3 2 4 = 0 ∧
    nT 1 3 2 5 = 0 ∧
    nT 1 3 2 6 = 1 ∧
    nT 1 3 2 7 = 2 ∧
    nT 1 3 2 8 = 1 ∧
    nT 1 3 2 9 = 0 ∧
    nT 1 3 2 10 = 0 ∧
    nQ2 1 3 2 = 0 ∧
    nQ1 1 3 2 = 0 ∧
    nQ0 1 3 2 = 0 ∧
    nR1 1 3 2 = 0 ∧
    nR0 1 3 2 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count132 : nB 1 3 2 = 0 :=
  (sel1 slice132)

/-- All the finite checks for the patterns whose first three counts are 1, 3 and 3, in
one pass. A definition, so that these checks are done one after another. -/
def slice133 : PLift (
    nB 1 3 3 = 0 ∧
    nT 1 3 3 4 = 0 ∧
    nT 1 3 3 5 = 0 ∧
    nT 1 3 3 6 = 0 ∧
    nT 1 3 3 7 = 1 ∧
    nT 1 3 3 8 = 2 ∧
    nT 1 3 3 9 = 0 ∧
    nT 1 3 3 10 = 0 ∧
    nQ2 1 3 3 = 0 ∧
    nQ1 1 3 3 = 0 ∧
    nQ0 1 3 3 = 0 ∧
    nR1 1 3 3 = 0 ∧
    nR0 1 3 3 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count133 : nB 1 3 3 = 0 :=
  (sel1 slice133)

/-- All the finite checks for the patterns whose first three counts are 1, 3 and 4, in
one pass. A definition, so that these checks are done one after another. -/
def slice134 : PLift (
    nB 1 3 4 = 0 ∧
    nT 1 3 4 4 = 0 ∧
    nT 1 3 4 5 = 0 ∧
    nT 1 3 4 6 = 0 ∧
    nT 1 3 4 7 = 0 ∧
    nT 1 3 4 8 = 1 ∧
    nT 1 3 4 9 = 3 ∧
    nT 1 3 4 10 = 3 ∧
    nQ2 1 3 4 = 0 ∧
    nQ1 1 3 4 = 0 ∧
    nQ0 1 3 4 = 6 ∧
    nR1 1 3 4 = 0 ∧
    nR0 1 3 4 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count134 : nB 1 3 4 = 0 :=
  (sel1 slice134)

/-- All the finite checks for the patterns whose first three counts are 1, 4 and 0, in
one pass. A definition, so that these checks are done one after another. -/
def slice140 : PLift (
    nB 1 4 0 = 0 ∧
    nT 1 4 0 4 = 0 ∧
    nT 1 4 0 5 = 1 ∧
    nT 1 4 0 6 = 5 ∧
    nT 1 4 0 7 = 14 ∧
    nT 1 4 0 8 = 24 ∧
    nT 1 4 0 9 = 33 ∧
    nT 1 4 0 10 = 42 ∧
    nQ2 1 4 0 = 0 ∧
    nQ1 1 4 0 = 18 ∧
    nQ0 1 4 0 = 78 ∧
    nR1 1 4 0 = 0 ∧
    nR0 1 4 0 = 174) :=
  ⟨by decide +kernel⟩

theorem bad_count140 : nB 1 4 0 = 0 :=
  (sel1 slice140)

/-- All the finite checks for the patterns whose first three counts are 1, 4 and 1, in
one pass. A definition, so that these checks are done one after another. -/
def slice141 : PLift (
    nB 1 4 1 = 0 ∧
    nT 1 4 1 4 = 0 ∧
    nT 1 4 1 5 = 0 ∧
    nT 1 4 1 6 = 1 ∧
    nT 1 4 1 7 = 5 ∧
    nT 1 4 1 8 = 9 ∧
    nT 1 4 1 9 = 9 ∧
    nT 1 4 1 10 = 9 ∧
    nQ2 1 4 1 = 0 ∧
    nQ1 1 4 1 = 0 ∧
    nQ0 1 4 1 = 18 ∧
    nR1 1 4 1 = 0 ∧
    nR0 1 4 1 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count141 : nB 1 4 1 = 0 :=
  (sel1 slice141)

/-- All the finite checks for the patterns whose first three counts are 1, 4 and 2, in
one pass. A definition, so that these checks are done one after another. -/
def slice142 : PLift (
    nB 1 4 2 = 0 ∧
    nT 1 4 2 4 = 0 ∧
    nT 1 4 2 5 = 0 ∧
    nT 1 4 2 6 = 0 ∧
    nT 1 4 2 7 = 1 ∧
    nT 1 4 2 8 = 3 ∧
    nT 1 4 2 9 = 4 ∧
    nT 1 4 2 10 = 4 ∧
    nQ2 1 4 2 = 0 ∧
    nQ1 1 4 2 = 0 ∧
    nQ0 1 4 2 = 8 ∧
    nR1 1 4 2 = 0 ∧
    nR0 1 4 2 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count142 : nB 1 4 2 = 0 :=
  (sel1 slice142)

/-- All the finite checks for the patterns whose first three counts are 1, 4 and 3, in
one pass. A definition, so that these checks are done one after another. -/
def slice143 : PLift (
    nB 1 4 3 = 0 ∧
    nT 1 4 3 4 = 0 ∧
    nT 1 4 3 5 = 0 ∧
    nT 1 4 3 6 = 0 ∧
    nT 1 4 3 7 = 0 ∧
    nT 1 4 3 8 = 1 ∧
    nT 1 4 3 9 = 3 ∧
    nT 1 4 3 10 = 3 ∧
    nQ2 1 4 3 = 0 ∧
    nQ1 1 4 3 = 0 ∧
    nQ0 1 4 3 = 6 ∧
    nR1 1 4 3 = 0 ∧
    nR0 1 4 3 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count143 : nB 1 4 3 = 0 :=
  (sel1 slice143)

/-- All the finite checks for the patterns whose first three counts are 1, 4 and 4, in
one pass. A definition, so that these checks are done one after another. -/
def slice144 : PLift (
    nB 1 4 4 = 0 ∧
    nT 1 4 4 4 = 0 ∧
    nT 1 4 4 5 = 0 ∧
    nT 1 4 4 6 = 0 ∧
    nT 1 4 4 7 = 0 ∧
    nT 1 4 4 8 = 0 ∧
    nT 1 4 4 9 = 1 ∧
    nT 1 4 4 10 = 4 ∧
    nQ2 1 4 4 = 0 ∧
    nQ1 1 4 4 = 6 ∧
    nQ0 1 4 4 = 6 ∧
    nR1 1 4 4 = 0 ∧
    nR0 1 4 4 = 58) :=
  ⟨by decide +kernel⟩

theorem bad_count144 : nB 1 4 4 = 0 :=
  (sel1 slice144)

/-- All the finite checks for the patterns whose first three counts are 2, 0 and 0, in
one pass. A definition, so that these checks are done one after another. -/
def slice200 : PLift (
    nB 2 0 0 = 0 ∧
    nT 2 0 0 4 = 10 ∧
    nT 2 0 0 5 = 20 ∧
    nT 2 0 0 6 = 29 ∧
    nT 2 0 0 7 = 32 ∧
    nT 2 0 0 8 = 34 ∧
    nT 2 0 0 9 = 37 ∧
    nT 2 0 0 10 = 40 ∧
    nQ2 2 0 0 = 0 ∧
    nQ1 2 0 0 = 6 ∧
    nQ0 2 0 0 = 80 ∧
    nR1 2 0 0 = 0 ∧
    nR0 2 0 0 = 60) :=
  ⟨by decide +kernel⟩

theorem bad_count200 : nB 2 0 0 = 0 :=
  (sel1 slice200)

/-- All the finite checks for the patterns whose first three counts are 2, 0 and 1, in
one pass. A definition, so that these checks are done one after another. -/
def slice201 : PLift (
    nB 2 0 1 = 0 ∧
    nT 2 0 1 4 = 4 ∧
    nT 2 0 1 5 = 10 ∧
    nT 2 0 1 6 = 18 ∧
    nT 2 0 1 7 = 16 ∧
    nT 2 0 1 8 = 16 ∧
    nT 2 0 1 9 = 16 ∧
    nT 2 0 1 10 = 16 ∧
    nQ2 2 0 1 = 0 ∧
    nQ1 2 0 1 = 0 ∧
    nQ0 2 0 1 = 32 ∧
    nR1 2 0 1 = 0 ∧
    nR0 2 0 1 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count201 : nB 2 0 1 = 0 :=
  (sel1 slice201)

/-- All the finite checks for the patterns whose first three counts are 2, 0 and 2, in
one pass. A definition, so that these checks are done one after another. -/
def slice202 : PLift (
    nB 2 0 2 = 0 ∧
    nT 2 0 2 4 = 1 ∧
    nT 2 0 2 5 = 4 ∧
    nT 2 0 2 6 = 7 ∧
    nT 2 0 2 7 = 5 ∧
    nT 2 0 2 8 = 2 ∧
    nT 2 0 2 9 = 2 ∧
    nT 2 0 2 10 = 2 ∧
    nQ2 2 0 2 = 0 ∧
    nQ1 2 0 2 = 0 ∧
    nQ0 2 0 2 = 4 ∧
    nR1 2 0 2 = 0 ∧
    nR0 2 0 2 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count202 : nB 2 0 2 = 0 :=
  (sel1 slice202)

/-- All the finite checks for the patterns whose first three counts are 2, 0 and 3, in
one pass. A definition, so that these checks are done one after another. -/
def slice203 : PLift (
    nB 2 0 3 = 0 ∧
    nT 2 0 3 4 = 0 ∧
    nT 2 0 3 5 = 1 ∧
    nT 2 0 3 6 = 4 ∧
    nT 2 0 3 7 = 6 ∧
    nT 2 0 3 8 = 3 ∧
    nT 2 0 3 9 = 1 ∧
    nT 2 0 3 10 = 1 ∧
    nQ2 2 0 3 = 0 ∧
    nQ1 2 0 3 = 0 ∧
    nQ0 2 0 3 = 2 ∧
    nR1 2 0 3 = 0 ∧
    nR0 2 0 3 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count203 : nB 2 0 3 = 0 :=
  (sel1 slice203)

/-- All the finite checks for the patterns whose first three counts are 2, 0 and 4, in
one pass. A definition, so that these checks are done one after another. -/
def slice204 : PLift (
    nB 2 0 4 = 0 ∧
    nT 2 0 4 4 = 0 ∧
    nT 2 0 4 5 = 0 ∧
    nT 2 0 4 6 = 1 ∧
    nT 2 0 4 7 = 5 ∧
    nT 2 0 4 8 = 11 ∧
    nT 2 0 4 9 = 14 ∧
    nT 2 0 4 10 = 15 ∧
    nQ2 2 0 4 = 0 ∧
    nQ1 2 0 4 = 2 ∧
    nQ0 2 0 4 = 30 ∧
    nR1 2 0 4 = 0 ∧
    nR0 2 0 4 = 20) :=
  ⟨by decide +kernel⟩

theorem bad_count204 : nB 2 0 4 = 0 :=
  (sel1 slice204)

/-- All the finite checks for the patterns whose first three counts are 2, 1 and 0, in
one pass. A definition, so that these checks are done one after another. -/
def slice210 : PLift (
    nB 2 1 0 = 0 ∧
    nT 2 1 0 4 = 4 ∧
    nT 2 1 0 5 = 10 ∧
    nT 2 1 0 6 = 18 ∧
    nT 2 1 0 7 = 17 ∧
    nT 2 1 0 8 = 17 ∧
    nT 2 1 0 9 = 17 ∧
    nT 2 1 0 10 = 17 ∧
    nQ2 2 1 0 = 0 ∧
    nQ1 2 1 0 = 0 ∧
    nQ0 2 1 0 = 34 ∧
    nR1 2 1 0 = 0 ∧
    nR0 2 1 0 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count210 : nB 2 1 0 = 0 :=
  (sel1 slice210)

/-- All the finite checks for the patterns whose first three counts are 2, 1 and 1, in
one pass. A definition, so that these checks are done one after another. -/
def slice211 : PLift (
    nB 2 1 1 = 0 ∧
    nT 2 1 1 4 = 1 ∧
    nT 2 1 1 5 = 4 ∧
    nT 2 1 1 6 = 7 ∧
    nT 2 1 1 7 = 6 ∧
    nT 2 1 1 8 = 3 ∧
    nT 2 1 1 9 = 3 ∧
    nT 2 1 1 10 = 3 ∧
    nQ2 2 1 1 = 0 ∧
    nQ1 2 1 1 = 0 ∧
    nQ0 2 1 1 = 6 ∧
    nR1 2 1 1 = 0 ∧
    nR0 2 1 1 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count211 : nB 2 1 1 = 0 :=
  (sel1 slice211)

/-- All the finite checks for the patterns whose first three counts are 2, 1 and 2, in
one pass. A definition, so that these checks are done one after another. -/
def slice212 : PLift (
    nB 2 1 2 = 0 ∧
    nT 2 1 2 4 = 0 ∧
    nT 2 1 2 5 = 1 ∧
    nT 2 1 2 6 = 3 ∧
    nT 2 1 2 7 = 1 ∧
    nT 2 1 2 8 = 0 ∧
    nT 2 1 2 9 = 0 ∧
    nT 2 1 2 10 = 0 ∧
    nQ2 2 1 2 = 0 ∧
    nQ1 2 1 2 = 0 ∧
    nQ0 2 1 2 = 0 ∧
    nR1 2 1 2 = 0 ∧
    nR0 2 1 2 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count212 : nB 2 1 2 = 0 :=
  (sel1 slice212)

/-- All the finite checks for the patterns whose first three counts are 2, 1 and 3, in
one pass. A definition, so that these checks are done one after another. -/
def slice213 : PLift (
    nB 2 1 3 = 0 ∧
    nT 2 1 3 4 = 0 ∧
    nT 2 1 3 5 = 0 ∧
    nT 2 1 3 6 = 1 ∧
    nT 2 1 3 7 = 2 ∧
    nT 2 1 3 8 = 1 ∧
    nT 2 1 3 9 = 0 ∧
    nT 2 1 3 10 = 0 ∧
    nQ2 2 1 3 = 0 ∧
    nQ1 2 1 3 = 0 ∧
    nQ0 2 1 3 = 0 ∧
    nR1 2 1 3 = 0 ∧
    nR0 2 1 3 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count213 : nB 2 1 3 = 0 :=
  (sel1 slice213)

/-- All the finite checks for the patterns whose first three counts are 2, 1 and 4, in
one pass. A definition, so that these checks are done one after another. -/
def slice214 : PLift (
    nB 2 1 4 = 0 ∧
    nT 2 1 4 4 = 0 ∧
    nT 2 1 4 5 = 0 ∧
    nT 2 1 4 6 = 0 ∧
    nT 2 1 4 7 = 1 ∧
    nT 2 1 4 8 = 3 ∧
    nT 2 1 4 9 = 4 ∧
    nT 2 1 4 10 = 4 ∧
    nQ2 2 1 4 = 0 ∧
    nQ1 2 1 4 = 0 ∧
    nQ0 2 1 4 = 8 ∧
    nR1 2 1 4 = 0 ∧
    nR0 2 1 4 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count214 : nB 2 1 4 = 0 :=
  (sel1 slice214)

/-- All the finite checks for the patterns whose first three counts are 2, 2 and 0, in
one pass. A definition, so that these checks are done one after another. -/
def slice220 : PLift (
    nB 2 2 0 = 0 ∧
    nT 2 2 0 4 = 1 ∧
    nT 2 2 0 5 = 4 ∧
    nT 2 2 0 6 = 7 ∧
    nT 2 2 0 7 = 5 ∧
    nT 2 2 0 8 = 3 ∧
    nT 2 2 0 9 = 3 ∧
    nT 2 2 0 10 = 3 ∧
    nQ2 2 2 0 = 0 ∧
    nQ1 2 2 0 = 0 ∧
    nQ0 2 2 0 = 6 ∧
    nR1 2 2 0 = 0 ∧
    nR0 2 2 0 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count220 : nB 2 2 0 = 0 :=
  (sel1 slice220)

/-- All the finite checks for the patterns whose first three counts are 2, 2 and 1, in
one pass. A definition, so that these checks are done one after another. -/
def slice221 : PLift (
    nB 2 2 1 = 0 ∧
    nT 2 2 1 4 = 0 ∧
    nT 2 2 1 5 = 1 ∧
    nT 2 2 1 6 = 3 ∧
    nT 2 2 1 7 = 1 ∧
    nT 2 2 1 8 = 0 ∧
    nT 2 2 1 9 = 0 ∧
    nT 2 2 1 10 = 0 ∧
    nQ2 2 2 1 = 0 ∧
    nQ1 2 2 1 = 0 ∧
    nQ0 2 2 1 = 0 ∧
    nR1 2 2 1 = 0 ∧
    nR0 2 2 1 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count221 : nB 2 2 1 = 0 :=
  (sel1 slice221)

/-- All the finite checks for the patterns whose first three counts are 2, 2 and 2, in
one pass. A definition, so that these checks are done one after another. -/
def slice222 : PLift (
    nB 2 2 2 = 0 ∧
    nT 2 2 2 4 = 0 ∧
    nT 2 2 2 5 = 0 ∧
    nT 2 2 2 6 = 1 ∧
    nT 2 2 2 7 = 1 ∧
    nT 2 2 2 8 = 0 ∧
    nT 2 2 2 9 = 0 ∧
    nT 2 2 2 10 = 0 ∧
    nQ2 2 2 2 = 0 ∧
    nQ1 2 2 2 = 0 ∧
    nQ0 2 2 2 = 0 ∧
    nR1 2 2 2 = 0 ∧
    nR0 2 2 2 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count222 : nB 2 2 2 = 0 :=
  (sel1 slice222)

/-- All the finite checks for the patterns whose first three counts are 2, 2 and 3, in
one pass. A definition, so that these checks are done one after another. -/
def slice223 : PLift (
    nB 2 2 3 = 0 ∧
    nT 2 2 3 4 = 0 ∧
    nT 2 2 3 5 = 0 ∧
    nT 2 2 3 6 = 0 ∧
    nT 2 2 3 7 = 1 ∧
    nT 2 2 3 8 = 0 ∧
    nT 2 2 3 9 = 0 ∧
    nT 2 2 3 10 = 0 ∧
    nQ2 2 2 3 = 0 ∧
    nQ1 2 2 3 = 0 ∧
    nQ0 2 2 3 = 0 ∧
    nR1 2 2 3 = 0 ∧
    nR0 2 2 3 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count223 : nB 2 2 3 = 0 :=
  (sel1 slice223)

/-- All the finite checks for the patterns whose first three counts are 2, 2 and 4, in
one pass. A definition, so that these checks are done one after another. -/
def slice224 : PLift (
    nB 2 2 4 = 0 ∧
    nT 2 2 4 4 = 0 ∧
    nT 2 2 4 5 = 0 ∧
    nT 2 2 4 6 = 0 ∧
    nT 2 2 4 7 = 0 ∧
    nT 2 2 4 8 = 1 ∧
    nT 2 2 4 9 = 1 ∧
    nT 2 2 4 10 = 1 ∧
    nQ2 2 2 4 = 0 ∧
    nQ1 2 2 4 = 0 ∧
    nQ0 2 2 4 = 2 ∧
    nR1 2 2 4 = 0 ∧
    nR0 2 2 4 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count224 : nB 2 2 4 = 0 :=
  (sel1 slice224)

/-- All the finite checks for the patterns whose first three counts are 2, 3 and 0, in
one pass. A definition, so that these checks are done one after another. -/
def slice230 : PLift (
    nB 2 3 0 = 0 ∧
    nT 2 3 0 4 = 0 ∧
    nT 2 3 0 5 = 1 ∧
    nT 2 3 0 6 = 4 ∧
    nT 2 3 0 7 = 5 ∧
    nT 2 3 0 8 = 2 ∧
    nT 2 3 0 9 = 1 ∧
    nT 2 3 0 10 = 1 ∧
    nQ2 2 3 0 = 0 ∧
    nQ1 2 3 0 = 0 ∧
    nQ0 2 3 0 = 2 ∧
    nR1 2 3 0 = 0 ∧
    nR0 2 3 0 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count230 : nB 2 3 0 = 0 :=
  (sel1 slice230)

/-- All the finite checks for the patterns whose first three counts are 2, 3 and 1, in
one pass. A definition, so that these checks are done one after another. -/
def slice231 : PLift (
    nB 2 3 1 = 0 ∧
    nT 2 3 1 4 = 0 ∧
    nT 2 3 1 5 = 0 ∧
    nT 2 3 1 6 = 1 ∧
    nT 2 3 1 7 = 3 ∧
    nT 2 3 1 8 = 1 ∧
    nT 2 3 1 9 = 0 ∧
    nT 2 3 1 10 = 0 ∧
    nQ2 2 3 1 = 0 ∧
    nQ1 2 3 1 = 0 ∧
    nQ0 2 3 1 = 0 ∧
    nR1 2 3 1 = 0 ∧
    nR0 2 3 1 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count231 : nB 2 3 1 = 0 :=
  (sel1 slice231)

/-- All the finite checks for the patterns whose first three counts are 2, 3 and 2, in
one pass. A definition, so that these checks are done one after another. -/
def slice232 : PLift (
    nB 2 3 2 = 0 ∧
    nT 2 3 2 4 = 0 ∧
    nT 2 3 2 5 = 0 ∧
    nT 2 3 2 6 = 0 ∧
    nT 2 3 2 7 = 1 ∧
    nT 2 3 2 8 = 1 ∧
    nT 2 3 2 9 = 0 ∧
    nT 2 3 2 10 = 0 ∧
    nQ2 2 3 2 = 0 ∧
    nQ1 2 3 2 = 0 ∧
    nQ0 2 3 2 = 0 ∧
    nR1 2 3 2 = 0 ∧
    nR0 2 3 2 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count232 : nB 2 3 2 = 0 :=
  (sel1 slice232)

/-- All the finite checks for the patterns whose first three counts are 2, 3 and 3, in
one pass. A definition, so that these checks are done one after another. -/
def slice233 : PLift (
    nB 2 3 3 = 0 ∧
    nT 2 3 3 4 = 0 ∧
    nT 2 3 3 5 = 0 ∧
    nT 2 3 3 6 = 0 ∧
    nT 2 3 3 7 = 0 ∧
    nT 2 3 3 8 = 1 ∧
    nT 2 3 3 9 = 0 ∧
    nT 2 3 3 10 = 0 ∧
    nQ2 2 3 3 = 0 ∧
    nQ1 2 3 3 = 0 ∧
    nQ0 2 3 3 = 0 ∧
    nR1 2 3 3 = 0 ∧
    nR0 2 3 3 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count233 : nB 2 3 3 = 0 :=
  (sel1 slice233)

/-- All the finite checks for the patterns whose first three counts are 2, 3 and 4, in
one pass. A definition, so that these checks are done one after another. -/
def slice234 : PLift (
    nB 2 3 4 = 0 ∧
    nT 2 3 4 4 = 0 ∧
    nT 2 3 4 5 = 0 ∧
    nT 2 3 4 6 = 0 ∧
    nT 2 3 4 7 = 0 ∧
    nT 2 3 4 8 = 0 ∧
    nT 2 3 4 9 = 1 ∧
    nT 2 3 4 10 = 1 ∧
    nQ2 2 3 4 = 0 ∧
    nQ1 2 3 4 = 0 ∧
    nQ0 2 3 4 = 2 ∧
    nR1 2 3 4 = 0 ∧
    nR0 2 3 4 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count234 : nB 2 3 4 = 0 :=
  (sel1 slice234)

/-- All the finite checks for the patterns whose first three counts are 2, 4 and 0, in
one pass. A definition, so that these checks are done one after another. -/
def slice240 : PLift (
    nB 2 4 0 = 0 ∧
    nT 2 4 0 4 = 0 ∧
    nT 2 4 0 5 = 0 ∧
    nT 2 4 0 6 = 1 ∧
    nT 2 4 0 7 = 5 ∧
    nT 2 4 0 8 = 10 ∧
    nT 2 4 0 9 = 12 ∧
    nT 2 4 0 10 = 13 ∧
    nQ2 2 4 0 = 0 ∧
    nQ1 2 4 0 = 2 ∧
    nQ0 2 4 0 = 26 ∧
    nR1 2 4 0 = 0 ∧
    nR0 2 4 0 = 20) :=
  ⟨by decide +kernel⟩

theorem bad_count240 : nB 2 4 0 = 0 :=
  (sel1 slice240)

/-- All the finite checks for the patterns whose first three counts are 2, 4 and 1, in
one pass. A definition, so that these checks are done one after another. -/
def slice241 : PLift (
    nB 2 4 1 = 0 ∧
    nT 2 4 1 4 = 0 ∧
    nT 2 4 1 5 = 0 ∧
    nT 2 4 1 6 = 0 ∧
    nT 2 4 1 7 = 1 ∧
    nT 2 4 1 8 = 4 ∧
    nT 2 4 1 9 = 5 ∧
    nT 2 4 1 10 = 5 ∧
    nQ2 2 4 1 = 0 ∧
    nQ1 2 4 1 = 0 ∧
    nQ0 2 4 1 = 10 ∧
    nR1 2 4 1 = 0 ∧
    nR0 2 4 1 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count241 : nB 2 4 1 = 0 :=
  (sel1 slice241)

/-- All the finite checks for the patterns whose first three counts are 2, 4 and 2, in
one pass. A definition, so that these checks are done one after another. -/
def slice242 : PLift (
    nB 2 4 2 = 0 ∧
    nT 2 4 2 4 = 0 ∧
    nT 2 4 2 5 = 0 ∧
    nT 2 4 2 6 = 0 ∧
    nT 2 4 2 7 = 0 ∧
    nT 2 4 2 8 = 1 ∧
    nT 2 4 2 9 = 2 ∧
    nT 2 4 2 10 = 2 ∧
    nQ2 2 4 2 = 0 ∧
    nQ1 2 4 2 = 0 ∧
    nQ0 2 4 2 = 4 ∧
    nR1 2 4 2 = 0 ∧
    nR0 2 4 2 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count242 : nB 2 4 2 = 0 :=
  (sel1 slice242)

/-- All the finite checks for the patterns whose first three counts are 2, 4 and 3, in
one pass. A definition, so that these checks are done one after another. -/
def slice243 : PLift (
    nB 2 4 3 = 0 ∧
    nT 2 4 3 4 = 0 ∧
    nT 2 4 3 5 = 0 ∧
    nT 2 4 3 6 = 0 ∧
    nT 2 4 3 7 = 0 ∧
    nT 2 4 3 8 = 0 ∧
    nT 2 4 3 9 = 1 ∧
    nT 2 4 3 10 = 1 ∧
    nQ2 2 4 3 = 0 ∧
    nQ1 2 4 3 = 0 ∧
    nQ0 2 4 3 = 2 ∧
    nR1 2 4 3 = 0 ∧
    nR0 2 4 3 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count243 : nB 2 4 3 = 0 :=
  (sel1 slice243)

/-- All the finite checks for the patterns whose first three counts are 2, 4 and 4, in
one pass. A definition, so that these checks are done one after another. -/
def slice244 : PLift (
    nB 2 4 4 = 0 ∧
    nT 2 4 4 4 = 0 ∧
    nT 2 4 4 5 = 0 ∧
    nT 2 4 4 6 = 0 ∧
    nT 2 4 4 7 = 0 ∧
    nT 2 4 4 8 = 0 ∧
    nT 2 4 4 9 = 0 ∧
    nT 2 4 4 10 = 1 ∧
    nQ2 2 4 4 = 0 ∧
    nQ1 2 4 4 = 2 ∧
    nQ0 2 4 4 = 2 ∧
    nR1 2 4 4 = 0 ∧
    nR0 2 4 4 = 20) :=
  ⟨by decide +kernel⟩

theorem bad_count244 : nB 2 4 4 = 0 :=
  (sel1 slice244)

/-- All the finite checks for the patterns whose first three counts are 3, 0 and 0, in
one pass. A definition, so that these checks are done one after another. -/
def slice300 : PLift (
    nB 3 0 0 = 0 ∧
    nT 3 0 0 4 = 4 ∧
    nT 3 0 0 5 = 10 ∧
    nT 3 0 0 6 = 20 ∧
    nT 3 0 0 7 = 29 ∧
    nT 3 0 0 8 = 32 ∧
    nT 3 0 0 9 = 34 ∧
    nT 3 0 0 10 = 37 ∧
    nQ2 3 0 0 = 0 ∧
    nQ1 3 0 0 = 6 ∧
    nQ0 3 0 0 = 80 ∧
    nR1 3 0 0 = 0 ∧
    nR0 3 0 0 = 66) :=
  ⟨by decide +kernel⟩

theorem bad_count300 : nB 3 0 0 = 0 :=
  (sel1 slice300)

/-- All the finite checks for the patterns whose first three counts are 3, 0 and 1, in
one pass. A definition, so that these checks are done one after another. -/
def slice301 : PLift (
    nB 3 0 1 = 0 ∧
    nT 3 0 1 4 = 1 ∧
    nT 3 0 1 5 = 4 ∧
    nT 3 0 1 6 = 10 ∧
    nT 3 0 1 7 = 18 ∧
    nT 3 0 1 8 = 16 ∧
    nT 3 0 1 9 = 16 ∧
    nT 3 0 1 10 = 16 ∧
    nQ2 3 0 1 = 0 ∧
    nQ1 3 0 1 = 0 ∧
    nQ0 3 0 1 = 32 ∧
    nR1 3 0 1 = 0 ∧
    nR0 3 0 1 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count301 : nB 3 0 1 = 0 :=
  (sel1 slice301)

/-- All the finite checks for the patterns whose first three counts are 3, 0 and 2, in
one pass. A definition, so that these checks are done one after another. -/
def slice302 : PLift (
    nB 3 0 2 = 0 ∧
    nT 3 0 2 4 = 0 ∧
    nT 3 0 2 5 = 1 ∧
    nT 3 0 2 6 = 4 ∧
    nT 3 0 2 7 = 7 ∧
    nT 3 0 2 8 = 5 ∧
    nT 3 0 2 9 = 2 ∧
    nT 3 0 2 10 = 2 ∧
    nQ2 3 0 2 = 0 ∧
    nQ1 3 0 2 = 0 ∧
    nQ0 3 0 2 = 4 ∧
    nR1 3 0 2 = 0 ∧
    nR0 3 0 2 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count302 : nB 3 0 2 = 0 :=
  (sel1 slice302)

/-- All the finite checks for the patterns whose first three counts are 3, 0 and 3, in
one pass. A definition, so that these checks are done one after another. -/
def slice303 : PLift (
    nB 3 0 3 = 0 ∧
    nT 3 0 3 4 = 0 ∧
    nT 3 0 3 5 = 0 ∧
    nT 3 0 3 6 = 1 ∧
    nT 3 0 3 7 = 4 ∧
    nT 3 0 3 8 = 6 ∧
    nT 3 0 3 9 = 3 ∧
    nT 3 0 3 10 = 1 ∧
    nQ2 3 0 3 = 0 ∧
    nQ1 3 0 3 = 0 ∧
    nQ0 3 0 3 = 2 ∧
    nR1 3 0 3 = 0 ∧
    nR0 3 0 3 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count303 : nB 3 0 3 = 0 :=
  (sel1 slice303)

/-- All the finite checks for the patterns whose first three counts are 3, 0 and 4, in
one pass. A definition, so that these checks are done one after another. -/
def slice304 : PLift (
    nB 3 0 4 = 0 ∧
    nT 3 0 4 4 = 0 ∧
    nT 3 0 4 5 = 0 ∧
    nT 3 0 4 6 = 0 ∧
    nT 3 0 4 7 = 1 ∧
    nT 3 0 4 8 = 5 ∧
    nT 3 0 4 9 = 11 ∧
    nT 3 0 4 10 = 14 ∧
    nQ2 3 0 4 = 0 ∧
    nQ1 3 0 4 = 2 ∧
    nQ0 3 0 4 = 30 ∧
    nR1 3 0 4 = 0 ∧
    nR0 3 0 4 = 22) :=
  ⟨by decide +kernel⟩

theorem bad_count304 : nB 3 0 4 = 0 :=
  (sel1 slice304)

/-- All the finite checks for the patterns whose first three counts are 3, 1 and 0, in
one pass. A definition, so that these checks are done one after another. -/
def slice310 : PLift (
    nB 3 1 0 = 0 ∧
    nT 3 1 0 4 = 1 ∧
    nT 3 1 0 5 = 4 ∧
    nT 3 1 0 6 = 10 ∧
    nT 3 1 0 7 = 18 ∧
    nT 3 1 0 8 = 17 ∧
    nT 3 1 0 9 = 17 ∧
    nT 3 1 0 10 = 17 ∧
    nQ2 3 1 0 = 0 ∧
    nQ1 3 1 0 = 0 ∧
    nQ0 3 1 0 = 34 ∧
    nR1 3 1 0 = 0 ∧
    nR0 3 1 0 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count310 : nB 3 1 0 = 0 :=
  (sel1 slice310)

/-- All the finite checks for the patterns whose first three counts are 3, 1 and 1, in
one pass. A definition, so that these checks are done one after another. -/
def slice311 : PLift (
    nB 3 1 1 = 0 ∧
    nT 3 1 1 4 = 0 ∧
    nT 3 1 1 5 = 1 ∧
    nT 3 1 1 6 = 4 ∧
    nT 3 1 1 7 = 7 ∧
    nT 3 1 1 8 = 6 ∧
    nT 3 1 1 9 = 3 ∧
    nT 3 1 1 10 = 3 ∧
    nQ2 3 1 1 = 0 ∧
    nQ1 3 1 1 = 0 ∧
    nQ0 3 1 1 = 6 ∧
    nR1 3 1 1 = 0 ∧
    nR0 3 1 1 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count311 : nB 3 1 1 = 0 :=
  (sel1 slice311)

/-- All the finite checks for the patterns whose first three counts are 3, 1 and 2, in
one pass. A definition, so that these checks are done one after another. -/
def slice312 : PLift (
    nB 3 1 2 = 0 ∧
    nT 3 1 2 4 = 0 ∧
    nT 3 1 2 5 = 0 ∧
    nT 3 1 2 6 = 1 ∧
    nT 3 1 2 7 = 3 ∧
    nT 3 1 2 8 = 1 ∧
    nT 3 1 2 9 = 0 ∧
    nT 3 1 2 10 = 0 ∧
    nQ2 3 1 2 = 0 ∧
    nQ1 3 1 2 = 0 ∧
    nQ0 3 1 2 = 0 ∧
    nR1 3 1 2 = 0 ∧
    nR0 3 1 2 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count312 : nB 3 1 2 = 0 :=
  (sel1 slice312)

/-- All the finite checks for the patterns whose first three counts are 3, 1 and 3, in
one pass. A definition, so that these checks are done one after another. -/
def slice313 : PLift (
    nB 3 1 3 = 0 ∧
    nT 3 1 3 4 = 0 ∧
    nT 3 1 3 5 = 0 ∧
    nT 3 1 3 6 = 0 ∧
    nT 3 1 3 7 = 1 ∧
    nT 3 1 3 8 = 2 ∧
    nT 3 1 3 9 = 1 ∧
    nT 3 1 3 10 = 0 ∧
    nQ2 3 1 3 = 0 ∧
    nQ1 3 1 3 = 0 ∧
    nQ0 3 1 3 = 0 ∧
    nR1 3 1 3 = 0 ∧
    nR0 3 1 3 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count313 : nB 3 1 3 = 0 :=
  (sel1 slice313)

/-- All the finite checks for the patterns whose first three counts are 3, 1 and 4, in
one pass. A definition, so that these checks are done one after another. -/
def slice314 : PLift (
    nB 3 1 4 = 0 ∧
    nT 3 1 4 4 = 0 ∧
    nT 3 1 4 5 = 0 ∧
    nT 3 1 4 6 = 0 ∧
    nT 3 1 4 7 = 0 ∧
    nT 3 1 4 8 = 1 ∧
    nT 3 1 4 9 = 3 ∧
    nT 3 1 4 10 = 4 ∧
    nQ2 3 1 4 = 0 ∧
    nQ1 3 1 4 = 0 ∧
    nQ0 3 1 4 = 8 ∧
    nR1 3 1 4 = 0 ∧
    nR0 3 1 4 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count314 : nB 3 1 4 = 0 :=
  (sel1 slice314)

/-- All the finite checks for the patterns whose first three counts are 3, 2 and 0, in
one pass. A definition, so that these checks are done one after another. -/
def slice320 : PLift (
    nB 3 2 0 = 0 ∧
    nT 3 2 0 4 = 0 ∧
    nT 3 2 0 5 = 1 ∧
    nT 3 2 0 6 = 4 ∧
    nT 3 2 0 7 = 7 ∧
    nT 3 2 0 8 = 5 ∧
    nT 3 2 0 9 = 3 ∧
    nT 3 2 0 10 = 3 ∧
    nQ2 3 2 0 = 0 ∧
    nQ1 3 2 0 = 0 ∧
    nQ0 3 2 0 = 6 ∧
    nR1 3 2 0 = 0 ∧
    nR0 3 2 0 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count320 : nB 3 2 0 = 0 :=
  (sel1 slice320)

/-- All the finite checks for the patterns whose first three counts are 3, 2 and 1, in
one pass. A definition, so that these checks are done one after another. -/
def slice321 : PLift (
    nB 3 2 1 = 0 ∧
    nT 3 2 1 4 = 0 ∧
    nT 3 2 1 5 = 0 ∧
    nT 3 2 1 6 = 1 ∧
    nT 3 2 1 7 = 3 ∧
    nT 3 2 1 8 = 1 ∧
    nT 3 2 1 9 = 0 ∧
    nT 3 2 1 10 = 0 ∧
    nQ2 3 2 1 = 0 ∧
    nQ1 3 2 1 = 0 ∧
    nQ0 3 2 1 = 0 ∧
    nR1 3 2 1 = 0 ∧
    nR0 3 2 1 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count321 : nB 3 2 1 = 0 :=
  (sel1 slice321)

/-- All the finite checks for the patterns whose first three counts are 3, 2 and 2, in
one pass. A definition, so that these checks are done one after another. -/
def slice322 : PLift (
    nB 3 2 2 = 0 ∧
    nT 3 2 2 4 = 0 ∧
    nT 3 2 2 5 = 0 ∧
    nT 3 2 2 6 = 0 ∧
    nT 3 2 2 7 = 1 ∧
    nT 3 2 2 8 = 1 ∧
    nT 3 2 2 9 = 0 ∧
    nT 3 2 2 10 = 0 ∧
    nQ2 3 2 2 = 0 ∧
    nQ1 3 2 2 = 0 ∧
    nQ0 3 2 2 = 0 ∧
    nR1 3 2 2 = 0 ∧
    nR0 3 2 2 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count322 : nB 3 2 2 = 0 :=
  (sel1 slice322)

/-- All the finite checks for the patterns whose first three counts are 3, 2 and 3, in
one pass. A definition, so that these checks are done one after another. -/
def slice323 : PLift (
    nB 3 2 3 = 0 ∧
    nT 3 2 3 4 = 0 ∧
    nT 3 2 3 5 = 0 ∧
    nT 3 2 3 6 = 0 ∧
    nT 3 2 3 7 = 0 ∧
    nT 3 2 3 8 = 1 ∧
    nT 3 2 3 9 = 0 ∧
    nT 3 2 3 10 = 0 ∧
    nQ2 3 2 3 = 0 ∧
    nQ1 3 2 3 = 0 ∧
    nQ0 3 2 3 = 0 ∧
    nR1 3 2 3 = 0 ∧
    nR0 3 2 3 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count323 : nB 3 2 3 = 0 :=
  (sel1 slice323)

/-- All the finite checks for the patterns whose first three counts are 3, 2 and 4, in
one pass. A definition, so that these checks are done one after another. -/
def slice324 : PLift (
    nB 3 2 4 = 0 ∧
    nT 3 2 4 4 = 0 ∧
    nT 3 2 4 5 = 0 ∧
    nT 3 2 4 6 = 0 ∧
    nT 3 2 4 7 = 0 ∧
    nT 3 2 4 8 = 0 ∧
    nT 3 2 4 9 = 1 ∧
    nT 3 2 4 10 = 1 ∧
    nQ2 3 2 4 = 0 ∧
    nQ1 3 2 4 = 0 ∧
    nQ0 3 2 4 = 2 ∧
    nR1 3 2 4 = 0 ∧
    nR0 3 2 4 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count324 : nB 3 2 4 = 0 :=
  (sel1 slice324)

/-- All the finite checks for the patterns whose first three counts are 3, 3 and 0, in
one pass. A definition, so that these checks are done one after another. -/
def slice330 : PLift (
    nB 3 3 0 = 0 ∧
    nT 3 3 0 4 = 0 ∧
    nT 3 3 0 5 = 0 ∧
    nT 3 3 0 6 = 1 ∧
    nT 3 3 0 7 = 4 ∧
    nT 3 3 0 8 = 5 ∧
    nT 3 3 0 9 = 2 ∧
    nT 3 3 0 10 = 1 ∧
    nQ2 3 3 0 = 0 ∧
    nQ1 3 3 0 = 0 ∧
    nQ0 3 3 0 = 2 ∧
    nR1 3 3 0 = 0 ∧
    nR0 3 3 0 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count330 : nB 3 3 0 = 0 :=
  (sel1 slice330)

/-- All the finite checks for the patterns whose first three counts are 3, 3 and 1, in
one pass. A definition, so that these checks are done one after another. -/
def slice331 : PLift (
    nB 3 3 1 = 0 ∧
    nT 3 3 1 4 = 0 ∧
    nT 3 3 1 5 = 0 ∧
    nT 3 3 1 6 = 0 ∧
    nT 3 3 1 7 = 1 ∧
    nT 3 3 1 8 = 3 ∧
    nT 3 3 1 9 = 1 ∧
    nT 3 3 1 10 = 0 ∧
    nQ2 3 3 1 = 0 ∧
    nQ1 3 3 1 = 0 ∧
    nQ0 3 3 1 = 0 ∧
    nR1 3 3 1 = 0 ∧
    nR0 3 3 1 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count331 : nB 3 3 1 = 0 :=
  (sel1 slice331)

/-- All the finite checks for the patterns whose first three counts are 3, 3 and 2, in
one pass. A definition, so that these checks are done one after another. -/
def slice332 : PLift (
    nB 3 3 2 = 0 ∧
    nT 3 3 2 4 = 0 ∧
    nT 3 3 2 5 = 0 ∧
    nT 3 3 2 6 = 0 ∧
    nT 3 3 2 7 = 0 ∧
    nT 3 3 2 8 = 1 ∧
    nT 3 3 2 9 = 1 ∧
    nT 3 3 2 10 = 0 ∧
    nQ2 3 3 2 = 0 ∧
    nQ1 3 3 2 = 0 ∧
    nQ0 3 3 2 = 0 ∧
    nR1 3 3 2 = 0 ∧
    nR0 3 3 2 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count332 : nB 3 3 2 = 0 :=
  (sel1 slice332)

/-- All the finite checks for the patterns whose first three counts are 3, 3 and 3, in
one pass. A definition, so that these checks are done one after another. -/
def slice333 : PLift (
    nB 3 3 3 = 0 ∧
    nT 3 3 3 4 = 0 ∧
    nT 3 3 3 5 = 0 ∧
    nT 3 3 3 6 = 0 ∧
    nT 3 3 3 7 = 0 ∧
    nT 3 3 3 8 = 0 ∧
    nT 3 3 3 9 = 1 ∧
    nT 3 3 3 10 = 0 ∧
    nQ2 3 3 3 = 0 ∧
    nQ1 3 3 3 = 0 ∧
    nQ0 3 3 3 = 0 ∧
    nR1 3 3 3 = 0 ∧
    nR0 3 3 3 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count333 : nB 3 3 3 = 0 :=
  (sel1 slice333)

/-- All the finite checks for the patterns whose first three counts are 3, 3 and 4, in
one pass. A definition, so that these checks are done one after another. -/
def slice334 : PLift (
    nB 3 3 4 = 0 ∧
    nT 3 3 4 4 = 0 ∧
    nT 3 3 4 5 = 0 ∧
    nT 3 3 4 6 = 0 ∧
    nT 3 3 4 7 = 0 ∧
    nT 3 3 4 8 = 0 ∧
    nT 3 3 4 9 = 0 ∧
    nT 3 3 4 10 = 1 ∧
    nQ2 3 3 4 = 0 ∧
    nQ1 3 3 4 = 0 ∧
    nQ0 3 3 4 = 2 ∧
    nR1 3 3 4 = 0 ∧
    nR0 3 3 4 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count334 : nB 3 3 4 = 0 :=
  (sel1 slice334)

/-- All the finite checks for the patterns whose first three counts are 3, 4 and 0, in
one pass. A definition, so that these checks are done one after another. -/
def slice340 : PLift (
    nB 3 4 0 = 0 ∧
    nT 3 4 0 4 = 0 ∧
    nT 3 4 0 5 = 0 ∧
    nT 3 4 0 6 = 0 ∧
    nT 3 4 0 7 = 1 ∧
    nT 3 4 0 8 = 5 ∧
    nT 3 4 0 9 = 10 ∧
    nT 3 4 0 10 = 12 ∧
    nQ2 3 4 0 = 0 ∧
    nQ1 3 4 0 = 2 ∧
    nQ0 3 4 0 = 26 ∧
    nR1 3 4 0 = 0 ∧
    nR0 3 4 0 = 22) :=
  ⟨by decide +kernel⟩

theorem bad_count340 : nB 3 4 0 = 0 :=
  (sel1 slice340)

/-- All the finite checks for the patterns whose first three counts are 3, 4 and 1, in
one pass. A definition, so that these checks are done one after another. -/
def slice341 : PLift (
    nB 3 4 1 = 0 ∧
    nT 3 4 1 4 = 0 ∧
    nT 3 4 1 5 = 0 ∧
    nT 3 4 1 6 = 0 ∧
    nT 3 4 1 7 = 0 ∧
    nT 3 4 1 8 = 1 ∧
    nT 3 4 1 9 = 4 ∧
    nT 3 4 1 10 = 5 ∧
    nQ2 3 4 1 = 0 ∧
    nQ1 3 4 1 = 0 ∧
    nQ0 3 4 1 = 10 ∧
    nR1 3 4 1 = 0 ∧
    nR0 3 4 1 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count341 : nB 3 4 1 = 0 :=
  (sel1 slice341)

/-- All the finite checks for the patterns whose first three counts are 3, 4 and 2, in
one pass. A definition, so that these checks are done one after another. -/
def slice342 : PLift (
    nB 3 4 2 = 0 ∧
    nT 3 4 2 4 = 0 ∧
    nT 3 4 2 5 = 0 ∧
    nT 3 4 2 6 = 0 ∧
    nT 3 4 2 7 = 0 ∧
    nT 3 4 2 8 = 0 ∧
    nT 3 4 2 9 = 1 ∧
    nT 3 4 2 10 = 2 ∧
    nQ2 3 4 2 = 0 ∧
    nQ1 3 4 2 = 0 ∧
    nQ0 3 4 2 = 4 ∧
    nR1 3 4 2 = 0 ∧
    nR0 3 4 2 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count342 : nB 3 4 2 = 0 :=
  (sel1 slice342)

/-- All the finite checks for the patterns whose first three counts are 3, 4 and 3, in
one pass. A definition, so that these checks are done one after another. -/
def slice343 : PLift (
    nB 3 4 3 = 0 ∧
    nT 3 4 3 4 = 0 ∧
    nT 3 4 3 5 = 0 ∧
    nT 3 4 3 6 = 0 ∧
    nT 3 4 3 7 = 0 ∧
    nT 3 4 3 8 = 0 ∧
    nT 3 4 3 9 = 0 ∧
    nT 3 4 3 10 = 1 ∧
    nQ2 3 4 3 = 0 ∧
    nQ1 3 4 3 = 0 ∧
    nQ0 3 4 3 = 2 ∧
    nR1 3 4 3 = 0 ∧
    nR0 3 4 3 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count343 : nB 3 4 3 = 0 :=
  (sel1 slice343)

/-- All the finite checks for the patterns whose first three counts are 3, 4 and 4, in
one pass. A definition, so that these checks are done one after another. -/
def slice344 : PLift (
    nB 3 4 4 = 0 ∧
    nT 3 4 4 4 = 0 ∧
    nT 3 4 4 5 = 0 ∧
    nT 3 4 4 6 = 0 ∧
    nT 3 4 4 7 = 0 ∧
    nT 3 4 4 8 = 0 ∧
    nT 3 4 4 9 = 0 ∧
    nT 3 4 4 10 = 0 ∧
    nQ2 3 4 4 = 0 ∧
    nQ1 3 4 4 = 2 ∧
    nQ0 3 4 4 = 2 ∧
    nR1 3 4 4 = 0 ∧
    nR0 3 4 4 = 22) :=
  ⟨by decide +kernel⟩

theorem bad_count344 : nB 3 4 4 = 0 :=
  (sel1 slice344)

/-- All the finite checks for the patterns whose first three counts are 4, 0 and 0, in
one pass. A definition, so that these checks are done one after another. -/
def slice400 : PLift (
    nB 4 0 0 = 0 ∧
    nT 4 0 0 4 = 0 ∧
    nT 4 0 0 5 = 4 ∧
    nT 4 0 0 6 = 10 ∧
    nT 4 0 0 7 = 23 ∧
    nT 4 0 0 8 = 39 ∧
    nT 4 0 0 9 = 55 ∧
    nT 4 0 0 10 = 70 ∧
    nQ2 4 0 0 = 0 ∧
    nQ1 4 0 0 = 30 ∧
    nQ0 4 0 0 = 130 ∧
    nR1 4 0 0 = 0 ∧
    nR0 4 0 0 = 290) :=
  ⟨by decide +kernel⟩

theorem bad_count400 : nB 4 0 0 = 0 :=
  (sel1 slice400)

/-- All the finite checks for the patterns whose first three counts are 4, 0 and 1, in
one pass. A definition, so that these checks are done one after another. -/
def slice401 : PLift (
    nB 4 0 1 = 0 ∧
    nT 4 0 1 4 = 0 ∧
    nT 4 0 1 5 = 1 ∧
    nT 4 0 1 6 = 5 ∧
    nT 4 0 1 7 = 15 ∧
    nT 4 0 1 8 = 31 ∧
    nT 4 0 1 9 = 45 ∧
    nT 4 0 1 10 = 59 ∧
    nQ2 4 0 1 = 0 ∧
    nQ1 4 0 1 = 28 ∧
    nQ0 4 0 1 = 118 ∧
    nR1 4 0 1 = 0 ∧
    nR0 4 0 1 = 280) :=
  ⟨by decide +kernel⟩

theorem bad_count401 : nB 4 0 1 = 0 :=
  (sel1 slice401)

/-- All the finite checks for the patterns whose first three counts are 4, 0 and 2, in
one pass. A definition, so that these checks are done one after another. -/
def slice402 : PLift (
    nB 4 0 2 = 0 ∧
    nT 4 0 2 4 = 0 ∧
    nT 4 0 2 5 = 0 ∧
    nT 4 0 2 6 = 0 ∧
    nT 4 0 2 7 = 3 ∧
    nT 4 0 2 8 = 8 ∧
    nT 4 0 2 9 = 12 ∧
    nT 4 0 2 10 = 13 ∧
    nQ2 4 0 2 = 0 ∧
    nQ1 4 0 2 = 2 ∧
    nQ0 4 0 2 = 28 ∧
    nR1 4 0 2 = 0 ∧
    nR0 4 0 2 = 22) :=
  ⟨by decide +kernel⟩

theorem bad_count402 : nB 4 0 2 = 0 :=
  (sel1 slice402)

/-- All the finite checks for the patterns whose first three counts are 4, 0 and 3, in
one pass. A definition, so that these checks are done one after another. -/
def slice403 : PLift (
    nB 4 0 3 = 0 ∧
    nT 4 0 3 4 = 0 ∧
    nT 4 0 3 5 = 0 ∧
    nT 4 0 3 6 = 0 ∧
    nT 4 0 3 7 = 0 ∧
    nT 4 0 3 8 = 2 ∧
    nT 4 0 3 9 = 6 ∧
    nT 4 0 3 10 = 8 ∧
    nQ2 4 0 3 = 0 ∧
    nQ1 4 0 3 = 0 ∧
    nQ0 4 0 3 = 16 ∧
    nR1 4 0 3 = 0 ∧
    nR0 4 0 3 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count403 : nB 4 0 3 = 0 :=
  (sel1 slice403)

/-- All the finite checks for the patterns whose first three counts are 4, 0 and 4, in
one pass. A definition, so that these checks are done one after another. -/
def slice404 : PLift (
    nB 4 0 4 = 0 ∧
    nT 4 0 4 4 = 0 ∧
    nT 4 0 4 5 = 0 ∧
    nT 4 0 4 6 = 0 ∧
    nT 4 0 4 7 = 0 ∧
    nT 4 0 4 8 = 0 ∧
    nT 4 0 4 9 = 2 ∧
    nT 4 0 4 10 = 8 ∧
    nQ2 4 0 4 = 0 ∧
    nQ1 4 0 4 = 16 ∧
    nQ0 4 0 4 = 16 ∧
    nR1 4 0 4 = 0 ∧
    nR0 4 0 4 = 160) :=
  ⟨by decide +kernel⟩

theorem bad_count404 : nB 4 0 4 = 0 :=
  (sel1 slice404)

/-- All the finite checks for the patterns whose first three counts are 4, 1 and 0, in
one pass. A definition, so that these checks are done one after another. -/
def slice410 : PLift (
    nB 4 1 0 = 0 ∧
    nT 4 1 0 4 = 0 ∧
    nT 4 1 0 5 = 1 ∧
    nT 4 1 0 6 = 5 ∧
    nT 4 1 0 7 = 14 ∧
    nT 4 1 0 8 = 28 ∧
    nT 4 1 0 9 = 41 ∧
    nT 4 1 0 10 = 54 ∧
    nQ2 4 1 0 = 0 ∧
    nQ1 4 1 0 = 26 ∧
    nQ0 4 1 0 = 110 ∧
    nR1 4 1 0 = 0 ∧
    nR0 4 1 0 = 262) :=
  ⟨by decide +kernel⟩

theorem bad_count410 : nB 4 1 0 = 0 :=
  (sel1 slice410)

/-- All the finite checks for the patterns whose first three counts are 4, 1 and 1, in
one pass. A definition, so that these checks are done one after another. -/
def slice411 : PLift (
    nB 4 1 1 = 0 ∧
    nT 4 1 1 4 = 0 ∧
    nT 4 1 1 5 = 0 ∧
    nT 4 1 1 6 = 1 ∧
    nT 4 1 1 7 = 5 ∧
    nT 4 1 1 8 = 12 ∧
    nT 4 1 1 9 = 18 ∧
    nT 4 1 1 10 = 21 ∧
    nQ2 4 1 1 = 0 ∧
    nQ1 4 1 1 = 6 ∧
    nQ0 4 1 1 = 44 ∧
    nR1 4 1 1 = 0 ∧
    nR0 4 1 1 = 62) :=
  ⟨by decide +kernel⟩

theorem bad_count411 : nB 4 1 1 = 0 :=
  (sel1 slice411)

/-- All the finite checks for the patterns whose first three counts are 4, 1 and 2, in
one pass. A definition, so that these checks are done one after another. -/
def slice412 : PLift (
    nB 4 1 2 = 0 ∧
    nT 4 1 2 4 = 0 ∧
    nT 4 1 2 5 = 0 ∧
    nT 4 1 2 6 = 0 ∧
    nT 4 1 2 7 = 1 ∧
    nT 4 1 2 8 = 4 ∧
    nT 4 1 2 9 = 5 ∧
    nT 4 1 2 10 = 5 ∧
    nQ2 4 1 2 = 0 ∧
    nQ1 4 1 2 = 0 ∧
    nQ0 4 1 2 = 10 ∧
    nR1 4 1 2 = 0 ∧
    nR0 4 1 2 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count412 : nB 4 1 2 = 0 :=
  (sel1 slice412)

/-- All the finite checks for the patterns whose first three counts are 4, 1 and 3, in
one pass. A definition, so that these checks are done one after another. -/
def slice413 : PLift (
    nB 4 1 3 = 0 ∧
    nT 4 1 3 4 = 0 ∧
    nT 4 1 3 5 = 0 ∧
    nT 4 1 3 6 = 0 ∧
    nT 4 1 3 7 = 0 ∧
    nT 4 1 3 8 = 1 ∧
    nT 4 1 3 9 = 3 ∧
    nT 4 1 3 10 = 4 ∧
    nQ2 4 1 3 = 0 ∧
    nQ1 4 1 3 = 0 ∧
    nQ0 4 1 3 = 8 ∧
    nR1 4 1 3 = 0 ∧
    nR0 4 1 3 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count413 : nB 4 1 3 = 0 :=
  (sel1 slice413)

/-- All the finite checks for the patterns whose first three counts are 4, 1 and 4, in
one pass. A definition, so that these checks are done one after another. -/
def slice414 : PLift (
    nB 4 1 4 = 0 ∧
    nT 4 1 4 4 = 0 ∧
    nT 4 1 4 5 = 0 ∧
    nT 4 1 4 6 = 0 ∧
    nT 4 1 4 7 = 0 ∧
    nT 4 1 4 8 = 0 ∧
    nT 4 1 4 9 = 1 ∧
    nT 4 1 4 10 = 4 ∧
    nQ2 4 1 4 = 0 ∧
    nQ1 4 1 4 = 8 ∧
    nQ0 4 1 4 = 8 ∧
    nR1 4 1 4 = 0 ∧
    nR0 4 1 4 = 80) :=
  ⟨by decide +kernel⟩

theorem bad_count414 : nB 4 1 4 = 0 :=
  (sel1 slice414)

/-- All the finite checks for the patterns whose first three counts are 4, 2 and 0, in
one pass. A definition, so that these checks are done one after another. -/
def slice420 : PLift (
    nB 4 2 0 = 0 ∧
    nT 4 2 0 4 = 0 ∧
    nT 4 2 0 5 = 0 ∧
    nT 4 2 0 6 = 0 ∧
    nT 4 2 0 7 = 4 ∧
    nT 4 2 0 8 = 10 ∧
    nT 4 2 0 9 = 14 ∧
    nT 4 2 0 10 = 16 ∧
    nQ2 4 2 0 = 0 ∧
    nQ1 4 2 0 = 4 ∧
    nQ0 4 2 0 = 36 ∧
    nR1 4 2 0 = 0 ∧
    nR0 4 2 0 = 44) :=
  ⟨by decide +kernel⟩

theorem bad_count420 : nB 4 2 0 = 0 :=
  (sel1 slice420)

/-- All the finite checks for the patterns whose first three counts are 4, 2 and 1, in
one pass. A definition, so that these checks are done one after another. -/
def slice421 : PLift (
    nB 4 2 1 = 0 ∧
    nT 4 2 1 4 = 0 ∧
    nT 4 2 1 5 = 0 ∧
    nT 4 2 1 6 = 0 ∧
    nT 4 2 1 7 = 0 ∧
    nT 4 2 1 8 = 2 ∧
    nT 4 2 1 9 = 3 ∧
    nT 4 2 1 10 = 3 ∧
    nQ2 4 2 1 = 0 ∧
    nQ1 4 2 1 = 0 ∧
    nQ0 4 2 1 = 6 ∧
    nR1 4 2 1 = 0 ∧
    nR0 4 2 1 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count421 : nB 4 2 1 = 0 :=
  (sel1 slice421)

/-- All the finite checks for the patterns whose first three counts are 4, 2 and 2, in
one pass. A definition, so that these checks are done one after another. -/
def slice422 : PLift (
    nB 4 2 2 = 0 ∧
    nT 4 2 2 4 = 0 ∧
    nT 4 2 2 5 = 0 ∧
    nT 4 2 2 6 = 0 ∧
    nT 4 2 2 7 = 0 ∧
    nT 4 2 2 8 = 0 ∧
    nT 4 2 2 9 = 1 ∧
    nT 4 2 2 10 = 1 ∧
    nQ2 4 2 2 = 0 ∧
    nQ1 4 2 2 = 0 ∧
    nQ0 4 2 2 = 2 ∧
    nR1 4 2 2 = 0 ∧
    nR0 4 2 2 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count422 : nB 4 2 2 = 0 :=
  (sel1 slice422)

/-- All the finite checks for the patterns whose first three counts are 4, 2 and 3, in
one pass. A definition, so that these checks are done one after another. -/
def slice423 : PLift (
    nB 4 2 3 = 0 ∧
    nT 4 2 3 4 = 0 ∧
    nT 4 2 3 5 = 0 ∧
    nT 4 2 3 6 = 0 ∧
    nT 4 2 3 7 = 0 ∧
    nT 4 2 3 8 = 0 ∧
    nT 4 2 3 9 = 0 ∧
    nT 4 2 3 10 = 0 ∧
    nQ2 4 2 3 = 0 ∧
    nQ1 4 2 3 = 0 ∧
    nQ0 4 2 3 = 0 ∧
    nR1 4 2 3 = 0 ∧
    nR0 4 2 3 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count423 : nB 4 2 3 = 0 :=
  (sel1 slice423)

/-- All the finite checks for the patterns whose first three counts are 4, 2 and 4, in
one pass. A definition, so that these checks are done one after another. -/
def slice424 : PLift (
    nB 4 2 4 = 0 ∧
    nT 4 2 4 4 = 0 ∧
    nT 4 2 4 5 = 0 ∧
    nT 4 2 4 6 = 0 ∧
    nT 4 2 4 7 = 0 ∧
    nT 4 2 4 8 = 0 ∧
    nT 4 2 4 9 = 0 ∧
    nT 4 2 4 10 = 0 ∧
    nQ2 4 2 4 = 0 ∧
    nQ1 4 2 4 = 0 ∧
    nQ0 4 2 4 = 0 ∧
    nR1 4 2 4 = 0 ∧
    nR0 4 2 4 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count424 : nB 4 2 4 = 0 :=
  (sel1 slice424)

/-- All the finite checks for the patterns whose first three counts are 4, 3 and 0, in
one pass. A definition, so that these checks are done one after another. -/
def slice430 : PLift (
    nB 4 3 0 = 0 ∧
    nT 4 3 0 4 = 0 ∧
    nT 4 3 0 5 = 0 ∧
    nT 4 3 0 6 = 0 ∧
    nT 4 3 0 7 = 0 ∧
    nT 4 3 0 8 = 3 ∧
    nT 4 3 0 9 = 7 ∧
    nT 4 3 0 10 = 8 ∧
    nQ2 4 3 0 = 0 ∧
    nQ1 4 3 0 = 0 ∧
    nQ0 4 3 0 = 16 ∧
    nR1 4 3 0 = 0 ∧
    nR0 4 3 0 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count430 : nB 4 3 0 = 0 :=
  (sel1 slice430)

/-- All the finite checks for the patterns whose first three counts are 4, 3 and 1, in
one pass. A definition, so that these checks are done one after another. -/
def slice431 : PLift (
    nB 4 3 1 = 0 ∧
    nT 4 3 1 4 = 0 ∧
    nT 4 3 1 5 = 0 ∧
    nT 4 3 1 6 = 0 ∧
    nT 4 3 1 7 = 0 ∧
    nT 4 3 1 8 = 0 ∧
    nT 4 3 1 9 = 2 ∧
    nT 4 3 1 10 = 3 ∧
    nQ2 4 3 1 = 0 ∧
    nQ1 4 3 1 = 0 ∧
    nQ0 4 3 1 = 6 ∧
    nR1 4 3 1 = 0 ∧
    nR0 4 3 1 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count431 : nB 4 3 1 = 0 :=
  (sel1 slice431)

/-- All the finite checks for the patterns whose first three counts are 4, 3 and 2, in
one pass. A definition, so that these checks are done one after another. -/
def slice432 : PLift (
    nB 4 3 2 = 0 ∧
    nT 4 3 2 4 = 0 ∧
    nT 4 3 2 5 = 0 ∧
    nT 4 3 2 6 = 0 ∧
    nT 4 3 2 7 = 0 ∧
    nT 4 3 2 8 = 0 ∧
    nT 4 3 2 9 = 0 ∧
    nT 4 3 2 10 = 1 ∧
    nQ2 4 3 2 = 0 ∧
    nQ1 4 3 2 = 0 ∧
    nQ0 4 3 2 = 2 ∧
    nR1 4 3 2 = 0 ∧
    nR0 4 3 2 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count432 : nB 4 3 2 = 0 :=
  (sel1 slice432)

/-- All the finite checks for the patterns whose first three counts are 4, 3 and 3, in
one pass. A definition, so that these checks are done one after another. -/
def slice433 : PLift (
    nB 4 3 3 = 0 ∧
    nT 4 3 3 4 = 0 ∧
    nT 4 3 3 5 = 0 ∧
    nT 4 3 3 6 = 0 ∧
    nT 4 3 3 7 = 0 ∧
    nT 4 3 3 8 = 0 ∧
    nT 4 3 3 9 = 0 ∧
    nT 4 3 3 10 = 0 ∧
    nQ2 4 3 3 = 0 ∧
    nQ1 4 3 3 = 0 ∧
    nQ0 4 3 3 = 0 ∧
    nR1 4 3 3 = 0 ∧
    nR0 4 3 3 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count433 : nB 4 3 3 = 0 :=
  (sel1 slice433)

/-- All the finite checks for the patterns whose first three counts are 4, 3 and 4, in
one pass. A definition, so that these checks are done one after another. -/
def slice434 : PLift (
    nB 4 3 4 = 0 ∧
    nT 4 3 4 4 = 0 ∧
    nT 4 3 4 5 = 0 ∧
    nT 4 3 4 6 = 0 ∧
    nT 4 3 4 7 = 0 ∧
    nT 4 3 4 8 = 0 ∧
    nT 4 3 4 9 = 0 ∧
    nT 4 3 4 10 = 0 ∧
    nQ2 4 3 4 = 0 ∧
    nQ1 4 3 4 = 0 ∧
    nQ0 4 3 4 = 0 ∧
    nR1 4 3 4 = 0 ∧
    nR0 4 3 4 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count434 : nB 4 3 4 = 0 :=
  (sel1 slice434)

/-- All the finite checks for the patterns whose first three counts are 4, 4 and 0, in
one pass. A definition, so that these checks are done one after another. -/
def slice440 : PLift (
    nB 4 4 0 = 0 ∧
    nT 4 4 0 4 = 0 ∧
    nT 4 4 0 5 = 0 ∧
    nT 4 4 0 6 = 0 ∧
    nT 4 4 0 7 = 0 ∧
    nT 4 4 0 8 = 0 ∧
    nT 4 4 0 9 = 3 ∧
    nT 4 4 0 10 = 10 ∧
    nQ2 4 4 0 = 0 ∧
    nQ1 4 4 0 = 16 ∧
    nQ0 4 4 0 = 16 ∧
    nR1 4 4 0 = 0 ∧
    nR0 4 4 0 = 156) :=
  ⟨by decide +kernel⟩

theorem bad_count440 : nB 4 4 0 = 0 :=
  (sel1 slice440)

/-- All the finite checks for the patterns whose first three counts are 4, 4 and 1, in
one pass. A definition, so that these checks are done one after another. -/
def slice441 : PLift (
    nB 4 4 1 = 0 ∧
    nT 4 4 1 4 = 0 ∧
    nT 4 4 1 5 = 0 ∧
    nT 4 4 1 6 = 0 ∧
    nT 4 4 1 7 = 0 ∧
    nT 4 4 1 8 = 0 ∧
    nT 4 4 1 9 = 0 ∧
    nT 4 4 1 10 = 2 ∧
    nQ2 4 4 1 = 0 ∧
    nQ1 4 4 1 = 6 ∧
    nQ0 4 4 1 = 6 ∧
    nR1 4 4 1 = 0 ∧
    nR0 4 4 1 = 62) :=
  ⟨by decide +kernel⟩

theorem bad_count441 : nB 4 4 1 = 0 :=
  (sel1 slice441)

/-- All the finite checks for the patterns whose first three counts are 4, 4 and 2, in
one pass. A definition, so that these checks are done one after another. -/
def slice442 : PLift (
    nB 4 4 2 = 0 ∧
    nT 4 4 2 4 = 0 ∧
    nT 4 4 2 5 = 0 ∧
    nT 4 4 2 6 = 0 ∧
    nT 4 4 2 7 = 0 ∧
    nT 4 4 2 8 = 0 ∧
    nT 4 4 2 9 = 0 ∧
    nT 4 4 2 10 = 0 ∧
    nQ2 4 4 2 = 0 ∧
    nQ1 4 4 2 = 2 ∧
    nQ0 4 4 2 = 2 ∧
    nR1 4 4 2 = 0 ∧
    nR0 4 4 2 = 22) :=
  ⟨by decide +kernel⟩

theorem bad_count442 : nB 4 4 2 = 0 :=
  (sel1 slice442)

/-- All the finite checks for the patterns whose first three counts are 4, 4 and 3, in
one pass. A definition, so that these checks are done one after another. -/
def slice443 : PLift (
    nB 4 4 3 = 0 ∧
    nT 4 4 3 4 = 0 ∧
    nT 4 4 3 5 = 0 ∧
    nT 4 4 3 6 = 0 ∧
    nT 4 4 3 7 = 0 ∧
    nT 4 4 3 8 = 0 ∧
    nT 4 4 3 9 = 0 ∧
    nT 4 4 3 10 = 0 ∧
    nQ2 4 4 3 = 0 ∧
    nQ1 4 4 3 = 0 ∧
    nQ0 4 4 3 = 0 ∧
    nR1 4 4 3 = 0 ∧
    nR0 4 4 3 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count443 : nB 4 4 3 = 0 :=
  (sel1 slice443)

/-- All the finite checks for the patterns whose first three counts are 4, 4 and 4, in
one pass. A definition, so that these checks are done one after another. -/
def slice444 : PLift (
    nB 4 4 4 = 0 ∧
    nT 4 4 4 4 = 0 ∧
    nT 4 4 4 5 = 0 ∧
    nT 4 4 4 6 = 0 ∧
    nT 4 4 4 7 = 0 ∧
    nT 4 4 4 8 = 0 ∧
    nT 4 4 4 9 = 0 ∧
    nT 4 4 4 10 = 0 ∧
    nQ2 4 4 4 = 0 ∧
    nQ1 4 4 4 = 0 ∧
    nQ0 4 4 4 = 0 ∧
    nR1 4 4 4 = 0 ∧
    nR0 4 4 4 = 0) :=
  ⟨by decide +kernel⟩

theorem bad_count444 : nB 4 4 4 = 0 :=
  (sel1 slice444)


theorem bad_facts : ∀ x ∈ R, BF x := by
  have h : (∑ x ∈ R, if BF x then 0 else 1) = ((0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) + ((0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) + ((0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) + ((0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) + ((0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) :=
    sumR125 (fun x => if BF x then 0 else 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
      bad_count000 bad_count001 bad_count002 bad_count003 bad_count004 bad_count010 bad_count011 bad_count012 bad_count013 bad_count014 bad_count020 bad_count021 bad_count022 bad_count023 bad_count024 bad_count030 bad_count031 bad_count032 bad_count033 bad_count034 bad_count040 bad_count041 bad_count042 bad_count043 bad_count044
      bad_count100 bad_count101 bad_count102 bad_count103 bad_count104 bad_count110 bad_count111 bad_count112 bad_count113 bad_count114 bad_count120 bad_count121 bad_count122 bad_count123 bad_count124 bad_count130 bad_count131 bad_count132 bad_count133 bad_count134 bad_count140 bad_count141 bad_count142 bad_count143 bad_count144
      bad_count200 bad_count201 bad_count202 bad_count203 bad_count204 bad_count210 bad_count211 bad_count212 bad_count213 bad_count214 bad_count220 bad_count221 bad_count222 bad_count223 bad_count224 bad_count230 bad_count231 bad_count232 bad_count233 bad_count234 bad_count240 bad_count241 bad_count242 bad_count243 bad_count244
      bad_count300 bad_count301 bad_count302 bad_count303 bad_count304 bad_count310 bad_count311 bad_count312 bad_count313 bad_count314 bad_count320 bad_count321 bad_count322 bad_count323 bad_count324 bad_count330 bad_count331 bad_count332 bad_count333 bad_count334 bad_count340 bad_count341 bad_count342 bad_count343 bad_count344
      bad_count400 bad_count401 bad_count402 bad_count403 bad_count404 bad_count410 bad_count411 bad_count412 bad_count413 bad_count414 bad_count420 bad_count421 bad_count422 bad_count423 bad_count424 bad_count430 bad_count431 bad_count432 bad_count433 bad_count434 bad_count440 bad_count441 bad_count442 bad_count443 bad_count444
  have h2 : (∑ x ∈ R, if BF x then 0 else 1) = 0 := h
  intro x hx
  have h0 : (if BF x then 0 else 1) = 0 := (sum_eq_zero_iff.1 h2) x hx
  by_contra hB
  rw [if_neg hB] at h0
  exact absurd h0 (by decide)

theorem bad_facts' (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (hx : x ∈ R) (hP : ¬ Pt x) :
    kT x ≤ 3 ∧ 4 * kT x ≤ sT x ∧ sT x ≤ 11 ∧ (1 ≤ kT x ∨ sT x < 11) :=
  bad_facts x hx hP

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The bad count vectors of sum `N`, sorted by pattern. -/
theorem bad_card (N : ℕ) : #(Bd N) = ∑ x ∈ R, if Pt x then 0 else FT x N := by
  have hmaps : ∀ c ∈ Bd N, capT c ∈ R := by
    intro c _
    simp only [R, R', capT, mem_product, mem_range]
    omega
  rw [card_eq_sum_card_fiberwise (f := capT) (s := Bd N) (t := R)
    (fun c hc => mem_coe.2 (hmaps c (mem_coe.1 hc)))]
  refine sum_congr rfl (fun x hx => ?_)
  split_ifs with hP
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro c hc hcap
    rw [Bd, mem_filter] at hc
    apply hc.2
    subst hcap
    have hP2 : P (min (c 0) 4) (min (c 1) 4) (min (c 2) 4) (min (c 3) 4) (min (c 4) 4) (min (c 5) 4) (min (c 6) 4) := hP
    exact (P_cap _ _ _ _ _ _ _).1 hP2
  · have hb := bad_facts' x hx hP
    rw [← Fv_vec, ← fibK (vec x) N (vec_le x hx) (by rw [kf_vec]; exact hb.1)]
    congr 1
    ext c
    rw [mem_filter, Bd, mem_filter, mem_Fib, Finset.Nat.mem_antidiagonalTuple, capT_eq_iff]
    constructor
    · rintro ⟨⟨hs, -⟩, hcap⟩
      exact ⟨hs, hcap⟩
    · rintro ⟨hs, hcap⟩
      refine ⟨⟨hs, fun hP' => hP ?_⟩, hcap⟩
      have hx' := (capT_eq_iff c x).2 hcap
      rw [← hx']
      exact (P_cap (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6)).2 hP'

theorem lin3 (N s : ℕ) (hs : 2 ≤ s) (hN : s ≤ N) :
    2 * tri (N - s) + (2 * s - 3) * N = N * N + (s - 1) * (s - 2) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + s := ⟨N - s, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 2 := ⟨s - 2, by omega⟩
  have h := two_tri M
  have e1 : M + (r + 2) - (r + 2) = M := by omega
  have e2 : 2 * (r + 2) - 3 = 2 * r + 1 := by omega
  have e3 : r + 2 - 1 = r + 1 := by omega
  have e4 : r + 2 - 2 = r := by omega
  rw [e1, e2, e3, e4]
  linarith

theorem lin (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (hx : x ∈ R) (hP : ¬ Pt x) (N : ℕ) (hN : 11 ≤ N) :
    2 * FT x N + r1 x * N + r0 x = q2 x * (N * N) + q1 x * N + q0 x := by
  obtain ⟨hb1, hb2, hb3, hb4⟩ := bad_facts' x hx hP
  have h3 : kT x ≠ 3 ∨
      2 * tri (N - sT x) + (2 * sT x - 3) * N = N * N + (sT x - 1) * (sT x - 2) := by
    by_cases hk : kT x = 3
    · exact Or.inr (lin3 N (sT x) (by omega) (by omega))
    · exact Or.inl hk
  unfold FT q2 q1 q0 r1 r0
  split_ifs <;> omega

theorem S4 : (∑ x ∈ R, if Pt x then 0 else FT x 4) =
    ((35 + 20 + 10 + 4 + 1) + (20 + 10 + 4 + 1 + 0) + (10 + 4 + 1 + 0 + 0) + (4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0)) +
      ((20 + 10 + 4 + 1 + 0) + (10 + 4 + 1 + 0 + 0) + (4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) +
      ((10 + 4 + 1 + 0 + 0) + (4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) +
      ((4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) +
      ((0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) :=
  sumR125 (fun x => if Pt x then 0 else FT x 4)
    35 20 10 4 1 20 10 4 1 0 10 4 1 0 0 4 1 0 0 0 1 0 0 0 0
    20 10 4 1 0 10 4 1 0 0 4 1 0 0 0 1 0 0 0 0 0 0 0 0 0
    10 4 1 0 0 4 1 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    4 1 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    (sel2 slice000) (sel2 slice001) (sel2 slice002) (sel2 slice003) (sel2 slice004) (sel2 slice010) (sel2 slice011) (sel2 slice012) (sel2 slice013) (sel2 slice014) (sel2 slice020) (sel2 slice021) (sel2 slice022) (sel2 slice023) (sel2 slice024) (sel2 slice030) (sel2 slice031) (sel2 slice032) (sel2 slice033) (sel2 slice034) (sel2 slice040) (sel2 slice041) (sel2 slice042) (sel2 slice043) (sel2 slice044)
    (sel2 slice100) (sel2 slice101) (sel2 slice102) (sel2 slice103) (sel2 slice104) (sel2 slice110) (sel2 slice111) (sel2 slice112) (sel2 slice113) (sel2 slice114) (sel2 slice120) (sel2 slice121) (sel2 slice122) (sel2 slice123) (sel2 slice124) (sel2 slice130) (sel2 slice131) (sel2 slice132) (sel2 slice133) (sel2 slice134) (sel2 slice140) (sel2 slice141) (sel2 slice142) (sel2 slice143) (sel2 slice144)
    (sel2 slice200) (sel2 slice201) (sel2 slice202) (sel2 slice203) (sel2 slice204) (sel2 slice210) (sel2 slice211) (sel2 slice212) (sel2 slice213) (sel2 slice214) (sel2 slice220) (sel2 slice221) (sel2 slice222) (sel2 slice223) (sel2 slice224) (sel2 slice230) (sel2 slice231) (sel2 slice232) (sel2 slice233) (sel2 slice234) (sel2 slice240) (sel2 slice241) (sel2 slice242) (sel2 slice243) (sel2 slice244)
    (sel2 slice300) (sel2 slice301) (sel2 slice302) (sel2 slice303) (sel2 slice304) (sel2 slice310) (sel2 slice311) (sel2 slice312) (sel2 slice313) (sel2 slice314) (sel2 slice320) (sel2 slice321) (sel2 slice322) (sel2 slice323) (sel2 slice324) (sel2 slice330) (sel2 slice331) (sel2 slice332) (sel2 slice333) (sel2 slice334) (sel2 slice340) (sel2 slice341) (sel2 slice342) (sel2 slice343) (sel2 slice344)
    (sel2 slice400) (sel2 slice401) (sel2 slice402) (sel2 slice403) (sel2 slice404) (sel2 slice410) (sel2 slice411) (sel2 slice412) (sel2 slice413) (sel2 slice414) (sel2 slice420) (sel2 slice421) (sel2 slice422) (sel2 slice423) (sel2 slice424) (sel2 slice430) (sel2 slice431) (sel2 slice432) (sel2 slice433) (sel2 slice434) (sel2 slice440) (sel2 slice441) (sel2 slice442) (sel2 slice443) (sel2 slice444)

theorem S5 : (∑ x ∈ R, if Pt x then 0 else FT x 5) =
    ((56 + 35 + 20 + 10 + 5) + (35 + 20 + 10 + 4 + 1) + (20 + 10 + 4 + 1 + 0) + (10 + 4 + 1 + 0 + 0) + (5 + 1 + 0 + 0 + 0)) +
      ((35 + 20 + 10 + 4 + 1) + (20 + 10 + 4 + 1 + 0) + (10 + 4 + 1 + 0 + 0) + (4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0)) +
      ((20 + 10 + 4 + 1 + 0) + (10 + 4 + 1 + 0 + 0) + (4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) +
      ((10 + 4 + 1 + 0 + 0) + (4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) +
      ((4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) :=
  sumR125 (fun x => if Pt x then 0 else FT x 5)
    56 35 20 10 5 35 20 10 4 1 20 10 4 1 0 10 4 1 0 0 5 1 0 0 0
    35 20 10 4 1 20 10 4 1 0 10 4 1 0 0 4 1 0 0 0 1 0 0 0 0
    20 10 4 1 0 10 4 1 0 0 4 1 0 0 0 1 0 0 0 0 0 0 0 0 0
    10 4 1 0 0 4 1 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    4 1 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    (sel3 slice000) (sel3 slice001) (sel3 slice002) (sel3 slice003) (sel3 slice004) (sel3 slice010) (sel3 slice011) (sel3 slice012) (sel3 slice013) (sel3 slice014) (sel3 slice020) (sel3 slice021) (sel3 slice022) (sel3 slice023) (sel3 slice024) (sel3 slice030) (sel3 slice031) (sel3 slice032) (sel3 slice033) (sel3 slice034) (sel3 slice040) (sel3 slice041) (sel3 slice042) (sel3 slice043) (sel3 slice044)
    (sel3 slice100) (sel3 slice101) (sel3 slice102) (sel3 slice103) (sel3 slice104) (sel3 slice110) (sel3 slice111) (sel3 slice112) (sel3 slice113) (sel3 slice114) (sel3 slice120) (sel3 slice121) (sel3 slice122) (sel3 slice123) (sel3 slice124) (sel3 slice130) (sel3 slice131) (sel3 slice132) (sel3 slice133) (sel3 slice134) (sel3 slice140) (sel3 slice141) (sel3 slice142) (sel3 slice143) (sel3 slice144)
    (sel3 slice200) (sel3 slice201) (sel3 slice202) (sel3 slice203) (sel3 slice204) (sel3 slice210) (sel3 slice211) (sel3 slice212) (sel3 slice213) (sel3 slice214) (sel3 slice220) (sel3 slice221) (sel3 slice222) (sel3 slice223) (sel3 slice224) (sel3 slice230) (sel3 slice231) (sel3 slice232) (sel3 slice233) (sel3 slice234) (sel3 slice240) (sel3 slice241) (sel3 slice242) (sel3 slice243) (sel3 slice244)
    (sel3 slice300) (sel3 slice301) (sel3 slice302) (sel3 slice303) (sel3 slice304) (sel3 slice310) (sel3 slice311) (sel3 slice312) (sel3 slice313) (sel3 slice314) (sel3 slice320) (sel3 slice321) (sel3 slice322) (sel3 slice323) (sel3 slice324) (sel3 slice330) (sel3 slice331) (sel3 slice332) (sel3 slice333) (sel3 slice334) (sel3 slice340) (sel3 slice341) (sel3 slice342) (sel3 slice343) (sel3 slice344)
    (sel3 slice400) (sel3 slice401) (sel3 slice402) (sel3 slice403) (sel3 slice404) (sel3 slice410) (sel3 slice411) (sel3 slice412) (sel3 slice413) (sel3 slice414) (sel3 slice420) (sel3 slice421) (sel3 slice422) (sel3 slice423) (sel3 slice424) (sel3 slice430) (sel3 slice431) (sel3 slice432) (sel3 slice433) (sel3 slice434) (sel3 slice440) (sel3 slice441) (sel3 slice442) (sel3 slice443) (sel3 slice444)

theorem S6 : (∑ x ∈ R, if Pt x then 0 else FT x 6) =
    ((80 + 49 + 33 + 18 + 15) + (50 + 31 + 15 + 10 + 5) + (32 + 17 + 8 + 3 + 1) + (18 + 9 + 4 + 1 + 0) + (15 + 5 + 1 + 0 + 0)) +
      ((47 + 24 + 16 + 9 + 5) + (24 + 9 + 4 + 4 + 1) + (16 + 4 + 2 + 1 + 0) + (9 + 4 + 1 + 0 + 0) + (5 + 1 + 0 + 0 + 0)) +
      ((29 + 18 + 7 + 4 + 1) + (18 + 7 + 3 + 1 + 0) + (7 + 3 + 1 + 0 + 0) + (4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0)) +
      ((20 + 10 + 4 + 1 + 0) + (10 + 4 + 1 + 0 + 0) + (4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) +
      ((10 + 5 + 0 + 0 + 0) + (5 + 1 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) :=
  sumR125 (fun x => if Pt x then 0 else FT x 6)
    80 49 33 18 15 50 31 15 10 5 32 17 8 3 1 18 9 4 1 0 15 5 1 0 0
    47 24 16 9 5 24 9 4 4 1 16 4 2 1 0 9 4 1 0 0 5 1 0 0 0
    29 18 7 4 1 18 7 3 1 0 7 3 1 0 0 4 1 0 0 0 1 0 0 0 0
    20 10 4 1 0 10 4 1 0 0 4 1 0 0 0 1 0 0 0 0 0 0 0 0 0
    10 5 0 0 0 5 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    (sel4 slice000) (sel4 slice001) (sel4 slice002) (sel4 slice003) (sel4 slice004) (sel4 slice010) (sel4 slice011) (sel4 slice012) (sel4 slice013) (sel4 slice014) (sel4 slice020) (sel4 slice021) (sel4 slice022) (sel4 slice023) (sel4 slice024) (sel4 slice030) (sel4 slice031) (sel4 slice032) (sel4 slice033) (sel4 slice034) (sel4 slice040) (sel4 slice041) (sel4 slice042) (sel4 slice043) (sel4 slice044)
    (sel4 slice100) (sel4 slice101) (sel4 slice102) (sel4 slice103) (sel4 slice104) (sel4 slice110) (sel4 slice111) (sel4 slice112) (sel4 slice113) (sel4 slice114) (sel4 slice120) (sel4 slice121) (sel4 slice122) (sel4 slice123) (sel4 slice124) (sel4 slice130) (sel4 slice131) (sel4 slice132) (sel4 slice133) (sel4 slice134) (sel4 slice140) (sel4 slice141) (sel4 slice142) (sel4 slice143) (sel4 slice144)
    (sel4 slice200) (sel4 slice201) (sel4 slice202) (sel4 slice203) (sel4 slice204) (sel4 slice210) (sel4 slice211) (sel4 slice212) (sel4 slice213) (sel4 slice214) (sel4 slice220) (sel4 slice221) (sel4 slice222) (sel4 slice223) (sel4 slice224) (sel4 slice230) (sel4 slice231) (sel4 slice232) (sel4 slice233) (sel4 slice234) (sel4 slice240) (sel4 slice241) (sel4 slice242) (sel4 slice243) (sel4 slice244)
    (sel4 slice300) (sel4 slice301) (sel4 slice302) (sel4 slice303) (sel4 slice304) (sel4 slice310) (sel4 slice311) (sel4 slice312) (sel4 slice313) (sel4 slice314) (sel4 slice320) (sel4 slice321) (sel4 slice322) (sel4 slice323) (sel4 slice324) (sel4 slice330) (sel4 slice331) (sel4 slice332) (sel4 slice333) (sel4 slice334) (sel4 slice340) (sel4 slice341) (sel4 slice342) (sel4 slice343) (sel4 slice344)
    (sel4 slice400) (sel4 slice401) (sel4 slice402) (sel4 slice403) (sel4 slice404) (sel4 slice410) (sel4 slice411) (sel4 slice412) (sel4 slice413) (sel4 slice414) (sel4 slice420) (sel4 slice421) (sel4 slice422) (sel4 slice423) (sel4 slice424) (sel4 slice430) (sel4 slice431) (sel4 slice432) (sel4 slice433) (sel4 slice434) (sel4 slice440) (sel4 slice441) (sel4 slice442) (sel4 slice443) (sel4 slice444)

theorem S7 : (∑ x ∈ R, if Pt x then 0 else FT x 7) =
    ((101 + 57 + 39 + 23 + 33) + (57 + 31 + 16 + 12 + 15) + (39 + 17 + 7 + 5 + 4) + (23 + 12 + 5 + 2 + 1) + (33 + 14 + 5 + 1 + 0)) +
      ((55 + 27 + 12 + 11 + 14) + (26 + 6 + 2 + 3 + 5) + (14 + 0 + 1 + 2 + 1) + (10 + 4 + 2 + 1 + 0) + (14 + 5 + 1 + 0 + 0)) +
      ((32 + 16 + 5 + 6 + 5) + (17 + 6 + 1 + 2 + 1) + (5 + 1 + 1 + 1 + 0) + (5 + 3 + 1 + 0 + 0) + (5 + 1 + 0 + 0 + 0)) +
      ((29 + 18 + 7 + 4 + 1) + (18 + 7 + 3 + 1 + 0) + (7 + 3 + 1 + 0 + 0) + (4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0)) +
      ((23 + 15 + 3 + 0 + 0) + (14 + 5 + 1 + 0 + 0) + (4 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) :=
  sumR125 (fun x => if Pt x then 0 else FT x 7)
    101 57 39 23 33 57 31 16 12 15 39 17 7 5 4 23 12 5 2 1 33 14 5 1 0
    55 27 12 11 14 26 6 2 3 5 14 0 1 2 1 10 4 2 1 0 14 5 1 0 0
    32 16 5 6 5 17 6 1 2 1 5 1 1 1 0 5 3 1 0 0 5 1 0 0 0
    29 18 7 4 1 18 7 3 1 0 7 3 1 0 0 4 1 0 0 0 1 0 0 0 0
    23 15 3 0 0 14 5 1 0 0 4 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    (sel5 slice000) (sel5 slice001) (sel5 slice002) (sel5 slice003) (sel5 slice004) (sel5 slice010) (sel5 slice011) (sel5 slice012) (sel5 slice013) (sel5 slice014) (sel5 slice020) (sel5 slice021) (sel5 slice022) (sel5 slice023) (sel5 slice024) (sel5 slice030) (sel5 slice031) (sel5 slice032) (sel5 slice033) (sel5 slice034) (sel5 slice040) (sel5 slice041) (sel5 slice042) (sel5 slice043) (sel5 slice044)
    (sel5 slice100) (sel5 slice101) (sel5 slice102) (sel5 slice103) (sel5 slice104) (sel5 slice110) (sel5 slice111) (sel5 slice112) (sel5 slice113) (sel5 slice114) (sel5 slice120) (sel5 slice121) (sel5 slice122) (sel5 slice123) (sel5 slice124) (sel5 slice130) (sel5 slice131) (sel5 slice132) (sel5 slice133) (sel5 slice134) (sel5 slice140) (sel5 slice141) (sel5 slice142) (sel5 slice143) (sel5 slice144)
    (sel5 slice200) (sel5 slice201) (sel5 slice202) (sel5 slice203) (sel5 slice204) (sel5 slice210) (sel5 slice211) (sel5 slice212) (sel5 slice213) (sel5 slice214) (sel5 slice220) (sel5 slice221) (sel5 slice222) (sel5 slice223) (sel5 slice224) (sel5 slice230) (sel5 slice231) (sel5 slice232) (sel5 slice233) (sel5 slice234) (sel5 slice240) (sel5 slice241) (sel5 slice242) (sel5 slice243) (sel5 slice244)
    (sel5 slice300) (sel5 slice301) (sel5 slice302) (sel5 slice303) (sel5 slice304) (sel5 slice310) (sel5 slice311) (sel5 slice312) (sel5 slice313) (sel5 slice314) (sel5 slice320) (sel5 slice321) (sel5 slice322) (sel5 slice323) (sel5 slice324) (sel5 slice330) (sel5 slice331) (sel5 slice332) (sel5 slice333) (sel5 slice334) (sel5 slice340) (sel5 slice341) (sel5 slice342) (sel5 slice343) (sel5 slice344)
    (sel5 slice400) (sel5 slice401) (sel5 slice402) (sel5 slice403) (sel5 slice404) (sel5 slice410) (sel5 slice411) (sel5 slice412) (sel5 slice413) (sel5 slice414) (sel5 slice420) (sel5 slice421) (sel5 slice422) (sel5 slice423) (sel5 slice424) (sel5 slice430) (sel5 slice431) (sel5 slice432) (sel5 slice433) (sel5 slice434) (sel5 slice440) (sel5 slice441) (sel5 slice442) (sel5 slice443) (sel5 slice444)

theorem S8 : (∑ x ∈ R, if Pt x then 0 else FT x 8) =
    ((120 + 63 + 43 + 22 + 56) + (64 + 32 + 14 + 10 + 27) + (41 + 16 + 6 + 4 + 9) + (23 + 10 + 3 + 1 + 3) + (56 + 26 + 10 + 3 + 1)) +
      ((64 + 31 + 11 + 8 + 25) + (28 + 6 + 2 + 2 + 8) + (14 + 0 + 0 + 0 + 3) + (9 + 0 + 1 + 2 + 1) + (24 + 9 + 3 + 1 + 0)) +
      ((34 + 16 + 2 + 3 + 11) + (17 + 3 + 0 + 1 + 3) + (3 + 0 + 0 + 0 + 1) + (2 + 1 + 1 + 1 + 0) + (10 + 4 + 1 + 0 + 0)) +
      ((32 + 16 + 5 + 6 + 5) + (17 + 6 + 1 + 2 + 1) + (5 + 1 + 1 + 1 + 0) + (5 + 3 + 1 + 0 + 0) + (5 + 1 + 0 + 0 + 0)) +
      ((39 + 31 + 8 + 2 + 0) + (28 + 12 + 4 + 1 + 0) + (10 + 2 + 0 + 0 + 0) + (3 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) :=
  sumR125 (fun x => if Pt x then 0 else FT x 8)
    120 63 43 22 56 64 32 14 10 27 41 16 6 4 9 23 10 3 1 3 56 26 10 3 1
    64 31 11 8 25 28 6 2 2 8 14 0 0 0 3 9 0 1 2 1 24 9 3 1 0
    34 16 2 3 11 17 3 0 1 3 3 0 0 0 1 2 1 1 1 0 10 4 1 0 0
    32 16 5 6 5 17 6 1 2 1 5 1 1 1 0 5 3 1 0 0 5 1 0 0 0
    39 31 8 2 0 28 12 4 1 0 10 2 0 0 0 3 0 0 0 0 0 0 0 0 0
    (sel6 slice000) (sel6 slice001) (sel6 slice002) (sel6 slice003) (sel6 slice004) (sel6 slice010) (sel6 slice011) (sel6 slice012) (sel6 slice013) (sel6 slice014) (sel6 slice020) (sel6 slice021) (sel6 slice022) (sel6 slice023) (sel6 slice024) (sel6 slice030) (sel6 slice031) (sel6 slice032) (sel6 slice033) (sel6 slice034) (sel6 slice040) (sel6 slice041) (sel6 slice042) (sel6 slice043) (sel6 slice044)
    (sel6 slice100) (sel6 slice101) (sel6 slice102) (sel6 slice103) (sel6 slice104) (sel6 slice110) (sel6 slice111) (sel6 slice112) (sel6 slice113) (sel6 slice114) (sel6 slice120) (sel6 slice121) (sel6 slice122) (sel6 slice123) (sel6 slice124) (sel6 slice130) (sel6 slice131) (sel6 slice132) (sel6 slice133) (sel6 slice134) (sel6 slice140) (sel6 slice141) (sel6 slice142) (sel6 slice143) (sel6 slice144)
    (sel6 slice200) (sel6 slice201) (sel6 slice202) (sel6 slice203) (sel6 slice204) (sel6 slice210) (sel6 slice211) (sel6 slice212) (sel6 slice213) (sel6 slice214) (sel6 slice220) (sel6 slice221) (sel6 slice222) (sel6 slice223) (sel6 slice224) (sel6 slice230) (sel6 slice231) (sel6 slice232) (sel6 slice233) (sel6 slice234) (sel6 slice240) (sel6 slice241) (sel6 slice242) (sel6 slice243) (sel6 slice244)
    (sel6 slice300) (sel6 slice301) (sel6 slice302) (sel6 slice303) (sel6 slice304) (sel6 slice310) (sel6 slice311) (sel6 slice312) (sel6 slice313) (sel6 slice314) (sel6 slice320) (sel6 slice321) (sel6 slice322) (sel6 slice323) (sel6 slice324) (sel6 slice330) (sel6 slice331) (sel6 slice332) (sel6 slice333) (sel6 slice334) (sel6 slice340) (sel6 slice341) (sel6 slice342) (sel6 slice343) (sel6 slice344)
    (sel6 slice400) (sel6 slice401) (sel6 slice402) (sel6 slice403) (sel6 slice404) (sel6 slice410) (sel6 slice411) (sel6 slice412) (sel6 slice413) (sel6 slice414) (sel6 slice420) (sel6 slice421) (sel6 slice422) (sel6 slice423) (sel6 slice424) (sel6 slice430) (sel6 slice431) (sel6 slice432) (sel6 slice433) (sel6 slice434) (sel6 slice440) (sel6 slice441) (sel6 slice442) (sel6 slice443) (sel6 slice444)

theorem S9 : (∑ x ∈ R, if Pt x then 0 else FT x 9) =
    ((139 + 69 + 47 + 22 + 78) + (71 + 33 + 14 + 8 + 37) + (44 + 17 + 6 + 3 + 13) + (22 + 8 + 3 + 0 + 4) + (79 + 36 + 13 + 4 + 4)) +
      ((73 + 35 + 11 + 7 + 33) + (30 + 6 + 2 + 2 + 10) + (14 + 0 + 0 + 0 + 3) + (9 + 0 + 0 + 0 + 3) + (33 + 9 + 4 + 3 + 1)) +
      ((37 + 16 + 2 + 1 + 14) + (17 + 3 + 0 + 0 + 4) + (3 + 0 + 0 + 0 + 1) + (1 + 0 + 0 + 0 + 1) + (12 + 5 + 2 + 1 + 0)) +
      ((34 + 16 + 2 + 3 + 11) + (17 + 3 + 0 + 1 + 3) + (3 + 0 + 0 + 0 + 1) + (2 + 1 + 1 + 1 + 0) + (10 + 4 + 1 + 0 + 0)) +
      ((55 + 45 + 12 + 6 + 2) + (41 + 18 + 5 + 3 + 1) + (14 + 3 + 1 + 0 + 0) + (7 + 2 + 0 + 0 + 0) + (3 + 0 + 0 + 0 + 0)) :=
  sumR125 (fun x => if Pt x then 0 else FT x 9)
    139 69 47 22 78 71 33 14 8 37 44 17 6 3 13 22 8 3 0 4 79 36 13 4 4
    73 35 11 7 33 30 6 2 2 10 14 0 0 0 3 9 0 0 0 3 33 9 4 3 1
    37 16 2 1 14 17 3 0 0 4 3 0 0 0 1 1 0 0 0 1 12 5 2 1 0
    34 16 2 3 11 17 3 0 1 3 3 0 0 0 1 2 1 1 1 0 10 4 1 0 0
    55 45 12 6 2 41 18 5 3 1 14 3 1 0 0 7 2 0 0 0 3 0 0 0 0
    (sel7 slice000) (sel7 slice001) (sel7 slice002) (sel7 slice003) (sel7 slice004) (sel7 slice010) (sel7 slice011) (sel7 slice012) (sel7 slice013) (sel7 slice014) (sel7 slice020) (sel7 slice021) (sel7 slice022) (sel7 slice023) (sel7 slice024) (sel7 slice030) (sel7 slice031) (sel7 slice032) (sel7 slice033) (sel7 slice034) (sel7 slice040) (sel7 slice041) (sel7 slice042) (sel7 slice043) (sel7 slice044)
    (sel7 slice100) (sel7 slice101) (sel7 slice102) (sel7 slice103) (sel7 slice104) (sel7 slice110) (sel7 slice111) (sel7 slice112) (sel7 slice113) (sel7 slice114) (sel7 slice120) (sel7 slice121) (sel7 slice122) (sel7 slice123) (sel7 slice124) (sel7 slice130) (sel7 slice131) (sel7 slice132) (sel7 slice133) (sel7 slice134) (sel7 slice140) (sel7 slice141) (sel7 slice142) (sel7 slice143) (sel7 slice144)
    (sel7 slice200) (sel7 slice201) (sel7 slice202) (sel7 slice203) (sel7 slice204) (sel7 slice210) (sel7 slice211) (sel7 slice212) (sel7 slice213) (sel7 slice214) (sel7 slice220) (sel7 slice221) (sel7 slice222) (sel7 slice223) (sel7 slice224) (sel7 slice230) (sel7 slice231) (sel7 slice232) (sel7 slice233) (sel7 slice234) (sel7 slice240) (sel7 slice241) (sel7 slice242) (sel7 slice243) (sel7 slice244)
    (sel7 slice300) (sel7 slice301) (sel7 slice302) (sel7 slice303) (sel7 slice304) (sel7 slice310) (sel7 slice311) (sel7 slice312) (sel7 slice313) (sel7 slice314) (sel7 slice320) (sel7 slice321) (sel7 slice322) (sel7 slice323) (sel7 slice324) (sel7 slice330) (sel7 slice331) (sel7 slice332) (sel7 slice333) (sel7 slice334) (sel7 slice340) (sel7 slice341) (sel7 slice342) (sel7 slice343) (sel7 slice344)
    (sel7 slice400) (sel7 slice401) (sel7 slice402) (sel7 slice403) (sel7 slice404) (sel7 slice410) (sel7 slice411) (sel7 slice412) (sel7 slice413) (sel7 slice414) (sel7 slice420) (sel7 slice421) (sel7 slice422) (sel7 slice423) (sel7 slice424) (sel7 slice430) (sel7 slice431) (sel7 slice432) (sel7 slice433) (sel7 slice434) (sel7 slice440) (sel7 slice441) (sel7 slice442) (sel7 slice443) (sel7 slice444)

theorem S10 : (∑ x ∈ R, if Pt x then 0 else FT x 10) =
    ((158 + 75 + 51 + 22 + 100) + (78 + 34 + 14 + 8 + 45) + (47 + 18 + 6 + 3 + 16) + (22 + 8 + 3 + 0 + 4) + (101 + 44 + 16 + 4 + 8)) +
      ((82 + 39 + 11 + 7 + 40) + (32 + 6 + 2 + 2 + 12) + (14 + 0 + 0 + 0 + 3) + (9 + 0 + 0 + 0 + 3) + (42 + 9 + 4 + 3 + 4)) +
      ((40 + 16 + 2 + 1 + 15) + (17 + 3 + 0 + 0 + 4) + (3 + 0 + 0 + 0 + 1) + (1 + 0 + 0 + 0 + 1) + (13 + 5 + 2 + 1 + 1)) +
      ((37 + 16 + 2 + 1 + 14) + (17 + 3 + 0 + 0 + 4) + (3 + 0 + 0 + 0 + 1) + (1 + 0 + 0 + 0 + 1) + (12 + 5 + 2 + 1 + 0)) +
      ((70 + 59 + 13 + 8 + 8) + (54 + 21 + 5 + 4 + 4) + (16 + 3 + 1 + 0 + 0) + (8 + 3 + 1 + 0 + 0) + (10 + 2 + 0 + 0 + 0)) :=
  sumR125 (fun x => if Pt x then 0 else FT x 10)
    158 75 51 22 100 78 34 14 8 45 47 18 6 3 16 22 8 3 0 4 101 44 16 4 8
    82 39 11 7 40 32 6 2 2 12 14 0 0 0 3 9 0 0 0 3 42 9 4 3 4
    40 16 2 1 15 17 3 0 0 4 3 0 0 0 1 1 0 0 0 1 13 5 2 1 1
    37 16 2 1 14 17 3 0 0 4 3 0 0 0 1 1 0 0 0 1 12 5 2 1 0
    70 59 13 8 8 54 21 5 4 4 16 3 1 0 0 8 3 1 0 0 10 2 0 0 0
    (sel8 slice000) (sel8 slice001) (sel8 slice002) (sel8 slice003) (sel8 slice004) (sel8 slice010) (sel8 slice011) (sel8 slice012) (sel8 slice013) (sel8 slice014) (sel8 slice020) (sel8 slice021) (sel8 slice022) (sel8 slice023) (sel8 slice024) (sel8 slice030) (sel8 slice031) (sel8 slice032) (sel8 slice033) (sel8 slice034) (sel8 slice040) (sel8 slice041) (sel8 slice042) (sel8 slice043) (sel8 slice044)
    (sel8 slice100) (sel8 slice101) (sel8 slice102) (sel8 slice103) (sel8 slice104) (sel8 slice110) (sel8 slice111) (sel8 slice112) (sel8 slice113) (sel8 slice114) (sel8 slice120) (sel8 slice121) (sel8 slice122) (sel8 slice123) (sel8 slice124) (sel8 slice130) (sel8 slice131) (sel8 slice132) (sel8 slice133) (sel8 slice134) (sel8 slice140) (sel8 slice141) (sel8 slice142) (sel8 slice143) (sel8 slice144)
    (sel8 slice200) (sel8 slice201) (sel8 slice202) (sel8 slice203) (sel8 slice204) (sel8 slice210) (sel8 slice211) (sel8 slice212) (sel8 slice213) (sel8 slice214) (sel8 slice220) (sel8 slice221) (sel8 slice222) (sel8 slice223) (sel8 slice224) (sel8 slice230) (sel8 slice231) (sel8 slice232) (sel8 slice233) (sel8 slice234) (sel8 slice240) (sel8 slice241) (sel8 slice242) (sel8 slice243) (sel8 slice244)
    (sel8 slice300) (sel8 slice301) (sel8 slice302) (sel8 slice303) (sel8 slice304) (sel8 slice310) (sel8 slice311) (sel8 slice312) (sel8 slice313) (sel8 slice314) (sel8 slice320) (sel8 slice321) (sel8 slice322) (sel8 slice323) (sel8 slice324) (sel8 slice330) (sel8 slice331) (sel8 slice332) (sel8 slice333) (sel8 slice334) (sel8 slice340) (sel8 slice341) (sel8 slice342) (sel8 slice343) (sel8 slice344)
    (sel8 slice400) (sel8 slice401) (sel8 slice402) (sel8 slice403) (sel8 slice404) (sel8 slice410) (sel8 slice411) (sel8 slice412) (sel8 slice413) (sel8 slice414) (sel8 slice420) (sel8 slice421) (sel8 slice422) (sel8 slice423) (sel8 slice424) (sel8 slice430) (sel8 slice431) (sel8 slice432) (sel8 slice433) (sel8 slice434) (sel8 slice440) (sel8 slice441) (sel8 slice442) (sel8 slice443) (sel8 slice444)

theorem Sq2 : (∑ x ∈ R, if Pt x then 0 else q2 x) =
    ((0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) +
      ((0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) +
      ((0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) +
      ((0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) +
      ((0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) :=
  sumR125 (fun x => if Pt x then 0 else q2 x)
    0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    (sel9 slice000) (sel9 slice001) (sel9 slice002) (sel9 slice003) (sel9 slice004) (sel9 slice010) (sel9 slice011) (sel9 slice012) (sel9 slice013) (sel9 slice014) (sel9 slice020) (sel9 slice021) (sel9 slice022) (sel9 slice023) (sel9 slice024) (sel9 slice030) (sel9 slice031) (sel9 slice032) (sel9 slice033) (sel9 slice034) (sel9 slice040) (sel9 slice041) (sel9 slice042) (sel9 slice043) (sel9 slice044)
    (sel9 slice100) (sel9 slice101) (sel9 slice102) (sel9 slice103) (sel9 slice104) (sel9 slice110) (sel9 slice111) (sel9 slice112) (sel9 slice113) (sel9 slice114) (sel9 slice120) (sel9 slice121) (sel9 slice122) (sel9 slice123) (sel9 slice124) (sel9 slice130) (sel9 slice131) (sel9 slice132) (sel9 slice133) (sel9 slice134) (sel9 slice140) (sel9 slice141) (sel9 slice142) (sel9 slice143) (sel9 slice144)
    (sel9 slice200) (sel9 slice201) (sel9 slice202) (sel9 slice203) (sel9 slice204) (sel9 slice210) (sel9 slice211) (sel9 slice212) (sel9 slice213) (sel9 slice214) (sel9 slice220) (sel9 slice221) (sel9 slice222) (sel9 slice223) (sel9 slice224) (sel9 slice230) (sel9 slice231) (sel9 slice232) (sel9 slice233) (sel9 slice234) (sel9 slice240) (sel9 slice241) (sel9 slice242) (sel9 slice243) (sel9 slice244)
    (sel9 slice300) (sel9 slice301) (sel9 slice302) (sel9 slice303) (sel9 slice304) (sel9 slice310) (sel9 slice311) (sel9 slice312) (sel9 slice313) (sel9 slice314) (sel9 slice320) (sel9 slice321) (sel9 slice322) (sel9 slice323) (sel9 slice324) (sel9 slice330) (sel9 slice331) (sel9 slice332) (sel9 slice333) (sel9 slice334) (sel9 slice340) (sel9 slice341) (sel9 slice342) (sel9 slice343) (sel9 slice344)
    (sel9 slice400) (sel9 slice401) (sel9 slice402) (sel9 slice403) (sel9 slice404) (sel9 slice410) (sel9 slice411) (sel9 slice412) (sel9 slice413) (sel9 slice414) (sel9 slice420) (sel9 slice421) (sel9 slice422) (sel9 slice423) (sel9 slice424) (sel9 slice430) (sel9 slice431) (sel9 slice432) (sel9 slice433) (sel9 slice434) (sel9 slice440) (sel9 slice441) (sel9 slice442) (sel9 slice443) (sel9 slice444)

theorem Sq1 : (∑ x ∈ R, if Pt x then 0 else q1 x) =
    ((38 + 12 + 8 + 0 + 44) + (14 + 2 + 0 + 0 + 16) + (6 + 2 + 0 + 0 + 6) + (0 + 0 + 0 + 0 + 0) + (44 + 16 + 6 + 0 + 8)) +
      ((18 + 8 + 0 + 0 + 14) + (4 + 0 + 0 + 0 + 4) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (18 + 0 + 0 + 0 + 6)) +
      ((6 + 0 + 0 + 0 + 2) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (2 + 0 + 0 + 0 + 2)) +
      ((6 + 0 + 0 + 0 + 2) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (2 + 0 + 0 + 0 + 2)) +
      ((30 + 28 + 2 + 0 + 16) + (26 + 6 + 0 + 0 + 8) + (4 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (16 + 6 + 2 + 0 + 0)) :=
  sumR125 (fun x => if Pt x then 0 else q1 x)
    38 12 8 0 44 14 2 0 0 16 6 2 0 0 6 0 0 0 0 0 44 16 6 0 8
    18 8 0 0 14 4 0 0 0 4 0 0 0 0 0 0 0 0 0 0 18 0 0 0 6
    6 0 0 0 2 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 2 0 0 0 2
    6 0 0 0 2 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 2 0 0 0 2
    30 28 2 0 16 26 6 0 0 8 4 0 0 0 0 0 0 0 0 0 16 6 2 0 0
    (sel10 slice000) (sel10 slice001) (sel10 slice002) (sel10 slice003) (sel10 slice004) (sel10 slice010) (sel10 slice011) (sel10 slice012) (sel10 slice013) (sel10 slice014) (sel10 slice020) (sel10 slice021) (sel10 slice022) (sel10 slice023) (sel10 slice024) (sel10 slice030) (sel10 slice031) (sel10 slice032) (sel10 slice033) (sel10 slice034) (sel10 slice040) (sel10 slice041) (sel10 slice042) (sel10 slice043) (sel10 slice044)
    (sel10 slice100) (sel10 slice101) (sel10 slice102) (sel10 slice103) (sel10 slice104) (sel10 slice110) (sel10 slice111) (sel10 slice112) (sel10 slice113) (sel10 slice114) (sel10 slice120) (sel10 slice121) (sel10 slice122) (sel10 slice123) (sel10 slice124) (sel10 slice130) (sel10 slice131) (sel10 slice132) (sel10 slice133) (sel10 slice134) (sel10 slice140) (sel10 slice141) (sel10 slice142) (sel10 slice143) (sel10 slice144)
    (sel10 slice200) (sel10 slice201) (sel10 slice202) (sel10 slice203) (sel10 slice204) (sel10 slice210) (sel10 slice211) (sel10 slice212) (sel10 slice213) (sel10 slice214) (sel10 slice220) (sel10 slice221) (sel10 slice222) (sel10 slice223) (sel10 slice224) (sel10 slice230) (sel10 slice231) (sel10 slice232) (sel10 slice233) (sel10 slice234) (sel10 slice240) (sel10 slice241) (sel10 slice242) (sel10 slice243) (sel10 slice244)
    (sel10 slice300) (sel10 slice301) (sel10 slice302) (sel10 slice303) (sel10 slice304) (sel10 slice310) (sel10 slice311) (sel10 slice312) (sel10 slice313) (sel10 slice314) (sel10 slice320) (sel10 slice321) (sel10 slice322) (sel10 slice323) (sel10 slice324) (sel10 slice330) (sel10 slice331) (sel10 slice332) (sel10 slice333) (sel10 slice334) (sel10 slice340) (sel10 slice341) (sel10 slice342) (sel10 slice343) (sel10 slice344)
    (sel10 slice400) (sel10 slice401) (sel10 slice402) (sel10 slice403) (sel10 slice404) (sel10 slice410) (sel10 slice411) (sel10 slice412) (sel10 slice413) (sel10 slice414) (sel10 slice420) (sel10 slice421) (sel10 slice422) (sel10 slice423) (sel10 slice424) (sel10 slice430) (sel10 slice431) (sel10 slice432) (sel10 slice433) (sel10 slice434) (sel10 slice440) (sel10 slice441) (sel10 slice442) (sel10 slice443) (sel10 slice444)

theorem Sq0 : (∑ x ∈ R, if Pt x then 0 else q0 x) =
    ((282 + 146 + 104 + 44 + 180) + (152 + 68 + 28 + 16 + 88) + (96 + 38 + 12 + 6 + 34) + (44 + 16 + 6 + 0 + 8) + (182 + 84 + 36 + 8 + 8)) +
      ((152 + 80 + 22 + 14 + 72) + (64 + 12 + 4 + 4 + 26) + (28 + 0 + 0 + 0 + 6) + (18 + 0 + 0 + 0 + 6) + (78 + 18 + 8 + 6 + 6)) +
      ((80 + 32 + 4 + 2 + 30) + (34 + 6 + 0 + 0 + 8) + (6 + 0 + 0 + 0 + 2) + (2 + 0 + 0 + 0 + 2) + (26 + 10 + 4 + 2 + 2)) +
      ((80 + 32 + 4 + 2 + 30) + (34 + 6 + 0 + 0 + 8) + (6 + 0 + 0 + 0 + 2) + (2 + 0 + 0 + 0 + 2) + (26 + 10 + 4 + 2 + 2)) +
      ((130 + 118 + 28 + 16 + 16) + (110 + 44 + 10 + 8 + 8) + (36 + 6 + 2 + 0 + 0) + (16 + 6 + 2 + 0 + 0) + (16 + 6 + 2 + 0 + 0)) :=
  sumR125 (fun x => if Pt x then 0 else q0 x)
    282 146 104 44 180 152 68 28 16 88 96 38 12 6 34 44 16 6 0 8 182 84 36 8 8
    152 80 22 14 72 64 12 4 4 26 28 0 0 0 6 18 0 0 0 6 78 18 8 6 6
    80 32 4 2 30 34 6 0 0 8 6 0 0 0 2 2 0 0 0 2 26 10 4 2 2
    80 32 4 2 30 34 6 0 0 8 6 0 0 0 2 2 0 0 0 2 26 10 4 2 2
    130 118 28 16 16 110 44 10 8 8 36 6 2 0 0 16 6 2 0 0 16 6 2 0 0
    (sel11 slice000) (sel11 slice001) (sel11 slice002) (sel11 slice003) (sel11 slice004) (sel11 slice010) (sel11 slice011) (sel11 slice012) (sel11 slice013) (sel11 slice014) (sel11 slice020) (sel11 slice021) (sel11 slice022) (sel11 slice023) (sel11 slice024) (sel11 slice030) (sel11 slice031) (sel11 slice032) (sel11 slice033) (sel11 slice034) (sel11 slice040) (sel11 slice041) (sel11 slice042) (sel11 slice043) (sel11 slice044)
    (sel11 slice100) (sel11 slice101) (sel11 slice102) (sel11 slice103) (sel11 slice104) (sel11 slice110) (sel11 slice111) (sel11 slice112) (sel11 slice113) (sel11 slice114) (sel11 slice120) (sel11 slice121) (sel11 slice122) (sel11 slice123) (sel11 slice124) (sel11 slice130) (sel11 slice131) (sel11 slice132) (sel11 slice133) (sel11 slice134) (sel11 slice140) (sel11 slice141) (sel11 slice142) (sel11 slice143) (sel11 slice144)
    (sel11 slice200) (sel11 slice201) (sel11 slice202) (sel11 slice203) (sel11 slice204) (sel11 slice210) (sel11 slice211) (sel11 slice212) (sel11 slice213) (sel11 slice214) (sel11 slice220) (sel11 slice221) (sel11 slice222) (sel11 slice223) (sel11 slice224) (sel11 slice230) (sel11 slice231) (sel11 slice232) (sel11 slice233) (sel11 slice234) (sel11 slice240) (sel11 slice241) (sel11 slice242) (sel11 slice243) (sel11 slice244)
    (sel11 slice300) (sel11 slice301) (sel11 slice302) (sel11 slice303) (sel11 slice304) (sel11 slice310) (sel11 slice311) (sel11 slice312) (sel11 slice313) (sel11 slice314) (sel11 slice320) (sel11 slice321) (sel11 slice322) (sel11 slice323) (sel11 slice324) (sel11 slice330) (sel11 slice331) (sel11 slice332) (sel11 slice333) (sel11 slice334) (sel11 slice340) (sel11 slice341) (sel11 slice342) (sel11 slice343) (sel11 slice344)
    (sel11 slice400) (sel11 slice401) (sel11 slice402) (sel11 slice403) (sel11 slice404) (sel11 slice410) (sel11 slice411) (sel11 slice412) (sel11 slice413) (sel11 slice414) (sel11 slice420) (sel11 slice421) (sel11 slice422) (sel11 slice423) (sel11 slice424) (sel11 slice430) (sel11 slice431) (sel11 slice432) (sel11 slice433) (sel11 slice434) (sel11 slice440) (sel11 slice441) (sel11 slice442) (sel11 slice443) (sel11 slice444)

theorem Sr1 : (∑ x ∈ R, if Pt x then 0 else r1 x) =
    ((0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) +
      ((0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) +
      ((0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) +
      ((0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) +
      ((0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) :=
  sumR125 (fun x => if Pt x then 0 else r1 x)
    0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    (sel12 slice000) (sel12 slice001) (sel12 slice002) (sel12 slice003) (sel12 slice004) (sel12 slice010) (sel12 slice011) (sel12 slice012) (sel12 slice013) (sel12 slice014) (sel12 slice020) (sel12 slice021) (sel12 slice022) (sel12 slice023) (sel12 slice024) (sel12 slice030) (sel12 slice031) (sel12 slice032) (sel12 slice033) (sel12 slice034) (sel12 slice040) (sel12 slice041) (sel12 slice042) (sel12 slice043) (sel12 slice044)
    (sel12 slice100) (sel12 slice101) (sel12 slice102) (sel12 slice103) (sel12 slice104) (sel12 slice110) (sel12 slice111) (sel12 slice112) (sel12 slice113) (sel12 slice114) (sel12 slice120) (sel12 slice121) (sel12 slice122) (sel12 slice123) (sel12 slice124) (sel12 slice130) (sel12 slice131) (sel12 slice132) (sel12 slice133) (sel12 slice134) (sel12 slice140) (sel12 slice141) (sel12 slice142) (sel12 slice143) (sel12 slice144)
    (sel12 slice200) (sel12 slice201) (sel12 slice202) (sel12 slice203) (sel12 slice204) (sel12 slice210) (sel12 slice211) (sel12 slice212) (sel12 slice213) (sel12 slice214) (sel12 slice220) (sel12 slice221) (sel12 slice222) (sel12 slice223) (sel12 slice224) (sel12 slice230) (sel12 slice231) (sel12 slice232) (sel12 slice233) (sel12 slice234) (sel12 slice240) (sel12 slice241) (sel12 slice242) (sel12 slice243) (sel12 slice244)
    (sel12 slice300) (sel12 slice301) (sel12 slice302) (sel12 slice303) (sel12 slice304) (sel12 slice310) (sel12 slice311) (sel12 slice312) (sel12 slice313) (sel12 slice314) (sel12 slice320) (sel12 slice321) (sel12 slice322) (sel12 slice323) (sel12 slice324) (sel12 slice330) (sel12 slice331) (sel12 slice332) (sel12 slice333) (sel12 slice334) (sel12 slice340) (sel12 slice341) (sel12 slice342) (sel12 slice343) (sel12 slice344)
    (sel12 slice400) (sel12 slice401) (sel12 slice402) (sel12 slice403) (sel12 slice404) (sel12 slice410) (sel12 slice411) (sel12 slice412) (sel12 slice413) (sel12 slice414) (sel12 slice420) (sel12 slice421) (sel12 slice422) (sel12 slice423) (sel12 slice424) (sel12 slice430) (sel12 slice431) (sel12 slice432) (sel12 slice433) (sel12 slice434) (sel12 slice440) (sel12 slice441) (sel12 slice442) (sel12 slice443) (sel12 slice444)

theorem Sr0 : (∑ x ∈ R, if Pt x then 0 else r0 x) =
    ((346 + 116 + 82 + 0 + 420) + (136 + 20 + 0 + 0 + 158) + (62 + 22 + 0 + 0 + 62) + (0 + 0 + 0 + 0 + 0) + (420 + 156 + 64 + 0 + 72)) +
      ((168 + 82 + 0 + 0 + 132) + (40 + 0 + 0 + 0 + 42) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (174 + 0 + 0 + 0 + 58)) +
      ((60 + 0 + 0 + 0 + 20) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (20 + 0 + 0 + 0 + 20)) +
      ((66 + 0 + 0 + 0 + 22) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (22 + 0 + 0 + 0 + 22)) +
      ((290 + 280 + 22 + 0 + 160) + (262 + 62 + 0 + 0 + 80) + (44 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (156 + 62 + 22 + 0 + 0)) :=
  sumR125 (fun x => if Pt x then 0 else r0 x)
    346 116 82 0 420 136 20 0 0 158 62 22 0 0 62 0 0 0 0 0 420 156 64 0 72
    168 82 0 0 132 40 0 0 0 42 0 0 0 0 0 0 0 0 0 0 174 0 0 0 58
    60 0 0 0 20 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 20 0 0 0 20
    66 0 0 0 22 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 22 0 0 0 22
    290 280 22 0 160 262 62 0 0 80 44 0 0 0 0 0 0 0 0 0 156 62 22 0 0
    (sel13 slice000) (sel13 slice001) (sel13 slice002) (sel13 slice003) (sel13 slice004) (sel13 slice010) (sel13 slice011) (sel13 slice012) (sel13 slice013) (sel13 slice014) (sel13 slice020) (sel13 slice021) (sel13 slice022) (sel13 slice023) (sel13 slice024) (sel13 slice030) (sel13 slice031) (sel13 slice032) (sel13 slice033) (sel13 slice034) (sel13 slice040) (sel13 slice041) (sel13 slice042) (sel13 slice043) (sel13 slice044)
    (sel13 slice100) (sel13 slice101) (sel13 slice102) (sel13 slice103) (sel13 slice104) (sel13 slice110) (sel13 slice111) (sel13 slice112) (sel13 slice113) (sel13 slice114) (sel13 slice120) (sel13 slice121) (sel13 slice122) (sel13 slice123) (sel13 slice124) (sel13 slice130) (sel13 slice131) (sel13 slice132) (sel13 slice133) (sel13 slice134) (sel13 slice140) (sel13 slice141) (sel13 slice142) (sel13 slice143) (sel13 slice144)
    (sel13 slice200) (sel13 slice201) (sel13 slice202) (sel13 slice203) (sel13 slice204) (sel13 slice210) (sel13 slice211) (sel13 slice212) (sel13 slice213) (sel13 slice214) (sel13 slice220) (sel13 slice221) (sel13 slice222) (sel13 slice223) (sel13 slice224) (sel13 slice230) (sel13 slice231) (sel13 slice232) (sel13 slice233) (sel13 slice234) (sel13 slice240) (sel13 slice241) (sel13 slice242) (sel13 slice243) (sel13 slice244)
    (sel13 slice300) (sel13 slice301) (sel13 slice302) (sel13 slice303) (sel13 slice304) (sel13 slice310) (sel13 slice311) (sel13 slice312) (sel13 slice313) (sel13 slice314) (sel13 slice320) (sel13 slice321) (sel13 slice322) (sel13 slice323) (sel13 slice324) (sel13 slice330) (sel13 slice331) (sel13 slice332) (sel13 slice333) (sel13 slice334) (sel13 slice340) (sel13 slice341) (sel13 slice342) (sel13 slice343) (sel13 slice344)
    (sel13 slice400) (sel13 slice401) (sel13 slice402) (sel13 slice403) (sel13 slice404) (sel13 slice410) (sel13 slice411) (sel13 slice412) (sel13 slice413) (sel13 slice414) (sel13 slice420) (sel13 slice421) (sel13 slice422) (sel13 slice423) (sel13 slice424) (sel13 slice430) (sel13 slice431) (sel13 slice432) (sel13 slice433) (sel13 slice434) (sel13 slice440) (sel13 slice441) (sel13 slice442) (sel13 slice443) (sel13 slice444)

/-- From the six pointwise identities to the identity between the sums, for any finite set. -/
theorem sum_lin {α : Type} (s : Finset α) (f r1' r0' q2' q1' q0' : α → ℕ) (N : ℕ)
    (hpt : ∀ x ∈ s, 2 * f x + r1' x * N + r0' x = q2' x * (N * N) + q1' x * N + q0' x) :
    2 * ∑ x ∈ s, f x + (∑ x ∈ s, r1' x) * N + ∑ x ∈ s, r0' x =
      (∑ x ∈ s, q2' x) * (N * N) + (∑ x ∈ s, q1' x) * N + ∑ x ∈ s, q0' x := by
  have key := sum_congr rfl hpt
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at key
  exact key

theorem bd_small (N S : ℕ) (hS : (∑ x ∈ R, if Pt x then 0 else FT x N) = S) : #(Bd N) = S :=
  (bad_card N).trans hS

/-- Twice the number of bad count vectors of sum `N`, for `N ≥ 7`. -/
theorem bd_eq (N : ℕ) (hN : 7 ≤ N) :
    2 * #(Bd N) + 0 * N + 4524 = 0 * (N * N) + 462 * N + 3394 := by
  obtain h | h | h | h | h : N = 7 ∨ N = 8 ∨ N = 9 ∨ N = 10 ∨ 11 ≤ N := by omega
  · have h' : #(Bd N) =
        ((101 + 57 + 39 + 23 + 33) + (57 + 31 + 16 + 12 + 15) + (39 + 17 + 7 + 5 + 4) + (23 + 12 + 5 + 2 + 1) + (33 + 14 + 5 + 1 + 0)) +
      ((55 + 27 + 12 + 11 + 14) + (26 + 6 + 2 + 3 + 5) + (14 + 0 + 1 + 2 + 1) + (10 + 4 + 2 + 1 + 0) + (14 + 5 + 1 + 0 + 0)) +
      ((32 + 16 + 5 + 6 + 5) + (17 + 6 + 1 + 2 + 1) + (5 + 1 + 1 + 1 + 0) + (5 + 3 + 1 + 0 + 0) + (5 + 1 + 0 + 0 + 0)) +
      ((29 + 18 + 7 + 4 + 1) + (18 + 7 + 3 + 1 + 0) + (7 + 3 + 1 + 0 + 0) + (4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0)) +
      ((23 + 15 + 3 + 0 + 0) + (14 + 5 + 1 + 0 + 0) + (4 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) := by
      rw [h]
      exact bd_small 7 _ S7
    have hNN : N * N = 49 := by
      subst h
      norm_num
    omega
  · have h' : #(Bd N) =
        ((120 + 63 + 43 + 22 + 56) + (64 + 32 + 14 + 10 + 27) + (41 + 16 + 6 + 4 + 9) + (23 + 10 + 3 + 1 + 3) + (56 + 26 + 10 + 3 + 1)) +
      ((64 + 31 + 11 + 8 + 25) + (28 + 6 + 2 + 2 + 8) + (14 + 0 + 0 + 0 + 3) + (9 + 0 + 1 + 2 + 1) + (24 + 9 + 3 + 1 + 0)) +
      ((34 + 16 + 2 + 3 + 11) + (17 + 3 + 0 + 1 + 3) + (3 + 0 + 0 + 0 + 1) + (2 + 1 + 1 + 1 + 0) + (10 + 4 + 1 + 0 + 0)) +
      ((32 + 16 + 5 + 6 + 5) + (17 + 6 + 1 + 2 + 1) + (5 + 1 + 1 + 1 + 0) + (5 + 3 + 1 + 0 + 0) + (5 + 1 + 0 + 0 + 0)) +
      ((39 + 31 + 8 + 2 + 0) + (28 + 12 + 4 + 1 + 0) + (10 + 2 + 0 + 0 + 0) + (3 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) := by
      rw [h]
      exact bd_small 8 _ S8
    have hNN : N * N = 64 := by
      subst h
      norm_num
    omega
  · have h' : #(Bd N) =
        ((139 + 69 + 47 + 22 + 78) + (71 + 33 + 14 + 8 + 37) + (44 + 17 + 6 + 3 + 13) + (22 + 8 + 3 + 0 + 4) + (79 + 36 + 13 + 4 + 4)) +
      ((73 + 35 + 11 + 7 + 33) + (30 + 6 + 2 + 2 + 10) + (14 + 0 + 0 + 0 + 3) + (9 + 0 + 0 + 0 + 3) + (33 + 9 + 4 + 3 + 1)) +
      ((37 + 16 + 2 + 1 + 14) + (17 + 3 + 0 + 0 + 4) + (3 + 0 + 0 + 0 + 1) + (1 + 0 + 0 + 0 + 1) + (12 + 5 + 2 + 1 + 0)) +
      ((34 + 16 + 2 + 3 + 11) + (17 + 3 + 0 + 1 + 3) + (3 + 0 + 0 + 0 + 1) + (2 + 1 + 1 + 1 + 0) + (10 + 4 + 1 + 0 + 0)) +
      ((55 + 45 + 12 + 6 + 2) + (41 + 18 + 5 + 3 + 1) + (14 + 3 + 1 + 0 + 0) + (7 + 2 + 0 + 0 + 0) + (3 + 0 + 0 + 0 + 0)) := by
      rw [h]
      exact bd_small 9 _ S9
    have hNN : N * N = 81 := by
      subst h
      norm_num
    omega
  · have h' : #(Bd N) =
        ((158 + 75 + 51 + 22 + 100) + (78 + 34 + 14 + 8 + 45) + (47 + 18 + 6 + 3 + 16) + (22 + 8 + 3 + 0 + 4) + (101 + 44 + 16 + 4 + 8)) +
      ((82 + 39 + 11 + 7 + 40) + (32 + 6 + 2 + 2 + 12) + (14 + 0 + 0 + 0 + 3) + (9 + 0 + 0 + 0 + 3) + (42 + 9 + 4 + 3 + 4)) +
      ((40 + 16 + 2 + 1 + 15) + (17 + 3 + 0 + 0 + 4) + (3 + 0 + 0 + 0 + 1) + (1 + 0 + 0 + 0 + 1) + (13 + 5 + 2 + 1 + 1)) +
      ((37 + 16 + 2 + 1 + 14) + (17 + 3 + 0 + 0 + 4) + (3 + 0 + 0 + 0 + 1) + (1 + 0 + 0 + 0 + 1) + (12 + 5 + 2 + 1 + 0)) +
      ((70 + 59 + 13 + 8 + 8) + (54 + 21 + 5 + 4 + 4) + (16 + 3 + 1 + 0 + 0) + (8 + 3 + 1 + 0 + 0) + (10 + 2 + 0 + 0 + 0)) := by
      rw [h]
      exact bd_small 10 _ S10
    have hNN : N * N = 100 := by
      subst h
      norm_num
    omega
  · have hpt : ∀ x ∈ R, 2 * (if Pt x then 0 else FT x N) + (if Pt x then 0 else r1 x) * N +
        (if Pt x then 0 else r0 x) = (if Pt x then 0 else q2 x) * (N * N) +
        (if Pt x then 0 else q1 x) * N + (if Pt x then 0 else q0 x) := by
      intro x hx
      split_ifs with hP
      · omega
      · exact lin x hx hP N h
    have key := sum_lin R (fun x => if Pt x then 0 else FT x N) (fun x => if Pt x then 0 else r1 x)
      (fun x => if Pt x then 0 else r0 x) (fun x => if Pt x then 0 else q2 x)
      (fun x => if Pt x then 0 else q1 x) (fun x => if Pt x then 0 else q0 x) N hpt
    rw [Sq2, Sq1, Sq0, Sr1, Sr0] at key
    have hbc := bad_card N
    omega

/-- A value of the sequence from the number of bad count vectors of that sum. -/
theorem a_small (N C S : ℕ) (hC : (N + 6).choose 6 = C)
    (hS : (∑ x ∈ R, if Pt x then 0 else FT x N) = S) (n : ℕ) (hn : n + 3 = N) : a n + S = C := by
  subst hn
  have h1 := a_eq n
  have h2 := T_add_Bd (n + 3)
  have h3 := bd_small (n + 3) S hS
  omega

theorem av1 : (a 1 : ℤ) = 1 := by
  have hC : (4 + 6).choose 6 = 210 := by
    have hc := choose6 4
    omega
  have h := a_small 4 210 _ hC S4 1 rfl
  clear hC
  have h5 : a 1 = 1 :=
    Nat.add_right_cancel (h.trans (show (210 : ℕ) = 1 + (((35 + 20 + 10 + 4 + 1) + (20 + 10 + 4 + 1 + 0) + (10 + 4 + 1 + 0 + 0) + (4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0)) +
      ((20 + 10 + 4 + 1 + 0) + (10 + 4 + 1 + 0 + 0) + (4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) +
      ((10 + 4 + 1 + 0 + 0) + (4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) +
      ((4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) +
      ((0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0))) by norm_num))
  exact_mod_cast h5

theorem av2 : (a 2 : ℤ) = 1 := by
  have hC : (5 + 6).choose 6 = 462 := by
    have hc := choose6 5
    omega
  have h := a_small 5 462 _ hC S5 2 rfl
  clear hC
  have h5 : a 2 = 1 :=
    Nat.add_right_cancel (h.trans (show (462 : ℕ) = 1 + (((56 + 35 + 20 + 10 + 5) + (35 + 20 + 10 + 4 + 1) + (20 + 10 + 4 + 1 + 0) + (10 + 4 + 1 + 0 + 0) + (5 + 1 + 0 + 0 + 0)) +
      ((35 + 20 + 10 + 4 + 1) + (20 + 10 + 4 + 1 + 0) + (10 + 4 + 1 + 0 + 0) + (4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0)) +
      ((20 + 10 + 4 + 1 + 0) + (10 + 4 + 1 + 0 + 0) + (4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) +
      ((10 + 4 + 1 + 0 + 0) + (4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) +
      ((4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0))) by norm_num))
  exact_mod_cast h5

theorem av3 : (a 3 : ℤ) = 136 := by
  have hC : (6 + 6).choose 6 = 924 := by
    have hc := choose6 6
    omega
  have h := a_small 6 924 _ hC S6 3 rfl
  clear hC
  have h5 : a 3 = 136 :=
    Nat.add_right_cancel (h.trans (show (924 : ℕ) = 136 + (((80 + 49 + 33 + 18 + 15) + (50 + 31 + 15 + 10 + 5) + (32 + 17 + 8 + 3 + 1) + (18 + 9 + 4 + 1 + 0) + (15 + 5 + 1 + 0 + 0)) +
      ((47 + 24 + 16 + 9 + 5) + (24 + 9 + 4 + 4 + 1) + (16 + 4 + 2 + 1 + 0) + (9 + 4 + 1 + 0 + 0) + (5 + 1 + 0 + 0 + 0)) +
      ((29 + 18 + 7 + 4 + 1) + (18 + 7 + 3 + 1 + 0) + (7 + 3 + 1 + 0 + 0) + (4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0)) +
      ((20 + 10 + 4 + 1 + 0) + (10 + 4 + 1 + 0 + 0) + (4 + 1 + 0 + 0 + 0) + (1 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) +
      ((10 + 5 + 0 + 0 + 0) + (5 + 1 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0))) by norm_num))
  exact_mod_cast h5

/-- The closed form for `n ≥ 4`. -/
theorem a_closedZ (n : ℕ) (hn : 4 ≤ n) :
    720 * (a n : ℤ) =
      (n : ℤ) ^ 6 + 39 * (n : ℤ) ^ 5 + 625 * (n : ℤ) ^ 4 + 5265 * (n : ℤ) ^ 3 + 24574 * (n : ℤ) ^ 2 - 106104 * (n : ℤ) - 31680 := by
  have h1 := a_eq n
  have h2 := T_add_Bd (n + 3)
  have h3 := bd_eq (n + 3) (by omega)
  have h4 := choose6 (n + 3)
  have h1z : (a n : ℤ) = ((#(T (n + 3)) : ℕ) : ℤ) := by exact_mod_cast h1
  have h2z : ((#(T (n + 3)) : ℕ) : ℤ) + ((#(Bd (n + 3)) : ℕ) : ℤ) =
      (((n + 3 + 6).choose 6 : ℕ) : ℤ) := by exact_mod_cast h2
  have h3z : 2 * ((#(Bd (n + 3)) : ℕ) : ℤ) + 0 * ((n : ℤ) + 3) + 4524 =
      0 * (((n : ℤ) + 3) * ((n : ℤ) + 3)) + 462 * ((n : ℤ) + 3) + 3394 := by exact_mod_cast h3
  have h4z : 720 * (((n + 3 + 6).choose 6 : ℕ) : ℤ) =
      ((n : ℤ) + 3 + 1) * ((n : ℤ) + 3 + 2) * ((n : ℤ) + 3 + 3) * ((n : ℤ) + 3 + 4) * ((n : ℤ) + 3 + 5) * ((n : ℤ) + 3 + 6) := by exact_mod_cast h4
  linear_combination 720 * h1z + 720 * h2z + h4z - 360 * h3z

theorem av4 : (a 4 : ℤ) = 664 := by
  have := a_closedZ 4 (by norm_num)
  push_cast at this
  linarith

theorem av5 : (a 5 : ℤ) = 1720 := by
  have := a_closedZ 5 (by norm_num)
  push_cast at this
  linarith

theorem av6 : (a 6 : ℤ) = 3491 := by
  have := a_closedZ 6 (by norm_num)
  push_cast at this
  linarith

theorem av7 : (a 7 : ℤ) = 6263 := by
  have := a_closedZ 7 (by norm_num)
  push_cast at this
  linarith

theorem av8 : (a 8 : ℤ) = 10400 := by
  have := a_closedZ 8 (by norm_num)
  push_cast at this
  linarith

theorem av9 : (a 9 : ℤ) = 16357 := by
  have := a_closedZ 9 (by norm_num)
  push_cast at this
  linarith

theorem av10 : (a 10 : ℤ) = 24694 := by
  have := a_closedZ 10 (by norm_num)
  push_cast at this
  linarith

theorem recurrence (n : ℕ) (hn : 10 < n) :
    (a n : ℤ) = 7 * (a (n - 1) : ℤ) - 21 * (a (n - 2) : ℤ) + 35 * (a (n - 3) : ℤ) - 35 * (a (n - 4) : ℤ) + 21 * (a (n - 5) : ℤ) - 7 * (a (n - 6) : ℤ) + (a (n - 7) : ℤ) := by
  have h0 := a_closedZ n (by omega)
  have h1 := a_closedZ (n - 1) (by omega)
  have h2 := a_closedZ (n - 2) (by omega)
  have h3 := a_closedZ (n - 3) (by omega)
  have h4 := a_closedZ (n - 4) (by omega)
  have h5 := a_closedZ (n - 5) (by omega)
  have h6 := a_closedZ (n - 6) (by omega)
  have h7 := a_closedZ (n - 7) (by omega)
  push_cast [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega, show 5 ≤ n by omega, show 6 ≤ n by omega, show 7 ≤ n by omega] at h1 h2 h3 h4 h5 h6 h7
  linarith

open PowerSeries in
theorem gen_fun :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) *
        ((1 - X) ^ 7 : PowerSeries ℤ) =
      X * (1 - 6 * X + 150 * X ^ 2 - 302 * X ^ 3 - 72 * X ^ 4 + 649 * X ^ 5 - 548 * X ^ 6 + 60 * X ^ 7 + 102 * X ^ 8 - 33 * X ^ 9) := by
  set A : PowerSeries ℤ := PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ))
    with hA
  have hl : A * ((1 : PowerSeries ℤ) - X) ^ 7 =
      A - C (7 : ℤ) * (A * X ^ 1) + C (21 : ℤ) * (A * X ^ 2) - C (35 : ℤ) * (A * X ^ 3) + C (35 : ℤ) * (A * X ^ 4) - C (21 : ℤ) * (A * X ^ 5) + C (7 : ℤ) * (A * X ^ 6) - A * X ^ 7 := by
    simp only [map_ofNat]
    ring
  have hrhs : (X : PowerSeries ℤ) * (1 - 6 * X + 150 * X ^ 2 - 302 * X ^ 3 - 72 * X ^ 4 + 649 * X ^ 5 - 548 * X ^ 6 + 60 * X ^ 7 + 102 * X ^ 8 - 33 * X ^ 9) =
      C (1 : ℤ) * X ^ 1 - C (6 : ℤ) * X ^ 2 + C (150 : ℤ) * X ^ 3 - C (302 : ℤ) * X ^ 4 - C (72 : ℤ) * X ^ 5 + C (649 : ℤ) * X ^ 6 - C (548 : ℤ) * X ^ 7 + C (60 : ℤ) * X ^ 8 + C (102 : ℤ) * X ^ 9 - C (33 : ℤ) * X ^ 10 := by
    simp only [map_one, map_ofNat]
    ring
  rw [hl, hrhs]
  ext k
  simp only [map_sub, map_add, coeff_C_mul_X_pow]
  simp only [coeff_C_mul, coeff_mul_X_pow', hA, coeff_mk]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
  · simp
  · norm_num [av1]
  · norm_num [av1, av2]
  · norm_num [av1, av2, av3]
  · norm_num [av1, av2, av3, av4]
  · norm_num [av1, av2, av3, av4, av5]
  · norm_num [av1, av2, av3, av4, av5, av6]
  · norm_num [av1, av2, av3, av4, av5, av6, av7]
  · norm_num [av1, av2, av3, av4, av5, av6, av7, av8]
  · norm_num [av2, av3, av4, av5, av6, av7, av8, av9]
  · norm_num [av3, av4, av5, av6, av7, av8, av9, av10]
  · simp only [show ¬ (j + 11 = 0) by omega, show 1 ≤ j + 11 by omega, show 2 ≤ j + 11 by omega,
      show 3 ≤ j + 11 by omega, show 4 ≤ j + 11 by omega, show 5 ≤ j + 11 by omega,
      show 6 ≤ j + 11 by omega, show 7 ≤ j + 11 by omega,
      show j + 11 - 1 = j + 10 by omega, show j + 11 - 2 = j + 9 by omega,
      show j + 11 - 3 = j + 8 by omega, show j + 11 - 4 = j + 7 by omega,
      show j + 11 - 5 = j + 6 by omega, show j + 11 - 6 = j + 5 by omega,
      show j + 11 - 7 = j + 4 by omega, show ¬ (j + 10 = 0) by omega,
      show ¬ (j + 9 = 0) by omega, show ¬ (j + 8 = 0) by omega,
      show ¬ (j + 7 = 0) by omega, show ¬ (j + 6 = 0) by omega,
      show ¬ (j + 5 = 0) by omega, show ¬ (j + 4 = 0) by omega,
      show ¬ (j + 11 = 1) by omega, show ¬ (j + 11 = 2) by omega,
      show ¬ (j + 11 = 3) by omega, show ¬ (j + 11 = 4) by omega,
      show ¬ (j + 11 = 5) by omega, show ¬ (j + 11 = 6) by omega,
      show ¬ (j + 11 = 7) by omega, show ¬ (j + 11 = 8) by omega,
      show ¬ (j + 11 = 9) by omega, show ¬ (j + 11 = 10) by omega, if_true, if_false]
    have h0 := a_closedZ (j + 11) (by omega)
    have h1 := a_closedZ (j + 10) (by omega)
    have h2 := a_closedZ (j + 9) (by omega)
    have h3 := a_closedZ (j + 8) (by omega)
    have h4 := a_closedZ (j + 7) (by omega)
    have h5 := a_closedZ (j + 6) (by omega)
    have h6 := a_closedZ (j + 5) (by omega)
    have h7 := a_closedZ (j + 4) (by omega)
    push_cast at h0 h1 h2 h3 h4 h5 h6 h7
    linarith

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a183901.main :=
  ⟨OMA.Helpers.gen_fun, OMA.Helpers.recurrence⟩
