import OMAStatements.S_arxiv_2603_17029

open OMA.S_arxiv_2603_17029

namespace OMA.P_arxiv_2603_17029

/-! ### 1. The 48-vertex Neumaier graph on `Fin 48 ≃ Fin 3 × Fin 4 × Fin 4` -/

private def om (a b : ℕ) : ℕ := if a / 2 = b / 2 then 0 else 1

private def pIdx (a b : ℕ) : ℕ := 2 * om a b + (a + b) % 2

private def p2Idx (a b : ℕ) : ℕ := 2 * om a b + (a + b + a / 2) % 2

private def q0 (u v : Fin 48) : Bool :=
  let k1 := u.val / 16
  let a1 := (u.val % 16) / 4
  let b1 := u.val % 4
  let k2 := v.val / 16
  let a2 := (v.val % 16) / 4
  let b2 := v.val % 4
  if k1 == k2 then (a1 == a2) != (b1 == b2)
  else if (k1 + 1) % 3 == k2 then pIdx a1 b1 == p2Idx a2 b2
  else p2Idx a1 b1 == pIdx a2 b2

private lemma q1 (u : Fin 48) : q0 u u = false := by
  simp [q0]

private lemma q2 (a b : ℕ) : (a == b) = (b == a) := by
  apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; exact eq_comm

private lemma q3 (u v : Fin 48) : q0 u v = q0 v u := by
  dsimp only [q0]
  have hk1 : u.val / 16 < 3 := by omega
  have hk2 : v.val / 16 < 3 := by omega
  by_cases h12 : u.val / 16 = v.val / 16
  · simp [h12, q2]
  · have hne1 : (u.val / 16 == v.val / 16) = false := beq_false_of_ne h12
    have hne2 : (v.val / 16 == u.val / 16) = false := beq_false_of_ne (Ne.symm h12)
    rw [hne1, hne2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hstep : (u.val / 16 + 1) % 3 = v.val / 16
    · have hstep' : (v.val / 16 + 1) % 3 ≠ u.val / 16 := by omega
      rw [beq_iff_eq.mpr hstep, beq_false_of_ne hstep']
      simp only [↓reduceIte, Bool.false_eq_true, q2]
    · have hstep' : (v.val / 16 + 1) % 3 = u.val / 16 := by omega
      rw [beq_false_of_ne hstep, beq_iff_eq.mpr hstep']
      simp only [Bool.false_eq_true, ↓reduceIte, q2]

private def G48 : SimpleGraph (Fin 48) where
  Adj u v := q0 u v = true
  symm := ⟨fun u v h => by rw [q3]; exact h⟩
  loopless := ⟨fun u h => by rw [q1] at h; exact Bool.false_ne_true h⟩

local instance : DecidableRel G48.Adj := fun u v => inferInstanceAs (Decidable (q0 u v = true))

/-! ### 2. The 9-relation equitable partition `relIdx` -/

private def relIdx (u v : Fin 48) : Fin 9 :=
  let k1 := u.val / 16
  let a1 := (u.val % 16) / 4
  let b1 := u.val % 4
  let k2 := v.val / 16
  let a2 := (v.val % 16) / 4
  let b2 := v.val % 4
  if k1 == k2 then
    if u == v then 0
    else if om a1 b1 == om a2 b2 then
      if q0 u v then 1
      else if (pIdx a1 b1 == pIdx a2 b2) && (p2Idx a1 b1 == p2Idx a2 b2) then 2
      else 3
    else if q0 u v then 4 else 5
  else
    if q0 u v then 6
    else if om a1 b1 == om a2 b2 then 7 else 8

private lemma q4 (u v : Fin 48) : relIdx u v = 0 ↔ u = v := by
  constructor
  · intro h
    dsimp only [relIdx] at h
    split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8
    · exact beq_iff_eq.mp h2
    all_goals exact absurd h (by decide)
  · rintro rfl
    simp [relIdx]

/-! ### 3. Transitive automorphisms preserving `q0` and `relIdx` -/

private def mkV (k a b : ℕ) (hk : k < 3) (ha : a < 4) (hb : b < 4) : Fin 48 :=
  ⟨16 * k + 4 * a + b, by omega⟩

private lemma q5 {k a b : ℕ} (hk : k < 3) (ha : a < 4) (hb : b < 4) :
    (mkV k a b hk ha hb).val / 16 = k ∧
    ((mkV k a b hk ha hb).val % 16) / 4 = a ∧
    (mkV k a b hk ha hb).val % 4 = b := by
  dsimp only [mkV]; omega

private def xor1 (x : ℕ) : ℕ := if x % 2 = 0 then x + 1 else x - 1
private def xor2 (x : ℕ) : ℕ := if x < 2 then x + 2 else x - 2
private def xor3 (x : ℕ) : ℕ := 3 - x

private lemma q6 {x : ℕ} (hx : x < 4) : xor1 x < 4 := by interval_cases x <;> decide
private lemma q7 {x : ℕ} (hx : x < 4) : xor2 x < 4 := by interval_cases x <;> decide
private lemma q8 {x : ℕ} (hx : x < 4) : xor3 x < 4 := by interval_cases x <;> decide

private def q9 (u : Fin 48) : Fin 48 :=
  mkV ((u.val / 16 + 1) % 3) ((u.val % 16) / 4) (u.val % 4) (by omega) (by omega) (by omega)

private def q10 (u : Fin 48) : Fin 48 :=
  mkV (u.val / 16) (xor1 ((u.val % 16) / 4)) (u.val % 4) (by omega) (q6 (by omega)) (by omega)

private def q11 (u : Fin 48) : Fin 48 :=
  mkV (u.val / 16) ((u.val % 16) / 4) (xor1 (u.val % 4)) (by omega) (by omega) (q6 (by omega))

private def q12 (u : Fin 48) : Fin 48 :=
  mkV (u.val / 16) ((u.val % 16) / 4) (xor2 (u.val % 4)) (by omega) (by omega) (q7 (by omega))

private def q13 (u : Fin 48) : Fin 48 :=
  let k := u.val / 16
  let a := (u.val % 16) / 4
  let b := u.val % 4
  if k = 0 then mkV 0 (xor2 a) (xor2 b) (by omega) (q7 (by omega)) (q7 (by omega))
  else if k = 1 then u
  else mkV 2 (xor2 a) (xor3 b) (by omega) (q7 (by omega)) (q8 (by omega))

private lemma q14 (u v : Fin 48) : q0 (q9 u) (q9 v) = q0 u v := by
  dsimp only [q0, q9, mkV]
  have hu : u.val < 48 := u.isLt; have hv : v.val < 48 := v.isLt
  have h1 : (16 * ((u.val / 16 + 1) % 3) + 4 * (u.val % 16 / 4) + u.val % 4) / 16 = (u.val / 16 + 1) % 3 := by omega
  have h2 : (16 * ((u.val / 16 + 1) % 3) + 4 * (u.val % 16 / 4) + u.val % 4) % 16 / 4 = u.val % 16 / 4 := by omega
  have h3 : (16 * ((u.val / 16 + 1) % 3) + 4 * (u.val % 16 / 4) + u.val % 4) % 4 = u.val % 4 := by omega
  have h4 : (16 * ((v.val / 16 + 1) % 3) + 4 * (v.val % 16 / 4) + v.val % 4) / 16 = (v.val / 16 + 1) % 3 := by omega
  have h5 : (16 * ((v.val / 16 + 1) % 3) + 4 * (v.val % 16 / 4) + v.val % 4) % 16 / 4 = v.val % 16 / 4 := by omega
  have h6 : (16 * ((v.val / 16 + 1) % 3) + 4 * (v.val % 16 / 4) + v.val % 4) % 4 = v.val % 4 := by omega
  rw [h1, h2, h3, h4, h5, h6]
  have heq1 : ((u.val / 16 + 1) % 3 == (v.val / 16 + 1) % 3) = (u.val / 16 == v.val / 16) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
  have heq2 : (((u.val / 16 + 1) % 3 + 1) % 3 == (v.val / 16 + 1) % 3) = ((u.val / 16 + 1) % 3 == v.val / 16) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
  rw [heq1, heq2]

private lemma shiftK_inj : Function.Injective q9 := by
  intro u v h
  have hv := congrArg Fin.val h
  dsimp only [q9, mkV] at hv
  exact Fin.ext (by omega)

private lemma q15 (u v : Fin 48) : relIdx (q9 u) (q9 v) = relIdx u v := by
  dsimp only [relIdx]
  rw [q14]
  have hu : u.val < 48 := u.isLt; have hv : v.val < 48 := v.isLt
  have h1 : (q9 u).val / 16 = (u.val / 16 + 1) % 3 := by dsimp [q9, mkV]; omega
  have h2 : (q9 u).val % 16 / 4 = u.val % 16 / 4 := by dsimp [q9, mkV]; omega
  have h3 : (q9 u).val % 4 = u.val % 4 := by dsimp [q9, mkV]; omega
  have h4 : (q9 v).val / 16 = (v.val / 16 + 1) % 3 := by dsimp [q9, mkV]; omega
  have h5 : (q9 v).val % 16 / 4 = v.val % 16 / 4 := by dsimp [q9, mkV]; omega
  have h6 : (q9 v).val % 4 = v.val % 4 := by dsimp [q9, mkV]; omega
  rw [h1, h2, h3, h4, h5, h6]
  have heq1 : ((u.val / 16 + 1) % 3 == (v.val / 16 + 1) % 3) = (u.val / 16 == v.val / 16) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
  have heq2 : (q9 u == q9 v) = (u == v) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; exact shiftK_inj.eq_iff
  rw [heq1, heq2]

private lemma q16 (x1 y1 x2 y2 : ℕ) :
    ((2 * x1 + (y1 + 1) % 2) == (2 * x2 + (y2 + 1) % 2)) =
    ((2 * x1 + y1 % 2) == (2 * x2 + y2 % 2)) := by
  apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega

private lemma q17 {x1 x2 : ℕ} (h1 : x1 ≤ 1) (h2 : x2 ≤ 1) (y1 y2 : ℕ) :
    ((2 * (1 - x1) + y1 % 2) == (2 * (1 - x2) + y2 % 2)) =
    ((2 * x1 + y1 % 2) == (2 * x2 + y2 % 2)) := by
  apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega

private lemma q18 (x y : ℕ) : om x y ≤ 1 := by
  dsimp only [om]; split_ifs <;> omega

private lemma q19 {x : ℕ} (hx : x < 4) : xor1 (xor1 x) = x := by interval_cases x <;> rfl
private lemma q20 {x : ℕ} (hx : x < 4) : xor2 (xor2 x) = x := by interval_cases x <;> rfl
private lemma q21 {x : ℕ} (hx : x < 4) : xor3 (xor3 x) = x := by interval_cases x <;> rfl

private lemma q22 {x y : ℕ} (hx : x < 4) (hy : y < 4) :
    (xor1 x == xor1 y) = (x == y) := by interval_cases x <;> interval_cases y <;> rfl

private lemma q23 {x y : ℕ} (hx : x < 4) (hy : y < 4) :
    (xor2 x == xor2 y) = (x == y) := by interval_cases x <;> interval_cases y <;> rfl

private lemma q24 {x y : ℕ} (hx : x < 4) (hy : y < 4) :
    (xor3 x == xor3 y) = (x == y) := by interval_cases x <;> interval_cases y <;> rfl

private lemma q25 {a b : ℕ} (ha : a < 4) (hb : b < 4) : om (xor1 a) b = om a b := by
  interval_cases a <;> interval_cases b <;> rfl

private lemma q26 {a b : ℕ} (ha : a < 4) (hb : b < 4) : om a (xor1 b) = om a b := by
  interval_cases a <;> interval_cases b <;> rfl

private lemma q27 {a b : ℕ} (ha : a < 4) (hb : b < 4) : om a (xor2 b) = 1 - om a b := by
  interval_cases a <;> interval_cases b <;> rfl

private lemma q28 {a b : ℕ} (ha : a < 4) (hb : b < 4) : om (xor2 a) (xor2 b) = om a b := by
  interval_cases a <;> interval_cases b <;> rfl

private lemma q29 {a b : ℕ} (ha : a < 4) (hb : b < 4) : om (xor2 a) (xor3 b) = om a b := by
  interval_cases a <;> interval_cases b <;> rfl

private lemma q30 {a b : ℕ} (ha : a < 4) (hb : b < 4) :
    pIdx (xor1 a) b = 2 * om a b + (a + b + 1) % 2 := by
  interval_cases a <;> interval_cases b <;> rfl

private lemma q31 {a b : ℕ} (ha : a < 4) (hb : b < 4) :
    p2Idx (xor1 a) b = 2 * om a b + (a + b + a / 2 + 1) % 2 := by
  interval_cases a <;> interval_cases b <;> rfl

private lemma q32 {a b : ℕ} (ha : a < 4) (hb : b < 4) :
    pIdx a (xor1 b) = 2 * om a b + (a + b + 1) % 2 := by
  interval_cases a <;> interval_cases b <;> rfl

private lemma q33 {a b : ℕ} (ha : a < 4) (hb : b < 4) :
    p2Idx a (xor1 b) = 2 * om a b + (a + b + a / 2 + 1) % 2 := by
  interval_cases a <;> interval_cases b <;> rfl

private lemma q34 {a b : ℕ} (ha : a < 4) (hb : b < 4) :
    pIdx a (xor2 b) = 2 * (1 - om a b) + (a + b) % 2 := by
  interval_cases a <;> interval_cases b <;> rfl

private lemma q35 {a b : ℕ} (ha : a < 4) (hb : b < 4) :
    p2Idx a (xor2 b) = 2 * (1 - om a b) + (a + b + a / 2) % 2 := by
  interval_cases a <;> interval_cases b <;> rfl

private lemma q36 {a b : ℕ} (ha : a < 4) (hb : b < 4) :
    pIdx (xor2 a) (xor2 b) = pIdx a b := by
  interval_cases a <;> interval_cases b <;> rfl

private lemma q37 {a b : ℕ} (ha : a < 4) (hb : b < 4) :
    p2Idx (xor2 a) (xor2 b) = 2 * om a b + (a + b + a / 2 + 1) % 2 := by
  interval_cases a <;> interval_cases b <;> rfl

private lemma q38 {a b : ℕ} (ha : a < 4) (hb : b < 4) :
    pIdx (xor2 a) (xor3 b) = 2 * om a b + (a + b + 1) % 2 := by
  interval_cases a <;> interval_cases b <;> rfl

private lemma q39 {a b : ℕ} (ha : a < 4) (hb : b < 4) :
    p2Idx (xor2 a) (xor3 b) = p2Idx a b := by
  interval_cases a <;> interval_cases b <;> rfl

private lemma q40 {u v : Fin 48}
    (hk : u.val / 16 = v.val / 16) (ha : u.val % 16 / 4 = v.val % 16 / 4) (hb : u.val % 4 = v.val % 4) :
    u = v := Fin.ext (by omega)

private lemma q41 (u : Fin 48) :
    (q9 u).val / 16 = (u.val / 16 + 1) % 3 ∧
    (q9 u).val % 16 / 4 = u.val % 16 / 4 ∧
    (q9 u).val % 4 = u.val % 4 :=
  q5 _ _ _

private lemma q42 (u : Fin 48) :
    (q10 u).val / 16 = u.val / 16 ∧
    (q10 u).val % 16 / 4 = xor1 (u.val % 16 / 4) ∧
    (q10 u).val % 4 = u.val % 4 :=
  q5 _ _ _

private lemma q43 (u : Fin 48) : q10 (q10 u) = u := by
  obtain ⟨h1, h2, h3⟩ := q42 u
  obtain ⟨g1, g2, g3⟩ := q42 (q10 u)
  exact q40 (by rw [g1, h1]) (by rw [g2, h2, q19 (by omega)]) (by rw [g3, h3])

private lemma q44 (u v : Fin 48) : q0 (q10 u) (q10 v) = q0 u v := by
  dsimp only [q0]
  obtain ⟨hu1, hu2, hu3⟩ := q42 u
  obtain ⟨hv1, hv2, hv3⟩ := q42 v
  rw [hu1, hu2, hu3, hv1, hv2, hv3]
  by_cases hk : u.val / 16 = v.val / 16
  · rw [beq_iff_eq.mpr hk]; simp only [↓reduceIte]
    rw [q22 (by omega) (by omega)]
  · rw [beq_false_of_ne hk]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [q30 (by omega) (by omega), q31 (by omega) (by omega),
        q30 (by omega) (by omega), q31 (by omega) (by omega)]
    by_cases hs : (u.val / 16 + 1) % 3 = v.val / 16
    · rw [beq_iff_eq.mpr hs]; simp only [↓reduceIte]; exact q16 _ _ _ _
    · rw [beq_false_of_ne hs]; simp only [Bool.false_eq_true, ↓reduceIte]; exact q16 _ _ _ _

private lemma q45 (u v : Fin 48) : relIdx (q10 u) (q10 v) = relIdx u v := by
  dsimp only [relIdx]; rw [q44]
  obtain ⟨hu1, hu2, hu3⟩ := q42 u
  obtain ⟨hv1, hv2, hv3⟩ := q42 v
  rw [hu1, hu2, hu3, hv1, hv2, hv3, q25 (by omega) (by omega), q25 (by omega) (by omega),
      q30 (by omega) (by omega), q30 (by omega) (by omega),
      q31 (by omega) (by omega), q31 (by omega) (by omega)]
  have heq : (q10 u == q10 v) = (u == v) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
    exact ⟨fun h => by rw [← q43 u, ← q43 v, h], fun h => by rw [h]⟩
  rw [heq, q16, q16]
  rfl

private lemma q46 (u : Fin 48) :
    (q11 u).val / 16 = u.val / 16 ∧
    (q11 u).val % 16 / 4 = u.val % 16 / 4 ∧
    (q11 u).val % 4 = xor1 (u.val % 4) :=
  q5 _ _ _

private lemma q47 (u : Fin 48) : q11 (q11 u) = u := by
  obtain ⟨h1, h2, h3⟩ := q46 u
  obtain ⟨g1, g2, g3⟩ := q46 (q11 u)
  exact q40 (by rw [g1, h1]) (by rw [g2, h2]) (by rw [g3, h3, q19 (by omega)])

private lemma q48 (u v : Fin 48) : q0 (q11 u) (q11 v) = q0 u v := by
  dsimp only [q0]
  obtain ⟨hu1, hu2, hu3⟩ := q46 u
  obtain ⟨hv1, hv2, hv3⟩ := q46 v
  rw [hu1, hu2, hu3, hv1, hv2, hv3]
  by_cases hk : u.val / 16 = v.val / 16
  · rw [beq_iff_eq.mpr hk]; simp only [↓reduceIte]
    rw [q22 (by omega) (by omega)]
  · rw [beq_false_of_ne hk]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [q32 (by omega) (by omega), q33 (by omega) (by omega),
        q32 (by omega) (by omega), q33 (by omega) (by omega)]
    by_cases hs : (u.val / 16 + 1) % 3 = v.val / 16
    · rw [beq_iff_eq.mpr hs]; simp only [↓reduceIte]; exact q16 _ _ _ _
    · rw [beq_false_of_ne hs]; simp only [Bool.false_eq_true, ↓reduceIte]; exact q16 _ _ _ _

private lemma q49 (u v : Fin 48) : relIdx (q11 u) (q11 v) = relIdx u v := by
  dsimp only [relIdx]; rw [q48]
  obtain ⟨hu1, hu2, hu3⟩ := q46 u
  obtain ⟨hv1, hv2, hv3⟩ := q46 v
  rw [hu1, hu2, hu3, hv1, hv2, hv3, q26 (by omega) (by omega), q26 (by omega) (by omega),
      q32 (by omega) (by omega), q32 (by omega) (by omega),
      q33 (by omega) (by omega), q33 (by omega) (by omega)]
  have heq : (q11 u == q11 v) = (u == v) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
    exact ⟨fun h => by rw [← q47 u, ← q47 v, h], fun h => by rw [h]⟩
  rw [heq, q16, q16]
  rfl

private lemma q50 (u : Fin 48) :
    (q12 u).val / 16 = u.val / 16 ∧
    (q12 u).val % 16 / 4 = u.val % 16 / 4 ∧
    (q12 u).val % 4 = xor2 (u.val % 4) :=
  q5 _ _ _

private lemma q51 (u : Fin 48) : q12 (q12 u) = u := by
  obtain ⟨h1, h2, h3⟩ := q50 u
  obtain ⟨g1, g2, g3⟩ := q50 (q12 u)
  exact q40 (by rw [g1, h1]) (by rw [g2, h2]) (by rw [g3, h3, q20 (by omega)])

private lemma q52 (u v : Fin 48) : q0 (q12 u) (q12 v) = q0 u v := by
  dsimp only [q0]
  obtain ⟨hu1, hu2, hu3⟩ := q50 u
  obtain ⟨hv1, hv2, hv3⟩ := q50 v
  rw [hu1, hu2, hu3, hv1, hv2, hv3]
  by_cases hk : u.val / 16 = v.val / 16
  · rw [beq_iff_eq.mpr hk]; simp only [↓reduceIte]
    rw [q23 (by omega) (by omega)]
  · rw [beq_false_of_ne hk]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [q34 (by omega) (by omega), q35 (by omega) (by omega),
        q34 (by omega) (by omega), q35 (by omega) (by omega)]
    have ho1 := q18 (u.val % 16 / 4) (u.val % 4)
    have ho2 := q18 (v.val % 16 / 4) (v.val % 4)
    by_cases hs : (u.val / 16 + 1) % 3 = v.val / 16
    · rw [beq_iff_eq.mpr hs]; simp only [↓reduceIte]; exact q17 ho1 ho2 _ _
    · rw [beq_false_of_ne hs]; simp only [Bool.false_eq_true, ↓reduceIte]; exact q17 ho1 ho2 _ _

private lemma q53 (u v : Fin 48) : relIdx (q12 u) (q12 v) = relIdx u v := by
  dsimp only [relIdx]; rw [q52]
  obtain ⟨hu1, hu2, hu3⟩ := q50 u
  obtain ⟨hv1, hv2, hv3⟩ := q50 v
  rw [hu1, hu2, hu3, hv1, hv2, hv3,
      q27 (by omega) (by omega), q27 (by omega) (by omega),
      q34 (by omega) (by omega), q34 (by omega) (by omega),
      q35 (by omega) (by omega), q35 (by omega) (by omega)]
  have ho1 := q18 (u.val % 16 / 4) (u.val % 4)
  have ho2 := q18 (v.val % 16 / 4) (v.val % 4)
  have heq : (q12 u == q12 v) = (u == v) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
    exact ⟨fun h => by rw [← q51 u, ← q51 v, h], fun h => by rw [h]⟩
  have hom : (1 - om (u.val % 16 / 4) (u.val % 4) == 1 - om (v.val % 16 / 4) (v.val % 4)) =
      (om (u.val % 16 / 4) (u.val % 4) == om (v.val % 16 / 4) (v.val % 4)) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
  rw [heq, hom, q17 ho1 ho2, q17 ho1 ho2]
  rfl

private lemma q54 (u : Fin 48) :
    (q13 u).val / 16 = u.val / 16 ∧
    (q13 u).val % 16 / 4 = (if u.val / 16 = 1 then u.val % 16 / 4 else xor2 (u.val % 16 / 4)) ∧
    (q13 u).val % 4 = (if u.val / 16 = 0 then xor2 (u.val % 4)
      else if u.val / 16 = 1 then u.val % 4 else xor3 (u.val % 4)) := by
  have hu : u.val < 48 := u.isLt
  dsimp only [q13]
  by_cases h0 : u.val / 16 = 0
  · rw [if_pos h0, if_neg (by omega), if_pos h0, h0]
    exact q5 _ _ _
  · by_cases h1 : u.val / 16 = 1
    · rw [if_neg h0, if_pos h1, if_pos h1, if_neg h0, if_pos h1]
      exact ⟨rfl, rfl, rfl⟩
    · have h2 : u.val / 16 = 2 := by omega
      rw [if_neg h0, if_neg h1, if_neg h1, if_neg h0, if_neg h1, h2]
      exact q5 _ _ _

private lemma q55 (u : Fin 48) : q13 (q13 u) = u := by
  obtain ⟨h1, h2, h3⟩ := q54 u
  obtain ⟨g1, g2, g3⟩ := q54 (q13 u)
  rw [h1] at g1 g2 g3
  have ha : u.val % 16 / 4 < 4 := by omega
  have hb : u.val % 4 < 4 := by omega
  refine q40 g1 ?_ ?_
  · rw [g2, h2]
    by_cases k1 : u.val / 16 = 1
    · rw [if_pos k1, if_pos k1]
    · rw [if_neg k1, if_neg k1, q20 ha]
  · rw [g3, h3]
    by_cases k0 : u.val / 16 = 0
    · rw [if_pos k0, if_pos k0, q20 hb]
    · by_cases k1 : u.val / 16 = 1
      · rw [if_neg k0, if_pos k1, if_neg k0, if_pos k1]
      · rw [if_neg k0, if_neg k1, if_neg k0, if_neg k1, q21 hb]

private lemma q56 (u : Fin 48) : (q13 u).val / 16 = u.val / 16 :=
  (q54 u).1

private lemma q57 (u : Fin 48) :
    om ((q13 u).val % 16 / 4) ((q13 u).val % 4) = om (u.val % 16 / 4) (u.val % 4) := by
  obtain ⟨_, h2, h3⟩ := q54 u
  rw [h2, h3]
  by_cases h0 : u.val / 16 = 0
  · rw [if_neg (by omega), if_pos h0]; exact q28 (by omega) (by omega)
  · by_cases h1 : u.val / 16 = 1
    · rw [if_pos h1, if_neg h0, if_pos h1]
    · rw [if_neg h1, if_neg h0, if_neg h1]; exact q29 (by omega) (by omega)

private lemma q58 (u : Fin 48) :
    pIdx ((q13 u).val % 16 / 4) ((q13 u).val % 4) =
      if u.val / 16 = 2 then
        2 * om (u.val % 16 / 4) (u.val % 4) + (u.val % 16 / 4 + u.val % 4 + 1) % 2
      else pIdx (u.val % 16 / 4) (u.val % 4) := by
  have hu : u.val < 48 := u.isLt
  obtain ⟨_, h2, h3⟩ := q54 u
  rw [h2, h3]
  by_cases h0 : u.val / 16 = 0
  · rw [if_neg (by omega), if_pos h0, if_neg (by omega)]; exact q36 (by omega) (by omega)
  · by_cases h1 : u.val / 16 = 1
    · rw [if_pos h1, if_neg h0, if_pos h1, if_neg (by omega)]
    · rw [if_neg h1, if_neg h0, if_neg h1, if_pos (by omega)]; exact q38 (by omega) (by omega)

private lemma q59 (u : Fin 48) :
    p2Idx ((q13 u).val % 16 / 4) ((q13 u).val % 4) =
      if u.val / 16 = 0 then
        2 * om (u.val % 16 / 4) (u.val % 4) + (u.val % 16 / 4 + u.val % 4 + u.val % 16 / 4 / 2 + 1) % 2
      else p2Idx (u.val % 16 / 4) (u.val % 4) := by
  have hu : u.val < 48 := u.isLt
  obtain ⟨_, h2, h3⟩ := q54 u
  rw [h2, h3]
  by_cases h0 : u.val / 16 = 0
  · rw [if_neg (by omega), if_pos h0, if_pos h0]; exact q37 (by omega) (by omega)
  · by_cases h1 : u.val / 16 = 1
    · rw [if_pos h1, if_neg h0, if_pos h1, if_neg h0]
    · rw [if_neg h1, if_neg h0, if_neg h1, if_neg h0]; exact q39 (by omega) (by omega)

private lemma q60 (u v : Fin 48) : q0 (q13 u) (q13 v) = q0 u v := by
  dsimp only [q0]
  rw [q56 u, q56 v, q58 u, q58 v, q59 u, q59 v]
  have hu : u.val < 48 := u.isLt; have hv : v.val < 48 := v.isLt
  by_cases hk : u.val / 16 = v.val / 16
  · rw [beq_iff_eq.mpr hk]; simp only [↓reduceIte]
    obtain ⟨_, hua, hub⟩ := q54 u
    obtain ⟨_, hva, hvb⟩ := q54 v
    rw [hua, hub, hva, hvb, ← hk]
    by_cases h0 : u.val / 16 = 0
    · simp only [h0, show (0 : ℕ) ≠ 1 from by decide, ↓reduceIte]
      rw [q23 (by omega) (by omega), q23 (by omega) (by omega)]
    · by_cases h1 : u.val / 16 = 1
      · simp only [h1, show (1 : ℕ) ≠ 0 from by decide, ↓reduceIte]
      · simp only [h0, h1, ↓reduceIte]
        rw [q23 (by omega) (by omega), q24 (by omega) (by omega)]
  · rw [beq_false_of_ne hk]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hcases : u.val / 16 = 0 ∨ u.val / 16 = 1 ∨ u.val / 16 = 2 := by omega
    have hcases' : v.val / 16 = 0 ∨ v.val / 16 = 1 ∨ v.val / 16 = 2 := by omega
    rcases hcases with hu | hu | hu <;> rcases hcases' with hv | hv | hv
    all_goals try omega
    all_goals simp only [hu, hv, Nat.zero_add, Nat.reduceAdd, Nat.reduceMod,
      beq_self_eq_true, ↓reduceIte, Bool.false_eq_true,
      show (1 == 2) = false from rfl, show (2 == 0) = false from rfl, show (0 == 1) = false from rfl,
      OfNat.zero_ne_ofNat, show (2 : ℕ) ≠ 0 from by decide, show (1 : ℕ) ≠ 2 from by decide]
    all_goals try exact q16 _ _ _ _
    all_goals rfl

private lemma q61 (u v : Fin 48) : relIdx (q13 u) (q13 v) = relIdx u v := by
  dsimp only [relIdx]
  rw [q60, q56 u, q56 v, q57 u, q57 v,
      q58 u, q58 v, q59 u, q59 v]
  have heq : (q13 u == q13 v) = (u == v) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
    exact ⟨fun h => by rw [← q55 u, ← q55 v, h], fun h => by rw [h]⟩
  rw [heq]
  by_cases hk : u.val / 16 = v.val / 16
  · rw [beq_iff_eq.mpr hk]; simp only [↓reduceIte]
    rw [hk]
    have hp : ((if v.val / 16 = 2 then 2 * om (u.val % 16 / 4) (u.val % 4) + (u.val % 16 / 4 + u.val % 4 + 1) % 2
                else pIdx (u.val % 16 / 4) (u.val % 4)) ==
               (if v.val / 16 = 2 then 2 * om (v.val % 16 / 4) (v.val % 4) + (v.val % 16 / 4 + v.val % 4 + 1) % 2
                else pIdx (v.val % 16 / 4) (v.val % 4))) =
              (pIdx (u.val % 16 / 4) (u.val % 4) == pIdx (v.val % 16 / 4) (v.val % 4)) := by
      by_cases h2 : v.val / 16 = 2
      · rw [if_pos h2, if_pos h2]; exact q16 _ _ _ _
      · rw [if_neg h2, if_neg h2]
    have hp2 : ((if v.val / 16 = 0 then 2 * om (u.val % 16 / 4) (u.val % 4) + (u.val % 16 / 4 + u.val % 4 + u.val % 16 / 4 / 2 + 1) % 2
                 else p2Idx (u.val % 16 / 4) (u.val % 4)) ==
                (if v.val / 16 = 0 then 2 * om (v.val % 16 / 4) (v.val % 4) + (v.val % 16 / 4 + v.val % 4 + v.val % 16 / 4 / 2 + 1) % 2
                 else p2Idx (v.val % 16 / 4) (v.val % 4))) =
               (p2Idx (u.val % 16 / 4) (u.val % 4) == p2Idx (v.val % 16 / 4) (v.val % 4)) := by
      by_cases h0 : v.val / 16 = 0
      · rw [if_pos h0, if_pos h0]; exact q16 _ _ _ _
      · rw [if_neg h0, if_neg h0]
    rw [hp, hp2]
  · rw [beq_false_of_ne hk]; simp only [Bool.false_eq_true, ↓reduceIte]

private def q62 (u : Fin 48) : Fin 48 :=
  mkV ((u.val / 16 + 2) % 3) ((u.val % 16) / 4) (u.val % 4) (by omega) (by omega) (by omega)

private lemma q63 (u : Fin 48) : q62 (q9 u) = u := by
  have hu : u.val < 48 := u.isLt
  obtain ⟨h1, h2, h3⟩ := q41 u
  obtain ⟨g1, g2, g3⟩ := q5 (k := ((q9 u).val / 16 + 2) % 3)
    (a := (q9 u).val % 16 / 4) (b := (q9 u).val % 4) (by omega) (by omega) (by omega)
  exact q40 (by change (mkV _ _ _ _ _ _).val / 16 = _; rw [g1, h1]; omega)
    (by change (mkV _ _ _ _ _ _).val % 16 / 4 = _; rw [g2, h2])
    (by change (mkV _ _ _ _ _ _).val % 4 = _; rw [g3, h3])

private lemma q64 (u : Fin 48) : q9 (q62 u) = u := by
  have hu : u.val < 48 := u.isLt
  obtain ⟨h1, h2, h3⟩ := q5 (k := (u.val / 16 + 2) % 3)
    (a := u.val % 16 / 4) (b := u.val % 4) (by omega) (by omega) (by omega)
  obtain ⟨g1, g2, g3⟩ := q41 (q62 u)
  exact q40 (by rw [g1]; change ((mkV _ _ _ _ _ _).val / 16 + 1) % 3 = _; rw [h1]; omega)
    (by rw [g2]; exact h2) (by rw [g3]; exact h3)

private def shiftKEquiv : Equiv.Perm (Fin 48) :=
  ⟨q9, q62, q63, q64⟩

private def q65 : Equiv.Perm (Fin 48) :=
  ⟨q10, q10, q43, q43⟩

private def q66 : Equiv.Perm (Fin 48) :=
  ⟨q11, q11, q47, q47⟩

private def q67 : Equiv.Perm (Fin 48) :=
  ⟨q12, q12, q51, q51⟩

private def q68 : Equiv.Perm (Fin 48) :=
  ⟨q13, q13, q55, q55⟩

private def q69 (x : Fin 48) : Equiv.Perm (Fin 48) :=
  if x.val / 16 = 0 then Equiv.refl _
  else if x.val / 16 = 1 then shiftKEquiv.trans shiftKEquiv
  else shiftKEquiv

private def q70 (x : Fin 48) : Equiv.Perm (Fin 48) :=
  if (x.val % 16) / 4 < 2 then Equiv.refl _ else q68

private def q71 (x : Fin 48) : Equiv.Perm (Fin 48) :=
  if ((x.val % 16) / 4) % 2 = 0 then Equiv.refl _ else q65

private def q72 (x : Fin 48) : Equiv.Perm (Fin 48) :=
  if x.val % 4 < 2 then Equiv.refl _ else q67

private def q73 (x : Fin 48) : Equiv.Perm (Fin 48) :=
  if (x.val % 4) % 2 = 0 then Equiv.refl _ else q66

private def toZero (x : Fin 48) : Equiv.Perm (Fin 48) :=
  let e1 := q69 x
  let x1 := e1 x
  let e2 := q70 x1
  let x2 := e2 x1
  let e3 := q71 x2
  let x3 := e3 x2
  let e4 := q72 x3
  let x4 := e4 x3
  let e5 := q73 x4
  ((((e1.trans e2).trans e3).trans e4).trans e5)

private lemma q74 (y : Fin 48) : (q69 y y).val / 16 = 0 := by
  have hy : y.val < 48 := y.isLt
  unfold q69
  by_cases k0 : y.val / 16 = 0
  · rw [if_pos k0]; exact k0
  · by_cases k1 : y.val / 16 = 1
    · rw [if_neg k0, if_pos k1]
      change (q9 (q9 y)).val / 16 = 0
      rw [(q41 _).1, (q41 _).1, k1]
    · rw [if_neg k0, if_neg k1]
      change (q9 y).val / 16 = 0
      rw [(q41 _).1]; omega

private lemma q75 (y : Fin 48) (hy : y.val / 16 = 0) :
    (q70 y y).val / 16 = 0 ∧ (q70 y y).val % 16 / 4 < 2 := by
  unfold q70
  by_cases ha : y.val % 16 / 4 < 2
  · rw [if_pos ha]; exact ⟨hy, ha⟩
  · rw [if_neg ha]
    change (q13 y).val / 16 = 0 ∧ (q13 y).val % 16 / 4 < 2
    obtain ⟨c1, c2, _⟩ := q54 y
    rw [c1, c2, hy, if_neg (by omega)]
    exact ⟨rfl, by dsimp [xor2]; rw [if_neg ha]; omega⟩

private lemma q76 (y : Fin 48) (hy1 : y.val / 16 = 0) (hy2 : y.val % 16 / 4 < 2) :
    (q71 y y).val / 16 = 0 ∧ (q71 y y).val % 16 / 4 = 0 := by
  unfold q71
  by_cases ha : (y.val % 16 / 4) % 2 = 0
  · rw [if_pos ha, Equiv.refl_apply]; exact ⟨hy1, by omega⟩
  · rw [if_neg ha]
    change (q10 y).val / 16 = 0 ∧ (q10 y).val % 16 / 4 = 0
    obtain ⟨c1, c2, _⟩ := q42 y
    rw [c1, c2, hy1]
    exact ⟨rfl, by dsimp [xor1]; rw [if_neg ha]; omega⟩

private lemma q77 (y : Fin 48) (hy1 : y.val / 16 = 0) (hy2 : y.val % 16 / 4 = 0) :
    (q72 y y).val / 16 = 0 ∧ (q72 y y).val % 16 / 4 = 0 ∧ (q72 y y).val % 4 < 2 := by
  unfold q72
  by_cases hb : y.val % 4 < 2
  · rw [if_pos hb, Equiv.refl_apply]; exact ⟨hy1, hy2, hb⟩
  · rw [if_neg hb]
    change (q12 y).val / 16 = 0 ∧ (q12 y).val % 16 / 4 = 0 ∧ (q12 y).val % 4 < 2
    obtain ⟨c1, c2, c3⟩ := q50 y
    rw [c1, c2, c3, hy1, hy2]
    exact ⟨rfl, rfl, by dsimp [xor2]; rw [if_neg hb]; omega⟩

private lemma q78 (y : Fin 48) (hy1 : y.val / 16 = 0) (hy2 : y.val % 16 / 4 = 0) (hy3 : y.val % 4 < 2) :
    q73 y y = 0 := by
  unfold q73
  by_cases hb : (y.val % 4) % 2 = 0
  · rw [if_pos hb, Equiv.refl_apply]; exact q40 hy1 hy2 (by omega)
  · rw [if_neg hb]
    change q11 y = 0
    obtain ⟨c1, c2, c3⟩ := q46 y
    exact q40 (by rw [c1, hy1]; rfl) (by rw [c2, hy2]; rfl)
      (by rw [c3]; dsimp [xor1]; rw [if_neg hb]; omega)

private lemma q79 (x : Fin 48) : toZero x x = 0 := by
  unfold toZero
  dsimp only [Equiv.trans_apply]
  have hx1 := q74 x
  obtain ⟨hx2k, hx2a⟩ := q75 _ hx1
  obtain ⟨hx3k, hx3a⟩ := q76 _ hx2k hx2a
  obtain ⟨hx4k, hx4a, hx4b⟩ := q77 _ hx3k hx3a
  exact q78 _ hx4k hx4a hx4b

private lemma q80 {P : Equiv.Perm (Fin 48) → Prop} (c : Prop) [Decidable c]
    {e1 e2 : Equiv.Perm (Fin 48)} (h1 : P e1) (h2 : P e2) : P (if c then e1 else e2) := by
  by_cases hc : c <;> simp [hc, h1, h2]

private lemma q81 (x u v : Fin 48) : q0 (toZero x u) (toZero x v) = q0 u v := by
  let P : Equiv.Perm (Fin 48) → Prop := fun e => ∀ a b, q0 (e a) (e b) = q0 a b
  have htrans : ∀ {e f}, P e → P f → P (e.trans f) := fun he hf a b => by
    rw [Equiv.trans_apply, Equiv.trans_apply]; exact (hf _ _).trans (he _ _)
  have hr : P (Equiv.refl _) := fun _ _ => rfl
  have hs : P shiftKEquiv := q14
  have ha2 : P q68 := q60
  have ha1 : P q65 := q44
  have hb2 : P q67 := q52
  have hb1 : P q66 := q48
  have h1 : ∀ y, P (q69 y) := fun y => q80 _ hr (q80 _ (htrans hs hs) hs)
  have h2 : ∀ y, P (q70 y) := fun y => q80 _ hr ha2
  have h3 : ∀ y, P (q71 y) := fun y => q80 _ hr ha1
  have h4 : ∀ y, P (q72 y) := fun y => q80 _ hr hb2
  have h5 : ∀ y, P (q73 y) := fun y => q80 _ hr hb1
  exact (htrans (htrans (htrans (htrans (h1 _) (h2 _)) (h3 _)) (h4 _)) (h5 _)) u v

private lemma q82 (x u v : Fin 48) : relIdx (toZero x u) (toZero x v) = relIdx u v := by
  let P : Equiv.Perm (Fin 48) → Prop := fun e => ∀ a b, relIdx (e a) (e b) = relIdx a b
  have htrans : ∀ {e f}, P e → P f → P (e.trans f) := fun he hf a b => by
    rw [Equiv.trans_apply, Equiv.trans_apply]; exact (hf _ _).trans (he _ _)
  have hr : P (Equiv.refl _) := fun _ _ => rfl
  have hs : P shiftKEquiv := q15
  have ha2 : P q68 := q61
  have ha1 : P q65 := q45
  have hb2 : P q67 := q53
  have hb1 : P q66 := q49
  have h1 : ∀ y, P (q69 y) := fun y => q80 _ hr (q80 _ (htrans hs hs) hs)
  have h2 : ∀ y, P (q70 y) := fun y => q80 _ hr ha2
  have h3 : ∀ y, P (q71 y) := fun y => q80 _ hr ha1
  have h4 : ∀ y, P (q72 y) := fun y => q80 _ hr hb2
  have h5 : ∀ y, P (q73 y) := fun y => q80 _ hr hb1
  exact (htrans (htrans (htrans (htrans (h1 _) (h2 _)) (h3 _)) (h4 _)) (h5 _)) u v

/-! ### 4. Fast Nat helpers and Neumaier graph verification `(48, 14, 2; 1, 4)` -/

private def adjNat (u v : ℕ) : Bool :=
  let k1 := u / 16
  let a1 := (u % 16) / 4
  let b1 := u % 4
  let k2 := v / 16
  let a2 := (v % 16) / 4
  let b2 := v % 4
  if k1 == k2 then (a1 == a2) != (b1 == b2)
  else if (k1 + 1) % 3 == k2 then pIdx a1 b1 == p2Idx a2 b2
  else p2Idx a1 b1 == pIdx a2 b2

private lemma q83 (u v : Fin 48) : adjNat u.val v.val = q0 u v := rfl

private lemma q84 (n : ℕ) (p : ℕ → Bool) :
    ((Finset.range n).filter (fun z => p z = true)).card = (List.range n).countP p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, List.range_succ, List.countP_append, List.countP_cons, List.countP_nil,
      Finset.filter_insert]
    have hnot : n ∉ (Finset.range n).filter (fun z => p z = true) := by simp
    cases hp : p n
    · simp [ih]
    · simp [Finset.card_insert_of_notMem hnot, ih]

private lemma q85 (p : ℕ → Bool) :
    (Finset.univ.filter (fun z : Fin 48 => p z.val = true)).card = (List.range 48).countP p := by
  have h1 : (Finset.univ.filter (fun z : Fin 48 => p z.val = true)).card =
      ((Finset.range 48).filter (fun z => p z = true)).card := by
    refine Finset.card_bij (fun z _ => z.val) ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨Finset.mem_range.mpr z.isLt, hz.2⟩
    · intro z1 _ z2 _ h; exact Fin.ext h
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_range] at hn
      exact ⟨⟨n, hn.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn.2⟩, rfl⟩
  rw [h1, q84]

private lemma q86 :
    (Finset.univ.filter (fun w : Fin 48 => q0 0 w = true)).card = 14 := by
  have h := q85 (fun w => adjNat 0 w)
  have heq : (Finset.univ.filter (fun w : Fin 48 => q0 0 w = true)) =
      Finset.univ.filter (fun w : Fin 48 => adjNat 0 w.val = true) := by
    ext w
    have ha : q0 0 w = adjNat 0 w.val := rfl
    simp [ha]
  rw [heq, h]
  decide

private lemma q87 (v : Fin 48) :
    (Finset.univ.filter (fun w : Fin 48 => q0 v w = true)).card = 14 := by
  let e := toZero v
  have hbij : (Finset.univ.filter (fun w : Fin 48 => q0 v w = true)).card =
      (Finset.univ.filter (fun w : Fin 48 => q0 0 w = true)).card := by
    refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_filter] at hw ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← q79 v, q81]; exact hw.2
    · intro w1 _ w2 _ h; exact e.injective h
    · intro w hw
      rw [Finset.mem_filter] at hw
      refine ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply w⟩
      have := hw.2
      rw [← q79 v, ← e.apply_symm_apply w, q81] at this
      exact this
  rw [hbij, q86]

private lemma q88 :
    (List.range 48).all (fun v => !adjNat 0 v ||
      ((List.range 48).countP (fun w => adjNat 0 w && adjNat v w) == 2)) = true := by
  decide

private lemma q89 :
    ∀ v : Fin 48, q0 0 v = true →
      (Finset.univ.filter (fun w : Fin 48 => q0 0 w = true ∧ q0 v w = true)).card = 2 := by
  intro v hv
  have hfilt : (Finset.univ.filter (fun w : Fin 48 => q0 0 w = true ∧ q0 v w = true)) =
      Finset.univ.filter (fun w : Fin 48 => (adjNat 0 w.val && adjNat v.val w.val) = true) := by
    ext w
    have h0w : q0 0 w = adjNat 0 w.val := rfl
    have hvw : q0 v w = adjNat v.val w.val := rfl
    simp [h0w, hvw]
  rw [hfilt, q85 (fun w => adjNat 0 w && adjNat v.val w)]
  have h := q88
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  rcases h v.val v.isLt with h0 | h2
  · have h0v : adjNat 0 v.val = q0 0 v := rfl
    rw [h0v] at h0; exact absurd hv (by rw [h0]; decide)
  · exact h2

private lemma q90 (u v : Fin 48) (huv : q0 u v = true) :
    (Finset.univ.filter (fun w : Fin 48 => q0 u w = true ∧ q0 v w = true)).card = 2 := by
  let e := toZero u
  have h0v : q0 0 (e v) = true := by
    rw [← q79 u, q81]; exact huv
  have hbij : (Finset.univ.filter (fun w : Fin 48 => q0 u w = true ∧ q0 v w = true)).card =
      (Finset.univ.filter (fun w : Fin 48 => q0 0 w = true ∧ q0 (e v) w = true)).card := by
    refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_filter] at hw ⊢
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [← q79 u, q81]; exact hw.2.1
      · rw [q81]; exact hw.2.2
    · intro w1 _ w2 _ h; exact e.injective h
    · intro w hw
      rw [Finset.mem_filter] at hw
      refine ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, e.apply_symm_apply w⟩
      · have h1 := hw.2.1; rw [← q79 u, ← e.apply_symm_apply w, q81] at h1; exact h1
      · have h2 := hw.2.2; rw [← e.apply_symm_apply w, q81] at h2; exact h2
  rw [hbij, q89 (e v) h0v]

private lemma q91 :
    (List.range 48).all (fun v => (v == 0) || adjNat 0 v ||
      (List.range 48).any (fun w => adjNat 0 w && adjNat w v)) = true := by
  decide

private lemma q92 :
    ∀ v : Fin 48, v = 0 ∨ q0 0 v = true ∨ ∃ w : Fin 48, q0 0 w = true ∧ q0 w v = true := by
  intro v
  have h := q91
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    List.any_eq_true, Bool.and_eq_true] at h
  rcases h v.val v.isLt with (hv0 | h1) | ⟨w, hwlt, hw1, hw2⟩
  · left; exact Fin.ext hv0
  · right; left; exact h1
  · right; right; exact ⟨⟨w, hwlt⟩, hw1, hw2⟩

private lemma q93 : G48.Connected := by
  refine ⟨fun u v => ?_⟩
  have hreach0 : ∀ x : Fin 48, G48.Reachable 0 x := by
    intro x
    rcases q92 x with rfl | h1 | ⟨w, hw1, hw2⟩
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable h1
    · exact (SimpleGraph.Adj.reachable hw1).trans (SimpleGraph.Adj.reachable hw2)
  exact (hreach0 u).symm.trans (hreach0 v)

private def cliqueC : Finset (Fin 48) := {0, 1, 2, 3}

private lemma q94 :
    (List.range 48).all (fun v => (v < 4) ||
      (([0, 1, 2, 3] : List ℕ).countP (fun w => adjNat v w) == 1)) = true := by
  decide

private lemma q95 : @IsNeumaierGraph 48 G48 inferInstance := by
  refine ⟨by omega, q93, ⟨0, 5, by decide, by decide⟩,
    ⟨14, 2, by omega, ?_, ?_⟩, ⟨cliqueC, 1, by decide, ?_, ?_⟩⟩
  · intro v; exact q87 v
  · intro u v huv; exact q90 u v huv
  · intro u hu v hv hne
    have : ∀ a ∈ cliqueC, ∀ b ∈ cliqueC, a ≠ b → q0 a b = true := by decide
    exact this u hu v hv hne
  · intro v hv
    have hv4 : ¬ (v.val < 4) := by
      intro hlt
      apply hv
      simp only [cliqueC, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega
    have hchk := q94
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    have hc1 : ([0, 1, 2, 3] : List ℕ).countP (fun w => adjNat v.val w) = 1 :=
      (hchk v.val v.isLt).resolve_left hv4
    have hcard : (cliqueC.filter (G48.Adj v)).card =
        ([0, 1, 2, 3] : List ℕ).countP (fun w => adjNat v.val w) := by
      rw [Finset.card_filter, cliqueC]
      have h01 : (0 : Fin 48) ∉ ({1, 2, 3} : Finset (Fin 48)) := by decide
      have h12 : (1 : Fin 48) ∉ ({2, 3} : Finset (Fin 48)) := by decide
      have h23 : (2 : Fin 48) ∉ ({3} : Finset (Fin 48)) := by decide
      rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_singleton]
      simp only [List.countP_cons, List.countP_nil]
      change (if adjNat v.val 0 = true then 1 else 0) +
        ((if adjNat v.val 1 = true then 1 else 0) +
         ((if adjNat v.val 2 = true then 1 else 0) +
          (if adjNat v.val 3 = true then 1 else 0))) = _
      cases adjNat v.val 0 <;> cases adjNat v.val 1 <;> cases adjNat v.val 2 <;> cases adjNat v.val 3 <;> rfl
    rw [hcard, hc1]

/-! ### 5. The `9 × 9` equitable relation matrix `M` and minimal polynomial -/

private def M9 : Matrix (Fin 9) (Fin 9) ℤ :=
  !![0, 2, 0, 0, 4, 0, 8, 0, 0;
     1, 0, 1, 0, 2, 2, 0, 8, 0;
     0, 2, 0, 0, 0, 4, 8, 0, 0;
     0, 0, 0, 2, 2, 2, 4, 4, 0;
     1, 1, 0, 2, 1, 1, 0, 0, 8;
     0, 1, 1, 2, 1, 1, 0, 0, 8;
     1, 0, 1, 2, 0, 0, 2, 4, 4;
     0, 2, 0, 2, 0, 0, 4, 2, 4;
     0, 0, 0, 0, 2, 2, 2, 2, 6]

private def M9Nat (i j : Fin 9) : ℕ := (M9 i j).toNat

private lemma q96 (i j : Fin 9) : (M9Nat i j : ℤ) = M9 i j := by
  fin_cases i <;> fin_cases j <;> rfl

private def q97 (v : ℕ) : ℕ :=
  let k2 := v / 16
  let a2 := (v % 16) / 4
  let b2 := v % 4
  if k2 == 0 then
    if v == 0 then 0
    else if om a2 b2 == 0 then
      if adjNat 0 v then 1
      else if (pIdx a2 b2 == 0) && (p2Idx a2 b2 == 0) then 2
      else 3
    else if adjNat 0 v then 4 else 5
  else
    if adjNat 0 v then 6
    else if om a2 b2 == 0 then 7 else 8

private lemma q98 (v : Fin 48) : q97 v.val = (relIdx 0 v).val := by
  dsimp only [q97, relIdx]
  have hk0 : (0 : Fin 48).val / 16 = 0 := rfl
  have ha0 : (0 : Fin 48).val % 16 / 4 = 0 := rfl
  have hb0 : (0 : Fin 48).val % 4 = 0 := rfl
  have hom0 : om 0 0 = 0 := rfl
  have hp0 : pIdx 0 0 = 0 := rfl
  have hp20 : p2Idx 0 0 = 0 := rfl
  have hadj0 : q0 0 v = adjNat 0 v.val := rfl
  rw [hk0, ha0, hb0, hom0, hp0, hp20, hadj0]
  have h1 : (0 == v.val / 16) = (v.val / 16 == 0) := q2 _ _
  have h2 : ((0 : Fin 48) == v) = (v.val == 0) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, Fin.ext_iff]; exact eq_comm
  have h3 : (0 == om (v.val % 16 / 4) (v.val % 4)) = (om (v.val % 16 / 4) (v.val % 4) == 0) := q2 _ _
  have h4 : (0 == pIdx (v.val % 16 / 4) (v.val % 4)) = (pIdx (v.val % 16 / 4) (v.val % 4) == 0) := q2 _ _
  have h5 : (0 == p2Idx (v.val % 16 / 4) (v.val % 4)) = (p2Idx (v.val % 16 / 4) (v.val % 4) == 0) := q2 _ _
  rw [h1, h2, h3, h4, h5]
  split_ifs <;> rfl

private def M9NatRow : List (List ℕ) :=
  [[0, 2, 0, 0, 4, 0, 8, 0, 0],
   [1, 0, 1, 0, 2, 2, 0, 8, 0],
   [0, 2, 0, 0, 0, 4, 8, 0, 0],
   [0, 0, 0, 2, 2, 2, 4, 4, 0],
   [1, 1, 0, 2, 1, 1, 0, 0, 8],
   [0, 1, 1, 2, 1, 1, 0, 0, 8],
   [1, 0, 1, 2, 0, 0, 2, 4, 4],
   [0, 2, 0, 2, 0, 0, 4, 2, 4],
   [0, 0, 0, 0, 2, 2, 2, 2, 6]]

private lemma q99 (i j : Fin 9) :
    (M9NatRow.getD i.val []).getD j.val 0 = M9Nat i j := by
  revert i j; decide

private def q100 (lo len : ℕ) : Bool :=
  (List.range len).all fun off =>
    let y := lo + off
    let row := M9NatRow.getD (q97 y) []
    let nbrRels := ((List.range 48).filter (fun z => adjNat y z)).map q97
    (List.range 9).all fun j =>
      (nbrRels.countP (fun r => r == j)) == row.getD j 0

private lemma q101 : q100 0 16 = true := by decide
private lemma q102 : q100 16 16 = true := by decide
private lemma q103 : q100 32 16 = true := by decide

private lemma q104 (l : List ℕ) (p : ℕ → Bool) (f : ℕ → ℕ) (j : ℕ) :
    l.countP (fun z => p z && (f z == j)) = ((l.filter p).map f).countP (fun r => r == j) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.countP_cons, List.filter_cons]
    cases hp : p x
    · simp [ih]
    · simp [List.map_cons, List.countP_cons, ih]

private lemma q105 (y : Fin 48) (j : Fin 9) :
    (Finset.univ.filter (fun z : Fin 48 => q0 y z = true ∧ relIdx 0 z = j)).card =
      M9Nat (relIdx 0 y) j := by
  have hfilt : (Finset.univ.filter (fun z : Fin 48 => q0 y z = true ∧ relIdx 0 z = j)) =
      Finset.univ.filter (fun z : Fin 48 => (adjNat y.val z.val && (q97 z.val == j.val)) = true) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq,
      q83, q98, Fin.ext_iff]
  rw [hfilt, q85 (fun z => adjNat y.val z && (q97 z == j.val)),
      q104, ← q99 (relIdx 0 y) j, ← q98 y]
  have hchk : ∀ lo len, q100 lo len = true → lo ≤ y.val → y.val < lo + len →
      (((List.range 48).filter (fun z => adjNat y.val z)).map q97).countP (fun r => r == j.val) =
        (M9NatRow.getD (q97 y.val) []).getD j.val 0 := by
    intro lo len h hlo hhi
    unfold q100 at h
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
    have hy := h (y.val - lo) (by omega) j.val j.isLt
    rwa [show lo + (y.val - lo) = y.val by omega] at hy
  by_cases h1 : y.val < 16
  · exact hchk 0 16 q101 (by omega) (by omega)
  · by_cases h2 : y.val < 32
    · exact hchk 16 16 q102 (by omega) (by omega)
    · exact hchk 32 16 q103 (by omega) (by omega)

private lemma q106 (x y : Fin 48) (j : Fin 9) :
    (Finset.univ.filter (fun z : Fin 48 => q0 y z = true ∧ relIdx x z = j)).card =
      M9Nat (relIdx x y) j := by
  let e := toZero x
  have hrel_xy : relIdx 0 (e y) = relIdx x y := by
    rw [← q79 x, q82]
  have hbij : (Finset.univ.filter (fun z : Fin 48 => q0 y z = true ∧ relIdx x z = j)).card =
      (Finset.univ.filter (fun z : Fin 48 => q0 (e y) z = true ∧ relIdx 0 z = j)).card := by
    refine Finset.card_bij (fun z _ => e z) ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_filter] at hz ⊢
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [q81]; exact hz.2.1
      · rw [← q79 x, q82]; exact hz.2.2
    · intro z1 _ z2 _ h; exact e.injective h
    · intro z hz
      rw [Finset.mem_filter] at hz
      refine ⟨e.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, e.apply_symm_apply z⟩
      · have h1 := hz.2.1; rw [← e.apply_symm_apply z, q81] at h1; exact h1
      · have h2 := hz.2.2; rw [← q79 x, ← e.apply_symm_apply z, q82] at h2; exact h2
  rw [hbij, q105 (e y) j, hrel_xy]

private def Rmat (j : Fin 9) : Matrix (Fin 48) (Fin 48) ℝ :=
  Matrix.of fun x y => if relIdx x y = j then 1 else 0

private def A48 : Matrix (Fin 48) (Fin 48) ℝ := G48.adjMatrix ℝ

private lemma q107 : Rmat 0 = 1 := by
  ext x y
  simp [Rmat, Matrix.one_apply, q4]

private lemma q108 (a b : Fin 48) :
    (if G48.Adj a b then (1 : ℝ) else 0) = if q0 a b = true then 1 else 0 := by
  by_cases h : q0 a b = true
  · have h' : G48.Adj a b := h
    simp [h, h']
  · have h' : ¬ G48.Adj a b := h
    simp [h, h']

private lemma q109 (j : Fin 9) :
    Rmat j * A48 = ∑ i : Fin 9, (M9 i j : ℝ) • Rmat i := by
  ext x y
  simp only [Matrix.mul_apply, Rmat, Matrix.of_apply, A48, SimpleGraph.adjMatrix_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, q108]
  have hlhs : (∑ z : Fin 48, (if relIdx x z = j then (1 : ℝ) else 0) *
      (if q0 z y = true then (1 : ℝ) else 0)) =
      ((Finset.univ.filter (fun z : Fin 48 => q0 y z = true ∧ relIdx x z = j)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [q3 z y]
    by_cases h1 : q0 y z = true <;> by_cases h2 : relIdx x z = j <;> simp [h1, h2]
  have hrhs : (∑ i : Fin 9, (M9 i j : ℝ) * (if relIdx x y = i then (1 : ℝ) else 0)) =
      (M9 (relIdx x y) j : ℝ) := by
    rw [Finset.sum_eq_single (relIdx x y)]
    · simp
    · intro i _ hi; simp [Ne.symm hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hlhs, hrhs, q106 x y j]
  have hnn := q96 (relIdx x y) j
  exact_mod_cast hnn

private lemma q110 (d : ℕ) :
    A48 ^ d = ∑ i : Fin 9, (((M9 ^ d) i 0 : ℤ) : ℝ) • Rmat i := by
  induction d with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    rw [Finset.sum_eq_single (0 : Fin 9)]
    · simp [q107]
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ d ih =>
    rw [pow_succ, ih, Finset.sum_mul]
    have hstep : ∀ j : Fin 9,
        ((((M9 ^ d) j 0 : ℤ) : ℝ) • Rmat j) * A48 =
          ∑ i : Fin 9, (((M9 i j * (M9 ^ d) j 0 : ℤ) : ℝ)) • Rmat i := by
      intro j
      rw [Matrix.smul_mul, q109 j, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, Int.cast_mul, mul_comm]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    rw [pow_succ', Matrix.mul_apply]
    push_cast
    rfl

private def mv0 : Fin 9 → ℤ := ![1, 0, 0, 0, 0, 0, 0, 0, 0]
private def mv1 : Fin 9 → ℤ := ![0, 1, 0, 0, 1, 0, 1, 0, 0]
private def mv2 : Fin 9 → ℤ := ![14, 2, 10, 6, 2, 2, 2, 6, 4]
private def mv3 : Fin 9 → ℤ := ![28, 80, 28, 52, 64, 60, 80, 52, 48]
private def mv4 : Fin 9 → ℤ := ![1056, 720, 1040, 880, 720, 720, 720, 880, 800]
private def mv5 : Fin 9 → ℤ := ![10080, 12016, 10080, 11040, 11376, 11360, 12016, 11040, 10880]

private lemma M9_mul_mv0 : M9.mulVec mv0 = mv1 := by ext i; revert i; decide
private lemma q111 : M9.mulVec mv1 = mv2 := by ext i; revert i; decide
private lemma q112 : M9.mulVec mv2 = mv3 := by ext i; revert i; decide
private lemma q113 : M9.mulVec mv3 = mv4 := by ext i; revert i; decide
private lemma q114 : M9.mulVec mv4 = mv5 := by ext i; revert i; decide

private lemma q115 (d : ℕ) : (fun i => (M9 ^ (d + 1)) i 0) = M9.mulVec (fun i => (M9 ^ d) i 0) := by
  ext i; rw [pow_succ', Matrix.mul_apply]; rfl

private lemma q116 : (fun i => (1 : Matrix (Fin 9) (Fin 9) ℤ) i 0) = mv0 := by ext i; revert i; decide
private lemma q117 : (fun i => M9 i 0) = mv1 := by ext i; revert i; decide
private lemma q118 : (fun i => (M9 ^ 2) i 0) = mv2 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, q115, pow_one, q117, q111]
private lemma q119 : (fun i => (M9 ^ 3) i 0) = mv3 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, q115, q118, q112]
private lemma q120 : (fun i => (M9 ^ 4) i 0) = mv4 := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, q115, q119, q113]
private lemma q121 : (fun i => (M9 ^ 5) i 0) = mv5 := by
  rw [show (5 : ℕ) = 4 + 1 from rfl, q115, q120, q114]

private lemma q122 (i : Fin 9) :
    (M9 ^ 5) i 0 - 14 * (M9 ^ 4) i 0 - 40 * (M9 ^ 3) i 0 +
      560 * (M9 ^ 2) i 0 + 144 * M9 i 0 - 2016 * (1 : Matrix (Fin 9) (Fin 9) ℤ) i 0 = 0 := by
  rw [congrFun q121 i, congrFun q120 i, congrFun q119 i,
      congrFun q118 i, congrFun q117 i, congrFun q116 i]
  revert i; decide

private lemma q123 :
    A48 ^ 5 - (14 : ℝ) • A48 ^ 4 - (40 : ℝ) • A48 ^ 3 +
      (560 : ℝ) • A48 ^ 2 + (144 : ℝ) • A48 - (2016 : ℝ) • (1 : Matrix (Fin 48) (Fin 48) ℝ) = 0 := by
  have h0 := q110 0
  have h1 := q110 1
  have h2 := q110 2
  have h3 := q110 3
  have h4 := q110 4
  have h5 := q110 5
  simp only [pow_zero, pow_one] at h0 h1
  rw [h5, h4, h3, h2, h1, h0]
  ext x y
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.zero_apply, smul_eq_mul]
  have hcombine : ∀ (f5 f4 f3 f2 f1 f0 : Fin 9 → ℝ),
      (∑ i, f5 i) - 14 * (∑ i, f4 i) - 40 * (∑ i, f3 i) + 560 * (∑ i, f2 i) +
        144 * (∑ i, f1 i) - 2016 * (∑ i, f0 i) =
      ∑ i, (f5 i - 14 * f4 i - 40 * f3 i + 560 * f2 i + 144 * f1 i - 2016 * f0 i) := by
    intro f5 f4 f3 f2 f1 f0
    simp only [Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hcombine]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hmi : ((M9 ^ 5) i 0 : ℝ) - 14 * ((M9 ^ 4) i 0 : ℝ) - 40 * ((M9 ^ 3) i 0 : ℝ) +
      560 * ((M9 ^ 2) i 0 : ℝ) + 144 * (M9 i 0 : ℝ) - 2016 * ((1 : Matrix (Fin 9) (Fin 9) ℤ) i 0 : ℝ) = 0 := by
    exact_mod_cast q122 i
  calc ((M9 ^ 5) i 0 : ℝ) * Rmat i x y - 14 * (((M9 ^ 4) i 0 : ℝ) * Rmat i x y) -
        40 * (((M9 ^ 3) i 0 : ℝ) * Rmat i x y) + 560 * (((M9 ^ 2) i 0 : ℝ) * Rmat i x y) +
        144 * ((M9 i 0 : ℝ) * Rmat i x y) - 2016 * (((1 : Matrix (Fin 9) (Fin 9) ℤ) i 0 : ℝ) * Rmat i x y)
      = (((M9 ^ 5) i 0 : ℝ) - 14 * ((M9 ^ 4) i 0 : ℝ) - 40 * ((M9 ^ 3) i 0 : ℝ) +
          560 * ((M9 ^ 2) i 0 : ℝ) + 144 * (M9 i 0 : ℝ) - 2016 * ((1 : Matrix (Fin 9) (Fin 9) ℤ) i 0 : ℝ)) *
          Rmat i x y := by ring
    _ = 0 * Rmat i x y := by rw [hmi]
    _ = 0 := zero_mul _

private lemma q124 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (μ : ℝ)
    (h : A.mulVec v = μ • v) (d : ℕ) : (A ^ d).mulVec v = (μ ^ d) • v := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h, smul_smul, mul_comm, ← pow_succ']

private lemma q125 {μ : ℝ} (hμ : μ ∈ @AdjacencyEigenvalues 48 G48 inferInstance) :
    μ ∈ ({14, 6, 2, -2, -6} : Finset ℝ) := by
  obtain ⟨v, hv, hmul⟩ := hμ
  change A48.mulVec v = μ • v at hmul
  have hsmul_mv : ∀ (c : ℝ) (M : Matrix (Fin 48) (Fin 48) ℝ), (c • M).mulVec v = c • M.mulVec v := by
    intro c M; ext k
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have hp0 : (A48 ^ 5 - (14 : ℝ) • A48 ^ 4 - (40 : ℝ) • A48 ^ 3 +
      (560 : ℝ) • A48 ^ 2 + (144 : ℝ) • A48 - (2016 : ℝ) • (1 : Matrix (Fin 48) (Fin 48) ℝ)).mulVec v = 0 := by
    rw [q123, Matrix.zero_mulVec]
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, hsmul_mv, Matrix.one_mulVec,
    q124 A48 v μ hmul, hmul] at hp0
  have hsmul : (μ ^ 5 - 14 * μ ^ 4 - 40 * μ ^ 3 + 560 * μ ^ 2 + 144 * μ - 2016) • v = 0 := by
    ext i
    have hi := congrFun hp0 i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
    linarith
  have hpoly : μ ^ 5 - 14 * μ ^ 4 - 40 * μ ^ 3 + 560 * μ ^ 2 + 144 * μ - 2016 = 0 := by
    rcases smul_eq_zero.mp hsmul with h | h
    · exact h
    · exact absurd h hv
  have hfac : (μ - 14) * (μ - 6) * (μ - 2) * (μ + 2) * (μ + 6) = 0 := by linarith [hpoly]
  simp only [mul_eq_zero] at hfac
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hfac with ((((h | h) | h) | h) | h)
  · left; linarith
  · right; left; linarith
  · right; right; left; linarith
  · right; right; right; left; linarith
  · right; right; right; right; linarith

/-! ### 6. Explicit integer eigenvectors for `14, 6, 2, -2, -6` -/

private lemma q126 (vec : ℕ → ℤ) (lam : ℤ) (u0 : Fin 48) (hne : vec u0.val ≠ 0)
    (heq : (List.range 48).all (fun u =>
      ((List.range 48).map (fun v => if adjNat u v then vec v else 0)).sum == lam * vec u) = true) :
    (lam : ℝ) ∈ @AdjacencyEigenvalues 48 G48 inferInstance := by
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at heq
  refine ⟨fun u => (vec u.val : ℝ), ?_, ?_⟩
  · intro h
    have h0 := congrFun h u0
    simp only [Pi.zero_apply, Int.cast_eq_zero] at h0
    exact hne h0
  · ext u
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, q108,
      Pi.smul_apply, smul_eq_mul]
    have hsum : (∑ v : Fin 48, (if q0 u v = true then (1 : ℝ) else 0) * (vec v.val : ℝ)) =
        (((List.range 48).map (fun v => if adjNat u.val v then vec v else 0)).sum : ℝ) := by
      have h1 : (∑ v : Fin 48, (if q0 u v = true then (1 : ℝ) else 0) * (vec v.val : ℝ)) =
          ((∑ v : Fin 48, if adjNat u.val v.val then vec v.val else 0 : ℤ) : ℝ) := by
        push_cast
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [q83 u v]
        cases q0 u v <;> simp
      rw [h1]
      congr 1
    rw [hsum, heq u.val u.isLt]
    push_cast
    rfl

private lemma eig_14 : (14 : ℝ) ∈ @AdjacencyEigenvalues 48 G48 inferInstance := by
  refine ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0), ?_⟩
  ext u
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, q108,
    Pi.smul_apply, smul_eq_mul, mul_one]
  have hsum : (∑ v : Fin 48, if q0 u v = true then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun v : Fin 48 => q0 u v = true)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : q0 u v = true <;> simp [h]
  rw [hsum, q87 u]
  norm_num

private def ev6 : ℕ → ℤ := fun u =>
  if om ((u % 16) / 4) (u % 4) == 0 then 1 else -1

private lemma eig_6 : (6 : ℝ) ∈ @AdjacencyEigenvalues 48 G48 inferInstance := by
  simpa using q126 ev6 6 0 (by decide) (by decide)

private lemma q127 (supp : List (ℕ × ℤ)) (lam : ℤ) (u0 : Fin 48)
    (hnodup : (supp.map Prod.fst).Nodup)
    (hlt : ∀ p ∈ supp, p.1 < 48)
    (hne : ((supp.filter (fun p => p.1 == u0.val)).map Prod.snd).sum ≠ 0)
    (heq : (List.range 48).all (fun u =>
      ((supp.map (fun p => if adjNat u p.1 then p.2 else 0)).sum ==
        lam * ((supp.filter (fun p => p.1 == u)).map Prod.snd).sum)) = true) :
    (lam : ℝ) ∈ @AdjacencyEigenvalues 48 G48 inferInstance := by
  let vec : ℕ → ℤ := fun u => ((supp.filter (fun p => p.1 == u)).map Prod.snd).sum
  refine q126 vec lam u0 hne ?_
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at heq ⊢
  intro u hu
  rw [← heq u hu]
  have hsum : ∀ (l : List (ℕ × ℤ)), (l.map Prod.fst).Nodup → (∀ p ∈ l, p.1 < 48) →
      ((List.range 48).map (fun v => if adjNat u v then
        ((l.filter (fun p => p.1 == v)).map Prod.snd).sum else 0)).sum =
      (l.map (fun p => if adjNat u p.1 then p.2 else 0)).sum := by
    intro l
    induction l with
    | nil =>
      intro _ _
      simp
    | cons hd tl ih =>
      intro hnd hlt'
      have hhd_lt : hd.1 < 48 := hlt' hd (List.mem_cons_self ..)
      have htl_nd : (tl.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
      have htl_lt : ∀ p ∈ tl, p.1 < 48 := fun p hp => hlt' p (List.mem_cons_of_mem _ hp)
      rw [List.map_cons, List.sum_cons, ← ih htl_nd htl_lt]
      have hsplit : ∀ v : ℕ,
          (if adjNat u v then (((hd :: tl).filter (fun p => p.1 == v)).map Prod.snd).sum else 0) =
          (if hd.1 = v then (if adjNat u hd.1 then hd.2 else 0) else 0) +
          (if adjNat u v then ((tl.filter (fun p => p.1 == v)).map Prod.snd).sum else 0) := by
        intro v
        by_cases he : hd.1 = v
        · subst he
          simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
          cases adjNat u hd.1 <;> simp
        · have hbf : (hd.1 == v) = false := beq_false_of_ne he
          simp only [List.filter_cons, hbf, Bool.false_eq_true, ↓reduceIte, he, zero_add]
      have hmap : ((List.range 48).map (fun v =>
          if adjNat u v then (((hd :: tl).filter (fun p => p.1 == v)).map Prod.snd).sum else 0)).sum =
          ((List.range 48).map (fun v => if hd.1 = v then (if adjNat u hd.1 then hd.2 else 0) else 0)).sum +
          ((List.range 48).map (fun v => if adjNat u v then
            ((tl.filter (fun p => p.1 == v)).map Prod.snd).sum else 0)).sum := by
        have hadd : ∀ (xs : List ℕ) (f g : ℕ → ℤ),
            (xs.map (fun v => f v + g v)).sum = (xs.map f).sum + (xs.map g).sum := by
          intro xs f g; induction xs with
          | nil => simp
          | cons a as iha => simp only [List.map_cons, List.sum_cons, iha]; ring
        rw [← hadd]
        congr 1
        exact List.map_congr_left (fun v _ => hsplit v)
      rw [hmap]
      congr 1
      have hone : ∀ (n k : ℕ) (c : ℤ), k < n →
          ((List.range n).map (fun v => if k = v then c else 0)).sum = c := by
        intro n k c hkn
        induction n with
        | zero => omega
        | succ n ihn =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
          by_cases hkn' : k = n
          · subst hkn'
            have hz : ((List.range k).map (fun v => if k = v then c else 0)).sum = 0 := by
              apply List.sum_eq_zero
              intro z hz
              rcases List.mem_map.mp hz with ⟨v, hv, rfl⟩
              have hvlt : v < k := List.mem_range.mp hv
              simp [show k ≠ v by omega]
            simp [hz]
          · simp [hkn', ihn (by omega)]
      exact hone 48 hd.1 _ hhd_lt
  exact hsum supp hnodup hlt

private def supp2 : List (ℕ × ℤ) :=
  [(1, -1), (2, -1), (3, -1), (4, 1), (8, 1), (12, 1)]

private def suppm2 : List (ℕ × ℤ) :=
  [(0, 1), (1, 1), (2, -1), (3, -1), (4, -1), (5, -1), (6, 1), (7, 1)]

private def suppm6 : List (ℕ × ℤ) :=
  [(10, 1), (11, -1), (14, -1), (15, 1), (16, -1), (17, 1),
   (20, 1), (21, -1), (32, 1), (33, -1), (36, -1), (37, 1)]

private lemma eig_2 : (2 : ℝ) ∈ @AdjacencyEigenvalues 48 G48 inferInstance := by
  simpa using q127 supp2 2 4 (by decide) (by decide) (by decide) (by decide)

private lemma eig_m2 : (-2 : ℝ) ∈ @AdjacencyEigenvalues 48 G48 inferInstance := by
  simpa using q127 suppm2 (-2) 0 (by decide) (by decide) (by decide) (by decide)

private lemma eig_m6 : (-6 : ℝ) ∈ @AdjacencyEigenvalues 48 G48 inferInstance := by
  simpa using q127 suppm6 (-6) 10 (by decide) (by decide) (by decide) (by decide)

private lemma main_proof :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj),
      @IsNeumaierGraph n G inst ∧
      ∃ S : Finset ℝ, S.card = 5 ∧ (S : Set ℝ) = @AdjacencyEigenvalues n G inst := by
  refine ⟨48, G48, inferInstance, q95, {14, 6, 2, -2, -6}, ?_, ?_⟩
  · have h1 : (14 : ℝ) ∉ ({6, 2, -2, -6} : Finset ℝ) := by norm_num
    have h2 : (6 : ℝ) ∉ ({2, -2, -6} : Finset ℝ) := by norm_num
    have h3 : (2 : ℝ) ∉ ({-2, -6} : Finset ℝ) := by norm_num
    have h4 : (-2 : ℝ) ∉ ({-6} : Finset ℝ) := by norm_num
    simp [Finset.card_insert_of_notMem, h1, h2, h3, h4]
  · ext μ
    simp only [Finset.mem_coe]
    constructor
    · intro h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · exact eig_14
      · exact eig_6
      · exact eig_2
      · exact eig_m2
      · exact eig_m6
    · exact q125

end OMA.P_arxiv_2603_17029

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_17029.main :=
  OMA.P_arxiv_2603_17029.main_proof
