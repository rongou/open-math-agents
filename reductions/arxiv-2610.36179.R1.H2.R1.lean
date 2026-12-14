import OMAReductions.R_arxiv_2610_36179_R1

-- Credit: @AlbertYe2
namespace OMA.R_arxiv_2610_36179_R1_H2_R1

open OMA.S_arxiv_2610_36179

/-- A path to acyclicity that leaves the lower box and never returns there. -/
def H1 : Prop := ∀ (h : ℕ), 7 < h → ∀ (B : QuiverMatrix) (u : List (Fin 4)),
  (∀ i j, B i j = -B j i) → height B ≤ h → 3 ≤ u.length →
  (∀ t ≤ u.length, 0 < t → height (runMutations B (u.take t)) = h+1) →
  Acyclic (runMutations B u) →
  (let F : ℤ := ↑(h+1)
   ¬ ∃ (p : Equiv.Perm (Fin 4)) (neg : Bool),
     let E := runMutations B u
     let e := fun i j => if neg then -E (p i) (p j) else E (p i) (p j)
     let z : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ := ⟨e 0 1,e 0 2,e 0 3,e 1 2,e 1 3,e 2 3⟩
     z = ⟨-F,-1,0,0,1,2⟩ ∨ z = ⟨-F,-2,1,1,-F,0⟩ ∨
       ∃ i : ℤ, 1 ≤ i ∧ i ≤ F ∧ z = ⟨-F,-i,i-1,1-i,i-2,-2⟩) →
  ∃ v : List (Fin 4), (∀ t ≤ v.length, height (runMutations B (v.take t)) ≤ h) ∧
    Acyclic (runMutations B v)

/-- Returning excursions with nonadjacent first pivots that both leave the lower box. -/
def H2 : Prop := ∀ (h : ℕ), 7 < h →
  ∀ (B : QuiverMatrix) (k l : Fin 4) (u w : List (Fin 4)),
  (∀ i j, B i j = -B j i) → k ≠ l → (B k l).natAbs = 0 → h < height (mutate B l) →
  let v := k :: l :: u
  let C := runMutations B v
  height B ≤ h → height C ≤ h →
  (∀ t < v.length, 0 < t → height (runMutations B (v.take t)) = h+1) →
  (∀ t ≤ w.length, height (runMutations C (w.take t)) ≤ h+1) →
  Acyclic (runMutations C w) →
  ∃ x : List (Fin 4), (∀ t ≤ x.length, height (runMutations B (x.take t)) ≤ h) ∧
    (Acyclic (runMutations B x) ∨
      ∃ (p : Equiv.Perm (Fin 4)) (neg : Bool), ∀ i j,
        C i j = if neg then -runMutations B x (p i) (p j) else runMutations B x (p i) (p j))

/-- Returning excursions with a single arrow between the first two pivots. -/
def H3 : Prop := ∀ (h : ℕ), 7 < h →
  ∀ (B : QuiverMatrix) (k l : Fin 4) (u w : List (Fin 4)),
  (∀ i j, B i j = -B j i) → k ≠ l → (B k l).natAbs = 1 →
  let v := k :: l :: u
  let C := runMutations B v
  height B ≤ h → height C ≤ h →
  (∀ t < v.length, 0 < t → height (runMutations B (v.take t)) = h+1) →
  (∀ t ≤ w.length, height (runMutations C (w.take t)) ≤ h+1) →
  Acyclic (runMutations C w) →
  ∃ x : List (Fin 4), (∀ t ≤ x.length, height (runMutations B (x.take t)) ≤ h) ∧
    (Acyclic (runMutations B x) ∨
      ∃ (p : Equiv.Perm (Fin 4)) (neg : Bool), ∀ i j,
        C i j = if neg then -runMutations B x (p i) (p j) else runMutations B x (p i) (p j))

/-- Returning excursions with at least two arrows between the first two pivots. -/
def H4 : Prop := ∀ (h : ℕ), 7 < h →
  ∀ (B : QuiverMatrix) (k l : Fin 4) (u w : List (Fin 4)),
  (∀ i j, B i j = -B j i) → k ≠ l → 2 ≤ (B k l).natAbs →
  let v := k :: l :: u
  let C := runMutations B v
  height B ≤ h → height C ≤ h →
  (∀ t < v.length, 0 < t → height (runMutations B (v.take t)) = h+1) →
  (∀ t ≤ w.length, height (runMutations C (w.take t)) ≤ h+1) →
  Acyclic (runMutations C w) →
  ∃ x : List (Fin 4), (∀ t ≤ x.length, height (runMutations B (x.take t)) ≤ h) ∧
    (Acyclic (runMutations B x) ∨
      ∃ (p : Equiv.Perm (Fin 4)) (neg : Bool), ∀ i j,
        C i j = if neg then -runMutations B x (p i) (p j) else runMutations B x (p i) (p j))

/-- Mutations at vertices with a zero connecting matrix entry commute. -/
private theorem mutate_commute_nonedge (B : QuiverMatrix) (k l : Fin 4)
    (hs : ∀ i j, B i j = -B j i) (hz : B k l = 0) :
    mutate (mutate B k) l = mutate (mutate B l) k := by
  by_cases hkl : k = l
  · subst l
    rfl
  have hlk : l ≠ k := Ne.symm hkl
  have hz' : B l k = 0 := by rw [hs l k, hz, neg_zero]
  clear hs
  ext i j
  by_cases hik : i = k <;> by_cases hil : i = l <;>
    by_cases hjk : j = k <;> by_cases hjl : j = l <;>
    simp_all [mutate]
  all_goals ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 3000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2610_36179_R1.H2 := by
  intro terminalMatrix zeroMatrix oneMatrix largeMatrix
  let State := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
  let toState (B : QuiverMatrix) : State := ⟨B 0 1, B 0 2, B 0 3, B 1 2, B 1 3, B 2 3⟩

  let ofState (s : State) : QuiverMatrix :=
    ![![0, s.1, s.2.1, s.2.2.1], ![-s.1, 0, s.2.2.2.1, s.2.2.2.2.1],
      ![-s.2.1, -s.2.2.2.1, 0, s.2.2.2.2.2], ![-s.2.2.1, -s.2.2.2.2.1, -s.2.2.2.2.2, 0]]

  have state_roundtrip (B : QuiverMatrix) (hs : ∀ i j, B i j = -B j i) :
      ofState (toState B) = B := by
    ext i j
    have hdiag (i : Fin 4) : B i i = 0 := by have := hs i i; omega
    fin_cases i <;> fin_cases j <;> simp [ofState, toState, hdiag, ← hs]

  have matrix_skew (s : State) : ∀ i j, ofState s i j = -ofState s j i := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ofState]

  have mutate_skew (B : QuiverMatrix) (h : ∀ i j, B i j = -B j i) (k : Fin 4) :
      ∀ i j, mutate B k i j = -mutate B k j i := by
    intro i j
    by_cases hi : i = k
    · simp [mutate, hi, h k j]
    by_cases hj : j = k
    · simp [mutate, hi, hj, h i k]
    simp only [mutate, hi, hj, or_false, ↓reduceIte]
    rw [h i j, h i k, h k j]
    simp only [neg_neg]
    ring

  let bump (z x y : ℤ) : ℤ :=
    z + max x 0 * max y 0 - max (-x) 0 * max (-y) 0

  let step (s : State) (k : Fin 4) : State :=
    match k with
    | 0 => ⟨-s.1, -s.2.1, -s.2.2.1, bump s.2.2.2.1 (-s.1) s.2.1, bump s.2.2.2.2.1 (-s.1) s.2.2.1, bump s.2.2.2.2.2 (-s.2.1) s.2.2.1⟩
    | 1 => ⟨-s.1, bump s.2.1 s.1 s.2.2.2.1, bump s.2.2.1 s.1 s.2.2.2.2.1, -s.2.2.2.1, -s.2.2.2.2.1, bump s.2.2.2.2.2 (-s.2.2.2.1) s.2.2.2.2.1⟩
    | 2 => ⟨bump s.1 s.2.1 (-s.2.2.2.1), -s.2.1, bump s.2.2.1 s.2.1 s.2.2.2.2.2, -s.2.2.2.1, bump s.2.2.2.2.1 s.2.2.2.1 s.2.2.2.2.2, -s.2.2.2.2.2⟩
    | 3 => ⟨bump s.1 s.2.2.1 (-s.2.2.2.2.1), bump s.2.1 s.2.2.1 (-s.2.2.2.2.2), -s.2.2.1, bump s.2.2.2.1 s.2.2.2.2.1 (-s.2.2.2.2.2), -s.2.2.2.2.1, -s.2.2.2.2.2⟩

  have step_eq (s : State) (k : Fin 4) : step s k = toState (mutate (ofState s) k) := by
    fin_cases k <;> rfl

  have matrix_step (s : State) (k : Fin 4) :
      ofState (step s k) = mutate (ofState s) k := by
    rw [step_eq, state_roundtrip _ (mutate_skew _ (matrix_skew s) k)]

  let inBox (h : ℕ) (s : State) : Bool :=
    s.1.natAbs ≤ h && s.2.1.natAbs ≤ h && s.2.2.1.natAbs ≤ h &&
      s.2.2.2.1.natAbs ≤ h && s.2.2.2.2.1.natAbs ≤ h && s.2.2.2.2.2.natAbs ≤ h

  have inBox_spec (h : ℕ) (s : State) : inBox h s = true ↔ height (ofState s) ≤ h := by
    simp only [inBox, Bool.and_eq_true, decide_eq_true_eq, height,
      Finset.sup_le_iff, Finset.mem_univ, true_implies, Prod.forall]
    constructor
    · rintro ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ i j
      fin_cases i <;> fin_cases j <;> simp [ofState, a, b, c, d, e, f]
    · intro hAll
      exact ⟨⟨⟨⟨⟨hAll 0 1, hAll 0 2⟩, hAll 0 3⟩, hAll 1 2⟩, hAll 1 3⟩, hAll 2 3⟩



  let isAcyclic (s : State) : Prop := Acyclic (ofState s)

  have isAcyclic_spec (s : State) : isAcyclic s ↔ Acyclic (ofState s) := Iff.rfl

  let size (s : State) : ℕ :=
    max (max (max s.1.natAbs s.2.1.natAbs) (max s.2.2.1.natAbs s.2.2.2.1.natAbs))
      (max s.2.2.2.2.1.natAbs s.2.2.2.2.2.natAbs)

  have size_spec (s : State) : size s = height (ofState s) := by
    have both (h : ℕ) : size s ≤ h ↔ height (ofState s) ≤ h := by
      rw [← inBox_spec]
      simp only [size, inBox, Bool.and_eq_true, decide_eq_true_eq, max_le_iff]
      tauto
    exact le_antisymm ((both _).mpr le_rfl) ((both _).mp le_rfl)

  let walk (s : State) (u : List (Fin 4)) : State := u.foldl step s

  have walk_cons (s : State) (k : Fin 4) (u : List (Fin 4)) :
      walk s (k :: u) = walk (step s k) u := rfl

  have matrix_walk (s : State) (u : List (Fin 4)) :
      ofState (walk s u) = runMutations (ofState s) u := by
    induction u generalizing s with
    | nil => rfl
    | cons k u ih =>
      change ofState (walk (step s k) u) = runMutations (mutate (ofState s) k) u
      rw [ih, matrix_step]



  let matrixRelabel (B : QuiverMatrix) (p : Equiv.Perm (Fin 4)) (neg : Bool) : QuiverMatrix :=
    fun i j => if neg then -B (p i) (p j) else B (p i) (p j)

  let relabel (s : State) (p : Equiv.Perm (Fin 4)) (neg : Bool) : State :=
    toState (matrixRelabel (ofState s) p neg)

  have toState_ofState (s : State) : toState (ofState s) = s := by cases s; rfl

  have ofState_injective : Function.Injective ofState := by
    intro s t h
    simpa only [toState_ofState] using congrArg toState h

  have matrix_relabel (s : State) (p : Equiv.Perm (Fin 4)) (neg : Bool) :
      ofState (relabel s p neg) = matrixRelabel (ofState s) p neg := by
    apply state_roundtrip
    intro i j
    cases neg <;> simp [matrixRelabel, matrix_skew s (p i) (p j)]

  have relabel_inv (s : State) (p : Equiv.Perm (Fin 4)) (neg : Bool) :
      relabel (relabel s p neg) p.symm neg = s := by
    apply ofState_injective
    simp only [matrix_relabel]
    ext i j
    cases neg <;> simp [matrixRelabel]

  have relabel_size (s : State) (p : Equiv.Perm (Fin 4)) (neg : Bool) :
      size (relabel s p neg) = size s := by
    have ht (B : QuiverMatrix) (h : ℕ) : height B ≤ h ↔ ∀ i j, (B i j).natAbs ≤ h := by
      simp only [height, Finset.sup_le_iff, Finset.mem_univ, true_implies, Prod.forall]
    have size_le (t : State) (q : Equiv.Perm (Fin 4)) : size (relabel t q neg) ≤ size t := by
      rw [size_spec, matrix_relabel, ht]
      intro i j
      have hb := (ht _ _).1 (show height (ofState t) ≤ size t by rw [size_spec]) (q i) (q j)
      cases neg <;> simpa [matrixRelabel] using hb
    exact le_antisymm (size_le s p) (by simpa only [relabel_inv] using size_le (relabel s p neg) p.symm)

  have relabel_acyclic (s : State) (p : Equiv.Perm (Fin 4)) (neg : Bool) :
      isAcyclic (relabel s p neg) = isAcyclic s := by
    have forward (t : State) (q : Equiv.Perm (Fin 4)) (ha : Acyclic (ofState t)) :
        Acyclic (ofState (relabel t q neg)) := by
      rw [matrix_relabel]
      obtain ⟨rank, hrank⟩ := ha
      cases neg
      · refine ⟨q.trans rank, ?_⟩
        intro i j hij
        exact hrank (q i) (q j) hij
      · refine ⟨(q.trans rank).trans Fin.revPerm, ?_⟩
        intro i j hij
        have opp : 0 < ofState t (q j) (q i) := by
          simpa [matrixRelabel, matrix_skew t (q j) (q i)] using hij
        exact Fin.rev_lt_rev.mpr (hrank (q j) (q i) opp)
    apply propext
    exact ⟨fun h => by simpa only [relabel_inv] using forward (relabel s p neg) p.symm h, forward s p⟩

  have relabel_step (s : State) (p : Equiv.Perm (Fin 4)) (neg : Bool) (k : Fin 4) :
      relabel (step s (p k)) p neg = step (relabel s p neg) k := by
    apply ofState_injective
    rw [matrix_relabel, matrix_step, matrix_step, matrix_relabel]
    ext i j
    cases neg <;> simp only [matrixRelabel, Bool.false_eq_true, ↓reduceIte, mutate,
        p.injective.eq_iff] <;> split_ifs <;> simp only [neg_neg] <;> ring

  have relabel_walk (s : State) (p : Equiv.Perm (Fin 4)) (neg : Bool) (u : List (Fin 4)) :
      relabel (walk s (u.map p)) p neg = walk (relabel s p neg) u := by
    induction u generalizing s with
    | nil => rfl
    | cons k u ih => rw [List.map_cons, walk_cons, walk_cons, ih, relabel_step]

  have step_involutive (s : State) (k : Fin 4) : step (step s k) k = s := by
    apply ofState_injective
    rw [matrix_step, matrix_step]
    ext i j
    by_cases hi : i = k
    · simp [mutate, hi]
    by_cases hj : j = k
    · simp [mutate, hj]
    simp only [mutate, hi, hj, or_false, ↓reduceIte, or_true, neg_neg]
    ring

  let Orbit (s t : State) : Prop :=
    ∃ (p : Equiv.Perm (Fin 4)) (neg : Bool), relabel s p neg = t

  have orbit_size {s t : State} (h : Orbit s t) : size t = size s := by
    obtain ⟨p, neg, rfl⟩ := h
    exact relabel_size _ _ _


  have orbit_step {s t : State} (h : Orbit s t) (k : Fin 4) :
      ∃ j : Fin 4, Orbit (step s k) (step t j) := by
    obtain ⟨p, neg, rfl⟩ := h
    refine ⟨p.symm k, p, neg, ?_⟩
    simpa only [Equiv.apply_symm_apply] using relabel_step s p neg (p.symm k)


  let SeedNonnegative (t : State) : Prop :=
    0 ≤ t.1 ∧ 0 ≤ t.2.1 ∧ 0 ≤ t.2.2.1 ∧ 0 ≤ t.2.2.2.1 ∧ 0 ≤ t.2.2.2.2.1 ∧ 0 ≤ t.2.2.2.2.2

  have ordered_seed_formula (t : State) (ht : SeedNonnegative t) :
      step t 1 = ⟨-t.1, t.2.1+t.1*t.2.2.2.1, t.2.2.1+t.1*t.2.2.2.2.1, -t.2.2.2.1, -t.2.2.2.2.1, t.2.2.2.2.2⟩ := by
    obtain ⟨ha,_,_,hd,he,_⟩ := ht
    simp [step,bump, max_eq_left ha, max_eq_left hd, max_eq_left he,
      max_eq_right (neg_nonpos.mpr ha), max_eq_right (neg_nonpos.mpr hd),
      max_eq_right (neg_nonpos.mpr he)]

  have ordered_seed_zero (s : State) (hs : SeedNonnegative s) :
      isAcyclic (step s 0) := by
    obtain ⟨ha,hb,hc,hd,he,hf⟩ := hs
    let p : Equiv.Perm (Fin 4) := {
      toFun := ![3,0,1,2]
      invFun := ![1,2,3,0]
      left_inv := by decide
      right_inv := by decide }
    refine ⟨p, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [p,ofState,step,bump, max_eq_right (neg_nonpos.mpr ha),
        max_eq_right (neg_nonpos.mpr hb), max_eq_right (neg_nonpos.mpr hc),
        max_eq_left ha,max_eq_left hb,max_eq_left hc,
        not_lt.mpr ha,not_lt.mpr hb,not_lt.mpr hc,not_lt.mpr hd,not_lt.mpr he,not_lt.mpr hf]

  have height_at_acyclic_step (B : QuiverMatrix)
      (hs : ∀ i j, B i j = -B j i) (ha : Acyclic B) (k : Fin 4) :
      height B ≤ height (mutate B k) := by
    obtain ⟨r, hr⟩ := ha
    have posEntry (i j : Fin 4) (hp : 0 < B i j) :
        (B i j).natAbs ≤ (mutate B k i j).natAbs := by
      by_cases hik : i = k
      · simp [mutate, hik]
      by_cases hjk : j = k
      · simp [mutate, hjk]
      have vanishes : max (-B i k) 0 * max (-B k j) 0 = 0 := by
        by_cases hleft : 0 ≤ B i k
        · rw [max_eq_right (neg_nonpos.mpr hleft), zero_mul]
        by_cases hright : 0 ≤ B k j
        · rw [max_eq_right (neg_nonpos.mpr hright), mul_zero]
        have hki : 0 < B k i := by rw [hs k i]; omega
        have hjk' : 0 < B j k := by rw [hs j k]; omega
        exact (lt_asymm (hr i j hp) ((hr j k hjk').trans (hr k i hki))).elim
      simp only [mutate, hik, hjk, or_self, ↓reduceIte, vanishes, sub_zero]
      have hadd : 0 ≤ max (B i k) 0 * max (B k j) 0 :=
        mul_nonneg (le_max_right _ _) (le_max_right _ _)
      omega
    unfold height
    apply Finset.sup_le
    rintro ⟨i,j⟩ _
    apply le_trans _ (Finset.le_sup (Finset.mem_univ (i,j)))
    rcases lt_trichotomy (B i j) 0 with hn | hz | hp
    · have hbr : 0 < B j i := by rw [hs j i]; omega
      simpa only [hs i j, Int.natAbs_neg,
        mutate_skew B hs k i j] using posEntry j i hbr
    · simp [hz]
    · exact posEntry i j hp

  have size_fields (s : State) (h : ℕ) : size s ≤ h ↔
      s.1.natAbs ≤ h ∧ s.2.1.natAbs ≤ h ∧ s.2.2.1.natAbs ≤ h ∧
      s.2.2.2.1.natAbs ≤ h ∧ s.2.2.2.2.1.natAbs ≤ h ∧ s.2.2.2.2.2.natAbs ≤ h := by
    simp only [size,max_le_iff]
    tauto

  have sorted_middle_two (s : State) (hn : SeedNonnegative s) (l : Fin 4) :
      size s ≤ size (step (step s 1) l) := by
    obtain ⟨a,b,c,d,e,f⟩ := s
    obtain ⟨ha,hb,hc,hd,he,hf⟩ := hn
    change 0 ≤ a at ha
    change 0 ≤ b at hb
    change 0 ≤ c at hc
    change 0 ≤ d at hd
    change 0 ≤ e at he
    change 0 ≤ f at hf
    let B := b+a*d
    let C := c+a*e
    have hB : 0 ≤ B := add_nonneg hb (mul_nonneg ha hd)
    have hC : 0 ≤ C := add_nonneg hc (mul_nonneg ha he)
    have bB : b ≤ B := le_add_of_nonneg_right (mul_nonneg ha hd)
    have cC : c ≤ C := le_add_of_nonneg_right (mul_nonneg ha he)
    have mid : step ⟨a,b,c,d,e,f⟩ 1 = ⟨-a,B,C,-d,-e,f⟩ :=
      ordered_seed_formula _ ⟨ha,hb,hc,hd,he,hf⟩
    rw [mid]
    have terminalBounds := fun l => (size_fields (step ⟨-a,B,C,-d,-e,f⟩ l) _).1 (le_refl _)
    fin_cases l
    · have form : step ⟨-a,B,C,-d,-e,f⟩ 0 = ⟨a,-B,-C,-d+a*B,-e+a*C,f⟩ := by
        simp [step,bump,max_eq_left ha,max_eq_left hB,max_eq_left hC,
          max_eq_right (neg_nonpos.mpr ha),max_eq_right (neg_nonpos.mpr hB),max_eq_right (neg_nonpos.mpr hC)]
      change size ⟨a,b,c,d,e,f⟩ ≤ size (step ⟨-a,B,C,-d,-e,f⟩ 0)
      rw [form]
      apply (size_fields _ _).2
      have H := terminalBounds 0
      rw [form] at H
      obtain ⟨h1,h2,h3,h4,h5,h6⟩ := H
      dsimp only at h1 h2 h3 h4 h5 h6 ⊢
      have hd' : d.natAbs ≤ size ⟨a,-B,-C,-d+a*B,-e+a*C,f⟩ := by
        by_cases hzero : a = 0
        · simpa [hzero] using h4
        · have had : 1 ≤ a := by omega
          have dB : d ≤ B := by dsimp [B]; nlinarith only [mul_nonneg (sub_nonneg.mpr had) hd,hb]
          omega
      have he' : e.natAbs ≤ size ⟨a,-B,-C,-d+a*B,-e+a*C,f⟩ := by
        by_cases hzero : a = 0
        · simpa [hzero] using h5
        · have hae : 1 ≤ a := by omega
          have eC : e ≤ C := by dsimp [C]; nlinarith only [mul_nonneg (sub_nonneg.mpr hae) he,hc]
          omega
      exact ⟨h1,by omega,by omega,hd',he',h6⟩
    · have inv : step ⟨-a,B,C,-d,-e,f⟩ 1 = ⟨a,b,c,d,e,f⟩ := by rw [←mid]; exact step_involutive ⟨a,b,c,d,e,f⟩ 1
      change size ⟨a,b,c,d,e,f⟩ ≤ size (step ⟨-a,B,C,-d,-e,f⟩ 1)
      rw [inv]
    · have form : step ⟨-a,B,C,-d,-e,f⟩ 2 = ⟨-a+B*d,-B,C+B*f,d,-e,-f⟩ := by
        simp [step,bump,max_eq_left hd,max_eq_left hB,max_eq_left hf,
          max_eq_right (neg_nonpos.mpr hd),max_eq_right (neg_nonpos.mpr hB),max_eq_right (neg_nonpos.mpr hf)]
      change size ⟨a,b,c,d,e,f⟩ ≤ size (step ⟨-a,B,C,-d,-e,f⟩ 2)
      rw [form]
      apply (size_fields _ _).2
      have H := terminalBounds 2
      rw [form] at H
      obtain ⟨h1,h2,h3,h4,h5,h6⟩ := H
      dsimp only at h1 h2 h3 h4 h5 h6 ⊢
      have ha' : a.natAbs ≤ size ⟨-a+B*d,-B,C+B*f,d,-e,-f⟩ := by
        by_cases hzero : d = 0
        · simpa [hzero] using h1
        · have hd1 : 1 ≤ d := by omega
          have aB : a ≤ B := by dsimp [B]; nlinarith only [mul_nonneg ha (sub_nonneg.mpr hd1),hb]
          omega
      have grows : 0 ≤ B*f := mul_nonneg hB hf
      exact ⟨ha',by omega,by omega,h4,by simpa using h5,by simpa using h6⟩
    · have form : step ⟨-a,B,C,-d,-e,f⟩ 3 = ⟨-a+C*e,B,-C,-d-e*f,e,-f⟩ := by
        simp [step,bump,max_eq_left he,max_eq_left hC,max_eq_left hf,
          max_eq_right (neg_nonpos.mpr he),max_eq_right (neg_nonpos.mpr hC),max_eq_right (neg_nonpos.mpr hf)]
      change size ⟨a,b,c,d,e,f⟩ ≤ size (step ⟨-a,B,C,-d,-e,f⟩ 3)
      rw [form]
      apply (size_fields _ _).2
      have H := terminalBounds 3
      rw [form] at H
      obtain ⟨h1,h2,h3,h4,h5,h6⟩ := H
      dsimp only at h1 h2 h3 h4 h5 h6 ⊢
      have ha' : a.natAbs ≤ size ⟨-a+C*e,B,-C,-d-e*f,e,-f⟩ := by
        by_cases hzero : e = 0
        · simpa [hzero] using h1
        · have he1 : 1 ≤ e := by omega
          have aC : a ≤ C := by dsimp [C]; nlinarith only [mul_nonneg ha (sub_nonneg.mpr he1),hc]
          omega
      have grows : 0 ≤ e*f := mul_nonneg he hf
      exact ⟨ha',by omega,by omega,by omega,h5,by simpa using h6⟩

  have sorted_source_two (s : State) (hn : SeedNonnegative s) (l : Fin 4) :
      size s ≤ size (step (step s 0) l) := by
    have a : Acyclic (ofState (step s 0)) := (isAcyclic_spec _).1 (ordered_seed_zero s hn)
    have sizeEq : size (step s 0) = size s := by
      obtain ⟨sa,sb,sc,sd,se,sf⟩ := s
      obtain ⟨ha,hb,hc,_,_,_⟩ := hn
      change 0 ≤ sa at ha
      change 0 ≤ sb at hb
      change 0 ≤ sc at hc
      simp [step,bump,size, max_eq_left ha,max_eq_left hb,max_eq_left hc,
        max_eq_right (neg_nonpos.mpr ha),max_eq_right (neg_nonpos.mpr hb),max_eq_right (neg_nonpos.mpr hc)]
    calc
      size s = size (step s 0) := sizeEq.symm
      _ ≤ size (step (step s 0) l) := by
        simpa only [←matrix_step, ←size_spec] using
          height_at_acyclic_step _ (matrix_skew _) a l

  have relabel_two (s : State) (p : Equiv.Perm (Fin 4)) (neg : Bool) (k l : Fin 4) :
      relabel (step (step s (p k)) (p l)) p neg = step (step (relabel s p neg) k) l := by
    rw [relabel_step,relabel_step]

  have reverse_nonnegative (s : State) (h : SeedNonnegative s) :
      SeedNonnegative (relabel s Fin.revPerm true) := by
    obtain ⟨ha,hb,hc,hd,he,hf⟩ := h
    change 0 ≤ -(-s.2.2.2.2.2) ∧ 0 ≤ -(-s.2.2.2.2.1) ∧ 0 ≤ -(-s.2.2.1) ∧ 0 ≤ -(-s.2.2.2.1) ∧ 0 ≤ -(-s.2.1) ∧ 0 ≤ -(-s.1)
    simpa only [neg_neg] using And.intro hf (And.intro he (And.intro hc (And.intro hd (And.intro hb ha))))

  have sorted_two (s : State) (hs : SeedNonnegative s) (k l : Fin 4) :
      size s ≤ size (step (step s k) l) := by
    let p : Equiv.Perm (Fin 4) := Fin.revPerm
    let l' := p.symm l
    have hp : p l' = l := Equiv.apply_symm_apply p l
    have hzero : p 0 = 3 := by decide
    have hone : p 1 = 2 := by decide
    have revZero := sorted_source_two (relabel s p true) (reverse_nonnegative s hs) l'
    have revOne := sorted_middle_two (relabel s p true) (reverse_nonnegative s hs) l'
    rw [← relabel_two s p true 0 l', relabel_size, relabel_size, hzero, hp] at revZero
    rw [← relabel_two s p true 1 l', relabel_size, relabel_size, hone, hp] at revOne
    fin_cases k
    · exact sorted_source_two s hs l
    · exact sorted_middle_two s hs l
    · exact revOne
    · exact revZero

  have two_no_drop (s : State) (ha : Acyclic (ofState s)) (k l : Fin 4) :
      size s ≤ size (step (step s k) l) := by
    obtain ⟨r,hr⟩ := ha
    let p := r.symm
    let t := relabel s p false
    have point (i j : Fin 4) (hij : i < j) : 0 ≤ ofState t i j := by
      rw [show ofState t = _ from matrix_relabel _ _ _]
      change 0 ≤ ofState s (p i) (p j)
      by_contra! h
      have reversed : 0 < ofState s (p j) (p i) := by rw [matrix_skew s (p j) (p i)]; omega
      have rankRev := hr _ _ reversed
      exact lt_asymm hij (by simpa [p] using rankRev)
    have ht : SeedNonnegative t :=
      ⟨point 0 1 (by decide),point 0 2 (by decide),point 0 3 (by decide),
        point 1 2 (by decide),point 1 3 (by decide),point 2 3 (by decide)⟩
    have h := sorted_two t ht (p.symm k) (p.symm l)
    change size (relabel s p false) ≤ size (step (step (relabel s p false) (p.symm k)) (p.symm l)) at h
    simpa only [←relabel_two, Equiv.apply_symm_apply, relabel_size] using h

  /- A path of at most two mutations to an acyclic quiver cannot end at
  larger height than its initial state. -/
  have short_acyclic_terminal (s : State) (u : List (Fin 4)) (h : u.length ≤ 2)
      (ha : Acyclic (ofState (walk s u))) : size (walk s u) ≤ size s := by
    cases u with
    | nil => exact le_rfl
    | cons k u =>
      cases u with
      | nil =>
        change Acyclic (ofState (step s k)) at ha
        have bound := height_at_acyclic_step _ (matrix_skew _) ha k
        change size (step s k) ≤ size s
        simpa only [←matrix_step,step_involutive,←size_spec] using bound
      | cons l u =>
        have hu : u = [] := by
          apply List.length_eq_zero_iff.mp
          simp only [List.length_cons] at h
          omega
        subst u
        change Acyclic (ofState (step (step s k) l)) at ha
        have bound := two_no_drop _ ha l k
        change size (step (step s k) l) ≤ size s
        simpa only [step_involutive] using bound



  have walk_append (s : State) (u v : List (Fin 4)) :
      walk s (u ++ v) = walk (walk s u) v := by
    exact List.foldl_append

  have low_route_append {s : State} {h : ℕ} {u v : List (Fin 4)}
      (hu : ∀ t ≤ u.length, size (walk s (u.take t)) ≤ h)
      (hv : ∀ t ≤ v.length, size (walk (walk s u) (v.take t)) ≤ h) :
      ∀ t ≤ (u ++ v).length, size (walk s ((u ++ v).take t)) ≤ h := by
    intro t ht
    by_cases hu' : t ≤ u.length
    · rw [List.take_append_of_le_length hu']
      exact hu t hu'
    · rw [List.take_append, List.take_of_length_le (by omega : u.length ≤ t), walk_append]
      exact hv _ (by simp only [List.length_append] at ht; omega)

  /- Split the upper-box walk at its first visit to the lower box. -/
  have first_return {s : State} {h : ℕ} {u : List (Fin 4)} (high : h < size s)
      (bound : ∀ t ≤ u.length, size (walk s (u.take t)) ≤ h + 1)
      (visits : ∃ t ≤ u.length, size (walk s (u.take t)) ≤ h) :
      ∃ v w : List (Fin 4), u = v ++ w ∧ size (walk s v) ≤ h ∧
        (∀ t < v.length, size (walk s (v.take t)) = h + 1) ∧ v ≠ [] ∧
        ∀ t ≤ w.length, size (walk (walk s v) (w.take t)) ≤ h + 1 := by
    classical
    let k := Nat.find visits
    obtain ⟨hk, hlow⟩ := Nat.find_spec visits
    change k ≤ u.length at hk
    change size (walk s (u.take k)) ≤ h at hlow
    have hlen : (u.take k).length = k := by simp [hk]
    have hkpos : 0 < k := by
      by_contra! hz
      have hzero : k = 0 := by omega
      rw [hzero] at hlow
      simp only [List.take_zero, walk, List.foldl_nil, Nat.not_le_of_lt high] at hlow
    refine ⟨u.take k, u.drop k, (List.take_append_drop k u).symm, hlow, ?_, ?_, ?_⟩
    · intro t ht
      rw [hlen] at ht
      have hf := Nat.find_min visits ht
      have ht' : t ≤ u.length := ht.le.trans hk
      have habove : h < size (walk s (u.take t)) := by
        exact Nat.lt_of_not_ge (fun hle => hf ⟨ht', hle⟩)
      rw [List.take_take, Nat.min_eq_left ht.le]
      have hb := bound t ht'
      omega
    · intro he
      have := congrArg List.length he
      simp only [hlen, List.length_nil] at this
      omega
    · intro t ht
      have hk' : k + t ≤ u.length := by
        simp only [List.length_drop] at ht
        omega
      have hb := bound (k+t) hk'
      rwa [List.take_add, walk_append] at hb


  have maxOrbitTrans {s t u : State} (hst : Orbit s t) (htu : Orbit t u) : Orbit s u := by
    obtain ⟨p, e, rfl⟩ := hst
    obtain ⟨q, f, rfl⟩ := htu
    refine ⟨q.trans p, e ^^ f, ofState_injective ?_⟩
    simp only [matrix_relabel]
    ext i j
    cases e <;> cases f <;> simp [matrixRelabel]


  let maxT (F i : ℤ) : State := ⟨-F,-i,i-1,1-i,i-2,-2⟩
  let maxU (F : ℤ) : State := ⟨-F,-1,0,0,1,2⟩
  let maxV (F : ℤ) : State := ⟨-F,-2,1,1,-F,0⟩
  let maxSeed (F : ℤ) : State := ⟨1,2,0,0,F,1⟩
  let AffineFamily (F : ℕ) (s : State) : Prop :=
    Orbit s (maxU F) ∨ Orbit s (maxV F) ∨
      ∃ i : ℤ, 1 ≤ i ∧ i ≤ (F : ℤ) ∧ Orbit s (maxT F i)

  let maxPerm_ident : Equiv.Perm (Fin 4) := {
    toFun := ![0,1,2,3]
    invFun := ![0,1,2,3]
    left_inv := by decide
    right_inv := by decide }
  have maxRel_ident_false (s : State) :
      relabel s maxPerm_ident false = ⟨s.1,s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2.1,s.2.2.2.2.2⟩ := rfl
  have maxRel_ident_true (s : State) :
      relabel s maxPerm_ident true = ⟨-(s.1),-(s.2.1),-(s.2.2.1),-(s.2.2.2.1),-(s.2.2.2.2.1),-(s.2.2.2.2.2)⟩ := rfl

  let maxPerm_last : Equiv.Perm (Fin 4) := {
    toFun := ![0,1,3,2]
    invFun := ![0,1,3,2]
    left_inv := by decide
    right_inv := by decide }
  have maxRel_last_false (s : State) :
      relabel s maxPerm_last false = ⟨s.1,s.2.2.1,s.2.1,s.2.2.2.2.1,s.2.2.2.1,-s.2.2.2.2.2⟩ := rfl
  have maxRel_last_true (s : State) :
      relabel s maxPerm_last true = ⟨-(s.1),-(s.2.2.1),-(s.2.1),-(s.2.2.2.2.1),-(s.2.2.2.1),-(-s.2.2.2.2.2)⟩ := rfl

  let maxPerm_both : Equiv.Perm (Fin 4) := {
    toFun := ![1,0,3,2]
    invFun := ![1,0,3,2]
    left_inv := by decide
    right_inv := by decide }
  have maxRel_both_false (s : State) :
      relabel s maxPerm_both false = ⟨-s.1,s.2.2.2.2.1,s.2.2.2.1,s.2.2.1,s.2.1,-s.2.2.2.2.2⟩ := rfl
  have maxRel_both_true (s : State) :
      relabel s maxPerm_both true = ⟨-(-s.1),-(s.2.2.2.2.1),-(s.2.2.2.1),-(s.2.2.1),-(s.2.1),-(-s.2.2.2.2.2)⟩ := rfl

  let maxPerm_v1 : Equiv.Perm (Fin 4) := {
    toFun := ![3,0,2,1]
    invFun := ![1,3,2,0]
    left_inv := by decide
    right_inv := by decide }
  have maxRel_v1_false (s : State) :
      relabel s maxPerm_v1 false = ⟨-s.2.2.1,-s.2.2.2.2.2,-s.2.2.2.2.1,s.2.1,s.1,-s.2.2.2.1⟩ := rfl
  have maxRel_v1_true (s : State) :
      relabel s maxPerm_v1 true = ⟨-(-s.2.2.1),-(-s.2.2.2.2.2),-(-s.2.2.2.2.1),-(s.2.1),-(s.1),-(-s.2.2.2.1)⟩ := rfl

  let maxPerm_v3 : Equiv.Perm (Fin 4) := {
    toFun := ![1,3,2,0]
    invFun := ![3,0,2,1]
    left_inv := by decide
    right_inv := by decide }
  have maxRel_v3_false (s : State) :
      relabel s maxPerm_v3 false = ⟨s.2.2.2.2.1,s.2.2.2.1,-s.1,-s.2.2.2.2.2,-s.2.2.1,-s.2.1⟩ := rfl
  have maxRel_v3_true (s : State) :
      relabel s maxPerm_v3 true = ⟨-(s.2.2.2.2.1),-(s.2.2.2.1),-(-s.1),-(-s.2.2.2.2.2),-(-s.2.2.1),-(-s.2.1)⟩ := rfl

  let maxPerm_seed : Equiv.Perm (Fin 4) := {
    toFun := ![3,1,2,0]
    invFun := ![3,1,2,0]
    left_inv := by decide
    right_inv := by decide }
  have maxRel_seed_false (s : State) :
      relabel s maxPerm_seed false = ⟨-s.2.2.2.2.1,-s.2.2.2.2.2,-s.2.2.1,s.2.2.2.1,-s.1,-s.2.1⟩ := rfl
  have maxRel_seed_true (s : State) :
      relabel s maxPerm_seed true = ⟨-(-s.2.2.2.2.1),-(-s.2.2.2.2.2),-(-s.2.2.1),-(s.2.2.2.1),-(-s.1),-(-s.2.1)⟩ := rfl

  have max_seed (F : ℕ) (_hF : 3 ≤ F) : Orbit (maxSeed F) (maxT F 1) := by
    refine ⟨maxPerm_seed, false, ?_⟩
    rw [maxRel_seed_false]
    simp (disch := omega) [maxT, maxSeed]

  have max_T1_0 (F : ℕ) (_hF : 3 ≤ F) : Orbit (step (maxT F 1) 0) (maxU F) := by
    refine ⟨maxPerm_ident, true, ?_⟩
    rw [maxRel_ident_true]
    simp (disch := omega) [maxT, maxU, step, bump]

  have max_T1_1 (F : ℕ) (_hF : 3 ≤ F) : Orbit (step (maxT F 1) 1) (maxV F) := by
    refine ⟨maxPerm_v1, true, ?_⟩
    rw [maxRel_v1_true]
    simp (disch := omega) [maxT, maxV, step, bump]

  have max_T1_3 (F : ℕ) (_hF : 3 ≤ F) : Orbit (step (maxT F 1) 3) (maxU F) := by
    refine ⟨maxPerm_ident, false, ?_⟩
    rw [maxRel_ident_false]
    simp (disch := omega) [maxT, maxU, step, bump]

  have max_T2_0 (F : ℕ) (_hF : 3 ≤ F) : Orbit (step (maxT F 2) 0) (maxV F) := by
    refine ⟨maxPerm_ident, true, ?_⟩
    rw [maxRel_ident_true]
    simp (disch := omega) [maxT, maxV, step, bump]

  have max_U_0 (F : ℕ) (_hF : 3 ≤ F) : Orbit (step (maxU F) 0) (maxT F 1) := by
    refine ⟨maxPerm_ident, true, ?_⟩
    rw [maxRel_ident_true]
    simp (disch := omega) [maxU, maxT, step, bump]

  have max_U_1 (F : ℕ) (_hF : 3 ≤ F) : Orbit (step (maxU F) 1) (maxT F 1) := by
    refine ⟨maxPerm_both, false, ?_⟩
    rw [maxRel_both_false]
    simp (disch := omega) [maxU, maxT, step, bump]

  have max_U_2 (F : ℕ) (_hF : 3 ≤ F) : Orbit (step (maxU F) 2) (maxT F 1) := by
    refine ⟨maxPerm_both, true, ?_⟩
    rw [maxRel_both_true]
    simp (disch := omega) [maxU, maxT, step, bump]

  have max_U_3 (F : ℕ) (_hF : 3 ≤ F) : Orbit (step (maxU F) 3) (maxT F 1) := by
    refine ⟨maxPerm_ident, false, ?_⟩
    rw [maxRel_ident_false]
    simp (disch := omega) [maxU, maxT, step, bump]

  have max_V_0 (F : ℕ) (_hF : 3 ≤ F) : Orbit (step (maxV F) 0) (maxT F 2) := by
    refine ⟨maxPerm_ident, true, ?_⟩
    rw [maxRel_ident_true]
    simp (disch := omega) [maxV, maxT, step, bump]

  have max_V_3 (F : ℕ) (_hF : 3 ≤ F) : Orbit (step (maxV F) 3) (maxT F 1) := by
    refine ⟨maxPerm_v3, true, ?_⟩
    rw [maxRel_v3_true]
    simp (disch := omega) [maxV, maxT, step, bump]

  have max_Ti_2 (F : ℕ) (_hF : 3 ≤ F) (i : ℤ) (hi : 1 ≤ i) : Orbit (step (maxT F i) 2) (maxT F (i+1)) := by
    refine ⟨maxPerm_last, false, ?_⟩
    rw [maxRel_last_false]
    simp (disch := omega) [maxT, step, bump]
    have hb : i - 1 - i * 2 = -1 + -i := by omega
    have hd : i - 2 - (i - 1) * 2 = -i := by omega
    have he : i - 1 = i + 1 - 2 := by omega
    rw [hb,hd,he]

  have max_Ti_3 (F : ℕ) (_hF : 3 ≤ F) (i : ℤ) (hi : 2 ≤ i) : Orbit (step (maxT F i) 3) (maxT F (i-1)) := by
    refine ⟨maxPerm_last, false, ?_⟩
    rw [maxRel_last_false]
    simp (disch := omega) [maxT, step, bump]
    have hc : -i + (i - 1) * 2 = i - 1 - 1 := by omega
    have hd : 2 - i = 1 - (i - 1) := by omega
    have he : 1 - i + (i - 2) * 2 = i - 1 - 2 := by omega
    rw [hc,hd,he]
  have maxAbsBound (z : ℤ) (F : ℕ) : z.natAbs ≤ F ↔ -(F:ℤ) ≤ z ∧ z ≤ (F:ℤ) := by
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, abs_le]

  have maxBounds (s : State) (F : ℕ) : size s ≤ F ↔
      (-↑F ≤ s.1 ∧ s.1 ≤ ↑F) ∧ (-↑F ≤ s.2.1 ∧ s.2.1 ≤ ↑F) ∧ (-↑F ≤ s.2.2.1 ∧ s.2.2.1 ≤ ↑F) ∧
      (-↑F ≤ s.2.2.2.1 ∧ s.2.2.2.1 ≤ ↑F) ∧ (-↑F ≤ s.2.2.2.2.1 ∧ s.2.2.2.2.1 ≤ ↑F) ∧ (-↑F ≤ s.2.2.2.2.2 ∧ s.2.2.2.2.2 ≤ ↑F) := by
    simp only [size,max_le_iff,maxAbsBound]
    tauto

  have maxSizeGeneric (s : State) (F : ℕ) (ha : s.1 = -(F:ℤ)) (hh : size s ≤ F) : size s = F := by
    have h := ((maxBounds s (size s)).mp le_rfl).1.1
    rw [ha] at h
    omega

  have AffineFamily_size {F : ℕ} (hF : 3 ≤ F) {s : State} (h : AffineFamily F s) : size s = F := by
    rcases h with hu | hv | ⟨i,hi,hiF,ht⟩
    · rw [← orbit_size hu]
      apply maxSizeGeneric _ _ rfl
      rw [maxBounds]
      simp only [maxU]
      omega
    · rw [← orbit_size hv]
      apply maxSizeGeneric _ _ rfl
      rw [maxBounds]
      simp only [maxV]
      omega
    · rw [← orbit_size ht]
      apply maxSizeGeneric _ _ rfl
      rw [maxBounds]
      simp only [maxT]
      omega

  have maxU_closed (F : ℕ) (hF : 3 ≤ F) (k : Fin 4) : AffineFamily F (step (maxU F) k) := by
    right;right;refine ⟨1,by decide,by omega,?_⟩
    fin_cases k
    · exact max_U_0 F hF
    · exact max_U_1 F hF
    · exact max_U_2 F hF
    · exact max_U_3 F hF

  have maxV_closed (F : ℕ) (hF : 3 ≤ F) (k : Fin 4) (hb : size (step (maxV F) k) ≤ F) :
      AffineFamily F (step (maxV F) k) := by
    fin_cases k
    · exact Or.inr (Or.inr ⟨2,by decide,by omega,max_V_0 F hF⟩)
    · have h := ((maxBounds _ _).mp hb).2.2.1.1
      simp (disch := omega) [maxV,step,bump] at h
      nlinarith [mul_nonneg (show (0:ℤ) ≤ (F:ℤ)-3 by omega) (show (0:ℤ) ≤ (F:ℤ)+1 by omega)]
    · have h := ((maxBounds _ _).mp hb).1.1
      simp (disch := omega) [maxV,step,bump] at h
    · exact Or.inr (Or.inr ⟨1,by decide,by omega,max_V_3 F hF⟩)

  have maxT_closed (F : ℕ) (hF : 3 ≤ F) (i : ℤ) (hi : 1 ≤ i) (hf : i ≤ F)
      (k : Fin 4) (hb : size (step (maxT F i) k) ≤ F) : AffineFamily F (step (maxT F i) k) := by
    fin_cases k
    · by_cases h1 : i=1
      · subst i; exact Or.inl (max_T1_0 F hF)
      by_cases h2 : i=2
      · subst i; exact Or.inr (Or.inl (max_T2_0 F hF))
      have h := ((maxBounds _ _).mp hb).2.2.2.2.1.2
      simp (disch := omega) [maxT,step,bump] at h
      nlinarith [mul_nonneg (show (0:ℤ) ≤ (F:ℤ) by omega) (show 0 ≤ i-3 by omega)]
    · by_cases h1 : i=1
      · subst i; exact Or.inr (Or.inl (max_T1_1 F hF))
      have h := ((maxBounds _ _).mp hb).2.1.1
      simp (disch := omega) [maxT,step,bump] at h
      nlinarith [mul_nonneg (show (0:ℤ) ≤ (F:ℤ) by omega) (show 0 ≤ i-2 by omega)]
    · have hh := max_Ti_2 F hF i hi
      have b := ((maxBounds _ _).mp ((orbit_size hh).trans_le hb)).2.1.1
      change -(F:ℤ) ≤ -(i+1) at b
      exact Or.inr (Or.inr ⟨i+1,by omega,by omega,hh⟩)
    · by_cases h1 : i=1
      · subst i; exact Or.inl (max_T1_3 F hF)
      exact Or.inr (Or.inr ⟨i-1,by omega,by omega,max_Ti_3 F hF i (by omega)⟩)

  have AffineFamily_preorbit {F : ℕ} {s t : State} (h : Orbit s t)
      (hh : AffineFamily F t) : AffineFamily F s := by
    rcases hh with u | v | ⟨i,hi,hf,hT⟩
    · exact Or.inl (maxOrbitTrans h u)
    · exact Or.inr (Or.inl (maxOrbitTrans h v))
    · exact Or.inr (Or.inr ⟨i,hi,hf,maxOrbitTrans h hT⟩)

  have AffineFamily_closed {F : ℕ} (hF : 3 ≤ F) {s : State} (h : AffineFamily F s)
      (k : Fin 4) (hb : size (step s k) ≤ F) : AffineFamily F (step s k) := by
    rcases h with hu | hv | ⟨i,hi,hf,ht⟩
    · obtain ⟨j,hj⟩ := orbit_step hu k
      exact AffineFamily_preorbit hj (maxU_closed F hF j)
    · obtain ⟨j,hj⟩ := orbit_step hv k
      exact AffineFamily_preorbit hj (maxV_closed F hF j ((orbit_size hj).trans_le hb))
    · obtain ⟨j,hj⟩ := orbit_step ht k
      exact AffineFamily_preorbit hj (maxT_closed F hF i hi hf j ((orbit_size hj).trans_le hb))




  have commute_if_nonedge (s : State) (k l : Fin 4)
      (hz : ofState s k l = 0) : step (step s k) l = step (step s l) k := by
    apply ofState_injective
    simp only [matrix_step]
    exact mutate_commute_nonedge _ _ _ (matrix_skew s) hz

  let BoundedAt (h : ℕ) (s : State) (u : List (Fin 4)) : Prop :=
    ∀ t ≤ u.length, size (walk s (u.take t)) ≤ h

  /- A path to an acyclic quiver staying in the specified height box. -/
  let LowAcyclic (h : ℕ) (s : State) : Prop :=
    ∃ u : List (Fin 4), BoundedAt h s u ∧ isAcyclic (walk s u)

  /- A low-to-low excursion whose strictly interior states have height `h+1`. -/
  let ReturnData (h : ℕ) (s : State) (u w : List (Fin 4)) : Prop :=
    size s ≤ h ∧ size (walk s u) ≤ h ∧
      (∀ t < u.length, 0 < t → size (walk s (u.take t)) = h+1) ∧
      BoundedAt (h+1) (walk s u) w ∧ isAcyclic (walk (walk s u) w)

  /- Either finish inside the lower box or rejoin the remaining route up to
  vertex relabeling and simultaneous reversal of arrows. -/
  let ReplaceExcursion (h : ℕ) (s t : State) : Prop :=
    LowAcyclic h s ∨ ∃ v : List (Fin 4), BoundedAt h s v ∧ Orbit (walk s v) t

  let Terminal : Prop := ∀ h : ℕ, 7 < h → ∀ (s : State) (u : List (Fin 4)), size s ≤ h →
    3 ≤ u.length → (∀ t ≤ u.length, 0 < t → size (walk s (u.take t)) = h+1) →
    isAcyclic (walk s u) → ¬ AffineFamily (h+1) (walk s u) → LowAcyclic h s

  let Returning (m : ℕ → Prop) (a : ℕ → State → Fin 4 → Prop) : Prop :=
    ∀ h : ℕ, 7 < h → ∀ (s : State) (k l : Fin 4) (u w : List (Fin 4)),
      k ≠ l → m (ofState s k l).natAbs → a h s l → ReturnData h s (k::l::u) w →
      ReplaceExcursion h s (walk s (k::l::u))

  have state_terminal (h1 : H1) : Terminal := by
    intro h hh s u hs hn bh ha exclude
    have hf : ¬ ∃ (p : Equiv.Perm (Fin 4)) (neg : Bool),
        let z := toState (matrixRelabel (ofState (walk s u)) p neg)
        z = maxU (h+1) ∨ z = maxV (h+1) ∨
          ∃ i : ℤ, 1 ≤ i ∧ i ≤ (↑(h+1) : ℤ) ∧ z = maxT (h+1) i := by
      rintro ⟨p,neg,hu | hv | ⟨i,hi,him,ht⟩⟩
      · exact exclude (Or.inl ⟨p,neg,hu⟩)
      · exact exclude (Or.inr (Or.inl ⟨p,neg,hv⟩))
      · exact exclude (Or.inr (Or.inr ⟨i,hi,him,p,neg,ht⟩))
    have hA := (isAcyclic_spec _).1 ha
    rw [matrix_walk] at hA
    obtain ⟨v,vb,va⟩ := h1 h hh (ofState s) u (matrix_skew s)
      (by simpa only [size_spec] using hs) hn
      (by simpa only [size_spec,matrix_walk] using bh) hA
      (by simpa only [matrix_walk,Nat.cast_add,Nat.cast_one] using hf)
    refine ⟨v,?_,(isAcyclic_spec _).2 ?_⟩
    · simpa only [BoundedAt,size_spec,matrix_walk] using vb
    · simpa only [matrix_walk] using va

  have state_returning (m : ℕ → Prop) (a : ℕ → QuiverMatrix → Fin 4 → Prop)
      (r : ∀ (h : ℕ), 7 < h → ∀ (B : QuiverMatrix) (k l : Fin 4) (u w : List (Fin 4)),
        (∀ i j, B i j = -B j i) → k ≠ l → m (B k l).natAbs → a h B l →
        let v := k::l::u
        let C := runMutations B v
        height B ≤ h → height C ≤ h →
        (∀ t < v.length, 0 < t → height (runMutations B (v.take t)) = h+1) →
        (∀ t ≤ w.length, height (runMutations C (w.take t)) ≤ h+1) →
        Acyclic (runMutations C w) →
        ∃ x : List (Fin 4), (∀ t ≤ x.length, height (runMutations B (x.take t)) ≤ h) ∧
          (Acyclic (runMutations B x) ∨
            ∃ (p : Equiv.Perm (Fin 4)) (neg : Bool), ∀ i j,
              C i j = if neg then -runMutations B x (p i) (p j) else runMutations B x (p i) (p j))) :
      Returning m (fun h s l => a h (ofState s) l) := by
    intro h hh s k l u w kne mult alt input
    obtain ⟨hs,he,bi,bw,aw⟩ := input
    have ha : Acyclic (runMutations (runMutations (ofState s) (k::l::u)) w) := by
      simpa only [matrix_walk] using (isAcyclic_spec _).1 aw
    obtain ⟨x,bx,done⟩ := r h hh (ofState s) k l u w (matrix_skew s) kne mult alt
      (by simpa only [size_spec] using hs) (by simpa only [size_spec,matrix_walk] using he)
      (by simpa only [size_spec,matrix_walk] using bi)
        (by simpa only [BoundedAt,size_spec,matrix_walk] using bw) ha
    have bl : BoundedAt h s x := by simpa only [BoundedAt,size_spec,matrix_walk] using bx
    rcases done with ac | ⟨p,neg,href⟩
    · exact Or.inl ⟨x,bl,(isAcyclic_spec _).2 (by simpa only [matrix_walk] using ac)⟩
    · refine Or.inr ⟨x,bl,p,neg,ofState_injective ?_⟩
      rw [matrix_relabel,matrix_walk,matrix_walk]
      ext i j
      exact (href i j).symm

  have bounded_tail {h : ℕ} {s : State} {k : Fin 4} {u : List (Fin 4)}
      (b : BoundedAt h s (k::u)) : BoundedAt h (step s k) u := by
    intro t ht
    simpa only [List.take_succ_cons,walk_cons] using b (t+1) (by simpa using Nat.succ_le_succ ht)

  have backward_affine {F : ℕ} (hF : 3 ≤ F) (u : List (Fin 4)) (s : State)
      (b : BoundedAt F s u) (ha : AffineFamily F (walk s u)) : AffineFamily F s := by
    induction u generalizing s with
    | nil => exact ha
    | cons k u ih =>
      have next := ih (step s k) (bounded_tail b) (by simpa only [walk_cons] using ha)
      have hb : size (step (step s k) k) ≤ F := by rw [step_involutive]; exact b 0 (Nat.zero_le _)
      simpa only [step_involutive] using AffineFamily_closed hF next k hb

  have bounded_prepend {h : ℕ} {s : State} {k : Fin 4} {u : List (Fin 4)}
      (hs : size s ≤ h) (bu : BoundedAt h (step s k) u) : BoundedAt h s (k::u) := by
    intro t ht
    cases t with
    | zero => exact hs
    | succ t =>
      rw [List.take_succ_cons,walk_cons]
      exact bu t (by simpa using ht)

  have swap_first_two {h : ℕ} {s : State} {k l : Fin 4} {u : List (Fin 4)}
      (eq : step (step s k) l = step (step s l) k) (b : BoundedAt h s (k::l::u))
      (hl : size (step s l) ≤ h) :
      BoundedAt h (step s l) (k::u) ∧ walk (step s l) (k::u) = walk s (k::l::u) := by
    constructor
    · intro j hj
      cases j with
      | zero => exact hl
      | succ t =>
        have bound := b (t+2) (by simp only [List.length_cons] at hj ⊢; omega)
        simpa only [List.take_succ_cons,walk_cons,eq] using bound
    · simp only [walk_cons,eq]

  have transport_low {h : ℕ} {s t : State} (o : Orbit s t) (ht : LowAcyclic h t) :
      LowAcyclic h s := by
    obtain ⟨p, neg, rfl⟩ := o
    obtain ⟨u, hu, ha⟩ := ht
    refine ⟨u.map p, ?_, ?_⟩
    · intro j hj
      have hbound := hu j (by simpa using hj)
      calc
        _ = size (relabel (walk s ((u.map p).take j)) p neg) := (relabel_size _ _ _).symm
        _ = size (walk (relabel s p neg) (u.take j)) := by rw [←List.map_take,relabel_walk]
        _ ≤ h := hbound
    · rwa [← relabel_walk,relabel_acyclic] at ha

  have low_path_of_upper (terminal : Terminal)
      (zero : Returning (· = 0) (fun h s l => h < size (step s l)))
      (one : Returning (· = 1) (fun _ _ _ => True))
      (large : Returning (2 ≤ ·) (fun _ _ _ => True))
      {h : ℕ} (hh : 7 < h) (u : List (Fin 4)) (s : State) (hs : size s ≤ h)
      (bu : BoundedAt (h+1) s u) (ha : isAcyclic (walk s u)) : LowAcyclic h s := by
    induction n_eq : u.length using Nat.strong_induction_on generalizing u s with
    | h n ih =>
      cases u with
      | nil => exact ⟨[],fun t _ => by simpa [walk] using hs,ha⟩
      | cons k rest =>
        let p := step s k
        have bp : BoundedAt (h+1) p rest := bounded_tail bu
        have hap : isAcyclic (walk p rest) := ha
        by_cases hp : size p ≤ h
        · obtain ⟨v,vb,va⟩ := ih rest.length (by simp at n_eq; omega) rest p hp bp hap rfl
          exact ⟨k::v,bounded_prepend hs vb,va⟩
        · by_cases existsLow : ∃ t ≤ rest.length, size (walk p (rest.take t)) ≤ h
          · obtain ⟨pre,tail,split,ret,preHigh,hasPre,bTail⟩ := first_return (by omega) bp existsLow
            cases pre with
            | nil => exact (hasPre rfl).elim
            | cons l pre =>
              have htailA : isAcyclic (walk (walk p (l::pre)) tail) := by
                rwa [split,walk_append] at hap
              have segHigh (j : ℕ) (hjn : j < (k::l::pre).length) (hjp : 0 < j) :
                  size (walk s ((k::l::pre).take j)) = h+1 := by
                obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
                have hj' : t < (l::pre).length := by simp only [List.length_cons] at hjn ⊢; omega
                simpa only [List.take_succ_cons,walk_cons] using preHigh t hj'
              by_cases same : k=l
              · subst l
                have bd : BoundedAt (h+1) s (pre++tail) := by
                  intro t ht
                  have hstep := bu (t+2) (by simp [split] at ht ⊢; omega)
                  simpa only [split,List.cons_append,List.take_succ_cons,walk_cons,step_involutive] using hstep
                have ac : isAcyclic (walk s (pre++tail)) := by
                  simpa only [split,List.cons_append,walk_cons,step_involutive] using ha
                apply ih (pre++tail).length _ _ _ hs bd ac rfl
                simp [split] at n_eq ⊢
                omega
              · by_cases alternate : (ofState s k l).natAbs = 0 ∧ size (step s l) ≤ h
                · have eq := commute_if_nonedge s k l (by have hn := alternate.1; omega)
                  have orig : BoundedAt (h+1) s (k::l::(pre++tail)) := by
                    simpa only [split,List.cons_append] using bu
                  have ⟨swBound,swEq⟩ := swap_first_two eq orig (by have hh := alternate.2; omega)
                  have swA : isAcyclic (walk (step s l) (k::(pre++tail))) := by
                    rw [swEq]
                    simpa only [split,List.cons_append] using ha
                  have swShort : (k::(pre++tail)).length < n := by simp [split] at n_eq ⊢; omega
                  obtain ⟨v,vb,va⟩ := ih _ swShort _ _ alternate.2 swBound swA rfl
                  exact ⟨l::v,bounded_prepend hs vb,va⟩
                · have input : ReturnData h s (k::l::pre) tail := ⟨hs,ret,segHigh,bTail,htailA⟩
                  have replacement : ReplaceExcursion h s (walk s (k::l::pre)) := by
                    by_cases mult0 : (ofState s k l).natAbs = 0
                    · have highSwap : h < size (step s l) := lt_of_not_ge (fun le => alternate ⟨mult0,le⟩)
                      exact zero h hh s k l pre tail same mult0 highSwap input
                    by_cases mult1 : (ofState s k l).natAbs = 1
                    · exact one h hh s k l pre tail same mult1 trivial input
                    · exact large h hh s k l pre tail same (by omega) trivial input
                  rcases replacement with solved | ⟨v,vb,eqv⟩
                  · exact solved
                  · have tailshort : tail.length < n := by simp [split] at n_eq; omega
                    obtain ⟨w,wb,wa⟩ := transport_low eqv
                      (ih tail.length tailshort tail (walk p (l::pre)) ret bTail htailA rfl)
                    exact ⟨v++w,low_route_append vb wb,by simpa only [walk_append] using wa⟩
          · have terminalHigh (j : ℕ) (hjn : j ≤ (k::rest).length) (hjp : 0 < j) :
                size (walk s ((k::rest).take j)) = h+1 := by
              obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
              have ht : t ≤ rest.length := by simpa using hjn
              have hlarge : h < size (walk p (rest.take t)) :=
                lt_of_not_ge (fun hsmall => existsLow ⟨t,ht,hsmall⟩)
              have hsmall := bp t ht
              simpa only [List.take_succ_cons,walk_cons] using
                (show size (walk p (rest.take t)) = h+1 from by omega)
            have h3 : 3 ≤ (k::rest).length := by
              by_contra! short
              have hdag := (isAcyclic_spec _).1 ha
              have desc := short_acyclic_terminal s (k::rest) (by omega) hdag
              have highEnd := terminalHigh (k::rest).length le_rfl (by simp)
              simp only [List.take_length] at highEnd
              omega
            have noAffine : ¬ AffineFamily (h+1) (walk s (k::rest)) := by
              intro hm
              have init := backward_affine (by omega : 3 ≤ h+1) (k::rest) s bu hm
              have hsize := AffineFamily_size (by omega : 3 ≤ h+1) init
              omega
            exact terminal h hh s (k::rest) hs h3 terminalHigh ha noAffine
  have terminal := state_terminal terminalMatrix
  have zero : Returning (· = 0) (fun h s l => h < size (step s l)) := by
    simpa only [size_spec,matrix_step] using
      state_returning (· = 0) (fun h B l => h < height (mutate B l)) zeroMatrix
  have one := state_returning (· = 1) (fun _ _ _ => True)
    (fun h hh B k l u w hs kne m _ => oneMatrix h hh B k l u w hs kne m)
  have large := state_returning (2 ≤ ·) (fun _ _ _ => True)
    (fun h hh B k l u w hs kne m _ => largeMatrix h hh B k l u w hs kne m)
  intro h hh B hs hlow k hk
  rintro ⟨u, _, ua, ub⟩
  let s := toState B
  have sB : ofState s = B := state_roundtrip B hs
  have hlow' : size s ≤ h := by rwa [size_spec,sB]
  have hu : BoundedAt (h+1) (step s k) u := by
    intro t ht
    simpa only [size_spec,matrix_walk,matrix_step,sB] using ub t ht
  have hau : isAcyclic (walk s (k::u)) := by
    apply (isAcyclic_spec _).2
    simpa only [matrix_walk,walk_cons,matrix_step,sB] using ua
  obtain ⟨v,vb,va⟩ := low_path_of_upper terminal zero one large hh (k::u) s hlow'
    (bounded_prepend (hlow'.trans (by omega)) hu) hau
  have bv (t : ℕ) (ht : t ≤ v.length) : height (runMutations B (v.take t)) ≤ h := by
    simpa only [size_spec,matrix_walk,sB] using vb t ht
  obtain ⟨w,wl,weq,wb⟩ := OMA.R_arxiv_2610_36179_R1.short_word B hs h v bv
  refine ⟨w,wl,?_,wb⟩
  rw [weq,←sB,←matrix_walk]
  exact (isAcyclic_spec _).1 va

end OMA.R_arxiv_2610_36179_R1_H2_R1
