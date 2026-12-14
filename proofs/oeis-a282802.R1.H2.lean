import OMAReductions.R_oeis_a282802_R1
import Mathlib

-- Step oeis-a282802.R1.H2: hypothesis H2 of reduction oeis-a282802.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open PowerSeries
open OMA.S_oeis_a282802


namespace OMA.AuxStep
open OMA.S_oeis_a282802

abbrev Grid := ℤ → ℤ → Bool

def rule (c l r d u : Bool) :=
  Nat.testBit 507 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

lemma calcStep (s : Grid) (x y : ℤ) :
    step s x y = rule (s x y) (s (x-1) y) (s (x+1) y) (s x (y-1)) (s x (y+1)) := rfl

lemma uniformRule : ∀ c : Bool, rule c c c c c = !c := by decide

lemma outside (n : ℕ) (x y : ℤ) (h : n < max x (-x) + max y (-y)) :
    state n x y = decide (n % 2 = 1) := by
  induction n generalizing x y with
  | zero =>
    simp only [state]
    have hn : ¬ (x = 0 ∧ y = 0) := by omega
    simp [hn]
  | succ n ih =>
    rw [state, calcStep, ih _ _ (by omega), ih (x-1) y (by omega),
      ih (x+1) y (by omega), ih x (y-1) (by omega), ih x (y+1) (by omega), uniformRule]
    by_cases hn : n % 2 = 1
    · simp [hn, show (n+1)%2 ≠ 1 by omega]
    · simp [hn, show (n+1)%2 = 1 by omega]

structure Good (s : Grid) : Prop where
  cross : ∀ x y, (x+y)%2 = 0 → s x y = false →
    s (x-1) y = false ∧ s (x+1) y = false ∧ s x (y-1) = false ∧ s x (y+1) = false

  diag : ∀ x y, (x+y)%2 = 1 → s x y = false →
    s (x-1) (y-1) = true ∨ s (x-1) (y+1) = true ∨
    s (x+1) (y-1) = true ∨ s (x+1) (y+1) = true

variable {s : Grid}

lemma mixed (g : Good s) (x y : ℤ) (h : (x+y)%2 = 1) :
    step s x y = !s x y := by
  cases e : s x y with
  | false =>
    rw [calcStep, e]
    have a := g.cross (x-1) y (by omega)
    have b := g.cross (x+1) y (by omega)
    have c := g.cross x (y-1) (by omega)
    have d := g.cross x (y+1) (by omega)
    have q := g.diag x y h e
    apply (by decide : ∀ a b c d : Bool,
      (a = true ∨ b = true) → (c = true ∨ d = true) →
      rule false a b c d = true) <;> grind
  | true =>
    have a := g.cross (x-1) y (by omega)
    have b := g.cross (x+1) y (by omega)
    have c := g.cross x (y-1) (by omega)
    have d := g.cross x (y+1) (by omega)
    simp only [sub_add_cancel, add_sub_cancel_right, e, Bool.true_eq_false, false_and,
      and_false, imp_false, Bool.not_eq_false] at a b c d
    rw [calcStep, e, a, b, c, d]
    rfl

lemma center (g : Good s) (x y : ℤ) (h : (x+y)%2 = 0) :
    step s x y = false ↔ s (x-1) y = true ∧ s (x+1) y = true ∧
      s x (y-1) = true ∧ s x (y+1) = true := by
  rw [calcStep]
  cases e : s x y with
  | false =>
    obtain ⟨a,b,c,d⟩ := g.cross x y h e
    rw [a,b,c,d]
    decide
  | true =>
    exact (by decide : ∀ a b c d, rule true a b c d = false ↔
      a = true ∧ b = true ∧ c = true ∧ d = true) _ _ _ _

lemma keep (g : Good s) (x y : ℤ) (h : (x+y)%2 = 1) (e : s x y = false) :
    step (step s) x y = false := by
  have a := center g (x-1) y (by omega)
  have b := center g (x+1) y (by omega)
  have c := center g x (y-1) (by omega)
  have d := center g x (y+1) (by omega)
  simp only [sub_add_cancel, add_sub_cancel_right, e, Bool.false_eq_true, false_and,
    and_false, iff_false, Bool.not_eq_false] at a b c d
  rw [calcStep, mixed g x y h, e, a,b,c,d]
  rfl

lemma full (g : Good s) (x y : ℤ) (h : (x+y)%2 = 0) :
    step (step s) x y = false ↔
    s (x-1) y = false ∧ s (x+1) y = false ∧ s x (y-1) = false ∧ s x (y+1) = false := by
  rw [calcStep, mixed g (x-1) y (by omega), mixed g (x+1) y (by omega),
    mixed g x (y-1) (by omega), mixed g x (y+1) (by omega)]
  have t := center g x y h
  generalize step s x y = z, s (x-1) y = a, s (x+1) y = b,
    s x (y-1) = c, s x (y+1) = d at *
  revert t
  exact (by decide : ∀ z a b c d : Bool,
    (z = false ↔ a = true ∧ b = true ∧ c = true ∧ d = true) →
    (rule z (!a) (!b) (!c) (!d) = false ↔
      a = false ∧ b = false ∧ c = false ∧ d = false)) z a b c d

lemma born (g : Good s) (x y : ℤ) (h : (x+y)%2 = 1)
    (e : s x y = true) (f : step (step s) x y = false) :
    (s (x-1) (y-1) = true ∧ s (x-1) (y+1) = true ∧
     s (x+1) (y-1) = true ∧ s (x+1) (y+1) = true) ∧
    ¬ (s (x-1-1) y = true ∧ s (x+1+1) y = true ∧
       s x (y-1-1) = true ∧ s x (y+1+1) = true) := by
  rw [calcStep, mixed g x y h, e] at f
  have t := (by decide : ∀ a b c d : Bool, rule false a b c d = false →
    ((a = false ∧ b = false) ∨ (c = false ∧ d = false)) ∧
    ¬ (a = false ∧ b = false ∧ c = false ∧ d = false)) _ _ _ _ f
  rw [center g (x-1) y (by omega), center g (x+1) y (by omega),
    center g x (y-1) (by omega), center g x (y+1) (by omega)] at t
  simp only [sub_add_cancel, add_sub_cancel_right, e] at t
  grind (splits := 20)

lemma nextGood (g : Good s) : Good (step (step s)) := by
  constructor
  · intro x y h e
    obtain ⟨a,b,c,d⟩ := (full g x y h).mp e
    exact ⟨keep g _ _ (by omega) a, keep g _ _ (by omega) b,
      keep g _ _ (by omega) c, keep g _ _ (by omega) d⟩
  · intro x y h e
    by_contra! contra
    simp only [Bool.not_eq_true] at contra
    obtain ⟨a,b,c,d⟩ := contra
    have A := born g (x-1) (y-1) (by omega)
    have B := born g (x-1) (y+1) (by omega)
    have C := born g (x+1) (y-1) (by omega)
    have D := born g (x+1) (y+1) (by omega)
    simp only [sub_add_cancel, add_sub_cancel_right] at A B C D
    cases t : s x y with
    | false =>
      have q := g.diag x y h t
      grind
    | true =>
      obtain ⟨⟨i,j,k,l⟩,r⟩ := born g x y h t e
      exact r ⟨(A i a).1.2.1, (D l d).1.2.2.1, (C k c).1.1, (B j b).1.2.2.2⟩

lemma firstGood : Good (state 1) := by
  constructor
  · intro x y h e
    by_cases q : 1 < max x (-x) + max y (-y)
    · rw [outside 1 x y (by omega)] at e
      contradiction
    have hx : x = 0 := by omega
    have hy : y = 0 := by omega
    subst x y
    contradiction
  · intro x y h e
    by_cases q : 1 < max x (-x) + max y (-y)
    · rw [outside 1 x y (by omega)] at e
      contradiction
    by_cases a : x ≤ 0
    · by_cases b : y ≤ 0
      · exact Or.inl (outside 1 _ _ (by omega))
      · exact Or.inr (Or.inl (outside 1 _ _ (by omega)))
    · by_cases b : y ≤ 0
      · exact Or.inr (Or.inr (Or.inl (outside 1 _ _ (by omega))))
      · exact Or.inr (Or.inr (Or.inr (outside 1 _ _ (by omega))))

structure Pattern (n : ℕ) (s : Grid) : Prop where
  good : Good s
  axis : ∀ x : ℤ, -(n : ℤ) ≤ x → x < 0 → x%2 = 1 → s x 0 = false
  row : ∀ x : ℤ, x < 0 → x%2 = 0 → s x 1 = true
  right : s 1 0 = false
  down : s 0 (-1) = false
  up : s 0 1 = false

lemma advance (n : ℕ) (hn : n%2 = 1) (p : Pattern n (state n)) :
    Pattern (n+2) (state (n+2)) := by
  have g := p.good
  rw [state, state]
  refine ⟨nextGood g, ?_, ?_, keep g _ _ (by decide) p.right,
    keep g _ _ (by decide) p.down, keep g _ _ (by decide) p.up⟩
  · intro x lo hi odd
    by_cases b : -(n : ℤ) ≤ x
    · exact keep g _ _ (by omega) (p.axis x b hi odd)
    have r : step (state n) (x+1) 0 = true := by
      by_contra! q
      have z := (center g (x+1) 0 (by omega)).mp (by simpa using q)
      rw [p.axis (x+1+1) (by omega) (by omega) (by omega)] at z
      simp at z
    have o : ∀ i j : ℤ, (n : ℤ)+1 < max i (-i) + max j (-j) →
        step (state n) i j = false := by
      intro i j h
      rw [← state, outside _ _ _ (by omega)]
      simp [show (n+1)%2 ≠ 1 by omega]
    rw [calcStep, r, o x 0 (by omega), o (x-1) 0 (by omega),
      o x (0-1) (by omega), o x (0+1) (by omega)]
    rfl
  · intro x hi even
    by_cases b : x < -(n : ℤ)-1
    · change state (n+2) x 1 = true
      rw [outside _ _ _ (by omega)]
      simp [show (n+2)%2 = 1 by omega]
    by_contra! q
    have z := (born g x 1 (by omega) (p.row x hi even) (by simpa using q)).1.2.2.1
    exact Bool.false_ne_true ((p.axis (x+1) (by omega) (by omega) (by omega)).symm.trans z)

lemma pattern (k : ℕ) : Pattern (2*k+1) (state (2*k+1)) := by
  induction k with
  | zero =>
    change Pattern 1 (state 1)
    refine ⟨firstGood, ?_, ?_, rfl, rfl, rfl⟩
    · intro x a b _
      rw [show x = -1 by omega]
      rfl
    · intro x a _
      exact outside 1 _ _ (by omega)
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+1+2 by omega]
    exact advance _ (by omega) ih

lemma origin (k : ℕ) : state (2*k+1+2) 0 0 = false := by
  have p := pattern k
  rw [state, state]
  exact (full p.good 0 0 (by decide)).mpr
    ⟨p.axis _ (by omega) (by decide) (by decide), p.right, p.down, p.up⟩

def digit (i : ℕ) : ℕ := if i ≠ 0 ∧ i%2 = 0 then 2^i else 0

lemma reading (k : ℕ) (n : ℕ) (hn : n = 2*k+1+2) :
    a n = ∑ i ∈ Finset.range (n+1), digit i := by
  have p : Pattern n (state n) := by
    rw [show n = 2*(k+1)+1 by omega]
    exact pattern _
  unfold a
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl ?_
  intro i hi
  simp only [Finset.mem_range] at hi
  simp only [Nat.add_sub_cancel]
  rw [show n - (n-i) = i by omega, show ((n-i : ℕ) : ℤ) - n = -(i : ℤ) by omega]
  by_cases z : i = 0
  · subst i
    simp [hn, origin, digit]
  by_cases b : i%2 = 0
  · have e : state n (-(i : ℤ)) 0 = true := by
      by_contra! h
      have q := (p.good.cross (-(i : ℤ)) 0 (by omega) (by simpa using h)).2.2.2
      exact Ne.symm Bool.false_ne_true ((p.row _ (by omega) (by omega)).symm.trans q)
    simp [e, digit, z, b]
  · rw [p.axis _ (by omega) (by omega) (by omega)]
    simp [digit, b]

lemma total (k : ℕ) :
    3 * ((∑ i ∈ Finset.range (2*k+1+1), digit i : ℕ) : ℤ) =
    2 * (2^(2*k+1) - 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ _ (2*k+1+1)]
    rw [show digit (2*k+1+1+1) = 0 from if_neg (by omega),
      show digit (2*k+1+1) = 2^(2*k+1+1) from if_pos (by omega)]
    push_cast at ih ⊢
    rw [pow_succ _ (2*k+1+1), pow_succ _ (2*k+1)]
    linarith

end OMA.AuxStep

open OMA.AuxStep in
theorem OMA.solution : OMA.R_oeis_a282802_R1.H2 := by
  intro n hn odd
  obtain ⟨k,hk⟩ : ∃ k : ℕ, n = 2*k+1+2 := ⟨(n-3)/2, by omega⟩
  rw [reading k n hk, show n = 2*(k+1)+1 by omega]
  have h := total (k+1)
  omega
