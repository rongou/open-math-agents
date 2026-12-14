import OMAStatements.S_arxiv_2105_04137

/-!
Disproof of the dijoin conjecture of Bang-Jensen, da Silva and Havet (arXiv:2105.04137).

Counterexample of Alon, Powierski, Savery, Scott and Wilmer (Invertibility of digraphs and
tournaments, arXiv:2212.11969, Theorem 1.3 and its proof): `L` is the directed triangle and `R`
is the tournament on nine vertices `0, …, 8` (the paper's `1, …, 9`) obtained from the transitive
order by reversing the arcs between two different classes among `A = {0, 2}`, `B = {3, 5}`,
`C = {6, 8}`. Then `inv(L → R) ≤ 3` (invert `A ∪ B`, `A ∪ C`, `B ∪ C`, each with two vertices of
the triangle), `inv(L) ≥ 1` and `inv(R) ≥ 3`, so `inv(L → R) < inv(L) + inv(R)`.

The bound `inv(R) ≥ 3` is a finite check: after inverting at most two sets, the arc between two
vertices only depends on which of the sets contain them (a colour in `Bool × Bool`), and a
pruned search over the colourings, run by the kernel, finds a directed triangle in each case.
-/

open OMA.S_arxiv_2105_04137


/-- A digraph given by a Boolean adjacency function. -/
def q1 {V : Type} (b : V → V → Bool) : Digraph V where
  Adj u v := b u v = true

/-- Boolean form of an inversion: reverse the arcs between two vertices where `x` holds. -/
def q2 {V : Type} (b : V → V → Bool) (x : V → Bool) : V → V → Bool :=
  fun u v => if x u && x v then b v u else b u v

theorem q3 {V : Type} (b : V → V → Bool) (X : Set V) [DecidablePred (· ∈ X)] :
    invert (q1 b) X = q1 (q2 b (fun v => decide (v ∈ X))) := by
  ext u v
  simp only [invert, q1, q2]
  by_cases hu : u ∈ X <;> by_cases hv : v ∈ X <;> simp [hu, hv]

theorem q4 {V : Type} (b : V → V → Bool) (x : V → Bool) :
    invert (q1 b) {v | x v = true} = q1 (q2 b x) := by
  ext u v
  simp only [invert, q1, q2, Set.mem_setOf_eq]
  cases x u <;> cases x v <;> simp

theorem q5 {V : Type} (D : Digraph V) (f : V → ℕ)
    (h : ∀ u v, D.Adj u v → f u < f v) : IsAcyclic D := by
  intro v hv
  have key : ∀ a b, Relation.TransGen D.Adj a b → f a < f b := by
    intro a b hab
    induction hab with
    | single h1 => exact h _ _ h1
    | tail _ h2 ih => exact lt_trans ih (h _ _ h2)
  exact lt_irrefl _ (key v v hv)

theorem q6 {V : Type} (D : Digraph V) (a b c : V) (h1 : D.Adj a b)
    (h2 : D.Adj b c) (h3 : D.Adj c a) : ¬ IsAcyclic D := fun hD =>
  hD a (Relation.TransGen.tail (Relation.TransGen.tail (Relation.TransGen.single h1) h2) h3)

/-! The two oriented graphs. -/

/-- The directed triangle `0 → 1 → 2 → 0`. -/
def lB (i j : Fin 3) : Bool := decide (j = i + 1)

def L : Digraph (Fin 3) := q1 lB

/-- The classes `A = {0, 2}`, `B = {3, 5}`, `C = {6, 8}` (labelled 1, 2, 3); 0 for no class. -/
def q7 (i : Fin 9) : ℕ :=
  match i.val with
  | 0 => 1 | 2 => 1 | 3 => 2 | 5 => 2 | 6 => 3 | 8 => 3 | _ => 0

/-- The arc `i → j` of `R`: the order arc `i < j`, reversed when `i` and `j` lie in two
different classes. -/
def rB (i j : Fin 9) : Bool :=
  decide (i ≠ j) && (decide (i < j) != (decide (q7 i ≠ 0) && decide (q7 j ≠ 0) &&
    decide (q7 i ≠ q7 j)))

def R : Digraph (Fin 9) := q1 rB

theorem q8 : IsOriented L := by
  refine ⟨?_, ?_⟩ <;> simp only [L, q1] <;> decide

theorem q9 : IsOriented R := by
  refine ⟨?_, ?_⟩ <;> simp only [R, q1] <;> decide

/-! `inv(L) ≥ 1`. -/

theorem q10 : ¬ IsAcyclic L :=
  q6 L 0 1 2 (show lB 0 1 = true by decide) (show lB 1 2 = true by decide)
    (show lB 2 0 = true by decide)

theorem q11 : ∃ X : Fin 1 → Set (Fin 3), IsAcyclic ((List.ofFn X).foldl invert L) := by
  refine ⟨fun _ => {v | decide (v.val ≤ 1) = true}, ?_⟩
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil, L,
    q4]
  refine q5 _ (fun v => [2, 0, 1].getD v.val 0) ?_
  simp only [q1]
  decide

theorem q12 : 1 ≤ inv L := by
  refine le_csInf ⟨1, q11⟩ ?_
  rintro k ⟨X, hX⟩
  by_contra hk
  have h0 : k = 0 := by omega
  subst h0
  exact q10 (by simpa using hX)

/-! `inv(R) ≥ 3`: a kernel-checked search over the colourings of the vertices. -/

/-- Adjacency in `R` after inverting `{v | (col v).1}` and then `{v | (col v).2}`. -/
def q13 (col : Fin 9 → Bool × Bool) : Fin 9 → Fin 9 → Bool :=
  q2 (q2 rB (fun v => (col v).1)) (fun v => (col v).2)

theorem q14 (col col' : Fin 9 → Bool × Bool) (u v : Fin 9) (hu : col' u = col u)
    (hv : col' v = col v) : q13 col' u v = q13 col u v := by
  simp only [q13, q2, hu, hv]

/-- A directed triangle `k → a → b → k` under `col` whose vertices `a`, `b` are not in `ks`. -/
def q15 (col : Fin 9 → Bool × Bool) (k : Fin 9) (ks : List (Fin 9)) : Bool :=
  (List.finRange 9).any fun a => decide (a ∉ ks) && q13 col k a &&
    (List.finRange 9).any fun b => decide (b ∉ ks) && q13 col a b && q13 col b k

/-- Colour the vertices of `ks` in turn (all four colours each); every branch must close with a
directed triangle among the vertices coloured so far. -/
def q16 (col : Fin 9 → Bool × Bool) : List (Fin 9) → Bool
  | [] => false
  | k :: ks => [(false, false), (false, true), (true, false), (true, true)].all fun c =>
      q15 (Function.update col k c) k ks || q16 (Function.update col k c) ks

theorem q17 (ks : List (Fin 9)) : ∀ col : Fin 9 → Bool × Bool, q16 col ks = true →
    ∀ col' : Fin 9 → Bool × Bool, (∀ i, i ∉ ks → col' i = col i) →
      ∃ a b c, q13 col' a b = true ∧ q13 col' b c = true ∧ q13 col' c a = true := by
  induction ks with
  | nil => intro col h; simp [q16] at h
  | cons k ks ih =>
    intro col h col' hcol
    simp only [q16, List.all_eq_true] at h
    have hc := h (col' k) (by rcases col' k with ⟨_ | _, _ | _⟩ <;> simp)
    have hag : ∀ i, i ∉ ks → col' i = Function.update col k (col' k) i := by
      intro i hi
      by_cases hik : i = k
      · subst hik; simp
      · rw [Function.update_of_ne hik]
        exact hcol i (by simp [hik, hi])
    rcases Bool.or_eq_true_iff.mp hc with ht | hr
    · simp only [q15, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ht
      obtain ⟨a, -, ⟨⟨ha, hka⟩, b, -, ⟨hb, hab⟩, hbk⟩⟩ := ht
      have ek : col' k = Function.update col k (col' k) k := by simp
      refine ⟨k, a, b, ?_, ?_, ?_⟩
      · rw [q14 _ _ k a ek (hag a ha)]; exact hka
      · rw [q14 _ _ a b (hag a ha) (hag b hb)]; exact hab
      · rw [q14 _ _ b k (hag b hb) ek]; exact hbk
    · exact ih _ hr col' hag

theorem q18 : q16 (fun _ => (false, false)) (List.finRange 9) = true := by
  decide

theorem q19 (col : Fin 9 → Bool × Bool) :
    ∃ a b c, q13 col a b = true ∧ q13 col b c = true ∧ q13 col c a = true :=
  q17 _ _ q18 col (fun i hi => absurd (List.mem_finRange i) hi)

theorem q20 (col : Fin 9 → Bool × Bool) : ¬ IsAcyclic (q1 (q13 col)) := by
  obtain ⟨a, b, c, h1, h2, h3⟩ := q19 col
  exact q6 _ a b c h1 h2 h3

theorem q21 (k : ℕ) (hk : k < 3) (X : Fin k → Set (Fin 9)) :
    ¬ IsAcyclic ((List.ofFn X).foldl invert R) := by
  classical
  interval_cases k
  · have e : R = q1 (q13 (fun _ => (false, false))) := by
      simp only [R]; congr 1
    simpa [e] using q20 (fun _ => (false, false))
  · have e : (List.ofFn X).foldl invert R =
        q1 (q13 (fun v => (decide (v ∈ X 0), false))) := by
      simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil, R,
        q3]
      congr 1
    rw [e]; exact q20 _
  · have e : (List.ofFn X).foldl invert R =
        q1 (q13 (fun v => (decide (v ∈ X 0), decide (v ∈ X 1)))) := by
      simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil, R,
        q3]
      rfl
    rw [e]; exact q20 _

theorem q22 : ∃ X : Fin 3 → Set (Fin 9), IsAcyclic ((List.ofFn X).foldl invert R) := by
  refine ⟨![{v | decide (q7 v = 1 ∨ q7 v = 2) = true}, {v | decide (q7 v = 1 ∨ q7 v = 3) = true},
    {v | decide (q7 v = 2 ∨ q7 v = 3) = true}], ?_⟩
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil, R,
    Matrix.cons_val_zero, Matrix.cons_val_succ,
    q4]
  refine q5 _ (fun v => v.val) ?_
  simp only [q1]
  decide

theorem q23 : 3 ≤ inv R := by
  refine le_csInf ⟨3, q22⟩ ?_
  rintro k ⟨X, hX⟩
  by_contra hk
  exact q21 k (by omega) X hX

/-! `inv(L → R) ≤ 3`. -/

/-- Boolean adjacency of the dijoin `L → R`. -/
def dB : Fin 3 ⊕ Fin 9 → Fin 3 ⊕ Fin 9 → Bool
  | .inl a, .inl b => lB a b
  | .inr a, .inr b => rB a b
  | .inl _, .inr _ => true
  | .inr _, .inl _ => false

theorem q24 : dijoin L R = q1 dB := by
  ext x y
  cases x <;> cases y <;> simp [dijoin, q1, dB, L, R]

/-- The decycling family of the proof of Theorem 1.3 of arXiv:2212.11969: `A ∪ B`, `A ∪ C`,
`B ∪ C`, each together with the vertices `0` and `1` of the triangle. -/
def xd (s t : ℕ) : Fin 3 ⊕ Fin 9 → Bool
  | .inl a => decide (a.val ≤ 1)
  | .inr v => decide (q7 v = s ∨ q7 v = t)

/-- A rank strictly increasing along every arc after the three inversions. -/
def rd : Fin 3 ⊕ Fin 9 → ℕ
  | .inl a => [2, 0, 1].getD a.val 0
  | .inr v => v.val + 3

theorem q25 :
    ∃ X : Fin 3 → Set (Fin 3 ⊕ Fin 9), IsAcyclic ((List.ofFn X).foldl invert (dijoin L R)) := by
  refine ⟨![{v | xd 1 2 v = true}, {v | xd 1 3 v = true}, {v | xd 2 3 v = true}], ?_⟩
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil, q24,
    Matrix.cons_val_zero, Matrix.cons_val_succ,
    q4]
  refine q5 _ rd ?_
  simp only [q1]
  decide

theorem q26 : inv (dijoin L R) ≤ 3 :=
  Nat.sInf_le q25


theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2105_04137.main) := by
  intro h
  have e := h (Fin 3) (Fin 9) L R q8 q9
  have h1 := q12
  have h2 := q23
  have h3 := q26
  omega
