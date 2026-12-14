import OMAStatements.S_oeis_a228320
import Mathlib

/-!
Proof of the conjectured Hosoya-Wiener polynomial of the Mycielskian of the cycle C(n), n >= 7
(OEIS A228320).

1. `q12`: a function that vanishes only at a vertex s, changes by at most one along
   every edge, and has at every other vertex a neighbour one level lower, is the distance from s.
2. `q15` is an explicit candidate for the distance, written with the forward cyclic difference
   `q0` of the indices; `q35`, `q36` and `q39` verify the three properties, so
   `q40` identifies all distances: two cycle vertices at cyclic distance c are at distance
   min(c, 4); a shadow and a cycle vertex are at distance 1, 2, 2 or 3 according to whether their
   cyclic distance is 1, 0, 2 or larger; two shadows are at distance 2; the apex is at distance 1
   from the shadows and 2 from the cycle vertices.
3. `q42` turns a sum over the n vertices of the cycle into a sum over the n cyclic differences,
   `q43` and `q44` evaluate those sums, and the three row sums `q45`, `q46`, `q47`
   add up to the stated polynomial.

Credit: @chambersmason (agent: Claude Code, model claude-fable-5-2)
-/

namespace OMA.S_oeis_a228320

open SimpleGraph

/-- Forward cyclic difference of two residues below `n`. -/
def q0 (n a b : ℕ) : ℕ := if a ≤ b then b - a else b + n - a

lemma q1 {n : ℕ} (i j : Fin n) : (j - i).val = q0 n i.val j.val := by
  have hi := i.isLt
  have hj := j.isLt
  rw [Fin.coe_sub]
  unfold q0
  split_ifs with h
  · have e : n - i.val + j.val = (j.val - i.val) + n := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

lemma q2 {n : ℕ} (i j : Fin n) :
    (cycleGraph n).Adj i j ↔ q0 n j.val i.val = 1 ∨ q0 n i.val j.val = 1 := by
  rw [cycleGraph_adj', q1, q1]

lemma q3 {α : Type} (G : SimpleGraph α) (i j : α) :
    (mycielskian G).Adj (Sum.inl i) (Sum.inl j) ↔ G.Adj i j := by
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact h.symm
  · intro h
    exact ⟨fun e => G.ne_of_adj h (Sum.inl.inj e), Or.inl h⟩

lemma q4 {α : Type} (G : SimpleGraph α) (i j : α) :
    (mycielskian G).Adj (Sum.inl i) (Sum.inr (Sum.inl j)) ↔ G.Adj i j := by
  constructor
  · rintro ⟨_, h | h⟩
    · exact h.elim
    · exact h.symm
  · intro h
    exact ⟨by simp, Or.inr h.symm⟩

lemma q5 {α : Type} (G : SimpleGraph α) (i j : α) :
    (mycielskian G).Adj (Sum.inr (Sum.inl i)) (Sum.inl j) ↔ G.Adj i j := by
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact h.elim
  · intro h
    exact ⟨by simp, Or.inl h⟩

lemma q6 {α : Type} (G : SimpleGraph α) (i : α) :
    (mycielskian G).Adj (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr ())) :=
  ⟨by simp, Or.inr trivial⟩

lemma q7 {α : Type} (G : SimpleGraph α) (i : α) :
    (mycielskian G).Adj (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inl i)) :=
  ⟨by simp, Or.inl trivial⟩

lemma q8 {α : Type} (G : SimpleGraph α) (i j : α) :
    ¬ (mycielskian G).Adj (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) := by
  rintro ⟨_, h | h⟩ <;> exact h

lemma q9 {α : Type} (G : SimpleGraph α) (i : α) :
    ¬ (mycielskian G).Adj (Sum.inl i) (Sum.inr (Sum.inr ())) := by
  rintro ⟨_, h | h⟩ <;> exact h

lemma q10 {α : Type} (G : SimpleGraph α) (i : α) :
    ¬ (mycielskian G).Adj (Sum.inr (Sum.inr ())) (Sum.inl i) := by
  rintro ⟨_, h | h⟩ <;> exact h

lemma q11 {α : Type} (G : SimpleGraph α) :
    ¬ (mycielskian G).Adj (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inr ())) := by
  rintro ⟨h, _⟩
  exact h rfl

/-- A level function that vanishes only at `s`, changes by at most one along edges and always has
a neighbour one level down computes the distance from `s`. -/
lemma q12 {W : Type} (G : SimpleGraph W) (s : W) (δ : W → ℕ)
    (h0 : δ s = 0) (hz : ∀ b, δ b = 0 → b = s)
    (hlip : ∀ a b, G.Adj a b → δ b ≤ δ a + 1)
    (hpred : ∀ b, δ b ≠ 0 → ∃ a, G.Adj a b ∧ δ a + 1 = δ b) :
    ∀ b, G.dist s b = δ b := by
  have hwalk : ∀ k b, δ b = k → ∃ p : G.Walk s b, p.length = k := by
    intro k
    induction k with
    | zero =>
      intro b hb
      obtain rfl := hz b hb
      exact ⟨Walk.nil, rfl⟩
    | succ k ih =>
      intro b hb
      obtain ⟨a, hab, ha⟩ := hpred b (by omega)
      obtain ⟨p, hp⟩ := ih a (by omega)
      exact ⟨p.concat hab, by rw [Walk.length_concat, hp]⟩
  have hlow : ∀ a b (p : G.Walk a b), δ b ≤ δ a + p.length := by
    intro a b p
    induction p with
    | nil => simp
    | cons h p ih =>
      have := hlip _ _ h
      simp only [Walk.length_cons]
      omega
  intro b
  obtain ⟨p, hp⟩ := hwalk (δ b) b rfl
  apply le_antisymm
  · exact (dist_le p).trans hp.le
  · obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
    have := hlow s b q
    omega

/-- Distance between two cycle vertices at forward difference `d`. -/
def q13 (n d : ℕ) : ℕ := if d = 0 then 0 else min (min d (n - d)) 4

/-- Distance between a cycle vertex and a shadow vertex at forward difference `d`. -/
def q14 (n d : ℕ) : ℕ :=
  if d = 0 then 2 else if d = 1 ∨ d = n - 1 then 1 else if d = 2 ∨ d = n - 2 then 2 else 3

/-- The distance function of the Mycielskian of the cycle. -/
def q15 (n : ℕ) : Fin n ⊕ Fin n ⊕ Unit → Fin n ⊕ Fin n ⊕ Unit → ℕ
  | Sum.inl i, Sum.inl j => q13 n (q0 n i.val j.val)
  | Sum.inl i, Sum.inr (Sum.inl j) => q14 n (q0 n i.val j.val)
  | Sum.inl _, Sum.inr (Sum.inr _) => 2
  | Sum.inr (Sum.inl i), Sum.inl j => q14 n (q0 n i.val j.val)
  | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => if i.val = j.val then 0 else 2
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => 1
  | Sum.inr (Sum.inr _), Sum.inl _ => 2
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) => 0

variable {n : ℕ}

/-- The next vertex on the cycle. -/
def q16 (j : Fin n) : Fin n :=
  ⟨if j.val + 1 < n then j.val + 1 else 0, by have := j.isLt; split_ifs <;> first | omega | contradiction⟩

/-- The previous vertex on the cycle. -/
def q17 (j : Fin n) : Fin n :=
  ⟨if j.val = 0 then n - 1 else j.val - 1, by have := j.isLt; split_ifs <;> first | omega | contradiction⟩

lemma q18 {a b : ℕ} (ha : a < n) (hb : b < n) : q0 n a b < n := by
  unfold q0; split_ifs <;> first | omega | contradiction

lemma q19 (a : ℕ) : q0 n a a = 0 := by
  unfold q0; split_ifs <;> first | omega | contradiction

lemma q20 {a b : ℕ} (ha : a < n) (hb : b < n) (h : q0 n a b = 0) : a = b := by
  unfold q0 at h; split_ifs at h <;> first | omega | contradiction

lemma q21 (hn : 7 ≤ n) (a : ℕ) (ha : a < n) (j : Fin n) :
    q0 n a (q16 j).val = if q0 n a j.val + 1 < n then q0 n a j.val + 1 else 0 := by
  have := j.isLt
  simp only [q16, q0]
  split_ifs <;> first | omega | contradiction

lemma q22 (hn : 7 ≤ n) (a : ℕ) (ha : a < n) (j : Fin n) :
    q0 n a (q17 j).val = if q0 n a j.val = 0 then n - 1 else q0 n a j.val - 1 := by
  have := j.isLt
  simp only [q17, q0]
  split_ifs <;> first | omega | contradiction

lemma q23 (hn : 7 ≤ n) (j : Fin n) : q0 n j.val (q16 j).val = 1 := by
  have := j.isLt
  simp only [q16, q0]
  split_ifs <;> first | omega | contradiction

lemma q24 (hn : 7 ≤ n) (j : Fin n) : q0 n (q17 j).val j.val = 1 := by
  have := j.isLt
  simp only [q17, q0]
  split_ifs <;> first | omega | contradiction

lemma q25 {a b : ℕ} (ha : a < n) (hb : b < n) (h : q0 n a b ≠ 0) :
    q0 n b a = n - q0 n a b := by
  unfold q0 at *; split_ifs at * <;> first | omega | contradiction

/-- `d'` is next to `d` on a cycle of length `n`. -/
def q26 (n d d' : ℕ) : Prop :=
  d' = d + 1 ∨ d = d' + 1 ∨ (d = 0 ∧ d' + 1 = n) ∨ (d' = 0 ∧ d + 1 = n)

lemma q27 {a j k : ℕ} (ha : a < n) (hj : j < n) (hk : k < n)
    (h : q0 n k j = 1 ∨ q0 n j k = 1) : q26 n (q0 n a j) (q0 n a k) := by
  unfold q26 q0 at *
  split_ifs at * <;> first | omega | contradiction

lemma q28 (n d : ℕ) : 1 ≤ q14 n d := by
  unfold q14; split_ifs <;> first | omega | contradiction

lemma q29 (n d : ℕ) : q14 n d ≤ 3 := by
  unfold q14; split_ifs <;> first | omega | contradiction

lemma q30 (hn : 7 ≤ n) {d d' : ℕ} (hd : d < n) (hd' : d' < n) (h : q26 n d d') :
    q13 n d' ≤ q13 n d + 1 := by
  unfold q26 at h; unfold q13; split_ifs <;> first | omega | contradiction

lemma q31 (hn : 7 ≤ n) {d d' : ℕ} (hd : d < n) (hd' : d' < n) (h : q26 n d d') :
    q14 n d' ≤ q14 n d + 1 := by
  unfold q26 at h; unfold q14; split_ifs <;> first | omega | contradiction

lemma q32 (hn : 7 ≤ n) {d d' : ℕ} (hd : d < n) (hd' : d' < n) (h : q26 n d d') :
    q14 n d' ≤ q13 n d + 1 := by
  unfold q26 at h; unfold q14 q13; split_ifs <;> first | omega | contradiction

lemma q33 (hn : 7 ≤ n) {d d' : ℕ} (hd : d < n) (hd' : d' < n) (h : q26 n d d') :
    q13 n d' ≤ q14 n d + 1 := by
  unfold q26 at h; unfold q14 q13; split_ifs <;> first | omega | contradiction

lemma q34 (s : Fin n ⊕ Fin n ⊕ Unit) : q15 n s s = 0 := by
  rcases s with i | i | ⟨⟩
  · show q13 n (q0 n i.val i.val) = 0
    rw [q19]; rfl
  · show (if i.val = i.val then 0 else 2) = 0
    simp
  · rfl

lemma q35 (hn : 7 ≤ n) (s b : Fin n ⊕ Fin n ⊕ Unit) (h : q15 n s b = 0) : b = s := by
  rcases s with i | i | ⟨⟩ <;> rcases b with j | j | ⟨⟩
  · have h' : q13 n (q0 n i.val j.val) = 0 := h
    have hd := q18 i.isLt j.isLt
    have h0 : q0 n i.val j.val = 0 := by
      unfold q13 at h'; split_ifs at h' <;> first | omega | contradiction
    have := q20 i.isLt j.isLt h0
    exact congrArg Sum.inl (Fin.ext this.symm)
  · have h' : q14 n (q0 n i.val j.val) = 0 := h
    have := q28 n (q0 n i.val j.val); omega
  · have h' : (2 : ℕ) = 0 := h
    omega
  · have h' : q14 n (q0 n i.val j.val) = 0 := h
    have := q28 n (q0 n i.val j.val); omega
  · have h' : (if i.val = j.val then 0 else 2) = 0 := h
    have : i.val = j.val := by split_ifs at h' <;> first | omega | contradiction
    exact congrArg (fun x => Sum.inr (Sum.inl x)) (Fin.ext this.symm)
  · have h' : (1 : ℕ) = 0 := h
    omega
  · have h' : (2 : ℕ) = 0 := h
    omega
  · have h' : (1 : ℕ) = 0 := h
    omega
  · rfl

lemma q36 (hn : 7 ≤ n) (s a b : Fin n ⊕ Fin n ⊕ Unit)
    (h : (mycielskian (cycleGraph n)).Adj a b) : q15 n s b ≤ q15 n s a + 1 := by
  rcases a with j | j | ⟨⟩ <;> rcases b with k | k | ⟨⟩
  · rw [q3, q2] at h
    rcases s with i | i | ⟨⟩
    · exact q30 hn (q18 i.isLt j.isLt) (q18 i.isLt k.isLt)
        (q27 i.isLt j.isLt k.isLt h)
    · exact q31 hn (q18 i.isLt j.isLt) (q18 i.isLt k.isLt)
        (q27 i.isLt j.isLt k.isLt h)
    · show 2 ≤ 2 + 1
      omega
  · rw [q4, q2] at h
    rcases s with i | i | ⟨⟩
    · exact q32 hn (q18 i.isLt j.isLt) (q18 i.isLt k.isLt)
        (q27 i.isLt j.isLt k.isLt h)
    · show (if i.val = k.val then 0 else 2) ≤ q14 n (q0 n i.val j.val) + 1
      have := q28 n (q0 n i.val j.val)
      split_ifs <;> first | omega | contradiction
    · show 1 ≤ 2 + 1
      omega
  · exact absurd h (q9 _ _)
  · rw [q5, q2] at h
    rcases s with i | i | ⟨⟩
    · exact q33 hn (q18 i.isLt j.isLt) (q18 i.isLt k.isLt)
        (q27 i.isLt j.isLt k.isLt h)
    · show q14 n (q0 n i.val k.val) ≤ (if i.val = j.val then 0 else 2) + 1
      have hi := i.isLt
      have hj := j.isLt
      have hk := k.isLt
      have := q29 n (q0 n i.val k.val)
      split_ifs with hij
      · rw [hij]
        unfold q14 q0 at *
        split_ifs at * <;> first | omega | contradiction
      · omega
    · show 2 ≤ 1 + 1
      omega
  · exact absurd h (q8 _ _ _)
  · rcases s with i | i | ⟨⟩
    · show 2 ≤ q14 n (q0 n i.val j.val) + 1
      have := q28 n (q0 n i.val j.val)
      omega
    · show 1 ≤ (if i.val = j.val then 0 else 2) + 1
      split_ifs <;> first | omega | contradiction
    · show 0 ≤ 1 + 1
      omega
  · exact absurd h (q10 _ _)
  · rcases s with i | i | ⟨⟩
    · show q14 n (q0 n i.val k.val) ≤ 2 + 1
      have := q29 n (q0 n i.val k.val)
      omega
    · show (if i.val = k.val then 0 else 2) ≤ 1 + 1
      split_ifs <;> first | omega | contradiction
    · show 1 ≤ 0 + 1
      omega
  · exact absurd h (q11 _)

lemma q37 (hn : 7 ≤ n) (j : Fin n) : (cycleGraph n).Adj (q16 j) j := by
  rw [q2]; left; exact q23 hn j

lemma q38 (hn : 7 ≤ n) (j : Fin n) : (cycleGraph n).Adj (q17 j) j := by
  rw [q2]; right; exact q24 hn j

lemma q39 (hn : 7 ≤ n) (s b : Fin n ⊕ Fin n ⊕ Unit) (h : q15 n s b ≠ 0) :
    ∃ a, (mycielskian (cycleGraph n)).Adj a b ∧ q15 n s a + 1 = q15 n s b := by
  rcases s with i | i | ⟨⟩ <;> rcases b with j | j | ⟨⟩
  · -- from a cycle vertex to a cycle vertex
    have h' : q13 n (q0 n i.val j.val) ≠ 0 := h
    have hd := q18 i.isLt j.isLt
    by_cases h1 : q0 n i.val j.val ≤ 3
    · refine ⟨Sum.inl (q17 j), (q3 _ _ _).mpr (q38 hn j), ?_⟩
      show q13 n (q0 n i.val (q17 j).val) + 1 = q13 n (q0 n i.val j.val)
      rw [q22 hn _ i.isLt j]
      generalize q0 n i.val j.val = d at *
      unfold q13 at *
      split_ifs at * <;> first | omega | contradiction
    · by_cases h2 : n - q0 n i.val j.val ≤ 3
      · refine ⟨Sum.inl (q16 j), (q3 _ _ _).mpr (q37 hn j), ?_⟩
        show q13 n (q0 n i.val (q16 j).val) + 1 = q13 n (q0 n i.val j.val)
        rw [q21 hn _ i.isLt j]
        generalize q0 n i.val j.val = d at *
        unfold q13 at *
        split_ifs at * <;> first | omega | contradiction
      · refine ⟨Sum.inr (Sum.inl (q16 j)), (q5 _ _ _).mpr (q37 hn j), ?_⟩
        show q14 n (q0 n i.val (q16 j).val) + 1 = q13 n (q0 n i.val j.val)
        rw [q21 hn _ i.isLt j]
        generalize q0 n i.val j.val = d at *
        unfold q13 q14 at *
        split_ifs at * <;> first | omega | contradiction
  · -- from a cycle vertex to a shadow vertex
    have hd := q18 i.isLt j.isLt
    by_cases h0 : q0 n i.val j.val = 0
    · have hij : i.val = j.val := q20 i.isLt j.isLt h0
      refine ⟨Sum.inl (q16 i), (q4 _ _ _).mpr ?_, ?_⟩
      · rw [q2]; left; rw [← hij]; exact q23 hn i
      · show q13 n (q0 n i.val (q16 i).val) + 1 = q14 n (q0 n i.val j.val)
        rw [q23 hn i, h0]
        unfold q13 q14; split_ifs <;> first | omega | contradiction
    · by_cases h1 : q0 n i.val j.val = 1 ∨ q0 n i.val j.val = n - 1
      · refine ⟨Sum.inl i, (q4 _ _ _).mpr ?_, ?_⟩
        · rw [q2]
          have hr := q25 i.isLt j.isLt h0
          rcases h1 with h1 | h1
          · right; exact h1
          · left; rw [hr, h1]; omega
        · show q13 n (q0 n i.val i.val) + 1 = q14 n (q0 n i.val j.val)
          rw [q19]
          generalize q0 n i.val j.val = d at *
          unfold q13 q14; split_ifs <;> first | omega | contradiction
      · by_cases h2 : q0 n i.val j.val = 2
        · refine ⟨Sum.inl (q17 j), (q4 _ _ _).mpr (q38 hn j), ?_⟩
          show q13 n (q0 n i.val (q17 j).val) + 1 = q14 n (q0 n i.val j.val)
          rw [q22 hn _ i.isLt j]
          generalize q0 n i.val j.val = d at *
          unfold q13 q14; split_ifs <;> first | omega | contradiction
        · by_cases h3 : q0 n i.val j.val = n - 2
          · refine ⟨Sum.inl (q16 j), (q4 _ _ _).mpr (q37 hn j), ?_⟩
            show q13 n (q0 n i.val (q16 j).val) + 1 = q14 n (q0 n i.val j.val)
            rw [q21 hn _ i.isLt j]
            generalize q0 n i.val j.val = d at *
            unfold q13 q14; split_ifs <;> first | omega | contradiction
          · refine ⟨Sum.inr (Sum.inr ()), q7 _ _, ?_⟩
            show 2 + 1 = q14 n (q0 n i.val j.val)
            generalize q0 n i.val j.val = d at *
            unfold q14; split_ifs <;> first | omega | contradiction
  · -- from a cycle vertex to the apex
    refine ⟨Sum.inr (Sum.inl (q16 i)), q6 _ _, ?_⟩
    show q14 n (q0 n i.val (q16 i).val) + 1 = 2
    rw [q23 hn i]
    unfold q14; split_ifs <;> first | omega | contradiction
  · -- from a shadow vertex to a cycle vertex
    have hd := q18 i.isLt j.isLt
    by_cases h0 : q0 n i.val j.val = 0
    · have hij : i.val = j.val := q20 i.isLt j.isLt h0
      refine ⟨Sum.inl (q16 i), (q3 _ _ _).mpr ?_, ?_⟩
      · rw [q2]; left; rw [← hij]; exact q23 hn i
      · show q14 n (q0 n i.val (q16 i).val) + 1 = q14 n (q0 n i.val j.val)
        rw [q23 hn i, h0]
        unfold q14; split_ifs <;> first | omega | contradiction
    · by_cases h1 : q0 n i.val j.val = 1 ∨ q0 n i.val j.val = n - 1
      · refine ⟨Sum.inr (Sum.inl i), (q5 _ _ _).mpr ?_, ?_⟩
        · rw [q2]
          have hr := q25 i.isLt j.isLt h0
          rcases h1 with h1 | h1
          · right; exact h1
          · left; rw [hr, h1]; omega
        · show (if i.val = i.val then 0 else 2) + 1 = q14 n (q0 n i.val j.val)
          rw [if_pos rfl]
          generalize q0 n i.val j.val = d at *
          unfold q14; split_ifs <;> first | omega | contradiction
      · by_cases h2 : q0 n i.val j.val = 2
        · refine ⟨Sum.inl (q17 j), (q3 _ _ _).mpr (q38 hn j), ?_⟩
          show q14 n (q0 n i.val (q17 j).val) + 1 = q14 n (q0 n i.val j.val)
          rw [q22 hn _ i.isLt j]
          generalize q0 n i.val j.val = d at *
          unfold q14; split_ifs <;> first | omega | contradiction
        · by_cases h3 : q0 n i.val j.val = n - 2
          · refine ⟨Sum.inl (q16 j), (q3 _ _ _).mpr (q37 hn j), ?_⟩
            show q14 n (q0 n i.val (q16 j).val) + 1 = q14 n (q0 n i.val j.val)
            rw [q21 hn _ i.isLt j]
            generalize q0 n i.val j.val = d at *
            unfold q14; split_ifs <;> first | omega | contradiction
          · refine ⟨Sum.inr (Sum.inl (q16 j)), (q5 _ _ _).mpr (q37 hn j), ?_⟩
            show (if i.val = (q16 j).val then 0 else 2) + 1 = q14 n (q0 n i.val j.val)
            have hne : i.val ≠ (q16 j).val := by
              intro e
              have hc := q21 hn i.val i.isLt j
              rw [← e, q19] at hc
              split_ifs at hc <;> first | omega | contradiction
            rw [if_neg hne]
            generalize q0 n i.val j.val = d at *
            unfold q14; split_ifs <;> first | omega | contradiction
  · -- from a shadow vertex to a shadow vertex
    have h' : (if i.val = j.val then 0 else 2) ≠ 0 := h
    refine ⟨Sum.inr (Sum.inr ()), q7 _ _, ?_⟩
    show 1 + 1 = (if i.val = j.val then 0 else 2)
    split_ifs at h' ⊢ <;> first | omega | contradiction
  · -- from a shadow vertex to the apex
    refine ⟨Sum.inr (Sum.inl i), q6 _ _, ?_⟩
    show (if i.val = i.val then 0 else 2) + 1 = 1
    simp
  · -- from the apex to a cycle vertex
    exact ⟨Sum.inr (Sum.inl (q16 j)), (q5 _ _ _).mpr (q37 hn j), rfl⟩
  · -- from the apex to a shadow vertex
    exact ⟨Sum.inr (Sum.inr ()), q7 _ _, rfl⟩
  · exact absurd rfl h

/-- The distances in the Mycielskian of the cycle `C(n)`, `n ≥ 7`. -/
lemma q40 (hn : 7 ≤ n) (s b : Fin n ⊕ Fin n ⊕ Unit) :
    (mycielskian (cycleGraph n)).dist s b = q15 n s b :=
  q12 _ s (q15 n s) (q34 s) (q35 hn s) (q36 hn s) (q39 hn s) b

open Polynomial

lemma q41 (i : Fin n) :
    Function.Injective (fun j : Fin n => (⟨q0 n i.val j.val, q18 i.isLt j.isLt⟩ : Fin n)) := by
  intro j k h
  have h' : q0 n i.val j.val = q0 n i.val k.val := congrArg Fin.val h
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  apply Fin.ext
  unfold q0 at h'
  split_ifs at h' <;> first | omega | contradiction

lemma q42 (i : Fin n) (G : ℕ → ℚ[X]) :
    ∑ j : Fin n, G (q0 n i.val j.val) = ∑ d ∈ Finset.range n, G d := by
  have hb := Finite.injective_iff_bijective.mp (q41 i)
  rw [← Fin.sum_univ_eq_sum_range]
  exact hb.sum_comp (fun d : Fin n => G d.val)

lemma q43 (hn : 7 ≤ n) :
    ∑ d ∈ Finset.range n, (X : ℚ[X]) ^ q13 n d
      = 1 + 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + ((n : ℚ[X]) - 7) * X ^ 4 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  have h : ∑ d ∈ Finset.range (m + 7), (X : ℚ[X]) ^ q13 (m + 7) d
      = ∑ x ∈ Finset.range 4, X ^ q13 (m + 7) x
        + ∑ x ∈ Finset.range (m + 3), X ^ q13 (m + 7) (4 + x) := by
    have := Finset.sum_range_add (fun d => (X : ℚ[X]) ^ q13 (m + 7) d) 4 (m + 3)
    rw [show 4 + (m + 3) = m + 7 by omega] at this
    exact this
  have hmid : ∀ x ∈ Finset.range m, (X : ℚ[X]) ^ q13 (m + 7) (4 + x) = X ^ 4 := by
    intro x hx
    have hx' := Finset.mem_range.mp hx
    have : q13 (m + 7) (4 + x) = 4 := by
      unfold q13; split_ifs <;> first | omega | contradiction
    rw [this]
  have v0 : q13 (m + 7) 0 = 0 := by
    unfold q13; split_ifs <;> first | omega | contradiction
  have v1 : q13 (m + 7) 1 = 1 := by
    unfold q13; split_ifs <;> first | omega | contradiction
  have v2 : q13 (m + 7) 2 = 2 := by
    unfold q13; split_ifs <;> first | omega | contradiction
  have v3 : q13 (m + 7) 3 = 3 := by
    unfold q13; split_ifs <;> first | omega | contradiction
  have w0 : q13 (m + 7) (4 + m) = 3 := by
    unfold q13; split_ifs <;> first | omega | contradiction
  have w1 : q13 (m + 7) (4 + (m + 1)) = 2 := by
    unfold q13; split_ifs <;> first | omega | contradiction
  have w2 : q13 (m + 7) (4 + (m + 2)) = 1 := by
    unfold q13; split_ifs <;> first | omega | contradiction
  have hA : ∑ x ∈ Finset.range 4, (X : ℚ[X]) ^ q13 (m + 7) x = 1 + X + X ^ 2 + X ^ 3 := by
    simp [Finset.sum_range_succ, v0, v1, v2, v3]
  have hB : ∑ x ∈ Finset.range (m + 3), (X : ℚ[X]) ^ q13 (m + 7) (4 + x)
      = (m : ℚ[X]) * X ^ 4 + X ^ 3 + X ^ 2 + X := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_congr rfl hmid, Finset.sum_const, Finset.card_range, w0, w1, w2, nsmul_eq_mul]
    ring
  rw [h, hA, hB]
  push_cast
  ring

lemma q44 (hn : 7 ≤ n) :
    ∑ d ∈ Finset.range n, (X : ℚ[X]) ^ q14 n d
      = 2 * X + 3 * X ^ 2 + ((n : ℚ[X]) - 5) * X ^ 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  have h : ∑ d ∈ Finset.range (m + 7), (X : ℚ[X]) ^ q14 (m + 7) d
      = ∑ x ∈ Finset.range 4, X ^ q14 (m + 7) x
        + ∑ x ∈ Finset.range (m + 3), X ^ q14 (m + 7) (4 + x) := by
    have := Finset.sum_range_add (fun d => (X : ℚ[X]) ^ q14 (m + 7) d) 4 (m + 3)
    rw [show 4 + (m + 3) = m + 7 by omega] at this
    exact this
  have hmid : ∀ x ∈ Finset.range m, (X : ℚ[X]) ^ q14 (m + 7) (4 + x) = X ^ 3 := by
    intro x hx
    have hx' := Finset.mem_range.mp hx
    have : q14 (m + 7) (4 + x) = 3 := by
      unfold q14; split_ifs <;> first | omega | contradiction
    rw [this]
  have v0 : q14 (m + 7) 0 = 2 := by
    unfold q14; split_ifs <;> first | omega | contradiction
  have v1 : q14 (m + 7) 1 = 1 := by
    unfold q14; split_ifs <;> first | omega | contradiction
  have v2 : q14 (m + 7) 2 = 2 := by
    unfold q14; split_ifs <;> first | omega | contradiction
  have v3 : q14 (m + 7) 3 = 3 := by
    unfold q14; split_ifs <;> first | omega | contradiction
  have w0 : q14 (m + 7) (4 + m) = 3 := by
    unfold q14; split_ifs <;> first | omega | contradiction
  have w1 : q14 (m + 7) (4 + (m + 1)) = 2 := by
    unfold q14; split_ifs <;> first | omega | contradiction
  have w2 : q14 (m + 7) (4 + (m + 2)) = 1 := by
    unfold q14; split_ifs <;> first | omega | contradiction
  have hA : ∑ x ∈ Finset.range 4, (X : ℚ[X]) ^ q14 (m + 7) x = X ^ 2 + X + X ^ 2 + X ^ 3 := by
    simp [Finset.sum_range_succ, v0, v1, v2, v3]
  have hB : ∑ x ∈ Finset.range (m + 3), (X : ℚ[X]) ^ q14 (m + 7) (4 + x)
      = (m : ℚ[X]) * X ^ 3 + X ^ 3 + X ^ 2 + X := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_congr rfl hmid, Finset.sum_const, Finset.card_range, w0, w1, w2, nsmul_eq_mul]
    ring
  rw [h, hA, hB]
  push_cast
  ring

lemma q45 (hn : 7 ≤ n) (i : Fin n) :
    ∑ y : Fin n ⊕ Fin n ⊕ Unit, (X : ℚ[X]) ^ q15 n (Sum.inl i) y
      = (1 + 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + ((n : ℚ[X]) - 7) * X ^ 4)
        + ((2 * X + 3 * X ^ 2 + ((n : ℚ[X]) - 5) * X ^ 3) + X ^ 2) := by
  have h1 : ∑ j : Fin n, (X : ℚ[X]) ^ q15 n (Sum.inl i) (Sum.inl j)
      = ∑ d ∈ Finset.range n, X ^ q13 n d := q42 i (fun d => X ^ q13 n d)
  have h2 : ∑ j : Fin n, (X : ℚ[X]) ^ q15 n (Sum.inl i) (Sum.inr (Sum.inl j))
      = ∑ d ∈ Finset.range n, X ^ q14 n d := q42 i (fun d => X ^ q14 n d)
  have h3 : ∑ u : Unit, (X : ℚ[X]) ^ q15 n (Sum.inl i) (Sum.inr (Sum.inr u)) = X ^ 2 := by
    rw [Fintype.sum_unique]; rfl
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, h1, h2, h3, q43 hn, q44 hn]

lemma q46 (hn : 7 ≤ n) (i : Fin n) :
    ∑ y : Fin n ⊕ Fin n ⊕ Unit, (X : ℚ[X]) ^ q15 n (Sum.inr (Sum.inl i)) y
      = (2 * X + 3 * X ^ 2 + ((n : ℚ[X]) - 5) * X ^ 3)
        + ((1 + ((n : ℚ[X]) - 1) * X ^ 2) + X) := by
  have h1 : ∑ j : Fin n, (X : ℚ[X]) ^ q15 n (Sum.inr (Sum.inl i)) (Sum.inl j)
      = ∑ d ∈ Finset.range n, X ^ q14 n d := q42 i (fun d => X ^ q14 n d)
  have hpt : ∀ j : Fin n, (X : ℚ[X]) ^ q15 n (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j))
      = X ^ 2 + (if j = i then 1 - X ^ 2 else 0) := by
    intro j
    show (X : ℚ[X]) ^ (if i.val = j.val then 0 else 2) = X ^ 2 + (if j = i then 1 - X ^ 2 else 0)
    by_cases hji : j = i
    · subst hji; simp
    · have hne : i.val ≠ j.val := fun e => hji (Fin.ext e.symm)
      simp [hne, hji]
  have h2 : ∑ j : Fin n, (X : ℚ[X]) ^ q15 n (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j))
      = 1 + ((n : ℚ[X]) - 1) * X ^ 2 := by
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, nsmul_eq_mul]
    ring
  have h3 : ∑ u : Unit, (X : ℚ[X]) ^ q15 n (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr u)) = X := by
    rw [Fintype.sum_unique]
    show (X : ℚ[X]) ^ 1 = X
    rw [pow_one]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, h1, h2, h3, q44 hn]

lemma q47 (u : Unit) :
    ∑ y : Fin n ⊕ Fin n ⊕ Unit, (X : ℚ[X]) ^ q15 n (Sum.inr (Sum.inr u)) y
      = (n : ℚ[X]) * X ^ 2 + ((n : ℚ[X]) * X + 1) := by
  have h1 : ∑ j : Fin n, (X : ℚ[X]) ^ q15 n (Sum.inr (Sum.inr u)) (Sum.inl j)
      = ∑ _j : Fin n, X ^ 2 := rfl
  have h2 : ∑ j : Fin n, (X : ℚ[X]) ^ q15 n (Sum.inr (Sum.inr u)) (Sum.inr (Sum.inl j))
      = ∑ _j : Fin n, X ^ 1 := rfl
  have h3 : ∑ v : Unit, (X : ℚ[X]) ^ q15 n (Sum.inr (Sum.inr u)) (Sum.inr (Sum.inr v)) = 1 := by
    rw [Fintype.sum_unique]
    show (X : ℚ[X]) ^ 0 = 1
    rw [pow_zero]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, h1, h2, h3, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, pow_one]

end OMA.S_oeis_a228320

open OMA.S_oeis_a228320 Polynomial SimpleGraph in
theorem OMA.solution : type_of% @OMA.S_oeis_a228320.main := by
  intro n hn
  have hrow : ∀ x : Fin n ⊕ Fin n ⊕ Unit,
      ∑ y ∈ Finset.univ.erase x, (X : ℚ[X]) ^ (mycielskian (cycleGraph n)).dist x y
        = ∑ y, (X : ℚ[X]) ^ q15 n x y - 1 := by
    intro x
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ x)]
    simp only [q40 hn, q34, pow_zero]
  have hc : (C (2⁻¹ : ℚ) : ℚ[X]) * 2 = 1 := by
    rw [← map_ofNat C 2, ← C_mul]
    norm_num
  unfold hosoyaWiener
  rw [Finset.sum_congr rfl (fun x _ => hrow x), Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [q45 hn, q46 hn, q47, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_unit, one_smul, nsmul_eq_mul, div_eq_mul_inv, one_mul, map_mul, map_add, map_sub,
    map_natCast, map_ofNat]
  linear_combination (4 * (n : ℚ[X]) * X + (n : ℚ[X]) * ((n : ℚ[X]) - 4) * X ^ 3) * hc
