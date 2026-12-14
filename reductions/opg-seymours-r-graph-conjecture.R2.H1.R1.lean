import OMAReductions.R_opg_seymours_r_graph_conjecture_R2

namespace OMA.R_opg_seymours_r_graph_conjecture_R2_H1_R1

-- Source: reductions/opg-seymours-r-graph-conjecture.R2.lean (stage definitions)

/-- The ordinary missing-colour closure, without any two-colour ears. -/
def H1 : Prop := by
  classical
  exact
    ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (p : E → V × V)
      (k : ℕ),
    let I := fun e x => (p e).1 = x ∨ (p e).2 = x
    let J := fun e x y => ((p e).1 = x ∧ (p e).2 = y) ∨ ((p e).1 = y ∧ (p e).2 = x)
    let P := fun (s : Finset E) (c : E → Fin k) =>
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (∃ x, I i x ∧ I j x) → c i ≠ c j
    let M := fun (s : Finset E) (c : E → Fin k) x a =>
      ∀ i ∈ s, I i x → c i ≠ a
    let C := fun (s : Finset E) (c : E → Fin k) (U : Finset V) =>
      @Nat.rec (fun _ => Finset V) U (fun _ X => X ∪ Finset.univ.filter fun v =>
        ∃ i ∈ s, ∃ u ∈ X, J i v u ∧ ∃ w ∈ X, M s c w (c i)) (Fintype.card V)
    (∀ e, (p e).1 ≠ (p e).2) →
    (∀ x, (Finset.univ.filter fun e => I e x).card + 1 ≤ k) →
    ∀ (s : Finset E) e, e ∉ s → (¬ ∃ c, P (insert e s) c) →
    ∀ c, P s c →
      let U := C s c {(p e).1, (p e).2}
      ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∀ b, M s c x b → ¬ M s c y b

/-- A newly reached vertex cannot miss an old missing colour. -/
def H2 : Prop := by
  classical
  exact
    ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (p : E → V × V)
      (k : ℕ),
    let I := fun e x => (p e).1 = x ∨ (p e).2 = x
    let J := fun e x y => ((p e).1 = x ∧ (p e).2 = y) ∨ ((p e).1 = y ∧ (p e).2 = x)
    let P := fun (s : Finset E) (c : E → Fin k) =>
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (∃ x, I i x ∧ I j x) → c i ≠ c j
    let M := fun (s : Finset E) (c : E → Fin k) x a =>
      ∀ i ∈ s, I i x → c i ≠ a
    let C := fun (s : Finset E) (c : E → Fin k) (U : Finset V) =>
      @Nat.rec (fun _ => Finset V) U (fun _ X => X ∪ Finset.univ.filter fun v =>
        ∃ i ∈ s, ∃ u ∈ X, J i v u ∧ ∃ w ∈ X, M s c w (c i)) (Fintype.card V)
    let A := fun (s : Finset E) (c : E → Fin k) a b (X : Finset V) =>
      X ∪ Finset.univ.filter fun v =>
        ∃ (x : ℕ → V) (g : ℕ → E) (m : ℕ),
          (∀ i ≤ m, ∀ j ≤ m, x i = x j → i = j) ∧
          (∀ l, 1 ≤ l → l ≤ m → g l ∈ s ∧ (c (g l) = a ∨ c (g l) = b) ∧ J (g l) (x l) (x (l-1))) ∧
          x 0 ∈ X ∧ x m ∈ X ∧ (∀ l, 0 < l → l < m → x l ∉ X) ∧
          ∃ l, 0 < l ∧ l < m ∧ x l = v
    let T := fun (s : Finset E) (c : E → Fin k) e a (d : ℕ → Fin k) =>
      @Nat.rec (fun _ => Finset V) (C s c {(p e).1, (p e).2}) (fun n X => C s c (A s c a (d n) X))
    (∀ e, (p e).1 ≠ (p e).2) →
    (∀ x, (Finset.univ.filter fun e => I e x).card + 1 ≤ k) →
    ∀ (s : Finset E) e, e ∉ s → (¬ ∃ c, P (insert e s) c) →
    ∀ c a d, P s c → (M s c (p e).1 a ∨ M s c (p e).2 a) →
    let U := T s c e a d
    7 ≤ (U 0).card → ∀ n : ℕ,
    (∀ i ≤ n, ∀ x ∈ U i, ∀ y ∈ U i, x ≠ y → ∀ b, M s c x b → ¬ M s c y b) →
    ∀ x ∈ U (n+1), x ∉ U n → ∀ y ∈ U n, ∀ b, M s c x b → ¬ M s c y b

/-- Two distinct newcomers cannot miss the same colour. -/
def H3 : Prop := by
  classical
  exact
    ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (p : E → V × V)
      (k : ℕ),
    let I := fun e x => (p e).1 = x ∨ (p e).2 = x
    let J := fun e x y => ((p e).1 = x ∧ (p e).2 = y) ∨ ((p e).1 = y ∧ (p e).2 = x)
    let P := fun (s : Finset E) (c : E → Fin k) =>
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (∃ x, I i x ∧ I j x) → c i ≠ c j
    let M := fun (s : Finset E) (c : E → Fin k) x a =>
      ∀ i ∈ s, I i x → c i ≠ a
    let C := fun (s : Finset E) (c : E → Fin k) (U : Finset V) =>
      @Nat.rec (fun _ => Finset V) U (fun _ X => X ∪ Finset.univ.filter fun v =>
        ∃ i ∈ s, ∃ u ∈ X, J i v u ∧ ∃ w ∈ X, M s c w (c i)) (Fintype.card V)
    let A := fun (s : Finset E) (c : E → Fin k) a b (X : Finset V) =>
      X ∪ Finset.univ.filter fun v =>
        ∃ (x : ℕ → V) (g : ℕ → E) (m : ℕ),
          (∀ i ≤ m, ∀ j ≤ m, x i = x j → i = j) ∧
          (∀ l, 1 ≤ l → l ≤ m → g l ∈ s ∧ (c (g l) = a ∨ c (g l) = b) ∧ J (g l) (x l) (x (l-1))) ∧
          x 0 ∈ X ∧ x m ∈ X ∧ (∀ l, 0 < l → l < m → x l ∉ X) ∧
          ∃ l, 0 < l ∧ l < m ∧ x l = v
    let T := fun (s : Finset E) (c : E → Fin k) e a (d : ℕ → Fin k) =>
      @Nat.rec (fun _ => Finset V) (C s c {(p e).1, (p e).2}) (fun n X => C s c (A s c a (d n) X))
    (∀ e, (p e).1 ≠ (p e).2) →
    (∀ x, (Finset.univ.filter fun e => I e x).card + 1 ≤ k) →
    ∀ (s : Finset E) e, e ∉ s → (¬ ∃ c, P (insert e s) c) →
    ∀ c a d, P s c → (M s c (p e).1 a ∨ M s c (p e).2 a) →
    let U := T s c e a d
    7 ≤ (U 0).card → ∀ n : ℕ,
    (∀ i ≤ n, ∀ x ∈ U i, ∀ y ∈ U i, x ≠ y → ∀ b, M s c x b → ¬ M s c y b) →
    ∀ x ∈ U (n+1), x ∉ U n → ∀ y ∈ U (n+1), y ∉ U n → x ≠ y → ∀ b, M s c x b → ¬ M s c y b

theorem main : H1 → H2 → H3 → OMA.R_opg_seymours_r_graph_conjecture_R2.H1 := by
  classical
  intro base cross fresh V E _ _ _ p k I J P M C A T B hl hd
  intro s e he hno c a d n hc _ hm h7
  let U := T s c e a d
  have old := cross V E p k hl hd s e he hno c a d hc hm h7
  have both := fresh V E p k hl hd s e he hno c a d hc hm h7
  suffices h : ∀ j : ℕ, ∀ x ∈ U j, ∀ y ∈ U j, x ≠ y → ∀ b, M s c x b → ¬ M s c y b from h n
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => exact base V E p k hl hd s e he hno c hc
    | succ i =>
      intro x hx y hy hxy b hxb hyb
      have prior := fun r (hr : r ≤ i) => ih r (Nat.lt_succ_of_le hr)
      by_cases ox : x ∈ U i
      · by_cases oy : y ∈ U i
        · exact prior i le_rfl x ox y oy hxy b hxb hyb
        · exact old i prior y hy oy x ox b hyb hxb
      · by_cases oy : y ∈ U i
        · exact old i prior x hx ox y oy b hxb hyb
        · exact both i prior x hx ox y hy oy hxy b hxb hyb

end OMA.R_opg_seymours_r_graph_conjecture_R2_H1_R1
