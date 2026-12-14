import OMAStatements.S_mo_112504
import Mathlib.Tactic.Ring

/-
Crux. For all types k and R with CommRing instances, every ring homomorphism
φ : k →+* R, every predicate P : R → Prop, all slope, bound, M : ℕ, every
G : GradedValuationSubalgebra φ P slope bound, every F : List (ℕ × R), every
m : ℕ and every x : R, if
  (∀ p ∈ F, G.piece p.1 p.2 ∧ p.1 ≤ M),
  G.piece m x,
  x ≠ 0, and
  GeneratedBy φ (F.map Prod.snd) x,
then M * (slope * m) + m ≤ M * G.val x.
-/

namespace OMA.S_mo_112504

variable {k R : Type*} [CommRing k] [CommRing R] {φ : k →+* R}
  {P : R → Prop} {slope bound : ℕ}

private def Good (G : GradedValuationSubalgebra φ P slope bound)
    (M m : ℕ) (x : R) : Prop :=
  G.piece m x ∧ (x ≠ 0 → M * (slope * m) + m ≤ M * G.val x)

private theorem good_add (G : GradedValuationSubalgebra φ P slope bound)
    {M m : ℕ} {x y : R} (hx : Good G M m x) (hy : Good G M m y) :
    Good G M m (x + y) := by
  refine ⟨G.piece_add hx.1 hy.1, ?_⟩
  intro hxy
  by_cases hx0 : x = 0
  · rw [hx0, zero_add] at hxy ⊢
    exact hy.2 hxy
  by_cases hy0 : y = 0
  · rw [hy0, add_zero] at hxy ⊢
    exact hx.2 hxy
  have hval := G.val_add hx0 hy0 hxy
  by_cases h : G.val x ≤ G.val y
  · rw [min_eq_left h] at hval
    exact (hx.2 hx0).trans (Nat.mul_le_mul_left M hval)
  · rw [min_eq_right (Nat.le_of_not_ge h)] at hval
    exact (hy.2 hy0).trans (Nat.mul_le_mul_left M hval)

private theorem good_mul (G : GradedValuationSubalgebra φ P slope bound)
    {M m n : ℕ} {x y : R} (hx : Good G M m x) (hy : Good G M n y) :
    Good G M (m + n) (x * y) := by
  refine ⟨G.piece_mul hx.1 hy.1, ?_⟩
  intro hxy
  have hx0 : x ≠ 0 := fun h => hxy (by simp [h])
  have hy0 : y ≠ 0 := fun h => hxy (by simp [h])
  rw [G.val_mul hxy, Nat.mul_add M, Nat.mul_add slope, Nat.mul_add M]
  have h := Nat.add_le_add (hx.2 hx0) (hy.2 hy0)
  simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

private theorem good_generator (G : GradedValuationSubalgebra φ P slope bound)
    {M m : ℕ} {x : R} (hx : G.piece m x) (hm : m ≤ M) : Good G M m x := by
  refine ⟨hx, ?_⟩
  intro hx0
  by_cases hm0 : m = 0
  · simp [hm0]
  have h := Nat.mul_le_mul_left M (G.excess_pos (by omega) hx hx0)
  rw [Nat.mul_add, Nat.mul_one] at h
  omega

private def GoodSum (G : GradedValuationSubalgebra φ P slope bound)
    (M : ℕ) (x : R) : Prop :=
  ∃ f : List (ℕ × R), (∀ p ∈ f, Good G M p.1 p.2) ∧ x = (f.map Prod.snd).sum

private theorem goodSum_add (G : GradedValuationSubalgebra φ P slope bound)
    {M : ℕ} {x y : R} (hx : GoodSum G M x) (hy : GoodSum G M y) :
    GoodSum G M (x + y) := by
  obtain ⟨f, hf, rfl⟩ := hx
  obtain ⟨g, hg, rfl⟩ := hy
  refine ⟨f ++ g, ?_, by simp⟩
  intro p hp
  exact (List.mem_append.mp hp).elim (hf p) (hg p)

private theorem goodSum_mul (G : GradedValuationSubalgebra φ P slope bound)
    {M : ℕ} {x y : R} (hx : GoodSum G M x) (hy : GoodSum G M y) :
    GoodSum G M (x * y) := by
  obtain ⟨f, hf, rfl⟩ := hx
  obtain ⟨g, hg, rfl⟩ := hy
  have mul_single (p : ℕ × R) (hp : Good G M p.1 p.2) :
      GoodSum G M (p.2 * (g.map Prod.snd).sum) := by
    refine ⟨g.map (fun q => (p.1 + q.1, p.2 * q.2)), ?_, ?_⟩
    · intro q hq
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
      exact good_mul G hp (hg a ha)
    · clear hg
      induction g with
      | nil => simp
      | cons a g ih =>
        simp only [List.map_cons, List.sum_cons, mul_add, ih]
  induction f with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons p f ih =>
    rw [List.map_cons, List.sum_cons, add_mul]
    exact goodSum_add G (mul_single p (hf p (by simp)))
      (ih (fun q hq => hf q (List.mem_cons_of_mem p hq)))

private theorem filtered_sum_good (G : GradedValuationSubalgebra φ P slope bound)
    (M m : ℕ) (f : List (ℕ × R)) (hf : ∀ p ∈ f, Good G M p.1 p.2) :
    let s := ((f.filter fun p => p.1 == m).map Prod.snd).sum
    s ≠ 0 → Good G M m s := by
  induction f with
  | nil => simp
  | cons p f ih =>
    have htail := ih (fun q hq => hf q (List.mem_cons_of_mem p hq))
    by_cases hd : p.1 = m
    · simp only [List.filter_cons, hd, beq_self_eq_true, if_true, List.map_cons,
        List.sum_cons]
      have hp : Good G M m p.2 := hd ▸ hf p (by simp)
      intro hsum
      by_cases hz : ((f.filter fun q => q.1 == m).map Prod.snd).sum = 0
      · simpa only [hz, add_zero] using hp
      · exact good_add G hp (htail hz)
    · simpa [hd] using htail

private theorem homogeneous_generated_bound
    (G : GradedValuationSubalgebra φ P slope bound)
    (M : ℕ) (F : List (ℕ × R))
    (hF : ∀ p ∈ F, G.piece p.1 p.2 ∧ p.1 ≤ M)
    (m : ℕ) (x : R) (hx : G.piece m x) (hx0 : x ≠ 0)
    (hgen : GeneratedBy φ (F.map Prod.snd) x) :
    M * (slope * m) + m ≤ M * G.val x := by
  have generated_sum {y : R} (hy : GeneratedBy φ (F.map Prod.snd) y) :
      GoodSum G M y := by
    induction hy with
    | scalar c =>
      exact ⟨[(0, φ c)], by simpa using good_generator G (G.scalar_piece c) (Nat.zero_le M),
        by simp⟩
    | gen hs =>
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
      exact ⟨[p], by simpa using good_generator G (hF p hp).1 (hF p hp).2, by simp⟩
    | add _ _ ihx ihy => exact goodSum_add G ihx ihy
    | mul _ _ ihx ihy => exact goodSum_mul G ihx ihy
  obtain ⟨f, hf, hxf⟩ := generated_sum hgen
  have hneg : G.piece m (-x) := by
    simpa using G.piece_mul (G.scalar_piece (-1)) hx
  have hdirect := G.piece_direct (f := (m, -x) :: f) (fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hneg
    · exact (hf p hp).1) (by simp [← hxf]) m
  have hsum : ((f.filter fun p => p.1 == m).map Prod.snd).sum = x := by
    apply add_left_cancel (a := -x)
    simpa using hdirect
  have hgood := filtered_sum_good G M m f hf
  dsimp at hgood
  rw [hsum] at hgood
  exact (hgood hx0).2 hx0

private theorem generated_substitute {S T : List R}
    (hST : ∀ s ∈ S, GeneratedBy φ T s) {x : R} (hx : GeneratedBy φ S x) :
    GeneratedBy φ T x := by
  induction hx with
  | scalar c => exact .scalar c
  | gen hs => exact hST _ hs
  | add _ _ ihx ihy => exact .add ihx ihy
  | mul _ _ ihx ihy => exact .mul ihx ihy

private theorem generated_list_sum {T : List R} (l : List R)
    (hl : ∀ x ∈ l, GeneratedBy φ T x) : GeneratedBy φ T l.sum := by
  induction l with
  | nil => simpa using GeneratedBy.scalar (φ := φ) (S := T) 0
  | cons x l ih =>
    exact .add (hl x (by simp)) (ih fun y hy => hl y (List.mem_cons_of_mem x hy))

private theorem homogeneous_generators (G : GradedValuationSubalgebra φ P slope bound)
    (S : List R) (hS : ∀ s ∈ S, P s) :
    ∃ F : List (ℕ × R), (∀ p ∈ F, G.piece p.1 p.2) ∧
      (∀ s ∈ S, GeneratedBy φ (F.map Prod.snd) s) := by
  induction S with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons s S ih =>
    obtain ⟨F, hF, hgen⟩ := ih (fun y hy => hS y (List.mem_cons_of_mem s hy))
    obtain ⟨f, hf, hs⟩ := G.piece_decomp s (hS s (by simp))
    refine ⟨f ++ F, ?_, ?_⟩
    · intro p hp
      exact (List.mem_append.mp hp).elim (hf p) (hF p)
    · intro y hy
      rw [List.map_append]
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [hs]
        exact generated_list_sum _ (fun z hz => .gen (List.mem_append.mpr (Or.inl hz)))
      · exact generated_substitute
          (fun z hz => .gen (List.mem_append.mpr (Or.inr hz))) (hgen y hy)

private theorem degree_bound {A : Type*} (F : List (ℕ × A)) : ∃ M : ℕ, ∀ p ∈ F, p.1 ≤ M := by
  induction F with
  | nil => exact ⟨0, by simp⟩
  | cons p F ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨max p.1 M, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact le_max_left _ _
    · exact (hM q hq).trans (le_max_right _ _)

private theorem valuation_nonfg (G : GradedValuationSubalgebra φ P slope bound) :
    ¬ IsFinitelyGeneratedSub φ P := by
  rintro ⟨S, hS, hgen⟩
  obtain ⟨F, hF, hSF⟩ := homogeneous_generators G S hS
  obtain ⟨M, hM⟩ := degree_bound F
  obtain ⟨m, hm, x, hx, hx0, hval⟩ := G.sharp (M * bound + 1)
  have h := homogeneous_generated_bound G M F (fun p hp => ⟨hF p hp, hM p hp⟩)
    m x hx hx0 (generated_substitute hSF (hgen x (G.piece_sub hx)))
  have hu := Nat.mul_le_mul_left M hval
  rw [Nat.mul_add] at hu
  omega

private inductive OddExpression (φ : k →+* R) (T O : List R) : R → Prop where
  | zero : OddExpression φ T O 0
  | term {a o : R} (ha : GeneratedBy φ T a) (ho : o ∈ O) :
      OddExpression φ T O (a * o)
  | add {x y : R} (hx : OddExpression φ T O x) (hy : OddExpression φ T O y) :
      OddExpression φ T O (x + y)

private theorem generated_mul_odd {T O : List R} {a x : R}
    (ha : GeneratedBy φ T a) (hx : OddExpression φ T O x) :
    OddExpression φ T O (a * x) := by
  induction hx with
  | zero => simpa using OddExpression.zero (φ := φ) (T := T) (O := O)
  | term hb ho => simpa only [mul_assoc] using OddExpression.term (.mul ha hb) ho
  | add _ _ ihx ihy => simpa only [mul_add] using OddExpression.add ihx ihy

private theorem odd_mul_odd_generated {T O : List R}
    (hp : ∀ a ∈ O, ∀ b ∈ O, GeneratedBy φ T (a * b))
    {x y : R} (hx : OddExpression φ T O x) (hy : OddExpression φ T O y) :
    GeneratedBy φ T (x * y) := by
  have single {a : R} (ha : a ∈ O) : GeneratedBy φ T (a * y) := by
    induction hy with
    | zero => simpa using GeneratedBy.scalar (φ := φ) (S := T) 0
    | term hb ho => simpa only [mul_left_comm a] using GeneratedBy.mul hb (hp a ha _ ho)
    | add _ _ ihx ihy => simpa only [mul_add] using GeneratedBy.add ihx ihy
  induction hx with
  | zero => simpa using GeneratedBy.scalar (φ := φ) (S := T) 0
  | term ha ho => simpa only [mul_assoc] using GeneratedBy.mul ha (single ho)
  | add _ _ ihx ihy => simpa only [add_mul] using GeneratedBy.add ihx ihy

private theorem split_generators (Z : Z2GradedAlgebra φ) (S : List R) :
    ∃ E O : List R, (∀ e ∈ E, Z.even e) ∧ (∀ o ∈ O, Z.odd o) ∧
      ∀ s ∈ S, ∃ e ∈ E, ∃ o ∈ O, s = e + o := by
  induction S with
  | nil => exact ⟨[], [], by simp, by simp, by simp⟩
  | cons s S ih =>
    obtain ⟨E, O, hE, hO, hsplit⟩ := ih
    obtain ⟨e, o, he, ho, h⟩ := Z.decomp s
    refine ⟨e :: E, o :: O, ?_, ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact he
      · exact hE a ha
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ho
      · exact hO a ha
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨e, by simp, o, by simp, h⟩
      · obtain ⟨b, hb, c, hc, hbc⟩ := hsplit a ha
        exact ⟨b, List.mem_cons_of_mem e hb, c, List.mem_cons_of_mem o hc, hbc⟩

private theorem even_fg (Z : Z2GradedAlgebra φ)
    (hfg : IsFinitelyGeneratedSub φ (fun _ => True)) :
    IsFinitelyGeneratedSub φ Z.even := by
  obtain ⟨S, _, hS⟩ := hfg
  obtain ⟨E, O, hE, hO, hsplit⟩ := split_generators Z S
  let T := E ++ O.flatMap (fun a => O.map (fun b => a * b))
  have hT : ∀ x ∈ T, Z.even x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hE x hx
    · obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      exact Z.odd_mul_odd (hO a ha) (hO b hb)
  have hproducts : ∀ a ∈ O, ∀ b ∈ O, GeneratedBy φ T (a * b) := by
    intro a ha b hb
    exact .gen (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
      ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩)))
  have split_generated {x : R} (hx : GeneratedBy φ S x) :
      ∃ e o, GeneratedBy φ T e ∧ OddExpression φ T O o ∧ x = e + o := by
    induction hx with
    | scalar c => exact ⟨φ c, 0, .scalar c, .zero, (add_zero _).symm⟩
    | gen hs =>
      obtain ⟨e, he_mem, o, ho, h⟩ := hsplit _ hs
      have hterm : OddExpression φ T O (φ 1 * o) := .term (.scalar 1) ho
      exact ⟨e, o, .gen (List.mem_append.mpr (Or.inl he_mem)), by simpa using hterm, h⟩
    | add _ _ ihx ihy =>
      obtain ⟨e, o, he, ho, rfl⟩ := ihx
      obtain ⟨e', o', he', ho', rfl⟩ := ihy
      exact ⟨e + e', o + o', .add he he', .add ho ho', by ring⟩
    | mul _ _ ihx ihy =>
      obtain ⟨e, o, he, ho, rfl⟩ := ihx
      obtain ⟨e', o', he', ho', rfl⟩ := ihy
      exact ⟨e * e' + o * o', e * o' + e' * o,
        .add (.mul he he') (odd_mul_odd_generated hproducts ho ho'),
        .add (generated_mul_odd he ho') (generated_mul_odd he' ho), by ring⟩
  have generated_even {x : R} (hx : GeneratedBy φ T x) : Z.even x := by
    induction hx with
    | scalar c => exact Z.scalar_even c
    | gen hs => exact hT _ hs
    | add _ _ ihx ihy => exact Z.even_add ihx ihy
    | mul _ _ ihx ihy => exact Z.even_mul_even ihx ihy
  have expression_odd {x : R} (hx : OddExpression φ T O x) : Z.odd x := by
    induction hx with
    | zero =>
      obtain ⟨_, o, _, ho, _⟩ := Z.decomp 0
      simpa using Z.even_mul_odd (Z.scalar_even 0) ho
    | term ha ho => exact Z.even_mul_odd (generated_even ha) (hO _ ho)
    | add _ _ ihx ihy => exact Z.odd_add ihx ihy
  refine ⟨T, hT, ?_⟩
  intro x hx
  obtain ⟨e, o, he, ho, h⟩ := split_generated (hS x trivial)
  have hneg : Z.even (-e) := by
    simpa using Z.even_mul_even (Z.scalar_even (-1)) (generated_even he)
  have hoe : Z.even o := by
    have hsub : x - e = o := by rw [h]; ring
    rw [← hsub, sub_eq_add_neg]
    exact Z.even_add hx hneg
  rw [h, Z.disjoint o hoe (expression_odd ho), add_zero]
  exact he

private theorem intPair_linear (a b : ℤ) :
    intPair (fun i => a * classL i - b * classC' i) classC' =
      a * intPair classL classC' - b * intPair classC' classC' := by
  unfold intPair
  simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private theorem divisor_identities :
    (∀ i : Fin 14, classK_Ptilde i + classB i = 2 * classC' i + 3 * classH' i + classE i) ∧
    (∀ i : Fin 14, classK_Ptilde i + classB i - 2 * classH' i = classL i) ∧
    (∀ i : Fin 14, classL i = classP i + classC' i) ∧
    (∀ i : Fin 14, classP i = classC' i + classH i) ∧
    intPair classC' classC' = -3 ∧
    intPair classD classC' = 0 ∧
    intPair classP classC' = 0 ∧
    intPair classP classE = 0 ∧
    intPair classL classC' = -3 ∧
    intPair classD classD = 3 ∧
    intPair classP classP = 4 ∧
    intPair classL classL = 1 ∧
    (∀ m k : ℕ, k < m →
      intPair (fun i => (m : ℤ) * classL i - (k : ℤ) * classC' i) classC' =
        -3 * ((m : ℤ) - (k : ℤ))) := by
  have hCC : intPair classC' classC' = -3 := by decide
  have hLC : intPair classL classC' = -3 := by decide
  refine ⟨by decide, by decide, by decide, by decide, hCC, by decide, by decide,
    by decide, hLC, by decide, by decide, by decide, ?_⟩
  intro m k _
  rw [intPair_linear, hCC, hLC]
  ring

end OMA.S_mo_112504

theorem OMA.solution : type_of% @OMA.S_mo_112504.main := by
  refine ⟨OMA.S_mo_112504.divisor_identities, ?_, ?_, ?_⟩
  · intro k R _ _ φ Z hfg
    exact OMA.S_mo_112504.even_fg Z hfg
  · intro k R _ _ φ P slope bound h
    obtain ⟨G⟩ := h
    exact OMA.S_mo_112504.valuation_nonfg G
  · intro k R _ _ φ Z h
    obtain ⟨G⟩ := h
    have he := OMA.S_mo_112504.valuation_nonfg G
    exact ⟨he, fun hfg => he (OMA.S_mo_112504.even_fg Z hfg)⟩
