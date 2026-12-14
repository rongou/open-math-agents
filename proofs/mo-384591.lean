import OMAStatements.S_mo_384591

namespace OMA.P_mo_384591

open OMA.S_mo_384591 Polynomial

/-! ## Section 1: Laguerre's inequality for polynomials splitting over `ℝ` -/

private noncomputable def q0 (p : Polynomial ℝ) (x : ℝ) : ℝ :=
  (p.derivative.eval x) ^ 2 - p.eval x * p.derivative.derivative.eval x

private lemma q1 (a x : ℝ) : q0 (Polynomial.C a) x = 0 := by
  simp [q0]

private lemma q2 (a x : ℝ) : q0 (Polynomial.X + Polynomial.C a) x = 1 := by
  simp [q0]

private lemma q3 (x : ℝ) : q0 1 x = 0 := by
  simp [q0]

private lemma q4 (g h : Polynomial ℝ) (x : ℝ) :
    q0 (g * h) x = (h.eval x) ^ 2 * q0 g x + (g.eval x) ^ 2 * q0 h x := by
  simp only [q0, derivative_mul, derivative_add, eval_mul, eval_add]
  ring

private lemma q5 (p : Polynomial ℝ) (hp : p.Splits) (x : ℝ) :
    0 ≤ q0 p x := by
  induction hp using Submonoid.closure_induction with
  | mem q hq =>
    rcases hq with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rw [q1]
    · rw [q2]; norm_num
  | one => rw [q3]
  | mul g h _ _ hg hh =>
    rw [q4]
    positivity

/-! ## Section 2: 2-jet evaluation at `x = 6` -/

private abbrev q6 := ℤ × ℤ × ℤ
private abbrev q7 := ℚ × ℚ × ℚ

private def q8 : q6 := (1, 0, 0)
private def q9 : q6 := (0, 0, 0)
private def q10 (a b : q6) : q6 := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
private def q11 (c : ℤ) (a : q6) : q6 := (c * a.1, c * a.2.1, c * a.2.2)
private def q12 (a b : q6) : q6 :=
  (a.1 * b.1, a.2.1 * b.1 + a.1 * b.2.1, a.2.2 * b.1 + 2 * a.2.1 * b.2.1 + a.1 * b.2.2)

private def q13 (a : q6) : q7 := ((a.1 : ℚ), (a.2.1 : ℚ), (a.2.2 : ℚ))

private noncomputable def q14 (p : Polynomial ℚ) : q7 :=
  (p.eval 6, p.derivative.eval 6, p.derivative.derivative.eval 6)

private lemma q15 : q14 0 = q13 q9 := by
  simp [q14, q13, q9]

private lemma q16 : q14 1 = q13 q8 := by
  simp [q14, q13, q8]

private lemma q17 {p q : Polynomial ℚ} {a b : q6}
    (hp : q14 p = q13 a) (hq : q14 q = q13 b) :
    q14 (p + q) = q13 (q10 a b) := by
  simp only [q14, q13, Prod.mk.injEq] at hp hq
  rcases hp with ⟨hp0, hp1, hp2⟩
  rcases hq with ⟨hq0, hq1, hq2⟩
  simp only [q14, q13, q10, derivative_add, eval_add, Int.cast_add, hp0, hp1, hp2,
    hq0, hq1, hq2]

private lemma q18 {p : Polynomial ℚ} {a : q6} (c : ℤ)
    (hp : q14 p = q13 a) :
    q14 (Polynomial.C (c : ℚ) * p) = q13 (q11 c a) := by
  simp only [q14, q13, Prod.mk.injEq] at hp
  rcases hp with ⟨hp0, hp1, hp2⟩
  simp only [q14, q13, q11, derivative_C_mul, eval_mul, eval_C, Int.cast_mul,
    hp0, hp1, hp2]

private lemma q19 {p q : Polynomial ℚ} {a b : q6}
    (hp : q14 p = q13 a) (hq : q14 q = q13 b) :
    q14 (p * q) = q13 (q12 a b) := by
  simp only [q14, q13, Prod.mk.injEq] at hp hq
  rcases hp with ⟨hp0, hp1, hp2⟩
  rcases hq with ⟨hq0, hq1, hq2⟩
  simp only [q14, q13, q12, derivative_mul, derivative_add, eval_mul, eval_add,
    hp0, hp1, hp2, hq0, hq1, hq2, Prod.mk.injEq]
  refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring⟩

private lemma q20 (h : ℕ) :
    q14 (Polynomial.C ((h : ℚ) ^ 2) - Polynomial.X) = q13 ((h : ℤ) ^ 2 - 6, -1, 0) := by
  simp only [q14, q13, derivative_sub, derivative_C, derivative_X, zero_sub,
    derivative_neg, derivative_one, eval_sub, eval_C, eval_X, eval_neg, eval_one, eval_zero,
    Prod.mk.injEq]
  refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring⟩

private lemma q21 (l : List ℕ) :
    q14 ((l.map fun h : ℕ => Polynomial.C ((h : ℚ) ^ 2) - Polynomial.X).prod) =
      q13 (l.foldr (fun (h : ℕ) acc => q12 ((h : ℤ) ^ 2 - 6, -1, 0) acc) q8) := by
  induction l with
  | nil =>
    rw [List.map_nil, List.prod_nil, List.foldr_nil]
    exact q16
  | cons h t ih =>
    simp only [List.map_cons, List.prod_cons, List.foldr_cons]
    exact q19 (q20 h) ih

private lemma q22 (p : Polynomial ℚ) :
    q0 (p.map (algebraMap ℚ ℝ)) 6 =
      (((q14 p).2.1 ^ 2 - (q14 p).1 * (q14 p).2.2 : ℚ) : ℝ) := by
  have h0 : (p.map (algebraMap ℚ ℝ)).eval 6 = ((p.eval 6 : ℚ) : ℝ) := by
    simpa using (Polynomial.eval_map_apply (f := algebraMap ℚ ℝ) (p := p) (x := (6 : ℚ)))
  have h1 : (p.map (algebraMap ℚ ℝ)).derivative.eval 6 = ((p.derivative.eval 6 : ℚ) : ℝ) := by
    rw [Polynomial.derivative_map]
    simpa using (Polynomial.eval_map_apply (f := algebraMap ℚ ℝ) (p := p.derivative) (x := (6 : ℚ)))
  have h2 : (p.map (algebraMap ℚ ℝ)).derivative.derivative.eval 6 =
      ((p.derivative.derivative.eval 6 : ℚ) : ℝ) := by
    rw [Polynomial.derivative_map, Polynomial.derivative_map]
    simpa using
      (Polynomial.eval_map_apply (f := algebraMap ℚ ℝ) (p := p.derivative.derivative) (x := (6 : ℚ)))
  simp only [q0, q14, h0, h1, h2]
  push_cast
  rfl

/-! ## Section 3: Young's lattice covering relation and `dim` recurrence -/

private lemma q23 {μ ν : YoungDiagram} :
    μ ⋖ ν ↔ μ ≤ ν ∧ ν.card = μ.card + 1 := by
  constructor
  · intro hcov
    have hlt : μ < ν := hcov.lt
    have hsub : μ.cells ⊂ ν.cells := YoungDiagram.cells_ssubset_iff.mpr hlt
    have hne : (ν.cells \ μ.cells).Nonempty := Finset.sdiff_nonempty.mpr hsub.not_subset
    obtain ⟨b, hbS, hbmin⟩ :=
      Finset.exists_min_image (ν.cells \ μ.cells) (fun c : ℕ × ℕ => c.1 + c.2) hne
    have hbν : b ∈ ν.cells := (Finset.mem_sdiff.mp hbS).1
    have hbμ : b ∉ μ.cells := (Finset.mem_sdiff.mp hbS).2
    let ρ : YoungDiagram :=
      { cells := insert b μ.cells
        isLowerSet := by
          intro x y hyx hx
          rw [Finset.mem_coe, Finset.mem_insert] at hx ⊢
          rcases hx with hxb | hxμ
          · subst hxb
            by_cases hxy : y = x
            · exact Or.inl hxy
            · right
              have hyν : y ∈ ν.cells := ν.isLowerSet hyx hbν
              by_contra hyμ
              have hyS : y ∈ ν.cells \ μ.cells := Finset.mem_sdiff.mpr ⟨hyν, hyμ⟩
              have hle := hbmin y hyS
              have h1 : y.1 ≤ x.1 := hyx.1
              have h2 : y.2 ≤ x.2 := hyx.2
              have hlt_sum : y.1 + y.2 < x.1 + x.2 := by
                rcases eq_or_lt_of_le h1 with h1' | h1'
                · rcases eq_or_lt_of_le h2 with h2' | h2'
                  · exact absurd (Prod.ext h1' h2') hxy
                  · omega
                · omega
              omega
          · exact Or.inr (μ.isLowerSet hyx hxμ) }
    have hμρ : μ < ρ := by
      rw [← YoungDiagram.cells_ssubset_iff]
      exact Finset.ssubset_insert hbμ
    have hρν : ρ ≤ ν := by
      rw [← YoungDiagram.cells_subset_iff]
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hcμ
      · exact hbν
      · exact hlt.le hcμ
    have heq : ρ = ν := by
      rcases eq_or_lt_of_le hρν with h | h
      · exact h
      · exact absurd h (hcov.2 hμρ)
    refine ⟨hlt.le, ?_⟩
    rw [← heq]
    simp [YoungDiagram.card, ρ, Finset.card_insert_of_notMem hbμ]
  · rintro ⟨hle, hcard⟩
    refine ⟨lt_of_le_of_ne hle (fun h => by subst h; omega), ?_⟩
    intro ρ hμρ hρν
    have h1 : μ.card < ρ.card :=
      Finset.card_lt_card (YoungDiagram.cells_ssubset_iff.mpr hμρ)
    have h2 : ρ.card < ν.card :=
      Finset.card_lt_card (YoungDiagram.cells_ssubset_iff.mpr hρν)
    omega

private lemma q24 {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ) :
    c.1 < μ.card ∧ c.2 < μ.card := by
  constructor
  · have hsub : (Finset.range (c.1 + 1) ×ˢ ({0} : Finset ℕ)) ⊆ μ.cells := by
      intro x hx
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_singleton] at hx
      exact μ.up_left_mem (Nat.lt_succ_iff.mp hx.1) (by omega) (by simpa [hx.2] using hc)
    have hcard := Finset.card_le_card hsub
    simp only [Finset.card_product, Finset.card_range, Finset.card_singleton, mul_one] at hcard
    exact hcard
  · have hsub : (({0} : Finset ℕ) ×ˢ Finset.range (c.2 + 1)) ⊆ μ.cells := by
      intro x hx
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_singleton] at hx
      exact μ.up_left_mem (by omega) (Nat.lt_succ_iff.mp hx.2) (by simpa [hx.1] using hc)
    have hcard := Finset.card_le_card hsub
    simp only [Finset.card_product, Finset.card_range, Finset.card_singleton, one_mul] at hcard
    exact hcard

private lemma q25 (n : ℕ) : Finite {μ : YoungDiagram // μ.card = n} := by
  refine Finite.of_injective
    (fun μ : {μ : YoungDiagram // μ.card = n} =>
      (⟨μ.1.cells, Finset.mem_powerset.mpr fun c hc => by
        have hlt := q24 hc
        rw [μ.2] at hlt
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hlt.1, Finset.mem_range.mpr hlt.2⟩⟩ :
        {s : Finset (ℕ × ℕ) // s ∈ (Finset.range n ×ˢ Finset.range n).powerset})) ?_
  intro μ₁ μ₂ h
  ext1
  exact YoungDiagram.ext (congrArg Subtype.val h)

private lemma q26 (μ : YoungDiagram) : Finite {ν : YoungDiagram // ν ≤ μ} := by
  refine Finite.of_injective
    (fun ν : {ν : YoungDiagram // ν ≤ μ} =>
      (⟨ν.1.cells, Finset.mem_powerset.mpr ν.2⟩ : {s : Finset (ℕ × ℕ) // s ∈ μ.cells.powerset})) ?_
  intro ν₁ ν₂ h
  ext1
  exact YoungDiagram.ext (congrArg Subtype.val h)

private lemma q27 (μ : YoungDiagram) : Finite {ν : YoungDiagram // ν ⋖ μ} := by
  have : Finite {ν : YoungDiagram // ν ≤ μ} := q26 μ
  refine Finite.of_injective
    (fun ν : {ν : YoungDiagram // ν ⋖ μ} => (⟨ν.1, ν.2.le⟩ : {ν : YoungDiagram // ν ≤ μ})) ?_
  intro a b h
  exact Subtype.ext (congrArg (Subtype.val : {ν : YoungDiagram // ν ≤ μ} → YoungDiagram) h)

private lemma q28 {μ : YoungDiagram} (c : SaturatedChain μ) : Monotone c.1 := by
  intro i j hij
  have haux : ∀ d : ℕ, ∀ j' : Fin (μ.card + 1), j'.1 = i.1 + d → c.1 i ≤ c.1 j' := by
    intro d
    induction d with
    | zero =>
      intro j' hj'
      have : i = j' := Fin.ext (by omega)
      subst this
      exact le_refl _
    | succ d ih =>
      intro j' hj'
      let k : Fin μ.card := ⟨j'.1 - 1, by omega⟩
      have hk1 : k.castSucc.1 = i.1 + d := by simp [k]; omega
      have hk2 : k.succ = j' := Fin.ext (by simp [k]; omega)
      calc c.1 i ≤ c.1 k.castSucc := ih k.castSucc hk1
        _ ≤ c.1 k.succ := (c.2.2.2 k).le
        _ = c.1 j' := by rw [hk2]
  exact haux (j.1 - i.1) j (by omega)

private lemma q29 (μ : YoungDiagram) : Finite (SaturatedChain μ) := by
  have : Finite {ν : YoungDiagram // ν ≤ μ} := q26 μ
  refine Finite.of_injective
    (fun c : SaturatedChain μ =>
      fun i : Fin (μ.card + 1) =>
        (⟨c.1 i, (q28 c (Fin.le_last i)).trans_eq c.2.2.1⟩ :
          {ν : YoungDiagram // ν ≤ μ})) ?_
  intro c₁ c₂ h
  apply Subtype.ext
  funext i
  exact congrArg Subtype.val (congrFun h i)

private lemma q30 : (⊥ : YoungDiagram).card = 0 := rfl

private lemma q31 : dim ⊥ = 1 := by
  have huniq : Unique (SaturatedChain ⊥) :=
    { default := ⟨fun _ => ⊥, rfl, rfl, fun k => by
        have hk : k.1 < 0 := by simpa [q30] using k.2
        omega⟩
      uniq := fun c => by
        apply Subtype.ext
        funext i
        have hi_lt : i.1 < 1 := by simpa [q30] using i.2
        have hi : i = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
        subst hi
        exact c.2.1 }
  simp [dim]

private lemma q32 (μ : YoungDiagram) (hμ : 0 < μ.card) :
    dim μ = ∑ᶠ ν : {ν : YoungDiagram // ν ⋖ μ}, dim ν.1 := by
  have hfin_cov : Finite {ν : YoungDiagram // ν ⋖ μ} := q27 μ
  let _ : Fintype {ν : YoungDiagram // ν ⋖ μ} := Fintype.ofFinite _
  have hfin_fib : ∀ ν : {ν : YoungDiagram // ν ⋖ μ}, Finite (SaturatedChain ν.1) :=
    fun ν => q29 ν.1
  let e : SaturatedChain μ ≃ Σ ν : {ν : YoungDiagram // ν ⋖ μ}, SaturatedChain ν.1 :=
    { toFun := fun c =>
        let kLast : Fin μ.card := ⟨μ.card - 1, by omega⟩
        let ν : YoungDiagram := c.1 kLast.castSucc
        have hcov : ν ⋖ μ := by
          have hk2 : kLast.succ = Fin.last μ.card := Fin.ext (by simp [kLast, Fin.last]; omega)
          have hstep : c.1 kLast.castSucc ⋖ c.1 kLast.succ := c.2.2.2 kLast
          rw [hk2, c.2.2.1] at hstep
          exact hstep
        have hcard : ν.card = μ.card - 1 := by
          have := (q23.mp hcov).2
          omega
        ⟨⟨ν, hcov⟩,
          ⟨fun i => c.1 ⟨i.1, by have := i.2; dsimp only at this; omega⟩,
            c.2.1,
            by
              have : (⟨(Fin.last ν.card).1, by simp [Fin.last]; omega⟩ : Fin (μ.card + 1)) =
                  kLast.castSucc :=
                Fin.ext (by simp [Fin.last, kLast, hcard])
              exact congrArg c.1 this,
            fun k => c.2.2.2 ⟨k.1, by have := k.2; dsimp only at this; omega⟩⟩⟩
      invFun := fun ⟨v, c'⟩ =>
        have hcard : v.1.card = μ.card - 1 := by
          have := (q23.mp v.2).2
          omega
        ⟨fun i => if hi : i.1 < μ.card then c'.1 ⟨i.1, by omega⟩ else μ,
          by simp [hμ, c'.2.1],
          by simp [Fin.last],
          fun k => by
            have hk : k.1 < μ.card := k.2
            by_cases hk1 : k.1 + 1 < μ.card
            · simp only [Fin.val_castSucc, Fin.val_succ, hk, hk1, ↓reduceDIte]
              exact c'.2.2.2 ⟨k.1, by omega⟩
            · have hkeq : k.1 = v.1.card := by omega
              simp only [Fin.val_castSucc, Fin.val_succ, hk, hk1, ↓reduceDIte]
              have hlast : (⟨k.1, by omega⟩ : Fin (v.1.card + 1)) = Fin.last v.1.card :=
                Fin.ext (by simp [Fin.last, hkeq])
              rw [hlast, c'.2.2.1]
              exact v.2⟩
      left_inv := fun c => by
        apply Subtype.ext
        funext i
        by_cases hi : i.1 < μ.card
        · simp [hi]
        · have heq : i = Fin.last μ.card := Fin.ext (by simp [Fin.last]; omega)
          simp [heq, c.2.2.1]
      right_inv := fun ⟨v, c'⟩ => by
        have hcard : v.1.card = μ.card - 1 := by
          have := (q23.mp v.2).2
          omega
        have hlt : μ.card - 1 < μ.card := by omega
        have hfirst : (if hi : μ.card - 1 < μ.card then c'.1 ⟨μ.card - 1, by omega⟩ else μ) = v.1 := by
          rw [dif_pos hlt]
          have : (⟨μ.card - 1, by omega⟩ : Fin (v.1.card + 1)) = Fin.last v.1.card :=
            Fin.ext (by simp [Fin.last, hcard])
          rw [this, c'.2.2.1]
        refine Sigma.ext (Subtype.ext hfirst) ?_
        have hheq : ∀ {a b : {ν : YoungDiagram // ν ⋖ μ}} (_ : a = b)
            (x : SaturatedChain a.1) (y : SaturatedChain b.1),
            (∀ (i : ℕ) (ha : i < a.1.card + 1) (hb : i < b.1.card + 1), x.1 ⟨i, ha⟩ = y.1 ⟨i, hb⟩) →
            HEq x y := by
          rintro a _ rfl x y h
          rw [heq_eq_eq]
          apply Subtype.ext
          funext i
          exact h i.1 i.2 i.2
        refine hheq (Subtype.ext hfirst) _ _ fun i ha hb => ?_
        dsimp only at hb ⊢
        have hi : i < μ.card := by omega
        rw [dif_pos hi] }
  rw [dim, Nat.card_congr e, Nat.card_sigma, finsum_eq_sum_of_fintype]
  rfl

/-! ## Section 4: Computable partition lists, predecessors, and DP table -/

private lemma q33 : ([] : List ℕ).SortedGE :=
  List.sortedGE_iff_pairwise.mpr List.Pairwise.nil

private lemma q34 (a : ℕ) : [a].SortedGE :=
  List.sortedGE_iff_pairwise.mpr (List.pairwise_singleton _ a)

private lemma q35 {a : ℕ} {l : List ℕ} :
    (a :: l).SortedGE ↔ (∀ b ∈ l, b ≤ a) ∧ l.SortedGE := by
  simp only [List.sortedGE_iff_pairwise, List.pairwise_cons, ge_iff_le]

private def q36 (w : List ℕ) : Prop :=
  w.SortedGE ∧ ∀ x ∈ w, 0 < x

private lemma q37 (w : List ℕ) :
    (YoungDiagram.cellsOfRowLens w).card = w.sum := by
  induction w with
  | nil => simp [YoungDiagram.cellsOfRowLens]
  | cons a ws ih =>
    rw [YoungDiagram.cellsOfRowLens, Finset.card_union_of_disjoint, Finset.card_product,
      Finset.card_singleton, Finset.card_range, one_mul, Finset.card_map, ih, List.sum_cons]
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_range] at hc1
    simp only [Finset.mem_map] at hc2
    rcases hc2 with ⟨x, _, hx⟩
    have hfst : x.1 + 1 = c.1 := congrArg Prod.fst hx
    omega

private lemma q38 (w : List ℕ) (hw : w.SortedGE) :
    (YoungDiagram.ofRowLens w hw).card = w.sum :=
  q37 w

private lemma q39 {w : List ℕ} {hw : w.SortedGE} {c : ℕ × ℕ} :
    c ∈ YoungDiagram.ofRowLens w hw ↔ c.2 < w.getD c.1 0 := by
  rw [YoungDiagram.mem_ofRowLens]
  by_cases h : c.1 < w.length
  · simp [h]
  · simp [h]

private lemma q40 {u w : List ℕ} {hu : u.SortedGE} {hw : w.SortedGE} :
    YoungDiagram.ofRowLens u hu ≤ YoungDiagram.ofRowLens w hw ↔
      ∀ i : ℕ, u.getD i 0 ≤ w.getD i 0 := by
  constructor
  · intro hle i
    by_contra hlt
    push Not at hlt
    have hmem : (i, w.getD i 0) ∈ YoungDiagram.ofRowLens u hu :=
      q39.mpr hlt
    have hmem2 := hle hmem
    have hlt2 := q39.mp hmem2
    simp only at hlt2
    omega
  · intro hle c hc
    rw [q39] at hc ⊢
    exact lt_of_lt_of_le hc (hle c.1)

private lemma q41 (u w : List ℕ) (hle : ∀ i, u.getD i 0 ≤ w.getD i 0) :
    u.sum ≤ w.sum := by
  induction u generalizing w with
  | nil => simp
  | cons a us ih =>
    cases w with
    | nil =>
      have h0 : a ≤ 0 := by simpa using hle 0
      have hrest : us.sum ≤ 0 := by simpa using ih [] (fun i => by simpa using hle (i + 1))
      simp only [List.sum_cons, List.sum_nil]
      omega
    | cons b ws =>
      have h0 : a ≤ b := by simpa using hle 0
      have hrest : us.sum ≤ ws.sum := ih ws (fun i => by simpa using hle (i + 1))
      simp only [List.sum_cons]
      omega

private lemma q42 {u w : List ℕ}
    (hu : ∀ x ∈ u, 0 < x) (hw : ∀ x ∈ w, 0 < x)
    (hle : ∀ i, u.getD i 0 ≤ w.getD i 0) (hsum : u.sum = w.sum) :
    u = w := by
  induction u generalizing w with
  | nil =>
    cases w with
    | nil => rfl
    | cons b ws =>
      have hb : 0 < b := hw b (by simp)
      simp at hsum
      omega
  | cons a us ih =>
    cases w with
    | nil =>
      have ha : 0 < a := hu a (by simp)
      simp at hsum
      omega
    | cons b ws =>
      have h0 : a ≤ b := by simpa using hle 0
      have hrest_le : ∀ i, us.getD i 0 ≤ ws.getD i 0 := fun i => by simpa using hle (i + 1)
      have hrest_sum : us.sum ≤ ws.sum := q41 us ws hrest_le
      simp only [List.sum_cons] at hsum
      have hab : a = b := by omega
      have hussum : us.sum = ws.sum := by omega
      rw [hab, ih (fun x hx => hu x (List.mem_cons_of_mem a hx))
        (fun x hx => hw x (List.mem_cons_of_mem b hx)) hrest_le hussum]

/-- Structurally recursive partition generator (with fuel `f`), reducing definitionally in `decide`. -/
private def q43 : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, 0, _ => [[]]
  | 0, _ + 1, _ => []
  | _ + 1, 0, _ => [[]]
  | _ + 1, _ + 1, 0 => []
  | f + 1, n + 1, m + 1 =>
    (if m + 1 ≤ n + 1 then (q43 f (n + 1 - (m + 1)) (m + 1)).map ((m + 1) :: ·) else []) ++
    q43 f (n + 1) m

private lemma q44 (f n m : ℕ) (hf : n + m ≤ f) (w : List ℕ) :
    w ∈ q43 f n m ↔
      q36 w ∧ (∀ x ∈ w, x ≤ m) ∧ w.sum = n := by
  induction f generalizing n m w with
  | zero =>
    have hn : n = 0 := by omega
    subst hn
    simp only [q43, List.mem_singleton, q36]
    constructor
    · rintro rfl
      exact ⟨⟨q33, by simp⟩, by simp, rfl⟩
    · rintro ⟨⟨_, hpos⟩, _, hsum⟩
      cases w with
      | nil => rfl
      | cons a ws =>
        have := hpos a (by simp)
        simp at hsum
        omega
  | succ f ih =>
    cases n with
    | zero =>
      simp only [q43, List.mem_singleton, q36]
      constructor
      · rintro rfl
        exact ⟨⟨q33, by simp⟩, by simp, rfl⟩
      · rintro ⟨⟨_, hpos⟩, _, hsum⟩
        cases w with
        | nil => rfl
        | cons a ws =>
          have := hpos a (by simp)
          simp at hsum
          omega
    | succ n =>
      cases m with
      | zero =>
        simp only [q43, List.not_mem_nil, false_iff, not_and, q36]
        intro ⟨_, hpos⟩ hle hsum
        cases w with
        | nil => simp at hsum
        | cons a ws =>
          have h1 := hpos a (by simp)
          have h2 := hle a (by simp)
          omega
      | succ m =>
        rw [q43, List.mem_append]
        constructor
        · intro hmem
          rcases hmem with h1 | h2
          · split_ifs at h1 with hle
            · rw [List.mem_map] at h1
              rcases h1 with ⟨ws, hws, rfl⟩
              have ⟨⟨hsort, hpos⟩, hbound, hsum⟩ :=
                (ih (n + 1 - (m + 1)) (m + 1) (by omega) ws).mp hws
              refine ⟨⟨q35.mpr ⟨fun y hy => hbound y hy, hsort⟩, ?_⟩, ?_, ?_⟩
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | hx'
                · omega
                · exact hpos x hx'
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact le_refl _
                · exact hbound x hx'
              · simp only [List.sum_cons, hsum]; omega
            · simp at h1
          · have ⟨hpart, hbound, hsum⟩ := (ih (n + 1) m (by omega) w).mp h2
            exact ⟨hpart, fun x hx => (hbound x hx).trans (Nat.le_succ m), hsum⟩
        · rintro ⟨⟨hsort, hpos⟩, hbound, hsum⟩
          cases w with
          | nil => simp at hsum
          | cons a ws =>
            have ha_le : a ≤ m + 1 := hbound a (by simp)
            rcases eq_or_lt_of_le ha_le with rfl | ha_lt
            · left
              have hle : m + 1 ≤ n + 1 := by simp at hsum; omega
              rw [if_pos hle, List.mem_map]
              refine ⟨ws, (ih (n + 1 - (m + 1)) (m + 1) (by omega) ws).mpr ⟨⟨?_, ?_⟩, ?_, ?_⟩, rfl⟩
              · exact (q35.mp hsort).2
              · exact fun x hx => hpos x (List.mem_cons_of_mem _ hx)
              · exact fun x hx => (q35.mp hsort).1 x hx
              · simp at hsum; omega
            · right
              refine (ih (n + 1) m (by omega) (a :: ws)).mpr ⟨⟨hsort, hpos⟩, ?_, hsum⟩
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · omega
              · have hx_le_a : x ≤ a := (q35.mp hsort).1 x hx'
                omega

private lemma q45 (f n m : ℕ) (hf : n + m ≤ f) : (q43 f n m).Nodup := by
  induction f generalizing n m with
  | zero =>
    cases n <;> simp [q43]
  | succ f ih =>
    cases n with
    | zero => simp [q43]
    | succ n =>
      cases m with
      | zero => simp [q43]
      | succ m =>
        rw [q43, List.nodup_append]
        refine ⟨?_, ih (n + 1) m (by omega), ?_⟩
        · split_ifs with hle
          · exact (ih (n + 1 - (m + 1)) (m + 1) (by omega)).map (fun _ _ h => (List.cons.inj h).2)
          · exact List.nodup_nil
        · intro w₁ hw₁ w₂ hw₂ heq
          subst heq
          split_ifs at hw₁ with hle
          · rw [List.mem_map] at hw₁
            rcases hw₁ with ⟨ws, _, rfl⟩
            have hbound := ((q44 f (n + 1) m (by omega) ((m + 1) :: ws)).mp hw₂).2.1
            have := hbound (m + 1) (by simp)
            omega
          · simp at hw₁

private def q46 (n : ℕ) : List (List ℕ) :=
  q43 (2 * n) n n

private lemma q47 (n : ℕ) (w : List ℕ) :
    w ∈ q46 n ↔ q36 w ∧ w.sum = n := by
  rw [q46, q44 (2 * n) n n (by omega)]
  constructor
  · rintro ⟨hp, _, hs⟩; exact ⟨hp, hs⟩
  · rintro ⟨hp, hs⟩
    refine ⟨hp, fun x hx => ?_, hs⟩
    rw [← hs]
    exact List.le_sum_of_mem hx

private lemma q48 (n : ℕ) : (q46 n).Nodup :=
  q45 (2 * n) n n (by omega)

private def q49 : List ℕ → List (List ℕ)
  | [] => []
  | [a] => if a ≤ 1 then [[]] else [[a - 1]]
  | a :: b :: rest =>
    (if b < a then [(a - 1) :: b :: rest] else []) ++
    (q49 (b :: rest)).map (a :: ·)

private lemma q50 {w : List ℕ} (hw : q36 w) (u : List ℕ) :
    u ∈ q49 w ↔
      q36 u ∧ (∀ i, u.getD i 0 ≤ w.getD i 0) ∧ u.sum + 1 = w.sum := by
  induction w generalizing u with
  | nil =>
    simp [q49]
  | cons a rest ih =>
    cases rest with
    | nil =>
      have ha : 0 < a := hw.2 a (by simp)
      simp only [q49]
      split_ifs with ha1
      · have haeq : a = 1 := by omega
        subst haeq
        simp only [List.mem_singleton, List.sum_cons, List.sum_nil, add_zero]
        constructor
        · rintro rfl
          exact ⟨⟨q33, fun _ h => by simp at h⟩, fun i => by cases i <;> simp, rfl⟩
        · rintro ⟨hu, _, hsum⟩
          cases u with
          | nil => rfl
          | cons c us =>
            have hc := hu.2 c (by simp)
            simp at hsum
            omega
      · simp only [List.mem_singleton, List.sum_cons, List.sum_nil, add_zero]
        constructor
        · rintro rfl
          refine ⟨⟨q34 _, fun x hx => ?_⟩, fun i => ?_, by simp; omega⟩
          · simp at hx; omega
          · cases i with
            | zero => simp
            | succ _ => simp
        · rintro ⟨hu, hle, hsum⟩
          cases u with
          | nil => simp at hsum; omega
          | cons c us =>
            cases us with
            | nil =>
              simp at hsum
              congr 1; omega
            | cons d us' =>
              have hd := hu.2 d (by simp)
              have h1 := hle 1
              simp at h1
              omega
    | cons b rest' =>
      have hbrest : q36 (b :: rest') :=
        ⟨(q35.mp hw.1).2, fun x hx => hw.2 x (List.mem_cons_of_mem a hx)⟩
      have ha_ge_b : b ≤ a := (q35.mp hw.1).1 b (by simp)
      have hb_pos : 0 < b := hbrest.2 b (by simp)
      rw [q49, List.mem_append]
      constructor
      · intro hmem
        rcases hmem with h1 | h2
        · split_ifs at h1 with hba
          · rw [List.mem_singleton] at h1
            subst h1
            refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
            · refine q35.mpr ⟨fun y hy => ?_, hbrest.1⟩
              rcases List.mem_cons.mp hy with rfl | hy'
              · omega
              · have hyb : y ≤ b := (q35.mp hbrest.1).1 y hy'
                omega
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · omega
              · exact hbrest.2 x hx'
            · intro i
              cases i with
              | zero => simp
              | succ _ => simp
            · simp only [List.sum_cons]; omega
          · simp at h1
        · rw [List.mem_map] at h2
          rcases h2 with ⟨us, hus, rfl⟩
          have ⟨hus_part, hus_le, hus_sum⟩ := (ih hbrest us).mp hus
          refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
          · refine q35.mpr ⟨fun y hy => ?_, hus_part.1⟩
            have hy_mem : ∃ i, us.getD i 0 = y := by
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
              exact ⟨i, by simp [hi]⟩
            rcases hy_mem with ⟨i, rfl⟩
            have h1 := hus_le i
            have h2 : (b :: rest').getD i 0 ≤ a := by
              by_cases hi : i < (b :: rest').length
              · rw [List.getD_eq_getElem _ _ hi]
                exact (q35.mp hw.1).1 _ (List.getElem_mem hi)
              · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
                omega
            exact h1.trans h2
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · omega
            · exact hus_part.2 x hx'
          · intro i; cases i with
            | zero => simp
            | succ j => simpa using hus_le j
          · simp only [List.sum_cons] at hus_sum ⊢; omega
      · rintro ⟨hu_part, hle, hsum⟩
        cases u with
        | nil =>
          simp only [List.sum_nil, List.sum_cons] at hsum
          omega
        | cons c us =>
          have hc_le : c ≤ a := by simpa using hle 0
          have hus_le : ∀ i, us.getD i 0 ≤ (b :: rest').getD i 0 := fun i => by
            simpa using hle (i + 1)
          have hus_sum_le : us.sum ≤ (b :: rest').sum :=
            q41 us (b :: rest') hus_le
          simp only [List.sum_cons] at hsum hus_sum_le
          rcases eq_or_lt_of_le hc_le with rfl | hc_lt
          · right
            rw [List.mem_map]
            refine ⟨us, (ih hbrest us).mpr ⟨⟨(q35.mp hu_part.1).2,
              fun x hx => hu_part.2 x (List.mem_cons_of_mem _ hx)⟩, hus_le, ?_⟩, rfl⟩
            simp only [List.sum_cons]
            omega
          · left
            have hceq : c = a - 1 := by omega
            have hussum : us.sum = (b :: rest').sum := by simp only [List.sum_cons]; omega
            have hus_eq : us = b :: rest' :=
              q42
                (fun x hx => hu_part.2 x (List.mem_cons_of_mem _ hx))
                hbrest.2 hus_le hussum
            subst hus_eq
            have hbc : b ≤ c := (q35.mp hu_part.1).1 b (by simp)
            have hba : b < a := by omega
            rw [if_pos hba, List.mem_singleton, hceq]

private lemma q51 {w : List ℕ} (hw : q36 w) : (q49 w).Nodup := by
  induction w with
  | nil => simp [q49]
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [q49]
      split_ifs <;> simp
    | cons b rest' =>
      have hbrest : q36 (b :: rest') :=
        ⟨(q35.mp hw.1).2, fun x hx => hw.2 x (List.mem_cons_of_mem a hx)⟩
      rw [q49, List.nodup_append]
      refine ⟨?_, (ih hbrest).map (fun _ _ h => (List.cons.inj h).2), ?_⟩
      · split_ifs <;> simp
      · intro u₁ hu₁ u₂ hu₂ heq
        subst heq
        split_ifs at hu₁ with hba
        · rw [List.mem_singleton] at hu₁
          subst hu₁
          rw [List.mem_map] at hu₂
          rcases hu₂ with ⟨_, _, hcons⟩
          have h0 := (List.cons.inj hcons).1
          omega
        · simp at hu₁

private def q52 (tab : List (List ℕ × ℕ)) (w : List ℕ) : ℕ :=
  match tab with
  | [] => 0
  | (k, v) :: rest => if k = w then v else q52 rest w

private lemma q53 (l : List (List ℕ)) (f : List ℕ → ℕ)
    (w : List ℕ) (hw : w ∈ l) :
    q52 (l.map fun k => (k, f k)) w = f w := by
  induction l with
  | nil => simp at hw
  | cons a t ih =>
    simp only [List.map_cons, q52]
    split_ifs with h
    · subst h; rfl
    · exact ih ((List.mem_cons.mp hw).resolve_left (Ne.symm h))

private def q54 (n : ℕ) (prev : List (List ℕ × ℕ)) : List (List ℕ × ℕ) :=
  (q46 (n + 1)).map fun w =>
    (w, ((q49 w).map (q52 prev)).sum)

private def q55 : ℕ → List (List ℕ × ℕ)
  | 0 => [([], 1)]
  | n + 1 => q54 n (q55 n)

private lemma q56 {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (l : List α) (hl : l.Nodup) (f : α → β) :
    (l.map f).sum = ∑ x : {x : α // x ∈ l}, f x.1 := by
  rw [← List.sum_toFinset _ hl]
  let e : {x : α // x ∈ l.toFinset} ≃ {x : α // x ∈ l} :=
    Equiv.subtypeEquivRight (fun _ => List.mem_toFinset)
  rw [← Finset.sum_coe_sort l.toFinset f]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private lemma q57 (n : ℕ) (w : List ℕ) (hw : q36 w) (hsum : w.sum = n) :
    q52 (q55 n) w = dim (YoungDiagram.ofRowLens w hw.1) := by
  induction n generalizing w with
  | zero =>
    have hw_nil : w = [] := by
      cases w with
      | nil => rfl
      | cons a ws =>
        have := hw.2 a (by simp)
        simp at hsum
        omega
    subst hw_nil
    have hbot : YoungDiagram.ofRowLens [] hw.1 = ⊥ := by
      ext c
      simp [YoungDiagram.mem_ofRowLens]
    rw [hbot, q31]
    rfl
  | succ n ih =>
    have hw_mem : w ∈ q46 (n + 1) := (q47 (n + 1) w).mpr ⟨hw, hsum⟩
    rw [q55, q54, q53 _ _ w hw_mem]
    let μ := YoungDiagram.ofRowLens w hw.1
    have hμcard : μ.card = n + 1 := (q38 w hw.1).trans hsum
    rw [q32 μ (by omega)]
    have hfin_cov : Finite {ν : YoungDiagram // ν ⋖ μ} := q27 μ
    let _ : Fintype {ν : YoungDiagram // ν ⋖ μ} := Fintype.ofFinite _
    rw [finsum_eq_sum_of_fintype]
    let toPred : {u : List ℕ // u ∈ q49 w} → {ν : YoungDiagram // ν ⋖ μ} := fun u =>
      have hu := (q50 hw u.1).mp u.2
      ⟨YoungDiagram.ofRowLens u.1 hu.1.1,
        q23.mpr
          ⟨q40.mpr hu.2.1,
           by rw [q38 u.1 hu.1.1, q38 w hw.1]; omega⟩⟩
    have hbij : Function.Bijective toPred := by
      constructor
      · intro u₁ u₂ heq
        have h1 := (q50 hw u₁.1).mp u₁.2
        have h2 := (q50 hw u₂.1).mp u₂.2
        apply Subtype.ext
        have hrow := congrArg YoungDiagram.rowLens (congrArg Subtype.val heq)
        dsimp only [toPred] at hrow
        simpa [YoungDiagram.rowLens_ofRowLens_eq_self h1.1.2,
          YoungDiagram.rowLens_ofRowLens_eq_self h2.1.2] using hrow
      · intro ⟨ν, hν⟩
        have hcov := q23.mp hν
        let u := ν.rowLens
        have hu_part : q36 u := ⟨ν.rowLens_sorted, ν.pos_of_mem_rowLens⟩
        have hνeq : YoungDiagram.ofRowLens u hu_part.1 = ν := YoungDiagram.ofRowLens_to_rowLens_eq_self
        have hle : ∀ i, u.getD i 0 ≤ w.getD i 0 :=
          q40.mp (by rw [hνeq]; exact hcov.1)
        have husum : u.sum + 1 = w.sum := by
          have := hcov.2
          rw [← q38 u hu_part.1, hνeq, q38 w hw.1] at *
          omega
        have hu_mem : u ∈ q49 w := (q50 hw u).mpr ⟨hu_part, hle, husum⟩
        exact ⟨⟨u, hu_mem⟩, Subtype.ext hνeq⟩
    rw [q56 (q49 w) (q51 hw)]
    refine Fintype.sum_bijective toPred hbij _ _ fun u => ?_
    have hu' := (q50 hw u.1).mp u.2
    exact ih u.1 hu'.1 (by omega)

/-! ## Section 5: Computable hook lengths and 2-jet of `hookPoly` -/

private def q58 (w : List ℕ) (i j : ℕ) : ℕ :=
  (w.getD i 0 - j) + (w.countP (fun r => j < r) - i) - 1

private lemma q59 {w : List ℕ} (hw : q36 w) (i : ℕ) :
    (YoungDiagram.ofRowLens w hw.1).rowLen i = w.getD i 0 := by
  by_cases hi : i < w.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact YoungDiagram.rowLen_ofRowLens ⟨i, hi⟩
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
    rw [YoungDiagram.rowLen, Nat.find_eq_zero]
    simp [YoungDiagram.mem_ofRowLens, hi]

private lemma q60 {w : List ℕ} (hw : q36 w) (j : ℕ) :
    (YoungDiagram.ofRowLens w hw.1).colLen j = w.countP (fun r => j < r) := by
  have hcount_lt : ∀ i : ℕ, (i < w.countP (fun r => j < r)) ↔ ∃ h : i < w.length, j < w[i] := by
    intro i
    induction w generalizing i with
    | nil => simp
    | cons a ws ih =>
      have hws : q36 ws :=
        ⟨(q35.mp hw.1).2, fun x hx => hw.2 x (List.mem_cons_of_mem a hx)⟩
      by_cases hja : j < a
      · simp only [List.countP_cons, decide_eq_true hja, ↓reduceIte]
        cases i with
        | zero => simp [hja]
        | succ i' =>
          simp only [Nat.succ_lt_succ_iff, List.length_cons, List.getElem_cons_succ]
          exact ih hws i'
      · have hzero : ws.countP (fun r => j < r) = 0 := by
          rw [List.countP_eq_zero]
          intro r hr
          have hra : r ≤ a := (q35.mp hw.1).1 r hr
          simp; omega
        simp only [List.countP_cons, decide_eq_false hja, Bool.false_eq_true, ↓reduceIte,
          hzero, add_zero]
        constructor
        · intro hlt; omega
        · rintro ⟨hi, hlt⟩
          cases i with
          | zero => simp at hlt; omega
          | succ i' =>
            have hi' : i' < ws.length := by simpa using hi
            have hmem : ws[i'] ∈ ws := List.getElem_mem hi'
            have hra : ws[i'] ≤ a := (q35.mp hw.1).1 _ hmem
            simp only [List.getElem_cons_succ] at hlt; omega
  rw [YoungDiagram.colLen, Nat.find_eq_iff]
  refine ⟨?_, fun m hm => ?_⟩
  · simp only [YoungDiagram.mem_cells, YoungDiagram.mem_ofRowLens]
    rw [← hcount_lt]
    exact lt_irrefl _
  · simp only [YoungDiagram.mem_cells, YoungDiagram.mem_ofRowLens, not_not]
    exact (hcount_lt m).mp hm

private lemma q61 (μ : YoungDiagram) (b : ℕ × ℕ) (hb : b ∈ μ) :
    hookLength μ b = (μ.rowLen b.1 - b.2) + (μ.colLen b.2 - b.1) - 1 := by
  let A : Finset (ℕ × ℕ) := {b.1} ×ˢ Finset.Ico b.2 (μ.rowLen b.1)
  let B : Finset (ℕ × ℕ) := Finset.Ico b.1 (μ.colLen b.2) ×ˢ {b.2}
  have hfilt : (μ.cells.filter fun c => (c.1 = b.1 ∧ b.2 ≤ c.2) ∨ (c.2 = b.2 ∧ b.1 ≤ c.1)) =
      A ∪ B := by
    ext ⟨r, s⟩
    simp only [Finset.mem_filter, YoungDiagram.mem_cells, Finset.mem_union, A, B,
      Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico]
    constructor
    · rintro ⟨hmem, ⟨rfl, hs⟩ | ⟨rfl, hr⟩⟩
      · exact Or.inl ⟨rfl, hs, YoungDiagram.mem_iff_lt_rowLen.mp hmem⟩
      · exact Or.inr ⟨⟨hr, YoungDiagram.mem_iff_lt_colLen.mp hmem⟩, rfl⟩
    · rintro (⟨rfl, hs1, hs2⟩ | ⟨⟨hr1, hr2⟩, rfl⟩)
      · exact ⟨YoungDiagram.mem_iff_lt_rowLen.mpr hs2, Or.inl ⟨rfl, hs1⟩⟩
      · exact ⟨YoungDiagram.mem_iff_lt_colLen.mpr hr2, Or.inr ⟨rfl, hr1⟩⟩
  have hinter : A ∩ B = {b} := by
    ext ⟨r, s⟩
    simp only [Finset.mem_inter, Finset.mem_singleton, A, B, Finset.mem_product, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨rfl, _, _⟩, ⟨_, _⟩, rfl⟩
      exact Prod.ext rfl rfl
    · rintro hEq
      subst hEq
      exact ⟨⟨rfl, le_refl _, YoungDiagram.mem_iff_lt_rowLen.mp hb⟩,
        ⟨le_refl _, YoungDiagram.mem_iff_lt_colLen.mp hb⟩, rfl⟩
  have hcard := Finset.card_union_add_card_inter A B
  rw [hinter, Finset.card_singleton] at hcard
  have hA : A.card = μ.rowLen b.1 - b.2 := by simp [A]
  have hB : B.card = μ.colLen b.2 - b.1 := by simp [B]
  rw [hookLength, hfilt]
  omega

private def q62 (w : List ℕ) (i len : ℕ) : List ℕ :=
  (List.range len).map (q58 w i)

private def q63 (w : List ℕ) (i : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: rest => q62 w i a ++ q63 w (i + 1) rest

private def q64 (w : List ℕ) : List ℕ :=
  q63 w 0 w

private def q65 (i : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | a :: rest => (List.range a).map (i, ·) ++ q65 (i + 1) rest

private lemma q66 (i : ℕ) (ws : List ℕ) (c : ℕ × ℕ) :
    c ∈ q65 i ws ↔ i ≤ c.1 ∧ ∃ h : c.1 - i < ws.length, c.2 < ws[c.1 - i] := by
  induction ws generalizing i with
  | nil => simp [q65]
  | cons a rest ih =>
    rw [q65, List.mem_append, ih (i + 1)]
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro (⟨j, hj, rfl⟩ | ⟨hge, hlen, hlt⟩)
      · exact ⟨le_refl _, ⟨by simp, by simpa⟩⟩
      · have hsub : c.1 - i = (c.1 - (i + 1)) + 1 := by omega
        exact ⟨by omega, ⟨by simp; omega, by simpa [hsub] using hlt⟩⟩
    · rintro ⟨hge, hlen, hlt⟩
      rcases eq_or_lt_of_le hge with rfl | hgt
      · left
        exact ⟨c.2, by simpa using hlt, rfl⟩
      · right
        have hsub : c.1 - i = (c.1 - (i + 1)) + 1 := by omega
        exact ⟨by omega, ⟨by simp at hlen; omega, by simpa [hsub] using hlt⟩⟩

private lemma q67 (i : ℕ) (ws : List ℕ) : (q65 i ws).Nodup := by
  induction ws generalizing i with
  | nil => simp [q65]
  | cons a rest ih =>
    rw [q65, List.nodup_append]
    refine ⟨(List.nodup_range).map (fun _ _ h => (Prod.mk.inj h).2), ih (i + 1), ?_⟩
    intro c₁ hc₁ c₂ hc₂ heq
    subst heq
    simp only [List.mem_map, List.mem_range] at hc₁
    rcases hc₁ with ⟨j, _, rfl⟩
    have := ((q66 (i + 1) rest (i, j)).mp hc₂).1
    omega

private lemma q68 (w : List ℕ) (i : ℕ) (ws : List ℕ) :
    (q65 i ws).map (fun b => q58 w b.1 b.2) = q63 w i ws := by
  induction ws generalizing i with
  | nil => simp [q65, q63]
  | cons a rest ih =>
    simp [q65, q63, q62, List.map_append, List.map_map,
      Function.comp_def, ih]

private def q69 (w : List ℕ) : q6 :=
  (q64 w).foldr (fun (h : ℕ) acc => q12 ((h : ℤ) ^ 2 - 6, -1, 0) acc) q8

private lemma q70 {w : List ℕ} (hw : q36 w) :
    q14 (hookPoly (YoungDiagram.ofRowLens w hw.1)) = q13 (q69 w) := by
  let μ := YoungDiagram.ofRowLens w hw.1
  have hcells : (q65 0 w).toFinset = μ.cells := by
    ext c
    simp only [List.mem_toFinset, q66, Nat.zero_le, Nat.sub_zero, true_and,
      YoungDiagram.mem_cells, YoungDiagram.mem_ofRowLens, μ]
  have hprod : hookPoly μ =
      ((q64 w).map fun h : ℕ => Polynomial.C ((h : ℚ) ^ 2) - Polynomial.X).prod := by
    rw [hookPoly, ← hcells, List.prod_toFinset _ (q67 0 w)]
    rw [q64, ← q68 w 0 w, List.map_map]
    congr 1
    refine List.map_congr_left fun b hb => ?_
    have hbμ : b ∈ μ := by
      rw [← YoungDiagram.mem_cells, ← hcells, List.mem_toFinset]
      exact hb
    simp only [Function.comp_apply]
    rw [q61 μ b hbμ, q59 hw, q60 hw]
    rfl
  rw [hprod]
  exact q21 (q64 w)

/-! ## Section 6: Exact 2-jet of `10! * plancherelExpectation 10` at `x = 6` -/

private def q71 (n : ℕ) : q6 :=
  ((q55 n).map fun p => q11 ((p.2 : ℤ) ^ 2) (q69 p.1)).foldr q10 q9

private lemma q72 {α : Type*} (l : List α) (f : α → Polynomial ℚ) (g : α → q6)
    (h : ∀ x ∈ l, q14 (f x) = q13 (g x)) :
    q14 (l.map f).sum = q13 ((l.map g).foldr q10 q9) := by
  induction l with
  | nil => simp [q15]
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.foldr_cons]
    exact q17 (h a (by simp)) (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

private lemma q73 (n : ℕ) :
    q14 (Polynomial.C (Nat.factorial n : ℚ) * plancherelExpectation n) =
      q13 (q71 n) := by
  have hfin_diag : Finite {μ : YoungDiagram // μ.card = n} := q25 n
  let _ : Fintype {μ : YoungDiagram // μ.card = n} := Fintype.ofFinite _
  have hfac_ne : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [plancherelExpectation, finsum_eq_sum_of_fintype, Finset.mul_sum]
  let toDiag : {w : List ℕ // w ∈ q46 n} → {μ : YoungDiagram // μ.card = n} := fun w =>
    have hw := (q47 n w.1).mp w.2
    ⟨YoungDiagram.ofRowLens w.1 hw.1.1, (q38 w.1 hw.1.1).trans hw.2⟩
  have hbij : Function.Bijective toDiag := by
    constructor
    · intro w₁ w₂ heq
      have h1 := (q47 n w₁.1).mp w₁.2
      have h2 := (q47 n w₂.1).mp w₂.2
      apply Subtype.ext
      have hrow := congrArg YoungDiagram.rowLens (congrArg Subtype.val heq)
      dsimp only [toDiag] at hrow
      simpa [YoungDiagram.rowLens_ofRowLens_eq_self h1.1.2,
        YoungDiagram.rowLens_ofRowLens_eq_self h2.1.2] using hrow
    · intro ⟨μ, hμ⟩
      let w := μ.rowLens
      have hw_part : q36 w := ⟨μ.rowLens_sorted, μ.pos_of_mem_rowLens⟩
      have hμeq : YoungDiagram.ofRowLens w hw_part.1 = μ := YoungDiagram.ofRowLens_to_rowLens_eq_self
      have hsum : w.sum = n := by
        rw [← q38 w hw_part.1, hμeq, hμ]
      exact ⟨⟨w, (q47 n w).mpr ⟨hw_part, hsum⟩⟩, Subtype.ext hμeq⟩
  have hsum_eq :
      ∑ μ : {μ : YoungDiagram // μ.card = n},
        Polynomial.C (Nat.factorial n : ℚ) *
          (Polynomial.C (((dim μ.1 : ℚ) ^ 2) / (Nat.factorial n : ℚ)) * hookPoly μ.1) =
      ((q46 n).map fun w =>
        Polynomial.C (((q52 (q55 n) w : ℤ) ^ 2 : ℤ) : ℚ) *
          hookPoly (if hw : w.SortedGE then YoungDiagram.ofRowLens w hw else ⊥)).sum := by
    rw [q56 (q46 n) (q48 n)]
    symm
    refine Fintype.sum_bijective toDiag hbij _ _ fun w => ?_
    have hw' := (q47 n w.1).mp w.2
    rw [dif_pos hw'.1.1, ← mul_assoc, ← Polynomial.C_mul, mul_div_cancel₀ _ hfac_ne]
    rw [q57 n w.1 hw'.1 hw'.2]
    simp [toDiag]
  rw [hsum_eq]
  have hjet_parts :
      q14 (((q46 n).map fun w =>
        Polynomial.C (((q52 (q55 n) w : ℤ) ^ 2 : ℤ) : ℚ) *
          hookPoly (if hw : w.SortedGE then YoungDiagram.ofRowLens w hw else ⊥)).sum) =
      q13 (((q46 n).map fun w =>
        q11 ((q52 (q55 n) w : ℤ) ^ 2) (q69 w)).foldr q10 q9) := by
    refine q72 (q46 n) _ _ fun w hw => ?_
    have hw' := (q47 n w).mp hw
    rw [dif_pos hw'.1.1]
    exact q18 _ (q70 hw'.1)
  rw [hjet_parts]
  congr 1
  cases n with
  | zero =>
    decide
  | succ m =>
    simp only [q71, q55, q54, List.map_map]
    congr 1
    refine List.map_congr_left fun w hw => ?_
    simp only [Function.comp_apply]
    rw [q53 _ _ w hw]

private lemma q74 :
    (q71 10).2.1 ^ 2 - (q71 10).1 * (q71 10).2.2 < 0 := by
  decide

private lemma q75 :
    ¬ ((plancherelExpectation 10).map (algebraMap ℚ ℝ)).Splits := by
  intro hsplits
  have hlag := q5 _ hsplits 6
  rw [q22] at hlag
  have hscaled := q73 10
  have hfac_pos : (0 : ℝ) < (Nat.factorial 10 : ℝ) := by positivity
  have hjet_rel :
      q14 (Polynomial.C (Nat.factorial 10 : ℚ) * plancherelExpectation 10) =
        ((Nat.factorial 10 : ℚ) * (q14 (plancherelExpectation 10)).1,
         (Nat.factorial 10 : ℚ) * (q14 (plancherelExpectation 10)).2.1,
         (Nat.factorial 10 : ℚ) * (q14 (plancherelExpectation 10)).2.2) := by
    simp [q14]
  rw [hjet_rel] at hscaled
  simp only [q13, Prod.mk.injEq] at hscaled
  rcases hscaled with ⟨h0, h1, h2⟩
  have hneg_int : (q71 10).2.1 ^ 2 - (q71 10).1 * (q71 10).2.2 < 0 :=
    q74
  have hneg_q :
      (((q71 10).2.1 : ℚ) ^ 2 - ((q71 10).1 : ℚ) * ((q71 10).2.2 : ℚ)) < 0 := by
    exact_mod_cast hneg_int
  have hident :
      ((q71 10).2.1 : ℚ) ^ 2 - ((q71 10).1 : ℚ) * ((q71 10).2.2 : ℚ) =
        (Nat.factorial 10 : ℚ) ^ 2 *
          ((q14 (plancherelExpectation 10)).2.1 ^ 2 -
           (q14 (plancherelExpectation 10)).1 * (q14 (plancherelExpectation 10)).2.2) := by
    rw [← h0, ← h1, ← h2]
    ring
  rw [hident] at hneg_q
  have hneg_r :
      ((Nat.factorial 10 : ℝ) ^ 2 *
        (((q14 (plancherelExpectation 10)).2.1 ^ 2 -
          (q14 (plancherelExpectation 10)).1 * (q14 (plancherelExpectation 10)).2.2 : ℚ) : ℝ)) < 0 := by
    exact_mod_cast hneg_q
  nlinarith [sq_pos_of_pos hfac_pos]

end OMA.P_mo_384591

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_384591.main) :=
  fun h => OMA.P_mo_384591.q75 (h 10 (by omega))
