import OMAReductions.R_ZagierMZV_zagier_conjecture_R1_H3_R1_H2_R1

-- Credit: @TheBeems
/-!
# From Hoffman words in the increasing convention to Zagier dimensions

The two tasks are spanning and linear independence. H1 is the existing
spanning problem from ZagierMZV.zagier_upper_bound.R1 by @kmcooke22.
H2 needs only fixed-weight independence on finite subfamilies. It uses
the increasing summation convention of the Hoffman family in
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/Hoffman/Defs.lean
with the list reversed, so that the first entry in the LTS convention
becomes the last. The external formalization is not an import here.
-/

namespace OMA.R_ZagierMZV_zagier_conjecture_R1_H3_R1_H2_R1_H2_R1

open scoped BigOperators

/-- Spanning in the nested-sum convention. -/
def H1 : Prop :=
  ∀ n : ℕ, ZagierMZV.mzvSpanOfWeight n ≤
    Submodule.span ℚ (ZagierMZV.multiZeta ''
      {s | ZagierMZV.AdmissibleIndex s ∧ ZagierMZV.weight s = n ∧ ∀ a ∈ s, a = 2 ∨ a = 3})

/-- Independence in the increasing-tuple convention, without any mixed-weight claim. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ T : Finset (List ℕ),
    (∀ s ∈ T, s.sum = n ∧ ∀ a ∈ s, a = 2 ∨ a = 3) →
    LinearIndependent ℚ (fun s : ↥T =>
      ∑' m : {f : Fin s.val.reverse.length → ℕ // StrictMono f},
        ∏ i : Fin s.val.reverse.length, 1 / ((m.val i : ℝ) + 1) ^ (s.val.reverse.get i))

open ZagierMZV

-- Counting argument adapted from @amp2600, #20995. The simultaneous
-- induction below gives a finite enumeration and its cardinality.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/proofs/ZagierMZV.zagier_upper_bound.R1.H2.lean#L117-L127 (via LTS Wiki)
lemma count_words (n : ℕ) :
    ∃ T : Finset (List ℕ),
      (∀ s, s ∈ T ↔ (∀ a ∈ s, a = 2 ∨ a = 3) ∧ s.sum = n) ∧
      T.card = zagierDim n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have short (s : List ℕ) (hs : ∀ a ∈ s, a = 2 ∨ a = 3) (h : s.sum ≤ 1) :
        s = [] := by
      cases s with
      | nil => rfl
      | cons a t =>
        rw [List.sum_cons] at h
        rcases hs a (by simp) with rfl | rfl <;> omega
    match n with
    | 0 =>
      refine ⟨{[]}, ?_, rfl⟩
      intro s
      rw [Finset.mem_singleton]
      constructor
      · rintro rfl
        simp
      · rintro ⟨hs, he⟩
        exact short s hs (by omega)
    | 1 =>
      refine ⟨∅, ?_, rfl⟩
      intro s
      simp only [Finset.notMem_empty, false_iff]
      rintro ⟨hs, he⟩
      rw [short s hs (by omega)] at he
      simp at he
    | 2 =>
      refine ⟨{[2]}, ?_, rfl⟩
      intro s
      rw [Finset.mem_singleton]
      constructor
      · rintro rfl
        simp
      · rintro ⟨hs, he⟩
        cases s with
        | nil => simp at he
        | cons a t =>
          rw [List.sum_cons] at he
          have ht : ∀ b ∈ t, b = 2 ∨ b = 3 := fun b hb => hs b (by simp [hb])
          rcases hs a (by simp) with rfl | rfl
          · rw [short t ht (by omega)]
          · omega
    | k + 3 =>
      obtain ⟨A, hA, cA⟩ := ih (k+1) (by omega)
      obtain ⟨B, hB, cB⟩ := ih k (by omega)
      refine ⟨A.image (List.cons 2) ∪ B.image (List.cons 3), ?_, ?_⟩
      · intro s
        cases s with
        | nil => simp
        | cons a t =>
          simp only [Finset.mem_union, Finset.mem_image, List.cons.injEq,
            List.forall_mem_cons, List.sum_cons]
          constructor
          · rintro (⟨u, hu, rfl, rfl⟩ | ⟨u, hu, rfl, rfl⟩)
            · obtain ⟨hw, he⟩ := (hA u).mp hu
              exact ⟨⟨Or.inl rfl, hw⟩, by omega⟩
            · obtain ⟨hw, he⟩ := (hB u).mp hu
              exact ⟨⟨Or.inr rfl, hw⟩, by omega⟩
          · rintro ⟨⟨ha, ht⟩, he⟩
            rcases ha with rfl | rfl
            · exact Or.inl ⟨t, (hA t).mpr ⟨ht, by omega⟩, rfl, rfl⟩
            · exact Or.inr ⟨t, (hB t).mpr ⟨ht, by omega⟩, rfl, rfl⟩
      · have hd : Disjoint (A.image (List.cons 2)) (B.image (List.cons 3)) := by
          rw [Finset.disjoint_left]
          intro x hx hy
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hy
          simp at hv
        rw [Finset.card_union_of_disjoint hd,
          Finset.card_image_of_injective _ List.cons_injective,
          Finset.card_image_of_injective _ List.cons_injective, cA, cB]
        rfl

lemma word_admissible (s : List ℕ) (h : ∀ a ∈ s, a = 2 ∨ a = 3) :
    AdmissibleIndex s := by
  cases s with
  | nil => trivial
  | cons a t =>
    refine ⟨?_, fun b hb => ?_⟩
    · rcases h a (by simp) with rfl | rfl <;> omega
    · rcases h b (by simp [hb]) with rfl | rfl <;> omega

private lemma mzv_bounded_tuple_finite (k n : ℕ) :
    Finite {f : Fin k → ℕ // StrictAnti f ∧ ∀ i, f i < n} := by
  let e : {f : Fin k → ℕ // StrictAnti f ∧ ∀ i, f i < n} → (Fin k → Fin n) :=
    fun f i => ⟨f.val i, f.property.2 i⟩
  apply Finite.of_injective e
  intro f g h
  apply Subtype.ext
  funext i
  exact congrArg Fin.val (congrFun h i)

private lemma mzv_strictAnti_cons {k n : ℕ} {f : Fin k → ℕ}
    (hf : StrictAnti f) (hb : ∀ i, f i < n) :
    StrictAnti (Fin.cons n f : Fin (k + 1) → ℕ) := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (lt_irrefl _ hij).elim
    | succ j => simpa only [Fin.cons_zero, Fin.cons_succ] using hb j
  | succ i =>
    cases j using Fin.cases with
    | zero => exact (not_lt_of_ge (Fin.zero_le _) hij).elim
    | succ j =>
      simpa only [Fin.cons_succ] using hf (Fin.succ_lt_succ_iff.mp hij)

-- Group descending tuples by their first entry, with an optional head restriction.
private lemma mzv_tsum_split (p : ℕ → Prop) (a : ℕ) (s : List ℕ) :
    (∑' t : {f : Fin (s.length + 1) → ℕ // StrictAnti f ∧ p (f 0)},
      ∏ i : Fin (s.length + 1), 1 / ((t.val i : ℝ) + 1) ^ ((a :: s).get i)) =
    ∑' n : {n : ℕ // p n}, (1 / ((n.val : ℝ) + 1) ^ a) *
      (∑' t : {f : Fin s.length → ℕ // StrictAnti f ∧ ∀ i, f i < n.val},
        ∏ i : Fin s.length, 1 / ((t.val i : ℝ) + 1) ^ (s.get i)) := by
  classical
  let T (n : ℕ) := {f : Fin s.length → ℕ // StrictAnti f ∧ ∀ i, f i < n}
  let e : (Σ n : {n : ℕ // p n}, T n.val) ≃
      {f : Fin (s.length + 1) → ℕ // StrictAnti f ∧ p (f 0)} :=
    { toFun := fun z =>
        ⟨Fin.cons z.1.val z.2.val, mzv_strictAnti_cons z.2.property.1 z.2.property.2,
          by simpa only [Fin.cons_zero] using z.1.property⟩
      invFun := fun t =>
        ⟨⟨t.val 0, t.property.2⟩, ⟨fun i => t.val i.succ, by
          refine ⟨?_, ?_⟩
          · intro i j hij
            exact t.property.1 (Fin.succ_lt_succ_iff.mpr hij)
          · intro i
            exact t.property.1 (Fin.succ_pos i)⟩⟩
      left_inv := by
        rintro ⟨n, t⟩
        rfl
      right_inv := fun t => Subtype.ext (Fin.cons_self_tail t.val) }
  let G (z : Σ n : {n : ℕ // p n}, T n.val) : ℝ :=
    (1 / ((z.1.val : ℝ) + 1) ^ a) *
      ∏ i : Fin s.length, 1 / ((z.2.val i : ℝ) + 1) ^ (s.get i)
  have hG (z : Σ n : {n : ℕ // p n}, T n.val) : 0 ≤ G z := by
    dsimp only [G]
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => by positivity)
  have hFiber (n : {n : ℕ // p n}) : Summable (fun t : T n.val => G ⟨n, t⟩) := by
    letI : Finite (T n.val) := mzv_bounded_tuple_finite s.length n.val
    exact Summable.of_finite
  have hSplit : (∑' z, G z) = ∑' n, ∑' t, G ⟨n, t⟩ := by
    by_cases h : Summable G
    · exact h.tsum_sigma
    · have hOuter : ¬ Summable (fun n => ∑' t, G ⟨n, t⟩) := by
        intro hOuter
        exact h ((summable_sigma_of_nonneg hG).mpr ⟨hFiber, hOuter⟩)
      rw [tsum_eq_zero_of_not_summable h, tsum_eq_zero_of_not_summable hOuter]
  calc
    _ = ∑' z, ∏ i : Fin (s.length + 1),
        1 / (((e z).val i : ℝ) + 1) ^ ((a :: s).get i) :=
      (e.tsum_eq (fun t => ∏ i : Fin (s.length + 1),
        1 / ((t.val i : ℝ) + 1) ^ ((a :: s).get i))).symm
    _ = ∑' z, G z := by
      apply tsum_congr
      intro z
      change (∏ i : Fin (s.length + 1),
        1 / (((Fin.cons z.1.val z.2.val : Fin (s.length + 1) → ℕ) i : ℝ) + 1) ^
          ((a :: s).get i)) =
        (1 / ((z.1.val : ℝ) + 1) ^ a) *
          ∏ i : Fin s.length, 1 / ((z.2.val i : ℝ) + 1) ^ (s.get i)
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
        List.get_cons_zero, List.get_cons_succ']
    _ = ∑' n, ∑' t, G ⟨n, t⟩ := hSplit
    _ = _ := by
      apply tsum_congr
      intro n
      exact tsum_mul_left (a := 1 / ((n.val : ℝ) + 1) ^ a)
        (f := fun t : T n.val => ∏ i : Fin s.length, 1 / ((t.val i : ℝ) + 1) ^ (s.get i))

private lemma mzv_empty_tuple_tsum (p : (Fin 0 → ℕ) → Prop) (h : ∀ f, p f) :
    (∑' _ : Subtype p, (1 : ℝ)) = 1 := by
  let e : Subtype p ≃ PUnit.{1} :=
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => ⟨Fin.elim0, h _⟩
      left_inv := fun _ => Subtype.ext (funext fun i => Fin.elim0 i)
      right_inv := fun _ => Subsingleton.elim _ _ }
  calc
    _ = ∑' _ : PUnit.{1}, (1 : ℝ) := e.tsum_eq (fun _ => (1 : ℝ))
    _ = 1 := by rw [tsum_fintype, Fintype.univ_punit, Finset.sum_singleton]

private lemma mzv_aux_descending (s : List ℕ) (b : ℕ) :
    ZagierMZV.multiZeta.aux s b =
    ∑' t : {f : Fin s.length → ℕ // StrictAnti f ∧ ∀ i, f i < b},
      ∏ i : Fin s.length, 1 / ((t.val i : ℝ) + 1) ^ (s.get i) := by
  induction s generalizing b with
  | nil =>
    simp only [ZagierMZV.multiZeta.aux, List.length_nil, Fintype.prod_empty]
    symm
    apply mzv_empty_tuple_tsum
    intro f
    refine ⟨?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
  | cons a s ih =>
    let p (n : ℕ) : Prop := n ∈ Finset.range b
    let e : {f : Fin (s.length + 1) → ℕ // StrictAnti f ∧ p (f 0)} ≃
        {f : Fin (s.length + 1) → ℕ // StrictAnti f ∧ ∀ i, f i < b} :=
      (Equiv.refl _).subtypeEquiv (by
        intro f
        constructor
        · rintro ⟨hf, hb⟩
          have hHead : f 0 < b := Finset.mem_range.mp hb
          refine ⟨hf, ?_⟩
          intro i
          by_cases hi : i = 0
          · subst i; exact hHead
          · have hpos : (0 : Fin (s.length + 1)) < i :=
              lt_of_le_of_ne (Fin.zero_le i) (Ne.symm hi)
            exact (hf hpos).trans hHead
        · rintro ⟨hf, hb⟩
          exact ⟨hf, Finset.mem_range.mpr (hb 0)⟩)
    rw [ZagierMZV.multiZeta.aux]
    calc
      _ = ∑' n : {n : ℕ // p n},
          (1 / ((n.val : ℝ) + 1) ^ a) * ZagierMZV.multiZeta.aux s n.val :=
        (Finset.tsum_subtype (Finset.range b)
          (fun n => (1 / ((n : ℝ) + 1) ^ a) * ZagierMZV.multiZeta.aux s n)).symm
      _ = ∑' n : {n : ℕ // p n}, (1 / ((n.val : ℝ) + 1) ^ a) *
          (∑' t : {f : Fin s.length → ℕ // StrictAnti f ∧ ∀ i, f i < n.val},
            ∏ i : Fin s.length, 1 / ((t.val i : ℝ) + 1) ^ (s.get i)) :=
        tsum_congr fun n => congrArg (fun x => (1 / ((n.val : ℝ) + 1) ^ a) * x) (ih n.val)
      _ = ∑' t : {f : Fin (s.length + 1) → ℕ // StrictAnti f ∧ p (f 0)},
          ∏ i : Fin (s.length + 1), 1 / ((t.val i : ℝ) + 1) ^ ((a :: s).get i) :=
        (mzv_tsum_split p a s).symm
      _ = _ := e.tsum_eq (fun t => ∏ i : Fin (s.length + 1),
        1 / ((t.val i : ℝ) + 1) ^ ((a :: s).get i))

private lemma mzv_descending (s : List ℕ) :
    ZagierMZV.multiZeta s =
    ∑' t : {f : Fin s.length → ℕ // StrictAnti f},
      ∏ i : Fin s.length, 1 / ((t.val i : ℝ) + 1) ^ (s.get i) := by
  cases s with
  | nil =>
    simp only [ZagierMZV.multiZeta, List.length_nil, Fintype.prod_empty]
    symm
    apply mzv_empty_tuple_tsum
    intro f i
    exact Fin.elim0 i
  | cons a s =>
    let e : {f : Fin (s.length + 1) → ℕ // StrictAnti f ∧ True} ≃
        {f : Fin (s.length + 1) → ℕ // StrictAnti f} :=
      (Equiv.refl _).subtypeEquiv (fun _ => ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩)
    rw [ZagierMZV.multiZeta]
    calc
      _ = ∑' n : {n : ℕ // True},
          (1 / ((n.val : ℝ) + 1) ^ a) * ZagierMZV.multiZeta.aux s n.val :=
        ((Equiv.subtypeUnivEquiv (fun _ : ℕ => trivial)).tsum_eq
          (fun n => (1 / ((n : ℝ) + 1) ^ a) * ZagierMZV.multiZeta.aux s n)).symm
      _ = ∑' n : {n : ℕ // True}, (1 / ((n.val : ℝ) + 1) ^ a) *
          (∑' t : {f : Fin s.length → ℕ // StrictAnti f ∧ ∀ i, f i < n.val},
            ∏ i : Fin s.length, 1 / ((t.val i : ℝ) + 1) ^ (s.get i)) :=
        tsum_congr fun n =>
          congrArg (fun x => (1 / ((n.val : ℝ) + 1) ^ a) * x) (mzv_aux_descending s n.val)
      _ = ∑' t : {f : Fin (s.length + 1) → ℕ // StrictAnti f ∧ True},
          ∏ i : Fin (s.length + 1), 1 / ((t.val i : ℝ) + 1) ^ ((a :: s).get i) :=
        (mzv_tsum_split (fun _ => True) a s).symm
      _ = _ := e.tsum_eq (fun t => ∏ i : Fin (s.length + 1),
        1 / ((t.val i : ℝ) + 1) ^ ((a :: s).get i))

lemma mzv_reverse (s : List ℕ) :
    ZagierMZV.multiZeta s =
    ∑' m : {f : Fin s.reverse.length → ℕ // StrictMono f},
      ∏ i : Fin s.reverse.length, 1 / ((m.val i : ℝ) + 1) ^ (s.reverse.get i) := by
  let c : Fin s.reverse.length ≃ Fin s.length :=
    { toFun := Fin.cast (List.length_reverse (as := s))
      invFun := Fin.cast (List.length_reverse (as := s)).symm
      left_inv := fun _ => Fin.ext rfl
      right_inv := fun _ => Fin.ext rfl }
  let r := c.trans Fin.revPerm
  have hOrd (i j : Fin s.reverse.length) : r i < r j ↔ j < i := by
    change (c i).rev < (c j).rev ↔ j < i
    exact Fin.rev_lt_rev
  let e : {f : Fin s.length → ℕ // StrictAnti f} ≃
      {f : Fin s.reverse.length → ℕ // StrictMono f} :=
    { toFun := fun t => ⟨fun i => t.val (r i), by
          intro i j hij
          exact t.property ((hOrd j i).mpr hij)⟩
      invFun := fun t => ⟨fun i => t.val (r.symm i), by
          intro i j hij
          exact t.property ((hOrd (r.symm i) (r.symm j)).mp
            (by simpa only [Equiv.apply_symm_apply] using hij))⟩
      left_inv := by
        intro t
        apply Subtype.ext
        funext i
        change t.val (r (r.symm i)) = t.val i
        rw [Equiv.apply_symm_apply]
      right_inv := by
        intro t
        apply Subtype.ext
        funext i
        change t.val (r.symm (r i)) = t.val i
        rw [Equiv.symm_apply_apply] }
  have hGet (i : Fin s.reverse.length) : s.reverse.get i = s.get (r i) := by
    have hlt : i.val < s.length := by simpa only [List.length_reverse] using i.isLt
    have hi : s.length - 1 - i.val < s.length := by omega
    calc
      _ = s.get ⟨s.length - 1 - i.val, hi⟩ := List.get_reverse' s i hi
      _ = _ := congrArg s.get (by
        apply Fin.ext
        change s.length - 1 - i.val = s.length - (i.val + 1)
        omega)
  rw [mzv_descending]
  calc
    _ = ∑' t : {f : Fin s.length → ℕ // StrictAnti f},
        ∏ i : Fin s.reverse.length,
          1 / (((e t).val i : ℝ) + 1) ^ (s.reverse.get i) := by
      apply tsum_congr
      intro t
      symm
      refine Fintype.prod_equiv r
        (fun i => 1 / (((e t).val i : ℝ) + 1) ^ (s.reverse.get i))
        (fun j => 1 / ((t.val j : ℝ) + 1) ^ (s.get j)) (fun i => ?_)
      change 1 / ((t.val (r i) : ℝ) + 1) ^ (s.reverse.get i) =
        1 / ((t.val (r i) : ℝ) + 1) ^ (s.get (r i))
      rw [hGet]
    _ = _ := e.tsum_eq (fun t => ∏ i : Fin s.reverse.length,
      1 / ((t.val i : ℝ) + 1) ^ (s.reverse.get i))

theorem main : H1 → H2 → OMA.R_ZagierMZV_zagier_conjecture_R1_H3_R1_H2_R1.H2 := by
  intro cover independence n hn
  obtain ⟨T, memT, cardT⟩ := count_words n
  let v : ↥T → ℝ := fun s => multiZeta s.val
  have hind : LinearIndependent ℚ v := by
    have H := independence n hn T (by
      intro s hs
      obtain ⟨hw, he⟩ := (memT s).mp hs
      exact ⟨he, hw⟩)
    have hv : v = (fun s : ↥T =>
        ∑' m : {f : Fin s.val.reverse.length → ℕ // StrictMono f},
          ∏ i : Fin s.val.reverse.length, 1 / ((m.val i : ℝ) + 1) ^ (s.val.reverse.get i)) := by
      funext s
      exact mzv_reverse s.val
    rw [hv]
    exact H
  have hspan : mzvSpanOfWeight n = Submodule.span ℚ (Set.range v) := by
    apply le_antisymm
    · refine (cover n).trans (Submodule.span_mono ?_)
      rintro _ ⟨s, ⟨_, hw, hh⟩, rfl⟩
      exact ⟨⟨s, (memT s).mpr ⟨hh, hw⟩⟩, rfl⟩
    · apply Submodule.span_mono
      rintro _ ⟨s, rfl⟩
      obtain ⟨hh, hw⟩ := (memT s.val).mp s.property
      exact ⟨s.val, ⟨word_admissible _ hh, hw⟩, rfl⟩
  rw [hspan, finrank_span_eq_card hind, Fintype.card_coe, cardT]

end OMA.R_ZagierMZV_zagier_conjecture_R1_H3_R1_H2_R1_H2_R1
