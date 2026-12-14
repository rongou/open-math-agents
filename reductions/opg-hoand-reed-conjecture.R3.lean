import OMAStatements.S_opg_hoand_reed_conjecture

/-!
# Gluing Hoàng–Reed packings through one vertex

In a counterexample of minimum k, any two nonempty induced subdigraphs
of minimum outdegrees r,s > 0 with r+s=k must share at least two vertices.
The sets need not cover the graph. For instance every induced subdigraph
of minimum outdegree k-1 (k ≥ 2) meets every directed cycle at least twice.

In addition every nonempty proper induced subdigraph of a counterexample
minimising k plus the order must have minimum outdegree below k. The two
residual cases separate graphs with and without a directed triangle.

The two smaller packings cannot simply be concatenated. The last member
of the second packing might meet both the first packing and its own
predecessors at different vertices. In this case move it immediately
after the first packing and recurse on the shortened second packing.
-/

namespace OMA.R_opg_hoand_reed_conjecture_R3
open OMA.S_opg_hoand_reed_conjecture

private theorem appendBlock {V : Type} [Fintype V] {m : ℕ}
    (P : Set V → Prop) (A : Fin m → Set V) (X : Set V)
    (pa : ∀ i, P (A i)) (px : P X)
    (ha : ∀ j, (A j ∩ ⋃ i, ⋃ (_ : i < j), A i).ncard ≤ 1)
    (hx : (X ∩ ⋃ i, A i).ncard ≤ 1) :
    ∃ B : Fin (m + 1) → Set V, (∀ i, P (B i)) ∧
      (∀ j, (B j ∩ ⋃ i, ⋃ (_ : i < j), B i).ncard ≤ 1) ∧
      (⋃ i, B i) ⊆ (⋃ i, A i) ∪ X := by
  let B : Fin (m + 1) → Set V := Fin.snoc A X
  have bc (i : Fin m) : B i.castSucc = A i := by simp [B]
  have bl : B (Fin.last m) = X := by simp [B]
  refine ⟨B, ?_, ?_, ?_⟩
  · intro j
    cases j using Fin.lastCases with
    | last => rwa [bl]
    | cast i => rw [bc]; exact pa i
  · intro j
    cases j using Fin.lastCases with
    | last =>
      rw [bl]
      refine (Set.ncard_le_ncard ?_).trans hx
      rintro x ⟨h, hx'⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx'
      obtain ⟨hlt, hi⟩ := Set.mem_iUnion.mp hi
      refine ⟨h, ?_⟩
      cases i using Fin.lastCases with
      | last => exact (lt_irrefl _ hlt).elim
      | cast i => rw [bc] at hi; exact Set.mem_iUnion.mpr ⟨i, hi⟩
    | cast j =>
      rw [bc]
      refine (Set.ncard_le_ncard ?_).trans (ha j)
      rintro x ⟨h, hx'⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx'
      obtain ⟨hlt, hi⟩ := Set.mem_iUnion.mp hi
      refine ⟨h, ?_⟩
      cases i using Fin.lastCases with
      | last => exact (not_lt_of_ge (Fin.le_last _) hlt).elim
      | cast i =>
        rw [bc] at hi
        exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨Fin.castSucc_lt_castSucc_iff.mp hlt, hi⟩⟩
  · intro x hx'
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx'
    cases i using Fin.lastCases with
    | last => rw [bl] at hi; exact Or.inr hi
    | cast i => rw [bc] at hi; exact Or.inl (Set.mem_iUnion.mpr ⟨i, hi⟩)

private theorem glue {V : Type} [Fintype V] {m n : ℕ}
    (P : Set V → Prop) (A : Fin m → Set V) (B : Fin n → Set V)
    (pa : ∀ i, P (A i)) (pb : ∀ i, P (B i))
    (ha : ∀ j, (A j ∩ ⋃ i, ⋃ (_ : i < j), A i).ncard ≤ 1)
    (hb : ∀ j, (B j ∩ ⋃ i, ⋃ (_ : i < j), B i).ncard ≤ 1)
    (h : ((⋃ i, A i) ∩ ⋃ i, B i).ncard ≤ 1) :
    ∃ C : Fin (m + n) → Set V, (∀ i, P (C i)) ∧
      (∀ j, (C j ∩ ⋃ i, ⋃ (_ : i < j), C i).ncard ≤ 1) ∧
      (⋃ i, C i) ⊆ (⋃ i, A i) ∪ ⋃ i, B i := by
  induction n generalizing m with
  | zero => exact ⟨A, pa, ha, Set.subset_union_left⟩
  | succ n ih =>
    let F (i : Fin n) := B i.castSucc
    let X := B (Fin.last n)
    have pf (i) : P (F i) := pb _
    have px : P X := pb _
    have sub : (⋃ i, F i) ⊆ ⋃ i, B i := by
      intro x hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨i.castSucc, hi⟩
    have sx : X ⊆ ⋃ i, B i := Set.subset_iUnion B _
    have hf (j) : (F j ∩ ⋃ i, ⋃ (_ : i < j), F i).ncard ≤ 1 := by
      refine (Set.ncard_le_ncard ?_).trans (hb j.castSucc)
      rintro x ⟨hj, hm⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hm
      obtain ⟨lt, hi⟩ := Set.mem_iUnion.mp hi
      exact ⟨hj, Set.mem_iUnion.mpr ⟨i.castSucc,
        Set.mem_iUnion.mpr ⟨Fin.castSucc_lt_castSucc_iff.mpr lt, hi⟩⟩⟩
    have hx : (X ∩ ⋃ i, F i).ncard ≤ 1 := by
      refine (Set.ncard_le_ncard ?_).trans (hb (Fin.last n))
      rintro x ⟨hj, hm⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hm
      exact ⟨hj, Set.mem_iUnion.mpr ⟨i.castSucc,
        Set.mem_iUnion.mpr ⟨Fin.castSucc_lt_last i, hi⟩⟩⟩
    by_cases sep : ∃ v, v ∈ X ∧ v ∈ (⋃ i, A i) ∧ v ∉ (⋃ i, F i)
    · obtain ⟨v, vx, va, vf⟩ := sep
      have ax : (X ∩ ⋃ i, A i).ncard ≤ 1 := by
        refine (Set.ncard_le_ncard ?_).trans h
        exact fun _ z => ⟨z.2, sx z.1⟩
      obtain ⟨D, pd, hd, sd⟩ := appendBlock P A X pa px ha ax
      have df : ((⋃ i, D i) ∩ ⋃ i, F i).ncard ≤ 1 := by
        refine (Set.ncard_le_ncard ?_).trans hx
        rintro x ⟨xd, xf⟩
        rcases sd xd with xa | xx
        · have e : v = x := (Set.ncard_le_one_iff (Set.toFinite _)).mp h ⟨va, sx vx⟩ ⟨xa, sub xf⟩
          exact (vf (e.symm ▸ xf)).elim
        · exact ⟨xx, xf⟩
      rw [show m + (n + 1) = m + 1 + n by omega]
      obtain ⟨C, pc, hc, sc⟩ := ih D F pd pf hd hf df
      refine ⟨C, pc, hc, fun x xc => ?_⟩
      rcases sc xc with xd | xf
      · exact (sd xd).imp_right (fun xx => sx xx)
      · exact Or.inr (sub xf)
    · have af : ((⋃ i, A i) ∩ ⋃ i, F i).ncard ≤ 1 := by
        refine (Set.ncard_le_ncard ?_).trans h
        exact fun _ z => ⟨z.1, sub z.2⟩
      obtain ⟨D, pd, hd, sd⟩ := ih A F pa pf ha hf af
      have xd : (X ∩ ⋃ i, D i).ncard ≤ 1 := by
        refine (Set.ncard_le_ncard ?_).trans hx
        rintro x ⟨xx, xd⟩
        refine ⟨xx, ?_⟩
        rcases sd xd with xa | xf
        · exact Classical.byContradiction fun nf => sep ⟨x, xx, xa, nf⟩
        · exact xf
      obtain ⟨C, pc, hc, sc⟩ := appendBlock P D X pd px hd xd
      refine ⟨C, pc, hc, fun x xc => ?_⟩
      rcases sc xc with xd | xx
      · exact (sd xd).imp_right (fun xf => sub xf)
      · exact Or.inr (sx xx)

private theorem inside {N : ℕ}
    (ih : ∀ (m : ℕ), m < N → ∀ (V : Type) [Fintype V] [Nonempty V]
      (G : Digraph V) [DecidableRel G.Adj] (k : ℕ), k + Fintype.card V = m →
      (∀ v, ¬ G.Adj v v) → (∀ v, k ≤ outdegree G v) →
      ∃ A : Fin k → Set V,
      (∀ i, ∃ l : ℕ, ∃ c : Fin l → V, IsDirectedCycle G c ∧ Set.range c = A i) ∧
      ∀ j, (A j ∩ ⋃ i, ⋃ (_ : i < j), A i).ncard ≤ 1)
    {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (hl : ∀ v, ¬ G.Adj v v) (S : Finset V) (hs : S.Nonempty)
    (r : ℕ) (hr : r + S.card < N)
    (hd : ∀ v ∈ S, r ≤ (S.filter fun w => G.Adj v w).card) :
    ∃ A : Fin r → Set V,
      (∀ i, ∃ l : ℕ, ∃ c : Fin l → V, IsDirectedCycle G c ∧ Set.range c = A i) ∧
      (∀ j, (A j ∩ ⋃ i, ⋃ (_ : i < j), A i).ncard ≤ 1) ∧
      (⋃ i, A i) ⊆ (S : Set V) := by
  classical
  let H : Digraph S := ⟨fun x y => G.Adj x.val y.val⟩
  let _ : DecidableRel H.Adj := fun x y => inferInstanceAs (Decidable (G.Adj x.val y.val))
  let _ : Nonempty S := ⟨⟨hs.choose, hs.choose_spec⟩⟩
  have deg (x : S) : r ≤ outdegree H x := by
    refine (hd x.val x.property).trans ?_
    unfold outdegree
    apply le_of_eq
    symm
    apply Finset.card_bij (fun y _ => y.val)
    · intro y hy
      exact Finset.mem_filter.mpr ⟨y.property, (Finset.mem_filter.mp hy).2⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro y hy
      obtain ⟨h, e⟩ := Finset.mem_filter.mp hy
      exact ⟨⟨y, h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩, rfl⟩
  obtain ⟨A, pa, ha⟩ := ih (r + S.card) hr S H r (by simp) (fun v => hl v.val) deg
  refine ⟨fun i => Subtype.val '' A i, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨l, c, hc, h⟩ := pa i
    refine ⟨l, Subtype.val ∘ c, ⟨hc.1, Subtype.val_injective.comp hc.2.1, hc.2.2⟩, ?_⟩
    simp only [Set.range_comp, h]
  · intro j
    have mem {v : V} (hv : v ∈ Subtype.val '' A j ∩ ⋃ i, ⋃ (_ : i < j), Subtype.val '' A i) :
        ∃ x : S, x ∈ A j ∩ ⋃ i, ⋃ (_ : i < j), A i ∧ x.val = v := by
      obtain ⟨⟨x, hx, rfl⟩, h⟩ := hv
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      obtain ⟨lt, y, hy, he⟩ := Set.mem_iUnion.mp hi
      have e : y = x := Subtype.ext he
      subst y
      exact ⟨x, ⟨hx, Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨lt, hy⟩⟩⟩, rfl⟩
    apply (Set.ncard_le_one_iff (Set.toFinite _)).mpr
    intro a b ha' hb'
    obtain ⟨x, hx, rfl⟩ := mem ha'
    obtain ⟨y, hy, rfl⟩ := mem hb'
    exact congrArg Subtype.val ((Set.ncard_le_one_iff (Set.toFinite _)).mp (ha j) hx hy)
  · intro x hx
    obtain ⟨i, y, _, rfl⟩ := Set.mem_iUnion.mp hx
    exact y.property

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (k : ℕ), (∀ v, ¬ G.Adj v v) → (∀ v, k ≤ outdegree G v) →
    (∀ S : Finset V, S.Nonempty → S.card < Fintype.card V →
      ∃ v ∈ S, (S.filter fun w => G.Adj v w).card < k) →
    (∀ (S T : Finset V) (r s : ℕ), S.Nonempty → T.Nonempty →
      0 < r → 0 < s → r + s = k →
      (∀ v ∈ S, r ≤ (S.filter fun w => G.Adj v w).card) →
      (∀ v ∈ T, s ≤ (T.filter fun w => G.Adj v w).card) →
      2 ≤ ((S : Set V) ∩ (T : Set V)).ncard) →
    (¬ ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    ∃ (len : Fin k → ℕ) (C : (j : Fin k) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G (C j)) ∧
      ∀ j : Fin k, (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)).ncard ≤ 1

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (k : ℕ), (∀ v, ¬ G.Adj v v) → (∀ v, k ≤ outdegree G v) →
    (∀ S : Finset V, S.Nonempty → S.card < Fintype.card V →
      ∃ v ∈ S, (S.filter fun w => G.Adj v w).card < k) →
    (∀ (S T : Finset V) (r s : ℕ), S.Nonempty → T.Nonempty →
      0 < r → 0 < s → r + s = k →
      (∀ v ∈ S, r ≤ (S.filter fun w => G.Adj v w).card) →
      (∀ v ∈ T, s ≤ (T.filter fun w => G.Adj v w).card) →
      2 ≤ ((S : Set V) ∩ (T : Set V)).ncard) →
    (∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    ∃ (len : Fin k → ℕ) (C : (j : Fin k) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G (C j)) ∧
      ∀ j : Fin k, (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)).ncard ≤ 1

theorem inductionStep (h₁ : H1) (h₂ : H2) (N : ℕ) :
    ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
      (k : ℕ), k + Fintype.card V = N →
      (∀ v, ¬ G.Adj v v) → (∀ v, k ≤ outdegree G v) →
      ∃ A : Fin k → Set V,
      (∀ i, ∃ l : ℕ, ∃ c : Fin l → V, IsDirectedCycle G c ∧ Set.range c = A i) ∧
      ∀ j, (A j ∩ ⋃ i, ⋃ (_ : i < j), A i).ncard ≤ 1 := by
  classical
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro V _ _ G _ k he hl hd
    by_cases small : ∀ S : Finset V, S.Nonempty → S.card < Fintype.card V →
      ∃ v ∈ S, (S.filter fun w => G.Adj v w).card < k
    · by_cases overlap : ∀ (S T : Finset V) (r s : ℕ), S.Nonempty → T.Nonempty →
      0 < r → 0 < s → r + s = k →
      (∀ v ∈ S, r ≤ (S.filter fun w => G.Adj v w).card) →
      (∀ v ∈ T, s ≤ (T.filter fun w => G.Adj v w).card) →
      2 ≤ ((S : Set V) ∩ (T : Set V)).ncard
      · have result : ∃ (len : Fin k → ℕ) (C : (j : Fin k) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G (C j)) ∧
      ∀ j : Fin k, (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)).ncard ≤ 1 := by
          by_cases h : ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
          · exact h₂ V G k hl hd small overlap h
          · exact h₁ V G k hl hd small overlap h
        obtain ⟨len, C, hc, ho⟩ := result
        exact ⟨fun i => Set.range (C i), fun i => ⟨len i, C i, hc i, rfl⟩, ho⟩
      · push Not at overlap
        obtain ⟨S, T, r, s, hs, ht, hr, hp, eq, ds, dt, cut⟩ := overlap
        have bs := Finset.card_le_univ S
        have bt := Finset.card_le_univ T
        obtain ⟨A, pa, ha, sa⟩ := inside ih G hl S hs r (by omega) ds
        obtain ⟨B, pb, hb, sb⟩ := inside ih G hl T ht s (by omega) dt
        have meet : ((⋃ i, A i) ∩ ⋃ i, B i).ncard ≤ 1 := by
          refine (Set.ncard_le_ncard (Set.inter_subset_inter sa sb)).trans ?_
          omega
        obtain ⟨D, pd, hd', _⟩ := glue
          (fun X => ∃ l : ℕ, ∃ c : Fin l → V, IsDirectedCycle G c ∧ Set.range c = X)
          A B pa pb ha hb meet
        rw [← eq]
        exact ⟨D, pd, hd'⟩
    · push Not at small
      obtain ⟨S, hs, ht, ds⟩ := small
      obtain ⟨A, pa, ha, _⟩ := inside ih G hl S hs k (by omega) ds
      exact ⟨A, pa, ha⟩

theorem main : H1 → H2 → type_of% @OMA.S_opg_hoand_reed_conjecture.main := by
  intro h₁ h₂ V _ _ G _ k hl hd
  obtain ⟨A, pa, ha⟩ := inductionStep h₁ h₂ (k + Fintype.card V) V G k rfl hl hd
  choose len C hc eq using pa
  refine ⟨len, C, hc, ?_⟩
  intro j
  simp only [eq]
  exact ha j

end OMA.R_opg_hoand_reed_conjecture_R3
