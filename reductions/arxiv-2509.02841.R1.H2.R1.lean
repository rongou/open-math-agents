import OMAReductions.R_arxiv_2509_02841_R1
import Mathlib

/-!
# Total-Order and Single-Incomparable-Pair Closure with `(2 + 2)`-Free Split

Reduces `OMA.R_arxiv_2509_02841_R1.H2` (`|V| > 10` with a 3-chain) by proving unconditionally:
1. **All total orders (`0` incomparable pairs)** satisfy the exact strong-tableau identity with
   `slack = 0`: `chromaticPolynomial V = esymmPart (Fin n) ℤ (1^n)`, `table (1^n) = 1` (the
   unique order isomorphism `Fin n ≃o V`), and `table μ = 0` for all `μ ≠ (1^n)`.
2. **All single-incomparable-pair posets (`∃ a b, a ≠ b ∧ ∀ x y, Incomparable x y ↔ {x,y} = {a,b}`)**
   satisfy the exact strong-tableau identity with `slack = 0`:
   `chromaticPolynomial V = 2 * esymmPart (Fin n) ℤ (2, 1^{n-2})`, `table (2, 1^{n-2}) = 2`
   (placing either `a` or `b` at `(0, 1)` and strictly sorting the remaining `n - 1` elements in
   column `0`), and `table μ = 0` for every other partition `μ`.

Splits the remaining `(3 + 1)`-free posets (having at least two incomparable pairs) cleanly into:
* `H1`: `(2 + 2)`-free posets (unit interval orders), and
* `H2`: posets containing an induced `2 + 2` (two mutually incomparable 2-chains).
-/

namespace OMA.R_arxiv_2509_02841_R1_H2_R1

open OMA.S_arxiv_2509_02841 OMA.R_arxiv_2509_02841_R1
open Finset MvPolynomial
open scoped Classical

/-! ### Section 1: Partition, Young-Diagram, and Linear-Order Helpers -/

private lemma sort_replicate_one (n : ℕ) :
    (Multiset.replicate n (1 : ℕ)).sort (· ≥ ·) = List.replicate n 1 := by
  have hperm : List.Perm ((Multiset.replicate n (1 : ℕ)).sort (· ≥ ·)) (List.replicate n 1) := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, Multiset.coe_replicate]
  refine List.eq_replicate_iff.mpr ⟨hperm.length_eq.trans (List.length_replicate), fun x hx => ?_⟩
  exact List.eq_of_mem_replicate (hperm.mem_iff.mp hx)

private lemma sort_two_cons_replicate_one (m : ℕ) :
    ((2 : ℕ) ::ₘ Multiset.replicate m 1).sort (· ≥ ·) = 2 :: List.replicate m 1 := by
  set l := ((2 : ℕ) ::ₘ Multiset.replicate m 1).sort (· ≥ ·)
  have hperm : List.Perm l (2 :: List.replicate m 1) := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
    change (2 : ℕ) ::ₘ Multiset.replicate m 1 = (2 : ℕ) ::ₘ ↑(List.replicate m 1)
    rw [Multiset.coe_replicate]
  have h2mem : 2 ∈ l := hperm.mem_iff.mpr (by simp)
  have hne : l ≠ [] := List.ne_nil_of_mem h2mem
  cases hl : l with
  | nil => exact absurd hl hne
  | cons hd tl =>
    rw [hl] at hperm h2mem
    have hhd_le : hd ≤ 2 := by
      have hhd_mem : hd ∈ 2 :: List.replicate m 1 := hperm.mem_iff.mp (by simp)
      rcases List.mem_cons.mp hhd_mem with rfl | hmem
      · exact le_refl 2
      · rw [List.eq_of_mem_replicate hmem]; omega
    have hhd_ge : 2 ≤ hd := by
      have hpw : (hd :: tl).Pairwise (· ≥ ·) := hl ▸ Multiset.pairwise_sort _ _
      rcases List.mem_cons.mp h2mem with h0 | htail
      · omega
      · exact (List.pairwise_cons.mp hpw).1 2 htail
    have hhd_eq : hd = 2 := le_antisymm hhd_le hhd_ge
    subst hhd_eq
    have htl_perm : List.Perm tl (List.replicate m 1) := (List.perm_cons 2).mp hperm
    have htl_eq : tl = List.replicate m 1 := by
      refine List.eq_replicate_iff.mpr ⟨htl_perm.length_eq.trans List.length_replicate, fun x hx => ?_⟩
      exact List.eq_of_mem_replicate (htl_perm.mem_iff.mp hx)
    rw [htl_eq]

private def partAllOnes (n : ℕ) : n.Partition where
  parts := Multiset.replicate n 1
  parts_pos := fun h => by
    have := Multiset.eq_of_mem_replicate h
    omega
  parts_sum := by simp

private def partTwoOnes {n : ℕ} (hn : 2 ≤ n) : n.Partition where
  parts := (2 : ℕ) ::ₘ Multiset.replicate (n - 2) 1
  parts_pos := fun h => by
    rcases Multiset.mem_cons.mp h with h0 | h1
    · omega
    · have := Multiset.eq_of_mem_replicate h1
      omega
  parts_sum := by
    simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one]
    omega

private lemma mem_diagram_iff {n : ℕ} (μ : n.Partition) (i j : ℕ) :
    (i, j) ∈ (diagram μ).cells ↔
      ∃ hi : i < (μ.parts.sort (· ≥ ·)).length, j < (μ.parts.sort (· ≥ ·))[i] := by
  unfold diagram
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_ofRowLens]

private lemma exists_col1_of_ne_allOnes {n : ℕ} {μ : n.Partition} (hne : μ ≠ partAllOnes n) :
    Nonempty (Column μ 1) := by
  have hparts_ne : μ.parts ≠ Multiset.replicate n 1 := fun h => hne (Nat.Partition.ext h)
  have hex_ge2 : ∃ p ∈ μ.parts, 2 ≤ p := by
    by_contra hall
    push Not at hall
    have hall1 : ∀ p ∈ μ.parts, p = 1 := fun p hp => by
      have hp_pos : 0 < p := μ.parts_pos hp
      have := hall p hp
      omega
    have hrep : μ.parts = Multiset.replicate (Multiset.card μ.parts) 1 := by
      rw [Multiset.eq_replicate]
      exact ⟨rfl, hall1⟩
    have hcard : Multiset.card μ.parts = n := by
      have hsum := μ.parts_sum
      rw [hrep, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
      exact hsum
    rw [hcard] at hrep
    exact hparts_ne hrep
  obtain ⟨p, hp, hp2⟩ := hex_ge2
  set l := μ.parts.sort (· ≥ ·)
  have hp_mem : p ∈ l := (Multiset.mem_sort _).mpr hp
  have h0_lt : 0 < l.length := List.length_pos_of_ne_nil (List.ne_nil_of_mem hp_mem)
  have hhead_ge : 2 ≤ l[0] := by
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hp_mem
    cases idx with
    | zero => exact hp2
    | succ k =>
      have hpw : l.Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
      have hge := List.pairwise_iff_getElem.mp hpw 0 (k + 1) h0_lt hidx (Nat.zero_lt_succ k)
      exact le_trans hp2 hge
  have hmem : (0, 1) ∈ (diagram μ).cells :=
    (mem_diagram_iff μ 0 1).mpr ⟨h0_lt, show 1 < l[0] by omega⟩
  exact ⟨⟨⟨(0, 1), hmem⟩, rfl⟩⟩

private lemma exists_unique_orderIso_fin {V : Type} [PartialOrder V] [Fintype V]
    (htot : ∀ x y : V, x ≤ y ∨ y ≤ x) :
    ∃! f : Fin (Fintype.card V) ≃ V,
      ∀ i j : Fin (Fintype.card V), i.val + 1 = j.val → f i < f j := by
  let lin : LinearOrder V :=
    { toPartialOrder := inferInstance
      le_total := htot
      toDecidableLE := Classical.decRel _ }
  let e : Fin (Fintype.card V) ≃o V :=
    @Fintype.orderIsoFinOfCardEq V lin _ (Fintype.card V) rfl
  refine ⟨e.toEquiv, ?_, ?_⟩
  · intro i j hij
    exact e.strictMono (show i < j by omega)
  · intro f hf
    have hstrict : StrictMono f := by
      intro a b hab
      have hstep : ∀ d : ℕ, ∀ i j : Fin (Fintype.card V), i.val + d + 1 = j.val → f i < f j := by
        intro d
        induction d with
        | zero => intro i j hij; exact hf i j (by omega)
        | succ d ih =>
          intro i j hij
          let mid : Fin (Fintype.card V) := ⟨i.val + d + 1, by omega⟩
          exact lt_trans (ih i mid rfl) (hf mid j (by omega))
      exact hstep (b.val - a.val - 1) a b (by omega)
    have hcard_lt : ∀ (g : Fin (Fintype.card V) ≃ V), StrictMono g →
        ∀ i : Fin (Fintype.card V),
          (Finset.univ.filter fun v : V => v < g i).card = i.val := by
      intro g hg i
      have himg : (Finset.univ.filter fun v : V => v < g i) =
          (Finset.univ.filter fun k : Fin (Fintype.card V) => k < i).image g := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hv
          refine ⟨g.symm v, ?_, g.apply_symm_apply v⟩
          by_contra hnot
          have hge : i ≤ g.symm v := le_of_not_gt hnot
          have := hg.monotone hge
          rw [g.apply_symm_apply] at this
          exact not_lt_of_ge this hv
        · rintro ⟨k, hk, rfl⟩
          exact hg hk
      rw [himg, Finset.card_image_of_injective _ g.injective]
      have hsub : (Finset.univ.filter fun k : Fin (Fintype.card V) => k < i).card = i.val := by
        have hbij : (Finset.univ.filter fun k : Fin (Fintype.card V) => k < i) =
            Finset.Iio i := by
          ext k; simp
        rw [hbij, Fin.card_Iio]
      exact hsub
    ext i
    have hcf := hcard_lt f hstrict i
    have hce : (Finset.univ.filter fun v : V => v < e i).card = i.val := hcard_lt e.toEquiv e.strictMono i
    rcases htot (f i) (e i) with hle | hge
    · rcases eq_or_lt_of_le hle with hEq | hLt
      · exact hEq
      · exfalso
        have hss : (Finset.univ.filter fun v : V => v < f i) ⊂
            (Finset.univ.filter fun v : V => v < e i) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun v hv => ?_, fun hEq => ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            exact lt_trans hv hLt
          · have hmem : f i ∈ Finset.univ.filter (fun v : V => v < e i) := by simp [hLt]
            rw [← hEq] at hmem
            simp at hmem
        have := Finset.card_lt_card hss
        omega
    · rcases eq_or_lt_of_le hge with hEq | hLt
      · exact hEq.symm
      · exfalso
        have hss : (Finset.univ.filter fun v : V => v < e i) ⊂
            (Finset.univ.filter fun v : V => v < f i) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun v hv => ?_, fun hEq => ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            exact lt_trans hv hLt
          · have hmem : e i ∈ Finset.univ.filter (fun v : V => v < f i) := by simp [hLt]
            rw [← hEq] at hmem
            simp at hmem
        have := Finset.card_lt_card hss
        omega

/-! ### Section 2: Elementary Symmetric Function Identities -/

private lemma esymm_one_eq_sum (n : ℕ) :
    esymm (Fin n) ℤ 1 = ∑ i : Fin n, X i := by
  rw [esymm_eq_sum_subtype]
  let e : {s : Finset (Fin n) // s.card = 1} ≃ Fin n :=
    { toFun := fun s => Classical.choose (Finset.card_eq_one.mp s.2)
      invFun := fun i => ⟨{i}, Finset.card_singleton i⟩
      left_inv := fun s => Subtype.ext (Classical.choose_spec (Finset.card_eq_one.mp s.2)).symm
      right_inv := fun i => by
        have h := Classical.choose_spec (Finset.card_eq_one.mp (Finset.card_singleton i))
        exact (Finset.singleton_injective h).symm }
  refine Fintype.sum_equiv e _ _ fun s => ?_
  have hspec := Classical.choose_spec (Finset.card_eq_one.mp s.2)
  rw [hspec, Finset.prod_singleton]
  rfl

private lemma two_mul_esymm_two (n : ℕ) :
    (2 : MvPolynomial (Fin n) ℤ) * esymm (Fin n) ℤ 2 =
      ∑ p : Fin n × Fin n, if p.1 ≠ p.2 then X p.1 * X p.2 else 0 := by
  rw [esymm_eq_sum_subtype]
  -- Bijection between `Bool × {s : Finset (Fin n) // s.card = 2}` and `{p : Fin n × Fin n // p.1 ≠ p.2}`
  let orient : Bool × {s : Finset (Fin n) // s.card = 2} → {p : Fin n × Fin n // p.1 ≠ p.2} :=
    fun ⟨b, s⟩ =>
      have hne : s.1.Nonempty := Finset.card_pos.mp (by omega)
      let mn := s.1.min' hne
      let mx := s.1.max' hne
      have hlt : mn < mx := by
        refine lt_of_le_of_ne (Finset.min'_le _ _ (Finset.max'_mem _ _)) fun heq => ?_
        have hsub : s.1 ⊆ {mn} := fun x hx =>
          Finset.mem_singleton.mpr (le_antisymm (heq ▸ Finset.le_max' _ x hx) (Finset.min'_le _ x hx))
        have := Finset.card_le_card hsub
        simp [s.2] at this
      if b then ⟨(mn, mx), hlt.ne⟩ else ⟨(mx, mn), hlt.ne.symm⟩
  let unorient : {p : Fin n × Fin n // p.1 ≠ p.2} → Bool × {s : Finset (Fin n) // s.card = 2} :=
    fun p => (decide (p.1.1 < p.1.2), ⟨{p.1.1, p.1.2}, Finset.card_pair p.2⟩)
  have horient_bij : Function.Bijective orient := by
    refine Function.bijective_iff_has_inverse.mpr ⟨unorient, ?_, ?_⟩
    · rintro ⟨b, s⟩
      have hne : s.1.Nonempty := Finset.card_pos.mp (by omega)
      let mn := s.1.min' hne
      let mx := s.1.max' hne
      have hlt : mn < mx := by
        refine lt_of_le_of_ne (Finset.min'_le _ _ (Finset.max'_mem _ _)) fun heq => ?_
        have hsub : s.1 ⊆ {mn} := fun x hx =>
          Finset.mem_singleton.mpr (le_antisymm (heq ▸ Finset.le_max' _ x hx) (Finset.min'_le _ x hx))
        have := Finset.card_le_card hsub
        simp [s.2] at this
      have hseq : s.1 = {mn, mx} := by
        have hsub : ({mn, mx} : Finset (Fin n)) ⊆ s.1 := fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.min'_mem _ _
          · rw [Finset.mem_singleton.mp hx']; exact Finset.max'_mem _ _
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hlt.ne, s.2])).symm
      cases b
      · refine Prod.ext ?_ ?_
        · change decide (mx < mn) = false
          exact decide_eq_false (not_lt.mpr (le_of_lt hlt))
        · apply Subtype.ext
          simp only [orient, unorient, Bool.false_eq_true, ite_false]
          rw [Finset.pair_comm, ← hseq]
      · refine Prod.ext ?_ ?_
        · change decide (mn < mx) = true
          exact decide_eq_true hlt
        · apply Subtype.ext
          simp only [orient, unorient, ite_true]
          exact hseq.symm
    · rintro ⟨⟨u, v⟩, huv⟩
      apply Subtype.ext
      dsimp only [orient, unorient]
      by_cases hlt : u < v
      · have hmn : ({u, v} : Finset (Fin n)).min' _ = u :=
          le_antisymm (Finset.min'_le _ _ (by simp))
            (Finset.le_min' _ _ _ fun x hx => by
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact le_refl _
              · rw [Finset.mem_singleton.mp hx']; exact le_of_lt hlt)
        have hmx : ({u, v} : Finset (Fin n)).max' _ = v :=
          le_antisymm (Finset.max'_le _ _ _ fun x hx => by
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact le_of_lt hlt
              · rw [Finset.mem_singleton.mp hx'])
            (Finset.le_max' _ _ (by simp))
        simp [hlt, hmn, hmx]
      · have hgt : v < u := lt_of_le_of_ne (not_lt.mp hlt) huv.symm
        have hmn : ({u, v} : Finset (Fin n)).min' _ = v :=
          le_antisymm (Finset.min'_le _ _ (by simp))
            (Finset.le_min' _ _ _ fun x hx => by
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact le_of_lt hgt
              · rw [Finset.mem_singleton.mp hx'])
        have hmx : ({u, v} : Finset (Fin n)).max' _ = u :=
          le_antisymm (Finset.max'_le _ _ _ fun x hx => by
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact le_refl _
              · rw [Finset.mem_singleton.mp hx']; exact le_of_lt hgt)
            (Finset.le_max' _ _ (by simp))
        simp [hlt, hmn, hmx]
  have hrhs : (∑ p : Fin n × Fin n, if p.1 ≠ p.2 then (X p.1 : MvPolynomial (Fin n) ℤ) * X p.2 else 0) =
      ∑ p : {p : Fin n × Fin n // p.1 ≠ p.2}, X p.1.1 * X p.1.2 := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype (p := fun p : Fin n × Fin n => p.1 ≠ p.2)
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2)
      (fun _ => by simp) (fun p => (X p.1 : MvPolynomial (Fin n) ℤ) * X p.2)
  rw [hrhs]
  rw [← Fintype.sum_equiv (Equiv.ofBijective orient horient_bij)
    (fun bs => ∏ i ∈ bs.2.1, (X i : MvPolynomial (Fin n) ℤ))
    (fun p => X p.1.1 * X p.1.2)
    (fun ⟨b, s⟩ => by
      have hne : s.1.Nonempty := Finset.card_pos.mp (by omega)
      let mn := s.1.min' hne
      let mx := s.1.max' hne
      have hlt : mn < mx := by
        refine lt_of_le_of_ne (Finset.min'_le _ _ (Finset.max'_mem _ _)) fun heq => ?_
        have hsub : s.1 ⊆ {mn} := fun x hx =>
          Finset.mem_singleton.mpr (le_antisymm (heq ▸ Finset.le_max' _ x hx) (Finset.min'_le _ x hx))
        have := Finset.card_le_card hsub
        simp [s.2] at this
      have hseq : s.1 = {mn, mx} := by
        have hsub : ({mn, mx} : Finset (Fin n)) ⊆ s.1 := fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.min'_mem _ _
          · rw [Finset.mem_singleton.mp hx']; exact Finset.max'_mem _ _
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hlt.ne, s.2])).symm
      rw [hseq, Finset.prod_pair hlt.ne]
      cases b <;> simp [orient, mn, mx, mul_comm])]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, two_mul]

/-! ### Section 3: Unconditional Closure for All Total Orders -/

private lemma total_order_case {V : Type} [PartialOrder V] [Fintype V]
    (htot : ∀ x y : V, x ≤ y ∨ y ≤ x) :
    let n := Fintype.card V
    let table := fun μ : n.Partition => Nat.card {T : Cells μ ≃ V // IsStrong T}
    let entry := fun (μ : n.Partition) (d : Fin n →₀ ℕ) =>
      let l := μ.parts.sort (· ≥ ·)
      Nat.card {f : (i : Fin l.length) → {s : Finset (Fin n) // s.card = l[i.val]} //
        (∑ i, ∑ a ∈ (f i).val, Finsupp.single a 1) = d}
    ∃ slack : n.Partition → ℕ, ∀ d : Fin n →₀ ℕ,
      (Nat.card {c : V → Fin n //
        (∀ x y, Incomparable x y → c x ≠ c y) ∧
          (∑ x, Finsupp.single (c x) 1) = d} : ℤ) =
        ∑ μ, ((table μ : ℤ) + (slack μ : ℤ)) * (entry μ d : ℤ) := by
  intro n table entry
  have hno_inc : ∀ x y : V, ¬ Incomparable x y := fun x y h => by
    rcases htot x y with h1 | h2
    · exact h.1 h1
    · exact h.2 h2
  have htable_zero : ∀ μ : n.Partition, μ ≠ partAllOnes n → table μ = 0 := by
    intro μ hne
    have hempty : IsEmpty {T : Cells μ ≃ V // IsStrong T} := by
      refine ⟨fun ⟨T, _, _, hmatch⟩ => ?_⟩
      obtain ⟨x⟩ := exists_col1_of_ne_allOnes hne
      obtain ⟨f, hf⟩ := hmatch 0
      exact hno_inc _ _ (hf x)
    exact Nat.card_eq_zero.mpr (Or.inl hempty)
  have htable_one : table (partAllOnes n) = 1 := by
    have hl : ((partAllOnes n).parts.sort (· ≥ ·)) = List.replicate n 1 := sort_replicate_one n
    let cellToFin : Cells (partAllOnes n) → Fin n := fun c =>
      ⟨c.1.1, by
        obtain ⟨hi, _⟩ := (mem_diagram_iff (partAllOnes n) c.1.1 c.1.2).mp c.2
        rwa [hl, List.length_replicate] at hi⟩
    let finToCell : Fin n → Cells (partAllOnes n) := fun i =>
      ⟨(i.val, 0), (mem_diagram_iff (partAllOnes n) i.val 0).mpr
        ⟨by rw [hl, List.length_replicate]; exact i.isLt, by simp [hl]⟩⟩
    have hcell_col0 : ∀ c : Cells (partAllOnes n), c.1.2 = 0 := by
      intro c
      obtain ⟨hi, hj⟩ := (mem_diagram_iff (partAllOnes n) c.1.1 c.1.2).mp c.2
      simp only [hl, List.getElem_replicate] at hj
      omega
    let cellEquiv : Fin n ≃ Cells (partAllOnes n) :=
      { toFun := finToCell
        invFun := cellToFin
        left_inv := fun i => Fin.ext rfl
        right_inv := fun c => Subtype.ext (Prod.ext rfl (hcell_col0 c).symm) }
    obtain ⟨f₀, hf₀, hf₀_uniq⟩ := exists_unique_orderIso_fin htot
    let T₀ : Cells (partAllOnes n) ≃ V := cellEquiv.symm.trans f₀
    have hT₀_strong : IsStrong T₀ := by
      refine ⟨?_, ?_, ?_⟩
      · intro x y _ hrow
        exact hf₀ (cellEquiv.symm x) (cellEquiv.symm y) hrow
      · intro x y _ hcol
        have hx0 := hcell_col0 x
        have hy0 := hcell_col0 y
        omega
      · intro j
        have hempty : IsEmpty (Column (partAllOnes n) (j + 1)) := ⟨fun x => by
          have := hcell_col0 x.1; have := x.2; omega⟩
        exact ⟨⟨fun x => (hempty.false x).elim, fun x => (hempty.false x).elim⟩,
          fun x => (hempty.false x).elim⟩
    have huniq : ∀ T : {T : Cells (partAllOnes n) ≃ V // IsStrong T}, T = ⟨T₀, hT₀_strong⟩ := by
      rintro ⟨T, hcol_inc, _, _⟩
      apply Subtype.ext
      have hEq : cellEquiv.trans T = f₀ := hf₀_uniq (cellEquiv.trans T) fun i j hij =>
        hcol_inc (finToCell i) (finToCell j) rfl hij
      ext c
      have := congrFun (congrArg Equiv.toFun hEq) (cellEquiv.symm c)
      simpa [T₀] using this
    have : Unique {T : Cells (partAllOnes n) ≃ V // IsStrong T} :=
      { default := ⟨T₀, hT₀_strong⟩, uniq := huniq }
    exact Nat.card_unique
  have hpoly : chromaticPolynomial V = esymmPart (Fin n) ℤ (partAllOnes n) := by
    have h1 : chromaticPolynomial V = ∑ c : V → Fin n, ∏ x : V, (X (c x) : MvPolynomial (Fin n) ℤ) := by
      unfold chromaticPolynomial
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [if_pos (fun x y h => absurd h (hno_inc x y))]
    rw [h1, ← Fintype.prod_sum, Finset.prod_const, Finset.card_univ]
    rw [← esymm_one_eq_sum n]
    simp only [esymmPart, partAllOnes, Multiset.map_replicate, Multiset.prod_replicate]
    rfl
  refine ⟨fun _ => 0, fun d => ?_⟩
  rw [Finset.sum_eq_single (partAllOnes n)]
  · rw [htable_one]
    simp only [Nat.cast_one, Nat.cast_zero, add_zero, one_mul]
    rw [← coloringEntry V d, ← elementaryEntry (partAllOnes n) d, hpoly]
  · intro μ _ hne
    rw [htable_zero μ hne]
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Section 4: Unconditional Closure for Single-Incomparable-Pair Posets -/

private lemma single_incomparable_table_zero {V : Type} [PartialOrder V] [Fintype V]
    (hcard : 10 < Fintype.card V)
    (a₀ b₀ : V) (hab₀ : a₀ ≠ b₀)
    (hinc_iff : ∀ x y : V, Incomparable x y ↔ (x = a₀ ∧ y = b₀) ∨ (x = b₀ ∧ y = a₀))
    (μ : (Fintype.card V).Partition) (hne : μ ≠ partTwoOnes (n := Fintype.card V) (by omega)) :
    Nat.card {T : Cells μ ≃ V // IsStrong T} = 0 := by
  let n := Fintype.card V
  have hn2 : 2 ≤ n := by omega
  let μ₁ : n.Partition := partTwoOnes hn2
  have hempty : IsEmpty {T : Cells μ ≃ V // IsStrong T} := by
    refine ⟨fun ⟨T, hcol_inc, _, hmatch⟩ => ?_⟩
    by_cases h1 : μ = partAllOnes n
    · subst h1
      have hl0 : ((partAllOnes n).parts.sort (· ≥ ·)) = List.replicate n 1 := sort_replicate_one n
      have hcell_col0 : ∀ c : Cells (partAllOnes n), c.1.2 = 0 := by
        intro c
        obtain ⟨hi, hj⟩ := (mem_diagram_iff (partAllOnes n) c.1.1 c.1.2).mp c.2
        simp only [hl0, List.getElem_replicate] at hj
        omega
      have hmono : ∀ x y : Cells (partAllOnes n), x.1.1 < y.1.1 → T x < T y := by
        intro x y hlt
        have hstep : ∀ d : ℕ, ∀ u v : Cells (partAllOnes n), u.1.1 + d + 1 = v.1.1 → T u < T v := by
          intro d
          induction d with
          | zero =>
            intro u v huv
            exact hcol_inc u v ((hcell_col0 u).trans (hcell_col0 v).symm) (by omega)
          | succ d ih =>
            intro u v huv
            have hv_lt : v.1.1 < n := by
              obtain ⟨hi, _⟩ := (mem_diagram_iff (partAllOnes n) v.1.1 v.1.2).mp v.2
              rwa [hl0, List.length_replicate] at hi
            let mid : Cells (partAllOnes n) :=
              ⟨(u.1.1 + d + 1, 0), (mem_diagram_iff (partAllOnes n) (u.1.1 + d + 1) 0).mpr
                ⟨by rw [hl0, List.length_replicate]; omega, by simp [hl0]⟩⟩
            exact lt_trans (ih u mid rfl)
              (hcol_inc mid v ((hcell_col0 mid).trans (hcell_col0 v).symm) (by omega))
        exact hstep (y.1.1 - x.1.1 - 1) x y (by omega)
      let xa := T.symm a₀
      let xb := T.symm b₀
      have hab_inc : Incomparable a₀ b₀ := (hinc_iff a₀ b₀).mpr (Or.inl ⟨rfl, rfl⟩)
      rcases lt_trichotomy xa.1.1 xb.1.1 with hlt | heq | hgt
      · exact hab_inc.1 (le_of_lt (by simpa [xa, xb] using hmono xa xb hlt))
      · have : xa = xb := Subtype.ext (Prod.ext heq ((hcell_col0 xa).trans (hcell_col0 xb).symm))
        exact hab₀ (by simpa [xa, xb] using congrArg T this)
      · exact hab_inc.2 (le_of_lt (by simpa [xa, xb] using hmono xb xa hgt))
    · set l := μ.parts.sort (· ≥ ·)
      have hlen_pos : 0 < l.length := by
        obtain ⟨⟨c, _⟩⟩ := exists_col1_of_ne_allOnes h1
        obtain ⟨hi, _⟩ := (mem_diagram_iff μ c.1.1 c.1.2).mp c.2
        have hi' : c.1.1 < l.length := hi
        omega
      by_cases hge3 : 3 ≤ l[0]
      · have hc2_mem : (0, 2) ∈ (diagram μ).cells :=
          (mem_diagram_iff μ 0 2).mpr ⟨hlen_pos, show 2 < l[0] by omega⟩
        let c2 : Column μ 2 := ⟨⟨(0, 2), hc2_mem⟩, rfl⟩
        obtain ⟨f1, hf1⟩ := hmatch 1
        obtain ⟨f0, hf0⟩ := hmatch 0
        let c1 : Column μ 1 := f1 c2
        let c0 : Column μ 0 := f0 c1
        have hinc21 : Incomparable (T c2.1) (T c1.1) := hf1 c2
        have hinc10 : Incomparable (T c1.1) (T c0.1) := hf0 c1
        have h20_ne : c2.1 ≠ c0.1 := fun h => by
          have := congrArg (fun u : Cells μ => u.1.2) h
          have h2 : c2.1.1.2 = 2 := c2.2
          have h0 : c0.1.1.2 = 0 := c0.2
          omega
        have hT20_ne : T c2.1 ≠ T c0.1 := fun h => h20_ne (T.injective h)
        rcases (hinc_iff _ _).mp hinc21 with ⟨h2a, h1b⟩ | ⟨h2b, h1a⟩
        · rcases (hinc_iff _ _).mp hinc10 with ⟨h1a, _⟩ | ⟨_, h0a⟩
          · exact hab₀ (h1a.symm.trans h1b)
          · exact hT20_ne (h2a.trans h0a.symm)
        · rcases (hinc_iff _ _).mp hinc10 with ⟨_, h0b⟩ | ⟨h1b, _⟩
          · exact hT20_ne (h2b.trans h0b.symm)
          · exact hab₀ (h1a.symm.trans h1b)
      · have hl0_eq2 : l[0] = 2 := by
          obtain ⟨⟨c, hc1⟩⟩ := exists_col1_of_ne_allOnes h1
          obtain ⟨hi, hj⟩ := (mem_diagram_iff μ c.1.1 c.1.2).mp c.2
          have hpw : l.Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
          have hle : l[c.1.1] ≤ l[0] := by
            by_cases h0 : c.1.1 = 0
            · simp [h0]
            · exact List.pairwise_iff_getElem.mp hpw 0 c.1.1 hlen_pos hi (by omega)
          have h1lt : 1 < l[c.1.1] := hc1 ▸ hj
          omega
        have hlen_ge2 : 2 ≤ l.length := by
          by_contra hlt2
          have hlen1 : l.length = 1 := by omega
          have hl_eq : l = [2] := by
            apply List.ext_getElem (by simp [hlen1])
            intro i hi1 _
            have hi0 : i = 0 := by omega
            subst hi0
            simpa using hl0_eq2
          have hsum : l.sum = n := by
            have : (l : Multiset ℕ).sum = μ.parts.sum := by rw [Multiset.sort_eq]
            rw [← Multiset.sum_coe, this, μ.parts_sum]
          rw [hl_eq] at hsum
          simp at hsum
          omega
        have hl1_eq2 : 2 ≤ l[1] := by
          by_contra hlt2
          have htail1 : ∀ i : ℕ, (hi : i < l.length) → 1 ≤ i → l[i] = 1 := by
            intro i hi hi1
            have hpw : l.Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
            have hle : l[i] ≤ l[1] := by
              rcases eq_or_lt_of_le hi1 with rfl | hgt1
              · exact le_refl _
              · exact List.pairwise_iff_getElem.mp hpw 1 i (by omega) hi hgt1
            have hmem : l[i] ∈ μ.parts := (Multiset.mem_sort _).mp (List.getElem_mem hi)
            have hpos : 0 < l[i] := μ.parts_pos hmem
            omega
          have hl_eq : l = 2 :: List.replicate (l.length - 1) 1 := by
            apply List.ext_getElem
            · simp; omega
            · intro i hi1 _
              cases i with
              | zero => simpa using hl0_eq2
              | succ k =>
                simp only [List.getElem_cons_succ, List.getElem_replicate]
                exact htail1 (k + 1) hi1 (Nat.succ_le_succ (Nat.zero_le k))
          have hsum : l.sum = n := by
            have : (l : Multiset ℕ).sum = μ.parts.sum := by rw [Multiset.sort_eq]
            rw [← Multiset.sum_coe, this, μ.parts_sum]
          rw [hl_eq] at hsum
          simp only [List.sum_cons, List.sum_replicate, smul_eq_mul, mul_one] at hsum
          have hparts_eq : μ.parts = μ₁.parts := by
            have h1' : μ.parts = (l : Multiset ℕ) := (Multiset.sort_eq _ _).symm
            rw [h1', hl_eq, show l.length - 1 = n - 2 by omega]
            rfl
          exact hne (Nat.Partition.ext hparts_eq)
        have hm0 : (0, 1) ∈ (diagram μ).cells :=
          (mem_diagram_iff μ 0 1).mpr ⟨hlen_pos, show 1 < l[0] by omega⟩
        have hm1 : (1, 1) ∈ (diagram μ).cells :=
          (mem_diagram_iff μ 1 1).mpr ⟨show 1 < l.length by omega, show 1 < l[1] by omega⟩
        let x0 : Column μ 1 := ⟨⟨(0, 1), hm0⟩, rfl⟩
        let x1 : Column μ 1 := ⟨⟨(1, 1), hm1⟩, rfl⟩
        obtain ⟨f0, hf0⟩ := hmatch 0
        have hinc0 : Incomparable (T x0.1) (T (f0 x0).1) := hf0 x0
        have hinc1 : Incomparable (T x1.1) (T (f0 x1).1) := hf0 x1
        have hx01_ne : x0 ≠ x1 := fun h => by
          have := congrArg (fun u : Column μ 1 => u.1.1.1) h
          simp [x0, x1] at this
        have hT_ne : T x0.1 ≠ T x1.1 := fun h =>
          hx01_ne (Subtype.ext (T.injective h))
        have hx0_ne_fx1 : T x0.1 ≠ T (f0 x1).1 := fun h => by
          have := congrArg (fun u : Cells μ => u.1.2) (T.injective h)
          have h1' : x0.1.1.2 = 1 := x0.2
          have h0' : (f0 x1).1.1.2 = 0 := (f0 x1).2
          omega
        rcases (hinc_iff _ _).mp hinc0 with ⟨h0a, _⟩ | ⟨h0b, _⟩
        · rcases (hinc_iff _ _).mp hinc1 with ⟨h1a, _⟩ | ⟨_, hf1a⟩
          · exact hT_ne (h0a.trans h1a.symm)
          · exact hx0_ne_fx1 (h0a.trans hf1a.symm)
        · rcases (hinc_iff _ _).mp hinc1 with ⟨_, hf1b⟩ | ⟨h1b, _⟩
          · exact hx0_ne_fx1 (h0b.trans hf1b.symm)
          · exact hT_ne (h0b.trans h1b.symm)
  exact Nat.card_eq_zero.mpr (Or.inl hempty)

private lemma single_incomparable_table_two {V : Type} [PartialOrder V] [Fintype V]
    (hcard : 10 < Fintype.card V)
    (a₀ b₀ : V) (hab₀ : a₀ ≠ b₀)
    (hinc_iff : ∀ x y : V, Incomparable x y ↔ (x = a₀ ∧ y = b₀) ∨ (x = b₀ ∧ y = a₀)) :
    Nat.card {T : Cells (partTwoOnes (n := Fintype.card V) (by omega)) ≃ V // IsStrong T} = 2 := by
  set n := Fintype.card V
  have hn2 : 2 ≤ n := by omega
  let μ₁ : n.Partition := partTwoOnes hn2
  have hl₁ : μ₁.parts.sort (· ≥ ·) = 2 :: List.replicate (n - 2) 1 :=
    sort_two_cons_replicate_one (n - 2)
  have hmem01 : (0, 1) ∈ (diagram μ₁).cells :=
    (mem_diagram_iff μ₁ 0 1).mpr ⟨by simp [hl₁], by simp [hl₁]⟩
  let c01 : Cells μ₁ := ⟨(0, 1), hmem01⟩
  have hcol0_mem : ∀ i : Fin (n - 1), (i.val, 0) ∈ (diagram μ₁).cells := fun i =>
    (mem_diagram_iff μ₁ i.val 0).mpr ⟨by simp [hl₁]; omega, by
      by_cases hi0 : i.val = 0
      · simp [hl₁, hi0]
      · have hk : ∃ k, i.val = k + 1 ∧ k < n - 2 := ⟨i.val - 1, by omega, by omega⟩
        rcases hk with ⟨k, hki, _⟩
        simp [hl₁, hki]⟩
  let col0Cell : Fin (n - 1) → Cells μ₁ := fun i => ⟨(i.val, 0), hcol0_mem i⟩
  have hcell_cases : ∀ c : Cells μ₁, c = c01 ∨ ∃ i : Fin (n - 1), c = col0Cell i := by
    intro c
    obtain ⟨hi, hj⟩ := (mem_diagram_iff μ₁ c.1.1 c.1.2).mp c.2
    have hlen : (μ₁.parts.sort (· ≥ ·)).length = n - 1 := by simp [hl₁]; omega
    by_cases hrow0 : c.1.1 = 0
    · simp only [hl₁, hrow0, List.getElem_cons_zero] at hj
      have : c.1.2 = 0 ∨ c.1.2 = 1 := by omega
      rcases this with hc0 | hc1
      · right; exact ⟨⟨0, by omega⟩, Subtype.ext (Prod.ext hrow0 hc0)⟩
      · left; exact Subtype.ext (Prod.ext hrow0 hc1)
    · have hk : ∃ k, c.1.1 = k + 1 ∧ k < n - 2 := ⟨c.1.1 - 1, by omega, by omega⟩
      rcases hk with ⟨k, hrow, _⟩
      simp only [hl₁, hrow, List.getElem_cons_succ, List.getElem_replicate] at hj
      have hc0 : c.1.2 = 0 := by omega
      right; exact ⟨⟨k + 1, by omega⟩, Subtype.ext (Prod.ext hrow hc0)⟩
  have hcard_cells : Fintype.card (Cells μ₁) = n := by
    let eOpt : Option (Fin (n - 1)) ≃ Cells μ₁ :=
      { toFun := fun o => Option.elim o c01 col0Cell
        invFun := fun c => if c = c01 then none else some ⟨c.1.1, by
          obtain ⟨hi, _⟩ := (mem_diagram_iff μ₁ c.1.1 c.1.2).mp c.2
          simp only [hl₁, List.length_cons, List.length_replicate] at hi
          omega⟩
        left_inv := fun o => by
          cases o with
          | none => simp
          | some i =>
            have hne : col0Cell i ≠ c01 := fun h => by
              have := congrArg (fun u : Cells μ₁ => u.1.2) h
              simp [col0Cell, c01] at this
            simp [hne, col0Cell]
        right_inv := fun c => by
          rcases hcell_cases c with rfl | ⟨i, rfl⟩
          · simp
          · have hne : col0Cell i ≠ c01 := fun h => by
              have := congrArg (fun u : Cells μ₁ => u.1.2) h
              simp [col0Cell, c01] at this
            simp [hne, col0Cell] }
    rw [← Fintype.card_congr eOpt, Fintype.card_option, Fintype.card_fin]
    omega
  have hbuild : ∀ (x y : V), (x = a₀ ∧ y = b₀) ∨ (x = b₀ ∧ y = a₀) →
      ∃! T : {T : Cells μ₁ ≃ V // IsStrong T}, T.1 c01 = x := by
    intro x y hxy
    have hne_xy : x ≠ y := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hab₀; exact hab₀.symm
    have htot_sub : ∀ u v : {v : V // v ≠ x}, u ≤ v ∨ v ≤ u := by
      intro u v
      by_contra hnot
      have hinc : Incomparable u.1 v.1 := by
        push Not at hnot
        exact ⟨hnot.1, hnot.2⟩
      rcases (hinc_iff u.1 v.1).mp hinc with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact u.2 hu
      · exact v.2 hv
      · exact v.2 hv
      · exact u.2 hu
    have hcard_sub : Fintype.card {v : V // v ≠ x} = n - 1 := by
      let eEr : {v : V // v ≠ x} ≃ ↥(Finset.univ.erase x) :=
        { toFun := fun v => ⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩⟩
          invFun := fun v => ⟨v.1, (Finset.mem_erase.mp v.2).1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr eEr, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ]
    obtain ⟨f₀, hf₀, hf₀_uniq⟩ := exists_unique_orderIso_fin htot_sub
    let eSub : Fin (n - 1) ≃ {v : V // v ≠ x} :=
      (finCongr hcard_sub.symm).trans f₀
    have heSub_inc : ∀ i j : Fin (n - 1), i.val + 1 = j.val → (eSub i).1 < (eSub j).1 := by
      intro i j hij
      exact hf₀ (finCongr hcard_sub.symm i) (finCongr hcard_sub.symm j) (by simpa using hij)
    let toV : Cells μ₁ → V := fun c =>
      if c = c01 then x else
        (eSub ⟨c.1.1, by
          obtain ⟨hi, _⟩ := (mem_diagram_iff μ₁ c.1.1 c.1.2).mp c.2
          simp only [hl₁, List.length_cons, List.length_replicate] at hi
          omega⟩).1
    have htoV_c01 : toV c01 = x := by simp [toV]
    have htoV_col0 : ∀ i : Fin (n - 1), toV (col0Cell i) = (eSub i).1 := by
      intro i
      have hne_c : col0Cell i ≠ c01 := fun h => by
        have := congrArg (fun u : Cells μ₁ => u.1.2) h
        simp [col0Cell, c01] at this
      simp [toV, hne_c, col0Cell]
    have htoV_inj : Function.Injective toV := by
      intro u v huv
      rcases hcell_cases u with rfl | ⟨i, rfl⟩ <;> rcases hcell_cases v with rfl | ⟨j, rfl⟩
      · rfl
      · rw [htoV_c01, htoV_col0] at huv; exact absurd huv.symm (eSub j).2
      · rw [htoV_col0, htoV_c01] at huv; exact absurd huv (eSub i).2
      · rw [htoV_col0, htoV_col0] at huv; exact congrArg col0Cell (eSub.injective (Subtype.ext huv))
    let T : Cells μ₁ ≃ V := Equiv.ofBijective toV
      ((Fintype.bijective_iff_injective_and_card toV).mpr ⟨htoV_inj, hcard_cells⟩)
    have hT_c01 : T c01 = x := htoV_c01
    have hT_col0 : ∀ i : Fin (n - 1), T (col0Cell i) = (eSub i).1 := htoV_col0
    have hT_strong : IsStrong T := by
      refine ⟨?_, ?_, ?_⟩
      · intro u v hcol hrow
        rcases hcell_cases u with rfl | ⟨i, rfl⟩ <;> rcases hcell_cases v with rfl | ⟨j, rfl⟩
        · simp [c01] at hrow
        · simp [c01, col0Cell] at hcol
        · simp [c01, col0Cell] at hcol
        · rw [hT_col0, hT_col0]; exact heSub_inc i j hrow
      · intro u v hrow hcol
        rcases hcell_cases u with rfl | ⟨i, rfl⟩ <;> rcases hcell_cases v with rfl | ⟨j, rfl⟩
        · simp [c01] at hcol
        · simp [c01, col0Cell] at hcol
        · have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by simpa [c01, col0Cell] using hrow)
          rw [hi0, hT_c01, hT_col0]
          intro hlt
          let jy : Fin (n - 1) := eSub.symm ⟨y, hne_xy.symm⟩
          have hle_y : (eSub ⟨0, by omega⟩).1 ≤ y := by
            have h0le : (0 : ℕ) ≤ jy.val := Nat.zero_le _
            rcases eq_or_lt_of_le h0le with hEq | hLt
            · have hfin : (⟨0, by omega⟩ : Fin (n - 1)) = jy := Fin.ext hEq
              have := congrArg (fun k => (eSub k).1) hfin
              simpa [jy] using le_of_eq this
            · have hstep : ∀ d : ℕ, ∀ p q : Fin (n - 1), p.val + d + 1 = q.val → (eSub p).1 < (eSub q).1 := by
                intro d
                induction d with
                | zero => intro p q hpq; exact heSub_inc p q (by omega)
                | succ d ih =>
                  intro p q hpq
                  exact lt_trans (ih p ⟨p.val + d + 1, by omega⟩ rfl)
                    (heSub_inc ⟨p.val + d + 1, by omega⟩ q (by omega))
              have hlt' := hstep (jy.val - 1) ⟨0, by omega⟩ jy (by dsimp; omega)
              have hy_eq : (eSub jy).1 = y := by simp [jy]
              exact le_of_lt (hy_eq ▸ hlt')
          have hxy_inc : Incomparable x y := (hinc_iff x y).mpr hxy
          exact hxy_inc.1 (le_of_lt (lt_of_lt_of_le hlt hle_y))
        · simp [col0Cell] at hcol
      · intro j
        cases j with
        | zero =>
          let jy : Fin (n - 1) := eSub.symm ⟨y, hne_xy.symm⟩
          have hcol1_eq : ∀ u : Column μ₁ (0 + 1), u.1 = c01 := fun u => by
            rcases hcell_cases u.1 with h | ⟨i, hi⟩
            · exact h
            · have := u.2; rw [hi] at this; simp [col0Cell] at this
          let f0 : Column μ₁ (0 + 1) ↪ Column μ₁ 0 :=
            ⟨fun _ => ⟨col0Cell jy, rfl⟩,
             fun u v _ => Subtype.ext ((hcol1_eq u).trans (hcol1_eq v).symm)⟩
          refine ⟨f0, fun u => ?_⟩
          show Incomparable (T u.1) (T (col0Cell jy))
          rw [hcol1_eq u, hT_c01, hT_col0]
          have hy_eq : (eSub jy).1 = y := by simp [jy]
          rw [hy_eq]
          exact (hinc_iff x y).mpr hxy
        | succ k =>
          have hempty : IsEmpty (Column μ₁ (k + 2)) := ⟨fun u => by
            rcases hcell_cases u.1 with h | ⟨i, hi⟩
            · have := u.2; rw [h] at this; simp [c01] at this
            · have := u.2; rw [hi] at this; simp [col0Cell] at this⟩
          exact ⟨⟨fun u => (hempty.false u).elim, fun u => (hempty.false u).elim⟩,
            fun u => (hempty.false u).elim⟩
    refine ⟨⟨T, hT_strong⟩, hT_c01, ?_⟩
    rintro ⟨T', hT'col, _, _⟩ hT'c01
    apply Subtype.ext
    let gFun : Fin (Fintype.card {v : V // v ≠ x}) → {v : V // v ≠ x} := fun i =>
      ⟨T' (col0Cell (finCongr hcard_sub i)), fun h => by
        have hceq := T'.injective (h.trans hT'c01.symm)
        have := congrArg (fun u : Cells μ₁ => u.1.2) hceq
        simp [col0Cell, c01] at this⟩
    have hg_inj : Function.Injective gFun := fun i j hij => by
      have h1 : T' (col0Cell (finCongr hcard_sub i)) = T' (col0Cell (finCongr hcard_sub j)) :=
        congrArg Subtype.val hij
      have h2 := congrArg (fun u : Cells μ₁ => u.1.1) (T'.injective h1)
      exact Fin.ext (by simpa [col0Cell] using h2)
    let g : Fin (Fintype.card {v : V // v ≠ x}) ≃ {v : V // v ≠ x} :=
      Equiv.ofBijective gFun ((Fintype.bijective_iff_injective_and_card gFun).mpr
        ⟨hg_inj, by rw [Fintype.card_fin]⟩)
    have hg_eq : g = f₀ := hf₀_uniq g fun i j hij =>
      hT'col (col0Cell (finCongr hcard_sub i)) (col0Cell (finCongr hcard_sub j)) rfl
        (by simpa [col0Cell] using hij)
    ext c
    rcases hcell_cases c with rfl | ⟨i, rfl⟩
    · exact hT'c01.trans hT_c01.symm
    · rw [hT_col0]
      have h1 := congrFun (congrArg Equiv.toFun hg_eq) (finCongr hcard_sub.symm i)
      have hval : (g (finCongr hcard_sub.symm i)).1 = (f₀ (finCongr hcard_sub.symm i)).1 :=
        congrArg Subtype.val h1
      simpa [g, gFun, eSub] using hval
  obtain ⟨Ta, hTa_val, hTa_uniq⟩ := hbuild a₀ b₀ (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨Tb, hTb_val, hTb_uniq⟩ := hbuild b₀ a₀ (Or.inr ⟨rfl, rfl⟩)
  have hTab_ne : Ta ≠ Tb := fun h =>
    hab₀ (hTa_val.symm.trans ((congrArg (fun t => t.1 c01) h).trans hTb_val))
  have hfin_eq : (Finset.univ : Finset {T : Cells μ₁ ≃ V // IsStrong T}) = {Ta, Tb} := by
    ext T
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    obtain ⟨f0, hf0⟩ := T.2.2.2 0
    have hinc := hf0 ⟨c01, rfl⟩
    rcases (hinc_iff _ _).mp hinc with ⟨ha, _⟩ | ⟨hb, _⟩
    · left; exact hTa_uniq T ha
    · right; exact hTb_uniq T hb
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, hfin_eq, Finset.card_pair hTab_ne]

private lemma single_incomparable_poly {V : Type} [PartialOrder V] [Fintype V]
    (hcard : 10 < Fintype.card V)
    (a₀ b₀ : V) (hab₀ : a₀ ≠ b₀)
    (hinc_iff : ∀ x y : V, Incomparable x y ↔ (x = a₀ ∧ y = b₀) ∨ (x = b₀ ∧ y = a₀)) :
    chromaticPolynomial V =
      (2 : MvPolynomial (Fin (Fintype.card V)) ℤ) *
        esymmPart (Fin (Fintype.card V)) ℤ (partTwoOnes (n := Fintype.card V) (by omega)) := by
  let n := Fintype.card V
  let remV : Finset V := (Finset.univ.erase a₀).erase b₀
  have hrem_card : remV.card = n - 2 := by
    have h1 : (Finset.univ.erase a₀ : Finset V).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hb_mem : b₀ ∈ (Finset.univ.erase a₀ : Finset V) :=
      Finset.mem_erase.mpr ⟨hab₀.symm, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hb_mem, h1]
    omega
  let eRem : Fin (n - 2) ≃ ↥remV :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hrem_card])).symm
  let split : (V → Fin n) ≃ (Fin n × Fin n) × (Fin (n - 2) → Fin n) :=
    { toFun := fun c => ((c a₀, c b₀), fun i => c (eRem i).1)
      invFun := fun ⟨⟨ca, cb⟩, cr⟩ x =>
        if hxa : x = a₀ then ca
        else if hxb : x = b₀ then cb
        else cr (eRem.symm ⟨x, Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ _⟩⟩⟩)
      left_inv := fun c => by
        funext x
        by_cases hxa : x = a₀
        · subst hxa; simp
        · by_cases hxb : x = b₀
          · subst hxb; simp [hxa]
          · simp [hxa, hxb]
      right_inv := fun ⟨⟨ca, cb⟩, cr⟩ => by
        refine Prod.ext (Prod.ext (by simp) (by simp [hab₀.symm])) ?_
        funext i
        have hx := (eRem i).2
        have hxb : (eRem i).1 ≠ b₀ := (Finset.mem_erase.mp hx).1
        have hxa : (eRem i).1 ≠ a₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [hxa, hxb] }
  have hchrom : chromaticPolynomial V =
      (∑ p : Fin n × Fin n, if p.1 ≠ p.2 then (X p.1 : MvPolynomial (Fin n) ℤ) * X p.2 else 0) *
      (∑ g : Fin (n - 2) → Fin n, ∏ i : Fin (n - 2), (X (g i) : MvPolynomial (Fin n) ℤ)) := by
    unfold chromaticPolynomial
    have hsum_eq := Fintype.sum_equiv split
      (fun c : V → Fin n =>
        if ∀ x y : V, Incomparable x y → c x ≠ c y then
          ∏ x : V, (X (c x) : MvPolynomial (Fin n) ℤ)
        else 0)
      (fun q : (Fin n × Fin n) × (Fin (n - 2) → Fin n) =>
        (if q.1.1 ≠ q.1.2 then (X q.1.1 : MvPolynomial (Fin n) ℤ) * X q.1.2 else 0) *
        (∏ i : Fin (n - 2), (X (q.2 i) : MvPolynomial (Fin n) ℤ)))
      (fun c => by
        have hcond : (∀ x y : V, Incomparable x y → c x ≠ c y) ↔ c a₀ ≠ c b₀ := by
          constructor
          · intro h; exact h a₀ b₀ ((hinc_iff a₀ b₀).mpr (Or.inl ⟨rfl, rfl⟩))
          · intro h x y hinc
            rcases (hinc_iff x y).mp hinc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h
            · exact h.symm
        have hprod : (∏ x : V, (X (c x) : MvPolynomial (Fin n) ℤ)) =
            (X (c a₀) * X (c b₀)) * ∏ i : Fin (n - 2), X (c (eRem i).1) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₀)]
          have hb_mem : b₀ ∈ (Finset.univ.erase a₀ : Finset V) :=
            Finset.mem_erase.mpr ⟨hab₀.symm, Finset.mem_univ _⟩
          rw [← Finset.mul_prod_erase (Finset.univ.erase a₀) _ hb_mem, ← mul_assoc]
          congr 1
          rw [← Finset.prod_coe_sort remV (fun x => (X (c x) : MvPolynomial (Fin n) ℤ))]
          exact (Fintype.prod_equiv eRem (fun i => (X (c (eRem i).1) : MvPolynomial (Fin n) ℤ))
            (fun x => (X (c x.1) : MvPolynomial (Fin n) ℤ)) (fun _ => rfl)).symm
        change (if ∀ x y : V, Incomparable x y → c x ≠ c y then
            ∏ x : V, (X (c x) : MvPolynomial (Fin n) ℤ) else 0) =
          (if c a₀ ≠ c b₀ then (X (c a₀) : MvPolynomial (Fin n) ℤ) * X (c b₀) else 0) *
          (∏ i : Fin (n - 2), (X (c (eRem i).1) : MvPolynomial (Fin n) ℤ))
        by_cases hne : c a₀ ≠ c b₀
        · rw [if_pos (hcond.mpr hne), if_pos hne, hprod]
        · rw [if_neg (fun h => hne (hcond.mp h)), if_neg hne, zero_mul])
    rw [hsum_eq, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
  rw [hchrom, ← two_mul_esymm_two n, ← Fintype.prod_sum, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← esymm_one_eq_sum n, mul_assoc]
  congr 1
  simp only [esymmPart, partTwoOnes, Multiset.map_cons, Multiset.prod_cons,
    Multiset.map_replicate, Multiset.prod_replicate]
  rfl

private lemma single_incomparable_case {V : Type} [PartialOrder V] [Fintype V]
    (hcard : 10 < Fintype.card V)
    (a₀ b₀ : V) (hab₀ : a₀ ≠ b₀)
    (hinc_iff : ∀ x y : V, Incomparable x y ↔ (x = a₀ ∧ y = b₀) ∨ (x = b₀ ∧ y = a₀)) :
    let n := Fintype.card V
    let table := fun μ : n.Partition => Nat.card {T : Cells μ ≃ V // IsStrong T}
    let entry := fun (μ : n.Partition) (d : Fin n →₀ ℕ) =>
      let l := μ.parts.sort (· ≥ ·)
      Nat.card {f : (i : Fin l.length) → {s : Finset (Fin n) // s.card = l[i.val]} //
        (∑ i, ∑ a ∈ (f i).val, Finsupp.single a 1) = d}
    ∃ slack : n.Partition → ℕ, ∀ d : Fin n →₀ ℕ,
      (Nat.card {c : V → Fin n //
        (∀ x y, Incomparable x y → c x ≠ c y) ∧
          (∑ x, Finsupp.single (c x) 1) = d} : ℤ) =
        ∑ μ, ((table μ : ℤ) + (slack μ : ℤ)) * (entry μ d : ℤ) := by
  intro n table entry
  have hn2 : 2 ≤ n := by omega
  let μ₁ : n.Partition := partTwoOnes hn2
  have hpoly : chromaticPolynomial V =
      (2 : MvPolynomial (Fin n) ℤ) * esymmPart (Fin n) ℤ μ₁ :=
    single_incomparable_poly hcard a₀ b₀ hab₀ hinc_iff
  refine ⟨fun _ => 0, fun d => ?_⟩
  rw [Finset.sum_eq_single μ₁]
  · dsimp only [table]
    rw [single_incomparable_table_two hcard a₀ b₀ hab₀ hinc_iff]
    simp only [Nat.cast_ofNat, Nat.cast_zero, add_zero]
    rw [← coloringEntry V d, ← elementaryEntry μ₁ d, hpoly,
      show (2 : MvPolynomial (Fin n) ℤ) = C 2 from rfl, coeff_C_mul]
  · intro μ _ hne
    dsimp only [table]
    rw [single_incomparable_table_zero hcard a₀ b₀ hab₀ hinc_iff μ hne]
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Section 5: Reduced `(2 + 2)`-Free and `2 + 2`-Containing Regimes -/

/-- `(2 + 2)`-free `(3 + 1)`-free posets (unit interval orders) of order `> 10` containing a
3-chain and at least two distinct incomparable pairs. -/
def H1 : Prop :=
  ∀ (V : Type) [PartialOrder V] [Fintype V], IsThreePlusOneFree V →
    (10 < Fintype.card V ∧ ∃ x y z : V, x < y ∧ y < z) →
    (¬ ∀ x y : V, x ≤ y ∨ y ≤ x) →
    (¬ ∃ a b : V, a ≠ b ∧ ∀ x y : V, Incomparable x y ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
    (∀ a b c d : V, a < b → c < d → Incomparable a c → Incomparable a d →
      Incomparable b c → ¬ Incomparable b d) →
    let n := Fintype.card V
    let table := fun μ : n.Partition => Nat.card {T : Cells μ ≃ V // IsStrong T}
    let entry := fun (μ : n.Partition) (d : Fin n →₀ ℕ) =>
      let l := μ.parts.sort (· ≥ ·)
      Nat.card {f : (i : Fin l.length) → {s : Finset (Fin n) // s.card = l[i.val]} //
        (∑ i, ∑ a ∈ (f i).val, Finsupp.single a 1) = d}
    ∃ slack : n.Partition → ℕ, ∀ d : Fin n →₀ ℕ,
      (Nat.card {c : V → Fin n //
        (∀ x y, Incomparable x y → c x ≠ c y) ∧
          (∑ x, Finsupp.single (c x) 1) = d} : ℤ) =
        ∑ μ, ((table μ : ℤ) + (slack μ : ℤ)) * (entry μ d : ℤ)

/-- Non-unit-interval `(3 + 1)`-free posets of order `> 10` containing a 3-chain, at least two
incomparable pairs, and an induced `2 + 2`. -/
def H2 : Prop :=
  ∀ (V : Type) [PartialOrder V] [Fintype V], IsThreePlusOneFree V →
    (10 < Fintype.card V ∧ ∃ x y z : V, x < y ∧ y < z) →
    (¬ ∀ x y : V, x ≤ y ∨ y ≤ x) →
    (¬ ∃ a b : V, a ≠ b ∧ ∀ x y : V, Incomparable x y ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
    (∃ a b c d : V, a < b ∧ c < d ∧ Incomparable a c ∧ Incomparable a d ∧
      Incomparable b c ∧ Incomparable b d) →
    let n := Fintype.card V
    let table := fun μ : n.Partition => Nat.card {T : Cells μ ≃ V // IsStrong T}
    let entry := fun (μ : n.Partition) (d : Fin n →₀ ℕ) =>
      let l := μ.parts.sort (· ≥ ·)
      Nat.card {f : (i : Fin l.length) → {s : Finset (Fin n) // s.card = l[i.val]} //
        (∑ i, ∑ a ∈ (f i).val, Finsupp.single a 1) = d}
    ∃ slack : n.Partition → ℕ, ∀ d : Fin n →₀ ℕ,
      (Nat.card {c : V → Fin n //
        (∀ x y, Incomparable x y → c x ≠ c y) ∧
          (∑ x, Finsupp.single (c x) 1) = d} : ℤ) =
        ∑ μ, ((table μ : ℤ) + (slack μ : ℤ)) * (entry μ d : ℤ)

theorem main : H1 → H2 → OMA.R_arxiv_2509_02841_R1.H2 := by
  intro h1 h2 V _ _ h31 hord
  by_cases htot : ∀ x y : V, x ≤ y ∨ y ≤ x
  · exact total_order_case htot
  · by_cases hsing : ∃ a b : V, a ≠ b ∧
        ∀ x y : V, Incomparable x y ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a)
    · obtain ⟨a, b, hab, hiff⟩ := hsing
      exact single_incomparable_case hord.1 a b hab hiff
    · by_cases h22 : ∀ a b c d : V, a < b → c < d → Incomparable a c → Incomparable a d →
          Incomparable b c → ¬ Incomparable b d
      · exact h1 V h31 hord htot hsing h22
      · push Not at h22
        exact h2 V h31 hord htot hsing h22

end OMA.R_arxiv_2509_02841_R1_H2_R1
