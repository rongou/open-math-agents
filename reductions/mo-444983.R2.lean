import OMAStatements.S_mo_444983

/-! Credit: @bigdegenenergy.

The first extension count detects whether the shape is a nonempty rectangle.
The remaining conjecture concerns pairs on the same side of this distinction.
-/

namespace OMA.R_mo_444983_R2

open OMA.S_mo_444983 (ext)

/-- A nonempty rectangle and a shape that is not a nonempty rectangle
are distinguished by their one-cell extensions. -/
def H1 : Prop :=
  ∀ μ ν : YoungDiagram,
    (∃ r w : ℕ, 0 < r ∧ 0 < w ∧ ∀ i j : ℕ, (i, j) ∈ μ ↔ i < r ∧ j < w) →
    (¬ ∃ r w : ℕ, 0 < r ∧ 0 < w ∧ ∀ i j : ℕ, (i, j) ∈ ν ↔ i < r ∧ j < w) →
    ext μ 1 ≠ ext ν 1

/-- The unresolved comparison: both shapes are nonempty rectangles, or neither is. -/
def H2 : Prop :=
  ∀ μ ν : YoungDiagram,
    ((∃ r w : ℕ, 0 < r ∧ 0 < w ∧ ∀ i j : ℕ, (i, j) ∈ μ ↔ i < r ∧ j < w) ↔
     (∃ r w : ℕ, 0 < r ∧ 0 < w ∧ ∀ i j : ℕ, (i, j) ∈ ν ↔ i < r ∧ j < w)) →
    (∀ k : ℕ, ext μ k = ext ν k) → ν = μ ∨ ν = μ.transpose

-- The endpoint identifies a chain of length one, and the new cell identifies its endpoint.
lemma one_step_count (μ : YoungDiagram) :
    ext μ 1 = {x : ℕ × ℕ | x ∉ μ ∧ ∀ y, y ≤ x → y ≠ x → y ∈ μ}.ncard := by
  classical
  let C : Set (Fin 2 → YoungDiagram) := {c | c 0 = μ ∧
    ∀ i : Fin 1, c i.castSucc ≤ c i.succ ∧ (c i.succ).cells.card = (c i.castSucc).cells.card + 1}
  let D : Set YoungDiagram := {ν | μ ≤ ν ∧ ν.cells.card = μ.cells.card + 1}
  let A : Set (ℕ × ℕ) := {x | x ∉ μ ∧ ∀ y, y ≤ x → y ≠ x → y ∈ μ}
  change C.ncard = A.ncard
  have hCD : Set.BijOn (fun c : Fin 2 → YoungDiagram => c 1) C D := by
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      change c 0 = μ ∧ _ at hc
      have h : c 0 ≤ c 1 ∧ (c 1).cells.card = (c 0).cells.card + 1 := hc.2 0
      change μ ≤ c 1 ∧ (c 1).cells.card = μ.cells.card + 1
      simpa only [hc.1] using h
    · intro c hc d hd he
      funext i
      change c 0 = μ ∧ _ at hc
      change d 0 = μ ∧ _ at hd
      fin_cases i
      · exact hc.1.trans hd.1.symm
      · exact he
    · intro ν hν
      change μ ≤ ν ∧ ν.cells.card = μ.cells.card + 1 at hν
      refine ⟨Fin.cases μ (fun _ : Fin 1 => ν), ⟨rfl, ?_⟩, ?_⟩
      · intro i
        fin_cases i
        exact hν
      · rfl
  let add : (ℕ × ℕ) → YoungDiagram := fun x =>
    if hx : x ∈ A then
      ⟨insert x μ.cells, by
        intro b a hab hb
        change b ∈ insert x μ.cells at hb
        change a ∈ insert x μ.cells
        rcases Finset.mem_insert.mp hb with hbx | hb
        · subst b
          by_cases hax : a = x
          · exact Finset.mem_insert.mpr (Or.inl hax)
          · exact Finset.mem_insert.mpr (Or.inr (hx.2 a hab hax))
        · exact Finset.mem_insert.mpr (Or.inr (μ.isLowerSet hab hb))⟩
    else μ
  have hadd : ∀ x ∈ A, (add x).cells = insert x μ.cells := by
    intro x hx
    unfold add
    rw [dif_pos hx]
  have hAD : Set.BijOn add A D := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      change μ ≤ add x ∧ (add x).cells.card = μ.cells.card + 1
      rw [← YoungDiagram.cells_subset_iff, hadd x hx]
      exact ⟨Finset.subset_insert _ _, Finset.card_insert_of_notMem hx.1⟩
    · intro x hx y hy he
      have hh : x ∈ (add x).cells := by simp [hadd x hx]
      rw [he, hadd y hy] at hh
      exact Finset.eq_of_mem_insert_of_notMem hh hx.1
    · intro ν hν
      change μ ≤ ν ∧ ν.cells.card = μ.cells.card + 1 at hν
      have hsub := YoungDiagram.cells_subset_iff.mpr hν.1
      have hone : (ν.cells \ μ.cells).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub, hν.2, Nat.add_sub_cancel_left]
      obtain ⟨x, hsing⟩ := Finset.card_eq_one.mp hone
      have hmem : x ∈ ν.cells \ μ.cells := by rw [hsing]; simp
      obtain ⟨hxν, hxμ⟩ := Finset.mem_sdiff.mp hmem
      have hrest : ∀ y ∈ ν.cells, y ≠ x → y ∈ μ.cells := by
        intro y hy hne
        by_contra hn
        have hh : y ∈ ν.cells \ μ.cells := Finset.mem_sdiff.mpr ⟨hy, hn⟩
        rw [hsing, Finset.mem_singleton] at hh
        exact hne hh
      have hx : x ∈ A := ⟨hxμ, fun y hle hne => hrest y (ν.isLowerSet hle hxν) hne⟩
      refine ⟨x, hx, YoungDiagram.ext ?_⟩
      rw [hadd x hx]
      ext y
      rw [Finset.mem_insert]
      constructor
      · rintro (rfl | hy)
        · exact hxν
        · exact hsub hy
      · intro hy
        by_cases h : y = x
        · exact Or.inl h
        · exact Or.inr (hrest y hy h)
  exact hCD.ncard_eq.trans hAD.ncard_eq.symm

private lemma first_count_eq_two (μ : YoungDiagram) :
    ext μ 1 = 2 ↔
      ∃ r w : ℕ, 0 < r ∧ 0 < w ∧ ∀ i j : ℕ, (i, j) ∈ μ ↔ i < r ∧ j < w := by
  classical
  rw [one_step_count]
  let A : Set (ℕ × ℕ) := {x | x ∉ μ ∧ ∀ y, y ≤ x → y ≠ x → y ∈ μ}
  change A.ncard = 2 ↔ _
  let r := μ.colLen 0
  let w := μ.rowLen 0
  have hr (i : ℕ) : (i, 0) ∈ μ ↔ i < r := YoungDiagram.mem_iff_lt_colLen
  have hw (j : ℕ) : (0, j) ∈ μ ↔ j < w := YoungDiagram.mem_iff_lt_rowLen
  have hbox {x : ℕ × ℕ} (hx : x ∈ μ) : x.1 < r ∧ x.2 < w :=
    ⟨(hr x.1).mp (μ.isLowerSet (show (x.1, 0) ≤ x from ⟨le_rfl, Nat.zero_le _⟩) hx),
     (hw x.2).mp (μ.isLowerSet (show (0, x.2) ≤ x from ⟨Nat.zero_le _, le_rfl⟩) hx)⟩
  let b : ℕ × ℕ := (r, 0)
  let a : ℕ × ℕ := (0, w)
  have hb : b ∈ A := by
    refine ⟨fun h => (lt_irrefl r) ((hr r).mp h), ?_⟩
    rintro ⟨i, j⟩ hle hne
    change i ≤ r ∧ j ≤ 0 at hle
    obtain rfl : j = 0 := by omega
    apply (hr i).mpr
    by_contra! hi
    exact hne (congrArg (fun n : ℕ => (n, 0)) (by omega : i = r))
  have ha : a ∈ A := by
    refine ⟨fun h => (lt_irrefl w) ((hw w).mp h), ?_⟩
    rintro ⟨i, j⟩ hle hne
    change i ≤ 0 ∧ j ≤ w at hle
    obtain rfl : i = 0 := by omega
    apply (hw j).mpr
    by_contra! hj
    exact hne (congrArg (fun n : ℕ => (0, n)) (by omega : j = w))
  have hbound {x : ℕ × ℕ} (hx : x ∈ A) : x.1 ≤ r ∧ x.2 ≤ w := by
    constructor
    · by_contra! h
      exact hb.1 (hx.2 b ⟨h.le, Nat.zero_le _⟩ (fun e => h.ne (congrArg Prod.fst e)))
    · by_contra! h
      exact ha.1 (hx.2 a ⟨Nat.zero_le _, h.le⟩ (fun e => h.ne (congrArg Prod.snd e)))
  have hfin : A.Finite := (Set.finite_Iic (r, w)).subset (fun _ hx => hbound hx)
  constructor
  · intro htwo
    have hzero : (0, 0) ∈ μ := by
      by_contra hn
      have hA : A = {((0, 0) : ℕ × ℕ)} := by
        ext x
        rw [Set.mem_singleton_iff]
        constructor
        · intro hx
          by_contra hne
          exact hn (hx.2 (0, 0) ⟨Nat.zero_le _, Nat.zero_le _⟩ (fun e => hne e.symm))
        · rintro rfl
          refine ⟨hn, ?_⟩
          rintro ⟨i,j⟩ hle hne
          change i ≤ 0 ∧ j ≤ 0 at hle
          obtain rfl : i = 0 := by omega
          obtain rfl : j = 0 := by omega
          exact (hne rfl).elim
      rw [hA, Set.ncard_singleton] at htwo
      omega
    have hrpos : 0 < r := (hr 0).mp hzero
    have hwpos : 0 < w := (hw 0).mp hzero
    have hab : a ≠ b := fun e => Nat.ne_of_gt hrpos (congrArg Prod.fst e).symm
    refine ⟨r, w, hrpos, hwpos, fun i j => ⟨fun h => hbox h, ?_⟩⟩
    intro hij
    by_contra hn
    -- A missing cell strictly inside the bounding rectangle yields a third addable cell.
    have hex : ∃ n : ℕ, ∃ x : ℕ × ℕ, x ≤ (i, j) ∧ x ∉ μ ∧ x.1 + x.2 = n :=
      ⟨i+j, (i,j), le_rfl, hn, rfl⟩
    obtain ⟨x, hxi, hxm, hsum⟩ := Nat.find_spec hex
    have hx : x ∈ A := by
      refine ⟨hxm, fun y hy hne => ?_⟩
      by_contra hym
      have hmin := Nat.find_min' hex ⟨y, hy.trans hxi, hym, rfl⟩
      change y.1 ≤ x.1 ∧ y.2 ≤ x.2 at hy
      have heq : y = x := Prod.ext (by omega) (by omega)
      exact hne heq
    have hxi' : x.1 ≤ i ∧ x.2 ≤ j := hxi
    have hxa : x ≠ a := by
      intro he
      have he' : x.2 = w := congrArg Prod.snd he
      omega
    have hxb : x ≠ b := by
      intro he
      have he' : x.1 = r := congrArg Prod.fst he
      omega
    have hsub : ({x, a, b} : Set (ℕ × ℕ)) ⊆ A := by
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact hx
      · exact ha
      · exact hb
    have hcard := Set.ncard_le_ncard hsub hfin
    have hnab : a ∉ ({b} : Set (ℕ × ℕ)) := by simpa using hab
    have hnx : x ∉ ({a, b} : Set (ℕ × ℕ)) := by simp [hxa, hxb]
    rw [Set.ncard_insert_of_notMem hnx, Set.ncard_insert_of_notMem hnab,
      Set.ncard_singleton, htwo] at hcard
    omega
  · rintro ⟨R, W, hR, hW, hrect⟩
    have hrR : r = R := by
      have h₁ := (hr r).mp
      have h₂ := (hr R).mpr
      apply le_antisymm
      · by_contra! h
        exact (lt_irrefl R) ((hrect R 0).mp (h₂ h)).1
      · by_contra! h
        exact (lt_irrefl r) (h₁ ((hrect r 0).mpr ⟨h, hW⟩))
    have hwW : w = W := by
      have h₁ := (hw w).mp
      have h₂ := (hw W).mpr
      apply le_antisymm
      · by_contra! h
        exact (lt_irrefl W) ((hrect 0 W).mp (h₂ h)).2
      · by_contra! h
        exact (lt_irrefl w) (h₁ ((hrect 0 w).mpr ⟨hR, h⟩))
    have hA : A = {a, b} := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hx
        obtain ⟨hxr, hxw⟩ := hbound hx
        by_cases h : x.1 = r
        · right
          by_contra hne
          exact hb.1 (hx.2 b ⟨h.ge, Nat.zero_le _⟩ (fun e => hne e.symm))
        · left
          by_contra hne
          have hxne : x.2 ≠ w := fun he =>
            ha.1 (hx.2 a ⟨Nat.zero_le _, he.ge⟩ (fun e => hne e.symm))
          exact hx.1 ((hrect x.1 x.2).mpr (by omega))
      · rintro (rfl | rfl)
        · exact ha
        · exact hb
    have hrpos : 0 < r := by simpa only [hrR] using hR
    have hab : a ≠ b := fun e => Nat.ne_of_gt hrpos (congrArg Prod.fst e).symm
    have hnab : a ∉ ({b} : Set (ℕ × ℕ)) := by simpa using hab
    rw [hA, Set.ncard_insert_of_notMem hnab, Set.ncard_singleton]

/-- The mixed case is decided at rank one. -/
theorem mixed_case : H1 := by
  intro μ ν hμ hν heq
  apply hν
  exact (first_count_eq_two ν).mp (heq.symm.trans ((first_count_eq_two μ).mpr hμ))

theorem main : H1 → H2 → type_of% @OMA.S_mo_444983.main := by
  intro h1 h2 μ ν h
  classical
  by_cases hμ : ∃ r w : ℕ, 0 < r ∧ 0 < w ∧ ∀ i j : ℕ, (i, j) ∈ μ ↔ i < r ∧ j < w
  · have hν : ∃ r w : ℕ, 0 < r ∧ 0 < w ∧ ∀ i j : ℕ, (i, j) ∈ ν ↔ i < r ∧ j < w := by
      by_contra hn
      exact h1 μ ν hμ hn (h 1)
    exact h2 μ ν ⟨fun _ => hν, fun _ => hμ⟩ h
  · have hν : ¬ ∃ r w : ℕ, 0 < r ∧ 0 < w ∧ ∀ i j : ℕ, (i, j) ∈ ν ↔ i < r ∧ j < w :=
      fun hn => h1 ν μ hn hμ (h 1).symm
    exact h2 μ ν ⟨fun hm => (hμ hm).elim, fun hn => (hν hn).elim⟩ h

end OMA.R_mo_444983_R2
