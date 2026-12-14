import OMAStatements.S_mo_227849
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

open OMA.S_mo_227849

private noncomputable def pick (L R : Finset ℚ) : ℚ :=
  if hL : L.Nonempty then
    if hR : R.Nonempty then (L.max' hL + R.min' hR) / 2
    else L.max' hL + 1
  else
    if hR : R.Nonempty then R.min' hR - 1
    else 0

private lemma pick_between {L R : Finset ℚ} (hLR : ∀ x ∈ L, ∀ y ∈ R, x < y) :
    (∀ x ∈ L, x < pick L R) ∧ (∀ y ∈ R, pick L R < y) := by
  unfold pick
  split_ifs with hL hR hR'
  · have hlt : L.max' hL < R.min' hR := hLR _ (L.max'_mem hL) _ (R.min'_mem hR)
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · have := L.le_max' x hx
      linarith
    · have := R.min'_le y hy
      linarith
  · refine ⟨fun x hx => ?_, fun y hy => (hR ⟨y, hy⟩).elim⟩
    have := L.le_max' x hx
    linarith
  · refine ⟨fun x hx => (hL ⟨x, hx⟩).elim, fun y hy => ?_⟩
    have := R.min'_le y hy
    linarith
  · exact ⟨fun x hx => (hL ⟨x, hx⟩).elim, fun y hy => (hR' ⟨y, hy⟩).elim⟩

private noncomputable def nextVal {α : Type*} [LinearOrder α] (e : ℕ → α)
    (g : ℕ → ℚ) (n : ℕ) : ℚ := by
  classical
  exact if h : ∃ i < n, e i = e n then g h.choose
    else pick
      (((Finset.range n).filter fun i => e i < e n).image g)
      (((Finset.range n).filter fun i => e n < e i).image g)

private noncomputable def seq {α : Type*} [LinearOrder α] (e : ℕ → α) : ℕ → ℕ → ℚ
  | 0, _ => 0
  | n + 1, k => if k < n then seq e n k else if k = n then nextVal e (seq e n) n else 0

private lemma seq_stable {α : Type*} [LinearOrder α] (e : ℕ → α) :
    ∀ {m n k : ℕ}, k < m → m ≤ n → seq e n k = seq e m k := by
  intro m n k hkm hmn
  induction hmn with
  | refl => rfl
  | @step n hmn ih =>
    have hkn : k < n := lt_of_lt_of_le hkm hmn
    simp [seq, hkn, ih]

private lemma seq_lt_iff {α : Type*} [LinearOrder α] (e : ℕ → α) :
    ∀ n i j, i < n → j < n → (e i < e j ↔ seq e n i < seq e n j) := by
  intro n
  induction n with
  | zero => intro i _ hi; omega
  | succ n ih =>
    have hstep_lt : ∀ i, i < n → (e i < e n ↔ seq e n i < nextVal e (seq e n) n) := by
      intro i hi
      unfold nextVal
      split_ifs with h
      · obtain ⟨hk, hke⟩ := h.choose_spec
        simpa [hke] using ih i h.choose hi hk
      · push Not at h
        have hLR :
            ∀ x ∈ ((Finset.range n).filter fun a => e a < e n).image (seq e n),
            ∀ y ∈ ((Finset.range n).filter fun b => e n < e b).image (seq e n), x < y := by
          intro x hx y hy
          rw [Finset.mem_image] at hx hy
          obtain ⟨a, ha, rfl⟩ := hx
          obtain ⟨b, hb, rfl⟩ := hy
          rw [Finset.mem_filter, Finset.mem_range] at ha hb
          exact (ih a b ha.1 hb.1).mp (lt_trans ha.2 hb.2)
        have hbet := pick_between hLR
        constructor
        · intro hlt
          exact hbet.1 _ (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hlt⟩, rfl⟩)
        · intro hlt
          rcases lt_trichotomy (e i) (e n) with h1 | h1 | h1
          · exact h1
          · exact (h i hi h1).elim
          · have hgt := hbet.2 _ (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, h1⟩, rfl⟩)
            exact absurd (lt_trans hlt hgt) (lt_irrefl _)
    have hstep_gt : ∀ j, j < n → (e n < e j ↔ nextVal e (seq e n) n < seq e n j) := by
      intro j hj
      unfold nextVal
      split_ifs with h
      · obtain ⟨hk, hke⟩ := h.choose_spec
        simpa [hke] using ih h.choose j hk hj
      · push Not at h
        have hLR :
            ∀ x ∈ ((Finset.range n).filter fun a => e a < e n).image (seq e n),
            ∀ y ∈ ((Finset.range n).filter fun b => e n < e b).image (seq e n), x < y := by
          intro x hx y hy
          rw [Finset.mem_image] at hx hy
          obtain ⟨a, ha, rfl⟩ := hx
          obtain ⟨b, hb, rfl⟩ := hy
          rw [Finset.mem_filter, Finset.mem_range] at ha hb
          exact (ih a b ha.1 hb.1).mp (lt_trans ha.2 hb.2)
        have hbet := pick_between hLR
        constructor
        · intro hlt
          exact hbet.2 _ (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hlt⟩, rfl⟩)
        · intro hlt
          rcases lt_trichotomy (e n) (e j) with h1 | h1 | h1
          · exact h1
          · exact (h j hj h1.symm).elim
          · have hgt := hbet.1 _ (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, h1⟩, rfl⟩)
            exact absurd (lt_trans hlt hgt) (lt_irrefl _)
    intro i j hi hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
      · simp [seq, hi', hj', ih i j hi' hj']
      · simp [seq, hi', hstep_lt i hi']
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
      · simp [seq, hj', hstep_gt j hj']
      · simp

theorem OMA.solution : type_of% @OMA.S_mo_227849.main := by
  intro α _ _
  by_cases hne : Nonempty α
  · obtain ⟨e, he⟩ := exists_surjective_nat α
    let F : α → ℚ := fun a => seq e ((he a).choose + 1) (he a).choose
    have hmono : StrictMono F := by
      intro a b hab
      set i := (he a).choose
      set j := (he b).choose
      have hi : e i = a := (he a).choose_spec
      have hj : e j = b := (he b).choose_spec
      let N := max i j + 1
      have hFi : F a = seq e N i :=
        (seq_stable e (Nat.lt_succ_self i) (Nat.succ_le_succ (le_max_left i j))).symm
      have hFj : F b = seq e N j :=
        (seq_stable e (Nat.lt_succ_self j) (Nat.succ_le_succ (le_max_right i j))).symm
      rw [hFi, hFj, ← seq_lt_iff e N i j (Nat.lt_succ_of_le (le_max_left i j))
        (Nat.lt_succ_of_le (le_max_right i j)), hi, hj]
      exact hab
    exact ⟨OrderEmbedding.ofStrictMono F hmono⟩
  · have : IsEmpty α := not_nonempty_iff.mp hne
    exact ⟨OrderEmbedding.ofStrictMono isEmptyElim (fun a => isEmptyElim a)⟩
