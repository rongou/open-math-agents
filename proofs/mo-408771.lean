import OMAStatements.S_mo_408771

/-
Crux: for every natural number n and every continuous function
F : (Fin n → ℝ) → (Fin n → ℝ), suppose that for every point x of the
closed unit cube and every i : Fin n, F x i is strictly negative if
x i = 0 and strictly positive if x i = 1. Then there exists a point x
of that cube such that F x i = 0 for every i : Fin n.

Applying this to bounded perturbations on the real cover of the four-torus
forces intersections between independently deformed complementary factors.
-/

open Finset
open scoped BigOperators

namespace Cube

variable {ι : Type*} [DecidableEq ι]

-- A grid cell is specified by its lower vertex and the coordinates in which it varies.
abbrev Grid (ι : Type*) := ι → ℕ
abbrev Cochain (ι : Type*) := Finset ι → Grid ι → ZMod 2

def step (i : ι) (k : ℕ) (x : Grid ι) : Grid ι := x + Pi.single i k

@[simp] theorem step_zero (i : ι) (x : Grid ι) : step i 0 x = x := by
  simp [step]

theorem step_same (i : ι) (k l : ℕ) (x : Grid ι) :
    step i k (step i l x) = step i (l + k) x := by
  simp [step, add_assoc, Pi.single_add]

theorem step_comm (i j : ι) (k l : ℕ) (x : Grid ι) :
    step i k (step j l x) = step j l (step i k x) := by
  simp [step, add_right_comm]

def delta (C : Cochain ι) : Cochain ι := fun s x =>
  ∑ i ∈ s, (C (s.erase i) (step i 1 x) + C (s.erase i) x)

private theorem double_zero (a : ZMod 2) : a + a = 0 := by
  rw [← two_mul]
  decide +revert

private theorem sum_swap (s : Finset ι) (g : ι → ι → ZMod 2) :
    (∑ i ∈ s, ∑ j ∈ s.erase i, g i j) = ∑ i ∈ s, ∑ j ∈ s.erase i, g j i := by
  have expand (i : ι) (h : ι → ZMod 2) :
      (∑ j ∈ s.erase i, h j) = ∑ j ∈ s, if j = i then 0 else h j := by
    have hfilter : s.erase i = s.filter (· ≠ i) := by
      ext j
      simp [and_comm]
    rw [hfilter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hji : j = i <;> simp [hji]
  simp_rw [expand]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hij : i = j
  · subst j
    rfl
  · simp [hij, Ne.symm hij]

theorem delta_sq (C : Cochain ι) (s : Finset ι) (x : Grid ι) :
    delta (delta C) s x = 0 := by
  let a (i j : ι) := C ((s.erase i).erase j) (step j 1 (step i 1 x))
  let b (i j : ι) := C ((s.erase i).erase j) (step i 1 x)
  let c (i j : ι) := C ((s.erase i).erase j) x
  have erase_twice (i j : ι) : (s.erase i).erase j = (s.erase j).erase i := by
    ext
    simp only [mem_erase]
    tauto
  have ha (i j) : a i j = a j i := by simp [a, erase_twice, step_comm]
  have hb (i j) :
      C ((s.erase i).erase j) (step j 1 x) = b j i := by simp [b, erase_twice]
  have hc (i j) : c i j = c j i := by simp [c, erase_twice]
  have outer (g : ι → ι → ZMod 2) (hg : ∀ i j, g i j = g j i) :
      ∑ i ∈ s, ∑ j ∈ s.erase i, g i j = 0 := by
    rw [Finset.sum_sigma']
    apply Finset.sum_involution (fun p _ => ⟨p.2, p.1⟩)
    · rintro ⟨i, j⟩ h
      simp only [mem_sigma, mem_erase] at h
      rw [← hg]
      exact double_zero _
    · rintro ⟨i, j⟩ h hn he
      simp only [mem_sigma, mem_erase] at h
      exact h.2.1 (congrArg Sigma.fst he)
    · intros
      rfl
    · rintro ⟨i, j⟩ h
      simp only [mem_sigma, mem_erase] at h ⊢
      exact ⟨h.2.2, Ne.symm h.2.1, h.1⟩
  change (∑ i ∈ s, ((∑ j ∈ s.erase i, (a i j + b i j)) +
    (∑ j ∈ s.erase i, (C ((s.erase i).erase j) (step j 1 x) + c i j)))) = 0
  simp only [hb, Finset.sum_add_distrib, outer a ha, outer c hc, zero_add, add_zero]
  rw [← sum_swap s b, double_zero]

def unit : Cochain ι := fun s _ => if s = ∅ then 1 else 0

def weighted (f : Grid ι → ZMod 2) (C : Cochain ι) : Cochain ι := fun s x =>
  ∑ i ∈ s, (f (step i 1 x) + f x) * C (s.erase i) (step i 1 x)

def cup (F : ι → Grid ι → ZMod 2) : List ι → Cochain ι
  | [] => unit
  | i :: l => weighted (F i) (cup F l)

theorem delta_unit (s : Finset ι) (x : Grid ι) : delta (unit : Cochain ι) s x = 0 := by
  simp [delta, unit, double_zero]

theorem delta_mul (f : Grid ι → ZMod 2) (C : Cochain ι) (s : Finset ι) (x : Grid ι) :
    delta (fun t y => f y * C t y) s x = weighted f C s x + f x * delta C s x := by
  simp only [delta, weighted, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [add_mul, mul_add]
  abel_nf
  rw [two_zsmul, double_zero, add_zero]

theorem delta_cup (F : ι → Grid ι → ZMod 2) (l : List ι) (s : Finset ι) (x : Grid ι) :
    delta (cup F l) s x = 0 := by
  induction l generalizing s x with
  | nil => exact delta_unit _ _
  | cons i l ih =>
    have h (t : Finset ι) (y : Grid ι) :
        weighted (F i) (cup F l) t y = delta (fun s x => F i x * cup F l s x) t y := by
      rw [delta_mul, ih, mul_zero, add_zero]
    change delta (weighted (F i) (cup F l)) s x = 0
    rw [show weighted (F i) (cup F l) = delta (fun s x => F i x * cup F l s x)
      from funext (fun t => funext (h t))]
    exact delta_sq _ _ _

theorem step_at (x : Grid ι) (i : ι) (k : ℕ) : step i k x i = x i + k := by
  simp [step]

theorem step_off (x : Grid ι) {i j : ι} (h : j ≠ i) (k : ℕ) :
    step i k x j = x j := by
  simp [step, Pi.single_eq_of_ne h]

theorem cup_zero (F : ι → Grid ι → ZMod 2) (l : List ι)
    (P : Finset ι → Grid ι → Prop) (s : Finset ι) (x : Grid ι) (hx : P s x)
    (hs : ∀ t i, i ∈ t → ∀ y, P t y → P (t.erase i) (step i 1 y))
    (j : ι) (hj : j ∈ l) (c : ZMod 2) (hc : ∀ t y, P t y → F j y = c) :
    cup F l s x = 0 := by
  induction l generalizing s x with
  | nil => simp at hj
  | cons i l ih =>
    simp only [cup, weighted]
    apply Finset.sum_eq_zero
    intro k hk
    rcases List.mem_cons.mp hj with rfl | hj
    · rw [hc _ _ hx, hc _ _ (hs s k hk x hx), double_zero, zero_mul]
    · rw [ih (s.erase k) (step k 1 x) (hs s k hk x hx) hj, mul_zero]

def gridSum (N : ℕ) : List ι → (Grid ι → ZMod 2) → Grid ι → ZMod 2
  | [] => id
  | i :: l => fun f => gridSum N l (fun x => ∑ k ∈ range N, f (step i k x))

theorem gridSum_congr (N : ℕ) (l : List ι) (P : Grid ι → Prop)
    (hs : ∀ i ∈ l, ∀ k < N, ∀ x, P x → P (step i k x))
    (f g : Grid ι → ZMod 2) (h : ∀ x, P x → f x = g x) (x : Grid ι) (hx : P x) :
    gridSum N l f x = gridSum N l g x := by
  induction l generalizing f g with
  | nil => exact h x hx
  | cons i l ih =>
    apply ih (fun j hj => hs j (List.mem_cons_of_mem i hj)) _ _ _ 
    intro y hy
    exact Finset.sum_congr rfl fun k hk =>
      h (step i k y) (hs i (List.mem_cons_self) k (mem_range.mp hk) y hy)

theorem gridSum_zero (N : ℕ) (l : List ι) :
    gridSum N l (fun _ => 0 : Grid ι → ZMod 2) = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => simpa [gridSum] using ih

theorem gridSum_add (N : ℕ) (l : List ι) (f g : Grid ι → ZMod 2) (x : Grid ι) :
    gridSum N l (fun y => f y + g y) x = gridSum N l f x + gridSum N l g x := by
  induction l generalizing f g with
  | nil => rfl
  | cons i l ih =>
    simp only [gridSum, Finset.sum_add_distrib]
    exact ih (fun y => ∑ k ∈ range N, f (step i k y))
      (fun y => ∑ k ∈ range N, g (step i k y))

theorem gridSum_sum {α : Type*} (N : ℕ) (l : List ι) (s : Finset α)
    (f : α → Grid ι → ZMod 2) (x : Grid ι) :
    gridSum N l (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, gridSum N l (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gridSum_zero]
  | @insert i s hi ih => simp only [sum_insert hi, gridSum_add, ih]

theorem gridSum_perm (N : ℕ) {l m : List ι} (h : l.Perm m) (f : Grid ι → ZMod 2) :
    gridSum N l f = gridSum N m f := by
  induction h generalizing f with
  | nil => rfl
  | cons i h ih => exact ih _
  | swap i j l =>
    simp only [gridSum]
    congr 1
    funext y
    rw [Finset.sum_comm]
    simp_rw [step_comm j i]
  | trans _ _ ih₁ ih₂ => exact (ih₁ _).trans (ih₂ _)

theorem gridSum_shift (N : ℕ) (l : List ι) (i : ι) (k : ℕ)
    (f : Grid ι → ZMod 2) (x : Grid ι) :
    gridSum N l (fun y => f (step i k y)) x = gridSum N l f (step i k x) := by
  induction l generalizing f with
  | nil => rfl
  | cons j l ih =>
    simp only [gridSum]
    simp_rw [step_comm i j]
    exact ih (fun y => ∑ k' ∈ range N, f (step j k' y))

theorem telescope (N : ℕ) (i : ι) (x : Grid ι) (f : Grid ι → ZMod 2) :
    (∑ k ∈ range N, (f (step i 1 (step i k x)) + f (step i k x))) =
      f (step i N x) + f x := by
  induction N with
  | zero => simp [double_zero]
  | succ N ih =>
    rw [sum_range_succ, ih, step_same]
    calc
      _ = (f (step i N x) + f (step i N x)) + (f (step i (N+1) x) + f x) := by ac_rfl
      _ = _ := by rw [double_zero, zero_add]

theorem gridSum_boundary (N : ℕ) (l : List ι) (i : ι) (hi : i ∈ l)
    (f : Grid ι → ZMod 2) (x : Grid ι) :
    gridSum N l (fun y => f (step i 1 y) + f y) x =
      gridSum N (l.erase i) f (step i N x) + gridSum N (l.erase i) f x := by
  rw [gridSum_perm N (List.perm_cons_erase hi)]
  simp only [gridSum, telescope, gridSum_add, gridSum_shift]

theorem boundary_zero (N : ℕ) (l : List ι) (i : ι) (hi : i ∉ l)
    (f : Grid ι → ZMod 2) (x : Grid ι) (h : ∀ y, y i = x i → f y = 0) :
    gridSum N l f x = 0 := by
  rw [gridSum_congr N l (fun y => y i = x i) (fun j hj k _ y hy => by
    rw [step_off _ (fun h : i = j => hi (h.symm ▸ hj)) _, hy]) f (fun _ => 0) h x rfl]
  rw [gridSum_zero]
  rfl

-- Interior faces cancel in pairs. The surviving boundary sum is one.
theorem grid_degree (N : ℕ) (F : ι → Grid ι → ZMod 2)
    (h0 : ∀ i y, y i = 0 → F i y = 0) (hN : ∀ i y, y i = N → F i y = 1)
    (l : List ι) (hl : l.Nodup) (x : Grid ι) (hx : ∀ i ∈ l, x i = 0) :
    gridSum N l (cup F l l.toFinset) x = 1 := by
  induction l generalizing x with
  | nil => simp [gridSum, cup, unit]
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.mp hl
    let s := (j :: l).toFinset
    change gridSum N (j :: l) (weighted (F j) (cup F l) s) x = 1
    have rew : weighted (F j) (cup F l) s =
        delta (fun t y => F j y * cup F l t y) s := by
      funext y
      rw [delta_mul, delta_cup, mul_zero, add_zero]
    rw [rew]
    unfold delta
    rw [gridSum_sum, ← add_sum_erase _ _ (by simp [s] : j ∈ s)]
    have hs : s.erase j = l.toFinset := by simp [s, hj]
    have hxj := hx j List.mem_cons_self
    rw [gridSum_boundary N _ j List.mem_cons_self (fun y => F j y * cup F l (s.erase j) y),
      hs, List.erase_cons_head]
    have Upper : gridSum N l (fun y => F j y * cup F l l.toFinset y) (step j N x) =
        gridSum N l (cup F l l.toFinset) (step j N x) := by
      apply gridSum_congr N l (fun y => y j = N)
      · intro i hi k hk y hy
        rw [step_off _ (fun eq : j = i => hj (eq.symm ▸ hi)) _, hy]
      · intro y hy
        rw [hN j y hy, one_mul]
      · simp [step_at, hxj]
    rw [Upper, ih hl _ (fun i hi => by
      rw [step_off _ (fun eq : i = j => hj (eq ▸ hi)), hx i (List.mem_cons_of_mem _ hi)])]
    rw [boundary_zero N l j hj _ x (fun y hy => by rw [h0 j y (hy.trans hxj), zero_mul])]
    rw [add_zero, Finset.sum_eq_zero, add_zero]
    intro i hi
    have hil : i ∈ l := List.mem_toFinset.mp hi
    have hiall : i ∈ j :: l := List.mem_cons_of_mem _ hil
    rw [gridSum_boundary N _ i hiall (fun y => F j y * cup F l (s.erase i) y)]
    have hnot : i ∉ (j :: l).erase i := (List.nodup_cons.mpr ⟨hj, hl⟩).not_mem_erase
    have hxi := hx i hiall
    have side (z : Grid ι) (hz : ∀ y, y i = z i → F i y = F i z) :
        gridSum N ((j :: l).erase i) (fun y => F j y * cup F l (s.erase i) y) z = 0 := by
      apply boundary_zero N _ i hnot
      intro y hy
      apply mul_eq_zero.mpr
      right
      refine cup_zero F l (fun t w => i ∉ t ∧ w i = z i) (s.erase i) y
        ⟨by simp, hy⟩ ?_ i hil (F i z) ?_
      · intro t k hk w hw
        refine ⟨fun h => hw.1 (mem_of_mem_erase h), ?_⟩
        rw [step_off _ (fun eq : i = k => hw.1 (eq.symm ▸ hk)), hw.2]
      · intro t w hw
        exact hz w hw.2
    rw [side (step i N x) (fun y hy => by
      have he : step i N x i = N := by simp [step_at, hxi]
      rw [hN i y (hy.trans he), hN i _ he]),
      side x (fun y hy => by rw [h0 i y (hy.trans hxi), h0 i _ hxi]), zero_add]

theorem gridSum_vanish (N : ℕ) (l : List ι) (hl : l.Nodup) (x : Grid ι)
    (hx : ∀ i ∈ l, x i = 0) (f : Grid ι → ZMod 2)
    (hf : ∀ y, (∀ i ∈ l, y i < N) → (∀ i ∉ l, y i = x i) → f y = 0) :
    gridSum N l f x = 0 := by
  induction l generalizing f with
  | nil =>
    exact hf x (by simp) (by simp)
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    change gridSum N l (fun y => ∑ k ∈ range N, f (step i k y)) x = 0
    apply ih hl (fun j hj => hx j (List.mem_cons_of_mem i hj))
    intro y hy hy'
    apply Finset.sum_eq_zero
    intro k hk
    apply hf
    · intro j hj
      rcases List.mem_cons.mp hj with hji | hj
      · subst j
        simpa [step_at, hy' i hi, hx i List.mem_cons_self] using mem_range.mp hk
      · rw [step_off _ (fun eq : j = i => hi (eq ▸ hj))]
        exact hy j hj
    · intro j hj
      rw [List.mem_cons, not_or] at hj
      rw [step_off _ hj.1, hy' j hj.2]

theorem grid_cell [Fintype ι] (N : ℕ) (F : ι → Grid ι → ZMod 2)
    (h0 : ∀ i y, y i = 0 → F i y = 0) (hN : ∀ i y, y i = N → F i y = 1) :
    ∃ x : Grid ι, (∀ i, x i < N) ∧ ∀ i, ∃ y z : Grid ι,
      (∀ j, x j ≤ y j ∧ y j ≤ x j + 1) ∧
      (∀ j, x j ≤ z j ∧ z j ≤ x j + 1) ∧ F i y ≠ F i z := by
  classical
  by_contra h
  push_neg at h
  let l := (Finset.univ : Finset ι).toList
  have hl : l.Nodup := Finset.nodup_toList _
  have all (i : ι) : i ∈ l := by simp [l]
  have H := grid_degree N F h0 hN l hl (0 : Grid ι) (by simp)
  have Z : gridSum N l (cup F l l.toFinset) (0 : Grid ι) = 0 := by
    apply gridSum_vanish N l hl _ (by simp)
    intro x hx _
    obtain ⟨i, hi⟩ := h x (fun j => hx j (all j))
    let P (s : Finset ι) (y : Grid ι) : Prop :=
      ∀ j, x j ≤ y j ∧ y j + (if j ∈ s then 1 else 0) ≤ x j + 1
    refine cup_zero F l P _ x ?_ ?_ i (all i) (F i x) ?_
    · intro j
      constructor
      · rfl
      · split <;> omega
    · intro s k hk y hy j
      obtain ⟨hlo, hhi⟩ := hy j
      by_cases hj : j = k
      · subst j
        simp only [step_at, notMem_erase, if_false, add_zero]
        simpa [hk] using And.intro (show x k ≤ y k + 1 by omega) hhi
      · rw [step_off _ hj]
        simpa [mem_erase, hj] using And.intro hlo hhi
    · intro s y hy
      apply hi y x
      · intro j
        obtain ⟨hlo, hhi⟩ := hy j
        exact ⟨hlo, by omega⟩
      · intro j
        omega
  rw [Z] at H
  exact zero_ne_one H

-- Each sufficiently small grid has a cell in which every sign varies.
theorem miranda [Fintype ι] (F : (ι → ℝ) → (ι → ℝ)) (hF : Continuous F)
    (h0 : ∀ x ∈ Set.Icc (0 : ι → ℝ) 1, ∀ i, x i = 0 → F x i < 0)
    (h1 : ∀ x ∈ Set.Icc (0 : ι → ℝ) 1, ∀ i, x i = 1 → 0 < F x i) :
    ∃ x ∈ Set.Icc (0 : ι → ℝ) 1, F x = 0 := by
  classical
  let K := Set.Icc (0 : ι → ℝ) 1
  have hc : IsCompact K := isCompact_Icc
  have huc := Metric.uniformContinuousOn_iff.mp (hc.uniformContinuousOn_of_continuous hF.continuousOn)
  have hclosed := (hc.image hF).isClosed
  have hz : (0 : ι → ℝ) ∈ closure (F '' K) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hmod⟩ := huc ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    have hN0 : (0 : ℝ) < N := (div_pos one_pos hδ).trans hN
    have hsmall : 1 / (N : ℝ) < δ := by
      apply (div_lt_iff₀ hN0).2
      have hh := (div_lt_iff₀ hδ).1 hN
      linarith only [hh]
    let point (x : Grid ι) : ι → ℝ := fun i => ((min (x i) N : ℕ) : ℝ) / N
    have hp (x : Grid ι) : point x ∈ K := by
      constructor
      · intro i
        exact div_nonneg (Nat.cast_nonneg _) hN0.le
      · intro i
        exact (div_le_one hN0).2 (by exact_mod_cast min_le_right (x i) N)
    have near (x y : Grid ι) (hx : ∀ i, x i < N)
        (hy : ∀ i, x i ≤ y i ∧ y i ≤ x i + 1) : dist (point x) (point y) < δ := by
      apply (dist_pi_lt_iff hδ).2
      intro i
      obtain ⟨hy₀, hy₁⟩ := hy i
      have hxi := hx i
      have hyN : y i ≤ N := by omega
      change dist (((min (x i) N : ℕ) : ℝ) / N) (((min (y i) N : ℕ) : ℝ) / N) < δ
      rw [min_eq_left (hx i).le, min_eq_left hyN, Real.dist_eq, abs_sub_comm, ← sub_div]
      have hnon : 0 ≤ (y i : ℝ) - (x i : ℝ) := sub_nonneg.mpr (by exact_mod_cast hy₀)
      have hle : (y i : ℝ) - (x i : ℝ) ≤ 1 := by
        have : (y i : ℝ) ≤ (x i : ℝ) + 1 := by exact_mod_cast hy₁
        linarith
      rw [abs_of_nonneg (div_nonneg hnon hN0.le)]
      exact (div_le_div_of_nonneg_right hle hN0.le).trans_lt hsmall
    let color (i : ι) (x : Grid ι) : ZMod 2 := if 0 < F (point x) i then 1 else 0
    have color0 (i : ι) (x : Grid ι) (hx : x i = 0) : color i x = 0 := by
      have h : point x i = 0 := by simp [point, hx]
      exact if_neg (not_lt_of_gt (h0 _ (hp x) i h))
    have color1 (i : ι) (x : Grid ι) (hx : x i = N) : color i x = 1 := by
      have h : point x i = 1 := by simp [point, hx, hN0.ne']
      exact if_pos (h1 _ (hp x) i h)
    obtain ⟨x, hx, hcell⟩ := grid_cell N color color0 color1
    refine ⟨F (point x), ⟨point x, hp x, rfl⟩, ?_⟩
    apply (dist_pi_lt_iff hε).2
    intro i
    obtain ⟨y, z, hy, hz, hne⟩ := hcell i
    have aux (y z : Grid ι) (hy : ∀ j, x j ≤ y j ∧ y j ≤ x j + 1)
        (hz : ∀ j, x j ≤ z j ∧ z j ≤ x j + 1)
        (hpos : 0 < F (point y) i) (hneg : ¬ 0 < F (point z) i) :
        dist ((0 : ι → ℝ) i) (F (point x) i) < ε := by
      have d₁ := (dist_pi_lt_iff hε).1 (hmod _ (hp x) _ (hp y) (near x y hx hy)) i
      have d₂ := (dist_pi_lt_iff hε).1 (hmod _ (hp x) _ (hp z) (near x z hx hz)) i
      rw [Real.dist_eq, abs_lt] at d₁ d₂ ⊢
      change -ε < 0 - F (point x) i ∧ 0 - F (point x) i < ε
      constructor <;> linarith [d₁.1, d₁.2, d₂.1, d₂.2, le_of_not_gt hneg]
    by_cases hy' : 0 < F (point y) i
    · exact aux y z hy hz hy' (fun hz' => hne (by simp [color, hy', hz']))
    · have hz' : 0 < F (point z) i := by
        by_contra hn
        exact hne (by simp [color, hy', hn])
      exact aux z y hz hy hz' hy'
  rw [hclosed.closure_eq] at hz
  exact hz

theorem surjective_bounded_displacement [Fintype ι] (D : (ι → ℝ) → (ι → ℝ))
    (hD : Continuous D) (C : ℝ) (hC : ∀ x i, |D x i| ≤ C) :
    Function.Surjective (fun x => x + D x) := by
  intro y
  let r := |C| + ‖y‖ + 1
  let scale (x : ι → ℝ) : ι → ℝ := fun i => (2 * r) * x i - r
  have hscale : Continuous scale :=
    continuous_pi fun i => (continuous_const.mul (continuous_apply i)).sub continuous_const
  have hy (i : ι) : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i
  have bounds (x : ι → ℝ) (i : ι) : -r < D x i - y i ∧ D x i - y i < r := by
    have h := abs_le.mp (hC x i)
    have h' := abs_le.mp (hy i)
    dsimp [r]
    constructor <;> linarith [le_abs_self C, h.1, h.2, h'.1, h'.2]
  let F (x : ι → ℝ) := scale x + D (scale x) - y
  have hF : Continuous F := (hscale.add (hD.comp hscale)).sub continuous_const
  obtain ⟨x, _, hx⟩ := miranda F hF (fun x _ i hi => by
    have h := (bounds (scale x) i).2
    change (2 * r) * x i - r + D (scale x) i - y i < 0
    rw [hi, mul_zero]
    linarith) (fun x _ i hi => by
    have h := (bounds (scale x) i).1
    change 0 < (2 * r) * x i - r + D (scale x) i - y i
    rw [hi, mul_one]
    linarith)
  exact ⟨scale x, sub_eq_zero.mp hx⟩

end Cube

noncomputable section

open scoped Topology Manifold ContDiff
open Set Function

namespace TorusExample

abbrev Torus (ι : Type*) := ι → UnitAddCircle

def quotient {ι : Type*} : (ι → ℝ) →+ Torus ι where
  toFun x i := (x i : UnitAddCircle)
  map_zero' := by ext i; exact (QuotientAddGroup.mk' _).map_zero
  map_add' x y := by ext i; exact AddCircle.coe_add (1 : ℝ) (x i) (y i)

theorem continuous_quotient {ι : Type*} : Continuous (quotient : (ι → ℝ) → Torus ι) :=
  continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)

theorem surjective_quotient {ι : Type*} : Surjective (quotient : (ι → ℝ) → Torus ι) := by
  intro x
  classical
  have h (i : ι) : ∃ t : ℝ, (t : UnitAddCircle) = x i := QuotientAddGroup.mk_surjective (x i)
  choose f hf using h
  exact ⟨f, funext hf⟩

-- Lift the displacement from the identity to a bounded map on the real cover.
theorem torus_surjective {ι : Type*} [Fintype ι]
    (bounded_surjective : ∀ D : (ι → ℝ) → (ι → ℝ), Continuous D → ∀ C : ℝ,
      (∀ x i, |D x i| ≤ C) → Surjective (fun x => x + D x))
    (H : ↑unitInterval × Torus ι → Torus ι) (hH : Continuous H)
    (h0 : ∀ a, H (0, a) = a) : Surjective (fun a => H (1, a)) := by
  let K (i : ι) : C(↑unitInterval × Torus ι, UnitAddCircle) :=
    ⟨fun p => H p i - p.2 i, ((continuous_apply i).comp hH).sub
        ((continuous_apply i).comp continuous_snd)⟩
  let Z : C(Torus ι, ℝ) := ⟨fun _ => 0, continuous_const⟩
  have hK (i : ι) (a : Torus ι) : K i (0, a) = (Z a : UnitAddCircle) := by
    simp [K, Z, h0]
  let L (i : ι) := (AddCircle.isCoveringMap_coe (1 : ℝ)).liftHomotopy (K i) Z (hK i)
  let D (a : Torus ι) (i : ι) : ℝ := L i (1, a)
  have hD : Continuous D := continuous_pi fun i =>
    (L i).continuous.comp (continuous_const.prodMk continuous_id)
  have hLift (a : Torus ι) : quotient (D a) = H (1, a) - a := by
    ext i
    exact congrFun ((AddCircle.isCoveringMap_coe (1 : ℝ)).liftHomotopy_lifts
      (K i) Z (hK i)) (1, a)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hD.continuousOn
  have hbound (a : Torus ι) (i : ι) : |D a i| ≤ C := by
    have hi := norm_le_pi_norm (D a) i
    rw [Real.norm_eq_abs] at hi
    exact hi.trans (hC a (mem_univ _))
  intro y
  obtain ⟨v, hv⟩ := surjective_quotient y
  obtain ⟨x, hx⟩ := bounded_surjective (D ∘ quotient) (hD.comp continuous_quotient)
    C (fun x => hbound (quotient x)) v
  refine ⟨quotient x, ?_⟩
  have h := congrArg quotient hx
  rw [map_add, Function.comp_apply, hLift, hv, add_sub_cancel] at h
  exact h

universe u v w

-- The labels allow three components at each of the universes of the pinned theorem.
abbrev Surface := ULift.{u} (Fin 3) × Torus (Fin 2)
abbrev Ambient := ULift.{w} (Fin 3) × Torus (Fin 4)

def left (x : Torus (Fin 4)) : Torus (Fin 2) := fun i => x (Fin.castAdd 2 i)
def right (x : Torus (Fin 4)) : Torus (Fin 2) := fun i => x (Fin.natAdd 2 i)

def join {R : Type*} (x y : Fin 2 → R) (i : Fin 4) : R :=
  Fin.addCases (m := 2) (n := 2) x y i

def first (x : Surface) : Ambient := (⟨x.1.down⟩, join x.2 0)
def second (x : Surface) : Ambient := (⟨x.1.down⟩, join 0 x.2)

theorem continuous_first : Continuous first.{u,w} := by
  unfold first
  have hc : Continuous (fun x : Surface.{u} => (⟨x.1.down⟩ : ULift.{w} (Fin 3))) :=
    (continuous_of_discreteTopology : Continuous (fun x : ULift.{u} (Fin 3) =>
      (⟨x.down⟩ : ULift.{w} (Fin 3)))).comp continuous_fst
  apply hc.prodMk
  apply continuous_pi
  intro i
  refine Fin.addCases (m := 2) (n := 2) (fun j => ?_) (fun j => ?_) i
  · simpa only [join, Fin.addCases_left, Function.comp_def] using (continuous_apply j).comp (continuous_snd :
        Continuous (Prod.snd : Surface → Torus (Fin 2)))
  · simpa only [join, Fin.addCases_right, Pi.zero_apply] using
      (continuous_const : Continuous (fun _ : Surface => (0 : UnitAddCircle)))

theorem continuous_second : Continuous second.{u,w} := by
  unfold second
  have hc : Continuous (fun x : Surface.{u} => (⟨x.1.down⟩ : ULift.{w} (Fin 3))) :=
    (continuous_of_discreteTopology : Continuous (fun x : ULift.{u} (Fin 3) =>
      (⟨x.down⟩ : ULift.{w} (Fin 3)))).comp continuous_fst
  apply hc.prodMk
  apply continuous_pi
  intro i
  refine Fin.addCases (m := 2) (n := 2) (fun j => ?_) (fun j => ?_) i
  · simpa only [join, Fin.addCases_left, Pi.zero_apply] using
      (continuous_const : Continuous (fun _ : Surface => (0 : UnitAddCircle)))
  · simpa only [join, Fin.addCases_right, Function.comp_def] using (continuous_apply j).comp (continuous_snd :
        Continuous (Prod.snd : Surface → Torus (Fin 2)))

theorem comp_constant (H : ↑unitInterval × Surface → Ambient) (hH : Continuous H)
    (h0 : ∀ x, (H (0, x)).1.down = x.1.down) (t : ↑unitInterval) (x : Surface) :
    (H (t, x)).1.down = x.1.down := by
  let p (s : ↑unitInterval) := (H (s, x)).1
  have hp : Continuous p := continuous_fst.comp (hH.comp (continuous_id.prodMk continuous_const))
  exact (congrArg ULift.down
    (IsPreconnected.constant (@isPreconnected_univ (↑unitInterval) _ _) hp.continuousOn
      (mem_univ t) (mem_univ (0 : ↑unitInterval)))).trans (h0 x)

theorem forced_intersection
    (onto : ∀ H : ↑unitInterval × Torus (Fin 4) → Torus (Fin 4),
      Continuous H → (∀ a, H (0, a) = a) → Surjective (fun a => H (1, a)))
    (F : ↑unitInterval × Surface.{u} → Ambient.{w})
    (G : ↑unitInterval × Surface.{v} → Ambient.{w}) (hF : Continuous F) (hG : Continuous G)
    (hF0 : ∀ x, F (0, x) = first x) (hG0 : ∀ x, G (0, x) = second x)
    (c : Fin 3) : ∃ a b : Torus (Fin 2), F (1, (⟨c⟩, a)) = G (1, (⟨c⟩, b)) := by
  let H (p : ↑unitInterval × Torus (Fin 4)) : Torus (Fin 4) :=
    (F (p.1, (⟨c⟩, left p.2))).2 - (G (p.1, (⟨c⟩, -right p.2))).2
  have hleft : Continuous left := continuous_pi fun i => continuous_apply _
  have hright : Continuous right := continuous_pi fun i => continuous_apply _
  have hH : Continuous H := by
    exact (continuous_snd.comp (hF.comp (continuous_fst.prodMk
      (continuous_const.prodMk (hleft.comp continuous_snd))))).sub
      (continuous_snd.comp (hG.comp (continuous_fst.prodMk
        (continuous_const.prodMk (hright.comp continuous_snd).neg))))
  have h0 (a : Torus (Fin 4)) : H (0, a) = a := by
    funext i
    change ((F (0, (⟨c⟩, left a))).2 - (G (0, (⟨c⟩, -right a))).2) i = a i
    rw [hF0, hG0]
    refine Fin.addCases (m := 2) (n := 2) (fun j => ?_) (fun j => ?_) i
    · simp only [first, second, left, join, Pi.sub_apply, Fin.addCases_left, Pi.zero_apply, sub_zero]
    · simp only [first, second, right, join, Pi.sub_apply, Fin.addCases_right, Pi.zero_apply,
        Pi.neg_apply, sub_neg_eq_add, zero_add]
  obtain ⟨x, hx⟩ := onto H hH h0 0
  refine ⟨left x, -right x, Prod.ext ?_ (sub_eq_zero.mp hx)⟩
  have hFa (a : Surface.{u}) : (F (0, a)).1.down = a.1.down := congrArg (fun z => z.1.down) (hF0 a)
  have hGa (a : Surface.{v}) : (G (0, a)).1.down = a.1.down := congrArg (fun z => z.1.down) (hG0 a)
  exact ULift.ext _ _ ((comp_constant F hF hFa 1 (⟨c⟩, left x)).trans
    (comp_constant G hG hGa 1 (⟨c⟩, -right x)).symm)

theorem forced_count_ne_one
    (onto : ∀ H : ↑unitInterval × Torus (Fin 4) → Torus (Fin 4),
      Continuous H → (∀ a, H (0, a) = a) → Surjective (fun a => H (1, a)))
    (F : ↑unitInterval × Surface.{u} → Ambient.{w})
    (G : ↑unitInterval × Surface.{v} → Ambient.{w}) (hF : Continuous F) (hG : Continuous G)
    (hF0 : ∀ x, F (0, x) = first x) (hG0 : ∀ x, G (0, x) = second x) :
    Nat.card (OMA.S_mo_408771.Intersection (fun a => F (1,a)) (fun b => G (1,b))) ≠ 1 := by
  intro h
  have hs := (Nat.card_eq_one_iff_unique.mp h).1
  obtain ⟨a, b, hab⟩ := forced_intersection onto F G hF hG hF0 hG0 0
  obtain ⟨a', b', hab'⟩ := forced_intersection onto F G hF hG hF0 hG0 1
  have h01 := hs.allEq ⟨((⟨0⟩,a),(⟨0⟩,b)), hab⟩ ⟨((⟨1⟩,a'),(⟨1⟩,b')), hab'⟩
  exact (by decide : (0 : Fin 3) ≠ 1) (congrArg (fun p => p.val.1.1.down) h01)

end TorusExample

namespace TorusExample

open OMA.S_mo_408771
open scoped Topology Manifold ContDiff
open Set Function Filter

universe z

abbrev Copies (n : ℕ) := ULift.{z} (Fin 3) × Torus (Fin n)

private def circleChart : OpenPartialHomeomorph UnitAddCircle ℝ :=
  (AddCircle.isLocalHomeomorph_coe (1 : ℝ)).localInverseAt 0

private theorem circleChart_zero : circleChart 0 = 0 := by
  simpa [circleChart] using (AddCircle.isLocalHomeomorph_coe (1 : ℝ)).localInverseAt_apply_self (x := 0)

private theorem zero_in_circleChart : (0 : UnitAddCircle) ∈ circleChart.source := by
  simpa [circleChart] using
    (AddCircle.isLocalHomeomorph_coe (1 : ℝ)).apply_self_mem_localInverseAt_source (x := 0)

private def slice (n : ℕ) (c : ULift.{z} (Fin 3)) : OpenPartialHomeomorph (Copies.{z} n) (Torus (Fin n)) where
  toFun := Prod.snd
  invFun := fun y => (c, y)
  source := {x | x.1 = c}
  target := univ
  map_source' := fun _ _ => mem_univ _
  map_target' := fun _ _ => rfl
  left_inv' := fun x (hx : x.1 = c) => Prod.ext hx.symm rfl
  right_inv' := fun _ _ => rfl
  open_source := (isOpen_discrete ({c} : Set (ULift (Fin 3)))).preimage continuous_fst
  open_target := isOpen_univ
  continuousOn_toFun := continuous_snd.continuousOn
  continuousOn_invFun := (continuous_const.prodMk continuous_id).continuousOn

private def chart {n : ℕ} (x : Copies n) : OpenPartialHomeomorph (Copies n) (Model n) :=
  (((slice n x.1).transHomeomorph (Homeomorph.addRight (-x.2))).trans
    (OpenPartialHomeomorph.pi (fun _ : Fin n => circleChart))).transHomeomorph
      (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph

private theorem chart_apply {n : ℕ} (x y : Copies n) (i : Fin n) :
    chart x y i = circleChart (y.2 i - x.2 i) := by
  rw [sub_eq_add_neg]
  rfl

private theorem chart_inv_apply {n : ℕ} (x : Copies n) (y : Model n) :
    (chart x).symm y = (x.1, quotient (EuclideanSpace.equiv (Fin n) ℝ y) + x.2) := by
  apply Prod.ext
  · rfl
  · funext i
    change circleChart.symm (y i) + -(-x.2 i) = (y i : UnitAddCircle) + x.2 i
    rw [circleChart, IsLocalHomeomorph.localInverseAt_symm, neg_neg]

private theorem chart_source {n : ℕ} (x y : Copies n) :
    y ∈ (chart x).source ↔ y.1 = x.1 ∧ ∀ i, y.2 i - x.2 i ∈ circleChart.source := by
  simp [chart, slice, OpenPartialHomeomorph.trans_source, Set.mem_pi, sub_eq_add_neg]
  intro _
  rfl

private instance copiesCharted (n : ℕ) : ChartedSpace (Model n) (Copies n) where
  atlas := Set.range chart
  chartAt := chart
  mem_chart_source x := (chart_source x x).2 ⟨rfl, fun i => by
    simpa using zero_in_circleChart⟩
  chart_mem_atlas x := ⟨x, rfl⟩

private theorem quotient_local {n : ℕ} :
    IsLocalHomeomorph (fun x : Model n => quotient (EuclideanSpace.equiv (Fin n) ℝ x)) := by
  intro x
  let e (i : Fin n) := (AddCircle.isLocalHomeomorph_coe (1 : ℝ)).localInverseAt (x i)
  refine ⟨(EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.toOpenPartialHomeomorph.trans
    (OpenPartialHomeomorph.pi fun i => (e i).symm), ?_, ?_⟩
  · simp [OpenPartialHomeomorph.trans_source, e, Set.mem_pi]
  · funext y i
    change (y i : UnitAddCircle) = (e i).symm (y i)
    simp [e]

private theorem transition_quotient {n : ℕ} (x y : Copies n)
    {v : Model n} (hv : v ∈ ((chart x).symm.trans (chart y)).source) :
    quotient (EuclideanSpace.equiv (Fin n) ℝ (((chart x).symm.trans (chart y)) v)) =
      quotient (EuclideanSpace.equiv (Fin n) ℝ v) + (x.2 - y.2) := by
  have h : (chart x).symm v ∈ (chart y).source := hv.2
  funext i
  change (chart y ((chart x).symm v) i : UnitAddCircle) =
    (v i : UnitAddCircle) + (x.2 i - y.2 i)
  have hh := ((chart_source _ _).1 h).2 i
  change _ ∈ ((AddCircle.isLocalHomeomorph_coe (1 : ℝ)).localInverseAt 0).source at hh
  rw [chart_apply, circleChart,
    (AddCircle.isLocalHomeomorph_coe (1 : ℝ)).apply_localInverseAt_of_mem hh, chart_inv_apply]
  change ((v i : UnitAddCircle) + x.2 i) - y.2 i = _
  abel

-- The quotient agrees with a translation. Local injectivity identifies the lifts.
private theorem transition_translation {n : ℕ} (x y : Copies n)
    {v : Model n} (hv : v ∈ ((chart x).symm.trans (chart y)).source) :
    ((chart x).symm.trans (chart y) : Model n → Model n) =ᶠ[𝓝 v]
      (fun u => u + (((chart x).symm.trans (chart y)) v - v)) := by
  let e := (chart x).symm.trans (chart y)
  let t (u : Model n) := u + (e v - v)
  let q := quotient.comp (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv.toAddMonoidHom
  have hq (u : Model n) (hu : u ∈ e.source) : q (e u) = q u + (x.2 - y.2) :=
    transition_quotient x y hu
  have htv : t v = e v := by dsimp [t]; abel
  have ht : Continuous t := continuous_id.add continuous_const
  have he : ContinuousAt e v := e.continuousOn.continuousAt (e.open_source.mem_nhds hv)
  obtain ⟨U, hU, hinj⟩ := quotient_local (n := n) (e v)
  have hnear : U.source ∈ 𝓝 (e v) := U.open_source.mem_nhds hU
  have hneart : U.source ∈ 𝓝 (t v) := htv ▸ hnear
  filter_upwards [he hnear, ht.continuousAt hneart, e.open_source.mem_nhds hv]
    with u hu ht' hs
  apply U.injOn hu ht'
  rw [← hinj]
  change q (e u) = q (t u)
  simp only [t, map_add, map_sub, hq u hs, hq v hv]
  abel

private theorem transition_smooth {n : ℕ} (x y : Copies n) :
    ContDiffOn ℝ ∞ ((chart x).symm.trans (chart y)) ((chart x).symm.trans (chart y)).source := by
  intro v hv
  have H := transition_translation x y hv
  exact ((contDiff_id.add contDiff_const).contDiffAt.congr_of_eventuallyEq H).contDiffWithinAt

private instance copiesSmooth (n : ℕ) :
    IsManifold (𝓘(ℝ, Model n)) ∞ (Copies n) where
  compatible := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    constructor
    · simpa [contDiffPregroupoid, mfld_simps] using transition_smooth x y
    · simpa [contDiffPregroupoid, mfld_simps] using transition_smooth y x

end TorusExample

namespace TorusExample

open OMA.S_mo_408771 Manifold
open scoped Topology Manifold ContDiff
open Set Function Filter

private def joinModel : (Model 2 × Model 2) ≃L[ℝ] Model 4 :=
  (((EuclideanSpace.equiv (Fin 2) ℝ).prodCongr (EuclideanSpace.equiv (Fin 2) ℝ)).trans
    (ContinuousLinearEquiv.sumPiEquivProdPi ℝ (Fin 2) (Fin 2) (fun _ => ℝ)).symm).trans
      ((ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin 4 => ℝ)
        (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)).trans
          (EuclideanSpace.equiv (Fin 4) ℝ).symm)

private theorem joinModel_apply (x : Model 2 × Model 2) (i : Fin 4) :
    joinModel x i = join (fun j => x.1 j) (fun j => x.2 j) i := by
  refine Fin.addCases (m := 2) (n := 2) (fun j => ?_) (fun j => ?_) i
  · simp only [join, Fin.addCases_left]
    change Equiv.piCongrLeft (fun _ : Fin 4 => ℝ) (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)
      ((Equiv.sumPiEquivProdPi (fun _ => ℝ)).symm (fun k => x.1 k, fun k => x.2 k))
      (Fin.castAdd 2 j) = _
    rw [← finSumFinEquiv_apply_left, Equiv.piCongrLeft_apply_apply]
    rfl
  · simp only [join, Fin.addCases_right]
    change Equiv.piCongrLeft (fun _ : Fin 4 => ℝ) (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)
      ((Equiv.sumPiEquivProdPi (fun _ => ℝ)).symm (fun k => x.1 k, fun k => x.2 k))
      (Fin.natAdd 2 j) = _
    rw [← finSumFinEquiv_apply_right, Equiv.piCongrLeft_apply_apply]
    rfl

private theorem chart_first (x y : Surface) :
    chart (first x) (first y) = joinModel (chart x y, 0) := by
  ext i
  refine Fin.addCases (m := 2) (n := 2) (fun j => ?_) (fun j => ?_) i
  · simp only [chart_apply, first, joinModel_apply, join, Fin.addCases_left]
  · simp only [chart_apply, first, joinModel_apply, join, Fin.addCases_right, Pi.zero_apply,
      sub_self, circleChart_zero, PiLp.zero_apply]

private theorem chart_second (x y : Surface) :
    chart (second x) (second y) = joinModel (0, chart x y) := by
  ext i
  refine Fin.addCases (m := 2) (n := 2) (fun j => ?_) (fun j => ?_) i
  · simp only [chart_apply, second, joinModel_apply, join, Fin.addCases_left, Pi.zero_apply,
      sub_self, circleChart_zero, PiLp.zero_apply]
  · simp only [chart_apply, second, joinModel_apply, join, Fin.addCases_right]

private theorem first_injective : Injective first := by
  intro x y h
  refine Prod.ext (ULift.ext _ _ (congrArg (fun z => z.1.down) h)) ?_
  funext i
  simpa only [first, join, Fin.addCases_left] using
    congrArg (fun z : Ambient => z.2 (Fin.castAdd 2 i)) h

private theorem second_injective : Injective second := by
  intro x y h
  refine Prod.ext (ULift.ext _ _ (congrArg (fun z => z.1.down) h)) ?_
  funext i
  simpa only [second, join, Fin.addCases_right] using
    congrArg (fun z : Ambient => z.2 (Fin.natAdd 2 i)) h

private theorem factor_embedding (f : Surface → Ambient) (hf : Continuous f)
    (hi : Injective f) (e : (Model 2 × Model 2) ≃L[ℝ] Model 4)
    (he : ∀ x y, chart (f x) (f y) = e (chart x y, 0)) : SmoothEmbedding f := by
  refine ⟨?_, (hf.isClosedEmbedding hi).isEmbedding⟩
  refine ⟨Model 2, inferInstance, inferInstance, ?_⟩
  intro x
  refine IsImmersionAtOfComplement.mk_of_continuousAt hf.continuousAt e (chart x) (chart (f x))
    (mem_chart_source (Model 2) x) (mem_chart_source (Model 4) (f x))
    (IsManifold.subset_maximalAtlas (chart_mem_atlas (Model 2) x))
    (IsManifold.subset_maximalAtlas (chart_mem_atlas (Model 4) (f x))) ?_
  intro y hy
  have hy' : y ∈ (chart x).target := by simpa only [mfld_simps] using hy
  change chart (f x) (f ((chart x).symm y)) = e (y, 0)
  rw [he, (chart x).right_inv hy']

private theorem first_embedding : SmoothEmbedding first :=
  factor_embedding first continuous_first first_injective joinModel chart_first

private theorem second_embedding : SmoothEmbedding second :=
  factor_embedding second continuous_second second_injective
    ((ContinuousLinearEquiv.prodComm ℝ (Model 2) (Model 2)).trans joinModel) chart_second

private theorem factor_derivative (f : Surface → Ambient) (hf : Continuous f)
    (L : Model 2 →L[ℝ] Model 4) (he : ∀ x y, chart (f x) (f y) = L (chart x y))
    (x : Surface) : mfderiv (𝓘(ℝ, Model 2)) (𝓘(ℝ, Model 4)) f x = L := by
  apply HasMFDerivAt.mfderiv
  refine ⟨hf.continuousAt, ?_⟩
  have htarget := (chart x).open_target.mem_nhds
    ((chart x).map_source (mem_chart_source (Model 2) x))
  have hEq : (fun y => chart (f x) (f ((chart x).symm y))) =ᶠ[𝓝 (chart x x)] L := by
    filter_upwards [htarget] with y hy
    rw [he, (chart x).right_inv hy]
  exact (L.hasFDerivAt.congr_of_eventuallyEq hEq).hasFDerivWithinAt

private def leftModel : Model 2 →L[ℝ] Model 4 :=
  joinModel.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Model 2) (Model 2))

private def rightModel : Model 2 →L[ℝ] Model 4 :=
  joinModel.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (Model 2) (Model 2))

private theorem first_derivative (x : Surface) :
    mfderiv (𝓘(ℝ, Model 2)) (𝓘(ℝ, Model 4)) first x = leftModel :=
  factor_derivative first continuous_first leftModel chart_first x

private theorem second_derivative (x : Surface) :
    mfderiv (𝓘(ℝ, Model 2)) (𝓘(ℝ, Model 4)) second x = rightModel :=
  factor_derivative second continuous_second rightModel chart_second x

end TorusExample

namespace TorusExample

open OMA.S_mo_408771 Manifold
open scoped Topology Manifold ContDiff
open Set Function Filter

private def std (n : ℕ) : Module.Basis (Fin n) ℝ (Model n) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

private theorem coordChange_id {n : ℕ} {x y : Copies n} (h : x ∈ (chart y).source) :
    (tangentBundleCore (𝓘(ℝ, Model n)) (Copies n)).coordChange
      (achart (Model n) x) ⟨chart y, ⟨y, rfl⟩⟩ x = ContinuousLinearMap.id ℝ (Model n) := by
  have hx : x ∈ (chart x).source := mem_chart_source (Model n) x
  have ht : chart x x ∈ ((chart x).symm.trans (chart y)).source :=
    ⟨(chart x).map_source hx, by
      change (chart x).symm (chart x x) ∈ (chart y).source
      rwa [(chart x).left_inv hx]⟩
  have H := transition_translation x y ht
  change fderivWithin ℝ (⇑((chart x).symm.trans (chart y))) (range (𝓘(ℝ, Model n)))
    (chart x x) = _
  simp only [mfld_simps, fderivWithin_univ]
  change fderiv ℝ (⇑((chart x).symm.trans (chart y))) (chart x x) = _
  rw [H.fderiv_eq, fderiv_add_const, fderiv_fun_id]

private def orient {n : ℕ} (b : Fin 3 → Module.Basis (Fin n) ℝ (Model n)) :
    ManifoldOrientation n (Copies n) where
  basis x := b x.1.down
  locallyConstant := by
    rintro ⟨_, ⟨y, rfl⟩⟩
    apply IsLocallyConstant.of_constant
    intro x x'
    have hx := ((chart_source y (x : Copies n)).1 x.property).1
    have hx' := ((chart_source y (x' : Copies n)).1 x'.property).1
    simp only [coordChange_id x.property, coordChange_id x'.property,
      ContinuousLinearMap.id_apply, hx, hx']
    rfl

-- Reverse the first surface orientation on the last component.
private def selectBasis (c : Fin 3) : Module.Basis (Fin 2) ℝ (Model 2) :=
  if c = 2 then (std 2).reindex (Equiv.swap 0 1) else std 2

private def oa : ManifoldOrientation 2 Surface := orient selectBasis
private def ob : ManifoldOrientation 2 Surface := orient (fun _ => std 2)
private def om : ManifoldOrientation 4 Ambient := orient (fun _ => std 4)

private theorem leftModel_std (i : Fin 2) :
    leftModel (std 2 i) = std 4 (Fin.castAdd 2 i) := by
  ext j
  refine Fin.addCases (m := 2) (n := 2) (fun k => ?_) (fun k => ?_) j
  · simp [leftModel, joinModel_apply, join, std, EuclideanSpace.basisFun_apply,
      EuclideanSpace.single_apply, Fin.castAdd_inj]
    by_cases h : k = i
    · rw [if_pos h, if_pos (congrArg (Fin.castAdd 2) h)]
    · rw [if_neg h, if_neg (fun h' => h (Fin.castAdd_inj.mp h'))]
  · simp only [leftModel, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.inl_apply, joinModel_apply, join, Fin.addCases_right, PiLp.zero_apply,
      std, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      EuclideanSpace.single_apply]
    have hn : Fin.natAdd 2 k ≠ Fin.castAdd 2 i := by
      intro h
      have he := congrArg Fin.val h
      simp at he
      omega
    rw [if_neg hn]

private theorem rightModel_std (i : Fin 2) :
    rightModel (std 2 i) = std 4 (Fin.natAdd 2 i) := by
  ext j
  refine Fin.addCases (m := 2) (n := 2) (fun k => ?_) (fun k => ?_) j
  · simp only [rightModel, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.inr_apply, joinModel_apply, join, Fin.addCases_left, PiLp.zero_apply,
      std, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      EuclideanSpace.single_apply]
    have hn : Fin.castAdd 2 k ≠ Fin.natAdd 2 i := by
      intro h
      have he := congrArg Fin.val h
      simp at he
      omega
    rw [if_neg hn]
  · simp only [rightModel, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.inr_apply, joinModel_apply, join, Fin.addCases_right, std,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply]
    simp [Fin.ext_iff]

universe u v w

private theorem initial_det (p : Intersection first.{u,w} second.{v,w}) :
    intersectionDet oa ob om first second p = if p.val.1.1.down = 2 then -1 else 1 := by
  unfold intersectionDet
  simp only [first_derivative, second_derivative, oa, ob, om, orient]
  by_cases h : p.val.1.1.down = 2
  · simp only [h, if_true, selectBasis]
    change ((std 4).toMatrix (Fin.addCases (m := 2) (n := 2)
      (fun i => leftModel ((std 2).reindex (Equiv.swap 0 1) i))
      (fun i => rightModel (std 2 i)))).det = -1
    simp only [Module.Basis.reindex_apply, Equiv.symm_swap]
    have he : Fin.addCases (m := 2) (n := 2)
        (fun i => leftModel (std 2 (Equiv.swap 0 1 i)))
        (fun i => rightModel (std 2 i)) = std 4 ∘ Equiv.swap 0 1 := by
      funext j
      fin_cases j <;> simp only [leftModel_std, rightModel_std]
        <;> first | rfl | simp [Equiv.swap_apply_def, Fin.addCases]
    rw [he]
    have hm : (std 4).toMatrix (std 4 ∘ Equiv.swap 0 1) =
        (1 : Matrix (Fin 4) (Fin 4) ℝ).submatrix id (Equiv.swap 0 1) := by
      ext i j
      simp [Module.Basis.toMatrix_apply, Matrix.submatrix_apply, Matrix.one_apply,
        eq_comm, Finsupp.single_apply]
    rw [hm, Matrix.det_permute', Equiv.Perm.sign_swap (by decide), Matrix.det_one]
    norm_num
  · simp only [h, if_false, selectBasis]
    change ((std 4).toMatrix (Fin.addCases (m := 2) (n := 2)
      (fun i => leftModel (std 2 i)) (fun i => rightModel (std 2 i)))).det = 1
    have he : Fin.addCases (m := 2) (n := 2)
        (fun i => leftModel (std 2 i)) (fun i => rightModel (std 2 i)) = ⇑(std 4) := by
      funext j
      refine Fin.addCases (m := 2) (n := 2) (fun i => ?_) (fun i => ?_) j
      · rw [Fin.addCases_left, leftModel_std]
      · rw [Fin.addCases_right, rightModel_std]
    rw [he, Module.Basis.toMatrix_self, Matrix.det_one]

end TorusExample

namespace TorusExample

open OMA.S_mo_408771
open scoped Manifold ContDiff
open Set

universe u v w

private def zeroPair (c : Fin 3) : Intersection first.{u,w} second.{v,w} :=
  ⟨((⟨c⟩, 0), (⟨c⟩, 0)), rfl⟩

private theorem eq_zeroPair (p : Intersection first.{u,w} second.{v,w}) :
    p = zeroPair p.val.1.1.down := by
  have hlabel := congrArg (fun z : Ambient.{w} => z.1.down) p.property
  have hleft : p.val.1.2 = 0 := by
    funext i
    simpa only [first, second, join, Fin.addCases_left] using
      congrArg (fun z : Ambient.{w} => z.2 (Fin.castAdd 2 i)) p.property
  have hright : p.val.2.2 = 0 := by
    funext i
    simpa only [first, second, join, Fin.addCases_right] using
      congrArg (fun z : Ambient.{w} => z.2 (Fin.natAdd 2 i)) p.property.symm
  exact Subtype.ext (Prod.ext (Prod.ext rfl hleft)
    (Prod.ext (ULift.ext _ _ hlabel.symm) hright))

private theorem initial_signed :
    (algebraicIntersection oa ob om first.{u,w} second.{v,w}).natAbs = 1 := by
  classical
  unfold algebraicIntersection
  have hpair {i j : Fin 3} :
      (zeroPair i : Intersection first.{u,w} second.{v,w}) = zeroPair j ↔ i = j := by
    constructor
    · exact fun h => congrArg (fun q => q.val.1.1.down) h
    · rintro rfl
      rfl
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hp : {p : Intersection first.{u,w} second.{v,w} |
      0 < intersectionDet oa ob om first second p} = {zeroPair 0, zeroPair 1} := by
    ext p
    simp only [mem_setOf_eq, initial_det, mem_insert_iff, mem_singleton_iff]
    rw [eq_zeroPair p]
    change 0 < (if p.val.1.1.down = 2 then (-1 : ℝ) else 1) ↔
      zeroPair p.val.1.1.down = zeroPair 0 ∨ zeroPair p.val.1.1.down = zeroPair 1
    simp only [hpair]
    generalize p.val.1.1.down = c
    fin_cases c
    · change (0 < if (0 : Fin 3) = 2 then (-1 : ℝ) else 1) ↔ _
      simp [h02]
    · change (0 < if (1 : Fin 3) = 2 then (-1 : ℝ) else 1) ↔ _
      simp [h12]
    · change (0 < if (2 : Fin 3) = 2 then (-1 : ℝ) else 1) ↔ (2 : Fin 3) = 0 ∨ 2 = 1
      simp [Ne.symm h02, Ne.symm h12]
  have hn : {p : Intersection first.{u,w} second.{v,w} |
      intersectionDet oa ob om first second p < 0} = {zeroPair 2} := by
    ext p
    simp only [mem_setOf_eq, initial_det, mem_singleton_iff]
    rw [eq_zeroPair p]
    change (if p.val.1.1.down = 2 then (-1 : ℝ) else 1) < 0 ↔
      zeroPair p.val.1.1.down = zeroPair 2
    simp only [hpair]
    generalize p.val.1.1.down = c
    fin_cases c
    · change ((if (0 : Fin 3) = 2 then (-1 : ℝ) else 1) < 0) ↔ (0 : Fin 3) = 2
      simp [h02]
    · change ((if (1 : Fin 3) = 2 then (-1 : ℝ) else 1) < 0) ↔ (1 : Fin 3) = 2
      simp [h12]
    · change ((if (2 : Fin 3) = 2 then (-1 : ℝ) else 1) < 0) ↔ (2 : Fin 3) = 2
      simp
  have h01 : (zeroPair 0 : Intersection first.{u,w} second.{v,w}) ≠ zeroPair 1 :=
    fun h => (by decide : (0 : Fin 3) ≠ 1) (congrArg (fun q => q.val.1.1.down) h)
  rw [hp, hn, ncard_pair h01, ncard_singleton]
  decide

private theorem initial_transverse : Transverse oa ob om first.{u,w} second.{v,w} := by
  intro p
  rw [initial_det]
  split <;> norm_num

end TorusExample

namespace TorusExample

open OMA.S_mo_408771
open scoped Topology Manifold ContDiff
open Set Function

private theorem restrict_isotopy
    [ChartedSpace (Model 2) Surface] [ChartedSpace (Model 4) Ambient]
    {f g : Surface → Ambient} (h : SmoothIsotopic f g) :
    ∃ F : ↑unitInterval × Surface → Ambient,
      Continuous F ∧ (∀ a, F (0, a) = f a) ∧ (∀ a, F (1, a) = g a) := by
  obtain ⟨F, hF, _, h0, h1⟩ := h
  let j (p : ↑unitInterval × Surface) : ℝ × Surface := (p.1, p.2)
  have hj : Continuous j := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hm : MapsTo j univ (Icc (0 : ℝ) 1 ×ˢ (univ : Set Surface)) :=
    fun p _ => ⟨p.1.property, mem_univ _⟩
  exact ⟨F ∘ j, continuousOn_univ.mp (hF.continuousOn.comp hj.continuousOn hm), h0, h1⟩

universe u v w

private theorem initial_geometry :
    ∃ (ca : ChartedSpace (Model 2) Surface.{u}) (cb : ChartedSpace (Model 2) Surface.{v})
        (cm : ChartedSpace (Model 4) Ambient.{w}),
      letI := ca
      letI := cb
      letI := cm
      ∃ (ma : IsManifold (𝓘(ℝ, Model 2)) ∞ Surface.{u})
        (mb : IsManifold (𝓘(ℝ, Model 2)) ∞ Surface.{v})
        (mm : IsManifold (𝓘(ℝ, Model 4)) ∞ Ambient.{w}),
        letI := ma
        letI := mb
        letI := mm
        ∃ (oA : ManifoldOrientation 2 Surface.{u}) (oB : ManifoldOrientation 2 Surface.{v})
          (oM : ManifoldOrientation 4 Ambient.{w}),
          SmoothEmbedding first.{u,w} ∧ SmoothEmbedding second.{v,w} ∧ Transverse oA oB oM first second ∧
          (algebraicIntersection oA oB oM first second).natAbs = 1 := by
  exact ⟨copiesCharted 2, copiesCharted 2, copiesCharted 4,
    copiesSmooth 2, copiesSmooth 2, copiesSmooth 4,
    oa, ob, om, first_embedding, second_embedding, initial_transverse, initial_signed⟩

end TorusExample

open TorusExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408771.main) := by
  classical
  intro h
  obtain ⟨ca, cb, cm, ma, mb, mm, oA, oB, oM, hf, hg, hT, halg⟩ := initial_geometry
  letI := ca
  letI := cb
  letI := cm
  letI := ma
  letI := mb
  letI := mm
  obtain ⟨f', g', hf', hg', _, hcount⟩ := h Surface Surface Ambient oA oB oM first second hf hg hT
  obtain ⟨F, hF, hF0, hF1⟩ := restrict_isotopy hf'
  obtain ⟨G, hG, hG0, hG1⟩ := restrict_isotopy hg'
  rw [halg, ← funext hF1, ← funext hG1] at hcount
  exact TorusExample.forced_count_ne_one
    (TorusExample.torus_surjective Cube.surjective_bounded_displacement)
    F G hF hG hF0 hG0 hcount
