import OMAStatements.S_mo_282373
import Mathlib

universe u

theorem OMA.tower_trans (a : Ordinal.{u}) :
    ∀ n, (OMA.S_mo_282373.tower a n).IsTransitive := by
  intro n
  induction n with
  | zero => exact (ZFSet.isOrdinal_toZFSet a).isTransitive
  | succ n ih => exact ih.powerset

theorem OMA.pow_mono {x y : ZFSet.{u}} (h : x ⊆ y) : x.powerset ⊆ y.powerset := by
  rw [ZFSet.subset_def]
  intro z hz
  rw [ZFSet.mem_powerset] at hz ⊢
  exact subset_trans hz h

theorem OMA.tower_mono_ord {a b : Ordinal.{u}} (h : a ≤ b) :
    ∀ n, OMA.S_mo_282373.tower a n ⊆ OMA.S_mo_282373.tower b n := by
  intro n
  induction n with
  | zero => exact Ordinal.toZFSet_subset_toZFSet_iff.2 h
  | succ n ih => exact OMA.pow_mono ih

theorem OMA.tower_mono_add (a : Ordinal.{u}) (n : ℕ) :
    ∀ k, OMA.S_mo_282373.tower a n ⊆ OMA.S_mo_282373.tower a (n + k) := by
  intro k
  induction k with
  | zero =>
    rw [ZFSet.subset_def]
    intro z hz
    exact hz
  | succ k ih =>
    exact subset_trans ih
      (ZFSet.isTransitive_iff_subset_powerset.1 (OMA.tower_trans a (n + k)))

theorem OMA.solution : type_of% @OMA.S_mo_282373.main := by
  intro x
  constructor
  · intro h
    induction h with
    | ord a => exact ⟨a, 0, ZFSet.subset_def.2 (fun z hz => hz)⟩
    | @pair x y hx hy ihx ihy =>
      obtain ⟨a, n, hxa⟩ := ihx
      obtain ⟨b, m, hyb⟩ := ihy
      refine ⟨max a b, n + m + 1, ?_⟩
      have h1 : x ⊆ OMA.S_mo_282373.tower (max a b) (n + m) :=
        subset_trans hxa (subset_trans (OMA.tower_mono_ord (le_max_left a b) n)
          (OMA.tower_mono_add _ n m))
      have h2 : y ⊆ OMA.S_mo_282373.tower (max a b) (n + m) := by
        refine subset_trans hyb (subset_trans (OMA.tower_mono_ord (le_max_right a b) m) ?_)
        rw [Nat.add_comm n m]
        exact OMA.tower_mono_add _ m n
      rw [ZFSet.subset_def]
      intro z hz
      rw [ZFSet.mem_pair] at hz
      show z ∈ (OMA.S_mo_282373.tower (max a b) (n + m)).powerset
      rw [ZFSet.mem_powerset]
      rcases hz with rfl | rfl
      · exact h1
      · exact h2
    | @union x hx ih =>
      obtain ⟨a, n, h⟩ := ih
      refine ⟨a, n, ?_⟩
      rw [ZFSet.subset_def]
      intro z hz
      rw [ZFSet.mem_sUnion] at hz
      obtain ⟨w, hw, hzw⟩ := hz
      exact ZFSet.subset_def.1 ((OMA.tower_trans a n) w (ZFSet.subset_def.1 h hw)) hzw
    | @sub x y hx hyx ih =>
      obtain ⟨a, n, h⟩ := ih
      exact ⟨a, n, subset_trans hyx h⟩
    | @power x hx ih =>
      obtain ⟨a, n, h⟩ := ih
      exact ⟨a, n + 1, OMA.pow_mono h⟩
  · rintro ⟨a, n, h⟩
    have hG : ∀ n, OMA.S_mo_282373.G (OMA.S_mo_282373.tower a n) := by
      intro n
      induction n with
      | zero => exact OMA.S_mo_282373.G.ord a
      | succ n ih => exact OMA.S_mo_282373.G.power ih
    exact OMA.S_mo_282373.G.sub (hG n) h
