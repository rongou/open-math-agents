import OMAStatements.S_mo_282373
import Mathlib
open OMA.S_mo_282373
private theorem transT (a : Ordinal) (n : ℕ) : ∀ {x : ZFSet}, x ∈ tower a n → x ⊆ tower a n := by
  induction n with
  | zero => exact fun {x} hx => (ZFSet.isOrdinal_toZFSet a).isTransitive x hx
  | succ n ih =>
    intro x hx y hy
    exact ZFSet.mem_powerset.mpr (ih (ZFSet.mem_powerset.mp hx hy))
private theorem monoA {a b : Ordinal} (h : a ≤ b) (n : ℕ) : tower a n ⊆ tower b n := by
  induction n with
  | zero => exact Ordinal.toZFSet_subset_toZFSet_iff.mpr h
  | succ n ih => intro x hx; exact ZFSet.mem_powerset.mpr (fun _ hy => ih (ZFSet.mem_powerset.mp hx hy))
private theorem monoN (a : Ordinal) {n m : ℕ} (h : n ≤ m) : tower a n ⊆ tower a m := by
  induction h with
  | refl => exact fun _ h => h
  | step h ih => exact fun _ hx => ZFSet.mem_powerset.mpr (transT _ _ (ih hx))
theorem OMA.solution : type_of% @OMA.S_mo_282373.main := by
  intro x
  constructor
  · intro h
    induction h with
    | ord a => exact ⟨a,0,fun _ h => h⟩
    | sub _ hs ih => obtain ⟨a,n,hh⟩ := ih; exact ⟨a,n,fun _ h => hh (hs h)⟩
    | power _ ih => obtain ⟨a,n,hh⟩ := ih; exact ⟨a,n+1,fun _ h => ZFSet.mem_powerset.mpr (fun _ hy => hh (ZFSet.mem_powerset.mp h hy))⟩
    | union _ ih =>
      obtain ⟨a,n,hh⟩ := ih
      refine ⟨a,n,?_⟩
      intro y hy
      obtain ⟨z,hz,hy⟩ := ZFSet.mem_sUnion.mp hy
      exact transT _ _ (hh hz) hy
    | pair _ _ ix iy =>
      obtain ⟨a,n,hx⟩ := ix
      obtain ⟨b,m,hy⟩ := iy
      refine ⟨max a b,max n m + 1,?_⟩
      intro z hz
      rcases ZFSet.mem_pair.mp hz with rfl | rfl
      · exact ZFSet.mem_powerset.mpr (fun _ h => monoN _ (le_max_left n m) (monoA (le_max_left a b) n (hx h)))
      · exact ZFSet.mem_powerset.mpr (fun _ h => monoN _ (le_max_right n m) (monoA (le_max_right a b) m (hy h)))
  · rintro ⟨a,n,h⟩
    apply G.sub _ h
    clear h x
    induction n with
    | zero => exact G.ord a
    | succ n ih => exact G.power ih
