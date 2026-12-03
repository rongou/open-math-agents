import OMAStatements.S_mo_270075
import Mathlib
open Finset OMA.S_mo_270075
private theorem stepH {n r} (a : Shape n) (T : Filling n r) (h : Fin r) (i : Fin n) : height a T (h.val+1) i = height a T h i + bit T h i := by
 classical
 unfold height bit
 by_cases hm : h ∈ T i
 · have e : (T i).filter (fun x => x.val < h.val+1) = insert h ((T i).filter (fun x => x.val < h.val)) := by
    ext x
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨hx, hl⟩
      by_cases he : x.val = h.val
      · exact Or.inl (Fin.ext he)
      · exact Or.inr ⟨hx, by omega⟩
    · rintro (rfl | ⟨hx, hl⟩)
      · exact ⟨hm, by omega⟩
      · exact ⟨hx, by omega⟩
   rw [e]
   simp [hm, Nat.add_assoc]
 · have e : (T i).filter (fun x => x.val < h.val+1) = (T i).filter (fun x => x.val < h.val) := by
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hx, hl⟩
      have hn : x.val ≠ h.val := fun he => hm (Fin.ext he ▸ hx)
      exact ⟨hx, by omega⟩
    · rintro ⟨hx, hl⟩
      exact ⟨hx, by omega⟩
   rw [e]
   simp [hm]
theorem OMA.solution : type_of% @OMA.S_mo_270075.main := by
 classical
 intro n r a b l _ _ _ _
 simp only [coeff, ne_eq, card_eq_zero, ← Finset.nonempty_iff_ne_empty, Finset.Nonempty, mem_filter, mem_univ, true_and]
 constructor
 · rintro ⟨A, ha, hl, hm, hd, hw, ht⟩
   let T : Filling n r := fun i => univ.filter (fun h => A h i < A (h.val+1) i)
   have d (h : Fin r) (i : Fin n) : bit T h i = A (h.val+1) i - A h i := by
    have hh := hd h i
    simp [bit,T]; split <;> omega
   have eq (h : ℕ) (hh : h ≤ r) : height a T h = A h := by
    induction h with
    | zero => funext i; simp [height,ha]
    | succ h ih =>
      let j : Fin r := ⟨h, by omega⟩
      funext i
      have s := stepH a T j i
      rw [d] at s
      have e := congrFun (ih (by omega)) i
      have hh' := hd j i
      change height a T (h+1) i = height a T h i + (A (h+1) i - A h i) at s
      change A h i ≤ A (h+1) i ∧ _ at hh'
      omega
   exact ⟨T, (eq r le_rfl).trans hl, fun h hh => eq h hh ▸ hm h hh, by simpa only [d] using hw, by simpa only [funext (d _)] using ht⟩
 · rintro ⟨T, hl, hm, hw, ht⟩
   have d (h : Fin r) (i : Fin n) : height a T (h.val+1) i - height a T h i = bit T h i := by rw [stepH]; omega
   refine ⟨height a T, ?_, hl, hm, ?_, ?_, ?_⟩
   · funext i; simp [height]
   · intro h i; rw [stepH]; unfold bit; split <;> omega
   · simpa only [d] using hw
   · simpa only [d] using ht
