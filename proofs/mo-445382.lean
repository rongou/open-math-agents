import OMAStatements.S_mo_445382
import Mathlib
open OMA.S_mo_445382
private def ev {X : Type} (f : (n : ℕ) → Stage n → X) (s : Multiset ℝ) := f _ ⟨s,rfl⟩
private theorem ev_eq {X : Type} (f : (n : ℕ) → Stage n → X) {n} (s : Stage n) : ev f s.val = f n s := by rcases s with ⟨s,rfl⟩; rfl
private theorem descend (X : Type) (f : (n : ℕ) → Stage n → X) (h : ∀ n s, f (n+1) (pad s) = f n s) (s : Multiset ℝ) : ev f (s.filter (· ≠ 0)) = ev f s := by
  classical
  induction k : s.card using Nat.strong_induction_on generalizing s with
  | h k ih =>
    by_cases hz : (0:ℝ) ∈ s
    · obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem hz
      have ht := ih t.card (by simpa [← k]) t rfl
      have hp : ev f (0 ::ₘ t) = ev f t := (ev_eq f (pad (⟨t,rfl⟩ : Stage t.card))).trans (h t.card ⟨t,rfl⟩)
      simpa using ht.trans hp.symm
    · have he : s.filter (· ≠ 0) = s := Multiset.filter_eq_self.mpr (by aesop)
      rw [he]
theorem OMA.solution : type_of% @OMA.S_mo_445382.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro X f h
    refine ⟨fun s => f _ ⟨s.val,rfl⟩, ?_, ?_⟩
    · rintro n ⟨s,rfl⟩; exact descend X f h s
    · intro g hg; funext s
      have he : strip (⟨s.val,rfl⟩ : Stage s.val.card) = s := Subtype.ext (Multiset.filter_eq_self.mpr (by have := s.property; aesop))
      simpa [he] using hg _ ⟨s.val,rfl⟩
  · exact ⟨⟨0, by simp⟩, ⟨{1}, by norm_num⟩, by simp⟩
  · intro l
    apply Filter.tendsto_pure.mpr
    apply Filter.Eventually.of_forall
    intro k
    apply Subtype.ext
    simp [strip,proj]

