import OMAStatements.S_mo_93081
import Mathlib

private lemma smallPart (f : ℕ → ℕ) (A : Set ℕ)
    (h : ∀ c, ({x | x ∈ A ∧ f x = c} : Set ℕ).Finite) (n : ℕ) :
    ({x | x ∈ A ∧ f x ≤ n} : Set ℕ).Finite := by
  induction n with
  | zero => simpa using h 0
  | succ n ih =>
    apply (ih.union (h (n+1))).subset
    intro x hx
    change x ∈ A ∧ f x ≤ n+1 at hx
    change (x ∈ A ∧ f x ≤ n) ∨ (x ∈ A ∧ f x = n+1)
    rcases Nat.lt_or_eq_of_le hx.2 with hlt | heq
    · left
      exact ⟨hx.1, Nat.le_of_lt_succ hlt⟩
    · right
      exact ⟨hx.1, heq⟩

theorem OMA.solution : type_of% @OMA.S_mo_93081.main := by
  classical
  intro f A hA
  by_cases H : ∃ c, ({x | x ∈ A ∧ f x = c} : Set ℕ).Infinite
  · obtain ⟨c,hc⟩ := H
    exact ⟨_, fun x hx => hx.1, hc, Or.inl ⟨c, fun x hx => hx.2⟩⟩
  · push_neg at H
    have step (n : ℕ) : ∃ m ∈ A, n < m ∧ f n < f m := by
      obtain ⟨m, hm, hbig⟩ := (hA.diff (smallPart f A H (f n))).exists_gt n
      exact ⟨m, hm.1, hbig, lt_of_not_ge (fun h => hm.2 ⟨hm.1,h⟩)⟩
    choose s hs hlt using step
    let g : ℕ → ℕ := Nat.rec (s 0) (fun _ p => s p)
    have hg : StrictMono g := strictMono_nat_of_lt_succ (fun i => (hlt (g i)).1)
    have hf : StrictMono (f ∘ g) := strictMono_nat_of_lt_succ (fun i => (hlt (g i)).2)
    refine ⟨Set.range g, ?_, Set.infinite_range_of_injective hg.injective, Or.inr ?_⟩
    · rintro _ ⟨i,rfl⟩
      cases i <;> apply hs
    · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hij
      exact hf (hg.lt_iff_lt.mp hij)
