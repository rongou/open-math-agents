import OMAReductions.R_oeis_a288424_R1
import Mathlib

-- Step oeis-a288424.R1.H1: hypothesis H1 of reduction oeis-a288424.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a288424


namespace OMA.AuxStep

open OMA.S_oeis_a288424

def tri (n : ℕ) : ℕ := n * (n + 1) / 2

theorem tri_succ (n : ℕ) : tri (n + 1) = tri n + n + 1 := by
  unfold tri
  have h : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
  omega

theorem pos_tri (n : ℕ) : ∀ k ≤ n, pos (tri n + k) = (n,k) := by
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst k
    rfl
  | succ n ih =>
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.add_zero, tri_succ, pos, ih n le_rfl]
      simp [nextPos]
    | succ k ik =>
      intro hk
      rw [← Nat.add_assoc, pos, ik (by omega)]
      simp [nextPos, show k < n + 1 by omega]

theorem tri_strict : StrictMono tri := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [tri_succ]
  omega

theorem exists_above (l : List (ℕ × ℕ × ℕ)) :
    ∃ m : ℕ, ∀ e ∈ l, e.2.2 < m := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨max (x.2.2 + 1) m, ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    · exact lt_of_lt_of_le (hm e he) (le_max_right _ _)

theorem next_valid (l : List (ℕ × ℕ × ℕ)) (p : ℕ × ℕ) :
    ∀ e ∈ l, onLine (e.1,e.2.1) p → e.2.2 ≠ next l p := by
  unfold next
  obtain ⟨m, hm⟩ := exists_above l
  exact Nat.sInf_mem (s := {m : ℕ | ∀ e ∈ l, onLine (e.1,e.2.1) p → e.2.2 ≠ m})
    ⟨m, fun e he _ => ne_of_lt (hm e he)⟩

theorem entry_mem {i j : ℕ} (h : i < j) :
    ((pos i).1, (pos i).2, val i) ∈ st j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [st]
    by_cases h' : i = j
    · subst i
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by omega))

theorem lead_inj : Function.Injective lead := by
  have aux : ∀ i j : ℕ, i < j → lead i ≠ lead j := by
    intro i j hij
    have ht : tri i < tri j := tri_strict hij
    have hm := entry_mem ht
    have hv := next_valid (st (tri j)) (pos (tri j)) _ hm
    have hp : onLine ((pos (tri i)).1, (pos (tri i)).2) (pos (tri j)) := by
      have hi := pos_tri i 0 (Nat.zero_le i)
      have hj := pos_tri j 0 (Nat.zero_le j)
      rw [Nat.add_zero] at hi hj
      rw [hi,hj]
      exact Or.inr (Or.inl rfl)
    exact hv hp
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (aux i j h he)
  · exact h
  · exact False.elim (aux j i h he.symm)

theorem sum_lower (s : Finset ℕ) :
    (∑ i ∈ Finset.range s.card, i) ≤ ∑ i ∈ s, i := by
  classical
  let f := s.orderEmbOfFin rfl
  have hf : ∀ i : Fin s.card, i.val ≤ f i := by
    intro i
    obtain ⟨i, hi⟩ := i
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hi' : i < s.card := by omega
      have hlt : f ⟨i, hi'⟩ < f ⟨i+1,hi⟩ := f.strictMono (by exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
      have hle := ih hi'
      change i ≤ f ⟨i, hi'⟩ at hle
      change i + 1 ≤ f ⟨i+1,hi⟩
      omega
  have he : Finset.univ.map f.toEmbedding = s := Finset.map_orderEmbOfFin_univ s rfl
  calc
    (∑ i ∈ Finset.range s.card, i) = ∑ i : Fin s.card, i.val := by
      exact (Fin.sum_univ_eq_sum_range (fun x : ℕ => x) s.card).symm
    _ ≤ ∑ i : Fin s.card, f i := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hf i)
    _ = ∑ i ∈ Finset.univ.map f.toEmbedding, i := by rw [Finset.sum_map]; rfl
    _ = ∑ i ∈ s, i := by rw [he]

end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a288424_R1.H1 := by
  unfold OMA.R_oeis_a288424_R1.H1
  intro n
  open OMA.S_oeis_a288424 in
  have hc : ((Finset.range (n+1)).image lead).card = n+1 := by
    rw [Finset.card_image_of_injective _ OMA.AuxStep.lead_inj, Finset.card_range]
  open OMA.S_oeis_a288424 in
  have hs := OMA.AuxStep.sum_lower ((Finset.range (n+1)).image lead)
  rw [hc, Finset.sum_image (fun _ _ _ _ h => OMA.AuxStep.lead_inj h)] at hs
  unfold OMA.S_oeis_a288424.a OMA.S_oeis_a288424.b
  rw [Finset.sum_sub_distrib]
  exact sub_nonneg.mpr (by simpa only [Nat.cast_sum] using Int.ofNat_le.mpr hs)
