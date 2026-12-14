import OMAStatements.S_mo_510333
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_510333 in
theorem OMA.qB_zero_x173 (q : ℕ) : ∀ n k : ℕ, qBinom q n (n + k + 1) = 0 := by
  intro n
  induction n with
  | zero => intro k; simp [qBinom]
  | succ n ih =>
    intro k
    have h1 := ih (k + 1)
    have h2 := ih k
    rw [show n + 1 + k + 1 = (n + k + 1) + 1 by omega, qBinom]
    rw [show n + k + 1 + 1 = n + (k + 1) + 1 by omega, h1, show n + (k+1) + 1 = n + k + 1 + 1 by omega]
    simp [h2]

open OMA.S_mo_510333 in
theorem OMA.qB_diag_x173 (q : ℕ) : ∀ n : ℕ, qBinom q n n = 1 := by
  intro n
  induction n with
  | zero => simp [qBinom]
  | succ n ih =>
    rw [qBinom, ih]
    have := OMA.qB_zero_x173 q n 0
    simp at this
    simp [this]

open OMA.S_mo_510333 in
theorem OMA.qB_one_x173 (q : ℕ) : ∀ n : ℕ, qBinom q (n + 1) 1 = ∑ i : Fin (n + 1), q ^ i.val := by
  intro n
  induction n with
  | zero => simp [qBinom]
  | succ n ih =>
    rw [qBinom, ih, Fin.sum_univ_eq_sum_range (fun i => q ^ i), Fin.sum_univ_eq_sum_range (fun i => q ^ i),
      Finset.sum_range_succ' _ (n + 1), Finset.mul_sum]
    simp only [qBinom, pow_zero]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => by ring)

open OMA.S_mo_510333 in
theorem OMA.solution : type_of% @OMA.S_mo_510333.main := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro L _ _ S
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun x hx y hy => h2 x hx y hy ?_⟩
      have hx' : x ≠ ⊥ := h1 hx
      show x ⊔ y ≠ ⊥
      intro h
      exact hx' (le_bot_iff.mp (h ▸ le_sup_left))
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun x hx y hy _ => h2 x hx y hy⟩
  · intro F K _ _ ι n v
    constructor
    · intro h W ⟨w, hw, hw0⟩
      exact ⟨w, hw, h w hw0⟩
    · intro h w hw0
      obtain ⟨w', hw', hne⟩ := h {w} ⟨w, rfl, hw0⟩
      rw [Set.mem_singleton_iff] at hw'
      subst hw'
      exact hne
  · intro K _ n i t y hy
    constructor
    · intro h
      have := congrFun h i
      simpa [bl0Map, hy] using this
    · intro ht
      funext j
      simp [bl0Map, ht]
  · intro K _ n c t y
    simp only [dotProd, bl0Map, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  · intro K _ n j t y hy
    refine ⟨?_, ?_⟩
    · simp [bl0Transition, hy]
    · funext k
      simp only [bl0Transition, bl0Map]
      field_simp
  · intro R _ _ h hh
    refine ⟨fun k r s hrs => ?_, fun k m r s => ?_⟩
    · simp only [reesMap] at hrs
      exact mul_right_cancel₀ (pow_ne_zero k hh) hrs
    · simp only [reesMap]; ring
  · exact OMA.qB_one_x173
  · intro q; simp [boundaryDivisorCount, qBinom]
  · intro q; simp [boundaryDivisorCount, qBinom, Fin.sum_univ_succ]; ring
  · exact fun q n => OMA.qB_diag_x173 q n
