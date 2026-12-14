import OMAStatements.S_mo_268872
import Mathlib

open OMA.S_mo_268872

/-! The six-vertex witness and its six-colouring are from @ivillar (PR #72212). The lower
bound follows by taking the colour of the triple: its edges would form a perfect matching
on the three remaining vertices. -/

namespace OMA.P_mo_268872

def E6 : Finset (Finset (Fin 6)) :=
  {{0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5}, {1, 2}, {1, 3}, {1, 4}, {1, 5}, {2, 3}, {2, 4},
    {2, 5}, {3, 4, 5}}

def col6 (e : Finset (Fin 6)) : ℕ :=
  if e = {0, 1} then 1 else if e = {0, 2} then 2 else if e = {0, 3} then 3 else
  if e = {0, 4} then 4 else if e = {0, 5} then 5 else if e = {1, 2} then 3 else
  if e = {1, 3} then 2 else if e = {1, 4} then 5 else if e = {1, 5} then 6 else
  if e = {2, 3} then 5 else if e = {2, 4} then 6 else if e = {2, 5} then 4 else 1

theorem lin : IsLinearHypergraph E6 := by
  unfold IsLinearHypergraph E6
  decide +kernel

theorem col6_ok : (∀ e ∈ E6, col6 e ∈ Finset.Icc 1 6) ∧
    ∀ e₁ ∈ E6, ∀ e₂ ∈ E6, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col6 e₁ ≠ col6 e₂ := by
  unfold E6 col6
  decide +kernel

theorem card13 : E6.card = 13 := by
  unfold E6
  decide +kernel

/-- The colour of the bottom triple would have to match all three top vertices in a triangle. -/
theorem no5 (c : Finset (Fin 6) → ℕ) (hc : ∀ e ∈ E6, c e ∈ Finset.Icc 1 5)
    (hp : ∀ e₁ ∈ E6, ∀ e₂ ∈ E6, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → c e₁ ≠ c e₂) : False := by
  let T : Finset (Fin 6) := {3,4,5}
  have ht : T ∈ E6 := by decide
  have cover (i : Fin 6) (hi : i.val < 3) :
      ∃ e ∈ E6, i ∈ e ∧ ¬(e ∩ T).Nonempty ∧ c e = c T := by
    let star := E6.filter (fun e => i ∈ e)
    have hs : star.card = 5 := (by decide : ∀ j : Fin 6, j.val < 3 →
      (E6.filter (fun e => j ∈ e)).card = 5) i hi
    have inj : Set.InjOn c (star : Set (Finset (Fin 6))) := by
      intro e he f hf h
      obtain ⟨he, hie⟩ := Finset.mem_filter.mp he
      obtain ⟨hf, hif⟩ := Finset.mem_filter.mp hf
      by_contra ne
      exact hp e he f hf ne ⟨i, Finset.mem_inter.mpr ⟨hie,hif⟩⟩ h
    have allColors : star.image c = Finset.Icc 1 5 := by
      apply Finset.eq_of_subset_of_card_le
      · intro k hk
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hk
        exact hc _ (Finset.mem_filter.mp he).1
      · rw [Finset.card_image_of_injOn inj, hs]
        decide
    obtain ⟨e, he, hcol⟩ := Finset.mem_image.mp (allColors ▸ hc _ ht)
    obtain ⟨he, hie⟩ := Finset.mem_filter.mp he
    have hit : i ∉ T := (by decide : ∀ j : Fin 6, j.val < 3 → j ∉ T) i hi
    exact ⟨e, he, hie, fun h => hp _ he _ ht (fun eq => hit (eq ▸ hie)) h hcol, hcol⟩
  have triangle : ∀ e ∈ E6, (0 : Fin 6) ∈ e → ¬(e ∩ T).Nonempty →
      ∃ i : Fin 6, i.val < 3 ∧ i ∉ e ∧
        ∀ f ∈ E6, i ∈ f → ¬(f ∩ T).Nonempty → (f ∩ e).Nonempty := by decide +kernel
  obtain ⟨e, he, h0, hd, hec⟩ := cover 0 (by decide)
  obtain ⟨i, hi, hne, meet⟩ := triangle e he h0 hd
  obtain ⟨f, hf, hif, hdt, hfc⟩ := cover i hi
  exact hp _ hf _ he (fun h => hne (h ▸ hif)) (meet f hf hif hdt) (hfc.trans hec.symm)

end OMA.P_mo_268872

open OMA.P_mo_268872

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_268872.main) := by
  intro h
  have hnum : edgeColoringNumber E6 = Fintype.card (Fin 6) := by
    rw [Fintype.card_fin]
    unfold edgeColoringNumber
    have h6 : 6 ∈ {k : ℕ | 0 < k ∧ ∃ c : Finset (Fin 6) → ℕ, (∀ e ∈ E6, c e ∈ Finset.Icc 1 k) ∧
        ∀ e₁ ∈ E6, ∀ e₂ ∈ E6, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → c e₁ ≠ c e₂} := by
      exact ⟨by norm_num, col6, col6_ok⟩
    apply le_antisymm
    · exact Nat.sInf_le h6
    · apply le_csInf ⟨6, h6⟩
      rintro k ⟨hk, c, hc, hp⟩
      by_contra! hlt
      refine no5 c (fun e he => ?_) hp
      have := Finset.mem_Icc.1 (hc e he)
      exact Finset.mem_Icc.2 ⟨this.1, by omega⟩
  obtain ⟨v₀, hv⟩ := h (Fin 6) E6 lin ⟨3, by norm_num, by simp⟩ hnum
  have h13 := card13
  have hc6 : E6.card ≤ 6 := by
    rw [hv]
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_singleton]
    have := Finset.card_image_le (s := Finset.univ.erase v₀)
      (f := fun v => ({v₀, v} : Finset (Fin 6)))
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
    omega
  omega
