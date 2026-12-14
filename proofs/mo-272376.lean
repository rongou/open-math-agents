import OMAStatements.S_mo_272376

open OMA.S_mo_272376

namespace OMA.P_mo_272376

theorem card_word (r s : ℕ) : Nat.card (Word r s) = ∑ d ∈ Finset.Ico 2 s, r ^ d := by
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_fin]
  exact Finset.sum_coe_sort (Finset.Ico 2 s) (fun d => r ^ d)

theorem exists_range {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (p : Submodule K V) : ∃ f : V →ₗ[K] V, LinearMap.range f = p := by
  obtain ⟨q, hq⟩ := p.exists_isCompl
  refine ⟨p.subtype ∘ₗ Submodule.projectionOnto p q hq, ?_⟩
  rw [LinearMap.range_comp, Submodule.range_projectionOnto, Submodule.map_subtype_top]

theorem card_submodule_le {K : Type} [Field K] [Finite K] (W : Type) [Fintype W]
    [DecidableEq W] :
    Nat.card (Submodule K (W → K)) ≤ Nat.card K ^ (Nat.card W ^ 2) := by
  have hinj : Function.Injective
      (fun p : Submodule K (W → K) => Classical.choose (exists_range p)) := by
    intro p q h
    have h1 := Classical.choose_spec (exists_range p)
    have h2 := Classical.choose_spec (exists_range q)
    simp only at h
    rw [← h1, ← h2, h]
  have : Finite (Matrix W W K) := by unfold Matrix; infer_instance
  have : Finite ((W → K) →ₗ[K] (W → K)) :=
    Finite.of_equiv _ (LinearMap.toMatrix' (R := K) (m := W) (n := W)).toEquiv.symm
  calc Nat.card (Submodule K (W → K)) ≤ Nat.card ((W → K) →ₗ[K] (W → K)) :=
        Nat.card_le_card_of_injective _ hinj
    _ = Nat.card (Matrix W W K) :=
        Nat.card_congr (LinearMap.toMatrix' (R := K) (m := W) (n := W)).toEquiv
    _ = Nat.card K ^ (Nat.card W ^ 2) := by
        unfold Matrix
        rw [Nat.card_fun, Nat.card_fun, ← pow_mul, sq]

def emb (r s : ℕ) (hs : 3 ≤ s) (x : Fin (s - 1) → Fin r) : Word r s :=
  ⟨⟨s - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩, x⟩

theorem emb_inj (r s : ℕ) (hs : 3 ≤ s) : Function.Injective (emb r s hs) :=
  fun _ _ h => sigma_mk_injective h

def coordSub (K : Type) [Field K] (r s : ℕ) (hs : 3 ≤ s) (S : Set (Fin (s - 1) → Fin r)) :
    Submodule K (Word r s → K) where
  carrier := {f | ∀ w, w ∉ emb r s hs '' S → f w = 0}
  add_mem' := by
    intro f g hf hg w hw
    simp [hf w hw, hg w hw]
  zero_mem' := by intro w _; rfl
  smul_mem' := by
    intro c f hf w hw
    simp [hf w hw]

theorem mem_coordSub (K : Type) [Field K] (r s : ℕ) (hs : 3 ≤ s)
    (S : Set (Fin (s - 1) → Fin r)) (f : Word r s → K) :
    f ∈ coordSub K r s hs S ↔ ∀ w, w ∉ emb r s hs '' S → f w = 0 := Iff.rfl

theorem left_zero (K : Type) [Field K] (r s : ℕ) (hs : 3 ≤ s)
    (S : Set (Fin (s - 1) → Fin r)) (f : Word r s → K) (hf : f ∈ coordSub K r s hs S)
    (a : Fin r) : leftShift a f = 0 := by
  rw [mem_coordSub] at hf
  funext w
  simp only [Pi.zero_apply]
  unfold leftShift
  split_ifs with h1 h2
  · apply hf
    rintro ⟨x, _, hx⟩
    have := congrArg (fun w : Word r s => w.1.val) hx
    dsimp only [emb] at this
    have := (Finset.mem_Ico.mp w.1.property).2
    omega
  · rfl
  · rfl

theorem right_zero (K : Type) [Field K] (r s : ℕ) (hs : 3 ≤ s)
    (S : Set (Fin (s - 1) → Fin r)) (f : Word r s → K) (hf : f ∈ coordSub K r s hs S)
    (a : Fin r) : rightShift a f = 0 := by
  rw [mem_coordSub] at hf
  funext w
  simp only [Pi.zero_apply]
  unfold rightShift
  split_ifs with h1 h2
  · apply hf
    rintro ⟨x, _, hx⟩
    have := congrArg (fun w : Word r s => w.1.val) hx
    dsimp only [emb] at this
    have := (Finset.mem_Ico.mp w.1.property).2
    omega
  · rfl
  · rfl

def toIdeal (K : Type) [Field K] (r s : ℕ) (hs : 3 ≤ s) (S : Set (Fin (s - 1) → Fin r)) :
    Ideals K r s :=
  ⟨coordSub K r s hs S, fun a f hf => by
    rw [left_zero K r s hs S f hf a, right_zero K r s hs S f hf a]
    exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩

theorem toIdeal_inj (K : Type) [Field K] (r s : ℕ) (hs : 3 ≤ s) :
    Function.Injective (toIdeal K r s hs) := by
  intro S T h
  have h' : coordSub K r s hs S = coordSub K r s hs T := congrArg Subtype.val h
  have key : ∀ S T : Set (Fin (s - 1) → Fin r),
      coordSub K r s hs S = coordSub K r s hs T → S ⊆ T := by
    intro S T h x hx
    have hmem : Pi.single (emb r s hs x) (1 : K) ∈ coordSub K r s hs S := by
      rw [mem_coordSub]
      intro w hw
      apply Pi.single_eq_of_ne
      rintro rfl
      exact hw ⟨x, hx, rfl⟩
    rw [h, mem_coordSub] at hmem
    by_contra hxT
    have := hmem (emb r s hs x) (by
      rintro ⟨y, hy, hyx⟩
      exact hxT (emb_inj r s hs hyx ▸ hy))
    simp at this
  exact Set.Subset.antisymm (key S T h') (key T S h'.symm)

end OMA.P_mo_272376

theorem OMA.solution : type_of% @OMA.S_mo_272376.main := by
  intro K _ _ r s hs
  classical
  have : Finite (Submodule K (Word r s → K)) :=
    Finite.of_injective (fun p : Submodule K (Word r s → K) => (p : Set (Word r s → K)))
      SetLike.coe_injective
  have : Finite (Ideals K r s) := by unfold Ideals; infer_instance
  constructor
  · calc 2 ^ (r ^ (s - 1)) = Nat.card (Set (Fin (s - 1) → Fin r)) := by simp
      _ ≤ Nat.card (Ideals K r s) :=
        Nat.card_le_card_of_injective _ (OMA.P_mo_272376.toIdeal_inj K r s hs)
  · calc Nat.card (Ideals K r s) ≤ Nat.card (Submodule K (Word r s → K)) := by
          unfold Ideals; exact Nat.card_le_card_of_injective _ Subtype.val_injective
      _ ≤ Nat.card K ^ (Nat.card (Word r s) ^ 2) := OMA.P_mo_272376.card_submodule_le _
      _ = _ := by rw [OMA.P_mo_272376.card_word]
