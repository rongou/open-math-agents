import OMAStatements.S_mo_515072

/-!
Disproof of `OMA.S_mo_515072.main` via the Magma Rectangle Obstruction:
if left translation by `u` in a magma `(B, op)` has image `B \ {o}`, then `B` cannot be
isomorphic to a product of two nontrivial magmas `M₀ × M₁`.
-/

namespace OMA.Mo515072

open Filter OMA.S_mo_515072

private lemma not_prod_of_range_compl_singleton
    {B M₀ M₁ : Type*} [Mul M₀] [Mul M₁] [Nontrivial M₀] [Nontrivial M₁]
    (op : B → B → B) (u o : B)
    (e : B ≃ M₀ × M₁) (he : ∀ x y, e (op x y) = e x * e y)
    (hsurj : ∀ w, w ≠ o → ∃ v, op u v = w) (hne : ∀ z, op u z ≠ o) : False := by
  obtain ⟨x, hx⟩ := exists_ne (e o).1
  obtain ⟨y, hy⟩ := exists_ne (e o).2
  obtain ⟨v₀, hv₀⟩ := hsurj (e.symm (x, (e o).2)) fun h => hx (by rw [← h, e.apply_symm_apply])
  obtain ⟨v₁, hv₁⟩ := hsurj (e.symm ((e o).1, y)) fun h => hy (by rw [← h, e.apply_symm_apply])
  refine hne (e.symm ((e v₁).1, (e v₀).2)) (e.injective ?_)
  rw [he, e.apply_symm_apply]
  exact Prod.ext
    (by have := congrArg (fun t => (e t).1) hv₁; rwa [he, e.apply_symm_apply] at this)
    (by have := congrArg (fun t => (e t).2) hv₀; rwa [he, e.apply_symm_apply] at this)

end OMA.Mo515072

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_515072.main) := by
  rintro ⟨M₀, M₁, _, _, e, _, _, he⟩
  refine OMA.Mo515072.not_prod_of_range_compl_singleton
    OMA.S_mo_515072.usum (pure 1) (pure 0) e he (fun W hW => ?_) (fun Z h => ?_)
  · refine ⟨W.map Nat.pred, Ultrafilter.coe_inj.mp (Filter.ext' fun p => ?_)⟩
    change (∀ᶠ n in (pure 1 : Ultrafilter ℕ), ∀ᶠ m in W.map Nat.pred, p (n + m)) ↔ _
    simp only [Ultrafilter.coe_pure, Filter.eventually_pure, Ultrafilter.coe_map,
      Filter.eventually_map]
    refine Filter.eventually_congr ?_
    have h0 : ∀ᶠ m in W, m ≠ 0 := by
      by_contra h
      rw [← Ultrafilter.eventually_not] at h
      refine hW (Ultrafilter.coe_inj.mp (Ultrafilter.unique (pure 0) fun s hs => ?_))
      rw [Ultrafilter.coe_pure, Filter.mem_pure] at hs
      exact h.mono fun m hm => (not_not.mp hm).symm ▸ hs
    exact h0.mono fun m hm => by
      cases m with
      | zero => exact (hm rfl).elim
      | succ m => rw [Nat.pred_succ, Nat.add_comm 1 m]
  · have h0 : ∀ᶠ n in (pure 1 : Ultrafilter ℕ), ∀ᶠ m in Z, n + m = 0 := by
      change ∀ᶠ k in (OMA.S_mo_515072.usum (pure 1) Z : Filter ℕ), k = 0
      rw [h, Ultrafilter.coe_pure, Filter.eventually_pure]
    simp only [Ultrafilter.coe_pure, Filter.eventually_pure] at h0
    obtain ⟨m, hm⟩ := h0.exists
    rw [Nat.add_comm 1 m] at hm
    exact Nat.succ_ne_zero m hm
