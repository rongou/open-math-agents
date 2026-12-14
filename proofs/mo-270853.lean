import OMAStatements.S_mo_270853

open OMA.S_mo_270853

namespace OMA.P_mo_270853

theorem key {m n : ℕ} (v b : Fin m → ℂ) (hmn : m < n) (s : Finset ℂ)
    (hs : ∀ z, z ∈ s ↔ ∃ i, v i = z) (hc : ∀ i j, v i = v j → b i = b j) (i : Fin m) :
    ∑ j : Fin (n + 1), v i ^ j.val *
      (Lagrange.interpolate s id (nodeValue v b)).coeff j.val = b i := by
  set P := Lagrange.interpolate s id (nodeValue v b) with hP
  have hcard : s.card ≤ m := by
    have : s = Finset.univ.image v := by
      ext z
      simp [hs]
    rw [this]
    exact (Finset.card_image_le).trans (by simp)
  have hdeg : P.natDegree < n + 1 := by
    by_cases h0 : P = 0
    · rw [h0]; simp
    · rw [Polynomial.natDegree_lt_iff_degree_lt h0]
      have h1 := Lagrange.degree_interpolate_lt (s := s) (v := id) (r := nodeValue v b)
        (Set.injOn_id _)
      refine lt_of_lt_of_le h1 ?_
      exact_mod_cast (by omega : s.card ≤ n + 1)
  have heval : P.eval (v i) = b i := by
    have h2 := Lagrange.eval_interpolate_at_node (s := s) (v := id) (r := nodeValue v b)
      (Set.injOn_id _) ((hs (v i)).2 ⟨i, rfl⟩)
    simp only [id] at h2
    rw [← hP] at h2
    rw [h2]
    unfold nodeValue
    split
    · next h => exact hc _ _ h.choose_spec
    · next h => exact absurd ⟨i, rfl⟩ h
  rw [← heval, Polynomial.eval_eq_sum_range' hdeg]
  rw [Fin.sum_univ_eq_sum_range (fun j => v i ^ j * P.coeff j) (n + 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end OMA.P_mo_270853

theorem OMA.solution : type_of% @OMA.S_mo_270853.main := by
  intro m n a b hmn _ v
  have hk := fun s hs hc i => OMA.P_mo_270853.key v b hmn s hs hc i
  constructor
  · rintro ⟨x, hx⟩
    have hc : ∀ i j, v i = v j → b i = b j := by
      intro i j hij
      rw [← hx i, ← hx j, hij]
    exact ⟨hc, fun s hs i => hk s hs hc i⟩
  · rintro ⟨hc, h⟩
    have hs : ∀ z, z ∈ Finset.univ.image v ↔ ∃ i, v i = z := by
      intro z; simp
    exact ⟨fun j => (Lagrange.interpolate (Finset.univ.image v) id (nodeValue v b)).coeff j.val,
      fun i => h _ hs i⟩
