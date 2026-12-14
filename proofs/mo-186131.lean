import OMAStatements.S_mo_186131
import Mathlib

namespace OMA.S_mo_186131

theorem perm_exists (n : Nat) (p : Fin n → Bool) (k : Nat) (hk : k ≤ n)
    (hc : (Finset.univ.filter (fun v => p v = true)).card = k) :
    ∃ π : Equiv.Perm (Fin n), ∀ v, p v = true ↔ (π v).val < k := by
  classical
  have h1 : Fintype.card {v // p v = true} = Fintype.card {i : Fin n // i.val < k} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, hc]
    have := @Fin.card_filter_val_lt n k
    rw [this]; omega
  let e := Fintype.equivOfCardEq h1
  refine ⟨e.extendSubtype, fun v => ⟨fun h => Equiv.extendSubtype_mem e v h, fun h => ?_⟩⟩
  by_contra h'
  exact Equiv.extendSubtype_not_mem e v h' h

noncomputable def mateOf (n : Nat) (G H : Graph n) (f : Fin n → Nat)
    (π : Fin n → Equiv.Perm (Fin n)) : Vertex n → Vertex n
  | (u, v, false) => if G u v = true then (if H u v = true then (u, π u v, true) else (v, u, false))
      else (u, v, false)
  | (u, i, true) => if i.val < f u then (u, (π u).symm i, false) else (u, i, true)

end OMA.S_mo_186131

open OMA.S_mo_186131 in
theorem OMA.solution : type_of% @OMA.S_mo_186131.main := by
  intro n G f hG
  constructor
  · rintro ⟨H, ⟨hHs, hHl⟩, hHG, hdeg⟩
    have hf : ∀ u, f u ≤ n := by
      intro u
      rw [← hdeg u]
      exact (Finset.card_filter_le _ _).trans (by simp)
    refine ⟨hf, ?_⟩
    have hπ : ∀ u, ∃ π : Equiv.Perm (Fin n), ∀ v, H u v = true ↔ (π v).val < f u :=
      fun u => perm_exists n (H u) (f u) (hf u) (hdeg u)
    choose π hπ using hπ
    refine ⟨mateOf n G H f π, ?_, ?_⟩
    · rintro ⟨u, v, b⟩
      cases b
      · by_cases hg : G u v = true
        · by_cases hh : H u v = true
          · have := (hπ u v).1 hh
            simp [mateOf, hg, hh, this]
          · have hg' : G v u = true := by rw [hG.1]; exact hg
            have hh' : ¬ H v u = true := by rw [hHs]; exact hh
            simp [mateOf, hg, hh, hg', hh']
        · simp [mateOf, hg]
      · by_cases hi : v.val < f u
        · have hh : H u ((π u).symm v) = true := (hπ u _).2 (by simpa using hi)
          have hg := hHG _ _ hh
          simp [mateOf, hi, hh, hg]
        · simp [mateOf, hi]
    · rintro ⟨u, v, b⟩
      cases b
      · by_cases hg : G u v = true
        · by_cases hh : H u v = true
          · have := (hπ u v).1 hh
            simp [mateOf, hg, hh, this, active, gadgetAdj]
          · have hg' : G v u = true := by rw [hG.1]; exact hg
            simp [mateOf, hg, hh, hg', active, gadgetAdj]
        · simp [mateOf, hg, active]
      · by_cases hi : v.val < f u
        · have hh : H u ((π u).symm v) = true := (hπ u _).2 (by simpa using hi)
          have hg := hHG _ _ hh
          simp [mateOf, hi, hg, active, gadgetAdj]
        · simp [mateOf, hi, active]
  · rintro ⟨hf, mate, hinv, hadj⟩
    have hinc : ∀ u v, G u v = true → mate (u, v, false) = (v, u, false) ∨
        ∃ i : Fin n, i.val < f u ∧ mate (u, v, false) = (u, i, true) := by
      intro u v hg
      have h := hadj (u, v, false)
      rcases hm : mate (u, v, false) with ⟨w, z, c⟩
      rw [hm] at h
      cases c <;> simp [gadgetAdj, active, hg] at h
      · obtain ⟨_, rfl, rfl⟩ := h
        exact Or.inl rfl
      · obtain ⟨h1, rfl⟩ := h
        exact Or.inr ⟨z, h1, rfl⟩
    have hslot : ∀ u (i : Fin n), i.val < f u → ∃ z, G u z = true ∧ mate (u, i, true) = (u, z, false) := by
      intro u i hi
      have h := hadj (u, i, true)
      rcases hm : mate (u, i, true) with ⟨w, z, c⟩
      rw [hm] at h
      cases c <;> simp [gadgetAdj, active, hi] at h
      · obtain ⟨h1, rfl⟩ := h
        exact ⟨z, h1, rfl⟩
    have hsym : ∀ u v, (G u v && (mate (u, v, false)).2.2) = true →
        (G v u && (mate (v, u, false)).2.2) = true := by
      intro u v h
      simp only [Bool.and_eq_true] at h ⊢
      obtain ⟨hg, hs⟩ := h
      have hg' : G v u = true := by rw [hG.1]; exact hg
      refine ⟨hg', ?_⟩
      rcases hinc v u hg' with h2 | ⟨i, _, h2⟩
      · have := hinv (v, u, false)
        rw [h2] at this
        rw [this] at hs
        simp at hs
      · rw [h2]
    refine ⟨fun u v => G u v && (mate (u, v, false)).2.2, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro u v
      apply Bool.eq_iff_iff.mpr
      exact ⟨hsym u v, hsym v u⟩
    · intro u; simp [hG.2 u]
    · intro u v h
      simp only [Bool.and_eq_true] at h
      exact h.1
    · intro u
      rw [← Finset.card_range (f u)]
      refine Finset.card_bij (fun v _ => (mate (u, v, false)).2.1.val) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hv
        rcases hinc u v hv.1 with h2 | ⟨i, hi, h2⟩
        · have := hv.2; rw [h2] at this; simp at this
        · rw [h2]; simpa using hi
      · intro v1 hv1 v2 hv2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hv1 hv2
        rcases hinc u v1 hv1.1 with h2 | ⟨i1, _, h2⟩
        · have := hv1.2; rw [h2] at this; simp at this
        rcases hinc u v2 hv2.1 with h3 | ⟨i2, _, h3⟩
        · have := hv2.2; rw [h3] at this; simp at this
        rw [h2, h3] at heq
        have hi : i1 = i2 := Fin.ext heq
        have e1 := hinv (u, v1, false)
        have e2 := hinv (u, v2, false)
        rw [h2, hi, ← h3, e2] at e1
        simp only [Prod.mk.injEq] at e1
        exact e1.2.1.symm
      · intro b hb
        rw [Finset.mem_range] at hb
        have hbn : b < n := lt_of_lt_of_le hb (hf u)
        obtain ⟨z, hz, hm⟩ := hslot u ⟨b, hbn⟩ hb
        have e1 := hinv (u, ⟨b, hbn⟩, true)
        rw [hm] at e1
        refine ⟨z, ?_, ?_⟩
        · simp [hz, e1]
        · simp [e1]
