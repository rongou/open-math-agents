import OMAStatements.S_arxiv_2506_21383

open OMA.S_arxiv_2506_21383
open Finset

def b4 : Multiset (Fin 4 → ZMod 2) := {![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]}
def c7 : Multiset (Fin 4 → ZMod 2) :=
  {![1, 0, 0, 0], ![1, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1], ![1, 1, 1, 0], ![1, 1, 0, 1], ![1, 0, 1, 1]}

lemma b4_free : ∀ T ∈ Multiset.powerset b4, T ≠ 0 → T.sum ≠ 0 := by decide +kernel
lemma c7_free : ∀ T ∈ Multiset.powerset c7, T ≠ 0 → Multiset.card T ≤ 3 → T.sum ≠ 0 := by decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2506_21383.main) := by
  intro h
  have hdav : DavenportEq (Fin 4 → ZMod 2) 5 := ⟨by decide, fun S hS => by
      obtain ⟨l, rfl⟩ := Quotient.exists_rep S
      have hni : ¬ LinearIndependent (ZMod 2) l.get := fun hli => by
        have := hli.fintype_card_le_finrank
        simp only [Fintype.card_fin, Module.finrank_fin_fun, show l.length = 5 from hS] at this; omega
      obtain ⟨g, hg, i0, hi0⟩ := Fintype.not_linearIndependent_iff.mp hni
      refine ⟨(univ.filter fun i => g i ≠ 0).val.map l.get, ?_, fun h0 => ?_, ?_⟩
      · rw [show (Quotient.mk _ l : Multiset _) = univ.val.map l.get by rw [Fin.univ_val_map, List.ofFn_get]; rfl]
        exact Multiset.map_le_map (val_le_iff.mpr (subset_univ _))
      · rw [Multiset.map_eq_zero, val_eq_zero] at h0
        exact notMem_empty i0 (h0 ▸ mem_filter.mpr ⟨mem_univ _, hi0⟩)
      · rw [sum_map_val, sum_filter]
        refine (sum_congr rfl fun i _ => ?_).trans hg
        rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (g i) with h | h <;> simp [h],
    b4, by decide, fun T hT => b4_free T (Multiset.mem_powerset.mpr hT)⟩
  have hD : (1 + ∑ _ : Fin 4, ((2 : ℕ) - 1)) = 5 := by decide
  have hm := h 4 (fun _ => 2) (by decide) (fun _ => le_rfl) (fun _ _ _ => dvd_rfl) (hD ▸ hdav)
  rw [hD] at hm
  obtain ⟨T, hT, hT0, hTc, hTs⟩ := hm.1.2.2 2 (by decide) c7 (by decide)
  exact c7_free T (Multiset.mem_powerset.mpr hT) hT0 hTc hTs

