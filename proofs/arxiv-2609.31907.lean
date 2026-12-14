import OMAStatements.S_arxiv_2609_31907
import Mathlib

namespace OMA.S_arxiv_2609_31907

private lemma conj_cycle {G : Type} [Group G] (a b c : G)
    (hbc : b * c = a ^ 2) (hca : c * a = b ^ 2) (hab : a * b = c ^ 2) :
    a * (a * c * b) * a⁻¹ = b * a * c ∧
    a * (b * a * c) * a⁻¹ = c * b * a ∧
    a * (c * b * a) * a⁻¹ = a * c * b := by
  have h1 : a * (a * c * b) = (b * a * c) * a := by
    calc
      a * (a * c * b) = a ^ 2 * c * b := by simp only [sq, mul_assoc]
      _ = (b * c) * c * b := by rw [← hbc]
      _ = b * c ^ 2 * b := by simp only [sq, mul_assoc]
      _ = b * (a * b) * b := by rw [← hab]
      _ = b * a * b ^ 2 := by simp only [sq, mul_assoc]
      _ = b * a * (c * a) := by rw [← hca]
      _ = (b * a * c) * a := by group
  have h2 : a * (b * a * c) = (c * b * a) * a := by
    calc
      a * (b * a * c) = (a * b) * a * c := by group
      _ = c ^ 2 * a * c := by rw [hab]
      _ = c * (c * a) * c := by simp only [sq, mul_assoc]
      _ = c * b ^ 2 * c := by rw [hca]
      _ = c * b * (b * c) := by simp only [sq, mul_assoc]
      _ = c * b * a ^ 2 := by rw [hbc]
      _ = (c * b * a) * a := by simp only [sq, mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, mul_inv_cancel_right]
  · rw [h2, mul_inv_cancel_right]
  · group

private lemma comm_of_mem_left {G : Type} [Group G] (a b c : G)
    (hbc : b * c = a ^ 2) (hca : c * a = b ^ 2) (hab : a * b = c ^ 2)
    (hgen : Subgroup.closure ({a, b, c} : Set G) = ⊤)
    (haH : a ∈ Subgroup.closure ({a * c * b, b * a * c, c * b * a} : Set G)) :
    ∀ x y : G, x * y = y * x := by
  have ha := conj_cycle a b c hbc hca hab
  have hb := conj_cycle b c a hca hab hbc
  have hc := conj_cycle c a b hab hbc hca
  have hconj_ab : ∀ h ∈ Subgroup.closure ({a * c * b, b * a * c, c * b * a} : Set G),
      a * h * a⁻¹ = b * h * b⁻¹ := by
    intro h hh
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hh
    · rintro g (rfl | rfl | rfl)
      · rw [ha.1, hb.2.2]
      · rw [ha.2.1, hb.1]
      · rw [ha.2.2, hb.2.1]
    · group
    · intro x y _ _ hx hy
      calc
        a * (x * y) * a⁻¹ = (a * x * a⁻¹) * (a * y * a⁻¹) := by group
        _ = (b * x * b⁻¹) * (b * y * b⁻¹) := by rw [hx, hy]
        _ = b * (x * y) * b⁻¹ := by group
    · intro x _ hx
      calc
        a * x⁻¹ * a⁻¹ = (a * x * a⁻¹)⁻¹ := by group
        _ = (b * x * b⁻¹)⁻¹ := by rw [hx]
        _ = b * x⁻¹ * b⁻¹ := by group
  have hconj_ac : ∀ h ∈ Subgroup.closure ({a * c * b, b * a * c, c * b * a} : Set G),
      a * h * a⁻¹ = c * h * c⁻¹ := by
    intro h hh
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hh
    · rintro g (rfl | rfl | rfl)
      · rw [ha.1, hc.2.1]
      · rw [ha.2.1, hc.2.2]
      · rw [ha.2.2, hc.1]
    · group
    · intro x y _ _ hx hy
      calc
        a * (x * y) * a⁻¹ = (a * x * a⁻¹) * (a * y * a⁻¹) := by group
        _ = (c * x * c⁻¹) * (c * y * c⁻¹) := by rw [hx, hy]
        _ = c * (x * y) * c⁻¹ := by group
    · intro x _ hx
      calc
        a * x⁻¹ * a⁻¹ = (a * x * a⁻¹)⁻¹ := by group
        _ = (c * x * c⁻¹)⁻¹ := by rw [hx]
        _ = c * x⁻¹ * c⁻¹ := by group
  have hcomm_ab : a * b = b * a := by
    have h := hconj_ab a haH
    have h1 : a = b * a * b⁻¹ := by simpa using h
    calc a * b = b * a * b⁻¹ * b := by rw [← h1]
      _ = b * a := by group
  have hcomm_ac : a * c = c * a := by
    have h := hconj_ac a haH
    have h1 : a = c * a * c⁻¹ := by simpa using h
    calc a * c = c * a * c⁻¹ * c := by rw [← h1]
      _ = c * a := by group
  have hcomm_bc : b * c = c * b := by
    have h1 : c * b * c = b * c * c := by
      calc
        c * b * c = c * (b * c) := by group
        _ = c * a ^ 2 := by rw [hbc]
        _ = c * a * a := by simp only [sq, mul_assoc]
        _ = a * c * a := by rw [hcomm_ac]
        _ = a * (c * a) := by group
        _ = a * (a * c) := by rw [hcomm_ac]
        _ = a ^ 2 * c := by simp only [sq, mul_assoc]
        _ = b * c * c := by rw [← hbc]
    exact (mul_right_cancel h1).symm
  have hcomm_gen : ∀ g ∈ ({a, b, c} : Set G), ∀ y : G, g * y = y * g := by
    intro g hg y
    have hy : y ∈ Subgroup.closure ({a, b, c} : Set G) := by rw [hgen]; trivial
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hy
    · rintro z (rfl | rfl | rfl)
      · rcases hg with rfl | rfl | rfl
        · rfl
        · exact hcomm_ab.symm
        · exact hcomm_ac.symm
      · rcases hg with rfl | rfl | rfl
        · exact hcomm_ab
        · rfl
        · exact hcomm_bc.symm
      · rcases hg with rfl | rfl | rfl
        · exact hcomm_ac
        · exact hcomm_bc
        · rfl
    · group
    · intro u v _ _ hu hv
      calc g * (u * v) = (g * u) * v := by group
        _ = (u * g) * v := by rw [hu]
        _ = u * (g * v) := by group
        _ = u * (v * g) := by rw [hv]
        _ = u * v * g := by group
    · intro u _ hu
      have h1 : u * (g * u⁻¹) = g := by
        calc u * (g * u⁻¹) = (u * g) * u⁻¹ := by group
          _ = (g * u) * u⁻¹ := by rw [← hu]
          _ = g := by group
      calc g * u⁻¹ = u⁻¹ * (u * (g * u⁻¹)) := by group
        _ = u⁻¹ * g := by rw [h1]
  intro x y
  have hx : x ∈ Subgroup.closure ({a, b, c} : Set G) := by rw [hgen]; trivial
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
  · intro g hg; exact hcomm_gen g hg y
  · group
  · intro u v _ _ hu hv
    calc u * v * y = u * (v * y) := by group
      _ = u * (y * v) := by rw [hv]
      _ = (u * y) * v := by group
      _ = (y * u) * v := by rw [hu]
      _ = y * (u * v) := by group
  · intro u _ hu
    have h1 : u * (y * u⁻¹) = y := by
      calc u * (y * u⁻¹) = (u * y) * u⁻¹ := by group
        _ = (y * u) * u⁻¹ := by rw [hu]
        _ = y := by group
    calc u⁻¹ * y = u⁻¹ * (u * (y * u⁻¹)) := by rw [h1]
      _ = y * u⁻¹ := by group

private theorem w_main : ∀ (G : Type) [Group G] (a b c : G),
    b * c = a ^ 2 → c * a = b ^ 2 → a * b = c ^ 2 →
    Subgroup.closure ({a, b, c} : Set G) = ⊤ →
    (a ∈ Subgroup.closure ({a * c * b, b * a * c, c * b * a} : Set G) ∨
      b ∈ Subgroup.closure ({a * c * b, b * a * c, c * b * a} : Set G) ∨
      c ∈ Subgroup.closure ({a * c * b, b * a * c, c * b * a} : Set G)) →
    ∀ x y : G, x * y = y * x := by
  intro G _ a b c hbc hca hab hgen hmem
  rcases hmem with ha | hb | hc
  · exact comm_of_mem_left a b c hbc hca hab hgen ha
  · have hgen' : Subgroup.closure ({b, c, a} : Set G) = ⊤ := by
      convert hgen using 2; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hb' : b ∈ Subgroup.closure ({b * a * c, c * b * a, a * c * b} : Set G) := by
      convert hb using 2; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    exact comm_of_mem_left b c a hca hab hbc hgen' hb'
  · have hgen' : Subgroup.closure ({c, a, b} : Set G) = ⊤ := by
      convert hgen using 2; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hc' : c ∈ Subgroup.closure ({c * b * a, a * c * b, b * a * c} : Set G) := by
      convert hc using 2; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    exact comm_of_mem_left c a b hab hbc hca hgen' hc'

end OMA.S_arxiv_2609_31907

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31907.main := OMA.S_arxiv_2609_31907.w_main
