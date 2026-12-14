import OMAStatements.S_mo_466864
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_466864.main := by
  intro G _ _ p hp hdvd
  haveI : Fact p.Prime := ⟨hp⟩
  classical
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hdvd
  have hinj : Set.InjOn (fun i : ℕ => (g, g ^ i)) (Finset.range p : Set ℕ) := by
    intro i hi j hj hij
    have h2 : g ^ i = g ^ j := (Prod.mk.inj hij).2
    have hi' : i ∈ Set.Iio (orderOf g) := by rw [hg]; simpa using hi
    have hj' : j ∈ Set.Iio (orderOf g) := by rw [hg]; simpa using hj
    exact pow_injOn_Iio_orderOf hi' hj' h2
  refine ⟨(Finset.range p).image (fun i : ℕ => (g, g ^ i)), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Commute.self_pow g i
  · intro x hx y hy k h1 h2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    simp only at h1 h2
    have h3 : g ^ i = g ^ j := by
      rw [← h2, ← conj_pow, h1]
    rw [h3]
