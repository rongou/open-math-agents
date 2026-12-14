import OMAStatements.S_mo_67078
import Mathlib
open OMA.S_mo_67078
private def a : AddSubgroup ℂ where
  carrier := {z | (∃ m : ℤ, z.re = m) ∧ ∃ n : ℤ, z.im = n}
  zero_mem' := by exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  add_mem' := by
    rintro x y ⟨⟨m,p⟩,⟨n,r⟩⟩ ⟨⟨j,q⟩,⟨k,s⟩⟩
    exact ⟨⟨m+j, by simp [p,q]⟩, ⟨n+k, by simp [r,s]⟩⟩
  neg_mem' := by
    rintro x ⟨⟨m,p⟩,⟨n,r⟩⟩
    exact ⟨⟨-m, by simp [p]⟩, ⟨-n, by simp [r]⟩⟩
private theorem b (j m : ℤ) (h : -(1:ℝ) < (j:ℝ)-m ∧ (j:ℝ)-m < 1) : j=m := by
  have a : -1 < j-m := by exact_mod_cast h.1
  have b : j-m < 1 := by exact_mod_cast h.2
  omega
private theorem c : DiscreteTopology a := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  rw [Metric.isOpen_iff]
  intro w hw
  change w = x at hw
  subst w
  refine ⟨1, zero_lt_one, ?_⟩
  intro y hy
  change dist (y:ℂ) (x:ℂ) < 1 at hy
  rw [dist_eq_norm] at hy
  obtain ⟨⟨m,p⟩,⟨n,q⟩⟩ := x.property
  obtain ⟨⟨j,r⟩,⟨k,s⟩⟩ := y.property
  have t := lt_of_le_of_lt (Complex.abs_re_le_norm ((y:ℂ)-x)) hy
  have u := lt_of_le_of_lt (Complex.abs_im_le_norm ((y:ℂ)-x)) hy
  simp only [Complex.sub_re, Complex.sub_im, p, q, r, s, abs_lt] at t u
  apply Subtype.ext
  exact Complex.ext (by rw [r, p, b j m t]) (by rw [s, q, b k n u])
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_67078.main) := by
  intro h
  obtain ⟨p,v,-⟩ := h a c 1 (by
    rintro z ⟨k,rfl⟩
    exact ⟨⟨k,by simp⟩,⟨0,by simp⟩⟩) (by
    intro t ht
    obtain ⟨⟨k,w⟩,-⟩ := ht
    refine ⟨k, ?_⟩
    simp at w
    simp [w])
  have x : Complex.I ∈ a := ⟨⟨0,by simp⟩,⟨1,by simp⟩⟩
  have y := v Complex.I (by unfold OMA.S_mo_67078.translate; rw [one_mul, (QuotientAddGroup.eq_zero_iff _).2 x, zero_add])
  obtain ⟨k,w⟩ := y
  simpa using congrArg Complex.im w
