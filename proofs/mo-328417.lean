import OMAStatements.S_mo_328417
import Mathlib

open OMA.S_mo_328417

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328417.main) := by
  intro h
  let I : Finset ℤ := Finset.Icc 0 8
  let J : Finset ℤ := {0,2,4,6,8,10,12}
  let T : Finset ℤ := {0,4,8}
  have hc : ∀ i ∈ I, (J ∩ Finset.Icc i (i+3)).card = 2 := by decide
  obtain ⟨S, hS, hcon⟩ := h 12 3 (1/2) I J T (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by intro i hi; rw [hc i hi]; norm_num) (by decide) (by decide) (by decide) 1 (by decide) (by decide)
  have hd : overlap J 1 = ∅ := by decide
  have he : overlap S 1 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx₁,hx₂⟩ := Finset.mem_inter.mp hx
    obtain ⟨y,hy,hxy⟩ := Finset.mem_image.mp hx₂
    have hxJ : x ∈ overlap J 1 := Finset.mem_inter.mpr ⟨hS hx₁, Finset.mem_image.mpr ⟨y,hS hy,hxy⟩⟩
    simpa [hd] using hxJ
  rw [he] at hcon
  rcases hcon with hbad | hbad
  · have hz : (0 : ℤ) ∈ J ∩ blocks T (3-1) := by decide
    exact Finset.notMem_empty 0 (hbad hz)
  · have hcard : I.card = 9 := by decide
    rw [hcard] at hbad
    norm_num at hbad
