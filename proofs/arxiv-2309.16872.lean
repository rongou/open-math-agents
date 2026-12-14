import OMAStatements.S_arxiv_2309_16872
import Mathlib

open CategoryTheory CategoryTheory.Limits Polynomial Matrix MvPolynomial
open scoped BigOperators TensorProduct
open OMA.S_arxiv_2309_16872

lemma proj_inner_eq {n : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (a b : EuclideanSpace ℝ (Fin n)) (hb : b ∈ W) :
    inner ℝ (W.starProjection a) b = inner ℝ a b := by
  have h := Submodule.starProjection_inner_eq_zero (K := W) a b hb
  rw [inner_sub_left] at h
  linarith

private lemma faceAt {n : ℕ} (W : Submodule ℝ (Space n)) (K : Set (Space n))
    (u x : Space n) (hu : u ∈ W) (hx : x ∈ K) :
    W.starProjection x ∈ exposedFace (W.starProjection '' K) u ↔ x ∈ exposedFace K u := by
  constructor
  · intro h
    refine ⟨hx, ?_⟩
    intro y hy
    simpa only [proj_inner_eq W _ u hu] using h.2 _ ⟨y, hy, rfl⟩
  · intro h
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    simpa only [proj_inner_eq W _ u hu] using h.2 y hy

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_16872.main := by
  intro n K _ _ _ W u hu _
  ext v
  constructor
  · rintro ⟨hv, h⟩
    refine ⟨hv, ?_⟩
    intro x hx
    exact (faceAt W K v x hv hx.1).mp (h ((faceAt W K u x hu hx.1).mpr hx))
  · rintro ⟨hv, h⟩
    refine ⟨hv, ?_⟩
    intro p hp
    obtain ⟨x, hx, rfl⟩ := hp.1
    exact (faceAt W K v x hv hx).mpr (h ((faceAt W K u x hu hx).mp hp))
