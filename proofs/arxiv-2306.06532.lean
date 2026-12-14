-- Credit: @zhibuzhibu
import OMAStatements.S_arxiv_2306_06532

open OMA.S_arxiv_2306_06532

namespace OMA.Work

theorem multiplexField_add {M N : Type} [Fintype M] [Fintype N]
    (A : Matrix N N ℝ) (C : Matrix M M ℝ) (ωA ωC : ℝ)
    (θ : N → ℝ) (φ : M → ℝ) (l : M) (i : N) :
    multiplexField A C (ωA + ωC)
        (fun p : M × N => θ p.2 + φ p.1) (l, i) =
      kuramotoField A ωA θ i + kuramotoField C ωC φ l := by
  classical
  have hintra (j : N) :
      (θ j + φ l) - (θ i + φ l) = θ j - θ i := by
    ring
  have hinter (k : M) :
      (θ i + φ k) - (θ i + φ l) = φ k - φ l := by
    ring
  dsimp only [multiplexField, kuramotoField]
  simp_rw [hintra, hinter]
  ring

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_06532.main := by
  classical
  intro M N _ _ A C ωA ωC θ φ hθ hφ
  intro t li
  rcases li with ⟨l, i⟩
  change HasDerivAt
    (fun s : ℝ => θ s i + φ s l)
    (multiplexField A C (ωA + ωC)
      (fun p : M × N => θ t p.2 + φ t p.1) (l, i)) t
  rw [OMA.Work.multiplexField_add A C ωA ωC (θ t) (φ t) l i]
  exact (hθ t i).add (hφ t l)
