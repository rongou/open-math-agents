import Mathlib

/-!
# Zero locus of the eigenflag section

Linus Setiabrata, *Hikita surjectivity for 𝒩 /// T*, Lemma 4.3, zero-locus assertion.
https://arxiv.org/abs/2410.16217

On the regular semisimple orbit, the flag through position s is spanned by the
first s eigenvectors. The section component indexed by s,t restricts the t-th
coordinate of the product of the earlier linear factors to this flag. Its
simultaneous vanishing means that the selected eigenvectors vanish in the selected
coordinates, which is the defining condition of Z_{S,T}.
-/

namespace OMA.S_arxiv_2410_16217

abbrev Space (n : ℕ) := Fin n → ℂ

noncomputable def flagEndomorphism {n : ℕ} (x : Module.End ℂ (Space n))
    (eig : Fin n → ℂ) (s : Fin n) : Module.End ℂ (Space n) :=
  ((List.finRange n).filter (fun i => i < s)).foldr
    (fun i M => (x - eig i • LinearMap.id).comp M) LinearMap.id

noncomputable def eigenflag {n : ℕ} (v : Module.Basis (Fin n) ℂ (Space n)) (s : Fin n) :
    Submodule ℂ (Space n) :=
  Submodule.span ℂ (v '' {j | j ≤ s})

theorem main : ∀ (n : ℕ) (x : Module.End ℂ (Space n)) (eig : Fin n → ℂ)
    (v : Module.Basis (Fin n) ℂ (Space n)),
    Function.Injective eig → (∀ j, x (v j) = eig j • v j) →
    ∀ S T : Finset (Fin n),
      (∀ s ∈ S, ∀ t ∈ T, ∀ z ∈ eigenflag v s, flagEndomorphism x eig s z t = 0) ↔
      (∀ s ∈ S, ∀ t ∈ T, v s t = 0) := by
  sorry

end OMA.S_arxiv_2410_16217
