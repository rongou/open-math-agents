import OMAStatements.S_arxiv_2412_16150

/-!
# Reduction of arxiv-2412.16150 (lamination depth is a quasi-isometry invariant)

The target says that quasi-isometric free-by-cyclic mapping tori have the same possible chain
lengths of attracting laminations. Since quasi-isometry is symmetric, the equivalence follows
from one direction:

* H1 (the geometric content): if the mapping torus of φ is quasi-isometric to that of ψ, every
  chain length realised for φ is realised for ψ.
* H2 (symmetry of the quasi-isometry relation as defined here, with a coarse inverse): if the
  mapping torus of φ is quasi-isometric to that of ψ then that of ψ is quasi-isometric to that
  of φ.

The main theorem applies H1 to (φ, ψ) and, via H2, to (ψ, φ).
-/

namespace OMA.R_arxiv_2412_16150_R1

open OMA.S_arxiv_2412_16150

/-- Lamination chain lengths transfer forward along a quasi-isometry of mapping tori. -/
def H1 : Prop :=
  ∀ (r s : ℕ), 2 ≤ r → 2 ≤ s → ∀ (φ : MulAut (Fiber r)) (ψ : MulAut (Fiber s)),
    MappingToriQuasiIsometric φ ψ → ∀ k : ℕ, HasLaminationChain φ k → HasLaminationChain ψ k

/-- Quasi-isometry of mapping tori is symmetric. -/
def H2 : Prop :=
  ∀ (r s : ℕ), 2 ≤ r → 2 ≤ s → ∀ (φ : MulAut (Fiber r)) (ψ : MulAut (Fiber s)),
    MappingToriQuasiIsometric φ ψ → MappingToriQuasiIsometric ψ φ

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2412_16150.main := by
  intro h1 h2 r s hr hs φ ψ hq k
  exact ⟨h1 r s hr hs φ ψ hq k, h1 s r hs hr ψ φ (h2 r s hr hs φ ψ hq) k⟩

end OMA.R_arxiv_2412_16150_R1
