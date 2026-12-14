import Mathlib

namespace OMA.S_mo_422052

/-- The inhomogeneous bar coboundary `d_n : C^n(G, M) → C^{n+1}(G, M)` for a group `G`
acting trivially on an abelian group `M`. -/
def barDiff {G M : Type} [Group G] [AddCommGroup M] (n : ℕ)
    (c : (Fin n → G) → M) (g : Fin (n + 1) → G) : M :=
  c (Fin.tail g) +
    (∑ i : Fin n, ((-1 : ℤ) ^ ((i : ℕ) + 1)) •
      c (fun j : Fin n =>
        if (j : ℕ) < (i : ℕ) then g j.castSucc
        else if (j : ℕ) = (i : ℕ) then g i.castSucc * g i.succ
        else g j.succ)) +
    ((-1 : ℤ) ^ (n + 1)) • c (Fin.init g)

/-- For a finite group `G` and any `ℤ[1/|G|]`-module `M` with trivial `G`-action,
all positive-degree group cohomology `H^{n+1}(G, M)` vanishes: every `(n+1)`-cocycle
is a coboundary. (This is the algebraic core of the collapse of the homotopy fixed
point spectral sequence `H^p(G, π_q X) ⇒ π_{q-p}(X^{hG})` for a `ℤ[1/|G|]`-local
spectrum `X` with trivial `G`-action on `π_* X`.) -/
theorem main :
    ∀ (G : Type) [Group G] [Fintype G]
      (M : Type) [AddCommGroup M] [Module (Localization.Away (Fintype.card G : ℤ)) M]
      (n : ℕ) (c : (Fin (n + 1) → G) → M),
      barDiff (n + 1) c = 0 →
      ∃ b : (Fin n → G) → M, barDiff n b = c := by
  sorry

end OMA.S_mo_422052
