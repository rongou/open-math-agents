import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Rat.Defs

/-!
# Spectral Sequence for Reduced Homology (MO 34023)

We formalize the negative answer to MO 34023 (whether one can replace homology by reduced
homology in the Serre spectral sequence `E^2_{p,q} = H_p(B; H_q(F)) ⟹ H_{p+q}(X)` to obtain
`Ẽ^2_{p,q} = H̃_p(B; H̃_q(F)) ⟹ H̃_{p+q}(X)`), together with the exact reduced Künneth /
Serre correction formula for trivial fibrations `B × F → B` over `ℚ`.

1. Concrete simplicial counterexample 1 (`B = ∂Δ² ≃ S¹`, `F = Δ⁰ = {*}`):
   the naive reduced `E²`-page `∑_{p+q=n} dim H̃_p(B) · dim H̃_q(F)` vanishes identically in
   every degree, while the total complex `T = B ⊗ F` has `dim H̃_1(T) = 1 ≠ 0`.
2. Concrete simplicial counterexample 2 (`B = ∂Δ² ≃ S¹`, `F = ∂Δ² ≃ S¹`, `X = T²`):
   in total degree `1`, `∑_{p+q=1} dim H̃_p(B) · dim H̃_q(F) = 0`, while `dim H̃_1(T) = 2`.
3. General Künneth and exact reduced-homology correction for arbitrary augmented finite
   chain complexes `C, D` over `ℚ`:
   - `betti T n = ∑ p ∈ range (n + 1), betti C p * betti D (n - p)`
   - `redBetti T n = redBetti C n + redBetti D n + ∑ p ∈ range (n + 1), redBetti C p * redBetti D (n - p)`
   - The naive reduced `E²`-page matches `redBetti T n` if and only if
     `redBetti C n = 0 ∧ redBetti D n = 0`.
   - When `betti C 0 = 1` and `betti D 0 = 1` (path-connected base and fiber), the true
     reduced Serre page is obtained by zeroing out only the `(0, 0)` entry of `E^2_{p,q}`.
-/

namespace OMA.S_mo_34023

structure AugChainComplex (idx : ℕ → Type) where
  d : ∀ n, (idx (n + 1) → ℚ) →ₗ[ℚ] (idx n → ℚ)
  d_comp_d : ∀ n, (d n).comp (d (n + 1)) = 0
  aug : (idx 0 → ℚ) →ₗ[ℚ] ℚ
  aug_comp_d : aug.comp (d 0) = 0
  aug_surj : Function.Surjective aug

def cycles {idx : ℕ → Type} (C : AugChainComplex idx) :
    (n : ℕ) → Submodule ℚ (idx n → ℚ)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (C.d n)

def boundaries {idx : ℕ → Type} (C : AugChainComplex idx) (n : ℕ) :
    Submodule ℚ (idx n → ℚ) :=
  LinearMap.range (C.d n)

noncomputable def betti {idx : ℕ → Type} (C : AugChainComplex idx) (n : ℕ) : ℕ :=
  Module.finrank ℚ (cycles C n) - Module.finrank ℚ (boundaries C n)

def redCycles {idx : ℕ → Type} (C : AugChainComplex idx) :
    (n : ℕ) → Submodule ℚ (idx n → ℚ)
  | 0 => LinearMap.ker C.aug
  | n + 1 => LinearMap.ker (C.d n)

noncomputable def redBetti {idx : ℕ → Type} (C : AugChainComplex idx) (n : ℕ) : ℕ :=
  Module.finrank ℚ (redCycles C n) - Module.finrank ℚ (boundaries C n)

abbrev pointDim : ℕ → ℕ
  | 0 => 1
  | _ + 1 => 0

def pointComplex : AugChainComplex (fun n => Fin (pointDim n)) where
  d := fun _ => 0
  d_comp_d := fun _ => by simp
  aug :=
    { toFun := fun f => f 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  aug_comp_d := by ext; simp
  aug_surj := fun q => ⟨fun _ => q, rfl⟩

abbrev circleDim : ℕ → ℕ
  | 0 => 3
  | 1 => 3
  | _ + 2 => 0

def circleDiff : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun := fun e v =>
    match v with
    | ⟨0, _⟩ => e 2 - e 0
    | ⟨1, _⟩ => e 0 - e 1
    | ⟨2, _⟩ => e 1 - e 2
  map_add' := fun x y => by
    ext v
    fin_cases v <;> simp <;> ring
  map_smul' := fun c x => by
    ext v
    fin_cases v <;> simp <;> ring

def circleComplex : AugChainComplex (fun n => Fin (circleDim n)) where
  d := fun n =>
    match n with
    | 0 => circleDiff
    | _ + 1 => 0
  d_comp_d := fun n => by cases n <;> ext <;> simp
  aug :=
    { toFun := fun v => v 0 + v 1 + v 2
      map_add' := fun x y => by simp; ring
      map_smul' := fun c x => by simp; ring }
  aug_comp_d := by
    ext e
    simp [circleDiff]
  aug_surj := fun q => ⟨fun v => if v = 0 then q else 0, by simp⟩

abbrev TensorIdx (dC dD : ℕ → ℕ) (n : ℕ) : Type :=
  Σ p : Fin (n + 1), Fin (dC p.val) × Fin (dD (n - p.val))

def tensorDiffMap {dC dD : ℕ → ℕ}
    (C : AugChainComplex (fun n => Fin (dC n)))
    (D : AugChainComplex (fun n => Fin (dD n))) (n : ℕ) :
    (TensorIdx dC dD (n + 1) → ℚ) →ₗ[ℚ] (TensorIdx dC dD n → ℚ) where
  toFun := fun x s =>
    match s with
    | ⟨⟨p, hp⟩, (i, j)⟩ =>
      (∑ a : Fin (dC (p + 1)),
        x ⟨⟨p + 1, by omega⟩, (a, j.cast (congrArg dD (by dsimp; omega)))⟩ *
          C.d p (Pi.single a 1) i) +
      ((-1 : ℚ) ^ p) *
        (∑ b : Fin (dD (n - p + 1)),
          x ⟨⟨p, by omega⟩, (i, b.cast (congrArg dD (by dsimp; omega)))⟩ *
            D.d (n - p) (Pi.single b 1) j)
  map_add' := fun x y => by
    ext ⟨⟨p, hp⟩, i, j⟩
    simp [add_mul, Finset.sum_add_distrib, mul_add]
    ring
  map_smul' := fun c x => by
    ext ⟨⟨p, hp⟩, i, j⟩
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl; intro a _; ring
    · apply Finset.sum_congr rfl; intro b _; ring

def tensorAugMap {dC dD : ℕ → ℕ}
    (C : AugChainComplex (fun n => Fin (dC n)))
    (D : AugChainComplex (fun n => Fin (dD n))) :
    (TensorIdx dC dD 0 → ℚ) →ₗ[ℚ] ℚ where
  toFun := fun x =>
    ∑ i : Fin (dC 0), ∑ j : Fin (dD 0),
      x ⟨⟨0, by omega⟩, (i, j)⟩ * (C.aug (Pi.single i 1) * D.aug (Pi.single j 1))
  map_add' := fun x y => by
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' := fun c x => by
    simp [mul_assoc, Finset.mul_sum]

noncomputable def naiveRedSerreDim {idxC idxD : ℕ → Type}
    (C : AugChainComplex idxC) (D : AugChainComplex idxD) (n : ℕ) : ℕ :=
  ∑ p ∈ Finset.range (n + 1), redBetti C p * redBetti D (n - p)

noncomputable def trueRedSerreDim {idxC idxD : ℕ → Type}
    (C : AugChainComplex idxC) (D : AugChainComplex idxD) (n : ℕ) : ℕ :=
  if n = 0 then 0 else ∑ p ∈ Finset.range (n + 1), betti C p * betti D (n - p)

theorem main :
    (∀ (dC dD : ℕ → ℕ)
      (C : AugChainComplex (fun n => Fin (dC n)))
      (D : AugChainComplex (fun n => Fin (dD n))),
      ∃ T : AugChainComplex (TensorIdx dC dD),
        (∀ n, T.d n = tensorDiffMap C D n) ∧
        T.aug = tensorAugMap C D ∧
        (∀ n, betti T n = ∑ p ∈ Finset.range (n + 1), betti C p * betti D (n - p)) ∧
        (∀ n, redBetti T n =
          redBetti C n + redBetti D n + naiveRedSerreDim C D n) ∧
        (∀ n, naiveRedSerreDim C D n = redBetti T n ↔
          redBetti C n = 0 ∧ redBetti D n = 0) ∧
        (betti C 0 = 1 → betti D 0 = 1 →
          ∀ n, redBetti T n = trueRedSerreDim C D n)) ∧
    (∃ T₁ : AugChainComplex (TensorIdx circleDim pointDim),
      (∀ n, T₁.d n = tensorDiffMap circleComplex pointComplex n) ∧
      T₁.aug = tensorAugMap circleComplex pointComplex ∧
      (∀ n, naiveRedSerreDim circleComplex pointComplex n = 0) ∧
      redBetti T₁ 1 = 1) ∧
    (∃ T₂ : AugChainComplex (TensorIdx circleDim circleDim),
      (∀ n, T₂.d n = tensorDiffMap circleComplex circleComplex n) ∧
      T₂.aug = tensorAugMap circleComplex circleComplex ∧
      naiveRedSerreDim circleComplex circleComplex 1 = 0 ∧
      redBetti T₂ 1 = 2) := by
  sorry

end OMA.S_mo_34023
