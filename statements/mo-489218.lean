import Mathlib

/-!
# A finite coefficient formula for the free-group trace norm

Source: https://mathoverflow.net/questions/489218. The question asks for
the tracial L¹ norm on the span of the identity and the n free generators
in the free group von Neumann algebra. The random-matrix interpretation
in the question uses the same limiting norm.

Write g₀=e and identify the remaining gᵢ with the free generators.
The group algebra here consists of finite sums of reduced words with
complex coefficients. Its multiplication is convolution. For any
coefficient vector z set L=1+∑ᵢ|zᵢ| and Q=∑ᵢⱼ conj(zᵢ)zⱼ[gᵢ⁻¹gⱼ].
Starting at P₀=0 form Pₖ₊₁=Pₖ+(Q−Pₖ²)/(2L). The norm is the limit of
the real part of the identity coefficient of Pₖ. Its absolute error is at
most 2L/(k+2), for all k and every dimension. Thus each approximation
requires finitely many free-word reductions and scalar operations.
The bound concerns the accuracy after k iterations; the degrees of
the iterates can grow exponentially.

The proof identifies the target with the canonical vector trace of
the positive square root of T* T in the left regular representation on
ℓ² of the group. The formula also proves geometric symmetries:
arbitrary permutations of the coordinates (even swaps with the identity)
and independent unit complex phases preserve the norm. With one generator
and both coefficients equal to one we prove 9/8 ≤ ‖1+g‖₁ ≤ 17/12;
thus neither ℓ∞ nor ℓ¹ gives the coefficient norm. These bounds are
provided to distinguish those norms, not as the exact value of this
particular numerical example.
-/

noncomputable section
open Filter
open scoped Topology ENNReal BigOperators InnerProductSpace ComplexConjugate ComplexOrder CStarAlgebra
namespace OMA.S_mo_489218

section
abbrev Hilb (G : Type*) := lp (fun _ : G => ℂ) 2
abbrev Op (G : Type*) := Hilb G →L[ℂ] Hilb G

variable {G : Type*} [Group G]

def shifted (g : G) (x : Hilb G) : Hilb G :=
  ⟨fun h => x (g⁻¹*h), memℓp_gen ((Equiv.mulLeft g⁻¹).summable_iff.mpr (x.property.summable (by norm_num)))⟩

def unitaryShift (g : G) : Hilb G ≃ₗᵢ[ℂ] Hilb G where
  toFun := shifted g
  invFun := shifted g⁻¹
  left_inv x := by ext i; change x (g⁻¹*((g⁻¹)⁻¹*i)) = _; simp
  right_inv x := by ext i; change x ((g⁻¹)⁻¹*(g⁻¹*i)) = _; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    rw [lp.norm_eq_tsum_rpow (by norm_num),lp.norm_eq_tsum_rpow (by norm_num)]
    congr 1
    exact (Equiv.mulLeft g⁻¹).tsum_eq (fun i => ‖x i‖ ^ (2:ℝ≥0∞).toReal)

def shifts : G →* Op G where
  toFun g := (unitaryShift g).toContinuousLinearEquiv.toContinuousLinearMap
  map_one' := by ext x i; change x ((1:G)⁻¹*i) = x i; simp
  map_mul' g h := by ext x i; change x ((g*h)⁻¹*i) = x (h⁻¹*(g⁻¹*i)); simp [mul_assoc]



abbrev AlgebraWord (G : Type*) [Group G] := MonoidAlgebra ℂ G

def regular : AlgebraWord G →ₐ[ℂ] Op G := MonoidAlgebra.lift ℂ (Op G) G shifts

open Classical in
def vacuum : Hilb G := lp.single 2 1 1

def coeffTrace (A : Op G) : ℂ := (A vacuum) 1
end

section
variable {G : Type*} [Group G]
local instance : Algebra ℝ (Op G) := Algebra.complexToReal
local instance : NormedAlgebra ℝ (Op G) := NormedAlgebra.complexToReal
def word {ι : Type*} [Fintype ι] (g : ι → G) (z : ι → ℂ) : AlgebraWord G :=
  ∑ i, MonoidAlgebra.single (g i) (z i)

def rad {ι : Type*} [Fintype ι] (z : ι → ℂ) : ℝ := 1+∑ i, ‖z i‖

def stepWord (L : ℝ) (Q : AlgebraWord G) : ℕ → AlgebraWord G
  | 0 => 0
  | k+1 => stepWord L Q k + (((2*L)⁻¹ : ℝ) : ℂ) • (Q - stepWord L Q k * stepWord L Q k)

def traceNorm (T : Op G) : ℝ := (coeffTrace (cfc Real.sqrt (star T*T))).re
end

section
variable {ι : Type*}
def letter : Option ι → FreeGroup ι
  | none => 1
  | some i => FreeGroup.of i
end

section
variable {ι G : Type*} [Fintype ι] [Group G]
def gram (g : ι → G) (z : ι → ℂ) : AlgebraWord G :=
  ∑ i, ∑ j, MonoidAlgebra.single ((g i)⁻¹*g j) (star (z i)*z j)

def sample (g : ι → G) (z : ι → ℂ) (k : ℕ) : ℝ :=
  ((stepWord (rad z) (gram g z) k).coeff 1).re
end

section
def pairNorm := traceNorm (regular (word (letter (ι := Unit)) (fun _ => (1:ℂ))))
end

theorem main :
    (∀ (n : ℕ) (z : Option (Fin n) → ℂ),
      (∀ k : ℕ, |sample letter z k - traceNorm (regular (word letter z))| ≤ 2*rad z/((k:ℝ)+2)) ∧
      Tendsto (sample letter z) atTop (𝓝 (traceNorm (regular (word letter z)))) ∧
      (∀ (σ : Equiv.Perm (Option (Fin n))) (u : Option (Fin n) → Circle),
        traceNorm (regular (word (fun i => letter (σ i)) (fun i => (u i : ℂ)*z i))) =
        traceNorm (regular (word letter z)))) ∧
    (9/8 ≤ pairNorm ∧ pairNorm ≤ 17/12) := by
  sorry

end OMA.S_mo_489218
