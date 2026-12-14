import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H2_R1_H1_R1
open Polynomial MeasureTheory Filter Set Finset Metric
open scoped ENNReal NNReal Topology BigOperators
noncomputable section
def H1 : Prop :=
let D := fun (m : ℕ) (G : ℂ[X]) (k : ℕ) (ψ : ℝ) => (2:ℝ≥0∞)⁻¹ * (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      (m:ℝ≥0∞) -
        (({x : ℝ | (Complex.exp (-(((ψ-(k:ℝ)*θ:ℝ):ℂ)*Complex.I)) *
          G.eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im = 0}.encard : ℝ≥0∞)))
  ∀ n : ℕ, 256 ≤ n → ∀ F : ℂ[X], F.Monic → F.natDegree=n →
    (1 / 2 : ℝ) * (∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
        (({x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))) ≤ (4:ℝ)/5 → D n F 0 0 ≤ ENNReal.ofReal ((4:ℝ)/5)

def H2 : Prop :=
let D := fun (m : ℕ) (G : ℂ[X]) (k : ℕ) (ψ : ℝ) => (2:ℝ≥0∞)⁻¹ * (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      (m:ℝ≥0∞) -
        (({x : ℝ | (Complex.exp (-(((ψ-(k:ℝ)*θ:ℝ):ℂ)*Complex.I)) *
          G.eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im = 0}.encard : ℝ≥0∞)))
  ∀ n k : ℕ, 0 < k → k+2 ≤ n → ∀ F : ℂ[X], F.Monic → F.natDegree=n →
    D (n-k) (C (n.descFactorial k : ℂ)⁻¹ * derivative^[k] F) k 0 ≤ D n F 0 0

def H3 : Prop :=
let E := fun (m : ℕ) (ξ : Fin m → ℂ) => (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
    ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖));
  let D := fun (m : ℕ) (G : ℂ[X]) (k : ℕ) (ψ : ℝ) => (2:ℝ≥0∞)⁻¹ * (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      (m:ℝ≥0∞) -
        (({x : ℝ | (Complex.exp (-(((ψ-(k:ℝ)*θ:ℝ):ℂ)*Complex.I)) *
          G.eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im = 0}.encard : ℝ≥0∞)));
    ∀ (m k : ℕ) (a b : ℝ), 0 < a → 0 ≤ b →
      (∀ q : ℂ[X], q.Monic → q.natDegree=m → q.coeff (m-1)=0 →
        ∀ η : Fin m → ℂ, (List.ofFn η : Multiset ℂ)=q.roots → (∀ i, ‖η i‖ ≤ 1) →
        ∀ ψ : ℝ, ENNReal.ofReal a * E m η ≤ D m q k ψ + ENNReal.ofReal b) →
      ∀ G : ℂ[X], G.Monic → G.natDegree=m → G.coeff (m-1)=0 →
      ∀ ξ : Fin G.natDegree → ℂ, (List.ofFn ξ : Multiset ℂ)=G.roots →
      ∀ R : ℝ, 0 ≤ R → (∀ i, ‖ξ i‖ ≤ R) → ∀ ψ : ℝ,
        ENNReal.ofReal a * E G.natDegree ξ ≤ D m G k ψ + ENNReal.ofReal (R*b)

def H4 : Prop :=
let E := fun (m : ℕ) (ξ : Fin m → ℂ) => (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
    ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖))
  let D := fun (m : ℕ) (G : ℂ[X]) (k : ℕ) (ψ : ℝ) => (2:ℝ≥0∞)⁻¹ * (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      (m:ℝ≥0∞) -
        (({x : ℝ | (Complex.exp (-(((ψ-(k:ℝ)*θ:ℝ):ℂ)*Complex.I)) *
          G.eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im = 0}.encard : ℝ≥0∞)))
  ∀ m k : ℕ, 2 ≤ m → 2 ≤ k → 256 ≤ m+k → 4*(m+k) ≤ k^2 →
    ∀ q : ℂ[X], q.Monic → q.natDegree=m → q.coeff (m-1)=0 →
      ∀ ξ : Fin m → ℂ, (List.ofFn ξ : Multiset ℂ)=q.roots → (∀ i, ‖ξ i‖≤1) →
      ∀ ψ : ℝ, E m ξ ≤ D m q k ψ + ENNReal.ofReal (423/1000:ℝ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H2_R1.H1 := by
  intro hsrc hrolle hscale hunit n k hn hk hkn hks F hF hd hc hdef ξ hξ R hR hbound
  let E := fun (m : ℕ) (ξ : Fin m → ℂ) => (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
    ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖))
  let D := fun (m : ℕ) (G : ℂ[X]) (k : ℕ) (ψ : ℝ) => (2:ℝ≥0∞)⁻¹ * (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      (m:ℝ≥0∞) -
        (({x : ℝ | (Complex.exp (-(((ψ-(k:ℝ)*θ:ℝ):ℂ)*Complex.I)) *
          G.eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im = 0}.encard : ℝ≥0∞)))
  let G := C (n.descFactorial k : ℂ)⁻¹ * derivative^[k] F
  have hk' : k < F.natDegree := by omega
  have hdf : (F.natDegree.descFactorial k : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk'.le).ne'
  have htop : (derivative^[k] F).coeff (F.natDegree-k) = (F.natDegree.descFactorial k : ℂ) := by
    rw [coeff_iterate_derivative, Nat.sub_add_cancel hk'.le, hF.coeff_natDegree,nsmul_eq_mul,mul_one]
  have hd' : G.natDegree = n-k := by
    dsimp only [G]
    rw [← hd, natDegree_C_mul (inv_ne_zero hdf)]
    apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_iterate_derivative F k)
    rwa [htop]
  have hG : G.Monic := by
    change G.leadingCoeff = 1
    rw [←coeff_natDegree,hd']
    rw [hd] at htop hdf
    simp only [G,coeff_C_mul,htop,inv_mul_cancel₀ hdf]
  have hcen : G.coeff (n-k-1)=0 := by
    simp only [G,coeff_C_mul,coeff_iterate_derivative]
    rw [show n-k-1+k = n-1 by omega,hc,smul_zero,mul_zero]
  have hNK : n-k+k=n := by omega
  have hU : ∀ q : ℂ[X], q.Monic → q.natDegree=n-k → q.coeff (n-k-1)=0 →
      ∀ η : Fin (n-k) → ℂ, (List.ofFn η : Multiset ℂ)=q.roots → (∀ i, ‖η i‖≤1) →
        ∀ ψ : ℝ, ENNReal.ofReal (1:ℝ)*E (n-k) η ≤ D (n-k) q k ψ+ENNReal.ofReal (423/1000:ℝ) := by
    intro q hq hdq hcq η hη hηunit ψ
    simpa only [ENNReal.ofReal_one,one_mul] using
      hunit (n-k) k (by omega) hk (by omega) (by rw [hNK]; exact hks) q hq hdq hcq η hη hηunit ψ
  have hsc := hscale (n-k) k 1 (423/1000) (by norm_num) (by norm_num) hU G hG hd' hcen
  have hh : E (n-k) ξ ≤ D (n-k) G k 0 + ENNReal.ofReal (R*(423/1000)) := by
    rw [hd'] at hsc
    simpa only [ENNReal.ofReal_one,one_mul] using hsc ξ hξ R hR hbound 0
  have h := hh.trans (add_le_add ((hrolle n k (by omega) hkn F hF hd).trans (hsrc n hn F hF hd hdef)) le_rfl)
  rw [←ENNReal.ofReal_add (by norm_num : (0:ℝ)≤4/5) (by positivity)] at h
  refine ⟨h.trans_lt ENNReal.ofReal_lt_top,?_⟩
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (by positivity)] at ht
  simpa only [mul_comm R] using ht
end
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H2_R1_H1_R1
