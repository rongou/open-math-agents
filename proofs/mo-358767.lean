import OMAStatements.S_mo_358767
import Mathlib

open OMA.S_mo_358767
open scoped BigOperators

namespace OMA.P_mo_358767
variable {r : ℕ} (C : Fin r → Fin r → ℤ)
abbrev Vec (r : ℕ) := Fin r → ℤ
def bil (x y : Vec r) : ℤ := ∑ i, ∑ j, x i * C i j * y j

lemma bil_swap (h : IsSymmetric C) (x y : Vec r) : bil C x y = bil C y x := by
  unfold bil
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [h j i]
  ring

lemma bil_sub_l (x y z : Vec r) :
    bil C (fun i => x i - y i) z = bil C x z - bil C y z := by
  simp_rw [bil, sub_mul, Finset.sum_sub_distrib]

lemma bil_sub_r (x y z : Vec r) :
    bil C x (fun i => y i - z i) = bil C x y - bil C x z := by
  simp_rw [bil, mul_sub, Finset.sum_sub_distrib]

lemma bil_perm (σ : Equiv.Perm (Fin r)) (hp : PreservesCartan C σ) (x y : Vec r) :
    bil C (fun i => x (σ i)) (fun i => y (σ i)) = bil C x y := by
  unfold bil
  unfold PreservesCartan at hp
  calc
    _ = ∑ i, ∑ j, x (σ i) * C (σ i) (σ j) * y (σ j) := by
      simp_rw [hp]
    _ = ∑ i, ∑ j, x (σ i) * C (σ i) j * y j := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Equiv.sum_comp σ (fun j => x (σ i) * C (σ i) j * y j)
    _ = _ := Equiv.sum_comp σ (fun i => ∑ j, x i * C i j * y j)

lemma preserve_inv (σ : Equiv.Perm (Fin r)) (hp : PreservesCartan C σ) :
    PreservesCartan C σ⁻¹ := by
  intro i j
  simpa using (hp (σ.symm i) (σ.symm j)).symm

lemma bim_bil (d : Vec r) (σ : Equiv.Perm (Fin r)) :
    bimodDim C d σ = bil C (fun i => d (σ.symm i)) d := by
  unfold bimodDim bil
  simpa only [Equiv.symm_apply_apply] using
    (Equiv.sum_comp σ (fun i => ∑ j, d (σ.symm i) * C i j * d j))

lemma defect (d : Vec r) (σ : Equiv.Perm (Fin r)) (hs : IsSymmetric C)
    (hp : PreservesCartan C σ) :
    2 * (algDim C d - bimodDim C d σ) = quadForm C (fun i => d (σ.symm i) - d i) := by
  change 2 * (bil C d d - bimodDim C d σ) = bil C _ _
  rw [bim_bil, bil_sub_l, bil_sub_r, bil_sub_r]
  have hh := bil_perm C σ⁻¹ (preserve_inv C σ hp) d d
  change bil C (fun i => d (σ.symm i)) (fun i => d (σ.symm i)) = bil C d d at hh
  rw [hh, bil_swap C hs d (fun i => d (σ.symm i))]
  ring

lemma bound (d : Vec r) (σ : Equiv.Perm (Fin r)) (hs : IsSymmetric C)
    (hp : PreservesCartan C σ) (hps : IsPosSemidef C) :
    bimodDim C d σ ≤ algDim C d := by
  have hh := defect C d σ hs hp
  have hn := hps (fun i => d (σ.symm i) - d i)
  omega

lemma gram {s : ℕ} (D : Fin s → Fin r → ℤ) (v : Vec r) :
    quadForm (cartanOfDecomp D) v = ∑ a, (∑ i, D a i * v i)^2 := by
  unfold quadForm cartanOfDecomp
  calc
    _ = ∑ i, ∑ j, ∑ a, (D a i * v i) * (D a j * v j) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro a ha
      ring
    _ = ∑ i, ∑ a, ∑ j, (D a i * v i) * (D a j * v j) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ = ∑ a, ∑ i, ∑ j, (D a i * v i) * (D a j * v j) := by rw [Finset.sum_comm]
    _ = _ := by simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]

def cTwo (i j : Fin 2) : ℤ := if i = j then 0 else 1
def dTwo (i : Fin 2) : ℤ := if i = 0 then 2 else 1
def cThree (i j : Fin 3) : ℤ := if i = j then 2 else if i = j + 1 then 3 else 0
def dThree (i : Fin 3) : ℤ := if i = 0 then 10 else 1

lemma threePD : IsPosDef cThree := by
  intro v hv
  have hf : 2 * quadForm cThree v =
      (v 0)^2 + (v 1)^2 + (v 2)^2 + 3 * (v 0 + v 1 + v 2)^2 := by
    simp [quadForm, Fin.sum_univ_three, cThree]
    ring
  by_contra! h
  have hz0 : (v 0)^2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 0 + v 1 + v 2)]
  have hz1 : (v 1)^2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 0 + v 1 + v 2)]
  have hz2 : (v 2)^2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 0 + v 1 + v 2)]
  apply hv
  have h0 := sq_eq_zero_iff.mp hz0
  have h1 := sq_eq_zero_iff.mp hz1
  have h2 := sq_eq_zero_iff.mp hz2
  funext i
  fin_cases i <;> assumption
end OMA.P_mo_358767

open OMA.P_mo_358767

theorem OMA.solution : type_of% @OMA.S_mo_358767.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r C d σ hs hp
    refine ⟨defect C d σ hs hp, ?_, ?_, ?_⟩
    · rw [bim_bil, bim_bil]
      change bil C (fun i => d (σ i)) d = bil C (fun i => d (σ.symm i)) d
      rw [bil_swap C hs (fun i => d (σ i)) d]
      simpa only [Equiv.symm_apply_apply] using
        (bil_perm C σ hp (fun i => d (σ.symm i)) d)
    · intro hps m
      apply bound C d _ hs _ hps
      refine zpow_induction_left (P := PreservesCartan C) (g := σ) (fun i j => rfl) ?_ ?_ m
      · intro a ha i j
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hp, ha]
      · intro a ha i j
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, preserve_inv C σ hp, ha]
    · intro hpd
      constructor
      · intro heq
        have hh := defect C d σ hs hp
        have hz : (fun i => d (σ.symm i) - d i) = 0 := by
          by_contra hn
          have := hpd _ hn
          omega
        intro i
        have := congrFun hz (σ i)
        simp at this
        omega
      · intro hh
        rw [bim_bil]
        change bil C (fun i => d (σ.symm i)) d = bil C d d
        have heq : (fun i => d (σ.symm i)) = d := by
          funext i
          simpa using (hh (σ.symm i)).symm
        rw [heq]
  · intro s r D d σ
    have hs : IsSymmetric (cartanOfDecomp D) := by
      intro i j
      simp_rw [cartanOfDecomp, mul_comm]
    have hn : IsPosSemidef (cartanOfDecomp D) := by
      intro v
      rw [gram]
      exact Finset.sum_nonneg (fun a _ => sq_nonneg _)
    refine ⟨hs, hn, ?_, fun hp => bound _ d σ hs hp hn⟩
    intro hker v hv
    rw [gram]
    apply (Finset.sum_pos_iff_of_nonneg (fun a _ => sq_nonneg (∑ i, D a i * v i))).2
    by_contra! h
    apply hv
    apply hker
    intro a
    exact sq_eq_zero_iff.mp (le_antisymm (h a (Finset.mem_univ a)) (sq_nonneg _))
  · refine ⟨cTwo, dTwo, finRotate 2, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first | (unfold IsSymmetric PreservesCartan; decide) | (unfold IsSymmetric; decide) | (unfold PreservesCartan; decide) | decide
  · refine ⟨cThree, dThree, finRotate 3, ?_, ?_, threePD, ?_, ?_⟩
    all_goals first | (unfold PreservesCartan; decide) | decide
