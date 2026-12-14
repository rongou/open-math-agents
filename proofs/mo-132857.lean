import OMAStatements.S_mo_132857
import Mathlib.Algebra.BigOperators.Fin

open OMA.S_mo_132857

namespace OMA.P_mo_132857

lemma rev_add {d : ℕ} (i : Fin (d + 1)) : (i.rev : ℕ) + (i : ℕ) = d := by
  simp only [Fin.val_rev]
  omega

lemma diag_entry {d : ℕ} (i j : Fin (d + 1)) :
    (diagCorr d).coeff i j = if j = i.rev then 1 else 0 := by
  have h : (i : ℕ) + (j : ℕ) = d ↔ j = i.rev := by
    rw [Fin.ext_iff]
    have := rev_add i
    omega
  simp only [diagCorr, h]

def entry {n m : ℕ} (a : Fin n) (b : Fin m) (i : Fin n) (j : Fin m) : ℤ :=
  if i = a ∧ j = b then 1 else 0

def elementary {d e : ℕ} {s : ℤ} (a : Fin (d + 1)) (b : Fin (e + 1))
    (h : (a : ℤ) + (b : ℤ) = (d : ℤ) + s) : Corr d e s where
  coeff := entry a b
  support i j hij := by
    by_cases hi : i = a <;> by_cases hj : j = b <;> simp_all [entry]

lemma compose_entry {n m p : ℕ} (a : Fin n) (b c : Fin m) (e : Fin p)
    (i : Fin n) (j : Fin p) :
    ∑ k : Fin m, entry a b i k * entry c e k.rev j =
      if b.rev = c then entry a e i j else 0 := by
  rw [Finset.sum_eq_single b]
  · by_cases hi : i = a <;> by_cases hj : j = e <;> by_cases hbc : b.rev = c <;>
      simp [entry, hi, hj, hbc]
  · intro k _ hk
    simp [entry, hk]
  · simp

lemma point_entry (m : ℤ) : (pointMotive m).proj.coeff = entry (0 : Fin 1) (0 : Fin 1) := by
  funext i j
  change (diagCorr 0).coeff i j = entry 0 0 i j
  rw [Subsingleton.elim (α := Fin 1) i 0, Subsingleton.elim (α := Fin 1) j 0]
  rfl

lemma rev_zero_one : (0 : Fin 1).rev = 0 := Subsingleton.elim _ _

lemma motive_iso (d : ℕ) (r : Fin (d + 1)) :
    Nonempty (MotiveIso (summandMotive d r) (pointMotive (-((d : ℤ) - (r : ℤ))))) := by
  let M := summandMotive d r
  let N := pointMotive (-((d : ℤ) - (r : ℤ)))
  let f : Corr M.dim N.dim (N.twist - M.twist) := elementary r (0 : Fin 1) (by
    change (r : ℤ) + 0 = (d : ℤ) + (-((d : ℤ) - (r : ℤ)) - 0)
    omega)
  let g : Corr N.dim M.dim (M.twist - N.twist) := elementary (0 : Fin 1) r.rev (by
    change (0 : ℤ) + (r.rev : ℤ) = 0 + (0 - -((d : ℤ) - (r : ℤ)))
    have := rev_add r
    omega)
  refine ⟨⟨⟨f, ?_, ?_⟩, ⟨g, ?_, ?_⟩, ?_, ?_⟩⟩ <;> funext i j
  · change Fin (d + 1) at i
    change Fin (1) at j
    change ∑ k : Fin 1, entry r 0 i k * N.proj.coeff k.rev j = entry r 0 i j
    rw [show N.proj.coeff = entry (0 : Fin 1) 0 from point_entry _]
    change ∑ k : Fin 1, entry r 0 i k * entry (0 : Fin 1) (0 : Fin 1) k.rev j = entry r 0 i j
    simp only [compose_entry, rev_zero_one, eq_self, ↓reduceIte]
  · change Fin (d + 1) at i
    change Fin (1) at j
    change ∑ k : Fin (d + 1), entry r r.rev i k * entry r 0 k.rev j = entry r 0 i j
    simp only [compose_entry, Fin.rev_rev, eq_self, ↓reduceIte]
  · change Fin (1) at i
    change Fin (d + 1) at j
    change ∑ k : Fin (d + 1), entry 0 r.rev i k * entry r r.rev k.rev j = entry 0 r.rev i j
    simp only [compose_entry, Fin.rev_rev, eq_self, ↓reduceIte]
  · change Fin (1) at i
    change Fin (d + 1) at j
    change ∑ k : Fin 1, N.proj.coeff i k * entry 0 r.rev k.rev j = entry 0 r.rev i j
    rw [show N.proj.coeff = entry (0 : Fin 1) 0 from point_entry _]
    change ∑ k : Fin 1, entry (0 : Fin 1) (0 : Fin 1) i k * entry 0 r.rev k.rev j = entry 0 r.rev i j
    simp only [compose_entry, rev_zero_one, eq_self, ↓reduceIte]
  · change Fin (1) at i
    change Fin (1) at j
    change ∑ k : Fin (d + 1), entry 0 r.rev i k * entry r 0 k.rev j = N.proj.coeff i j
    rw [show N.proj.coeff = entry (0 : Fin 1) 0 from point_entry _]
    change ∑ k : Fin (d + 1), entry 0 r.rev i k * entry r 0 k.rev j = entry (0 : Fin 1) (0 : Fin 1) i j
    simp only [compose_entry, Fin.rev_rev, eq_self, ↓reduceIte]
  · change Fin (d + 1) at i
    change Fin (d + 1) at j
    change ∑ k : Fin 1, entry r 0 i k * entry 0 r.rev k.rev j = entry r r.rev i j
    simp only [compose_entry, rev_zero_one, eq_self, ↓reduceIte]

end OMA.P_mo_132857

open OMA.P_mo_132857

theorem OMA.solution : type_of% @OMA.S_mo_132857.main := by
  have orthogonal (d : ℕ) (r s : Fin (d + 1)) (h : r ≠ s) :
      (corrComp (projCorr d r) (projCorr d s)).coeff = (zeroCorr d d 0).coeff := by
    funext i j
    change ∑ k : Fin (d + 1), entry s s.rev i k * entry r r.rev k.rev j = 0
    simp [compose_entry, Ne.symm h]
  have diagonal (d : ℕ) (i j : Fin (d + 1)) :
      ∑ r : Fin (d + 1), (projCorr d r).coeff i j = (diagCorr d).coeff i j := by
    rw [Finset.sum_eq_single i, diag_entry]
    · simp [projCorr]
    · intro r _ hr
      simp [projCorr, Ne.symm hr]
    · simp
  refine ⟨?_, ?_, orthogonal, diagonal, ?_, motive_iso, ?_⟩
  · intro d₁ d₂ d₃ d₄ s₁ s₂ s₃ γ β α i m
    simp only [corrComp, Finset.mul_sum, Finset.sum_mul]
    simp_rw [mul_assoc]
    exact Finset.sum_comm
  · intro d₁ d₂ s α i l
    simp only [corrComp, diag_entry]
    constructor
    · rw [Finset.sum_eq_single l]
      · simp
      · intro j _ hj
        have h : l ≠ j.rev.rev := by simpa using Ne.symm hj
        simp [h, Ne.symm hj]
      · simp
    · rw [Finset.sum_eq_single i.rev]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
  · decide
  · intro K_var K_mot _ _ cl hiso hdecomp hzero hadd χ L P hp hP
    rw [hp, map_add, map_one, hdecomp 1, Fin.sum_univ_two,
      hiso (motive_iso 1 0), hiso (motive_iso 1 1)] at hP
    change 1 + χ L = cl (pointMotive (-1)) + cl (pointMotive 0) at hP
    rw [hzero, add_comm (cl (pointMotive (-1))) 1] at hP
    have hL := add_left_cancel hP
    have powers (d : ℕ) : χ L ^ d = cl (pointMotive (-(d : ℤ))) := by
      induction d with
      | zero => simpa using hzero.symm
      | succ d ih =>
        rw [pow_succ, ih, hL, show -(↑(d + 1) : ℤ) = -(d : ℤ) + (-1) by omega, hadd]
    refine ⟨hL, fun d => ⟨by rw [map_pow, powers], ?_⟩, ?_⟩
    · rw [hdecomp]
      apply Fintype.sum_equiv Fin.revPerm
      intro r
      rw [hiso (motive_iso d r), powers]
      have hr := rev_add r
      have he : (d : ℤ) - (r : ℤ) = (r.rev : ℤ) := by omega
      rw [he]
      rfl
    · rw [hL, ← hadd]
      exact hzero
