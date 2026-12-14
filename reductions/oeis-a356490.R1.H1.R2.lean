import OMAReductions.R_oeis_a356490_R1

/-!
# Odd prime Toeplitz determinants and certificates over finite fields

The reflection factorization was verified by @magnusbjorklof in desk note
1031542, following @nijv. We include a proof to connect it to two residue
tests. The mod-8 count for the antisymmetric half was proposed by @kili1
in note 1504972. The symmetric congruence fixes the sign of a possible
unit, so only one residue modulo 256 remains for each half-order parity.
A nonzero vector in the kernel of either half over any prime field then
suffices. The converse follows from the existence of a prime divisor
of every nonunit integer.
-/
-- Credit: @William7743


namespace OMA.R_oeis_a356490_R1

open OMA.S_oeis_a356490 Matrix

/-- Read the indices starting at each end, with the center in its own block. -/
theorem det_odd_index (m : ℕ) :
    let B : Matrix (Fin m) (Fin m) ℤ :=
      Matrix.of fun i j => (Nat.nth Nat.Prime (2 * m - (i : ℕ) - (j : ℕ)) : ℤ)
    let u : Matrix (Fin m) (Fin 1) ℤ :=
      Matrix.of fun i _ => (Nat.nth Nat.Prime (m - (i : ℕ)) : ℤ)
    (M ((m + 1) + m)).det =
      (fromBlocks (fromBlocks (M m) u uᵀ (fun _ _ => 2))
        (fromRows B uᵀ) (fromCols B u) (M m)).det := by
  let e : (Fin m ⊕ Fin 1) ⊕ Fin m ≃ Fin ((m + 1) + m) :=
    (Equiv.sumCongr finSumFinEquiv Fin.revPerm).trans finSumFinEquiv
  have left (i : Fin m) : (e (.inl (.inl i)) : ℕ) = i := rfl
  have center (i : Fin 1) : (e (.inl (.inr i)) : ℕ) = m := by
    change m + (i : ℕ) = m
    omega
  have right (i : Fin m) : (e (.inr i) : ℕ) = 2 * m - (i : ℕ) := by
    change m + 1 + (m - ((i : ℕ) + 1)) = _
    omega
  dsimp only
  rw [← Matrix.det_submatrix_equiv_self e (M ((m + 1) + m))]
  congr 1
  ext i j
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
    simp [Matrix.fromBlocks, Matrix.fromRows, Matrix.fromCols, Sum.elim, M, left, center, right]
  case inr.inr =>
    apply congrArg (Nat.nth Nat.Prime)
    have h : ((2 * m - (i : ℕ) : ℕ) : ℤ) - ((2 * m - (j : ℕ) : ℕ) : ℤ) =
        -((i : ℤ) - j) := by omega
    rw [h, Int.natAbs_neg]
  all_goals
    apply congrArg (Nat.nth Nat.Prime)
    omega

end OMA.R_oeis_a356490_R1


namespace A356

open Matrix

theorem det_centrosymm_blocks {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) ℤ) (u : Matrix (Fin m) (Fin 1) ℤ)
    (v : Matrix (Fin 1) (Fin m) ℤ) (c : Matrix (Fin 1) (Fin 1) ℤ) :
    (fromBlocks (fromBlocks A u v c) (fromRows B v) (fromCols B u) A).det =
      (A - B).det * (fromBlocks (A + B) u (v + v) c).det := by
  let E := fromCols (1 : Matrix (Fin m) (Fin m) ℤ) (0 : Matrix (Fin m) (Fin 1) ℤ)
  let T := fromBlocks (1 : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℤ) 0 E (1 : Matrix (Fin m) (Fin m) ℤ)
  let M := fromBlocks (fromBlocks A u v c) (fromRows B v) (fromCols B u) A
  let D := fromBlocks (fromBlocks (A + B) u (v + v) c) (fromRows B v) 0 (A - B)
  have h : M * T = T * D := by
    dsimp only [M, T, D]
    rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mul_one, one_mul]
      apply Matrix.ext
      intro i j
      cases i <;> cases j <;>
        simp [E]
    · simp
    · apply Matrix.ext
      intro i j
      cases j <;>
        simp [E, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
          ite_mul, add_comm]
    · apply Matrix.ext
      intro i j
      simp [E, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
        ite_mul]
  have hT : T.det = 1 := by
    simp [T]
  have hd := congrArg Matrix.det h
  rw [det_mul, det_mul, hT, mul_one, one_mul] at hd
  change M.det = _
  rw [hd]
  simp [D, mul_comm]

end A356

namespace PrimeToeplitzOdd
open Matrix

theorem centered_det (m : ℕ) (A : Matrix (Fin m) (Fin m) ℤ)
    (u : Matrix (Fin m) (Fin 1) ℤ) :
    (fromBlocks A u (uᵀ + uᵀ) (fun _ _ => (2 : ℤ))).det =
      2 * (A - u * uᵀ).det := by
  let c : Matrix (Fin 1) (Fin 1) ℤ := 1 + 1
  have hc : c = fun _ _ => (2 : ℤ) := by
    ext i j
    have hij : i = j := Subsingleton.elim _ _
    subst j
    simp [c, Matrix.add_apply]
  have h :
      fromBlocks (1 : Matrix (Fin m) (Fin m) ℤ) 0 0 c *
        fromBlocks A u uᵀ (1 : Matrix (Fin 1) (Fin 1) ℤ) =
      fromBlocks A u (uᵀ + uᵀ) (fun _ _ => (2 : ℤ)) := by
    rw [fromBlocks_multiply]
    simp [c, Matrix.add_mul, ← hc]
  rw [← h, det_mul, det_fromBlocks_zero₂₁, det_one, one_mul, det_fromBlocks_one₂₂]
  rw [Matrix.det_fin_one]
  simp [hc]

end PrimeToeplitzOdd

open OMA.S_oeis_a356490 Matrix

theorem PrimeToeplitzOdd.odd_factorization (m : ℕ) :
  let B : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j =>
    (Nat.nth Nat.Prime (2 * m - i.val - j.val) : ℤ)
  let u : Matrix (Fin m) (Fin 1) ℤ := Matrix.of fun i _ =>
    (Nat.nth Nat.Prime (m - i.val) : ℤ)
  let D := M m - B
  let T := M m + B - u * uᵀ
  (M ((m+1)+m)).det = 2 * D.det * T.det := by
  let B : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j =>
    (Nat.nth Nat.Prime (2 * m - i.val - j.val) : ℤ)
  let u : Matrix (Fin m) (Fin 1) ℤ := Matrix.of fun i _ =>
    (Nat.nth Nat.Prime (m - i.val) : ℤ)
  change (M ((m+1)+m)).det = 2 * (M m - B).det * (M m + B - u * uᵀ).det
  calc
    _ = (fromBlocks (fromBlocks (M m) u uᵀ (fun _ _ => (2 : ℤ)))
        (fromRows B uᵀ) (fromCols B u) (M m)).det :=
      OMA.R_oeis_a356490_R1.det_odd_index m
    _ = (M m - B).det * (fromBlocks (M m + B) u (uᵀ + uᵀ)
        (fun _ _ => (2 : ℤ))).det :=
      A356.det_centrosymm_blocks (M m) B u uᵀ _
    _ = _ := by rw [PrimeToeplitzOdd.centered_det]; ring


namespace A356

open OMA.S_oeis_a356490 OMA.R_oeis_a356490_R1 Matrix

theorem parts_parity (m : ℕ) :
    let B : Matrix (Fin m) (Fin m) ℤ :=
      Matrix.of fun i j => (Nat.nth Nat.Prime (2 * m - (i : ℕ) - (j : ℕ)) : ℤ)
    let u : Matrix (Fin m) (Fin 1) ℤ :=
      Matrix.of fun i _ => (Nat.nth Nat.Prime (m - (i : ℕ)) : ℤ)
    let D := M m - B
    let T := M m + B - u * uᵀ
    (∀ i j, i ≠ j → (2 : ℤ) ∣ D i j) ∧
    (∀ i j, D i j = D j i) ∧ (∀ i, Odd (D i i)) ∧
    (∀ i j, T i j = T j i) ∧ (∀ i, Even (T i i)) ∧
    (∀ i j, i ≠ j → Odd (T i j)) := by
  intro B u D T
  have prime_odd (d : ℕ) (hd : 0 < d) : Odd (Nat.nth Nat.Prime d : ℤ) := by
    have hp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime d
    have ht := Nat.nth_strictMono Nat.infinite_setOfPred_prime hd
    rw [Nat.nth_prime_zero_eq_two] at ht
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨k, by exact_mod_cast hk⟩
  have b_odd (i j : Fin m) : Odd (B i j) :=
    prime_odd _ (by omega)
  have u_odd (i : Fin m) : Odd (u i 0) :=
    prime_odd _ (by omega)
  have b_symm (i j : Fin m) : B i j = B j i := by
    change (Nat.nth Nat.Prime (2 * m - (i : ℕ) - (j : ℕ)) : ℤ) = _
    have h : 2 * m - (i : ℕ) - (j : ℕ) = 2 * m - (j : ℕ) - (i : ℕ) := by omega
    exact congrArg (fun d : ℕ => (Nat.nth Nat.Prime d : ℤ)) h
  have prod (i j : Fin m) : (u * uᵀ) i j = u i 0 * u j 0 := by
    simp [Matrix.mul_apply]
  have diag (i : Fin m) : M m i i = 2 := by simp [M]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    obtain ⟨a, ha⟩ := odd_off_diag hij
    obtain ⟨b, hb⟩ := b_odd i j
    exact ⟨a - b, by simp only [D, Matrix.sub_apply, ha, hb]; ring⟩
  · intro i j
    simp only [D, Matrix.sub_apply]
    rw [sym_entry i j, b_symm i j]
  · intro i
    obtain ⟨b, hb⟩ := b_odd i i
    exact ⟨-b, by simp only [D, Matrix.sub_apply, diag, hb]; ring⟩
  · intro i j
    simp only [T, Matrix.sub_apply, Matrix.add_apply, prod]
    rw [sym_entry i j, b_symm i j, mul_comm (u i 0) (u j 0)]
  · intro i
    obtain ⟨b, hb⟩ := b_odd i i
    obtain ⟨c, hc⟩ := (u_odd i).mul (u_odd i)
    refine ⟨1 + b - c, ?_⟩
    simp only [T, Matrix.sub_apply, Matrix.add_apply, diag, prod, hb, hc]
    ring
  · intro i j hij
    obtain ⟨a, ha⟩ := odd_off_diag hij
    obtain ⟨b, hb⟩ := b_odd i j
    obtain ⟨c, hc⟩ := (u_odd i).mul (u_odd j)
    refine ⟨a + b - c, ?_⟩
    simp only [T, Matrix.sub_apply, Matrix.add_apply, prod, ha, hb, hc]
    ring

end A356

namespace OMA.R_oeis_a356490_R1_H1_R2

open OMA.S_oeis_a356490 Matrix

/-- The first sieve uses only diagonal entries and a count of unordered pairs. -/
def H1 : Prop := ∀ m : ℕ,
  let B : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j =>
    (Nat.nth Nat.Prime (2 * m - i.val - j.val) : ℤ)

  let D := M m - B
  D.det % 8 = ((∏ i, D i i) + 4 * ((Finset.univ.filter (fun ij : Fin m × Fin m =>
    ij.1 < ij.2 ∧ D ij.1 ij.2 % 4 = 2)).card : ℤ)) % 8

/-- Parity of the half-order fixes the sign of a possible symmetric unit. -/
def H2 : Prop := ∀ k : ℕ,
  let m := 2 * k
  let B : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j =>
    (Nat.nth Nat.Prime (2 * m - i.val - j.val) : ℤ)
  let u : Matrix (Fin m) (Fin 1) ℤ := Matrix.of fun i _ =>
    (Nat.nth Nat.Prime (m - i.val) : ℤ)
  let T := M m + B - u * uᵀ
  T.det ≡ 1 - (m : ℤ) [ZMOD 4]

/-- Orders surviving both sieves require a finite-field witness on one half. -/
def H3 : Prop := ∀ k : ℕ, 0 < k →
  let m := 2 * k
  let B : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j =>
    (Nat.nth Nat.Prime (2 * m - i.val - j.val) : ℤ)
  let u : Matrix (Fin m) (Fin 1) ℤ := Matrix.of fun i _ =>
    (Nat.nth Nat.Prime (m - i.val) : ℤ)
  let D := M m - B
  let T := M m + B - u * uᵀ
  let s := ((∏ i, D i i) + 4 * ((Finset.univ.filter (fun ij : Fin m × Fin m =>
    ij.1 < ij.2 ∧ D ij.1 ij.2 % 4 = 2)).card : ℤ)) % 8
  (s = 1 ∨ s = 7) →
  T.det % 256 = (if k % 2 = 0 then 1 else 255) →
  ∃ p : ℕ, p.Prime ∧ ∃ v : Fin m → ZMod p, v ≠ 0 ∧
    ((D.map fun x => (x : ZMod p)) *ᵥ v = 0 ∨ (T.map fun x => (x : ZMod p)) *ᵥ v = 0)

theorem singular_over_prime_iff {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) :
    (∃ p : ℕ, p.Prime ∧ ∃ v : Fin m → ZMod p, v ≠ 0 ∧
      (A.map fun x => (x : ZMod p)) *ᵥ v = 0) ↔ A.det.natAbs ≠ 1 := by
  constructor
  · rintro ⟨p, hp, v, hv, hz⟩ hunit
    let : Fact p.Prime := ⟨hp⟩
    have he := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, hz⟩
    rw [← Int.cast_det, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd, hunit] at he
    exact hp.not_dvd_one he
  · intro h
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h
    let : Fact p.Prime := ⟨hp⟩
    refine ⟨p, hp, Matrix.exists_mulVec_eq_zero_iff.mpr ?_⟩
    rw [← Int.cast_det, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
    exact hd

theorem main : H1 → H2 → H3 → OMA.R_oeis_a356490_R1.H1 := by
  intro hdmod htmod hs n hn hres htwo
  let k := n / 4
  let m := 2 * k
  let B : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j =>
    (Nat.nth Nat.Prime (2 * m - i.val - j.val) : ℤ)
  let u : Matrix (Fin m) (Fin 1) ℤ := Matrix.of fun i _ =>
    (Nat.nth Nat.Prime (m - i.val) : ℤ)
  let D := M m - B
  let T := M m + B - u * uᵀ
  have he : n = (m+1)+m := by dsimp [m,k]; omega
  have hx : (M n).det = 2 * D.det * T.det := he ▸ PrimeToeplitzOdd.odd_factorization m
  rw [hx, Int.natAbs_mul, Int.natAbs_mul] at htwo
  have hprod : D.det.natAbs * T.det.natAbs = 1 := by
    rw [Nat.mul_assoc] at htwo
    change 2 * (D.det.natAbs * T.det.natAbs) = 2 at htwo
    omega
  have hD : D.det.natAbs = 1 := by exact Nat.eq_one_of_mul_eq_one_right hprod
  have hT : T.det.natAbs = 1 := by exact Nat.eq_one_of_mul_eq_one_left hprod
  have hd8 : D.det % 8 = 1 ∨ D.det % 8 = 7 := by omega
  rw [show D.det % 8 = _ from hdmod m] at hd8
  have ht4 : T.det ≡ 1 - (m : ℤ) [ZMOD 4] := htmod k
  change T.det % 4 = (1 - (m : ℤ)) % 4 at ht4
  have hms : (m : ℤ) = 2 * (k : ℤ) := by simp [m]
  have ht256 : T.det % 256 = (if k % 2 = 0 then 1 else 255) := by split <;> omega
  obtain ⟨p, hp, v, hv, hz⟩ := hs k (by dsimp [k]; omega) hd8 ht256
  rcases hz with hz | hz
  · exact (singular_over_prime_iff D).mp ⟨p, hp, v, hv, hz⟩ hD
  · exact (singular_over_prime_iff T).mp ⟨p, hp, v, hv, hz⟩ hT

theorem certificate_condition_of_target (hmain : OMA.R_oeis_a356490_R1.H1) : H3 := by
  intro k hk
  let m := 2 * k
  let B : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j =>
    (Nat.nth Nat.Prime (2 * m - i.val - j.val) : ℤ)
  let u : Matrix (Fin m) (Fin 1) ℤ := Matrix.of fun i _ =>
    (Nat.nth Nat.Prime (m - i.val) : ℤ)
  let D := M m - B
  let T := M m + B - u * uᵀ
  dsimp only
  intro _ _
  have hx : (M ((m+1)+m)).det = 2 * D.det * T.det := PrimeToeplitzOdd.odd_factorization m
  have h := hmain ((m+1)+m) (by dsimp [m]; omega) (by dsimp [m]; omega)
  have hh : D.det.natAbs ≠ 1 ∨ T.det.natAbs ≠ 1 := by
    by_contra! hn
    rw [hx, Int.natAbs_mul, Int.natAbs_mul, hn.1, hn.2] at h
    norm_num at h
  rcases hh with hd | ht
  · obtain ⟨p, hp, v, hv, hz⟩ := (singular_over_prime_iff D).mpr hd
    exact ⟨p, hp, v, hv, Or.inl hz⟩
  · obtain ⟨p, hp, v, hv, hz⟩ := (singular_over_prime_iff T).mpr ht
    exact ⟨p, hp, v, hv, Or.inr hz⟩

end OMA.R_oeis_a356490_R1_H1_R2
