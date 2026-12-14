import OMAStatements.S_arxiv_2006_11822
import Mathlib

namespace OMA.P_arxiv_2006_11822

open OMA.S_arxiv_2006_11822

/-! ### Part 1: Octonion Algebra Arithmetic and Clifford Algebra `Cl_7(ℝ)` Engine -/

private def octBasisMul (i j : Fin 8) : ℤ × Fin 8 :=
  match i.1, j.1 with
  | 0, _ => (1, j)
  | _, 0 => (1, i)
  | 1, 1 => (-1, 0)
  | 2, 2 => (-1, 0)
  | 3, 3 => (-1, 0)
  | 4, 4 => (-1, 0)
  | 5, 5 => (-1, 0)
  | 6, 6 => (-1, 0)
  | 7, 7 => (-1, 0)
  | 1, 2 => (1, 4)
  | 2, 4 => (1, 1)
  | 4, 1 => (1, 2)
  | 2, 1 => (-1, 4)
  | 4, 2 => (-1, 1)
  | 1, 4 => (-1, 2)
  | 2, 3 => (1, 5)
  | 3, 5 => (1, 2)
  | 5, 2 => (1, 3)
  | 3, 2 => (-1, 5)
  | 5, 3 => (-1, 2)
  | 2, 5 => (-1, 3)
  | 3, 4 => (1, 6)
  | 4, 6 => (1, 3)
  | 6, 3 => (1, 4)
  | 4, 3 => (-1, 6)
  | 6, 4 => (-1, 3)
  | 3, 6 => (-1, 4)
  | 4, 5 => (1, 7)
  | 5, 7 => (1, 4)
  | 7, 4 => (1, 5)
  | 5, 4 => (-1, 7)
  | 7, 5 => (-1, 4)
  | 4, 7 => (-1, 5)
  | 5, 6 => (1, 1)
  | 6, 1 => (1, 5)
  | 1, 5 => (1, 6)
  | 6, 5 => (-1, 1)
  | 1, 6 => (-1, 5)
  | 5, 1 => (-1, 6)
  | 6, 7 => (1, 2)
  | 7, 2 => (1, 6)
  | 2, 6 => (1, 7)
  | 7, 6 => (-1, 2)
  | 2, 7 => (-1, 6)
  | 6, 2 => (-1, 7)
  | 7, 1 => (1, 3)
  | 1, 3 => (1, 7)
  | 3, 7 => (1, 1)
  | 1, 7 => (-1, 3)
  | 3, 1 => (-1, 7)
  | 7, 3 => (-1, 1)
  | _, _ => (0, 0)

private abbrev octBasis (k : Fin 8) : Octonion := fun j => if j = k then 1 else 0

private lemma octBasis_zero : octBasis 0 = octOne := by
  funext k; by_cases hk : k.1 = 0
  · have hk0 : k = 0 := Fin.ext hk; simp [octBasis, octOne, hk0]
  · have hk0 : k ≠ 0 := fun h => hk (by rw [h]; rfl); simp [octBasis, octOne, hk, hk0]

private lemma oct_eq_sum (p : Octonion) : p = ∑ k : Fin 8, p k • octBasis k := by
  funext j
  simp [octBasis, Finset.sum_apply]

private lemma octMul_add_left (p₁ p₂ q : Octonion) :
    octMul (p₁ + p₂) q = octMul p₁ q + octMul p₂ q := by
  funext k; fin_cases k <;> (simp [octMul]; ring)

private lemma octMul_add_right (p q₁ q₂ : Octonion) :
    octMul p (q₁ + q₂) = octMul p q₁ + octMul p q₂ := by
  funext k; fin_cases k <;> (simp [octMul]; ring)

private lemma octMul_sub_right (p q₁ q₂ : Octonion) :
    octMul p (q₁ - q₂) = octMul p q₁ - octMul p q₂ := by
  funext k; fin_cases k <;> (simp [octMul]; ring)

private lemma octMul_smul_left (c : ℝ) (p q : Octonion) :
    octMul (c • p) q = c • octMul p q := by
  funext k; fin_cases k <;> (simp [octMul]; ring)

private lemma octMul_smul_right (c : ℝ) (p q : Octonion) :
    octMul p (c • q) = c • octMul p q := by
  funext k; fin_cases k <;> (simp [octMul]; ring)

private lemma octMul_zero_left (q : Octonion) : octMul 0 q = 0 := by
  funext k; fin_cases k <;> simp [octMul]

private lemma octMul_zero_right (p : Octonion) : octMul p 0 = 0 := by
  funext k; fin_cases k <;> simp [octMul]

private lemma octMul_sum_left {ι : Type*} (S : Finset ι) (a : ι → Octonion) (b : Octonion) :
    octMul (∑ i ∈ S, a i) b = ∑ i ∈ S, octMul (a i) b := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [octMul_zero_left]
  | insert x S hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, octMul_add_left, ih]

private lemma octMul_sum_right {ι : Type*} (S : Finset ι) (a : Octonion) (b : ι → Octonion) :
    octMul a (∑ i ∈ S, b i) = ∑ i ∈ S, octMul a (b i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [octMul_zero_right]
  | insert x S hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, octMul_add_right, ih]

private lemma octMul_basis_0 (j : Fin 8) :
    octMul (octBasis 0) (octBasis j) = ((octBasisMul 0 j).1 : ℝ) • octBasis (octBasisMul 0 j).2 := by
  fin_cases j <;> (funext k; fin_cases k <;> simp [octMul, octBasis, octBasisMul])

private lemma octMul_basis_1 (j : Fin 8) :
    octMul (octBasis 1) (octBasis j) = ((octBasisMul 1 j).1 : ℝ) • octBasis (octBasisMul 1 j).2 := by
  fin_cases j <;> (funext k; fin_cases k <;> simp [octMul, octBasis, octBasisMul])

private lemma octMul_basis_2 (j : Fin 8) :
    octMul (octBasis 2) (octBasis j) = ((octBasisMul 2 j).1 : ℝ) • octBasis (octBasisMul 2 j).2 := by
  fin_cases j <;> (funext k; fin_cases k <;> simp [octMul, octBasis, octBasisMul])

private lemma octMul_basis_3 (j : Fin 8) :
    octMul (octBasis 3) (octBasis j) = ((octBasisMul 3 j).1 : ℝ) • octBasis (octBasisMul 3 j).2 := by
  fin_cases j <;> (funext k; fin_cases k <;> simp [octMul, octBasis, octBasisMul])

private lemma octMul_basis_4 (j : Fin 8) :
    octMul (octBasis 4) (octBasis j) = ((octBasisMul 4 j).1 : ℝ) • octBasis (octBasisMul 4 j).2 := by
  fin_cases j <;> (funext k; fin_cases k <;> simp [octMul, octBasis, octBasisMul])

private lemma octMul_basis_5 (j : Fin 8) :
    octMul (octBasis 5) (octBasis j) = ((octBasisMul 5 j).1 : ℝ) • octBasis (octBasisMul 5 j).2 := by
  fin_cases j <;> (funext k; fin_cases k <;> simp [octMul, octBasis, octBasisMul])

private lemma octMul_basis_6 (j : Fin 8) :
    octMul (octBasis 6) (octBasis j) = ((octBasisMul 6 j).1 : ℝ) • octBasis (octBasisMul 6 j).2 := by
  fin_cases j <;> (funext k; fin_cases k <;> simp [octMul, octBasis, octBasisMul])

private lemma octMul_basis_7 (j : Fin 8) :
    octMul (octBasis 7) (octBasis j) = ((octBasisMul 7 j).1 : ℝ) • octBasis (octBasisMul 7 j).2 := by
  fin_cases j <;> (funext k; fin_cases k <;> simp [octMul, octBasis, octBasisMul])

private lemma octMul_basis (i j : Fin 8) :
    octMul (octBasis i) (octBasis j) = ((octBasisMul i j).1 : ℝ) • octBasis (octBasisMul i j).2 := by
  fin_cases i
  · exact octMul_basis_0 j
  · exact octMul_basis_1 j
  · exact octMul_basis_2 j
  · exact octMul_basis_3 j
  · exact octMul_basis_4 j
  · exact octMul_basis_5 j
  · exact octMul_basis_6 j
  · exact octMul_basis_7 j

private lemma octMul_one_left (p : Octonion) : octMul octOne p = p := by
  funext k; fin_cases k <;> simp [octMul, octOne]

private lemma octMul_one_right (p : Octonion) : octMul p octOne = p := by
  funext k; fin_cases k <;> simp [octMul, octOne]

private lemma octConj_add (p q : Octonion) : octConj (p + q) = octConj p + octConj q := by
  funext k; simp only [octConj, Pi.add_apply]; split_ifs <;> ring

private lemma octConj_smul (c : ℝ) (p : Octonion) : octConj (c • p) = c • octConj p := by
  funext k; simp only [octConj, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

private lemma octConj_one : octConj octOne = octOne := by
  funext k; fin_cases k <;> simp [octConj, octOne]

private lemma octConj_conj (p : Octonion) : octConj (octConj p) = p := by
  funext k
  by_cases hk : k.1 = 0
  · have hk0 : k = 0 := Fin.ext hk
    simp [octConj, hk0]
  · simp [octConj, hk]

private lemma octConj_mul (p q : Octonion) :
    octConj (octMul p q) = octMul (octConj q) (octConj p) := by
  funext k; fin_cases k <;> (simp [octConj, octMul]; ring)

private lemma octMul_sq_left (p r : Octonion) :
    octMul (octMul p p) r = octMul p (octMul p r) := by
  have hquad : octMul p p = (2 * p 0) • p - (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 + p 4 ^ 2 + p 5 ^ 2 + p 6 ^ 2 + p 7 ^ 2) • octOne := by
    funext k; fin_cases k <;> (simp [octMul, octOne]; ring)
  rw [hquad]
  funext k; fin_cases k <;> (simp [octMul, octOne]; ring)

private lemma octMul_alt_left (p q r : Octonion) :
    octMul (octMul p q) r - octMul p (octMul q r) =
      -(octMul (octMul q p) r - octMul q (octMul p r)) := by
  have h := octMul_sq_left (p + q) r
  simp only [octMul_add_left, octMul_add_right, octMul_sq_left] at h
  funext k
  have hk := congrFun h k
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hk ⊢
  linarith

private lemma octMul_alt_right (p q r : Octonion) :
    octMul (octMul p q) r - octMul p (octMul q r) =
      -(octMul (octMul p r) q - octMul p (octMul r q)) := by
  have h := congrArg octConj (octMul_alt_left (octConj r) (octConj q) (octConj p))
  have hsub : ∀ a b : Octonion, octConj (a - b) = octConj a - octConj b := fun a b => by
    funext k; simp only [octConj, Pi.sub_apply]; split_ifs <;> ring
  have hneg : ∀ a : Octonion, octConj (-a) = -octConj a := fun a => by
    funext k; simp only [octConj, Pi.neg_apply]; split_ifs <;> ring
  simp only [hsub, hneg, octConj_mul, octConj_conj] at h
  funext k
  have hk := congrFun h k
  simp only [Pi.sub_apply, Pi.neg_apply] at hk ⊢
  linarith

private lemma octMul_alt_cyclic (p q r : Octonion) :
    octMul (octMul p q) r - octMul p (octMul q r) =
      octMul (octMul q r) p - octMul q (octMul r p) := by
  have h1 := octMul_alt_left p q r
  have h2 := octMul_alt_right q p r
  funext k
  have hk1 := congrFun h1 k
  have hk2 := congrFun h2 k
  simp only [Pi.sub_apply, Pi.neg_apply] at hk1 hk2 ⊢
  linarith

private lemma octBasis_sq_imag (i : Fin 7) :
    octMul (octBasis i.succ) (octBasis i.succ) = (-1 : ℝ) • octOne := by
  rw [octMul_basis]
  fin_cases i <;> simp [octBasisMul, octBasis_zero]

/-- Basis left-multiplication operators `L_i` on a left `𝕆`-module. -/
private abbrev LOp {M : Type} [AddCommGroup M] [Module ℝ M]
    (L : LeftOctModule M) (i : Fin 8) : M →ₗ[ℝ] M :=
  L.lsmul (octBasis i)

private lemma LOp_zero {M : Type} [AddCommGroup M] [Module ℝ M] (L : LeftOctModule M) :
    LOp L 0 = LinearMap.id := by
  ext m; rw [LOp, octBasis_zero, L.one_lsmul]; rfl

private lemma LOp_sq_imag {M : Type} [AddCommGroup M] [Module ℝ M] (L : LeftOctModule M)
    (i : Fin 7) :
    LOp L i.succ ∘ₗ LOp L i.succ = -LinearMap.id := by
  ext m
  have h := L.alt_left (octBasis i.succ) (octBasis i.succ) m
  rw [octBasis_sq_imag i, map_smul, LinearMap.smul_apply, L.one_lsmul] at h
  have h2 : (2 : ℝ) • ((-1 : ℝ) • m - L.lsmul (octBasis i.succ) (L.lsmul (octBasis i.succ) m)) = 0 := by
    rw [two_smul]
    calc (-1 : ℝ) • m - L.lsmul (octBasis i.succ) (L.lsmul (octBasis i.succ) m) +
          ((-1 : ℝ) • m - L.lsmul (octBasis i.succ) (L.lsmul (octBasis i.succ) m))
        = (-1 : ℝ) • m - L.lsmul (octBasis i.succ) (L.lsmul (octBasis i.succ) m) +
          -((-1 : ℝ) • m - L.lsmul (octBasis i.succ) (L.lsmul (octBasis i.succ) m)) := by nth_rw 2 [h]
      _ = 0 := add_neg_cancel _
  have h0 : (-1 : ℝ) • m - L.lsmul (octBasis i.succ) (L.lsmul (octBasis i.succ) m) = 0 :=
    (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have heq : L.lsmul (octBasis i.succ) (L.lsmul (octBasis i.succ) m) = (-1 : ℝ) • m :=
    (sub_eq_zero.mp h0).symm
  simpa [LOp] using heq

private lemma LOp_anticomm_imag {M : Type} [AddCommGroup M] [Module ℝ M] (L : LeftOctModule M)
    (i j : Fin 7) (hij : i ≠ j) :
    LOp L i.succ ∘ₗ LOp L j.succ = -(LOp L j.succ ∘ₗ LOp L i.succ) := by
  ext m
  have h := L.alt_left (octBasis i.succ) (octBasis j.succ) m
  have hanti : octMul (octBasis i.succ) (octBasis j.succ) + octMul (octBasis j.succ) (octBasis i.succ) = 0 := by
    rw [octMul_basis, octMul_basis]
    have hbm_all : ∀ a b : Fin 7, a ≠ b →
        (octBasisMul a.succ b.succ).2 = (octBasisMul b.succ a.succ).2 ∧
        (octBasisMul a.succ b.succ).1 + (octBasisMul b.succ a.succ).1 = 0 := by
      decide +kernel
    have hbm := hbm_all i j hij
    rw [hbm.1, ← add_smul, ← Int.cast_add, hbm.2, Int.cast_zero, zero_smul]
  have hsum : L.lsmul (octMul (octBasis i.succ) (octBasis j.succ)) m +
      L.lsmul (octMul (octBasis j.succ) (octBasis i.succ)) m = 0 := by
    rw [← LinearMap.add_apply, ← map_add, hanti, map_zero, LinearMap.zero_apply]
  have haux : ∀ a b c d : M, a - b = -(c - d) → a + c = 0 → b + d = 0 := by
    intro a b c d h1 h2
    have h3 : (a + c) - (b + d) = 0 := by
      have : (a - b) + (c - d) = 0 := by rw [h1, neg_add_cancel]
      convert this using 1; abel
    rw [h2, zero_sub, neg_eq_zero] at h3
    exact h3
  have heq := haux _ _ _ _ h hsum
  simpa [LOp, eq_neg_iff_add_eq_zero] using heq

private lemma ROp_sq_imag {M : Type} [AddCommGroup M] [Module ℝ M] (R : RightOctModule M)
    (i : Fin 7) (m : M) :
    R.rsmul (R.rsmul m (octBasis i.succ)) (octBasis i.succ) = -m := by
  have h := R.alt_right m (octBasis i.succ) (octBasis i.succ)
  rw [octBasis_sq_imag i, map_smul, R.rsmul_one] at h
  have h2 : (2 : ℝ) • (R.rsmul (R.rsmul m (octBasis i.succ)) (octBasis i.succ) - (-1 : ℝ) • m) = 0 := by
    rw [two_smul]
    calc R.rsmul (R.rsmul m (octBasis i.succ)) (octBasis i.succ) - (-1 : ℝ) • m +
          (R.rsmul (R.rsmul m (octBasis i.succ)) (octBasis i.succ) - (-1 : ℝ) • m)
        = R.rsmul (R.rsmul m (octBasis i.succ)) (octBasis i.succ) - (-1 : ℝ) • m +
          -(R.rsmul (R.rsmul m (octBasis i.succ)) (octBasis i.succ) - (-1 : ℝ) • m) := by nth_rw 2 [h]
      _ = 0 := add_neg_cancel _
  have h0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
  simpa using sub_eq_zero.mp h0

/-! ### Bitmask Clifford Algebra `Cl_7(ℝ)` Sparse Evaluation Engine -/

private def bitSet (a : Fin 128) (k : Fin 7) : Bool :=
  ((a.1 >>> k.1) &&& 1) == 1

private def clXor (a b : Fin 128) : Fin 128 :=
  ⟨(a.1 ^^^ b.1) % 128, Nat.mod_lt _ (by decide)⟩

private def bitMask (k : Fin 7) : Fin 128 :=
  ⟨1 <<< k.1, by fin_cases k <;> decide⟩

private def popcount7 (x : Nat) : Nat :=
  (x &&& 1) + ((x >>> 1) &&& 1) + ((x >>> 2) &&& 1) + ((x >>> 3) &&& 1) +
  ((x >>> 4) &&& 1) + ((x >>> 5) &&& 1) + ((x >>> 6) &&& 1)

private def clSignCnt (a b : Nat) : Nat :=
  (if (a &&& 1) != 0 then popcount7 (b &&& 1) else 0) +
  (if (a &&& 2) != 0 then popcount7 (b &&& 3) else 0) +
  (if (a &&& 4) != 0 then popcount7 (b &&& 7) else 0) +
  (if (a &&& 8) != 0 then popcount7 (b &&& 15) else 0) +
  (if (a &&& 16) != 0 then popcount7 (b &&& 31) else 0) +
  (if (a &&& 32) != 0 then popcount7 (b &&& 63) else 0) +
  (if (a &&& 64) != 0 then popcount7 (b &&& 127) else 0)

private def clSign (a b : Fin 128) : ℤ :=
  if clSignCnt a.1 b.1 % 2 == 0 then 1 else -1

private def prodLFrom {M : Type} [AddCommGroup M] [Module ℝ M]
    (L : LeftOctModule M) (s : Fin 128) : ℕ → (M →ₗ[ℝ] M)
  | 0 => LinearMap.id
  | k + 1 =>
      if hk : k < 7 then
        let rest := prodLFrom L s k
        if bitSet s ⟨k, hk⟩ then rest ∘ₗ LOp L ⟨k + 1, by omega⟩ else rest
      else prodLFrom L s k

private def prodL {M : Type} [AddCommGroup M] [Module ℝ M]
    (L : LeftOctModule M) (s : Fin 128) : M →ₗ[ℝ] M :=
  prodLFrom L s 7

private lemma prodL_zero {M : Type} [AddCommGroup M] [Module ℝ M] (L : LeftOctModule M) :
    prodL L 0 = LinearMap.id := rfl

private lemma prodL_bitMask {M : Type} [AddCommGroup M] [Module ℝ M]
    (L : LeftOctModule M) (k : Fin 7) :
    prodL L (bitMask k) = LOp L k.succ := by
  fin_cases k <;> simp [prodL, prodLFrom, bitMask, bitSet]

private lemma prodLFrom_bit_eq {M : Type} [AddCommGroup M] [Module ℝ M]
    (L : LeftOctModule M) (a b : Fin 128) (n : ℕ)
    (h : ∀ k : Fin 7, k.1 < n → bitSet a k = bitSet b k) :
    prodLFrom L a n = prodLFrom L b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases hn : n < 7
    · simp only [prodLFrom, hn, ↓reduceDIte]
      rw [h ⟨n, hn⟩ (Nat.lt_succ_self n), ih (fun k hk => h k (Nat.lt_succ_of_lt hk))]
    · simp only [prodLFrom, hn, ↓reduceDIte]
      exact ih (fun k hk => h k (Nat.lt_succ_of_lt hk))

private def rightSignCount (a : Fin 128) (k : Fin 7) (n : ℕ) : ℕ :=
  popcount7 ((a.1 &&& ((1 <<< n) - 1)) >>> k.1)

private lemma rightSignCount_succ (a : Fin 128) (k : Fin 7) (n : ℕ) (hn : n < 7) :
    rightSignCount a k (n + 1) =
      rightSignCount a k n + (if bitSet a ⟨n, hn⟩ && decide (k.1 ≤ n) then 1 else 0) := by
  have hall : ∀ (m : Fin 7) (a : Fin 128) (k : Fin 7),
      rightSignCount a k (m.1 + 1) =
        rightSignCount a k m.1 + (if bitSet a m && decide (k.1 ≤ m.1) then 1 else 0) := by
    decide +kernel
  exact hall ⟨n, hn⟩ a k

private lemma prodLFrom_comp_LOp {M : Type} [AddCommGroup M] [Module ℝ M]
    (L : LeftOctModule M) (a : Fin 128) (k : Fin 7) (n : ℕ) (hn : n ≤ 7) (hkn : k.1 < n) :
    prodLFrom L a n ∘ₗ LOp L k.succ =
      (if rightSignCount a k n % 2 == 0 then (1 : ℝ) else -1) • prodLFrom L (clXor a (bitMask k)) n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hn7 : n < 7 := by omega
    have hstep_a : prodLFrom L a (n + 1) =
        if bitSet a ⟨n, hn7⟩ then prodLFrom L a n ∘ₗ LOp L ⟨n + 1, by omega⟩ else prodLFrom L a n := by
      simp [prodLFrom, hn7]
    have hstep_x : prodLFrom L (clXor a (bitMask k)) (n + 1) =
        if bitSet (clXor a (bitMask k)) ⟨n, hn7⟩ then
          prodLFrom L (clXor a (bitMask k)) n ∘ₗ LOp L ⟨n + 1, by omega⟩
        else prodLFrom L (clXor a (bitMask k)) n := by
      simp [prodLFrom, hn7]
    rw [hstep_a, hstep_x, rightSignCount_succ a k n hn7]
    by_cases hkn_eq : k.1 = n
    · have hkeq : (⟨n, hn7⟩ : Fin 7) = k := Fin.ext hkn_eq.symm
      have hks : (⟨n + 1, by omega⟩ : Fin 8) = k.succ := Fin.ext (by simp [hkn_eq])
      have hlt_eq : prodLFrom L a n = prodLFrom L (clXor a (bitMask k)) n := by
        apply prodLFrom_bit_eq
        intro j hj
        have hjk : j ≠ k := fun h => by subst h; omega
        have hall : ∀ (a : Fin 128) (k j : Fin 7), j ≠ k → bitSet a j = bitSet (clXor a (bitMask k)) j := by
          decide +kernel
        exact hall a k j hjk
      have hcnt0 : rightSignCount a k n = 0 := by
        have hall : ∀ (a : Fin 128) (k : Fin 7), rightSignCount a k k.1 = 0 := by decide +kernel
        rw [← hkn_eq]; exact hall a k
      have hbit_flip : bitSet (clXor a (bitMask k)) ⟨n, hn7⟩ = !bitSet a ⟨n, hn7⟩ := by
        rw [hkeq]
        have hall : ∀ (a : Fin 128) (k : Fin 7), bitSet (clXor a (bitMask k)) k = !bitSet a k := by decide +kernel
        exact hall a k
      rw [hcnt0, zero_add, hbit_flip, hlt_eq, hkeq, hks]
      cases hb : bitSet a k with
      | false =>
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
          Nat.zero_mod, beq_self_eq_true, one_smul]
      | true =>
        have hkle : k.1 ≤ n := le_of_eq hkn_eq
        simp only [hkle, decide_true, Bool.true_and, ↓reduceIte, Bool.not_true,
          Bool.false_eq_true]
        rw [LinearMap.comp_assoc, LOp_sq_imag L k]
        ext m; simp
    · have hkn' : k.1 < n := by omega
      have hne : (⟨n, hn7⟩ : Fin 7) ≠ k := fun h => hkn_eq (congrArg Fin.val h).symm
      have hbit_same : bitSet (clXor a (bitMask k)) ⟨n, hn7⟩ = bitSet a ⟨n, hn7⟩ := by
        have hall : ∀ (a : Fin 128) (k j : Fin 7), j ≠ k → bitSet (clXor a (bitMask k)) j = bitSet a j := by
          decide +kernel
        exact hall a k ⟨n, hn7⟩ hne
      rw [hbit_same]
      cases hb : bitSet a ⟨n, hn7⟩ with
      | false =>
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, add_zero]
        exact ih (by omega) hkn'
      | true =>
        have hkle : k.1 ≤ n := by omega
        simp only [hkle, decide_true, Bool.true_and, ↓reduceIte]
        have hns : (⟨n + 1, by omega⟩ : Fin 8) = (⟨n, hn7⟩ : Fin 7).succ := rfl
        rw [hns, LinearMap.comp_assoc, LOp_anticomm_imag L ⟨n, hn7⟩ k hne]
        rw [LinearMap.comp_neg, ← LinearMap.comp_assoc, ih (by omega) hkn']
        ext m
        simp only [LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.smul_apply]
        by_cases hpar : rightSignCount a k n % 2 = 0
        · have hpar1 : (rightSignCount a k n + 1) % 2 ≠ 0 := by omega
          simp [hpar, hpar1]
        · have hpar1 : (rightSignCount a k n + 1) % 2 = 0 := by omega
          simp [hpar, hpar1]

private lemma prodL_comp_LOp {M : Type} [AddCommGroup M] [Module ℝ M]
    (L : LeftOctModule M) (a : Fin 128) (k : Fin 7) :
    prodL L a ∘ₗ LOp L k.succ =
      (clSign a (bitMask k) : ℝ) • prodL L (clXor a (bitMask k)) := by
  unfold prodL
  rw [prodLFrom_comp_LOp L a k 7 (le_refl 7) k.2]
  have hz : (if rightSignCount a k 7 % 2 == 0 then (1 : ℤ) else -1) = clSign a (bitMask k) := by
    revert a k; decide +kernel
  rw [← hz]
  split_ifs <;> norm_num

private def maskBelow (b : Fin 128) (n : ℕ) : Fin 128 :=
  ⟨(b.1 &&& ((1 <<< n) - 1)) % 128, Nat.mod_lt _ (by decide)⟩

private lemma forall_fin128 (P : Fin 128 → Prop)
    (h : ∀ hi : Fin 8, ∀ lo : Fin 16, P ⟨hi.1 * 16 + lo.1, by omega⟩) :
    ∀ x : Fin 128, P x := by
  intro x
  have := h ⟨x.1 / 16, by omega⟩ ⟨x.1 % 16, by omega⟩
  convert this using 1; apply Fin.ext; dsimp; omega

private lemma clSignCnt_bit_eq (x : Fin 128) (m : Fin 7) :
    clSignCnt x.1 (bitMask m).1 =
      (List.finRange 7).foldl (fun acc i =>
        if decide (m.1 ≤ i.1) && x.1.testBit i.1 then acc + 1 else acc) 0 := by
  revert x m
  apply forall_fin128 (fun x => ∀ m : Fin 7,
    clSignCnt x.1 (bitMask m).1 =
      (List.finRange 7).foldl (fun acc i =>
        if decide (m.1 ≤ i.1) && x.1.testBit i.1 then acc + 1 else acc) 0)
  decide +kernel

private lemma clSignCnt_maskBelow_zero (b : Fin 128) (m : Fin 7) :
    clSignCnt (maskBelow b m.1).1 (bitMask m).1 = 0 := by
  revert b m
  apply forall_fin128 (fun b => ∀ m : Fin 7, clSignCnt (maskBelow b m.1).1 (bitMask m).1 = 0)
  decide +kernel

private lemma popcount7_maskBelow_succ (b : Fin 128) (m k : Fin 7) (hb : bitSet b m = true) :
    popcount7 ((maskBelow b (m.1 + 1)).1 &&& ((1 <<< (k.1 + 1)) - 1)) =
    popcount7 ((maskBelow b m.1).1 &&& ((1 <<< (k.1 + 1)) - 1)) +
    popcount7 ((bitMask m).1 &&& ((1 <<< (k.1 + 1)) - 1)) := by
  revert b m k hb
  apply forall_fin128 (fun b => ∀ (m k : Fin 7), bitSet b m = true →
    popcount7 ((maskBelow b (m.1 + 1)).1 &&& ((1 <<< (k.1 + 1)) - 1)) =
    popcount7 ((maskBelow b m.1).1 &&& ((1 <<< (k.1 + 1)) - 1)) +
    popcount7 ((bitMask m).1 &&& ((1 <<< (k.1 + 1)) - 1)))
  decide +kernel

private lemma prodL_comp_prodLFrom {M : Type} [AddCommGroup M] [Module ℝ M]
    (L : LeftOctModule M) (a b : Fin 128) (n : ℕ) (hn : n ≤ 7) :
    prodL L a ∘ₗ prodLFrom L b n =
      (clSign a (maskBelow b n) : ℝ) • prodL L (clXor a (maskBelow b n)) := by
  induction n with
  | zero =>
    have h0 : maskBelow b 0 = 0 := by apply Fin.ext; simp [maskBelow]
    have hx : clXor a 0 = a := by revert a; decide +kernel
    have hs : clSign a 0 = 1 := by revert a; decide +kernel
    simp [prodLFrom, h0, hx, hs]
  | succ n ih =>
    have hn7 : n < 7 := by omega
    have hstep : prodLFrom L b (n + 1) =
        if bitSet b ⟨n, hn7⟩ then prodLFrom L b n ∘ₗ LOp L ⟨n + 1, by omega⟩ else prodLFrom L b n := by
      simp [prodLFrom, hn7]
    rw [hstep]
    cases hb : bitSet b ⟨n, hn7⟩ with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hmeq : maskBelow b (n + 1) = maskBelow b n := by
        have hall : ∀ (m : Fin 7) (b : Fin 128), bitSet b m = false →
            maskBelow b (m.1 + 1) = maskBelow b m.1 := by decide +kernel
        exact hall ⟨n, hn7⟩ b hb
      rw [hmeq]
      exact ih (by omega)
    | true =>
      simp only [↓reduceIte]
      have hns : (⟨n + 1, by omega⟩ : Fin 8) = (⟨n, hn7⟩ : Fin 7).succ := rfl
      rw [hns, ← LinearMap.comp_assoc, ih (by omega), LinearMap.smul_comp,
        prodL_comp_LOp L _ ⟨n, hn7⟩, smul_smul]
      have hxor : clXor (clXor a (maskBelow b n)) (bitMask ⟨n, hn7⟩) = clXor a (maskBelow b (n + 1)) := by
        apply Fin.ext
        have hbm : (b.1 >>> n) &&& 1 = 1 := by simpa [bitSet] using hb
        have hall : ∀ (m : Fin 7) (b : Fin 128), bitSet b m = true →
            maskBelow b (m.1 + 1) = clXor (maskBelow b m.1) (bitMask m) := by decide +kernel
        have hmb := hall ⟨n, hn7⟩ b hb
        rw [hmb]
        have h1 : a.1 ^^^ (maskBelow b n).1 < 128 := Nat.xor_lt_two_pow (n := 7) a.2 (maskBelow b n).2
        have h2 : (maskBelow b n).1 ^^^ (bitMask ⟨n, hn7⟩).1 < 128 :=
          Nat.xor_lt_two_pow (n := 7) (maskBelow b n).2 (bitMask ⟨n, hn7⟩).2
        simp only [clXor, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.xor_assoc]
      have hsign : clSign a (maskBelow b n) * clSign (clXor a (maskBelow b n)) (bitMask ⟨n, hn7⟩) =
          clSign a (maskBelow b (n + 1)) := by
        have hcnt_bit : ∀ (x : Fin 128) (m : Fin 7),
            clSignCnt x.1 (bitMask m).1 =
              ∑ i : Fin 7, if m.1 ≤ i.1 ∧ x.1.testBit i.1 = true then 1 else 0 := by
          intro x m
          rw [clSignCnt_bit_eq x m]
          simp only [Fin.sum_univ_seven, List.finRange_succ, List.finRange_zero, List.foldl_cons]
          have hite : ∀ (b : Bool) (c : Prop) [Decidable c],
              (if (decide c && b) = true then 1 else 0) = if c ∧ b = true then 1 else 0 := by
            intro b c _; by_cases hc : c <;> cases b <;> simp [hc]
          have hfold : ∀ (P : Fin 7 → Bool),
              (List.foldl (fun acc i => if P i = true then acc + 1 else acc) 0
                [0, 1, 2, 3, 4, 5, 6]) =
              (if P 0 = true then 1 else 0) + (if P 1 = true then 1 else 0) +
              (if P 2 = true then 1 else 0) + (if P 3 = true then 1 else 0) +
              (if P 4 = true then 1 else 0) + (if P 5 = true then 1 else 0) +
              (if P 6 = true then 1 else 0) := by
            intro P
            simp only [List.foldl_cons, List.foldl_nil]
            cases P 0 <;> cases P 1 <;> cases P 2 <;> cases P 3 <;> cases P 4 <;> cases P 5 <;> cases P 6 <;> rfl
          simp only [← hite]
          change (List.foldl (fun acc (i : Fin 7) =>
            if (decide (m.1 ≤ i.1) && x.1.testBit i.1) = true then acc + 1 else acc) 0
            [0, 1, 2, 3, 4, 5, 6]) = _
          exact hfold _
        have hxor_par : ∀ (x y : Fin 128) (m : Fin 7),
            clSignCnt (clXor x y).1 (bitMask m).1 % 2 =
            (clSignCnt x.1 (bitMask m).1 + clSignCnt y.1 (bitMask m).1) % 2 := by
          intro x y m
          rw [hcnt_bit, hcnt_bit, hcnt_bit]
          have hxlt : x.1 ^^^ y.1 < 128 := Nat.xor_lt_two_pow (n := 7) x.2 y.2
          have hstep : ∀ (i : Fin 7),
              (if m.1 ≤ i.1 ∧ (clXor x y).1.testBit i.1 = true then 1 else 0) % 2 =
              ((if m.1 ≤ i.1 ∧ x.1.testBit i.1 = true then 1 else 0) +
               (if m.1 ≤ i.1 ∧ y.1.testBit i.1 = true then 1 else 0)) % 2 := by
            intro i
            simp only [clXor, Nat.mod_eq_of_lt hxlt, Nat.testBit_xor]
            by_cases hm : m.1 ≤ i.1
            · cases x.1.testBit i.1 <;> cases y.1.testBit i.1 <;> simp [hm]
            · simp [hm]
          have hsum_mod : ∀ (f g h : Fin 7 → ℕ), (∀ i, f i % 2 = (g i + h i) % 2) →
              (∑ i : Fin 7, f i) % 2 = (∑ i : Fin 7, g i + ∑ i : Fin 7, h i) % 2 := by
            intro f g h hfg
            simp only [Fin.sum_univ_seven]
            have h0 := hfg 0; have h1 := hfg 1; have h2 := hfg 2; have h3 := hfg 3
            have h4 := hfg 4; have h5 := hfg 5; have h6 := hfg 6
            omega
          exact hsum_mod _ _ _ hstep
        have hmask0 : clSignCnt (maskBelow b n).1 (bitMask ⟨n, hn7⟩).1 = 0 :=
          clSignCnt_maskBelow_zero b ⟨n, hn7⟩
        have hadd : clSignCnt a.1 (maskBelow b (n + 1)).1 =
            clSignCnt a.1 (maskBelow b n).1 + clSignCnt a.1 (bitMask ⟨n, hn7⟩).1 := by
          have hsub := popcount7_maskBelow_succ b ⟨n, hn7⟩
          have h0 : popcount7 ((maskBelow b (n + 1)).1 &&& 1) =
              popcount7 ((maskBelow b n).1 &&& 1) + popcount7 ((bitMask ⟨n, hn7⟩).1 &&& 1) :=
            hsub ⟨0, by decide⟩ hb
          have h1 : popcount7 ((maskBelow b (n + 1)).1 &&& 3) =
              popcount7 ((maskBelow b n).1 &&& 3) + popcount7 ((bitMask ⟨n, hn7⟩).1 &&& 3) :=
            hsub ⟨1, by decide⟩ hb
          have h2 : popcount7 ((maskBelow b (n + 1)).1 &&& 7) =
              popcount7 ((maskBelow b n).1 &&& 7) + popcount7 ((bitMask ⟨n, hn7⟩).1 &&& 7) :=
            hsub ⟨2, by decide⟩ hb
          have h3 : popcount7 ((maskBelow b (n + 1)).1 &&& 15) =
              popcount7 ((maskBelow b n).1 &&& 15) + popcount7 ((bitMask ⟨n, hn7⟩).1 &&& 15) :=
            hsub ⟨3, by decide⟩ hb
          have h4 : popcount7 ((maskBelow b (n + 1)).1 &&& 31) =
              popcount7 ((maskBelow b n).1 &&& 31) + popcount7 ((bitMask ⟨n, hn7⟩).1 &&& 31) :=
            hsub ⟨4, by decide⟩ hb
          have h5 : popcount7 ((maskBelow b (n + 1)).1 &&& 63) =
              popcount7 ((maskBelow b n).1 &&& 63) + popcount7 ((bitMask ⟨n, hn7⟩).1 &&& 63) :=
            hsub ⟨5, by decide⟩ hb
          have h6 : popcount7 ((maskBelow b (n + 1)).1 &&& 127) =
              popcount7 ((maskBelow b n).1 &&& 127) + popcount7 ((bitMask ⟨n, hn7⟩).1 &&& 127) :=
            hsub ⟨6, by decide⟩ hb
          have hadd_ite : ∀ (P : Prop) [Decidable P] (x y z : ℕ), x = y + z →
              (if P then x else 0) = (if P then y else 0) + (if P then z else 0) := by
            intro P _ x y z hxyz; split_ifs <;> omega
          simp only [clSignCnt]
          rw [hadd_ite _ _ _ _ h0, hadd_ite _ _ _ _ h1, hadd_ite _ _ _ _ h2,
            hadd_ite _ _ _ _ h3, hadd_ite _ _ _ _ h4, hadd_ite _ _ _ _ h5, hadd_ite _ _ _ _ h6]
          ring
        have hpar : clSignCnt (clXor a (maskBelow b n)).1 (bitMask ⟨n, hn7⟩).1 % 2 =
            clSignCnt a.1 (bitMask ⟨n, hn7⟩).1 % 2 := by
          rw [hxor_par, hmask0, add_zero]
        have hmod : ∀ x y : ℕ,
            (if x % 2 == 0 then (1 : ℤ) else -1) * (if y % 2 == 0 then (1 : ℤ) else -1) =
            if (x + y) % 2 == 0 then (1 : ℤ) else -1 := by
          intro x y
          have h := Nat.add_mod x y 2
          rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
            rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
            simp [hx, hy, h]
        unfold clSign
        rw [hadd, hpar]
        exact hmod _ _
      rw [hxor, ← Int.cast_mul, hsign]

private lemma prodL_comp {M : Type} [AddCommGroup M] [Module ℝ M]
    (L : LeftOctModule M) (a b : Fin 128) :
    prodL L a ∘ₗ prodL L b = (clSign a b : ℝ) • prodL L (clXor a b) := by
  have hm : maskBelow b 7 = b := by revert b; decide +kernel
  simpa [prodL, hm] using prodL_comp_prodLFrom L a b 7 (le_refl 7)

private def evalList {M : Type} [AddCommGroup M] [Module ℝ M]
    (L : LeftOctModule M) (l : List (Fin 128 × ℤ)) : M →ₗ[ℝ] M :=
  l.foldr (fun p acc => (p.2 : ℝ) • prodL L p.1 + acc) 0

private def insertCl (p : Fin 128 × ℤ) : List (Fin 128 × ℤ) → List (Fin 128 × ℤ)
  | [] => if p.2 == 0 then [] else [p]
  | q :: qs =>
      if p.1.1 < q.1.1 then
        if p.2 == 0 then q :: qs else p :: q :: qs
      else if p.1 == q.1 then
        if p.2 + q.2 == 0 then qs else (q.1, p.2 + q.2) :: qs
      else q :: insertCl p qs

private def normCl : List (Fin 128 × ℤ) → List (Fin 128 × ℤ)
  | [] => []
  | p :: ps => insertCl p (normCl ps)

private def mulSingleCl (a : Fin 128) (c : ℤ) (l : List (Fin 128 × ℤ)) : List (Fin 128 × ℤ) :=
  l.map (fun p => (clXor a p.1, c * clSign a p.1 * p.2))

private def mulCl (l₁ l₂ : List (Fin 128 × ℤ)) : List (Fin 128 × ℤ) :=
  l₁.foldr (fun p acc => mulSingleCl p.1 p.2 l₂ ++ acc) []

private lemma evalList_append {M : Type} [AddCommGroup M] [Module ℝ M]
    (L : LeftOctModule M) (l₁ l₂ : List (Fin 128 × ℤ)) :
    evalList L (l₁ ++ l₂) = evalList L l₁ + evalList L l₂ := by
  induction l₁ with
  | nil => simp [evalList]
  | cons p ps ih =>
    change (p.2 : ℝ) • prodL L p.1 + evalList L (ps ++ l₂) =
      ((p.2 : ℝ) • prodL L p.1 + evalList L ps) + evalList L l₂
    rw [ih, add_assoc]

private lemma evalList_insertCl {M : Type} [AddCommGroup M] [Module ℝ M]
    (L : LeftOctModule M) (p : Fin 128 × ℤ) (l : List (Fin 128 × ℤ)) :
    evalList L (insertCl p l) = (p.2 : ℝ) • prodL L p.1 + evalList L l := by
  induction l with
  | nil =>
    simp only [insertCl]
    by_cases hp : p.2 = 0
    · simp [hp, evalList]
    · simp [hp, evalList]
  | cons q qs ih =>
    simp only [insertCl]
    by_cases hlt : p.1.1 < q.1.1
    · simp only [hlt, ↓reduceIte]
      by_cases hp : p.2 = 0
      · simp [hp, evalList]
      · simp [hp, evalList]
    · simp only [hlt, ↓reduceIte]
      by_cases heq : p.1 = q.1
      · simp only [heq, beq_self_eq_true, ↓reduceIte]
        by_cases hsum : p.2 + q.2 = 0
        · simp only [hsum, beq_self_eq_true, ↓reduceIte]
          change evalList L qs = (p.2 : ℝ) • prodL L q.1 + ((q.2 : ℝ) • prodL L q.1 + evalList L qs)
          rw [← add_assoc, ← add_smul, ← Int.cast_add, hsum, Int.cast_zero, zero_smul, zero_add]
        · simp only [beq_iff_eq, hsum, ↓reduceIte]
          change ((p.2 + q.2 : ℤ) : ℝ) • prodL L q.1 + evalList L qs =
            (p.2 : ℝ) • prodL L q.1 + ((q.2 : ℝ) • prodL L q.1 + evalList L qs)
          rw [← add_assoc, ← add_smul, Int.cast_add]
      · simp only [beq_iff_eq, heq, ↓reduceIte]
        change (q.2 : ℝ) • prodL L q.1 + evalList L (insertCl p qs) =
          (p.2 : ℝ) • prodL L p.1 + ((q.2 : ℝ) • prodL L q.1 + evalList L qs)
        rw [ih]; abel

private lemma evalList_normCl {M : Type} [AddCommGroup M] [Module ℝ M]
    (L : LeftOctModule M) (l : List (Fin 128 × ℤ)) :
    evalList L (normCl l) = evalList L l := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    change evalList L (insertCl p (normCl ps)) = (p.2 : ℝ) • prodL L p.1 + evalList L ps
    rw [evalList_insertCl, ih]

private lemma evalList_mulSingleCl {M : Type} [AddCommGroup M] [Module ℝ M]
    (L : LeftOctModule M) (a : Fin 128) (c : ℤ) (l : List (Fin 128 × ℤ)) :
    ((c : ℝ) • prodL L a) ∘ₗ evalList L l = evalList L (mulSingleCl a c l) := by
  induction l with
  | nil => simp [evalList, mulSingleCl]
  | cons p ps ih =>
    change ((c : ℝ) • prodL L a) ∘ₗ ((p.2 : ℝ) • prodL L p.1 + evalList L ps) =
      ((c * clSign a p.1 * p.2 : ℤ) : ℝ) • prodL L (clXor a p.1) + evalList L (mulSingleCl a c ps)
    rw [LinearMap.comp_add, ih, LinearMap.comp_smul, LinearMap.smul_comp, prodL_comp,
      smul_smul, smul_smul]
    congr 2; push_cast; ring

private lemma evalList_mulCl {M : Type} [AddCommGroup M] [Module ℝ M]
    (L : LeftOctModule M) (l₁ l₂ : List (Fin 128 × ℤ)) :
    evalList L l₁ ∘ₗ evalList L l₂ = evalList L (mulCl l₁ l₂) := by
  induction l₁ with
  | nil => simp [evalList, mulCl]
  | cons p ps ih =>
    change ((p.2 : ℝ) • prodL L p.1 + evalList L ps) ∘ₗ evalList L l₂ =
      evalList L (mulSingleCl p.1 p.2 l₂ ++ mulCl ps l₂)
    rw [LinearMap.add_comp, evalList_append, evalList_mulSingleCl, ih]

/-! ### Explicit 16-Term Projections `P0p`, `P0m` and Coordinate Decomposition -/

private def lP0p : List (Fin 128 × ℤ) :=
  [(0, 1), (11, -1), (22, -1), (29, -1), (39, 1), (44, -1), (49, -1), (58, -1),
   (69, -1), (78, 1), (83, -1), (88, -1), (98, -1), (105, 1), (116, -1), (127, -1)]

private def lP0m : List (Fin 128 × ℤ) :=
  [(0, 1), (11, 1), (22, 1), (29, -1), (39, 1), (44, 1), (49, 1), (58, -1),
   (69, 1), (78, 1), (83, -1), (88, 1), (98, 1), (105, 1), (116, -1), (127, 1)]

private def lL (i : Fin 8) : List (Fin 128 × ℤ) :=
  if h : i.1 = 0 then [(0, 1)] else [(bitMask ⟨i.1 - 1, by omega⟩, 1)]

private def lLconj (i : Fin 8) : List (Fin 128 × ℤ) :=
  if h : i.1 = 0 then [(0, 1)] else [(bitMask ⟨i.1 - 1, by omega⟩, -1)]

private lemma evalList_lL {M : Type} [AddCommGroup M] [Module ℝ M]
    (L : LeftOctModule M) (i : Fin 8) :
    evalList L (lL i) = LOp L i := by
  fin_cases i <;> simp [lL, evalList, prodL_zero, LOp_zero, prodL_bitMask]

private abbrev LConjOp {M : Type} [AddCommGroup M] [Module ℝ M]
    (L : LeftOctModule M) (i : Fin 8) : M →ₗ[ℝ] M :=
  evalList L (lLconj i)

private lemma LConjOp_eq {M : Type} [AddCommGroup M] [Module ℝ M]
    (L : LeftOctModule M) (i : Fin 8) :
    LConjOp L i = (if i = 0 then (1 : ℝ) else -1) • LOp L i := by
  fin_cases i <;> simp [LConjOp, lLconj, evalList, prodL_zero, LOp_zero, prodL_bitMask]

private noncomputable def P0p {M : Type} [AddCommGroup M] [Module ℝ M]
    (L : LeftOctModule M) : M →ₗ[ℝ] M :=
  (1 / 16 : ℝ) • evalList L lP0p

private noncomputable def P0m {M : Type} [AddCommGroup M] [Module ℝ M]
    (L : LeftOctModule M) : M →ₗ[ℝ] M :=
  (1 / 16 : ℝ) • evalList L lP0m

private noncomputable def coordP {M : Type} [AddCommGroup M] [Module ℝ M]
    (L : LeftOctModule M) (i : Fin 8) : M →ₗ[ℝ] M :=
  P0p L ∘ₗ LConjOp L i

private noncomputable def coordM {M : Type} [AddCommGroup M] [Module ℝ M]
    (L : LeftOctModule M) (i : Fin 8) : M →ₗ[ℝ] M :=
  P0m L ∘ₗ LConjOp L i

private lemma prodLFrom_mem_sub {M : Type} [AddCommGroup M] [Module ℝ M]
    {L : LeftOctModule M} {N : Submodule ℝ M} (hN : IsLeftOctSubmodule L N)
    (s : Fin 128) (n : ℕ) {x : M} (hx : x ∈ N) :
    prodLFrom L s n x ∈ N := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    simp only [prodLFrom]
    split_ifs with hn hbit
    · exact ih (hN (octBasis ⟨n + 1, by omega⟩) x hx)
    · exact ih hx
    · exact ih hx

private lemma evalList_mem_sub {M : Type} [AddCommGroup M] [Module ℝ M]
    {L : LeftOctModule M} {N : Submodule ℝ M} (hN : IsLeftOctSubmodule L N)
    (l : List (Fin 128 × ℤ)) {x : M} (hx : x ∈ N) :
    evalList L l x ∈ N := by
  induction l with
  | nil => exact N.zero_mem
  | cons p ps ih =>
    simp only [evalList, List.foldr_cons, LinearMap.add_apply, LinearMap.smul_apply]
    exact N.add_mem (N.smul_mem _ (prodLFrom_mem_sub hN p.1 7 hx)) ih

private lemma coordP_mem_sub {M : Type} [AddCommGroup M] [Module ℝ M]
    {L : LeftOctModule M} {N : Submodule ℝ M} (hN : IsLeftOctSubmodule L N)
    (i : Fin 8) {x : M} (hx : x ∈ N) : coordP L i x ∈ N :=
  N.smul_mem _ (evalList_mem_sub hN lP0p (evalList_mem_sub hN (lLconj i) hx))

private lemma coordM_mem_sub {M : Type} [AddCommGroup M] [Module ℝ M]
    {L : LeftOctModule M} {N : Submodule ℝ M} (hN : IsLeftOctSubmodule L N)
    (i : Fin 8) {x : M} (hx : x ∈ N) : coordM L i x ∈ N :=
  N.smul_mem _ (evalList_mem_sub hN lP0m (evalList_mem_sub hN (lLconj i) hx))

private lemma cl_id_P0p_assoc :
    ∀ (i j : Fin 8),
      normCl (mulCl (lL i) (mulCl (lL j) lP0p)) =
        normCl (mulSingleCl 0 (octBasisMul i j).1 (mulCl (lL (octBasisMul i j).2) lP0p)) := by
  decide +kernel

private lemma cl_id_P0m_conjAssoc :
    ∀ (i j : Fin 8),
      normCl (mulCl (lL j) (mulCl (lL i) lP0m)) =
        normCl (mulSingleCl 0 (octBasisMul i j).1 (mulCl (lL (octBasisMul i j).2) lP0m)) := by
  decide +kernel

private def lDecompStep (i : Fin 8) : List (Fin 128 × ℤ) :=
  normCl (normCl (mulCl (lL i) (mulCl lP0p (lLconj i))) ++ normCl (mulCl (lL i) (mulCl lP0m (lLconj i))))

private def lDecomp : List (Fin 128 × ℤ) :=
  (List.finRange 8).foldr (fun i acc => normCl (lDecompStep i ++ acc)) []

private lemma cl_id_decomp : lDecomp = [(0, 16)] := by
  decide +kernel

private lemma P0p_mem_assocL {M : Type} [AddCommGroup M] [Module ℝ M]
    (L : LeftOctModule M) (m : M) : P0p L m ∈ assocL L := by
  have hbasis : ∀ i j : Fin 8,
      LOp L i (LOp L j (P0p L m)) = L.lsmul (octMul (octBasis i) (octBasis j)) (P0p L m) := by
    intro i j
    rw [octMul_basis, map_smul, LinearMap.smul_apply]
    change (LOp L i ∘ₗ LOp L j ∘ₗ P0p L) m = ((octBasisMul i j).1 : ℝ) • (LOp L (octBasisMul i j).2 ∘ₗ P0p L) m
    unfold P0p
    rw [LinearMap.comp_smul, LinearMap.comp_smul, LinearMap.comp_smul,
      ← evalList_lL L i, ← evalList_lL L j, ← evalList_lL L (octBasisMul i j).2,
      evalList_mulCl, evalList_mulCl, evalList_mulCl]
    have heq : evalList L (mulCl (lL i) (mulCl (lL j) lP0p)) =
        ((octBasisMul i j).1 : ℝ) • evalList L (mulCl (lL (octBasisMul i j).2) lP0p) := by
      rw [← evalList_normCl, cl_id_P0p_assoc i j, evalList_normCl, ← evalList_mulSingleCl,
        prodL_zero, LinearMap.smul_comp, LinearMap.id_comp]
    rw [heq, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_comm]
  intro p q
  conv_lhs => rw [oct_eq_sum p, oct_eq_sum q]
  conv_rhs => rw [oct_eq_sum p, oct_eq_sum q]
  rw [octMul_sum_left]
  simp_rw [octMul_sum_right, octMul_smul_left, octMul_smul_right, smul_smul]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [smul_smul, mul_comm (q j) (p i), ← hbasis i j]

private lemma P0m_mem_conjAssocL {M : Type} [AddCommGroup M] [Module ℝ M]
    (L : LeftOctModule M) (m : M) : P0m L m ∈ conjAssocL L := by
  have hbasis : ∀ i j : Fin 8,
      LOp L j (LOp L i (P0m L m)) = L.lsmul (octMul (octBasis i) (octBasis j)) (P0m L m) := by
    intro i j
    rw [octMul_basis, map_smul, LinearMap.smul_apply]
    change (LOp L j ∘ₗ LOp L i ∘ₗ P0m L) m = ((octBasisMul i j).1 : ℝ) • (LOp L (octBasisMul i j).2 ∘ₗ P0m L) m
    unfold P0m
    rw [LinearMap.comp_smul, LinearMap.comp_smul, LinearMap.comp_smul,
      ← evalList_lL L i, ← evalList_lL L j, ← evalList_lL L (octBasisMul i j).2,
      evalList_mulCl, evalList_mulCl, evalList_mulCl]
    have heq : evalList L (mulCl (lL j) (mulCl (lL i) lP0m)) =
        ((octBasisMul i j).1 : ℝ) • evalList L (mulCl (lL (octBasisMul i j).2) lP0m) := by
      rw [← evalList_normCl, cl_id_P0m_conjAssoc i j, evalList_normCl, ← evalList_mulSingleCl,
        prodL_zero, LinearMap.smul_comp, LinearMap.id_comp]
    rw [heq, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_comm]
  intro p q
  conv_lhs => rw [oct_eq_sum p, oct_eq_sum q]
  conv_rhs => rw [oct_eq_sum p, oct_eq_sum q]
  rw [octMul_sum_left]
  simp_rw [octMul_sum_right, octMul_smul_left, octMul_smul_right, smul_smul]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [smul_smul, ← hbasis i j]

private lemma coordP_mem_assocL {M : Type} [AddCommGroup M] [Module ℝ M]
    (L : LeftOctModule M) (i : Fin 8) (m : M) : coordP L i m ∈ assocL L :=
  P0p_mem_assocL L _

private lemma coordM_mem_conjAssocL {M : Type} [AddCommGroup M] [Module ℝ M]
    (L : LeftOctModule M) (i : Fin 8) (m : M) : coordM L i m ∈ conjAssocL L :=
  P0m_mem_conjAssocL L _

private def octMaskApplyAssoc (s : Fin 128) : ℕ → Fin 8 → ℤ × Fin 8
  | 0, j => (1, j)
  | k + 1, j =>
      if hk : k < 7 then
        if bitSet s ⟨k, hk⟩ then
          let m := octBasisMul ⟨k + 1, by omega⟩ j
          let r := octMaskApplyAssoc s k m.2
          (m.1 * r.1, r.2)
        else octMaskApplyAssoc s k j
      else octMaskApplyAssoc s k j

private def octMaskApplyConj (s : Fin 128) : ℕ → Fin 8 → ℤ × Fin 8
  | 0, j => (1, j)
  | k + 1, j =>
      if hk : k < 7 then
        if bitSet s ⟨k, hk⟩ then
          let m := octBasisMul j ⟨k + 1, by omega⟩
          let r := octMaskApplyConj s k m.2
          (m.1 * r.1, r.2)
        else octMaskApplyConj s k j
      else octMaskApplyConj s k j

private lemma prodLFrom_apply_assocL {M : Type} [AddCommGroup M] [Module ℝ M]
    {L : LeftOctModule M} {u : M} (hu : u ∈ assocL L) (s : Fin 128) (n : ℕ) (j : Fin 8) :
    prodLFrom L s n (LOp L j u) =
      ((octMaskApplyAssoc s n j).1 : ℝ) • LOp L (octMaskApplyAssoc s n j).2 u := by
  induction n generalizing j with
  | zero => simp [prodLFrom, octMaskApplyAssoc]
  | succ n ih =>
    simp only [prodLFrom, octMaskApplyAssoc]
    split_ifs with hn hbit
    · simp only [LinearMap.comp_apply]
      have h1 : LOp L ⟨n + 1, by omega⟩ (LOp L j u) =
          ((octBasisMul ⟨n + 1, by omega⟩ j).1 : ℝ) • LOp L (octBasisMul ⟨n + 1, by omega⟩ j).2 u := by
        rw [← hu (octBasis ⟨n + 1, by omega⟩) (octBasis j), octMul_basis, map_smul, LinearMap.smul_apply]
      rw [h1, map_smul, ih, smul_smul, Int.cast_mul]
    · exact ih j
    · exact ih j

private lemma prodLFrom_apply_conjAssocL {M : Type} [AddCommGroup M] [Module ℝ M]
    {L : LeftOctModule M} {v : M} (hv : v ∈ conjAssocL L) (s : Fin 128) (n : ℕ) (j : Fin 8) :
    prodLFrom L s n (LOp L j v) =
      ((octMaskApplyConj s n j).1 : ℝ) • LOp L (octMaskApplyConj s n j).2 v := by
  induction n generalizing j with
  | zero => simp [prodLFrom, octMaskApplyConj]
  | succ n ih =>
    simp only [prodLFrom, octMaskApplyConj]
    split_ifs with hn hbit
    · simp only [LinearMap.comp_apply]
      have h1 : LOp L ⟨n + 1, by omega⟩ (LOp L j v) =
          ((octBasisMul j ⟨n + 1, by omega⟩).1 : ℝ) • LOp L (octBasisMul j ⟨n + 1, by omega⟩).2 v := by
        rw [← hv (octBasis j) (octBasis ⟨n + 1, by omega⟩), octMul_basis, map_smul, LinearMap.smul_apply]
      rw [h1, map_smul, ih, smul_smul, Int.cast_mul]
    · exact ih j
    · exact ih j

private lemma evalList_apply_assocL {M : Type} [AddCommGroup M] [Module ℝ M]
    {L : LeftOctModule M} {u : M} (hu : u ∈ assocL L) (r : Fin 8) (l : List (Fin 128 × ℤ)) :
    evalList L l (LOp L r u) =
      ∑ k : Fin 8, ((l.foldr (fun p acc =>
        if (octMaskApplyAssoc p.1 7 r).2 = k then p.2 * (octMaskApplyAssoc p.1 7 r).1 + acc else acc) 0 : ℤ) : ℝ) • LOp L k u := by
  induction l with
  | nil => simp [evalList]
  | cons p ps ih =>
    change (p.2 : ℝ) • prodL L p.1 (LOp L r u) + evalList L ps (LOp L r u) = _
    rw [ih, prodL, prodLFrom_apply_assocL hu p.1 7 r, smul_smul]
    have hsingle : ((p.2 : ℝ) * ((octMaskApplyAssoc p.1 7 r).1 : ℝ)) • LOp L (octMaskApplyAssoc p.1 7 r).2 u =
        ∑ k : Fin 8, ((if (octMaskApplyAssoc p.1 7 r).2 = k then p.2 * (octMaskApplyAssoc p.1 7 r).1 else 0 : ℤ) : ℝ) • LOp L k u := by
      rw [Finset.sum_eq_single (octMaskApplyAssoc p.1 7 r).2]
      · simp [Int.cast_mul]
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    conv_lhs => rw [hsingle]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _
    simp only [List.foldr_cons]
    split_ifs <;> simp [add_smul]

private lemma evalList_apply_conjAssocL {M : Type} [AddCommGroup M] [Module ℝ M]
    {L : LeftOctModule M} {v : M} (hv : v ∈ conjAssocL L) (r : Fin 8) (l : List (Fin 128 × ℤ)) :
    evalList L l (LOp L r v) =
      ∑ k : Fin 8, ((l.foldr (fun p acc =>
        if (octMaskApplyConj p.1 7 r).2 = k then p.2 * (octMaskApplyConj p.1 7 r).1 + acc else acc) 0 : ℤ) : ℝ) • LOp L k v := by
  induction l with
  | nil => simp [evalList]
  | cons p ps ih =>
    change (p.2 : ℝ) • prodL L p.1 (LOp L r v) + evalList L ps (LOp L r v) = _
    rw [ih, prodL, prodLFrom_apply_conjAssocL hv p.1 7 r, smul_smul]
    have hsingle : ((p.2 : ℝ) * ((octMaskApplyConj p.1 7 r).1 : ℝ)) • LOp L (octMaskApplyConj p.1 7 r).2 v =
        ∑ k : Fin 8, ((if (octMaskApplyConj p.1 7 r).2 = k then p.2 * (octMaskApplyConj p.1 7 r).1 else 0 : ℤ) : ℝ) • LOp L k v := by
      rw [Finset.sum_eq_single (octMaskApplyConj p.1 7 r).2]
      · simp [Int.cast_mul]
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    conv_lhs => rw [hsingle]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _
    simp only [List.foldr_cons]
    split_ifs <;> simp [add_smul]

private lemma lP0p_assoc_coeff :
    ∀ r k : Fin 8,
      lP0p.foldr (fun p acc =>
        if (octMaskApplyAssoc p.1 7 r).2 = k then p.2 * (octMaskApplyAssoc p.1 7 r).1 + acc else acc) 0 =
      if r = 0 ∧ k = 0 then 16 else 0 := by
  decide +kernel

private lemma lP0m_assoc_coeff :
    ∀ r k : Fin 8,
      lP0m.foldr (fun p acc =>
        if (octMaskApplyAssoc p.1 7 r).2 = k then p.2 * (octMaskApplyAssoc p.1 7 r).1 + acc else acc) 0 = 0 := by
  decide +kernel

private lemma lP0p_conj_coeff :
    ∀ r k : Fin 8,
      lP0p.foldr (fun p acc =>
        if (octMaskApplyConj p.1 7 r).2 = k then p.2 * (octMaskApplyConj p.1 7 r).1 + acc else acc) 0 = 0 := by
  decide +kernel

private lemma lP0m_conj_coeff :
    ∀ r k : Fin 8,
      lP0m.foldr (fun p acc =>
        if (octMaskApplyConj p.1 7 r).2 = k then p.2 * (octMaskApplyConj p.1 7 r).1 + acc else acc) 0 =
      if r = 0 ∧ k = 0 then 16 else 0 := by
  decide +kernel

private lemma P0p_LOp_assoc {M : Type} [AddCommGroup M] [Module ℝ M]
    {L : LeftOctModule M} (r : Fin 8) {u : M} (hu : u ∈ assocL L) :
    P0p L (LOp L r u) = if r = 0 then u else 0 := by
  unfold P0p
  rw [LinearMap.smul_apply, evalList_apply_assocL hu r lP0p]
  simp_rw [lP0p_assoc_coeff]
  by_cases hr : r = 0
  · subst hr
    rw [Finset.sum_eq_single (0 : Fin 8)]
    · simp [LOp_zero, smul_smul]
    · intro k _ hk; simp [hk]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · simp [hr]

private lemma P0m_LOp_assoc {M : Type} [AddCommGroup M] [Module ℝ M]
    {L : LeftOctModule M} (r : Fin 8) {u : M} (hu : u ∈ assocL L) :
    P0m L (LOp L r u) = 0 := by
  unfold P0m
  rw [LinearMap.smul_apply, evalList_apply_assocL hu r lP0m]
  simp_rw [lP0m_assoc_coeff]
  simp

private lemma P0p_LOp_conj {M : Type} [AddCommGroup M] [Module ℝ M]
    {L : LeftOctModule M} (r : Fin 8) {v : M} (hv : v ∈ conjAssocL L) :
    P0p L (LOp L r v) = 0 := by
  unfold P0p
  rw [LinearMap.smul_apply, evalList_apply_conjAssocL hv r lP0p]
  simp_rw [lP0p_conj_coeff]
  simp

private lemma P0m_LOp_conj {M : Type} [AddCommGroup M] [Module ℝ M]
    {L : LeftOctModule M} (r : Fin 8) {v : M} (hv : v ∈ conjAssocL L) :
    P0m L (LOp L r v) = if r = 0 then v else 0 := by
  unfold P0m
  rw [LinearMap.smul_apply, evalList_apply_conjAssocL hv r lP0m]
  simp_rw [lP0m_conj_coeff]
  by_cases hr : r = 0
  · subst hr
    rw [Finset.sum_eq_single (0 : Fin 8)]
    · simp [LOp_zero, smul_smul]
    · intro k _ hk; simp [hk]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · simp [hr]

private lemma decomp_id {M : Type} [AddCommGroup M] [Module ℝ M]
    (L : LeftOctModule M) (m : M) :
    m = (∑ i : Fin 8, LOp L i (coordP L i m)) + (∑ i : Fin 8, LOp L i (coordM L i m)) := by
  have hop : (∑ i : Fin 8, (LOp L i ∘ₗ coordP L i + LOp L i ∘ₗ coordM L i)) = LinearMap.id := by
    have hsum_fold : ∀ l : List (Fin 8),
        (l.map (fun i => LOp L i ∘ₗ coordP L i + LOp L i ∘ₗ coordM L i)).sum =
        (1 / 16 : ℝ) • evalList L (l.foldr (fun i acc => normCl (lDecompStep i ++ acc)) []) := by
      intro l
      induction l with
      | nil => simp [evalList]
      | cons i is ih =>
        simp only [List.map_cons, List.sum_cons, List.foldr_cons, ih]
        rw [evalList_normCl, evalList_append, smul_add]
        congr 1
        unfold lDecompStep coordP coordM P0p P0m LConjOp
        rw [evalList_normCl, evalList_append, evalList_normCl, evalList_normCl, smul_add,
          LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_smul,
          ← evalList_lL L i, evalList_mulCl, evalList_mulCl, evalList_mulCl, evalList_mulCl]
    have hfin : (∑ i : Fin 8, (LOp L i ∘ₗ coordP L i + LOp L i ∘ₗ coordM L i)) =
        ((List.finRange 8).map (fun i => LOp L i ∘ₗ coordP L i + LOp L i ∘ₗ coordM L i)).sum := by
      rw [← Fin.sum_univ_def]
    rw [hfin, hsum_fold (List.finRange 8)]
    change (1 / 16 : ℝ) • evalList L lDecomp = LinearMap.id
    rw [cl_id_decomp]
    simp [evalList, prodL_zero, smul_smul]
  have hm := congrArg (fun f : M →ₗ[ℝ] M => f m) hop
  simpa [Finset.sum_add_distrib] using hm.symm

private lemma octBasisMul_conj_eq_zero (i j : Fin 8) :
    ((octBasisMul i j).2 = 0 ↔ i = j) ∧
    (i = j → (if i = 0 then (1 : ℝ) else -1) * ((octBasisMul i j).1 : ℝ) = 1) := by
  fin_cases i <;> fin_cases j <;> simp [octBasisMul]

private lemma coordP_LOp_assoc {M : Type} [AddCommGroup M] [Module ℝ M]
    {L : LeftOctModule M} (i j : Fin 8) {u : M} (hu : u ∈ assocL L) :
    coordP L i (LOp L j u) = if i = j then u else 0 := by
  change P0p L (LConjOp L i (LOp L j u)) = _
  rw [LConjOp_eq, LinearMap.smul_apply, map_smul]
  have h1 : LOp L i (LOp L j u) = ((octBasisMul i j).1 : ℝ) • LOp L (octBasisMul i j).2 u := by
    rw [← hu (octBasis i) (octBasis j), octMul_basis, map_smul, LinearMap.smul_apply]
  rw [h1, map_smul, smul_smul, P0p_LOp_assoc _ hu]
  by_cases hij : i = j
  · subst hij
    have h2 := (octBasisMul_conj_eq_zero i i).1.mpr rfl
    have h3 := (octBasisMul_conj_eq_zero i i).2 rfl
    simp [h2, h3]
  · have h2 : (octBasisMul i j).2 ≠ 0 := fun h => hij ((octBasisMul_conj_eq_zero i j).1.mp h)
    simp [hij, h2]

private lemma coordM_LOp_conj {M : Type} [AddCommGroup M] [Module ℝ M]
    {L : LeftOctModule M} (i j : Fin 8) {v : M} (hv : v ∈ conjAssocL L) :
    coordM L i (LOp L j v) = if i = j then v else 0 := by
  change P0m L (LConjOp L i (LOp L j v)) = _
  rw [LConjOp_eq, LinearMap.smul_apply, map_smul]
  have h1 : LOp L i (LOp L j v) = ((octBasisMul j i).1 : ℝ) • LOp L (octBasisMul j i).2 v := by
    rw [← hv (octBasis j) (octBasis i), octMul_basis, map_smul, LinearMap.smul_apply]
  rw [h1, map_smul, smul_smul, P0m_LOp_conj _ hv]
  by_cases hij : i = j
  · subst hij
    have h2 := (octBasisMul_conj_eq_zero i i).1.mpr rfl
    have h3 := (octBasisMul_conj_eq_zero i i).2 rfl
    simp [h2, h3]
  · have h2 : (octBasisMul j i).2 ≠ 0 := fun h => hij ((octBasisMul_conj_eq_zero j i).1.mp h).symm
    simp [hij, h2]

private lemma coordP_LOp_conj {M : Type} [AddCommGroup M] [Module ℝ M]
    {L : LeftOctModule M} (i j : Fin 8) {v : M} (hv : v ∈ conjAssocL L) :
    coordP L i (LOp L j v) = 0 := by
  change P0p L (LConjOp L i (LOp L j v)) = 0
  rw [LConjOp_eq, LinearMap.smul_apply, map_smul]
  have h1 : LOp L i (LOp L j v) = ((octBasisMul j i).1 : ℝ) • LOp L (octBasisMul j i).2 v := by
    rw [← hv (octBasis j) (octBasis i), octMul_basis, map_smul, LinearMap.smul_apply]
  rw [h1, map_smul, P0p_LOp_conj _ hv, smul_zero, smul_zero]

private lemma coordM_LOp_assoc {M : Type} [AddCommGroup M] [Module ℝ M]
    {L : LeftOctModule M} (i j : Fin 8) {u : M} (hu : u ∈ assocL L) :
    coordM L i (LOp L j u) = 0 := by
  change P0m L (LConjOp L i (LOp L j u)) = 0
  rw [LConjOp_eq, LinearMap.smul_apply, map_smul]
  have h1 : LOp L i (LOp L j u) = ((octBasisMul i j).1 : ℝ) • LOp L (octBasisMul i j).2 u := by
    rw [← hu (octBasis i) (octBasis j), octMul_basis, map_smul, LinearMap.smul_apply]
  rw [h1, map_smul, P0m_LOp_assoc _ hu, smul_zero, smul_zero]

private lemma coordP_lsmul_assoc {M : Type} [AddCommGroup M] [Module ℝ M]
    {L : LeftOctModule M} (p : Octonion) {u : M} (hu : u ∈ assocL L) (i : Fin 8) :
    coordP L i (L.lsmul p u) = p i • u := by
  conv_lhs => rw [oct_eq_sum p]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  have hterm : ∀ j : Fin 8, coordP L i (LOp L j u) = if i = j then u else 0 :=
    fun j => coordP_LOp_assoc i j hu
  simp_rw [hterm]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma coordM_lsmul_assoc {M : Type} [AddCommGroup M] [Module ℝ M]
    {L : LeftOctModule M} (p : Octonion) {u : M} (hu : u ∈ assocL L) (i : Fin 8) :
    coordM L i (L.lsmul p u) = 0 := by
  conv_lhs => rw [oct_eq_sum p]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  apply Finset.sum_eq_zero; intro j _
  rw [coordM_LOp_assoc i j hu, smul_zero]

private lemma coordM_lsmul_conj {M : Type} [AddCommGroup M] [Module ℝ M]
    {L : LeftOctModule M} (p : Octonion) {v : M} (hv : v ∈ conjAssocL L) (i : Fin 8) :
    coordM L i (L.lsmul p v) = p i • v := by
  conv_lhs => rw [oct_eq_sum p]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  have hterm : ∀ j : Fin 8, coordM L i (LOp L j v) = if i = j then v else 0 :=
    fun j => coordM_LOp_conj i j hv
  simp_rw [hterm]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma coordP_lsmul_conj {M : Type} [AddCommGroup M] [Module ℝ M]
    {L : LeftOctModule M} (p : Octonion) {v : M} (hv : v ∈ conjAssocL L) (i : Fin 8) :
    coordP L i (L.lsmul p v) = 0 := by
  conv_lhs => rw [oct_eq_sum p]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  apply Finset.sum_eq_zero; intro j _
  rw [coordP_LOp_conj i j hv, smul_zero]

/-! ### Part 2: Submodule Decomposition, Cyclic Submodules, and Huo–Li–Ren Conjecture 4.18 -/

/-- Left `𝕆`-submodule `𝕆·U ⊕ 𝕆·V` associated to subspaces `U ≤ assocL L`, `V ≤ conjAssocL L`. -/
private noncomputable def octSpan {M : Type} [AddCommGroup M] [Module ℝ M]
    (L : LeftOctModule M) (U V : Submodule ℝ M) : Submodule ℝ M where
  carrier := { m : M | (∀ i : Fin 8, coordP L i m ∈ U) ∧ (∀ i : Fin 8, coordM L i m ∈ V) }
  add_mem' ha hb := ⟨fun i => by rw [map_add]; exact U.add_mem (ha.1 i) (hb.1 i),
    fun i => by rw [map_add]; exact V.add_mem (ha.2 i) (hb.2 i)⟩
  zero_mem' := ⟨fun _ => by rw [map_zero]; exact U.zero_mem,
    fun _ => by rw [map_zero]; exact V.zero_mem⟩
  smul_mem' c x hx := ⟨fun i => by rw [map_smul]; exact U.smul_mem c (hx.1 i),
    fun i => by rw [map_smul]; exact V.smul_mem c (hx.2 i)⟩

private lemma octSpan_isLeftOctSubmodule {M : Type} [AddCommGroup M] [Module ℝ M]
    (L : LeftOctModule M) {U V : Submodule ℝ M}
    (hU : U ≤ assocL L) (hV : V ≤ conjAssocL L) :
    IsLeftOctSubmodule L (octSpan L U V) := by
  intro p m hm
  have hlm : L.lsmul p m =
      (∑ j : Fin 8, L.lsmul p (LOp L j (coordP L j m))) +
      (∑ j : Fin 8, L.lsmul p (LOp L j (coordM L j m))) := by
    conv_lhs => rw [decomp_id L m]
    rw [map_add, map_sum, map_sum]
  rw [hlm]
  constructor
  · intro i
    rw [map_add, map_sum, map_sum]
    apply U.add_mem
    · apply U.sum_mem; intro j _
      have hu : coordP L j m ∈ assocL L := hU (hm.1 j)
      rw [← hu p (octBasis j), coordP_lsmul_assoc _ hu i]
      exact U.smul_mem _ (hm.1 j)
    · apply U.sum_mem; intro j _
      have hv : coordM L j m ∈ conjAssocL L := hV (hm.2 j)
      rw [← hv (octBasis j) p, coordP_lsmul_conj _ hv i]
      exact U.zero_mem
  · intro i
    rw [map_add, map_sum, map_sum]
    apply V.add_mem
    · apply V.sum_mem; intro j _
      have hu : coordP L j m ∈ assocL L := hU (hm.1 j)
      rw [← hu p (octBasis j), coordM_lsmul_assoc _ hu i]
      exact V.zero_mem
    · apply V.sum_mem; intro j _
      have hv : coordM L j m ∈ conjAssocL L := hV (hm.2 j)
      rw [← hv (octBasis j) p, coordM_lsmul_conj _ hv i]
      exact V.smul_mem _ (hm.2 j)

private lemma cyclicSubmodule_isLeftOctSubmodule {M : Type} [AddCommGroup M] [Module ℝ M]
    (L : LeftOctModule M) (m : M) :
    IsLeftOctSubmodule L (cyclicSubmodule L m) :=
  fun p y hy => Submodule.mem_sInf.mpr (fun N hN => hN.2 p y (Submodule.mem_sInf.mp hy N hN))

private lemma mem_cyclicSubmodule_self {M : Type} [AddCommGroup M] [Module ℝ M]
    (L : LeftOctModule M) (m : M) : m ∈ cyclicSubmodule L m :=
  Submodule.mem_sInf.mpr (fun _ hN => hN.1)

/-- For any `m ∈ M`, `⟨m⟩_𝕆 = octSpan L U_m V_m` where `U_m = span {coordP i m}`, `V_m = span {coordM i m}`. -/
private lemma cyclicSubmodule_eq_octSpan {M : Type} [AddCommGroup M] [Module ℝ M]
    (L : LeftOctModule M) (m : M) :
    cyclicSubmodule L m =
      octSpan L
        (Submodule.span ℝ (Set.range (fun i : Fin 8 => coordP L i m)))
        (Submodule.span ℝ (Set.range (fun i : Fin 8 => coordM L i m))) := by
  set U := Submodule.span ℝ (Set.range (fun i : Fin 8 => coordP L i m))
  set V := Submodule.span ℝ (Set.range (fun i : Fin 8 => coordM L i m))
  have hU : U ≤ assocL L := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact coordP_mem_assocL L i m)
  have hV : V ≤ conjAssocL L := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact coordM_mem_conjAssocL L i m)
  apply le_antisymm
  · refine sInf_le ⟨⟨fun i => Submodule.subset_span ⟨i, rfl⟩, fun i => Submodule.subset_span ⟨i, rfl⟩⟩,
      octSpan_isLeftOctSubmodule L hU hV⟩
  · intro x hx
    rw [decomp_id L x]
    have hsub := cyclicSubmodule_isLeftOctSubmodule L m
    have hU_sub : U ≤ cyclicSubmodule L m :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact coordP_mem_sub hsub i (mem_cyclicSubmodule_self L m))
    have hV_sub : V ≤ cyclicSubmodule L m :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact coordM_mem_sub hsub i (mem_cyclicSubmodule_self L m))
    refine (cyclicSubmodule L m).add_mem ?_ ?_
    · exact (cyclicSubmodule L m).sum_mem (fun i _ => hsub (octBasis i) _ (hU_sub (hx.1 i)))
    · exact (cyclicSubmodule L m).sum_mem (fun i _ => hsub (octBasis i) _ (hV_sub (hx.2 i)))

/-- Isomorphism `octSpan L U V ≅ stdLeftOctModule n k` for finite-dimensional `U ≤ assocL L`, `V ≤ conjAssocL L`. -/
private noncomputable def octSpan_iso_std {M : Type} [AddCommGroup M] [Module ℝ M]
    (L : LeftOctModule M) {U V : Submodule ℝ M}
    (hU : U ≤ assocL L) (hV : V ≤ conjAssocL L)
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] :
    LeftOctIso
      (subLeftOctModule L (octSpan L U V) (octSpan_isLeftOctSubmodule L hU hV))
      (stdLeftOctModule (Module.finrank ℝ U) (Module.finrank ℝ V)) := by
  let bU := Module.finBasis ℝ U
  let bV := Module.finBasis ℝ V
  let n := Module.finrank ℝ U
  let k := Module.finrank ℝ V
  let toFun : octSpan L U V → (Fin n → Octonion) × (Fin k → Octonion) := fun x =>
    (fun i r => bU.repr ⟨coordP L r x.1, x.2.1 r⟩ i,
     fun j r => (if r = 0 then (1 : ℝ) else -1) * bV.repr ⟨coordM L r x.1, x.2.2 r⟩ j)
  let invFun : (Fin n → Octonion) × (Fin k → Octonion) → octSpan L U V := fun pq =>
    ⟨(∑ i : Fin n, L.lsmul (pq.1 i) (bU i).1) + (∑ j : Fin k, L.lsmul (octConj (pq.2 j)) (bV j).1), by
      constructor
      · intro r
        rw [map_add, map_sum, map_sum]
        apply U.add_mem
        · apply U.sum_mem; intro i _
          rw [coordP_lsmul_assoc _ (hU (bU i).2) r]
          exact U.smul_mem _ (bU i).2
        · apply U.sum_mem; intro j _
          rw [coordP_lsmul_conj _ (hV (bV j).2) r]
          exact U.zero_mem
      · intro r
        rw [map_add, map_sum, map_sum]
        apply V.add_mem
        · apply V.sum_mem; intro i _
          rw [coordM_lsmul_assoc _ (hU (bU i).2) r]
          exact V.zero_mem
        · apply V.sum_mem; intro j _
          rw [coordM_lsmul_conj _ (hV (bV j).2) r]
          exact V.smul_mem _ (bV j).2⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    apply Subtype.ext
    dsimp only [invFun, toFun]
    have h1 : ∑ i : Fin n, L.lsmul (fun r => bU.repr ⟨coordP L r x.1, x.2.1 r⟩ i) (bU i).1 =
        ∑ r : Fin 8, LOp L r (coordP L r x.1) := by
      have hterm : ∀ i : Fin n,
          L.lsmul (fun r => bU.repr ⟨coordP L r x.1, x.2.1 r⟩ i) (bU i).1 =
            ∑ r : Fin 8, (bU.repr ⟨coordP L r x.1, x.2.1 r⟩ i) • LOp L r (bU i).1 := by
        intro i
        conv_lhs => rw [oct_eq_sum (fun r => bU.repr ⟨coordP L r x.1, x.2.1 r⟩ i)]
        simp [map_sum, map_smul]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r _
      have hsum_u : ∑ i : Fin n, (bU.repr ⟨coordP L r x.1, x.2.1 r⟩ i) • (bU i).1 = coordP L r x.1 := by
        have h := congrArg Subtype.val (bU.sum_repr ⟨coordP L r x.1, x.2.1 r⟩)
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at h
        exact h
      conv_rhs => rw [← hsum_u]
      rw [map_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [map_smul]
    have h2 : ∑ j : Fin k, L.lsmul (octConj (fun r => (if r = 0 then (1 : ℝ) else -1) * bV.repr ⟨coordM L r x.1, x.2.2 r⟩ j)) (bV j).1 =
        ∑ r : Fin 8, LOp L r (coordM L r x.1) := by
      have hconj_eq : ∀ j : Fin k,
          octConj (fun r => (if r = 0 then (1 : ℝ) else -1) * bV.repr ⟨coordM L r x.1, x.2.2 r⟩ j) =
            fun r => bV.repr ⟨coordM L r x.1, x.2.2 r⟩ j := by
        intro j; funext r
        by_cases hr : r = 0
        · subst hr; simp [octConj]
        · simp [octConj, hr]
      simp_rw [hconj_eq]
      have hterm : ∀ j : Fin k,
          L.lsmul (fun r => bV.repr ⟨coordM L r x.1, x.2.2 r⟩ j) (bV j).1 =
            ∑ r : Fin 8, (bV.repr ⟨coordM L r x.1, x.2.2 r⟩ j) • LOp L r (bV j).1 := by
        intro j
        conv_lhs => rw [oct_eq_sum (fun r => bV.repr ⟨coordM L r x.1, x.2.2 r⟩ j)]
        simp [map_sum, map_smul]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r _
      have hsum_v : ∑ j : Fin k, (bV.repr ⟨coordM L r x.1, x.2.2 r⟩ j) • (bV j).1 = coordM L r x.1 := by
        have h := congrArg Subtype.val (bV.sum_repr ⟨coordM L r x.1, x.2.2 r⟩)
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at h
        exact h
      conv_rhs => rw [← hsum_v]
      rw [map_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [map_smul]
    rw [h1, h2, ← decomp_id L x.1]
  have hright : Function.RightInverse invFun toFun := by
    rintro ⟨p, q⟩
    apply Prod.ext
    · funext i r
      dsimp only [toFun]
      have hc : (⟨coordP L r (invFun (p, q)).1, (invFun (p, q)).2.1 r⟩ : U) =
          ∑ i' : Fin n, (p i' r) • bU i' := by
        apply Subtype.ext
        dsimp only [invFun]
        rw [map_add, map_sum, map_sum]
        have h1 : ∑ i' : Fin n, coordP L r (L.lsmul (p i') (bU i').1) =
            ∑ i' : Fin n, (p i' r) • (bU i').1 :=
          Finset.sum_congr rfl (fun i' _ => coordP_lsmul_assoc (p i') (hU (bU i').2) r)
        have h2 : ∑ j' : Fin k, coordP L r (L.lsmul (octConj (q j')) (bV j').1) = 0 :=
          Finset.sum_eq_zero (fun j' _ => coordP_lsmul_conj _ (hV (bV j').2) r)
        rw [h1, h2, add_zero]
        simp
      rw [hc, map_sum]
      simp only [map_smul, bU.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
      simp
    · funext j r
      dsimp only [toFun]
      have hc : (⟨coordM L r (invFun (p, q)).1, (invFun (p, q)).2.2 r⟩ : V) =
          ∑ j' : Fin k, (octConj (q j') r) • bV j' := by
        apply Subtype.ext
        dsimp only [invFun]
        rw [map_add, map_sum, map_sum]
        have h1 : ∑ i' : Fin n, coordM L r (L.lsmul (p i') (bU i').1) = 0 :=
          Finset.sum_eq_zero (fun i' _ => coordM_lsmul_assoc _ (hU (bU i').2) r)
        have h2 : ∑ j' : Fin k, coordM L r (L.lsmul (octConj (q j')) (bV j').1) =
            ∑ j' : Fin k, (octConj (q j') r) • (bV j').1 :=
          Finset.sum_congr rfl (fun j' _ => coordM_lsmul_conj _ (hV (bV j').2) r)
        rw [h1, h2, zero_add]
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
      rw [hc, map_sum]
      simp only [map_smul, bV.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, octConj]
      by_cases hr : r.1 = 0
      · have hr0 : r = 0 := Fin.ext hr
        simp [hr0]
      · have hr0 : r ≠ 0 := fun h => hr (by rw [h]; rfl)
        simp [hr, hr0]
  have hinv_smul : ∀ (a : Octonion) (pq : (Fin n → Octonion) × (Fin k → Octonion)),
      (subLeftOctModule L (octSpan L U V) (octSpan_isLeftOctSubmodule L hU hV)).lsmul a (invFun pq) =
        invFun ((stdLeftOctModule n k).lsmul a pq) := by
    intro a pq
    apply Subtype.ext
    dsimp only [subLeftOctModule, stdLeftOctModule, octLeftMod, octLeftLsmul, octLeftFun, octConjLeftMod, invFun,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_add, map_sum, map_sum]
    congr 1
    · apply Finset.sum_congr rfl; intro i _
      change L.lsmul a (L.lsmul (pq.1 i) (bU i).1) = L.lsmul (octMul a (pq.1 i)) (bU i).1
      exact (hU (bU i).2 a (pq.1 i)).symm
    · apply Finset.sum_congr rfl; intro j _
      change L.lsmul a (L.lsmul (octConj (pq.2 j)) (bV j).1) = L.lsmul (octConj (octMul (octConj a) (pq.2 j))) (bV j).1
      rw [octConj_mul, octConj_conj]
      exact (hV (bV j).2 (octConj (pq.2 j)) a).symm
  refine
    { toLinearEquiv :=
        { toFun := toFun
          invFun := invFun
          left_inv := hleft
          right_inv := hright
          map_add' := fun x y => by
            apply Prod.ext
            · funext i r
              have hsub : (⟨coordP L r (x + y).1, (x + y).2.1 r⟩ : U) =
                  ⟨coordP L r x.1, x.2.1 r⟩ + ⟨coordP L r y.1, y.2.1 r⟩ :=
                Subtype.ext (map_add (coordP L r) x.1 y.1)
              simp only [toFun, hsub, map_add, Finsupp.coe_add, Pi.add_apply, Prod.fst_add]
            · funext j r
              have hsub : (⟨coordM L r (x + y).1, (x + y).2.2 r⟩ : V) =
                  ⟨coordM L r x.1, x.2.2 r⟩ + ⟨coordM L r y.1, y.2.2 r⟩ :=
                Subtype.ext (map_add (coordM L r) x.1 y.1)
              simp only [toFun, hsub, map_add, Finsupp.coe_add, Pi.add_apply, Prod.snd_add]
              ring
          map_smul' := fun c x => by
            apply Prod.ext
            · funext i r
              have hsub : (⟨coordP L r (c • x).1, (c • x).2.1 r⟩ : U) =
                  c • ⟨coordP L r x.1, x.2.1 r⟩ :=
                Subtype.ext (map_smul (coordP L r) c x.1)
              simp only [toFun, hsub, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
                RingHom.id_apply, Prod.smul_fst]
            · funext j r
              have hsub : (⟨coordM L r (c • x).1, (c • x).2.2 r⟩ : V) =
                  c • ⟨coordM L r x.1, x.2.2 r⟩ :=
                Subtype.ext (map_smul (coordM L r) c x.1)
              simp only [toFun, hsub, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
                RingHom.id_apply, Prod.smul_snd]
              ring }
      map_lsmul := fun a x => by
        have := congrArg toFun (hinv_smul a (toFun x))
        rw [hleft x, hright] at this
        exact this }

private lemma oct_real {y : Octonion} (h : ∀ p q, octMul (octMul p q) y = octMul p (octMul q y)) :
    y = y 0 • octOne := by
  have a := congrFun (h (octBasis 2) (octBasis 3)) 6
  have b := congrFun (h (octBasis 1) (octBasis 3))
  have c := congrFun (h (octBasis 1) (octBasis 2))
  have := b 6; have := b 5; have := c 6; have := c 7; have := c 3; have := c 5
  clear b c h
  simp [octMul, octBasis] at *
  funext t; fin_cases t <;> simp [octOne] <;> linarith

private lemma oct_zero {y : Octonion} (h : ∀ p q, octMul (octMul p q) y = octMul q (octMul p y)) :
    y = 0 := by
  have a := congrFun (h (octBasis 1) (octBasis 2))
  have b := congrFun (h (octBasis 1) (octBasis 3))
  have c := congrFun (h (octBasis 1) (octBasis 5))
  have := a 4; have := a 2; have := a 1; have := b 1; have := a 0; have := c 1; have := c 0; have := b 0
  clear a b c h
  simp [octMul, octBasis] at *
  funext t; fin_cases t <;> simp <;> linarith

/-- Exact `assocL` and `conjAssocL` finranks of `stdLeftOctModule n k`. -/
private lemma finrank_std (n k : ℕ) :
    Module.finrank ℝ (assocL (stdLeftOctModule n k)) = n ∧
      Module.finrank ℝ (conjAssocL (stdLeftOctModule n k)) = k := by
  have hc : ∀ p q : Octonion, octConj (octMul (octConj q) (octConj p)) = octMul p q := fun p q => by
    rw [octConj_mul, octConj_conj, octConj_conj]
  constructor
  · let e := (LinearMap.inl ℝ _ (Fin k → Octonion)).comp
      (LinearMap.pi fun i : Fin n => (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i).smulRight octOne)
    have he : Function.Injective e := fun f g h => funext fun i => by
      simpa [e, octOne] using congrFun (congrFun (congrArg Prod.fst h) i) 0
    rw [show assocL (stdLeftOctModule n k) = LinearMap.range e from ?_, LinearMap.finrank_range_of_inj he,
      Module.finrank_fin_fun]
    ext x; constructor
    · intro hx
      refine ⟨fun i => x.1 i 0, Prod.ext (funext fun i => (oct_real fun p q => congrFun (congrArg Prod.fst (hx p q)) i).symm)
        (funext fun j => (oct_zero fun p q => ?_).symm)⟩
      simpa [hc, octConj_conj, octConjLeftMod, octLeftMod, octLeftLsmul, octLeftFun] using
        congrFun (congrArg Prod.snd (hx (octConj q) (octConj p))) j
    · rintro ⟨f, rfl⟩ p q
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
        simp [e, octLeftMod, octLeftLsmul, octLeftFun, octConjLeftMod, octMul_smul_right, octMul_one_right, octMul_zero_right]
  · let e := (LinearMap.inr ℝ (Fin n → Octonion) _).comp
      (LinearMap.pi fun i : Fin k => (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i).smulRight octOne)
    have he : Function.Injective e := fun f g h => funext fun i => by
      simpa [e, octOne] using congrFun (congrFun (congrArg Prod.snd h) i) 0
    rw [show conjAssocL (stdLeftOctModule n k) = LinearMap.range e from ?_, LinearMap.finrank_range_of_inj he,
      Module.finrank_fin_fun]
    ext x; constructor
    · intro hx
      refine ⟨fun i => x.2 i 0, Prod.ext (funext fun i => (oct_zero fun p q => congrFun (congrArg Prod.fst (hx p q)) i).symm)
        (funext fun j => (oct_real fun p q => ?_).symm)⟩
      simpa [hc, octConj_conj, octConjLeftMod, octLeftMod, octLeftLsmul, octLeftFun] using
        congrFun (congrArg Prod.snd (hx (octConj q) (octConj p))) j
    · rintro ⟨f, rfl⟩ p q
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
        simp [e, octLeftMod, octLeftLsmul, octLeftFun, octConjLeftMod, octMul_smul_right, octMul_one_right,
          octMul_zero_right, octConj_mul]

private lemma iso_std {M : Type} [AddCommGroup M] [Module ℝ M] {LM : LeftOctModule M} {n k : ℕ}
    (φ : LeftOctIso LM (stdLeftOctModule n k)) :
    Module.finrank ℝ (assocL LM) = n ∧ Module.finrank ℝ (conjAssocL LM) = k := by
  have key : ∀ (S : Submodule ℝ M) (T : Submodule ℝ ((Fin n → Octonion) × (Fin k → Octonion))),
      (∀ y, φ.toLinearEquiv.symm y ∈ S ↔ y ∈ T) → Module.finrank ℝ S = Module.finrank ℝ T := fun S T h =>
    (φ.toLinearEquiv.ofSubmodules S T (by ext y; simp [Submodule.mem_map_equiv, h])).finrank_eq
  refine ⟨(key _ _ ?_).trans (finrank_std n k).1, (key _ _ ?_).trans (finrank_std n k).2⟩ <;>
    intro y <;> constructor <;> intro h p q
  all_goals first
    | simpa [φ.map_lsmul] using congrArg φ.toLinearEquiv (h p q)
    | exact φ.toLinearEquiv.injective (by simp only [φ.map_lsmul, LinearEquiv.apply_symm_apply, h p q])

/-- Transfer `LeftOctIso` across equality of submodules. -/
private noncomputable def subLeftOctModule_iso_of_eq {M : Type} [AddCommGroup M] [Module ℝ M]
    (L : LeftOctModule M) {N₁ N₂ : Submodule ℝ M} (hN₁ : IsLeftOctSubmodule L N₁)
    (hN₂ : IsLeftOctSubmodule L N₂) (heq : N₁ = N₂) :
    LeftOctIso (subLeftOctModule L N₁ hN₁) (subLeftOctModule L N₂ hN₂) :=
  { toLinearEquiv := LinearEquiv.ofEq N₁ N₂ heq
    map_lsmul := fun _ _ => rfl }

private noncomputable def leftOctIso_trans {M N K : Type} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] [AddCommGroup K] [Module ℝ K]
    {LM : LeftOctModule M} {LN : LeftOctModule N} {LK : LeftOctModule K}
    (φ : LeftOctIso LM LN) (ψ : LeftOctIso LN LK) : LeftOctIso LM LK :=
  { toLinearEquiv := φ.toLinearEquiv.trans ψ.toLinearEquiv
    map_lsmul := fun p m => by simp [φ.map_lsmul, ψ.map_lsmul] }

private noncomputable def stdLeftOctModule_iso_of_eq {n₁ k₁ n₂ k₂ : ℕ}
    (hn : n₁ = n₂) (hk : k₁ = k₂) :
    LeftOctIso (stdLeftOctModule n₁ k₁) (stdLeftOctModule n₂ k₂) := by
  subst hn; subst hk
  exact { toLinearEquiv := LinearEquiv.refl ℝ _, map_lsmul := fun _ _ => rfl }

/-- Huo–Li–Ren Theorem 2.11: `x ∈ cyclPlus L ↔ ∃ p, ∃ u ∈ assocL L, x = L.lsmul p u`. -/
private lemma cyclPlus_iff {M : Type} [AddCommGroup M] [Module ℝ M]
    (L : LeftOctModule M) (x : M) :
    x ∈ cyclPlus L ↔ ∃ p : Octonion, ∃ u ∈ assocL L, x = L.lsmul p u := by
  set U := Submodule.span ℝ (Set.range (fun i : Fin 8 => coordP L i x))
  set V := Submodule.span ℝ (Set.range (fun i : Fin 8 => coordM L i x))
  have hU : U ≤ assocL L := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact coordP_mem_assocL L i x)
  have hV : V ≤ conjAssocL L := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact coordM_mem_conjAssocL L i x)
  have hfinU : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hfinV : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hcyc : cyclicSubmodule L x = octSpan L U V := cyclicSubmodule_eq_octSpan L x
  let φ_x := leftOctIso_trans
    (subLeftOctModule_iso_of_eq L (cyclicSubmodule_isLeftOctSubmodule L x) (octSpan_isLeftOctSubmodule L hU hV) hcyc)
    (octSpan_iso_std L hU hV)
  constructor
  · rintro (rfl | hψ)
    · exact ⟨0, 0, (assocL L).zero_mem, by simp⟩
    · rcases hψ with ⟨ψ⟩
      have hn : Module.finrank ℝ U = 1 := (iso_std φ_x).1.symm.trans (iso_std ψ).1
      have hk : Module.finrank ℝ V = 0 := (iso_std φ_x).2.symm.trans (iso_std ψ).2
      have hVbot : V = ⊥ := Submodule.finrank_eq_zero.mp hk
      let bU := Module.finBasis ℝ U
      let i0 : Fin (Module.finrank ℝ U) := ⟨0, by omega⟩
      let u : M := (bU i0).1
      have hu : u ∈ assocL L := hU (bU i0).2
      refine ⟨fun r => bU.repr ⟨coordP L r x, Submodule.subset_span ⟨r, rfl⟩⟩ i0, u, hu, ?_⟩
      conv_lhs => rw [decomp_id L x]
      have hM0 : ∑ r : Fin 8, LOp L r (coordM L r x) = 0 := by
        apply Finset.sum_eq_zero; intro r _
        have hmem : coordM L r x ∈ V := Submodule.subset_span ⟨r, rfl⟩
        rw [hVbot, Submodule.mem_bot] at hmem
        rw [hmem, map_zero]
      rw [hM0, add_zero]
      conv_rhs => rw [oct_eq_sum (fun r => bU.repr ⟨coordP L r x, Submodule.subset_span ⟨r, rfl⟩⟩ i0)]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
      apply Finset.sum_congr rfl; intro r _
      have hrepr := congrArg Subtype.val (bU.sum_repr ⟨coordP L r x, Submodule.subset_span ⟨r, rfl⟩⟩)
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hrepr
      have hsum1 : ∑ i : Fin (Module.finrank ℝ U), (bU.repr ⟨coordP L r x, Submodule.subset_span ⟨r, rfl⟩⟩ i) • (bU i).1 =
          (bU.repr ⟨coordP L r x, Submodule.subset_span ⟨r, rfl⟩⟩ i0) • u := by
        rw [Finset.sum_eq_single i0]
        · intro i _ hi
          exfalso; apply hi; apply Fin.ext; omega
        · intro h; exact False.elim (h (Finset.mem_univ _))
      have hcoord : coordP L r x = (bU.repr ⟨coordP L r x, Submodule.subset_span ⟨r, rfl⟩⟩ i0) • u :=
        hrepr.symm.trans hsum1
      conv_lhs => rw [hcoord]
      rw [map_smul]
  · rintro ⟨p, u, hu, rfl⟩
    by_cases hx0 : L.lsmul p u = 0
    · exact Or.inl hx0
    · right
      have hVbot : V = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro y hy
        refine Submodule.span_induction (fun z hz => ?_) rfl (fun a b _ _ ha hb => by simp [ha, hb])
          (fun c a _ ha => by simp [ha]) hy
        rcases hz with ⟨r, rfl⟩
        exact coordM_lsmul_assoc p hu r
      have hUle : U ≤ Submodule.span ℝ ({u} : Set M) := by
        rw [Submodule.span_le]
        rintro _ ⟨r, rfl⟩
        dsimp only
        rw [coordP_lsmul_assoc p hu r]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
      have hU_le1 : Module.finrank ℝ U ≤ 1 :=
        le_trans (Submodule.finrank_mono hUle) (le_trans (finrank_span_le_card ({u} : Set M)) (by simp))
      have hU_ne0 : Module.finrank ℝ U ≠ 0 := by
        intro h0
        have hUbot : U = ⊥ := Submodule.finrank_eq_zero.mp h0
        apply hx0
        rw [decomp_id L (L.lsmul p u)]
        have h1 : ∀ r : Fin 8, coordP L r (L.lsmul p u) = 0 := fun r => by
          have : coordP L r (L.lsmul p u) ∈ U := Submodule.subset_span ⟨r, rfl⟩
          rwa [hUbot, Submodule.mem_bot] at this
        have h2 : ∀ r : Fin 8, coordM L r (L.lsmul p u) = 0 := fun r => coordM_lsmul_assoc p hu r
        simp [h1, h2]
      have hn : Module.finrank ℝ U = 1 := by omega
      have hk : Module.finrank ℝ V = 0 := by rw [hVbot]; exact finrank_bot ℝ M
      exact ⟨leftOctIso_trans φ_x (stdLeftOctModule_iso_of_eq hn hk)⟩

/-- Huo–Li–Ren Theorem 2.11 (conjugate part): `x ∈ cyclMinus L ↔ ∃ p, ∃ v ∈ conjAssocL L, x = L.lsmul p v`. -/
private lemma cyclMinus_iff {M : Type} [AddCommGroup M] [Module ℝ M]
    (L : LeftOctModule M) (x : M) :
    x ∈ cyclMinus L ↔ ∃ p : Octonion, ∃ v ∈ conjAssocL L, x = L.lsmul p v := by
  set U := Submodule.span ℝ (Set.range (fun i : Fin 8 => coordP L i x))
  set V := Submodule.span ℝ (Set.range (fun i : Fin 8 => coordM L i x))
  have hU : U ≤ assocL L := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact coordP_mem_assocL L i x)
  have hV : V ≤ conjAssocL L := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact coordM_mem_conjAssocL L i x)
  have hfinU : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hfinV : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hcyc : cyclicSubmodule L x = octSpan L U V := cyclicSubmodule_eq_octSpan L x
  let φ_x := leftOctIso_trans
    (subLeftOctModule_iso_of_eq L (cyclicSubmodule_isLeftOctSubmodule L x) (octSpan_isLeftOctSubmodule L hU hV) hcyc)
    (octSpan_iso_std L hU hV)
  constructor
  · rintro (rfl | hψ)
    · exact ⟨0, 0, (conjAssocL L).zero_mem, by simp⟩
    · rcases hψ with ⟨ψ⟩
      have hn : Module.finrank ℝ U = 0 := (iso_std φ_x).1.symm.trans (iso_std ψ).1
      have hk : Module.finrank ℝ V = 1 := (iso_std φ_x).2.symm.trans (iso_std ψ).2
      have hUbot : U = ⊥ := Submodule.finrank_eq_zero.mp hn
      let bV := Module.finBasis ℝ V
      let j0 : Fin (Module.finrank ℝ V) := ⟨0, by omega⟩
      let v : M := (bV j0).1
      have hv : v ∈ conjAssocL L := hV (bV j0).2
      refine ⟨fun r => bV.repr ⟨coordM L r x, Submodule.subset_span ⟨r, rfl⟩⟩ j0, v, hv, ?_⟩
      conv_lhs => rw [decomp_id L x]
      have hP0 : ∑ r : Fin 8, LOp L r (coordP L r x) = 0 := by
        apply Finset.sum_eq_zero; intro r _
        have hmem : coordP L r x ∈ U := Submodule.subset_span ⟨r, rfl⟩
        rw [hUbot, Submodule.mem_bot] at hmem
        rw [hmem, map_zero]
      rw [hP0, zero_add]
      conv_rhs => rw [oct_eq_sum (fun r => bV.repr ⟨coordM L r x, Submodule.subset_span ⟨r, rfl⟩⟩ j0)]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
      apply Finset.sum_congr rfl; intro r _
      have hrepr := congrArg Subtype.val (bV.sum_repr ⟨coordM L r x, Submodule.subset_span ⟨r, rfl⟩⟩)
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hrepr
      have hsum1 : ∑ j : Fin (Module.finrank ℝ V), (bV.repr ⟨coordM L r x, Submodule.subset_span ⟨r, rfl⟩⟩ j) • (bV j).1 =
          (bV.repr ⟨coordM L r x, Submodule.subset_span ⟨r, rfl⟩⟩ j0) • v := by
        rw [Finset.sum_eq_single j0]
        · intro j _ hj
          exfalso; apply hj; apply Fin.ext; omega
        · intro h; exact False.elim (h (Finset.mem_univ _))
      have hcoord : coordM L r x = (bV.repr ⟨coordM L r x, Submodule.subset_span ⟨r, rfl⟩⟩ j0) • v :=
        hrepr.symm.trans hsum1
      conv_lhs => rw [hcoord]
      rw [map_smul]
  · rintro ⟨p, v, hv, rfl⟩
    by_cases hx0 : L.lsmul p v = 0
    · exact Or.inl hx0
    · right
      have hUbot : U = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro y hy
        refine Submodule.span_induction (fun z hz => ?_) rfl (fun a b _ _ ha hb => by simp [ha, hb])
          (fun c a _ ha => by simp [ha]) hy
        rcases hz with ⟨r, rfl⟩
        exact coordP_lsmul_conj p hv r
      have hVle : V ≤ Submodule.span ℝ ({v} : Set M) := by
        rw [Submodule.span_le]
        rintro _ ⟨r, rfl⟩
        dsimp only
        rw [coordM_lsmul_conj p hv r]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
      have hV_le1 : Module.finrank ℝ V ≤ 1 :=
        le_trans (Submodule.finrank_mono hVle) (le_trans (finrank_span_le_card ({v} : Set M)) (by simp))
      have hV_ne0 : Module.finrank ℝ V ≠ 0 := by
        intro h0
        have hVbot : V = ⊥ := Submodule.finrank_eq_zero.mp h0
        apply hx0
        rw [decomp_id L (L.lsmul p v)]
        have h1 : ∀ r : Fin 8, coordP L r (L.lsmul p v) = 0 := fun r => coordP_lsmul_conj p hv r
        have h2 : ∀ r : Fin 8, coordM L r (L.lsmul p v) = 0 := fun r => by
          have : coordM L r (L.lsmul p v) ∈ V := Submodule.subset_span ⟨r, rfl⟩
          rwa [hVbot, Submodule.mem_bot] at this
        simp [h1, h2]
      have hn : Module.finrank ℝ U = 0 := by rw [hUbot]; exact finrank_bot ℝ M
      have hk : Module.finrank ℝ V = 1 := by omega
      exact ⟨leftOctIso_trans φ_x (stdLeftOctModule_iso_of_eq hn hk)⟩

/-- Proof of Part (1) of `main`: Huo–Li–Ren Conjecture 4.18 / Juhász Theorem 3.3. -/
private lemma main_part1 :
    ∀ (M : Type) [AddCommGroup M] [Module ℝ M] (L : LeftOctModule M) (m : M),
      ∃ n k : ℕ, n ≤ 8 ∧ k ≤ 8 ∧ HasLength L m n k ∧
        Nonempty (LeftOctIso
          (subLeftOctModule L (cyclicSubmodule L m) (cyclicSubmodule_isLeftOctSubmodule L m))
          (stdLeftOctModule n k)) := by
  intro M _ _ L m
  set U := Submodule.span ℝ (Set.range (fun i : Fin 8 => coordP L i m))
  set V := Submodule.span ℝ (Set.range (fun i : Fin 8 => coordM L i m))
  have hU : U ≤ assocL L := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact coordP_mem_assocL L i m)
  have hV : V ≤ conjAssocL L := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact coordM_mem_conjAssocL L i m)
  have hfinU : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hfinV : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hn8 : Module.finrank ℝ U ≤ 8 := (finrank_range_le_card (R := ℝ) fun i : Fin 8 => coordP L i m).trans_eq (Fintype.card_fin 8)
  have hk8 : Module.finrank ℝ V ≤ 8 := (finrank_range_le_card (R := ℝ) fun i : Fin 8 => coordM L i m).trans_eq (Fintype.card_fin 8)
  refine ⟨Module.finrank ℝ U, Module.finrank ℝ V, hn8, hk8, ⟨?_, ?_⟩, ?_⟩
  · -- Upper bound: decompose `m` into `finrank U` elements of `cyclPlus L` + `finrank V` elements of `cyclMinus L`
    let bU := Module.finBasis ℝ U
    let bV := Module.finBasis ℝ V
    let a : Fin (Module.finrank ℝ U) → M :=
      fun i => L.lsmul (fun r => bU.repr ⟨coordP L r m, Submodule.subset_span ⟨r, rfl⟩⟩ i) (bU i).1
    let b : Fin (Module.finrank ℝ V) → M :=
      fun j => L.lsmul (fun r => bV.repr ⟨coordM L r m, Submodule.subset_span ⟨r, rfl⟩⟩ j) (bV j).1
    refine ⟨a, b,
      fun i => (cyclPlus_iff L (a i)).mpr ⟨_, (bU i).1, hU (bU i).2, rfl⟩,
      fun j => (cyclMinus_iff L (b j)).mpr ⟨_, (bV j).1, hV (bV j).2, rfl⟩, ?_⟩
    rw [decomp_id L m]
    congr 1
    · have hterm : ∀ i : Fin (Module.finrank ℝ U),
          a i = ∑ r : Fin 8, (bU.repr ⟨coordP L r m, Submodule.subset_span ⟨r, rfl⟩⟩ i) • LOp L r (bU i).1 := by
        intro i; dsimp only [a]
        conv_lhs => rw [oct_eq_sum (fun r => bU.repr ⟨coordP L r m, Submodule.subset_span ⟨r, rfl⟩⟩ i)]
        simp [map_sum, map_smul]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r _
      have hsum_u := congrArg Subtype.val (bU.sum_repr ⟨coordP L r m, Submodule.subset_span ⟨r, rfl⟩⟩)
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hsum_u
      conv_lhs => rw [← hsum_u]
      rw [map_sum]
      apply Finset.sum_congr rfl; intro i _; rw [map_smul]
    · have hterm : ∀ j : Fin (Module.finrank ℝ V),
          b j = ∑ r : Fin 8, (bV.repr ⟨coordM L r m, Submodule.subset_span ⟨r, rfl⟩⟩ j) • LOp L r (bV j).1 := by
        intro j; dsimp only [b]
        conv_lhs => rw [oct_eq_sum (fun r => bV.repr ⟨coordM L r m, Submodule.subset_span ⟨r, rfl⟩⟩ j)]
        simp [map_sum, map_smul]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r _
      have hsum_v := congrArg Subtype.val (bV.sum_repr ⟨coordM L r m, Submodule.subset_span ⟨r, rfl⟩⟩)
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hsum_v
      conv_lhs => rw [← hsum_v]
      rw [map_sum]
      apply Finset.sum_congr rfl; intro j _; rw [map_smul]
  · -- Lower bound: any decomposition `m = ∑_{i<n'} a_i + ∑_{j<k'} b_j` gives `finrank U ≤ n'` and `finrank V ≤ k'`
    intro n' k' a b ha hb hm_eq
    choose p u hu ha_eq using fun i => (cyclPlus_iff L (a i)).mp (ha i)
    choose q v hv hb_eq using fun j => (cyclMinus_iff L (b j)).mp (hb j)
    have hUle : U ≤ Submodule.span ℝ (Set.range u) := by
      rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      dsimp only
      rw [hm_eq, map_add, map_sum, map_sum]
      have h1 : ∀ i, coordP L r (a i) ∈ Submodule.span ℝ (Set.range u) := fun i => by
        rw [ha_eq i, coordP_lsmul_assoc (p i) (hu i) r]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have h2 : ∀ j, coordP L r (b j) = 0 := fun j => by
        rw [hb_eq j]; exact coordP_lsmul_conj (q j) (hv j) r
      simp_rw [h2, Finset.sum_const_zero, add_zero]
      exact Submodule.sum_mem _ (fun i _ => h1 i)
    have hVle : V ≤ Submodule.span ℝ (Set.range v) := by
      rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      dsimp only
      rw [hm_eq, map_add, map_sum, map_sum]
      have h1 : ∀ i, coordM L r (a i) = 0 := fun i => by
        rw [ha_eq i]; exact coordM_lsmul_assoc (p i) (hu i) r
      have h2 : ∀ j, coordM L r (b j) ∈ Submodule.span ℝ (Set.range v) := fun j => by
        rw [hb_eq j, coordM_lsmul_conj (q j) (hv j) r]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      simp_rw [h1, Finset.sum_const_zero, zero_add]
      exact Submodule.sum_mem _ (fun j _ => h2 j)
    have hfinU' : FiniteDimensional ℝ (Submodule.span ℝ (Set.range u)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    have hfinV' : FiniteDimensional ℝ (Submodule.span ℝ (Set.range v)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    classical
    have hu_card : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) ≤ n' := (finrank_range_le_card (R := ℝ) u).trans_eq (Fintype.card_fin _)
    have hv_card : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) ≤ k' := (finrank_range_le_card (R := ℝ) v).trans_eq (Fintype.card_fin _)
    exact ⟨le_trans (Submodule.finrank_mono hUle) hu_card,
      le_trans (Submodule.finrank_mono hVle) hv_card⟩
  · -- Isomorphism `cyclicSubmodule L m ≅ stdLeftOctModule (finrank U) (finrank V)`
    exact ⟨leftOctIso_trans
      (subLeftOctModule_iso_of_eq L (cyclicSubmodule_isLeftOctSubmodule L m)
        (octSpan_isLeftOctSubmodule L hU hV) (cyclicSubmodule_eq_octSpan L m))
      (octSpan_iso_std L hU hV)⟩

/-- Proof of Part (2) of `main`: Juhász Corollary 3.6. -/
private lemma main_part2 :
    ∀ n k : ℕ,
      (∃ m : (Fin n → Octonion) × (Fin k → Octonion),
        cyclicSubmodule (stdLeftOctModule n k) m = ⊤) ↔
      n ≤ 8 ∧ k ≤ 8 := by
  intro n k
  constructor
  · rintro ⟨m, hm⟩
    rcases main_part1 _ (stdLeftOctModule n k) m with ⟨n', k', hn', hk', _, ⟨φ⟩⟩
    let ψ : LeftOctIso (stdLeftOctModule n k)
        (subLeftOctModule (stdLeftOctModule n k) (cyclicSubmodule (stdLeftOctModule n k) m)
          (cyclicSubmodule_isLeftOctSubmodule _ m)) :=
      { toLinearEquiv :=
          { toFun := fun x => ⟨x, by rw [hm]; trivial⟩
            invFun := fun x => x.1
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        map_lsmul := fun _ _ => rfl }
    exact ⟨(finrank_std n k).1.symm.trans (iso_std (leftOctIso_trans ψ φ)).1 ▸ hn',
      (finrank_std n k).2.symm.trans (iso_std (leftOctIso_trans ψ φ)).2 ▸ hk'⟩
  · rintro ⟨hn, hk⟩
    let L := stdLeftOctModule n k
    have hu : ∀ i' : Fin n, ((fun t => if t = i' then octOne else 0), (0 : Fin k → Octonion)) ∈ assocL L := by
      intro i' p q
      apply Prod.ext
      · funext t
        by_cases ht : t = i'
        · subst ht; simp [L, octLeftMod, octLeftLsmul, octLeftFun, octMul_one_right]
        · simp [L, octLeftMod, octLeftLsmul, octLeftFun, ht, octMul_zero_right]
      · simp [L, octConjLeftMod, octLeftMod, octLeftLsmul, octLeftFun, octMul_zero_right]
    have hv : ∀ j' : Fin k, ((0 : Fin n → Octonion), fun t => if t = j' then octOne else 0) ∈ conjAssocL L := by
      intro j' p q
      apply Prod.ext
      · simp [L, octLeftMod, octLeftLsmul, octLeftFun, octMul_zero_right]
      · funext t
        by_cases ht : t = j'
        · subst ht; simp [L, octConjLeftMod, octLeftMod, octLeftLsmul, octLeftFun, octMul_one_right, octConj_mul]
        · simp [L, octConjLeftMod, octLeftMod, octLeftLsmul, octLeftFun, ht, octMul_zero_right]
    let m := (∑ i' : Fin n, L.lsmul (octBasis ⟨i'.1, by omega⟩) (fun t => if t = i' then octOne else 0, 0)) +
          (∑ j' : Fin k, L.lsmul (octBasis ⟨j'.1, by omega⟩) (0, fun t => if t = j' then octOne else 0))
    refine ⟨m, ?_⟩
    rw [eq_top_iff]
    intro x _
    have hsub := cyclicSubmodule_isLeftOctSubmodule L m
    have hm_mem : m ∈ cyclicSubmodule L m := mem_cyclicSubmodule_self L m
    have heP : ∀ i : Fin n, ((fun i' => if i' = i then octOne else 0), (0 : Fin k → Octonion)) ∈ cyclicSubmodule L m := by
      intro i
      convert coordP_mem_sub hsub ⟨i.1, by omega⟩ hm_mem using 1
      simp only [m, map_add, map_sum, coordP_lsmul_assoc _ (hu _), coordP_lsmul_conj _ (hv _)]
      simp [Fin.val_inj]
    have heM : ∀ j : Fin k, ((0 : Fin n → Octonion), fun j' => if j' = j then octOne else 0) ∈ cyclicSubmodule L m := by
      intro j
      convert coordM_mem_sub hsub ⟨j.1, by omega⟩ hm_mem using 1
      simp only [m, map_add, map_sum, coordM_lsmul_assoc _ (hu _), coordM_lsmul_conj _ (hv _)]
      simp [Fin.val_inj]
    have hx_eq : x = (∑ i : Fin n, L.lsmul (x.1 i) ((fun i' => if i' = i then octOne else 0), 0)) +
        (∑ j : Fin k, L.lsmul (octConj (x.2 j)) (0, fun j' => if j' = j then octOne else 0)) := by
      apply Prod.ext
      · funext t r
        simp only [L, octLeftMod, octLeftLsmul, octLeftFun, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.fst_sum,
          Finset.sum_apply, Pi.add_apply, Pi.zero_apply]
        have h0 : ∑ j : Fin k, (octMul (octConj (x.2 j)) 0) r = 0 := by
          apply Finset.sum_eq_zero; intro j _; simp [octMul_zero_right]
        rw [h0, add_zero, Finset.sum_eq_single t]
        · simp [octMul_one_right]
        · intro b _ hb; simp [Ne.symm hb, octMul_zero_right]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · funext t r
        simp only [L, octConjLeftMod, octLeftMod, octLeftLsmul, octLeftFun, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_add, Prod.snd_sum,
          Finset.sum_apply, Pi.add_apply, Pi.zero_apply]
        have h0 : ∑ i : Fin n, (octMul (octConj (x.1 i)) 0) r = 0 := by
          apply Finset.sum_eq_zero; intro i _; simp [octMul_zero_right]
        rw [h0, zero_add, Finset.sum_eq_single t]
        · simp [octConj_conj, octMul_one_right]
        · intro b _ hb; simp [Ne.symm hb, octMul_zero_right]
        · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hx_eq]
    exact (cyclicSubmodule L m).add_mem
      ((cyclicSubmodule L m).sum_mem (fun i _ => hsub _ _ (heP i)))
      ((cyclicSubmodule L m).sum_mem (fun j _ => hsub _ _ (heM j)))

/-! ### Part 3: Bimodules (Lemmas 4.2–4.6, Theorem 4.7, Corollary 4.8) -/

/-- Lemma 4.2: In any `𝕆`-bimodule `M`, `𝒜_L(M) = 𝒜_R(M)` and `(pm)q = p(mq)` on `𝒜(M)`. -/
private lemma bimod_assocL_eq_assocR {M : Type} [AddCommGroup M] [Module ℝ M] (B : OctBimodule M) :
    assocL B.leftMod = assocR B.rightMod := by
  ext m
  constructor
  · intro hm p q
    have h1 : B.leftMod.lsmul (octMul p q) m - B.leftMod.lsmul p (B.leftMod.lsmul q m) = 0 :=
      sub_eq_zero.mpr (hm p q)
    have h2 := (B.bi_left_mid p q m).symm.trans h1
    have h3 := (B.bi_mid_right p q m).symm.trans h2
    exact (sub_eq_zero.mp h3).symm
  · intro hm p q
    have h1 : B.rightMod.rsmul (B.rightMod.rsmul m p) q - B.rightMod.rsmul m (octMul p q) = 0 :=
      sub_eq_zero.mpr (hm p q).symm
    have h2 := (B.bi_mid_right p q m).trans h1
    have h3 := (B.bi_left_mid p q m).trans h2
    exact sub_eq_zero.mp h3

private lemma bimod_mid_assoc {M : Type} [AddCommGroup M] [Module ℝ M] (B : OctBimodule M)
    {m : M} (hm : m ∈ assocL B.leftMod) (p q : Octonion) :
    B.rightMod.rsmul (B.leftMod.lsmul p m) q = B.leftMod.lsmul p (B.rightMod.rsmul m q) := by
  have h1 : B.leftMod.lsmul (octMul q p) m - B.leftMod.lsmul q (B.leftMod.lsmul p m) = 0 :=
    sub_eq_zero.mpr (hm q p)
  exact sub_eq_zero.mp ((B.bi_left_mid q p m).symm.trans h1)

/-- Lemma 4.3: For `m ∈ assocL B.leftMod` and `u, v, w ∈ 𝕆`,
`u(v(mw)) = (uv)(mw) - m[u, v, w]`. -/
private lemma bimod_lemma43 {M : Type} [AddCommGroup M] [Module ℝ M] (B : OctBimodule M)
    {m : M} (hm : m ∈ assocL B.leftMod) (u v w : Octonion) :
    B.leftMod.lsmul u (B.leftMod.lsmul v (B.rightMod.rsmul m w)) =
      B.leftMod.lsmul (octMul u v) (B.rightMod.rsmul m w) -
        B.rightMod.rsmul m (octMul (octMul u v) w - octMul u (octMul v w)) := by
  have hmR : m ∈ assocR B.rightMod := bimod_assocL_eq_assocR B ▸ hm
  have h1 : B.leftMod.lsmul (octMul u v) (B.rightMod.rsmul m w) -
      B.leftMod.lsmul u (B.leftMod.lsmul v (B.rightMod.rsmul m w)) =
      B.rightMod.rsmul (B.rightMod.rsmul (B.rightMod.rsmul m w) u) v -
      B.rightMod.rsmul (B.rightMod.rsmul m w) (octMul u v) :=
    (B.bi_left_mid u v _).trans (B.bi_mid_right u v _)
  have h2 : B.rightMod.rsmul (B.rightMod.rsmul (B.rightMod.rsmul m w) u) v -
      B.rightMod.rsmul (B.rightMod.rsmul m w) (octMul u v) =
      B.rightMod.rsmul m (octMul (octMul w u) v - octMul w (octMul u v)) := by
    rw [← hmR w u, ← hmR (octMul w u) v, ← hmR w (octMul u v), map_sub]
  have h3 : octMul (octMul w u) v - octMul w (octMul u v) =
      octMul (octMul u v) w - octMul u (octMul v w) := octMul_alt_cyclic w u v
  rw [h2, h3] at h1
  rw [← h1]; abel

/-- Lemma 4.4: For `m ∈ assocL B.leftMod` and any `p ∈ 𝕆`, `p · m = m · p`. -/
private lemma bimod_comm_assoc {M : Type} [AddCommGroup M] [Module ℝ M] (B : OctBimodule M)
    {m : M} (hm : m ∈ assocL B.leftMod) (p : Octonion) :
    B.leftMod.lsmul p m = B.rightMod.rsmul m p := by
  have hmR : m ∈ assocR B.rightMod := bimod_assocL_eq_assocR B ▸ hm
  have hbasis : ∀ i : Fin 8, B.leftMod.lsmul (octBasis i) m = B.rightMod.rsmul m (octBasis i) := by
    intro i
    cases i using Fin.cases with
    | zero => rw [octBasis_zero, B.leftMod.one_lsmul, B.rightMod.rsmul_one]
    | succ i =>
      -- Pick explicit `q, r` (non-associating with `p = e_{i+1}`) so `[p, q, r] = s • e_t` with `s = ±2`!
      have hex_qr : ∃ (q r : Octonion) (s : ℝ) (t : Fin 7), s ≠ 0 ∧
          octMul (octMul (octBasis i.succ) q) r - octMul (octBasis i.succ) (octMul q r) = s • octBasis t.succ := by
        fin_cases i
        · refine ⟨octBasis 2, octBasis 3, -2, ⟨5, by decide⟩, by norm_num, ?_⟩
          funext k; fin_cases k <;> (simp [octMul, octBasis]; try norm_num)
        · refine ⟨octBasis 3, octBasis 4, -2, ⟨6, by decide⟩, by norm_num, ?_⟩
          funext k; fin_cases k <;> (simp [octMul, octBasis]; try norm_num)
        · refine ⟨octBasis 4, octBasis 5, -2, ⟨0, by decide⟩, by norm_num, ?_⟩
          funext k; fin_cases k <;> (simp [octMul, octBasis]; try norm_num)
        · refine ⟨octBasis 5, octBasis 6, -2, ⟨1, by decide⟩, by norm_num, ?_⟩
          funext k; fin_cases k <;> (simp [octMul, octBasis]; try norm_num)
        · refine ⟨octBasis 6, octBasis 7, -2, ⟨2, by decide⟩, by norm_num, ?_⟩
          funext k; fin_cases k <;> (simp [octMul, octBasis]; try norm_num)
        · refine ⟨octBasis 7, octBasis 1, -2, ⟨3, by decide⟩, by norm_num, ?_⟩
          funext k; fin_cases k <;> (simp [octMul, octBasis]; try norm_num)
        · refine ⟨octBasis 1, octBasis 2, -2, ⟨4, by decide⟩, by norm_num, ?_⟩
          funext k; fin_cases k <;> (simp [octMul, octBasis]; try norm_num)
      rcases hex_qr with ⟨q, r, s, t, hs, hassoc_qr⟩
      set p₀ := octBasis i.succ
      have hp2 : octMul p₀ p₀ = (-1 : ℝ) • octOne := octBasis_sq_imag i
      have h0 : B.leftMod.lsmul (octMul p₀ p₀) (B.leftMod.lsmul q (B.rightMod.rsmul m r)) =
          B.leftMod.lsmul p₀ (B.leftMod.lsmul p₀ (B.leftMod.lsmul q (B.rightMod.rsmul m r))) := by
        have hsq := congrArg (fun f : M →ₗ[ℝ] M => f (B.leftMod.lsmul q (B.rightMod.rsmul m r))) (LOp_sq_imag B.leftMod i)
        simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply] at hsq
        rw [hp2, map_smul, LinearMap.smul_apply, B.leftMod.one_lsmul]
        simpa [p₀, LOp] using hsq.symm
      -- Expand `p₀ (p₀ (q (mr)))` using Lemma 4.3 twice!
      have hstep1 := bimod_lemma43 B hm p₀ q r
      have hstep2 := bimod_lemma43 B hm p₀ (octMul p₀ q) r
      have hstep3 := bimod_lemma43 B hm (octMul p₀ p₀) q r
      have hppq : octMul p₀ (octMul p₀ q) = octMul (octMul p₀ p₀) q := by
        rw [hp2, octMul_smul_left, octMul_one_left]
        have hsq := LOp_sq_imag (stdLeftOctModule 1 0) i
        have := congrFun (congrArg Prod.fst (congrArg (fun f => f (fun _ => q, 0)) hsq)) 0
        simpa [stdLeftOctModule, octLeftMod, octLeftLsmul, octLeftFun, LOp, p₀] using this
      have hpp_assoc : octMul (octMul (octMul p₀ p₀) q) r - octMul (octMul p₀ p₀) (octMul q r) = 0 := by
        simp only [hp2, octMul_smul_left, octMul_one_left, sub_self]
      have hclaim : octMul (octMul p₀ (octMul p₀ q)) r - octMul p₀ (octMul (octMul p₀ q) r) =
          -octMul p₀ (octMul (octMul p₀ q) r - octMul p₀ (octMul q r)) := by
        have h1 : octMul p₀ (octMul p₀ (octMul q r)) = (-1 : ℝ) • octMul q r := by
          have hsq := LOp_sq_imag (stdLeftOctModule 1 0) i
          have := congrFun (congrArg Prod.fst (congrArg (fun f => f (fun _ => octMul q r, 0)) hsq)) 0
          simpa [stdLeftOctModule, octLeftMod, octLeftLsmul, octLeftFun, LOp, p₀] using this
        simp only [octMul_sub_right, hppq, hp2, octMul_smul_left, octMul_one_left, h1]
        abel
      have hcancel : B.leftMod.lsmul p₀ (B.rightMod.rsmul m (octMul (octMul p₀ q) r - octMul p₀ (octMul q r))) +
          B.rightMod.rsmul m (octMul (octMul p₀ (octMul p₀ q)) r - octMul p₀ (octMul (octMul p₀ q) r)) = 0 := by
        rw [hstep1, map_sub, hstep2] at h0
        rw [hstep3, hpp_assoc, map_zero, sub_zero, ← hppq] at h0
        have hsub : B.leftMod.lsmul (octMul p₀ (octMul p₀ q)) (B.rightMod.rsmul m r) -
            (B.leftMod.lsmul (octMul p₀ (octMul p₀ q)) (B.rightMod.rsmul m r) -
             B.rightMod.rsmul m (octMul (octMul p₀ (octMul p₀ q)) r - octMul p₀ (octMul (octMul p₀ q) r)) -
             B.leftMod.lsmul p₀ (B.rightMod.rsmul m (octMul (octMul p₀ q) r - octMul p₀ (octMul q r)))) = 0 :=
          sub_eq_zero.mpr h0
        rw [show B.leftMod.lsmul (octMul p₀ (octMul p₀ q)) (B.rightMod.rsmul m r) -
            (B.leftMod.lsmul (octMul p₀ (octMul p₀ q)) (B.rightMod.rsmul m r) -
             B.rightMod.rsmul m (octMul (octMul p₀ (octMul p₀ q)) r - octMul p₀ (octMul (octMul p₀ q) r)) -
             B.leftMod.lsmul p₀ (B.rightMod.rsmul m (octMul (octMul p₀ q) r - octMul p₀ (octMul q r)))) =
            B.leftMod.lsmul p₀ (B.rightMod.rsmul m (octMul (octMul p₀ q) r - octMul p₀ (octMul q r))) +
            B.rightMod.rsmul m (octMul (octMul p₀ (octMul p₀ q)) r - octMul p₀ (octMul (octMul p₀ q) r)) by abel] at hsub
        exact hsub
      rw [hclaim, map_neg, hmR p₀, ← bimod_mid_assoc B hm p₀, hassoc_qr, map_smul, map_smul,
        ← sub_eq_add_neg, ← smul_sub] at hcancel
      have heq_t : B.rightMod.rsmul (B.leftMod.lsmul p₀ m) (octBasis t.succ) =
          B.rightMod.rsmul (B.rightMod.rsmul m p₀) (octBasis t.succ) :=
        sub_eq_zero.mp ((smul_eq_zero.mp hcancel).resolve_left hs)
      have hsq := congrArg (fun x => B.rightMod.rsmul x (octBasis t.succ)) heq_t
      rw [ROp_sq_imag B.rightMod t, ROp_sq_imag B.rightMod t, neg_inj] at hsq
      exact hsq
  conv_lhs => rw [oct_eq_sum p]
  conv_rhs => rw [oct_eq_sum p]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  apply Finset.sum_congr rfl; intro i _
  rw [hbasis i]

/-- Reversed bimodule `B_rev` with `L_rev p m := R m (octConj p)` and `R_rev m p := L (octConj p) m`. -/
private def revBimodule {M : Type} [AddCommGroup M] [Module ℝ M] (B : OctBimodule M) :
    OctBimodule M where
  leftMod :=
    { lsmul :=
        { toFun := fun p =>
            { toFun := fun m => B.rightMod.rsmul m (octConj p)
              map_add' := fun x y => by simp
              map_smul' := fun c x => by simp }
          map_add' := fun p q => by ext m; simp [octConj_add]
          map_smul' := fun c p => by ext m; simp [octConj_smul] }
      one_lsmul := fun m => by simp [octConj_one, B.rightMod.rsmul_one]
      alt_left := fun p q m => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, octConj_mul]
        have h := B.rightMod.alt_right m (octConj q) (octConj p)
        have h' : -(B.rightMod.rsmul (B.rightMod.rsmul m (octConj q)) (octConj p) -
            B.rightMod.rsmul m (octMul (octConj q) (octConj p))) =
            B.rightMod.rsmul (B.rightMod.rsmul m (octConj p)) (octConj q) -
            B.rightMod.rsmul m (octMul (octConj p) (octConj q)) := by
          rw [h, neg_neg]
        convert h' using 1 <;> abel }
  rightMod :=
    { rsmul :=
        { toFun := fun m =>
            { toFun := fun p => B.leftMod.lsmul (octConj p) m
              map_add' := fun p q => by simp [octConj_add]
              map_smul' := fun c p => by simp [octConj_smul] }
          map_add' := fun x y => by ext p; simp
          map_smul' := fun c x => by ext p; simp }
      rsmul_one := fun m => by simp [octConj_one, B.leftMod.one_lsmul]
      alt_right := fun m p q => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, octConj_mul]
        have h := B.leftMod.alt_left (octConj q) (octConj p) m
        have h' : -(B.leftMod.lsmul (octMul (octConj q) (octConj p)) m -
            B.leftMod.lsmul (octConj q) (B.leftMod.lsmul (octConj p) m)) =
            B.leftMod.lsmul (octMul (octConj p) (octConj q)) m -
            B.leftMod.lsmul (octConj p) (B.leftMod.lsmul (octConj q) m) := by
          rw [h, neg_neg]
        convert h' using 1 <;> abel }
  bi_left_mid := fun p q m => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, octConj_mul]
    have h1 := B.rightMod.alt_right m (octConj q) (octConj p)
    have h2 := B.bi_mid_right (octConj p) (octConj q) m
    have h3 := B.bi_left_mid (octConj p) (octConj q) m
    have h4 := B.leftMod.alt_left (octConj p) (octConj q) m
    have h5 := B.bi_left_mid (octConj q) (octConj p) m
    -- LHS = -[m, q̄, p̄] = [m, p̄, q̄] = [p̄, q̄, m] = -[q̄, p̄, m] = -[p̄, m, q̄] = RHS!
    have hstep : B.rightMod.rsmul m (octMul (octConj q) (octConj p)) -
        B.rightMod.rsmul (B.rightMod.rsmul m (octConj q)) (octConj p) =
        B.rightMod.rsmul (B.rightMod.rsmul m (octConj p)) (octConj q) -
        B.rightMod.rsmul m (octMul (octConj p) (octConj q)) := by
      have := congrArg Neg.neg h1; rw [neg_neg] at this; convert this using 1; abel
    have hmid : B.rightMod.rsmul (B.rightMod.rsmul m (octConj p)) (octConj q) -
        B.rightMod.rsmul m (octMul (octConj p) (octConj q)) =
        -(B.rightMod.rsmul (B.leftMod.lsmul (octConj p) m) (octConj q) -
          B.leftMod.lsmul (octConj p) (B.rightMod.rsmul m (octConj q))) := by
      rw [← h2, ← h3, h4, h5]
    rw [hstep, hmid]; abel
  bi_mid_right := fun p q m => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, octConj_mul]
    have h1 := B.bi_left_mid (octConj q) (octConj p) m
    have h2 := B.leftMod.alt_left (octConj q) (octConj p) m
    have hstep : B.leftMod.lsmul (octConj p) (B.rightMod.rsmul m (octConj q)) -
        B.rightMod.rsmul (B.leftMod.lsmul (octConj p) m) (octConj q) =
        -(B.leftMod.lsmul (octMul (octConj q) (octConj p)) m -
          B.leftMod.lsmul (octConj q) (B.leftMod.lsmul (octConj p) m)) := by
      rw [h1]; abel
    rw [hstep]; abel

private lemma revBimodule_conjAssoc {M : Type} [AddCommGroup M] [Module ℝ M] (B : OctBimodule M) :
    conjAssocL (revBimodule B).leftMod = conjAssocR B.rightMod ∧
    conjAssocR (revBimodule B).rightMod = conjAssocL B.leftMod := by
  constructor
  · ext m; constructor
    · intro hm p q
      have := hm (octConj q) (octConj p)
      simpa [revBimodule, octConj_mul, octConj_conj] using this
    · intro hm p q
      simpa [revBimodule, octConj_mul] using hm (octConj q) (octConj p)
  · ext m; constructor
    · intro hm p q
      have := hm (octConj q) (octConj p)
      simpa [revBimodule, octConj_mul, octConj_conj] using this
    · intro hm p q
      simpa [revBimodule, octConj_mul] using hm (octConj q) (octConj p)

/-- Lemma 4.5: For `m ∈ conjAssocR B.rightMod`, `m ∈ assocL B.leftMod ⊔ conjAssocL B.leftMod`. -/
private lemma bimod_conjAssocR_le_sup {M : Type} [AddCommGroup M] [Module ℝ M] (B : OctBimodule M)
    {m : M} (hm : m ∈ conjAssocR B.rightMod) :
    m ∈ assocL B.leftMod ⊔ conjAssocL B.leftMod := by
  let L := B.leftMod
  -- For any `k ∈ {1..7}` and any `i ∈ {1..7} \ {k}`, `e_i ((e_k e_i) m) = e_k m + 2 (m e_k)`,
  -- which is independent of `i`!
  have hindep : ∀ (k i₁ i₂ : Fin 7), i₁ ≠ k → i₂ ≠ k →
      L.lsmul (octBasis i₁.succ) (L.lsmul (octMul (octBasis k.succ) (octBasis i₁.succ)) m) =
      L.lsmul (octBasis i₂.succ) (L.lsmul (octMul (octBasis k.succ) (octBasis i₂.succ)) m) := by
    have hval : ∀ (k i : Fin 7), i ≠ k →
        L.lsmul (octBasis i.succ) (L.lsmul (octMul (octBasis k.succ) (octBasis i.succ)) m) =
          L.lsmul (octBasis k.succ) m + (2 : ℝ) • B.rightMod.rsmul m (octBasis k.succ) := by
      intro k i hik
      set j := octMul (octBasis k.succ) (octBasis i.succ)
      have hij : octMul (octBasis i.succ) j = octBasis k.succ := by
        dsimp only [j]
        rw [octMul_basis, octMul_smul_right, octMul_basis, smul_smul, ← Int.cast_mul]
        have hbm : ∀ (a b : Fin 7), b ≠ a →
            (octBasisMul a.succ b.succ).1 * (octBasisMul b.succ (octBasisMul a.succ b.succ).2).1 = 1 ∧
            (octBasisMul b.succ (octBasisMul a.succ b.succ).2).2 = a.succ := by decide +kernel
        rw [(hbm k i hik).1, (hbm k i hik).2]; simp
      have hji : octMul j (octBasis i.succ) = -octBasis k.succ := by
        dsimp only [j]
        rw [octMul_basis, octMul_smul_left, octMul_basis, smul_smul, ← Int.cast_mul]
        have hbm : ∀ (a b : Fin 7), b ≠ a →
            (octBasisMul a.succ b.succ).1 * (octBasisMul (octBasisMul a.succ b.succ).2 b.succ).1 = -1 ∧
            (octBasisMul (octBasisMul a.succ b.succ).2 b.succ).2 = a.succ := by decide +kernel
        rw [(hbm k i hik).1, (hbm k i hik).2]; simp
      have hbi := (B.bi_left_mid (octBasis i.succ) j m).trans (B.bi_mid_right (octBasis i.succ) j m)
      rw [hij, ← hm j (octBasis i.succ), hji, map_neg] at hbi
      have h2 : B.rightMod.rsmul m (octBasis k.succ) + B.rightMod.rsmul m (octBasis k.succ) =
          (2 : ℝ) • B.rightMod.rsmul m (octBasis k.succ) := (two_smul ℝ _).symm
      rw [← h2]
      apply sub_eq_zero.mp
      have hbi0 : (L.lsmul (octBasis k.succ) m - L.lsmul (octBasis i.succ) (L.lsmul j m)) -
          (-B.rightMod.rsmul m (octBasis k.succ) - B.rightMod.rsmul m (octBasis k.succ)) = 0 :=
        sub_eq_zero.mpr hbi
      have hneg := congrArg Neg.neg hbi0
      rw [neg_zero] at hneg
      rw [show -((L.lsmul (octBasis k.succ) m - L.lsmul (octBasis i.succ) (L.lsmul j m)) -
          (-B.rightMod.rsmul m (octBasis k.succ) - B.rightMod.rsmul m (octBasis k.succ))) =
          L.lsmul (octBasis i.succ) (L.lsmul j m) -
          (L.lsmul (octBasis k.succ) m + (B.rightMod.rsmul m (octBasis k.succ) + B.rightMod.rsmul m (octBasis k.succ))) by abel] at hneg
      exact hneg
    intro k i₁ i₂ h1 h2
    rw [hval k i₁ h1, hval k i₂ h2]
  -- Now show `coordP L r.succ m = 0` and `coordM L r.succ m = 0` for all `r : Fin 7`!
  have hzero_imag : ∀ r : Fin 7, coordP L r.succ m = 0 ∧ coordM L r.succ m = 0 := by
    -- Helper: compute `coordP L t (e_i ((e_k e_i) m))` and `coordM L t (e_i ((e_k e_i) m))`
    have hcoeffP : ∀ (k i : Fin 7) (t : Fin 8),
        coordP L t (L.lsmul (octBasis i.succ) (L.lsmul (octMul (octBasis k.succ) (octBasis i.succ)) m)) =
          ∑ r : Fin 8, (octMul (octBasis i.succ) (octMul (octMul (octBasis k.succ) (octBasis i.succ)) (octBasis r)) t) • coordP L r m := by
      intro k i t
      conv_lhs => rw [decomp_id L m]
      rw [map_add, map_add, map_add, map_sum, map_sum, map_sum, map_sum, map_sum, map_sum]
      have hM0 : ∑ r : Fin 8,
          coordP L t (L.lsmul (octBasis i.succ) (L.lsmul (octMul (octBasis k.succ) (octBasis i.succ)) (LOp L r (coordM L r m)))) = 0 := by
        apply Finset.sum_eq_zero; intro r _
        have hv := coordM_mem_conjAssocL L r m
        rw [← hv (octBasis r) (octMul (octBasis k.succ) (octBasis i.succ)),
          ← hv _ (octBasis i.succ), coordP_lsmul_conj _ hv t]
      rw [hM0, add_zero]
      apply Finset.sum_congr rfl; intro r _
      have hu := coordP_mem_assocL L r m
      rw [← hu (octMul (octBasis k.succ) (octBasis i.succ)) (octBasis r),
        ← hu (octBasis i.succ) _, coordP_lsmul_assoc _ hu t]
    have hcoeffM : ∀ (k i : Fin 7) (t : Fin 8),
        coordM L t (L.lsmul (octBasis i.succ) (L.lsmul (octMul (octBasis k.succ) (octBasis i.succ)) m)) =
          ∑ r : Fin 8, (octMul (octMul (octBasis r) (octMul (octBasis k.succ) (octBasis i.succ))) (octBasis i.succ) t) • coordM L r m := by
      intro k i t
      conv_lhs => rw [decomp_id L m]
      rw [map_add, map_add, map_add, map_sum, map_sum, map_sum, map_sum, map_sum, map_sum]
      have hP0 : ∑ r : Fin 8,
          coordM L t (L.lsmul (octBasis i.succ) (L.lsmul (octMul (octBasis k.succ) (octBasis i.succ)) (LOp L r (coordP L r m)))) = 0 := by
        apply Finset.sum_eq_zero; intro r _
        have hu := coordP_mem_assocL L r m
        rw [← hu (octMul (octBasis k.succ) (octBasis i.succ)) (octBasis r),
          ← hu (octBasis i.succ) _, coordM_lsmul_assoc _ hu t]
      rw [hP0, zero_add]
      apply Finset.sum_congr rfl; intro r _
      have hv := coordM_mem_conjAssocL L r m
      rw [← hv (octBasis r) (octMul (octBasis k.succ) (octBasis i.succ)),
        ← hv _ (octBasis i.succ), coordM_lsmul_conj _ hv t]
    -- Helper: for explicit `(k, i₁, i₂, t)` where `i₁ ≠ k`, `i₂ ≠ k`, the sum picks out ONLY `r.succ` with opposite signs!
    -- Wait: check sign ±2 — even cleaner, allow `c ≠ 0` (either `+2` or `-2`)!
    have hkill' : ∀ (r k i₁ i₂ : Fin 7) (tP tM : Fin 8) (cP cM : ℝ), i₁ ≠ k → i₂ ≠ k → cP ≠ 0 → cM ≠ 0 →
        (∀ s : Fin 8,
          octMul (octBasis i₁.succ) (octMul (octMul (octBasis k.succ) (octBasis i₁.succ)) (octBasis s)) tP -
          octMul (octBasis i₂.succ) (octMul (octMul (octBasis k.succ) (octBasis i₂.succ)) (octBasis s)) tP =
            if s = r.succ then cP else 0) →
        (∀ s : Fin 8,
          octMul (octMul (octBasis s) (octMul (octBasis k.succ) (octBasis i₁.succ))) (octBasis i₁.succ) tM -
          octMul (octMul (octBasis s) (octMul (octBasis k.succ) (octBasis i₂.succ))) (octBasis i₂.succ) tM =
            if s = r.succ then cM else 0) →
        coordP L r.succ m = 0 ∧ coordM L r.succ m = 0 := by
      intro r k i₁ i₂ tP tM cP cM h1 h2 hcP0 hcM0 hcP hcM
      have heq := hindep k i₁ i₂ h1 h2
      constructor
      · have h := congrArg (coordP L tP) heq
        rw [hcoeffP k i₁ tP, hcoeffP k i₂ tP, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h
        have hsum : ∑ s : Fin 8,
            ((octMul (octBasis i₁.succ) (octMul (octMul (octBasis k.succ) (octBasis i₁.succ)) (octBasis s)) tP -
              octMul (octBasis i₂.succ) (octMul (octMul (octBasis k.succ) (octBasis i₂.succ)) (octBasis s)) tP) • coordP L s m) = 0 := by
          convert h using 1
          apply Finset.sum_congr rfl; intro s _; rw [sub_smul]
        simp_rw [hcP] at hsum
        rw [Finset.sum_eq_single r.succ] at hsum
        · simp only [↓reduceIte] at hsum
          exact (smul_eq_zero.mp hsum).resolve_left hcP0
        · intro s _ hs; simp [hs]
        · intro h'; exact False.elim (h' (Finset.mem_univ _))
      · have h := congrArg (coordM L tM) heq
        rw [hcoeffM k i₁ tM, hcoeffM k i₂ tM, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h
        have hsum : ∑ s : Fin 8,
            ((octMul (octMul (octBasis s) (octMul (octBasis k.succ) (octBasis i₁.succ))) (octBasis i₁.succ) tM -
              octMul (octMul (octBasis s) (octMul (octBasis k.succ) (octBasis i₂.succ))) (octBasis i₂.succ) tM) • coordM L s m) = 0 := by
          convert h using 1
          apply Finset.sum_congr rfl; intro s _; rw [sub_smul]
        simp_rw [hcM] at hsum
        rw [Finset.sum_eq_single r.succ] at hsum
        · simp only [↓reduceIte] at hsum
          exact (smul_eq_zero.mp hsum).resolve_left hcM0
        · intro s _ hs; simp [hs]
        · intro h'; exact False.elim (h' (Finset.mem_univ _))
    -- Note: for `k = r+1` (mod 7), `i₁ = r` (so `r ∈ ⟨e_k, e_{i₁}⟩`!), `i₂ = r+2` (mod 7, NOT in Fano triple with `(r, r+1)`!),
    -- `tP = tM = (octBasisMul k.succ r.succ).2`!
    -- Wait: `(r, k)` has `e_k * e_r = -e_r * e_k`, so `tP = tM = (octBasisMul k.succ r.succ).2`!
    intro r
    let k : Fin 7 := ⟨(r.1 + 1) % 7, Nat.mod_lt _ (by decide)⟩
    let i₁ : Fin 7 := r
    let i₂ : Fin 7 := ⟨(r.1 + 2) % 7, Nat.mod_lt _ (by decide)⟩
    let t : Fin 8 := (octBasisMul k.succ r.succ).2
    have h1 : i₁ ≠ k := by fin_cases r <;> decide +kernel
    have h2 : i₂ ≠ k := by fin_cases r <;> decide +kernel
    have hex_c : ∃ cP cM : ℝ, cP ≠ 0 ∧ cM ≠ 0 ∧
        (∀ s : Fin 8,
          octMul (octBasis i₁.succ) (octMul (octMul (octBasis k.succ) (octBasis i₁.succ)) (octBasis s)) t -
          octMul (octBasis i₂.succ) (octMul (octMul (octBasis k.succ) (octBasis i₂.succ)) (octBasis s)) t =
            if s = r.succ then cP else 0) ∧
        (∀ s : Fin 8,
          octMul (octMul (octBasis s) (octMul (octBasis k.succ) (octBasis i₁.succ))) (octBasis i₁.succ) t -
          octMul (octMul (octBasis s) (octMul (octBasis k.succ) (octBasis i₂.succ))) (octBasis i₂.succ) t =
            if s = r.succ then cM else 0) := by
      -- Check: for `r = 0` (`e_1`), `k = 1` (`e_2`), `i₁ = 0` (`e_1`), `i₂ = 2` (`e_3`), `t = 4` (`e_2 e_1 = -e_4`):
      -- `e_1 ((e_2 e_1) e_1) = e_1 (-e_2) = -e_4`; `e_3 ((e_2 e_3) e_1) = e_3 (e_5 e_1) = e_3 (-e_6) = +e_4`! Diff = -2!
      -- `(e_1 (e_2 e_1)) e_1 = (-e_2) e_1 = +e_4`; `(e_1 (e_2 e_3)) e_3 = (e_1 e_5) e_3 = e_6 e_3 = -e_4`! Diff = +2!
      refine ⟨-2, -2, by norm_num, by norm_num, ?_, ?_⟩
      · intro s
        have hP : ∀ (a b c : Fin 8),
            octMul (octBasis a) (octMul (octMul (octBasis b) (octBasis a)) (octBasis c)) =
              (((octBasisMul b a).1 * (octBasisMul (octBasisMul b a).2 c).1 *
                (octBasisMul a (octBasisMul (octBasisMul b a).2 c).2).1 : ℤ) : ℝ) •
              octBasis (octBasisMul a (octBasisMul (octBasisMul b a).2 c).2).2 := by
          intro a b c
          rw [octMul_basis, octMul_smul_left, octMul_basis, octMul_smul_right, octMul_smul_right, octMul_basis]
          simp [smul_smul, mul_assoc]
        rw [hP i₁.succ k.succ s, hP i₂.succ k.succ s]
        have hval : ∀ (r : Fin 7) (s : Fin 8),
            let k : Fin 7 := ⟨(r.1 + 1) % 7, Nat.mod_lt _ (by decide)⟩
            let i₁ : Fin 7 := r
            let i₂ : Fin 7 := ⟨(r.1 + 2) % 7, Nat.mod_lt _ (by decide)⟩
            let t : Fin 8 := (octBasisMul k.succ r.succ).2
            (if t = (octBasisMul i₁.succ (octBasisMul (octBasisMul k.succ i₁.succ).2 s).2).2
              then (octBasisMul k.succ i₁.succ).1 * (octBasisMul (octBasisMul k.succ i₁.succ).2 s).1 *
                (octBasisMul i₁.succ (octBasisMul (octBasisMul k.succ i₁.succ).2 s).2).1 else 0) -
            (if t = (octBasisMul i₂.succ (octBasisMul (octBasisMul k.succ i₂.succ).2 s).2).2
              then (octBasisMul k.succ i₂.succ).1 * (octBasisMul (octBasisMul k.succ i₂.succ).2 s).1 *
                (octBasisMul i₂.succ (octBasisMul (octBasisMul k.succ i₂.succ).2 s).2).1 else 0) =
            if s = r.succ then (-2 : ℤ) else 0 := by decide +kernel
        have hv := congrArg (Int.cast (R := ℝ)) (hval r s)
        simpa [k, i₁, i₂, t, octBasis, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] using hv
      · intro s
        have hM : ∀ (a b c : Fin 8),
            octMul (octMul (octBasis c) (octMul (octBasis b) (octBasis a))) (octBasis a) =
              (((octBasisMul b a).1 * (octBasisMul c (octBasisMul b a).2).1 *
                (octBasisMul (octBasisMul c (octBasisMul b a).2).2 a).1 : ℤ) : ℝ) •
              octBasis (octBasisMul (octBasisMul c (octBasisMul b a).2).2 a).2 := by
          intro a b c
          rw [octMul_basis, octMul_smul_right, octMul_basis, octMul_smul_left, octMul_smul_left, octMul_basis]
          simp [smul_smul, mul_assoc]
        rw [hM i₁.succ k.succ s, hM i₂.succ k.succ s]
        have hval : ∀ (r : Fin 7) (s : Fin 8),
            let k : Fin 7 := ⟨(r.1 + 1) % 7, Nat.mod_lt _ (by decide)⟩
            let i₁ : Fin 7 := r
            let i₂ : Fin 7 := ⟨(r.1 + 2) % 7, Nat.mod_lt _ (by decide)⟩
            let t : Fin 8 := (octBasisMul k.succ r.succ).2
            (if t = (octBasisMul (octBasisMul s (octBasisMul k.succ i₁.succ).2).2 i₁.succ).2
              then (octBasisMul k.succ i₁.succ).1 * (octBasisMul s (octBasisMul k.succ i₁.succ).2).1 *
                (octBasisMul (octBasisMul s (octBasisMul k.succ i₁.succ).2).2 i₁.succ).1 else 0) -
            (if t = (octBasisMul (octBasisMul s (octBasisMul k.succ i₂.succ).2).2 i₂.succ).2
              then (octBasisMul k.succ i₂.succ).1 * (octBasisMul s (octBasisMul k.succ i₂.succ).2).1 *
                (octBasisMul (octBasisMul s (octBasisMul k.succ i₂.succ).2).2 i₂.succ).1 else 0) =
            if s = r.succ then (-2 : ℤ) else 0 := by decide +kernel
        have hv := congrArg (Int.cast (R := ℝ)) (hval r s)
        simpa [k, i₁, i₂, t, octBasis, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] using hv
    rcases hex_c with ⟨cP, cM, hcP0, hcM0, hcP, hcM⟩
    exact hkill' r k i₁ i₂ t t cP cM h1 h2 hcP0 hcM0 hcP hcM
  -- Therefore `m = coordP L 0 m + coordM L 0 m ∈ assocL L ⊔ conjAssocL L`!
  rw [decomp_id L m]
  have hP : ∑ i : Fin 8, LOp L i (coordP L i m) = coordP L 0 m := by
    rw [Finset.sum_eq_single (0 : Fin 8)]
    · simp [LOp_zero]
    · intro i _ hi
      cases i using Fin.cases with
      | zero => exact False.elim (hi rfl)
      | succ r => rw [(hzero_imag r).1, map_zero]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hM : ∑ i : Fin 8, LOp L i (coordM L i m) = coordM L 0 m := by
    rw [Finset.sum_eq_single (0 : Fin 8)]
    · simp [LOp_zero]
    · intro i _ hi
      cases i using Fin.cases with
      | zero => exact False.elim (hi rfl)
      | succ r => rw [(hzero_imag r).2, map_zero]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hP, hM]
  exact Submodule.add_mem_sup (coordP_mem_assocL L 0 m) (coordM_mem_conjAssocL L 0 m)

/-- Lemma 4.6: `conjAssocR B.rightMod ≤ conjAssocL B.leftMod` (and by `revBimodule`, equality!). -/
private lemma bimod_conjAssocR_le_conjAssocL {M : Type} [AddCommGroup M] [Module ℝ M] (B : OctBimodule M) :
    conjAssocR B.rightMod ≤ conjAssocL B.leftMod := by
  intro m hm
  rcases Submodule.mem_sup.mp (bimod_conjAssocR_le_sup B hm) with ⟨α, hα, β, hβ, rfl⟩
  have hαR : α ∈ assocR B.rightMod := bimod_assocL_eq_assocR B ▸ hα
  -- Use quaternionic triple `i = e_1, j = e_2, k = e_4` (`e_1 e_2 = e_4`, `e_2 e_4 = e_1`, `e_4 e_1 = e_2`)!
  let ei := octBasis 1
  let ej := octBasis 2
  let ek := octBasis 4
  have hij : octMul ei ej = ek := by funext r; fin_cases r <;> simp [ei, ej, ek, octMul, octBasis]
  have hji : octMul ej ei = -ek := by funext r; fin_cases r <;> simp [ei, ej, ek, octMul, octBasis]
  have hjk : octMul ej ek = ei := by funext r; fin_cases r <;> simp [ei, ej, ek, octMul, octBasis]
  have hkj : octMul ek ej = -ei := by funext r; fin_cases r <;> simp [ei, ej, ek, octMul, octBasis]
  have hki : octMul ek ei = ej := by funext r; fin_cases r <;> simp [ei, ej, ek, octMul, octBasis]
  have hik : octMul ei ek = -ej := by funext r; fin_cases r <;> simp [ei, ej, ek, octMul, octBasis]
  have hkk : octMul ek ek = -octOne := by funext r; fin_cases r <;> simp [ek, octMul, octBasis, octOne]
  have hjj : octMul ej ej = -octOne := by funext r; fin_cases r <;> simp [ej, octMul, octBasis, octOne]
  -- Step 1: `(β i) j = -2 (α k) - β k`
  have hβij : B.rightMod.rsmul (B.rightMod.rsmul β ei) ej =
      (-2 : ℝ) • B.rightMod.rsmul α ek - B.rightMod.rsmul β ek := by
    have h1 := hm ej ei
    rw [hji, map_neg, map_add] at h1
    simp only [LinearMap.add_apply, map_add, ← hαR ei ej, hij] at h1
    have h2 : B.rightMod.rsmul α ek + B.rightMod.rsmul (B.rightMod.rsmul β ei) ej =
        -(B.rightMod.rsmul α ek + B.rightMod.rsmul β ek) := by
      simpa using h1.symm
    have htwo : (2 : ℝ) • B.rightMod.rsmul α ek = B.rightMod.rsmul α ek + B.rightMod.rsmul α ek := two_smul ℝ _
    rw [neg_smul, htwo]
    have := eq_sub_of_add_eq' h2
    convert this using 1; abel
  -- Step 2: From `[i, j, β] = [β, i, j]`, deduce `β k = -k (α + β)`!
  have hβk : B.rightMod.rsmul β ek = -B.leftMod.lsmul ek (α + β) := by
    have hbi := (B.bi_left_mid ei ej β).trans (B.bi_mid_right ei ej β)
    rw [hij, ← hβ ej ei, hji, map_neg, LinearMap.neg_apply, hβij] at hbi
    have hαk : B.rightMod.rsmul α ek = B.leftMod.lsmul ek α := (bimod_comm_assoc B hα ek).symm
    rw [hαk] at hbi
    -- `2 k β = -2 k α - 2 β k` -> `2 (β k + k (α + β)) = 0`!
    have h2 : (2 : ℝ) • (B.rightMod.rsmul β ek + B.leftMod.lsmul ek (α + β)) = 0 := by
      rw [two_smul, map_add]
      have hbi' : (B.leftMod.lsmul ek β + B.leftMod.lsmul ek β) -
          (-(B.leftMod.lsmul ek α + B.leftMod.lsmul ek α) - B.rightMod.rsmul β ek - B.rightMod.rsmul β ek) = 0 := by
        rw [sub_eq_zero]
        have htwo : (-2 : ℝ) • B.leftMod.lsmul ek α = -(B.leftMod.lsmul ek α + B.leftMod.lsmul ek α) := by
          rw [neg_smul, two_smul]
        rw [htwo] at hbi
        convert hbi using 1; abel
      convert hbi' using 1; abel
    exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp h2).resolve_left (by norm_num))
  -- Step 3: For any `v` (`v = ej` and `v = ek`), from `[k, v, β] = [v, β, k]`, deduce
  -- `(v β) k = -(v k) (α + β)`!
  have hvβk : ∀ v : Octonion, B.rightMod.rsmul (B.leftMod.lsmul v β) ek =
      -B.leftMod.lsmul (octMul v ek) (α + β) := by
    intro v
    have hbi := B.bi_left_mid ek v β
    rw [← hβ v ek, hβk, map_neg, sub_neg_eq_add, map_add, map_add, ← hα v ek, ← hβ ek v] at hbi
    -- `hbi : (kv)β - (vk)β = (vβ)k + (vk)α + (kv)β`!
    rw [map_add]
    have := eq_sub_of_add_eq (by
      have : B.rightMod.rsmul (B.leftMod.lsmul v β) ek +
          (B.leftMod.lsmul (octMul v ek) α + B.leftMod.lsmul (octMul ek v) β) =
          B.leftMod.lsmul (octMul ek v) β - B.leftMod.lsmul (octMul v ek) β := by
        convert hbi.symm using 1
      exact this)
    convert this using 1; abel
  -- Step 4: Consider `[k, i, j β] = [i, j β, k]`!
  -- LHS = `(ki)(jβ) - k(i(jβ)) = j(jβ) - k((ji)β) = (j^2)β - k((-k)β) = -β + k(kβ) = -β + (k^2)β = -2β`!
  -- RHS = `(i(jβ))k - i((jβ)k) = ((-k)β)k - i((-i)(α + β)) = -(kβ)k + i(i(α + β))`
  --     = `-(-(k^2)(α + β)) + (i^2)(α + β)` = `-(α + β) - (α + β) = -2α - 2β`!
  have hbi := B.bi_left_mid ek ei (B.leftMod.lsmul ej β)
  have hLHS : B.leftMod.lsmul (octMul ek ei) (B.leftMod.lsmul ej β) -
      B.leftMod.lsmul ek (B.leftMod.lsmul ei (B.leftMod.lsmul ej β)) = -(β + β) := by
    rw [hki, ← hβ ej ej, hjj, map_neg, LinearMap.neg_apply, B.leftMod.one_lsmul]
    rw [← hβ ej ei, hji, map_neg, LinearMap.neg_apply, map_neg, ← hβ ek ek, hkk, map_neg, LinearMap.neg_apply,
      B.leftMod.one_lsmul]
    abel
  have hRHS : B.rightMod.rsmul (B.leftMod.lsmul ei (B.leftMod.lsmul ej β)) ek -
      B.leftMod.lsmul ei (B.rightMod.rsmul (B.leftMod.lsmul ej β) ek) = -((α + β) + (α + β)) := by
    rw [← hβ ej ei, hji, map_neg, LinearMap.neg_apply, map_neg, LinearMap.neg_apply,
      hvβk ek, hkk, map_neg, LinearMap.neg_apply, B.leftMod.one_lsmul, neg_neg,
      hvβk ej, hjk, map_neg, sub_neg_eq_add]
    have hii : B.leftMod.lsmul ei (B.leftMod.lsmul ei (α + β)) = -(α + β) := by
      have := congrArg (fun f : M →ₗ[ℝ] M => f (α + β)) (LOp_sq_imag B.leftMod ⟨0, by decide⟩)
      simpa [ei, LOp] using this
    rw [hii]; abel
  rw [hLHS, hRHS] at hbi
  have h2α : (2 : ℝ) • α = 0 := by
    rw [two_smul]
    have : -(β + β) + ((α + β) + (α + β)) = 0 := by rw [hbi, neg_add_cancel]
    convert this using 1; abel
  have hα0 : α = 0 := (smul_eq_zero.mp h2α).resolve_left (by norm_num)
  simpa [hα0] using hβ

private lemma bimod_conjAssocL_eq_conjAssocR {M : Type} [AddCommGroup M] [Module ℝ M] (B : OctBimodule M) :
    conjAssocL B.leftMod = conjAssocR B.rightMod := by
  apply le_antisymm
  · have h := bimod_conjAssocR_le_conjAssocL (revBimodule B)
    rw [(revBimodule_conjAssoc B).1, (revBimodule_conjAssoc B).2] at h
    exact h
  · exact bimod_conjAssocR_le_conjAssocL B

/-- Lemma 4.6b / Lemma 4.6 (`thm:conjclosed`): For `m ∈ conjAssocL B.leftMod`, `(a m) b = (a b̄) m`. -/
private lemma bimod_conj_right_formula {M : Type} [AddCommGroup M] [Module ℝ M] (B : OctBimodule M)
    {m : M} (hm : m ∈ conjAssocL B.leftMod) (a b : Octonion) :
    B.rightMod.rsmul (B.leftMod.lsmul a m) b = B.leftMod.lsmul (octMul a (octConj b)) m := by
  have hmR : m ∈ conjAssocR B.rightMod := bimod_conjAssocL_eq_conjAssocR B ▸ hm
  -- Step 1: `m · b = b̄ · m`
  have h1 : ∀ c : Octonion, B.rightMod.rsmul m c = B.leftMod.lsmul (octConj c) m := by
    have hbas : ∀ i : Fin 8, B.rightMod.rsmul m (octBasis i) = B.leftMod.lsmul (octConj (octBasis i)) m := by
      intro i
      cases i using Fin.cases with
      | zero => rw [octBasis_zero, octConj_one, B.rightMod.rsmul_one, B.leftMod.one_lsmul]
      | succ i =>
        -- Pick `u, v` with `u v = e_{i+1}`, `v u = -e_{i+1}` (from the 7 Fano triples!)
        have hex : ∃ u v : Octonion, octMul u v = octBasis i.succ ∧ octMul v u = -octBasis i.succ := by
          fin_cases i
          · refine ⟨octBasis 2, octBasis 4, ?_, ?_⟩ <;> (funext r; fin_cases r <;> simp [octMul, octBasis])
          · refine ⟨octBasis 4, octBasis 1, ?_, ?_⟩ <;> (funext r; fin_cases r <;> simp [octMul, octBasis])
          · refine ⟨octBasis 5, octBasis 2, ?_, ?_⟩ <;> (funext r; fin_cases r <;> simp [octMul, octBasis])
          · refine ⟨octBasis 1, octBasis 2, ?_, ?_⟩ <;> (funext r; fin_cases r <;> simp [octMul, octBasis])
          · refine ⟨octBasis 2, octBasis 3, ?_, ?_⟩ <;> (funext r; fin_cases r <;> simp [octMul, octBasis])
          · refine ⟨octBasis 3, octBasis 4, ?_, ?_⟩ <;> (funext r; fin_cases r <;> simp [octMul, octBasis])
          · refine ⟨octBasis 4, octBasis 5, ?_, ?_⟩ <;> (funext r; fin_cases r <;> simp [octMul, octBasis])
        rcases hex with ⟨u, v, huv, hvu⟩
        have hbi := (B.bi_left_mid u v m).trans (B.bi_mid_right u v m)
        rw [← hm v u, ← hmR v u, huv, hvu, map_neg, map_neg, LinearMap.neg_apply] at hbi
        have hconj_e : octConj (octBasis i.succ) = -octBasis i.succ := by
          funext r; fin_cases i <;> fin_cases r <;> simp [octConj, octBasis]
        rw [hconj_e, map_neg, LinearMap.neg_apply]
        have h2 : (2 : ℝ) • (B.rightMod.rsmul m (octBasis i.succ) + B.leftMod.lsmul (octBasis i.succ) m) = 0 := by
          rw [two_smul]
          have : (B.leftMod.lsmul (octBasis i.succ) m + B.leftMod.lsmul (octBasis i.succ) m) -
              (-B.rightMod.rsmul m (octBasis i.succ) - B.rightMod.rsmul m (octBasis i.succ)) = 0 := by
            rw [sub_eq_zero]; convert hbi using 1; abel
          convert this using 1; abel
        exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp h2).resolve_left (by norm_num))
    intro c
    conv_lhs => rw [oct_eq_sum c]
    conv_rhs => rw [oct_eq_sum c]
    have hcsum : octConj (∑ i : Fin 8, c i • octBasis i) = ∑ i : Fin 8, c i • octConj (octBasis i) := by
      have : ∀ S : Finset (Fin 8), octConj (∑ i ∈ S, c i • octBasis i) = ∑ i ∈ S, c i • octConj (octBasis i) := by
        intro S; induction S using Finset.induction_on with
        | empty => funext k; simp [octConj]
        | insert x S hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, octConj_add, octConj_smul, ih]
      exact this Finset.univ
    rw [hcsum]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    apply Finset.sum_congr rfl; intro i _; rw [hbas i]
  -- Step 2: General `b` by expanding `b` in basis `e_0..e_7`
  have hbas2 : ∀ i : Fin 8, B.rightMod.rsmul (B.leftMod.lsmul a m) (octBasis i) =
      B.leftMod.lsmul (octMul a (octConj (octBasis i))) m := by
    intro i
    cases i using Fin.cases with
    | zero => rw [octBasis_zero, octConj_one, B.rightMod.rsmul_one, octMul_one_right]
    | succ i =>
      have hconj_e : octConj (octBasis i.succ) = -octBasis i.succ := by
        funext r; fin_cases i <;> fin_cases r <;> simp [octConj, octBasis]
      have hbi := B.bi_left_mid (octBasis i.succ) a m
      rw [← hm a (octBasis i.succ), h1 (octBasis i.succ), hconj_e, map_neg, LinearMap.neg_apply,
        map_neg, sub_neg_eq_add, ← hm (octBasis i.succ) a] at hbi
      have hmul_neg : octMul a (-octBasis i.succ) = -octMul a (octBasis i.succ) := by
        simpa using octMul_smul_right (-1) a (octBasis i.succ)
      rw [hconj_e, hmul_neg, map_neg, LinearMap.neg_apply]
      -- `hbi : (b a) m - (a b) m = (a m) b + (b a) m` -> `(a m) b = -(a b) m`!
      have := eq_sub_of_add_eq hbi.symm
      convert this using 1; abel
  conv_lhs => rw [oct_eq_sum b]
  conv_rhs => rw [oct_eq_sum b]
  have hcsum : octConj (∑ i : Fin 8, b i • octBasis i) = ∑ i : Fin 8, b i • octConj (octBasis i) := by
    have : ∀ S : Finset (Fin 8), octConj (∑ i ∈ S, b i • octBasis i) = ∑ i ∈ S, b i • octConj (octBasis i) := by
      intro S; induction S using Finset.induction_on with
      | empty => funext k; simp [octConj]
      | insert x S hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, octConj_add, octConj_smul, ih]
    exact this Finset.univ
  rw [hcsum, octMul_sum_right]
  simp_rw [octMul_smul_right]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  apply Finset.sum_congr rfl; intro i _; rw [hbas2 i]

/-- Theorem 4.7: For every `𝕆`-bimodule `M`, `conjAssocL = ⊥` and `conjAssocR = ⊥`. -/
private lemma bimod_conjAssoc_eq_bot {M : Type} [AddCommGroup M] [Module ℝ M] (B : OctBimodule M) :
    conjAssocL B.leftMod = ⊥ ∧ conjAssocR B.rightMod = ⊥ := by
  have hL : conjAssocL B.leftMod = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro m hm
    let u := octBasis 1
    let v := octBasis 2
    let w := octBasis 3
    have hbi := B.bi_left_mid u v (B.leftMod.lsmul w m)
    rw [← hm w (octMul u v), ← hm w v, ← hm (octMul w v) u] at hbi
    rw [bimod_conj_right_formula B hm (octMul w v) u, bimod_conj_right_formula B hm w u,
      ← hm (octMul w (octConj u)) v] at hbi
    have hLHS_oct : octMul w (octMul u v) - octMul (octMul w v) u = 0 := by
      funext r; fin_cases r <;> simp [u, v, w, octMul, octBasis]
    have hRHS_oct : octMul (octMul w v) (octConj u) - octMul (octMul w (octConj u)) v = (-2 : ℝ) • octBasis 6 := by
      funext r; fin_cases r <;> (simp [u, v, w, octMul, octConj, octBasis]; try norm_num)
    rw [← LinearMap.sub_apply, ← map_sub, hLHS_oct, map_zero, LinearMap.zero_apply,
      ← LinearMap.sub_apply, ← map_sub, hRHS_oct, map_smul, LinearMap.smul_apply] at hbi
    have he6m : B.leftMod.lsmul (octBasis 6) m = 0 :=
      (smul_eq_zero.mp hbi.symm).resolve_left (by norm_num)
    have hsq := congrArg (fun f : M →ₗ[ℝ] M => f m) (LOp_sq_imag B.leftMod ⟨5, by decide⟩)
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply, LOp] at hsq
    change B.leftMod.lsmul (octBasis 6) (B.leftMod.lsmul (octBasis 6) m) = -m at hsq
    rw [he6m, map_zero] at hsq
    exact neg_eq_zero.mp hsq.symm
  exact ⟨hL, (bimod_conjAssocL_eq_conjAssocR B).symm.trans hL⟩

/-- Corollary 4.8: A left `𝕆`-module admits a bimodule structure iff `conjAssocL L = ⊥`,
and the compatible right action is unique. -/
private lemma main_part4 :
    ∀ (M : Type) [AddCommGroup M] [Module ℝ M] (L : LeftOctModule M),
      ((∃ B : OctBimodule M, B.leftMod = L) ↔ conjAssocL L = ⊥) ∧
      (∀ B₁ B₂ : OctBimodule M, B₁.leftMod = L → B₂.leftMod = L → B₁.rightMod = B₂.rightMod) := by
  intro M _ _ L
  -- Helper: when `conjAssocL L = ⊥`, any `B` with `B.leftMod = L` satisfies the explicit formula for `rsmul`
  have huniq_formula : ∀ (B : OctBimodule M) (hBL : B.leftMod = L) (m : M) (p : Octonion),
      B.rightMod.rsmul m p = ∑ i : Fin 8, L.lsmul (octMul (octBasis i) p) (coordP L i m) := by
    intro B hBL m p
    have hbot : conjAssocL L = ⊥ := hBL ▸ (bimod_conjAssoc_eq_bot B).1
    have hM0 : ∀ i : Fin 8, coordM L i m = 0 := fun i =>
      (Submodule.mem_bot ℝ).mp (hbot ▸ coordM_mem_conjAssocL L i m)
    conv_lhs => rw [decomp_id L m]
    simp_rw [hM0, map_zero, Finset.sum_const_zero, add_zero]
    rw [map_sum]
    simp only [LinearMap.sum_apply]
    apply Finset.sum_congr rfl; intro i _
    have hu : coordP L i m ∈ assocL B.leftMod := hBL.symm ▸ coordP_mem_assocL L i m
    have huR : coordP L i m ∈ assocR B.rightMod := bimod_assocL_eq_assocR B ▸ hu
    have hcomm1 : LOp L i (coordP L i m) = B.rightMod.rsmul (coordP L i m) (octBasis i) := by
      have := bimod_comm_assoc B hu (octBasis i)
      rwa [hBL] at this
    have hcomm2 : B.rightMod.rsmul (coordP L i m) (octMul (octBasis i) p) =
        L.lsmul (octMul (octBasis i) p) (coordP L i m) := by
      have := (bimod_comm_assoc B hu (octMul (octBasis i) p)).symm
      rwa [hBL] at this
    rw [hcomm1, ← huR (octBasis i) p, hcomm2]
  constructor
  · constructor
    · rintro ⟨B, rfl⟩
      exact (bimod_conjAssoc_eq_bot B).1
    · intro hbot
      have hM0 : ∀ m : M, ∀ i : Fin 8, coordM L i m = 0 := fun m i =>
        (Submodule.mem_bot ℝ).mp (hbot ▸ coordM_mem_conjAssocL L i m)
      have hdecomp_p : ∀ m : M, m = ∑ i : Fin 8, LOp L i (coordP L i m) := fun m => by
        have h := decomp_id L m
        simp_rw [hM0 m, map_zero, Finset.sum_const_zero, add_zero] at h
        exact h
      -- Define the canonical right action `rsmul m p = ∑ i, (e_i * p) · coordP i m`
      let rsmul : M →ₗ[ℝ] Octonion →ₗ[ℝ] M :=
        { toFun := fun m =>
            { toFun := fun p => ∑ i : Fin 8, L.lsmul (octMul (octBasis i) p) (coordP L i m)
              map_add' := fun p q => by
                simp_rw [octMul_add_right, map_add, LinearMap.add_apply, Finset.sum_add_distrib]
              map_smul' := fun c p => by
                simp_rw [octMul_smul_right, map_smul, LinearMap.smul_apply, Finset.smul_sum, RingHom.id_apply] }
          map_add' := fun x y => by
            apply LinearMap.ext; intro p
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, Finset.sum_add_distrib]
          map_smul' := fun c x => by
            apply LinearMap.ext; intro p
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply] }
      have hrsmul_lsmul : ∀ (a p : Octonion) {u : M}, u ∈ assocL L →
          rsmul (L.lsmul a u) p = L.lsmul (octMul a p) u := by
        intro a p u hu
        dsimp only [rsmul, LinearMap.coe_mk, AddHom.coe_mk]
        simp_rw [coordP_lsmul_assoc a hu]
        conv_rhs => rw [oct_eq_sum a, octMul_sum_left]
        simp_rw [octMul_smul_left, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
      let R : RightOctModule M :=
        { rsmul := rsmul
          rsmul_one := fun m => by
            dsimp only [rsmul, LinearMap.coe_mk, AddHom.coe_mk]
            simp_rw [octMul_one_right]
            exact (hdecomp_p m).symm
          alt_right := fun m p q => by
            conv_lhs => rw [hdecomp_p m]
            conv_rhs => rw [hdecomp_p m]
            simp only [map_sum, LinearMap.sum_apply, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl; intro i _
            have hu := coordP_mem_assocL L i m
            rw [hrsmul_lsmul _ p hu, hrsmul_lsmul _ q hu, hrsmul_lsmul _ (octMul p q) hu,
              hrsmul_lsmul _ q hu, hrsmul_lsmul _ p hu, hrsmul_lsmul _ (octMul q p) hu,
              ← LinearMap.sub_apply, ← map_sub, ← LinearMap.sub_apply, ← map_sub,
              ← LinearMap.neg_apply, ← map_neg, octMul_alt_right (octBasis i) p q] }
      refine ⟨{
        leftMod := L
        rightMod := R
        bi_left_mid := fun p q m => by
          conv_lhs => rw [hdecomp_p m]
          conv_rhs => rw [hdecomp_p m]
          simp only [map_sum, LinearMap.sum_apply, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro i _
          have hu := coordP_mem_assocL L i m
          dsimp only [R]
          rw [← hu (octMul p q) (octBasis i), ← hu q (octBasis i), ← hu p (octMul q (octBasis i)),
            hrsmul_lsmul _ p hu, hrsmul_lsmul _ p hu, ← hu q (octMul (octBasis i) p),
            ← LinearMap.sub_apply, ← map_sub, ← LinearMap.sub_apply, ← map_sub,
            octMul_alt_cyclic p q (octBasis i)]
        bi_mid_right := fun p q m => by
          conv_lhs => rw [hdecomp_p m]
          conv_rhs => rw [hdecomp_p m]
          simp only [map_sum, LinearMap.sum_apply, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro i _
          have hu := coordP_mem_assocL L i m
          dsimp only [R]
          rw [← hu q (octBasis i), hrsmul_lsmul _ p hu, hrsmul_lsmul _ p hu,
            ← hu q (octMul (octBasis i) p), hrsmul_lsmul _ q hu, hrsmul_lsmul _ (octMul p q) hu,
            ← LinearMap.sub_apply, ← map_sub, ← LinearMap.sub_apply, ← map_sub,
            octMul_alt_cyclic q (octBasis i) p] }, rfl⟩
  · intro B₁ B₂ h1 h2
    cases B₁ with | mk L₁ R₁ bm1 br1 =>
    cases B₂ with | mk L₂ R₂ bm2 br2 =>
    dsimp only at h1 h2
    subst h1; subst h2
    cases R₁ with | mk r1 ro1 ra1 =>
    cases R₂ with | mk r2 ro2 ra2 =>
    dsimp only
    congr 1
    apply LinearMap.ext; intro m
    apply LinearMap.ext; intro p
    exact (huniq_formula ⟨L₂, ⟨r1, ro1, ra1⟩, bm1, br1⟩ rfl m p).trans
      (huniq_formula ⟨L₂, ⟨r2, ro2, ra2⟩, bm2, br2⟩ rfl m p).symm

end OMA.P_arxiv_2006_11822

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_11822.main :=
  open OMA.P_arxiv_2006_11822 in ⟨main_part1, main_part2, fun _ _ _ B => ⟨bimod_assocL_eq_assocR B,
    fun p _ hm => bimod_comm_assoc B hm p, bimod_conjAssoc_eq_bot B⟩, main_part4⟩
