import OMAReductions.R_mo_26916_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-26916.lean (author @zhoubobby)
-- The declarations in 
namespace OMA.S_mo_26916

namespace FourSquareConnectivity

open Quaternion

theorem transitive_of_cofinite_cycle {G X : Type*} [Group G] [MulAction G X]
    (a : X) (g : G)
    (cycle : ∀ x y : X, x ≠ a → y ≠ a → ∃ n : ℕ, (g ^ n) • x = y)
    (moves : ∃ h : G, h • a ≠ a) :
    ∀ x y : X, ∃ h : G, h • x = y := by
  classical
  obtain ⟨h, hh⟩ := moves
  have reaches (y : X) : ∃ k : G, k • a = y := by
    by_cases hy : y = a
    · exact ⟨1, (one_smul G a).trans hy.symm⟩
    · obtain ⟨n, hn⟩ := cycle (h • a) y hh hy
      exact ⟨g ^ n * h, (mul_smul _ _ _).trans hn⟩
  intro x y
  obtain ⟨kx, hx⟩ := reaches x
  obtain ⟨ky, hy⟩ := reaches y
  refine ⟨ky * kx⁻¹, ?_⟩
  rw [← hx, mul_smul, inv_smul_smul, hy]

theorem transitive_of_prime_dvd_card {G X : Type*} [Group G] [Finite G] [MulAction G X]
    [Fintype X] [FaithfulSMul G X] {p : ℕ} (hp : p.Prime)
    (hcard : Fintype.card X = p + 1) (hdvd : p ∣ Nat.card G)
    (moves : ∀ a : X, ∃ h : G, h • a ≠ a) :
    ∀ x y : X, ∃ h : G, h • x = y := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := G) p hdvd
  let f := MulAction.toPermHom G X
  have hf : Function.Injective f := fun u v huv =>
    eq_of_smul_eq_smul fun a : X => congrArg (fun e : Equiv.Perm X => e a) huv
  have hord : orderOf (f g) = p := (orderOf_injective f hf g).trans hg
  have hc : (f g).IsCycle := by
    apply Equiv.Perm.isCycle_of_prime_order'
    · rwa [hord]
    · rw [hord, hcard]
      have := hp.two_le
      omega
  have hsize : ((f g).supportᶜ : Finset X).card = 1 := by
    rw [Finset.card_compl, ← hc.orderOf, hord, hcard]
    omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hsize
  refine transitive_of_cofinite_cycle a g (fun x y hx hy => ?_) (moves a)
  have hmov (z : X) (hz : z ≠ a) : (f g) z ≠ z := by
    apply Equiv.Perm.mem_support.mp
    by_contra! hm
    have hc : z ∈ ((f g).supportᶜ : Finset X) := Finset.mem_compl.mpr hm
    rw [ha, Finset.mem_singleton] at hc
    exact hz hc
  obtain ⟨n, hn⟩ := hc.exists_pow_eq (hmov x hx) (hmov y hy)
  refine ⟨n, ?_⟩
  rw [← map_pow] at hn
  exact hn

section GeneratorArithmetic

variable (R : Type*) [CommRing R]

theorem quaternion_mk_mul (r i j k r' i' j' k' : R) :
    (⟨r, i, j, k⟩ : Quaternion R) * ⟨r', i', j', k'⟩ =
      ⟨r * r' - i * i' - j * j' - k * k',
        r * i' + i * r' + j * k' - k * j',
        r * j' - i * k' + j * r' + k * i',
        r * k' + i * j' - j * i' + k * r'⟩ := by
  exact Quaternion.ext _ _ (Quaternion.re_mul _ _) (Quaternion.imI_mul _ _)
    (Quaternion.imJ_mul _ _) (Quaternion.imK_mul _ _)

theorem quaternion_mk_sub (r i j k r' i' j' k' : R) :
    (⟨r, i, j, k⟩ : Quaternion R) - ⟨r', i', j', k'⟩ =
      ⟨r - r', i - i', j - j', k - k'⟩ := rfl

def normThreeA : Quaternion R := ⟨0, 1, 1, 1⟩
def normThreeB : Quaternion R := ⟨0, -1, 1, 1⟩
def normThreeC : Quaternion R := ⟨0, 1, -1, 1⟩

theorem norm_three_a : normSq (normThreeA R) = 3 := by
  rw [normSq_def']
  change (0 : R) ^ 2 + (1 : R) ^ 2 + (1 : R) ^ 2 + (1 : R) ^ 2 = 3
  ring

theorem norm_three_b : normSq (normThreeB R) = 3 := by
  rw [normSq_def']
  change (0 : R) ^ 2 + (-1 : R) ^ 2 + (1 : R) ^ 2 + (1 : R) ^ 2 = 3
  ring

theorem norm_three_c : normSq (normThreeC R) = 3 := by
  rw [normSq_def']
  change (0 : R) ^ 2 + (1 : R) ^ 2 + (-1 : R) ^ 2 + (1 : R) ^ 2 = 3
  ring

theorem quaternion_mk_mul_values (r i j k r' i' j' k' a b c d : R)
    (hr : r * r' - i * i' - j * j' - k * k' = a)
    (hi : r * i' + i * r' + j * k' - k * j' = b)
    (hj : r * j' - i * k' + j * r' + k * i' = c)
    (hk : r * k' + i * j' - j * i' + k * r' = d) :
    (⟨r, i, j, k⟩ : Quaternion R) * ⟨r', i', j', k'⟩ = ⟨a, b, c, d⟩ :=
  (quaternion_mk_mul R r i j k r' i' j' k').trans (Quaternion.ext _ _ hr hi hj hk)

theorem quaternion_mk_sub_values (r i j k r' i' j' k' a b c d : R)
    (hr : r - r' = a) (hi : i - i' = b) (hj : j - j' = c) (hk : k - k' = d) :
    (⟨r, i, j, k⟩ : Quaternion R) - ⟨r', i', j', k'⟩ = ⟨a, b, c, d⟩ :=
  (quaternion_mk_sub R r i j k r' i' j' k').trans (Quaternion.ext _ _ hr hi hj hk)

private theorem normThree_ab :
    normThreeA R * normThreeB R = ⟨-1, 0, -2, 2⟩ := by
  unfold normThreeA normThreeB
  apply quaternion_mk_mul_values <;> ring

private theorem normThree_ba :
    normThreeB R * normThreeA R = ⟨-1, 0, 2, -2⟩ := by
  unfold normThreeA normThreeB
  apply quaternion_mk_mul_values <;> ring

private theorem normThree_ac :
    normThreeA R * normThreeC R = ⟨-1, 2, 0, -2⟩ := by
  unfold normThreeA normThreeC
  apply quaternion_mk_mul_values <;> ring

theorem commutator_norm :
    normSq (normThreeA R * normThreeB R - normThreeB R * normThreeA R) = 32 := by
  have hsub : normThreeA R * normThreeB R - normThreeB R * normThreeA R =
      ⟨0, 0, -4, 4⟩ := by
    calc
      _ = (⟨-1, 0, -2, 2⟩ : Quaternion R) - ⟨-1, 0, 2, -2⟩ :=
        congrArg₂ (· - ·) (normThree_ab R) (normThree_ba R)
      _ = _ := by apply quaternion_mk_sub_values <;> ring
  calc
    _ = normSq (⟨0, 0, -4, 4⟩ : Quaternion R) :=
      congrArg (fun z : Quaternion R => normSq z) hsub
    _ = 32 := (Quaternion.normSq_def' (⟨0, 0, -4, 4⟩ : Quaternion R)).trans (by
      change (0 : R) ^ 2 + (0 : R) ^ 2 + (-4 : R) ^ 2 + (4 : R) ^ 2 = 32
      ring)

theorem product_commutator_norm :
    normSq ((normThreeA R * normThreeB R) * (normThreeA R * normThreeC R) -
      (normThreeA R * normThreeC R) * (normThreeA R * normThreeB R)) = 192 := by
  have habac : (normThreeA R * normThreeB R) * (normThreeA R * normThreeC R) =
      ⟨5, 2, 6, 4⟩ := by
    calc
      _ = (⟨-1, 0, -2, 2⟩ : Quaternion R) * ⟨-1, 2, 0, -2⟩ :=
        congrArg₂ (· * ·) (normThree_ab R) (normThree_ac R)
      _ = _ := by apply quaternion_mk_mul_values <;> ring
  have hacab : (normThreeA R * normThreeC R) * (normThreeA R * normThreeB R) =
      ⟨5, -6, -2, -4⟩ := by
    calc
      _ = (⟨-1, 2, 0, -2⟩ : Quaternion R) * ⟨-1, 0, -2, 2⟩ :=
        congrArg₂ (· * ·) (normThree_ac R) (normThree_ab R)
      _ = _ := by apply quaternion_mk_mul_values <;> ring
  have hsub := (congrArg₂ (· - ·) habac hacab).trans
    (show (⟨5, 2, 6, 4⟩ : Quaternion R) - ⟨5, -6, -2, -4⟩ = ⟨0, 8, 8, 8⟩ by
      apply quaternion_mk_sub_values <;> ring)
  calc
    _ = normSq (⟨0, 8, 8, 8⟩ : Quaternion R) :=
      congrArg (fun z : Quaternion R => normSq z) hsub
    _ = 192 := (Quaternion.normSq_def' (⟨0, 8, 8, 8⟩ : Quaternion R)).trans (by
      change (0 : R) ^ 2 + (8 : R) ^ 2 + (8 : R) ^ 2 + (8 : R) ^ 2 = 192
      ring)

theorem product_low_powers (n : Fin 5) :
    ((normThreeA R * normThreeB R) ^ (n.val + 1)).imJ =
      ![(-2 : R), 4, 10, -56, 22] n := by
  let q : Quaternion R := ⟨-1, 0, -2, 2⟩
  rw [normThree_ab R]
  change (q ^ (n.val + 1)).imJ = _
  have h1 : q ^ 1 = q := pow_one q
  have h2 : q ^ 2 = ⟨-7, 0, 4, -4⟩ := by
    refine (pow_succ q 1).trans ((congrArg (fun z => z * q) h1).trans ?_)
    change (⟨-1, 0, -2, 2⟩ : Quaternion R) * ⟨-1, 0, -2, 2⟩ = ⟨-7, 0, 4, -4⟩
    apply quaternion_mk_mul_values <;> ring
  have h3 : q ^ 3 = ⟨23, 0, 10, -10⟩ := by
    refine (pow_succ q 2).trans ((congrArg (fun z => z * q) h2).trans ?_)
    change (⟨-7, 0, 4, -4⟩ : Quaternion R) * ⟨-1, 0, -2, 2⟩ = ⟨23, 0, 10, -10⟩
    apply quaternion_mk_mul_values <;> ring
  have h4 : q ^ 4 = ⟨17, 0, -56, 56⟩ := by
    refine (pow_succ q 3).trans ((congrArg (fun z => z * q) h3).trans ?_)
    change (⟨23, 0, 10, -10⟩ : Quaternion R) * ⟨-1, 0, -2, 2⟩ = ⟨17, 0, -56, 56⟩
    apply quaternion_mk_mul_values <;> ring
  have h5 : q ^ 5 = ⟨-241, 0, 22, -22⟩ := by
    refine (pow_succ q 4).trans ((congrArg (fun z => z * q) h4).trans ?_)
    change (⟨17, 0, -56, 56⟩ : Quaternion R) * ⟨-1, 0, -2, 2⟩ = ⟨-241, 0, 22, -22⟩
    apply quaternion_mk_mul_values <;> ring
  fin_cases n
  · exact congrArg (fun z : Quaternion R => z.imJ) h1
  · exact congrArg (fun z : Quaternion R => z.imJ) h2
  · exact congrArg (fun z : Quaternion R => z.imJ) h3
  · exact congrArg (fun z : Quaternion R => z.imJ) h4
  · exact congrArg (fun z : Quaternion R => z.imJ) h5

theorem generator_product_low_powers_ac (n : Fin 5) :
    ((normThreeA R * normThreeC R) ^ (n.val + 1)).imI =
      ![(2 : R), -4, -10, 56, -22] n := by
  let q : Quaternion R := ⟨-1, 2, 0, -2⟩
  rw [normThree_ac R]
  change (q ^ (n.val + 1)).imI = _
  have h1 : q ^ 1 = q := pow_one q
  have h2 : q ^ 2 = ⟨-7, -4, 0, 4⟩ := by
    refine (pow_succ q 1).trans ((congrArg (fun z => z * q) h1).trans ?_)
    change (⟨-1, 2, 0, -2⟩ : Quaternion R) * ⟨-1, 2, 0, -2⟩ = ⟨-7, -4, 0, 4⟩
    apply quaternion_mk_mul_values <;> ring
  have h3 : q ^ 3 = ⟨23, -10, 0, 10⟩ := by
    refine (pow_succ q 2).trans ((congrArg (fun z => z * q) h2).trans ?_)
    change (⟨-7, -4, 0, 4⟩ : Quaternion R) * ⟨-1, 2, 0, -2⟩ = ⟨23, -10, 0, 10⟩
    apply quaternion_mk_mul_values <;> ring
  have h4 : q ^ 4 = ⟨17, 56, 0, -56⟩ := by
    refine (pow_succ q 3).trans ((congrArg (fun z => z * q) h3).trans ?_)
    change (⟨23, -10, 0, 10⟩ : Quaternion R) * ⟨-1, 2, 0, -2⟩ = ⟨17, 56, 0, -56⟩
    apply quaternion_mk_mul_values <;> ring
  have h5 : q ^ 5 = ⟨-241, -22, 0, 22⟩ := by
    refine (pow_succ q 4).trans ((congrArg (fun z => z * q) h4).trans ?_)
    change (⟨17, 56, 0, -56⟩ : Quaternion R) * ⟨-1, 2, 0, -2⟩ = ⟨-241, -22, 0, 22⟩
    apply quaternion_mk_mul_values <;> ring
  fin_cases n
  · exact congrArg (fun z : Quaternion R => z.imI) h1
  · exact congrArg (fun z : Quaternion R => z.imI) h2
  · exact congrArg (fun z : Quaternion R => z.imI) h3
  · exact congrArg (fun z : Quaternion R => z.imI) h4
  · exact congrArg (fun z : Quaternion R => z.imI) h5

end GeneratorArithmetic

theorem large_stabilizer_orbit_signature
    (N r : ℕ) (size stab : Fin r → ℕ)
    (hN : 6 ≤ N) (hs : ∀ i, 0 < size i) (ht : ∀ i, 2 ≤ stab i)
    (hp : ∀ i, size i * stab i = N)
    (total : ∑ i, (N - size i) = 2 * (N - 1))
    (i : Fin r) (hi : 6 ≤ stab i) :
    (r = 2 ∧ ∀ j, size j = 1) ∨
      (size i = 2 ∧ ∀ j, 6 ≤ stab j → j = i) := by
  have bound (j : Fin r) (n : ℕ) (hn : n ≤ stab j) : n * size j ≤ N := calc
    n * size j = size j * n := Nat.mul_comm _ _
    _ ≤ size j * stab j := Nat.mul_le_mul_left _ hn
    _ = N := hp j
  have bound2 (j : Fin r) : 2 * size j ≤ N := bound j 2 (ht j)
  have bound6 : 6 * size i ≤ N := bound i 6 hi
  have hrN : r * N ≤ 4 * (N - 1) := calc
    r * N = ∑ _j : Fin r, N := by simp
    _ ≤ ∑ j : Fin r, 2 * (N - size j) := by
      apply Finset.sum_le_sum
      intro j _
      have := bound2 j
      omega
    _ = 4 * (N - 1) := by rw [← Finset.mul_sum, total]; omega
  have hr : r ≤ 3 := by
    by_contra! h
    have h4r := Nat.mul_le_mul_right N (show 4 ≤ r by omega)
    omega
  interval_cases r
  · exact Fin.elim0 i
  · have h0 := hs 0
    simp [Fin.sum_univ_one] at total
    omega
  · have h0 := hs 0
    have h1 := hs 1
    have hb0 := bound2 0
    have hb1 := bound2 1
    simp [Fin.sum_univ_two] at total
    change N - size 0 + (N - size 1) = 2 * (N - 1) at total
    have h01 : size 0 = 1 ∧ size 1 = 1 := by omega
    left
    refine ⟨rfl, fun j => ?_⟩
    fin_cases j
    · exact h01.1
    · exact h01.2
  · right
    have haux (k l : Fin 3)
        (hsum : size i + size k + size l = N + 2) :
        size i = 2 ∧ stab k = 2 ∧ stab l = 2 := by
      have hk := bound2 k
      have hl := bound2 l
      have htk := ht k
      have htl := ht l
      have hk2 : stab k = 2 := by
        by_contra! h
        have hkb := bound k 3 (by omega)
        omega
      have hl2 : stab l = 2 := by
        by_contra! h
        have hlb := bound l 3 (by omega)
        omega
      have hpk := hp k
      have hpl := hp l
      rw [hk2, mul_comm] at hpk
      rw [hl2, mul_comm] at hpl
      exact ⟨by omega, hk2, hl2⟩
    have hb0 := bound2 0
    have hb1 := bound2 1
    have hb2 := bound2 2
    have hsum : size 0 + size 1 + size 2 = N + 2 := by
      simp [Fin.sum_univ_three] at total
      omega
    fin_cases i
    · obtain ⟨hi2, h1, h2⟩ := haux 1 2 (by simpa using hsum)
      refine ⟨hi2, fun j hj => ?_⟩
      fin_cases j
      · rfl
      · change 6 ≤ stab 1 at hj
        omega
      · change 6 ≤ stab 2 at hj
        omega
    · obtain ⟨hi2, h0, h2⟩ := haux 0 2 (by change size 1 + _ + _ = _; omega)
      refine ⟨hi2, fun j hj => ?_⟩
      fin_cases j
      · change 6 ≤ stab 0 at hj
        omega
      · rfl
      · change 6 ≤ stab 2 at hj
        omega
    · obtain ⟨hi2, h0, h1⟩ := haux 0 1 (by change size 2 + _ + _ = _; omega)
      refine ⟨hi2, fun j hj => ?_⟩
      fin_cases j
      · change 6 ≤ stab 0 at hj
        omega
      · change 6 ≤ stab 1 at hj
        omega
      · rfl

section SplitQuaternion

open Matrix

variable {R : Type*} [CommRing R]

def splitMatrix (a b : R) (q : Quaternion R) : Matrix (Fin 2) (Fin 2) R :=
  !![q.re + a * q.imI - b * q.imK, b * q.imI + q.imJ + a * q.imK;
     b * q.imI - q.imJ + a * q.imK, q.re - a * q.imI + b * q.imK]

theorem splitMatrix_mul (a b : R) (hs : a ^ 2 + b ^ 2 = -1)
    (x y : Quaternion R) :
    splitMatrix a b (x * y) = splitMatrix a b x * splitMatrix a b y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [splitMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination -(x.imI * y.imI + x.imK * y.imK) * hs
  · linear_combination (x.imK * y.imI - x.imI * y.imK) * hs
  · linear_combination (x.imI * y.imK - x.imK * y.imI) * hs
  · linear_combination -(x.imI * y.imI + x.imK * y.imK) * hs

theorem det_splitMatrix (a b : R) (hs : a ^ 2 + b ^ 2 = -1) (q : Quaternion R) :
    (splitMatrix a b q).det = normSq q := by
  simp [splitMatrix, Matrix.det_fin_two, normSq_def']
  linear_combination -(q.imI ^ 2 + q.imK ^ 2) * hs

theorem splitMatrix_injective [IsDomain R] (a b : R) (hs : a ^ 2 + b ^ 2 = -1)
    (h2 : (2 : R) ≠ 0) : Function.Injective (splitMatrix a b) := by
  intro x y h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 0) h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 1) h
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 1 0) h
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 1 1) h
  simp [splitMatrix] at h00 h01 h10 h11
  have hre : x.re = y.re := by
    apply mul_left_cancel₀ h2
    linear_combination h00 + h11
  have hj : x.imJ = y.imJ := by
    apply mul_left_cancel₀ h2
    linear_combination h01 - h10
  refine Quaternion.ext x y hre ?_ hj ?_
  · apply neg_injective
    linear_combination a * h00 + b * h01 - a * hre - b * hj -
      (x.imI - y.imI) * hs
  · apply neg_injective
    linear_combination -b * h00 + a * h01 + b * hre - a * hj -
      (x.imK - y.imK) * hs

theorem splitMatrix_star (a b : R) (q : Quaternion R) :
    splitMatrix a b (star q) = (splitMatrix a b q).adjugate := by
  rw [Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [splitMatrix] <;> ring

end SplitQuaternion

section ProjectiveTransport

open Matrix
open scoped MatrixGroups LinearAlgebra.Projectivization

variable {F : Type*} [Field F]

theorem rank_one_of_nonzero_singular (M : (Matrix (Fin 2) (Fin 2) F)) (hM : M ≠ 0) (hdet : M.det = 0) :
    Module.finrank F M.mulVecLin.range = 1 := by
  have hnR : M.mulVecLin.range ≠ ⊥ := by
    intro h
    apply hM
    apply Matrix.toLin'.injective
    simpa [Matrix.toLin'_apply'] using LinearMap.range_eq_bot.mp h
  have hnK : M.mulVecLin.ker ≠ ⊥ := by
    intro h
    have hi := LinearMap.ker_eq_bot.mp h
    have hu := Matrix.mulVec_injective_iff_isUnit.mp hi
    simpa [hdet] using (M.isUnit_iff_isUnit_det.mp hu)
  have hrpos : 0 < Module.finrank F M.mulVecLin.range :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hnR)
  have hkpos : 0 < Module.finrank F M.mulVecLin.ker :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hnK)
  have hdim := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  simp [Module.finrank_fin_fun] at hdim
  omega

noncomputable def imageLine (M : (Matrix (Fin 2) (Fin 2) F)) (hM : M ≠ 0) (hdet : M.det = 0) : (Projectivization F (Fin 2 → F)) :=
  Projectivization.mk'' M.mulVecLin.range (rank_one_of_nonzero_singular M hM hdet)

theorem imageLine_submodule (M : (Matrix (Fin 2) (Fin 2) F)) (hM : M ≠ 0) (hdet : M.det = 0) :
    (imageLine M hM hdet).submodule = M.mulVecLin.range := by
  simp [imageLine, Projectivization.submodule_mk'']

theorem adjugate_mul_eq_zero_of_range_eq (M N : (Matrix (Fin 2) (Fin 2) F)) (hd : N.det = 0)
    (he : M.mulVecLin.range = N.mulVecLin.range) : N.adjugate * M = 0 := by
  apply Matrix.toLin'.injective
  rw [map_zero, Matrix.toLin'_apply', Matrix.mulVecLin_mul]
  apply LinearMap.ext
  intro x
  have hm : M.mulVecLin x ∈ N.mulVecLin.range := by
    rw [← he]
    exact ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := hm
  have hproduct : N.adjugate * N = 0 := by rw [Matrix.adjugate_mul, hd, zero_smul]
  have hz := congrArg (fun A : (Matrix (Fin 2) (Fin 2) F) => A.mulVecLin y) hproduct
  rw [Matrix.mulVecLin_mul, LinearMap.comp_apply, hy] at hz
  simpa [Matrix.mulVecLin_mul] using hz

theorem projective_smul_submodule (A : GL (Fin 2) F) (L : (Projectivization F (Fin 2 → F))) :
    ((Matrix.ProjGenLinGroup.mk A) • L).submodule = L.submodule.map (A : (Matrix (Fin 2) (Fin 2) F)).mulVecLin := by
  induction L using Projectivization.ind with
  | h v hv =>
      rw [Projectivization.PGL.mk_smul_mk, Projectivization.submodule_mk,
        Projectivization.submodule_mk, Submodule.map_span, Set.image_singleton] <;> rfl

theorem projective_smul_range (A : GL (Fin 2) F) (L : (Projectivization F (Fin 2 → F))) (M : (Matrix (Fin 2) (Fin 2) F))
    (h : L.submodule = M.mulVecLin.range) :
    ((Matrix.ProjGenLinGroup.mk A) • L).submodule = ((A : (Matrix (Fin 2) (Fin 2) F)) * M).mulVecLin.range := by
  rw [projective_smul_submodule, h, Matrix.mulVecLin_mul, LinearMap.range_comp]

end ProjectiveTransport

section ReduceQuaternion

def reduceQuaternion (p : ℕ) (q : Quaternion ℤ) : Quaternion (ZMod p) :=
  ⟨q.re, q.imI, q.imJ, q.imK⟩

theorem reduceQuaternion_mul (p : ℕ) (x y : Quaternion ℤ) :
    reduceQuaternion p (x * y) = reduceQuaternion p x * reduceQuaternion p y := by
  have h :
      reduceQuaternion p x * reduceQuaternion p y =
        ⟨(x.re : ZMod p) * y.re - (x.imI : ZMod p) * y.imI -
          (x.imJ : ZMod p) * y.imJ - (x.imK : ZMod p) * y.imK,
         (x.re : ZMod p) * y.imI + (x.imI : ZMod p) * y.re +
          (x.imJ : ZMod p) * y.imK - (x.imK : ZMod p) * y.imJ,
         (x.re : ZMod p) * y.imJ - (x.imI : ZMod p) * y.imK +
          (x.imJ : ZMod p) * y.re + (x.imK : ZMod p) * y.imI,
         (x.re : ZMod p) * y.imK + (x.imI : ZMod p) * y.imJ -
          (x.imJ : ZMod p) * y.imI + (x.imK : ZMod p) * y.re⟩ :=
    quaternion_mk_mul (ZMod p) _ _ _ _ _ _ _ _
  rw [h]
  apply Quaternion.ext
  · change ((x * y).re : ZMod p) = _
    rw [Quaternion.re_mul]
    push_cast
    rfl
  · change ((x * y).imI : ZMod p) = _
    rw [Quaternion.imI_mul]
    push_cast
    rfl
  · change ((x * y).imJ : ZMod p) = _
    rw [Quaternion.imJ_mul]
    push_cast
    rfl
  · change ((x * y).imK : ZMod p) = _
    rw [Quaternion.imK_mul]
    push_cast
    rfl

theorem reduceQuaternion_star (p : ℕ) (x : Quaternion ℤ) :
    reduceQuaternion p (star x) = star (reduceQuaternion p x) := by
  apply QuaternionAlgebra.ext
  · change ((star x).re : ZMod p) = (star (reduceQuaternion p x)).re
    rw [Quaternion.re_star, Quaternion.re_star] <;> rfl
  · change ((star x).imI : ZMod p) = (star (reduceQuaternion p x)).imI
    rw [Quaternion.imI_star, Quaternion.imI_star, Int.cast_neg] <;> rfl
  · change ((star x).imJ : ZMod p) = (star (reduceQuaternion p x)).imJ
    rw [Quaternion.imJ_star, Quaternion.imJ_star, Int.cast_neg] <;> rfl
  · change ((star x).imK : ZMod p) = (star (reduceQuaternion p x)).imK
    rw [Quaternion.imK_star, Quaternion.imK_star, Int.cast_neg] <;> rfl

theorem normSq_reduceQuaternion (p : ℕ) (x : Quaternion ℤ) :
    normSq (reduceQuaternion p x) = ((normSq x : ℤ) : ZMod p) := by
  rw [Quaternion.normSq_def', Quaternion.normSq_def']
  simp [reduceQuaternion]

theorem multiple_of_reduction_zero (p : ℕ) (x : Quaternion ℤ)
    (h : reduceQuaternion p x = 0) : ∃ u : Quaternion ℤ, x = (p : ℤ) • u := by
  have hr : (x.re : ZMod p) = 0 := congrArg (fun q : Quaternion (ZMod p) => q.re) h
  have hi : (x.imI : ZMod p) = 0 := congrArg (fun q : Quaternion (ZMod p) => q.imI) h
  have hj : (x.imJ : ZMod p) = 0 := congrArg (fun q : Quaternion (ZMod p) => q.imJ) h
  have hk : (x.imK : ZMod p) = 0 := congrArg (fun q : Quaternion (ZMod p) => q.imK) h
  obtain ⟨r, hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hr
  obtain ⟨i, hi⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hi
  obtain ⟨j, hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hj
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hk
  exact ⟨⟨r, i, j, k⟩, Quaternion.ext _ _ hr hi hj hk⟩

theorem reduceQuaternion_nonzero_of_norm_prime {p : ℕ} (hp : p.Prime)
    (x : Quaternion ℤ) (hx : normSq x = p) : reduceQuaternion p x ≠ 0 := by
  intro h
  obtain ⟨u, hu⟩ := multiple_of_reduction_zero _ _ h
  rw [hu, normSq_smul] at hx
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hdiv : (p : ℤ) * ((p : ℤ) * normSq u) = (p : ℤ) * 1 := by
    simpa [pow_two, mul_assoc] using hx
  have hc := mul_left_cancel₀ hp0 hdiv
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hu0 : (0 : ℤ) ≤ normSq u := normSq_nonneg
  by_cases hz : normSq u = 0
  · simp [hz] at hc
  · have hu1 : 1 ≤ normSq u := by omega
    nlinarith

end ReduceQuaternion

theorem positive_word_of_mem_closure {G A : Type*} [Group G] (f : A → G)
    (hi : ∀ a, (f a)⁻¹ = f a) {g : G} (hg : g ∈ Subgroup.closure (Set.range f)) :
    ∃ w : List A, (w.map f).prod = g := by
  have words (g : G) (hg : g ∈ Subgroup.closure (Set.range f)) :
      (∃ w : List A, (w.map f).prod = g) ∧ (∃ w : List A, (w.map f).prod = g⁻¹) := by
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
        obtain ⟨a, rfl⟩ := hg
        exact ⟨⟨[a], by simp⟩, ⟨[a], by simp [hi]⟩⟩
    | one => exact ⟨⟨[], rfl⟩, ⟨[], by simp⟩⟩
    | mul g h _ _ hg hh =>
        obtain ⟨⟨u, hu⟩, ⟨u', hu'⟩⟩ := hg
        obtain ⟨⟨v, hv⟩, ⟨v', hv'⟩⟩ := hh
        exact ⟨⟨u ++ v, by simp [List.prod_append, hu, hv]⟩,
          ⟨v' ++ u', by simp [List.prod_append, hu', hv', mul_inv_rev]⟩⟩
    | inv g _ hg => exact ⟨hg.2, by simpa only [inv_inv] using hg.1⟩
  exact (words g hg).1

section GlobalWordTransport

open Matrix
open scoped MatrixGroups LinearAlgebra.Projectivization

variable {p : ℕ} [Fact p.Prime]

def reductionMatrix (a b : ZMod p) (hs : a ^ 2 + b ^ 2 = -1) :
    Quaternion ℤ →* (Matrix (Fin 2) (Fin 2) (ZMod p)) where
  toFun q := splitMatrix a b (reduceQuaternion p q)
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [reduceQuaternion, splitMatrix, Matrix.one_apply, Quaternion.re_one,
        Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one]
  map_mul' x y := by rw [reduceQuaternion_mul, splitMatrix_mul a b hs]

theorem projective_word_transport
    {A : Type*} (s : A → Quaternion ℤ)
    (a b : ZMod p) (hs : a ^ 2 + b ^ 2 = -1) (h2 : (2 : ZMod p) ≠ 0)
    (ρ : A → GL (Fin 2) (ZMod p))
    (hρ : ∀ t, (ρ t : (Matrix (Fin 2) (Fin 2) (ZMod p))) = reductionMatrix a b hs (s t))
    (hi : ∀ t, (Matrix.ProjGenLinGroup.mk (ρ t))⁻¹ = Matrix.ProjGenLinGroup.mk (ρ t))
    (htrans : ∀ L M : (Projectivization (ZMod p) (Fin 2 → ZMod p)), ∃ g ∈ Subgroup.closure
      (Set.range fun t => Matrix.ProjGenLinGroup.mk (ρ t)), g • L = M)
    (x y : Quaternion ℤ) (hx : normSq x = p) (hy : normSq y = p) :
    ∃ w : List A, ∃ u : Quaternion ℤ, star y * ((w.map s).prod * x) = (p : ℤ) • u := by
  let Ψ := reductionMatrix a b hs
  have hv (z : Quaternion ℤ) (hz : normSq z = p) : Ψ z ≠ 0 ∧ (Ψ z).det = 0 := by
    have hp : p.Prime := Fact.out
    constructor
    · intro h
      apply reduceQuaternion_nonzero_of_norm_prime hp z hz
      apply splitMatrix_injective a b hs h2
      have h0 : splitMatrix a b (0 : Quaternion (ZMod p)) = 0 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [splitMatrix, Quaternion.re_zero, Quaternion.imI_zero,
            Quaternion.imJ_zero, Quaternion.imK_zero]
      exact h.trans h0.symm
    · change (splitMatrix a b (reduceQuaternion p z)).det = 0
      rw [det_splitMatrix a b hs, normSq_reduceQuaternion, hz]
      simp
  obtain ⟨hxn, hxd⟩ := hv x hx
  obtain ⟨hyn, hyd⟩ := hv y hy
  let L := imageLine (Ψ x) hxn hxd
  let M := imageLine (Ψ y) hyn hyd
  obtain ⟨g, hg, hgL⟩ := htrans L M
  obtain ⟨w, hw⟩ := positive_word_of_mem_closure
    (fun t => Matrix.ProjGenLinGroup.mk (ρ t)) hi hg
  let U := (w.map ρ).prod
  have hU : Matrix.ProjGenLinGroup.mk U = g := by
    rw [show U = (w.map ρ).prod from rfl, map_list_prod, List.map_map]
    exact hw
  have wordVal (v : List A) : (↑((v.map ρ).prod) : (Matrix (Fin 2) (Fin 2) (ZMod p))) = Ψ ((v.map s).prod) := by
    induction v with
    | nil => simp
    | cons t v ih => simp only [List.map_cons, List.prod_cons, Matrix.GeneralLinearGroup.coe_mul,
        map_mul, ih, hρ, Ψ]
  have Uval : (U : (Matrix (Fin 2) (Fin 2) (ZMod p))) = Ψ ((w.map s).prod) := wordVal w
  have hL : L.submodule = (Ψ x).mulVecLin.range := imageLine_submodule _ _ _
  have hM : M.submodule = (Ψ y).mulVecLin.range := imageLine_submodule _ _ _
  have hrange : ((U : (Matrix (Fin 2) (Fin 2) (ZMod p))) * Ψ x).mulVecLin.range = (Ψ y).mulVecLin.range := by
    rw [← projective_smul_range U L (Ψ x) hL, hU, hgL, hM]
  have hzero := adjugate_mul_eq_zero_of_range_eq _ _ hyd hrange
  have hstar : Ψ (star y) = (Ψ y).adjugate := by
    change splitMatrix a b (reduceQuaternion p (star y)) =
      (splitMatrix a b (reduceQuaternion p y)).adjugate
    rw [reduceQuaternion_star, splitMatrix_star]
  have hz : Ψ (star y * ((w.map s).prod * x)) = 0 := by
    rw [map_mul, map_mul, hstar, ← Uval]
    exact hzero
  have hzero' : reduceQuaternion p (star y * ((w.map s).prod * x)) = 0 := by
    apply splitMatrix_injective a b hs h2
    have h0 : splitMatrix a b (0 : Quaternion (ZMod p)) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [splitMatrix, Quaternion.re_zero, Quaternion.imI_zero,
          Quaternion.imJ_zero, Quaternion.imK_zero]
    exact hz.trans h0.symm
  exact ⟨w, multiple_of_reduction_zero _ _ hzero'⟩

end GlobalWordTransport

section TwoFixedPoints

open MulAction

def exceptionalPoints (G X : Type*) [Group G] [MulAction G X] :=
  {x : X // ∃ g : G, g ≠ 1 ∧ g • x = x}

instance (G X : Type*) [Group G] [MulAction G X] :
    MulAction G (exceptionalPoints G X) where
  smul g x := ⟨g • x.val, by
    obtain ⟨h, hne, hfix⟩ := x.property
    refine ⟨g * h * g⁻¹, ?_, ?_⟩
    · intro he
      apply hne
      have := congrArg (fun k : G => g⁻¹ * k * g) he
      simpa [mul_assoc] using this
    · simp [mul_smul, hfix]⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

def exceptionalFixedEquiv {G X : Type*} [Group G] [MulAction G X]
    (g : G) (hne : g ≠ 1) :
    fixedBy (exceptionalPoints G X) g ≃ fixedBy X g where
  toFun x := ⟨x.val.val, congrArg Subtype.val x.property⟩
  invFun x := ⟨⟨x.val, ⟨g, hne, x.property⟩⟩, Subtype.ext x.property⟩
  left_inv x := by ext; rfl
  right_inv x := by ext; rfl

theorem exceptionalPoints_finite {G X : Type*} [Group G] [Finite G] [MulAction G X]
    (hfixed : ∀ g : G, g ≠ 1 → Nat.card (fixedBy X g) = 2) :
    Finite (exceptionalPoints G X) := by
  classical
  let T := {g : G // g ≠ 1}
  letI : Finite T := inferInstanceAs (Finite {g : G // g ≠ 1})
  letI (g : T) : Finite (fixedBy X g.val) :=
    Nat.finite_of_card_ne_zero (by rw [hfixed g.val g.property]; decide)
  let f (x : exceptionalPoints G X) : Σ g : T, fixedBy X g.val :=
    ⟨⟨Classical.choose x.property, (Classical.choose_spec x.property).1⟩,
      ⟨x.val, (Classical.choose_spec x.property).2⟩⟩
  apply Finite.of_injective f
  intro x y he
  exact Subtype.ext (congrArg (fun q : Σ g : T, fixedBy X g.val => q.2.val) he)

theorem stabilizer_card_eq_of_same_orbit {G X : Type*} [Group G] [MulAction G X]
    (x y : X) (h : (Quotient.mk'' x : MulAction.orbitRel.Quotient G X) = Quotient.mk'' y) :
    Nat.card (stabilizer G x) = Nat.card (stabilizer G y) := by
  obtain ⟨g, hg⟩ := Quotient.exact h
  rw [← hg, stabilizer_smul_eq_stabilizer_map_conj]
  exact Nat.card_congr
    (Subgroup.equivMapOfInjective (stabilizer G y)
      (MulAut.conj g).toMonoidHom (MulAut.conj g).injective).symm

theorem exceptional_orbit_budget {G X : Type*} [Group G] [MulAction G X]
    [Finite G] [Finite X] (hfixed : ∀ g : G, g ≠ 1 → Nat.card (fixedBy X g) = 2) :
    Nat.card X + 2 * (Nat.card G - 1) =
      Nat.card (MulAction.orbitRel.Quotient G X) * Nat.card G := by
  classical
  letI := Fintype.ofFinite G
  letI := Fintype.ofFinite X
  letI := Fintype.ofFinite (MulAction.orbitRel.Quotient G X)
  letI (g : G) := Fintype.ofFinite (fixedBy X g)
  simp only [Nat.card_eq_fintype_card] at hfixed ⊢
  rw [← MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group]
  symm
  have hs : (∑ g ∈ (Finset.univ : Finset G).erase 1, Fintype.card (fixedBy X g)) =
      ∑ _g ∈ (Finset.univ : Finset G).erase 1, 2 := by
    apply Finset.sum_congr rfl
    intro g hg
    exact hfixed g (Finset.ne_of_mem_erase hg)
  rw [← Finset.sum_erase_add Finset.univ (fun g : G => Fintype.card (fixedBy X g))
    (Finset.mem_univ (1 : G)), hs]
  simp [MulAction.fixedBy_one_eq_univ, Nat.mul_comm, Nat.add_comm] <;> omega

theorem common_fixed_point_of_large_orders {G X : Type*} [Group G] [Finite G]
    [MulAction G X] (hfixed : ∀ g : G, g ≠ 1 → Nat.card (fixedBy X g) = 2)
    (g h : G) (hg : 6 ≤ orderOf g) (hh : 6 ≤ orderOf h) :
    ∃ x : X, g • x = x ∧ h • x = x := by
  classical
  let E := exceptionalPoints G X
  letI : Finite E := exceptionalPoints_finite hfixed
  let Q := MulAction.orbitRel.Quotient G E
  letI := Fintype.ofFinite Q
  let n := Fintype.card Q
  let N := Nat.card G
  let enum := Fintype.equivFin Q
  let size (i : Fin n) := Nat.card (enum.symm i).orbit
  let stab (i : Fin n) := Nat.card (stabilizer G (enum.symm i).out)
  have hN : 6 ≤ N := hg.trans orderOf_le_card
  have hs (i : Fin n) : 0 < size i := by
    let q := enum.symm i
    haveI : Nonempty q.orbit := ⟨⟨q.out, by
      rw [orbitRel.Quotient.mem_orbit]
      exact Quotient.out_eq' q⟩⟩
    exact Nat.card_pos
  have ht (i : Fin n) : 2 ≤ stab i := by
    obtain ⟨a, hne, hfix⟩ := (enum.symm i).out.property
    have hx : a ∈ stabilizer G (enum.symm i).out := Subtype.ext hfix
    haveI : Nontrivial (stabilizer G (enum.symm i).out) :=
      ⟨⟨⟨a, hx⟩, 1, fun he => hne (congrArg Subtype.val he)⟩⟩
    exact Finite.one_lt_card
  have hp (i : Fin n) : size i * stab i = N := by
    let q := enum.symm i
    change Nat.card q.orbit * Nat.card (stabilizer G q.out) = Nat.card G
    rw [orbitRel.Quotient.orbit_eq_orbit_out q Quotient.out_eq']
    letI := Fintype.ofFinite G
    letI := Fintype.ofFinite (orbit G q.out)
    letI := Fintype.ofFinite (stabilizer G q.out)
    simpa only [Nat.card_eq_fintype_card] using
      card_orbit_mul_card_stabilizer_eq_card_group (G := G) q.out
  have hfixedE : ∀ a : G, a ≠ 1 → Nat.card (fixedBy E a) = 2 := by
    intro a ha
    exact (Nat.card_congr (exceptionalFixedEquiv a ha)).trans (hfixed a ha)
  have hsum : (∑ i, size i) = Nat.card E := by
    calc
      (∑ i, size i) = ∑ q : Q, Nat.card q.orbit := by
        exact Fintype.sum_equiv enum.symm _ _ (fun _ => rfl)
      _ = Nat.card E := by
        rw [← Nat.card_sigma]
        exact Nat.card_congr (selfEquivSigmaOrbits' G E).symm
  have hbudget := exceptional_orbit_budget (G := G) (X := E) hfixedE
  change Nat.card E + 2 * (N - 1) = Nat.card Q * N at hbudget
  rw [Nat.card_eq_fintype_card (α := Q), ← hsum] at hbudget
  change (∑ i, size i) + 2 * (N - 1) = n * N at hbudget
  have hcap (i : Fin n) : size i ≤ N := calc
    size i = size i * 1 := (mul_one _).symm
    _ ≤ size i * stab i := Nat.mul_le_mul_left _ (by have := ht i; omega)
    _ = N := hp i
  have hsumBudget : ∑ i, (N - size i) = 2 * (N - 1) := by
    rw [Finset.sum_tsub_distrib _ (fun i _ => hcap i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    change n * N - (∑ i, size i) = 2 * (N - 1)
    rw [← hbudget]
    omega
  have hnot (a : G) (ha : 6 ≤ orderOf a) : a ≠ 1 := by
    rintro rfl
    simp at ha
  have fixed (a : G) (ha : 6 ≤ orderOf a) : ∃ z : E, a • z = z := by
    have hne := hnot a ha
    have hn : Nonempty (fixedBy X a) := Nat.card_pos_iff.mp (by rw [hfixed a hne]; decide) |>.1
    obtain ⟨z⟩ := hn
    exact ⟨⟨z.val, ⟨a, hne, z.property⟩⟩, Subtype.ext z.property⟩
  obtain ⟨x, hx⟩ := fixed g hg
  obtain ⟨y, hy⟩ := fixed h hh
  let quotient (z : E) : Q := Quotient.mk'' z
  have hstab (z : E) (a : G) (ha : 6 ≤ orderOf a) (hz : a • z = z) :
      6 ≤ stab (enum (quotient z)) := by
    have hd : orderOf a ∣ Nat.card (stabilizer G z) :=
      (stabilizer G z).orderOf_dvd_natCard hz
    have hc : orderOf a ≤ Nat.card (stabilizer G z) := Nat.le_of_dvd Nat.card_pos hd
    have he : stab (enum (quotient z)) = Nat.card (stabilizer G z) := by
      change Nat.card (stabilizer G (enum.symm (enum (quotient z))).out) = _
      rw [Equiv.symm_apply_apply]
      apply stabilizer_card_eq_of_same_orbit
      exact Quotient.out_eq' (quotient z)
    rw [he]
    exact ha.trans hc
  have hsig := large_stabilizer_orbit_signature N n size stab hN hs ht hp hsumBudget
    (enum (quotient x)) (hstab x g hg hx)
  have memSelf (z : E) : z ∈ (quotient z).orbit := by
    rw [orbitRel.Quotient.mem_orbit]
  have memSmul (a : G) (z : E) : a • z ∈ (quotient z).orbit := by
    rw [orbitRel.Quotient.mem_orbit, Quotient.eq'']
    exact ⟨a, rfl⟩
  refine ⟨x.val, congrArg Subtype.val hx, ?_⟩
  change (h • x).val = x.val
  apply congrArg (fun z : E => z.val)
  rcases hsig with ⟨_, hsing⟩ | ⟨htwo, huniq⟩
  · have hcx : Nat.card (quotient x).orbit = 1 := by
      simpa [size] using hsing (enum (quotient x))
    haveI : Subsingleton (quotient x).orbit := (Nat.card_eq_one_iff_unique.mp hcx).1
    exact congrArg Subtype.val
      (Subsingleton.elim (⟨h • x, memSmul h x⟩ : (quotient x).orbit) ⟨x, memSelf x⟩)
  · have hq : quotient y = quotient x :=
      enum.injective (huniq _ (hstab y h hh hy))
    have hcx : Nat.card (quotient x).orbit = 2 := by simpa [size] using htwo
    let yy : (quotient x).orbit := ⟨y, hq ▸ memSelf y⟩
    let xx : (quotient x).orbit := ⟨x, memSelf x⟩
    let xy : (quotient x).orbit := ⟨h • x, memSmul h x⟩
    by_cases he : x = y
    · simpa [he] using hy
    have hu := (Nat.card_eq_two_iff' yy).mp hcx
    have hx' : xx ≠ yy := fun he' => he (congrArg Subtype.val he')
    have hxy' : xy ≠ yy := by
      intro he'
      apply he
      have hEq : h • x = y := congrArg Subtype.val he'
      exact (MulAction.injective h) (hEq.trans hy.symm)
    exact congrArg Subtype.val (hu.unique hxy' hx')

end TwoFixedPoints

section AlgebraicProjectiveLine

open Matrix
open scoped MatrixGroups LinearAlgebra.Projectivization

private lemma dickson_not_dvd_orderOf {p : ℕ} {G : Type*} [Group G] [Finite G]
    (hG_tame : ¬p ∣ Nat.card G) (g : G) : ¬p ∣ orderOf g :=
  fun h ↦ hG_tame (h.trans (orderOf_dvd_natCard g))

private lemma dickson_mk_eq_one_of_toLin_eq_smul {F : Type*} [Field F]
    (A : GL (Fin 2) F) (a : F)
    (h : (↑(Matrix.GeneralLinearGroup.toLin A) : Module.End F (Fin 2 → F)) = a • 1) :
    Matrix.ProjGenLinGroup.mk A = 1 := by
  have hmatrix : (A : Matrix (Fin 2) (Fin 2) F) = Matrix.scalar (Fin 2) a := by
    ext i j
    have hv := LinearMap.congr_fun h (Pi.single j 1)
    by_cases hij : i = j
    · subst j
      simpa [Matrix.GeneralLinearGroup.toLin_apply] using congrFun hv i
    · simpa [Matrix.GeneralLinearGroup.toLin_apply, hij] using congrFun hv i
  have ha : a ≠ 0 := by
    intro ha
    apply A.det_ne_zero
    rw [hmatrix, ha]
    simp
  rw [Matrix.ProjGenLinGroup.mk_eq_one,
    Matrix.GeneralLinearGroup.center_eq_range_scalar]
  exact ⟨Units.mk0 a ha, by ext i j; simp [hmatrix]⟩

private lemma dickson_exists_two_eigenvalues
    {F V : Type*} [Field F] [IsAlgClosed F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [Nontrivial V] (f : Module.End F V)
    (hf : f.IsSemisimple) (hnonscalar : ∀ a : F, f ≠ a • 1) :
    ∃ a b : F, a ≠ b ∧ f.HasEigenvalue a ∧ f.HasEigenvalue b := by
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue f
  by_cases hex : ∃ b : F, b ≠ a ∧ f.HasEigenvalue b
  · obtain ⟨b, hba, hb⟩ := hex
    exact ⟨a, b, hba.symm, ha, hb⟩
  · push Not at hex
    have hea : f.eigenspace a = ⊤ := by
      rw [← hf.iSup_eigenspace_eq_top]
      apply le_antisymm (le_iSup (fun b : F => f.eigenspace b) a)
      refine iSup_le fun b => ?_
      by_cases hba : b = a
      · subst b
        exact le_rfl
      · have hb : ¬f.HasEigenvalue b := hex b hba
        have : f.eigenspace b = ⊥ :=
          not_ne_iff.mp (Module.End.hasEigenvalue_iff.not.mp hb)
        simp [this]
    exfalso
    apply hnonscalar a
    rw [← sub_eq_zero]
    have hker : (f - a • 1).ker = ⊤ := by
      simpa only [Module.End.eigenspace_def] using hea
    exact LinearMap.ker_eq_top.mp hker

private lemma dickson_finrank_eigenspace_eq_one
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (f : Module.End F V) (hdim : Module.finrank F V = 2)
    (hnonscalar : ∀ a : F, f ≠ a • 1) {a : F} (ha : f.HasEigenvalue a) :
    Module.finrank F (f.eigenspace a) = 1 := by
  have hge : 1 ≤ Module.finrank F (f.eigenspace a) :=
    Submodule.one_le_finrank_iff.mpr (Module.End.hasEigenvalue_iff.mp ha)
  have hle : Module.finrank F (f.eigenspace a) ≤ 2 :=
    hdim ▸ Submodule.finrank_le (f.eigenspace a)
  have hne : Module.finrank F (f.eigenspace a) ≠ 2 := by
    intro heq
    have htop : f.eigenspace a = ⊤ :=
      Submodule.eq_top_of_finrank_eq (heq.trans hdim.symm)
    apply hnonscalar a
    rw [← sub_eq_zero]
    have hker : (f - a • 1).ker = ⊤ := by
      simpa only [Module.End.eigenspace_def] using htop
    exact LinearMap.ker_eq_top.mp hker
  omega

private lemma dickson_fixed_hasEigenvector {F : Type*} [Field F]
    (A : GL (Fin 2) F)
    (x : MulAction.fixedBy (Projectivization F (Fin 2 → F))
      (Matrix.ProjGenLinGroup.mk A)) :
    ∃ a : F, Module.End.HasEigenvector
      (↑(Matrix.GeneralLinearGroup.toLin A) : Module.End F (Fin 2 → F)) a x.1.rep := by
  have hp := MulAction.mem_fixedBy.mp x.2
  rw [← Projectivization.mk_rep x.1] at hp
  rw [Projectivization.PGL.mk_smul_mk] at hp
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).mp hp
  refine ⟨a, Module.End.hasEigenvector_iff.mpr ⟨?_, x.1.rep_nonzero⟩⟩
  rw [Module.End.mem_eigenspace_iff]
  simpa [Matrix.GeneralLinearGroup.toLin_apply, Units.smul_def,
    Matrix.smul_eq_mulVec] using ha.symm

private lemma dickson_card_fixedBy_mk {F : Type*} [Field F] [IsAlgClosed F]
    (A : GL (Fin 2) F) (hne : Matrix.ProjGenLinGroup.mk A ≠ 1)
    (hsemi : Module.End.IsSemisimple
      (↑(Matrix.GeneralLinearGroup.toLin A) : Module.End F (Fin 2 → F))) :
    Nat.card (MulAction.fixedBy (Projectivization F (Fin 2 → F))
      (Matrix.ProjGenLinGroup.mk A)) = 2 := by
  let f : Module.End F (Fin 2 → F) := Matrix.GeneralLinearGroup.toLin A
  have hnonscalar : ∀ a : F, f ≠ a • 1 := fun a ha =>
    hne (dickson_mk_eq_one_of_toLin_eq_smul A a ha)
  let E := {a : F // f.HasEigenvalue a}
  let ev : MulAction.fixedBy (Projectivization F (Fin 2 → F))
      (Matrix.ProjGenLinGroup.mk A) → E := fun x =>
    ⟨Classical.choose (dickson_fixed_hasEigenvector A x),
      Module.End.hasEigenvalue_of_hasEigenvector
        (Classical.choose_spec (dickson_fixed_hasEigenvector A x))⟩
  have hev (x) : f.HasEigenvector (ev x).1 x.1.rep := by
    exact Classical.choose_spec (dickson_fixed_hasEigenvector A x)
  have hinj : Function.Injective ev := by
    intro x y hxy
    apply Subtype.ext
    apply Projectivization.submodule_injective
    have hxle : x.1.submodule ≤ f.eigenspace (ev x).1 := by
      rw [← Projectivization.mk_rep x.1, Projectivization.submodule_mk,
        Submodule.span_singleton_le_iff_mem]
      exact (Module.End.hasEigenvector_iff.mp (hev x)).1
    have hyle : y.1.submodule ≤ f.eigenspace (ev y).1 := by
      rw [← Projectivization.mk_rep y.1, Projectivization.submodule_mk,
        Submodule.span_singleton_le_iff_mem]
      exact (Module.End.hasEigenvector_iff.mp (hev y)).1
    have hxeq : x.1.submodule = f.eigenspace (ev x).1 :=
      Submodule.eq_of_le_of_finrank_eq hxle <| by
        rw [Projectivization.finrank_submodule]
        exact (dickson_finrank_eigenspace_eq_one f (Module.finrank_fin_fun F)
          hnonscalar (ev x).2).symm
    have hyeq : y.1.submodule = f.eigenspace (ev y).1 :=
      Submodule.eq_of_le_of_finrank_eq hyle <| by
        rw [Projectivization.finrank_submodule]
        exact (dickson_finrank_eigenspace_eq_one f (Module.finrank_fin_fun F)
          hnonscalar (ev y).2).symm
    exact hxeq.trans <| (congrArg (fun z : E => f.eigenspace z.1) hxy).trans hyeq.symm
  let vec : E → Fin 2 → F := fun a =>
    Classical.choose (Module.End.HasEigenvalue.exists_hasEigenvector a.2)
  have hvec (a : E) : f.HasEigenvector a.1 (vec a) :=
    Classical.choose_spec (Module.End.HasEigenvalue.exists_hasEigenvector a.2)
  have hlin : LinearIndependent F vec :=
    f.eigenvectors_linearIndependent {a : F | f.HasEigenvalue a} vec hvec
  let _ : Finite E := hlin.finite
  let _ : Finite (MulAction.fixedBy (Projectivization F (Fin 2 → F))
      (Matrix.ProjGenLinGroup.mk A)) := Finite.of_injective ev hinj
  let _ := Fintype.ofFinite E
  have hE : Nat.card E ≤ 2 := by
    rw [Nat.card_eq_fintype_card]
    simpa only [Module.finrank_fin_fun] using hlin.fintype_card_le_finrank
  have hle := Nat.card_le_card_of_injective ev hinj
  obtain ⟨a, b, hab, ha, hb⟩ :=
    dickson_exists_two_eigenvalues f hsemi hnonscalar
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  obtain ⟨w, hw⟩ := hb.exists_hasEigenvector
  have ha0 : a ≠ 0 := by
    intro ha0
    apply hv.2
    apply (Matrix.GeneralLinearGroup.toLin A).toLinearEquiv.injective
    simpa [f, ha0] using hv.apply_eq_smul
  have hb0 : b ≠ 0 := by
    intro hb0
    apply hw.2
    apply (Matrix.GeneralLinearGroup.toLin A).toLinearEquiv.injective
    simpa [f, hb0] using hw.apply_eq_smul
  have vfix : Projectivization.mk F v hv.2 ∈
      MulAction.fixedBy (Projectivization F (Fin 2 → F))
        (Matrix.ProjGenLinGroup.mk A) := by
    rw [MulAction.mem_fixedBy, Projectivization.PGL.mk_smul_mk,
      Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 a ha0, by
      simpa [f, Matrix.GeneralLinearGroup.toLin_apply, Units.smul_def,
        Matrix.smul_eq_mulVec] using hv.apply_eq_smul.symm⟩
  have wfix : Projectivization.mk F w hw.2 ∈
      MulAction.fixedBy (Projectivization F (Fin 2 → F))
        (Matrix.ProjGenLinGroup.mk A) := by
    rw [MulAction.mem_fixedBy, Projectivization.PGL.mk_smul_mk,
      Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 b hb0, by
      simpa [f, Matrix.GeneralLinearGroup.toLin_apply, Units.smul_def,
        Matrix.smul_eq_mulVec] using hw.apply_eq_smul.symm⟩
  let xv : MulAction.fixedBy (Projectivization F (Fin 2 → F))
      (Matrix.ProjGenLinGroup.mk A) := ⟨Projectivization.mk F v hv.2, vfix⟩
  let xw : MulAction.fixedBy (Projectivization F (Fin 2 → F))
      (Matrix.ProjGenLinGroup.mk A) := ⟨Projectivization.mk F w hw.2, wfix⟩
  have hxvw : xv ≠ xw := by
    intro heq
    have hp : Projectivization.mk F v hv.2 =
        Projectivization.mk F w hw.2 := congrArg Subtype.val heq
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).mp hp
    have hcval : (c : F) • w = v := by simpa [Units.smul_def] using hc
    have hscalar : (c : F) * b = a * (c : F) :=
      (smul_left_injective F hw.2) <| by
        calc
          ((c : F) * b) • w = (c : F) • f w := by rw [hw.apply_eq_smul, mul_smul]
          _ = f ((c : F) • w) := (f.map_smul (c : F) w).symm
          _ = f v := by rw [hcval]
          _ = a • v := hv.apply_eq_smul
          _ = (a * (c : F)) • w := by rw [← hcval, mul_smul]
    apply hab
    apply (mul_left_cancel₀ c.ne_zero)
    calc
      (c : F) * a = a * c := mul_comm _ _
      _ = (c : F) * b := hscalar.symm
  let pair : Fin 2 → MulAction.fixedBy (Projectivization F (Fin 2 → F))
      (Matrix.ProjGenLinGroup.mk A) := ![xv, xw]
  have hpair : Function.Injective pair := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [pair]
  have hge := Nat.card_le_card_of_injective pair hpair
  simp only [Nat.card_fin] at hge
  omega

theorem pgl_faithful (F : Type*) [Field F] :
    FaithfulSMul PGL(2, F) (Projectivization F (Fin 2 → F)) := by
  apply faithfulSMul_iff.2
  intro g hg
  obtain ⟨A, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
  let f : Module.End F (Fin 2 → F) := Matrix.GeneralLinearGroup.toLin A
  obtain ⟨c, hc⟩ := f.exists_eq_smul_id_of_forall_notLinearIndependent fun v => by
    by_cases hv : v = 0
    · simp [hv, linearIndependent_fin2]
    · have hfix := hg (Projectivization.mk F v hv)
      simpa [f, LinearIndependent.pair_iff' hv, Projectivization.PGL.mk_smul_mk,
        Projectivization.mk_eq_mk_iff', Matrix.GeneralLinearGroup.toLin_apply,
        Matrix.smul_eq_mulVec] using! hfix
  exact dickson_mk_eq_one_of_toLin_eq_smul A c hc

theorem pgl_map_injective {F L : Type*} [Field F] [Field L] (e : F →+* L) :
    Function.Injective (Matrix.ProjGenLinGroup.map (n := Fin 2) e) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨A, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
  rw [Matrix.ProjGenLinGroup.map_mk, Matrix.ProjGenLinGroup.mk_eq_one,
    Matrix.GeneralLinearGroup.center_eq_range_scalar] at hg
  obtain ⟨u, hu⟩ := hg
  have hentry (i j : Fin 2) :
      e ((A : Matrix (Fin 2) (Fin 2) F) i j) = if i = j then (u : L) else 0 := by
    have hh := congrArg (fun B : GL (Fin 2) L => (B : Matrix (Fin 2) (Fin 2) L) i j) hu.symm
    simpa [Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply, Matrix.diagonal_apply] using hh
  let r := (A : Matrix (Fin 2) (Fin 2) F) 0 0
  have hr : e r = (u : L) := by simpa [r] using hentry 0 0
  have hA : (A : Matrix (Fin 2) (Fin 2) F) = Matrix.scalar (Fin 2) r := by
    ext i j
    apply e.injective
    by_cases hij : i = j <;> simp [hentry, Matrix.scalar_apply, Matrix.diagonal_apply, hij, hr]
  have hr0 : r ≠ 0 := by
    intro h
    exact u.ne_zero (hr.symm.trans (by simp [h]))
  rw [Matrix.ProjGenLinGroup.mk_eq_one, Matrix.GeneralLinearGroup.center_eq_range_scalar]
  exact ⟨Units.mk0 r hr0, by ext i j; simp [hA]⟩

theorem no_common_fixed_point_of_commutator {F : Type*} [Field F]
    (A B : GL (Fin 2) F)
    (hd : (((A : Matrix (Fin 2) (Fin 2) F) * (B : Matrix (Fin 2) (Fin 2) F)) -
      ((B : Matrix (Fin 2) (Fin 2) F) * (A : Matrix (Fin 2) (Fin 2) F))).det ≠ 0) :
    ∀ x : Projectivization F (Fin 2 → F),
      Matrix.ProjGenLinGroup.mk A • x = x → Matrix.ProjGenLinGroup.mk B • x = x → False := by
  intro x ha hb
  obtain ⟨a, ha⟩ := dickson_fixed_hasEigenvector A ⟨x, ha⟩
  obtain ⟨b, hb⟩ := dickson_fixed_hasEigenvector B ⟨x, hb⟩
  let am := (A : Matrix (Fin 2) (Fin 2) F)
  let bm := (B : Matrix (Fin 2) (Fin 2) F)
  have ha' : am.mulVecLin x.rep = a • x.rep := ha.apply_eq_smul
  have hb' : bm.mulVecLin x.rep = b • x.rep := hb.apply_eq_smul
  have hinj : Function.Injective (am * bm - bm * am).mulVecLin :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
  apply x.rep_nonzero
  apply hinj
  rw [map_zero, ← Matrix.toLin'_apply', map_sub, LinearMap.sub_apply,
    Matrix.toLin'_mul_apply, Matrix.toLin'_mul_apply, Matrix.toLin'_apply',
    Matrix.toLin'_apply', hb', ha']
  simp [← Matrix.toLin'_apply', Matrix.toLin'_apply', ha', hb', smul_smul, mul_comm a b]

variable (p : ℕ) [Fact p.Prime]

private lemma dickson_lift_isSemisimple (A : GL (Fin 2) (AlgebraicClosure (ZMod p))) (m : ℕ)
    (hm : (Matrix.ProjGenLinGroup.mk A) ^ m = 1) (hpm : ¬p ∣ m) :
    Module.End.IsSemisimple
      (↑(Matrix.GeneralLinearGroup.toLin A) : Module.End (AlgebraicClosure (ZMod p)) (Fin 2 → (AlgebraicClosure (ZMod p)))) := by
  have hcenter : A ^ m ∈ Subgroup.center (GL (Fin 2) (AlgebraicClosure (ZMod p))) := by
    rw [← Matrix.ProjGenLinGroup.mk_eq_one]
    simpa only [map_pow] using hm
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hcenter
  obtain ⟨u, hu⟩ := hcenter
  let f : Module.End (AlgebraicClosure (ZMod p)) (Fin 2 → (AlgebraicClosure (ZMod p))) :=
    (Matrix.GeneralLinearGroup.toLin A :
      LinearMap.GeneralLinearGroup (AlgebraicClosure (ZMod p)) (Fin 2 → (AlgebraicClosure (ZMod p))))
  change f.IsSemisimple
  have hpow : f ^ m = algebraMap (AlgebraicClosure (ZMod p)) (Module.End (AlgebraicClosure (ZMod p)) (Fin 2 → (AlgebraicClosure (ZMod p)))) u.1 := by
    apply LinearMap.ext
    intro v
    funext i
    change ((↑((Matrix.GeneralLinearGroup.toLin A) ^ m) :
      Module.End (AlgebraicClosure (ZMod p)) (Fin 2 → (AlgebraicClosure (ZMod p)))) v) i = _
    rw [← map_pow, ← hu]
    simp
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.separable_X_pow_sub_C u.1
      ((CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod p)) p m).not.mpr hpm) u.ne_zero).squarefree
  simp [hpow]

private lemma dickson_card_fixedBy (g : PGL(2, (AlgebraicClosure (ZMod p)))) (hg : g ≠ 1)
    (hpg : ¬p ∣ orderOf g) :
    Nat.card (MulAction.fixedBy (Projectivization (AlgebraicClosure (ZMod p)) (Fin 2 → (AlgebraicClosure (ZMod p)))) g) = 2 := by
  obtain ⟨A, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
  apply dickson_card_fixedBy_mk A hg
  exact dickson_lift_isSemisimple p A (orderOf (Matrix.ProjGenLinGroup.mk A))
    (pow_orderOf_eq_one _) hpg

private lemma dickson_card_fixedBy_subgroup (G : Subgroup (PGL(2, (AlgebraicClosure (ZMod p))))) [Finite G]
    (hG_tame : ¬p ∣ Nat.card G) (g : G) (hg : g ≠ 1) :
    Nat.card (MulAction.fixedBy (Projectivization (AlgebraicClosure (ZMod p)) (Fin 2 → (AlgebraicClosure (ZMod p)))) g) = 2 := by
  change Nat.card (MulAction.fixedBy (Projectivization (AlgebraicClosure (ZMod p)) (Fin 2 → (AlgebraicClosure (ZMod p))))
    (g : PGL(2, (AlgebraicClosure (ZMod p))))) = 2
  apply dickson_card_fixedBy p g (by simpa using hg)
  simpa only [Subgroup.orderOf_coe] using dickson_not_dvd_orderOf hG_tame g

theorem pgl_transitive_from_large_orders
    (G : Subgroup PGL(2, ZMod p)) (g h : G)
    (hg : 6 ≤ orderOf g) (hh : 6 ≤ orderOf h)
    (hclosure : ∀ x : Projectivization (AlgebraicClosure (ZMod p)) (Fin 2 → (AlgebraicClosure (ZMod p))),
      Matrix.ProjGenLinGroup.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) g.val • x = x →
      Matrix.ProjGenLinGroup.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) h.val • x = x → False)
    (hmoves : ∀ x : Projectivization (ZMod p) (Fin 2 → ZMod p), ∃ a : G, a • x ≠ x) :
    ∀ x y : Projectivization (ZMod p) (Fin 2 → ZMod p), ∃ a : G, a • x = y := by
  classical
  letI : Finite (GL (Fin 2) (ZMod p)) := Finite.of_injective _ Units.val_injective
  letI : Finite PGL(2, ZMod p) := Finite.of_surjective _ Matrix.ProjGenLinGroup.mk_surjective
  letI : Finite G := inferInstanceAs (Finite {a // a ∈ G})
  let α := (Matrix.ProjGenLinGroup.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).comp G.subtype
  have hα : Function.Injective α :=
    (pgl_map_injective (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).comp Subtype.coe_injective
  let G' := α.range
  letI : Finite G' := Finite.of_surjective _ α.rangeRestrict_surjective
  let e : G ≃* G' := MonoidHom.ofInjective hα
  have hcard : Nat.card G = Nat.card G' := Nat.card_congr e.toEquiv
  have hpG : p ∣ Nat.card G := by
    by_contra hG
    have hG' : ¬ p ∣ Nat.card G' := by rwa [← hcard]
    obtain ⟨x, hxg, hxh⟩ := common_fixed_point_of_large_orders
      (G := G') (X := Projectivization (AlgebraicClosure (ZMod p)) (Fin 2 → (AlgebraicClosure (ZMod p))))
      (dickson_card_fixedBy_subgroup p G' hG') (e g) (e h)
      (by
        change 6 ≤ orderOf (e.toMonoidHom g)
        rwa [orderOf_injective e.toMonoidHom e.injective])
      (by
        change 6 ≤ orderOf (e.toMonoidHom h)
        rwa [orderOf_injective e.toMonoidHom e.injective])
    exact hclosure x hxg hxh
  let LineBase := Projectivization (ZMod p) (Fin 2 → ZMod p)
  letI : Fintype LineBase := Fintype.ofFinite _
  letI : FaithfulSMul PGL(2, ZMod p) LineBase := pgl_faithful _
  letI : FaithfulSMul G LineBase := inferInstance
  apply transitive_of_prime_dvd_card (Fact.out : p.Prime) _ hpG hmoves
  rw [← Nat.card_eq_fintype_card]
  simpa [LineBase, ZMod.card] using
    (Projectivization.card_of_finrank_two (k := ZMod p) (V := Fin 2 → ZMod p)
      (Module.finrank_fin_fun (ZMod p)))

end AlgebraicProjectiveLine

section NormThreeProjective

open Matrix
open scoped MatrixGroups LinearAlgebra.Projectivization

variable {F : Type*} [Field F]

theorem splitMatrix_coe (a b x : F) :
    splitMatrix a b (x : Quaternion F) = Matrix.scalar (Fin 2) x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [splitMatrix, Matrix.scalar_apply, Matrix.diagonal_apply]

def splitMatrixHom (a b : F) (hs : a ^ 2 + b ^ 2 = -1) : Quaternion F →* (Matrix (Fin 2) (Fin 2) F) where
  toFun := splitMatrix a b
  map_one' := by
    rw [← Quaternion.coe_one, splitMatrix_coe, map_one]
  map_mul' := splitMatrix_mul a b hs

def quaternionGL (a b : F) (hs : a ^ 2 + b ^ 2 = -1) (q : Quaternion F)
    (hq : normSq q ≠ 0) : GL (Fin 2) F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (splitMatrix a b q) (by rwa [det_splitMatrix a b hs])

theorem exists_scalar_of_projective_pow_one
    (a b : F) (hs : a ^ 2 + b ^ 2 = -1) (h2 : (2 : F) ≠ 0)
    (q : Quaternion F) (hq : normSq q ≠ 0) (n : ℕ)
    (hn : (Matrix.ProjGenLinGroup.mk (quaternionGL a b hs q hq)) ^ n = 1) :
    ∃ u : F, q ^ n = (u : Quaternion F) := by
  rw [← map_pow, Matrix.ProjGenLinGroup.mk_eq_one,
    Matrix.GeneralLinearGroup.center_eq_range_scalar] at hn
  obtain ⟨u, hu⟩ := hn
  refine ⟨u.val, splitMatrix_injective a b hs h2 ?_⟩
  have hcast := congrArg (fun A : GL (Fin 2) F => (A : (Matrix (Fin 2) (Fin 2) F))) hu
  change splitMatrix a b (q ^ n) = _
  rw [splitMatrix_coe]
  change splitMatrixHom a b hs (q ^ n) = _
  rw [map_pow]
  change splitMatrix a b q ^ n = Matrix.scalar (Fin 2) u.val
  simpa [quaternionGL, Matrix.GeneralLinearGroup.coe_scalar] using hcast.symm

theorem pure_quaternion_square (q : Quaternion F) (h : q.re = 0) :
    q * q = ((-normSq q : F) : Quaternion F) := by
  apply Quaternion.ext <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe,
      Quaternion.imK_coe, normSq_def', h, zero_mul, mul_zero] <;> ring

theorem projective_quaternion_involutive
    (a b : F) (hs : a ^ 2 + b ^ 2 = -1) (q : Quaternion F)
    (hqr : q.re = 0) (hq : normSq q ≠ 0) :
    (Matrix.ProjGenLinGroup.mk (quaternionGL a b hs q hq))⁻¹ =
      Matrix.ProjGenLinGroup.mk (quaternionGL a b hs q hq) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← map_mul, Matrix.ProjGenLinGroup.mk_eq_one,
    Matrix.GeneralLinearGroup.center_eq_range_scalar]
  refine ⟨Units.mk0 (-normSq q) (neg_ne_zero.mpr hq), Units.ext ?_⟩
  change Matrix.scalar (Fin 2) (-normSq q) = splitMatrix a b q * splitMatrix a b q
  rw [← splitMatrix_mul a b hs, pure_quaternion_square q hqr, splitMatrix_coe]

def normThreeGenerator (R : Type*) [CommRing R] (k : Fin 3) : Quaternion R :=
  ![normThreeA R, normThreeB R, normThreeC R] k

theorem normThreeGenerator_norm (R : Type*) [CommRing R] (k : Fin 3) :
    normSq (normThreeGenerator R k) = 3 := by
  fin_cases k <;> simp [normThreeGenerator, norm_three_a, norm_three_b, norm_three_c]

theorem normThreeGenerator_re (R : Type*) [CommRing R] (k : Fin 3) :
    (normThreeGenerator R k).re = 0 := by
  fin_cases k <;> rfl

theorem quaternionGL_mul (a b : F) (hs : a ^ 2 + b ^ 2 = -1) (q r : Quaternion F)
    (hq : normSq q ≠ 0) (hr : normSq r ≠ 0) :
    quaternionGL a b hs q hq * quaternionGL a b hs r hr =
      quaternionGL a b hs (q * r) (by rw [map_mul]; exact mul_ne_zero hq hr) := by
  apply Units.ext
  change splitMatrix a b q * splitMatrix a b r = splitMatrix a b (q * r)
  exact (splitMatrix_mul a b hs q r).symm

theorem quaternionGL_commutator_det (a b : F) (hs : a ^ 2 + b ^ 2 = -1)
    (q r : Quaternion F) (hq : normSq q ≠ 0) (hr : normSq r ≠ 0) :
    (((quaternionGL a b hs q hq : (Matrix (Fin 2) (Fin 2) F)) * (quaternionGL a b hs r hr : (Matrix (Fin 2) (Fin 2) F))) -
     ((quaternionGL a b hs r hr : (Matrix (Fin 2) (Fin 2) F)) * (quaternionGL a b hs q hq : (Matrix (Fin 2) (Fin 2) F)))).det =
      normSq (q * r - r * q) := by
  change ((splitMatrix a b q * splitMatrix a b r) -
    (splitMatrix a b r * splitMatrix a b q)).det = _
  rw [← splitMatrix_mul a b hs, ← splitMatrix_mul a b hs]
  have hsub : splitMatrix a b (q * r - r * q) =
      splitMatrix a b (q * r) - splitMatrix a b (r * q) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [splitMatrix] <;> ring
  rw [← hsub, det_splitMatrix a b hs]

theorem large_projective_order_of_powers {F : Type*} [Field F]
    [Finite (Matrix.ProjGenLinGroup (Fin 2) F)]
    (a b : F) (hs : a ^ 2 + b ^ 2 = -1) (h2 : (2 : F) ≠ 0)
    (q : Quaternion F) (hq : normSq q ≠ 0) (coord : Quaternion F → F)
    (hscalar : ∀ t : F, coord (t : Quaternion F) = 0)
    (hnonzero : ∀ n : Fin 5, coord (q ^ (n.val + 1)) ≠ 0) :
    6 ≤ orderOf (Matrix.ProjGenLinGroup.mk (quaternionGL a b hs q hq)) := by
  let g := Matrix.ProjGenLinGroup.mk (quaternionGL a b hs q hq)
  have hpos : 0 < orderOf g := orderOf_pos g
  change 6 ≤ orderOf g
  by_contra! h
  let n : Fin 5 := ⟨orderOf g - 1, by omega⟩
  have hn : n.val + 1 = orderOf g := by simp [n]; omega
  have hpow : g ^ (n.val + 1) = 1 := by rw [hn, pow_orderOf_eq_one]
  obtain ⟨t, ht⟩ := exists_scalar_of_projective_pow_one a b hs h2 q hq _ hpow
  exact hnonzero n ((congrArg coord ht).trans (hscalar t))

variable {L : Type*} [Field L]

theorem no_common_fixed_point_after_map (e : F →+* L) (A B : GL (Fin 2) F)
    (hd : (((A : (Matrix (Fin 2) (Fin 2) F)) * (B : (Matrix (Fin 2) (Fin 2) F))) - ((B : (Matrix (Fin 2) (Fin 2) F)) * (A : (Matrix (Fin 2) (Fin 2) F)))).det ≠ 0) :
    ∀ x : Projectivization L (Fin 2 → L),
      Matrix.ProjGenLinGroup.map e (Matrix.ProjGenLinGroup.mk A) • x = x →
      Matrix.ProjGenLinGroup.map e (Matrix.ProjGenLinGroup.mk B) • x = x → False := by
  simp only [Matrix.ProjGenLinGroup.map_mk]
  apply no_common_fixed_point_of_commutator
  let eM := RingHom.mapMatrix e (m := Fin 2)
  change ((eM (A : (Matrix (Fin 2) (Fin 2) F)) * eM (B : (Matrix (Fin 2) (Fin 2) F))) -
    (eM (B : (Matrix (Fin 2) (Fin 2) F)) * eM (A : (Matrix (Fin 2) (Fin 2) F)))).det ≠ 0
  rw [← map_mul, ← map_mul, ← map_sub]
  exact (congrArg (fun z => z ≠ 0) (e.map_det _)).mp ((map_ne_zero e).mpr hd)

variable {p : ℕ} [Fact p.Prime]

theorem norm_three_generators_transitive
    (hp8 : p % 8 = 7) (hp7 : 7 < p) (a b : ZMod p) (hs : a ^ 2 + b ^ 2 = -1)
    (h3 : (3 : ZMod p) ≠ 0) :
    ∀ x y : Projectivization (ZMod p) (Fin 2 → ZMod p), ∃ g ∈ Subgroup.closure
      (Set.range fun k : Fin 3 => Matrix.ProjGenLinGroup.mk
        (quaternionGL a b hs (normThreeGenerator (ZMod p) k)
          (by rwa [normThreeGenerator_norm]))), g • x = y := by
  classical
  let R := ZMod p
  let ρ (k : Fin 3) := quaternionGL a b hs (normThreeGenerator R k)
    (by rwa [normThreeGenerator_norm])
  let G := Subgroup.closure (Set.range fun k : Fin 3 => Matrix.ProjGenLinGroup.mk (ρ k))
  have member (k : Fin 3) : Matrix.ProjGenLinGroup.mk (ρ k) ∈ G :=
    Subgroup.subset_closure (Set.mem_range_self k)
  let A := ρ 0
  let B := ρ 1
  let C := ρ 2
  letI : Finite (GL (Fin 2) R) := Finite.of_injective _ Units.val_injective
  letI : Finite (Matrix.ProjGenLinGroup (Fin 2) R) :=
    Finite.of_surjective _ Matrix.ProjGenLinGroup.mk_surjective
  have hp23 : 23 ≤ p := by
    by_contra! h
    have he : p = 15 := by omega
    have hp : p.Prime := Fact.out
    rw [he] at hp
    norm_num at hp
  have small (n : ℕ) (hn : 0 < n) (hlt : n < p) : (n : R) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff n p).not.mpr
      (fun hd => (not_le_of_gt hlt) (Nat.le_of_dvd hn hd))
  have h2 : (2 : R) ≠ 0 := small 2 (by decide) (by omega)
  have h4 : (4 : R) ≠ 0 := small 4 (by decide) (by omega)
  have h7 : (7 : R) ≠ 0 := small 7 (by decide) (by omega)
  have h8 : (8 : R) ≠ 0 := small 8 (by decide) (by omega)
  have h10 : (10 : R) ≠ 0 := small 10 (by decide) (by omega)
  have h22 : (22 : R) ≠ 0 := small 22 (by decide) (by omega)
  have h56 : (56 : R) ≠ 0 := by
    rw [show (56 : R) = 8 * 7 by norm_num]
    exact mul_ne_zero h8 h7
  have h192 : (192 : R) ≠ 0 := by
    rw [show (192 : R) = 3 * (8 * 8) by norm_num]
    exact mul_ne_zero h3 (mul_ne_zero h8 h8)
  have h32 : (32 : R) ≠ 0 := by
    rw [show (32 : R) = 4 * 8 by norm_num]
    exact mul_ne_zero h4 h8
  let g : G := ⟨Matrix.ProjGenLinGroup.mk (A * B), by
    rw [map_mul]; exact G.mul_mem (member 0) (member 1)⟩
  let h : G := ⟨Matrix.ProjGenLinGroup.mk (A * C), by
    rw [map_mul]; exact G.mul_mem (member 0) (member 2)⟩
  have hab : 6 ≤ orderOf g := by
    rw [← Subgroup.orderOf_coe]
    change 6 ≤ orderOf (Matrix.ProjGenLinGroup.mk (A * B))
    rw [show A * B = quaternionGL a b hs (normThreeA R * normThreeB R) (by
      rw [map_mul, norm_three_a, norm_three_b]; exact mul_ne_zero h3 h3) from
        quaternionGL_mul a b hs _ _ _ _]
    apply large_projective_order_of_powers a b hs h2 _ _ (fun q => q.imJ)
    · exact Quaternion.imJ_coe
    · intro n
      rw [product_low_powers]
      fin_cases n <;> simp [h2, h4, h10, h56, h22]
  have hac : 6 ≤ orderOf h := by
    rw [← Subgroup.orderOf_coe]
    change 6 ≤ orderOf (Matrix.ProjGenLinGroup.mk (A * C))
    rw [show A * C = quaternionGL a b hs (normThreeA R * normThreeC R) (by
      rw [map_mul, norm_three_a, norm_three_c]; exact mul_ne_zero h3 h3) from
        quaternionGL_mul a b hs _ _ _ _]
    apply large_projective_order_of_powers a b hs h2 _ _ (fun q => q.imI)
    · exact Quaternion.imI_coe
    · intro n
      rw [generator_product_low_powers_ac]
      fin_cases n <;> simp [h2, h4, h10, h56, h22]
  have hdist (x : Projectivization R (Fin 2 → R)) : ∃ d : G, d • x ≠ x := by
    by_cases ha : Matrix.ProjGenLinGroup.mk A • x = x
    · refine ⟨⟨Matrix.ProjGenLinGroup.mk B, member 1⟩, fun hb => ?_⟩
      apply no_common_fixed_point_of_commutator A B _ x ha hb
      rw [show A = quaternionGL a b hs (normThreeA R)
        (by rw [norm_three_a]; exact h3) from rfl,
        show B = quaternionGL a b hs (normThreeB R) (by rw [norm_three_b]; exact h3) from rfl,
        quaternionGL_commutator_det, commutator_norm]
      exact h32
    · exact ⟨⟨Matrix.ProjGenLinGroup.mk A, member 0⟩, ha⟩
  have trans := pgl_transitive_from_large_orders p G g h hab hac ?_ hdist
  · intro x y
    obtain ⟨t, ht⟩ := trans x y
    exact ⟨t.val, t.property, ht⟩
  · apply no_common_fixed_point_after_map _ (A * B) (A * C)
    rw [quaternionGL_mul a b hs, quaternionGL_mul a b hs,
      quaternionGL_commutator_det]
    change normSq ((normThreeA R * normThreeB R) * (normThreeA R * normThreeC R) -
      (normThreeA R * normThreeC R) * (normThreeA R * normThreeB R)) ≠ 0
    rw [product_commutator_norm]
    exact h192

end NormThreeProjective

theorem transport_above_seven (p : ℕ) (hp : p.Prime) (hp8 : p % 8 = 7)
    (hp7 : 7 < p) (x y : Quaternion ℤ) (hx : normSq x = p) (hy : normSq y = p) :
    ∃ l : List (Quaternion ℤ),
      (∀ d ∈ l, d.re = 0 ∧ (d.imI = 1 ∨ d.imI = -1) ∧
        (d.imJ = 1 ∨ d.imJ = -1) ∧ (d.imK = 1 ∨ d.imK = -1)) ∧
      ∃ u : Quaternion ℤ, star y * (l.prod * x) = (p : Quaternion ℤ) * u := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hs⟩ := ZMod.sq_add_sq p (-1)
  have h2 : (2 : ZMod p) ≠ 0 := fun h =>
    not_le_of_gt (show 2 < p by omega)
      (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have h3 : (3 : ZMod p) ≠ 0 := fun h =>
    not_le_of_gt (show 3 < p by omega)
      (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 p).mp h))
  let s := normThreeGenerator ℤ
  let q := normThreeGenerator (ZMod p)
  let ρ (k : Fin 3) := quaternionGL a b hs (q k) (by
    change normSq (normThreeGenerator (ZMod p) k) ≠ 0
    rwa [normThreeGenerator_norm])
  have hρ (k : Fin 3) :
      (ρ k : Matrix (Fin 2) (Fin 2) (ZMod p)) = reductionMatrix a b hs (s k) := by
    change splitMatrix a b (q k) = splitMatrix a b (reduceQuaternion p (s k))
    fin_cases k <;> congr 1 <;> apply Quaternion.ext <;>
      simp [s, q, reduceQuaternion, normThreeGenerator, normThreeA, normThreeB,
        normThreeC]
  have hi (k : Fin 3) :
      (Matrix.ProjGenLinGroup.mk (ρ k))⁻¹ = Matrix.ProjGenLinGroup.mk (ρ k) :=
    projective_quaternion_involutive a b hs (q k) (normThreeGenerator_re _ k) _
  obtain ⟨w, u, hu⟩ := projective_word_transport s a b hs h2 ρ hρ hi
    (norm_three_generators_transitive hp8 hp7 a b hs h3) x y hx hy
  refine ⟨w.map s, ?_, u, ?_⟩
  · intro d hd
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hd
    fin_cases k <;> simp [s, normThreeGenerator, normThreeA, normThreeB, normThreeC]
  · rw [← Quaternion.coe_mul_eq_smul, Quaternion.coe_natCast] at hu
    exact hu

end FourSquareConnectivity

end OMA.S_mo_26916

open OMA.S_mo_26916

namespace OMA.R_mo_26916_R1

open OMA.S_mo_26916
open scoped Quaternion

-- The generators act transitively on the image lines of norm-p quaternions modulo p.
end OMA.R_mo_26916_R1

namespace A9MO26916

open scoped Quaternion

end A9MO26916

namespace W4C

open scoped Quaternion

/-- The hub vertex `2 + i + j + k` of norm 7. -/
def z0 : ℍ[ℤ] := ⟨2, 1, 1, 1⟩

lemma sq_cases (t : ℤ) (ht : t ^ 2 ≤ 7) : t = -2 ∨ t = -1 ∨ t = 0 ∨ t = 1 ∨ t = 2 := by
  have h1 : -3 < t := by nlinarith
  have h2 : t < 3 := by nlinarith
  omega

/-- Every norm-7 quaternion is moved onto the line of `z0` by a word of length at most 3. -/
lemma to_hub (x : ℍ[ℤ]) (hx : Quaternion.normSq x = 7) :
    ∃ l : List ℍ[ℤ], (∀ a ∈ l, a.re = 0 ∧ (a.imI = 1 ∨ a.imI = -1) ∧
      (a.imJ = 1 ∨ a.imJ = -1) ∧ (a.imK = 1 ∨ a.imK = -1)) ∧
      ∃ s : ℍ[ℤ], l.prod * x = z0 * s := by
  rw [Quaternion.normSq_def'] at hx
  obtain ⟨r, i, j, k⟩ := x
  simp only at hx
  rcases sq_cases r (by nlinarith [sq_nonneg i, sq_nonneg j, sq_nonneg k]) with rfl|rfl|rfl|rfl|rfl <;>
  rcases sq_cases i (by nlinarith [sq_nonneg j, sq_nonneg k]) with rfl|rfl|rfl|rfl|rfl <;>
  rcases sq_cases j (by nlinarith [sq_nonneg k]) with rfl|rfl|rfl|rfl|rfl <;>
  rcases sq_cases k (by nlinarith) with rfl|rfl|rfl|rfl|rfl <;>
  norm_num at hx
  · exact ⟨[], by decide, ⟨-1, 0, 0, 0⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, -1, -1⟩], by decide, ⟨0, -1, 1, -1⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, 1, -1⟩], by decide, ⟨0, -1, 1, 1⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, 1, -1⟩, ⟨0, 1, 1, 1⟩], by decide, ⟨1, -2, 0, -2⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, -1, 1⟩], by decide, ⟨0, 1, 1, -1⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, -1, 1⟩, ⟨0, 1, 1, -1⟩], by decide, ⟨-1, 2, -2, 0⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, 1, -1⟩, ⟨0, 1, -1, -1⟩], by decide, ⟨1, 0, -2, 2⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, 1, -1⟩, ⟨0, 1, 1, 1⟩, ⟨0, 1, 1, -1⟩], by decide, ⟨-4, 1, 1, -3⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, 1, -1⟩, ⟨0, 1, -1, -1⟩], by decide, ⟨0, 1, 2, 2⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, -1, 1⟩], by decide, ⟨-1, 0, -1, -1⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, 1, -1⟩, ⟨0, 1, 1, 1⟩, ⟨0, 1, 1, -1⟩], by decide, ⟨-1, -4, -3, -1⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, -1, 1⟩, ⟨0, 1, 1, -1⟩], by decide, ⟨-2, -1, 0, 2⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, 1, -1⟩, ⟨0, 1, 1, 1⟩], by decide, ⟨0, 2, 1, -2⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, 1, -1⟩, ⟨0, 1, 1, 1⟩, ⟨0, 1, 1, -1⟩], by decide, ⟨-1, 3, -4, 1⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, -1, 1⟩, ⟨0, 1, 1, -1⟩], by decide, ⟨0, -2, -2, -1⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, 1, -1⟩], by decide, ⟨1, -1, -1, 0⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, -1, -1⟩], by decide, ⟨1, 1, 1, 0⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, 1, -1⟩, ⟨0, 1, -1, -1⟩], by decide, ⟨2, 2, 0, -1⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, -1, 1⟩], by decide, ⟨1, -1, 0, -1⟩, by ext <;> decide⟩
  · exact ⟨[], by decide, ⟨0, 0, 1, 0⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, 1, -1⟩], by decide, ⟨-1, -1, 0, -1⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, 1, -1⟩, ⟨0, 1, -1, -1⟩], by decide, ⟨2, -2, 1, 0⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, 1, -1⟩, ⟨0, 1, 1, 1⟩, ⟨0, 1, 1, -1⟩], by decide, ⟨3, 1, -1, -4⟩, by ext <;> decide⟩
  · exact ⟨[], by decide, ⟨0, 0, 0, 1⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, 1, -1⟩, ⟨0, 1, 1, 1⟩], by decide, ⟨2, 0, 2, 1⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, -1, 1⟩], by decide, ⟨-1, -1, 1, 0⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, -1, 1⟩, ⟨0, 1, 1, -1⟩], by decide, ⟨-2, 0, 1, -2⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, -1, -1⟩], by decide, ⟨1, -1, 0, 1⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, -1, -1⟩], by decide, ⟨-1, 0, 1, 1⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, 1, -1⟩, ⟨0, 1, 1, 1⟩], by decide, ⟨-2, -1, 2, 0⟩, by ext <;> decide⟩
  · exact ⟨[], by decide, ⟨0, 1, 0, 0⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, 1, -1⟩], by decide, ⟨-1, 0, -1, 1⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, 1, -1⟩], by decide, ⟨1, 0, 1, -1⟩, by ext <;> decide⟩
  · exact ⟨[], by decide, ⟨0, -1, 0, 0⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, 1, -1⟩, ⟨0, 1, 1, 1⟩], by decide, ⟨2, 1, -2, 0⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, -1, -1⟩], by decide, ⟨1, 0, -1, -1⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, -1, -1⟩], by decide, ⟨-1, 1, 0, -1⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, -1, 1⟩, ⟨0, 1, 1, -1⟩], by decide, ⟨2, 0, -1, 2⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, -1, 1⟩], by decide, ⟨1, 1, -1, 0⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, 1, -1⟩, ⟨0, 1, 1, 1⟩], by decide, ⟨-2, 0, -2, -1⟩, by ext <;> decide⟩
  · exact ⟨[], by decide, ⟨0, 0, 0, -1⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, 1, -1⟩, ⟨0, 1, 1, 1⟩, ⟨0, 1, 1, -1⟩], by decide, ⟨-3, -1, 1, 4⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, 1, -1⟩, ⟨0, 1, -1, -1⟩], by decide, ⟨-2, 2, -1, 0⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, 1, -1⟩], by decide, ⟨1, 1, 0, 1⟩, by ext <;> decide⟩
  · exact ⟨[], by decide, ⟨0, 0, -1, 0⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, -1, 1⟩], by decide, ⟨-1, 1, 0, 1⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, 1, -1⟩, ⟨0, 1, -1, -1⟩], by decide, ⟨-2, -2, 0, 1⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, -1, -1⟩], by decide, ⟨-1, -1, -1, 0⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, 1, -1⟩], by decide, ⟨-1, 1, 1, 0⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, -1, 1⟩, ⟨0, 1, 1, -1⟩], by decide, ⟨0, 2, 2, 1⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, 1, -1⟩, ⟨0, 1, 1, 1⟩, ⟨0, 1, 1, -1⟩], by decide, ⟨1, -3, 4, -1⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, 1, -1⟩, ⟨0, 1, 1, 1⟩], by decide, ⟨0, -2, -1, 2⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, -1, 1⟩, ⟨0, 1, 1, -1⟩], by decide, ⟨2, 1, 0, -2⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, 1, -1⟩, ⟨0, 1, 1, 1⟩, ⟨0, 1, 1, -1⟩], by decide, ⟨1, 4, 3, 1⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, -1, 1⟩], by decide, ⟨1, 0, 1, 1⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, 1, -1⟩, ⟨0, 1, -1, -1⟩], by decide, ⟨0, -1, -2, -2⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, 1, -1⟩, ⟨0, 1, 1, 1⟩, ⟨0, 1, 1, -1⟩], by decide, ⟨4, -1, -1, 3⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, 1, -1⟩, ⟨0, 1, -1, -1⟩], by decide, ⟨-1, 0, 2, -2⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, -1, 1⟩, ⟨0, 1, 1, -1⟩], by decide, ⟨1, -2, 2, 0⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, -1, 1⟩], by decide, ⟨0, -1, -1, 1⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, 1, -1⟩, ⟨0, 1, 1, 1⟩], by decide, ⟨-1, 2, 0, 2⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, 1, -1⟩], by decide, ⟨0, 1, -1, -1⟩, by ext <;> decide⟩
  · exact ⟨[⟨0, 1, -1, -1⟩], by decide, ⟨0, 1, -1, 1⟩, by ext <;> decide⟩
  · exact ⟨[], by decide, ⟨1, 0, 0, 0⟩, by ext <;> decide⟩

lemma hz0 : star z0 * z0 = ((7 : ℕ) : ℍ[ℤ]) := by
  ext <;> decide

lemma star_prod (l : List ℍ[ℤ]) : star l.prod = (l.map star).reverse.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, star_mul, ih, List.map_cons, List.reverse_cons, List.prod_append,
      List.prod_singleton]

lemma p7 (x y : ℍ[ℤ]) (hx : Quaternion.normSq x = ((7 : ℕ) : ℤ))
    (hy : Quaternion.normSq y = ((7 : ℕ) : ℤ)) :
    ∃ l : List ℍ[ℤ], (∀ a ∈ l, a.re = 0 ∧ (a.imI = 1 ∨ a.imI = -1) ∧
      (a.imJ = 1 ∨ a.imJ = -1) ∧ (a.imK = 1 ∨ a.imK = -1)) ∧
      ∃ s : ℍ[ℤ], star y * (l.prod * x) = ((7 : ℕ) : ℍ[ℤ]) * s := by
  obtain ⟨L1, g1, s1, h1⟩ := to_hub x (by simpa using hx)
  obtain ⟨L2, g2, s2, h2⟩ := to_hub y (by simpa using hy)
  have hs : star y * ((L2.map star).reverse).prod = star s2 * star z0 := by
    have := congrArg star h2
    rwa [star_mul, star_mul, star_prod] at this
  refine ⟨(L2.map star).reverse ++ L1, ?_, star s2 * s1, ?_⟩
  · intro a ha
    rw [List.mem_append, List.mem_reverse, List.mem_map] at ha
    rcases ha with ⟨b, hb, rfl⟩ | ha
    · obtain ⟨h0, hi, hj, hk⟩ := g2 b hb
      refine ⟨by simp [h0], ?_, ?_, ?_⟩
      · rcases hi with h | h <;> simp [h]
      · rcases hj with h | h <;> simp [h]
      · rcases hk with h | h <;> simp [h]
    · exact g1 a ha
  · calc star y * (((L2.map star).reverse ++ L1).prod * x)
        = (star y * ((L2.map star).reverse).prod) * (L1.prod * x) := by
          rw [List.prod_append]; simp only [mul_assoc]
      _ = (star s2 * star z0) * (z0 * s1) := by rw [hs, h1]
      _ = star s2 * (star z0 * z0) * s1 := by simp only [mul_assoc]
      _ = star s2 * ((7 : ℕ) : ℍ[ℤ]) * s1 := by rw [hz0]
      _ = ((7 : ℕ) : ℍ[ℤ]) * (star s2 * s1) := by
          rw [← (Nat.cast_commute 7 (star s2)).eq, mul_assoc]

end W4C

theorem OMA.solution : OMA.R_mo_26916_R1.H1 := by
  intro p hp hp8 x y hx hy
  by_cases h7 : 7 < p
  · exact OMA.S_mo_26916.FourSquareConnectivity.transport_above_seven p hp hp8 h7 x y hx hy
  · obtain rfl : p = 7 := by omega
    exact W4C.p7 x y hx hy
