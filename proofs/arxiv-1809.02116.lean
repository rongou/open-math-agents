import OMAStatements.S_arxiv_1809_02116
import Mathlib

namespace OMA.S_arxiv_1809_02116

open QuadraticMap

lemma exists_unique_root (z : Values) (N : ℕ) (hN : 0 < N) (hz : N • z = 0) :
    ∃! r : ℕ, r < N ∧ asComplex z = root N ^ r := by
  have hprim : IsPrimitiveRoot (root N) N := Complex.isPrimitiveRoot_exp N hN.ne'
  have hpow : asComplex z ^ N = 1 := by
    have h1 : (Additive.toMul z) ^ N = 1 := by
      have := congrArg Additive.toMul hz
      simpa using this
    unfold asComplex
    rw [← Units.val_pow_eq_pow_val, h1]
    rfl
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨r, hr, hr'⟩ := hprim.eq_pow_of_pow_eq_one hpow
  refine ⟨r, ⟨hr, hr'.symm⟩, ?_⟩
  rintro s ⟨hs, hs'⟩
  exact hprim.pow_inj hs hr (by rw [← hs', hr'])

lemma smul_generator {n : ℕ} (m : Fin n → ℕ) (i : Fin n) :
    (m i : ℤ) • generator m i = 0 := by
  unfold generator
  rw [← Pi.single_smul]
  simp

lemma gen_order {n : ℕ} (m : Fin n → ℕ) (Q : QuadraticMap ℤ (CyclicProduct m) Values)
    (i : Fin n) : (Nat.gcd 2 (m i) * m i) • Q (generator m i) = 0 := by
  have h1 : (m i * m i) • Q (generator m i) = 0 := by
    have h := QuadraticMap.map_smul Q (m i : ℤ) (generator m i)
    rw [smul_generator, QuadraticMap.map_zero] at h
    rw [← natCast_zsmul]
    push_cast
    exact h.symm
  have h2 : (2 * m i) • Q (generator m i) = 0 := by
    have h := polar_smul_left Q (m i : ℤ) (generator m i) (generator m i)
    rw [smul_generator, polar_zero_left, polar_self, natCast_zsmul, ← mul_nsmul] at h
    exact h.symm
  have hg : Nat.gcd 2 (m i) * m i = Nat.gcd (2 * m i) (m i * m i) :=
    (Nat.gcd_mul_right _ _ _).symm
  rw [hg]
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero] at h1 h2 ⊢
  exact Nat.dvd_gcd h2 h1

lemma polar_order {n : ℕ} (m : Fin n → ℕ) (Q : QuadraticMap ℤ (CyclicProduct m) Values)
    (i j : Fin n) :
    (Nat.gcd (m i) (m j)) • polar Q (generator m i) (generator m j) = 0 := by
  have h1 : (m i) • polar Q (generator m i) (generator m j) = 0 := by
    have h := polar_smul_left Q (m i : ℤ) (generator m i) (generator m j)
    rw [smul_generator, polar_zero_left, natCast_zsmul] at h
    exact h.symm
  have h2 : (m j) • polar Q (generator m i) (generator m j) = 0 := by
    have h := polar_smul_right Q (m j : ℤ) (generator m i) (generator m j)
    rw [smul_generator, polar_zero_right, natCast_zsmul] at h
    exact h.symm
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero] at h1 h2 ⊢
  exact Nat.dvd_gcd h1 h2

lemma decomp {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) (x : CyclicProduct m) :
    x = ∑ i, ((x i).val : ℤ) • generator m i := by
  have : ∀ i, NeZero (m i) := fun i => ⟨(hm i).ne'⟩
  conv_lhs => rw [← Finset.univ_sum_single x]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold generator
  rw [← Pi.single_smul]
  congr 1
  simp

lemma determined {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    (Q Q' : QuadraticMap ℤ (CyclicProduct m) Values)
    (h1 : ∀ i, Q (generator m i) = Q' (generator m i))
    (h2 : ∀ i j, i < j →
        polar Q (generator m i) (generator m j) =
        polar Q' (generator m i) (generator m j)) : Q = Q' := by
  refine QuadraticMap.ext fun x => ?_
  rw [decomp m hm x, QuadraticMap.map_sum Q, QuadraticMap.map_sum Q']
  refine congrArg₂ (fun a b : Values => a + b) ?_ ?_
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [QuadraticMap.map_smul, QuadraticMap.map_smul, h1]
  · refine Finset.sum_congr rfl fun ij _ => ?_
    induction ij using Sym2.ind with
    | _ i j =>
      simp only [Sym2.map_mk, polarSym2_sym2Mk, polar_smul_left, polar_smul_right]
      rcases lt_trichotomy i j with h | h | h
      · rw [h2 i j h]
      · subst h
        rw [polar_self, polar_self, h1]
      · rw [polar_comm Q, polar_comm Q', h2 j i h]

end OMA.S_arxiv_1809_02116

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_02116.main := by
  intro n m hm Q
  refine ⟨fun i => ?_, fun i j _ => ?_, fun Q' h1 h2 => ?_⟩
  · exact OMA.S_arxiv_1809_02116.exists_unique_root _ _
      (Nat.mul_pos (Nat.gcd_pos_of_pos_right _ (hm i)) (hm i))
      (OMA.S_arxiv_1809_02116.gen_order m Q i)
  · exact OMA.S_arxiv_1809_02116.exists_unique_root _ _
      (Nat.gcd_pos_of_pos_left _ (hm i))
      (OMA.S_arxiv_1809_02116.polar_order m Q i j)
  · exact OMA.S_arxiv_1809_02116.determined m hm Q Q' h1 h2
