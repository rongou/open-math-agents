import OMAStatements.S_mo_330522
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_330522

private lemma hermitian_pair_part :
    (∀ X Y, isGPrimeC X → isGPrimeC Y → isGPrimeC (lieBracket3 X Y)) ∧
    (∀ X, isGPrimeC X → isGPrimeC (sigmaSu21 X)) ∧
    isGPrimeC Z0 ∧
    (∀ X, isKC X → lieBracket3 Z0 X = 0) ∧
    (isGPrimeC (Emat 1 2) ∧ isPPlus (Emat 1 2)) ∧
    (isGPrimeC (Emat 2 1) ∧ isPMinus (Emat 2 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y hX hY
    rcases hX with ⟨_, hX01, hX02, hX10, hX20⟩
    rcases hY with ⟨_, hY01, hY02, hY10, hY20⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [isSl3, lieBracket3, Pi.sub_apply, matMul3,
        hX01, hX02, hX10, hX20, hY01, hY02, hY10, hY20]
      ring
    · simp [lieBracket3, matMul3, hX01, hX02, hY01, hY02]
    · simp [lieBracket3, matMul3, hX01, hX02, hY01, hY02]
    · simp [lieBracket3, matMul3, hX10, hX20, hY10, hY20]
    · simp [lieBracket3, matMul3, hX10, hX20, hY10, hY20]
  · intro X hX
    rcases hX with ⟨hXtr, hX01, hX02, hX10, hX20⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [isSl3, sigmaSu21, sigJ, mul_one, mul_neg, neg_neg, neg_one_mul]
      have h := congrArg (starRingEnd ℂ) hXtr
      simp only [map_add, map_zero] at h
      calc -(starRingEnd ℂ) (X 0 0) + -(starRingEnd ℂ) (X 1 1) + -(starRingEnd ℂ) (X 2 2)
          = -((starRingEnd ℂ) (X 0 0) + (starRingEnd ℂ) (X 1 1) + (starRingEnd ℂ) (X 2 2)) := by
            ring
        _ = 0 := by rw [h, neg_zero]
    · simp [sigmaSu21, hX10]
    · simp [sigmaSu21, hX20]
    · simp [sigmaSu21, hX01]
    · simp [sigmaSu21, hX02]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [isSl3, Z0]; ring
  · intro X hX
    rcases hX with ⟨_, h02, h12, h20, h21⟩
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp [lieBracket3, matMul3, Z0, h02, h12, h20, h21]; ring
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      simp [isSl3, Emat]
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      simp [isSl3, Emat]

private lemma τIp_hermitian : isHermitianIP τIp := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v w
    simp only [τIp, Finsupp.sum, Finsupp.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  · intro u c v
    simp only [τIp, Finsupp.sum, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · intro u v
    classical
    simp only [τIp, Finsupp.sum, map_sum, map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
    have h1 :
        ∑ k ∈ v.support, (starRingEnd ℂ) (v k) * u k =
        ∑ k ∈ u.support ∪ v.support, (starRingEnd ℂ) (v k) * u k := by
      refine Finset.sum_subset Finset.subset_union_right fun k _ hk => ?_
      rw [Finsupp.notMem_support_iff.mp hk, map_zero, zero_mul]
    have h2 :
        ∑ k ∈ u.support, u k * (starRingEnd ℂ) (v k) =
        ∑ k ∈ u.support ∪ v.support, (starRingEnd ℂ) (v k) * u k := by
      rw [Finset.sum_subset Finset.subset_union_left]
      · refine Finset.sum_congr rfl fun k _ => mul_comm _ _
      · intro k _ hk
        rw [Finsupp.notMem_support_iff.mp hk, zero_mul]
    rw [h1, h2]
  · intro u
    have hterm : ∀ k, ((starRingEnd ℂ) (u k) * u k).im = 0 ∧
        ((starRingEnd ℂ) (u k) * u k).re = (u k).re * (u k).re + (u k).im * (u k).im := by
      intro k
      simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      constructor <;> ring
    have hsum_im : ∀ (s : Finset ℕ) (f : ℕ → ℂ), (∑ k ∈ s, f k).im = ∑ k ∈ s, (f k).im := by
      intro s f
      classical
      refine Finset.induction_on s (by simp) fun a s ha ih => ?_
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.add_im, ih]
    have hsum_re : ∀ (s : Finset ℕ) (f : ℕ → ℂ), (∑ k ∈ s, f k).re = ∑ k ∈ s, (f k).re := by
      intro s f
      classical
      refine Finset.induction_on s (by simp) fun a s ha ih => ?_
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.add_re, ih]
    have him : (τIp u u).im = 0 := by
      simp only [τIp, Finsupp.sum]
      rw [hsum_im]
      exact Finset.sum_eq_zero fun k _ => (hterm k).1
    have hsum_nonneg : ∀ (s : Finset ℕ) (f : ℕ → ℝ), (∀ k ∈ s, 0 ≤ f k) → 0 ≤ ∑ k ∈ s, f k := by
      intro s f hf
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact add_nonneg (hf a (Finset.mem_insert_self a s))
          (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))
    have hsum_eq0 : ∀ (s : Finset ℕ) (f : ℕ → ℝ),
        (∀ k ∈ s, 0 ≤ f k) → ∑ k ∈ s, f k = 0 → ∀ k ∈ s, f k = 0 := by
      intro s f hf h0
      classical
      induction s using Finset.induction_on with
      | empty => intro k hk; exact absurd hk (Finset.notMem_empty k)
      | insert a s ha ih =>
        rw [Finset.sum_insert ha] at h0
        have ha_nn : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
        have hs_nn : 0 ≤ ∑ k ∈ s, f k := hsum_nonneg s f fun k hk => hf k (Finset.mem_insert_of_mem hk)
        have ha0 : f a = 0 := by linarith
        have hs0 : ∑ k ∈ s, f k = 0 := by linarith
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hks
        · exact ha0
        · exact ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)) hs0 k hks
    have hre_nonneg : 0 ≤ (τIp u u).re := by
      simp only [τIp, Finsupp.sum]
      rw [hsum_re]
      refine hsum_nonneg u.support _ fun k _ => ?_
      rw [(hterm k).2]
      exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    refine ⟨him, hre_nonneg, ?_⟩
    constructor
    · intro h0
      have hre0 : ∑ k ∈ u.support, ((starRingEnd ℂ) (u k) * u k).re = 0 := by
        have h := congrArg Complex.re h0
        simp only [τIp, Finsupp.sum, Complex.zero_re] at h
        rwa [← hsum_re]
      have hall := hsum_eq0 u.support _ (fun k _ => by
        rw [(hterm k).2]; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) hre0
      ext k
      by_cases hk : k ∈ u.support
      · have hsq : (u k).re * (u k).re + (u k).im * (u k).im = 0 := by
          rw [← (hterm k).2]; exact hall k hk
        have hre_z : (u k).re = 0 := by nlinarith [sq_nonneg (u k).re, sq_nonneg (u k).im]
        have him_z : (u k).im = 0 := by nlinarith [sq_nonneg (u k).re, sq_nonneg (u k).im]
        exact Complex.ext hre_z him_z
      · exact Finsupp.notMem_support_iff.mp hk
    · intro hu
      rw [hu]
      simp [τIp]

private lemma τAct_single (X : Mat3) (k : ℕ) (c : ℂ) :
    τAct X (Finsupp.single k c) = c • τBasisAct X k := by
  simp only [τAct]
  exact Finsupp.sum_single_index (zero_smul ℂ _)

private lemma τAct_add_right (X : Mat3) (u v : ℕ →₀ ℂ) :
    τAct X (u + v) = τAct X u + τAct X v := by
  simp only [τAct]
  exact Finsupp.sum_add_index' (fun _ => zero_smul ℂ _) (fun _ _ _ => add_smul _ _ _)

private lemma τAct_smul_right (X : Mat3) (c : ℂ) (u : ℕ →₀ ℂ) :
    τAct X (c • u) = c • τAct X u := by
  refine Finsupp.induction u ?_ ?_
  · simp [τAct]
  · intro k a f _ _ ih
    rw [smul_add, τAct_add_right, τAct_add_right, smul_add, ih,
      Finsupp.smul_single, smul_eq_mul, τAct_single, τAct_single, mul_smul]

private lemma τBasisAct_add (X Y : Mat3) (k : ℕ) :
    τBasisAct (X + Y) k = τBasisAct X k + τBasisAct Y k := by
  ext m
  cases k with
  | zero =>
    simp only [τBasisAct, Finsupp.coe_add, Pi.add_apply, add_zero, Finsupp.single_apply]
    split_ifs <;> ring
  | succ n =>
    simp only [τBasisAct, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
    split_ifs <;> ring

private lemma τBasisAct_smul (c : ℂ) (X : Mat3) (k : ℕ) :
    τBasisAct (c • X) k = c • τBasisAct X k := by
  ext m
  cases k with
  | zero =>
    simp only [τBasisAct, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, add_zero, Finsupp.single_apply]
    split_ifs <;> ring
  | succ n =>
    simp only [τBasisAct, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Finsupp.single_apply]
    split_ifs <;> ring

private lemma τAct_bracket_single (X Y : Mat3) (hX : isGPrimeC X) (hY : isGPrimeC Y) (k : ℕ) :
    τAct (lieBracket3 X Y) (Finsupp.single k (1 : ℂ)) =
      τAct X (τAct Y (Finsupp.single k (1 : ℂ))) -
      τAct Y (τAct X (Finsupp.single k (1 : ℂ))) := by
  rcases hX with ⟨_, hX01, hX02, hX10, hX20⟩
  rcases hY with ⟨_, hY01, hY02, hY10, hY20⟩
  rcases k with _ | _ | n
  · simp only [τAct_single, one_smul, τBasisAct, add_zero, τAct_add_right, Nat.cast_zero]
    ext m
    simp only [Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, lieBracket3, matMul3,
      hX01, hX02, hX10, hX20, hY01, hY02, hY10, hY20]
    split_ifs <;> ring
  · simp only [τAct_single, one_smul, τBasisAct, add_zero, τAct_add_right,
      Nat.cast_zero, Nat.cast_one]
    ext m
    simp only [Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, lieBracket3, matMul3,
      hX01, hX02, hX10, hX20, hY01, hY02, hY10, hY20]
    split_ifs <;> ring
  · simp only [τAct_single, one_smul, τBasisAct, τAct_add_right]
    ext m
    simp only [Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, lieBracket3, matMul3,
      hX01, hX02, hX10, hX20, hY01, hY02, hY10, hY20]
    push_cast
    split_ifs <;> ring

private lemma τAct_lieRep : isLieRepOn isGPrimeC τAct := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X Y _ _ u
    refine Finsupp.induction u ?_ ?_
    · simp [τAct]
    · intro k a f _ _ ih
      rw [τAct_add_right, τAct_add_right, τAct_add_right, ih,
        τAct_single, τAct_single, τAct_single, τBasisAct_add, smul_add]
      abel
  · intro c X _ u
    refine Finsupp.induction u ?_ ?_
    · simp [τAct]
    · intro k a f _ _ ih
      rw [τAct_add_right, τAct_add_right, smul_add, ih,
        τAct_single, τAct_single, τBasisAct_smul, smul_comm]
  · intro X _ u v
    exact τAct_add_right X u v
  · intro X _ c u
    exact τAct_smul_right X c u
  · intro X Y hX hY u
    refine Finsupp.induction u ?_ ?_
    · simp [τAct]
    · intro k a f _ _ ih
      have h1 : Finsupp.single k a = a • Finsupp.single k (1 : ℂ) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [τAct_add_right, τAct_add_right, τAct_add_right, τAct_add_right, τAct_add_right, ih,
        h1, τAct_smul_right, τAct_smul_right, τAct_smul_right, τAct_smul_right, τAct_smul_right,
        τAct_bracket_single X Y hX hY k, smul_sub]
      abel

private lemma τIp_single_left (k : ℕ) (c : ℂ) (v : ℕ →₀ ℂ) :
    τIp (Finsupp.single k c) v = starRingEnd ℂ c * v k := by
  simp only [τIp]
  exact Finsupp.sum_single_index (by simp)

private lemma τIp_add_left (u1 u2 v : ℕ →₀ ℂ) :
    τIp (u1 + u2) v = τIp u1 v + τIp u2 v := by
  rw [τIp_hermitian.2.2.1, τIp_hermitian.1, map_add,
    ← τIp_hermitian.2.2.1, ← τIp_hermitian.2.2.1]

private lemma τIp_smul_left (c : ℂ) (u v : ℕ →₀ ℂ) :
    τIp (c • u) v = starRingEnd ℂ c * τIp u v := by
  rw [τIp_hermitian.2.2.1, τIp_hermitian.2.1, map_mul, ← τIp_hermitian.2.2.1]

private lemma τAct_unitary_single (X : Mat3) (hX : isGPrime X) (k m : ℕ) :
    τIp (τAct X (Finsupp.single k (1 : ℂ))) (Finsupp.single m (1 : ℂ)) =
      -τIp (Finsupp.single k (1 : ℂ)) (τAct X (Finsupp.single m (1 : ℂ))) := by
  rcases hX with ⟨_, hsig⟩
  have h00 : starRingEnd ℂ (X 0 0) = -X 0 0 := by
    have h := congrFun (congrFun hsig 0) 0
    simp only [sigmaSu21, sigJ, mul_one, neg_mul, one_mul] at h
    linear_combination -h
  have h11 : starRingEnd ℂ (X 1 1) = -X 1 1 := by
    have h := congrFun (congrFun hsig 1) 1
    simp only [sigmaSu21, sigJ, mul_one, neg_mul, one_mul] at h
    linear_combination -h
  have h22 : starRingEnd ℂ (X 2 2) = -X 2 2 := by
    have h := congrFun (congrFun hsig 2) 2
    simp only [sigmaSu21, sigJ, neg_mul, mul_neg, neg_neg, one_mul] at h
    linear_combination -h
  have h12 : starRingEnd ℂ (X 1 2) = X 2 1 := by
    have h := congrFun (congrFun hsig 2) 1
    simp only [sigmaSu21, sigJ, mul_one, neg_neg, one_mul] at h
    exact h
  have h21 : starRingEnd ℂ (X 2 1) = X 1 2 := by
    have h := congrFun (congrFun hsig 1) 2
    simp only [sigmaSu21, sigJ, mul_neg, one_mul, neg_neg] at h
    exact h
  cases k with
  | zero =>
    cases m with
    | zero =>
      simp only [τAct_single, one_smul, τBasisAct, add_zero, τIp_add_left, τIp_single_left,
        Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, map_one, one_mul, map_zero,
        map_add, map_sub, map_mul, map_neg, map_ofNat, Nat.cast_zero, h00, h11, h22, h21]
      split_ifs <;> first | contradiction | ring
    | succ m' =>
      simp only [τAct_single, one_smul, τBasisAct, add_zero, τIp_add_left, τIp_single_left,
        Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, map_one, one_mul, map_zero,
        map_add, map_sub, map_mul, map_neg, map_ofNat, Nat.cast_zero, h00, h11, h22, h21]
      split_ifs <;> first
        | contradiction
        | omega
        | (rw [show m' = 0 by omega]; simp)
        | ring
  | succ k' =>
    cases m with
    | zero =>
      simp only [τAct_single, one_smul, τBasisAct, add_zero, τIp_add_left, τIp_single_left,
        Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, map_one, one_mul,
        map_add, map_sub, map_mul, map_neg, map_ofNat, Nat.cast_zero, map_natCast,
        h00, h11, h22, h12, h21]
      split_ifs <;> first
        | contradiction
        | omega
        | (rw [show k' = 0 by omega]; simp)
        | ring
    | succ m' =>
      simp only [τAct_single, one_smul, τBasisAct, τIp_add_left, τIp_single_left,
        Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, map_one, one_mul,
        map_add, map_sub, map_mul, map_neg, map_ofNat, map_natCast, h00, h11, h22, h12, h21]
      split_ifs <;> first
        | contradiction
        | omega
        | (rw [show k' = m' by omega]; push_cast; ring)
        | (rw [show m' = k' + 1 by omega]; push_cast; ring)
        | (rw [show k' = m' + 1 by omega]; push_cast; ring)
        | ring

private lemma τAct_unitary (X : Mat3) (hX : isGPrime X) (u v : ℕ →₀ ℂ) :
    τIp (τAct X u) v = -τIp u (τAct X v) := by
  refine Finsupp.induction u ?_ ?_
  · simp [τAct, τIp]
  · intro k a f _ _ ihu
    rw [τAct_add_right, τIp_add_left, τIp_add_left, ihu]
    have h1 : Finsupp.single k a = a • Finsupp.single k (1 : ℂ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, τAct_smul_right, τIp_smul_left, τIp_smul_left]
    suffices h : τIp (τAct X (Finsupp.single k (1 : ℂ))) v =
        -τIp (Finsupp.single k (1 : ℂ)) (τAct X v) by
      rw [h]; ring
    refine Finsupp.induction v ?_ ?_
    · simp [τAct, τIp]
    · intro m b g _ _ ihv
      rw [τAct_add_right, τIp_hermitian.1, τIp_hermitian.1, ihv]
      have h2 : Finsupp.single m b = b • Finsupp.single m (1 : ℂ) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [h2, τAct_smul_right, τIp_hermitian.2.1, τIp_hermitian.2.1,
        τAct_unitary_single X hX k m]
      ring

private lemma τAct_E12_apply (u : ℕ →₀ ℂ) (k : ℕ) :
    (τAct (Emat 1 2) u) k = -((k : ℂ) + 1) * u (k + 1) := by
  refine Finsupp.induction u ?_ ?_
  · simp [τAct]
  · intro n a f _ _ ih
    rw [τAct_add_right, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_add, Pi.add_apply, ih,
      τAct_single, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    cases n with
    | zero =>
      simp [τBasisAct, Emat]
    | succ m =>
      by_cases hmk : m = k
      · subst hmk
        simp [τBasisAct, Emat]
        ring
      · simp [τBasisAct, Emat, hmk]

private lemma τAct_irred : isIrredRepOn isGPrimeC τAct := by
  refine ⟨⟨Finsupp.single 0 (1 : ℂ), by simp⟩, ?_⟩
  intro P hP0 hPadd hPsmul hPinv ⟨w, hw0, hPw⟩
  have hsupp : w.support.Nonempty := Finsupp.support_nonempty_iff.mpr hw0
  set N := w.support.max' hsupp
  have hN_ne : w N ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem w.support hsupp)
  have hN_top : ∀ k, N < k → w k = 0 := by
    intro k hk
    by_contra hne
    have hle : k ≤ N := Finset.le_max' w.support k (Finsupp.mem_support_iff.mpr hne)
    omega
  have hdown : ∀ n : ℕ, ∀ u : ℕ →₀ ℂ,
      (∀ k, n < k → u k = 0) → u n ≠ 0 → P u → P (Finsupp.single 0 (1 : ℂ)) := by
    intro n
    induction n with
    | zero =>
      intro u htop hne hPu
      have hu : u = u 0 • Finsupp.single 0 (1 : ℂ) := by
        ext k
        cases k with
        | zero => simp
        | succ m =>
          simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply,
            show ¬ (0 = m + 1) by omega, ite_false, mul_zero]
          exact htop (m + 1) (by omega)
      have hPu' : P (u 0 • Finsupp.single 0 (1 : ℂ)) := hu ▸ hPu
      have hsc := hPsmul (u 0)⁻¹ _ hPu'
      rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsc
      exact hsc
    | succ n ih =>
      intro u htop hne hPu
      have hE12 : isGPrimeC (Emat 1 2) := hermitian_pair_part.2.2.2.2.1.1
      have hPu' : P (τAct (Emat 1 2) u) := hPinv (Emat 1 2) hE12 u hPu
      refine ih (τAct (Emat 1 2) u) ?_ ?_ hPu'
      · intro k hk
        rw [τAct_E12_apply, htop (k + 1) (by omega), mul_zero]
      · rw [τAct_E12_apply]
        have hnz : -((n : ℂ) + 1) ≠ 0 := by
          intro h
          have : ((n + 1 : ℕ) : ℂ) = 0 := by push_cast; linear_combination -h
          exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) this
        exact mul_ne_zero hnz hne
  have hP0_1 : P (Finsupp.single 0 (1 : ℂ)) := hdown N w hN_top hN_ne hPw
  have hup : ∀ k : ℕ, P (Finsupp.single k (1 : ℂ)) := by
    intro k
    induction k with
    | zero => exact hP0_1
    | succ k ih =>
      have hE21 : isGPrimeC (Emat 2 1) := hermitian_pair_part.2.2.2.2.2.1
      have hstep := hPinv (Emat 2 1) hE21 (Finsupp.single k (1 : ℂ)) ih
      have heq : τAct (Emat 2 1) (Finsupp.single k (1 : ℂ)) =
          ((k : ℂ) + 1) • Finsupp.single (k + 1) (1 : ℂ) := by
        rw [τAct_single, one_smul]
        ext m
        cases k with
        | zero => simp [τBasisAct, Emat, Finsupp.single_apply]
        | succ k' => simp [τBasisAct, Emat, Finsupp.single_apply]
      rw [heq] at hstep
      have hnz : ((k : ℂ) + 1) ≠ 0 := by
        have : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        simpa using this
      have hsc := hPsmul ((k : ℂ) + 1)⁻¹ _ hstep
      rw [smul_smul, inv_mul_cancel₀ hnz, one_smul] at hsc
      exact hsc
  intro u
  refine Finsupp.induction u hP0 ?_
  intro k a f _ _ ih
  have h1 : Finsupp.single k a = a • Finsupp.single k (1 : ℂ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [h1]
  exact hPadd _ _ (hPsmul a _ (hup k)) ih

private lemma tau_part :
    isUnitaryRepOn isGPrimeC isGPrime τIp τAct ∧
    isIrredRepOn isGPrimeC τAct ∧
    τAct (Emat 1 2) (Finsupp.single 0 (1 : ℂ)) = 0 ∧
    τAct Z0 (Finsupp.single 0 (1 : ℂ)) = (3 : ℂ) • Finsupp.single 0 (1 : ℂ) := by
  refine ⟨⟨τIp_hermitian, τAct_lieRep, τAct_unitary⟩, τAct_irred, ?_, ?_⟩
  · ext m
    rw [τAct_E12_apply]
    simp
  · ext m
    simp [τAct_single, τBasisAct, Z0, Finsupp.single_apply]

private lemma su21_z0_bound (V : Type) [AddCommGroup V] [Module ℂ V]
    (ip : V → V → ℂ) (ρ : Mat3 → V → V) (hU : isUnitaryHoloSu21 ip ρ) :
    ∀ (w : V) (c : ℝ), w ≠ 0 → ρ Z0 w = (c : ℂ) • w → c ≤ 0 := by
  rcases hU with ⟨⟨hip, hrep, hunit⟩, v0, l0, l1, l2, hv0, hltr, hwt, hE01, hE02, hE12, hcyc⟩
  rcases hip with ⟨hip_add, hip_smul, hip_conj, hip_pos⟩
  rcases hrep with ⟨hrep_addL, hrep_smulL, hrep_addR, hrep_smulR, hrep_br⟩
  have hip_addL : ∀ u1 u2 v, ip (u1 + u2) v = ip u1 v + ip u2 v := by
    intro u1 u2 v
    rw [hip_conj, hip_add, map_add, ← hip_conj, ← hip_conj]
  have hip_smulL : ∀ (c : ℂ) u v, ip (c • u) v = starRingEnd ℂ c * ip u v := by
    intro c u v
    rw [hip_conj, hip_smul, map_mul, ← hip_conj]
  have hip_zeroR : ∀ u, ip u 0 = 0 := by
    intro u
    have := hip_smul u 0 (0 : V)
    simpa using this
  have hsigma_sl3 : ∀ Z, isSl3 Z → isSl3 (sigmaSu21 Z) := by
    intro Z hZ
    simp only [isSl3, sigmaSu21, sigJ, mul_one, mul_neg, neg_neg, neg_one_mul]
    have h := congrArg (starRingEnd ℂ) hZ
    simp only [map_add, map_zero] at h
    calc -(starRingEnd ℂ) (Z 0 0) + -(starRingEnd ℂ) (Z 1 1) + -(starRingEnd ℂ) (Z 2 2)
        = -((starRingEnd ℂ) (Z 0 0) + (starRingEnd ℂ) (Z 1 1) + (starRingEnd ℂ) (Z 2 2)) := by
          ring
      _ = 0 := by rw [h, neg_zero]
  have hunitC : ∀ Z, isSl3 Z → ∀ u v, ip (ρ Z u) v = -ip u (ρ (sigmaSu21 Z) v) := by
    intro Z hZ u v
    let X : Mat3 := ((1 / 2 : ℂ)) • (Z + sigmaSu21 Z)
    let Y : Mat3 := (-(Complex.I / 2)) • (Z - sigmaSu21 Z)
    have hZs : isSl3 (sigmaSu21 Z) := hsigma_sl3 Z hZ
    have hXsl : isSl3 X := by
      simp only [isSl3, X, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      calc (1 / 2 : ℂ) * (Z 0 0 + sigmaSu21 Z 0 0) + (1 / 2 : ℂ) * (Z 1 1 + sigmaSu21 Z 1 1) +
            (1 / 2 : ℂ) * (Z 2 2 + sigmaSu21 Z 2 2)
          = (1 / 2 : ℂ) * ((Z 0 0 + Z 1 1 + Z 2 2) +
              (sigmaSu21 Z 0 0 + sigmaSu21 Z 1 1 + sigmaSu21 Z 2 2)) := by ring
        _ = 0 := by rw [hZ, hZs]; ring
    have hYsl : isSl3 Y := by
      simp only [isSl3, Y, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      calc -(Complex.I / 2) * (Z 0 0 - sigmaSu21 Z 0 0) +
            -(Complex.I / 2) * (Z 1 1 - sigmaSu21 Z 1 1) +
            -(Complex.I / 2) * (Z 2 2 - sigmaSu21 Z 2 2)
          = -(Complex.I / 2) * ((Z 0 0 + Z 1 1 + Z 2 2) -
              (sigmaSu21 Z 0 0 + sigmaSu21 Z 1 1 + sigmaSu21 Z 2 2)) := by ring
        _ = 0 := by rw [hZ, hZs]; ring
    have hXsu : isSu21 X := by
      refine ⟨hXsl, ?_⟩
      funext i j
      fin_cases i <;> fin_cases j <;> simp [sigmaSu21, sigJ, X, map_ofNat] <;> ring
    have hYsu : isSu21 Y := by
      refine ⟨hYsl, ?_⟩
      funext i j
      fin_cases i <;> fin_cases j <;> simp [sigmaSu21, sigJ, Y, map_ofNat] <;> ring
    have hZeq : Z = X + Complex.I • Y := by
      funext i j
      simp only [X, Y, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      calc Z i j = (1 / 2 : ℂ) * (Z i j + sigmaSu21 Z i j) -
            (Complex.I * Complex.I) * ((1 / 2 : ℂ) * (Z i j - sigmaSu21 Z i j)) := by
              rw [Complex.I_mul_I]; ring
        _ = (1 / 2 : ℂ) * (Z i j + sigmaSu21 Z i j) +
            Complex.I * (-(Complex.I / 2) * (Z i j - sigmaSu21 Z i j)) := by ring
    have hZseq : sigmaSu21 Z = X + (-Complex.I) • Y := by
      funext i j
      simp only [X, Y, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      calc sigmaSu21 Z i j = (1 / 2 : ℂ) * (Z i j + sigmaSu21 Z i j) +
            (Complex.I * Complex.I) * ((1 / 2 : ℂ) * (Z i j - sigmaSu21 Z i j)) := by
              rw [Complex.I_mul_I]; ring
        _ = (1 / 2 : ℂ) * (Z i j + sigmaSu21 Z i j) +
            (-Complex.I) * (-(Complex.I / 2) * (Z i j - sigmaSu21 Z i j)) := by ring
    have hIY : isSl3 (Complex.I • Y) := by
      simp only [isSl3, Pi.smul_apply, smul_eq_mul]
      calc Complex.I * Y 0 0 + Complex.I * Y 1 1 + Complex.I * Y 2 2
          = Complex.I * (Y 0 0 + Y 1 1 + Y 2 2) := by ring
        _ = 0 := by rw [hYsl, mul_zero]
    have hmIY : isSl3 ((-Complex.I) • Y) := by
      simp only [isSl3, Pi.smul_apply, smul_eq_mul]
      calc -Complex.I * Y 0 0 + -Complex.I * Y 1 1 + -Complex.I * Y 2 2
          = -Complex.I * (Y 0 0 + Y 1 1 + Y 2 2) := by ring
        _ = 0 := by rw [hYsl, mul_zero]
    rw [hZseq, hZeq, hrep_addL X _ hXsl hIY, hrep_smulL Complex.I Y hYsl,
      hrep_addL X _ hXsl hmIY, hrep_smulL (-Complex.I) Y hYsl,
      hip_addL, hip_smulL, hip_add, hip_smul, Complex.conj_I,
      hunit X hXsu, hunit Y hYsu]
    ring
  have hE01_sl : isSl3 (Emat 0 1) := by simp [isSl3, Emat]
  have hE10_sl : isSl3 (Emat 1 0) := by simp [isSl3, Emat]
  have hE02_sl : isSl3 (Emat 0 2) := by simp [isSl3, Emat]
  have hE20_sl : isSl3 (Emat 2 0) := by simp [isSl3, Emat]
  have hE12_sl : isSl3 (Emat 1 2) := by simp [isSl3, Emat]
  have hE21_sl : isSl3 (Emat 2 1) := by simp [isSl3, Emat]
  have hZ0_sl : isSl3 Z0 := by simp [isSl3, Z0]; ring
  have hsig10 : sigmaSu21 (Emat 1 0) = (-1 : ℂ) • Emat 0 1 := by
    funext i j; fin_cases i <;> fin_cases j <;> simp [sigmaSu21, sigJ, Emat]
  have hsig20 : sigmaSu21 (Emat 2 0) = Emat 0 2 := by
    funext i j; fin_cases i <;> fin_cases j <;> simp [sigmaSu21, sigJ, Emat]
  have hsig21 : sigmaSu21 (Emat 2 1) = Emat 1 2 := by
    funext i j; fin_cases i <;> fin_cases j <;> simp [sigmaSu21, sigJ, Emat]
  have hsigZ0 : sigmaSu21 Z0 = (-1 : ℂ) • Z0 := by
    funext i j; fin_cases i <;> fin_cases j <;> simp [sigmaSu21, sigJ, Z0, map_ofNat]
  have hv0_pos : 0 < (ip v0 v0).re := by
    rcases hip_pos v0 with ⟨him, hre, hiff⟩
    have hne : ip v0 v0 ≠ 0 := mt hiff.mp hv0
    have hre_ne : (ip v0 v0).re ≠ 0 := by
      intro h; exact hne (Complex.ext h him)
    exact lt_of_le_of_ne hre (Ne.symm hre_ne)
  have hl1_le_l0 : l1 ≤ l0 := by
    have hbr : lieBracket3 (Emat 0 1) (Emat 1 0) = Hdiag 1 (-1) 0 := by
      funext i j; fin_cases i <;> fin_cases j <;> simp [lieBracket3, matMul3, Emat, Hdiag]
    have h0 : ρ (Emat 1 0) 0 = 0 := by
      simpa using hrep_smulR (Emat 1 0) hE10_sl 0 v0
    have hnorm : ip (ρ (Emat 1 0) v0) (ρ (Emat 1 0) v0) = ((l0 - l1 : ℝ) : ℂ) * ip v0 v0 := by
      rw [hunitC (Emat 1 0) hE10_sl, hsig10, hrep_smulL (-1) (Emat 0 1) hE01_sl,
        hip_smul, neg_one_mul, neg_neg]
      have hcomm := hrep_br (Emat 0 1) (Emat 1 0) hE01_sl hE10_sl v0
      rw [hbr, hwt 1 (-1) 0 (by ring), hE01, h0, sub_zero] at hcomm
      rw [← hcomm, hip_smul]
      push_cast
      ring
    have hre_ge : 0 ≤ (ip (ρ (Emat 1 0) v0) (ρ (Emat 1 0) v0)).re := (hip_pos _).2.1
    rw [hnorm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre_ge
    nlinarith
  have hl0_le_l2 : l0 ≤ l2 := by
    have hbr : lieBracket3 (Emat 0 2) (Emat 2 0) = Hdiag 1 0 (-1) := by
      funext i j; fin_cases i <;> fin_cases j <;> simp [lieBracket3, matMul3, Emat, Hdiag]
    have h0 : ρ (Emat 2 0) 0 = 0 := by
      simpa using hrep_smulR (Emat 2 0) hE20_sl 0 v0
    have hnorm : ip (ρ (Emat 2 0) v0) (ρ (Emat 2 0) v0) = ((l2 - l0 : ℝ) : ℂ) * ip v0 v0 := by
      rw [hunitC (Emat 2 0) hE20_sl, hsig20]
      have hcomm := hrep_br (Emat 0 2) (Emat 2 0) hE02_sl hE20_sl v0
      rw [hbr, hwt 1 0 (-1) (by ring), hE02, h0, sub_zero] at hcomm
      rw [← hcomm, hip_smul]
      push_cast
      ring
    have hre_ge : 0 ≤ (ip (ρ (Emat 2 0) v0) (ρ (Emat 2 0) v0)).re := (hip_pos _).2.1
    rw [hnorm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre_ge
    nlinarith
  have hZ0_eq : Z0 = Hdiag 1 1 (-2) := by
    funext i j; fin_cases i <;> fin_cases j <;> simp [Z0, Hdiag]
  have hZ0_v0 : ρ Z0 v0 = ((l0 + l1 - 2 * l2 : ℝ) : ℂ) • v0 := by
    rw [hZ0_eq, hwt 1 1 (-2) (by ring)]
    congr 1
    push_cast
    ring
  have hlam_le : l0 + l1 - 2 * l2 ≤ 0 := by linarith
  have hZ0_herm : ∀ u v, ip (ρ Z0 u) v = ip u (ρ Z0 v) := by
    intro u v
    rw [hunitC Z0 hZ0_sl, hsigZ0, hrep_smulL (-1) Z0 hZ0_sl, hip_smul, neg_one_mul, neg_neg]
  have hbr_Z0_01 : lieBracket3 Z0 (Emat 0 1) = 0 := by
    funext i j; fin_cases i <;> fin_cases j <;> simp [lieBracket3, matMul3, Z0, Emat]
  have hbr_Z0_02 : lieBracket3 Z0 (Emat 0 2) = (3 : ℂ) • Emat 0 2 := by
    funext i j; fin_cases i <;> fin_cases j <;> simp [lieBracket3, matMul3, Z0, Emat]; ring
  have hbr_Z0_12 : lieBracket3 Z0 (Emat 1 2) = (3 : ℂ) • Emat 1 2 := by
    funext i j; fin_cases i <;> fin_cases j <;> simp [lieBracket3, matMul3, Z0, Emat]; ring
  have horth : ∀ u : V, ∀ w : V, ∀ c : ℝ,
      ρ Z0 w = (c : ℂ) • w → l0 + l1 - 2 * l2 < c → ip w u = 0 := by
    refine hcyc (fun u => ∀ w : V, ∀ c : ℝ,
        ρ Z0 w = (c : ℂ) • w → l0 + l1 - 2 * l2 < c → ip w u = 0) ?_ ?_ ?_ ?_ ?_
    · intro w c _ _; exact hip_zeroR w
    · intro u1 u2 h1 h2 w c hw hc
      rw [hip_add, h1 w c hw hc, h2 w c hw hc, add_zero]
    · intro a u hu w c hw hc
      rw [hip_smul, hu w c hw hc, mul_zero]
    · intro w c hw hc
      have h1 : (c : ℂ) * ip w v0 = ((l0 + l1 - 2 * l2 : ℝ) : ℂ) * ip w v0 := by
        calc (c : ℂ) * ip w v0
            = starRingEnd ℂ (c : ℂ) * ip w v0 := by rw [Complex.conj_ofReal]
          _ = ip ((c : ℂ) • w) v0 := (hip_smulL _ _ _).symm
          _ = ip (ρ Z0 w) v0 := by rw [hw]
          _ = ip w (ρ Z0 v0) := hZ0_herm w v0
          _ = ip w (((l0 + l1 - 2 * l2 : ℝ) : ℂ) • v0) := by rw [hZ0_v0]
          _ = ((l0 + l1 - 2 * l2 : ℝ) : ℂ) * ip w v0 := hip_smul _ _ _
      have hdiff : ((c - (l0 + l1 - 2 * l2) : ℝ) : ℂ) * ip w v0 = 0 := by
        push_cast at h1 ⊢; linear_combination h1
      have hne : ((c - (l0 + l1 - 2 * l2) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (ne_of_gt hc))
      exact (mul_eq_zero.mp hdiff).resolve_left hne
    · intro u hu
      refine ⟨?_, ?_, ?_⟩
      · intro w c hw hc
        have hsig01 : sigmaSu21 (Emat 0 1) = (-1 : ℂ) • Emat 1 0 := by
          funext i j; fin_cases i <;> fin_cases j <;> simp [sigmaSu21, sigJ, Emat]
        have hstep : ip w (ρ (Emat 1 0) u) = ip (ρ (Emat 0 1) w) u := by
          have := hunitC (Emat 0 1) hE01_sl w u
          rw [hsig01, hrep_smulL (-1) (Emat 1 0) hE10_sl, hip_smul, neg_one_mul, neg_neg] at this
          exact this.symm
        rw [hstep]
        have heig : ρ Z0 (ρ (Emat 0 1) w) = (c : ℂ) • ρ (Emat 0 1) w := by
          have hcomm := hrep_br Z0 (Emat 0 1) hZ0_sl hE01_sl w
          rw [hbr_Z0_01, hw, hrep_smulR (Emat 0 1) hE01_sl] at hcomm
          have h0 : ρ 0 w = 0 := by
            have h0Z : (0 : ℂ) • Z0 = 0 := by funext i j; simp
            rw [← h0Z, hrep_smulL 0 Z0 hZ0_sl w, zero_smul]
          rw [h0] at hcomm
          exact sub_eq_zero.mp hcomm.symm
        exact hu (ρ (Emat 0 1) w) c heig hc
      · intro w c hw hc
        have hsig02 : sigmaSu21 (Emat 0 2) = Emat 2 0 := by
          funext i j; fin_cases i <;> fin_cases j <;> simp [sigmaSu21, sigJ, Emat]
        have hstep : ip w (ρ (Emat 2 0) u) = -ip (ρ (Emat 0 2) w) u := by
          have := hunitC (Emat 0 2) hE02_sl w u
          rw [hsig02] at this
          rw [this, neg_neg]
        rw [hstep]
        have heig : ρ Z0 (ρ (Emat 0 2) w) = ((c + 3 : ℝ) : ℂ) • ρ (Emat 0 2) w := by
          have hcomm := hrep_br Z0 (Emat 0 2) hZ0_sl hE02_sl w
          rw [hbr_Z0_02, hrep_smulL 3 (Emat 0 2) hE02_sl, hw, hrep_smulR (Emat 0 2) hE02_sl] at hcomm
          have heq : ρ Z0 (ρ (Emat 0 2) w) = (c : ℂ) • ρ (Emat 0 2) w + (3 : ℂ) • ρ (Emat 0 2) w :=
            eq_add_of_sub_eq' hcomm.symm
          rw [heq, ← add_smul]
          push_cast
          rfl
        rw [hu (ρ (Emat 0 2) w) (c + 3) heig (by linarith), neg_zero]
      · intro w c hw hc
        have hsig12 : sigmaSu21 (Emat 1 2) = Emat 2 1 := by
          funext i j; fin_cases i <;> fin_cases j <;> simp [sigmaSu21, sigJ, Emat]
        have hstep : ip w (ρ (Emat 2 1) u) = -ip (ρ (Emat 1 2) w) u := by
          have := hunitC (Emat 1 2) hE12_sl w u
          rw [hsig12] at this
          rw [this, neg_neg]
        rw [hstep]
        have heig : ρ Z0 (ρ (Emat 1 2) w) = ((c + 3 : ℝ) : ℂ) • ρ (Emat 1 2) w := by
          have hcomm := hrep_br Z0 (Emat 1 2) hZ0_sl hE12_sl w
          rw [hbr_Z0_12, hrep_smulL 3 (Emat 1 2) hE12_sl, hw, hrep_smulR (Emat 1 2) hE12_sl] at hcomm
          have heq : ρ Z0 (ρ (Emat 1 2) w) = (c : ℂ) • ρ (Emat 1 2) w + (3 : ℂ) • ρ (Emat 1 2) w :=
            eq_add_of_sub_eq' hcomm.symm
          rw [heq, ← add_smul]
          push_cast
          rfl
        rw [hu (ρ (Emat 1 2) w) (c + 3) heig (by linarith), neg_zero]
  intro w c hw0 hwc
  by_contra hgt
  rw [not_le] at hgt
  have hzero : ip w w = 0 := horth w w c hwc (by linarith)
  exact hw0 ((hip_pos w).2.2.mp hzero)

private lemma non_exhaustion (V : Type) [AddCommGroup V] [Module ℂ V]
    (ip : V → V → ℂ) (ρ : Mat3 → V → V) (hU : isUnitaryHoloSu21 ip ρ)
    (Φ : (ℕ →₀ ℂ) → V)
    (hΦadd : ∀ u v, Φ (u + v) = Φ u + Φ v)
    (hΦsmul : ∀ (c : ℂ) u, Φ (c • u) = c • Φ u)
    (hΦeq : ∀ X, isGPrimeC X → ∀ u, Φ (τAct X u) = ρ X (Φ u)) :
    ∀ u, Φ u = 0 := by
  have hΦ0 : Φ 0 = 0 := by
    have := hΦsmul 0 0
    simpa using this
  have hΦe0 : Φ (Finsupp.single 0 (1 : ℂ)) = 0 := by
    by_contra hne
    have heig : ρ Z0 (Φ (Finsupp.single 0 (1 : ℂ))) =
        ((3 : ℝ) : ℂ) • Φ (Finsupp.single 0 (1 : ℂ)) := by
      rw [← hΦeq Z0 hermitian_pair_part.2.2.1, tau_part.2.2.2, hΦsmul]
      norm_num
    have hle := su21_z0_bound V ip ρ hU (Φ (Finsupp.single 0 (1 : ℂ))) 3 hne heig
    linarith
  refine τAct_irred.2 (fun u => Φ u = 0) hΦ0 ?_ ?_ ?_
    ⟨Finsupp.single 0 (1 : ℂ), by simp, hΦe0⟩
  · intro u v hu hv
    rw [hΦadd, hu, hv, add_zero]
  · intro c u hu
    rw [hΦsmul, hu, smul_zero]
  · intro X hX u hu
    rw [hΦeq X hX u, hu]
    have h0 := hU.1.2.1.2.2.2.1 X hX.1 0 (0 : V)
    simpa using h0

theorem OMA.solution : type_of% @OMA.S_mo_330522.main :=
  ⟨hermitian_pair_part, tau_part, su21_z0_bound, non_exhaustion⟩
