import OMAStatements.S_mo_468395
import Mathlib

open OMA.S_mo_468395

namespace OMA.P_mo_468395

instance (R : CommDomain) : CommRing R.Carrier :=
  letI : Add R.Carrier := ⟨R.add⟩
  letI : Mul R.Carrier := ⟨R.mul⟩
  letI : Neg R.Carrier := ⟨R.neg⟩
  letI : Zero R.Carrier := ⟨R.zero⟩
  letI : One R.Carrier := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add R.add_left_neg R.mul_assoc
    R.mul_comm R.one_mul R.left_distrib

instance (R : CommDomain) : Nontrivial R.Carrier where
  exists_pair_ne := ⟨R.one, R.zero, R.one_ne_zero⟩

instance (R : CommDomain) : NoZeroDivisors R.Carrier where
  eq_zero_or_eq_zero_of_mul_eq_zero := R.mul_eq_zero

variable (R : CommDomain)

lemma dp (q : R.Carrier) (n : ℕ) : domPow R q n = q ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => change domPow R q n * q = _; rw [ih, pow_succ]

lemma fs (n : ℕ) (f : ℕ → R.Carrier) :
    finSum R n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finSum, Finset.sum_range_succ, ih]
    rfl

variable {R} {N : ℕ} {q : R.Carrier}

lemma prim (h : PrimRoot R N q) : IsPrimitiveRoot q N := by
  have hp : q ^ N = 1 := (dp R q N).symm.trans h.2.1
  have hN := h.1
  refine ⟨hp, fun n hn => ?_⟩
  have hm : q ^ (n % N) = 1 := by
    conv at hn => lhs; rw [← Nat.mod_add_div n N, pow_add, pow_mul, hp, one_pow, mul_one]
    exact hn
  apply Nat.dvd_iff_mod_eq_zero.mpr
  by_contra hz
  exact h.2.2 _ (Nat.pos_of_ne_zero hz) (Nat.mod_lt _ (by omega)) ((dp R q _).trans hm)

variable (N) (q)
abbrev p := rootInv R N q

lemma qp (h : PrimRoot R N q) : q * p N q = 1 := by
  have hN := h.1
  change q * domPow R q (N-1) = 1
  rw [dp, ← pow_succ', show N-1+1=N by omega]
  exact (prim h).pow_eq_one

lemma diff (hN : 3 ≤ N) (h : PrimRoot R N q) : q - p N q ≠ 0 := by
  intro hz
  have he := sub_eq_zero.mp hz
  have hh := qp N q h
  rw [← he, ← pow_two] at hh
  exact h.2.2 2 (by omega) (by omega) ((dp R q _).trans hh)

lemma invpow (h : PrimRoot R N q) (n : ℕ) : q ^ n * p N q ^ n = 1 := by
  rw [← mul_pow, qp N q h, one_pow]

lemma formula (h : PrimRoot R N q) (n : ℕ) :
    (q - p N q) * qInt R N q n = q ^ n - p N q ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => change (q - p N q) * 0 = _; simp
  | one => change (q - p N q) * 1 = _; simp
  | more n ih₁ ih₂ =>
    change (q - p N q) * ((q + p N q) * qInt R N q (n+1) - qInt R N q n) = _
    rw [mul_sub, mul_left_comm (q - p N q), ih₂, ih₁]
    simp only [pow_succ]
    linear_combination (q ^ n - p N q ^ n) * (qp N q h)

lemma nonzero (h : PrimRoot R N q) (n : ℕ) (hn : ¬ N ∣ 2*n) :
    qInt R N q n ≠ 0 := by
  intro hz
  have hf := formula N q h n
  rw [hz] at hf
  change (q - p N q) * 0 = _ at hf
  have he : q ^ n = p N q ^ n := sub_eq_zero.mp (by simpa only [mul_zero] using hf.symm)
  have hi := invpow N q h n
  rw [← he, ← pow_two, ← pow_mul, Nat.mul_comm] at hi
  exact hn ((prim h).dvd_of_pow_eq_one _ hi)

lemma reflect (hN : 3 ≤ N) (h : PrimRoot R N q) (m n : ℕ) (hn : N ∣ m+n) :
    qInt R N q m = - qInt R N q n := by
  have he : q ^ m * q ^ n = 1 := by
    rw [← pow_add]
    exact ((prim h).pow_eq_one_iff_dvd _).mpr hn
  have hm : q ^ m = p N q ^ n := by
    linear_combination p N q ^ n * he - q ^ m * (invpow N q h n)
  have hn' : p N q ^ m = q ^ n := by
    linear_combination q ^ n * (invpow N q h m) - p N q ^ m * he
  apply mul_left_cancel₀ (diff N q hN h)
  rw [mul_neg, formula N q h, formula N q h, hm, hn']
  ring

lemma classification (hN : 3 ≤ N) (h : PrimRoot R N q)
    (n : ℕ) (hn : 0 < n) (hnN : n < N) (hdiv : ¬ N ∣ 2*n)
    (ht : qInt R N q (n*2) = qInt R N q n * qInt R N q 2) :
    n = 1 ∨ n+1 = N := by
  have hd : qInt R N q (n*2) = qInt R N q n * (q^n + p N q^n) := by
    apply mul_left_cancel₀ (diff N q hN h)
    rw [formula N q h, ← mul_assoc, formula N q h, pow_mul, pow_mul]
    ring
  have hs : q ^ n + p N q ^ n = q + p N q := by
    apply mul_left_cancel₀ (nonzero N q h n hdiv)
    rw [← hd, ht]
    congr 1
    change (q+p N q)*1 + - (0 : R.Carrier) = _
    ring
  have hf : (q^n-q)*(q^n-p N q) = 0 := by
    linear_combination q^n * hs - invpow N q h n + qp N q h
  rcases mul_eq_zero.mp hf with hz | hz
  · left
    have he := sub_eq_zero.mp hz
    have hq : q^(n-1) = 1 := by
      apply mul_right_cancel₀ (show q ≠ 0 by
        intro hq
        have hh := qp N q h
        rw [hq, zero_mul] at hh
        exact zero_ne_one hh)
      rw [← pow_succ, show n-1+1=n by omega, one_mul, he]
    by_contra hh
    exact h.2.2 _ (by omega) (by omega) ((dp R q _).trans hq)
  · right
    have he := sub_eq_zero.mp hz
    have hq : q^(n+1) = 1 := by rw [pow_succ, he, mul_comm, qp N q h]
    by_contra hh
    exact h.2.2 _ (by omega) (by omega) ((dp R q _).trans hq)

lemma odddiv (hN : N % 2 = 1) (n : ℕ) (hn : 0 < n) (hnN : n < N) : ¬ N ∣ 2*n := by
  intro hd
  have hc : N.Coprime 2 := Nat.coprime_two_right.mpr ⟨N/2, by omega⟩
  exact (not_le_of_gt hnN) (Nat.le_of_dvd hn (hc.dvd_of_dvd_mul_left hd))

lemma zerotrans : IsTransparent R N q 0 := by
  intro k hk
  change qInt R N q (1*(k+1)) = R.mul R.one (qInt R N q (k+1))
  rw [one_mul, R.one_mul]

lemma rowneg (hN : 3 ≤ N) (h : PrimRoot R N q) (k : ℕ) :
    sMat R N q (N-2) k = R.neg (sMat R N q 0 k) := by
  change qInt R N q ((N-2+1)*(k+1)) = - qInt R N q (1*(k+1))
  apply reflect N q hN h
  refine ⟨k+1, ?_⟩
  rw [← Nat.add_mul]
  congr 1
  omega

lemma dimneg (hN : 3 ≤ N) (h : PrimRoot R N q) : qDim R N q (N-2) = R.neg R.one := by
  simpa only [sMat, qDim, Nat.zero_add, Nat.mul_one, Nat.one_mul, qInt] using rowneg N q hN h 0

lemma ker (hN : 3 ≤ N) (ho : N % 2 = 1) (h : PrimRoot R N q) : HasNonzeroSKernel R N q := by
  classical
  have hr : verlindeRank N = N := by simp [verlindeRank, ho]
  refine ⟨fun j => (if j=0 then 1 else 0) + (if j=N-2 then 1 else 0), ?_, ?_⟩
  · refine ⟨0, by omega, ?_⟩
    change (if 0=0 then 1 else 0) + (if 0=N-2 then 1 else 0) ≠ (0 : R.Carrier)
    simp [show 0 ≠ N-2 by omega]
  · intro k hk
    rw [hr, fs]
    change (∑ j ∈ Finset.range (N-1), ((if j=0 then 1 else 0) + (if j=N-2 then 1 else 0))*sMat R N q j k) = 0
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_range, if_pos (show 0 < N-1 by omega),
      if_pos (show N-2 < N-1 by omega)]
    have hh : sMat R N q (N-2) k = - sMat R N q 0 k := rowneg N q hN h k
    rw [hh, add_neg_cancel]

end OMA.P_mo_468395

open OMA.P_mo_468395

theorem OMA.solution : type_of% @OMA.S_mo_468395.main := by
  classical
  have oddpart : ∀ (R : CommDomain) (N : ℕ) (q : R.Carrier),
      3 ≤ N → N % 2 = 1 → PrimRoot R N q →
      (∀ j : ℕ, j+1<N → (IsTransparent R N q j ↔ j=0 ∨ j=N-2)) ∧
      qDim R N q (N-2) = R.neg R.one ∧ oddTwist R N q 0 = R.one ∧
      oddTwist R N q (N-2) = R.neg R.one ∧
      (∀ k, sMat R N q (N-2) k = R.neg (sMat R N q 0 k)) ∧ HasNonzeroSKernel R N q := by
    intro R N q hN ho h
    have hr : verlindeRank N = N := by simp [verlindeRank, ho]
    refine ⟨?_, dimneg N q hN h, by simp [oddTwist, domPow], ?_, rowneg N q hN h, ker N q hN ho h⟩
    · intro j hj
      constructor
      · intro ht
        have hs := ht 1 (by omega)
        change qInt R N q ((j+1)*2) = qInt R N q (j+1) * qInt R N q 2 at hs
        have hc := classification N q hN h (j+1) (by omega) hj (odddiv N ho _ (by omega) hj) hs
        omega
      · rintro (rfl | rfl)
        · exact zerotrans N q
        · intro k hk
          rw [rowneg N q hN h, dimneg N q hN h]
          change - qInt R N q (1*(k+1)) = (-1 : R.Carrier)*qInt R N q (k+1)
          rw [Nat.one_mul, neg_one_mul]
    · unfold oddTwist
      rw [if_neg (by omega), show N-2+2=N by omega, dp]
      change - (q ^ ((N-2)*N*((N+1)/2))) = -1
      rw [Nat.mul_comm (N-2) N, Nat.mul_assoc, pow_mul, (prim h).pow_eq_one, one_pow]
  refine ⟨oddpart, ?_, ?_, ?_, ?_⟩
  · intro R l q hl h j hj
    have hr : verlindeRank (2*l) = l := by simp [verlindeRank]
    constructor
    · intro ht
      have hs := ht 1 (by omega)
      change qInt R (2*l) q ((j+1)*2) = qInt R (2*l) q (j+1)*qInt R (2*l) q 2 at hs
      have hd : ¬ (2*l) ∣ 2*(j+1) := fun hd => by
        have := Nat.le_of_dvd (by omega : 0 < 2*(j+1)) hd
        omega
      have hc := classification (2*l) q (by omega) h (j+1) (by omega) (by omega) hd hs
      omega
    · rintro rfl
      exact zerotrans (2*l) q
  · intro R N q hN ho h
    refine ⟨?_, ?_, ?_⟩
    · intro j k
      unfold sMat
      rw [Nat.mul_comm]
    · intro j hj
      exact nonzero N q h (j+1) (odddiv N ho _ (by omega) hj)
    · intro j hj
      change qInt R N q (N-2-j+1) = - qInt R N q (j+1)
      exact reflect N q hN h _ _ ⟨1, by omega⟩
  · have hp : PrimRoot eisensteinDomain 3 omegaRoot := by
      refine ⟨by decide, by decide, ?_⟩
      intro m hm hn
      interval_cases m <;> decide
    have hh := oddpart eisensteinDomain 3 omegaRoot (by decide) (by decide) hp
    exact ⟨hp, (hh.1 1 (by decide)).mpr (Or.inr rfl), hh.2.2.2.1, hh.2.2.2.2.2⟩
  · refine ⟨?_, ?_, ?_⟩
    · refine ⟨by decide, by decide, ?_⟩
      intro m hm hn
      interval_cases m <;> decide
    · intro ht
      have hh := ht 1 (by decide)
      exact (by decide : sMat eisensteinDomain 6 sixthRoot 1 1 ≠ eisensteinDomain.mul (qDim eisensteinDomain 6 sixthRoot 1) (qDim eisensteinDomain 6 sixthRoot 1)) hh
    · rintro ⟨c, ⟨j, hj, hj'⟩, h⟩
      have h0 := h 0 (by decide)
      have h1 := h 1 (by decide)
      change eisensteinDomain.add (eisensteinDomain.add (0,0) (eisMul (c 0) (1,0))) (eisMul (c 1) (1,0)) = (0,0) at h0
      change eisensteinDomain.add (eisensteinDomain.add (0,0) (eisMul (c 0) (1,0))) (eisMul (c 1) (-1,0)) = (0,0) at h1
      have a := congrArg Prod.fst h0
      have b := congrArg Prod.snd h0
      have d := congrArg Prod.fst h1
      have e := congrArg Prod.snd h1
      simp [eisensteinDomain, eisMul] at a b d e
      change j+1<3 at hj
      have hj2 : j < 2 := by omega
      interval_cases j <;> apply hj' <;> apply Prod.ext <;> simp <;> omega
