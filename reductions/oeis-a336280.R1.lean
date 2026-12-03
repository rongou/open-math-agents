import OMAStatements.S_oeis_a336280

open Matrix Fin.NatCast

namespace OMA.R_oeis_a336280_R1

open OMA.S_oeis_a336280

private lemma frobenius_shift_det {q p k n : ℕ} [Fact q.Prime] (hq : q ≠ 2)
    (hp : Odd p) (hpk : p ∣ q ^ k + 1)
    (S : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod q)) (hs : S ^ p = 1) :
    ((1 + S) ^ p - 1).det ≠ 0 := by
  intro hd
  obtain ⟨v, hv, hvzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  let U := 1 + S
  have hu : U ^ p *ᵥ v = v := by
    change (U ^ p - 1) *ᵥ v = 0 at hvzero
    exact sub_eq_zero.mp (by simpa [Matrix.sub_mulVec] using hvzero)
  have hfix (a : ℕ) : U ^ (p * a) *ᵥ v = v := by
    rw [pow_mul]
    induction a with
    | zero => simp
    | succ j hj => rw [pow_succ', ← Matrix.mulVec_mulVec, hj, hu]
  obtain ⟨l, hl⟩ := hpk
  have hs' : S ^ (q ^ k + 1) = 1 := by rw [hl, pow_mul, hs, one_pow]
  have hU : U ^ (q ^ k + 1) *ᵥ v = v := by rw [hl, hfix]
  have hfrob : U ^ (q ^ k) = 1 + S ^ (q ^ k) := by
    change (1 + S) ^ (q ^ k) = _
    rw [add_pow_char_pow_of_commute q k (Commute.one_left S), one_pow]
  have hcalc : S * U ^ (q ^ k + 1) = U ^ 2 := by
    calc
      S * U ^ (q ^ k + 1) = (S * (1 + S ^ (q ^ k))) * U := by
        rw [pow_succ U, hfrob, mul_assoc]
      _ = (S + 1) * U := by
        have hm : S * (1 + S ^ (q ^ k)) = S + 1 := by
          calc
            S * (1 + S ^ (q ^ k)) = S * 1 + S * S ^ (q ^ k) := mul_add _ _ _
            _ = S + 1 := by rw [mul_one, ← pow_succ', hs']
        rw [hm]
      _ = U ^ 2 := by rw [add_comm S 1, pow_two]
  have htwo : U ^ 2 *ᵥ v = S *ᵥ v := by
    rw [← hcalc, ← Matrix.mulVec_mulVec, hU]
  have hthree : U ^ 3 *ᵥ v = -v := by
    have hcomp : U * S = U ^ 2 - S - 1 := by dsimp [U]; noncomm_ring
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ', ← Matrix.mulVec_mulVec, htwo,
      Matrix.mulVec_mulVec, hcomp, Matrix.sub_mulVec, Matrix.sub_mulVec, htwo]
    simp
  have hneg (a : ℕ) : (U ^ 3) ^ a *ᵥ v = (-1 : ZMod q) ^ a • v := by
    induction a with
    | zero => simp
    | succ j hj =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, hj, Matrix.mulVec_smul, hthree,
        pow_succ, mul_smul]
      simp
  have heq : v = -v := by
    have h := hneg p
    rw [← pow_mul, mul_comm 3 p, hfix, hp.neg_pow, one_pow, neg_smul, one_smul] at h
    exact h
  apply hv
  have hunit : (2 : ZMod q) ≠ 0 := by
    have h := (Fact.out : q.Prime).two_le
    intro hbad
    have hdiv : q ∣ (2 : ℕ) := by exact (ZMod.natCast_eq_zero_iff 2 q).mp hbad
    have ht := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) hdiv
    omega
  ext i
  have hi := congrFun heq i
  change v i = -v i at hi
  have hz : (2 : ZMod q) * v i = 0 := by linear_combination hi
  exact (mul_eq_zero.mp hz).resolve_left hunit

private lemma shift_power {R : Type*} [Semiring R] (n : ℕ) [NeZero n] (j : ℕ) :
    (Equiv.Perm.permMatrix R (Equiv.subRight (1 : Fin n))) ^ j =
      Equiv.Perm.permMatrix R (Equiv.subRight (j : Fin n)) := by
  induction j with
  | zero =>
    have he : Equiv.subRight ((0 : ℕ) : Fin n) = 1 := by ext i; simp
    rw [pow_zero, he, permMatrix_one]
  | succ j hj =>
    rw [pow_succ, hj, ← permMatrix_mul]
    congr 1
    ext i
    simp [Nat.cast_succ, sub_sub]

private lemma shift_power_entry {R : Type*} [Semiring R] (n : ℕ) [NeZero n] (j : ℕ)
    (i l : Fin n) :
    ((Equiv.Perm.permMatrix R (Equiv.subRight (1 : Fin n))) ^ j) i l =
      if i - l = (j : Fin n) then 1 else 0 := by
  rw [shift_power]
  have h : i - (j : Fin n) = l ↔ i - l = j := by
    constructor
    · intro h; rw [← h]; simp
    · intro h; rw [← h]; simp
  simp [PEquiv.toMatrix_apply, h]

private lemma binomial_shift {R : Type*} [CommRing R] (n : ℕ) [NeZero n] :
    ((1 + Equiv.Perm.permMatrix R (Equiv.subRight (1 : Fin n))) ^ n - 1) =
      Matrix.circulant (fun i : Fin n => (n.choose i.val : R)) := by
  let S := Equiv.Perm.permMatrix R (Equiv.subRight (1 : Fin n))
  have hS : S ^ n = 1 := by
    change (Equiv.Perm.permMatrix R (Equiv.subRight (1 : Fin n))) ^ n = 1
    rw [shift_power, Fin.natCast_self]
    have h : Equiv.subRight (0 : Fin n) = 1 := by ext i; simp
    rw [h, permMatrix_one]
  have hBin : (1 + S) ^ n = ∑ j ∈ Finset.range (n + 1), (n.choose j : R) • S ^ j := by
    rw [add_comm, (Commute.one_right S).add_pow]
    simp only [one_pow, mul_one, Algebra.smul_def, map_natCast]
    exact Finset.sum_congr rfl fun j _ => (Nat.cast_commute _ _).symm.eq
  change (1 + S) ^ n - 1 = _
  rw [hBin, Finset.sum_range_succ, hS, Nat.choose_self, Nat.cast_one, one_smul, add_sub_cancel_right]
  ext i l
  simp only [Matrix.sum_apply, Matrix.smul_apply, S, shift_power_entry, Matrix.circulant_apply]
  rw [Finset.sum_eq_single (i - l).val]
  · simp
  · intro j hj hne
    have hjn := Finset.mem_range.mp hj
    have ht : i - l ≠ (j : Fin n) := by
      intro hh
      apply hne
      have hval := congrArg Fin.val hh
      simpa [Fin.val_natCast, Nat.mod_eq_of_lt hjn] using hval.symm
    simp [ht]
  · intro hn
    exact (hn (Finset.mem_range.mpr (i - l).isLt)).elim

/-- A nonsplit prime factor above an odd prime order cannot have a power
congruent to minus one modulo the order. -/
theorem no_inverting_frobenius {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpodd : Odd p) (hpq : p < q) (hinvert : p ∣ q ^ k + 1) :
    ¬ (q : ℤ) ∣ wendt p := by
  intro hdiv
  have : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by have := hp.two_le; omega
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  have hzero : (wendt (n + 1) : ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdiv
  change (Int.castRingHom (ZMod q)) (wendt (n + 1)) = 0 at hzero
  rw [wendt, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_circulant] at hzero
  simp only [Int.coe_castRingHom, Int.cast_natCast] at hzero
  let S := Equiv.Perm.permMatrix (ZMod q) (Equiv.subRight (1 : Fin (n + 1)))
  have hs : S ^ (n + 1) = 1 := by
    change (Equiv.Perm.permMatrix (ZMod q) (Equiv.subRight (1 : Fin (n + 1)))) ^ (n + 1) = 1
    rw [shift_power, Fin.natCast_self]
    have h : Equiv.subRight (0 : Fin (n + 1)) = 1 := by ext i; simp
    rw [h, permMatrix_one]
  apply frobenius_shift_det hq2 hpodd hinvert S hs
  rw [show ((1 + S) ^ (n + 1) - 1) =
      Matrix.circulant (fun i : Fin (n + 1) => ((n + 1).choose i.val : ZMod q)) from
      binomial_shift (n + 1)]
  exact hzero

/-- The prime-factor assertion after excluding every prime with a power
congruent to `-1` modulo the Wendt index. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p < q →
    (∀ k : ℕ, ¬ p ∣ q ^ k + 1) → (q : ℤ) ∣ wendt p → q % p = 1

/-- The original least-prime assertion. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → IsLeast {r : ℕ | r.Prime ∧ p < r ∧ r % p = 1} q →
    (q : ℤ) ∣ wendt p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a336280.main := by
  intro h₁ h₂
  refine ⟨?_, h₂⟩
  intro p q hp hq hpq hd
  by_cases hp2 : p = 2
  · subst p
    exact (hq.eq_two_or_odd.resolve_left (by omega))
  · apply h₁ p q hp hq hpq _ hd
    intro k hk
    exact no_inverting_frobenius hp hq (hp.odd_of_ne_two hp2) hpq hk hd

end OMA.R_oeis_a336280_R1
