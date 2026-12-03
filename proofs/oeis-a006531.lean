import OMAStatements.S_oeis_a006531

/-! Eventual periodicity of Bala's signed Stirling formula for labelled semiorders.
Finite differences make the eventual Euler period uniform in the Stirling index. -/
namespace Deldor14.Semiorders
open OMA.S_oeis_a006531 Finset

variable {R : Type*} [CommRing R]

private def delta (f : ℕ → R) : ℕ → ℕ → R
  | 0,t => f t
  | k+1,t => delta f k (t+1) - delta f k t

private theorem deltaLinear (f : ℕ → R) (k t : ℕ) :
    delta (fun i => (i:R)*f i) (k+1) t =
    ((t:R)+k+1)*delta f (k+1) t+((k:R)+1)*delta f k t := by
  induction k generalizing t with
  | zero => simp [delta];ring
  | succ k ih =>
    change delta _ (k+1) (t+1)-delta _ (k+1) t=_
    rw [ih,ih]
    simp only [delta,Nat.cast_succ]
    ring

private theorem deltaOne (k t : ℕ) :
    delta (fun _ => (1:R)) (k+1) t=0 := by
  induction k generalizing t with
  | zero => simp [delta]
  | succ k ih => rw [delta,ih,ih,sub_self]

private theorem deltaStirling (n k : ℕ) :
    delta (fun i : ℕ => (i:R)^n) k 0 = (k.factorial:R)*(stirling2 n k:R) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [delta, stirling2]
    | succ k => simpa only [pow_zero,stirling2,Nat.cast_zero,mul_zero] using deltaOne (R:=R) k 0
  | succ n ih =>
    cases k with
    | zero => simp [delta,stirling2]
    | succ k =>
      simp only [pow_succ']
      rw [deltaLinear,ih,ih,stirling2,Nat.factorial_succ]
      push_cast
      ring

-- The modulus itself bounds every prime-power exponent.
private theorem powers (m : ℕ) : ∀ n ≥ m, ∀ x T : ℕ,
    m.totient ∣ T → Nat.ModEq m (x^(n+T)) (x^n) := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => simp [Nat.ModEq]
  | one => simp [Nat.ModEq,Nat.mod_one]
  | prime_pow p k hp hk =>
    intro n hn x T hT
    by_cases d : p ∣ x
    · have kn : k ≤ n := (Nat.lt_pow_self hp.one_lt).le.trans hn
      have z (j : ℕ) (hj : k ≤ j) : p^k ∣ x^j :=
        (pow_dvd_pow_of_dvd d k).trans (pow_dvd_pow x hj)
      exact (z _ (by omega)).modEq_zero_nat.trans (z _ kn).modEq_zero_nat.symm
    · obtain ⟨l,rfl⟩ := hT
      have h := (Nat.ModEq.pow_totient ((hp.coprime_iff_not_dvd.mpr d).symm.pow_right k)).pow l
      simpa [pow_add,pow_mul] using h.mul_left (x^n)
  | coprime a b ha hb hcp iha ihb =>
    intro n hn x T d
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcp).mp
      ⟨iha n ((Nat.le_mul_of_pos_right _ (by omega)).trans hn) x T
        ((Nat.totient_dvd_of_dvd (dvd_mul_right a b)).trans d),
       ihb n ((Nat.le_mul_of_pos_left _ (by omega)).trans hn) x T
        ((Nat.totient_dvd_of_dvd (dvd_mul_left b a)).trans d)⟩

private def summand (m n k : ℕ) : ZMod m :=
  (-1)^(n+k) * ((catalan k : ZMod m)*((k.factorial:ZMod m)*(stirling2 n k:ZMod m)))

private theorem cut (m n : ℕ) (hm : 0 < m) (hn : m ≤ n + 1) :
    (a n : ZMod m)=∑ k ∈ range m,summand m n k := by
  unfold a
  push_cast
  simp only [mul_assoc]
  change (∑ k ∈ range (n+1),summand m n k)=_
  rw [show n+1=m+(n+1-m) by omega,sum_range_add]
  apply add_eq_left.mpr
  apply sum_eq_zero
  intro i _
  have z := (ZMod.natCast_eq_zero_iff (m+i).factorial m).mpr (Nat.dvd_factorial hm (by omega))
  simp [summand,z]

theorem result : type_of% @OMA.S_oeis_a006531.main := by
  intro m hm
  letI : NeZero m := ⟨by omega⟩
  refine ⟨m.totient,m,Nat.totient_pos.mpr hm,dvd_rfl,fun n hn => ?_⟩
  apply (ZMod.intCast_eq_intCast_iff _ _ m).mp
  rw [cut m (n+m.totient) hm (by omega),cut m n hm (by omega)]
  refine sum_congr rfl fun k _ => ?_
  have point : (fun i : ℕ => (i : ZMod m)^(n+m.totient)) = (fun i : ℕ => (i : ZMod m)^n) := by
    funext i
    simpa only [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ m).mpr (powers m n hn i m.totient dvd_rfl)
  have sign : (-1:ZMod m)^m.totient=1 := by
    exact congrArg (fun u : (ZMod m)ˣ => (u : ZMod m))
      (ZMod.pow_totient (-(1 : (ZMod m)ˣ)))
  unfold summand
  rw [← deltaStirling,← deltaStirling,point,show n+m.totient+k=(n+k)+m.totient by omega,pow_add,sign,mul_one]
end Deldor14.Semiorders
theorem OMA.solution : type_of% @OMA.S_oeis_a006531.main := Deldor14.Semiorders.result
