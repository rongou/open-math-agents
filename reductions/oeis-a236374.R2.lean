import OMAStatements.S_oeis_a236374
import Mathlib

/-!
# A Lucas certificate reduction for Sun's A236374

Credit: @NikitaSergeev07

For an attainable index m, put N = 2^(m-1) phi(m) - 1. The monic
Chebyshev polynomial C_d gives the Lucas trace at d = (N+1)/4.
H1 is a sufficient primality criterion for odd integers with a zero trace.
H2 asks for one attainable index with such a trace at each input.
The local criterion is proved below. Constructing the witnesses in H2
for every input remains open. See Rødseth, BIT 34 (1994), 451-454.
-/

namespace OMA.R_oeis_a236374_R2

def H1 : Prop := ∀ (N h a : ℕ) (t : ℤ), 1 < N → Odd N → N < (2^(a+2)-1)^2 →
  (N : ℤ) ∣ (Polynomial.Chebyshev.C ℤ ((h * 2^a : ℕ) : ℤ)).eval t → N.Prime

def H2 : Prop := ∀ n : ℕ, 31 < n → ∃ k m t : ℕ,
  0 < k ∧ k < n ∧ 3 ≤ m ∧ 4*k.totient + (n-k).totient = 8*m ∧
  t < 2^(m-1)*m.totient-1 ∧
  ((2^(m-1)*m.totient-1 : ℕ) : ℤ) ∣
    (Polynomial.Chebyshev.C ℤ ((m.totient * 2^(m-3) : ℕ) : ℤ)).eval (t : ℤ)

/-- Frobenius fixes an element of norm one or exchanges it with its inverse. -/
theorem root_power (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [CharP K p]
    (u : K) (hu : u ≠ 0) (t : ℤ) (ht : u + u⁻¹ = t) :
    u^(p-1) = 1 ∨ u^(p+1) = 1 := by
  have hp := Fact.out (p := p.Prime)
  have hf : (t : K)^p = t := by
    let f := ZMod.castHom (R := K) (m := p) (by exact dvd_refl p)
    have h := congrArg f (ZMod.pow_card (t : ZMod p))
    simpa only [map_pow, map_intCast] using h
  have he : u^p + (u⁻¹)^p = u + u⁻¹ := by
    rw [← add_pow_char, ht, hf]
  have hi : u^p * (u⁻¹)^p = 1 := by rw [← mul_pow, mul_inv_cancel₀ hu, one_pow]
  have hfactors : (u^p-u)*(u^p-u⁻¹) = 0 := by
    linear_combination (u^p)*he - hi + (mul_inv_cancel₀ hu : u*u⁻¹=1)
  rcases mul_eq_zero.mp hfactors with h | h
  · left
    have hh := sub_eq_zero.mp h
    rw [← Nat.sub_add_cancel hp.pos, pow_succ] at hh
    exact mul_right_cancel₀ hu (by simpa using hh : u^(p-1)*u = 1*u)
  · right
    rw [pow_succ, sub_eq_zero.mp h, inv_mul_cancel₀ hu]

theorem trace_roots {K : Type*} [Field K] (t : ℤ) (u : K) (hu : u ≠ 0)
    (ht : u + u⁻¹ = t) (n : ℕ) :
    (((Polynomial.Chebyshev.C ℤ ((n : ℕ) : ℤ)).eval t : ℤ) : K) = u^n + (u⁻¹)^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Polynomial.Chebyshev.C_zero]; ring
  | one => simpa using ht.symm
  | more n h0 h1 =>
    push_cast
    rw [Polynomial.Chebyshev.C_add_two, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
    push_cast
    push_cast at h1
    rw [h0, h1, ← ht]
    simp only [pow_succ]
    have hi := mul_inv_cancel₀ hu
    linear_combination u^n*hi + (u⁻¹)^n*hi

theorem exists_trace_root {K : Type*} [Field K] [IsAlgClosed K] (h2 : (2:K) ≠ 0)
    (t : ℤ) : ∃ u : K, u ≠ 0 ∧ u+u⁻¹=t := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((t:K)^2-4) (by decide : 0 < 2)
  let u := ((t:K)+z)/2
  have he : u^2-(t:K)*u+1 = 0 := by
    dsimp [u]
    field_simp
    linear_combination hz
  have hu : u ≠ 0 := by intro h; simp [h] at he
  refine ⟨u, hu, ?_⟩
  apply mul_right_cancel₀ hu
  rw [add_mul, inv_mul_cancel₀ hu]
  linear_combination he

private theorem order_from_zero {K : Type*} [Field K] (h2 : (2:K) ≠ 0)
    (v : K) (hv : v ≠ 0) (a : ℕ) (hz : v^(2^a) + (v^(2^a))⁻¹ = 0) :
    orderOf v = 2^(a+2) := by
  let z := v^(2^a)
  have zne : z ≠ 0 := pow_ne_zero _ hv
  have hsq : z^2 = -1 := by
    have hmul := congrArg (fun x : K ↦ z*x) hz
    change z * (z + z⁻¹) = z * 0 at hmul
    rw [mul_add, mul_inv_cancel₀ zne, mul_zero] at hmul
    linear_combination hmul
  have hminus : v^(2^(a+1)) = -1 := by rw [pow_succ 2, pow_mul]; exact hsq
  apply orderOf_eq_prime_pow (p := 2) (n := a+1)
  · rw [hminus]
    intro h
    apply h2
    linear_combination -h
  · rw [pow_succ 2 (a+1), pow_mul, hminus]; norm_num

/-- A Lucas trace divisible by N excludes every small prime factor of N. -/
theorem lucas_certificate (N h a : ℕ) (t : ℤ)
    (hn : 1 < N) (hodd : Odd N) (hsize : N < (2^(a+2)-1)^2)
    (htrace : (N:ℤ) ∣ ((Polynomial.Chebyshev.C ℤ ((h*2^a : ℕ) : ℤ)).eval t)) : N.Prime := by
  by_contra hcomposite
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  let _ : Fact p.Prime := ⟨hp⟩
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hp2 : p ≠ 2 := by
    intro he
    rw [he] at hpN
    exact hodd.not_two_dvd_nat hpN
  let K := AlgebraicClosure (ZMod p)
  have htwo : (2:K) ≠ 0 := by
    have h := (CharP.cast_eq_zero_iff K p 2).not
    have hnd : ¬ p ∣ 2 := by
      intro d
      have := Nat.le_of_dvd (by decide : 0 < 2) d
      have := hp.two_le
      omega
    simpa using h.mpr hnd
  obtain ⟨u, hu, ht⟩ := exists_trace_root htwo t
  have hzero : (((Polynomial.Chebyshev.C ℤ ((h*2^a : ℕ) : ℤ)).eval t : ℤ) : K) = 0 := by
    have hd : (p:ℤ) ∣ ((Polynomial.Chebyshev.C ℤ ((h*2^a : ℕ) : ℤ)).eval t) := (show (p:ℤ) ∣ N by exact_mod_cast hpN).trans htrace
    obtain ⟨c, hc⟩ := hd
    rw [hc, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero K p, zero_mul]
  have hterms := (trace_roots t u hu ht (h*2^a)).symm.trans hzero
  have horder := order_from_zero htwo (u^h) (pow_ne_zero _ hu) a (by
    simpa only [← pow_mul, ← inv_pow] using hterms)
  have pbound : 2^(a+2) ≤ p+1 := by
    rcases root_power p u hu t ht with h1 | h1
    · have hpw : (u^h)^(p-1) = 1 := by rw [pow_right_comm, h1, one_pow]
      have hd := orderOf_dvd_of_pow_eq_one hpw
      rw [horder] at hd
      have := Nat.le_of_dvd (by have := hp.two_le; omega : 0 < p-1) hd
      omega
    · have hpw : (u^h)^(p+1) = 1 := by rw [pow_right_comm, h1, one_pow]
      have hd := orderOf_dvd_of_pow_eq_one hpw
      rw [horder] at hd
      exact Nat.le_of_dvd (by omega) hd
  have hlow : 2^(a+2)-1 ≤ p := by omega
  have := Nat.pow_le_pow_left hlow 2
  have := Nat.minFac_sq_le_self (by omega : 0 < N) hcomposite
  dsimp [p] at *
  omega

theorem certificate_sound : H1 := lucas_certificate

theorem prime_has_trace (N d : ℕ) (hp : N.Prime) (shape : N+1=4*d) :
    ∃ t : ℕ, t < N ∧ (N : ℤ) ∣ ((Polynomial.Chebyshev.C ℤ ((d : ℕ) : ℤ)).eval t) := by
  let _ : Fact N.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod N)
  have hd : 0 < d := by omega
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by omega : 0 < 2*d)
  have nz : u ≠ 0 := by
    rintro rfl
    simp [zero_pow (by omega : 2*d ≠ 0)] at hu
  have one : u^(N+1)=1 := by rw [shape, show 4*d=(2*d)*2 by omega, pow_mul, hu]; norm_num
  have frob : u^N=u⁻¹ := by
    apply mul_right_cancel₀ nz
    simpa only [← pow_succ, inv_mul_cancel₀ nz] using one
  have fixed : (u+u⁻¹)^N=u+u⁻¹ := by rw [add_pow_char, inv_pow, frob, inv_inv, add_comm]
  have mem := (Subfield.mem_bot_iff_pow_eq_self K N).2 fixed
  let f := ZMod.castHom (R := K) (m := N) dvd_rfl
  change u+u⁻¹ ∈ (⊥ : Subfield K) at mem
  rw [← ZMod.fieldRange_castHom_eq_bot N] at mem
  obtain ⟨v,hv⟩ := RingHom.mem_fieldRange.mp mem
  have tr : u+u⁻¹=((v.val : ℤ) : K) := by
    change f v = _ at hv
    rw [← ZMod.natCast_zmod_val v, map_natCast] at hv
    simpa using hv.symm
  have z : u^d + (u⁻¹)^d = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero d nz)
    rw [add_mul, ← pow_add, ← mul_pow, inv_mul_cancel₀ nz, one_pow, zero_mul,
      show d+d=2*d by omega, hu]; ring
  refine ⟨v.val, ZMod.val_lt _, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  apply f.injective
  rw [map_intCast, map_zero, trace_roots (v.val : ℤ) u nz tr]
  exact z

/-- A prime witness for Sun's condition supplies a bounded trace parameter. -/
theorem coverage_of_sun (sun : type_of% @OMA.S_oeis_a236374.main) : H2 := by
  intro n hn
  obtain ⟨k, hk, hkn, hd, hp⟩ := sun n hn
  let m := (4*k.totient + (n-k).totient)/8
  have heq : 4*k.totient + (n-k).totient = 8*m := (Nat.mul_div_cancel' hd).symm
  change (2^(m-1)*m.totient-1).Prime at hp
  have hm : 3 ≤ m := by
    by_contra! h
    interval_cases m <;> norm_num at hp
  have shape : 2^(m-1)*m.totient-1+1 = 4*(m.totient * 2^(m-3)) := by
    have pos := Nat.mul_pos (pow_pos (by decide : 0 < 2) (m-1))
      (Nat.totient_pos.mpr (by omega : 0 < m))
    rw [Nat.sub_add_cancel pos, show m-1=2+(m-3) by omega, pow_add]
    ring
  obtain ⟨t, ht, hzero⟩ := prime_has_trace _ _ hp shape
  exact ⟨k, m, t, hk, hkn, hm, heq, ht, hzero⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236374.main := by
  intro sound cover n hn
  obtain ⟨k, m, t, hk, hkn, hm, heq, _, htrace⟩ := cover n hn
  let b := 2^(m-1)
  let N := b*m.totient-1
  have fact : b = 4*2^(m-3) := by
    dsimp [b]
    rw [show m-1=2+(m-3) by omega, pow_add]
    norm_num
  have hphi := Nat.totient_pos.mpr (by omega : 0 < m)
  have bpos : 0 < b := by dsimp [b]; positivity
  have shape : N+1 = 4*(m.totient*2^(m-3)) := by
    dsimp [N]
    rw [Nat.sub_add_cancel (Nat.mul_pos bpos hphi), fact]
    ring
  have power : b=2^(m-3+2) := by dsimp [b]; congr 1; omega
  have oddN : Odd N := by rw [Nat.odd_iff]; omega
  have above : 1 < N := by
    have := Nat.mul_pos hphi (pow_pos (by decide : 0 < 2) (m-3))
    omega
  have size : N < (2^(m-3+2)-1)^2 := by
    rw [← power]
    by_cases small : m=3
    · subst m; decide
    · have growing (k : ℕ) : k+6 ≤ 2^(k+3) := by
        induction k with
        | zero => decide
        | succ k ih => rw [show k+1+3=k+3+1 by omega, pow_succ]; omega
      have lim : m+2 ≤ b := by
        have h := growing (m-4)
        rw [show m-4+3=m-1 by omega] at h
        dsimp [b]; omega
      have bound := Nat.totient_le m
      have he : N+1 = b*m.totient := Nat.sub_add_cancel (Nat.mul_pos bpos hphi)
      have pred : b-1+1=b := by omega
      nlinarith [Nat.mul_le_mul_left b (show m.totient+2 ≤ b by omega)]
  have hp := sound N m.totient (m-3) t above oddN size htrace
  refine ⟨k, hk, hkn, ?_⟩
  unfold OMA.S_oeis_a236374.Good
  rw [heq]
  simpa [N, b] using hp

end OMA.R_oeis_a236374_R2
