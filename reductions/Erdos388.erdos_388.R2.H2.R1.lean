import OMAReductions.R_Erdos388_erdos_388_R2

/-!
# A smaller search interval and prime-divisor restriction

Credit: @pRizz

An exact collision has lower start below d times the ceiling of l/(k−l),
and the upper product can use only primes up to the largest lower factor. The remaining
crossing problems distinguish adjacent lengths from larger length gaps.
-/

namespace OMA.R_Erdos388_erdos_388_R2_H2_R1

open Finset OMA.R_Erdos388_erdos_388_R2

/-- The upper-to-lower prefix product ratio is at most t+1 when m≥ld. -/
theorem ratio_prefix {m d l : ℕ} (hm : l*d ≤ m) (t : ℕ) (ht : t ≤ l) :
    (m+d+1).ascFactorial t ≤ (t+1) * (m+1).ascFactorial t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have htd : (t+1)*d ≤ m :=
      (Nat.mul_le_mul_right d (by omega : t+1 ≤ l)).trans hm
    have hc : (t+1)*(m+d+(t+1)) ≤ (t+2)*(m+(t+1)) := by nlinarith
    rw [block_step, block_step]
    calc
      _ ≤ ((t+1)*(m+1).ascFactorial t) * (m+d+(t+1)) :=
        Nat.mul_le_mul_right _ (ih (by omega))
      _ = (m+1).ascFactorial t * ((t+1)*(m+d+(t+1))) := by ring
      _ ≤ (m+1).ascFactorial t * ((t+2)*(m+(t+1))) :=
        Nat.mul_le_mul_left _ hc
      _ = _ := by ring

/-- Split the matched prefix into chunks of length at most c. -/
theorem ratio_chunks {c d : ℕ} (r : ℕ) {m l : ℕ} (hm : c*d ≤ m) (hl : l ≤ r*c) :
    (m+d+1).ascFactorial l ≤ (c+1)^r * (m+1).ascFactorial l := by
  induction r generalizing m l with
  | zero =>
    have : l = 0 := by omega
    subst l
    simp
  | succ r ih =>
    by_cases h : l ≤ c
    · have first := ratio_prefix hm l h
      have hb : l+1 ≤ (c+1)^(r+1) :=
        (Nat.add_le_add_right h 1).trans (by
          simpa using Nat.pow_le_pow_right (n := c+1) (by omega) (by omega : 1 ≤ r+1))
      exact first.trans (Nat.mul_le_mul_right _ hb)
    · have hcl : c ≤ l := by omega
      have hlen : l-c ≤ r*c := by rw [Nat.succ_mul] at hl; omega
      have hprefix := ratio_prefix hm c le_rfl
      have htail := ih (m := m+c) (l := l-c) (by omega) hlen
      rw [show m+c+d+1 = (m+d+1)+c by omega,
        show m+c+1 = (m+1)+c by omega] at htail
      have hup : (m+d+1).ascFactorial c * (m+d+1+c).ascFactorial (l-c) =
          (m+d+1).ascFactorial l := by
        rw [Nat.ascFactorial_mul_ascFactorial, Nat.add_sub_of_le hcl]
      have hlo : (m+1).ascFactorial c * (m+1+c).ascFactorial (l-c) =
          (m+1).ascFactorial l := by
        rw [Nat.ascFactorial_mul_ascFactorial, Nat.add_sub_of_le hcl]
      calc
        _ = _ := hup.symm
        _ ≤ ((c+1)*(m+1).ascFactorial c) *
              ((c+1)^r*(m+1+c).ascFactorial (l-c)) := Nat.mul_le_mul hprefix htail
        _ = (c+1)^(r+1)*((m+1).ascFactorial c * (m+1+c).ascFactorial (l-c)) := by
          rw [pow_succ]
          ring
        _ = _ := by rw [hlo]

/-- For length difference k−l the lower start need only be searched below
d times the ceiling of l/(k−l). -/
theorem strict_after_chunk_cutoff {m d k l : ℕ} (hl : 0 < l) (hlk : l < k)
    (hd : 0 < d) (hm : ((l-1)/(k-l)+1)*d ≤ m) :
    (m+d+1).ascFactorial l < (m+1).ascFactorial k := by
  let r := k-l
  let c := (l-1)/r+1
  have hr : 0 < r := by dsimp [r]; omega
  have hlen : l ≤ r*c := by
    have h := Nat.lt_mul_div_succ (l-1) hr
    change l-1 < r*c at h
    omega
  have hcLe : c ≤ m := (Nat.le_mul_of_pos_right _ hd).trans hm
  have hU := ratio_chunks r hm hlen
  have hbase : c+1 < m+l+1 := by omega
  have hpow : (c+1)^r < (m+l+1)^r := Nat.pow_lt_pow_left hbase hr.ne'
  have htail : (m+l+1)^r ≤ (m+l+1).ascFactorial r := Nat.pow_succ_le_ascFactorial _ _
  have hpos : 0 < (m+1).ascFactorial l := Nat.ascFactorial_pos m l
  calc
    _ ≤ (c+1)^r * (m+1).ascFactorial l := hU
    _ < (m+l+1).ascFactorial r * (m+1).ascFactorial l :=
      Nat.mul_lt_mul_of_pos_right (hpow.trans_le htail) hpos
    _ = _ := by
      rw [Nat.mul_comm, show m+l+1 = m+1+l by omega, Nat.ascFactorial_mul_ascFactorial]
      congr 1
      dsimp [r]
      omega

/-- Every upper-block prime divisor must occur in a lower-block factor. -/
theorem prime_divisor_bound {m d k l p : ℕ}
    (he : (m+1).ascFactorial k = (m+d+1).ascFactorial l)
    (hp : p.Prime) (hdvd : p ∣ (m+d+1).ascFactorial l) : p ≤ m+k := by
  rw [← he, ← interval_formula] at hdvd
  obtain ⟨j,hj,hpd⟩ := (hp.prime.dvd_finsetProd_iff (m+·)).mp hdvd
  have hj' := mem_Icc.mp hj
  exact (Nat.le_of_dvd (by omega) hpd).trans (by omega)

/-- Adjacent lengths, with only small prime divisors on the upper side. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ d l : ℕ, D < d → 3 < l → l+1 ≤ d →
    let b := Nat.findGreatest
      (fun x => (x+1).ascFactorial (l+1) ≤ (x+d+1).ascFactorial l) (l*d)
    (∀ p : ℕ, p.Prime → p ∣ (b+d+1).ascFactorial l → p ≤ b+l+1) →
    (b+1).ascFactorial (l+1) ≠ (b+d+1).ascFactorial l

/-- Length gaps of at least two, with the same prime-divisor restriction. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ d k l : ℕ, D < d → 3 < l → l+2 ≤ k → k ≤ d →
    let b := Nat.findGreatest
      (fun x => (x+1).ascFactorial k ≤ (x+d+1).ascFactorial l) (((l-1)/(k-l)+1)*d)
    (∀ p : ℕ, p.Prime → p ∣ (b+d+1).ascFactorial l → p ≤ b+k) →
    (b+1).ascFactorial k ≠ (b+d+1).ascFactorial l

theorem main : H1 → H2 → OMA.R_Erdos388_erdos_388_R2.H2 := by
  rintro ⟨D₁,h₁⟩ ⟨D₂,h₂⟩
  refine ⟨max D₁ D₂,?_⟩
  intro d k l hD hl hlk hkd
  let b := Nat.findGreatest
    (fun x => (x+1).ascFactorial k ≤ (x+d+1).ascFactorial l) (2*l*d)
  change (b+1).ascFactorial k ≠ (b+d+1).ascFactorial l
  intro he
  have hb : b < ((l-1)/(k-l)+1)*d := by
    by_contra! h
    exact (strict_after_chunk_cutoff (by omega) hlk (by omega) h).ne he.symm
  have hcross : Nat.findGreatest
      (fun x => (x+1).ascFactorial k ≤ (x+d+1).ascFactorial l) (((l-1)/(k-l)+1)*d) = b := by
    refine Nat.findGreatest_eq_iff.mpr ⟨hb.le,fun _ => he.le,?_⟩
    intro x hbx _
    exact not_le.mpr (grows_after hlk hbx he.ge)
  have hSmooth (p : ℕ) (hp : p.Prime) (hd : p ∣ (b+d+1).ascFactorial l) :
      p ≤ b+k := prime_divisor_bound he hp hd
  by_cases hadj : k = l+1
  · subst k
    have hc : ((l-1)/(l+1-l)+1)*d = l*d := by
      rw [show l+1-l = 1 by omega, Nat.div_one, Nat.sub_add_cancel (by omega)]
    rw [hc] at hcross
    have h := h₁ d l ((le_max_left _ _).trans_lt hD) hl hkd
    dsimp only at h
    rw [hcross] at h
    exact h (fun p hp hd => by simpa only [Nat.add_assoc] using hSmooth p hp hd) he
  · have h := h₂ d k l ((le_max_right _ _).trans_lt hD) hl (by omega) hkd
    dsimp only at h
    rw [hcross] at h
    exact h hSmooth he

end OMA.R_Erdos388_erdos_388_R2_H2_R1
