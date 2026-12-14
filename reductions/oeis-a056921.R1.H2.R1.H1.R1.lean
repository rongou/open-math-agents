import OMAReductions.R_oeis_a056921_R1_H2_R1

/-! Oliveri's composite multiples-of-five step reduces to prime residues, prime-square
residues, and uniqueness of a companion-zero prime. The factor 5 may be discarded by
the antiperiod. A number equal to 1 modulo 4 has either a prime factor equal to 1 modulo
4 or two prime factors equal to 3 modulo 4, counted with multiplicity. -/
-- Credit: @Falcury
-- uses note #997447 · @ABlyh-LEO identified the companion-prime uniqueness obstruction.
-- Uses the antiperiodicity of @mrsirrisrm and the small-divisor reduction by Hafidh Soekma Ardiansyah.

namespace OMA.R_oeis_a056921_R1_H2_R1_H1_R1

open OMA.S_oeis_a056921
open OMA.R_oeis_a056921_R1_H2_R1 (shift cast_zero)

/-- Prime indices that can lift to composite exceptions after multiplication by five. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 999 < p → p % 4 = 1 → ¬ p ∣ a (p - 1)

/-- The repeated-factor case for primes congruent to three modulo four. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 999 < p → p % 4 = 3 → ¬ p^2 ∣ a (p^2 - 1)

/-- At most one eligible prime can have a zero at its companion index. -/
def H3 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → 999 < p → 999 < q →
  p % 4 = 3 → q % 4 = 3 → p ∣ a (3*p - 1) → q ∣ a (3*q - 1) → p = q

lemma residue (d t c : ℕ) (odd : Odd d) (hc : 0 < c) (ht : t % 4 = c) :
    d ∣ a (d*t-1) ↔ d ∣ a (c*d-1) := by
  have dt : d*t = 4*d*(t/4) + c*d := by
    calc
      d*t = d*(4*(t/4)+c) := by congr 1; omega
      _ = _ := by ring
  have pos : 0 < c*d := Nat.mul_pos hc (by obtain ⟨j,hj⟩ := odd; omega)
  have idx : d*t-1 = (c*d-1)+4*d*(t/4) := by omega
  rw [idx, ← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  constructor
  · exact cast_zero d (t/4) (c*d-1) odd
  · intro h
    rw [shift d (t/4) (c*d-1) odd, h, mul_zero]

lemma five_filter (m : ℕ) (hm : Odd m) : 5 ∣ a (5*m-1) ↔ m % 4 = 1 := by
  have om := Nat.odd_iff.mp hm
  rcases (show m % 4 = 1 ∨ m % 4 = 3 by omega) with h | h
  · simp [h, residue 5 m 1 (by decide) (by decide) h]
    decide
  · rw [residue 5 m 3 (by decide) (by decide) h, h]
    decide

/-- Exact lifting rule for coprime odd cofactors. -/
lemma lift_by_five (m : ℕ) (hm : Odd m) (cop : Nat.Coprime 5 m) :
    5*m ∣ a (5*m-1) ↔ m % 4 = 1 ∧ m ∣ a (m-1) := by
  have keep : m ∣ a (5*m-1) ↔ m ∣ a (m-1) := by
    simpa [Nat.mul_comm] using residue m 5 1 hm (by decide) (by decide)
  constructor
  · intro h
    exact ⟨(five_filter m hm).mp ((dvd_mul_right 5 m).trans h),
      keep.mp ((dvd_mul_left m 5).trans h)⟩
  · rintro ⟨r,h⟩
    exact cop.mul_dvd_of_dvd_of_dvd ((five_filter m hm).mpr r) (keep.mpr h)

lemma product_mod_four (u v : ℕ) :
    (u*v) % 4 = (u%4 * (v%4))%4 := Nat.mul_mod u v 4

lemma factors_one {u v : ℕ} (h : (u*v)%4=1) :
    (u%4=1 ∧ v%4=1) ∨ (u%4=3 ∧ v%4=3) := by
  have table : ∀ a b : Fin 4, (a.val*b.val)%4=1 →
      (a.val=1 ∧ b.val=1) ∨ (a.val=3 ∧ b.val=3) := by decide
  exact table ⟨u%4,Nat.mod_lt _ (by decide)⟩ ⟨v%4,Nat.mod_lt _ (by decide)⟩
    ((product_mod_four u v).symm.trans h)

lemma factors_three {u v : ℕ} (h : (u*v)%4=3) : u%4=3 ∨ v%4=3 := by
  have table : ∀ a b : Fin 4, (a.val*b.val)%4=3 → a.val=3 ∨ b.val=3 := by decide
  exact table ⟨u%4,Nat.mod_lt _ (by decide)⟩ ⟨v%4,Nat.mod_lt _ (by decide)⟩
    ((product_mod_four u v).symm.trans h)

lemma divisor_residue {n d : ℕ} (hn : n % 4 = 1) (hd : d ∣ n)
    (bad : n ∣ a (n-1)) : d ∣ a ((d%4)*d-1) := by
  obtain ⟨t,rfl⟩ := hd
  have pair := factors_one hn
  have dd : d ∣ a (d*t-1) := (dvd_mul_right d t).trans bad
  rcases pair with ⟨hr,ht⟩ | ⟨hr,ht⟩
  · rw [hr]
    exact (residue d t 1 (Nat.odd_iff.mpr (by omega)) (by decide) ht).mp dd
  · rw [hr]
    exact (residue d t 3 (Nat.odd_iff.mpr (by omega)) (by decide) ht).mp dd

lemma prime_three_factor (m : ℕ) (h : m%4=3) : ∃ q, q.Prime ∧ q%4=3 ∧ q ∣ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    obtain ⟨s,hs⟩ := hpm
    by_cases three : p%4=3
    · exact ⟨p,hp,three,⟨s,hs⟩⟩
    have s3 := (factors_three (hs ▸ h)).resolve_left three
    have lt : s < m := by
      have positive : 0 < s := by omega
      rw [hs]
      simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt positive
    obtain ⟨q,hq,hq3,hd⟩ := ih s lt s3
    exact ⟨q,hq,hq3,hd.trans (hs ▸ dvd_mul_left s p)⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a056921_R1_H2_R1.H1 := by
  intro single square unique n odd hn composite h5 rough bad
  obtain ⟨m,rfl⟩ := h5
  have hm : Odd m := by
    apply Nat.odd_iff.mpr
    have := Nat.odd_iff.mp odd
    omega
  have hm1 : m ≠ 1 := by rintro rfl; exact composite (by decide)
  have cop : Nat.Coprime 5 m := by
    apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr
    intro dv
    exact rough 25 (by decide) (by decide) (by decide) (by decide) (Nat.mul_dvd_mul_left 5 dv)
  obtain ⟨classM,badM⟩ := (lift_by_five m hm cop).mp bad
  have large (p : ℕ) (prime : p.Prime) (divides : p ∣ m) : 999 < p := by
    by_contra! small
    have p5 : p ≠ 5 := by rintro rfl; exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mp cop divides
    have p2 : p ≠ 2 := by rintro rfl; exact hm.not_two_dvd_nat divides
    have po := prime.odd_of_ne_two p2
    exact rough p po (by have := prime.two_le; omega) small p5 (divides.trans (dvd_mul_left m 5))
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hm1
  have bigP := large p hp hd
  have rootP := divisor_residue classM hd badM
  have pOdd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  rcases (show p%4=1 ∨ p%4=3 by omega) with p1 | p3
  · apply single p hp bigP p1
    simpa [p1] using rootP
  · obtain ⟨s,hs⟩ := hd
    have s3 : s%4=3 := by
      rcases factors_one (hs ▸ classM) with h | h <;> omega
    obtain ⟨q,hq,q3,hqs⟩ := prime_three_factor s s3
    have hqm : q ∣ m := hqs.trans (hs ▸ dvd_mul_left s p)
    have rootQ := divisor_residue classM hqm badM
    have eq := unique p q hp hq bigP (large q hq hqm) p3 q3
      (by simpa [p3] using rootP) (by simpa [q3] using rootQ)
    subst q
    have sq : p^2 ∣ m := by rw [hs,pow_two]; exact Nat.mul_dvd_mul_left p hqs
    have modsq : p^2 % 4 = 1 := by rw [pow_two,product_mod_four,p3]
    apply square p hp bigP p3
    simpa [modsq] using divisor_residue classM sq badM

end OMA.R_oeis_a056921_R1_H2_R1_H1_R1
