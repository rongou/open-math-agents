import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2
import Mathlib

/-! The fixed prefix 1155 times the first tail prime is an abundant proper divisor. -/

private theorem small_prime_prefix {p : ℕ} (hp : p.Prime) (lo : 13≤p) (hi : p<389) :
    ¬(1155*p).Deficient := by
  have upper : p≤383 := by
    by_contra! large
    have cases : p=384 ∨ p=385 ∨ p=386 ∨ p=387 ∨ p=388 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl <;> norm_num at hp
  have cop (q : ℕ) (hq : q.Prime) (lt : q<13) : q.Coprime p :=
    (Nat.coprime_primes hq hp).mpr (by omega)
  have hcop : Nat.Coprime (3*5*7*11) p :=
    ((cop 3 (by decide) (by decide)).mul_left (cop 5 (by decide) (by decide))).mul_left
      (cop 7 (by decide) (by decide)) |>.mul_left (cop 11 (by decide) (by decide))
  have sum := hcop.sum_divisors_mul
  have fixed : (∑ d ∈ (1155:ℕ).divisors, d)=2304 := by decide +kernel
  have prime : (∑ d ∈ p.divisors, d)=p+1 := by
    rw [Nat.Prime.divisors hp]
    simp [Ne.symm hp.ne_one, Nat.add_comm]
  change (∑ d ∈ (1155*p).divisors, d) = (∑ d ∈ (1155:ℕ).divisors, d) * _ at sum
  rw [fixed, prime, Nat.sum_divisors_eq_sum_properDivisors_add_self] at sum
  unfold Nat.Deficient
  omega

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2.H1 := by
  rintro xs ys upper ⟨slots,seq,len⟩ _ _ _ _ proper
  have xl : xs.length = 4 := slots.length_eq.symm
  obtain ⟨⟨p0,e0⟩,⟨p1,e1⟩,⟨p2,e2⟩,⟨p3,e3⟩,rfl⟩ := List.length_eq_four.mp xl
  obtain ⟨⟨p,a⟩,⟨q,b⟩,⟨r,c⟩,⟨s,d⟩,rfl⟩ := List.length_eq_four.mp len
  simp only [List.forall₂_cons, true_implies] at slots
  rcases slots with ⟨⟨_,rfl,_,rfl⟩,⟨_,rfl,_,rfl⟩,⟨_,rfl,_,rfl⟩,⟨_,rfl,_,rfl⟩,_⟩
  have top : p<389 := by simpa using upper
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ True at seq
  rcases seq with ⟨lo,_,hp,_,pa,_,_,hq,_,pb,_,_,hr,_,_,_,_,hs,_,_,_⟩
  apply small_prime_prefix hp lo top
  apply proper (1155*p)
  apply Nat.mem_properDivisors.mpr
  change (1155*p ∣ 3^1*(5^1*(7^1*(11^1*(p^a*(q^b*(r^c*(s^d*1)))))))) ∧
    1155*p < 3^1*(5^1*(7^1*(11^1*(p^a*(q^b*(r^c*(s^d*1)))))))
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using pa.ne')
  have prod : 3^1*(5^1*(7^1*(11^1*(p^(i+1)*(q^b*(r^c*(s^d*1))))))) =
      1155*p * (q^b * (p^i*r^c*s^d)) := by rw [pow_succ]; ring
  rw [prod]
  refine ⟨dvd_mul_right _ _,lt_mul_of_one_lt_right (Nat.mul_pos (by decide : 0 < 1155) hp.pos) ?_⟩
  have qbig : 1<q^b := Nat.one_lt_pow pb.ne' hq.one_lt
  exact qbig.trans_le (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hr.pos _)) (pow_pos hs.pos _)))
