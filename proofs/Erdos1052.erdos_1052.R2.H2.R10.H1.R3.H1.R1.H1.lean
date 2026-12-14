import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H1_R1

/-! Prime factors of the quotient of two raised to an odd prime plus one by three. -/

private lemma seed_order {a p : ℕ} (ha : a.Prime) (lo : 5 ≤ a) (hp : p.Prime)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (hd : p ∣ 2^a+1) : 2*a ∣ p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at hz
  have he : (2 : ZMod p)^a = -1 := by linear_combination hz
  have hf : (4 : ZMod p)^a = 1 := by
    rw [show (4 : ZMod p) = 2*2 by norm_num, mul_pow, he]
    ring
  have ho := ha.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hf)
  have hn : (4 : ZMod p) ≠ 1 := by
    intro h
    have z : ((3 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination h
    have d := (ZMod.natCast_eq_zero_iff _ _).1 z
    exact h3 ((Nat.dvd_prime (by decide : Nat.Prime 3)).1 d |>.resolve_left hp.ne_one)
  have h4 : (4 : ZMod p) ≠ 0 := by
    intro z
    have d : p ∣ 4 := (ZMod.natCast_eq_zero_iff _ _).1 (by simpa using z)
    exact h2 ((Nat.dvd_prime Nat.prime_two).1 (hp.dvd_of_dvd_pow (show p ∣ 2^2 from d)) |>.resolve_left hp.ne_one)
  have da := ZMod.orderOf_dvd_card_sub_one h4
  rw [ho.resolve_left (fun h => hn (orderOf_eq_one_iff.mp h))] at da
  have ca : Nat.Coprime 2 a := (Nat.coprime_primes Nat.prime_two ha).2 (by omega)
  exact ca.mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp (hp.even_sub_one h2)) da

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H1_R1.H1 := by
  intro a P odd ha lo primes hd
  have na : ¬3 ∣ a := fun d => by
    have := ha.eq_one_or_self_of_dvd 3 d
    omega
  obtain ⟨k,hk⟩ := odd
  have rems : a%6 = 1 ∨ a%6 = 5 := by omega
  have period : 2^a ≡ 2^(a%6) [MOD 9] := by
    conv_lhs => rw [← Nat.div_add_mod a 6, pow_add, pow_mul]
    simpa using ((show 2^6 ≡ 1 [MOD 9] by decide).pow (a/6)).mul_right (2^(a%6))
  change 2^a % 9 = _ at period
  have residues : 2^a % 9 = 2 ∨ 2^a % 9 = 5 := by
    rcases rems with h | h <;> rw [h] at period <;> norm_num at period <;> omega
  let n := (2^a+1)/3
  have en : 2^a+1 = 3*n := by dsimp [n]; omega
  have n3 : ¬3 ∣ n := by omega
  have n139 : ¬139 ∣ n := by
    intro d
    have e : 139 ∣ 2^a+1 := en ▸ dvd_mul_of_dvd_right d 3
    have o := seed_order ha lo (by decide : Nat.Prime 139) (by decide) (by decide) e
    have da : a ∣ 138 := dvd_trans (dvd_mul_left a 2) o
    have fac : a ∣ 2*3*23 := da
    rcases ha.dvd_mul.mp fac with h | h
    · rcases ha.dvd_mul.mp h with h | h <;> have := Nat.le_of_dvd (by decide) h <;> omega
    · have eq := (Nat.dvd_prime (by decide : Nat.Prime 23)).1 h
      have : a = 23 := eq.resolve_left ha.ne_one
      rw [this] at e
      norm_num at e
  have cop : n.Coprime 1565001 := by
    change n.Coprime (3^4*139^2)
    exact ((Nat.prime_three.coprime_iff_not_dvd.mpr n3).symm.pow_right _).mul_right
      (((show Nat.Prime 139 by decide).coprime_iff_not_dvd.mpr n139).symm.pow_right _)
  have dn := cop.dvd_of_dvd_mul_left (dvd_trans (en ▸ dvd_mul_left n 3) hd)
  have sf : Squarefree (∏ p ∈ P,p) :=
    Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq ne =>
      Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (primes p hp) (primes q hq)).2 ne))
      fun p hp => (primes p hp).squarefree
  have sub := Nat.primeFactors_mono dn sf.ne_zero
  rw [Nat.primeFactors_prod primes] at sub
  refine ⟨n.primeFactors,sub,?_,?_⟩
  · rwa [Nat.prod_primeFactors_of_squarefree (sf.squarefree_of_dvd dn)]
  · intro p m
    obtain ⟨hp,d,_⟩ := Nat.mem_primeFactors.mp m
    have e : p ∣ 2^a+1 := en ▸ dvd_mul_of_dvd_right d 3
    apply seed_order ha lo hp _ (fun h => n3 (h ▸ d)) e
    intro h
    subst p
    have evenPow : 2 ∣ 2^a := dvd_pow_self _ (by omega)
    omega
