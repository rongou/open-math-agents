import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3_H1_R1_H1_R1

/-! The two remaining indices below 2558 are 1871 and 2557. Split
2^(2*q)+1 into its two Aurifeuillean factors and remove 5 from the
one it divides. Each remaining factor is 2 modulo 3 and avoids 2 and 5.
Their coprimality forces two different ordinary suppliers of 3.
This uses the factor splitting from the team's NovemberFiveIndex argument,
together with the original balance and supplier uniqueness. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5 mod_of_dvd_two_mod_four)

private def eligible (z : ℕ) : Prop := z % 3 = 2 ∧ z % 2 = 1 ∧ z % 5 ≠ 0

set_option maxRecDepth 8192 in
private theorem certificates (q : ℕ) (hq : q = 1871 ∨ q = 2557) :
    ∃ x y : ℕ, eligible x ∧ eligible y ∧ x.Coprime y ∧ x*y*5 = 2^(2*q)+1 := by
  rcases hq with rfl | rfl
  · refine ⟨2^1871 + 1 - 2^936, (2^1871 + 1 + 2^936)/5, ?_⟩
    unfold eligible
    decide
  · refine ⟨(2^2557 + 1 - 2^1279)/5, 2^2557 + 1 + 2^1279, ?_⟩
    unfold eligible
    decide

private theorem exclude {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (core : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5)
    (ha : padicValNat 2 n % 4 = 2) (hq : q=1871 ∨ q=2557)
    (divides : q ∣ padicValNat 2 n) : False := by
  let a := padicValNat 2 n
  have oddq : q%2=1 := by rcases hq with rfl | rfl <;> decide
  have rem := mod_of_dvd_two_mod_four divides oddq ha
  have decomp : a = (2*q)*(2*(a/(2*(2*q)))+1) := by
    calc
      a = a%(2*(2*q)) + (2*(2*q))*(a/(2*(2*q))) := (Nat.mod_add_div ..).symm
      _ = _ := by change a%(2*(2*q)) = 2*q at rem; rw [rem]; ring
  have seed : 2^(2*q)+1 ∣ 2^a+1 := by
    conv_rhs => rw [decomp, pow_mul]
    have odd : Odd (2*(a/(2*(2*q)))+1) := ⟨_, rfl⟩
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^(2*q)) 1
  obtain ⟨x,y,hx,hy,cop,prod⟩ := certificates q hq
  obtain ⟨pr,_,balance⟩ := setup hn core
  obtain ⟨_,root,owner,_⟩ := facts pr (hK5 _) balance
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({5} : Finset ℕ))
  have donor {z : ℕ} (hz : eligible z) (hd : z ∣ 2^a+1) :
      ∃ p ∈ P, p ∣ z ∧ 3 ∣ p+1 := by
    obtain ⟨p,hp,hpz,hp3⟩ := exists_prime_mod3 z hz.1
    have h2 : p ≠ 2 := by rintro rfl; have := hz.2.1; omega
    have h5 : p ≠ 5 := by rintro rfl; have := hz.2.2; omega
    exact ⟨p, root p hp h2 (by simpa using h5) (hpz.trans hd), hpz, by omega⟩
  have both : x*y ∣ 2^a+1 := (dvd_mul_right (x*y) 5).trans (prod ▸ seed)
  obtain ⟨p,pm,px,p3⟩ := donor hx ((dvd_mul_right x y).trans both)
  obtain ⟨r,rm,ry,r3⟩ := donor hy ((dvd_mul_left y x).trans both)
  have same := owner 3 (by decide) (by decide) (by decide) p pm r rm p3 r3
  exact (pr p pm).1.ne_one (Nat.eq_one_of_dvd_coprimes cop px (same ▸ ry))

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3_H1_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn core _ ha _ _ _ _ _ sieve witness
  obtain ⟨q,hq,lo,hi,hd⟩ := witness
  have mem : q ∈ ([1871,2557,2657,2659] : List ℕ) := by
    by_contra h
    exact sieve q hq lo (by omega) h hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  exact (exclude hn core ha (by omega : q=1871 ∨ q=2557) hd).elim
