import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3_H2_R1_H1_R1
import Mathlib.NumberTheory.LucasPrimality

/-! Two distinct simple prime components force a second copy of the same odd prime.
The shift and two-component product lemmas are from jannces in reduction 75606.
The binary Lucas certificate verifier is from futurum-dev x2 block 10. -/

namespace X2PrimeChains

lemma square_trace (a m : ℕ) (xs : List Bool) (u v : ℕ)
    (init : (a:ZMod m)^u=(v:ZMod m)) :
    let z := xs.foldl (fun (z : ℕ×ℕ) b =>
      (z.1*2+b.toNat, (z.2*z.2*(if b then a else 1))%m)) (u,v)
    (a:ZMod m)^z.1=(z.2:ZMod m) := by
  induction xs generalizing u v with
  | nil => exact init
  | cons b xs ih =>
    apply ih
    cases b <;> simp [pow_add,pow_mul,pow_two,init]

lemma eval_power {a m e v : ℕ}
    (cert : e.bits.reverse.foldl (fun (z : ℕ×ℕ) b =>
      (z.1*2+b.toNat, (z.2*z.2*(if b then a else 1))%m)) (0,1) = (e,v)) :
    (a:ZMod m)^e=(v:ZMod m) := by
  have h := square_trace a m e.bits.reverse 0 1 (by simp)
  simpa only [cert] using h


lemma prime_certificate (n a : ℕ) (L : List (ℕ×ℕ×ℕ))
    (prod : (L.map (fun c => c.1^c.2.1)).prod=n-1)
    (ps : ∀ c∈L,c.1.Prime) :
    let run := fun e : ℕ => e.bits.reverse.foldl (fun (z : ℕ×ℕ) b =>
      (z.1*2+b.toNat,(z.2*z.2*(if b then a else 1))%n)) (0,1)
    run (n-1)=(n-1,1) → (∀ c∈L, run ((n-1)/c.1)=((n-1)/c.1,c.2.2) ∧
      c.2.2%n≠1%n) → n.Prime := by
  dsimp only
  intro full every
  apply lucas_primality n (a:ZMod n) (by simpa only [Nat.cast_one] using eval_power full)
  intro q hq hd
  rw [←prod] at hd
  obtain ⟨y,hy,hdy⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨c,hc,he⟩ := List.mem_map.mp hy
  subst y
  have eq := (Nat.prime_dvd_prime_iff_eq hq (ps c hc)).mp (hq.dvd_of_dvd_pow hdy)
  subst q
  obtain ⟨trace,diff⟩ := every c hc
  rw [eval_power trace]
  intro eq
  apply diff
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using eq)
lemma cert_11 : Nat.Prime 11 := by norm_num
lemma cert_2 : Nat.Prime 2 := by norm_num
lemma cert_37 : Nat.Prime 37 := by norm_num
lemma cert_59 : Nat.Prime 59 := by norm_num
lemma cert_773 : Nat.Prime 773 := by norm_num
lemma cert_729713 : Nat.Prime 729713 := by norm_num
lemma cert_3 : Nat.Prime 3 := by norm_num
lemma cert_5 : Nat.Prime 5 := by norm_num
lemma cert_7 : Nat.Prime 7 := by norm_num
lemma cert_61 : Nat.Prime 61 := by norm_num
lemma cert_227 : Nat.Prime 227 := by norm_num
lemma cert_193859 : Nat.Prime 193859 := by norm_num
set_option maxRecDepth 16000 in
lemma cert_2512412641 : Nat.Prime 2512412641 := by
  apply prime_certificate 2512412641 13 [(2,5,2512412640),(3,4,1064243141),(5,1,2215561977),(193859,1,734040309)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_193859
set_option maxRecDepth 16000 in
lemma cert_135667172247150443 : Nat.Prime 135667172247150443 := by
  apply prime_certificate 135667172247150443 2 [(2,1,135667172247150442),(37,1,21654613330893959),(729713,1,120587047099571396),(2512412641,1,97325080803092768)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_37
  · exact cert_729713
  · exact cert_2512412641
lemma cert_23 : Nat.Prime 23 := by norm_num
lemma cert_89 : Nat.Prime 89 := by norm_num
lemma cert_353 : Nat.Prime 353 := by norm_num
lemma cert_397 : Nat.Prime 397 := by norm_num
lemma cert_683 : Nat.Prime 683 := by norm_num
lemma cert_2113 : Nat.Prime 2113 := by norm_num
lemma cert_1913 : Nat.Prime 1913 := by norm_num
lemma cert_8707 : Nat.Prime 8707 := by norm_num
set_option maxRecDepth 16000 in
lemma cert_2931542417 : Nat.Prime 2931542417 := by
  apply prime_certificate 2931542417 3 [(2,4,2931542416),(11,1,1363424879),(1913,1,1273031522),(8707,1,1179572524)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_11
  · exact cert_1913
  · exact cert_8707
set_option maxRecDepth 16000 in
lemma cert_291280009243618888211558641 : Nat.Prime 291280009243618888211558641 := by
  apply prime_certificate 291280009243618888211558641 17 [(2,4,291280009243618888211558640),(3,1,196862240352772859638815643),(5,1,226422760817323650608589186),(23,1,1099511627776),(89,1,244541012352108629298555847),(353,1,122682591409445444172767863),(397,1,102296552950312578359460701),(683,1,203876141923365505088160050),(2113,1,106468545151370911547646210),(2931542417,1,205488228518351039590322151)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_23
  · exact cert_89
  · exact cert_353
  · exact cert_397
  · exact cert_683
  · exact cert_2113
  · exact cert_2931542417

end X2PrimeChains
open X2PrimeChains OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3_H2_R1_H1_R1.H1 := by
  intro n hn hiff ha hp
  have base := (A_sub ha (by decide) hp).trans (A_dvd hn ha)
  have d0 : 291280009243618888211558641 ∣ 2*n := (show 291280009243618888211558641 ∣ (2:ℕ)^(4*23)+1 by decide +kernel).trans base
  have d1 : 135667172247150443 ∣ 2*n := (show 135667172247150443 ∣ 291280009243618888211558641+1 by decide +kernel).trans (step hn hiff cert_291280009243618888211558641 (by decide) (by decide) d0)
  have d2 : 11 ∣ 2*n := (show 11 ∣ 291280009243618888211558641+1 by decide +kernel).trans (step hn hiff cert_291280009243618888211558641 (by decide) (by decide) d0)
  have both := pairstep hn hiff cert_135667172247150443 (by decide) (by decide) d1 cert_11 (by decide) (by decide) d2 (by decide)
  exact sqkill hiff (r := 3) (by decide) (by decide) (by decide) ((show 3^2 ∣ (135667172247150443+1)*(11+1) by decide +kernel).trans both)
