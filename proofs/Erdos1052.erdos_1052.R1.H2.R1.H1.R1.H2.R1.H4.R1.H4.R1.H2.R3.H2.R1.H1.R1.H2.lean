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
lemma cert_2 : Nat.Prime 2 := by norm_num
lemma cert_3 : Nat.Prime 3 := by norm_num
lemma cert_7 : Nat.Prime 7 := by norm_num
lemma cert_3697 : Nat.Prime 3697 := by norm_num
lemma cert_4192399 : Nat.Prime 4192399 := by norm_num
lemma cert_167 : Nat.Prime 167 := by norm_num
lemma cert_443 : Nat.Prime 443 := by norm_num
lemma cert_11197 : Nat.Prime 11197 := by norm_num
lemma cert_42751 : Nat.Prime 42751 := by norm_num
set_option maxRecDepth 16000 in
lemma cert_212480658612043 : Nat.Prime 212480658612043 := by
  apply prime_certificate 212480658612043 5 [(2,1,212480658612042),(3,1,55114146269250),(167,1,119045787643629),(443,1,5546413964721),(11197,1,154413000536194),(42751,1,60564608744440)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_167
  · exact cert_443
  · exact cert_11197
  · exact cert_42751
lemma cert_5 : Nat.Prime 5 := by norm_num
lemma cert_13 : Nat.Prime 13 := by norm_num
lemma cert_19 : Nat.Prime 19 := by norm_num
lemma cert_37 : Nat.Prime 37 := by norm_num
lemma cert_73 : Nat.Prime 73 := by norm_num
lemma cert_97 : Nat.Prime 97 := by norm_num
lemma cert_109 : Nat.Prime 109 := by norm_num
lemma cert_241 : Nat.Prime 241 := by norm_num
lemma cert_257 : Nat.Prime 257 := by norm_num
lemma cert_433 : Nat.Prime 433 := by norm_num
lemma cert_577 : Nat.Prime 577 := by norm_num
lemma cert_673 : Nat.Prime 673 := by norm_num
lemma cert_38737 : Nat.Prime 38737 := by norm_num
lemma cert_1091 : Nat.Prime 1091 := by norm_num
lemma cert_28751 : Nat.Prime 28751 := by norm_num
set_option maxRecDepth 16000 in
lemma cert_487824887233 : Nat.Prime 487824887233 := by
  apply prime_certificate 487824887233 5 [(2,6,487824887232),(3,5,487808110017),(1091,1,416102338830),(28751,1,455985488374)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_1091
  · exact cert_28751
set_option maxRecDepth 16000 in
lemma cert_20988936657440586486151264256610222593863921 : Nat.Prime 20988936657440586486151264256610222593863921 := by
  apply prime_certificate 20988936657440586486151264256610222593863921 17 [(2,4,20988936657440586486151264256610222593863920),(3,3,7920938469487222010241041770462202339453515),(5,1,14891142251128800403435317645829282867637391),(7,1,10997568074433174947756193752723073120083103),(13,1,13873559622079669176898401003754281559750131),(19,1,1442739611923739593329097228196359627367645),(37,1,281474976710656),(73,1,10965435924437416214585862318667021319422579),(97,1,16731003607909342756877052269575691584939931),(109,1,16105268146835462263504226839462064712776848),(241,1,13391138121565710102619447529507705871239320),(257,1,18838610500145205296884146894616480198225096),(433,1,11533324766679953745625232445835621367892113),(577,1,7648367024257701528395809381751652164763997),(673,1,12162322699511857256811179327299344583174534),(38737,1,16074248300848647125039438012333307408552295),(487824887233,1,18241056990718302638725719682948784540200111)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_5
  · exact cert_7
  · exact cert_13
  · exact cert_19
  · exact cert_37
  · exact cert_73
  · exact cert_97
  · exact cert_109
  · exact cert_241
  · exact cert_257
  · exact cert_433
  · exact cert_577
  · exact cert_673
  · exact cert_38737
  · exact cert_487824887233

end X2PrimeChains
open X2PrimeChains OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3_H2_R1_H1_R1.H2 := by
  intro n hn hiff ha hp
  have base := (A_sub ha (by decide) hp).trans (A_dvd hn ha)
  have d0 : 20988936657440586486151264256610222593863921 ∣ 2*n := (show 20988936657440586486151264256610222593863921 ∣ (2:ℕ)^(4*37)+1 by decide +kernel).trans base
  have d1 : 212480658612043 ∣ 2*n := (show 212480658612043 ∣ 20988936657440586486151264256610222593863921+1 by decide +kernel).trans (step hn hiff cert_20988936657440586486151264256610222593863921 (by decide) (by decide) d0)
  have d2 : 4192399 ∣ 2*n := (show 4192399 ∣ 212480658612043+1 by decide +kernel).trans (step hn hiff cert_212480658612043 (by decide) (by decide) d1)
  have both := pairstep hn hiff cert_212480658612043 (by decide) (by decide) d1 cert_4192399 (by decide) (by decide) d2 (by decide)
  exact sqkill hiff (r := 47) (by decide) (by decide) (by decide) ((show 47^2 ∣ (212480658612043+1)*(4192399+1) by decide +kernel).trans both)
