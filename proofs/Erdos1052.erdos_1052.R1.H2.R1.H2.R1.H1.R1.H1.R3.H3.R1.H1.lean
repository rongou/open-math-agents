import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H3_R1
import Mathlib.NumberTheory.LucasPrimality

/-! We use the balance lemmas of adammcarter and the odd-multiple lemma of reduction 42757. The binary Lucas certificate verifier is from futurum-dev x2. Fermat factors are listed in OEIS A050922. -/

namespace X2FermatKernel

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
lemma cert_7 : Nat.Prime 7 := by norm_num
lemma cert_449 : Nat.Prime 449 := by norm_num
lemma cert_3 : Nat.Prime 3 := by norm_num
lemma cert_181 : Nat.Prime 181 := by norm_num
lemma cert_52673 : Nat.Prime 52673 := by norm_num
lemma cert_1896229 : Nat.Prime 1896229 := by norm_num
set_option maxRecDepth 16000 in
lemma cert_18533742247 : Nat.Prime 18533742247 := by
  apply prime_certificate 18533742247 6 [(2,1,18533742246),(3,3,17436423204),(181,1,4318986892),(1896229,1,16378712013)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_3
  · exact cert_181
  · exact cert_1896229
set_option maxRecDepth 16000 in
lemma cert_116503103764643 : Nat.Prime 116503103764643 := by
  apply prime_certificate 116503103764643 2 [(2,1,116503103764642),(7,1,10593569056013),(449,1,12829831376547),(18533742247,1,65489195555553)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_7
  · exact cert_449
  · exact cert_18533742247
set_option maxRecDepth 16000 in
lemma cert_59649589127497217 : Nat.Prime 59649589127497217 := by
  apply prime_certificate 59649589127497217 3 [(2,9,59649589127497216),(116503103764643,1,20416608684428934)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · exact cert_2
  · exact cert_116503103764643
lemma cert_157 : Nat.Prime 157 := by norm_num
lemma cert_5 : Nat.Prime 5 := by norm_num
lemma cert_719 : Nat.Prime 719 := by norm_num
lemma cert_16747 : Nat.Prime 16747 := by norm_num
set_option maxRecDepth 16000 in
lemma cert_3853149761 : Nat.Prime 3853149761 := by
  apply prime_certificate 3853149761 6 [(2,6,3853149760),(5,1,2694843562),(719,1,803003822),(16747,1,3140195378)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact cert_2
  · exact cert_5
  · exact cert_719
  · exact cert_16747
set_option maxRecDepth 16000 in
lemma cert_1238926361552897 : Nat.Prime 1238926361552897 := by
  apply prime_certificate 1238926361552897 3 [(2,11,1238926361552896),(157,1,196133765836405),(3853149761,1,437771075092802)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact cert_2
  · exact cert_157
  · exact cert_3853149761
end X2FermatKernel
open X2FermatKernel
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3 (odd_mult)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H3_R1.H1 := by
  intro m K K' N P hP hK hbal hN h5
  obtain ⟨_, forced, unique, _⟩ := facts hP hK hbal
  have hn3 : 3 ∉ N := fun h => by have := hN 3 h; omega
  have collision (q : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (h5' : q ≠ 5)
      (hs : 3 ∣ q + 1) (hd : q ∣ 2 ^ m + 1) : q ∈ N := by
    by_contra habs
    exact h5' (unique 3 (by decide) (by decide) hn3 q (forced q hq h2 habs hd)
      5 h5 hs (by decide))
  constructor
  · intro hm
    apply collision 59649589127497217 cert_59649589127497217 (by decide) (by decide) (by decide)
    have em : m = 128 * (2 * (m / 256) + 1) := by omega
    have hf := odd_mult (c := 128) (m := 2 * (m / 256) + 1) ⟨_, rfl⟩
    rw [← em] at hf
    exact (show 59649589127497217 ∣ (2 : ℕ) ^ 128 + 1 by decide +kernel).trans hf
  · intro hm
    apply collision 1238926361552897 cert_1238926361552897 (by decide) (by decide) (by decide)
    have em : m = 256 * (2 * (m / 512) + 1) := by omega
    have hf := odd_mult (c := 256) (m := 2 * (m / 512) + 1) ⟨_, rfl⟩
    rw [← em] at hf
    exact (show 1238926361552897 ∣ (2 : ℕ) ^ 256 + 1 by decide +kernel).trans hf
