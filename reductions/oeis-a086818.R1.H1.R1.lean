import OMAReductions.R_oeis_a086818_R1

namespace OMA.R_oeis_a086818_R1_H1_R1

/- The finite and progression certificates are from @Deldor14’s December 5 desk notes on
   oeis-a086818.R1.H1. They are reproduced here for kernel checking. -/

-- Modular exponentiation by repeated squaring, folded over the bit width.
-- The kernel evaluates the repeated-squaring fold directly.

private theorem fastPow_spec (p a t e : ℕ) (bound : e < 2^t) :
    ((fun (p a w : ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % p) (fun _ previous e => ((if e % 2 = 0 then 1 else a) * (previous (e / 2)) ^ 2) % p) w) p a t e : ZMod p) = (a:ZMod p)^e := by
  induction t generalizing e with
  | zero =>
    have : e=0 := by simpa using bound
    subst e
    simp [ZMod.natCast_mod]
  | succ t ih =>
    rw [pow_succ] at bound
    have low : e/2 < 2^t := by omega
    have half := ih (e/2) low
    change ((((if e%2=0 then 1 else a)*((fun (p a w : ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % p) (fun _ previous e => ((if e % 2 = 0 then 1 else a) * (previous (e / 2)) ^ 2) % p) w) p a t (e/2))^2)%p : ℕ) : ZMod p)=_
    rw [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,half]
    by_cases even : e%2=0
    · simp only [if_pos even,Nat.cast_one,one_mul,← pow_mul]
      congr 1
      omega
    · simp only [if_neg even]
      calc (a:ZMod p)*(a^(e/2))^2 = (a:ZMod p)^(e/2*2+1) := by
             rw [pow_succ _ (e/2*2),pow_mul]; ring
           _ = _ := by congr 1; omega


namespace DecimalSquarefreeFinite


private theorem prime_mem {ps : List ℕ} (h : (List.foldr (fun (p : ℕ) (tail : Prop) => p.Prime ∧ tail) True) ps) {q : ℕ} (m : q ∈ ps) : q.Prime := by
  induction ps with
  | nil => simp at m
  | cons p tail ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact h.1
    · exact ih h.2 m

private theorem pratt {p a w : ℕ} (ps : List ℕ) (pair : 1 < p ∧ p < 2^w)
    (product : ps.prod=p-1) (primes : (List.foldr (fun (p : ℕ) (tail : Prop) => p.Prime ∧ tail) True) ps)
    (whole : (fun (p a w : ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % p) (fun _ previous e => ((if e % 2 = 0 then 1 else a) * (previous (e / 2)) ^ 2) % p) w) p a w (p-1)=1)
    (factors : ps.all (fun q => decide ((fun (p a w : ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % p) (fun _ previous e => ((if e % 2 = 0 then 1 else a) * (previous (e / 2)) ^ 2) % p) w) p a w ((p-1)/q)%p ≠ 1))=true) : p.Prime := by
  apply lucas_primality p (a:ZMod p)
  · rw [← fastPow_spec p a w (p-1) (by omega),whole,Nat.cast_one]
  · intro q qp divides unit
    rw [← product] at divides
    obtain ⟨f,mem,dv⟩ := qp.prime.dvd_prod_iff.mp divides
    have eq := (Nat.prime_dvd_prime_iff_eq qp (prime_mem primes mem)).mp dv
    subst f
    have neq := of_decide_eq_true (List.all_eq_true.mp factors q mem)
    have lim := Nat.div_le_self (p-1) q
    rw [← fastPow_spec p a w ((p-1)/q) (by omega)] at unit
    have : NeZero p := ⟨by omega⟩
    have : Fact (1 < p) := ⟨pair.1⟩
    have h := congrArg ZMod.val unit
    rw [ZMod.val_natCast,ZMod.val_one] at h
    exact neq (by simpa [Nat.mod_eq_of_lt pair.1] using h)


private theorem multiply {p n : ℕ} (hp : p.Prime) (hn : Squarefree n) (cop : p.Coprime n) : Squarefree (p*n) := (Nat.squarefree_mul cop).mpr ⟨hp.prime.squarefree,hn⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_3 : Nat.Prime 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_2 : Nat.Prime 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_7 : Nat.Prime 7 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_337 : Nat.Prime 337 := pratt (w:=9) (a:=10) [2, 2, 2, 2, 3, 7] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_3,pp_7,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_47 : Nat.Prime 47 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_71 : Nat.Prime 71 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_17 : Nat.Prime 17 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_37 : Nat.Prime 37 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_53 : Nat.Prime 53 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_19 : Nat.Prime 19 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_43 : Nat.Prime 43 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_333337 : Nat.Prime 333337 := pratt (w:=19) (a:=5) [2, 2, 2, 3, 17, 19, 43] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_3,pp_17,pp_19,pp_43,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_31 : Nat.Prime 31 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_5 : Nat.Prime 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_15361 : Nat.Prime 15361 := pratt (w:=14) (a:=7) [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_2,pp_2,pp_2,pp_2,pp_2,pp_2,pp_3,pp_5,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_163 : Nat.Prime 163 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_307 : Nat.Prime 307 := pratt (w:=9) (a:=5) [2, 3, 3, 17] (by decide) (by decide) ⟨pp_2,pp_3,pp_3,pp_17,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_5527 : Nat.Prime 5527 := pratt (w:=13) (a:=5) [2, 3, 3, 307] (by decide) (by decide) ⟨pp_2,pp_3,pp_3,pp_307,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_29 : Nat.Prime 29 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_11 : Nat.Prime 11 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_67 : Nat.Prime 67 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_139 : Nat.Prime 139 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_557 : Nat.Prime 557 := pratt (w:=10) (a:=2) [2, 2, 139] (by decide) (by decide) ⟨pp_2,pp_2,pp_139,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_11494253 : Nat.Prime 11494253 := pratt (w:=24) (a:=2) [2, 2, 7, 11, 67, 557] (by decide) (by decide) ⟨pp_2,pp_2,pp_7,pp_11,pp_67,pp_557,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_191 : Nat.Prime 191 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_13 : Nat.Prime 13 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_73 : Nat.Prime 73 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_439 : Nat.Prime 439 := pratt (w:=9) (a:=15) [2, 3, 73] (by decide) (by decide) ⟨pp_2,pp_3,pp_73,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_17452007 : Nat.Prime 17452007 := pratt (w:=25) (a:=5) [2, 11, 13, 139, 439] (by decide) (by decide) ⟨pp_2,pp_11,pp_13,pp_139,pp_439,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_97 : Nat.Prime 97 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_389 : Nat.Prime 389 := pratt (w:=9) (a:=2) [2, 2, 97] (by decide) (by decide) ⟨pp_2,pp_2,pp_97,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_3894991 : Nat.Prime 3894991 := pratt (w:=22) (a:=3) [2, 3, 5, 11, 11, 29, 37] (by decide) (by decide) ⟨pp_2,pp_3,pp_5,pp_11,pp_11,pp_29,pp_37,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_85689803 : Nat.Prime 85689803 := pratt (w:=27) (a:=2) [2, 11, 3894991] (by decide) (by decide) ⟨pp_2,pp_11,pp_3894991,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_269 : Nat.Prime 269 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_23 : Nat.Prime 23 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_5107 : Nat.Prime 5107 := pratt (w:=13) (a:=2) [2, 3, 23, 37] (by decide) (by decide) ⟨pp_2,pp_3,pp_23,pp_37,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_41 : Nat.Prime 41 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_242639 : Nat.Prime 242639 := pratt (w:=18) (a:=11) [2, 11, 41, 269] (by decide) (by decide) ⟨pp_2,pp_11,pp_41,pp_269,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_168037 : Nat.Prime 168037 := pratt (w:=18) (a:=15) [2, 2, 3, 11, 19, 67] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_11,pp_19,pp_67,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_149 : Nat.Prime 149 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_1789 : Nat.Prime 1789 := pratt (w:=11) (a:=6) [2, 2, 3, 149] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_149,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_42937 : Nat.Prime 42937 := pratt (w:=16) (a:=5) [2, 2, 2, 3, 1789] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_3,pp_1789,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_2833843 : Nat.Prime 2833843 := pratt (w:=22) (a:=2) [2, 3, 11, 42937] (by decide) (by decide) ⟨pp_2,pp_3,pp_11,pp_42937,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_3389 : Nat.Prime 3389 := pratt (w:=12) (a:=3) [2, 2, 7, 11, 11] (by decide) (by decide) ⟨pp_2,pp_2,pp_7,pp_11,pp_11,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_6779 : Nat.Prime 6779 := pratt (w:=13) (a:=2) [2, 3389] (by decide) (by decide) ⟨pp_2,pp_3389,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_584620961 : Nat.Prime 584620961 := pratt (w:=30) (a:=15) [2, 2, 2, 2, 2, 5, 7, 7, 11, 6779] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_2,pp_5,pp_7,pp_7,pp_11,pp_6779,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_61 : Nat.Prime 61 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_883 : Nat.Prime 883 := pratt (w:=10) (a:=2) [2, 3, 3, 7, 7] (by decide) (by decide) ⟨pp_2,pp_3,pp_3,pp_7,pp_7,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_3533 : Nat.Prime 3533 := pratt (w:=12) (a:=2) [2, 2, 883] (by decide) (by decide) ⟨pp_2,pp_2,pp_883,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_176651 : Nat.Prime 176651 := pratt (w:=18) (a:=2) [2, 5, 5, 3533] (by decide) (by decide) ⟨pp_2,pp_5,pp_5,pp_3533,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_881 : Nat.Prime 881 := pratt (w:=10) (a:=3) [2, 2, 2, 2, 5, 11] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_5,pp_11,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_407023 : Nat.Prime 407023 := pratt (w:=19) (a:=3) [2, 3, 7, 11, 881] (by decide) (by decide) ⟨pp_2,pp_3,pp_7,pp_11,pp_881,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_1628093 : Nat.Prime 1628093 := pratt (w:=21) (a:=2) [2, 2, 407023] (by decide) (by decide) ⟨pp_2,pp_2,pp_407023,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_59 : Nat.Prime 59 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_16993 : Nat.Prime 16993 := pratt (w:=15) (a:=10) [2, 2, 2, 2, 2, 3, 3, 59] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_2,pp_3,pp_3,pp_59,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_353 : Nat.Prime 353 := pratt (w:=9) (a:=3) [2, 2, 2, 2, 2, 11] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_2,pp_11,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_1899847 : Nat.Prime 1899847 := pratt (w:=21) (a:=3) [2, 3, 3, 13, 23, 353] (by decide) (by decide) ⟨pp_2,pp_3,pp_3,pp_13,pp_23,pp_353,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_3324732251 : Nat.Prime 3324732251 := pratt (w:=32) (a:=2) [2, 5, 5, 5, 7, 1899847] (by decide) (by decide) ⟨pp_2,pp_5,pp_5,pp_5,pp_7,pp_1899847,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_193 : Nat.Prime 193 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_773 : Nat.Prime 773 := pratt (w:=10) (a:=2) [2, 2, 193] (by decide) (by decide) ⟨pp_2,pp_2,pp_193,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_2221 : Nat.Prime 2221 := pratt (w:=12) (a:=2) [2, 2, 3, 5, 37] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_5,pp_37,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_79 : Nat.Prime 79 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_23227 : Nat.Prime 23227 := pratt (w:=15) (a:=3) [2, 3, 7, 7, 79] (by decide) (by decide) ⟨pp_2,pp_3,pp_7,pp_7,pp_79,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_371633 : Nat.Prime 371633 := pratt (w:=19) (a:=3) [2, 2, 2, 2, 23227] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_23227,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_524745797 : Nat.Prime 524745797 := pratt (w:=29) (a:=2) [2, 2, 353, 371633] (by decide) (by decide) ⟨pp_2,pp_2,pp_353,pp_371633,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_173 : Nat.Prime 173 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_347 : Nat.Prime 347 := pratt (w:=9) (a:=2) [2, 173] (by decide) (by decide) ⟨pp_2,pp_173,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_181 : Nat.Prime 181 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_13757 : Nat.Prime 13757 := pratt (w:=14) (a:=2) [2, 2, 19, 181] (by decide) (by decide) ⟨pp_2,pp_2,pp_19,pp_181,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_1733383 : Nat.Prime 1733383 := pratt (w:=21) (a:=3) [2, 3, 3, 7, 13757] (by decide) (by decide) ⟨pp_2,pp_3,pp_3,pp_7,pp_13757,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_194138897 : Nat.Prime 194138897 := pratt (w:=28) (a:=3) [2, 2, 2, 2, 7, 1733383] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_7,pp_1733383,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_16167887342161 : Nat.Prime 16167887342161 := pratt (w:=44) (a:=17) [2, 2, 2, 2, 3, 5, 347, 194138897] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_3,pp_5,pp_347,pp_194138897,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_257 : Nat.Prime 257 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_60139 : Nat.Prime 60139 := pratt (w:=16) (a:=3) [2, 3, 3, 13, 257] (by decide) (by decide) ⟨pp_2,pp_3,pp_3,pp_13,pp_257,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_2857 : Nat.Prime 2857 := pratt (w:=12) (a:=11) [2, 2, 2, 3, 7, 17] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_3,pp_7,pp_17,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_67676617 : Nat.Prime 67676617 := pratt (w:=27) (a:=5) [2, 2, 2, 3, 3, 7, 47, 2857] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_3,pp_3,pp_7,pp_47,pp_2857,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_16919154251 : Nat.Prime 16919154251 := pratt (w:=34) (a:=2) [2, 5, 5, 5, 67676617] (by decide) (by decide) ⟨pp_2,pp_5,pp_5,pp_5,pp_67676617,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_7918164189469 : Nat.Prime 7918164189469 := pratt (w:=43) (a:=10) [2, 2, 3, 3, 13, 16919154251] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_3,pp_13,pp_16919154251,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_233 : Nat.Prime 233 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_467 : Nat.Prime 467 := pratt (w:=9) (a:=2) [2, 233] (by decide) (by decide) ⟨pp_2,pp_233,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_236993 : Nat.Prime 236993 := pratt (w:=18) (a:=3) [2, 2, 2, 2, 2, 2, 7, 23, 23] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_2,pp_2,pp_7,pp_23,pp_23,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_666667 : Nat.Prime 666667 := pratt (w:=20) (a:=29) [2, 3, 3, 7, 11, 13, 37] (by decide) (by decide) ⟨pp_2,pp_3,pp_3,pp_7,pp_11,pp_13,pp_37,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_8140004071 : Nat.Prime 8140004071 := pratt (w:=33) (a:=12) [2, 3, 5, 11, 37, 666667] (by decide) (by decide) ⟨pp_2,pp_3,pp_5,pp_11,pp_37,pp_666667,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_151 : Nat.Prime 151 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_907 : Nat.Prime 907 := pratt (w:=10) (a:=2) [2, 3, 151] (by decide) (by decide) ⟨pp_2,pp_3,pp_151,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_83 : Nat.Prime 83 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_15107 : Nat.Prime 15107 := pratt (w:=14) (a:=2) [2, 7, 13, 83] (by decide) (by decide) ⟨pp_2,pp_7,pp_13,pp_83,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_137 : Nat.Prime 137 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_823 : Nat.Prime 823 := pratt (w:=10) (a:=3) [2, 3, 137] (by decide) (by decide) ⟨pp_2,pp_3,pp_137,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_29629 : Nat.Prime 29629 := pratt (w:=15) (a:=7) [2, 2, 3, 3, 823] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_3,pp_823,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_651839 : Nat.Prime 651839 := pratt (w:=20) (a:=11) [2, 11, 29629] (by decide) (by decide) ⟨pp_2,pp_11,pp_29629,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_2195351 : Nat.Prime 2195351 := pratt (w:=22) (a:=7) [2, 5, 5, 23, 23, 83] (by decide) (by decide) ⟨pp_2,pp_5,pp_5,pp_23,pp_23,pp_83,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_829 : Nat.Prime 829 := pratt (w:=10) (a:=2) [2, 2, 3, 3, 23] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_3,pp_23,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_9949 : Nat.Prime 9949 := pratt (w:=14) (a:=2) [2, 2, 3, 829] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_829,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_2478323 : Nat.Prime 2478323 := pratt (w:=22) (a:=2) [2, 7, 7, 11, 11, 11, 19] (by decide) (by decide) ⟨pp_2,pp_7,pp_7,pp_11,pp_11,pp_11,pp_19,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_953 : Nat.Prime 953 := pratt (w:=10) (a:=3) [2, 2, 2, 7, 17] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_7,pp_17,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_545117 : Nat.Prime 545117 := pratt (w:=20) (a:=3) [2, 2, 11, 13, 953] (by decide) (by decide) ⟨pp_2,pp_2,pp_11,pp_13,pp_953,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_4360936001 : Nat.Prime 4360936001 := pratt (w:=33) (a:=6) [2, 2, 2, 2, 2, 2, 5, 5, 5, 545117] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_2,pp_2,pp_5,pp_5,pp_5,pp_545117,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_277 : Nat.Prime 277 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_1663 : Nat.Prime 1663 := pratt (w:=11) (a:=3) [2, 3, 277] (by decide) (by decide) ⟨pp_2,pp_3,pp_277,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_5419 : Nat.Prime 5419 := pratt (w:=13) (a:=3) [2, 3, 3, 7, 43] (by decide) (by decide) ⟨pp_2,pp_3,pp_3,pp_7,pp_43,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_17069851 : Nat.Prime 17069851 := pratt (w:=25) (a:=13) [2, 3, 3, 5, 5, 7, 5419] (by decide) (by decide) ⟨pp_2,pp_3,pp_3,pp_5,pp_5,pp_7,pp_5419,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_1021 : Nat.Prime 1021 := pratt (w:=10) (a:=10) [2, 2, 3, 5, 17] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_5,pp_17,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_1669 : Nat.Prime 1669 := pratt (w:=11) (a:=2) [2, 2, 3, 139] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_139,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_31736208577 : Nat.Prime 31736208577 := pratt (w:=35) (a:=5) [2, 2, 2, 2, 2, 2, 3, 97, 1021, 1669] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_2,pp_2,pp_3,pp_97,pp_1021,pp_1669,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_89 : Nat.Prime 89 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_283 : Nat.Prime 283 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_28867 : Nat.Prime 28867 := pratt (w:=15) (a:=3) [2, 3, 17, 283] (by decide) (by decide) ⟨pp_2,pp_3,pp_17,pp_283,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_433 : Nat.Prime 433 := pratt (w:=9) (a:=5) [2, 2, 2, 2, 3, 3, 3] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_3,pp_3,pp_3,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_35507 : Nat.Prime 35507 := pratt (w:=16) (a:=2) [2, 41, 433] (by decide) (by decide) ⟨pp_2,pp_41,pp_433,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_2627519 : Nat.Prime 2627519 := pratt (w:=22) (a:=11) [2, 37, 35507] (by decide) (by decide) ⟨pp_2,pp_37,pp_35507,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_113 : Nat.Prime 113 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_7459 : Nat.Prime 7459 := pratt (w:=13) (a:=2) [2, 3, 11, 113] (by decide) (by decide) ⟨pp_2,pp_3,pp_11,pp_113,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_822981307 : Nat.Prime 822981307 := pratt (w:=30) (a:=3) [2, 3, 7, 37, 71, 7459] (by decide) (by decide) ⟨pp_2,pp_3,pp_7,pp_37,pp_71,pp_7459,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_49378878421 : Nat.Prime 49378878421 := pratt (w:=36) (a:=2) [2, 2, 3, 5, 822981307] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_5,pp_822981307,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_409 : Nat.Prime 409 := pratt (w:=9) (a:=21) [2, 2, 2, 3, 17] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_3,pp_17,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_102251 : Nat.Prime 102251 := pratt (w:=17) (a:=2) [2, 5, 5, 5, 409] (by decide) (by decide) ⟨pp_2,pp_5,pp_5,pp_5,pp_409,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_1693 : Nat.Prime 1693 := pratt (w:=11) (a:=2) [2, 2, 3, 3, 47] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_3,pp_47,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_128669 : Nat.Prime 128669 := pratt (w:=17) (a:=2) [2, 2, 19, 1693] (by decide) (by decide) ⟨pp_2,pp_2,pp_19,pp_1693,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_211 : Nat.Prime 211 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_2111 : Nat.Prime 2111 := pratt (w:=12) (a:=7) [2, 5, 211] (by decide) (by decide) ⟨pp_2,pp_5,pp_211,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_1367929 : Nat.Prime 1367929 := pratt (w:=21) (a:=7) [2, 2, 2, 3, 3, 3, 3, 2111] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_3,pp_3,pp_3,pp_3,pp_2111,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_1428117877 : Nat.Prime 1428117877 := pratt (w:=31) (a:=2) [2, 2, 3, 3, 29, 1367929] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_3,pp_29,pp_1367929,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_36194219474689 : Nat.Prime 36194219474689 := pratt (w:=46) (a:=21) [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 11, 1428117877] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_2,pp_2,pp_2,pp_2,pp_3,pp_3,pp_11,pp_1428117877,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_5437 : Nat.Prime 5437 := pratt (w:=13) (a:=5) [2, 2, 3, 3, 151] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_3,pp_151,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_9431 : Nat.Prime 9431 := pratt (w:=14) (a:=7) [2, 5, 23, 41] (by decide) (by decide) ⟨pp_2,pp_5,pp_23,pp_41,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_241 : Nat.Prime 241 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_1667 : Nat.Prime 1667 := pratt (w:=11) (a:=2) [2, 7, 7, 17] (by decide) (by decide) ⟨pp_2,pp_7,pp_7,pp_17,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_2003 : Nat.Prime 2003 := pratt (w:=11) (a:=5) [2, 7, 11, 13] (by decide) (by decide) ⟨pp_2,pp_7,pp_11,pp_13,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_4007 : Nat.Prime 4007 := pratt (w:=12) (a:=5) [2, 2003] (by decide) (by decide) ⟨pp_2,pp_2003,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_32057 : Nat.Prime 32057 := pratt (w:=15) (a:=3) [2, 2, 2, 4007] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_4007,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_37506691 : Nat.Prime 37506691 := pratt (w:=26) (a:=2) [2, 3, 3, 5, 13, 32057] (by decide) (by decide) ⟨pp_2,pp_3,pp_3,pp_5,pp_13,pp_32057,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_17569521886980383 : Nat.Prime 17569521886980383 := pratt (w:=54) (a:=5) [2, 11, 53, 241, 1667, 37506691] (by decide) (by decide) ⟨pp_2,pp_11,pp_53,pp_241,pp_1667,pp_37506691,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_167 : Nat.Prime 167 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_251 : Nat.Prime 251 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_162649 : Nat.Prime 162649 := pratt (w:=18) (a:=26) [2, 2, 2, 3, 3, 3, 3, 251] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_3,pp_3,pp_3,pp_3,pp_251,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_821 : Nat.Prime 821 := pratt (w:=10) (a:=2) [2, 2, 5, 41] (by decide) (by decide) ⟨pp_2,pp_2,pp_5,pp_41,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_213461 : Nat.Prime 213461 := pratt (w:=18) (a:=3) [2, 2, 5, 13, 821] (by decide) (by decide) ⟨pp_2,pp_2,pp_5,pp_13,pp_821,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_1223 : Nat.Prime 1223 := pratt (w:=11) (a:=5) [2, 13, 47] (by decide) (by decide) ⟨pp_2,pp_13,pp_47,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_2447 : Nat.Prime 2447 := pratt (w:=12) (a:=5) [2, 1223] (by decide) (by decide) ⟨pp_2,pp_1223,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_161503 : Nat.Prime 161503 := pratt (w:=18) (a:=3) [2, 3, 11, 2447] (by decide) (by decide) ⟨pp_2,pp_3,pp_11,pp_2447,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_646013 : Nat.Prime 646013 := pratt (w:=20) (a:=2) [2, 2, 161503] (by decide) (by decide) ⟨pp_2,pp_2,pp_161503,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_101 : Nat.Prime 101 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_607 : Nat.Prime 607 := pratt (w:=10) (a:=3) [2, 3, 101] (by decide) (by decide) ⟨pp_2,pp_3,pp_101,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_93479 : Nat.Prime 93479 := pratt (w:=17) (a:=7) [2, 7, 11, 607] (by decide) (by decide) ⟨pp_2,pp_7,pp_11,pp_607,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_6356573 : Nat.Prime 6356573 := pratt (w:=23) (a:=2) [2, 2, 17, 93479] (by decide) (by decide) ⟨pp_2,pp_2,pp_17,pp_93479,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_88992023 : Nat.Prime 88992023 := pratt (w:=27) (a:=5) [2, 7, 6356573] (by decide) (by decide) ⟨pp_2,pp_7,pp_6356573,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_8867 : Nat.Prime 8867 := pratt (w:=14) (a:=2) [2, 11, 13, 31] (by decide) (by decide) ⟨pp_2,pp_11,pp_13,pp_31,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_1951 : Nat.Prime 1951 := pratt (w:=11) (a:=3) [2, 3, 5, 5, 13] (by decide) (by decide) ⟨pp_2,pp_3,pp_5,pp_5,pp_13,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_331 : Nat.Prime 331 := pratt (w:=9) (a:=3) [2, 3, 5, 11] (by decide) (by decide) ⟨pp_2,pp_3,pp_5,pp_11,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_5297 : Nat.Prime 5297 := pratt (w:=13) (a:=3) [2, 2, 2, 2, 331] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_331,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_372040093 : Nat.Prime 372040093 := pratt (w:=29) (a:=5) [2, 2, 3, 3, 1951, 5297] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_3,pp_1951,pp_5297,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_677 : Nat.Prime 677 := pratt (w:=10) (a:=2) [2, 2, 13, 13] (by decide) (by decide) ⟨pp_2,pp_2,pp_13,pp_13,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_1692167 : Nat.Prime 1692167 := pratt (w:=21) (a:=7) [2, 7, 7, 31, 557] (by decide) (by decide) ⟨pp_2,pp_7,pp_7,pp_31,pp_557,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_59571047069 : Nat.Prime 59571047069 := pratt (w:=36) (a:=2) [2, 2, 13, 677, 1692167] (by decide) (by decide) ⟨pp_2,pp_2,pp_13,pp_677,pp_1692167,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_1462745980849437069523 : Nat.Prime 1462745980849437069523 := pratt (w:=71) (a:=2) [2, 3, 11, 372040093, 59571047069] (by decide) (by decide) ⟨pp_2,pp_3,pp_11,pp_372040093,pp_59571047069,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_349 : Nat.Prime 349 := pratt (w:=9) (a:=2) [2, 2, 3, 29] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_29,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_102607 : Nat.Prime 102607 := pratt (w:=17) (a:=5) [2, 3, 7, 7, 349] (by decide) (by decide) ⟨pp_2,pp_3,pp_7,pp_7,pp_349,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_701 : Nat.Prime 701 := pratt (w:=10) (a:=2) [2, 2, 5, 5, 7] (by decide) (by decide) ⟨pp_2,pp_2,pp_5,pp_5,pp_7,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_4466773 : Nat.Prime 4466773 := pratt (w:=23) (a:=2) [2, 2, 3, 3, 3, 59, 701] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_3,pp_3,pp_59,pp_701,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_84401 : Nat.Prime 84401 := pratt (w:=17) (a:=3) [2, 2, 2, 2, 5, 5, 211] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_5,pp_5,pp_211,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_293 : Nat.Prime 293 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_587 : Nat.Prime 587 := pratt (w:=10) (a:=2) [2, 293] (by decide) (by decide) ⟨pp_2,pp_293,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_96269 : Nat.Prime 96269 := pratt (w:=17) (a:=2) [2, 2, 41, 587] (by decide) (by decide) ⟨pp_2,pp_2,pp_41,pp_587,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_1347767 : Nat.Prime 1347767 := pratt (w:=21) (a:=5) [2, 7, 96269] (by decide) (by decide) ⟨pp_2,pp_7,pp_96269,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_65521660358593 : Nat.Prime 65521660358593 := pratt (w:=46) (a:=5) [2, 2, 2, 2, 2, 2, 3, 3, 84401, 1347767] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_2,pp_2,pp_3,pp_3,pp_84401,pp_1347767,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_1965649810757791 : Nat.Prime 1965649810757791 := pratt (w:=51) (a:=3) [2, 3, 5, 65521660358593] (by decide) (by decide) ⟨pp_2,pp_3,pp_5,pp_65521660358593,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_11621 : Nat.Prime 11621 := pratt (w:=14) (a:=2) [2, 2, 5, 7, 83] (by decide) (by decide) ⟨pp_2,pp_2,pp_5,pp_7,pp_83,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_209179 : Nat.Prime 209179 := pratt (w:=18) (a:=10) [2, 3, 3, 11621] (by decide) (by decide) ⟨pp_2,pp_3,pp_3,pp_11621,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_6275371 : Nat.Prime 6275371 := pratt (w:=23) (a:=3) [2, 3, 5, 209179] (by decide) (by decide) ⟨pp_2,pp_3,pp_5,pp_209179,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_3461 : Nat.Prime 3461 := pratt (w:=12) (a:=2) [2, 2, 5, 173] (by decide) (by decide) ⟨pp_2,pp_2,pp_5,pp_173,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_6571 : Nat.Prime 6571 := pratt (w:=13) (a:=3) [2, 3, 3, 5, 73] (by decide) (by decide) ⟨pp_2,pp_3,pp_3,pp_5,pp_73,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_144563 : Nat.Prime 144563 := pratt (w:=18) (a:=2) [2, 11, 6571] (by decide) (by decide) ⟨pp_2,pp_11,pp_6571,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_289127 : Nat.Prime 289127 := pratt (w:=19) (a:=5) [2, 144563] (by decide) (by decide) ⟨pp_2,pp_144563,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_107 : Nat.Prime 107 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_223 : Nat.Prime 223 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_286333 : Nat.Prime 286333 := pratt (w:=19) (a:=6) [2, 2, 3, 107, 223] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_107,pp_223,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_174663131 : Nat.Prime 174663131 := pratt (w:=28) (a:=2) [2, 5, 61, 286333] (by decide) (by decide) ⟨pp_2,pp_5,pp_61,pp_286333,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_1817993774758933 : Nat.Prime 1817993774758933 := pratt (w:=51) (a:=5) [2, 2, 3, 3, 289127, 174663131] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_3,pp_289127,pp_174663131,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_53117709428388111767947 : Nat.Prime 53117709428388111767947 := pratt (w:=76) (a:=3) [2, 3, 3, 7, 67, 3461, 1817993774758933] (by decide) (by decide) ⟨pp_2,pp_3,pp_3,pp_7,pp_67,pp_3461,pp_1817993774758933,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_103 : Nat.Prime 103 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_619 : Nat.Prime 619 := pratt (w:=10) (a:=2) [2, 3, 103] (by decide) (by decide) ⟨pp_2,pp_3,pp_103,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_389971 : Nat.Prime 389971 := pratt (w:=19) (a:=2) [2, 3, 3, 5, 7, 619] (by decide) (by decide) ⟨pp_2,pp_3,pp_3,pp_5,pp_7,pp_619,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_20278493 : Nat.Prime 20278493 := pratt (w:=25) (a:=2) [2, 2, 13, 389971] (by decide) (by decide) ⟨pp_2,pp_2,pp_13,pp_389971,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_227 : Nat.Prime 227 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_1609 : Nat.Prime 1609 := pratt (w:=11) (a:=7) [2, 2, 2, 3, 67] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_3,pp_67,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_16091 : Nat.Prime 16091 := pratt (w:=14) (a:=6) [2, 5, 1609] (by decide) (by decide) ⟨pp_2,pp_5,pp_1609,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_32183 : Nat.Prime 32183 := pratt (w:=15) (a:=5) [2, 16091] (by decide) (by decide) ⟨pp_2,pp_16091,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_4231 : Nat.Prime 4231 := pratt (w:=13) (a:=3) [2, 3, 3, 5, 47] (by decide) (by decide) ⟨pp_2,pp_3,pp_3,pp_5,pp_47,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_499 : Nat.Prime 499 := pratt (w:=9) (a:=7) [2, 3, 83] (by decide) (by decide) ⟨pp_2,pp_3,pp_83,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_928141 : Nat.Prime 928141 := pratt (w:=20) (a:=2) [2, 2, 3, 5, 31, 499] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_5,pp_31,pp_499,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_259179661687 : Nat.Prime 259179661687 := pratt (w:=38) (a:=3) [2, 3, 11, 4231, 928141] (by decide) (by decide) ⟨pp_2,pp_3,pp_11,pp_4231,pp_928141,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_443066748887998794079 : Nat.Prime 443066748887998794079 := pratt (w:=69) (a:=6) [2, 3, 3, 13, 227, 32183, 259179661687] (by decide) (by decide) ⟨pp_2,pp_3,pp_3,pp_13,pp_227,pp_32183,pp_259179661687,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_4542364571 : Nat.Prime 4542364571 := pratt (w:=33) (a:=10) [2, 5, 37, 59, 251, 829] (by decide) (by decide) ⟨pp_2,pp_5,pp_37,pp_59,pp_251,pp_829,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_1260341 : Nat.Prime 1260341 := pratt (w:=21) (a:=2) [2, 2, 5, 29, 41, 53] (by decide) (by decide) ⟨pp_2,pp_2,pp_5,pp_29,pp_41,pp_53,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_10301 : Nat.Prime 10301 := pratt (w:=14) (a:=2) [2, 2, 5, 5, 103] (by decide) (by decide) ⟨pp_2,pp_2,pp_5,pp_5,pp_103,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_206021 : Nat.Prime 206021 := pratt (w:=18) (a:=2) [2, 2, 5, 10301] (by decide) (by decide) ⟨pp_2,pp_2,pp_5,pp_10301,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_223738807 : Nat.Prime 223738807 := pratt (w:=28) (a:=5) [2, 3, 181, 206021] (by decide) (by decide) ⟨pp_2,pp_3,pp_181,pp_206021,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_97003593963096329 : Nat.Prime 97003593963096329 := pratt (w:=57) (a:=3) [2, 2, 2, 43, 1260341, 223738807] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_43,pp_1260341,pp_223738807,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_1960784313725490196078431372551 : Nat.Prime 1960784313725490196078431372551 := pratt (w:=101) (a:=13) [2, 5, 5, 89, 4542364571, 97003593963096329] (by decide) (by decide) ⟨pp_2,pp_5,pp_5,pp_89,pp_4542364571,pp_97003593963096329,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_131 : Nat.Prime 131 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_35227 : Nat.Prime 35227 := pratt (w:=16) (a:=2) [2, 3, 3, 19, 103] (by decide) (by decide) ⟨pp_2,pp_3,pp_3,pp_19,pp_103,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_2281 : Nat.Prime 2281 := pratt (w:=12) (a:=7) [2, 2, 2, 3, 5, 19] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_3,pp_5,pp_19,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_13687 : Nat.Prime 13687 := pratt (w:=14) (a:=3) [2, 3, 2281] (by decide) (by decide) ⟨pp_2,pp_3,pp_2281,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_218993 : Nat.Prime 218993 := pratt (w:=18) (a:=3) [2, 2, 2, 2, 13687] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_13687,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_1313959 : Nat.Prime 1313959 := pratt (w:=21) (a:=17) [2, 3, 218993] (by decide) (by decide) ⟨pp_2,pp_3,pp_218993,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_2273 : Nat.Prime 2273 := pratt (w:=12) (a:=3) [2, 2, 2, 2, 2, 71] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_2,pp_71,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_109 : Nat.Prime 109 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_111539 : Nat.Prime 111539 := pratt (w:=17) (a:=6) [2, 7, 31, 257] (by decide) (by decide) ⟨pp_2,pp_7,pp_31,pp_257,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_29616281437 : Nat.Prime 29616281437 := pratt (w:=35) (a:=6) [2, 2, 3, 7, 29, 109, 111539] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_7,pp_29,pp_109,pp_111539,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_2893319375216816981 : Nat.Prime 2893319375216816981 := pratt (w:=62) (a:=2) [2, 2, 5, 7, 307, 2273, 29616281437] (by decide) (by decide) ⟨pp_2,pp_2,pp_5,pp_7,pp_307,pp_2273,pp_29616281437,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_1993 : Nat.Prime 1993 := pratt (w:=11) (a:=5) [2, 2, 2, 3, 83] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_3,pp_83,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_20641 : Nat.Prime 20641 := pratt (w:=15) (a:=7) [2, 2, 2, 2, 2, 3, 5, 43] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_2,pp_3,pp_5,pp_43,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_1692563 : Nat.Prime 1692563 := pratt (w:=21) (a:=2) [2, 41, 20641] (by decide) (by decide) ⟨pp_2,pp_41,pp_20641,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_9343 : Nat.Prime 9343 := pratt (w:=14) (a:=5) [2, 3, 3, 3, 173] (by decide) (by decide) ⟨pp_2,pp_3,pp_3,pp_3,pp_173,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_187303 : Nat.Prime 187303 := pratt (w:=18) (a:=10) [2, 3, 19, 31, 53] (by decide) (by decide) ⟨pp_2,pp_3,pp_19,pp_31,pp_53,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_1873031 : Nat.Prime 1873031 := pratt (w:=21) (a:=17) [2, 5, 187303] (by decide) (by decide) ⟨pp_2,pp_5,pp_187303,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_386371 : Nat.Prime 386371 := pratt (w:=19) (a:=2) [2, 3, 3, 3, 3, 3, 3, 5, 53] (by decide) (by decide) ⟨pp_2,pp_3,pp_3,pp_3,pp_3,pp_3,pp_3,pp_5,pp_53,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_10818389 : Nat.Prime 10818389 := pratt (w:=24) (a:=2) [2, 2, 7, 386371] (by decide) (by decide) ⟨pp_2,pp_2,pp_7,pp_386371,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_8914352537 : Nat.Prime 8914352537 := pratt (w:=34) (a:=3) [2, 2, 2, 103, 10818389] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_103,pp_10818389,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_14292511001600577833 : Nat.Prime 14292511001600577833 := pratt (w:=64) (a:=3) [2, 2, 2, 107, 1873031, 8914352537] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_107,pp_1873031,pp_8914352537,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_267069860575908397387439 : Nat.Prime 267069860575908397387439 := pratt (w:=78) (a:=11) [2, 9343, 14292511001600577833] (by decide) (by decide) ⟨pp_2,pp_9343,pp_14292511001600577833,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_421 : Nat.Prime 421 := pratt (w:=9) (a:=2) [2, 2, 3, 5, 7] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_5,pp_7,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_74077477 : Nat.Prime 74077477 := pratt (w:=27) (a:=2) [2, 2, 3, 11, 31, 43, 421] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_11,pp_31,pp_43,pp_421,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_140611 : Nat.Prime 140611 := pratt (w:=18) (a:=2) [2, 3, 5, 43, 109] (by decide) (by decide) ⟨pp_2,pp_3,pp_5,pp_43,pp_109,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_947 : Nat.Prime 947 := pratt (w:=10) (a:=2) [2, 11, 43] (by decide) (by decide) ⟨pp_2,pp_11,pp_43,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_281 : Nat.Prime 281 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_379 : Nat.Prime 379 := pratt (w:=9) (a:=2) [2, 3, 3, 3, 7] (by decide) (by decide) ⟨pp_2,pp_3,pp_3,pp_3,pp_7,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_212999 : Nat.Prime 212999 := pratt (w:=18) (a:=13) [2, 281, 379] (by decide) (by decide) ⟨pp_2,pp_281,pp_379,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_1703993 : Nat.Prime 1703993 := pratt (w:=21) (a:=3) [2, 2, 2, 212999] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_212999,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_1516553771 : Nat.Prime 1516553771 := pratt (w:=31) (a:=6) [2, 5, 89, 1703993] (by decide) (by decide) ⟨pp_2,pp_5,pp_89,pp_1703993,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_24334573279745329 : Nat.Prime 24334573279745329 := pratt (w:=55) (a:=7) [2, 2, 2, 2, 3, 353, 947, 1516553771] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_3,pp_353,pp_947,pp_1516553771,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_1204441456570271200518689 : Nat.Prime 1204441456570271200518689 := pratt (w:=80) (a:=3) [2, 2, 2, 2, 2, 11, 140611, 24334573279745329] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_2,pp_11,pp_140611,pp_24334573279745329,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_9635531652562169604149513 : Nat.Prime 9635531652562169604149513 := pratt (w:=83) (a:=3) [2, 2, 2, 1204441456570271200518689] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_1204441456570271200518689,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_1009 : Nat.Prime 1009 := pratt (w:=10) (a:=11) [2, 2, 2, 2, 3, 3, 7] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_3,pp_3,pp_7,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_12459133 : Nat.Prime 12459133 := pratt (w:=24) (a:=6) [2, 2, 3, 3, 7, 7, 7, 1009] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_3,pp_7,pp_7,pp_7,pp_1009,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_4201 : Nat.Prime 4201 := pratt (w:=13) (a:=11) [2, 2, 2, 3, 5, 5, 7] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_3,pp_5,pp_5,pp_7,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_2187746369 : Nat.Prime 2187746369 := pratt (w:=32) (a:=3) [2, 2, 2, 2, 2, 2, 79, 103, 4201] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_2,pp_2,pp_79,pp_103,pp_4201,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_3853 : Nat.Prime 3853 := pratt (w:=12) (a:=2) [2, 2, 3, 3, 107] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_3,pp_107,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_15413 : Nat.Prime 15413 := pratt (w:=14) (a:=2) [2, 2, 3853] (by decide) (by decide) ⟨pp_2,pp_2,pp_3853,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_92479 : Nat.Prime 92479 := pratt (w:=17) (a:=6) [2, 3, 15413] (by decide) (by decide) ⟨pp_2,pp_3,pp_15413,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_282101 : Nat.Prime 282101 := pratt (w:=19) (a:=3) [2, 2, 5, 5, 7, 13, 31] (by decide) (by decide) ⟨pp_2,pp_2,pp_5,pp_5,pp_7,pp_13,pp_31,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_247120477 : Nat.Prime 247120477 := pratt (w:=28) (a:=2) [2, 2, 3, 73, 282101] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_73,pp_282101,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_4467443983207 : Nat.Prime 4467443983207 := pratt (w:=43) (a:=5) [2, 3, 23, 131, 247120477] (by decide) (by decide) ⟨pp_2,pp_3,pp_23,pp_131,pp_247120477,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_17869775932829 : Nat.Prime 17869775932829 := pratt (w:=45) (a:=2) [2, 2, 4467443983207] (by decide) (by decide) ⟨pp_2,pp_2,pp_4467443983207,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_3305158016984186183 : Nat.Prime 3305158016984186183 := pratt (w:=62) (a:=5) [2, 92479, 17869775932829] (by decide) (by decide) ⟨pp_2,pp_92479,pp_17869775932829,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_9901 : Nat.Prime 9901 := pratt (w:=14) (a:=2) [2, 2, 3, 3, 5, 5, 11] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_3,pp_5,pp_5,pp_11,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_127 : Nat.Prime 127 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_52579 : Nat.Prime 52579 := pratt (w:=16) (a:=2) [2, 3, 3, 23, 127] (by decide) (by decide) ⟨pp_2,pp_3,pp_3,pp_23,pp_127,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_333667 : Nat.Prime 333667 := pratt (w:=19) (a:=2) [2, 3, 3, 3, 37, 167] (by decide) (by decide) ⟨pp_2,pp_3,pp_3,pp_3,pp_37,pp_167,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_999999000001 : Nat.Prime 999999000001 := pratt (w:=40) (a:=31) [2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 5, 5, 5, 5, 5, 7, 11, 13, 37] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_2,pp_2,pp_3,pp_3,pp_3,pp_5,pp_5,pp_5,pp_5,pp_5,pp_5,pp_7,pp_11,pp_13,pp_37,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_900900900900900900900900900900900901 : Nat.Prime 900900900900900900900900900900900901 := pratt (w:=120) (a:=14) [2, 2, 3, 3, 3, 5, 5, 7, 11, 13, 19, 101, 9901, 52579, 333667, 999999000001] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_3,pp_3,pp_5,pp_5,pp_7,pp_11,pp_13,pp_19,pp_101,pp_9901,pp_52579,pp_333667,pp_999999000001,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_3041 : Nat.Prime 3041 := pratt (w:=12) (a:=3) [2, 2, 2, 2, 2, 5, 19] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_2,pp_5,pp_19,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_743 : Nat.Prime 743 := pratt (w:=10) (a:=5) [2, 7, 53] (by decide) (by decide) ⟨pp_2,pp_7,pp_53,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_1487 : Nat.Prime 1487 := pratt (w:=11) (a:=5) [2, 743] (by decide) (by decide) ⟨pp_2,pp_743,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_5543537 : Nat.Prime 5543537 := pratt (w:=23) (a:=3) [2, 2, 2, 2, 233, 1487] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_233,pp_1487,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_601 : Nat.Prime 601 := pratt (w:=10) (a:=7) [2, 2, 2, 3, 5, 5] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_3,pp_5,pp_5,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_761 : Nat.Prime 761 := pratt (w:=10) (a:=6) [2, 2, 2, 5, 19] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_5,pp_19,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_172882459 : Nat.Prime 172882459 := pratt (w:=28) (a:=2) [2, 3, 3, 3, 7, 601, 761] (by decide) (by decide) ⟨pp_2,pp_3,pp_3,pp_3,pp_7,pp_601,pp_761,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_317 : Nat.Prime 317 := pratt (w:=9) (a:=2) [2, 2, 79] (by decide) (by decide) ⟨pp_2,pp_2,pp_79,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_8243 : Nat.Prime 8243 := pratt (w:=14) (a:=2) [2, 13, 317] (by decide) (by decide) ⟨pp_2,pp_13,pp_317,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_631 : Nat.Prime 631 := pratt (w:=10) (a:=3) [2, 3, 3, 5, 7] (by decide) (by decide) ⟨pp_2,pp_3,pp_3,pp_5,pp_7,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_37861 : Nat.Prime 37861 := pratt (w:=16) (a:=2) [2, 2, 3, 5, 631] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_5,pp_631,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_227167 : Nat.Prime 227167 := pratt (w:=18) (a:=3) [2, 3, 37861] (by decide) (by decide) ⟨pp_2,pp_3,pp_37861,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_908669 : Nat.Prime 908669 := pratt (w:=20) (a:=2) [2, 2, 227167] (by decide) (by decide) ⟨pp_2,pp_2,pp_227167,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_359527611217 : Nat.Prime 359527611217 := pratt (w:=39) (a:=7) [2, 2, 2, 2, 3, 8243, 908669] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_3,pp_8243,pp_908669,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_5469618729287237574530392209950221 : Nat.Prime 5469618729287237574530392209950221 := pratt (w:=113) (a:=2) [2, 2, 3, 3, 5, 29, 3041, 5543537, 172882459, 359527611217] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_3,pp_5,pp_29,pp_3041,pp_5543537,pp_172882459,pp_359527611217,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_1087 : Nat.Prime 1087 := pratt (w:=11) (a:=3) [2, 3, 181] (by decide) (by decide) ⟨pp_2,pp_3,pp_181,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_1277 : Nat.Prime 1277 := pratt (w:=11) (a:=2) [2, 2, 11, 29] (by decide) (by decide) ⟨pp_2,pp_2,pp_11,pp_29,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_271 : Nat.Prime 271 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_5167 : Nat.Prime 5167 := pratt (w:=13) (a:=6) [2, 3, 3, 7, 41] (by decide) (by decide) ⟨pp_2,pp_3,pp_3,pp_7,pp_41,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_1489 : Nat.Prime 1489 := pratt (w:=11) (a:=14) [2, 2, 2, 2, 3, 31] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_3,pp_31,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_571777 : Nat.Prime 571777 := pratt (w:=20) (a:=5) [2, 2, 2, 2, 2, 2, 2, 3, 1489] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_2,pp_2,pp_2,pp_3,pp_1489,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_4243 : Nat.Prime 4243 := pratt (w:=13) (a:=2) [2, 3, 7, 101] (by decide) (by decide) ⟨pp_2,pp_3,pp_7,pp_101,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_10487 : Nat.Prime 10487 := pratt (w:=14) (a:=5) [2, 7, 7, 107] (by decide) (by decide) ⟨pp_2,pp_7,pp_7,pp_107,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_643 : Nat.Prime 643 := pratt (w:=10) (a:=11) [2, 3, 107] (by decide) (by decide) ⟨pp_2,pp_3,pp_107,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_9661 : Nat.Prime 9661 := pratt (w:=14) (a:=2) [2, 2, 3, 5, 7, 23] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_5,pp_7,pp_23,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_24848093 : Nat.Prime 24848093 := pratt (w:=25) (a:=2) [2, 2, 643, 9661] (by decide) (by decide) ⟨pp_2,pp_2,pp_643,pp_9661,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_6633895315966279 : Nat.Prime 6633895315966279 := pratt (w:=53) (a:=3) [2, 3, 4243, 10487, 24848093] (by decide) (by decide) ⟨pp_2,pp_3,pp_4243,pp_10487,pp_24848093,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_1540002157403363949759899 : Nat.Prime 1540002157403363949759899 := pratt (w:=81) (a:=6) [2, 7, 29, 571777, 6633895315966279] (by decide) (by decide) ⟨pp_2,pp_7,pp_29,pp_571777,pp_6633895315966279,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_22152820154092057375091764402273 : Nat.Prime 22152820154092057375091764402273 := pratt (w:=105) (a:=7) [2, 2, 2, 2, 2, 3, 29, 5167, 1540002157403363949759899] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_2,pp_3,pp_29,pp_5167,pp_1540002157403363949759899,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_24013657047035790194599472612063933 : Nat.Prime 24013657047035790194599472612063933 := pratt (w:=115) (a:=2) [2, 2, 271, 22152820154092057375091764402273] (by decide) (by decide) ⟨pp_2,pp_2,pp_271,pp_22152820154092057375091764402273,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_65707 : Nat.Prime 65707 := pratt (w:=17) (a:=2) [2, 3, 47, 233] (by decide) (by decide) ⟨pp_2,pp_3,pp_47,pp_233,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_613 : Nat.Prime 613 := pratt (w:=10) (a:=2) [2, 2, 3, 3, 17] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_3,pp_17,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_1223549 : Nat.Prime 1223549 := pratt (w:=21) (a:=2) [2, 2, 499, 613] (by decide) (by decide) ⟨pp_2,pp_2,pp_499,pp_613,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_24470981 : Nat.Prime 24470981 := pratt (w:=25) (a:=2) [2, 2, 5, 1223549] (by decide) (by decide) ⟨pp_2,pp_2,pp_5,pp_1223549,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case3 : Squarefree (10^3+11 : ℕ) := by
  change Squarefree (3*(337*1))
  exact (multiply pp_3 (multiply pp_337 (squarefree_one : Squarefree (1:ℕ)) (by decide +kernel)) (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case4 : Squarefree (10^4+11 : ℕ) := by
  change Squarefree (3*(47*(71*1)))
  exact (multiply pp_3 (multiply pp_47 (multiply pp_71 (squarefree_one : Squarefree (1:ℕ)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case5 : Squarefree (10^5+11 : ℕ) := by
  change Squarefree (3*(17*(37*(53*1))))
  exact (multiply pp_3 (multiply pp_17 (multiply pp_37 (multiply pp_53 (squarefree_one : Squarefree (1:ℕ)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case6 : Squarefree (10^6+11 : ℕ) := by
  change Squarefree (3*(333337*1))
  exact (multiply pp_3 (multiply pp_333337 (squarefree_one : Squarefree (1:ℕ)) (by decide +kernel)) (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case7 : Squarefree (10^7+11 : ℕ) := by
  change Squarefree (3*(7*(31*(15361*1))))
  exact (multiply pp_3 (multiply pp_7 (multiply pp_31 (multiply pp_15361 (squarefree_one : Squarefree (1:ℕ)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case8 : Squarefree (10^8+11 : ℕ) := by
  change Squarefree (3*(37*(163*(5527*1))))
  exact (multiply pp_3 (multiply pp_37 (multiply pp_163 (multiply pp_5527 (squarefree_one : Squarefree (1:ℕ)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case9 : Squarefree (10^9+11 : ℕ) := by
  change Squarefree (3*(29*(11494253*1)))
  exact (multiply pp_3 (multiply pp_29 (multiply pp_11494253 (squarefree_one : Squarefree (1:ℕ)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case10 : Squarefree (10^10+11 : ℕ) := by
  change Squarefree (3*(191*(17452007*1)))
  exact (multiply pp_3 (multiply pp_191 (multiply pp_17452007 (squarefree_one : Squarefree (1:ℕ)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case11 : Squarefree (10^11+101 : ℕ) := by
  change Squarefree (3*(389*(85689803*1)))
  exact (multiply pp_3 (multiply pp_389 (multiply pp_85689803 (squarefree_one : Squarefree (1:ℕ)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case12 : Squarefree (10^12+11 : ℕ) := by
  change Squarefree (3*(269*(5107*(242639*1))))
  exact (multiply pp_3 (multiply pp_269 (multiply pp_5107 (multiply pp_242639 (squarefree_one : Squarefree (1:ℕ)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case13 : Squarefree (10^13+11 : ℕ) := by
  change Squarefree (3*(7*(168037*(2833843*1))))
  exact (multiply pp_3 (multiply pp_7 (multiply pp_168037 (multiply pp_2833843 (squarefree_one : Squarefree (1:ℕ)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case14 : Squarefree (10^14+11 : ℕ) := by
  change Squarefree (3*(23*(37*(67*(584620961*1)))))
  exact (multiply pp_3 (multiply pp_23 (multiply pp_37 (multiply pp_67 (multiply pp_584620961 (squarefree_one : Squarefree (1:ℕ)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case15 : Squarefree (10^15+11 : ℕ) := by
  change Squarefree (3*(19*(61*(176651*(1628093*1)))))
  exact (multiply pp_3 (multiply pp_19 (multiply pp_61 (multiply pp_176651 (multiply pp_1628093 (squarefree_one : Squarefree (1:ℕ)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case16 : Squarefree (10^16+11 : ℕ) := by
  change Squarefree (3*(59*(16993*(3324732251*1))))
  exact (multiply pp_3 (multiply pp_59 (multiply pp_16993 (multiply pp_3324732251 (squarefree_one : Squarefree (1:ℕ)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case17 : Squarefree (10^17+11 : ℕ) := by
  change Squarefree (3*(37*(773*(2221*(524745797*1)))))
  exact (multiply pp_3 (multiply pp_37 (multiply pp_773 (multiply pp_2221 (multiply pp_524745797 (squarefree_one : Squarefree (1:ℕ)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case18 : Squarefree (10^18+11 : ℕ) := by
  change Squarefree (3*(53*(389*(16167887342161*1))))
  exact (multiply pp_3 (multiply pp_53 (multiply pp_389 (multiply pp_16167887342161 (squarefree_one : Squarefree (1:ℕ)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case19 : Squarefree (10^19+11 : ℕ) := by
  change Squarefree (3*(7*(60139*(7918164189469*1))))
  exact (multiply pp_3 (multiply pp_7 (multiply pp_60139 (multiply pp_7918164189469 (squarefree_one : Squarefree (1:ℕ)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case20 : Squarefree (10^20+11 : ℕ) := by
  change Squarefree (3*(37*(467*(236993*(8140004071*1)))))
  exact (multiply pp_3 (multiply pp_37 (multiply pp_467 (multiply pp_236993 (multiply pp_8140004071 (squarefree_one : Squarefree (1:ℕ)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case21 : Squarefree (10^21+11 : ℕ) := by
  change Squarefree (3*(17*(907*(15107*(651839*(2195351*1))))))
  exact (multiply pp_3 (multiply pp_17 (multiply pp_907 (multiply pp_15107 (multiply pp_651839 (multiply pp_2195351 (squarefree_one : Squarefree (1:ℕ)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case22 : Squarefree (10^22+11 : ℕ) := by
  change Squarefree (3*(31*(9949*(2478323*(4360936001*1)))))
  exact (multiply pp_3 (multiply pp_31 (multiply pp_9949 (multiply pp_2478323 (multiply pp_4360936001 (squarefree_one : Squarefree (1:ℕ)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case23 : Squarefree (10^23+11 : ℕ) := by
  change Squarefree (3*(37*(1663*(17069851*(31736208577*1)))))
  exact (multiply pp_3 (multiply pp_37 (multiply pp_1663 (multiply pp_17069851 (multiply pp_31736208577 (squarefree_one : Squarefree (1:ℕ)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case24 : Squarefree (10^24+11 : ℕ) := by
  change Squarefree (3*(89*(28867*(2627519*(49378878421*1)))))
  exact (multiply pp_3 (multiply pp_89 (multiply pp_28867 (multiply pp_2627519 (multiply pp_49378878421 (squarefree_one : Squarefree (1:ℕ)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case25 : Squarefree (10^25+11 : ℕ) := by
  change Squarefree (3*(7*(102251*(128669*(36194219474689*1)))))
  exact (multiply pp_3 (multiply pp_7 (multiply pp_102251 (multiply pp_128669 (multiply pp_36194219474689 (squarefree_one : Squarefree (1:ℕ)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case26 : Squarefree (10^26+11 : ℕ) := by
  change Squarefree (3*(37*(5437*(9431*(17569521886980383*1)))))
  exact (multiply pp_3 (multiply pp_37 (multiply pp_5437 (multiply pp_9431 (multiply pp_17569521886980383 (squarefree_one : Squarefree (1:ℕ)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case27 : Squarefree (10^27+11 : ℕ) := by
  change Squarefree (3*(167*(162649*(213461*(646013*(88992023*1))))))
  exact (multiply pp_3 (multiply pp_167 (multiply pp_162649 (multiply pp_213461 (multiply pp_646013 (multiply pp_88992023 (squarefree_one : Squarefree (1:ℕ)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case28 : Squarefree (10^28+11 : ℕ) := by
  change Squarefree (3*(257*(8867*(1462745980849437069523*1))))
  exact (multiply pp_3 (multiply pp_257 (multiply pp_8867 (multiply pp_1462745980849437069523 (squarefree_one : Squarefree (1:ℕ)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case29 : Squarefree (10^29+11 : ℕ) := by
  change Squarefree (3*(37*(102607*(4466773*(1965649810757791*1)))))
  exact (multiply pp_3 (multiply pp_37 (multiply pp_102607 (multiply pp_4466773 (multiply pp_1965649810757791 (squarefree_one : Squarefree (1:ℕ)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case30 : Squarefree (10^30+11 : ℕ) := by
  change Squarefree (3*(6275371*(53117709428388111767947*1)))
  exact (multiply pp_3 (multiply pp_6275371 (multiply pp_53117709428388111767947 (squarefree_one : Squarefree (1:ℕ)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case31 : Squarefree (10^31+11 : ℕ) := by
  change Squarefree (3*(7*(53*(20278493*(443066748887998794079*1)))))
  exact (multiply pp_3 (multiply pp_7 (multiply pp_53 (multiply pp_20278493 (multiply pp_443066748887998794079 (squarefree_one : Squarefree (1:ℕ)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case32 : Squarefree (10^32+101 : ℕ) := by
  change Squarefree (3*(17*(1960784313725490196078431372551*1)))
  exact (multiply pp_3 (multiply pp_17 (multiply pp_1960784313725490196078431372551 (squarefree_one : Squarefree (1:ℕ)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case33 : Squarefree (10^33+11 : ℕ) := by
  change Squarefree (3*(19*(131*(35227*(1313959*(2893319375216816981*1))))))
  exact (multiply pp_3 (multiply pp_19 (multiply pp_131 (multiply pp_35227 (multiply pp_1313959 (multiply pp_2893319375216816981 (squarefree_one : Squarefree (1:ℕ)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case34 : Squarefree (10^34+110 : ℕ) := by
  change Squarefree (2*(3*(5*(19*(131*(35227*(1313959*(2893319375216816981*1))))))))
  exact (multiply pp_2 (multiply pp_3 (multiply pp_5 (multiply pp_19 (multiply pp_131 (multiply pp_35227 (multiply pp_1313959 (multiply pp_2893319375216816981 (squarefree_one : Squarefree (1:ℕ)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case35 : Squarefree (10^35+11 : ℕ) := by
  change Squarefree (3*(37*(1993*(1692563*(267069860575908397387439*1)))))
  exact (multiply pp_3 (multiply pp_37 (multiply pp_1993 (multiply pp_1692563 (multiply pp_267069860575908397387439 (squarefree_one : Squarefree (1:ℕ)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case36 : Squarefree (10^36+101 : ℕ) := by
  change Squarefree (3*(467*(74077477*(9635531652562169604149513*1))))
  exact (multiply pp_3 (multiply pp_467 (multiply pp_74077477 (multiply pp_9635531652562169604149513 (squarefree_one : Squarefree (1:ℕ)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case37 : Squarefree (10^37+101 : ℕ) := by
  change Squarefree (3*(37*(12459133*(2187746369*(3305158016984186183*1)))))
  exact (multiply pp_3 (multiply pp_37 (multiply pp_12459133 (multiply pp_2187746369 (multiply pp_3305158016984186183 (squarefree_one : Squarefree (1:ℕ)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case38 : Squarefree (10^38+11 : ℕ) := by
  change Squarefree (3*(37*(900900900900900900900900900900900901*1)))
  exact (multiply pp_3 (multiply pp_37 (multiply pp_900900900900900900900900900900900901 (squarefree_one : Squarefree (1:ℕ)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case39 : Squarefree (10^39+110 : ℕ) := by
  change Squarefree (2*(3*(5*(37*(900900900900900900900900900900900901*1)))))
  exact (multiply pp_2 (multiply pp_3 (multiply pp_5 (multiply pp_37 (multiply pp_900900900900900900900900900900900901 (squarefree_one : Squarefree (1:ℕ)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case40 : Squarefree (10^40+101 : ℕ) := by
  change Squarefree (3*(7*(13*(37*(181*(5469618729287237574530392209950221*1))))))
  exact (multiply pp_3 (multiply pp_7 (multiply pp_13 (multiply pp_37 (multiply pp_181 (multiply pp_5469618729287237574530392209950221 (squarefree_one : Squarefree (1:ℕ)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case41 : Squarefree (10^41+101 : ℕ) := by
  change Squarefree (3*(1087*(1277*(24013657047035790194599472612063933*1))))
  exact (multiply pp_3 (multiply pp_1087 (multiply pp_1277 (multiply pp_24013657047035790194599472612063933 (squarefree_one : Squarefree (1:ℕ)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem small (r : ℕ) (lo : 3≤r) (hi : r≤41) :
    Squarefree (10^r+11) ∨ Squarefree (10^r+101) ∨ Squarefree (10^r+110) := by
  interval_cases r
  · exact Or.inl case3
  · exact Or.inl case4
  · exact Or.inl case5
  · exact Or.inl case6
  · exact Or.inl case7
  · exact Or.inl case8
  · exact Or.inl case9
  · exact Or.inl case10
  · exact Or.inr (Or.inl case11)
  · exact Or.inl case12
  · exact Or.inl case13
  · exact Or.inl case14
  · exact Or.inl case15
  · exact Or.inl case16
  · exact Or.inl case17
  · exact Or.inl case18
  · exact Or.inl case19
  · exact Or.inl case20
  · exact Or.inl case21
  · exact Or.inl case22
  · exact Or.inl case23
  · exact Or.inl case24
  · exact Or.inl case25
  · exact Or.inl case26
  · exact Or.inl case27
  · exact Or.inl case28
  · exact Or.inl case29
  · exact Or.inl case30
  · exact Or.inl case31
  · exact Or.inr (Or.inl case32)
  · exact Or.inl case33
  · exact Or.inr (Or.inr case34)
  · exact Or.inl case35
  · exact Or.inr (Or.inl case36)
  · exact Or.inr (Or.inl case37)
  · exact Or.inl case38
  · exact Or.inr (Or.inr case39)
  · exact Or.inr (Or.inl case40)
  · exact Or.inr (Or.inl case41)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_1409 : Nat.Prime 1409 := pratt (w:=11) (a:=3) [2, 2, 2, 2, 2, 2, 2, 11] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_2,pp_2,pp_2,pp_11,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_6199601 : Nat.Prime 6199601 := pratt (w:=23) (a:=3) [2, 2, 2, 2, 5, 5, 11, 1409] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_5,pp_5,pp_11,pp_1409,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_9485389531 : Nat.Prime 9485389531 := pratt (w:=34) (a:=12) [2, 3, 3, 5, 17, 6199601] (by decide) (by decide) ⟨pp_2,pp_3,pp_3,pp_5,pp_17,pp_6199601,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_4019 : Nat.Prime 4019 := pratt (w:=12) (a:=2) [2, 7, 7, 41] (by decide) (by decide) ⟨pp_2,pp_7,pp_7,pp_41,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_635003 : Nat.Prime 635003 := pratt (w:=20) (a:=2) [2, 79, 4019] (by decide) (by decide) ⟨pp_2,pp_79,pp_4019,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_10905541523 : Nat.Prime 10905541523 := pratt (w:=34) (a:=2) [2, 31, 277, 635003] (by decide) (by decide) ⟨pp_2,pp_31,pp_277,pp_635003,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_48246115697753 : Nat.Prime 48246115697753 := pratt (w:=46) (a:=3) [2, 2, 2, 7, 79, 10905541523] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_7,pp_79,pp_10905541523,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_578953388373037 : Nat.Prime 578953388373037 := pratt (w:=50) (a:=2) [2, 2, 3, 48246115697753] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_48246115697753,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pp_1372899602252645570618911751 : Nat.Prime 1372899602252645570618911751 := pratt (w:=91) (a:=11) [2, 5, 5, 5, 9485389531, 578953388373037] (by decide) (by decide) ⟨pp_2,pp_5,pp_5,pp_5,pp_9485389531,pp_578953388373037,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case42 : Squarefree (10^42+101 : ℕ) := by
  change Squarefree (3*(151*(65707*(24470981*(1372899602252645570618911751*1)))))
  exact (multiply pp_3 (multiply pp_151 (multiply pp_65707 (multiply pp_24470981 (multiply pp_1372899602252645570618911751 (squarefree_one : Squarefree (1:ℕ)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
theorem through42 (r : ℕ) (lo : 3≤r) (hi : r≤42) :
    Squarefree (10^r+11) ∨ Squarefree (10^r+101) ∨ Squarefree (10^r+110) := by
  by_cases h : r≤41
  · exact small r lo h
  · have eq : r=42 := by omega
    exact eq ▸ Or.inr (Or.inl case42)

end DecimalSquarefreeFinite

namespace DecimalSquareObstructions

private theorem covers (w b s t p k : ℕ) (hb : b<2^w) (hs : s<2^w)
    (test : (fun (width base stride t p : ℕ) => p.Prime ∧ ((fun (p a w : ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % p) (fun _ previous e => ((if e % 2 = 0 then 1 else a) * (previous (e / 2)) ^ 2) % p) w) (p*p) 10 width base+t)%(p*p)=0 ∧ ((fun (p a w : ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % p) (fun _ previous e => ((if e % 2 = 0 then 1 else a) * (previous (e / 2)) ^ 2) % p) w) (p*p) 10 width stride=1 ∨ (fun (p a w : ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % p) (fun _ previous e => ((if e % 2 = 0 then 1 else a) * (previous (e / 2)) ^ 2) % p) w) (p*p) 10 width base=0)) w b s t p) : ¬Squarefree (10^(b+s*k)+t) := by
  obtain ⟨prime,zero,cycle⟩ := test
  let q := p*p
  have base : (((fun (p a w : ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % p) (fun _ previous e => ((if e % 2 = 0 then 1 else a) * (previous (e / 2)) ^ 2) % p) w) q 10 w b:ℕ):ZMod q)=(10:ZMod q)^b := fastPow_spec q 10 w b hb
  have stride : (((fun (p a w : ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % p) (fun _ previous e => ((if e % 2 = 0 then 1 else a) * (previous (e / 2)) ^ 2) % p) w) q 10 w s:ℕ):ZMod q)=(10:ZMod q)^s := fastPow_spec q 10 w s hs
  have start : (10:ZMod q)^b+(t:ZMod q)=0 := by
    rw [←base,←Nat.cast_add]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero zero)
  have endValue : (10:ZMod q)^(b+s*k)+(t:ZMod q)=0 := by
    rw [pow_add,pow_mul]
    rcases cycle with one|z
    · change (fun (p a w : ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % p) (fun _ previous e => ((if e % 2 = 0 then 1 else a) * (previous (e / 2)) ^ 2) % p) w) q 10 w s=1 at one
      rw [←stride,one]; simpa using start
    · change (fun (p a w : ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % p) (fun _ previous e => ((if e % 2 = 0 then 1 else a) * (previous (e / 2)) ^ 2) % p) w) q 10 w b=0 at z
      rw [←base,z] at start ⊢
      simpa using start
  intro sf
  apply Nat.squarefree_iff_prime_squarefree.mp sf p prime
  apply (ZMod.natCast_eq_zero_iff _ q).mp
  simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] using endValue


set_option maxHeartbeats 0 in
private theorem smallTable : ∀ a ∈ ([(11,37),(101,17),(110,7)] : List (ℕ × ℕ)), (fun (width base stride t p : ℕ) => p.Prime ∧ ((fun (p a w : ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % p) (fun _ previous e => ((if e % 2 = 0 then 1 else a) * (previous (e / 2)) ^ 2) % p) w) (p*p) 10 width base+t)%(p*p)=0 ∧ ((fun (p a w : ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % p) (fun _ previous e => ((if e % 2 = 0 then 1 else a) * (previous (e / 2)) ^ 2) % p) w) (p*p) 10 width stride=1 ∨ (fun (p a w : ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % p) (fun _ previous e => ((if e % 2 = 0 then 1 else a) * (previous (e / 2)) ^ 2) % p) w) (p*p) 10 width base=0)) 18 42080 211344 a.1 a.2 := by decide +kernel

/-- All three early binary decimal candidates fail throughout the same infinite progression. -/
theorem first_obstruction (k : ℕ) :
    let r := 42080+211344*k
    ¬Squarefree (10^r+11) ∧ ¬Squarefree (10^r+101) ∧ ¬Squarefree (10^r+110) := by
  exact ⟨covers 18 42080 211344 11 37 k (by decide) (by decide) (smallTable (11,37) (by decide)),
    covers 18 42080 211344 101 17 k (by decide) (by decide) (smallTable (101,17) (by decide)),
    covers 18 42080 211344 110 7 k (by decide) (by decide) (smallTable (110,7) (by decide))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked : ∀ a ∈ ([(11,37), (101,17), (110,7), (111,179), (112,2), (113,151), (114,59), (115,83), (116,2), (117,19), (118,443), (119,283), (121,13), (131,107), (141,683), (151,2297), (161,3), (171,919), (181,197), (191,149), (211,173), (311,389), (411,23), (511,199), (611,3), (711,367), (811,67), (911,439)] : List (ℕ × ℕ)), (fun (width base stride t p : ℕ) => p.Prime ∧ ((fun (p a w : ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % p) (fun _ previous e => ((if e % 2 = 0 then 1 else a) * (previous (e / 2)) ^ 2) % p) w) (p*p) 10 width base+t)%(p*p)=0 ∧ ((fun (p a w : ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % p) (fun _ previous e => ((if e % 2 = 0 then 1 else a) * (previous (e / 2)) ^ 2) % p) w) (p*p) 10 width stride=1 ∨ (fun (p a w : ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % p) (fun _ previous e => ((if e % 2 = 0 then 1 else a) * (previous (e / 2)) ^ 2) % p) w) (p*p) 10 width base=0)) 245 (29413043858938330235404588381394372033453057793098660514804391302304105280 : ℕ) (34294621783585020499679334675236738375491323461076768042096995675274315600 : ℕ) a.1 a.2 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem suffixes : ∀ t ∈ List.range 1000, 111≤t → 2≤(Nat.digits 10 t).count 1 →
    ∃ a ∈ ([(11,37), (101,17), (110,7), (111,179), (112,2), (113,151), (114,59), (115,83), (116,2), (117,19), (118,443), (119,283), (121,13), (131,107), (141,683), (151,2297), (161,3), (171,919), (181,197), (191,149), (211,173), (311,389), (411,23), (511,199), (611,3), (711,367), (811,67), (911,439)] : List (ℕ × ℕ)), t=a.1 := by decide +kernel

/-- Every early candidate and every competing three-digit suffix fails,
simultaneously for all exponents of this progression. -/
theorem entire_window (k t : ℕ) (ht : t=11 ∨ t=101 ∨ t=110 ∨
    (111≤t ∧ t<1000 ∧ 2≤(Nat.digits 10 t).count 1)) :
    ¬Squarefree (10^((29413043858938330235404588381394372033453057793098660514804391302304105280 : ℕ)+(34294621783585020499679334675236738375491323461076768042096995675274315600 : ℕ)*k)+t) := by
  have witness : ∃ a ∈ ([(11,37), (101,17), (110,7), (111,179), (112,2), (113,151), (114,59), (115,83), (116,2), (117,19), (118,443), (119,283), (121,13), (131,107), (141,683), (151,2297), (161,3), (171,919), (181,197), (191,149), (211,173), (311,389), (411,23), (511,199), (611,3), (711,367), (811,67), (911,439)] : List (ℕ × ℕ)), t=a.1 := by
    rcases ht with rfl|rfl|rfl|⟨low,high,two⟩
    · exact ⟨(11,37),by decide,rfl⟩
    · exact ⟨(101,17),by decide,rfl⟩
    · exact ⟨(110,7),by decide,rfl⟩
    · exact suffixes t (List.mem_range.mpr high) low two
  obtain ⟨a,ha,rfl⟩ := witness
  exact covers 245 (29413043858938330235404588381394372033453057793098660514804391302304105280 : ℕ) (34294621783585020499679334675236738375491323461076768042096995675274315600 : ℕ) a.1 a.2 k (by decide) (by decide) (checked a ha)

end DecimalSquareObstructions

namespace DecimalEarlyFactors
private theorem mod_nine (r : ℕ) : 10^r % 9 = 1 := by
  induction r with
  | zero => decide
  | succ r ih => rw [pow_succ,Nat.mul_mod,ih]

/-- Replacing the final digit 1 by 10 shifts the neighboring exponent. -/
theorem shifted (r : ℕ) (pos : 1≤r) :
    Squarefree (10^(r+1)+110) ↔ Squarefree (10^r+11) := by
  have eq : 10^(r+1)+110=10*(10^r+11) := by rw [pow_succ]; ring
  have cop : Nat.Coprime 10 (10^r+11) := by
    obtain ⟨k,rfl⟩ : ∃ k, r=k+1 := ⟨r-1,by omega⟩
    rw [pow_succ, Nat.add_comm]
    exact (Nat.coprime_add_mul_right_right 10 11 (10^k)).mpr (by decide)
  rw [eq,Nat.squarefree_mul cop]
  simp [show Squarefree (10:ℕ) by decide +kernel]

/-- Neighboring candidates have no common squared prime divisor. -/
theorem incompatible (r p : ℕ) (prime : p.Prime) (a b : ℕ)
    (pair : (a=11 ∧ b=101) ∨ (a=11 ∧ b=110) ∨ (a=101 ∧ b=110))
    (ha : p*p ∣ 10^r+a) (hb : p*p ∣ 10^r+b) : False := by
  have hd := Nat.dvd_sub hb ha
  have bound : p≤9 := by
    have d : 0 < (10^r+b)-(10^r+a) := by rcases pair with h|h|h <;> omega
    have le := Nat.le_of_dvd d hd
    have cap : (10^r+b)-(10^r+a)≤99 := by rcases pair with h|h|h <;> omega
    by_contra! h
    have one := Nat.mul_le_mul h h
    omega
  have h9 := mod_nine r
  have dif : p*p∣90 ∨ p*p∣99 ∨ p*p∣9 := by
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl (by simpa only [Nat.add_sub_add_left] using hd)
    · exact Or.inr (Or.inl (by simpa only [Nat.add_sub_add_left] using hd))
    · exact Or.inr (Or.inr (by simpa only [Nat.add_sub_add_left] using hd))
  have table : ∀ q ∈ List.range 10, q.Prime → (q*q∣90 ∨ q*q∣99 ∨ q*q∣9) → q=3 := by decide +kernel
  have eq := table p (List.mem_range.mpr (by omega)) prime dif
  have ea : a=11 ∨ a=101 := by rcases pair with h|h|h <;> omega
  rw [eq] at ha
  rcases ea with rfl|rfl <;> omega

private theorem powmod (k : ℕ) : 10^(k+2) ≡ 100 [MOD 900] := by
  induction k with
  | zero => decide
  | succ k ih =>
    change 10^((k+2)+1) ≡ 100 [MOD 900]
    rw [pow_succ]
    exact (ih.mul_right 10).trans (by decide)
/-- A square prime witness for any of the three early candidates exceeds five. -/
theorem exceeds_five (r p t : ℕ) (hr : 2≤r) (prime : p.Prime)
    (ht : t=11 ∨ t=101 ∨ t=110) (hd : p*p∣10^r+t) : 5<p := by
  obtain ⟨k,hk⟩ : ∃ k, r=k+2 := ⟨r-2,by omega⟩
  by_contra! bound
  have table : ∀ q ∈ List.range 6, q.Prime → q*q∣900 ∧
      ¬q*q∣111 ∧ ¬q*q∣201 ∧ ¬q*q∣210 := by decide +kernel
  obtain ⟨d,a,b,c⟩ := table p (List.mem_range.mpr (by omega)) prime
  have div := (((show 10^r ≡ 100 [MOD 900] by rw [hk]; exact powmod k).add_right t).dvd_iff d).mp hd
  rcases ht with rfl|rfl|rfl
  · exact a div
  · exact b div
  · exact c div

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem split_suffix (r t : ℕ) (hr : 2≤r) (lo : 111≤t) (hi : t<1000)
    (two : 2≤(Nat.digits 10 t).count 1) (sf : Squarefree (10^r+t)) :
    t ∈ ([111,113,114,115,117,118,119,121,131,141,151,171,181,191,211,311,411,511,711,811,911] : List ℕ) := by
  have table : ∀ t ∈ List.range 1000, 111≤t → 2≤(Nat.digits 10 t).count 1 →
      t ∈ ([111,113,114,115,117,118,119,121,131,141,151,171,181,191,211,311,411,511,711,811,911] : List ℕ) ∨
      4 ∣ 100+t ∨ 9 ∣ 100+t := by decide +kernel
  obtain ⟨k,rfl⟩ : ∃ k, r=k+2 := ⟨r-2,by omega⟩
  have eq := (powmod k).add_right t
  rcases table t (List.mem_range.mpr hi) lo two with good|four|nine
  · exact good
  · exact False.elim (Nat.squarefree_iff_prime_squarefree.mp sf 2 (by decide)
      ((eq.dvd_iff (by decide : 4∣900)).mpr four))
  · exact False.elim (Nat.squarefree_iff_prime_squarefree.mp sf 3 (by decide)
      ((eq.dvd_iff (by decide : 9∣900)).mpr nine))

end DecimalEarlyFactors

/-- After the finite cutoff and the simultaneous 28-suffix progression, it suffices to find
a squared prime above 97 for each surviving suffix that passes trial division through 97. -/
def H1 : Prop := ∀ r t p q s : ℕ, 42<r →
    r%34294621783585020499679334675236738375491323461076768042096995675274315600 ≠
       29413043858938330235404588381394372033453057793098660514804391302304105280 →
    t ∈ ([111,121,131,141,151,171,181,191,211,311,411,511,711,811,911] : List ℕ) →
    p.Prime → q.Prime → s.Prime → 5<p → 5<q → 5<s → p≠q → p≠s → q≠s →
    p*p ∣ 10^r+11 → q*q ∣ 10^r+101 → s*s ∣ 10^r+110 →
    (∀ v : ℕ, v.Prime → v≤97 → ¬v*v∣10^r+t) →
    ∃ v : ℕ, v.Prime ∧ 97<v ∧ v*v∣10^r+t

/- The other surviving suffixes all lie strictly between 112 and 120. -/
def H2 : Prop := ∀ r t p q s : ℕ, 42<r →
    r%34294621783585020499679334675236738375491323461076768042096995675274315600 ≠
       29413043858938330235404588381394372033453057793098660514804391302304105280 →
    t ∈ ([113,114,115,117,118,119] : List ℕ) →
    p.Prime → q.Prime → s.Prime → 5<p → 5<q → 5<s → p≠q → p≠s → q≠s →
    p*p ∣ 10^r+11 → q*q ∣ 10^r+101 → s*s ∣ 10^r+110 →
    (∀ v : ℕ, v.Prime → v≤97 → ¬v*v∣10^r+t) →
    ∃ v : ℕ, v.Prime ∧ 97<v ∧ v*v∣10^r+t

theorem main : H1 → H2 → OMA.R_oeis_a086818_R1.H1 := by
  intro left right r hr h11 h101 h110 t lo hi two sf
  have large : 42<r := by
    by_contra! small
    exact (DecimalSquarefreeFinite.through42 r hr small).elim h11 (fun d => d.elim h101 h110)
  have ex (a : ℕ) (h : ¬Squarefree (10^r+a)) : ∃ p : ℕ, p.Prime ∧ p*p∣10^r+a := by
    by_contra! no
    exact h (Nat.squarefree_iff_prime_squarefree.mpr no)
  obtain ⟨p,pp,hp⟩ := ex 11 h11
  obtain ⟨q,qq,hq⟩ := ex 101 h101
  obtain ⟨s,ss,hs⟩ := ex 110 h110
  have outside : r % (34294621783585020499679334675236738375491323461076768042096995675274315600 : ℕ) ≠ (29413043858938330235404588381394372033453057793098660514804391302304105280 : ℕ) := by
    intro eq
    have split := Nat.mod_add_div r (34294621783585020499679334675236738375491323461076768042096995675274315600 : ℕ)
    rw [eq] at split
    apply DecimalSquareObstructions.entire_window (r/(34294621783585020499679334675236738375491323461076768042096995675274315600 : ℕ)) t
      (Or.inr (Or.inr (Or.inr ⟨lo,hi,two⟩)))
    rwa [split]
  have sep := DecimalEarlyFactors.incompatible r
  have big := DecimalEarlyFactors.exceeds_five r
  have which := DecimalEarlyFactors.split_suffix r t (by omega) lo hi two sf
  have membership : t ∈ ([111,121,131,141,151,171,181,191,211,311,411,511,711,811,911] : List ℕ) ∨ t ∈ ([113,114,115,117,118,119] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at which ⊢
    tauto
  have h := membership.elim (fun h => left r t p q s large outside h)
    (fun h => right r t p q s large outside h)
  obtain ⟨v,vp,_,vd⟩ := h
    pp qq ss (big p 11 (by omega) pp (by simp) hp) (big q 101 (by omega) qq (by simp) hq)
    (big s 110 (by omega) ss (by simp) hs)
    (fun e => sep p pp 11 101 (by simp) hp (e ▸ hq))
    (fun e => sep p pp 11 110 (by simp) hp (e ▸ hs))
    (fun e => sep q qq 101 110 (by simp) hq (e ▸ hs))
    hp hq hs (fun v vp _ => Nat.squarefree_iff_prime_squarefree.mp sf v vp)
  exact Nat.squarefree_iff_prime_squarefree.mp sf v vp vd

end OMA.R_oeis_a086818_R1_H1_R1
