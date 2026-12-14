import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R2
import Mathlib.Tactic

/-! The balance-factor lemmas are from @adammcarter's merged R1.H2.R1.
Each finite certificate is evaluated by the Lean kernel. -/
namespace BalanceFactors
theorem S_mem {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

theorem S_sq {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ (m + 1) * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

-- Every odd prime c outside N has exactly one source on the left of (E).
theorem facts {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ 2 ^ m + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * ((2 ^ m + 1) * ∏ p ∈ P, (p + 1)) = (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact S_sq hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left
      (2 ^ m + 1)
    rwa [← mul_assoc] at h

theorem exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have : (N.minFac * k) % 3 = 2 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩

end BalanceFactors
namespace SmallSquare
open BalanceFactors

structure Balance (z e a : ℕ) (S : Finset ℕ) : Prop where
  prime : z.Prime
  simple : ∀ p∈S,p.Prime ∧ p≠2
  outside : ∀ p∈S,¬p∣2^a*z^e
  eqn : (2^a+1)*(z^e+1)*∏ p∈S,(p+1)=2^(a+1)*z^e*∏ p∈S,p

def primal (n : ℕ) : Bool :=
  decide (2≤n) && (List.range (n.sqrt+1)).all (fun m => decide (m<2 ∨ ¬m∣n))

theorem primal_sound {n : ℕ} (ok : primal n=true) : n.Prime := by
  obtain ⟨lim,checks⟩ := Bool.and_eq_true_iff.mp ok
  refine Nat.prime_def_le_sqrt.mpr ⟨of_decide_eq_true lim,?_⟩
  intro m lo hi
  have chk := List.all_eq_true.mp checks m (List.mem_range.mpr (Nat.lt_succ_of_le hi))
  exact (of_decide_eq_true chk).resolve_left (by omega)

def trace (z c b : ℕ) : List ℕ → Bool
  | [] => true
  | p::ps => trace z c b ps &&
      (primal p && decide (p≠2 ∧ p≠z ∧ (p∣c ∨ p∣b ∨ ∃ t∈ps,p∣t+1)))

def collision (z c b q : ℕ) (ps : List ℕ) : Bool :=
  trace z c b ps && (primal q && decide (q≠2 ∧ q≠z ∧
    q*q∣b*c*∏ t∈ps.toFinset,(t+1)))

variable {z e a c b : ℕ} {S : Finset ℕ} (h : Balance z e a S)
include h

theorem support : ∀ p : ℕ,p.Prime → p∣z^e → p∈({z}:Finset ℕ) := fun p hp dv =>
  Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hp h.prime).mp (hp.dvd_of_dvd_pow dv))

theorem trace_sound (cs : c∣z^e+1) (bs : b∣2^a+1) {ps : List ℕ} (ht : trace z c b ps=true) :
    ∀ p∈ps,p∈S := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨ok,last⟩ := Bool.and_eq_true_iff.mp ht
    obtain ⟨prime,other⟩ := Bool.and_eq_true_iff.mp last
    have pp := primal_sound prime
    obtain ⟨p2,pz,source⟩ := of_decide_eq_true other
    have closed := ih ok
    have step : p∈S := by
      obtain ⟨child,binary,_,_,_,_,core,_⟩ := facts h.simple (support h) h.eqn
      rcases source with root|root|⟨t,tm,dv⟩
      · exact core p pp p2 (by simpa using pz) (root.trans cs)
      · exact binary p pp p2 (by simpa using pz) (root.trans bs)
      · exact child p pp p2 (by simpa using pz) t (closed t tm) dv
    intro t mem
    rcases List.mem_cons.mp mem with rfl|tm
    · exact step
    · exact closed t tm

theorem collision_false (cs : c∣z^e+1) (bs : b∣2^a+1) {q : ℕ} {ps : List ℕ}
    (proof : collision z c b q ps=true) : False := by
  obtain ⟨tr,last⟩ := Bool.and_eq_true_iff.mp proof
  obtain ⟨prime,other⟩ := Bool.and_eq_true_iff.mp last
  have qp := primal_sound prime
  obtain ⟨q2,qz,div⟩ := of_decide_eq_true other
  have sub : ps.toFinset⊆S := fun t tm => trace_sound h cs bs tr t (List.mem_toFinset.mp tm)
  have fac := Finset.prod_dvd_prod_of_subset _ _ (fun t : ℕ => t+1) sub
  exact S_sq h.simple (support h) h.eqn qp q2 (by simpa using qz)
    (div.trans (mul_dvd_mul (mul_dvd_mul bs cs) fac))

end SmallSquare

namespace SmallSquare
def lastBases : List ℕ := [5,11,181]
def anchored : List ℕ := [31,139,179,199,271,349,499,1439]
def coreRow : ℕ → ℕ × List ℕ
  | 7 => (5,[])
  | 13 => (3,[5,17])
  | 17 => (3,[5,29])
  | 19 => (7,[13,181])
  | 23 => (3,[5,53])
  | 29 => (3,[53,211,421])
  | 37 => (3,[5,23,137])
  | 41 => (3,[5,29])
  | 43 => (5,[19,37])
  | 47 => (3,[5,17])
  | 53 => (3,[5,47,281])
  | 59 => (3,[17,67,1741])
  | 61 => (7,[1861])
  | 67 => (3,[5,449])
  | 71 => (7,[13,97,2521])
  | 73 => (3,[5,41])
  | 79 => (7,[223,3121])
  | 83 => (3,[5,53])
  | 89 => (3,[17,233])
  | 97 => (3,[5,79,157,941])
  | 101 => (3,[5,11,29,2551,5101])
  | 103 => (3,[5,59,1061])
  | 107 => (3,[5,23,229])
  | 109 => (3,[5,23,229,457])
  | 113 => (3,[5,71,1277])
  | 127 => (3,[5,269,1613])
  | 131 => (7,[307,613,8581])
  | 137 => (3,[5,79,157,313,1877])
  | 149 => (3,[5,11,17,109,653])
  | 151 => (3,[5,11,439,877])
  | 157 => (3,[5,17,29])
  | 163 => (3,[5,19,37,443,2657])
  | 167 => (3,[5,2789])
  | 173 => (3,[5,19,37,41,73])
  | 191 => (3,[5,17,19,29,37])
  | 193 => (3,[5,149])
  | 197 => (3,[5,647,3881])
  | 211 => (3,[5,11,19,113,197])
  | 223 => (3,[5,83,829,4973])
  | 227 => (3,[5,11,43,859,5153])
  | 229 => (3,[5,17,101,1009,2017])
  | 233 => (3,[5,89])
  | 239 => (13,[])
  | 241 => (3,[5,11,19,43,113,257])
  | 251 => (3,[5,11,17,109])
  | 257 => (3,[5,83,331,661,1321])
  | 263 => (3,[5,17,577,1153,6917])
  | 269 => (3,[11,17,373])
  | 277 => (3,[5,1279,7673])
  | 281 => (7,[13,3037])
  | 283 => (3,[5,89,8009])
  | 293 => (3,[5,17,101])
  | 307 => (3,[5,29])
  | 311 => (3,[5,23,59,137,353])
  | 313 => (3,[5,17,101])
  | 317 => (3,[5,11,43,773])
  | 331 => (3,[5,29,1889])
  | 337 => (3,[5,41,139,277])
  | 347 => (3,[5,12041])
  | 353 => (3,[5,17,23,367,733])
  | 359 => (3,[5,17,19,37,67,4957])
  | 367 => (3,[5,449,13469])
  | 373 => (3,[5,11,43,773,13913])
  | 379 => (3,[17,67,35911,71821])
  | 383 => (3,[5,41,163,14669])
  | 389 => (3,[5,29,2609])
  | 397 => (3,[5,19,37,71,15761])
  | 401 => (3,[5,19,37,41,53])
  | 409 => (3,[5,23,1609,3217,83641])
  | 419 => (3,[17,41,2141])
  | 421 => (3,[17,67,401])
  | 431 => (3,[53,293,317])
  | 433 => (3,[5,18749])
  | 439 => (3,[5,29,173,557])
  | 443 => (5,[79,157])
  | 449 => (7,[13,139,277,3877,100801])
  | 457 => (3,[5,11,19,2089,4177])
  | 461 => (3,[17,67,106261])
  | 463 => (3,[5,17])
  | 467 => (3,[5,19,113])
  | 479 => (3,[5,11,43,89,1289])
  | 487 => (3,[5,19,37,107,641])
  | 491 => (3,[5,149,809])
  | 503 => (3,[5,19,37,4217,25301])
  | 509 => (3,[11,47,281,461])
  | 521 => (3,[5,11,43,79,859,135721])
  | 523 => (3,[5,17,23,1609])
  | 541 => (7,[13,433,11257])
  | 547 => (3,[5,11,29,43,4987,29921])
  | 557 => (3,[5,17,19,37,73])
  | 563 => (3,[5,23,29,137,547,1093])
  | 569 => (3,[11,17,373,161881])
  | 571 => (3,[5,19,29,37,2203,163021])
  | 577 => (3,[5,11,197])
  | 587 => (3,[5,359,5743,34457])
  | 593 => (3,[5,17,271,541])
  | 599 => (3,[5,17,29,173])
  | 601 => (3,[5,17,79,157,313,577])
  | 607 => (3,[5,11,17,67,7369])
  | 613 => (3,[5,53,71,709])
  | 617 => (3,[5,47,38069])
  | 619 => (3,[5,11,17,67,7369,14737])
  | 631 => (13,[199081])
  | 641 => (5,[19,37,139,739,205441])
  | 643 => (3,[5,23,827,8269])
  | 647 => (3,[5,19,37,41,73,1021])
  | 653 => (3,[5,23,42641])
  | 659 => (3,[11,17,53,241])
  | 661 => (3,[5,19,23,5749,218461])
  | 673 => (3,[5,19,151,7549,45293])
  | 677 => (3,[5,191,7639,45833])
  | 683 => (3,[5,311,46649])
  | 691 => (7,[97,193])
  | 701 => (3,[5,17,149])
  | 709 => (3,[5,11,19,37,43,79,6793])
  | 719 => (3,[17,53,271,4877])
  | 727 => (3,[5,17,311,3109])
  | 733 => (3,[5,53,4133])
  | 739 => (3,[5,11,29,107,136531,273061])
  | 743 => (5,[])
  | 751 => (3,[5,1259,20143,282001])
  | 757 => (5,[19,37,73,79,157])
  | 761 => (3,[17,167,17033])
  | 769 => (3,[17,17393])
  | 773 => (3,[5,23,59753])
  | 787 => (3,[5,11,43,241,257])
  | 797 => (3,[5,59,353,3529,63521])
  | 809 => (3,[5,11,23,229,1429])
  | 811 => (3,[41,617])
  | 821 => (7,[13,181,337021])
  | 823 => (3,[5,53,71,67733])
  | 827 => (3,[5,11,439,877,5261])
  | 829 => (3,[5,17,29,41])
  | 839 => (3,[5,11,17,19,109,3229])
  | 853 => (3,[5,29])
  | 857 => (5,[19,37,199,397])
  | 859 => (3,[5,23,137,449,2693])
  | 863 => (3,[5,17])
  | 877 => (3,[5,107,1069,2137,4273,76913])
  | 881 => (3,[5,11,19,37,43,3181,388081])
  | 883 => (3,[5,19,23,113,77969])
  | 887 => (3,[5,23,29,59,2713])
  | 907 => (5,[19,16453])
  | 911 => (3,[5,29,41,349])
  | 919 => (3,[5,17,19,37,101,113])
  | 929 => (3,[11,593,2371,431521])
  | 937 => (3,[5,17,271,14633,87797])
  | 941 => (3,[5,11,131,17029,34057])
  | 947 => (3,[5,17,19,37,101,14947,89681])
  | 953 => (3,[5,29,15137,90821])
  | 967 => (3,[5,11,109,7193])
  | 971 => (3,[5,11,19,197,2393])
  | 977 => (3,[5,17,53,1801])
  | 983 => (3,[5,59,7433])
  | 991 => (3,[5,11,47,109,653,61381,122761,245521,491041])
  | 997 => (3,[5,11,19,109,16567,99401])
  | 1009 => (5,[1399,2797,39157])
  | 1013 => (3,[5,17,89,577,1153])
  | 1019 => (3,[5,11,19,263,1051,39937])
  | 1021 => (3,[11,17,233,373,2237])
  | 1031 => (3,[5,19,113,9491,37963,531481])
  | 1033 => (3,[5,11,17,19,37,43,73,6277])
  | 1039 => (3,[5,11,19,37,43,73,3697,539761])
  | 1049 => (3,[5,19,29,37,73,3769,7537])
  | 1051 => (3,[5,863,34519,276151,552301])
  | 1061 => (3,[5,29,83,1493])
  | 1063 => (3,[5,17,19,37,509,112997])
  | 1069 => (3,[5,11,29,2551,20407,40813,571381])
  | 1087 => (3,[5,149])
  | 1091 => (3,[17,883,595141])
  | 1093 => (3,[5,23,919,23893])
  | 1097 => (3,[5,9257])
  | 1103 => (3,[5,47,751,121661])
  | 1109 => (3,[11,17,593])
  | 1117 => (3,[5,4159,124769])
  | 1123 => (3,[5,11,89,109])
  | 1129 => (3,[5,19,599,45523,637321])
  | 1151 => (5,[19,37,73,349,662401])
  | 1153 => (3,[5,19,37,599,3593])
  | 1163 => (3,[5,47,1409,22543,135257])
  | 1171 => (3,[5,29,47,521,48973,685621])
  | 1181 => (3,[5,11,23,109,229,457,697381])
  | 1187 => (3,[5,19,23,37,73,1021,140897])
  | 1193 => (3,[5,19,37,73,5693])
  | 1201 => (3,[5,11,29,1913])
  | 1213 => (3,[5,23,137,179,147137])
  | 1217 => (3,[5,53,211,11393])
  | 1223 => (3,[5,11,17,67,373,401])
  | 1229 => (3,[11,41,43,163,773,977])
  | 1231 => (3,[5,19,37,1553,6211,12421])
  | 1237 => (3,[5,17,23,643,9001])
  | 1249 => (3,[11,53,14717])
  | 1259 => (3,[5,19,29,911,27329])
  | 1277 => (3,[5,29,79,157,313,521])
  | 1279 => (3,[17,617,3701])
  | 1283 => (3,[5,71,283,1697])
  | 1289 => (3,[5,11,19,37,109,22453])
  | 1291 => (3,[5,11,19,29,37,73,173,4817])
  | 1297 => (3,[5,19,113,149,1129])
  | 1301 => (3,[5,11,19,37,43,89,257])
  | 1303 => (3,[5,17,41,101])
  | 1307 => (3,[5,17,67,6833])
  | 1319 => (3,[5,17,19,509,1709])
  | 1321 => (3,[41,1637])
  | 1327 => (3,[5,11,43,293,601])
  | 1361 => (3,[5,11,29,571,811,926161])
  | 1367 => (3,[5,89,6229,186869])
  | 1373 => (3,[5,17])
  | 1381 => (3,[5,11,17,9349,56093])
  | 1399 => (3,[5,19,71,283,75277])
  | 1409 => (3,[5,11,29,439,2633])
  | 1423 => (3,[5,33749,202493])
  | 1427 => (3,[5,19,269,379,757])
  | 1429 => (7,[13,181,5641])
  | 1433 => (3,[5,19,29,37,73])
  | 1447 => (3,[5,349,17449,34897,209381])
  | 1451 => (3,[5,89,6229])
  | 1453 => (3,[5,17,577,3461])
  | 1459 => (5,[19,37,379,757,1064341])
  | 1471 => (3,[5,19,53,317,569,3413])
  | 1481 => (3,[5,23,229,479,4789])
  | 1483 => (3,[5,17,761])
  | 1487 => (3,[5,19,37,73,233])
  | 1489 => (7,[13,1108561])
  | 1493 => (3,[5,11,41,109,409])
  | 1499 => (3,[17,41,18121,1123501])
  | 1511 => (3,[5,19,29,37,15427,30853])
  | 1523 => (3,[5,11,19,37,6269])
  | 1531 => (3,[5,23,11959,1171981])
  | 1543 => (3,[5,17,467,2801])
  | 1549 => (3,[5,17,29,41,101,1009])
  | 1553 => (3,[5,557])
  | 1559 => (3,[5,11,109,11149])
  | 1567 => (3,[5,19,41,53,113])
  | 1571 => (3,[17,41,163,271,541,2281])
  | _ => (0,[])

def oddRow : ℕ → ℕ × List ℕ
  | 31 => (3,[5,19,37])
  | 139 => (3,[5,19,151,4831,9661])
  | 179 => (3,[5,19,37])
  | 199 => (3,[5,619,4951,9901,19801])
  | 271 => (3,[11,43,36721])
  | 349 => (3,[5,19,37,60901])
  | 499 => (3,[5,79,157])
  | 1439 => (3,[5,19,1063,1035361])
  | _ => (0,[])

def twoRow : ℕ → ℕ × List ℕ
  | 31 => (5,[19,37])
  | 139 => (5,[19,151,4831,9661])
  | 179 => (5,[19,37])
  | 199 => (5,[619,4951,9901,19801])
  | 271 => (3,[5,11,43,36721])
  | 349 => (5,[19,37,60901])
  | 499 => (5,[79,157])
  | 1439 => (5,[19,1063,1035361])
  | _ => (0,[])

def goodAt (z : ℕ) : Prop :=
  5≤z → z.Prime → z∉lastBases → z∉anchored →
    collision z (z^2+1) 1 (coreRow z).1 (coreRow z).2=true

instance (z : ℕ) : Decidable (goodAt z) := by unfold goodAt; infer_instance

def goodBlock (b : ℕ) : Prop := ∀ i : Fin 16,goodAt (16*b+i)
instance (b : ℕ) : Decidable (goodBlock b) := by unfold goodBlock; infer_instance
end SmallSquare

namespace SmallSquare
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_0 : goodBlock 0 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_1 : goodBlock 1 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_2 : goodBlock 2 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_3 : goodBlock 3 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_4 : goodBlock 4 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_5 : goodBlock 5 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_6 : goodBlock 6 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_7 : goodBlock 7 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_8 : goodBlock 8 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_9 : goodBlock 9 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_10 : goodBlock 10 := by decide +kernel
end SmallSquare

namespace SmallSquare
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_11 : goodBlock 11 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_12 : goodBlock 12 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_13 : goodBlock 13 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_14 : goodBlock 14 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_15 : goodBlock 15 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_16 : goodBlock 16 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_17 : goodBlock 17 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_18 : goodBlock 18 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_19 : goodBlock 19 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_20 : goodBlock 20 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_21 : goodBlock 21 := by decide +kernel
end SmallSquare

namespace SmallSquare
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_22 : goodBlock 22 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_23 : goodBlock 23 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_24 : goodBlock 24 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_25 : goodBlock 25 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_26 : goodBlock 26 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_27 : goodBlock 27 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_28 : goodBlock 28 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_29 : goodBlock 29 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_30 : goodBlock 30 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_31 : goodBlock 31 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_32 : goodBlock 32 := by decide +kernel
end SmallSquare

namespace SmallSquare
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_33 : goodBlock 33 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_34 : goodBlock 34 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_35 : goodBlock 35 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_36 : goodBlock 36 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_37 : goodBlock 37 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_38 : goodBlock 38 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_39 : goodBlock 39 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_40 : goodBlock 40 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_41 : goodBlock 41 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_42 : goodBlock 42 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_43 : goodBlock 43 := by decide +kernel
end SmallSquare

namespace SmallSquare
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_44 : goodBlock 44 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_45 : goodBlock 45 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_46 : goodBlock 46 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_47 : goodBlock 47 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_48 : goodBlock 48 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_49 : goodBlock 49 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_50 : goodBlock 50 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_51 : goodBlock 51 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_52 : goodBlock 52 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_53 : goodBlock 53 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_54 : goodBlock 54 := by decide +kernel
end SmallSquare

namespace SmallSquare
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_55 : goodBlock 55 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_56 : goodBlock 56 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_57 : goodBlock 57 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_58 : goodBlock 58 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_59 : goodBlock 59 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_60 : goodBlock 60 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_61 : goodBlock 61 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_62 : goodBlock 62 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_63 : goodBlock 63 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_64 : goodBlock 64 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_65 : goodBlock 65 := by decide +kernel
end SmallSquare

namespace SmallSquare
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_66 : goodBlock 66 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_67 : goodBlock 67 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_68 : goodBlock 68 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_69 : goodBlock 69 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_70 : goodBlock 70 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_71 : goodBlock 71 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_72 : goodBlock 72 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_73 : goodBlock 73 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_74 : goodBlock 74 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_75 : goodBlock 75 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_76 : goodBlock 76 := by decide +kernel
end SmallSquare

namespace SmallSquare
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_77 : goodBlock 77 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_78 : goodBlock 78 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_79 : goodBlock 79 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_80 : goodBlock 80 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_81 : goodBlock 81 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_82 : goodBlock 82 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_83 : goodBlock 83 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_84 : goodBlock 84 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_85 : goodBlock 85 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_86 : goodBlock 86 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_87 : goodBlock 87 := by decide +kernel
end SmallSquare

namespace SmallSquare
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_88 : goodBlock 88 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_89 : goodBlock 89 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_90 : goodBlock 90 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_91 : goodBlock 91 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_92 : goodBlock 92 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_93 : goodBlock 93 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_94 : goodBlock 94 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_95 : goodBlock 95 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_96 : goodBlock 96 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_97 : goodBlock 97 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cert_98 : ∀ i : Fin 16,16*98+i.val<1577 → goodAt (16*98+i.val) := by decide +kernel
end SmallSquare

namespace SmallSquare
set_option maxHeartbeats 0 in
theorem all_blocks (b : Fin 99) : ∀ i : Fin 16,16*b.val+i.val<1577 → goodAt (16*b.val+i.val) := by
  fin_cases b
  · exact fun i _ => cert_0 i
  · exact fun i _ => cert_1 i
  · exact fun i _ => cert_2 i
  · exact fun i _ => cert_3 i
  · exact fun i _ => cert_4 i
  · exact fun i _ => cert_5 i
  · exact fun i _ => cert_6 i
  · exact fun i _ => cert_7 i
  · exact fun i _ => cert_8 i
  · exact fun i _ => cert_9 i
  · exact fun i _ => cert_10 i
  · exact fun i _ => cert_11 i
  · exact fun i _ => cert_12 i
  · exact fun i _ => cert_13 i
  · exact fun i _ => cert_14 i
  · exact fun i _ => cert_15 i
  · exact fun i _ => cert_16 i
  · exact fun i _ => cert_17 i
  · exact fun i _ => cert_18 i
  · exact fun i _ => cert_19 i
  · exact fun i _ => cert_20 i
  · exact fun i _ => cert_21 i
  · exact fun i _ => cert_22 i
  · exact fun i _ => cert_23 i
  · exact fun i _ => cert_24 i
  · exact fun i _ => cert_25 i
  · exact fun i _ => cert_26 i
  · exact fun i _ => cert_27 i
  · exact fun i _ => cert_28 i
  · exact fun i _ => cert_29 i
  · exact fun i _ => cert_30 i
  · exact fun i _ => cert_31 i
  · exact fun i _ => cert_32 i
  · exact fun i _ => cert_33 i
  · exact fun i _ => cert_34 i
  · exact fun i _ => cert_35 i
  · exact fun i _ => cert_36 i
  · exact fun i _ => cert_37 i
  · exact fun i _ => cert_38 i
  · exact fun i _ => cert_39 i
  · exact fun i _ => cert_40 i
  · exact fun i _ => cert_41 i
  · exact fun i _ => cert_42 i
  · exact fun i _ => cert_43 i
  · exact fun i _ => cert_44 i
  · exact fun i _ => cert_45 i
  · exact fun i _ => cert_46 i
  · exact fun i _ => cert_47 i
  · exact fun i _ => cert_48 i
  · exact fun i _ => cert_49 i
  · exact fun i _ => cert_50 i
  · exact fun i _ => cert_51 i
  · exact fun i _ => cert_52 i
  · exact fun i _ => cert_53 i
  · exact fun i _ => cert_54 i
  · exact fun i _ => cert_55 i
  · exact fun i _ => cert_56 i
  · exact fun i _ => cert_57 i
  · exact fun i _ => cert_58 i
  · exact fun i _ => cert_59 i
  · exact fun i _ => cert_60 i
  · exact fun i _ => cert_61 i
  · exact fun i _ => cert_62 i
  · exact fun i _ => cert_63 i
  · exact fun i _ => cert_64 i
  · exact fun i _ => cert_65 i
  · exact fun i _ => cert_66 i
  · exact fun i _ => cert_67 i
  · exact fun i _ => cert_68 i
  · exact fun i _ => cert_69 i
  · exact fun i _ => cert_70 i
  · exact fun i _ => cert_71 i
  · exact fun i _ => cert_72 i
  · exact fun i _ => cert_73 i
  · exact fun i _ => cert_74 i
  · exact fun i _ => cert_75 i
  · exact fun i _ => cert_76 i
  · exact fun i _ => cert_77 i
  · exact fun i _ => cert_78 i
  · exact fun i _ => cert_79 i
  · exact fun i _ => cert_80 i
  · exact fun i _ => cert_81 i
  · exact fun i _ => cert_82 i
  · exact fun i _ => cert_83 i
  · exact fun i _ => cert_84 i
  · exact fun i _ => cert_85 i
  · exact fun i _ => cert_86 i
  · exact fun i _ => cert_87 i
  · exact fun i _ => cert_88 i
  · exact fun i _ => cert_89 i
  · exact fun i _ => cert_90 i
  · exact fun i _ => cert_91 i
  · exact fun i _ => cert_92 i
  · exact fun i _ => cert_93 i
  · exact fun i _ => cert_94 i
  · exact fun i _ => cert_95 i
  · exact fun i _ => cert_96 i
  · exact fun i _ => cert_97 i
  · exact cert_98
theorem core_certs (z : Fin 1577) : goodAt z := by
  have bound := z.isLt
  have block := all_blocks ⟨z.val/16,by omega⟩ ⟨z.val%16,by omega⟩ (by dsimp only; omega)
  change goodAt (16*(z.val/16)+z.val%16) at block
  rwa [show 16*(z.val/16)+z.val%16=z.val by omega] at block

theorem odd_certs : ∀ z∈anchored,collision z (z^2+1) 3 (oddRow z).1 (oddRow z).2=true := by decide +kernel
theorem two_certs : ∀ z∈anchored,collision z (z^2+1) 5 (twoRow z).1 (twoRow z).2=true := by decide +kernel

def owner (z : ℕ) : ℕ := if z=271 then 11 else 5
def ownerPath : ℕ → List ℕ
  | 31 => [5,19,37]
  | 139 => [5,19,151,4831,9661]
  | 179 => [5,19,37]
  | 199 => [5,619,4951,9901,19801]
  | 271 => [11,43,36721]
  | 349 => [5,19,37,60901]
  | 499 => [5,79,157]
  | 1439 => [5,19,1063,1035361]
  | _ => []

theorem owner_certs : ∀ z∈anchored,trace z (z^2+1) 1 (ownerPath z)=true ∧
    owner z∈ownerPath z ∧ 3∣owner z+1 ∧ z≠3 := by decide +kernel

def oddPeriod (p : ℕ) : ℕ := if p=5 then 1 else (p-1)/2
theorem root_certs : ∀ z∈anchored, z%3=2 → Odd (oddPeriod z) ∧ (16:ZMod z)^(oddPeriod z)=1 := by decide +kernel
theorem end_certs : ∀ z∈anchored, Odd (oddPeriod (owner z)) ∧ (16:ZMod (owner z))^(oddPeriod (owner z))=1 ∧ 2<owner z := by decide +kernel

end SmallSquare

namespace SmallSquare
open BalanceFactors

private theorem no_seed {p t a : ℕ} (ph : 2<p) (odd : Odd t) (period : (16:ZMod p)^t=1)
    (four : a%4=0) : ¬p∣2^a+1 := by
  intro div
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr div
  push_cast at zero
  have eq : a=4*(a/4) := by omega
  rw [eq,pow_mul,show (2:ZMod p)^4=16 by ring] at zero
  have neg : (16:ZMod p)^(a/4) = -1 := eq_neg_of_add_eq_zero_left zero
  have endp : ((16:ZMod p)^(a/4))^t=1 := by rw [←pow_mul,mul_comm,pow_mul,period,one_pow]
  rw [neg,odd.neg_one_pow] at endp
  have two : (2:ZMod p)=0 := by linear_combination -endp
  have pd : p∣2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using two)
  have := Nat.le_of_dvd (by decide : 0<2) pd
  omega

theorem only_three_bases {a z : ℕ} {S : Finset ℕ} (h : Balance z 2 a S)
    (lo : 5≤z) (hi : z<1577) (ap : 0<a) : z∈lastBases := by
  by_contra absent
  by_cases anchor : z∈anchored
  · obtain ⟨ok,rpath,three,z3⟩ := owner_certs z anchor
    have rs := trace_sound h (dvd_refl _) (one_dvd _) ok _ rpath
    have s3 : ¬3∈({z}:Finset ℕ) := by simpa [eq_comm] using z3
    by_cases eo : Odd a
    · have seed : 3∣2^a+1 := by simpa only [one_pow] using eo.nat_add_dvd_pow_add_pow 2 1
      exact collision_false h (dvd_refl _) seed (odd_certs z anchor)
    have even := Nat.not_odd_iff_even.mp eo
    obtain ⟨k,ek⟩ := even
    by_cases ko : Odd k
    · have seed : 5∣2^a+1 := by
        have form : a=2*k := by omega
        rw [form,pow_mul,show (2:ℕ)^2=4 by decide]
        have div := ko.nat_add_dvd_pow_add_pow 4 1
        norm_num at div
        exact div
      exact collision_false h (dvd_refl _) seed (two_certs z anchor)
    have four : a%4=0 := by have := Nat.not_odd_iff_even.mp ko; obtain ⟨i,ii⟩ := this; omega
    have cls : (2^a+1)%3=2 := by
      rw [show a=2*k by omega,pow_mul,Nat.add_mod,Nat.pow_mod]
      norm_num
    obtain ⟨q,qp,hit,qm⟩ := exists_prime_mod3 _ cls
    have q2 : q≠2 := fun eq => (by decide : ¬2∣1)
      ((Nat.dvd_add_right (dvd_pow_self 2 ap.ne')).mp (eq ▸ hit))
    by_cases qz : q=z
    · subst q
      obtain ⟨od,period⟩ := root_certs z anchor qm
      exact no_seed (by omega) od period four hit
    have fact := facts h.simple (support h) h.eqn
    have qs := fact.2.1 q qp q2 (by simpa using qz) hit
    have qr := fact.2.2.1 3 Nat.prime_three (by decide) s3 q qs (owner z) rs (by omega) three
    obtain ⟨od,period,big⟩ := end_certs z anchor
    exact no_seed big od period four (qr ▸ hit)
  · exact collision_false h (dvd_refl _) (one_dvd _)
      (core_certs ⟨z,hi⟩ lo h.prime absent anchor)

end SmallSquare
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R2.H1 := by
  intro z a S zp lo hi age simple out eq
  have h : SmallSquare.Balance z 2 a S := ⟨zp,simple,out,eq⟩
  simpa [SmallSquare.lastBases] using SmallSquare.only_three_bases h lo hi (by omega)
