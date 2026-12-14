import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1
import Mathlib.NumberTheory.LucasPrimality

/-!
# Prime support and exponent phases for a single factor 43

The product rules out 43 in the binary source. It instead has a unique
ordinary supplier. The first possible suppliers, the surviving two-adic
phases and the resulting prime-power index are certified below. In the
773 case the support contains exactly one of 23 and 31, and the next
supplier is at least 4637.

The certificate method for large primes comes from ElevenPratt. The
successor forest and the one-3 mass bound build on the accepted #48327
parent, including's initial saturation argument. The Fermat
prime factors are also listed at https://www.fermatsearch.org/factors/faclist.php .
-/

/-
# Dyadic exponent alternatives for the repeated-3 branch with supplier 43

From the normalized product with coefficient 3^8·43, only the exponent phases
odd, eight modulo sixteen, and zero modulo 2^20 survive. The proof uses
explicit divisors of Fermat numbers F7 through F19. Each prime certificate,
modular-power computation, and successor path is checked in the kernel.
The Fermat factors are listed by the FermatSearch project at
https://www.fermatsearch.org/factors/faclist.php . The binary Lucas verifier
is adapted from the project's ElevenPratt certificate method.

The same product excludes odd multiples of 49. When 43 occurs in the
dyadic seed, its exponent is seven times an odd integer u≥14 coprime to 7.
The exact split at 2^u+1 forces a surviving forest above 129/128, while
its single remaining factor of three gives a strict upper bound below that
value. Thus 43 always has a unique ordinary supplier; below 2063 the only
possibilities are 257, 773, and 1031.
-/

/- Prime support of the normalized single source with coefficient 3^8·43.
The Lucas verifier below uses the binary certificate method of ElevenPratt. -/
namespace OMA.Thirteen43
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
abbrev Balance (a : ℕ) (U : Finset ℕ) : Prop :=
  (2^a+1)*2^19*(∏p∈U,(p+1))=2^(a+1)*(3^8*43)*(∏p∈U,p)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
abbrev Allowed (p : ℕ) : Prop :=
  p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠43 ∧ p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem support {a c : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p)
    (bal : Balance a U) (pc : c.Prime) (cop : Nat.Coprime c (2*3*43))
    (dv : c∣(2^a+1)*2^19*(∏p∈U,(p+1))) : c∈U := by
  rw [bal] at dv
  have off {q : ℕ} (factor : q∣2*3*43) : ¬c∣q :=
    fun h => ((Nat.Prime.coprime_iff_not_dvd pc).mp cop) (h.trans factor)
  have inProd : c∣∏p∈U,p := by
    rcases pc.dvd_mul.mp dv with h|h
    · rcases pc.dvd_mul.mp h with h|h
      · exact (off (q:=2) (by decide) (pc.dvd_of_dvd_pow h)).elim
      · rcases pc.dvd_mul.mp h with h|h
        · exact (off (q:=3) (by decide) (pc.dvd_of_dvd_pow h)).elim
        · exact (off (q:=43) (by decide) h).elim
    · exact h
  obtain ⟨p,mem,div⟩ := pc.prime.exists_mem_finset_dvd inProd
  exact ((Nat.prime_dvd_prime_iff_eq pc (pr p mem).1).mp div) ▸ mem

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem seed_mem {a c : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p)
    (bal : Balance a U) (pc : c.Prime) (cop : Nat.Coprime c (2*3*43))
    (dv : c∣2^a+1) : c∈U :=
  support pr bal pc cop ((dv.mul_right _).mul_right _)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem child_mem {a c p : ℕ} {U : Finset ℕ} (pr : ∀q∈U, Allowed q)
    (bal : Balance a U) (pc : c.Prime) (cop : Nat.Coprime c (2*3*43))
    (mem : p∈U) (dv : c∣p+1) : c∈U :=
  support pr bal pc cop ((dv.trans (Finset.dvd_prod_of_mem (fun r : ℕ => r+1) mem)).mul_left _)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem odd_seed {a d q : ℕ} (residue : a%(2*d)=d) (part : q∣2^d+1) : q∣2^a+1 := by
  have h : a = d*(2*(a/(2*d))+1) := by
    calc
      a = a%(2*d)+(2*d)*(a/(2*d)) := (Nat.mod_add_div _ _).symm
      _ = _ := by rw [residue]; ring
  have odd : Odd (2*(a/(2*d))+1) := ⟨a/(2*d),by omega⟩
  rw [h,pow_mul]
  exact part.trans (by simpa using odd.nat_add_dvd_pow_add_pow (2^d) 1)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def repeatedSquare (q : ℕ) : ℕ → ℕ
  | 0 => 2%q
  | k+1 => let r := repeatedSquare q k; (r*r)%q

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem repeatedSquare_spec (q k : ℕ) : 2^(2^k)%q=repeatedSquare q k := by
  induction k with
  | zero => simp [repeatedSquare]
  | succ k ih => rw [pow_succ 2,pow_mul,pow_two,Nat.mul_mod,ih]; rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem fermat_witness {q k : ℕ} (check : (repeatedSquare q k + 1)%q=0) :
    q∣2^(2^k)+1 := by
  apply Nat.dvd_of_mod_eq_zero
  rw [← Nat.mod_add_mod,repeatedSquare_spec]
  exact check

namespace Pratt

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem fold_sound (p g : ℕ) (bits : List Bool) (e v : ℕ)
    (hv : (v : ZMod p)=(g : ZMod p)^e) :
    ((bits.foldl (fun z b => z*z*(if b then g else 1)%p) v : ℕ) : ZMod p) =
      (g : ZMod p)^(bits.foldl (fun n b => 2*n+(if b then 1 else 0)) e) := by
  induction bits generalizing e v with
  | nil => exact hv
  | cons b bs ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [ZMod.natCast_mod]
    cases b <;> simp [hv,Nat.mul_comm 2 e,pow_add,pow_mul,pow_two]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem checked_pow {p g e r : ℕ} (bits : List Bool)
    (he : bits.foldl (fun n b => 2*n+(if b then 1 else 0)) 0 = e)
    (hr : bits.foldl (fun z b => z*z*(if b then g else 1)%p) 1 = r) :
    (g : ZMod p)^e = r := by
  have h := fold_sound p g bits 0 1 (by simp)
  rw [he,hr] at h
  exact h.symm

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem binary_pow {p g e r : ℕ} (width : ℕ)
    (he : ((List.range width).reverse.map (fun i => e.testBit i)).foldl
      (fun n b => 2*n+(if b then 1 else 0)) 0 = e)
    (hr : ((List.range width).reverse.map (fun i => e.testBit i)).foldl
      (fun z b => z*z*(if b then g else 1)%p) 1 = r) : (g : ZMod p)^e = r :=
  checked_pow _ he hr

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem certify {p g : ℕ} (fs : List ℕ) (hf : fs.prod=p-1)
    (one : (g : ZMod p)^(p-1)=1)
    (steps : ∀ r∈fs, r.Prime ∧ (g : ZMod p)^((p-1)/r)≠1) : p.Prime := by
  apply lucas_primality p (g : ZMod p) one
  intro q hq hdiv
  obtain ⟨r,hr,hd⟩ := (Nat.prime_iff.mp hq).dvd_prod_iff.mp (hf ▸ hdiv)
  have eq := (Nat.prime_dvd_prime_iff_eq hq (steps r hr).1).mp hd
  exact eq ▸ (steps r hr).2

end Pratt
end OMA.Thirteen43

namespace OMA.Thirteen43
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem indexPrime19 : Nat.Prime 19 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem indexPrime2 : Nat.Prime 2 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem indexPrime3 : Nat.Prime 3 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem indexPrime7 : Nat.Prime 7 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem indexPrime127 : Nat.Prime 127 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem indexPrime337 : Nat.Prime 337 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem indexPrime5419 : Nat.Prime 5419 := by norm_num

set_option maxRecDepth 32768 in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem indexPrime4363953127297 : Nat.Prime 4363953127297 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,3,7,7,127,337,5419]
  refine Pratt.certify (p:=4363953127297) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=4363953127297) (g:=5) (r:=1) 42 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=127 ∨ q=337 ∨ q=5419 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨indexPrime2,?_⟩
      rw [Pratt.binary_pow (p:=4363953127297) (g:=5) (r:=4363953127296) 41 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨indexPrime3,?_⟩
      rw [Pratt.binary_pow (p:=4363953127297) (g:=5) (r:=3735730723197) 41 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨indexPrime7,?_⟩
      rw [Pratt.binary_pow (p:=4363953127297) (g:=5) (r:=4329593388929) 40 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨indexPrime127,?_⟩
      rw [Pratt.binary_pow (p:=4363953127297) (g:=5) (r:=741582913463) 36 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨indexPrime337,?_⟩
      rw [Pratt.binary_pow (p:=4363953127297) (g:=5) (r:=551396850060) 34 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨indexPrime5419,?_⟩
      rw [Pratt.binary_pow (p:=4363953127297) (g:=5) (r:=603965658536) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel

/- An odd multiple of 49 would force the forbidden successor 19. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem odd_no_49 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p)
    (bal : Balance a U) (odd : Odd a) : ¬49∣a := by
  intro div
  obtain ⟨n,hn⟩ := odd
  have residue : a%(2*49)=49 := by omega
  have h0 := seed_mem pr bal indexPrime4363953127297 (by decide) (odd_seed residue (by decide +kernel : 4363953127297∣2^49+1))
  have h1 := child_mem pr bal indexPrime19 (by decide) h0 (by decide)
  exact (pr _ h1).2.2.2.2 (by decide)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem seed_43_index {a : ℕ} (seed : 43∣2^a+1) : a%14=7 := by
  have cycle : 2^a ≡ 2^(a%14) [MOD 43] := by
    calc 2^a = (2^14)^(a/14)*2^(a%14) := by rw [← pow_mul,← pow_add,Nat.div_add_mod]
         _ ≡ 1^(a/14)*2^(a%14) [MOD 43] := ((show 2^14 ≡ 1 [MOD 43] by decide).pow _).mul_right _
         _ = _ := by simp
  have div := Nat.modEq_zero_iff_dvd.mp ((cycle.add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr seed))
  have lookup : ∀ t : Fin 14, 43∣2^t.val+1 → t.val=7 := by decide +kernel
  exact lookup ⟨a%14,by omega⟩ div

/- Physical inputs for splitting the source at its first factor 2^u+1. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem large_quotient {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p)
    (bal : Balance a U) (floor : 16≤a)
    (sieve : ∀d∈({21,35,63,77,91}:Finset ℕ),a%(2*d)≠d) (seed : 43∣2^a+1) :
    ∃u : ℕ, a=7*u ∧ Odd u ∧ ¬7∣u ∧ 14≤u := by
  have index := seed_43_index seed
  let u := 2*(a/14)+1
  have hu : a=7*u := by dsimp [u]; omega
  have ou : Odd u := ⟨a/14,rfl⟩
  have oa : Odd a := ⟨7*(a/14)+3,by omega⟩
  have off := odd_no_49 pr bal oa
  have cop : ¬7∣u := by rintro ⟨t,ht⟩; exact off ⟨t,by omega⟩
  refine ⟨u,hu,ou,cop,?_⟩
  by_contra! small
  obtain ⟨t,ht⟩ := ou
  have cases : u=1 ∨ u=3 ∨ u=5 ∨ u=7 ∨ u=9 ∨ u=11 ∨ u=13 := by omega
  rcases cases with h|h|h|h|h|h|h
  · omega
  · exact sieve 21 (by decide) (by omega)
  · exact sieve 35 (by decide) (by omega)
  · exact cop (by omega)
  · exact sieve 63 (by decide) (by omega)
  · exact sieve 77 (by decide) (by omega)
  · exact sieve 91 (by decide) (by omega)

end OMA.Thirteen43

namespace OMA.Thirteen43
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime5 : Nat.Prime 5 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime7 : Nat.Prime 7 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime13 : Nat.Prime 13 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime17 : Nat.Prime 17 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime19 : Nat.Prime 19 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime59 : Nat.Prime 59 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime67 : Nat.Prime 67 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime113 : Nat.Prime 113 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime1259 : Nat.Prime 1259 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime11621 : Nat.Prime 11621 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime2 : Nat.Prime 2 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime3 : Nat.Prime 3 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime23 : Nat.Prime 23 := by norm_num

private theorem firstPrime36709 : Nat.Prime 36709 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime41 : Nat.Prime 41 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime463 : Nat.Prime 463 := by norm_num

private theorem firstPrime37967 : Nat.Prime 37967 := by norm_num

private theorem firstPrime114689 : Nat.Prime 114689 := by norm_num

private theorem firstPrime319489 : Nat.Prime 319489 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime37 : Nat.Prime 37 := by norm_num

private theorem firstPrime2424833 : Nat.Prime 2424833 := by norm_num

set_option maxRecDepth 32768 in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime13631489 : Nat.Prime 13631489 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,13]
  refine Pratt.certify (p:=13631489) (g:=15) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=13631489) (g:=15) (r:=1) 24 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=13 := by decide +kernel
    rcases which q hq with rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=13631489) (g:=15) (r:=13631488) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime13,?_⟩
      rw [Pratt.binary_pow (p:=13631489) (g:=15) (r:=5216385) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime11131 : Nat.Prime 11131 := by norm_num

set_option maxRecDepth 32768 in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime45592577 : Nat.Prime 45592577 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,11131]
  refine Pratt.certify (p:=45592577) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=45592577) (g:=3) (r:=1) 26 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=11131 := by decide +kernel
    rcases which q hq with rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=45592577) (g:=3) (r:=45592576) 25 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime11131,?_⟩
      rw [Pratt.binary_pow (p:=45592577) (g:=3) (r:=6181419) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime825753601 : Nat.Prime 825753601 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,5,5,7]
  refine Pratt.certify (p:=825753601) (g:=23) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=825753601) (g:=23) (r:=1) 30 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=5 ∨ q=7 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=825753601) (g:=23) (r:=825753600) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=825753601) (g:=23) (r:=769286199) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime5,?_⟩
      rw [Pratt.binary_pow (p:=825753601) (g:=23) (r:=50952529) 28 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime7,?_⟩
      rw [Pratt.binary_pow (p:=825753601) (g:=23) (r:=709772069) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime193 : Nat.Prime 193 := by norm_num

set_option maxRecDepth 32768 in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime1214251009 : Nat.Prime 1214251009 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,193]
  refine Pratt.certify (p:=1214251009) (g:=7) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=1214251009) (g:=7) (r:=1) 31 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=193 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=1214251009) (g:=7) (r:=1214251008) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=1214251009) (g:=7) (r:=1178454085) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime193,?_⟩
      rw [Pratt.binary_pow (p:=1214251009) (g:=7) (r:=566651089) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime1201 : Nat.Prime 1201 := by norm_num

private theorem firstPrime33629 : Nat.Prime 33629 := by norm_num

set_option maxRecDepth 32768 in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime70525124609 : Nat.Prime 70525124609 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,33629]
  refine Pratt.certify (p:=70525124609) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=70525124609) (g:=3) (r:=1) 37 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=33629 := by decide +kernel
    rcases which q hq with rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=70525124609) (g:=3) (r:=70525124608) 36 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime33629,?_⟩
      rw [Pratt.binary_pow (p:=70525124609) (g:=3) (r:=41758406289) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime11 : Nat.Prime 11 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime103 : Nat.Prime 103 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime1217 : Nat.Prime 1217 := by norm_num

private theorem firstPrime752107 : Nat.Prime 752107 := by norm_num

set_option maxRecDepth 32768 in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime2710954639361 : Nat.Prime 2710954639361 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,5,11,752107]
  refine Pratt.certify (p:=2710954639361) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=2710954639361) (g:=3) (r:=1) 42 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=5 ∨ q=11 ∨ q=752107 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=2710954639361) (g:=3) (r:=2710954639360) 41 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime5,?_⟩
      rw [Pratt.binary_pow (p:=2710954639361) (g:=3) (r:=578004030706) 39 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime11,?_⟩
      rw [Pratt.binary_pow (p:=2710954639361) (g:=3) (r:=1306675758872) 38 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime752107,?_⟩
      rw [Pratt.binary_pow (p:=2710954639361) (g:=3) (r:=213065350207) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime503 : Nat.Prime 503 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime15643 : Nat.Prime 15643 := by norm_num

private theorem firstPrime57457 : Nat.Prime 57457 := by norm_num

set_option maxRecDepth 32768 in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime13562889751591 : Nat.Prime 13562889751591 := by
  let fs : List ℕ := [2,3,5,503,15643,57457]
  refine Pratt.certify (p:=13562889751591) (g:=6) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=13562889751591) (g:=6) (r:=1) 44 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=5 ∨ q=503 ∨ q=15643 ∨ q=57457 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=13562889751591) (g:=6) (r:=13562889751590) 43 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=13562889751591) (g:=6) (r:=4765861943083) 43 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime5,?_⟩
      rw [Pratt.binary_pow (p:=13562889751591) (g:=6) (r:=601171651600) 42 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime503,?_⟩
      rw [Pratt.binary_pow (p:=13562889751591) (g:=6) (r:=1996861145169) 35 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime15643,?_⟩
      rw [Pratt.binary_pow (p:=13562889751591) (g:=6) (r:=1205480546483) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime57457,?_⟩
      rw [Pratt.binary_pow (p:=13562889751591) (g:=6) (r:=2259943784594) 28 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime449 : Nat.Prime 449 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime1571 : Nat.Prime 1571 := by norm_num

private theorem firstPrime2821517 : Nat.Prime 2821517 := by norm_num

set_option maxRecDepth 32768 in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime31065037602817 : Nat.Prime 31065037602817 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,7,2821517]
  refine Pratt.certify (p:=31065037602817) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=31065037602817) (g:=5) (r:=1) 45 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=2821517 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=31065037602817) (g:=5) (r:=31065037602816) 44 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=31065037602817) (g:=5) (r:=8563864821674) 44 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime7,?_⟩
      rw [Pratt.binary_pow (p:=31065037602817) (g:=5) (r:=8857347445025) 43 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime2821517,?_⟩
      rw [Pratt.binary_pow (p:=31065037602817) (g:=5) (r:=23804604093954) 24 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime18773 : Nat.Prime 18773 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime1013 : Nat.Prime 1013 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime71 : Nat.Prime 71 := by norm_num

private theorem firstPrime75403 : Nat.Prime 75403 := by norm_num

set_option maxRecDepth 32768 in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime611065913 : Nat.Prime 611065913 := by
  let fs : List ℕ := [2,2,2,1013,75403]
  refine Pratt.certify (p:=611065913) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=611065913) (g:=3) (r:=1) 30 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=1013 ∨ q=75403 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=611065913) (g:=3) (r:=611065912) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime1013,?_⟩
      rw [Pratt.binary_pow (p:=611065913) (g:=3) (r:=340408484) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime75403,?_⟩
      rw [Pratt.binary_pow (p:=611065913) (g:=3) (r:=306963438) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime206487726925483 : Nat.Prime 206487726925483 := by
  let fs : List ℕ := [2,3,3,18773,611065913]
  refine Pratt.certify (p:=206487726925483) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=206487726925483) (g:=2) (r:=1) 48 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=18773 ∨ q=611065913 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=206487726925483) (g:=2) (r:=206487726925482) 47 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=206487726925483) (g:=2) (r:=2152959480421) 46 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime18773,?_⟩
      rw [Pratt.binary_pow (p:=206487726925483) (g:=2) (r:=204828111120102) 34 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime611065913,?_⟩
      rw [Pratt.binary_pow (p:=206487726925483) (g:=2) (r:=51630314293860) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime157 : Nat.Prime 157 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime719 : Nat.Prime 719 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime16747 : Nat.Prime 16747 := by norm_num

set_option maxRecDepth 32768 in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime3853149761 : Nat.Prime 3853149761 := by
  let fs : List ℕ := [2,2,2,2,2,2,5,719,16747]
  refine Pratt.certify (p:=3853149761) (g:=6) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=3853149761) (g:=6) (r:=1) 32 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=5 ∨ q=719 ∨ q=16747 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=3853149761) (g:=6) (r:=3853149760) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime5,?_⟩
      rw [Pratt.binary_pow (p:=3853149761) (g:=6) (r:=2694843562) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime719,?_⟩
      rw [Pratt.binary_pow (p:=3853149761) (g:=6) (r:=803003822) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime16747,?_⟩
      rw [Pratt.binary_pow (p:=3853149761) (g:=6) (r:=3140195378) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime1238926361552897 : Nat.Prime 1238926361552897 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,157,3853149761]
  refine Pratt.certify (p:=1238926361552897) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=1238926361552897) (g:=3) (r:=1) 51 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=157 ∨ q=3853149761 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=1238926361552897) (g:=3) (r:=1238926361552896) 50 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime157,?_⟩
      rw [Pratt.binary_pow (p:=1238926361552897) (g:=3) (r:=196133765836405) 43 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3853149761,?_⟩
      rw [Pratt.binary_pow (p:=1238926361552897) (g:=3) (r:=437771075092802) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime181 : Nat.Prime 181 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime823 : Nat.Prime 823 := by norm_num

private theorem firstPrime52673 : Nat.Prime 52673 := by norm_num

private theorem firstPrime1896229 : Nat.Prime 1896229 := by norm_num

set_option maxRecDepth 32768 in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime18533742247 : Nat.Prime 18533742247 := by
  let fs : List ℕ := [2,3,3,3,181,1896229]
  refine Pratt.certify (p:=18533742247) (g:=6) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=18533742247) (g:=6) (r:=1) 35 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=181 ∨ q=1896229 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=18533742247) (g:=6) (r:=18533742246) 34 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=18533742247) (g:=6) (r:=17436423204) 33 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime181,?_⟩
      rw [Pratt.binary_pow (p:=18533742247) (g:=6) (r:=4318986892) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime1896229,?_⟩
      rw [Pratt.binary_pow (p:=18533742247) (g:=6) (r:=16378712013) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime116503103764643 : Nat.Prime 116503103764643 := by
  let fs : List ℕ := [2,7,449,18533742247]
  refine Pratt.certify (p:=116503103764643) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=116503103764643) (g:=2) (r:=1) 47 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=7 ∨ q=449 ∨ q=18533742247 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=116503103764643) (g:=2) (r:=116503103764642) 46 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime7,?_⟩
      rw [Pratt.binary_pow (p:=116503103764643) (g:=2) (r:=10593569056013) 44 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime449,?_⟩
      rw [Pratt.binary_pow (p:=116503103764643) (g:=2) (r:=12829831376547) 38 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime18533742247,?_⟩
      rw [Pratt.binary_pow (p:=116503103764643) (g:=2) (r:=65489195555553) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem firstPrime59649589127497217 : Nat.Prime 59649589127497217 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,116503103764643]
  refine Pratt.certify (p:=59649589127497217) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=59649589127497217) (g:=3) (r:=1) 56 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=116503103764643 := by decide +kernel
    rcases which q hq with rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=59649589127497217) (g:=3) (r:=59649589127497216) 55 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime116503103764643,?_⟩
      rw [Pratt.binary_pow (p:=59649589127497217) (g:=3) (r:=20416608684428934) 10 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem no7 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^7)≠2^7 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime59649589127497217 (by decide) (odd_seed residue (fermat_witness (q:=59649589127497217) (k:=7) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime13562889751591 (by decide) h0 (by decide)
  have h2 := child_mem pr bal firstPrime37967 (by decide) h1 (by decide)
  have h3 := child_mem pr bal firstPrime7 (by decide) h2 (by decide)
  exact (pr _ h3).2.2.2.2 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem no8 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^8)≠2^8 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime1238926361552897 (by decide) (odd_seed residue (fermat_witness (q:=1238926361552897) (k:=8) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime206487726925483 (by decide) h0 (by decide)
  have h2 := child_mem pr bal firstPrime11621 (by decide) h1 (by decide)
  have h3 := child_mem pr bal firstPrime13 (by decide) h2 (by decide)
  exact (pr _ h3).2.2.2.2 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem no9 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^9)≠2^9 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime2424833 (by decide) (odd_seed residue (fermat_witness (q:=2424833) (k:=9) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime1259 (by decide) h0 (by decide)
  have h2 := child_mem pr bal firstPrime5 (by decide) h1 (by decide)
  exact (pr _ h2).2.2.2.2 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem no10 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^10)≠2^10 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime45592577 (by decide) (odd_seed residue (fermat_witness (q:=45592577) (k:=10) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime36709 (by decide) h0 (by decide)
  have h2 := child_mem pr bal firstPrime5 (by decide) h1 (by decide)
  exact (pr _ h2).2.2.2.2 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem no11 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^11)≠2^11 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime319489 (by decide) (odd_seed residue (fermat_witness (q:=319489) (k:=11) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime5 (by decide) h0 (by decide)
  exact (pr _ h1).2.2.2.2 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem no12 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^12)≠2^12 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime114689 (by decide) (odd_seed residue (fermat_witness (q:=114689) (k:=12) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime5 (by decide) h0 (by decide)
  exact (pr _ h1).2.2.2.2 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem no13 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^13)≠2^13 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime2710954639361 (by decide) (odd_seed residue (fermat_witness (q:=2710954639361) (k:=13) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime59 (by decide) h0 (by decide)
  have h2 := child_mem pr bal firstPrime5 (by decide) h1 (by decide)
  exact (pr _ h2).2.2.2.2 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem no15 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^15)≠2^15 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime1214251009 (by decide) (odd_seed residue (fermat_witness (q:=1214251009) (k:=15) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime5 (by decide) h0 (by decide)
  exact (pr _ h1).2.2.2.2 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem no16 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^16)≠2^16 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime825753601 (by decide) (odd_seed residue (fermat_witness (q:=825753601) (k:=16) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime113 (by decide) h0 (by decide)
  have h2 := child_mem pr bal firstPrime19 (by decide) h1 (by decide)
  exact (pr _ h2).2.2.2.2 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem no17 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^17)≠2^17 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime31065037602817 (by decide) (odd_seed residue (fermat_witness (q:=31065037602817) (k:=17) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime67 (by decide) h0 (by decide)
  have h2 := child_mem pr bal firstPrime17 (by decide) h1 (by decide)
  exact (pr _ h2).2.2.2.2 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem no18 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^18)≠2^18 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime13631489 (by decide) (odd_seed residue (fermat_witness (q:=13631489) (k:=18) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime5 (by decide) h0 (by decide)
  exact (pr _ h1).2.2.2.2 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem no19 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^19)≠2^19 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime70525124609 (by decide) (odd_seed residue (fermat_witness (q:=70525124609) (k:=19) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime5 (by decide) h0 (by decide)
  exact (pr _ h1).2.2.2.2 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem excluded_fermat_indices {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) :
    ∀k∈({7,8,9,10,11,12,13,15,16,17,18,19} : Finset ℕ), a%(2*2^k)≠2^k := by
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no7 pr bal
  · exact no8 pr bal
  · exact no9 pr bal
  · exact no10 pr bal
  · exact no11 pr bal
  · exact no12 pr bal
  · exact no13 pr bal
  · exact no15 pr bal
  · exact no16 pr bal
  · exact no17 pr bal
  · exact no18 pr bal
  · exact no19 pr bal

end OMA.Thirteen43

namespace OMA.Thirteen43
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem fourteenPrime11 : Nat.Prime 11 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem fourteenPrime2551 : Nat.Prime 2551 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem fourteenPrime2 : Nat.Prime 2 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem fourteenPrime3 : Nat.Prime 3 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem fourteenPrime7 : Nat.Prime 7 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem fourteenPrime13 : Nat.Prime 13 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem fourteenPrime1571 : Nat.Prime 1571 := by norm_num

private theorem fourteenPrime1715533 : Nat.Prime 1715533 := by norm_num

set_option maxRecDepth 32768 in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem fourteenPrime603867617 : Nat.Prime 603867617 := by
  let fs : List ℕ := [2,2,2,2,2,11,1715533]
  refine Pratt.certify (p:=603867617) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=603867617) (g:=3) (r:=1) 30 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=11 ∨ q=1715533 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=603867617) (g:=3) (r:=603867616) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime11,?_⟩
      rw [Pratt.binary_pow (p:=603867617) (g:=3) (r:=218029995) 26 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime1715533,?_⟩
      rw [Pratt.binary_pow (p:=603867617) (g:=3) (r:=321754386) 9 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem fourteenPrime5 : Nat.Prime 5 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem fourteenPrime127 : Nat.Prime 127 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem fourteenPrime17 : Nat.Prime 17 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem fourteenPrime31 : Nat.Prime 31 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem fourteenPrime401 : Nat.Prime 401 := by norm_num

private theorem fourteenPrime845309 : Nat.Prime 845309 := by norm_num

set_option maxRecDepth 32768 in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem fourteenPrime9661881871 : Nat.Prime 9661881871 := by
  let fs : List ℕ := [2,3,3,5,127,845309]
  refine Pratt.certify (p:=9661881871) (g:=11) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=9661881871) (g:=11) (r:=1) 34 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=5 ∨ q=127 ∨ q=845309 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=9661881871) (g:=11) (r:=9661881870) 33 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime3,?_⟩
      rw [Pratt.binary_pow (p:=9661881871) (g:=11) (r:=3357650980) 32 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime5,?_⟩
      rw [Pratt.binary_pow (p:=9661881871) (g:=11) (r:=4559789779) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime127,?_⟩
      rw [Pratt.binary_pow (p:=9661881871) (g:=11) (r:=3475361764) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime845309,?_⟩
      rw [Pratt.binary_pow (p:=9661881871) (g:=11) (r:=41311167) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem fourteenPrime941 : Nat.Prime 941 := by norm_num

private theorem fourteenPrime553309 : Nat.Prime 553309 := by norm_num

private theorem fourteenPrime9959563 : Nat.Prime 9959563 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem fourteenPrime1439 : Nat.Prime 1439 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem fourteenPrime3463 : Nat.Prime 3463 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem fourteenPrime2833 : Nat.Prime 2833 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem fourteenPrime47 : Nat.Prime 47 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem fourteenPrime1103 : Nat.Prime 1103 := by norm_num

private theorem fourteenPrime518411 : Nat.Prime 518411 := by norm_num

set_option maxRecDepth 32768 in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem fourteenPrime2937316727 : Nat.Prime 2937316727 := by
  let fs : List ℕ := [2,2833,518411]
  refine Pratt.certify (p:=2937316727) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=2937316727) (g:=5) (r:=1) 32 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=2833 ∨ q=518411 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=2937316727) (g:=5) (r:=2937316726) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime2833,?_⟩
      rw [Pratt.binary_pow (p:=2937316727) (g:=5) (r:=559649464) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime518411,?_⟩
      rw [Pratt.binary_pow (p:=2937316727) (g:=5) (r:=1096917264) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem fourteenPrime761145015334071629 : Nat.Prime 761145015334071629 := by
  let fs : List ℕ := [2,2,13,1439,3463,2937316727]
  refine Pratt.certify (p:=761145015334071629) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=761145015334071629) (g:=2) (r:=1) 60 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=13 ∨ q=1439 ∨ q=3463 ∨ q=2937316727 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=761145015334071629) (g:=2) (r:=761145015334071628) 59 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime13,?_⟩
      rw [Pratt.binary_pow (p:=761145015334071629) (g:=2) (r:=338322455532595746) 56 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime1439,?_⟩
      rw [Pratt.binary_pow (p:=761145015334071629) (g:=2) (r:=329189789386551514) 49 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime3463,?_⟩
      rw [Pratt.binary_pow (p:=761145015334071629) (g:=2) (r:=294223303145502828) 48 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime2937316727,?_⟩
      rw [Pratt.binary_pow (p:=761145015334071629) (g:=2) (r:=48063209786497848) 28 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem fourteenPrime107 : Nat.Prime 107 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem fourteenPrime293 : Nat.Prime 293 := by norm_num

private theorem fourteenPrime188107 : Nat.Prime 188107 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem fourteenPrime6269 : Nat.Prime 6269 := by norm_num

private theorem fourteenPrime50153 : Nat.Prime 50153 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem fourteenPrime179 : Nat.Prime 179 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem fourteenPrime5227 : Nat.Prime 5227 := by norm_num

private theorem fourteenPrime5613799 : Nat.Prime 5613799 := by norm_num

set_option maxRecDepth 32768 in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem fourteenPrime643620696810643 : Nat.Prime 643620696810643 := by
  let fs : List ℕ := [2,3,3,127,50153,5613799]
  refine Pratt.certify (p:=643620696810643) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=643620696810643) (g:=2) (r:=1) 50 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=127 ∨ q=50153 ∨ q=5613799 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=643620696810643) (g:=2) (r:=643620696810642) 49 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime3,?_⟩
      rw [Pratt.binary_pow (p:=643620696810643) (g:=2) (r:=11262356464105) 48 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime127,?_⟩
      rw [Pratt.binary_pow (p:=643620696810643) (g:=2) (r:=371599021910739) 43 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime50153,?_⟩
      rw [Pratt.binary_pow (p:=643620696810643) (g:=2) (r:=250277297141578) 34 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime5613799,?_⟩
      rw [Pratt.binary_pow (p:=643620696810643) (g:=2) (r:=497809978569278) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem fourteenPrime8717008205877092841673 : Nat.Prime 8717008205877092841673 := by
  let fs : List ℕ := [2,2,2,3,3,188107,643620696810643]
  refine Pratt.certify (p:=8717008205877092841673) (g:=10) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=8717008205877092841673) (g:=10) (r:=1) 73 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=188107 ∨ q=643620696810643 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=8717008205877092841673) (g:=10) (r:=8717008205877092841672) 72 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime3,?_⟩
      rw [Pratt.binary_pow (p:=8717008205877092841673) (g:=10) (r:=7343390186032111538464) 72 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime188107,?_⟩
      rw [Pratt.binary_pow (p:=8717008205877092841673) (g:=10) (r:=2202464808706072287353) 56 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime643620696810643,?_⟩
      rw [Pratt.binary_pow (p:=8717008205877092841673) (g:=10) (r:=7313602266967842624858) 24 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem fourteenPrime116928085873074369829035993834596371340386703423373313 : Nat.Prime 116928085873074369829035993834596371340386703423373313 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,9959563,761145015334071629,8717008205877092841673]
  refine Pratt.certify (p:=116928085873074369829035993834596371340386703423373313) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=116928085873074369829035993834596371340386703423373313) (g:=5) (r:=1) 177 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=9959563 ∨ q=761145015334071629 ∨ q=8717008205877092841673 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=116928085873074369829035993834596371340386703423373313) (g:=5) (r:=116928085873074369829035993834596371340386703423373312) 176 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime3,?_⟩
      rw [Pratt.binary_pow (p:=116928085873074369829035993834596371340386703423373313) (g:=5) (r:=49067573676489472842253551286141007228252506114172807) 175 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime9959563,?_⟩
      rw [Pratt.binary_pow (p:=116928085873074369829035993834596371340386703423373313) (g:=5) (r:=42667818912291893027423909550891575419819132189033998) 154 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime761145015334071629,?_⟩
      rw [Pratt.binary_pow (p:=116928085873074369829035993834596371340386703423373313) (g:=5) (r:=113675781698961535315298001192578299458232658608361774) 117 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime8717008205877092841673,?_⟩
      rw [Pratt.binary_pow (p:=116928085873074369829035993834596371340386703423373313) (g:=5) (r:=88896328563985109771361010271091762988159944350705466) 104 (by decide +kernel) (by decide +kernel)]
      decide +kernel

/- The known prime factor of the fourteenth Fermat number forces 11. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem no_fermat_14 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p)
    (bal : Balance a U) : a%(2*2^14)≠2^14 := by
  intro residue
  have h0 := seed_mem pr bal fourteenPrime116928085873074369829035993834596371340386703423373313 (by decide) (odd_seed residue (fermat_witness (q:=116928085873074369829035993834596371340386703423373313) (k:=14) (by decide +kernel)))
  have h1 := child_mem pr bal fourteenPrime9661881871 (by decide) h0 (by decide)
  have h2 := child_mem pr bal fourteenPrime603867617 (by decide) h1 (by decide)
  have h3 := child_mem pr bal fourteenPrime2551 (by decide) h2 (by decide)
  have h4 := child_mem pr bal fourteenPrime11 (by decide) h3 (by decide)
  exact (pr _ h4).2.2.1 rfl
end OMA.Thirteen43

/- Uniqueness of the ordinary prime supplying 43 and the two initial remainders. -/
namespace OMA.Thirteen43
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem rhs_free {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) :
    ¬43∣2^(a+1)*3^8*(∏p∈U,p) := by
  have hp : Nat.Prime 43 := by decide
  intro h
  rcases hp.dvd_mul.mp h with scal|den
  · rcases hp.dvd_mul.mp scal with two|three
    · exact (by decide : ¬43∣2) (hp.dvd_of_dvd_pow two)
    · exact (by decide : ¬43∣3) (hp.dvd_of_dvd_pow three)
  · obtain ⟨p,mem,hit⟩ := hp.prime.exists_mem_finset_dvd den
    exact (pr p mem).2.2.2.1 ((Nat.prime_dvd_prime_iff_eq hp (pr p mem).1).mp hit).symm

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem single_supplier {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p)
    (bal : Balance a U) (seed : ¬43∣2^a+1) : ∃!q : ℕ,q∈U ∧ 43∣q+1 := by
  have hp : Nat.Prime 43 := by decide
  have scaled : (2^a+1)*2^19*(∏p∈U,(p+1))=43*(2^(a+1)*3^8*(∏p∈U,p)) := by rw [bal]; ring
  have one : 43∣(2^a+1)*2^19*(∏p∈U,(p+1)) := scaled ▸ dvd_mul_right _ _
  have two : ¬43*43∣(2^a+1)*2^19*(∏p∈U,(p+1)) := by
    rw [scaled]
    exact fun h => rhs_free pr (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<43) h)
  have right := (hp.dvd_mul.mp one).resolve_left (fun h => (hp.dvd_mul.mp h).elim seed (by decide : ¬43∣2^19))
  obtain ⟨q,mq,qd⟩ := hp.prime.exists_mem_finset_dvd right
  refine ⟨q,⟨mq,qd⟩,?_⟩
  rintro p ⟨mp,pd⟩
  by_contra neq
  have sub : ({p,q}:Finset ℕ)⊆U := Finset.insert_subset_iff.mpr ⟨mp,Finset.singleton_subset_iff.mpr mq⟩
  have both := Finset.prod_dvd_prod_of_subset _ _ (fun r : ℕ => r+1) sub
  rw [Finset.prod_pair neq] at both
  exact two (((mul_dvd_mul pd qd).trans both).mul_left _)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem no_child {a q c : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p)
    (bal : Balance a U) (mem : q∈U) (off : c∈({5,7,11,13,17,19}:Finset ℕ)) : ¬c∣q+1 := by
  intro edge
  simp only [Finset.mem_insert,Finset.mem_singleton] at off
  rcases off with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals have m := child_mem pr bal (by decide) (by decide) mem edge
  all_goals first | exact (pr _ m).2.2.2.2 (by decide) | exact (pr _ m).2.2.1 rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem small_suppliers {a q : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p)
    (bal : Balance a U) (mem : q∈U) (edge : 43∣q+1) :
    q=257 ∨ q=773 ∨ q=1031 ∨ 2063≤q := by
  by_cases big : 2063≤q
  · exact Or.inr (Or.inr (Or.inr big))
  have check : ∀ t : Fin 2063, 43∣t.val+1 → t.val.Prime →
      (∀c∈({5,7,11,13,17,19}:Finset ℕ),¬c∣t.val+1) → t.val=257 ∨ t.val=773 ∨ t.val=1031 := by decide +kernel
  rcases check ⟨q,by omega⟩ edge (pr q mem).1 (fun c h => no_child pr bal mem h) with h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem erase257 {a : ℕ} {U : Finset ℕ} (mem : 257∈U) (bal : Balance a U) :
    (2^a+1)*2^20*(∏p∈U.erase 257,(p+1))=2^(a+1)*(3^7*257)*(∏p∈U.erase 257,p) := by
  have erased := ThirteenEleven.erase_member_balance mem bal
  nlinarith only [erased]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem erase773 {a : ℕ} {U : Finset ℕ} (mem : 773∈U) (bal : Balance a U) :
    (2^a+1)*2^20*(∏p∈U.erase 773,(p+1))=2^(a+1)*(3^6*773)*(∏p∈U.erase 773,p) := by
  have erased := ThirteenEleven.erase_member_balance mem bal
  nlinarith only [erased]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem forced257 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U)
    (idx : a%16=8) : 257∈U :=
  seed_mem pr bal (by norm_num) (by decide) (odd_seed (d:=8) idx (by decide))

end OMA.Thirteen43

/- Two-adic alternatives for the exponent of the normalized 3^8·43 source. -/
namespace OMA.Thirteen43
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem next {a d : ℕ} (hd : 0<d) (div : d∣a) (bad : a%(2*d)≠d) : 2*d∣a := by
  obtain ⟨n,hn⟩ := div
  rcases Nat.even_or_odd n with ⟨t,ht⟩|⟨t,ht⟩
  · exact ⟨t,by rw [hn,ht]; ring⟩
  · have h : a=d+(2*d)*t := by rw [hn,ht]; ring
    have lt : d<2*d := by omega
    exact (bad (by rw [h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt])).elim

/- Every even exponent allowed by the original reduction is eight modulo
sixteen or a multiple of 2^20. Each intermediate Fermat factor has a
successor path ending at a prime prohibited by the original equation. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem exponent_phases {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U)
    (base : ∀d∈({2,4,16,32,64}:Finset ℕ), a%(2*d)≠d) :
    Odd a ∨ a%16=8 ∨ 1048576∣a := by
  rcases Nat.even_or_odd a with even|odd
  swap
  · exact Or.inl odd
  by_cases eight : a%16=8
  · exact Or.inr (Or.inl eight)
  apply Or.inr
  apply Or.inr
  have d2 : 2∣a := even.two_dvd
  have d4 : 4∣a := by
    have off : a%4≠2 := base 2 (by decide)
    exact next (d:=2) (by decide) d2 off
  have d8 : 8∣a := by
    have off : a%8≠4 := base 4 (by decide)
    exact next (d:=4) (by decide) d4 off
  have d16 : 16∣a := by
    have off : a%16≠8 := eight
    exact next (d:=8) (by decide) d8 off
  have d32 : 32∣a := by
    have off : a%32≠16 := base 16 (by decide)
    exact next (d:=16) (by decide) d16 off
  have d64 : 64∣a := by
    have off : a%64≠32 := base 32 (by decide)
    exact next (d:=32) (by decide) d32 off
  have d128 : 128∣a := by
    have off : a%128≠64 := base 64 (by decide)
    exact next (d:=64) (by decide) d64 off
  have d256 : 256∣a := by
    have off : a%256≠128 := excluded_fermat_indices pr bal 7 (by decide)
    exact next (d:=128) (by decide) d128 off
  have d512 : 512∣a := by
    have off : a%512≠256 := excluded_fermat_indices pr bal 8 (by decide)
    exact next (d:=256) (by decide) d256 off
  have d1024 : 1024∣a := by
    have off : a%1024≠512 := excluded_fermat_indices pr bal 9 (by decide)
    exact next (d:=512) (by decide) d512 off
  have d2048 : 2048∣a := by
    have off : a%2048≠1024 := excluded_fermat_indices pr bal 10 (by decide)
    exact next (d:=1024) (by decide) d1024 off
  have d4096 : 4096∣a := by
    have off : a%4096≠2048 := excluded_fermat_indices pr bal 11 (by decide)
    exact next (d:=2048) (by decide) d2048 off
  have d8192 : 8192∣a := by
    have off : a%8192≠4096 := excluded_fermat_indices pr bal 12 (by decide)
    exact next (d:=4096) (by decide) d4096 off
  have d16384 : 16384∣a := by
    have off : a%16384≠8192 := excluded_fermat_indices pr bal 13 (by decide)
    exact next (d:=8192) (by decide) d8192 off
  have d32768 : 32768∣a := by
    have off : a%32768≠16384 := no_fermat_14 pr bal
    exact next (d:=16384) (by decide) d16384 off
  have d65536 : 65536∣a := by
    have off : a%65536≠32768 := excluded_fermat_indices pr bal 15 (by decide)
    exact next (d:=32768) (by decide) d32768 off
  have d131072 : 131072∣a := by
    have off : a%131072≠65536 := excluded_fermat_indices pr bal 16 (by decide)
    exact next (d:=65536) (by decide) d65536 off
  have d262144 : 262144∣a := by
    have off : a%262144≠131072 := excluded_fermat_indices pr bal 17 (by decide)
    exact next (d:=131072) (by decide) d131072 off
  have d524288 : 524288∣a := by
    have off : a%524288≠262144 := excluded_fermat_indices pr bal 18 (by decide)
    exact next (d:=262144) (by decide) d262144 off
  have d1048576 : 1048576∣a := by
    have off : a%1048576≠524288 := excluded_fermat_indices pr bal 19 (by decide)
    exact next (d:=524288) (by decide) d524288 off
  exact d1048576

end OMA.Thirteen43

/- Exact rational caps for the two small supports. -/
namespace Forest43Gap
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
def v0 : Finset ℕ := {191,8191,16381}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem cert0 : (∏p∈v0,(1+1/(p:ℚ)))*((100002:ℚ)/100000)^(v0.card+1)*(100002/99998)<129/128 := by
  norm_num [v0, Finset.prod_insert, Finset.card_insert_of_notMem]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
def v1 : Finset ℕ := {383,1531,2297,3061,6121,6143,8191,9187,12241,13781,16381,18371,24481,24571,36767,36857,48991,55127,73483,97927,98047}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem cert1 : (∏p∈v1,(1+1/(p:ℚ)))*((100002:ℚ)/100000)^(v1.card+1)*(100002/99998)<129/128 := by
  norm_num [v1, Finset.prod_insert, Finset.card_insert_of_notMem]

end Forest43Gap

/- A one-charge Graham forest cannot have mass between 129/128 and 128/127. -/
namespace Forest43Gap
open Finset


set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem cons_covered {S V : Finset ℕ} {p : ℕ} {L : List ℕ}
    (head : p∈S → p∈V) (tail : ∀q∈L,q∈S → q∈V) :
    ∀q∈p::L,q∈S → q∈V := by
  intro q h
  rcases List.mem_cons.mp h with rfl|keep
  · exact head
  · exact tail q keep

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem mass_mono {S T : Finset ℕ} (h : S⊆T) :
    (∏p∈S,(1+1/(p:ℚ)))≤∏p∈T,(1+1/(p:ℚ)) := by
  apply prod_le_prod_of_subset_of_one_le h
  · intro p _
    positivity
  · intro p _ _
    have hh : 0≤1/(p:ℚ) := by positivity
    linarith

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem finish {S V : Finset ℕ} (sub : S.filter (·≤100000)⊆V)
    (hf : let T:=S.filter (·≤100000)
      (∏p∈S,(1+1/(p:ℚ)))≤(∏p∈T,(1+1/(p:ℚ)))*
        ((100002:ℚ)/100000)^(T.card+1)*(100002/99998))
    (check : (∏p∈V,(1+1/(p:ℚ)))*((100002:ℚ)/100000)^(V.card+1)*(100002/99998)<129/128) :
    (∏p∈S,(1+1/(p:ℚ)))<129/128 := by
  have h1 := mass_mono sub
  have h2 := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤100002/100000)
    (Nat.add_le_add_right (Finset.card_le_card sub) 1)
  apply lt_of_le_of_lt hf
  apply lt_of_le_of_lt _ check
  exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity)
    (Finset.prod_nonneg (fun p _ => by positivity))) (by norm_num)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem prime47 : Nat.Prime 47 := by norm_num
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem prime127 : Nat.Prime 127 := by norm_num
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem prime191 : Nat.Prime 191 := by norm_num
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem prime281 : Nat.Prime 281 := by norm_num
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem prime383 : Nat.Prime 383 := by norm_num
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem prime563 : Nat.Prime 563 := by norm_num
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem prime751 : Nat.Prime 751 := by norm_num
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem prime761 : Nat.Prime 761 := by norm_num
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem prime1123 : Nat.Prime 1123 := by norm_num
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem prime1523 : Nat.Prime 1523 := by norm_num
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem prime1531 : Nat.Prime 1531 := by norm_num
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem prime2251 : Nat.Prime 2251 := by norm_num
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem prime2297 : Nat.Prime 2297 := by norm_num
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem prime3061 : Nat.Prime 3061 := by norm_num
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem prime4583 : Nat.Prime 4583 := by norm_num
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem prime6091 : Nat.Prime 6091 := by norm_num
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem prime6121 : Nat.Prime 6121 := by norm_num
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem prime6143 : Nat.Prime 6143 := by norm_num
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem prime6737 : Nat.Prime 6737 := by norm_num
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem prime9007 : Nat.Prime 9007 := by norm_num
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem prime12241 : Nat.Prime 12241 := by norm_num
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem prime18371 : Nat.Prime 18371 := by norm_num

/- The gap uses the checked list of small primes and Graham's tail estimate. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem mass_gap {S : Finset ℕ} (prime : ∀ p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀ c,c.Prime → c≠2 → c≠3 → ∀ p∈S,c∣p+1 → c∈S)
    (unique : ∀ c,c.Prime → c≠2 → c≠3 → ∀ p∈S,∀ q∈S,c∣p+1 → c∣q+1 → p=q)
    (square : ∀ c,c.Prime → c≠2 → c≠3 → ∀ p∈S,¬c*c∣p+1)
    (budget : (∑p∈S,(p+1).factorization 3)≤1)
    (upper : (∏p∈S,(1+1/(p:ℚ)))<128/127) : (∏p∈S,(1+1/(p:ℚ)))<129/128 := by
  have coarse : (∏p∈S,(1+1/(p:ℚ)))≤((33:ℚ)/32)*(1+1/(2:ℚ)^32) :=
    upper.le.trans (by norm_num)
  obtain ⟨large,three,tail⟩ := PhiTenLaw.metric prime child unique budget coarse
  have pool := PhiTenLaw.finite prime child square budget large
  have m47 : 47∉S := by
    intro h
    have bad := (mass_mono (singleton_subset_iff.mpr h)).trans_lt upper
    norm_num at bad
  have m127 : 127∉S := by
    intro h
    have bad := (mass_mono (singleton_subset_iff.mpr h)).trans_lt upper
    norm_num at bad
  have down {p c : ℕ} (no : c∉S) (pr : c.Prime) (odd : c≠2) (nt : c≠3) (dvd : c∣p+1) : p∉S :=
    fun hp => no (child c pr odd nt p hp dvd)
  by_cases m191 : 191∈S
  · have off {p : ℕ} (ne : p≠191) (div : 3∣p+1) : p∉S :=
      fun h => ne (three p h 191 m191 div (by decide))
    have m281 : 281∉S := off (by decide) (by decide)
    have m383 : 383∉S := off (by decide) (by decide)
    have m563 : 563∉S := off (by decide) (by decide)
    have m751 : 751∉S := down m47 prime47 (by decide) (by decide) (by decide)
    have m761 : 761∉S := off (by decide) (by decide)
    have m1123 : 1123∉S := down m281 prime281 (by decide) (by decide) (by decide)
    have m1523 : 1523∉S := off (by decide) (by decide)
    have m1531 : 1531∉S := down m383 prime383 (by decide) (by decide) (by decide)
    have m2251 : 2251∉S := down m563 prime563 (by decide) (by decide) (by decide)
    have m2297 : 2297∉S := off (by decide) (by decide)
    have m3061 : 3061∉S := down m1531 prime1531 (by decide) (by decide) (by decide)
    have m3371 : 3371∉S := off (by decide) (by decide)
    have m4583 : 4583∉S := off (by decide) (by decide)
    have m6007 : 6007∉S := down m751 prime751 (by decide) (by decide) (by decide)
    have m6091 : 6091∉S := down m1523 prime1523 (by decide) (by decide) (by decide)
    have m6121 : 6121∉S := down m3061 prime3061 (by decide) (by decide) (by decide)
    have m6143 : 6143∉S := off (by decide) (by decide)
    have m6737 : 6737∉S := off (by decide) (by decide)
    have m9007 : 9007∉S := down m563 prime563 (by decide) (by decide) (by decide)
    have m9011 : 9011∉S := off (by decide) (by decide)
    have m9137 : 9137∉S := off (by decide) (by decide)
    have m9187 : 9187∉S := down m2297 prime2297 (by decide) (by decide) (by decide)
    have m12241 : 12241∉S := down m6121 prime6121 (by decide) (by decide) (by decide)
    have m13487 : 13487∉S := off (by decide) (by decide)
    have m13781 : 13781∉S := off (by decide) (by decide)
    have m18013 : 18013∉S := down m9007 prime9007 (by decide) (by decide) (by decide)
    have m18047 : 18047∉S := off (by decide) (by decide)
    have m18371 : 18371∉S := off (by decide) (by decide)
    have m24481 : 24481∉S := down m12241 prime12241 (by decide) (by decide) (by decide)
    have m24571 : 24571∉S := down m6143 prime6143 (by decide) (by decide) (by decide)
    have m26947 : 26947∉S := down m6737 prime6737 (by decide) (by decide) (by decide)
    have m26951 : 26951∉S := off (by decide) (by decide)
    have m27011 : 27011∉S := off (by decide) (by decide)
    have m36527 : 36527∉S := off (by decide) (by decide)
    have m36551 : 36551∉S := off (by decide) (by decide)
    have m36671 : 36671∉S := off (by decide) (by decide)
    have m36767 : 36767∉S := off (by decide) (by decide)
    have m36857 : 36857∉S := off (by decide) (by decide)
    have m48767 : 48767∉S := off (by decide) (by decide)
    have m48991 : 48991∉S := down m1531 prime1531 (by decide) (by decide) (by decide)
    have m53861 : 53861∉S := off (by decide) (by decide)
    have m53951 : 53951∉S := off (by decide) (by decide)
    have m55127 : 55127∉S := off (by decide) (by decide)
    have m72031 : 72031∉S := down m2251 prime2251 (by decide) (by decide) (by decide)
    have m73091 : 73091∉S := off (by decide) (by decide)
    have m73327 : 73327∉S := down m4583 prime4583 (by decide) (by decide) (by decide)
    have m73483 : 73483∉S := down m18371 prime18371 (by decide) (by decide) (by decide)
    have m79241 : 79241∉S := off (by decide) (by decide)
    have m97927 : 97927∉S := down m12241 prime12241 (by decide) (by decide) (by decide)
    have m98047 : 98047∉S := down m383 prime383 (by decide) (by decide) (by decide)
    apply finish (V:=v0) ?_ tail cert0
    intro r hr
    obtain ⟨mem,small⟩ := mem_filter.mp hr
    have cover0 : ∀q∈([]:List ℕ),q∈S → q∈v0 := by simp
    have cover1 := cons_covered (p:=98047) (fun h => (m98047 h).elim) cover0
    have cover2 := cons_covered (p:=97927) (fun h => (m97927 h).elim) cover1
    have cover3 := cons_covered (p:=79241) (fun h => (m79241 h).elim) cover2
    have cover4 := cons_covered (p:=73483) (fun h => (m73483 h).elim) cover3
    have cover5 := cons_covered (p:=73327) (fun h => (m73327 h).elim) cover4
    have cover6 := cons_covered (p:=73091) (fun h => (m73091 h).elim) cover5
    have cover7 := cons_covered (p:=72031) (fun h => (m72031 h).elim) cover6
    have cover8 := cons_covered (p:=55127) (fun h => (m55127 h).elim) cover7
    have cover9 := cons_covered (p:=53951) (fun h => (m53951 h).elim) cover8
    have cover10 := cons_covered (p:=53861) (fun h => (m53861 h).elim) cover9
    have cover11 := cons_covered (p:=48991) (fun h => (m48991 h).elim) cover10
    have cover12 := cons_covered (p:=48767) (fun h => (m48767 h).elim) cover11
    have cover13 := cons_covered (p:=36857) (fun h => (m36857 h).elim) cover12
    have cover14 := cons_covered (p:=36767) (fun h => (m36767 h).elim) cover13
    have cover15 := cons_covered (p:=36671) (fun h => (m36671 h).elim) cover14
    have cover16 := cons_covered (p:=36551) (fun h => (m36551 h).elim) cover15
    have cover17 := cons_covered (p:=36527) (fun h => (m36527 h).elim) cover16
    have cover18 := cons_covered (p:=27011) (fun h => (m27011 h).elim) cover17
    have cover19 := cons_covered (p:=26951) (fun h => (m26951 h).elim) cover18
    have cover20 := cons_covered (p:=26947) (fun h => (m26947 h).elim) cover19
    have cover21 := cons_covered (p:=24571) (fun h => (m24571 h).elim) cover20
    have cover22 := cons_covered (p:=24481) (fun h => (m24481 h).elim) cover21
    have cover23 := cons_covered (p:=18371) (fun h => (m18371 h).elim) cover22
    have cover24 := cons_covered (p:=18047) (fun h => (m18047 h).elim) cover23
    have cover25 := cons_covered (p:=18013) (fun h => (m18013 h).elim) cover24
    have cover26 := cons_covered (p:=16381) (fun _ => by norm_num [v0]) cover25
    have cover27 := cons_covered (p:=13781) (fun h => (m13781 h).elim) cover26
    have cover28 := cons_covered (p:=13487) (fun h => (m13487 h).elim) cover27
    have cover29 := cons_covered (p:=12241) (fun h => (m12241 h).elim) cover28
    have cover30 := cons_covered (p:=9187) (fun h => (m9187 h).elim) cover29
    have cover31 := cons_covered (p:=9137) (fun h => (m9137 h).elim) cover30
    have cover32 := cons_covered (p:=9011) (fun h => (m9011 h).elim) cover31
    have cover33 := cons_covered (p:=9007) (fun h => (m9007 h).elim) cover32
    have cover34 := cons_covered (p:=8191) (fun _ => by norm_num [v0]) cover33
    have cover35 := cons_covered (p:=6737) (fun h => (m6737 h).elim) cover34
    have cover36 := cons_covered (p:=6143) (fun h => (m6143 h).elim) cover35
    have cover37 := cons_covered (p:=6121) (fun h => (m6121 h).elim) cover36
    have cover38 := cons_covered (p:=6091) (fun h => (m6091 h).elim) cover37
    have cover39 := cons_covered (p:=6007) (fun h => (m6007 h).elim) cover38
    have cover40 := cons_covered (p:=4583) (fun h => (m4583 h).elim) cover39
    have cover41 := cons_covered (p:=3371) (fun h => (m3371 h).elim) cover40
    have cover42 := cons_covered (p:=3061) (fun h => (m3061 h).elim) cover41
    have cover43 := cons_covered (p:=2297) (fun h => (m2297 h).elim) cover42
    have cover44 := cons_covered (p:=2251) (fun h => (m2251 h).elim) cover43
    have cover45 := cons_covered (p:=1531) (fun h => (m1531 h).elim) cover44
    have cover46 := cons_covered (p:=1523) (fun h => (m1523 h).elim) cover45
    have cover47 := cons_covered (p:=1123) (fun h => (m1123 h).elim) cover46
    have cover48 := cons_covered (p:=761) (fun h => (m761 h).elim) cover47
    have cover49 := cons_covered (p:=751) (fun h => (m751 h).elim) cover48
    have cover50 := cons_covered (p:=563) (fun h => (m563 h).elim) cover49
    have cover51 := cons_covered (p:=383) (fun h => (m383 h).elim) cover50
    have cover52 := cons_covered (p:=281) (fun h => (m281 h).elim) cover51
    have cover53 := cons_covered (p:=191) (fun _ => by norm_num [v0]) cover52
    have cover54 := cons_covered (p:=127) (fun h => (m127 h).elim) cover53
    have cover55 := cons_covered (p:=47) (fun h => (m47 h).elim) cover54
    exact cover55 r (pool r mem small) mem
  · have no191 : 191∉S := m191
    have m281 : 281∉S := down m47 prime47 (by decide) (by decide) (by decide)
    have m563 : 563∉S := down m47 prime47 (by decide) (by decide) (by decide)
    have m751 : 751∉S := down m47 prime47 (by decide) (by decide) (by decide)
    have m761 : 761∉S := down m127 prime127 (by decide) (by decide) (by decide)
    have m1123 : 1123∉S := down m281 prime281 (by decide) (by decide) (by decide)
    have m1523 : 1523∉S := down m127 prime127 (by decide) (by decide) (by decide)
    have m2251 : 2251∉S := down m563 prime563 (by decide) (by decide) (by decide)
    have m3371 : 3371∉S := down m281 prime281 (by decide) (by decide) (by decide)
    have m4583 : 4583∉S := down no191 prime191 (by decide) (by decide) (by decide)
    have m6007 : 6007∉S := down m751 prime751 (by decide) (by decide) (by decide)
    have m6091 : 6091∉S := down m1523 prime1523 (by decide) (by decide) (by decide)
    have m6737 : 6737∉S := down m1123 prime1123 (by decide) (by decide) (by decide)
    have m9007 : 9007∉S := down m563 prime563 (by decide) (by decide) (by decide)
    have m9011 : 9011∉S := down m751 prime751 (by decide) (by decide) (by decide)
    have m9137 : 9137∉S := down m1523 prime1523 (by decide) (by decide) (by decide)
    have m13487 : 13487∉S := down m281 prime281 (by decide) (by decide) (by decide)
    have m18013 : 18013∉S := down m9007 prime9007 (by decide) (by decide) (by decide)
    have m18047 : 18047∉S := down m47 prime47 (by decide) (by decide) (by decide)
    have m26947 : 26947∉S := down m6737 prime6737 (by decide) (by decide) (by decide)
    have m26951 : 26951∉S := down m1123 prime1123 (by decide) (by decide) (by decide)
    have m27011 : 27011∉S := down m2251 prime2251 (by decide) (by decide) (by decide)
    have m36527 : 36527∉S := down m761 prime761 (by decide) (by decide) (by decide)
    have m36551 : 36551∉S := down m1523 prime1523 (by decide) (by decide) (by decide)
    have m36671 : 36671∉S := down no191 prime191 (by decide) (by decide) (by decide)
    have m48767 : 48767∉S := down m127 prime127 (by decide) (by decide) (by decide)
    have m53861 : 53861∉S := down no191 prime191 (by decide) (by decide) (by decide)
    have m53951 : 53951∉S := down m281 prime281 (by decide) (by decide) (by decide)
    have m72031 : 72031∉S := down m2251 prime2251 (by decide) (by decide) (by decide)
    have m73091 : 73091∉S := down m6091 prime6091 (by decide) (by decide) (by decide)
    have m73327 : 73327∉S := down m4583 prime4583 (by decide) (by decide) (by decide)
    have m79241 : 79241∉S := down m281 prime281 (by decide) (by decide) (by decide)
    apply finish (V:=v1) ?_ tail cert1
    intro r hr
    obtain ⟨mem,small⟩ := mem_filter.mp hr
    have cover0 : ∀q∈([]:List ℕ),q∈S → q∈v1 := by simp
    have cover1 := cons_covered (p:=98047) (fun _ => by norm_num [v1]) cover0
    have cover2 := cons_covered (p:=97927) (fun _ => by norm_num [v1]) cover1
    have cover3 := cons_covered (p:=79241) (fun h => (m79241 h).elim) cover2
    have cover4 := cons_covered (p:=73483) (fun _ => by norm_num [v1]) cover3
    have cover5 := cons_covered (p:=73327) (fun h => (m73327 h).elim) cover4
    have cover6 := cons_covered (p:=73091) (fun h => (m73091 h).elim) cover5
    have cover7 := cons_covered (p:=72031) (fun h => (m72031 h).elim) cover6
    have cover8 := cons_covered (p:=55127) (fun _ => by norm_num [v1]) cover7
    have cover9 := cons_covered (p:=53951) (fun h => (m53951 h).elim) cover8
    have cover10 := cons_covered (p:=53861) (fun h => (m53861 h).elim) cover9
    have cover11 := cons_covered (p:=48991) (fun _ => by norm_num [v1]) cover10
    have cover12 := cons_covered (p:=48767) (fun h => (m48767 h).elim) cover11
    have cover13 := cons_covered (p:=36857) (fun _ => by norm_num [v1]) cover12
    have cover14 := cons_covered (p:=36767) (fun _ => by norm_num [v1]) cover13
    have cover15 := cons_covered (p:=36671) (fun h => (m36671 h).elim) cover14
    have cover16 := cons_covered (p:=36551) (fun h => (m36551 h).elim) cover15
    have cover17 := cons_covered (p:=36527) (fun h => (m36527 h).elim) cover16
    have cover18 := cons_covered (p:=27011) (fun h => (m27011 h).elim) cover17
    have cover19 := cons_covered (p:=26951) (fun h => (m26951 h).elim) cover18
    have cover20 := cons_covered (p:=26947) (fun h => (m26947 h).elim) cover19
    have cover21 := cons_covered (p:=24571) (fun _ => by norm_num [v1]) cover20
    have cover22 := cons_covered (p:=24481) (fun _ => by norm_num [v1]) cover21
    have cover23 := cons_covered (p:=18371) (fun _ => by norm_num [v1]) cover22
    have cover24 := cons_covered (p:=18047) (fun h => (m18047 h).elim) cover23
    have cover25 := cons_covered (p:=18013) (fun h => (m18013 h).elim) cover24
    have cover26 := cons_covered (p:=16381) (fun _ => by norm_num [v1]) cover25
    have cover27 := cons_covered (p:=13781) (fun _ => by norm_num [v1]) cover26
    have cover28 := cons_covered (p:=13487) (fun h => (m13487 h).elim) cover27
    have cover29 := cons_covered (p:=12241) (fun _ => by norm_num [v1]) cover28
    have cover30 := cons_covered (p:=9187) (fun _ => by norm_num [v1]) cover29
    have cover31 := cons_covered (p:=9137) (fun h => (m9137 h).elim) cover30
    have cover32 := cons_covered (p:=9011) (fun h => (m9011 h).elim) cover31
    have cover33 := cons_covered (p:=9007) (fun h => (m9007 h).elim) cover32
    have cover34 := cons_covered (p:=8191) (fun _ => by norm_num [v1]) cover33
    have cover35 := cons_covered (p:=6737) (fun h => (m6737 h).elim) cover34
    have cover36 := cons_covered (p:=6143) (fun _ => by norm_num [v1]) cover35
    have cover37 := cons_covered (p:=6121) (fun _ => by norm_num [v1]) cover36
    have cover38 := cons_covered (p:=6091) (fun h => (m6091 h).elim) cover37
    have cover39 := cons_covered (p:=6007) (fun h => (m6007 h).elim) cover38
    have cover40 := cons_covered (p:=4583) (fun h => (m4583 h).elim) cover39
    have cover41 := cons_covered (p:=3371) (fun h => (m3371 h).elim) cover40
    have cover42 := cons_covered (p:=3061) (fun _ => by norm_num [v1]) cover41
    have cover43 := cons_covered (p:=2297) (fun _ => by norm_num [v1]) cover42
    have cover44 := cons_covered (p:=2251) (fun h => (m2251 h).elim) cover43
    have cover45 := cons_covered (p:=1531) (fun _ => by norm_num [v1]) cover44
    have cover46 := cons_covered (p:=1523) (fun h => (m1523 h).elim) cover45
    have cover47 := cons_covered (p:=1123) (fun h => (m1123 h).elim) cover46
    have cover48 := cons_covered (p:=761) (fun h => (m761 h).elim) cover47
    have cover49 := cons_covered (p:=751) (fun h => (m751 h).elim) cover48
    have cover50 := cons_covered (p:=563) (fun h => (m563 h).elim) cover49
    have cover51 := cons_covered (p:=383) (fun _ => by norm_num [v1]) cover50
    have cover52 := cons_covered (p:=281) (fun h => (m281 h).elim) cover51
    have cover53 := cons_covered (p:=191) (fun h => (no191 h).elim) cover52
    have cover54 := cons_covered (p:=127) (fun h => (m127 h).elim) cover53
    have cover55 := cons_covered (p:=47) (fun h => (m47 h).elim) cover54
    exact cover55 r (pool r mem small) mem
end Forest43Gap

/- The seventh-cyclotomic split identifies the one-charge 43 component. -/
namespace Forest43Gap

/- Once the 43 component contains 11 as well, its stripped mass is in the forbidden gap. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem phases {u a i j : ℕ} {X Y : ℚ} (hu : 14≤u) (more : u<a) (hj : j≤9)
    (first : ((2:ℚ)^u+1)*X=2^i*3^j)
    (total : (2:ℚ)^14*(2^a+1)*X*Y=3^9*2^a) (oneX : 1≤X) (minY : 48/43≤Y) :
    j=7 ∧ (129:ℚ)/128<Y*(43/48) ∧ Y*(43/48)<128/127 := by
  let K : ℚ := 2^u
  let H : ℚ := 2^a
  have kmin : 16384≤K := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) hu
  have hpos : 0<H := by dsimp [H]; positivity
  have ltKH : K<H := pow_lt_pow_right₀ (by norm_num : (1:ℚ)<2) more
  change (K+1)*X=2^i*3^j at first
  change (2:ℚ)^14*(H+1)*X*Y=3^9*H at total
  norm_num at total
  have posXY : 0<X*Y := mul_pos (by linarith) (by linarith)
  have cap : 16384*(X*Y)<19683 := by
    by_contra! no
    have t := mul_le_mul_of_nonneg_right no hpos.le
    nlinarith only [t,total,posXY]
  have xc : X<11/10 := by
    have t := mul_le_mul_of_nonneg_left minY (by linarith : 0≤X)
    linarith
  have lo : (2:ℚ)^u < 2^i*3^j := by
    change K<_
    rw [←first]
    nlinarith only [oneX,mul_nonneg (show 0≤K by linarith) (sub_nonneg.mpr oneX)]
  have hi : 8*((2:ℚ)^i*3^j)<9*2^u := by
    change _<9*K
    rw [←first]
    have t := mul_lt_mul_of_pos_left xc (show 0<K+1 by linarith)
    linarith
  obtain ⟨seven,exponent⟩ := ThirteenPhase.dyadic_interval hj (by exact_mod_cast lo) (by exact_mod_cast hi)
  have pk : K=2^i*2048 := by
    dsimp only [K]
    rw [←exponent,pow_add]
    norm_num
  rw [seven] at first
  norm_num at first
  have one : 2048*(K+1)*X=2187*K := by linarith
  have same : 8*K*(H+1)*Y=9*H*(K+1) := by
    have t := congrArg (fun r : ℚ => r*(K+1)) total
    have s := congrArg (fun r : ℚ => 8*(H+1)*Y*r) one
    nlinarith only [t,s]
  have yl : 9/8<Y := by
    by_contra! small
    have t := mul_le_mul_of_nonneg_left small (show 0≤8*K*(H+1) by positivity)
    nlinarith only [t,same,ltKH]
  have yu : 8*K*Y<9*(K+1) := by
    by_contra! high
    have t := mul_le_mul_of_nonneg_right high (show 0≤H+1 by linarith)
    nlinarith only [t,same,kmin]
  have limit := mul_nonneg (sub_nonneg.mpr kmin) (show 0≤8*Y-9 by linarith)
  exact ⟨seven,by linarith,by nlinarith only [limit,yu]⟩

end Forest43Gap

/- The allocation of 43 and its successor 11 in the two factors of 2^(7u)+1.
Restoring the two stripped primes gives the allocation at total ternary budget
nine from ThirteenEleven. Removing both nodes preserves closure in the second
source, including closure at 11 and 43. -/
namespace Thirteen43Allocation
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
abbrev weight (S : Finset ℕ) : ℚ := ∏p∈S,(1+1/(p:ℚ))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
structure Branch (a u : ℕ) where
  X : Finset ℕ
  Y : Finset ℕ
  S : Finset ℕ
  i : ℕ
  j : ℕ
  jle : j≤9
  first : ((2:ℚ)^u+1)*weight X = 2^i*3^j
  total : (2:ℚ)^14*(2^a+1)*weight X*weight Y=3^9*2^a
  oneX : 1≤weight X
  minY : 48/43≤weight Y
  removed : weight Y*(43/48)=weight S
  prime : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3
  child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S
  unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ∀q∈S,c∣p+1 → c∣q+1 → p=q
  square : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ¬c*c∣p+1
  budget : j=7 → (∑p∈S,(p+1).factorization 3)≤1
  k : ℕ
  l : ℕ
  powers : i+k=a-14 ∧ j+l=9
  exactRemaining : ((2^(7*u)+1)/(2^u+1)/43)*48*(∏p∈S,(p+1))=2^k*3^l*(∏p∈S,p)
  oneRemaining : j=7 → ((2^(7*u)+1)/(2^u+1)/43)*16*(∏p∈S,(p+1))=2^k*3*(∏p∈S,p)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem seed_product (u : ℕ) :
    (2^u+1)*((2^(7*u)+1)/(2^u+1)) = 2^(7*u)+1 := by
  apply Nat.mul_div_cancel'
  rw [Nat.mul_comm 7 u,pow_mul]
  simpa only [one_pow] using (by decide : Odd 7).nat_add_dvd_pow_add_pow (2^u) 1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem residue_43 {a : ℕ} (h : 43∣2^a+1) : a%14=7 := by
  have small : 2^a ≡ 2^(a%14) [MOD 43] := by
    calc 2^a = (2^14)^(a/14)*2^(a%14) := by rw [← pow_mul,← pow_add]; congr 1; omega
         _ ≡ 1^(a/14)*2^(a%14) [MOD 43] :=
           ((show 2^14 ≡ 1 [MOD 43] by decide).pow _).mul_right _
         _ = _ := by simp
  have hd := Nat.modEq_zero_iff_dvd.mp ((small.add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr h))
  have table : ∀ t : Fin 14, 43∣2^t.val+1 → t.val=7 := by decide
  exact table ⟨a%14,by omega⟩ hd

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem in_second {u : ℕ} (odd : Odd u) (no7 : ¬7∣u) :
    43∣(2^(7*u)+1)/(2^u+1) := by
  have both : 43∣2^(7*u)+1 := by
    rw [pow_mul]
    exact (by decide : 43∣2^7+1).trans
      (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^7) 1)
  have first : ¬43∣2^u+1 := fun h => no7 ⟨2*(u/14)+1,by have := residue_43 h; omega⟩
  rw [← seed_product] at both
  exact ((by decide : Nat.Prime 43).dvd_mul.mp both).resolve_left first

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem two_sources {R : Finset ℕ} {a u : ℕ} (floor : 16≤a) (au : a=7*u)
    (odd : Odd u) (no7 : ¬7∣u) (pr : ∀p∈R,p.Prime ∧ p≠2 ∧ p≠3)
    (glob : (2^a+1)*2^15*(∏p∈R,(p+1))=2^(a+1)*3^9*(∏p∈R,p)) :
    ∃ X⊆R, ∃ i j k l : ℕ, 43∈R\X ∧ 11∈R\X ∧
      (2^u+1)*(∏p∈X,(p+1))=2^i*3^j*(∏p∈X,p) ∧
      ((2^(7*u)+1)/(2^u+1))*(∏p∈R\X,(p+1))=2^k*3^l*(∏p∈R\X,p) ∧
      i+k=a-14 ∧ j+l=9 := by
  have idx : a+1=15+(a-14) := by omega
  have eq : (2^u+1)*((2^(7*u)+1)/(2^u+1))*(∏p∈R,(p+1))=2^(a-14)*3^9*(∏p∈R,p) := by
    rw [seed_product,←au]
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^15)
    conv_rhs at glob => rw [idx,pow_add]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using glob
  obtain ⟨X,sub,i,j,k,l,bx,cy,s2,s3⟩ := ThirteenEleven.allocation pr eq
  have yp : ∀p∈R\X,p.Prime := fun p m => (pr p (Finset.mem_sdiff.mp m).1).1
  have y43 := ThirteenEleven.source_divisor yp cy (by decide : Nat.Prime 43)
    (by decide) (by decide) (in_second odd no7)
  have y11 := (ThirteenEleven.forest_facts yp cy (by decide : Nat.Prime 11)
    (by decide) (by decide)).1 43 y43 (by decide)
  exact ⟨X,sub,i,j,k,l,y43,y11,bx,cy,s2,s3⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem trimmed {Y : Finset ℕ} {D k l : ℕ}
    (pr : ∀p∈Y,p.Prime ∧ p≠2 ∧ p≠3) (y43 : 43∈Y) (y11 : 11∈Y)
    (div : 43∣D) (cy : D*(∏p∈Y,(p+1))=2^k*3^l*(∏p∈Y,p)) :
    let S := (Y.erase 11).erase 43
    (∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S) ∧
    (∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ∀q∈S,c∣p+1 → c∣q+1 → p=q) ∧
    (∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ¬c*c∣p+1) ∧
    (l=2 → (∑p∈S,(p+1).factorization 3)≤1) := by
  let S := (Y.erase 11).erase 43
  have sub : S⊆Y := fun _ m => mem_of_mem_erase (mem_of_mem_erase m)
  have yp : ∀p∈Y,p.Prime := fun p m => (pr p m).1
  have no43 := (ThirteenEleven.forest_facts yp cy (by decide : Nat.Prime 43) (by decide) (by decide)).2.2.2 div
  have only := (ThirteenEleven.forest_facts yp cy (by decide : Nat.Prime 11) (by decide) (by decide)).2.1
  refine ⟨?_,?_,?_,?_⟩
  · intro c hc c2 c3 p mp edge
    have mem := (ThirteenEleven.forest_facts yp cy hc c2 c3).1 p (sub mp) edge
    have c43 : c≠43 := fun h => no43 p (sub mp) (h ▸ edge)
    have c11 : c≠11 := by
      rintro rfl
      have eq := only p (sub mp) 43 y43 edge (by decide)
      exact (mem_erase.mp mp).1 eq
    exact mem_erase.mpr ⟨c43,mem_erase.mpr ⟨c11,mem⟩⟩
  · intro c hc c2 c3 p mp q mq
    exact (ThirteenEleven.forest_facts yp cy hc c2 c3).2.1 p (sub mp) q (sub mq)
  · intro c hc c2 c3 p mp
    exact (ThirteenEleven.forest_facts yp cy hc c2 c3).2.2.1 p (sub mp)
  · intro hl
    have val := ThirteenEleven.pool_valuation yp cy 3
    have no : 3∉Y := fun m => (pr 3 m).2.2 rfl
    simp only [show ¬(3:ℕ)=2 by decide,if_false,if_true,no,zero_add,add_zero] at val
    have split := Finset.sum_erase_add Y (fun p : ℕ => (p+1).factorization 3) y11
    have one : (12:ℕ).factorization 3=1 := by decide +kernel
    change _ + (12:ℕ).factorization 3 = _ at split
    rw [one] at split
    have small := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => (p+1).factorization 3)
      (Finset.erase_subset 43 (Y.erase 11)) (fun _ _ _ => Nat.zero_le _)
    omega

/- Removing 43 and 11 cancels both denominator primes. The numerator at
43 supplies 11, so only a division by 43 is required in the source. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem trimmed_balance {Y : Finset ℕ} {D k l : ℕ} (y43 : 43∈Y) (y11 : 11∈Y)
    (div : 43∣D) (cy : D*(∏p∈Y,(p+1))=2^k*3^l*(∏p∈Y,p)) :
    let S := (Y.erase 11).erase 43
    (D/43)*48*(∏p∈S,(p+1))=2^k*3^l*(∏p∈S,p) ∧
      (l=2 → (D/43)*16*(∏p∈S,(p+1))=2^k*3*(∏p∈S,p)) := by
  let S := (Y.erase 11).erase 43
  have in43 : 43∈Y.erase 11 := mem_erase.mpr ⟨by decide,y43⟩
  have numerator : (∏p∈Y,(p+1)) = (12*44)*(∏p∈S,(p+1)) := by
    rw [←mul_prod_erase Y (fun p : ℕ => p+1) y11,←mul_prod_erase (Y.erase 11) (fun p : ℕ => p+1) in43]
    change 12*(44*_)=(12*44)*_
    ring
  have denominator : (∏p∈Y,p) = (11*43)*(∏p∈S,p) := by
    rw [←mul_prod_erase Y (fun p : ℕ => p) y11,←mul_prod_erase (Y.erase 11) (fun p : ℕ => p) in43]
    ring
  rw [numerator,denominator] at cy
  have canc : 43*(D/43)=D := Nat.mul_div_cancel' div
  rw [←canc] at cy
  have eq : (D/43)*48*(∏p∈S,(p+1))=2^k*3^l*(∏p∈S,p) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<11*43)
    linear_combination cy
  refine ⟨eq,?_⟩
  rintro rfl
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<3)
  linear_combination eq

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem trimmed_subset {U X : Finset ℕ} :
    (((insert 11 (insert 43 U) \ X).erase 11).erase 43)⊆U := by
  intro p m
  obtain ⟨n43,m⟩ := mem_erase.mp m
  obtain ⟨n11,m⟩ := mem_erase.mp m
  rcases mem_insert.mp (mem_sdiff.mp m).1 with h|m
  · exact (n11 h).elim
  · exact (mem_insert.mp m).resolve_left n43

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem branch {a u : ℕ} {U : Finset ℕ} (floor : 16≤a) (au : a=7*u)
    (odd : Odd u) (no7 : ¬7∣u)
    (pr : ∀p∈U,p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠43 ∧ p∉({3,5,7,13,17,19,103,617,398581}:Finset ℕ))
    (bal : (2^a+1)*2^19*(∏p∈U,(p+1))=2^(a+1)*(3^8*43)*(∏p∈U,p)) :
    Nonempty (Branch a u) := by
  let R := insert 11 (insert 43 U)
  have no43 : 43∉U := fun m => (pr 43 m).2.2.2.1 rfl
  have no11 : 11∉insert 43 U := by
    simp only [mem_insert]
    rintro (h|m)
    · omega
    · exact (pr 11 m).2.2.1 rfl
  have rp : ∀p∈R,p.Prime ∧ p≠2 ∧ p≠3 := by
    intro p h
    rcases mem_insert.mp h with rfl|rest
    · decide
    rcases mem_insert.mp rest with rfl|m
    · decide
    exact ⟨(pr p m).1,(pr p m).2.1,fun e => (pr p m).2.2.2.2 (by simp [e])⟩
  have glob : (2^a+1)*2^15*(∏p∈R,(p+1))=2^(a+1)*3^9*(∏p∈R,p) := by
    dsimp only [R]
    rw [prod_insert no11,prod_insert no43,prod_insert no11,prod_insert no43]
    linear_combination 33*bal
  obtain ⟨X,sub,i,j,k,l,y43,y11,bx,cy,s2,s3⟩ := two_sources floor au odd no7 rp glob
  let Y := R\X
  let S := (Y.erase 11).erase 43
  have yp : ∀p∈Y,p.Prime ∧ p≠2 ∧ p≠3 := fun p m => rp p (mem_sdiff.mp m).1
  have sp : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3 := fun p m => yp p (mem_of_mem_erase (mem_of_mem_erase m))
  obtain ⟨child,unique,square,budget⟩ := trimmed yp y43 y11 (in_second odd no7) cy
  obtain ⟨remain,oneRemain⟩ := trimmed_balance y43 y11 (in_second odd no7) cy
  have first := ThirteenPhase.scalar (fun p m => (rp p (sub m)).1.pos) bx
  push_cast at first
  have g := ThirteenPhase.scalar (fun p m => (rp p m).1.pos) glob
  push_cast at g
  rw [pow_succ] at g
  have total : (2:ℚ)^14*(2^a+1)*weight X*weight Y=3^9*2^a := by
    rw [mul_assoc,ThirteenPhase.wt_sdiff sub]
    linear_combination g/2
  have firstErase := ThirteenPhase.eleven_weight y11
  have second : 43∈Y.erase 11 := mem_erase.mpr ⟨by decide,y43⟩
  have secondErase := Finset.prod_erase_mul (s:=Y.erase 11) (f:=fun p : ℕ => 1+1/(p:ℚ)) second
  change weight S*(1+1/(43:ℚ))=weight (Y.erase 11) at secondErase
  have removed : weight Y*(43/48)=weight S := by
    change weight Y=weight (Y.erase 11)*(12/11) at firstErase
    rw [firstErase,←secondErase]
    ring
  have minY : 48/43≤weight Y := by
    have one : 1≤weight S := ThirteenPhase.weight_one_le S
    linarith
  exact ⟨⟨X,Y,S,i,j,by omega,first,total,ThirteenPhase.weight_one_le X,minY,removed,
    sp,child,unique,square,fun seven => budget (by omega),k,l,⟨s2,s3⟩,remain,
    fun seven => oneRemain (by omega)⟩⟩

end Thirteen43Allocation

/- The repeated-prime exponent thirteen admits no input with 43 in the dyadic seed. -/
namespace OMA.Thirteen43
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem no_seed_43 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p)
    (bal : Balance a U) (floor : 16≤a)
    (sieve : ∀d∈({21,35,63,77,91}:Finset ℕ), a%(2*d)≠d) : ¬43∣2^a+1 := by
  intro seed
  obtain ⟨u,au,odd,no7,hu⟩ := large_quotient pr bal floor sieve seed
  obtain ⟨b⟩ := Thirteen43Allocation.branch floor au odd no7 pr bal
  obtain ⟨seven,low,high⟩ := Forest43Gap.phases hu (by omega : u<a) b.jle b.first b.total b.oneX b.minY
  rw [b.removed] at low high
  exact (not_lt_of_ge low.le) (Forest43Gap.mass_gap b.prime b.child b.unique b.square (b.budget seven) high)

end OMA.Thirteen43

/- A zero-ternary-charge forest has no mass just below 257/256. -/
namespace Thirteen43SmallSource
open Finset

abbrev mass (S : Finset ℕ) : ℚ := ∏p∈S,(1+1/(p:ℚ))

private def supportList : List ℕ := [47,127,191,281,383,563,751,761,1123,1523,1531,2251,2297,3061,3371,4583,6007,6091,6121,6143,6737,8191,9007,9011,9137,9187,12241,13487,13781,16381,18013,18047,18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]
private def possible : Finset ℕ := {1531,2251,3061,6007,6091,6121,8191,9007,9187,12241,16381,18013,24481,24571,26947,48991,72031,73327,73483,97927,98047}

private theorem finite_filter :
    ∀p∈supportList, 256<p → ¬3∣p+1 → ¬47∣p+1 → ¬281∣p+1 → p∈possible := by decide +kernel

private theorem checked_cap :
    mass possible*((100002:ℚ)/100000)^(possible.card+1)*(100002/99998)<2007/2000 := by
  norm_num [possible,mass,Finset.prod_insert,Finset.card_insert_of_notMem]

theorem mass_mono {T S : Finset ℕ} (sub : T⊆S) : mass T≤ mass S := by
  apply Finset.prod_le_prod_of_subset_of_one_le sub
  · intro p _; positivity
  · intro p _ _
    have : 0≤1/(p:ℚ) := by positivity
    linarith

set_option maxRecDepth 8192 in
theorem zero_gap {S : Finset ℕ}
    (prime : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (square : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ¬c*c∣p+1)
    (budget : (∑p∈S,(p+1).factorization 3)=0) (upper : mass S<257/256) :
    mass S<2007/2000 := by
  have cap : mass S≤((33:ℚ)/32)*(1+1/(2:ℚ)^32) := upper.le.trans (by norm_num)
  have one : (∑p∈S,(p+1).factorization 3)≤1 := by omega
  obtain ⟨large,_,tail⟩ := PhiTenLaw.metric prime child unique one cap
  have pool := PhiTenLaw.finite prime child square one large
  have minimum {p : ℕ} (m : p∈S) : 256<p := by
    by_contra! h
    have pos : (0:ℚ)<p := by exact_mod_cast (prime p m).1.pos
    have hp : (p:ℚ)≤256 := by exact_mod_cast h
    have lo := (mass_mono (singleton_subset_iff.mpr m)).trans_lt upper
    simp only [mass,Finset.prod_singleton] at lo
    have bad : (1:ℚ)/256 ≤ 1/p := one_div_le_one_div_of_le pos hp
    linarith
  have no3 {p : ℕ} (m : p∈S) : ¬3∣p+1 := by
    intro edge
    have v : 0 < (p+1).factorization 3 := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero p) edge
    have bound : (p+1).factorization 3 ≤ ∑q∈S,(q+1).factorization 3 :=
      single_le_sum (f:=fun q : ℕ => (q+1).factorization 3) (fun _ _ => Nat.zero_le _) m
    rw [budget] at bound
    exact (Nat.not_lt_of_ge bound) v
  let T := S.filter (·≤100000)
  have incl : T⊆possible := by
    intro p mem
    obtain ⟨m,le⟩ := mem_filter.mp mem
    apply finite_filter _ (pool p m le) (minimum m) (no3 m)
    · intro edge
      exact no3 (child 47 (by decide) (by decide) (by decide) p m edge) (by decide)
    · intro edge
      exact no3 (child 281 (by decide) (by decide) (by decide) p m edge) (by decide)
  have c := Nat.add_le_add_right (Finset.card_le_card incl) 1
  have pw := pow_le_pow_right₀ (show 1≤((100002:ℚ)/100000) by norm_num) c
  have pos : 0≤ mass possible := Finset.prod_nonneg fun p _ => by positivity
  exact lt_of_le_of_lt (tail.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul (mass_mono incl) pw (by positivity) pos) (by norm_num))) checked_cap

end Thirteen43SmallSource



/- Every nontrivial divisor part (2^t+1)/257 takes the full ternary budget. -/
namespace Thirteen43SmallSource
open Finset

private theorem alternatives {s i j : ℕ} (hj : j ≤ 7)
    (lo : 255*2^s < 256*(2^i*3^j)) (hi : 8*(2^i*3^j) < 9*2^s) :
    (j=0 ∧ i=s) ∨ j=7 := by
  let d := Nat.log 2 (3^j)
  have low : 2^d ≤ 3^j := Nat.pow_log_le_self 2 (by positivity)
  have high : 3^j < 2^(d+1) := Nat.lt_pow_succ_log_self (by decide) _
  have blo : 2^(i+d) ≤ 2^i*3^j := by rw [pow_add]; exact Nat.mul_le_mul_left _ low
  have bhi : 2^i*3^j < 2^(i+d+1) := by
    rw [Nat.add_assoc,pow_add]
    exact Nat.mul_lt_mul_of_pos_left high (by positivity)
  have hh : i+d < s+1 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_succ]
    omega
  have ll : s < i+d+2 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_succ]
    omega
  rcases (show s=i+d ∨ s=i+(d+1) by omega) with eq|eq
  · rw [eq,pow_add] at hi
    have hh' : 8*3^j < 9*2^d := by
      apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
      simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hi
    have finite : ∀ v : Fin 8, 8*3^v.val < 9*2^(Nat.log 2 (3^v.val)) →
        (v.val=0 ∧ Nat.log 2 (3^v.val)=0) ∨ v.val=7 := by decide +kernel
    rcases finite ⟨j,by omega⟩ hh' with ⟨zero,dd⟩|seven
    · left; refine ⟨zero,?_⟩; change d=0 at dd; omega
    · exact Or.inr seven
  · rw [eq,pow_add] at lo
    have low' : 255*2^(d+1) < 256*3^j := by
      apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
      simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using lo
    have finite : ∀v : Fin 8, ¬255*2^(Nat.log 2 (3^v.val)+1) < 256*3^v.val := by decide +kernel
    exact (finite ⟨j,by omega⟩ low').elim

theorem takes_seven {t i j : ℕ} {S : Finset ℕ} (ht : 16 ≤ t) (hj : j ≤ 7) (dv : 257∣2^t+1)
    (pr : ∀p∈S,p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (bal : ((2^t+1)/257)*(∏p∈S,(p+1))=2^i*3^j*(∏p∈S,p))
    (cap : mass S ≤ 27/25) : j=7 := by
  let s := t-8
  have ts : t=s+8 := by dsimp [s]; omega
  have s8 : 8 ≤ s := by dsimp [s]; omega
  let K : ℚ := 2^s
  have kp : 0 < K := by dsimp [K]; positivity
  have kl : 256 ≤ K := by
    change (2:ℚ)^8 ≤ 2^s
    exact pow_le_pow_right₀ (by norm_num) s8
  have split : (2:ℚ)^t=256*K := by rw [ts,pow_add]; dsimp [K]; ring
  have val := ThirteenPhase.scalar (fun p m => (pr p m).1.pos) bal
  change (((2^t+1)/257 : ℕ):ℚ)*mass S = ((2^i*3^j : ℕ):ℚ) at val
  have integral := Nat.mul_div_cancel' dv
  have req : (257:ℚ)*(((2^t+1)/257 : ℕ):ℚ)=(2:ℚ)^t+1 := by exact_mod_cast integral
  have eq : (256*K+1)*mass S=257*((2:ℚ)^i*3^j) := by
    rw [←split,←req,mul_assoc,val]; norm_cast
  have one : 1 ≤ mass S := ThirteenPhase.weight_one_le S
  have bpos : 0 ≤ 256*K+1 := by positivity
  have lower := mul_le_mul_of_nonneg_left one bpos
  have upper := mul_le_mul_of_nonneg_left cap bpos
  have lo : (255:ℚ)*K < 256*(2^i*3^j) := by nlinarith only [eq,lower,kp]
  have hi : 8*((2:ℚ)^i*3^j) < 9*K := by nlinarith only [eq,upper,kl]
  change (255:ℚ)*2^s < 256*(2^i*3^j) at lo
  change 8*((2:ℚ)^i*3^j) < 9*2^s at hi
  have loN : 255*2^s < 256*(2^i*3^j) := by exact_mod_cast lo
  have hiN : 8*(2^i*3^j) < 9*2^s := by exact_mod_cast hi
  rcases alternatives hj loN hiN with ⟨zero,is⟩|seven
  · have small : (256*K+1)*mass S=257*K := by simpa [zero,is,K] using eq
    have up : mass S < 257/256 := by
      by_contra! h
      have bad := mul_le_mul_of_nonneg_left h bpos
      nlinarith only [small,bad]
    have pv := ThirteenEleven.pool_valuation (fun p m => (pr p m).1) bal 3
    have no : 3∉S := fun m => (pr 3 m).2.2 rfl
    simp only [show ¬(3:ℕ)=2 by decide,if_false,if_true,no,add_zero,zero] at pv
    have budget : (∑p∈S,(p+1).factorization 3)=0 := by omega
    have forest := @ThirteenEleven.forest_facts S ((2^t+1)/257) i j (fun p m => (pr p m).1) bal
    have gap := zero_gap pr (fun c hc c2 c3 => (forest hc c2 c3).1)
      (fun c hc c2 c3 => (forest hc c2 c3).2.1) (fun c hc c2 c3 => (forest hc c2 c3).2.2.1) budget up
    have bad := mul_le_mul_of_nonneg_left gap.le bpos
    nlinarith only [small,bad,kl]
  · exact seven

end Thirteen43SmallSource



/- Reduced dyadic source factors of coprime odd index. -/
namespace Thirteen43SmallSource

def part (d : ℕ) := (256^d+1)/257

theorem base_dvd {d : ℕ} (od : Odd d) : 257 ∣ 256^d+1 := by
  simpa only [one_pow] using od.nat_add_dvd_pow_add_pow 256 1

theorem part_eq {d : ℕ} (od : Odd d) : 257*part d=256^d+1 :=
  Nat.mul_div_cancel' (base_dvd od)

theorem divides_part {d u : ℕ} (odd : Odd u) (du : d∣u) : part d ∣ part u := by
  obtain ⟨v,eq⟩ := du
  have both := Nat.odd_mul.mp (eq ▸ odd : Odd (d*v))
  have full : 256^d+1 ∣ 256^u+1 := by
    rw [eq,pow_mul]
    simpa only [one_pow] using both.2.nat_add_dvd_pow_add_pow (256^d) 1
  rw [←part_eq both.1,←part_eq odd] at full
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 257) full

private theorem divides_square {x c : ℕ} (pos : 1 ≤ x) (h : c∣x+1) : c∣x^2-1 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le pos
  apply h.trans
  refine ⟨t,?_⟩
  have id : (1+t)^2=(1+t+1)*t+1 := by ring
  omega

private theorem not_mod_255 {c r : ℕ} (pc : c.Prime) (cr : c∣256^r+1) (hd : c∣255) : False := by
  have one : 256 ≡ 1 [MOD c] := (show 256 ≡ 1 [MOD 255] by decide).of_dvd hd
  have cong : 256^r+1 ≡ 2 [MOD c] := by simpa using (one.pow r).add_right 1
  have two : c∣2 := Nat.modEq_zero_iff_dvd.mp (cong.symm.trans (Nat.modEq_zero_iff_dvd.mpr cr))
  have same := (Nat.prime_dvd_prime_iff_eq pc Nat.prime_two).mp two
  exact (by decide : ¬2∣255) (same ▸ hd)

set_option maxRecDepth 4096 in
theorem coprime_parts {p q u : ℕ} (odd : Odd u) (pu : p∣u) (qu : q∣u)
    (cp : p.Coprime q) (clean : ¬257∣part u) : (part p).Coprime (part q) := by
  apply Nat.coprime_of_dvd
  intro c pc hp hq
  have odd_of {r : ℕ} (d : r∣u) : Odd r := by
    obtain ⟨v,eq⟩ := d
    exact (Nat.odd_mul.mp (eq ▸ odd : Odd (r*v))).1
  have whole {r : ℕ} (d : r∣u) (h : c∣part r) : c∣256^r+1 := by
    rw [←part_eq (odd_of d)]
    exact h.mul_left _
  have square {r : ℕ} (h : c∣256^r+1) : c∣256^(2*r)-1 := by
    rw [Nat.mul_comm 2 r,pow_mul]
    exact divides_square (Nat.one_le_of_lt (pow_pos (by decide : 0 < 256) r)) h
  have gcddiv := Nat.dvd_gcd (square (whole pu hp)) (square (whole qu hq))
  rw [Nat.pow_sub_one_gcd_pow_sub_one,Nat.gcd_mul_left,cp.gcd_eq_one,mul_one] at gcddiv
  change c∣255*257 at gcddiv
  rcases pc.dvd_mul.mp gcddiv with bad|bad
  · exact not_mod_255 pc (whole pu hp) bad
  · have same := (Nat.prime_dvd_prime_iff_eq pc (by decide : Nat.Prime 257)).mp bad
    exact clean ((same ▸ hp).trans (divides_part odd pu))

end Thirteen43SmallSource



/- The quotient a/8 is a prime power in the case 257 divides the seed. -/
namespace Thirteen43SmallSource
open Finset

private theorem dyadic (u : ℕ) : 2^(8*u)=256^u := by rw [pow_mul]; rfl

set_option maxRecDepth 4096 in
theorem erase_seed {u : ℕ} {U : Finset ℕ} (odd : Odd u) (floor : 16 ≤ 8*u)
    (pr : ∀p∈U,p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠43 ∧ p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ))
    (bal : (2^(8*u)+1)*2^19*(∏p∈U,(p+1))=2^(8*u+1)*(3^8*43)*(∏p∈U,p)) :
    let R := U.erase 257
    (∀p∈R,p.Prime ∧ p≠2 ∧ p≠3) ∧ ¬257∣part u ∧
    part u*(∏p∈R,(p+1))=2^(8*u-19)*3^7*(∏p∈R,p) ∧ mass R ≤ 27/25 := by
  let R := U.erase 257
  have rp : ∀p∈R,p.Prime ∧ p≠2 ∧ p≠3 := by
    intro p m
    obtain ⟨a,b,_,_,bans⟩ := pr p (mem_of_mem_erase m)
    exact ⟨a,b,fun e => bans (by simp [e])⟩
  have pp : Nat.Prime 257 := by decide
  have hd : 257∣2^(8*u)+1 := by rw [dyadic]; exact base_dvd odd
  have mem : 257∈U := by
    have h := (hd.mul_right (2^19)).mul_right (∏p∈U,(p+1))
    rw [bal] at h
    rcases pp.dvd_mul.mp h with d|d
    · rcases pp.dvd_mul.mp d with d|d
      · exact ((by decide : ¬257∣2) (pp.dvd_of_dvd_pow d)).elim
      · exact ((by decide : ¬257∣3^8*43) d).elim
    · obtain ⟨q,m,e⟩ := pp.prime.exists_mem_finset_dvd d
      exact ((Nat.prime_dvd_prime_iff_eq pp (pr q m).1).mp e).symm ▸ m
  have hu : 19 ≤ 8*u := by obtain ⟨v,eq⟩ := odd; omega
  have norm : 8*u+1=(8*u-19)+20 := by omega
  have eq : part u*(∏p∈R,(p+1))=2^(8*u-19)*3^7*(∏p∈R,p) := by
    have h := bal
    rw [←mul_prod_erase U (fun p : ℕ => p+1) mem,
        ←mul_prod_erase U (fun p : ℕ => p) mem,dyadic,←part_eq odd,norm,pow_add] at h
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 257*2^19*258)
    change 257*2^19*258*(part u*(∏p∈U.erase 257,(p+1)))=
      257*2^19*258*(2^(8*u-19)*3^7*(∏p∈U.erase 257,p))
    linear_combination h
  have clean : ¬257∣part u := fun h => (Finset.notMem_erase 257 U)
    (ThirteenEleven.source_divisor (fun p m => (rp p m).1) eq pp (by decide) (by decide) h)
  have ex : 8*u=(8*u-19)+19 := by omega
  have poweq : (2:ℚ)^(8*u) = 2^(8*u-19)*524288 := by
    conv_lhs => rw [ex,pow_add]
    norm_num
  have w := ThirteenPhase.scalar (fun p m => (rp p m).1.pos) eq
  change (part u : ℚ)*mass R = ((2^(8*u-19)*3^7 : ℕ):ℚ) at w
  have pc : (257:ℚ)*(part u : ℚ)=(2:ℚ)^(8*u)+1 := by
    exact_mod_cast ((part_eq odd).trans (congrArg (·+1) (dyadic u).symm))
  have whole : ((2:ℚ)^(8*u-19)*524288+1)*mass R=562059*2^(8*u-19) := by
    rw [←poweq,←pc,mul_assoc,w]
    push_cast
    ring
  have cap : mass R ≤ 27/25 := by
    by_contra! neg
    have bad := mul_lt_mul_of_pos_left neg (show (0:ℚ)<2^(8*u-19)*524288+1 by positivity)
    have positive : (0:ℚ) ≤ 2^(8*u-19) := by positivity
    nlinarith only [whole,bad,positive]
  exact ⟨rp,clean,eq,cap⟩

theorem cannot_split {u n : ℕ} {R : Finset ℕ} (odd : Odd u)
    (pr : ∀p∈R,p.Prime ∧ p≠2 ∧ p≠3) (clean : ¬257∣part u)
    (eq : part u*(∏p∈R,(p+1))=2^n*3^7*(∏p∈R,p)) (cap : mass R ≤ 27/25)
    {p q : ℕ} (pbig : 2 ≤ p) (qbig : 2 ≤ q) (pu : p∣u) (qu : q∣u)
    (cop : p.Coprime q) : False := by
  have dvd := (coprime_parts odd pu qu cop clean).mul_dvd_of_dvd_of_dvd
    (divides_part odd pu) (divides_part odd qu)
  obtain ⟨D,du⟩ := dvd
  have triple : part p*(part q*D)*(∏p∈R,(p+1))=2^n*3^7*(∏p∈R,p) := by
    rw [←mul_assoc,←du]
    exact eq
  have get {d i j : ℕ} {S : Finset ℕ} (d2 : 2 ≤ d) (dU : d∣u) (jle : j ≤ 7)
      (sub : S⊆R) (src : part d*(∏p∈S,(p+1))=2^i*3^j*(∏p∈S,p)) : j=7 := by
    have od : Odd d := by obtain ⟨v,ev⟩ := dU; exact (Nat.odd_mul.mp (ev ▸ odd : Odd (d*v))).1
    apply takes_seven (t:=8*d) (i:=i) (S:=S) (by omega) jle
    · rw [dyadic]; exact base_dvd od
    · exact fun p m => pr p (sub m)
    · rw [dyadic]; exact src
    · exact (mass_mono sub).trans cap
  obtain ⟨X,sx,i,j,k,l,bx,cy,_,sum⟩ := ThirteenEleven.allocation pr triple
  have j7 := get pbig pu (by omega) sx bx
  have yp : ∀r∈R\X,r.Prime ∧ r≠2 ∧ r≠3 := fun r m => pr r (mem_sdiff.mp m).1
  obtain ⟨Y,sy,h,b,_,_,qy,_,_,sum2⟩ := ThirteenEleven.allocation yp cy
  have b7 := get qbig qu (by omega) (sy.trans Finset.sdiff_subset) qy
  omega

theorem prime_power {a : ℕ} {U : Finset ℕ} (floor : 16 ≤ a) (residue : a%16=8)
    (pr : ∀p∈U,p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠43 ∧ p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ))
    (bal : (2^a+1)*2^19*(∏p∈U,(p+1))=2^(a+1)*(3^8*43)*(∏p∈U,p)) :
    IsPrimePow (a/8) := by
  let u := a/8
  have au : a=8*u := by dsimp [u]; omega
  have big : 2 ≤ u := by omega
  have odd : Odd u := ⟨a/16,by dsimp [u]; omega⟩
  have src := erase_seed (u:=u) (U:=U) odd (au ▸ floor) pr (au ▸ bal)
  obtain ⟨rp,clean,eq,cap⟩ := src
  change IsPrimePow u
  by_contra no
  obtain ⟨p,mp,q,mq,diff⟩ := (Nat.not_isPrimePow_iff_nontrivial_of_two_le big).mp no
  obtain ⟨pp,pu,_⟩ := Nat.mem_primeFactors.mp mp
  obtain ⟨qq,qu,_⟩ := Nat.mem_primeFactors.mp mq
  have cop := pp.coprime_iff_not_dvd.mpr (fun h => diff ((Nat.prime_dvd_prime_iff_eq pp qq).mp h))
  exact cannot_split odd rp clean eq cap pp.two_le qq.two_le pu qu cop

end Thirteen43SmallSource



/- The binary phase is determined once the reduced source has seven ternary charges. -/
namespace Thirteen43SmallSource
open Finset

theorem binary_phase {t i : ℕ} {S : Finset ℕ} (ht : 16 ≤ t) (dv : 257∣2^t+1)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (bal : ((2^t+1)/257)*(∏p∈S,(p+1))=2^i*3^7*(∏p∈S,p))
    (cap : mass S ≤ 27/25) : i+19=t := by
  have w := ThirteenPhase.scalar (fun p m => (pr p m).1.pos) bal
  change (((2^t+1)/257 : ℕ):ℚ)*mass S = ((2^i*3^7 : ℕ):ℚ) at w
  have pc : (257:ℚ)*(((2^t+1)/257 : ℕ):ℚ)=(2:ℚ)^t+1 := by exact_mod_cast Nat.mul_div_cancel' dv
  have eq : ((2:ℚ)^t+1)*mass S=562059*2^i := by
    rw [←pc,mul_assoc,w]
    push_cast; ring
  have pp : 0 < (2:ℚ)^i := by positivity
  have tt : 4 ≤ (2:ℚ)^t := pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℚ)) (show 2 ≤ t by omega)
  have ok : (0:ℚ) ≤ 2^t+1 := by positivity
  have lo := mul_le_mul_of_nonneg_left (ThirteenPhase.weight_one_le S) ok
  change (_:ℚ)*1 ≤ _*mass S at lo
  have hi := mul_le_mul_of_nonneg_left cap ok
  have lower : t < i+20 := by
    apply (pow_lt_pow_iff_right₀ (by norm_num : (1:ℚ) < 2)).mp
    rw [pow_add]; norm_num
    nlinarith only [lo,eq,pp]
  have upper : i+19 < t+1 := by
    apply (pow_lt_pow_iff_right₀ (by norm_num : (1:ℚ) < 2)).mp
    rw [pow_add (2:ℚ) i 19,pow_succ (2:ℚ) t]; norm_num
    nlinarith only [hi,eq,tt]
  omega

theorem complementary_source {u d n : ℕ} {R : Finset ℕ} (odd : Odd u)
    (d2 : 2 ≤ d) (du : d∣u) (proper : d<u) (nidx : n=8*u-19)
    (pr : ∀p∈R,p.Prime ∧ p≠2 ∧ p≠3)
    (eq : part u*(∏p∈R,(p+1))=2^n*3^7*(∏p∈R,p)) (cap : mass R ≤ 27/25) :
    ∃Y⊆R, (∀p∈Y,¬3∣p+1) ∧
      (∀c, c.Prime → c≠2 → c≠3 → ∀p∈Y,c∣p+1 → c∈Y) ∧
      (∀c, c.Prime → c≠2 → c≠3 → ∀p∈Y, ∀q∈Y,c∣p+1 → c∣q+1 → p=q) ∧
      ((2:ℚ)^(8*u-8*d)*2^(8*d)+1)*mass Y=2^(8*u-8*d)*(2^(8*d)+1) := by
  obtain ⟨V,spl⟩ := divides_part odd du
  have spread : part d*V*(∏p∈R,(p+1))=2^n*3^7*(∏p∈R,p) := by rw [←spl]; exact eq
  obtain ⟨X,sub,i,j,k,l,bx,cy,ss,sj⟩ := ThirteenEleven.allocation pr spread
  let Y := R\X
  have rp : ∀p∈Y,p.Prime ∧ p≠2 ∧ p≠3 := fun p m => pr p (mem_sdiff.mp m).1
  have od : Odd d := by obtain ⟨v,e⟩ := du; exact (Nat.odd_mul.mp (e ▸ odd : Odd (d*v))).1
  have dd : 2^(8*d)=256^d := by rw [pow_mul]; rfl
  have ud : 2^(8*u)=256^u := by rw [pow_mul]; rfl
  have dv : 257∣2^(8*d)+1 := by rw [dd]; exact base_dvd od
  have bx' : ((2^(8*d)+1)/257)*(∏p∈X,(p+1))=2^i*3^j*(∏p∈X,p) := by rw [dd]; exact bx
  have sxp : ∀p∈X,p.Prime ∧ p≠2 ∧ p≠3 := fun p m => pr p (sub m)
  have xcap := (mass_mono sub).trans cap
  have j7 := takes_seven (by omega : 16 ≤ 8*d) (by omega) dv sxp bx' xcap
  have idx := binary_phase (by omega : 16 ≤ 8*d) dv sxp (j7 ▸ bx') xcap
  have zero : l=0 := by omega
  have kidx : k=8*u-8*d := by omega
  have sv := ThirteenEleven.pool_valuation (fun p m => (rp p m).1) cy 3
  have noY : 3∉Y := fun m => (rp 3 m).2.2 rfl
  change V.factorization 3 + (∑p∈Y,(p+1).factorization 3) = _ at sv
  simp only [show ¬(3:ℕ)=2 by decide,if_false,if_true,zero,zero_add] at sv
  change _ = if 3∈Y then 1 else 0 at sv
  rw [if_neg noY] at sv
  have zero3 (p : ℕ) (m : p∈Y) : ¬3∣p+1 := by
    intro h
    have v : 0 < (p+1).factorization 3 := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) h
    have bound : (p+1).factorization 3 ≤ ∑q∈Y,(q+1).factorization 3 :=
      single_le_sum (f:=fun q : ℕ => (q+1).factorization 3) (fun _ _ => Nat.zero_le _) m
    omega
  have fr := @ThirteenEleven.forest_facts Y V k l (fun p m => (rp p m).1) cy
  refine ⟨Y,sdiff_subset,zero3,fun _ hc c2 c3 => (fr hc c2 c3).1,fun _ hc c2 c3 => (fr hc c2 c3).2.1,?_⟩
  have scalar := ThirteenPhase.scalar (fun p m => (rp p m).1.pos) cy
  change (V:ℚ)*mass Y=((2^k*3^l : ℕ):ℚ) at scalar
  rw [zero,kidx] at scalar
  push_cast at scalar
  simp only [mul_one] at scalar
  have prodN : V*(2^(8*d)+1) = 2^(8*u)+1 := by
    rw [dd,ud,←part_eq od,←part_eq odd,spl]; ring
  have prodQ : (V:ℚ)*((2:ℚ)^(8*d)+1)=2^(8*u)+1 := by exact_mod_cast prodN
  have ex : 8*u=(8*u-8*d)+8*d := by omega
  have poweq : (2:ℚ)^(8*u)=2^(8*u-8*d)*2^(8*d) := by conv_lhs => rw [ex,pow_add]
  rw [←poweq,←prodQ]
  linear_combination (2^(8*d)+1)*scalar

end Thirteen43SmallSource



/- A zero-charge component of mass K*(2^t+1)/(K*2^t+1) requires one of
the first two possible Mersenne leaves above 2^t. -/
namespace Thirteen43SmallSource
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

private theorem geometric_tail {t : ℕ} {S : Finset ℕ} (ht : 16 ≤ t)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1) (min : ∀p∈S,2^t < p)
    (off1 : 2^(t+1)-1∉S) (off2 : 2^(t+2)-1∉S) :
    mass S ≤ (8*(2:ℚ)^t)/(8*2^t-4) := by
  classical
  let β := fun q : ℕ => ((q:ℚ)+1)/(q-1)
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let R := S.filter (fun q => g q∉S)
  have rs : R⊆S := fun _ m => (mem_filter.mp m).1
  have inside {p : ℕ} (m : p∈S) (n : g p≠1) : g p∈S := by
    obtain ⟨prime,no2,_⟩ := (hg p).2.2.1 n
    have c3 : g p≠3 := fun eq => no3 p m (eq ▸ (hg p).1)
    exact child _ prime no2 c3 p m (hg p).1
  have cp {p : ℕ} (m : p∈S) (im : g p∈S) : 2*g p ≤ p+1 :=
    two_mul_le (pr _ im).1 (pr _ im).2.1 (pr _ m).1 (pr _ m).2.1 (hg p).1
  have bound : mass S ≤ ∏q∈R,β q := by
    apply path_bound g β S.card S rfl (fun q m => (pr q m).1.pos)
    · intro p m im
      have pp := (pr _ im).1.two_le
      have h := cp m im
      omega
    · intro p m q mq im id
      exact unique _ (pr _ im).1 (pr _ im).2.1 (pr _ im).2.2 p m q mq (hg p).1 (id ▸ (hg q).1)
    · intro p m; exact one_add_le_B (pr _ m).1.two_le
    · intro p m im; exact B_step (pr _ im).1.two_le (cp m im)
  have shape {q : ℕ} (m : q∈R) : ∃k : ℕ, q+1=2^k := by
    have gone := (mem_filter.mp m).2
    have origin : g q=1 := by by_contra n; exact gone (inside (rs m) n)
    obtain ⟨k,d,nd,id⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=q+1) (by omega) 2 (by decide)
    have done_ : d=1 := by
      by_contra ne
      have prime := Nat.minFac_prime ne
      have div := Nat.minFac_dvd d
      have n2 : d.minFac≠2 := fun e => nd (e ▸ div)
      have bad := (hg q).2.1 origin _ prime n2 (id ▸ div.mul_left _)
      simp at bad
    exact ⟨k,by simpa [done_] using id⟩
  have base : 4 ≤ 2^(t+3)-1 := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ t+3 by omega)
    norm_num at h
    omega
  have large {q : ℕ} (m : q∈R) : 2^(t+3)-1 ≤ q := by
    obtain ⟨k,eq⟩ := shape m
    have above : t < k := by
      by_contra! no
      have ub := Nat.pow_le_pow_right (by decide : 0 < 2) no
      have low := min _ (rs m)
      omega
    have one : k≠t+1 := by
      intro h; rw [h] at eq
      exact off1 ((show 2^(t+1)-1=q by omega) ▸ rs m)
    have two : k≠t+2 := by
      intro h; rw [h] at eq
      exact off2 ((show 2^(t+2)-1=q by omega) ▸ rs m)
    have lb := Nat.pow_le_pow_right (by decide : 0 < 2) (show t+3 ≤ k by omega)
    omega
  have sep (q : ℕ) (m : q∈R) (p : ℕ) (mp : p∈R) (less : q < p) : 2*q+1 ≤ p := by
    obtain ⟨k,eq⟩ := shape m
    obtain ⟨l,eq'⟩ := shape mp
    have kl : k < l := by
      by_contra! no
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) no
      omega
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ l by omega)
    rw [pow_succ] at h
    omega
  have cap := tail_bound R.card R (2^(t+3)-1) rfl base (fun _ m => large m) sep
  have nc : ((2^(t+3)-1 : ℕ):ℚ)=8*2^t-1 := by
    have pos : 0 < (2:ℕ)^(t+3) := by positivity
    rw [Nat.cast_sub (by omega)]
    push_cast
    rw [pow_add]
    ring
  rw [nc] at cap
  have hn : 8*(2:ℚ)^t-1+1=8*2^t := by ring
  have hd : 8*(2:ℚ)^t-1-3=8*2^t-4 := by ring
  rw [hn,hd] at cap
  exact bound.trans cap

theorem leaf_pair {t : ℕ} {K : ℚ} {S : Finset ℕ} (ht : 16 ≤ t) (k4 : 4 ≤ K)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1)
    (bulk : (K*(2:ℚ)^t+1)*mass S=K*(2^t+1)) :
    2^(t+1)-1∈S ∨ 2^(t+2)-1∈S := by
  let T : ℚ := 2^t
  have tp : 0 < T := by dsimp [T]; positivity
  have t4 : 4 ≤ T := pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℚ)) (show 2 ≤ t by omega)
  change (K*T+1)*mass S=K*(T+1) at bulk
  have pos : 0 ≤ K*T+1 := by nlinarith only [k4,tp,mul_nonneg (by linarith : (0:ℚ) ≤ K) tp.le]
  have upper : mass S < (T+1)/T := by
    rw [lt_div_iff₀ tp]
    by_contra! no
    have bad := mul_le_mul_of_nonneg_left no pos
    have id : (K*T+1)*(mass S*T)=K*T*(T+1) := by linear_combination T*bulk
    nlinarith only [bad,id,tp]
  have min {p : ℕ} (m : p∈S) : 2^t < p := by
    by_contra! no
    have small : (p:ℚ) ≤ T := by dsimp [T]; exact_mod_cast no
    have pp : (0:ℚ)<p := by exact_mod_cast (pr p m).1.pos
    have low := (mass_mono (singleton_subset_iff.mpr m)).trans_lt upper
    simp only [mass,prod_singleton] at low
    have inv := one_div_le_one_div_of_le pp small
    have id : (T+1)/T=1+1/T := by field_simp
    linarith
  by_contra! none
  have upper' := geometric_tail ht pr child unique no3 (fun _ m => min m) none.1 none.2
  change mass S ≤ 8*T/(8*T-4) at upper'
  have ineq := (le_div_iff₀ (show 0 < 8*T-4 by linarith)).mp upper'
  have bad := mul_le_mul_of_nonneg_left ineq pos
  have id : (K*T+1)*(mass S*(8*T-4))=K*(T+1)*(8*T-4) := by linear_combination (8*T-4)*bulk
  nlinarith only [bad,id,mul_nonneg (sub_nonneg.mpr k4) (show 0 ≤ T-1 by linarith),t4]

private theorem exponent_factor {t m : ℕ} (mt : m∣t) {p : ℕ} (h : 2^m≡1 [MOD p]) :
    p∣2^t-1 := by
  obtain ⟨q,rfl⟩ := mt
  rw [pow_mul]
  apply (Nat.modEq_iff_dvd' (show 1 ≤ (2^m)^q from Nat.one_le_of_lt (by positivity))).mp
  simpa only [one_pow] using (h.pow q).symm

theorem no_even_mersenne {n : ℕ} (h : Even n) (large : 4 ≤ n) : ¬(2^n-1).Prime := by
  intro p
  have d := exponent_factor h.two_dvd (by decide : 2^2 ≡ 1 [MOD 3])
  have same := (Nat.prime_dvd_prime_iff_eq Nat.prime_three p).mp d
  have lb := Nat.pow_le_pow_right (by decide : 0 < 2) large
  norm_num at lb
  omega

theorem no_three_mersenne {n : ℕ} (h : 3∣n) (large : 4 ≤ n) : ¬(2^n-1).Prime := by
  intro p
  have d := exponent_factor h (by decide : 2^3 ≡ 1 [MOD 7])
  have same := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) p).mp d
  have lb := Nat.pow_le_pow_right (by decide : 0 < 2) large
  norm_num at lb
  omega

theorem tail_forces_leaf {t : ℕ} {K : ℚ} {S : Finset ℕ} (ht : 16 ≤ t) (even : Even t) (k4 : 4 ≤ K)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1)
    (bulk : (K*(2:ℚ)^t+1)*mass S=K*(2^t+1)) :
    2^(t+1)-1∈S ∧ (2^(t+1)-1).Prime := by
  have pair := leaf_pair ht k4 pr child unique no3 bulk
  have ev2 : Even (t+2) := even.add (by decide : Even 2)
  have mem := pair.resolve_right (fun m => no_even_mersenne ev2 (by omega) (pr _ m).1)
  exact ⟨mem,(pr _ mem).1⟩

end Thirteen43SmallSource



/- A candidate has a/8 prime or the square of a prime. In the square case
the complement contains a mandatory Mersenne prime of exponent 8p+1. -/
namespace Thirteen43SmallSource
open Finset

private theorem div_three_square {p : ℕ} (good : ¬3∣p) : 3∣8*p^2+1 := by
  have small := Nat.mod_lt p (by decide : 0 < 3)
  have off : p%3≠0 := fun h => good (Nat.dvd_of_mod_eq_zero h)
  have cases : p%3=1 ∨ p%3=2 := by omega
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod,Nat.mul_mod,Nat.pow_mod]
  rcases cases with d|d <;> rw [d]

theorem proper_leaf {u d : ℕ} {R : Finset ℕ} (odd : Odd u) (d2 : 2 ≤ d)
    (du : d∣u) (proper : d<u) (pr : ∀p∈R,p.Prime ∧ p≠2 ∧ p≠3)
    (eq : part u*(∏p∈R,(p+1))=2^(8*u-19)*3^7*(∏p∈R,p)) (cap : mass R ≤ 27/25) :
    2^(8*d+1)-1∈R ∧ (2^(8*d+1)-1).Prime := by
  obtain ⟨Y,sub,zero3,child,unique,bulk⟩ := complementary_source odd d2 du proper rfl pr eq cap
  have even : Even (8*d) := ⟨4*d,by omega⟩
  have k4 : (4:ℚ) ≤ 2^(8*u-8*d) :=
    pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℚ)) (show 2 ≤ 8*u-8*d by omega)
  obtain ⟨mem,prime⟩ := tail_forces_leaf (by omega : 16 ≤ 8*d) even k4 (fun p m => pr p (sub m))
    child unique zero3 bulk
  exact ⟨sub mem,prime⟩

theorem prime_or_square {a : ℕ} {U : Finset ℕ} (floor : 16 ≤ a) (residue : a%16=8)
    (pr : ∀p∈U,p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠43 ∧ p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ))
    (bal : (2^a+1)*2^19*(∏p∈U,(p+1))=2^(a+1)*(3^8*43)*(∏p∈U,p)) :
    (a/8).Prime ∨ ∃p : ℕ, p.Prime ∧ a=8*p^2 ∧ 2^(8*p+1)-1∈U ∧ (2^(8*p+1)-1).Prime := by
  let u := a/8
  have au : a=8*u := by dsimp [u]; omega
  have odd : Odd u := ⟨a/16,by dsimp [u]; omega⟩
  let R := U.erase 257
  obtain ⟨rp,_,eq,cap⟩ := erase_seed (u:=u) odd (au ▸ floor) pr (au ▸ bal)
  have no3 : ¬3∣u := by
    intro h
    have root97 := ThirteenEleven.source_divisor (fun p m => (rp p m).1) eq (by decide : Nat.Prime 97)
      (by decide) (by decide) ((show 97∣part 3 by decide +kernel).trans (divides_part odd h))
    have child7 := (ThirteenEleven.forest_facts (fun p m => (rp p m).1) eq (by decide : Nat.Prime 7)
      (by decide) (by decide)).1 97 root97 (by decide)
    exact (pr 7 (mem_of_mem_erase child7)).2.2.2.2 (by decide)
  obtain ⟨p,k,pp,positive,pk⟩ := (isPrimePow_nat_iff u).mp (prime_power floor residue pr bal)
  have div : p∣u := pk ▸ dvd_pow_self p positive.ne'
  have p3 : ¬3∣p := fun h => no3 (h.trans div)
  have twolim : k ≤ 2 := by
    by_contra! big
    have sub : p^2∣u := pk ▸ (pow_dvd_pow p (show 2 ≤ k by omega))
    have lower : p^2 < u := pk ▸ (pow_lt_pow_right₀ pp.one_lt big)
    have pbig : 2 ≤ p^2 := (Nat.le_self_pow (by decide) p).trans' pp.two_le
    have leaf := (proper_leaf odd pbig sub lower rp eq cap).2
    exact no_three_mersenne (div_three_square p3) (by omega) leaf
  rcases (show k=1 ∨ k=2 by omega) with one|two
  · left
    rw [one,pow_one] at pk
    exact (pk ▸ pp : u.Prime)
  · right
    rw [two] at pk
    have lower : p < u := by
      rw [←pk]
      simpa only [pow_one] using (pow_lt_pow_right₀ pp.one_lt (by decide : 1 < 2))
    obtain ⟨mem,mprime⟩ := proper_leaf odd pp.two_le div lower rp eq cap
    exact ⟨p,pp,au.trans (congrArg (8*·) pk.symm),mem_of_mem_erase mem,mprime⟩

end Thirteen43SmallSource

/- Small suppliers in the branch where 43 supplies eleven.
The identities use only the normalized balance and the support restrictions. -/
namespace OMA.Prefix43
open Finset

abbrev A (p : ℕ) : ℚ := 1+1/(p:ℚ)
abbrev mass (U : Finset ℕ) : ℚ := ∏p∈U,A p
abbrev c43 : ℚ := 282123/262144
abbrev Balance (a : ℕ) (U : Finset ℕ) :=
  (2^a+1)*2^19*(∏p∈U,(p+1))=2^(a+1)*(3^8*43)*(∏p∈U,p)
abbrev Banned : Finset ℕ := {2,3,5,7,11,13,17,19,43,103,617,398581}
abbrev PrimeSet (U : Finset ℕ) := ∀ p∈U,p.Prime ∧ p∉Banned
abbrev Ordinary (c : ℕ) := c.Prime ∧ c≠2 ∧ c≠3 ∧ c≠43

theorem valuation {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) (c : ℕ) :
    (2^a+1).factorization c + (if c=2 then 19 else 0) + (∑p∈U,(p+1).factorization c) =
    ((if c=2 then a+1 else 0) + ((if c=3 then 8 else 0) + (if c=43 then 1 else 0))) +
      (if c∈U then 1 else 0) := by
  have den : (∏ p∈U,p) ≠ 0 := (Finset.prod_pos fun p h => (pr p h).1.pos).ne'
  have num : (∏ p∈U,(p+1)) ≠ 0 := (Finset.prod_pos fun p _ => Nat.succ_pos p).ne'
  have F := congrArg Nat.factorization eq
  rw [Nat.factorization_mul (a:=(2^a+1)*2^19) (by positivity) num,
    Nat.factorization_mul (a:=2^a+1) (by positivity) (by positivity),
    Nat.factorization_mul (a:=2^(a+1)*(3^8*43)) (by positivity) den,
    Nat.factorization_mul (a:=2^(a+1)) (by positivity) (by positivity),
    Nat.factorization_mul (a:=3^8) (by positivity) (by decide),
    Nat.factorization_prod (g:=fun p:ℕ => p+1) (fun _ _ => Nat.succ_ne_zero _),
    Nat.factorization_prod (g:=fun p:ℕ => p) (fun p h => (pr p h).1.ne_zero),
    Nat.prime_two.factorization_pow,Nat.prime_two.factorization_pow,
    Nat.prime_three.factorization_pow,(by decide : Nat.Prime 43).factorization] at F
  have vals := congrArg (fun g : ℕ →₀ ℕ => g c) F
  have simpU : (∑p∈U,p.factorization c) = if c∈U then 1 else 0 := by
    calc _ = ∑p∈U, (if p=c then 1 else 0) := by
               apply Finset.sum_congr rfl
               intro p hp
               rw [(pr p hp).1.factorization,Finsupp.single_apply]
         _ = _ := by simp
  simpa only [Finsupp.add_apply,Finsupp.finsetSum_apply,Finsupp.single_apply,simpU,
    eq_comm] using vals

theorem ordinary_total {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U)
    {c : ℕ} (o : Ordinary c) :
    (2^a+1).factorization c + (∑p∈U,(p+1).factorization c) = if c∈U then 1 else 0 := by
  simpa only [if_neg o.2.1,if_neg o.2.2.1,if_neg o.2.2.2,zero_add,add_zero] using valuation pr eq c

theorem term_le {U : Finset ℕ} {p : ℕ} (hp : p∈U) (c : ℕ) :
    (p+1).factorization c≤∑q∈U,(q+1).factorization c :=
  Finset.single_le_sum (f:=fun q : ℕ => (q+1).factorization c) (fun _ _ => Nat.zero_le _) hp

theorem child {a p c : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U)
    (o : Ordinary c) (hp : p∈U) (dv : c∣p+1) : c∈U := by
  have v := ordinary_total pr eq o
  have pos : 0<(p+1).factorization c := o.1.factorization_pos_of_dvd (Nat.succ_ne_zero p) dv
  have le := term_le hp c
  by_contra hn
  rw [if_neg hn] at v
  omega

theorem no_square {a p c : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U)
    (o : Ordinary c) (hp : p∈U) : ¬c*c∣p+1 := by
  intro dv
  have vc := ordinary_total pr eq o
  have le := term_le hp c
  have two : 2≤(p+1).factorization c := (o.1.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mp (by simpa [pow_two] using dv)
  split at vc <;> omega

theorem parent_unique {a p q c : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U)
    (o : Ordinary c) (hp : p∈U) (hq : q∈U) (dp : c∣p+1) (dq : c∣q+1) : p=q := by
  by_contra ne
  have v := ordinary_total pr eq o
  have s : ({p,q}:Finset ℕ)⊆U := Finset.insert_subset_iff.mpr ⟨hp,Finset.singleton_subset_iff.mpr hq⟩
  have le := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun r:ℕ => (r+1).factorization c) s
    (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair ne] at le
  have hpv : 0<(p+1).factorization c := o.1.factorization_pos_of_dvd (Nat.succ_ne_zero p) dp
  have hqv : 0<(q+1).factorization c := o.1.factorization_pos_of_dvd (Nat.succ_ne_zero q) dq
  split at v <;> omega

theorem mass_eq {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) :
    mass U*((2:ℚ)^a+1) = c43*2^a := by
  have pos : (0:ℚ)<∏p∈U,(p:ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast (pr p hp).1.pos
  have norm : mass U = (∏p∈U,((p:ℚ)+1))/(∏p∈U,(p:ℚ)) := by
    rw [←Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have pp : (0:ℚ)<p := by exact_mod_cast (pr p hp).1.pos
    unfold A
    field_simp
  rw [norm,div_mul_eq_mul_div,div_eq_iff pos.ne']
  have cast := congrArg (Nat.cast : ℕ→ℚ) eq
  push_cast at cast
  rw [pow_succ] at cast
  unfold c43
  linarith only [cast]

theorem mass_mono {S T : Finset ℕ} (sub : S⊆T) : mass S ≤ mass T := by
  apply Finset.prod_le_prod_of_subset_of_one_le sub
  · intro p _; unfold A; positivity
  · intro p _ _; unfold A; exact le_add_of_nonneg_right (by positivity)

theorem light {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) (T : Finset ℕ)
    (sub : T⊆U) : mass T<c43 := by
  have exactMass:=mass_eq pr eq
  have pos : 0 < mass U := Finset.prod_pos (fun _ _ => by unfold A; positivity)
  apply lt_of_le_of_lt (mass_mono sub)
  by_contra! large
  have bad := mul_le_mul_of_nonneg_right large (show (0:ℚ)≤2^a by positivity)
  linarith only [exactMass,pos,bad]

theorem no_23_31 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U)
    (h23 : 23∈U) : 31∉U := by
  intro h31
  have cap := light pr eq {23,31} (Finset.insert_subset_iff.mpr ⟨h23,Finset.singleton_subset_iff.mpr h31⟩)
  exact (not_le_of_gt cap) (by decide +kernel)

theorem no_seed {c k a : ℕ} (ck : 0<k) (period : 2^k ≡ 1 [MOD c])
    (tests : (List.range k).all (fun b => decide (¬c∣2^b+1))=true) : ¬c∣2^a+1 := by
  intro hd
  have cycle : 2^a ≡ 2^(a%k) [MOD c] := by
    calc 2^a = (2^k)^(a/k)*2^(a%k) := by
                   rw [←pow_mul,←pow_add]
                   congr 1
                   simpa only [Nat.add_comm] using (Nat.mod_add_div a k).symm
         _ ≡ 1^(a/k)*2^(a%k) [MOD c] := (period.pow _).mul_right _
         _ = _ := by simp
  have small := Nat.modEq_zero_iff_dvd.mp ((cycle.add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
  exact (of_decide_eq_true (List.all_eq_true.mp tests _ (List.mem_range.mpr (Nat.mod_lt a ck)))) small

theorem forced_parent {a c : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U)
    (o : Ordinary c) (hc : c∈U) (off : ¬c∣2^a+1) :
    ∃! p : ℕ, p∈U ∧ c∣p+1 := by
  have v := ordinary_total pr eq o
  rw [if_pos hc,Nat.factorization_eq_zero_of_not_dvd off,zero_add] at v
  have has : ∃p∈U,c∣p+1 := by
    by_contra! no
    have z : (∑p∈U,(p+1).factorization c)=0 :=
      Finset.sum_eq_zero (fun p hp => Nat.factorization_eq_zero_of_not_dvd (no p hp))
    omega
  obtain ⟨p,mem,dv⟩ := has
  exact ⟨p,⟨mem,dv⟩,fun q hq => parent_unique pr eq o hq.1 mem hq.2 dv⟩

theorem seed_parents {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U)
    {p : ℕ} (base : p∈([23,31,47]:List ℕ)) (hp : p∈U) : ∃! q : ℕ,q∈U ∧ p∣q+1 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at base
  rcases base with rfl|rfl|rfl
  · exact forced_parent pr eq (by decide : Ordinary 23) hp (no_seed (k:=11) (by decide) (by decide) (by decide +kernel))
  · exact forced_parent pr eq (by decide : Ordinary 31) hp (no_seed (k:=5) (by decide) (by decide) (by decide +kernel))
  · exact forced_parent pr eq (by decide : Ordinary 47) hp (no_seed (k:=23) (by decide) (by decide) (by decide +kernel))

end OMA.Prefix43

/- Finite certificates for the smallest possible suppliers of 23, 31 and 47. -/
namespace OMA.Prefix43
open Finset

theorem special_budget {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) :
    (∑p∈U,(p+1).factorization 3)≤8 ∧ (∑p∈U,(p+1).factorization 43)≤1 := by
  have three : 3∉U := fun h => (pr 3 h).2 (by decide)
  have forty : 43∉U := fun h => (pr 43 h).2 (by decide)
  have x := valuation pr eq 3
  have y := valuation pr eq 43
  simp [three,forty] at x y
  omega

theorem weak_budget {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U)
    (T : Finset ℕ) (sub : T⊆U) :
    (∑p∈T,(p+1).factorization 3)≤8 ∧ (∑p∈T,(p+1).factorization 43)≤1 :=
  ⟨(Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans (special_budget pr eq).1,
   (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans (special_budget pr eq).2⟩

def row (c k hint : ℕ) (known : List ℕ) : Prop :=
  let n := c*k-1
  n≤1 ∨ (1<hint ∧ hint<n ∧ hint∣n) ∨ n∈known
instance (c k hint : ℕ) (known : List ℕ) : Decidable (row c k hint known) := by
  unfold row
  infer_instance

theorem window {c p b : ℕ} (pr : p.Prime) (dv : c∣p+1) (pos : 0<c) (below : p+1<c*b)
    (known hints : List ℕ)
    (ok : (List.range b).all (fun k => decide (row c k (hints[k]?.getD 1) known))=true) : p∈known := by
  obtain ⟨k,hk⟩ := dv
  have kb : k<b := by rwa [hk,Nat.mul_lt_mul_left pos] at below
  have witness := of_decide_eq_true (List.all_eq_true.mp ok k (List.mem_range.mpr kb))
  have shift : c*k-1=p := by omega
  unfold row at witness
  simp only [shift] at witness
  rcases witness with small|⟨lo,hi,div⟩|mem
  · have := pr.two_le; omega
  · rcases (Nat.dvd_prime pr).mp div with one|self <;> omega
  · exact mem

theorem check_order {q n : ℕ} (pos : 0<n) (cycle : (2:ZMod q)^n=1)
    (checks : ∀p∈n.primeFactors,(2:ZMod q)^(n/p)≠1) : orderOf (2:ZMod q)=n :=
  orderOf_eq_of_pow_and_pow_div_prime pos cycle (fun p hp hd =>
    checks p (Nat.mem_primeFactors.mpr ⟨hp,hd,pos.ne'⟩))

theorem source_order {a q : ℕ} (two : (2:ZMod q)≠0) (dv : q∣2^a+1) :
    orderOf (2:ZMod q)∣2*a ∧ ¬orderOf (2:ZMod q)∣a := by
  have p : (2:ZMod q)^a+1=0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2^a+1) q).mpr dv
  have minus : (2:ZMod q)^a = -1 := by linear_combination p
  constructor
  · apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm 2 a,pow_mul,minus]
    norm_num
  · intro h
    have one := orderOf_dvd_iff_pow_eq_one.mp h
    exact two (by simpa only [one,one_add_one_eq_two] using p)

end OMA.Prefix43

/- The unique parent of 773 and the remaining ternary budget. -/
namespace OMA.Wald773
open Finset OMA.Prefix43

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem no_seed773 {a : ℕ} (sieve : a%4≠2) : ¬773∣2^a+1 := by
  intro hd
  have odd : Odd (193:ℕ) := by decide
  have lifted : 773∣(2^193)^a+1 := by
    have mult : 2^a+1∣(2^a)^193+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^a) 1
    have powers : (2^193:ℕ)^a=(2^a)^193 := by rw [←pow_mul,←pow_mul,Nat.mul_comm 193 a]
    rw [powers]
    exact hd.trans mult
  have period : (2^193)^4 ≡ 1 [MOD 773] := by decide +kernel
  have cycle : (2^193)^a ≡ (2^193)^(a%4) [MOD 773] := calc
    (2^193)^a = ((2^193)^4)^(a/4)*(2^193)^(a%4) := by
      have ex : a=4*(a/4)+a%4 := by omega
      calc (2^193:ℕ)^a = (2^193)^(4*(a/4)+a%4) := congrArg (fun n:ℕ => (2^193:ℕ)^n) ex
           _ = _ := by rw [pow_add,pow_mul]
    _ ≡ 1^(a/4)*(2^193)^(a%4) [MOD 773] := (period.pow _).mul_right _
    _ = _ := by simp
  have small := Nat.modEq_zero_iff_dvd.mp ((cycle.add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr lifted))
  have tab : ∀k:Fin 4, 773∣(2^193)^k.val+1 → k.val=2 := by decide +kernel
  exact sieve (tab ⟨a%4,Nat.mod_lt _ (by decide)⟩ small)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem parent773 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U)
    (sieve : a%4≠2) (supplier : 773∈U) :
    ∃! q : ℕ,q∈U ∧ 773∣q+1 := forced_parent pr eq (by decide) supplier (no_seed773 sieve)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem parent_floor {a q : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U)
    (member : q∈U) (edge : 773∣q+1) :
    4637≤q ∧ (100000<q ∨ q∈({4637,13913,27827,72661,81937}:Finset ℕ)) := by
  obtain ⟨k,hk⟩ := edge
  have shift : 773*k-1=q := by omega
  have good : Nat.Prime (773*k-1) := shift ▸ (pr q member).1
  have lo : ∀i:Fin 6, ¬Nat.Prime (773*i.val-1) := by decide +kernel
  have km : 6≤k := by by_contra! h; exact lo ⟨k,h⟩ good
  refine ⟨by omega,?_⟩
  by_cases far : 100000<q
  · exact Or.inl far
  · right
    have ki : k<130 := by omega
    let ws : List ℕ := [1,2,3,2,11,2,1,2,3,2,59,2,5,2,3,2,83,2,1,2,3,2,5,2,13,2,3,2,23,2,1,2,3,2,41,2,1,2,3,2,7,2,5,2,3,2,31,2,11,2,3,2,5,2,7,2,3,2,107,2,19,2,3,2,61,2,17,2,3,2,11,2,5,2,3,2,13,2,1,2,3,2,5,2,29,2,3,2,1,2,73,2,3,2,1,2,7,2,3,2,17,2,5,2,3,2,1,2,31,2,3,2,5,2,11,2,3,2,53,2,23,2,3,2,7,2,1,2,3,2]
    have tab : ∀i:Fin 130, let p := 773*i.val-1
        let d := ws[i.val]?.getD 1
        (p≤1 ∨ (1<d ∧ d<p ∧ d∣p)) ∨ p∈({4637,13913,27827,72661,81937}:Finset ℕ) ∨
          5∣p+1 ∨ 13∣p+1 ∨ 11∣p+1 ∨ 7∣p+1 := by decide +kernel
    have val := tab ⟨k,ki⟩
    dsimp only at val
    rw [shift] at val
    rcases val with (tiny|⟨one,lt,dv⟩)|yes|d5|d13|d11|d7
    · have := (pr q member).1.two_le;omega
    · rcases (Nat.dvd_prime (pr q member).1).mp dv with v|v <;> omega
    · exact yes
    · exact ((pr 5 (child pr eq (by decide) member d5)).2 (by decide)).elim
    · exact ((pr 13 (child pr eq (by decide) member d13)).2 (by decide)).elim
    · exact ((pr 11 (child pr eq (by decide) member d11)).2 (by decide)).elim
    · exact ((pr 7 (child pr eq (by decide) member d7)).2 (by decide)).elim

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem sole43 {a q : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U)
    (m773 : 773∈U) (mem : q∈U) (ne : q≠773) : ¬43∣q+1 := by
  intro dv
  have low := (show Nat.Prime 43 by decide).factorization_pos_of_dvd (Nat.succ_ne_zero _) dv
  have pair : ({q,773}:Finset ℕ)⊆U := insert_subset_iff.mpr ⟨mem,singleton_subset_iff.mpr m773⟩
  have b := (weak_budget pr eq _ pair).2
  rw [sum_pair ne] at b
  have count : (773+1:ℕ).factorization 43=1 := by decide +kernel
  rw [count] at b
  have under : (q+1).factorization 43 < 1 := by omega
  exact (Nat.not_lt_of_ge (show 1≤(q+1).factorization 43 from low)) under

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem after47 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U)
    (no23 : 23∉U) (no31 : 31∉U) (q : ℕ) (hq : q∈U\{47,773}) : 48≤q := by
  obtain ⟨mem,miss⟩ := mem_sdiff.mp hq
  by_contra! low
  have row : ∀i:Fin 48, i.val.Prime → i.val∈Banned ∨ i.val=23 ∨ i.val=31 ∨ i.val=47 ∨
    5∣i.val+1 ∨ 19∣i.val+1 ∨ 7∣i.val+1 := by decide +kernel
  rcases row ⟨q,low⟩ (pr q mem).1 with outside|eq23|eq31|eq47|d5|d19|d7
  · exact (pr q mem).2 outside
  · exact no23 (eq23 ▸ mem)
  · exact no31 (eq31 ▸ mem)
  · exact miss (eq47 ▸ mem_insert_self _ _)
  · exact (pr 5 (child pr eq (by decide) mem d5)).2 (by decide)
  · exact (pr 19 (child pr eq (by decide) mem d19)).2 (by decide)
  · exact (pr 7 (child pr eq (by decide) mem d7)).2 (by decide)

end OMA.Wald773

/- Forest bound when the 43 supplier and its two units of ternary
valuation are already in the examined prefix. -/
namespace OMA.Wald773
open Finset OMA.Prefix43
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (path_bound exists_child two_mul_le B_step B_anti one_add_le_B tail_bound two_pow_of_no_odd_prime)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
abbrev B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
def left3 (S : Finset ℕ) := 8-(∑p∈S,(p+1).factorization 3)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
structure Known (U S O : Finset ℕ) : Prop where
  sub : S⊆U
  m773 : 773∈S
  openChild : ∀{p c : ℕ},p∈U\S → c∈S → c∣p+1 → c∈O
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
structure Model (a : ℕ) (U : Finset ℕ) (lo hi : ℚ) : Prop where
  pr : PrimeSet U
  eq : Balance a U
  low : lo ≤ mass U
  high : ∀S⊆U,mass S<hi

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem ordinary_mem {U : Finset ℕ} (pr : PrimeSet U) {q : ℕ} (mem : q∈U) : Ordinary q := by
  have h := (pr q mem).2
  refine ⟨(pr q mem).1,?_,?_,?_⟩ <;> rintro rfl <;> exact h (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem extend {U S O : Finset ℕ} {a p : ℕ} (pr : PrimeSet U) (eq : Balance a U)
    (h : Known U S O) (hp : p∈U\S) :
    Known U (insert p S) (insert p (O.filter fun d => ¬d∣p+1)) := by
  refine ⟨insert_subset_iff.mpr ⟨(mem_sdiff.mp hp).1,h.sub⟩,mem_insert_of_mem h.m773,?_⟩
  intro q c hq hc edge
  obtain ⟨qx,out⟩ := mem_sdiff.mp hq
  rcases mem_insert.mp hc with rfl|old
  · exact mem_insert_self _ _
  · have diff : q≠p := fun same => out (same ▸ mem_insert_self _ _)
    have fresh : q∉S := fun qs => out (mem_insert_of_mem qs)
    exact mem_insert_of_mem (mem_filter.mpr ⟨h.openChild (mem_sdiff.mpr ⟨qx,fresh⟩) old edge,
      fun opposite => diff (parent_unique pr eq (ordinary_mem pr (h.sub old)) qx (mem_sdiff.mp hp).1 edge opposite)⟩)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem budget {U S : Finset ℕ} {a : ℕ} (pr : PrimeSet U) (eq : Balance a U) (sub : S⊆U) :
    (∑p∈U\S,(p+1).factorization 3) ≤ left3 S := by
  have h := (special_budget pr eq).1
  have sum := sum_sdiff sub (f:=fun p : ℕ => (p+1).factorization 3)
  unfold left3
  omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem uniform_cap {U S O : Finset ℕ} {a M : ℕ} (pr : PrimeSet U) (eq : Balance a U)
    (known : Known U S O) (room : 4 ≤ M) (large : ∀p∈U\S,M≤p) :
    mass U ≤ mass S * (((M:ℚ)+1)/((M:ℚ)-3)) * (B M)^(O.card+left3 S) := by
  classical
  let R := U\S
  obtain ⟨g,hg⟩ := exists_child ({3,43}:Finset ℕ)
  have memU {p : ℕ} (h : p∈R) : p∈U := (mem_sdiff.mp h).1
  have odd {p : ℕ} (h : p∈R) := (ordinary_mem pr (memU h)).2.1
  have neu {p : ℕ} (h : g p∈R) : g p≠1 := by
    intro one
    exact Nat.not_prime_one (one ▸ (pr _ (memU h)).1)
  have go {p : ℕ} (ne : g p≠1) : Ordinary (g p) := by
    obtain ⟨prime,n2,n⟩ := (hg p).2.2.1 ne
    simp only [mem_insert,mem_singleton,not_or] at n
    exact ⟨prime,n2,n.1,n.2⟩
  have path := path_bound g B R.card R rfl (fun p hp => (pr p (memU hp)).1.pos)
    (fun p hp gp => by
      have c := go (neu gp)
      have := two_mul_le c.1 c.2.1 (pr p (memU hp)).1 (odd hp) (hg p).1
      have := c.1.two_le; omega)
    (fun p hp q hq gp same => parent_unique pr eq (go (neu gp)) (memU hp) (memU hq) (hg p).1 (same ▸ (hg q).1))
    (fun p hp => one_add_le_B (pr p (memU hp)).1.two_le)
    (fun p hp gp => by
      have c := go (neu gp)
      exact B_step c.1.two_le (two_mul_le c.1 c.2.1 (pr p (memU hp)).1 (odd hp) (hg p).1))
  let T := R.filter fun p => g p∉R
  let W := T.filter fun p => g p=1
  let E := T.filter fun p => ¬g p=1
  let P := W.filter fun p => ¬3∣p+1
  let Q := W.filter fun p => ¬¬3∣p+1
  have tr : T⊆R := filter_subset _ _
  have wr : W⊆R := (filter_subset _ _).trans tr
  have er : E⊆R := (filter_subset _ _).trans tr
  have prs : P⊆R := (filter_subset _ _).trans wr
  have qr : Q⊆R := (filter_subset _ _).trans wr
  have ec : E.card≤O.card := card_le_card_of_injOn g (by
    intro p hp
    have ne := (mem_filter.mp hp).2
    have gp := child pr eq (go ne) (memU (er hp)) (hg p).1
    have gs : g p∈S := by
      by_contra outside
      exact (mem_filter.mp (mem_filter.mp hp).1).2 (mem_sdiff.mpr ⟨gp,outside⟩)
    exact known.openChild (er hp) gs (hg p).1) (by
    intro p hp q hq same
    exact parent_unique pr eq (go (mem_filter.mp hp).2) (memU (er hp)) (memU (er hq)) (hg p).1 (same ▸ (hg q).1))
  have qc : Q.card ≤ left3 S := calc
    _ = ∑_p∈Q,(1:ℕ) := by simp
    _ ≤ ∑p∈Q,(p+1).factorization 3 := sum_le_sum fun p hp =>
      Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) (not_not.mp (mem_filter.mp hp).2)
    _ ≤ ∑p∈R,(p+1).factorization 3 := sum_le_sum_of_subset_of_nonneg qr (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := budget pr eq known.sub
  have pure (p : ℕ) (hp : p∈P) : ∃k : ℕ,p+1=2^k := by
    apply two_pow_of_no_odd_prime
    intro c pc c2 dvd
    have base := (hg p).2.1 (mem_filter.mp (mem_filter.mp hp).1).2 c pc c2 dvd
    rcases mem_insert.mp base with rfl|one
    · exact (mem_filter.mp hp).2 dvd
    · have c43 := mem_singleton.mp one
      subst c
      have fresh : p≠773 := fun v => (mem_sdiff.mp (prs hp)).2 (v ▸ known.m773)
      exact sole43 pr eq (known.sub known.m773) (memU (prs hp)) fresh dvd
  have tors := tail_bound P.card P M rfl room (fun p hp => large p (prs hp)) (by
    intro p hp q hq lt
    obtain ⟨i,pi⟩ := pure p hp
    obtain ⟨j,qj⟩ := pure q hq
    have ix : i<j := by
      by_contra! opp
      have := Nat.pow_le_pow_right (by decide : 0<2) opp;omega
    have v := Nat.pow_le_pow_right (by decide : 0<2) (by omega : i+1≤j)
    rw [pow_succ] at v
    omega)
  have bone {p : ℕ} (hp : 2≤p) : 1≤B p :=
    (le_add_of_nonneg_right (by positivity : (0:ℚ)≤1/(p:ℚ))).trans (one_add_le_B hp)
  have finite (L : Finset ℕ) (sub : L⊆R) (k : ℕ) (card : L.card≤k) :
      (∏p∈L,B p) ≤ (B M)^k := calc
    _ ≤ ∏_p∈L,B M := prod_le_prod
      (fun p hp => zero_le_one.trans (bone (pr p (memU (sub hp))).1.two_le))
      (fun p hp => B_anti (by omega) (large p (sub hp)))
    _ = (B M)^L.card := prod_const _
    _ ≤ _ := pow_le_pow_right₀ (bone (by omega)) card
  have splitT : (∏p∈W,B p)*(∏p∈E,B p)=∏p∈T,B p := prod_filter_mul_prod_filter_not T _ _
  have splitW : (∏p∈P,B p)*(∏p∈Q,B p)=∏p∈W,B p := prod_filter_mul_prod_filter_not W _ _
  have total : mass R*mass S=mass U := prod_sdiff known.sub
  rw [←total,mul_comm (mass R),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun p _ => by unfold A; positivity)
  apply path.trans
  rw [←splitT,←splitW,pow_add,mul_assoc,mul_comm ((B M)^O.card)]
  have mpos : (3:ℚ)<M := by exact_mod_cast (show 3<M by omega)
  exact mul_le_mul tors (mul_le_mul (finite Q qr _ qc) (finite E er _ ec)
    (prod_nonneg fun p hp => zero_le_one.trans (bone (pr p (memU (er hp))).1.two_le))
    (pow_nonneg (zero_le_one.trans (bone (by omega))) _))
    (mul_nonneg (prod_nonneg fun p hp => zero_le_one.trans (bone (pr p (memU (qr hp))).1.two_le))
      (prod_nonneg fun p hp => zero_le_one.trans (bone (pr p (memU (er hp))).1.two_le)))
    (div_nonneg (by positivity) (by linarith))

end OMA.Wald773

/- The least unexamined source prime has only already known ordinary
prime factors in its successor, each with multiplicity one. -/
namespace OMA.Wald773
open Finset OMA.Prefix43
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem first_shape {X S O : Finset ℕ} {a p : ℕ} (pr : PrimeSet X) (eq : Balance a X)
    (state : Known X S O) (hp : p∈X\S) (first : ∀q∈X\S,p≤q) :
    ∃ T⊆O, ∃k l : ℕ, 1≤k ∧ l≤left3 S ∧ p+1=2^k*3^l*(∏c∈T,c) := by
  let n := p+1
  let T := (n.primeFactors.erase 2).erase 3
  have npos : n≠0 := by simp [n]
  have tt {c : ℕ} (hc : c∈T) : c.Prime ∧ c∣n ∧ c≠2 ∧ c≠3 := by
    obtain ⟨nz,hc⟩ := mem_erase.mp hc
    obtain ⟨nt,hf⟩ := mem_erase.mp hc
    exact ⟨(Nat.mem_primeFactors.mp hf).1,(Nat.mem_primeFactors.mp hf).2.1,nt,nz⟩
  have cover : T⊆O := by
    intro c hc
    obtain ⟨pc,edge,n2,nz⟩ := tt hc
    have not43 : c≠43 := by
      rintro rfl
      have fresh : p≠773 := fun v => (mem_sdiff.mp hp).2 (v ▸ state.m773)
      exact sole43 pr eq (state.sub state.m773) (mem_sdiff.mp hp).1 fresh edge
    have cx := child pr eq ⟨pc,n2,nz,not43⟩ (mem_sdiff.mp hp).1 edge
    have bound := two_mul_le pc n2 (pr p (mem_sdiff.mp hp).1).1 (ordinary_mem pr (mem_sdiff.mp hp).1).2.1 edge
    have cs : c∈S := by
      by_contra outside
      have h := first c (mem_sdiff.mpr ⟨cx,outside⟩)
      have := pc.two_le
      omega
    exact state.openChild hp cs edge
  have power {c : ℕ} (hc : c∈T) : n.factorization c=1 := by
    obtain ⟨prime,ed,n2,nz⟩ := tt hc
    have pos := prime.factorization_pos_of_dvd npos ed
    have not43 : c≠43 := by
      rintro rfl
      exact sole43 pr eq (state.sub state.m773) (mem_sdiff.mp hp).1
        (fun v => (mem_sdiff.mp hp).2 (v ▸ state.m773)) ed
    have no := no_square pr eq ⟨prime,n2,nz,not43⟩ (mem_sdiff.mp hp).1
    have small : ¬2≤n.factorization c := fun le => no (by
      simpa only [pow_two] using (prime.pow_dvd_iff_le_factorization npos).mpr le)
    omega
  let J := insert 2 (insert 3 T)
  have included : n.primeFactors⊆J := by
    intro q hq
    by_cases q2 : q=2
    · simp [J,q2]
    by_cases qz : q=3
    · simp [J,qz]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨qz,mem_erase.mpr ⟨q2,hq⟩⟩))
  have full := prod_subset (f:=fun c : ℕ => c^(n.factorization c)) included (by
    intro c _ missed
    have z : n.factorization c=0 := by
      by_contra h
      apply missed
      exact (by simpa only [Nat.support_factorization] using Finsupp.mem_support_iff.mpr h)
    simp [z])
  have a2 : 2∉insert 3 T := by simp [T]
  have az : 3∉T := by simp [T]
  have reduced : (∏c∈T,c^(n.factorization c))=∏c∈T,c := prod_congr rfl (fun c hc => by rw [power hc,pow_one])
  have dv : 2∣n := by
    rcases (pr p (mem_sdiff.mp hp).1).1.eq_two_or_odd with p2|podd
    · exact ((ordinary_mem pr (mem_sdiff.mp hp).1).2.1 p2).elim
    · dsimp [n]; omega
  refine ⟨T,cover,n.factorization 2,n.factorization 3,Nat.prime_two.factorization_pos_of_dvd npos dv,(term_le hp 3).trans (budget pr eq state.sub),?_⟩
  change n=_
  calc
    n = ∏c∈n.primeFactors,c^(n.factorization c) := Nat.prod_primeFactors_pow_factorization npos
    _ = ∏c∈J,c^(n.factorization c) := full
    _ = _ := by dsimp only [J]; rw [prod_insert a2,prod_insert az,reduced,mul_assoc]

/- Subset products up to the supplied bound, pruned before multiplication. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
def products : List ℕ → ℕ → List ℕ
 | [],_ => [1]
 | c::cs,h => products cs h ++ if c=0 ∨ h<c then [] else (products cs (h/c)).map (c*·)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem products_cover (O : List ℕ) (T : Finset ℕ) (h : ℕ) (sub : T⊆O.toFinset)
    (positive : ∀c∈T,0<c) (bound : (∏c∈T,c)≤h) : (∏c∈T,c)∈products O h := by
  induction O generalizing T h with
  | nil =>
    have e : T=∅ := Finset.subset_empty.mp (by simpa using sub)
    simp [e,products]
  | cons c os ih =>
    by_cases hc : c∈T
    · have co := positive c hc
      have split := mul_prod_erase T (fun z : ℕ => z) hc
      have large : c≤h := by
        have hp : 0 < ∏z∈T.erase c,z := prod_pos fun q hq => positive q (mem_of_mem_erase hq)
        have ge := Nat.mul_le_mul_left c (show 1≤∏z∈T.erase c,z by omega)
        simpa only [Nat.mul_one] using ge.trans (split.trans_le bound)
      have subset : T.erase c⊆os.toFinset := by
        intro q hq
        have v := sub (mem_of_mem_erase hq)
        rw [List.toFinset_cons] at v
        exact (mem_insert.mp v).resolve_left (ne_of_mem_erase hq)
      have bnd : (∏z∈T.erase c,z)≤h/c := (Nat.le_div_iff_mul_le co).mpr (by simpa [mul_comm] using split.trans_le bound)
      have child := ih (T.erase c) (h/c) subset (fun q hq => positive q (mem_of_mem_erase hq)) bnd
      apply List.mem_append_right
      rw [if_neg (show ¬(c=0 ∨ h<c) by omega)]
      exact List.mem_map.mpr ⟨_,child,split⟩
    · apply List.mem_append_left
      apply ih _ _ _ positive bound
      intro q hq
      have v := sub hq
      rw [List.toFinset_cons] at v
      exact (mem_insert.mp v).resolve_left (fun eq => hc (eq ▸ hq))

end OMA.Wald773

/- A bounded divisor catalogue for the least unexamined source prime. -/
namespace OMA.Wald773
open Finset OMA.Prefix43

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
def doubles (h : ℕ) : ℕ → ℕ → List ℕ
 | 0,_ => []
 | fuel+1,n => if n≤h then n :: doubles h fuel (2*n) else []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
def smooth (h kfuel : ℕ) : ℕ → ℕ → List ℕ
 | 0,_ => []
 | zfuel+1,n => if 2*n≤h then doubles h kfuel (2*n) ++ smooth h kfuel zfuel (3*n) else []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem doubles_cover {h n k fuel : ℕ} (steps : k<fuel) (bound : n*2^k≤h) :
    n*2^k∈doubles h fuel n := by
  induction fuel generalizing n k with
  | zero => omega
  | succ f ih =>
    have base : n≤h := (Nat.le_mul_of_pos_right n (by positivity : 0<2^k)).trans bound
    rw [doubles,if_pos base]
    cases k with
    | zero => simp
    | succ k =>
      have eq : n*2^(k+1)=(2*n)*2^k := by rw [pow_succ]; ring
      rw [eq] at bound ⊢
      exact List.mem_cons_of_mem _ (ih (by omega) bound)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem smooth_cover {h n l k zfuel kfuel : ℕ} (zs : l<zfuel) (ks : k<kfuel)
    (bound : n*3^l*2^(k+1)≤h) : n*3^l*2^(k+1)∈smooth h kfuel zfuel n := by
  induction zfuel generalizing n l with
  | zero => omega
  | succ f ih =>
    have e : 2*n*(3^l*2^k)=n*3^l*2^(k+1) := by rw [pow_succ]; ring
    have base : 2*n≤h := (Nat.le_mul_of_pos_right (2*n) (by positivity : 0<3^l*2^k)).trans (e.trans_le bound)
    rw [smooth,if_pos base]
    cases l with
    | zero =>
      have eq : n*3^0*2^(k+1)=(2*n)*2^k := by rw [pow_succ]; ring
      rw [eq] at bound ⊢
      exact List.mem_append_left _ (doubles_cover ks bound)
    | succ l =>
      have eq : n*3^(l+1)*2^(k+1)=(3*n)*3^l*2^(k+1) := by rw [pow_succ 3]; ring
      rw [eq] at bound ⊢
      exact List.mem_append_right _ (ih (by omega) bound)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
def catalog (O : List ℕ) (b m h : ℕ) : List ℕ :=
  (products O (h/2)).flatMap fun d => ((smooth h 48 (b+1) d).filter (fun n => m<n)).map (·-1)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem catalog_cover {X S : Finset ℕ} {O : List ℕ} {a p m h : ℕ}
    (pr : PrimeSet X) (eq : Balance a X) (state : Known X S O.toFinset)
    (hp : p∈X\S) (first : ∀q∈X\S,p≤q) (lower : m≤p) (upper : p<h)
    (pow2 : h<2^48) : p∈catalog O (left3 S) m h := by
  obtain ⟨T,sub,k,l,kpos,lbound,formprod⟩ := first_shape pr eq state hp first
  obtain ⟨b,rfl⟩ : ∃b,k=b+1 := ⟨k-1,by omega⟩
  let d := ∏c∈T,c
  have dp : 0<d := prod_pos fun c hc => by
    by_contra! no
    have z : c=0 := by omega
    have zero : d=0 := by exact prod_eq_zero hc z
    dsimp only [d] at zero
    rw [zero,mul_zero] at formprod
    omega
  have bound : d*3^l*2^(b+1)≤h := by
    calc d*3^l*2^(b+1) = p+1 := by rw [formprod]; dsimp only [d]; ring
         _ ≤ h := upper
  have kp : 0 < 2^b := by positivity
  have lp : 0 < 3^l := by positivity
  have twoD : d*2≤h := by
    have q := Nat.le_mul_of_pos_right (d*2) (by positivity : 0<3^l*2^b)
    calc _ ≤ (d*2)*(3^l*2^b) := q
         _ = d*3^l*2^(b+1) := by rw [pow_succ]; ring
         _ ≤ h := bound
  have dlo : d≤h/2 := (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr twoD
  have posT (c : ℕ) (hc : c∈T) : 0<c := by
    by_contra! no
    have z : c=0 := by omega
    have nz : d=0 := prod_eq_zero hc z
    omega
  have enough2 : b<48 := by
    by_contra! far
    have p2 := Nat.pow_le_pow_right (by decide : 0<2) far
    rw [pow_succ] at bound
    have m := Nat.le_mul_of_pos_left (2^b*2) (Nat.mul_pos dp lp)
    omega
  have enough3 : l<left3 S+1 := by omega
  have form : d*3^l*2^(b+1)=p+1 := by rw [formprod]; dsimp only [d]; ring
  apply List.mem_flatMap.mpr
  refine ⟨d,products_cover O T (h/2) sub posT dlo,?_⟩
  apply List.mem_map.mpr
  refine ⟨p+1,List.mem_filter.mpr ⟨?_,by simpa using lower⟩,by omega⟩
  exact form ▸ smooth_cover enough3 enough2 bound

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
def Valid (opts : List ℕ) (q w : ℕ) : Prop := q∈opts ∨ q≤1 ∨ q∈Banned ∨ q=773 ∨
  43∣q+1 ∨ 11∣q+1 ∨ (1<w ∧ w<q ∧ w∣q)
instance (opts q w) : Decidable (Valid opts q w) := by unfold Valid; infer_instance
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
def rows (opts : List ℕ) : List ℕ → List ℕ → Bool
 | [],_ => true
 | _::_,[] => false
 | q::qs,w::ws => decide (Valid opts q w) && rows opts qs ws

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem allowed {X S O : Finset ℕ} {a : ℕ} (pr : PrimeSet X) (eq : Balance a X)
    (state : Known X S O) {p : ℕ} {qs opts ws : List ℕ}
    (hp : p∈X\S) (member : p∈qs) (table : rows opts qs ws=true) : p∈opts := by
  have px := (mem_sdiff.mp hp).1
  have fresh : p≠773 := fun v => (mem_sdiff.mp hp).2 (v ▸ state.m773)
  induction qs generalizing ws with
  | nil => simp at member
  | cons q qs ih =>
    cases ws with
    | nil => simp [rows] at table
    | cons w ws =>
      simp only [rows,Bool.and_eq_true,decide_eq_true_eq] at table
      rcases List.mem_cons.mp member with rfl|later
      · rcases table.1 with good|low|ban|v|d43|d11|⟨one,lt,dv⟩
        · exact good
        · have := (pr p px).1.two_le;omega
        · exact ((pr p px).2 ban).elim
        · exact (fresh v).elim
        · exact (sole43 pr eq (state.sub state.m773) px fresh d43).elim
        · exact ((pr 11 (child pr eq (by decide) px d11)).2 (by decide)).elim
        · rcases (Nat.dvd_prime (pr p px).1).mp dv with v|v <;> omega
      · exact ih later table.2

end OMA.Wald773

/- Soundness of a finite tree of ordered least-prime choices. The
certificate needs just an interval, tail layer, proper divisors and children. -/
namespace OMA.Wald773
open Finset OMA.Prefix43

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
inductive Tree where
  | step (m h : ℕ) (witnesses : List ℕ) (children : List (ℕ×Tree))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
def Bounds (lo hi : ℚ) (S O : List ℕ) (f m h : ℕ) : Prop :=
  (m ≤ f ∨ (1 < m ∧ hi ≤ A (m-1)*mass S.toFinset)) ∧ 4 ≤ h ∧ h < 2^48 ∧
  mass S.toFinset*(((h:ℚ)+1)/((h:ℚ)-3))*(B h)^(O.toFinset.card+left3 S.toFinset) < lo
instance (lo hi S O f m h) : Decidable (Bounds lo hi S O f m h) := by unfold Bounds;infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
def validate (lo hi : ℚ) : ℕ → List ℕ → List ℕ → ℕ → Tree → Bool
 | 0,_,_,_,_ => false
 | fuel+1,S,O,f,.step m h ws next =>
   decide (Bounds lo hi S O f m h) &&
     (decide (h ≤ m) || rows (next.map Prod.fst) (catalog O (left3 S.toFinset) m h) ws) &&
     next.all (fun z => validate lo hi fuel (z.1::S) (z.1::O.filter (fun q => ¬q ∣ z.1+1)) (z.1+1) z.2)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem min_lower {X S : Finset ℕ} {m p : ℕ} {hi : ℚ}
    (upper : ∀A⊆X,mass A < hi) (sub : S⊆X) (pr : ∀q∈X,q.Prime) (hp : p∈X\S)
    (pos : 1 < m) (cal : hi ≤ A (m-1)*mass S) : m ≤ p := by
  obtain ⟨px,ns⟩ := mem_sdiff.mp hp
  by_contra! smaller
  have ppos : (0:ℚ) < p := by exact_mod_cast (pr p px).pos
  have mpos : (0:ℚ) < (m-1:ℕ) := by exact_mod_cast (show 0 < m-1 by omega)
  have ord : (p:ℚ) ≤ (m-1:ℕ) := by exact_mod_cast (show p ≤ m-1 by omega)
  have anti : A (m-1) ≤ A p := by
    have v : (1:ℚ)/(m-1:ℕ) ≤ 1/(p:ℚ) := (div_le_div_iff₀ mpos ppos).mpr (by simpa using ord)
    unfold A
    linarith
  have posS : 0 ≤ mass S := prod_nonneg fun p _ => by unfold A; positivity
  have ru := upper (insert p S) (insert_subset_iff.mpr ⟨px,sub⟩)
  have eq : mass (insert p S)=A p*mass S := prod_insert ns
  rw [eq] at ru
  exact (not_le_of_gt ru) (cal.trans (mul_le_mul_of_nonneg_right anti posS))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem sound {a : ℕ} {X : Finset ℕ} {lo hi : ℚ} (model : Model a X lo hi) (fuel : ℕ)
    (S O : List ℕ) (f : ℕ) (t : Tree) (state : Known X S.toFinset O.toFinset)
    (after : ∀q∈X\S.toFinset,f ≤ q) (checked : validate lo hi fuel S O f t=true) : False := by
  induction fuel generalizing S O f t with
  | zero => simp [validate] at checked
  | succ n ih =>
    obtain ⟨m,h,ws,children⟩ := t
    simp only [validate,Bool.and_eq_true,decide_eq_true_eq] at checked
    obtain ⟨⟨numeric,census⟩,verified⟩ := checked
    obtain ⟨mBound,room,p2,limit⟩ := numeric
    have existsNext : ∃q∈X\S.toFinset,q < h := by
      by_contra! large
      exact (not_lt_of_ge model.low) ((uniform_cap model.pr model.eq state room large).trans_lt limit)
    obtain ⟨q,qr,qh⟩ := existsNext
    let R := X\S.toFinset
    let p := R.min' ⟨q,qr⟩
    have pr : p∈R := R.min'_mem _
    have first (y : ℕ) (hy : y∈R) : p ≤ y := R.min'_le _ hy
    have ph : p < h := (first q qr).trans_lt qh
    have pm : m ≤ p := mBound.elim (fun mf => mf.trans (after p pr))
      (fun weight => min_lower model.high state.sub (fun q h => (model.pr q h).1) pr weight.1 weight.2)
    have ch : h ≤ m ∨ rows (children.map Prod.fst) (catalog O (left3 S.toFinset) m h) ws=true := by simpa using census
    have pass := ch.resolve_left (by omega)
    have member := allowed model.pr model.eq state pr
      (catalog_cover model.pr model.eq state pr first pm ph p2) pass
    obtain ⟨⟨v,child⟩,hr,eq⟩ := List.mem_map.mp member
    dsimp only at eq
    subst v
    have level := List.all_eq_true.mp verified (p,child) hr
    have nextState := extend model.pr model.eq state pr
    have sets : (p::O.filter (fun z => ¬z ∣ p+1)).toFinset = insert p (O.toFinset.filter fun z => ¬z ∣ p+1) := by
      ext x
      simp
    apply ih (p::S) (p::O.filter (fun z => ¬z ∣ p+1)) (p+1) child _ _ level
    · simpa only [sets,List.toFinset_cons] using nextState
    · intro y hy
      rw [List.toFinset_cons] at hy
      obtain ⟨x,ns⟩ := mem_sdiff.mp hy
      have np : y≠p := fun eq => ns (eq ▸ mem_insert_self _ _)
      have yR : y∈R := mem_sdiff.mpr ⟨x,fun ys => ns (mem_insert_of_mem ys)⟩
      have le := first y yR
      omega

end OMA.Wald773

/- The branch in which 47 is present and 23 and 31 are both absent has
331 exact prefix states. The largest interval stops at 32769. -/
namespace OMA.Wald773
open Finset OMA.Prefix43
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
abbrev need : ℚ := c43*(65536/65537)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def t1 : Tree := (Tree.step 54 513 [3,0,3,7,5,0,0,0,11,7,3,11,3,0,3,0,3,0] [(71,(Tree.step 72 1025 [0,3,7,3,3,11,3,0,3,0,3,7,3,0,3] [(127,(Tree.step 128 2049 [3,7,3,23,3,11,3,0,3,0,3,7,3,3,0,3,5,11,3,5,3] [(211,(Tree.step 212 4097 [3,7,3,23,3,3,11,3,0,3,31,0,3,5,3,11,3,5,3,17,0,3,7,3] [(283,(Tree.step 430 8193 [7,3,23,3,0,3,11,3,0,3,31,3,3,5,3,17,3,3,7,3,43,5,3,31,3] [(751,(Tree.step 1005 16385 [3,23,3,0,3,3,11,3,83,5,3,17,3,5,7,3,43,3,3,31,3,5,19,3,0,3] [(6007,(Tree.step 6008 32769 [0,3,7,3,83,3,3,5,3,43,3,113,5,3,41,3] [(8191,(Tree.step 8192 32769 [3,7,83,3,5,3,3,113,5,3,41,3,0,3] [(16381,(Tree.step 16382 32769 [3,7,3,3,113,3,3,181] []))]))])),(8191,(Tree.step 8192 32769 [3,7,83,3,5,3,3,113,5,3,3,7,0,3] [(16381,(Tree.step 16382 32769 [3,7,3,3,113,3,7,181] []))]))])),(8191,(Tree.step 8192 8192 [] []))])),(421,(Tree.step 422 4097 [7,3,23,3,3,11,0,3,31,3,5,3,3,5,3,17,29,3,7] [(751,(Tree.step 752 8193 [3,23,3,0,3,11,3,5,3,7,5,3,17,3,29,3,7,3,19,3,0] [(6007,(Tree.step 6008 8193 [0,3,3,3] [(8191,(Tree.step 8192 16385 [3,83,3,5,19,41,0] [(16381,(Tree.step 16382 16382 [] []))]))])),(8191,(Tree.step 8192 8192 [] []))]))])),(751,(Tree.step 752 4097 [3,23,3,3,11,5,3,5,3,17,3,7,3,19,3] []))])),(283,(Tree.step 284 2049 [7,3,23,3,3,0,3,3,7,3,3,5,3,5,3] [(751,(Tree.step 752 4097 [3,23,3,3,11,7,3,0,5,3,17,3,31,19,3] [(3391,(Tree.step 3392 3392 [] []))]))])),(751,(Tree.step 752 2049 [3,23,3,7,3,5,5,3,19] []))])),(211,(Tree.step 212 1025 [3,7,3,3,0,0,3,0,3] [(283,(Tree.step 284 2049 [7,3,23,3,3,0,3,0,3,7,5,3] [(421,(Tree.step 422 2049 [7,3,23,3,0,3,5,3,29,3] [(751,(Tree.step 752 2049 [3,23,3,3,29,3,19] []))])),(751,(Tree.step 752 2049 [3,23,3,3,7,3,19] []))])),(421,(Tree.step 422 2049 [7,3,23,3,0,3,3,5,29,3] [(751,(Tree.step 752 2049 [3,23,3,5,29,3,19] []))])),(751,(Tree.step 752 1025 [3,3] []))])),(283,(Tree.step 284 1025 [7,3,3,0,3,7,5] [(751,(Tree.step 752 1025 [3,7] []))])),(751,(Tree.step 752 752 [] []))])),(127,(Tree.step 128 1025 [3,7,3,0,0,13,11,7,5,11,3,0,0,0,5,0,3,7,0,5,0,11,3,5,0] [(191,(Tree.step 192 1025 [3,7,3,0,13,3,0,0,0,0,3,7,0,5,11,3,5,0,3,7] [(211,(Tree.step 212 2049 [3,7,3,23,0,13,5,3,3,0,3,0,0,7,11,3,5,3,0,0,3,7,3,5,0,3,7,5] [(281,(Tree.step 282 2049 [7,3,23,3,3,5,3,3,7,3,0,3,7,3,0] [(421,(Tree.step 422 2049 [7,3,23,3,3,5,3,7,3,3,0,29,3] [(1123,(Tree.step 1124 2049 [23,3,3,3,3] []))])),(1123,(Tree.step 1124 2049 [23,3,3,3,7] []))])),(383,(Tree.step 384 2049 [7,3,23,3,0,3,3,5,3,7,3,0,3,7,3,0] [(421,(Tree.step 422 2049 [7,3,23,3,0,3,3,5,3,7,3,3,0,29,3] [(751,(Tree.step 752 2049 [3,23,3,5,3,7,3,3,0,29,3,19] [(1531,(Tree.step 1532 4097 [23,3,3,11,3,17,5,3,7,3,0] [(3061,(Tree.step 3062 3062 [] []))]))])),(1531,(Tree.step 1532 2049 [23,3,3,3] []))])),(751,(Tree.step 752 2049 [3,23,3,5,3,7,3,3,7,3,0,19] [(1531,(Tree.step 1532 2049 [23,3,3,7] []))])),(1531,(Tree.step 1532 1532 [] []))])),(421,(Tree.step 422 2049 [7,3,23,13,5,3,0,3,0,7,3,5,3,0,0,7,3,5,29,3] [(563,(Tree.step 564 2049 [3,23,3,5,3,7,3,29,3,3] [])),(751,(Tree.step 752 2049 [3,23,13,5,3,5,3,0,0,7,3,5,29,3,19] [(761,(Tree.step 762 2049 [3,23,3,7,3,29,3,19,3] [])),(1523,(Tree.step 1524 1524 [] []))])),(761,(Tree.step 762 2049 [3,23,3,3,7,3,29,3,3] [])),(1523,(Tree.step 1524 1524 [] []))])),(563,(Tree.step 564 2049 [3,23,3,5,3,7,3,3,7,3] [])),(751,(Tree.step 752 2049 [3,23,13,5,3,5,3,0,0,7,3,5,3,7,5,19] [(761,(Tree.step 762 2049 [3,23,3,7,3,3,7,19,3] [])),(1523,(Tree.step 1524 1524 [] []))])),(761,(Tree.step 762 2049 [3,23,3,3,7,3,3,7,3] [])),(1523,(Tree.step 1524 1524 [] []))])),(281,(Tree.step 282 1025 [7,3,3,7,3,5,3,7,3] [])),(317,(Tree.step 318 1025 [7,3,3,0,3,5,3,7,3] [(751,(Tree.step 752 1025 [3,5,7] []))])),(383,(Tree.step 384 1025 [7,3,0,3,7,3,5,7,3] [(751,(Tree.step 752 2049 [3,23,3,7,3,5,3,7,3,3,0,19] [(1531,(Tree.step 1532 1532 [] []))]))])),(563,(Tree.step 564 1025 [3,7,5,7] [])),(751,(Tree.step 752 1025 [3,13,7,5,0,7] [(761,(Tree.step 762 1025 [3,7,7] []))])),(761,(Tree.step 762 1025 [3,7,7] []))])),(211,(Tree.step 212 1025 [3,7,3,0,13,7,5,3,0,0,0,5,11,3,5,0,0,3] [(281,(Tree.step 282 1025 [7,3,0,13,3,5,0,0,3,3] [(383,(Tree.step 384 1025 [7,3,3,5,0,3,3,3] [(421,(Tree.step 422 2049 [7,3,23,3,3,5,3,3,0,3,0,29,3] [(1123,(Tree.step 1124 2049 [23,3,3,0,3] [(1531,(Tree.step 1532 1532 [] []))])),(1531,(Tree.step 1532 1532 [] []))]))])),(421,(Tree.step 422 1025 [7,3,13,3,5,0,3,29] [(761,(Tree.step 762 1025 [3,29] []))])),(761,(Tree.step 762 1025 [3,3] []))])),(383,(Tree.step 384 1025 [7,3,13,0,0,3,5,0,0,3,3] [(421,(Tree.step 422 2049 [7,3,23,13,5,3,0,3,0,7,3,5,3,0,0,3,0,29,3] [(563,(Tree.step 564 2049 [3,23,3,5,3,3,0,29,3,3] [(1531,(Tree.step 1532 1532 [] []))])),(751,(Tree.step 752 2049 [3,23,13,5,3,5,3,0,0,3,0,29,3,19] [(761,(Tree.step 762 2049 [3,23,3,3,0,29,3,19,3] [(1531,(Tree.step 1532 1532 [] []))])),(1523,(Tree.step 1524 1524 [] [])),(1531,(Tree.step 1532 1532 [] []))])),(761,(Tree.step 762 2049 [3,23,3,3,3,0,29,3,3] [(1531,(Tree.step 1532 1532 [] []))])),(1523,(Tree.step 1524 1524 [] [])),(1531,(Tree.step 1532 1532 [] []))])),(563,(Tree.step 564 1025 [3,5,3,3] [])),(751,(Tree.step 752 1025 [3,13,5,0,3,3] [(761,(Tree.step 762 1025 [3,3,3] []))])),(761,(Tree.step 762 1025 [3,3,3] []))])),(421,(Tree.step 422 1025 [7,3,13,5,0,0,5,3,5,0,29] [(563,(Tree.step 564 1025 [3,13,5,0,29] [(761,(Tree.step 762 1025 [3,29] []))])),(751,(Tree.step 752 1025 [3,13,5,0,29] [(761,(Tree.step 762 1025 [3,13,29] []))])),(761,(Tree.step 762 1025 [3,13,29] []))])),(563,(Tree.step 564 1025 [3,13,5,0,3] [(761,(Tree.step 762 762 [] []))])),(751,(Tree.step 752 1025 [3,13,5,0,3] [(761,(Tree.step 762 1025 [3,13,3] []))])),(761,(Tree.step 762 762 [] []))])),(281,(Tree.step 282 1025 [7,3,0,13,3,7,0,5,3,5,0,3] [(317,(Tree.step 318 1025 [7,3,3,5,3,3] [])),(383,(Tree.step 384 1025 [7,3,3,7,3,5,3,3] [])),(761,(Tree.step 762 762 [] []))])),(317,(Tree.step 318 1025 [7,3,0,13,3,0,0,3,5,0,3] [(383,(Tree.step 384 1025 [7,3,0,3,5,3,3] [(751,(Tree.step 752 1025 [3,5,3] []))])),(563,(Tree.step 564 1025 [3,5,3] [])),(751,(Tree.step 752 752 [] [])),(761,(Tree.step 762 762 [] []))])),(383,(Tree.step 384 1025 [7,3,13,0,0,3,7,5,3,5,0,3] [(563,(Tree.step 564 1025 [3,7,5,3] [])),(751,(Tree.step 752 1025 [3,13,7,5,0,3] [(761,(Tree.step 762 762 [] []))])),(761,(Tree.step 762 762 [] []))])),(563,(Tree.step 564 1025 [3,13,7,5,5,0] [(761,(Tree.step 762 762 [] []))])),(751,(Tree.step 752 752 [] [])),(761,(Tree.step 762 762 [] [])),(953,(Tree.step 954 954 [] []))])),(191,(Tree.step 192 1025 [3,7,3,0,13,3,0,0,0,0,3,7,0,5,3,7] [(211,(Tree.step 212 1025 [3,7,3,0,13,3,0,0,0,3,7,0,3] [(281,(Tree.step 282 1025 [7,3,3,7,0,3,3] [(421,(Tree.step 422 1025 [7,3,7,3,29] []))])),(383,(Tree.step 384 1025 [7,3,0,7,0,3,3] [(421,(Tree.step 422 1025 [7,3,0,7,3,29] [(751,(Tree.step 752 1025 [3,7,3,29] []))])),(751,(Tree.step 752 1025 [3,7,3,3] []))])),(421,(Tree.step 422 1025 [7,3,13,0,0,7,29] [(563,(Tree.step 564 1025 [3,7,29] [])),(751,(Tree.step 752 752 [] []))])),(563,(Tree.step 564 1025 [3,7,3] [])),(751,(Tree.step 752 752 [] []))])),(281,(Tree.step 282 513 [7,3,3] [])),(317,(Tree.step 318 513 [7,3,3] [])),(383,(Tree.step 384 1025 [7,3,0,3,7,7,3] [(751,(Tree.step 752 752 [] []))])),(563,(Tree.step 564 564 [] [])),(751,(Tree.step 752 752 [] []))])),(211,(Tree.step 212 513 [3,7,0,7,3,0,0] [(281,(Tree.step 282 513 [7,0,0] [(383,(Tree.step 384 1025 [7,3,0,3,3,3] [(421,(Tree.step 422 1025 [7,3,3,3,29] []))])),(421,(Tree.step 422 1025 [7,3,13,3,29] []))])),(383,(Tree.step 384 1025 [7,3,13,0,0,0,3,3] [(421,(Tree.step 422 1025 [7,3,13,0,0,3,29] [(563,(Tree.step 564 1025 [3,3,29] [])),(751,(Tree.step 752 752 [] []))])),(563,(Tree.step 564 564 [] [])),(751,(Tree.step 752 752 [] []))])),(421,(Tree.step 422 1025 [7,3,13,5,0,0,5,29] [(563,(Tree.step 564 564 [] [])),(751,(Tree.step 752 752 [] []))]))])),(281,(Tree.step 282 513 [7,0,3,0] [(317,(Tree.step 318 513 [7] [])),(383,(Tree.step 384 513 [7,3] []))])),(317,(Tree.step 318 513 [7,0,3] [(383,(Tree.step 384 513 [7] []))])),(383,(Tree.step 384 513 [7,3] []))])

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def t171 : Tree := (Tree.step 72 513 [0,3,7,5,0,0,11,7,0,5,0,3,11,3,0,3,0,5] [(107,(Tree.step 108 513 [0,3,7,11,3,3,0,3,7] [(127,(Tree.step 128 1025 [3,7,3,11,3,0,3,0,3,3,7,3,11,3,5] [(283,(Tree.step 284 1025 [7,3,3,0,7,3,3,5,5] [(751,(Tree.step 752 1025 [3,3,5] []))])),(751,(Tree.step 752 752 [] []))])),(283,(Tree.step 284 513 [7,3,7] []))])),(127,(Tree.step 128 1025 [3,7,3,0,0,13,11,7,5,5,0,0,11,3,0,0,0,5,3,0,3,5,23,11,3,5,0] [(191,(Tree.step 192 1025 [3,7,3,0,13,7,5,3,0,0,0,5,0,3,5,23,11,3,5,0,3,7] [(281,(Tree.step 282 1025 [7,3,0,13,0,3,5,23,3,5,0,3,7,3] [(283,(Tree.step 284 1025 [7,3,0,13,3,5,0,3,7,3,5] [(383,(Tree.step 384 2049 [7,3,23,3,3,5,3,7,3,3,0,5,3,3,0] [(1123,(Tree.step 1124 2049 [23,3,3,3,3,0] [(1531,(Tree.step 1532 1532 [] []))])),(1531,(Tree.step 1532 1532 [] []))])),(761,(Tree.step 762 1025 [3,7] []))])),(383,(Tree.step 384 1025 [7,3,3,3,5,7,3,3] [])),(761,(Tree.step 762 762 [] []))])),(283,(Tree.step 284 1025 [7,3,0,13,7,5,3,0,0,5,3,5,0,3,7,5] [(383,(Tree.step 384 1025 [7,3,13,0,0,3,5,0,7,5,3] [(563,(Tree.step 564 1025 [3,5,7,5,3] [])),(751,(Tree.step 752 2049 [3,23,13,5,3,5,3,0,0,7,3,5,3,0,3,0,19] [(761,(Tree.step 762 2049 [3,23,3,7,3,3,3,0,19,3] [(1531,(Tree.step 1532 1532 [] []))])),(1523,(Tree.step 1524 1524 [] [])),(1531,(Tree.step 1532 1532 [] [])),(1697,(Tree.step 1698 1698 [] []))])),(761,(Tree.step 762 1025 [3,7,3] []))])),(563,(Tree.step 564 1025 [3,13,5,0,7,5] [(761,(Tree.step 762 1025 [3,7] []))])),(751,(Tree.step 752 1025 [3,13,5,0,7] [(761,(Tree.step 762 1025 [3,13,7] []))])),(761,(Tree.step 762 1025 [3,13,7] []))])),(383,(Tree.step 384 1025 [7,3,13,0,0,3,5,23,3,5,0,7,3] [(563,(Tree.step 564 1025 [3,3,5,7,3] [])),(751,(Tree.step 752 1025 [3,13,23,5,0,7,3] [(761,(Tree.step 762 1025 [3,7,3] []))])),(761,(Tree.step 762 1025 [3,7,3] []))])),(563,(Tree.step 564 1025 [3,13,3,23,5,0,7] [(761,(Tree.step 762 762 [] []))])),(751,(Tree.step 752 1025 [3,13,23,5,0,7] [(761,(Tree.step 762 762 [] []))])),(761,(Tree.step 762 762 [] []))])),(281,(Tree.step 282 1025 [7,3,0,13,7,5,0,3,5,23,3,5,0,3] [(283,(Tree.step 284 1025 [7,3,0,13,7,5,3,5,0,3,5] [(383,(Tree.step 384 1025 [7,3,13,3,5,0,3,5,3] [(761,(Tree.step 762 1025 [3,3] []))])),(761,(Tree.step 762 762 [] []))])),(383,(Tree.step 384 1025 [7,3,13,3,5,23,3,5,0,3,3] [(761,(Tree.step 762 762 [] []))])),(761,(Tree.step 762 762 [] []))])),(283,(Tree.step 284 1025 [7,3,0,13,7,5,0,0,3,0,0,5,3,5,0,5] [(383,(Tree.step 384 1025 [7,3,13,5,0,0,5,3,5,0,5,3] [(563,(Tree.step 564 1025 [3,13,5,0,5,3] [(761,(Tree.step 762 762 [] []))])),(751,(Tree.step 752 1025 [3,13,5,0,3] [(761,(Tree.step 762 1025 [3,13,3] []))])),(761,(Tree.step 762 762 [] []))])),(431,(Tree.step 432 1025 [7,3,0,3,5,5,3] [(751,(Tree.step 752 752 [] []))])),(563,(Tree.step 564 1025 [3,13,5,5,0,5] [(761,(Tree.step 762 762 [] []))])),(751,(Tree.step 752 752 [] [])),(761,(Tree.step 762 762 [] [])),(863,(Tree.step 864 864 [] []))])),(383,(Tree.step 384 1025 [7,3,13,5,0,0,5,3,5,23,3,5,0,3] [(563,(Tree.step 564 1025 [3,13,3,23,5,0,3] [(761,(Tree.step 762 762 [] []))])),(751,(Tree.step 752 752 [] [])),(761,(Tree.step 762 762 [] []))])),(431,(Tree.step 432 1025 [7,3,0,3,3,5,3] [(751,(Tree.step 752 752 [] []))])),(563,(Tree.step 564 1025 [3,13,5,3,23,5,0] [(761,(Tree.step 762 762 [] []))])),(751,(Tree.step 752 752 [] [])),(761,(Tree.step 762 762 [] [])),(863,(Tree.step 864 864 [] []))])),(191,(Tree.step 192 513 [3,7,0,7,3,0,0,5,3] [(281,(Tree.step 282 513 [7,0,0,5,3] [(283,(Tree.step 284 1025 [7,3,0,13,3,7,3,5] [(383,(Tree.step 384 1025 [7,3,7,3,5,3] []))])),(383,(Tree.step 384 1025 [7,3,3,7,3,3] []))])),(283,(Tree.step 284 1025 [7,3,0,13,7,5,3,0,0,5,3,7,5] [(383,(Tree.step 384 1025 [7,3,13,0,0,7,5,3] [(563,(Tree.step 564 1025 [3,7,5,3] [])),(751,(Tree.step 752 752 [] []))])),(563,(Tree.step 564 564 [] [])),(751,(Tree.step 752 752 [] []))])),(383,(Tree.step 384 1025 [7,3,13,0,0,3,5,23,7,3] [(563,(Tree.step 564 564 [] [])),(751,(Tree.step 752 752 [] []))]))])),(281,(Tree.step 282 513 [7,0,7,0,5] [(283,(Tree.step 284 513 [7,0,7] [(383,(Tree.step 384 513 [7] []))])),(383,(Tree.step 384 513 [7,5] []))])),(283,(Tree.step 284 513 [7,0,7,0,3] [(383,(Tree.step 384 1025 [7,3,13,5,0,0,5,5,3] [(563,(Tree.step 564 564 [] [])),(751,(Tree.step 752 752 [] []))])),(431,(Tree.step 432 432 [] []))])),(383,(Tree.step 384 513 [7,5] [])),(431,(Tree.step 432 432 [] []))])

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def t273 : Tree := (Tree.step 108 513 [0,3,7,0,0,11,7,11,3,0,3,7] [(127,(Tree.step 128 513 [3,7,0,0,11,7,11,3,0,3,7,11,3] [(191,(Tree.step 192 1025 [3,7,3,0,13,3,0,0,0,3,7,3,0,11,3,5,0,3,7] [(281,(Tree.step 282 1025 [7,3,7,3,3,5,3,7,3] [])),(383,(Tree.step 384 1025 [7,3,0,7,3,3,5,7,3] [(751,(Tree.step 752 752 [] []))])),(563,(Tree.step 564 564 [] [])),(641,(Tree.step 642 642 [] [])),(751,(Tree.step 752 752 [] [])),(761,(Tree.step 762 762 [] []))])),(281,(Tree.step 282 513 [7,0,7,3] [(383,(Tree.step 384 513 [7,7,3] []))])),(383,(Tree.step 384 513 [7,7,3] []))])),(191,(Tree.step 192 513 [3,7,0,3,0,3,7,3] [(281,(Tree.step 282 513 [7,7,3] [])),(383,(Tree.step 384 513 [7,7] []))])),(281,(Tree.step 282 513 [7,0,7] [(383,(Tree.step 384 384 [] []))])),(383,(Tree.step 384 384 [] []))])

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def t292 : Tree := (Tree.step 128 513 [3,7,0,0,11,7,5,0,7,17,5,11,3,0,11,3] [(191,(Tree.step 192 1025 [3,7,3,0,13,7,5,5,0,0,17,0,3,0,0,0,5,11,3,5,0,3,7] [(281,(Tree.step 282 1025 [7,3,0,13,7,5,0,0,3,5,0,3,7,3] [(383,(Tree.step 384 1025 [7,3,13,5,3,5,0,7,3,3] [(761,(Tree.step 762 762 [] []))])),(431,(Tree.step 432 513 [7,3] [])),(761,(Tree.step 762 762 [] [])),(863,(Tree.step 864 864 [] []))])),(383,(Tree.step 384 1025 [7,3,13,5,0,0,0,0,5,3,5,0,7,3] [(431,(Tree.step 432 513 [7,3] [])),(563,(Tree.step 564 564 [] [])),(751,(Tree.step 752 752 [] [])),(761,(Tree.step 762 762 [] [])),(863,(Tree.step 864 864 [] []))])),(431,(Tree.step 432 513 [7,3] [])),(563,(Tree.step 564 564 [] [])),(647,(Tree.step 648 648 [] [])),(751,(Tree.step 752 752 [] [])),(761,(Tree.step 762 762 [] [])),(863,(Tree.step 864 864 [] []))])),(281,(Tree.step 282 513 [7,0,7,0,17,3] [(383,(Tree.step 384 513 [7,0,3] [(431,(Tree.step 432 432 [] []))])),(431,(Tree.step 432 432 [] []))])),(383,(Tree.step 384 513 [7,0,3] [(431,(Tree.step 432 432 [] []))])),(431,(Tree.step 432 432 [] []))])

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def t319 : Tree := (Tree.step 192 513 [3,7,0,7,5,0,17,3,0,3] [(281,(Tree.step 282 513 [7,0,7,0,3] [(383,(Tree.step 384 513 [7] [])),(431,(Tree.step 432 432 [] []))])),(383,(Tree.step 384 513 [7,0] [(431,(Tree.step 432 432 [] []))])),(431,(Tree.step 432 432 [] []))])

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def t326 : Tree := (Tree.step 282 513 [7,0,7,0,17] [(383,(Tree.step 384 384 [] [])),(431,(Tree.step 432 432 [] []))])

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def t329 : Tree := (Tree.step 384 384 [] [])

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def t330 : Tree := (Tree.step 432 432 [] [])

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def total : Tree := .step 48 513 [3,0,3,7,5,0,0,0,11,7,0,0,5,0,7,17,5,3,11,3,0] [(53,t1),(71,t171),(107,t273),(127,t292),(191,t319),(281,t326),(383,t329),(431,t330)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem checked : validate need c43 12 [47,773] [47,773] 48 total=true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem small_seed {a : ℕ} {U : Finset ℕ} (floor : 16≤a) (pr : PrimeSet U) (eq : Balance a U)
    (m773 : 773∈U) (seed : 23∈U ∨ 31∈U ∨ 47∈U) : 23∈U ∨ 31∈U := by
  by_contra! no
  have m47 := (seed.resolve_left no.1).resolve_left no.2
  have mx := mass_eq pr eq
  have big : (65536:ℚ)≤2^a := by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) floor)
  have val : mass U=c43*((2:ℚ)^a/(2^a+1)) := by
    rw [←mul_div_assoc,eq_div_iff (by positivity)]
    exact mx
  have model : Model a U need c43 := ⟨pr,eq,by
    rw [val]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : 0≤c43)
    apply (div_le_div_iff₀ (by norm_num) (by positivity)).mpr
    nlinarith only [big],light pr eq⟩
  have state : Known U {47,773} {47,773} :=
    ⟨insert_subset_iff.mpr ⟨m47,singleton_subset_iff.mpr m773⟩,by decide,fun _ h _ => h⟩
  apply sound model 12 [47,773] [47,773] 48 total _ _ checked
  · simpa using state
  · simpa using after47 pr eq no.1 no.2

end OMA.Wald773

/- Phase restrictions for the original 773 supplier set. -/

namespace OMA.Wald773
open Finset OMA.Prefix43

theorem phase {a : ℕ} {U : Finset ℕ} (floor : 16≤a) (pr : PrimeSet U)
    (eq : Balance a U) (sieve : a%4≠2) (m773 : 773∈U) :
    (¬773∣2^a+1) ∧
    (∃r∈U, 773∣r+1 ∧ 4637≤r ∧
      (100000<r ∨ r∈({4637,13913,27827,72661,81937}:Finset ℕ))) ∧
    ((23∈U ∨ 31∈U ∨ 47∈U) → ((23∈U ∧ 31∉U) ∨ (31∈U ∧ 23∉U))) := by
  obtain ⟨r,⟨hr,dv⟩,_⟩ := parent773 pr eq sieve m773
  obtain ⟨lb,w⟩ := parent_floor pr eq hr dv
  refine ⟨no_seed773 sieve,⟨r,hr,dv,lb,w⟩,?_⟩
  intro seeds
  rcases small_seed floor pr eq m773 seeds with h|h
  · exact Or.inl ⟨h,no_23_31 pr eq h⟩
  · exact Or.inr ⟨h,fun h23 => no_23_31 pr eq h23 h⟩

end OMA.Wald773

namespace OMA.Thirteen43
open Finset

/-- All structural conclusions at the original normalized product. -/
theorem physical_data :
  ∀ (a : ℕ) (U : Finset ℕ), 16≤a →
    (∀ d∈({2,4,16,21,32,35,63,64,77,91}:Finset ℕ),a%(2*d)≠d) →
    (∀ p∈U, p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠43 ∧ p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) →
    (2^a+1)*2^19*(∏p∈U,(p+1))=2^(a+1)*(3^8*43)*(∏p∈U,p) →
    ¬43∣2^a+1 ∧ (Odd a ∨ a%16=8 ∨ 1048576∣a) ∧
    (a%16=8 → ((a/8).Prime ∨ ∃p : ℕ,p.Prime ∧ a=8*p^2 ∧ 2^(8*p+1)-1∈U ∧ (2^(8*p+1)-1).Prime)) ∧
    (773∈U → (¬773∣2^a+1) ∧
      (∃r∈U, 773∣r+1 ∧ 4637≤r ∧ (100000<r ∨ r∈({4637,13913,27827,72661,81937}:Finset ℕ))) ∧
      ((23∈U ∨ 31∈U ∨ 47∈U) → ((23∈U ∧ 31∉U) ∨ (31∈U ∧ 23∉U)))) ∧
    ∃q∈U, 43∣q+1 ∧ (q=257 ∨ q=773 ∨ q=1031 ∨ 2063≤q) ∧
      (∀r∈U,43∣r+1 → r=q) ∧ (a%16=8 → q=257) ∧ ¬43∣(q+1)/43 := by
  intro a U floor sieve pr bal
  have s1 : ({21,35,63,77,91}:Finset ℕ) ⊆ ({2,4,16,21,32,35,63,64,77,91}:Finset ℕ) := by decide
  have s2 : ({2,4,16,32,64}:Finset ℕ) ⊆ ({2,4,16,21,32,35,63,64,77,91}:Finset ℕ) := by decide
  have off := no_seed_43 pr bal floor (fun d h => sieve d (s1 h))
  have phase := exponent_phases pr bal (fun d h => sieve d (s2 h))
  have original : OMA.Prefix43.PrimeSet U := by
    intro p hp
    obtain ⟨pp,n2,n11,n43,others⟩ := pr p hp
    refine ⟨pp,?_⟩
    intro hb
    simp only [OMA.Prefix43.Banned,mem_insert,mem_singleton] at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact n2 rfl | exact n11 rfl | exact n43 rfl | exact others (by decide)
  obtain ⟨q,⟨mq,edge⟩,unique⟩ := single_supplier pr bal off
  refine ⟨off,phase,(fun idx => Thirteen43SmallSource.prime_or_square floor idx pr bal),
    (fun m => OMA.Wald773.phase floor original bal (sieve 2 (by decide)) m),
    q,mq,edge,small_suppliers pr bal mq edge,fun p m e => unique p ⟨m,e⟩,?_,?_⟩
  · intro index
    exact (unique 257 ⟨forced257 pr bal index,by decide⟩).symm
  · intro repeated
    have sq : 43*43∣q+1 := by
      simpa only [Nat.mul_div_cancel' edge] using (Nat.mul_dvd_mul_left 43 repeated)
    have bad := ((sq.trans (Finset.dvd_prod_of_mem (fun r : ℕ => r+1) mq)).mul_left ((2^a+1)*2^19))
    rw [bal] at bad
    have scaled : 2^(a+1)*(3^8*43)*(∏p∈U,p) = 43*(2^(a+1)*3^8*(∏p∈U,p)) := by ring
    rw [scaled] at bad
    have div := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<43) bad
    have prime : Nat.Prime 43 := by decide
    rcases prime.dvd_mul.mp div with powers|den
    · rcases prime.dvd_mul.mp powers with h|h
      · exact (by decide : ¬43∣2) (prime.dvd_of_dvd_pow h)
      · exact (by decide : ¬43∣3) (prime.dvd_of_dvd_pow h)
    · obtain ⟨r,mr,qr⟩ := prime.prime.exists_mem_finset_dvd den
      exact (pr r mr).2.2.2.1 ((Nat.prime_dvd_prime_iff_eq prime (pr r mr).1).mp qr).symm

end OMA.Thirteen43

/-- The structural step of the ordinary-supplier reduction. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1.H1 := OMA.Thirteen43.physical_data
