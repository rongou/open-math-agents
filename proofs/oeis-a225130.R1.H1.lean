import OMAReductions.R_oeis_a225130_R1

-- Step oeis-a225130.R1.H1: hypothesis H1 of reduction oeis-a225130.R1
-- Credit: @YevhenDiachenko0 for this wrapper. The mathematics is the merged proof file
-- proofs/oeis-a225130.lean of this repository (merged PR #120820 by @Mapika),
-- reused unchanged below except that its final theorem is renamed to OMA.reusedParent.
-- This step follows from that theorem: the parent file proves PrimeReciprocal.Transfer.H1 (its verbatim copy of this H1 under another namespace) as PrimeReciprocal.factor_6_of_growth KimberlingGrowth.growth6_unconditional.
/-! A full proof of the registered reciprocal coefficient limit for the primes congruent to 5 modulo 6. The arithmetic estimate uses finite real character sums and the ordinary Chebyshev bound. The analytic estimate certifies a finite multiplier, divides out the negative real zero and controls the inverse by absolute sums of coefficients. -/
/-!
Clark Kimberling proposed the limits in 2013. Robert Leshner already excluded
the quoted decimals for the reduced integer numerators (#55273). This file
proves the registered limit for the rational inverse coefficients.
Flajolet's Backhouse calculation and Sarvesh Kapre's inverse-nonprime and
Thue–Morse proofs (#75158, #48306) are related dominant-root calculations.
The explicit prime estimates of Bennett, Martin, O'Bryant and Rechnitzer
already imply the needed arithmetic bound. Here it is derived inside Lean.
The factorial bounds also appear in Steven Enamakel and Medulla's Erdős 238
proof (#2570). The original statements and their authors are in the registration.
-/

namespace PrimeReciprocal.Transfer
open PowerSeries Filter
noncomputable section

def H1 : Prop :=
  let P : PowerSeries ℚ := PowerSeries.mk fun n => (OMA.S_oeis_a225130.q n : ℚ)
  ∃ L : ℝ, -1.24067 < L ∧ L ≤ -1.24066 ∧ ∃ D : PowerSeries ℝ,
    (1 - X) * D = rescale L⁻¹ (PowerSeries.map (Rat.castHom ℝ) P) ∧
    Summable (fun n => ‖coeff n D‖)

end
end PrimeReciprocal.Transfer
/-! Enumerating the zero-based prime prefix -/

namespace PrimeReciprocal
theorem enumeration_prefix (p : ℕ → Prop) [DecidablePred p] (N : ℕ) :
    (List.range (Nat.count p N)).map (Nat.nth p) = (List.range N).filter (fun n => decide (p n)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ,List.range_succ (n:=n), List.filter_append]
    by_cases h : p n
    · simp [h,List.range_succ,ih,Nat.nth_count h]
    · simp [h,ih]

def primeTest (q n : ℕ) : Bool := decide (n%q=q-1) && decide n.Prime

theorem prefix_get (q N : ℕ) (seq : ℕ → ℕ) (seq_eq : seq = Nat.nth (fun n => n.Prime ∧ n%q=q-1))
    (xs : List ℕ) (data_eq : (List.range N).filter (primeTest q) = xs)
    {i : ℕ} (hi : i < xs.length) : seq i = xs[i] := by
  let p := fun n : ℕ => n.Prime ∧ n%q=q-1
  have alg : (fun n => decide (p n)) = primeTest q := by
    funext n
    simp [primeTest,p,Bool.and_comm]
  have e := enumeration_prefix p N
  rw [alg,data_eq] at e
  obtain h : i < (List.range (Nat.count p N)).length := by simpa [←e] using hi
  have v := List.getElem_of_eq e (i:=i) (by simpa using h)
  simpa [seq_eq,p] using v
end PrimeReciprocal
/-! Correctness of finite trial division -/
namespace PrimeReciprocal

def trial (n : ℕ) : Bool := decide (1<n) && (List.range 99).all
  (fun i => decide (n=i+2) || decide (n%(i+2)≠0))

theorem trial_iff {n : ℕ} (hn : n < 10000) : trial n = true ↔ n.Prime := by
  simp only [trial,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Bool.or_eq_true]
  constructor
  · rintro ⟨h,hall⟩
    by_contra hnot
    have sq := Nat.minFac_sq_le_self (by omega : 0<n) hnot
    have hmin := Nat.minFac_prime (by omega : n≠1)
    have low := hmin.two_le
    have hi : n.minFac < 101 := by nlinarith [sq_nonneg ((n.minFac : ℤ)-100)]
    have s := hall (n.minFac-2) (by omega)
    rw [show n.minFac-2+2=n.minFac by omega] at s
    rcases s with e|bad
    · exact hnot (e ▸ hmin)
    · exact bad (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro h
    refine ⟨h.one_lt,?_⟩
    intro i _
    by_contra! bad
    rcases (Nat.dvd_prime h).mp (Nat.dvd_of_mod_eq_zero bad.2) with e|e <;> omega

def sieve (q n : ℕ) : Bool := decide (n%q=q-1) && trial n
theorem filter_sieve (q N : ℕ) (hN : N ≤ 10000) :
    (List.range N).filter (primeTest q) = (List.range N).filter (sieve q) := by
  apply List.filter_congr
  intro n hn
  have h : n<10000 := (List.mem_range.mp hn).trans_le hN
  have eqb : trial n = decide n.Prime := Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using trial_iff h)
  simp only [sieve,primeTest,eqb]
end PrimeReciprocal
/-! Exact finite prime table and its match with Nat.nth -/

namespace PrimeReciprocal

namespace Mod6

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p0_150 : List ℕ := [5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p0_150_eq : (List.range' 0 150).filter (sieve 6) = p0_150 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p150_300 : List ℕ := [167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p150_300_eq : (List.range' 150 150).filter (sieve 6) = p150_300 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p0_300 := p0_150 ++ p150_300

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p0_300_eq : (List.range' 0 300).filter (sieve 6) = p0_300 := by
  have join := List.range'_append_1 (s:=0) (m:=150) (n:=150)
  change (List.range' 0 (150+150)).filter _ = _
  rw [← join,List.filter_append,p0_150_eq,p150_300_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p300_450 : List ℕ := [311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p300_450_eq : (List.range' 300 150).filter (sieve 6) = p300_450 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p450_601 : List ℕ := [461, 467, 479, 491, 503, 509, 521, 557, 563, 569, 587, 593, 599]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p450_601_eq : (List.range' 450 151).filter (sieve 6) = p450_601 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p300_601 := p300_450 ++ p450_601

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p300_601_eq : (List.range' 300 301).filter (sieve 6) = p300_601 := by
  have join := List.range'_append_1 (s:=300) (m:=150) (n:=151)
  change (List.range' 300 (150+151)).filter _ = _
  rw [← join,List.filter_append,p300_450_eq,p450_601_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p0_601 := p0_300 ++ p300_601

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p0_601_eq : (List.range' 0 601).filter (sieve 6) = p0_601 := by
  have join := List.range'_append_1 (s:=0) (m:=300) (n:=301)
  change (List.range' 0 (300+301)).filter _ = _
  rw [← join,List.filter_append,p0_300_eq,p300_601_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p601_751 : List ℕ := [617, 641, 647, 653, 659, 677, 683, 701, 719, 743]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p601_751_eq : (List.range' 601 150).filter (sieve 6) = p601_751 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p751_902 : List ℕ := [761, 773, 797, 809, 821, 827, 839, 857, 863, 881, 887]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p751_902_eq : (List.range' 751 151).filter (sieve 6) = p751_902 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p601_902 := p601_751 ++ p751_902

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p601_902_eq : (List.range' 601 301).filter (sieve 6) = p601_902 := by
  have join := List.range'_append_1 (s:=601) (m:=150) (n:=151)
  change (List.range' 601 (150+151)).filter _ = _
  rw [← join,List.filter_append,p601_751_eq,p751_902_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p902_1052 : List ℕ := [911, 929, 941, 947, 953, 971, 977, 983, 1013, 1019, 1031, 1049]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p902_1052_eq : (List.range' 902 150).filter (sieve 6) = p902_1052 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1052_1203 : List ℕ := [1061, 1091, 1097, 1103, 1109, 1151, 1163, 1181, 1187, 1193]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1052_1203_eq : (List.range' 1052 151).filter (sieve 6) = p1052_1203 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p902_1203 := p902_1052 ++ p1052_1203

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p902_1203_eq : (List.range' 902 301).filter (sieve 6) = p902_1203 := by
  have join := List.range'_append_1 (s:=902) (m:=150) (n:=151)
  change (List.range' 902 (150+151)).filter _ = _
  rw [← join,List.filter_append,p902_1052_eq,p1052_1203_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p601_1203 := p601_902 ++ p902_1203

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p601_1203_eq : (List.range' 601 602).filter (sieve 6) = p601_1203 := by
  have join := List.range'_append_1 (s:=601) (m:=301) (n:=301)
  change (List.range' 601 (301+301)).filter _ = _
  rw [← join,List.filter_append,p601_902_eq,p902_1203_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p0_1203 := p0_601 ++ p601_1203

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p0_1203_eq : (List.range' 0 1203).filter (sieve 6) = p0_1203 := by
  have join := List.range'_append_1 (s:=0) (m:=601) (n:=602)
  change (List.range' 0 (601+602)).filter _ = _
  rw [← join,List.filter_append,p0_601_eq,p601_1203_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1203_1353 : List ℕ := [1217, 1223, 1229, 1259, 1277, 1283, 1289, 1301, 1307, 1319]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1203_1353_eq : (List.range' 1203 150).filter (sieve 6) = p1203_1353 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1353_1504 : List ℕ := [1361, 1367, 1373, 1409, 1427, 1433, 1439, 1451, 1481, 1487, 1493, 1499]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1353_1504_eq : (List.range' 1353 151).filter (sieve 6) = p1353_1504 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1203_1504 := p1203_1353 ++ p1353_1504

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1203_1504_eq : (List.range' 1203 301).filter (sieve 6) = p1203_1504 := by
  have join := List.range'_append_1 (s:=1203) (m:=150) (n:=151)
  change (List.range' 1203 (150+151)).filter _ = _
  rw [← join,List.filter_append,p1203_1353_eq,p1353_1504_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1504_1654 : List ℕ := [1511, 1523, 1553, 1559, 1571, 1583, 1601, 1607, 1613, 1619, 1637]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1504_1654_eq : (List.range' 1504 150).filter (sieve 6) = p1504_1654 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1654_1805 : List ℕ := [1667, 1697, 1709, 1721, 1733, 1787]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1654_1805_eq : (List.range' 1654 151).filter (sieve 6) = p1654_1805 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1504_1805 := p1504_1654 ++ p1654_1805

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1504_1805_eq : (List.range' 1504 301).filter (sieve 6) = p1504_1805 := by
  have join := List.range'_append_1 (s:=1504) (m:=150) (n:=151)
  change (List.range' 1504 (150+151)).filter _ = _
  rw [← join,List.filter_append,p1504_1654_eq,p1654_1805_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1203_1805 := p1203_1504 ++ p1504_1805

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1203_1805_eq : (List.range' 1203 602).filter (sieve 6) = p1203_1805 := by
  have join := List.range'_append_1 (s:=1203) (m:=301) (n:=301)
  change (List.range' 1203 (301+301)).filter _ = _
  rw [← join,List.filter_append,p1203_1504_eq,p1504_1805_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1805_1955 : List ℕ := [1811, 1823, 1847, 1871, 1877, 1889, 1901, 1907, 1913, 1931, 1949]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1805_1955_eq : (List.range' 1805 150).filter (sieve 6) = p1805_1955 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1955_2106 : List ℕ := [1973, 1979, 1997, 2003, 2027, 2039, 2063, 2069, 2081, 2087, 2099]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1955_2106_eq : (List.range' 1955 151).filter (sieve 6) = p1955_2106 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1805_2106 := p1805_1955 ++ p1955_2106

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1805_2106_eq : (List.range' 1805 301).filter (sieve 6) = p1805_2106 := by
  have join := List.range'_append_1 (s:=1805) (m:=150) (n:=151)
  change (List.range' 1805 (150+151)).filter _ = _
  rw [← join,List.filter_append,p1805_1955_eq,p1955_2106_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2106_2256 : List ℕ := [2111, 2129, 2141, 2153, 2207, 2213, 2237, 2243]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2106_2256_eq : (List.range' 2106 150).filter (sieve 6) = p2106_2256 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2256_2407 : List ℕ := [2267, 2273, 2297, 2309, 2333, 2339, 2351, 2357, 2381, 2393, 2399]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2256_2407_eq : (List.range' 2256 151).filter (sieve 6) = p2256_2407 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2106_2407 := p2106_2256 ++ p2256_2407

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2106_2407_eq : (List.range' 2106 301).filter (sieve 6) = p2106_2407 := by
  have join := List.range'_append_1 (s:=2106) (m:=150) (n:=151)
  change (List.range' 2106 (150+151)).filter _ = _
  rw [← join,List.filter_append,p2106_2256_eq,p2256_2407_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1805_2407 := p1805_2106 ++ p2106_2407

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1805_2407_eq : (List.range' 1805 602).filter (sieve 6) = p1805_2407 := by
  have join := List.range'_append_1 (s:=1805) (m:=301) (n:=301)
  change (List.range' 1805 (301+301)).filter _ = _
  rw [← join,List.filter_append,p1805_2106_eq,p2106_2407_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p1203_2407 := p1203_1805 ++ p1805_2407

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p1203_2407_eq : (List.range' 1203 1204).filter (sieve 6) = p1203_2407 := by
  have join := List.range'_append_1 (s:=1203) (m:=602) (n:=602)
  change (List.range' 1203 (602+602)).filter _ = _
  rw [← join,List.filter_append,p1203_1805_eq,p1805_2407_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p0_2407 := p0_1203 ++ p1203_2407

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p0_2407_eq : (List.range' 0 2407).filter (sieve 6) = p0_2407 := by
  have join := List.range'_append_1 (s:=0) (m:=1203) (n:=1204)
  change (List.range' 0 (1203+1204)).filter _ = _
  rw [← join,List.filter_append,p0_1203_eq,p1203_2407_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2407_2557 : List ℕ := [2411, 2417, 2423, 2441, 2447, 2459, 2477, 2531, 2543, 2549]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2407_2557_eq : (List.range' 2407 150).filter (sieve 6) = p2407_2557 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2557_2708 : List ℕ := [2579, 2591, 2609, 2621, 2633, 2657, 2663, 2687, 2693, 2699]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2557_2708_eq : (List.range' 2557 151).filter (sieve 6) = p2557_2708 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2407_2708 := p2407_2557 ++ p2557_2708

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2407_2708_eq : (List.range' 2407 301).filter (sieve 6) = p2407_2708 := by
  have join := List.range'_append_1 (s:=2407) (m:=150) (n:=151)
  change (List.range' 2407 (150+151)).filter _ = _
  rw [← join,List.filter_append,p2407_2557_eq,p2557_2708_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2708_2858 : List ℕ := [2711, 2729, 2741, 2753, 2777, 2789, 2801, 2819, 2837, 2843]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2708_2858_eq : (List.range' 2708 150).filter (sieve 6) = p2708_2858 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2858_3009 : List ℕ := [2861, 2879, 2897, 2903, 2909, 2927, 2939, 2957, 2963, 2969, 2999]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2858_3009_eq : (List.range' 2858 151).filter (sieve 6) = p2858_3009 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2708_3009 := p2708_2858 ++ p2858_3009

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2708_3009_eq : (List.range' 2708 301).filter (sieve 6) = p2708_3009 := by
  have join := List.range'_append_1 (s:=2708) (m:=150) (n:=151)
  change (List.range' 2708 (150+151)).filter _ = _
  rw [← join,List.filter_append,p2708_2858_eq,p2858_3009_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2407_3009 := p2407_2708 ++ p2708_3009

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2407_3009_eq : (List.range' 2407 602).filter (sieve 6) = p2407_3009 := by
  have join := List.range'_append_1 (s:=2407) (m:=301) (n:=301)
  change (List.range' 2407 (301+301)).filter _ = _
  rw [← join,List.filter_append,p2407_2708_eq,p2708_3009_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3009_3159 : List ℕ := [3011, 3023, 3041, 3083, 3089, 3119, 3137]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3009_3159_eq : (List.range' 3009 150).filter (sieve 6) = p3009_3159 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3159_3310 : List ℕ := [3167, 3191, 3203, 3209, 3221, 3251, 3257, 3299]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3159_3310_eq : (List.range' 3159 151).filter (sieve 6) = p3159_3310 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3009_3310 := p3009_3159 ++ p3159_3310

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3009_3310_eq : (List.range' 3009 301).filter (sieve 6) = p3009_3310 := by
  have join := List.range'_append_1 (s:=3009) (m:=150) (n:=151)
  change (List.range' 3009 (150+151)).filter _ = _
  rw [← join,List.filter_append,p3009_3159_eq,p3159_3310_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3310_3460 : List ℕ := [3323, 3329, 3347, 3359, 3371, 3389, 3407, 3413, 3449]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3310_3460_eq : (List.range' 3310 150).filter (sieve 6) = p3310_3460 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3460_3611 : List ℕ := [3461, 3467, 3491, 3527, 3533, 3539, 3557, 3581, 3593]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3460_3611_eq : (List.range' 3460 151).filter (sieve 6) = p3460_3611 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3310_3611 := p3310_3460 ++ p3460_3611

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3310_3611_eq : (List.range' 3310 301).filter (sieve 6) = p3310_3611 := by
  have join := List.range'_append_1 (s:=3310) (m:=150) (n:=151)
  change (List.range' 3310 (150+151)).filter _ = _
  rw [← join,List.filter_append,p3310_3460_eq,p3460_3611_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3009_3611 := p3009_3310 ++ p3310_3611

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3009_3611_eq : (List.range' 3009 602).filter (sieve 6) = p3009_3611 := by
  have join := List.range'_append_1 (s:=3009) (m:=301) (n:=301)
  change (List.range' 3009 (301+301)).filter _ = _
  rw [← join,List.filter_append,p3009_3310_eq,p3310_3611_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2407_3611 := p2407_3009 ++ p3009_3611

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2407_3611_eq : (List.range' 2407 1204).filter (sieve 6) = p2407_3611 := by
  have join := List.range'_append_1 (s:=2407) (m:=602) (n:=602)
  change (List.range' 2407 (602+602)).filter _ = _
  rw [← join,List.filter_append,p2407_3009_eq,p3009_3611_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3611_3761 : List ℕ := [3617, 3623, 3659, 3671, 3677, 3701, 3719]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3611_3761_eq : (List.range' 3611 150).filter (sieve 6) = p3611_3761 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3761_3912 : List ℕ := [3761, 3767, 3779, 3797, 3803, 3821, 3833, 3851, 3863, 3881, 3911]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3761_3912_eq : (List.range' 3761 151).filter (sieve 6) = p3761_3912 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3611_3912 := p3611_3761 ++ p3761_3912

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3611_3912_eq : (List.range' 3611 301).filter (sieve 6) = p3611_3912 := by
  have join := List.range'_append_1 (s:=3611) (m:=150) (n:=151)
  change (List.range' 3611 (150+151)).filter _ = _
  rw [← join,List.filter_append,p3611_3761_eq,p3761_3912_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3912_4062 : List ℕ := [3917, 3923, 3929, 3947, 3989, 4001, 4007, 4013, 4019, 4049]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3912_4062_eq : (List.range' 3912 150).filter (sieve 6) = p3912_4062 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4062_4213 : List ℕ := [4073, 4079, 4091, 4127, 4133, 4139, 4157, 4211]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4062_4213_eq : (List.range' 4062 151).filter (sieve 6) = p4062_4213 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3912_4213 := p3912_4062 ++ p4062_4213

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3912_4213_eq : (List.range' 3912 301).filter (sieve 6) = p3912_4213 := by
  have join := List.range'_append_1 (s:=3912) (m:=150) (n:=151)
  change (List.range' 3912 (150+151)).filter _ = _
  rw [← join,List.filter_append,p3912_4062_eq,p4062_4213_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3611_4213 := p3611_3912 ++ p3912_4213

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3611_4213_eq : (List.range' 3611 602).filter (sieve 6) = p3611_4213 := by
  have join := List.range'_append_1 (s:=3611) (m:=301) (n:=301)
  change (List.range' 3611 (301+301)).filter _ = _
  rw [← join,List.filter_append,p3611_3912_eq,p3912_4213_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4213_4363 : List ℕ := [4217, 4229, 4241, 4253, 4259, 4271, 4283, 4289, 4337, 4349]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4213_4363_eq : (List.range' 4213 150).filter (sieve 6) = p4213_4363 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4363_4514 : List ℕ := [4373, 4391, 4397, 4409, 4421, 4451, 4457, 4463, 4481, 4493]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4363_4514_eq : (List.range' 4363 151).filter (sieve 6) = p4363_4514 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4213_4514 := p4213_4363 ++ p4363_4514

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4213_4514_eq : (List.range' 4213 301).filter (sieve 6) = p4213_4514 := by
  have join := List.range'_append_1 (s:=4213) (m:=150) (n:=151)
  change (List.range' 4213 (150+151)).filter _ = _
  rw [← join,List.filter_append,p4213_4363_eq,p4363_4514_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4514_4664 : List ℕ := [4517, 4523, 4547, 4583, 4637, 4643, 4649]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4514_4664_eq : (List.range' 4514 150).filter (sieve 6) = p4514_4664 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4664_4815 : List ℕ := [4673, 4679, 4691, 4703, 4721, 4733, 4751, 4787, 4793, 4799]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4664_4815_eq : (List.range' 4664 151).filter (sieve 6) = p4664_4815 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4514_4815 := p4514_4664 ++ p4664_4815

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4514_4815_eq : (List.range' 4514 301).filter (sieve 6) = p4514_4815 := by
  have join := List.range'_append_1 (s:=4514) (m:=150) (n:=151)
  change (List.range' 4514 (150+151)).filter _ = _
  rw [← join,List.filter_append,p4514_4664_eq,p4664_4815_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4213_4815 := p4213_4514 ++ p4514_4815

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4213_4815_eq : (List.range' 4213 602).filter (sieve 6) = p4213_4815 := by
  have join := List.range'_append_1 (s:=4213) (m:=301) (n:=301)
  change (List.range' 4213 (301+301)).filter _ = _
  rw [← join,List.filter_append,p4213_4514_eq,p4514_4815_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p3611_4815 := p3611_4213 ++ p4213_4815

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p3611_4815_eq : (List.range' 3611 1204).filter (sieve 6) = p3611_4815 := by
  have join := List.range'_append_1 (s:=3611) (m:=602) (n:=602)
  change (List.range' 3611 (602+602)).filter _ = _
  rw [← join,List.filter_append,p3611_4213_eq,p4213_4815_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p2407_4815 := p2407_3611 ++ p3611_4815

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p2407_4815_eq : (List.range' 2407 2408).filter (sieve 6) = p2407_4815 := by
  have join := List.range'_append_1 (s:=2407) (m:=1204) (n:=1204)
  change (List.range' 2407 (1204+1204)).filter _ = _
  rw [← join,List.filter_append,p2407_3611_eq,p3611_4815_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p0_4815 := p0_2407 ++ p2407_4815

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p0_4815_eq : (List.range' 0 4815).filter (sieve 6) = p0_4815 := by
  have join := List.range'_append_1 (s:=0) (m:=2407) (n:=2408)
  change (List.range' 0 (2407+2408)).filter _ = _
  rw [← join,List.filter_append,p0_2407_eq,p2407_4815_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4815_4965 : List ℕ := [4817, 4871, 4877, 4889, 4919, 4931, 4937, 4943]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4815_4965_eq : (List.range' 4815 150).filter (sieve 6) = p4815_4965 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4965_5115 : List ℕ := [4967, 4973, 5003, 5009, 5021, 5039, 5051, 5081, 5087, 5099]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4965_5115_eq : (List.range' 4965 150).filter (sieve 6) = p4965_5115 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4815_5115 := p4815_4965 ++ p4965_5115

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4815_5115_eq : (List.range' 4815 300).filter (sieve 6) = p4815_5115 := by
  have join := List.range'_append_1 (s:=4815) (m:=150) (n:=150)
  change (List.range' 4815 (150+150)).filter _ = _
  rw [← join,List.filter_append,p4815_4965_eq,p4965_5115_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p5115_5265 : List ℕ := [5147, 5153, 5171, 5189, 5231, 5237, 5261]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p5115_5265_eq : (List.range' 5115 150).filter (sieve 6) = p5115_5265 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p5265_5416 : List ℕ := [5273, 5279, 5297, 5303, 5309, 5333, 5351, 5381, 5387, 5393, 5399]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p5265_5416_eq : (List.range' 5265 151).filter (sieve 6) = p5265_5416 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p5115_5416 := p5115_5265 ++ p5265_5416

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p5115_5416_eq : (List.range' 5115 301).filter (sieve 6) = p5115_5416 := by
  have join := List.range'_append_1 (s:=5115) (m:=150) (n:=151)
  change (List.range' 5115 (150+151)).filter _ = _
  rw [← join,List.filter_append,p5115_5265_eq,p5265_5416_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4815_5416 := p4815_5115 ++ p5115_5416

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4815_5416_eq : (List.range' 4815 601).filter (sieve 6) = p4815_5416 := by
  have join := List.range'_append_1 (s:=4815) (m:=300) (n:=301)
  change (List.range' 4815 (300+301)).filter _ = _
  rw [← join,List.filter_append,p4815_5115_eq,p5115_5416_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p5416_5566 : List ℕ := [5417, 5441, 5471, 5477, 5483, 5501, 5507, 5519, 5531]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p5416_5566_eq : (List.range' 5416 150).filter (sieve 6) = p5416_5566 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p5566_5717 : List ℕ := [5573, 5591, 5639, 5651, 5657, 5669, 5693, 5711]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p5566_5717_eq : (List.range' 5566 151).filter (sieve 6) = p5566_5717 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p5416_5717 := p5416_5566 ++ p5566_5717

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p5416_5717_eq : (List.range' 5416 301).filter (sieve 6) = p5416_5717 := by
  have join := List.range'_append_1 (s:=5416) (m:=150) (n:=151)
  change (List.range' 5416 (150+151)).filter _ = _
  rw [← join,List.filter_append,p5416_5566_eq,p5566_5717_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p5717_5867 : List ℕ := [5717, 5741, 5783, 5801, 5807, 5813, 5843, 5849, 5861]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p5717_5867_eq : (List.range' 5717 150).filter (sieve 6) = p5717_5867 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p5867_6018 : List ℕ := [5867, 5879, 5897, 5903, 5927, 5939, 5981, 5987, 6011]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p5867_6018_eq : (List.range' 5867 151).filter (sieve 6) = p5867_6018 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p5717_6018 := p5717_5867 ++ p5867_6018

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p5717_6018_eq : (List.range' 5717 301).filter (sieve 6) = p5717_6018 := by
  have join := List.range'_append_1 (s:=5717) (m:=150) (n:=151)
  change (List.range' 5717 (150+151)).filter _ = _
  rw [← join,List.filter_append,p5717_5867_eq,p5867_6018_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p5416_6018 := p5416_5717 ++ p5717_6018

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p5416_6018_eq : (List.range' 5416 602).filter (sieve 6) = p5416_6018 := by
  have join := List.range'_append_1 (s:=5416) (m:=301) (n:=301)
  change (List.range' 5416 (301+301)).filter _ = _
  rw [← join,List.filter_append,p5416_5717_eq,p5717_6018_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4815_6018 := p4815_5416 ++ p5416_6018

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4815_6018_eq : (List.range' 4815 1203).filter (sieve 6) = p4815_6018 := by
  have join := List.range'_append_1 (s:=4815) (m:=601) (n:=602)
  change (List.range' 4815 (601+602)).filter _ = _
  rw [← join,List.filter_append,p4815_5416_eq,p5416_6018_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6018_6168 : List ℕ := [6029, 6047, 6053, 6089, 6101, 6113, 6131, 6143]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6018_6168_eq : (List.range' 6018 150).filter (sieve 6) = p6018_6168 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6168_6319 : List ℕ := [6173, 6197, 6203, 6221, 6257, 6263, 6269, 6287, 6299, 6311, 6317]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6168_6319_eq : (List.range' 6168 151).filter (sieve 6) = p6168_6319 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6018_6319 := p6018_6168 ++ p6168_6319

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6018_6319_eq : (List.range' 6018 301).filter (sieve 6) = p6018_6319 := by
  have join := List.range'_append_1 (s:=6018) (m:=150) (n:=151)
  change (List.range' 6018 (150+151)).filter _ = _
  rw [← join,List.filter_append,p6018_6168_eq,p6168_6319_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6319_6469 : List ℕ := [6323, 6329, 6353, 6359, 6389, 6449]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6319_6469_eq : (List.range' 6319 150).filter (sieve 6) = p6319_6469 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6469_6620 : List ℕ := [6473, 6491, 6521, 6551, 6563, 6569, 6581, 6599]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6469_6620_eq : (List.range' 6469 151).filter (sieve 6) = p6469_6620 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6319_6620 := p6319_6469 ++ p6469_6620

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6319_6620_eq : (List.range' 6319 301).filter (sieve 6) = p6319_6620 := by
  have join := List.range'_append_1 (s:=6319) (m:=150) (n:=151)
  change (List.range' 6319 (150+151)).filter _ = _
  rw [← join,List.filter_append,p6319_6469_eq,p6469_6620_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6018_6620 := p6018_6319 ++ p6319_6620

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6018_6620_eq : (List.range' 6018 602).filter (sieve 6) = p6018_6620 := by
  have join := List.range'_append_1 (s:=6018) (m:=301) (n:=301)
  change (List.range' 6018 (301+301)).filter _ = _
  rw [← join,List.filter_append,p6018_6319_eq,p6319_6620_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6620_6770 : List ℕ := [6653, 6659, 6689, 6701, 6719, 6737, 6761]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6620_6770_eq : (List.range' 6620 150).filter (sieve 6) = p6620_6770 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6770_6921 : List ℕ := [6779, 6791, 6803, 6827, 6833, 6857, 6863, 6869, 6899, 6911, 6917]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6770_6921_eq : (List.range' 6770 151).filter (sieve 6) = p6770_6921 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6620_6921 := p6620_6770 ++ p6770_6921

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6620_6921_eq : (List.range' 6620 301).filter (sieve 6) = p6620_6921 := by
  have join := List.range'_append_1 (s:=6620) (m:=150) (n:=151)
  change (List.range' 6620 (150+151)).filter _ = _
  rw [← join,List.filter_append,p6620_6770_eq,p6770_6921_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6921_7071 : List ℕ := [6947, 6959, 6971, 6977, 6983, 7001, 7013, 7019, 7043]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6921_7071_eq : (List.range' 6921 150).filter (sieve 6) = p6921_7071 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7071_7222 : List ℕ := [7079, 7103, 7109, 7121, 7127, 7151, 7187, 7193, 7211]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7071_7222_eq : (List.range' 7071 151).filter (sieve 6) = p7071_7222 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6921_7222 := p6921_7071 ++ p7071_7222

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6921_7222_eq : (List.range' 6921 301).filter (sieve 6) = p6921_7222 := by
  have join := List.range'_append_1 (s:=6921) (m:=150) (n:=151)
  change (List.range' 6921 (150+151)).filter _ = _
  rw [← join,List.filter_append,p6921_7071_eq,p7071_7222_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6620_7222 := p6620_6921 ++ p6921_7222

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6620_7222_eq : (List.range' 6620 602).filter (sieve 6) = p6620_7222 := by
  have join := List.range'_append_1 (s:=6620) (m:=301) (n:=301)
  change (List.range' 6620 (301+301)).filter _ = _
  rw [← join,List.filter_append,p6620_6921_eq,p6921_7222_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p6018_7222 := p6018_6620 ++ p6620_7222

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p6018_7222_eq : (List.range' 6018 1204).filter (sieve 6) = p6018_7222 := by
  have join := List.range'_append_1 (s:=6018) (m:=602) (n:=602)
  change (List.range' 6018 (602+602)).filter _ = _
  rw [← join,List.filter_append,p6018_6620_eq,p6620_7222_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4815_7222 := p4815_6018 ++ p6018_7222

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4815_7222_eq : (List.range' 4815 2407).filter (sieve 6) = p4815_7222 := by
  have join := List.range'_append_1 (s:=4815) (m:=1203) (n:=1204)
  change (List.range' 4815 (1203+1204)).filter _ = _
  rw [← join,List.filter_append,p4815_6018_eq,p6018_7222_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7222_7372 : List ℕ := [7229, 7247, 7253, 7283, 7307, 7331, 7349]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7222_7372_eq : (List.range' 7222 150).filter (sieve 6) = p7222_7372 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7372_7523 : List ℕ := [7433, 7451, 7457, 7481, 7487, 7499, 7517]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7372_7523_eq : (List.range' 7372 151).filter (sieve 6) = p7372_7523 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7222_7523 := p7222_7372 ++ p7372_7523

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7222_7523_eq : (List.range' 7222 301).filter (sieve 6) = p7222_7523 := by
  have join := List.range'_append_1 (s:=7222) (m:=150) (n:=151)
  change (List.range' 7222 (150+151)).filter _ = _
  rw [← join,List.filter_append,p7222_7372_eq,p7372_7523_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7523_7673 : List ℕ := [7523, 7529, 7541, 7547, 7559, 7577, 7583, 7589, 7607, 7643, 7649]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7523_7673_eq : (List.range' 7523 150).filter (sieve 6) = p7523_7673 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7673_7824 : List ℕ := [7673, 7691, 7703, 7727, 7757, 7793, 7817, 7823]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7673_7824_eq : (List.range' 7673 151).filter (sieve 6) = p7673_7824 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7523_7824 := p7523_7673 ++ p7673_7824

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7523_7824_eq : (List.range' 7523 301).filter (sieve 6) = p7523_7824 := by
  have join := List.range'_append_1 (s:=7523) (m:=150) (n:=151)
  change (List.range' 7523 (150+151)).filter _ = _
  rw [← join,List.filter_append,p7523_7673_eq,p7673_7824_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7222_7824 := p7222_7523 ++ p7523_7824

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7222_7824_eq : (List.range' 7222 602).filter (sieve 6) = p7222_7824 := by
  have join := List.range'_append_1 (s:=7222) (m:=301) (n:=301)
  change (List.range' 7222 (301+301)).filter _ = _
  rw [← join,List.filter_append,p7222_7523_eq,p7523_7824_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7824_7974 : List ℕ := [7829, 7841, 7853, 7877, 7883, 7901, 7907, 7919, 7937, 7949]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7824_7974_eq : (List.range' 7824 150).filter (sieve 6) = p7824_7974 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7974_8125 : List ℕ := [8009, 8039, 8069, 8081, 8087, 8093, 8111, 8117, 8123]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7974_8125_eq : (List.range' 7974 151).filter (sieve 6) = p7974_8125 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7824_8125 := p7824_7974 ++ p7974_8125

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7824_8125_eq : (List.range' 7824 301).filter (sieve 6) = p7824_8125 := by
  have join := List.range'_append_1 (s:=7824) (m:=150) (n:=151)
  change (List.range' 7824 (150+151)).filter _ = _
  rw [← join,List.filter_append,p7824_7974_eq,p7974_8125_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8125_8275 : List ℕ := [8147, 8171, 8219, 8231, 8237, 8243, 8273]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8125_8275_eq : (List.range' 8125 150).filter (sieve 6) = p8125_8275 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8275_8426 : List ℕ := [8291, 8297, 8363, 8369, 8387, 8423]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8275_8426_eq : (List.range' 8275 151).filter (sieve 6) = p8275_8426 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8125_8426 := p8125_8275 ++ p8275_8426

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8125_8426_eq : (List.range' 8125 301).filter (sieve 6) = p8125_8426 := by
  have join := List.range'_append_1 (s:=8125) (m:=150) (n:=151)
  change (List.range' 8125 (150+151)).filter _ = _
  rw [← join,List.filter_append,p8125_8275_eq,p8275_8426_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7824_8426 := p7824_8125 ++ p8125_8426

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7824_8426_eq : (List.range' 7824 602).filter (sieve 6) = p7824_8426 := by
  have join := List.range'_append_1 (s:=7824) (m:=301) (n:=301)
  change (List.range' 7824 (301+301)).filter _ = _
  rw [← join,List.filter_append,p7824_8125_eq,p8125_8426_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7222_8426 := p7222_7824 ++ p7824_8426

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7222_8426_eq : (List.range' 7222 1204).filter (sieve 6) = p7222_8426 := by
  have join := List.range'_append_1 (s:=7222) (m:=602) (n:=602)
  change (List.range' 7222 (602+602)).filter _ = _
  rw [← join,List.filter_append,p7222_7824_eq,p7824_8426_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8426_8576 : List ℕ := [8429, 8447, 8501, 8513, 8537, 8543, 8573]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8426_8576_eq : (List.range' 8426 150).filter (sieve 6) = p8426_8576 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8576_8727 : List ℕ := [8597, 8609, 8627, 8663, 8669, 8681, 8693, 8699]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8576_8727_eq : (List.range' 8576 151).filter (sieve 6) = p8576_8727 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8426_8727 := p8426_8576 ++ p8576_8727

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8426_8727_eq : (List.range' 8426 301).filter (sieve 6) = p8426_8727 := by
  have join := List.range'_append_1 (s:=8426) (m:=150) (n:=151)
  change (List.range' 8426 (150+151)).filter _ = _
  rw [← join,List.filter_append,p8426_8576_eq,p8576_8727_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8727_8877 : List ℕ := [8741, 8747, 8753, 8783, 8807, 8819, 8831, 8837, 8849, 8861, 8867]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8727_8877_eq : (List.range' 8727 150).filter (sieve 6) = p8727_8877 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8877_9028 : List ℕ := [8933, 8951, 8963, 8969, 8999, 9011]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8877_9028_eq : (List.range' 8877 151).filter (sieve 6) = p8877_9028 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8727_9028 := p8727_8877 ++ p8877_9028

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8727_9028_eq : (List.range' 8727 301).filter (sieve 6) = p8727_9028 := by
  have join := List.range'_append_1 (s:=8727) (m:=150) (n:=151)
  change (List.range' 8727 (150+151)).filter _ = _
  rw [← join,List.filter_append,p8727_8877_eq,p8877_9028_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8426_9028 := p8426_8727 ++ p8727_9028

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8426_9028_eq : (List.range' 8426 602).filter (sieve 6) = p8426_9028 := by
  have join := List.range'_append_1 (s:=8426) (m:=301) (n:=301)
  change (List.range' 8426 (301+301)).filter _ = _
  rw [← join,List.filter_append,p8426_8727_eq,p8727_9028_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p9028_9178 : List ℕ := [9029, 9041, 9059, 9137, 9161, 9173]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p9028_9178_eq : (List.range' 9028 150).filter (sieve 6) = p9028_9178 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p9178_9329 : List ℕ := [9203, 9209, 9221, 9227, 9239, 9257, 9281, 9293, 9311, 9323]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p9178_9329_eq : (List.range' 9178 151).filter (sieve 6) = p9178_9329 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p9028_9329 := p9028_9178 ++ p9178_9329

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p9028_9329_eq : (List.range' 9028 301).filter (sieve 6) = p9028_9329 := by
  have join := List.range'_append_1 (s:=9028) (m:=150) (n:=151)
  change (List.range' 9028 (150+151)).filter _ = _
  rw [← join,List.filter_append,p9028_9178_eq,p9178_9329_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p9329_9479 : List ℕ := [9341, 9371, 9377, 9413, 9419, 9431, 9437, 9461, 9467, 9473]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p9329_9479_eq : (List.range' 9329 150).filter (sieve 6) = p9329_9479 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p9479_9630 : List ℕ := [9479, 9491, 9497, 9521, 9533, 9539, 9551, 9587, 9623, 9629]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p9479_9630_eq : (List.range' 9479 151).filter (sieve 6) = p9479_9630 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p9329_9630 := p9329_9479 ++ p9479_9630

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p9329_9630_eq : (List.range' 9329 301).filter (sieve 6) = p9329_9630 := by
  have join := List.range'_append_1 (s:=9329) (m:=150) (n:=151)
  change (List.range' 9329 (150+151)).filter _ = _
  rw [← join,List.filter_append,p9329_9479_eq,p9479_9630_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p9028_9630 := p9028_9329 ++ p9329_9630

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p9028_9630_eq : (List.range' 9028 602).filter (sieve 6) = p9028_9630 := by
  have join := List.range'_append_1 (s:=9028) (m:=301) (n:=301)
  change (List.range' 9028 (301+301)).filter _ = _
  rw [← join,List.filter_append,p9028_9329_eq,p9329_9630_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p8426_9630 := p8426_9028 ++ p9028_9630

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p8426_9630_eq : (List.range' 8426 1204).filter (sieve 6) = p8426_9630 := by
  have join := List.range'_append_1 (s:=8426) (m:=602) (n:=602)
  change (List.range' 8426 (602+602)).filter _ = _
  rw [← join,List.filter_append,p8426_9028_eq,p9028_9630_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p7222_9630 := p7222_8426 ++ p8426_9630

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p7222_9630_eq : (List.range' 7222 2408).filter (sieve 6) = p7222_9630 := by
  have join := List.range'_append_1 (s:=7222) (m:=1204) (n:=1204)
  change (List.range' 7222 (1204+1204)).filter _ = _
  rw [← join,List.filter_append,p7222_8426_eq,p8426_9630_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p4815_9630 := p4815_7222 ++ p7222_9630

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p4815_9630_eq : (List.range' 4815 4815).filter (sieve 6) = p4815_9630 := by
  have join := List.range'_append_1 (s:=4815) (m:=2407) (n:=2408)
  change (List.range' 4815 (2407+2408)).filter _ = _
  rw [← join,List.filter_append,p4815_7222_eq,p7222_9630_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def p0_9630 := p0_4815 ++ p4815_9630

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem p0_9630_eq : (List.range' 0 9630).filter (sieve 6) = p0_9630 := by
  have join := List.range'_append_1 (s:=0) (m:=4815) (n:=4815)
  change (List.range' 0 (4815+4815)).filter _ = _
  rw [← join,List.filter_append,p0_4815_eq,p4815_9630_eq]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
def primes := p0_9630

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem length_primes : primes.length = 600 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem exact_prime (i : ℕ) (hi : i<600) :
    OMA.S_oeis_a225130.q i = primes[i]'(length_primes ▸ hi) := by
  apply prefix_get 6 9630 _ rfl
  rw [filter_sieve _ _ (by decide)]
  simpa only [primes,List.range_eq_range'] using p0_9630_eq
end Mod6
end PrimeReciprocal
/-! Integer verification of the endpoint signs -/

namespace PrimeReciprocal
namespace Certificate

def eval (x : ℚ) : List ℕ → ℚ
  | [] => 0
  | a::as => a + x*eval x as

def scaledEval (z : ℤ) (d : ℕ) : List ℕ → ℤ × ℕ
  | [] => (0,1)
  | a::as =>
    let (s,b) := scaledEval z d as
    (a*(b*d : ℕ) + z*s,b*d)

theorem scaledEval_correct (z : ℤ) (d : ℕ) (hd : 0 < d) (xs : List ℕ) :
    0 < (scaledEval z d xs).2 ∧
    ((scaledEval z d xs).1 : ℚ) = (scaledEval z d xs).2 * eval ((z:ℚ)/d) xs := by
  induction xs with
  | nil => simp [scaledEval,eval]
  | cons a as ih =>
    simp only [scaledEval,eval]
    refine ⟨Nat.mul_pos ih.1 hd,?_⟩
    push_cast
    rw [ih.2]
    field_simp

theorem sign_guard (z : ℤ) (d : ℕ) (hd : 0 < d) (xs : List ℕ) (s : ℤ)
    (margin : ((scaledEval z d xs).2 : ℤ) < 10^12*s*(scaledEval z d xs).1) :
    (1:ℚ)/10^12 < s*eval ((z:ℚ)/d) xs := by
  obtain ⟨hb,hv⟩ := scaledEval_correct z d hd xs
  have hm : ((scaledEval z d xs).2 : ℚ) < (10:ℚ)^12*s*(scaledEval z d xs).1 := by exact_mod_cast margin
  rw [hv] at hm
  have pos : 0 < ((scaledEval z d xs).2 : ℚ) := by exact_mod_cast hb
  apply (mul_lt_mul_iff_left₀ pos).mp
  linarith only [hm]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
theorem endpoint_6_0 : (1:ℚ)/10^12 < (1:ℤ)*eval ((-625000000:ℚ)/775415121) Mod6.primes := by
  apply sign_guard (-625000000) 775415121 (by decide) _ (1)
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
theorem endpoint_6_1 : (1:ℚ)/10^12 < (-1:ℤ)*eval ((-100000000000:ℚ)/124066419359) Mod6.primes := by
  apply sign_guard (-100000000000) 124066419359 (by decide) _ (-1)
  decide +kernel

end Certificate
end PrimeReciprocal
/-! Analytic bound on all coefficients beyond the prime table -/

namespace PrimeReciprocal
open Finset
theorem polynomial_tail (q : ℕ → ℕ) {R x : ℝ} (hR : 0<R) (hx : |x|≤R)
    (ratio : R*(602/601)^2 < 1)
    (bound : ∀ n, 600 ≤ n → (q n : ℝ) ≤ 10^10*((n:ℝ)+1)^2) :
    Summable (fun i : ℕ => (q (i+600) : ℝ) * x^(i+600)) ∧
    ‖∑' i : ℕ, (q (i+600) : ℝ) * x^(i+600)‖ ≤
      10^10*601^2*R^600/(1-R*(602/601)^2) := by
  let r := R*(602/601)^2
  let C := 10^10*601^2*R^600
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hs := summable_geometric_of_lt_one hr ratio
  have maj (i : ℕ) : (10:ℝ)^10*((i:ℝ)+601)^2*R^(i+600) ≤ C*r^i := by
    induction i with
    | zero => simp [C]
    | succ i ih =>
      have hl : (i:ℝ)+602 ≤ ((i:ℝ)+601)*(602/601) := by linarith [Nat.cast_nonneg (α:=ℝ) i]
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (i:ℝ)+602) hl 2
      have step := mul_le_mul_of_nonneg_right ih hr
      simp only [Nat.cast_succ,pow_succ r]
      rw [show i+1+600=i+600+1 by omega,pow_succ R]
      dsimp only [r] at step
      calc
        _ ≤ (10:ℝ)^10 * (((i:ℝ)+601)*(602/601))^2 * (R^(i+600)*R) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          convert hsq using 1 <;> ring
        _ = (10:ℝ)^10 *((i:ℝ)+601)^2*R^(i+600)*(R*(602/601)^2) := by ring
        _ ≤ _ := by simpa [mul_assoc] using step
  have hb (i : ℕ) : ‖(q (i+600):ℝ)*x^(i+600)‖ ≤ C*r^i := by
    rw [norm_mul,Real.norm_of_nonneg (Nat.cast_nonneg _),norm_pow,Real.norm_eq_abs]
    refine le_trans (mul_le_mul (bound (i+600) (by omega))
      (pow_le_pow_left₀ (abs_nonneg x) hx _) (by positivity) (by positivity)) ?_
    simpa only [Nat.cast_add,Nat.cast_ofNat,add_assoc,show (600:ℝ)+1=601 by norm_num] using maj i
  have hsn := (hs.mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _) hb
  refine ⟨hsn.of_norm,(norm_tsum_le_tsum_norm hsn).trans ?_⟩
  apply (hsn.tsum_mono (hs.mul_left C) hb).trans_eq
  rw [tsum_mul_left,tsum_geometric_of_lt_one hr ratio,div_eq_mul_inv]

end PrimeReciprocal
/-! Absolute convergence of a divided series at a zero -/

namespace PrimeReciprocal
open PowerSeries Finset

theorem summable_linear_factor (F : PowerSeries ℝ) (at_one : HasSum (fun n => coeff n F) 0)
    {A r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (bound : ∀ n, ‖coeff n F‖ ≤ A * r^n) :
    ∃ D : PowerSeries ℝ, (1-X)*D = F ∧ Summable (fun n => ‖coeff n D‖) := by
  let D : PowerSeries ℝ := mk (fun n => ∑ i ∈ range (n+1), coeff i F)
  have eq_coeff (n : ℕ) : coeff n D = ∑ i ∈ range (n+1), coeff i F := coeff_mk _ _
  refine ⟨D, ?_, ?_⟩
  · ext n
    cases n with
    | zero => simp only [sub_mul,one_mul,map_sub,coeff_zero_X_mul,sub_zero,eq_coeff,Nat.zero_add,Finset.sum_range_one]
    | succ n => simp [sub_mul,coeff_succ_X_mul,eq_coeff,Finset.sum_range_succ]
  have hs := summable_geometric_of_lt_one hr hr'
  have tail_bound (n : ℕ) :
      ‖coeff n D‖ ≤ (A / (1-r)) * r^(n+1) := by
    have split := at_one.summable.sum_add_tsum_nat_add (n+1)
    rw [at_one.tsum_eq,←eq_coeff] at split
    have neg : coeff n D = -(∑' i, coeff (i+(n+1)) F) := eq_neg_of_add_eq_zero_left split
    have s : Summable (fun i : ℕ => (A * r^(n+1)) * r^i) := hs.mul_left _
    have h (i : ℕ) : ‖coeff (i+(n+1)) F‖ ≤ (A * r^(n+1)) * r^i := by
      simpa [pow_add,mul_comm,mul_assoc,mul_left_comm] using bound (i+(n+1))
    rw [neg,norm_neg]
    calc
      _ ≤ ∑' i, ‖coeff (i+(n+1)) F‖ := norm_tsum_le_tsum_norm (s.of_nonneg_of_le (fun _ => norm_nonneg _) h)
      _ ≤ ∑' i : ℕ, (A*r^(n+1))*r^i := (s.of_nonneg_of_le (fun _ => norm_nonneg _) h).tsum_mono s h
      _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one hr hr'];ring
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) tail_bound
  simpa [pow_succ,mul_assoc,mul_left_comm,mul_comm] using hs.mul_left ((A/(1-r))*r)

end PrimeReciprocal
/-! Endpoint signs for the complete infinite series -/
namespace PrimeReciprocal
open Finset Certificate

set_option maxHeartbeats 3000000 in
private theorem eval_range (x : ℚ) (q : ℕ → ℕ) (l n : ℕ) :
    eval x ((List.range' l n).map q) = ∑ i ∈ range n, (q (l+i) : ℚ)*x^i := by
  induction n generalizing l with
  | zero => simp [eval]
  | succ n ih =>
    simp only [List.range'_succ, List.map_cons, eval]
    rw [ih, sum_range_succ',mul_sum]
    simp only [Nat.add_zero,pow_zero,mul_one]
    rw [add_comm]
    apply congrArg₂ (·+·) _ rfl
    apply sum_congr rfl
    intro i _
    rw [show l+(i+1)=l+1+i by omega,pow_succ]
    ring

set_option maxHeartbeats 3000000 in
theorem eval_prefix (x : ℚ) (q : ℕ → ℕ) (xs : List ℕ) (N : ℕ)
    (hl : xs.length=N) (h : ∀ (i : ℕ) (hi : i<N), q i=xs[i]'(hl ▸ hi)) :
    eval x xs = ∑ i ∈ range N, (q i:ℚ)*x^i := by
  have e : (List.range' 0 N).map q = xs := by
    apply List.ext_getElem
    · simp [hl]
    · intro i hi hj
      simpa using h i (hl ▸ hj)
  rw [← e,eval_range]
  simp

set_option maxHeartbeats 3000000 in
theorem full_sign (q : ℕ → ℕ) (xs : List ℕ) (hl : xs.length=600)
    (data : ∀ i (hi : i<600), q i=xs[i]'(hl ▸ hi))
    (growth : ∀ n, 600 ≤ n → (q n : ℝ) ≤ 10^10*((n:ℝ)+1)^2)
    (R : ℝ) (x : ℚ) (s : ℤ) (sg : s=1 ∨ s= -1) (hr : 0<R) (hx : |(x:ℝ)|≤R)
    (hratio : R*(602/601)^2 < 1)
    (tail_size : 10^10*601^2*R^600/(1-R*(602/601)^2) ≤ (1:ℝ)/10^12)
    (margin : (1:ℚ)/10^12 < s*eval x xs) :
    0 < (s:ℝ) * ∑' n, (q n:ℝ)*(x:ℝ)^n := by
  obtain ⟨hs,bd⟩ := polynomial_tail q hr hx hratio growth
  have sum : Summable (fun n : ℕ => (q n:ℝ)*(x:ℝ)^n) := (summable_nat_add_iff 600).1 hs
  have split := sum.sum_add_tsum_nat_add 600
  rw [eval_prefix x q xs 600 hl data] at margin
  have finite : (1:ℝ)/10^12 < (s:ℝ)*∑ i ∈ range 600,(q i:ℝ)*(x:ℝ)^i := by
    have hcast := (Rat.cast_lt (K:=ℝ)).2 margin
    push_cast at hcast
    exact hcast
  have lim := bd.trans tail_size
  rw [Real.norm_eq_abs,abs_le] at lim
  rw [←split]
  rcases sg with rfl|rfl <;> push_cast at * <;> linarith

set_option maxHeartbeats 3000000 in
private theorem six_size : 10^10*601^2*(0.81:ℝ)^600/(1-0.81*(602/601)^2) ≤ 1/10^12 := by
  have h := (Rat.cast_le (K:=ℝ)).2 (by decide +kernel :
    10^10*601^2*(81/100:ℚ)^600/(1-(81/100)*(602/601)^2) ≤ 1/10^12)
  push_cast at h
  norm_num at h ⊢
  exact h

set_option maxHeartbeats 3000000 in
theorem full_sign_6_0
    (growth : ∀ n, 600 ≤ n → (OMA.S_oeis_a225130.q n : ℝ) ≤ 10^10*((n:ℝ)+1)^2) :
    0 < ((1:ℤ):ℝ) * ∑' n, (OMA.S_oeis_a225130.q n : ℝ) * (((-625000000/775415121 : ℚ)):ℝ)^n := by
  apply full_sign _ _ Mod6.length_primes Mod6.exact_prime growth 0.81 ((-625000000:ℚ)/775415121) (1)
  all_goals first | exact six_size | exact Certificate.endpoint_6_0 | norm_num

set_option maxHeartbeats 3000000 in
theorem full_sign_6_1
    (growth : ∀ n, 600 ≤ n → (OMA.S_oeis_a225130.q n : ℝ) ≤ 10^10*((n:ℝ)+1)^2) :
    0 < ((-1:ℤ):ℝ) * ∑' n, (OMA.S_oeis_a225130.q n : ℝ) * (((-100000000000/124066419359 : ℚ)):ℝ)^n := by
  apply full_sign _ _ Mod6.length_primes Mod6.exact_prime growth 0.81 ((-100000000000:ℚ)/124066419359) (-1)
  all_goals first | exact six_size | exact Certificate.endpoint_6_1 | norm_num
end PrimeReciprocal
/-! Intermediate-value construction of a negative root -/
namespace PrimeReciprocal
open PowerSeries Set

set_option maxHeartbeats 1500000 in
theorem root_factor (q : ℕ → ℕ) (a b R : ℝ) (hab : a≤b)
    (inside : ∀ t ∈ Icc a b, |t|<R) (hR : 0<R)
    (growth : ∀ n, 600 ≤ n → (q n : ℝ) ≤ 10^10*((n:ℝ)+1)^2)
    (ratio : R*(602/601)^2<1)
    (sa : (∑' n, (q n : ℝ)*a^n) ≤ 0) (sb : 0 ≤ ∑' n, (q n : ℝ)*b^n) :
    ∃ t ∈ Icc a b, ∃ D : PowerSeries ℝ,
      (1-X)*D = rescale t (PowerSeries.map (Rat.castHom ℝ) (PowerSeries.mk fun n => (q n : ℚ))) ∧
      Summable (fun n => ‖coeff n D‖) := by
  let u (n : ℕ) := (q n:ℝ)*R^n
  have su : Summable u := (summable_nat_add_iff 600).1
    (polynomial_tail q hR (abs_le.mpr ⟨by linarith,le_rfl⟩ : |R|≤R) ratio growth).1
  have un (n : ℕ) : 0≤u n := by dsimp [u]; positivity
  let f (t : ℝ) := ∑' n, (q n:ℝ)*t^n
  have cont : ContinuousOn f (Icc a b) := by
    apply continuousOn_tsum (u:=u) (fun i => (continuous_const.mul (continuous_id.pow i)).continuousOn) su
    intro n x hx
    change ‖(q n:ℝ)*x^n‖ ≤ (q n:ℝ)*R^n
    simp only [norm_mul,norm_pow,Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) (inside x hx).le n) (Nat.cast_nonneg _)
  obtain ⟨t,ht,zero⟩ := intermediate_value_Icc hab cont (show 0∈Icc (f a) (f b) from ⟨sa,sb⟩)
  let F := rescale t (PowerSeries.map (Rat.castHom ℝ) (PowerSeries.mk fun n => (q n:ℚ)))
  have fc (n : ℕ) : coeff n F = (q n:ℝ)*t^n := by simp [F,coeff_map,mul_comm]
  have sumt : Summable (fun n : ℕ => (q n:ℝ)*t^n) := (summable_nat_add_iff 600).1 (polynomial_tail q hR (inside t ht).le ratio growth).1
  have zer : HasSum (fun n => coeff n F) 0 := by
    simpa only [fc] using (show HasSum (fun n => (q n:ℝ)*t^n) 0 from zero ▸ sumt.hasSum)
  have bd (n : ℕ) : ‖coeff n F‖ ≤ (∑' i, u i) * (|t|/R)^n := by
    rw [fc,norm_mul,Real.norm_of_nonneg (Nat.cast_nonneg _),norm_pow,Real.norm_eq_abs]
    have h : u n ≤ ∑' i, u i := su.le_tsum n (fun j _ => un j)
    calc
      _ = u n * (|t|/R)^n := by dsimp [u];rw [div_pow];field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
  exact ⟨t,ht,summable_linear_factor F zer (by positivity) ((div_lt_one hR).2 (inside t ht)) bd⟩
end PrimeReciprocal
/-! Location of the root in the registered interval -/
namespace PrimeReciprocal
open Set

theorem factor_6_of_growth (growth : ∀ n, 600 ≤ n → (OMA.S_oeis_a225130.q n : ℝ) ≤ 10^10*((n:ℝ)+1)^2) :
    PrimeReciprocal.Transfer.H1 := by
  let a : ℝ := (((-100000000000/124066419359:ℚ)):ℝ)
  let b : ℝ := (((-625000000/775415121:ℚ)):ℝ)
  have minus := full_sign_6_1 growth
  have plus := full_sign_6_0 growth
  simp only [Int.cast_neg,Int.cast_one,neg_one_mul,one_mul,Left.neg_pos_iff] at minus plus
  have inside : ∀ t ∈ Icc a b, |t| < 0.81 := by
    intro t ht
    rcases ht with ⟨l,h⟩
    norm_num [a,b] at l h
    rw [abs_lt]
    constructor <;> linarith
  obtain ⟨t,⟨l,h⟩,D,fac,sd⟩ := root_factor OMA.S_oeis_a225130.q a b 0.81 (by norm_num [a,b])
    inside (by norm_num) growth (by norm_num) minus.le plus.le
  norm_num [a,b] at l h
  have neg : t < 0 := by linarith
  refine ⟨t⁻¹,?_,?_,D,?_,sd⟩
  · rw [inv_eq_one_div,lt_div_iff_of_neg neg];linarith
  · rw [inv_eq_one_div,div_le_iff_of_neg neg];linarith
  · simpa only [inv_inv] using fac

end PrimeReciprocal
/-! Absolute summability of an approximate inverse -/

namespace PrimeReciprocal
open PowerSeries Finset

end PrimeReciprocal
/-! Summable geometric tails -/

namespace PrimeReciprocal
open PowerSeries Finset

end PrimeReciprocal
/-! Inverting the quotient by the linear factor -/

namespace PrimeReciprocal
open PowerSeries Finset

end PrimeReciprocal

namespace PrimeReciprocal

end PrimeReciprocal
/-! Kronecker substitution for polynomial identities -/

namespace PrimeReciprocal.Packed

def mass : List ℤ → ℤ
  | [] => 0
  | a::as => |a| + mass as

def plus : List ℤ → List ℤ → List ℤ
  | [],bs => bs
  | a::as,[] => a::as
  | a::as,b::bs => (a+b)::plus as bs

end PrimeReciprocal.Packed
/-! Exact weighted absolute coefficient bounds -/
namespace PrimeReciprocal.Packed

end PrimeReciprocal.Packed
/-! Explicit multiplier, residual and coefficient identities -/

namespace PrimeReciprocal.Data6

open Packed

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def h0 : List ℤ := [20000000000000000000000000000000000000000000000000000000000000000, -19186716128040294886891442753863394383167725800000000000000000000, -25789224518311351248838825941500532357031003240000000000000000000, 29971128775621975362876322434436712088238474848000000000000000000, -5994225755124395072575264486887342417647694969600000000000000000, -22801154848975120985484947102622531516470461006080000000000000000, 51584290323443378061366720725160579563095363161216000000000000000, -2393847996363407977936484319867550343983139704243200000000000000, -66433654353447310338470881187151183265526745764751360000000000000, 32445156307585106590236080543019102060168752934070272000000000000, 36703343004752203641714134334914479766354839616961945600000000000, -41656133385879018085958237130521990420312753036147589120000000000, -9884421223450777435365824745821973793130686731819442176000000000, 102094712711014844772467898749004999597019765654493680435200000000, -67823764917600086016571550556369684415951895616588694487040000000, -175551714300081818953247914744582716075447968358731469422592000000, 241859490449832126505879640282995341958771864994393575548518400000, 67137915976659918362083638165746385105832863246864340557496320000, -413672671840122776663692899853358674678653852130879981644939264000, 415934056325704463158487877610290758903898347342209919515675852800, 201126269263667104861987298829756048333168882896952571363527229440, -897059446154374215603321383561705465279690865054779261306837925888, 494523696353405141500507302810096542780746453302869482464354081177, 658319191154861018735864750983157785278657566598190218587299884565, -1062018888766203415414797919539980434279702612742400798413647717072, 235204372298440762825729364098113432292568085889926361649197811445, 1135078925767227565018180818580893187925113178858149313733180640105, -1169279274074434139754608717465171965642994832903213434502854939698, -913715715210194577923819584976068665343363919552611974404991895487, 1929682240890023801240390653348504160264173246599723432469778204934, 417479472086154826442342038574066483401710317334860486706853760018, -3232111363830955065297558029258054086724099995858255407166737468639]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def h32 : List ℤ := [2296474372293688107956251121820014429904608663487903423004694556979, 3372568979193046821675649838977997033992084248479956309092703501443, -7817240165967476547333973371621606863729716805868456591472327485847, 2107204069461029452226644726482982818206281504012096607648266227255, 10137495858915391741398076599992427116540021346746890750273142686500, -12748057960002087483053705068932779585547208822925987095298293788796, -1134616521655864365434135718404240515485453551660474701692290093221, 18524254209900145164415282098344750894470507075836202249499396101587, -16858192385880099244439371001279165174447948660352304372196577726427, -9406897941360781524072299788908997045986362385130835168992229326386, 28556030697457810484119882889829413107810856316390759804741047952423, -9129627271047705398219372864805226538540947481213196187285288588685, -27256846195909377998216571618891029212374336077918291085122335269471, 28961095725147920328946348742874066585061439796211283800264676861504, 18629998855948303828628133399760891646456429945563807600684309051372, -57938930801522167755242158851442124152034416089181156534514697337636, 10909490178716136100683413069270091905946984812269135316271960359979, 90370246571987569171692032204915714574931945613278691905220706720635, -96697265304101940195103582190378412246737691287654482712529862854719, -54697938758371033739476449227147248787859186486262934513461585763869, 207502824806196660753036960058490080091601924750266133365978210057598, -128897362827586268979279032542149599494896118726398620184862944394130, -183648547365244132764408926717937515015007309434618576959559100495917, 368145878270861234424741558463797640726033458265726329399690567616044, -91292080041008169778942545930537183552052037430097721075925599397892, -403502212937001836779883877006598095416732213886793068125307873680893, 471560813146848038773771602978756008896040860746097410848491399481458, 108836271202862101281029116224397154204739437622989272118015473437259, -680641861225033124179815093202357437801120426375977389312134030178671, 356203061561830970163918557120879408323102472934557237308083383968350, 658434428824213241737214333514791545821546362233930096019391700007559, -915278129025262179576007302337122500667545302472058236721023020080271]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def h64 : List ℤ := [-356253018456947020289662587141325910256551496008430998024362495574090, 1693440646325081191368817640288616550387472129177651566082883761539406, -828716178859638306815028490649260947448464655336250863906710719604062, -2045208612385286507684926455897602342206570419867569532985644790690450, 3279227645609172932215741048638033851627864952824789231477264343277068, 106379313495557854945695062890602256452687326738058346144866022446444, -5137785450876118380099010659196793757481026948073731553793336470007464, 4827728072235095588749610067055935180027026087744952766045548042378776, 2703126923436015797816378250193913455778783687487012267049932028192023, -9301648995526772084342123999392175943327642185233729561809434024448899, 4880713885250007185596191575201660740154797063038684901152284175608104, 8040149449799697544954151761809994547066111583859016177177356797630960, -13002834196490067134766111375802362766818001525033035167434697988110654, -89450103548004429687433543693085701843772794288136514026673516972260, 16800840885716032564075739642225079099901234049243418563490240718107070, -11866917033500068129446977373666706934494724313845712902090663756417680, -15067869913741587780546133670397302608369170270964218142507629284192330, 28327629613463322003357876797473784360671906519511816518407286550162866, 1788073221248086839533510306968839181723681710717461116283469073933224, -46429693152453995566024148055592757783760805891838078943012430034060985, 37462000744337003606164367760259296085996986182919340715145489682448319, 39403217063574990524943145504180252689876071453747743623966157044310841, -95646495242719612145523740852612813444747599405831424342105239445732990, 31486450236858528286304816112435992403729583492279879620938486859328129, 112200265096567825895267782585497298158459565895677050480102790773831168, -151769061188814493476686001845195554296311480933355713263343715982404053, -16742057140426818324423820575305882391272353898089138971811237935645575, 222503238456906205712876207734959380022515400244683435821952416149637092, -172199461143117022636577344589452154798176981373348471503821970094134781, -148379408567073901717317757154923046381989018868258964848306392680782891, 344834097974648748460200289213372446570966249335598261337041197302074034, -67844908213821327066957786791374233186503159859729738829322577949476973]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def h96 : List ℤ := [-415642057589145889551655978360211150358120057893329160664245553817209466, 396852434335232386913205873089315198880775340621350541608426135288277847, 311640314236440924978856693330198316849822436624673127334884623567167375, -841297571416032407853445341367600950310927927391875375545214777513706819, 205323246446827061973988233556765236037871850990800237991727548062414512, 1143641944122018353903423743443931063098718824864368701833596891060759221, -1349430024481888767185816407078434494100487901086184319949111821285116269, -521990532152092754907702776535271132358886690727504634056647698999997798, 2532578976873564954730547650579867233342005775246125985560152350010929829, -1604825536469396075525643837840537040740746467682413464171021913177253583, -2163068356389545121994816363844985105444441711735230308952130294050594984, 4254656091153348307594205256986075889992437328228830383111667591506705479, -832600545965575950852573983598467387082086319076273001255672900546899533, -5045690630447378877641607999292349573836926570137838109529350576797214394, 5357147992264383976926368766810015446771538380164324149054565056893001470, 2383451138490096394030957359857657731825139670295084980979112234551702676, -9038641525099045669468042439016175492872151779612356899480395839705617948, 3620384492481770370234948106609434778766376366097543018635156301509771978, 9961472430531556840836074788598578165422566320285659260863885122143220270, -12836966344656457710440451449200264324561320146631819790633572309664445544, -4808880898315644876144945836361345470925527118764196587973537924909325894, 23547022951542846187883792851448618047198339556279554689990024996779106529, -12714086355868590345060953132482022906225356420678995446184192385216501389, -25041456319280362027646467341948944253693295605064945521704906783862056020, 42178394438572294826513417918974062236759414433048353165355198680604146974, -1158623564965699965555329074373608627751904501510992424847105247980409859, -61256019386316343697320580354509797391437307621763268723924143100564466309, 58025975539210255967674815589882556215050999337482354210448094018812471256, 34177039014283587639410480840846307894415532588972888680568335830341356742, -111194984323910685393600783131056502618099773390900758454433207519861500189, 49804042842780342634550075125636025223429764670962921014819350569922970311, 108716021665192272789615976746086794168124953236798019545133626931206891304]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def h128 : List ℤ := [-156221769649898469130535065402636626600662986977467413118562611649029501889, -23526140207372617665566974206768964882239066126178597576042448244423658155, 233455906765859582906449949314993564306598180826672374025429860162943413536, -146815605255930828644210089102492386356548744277973141072248387712578554148, -223107157610072840094682231924591292339201903527169972054002373209883912783, 394911912934069621338554077297036620481403099150332426460375913964455339974, 11572656060731790779147493960653751995313800716398182536863707362166262945, -611170315102837208695727408380939780630701531319743655092556867984745497805, 518137807562829485486678925229421533839377939127021015830901398396329030778, 461192052924638225969987715744270974159087007792322112993589385318555470837, -1193807021314199992309529032145029341974969314479324353212921468173285836709, 409214234933570681836021079381580867329531827949384177257394639748208230214, 1356903812155665782834460240657541067297173024424696619580222086478525256701, -1803435284519760615092694174655138941856327157444031124990195871313444794113, -304378255861221452540969818494845851439403681347091919316939441915077073313, 2757176735328864788768578933533408773154966613844800294556292272801552731661, -1914717255962690118005012567443198764145687271339078109559993388221258080050, -2188416652429500659499426538026827209614862938444938968379956362932294197342, 4388418258904815259758643321337188027752451202732114092196760976511718109517, -436534745220676899972719153825992123555323881285112601783564494205545989520, -5852889974683829286195957989809469498690205256033874400844890408854311013753, 5255921231463822776499305995291368580254594862210078207257823958386798987267, 4374616266133420622234637451247315164765251714061245242619670636594705684463, -11455124816228853728604554795264322089848841965811545062381557766294942348063, 3128006984362516166244740625482034266318728413465343658855647128345893970058, 14561715762572227233462115873854983531132153947688624710942100060565075251914, -17603642110864056549107580655483518097447138692983443053072368612221940871594, -5877776377699213913401079651921034480771652242719456414334295902199919440056, 31164632690655434342051486131583594477709684410904245669580109883689852358161, -19515204103776791914771367388466208349855006849973329820457258455662465948111, -27079460237368593977817311461252441807373441748408490382523043197429717274824, 51319258040461491379465658036968801154200105467689347557852746226908354685304]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def h160 : List ℤ := [-6669778959297068241981209122127367899896714220271704556138314050467912818968, -65291940286662917219521824655546139441019526254848311510967329784114982723230, 63367997705689319729626646642125561988114443423076500958172315020678850983028, 38750071384526717454716973628394745270766375587035395003219425840542089948522, -119555533647897796279360820524679883915408866083479003624211925044359487038755, 40541892878790468646498239607412164864380472043360089403145421353716149686687, 139530425767004180616051659607068981901191480327332198546697057544991634861994, -172551170231710668358341875976139623980939057056051764190974593547112284283244, -63758886574186645070479721179350219263961860249622769088658742832868673207724, 311539666785647590509261194931920054192159928468804473278639294456799270163383, -173818856482758434237794609725053161349029845543534038036952622660859829729421, -311990199530811249282333636974733634011803346443376608170641589657913518249258, 534425347572923619792116009637565040591969151576403915778562104386164342463307, -19558872092427710552502712929274279313913327911036317860012061974594631686675, -756637292845903552468095936849392798642522223649496085150488640617091352579707, 698049128151436870147651193439316057106102639929564631111878139819648178426951, 458901686801195655681101214564529416241569266790958977945986409642062410589915, -1374247044167893840736078291139248423927689164740778912495367519501737876927007, 527212604351627140746363717833909830164590707866511610494116507939212451745913, 1469712751181499026070550188692386882971150399391088871275798373047304465272965, -1940889314200774152271918616566366413386335910797856095896480952998438529264813, -486733133675180634164868869253595601212397574067041148793624437860077623268737, 3146151072738347392033173883763736503879332226117664977093602193924395992154867, -1848069664625946002868403610499240983136514629545724634755802140714291899735721, -3069354298566235862772947064219124710629870649609763970746710527632243107075613, 5269693229810491564425579445866319159846761822516052691943879446556068201483814, 93097669924069631052151929751925120060351528271646383929861510985928778572134, -7908847971144228627909593828037142432095452887361531493950974456540937276399731, 6760277413327687826032887831392466375010880512289234477104671437502033740376570, 5707815569461191034479512205139533589107848182764661061681002024356311517912113, -14935651619246619665972962106109605598147716891665160876415661232536364417935704, 4943584468788479475721351712614686762812299759556231205065451947378358796777814]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def h192 : List ℤ := [17056978175430328507505576173918801556263285368997010955289847957957514913842498, -21892532051269706374072055740500813255037858231312485712210164698112088205454497, -5159909168401185962024144600053161422521068059821904585972132699399068395586794, 35051432103057064625236855540884908325586743557023601314881941074666909423016742, -22138786552892587081672249243304623520139684505382336546984765769138023797539564, -30797259638827010072278262809711263274660878290240002518022487405532618525450610, 56406323347350463868826033550778144277174670024356496067701561372375876896953091, -2221304525771075592763816002441280240222909773028104632583296273108745553896361, -79200981236294409395486036460860166446861193379268759776192129366624697899930603, 68417618832061867383197169183243169628955258618069855780362476831684504444316311, 59001213480971294029048069708239817125942828912290835690341357147558500652882834, -150676281789043786823134894413292221989727083428230933679284365812131607910769530, 41989624806815879373415067752223300624100943555967891348080006692883085017661435, 185878177324399886024727289801867797377703620168355922894757037703152791553782688, -224260727478108839372416194054685847431887717568439207892716184652107419578140853, -74240941207627561355588976907631325420563209528499642608307023944592495629113765, 389847252957702874679332923564114706216328244158172515018667547943398166143503048, -234627309537647731011105110992372804027371278912999493778883433282238647926404090, -351173823011422507886590846782214547574415911249556690966566339286735897805818278, 633863803374542123830634500624745035910792738507748116187701737017854404181033202, -44582280609100678873244817925369634961695138730510073946622413640981629463436100, -853299420263289024812153397649027163300742127503802097544735841802525594250834859, 772059629306750150393503029265774865012587015237442582666344724840302507462211074, 569480191284315947075520605445634290422493054618212114755533673309709777027863385, -1567020212427602128993384583498209656732461772901943731799232568482270024002166861, 471429921306326802663241853825462242050571729605423252982053415763543138802228906, 1879333726165184278259890652526979734397663577280839344592629660352194980141605551, -2257781226864831590787365542326299286999333799238386611428214640772234642555944621, -848514515699306231860433132315754103065572633193810305115867777630273835853746828, 4044374556950208790534065576737544482625712184716265758004461695802975551691938355, -2245452300434813701233521913551038427091354046520221549570749087105543617083328651, -3969055894495567088999732274333192475281086816453179354004228256040533520058378230]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def h224 : List ℤ := [6736460556715900393331342777373345175046246689898847808257201671153113843140606924, -142447039239144164423518784192654615144361454908824915974580375581937277449892371, -9553882896894425815941169230041965832919091248955134181790047921949596365697915080, 8476429241753520909575611643277606478076179058695866380788896326669828038323999786, 6275838272207579037009729973185481422649869940715515601886243810161647175051902245, -17319828859100049570483191104162109958479788251187318510757306686352591534801352678, 5733552506518202531560467907199995829302393733303561176955133434634775400890361195, 19679689364834073889559435397021797304354011438828461449200999894103404377568240131, -24453058746878744448298000723439990568346943149228403367444048880934045154691113826, -7838246292130424550354690638315435393792347448566822639485111695545008705281190393, 41587820512431479551649573624309194817508231482745406306280121512169751076126877027, -23231464530913797201774909778179902583480433375822388792966063272264184777741284083, -41044432586307731913735116079648670732827291484828367615529857387000801124644346325, 68631227110339972574410163626929129313216654136800386304873249853430782478460999670, 1548467183772030512944861463781533307223923437476124394953204225387288066350790708, -101801265292585039411411949380589110412968789535207553810214611033292030676672394424, 85879539808030256746999207180563131487529728581117691653232756312696790205474725783, 73399036476729361349337246220573206625348309421272002711804959470534866268585714655, -188020637339420142020976250685940934760407725456193447312922980756737309955507914851, 57599528826037697041747055153829763874774638695054297021194520001802441889988606597, 219059767896789282842630002814613415611887768196941334051149992643005986961347391522, -269851450385374436763368989422351326636027786779475824953756758066588694494794106489, -81004706348329667180963063508864520037116208433083678502231885320110460659129308965, 450523919256495848286168630050071113049165038531275704628199917535551636420016463450, -262733161157255728171727107073477217175404121435632350110114946001805347182718640163, -421283515442461781207208675842659994551814893617540722013802538536057398297677920485, 725155693074563333113379094733351065280970380922487073747539544741024068352675749855, 1913674831333384145924574608711578437643147691682238100835228244869081400060329209, -1048562622602194085942257235312943505930473930693294296872439784303800234134272762769, 877046261042492688023792212972023274918880054061986063550146374441519507509797830543, 786084316419130704904923049910936097476684660564030746656776356084823481714077337444, -1949820437568962286770536906859300501023406153936836014882368459291224387623917564456]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def h256 : List ℤ := [525504029955151309243425502060616664506485421650006174576403592675058652085219860048, 2387227943125960184448003149778453872758347935576032183338042778655174952567823491096, -2828863484975790382313115860336056328426863108241360265776963514889371945070497320030, -1000721137983638074875097472763539055170121538752619488467033257010069690521648922993, 4934579096593791359171373164266536304960326712560812031954656269680630862379153352450, -2817905941669699897959416284839618348302644936609377169112246074454324037960623991016, -4622501016389695504764142619746185140122225639714628650294840243835737052008848609767, 7941633513578893193532339686080488270277323018571929722444862790186659087064550858152, -149870259182903979534390676286682594256939676314705484795779689200709839594744333932, -11158072990948430110172420742981290107488961395330970817126607054460122287616370438616, 9547329037207733129520660736543036361367002399928709601636579981845962804006214802335, 7979143775703018286529644080760350587308777568097679616029241749476078893700145270753, -20364378328673886805029291134047621874531499072910545550644337231337126315457706627414, 5529957584613975798011493310061877468511231916440518921816167226455634938169553950985, 24849656369246017437766294309646342034065661018327723140646119505663999489896518087980, -29049791157551466143521437710668550331871140206797223950438397829619970512106693176343, -11452146001189973332598320867794694294104417099311105148618234682402965130562896616014, 52098726199844547623651085943072522305259995470235339194405978364978310386568265463684, -28155344309776671980157450499118358403321424083469861918270175535952147915814617153194, -51259519204921897051973725218383922642010722002036162439459034000724187879514920042039, 84926357329614343250072943636467975794420518308179381805736166135415643667468464105198, 541863904707533829944975650573555697551234150245478263126409644509396914171105331951, -122198444513328976742600038715934383145443988884196101154853105643976120584119171261126, 103803650554617294140221143871016707602390607951280020517873170959267622181357058854606, 85784629032372252093828732722800854949119886249020064502595159951259234935253527400198, -220390066977033693050575931395789842419512365519373523396066010585346430142408410987793, 63482126766436326515039221570830857269617541916190692807190620364149250958590074384795, 261096846859749605104458389510278805174007381293496958521993401504687253865394072676484, -309417536999933755536894474568033228548177468008968011402920340006540193171156197472742, -115817062289728565315777038450500221942720884450639669490009141440086649719959105584890, 543103767447928804569855145975746327703470997707767344837480662107936284010922864364080, -289733000595345421126180677772849930508707254950722998103897251865612775669686550433463]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def h288 : List ℤ := [-542571827249984936368396543278615760232240514781296658082993883931671911461886750862070, 882271879971213036256099855114431305014337616319750504431525062470259247562255710316815, 34371843229750300427935563491692880708207526465337441729823790366624018635534400596314, -1310056053171780731853142068618641900949462034715178341845183349620616740806849709526511, 1076972452462992600678214826395987063805149104565089645531588392109787813822270336562501, 964835603997750690236250669318383299798163223841866202215969814103584711197411294483568, -2380041216091701756673922137887315406493786687274148249818266420671358061861992980221819, 657962291266722863985973419428441399506539005692495769607115562694349746405370052250065, 2842456103989049990185193229870243132643856159406650371682893533485253507436787157550645, -3359094458900482386149457970224265141520835210453666675255717342535020740625960387625740, -1207685130073016756080452833463681018868477352531691988495550074030396388979086618012947, 5810946350383880853593386280345556907268998229799122732314340394373116125684633841257046, -3162562143925222858371575437647132357782826180853502051793102838653609746481757884151055, -5664400551317641389293357633735327030611167592699822766270337796345678160426626487584878, 9295771474819456057983679068920326839859762565270832457494630423066312620662913642365988, 345187585838209943341379076093953905364816236561484949500465208138394387856751568772110, -13720665431448211774293182601891476583927395639114586403228967840548477805549102266765776, 11112424557428599308480453736442219782035482341025780078082300449782828936854921586998806, 10450401457123169677047770369115159114284692581214362408408168262761309510517128188967598, -25036746467301880174451665444034889526627111771863364448500193636283394144581764776227268, 6291127142037681851380803847521026862048168343117753031822323151946785147610255114333336, 30827845945235070715653806323215901990658849034506624179906798867978183923007499337595303, -35557459292432818886886758731330645012119641449701704234486437542820077263358207576096145, -13860141883655539440032972974794217514347465215914900635791602944489442694209145659684900, 62925667872755136272622024719692605975028764813403054774521863355994309381632457634646849, -33902787701920321643344537530860123839759851813195748272517277257390757597603731809416425, -61114443577056727794856528116199467005007173003744716805696054212523257689204463847640888, 100258912764525583351893352103312768761923455322320213963039201807070442601309657845273775, 2585049259775214823370035233057206908408405359810522228834564414185473658508838405587970, -145561076626379171063084965648927955737911862498907905550941028521487164200879536013812753, 118773764674708719058894187514854455097689751516747908009635009105038145752576040965265150, 109136962789580205751667093337256310821623922745036534026414329202847937859808317799302913]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def h320 : List ℤ := [-262926448669980452159543811655296704190050222626046048850806398997276789590426614868001981, 64395393232172839754727927648468472850167575638368179178227238386901332015252878481546939, 325721067044652855018687813861344126793103006638931752217887147228661796606187480629336274, -369986588496853240409884333353468776095840267650503527396751667206184964552424425967635958, -156365724301444787594800022185116245230489851017322246028182980663377260354638091945477553, 669277068550198254818119920974425939926629449114999241621335201572991730731635871895239823, -347189457314569506098829769810886060821182152919018514436096294985539134479917725630715234, -668129970114411394035654883167561696425746915086666350195301618626899912174205462621057973, 1072373437017508623443003378694617741385856512779418834851129433138981077550271702209775686, 42244723991313958035818616833873312510291437750624261658340796046891643277044530596747537, -1573505885631953191805271796678979643435272562355109754977043080554852378192223844467005248, 1278810411491415766401600086260058981693582804201519626919646623580345584882938305225574631, 1165706119589387003659595890024958545684177427375448179958481238255014099173531843809082531, -2815507513571932996177050121240304374389080174035582347240565923877022424628684372763475186, 707847951561117238458192421056552383251934736124248235513743637055870699904058055802921420, 3439762449585778945555006363047538116288262774244841127121167304502642772549313332276709630, -3915398613407892796614566904802984556841262319508660401490133775263238213613053606231950118, -1649229647400273589336368460191596564860493856172845215799249885311637452630707335037209878, 7040828250671329038588279769734835446565162116806763494196938746324782681419000507812152988, -3581026511265792284192653090537201111007722910345834150744720807007453926624717970540633138, -7140843905228816565938451694697803199769284186997733373707500733295582107784646992910887824, 11263332409130096078668655388826760546436487063102999806048984793810678270874404861407219229, 710018121235832587230895171559031133574978412914282933930660831255328080939607623333283563, -16878832042805543013715852217262104788565993929613152539727584149073712493996651401582306614, 13421409562427094331879080736651759069866760703264266735437603736211585086611877937866243066, 12818662074487872458304983494547434374516988082010511267820397151600041012376124997117439365, -30244416692939328119622494793552893298159280164418410062188285578469080452234890481278115161, 7408702276712216398242141166575545505006820526328926352122244673560454141377303728118063706, 37034071060489482908059581034007176841010182967787987593785042629515845890676377660862782142, -42046379663009138713352462413141406967597980249212931363716942558368485892785649867421965732, -17422520351617994310468287105589080097653696410001921976517883038115253021940707987166018486]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
def h : List ℤ := h0 ++ h32 ++ h64 ++ h96 ++ h128 ++ h160 ++ h192 ++ h224 ++ h256 ++ h288 ++ h320

end PrimeReciprocal.Data6

namespace PrimeReciprocal
namespace Absolute
open PowerSeries Finset
abbrev PS := PowerSeries ℝ
noncomputable def mass (F : PS) := ∑' n, ‖coeff n F‖

end Absolute
end PrimeReciprocal
/-! The omitted prime tail at the fixed radius -/
namespace PrimeReciprocal
open PowerSeries Absolute Finset
noncomputable section

end
end PrimeReciprocal
namespace PrimeReciprocal
open PowerSeries Absolute
noncomputable section

end
end PrimeReciprocal
/-! Transfer from the fixed radius to the negative reciprocal root -/
namespace PrimeReciprocal
open PowerSeries Absolute
noncomputable section

end
end PrimeReciprocal

namespace PrimeReciprocal
open PowerSeries Absolute
noncomputable section

end
end PrimeReciprocal

namespace KimberlingGrowth
open Finset

def primes (m x : ℕ) := (range (x+1)).filter (fun p => Nat.Prime p ∧ p % m = m-1)

end KimberlingGrowth

namespace KimberlingGrowth
open Finset
open scoped ArithmeticFunction

def char (m d : ℕ) : ℝ :=
  let c := if m = 6 then 3 else 4
  if d%c = 1 then 1 else if d%c = c-1 then -1 else 0

noncomputable def H (m t : ℕ) : ℝ := ∑ j ∈ Ioc 0 t, char m j / j
noncomputable def S (m t : ℕ) : ℝ := ∑ j ∈ Ioc 0 t, char m j * (Real.log j / j)
noncomputable def D (m t : ℕ) : ℝ := ∑ j ∈ Ioc 0 t, char m j * (Λ j / j)
noncomputable def A (t : ℕ) : ℝ := ∑ j ∈ Ioc 0 t, Λ j / j

end KimberlingGrowth

namespace KimberlingGrowth
open Finset

private def state (m i : ℕ) : ℝ :=
  if m=6 then (if i%3=1 then 1 else 0)
  else if i%4=1 ∨ i%4=2 then 1 else 0

private theorem state_range (m i : ℕ) : state m i=0 ∨ state m i=1 := by
  unfold state
  split_ifs <;> simp

private theorem transit (m i : ℕ) : char m (i+1) = state m (i+1) - state m i := by
  by_cases h : m=6
  · simp only [char,state,if_pos h]
    split_ifs <;> norm_num <;> omega
  · simp only [char,state,if_neg h]
    split_ifs <;> norm_num <;> omega

theorem char_mul (m a b : ℕ) : char m (a*b) = char m a * char m b := by
  by_cases h : m=6
  · simp only [char, if_pos h, Nat.mul_mod a b 3]
    have := Nat.mod_lt a (by decide : 0<3)
    have := Nat.mod_lt b (by decide : 0<3)
    interval_cases a%3 <;> interval_cases b%3 <;> norm_num
  · simp only [char, if_neg h, Nat.mul_mod a b 4]
    have := Nat.mod_lt a (by decide : 0<4)
    have := Nat.mod_lt b (by decide : 0<4)
    interval_cases a%4 <;> interval_cases b%4 <;> norm_num

theorem char_abs (m j : ℕ) : |char m j| ≤ 1 := by
  by_cases h : m=6 <;> simp only [char,h,if_false,if_true] <;> split_ifs <;> norm_num

private theorem weight_bounds (m s t : ℕ) (w : ℕ → ℝ)
    (hw : ∀ j, s < j → 0 ≤ w j) (down : ∀ j, s < j → w (j+1) ≤ w j) :
    -state m s * w (s+1) ≤ ∑ j ∈ Ioc s t, char m j*w j ∧
    ∑ j ∈ Ioc s t, char m j*w j ≤ (1-state m s)*w (s+1) := by
  by_cases hst : s < t
  · rw [← insert_Ioc_add_one_left_eq_Ioc hst, sum_insert (by simp),transit]
    obtain ⟨L,U⟩ := weight_bounds m (s+1) t w (fun j h => hw j (by omega))
      (fun j h => down j (by omega))
    have hw' := down (s+1) (by omega)
    rcases state_range m (s+1) with z|o
    · rw [z] at L U ⊢
      constructor <;> nlinarith
    · rw [o] at L U ⊢
      constructor <;> nlinarith
  · rw [Ioc_eq_empty_of_le (by omega),sum_empty]
    rcases state_range m s with eqs|eqs <;> rw [eqs] <;> have := hw (s+1) (by omega) <;> constructor <;> linarith
termination_by t-s

private theorem difference_sum (f : ℕ → ℝ) {s t : ℕ} (h : s≤t) :
    (∑ j ∈ Ioc 0 t, f j) - ∑ j ∈ Ioc 0 s, f j = ∑ j ∈ Ioc s t, f j := by
  rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le s) h,sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
  ring

theorem H_error (m : ℕ) {s t : ℕ} (hst : s ≤ t) :
    |H m t - H m s| ≤ 1/((s:ℝ)+1) := by
  let w : ℕ → ℝ := fun j => 1/j
  have ⟨lo,hi⟩ := weight_bounds m s t w (fun j _ => by dsimp [w]; positivity)
    (fun j hj => by dsimp [w]; apply one_div_le_one_div_of_le (by exact_mod_cast (show 0<j by omega)); exact_mod_cast Nat.le_succ j)
  have interval : H m t - H m s = ∑ j ∈ Ioc s t, char m j*w j := by
    rw [H,H,difference_sum _ hst]
    simp only [w,div_eq_mul_inv, one_mul]
  rw [interval,abs_le]
  have : (0:ℝ) ≤ 1/((s:ℝ)+1) := by positivity
  rcases state_range m s with eqs|eqs <;> rw [eqs] at lo hi <;> dsimp [w] at lo hi ⊢ <;> push_cast at lo hi <;> constructor <;> linarith

theorem H_lower (m t : ℕ) (ht : 3≤t) : 1/2 ≤ H m t := by
  let w : ℕ → ℝ := fun j => 1/j
  have ⟨lo,_⟩ := weight_bounds m 3 t w (fun j _ => by dsimp [w]; positivity)
    (fun j hj => by dsimp [w]; apply one_div_le_one_div_of_le (by exact_mod_cast (show 0<j by omega)); exact_mod_cast Nat.le_succ j)
  have first : (1/2:ℝ) ≤ H m 3 := by
    rw [H,show Ioc 0 3 = ({1,2,3} : Finset ℕ) by decide]
    by_cases h : m=6 <;> norm_num [char,h]
  have z : state m 3=0 := by simp [state]
  rw [z,neg_zero, zero_mul] at lo
  have eq := difference_sum (fun j => char m j / j) ht
  change H m t - H m 3 = _ at eq
  simp only [w,one_div,←div_eq_mul_inv] at lo
  linarith

theorem S_abs (m t : ℕ) (ht : 2≤t) : |S m t| ≤ 1 := by
  let w : ℕ → ℝ := fun j => Real.log j / j
  have hlog : Real.log (3:ℝ) ≤ 3/2 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ) ≤2^2)
    rw [Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_lt_d9]
  have bounds := weight_bounds m 2 t w (fun j hj => div_nonneg
    (Real.log_nonneg (by exact_mod_cast (by omega : 1≤j))) (Nat.cast_nonneg _))
    (fun j hj => by
      apply Real.log_div_self_antitoneOn
      · exact Real.exp_one_lt_d9.le.trans (le_trans (by norm_num : (2.7182818286:ℝ) ≤ 3) (by exact_mod_cast (show 3≤j by omega)))
      · exact Real.exp_one_lt_d9.le.trans (le_trans (by norm_num : (2.7182818286:ℝ) ≤ 3) (by exact_mod_cast (show 3≤j+1 by omega)))
      · exact_mod_cast Nat.le_succ j)
  have small : |S m 2| ≤ 1/2 := by
    rw [S,show Ioc 0 2 = ({1,2} : Finset ℕ) by decide]
    by_cases h : m=6 <;> norm_num [char,h,abs_of_nonneg (by positivity : 0≤Real.log 2 / 2)] <;> linarith [Real.log_two_lt_d9]
  have eq := difference_sum (fun j => char m j*w j) ht
  change S m t - S m 2 = _ at eq
  rcases bounds with ⟨L,U⟩
  rcases state_range m 2 with eqs|eqs <;> rw [eqs] at L U <;>
    norm_num only [w,Nat.cast_ofNat] at L U <;> rw [abs_le] at small ⊢ <;>
    constructor <;> linarith

end KimberlingGrowth

namespace KimberlingGrowth
open Finset
open scoped ArithmeticFunction
open Real

theorem psi_bound (t : ℕ) (ht : 16^4≤t) : Chebyshev.psi t ≤ 2*t := by
  have h1 : (1:ℝ)≤t := by exact_mod_cast (by omega : 1≤t)
  have hpos : (0:ℝ)<t := by linarith
  let u := Real.sqrt (Real.sqrt t)
  have hu : 0<u := Real.sqrt_pos.2 (Real.sqrt_pos.2 hpos)
  have hu4 : u^4=(t:ℝ) := by
    dsimp [u]
    rw [show (4:ℕ)=2*2 by rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt hpos.le]
  have u16 : (16:ℝ)≤u := by
    by_contra! h
    have := pow_lt_pow_left₀ h hu.le (by decide : (4:ℕ)≠0)
    rw [hu4] at this
    exact (not_lt_of_ge (by exact_mod_cast ht)) this
  have hlog : Real.log t ≤ 4*u := by
    rw [←hu4,Real.log_pow]
    have := Real.log_le_sub_one_of_pos hu
    norm_num; linarith
  have log4 : Real.log (4:ℝ) ≤ 3/2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  refine (Chebyshev.psi_le h1).trans ?_
  have su : Real.sqrt t = u^2 := (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
  rw [su,←hu4] at *
  have z1 := mul_le_mul_of_nonneg_right log4 (pow_nonneg hu.le 4)
  have z2 := mul_le_mul_of_nonneg_left hlog (show 0≤ 2*u^2 by positivity)
  have z3 := mul_nonneg (sub_nonneg.mpr u16) (pow_nonneg hu.le 3)
  nlinarith only [z1,z2,z3]

private theorem log_fact (t : ℕ) : (∑ j ∈ Ioc 0 t, Real.log j) = Real.log t.factorial := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_Ioc_succ_top (by omega : 0≤t),ih,Nat.factorial_succ,Nat.cast_mul,Real.log_mul] <;>
      first | positivity | ring

private theorem factorial_sum (t : ℕ) :
    Real.log t.factorial = ∑ d ∈ Ioc 0 t, Λ d * (t / d : ℕ) := by
  rw [← log_fact]
  simpa only [ArithmeticFunction.vonMangoldt_mul_zeta, ArithmeticFunction.log_apply] using
    ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum (ArithmeticFunction.vonMangoldt) t

theorem ordinary_bounds (t : ℕ) (ht : 16^4 ≤ t) :
    Real.log t - 1 ≤ A t ∧ A t ≤ Real.log t + 2 := by
  have htpos : 0 < t := by omega
  have htr : (0:ℝ)<t := by positivity
  have p := psi_bound t ht
  rw [Chebyshev.psi,Nat.floor_natCast] at p
  have blo : Real.log t.factorial ≤ A t * t := by
    rw [factorial_sum,A,sum_mul]
    apply sum_le_sum
    intro d hd
    have hd0 : (0:ℝ)<d := by exact_mod_cast (mem_Ioc.mp hd).1
    have fl : ((t/d:ℕ):ℝ) ≤ t/d := (le_div_iff₀ hd0).mpr (by exact_mod_cast Nat.div_mul_le_self t d)
    calc _ ≤ Λ d * ((t:ℝ)/d) := mul_le_mul_of_nonneg_left fl ArithmeticFunction.vonMangoldt_nonneg
         _ = _ := by ring
  have bup : A t * t ≤ Real.log t.factorial + ∑ d ∈ Ioc 0 t, Λ d := by
    rw [factorial_sum,A,sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    have hd0 : 0<d := (mem_Ioc.mp hd).1
    have hdr : (0:ℝ)<d := by positivity
    have hfloor : (t:ℝ)/d ≤ ((t/d:ℕ):ℝ)+1 := by
      apply (div_le_iff₀ hdr).mpr
      rw [add_mul,one_mul]
      exact_mod_cast (Nat.lt_div_mul_add (a:=t) hd0).le
    have zz := mul_le_mul_of_nonneg_left hfloor (ArithmeticFunction.vonMangoldt_nonneg (n:=d))
    linarith only [show Λ d / d * (t:ℝ) = Λ d * ((t:ℝ)/d) by ring,zz]
  have fup : Real.log t.factorial ≤ t * Real.log t := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow t)
  have flo : t * Real.log t - t ≤ Real.log t.factorial := by
    have z := Real.pow_div_factorial_le_exp (t:ℝ) htr.le t
    have hh := Real.log_le_log (by positivity) z
    rw [Real.log_exp, Real.log_div (by positivity) (by positivity),Real.log_pow] at hh
    linarith
  constructor
  · exact le_of_mul_le_mul_right (by linarith) htr
  · exact le_of_mul_le_mul_right (by linarith) htr

end KimberlingGrowth
/-! Finite twisted divisor convolution -/

namespace KimberlingGrowth
open Finset
open scoped ArithmeticFunction

private theorem convolution (m t : ℕ) :
    S m t = ∑ d ∈ Ioc 0 t, (char m d * (Λ d / d)) * H m (t/d) := by
  let F : ArithmeticFunction ℝ := ⟨fun d => char m d*(Λ d/d),by simp⟩
  let G : ArithmeticFunction ℝ := ⟨fun j => char m j/j,by simp⟩
  change _ = ∑ d ∈ Ioc 0 t, F d * ∑ j ∈ Ioc 0 (t/d), G j
  rw [←ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  apply sum_congr rfl
  intro j _
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => F a * G b)]
  rw [show char m j*(Real.log j/j) = (char m j/j) * (∑ d ∈ j.divisors, Λ d) by
    rw [ArithmeticFunction.vonMangoldt_sum]; ring, mul_sum]
  apply sum_congr rfl
  intro d hd
  have fac : d*(j/d)=j := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  change char m j / j * Λ d = (char m d*(Λ d/d)) * (char m (j/d)/(j/d:ℕ))
  rw [←fac, char_mul, Nat.cast_mul]
  simp only [fac]
  field_simp

theorem twisted_bounds (m t X : ℕ) (ht : 16^4≤t) (hX : t≤X) : |D m t| ≤ 6 := by
  have htpos : 0<t := by omega
  have htr : (0:ℝ)<t := by positivity
  have heq : D m t * H m X - S m t =
      ∑ d ∈ Ioc 0 t, char m d * (Λ d / d) * (H m X - H m (t/d)) := by
    rw [D,convolution,sum_mul,←sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have err : |D m t * H m X - S m t| ≤ 2 := by
    rw [heq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ d ∈ Ioc 0 t, Λ d / t := by
             apply sum_le_sum
             intro d hd
             have hd0 := (mem_Ioc.mp hd).1
             have hdr : (0:ℝ)<d := by positivity
             have err := H_error m (s:=t/d) (t:=X) ((Nat.div_le_self t d).trans hX)
             have rat : (1:ℝ)/((t/d:ℕ)+1:ℝ) ≤ (d:ℝ)/t := by
               apply (div_le_div_iff₀ (by positivity) htr).mpr
               have hh : (t:ℝ) ≤ ((t/d:ℕ):ℝ)*d + d := by exact_mod_cast (Nat.lt_div_mul_add (a:=t) hd0).le
               linarith
             rw [abs_mul,abs_mul,abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hdr.le)]
             calc _ ≤ (1*(Λ d / d))*((d:ℝ)/t) := by
                       gcongr
                       · exact char_abs m d
                       · exact err.trans rat
                  _ = _ := by field_simp
         _ ≤ 2 := by
             rw [←sum_div,div_le_iff₀ htr]
             simpa only [Chebyshev.psi,Nat.floor_natCast] using psi_bound t ht
  have mulbound : |D m t*H m X| ≤ 3 := by
    simpa only [sub_add_cancel] using (abs_add_le (D m t*H m X - S m t) (S m t)).trans
      (show |D m t*H m X - S m t| + |S m t| ≤ 3 by linarith [S_abs m t (by omega)])
  have hs := H_lower m X (by omega)
  rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ H m X)] at mulbound
  nlinarith [mul_nonneg (abs_nonneg (D m t)) (sub_nonneg.mpr hs)]

end KimberlingGrowth
/-! Grouping prime powers by their actual prime base -/

namespace KimberlingGrowth
open Finset
open scoped ArithmeticFunction

theorem reciprocal_doubling (s : Finset ℕ) (Y : ℕ) (hY : 0 < Y)
    (lo : ∀ d∈s, Y≤d) (sep : ∀ a∈s, ∀ b∈s, a<b → 2*a≤b) :
    (∑ d∈s, (1:ℝ)/d) ≤ 2/Y := by
  induction s using Finset.strongInductionOn generalizing Y with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|ns
    · simp [le_of_lt (show (0:ℝ)<2/Y by positivity)]
    let a := s.min' ns
    have ha : a∈s := s.min'_mem ns
    have pos : 0 < a := hY.trans_le (lo _ ha)
    have er : ∀ b∈s.erase a, 2*a≤b := by
      intro b hb
      obtain ⟨ne,bs⟩ := mem_erase.mp hb
      exact sep a ha b bs (lt_of_le_of_ne (s.min'_le _ bs) ne.symm)
    have tail := ih (s.erase a) (erase_ssubset ha) (2*a) (by omega) er
      (fun _ hx _ hy => sep _ (mem_of_mem_erase hx) _ (mem_of_mem_erase hy))
    rw [←s.add_sum_erase (fun d : ℕ => (1:ℝ)/d) ha]
    have positive : (0:ℝ)<a := by exact_mod_cast pos
    calc
      _ ≤ 1/(a:ℝ) + 2/(2*a:ℕ) := add_le_add_right tail _
      _ = 2/(a:ℝ) := by push_cast; field_simp; ring
      _ ≤ 2/(Y:ℝ) := by gcongr; exact_mod_cast lo a ha

private theorem pow_separated {p i j : ℕ} (hp : 2≤p) (hlt : p^i<p^j) : 2*p^i≤p^j := by
  have hij : i<j := by
    by_contra! h
    exact hlt.not_ge (Nat.pow_le_pow_right (by omega) h)
  calc 2*p^i ≤ p*p^i := Nat.mul_le_mul_right _ hp
       _ = p^(i+1) := by rw [pow_succ']; 
       _ ≤ p^j := Nat.pow_le_pow_right (by omega) hij

private theorem base_support {m Y X d : ℕ} (hm : m=4 ∨ m=6) (hy : 0<Y)
    (h : d∈Ioc Y X) (hd : IsPrimePow d) (hc : char m d≠1) :
    d.minFac∈insert 2 (insert 3 (primes m X)) := by
  obtain ⟨lo,hi⟩ := mem_Ioc.mp h
  let p := d.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have small : p≤X := (Nat.minFac_le (by omega : 0<d)).trans hi
  have eqn : p^(d.factorization p)=d := hd.minFac_pow_factorization_eq
  by_cases two : p=2
  · exact mem_insert.mpr (.inl two)
  by_cases three : p=3
  · exact mem_insert.mpr (.inr (mem_insert.mpr (.inl three)))
  refine mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_range.mpr (by omega : p<X+1), hp, ?_⟩))))
  have odd := hp.eq_two_or_odd.resolve_left two
  rcases hm with rfl|rfl
  · change p%4=3
    have one : p%4≠1 := by
      intro a
      apply hc
      have e : d%4=1 := by rw [←eqn,Nat.pow_mod,a,one_pow]; decide
      simp [char,e]
    omega
  · change p%6=5
    have nz : p%3≠0 := by
      intro h
      have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
      omega
    have one : p%3≠1 := by
      intro a
      apply hc
      have e : d%3=1 := by rw [←eqn,Nat.pow_mod,a,one_pow]; decide
      simp [char,e]
    omega

theorem mass_upper (m Y X : ℕ) (hm : m=4 ∨ m=6) (hy : 0<Y) (hxy : Y≤X) :
    (∑ d ∈ Ioc Y X, (1-char m d)*(Λ d / d)) ≤
      4*(((primes m X).card:ℝ)+2)*Real.log X/Y := by
  classical
  let S := (Ioc Y X).filter (fun d=> IsPrimePow d ∧ char m d≠1)
  let B := insert 2 (insert 3 (primes m X))
  let w (d : ℕ) := (1-char m d)*(Λ d / d)
  have hx : 0<X := hy.trans_le hxy
  have lx : 0 ≤ Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast hx)
  have selected : ∑ d∈S, w d = ∑ d∈Ioc Y X, w d := by
    refine sum_subset_zero_on_sdiff (filter_subset _ _) ?_ (fun _ _ => rfl)
    intro d hd
    obtain ⟨mem,neg⟩ := mem_sdiff.mp hd
    by_cases pp : IsPrimePow d
    · have e : char m d=1 := by
        by_contra n
        exact neg (mem_filter.mpr ⟨mem,pp,n⟩)
      simp [w,e]
    · simp [w,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr pp]
  have maps (d) (h : d∈S) : d.minFac∈B := by
    obtain ⟨hi,pp,c⟩ := mem_filter.mp h
    exact base_support hm hy hi pp c
  have fiber (p : ℕ) : (∑ d∈S.filter (fun d=>d.minFac=p), w d) ≤ 4*Real.log X/Y := by
    let F := S.filter (fun d=>d.minFac=p)
    have desc {d} (h : d∈F) : Y<d ∧ d≤X ∧ IsPrimePow d ∧ d.minFac=p := by
      obtain ⟨hs,base⟩ := mem_filter.mp h
      obtain ⟨hi,pp,-⟩ := mem_filter.mp hs
      exact ⟨(mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2,pp,base⟩
    have sep : ∀ a∈F, ∀ b∈F, a<b → 2*a≤b := by
      intro a ha b hb h
      obtain ⟨aY,_,pa,ea⟩ := desc ha
      obtain ⟨_,_,pb,eb⟩ := desc hb
      have hp : 2≤p := ea ▸ (Nat.minFac_prime (by omega : a≠1)).two_le
      have ai := pa.minFac_pow_factorization_eq
      have bj := pb.minFac_pow_factorization_eq
      rw [ea] at ai
      rw [eb] at bj
      exact ai ▸ bj ▸ pow_separated hp (show p^(a.factorization p)<p^(b.factorization p) by simpa only [ai,bj])
    have mass := reciprocal_doubling F Y hy (fun d h => (desc h).1.le) sep
    have single (d) (h : d∈F) : w d ≤ (2*Real.log X) * (1/d) := by
      obtain ⟨l,u,pp,_⟩ := desc h
      have dpos : 0<d := by omega
      have lp : Real.log (d.minFac:ℝ) ≤ Real.log X := Real.log_le_log
        (by exact_mod_cast Nat.minFac_pos d) (by exact_mod_cast (Nat.minFac_le dpos).trans u)
      have char_bound : 1-char m d ≤ 2 := by
        unfold char
        by_cases e : m=6 <;> simp only [e,if_true,if_false] <;> split_ifs <;> norm_num
      have den : (0:ℝ) ≤ d := by positivity
      calc
        w d ≤ 2*(Λ d / d) := mul_le_mul_of_nonneg_right char_bound (div_nonneg ArithmeticFunction.vonMangoldt_nonneg den)
        _ ≤ 2*(Real.log X / d) := by rw [ArithmeticFunction.vonMangoldt_apply,if_pos pp]; gcongr
        _ = _ := by ring
    calc
      _ ≤ ∑ d∈F,(2*Real.log X)*(1/d) := sum_le_sum single
      _ = (2*Real.log X)*∑ d∈F,(1/(d:ℝ)) := (mul_sum ..).symm
      _ ≤ (2*Real.log X)*(2/Y) := mul_le_mul_of_nonneg_left mass (by positivity)
      _ = _ := by ring
  have bd : B.card≤(primes m X).card+2 := by
    have h₁ := card_insert_le 2 (insert 3 (primes m X))
    have h₂ := card_insert_le 3 (primes m X)
    dsimp [B];omega
  change (∑ d∈Ioc Y X,w d) ≤ _
  rw [←selected,←sum_fiberwise_of_maps_to maps]
  calc
    _ ≤ ∑ _p∈B, (4*Real.log X/(Y:ℝ)) := sum_le_sum (fun p _ => fiber p)
    _ = (B.card:ℝ)*(4*Real.log X/Y) := by simp
    _ ≤ (((primes m X).card:ℝ)+2)*(4*Real.log X/Y) := by gcongr; exact_mod_cast bd
    _ = _ := by ring

end KimberlingGrowth
/-! Unconditional quadratic growth of the registered prime stream -/

namespace KimberlingGrowth
open Finset
open scoped ArithmeticFunction

private theorem mass_lower (m Y X : ℕ) (hy : 16^4≤Y) (hxy : Y≤X) :
    Real.log X - Real.log Y - 15 ≤ ∑ d ∈ Ioc Y X, (1-char m d)*(Λ d / d) := by
  have z1 := (ordinary_bounds X (hy.trans hxy)).1
  have z2 := (ordinary_bounds Y hy).2
  have z3 := (abs_le.mp (twisted_bounds m X X (hy.trans hxy) le_rfl)).2
  have z4 := (abs_le.mp (twisted_bounds m Y X hy hxy)).1
  have e1 := sum_Ioc_consecutive (fun d : ℕ => Λ d / (d:ℝ)) (Nat.zero_le Y) hxy
  have e2 := sum_Ioc_consecutive (fun d : ℕ => char m d*(Λ d / (d:ℝ))) (Nat.zero_le Y) hxy
  change A Y + _ = A X at e1
  change D m Y + _ = D m X at e2
  simp only [sub_mul,one_mul,sum_sub_distrib]
  linarith only [z1,z2,z3,z4,e1,e2]

private theorem numeric_impossible (y n c L : ℝ) (hn : 0≤n)
    (hy : y=100000*(n+1)) (hc : c≤n) (hl : 16<L)
    (bad : L-15 ≤ 4*(c+2)*(2*L)/y) : False := by
  have hy0 : 0<y := by linarith
  have z := (le_div_iff₀ hy0).mp bad
  have a := mul_le_mul_of_nonneg_right hc (by linarith : 0≤8*L)
  have g1 := mul_nonneg hn (by linarith : 0 ≤ L - 16)
  rw [hy] at z
  nlinarith only [z,a,g1,hn,hl]

theorem elementary_growth (m : ℕ) (hm : m=4 ∨ m=6) (n : ℕ) (hn : 600≤n) :
    (Nat.nth (fun p => Nat.Prime p ∧ p%m=m-1) n : ℝ) ≤ 10^10*((n:ℝ)+1)^2 := by
  let Y : ℕ := 100000*(n+1)
  let X : ℕ := Y^2
  have hy : 16^4≤Y := by dsimp [Y]; omega
  have yp : 0<Y := by omega
  have hxy : Y≤X := by dsimp [X]; nlinarith
  have ep : (X:ℝ) = (Y:ℝ)^2 := by simp [X]
  have logX : Real.log X = 2*Real.log Y := by rw [ep,Real.log_pow];norm_num
  have hl3 : 1 < Real.log (3:ℝ) :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr (Real.exp_one_lt_d9.trans (by norm_num))
  have ly : 16 < Real.log (Y:ℝ) := by
    have z := Real.log_le_log (by positivity : (0:ℝ)<3^16)
      (show (3:ℝ)^16 ≤ Y by exact_mod_cast (by dsimp [Y]; omega : 3^16 ≤ Y))
    rw [Real.log_pow] at z
    norm_num at z
    linarith
  have enough : n < (primes m X).card := by
    by_contra! hc
    have bad := (mass_lower m Y X hy hxy).trans (mass_upper m Y X hm yp hxy)
    rw [logX] at bad
    apply numeric_impossible (Y:ℝ) (n:ℝ) ((primes m X).card:ℝ) (Real.log Y) (Nat.cast_nonneg _)
      (by norm_num [Y]) (by exact_mod_cast hc) ly
    linarith only [bad]
  have low := Nat.nth_lt_of_lt_count (p := fun p => Nat.Prime p ∧ p%m=m-1)
    (by simpa only [Nat.count_eq_card_filter_range,primes] using enough : n < Nat.count (fun p => Nat.Prime p ∧ p%m=m-1) (X+1))
  have e : (X:ℝ)=10^10*((n:ℝ)+1)^2 := by rw [ep]; push_cast [Y]; ring
  rw [←e]
  exact_mod_cast Nat.le_of_lt_succ low

theorem growth6_unconditional (n : ℕ) (hn : 600≤n) :
    (OMA.S_oeis_a225130.q n : ℝ) ≤ 10^10*((n:ℝ)+1)^2 := elementary_growth 6 (Or.inr rfl) n hn

end KimberlingGrowth

theorem OMA.solution : OMA.R_oeis_a225130_R1.H1 := by
  exact PrimeReciprocal.factor_6_of_growth KimberlingGrowth.growth6_unconditional
