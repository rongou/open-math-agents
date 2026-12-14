import OMAReductions.R_oeis_a087952_R1_H2_R1_H2_R1

/-!
For each `n` from 321 through 2000, the table gives an offset `d` for the
candidate `n * (n + d) + 1`. The offsets were found by sieving. Their checks
use Euclid's algorithm against one common multiple of 2 through 2048. Every
composite candidate would have a prime divisor in that interval, so a gcd
of one certifies primality. The kernel checks the common multiple and every
candidate independently of how the table was computed.
-/

namespace A087952Finite

/-- The least common multiple of 2 through 2048. The proof needs only divisibility. -/
private def divisorMultiple : ℕ :=
  20591953221176029912065848883808743401938953974014254537658744318254458241899705686371760507721376952232041902698117643280246024072164894629410126914658512554389865666743223280511943175030355269218674185776403068973029211588501999878119266063164313169778293938522228862495231753667229602303898459702537377893101866470303824280752528437009109012601467993814743071065478560255854516319174739158421224152048481946665821119656661287994438368148294903214822604900483351709160774817653653257742944598803657723538937637013730136488226555560677903403803958055598674481339415054538859296661358768579464651725929477210769416560674308771428943859968917656640318808248101864574519691909094949018864513281412019224917841768142327436578093184142649070684643493518379582291447547053388901688986757901078174223933970334898454126055046929101300469699420821890261913274691652885600434442253193938571520000

private def validDivisor (d : ℕ) : Bool :=
  if d = 0 then true else divisorMultiple % d == 0

-- Store a checked proposition in a value so the blocks elaborate in order.
private abbrev multipleBlock (b : ℕ) : Prop :=
  (List.range 128).all (fun j => validDivisor (128 * b + j)) = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def checkedMultiple00 : PLift (multipleBlock 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def checkedMultiple01 : PLift (multipleBlock 1) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def checkedMultiple02 : PLift (multipleBlock 2) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def checkedMultiple03 : PLift (multipleBlock 3) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def checkedMultiple04 : PLift (multipleBlock 4) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def checkedMultiple05 : PLift (multipleBlock 5) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def checkedMultiple06 : PLift (multipleBlock 6) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def checkedMultiple07 : PLift (multipleBlock 7) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def checkedMultiple08 : PLift (multipleBlock 8) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def checkedMultiple09 : PLift (multipleBlock 9) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def checkedMultiple10 : PLift (multipleBlock 10) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def checkedMultiple11 : PLift (multipleBlock 11) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def checkedMultiple12 : PLift (multipleBlock 12) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def checkedMultiple13 : PLift (multipleBlock 13) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def checkedMultiple14 : PLift (multipleBlock 14) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def checkedMultiple15 : PLift (multipleBlock 15) := ⟨by decide +kernel⟩

private theorem checkedMultiple (b : Fin 16) : multipleBlock b.val := by
  fin_cases b
  · exact checkedMultiple00.down
  · exact checkedMultiple01.down
  · exact checkedMultiple02.down
  · exact checkedMultiple03.down
  · exact checkedMultiple04.down
  · exact checkedMultiple05.down
  · exact checkedMultiple06.down
  · exact checkedMultiple07.down
  · exact checkedMultiple08.down
  · exact checkedMultiple09.down
  · exact checkedMultiple10.down
  · exact checkedMultiple11.down
  · exact checkedMultiple12.down
  · exact checkedMultiple13.down
  · exact checkedMultiple14.down
  · exact checkedMultiple15.down

private theorem dvdMultiple (d : ℕ) (hlo : 2 ≤ d) (hhi : d < 2048) : d ∣ divisorMultiple := by
  have hr : d % 128 ∈ List.range 128 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have h := List.all_eq_true.mp (checkedMultiple ⟨d / 128, by omega⟩) (d % 128) hr
  have hmod : divisorMultiple % d = 0 := by
    simpa [validDivisor, Nat.div_add_mod, show d ≠ 0 by omega] using h
  exact Nat.dvd_of_mod_eq_zero hmod

private def coprimeTest : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, a, b => if a = 0 then b == 1 else coprimeTest fuel (b % a) a

private theorem coprimeTestSound (fuel a b : ℕ) (h : coprimeTest fuel a b = true) :
    a.Coprime b := by
  induction fuel generalizing a b with
  | zero => simp [coprimeTest] at h
  | succ fuel ih =>
    by_cases ha : a = 0
    · subst a
      simpa [coprimeTest, Nat.Coprime] using h
    · rw [coprimeTest, if_neg ha] at h
      change Nat.gcd a b = 1
      rw [Nat.gcd_rec]
      exact ih _ _ h

private theorem primeOfCoprime (p : ℕ) (hlo : 2 ≤ p) (hhi : p < 2048 ^ 2)
    (hc : p.Coprime divisorMultiple) : p.Prime := by
  by_contra hn
  have hsq := Nat.minFac_sq_le_self (show 0 < p by omega) hn
  have hdlo := (Nat.minFac_prime (show p ≠ 1 by omega)).two_le
  have hdhi : p.minFac < 2048 := by
    by_contra! h
    have hh := Nat.pow_le_pow_left (show 2048 ≤ p.minFac by omega) 2
    omega
  have hd := Nat.dvd_gcd (Nat.minFac_dvd p) (dvdMultiple p.minFac hdlo hdhi)
  change Nat.gcd p divisorMultiple = 1 at hc
  rw [hc] at hd
  have hOne := Nat.eq_one_of_dvd_one hd
  omega

private def offsets : ℕ → Array ℕ
  | 0 => #[15, 3, 7, 4, 5, 0, 9, 12, 1, 3, 5, 1, 11, 3, 7, 1, 17, 3, 9, 0, 7, 1, 9, 1,
      7, 5, 7, 1, 3, 0, 1, 14, 3, 4, 9, 6, 1, 11, 3, 3, 9, 12, 3, 6, 7, 5, 9, 4,
      1, 6, 21, 3, 3, 9, 5, 5, 3, 1, 3, 6, 1, 14, 1, 0, 3, 0, 11, 8, 9, 3, 15, 1,
      21, 3, 1, 0, 11, 1, 19, 0, 25, 1, 11, 1, 1, 0, 3, 6, 5, 7, 7, 6, 13, 1, 9, 1,
      3, 3, 3, 0, 9, 3, 7, 9, 19, 1, 3, 6, 5, 0, 7, 3, 21, 1, 1, 0, 31, 4, 5, 0,
      5, 6, 9, 0, 9, 9, 1, 3]
  | 1 => #[3, 4, 5, 3, 1, 3, 1, 1, 21, 4, 13, 3, 15, 3, 11, 0, 5, 0, 3, 4, 33, 0, 5, 3,
      3, 0, 15, 1, 3, 11, 15, 3, 11, 7, 19, 6, 3, 4, 23, 7, 1, 0, 9, 4, 3, 3, 1, 0,
      7, 3, 3, 1, 5, 8, 3, 4, 3, 4, 11, 17, 3, 3, 5, 1, 11, 3, 21, 12, 3, 1, 9, 5,
      21, 9, 9, 4, 1, 14, 3, 4, 3, 1, 1, 8, 1, 6, 9, 0, 1, 6, 15, 1, 5, 19, 3, 0,
      19, 4, 3, 3, 3, 3, 1, 4, 27, 1, 5, 0, 13, 4, 3, 1, 15, 12, 7, 11, 5, 1, 1, 3,
      9, 0, 5, 1, 27, 6, 7, 0]
  | 2 => #[3, 4, 1, 3, 7, 1, 11, 0, 7, 9, 3, 3, 11, 3, 5, 6, 3, 0, 3, 6, 3, 9, 9, 8,
      15, 9, 1, 14, 1, 4, 11, 22, 1, 6, 7, 1, 9, 21, 3, 6, 3, 19, 11, 9, 1, 8, 3, 1,
      23, 1, 7, 3, 31, 5, 51, 3, 19, 0, 1, 0, 9, 3, 3, 8, 19, 1, 3, 0, 3, 0, 3, 12,
      9, 3, 9, 6, 3, 0, 5, 4, 11, 3, 15, 4, 5, 4, 9, 14, 7, 4, 3, 1, 3, 9, 1, 3,
      9, 0, 3, 11, 1, 6, 5, 0, 9, 3, 13, 4, 3, 0, 17, 17, 21, 0, 5, 3, 7, 3, 7, 0,
      9, 3, 11, 0, 1, 4, 21, 0]
  | 3 => #[3, 5, 3, 3, 9, 4, 17, 8, 13, 0, 3, 0, 29, 21, 3, 1, 17, 21, 3, 9, 7, 1, 3, 1,
      25, 6, 7, 6, 9, 4, 1, 14, 13, 3, 5, 0, 5, 3, 1, 4, 3, 12, 1, 8, 3, 0, 17, 3,
      3, 9, 1, 5, 11, 6, 5, 0, 1, 1, 17, 0, 11, 9, 13, 1, 5, 4, 17, 11, 1, 5, 3, 6,
      27, 3, 3, 0, 9, 1, 7, 0, 1, 6, 23, 4, 9, 5, 27, 1, 3, 4, 9, 5, 3, 1, 15, 6,
      1, 3, 3, 4, 23, 9, 13, 3, 19, 11, 5, 1, 3, 3, 3, 0, 21, 1, 1, 6, 19, 9, 101, 3,
      1, 0, 1, 6, 11, 4, 5, 3]
  | 4 => #[13, 6, 5, 1, 3, 11, 1, 6, 9, 9, 33, 3, 7, 1, 3, 7, 13, 5, 19, 7, 11, 10, 1, 5,
      1, 13, 33, 0, 17, 3, 21, 0, 9, 4, 11, 6, 15, 5, 65, 3, 7, 11, 1, 4, 11, 1, 9, 3,
      7, 4, 3, 3, 9, 11, 19, 3, 3, 0, 7, 12, 9, 1, 5, 9, 1, 14, 1, 3, 9, 6, 11, 9,
      3, 0, 11, 16, 5, 0, 1, 14, 11, 3, 1, 6, 7, 1, 9, 0, 5, 3, 19, 3, 11, 7, 1, 11,
      3, 0, 9, 4, 21, 5, 13, 0, 21, 3, 13, 3, 57, 4, 3, 10, 3, 0, 37, 8, 3, 0, 25, 8,
      9, 3, 3, 12, 7, 6, 1, 0]
  | 5 => #[47, 3, 7, 3, 3, 0, 3, 7, 1, 9, 9, 6, 3, 1, 3, 12, 9, 7, 21, 3, 1, 6, 3, 5,
      5, 0, 1, 3, 9, 1, 11, 1, 1, 8, 3, 4, 3, 9, 3, 3, 1, 1, 11, 0, 3, 9, 1, 6,
      9, 0, 1, 3, 3, 6, 3, 1, 13, 9, 9, 1, 27, 1, 3, 3, 15, 5, 9, 13, 1, 8, 21, 14,
      3, 28, 5, 0, 7, 3, 21, 6, 1, 8, 3, 3, 3, 4, 11, 8, 3, 3, 11, 3, 17, 0, 19, 7,
      27, 1, 3, 0, 7, 7, 3, 10, 1, 0, 1, 3, 9, 0, 5, 6, 7, 1, 5, 4, 1, 6, 13, 0,
      45, 12, 17, 5, 15, 9, 9, 3]
  | 6 => #[3, 14, 1, 1, 3, 0, 7, 0, 1, 1, 11, 3, 7, 18, 3, 3, 11, 0, 1, 17, 3, 3, 5, 28,
      7, 11, 9, 1, 11, 1, 3, 6, 9, 4, 3, 0, 1, 5, 21, 4, 3, 1, 9, 14, 1, 10, 11, 6,
      3, 9, 19, 0, 11, 1, 7, 0, 13, 0, 29, 1, 1, 0, 15, 11, 11, 4, 7, 0, 9, 8, 5, 10,
      19, 11, 1, 9, 5, 4, 7, 32, 3, 3, 27, 12, 3, 0, 15, 0, 9, 6, 9, 9, 1, 1, 23, 0,
      11, 5, 7, 4, 11, 7, 1, 3, 1, 4, 35, 1, 7, 6, 3, 1, 11, 1, 3, 11, 9, 4, 17, 16,
      1, 0, 7, 4, 17, 9, 3, 5]
  | 7 => #[1, 3, 15, 4, 1, 14, 31, 3, 9, 16, 21, 3, 19, 1, 41, 6, 17, 20, 7, 5, 3, 6, 3, 6,
      7, 3, 3, 0, 5, 0, 7, 6, 23, 3, 15, 14, 9, 1, 21, 1, 9, 3, 3, 1, 15, 4, 1, 3,
      3, 4, 11, 6, 11, 3, 9, 1, 3, 0, 1, 0, 49, 6, 9, 7, 1, 11, 31, 3, 5, 4, 3, 8,
      39, 0, 5, 4, 7, 0, 1, 4, 9, 7, 13, 5, 7, 3, 3, 9, 15, 0, 3, 1, 11, 3, 11, 12,
      61, 0, 15, 0, 1, 3, 19, 0, 5, 7, 1, 0, 7, 7, 9, 3, 13, 5, 1, 3, 11, 6, 5, 6,
      13, 6, 5, 0, 21, 3, 1, 11]
  | 8 => #[21, 7, 3, 6, 1, 0, 9, 1, 3, 0, 9, 9, 3, 7, 1, 6, 9, 9, 3, 1, 1, 0, 9, 3,
      11, 10, 19, 6, 1, 0, 15, 0, 9, 6, 3, 1, 5, 16, 3, 14, 21, 1, 23, 18, 25, 11, 15, 1,
      11, 0, 3, 9, 3, 12, 11, 6, 1, 3, 9, 9, 17, 0, 3, 3, 25, 0, 9, 12, 7, 6, 1, 0,
      17, 3, 5, 0, 1, 1, 3, 9, 5, 5, 1, 16, 9, 0, 5, 6, 7, 0, 11, 27, 11, 17, 21, 0,
      15, 1, 1, 6, 19, 6, 9, 1, 1, 18, 31, 4, 21, 1, 11, 0, 7, 7, 3, 0, 5, 8, 3, 8,
      5, 7, 3, 12, 15, 9, 15, 4]
  | 9 => #[1, 14, 1, 7, 21, 3, 11, 11, 39, 3, 21, 1, 15, 6, 1, 3, 3, 3, 17, 3, 3, 0, 11, 7,
      3, 8, 9, 3, 17, 7, 3, 0, 1, 15, 11, 4, 13, 3, 25, 4, 9, 6, 1, 5, 9, 6, 5, 1,
      9, 14, 7, 0, 3, 1, 3, 3, 1, 6, 5, 7, 13, 14, 45, 1, 9, 16, 1, 6, 27, 4, 11, 3,
      15, 0, 1, 1, 5, 0, 5, 11, 13, 3, 3, 0, 7, 6, 1, 1, 5, 1, 17, 0, 3, 0, 11, 1,
      9, 0, 15, 6, 3, 3, 11, 0, 3, 3, 5, 0, 1, 6, 1, 3, 3, 0, 9, 8, 3, 1, 11, 1,
      3, 3, 7, 1, 11, 6, 11, 5]
  | 10 => #[7, 8, 9, 6, 3, 9, 3, 9, 5, 6, 1, 11, 9, 0, 9, 0, 9, 14, 31, 1, 5, 4, 19, 8,
      9, 4, 3, 7, 11, 5, 21, 1, 3, 4, 3, 11, 27, 7, 3, 0, 9, 3, 51, 0, 11, 1, 23, 3,
      21, 1, 21, 4, 23, 0, 3, 10, 17, 1, 1, 0, 7, 3, 23, 0, 1, 5, 13, 3, 3, 3, 7, 3,
      7, 0, 5, 0, 3, 9, 3, 4, 21, 3, 7, 0, 1, 0, 11, 4, 9, 8, 21, 1, 17, 6, 1, 5,
      3, 3, 9, 0, 1, 3, 3, 4, 3, 4, 1, 18, 1, 3, 5, 4, 21, 5, 7, 0, 27, 1, 9, 9,
      7, 12, 9, 4, 3, 5, 19, 7]
  | 11 => #[35, 6, 11, 18, 7, 3, 17, 0, 7, 9, 3, 4, 11, 6, 7, 8, 3, 1, 9, 1, 5, 5, 7, 6,
      17, 3, 5, 0, 1, 3, 3, 3, 7, 8, 3, 6, 23, 0, 1, 6, 9, 1, 5, 6, 19, 0, 7, 22,
      17, 22, 3, 17, 21, 4, 29, 0, 5, 9, 3, 1, 5, 0, 5, 12, 31, 0, 5, 16, 3, 3, 19, 1,
      5, 18, 7, 3, 3, 1, 3, 12, 1, 9, 1, 3, 11, 1, 21, 0, 21, 1, 3, 18, 7, 6, 3, 0,
      3, 1, 7, 8, 3, 3, 11, 1, 3, 3, 3, 6, 9, 12, 5, 11, 1, 3, 17, 19, 5, 11, 1, 1,
      21, 0, 5, 3, 1, 10, 5, 6]
  | 12 => #[3, 21, 3, 0, 5, 9, 1, 6, 15, 5, 3, 12, 9, 0, 7, 8, 17, 9, 7, 0, 21, 4, 9, 3,
      5, 3, 13, 0, 3, 1, 7, 8, 13, 3, 15, 6, 7, 0, 1, 5, 3, 4, 33, 3, 7, 1, 11, 3,
      11, 12, 7, 7, 15, 0, 21, 14, 7, 10, 3, 9, 7, 6, 21, 0, 5, 4, 1, 14, 3, 6, 17, 7,
      23, 17, 1, 1, 17, 18, 3, 5, 3, 7, 9, 0, 5, 9, 3, 11, 3, 6, 9, 3, 45, 9, 45, 1,
      7, 11, 9, 1, 11, 3, 5, 18, 45, 3, 3, 0, 11, 0, 21, 4, 21, 0, 5, 11, 1, 0, 9, 4,
      1, 6, 31, 0, 5, 1, 13, 3]
  | 13 => #[9, 1, 3, 3, 9, 0, 21, 3, 29, 1, 5, 20, 9, 12, 3, 1]
  | _ => #[]

private def candidate (i : ℕ) : ℕ :=
  let n := i + 321
  n * (n + ((offsets (i / 128))[i % 128]?).getD 0) + 1

private def validCandidate (i : ℕ) : Bool :=
  let n := i + 321
  let p := candidate i
  coprimeTest 64 p divisorMultiple &&
    decide (2 ≤ p ∧ p < 2048 ^ 2 ∧ p % n = 1 ∧ n ^ 2 < p ∧ p < 2 * n ^ 2)

-- Check small blocks in order to bound the memory used by the kernel.
private abbrev candidateBlock (b : ℕ) : Prop := (List.range 128).all (fun j =>
    let i := 128 * b + j
    if i < 1680 then validCandidate i else true) = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def checkedCandidates00 : PLift (candidateBlock 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def checkedCandidates01 : PLift (candidateBlock 1) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def checkedCandidates02 : PLift (candidateBlock 2) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def checkedCandidates03 : PLift (candidateBlock 3) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def checkedCandidates04 : PLift (candidateBlock 4) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def checkedCandidates05 : PLift (candidateBlock 5) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def checkedCandidates06 : PLift (candidateBlock 6) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def checkedCandidates07 : PLift (candidateBlock 7) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def checkedCandidates08 : PLift (candidateBlock 8) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def checkedCandidates09 : PLift (candidateBlock 9) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def checkedCandidates10 : PLift (candidateBlock 10) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def checkedCandidates11 : PLift (candidateBlock 11) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def checkedCandidates12 : PLift (candidateBlock 12) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def checkedCandidates13 : PLift (candidateBlock 13) := ⟨by decide +kernel⟩

private theorem checkedCandidates (b : Fin 14) : candidateBlock b.val := by
  fin_cases b
  · exact checkedCandidates00.down
  · exact checkedCandidates01.down
  · exact checkedCandidates02.down
  · exact checkedCandidates03.down
  · exact checkedCandidates04.down
  · exact checkedCandidates05.down
  · exact checkedCandidates06.down
  · exact checkedCandidates07.down
  · exact checkedCandidates08.down
  · exact checkedCandidates09.down
  · exact checkedCandidates10.down
  · exact checkedCandidates11.down
  · exact checkedCandidates12.down
  · exact checkedCandidates13.down

private theorem witness (i : ℕ) (hi : i < 1680) :
    let n := i + 321
    let p := candidate i
    p.Prime ∧ p % n = 1 ∧ n ^ 2 < p ∧ p < 2 * n ^ 2 := by
  have hr : i % 128 ∈ List.range 128 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have h := List.all_eq_true.mp (checkedCandidates ⟨i / 128, by omega⟩) (i % 128) hr
  have hvalid : validCandidate i = true := by
    simpa only [Nat.div_add_mod, if_pos hi] using h
  obtain ⟨hcop,hother⟩ := Bool.and_eq_true_iff.mp hvalid
  obtain ⟨hlo,hhi,hmod,hgt,hlt⟩ := of_decide_eq_true hother
  exact ⟨primeOfCoprime (candidate i) hlo hhi (coprimeTestSound 64 _ _ hcop),hmod,hgt,hlt⟩

private theorem finiteStep : OMA.R_oeis_a087952_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  have hi : n - 321 < 1680 := by omega
  have h := witness (n - 321) hi
  dsimp only at h
  rw [show n - 321 + 321 = n by omega] at h
  exact ⟨candidate (n - 321),h⟩

end A087952Finite

theorem OMA.solution : OMA.R_oeis_a087952_R1_H2_R1_H2_R1.H1 := by
  exact A087952Finite.finiteStep
