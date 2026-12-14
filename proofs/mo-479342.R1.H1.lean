import OMAReductions.R_mo_479342_R1

-- Step mo-479342.R1.H1 of reduction mo-479342.R1.
-- The body below is the ACCEPTED root proof proofs/mo-479342.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported OMAStatements.S_mo_479342, which the reduction imports); and its final theorem is renamed (OMA.solution -> oma_root_main_mo_479342).
-- The step is derived from the root proof in the tail after it. All credit for the proof goes
-- to its authors. Assembled by @poyih (Claude Code, claude-opus-5-5).

-- Problem: mo-479342
-- Credit: @PigeonLabs

/-!
# Sun's conjecture on partition polynomials

See https://mathoverflow.net/questions/479342 for the problem.
The last theorem uses the statement's own polynomials over the integers.

## Guide to the argument

Write m = 2n and K = i + 2. Consider ordered pairs of positive lengths a+b = K,
with S_j, F_j, T_j the numbers of partitions into j parts of m-1, m, m+1.
The coefficient in the question is half the sum of
    2 F_a F_b - T_a S_b - S_a T_b.
The summands can be negative. For 7 ≤ K < m we redistribute them along the
diagonal by adding W(a,b-1) - W(a-1,b), where W(a,b) = S_a S_b (H_b - H_a).
The correction sums to zero since S_0 = 0. Take
    x_j = F_j / S_j,  z_j = S_{j-1} / S_j,
    H_j - H_{j-1} = (x_j^2 - T_j / S_j) / z_j
using zero for the first increment. Then the new summand is exactly
    S_a S_b ((z_b - z_a)(H_b - H_a) - (x_b - x_a)^2).
See Sun.Hess.gain_eq and Sun.Hess.balance for these two identities.

For a ≤ b we prove that the symmetric matrix with diagonal z_b-z_a, H_b-H_a
and off-diagonal x_b-x_a is positive semidefinite. This property (Link)
composes by addition. It reduces the problem to adjacent columns (minor_iff),
except that we jump from 2 to 4 and can compare n directly with b > n.
This avoids assuming log-concavity where it fails, in particular at length 3.

For the far end of the comparison we also need convexity of restricted
partition counts. Sun.Centered.second_seven proves it from length 7 on
by an induction with just one possible negative position in a difference.

The main estimates are in Sun.Hess.all_minor. For lengths 5 through 47 we
control finite differences by recurrences. For longer columns we extract
coefficients on a circle with a tuned radius. Bounds for signed integrals
control both the curvature of one column and the change in slope between
columns. The real inequalities in these estimates have explicit constants.

Sun.Hess.partition_polynomials assembles this argument with the checks for
n ≤ 1024, the four low positive degrees and the constant term, and separate
arguments for K = m and K > m. Finite certificates are evaluated by the
kernel. In particular the simultaneous coefficient checks include proofs
that digits are wide enough and that the bit tests encode the required signs.
-/

/-! ## Integer enclosures for the central integrals -/

namespace Sun.ArcDigits

def S : ℤ := 65536

def D : ℤ := 100*S^2

def R : ℤ := 2^30

def L : ℤ := 300000*D^3

def T : ℤ := 30000*D^4

def headX (i : ℕ) : ℤ := 100*S*(i:ℤ)^2

def leftX (i : ℕ) : ℤ := 47*D/10 - headX (i+1)

def rightX (i : ℕ) : ℤ := 47*D/10 - headX i + 3*((i+1:ℕ):ℤ)^4

def radialLo (i : ℕ) : ℤ :=
  let b := ((i+1:ℕ):ℤ)^2
  R * (64*S-b)^16 / (64*S+b)^16

def poly (x h : ℤ) := 6*h^3 + 6*h^2*x + 3*h*x^2 + x^3

def radialHi (i : ℕ) : ℤ :=
  let z := (i:ℤ)^2
  let x := 125*S*z - 2*z^2
  let h := 4000*S^2
  R * (6*h^3)^16 / (poly x h)^16 + 1

def price (i : ℕ) : ℤ :=
  min (2*L) (600 * headX (i+1) * max ((leftX i)^2) ((rightX i)^2))

def sMin (i : ℕ) : ℤ :=
  30000*D^3*leftX i - 20*headX (i+1)*(max 0 (rightX i))^3 - 39*D^4

def sMax (i : ℕ) : ℤ :=
  30000*D^3*rightX i + 20*headX (i+1)*(max 0 (-leftX i))^3 + 39*D^4

structure Block where
  imin : ℤ
  imax : ℤ
  umin : ℤ
  umax : ℤ
  loss : ℤ
  qmin : ℤ
  qmax : ℤ

def packet (i : ℕ) : Block :=
  let r := radialLo i
  let z := radialHi i
  let a := headX i
  let b := headX (i+1)
  let p := price i
  let m := sMin i
  let n := sMax i
  ⟨r*L - z*p, z, r*a, z*b, z*b*(p+b*D^2),
    min (r*a*m) (z*b*m), max (z*b*n) (r*a*n)⟩

def combine (a b : Block) : Block :=
  ⟨a.imin + b.imin, a.imax + b.imax, a.umin + b.umin, a.umax + b.umax,
   a.loss + b.loss, a.qmin + b.qmin, a.qmax + b.qmax⟩

def fold (i : ℕ) : ℕ → Block
 | 0 => packet i
 | n+1 => combine (fold i n) (fold (i+2^n) n)

def goal (a : Block) : Prop :=
  1219*256*R*L ≤ 1000*a.imin ∧
  1000*a.imax ≤ 1291*256*R ∧
  1239*256*R*D ≤ 1000*a.umin ∧
  1000*a.umax ≤ 1453*256*R*D ∧
  1000*a.loss ≤ 152*256*R*D*L ∧
  1470*256*R*D*T ≤ 1000*a.qmin ∧
  1000*a.qmax ≤ 3034*256*R*D*T
end Sun.ArcDigits

/-! ## Finite certificates

The analytic estimates use a sum over 1024 cells. A second set of tests
checks the signs of all coefficients in the first 1024 rows, a third
checks ratios at the ends of intervals, and a fourth gives initial values
for the finite differences. Group the integer definitions here and the
evaluations in a single proof. This lets the kernel release the intermediate
integers for one test before continuing with the next. Correctness of the
four tests is proved below, in the corresponding parts of the argument.
-/

namespace Sun

def addUp (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => addUp f i + f i
end Sun

namespace Sun.Packet

def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => every f n && f n

def mask (b : Nat) := ((1:Nat) <<< b)-1

def bitDigit (b v n : Nat) := (v >>> (b*n)) &&& mask b

def pieces (b v a w : Nat) := (v >>> (b*a)) &&& mask (b*w)
end Sun.Packet

namespace Sun.RowPacket
open Sun.Packet

def boost (a bound v : Nat) : Nat → Nat
  | 0 => v
  | h+1 =>
    let x := boost a bound v h
    (x+(x <<< (a*2^h))) &&& bound

def cols (b M : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => boost (b*(k+1)) (mask (b*(M+1))) (cols b M k) ((M/(k+1)).log2+1)

def evalRow (b s : Nat) (get : Nat → Nat) (t : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => evalRow b s get t j+((bitDigit b (get (j+1)) t) <<< ((s+1)*j))

def flags (s n : Nat) := (mask ((s+1)*n)/mask (s+1)) <<< s

def segment (s : Nat) (get : Nat → Nat) (M step : Nat) : Nat → Nat → Nat
  | 0, j => if j < M then get (j+1) else 0
  | h+1, j =>
    if j < M then
      let n := step*2^h
      segment s get M step h j + ((segment s get M step h (j+n)) <<< ((s+1)*n))
    else 0

def readRow (b s step lim : Nat) (get : Nat → Nat) (t m : Nat) :=
  let h := (lim/step).log2+1
  let c := (s+1)*step
  let z := (mask (c*2^h)/mask c)*mask b
  (addUp (fun i => (((segment s get lim step h i) >>> (b*t)) &&& z) <<< ((s+1)*i)) step) &&& mask ((s+1)*m)

def shortCol (b M : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => boost (b*(k+1)) (mask (b*(M-k))) (shortCol b M k) (((M-k-1)/(k+1)).log2+1)

def stripeSlab (b M a w k : ℕ) :=
  pieces b (shortCol b M (min k (M/2)) <<< (b*(k-a))) (a-k) w

def testStripes (b M s start num : ℕ) : Bool :=
  let a := 2*start+1
  let get := stripeSlab b M a (2*num+1)
  decide (0 < num ∧ b ≤ s+1 ∧ b*(2*num+1) ≤ (s+1)*num) &&
  every (fun n =>
    let t := 2*n
    let x := readRow b s num M get t (a+t)
    let y := readRow b s num M get (t+1) (a+t+1)
    let z := readRow b s num M get (t+2) (a+t+2)
    let f := flags s (2*(a+t+1))
    decide (((y*y+f-x*z) &&& f)=f)) num

def rowTiles (b M s start width : Nat) : Nat → Prop
  | 0 => True
  | i+1 => rowTiles b M s start width i ∧ testStripes b M s (start+width*i) width = true
end Sun.RowPacket

namespace Sun.Chain
open Sun.Packet Sun.RowPacket

def links : List ℕ → List ℕ → Bool
  | [], [_] => true
  | r::rs, a::b::L => decide (r ∣ a) && decide (r ∣ b) && links rs (b::L)
  | _, _ => false

def labels : ℕ → List ℕ
  | 0 => []
  | 1 => []
  | k+2 => (k+2)::labels (k+1)

def proper (k : ℕ) (U T L : List ℕ) : Bool :=
  decide ((labels k).Perm U) && links U T && decide (T.Perm L)

def pull (s a n X : ℕ) := ((X >>> ((s+1)*a)):ℤ) - (X &&& Packet.mask ((s+1)*n):ℕ)

abbrev bits : ℕ := 447

abbrev width : ℕ := 448

def plain (M j w k : ℕ) := (pieces width (cols width M k) j w:ℤ)

def indexMask (c w i : Nat) : Nat :=
  let h := c * 2^i
  let p := 2^(i+1)
  (mask (c*p*(w/p+1)) / mask (c*p)) * (mask h <<< h)

def weighted (c w v : Nat) : Nat :=
  addUp (fun i => (v &&& indexMask c w i) <<< i) 13

def wt (M j w k : Nat) :=
  (weighted width w (plain M j w k).toNat:ℤ)

def forward (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, j => f j
  | r+1, j => forward f r (j+1) - forward f r j

def scan (s : ℕ) : List ℕ → ℤ → Bool
  | [], _ => true
  | a::L, x =>
    let z := flags s (a+L.sum)
    decide (0<a) && decide (((x + z).toNat &&& z) = z) && scan s L (pull s a L.sum x.toNat)

def compute (k r j w : ℕ) (A B C D : ℤ) :=
  let M := 1923+w
  let F := fun u => plain M u w k
  let T := fun u => wt M u w k
  A * forward F r j + B * forward F (r+1) j + C * forward F (r+2) j +
    D * forward T (r+1) j

def ok (A B C D : ℤ) :=
    decide (|A| ≤ 2^24 ∧ |B| ≤ 2^24 ∧ |C| ≤ 2^24 ∧ |D| ≤ 2^10)

def trial (k r j : ℕ) (L : List ℕ) (A B C D : ℤ) : Bool :=
  ok A B C D && scan bits L (compute k r j L.sum A B C D)

def charge (k r : ℕ) : ℤ :=
  if 15 ≤ k ∧ r < 2 then k*((k:ℤ)+1)*(2*k+1)-6*k else 0

def down (k r : ℕ) : ℤ := if k ≤ 7 ∧ r = 1 then 25 else 1

def up (k r : ℕ) : ℤ := if r = 2 then 64 else down k r

def pair (k r : ℕ) (L : List ℕ) : Bool :=
  let U := 72*((k:ℤ)-1-r)
  let D := 18*(4*(1920+(r:ℤ))+k*((k:ℤ)-5))
  let C := charge k r
  trial k r (1919-k) L (-U) (D+72*down k r) (-C) 72 &&
  trial k r (1919-k) L U (72*up k r-D) C (-72)

def tests (k : ℕ) (U T L : List ℕ) : Bool :=
  proper k U T L && decide (L.sum ≤ 6100 ∧ L.length ≤ 48) &&
    pair k 0 L && pair k 1 L && (decide (k<15) || pair k 2 L)
end Sun.Chain

namespace Sun.Hess.Grid
open Sun.Chain Sun.RowPacket Sun.Packet

def bot (k : ℕ) := max 600 (2048-2*k)
def top (k : ℕ) := max 1023 (2047-k)

-- A ratio at an endpoint is enclosed by two consecutive multiples of 2⁻²⁰.
-- Use the less favorable endpoint for every comparison, and verify both
-- ends by multiplication. Now each field only needs 208 bits.
abbrev gridBits : ℕ := 207
abbrev gridWidth : ℕ := 208
abbrev baseQ : ℤ := 1048576

def strip (k j w : ℕ) := (pieces gridWidth (cols gridWidth 2000 k) j w:ℤ)

def lowEnd (k t : ℕ) := baseQ * strip k (t+1) 1 / strip k t 1

def fence (k t : ℕ) : Bool :=
  let x := lowEnd k t
  decide (0 ≤ x ∧ x < 2097152 ∧ x*strip k t 1 ≤ baseQ*strip k (t+1) 1 ∧
    baseQ*strip k (t+1) 1 ≤ (x+1)*strip k t 1)

def compare (k : ℕ) (x : ℤ) (j w : ℕ) :=
  baseQ * strip k (j+1) w - x * strip k j w

def judge (w : ℕ) (v : ℤ) :=
  let z := flags gridBits w
  decide (((v + z).toNat &&& z) = z)

def scanRow (k : ℕ) : Bool :=
  let A := bot k
  let T := top k
  decide (10*strip k (A+1) 1 ≤ 13*strip k A 1) && fence k T && fence k A &&
    judge (T-1) (compare k (lowEnd k T+1) 1 (T-1)) &&
    judge (A-1) (compare k (lowEnd k A+1) 1 (A-1)) &&
    judge (T-A) (-compare k (lowEnd k A) (A+1) (T-A))

def inspect (start w : ℕ) := every (fun i => scanRow (start+i)) w

lemma extend (a b c : ℕ) (u : inspect a b = true) (v : inspect (a+b) c = true) :
    inspect a (b+c) = true := by
  induction c with
  | zero => exact u
  | succ c ih =>
    rw [inspect,every,Bool.and_eq_true] at v
    have h := ih v.1
    rw [inspect] at h
    rw [Nat.add_succ,inspect,every,h,←Nat.add_assoc,v.2]
    rfl
end Sun.Hess.Grid

namespace Sun
open RowPacket Hess.Grid

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 60000 in
private theorem certificates :
    ArcDigits.goal (ArcDigits.fold 0 10) ∧
    (rowTiles 92 513 195 0 16 16 ∧
    rowTiles 132 1025 276 256 16 16 ∧
    rowTiles 160 1537 332 512 16 16 ∧
    rowTiles 184 2049 381 768 16 16) ∧
    inspect 48 977 = true ∧
    ∀ k : ℕ, 5 ≤ k → k ≤ 47 → ∃ U T L, Chain.tests k U T L = true := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold ArcDigits.goal
    decide +kernel
  · refine ⟨
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩,
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩,
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩,
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
    all_goals decide +kernel
  · refine extend 48 208 769 ?_ ?_
    · decide +kernel
    refine extend 256 128 641 ?_ ?_
    · decide +kernel
    refine extend 384 128 513 ?_ ?_
    · decide +kernel
    refine extend 512 128 385 ?_ ?_
    · decide +kernel
    refine extend 640 128 257 ?_ ?_
    · decide +kernel
    refine extend 768 128 129 ?_ ?_
    · decide +kernel
    decide +kernel
  · intro k lo hi
    interval_cases k
    · exact ⟨[5,3,2,4],[60,60,60,60,60],[60,60,60,60,60],by decide +kernel⟩
    · exact ⟨[5,3,6,2,4],[10,30,12,12,4,4],[30,12,12,10,4,4],by decide +kernel⟩
    · exact ⟨[5,3,6,4,2,7],[20,60,12,84,4,14,21],[60,84,20,21,14,12,4],by decide +kernel⟩
    · exact ⟨[5,3,6,4,8,2,7],[40,30,24,24,8,8,28,42],[24,42,40,30,28,24,8,8],by decide +kernel⟩
    · exact ⟨[5,3,9,6,4,8,2,7],[5,30,18,36,24,8,8,56,35],[36,24,56,30,18,35,8,8,5],by decide +kernel⟩
    · exact ⟨[10,5,3,9,6,4,8,2,7],[20,40,45,9,18,24,8,8,14,42],[40,24,42,20,18,45,14,9,8,8],by decide +kernel⟩
    · exact ⟨[7,5,10,2,8,4,6,9,3,11],[28,35,40,40,8,8,24,18,18,33,66],[40,40,66,18,18,28,35,33,24,8,8],by decide +kernel⟩
    · exact ⟨[7,5,10,2,8,4,12,6,9,3,11],[42,35,40,40,8,8,24,24,36,36,66,66],[36,36,40,40,66,66,42,35,24,24,8,8],by decide +kernel⟩
    · exact ⟨[11,3,9,6,12,8,4,10,5,7,2,13],[22,66,63,36,24,24,8,20,40,35,14,26,39],[36,24,40,66,20,63,39,35,26,22,24,14,8],by decide +kernel⟩
    · exact ⟨[11,3,9,6,12,8,4,10,5,7,14,2,13],[33,33,36,36,24,24,8,40,40,35,14,42,26,26],[36,36,42,40,40,14,35,33,33,26,26,24,24,8],by decide +kernel⟩
    · exact ⟨[11,4,8,12,6,9,3,15,10,5,7,14,2,13],[66,44,8,24,24,18,72,45,60,40,35,14,42,26,39],[60,72,42,40,66,45,44,14,39,35,26,24,24,18,8],by decide +kernel⟩
    · exact ⟨[11,7,14,2,16,8,4,12,6,9,3,15,10,5,13],[66,77,42,56,16,16,8,36,48,18,9,30,90,80,65,52],[90,48,80,36,30,56,42,66,52,77,65,16,18,16,9,8],by decide +kernel⟩
    · exact ⟨[17,3,11,7,14,2,16,8,4,12,6,9,15,10,5,13],[34,51,66,77,28,56,16,16,8,12,48,36,45,30,80,65,26],[48,80,36,30,56,66,45,28,77,65,51,34,26,16,16,12,8],by decide +kernel⟩
    · exact ⟨[17,3,11,7,14,2,16,8,4,12,6,18,9,15,10,5,13],[34,51,66,77,28,56,16,16,8,12,48,18,36,90,90,80,65,78],[90,90,48,36,80,56,78,66,28,77,65,51,34,18,16,16,12,8],by decide +kernel⟩
    · exact ⟨[17,3,11,7,14,4,16,8,12,6,18,9,15,10,5,13,2,19],[34,51,33,77,14,112,16,16,48,12,36,72,45,30,70,65,52,38,38],[72,48,36,112,30,70,45,52,77,65,51,38,38,34,33,16,16,14,12],by decide +kernel⟩
    · exact ⟨[17,3,11,7,14,4,16,8,12,6,18,9,15,10,20,5,13,2,19],[34,51,66,77,56,84,16,16,48,12,36,90,90,30,80,80,65,52,38,57],[90,90,84,80,80,36,56,66,52,77,65,57,51,38,34,48,30,16,16,12],by decide +kernel⟩
    · exact ⟨[17,3,11,7,21,14,4,16,8,12,6,18,9,15,10,20,5,13,2,19],[51,102,33,77,63,42,56,16,16,24,12,36,36,90,60,80,80,65,52,38,38],[60,90,80,80,36,42,56,102,63,52,77,65,51,38,38,33,36,16,16,24,12],by decide +kernel⟩
    · exact ⟨[17,3,13,5,20,10,15,9,18,6,12,8,16,4,14,21,7,11,22,2,19],[34,51,39,65,80,80,60,90,36,36,12,24,16,16,56,42,63,77,44,66,38,38],[60,90,80,80,36,42,66,56,63,44,77,65,51,39,38,38,34,36,16,16,24,12],by decide +kernel⟩
    · exact ⟨[19,3,13,5,20,10,15,9,18,6,12,16,8,14,21,7,11,22,4,17,2,23],[57,57,39,65,40,80,60,90,36,72,12,48,16,112,42,63,77,110,44,68,34,46,46],[60,90,72,80,112,42,110,63,44,68,77,65,57,57,46,46,39,34,40,36,48,16,12],by decide +kernel⟩
    · exact ⟨[19,3,13,5,20,10,15,9,18,6,12,24,16,8,14,21,7,11,22,4,17,2,23],[57,57,39,65,80,120,90,90,18,36,12,48,48,16,56,84,63,77,22,44,68,34,46,46],[120,90,90,84,48,80,56,63,44,68,22,77,65,57,57,46,46,39,34,48,36,18,16,12],by decide +kernel⟩
    · exact ⟨[25,15,10,20,5,11,22,6,18,9,12,24,16,8,14,21,7,13,4,17,3,19,2,23],[25,75,90,80,120,55,22,66,18,18,72,48,48,16,112,84,63,91,52,68,51,57,38,46,46],[120,72,90,84,80,112,66,75,63,68,52,22,91,57,55,51,46,46,38,25,48,48,18,16,18],by decide +kernel⟩
    · exact ⟨[25,15,10,20,5,17,3,19,4,22,11,7,21,14,8,16,24,12,9,18,6,13,26,2,23],[25,75,90,80,120,85,51,57,76,44,22,77,63,84,112,16,48,48,72,18,18,78,26,26,46,46],[120,72,90,84,80,112,78,75,63,44,76,26,26,22,85,77,57,51,46,46,25,48,48,18,16,18],by decide +kernel⟩
    · exact ⟨[25,15,10,20,5,17,3,19,4,22,11,7,21,14,8,16,24,12,9,27,18,6,13,26,2,23],[50,75,120,20,80,85,51,57,76,44,110,77,63,84,112,16,48,48,72,27,54,18,78,26,26,46,23],[120,72,84,80,112,54,110,78,75,63,50,44,76,27,26,26,85,77,57,51,46,23,48,20,48,16,18],by decide +kernel⟩
    · exact ⟨[25,15,10,20,5,17,3,19,4,22,11,7,21,14,28,8,16,24,12,9,27,18,6,13,26,2,23],[50,75,120,20,80,85,51,57,76,44,110,77,63,84,28,112,16,48,48,72,27,54,18,78,26,26,46,23],[120,84,72,112,80,54,110,78,28,75,63,50,44,76,27,26,26,85,77,57,51,46,23,48,20,48,16,18],by decide +kernel⟩
    · exact ⟨[29,2,19,5,25,10,20,15,9,27,18,6,12,24,16,8,22,11,13,26,4,28,14,21,7,17,3,23],[29,58,38,95,25,50,80,120,45,54,54,18,12,48,48,16,88,66,143,52,52,28,28,84,126,119,51,69,161],[120,84,126,48,80,54,54,88,66,28,52,52,50,45,161,143,119,95,69,58,51,38,25,29,28,48,18,16,12],by decide +kernel⟩
    · exact ⟨[29,2,19,5,25,10,20,15,30,6,18,27,9,12,24,16,8,22,11,13,26,4,28,14,21,7,17,3,23],[29,58,38,95,75,100,40,60,30,90,18,54,54,36,48,48,16,88,110,143,26,52,28,56,42,63,119,51,69,115],[60,90,48,48,100,56,54,54,42,110,88,28,75,63,52,26,143,119,115,95,69,58,51,38,29,40,30,18,16,36],by decide +kernel⟩
    · exact ⟨[29,3,19,5,25,15,30,10,20,12,24,16,8,28,14,21,7,17,9,27,18,6,22,11,13,26,4,23,2,31],[29,87,57,95,50,75,30,120,80,120,48,48,16,112,28,84,63,119,153,54,54,18,66,110,143,26,52,92,46,62,31],[120,120,84,112,80,54,54,110,66,28,75,63,52,50,153,92,26,143,119,95,87,62,57,46,31,29,48,48,30,18,16],by decide +kernel⟩
    · exact ⟨[31,2,23,4,32,16,8,28,14,21,7,17,9,27,18,12,24,6,26,13,11,22,10,20,30,15,25,5,19,3,29],[31,62,46,92,32,32,16,112,28,126,105,119,153,27,54,216,24,48,78,26,143,44,110,20,60,120,75,50,95,57,87,29],[120,216,60,126,112,54,110,105,78,32,32,28,75,50,44,153,92,26,143,119,95,87,62,57,46,31,29,27,48,20,24,16],by decide +kernel⟩
    · exact ⟨[31,2,23,5,25,15,30,10,20,12,24,6,18,27,9,33,22,11,17,13,26,4,32,16,8,28,14,21,7,19,3,29],[31,62,46,115,50,150,30,30,40,60,24,96,72,54,27,99,66,44,187,221,130,52,32,32,16,112,28,42,105,133,57,87,29],[60,96,72,150,112,66,54,42,40,130,105,32,28,99,52,50,44,27,221,187,133,115,87,62,57,46,31,29,30,32,30,24,16],by decide +kernel⟩
    · exact ⟨[31,2,34,17,13,26,4,32,16,8,28,14,21,7,19,11,22,33,9,27,18,6,24,12,20,10,30,15,25,5,23,3,29],[31,62,34,34,221,130,52,32,32,16,112,28,42,105,133,209,44,66,99,27,54,72,24,96,60,40,30,30,150,50,115,69,87,29],[60,96,72,150,112,66,54,42,40,130,105,32,28,99,52,50,44,34,34,27,221,209,133,115,87,69,62,31,29,30,32,30,24,16],by decide +kernel⟩
    · exact ⟨[31,2,34,17,13,26,4,32,16,8,28,14,21,35,7,19,11,22,33,9,27,18,6,24,12,20,10,30,15,25,5,23,3,29],[31,62,34,34,221,130,52,32,32,16,112,28,42,105,35,133,209,44,66,99,27,54,72,24,96,60,40,30,30,150,50,115,69,87,29],[60,96,72,150,112,105,66,54,42,40,130,32,28,99,52,50,44,35,34,34,27,221,209,133,115,87,69,62,31,29,30,32,24,30,16],by decide +kernel⟩
    · exact ⟨[31,2,34,17,13,26,6,19,7,35,21,14,28,4,32,16,8,24,12,36,18,27,9,33,11,22,10,20,30,15,25,5,23,3,29],[31,62,34,34,221,26,78,114,133,35,105,84,28,28,32,32,16,24,48,72,72,54,108,99,99,44,110,80,120,30,150,25,115,69,87,29],[120,72,108,84,150,80,105,54,110,78,32,32,28,28,114,99,99,44,35,34,34,26,221,133,115,87,69,62,25,31,29,72,48,30,24,16],by decide +kernel⟩
    · exact ⟨[31,3,23,5,25,15,30,20,10,26,13,17,34,6,36,18,27,9,33,22,11,19,7,35,21,14,28,12,24,8,16,32,4,29,2,37],[31,93,69,115,175,150,30,60,80,130,26,221,34,102,72,72,54,27,99,66,44,209,133,70,105,42,28,84,24,48,16,32,32,116,58,74,37],[72,72,60,84,150,80,105,70,66,54,130,102,32,32,28,175,99,44,116,34,27,26,221,209,133,115,93,74,69,58,37,31,42,48,30,24,16],by decide +kernel⟩
    · exact ⟨[31,3,23,7,35,21,14,28,12,24,8,16,32,4,38,19,11,22,33,9,27,18,36,6,34,17,13,26,10,20,30,15,25,5,29,2,37],[31,93,69,161,70,105,42,28,84,24,48,16,32,32,76,38,209,44,66,99,27,54,72,72,102,34,221,26,130,80,60,30,150,175,145,58,74,37],[72,72,60,84,150,80,105,70,66,54,130,102,32,32,28,175,99,76,44,38,34,27,26,221,209,161,145,93,74,69,58,37,31,42,48,30,24,16],by decide +kernel⟩
    · exact ⟨[31,3,23,7,35,21,14,28,12,24,8,16,32,4,38,19,11,22,33,9,27,18,36,6,34,17,13,39,26,10,20,30,15,25,5,29,2,37],[31,93,69,161,70,105,42,28,84,24,48,16,32,32,76,38,209,44,66,99,27,54,72,72,102,34,221,39,78,130,80,60,30,150,175,145,58,74,37],[72,72,60,84,150,80,105,78,70,66,54,130,102,32,32,28,175,99,76,44,39,38,34,27,221,209,161,145,93,74,69,58,37,31,42,48,30,24,16],by decide +kernel⟩
    · exact ⟨[31,3,23,11,22,33,9,27,18,36,12,24,8,16,32,4,34,17,13,26,39,6,38,19,7,28,14,21,35,10,40,20,30,15,25,5,29,2,37],[31,93,69,253,44,66,99,27,54,72,72,24,48,16,32,32,68,34,221,52,78,78,114,38,133,56,112,42,105,70,160,160,60,60,75,25,145,58,74,37],[72,72,60,60,160,160,112,105,78,78,70,66,56,54,42,114,99,75,68,52,44,38,34,27,253,221,145,133,93,74,69,58,25,37,31,32,32,48,24,16],by decide +kernel⟩
    · exact ⟨[37,3,29,11,22,33,9,27,18,36,12,24,8,16,32,4,38,19,17,34,6,39,26,13,23,7,28,14,21,35,10,40,20,30,15,25,5,31,2,41],[37,111,87,319,44,66,99,27,54,72,72,24,48,16,32,32,76,38,323,34,102,78,78,52,299,161,56,112,42,105,70,160,160,60,60,75,25,155,62,82,41],[72,72,60,60,160,160,112,105,78,78,70,66,56,54,42,102,99,76,75,52,44,38,34,27,323,319,299,161,155,111,87,82,62,25,41,37,32,32,48,24,16],by decide +kernel⟩
    · exact ⟨[37,3,29,11,22,33,9,27,18,36,12,24,8,16,32,4,38,19,17,34,6,39,26,13,23,7,28,14,42,21,35,10,40,20,30,15,25,5,31,2,41],[37,111,87,319,44,66,99,27,54,72,72,24,48,16,32,32,76,38,323,34,102,78,78,52,299,161,56,112,42,42,105,70,160,160,60,60,75,25,155,62,82,41],[72,72,60,60,160,160,112,42,42,105,78,78,70,66,56,54,102,99,76,75,52,44,38,34,27,323,319,299,161,155,111,87,82,62,25,41,37,32,32,48,24,16],by decide +kernel⟩
    · exact ⟨[41,3,31,5,29,7,28,14,42,21,35,10,25,15,30,20,40,8,32,16,24,12,36,18,27,9,33,22,11,23,13,26,39,6,34,17,19,38,4,37,2,43],[41,123,93,155,145,203,56,56,42,126,105,70,50,150,30,60,80,160,32,32,96,24,72,108,54,27,99,66,44,253,299,26,78,78,102,34,323,38,76,148,74,86,43],[72,60,160,126,108,96,150,80,42,105,78,78,70,66,56,56,54,102,99,76,50,44,148,38,34,26,323,299,253,203,155,145,123,93,86,74,43,41,32,27,32,30,24],by decide +kernel⟩
    · exact ⟨[41,3,31,5,29,7,28,14,42,21,35,10,25,15,30,20,40,8,32,16,24,12,36,18,27,9,33,22,44,11,23,13,26,39,6,34,17,19,38,4,37,2,43],[41,123,93,155,145,203,56,56,42,126,105,70,50,150,30,60,80,160,32,32,96,24,72,108,54,27,99,66,44,44,253,299,26,78,78,102,34,323,38,76,148,74,86,43],[72,60,160,126,108,96,150,80,42,105,78,78,70,66,56,56,54,102,44,44,99,76,50,148,38,34,26,323,299,253,203,155,145,123,93,86,74,43,41,27,32,32,30,24],by decide +kernel⟩
    · exact ⟨[41,3,31,5,29,7,28,14,42,21,35,10,25,15,45,30,20,40,8,32,16,24,12,36,18,27,9,33,22,44,11,23,13,26,39,6,34,17,19,38,4,37,2,43],[41,123,93,155,145,203,28,56,42,84,105,70,100,75,45,90,120,40,80,32,32,48,24,36,72,108,27,99,66,44,44,253,299,182,78,78,102,34,323,38,76,148,74,86,43],[120,90,84,72,108,80,42,105,100,78,78,70,66,56,182,102,45,44,44,32,32,99,76,75,148,38,34,27,323,299,253,203,155,145,123,93,86,74,43,41,28,48,40,36,24],by decide +kernel⟩
    · exact ⟨[41,3,37,5,29,11,44,22,33,9,27,18,36,12,24,16,32,8,40,20,30,45,15,25,10,35,21,42,14,28,7,31,4,38,19,17,34,6,39,26,13,23,46,2,43],[41,123,111,185,145,319,44,44,66,99,27,108,36,72,24,48,32,32,40,80,120,90,45,75,100,70,105,42,84,28,56,217,124,76,38,323,34,102,78,78,182,299,46,46,86,43],[120,90,84,72,108,80,42,105,100,78,78,70,66,56,182,102,45,44,44,32,32,99,76,75,124,46,46,38,34,27,323,319,299,217,185,145,123,111,86,43,41,28,48,40,36,24],by decide +kernel⟩
    · exact ⟨[43,3,37,7,28,14,42,21,35,10,25,15,45,30,20,40,16,32,8,26,39,13,29,17,34,4,46,23,19,38,6,24,12,36,18,27,9,33,22,44,11,31,5,41,2,47],[43,129,111,259,28,28,42,42,105,70,100,75,135,90,120,40,80,32,32,104,78,117,377,493,34,68,92,46,437,38,114,24,96,72,108,54,27,99,66,44,44,341,155,205,82,94,47],[120,90,72,108,96,80,42,42,135,105,100,78,70,66,114,104,44,44,32,28,28,117,99,92,75,68,46,38,34,493,437,377,341,259,205,155,129,111,94,82,47,43,27,40,32,54,24],by decide +kernel⟩
end Sun

/-! ## From multisets to the recurrence for partitions with a bound on their parts -/

namespace Sun
open OMA.S_mo_479342

theorem sumShift (s : Multiset ℕ) :
    (s.map Nat.succ).sum = s.sum + s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.card_cons]; omega

theorem partBound (s : Multiset ℕ) (hp : ∀ x ∈ s, 0 < x) :
    s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hx := hp a (by simp)
    have hy := ih (fun x h => hp x (by simp [h]))
    simp only [Multiset.card_cons, Multiset.sum_cons]
    omega

theorem pnkZero (m k : ℕ) (h : m < k) : pnk m k = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro a _ hcard
  have hb := partBound a.parts (fun _ hx => a.parts_pos hx)
  rw [a.parts_sum, hcard] at hb
  omega

theorem coeffExact (m j : ℕ) :
    (pPoly m).coeff j = (pnk m (j+1) : ℤ) := by
  unfold pPoly
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hm : j + 1 ≤ m
  · rw [Finset.sum_eq_single (j+1)]
    · simp
    · intro k hk hne
      have hk' := (Finset.mem_Icc.mp hk).1
      exact if_neg (by omega)
    · simp [hm]
  · rw [pnkZero m (j+1) (by omega), Nat.cast_zero]
    apply Finset.sum_eq_zero
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    exact if_neg (by omega)

def s (m i : ℕ) : ℤ := pnk (m-1) (i+1)

def g (m i : ℕ) : ℤ := (pnk m (i+1) : ℤ) - pnk (m-1) (i+1)

def h (m i : ℕ) : ℤ := (pnk (m+1) (i+1) : ℤ) - 2 * pnk m (i+1) + pnk (m-1) (i+1)

theorem differenceIdentity (m i : ℕ) :
    (pPoly m ^ 2 - pPoly (m-1) * pPoly (m+1)).coeff i =
      ∑ r ∈ Finset.HasAntidiagonal.antidiagonal i,
        (g m r.1 * g m r.2 - s m r.1 * h m r.2) := by
  have aux : pPoly m ^ 2 - pPoly (m-1) * pPoly (m+1) =
      (pPoly m - pPoly (m-1)) ^ 2 -
      pPoly (m-1) * (pPoly (m+1) - 2 * pPoly m + pPoly (m-1)) := by ring
  rw [aux, Polynomial.coeff_sub, sq, Polynomial.coeff_mul, Polynomial.coeff_mul,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  simp only [two_mul, Polynomial.coeff_add, Polynomial.coeff_sub, coeffExact, g, s, h]

theorem splitParts (m k : ℕ) :
    pnk (m+k+1) (k+1) = pnk (m+k) k + pnk m (k+1) := by
  let addOne (a : Nat.Partition (m+k)) : Nat.Partition (m+k+1) :=
    ⟨1 ::ₘ a.parts, by
      intro j hj
      rcases Multiset.mem_cons.mp hj with rfl | hj
      · exact Nat.one_pos
      · exact a.parts_pos hj,
      by rw [Multiset.sum_cons, a.parts_sum]; omega⟩
  let up (a : Nat.Partition m) (ha : a.parts.card = k+1) : Nat.Partition (m+k+1) :=
    ⟨a.parts.map Nat.succ, by
      intro j hj
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hj
      exact Nat.succ_pos _,
      by rw [sumShift, a.parts_sum, ha]; omega⟩
  unfold pnk
  rw [← Finset.card_filter_add_card_filter_not (fun a : Nat.Partition (m+k+1) => 1 ∈ a.parts)]
  congr 1
  · symm
    apply Finset.card_bij (fun a _ => addOne a)
    · intro a ha
      have h := (Finset.mem_filter.mp ha).2
      simp [addOne, h]
    · intro a _ b _ h
      apply Nat.Partition.ext
      exact (Multiset.cons_inj_right 1).mp (congrArg Nat.Partition.parts h)
    · intro b hb
      obtain ⟨hc, h1⟩ := Finset.mem_filter.mp hb
      have hcard := (Finset.mem_filter.mp hc).2
      have he := Multiset.cons_erase h1
      have hsum := congrArg Multiset.sum he
      rw [Multiset.sum_cons, b.parts_sum] at hsum
      have hsize := congrArg Multiset.card he
      rw [Multiset.card_cons, hcard] at hsize
      let a : Nat.Partition (m+k) :=
        ⟨b.parts.erase 1, fun h => b.parts_pos (Multiset.mem_of_mem_erase h), by omega⟩
      refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Nat.Partition.ext he⟩
      exact Nat.succ.inj hsize
  · symm
    apply Finset.card_bij (fun a ha => up a (Finset.mem_filter.mp ha).2)
    · intro a ha
      have h := (Finset.mem_filter.mp ha).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · exact (Multiset.card_map _ _).trans h
      · intro hm
        obtain ⟨i, hi, he⟩ := Multiset.mem_map.mp hm
        have := a.parts_pos hi
        omega
    · intro a _ b _ h
      apply Nat.Partition.ext
      exact Multiset.map_injective Nat.succ_injective (congrArg Nat.Partition.parts h)
    · intro b hb
      obtain ⟨hc, h1⟩ := Finset.mem_filter.mp hb
      have hcard := (Finset.mem_filter.mp hc).2
      let w := b.parts.map Nat.pred
      have hw : w.map Nat.succ = b.parts := by
        unfold w
        rw [Multiset.map_map]
        refine (Multiset.map_congr rfl ?_).trans (Multiset.map_id' _)
        intro x hx
        exact Nat.succ_pred_eq_of_pos (b.parts_pos hx)
      have hsize : w.card = k+1 := (Multiset.card_map _ _).trans hcard
      have hsum := congrArg Multiset.sum hw
      rw [sumShift, b.parts_sum, hsize] at hsum
      let a : Nat.Partition m := ⟨w, by
        intro i hi
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hi
        have := b.parts_pos hx
        have hn : x ≠ 1 := by rintro rfl; exact h1 hx
        rw [Nat.pred_eq_sub_one]
        omega, by omega⟩
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsize⟩, Nat.Partition.ext hw⟩
end Sun

namespace Sun
open OMA.S_mo_479342

lemma emptyCount : pnk 0 0 = 1 := by
  unfold pnk
  simp [Nat.Partition.partition_zero_parts]

lemma lengthZero (m : ℕ) : pnk (m+1) 0 = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro p _ hp
  have he := Multiset.card_eq_zero.mp hp
  have hs := p.parts_sum
  rw [he, Multiset.sum_zero] at hs
  omega

lemma onePart (n : ℕ) : pnk (n+1) 1 = 1 := by
  induction n with
  | zero =>
    have hx := splitParts 0 0
    simp only [Nat.add_zero] at hx
    rw [hx, emptyCount, pnkZero 0 1 (by omega)]
  | succ n ih =>
    have hx := splitParts (n+1) 0
    simp only [Nat.add_zero] at hx
    rw [hx, lengthZero, ih, zero_add]

lemma twoParts (m : ℕ) : pnk m 2 = m/2 := by
  induction m using Nat.twoStepInduction with
  | zero => exact pnkZero 0 2 (by omega)
  | one => exact pnkZero 1 2 (by omega)
  | more n ih _ =>
    have hx := splitParts n 1
    rw [onePart, ih] at hx
    change pnk (n+2) 2 = 1 + n/2 at hx
    omega

lemma pnkStep (m k : ℕ) :
    pnk (m+1) (k+1) = pnk m k + pnk (m-k) (k+1) := by
  by_cases hk : k ≤ m
  · have hx := splitParts (m-k) k
    rw [Nat.sub_add_cancel hk] at hx
    exact hx
  · rw [pnkZero _ _ (by omega), pnkZero m k (by omega), pnkZero (m-k) (k+1) (by omega)]

lemma monoParts (m k : ℕ) : pnk m (k+1) ≤ pnk (m+1) (k+1) := by
  induction m using Nat.strong_induction_on generalizing k with
  | h m ih =>
    by_cases h : m < k+1
    · rw [pnkZero m _ h]
      omega
    cases k with
    | zero =>
      obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
      rw [onePart u, onePart]
    | succ k =>
      obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
      rw [pnkStep u (k+1), pnkStep (u+1) (k+1)]
      have hi := ih u (by omega) k
      have hj := ih (u-(k+1)) (by omega) (k+1)
      rw [show u+1-(k+1) = u-(k+1)+1 by omega]
      exact Nat.add_le_add hi hj

lemma hStep (m k : ℕ) (hm : 1 ≤ m) :
    h (m+(k+2)) (k+1) = h m (k+1) + h (m+(k+1)) k := by
  have a := splitParts (m+1) (k+1)
  have b := splitParts m (k+1)
  have c := splitParts (m-1) (k+1)
  simp only [h]
  rw [show m+(k+2)+1 = m+1+(k+1)+1 by omega,
      show m+(k+2)-1 = m-1+(k+1)+1 by omega,
      show m+(k+2) = m+(k+1)+1 by omega,
      show m+1+(k+1) = m+(k+1)+1 by omega] at *
  rw [show m+(k+1)-1 = m-1+(k+1) by omega]
  omega

lemma hThreePeriod (m : ℕ) (hm : 1 ≤ m) :
    h (m+6) 2 = h m 2 := by
  have ha : h (m+3) 2 = h m 2 + h (m+2) 1 := hStep m 1 hm
  have hb : h (m+6) 2 = h (m+3) 2 + h (m+5) 1 := hStep (m+3) 1 (by omega)
  have hc : h (m+2) 1 + h (m+5) 1 = 0 := by
    simp only [h, show (1:ℕ)+1=2 by rfl, twoParts]
    omega
  omega

lemma hThreeSmall (m : ℕ) (hm : 1 ≤ m) (hu : m ≤ 6) :
    h m 2 ≤ 1 ∧ (m%2=1 → h m 2 ≤ 0) := by
  have t (r : ℕ) : pnk (r+3) 3 = (r+2)/2 + pnk r 3 := by
    have h' := splitParts r 2
    rw [twoParts] at h'
    exact h'
  have a : pnk 0 3 = 0 := pnkZero _ _ (by omega)
  have b : pnk 1 3 = 0 := pnkZero _ _ (by omega)
  have c : pnk 2 3 = 0 := pnkZero _ _ (by omega)
  have d : pnk 3 3 = 1 := by simpa [a] using t 0
  have e : pnk 4 3 = 1 := by simpa [b] using t 1
  have f : pnk 5 3 = 2 := by simpa [c] using t 2
  have g' : pnk 6 3 = 3 := by simpa [d] using t 3
  have i : pnk 7 3 = 4 := by simpa [e] using t 4
  interval_cases m <;> norm_num [h,a,b,c,d,e,f,g',i]

lemma hThree (m : ℕ) (hm : 1 ≤ m) :
    h m 2 ≤ 1 ∧ (m%2=1 → h m 2 ≤ 0) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hu : m ≤ 6
    · exact hThreeSmall m hm hu
    · have ht := ih (m-6) (by omega) (by omega)
      have he := hThreePeriod (m-6) (by omega)
      rw [Nat.sub_add_cancel (by omega : 6 ≤ m)] at he
      rw [he]
      exact ⟨ht.1, fun hm' => ht.2 (by omega)⟩
end Sun

namespace Sun
open OMA.S_mo_479342

def coreCount (s j : ℕ) : ℤ := pnk (s - j) j

lemma coreFormula (m j : ℕ) :
    (pnk (m+1) (j+1) : ℤ) - pnk m j = coreCount (m+1) (j+1) := by
  simp only [coreCount, Nat.add_sub_add_right, pnkStep m j]
  omega

lemma trimIdentity (m i : ℕ) (hm : 2 ≤ m) :
    (pPoly m ^ 2 - pPoly (m-1) * pPoly (m+1)).coeff i =
    ∑ j ∈ Finset.range (i+1),
       (coreCount m (j+1) * (pnk m (i-j+1) : ℤ) -
        coreCount (m+1) (j+1) * (pnk (m-1) (i-j+1) : ℤ)) := by
  have aux : pPoly m ^ 2 - pPoly (m-1) * pPoly (m+1) =
       (pPoly m - Polynomial.X * pPoly (m-1)) * pPoly m -
       (pPoly (m+1) - Polynomial.X * pPoly m) * pPoly (m-1) := by ring
  rw [aux, Polynomial.coeff_sub, Polynomial.coeff_mul, Polynomial.coeff_mul,
    ← Finset.sum_sub_distrib, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro j _
  have hx (s k : ℕ) (hs : 1 ≤ s) :
      (pPoly (s+1) - Polynomial.X * pPoly s).coeff k = coreCount (s+1) (k+1) := by
    rw [Polynomial.coeff_sub, coeffExact, ← coreFormula]
    cases k with
    | zero =>
      obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
      simp [lengthZero]
    | succ k => rw [Polynomial.coeff_X_mul, coeffExact]
  have hx' : (pPoly m - Polynomial.X * pPoly (m-1)).coeff j = coreCount m (j+1) := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ m by omega)] using hx (m-1) j (by omega)
  rw [hx', hx m j (by omega), coeffExact, coeffExact]

lemma coreNonneg (s j : ℕ) : 0 ≤ coreCount s j := by
  unfold coreCount
  exact Int.natCast_nonneg _

lemma coreDecreasing (m j : ℕ) (hj : 1 ≤ j) (hm : m ≤ 3*j+1) :
    coreCount (m+1) (j+1) ≤ coreCount m j := by
  simp only [coreCount, Nat.add_sub_add_right, Int.ofNat_le]
  by_cases he : m ≤ j
  · rw [pnkZero (m-j) (j+1) (by omega)]
    omega
  obtain ⟨s,hs⟩ : ∃ s, m-j = s+1 := ⟨m-j-1, by omega⟩
  rw [hs, pnkStep s j, pnkZero (s-j) (j+1) (by omega), add_zero]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  exact monoParts s k

lemma shiftBound (i : ℕ) (t : ℕ → ℤ) (ht : t 0 = 0) (hu : 0 ≤ t (i+1)) :
    (∑ j ∈ Finset.range (i+1), t j) ≤ ∑ j ∈ Finset.range (i+1), t (j+1) := by
  have u := Finset.sum_range_succ' t (i+1)
  have v := Finset.sum_range_succ t (i+1)
  omega

theorem highVia (m i : ℕ) (hm : 2 ≤ m) (hi : m < i+2)
    (dec : ∀ j : ℕ, 1 ≤ j → i+2 ≤ m+j →
     coreCount (m+1) (j+1) ≤ coreCount m j) :
    0 ≤ (pPoly m ^ 2 - pPoly (m-1) * pPoly (m+1)).coeff i := by
  rw [trimIdentity m i hm, Finset.sum_sub_distrib, sub_nonneg]
  let t (j : ℕ) := coreCount m j * (pnk m (i+2-j) : ℤ)
  have zero : t 0 = 0 := by simp [t,pnkZero m (i+2) hi]
  have pos : 0 ≤ t (i+1) := mul_nonneg (coreNonneg _ _) (Int.natCast_nonneg _)
  refine le_trans ?_ (le_trans (shiftBound i t zero pos) (le_of_eq ?_))
  · apply Finset.sum_le_sum
    intro j hj
    have hji := Finset.mem_range.mp hj
    dsimp only [t]
    by_cases h : i+2 ≤ m+j
    · have hj' := dec j (by omega) h
      have hpn : (pnk (m-1) (i-j+1) : ℤ) ≤ pnk m (i+2-j) := by
        rw [show i+2-j=i-j+1+1 by omega]
        have hh := pnkStep (m-1) (i-j+1)
        rw [Nat.sub_add_cancel (show 1 ≤ m by omega)] at hh
        omega
      exact mul_le_mul hj' hpn (Int.natCast_nonneg _) (coreNonneg _ _)
    · rw [pnkZero (m-1) (i-j+1) (by omega), Int.ofNat_zero, mul_zero]
      exact mul_nonneg (coreNonneg _ _) (Int.natCast_nonneg _)
  · apply Finset.sum_congr rfl
    intro j hj
    have hji := Finset.mem_range.mp hj
    dsimp only [t]
    rw [show i+2-(j+1) = i-j+1 by omega]
end Sun

/-! ## Finite products and coefficient extraction on the circle -/

namespace Sun
open OMA.S_mo_479342

def cap (k b : ℕ) : ℕ := pnk (b+k) k

@[simp] lemma capZero (b : ℕ) : cap 0 b = if b = 0 then 1 else 0 := by
  cases b <;> simp [cap,emptyCount,lengthZero]

lemma capStep (k b : ℕ) : cap (k+1) b = cap k b +
    if k+1 ≤ b then cap (k+1) (b-(k+1)) else 0 := by
  unfold cap
  rw [← Nat.add_assoc,splitParts]
  split
  · rw [Nat.sub_add_cancel (by omega)]
  · rw [pnkZero b (k+1) (by omega)]

@[simp] lemma capEmpty (k : ℕ) : cap k 0 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => simp [capStep,ih]

lemma capMono (k b : ℕ) (hk : 1 ≤ k) : cap k b ≤ cap k (b+1) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  unfold cap
  rw [show b+1+(l+1) = b+(l+1)+1 by omega]
  exact monoParts _ _

def gap (k b : ℕ) := cap k b - if b=0 then 0 else cap k (b-1)

@[simp] lemma gapEmpty (k : ℕ) : gap k 0 = 1 := by simp [gap]

lemma gapStep (k b : ℕ) (hk : 1 ≤ k) : gap (k+1) b = gap k b +
    if k+1 ≤ b then gap (k+1) (b-(k+1)) else 0 := by
  cases b with
  | zero => simp
  | succ b =>
    have ha := capMono k b hk
    have hu := capStep k (b+1)
    have hv := capStep k b
    by_cases hb : k+1 ≤ b
    · have hw := capMono (k+1) (b-(k+1)) (by omega)
      rw [show b-(k+1)+1=b+1-(k+1) by omega] at hw
      simp only [gap,if_neg (show b+1 ≠ 0 by omega), Nat.add_sub_cancel,
        if_pos hb, if_pos (show k+1 ≤ b+1 by omega),
        if_neg (show b+1-(k+1) ≠ 0 by omega),
        show b+1-(k+1)-1=b-(k+1) by omega] at *
      omega
    · by_cases he : b = k
      · subst b
        rw [if_neg hb] at hv
        rw [if_pos le_rfl, Nat.sub_self, capEmpty] at hu
        rw [if_pos le_rfl, Nat.sub_self, gapEmpty]
        simp only [gap, Nat.succ_ne_zero, Nat.add_sub_cancel, ↓reduceIte]
        omega
      · simp only [gap,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,
          if_neg hb,if_neg (show ¬k+1 ≤ b+1 by omega)] at *
        omega

lemma gapTwo (r : ℕ) : 1 ≤ gap 2 (2*r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 = 1+1 by rfl, gapStep 1 _ (by omega), if_pos (by omega),
        show (1+1)*(r+1)-(1+1) = 2*r by omega]
    exact le_trans ih (Nat.le_add_left _ _)

def box : ℕ → ℕ → ℕ → ℕ
  | 0, _, b => if b=0 then 1 else 0
  | _+1, 0, b => if b=0 then 1 else 0
  | k+1, h+1, b => box k (h+1) b +
      if k+1 ≤ b then box (k+1) h (b-(k+1)) else 0
termination_by k h _b => k+h

@[simp] lemma boxLeft (h b : ℕ) : box 0 h b = if b=0 then 1 else 0 := by rw [box]

@[simp] lemma boxRight (k b : ℕ) : box k 0 b = if b=0 then 1 else 0 := by
  cases k <;> rw [box]

lemma boxOne (h b : ℕ) : box 1 h b = if b ≤ h then 1 else 0 := by
  induction h generalizing b with
  | zero => simp
  | succ h ih =>
    rw [box,boxLeft]
    cases b with
    | zero => simp
    | succ b => simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_le_succ_iff,
                    Nat.zero_le, Nat.add_sub_cancel, ih, zero_add]

lemma boxOne' (k b : ℕ) : box k 1 b = if b ≤ k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [box,ih,boxRight]
    split_ifs <;> omega

lemma boxStep (k h b : ℕ) : box (k+1) (h+1) b = box k (h+1) b +
    if k+1 ≤ b then box (k+1) h (b-(k+1)) else 0 := by rw [box]

lemma boxOther (k h b : ℕ) : box (k+1) (h+1) b = box (k+1) h b +
    if h+1 ≤ b then box k (h+1) (b-(h+1)) else 0 := by
  induction k generalizing h b with
  | zero =>
    rw [boxOne,boxOne,boxLeft]
    split_ifs <;> omega
  | succ k ihk =>
    induction h generalizing b with
    | zero =>
      rw [boxOne',boxRight,boxOne']
      split_ifs <;> omega
    | succ h ihh =>
      rw [boxStep,boxStep (k+1) h b,ihk (h+1) b,ihh (b-(k+1+1)),
          boxStep k (h+1) (b-(h+1+1)),
          show b-(k+1+1)-(h+1) = b-(h+1+1)-(k+1) by omega]
      split_ifs <;> omega

lemma boxCap (k h b : ℕ) (hk : b ≤ k) : box k h b = cap h b := by
  induction k generalizing h b with
  | zero => rw [show b = 0 by omega]; simp
  | succ k ih =>
    induction h generalizing b with
    | zero => simp
    | succ h ihh =>
      rw [boxOther,capStep h b]
      rw [ihh b hk]
      split
      · rw [ih _ _ (by omega)]
      · rfl

lemma boxGap (k h b : ℕ) : box k h b ≤ gap (k+2) (b+2*h) := by
  induction k generalizing h b with
  | zero =>
    rw [boxLeft]
    split
    · subst b
      simpa using gapTwo h
    · omega
  | succ k ihk =>
    induction h generalizing b with
    | zero =>
      rw [boxRight]
      split
      · subst b; simp
      · omega
    | succ h ihh =>
      rw [boxStep,show k+1+2 = k+2+1 by omega, gapStep (k+2) _ (by omega)]
      apply Nat.add_le_add (ihk _ _)
      by_cases hb : k+1 ≤ b
      · rw [if_pos hb, if_pos (by omega),
           show b+2*(h+1)-(k+2+1) = b-(k+1)+2*h by omega]
        exact ihh _
      · rw [if_neg hb]; omega

lemma capGap (k h b : ℕ) (hk : b ≤ k) : cap h b ≤ gap (k+2) (b+2*h) := by
  rw [← boxCap k h b hk]
  exact boxGap _ _ _

lemma capOne (w : ℕ) : cap 1 w = 1 := onePart _

lemma peelCap (k w r : ℕ) (hw : w ≤ k) (hr : 1 ≤ r) (hrk : r < k) :
    cap r w + gap (k+1-r) (w+k+2) ≤ gap k (w+k+2) + 1 := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hz : r=0
    · subst r
      simp [capOne, Nat.add_comm]
    · have a := ih (by omega) (by omega)
      rw [capStep r w,show k+1-(r+1)=k-r by omega]
      rw [show k+1-r = k-r+1 by omega, gapStep (k-r) _ (by omega), if_pos (by omega)] at a
      by_cases h : r+1 ≤ w
      · rw [if_pos h]
        have t := capGap (k-r-1) (r+1) (w-(r+1)) (by omega)
        rw [show k-r-1+2=k-r+1 by omega,
            show w-(r+1)+2*(r+1)=w+k+2-(k-r+1) by omega] at t
        omega
      · rw [if_neg h]
        omega

lemma noOnesDom (k w : ℕ) (hk : 2 ≤ k) (hw : w < k) (he : Even (w+k+2)) :
    cap (k+1) w ≤ gap k (w+k+2) := by
  have h := peelCap k w (k-1) (by omega) (by omega) (by omega)
  rw [show k+1-(k-1)=2 by omega] at h
  obtain ⟨r,hr⟩ := he
  have hu : 1 ≤ gap 2 (w+k+2) := by
    rw [hr, ← two_mul]
    exact gapTwo _
  rw [capStep k w, if_neg (by omega), add_zero]
  have t := capStep (k-1) w
  rw [show k-1+1=k by omega, if_neg (by omega), add_zero] at t
  omega

lemma coreQuarter (m j : ℕ) (he : Even m) (hj : 1 ≤ j) (hm : m ≤ 4*j+1) :
    coreCount (m+1) (j+1) ≤ coreCount m j := by
  by_cases h : m ≤ 3*j+1
  · exact coreDecreasing m j hj h
  let w := m-3*j-2
  have hw : w < j := by dsimp [w]; omega
  have h1 : w+j+2 + j = m-j := by dsimp [w]; omega
  have h2 : w+j+1 = m-j-j-1 := by dsimp [w]; omega
  have hpar : Even (w+j+2) := by
    obtain ⟨u,hu⟩ := he
    exact ⟨u-j,by dsimp [w]; omega⟩
  have t := noOnesDom j w (by obtain ⟨u,hu⟩ := he; omega) hw hpar
  rw [gap, if_neg (by omega)] at t
  have xv : cap j (w+j+2-1) ≤ cap j (w+j+2) := by
    simpa using capMono j (w+j+1) hj
  have eq : cap (j+1) (w+j+2-1) = cap j (w+j+2-1) + cap (j+1) w := by
    rw [capStep j (w+j+2-1),if_pos (by omega),
        show w+j+2-1-(j+1)=w by omega]
  have fin : cap (j+1) (w+j+2-1) ≤ cap j (w+j+2) := by omega
  unfold cap at fin
  rw [h1, show w+j+2-1+(j+1)=m-j by omega] at fin
  simpa only [coreCount,Nat.add_sub_add_right, Int.ofNat_le] using fin

theorem highFiveQuarters (n i : ℕ) (hn : 1 ≤ n) (hi : 5*(2*n) ≤ 4*(i+2)+1) :
    0 ≤ (pPoly (2*n) ^ 2 - pPoly (2*n-1) * pPoly (2*n+1)).coeff i := by
  apply highVia (2*n) i (by omega) (by omega)
  intro j hj hu
  exact coreQuarter (2*n) j ⟨n, by omega⟩ hj (by omega)
end Sun

namespace Sun.Spectrum
open Finset Polynomial OMA.S_mo_479342

noncomputable def gen (k : ℕ) : ℤ[X][X] := C (X : ℤ[X]) * X^k

noncomputable def finiteH (M : ℕ) : ℕ → ℤ[X][X]
  | 0 => 1
  | k+1 => finiteH M k * ∑ a ∈ range (M+1), (gen (k+1)) ^ a

lemma unit_coeff (p : ℤ[X][X]) (k s : ℕ) :
    (p * gen k).coeff s = if k ≤ s then p.coeff (s-k) * X else 0 := by
  rw [gen,← mul_assoc,coeff_mul_X_pow']
  split_ifs <;> simp_all [coeff_mul_C]

lemma many_coeff (p : ℤ[X][X]) (M k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ M) :
    (p * gen k^(M+1)).coeff s = 0 := by
  rw [gen,mul_pow,← pow_mul,← mul_assoc,coeff_mul_X_pow',if_neg]
  have h := Nat.mul_le_mul_right (M+1) hk
  rw [one_mul] at h
  omega

lemma trunc_step (M s k : ℕ) (hs : s ≤ M) :
    (finiteH M (k+1)).coeff s = (finiteH M k).coeff s +
      if k+1 ≤ s then (finiteH M (k+1)).coeff (s-(k+1))*X else 0 := by
  let x := gen (k+1)
  let p := finiteH M k
  have h : (finiteH M (k+1)) + p * x^(M+1) = p + finiteH M (k+1)*x := by
    have a := geom_sum_mul x (M+1)
    rw [finiteH]
    change p * (∑ i ∈ range (M+1), x^i) + p*x^(M+1) =
      p + p * (∑ i ∈ range (M+1), x^i)*x
    linear_combination -p*a
  have a := congrArg (fun w : ℤ[X][X] => w.coeff s) h
  simp only [coeff_add,x,p, many_coeff _ _ _ _ (by omega : 1 ≤ k+1) hs,add_zero,unit_coeff] at a
  exact a
end Sun.Spectrum

namespace Sun.Spectrum
open Finset Polynomial OMA.S_mo_479342

noncomputable def specialize (w : ℂ) := eval₂RingHom (Int.castRingHom ℂ) w
end Sun.Spectrum

namespace Sun.Disk
open AddCircle Finset MeasureTheory Polynomial Complex
open scoped ComplexConjugate

abbrev Phase := AddCircle (1:ℝ)

noncomputable abbrev wave (j : ℤ) := @fourier 1 j

lemma orth (j : ℤ) :
    (∫ t : Phase, wave j t ∂haarAddCircle) = if j=0 then 1 else 0 := by
  by_cases h : j=0
  · rw [if_pos h,h]
    simp [wave, Measure.real]
  rw [if_neg h]
  exact integral_eq_zero_of_add_right_eq_neg (fourier_add_half_inv_index h (by norm_num : (0:ℝ)<1))

lemma power (a : ℕ) (t : Phase) : wave 1 t ^ a = wave a t := by
  induction a with
  | zero => simp [wave]
  | succ a ih => rw [pow_succ,ih,Nat.cast_add_one,fourier_add]

lemma integrableC (f : Phase → ℂ) (h : Continuous f) : Integrable f haarAddCircle :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

noncomputable def moment (a : ℕ) (F : Phase → ℂ) :=
  ∫ t : Phase, wave (-(a:ℤ)) t * F t ∂haarAddCircle

lemma mono (v : ℂ) (a k : ℕ) :
    moment a (fun t => v* wave 1 t^k) = if a=k then v else 0 := by
  unfold moment
  have eq (t : Phase) : wave (-(a:ℤ)) t * (v*wave 1 t^k) = v*wave (-(a:ℤ)+k) t := by
    rw [power,fourier_add];ring
  simp_rw [eq]
  rw [integral_const_mul,orth]
  by_cases h : a=k
  · simp [h]
  · simp [h,show -(a:ℤ)+k ≠ 0 by omega]

lemma collect (A : ℕ → ℂ) (a N : ℕ) (ha : a < N) :
    moment a (fun t => ∑ k ∈ range N, A k * wave 1 t^k) = A a := by
  unfold moment
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum]
  · change (∑ k ∈ range N, moment a (fun t => A k * wave 1 t^k))=_
    simp_rw [mono]
    simp [ha]
  intro i _
  apply integrableC
  exact (wave _).continuous.mul (continuous_const.mul ((wave 1).continuous.pow _))

lemma read {R : Type*} [CommSemiring R] (f : R →+* ℂ) (P : R[X]) (u : ℂ) (a : ℕ) :
    moment a (fun t => P.eval₂ f (u*wave 1 t)) = f (P.coeff a)*u^a := by
  let N := P.natDegree + a + 1
  have hn : P.natDegree < N := by unfold N;omega
  have e (t : Phase) : P.eval₂ f (u*wave 1 t) =
      ∑ k ∈ range N, (f (P.coeff k)*u^k)*wave 1 t^k := by
    rw [eval₂_eq_sum_range' _ hn]
    apply sum_congr rfl
    intro k _
    rw [mul_pow];ring
  simp_rw [e]
  exact collect _ _ _ (by unfold N;omega)
end Sun.Disk

namespace Sun.Disk
open Finset MeasureTheory Polynomial AddCircle Filter Topology Spectrum

noncomputable def argC (q u : ℂ) (j : ℕ) (x : Phase) := u*(q*wave 1 x)^(j+1)

noncomputable def partialG (M k : ℕ) (q u : ℂ) (x : Phase) : ℂ :=
  ∏ j ∈ range k, ∑ a ∈ range (M+1), argC q u j x ^ a

noncomputable def rationalG (k : ℕ) (q u : ℂ) (x : Phase) : ℂ :=
  ∏ j ∈ range k, (1-argC q u j x)⁻¹

lemma partial_poly (M k : ℕ) (q u : ℂ) (x : Phase) :
    partialG M k q u x = (finiteH M k).eval₂ (specialize u) (q*wave 1 x) := by
  induction k with
  | zero => simp [partialG,finiteH]
  | succ k ih =>
    rw [finiteH,eval₂_mul,← ih,partialG,prod_range_succ]
    unfold partialG
    congr 1
    simp only [eval₂_finsetSum, eval₂_pow, gen,eval₂_mul,eval₂_C,eval₂_X,specialize,
      coe_eval₂RingHom,eval₂_pow,eval₂_X,argC]

lemma n_wave (j : ℤ) (x : Phase) : ‖wave j x‖ = 1 := Circle.norm_coe _

noncomputable def rad (q u : ℂ) (j : ℕ) := ‖u‖*‖q‖^(j+1)

lemma arg_norm (q u : ℂ) (j : ℕ) (x : Phase) : ‖argC q u j x‖ = rad q u j := by
  simp only [argC,rad,norm_mul,norm_pow,n_wave,mul_one]

lemma rad_lt {q u : ℂ} (hq : ‖q‖ ≤ 1) (hu : ‖u‖*‖q‖ < 1) (j : ℕ) : rad q u j < 1 := by
  unfold rad
  rw [pow_succ, mul_left_comm]
  exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hq)).trans_lt hu

lemma partial_cont (M k : ℕ) (q u : ℂ) : Continuous (partialG M k q u) := by
  unfold partialG argC
  fun_prop (disch := exact (wave _).continuous)

lemma geom_bound (v : ℂ) (hv : ‖v‖ < 1) (M : ℕ) :
    ‖∑ a ∈ range M, v^a‖ ≤ (1-‖v‖)⁻¹ := by
  calc
    _ ≤ ∑ a ∈ range M, ‖v^a‖ := norm_sum_le _ _
    _ = ∑ a ∈ range M, ‖v‖^a := by simp only [norm_pow]
    _ ≤ ∑' a : ℕ, ‖v‖^a := (summable_geometric_of_lt_one (norm_nonneg _) hv).sum_le_tsum _ (fun _ _ => by positivity)
    _ = _ := tsum_geometric_of_lt_one (norm_nonneg _) hv

lemma partial_bound {q u : ℂ} (hq : ‖q‖ ≤ 1) (hu : ‖u‖*‖q‖ < 1) (M k : ℕ) (x : Phase) :
    ‖partialG M k q u x‖ ≤ ∏ j ∈ range k, (1-rad q u j)⁻¹ := by
  rw [partialG,norm_prod]
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro j _
  rw [←arg_norm q u j x]
  exact geom_bound _ (by rw [arg_norm];exact rad_lt hq hu j) _

lemma partial_lim {q u : ℂ} (hq : ‖q‖ ≤ 1) (hu : ‖u‖*‖q‖ < 1) (k : ℕ) (x : Phase) :
    Tendsto (fun M => partialG M k q u x) atTop (𝓝 (rationalG k q u x)) := by
  apply tendsto_finsetProd
  intro j _
  have h := hasSum_geometric_of_norm_lt_one (show ‖argC q u j x‖ < 1 by rw [arg_norm];exact rad_lt hq hu j)
  exact h.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
end Sun.Disk

namespace Sun.Disk
open Finset MeasureTheory AddCircle Filter Topology

lemma denom (v : ℂ) (h : ‖v‖ < 1) : 1-v ≠ 0 := by
  intro e
  rw [← sub_eq_zero.mp e, norm_one] at h
  exact lt_irrefl _ h

lemma rational_cont {q u : ℂ} (hq : ‖q‖ ≤ 1) (hu : ‖u‖*‖q‖ < 1) (k : ℕ) :
    Continuous (rationalG k q u) := by
  apply continuous_finsetProd
  intro j _
  apply Continuous.inv₀
  · unfold argC
    exact continuous_const.sub (continuous_const.mul ((continuous_const.mul (wave _).continuous).pow _))
  exact fun x => denom _ ((arg_norm q u j x).symm ▸ rad_lt hq hu j)
end Sun.Disk

/-! ## Fourier coefficients for a fixed number of parts -/

namespace Sun.Fixed
open Finset Polynomial Sun.Spectrum Sun.Disk MeasureTheory Filter Topology OMA.S_mo_479342 AddCircle
noncomputable section

lemma counted (M k a : ℕ) (ha : a ≤ M) :
    specialize 1 ((finiteH M k).coeff a) = (cap k a : ℂ) := by
  induction k generalizing a with
  | zero => cases a <;> simp [finiteH,specialize,Polynomial.coeff_one]
  | succ k ih =>
    induction a using Nat.strong_induction_on with
    | h a H =>
      rw [trunc_step _ _ _ ha,map_add,capStep,ih _ ha,Nat.cast_add]
      congr 1
      split_ifs with h
      · rw [map_mul,H (a-(k+1)) (by omega) (by omega)]
        simp [specialize]
      simp

def slot (q : ℂ) (k : ℕ) (x : Phase) := (q*wave 1 x)^k*rationalG k q 1 x

def approxSlot (q : ℂ) (k M : ℕ) (x : Phase) := (q*wave 1 x)^k*partialG M k q 1 x

lemma slotC {q : ℂ} (hq : ‖q‖<1) (k : ℕ) : Continuous (slot q k) :=
  ((continuous_const.mul (wave _).continuous).pow k).mul (rational_cont hq.le (by simpa) _)

lemma approx_read (M k a : ℕ) (q : ℂ) (ha : a ≤ M) :
    moment a (approxSlot q k M) = q^a*(pnk a k : ℂ) := by
  let f : ℂ[X] := ((finiteH M k).map (specialize 1))*X^k
  have ff (x : Phase) : approxSlot q k M x = f.eval₂ (RingHom.id _) (q*wave 1 x) := by
    dsimp only [f]
    rw [approxSlot,partial_poly,eval₂_mul,eval₂_pow,eval₂_X,eval₂_map, RingHom.id_comp]
    ring
  rw [funext ff,Disk.read,RingHom.id_apply]
  dsimp only [f]
  rw [coeff_mul_X_pow']
  by_cases h : k ≤ a
  · rw [if_pos h,coeff_map,counted _ _ _ (by omega),cap,Nat.sub_add_cancel h,mul_comm]
  rw [if_neg h,pnkZero _ _ (by omega),Nat.cast_zero,mul_zero,zero_mul]

theorem slot_read {q : ℂ} (hq : ‖q‖<1) (k a : ℕ) :
    moment a (slot q k) = q^a*(pnk a k : ℂ) := by
  have hu : ‖(1:ℂ)‖*‖q‖ < 1 := by simpa
  let B := ‖q‖^k*∏ j ∈ range k, (1-rad q 1 j)⁻¹
  have lim : Tendsto (fun M => moment a (approxSlot q k M)) atTop (𝓝 (moment a (slot q k))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => B)
    · intro M
      exact ((wave _).continuous.mul (((continuous_const.mul (wave _).continuous).pow k).mul
        (partial_cont M k q 1))).aestronglyMeasurable
    · exact integrable_const _
    · intro M
      apply Filter.Eventually.of_forall
      intro x
      rw [approxSlot,norm_mul,n_wave,one_mul,norm_mul,norm_pow,norm_mul,n_wave,mul_one]
      exact mul_le_mul_of_nonneg_left (partial_bound hq.le hu M k x) (by positivity)
    · apply Filter.Eventually.of_forall
      intro x
      exact tendsto_const_nhds.mul (tendsto_const_nhds.mul (partial_lim hq.le hu k x))
  apply tendsto_nhds_unique lim
  apply Filter.Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [eventually_ge_atTop a] with M h
  exact (approx_read M k a q h).symm
end
end Sun.Fixed

namespace Sun.Fixed
open Sun.Disk Sun.Spectrum OMA.S_mo_479342 Polynomial Finset MeasureTheory AddCircle
noncomputable section

def block (q : ℂ) (a k : ℕ) (x : Phase) := wave (-(a:ℤ)) x * Fixed.slot q k x

lemma blockC {q : ℂ} (hq : ‖q‖ < 1) (a k : ℕ) : Continuous (block q a k) :=
  (wave _).continuous.mul (Fixed.slotC hq k)
end
end Sun.Fixed

namespace Sun.Fixed
open Finset
noncomputable section

def logfactor (q : ℝ) (j : ℕ) := -Real.log (1-q^j)

def logWeight (q : ℝ) (j : ℕ) := ∑ h ∈ range j, logfactor q (h+1)

def meanTerm (q : ℝ) (j : ℕ) := (j:ℝ)*q^j/(1-q^j)

def mean (q : ℝ) (k : ℕ) := (k:ℝ)+∑ j ∈ range k, meanTerm q (j+1)
end
end Sun.Fixed

/-! ## Control of phase and modulus of the product -/

namespace Sun.Saddle
noncomputable section

def rho (q u : ℝ) (j : ℕ) := u*q^j

def average (v : ℝ) := v/(1-v)

lemma rho_nn {q u : ℝ} (hq : 0 ≤ q) (hu : 0 ≤ u) (j : ℕ) : 0 ≤ rho q u j := by unfold rho; positivity

lemma rho_le {q u : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (hu : 0 ≤ u) (j : ℕ) : rho q u j ≤ u :=
  mul_le_of_le_one_right hu (pow_le_one₀ hq hq1)
end
end Sun.Saddle

namespace Sun.Saddle
open Complex
noncomputable section

def cis (θ : ℝ) := Complex.exp ((θ:ℂ)*I)

lemma cis_norm (θ : ℝ) : ‖cis θ‖=1 := norm_exp_ofReal_mul_I _

lemma cis_pow (θ : ℝ) (n : ℕ) : cis θ^n = cis ((n:ℝ)*θ) := by
  rw [cis,←exp_nat_mul,cis,ofReal_mul,ofReal_natCast,mul_assoc]

lemma cis_add (s t : ℝ) : cis (s+t)=cis s*cis t := by simp [cis,add_mul,exp_add]

lemma cis_re (θ : ℝ) : (cis θ).re=Real.cos θ := exp_ofReal_mul_I_re _

lemma cis_im (θ : ℝ) : (cis θ).im=Real.sin θ := exp_ofReal_mul_I_im _

def centered (v θ : ℝ) : ℂ :=
  -log (1-(v:ℂ)*cis θ) + log (1-(v:ℂ)) - ((average v*θ:ℝ):ℂ)*I

def rate (v : ℝ) (j : ℕ) := v^(j+1)/((j:ℝ)+1)

def errorTerm (v θ : ℝ) (j : ℕ) : ℂ :=
  ((rate v j):ℂ)*(cis (((j:ℝ)+1)*θ)-1-((((j:ℝ)+1)*θ:ℝ):ℂ)*I)

lemma centered_exp {v : ℝ} (hv : 0 ≤ v) (hv1 : v < 1) (θ : ℝ) :
    exp (centered v θ) = ((1-(v:ℂ))/(1-(v:ℂ)*cis θ))*cis (-(average v*θ)) := by
  have hvn : ‖(v:ℂ)*cis θ‖<1 := by rw [norm_mul,cis_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hv];exact hv1
  have nonzero : (1:ℂ)-(v:ℂ)*cis θ ≠ 0 := by
    intro e
    rw [←(sub_eq_zero.mp e),norm_one] at hvn
    exact lt_irrefl _ hvn
  have nz : (1:ℂ)-(v:ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hv1).ne'
  rw [centered,exp_sub,exp_add,exp_neg,exp_log nonzero,exp_log nz]
  simp only [cis,ofReal_neg,neg_mul,exp_neg]
  ring

lemma single_series {v : ℝ} (hv : 0 ≤ v) (hv1 : v < 1) (θ : ℝ) :
    HasSum (errorTerm v θ) (centered v θ) := by
  have vsmall : ‖(v:ℂ)‖ < 1 := by simp [abs_of_nonneg hv,hv1]
  have usmall : ‖(v:ℂ)*cis θ‖<1 := by rwa [norm_mul,cis_norm,mul_one]
  have A := Complex.hasSum_taylorSeries_neg_log' usmall
  have B := Complex.hasSum_taylorSeries_neg_log' vsmall
  have G : HasSum (fun n : ℕ => (v:ℂ)^(n+1)) ((average v:ℝ):ℂ) := by
    have h := (hasSum_geometric_of_norm_lt_one vsmall).mul_left (v:ℂ)
    simpa only [pow_succ',average,div_eq_mul_inv,ofReal_mul,ofReal_inv,ofReal_sub,ofReal_one] using h
  have G' := G.mul_right ((θ:ℂ)*I)
  have ee : errorTerm v θ = fun j : ℕ =>
      ((v:ℂ)*cis θ)^(j+1)/((j:ℂ)+1) - (v:ℂ)^(j+1)/((j:ℂ)+1) - (v:ℂ)^(j+1)*((θ:ℂ)*I) := by
    funext j
    simp only [errorTerm,rate,ofReal_div,ofReal_pow,ofReal_add,ofReal_natCast,ofReal_one,ofReal_mul,mul_pow,cis_pow,Nat.cast_add_one]
    field_simp [show (j:ℂ)+1 ≠ 0 by exact_mod_cast (show j+1 ≠ 0 by omega)]
  rw [ee]
  simpa only [centered,sub_neg_eq_add,ofReal_mul,mul_assoc] using (A.sub B).sub G'

lemma re_error (v θ : ℝ) (j : ℕ) : (errorTerm v θ j).re =
    rate v j*(Real.cos (((j:ℝ)+1)*θ)-1) := by
  simp [errorTerm,cis_re]

lemma im_error (v θ : ℝ) (j : ℕ) : (errorTerm v θ j).im =
    rate v j*(Real.sin (((j:ℝ)+1)*θ)-((j:ℝ)+1)*θ) := by
  simp [errorTerm,cis_im]
end
end Sun.Saddle

namespace Sun.Saddle
open Real Set

lemma unit_sq {w : ℂ} (hw : ‖w‖=1) (v : ℝ) :
    ‖1-(v:ℂ)*w‖^2=(1-v)^2+2*v*(1-w.re) := by
  have h := Complex.sq_norm_sub_sq_re w
  rw [hw] at h
  have e := Complex.sq_norm_sub_sq_re (1-(v:ℂ)*w)
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero,zero_sub] at e
  linear_combination e + v^2 * h.symm
end Sun.Saddle

namespace Sun.Saddle
open Sun.Disk Finset Filter Topology

noncomputable def loss (q u : ℝ) (x z : ℂ) (j : ℕ) : ℝ :=
  u*q^j * (1-(z*x^(j+1)).re)

noncomputable def decay (q u : ℝ) (x z : ℂ) : ℝ :=
  u/(1-q) - (((u:ℂ)*z*x)/(1-(q:ℂ)*x)).re

lemma loss_sum {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (u : ℝ) {x : ℂ} (hx : ‖x‖=1) (z : ℂ) :
    HasSum (loss q u x z) (decay q u x z) := by
  have hx' : ‖(q:ℂ)*x‖ < 1 := by simp [hx,abs_of_nonneg hq,hq1]
  have h₁ := (hasSum_geometric_of_lt_one hq hq1).mul_left u
  have h₂ := Complex.hasSum_re ((hasSum_geometric_of_norm_lt_one hx').mul_left ((u:ℂ)*z*x))
  have e (j : ℕ) : loss q u x z j = u*q^j - ((u:ℂ)*z*x*((q:ℂ)*x)^j).re := by
    dsimp only [loss]
    rw [mul_pow,pow_succ]
    have e : (u:ℂ)*z*x*((q:ℂ)^j*x^j)=((u*q^j:ℝ):ℂ)*(z*(x^j*x)) := by push_cast;ring
    rw [e,Complex.re_ofReal_mul]
    ring
  rw [show loss q u x z = _ from funext e]
  simpa only [decay,div_eq_mul_inv] using h₁.sub h₂

lemma input (q u : ℝ) (hq : q ≠ 0) (z : ℂ) (x : Phase) (j : ℕ) :
    argC q (((u/q:ℝ):ℂ)*z) j x = ((u*q^j:ℝ):ℂ)*(z*wave 1 x^(j+1)) := by
  unfold argC
  push_cast
  rw [mul_pow,pow_succ (q:ℂ)]
  field_simp [show (q:ℂ) ≠ 0 by exact_mod_cast hq]
end Sun.Saddle

namespace Sun.Saddle
open Sun.Disk Complex Filter Topology Finset
noncomputable section

def atAngle (a : ℝ) : Phase := ((a/(2*Real.pi):ℝ):Phase)

lemma angle_wave (j : ℤ) (a : ℝ) : wave j (atAngle a)=cis ((j:ℝ)*a) := by
  rw [atAngle,wave,fourier_coe_apply,cis]
  congr 1
  push_cast
  field_simp [show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero]

lemma angle_wave_one (a : ℝ) : wave 1 (atAngle a)=cis a := by simpa using angle_wave 1 a

def partAngle (a g : ℝ) (j : ℕ) := g+((j:ℝ)+1)*a

def termAt (q u : ℝ) (a g : ℝ) (j : ℕ) := argC q (((u/q:ℝ):ℂ)*wave 1 (atAngle g)) j (atAngle a)

lemma term_phase {q : ℝ} (hq : q ≠ 0) (u a g : ℝ) (j : ℕ) :
    termAt q u a g j=(rho q u j:ℂ)*cis (partAngle a g j) := by
  rw [termAt,input q u hq,angle_wave_one,angle_wave_one,cis_pow,←cis_add,Nat.cast_add_one]
  rfl

def baseK (q u : ℝ) (k : ℕ) : ℝ := ∏ j ∈ range k, (1-rho q u j)⁻¹

lemma restore {v : ℝ} (hv : 0≤v) (hv1 : v<1) (t : ℝ) :
    ((1-(v:ℂ))⁻¹*exp (centered v t))*cis (average v*t) = (1-(v:ℂ)*cis t)⁻¹ := by
  rw [centered_exp hv hv1]
  simp only [cis,ofReal_neg,neg_mul,exp_neg]
  field_simp [show (1:ℂ)-(v:ℂ)≠0 by exact_mod_cast (sub_pos.mpr hv1).ne',Complex.exp_ne_zero]

lemma finite_phase {q u : ℝ} (hq : 0<q) (hq1 : q<1) (hu : 0≤u) (hu1 : u<1) (k : ℕ) (a g : ℝ) :
    (((baseK q u k):ℂ) * exp (∑ j ∈ range k, centered (rho q u j) (partAngle a g j))) *
        cis (∑ j ∈ range k, average (rho q u j)*partAngle a g j) =
    rationalG k q (((u/q:ℝ):ℂ)*wave 1 (atAngle g)) (atAngle a) := by
  have pc (f : ℕ → ℝ) (s : Finset ℕ) : cis (∑ j ∈ s, f j)=∏ j ∈ s, cis (f j) := by
    induction s using Finset.induction_on with
    | empty => simp [cis]
    | insert t s ht ih => rw [Finset.sum_insert ht,Finset.prod_insert ht,cis_add,ih]
  rw [baseK,Complex.ofReal_prod,Complex.exp_sum,pc,←Finset.prod_mul_distrib,←Finset.prod_mul_distrib,rationalG]
  apply prod_congr rfl
  intro j _
  rw [ofReal_inv,ofReal_sub,ofReal_one,restore (rho_nn hq.le hu j) ((rho_le hq.le hq1.le hu j).trans_lt hu1)]
  change _=(1-termAt q u a g j)⁻¹
  rw [term_phase hq.ne']
end
end Sun.Saddle

namespace Sun.Saddle
noncomputable section

def major (p : ℕ) (v : ℝ) (j : ℕ) := (p.factorial:ℝ)*(j+p).choose p*v^j

lemma major_hasSum (p : ℕ) {v : ℝ} (hv : 0 ≤ v) (hv1 : v < 1) :
    HasSum (major p v) ((p.factorial:ℝ)/(1-v)^(p+1)) := by
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one p
    (show ‖v‖<1 by rwa [Real.norm_eq_abs,abs_of_nonneg hv])).mul_left (p.factorial:ℝ)
  change HasSum (fun j : ℕ => (p.factorial:ℝ)*(j+p).choose p*v^j) _
  simpa only [mul_assoc,mul_one_div] using h

lemma major_ge (p j : ℕ) {v : ℝ} (hv : 0 ≤ v) : ((j:ℝ)+1)^p*v^j ≤ major p v j := by
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hv _)
  have h := Nat.pow_succ_le_ascFactorial (j+1) p
  rw [Nat.ascFactorial_eq_factorial_mul_choose] at h
  exact_mod_cast h
end
end Sun.Saddle

namespace Sun.Fixed
open Sun.Saddle Sun.Disk Complex Finset
noncomputable section

def residual (q : ℝ) (k : ℕ) (a : ℝ) := ∑ j ∈ range k, centered (q^(j+1)) (((j:ℝ)+1)*a)

def mass (q : ℝ) (k : ℕ) := q^k*Real.exp (logWeight q k)

lemma weight_exp {q : ℝ} (hq : 0<q) (hq1 : q<1) (k : ℕ) : Real.exp (logWeight q k)=baseK q q k := by
  simp only [logWeight,Real.exp_sum,baseK,logfactor,Real.exp_neg]
  apply prod_congr rfl
  intro j _
  rw [Real.exp_log (sub_pos.mpr (pow_lt_one₀ hq.le hq1 (Nat.succ_ne_zero j))),rho,pow_succ']

theorem block_phase {q : ℝ} (hq : 0<q) (hq1 : q<1) (m k : ℕ) (a : ℝ) :
    block q m k (atAngle a)=(mass q k:ℂ)*exp (residual q k a)*cis ((mean q k-m)*a) := by
  have h := finite_phase hq hq1 hq.le hq1 k a 0
  have e0 : ((q/q:ℝ):ℂ)*wave 1 (atAngle 0)=1 := by rw [angle_wave_one];simp [cis,hq.ne']
  rw [e0] at h
  have eq (j : ℕ) : average (rho q q j)*partAngle a 0 j=meanTerm q (j+1)*a := by
    simp only [rho,←pow_succ',partAngle,zero_add,meanTerm,average,Nat.cast_add_one];ring
  simp_rw [eq] at h
  simp only [←sum_mul,Saddle.partAngle,zero_add,rho,←pow_succ'] at h
  rw [block,Fixed.slot,angle_wave,angle_wave_one,mul_pow,cis_pow,←h,←weight_exp hq hq1]
  simp only [residual,mass,mean,ofReal_mul,ofReal_pow,Int.cast_neg,Int.cast_natCast]
  have ph : cis (-(m:ℝ)*a)*cis ((k:ℝ)*a)*cis ((∑ j ∈ range k,meanTerm q (j+1))*a)
      = cis (((k:ℝ)+∑ j ∈ range k,meanTerm q (j+1)-m)*a) := by
    rw [←cis_add,←cis_add];congr 1;ring
  rw [←ph]
  ring
end
end Sun.Fixed

namespace Sun.Saddle
open MeasureTheory MeasureTheory.Measure Set Sun.Disk Filter
noncomputable section

def unitCell : Set ℝ := Ioc (-(1:ℝ)/2) (1/2)

def cutMeasure : Measure ℝ := volume.restrict unitCell
end
end Sun.Saddle

namespace Sun.Saddle
open Sun.Disk

lemma norm_denom {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) {x : ℂ} (hx : ‖x‖=1) :
    0 < ‖1-(q:ℂ)*x‖ := by
  apply norm_pos_iff.mpr
  apply denom
  simp [hx,abs_of_nonneg hq,hq1]
end Sun.Saddle

namespace Sun.Saddle
open Sun.Disk Set MeasureTheory
noncomputable section

def ang (x : ℝ) := 2*Real.pi*x
end
end Sun.Saddle

/-! ## Row ratios and changes of column -/

namespace Sun.Blend
open Finset OMA.S_mo_479342
noncomputable section

def ordinary (m a b : ℕ) : ℤ :=
  (pnk m a : ℤ)*pnk m b - (pnk (m+1) a : ℤ)*pnk (m-1) b

def A (m a b : ℕ) : ℤ := ordinary m a b + ordinary m b a

lemma ordinary_sum (m i : ℕ) :
    ∑ j ∈ range (i+1), ordinary m (j+1) (i-j+1) =
    (pPoly m ^ 2 - pPoly (m-1) * pPoly (m+1)).coeff i := by
  rw [show pPoly m ^ 2 - pPoly (m-1) * pPoly (m+1) =
      pPoly m * pPoly m - pPoly (m+1) * pPoly (m-1) by ring,
    Polynomial.coeff_sub,Polynomial.coeff_mul, Polynomial.coeff_mul,
    ←sum_sub_distrib,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro j _
  simp only [coeffExact,ordinary]

lemma symm_sum (f : ℕ → ℕ → ℤ) (i : ℕ) :
    ∑ j ∈ range (i+1), ((f (j+1) (i-j+1) + f (i-j+1) (j+1) : ℤ) : ℝ) =
    2*↑(∑ j ∈ range (i+1), f (j+1) (i-j+1)) := by
  have s : ∑ j ∈ range (i+1), f (i-j+1) (j+1) =
      ∑ j ∈ range (i+1), f (j+1) (i-j+1) := by
    rw [←sum_range_reflect (fun j => f (j+1) (i-j+1)) (i+1)]
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    simp only [Nat.add_sub_cancel,show i-(i-j)=j by omega]
  rw [←Int.cast_sum, sum_add_distrib, s, Int.cast_add, two_mul]
end
end Sun.Blend

namespace Sun.Slope
open OMA.S_mo_479342

def count (m a : ℕ) : ℚ := (pnk m a : ℚ)
end Sun.Slope

namespace Sun.Slope
open OMA.S_mo_479342

lemma count_ne (m a : ℕ) (ha : 1 ≤ a) (hb : a ≤ m) : count m a ≠ 0 := by
  have hp : 1 ≤ pnk m a := by
    induction a generalizing m with
    | zero => omega
    | succ a ih =>
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
      cases a with
      | zero => rw [onePart]
      | succ a =>
        rw [pnkStep]
        exact le_trans (ih n (by omega) (by omega)) (Nat.le_add_right _ _)
  unfold count
  exact_mod_cast (show pnk m a ≠ 0 by omega)
end Sun.Slope

namespace Sun.Blend
open OMA.S_mo_479342
noncomputable section

def S0 (m a : ℕ) : ℝ := pnk (m-1) a

def F0 (m a : ℕ) : ℝ := pnk m a

def T0 (m a : ℕ) : ℝ := pnk (m+1) a

def C0 (m a : ℕ) : ℝ := coreCount m a

def slope (m a : ℕ) := F0 m a / S0 m a

def curvature (m a : ℕ) := slope m a^2 - T0 m a / S0 m a

def price (m a : ℕ) := C0 m a / S0 m a

def drift (m a : ℕ) := C0 (m+1) a / S0 m a - slope m a * price m a

lemma Spos {m a : ℕ} (ha : 1 ≤ a) (ham : a < m) : 0 < S0 m a := by
  have e := Slope.count_ne (m-1) a ha (by omega)
  unfold Slope.count at e
  have f : pnk (m-1) a ≠ 0 := by exact_mod_cast e
  unfold S0
  exact_mod_cast (Nat.pos_of_ne_zero f : 0 < pnk (m-1) a)
end
end Sun.Blend

namespace Sun.Blend
open OMA.S_mo_479342
noncomputable section

def rate (k n : ℕ) : ℝ := (cap k (n+1):ℝ) / cap k n

def delta (k n : ℕ) : ℝ := rate k n - rate k (n+1)

lemma cp {k : ℕ} (hk : 1 ≤ k) (n : ℕ) : 0 < (cap k n:ℝ) := by
  have u := Spos (m:=n+k+1) hk (by omega)
  simpa only [S0, Nat.add_sub_cancel,cap] using u

lemma slope_rate {m k : ℕ} (hk : k < m) : slope m k = rate k (m-k-1) := by
  unfold slope F0 S0 rate cap
  rw [show m-k-1+1+k=m by omega,show m-k-1+k=m-1 by omega]

lemma curvature_rate {m k : ℕ} (hk : 1 ≤ k) (hm : k < m) :
    curvature m k = slope m k * delta k (m-k-1) := by
  have h : rate k (m-k-1+1) = T0 m k / F0 m k := by
    unfold rate cap T0 F0
    rw [show m-k-1+1+1+k=m+1 by omega,show m-k-1+1+k=m by omega]
  have p : F0 m k ≠ 0 := by
    simpa only [F0,S0,Nat.add_sub_cancel] using
      (Spos (m:=m+1) hk (by omega)).ne'
  unfold curvature delta
  rw [h,←slope_rate hm, mul_sub, ←sq, slope]
  congr 1
  rw [div_mul_div_comm, mul_comm (F0 m k), mul_div_mul_right _ _ p]

lemma price_rate {m k : ℕ} (hm : 2*k ≤ m) :
    price m k = (cap k (m-2*k):ℝ) / cap k (m-k-1) := by
  by_cases h : k=0
  · subst k
    simp [price,C0,coreCount,S0,cap]
  unfold price C0 coreCount S0 cap
  rw [show m-2*k+k=m-k by omega,show m-k-1+k=m-1 by omega]
  push_cast
  rfl

lemma drift_rate {m k : ℕ} (hk : 1 ≤ k) (hm : 2*k ≤ m) :
    drift m k = price m k * (rate k (m-2*k) - slope m k) := by
  have h : C0 (m+1) k = rate k (m-2*k) * C0 m k := by
    have eq : C0 m k = (cap k (m-2*k):ℝ) := by
      simp only [C0,coreCount,cap,show m-2*k+k=m-k by omega,Int.cast_natCast]
    rw [eq,rate,div_mul_cancel₀ _ (cp hk _).ne']
    simp only [C0,coreCount,cap,show m-2*k+1+k=m+1-k by omega,Int.cast_natCast]
  rw [drift,h,price]
  ring
end
end Sun.Blend

/-! ## Integral parameters and thermal sums -/

namespace Sun.ColumnArc
open Sun.Disk Sun.Saddle Sun.Fixed Sun.Blend MeasureTheory OMA.S_mo_479342 Real
noncomputable section

def phase (q : ℝ) (m k : ℕ) (θ : ℝ) :=
  (residual q k θ).im + (mean q k - m)*θ

def radius (q : ℝ) (k : ℕ) (θ : ℝ) := exp (residual q k θ).re

def realPart (q : ℝ) (m k : ℕ) (θ : ℝ) := radius q k θ * cos (phase q m k θ)

def imagPart (q : ℝ) (m k : ℕ) (θ : ℝ) := radius q k θ * sin (phase q m k θ)

lemma cell : MeasurePreserving ((↑) : ℝ → Phase) cutMeasure AddCircle.haarAddCircle := by
  have h := UnitAddCircle.measurePreserving_mk (-(1:ℝ)/2)
  rw [show -(1:ℝ)/2+1=1/2 by norm_num] at h
  simpa only [cutMeasure,unitCell,AddCircle.volume_eq_smul_haarAddCircle,ENNReal.ofReal_one,one_smul] using h

lemma mass_pos {q : ℝ} (hq : 0 < q) (k : ℕ) : 0 < mass q k := by
  unfold mass
  positivity

lemma real_imag {q : ℝ} (hq : 0<q) (hu : q<1) (m k : ℕ) (x : ℝ) :
    (block q m k (x:Phase)).re = mass q k * realPart q m k (ang x) ∧
    (block q m k (x:Phase)).im = mass q k * imagPart q m k (ang x) := by
  have e : atAngle (ang x)=(x:Phase) := by
    unfold atAngle ang
    rw [mul_div_cancel_left₀ _ (show 2*Real.pi≠0 by positivity)]
  have h := block_phase hq hu m k (ang x)
  rw [e, mul_assoc, cis, ←Complex.exp_add] at h
  rw [h,Complex.re_ofReal_mul,Complex.im_ofReal_mul,Complex.exp_re,Complex.exp_im]
  simp [realPart,imagPart,phase,radius]

lemma integrable {q : ℝ} (hq : 0<q) (hu : q<1) (m k : ℕ) :
    Integrable (fun x => realPart q m k (ang x)) cutMeasure ∧
    Integrable (fun x => imagPart q m k (ang x)) cutMeasure := by
  have h := blockC (q:=(q:ℂ)) (by simpa [abs_of_pos hq]) m k
  have w := cell.integrable_comp_of_integrable (h.integrable_of_hasCompactSupport (μ:=AddCircle.haarAddCircle)
      (HasCompactSupport.of_compactSpace _))
  constructor
  · have c := w.re.div_const (mass q k)
    change Integrable (fun x : ℝ => (block q m k (x:Phase)).re / mass q k) cutMeasure at c
    simpa only [Function.comp_def, fun x => (real_imag hq hu m k x).1,
      mul_div_cancel_left₀ _ (mass_pos hq k).ne'] using c
  · have c := w.im.div_const (mass q k)
    change Integrable (fun x : ℝ => (block q m k (x:Phase)).im / mass q k) cutMeasure at c
    simpa only [Function.comp_def, fun x => (real_imag hq hu m k x).2,
      mul_div_cancel_left₀ _ (mass_pos hq k).ne'] using c

def moment0 (q : ℝ) (m k : ℕ) := ∫ x, realPart q m k (ang x) ∂cutMeasure

theorem extract {q : ℝ} (hq : 0<q) (hu : q<1) (m k : ℕ) :
    mass q k * moment0 q m k = q^m * (pnk m k:ℝ) := by
  have q1 : ‖(q:ℂ)‖<1 := by simpa [abs_of_pos hq]
  have h := blockC q1 m k
  have hi := cell.integrable_comp_of_integrable (h.integrable_of_hasCompactSupport (μ:=AddCircle.haarAddCircle)
      (HasCompactSupport.of_compactSpace _))
  have v := integral_map cell.measurable.aemeasurable
    (h.aestronglyMeasurable (μ:=Measure.map ((↑) : ℝ → Phase) cutMeasure))
  change (∫ t, block q m k t ∂Measure.map ((↑) : ℝ → Phase) cutMeasure) =
      (∫ x : ℝ, block q m k (x:Phase) ∂cutMeasure) at v
  rw [cell.map_eq] at v
  have a := slot_read q1 k m
  change (∫ t, block q m k t ∂AddCircle.haarAddCircle) = _ at a
  rw [v] at a
  have b := integral_re hi
  change (∫ x : ℝ, (block q m k (x:Phase)).re ∂cutMeasure) =
      (∫ x : ℝ, block q m k (x:Phase) ∂cutMeasure).re at b
  simp_rw [fun x => (real_imag hq hu m k x).1] at b
  rw [integral_const_mul,a,←Complex.ofReal_natCast,←Complex.ofReal_pow,←Complex.ofReal_mul,
      Complex.ofReal_re] at b
  exact b
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.Saddle Sun.Fixed Set
noncomputable section

lemma single_log {v : ℝ} (_h : 0 ≤ v) (hu : v < 1) (θ : ℝ) :
    (centered v θ).re = log (1-v) - log ‖1-(v:ℂ)*cis θ‖ := by
  have hr := sub_pos.mpr hu
  simp only [centered,Complex.sub_re,Complex.neg_re,Complex.log_re,Complex.add_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  rw [← Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  simp
  ring

lemma log_chord {v : ℝ} (h : 0 ≤ v) (hu : v < 1) (x : ℝ) :
    (log (1+v) - log (1-v)) * (1-cos x)/2 ≤ -(centered v x).re := by
  have hh := sub_pos.mpr hu
  have pp : 0<1+v := by positivity
  have w := norm_denom h hu (cis_norm x)
  let a := (1-cos x)/2
  have p : 0≤a := by unfold a; linarith only [cos_le_one x]
  have r : 0≤1-a := by unfold a; linarith only [neg_one_le_cos x]
  have e := convexOn_exp.2 (mem_univ (2*log (1-v))) (mem_univ (2*log (1+v))) r p (by ring)
  have exp_two_mul (y : ℝ) : exp (2*y) = exp y^2 := by rw [two_mul,exp_add,sq]
  simp only [smul_eq_mul,exp_two_mul,exp_log hh,exp_log pp] at e
  have d : (1-a)*(1-v)^2+a*(1+v)^2 = ‖1-(v:ℂ)*cis x‖^2 := by
    rw [unit_sq (cis_norm x),cis_re]
    dsimp [a];ring
  rw [d,← Real.exp_log w,←exp_two_mul,exp_le_exp] at e
  rw [single_log h hu]
  dsimp [a] at e
  linarith only [e]

lemma log_weight {z : ℝ} (hz : 0 < z) :
    log (2/z) ≤ log (1+exp (-z)) - log (1-exp (-z)) := by
  let v := exp (-z)
  have p : 0 < v := exp_pos _
  have u : v < 1 := exp_lt_one_iff.mpr (by linarith)
  let r := (1-v)/(1+v)
  have s : 0 ≤ r := div_nonneg (sub_nonneg.mpr u.le) (by positivity)
  have g : r < 1 := (div_lt_one (by positivity : 0 < 1+v)).mpr (by linarith)
  have b := Real.sum_range_le_log_div s g 1
  have f : (1+r)/(1-r) = 1/v := by
    rw [div_eq_div_iff (sub_pos.mpr g).ne' p.ne']
    unfold r
    have w : 0 < 1+v := by positivity
    field_simp
    ring
  rw [f,show 1/v = exp z by simp [v,exp_neg],log_exp] at b
  norm_num at b
  rw [← log_div (by positivity) (sub_pos.mpr u).ne']
  apply Real.log_le_log (by positivity)
  apply (div_le_div_iff₀ hz (sub_pos.mpr u)).mpr
  change 2*(1-v) ≤ (1+v)*z
  unfold r at b
  field_simp at b
  linarith only [b]

lemma thermal_line {k : ℕ} (hk : 1 ≤ k) {d a : ℝ} (hd : 0 < d) (ha : a ≤ log (2/(k*d)))
    {j : ℕ} (_hj : j < k) (θ : ℝ) :
    (a + 1 - ((j:ℝ)+1)/k) * sin (((j:ℝ)+1)*θ)^2 ≤
      -(centered (exp (-d)^(j+1)) (((j:ℝ)+1)*(2*θ))).re := by
  have pk : 0 < (k:ℝ) := by exact_mod_cast hk
  have pj : 0 < (j:ℝ)+1 := by positivity
  let z := ((j:ℝ)+1)*d
  have p : 0 < z := mul_pos pj hd
  have b := log_le_sub_one_of_pos (div_pos pj pk)
  have f : log (2/(k*d)) - log (((j:ℝ)+1)/k) = log (2/z) := by
    rw [←log_div (by positivity) (by positivity)]
    unfold z
    congr 1
    field_simp
  have e : a+1-((j:ℝ)+1)/k ≤ log (1+exp (-z))-log (1-exp (-z)) := by
    apply le_trans _ (log_weight p)
    linarith only [b,f,ha]
  rw [←Real.exp_nat_mul,Nat.cast_add_one,show ((j:ℝ)+1)*(-d) = -z by unfold z;ring]
  apply le_trans (mul_le_mul_of_nonneg_right e (sq_nonneg _))
  apply le_trans _ (log_chord (exp_pos _).le (exp_lt_one_iff.mpr (neg_neg_of_pos p)) _)
  rw [show ((j:ℝ)+1)*(2*θ)=2*(((j:ℝ)+1)*θ) by ring,cos_two_mul_eq_one_sub]
  exact le_of_eq (by ring)
end
end Sun.ColumnArc

namespace Sun.Reflect
open Finset Filter Topology
noncomputable section

lemma geom_thermal {x : ℝ} (hx : 0<x) :
    Real.exp (-x)/(1-Real.exp (-x))^2 ≤ 1/x^2 := by
  let a := Real.exp (-x/2)
  have aa : 0<a := Real.exp_pos _
  have a2 : a^2=Real.exp (-x) := by
    unfold a;rw [sq,←Real.exp_add];congr 1;ring
  have inv : Real.exp (x/2)*a=1 := by unfold a;rw [←Real.exp_add,show x/2+ -x/2=0 by ring,Real.exp_zero]
  have z := Real.self_le_sinh_iff.mpr (by linarith only [hx] : 0≤x/2)
  rw [Real.sinh_eq] at z
  have ea : Real.exp (-(x/2))=a := by congr 1; ring
  rw [ea] at z
  have t := mul_le_mul_of_nonneg_right z aa.le
  have e : x*a ≤ 1-a^2 := by nlinarith only [t,inv]
  have e2 := pow_le_pow_left₀ (mul_nonneg hx.le aa.le) e 2
  have r : 0<1-Real.exp (-x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  rw [div_le_div_iff₀ (sq_pos_of_pos r) (sq_pos_of_pos hx),←a2,one_mul]
  rw [mul_pow] at e2
  linarith only [e2]
end
end Sun.Reflect

namespace Sun.Reflect
open Sun.Saddle Sun.Fixed Sun.Disk Finset Complex Filter Topology
noncomputable section

def chordRatio (q a : ℝ) := 2*q*(1-Real.cos a)/(1-q)^2

def lossAngle (q a : ℝ) := (1+q)/(2*(1-q))*(chordRatio q a/(1+chordRatio q a))

lemma loss_formula {q : ℝ} (h : 0<q) (h1 : q<1) (a : ℝ) :
    Saddle.decay q q (cis a) 1=lossAngle q a := by
  let x := cis a
  have d := sub_pos.mpr h1
  have u := norm_denom h.le h1 (cis_norm a)
  have U : 0<(1-q)^2+2*q*(1-Real.cos a) := add_pos_of_pos_of_nonneg (sq_pos_of_pos d)
    (mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one _)))
  have eq := unit_sq (cis_norm a) q
  have P := Complex.sq_norm_sub_sq_re x
  rw [show ‖x‖=1 from cis_norm a] at P
  have e : normSq (1-(q:ℂ)*x)=(1-q)^2+2*q*(1-x.re) := by
    rw [←Complex.sq_norm];exact eq
  change Saddle.decay q q x 1=_
  simp only [Saddle.decay,Complex.div_re,mul_one,e,Complex.sub_re,Complex.one_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.mul_im,
    Complex.sub_im,Complex.one_im,add_zero,zero_sub]
  simp only [x,cis_re,cis_im] at P ⊢
  unfold lossAngle chordRatio
  rw [show q*Real.sin a * -(q*Real.sin a)= -(q^2)*(Real.sin a)^2 by ring,←P]
  field_simp [d.ne',U.ne']
  all_goals field_simp [show (1-q)^2+q*2*(1-Real.cos a)≠0 by nlinarith only [U]]
  all_goals ring
end
end Sun.Reflect

/-! ## Uniform estimates for the hyperbolic functions -/

namespace Sun.Reflect
open Finset Filter
noncomputable section

lemma sinh_upper {x : ℝ} (hx : 0≤x) (hu : x≤1) :
    Real.sinh x ≤ x/(1-x^2/6) := by
  have r0 : 0≤x^2/6 := by positivity
  have r1 : x^2/6 < 1 := by nlinarith only [pow_le_pow_left₀ hx hu 2]
  let f (k : ℕ) := x^(2*k+1)/((2*k+1).factorial:ℝ)
  have e (k : ℕ) : f (k+1) ≤ f k * (x^2/6) := by
    let n := 2*k+1
    have N : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by dsimp [n];omega)
    have fact : 0<(n.factorial:ℝ) := by positivity
    have t : 6 ≤ ((n:ℝ)+1)*((n:ℝ)+2) := by nlinarith only [N,mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) N]
    change x^(2*(k+1)+1)/((2*(k+1)+1).factorial:ℝ) ≤ (x^n/(n.factorial:ℝ))*(x^2/6)
    rw [show 2*(k+1)+1=n+1+1 by dsimp [n];omega,Nat.factorial_succ,Nat.factorial_succ,show n+1+1=n+2 by omega,pow_add]
    push_cast
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left t (mul_nonneg (pow_nonneg hx n) (sq_nonneg x))]
  have E (k : ℕ) : f k ≤ x*(x^2/6)^k := by
    induction k with
    | zero => simp [f]
    | succ k ih => exact (e k).trans (by rw [pow_succ (x^2/6),←mul_assoc];exact mul_le_mul_of_nonneg_right ih r0)
  have U := (hasSum_geometric_of_lt_one r0 r1).mul_left x
  rw [←div_eq_mul_inv] at U
  exact hasSum_le E (Real.hasSum_sinh x) U

lemma variance_atom {y : ℝ} (hy : 0<y) (h2 : y≤2) :
    (1-y^2/24)^2 ≤ y^2 * (Real.exp (-y)/(1-Real.exp (-y))^2) := by
  let x := y/2
  have xp : 0<x := half_pos hy
  have r : 0<1-x^2/6 := by nlinarith only [pow_le_pow_left₀ xp.le (by dsimp [x];linarith only [h2] : x≤1) 2]
  have e := (le_div_iff₀ r).mp (sinh_upper xp.le (by dsimp [x];linarith only [h2]))
  have a := Real.exp_pos (-x)
  have u := mul_le_mul_of_nonneg_right e a.le
  have v : Real.exp x * Real.exp (-x) = 1 := by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  have v2 : Real.exp (-x)^2 = Real.exp (-y) := by rw [sq,←Real.exp_add];congr 1;dsimp [x];ring
  rw [Real.sinh_eq] at u
  have scaled : (1-y^2/24)*(1-Real.exp (-y)) ≤ y*Real.exp (-x) := by
    rw [←v2,show y=2*x by dsimp [x];ring]
    linear_combination 2*u+(1-x^2/6)*v.symm
  have den := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hy]) : Real.exp (-y)<1)
  have u0 : 0≤1-y^2/24 := by nlinarith only [pow_le_pow_left₀ hy.le h2 2]
  have s := pow_le_pow_left₀ (mul_nonneg u0 den.le) scaled 2
  rw [mul_pow,mul_pow,v2] at s
  rw [←mul_div_assoc,le_div_iff₀ (sq_pos_of_pos den)]
  exact s
end
end Sun.Reflect

namespace Sun.Reflect
open Sun.Saddle Sun.Fixed Sun.Disk Finset Complex
noncomputable section

def incMode (r t : ℝ) := 2*r*(1-Real.cos t)/(1-r)^2
end
end Sun.Reflect

namespace Sun.Reflect
open Real
noncomputable section

lemma sinc_approx (x : ℝ) : 1 - x^2/6 ≤ sinc x := by
  have aux {y : ℝ} (hy : 0<y) : 1 - y^2/6 ≤ sinc y := by
    rw [sinc_of_ne_zero hy.ne', le_div_iff₀ hy]
    linarith only [sin_ge_sub_cube hy.le]
  rcases lt_trichotomy x 0 with h|h|h
  · simpa using aux (neg_pos.mpr h)
  · simp [h]
  · exact aux h

lemma sin_as_sinc (x : ℝ) : sin x = x*sinc x := by
  by_cases h : x=0
  · simp [h]
  rw [sinc_of_ne_zero h, mul_div_cancel₀ _ h]
end
end Sun.Reflect

namespace Sun.Reflect
open Real
noncomputable section

lemma cos_fourth (x : ℝ) : x^2/2-x^4/24 ≤ 1-cos x := by
  have h : 1-(x/2)^2/3 ≤ sinc (x/2)^2 := by
    nlinarith only [sinc_approx (x/2),sq_nonneg (sinc (x/2)-1)]
  have e := cos_two_mul_eq_one_sub (x/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0),sin_as_sinc] at e
  linarith only [e,mul_le_mul_of_nonneg_left h (sq_nonneg x)]

lemma sin_third (x : ℝ) : |sin x - x| ≤ |x|^3/6 := by
  rw [sin_as_sinc,←mul_sub_one,abs_mul,abs_of_nonpos (sub_nonpos.mpr
    ((le_abs_self _).trans (abs_sinc_le_one x)))]
  have e := mul_le_mul_of_nonneg_left (sinc_approx x) (abs_nonneg x)
  rw [pow_succ,sq_abs]
  linarith only [e]
end
end Sun.Reflect

namespace Sun.ColumnArc
open Finset Real Sun.Saddle Sun.Fixed
noncomputable section

lemma unit_log {v : ℝ} (h : 0 ≤ v) (hu : v < 1) (θ : ℝ) :
    log (1+Reflect.incMode v θ) = -2*(centered v θ).re := by
  have u := sub_pos.mpr hu
  have w := norm_denom h hu (cis_norm θ)
  have a : 1+Reflect.incMode v θ = ‖1-(v:ℂ)*cis θ‖^2/(1-v)^2 := by
    rw [unit_sq (cis_norm θ),cis_re,Reflect.incMode,add_div,div_self (pow_ne_zero _ u.ne')]
  rw [a,log_div (by positivity) (by positivity),log_pow,log_pow,single_log h hu]
  push_cast
  ring

lemma subunit_log {t a z : ℝ} (ht : 0 ≤ t) (ha : a ≤ 1) (hp : 0 ≤ z) (h : a*t ≤ z) :
    a*log (1+t) ≤ log (1+z) := by
  rcases le_total 0 a with l|l
  · have e := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr (show (0:ℝ) < 1 by norm_num))
      (Set.mem_Ioi.mpr (show 0 < 1+t by positivity))
      (sub_nonneg.mpr ha) l (by ring)
    simp only [smul_eq_mul,log_one,mul_zero,zero_add] at e
    apply e.trans
    rw [show (1-a)*1+a*(1+t)=1+a*t by ring]
    exact Real.log_le_log (by positivity) (by linarith only [h])
  exact (mul_nonpos_of_nonpos_of_nonneg l (Real.log_nonneg (by linarith))).trans
    (Real.log_nonneg (by linarith))

lemma mode_linear {z : ℝ} (hz : 0 < z) (hu : z ≤ 2) (y : ℝ) :
    (1-z^2*(1+y^2)/12)*y^2 ≤ Reflect.incMode (exp (-z)) (z*y) := by
  let w := exp (-z)/(1-exp (-z))^2
  have b : 0 ≤ w := by unfold w;positivity
  have p : w*z^2 ≤ 1 := by
    have e := mul_le_mul_of_nonneg_right (Reflect.geom_thermal hz) (sq_nonneg z)
    rwa [one_div,inv_mul_cancel₀ (sq_pos_of_pos hz).ne'] at e
  have a := Reflect.variance_atom hz hu
  have v := mul_le_mul_of_nonneg_left (Reflect.cos_fourth (z*y)) b
  change (1-z^2/24)^2 ≤ z^2*w at a
  rw [Reflect.incMode,show 2*exp (-z)*(1-cos (z*y))/(1-exp (-z))^2=2*(w*(1-cos (z*y))) by
    unfold w;ring]
  linarith only [v,mul_le_mul_of_nonneg_right a (sq_nonneg y),
    mul_le_mul_of_nonneg_right p (show 0≤z^2*y^4 by positivity),
    show 0≤z^4*y^2 by positivity]
end
end Sun.ColumnArc

namespace Sun.Reflect
open Sun.Saddle
noncomputable section

def geomPw (p : ℕ) (q : ℝ) (j : ℕ) : ℝ := ((j:ℝ)+1)^p*q^(j+1)

lemma major_alt (p j : ℕ) (q : ℝ) :
    major p q j = ((j+1).ascFactorial p:ℝ)*q^j := by
  simp [major,Nat.ascFactorial_eq_factorial_mul_choose]

theorem sum_geom1 {q : ℝ} (h : 0≤q) (hu : q<1) :
    HasSum (geomPw 1 q) (q/(1-q)^2) := by
  have t := (major_hasSum 1 h hu).mul_left q
  convert t using 1 <;> try rfl
  · funext j
    norm_num [geomPw,major_alt,Nat.ascFactorial,pow_succ q]; ring
  · norm_num [Nat.factorial]; ring

theorem sum_geom2 {q : ℝ} (h : 0≤q) (hu : q<1) :
    HasSum (geomPw 2 q) (q*(1+q)/(1-q)^3) := by
  have t := ((major_hasSum 2 h hu).sub (major_hasSum 1 h hu)).mul_left q
  convert t using 1 <;> try rfl
  · funext j
    norm_num [geomPw,major_alt,Nat.ascFactorial,pow_succ q]; ring
  · norm_num [Nat.factorial]
    field_simp [sub_pos.mpr hu]; ring

theorem sum_geom3 {q : ℝ} (h : 0≤q) (hu : q<1) :
    HasSum (geomPw 3 q) (q*(1+4*q+q^2)/(1-q)^4) := by
  have t := (((major_hasSum 3 h hu).sub ((major_hasSum 2 h hu).mul_left 3)).add
    (major_hasSum 1 h hu)).mul_left q
  convert t using 1 <;> try rfl
  · funext j
    norm_num [geomPw,major_alt,Nat.ascFactorial,pow_succ q]; ring
  · norm_num [Nat.factorial]
    field_simp [sub_pos.mpr hu]; ring

theorem sum_geom4 {q : ℝ} (h : 0≤q) (hu : q<1) :
    HasSum (geomPw 4 q) (q*(1+11*q+11*q^2+q^3)/(1-q)^5) := by
  have t := ((((major_hasSum 4 h hu).sub ((major_hasSum 3 h hu).mul_left 6)).add
    ((major_hasSum 2 h hu).mul_left 7)).sub (major_hasSum 1 h hu)).mul_left q
  convert t using 1 <;> try rfl
  · funext j
    norm_num [geomPw,major_alt,Nat.ascFactorial,pow_succ q]; ring
  · norm_num [Nat.factorial]
    field_simp [sub_pos.mpr hu]; ring
end
end Sun.Reflect

namespace Sun.Reflect
noncomputable section

def sinhPoly (z : ℝ) := 1 + z/6 + z^2/120
set_option maxHeartbeats 1000000 in
lemma fifth_poly {z : ℝ} (hz : 0 ≤ z) :
    (24 + 8*z*sinhPoly z^2)^2 * (1 + z*sinhPoly z^2) ≤ 26^2*sinhPoly z^10 := by
  rw [← sub_nonneg]
  let c := z^4*(z^2-8)^2/100 + z^5*(z^2-6)^2/500
  have p : 0 ≤ c := by dsimp only [c];positivity
  apply p.trans
  rw [←sub_nonneg]
  dsimp only [c,sinhPoly]
  ring_nf
  positivity
end
end Sun.Reflect

namespace Sun.Reflect
open Real Finset
noncomputable section

lemma sinh_lower {x : ℝ} (hx : 0≤x) : x*sinhPoly (x^2) ≤ sinh x := by
  have v := Real.hasSum_sinh x
  have t := v.summable.sum_le_tsum (range 3) (fun i _ => by positivity)
  rw [v.tsum_eq] at t
  norm_num [sum_range_succ,Nat.factorial] at t
  unfold sinhPoly
  linarith only [t]

def ratio (x : ℝ) := x/sinh x

lemma ratio_pos {x : ℝ} (hx : 0<x) : 0 < ratio x :=
  div_pos hx (sinh_pos_iff.mpr hx)

lemma ratio_bound {x : ℝ} (hx : 0<x) : ratio x ≤ 1/sinhPoly (x^2) := by
  have w : 0 < sinhPoly (x^2) := by unfold sinhPoly;positivity
  rw [ratio,div_le_div_iff₀ (sinh_pos_iff.mpr hx) w,one_mul]
  exact sinh_lower hx.le

lemma ratio_cosh {x : ℝ} (hx : 0<x) :
    ratio x ^ 2 * cosh x ^ 2 = ratio x ^ 2 + x^2 := by
  have e := sinh_pos_iff.mpr hx
  rw [cosh_sq,mul_add,mul_one,add_comm]
  congr 1
  unfold ratio
  field_simp

lemma ratio_cubic {x : ℝ} (hx : 0<x) : ratio x ^ 3 * cosh x ≤ 1 := by
  let u := x^2
  let P := sinhPoly u
  have pp : 0<P := by unfold P sinhPoly u;positivity
  have pn : 1+u/6≤P := le_add_of_nonneg_right (by positivity)
  have un : 0≤u := sq_nonneg _
  have w : 1+u/3≤P^2 := by
    nlinarith only [pow_le_pow_left₀ (by positivity : 0≤1+u/6) pn 2, sq_nonneg u]
  have v : 1+u*P^2≤P^6 := by
    have y := mul_le_mul_of_nonneg_right w (show 0≤P^4+P^2+1 by positivity)
    have z := mul_nonneg un (sq_nonneg (P^2-1))
    linarith only [y,z]
  have C : (1/P)^4*((1/P)^2+u) ≤ 1 := by
    field_simp
    linarith only [v]
  have rp := ratio_pos hx
  have b : ratio x≤1/P := ratio_bound hx
  have e := mul_le_mul (pow_le_pow_left₀ rp.le b 4)
    (add_le_add_left (pow_le_pow_left₀ rp.le b 2) u)
    (by positivity) (by positivity)
  have E : (ratio x^3*cosh x)^2 ≤ 1 := by
    rw [show (ratio x^3*cosh x)^2 = ratio x^4 * (ratio x^2 * cosh x^2) by ring,ratio_cosh hx]
    exact e.trans C
  nlinarith only [E,sq_nonneg (ratio x^3*cosh x-1)]

lemma ratio_base {x : ℝ} (hx : 0<x) (hu : x≤1) : 1-x^2/2 ≤ ratio x^3*cosh x := by
  have w : x^2≤1 := by nlinarith only [pow_le_pow_left₀ hx.le hu 2]
  have r : 0<1-x^2/6 := by linarith only [w]
  have e := (le_div_iff₀ r).mp (sinh_upper hx.le hu)
  have a : 1-x^2/6 ≤ ratio x :=
    (le_div_iff₀ (sinh_pos_iff.mpr hx)).mpr (by rwa [mul_comm])
  have u := pow_le_pow_left₀ r.le a 3
  have t := mul_nonneg (show 0 ≤ 18-x^2 by linarith only [w]) (show 0≤x^4 by positivity)
  have v := mul_le_mul_of_nonneg_left (Real.one_le_cosh x) (pow_nonneg (ratio_pos hx).le 3)
  linarith only [t,u,v]
end
end Sun.Reflect

namespace Sun.Reflect
open Real
noncomputable section

lemma ratio_fifth {x : ℝ} (hx : 0<x) :
    (24*ratio x^5 + 8*x^2*ratio x^3)*cosh x ≤ 26 := by
  let u := x^2
  let P := sinhPoly u
  have pp : 0<P := by unfold P sinhPoly u;positivity
  have un : 0≤u := sq_nonneg _
  have w : (24*(1/P)^4+8*u*(1/P)^2)^2*((1/P)^2+u) ≤ 26^2 := by
    field_simp
    linarith only [show (24+8*u*P^2)^2*(1+u*P^2) ≤ 26^2*P^10 from fifth_poly un]
  have rp := ratio_pos hx
  have b : ratio x≤1/P := ratio_bound hx
  have S := pow_le_pow_left₀ rp.le b 2
  have T := add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rp.le b 4) (by norm_num : (0:ℝ)≤24))
    (mul_le_mul_of_nonneg_left S (by positivity : 0≤8*u))
  have E : ((24*ratio x^5 + 8*x^2*ratio x^3)*cosh x)^2 ≤ 26^2 := by
    rw [show ((24*ratio x^5 + 8*x^2*ratio x^3)*cosh x)^2 =
      (24*ratio x^4+8*u*ratio x^2)^2*(ratio x^2*cosh x^2) by unfold u;ring,ratio_cosh hx]
    exact (mul_le_mul (pow_le_pow_left₀ (by positivity) T 2)
      (add_le_add_left S u) (by positivity) (by positivity)).trans w
  nlinarith only [E,sq_nonneg ((24*ratio x^5+8*x^2*ratio x^3)*cosh x-26)]
end
end Sun.Reflect

namespace Sun.Reflect
open Real
noncomputable section

lemma exp_coefs {y : ℝ} (hy : 0<y) :
    let t := ratio (y/2)
    let q := exp (-y)
    t^2 = y^2*q/(1-q)^2 ∧ t*cosh (y/2) = y*(1+q)/(2*(1-q)) := by
  let z := exp (-(y/2))
  have z0 : 0<z := exp_pos _
  have z2 : z^2=exp (-y) := by unfold z;rw [sq,←Real.exp_add];congr 1;ring
  have yp : 0<1-exp (-y) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hy))
  have h : exp (y/2)*z=1 := by unfold z;rw [←Real.exp_add,add_neg_cancel,exp_zero]
  have e : sinh (y/2)*z=(1-exp (-y))/2 := by
    rw [sinh_eq,←z2]
    change (exp (y/2)-z)/2*z=_
    linarith only [h]
  have f : cosh (y/2)*z=(1+exp (-y))/2 := by
    rw [cosh_eq,←z2]
    change (exp (y/2)+z)/2*z=_
    linarith only [h]
  have b : ratio (y/2)=y*z/(1-exp (-y)) := by
    rw [ratio,div_eq_div_iff (sinh_pos_iff.mpr (half_pos hy)).ne' yp.ne']
    linear_combination -y*e
  dsimp only
  rw [b,div_pow,mul_pow,z2]
  exact ⟨rfl,by field_simp;linarith only [f,congrArg (fun a => y*a) f]⟩

lemma geom2_ratio {y : ℝ} (hy : 0<y) :
    let q := exp (-y)
    y^3*(q*(1+q)/(1-q)^3) = 2*(ratio (y/2)^3*cosh (y/2)) := by
  intro q
  have e := exp_coefs hy
  have hq : 0<1-q := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hy))
  rw [show ratio (y/2)^3*cosh (y/2) = ratio (y/2)^2*(ratio (y/2)*cosh (y/2)) by ring,e.1,e.2]
  dsimp only [q] at hq ⊢
  field_simp

lemma geom3_ratio {y : ℝ} (hy : 0<y) :
    let q := exp (-y)
    y^4*(q*(1+4*q+q^2)/(1-q)^4) =
    6*ratio (y/2)^4 + 4*(y/2)^2*ratio (y/2)^2 := by
  intro q
  have e := exp_coefs hy
  have hq : 0<1-q := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hy))
  rw [show ratio (y/2)^4=(ratio (y/2)^2)^2 by ring,e.1]
  dsimp only [q] at hq ⊢
  field_simp
  ring

lemma geom4_ratio {y : ℝ} (hy : 0<y) :
    let q := exp (-y)
    y^5*(q*(1+11*q+11*q^2+q^3)/(1-q)^5) =
    (24*ratio (y/2)^5 + 8*(y/2)^2*ratio (y/2)^3)*cosh (y/2) := by
  intro q
  have e := exp_coefs hy
  have hq : 0<1-q := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hy))
  rw [show (24*ratio (y/2)^5 + 8*(y/2)^2*ratio (y/2)^3)*cosh (y/2) =
    (24*(ratio (y/2)^2)^2+8*(y/2)^2*ratio (y/2)^2)*(ratio (y/2)*cosh (y/2)) by ring,e.1,e.2]
  dsimp only [q] at hq ⊢
  field_simp
  ring
end
end Sun.Reflect

namespace Sun.Reflect
open Real Sun.Saddle
noncomputable section

def atomPw (p : ℕ) (z : ℝ) := z^(p+1) * ∑' j,geomPw p (exp (-z)) j

lemma geomPw_sum (p : ℕ) {q : ℝ} (hq : 0≤q) (hu : q<1) : Summable (geomPw p q) := by
  refine Summable.of_nonneg_of_le (fun j => by unfold geomPw;positivity) ?_
    ((major_hasSum p hq hu).mul_right q).summable
  intro j
  rw [geomPw,pow_succ,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (major_ge p j hq) hq

lemma atomPw_nn (p : ℕ) {z : ℝ} (hz : 0<z) : 0 ≤ atomPw p z := by
  unfold atomPw
  exact mul_nonneg (by positivity) (tsum_nonneg fun j => by unfold geomPw;positivity)

lemma atomPw1 {z : ℝ} (hz : 0<z) : atomPw 1 z ≤ 1 := by
  have h := (sum_geom1 (exp_pos _).le (exp_lt_one_iff.mpr (neg_neg_of_pos hz))).tsum_eq
  rw [atomPw,h]
  have e := mul_le_mul_of_nonneg_left (geom_thermal hz) (sq_nonneg z)
  rw [mul_one_div,div_self (sq_pos_of_pos hz).ne'] at e
  exact e

lemma atomPw2_eq {z : ℝ} (hz : 0<z) : atomPw 2 z = 2*(ratio (z/2)^3*cosh (z/2)) := by
  rw [atomPw,(sum_geom2 (exp_pos _).le (exp_lt_one_iff.mpr (neg_neg_of_pos hz))).tsum_eq]
  exact geom2_ratio hz

lemma atomPw2 {z : ℝ} (hz : 0<z) : atomPw 2 z ≤ 2 := by
  rw [atomPw2_eq hz]
  linarith only [ratio_cubic (half_pos hz)]

lemma atomPw2_lower {z : ℝ} (hz : 0<z) (hu : z≤2) : 2-z^2/4 ≤ atomPw 2 z := by
  rw [atomPw2_eq hz]
  linarith only [ratio_base (half_pos hz) (by linarith only [hu])]

lemma atomPw4 {z : ℝ} (hz : 0<z) : atomPw 4 z ≤ 26 := by
  rw [atomPw,(sum_geom4 (exp_pos _).le (exp_lt_one_iff.mpr (neg_neg_of_pos hz))).tsum_eq]
  exact (geom4_ratio hz).trans_le (ratio_fifth (half_pos hz))
end
end Sun.Reflect

namespace Sun.Reflect
open Real
noncomputable section

def ix (j : ℕ) : ℝ := (j:ℝ)+1

lemma ix_ge (j : ℕ) : 1 ≤ ix j := le_add_of_nonneg_left (Nat.cast_nonneg _)

lemma ix_pos (j : ℕ) : 0 < ix j := zero_lt_one.trans_le (ix_ge j)

def tile (d : ℝ) (p s : ℕ) (t : ℕ × ℕ) : ℝ :=
  ix t.1 ^ p * ix t.2 ^ s * ((exp (-d))^(t.1+1))^(t.2+1)

def tileSum (d : ℝ) (p s : ℕ) := ∑' t,tile d p s t

lemma tile_nn (d : ℝ) (p s : ℕ) (t : ℕ × ℕ) : 0 ≤ tile d p s t := by
  unfold tile ix;positivity

lemma tile_swap (d : ℝ) (p s : ℕ) : (fun t : ℕ × ℕ => tile d p s t.swap) = tile d s p := by
  funext t
  simp only [tile,Prod.fst_swap,Prod.snd_swap,pow_right_comm _ (t.2+1) (t.1+1),mul_comm (ix t.2^p)]

lemma tileSum_swap (d : ℝ) (p s : ℕ) : tileSum d s p = tileSum d p s := by
  unfold tileSum
  rw [←tile_swap d p s]
  exact (Equiv.prodComm ℕ ℕ).tsum_eq _

lemma tile_row {d : ℝ} (hd : 0<d) (p s j : ℕ) :
    HasSum (fun l => tile d p s (j,l)) (ix j ^ p * ∑' l, geomPw s (exp (- (d*ix j))) l) := by
  have ixj := ix_pos j
  have u := mul_pos hd ixj
  have e := (geomPw_sum s (exp_pos _).le (exp_lt_one_iff.mpr (neg_neg_of_pos u))).hasSum
  apply (e.mul_left (ix j ^ p)).congr_fun
  intro l
  have a : (exp (-d))^(j+1) = exp (-(d*ix j)) := by
    rw [←Real.exp_nat_mul,Nat.cast_add_one,ix]
    congr 1;ring
  simp only [tile,geomPw,a,ix,mul_assoc]
end
end Sun.Reflect

namespace Sun.Reflect
open Finset Real Filter Topology
noncomputable section

def invsq (j : ℕ) : ℝ := 1/((j:ℝ)+1)^2

lemma sum_invsq : HasSum invsq (π^2/6) := by
  have hh := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  change HasSum (fun j : ℕ => 1/((j:ℝ)+1)^2) _
  simpa using hh

lemma invsq_small : π^2/6 ≤ 329/200 := by
  linarith only [pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 2]

lemma invsq_start (m : ℕ) (hm : 0 < m) :
    π^2/6 - 1/(m:ℝ) ≤ ∑ j ∈ range m, invsq j := by
  let t (j : ℕ) : ℝ := 1/((j:ℝ)+m)
  have b (j : ℕ) : invsq (j+m) ≤ t j - t (j+1) := by
    unfold t invsq
    push_cast
    rw [show (j:ℝ)+1+m=j+(m:ℝ)+1 by ring]
    have v : 0 < (j:ℝ)+m := by positivity
    field_simp
    linarith
  have l (k : ℕ) : ∑ j ∈ range k, invsq (j+m) ≤ 1/(m:ℝ) := by
    have e := sum_le_sum (s:=range k) (fun j _ => b j)
    rw [sum_range_sub'] at e
    have eg : t 0=1/(m:ℝ) := by simp [t]
    rw [eg] at e
    exact e.trans (sub_le_self _ (by unfold t;positivity))
  have u := ((hasSum_nat_add_iff' m).mpr sum_invsq).tendsto_sum_nat
  have e := le_of_tendsto u (Eventually.of_forall l)
  linarith only [e]
end
end Sun.Reflect

namespace Sun.Reflect
open Real Finset
noncomputable section

def shell (d : ℝ) (p : ℕ) (j : ℕ) := atomPw (p+1) (d*ix j) * invsq j

lemma shell_nn {d : ℝ} (hd : 0<d) (p j : ℕ) : 0 ≤ shell d p j :=
  mul_nonneg (atomPw_nn _ (mul_pos hd (ix_pos j))) (by unfold invsq;positivity)

lemma shell_row {d : ℝ} (hd : 0<d) (p j : ℕ) :
    d^(p+2) * (∑' l,tile d p (p+1) (j,l)) = shell d p j := by
  rw [(tile_row hd p (p+1) j).tsum_eq,shell,atomPw,mul_pow]
  have v := ix_pos j
  rw [show invsq j = 1/(ix j)^2 by rfl,pow_add (ix j) p 2]
  field_simp

lemma shell_upper {d B : ℝ} (hd : 0<d) {p : ℕ}
    (h : ∀ {z : ℝ}, 0<z → atomPw (p+1) z ≤ B) (j : ℕ) :
    shell d p j ≤ B*invsq j :=
  mul_le_mul_of_nonneg_right (h (mul_pos hd (ix_pos j))) (by unfold invsq;positivity)

lemma tile_shell {d B : ℝ} (hd : 0<d) (p : ℕ) (b : 0≤B)
    (h : ∀ {z : ℝ}, 0<z → atomPw (p+1) z ≤ B) :
    Summable (tile d p (p+1)) ∧ Summable (shell d p) ∧
    d^(p+2)*tileSum d p (p+1) = ∑' j,shell d p j ∧
    d^(p+2)*tileSum d p (p+1) ≤ B*(329/200) := by
  have A := sum_invsq.mul_left B
  have hs := Summable.of_nonneg_of_le (shell_nn hd p) (shell_upper hd h) A.summable
  have hu : Summable (tile d p (p+1)) := by
    apply (summable_prod_of_nonneg (fun t => tile_nn _ _ _ t)).mpr
    refine ⟨fun j => (tile_row hd _ _ j).summable,?_⟩
    rw [←summable_mul_left_iff (show d^(p+2)≠0 by positivity)]
    exact hs.congr (fun j => (shell_row hd p j).symm)
  have e : d^(p+2)*tileSum d p (p+1) = ∑' j,shell d p j := by
    rw [tileSum,hu.tsum_prod,←tsum_mul_left]
    exact tsum_congr (shell_row hd p)
  refine ⟨hu,hs,e,?_⟩
  rw [e]
  exact (hasSum_le (shell_upper hd h) hs.hasSum A).trans
    (mul_le_mul_of_nonneg_left invsq_small b)
end
end Sun.Reflect

/-! ## Taylor bounds near the center of the integral -/

namespace Sun.ColumnArc
open Real Sun.Saddle Sun.Fixed Sun.Reflect Finset
noncomputable section

lemma sin_fifth {x : ℝ} (hx : 0≤x) :
    x - x^3/6 ≤ sin x ∧ sin x ≤ x - x^3/6 + x^5/120 := by
  have e := (abs_le.mp (sin_third x)).1
  rw [abs_of_nonneg hx] at e
  refine ⟨by linarith only [e],?_⟩
  have v : Monotone (fun z : ℝ => z - z^3/6 + z^5/120 - sin z) := by
    apply monotone_of_hasDerivAt_nonneg (f':=fun z => 1-3*z^2/6+5*z^4/120-cos z)
    · intro z
      have e := (((hasDerivAt_id' z).sub (((hasDerivAt_id' z).pow 3).div_const 6)).add
        (((hasDerivAt_id' z).pow 5).div_const 120)).sub (hasDerivAt_sin z)
      norm_num at e
      exact e
    intro z
    change 0 ≤ 1-3*z^2/6+5*z^4/120-cos z
    linarith only [cos_fourth z]
  have w := v hx
  norm_num at w
  linarith only [w]

lemma atom_series {z : ℝ} (hz : 0<z) (y : ℝ) (p : ℕ) :
    HasSum (fun j : ℕ => rate (exp (-z)) j * (ix j*(z*y))^(p+1))
      (atomPw p z * y^(p+1)) := by
  have r := (geomPw_sum p (exp_pos _).le (exp_lt_one_iff.mpr (neg_neg_of_pos hz))).hasSum
  apply ((r.mul_left (z^(p+1))).mul_right (y^(p+1))).congr_fun
  intro j
  simp only [rate,geomPw,ix,mul_pow,pow_succ ((j:ℝ)+1)]
  field_simp

theorem atom_re {z : ℝ} (hz : 0<z) (y : ℝ) :
    atomPw 1 z * y^2/2 - atomPw 3 z * y^4/24 ≤ -(centered (exp (-z)) (z*y)).re ∧
    -(centered (exp (-z)) (z*y)).re ≤ atomPw 1 z * y^2/2 := by
  have a := Complex.hasSum_re (single_series (exp_pos _).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos hz)) (z*y))
  have b := (atom_series hz y 1).div_const 2
  have c := (atom_series hz y 3).div_const 24
  constructor
  · apply hasSum_le _ (b.sub c) a.neg
    intro j
    simp only [re_error,ix]
    linarith only [mul_le_mul_of_nonneg_left (cos_fourth (((j:ℝ)+1)*(z*y)))
      (show 0 ≤ rate (exp (-z)) j by unfold rate; positivity)]
  apply hasSum_le _ a.neg b
  intro j
  simp only [re_error,ix]
  linarith only [mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x:=((j:ℝ)+1)*(z*y)))
    (show 0 ≤ rate (exp (-z)) j by unfold rate; positivity)]

theorem atom_im {z y : ℝ} (hz : 0<z) (hy : 0≤y) :
    atomPw 2 z * y^3/6 - atomPw 4 z * y^5/120 ≤ -(centered (exp (-z)) (z*y)).im ∧
    -(centered (exp (-z)) (z*y)).im ≤ atomPw 2 z * y^3/6 := by
  have a := Complex.hasSum_im (single_series (exp_pos _).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos hz)) (z*y))
  have b := (atom_series hz y 2).div_const 6
  have c := (atom_series hz y 4).div_const 120
  constructor
  · apply hasSum_le _ (b.sub c) a.neg
    intro j
    simp only [im_error,ix]
    have h := (sin_fifth (show 0≤((j:ℝ)+1)*(z*y) by positivity)).2
    linarith only [mul_le_mul_of_nonneg_left h
      (show 0 ≤ rate (exp (-z)) j by unfold rate; positivity)]
  apply hasSum_le _ a.neg b
  intro j
  simp only [im_error,ix]
  have h := (sin_fifth (show 0≤((j:ℝ)+1)*(z*y) by positivity)).1
  linarith only [mul_le_mul_of_nonneg_left h
    (show 0 ≤ rate (exp (-z)) j by unfold rate; positivity)]
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.Saddle Sun.Fixed Sun.Reflect Finset
noncomputable section

def scaleSum (d : ℝ) (k p : ℕ) := ∑ j ∈ range k, atomPw p (d*ix j)

lemma scale_nn {d : ℝ} (hd : 0<d) (k p : ℕ) : 0 ≤ scaleSum d k p :=
  sum_nonneg fun j _ => atomPw_nn p (mul_pos hd (ix_pos j))

lemma scale_cap {d T : ℝ} (hd : 0<d) {p : ℕ} (k : ℕ)
    (h : ∀ {z : ℝ}, 0<z → atomPw p z ≤ T) :
    scaleSum d k p ≤ k*T := by
  apply le_trans (sum_le_sum (s:=range k) (fun j _ => h (mul_pos hd (ix_pos j))))
  rw [sum_const,card_range,nsmul_eq_mul]

lemma scale_exp (d : ℝ) (j : ℕ) : exp (-d)^(j+1) = exp (-(d*ix j)) := by
  rw [← Real.exp_nat_mul,Nat.cast_add_one,ix]
  congr 1
  ring

lemma log_central {d : ℝ} (hd : 0<d) (k : ℕ) (y : ℝ) :
    scaleSum d k 1 * y^2/2 - scaleSum d k 3 * y^4/24 ≤
      -(residual (exp (-d)) k (d*y)).re ∧
    -(residual (exp (-d)) k (d*y)).re ≤ scaleSum d k 1 * y^2/2 := by
  simp only [scaleSum,sum_mul,Finset.sum_div,←sum_sub_distrib,Fixed.residual,
    Complex.re_sum,←sum_neg_distrib,scale_exp]
  have w (j : ℕ) : ((j:ℝ)+1)*(d*y)=(d*ix j)*y := by unfold ix;ring
  simp_rw [w]
  exact ⟨sum_le_sum fun j _ => (atom_re (mul_pos hd (ix_pos j)) y).1,
    sum_le_sum fun j _ => (atom_re (mul_pos hd (ix_pos j)) y).2⟩

lemma arg_central {d y : ℝ} (hd : 0<d) (k : ℕ) (hy : 0≤y) :
    scaleSum d k 2 * y^3/6 - scaleSum d k 4 * y^5/120 ≤
      -(residual (exp (-d)) k (d*y)).im ∧
    -(residual (exp (-d)) k (d*y)).im ≤ scaleSum d k 2 * y^3/6 := by
  simp only [scaleSum,sum_mul,Finset.sum_div,←sum_sub_distrib,Fixed.residual,
    Complex.im_sum,←sum_neg_distrib,scale_exp]
  have w (j : ℕ) : ((j:ℝ)+1)*(d*y)=(d*ix j)*y := by unfold ix;ring
  simp_rw [w]
  exact ⟨sum_le_sum fun j _ => (atom_im (mul_pos hd (ix_pos j)) hy).1,
    sum_le_sum fun j _ => (atom_im (mul_pos hd (ix_pos j)) hy).2⟩
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.Saddle Sun.Fixed Sun.Reflect Finset
noncomputable section

lemma atom_zero {z : ℝ} (hz : 0<z) : atomPw 0 z = z*exp (-z)/(1-exp (-z)) := by
  let v := exp (-z)
  have u : v < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos hz)
  have a : HasSum (geomPw 0 v) (v/(1-v)) := by
    unfold geomPw
    simpa only [v,pow_zero,one_mul,pow_succ',div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one (exp_pos _).le u).mul_left v
  unfold atomPw
  rw [a.tsum_eq,pow_one,←mul_div_assoc]

lemma thermal_one {z : ℝ} (hz : 0<z) : 2*(1-exp (-z)) ≤ z*(1+exp (-z)) := by
  let v := exp (-z)
  have p : 0 < v := exp_pos _
  have u : v < 1 := exp_lt_one_iff.mpr (by linarith)
  let r := (1-v)/(1+v)
  have s : 0 ≤ r := div_nonneg (sub_nonneg.mpr u.le) (by positivity)
  have g : r < 1 := (div_lt_one (by positivity : 0 < 1+v)).mpr (by linarith)
  have b := Real.sum_range_le_log_div s g 1
  have f : (1+r)/(1-r) = 1/v := by
    rw [div_eq_div_iff (sub_pos.mpr g).ne' p.ne']
    unfold r
    have w : 0 < 1+v := by positivity
    field_simp
    ring
  rw [f,show 1/v = exp z by simp [v,exp_neg],log_exp] at b
  norm_num at b
  unfold r at b
  field_simp at b
  change 2*(1-v) ≤ z*(1+v)
  linarith only [b]

lemma atom_mean {z : ℝ} (hz : 0<z) : 1-z/2 ≤ atomPw 0 z ∧ atomPw 0 z ≤ atomPw 1 z := by
  have t := exp_pos (-z)
  have p := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hz))
  rw [atom_zero hz]
  constructor
  · rw [le_div_iff₀ p]
    linarith only [thermal_one hz]
  rw [atomPw,(sum_geom1 t.le (sub_pos.mp p)).tsum_eq]
  have e := Real.add_one_le_exp (-z)
  field_simp
  norm_num only [Nat.reduceAdd]
  linarith only [mul_le_mul_of_nonneg_left e hz.le]

lemma atom_skew {z : ℝ} (hz : 0<z) : 2*atomPw 1 z ≤ atomPw 2 z := by
  have t := exp_pos (-z)
  have p := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hz))
  rw [atomPw,(sum_geom1 t.le (sub_pos.mp p)).tsum_eq,atomPw,
    (sum_geom2 t.le (sub_pos.mp p)).tsum_eq]
  field_simp
  norm_num only [Nat.reduceAdd]
  linarith only [mul_le_mul_of_nonneg_left (thermal_one hz) (sq_nonneg z)]

lemma atom_grow {z : ℝ} (hz : 0<z) (p : ℕ) : z*atomPw p z ≤ atomPw (p+1) z := by
  have h (p : ℕ) := geomPw_sum p (exp_pos _).le (exp_lt_one_iff.mpr (neg_neg_of_pos hz))
  have e : ∑' j, geomPw p (exp (-z)) j ≤ ∑' j, geomPw (p+1) (exp (-z)) j := by
    apply (h p).tsum_le_tsum _ (h (p+1))
    intro j
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact pow_le_pow_right₀ (ix_ge j) (by omega)
  rw [atomPw,atomPw,pow_succ' z (p+1),←mul_assoc]
  exact mul_le_mul_of_nonneg_left e (by positivity)

lemma scale_mean {d : ℝ} (hd : 0<d) (k : ℕ) : scaleSum d k 0 = d*(mean (exp (-d)) k - k) := by
  rw [mean,add_sub_cancel_left,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [atom_zero (mul_pos hd (ix_pos j)),meanTerm,scale_exp,Nat.cast_add_one,ix]
  ring

lemma skew_ge {d : ℝ} (hd : 0<d) (k : ℕ) : 2*scaleSum d k 1 ≤ scaleSum d k 2 := by
  rw [scaleSum,mul_sum]
  exact sum_le_sum fun j _ => atom_skew (mul_pos hd (ix_pos j))
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.Saddle Sun.Reflect Finset
noncomputable section

lemma tight_four {z : ℝ} (hz : 0≤z) :
    6+4*z*sinhPoly z^2 ≤ 6.1*sinhPoly z^4 := by
  rw [←sub_nonneg]
  let c := (z^2-3)^2/100 + 3*z*(z-4/3)^2/100
  have p : 0≤c := by dsimp [c]; positivity
  apply p.trans
  rw [←sub_nonneg]
  dsimp [sinhPoly,c]
  ring_nf
  positivity

lemma tight_six {z : ℝ} (hz : 0≤z) :
    120+120*z*sinhPoly z^2+16*z^2*sinhPoly z^4 ≤ 160*sinhPoly z^6 := by
  rw [←sub_nonneg]
  unfold sinhPoly
  ring_nf
  positivity

lemma tight_atom3 {z : ℝ} (hz : 0<z) : atomPw 3 z ≤ 6.1 := by
  rw [atomPw,(sum_geom3 (exp_pos _).le (exp_lt_one_iff.mpr (neg_neg_of_pos hz))).tsum_eq,
    geom3_ratio hz]
  let x := z/2
  have hx : 0<x := half_pos hz
  let u := x^2
  let P := sinhPoly u
  have pp : 0<P := by unfold P sinhPoly u;positivity
  have un : 0≤u := sq_nonneg _
  have w : 6*(1/P)^4 + 4*u*(1/P)^2 ≤ 6.1 := by
    field_simp
    linarith only [show 6+4*u*P^2 ≤ 6.1*P^4 from tight_four un]
  have rp := ratio_pos hx
  have b : ratio x≤1/P := ratio_bound hx
  exact (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rp.le b 4) (by norm_num : (0:ℝ)≤6))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rp.le b 2) (by positivity : 0≤4*u))).trans w

lemma sum_geom5 {q : ℝ} (h : 0≤q) (hu : q<1) :
    HasSum (geomPw 5 q) (q*(1+26*q+66*q^2+26*q^3+q^4)/(1-q)^6) := by
  have t := (((((major_hasSum 5 h hu).sub ((major_hasSum 4 h hu).mul_left 10)).add
    ((major_hasSum 3 h hu).mul_left 25)).sub ((major_hasSum 2 h hu).mul_left 15)).add
    (major_hasSum 1 h hu)).mul_left q
  convert t using 1 <;> try rfl
  · funext j
    norm_num [geomPw,major_alt,Nat.ascFactorial,pow_succ q]; ring
  · norm_num [Nat.factorial]
    field_simp [sub_pos.mpr hu]; ring

lemma atom5_ratio {z : ℝ} (hz : 0<z) :
    atomPw 5 z =
    120*ratio (z/2)^6 + 120*(z/2)^2*ratio (z/2)^4 + 16*((z/2)^2)^2*ratio (z/2)^2 := by
  rw [atomPw,(sum_geom5 (exp_pos _).le (exp_lt_one_iff.mpr (neg_neg_of_pos hz))).tsum_eq,
    show ratio (z/2)^6=(ratio (z/2)^2)^3 by ring,
    show ratio (z/2)^4=(ratio (z/2)^2)^2 by ring,(exp_coefs hz).1]
  have hq : 0<1-exp (-z) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hz))
  field_simp
  ring

lemma tight_atom5 {z : ℝ} (hz : 0<z) : atomPw 5 z ≤ 160 := by
  rw [atom5_ratio hz]
  let x := z/2
  have hx : 0<x := half_pos hz
  let u := x^2
  let P := sinhPoly u
  have pp : 0<P := by unfold P sinhPoly u;positivity
  have un : 0≤u := sq_nonneg _
  have w : 120*(1/P)^6 + 120*u*(1/P)^4 +16*u^2*(1/P)^2 ≤ 160 := by
    field_simp
    linarith only [show 120+120*u*P^2+16*u^2*P^4 ≤ 160*P^6 from tight_six un]
  have rp := ratio_pos hx
  have b : ratio x≤1/P := ratio_bound hx
  exact (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rp.le b 6) (by norm_num : (0:ℝ)≤120))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rp.le b 4) (by positivity : 0≤120*u)))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rp.le b 2) (by positivity : 0≤16*u^2))).trans w
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.Saddle Sun.Reflect Finset
noncomputable section

def seriesAtom (d : ℝ) (p j : ℕ) := atomPw p (d*ix j)

def fullScale (d : ℝ) (p : ℕ) := ∑' j, seriesAtom d p j

theorem full_shell {d B : ℝ} (hd : 0<d) (p : ℕ) (b : 0≤B)
    (h : ∀ {z : ℝ}, 0<z → atomPw (p+1) z ≤ B) :
    HasSum (seriesAtom d p) (fullScale d p) ∧
    d*fullScale d p = ∑' j,shell d p j ∧ d*fullScale d p ≤ B*1.645 := by
  obtain ⟨a,_,e,w⟩ := tile_shell hd p b h
  have s := a.prod_symm
  rw [tile_swap] at s
  have t := s.tsum_prod
  have v (j : ℕ) : d^(p+1) * (∑' l,tile d (p+1) p (j,l)) = seriesAtom d p j := by
    rw [(tile_row hd _ _ j).tsum_eq,seriesAtom,atomPw,mul_pow,mul_assoc]
  have u : HasSum (seriesAtom d p) (d^(p+1)*tileSum d (p+1) p) := by
    rw [tileSum,t]
    exact (s.prod.hasSum.mul_left _).congr_fun (fun j => (v j).symm)
  have f : fullScale d p = d^(p+1)*tileSum d (p+1) p := u.tsum_eq
  rw [f,←mul_assoc,←pow_succ',tileSum_swap d p (p+1)]
  exact ⟨by rw [tileSum_swap d (p+1) p]; exact u,e,by linarith only [w]⟩

lemma full_var {d : ℝ} (hd : 0<d) (hu : d ≤ 0.041) :
    HasSum (seriesAtom d 1) (fullScale d 1) ∧
    3.226 ≤ d*fullScale d 1 ∧ d*fullScale d 1 ≤ 3.29 := by
  obtain ⟨a,b,u⟩ := full_shell hd 1 (by norm_num : (0:ℝ)≤2) atomPw2
  obtain ⟨_,s,_,_⟩ := tile_shell hd 1 (by norm_num : (0:ℝ)≤2) atomPw2
  refine ⟨a,?_,by linarith only [u]⟩
  have h (j : ℕ) (hj : j∈range 48) : 2*invsq j-d^2/4 ≤ shell d 1 j := by
    have t := ix_pos j
    have r : ix j ≤ 48 := by
      unfold ix; exact_mod_cast (show j+1 ≤ 48 by simpa using mem_range.mp hj)
    have z : d*ix j≤2 := (mul_le_mul hu r t.le (by norm_num)).trans (by norm_num)
    have e := mul_le_mul_of_nonneg_right (atomPw2_lower (mul_pos hd t) z)
      (show 0 ≤ invsq j by unfold invsq;positivity)
    apply le_trans _ e
    rw [show invsq j=1/(ix j)^2 by rfl]
    field_simp
    linarith
  have e := (sum_le_sum h).trans (s.sum_le_tsum _ (fun j _ => shell_nn hd 1 j))
  rw [sum_sub_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul,←b] at e
  have c := invsq_start 48 (by decide)
  norm_num only [Nat.cast_ofNat] at c e
  linarith only [e,c,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3.1415) Real.pi_gt_d4.le 2,
    pow_le_pow_left₀ hd.le hu 2]

lemma remove_tail {d c : ℝ} {p k : ℕ}
    (b : HasSum (seriesAtom d 1) (fullScale d 1))
    (s : HasSum (seriesAtom d p) (fullScale d p))
    (h : fullScale d p ≤ c * fullScale d 1)
    (w : ∀ j, k ≤ j → c * seriesAtom d 1 j ≤ seriesAtom d p j) :
    scaleSum d k p ≤ c * scaleSum d k 1 := by
  have u := hasSum_le (fun j => w (j+k) (by omega))
    ((hasSum_nat_add_iff' k).mpr (b.mul_left c)) ((hasSum_nat_add_iff' k).mpr s)
  rw [←mul_sum] at u
  change fullScale d p - scaleSum d k p ≥ c * fullScale d 1 - c * scaleSum d k 1 at u
  linarith only [u,h]
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.Saddle Sun.Fixed Sun.Reflect Finset
noncomputable section

lemma sinh_linear {x : ℝ} (hx : 0≤x) :
    (1-x^2/6)*sinh x ≤ x := by
  let f (k : ℕ) := x^(2*k+1)/((2*k+1).factorial:ℝ)
  have e (k : ℕ) : f (k+1) ≤ f k * (x^2/6) := by
    let n := 2*k+1
    have N : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by dsimp [n];omega)
    have fact : 0<(n.factorial:ℝ) := by positivity
    have t : 6 ≤ ((n:ℝ)+1)*((n:ℝ)+2) := by nlinarith only [N,mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) N]
    change x^(2*(k+1)+1)/((2*(k+1)+1).factorial:ℝ) ≤ (x^n/(n.factorial:ℝ))*(x^2/6)
    rw [show 2*(k+1)+1=n+1+1 by dsimp [n];omega,Nat.factorial_succ,Nat.factorial_succ,show n+1+1=n+2 by omega,pow_add]
    push_cast
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left t (mul_nonneg (pow_nonneg hx n) (sq_nonneg x))]
  have a : HasSum f (sinh x) := hasSum_sinh x
  have b := hasSum_le e ((hasSum_nat_add_iff' 1).mpr a) (a.mul_right (x^2/6))
  simp only [sum_range_one,show f 0=x by simp [f]] at b
  linarith only [b]

lemma atom1_eq {z : ℝ} (hz : 0<z) : atomPw 1 z = ratio (z/2)^2 := by
  rw [atomPw,(sum_geom1 (exp_pos _).le (exp_lt_one_iff.mpr (neg_neg_of_pos hz))).tsum_eq,
    (exp_coefs hz).1]
  ring

lemma atom1_lo {z : ℝ} (hz : 0<z) : 1-z^2/12 ≤ atomPw 1 z := by
  have a := half_pos hz
  have r : 1-(z/2)^2/6 ≤ ratio (z/2) :=
    (le_div_iff₀ (sinh_pos_iff.mpr a)).mpr (sinh_linear a.le)
  rw [atom1_eq hz]
  linarith only [r,sq_nonneg (ratio (z/2)-1)]

lemma squares (r : ℕ) :
    ∑ j ∈ range r, (ix j)^2 = (r:ℝ)*(r+1:ℝ)*(2*r+1:ℝ)/6 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ,ih,ix,Nat.cast_add_one]
    ring

lemma var_pile {d : ℝ} (hd : 0<d) (r : ℕ) :
    (r:ℝ) - d^2 * r*(r+1:ℝ)*(2*r+1:ℝ)/72 ≤ scaleSum d r 1 := by
  have e := sum_le_sum (s:=range r) (fun j _ => atom1_lo (mul_pos hd (ix_pos j)))
  simp_rw [mul_pow] at e
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,←Finset.sum_div,←mul_sum,
      squares] at e
  exact le_trans (le_of_eq (by ring)) e

lemma scale_grow {d : ℝ} (hd : 0<d) {r k : ℕ} (hr : r ≤ k) (p : ℕ) :
    scaleSum d r p ≤ scaleSum d k p :=
  sum_le_sum_of_subset_of_nonneg (range_mono hr) (fun j _ _ => atomPw_nn p (mul_pos hd (ix_pos j)))

lemma pile_factor {d : ℝ} (hd : 0<d) {k : ℕ} (hk : 48 ≤ k) :
    (k:ℝ) * (1 - (k*d)^2/34) ≤ scaleSum d k 1 := by
  have h : (48:ℝ)≤k := by exact_mod_cast hk
  have e : (k+1:ℝ)*(2*k+1:ℝ) ≤ (72/34:ℝ)*k^2 := by
    nlinarith only [h,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) k)]
  apply le_trans _ (var_pile hd k)
  linarith only [mul_le_mul_of_nonneg_left e (show 0≤d^2*k by positivity)]
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.Saddle Sun.Fixed Sun.Reflect Finset
noncomputable section

lemma atom_steps {z : ℝ} (hz : 0<z) (p : ℕ) : z^p * atomPw 1 z ≤ atomPw (p+1) z := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih hz.le).trans (atom_grow hz _)

theorem scale_bound {d : ℝ} {k : ℕ} (hd : 0<d) (hu : d ≤ 0.041) (hk : 48 ≤ k)
    (p : ℕ) {M L T c : ℝ} (hp : 0≤M) (ht : 0≤T) (hc : 0≤c)
    (hm : ∀ {z : ℝ}, 0<z → atomPw (p+2) z ≤ M)
    (hl : ∀ {z : ℝ}, 0<z → atomPw (p+1) z ≤ L)
    (hm' : 1.645*M ≤ c*3.226) (hl' : L ≤ c*(1-T^2/34)) (ht' : c ≤ T^p) :
    scaleSum d k (p+1) ≤ c * scaleSum d k 1 := by
  rcases le_total (k*d) T with h|h
  · apply (scale_cap hd k hl).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (pile_factor hd hk) hc)
    have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) hc
    exact (mul_le_mul_of_nonneg_left (show L ≤ c * (1-(k*d)^2/34)
      by linarith only [hl',a]) (Nat.cast_nonneg k)).trans_eq (by ring)
  obtain ⟨b,r,_⟩ := full_var hd hu
  obtain ⟨s,_,w⟩ := full_shell hd (p+1) hp hm
  apply remove_tail b s
  · apply le_of_mul_le_mul_left _ hd
    linarith only [w,hm',mul_le_mul_of_nonneg_left r hc]
  intro j hj
  have a : T ≤ d*ix j := by
    rw [mul_comm]
    exact h.trans (mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr hj).trans (le_add_of_nonneg_right zero_le_one)) hd.le)
  have e := mul_pos hd (ix_pos j)
  apply le_trans _ (atom_steps e p)
  exact mul_le_mul_of_nonneg_right (ht'.trans (pow_le_pow_left₀ ht a p)) (atomPw_nn 1 e)

theorem cumulants {d : ℝ} {k : ℕ} (hd : 0<d) (hu : d ≤ 0.041) (hk : 48 ≤ k) :
    let B := scaleSum d k 1
    2*B ≤ scaleSum d k 2 ∧ scaleSum d k 2 ≤ 3.12*B ∧
    scaleSum d k 3 ≤ 13.44*B ∧ scaleSum d k 4 ≤ 82.8*B := by
  refine ⟨skew_ge hd k,?_,?_,?_⟩
  · exact scale_bound hd hu hk 1 (M:=6.1) (L:=2) (T:=3.12) (by norm_num) (by norm_num)
      (by norm_num) tight_atom3 atomPw2 (by norm_num) (by norm_num) (by norm_num)
  · exact scale_bound hd hu hk 2 (M:=26) (L:=6.1) (T:=3.7) (by norm_num) (by norm_num)
      (by norm_num) atomPw4 tight_atom3 (by norm_num) (by norm_num) (by norm_num)
  exact scale_bound hd hu hk 3 (M:=160) (L:=26) (T:=4.4) (by norm_num) (by norm_num)
    (by norm_num) tight_atom5 atomPw4 (by norm_num) (by norm_num) (by norm_num)
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.Saddle Sun.Fixed Sun.Reflect Finset
noncomputable section

structure Box (d : ℝ) (k : ℕ) : Prop where
  k48 : 48≤k
  d0 : 0<d
  top : d≤0.04
  med : k*d≤7 → d≤0.031
  low : k*d≤4.1 → d≤0.03
  quad : 1840*d^2≤k*d

def skew (d : ℝ) (k : ℕ) := scaleSum d k 2 / (6*scaleSum d k 1)

def tune (d : ℝ) (k : ℕ) := 4.7 * skew d k

def Tuned (d : ℝ) (k m : ℕ) := d*(mean (exp (-d)) k - m) = tune d k

lemma var_pos {d : ℝ} {k : ℕ} (hd : 0<d) (hk : 1≤k) : 0 < scaleSum d k 1 := by
  apply lt_of_lt_of_le _ (scale_grow hd hk 1)
  simp only [scaleSum,sum_range_one,ix,Nat.cast_zero,zero_add,mul_one,atom1_eq hd]
  exact sq_pos_of_pos (ratio_pos (half_pos hd))

lemma scale_finite {d : ℝ} (hd : 0<d) (k p : ℕ)
    (h : HasSum (seriesAtom d p) (fullScale d p)) :
    scaleSum d k p ≤ fullScale d p :=
  (h.summable.sum_le_tsum (range k) (fun j _ => atomPw_nn p (mul_pos hd (ix_pos j)))).trans_eq h.tsum_eq

lemma mean_limit {d : ℝ} (hd : 0<d) (k : ℕ) :
    d^2*(mean (exp (-d)) k - k) ≤ 1.645 := by
  obtain ⟨a,_,c⟩ := full_shell hd 0 (by norm_num : (0:ℝ)≤1) atomPw1
  rw [sq,mul_assoc,←scale_mean hd]
  linarith only [mul_le_mul_of_nonneg_left (scale_finite hd k 0 a) hd.le,c]

lemma tune_min {d : ℝ} {k : ℕ} (hd : 0<d) (hk : 1≤k) : 1.5≤tune d k := by
  have p := var_pos hd hk
  rw [tune,skew,←mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [skew_ge hd k,p]

lemma box_of_tuned {d : ℝ} {k m : ℕ} (hd : 0<d) (hk : 48≤k) (hm : 1920≤ m)
    (hn : k+1024≤ m) (w : Tuned d k m) : Box d k := by
  have h := tune_min hd (show 1≤k by omega)
  have u := mean_limit hd k
  unfold Tuned at w
  rw [←w] at h
  have a : (k:ℝ)+1024≤ m := by exact_mod_cast hn
  have b : (1920:ℝ)≤ m := by exact_mod_cast hm
  have e : d^2*((m:ℝ)-k) + 1.5*d ≤ 1.645 := by
    linarith only [mul_le_mul_of_nonneg_left h hd.le,u]
  have p : d≤0.04 := by
    by_contra! f
    linarith only [e,mul_le_mul_of_nonneg_left a (sq_nonneg d),f,
      pow_le_pow_left₀ (by norm_num) f.le 2]
  have j : 1920*d^2 ≤ 1.645 + (k*d-1.5)*d := by
    linarith only [e,mul_le_mul_of_nonneg_left b (sq_nonneg d)]
  refine ⟨hk,hd,p,?_,?_,?_⟩
  · intro t
    by_contra! f
    linarith only [j,mul_le_mul_of_nonneg_right t hd.le,f,mul_self_nonneg (d-0.031)]
  · intro t
    by_contra! f
    linarith only [j,mul_le_mul_of_nonneg_right t hd.le,f,mul_self_nonneg (d-0.03)]
  have v := scale_cap hd k (T:=1) (p:=0) fun hz => (atom_mean hz).2.trans (atomPw1 hz)
  rw [scale_mean hd] at v
  have y : 1920*d^2 ≤ k*d*(1+d) := by
    linarith only [mul_le_mul_of_nonneg_left b (sq_nonneg d),
      mul_le_mul_of_nonneg_right v hd.le,mul_le_mul_of_nonneg_right h hd.le,hd]
  linarith only [y,mul_le_mul_of_nonneg_left p (show 0≤ k*d by positivity),sq_nonneg d]
namespace Box
variable {d : ℝ} {k : ℕ}

lemma cap (b : Box d k) : d*scaleSum d k 1 ≤ 3.29 := by
  obtain ⟨a,_,c⟩ := full_var b.d0 (by linarith only [b.top])
  exact (mul_le_mul_of_nonneg_left (scale_finite b.d0 k 1 a) b.d0.le).trans c

lemma pos (b : Box d k) : 0<scaleSum d k 1 := var_pos b.d0 ((by decide : 1≤48).trans b.k48)

lemma card (b : Box d k) : scaleSum d k 1 ≤ k := by simpa using scale_cap b.d0 k atomPw1

lemma kmin (b : Box d k) : (48:ℝ)≤k := by exact_mod_cast b.k48

lemma lim (b : Box d k) : d≤0.041 := by linarith only [b.top]

lemma skew_bound (b : Box d k) : 1/3≤ skew d k ∧ skew d k≤0.52 := by
  have m := cumulants b.d0 b.lim b.k48
  have u := b.pos
  rw [skew,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith only [m.1,m.2.1]
end Box
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real
noncomputable section

lemma exp_lo16 {x : ℝ} (h : 0 ≤ x) :
    (1+x/16+(x/16)^2/2+(x/16)^3/6)^16 ≤ exp x := by
  have e := sum_le_exp_of_nonneg (show 0≤x/16 by positivity) 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at e
  have w : 1+x/16+(x/16)^2/2+(x/16)^3/6 ≤ exp (x/16) := by linarith only [e]
  apply (pow_le_pow_left₀ (by positivity) w 16).trans
  rw [←exp_nat_mul]
  exact le_of_eq (by norm_num;ring_nf)

lemma exp_hi16 {x : ℝ} (h : 0≤x) (u : x<32) :
    exp x ≤ ((1+x/32)/(1-x/32))^16 := by
  have v : x/32<1 := by linarith only [u]
  have w := Real.sum_range_le_log_div (show 0≤x/32 by positivity) v 1
  norm_num at w
  have t : x/16 ≤ log ((1+x/32)/(1-x/32)) := by linarith only [w]
  have y := (le_log_iff_exp_le (div_pos (by positivity) (sub_pos.mpr v))).mp t
  apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le y 16)
  rw [←exp_nat_mul]
  exact le_of_eq (by norm_num;ring_nf)

lemma log_lo {x u : ℝ} (h : 0≤u) (v : u<32)
    (e : ((1+u/32)/(1-u/32))^16 ≤ x) : u ≤ log x := by
  have a := (exp_hi16 h v).trans e
  exact (le_log_iff_exp_le ((exp_pos u).trans_le a)).mpr a

lemma log_hi {x u : ℝ} (h : 0≤u) (hx : 0<x)
    (e : x ≤ (1+u/16+(u/16)^2/2+(u/16)^3/6)^16) : log x ≤ u :=
  (log_le_iff_le_exp hx).mpr (e.trans (exp_lo16 h))

lemma exp_cut {x u : ℝ} (h : 0≤x) (hu : 0≤u)
    (e : 1 ≤ u*(1+x/16+(x/16)^2/2+(x/16)^3/6)^16) : exp (-x) ≤ u := by
  rw [exp_neg,←one_div,div_le_iff₀ (exp_pos _)]
  exact e.trans (mul_le_mul_of_nonneg_left (exp_lo16 h) hu)
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.Saddle Sun.Fixed Sun.Reflect Finset
noncomputable section

lemma seven_atom {z : ℝ} (hz : 7 ≤ z) :
    atomPw 1 z ≤ 0.05 * exp (-(z-7)/2) := by
  have p : 0<z := by linarith only [hz]
  have t : exp (-7) ≤ 0.001 := exp_cut (by norm_num) (by norm_num) (by norm_num)
  have e : exp (-z) ≤ 0.001 := (exp_le_exp.mpr (neg_le_neg hz)).trans t
  have g : 0<1-exp (-z) := by linarith only [e]
  have m : z/7 ≤ exp ((z-7)/4) := by
    apply le_trans _ (add_one_le_exp _)
    linarith only [hz]
  have d : z^2*exp (-z) ≤ 49*exp (-7)*exp (-(z-7)/2) := by
    have f := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) m 2) (exp_pos (-z)).le
    rw [←exp_nat_mul,Nat.cast_ofNat,←exp_add,show 2*((z-7)/4)+-z = -7+ -(z-7)/2 by ring,exp_add] at f
    linarith only [f]
  have b : 49*exp (-7) ≤ 0.05*(1-exp (-z))^2 := by
    linarith only [t,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.999)
      (by linarith only [e] : 0.999≤1-exp (-z)) 2]
  rw [atom1_eq p,(exp_coefs p).1,div_le_iff₀ (by positivity)]
  exact d.trans ((mul_le_mul_of_nonneg_right b (exp_pos _).le).trans_eq (by ring))

lemma seven_var {d : ℝ} {k : ℕ} (b : Box d k) (h : 7 ≤ k*d) :
    3.126 ≤ d * scaleSum d k 1 := by
  have u := b.d0
  let q := exp (-(d/2))
  have q0 : 0<q := exp_pos _
  have q1 : q<1 := exp_lt_one_iff.mpr (by linarith only [u])
  have a (j : ℕ) : seriesAtom d 1 (j+k) ≤ 0.05*(q*q^j) := by
    have f : d*ix (j+k) ≥ d*ix j+7 := by unfold ix;push_cast;linarith only [h]
    have w := mul_pos u (ix_pos j)
    apply le_trans (seven_atom (by linarith only [f,w]))
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    dsimp only [q]
    rw [←pow_succ',←exp_nat_mul,exp_le_exp,Nat.cast_add_one]
    unfold ix at f ⊢
    linarith only [f]
  have e := ((hasSum_geometric_of_lt_one q0.le q1).mul_left q).mul_left 0.05
  have g := full_var u b.lim
  have v : fullScale d 1 - scaleSum d k 1 ≤ 0.05*(q*(1-q)⁻¹) :=
    hasSum_le a ((hasSum_nat_add_iff' k).mpr g.1) e
  have c : d*(q*(1-q)⁻¹) ≤ 2 := by
    have r := mul_le_mul_of_nonneg_right (add_one_le_exp (d/2)) q0.le
    rw [show exp (d/2)*q=1 by unfold q;rw [←exp_add,add_neg_cancel,exp_zero]] at r
    rw [←mul_assoc,←div_eq_mul_inv,div_le_iff₀ (sub_pos.mpr q1)]
    linarith only [r]
  linarith only [g.2.1,mul_le_mul_of_nonneg_left v u.le,c]
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.Saddle Sun.Fixed Sun.Reflect Finset
noncomputable section

lemma slope_window {d : ℝ} {k : ℕ} (b : Box d k) {R : ℝ} (hs : k*d≤R) :
    (k:ℝ)*(1-R^2/34) ≤ scaleSum d k 1 := by
  apply le_trans _ (pile_factor b.d0 b.k48)
  have h := b.d0
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith only [pow_le_pow_left₀ (by positivity) hs 2]

lemma tall_var {d : ℝ} {k : ℕ} (b : Box d k) (h : 3.2≤k*d) :
    70 ≤ scaleSum d k 1 := by
  have p := b.d0
  rcases le_total 7 (k*d) with u|u
  · have m := seven_var b u
    linarith only [m,mul_le_mul_of_nonneg_right b.top b.pos.le,b.pos]
  have t := b.med u
  let r := ⌊3.2/d⌋₊
  have hi : (r:ℝ)*d ≤ 3.2 := (le_div_iff₀ p).mp (Nat.floor_le (by positivity))
  have lo : 3.2 < ((r:ℝ)+1)*d := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one _)
  have c : r≤k := Nat.cast_le.mp (le_of_mul_le_mul_right (hi.trans h) p)
  have l : (102:ℝ)≤r := by
    linarith only [lo,mul_le_mul_of_nonneg_left t (show 0≤ (r:ℝ)+1 by positivity)]
  have f : 48≤r := by exact_mod_cast (show (48:ℝ)≤r by linarith only [l])
  apply le_trans _ (scale_grow p c _)
  apply le_trans _ (pile_factor p f)
  linarith only [l,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hi 2)
    (Nat.cast_nonneg (α:=ℝ) r)]

def SafeMoments (d : ℝ) (k : ℕ) : Prop :=
  let B := scaleSum d k 1
  44 ≤ B ∧ (scaleSum d k 2)^2 ≤ 0.144*B^3 ∧
    scaleSum d k 3 ≤ 0.192*B^2 ∧ scaleSum d k 4 ≤ 0.6*B*scaleSum d k 2

lemma safe_wide {d : ℝ} {k : ℕ} (b : Box d k) (h : 3.2≤k*d) :
    SafeMoments d k := by
  have a := tall_var b h
  have p := b.pos
  obtain ⟨u,v,w,z⟩ := cumulants b.d0 b.lim b.k48
  refine ⟨by linarith only [a],?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg (scaleSum d k 1)),
      pow_le_pow_left₀ (scale_nn b.d0 k 2) v 2,sq_nonneg (scaleSum d k 1)]
  · linarith only [w,mul_le_mul_of_nonneg_right a p.le]
  linarith only [z,mul_le_mul_of_nonneg_right a p.le,mul_le_mul_of_nonneg_left u p.le,p]

lemma safe_short {d : ℝ} {k : ℕ} (b : Box d k) {R K : ℝ} (hs : k*d≤R) (hl : K≤k)
    (hu : 0≤1-R^2/34) (h : 44 ≤ K*(1-R^2/34))
    (ha : 28 ≤ K*(1-R^2/34)^3) (hz : 32 ≤ K*(1-R^2/34)^2) :
    SafeMoments d k := by
  have w := slope_window b hs
  have p := b.pos
  have e : 0 ≤ k*(1-R^2/34) := mul_nonneg (Nat.cast_nonneg k) hu
  have u : 32*(k:ℝ) ≤ scaleSum d k 1 ^ 2 := by
    have a := hz.trans (mul_le_mul_of_nonneg_right hl (sq_nonneg _))
    linarith only [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) k),
      pow_le_pow_left₀ e w 2]
  have v : 28*(k:ℝ)^2 ≤ scaleSum d k 1 ^ 3 := by
    have a := ha.trans (mul_le_mul_of_nonneg_right hl (pow_nonneg hu 3))
    linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg (k:ℝ)),pow_le_pow_left₀ e w 3]
  refine ⟨h.trans ((mul_le_mul_of_nonneg_right hl hu).trans w),?_,?_,?_⟩
  · linarith only [v,pow_le_pow_left₀ (scale_nn b.d0 k 2) (scale_cap b.d0 k atomPw2) 2,
      sq_nonneg (k:ℝ)]
  · linarith only [u,scale_cap b.d0 k tight_atom3,Nat.cast_nonneg (α:=ℝ) k]
  linarith only [u,scale_cap b.d0 k atomPw4,mul_le_mul_of_nonneg_left (skew_ge b.d0 k) p.le,
    Nat.cast_nonneg (α:=ℝ) k]

theorem safe {d : ℝ} {k : ℕ} (b : Box d k) : SafeMoments d k := by
  rcases le_total 3.2 (k*d) with u|u
  · exact safe_wide b u
  have e := b.low (by linarith only [u])
  have t := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) k)
  rcases le_total (k*d) 1.65 with a|a
  · exact safe_short b a b.kmin (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total (k*d) 2.4 with g|g
  · exact safe_short b g (K:=55) (by linarith only [t,a]) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  rcases le_total (k*d) 2.9 with i|i
  · exact safe_short b i (K:=80) (by linarith only [t,g]) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  exact safe_short b u (K:=96) (by linarith only [t,i]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.Saddle Sun.Fixed Sun.Reflect Finset
noncomputable section

def partialLoss (z t : ℝ) (k : ℕ) :=
  ∑ j ∈ range k, loss (exp (-z)) (exp (-z)) (cis t) 1 j

lemma harmonic_split {z : ℝ} (hz : 0<z) (t : ℝ) (k : ℕ) :
    partialLoss z t k + exp (-(k*z)) *
      Saddle.decay (exp (-z)) (exp (-z)) (cis t) (cis t^k) =
    lossAngle (exp (-z)) t := by
  let q := exp (-z)
  have a : 0<q := exp_pos _
  have b : q<1 := exp_lt_one_iff.mpr (neg_neg_of_pos hz)
  have e := (hasSum_nat_add_iff' k).mpr (loss_sum a.le b q (cis_norm t) 1)
  have f := (loss_sum a.le b q (cis_norm t) (cis t^k)).mul_left (q^k)
  have w (j : ℕ) : loss q q (cis t) 1 (j+k) = q^k * loss q q (cis t) (cis t^k) j := by
    rw [loss,loss,one_mul,←pow_add,show j+k+1=k+(j+1) by omega,pow_add q];ring
  have u := e.unique (f.congr_fun w)
  rw [loss_formula a b] at u
  rw [←mul_neg,Real.exp_nat_mul]
  exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp u).symm

lemma tail_cost {q t h : ℝ} (hq : 0<q) (hu : q<1) (hh : 0≤h)
    (hc : 1≤h^2*(1+chordRatio q t)) (k : ℕ) :
    Saddle.decay q q (cis t) (cis t^k) ≤ (1+h)*(q/(1-q)) := by
  let v := 1 - (q:ℂ)*cis t
  have a : 0 < 1-q := sub_pos.mpr hu
  have b : 0 < ‖v‖ := norm_denom hq.le hu (cis_norm t)
  have e : ‖v‖^2 = (1-q)^2*(1+chordRatio q t) := by
    dsimp [v]
    rw [unit_sq (cis_norm t),cis_re,chordRatio,mul_add,mul_one,
      mul_div_cancel₀ _ (sq_pos_of_pos a).ne']
  have d : 1-q ≤ h*‖v‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,e,mul_left_comm]
    exact le_mul_of_one_le_right (by positivity) hc
  let w := ((q:ℂ)*cis t^k*cis t)/v
  have m : ‖w‖ = q/‖v‖ := by
    simp [w,norm_pow,cis_norm,abs_of_pos hq]
  have l := (neg_le_abs w.re).trans (Complex.abs_re_le_norm w)
  rw [m] at l
  have i : q/‖v‖ ≤ h*(q/(1-q)) := by
    rw [←mul_div_assoc,div_le_div_iff₀ b a]
    linarith only [mul_le_mul_of_nonneg_left d hq.le]
  change q/(1-q) - w.re ≤ _
  linarith only [l,i]

theorem harmonic {z t h R : ℝ} (hz : 0<z) (hh : 0≤h) (hr : 0≤R)
    (hc : 1≤h^2*(1+R)) (ha : R≤chordRatio (exp (-z)) t) (k : ℕ) :
    R/(1+R) - (1+h)*exp (-(k*z)) ≤ z * partialLoss z t k := by
  let q := exp (-z)
  let X := chordRatio q t
  have hx : 0≤X := hr.trans ha
  have q0 : 0<q := exp_pos _
  have q1 : q<1 := exp_lt_one_iff.mpr (neg_neg_of_pos hz)
  have p := sub_pos.mpr q1
  have a := tail_cost q0 q1 hh
    (hc.trans (mul_le_mul_of_nonneg_left (add_le_add_right ha 1) (sq_nonneg h))) k
  have w : z*(q/(1-q)) ≤ 1 := by
    rw [←mul_div_assoc]
    rw [div_le_iff₀ p]
    have u : (z+1)*q ≤ 1 := (mul_le_mul_of_nonneg_right (add_one_le_exp z) q0.le).trans_eq
      (by unfold q;rw [←exp_add,add_neg_cancel,exp_zero])
    linarith only [u]
  have m : 1 ≤ z*((1+q)/(2*(1-q))) := by
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [show 2*(1-q)≤z*(1+q) from thermal_one hz]
  have f : R/(1+R) ≤ X/(1+X) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [show R ≤ X from ha]
  have g := f.trans (le_mul_of_one_le_left (by positivity) m)
  have d := mul_le_mul_of_nonneg_left a hz.le
  have c := mul_le_mul_of_nonneg_left w (show 0≤1+h by positivity)
  have u : z*Saddle.decay q q (cis t) (cis t^k) ≤ 1+h := by linarith only [c,d]
  have v := harmonic_split hz t k
  change partialLoss z t k + exp (-(k*z)) * Saddle.decay q q (cis t) (cis t^k) =
    (1+q)/(2*(1-q))*(X/(1+X)) at v
  linarith only [g,congrArg (z * ·) v,mul_le_mul_of_nonneg_left u (exp_pos (-(k*z))).le]
end
end Sun.ColumnArc

/-! ## Bounds outside the central interval -/

namespace Sun.ColumnArc
open Real Sun.Saddle Sun.Fixed Sun.Reflect Finset
noncomputable section

def attenuation (d y : ℝ) (k : ℕ) := -(Fixed.residual (exp (-d)) k (d*y)).re

lemma harmonic_base {v : ℝ} (hv : 0<v) (hu : v<1) (t : ℝ) (r : ℕ) :
    ∑ l ∈ range r, rate v l * (1-cos (ix l*t)) ≤ -(centered v t).re := by
  have a := (Complex.hasSum_re (single_series hv.le hu t)).neg
  have e (l : ℕ) : -(errorTerm v t l).re = rate v l * (1-cos (ix l*t)) := by
    rw [re_error,ix];ring
  have h (l : ℕ) : 0 ≤ -(errorTerm v t l).re := by
    rw [e]; exact mul_nonneg (by unfold rate; positivity) (sub_nonneg.mpr (cos_le_one _))
  have w := (a.summable.sum_le_tsum (range r) (fun j _ => h j)).trans_eq a.tsum_eq
  simpa only [e] using w

lemma harmonics {d : ℝ} (hd : 0<d) (y : ℝ) (k r : ℕ) :
    ∑ l ∈ range r, (d*ix l * partialLoss (d*ix l) (d*ix l*y) k)/(ix l)^2 ≤
      d * attenuation d y k := by
  have w (j : ℕ) := harmonic_base (pow_pos (exp_pos (-d)) (j+1))
    (pow_lt_one₀ (exp_pos _).le (exp_lt_one_iff.mpr (neg_neg_of_pos hd)) (Nat.succ_ne_zero j))
    (ix j*(d*y)) r
  have e := mul_le_mul_of_nonneg_left (sum_le_sum (s:=range k) (fun j _ => w j)) hd.le
  rw [attenuation,Fixed.residual,Complex.re_sum,←sum_neg_distrib]
  apply le_trans _ e
  rw [sum_comm (s:=range k),mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro l _
  unfold partialLoss
  rw [mul_sum,Finset.sum_div,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [loss,one_mul,cis_pow,cis_re,← pow_succ',←scale_exp,pow_right_comm _ (l+1),
    rate,Nat.cast_add_one,ix,ix,show ((j:ℝ)+1)*(d*((l:ℝ)+1)*y)=((l:ℝ)+1)*(((j:ℝ)+1)*(d*y)) by ring]
  field_simp

lemma attenuation_grow {d : ℝ} (hd : 0<d) (y : ℝ) {r k : ℕ} (hr : r≤k) :
    attenuation d y r ≤ attenuation d y k := by
  simp only [attenuation,Fixed.residual,Complex.re_sum,←sum_neg_distrib]
  apply sum_le_sum_of_subset_of_nonneg (range_mono hr)
  intro j _ _
  simpa only [range_zero,sum_empty] using harmonic_base (pow_pos (exp_pos (-d)) (j+1))
    (pow_lt_one₀ (exp_pos _).le (exp_lt_one_iff.mpr (neg_neg_of_pos hd)) (Nat.succ_ne_zero j))
    (((j:ℝ)+1)*(d*y)) 0
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.Saddle Sun.Fixed Sun.Reflect Finset
noncomputable section

lemma log_one_atom {z : ℝ} (hz : 0<z) (y : ℝ) :
    (1 - z^2*(1+y^2)/12)*log (1+y^2) ≤ -2*(centered (exp (-z)) (z*y)).re := by
  rw [←unit_log (exp_pos _).le (exp_lt_one_iff.mpr (neg_neg_of_pos hz))]
  apply subunit_log (sq_nonneg _) (sub_le_self _ (by positivity))
  · exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (cos_le_one _))) (sq_nonneg _)
  have a := atom1_lo hz
  have b := atomPw1 hz
  let u := exp (-z)/(1-exp (-z))^2
  have p : 0≤u := by unfold u; positivity
  have e : atomPw 1 z = z^2*u := by
    rw [atom1_eq hz,(exp_coefs hz).1]
    unfold u;ring
  rw [e] at a b
  have v := mul_le_mul_of_nonneg_left (cos_fourth (z*y)) p
  rw [incMode,show 2*exp (-z)*(1-cos (z*y))/(1-exp (-z))^2=2*(u*(1-cos (z*y))) by
    unfold u;ring]
  linarith only [v,mul_le_mul_of_nonneg_right a (sq_nonneg y),
    mul_le_mul_of_nonneg_right b (show 0≤z^2*y^4 by positivity)]

theorem partial_log {d : ℝ} (hd : 0<d) (y : ℝ) {r k : ℕ} (hr : r≤k) :
    ((r:ℝ)-d^2*(1+y^2)*r*(r+1:ℝ)*(2*r+1:ℝ)/72)*log (1+y^2) ≤
      2*attenuation d y k := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (attenuation_grow hd y hr) (by norm_num))
  have e := sum_le_sum (s:=range r) (fun j _ => log_one_atom (mul_pos hd (ix_pos j)) y)
  have w (j : ℕ) : ((j:ℝ)+1)*(d*y)=d*ix j*y := by unfold ix;ring
  have e' (j : ℕ) : (d*ix j)^2*(1+y^2)/12 = (d^2*(1+y^2)/12)*(ix j)^2 := by ring
  simp_rw [e'] at e
  rw [←sum_mul,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,←mul_sum,squares,←mul_sum] at e
  simp only [attenuation,Fixed.residual,Complex.re_sum,w,scale_exp]
  linarith only [e]

theorem harmonic_far {d y : ℝ} (hd : 0<d) (hu : d≤0.041)
    (hy : 10≤y) (hπ : d*y≤π) (k : ℕ) :
    0.989-1.102*exp (-(k*d)) ≤ d*attenuation d y k := by
  have f := harmonics hd y k 1
  simp only [sum_range_one,ix,Nat.cast_zero,zero_add,mul_one,one_pow,div_one] at f
  have g : chordRatio (exp (-d)) (d*10) ≤ chordRatio (exp (-d)) (d*y) := by
    unfold chordRatio
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (sub_le_sub_left (cos_le_cos_of_nonneg_of_le_pi (by positivity) hπ
          (mul_le_mul_of_nonneg_left hy hd.le)) _)
        (by positivity)) (sq_nonneg _)
  have r := show (98:ℝ) ≤ chordRatio (exp (-d)) (d*y) by
    apply le_trans _ g
    apply le_trans _ (mode_linear hd (by linarith only [hu]) 10)
    linarith only [pow_le_pow_left₀ hd.le hu 2]
  have t := harmonic hd (by norm_num : (0:ℝ)≤0.102) (by norm_num) (by norm_num) r k
  linarith only [t.trans f]
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real
noncomputable section

def Shield (P L : ℝ) : Prop := 5.8 + 4*log (P/16) ≤ L

lemma shield_linear {P L : ℝ} (hp : 16≤P) (hl : 5.8*P ≤ 16*L) : Shield P L := by
  have t := log_le_sub_one_of_pos (show 0<P/16 by linarith only [hp])
  unfold Shield
  linarith only [t,hl,hp]

lemma shield_raise {P L t g t₀ w : ℝ} (hp : 0<P) (h0 : 0<t₀)
    (ht : t₀≤t) (hw : P≤t*w) (hL : t*g ≤ L) (h : 4≤t₀*g)
    (r : 5.8 + 4*log (t₀*w/16) ≤ t₀*g) : Shield P L := by
  have t1 := h0.trans_le ht
  have b : 0<w := pos_of_mul_pos_right (hp.trans_le hw) t1.le
  have u := log_le_sub_one_of_pos (div_pos t1 h0)
  have a := Real.log_le_log (show 0<P/16 by positivity)
    (show P/16 ≤ t/t₀*(t₀*w/16) by
      rw [show t/t₀*(t₀*w/16)=t*w/16 by field_simp]
      exact div_le_div_of_nonneg_right hw (by norm_num))
  rw [Real.log_mul (by positivity) (by positivity)] at a
  have s := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (one_le_div h0 |>.mpr ht))
  rw [sub_mul,sub_mul,show t/t₀*(t₀*g)=t*g by field_simp] at s
  unfold Shield
  linarith only [a,u,r,s,hL]

lemma log_above {u v : ℝ} (hu : 0<u) (hv : 0<v) :
    u/(1+u)*log (v/u) ≤ log (1+v) - log (1+u) := by
  have p : 0≤1/(1+u) := by positivity
  have q : 0≤u/(1+u) := by positivity
  have e := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr (show (0:ℝ)<1 by norm_num))
    (Set.mem_Ioi.mpr (div_pos hv hu)) p q (by field_simp)
  simp only [smul_eq_mul,log_one,mul_zero,zero_add,mul_one] at e
  rw [show 1/(1+u)+u/(1+u)*(v/u)=(1+v)/(1+u) by field_simp,
    Real.log_div (show 1+v≠0 by positivity) (by positivity)] at e
  exact e

lemma shield_log {P L t v a t₀ w c m z : ℝ}
    (hp : 0<P) (h0 : 0<t₀) (ht : t₀≤t) (hc : 0≤c)
    (hw : P≤t*(w*v)) (htw : 0<w)
    (ha : 0<a) (hv : a≤v) (hL : t*(c*log (1+v)) ≤ L)
    (h1 : m ≤ log (1+a)) (h2 : log (t₀*(w*a)/16) ≤ z)
    (h3 : 4 ≤ t₀*c*m) (h4 : 4*(1+a)≤t₀*c*a) (h5 : 5.8+4*z ≤ t₀*c*m) :
    Shield P L := by
  have u := ha.trans_le hv
  have j := h1.trans (log_le_log (by positivity) (add_le_add_right hv 1))
  have e := h3.trans (mul_le_mul_of_nonneg_left j (by positivity))
  rw [mul_assoc] at e
  apply shield_raise hp h0 ht hw hL e
  have a1 := mul_le_mul_of_nonneg_left (log_above ha u) (show 0≤t₀*c by positivity)
  have a2 : 4 ≤ t₀*c*(a/(1+a)) := by rwa [← mul_div_assoc,le_div_iff₀ (by positivity)]
  have a3 := mul_le_mul_of_nonneg_right a2 (log_nonneg ((one_le_div ha).mpr hv))
  have f : t₀*(w*v)/16 = t₀*(w*a)/16 * (v/a) := by field_simp
  rw [f,log_mul (by positivity) (by positivity)]
  linarith only [a1,a3,h2,h5,mul_le_mul_of_nonneg_left h1 (show 0≤t₀*c by positivity)]

lemma shield_simple {P L t v : ℝ} (hp : 16≤P) (ht : 48≤t) (hv : 0≤v)
    (hw : P≤t*v) (hl : 0.421*t*log (1+v) ≤ L) : Shield P L := by
  have b : 0.2875 ≤ log (1+1/3) := log_lo (by norm_num) (by norm_num) (by norm_num)
  rcases le_total (1/3) v with h|h
  · exact shield_log (show 0<P by linarith) (by norm_num) ht (c:=0.421) (w:=1)
      (by norm_num) (by simpa) (by norm_num) (by norm_num) h
      (by linarith only [hl]) b (z:=0) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have f : 0.8625*v ≤ log (1+v) := by
    have u := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr (show (0:ℝ)<1 by norm_num))
      (Set.mem_Ioi.mpr (show (0:ℝ)<1+1/3 by norm_num))
      (show 0 ≤ 1-3*v by linarith only [h]) (show 0≤3*v by positivity) (by ring)
    simp only [smul_eq_mul,log_one,mul_zero,zero_add,mul_one] at u
    rw [show 1-3*v+3*v*(1+1/3)=1+v by ring] at u
    linarith only [u,mul_le_mul_of_nonneg_left b hv]
  apply shield_linear hp
  linarith only [hl,hw,mul_le_mul_of_nonneg_left f (by linarith only [ht] : 0≤t),hp]
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real
noncomputable section

lemma shield_d {P L d u g y W : ℝ}
    (hd : 0<d) (hu : d≤u) (hy : 0<y) (_hW : 0<W) (hp : 16≤P) (hw : d*P≤W*y^2)
    (e : g≤d*L) (hg : 4*u≤g) (f : (5.8+4*log (W*y^2/(16*u)))*u ≤ g) :
    Shield P L := by
  have p := hd.trans_le hu
  apply shield_raise (by linarith only [hp]) (show 0<1/u by positivity) (one_div_le_one_div_of_le hd hu)
    (w:=W*y^2) (g:=g)
  · rw [one_div,inv_mul_eq_div,le_div_iff₀ hd,mul_comm]; exact hw
  · rw [one_div,inv_mul_eq_div,div_le_iff₀ hd,mul_comm];exact e
  · rwa [one_div,inv_mul_eq_div,le_div_iff₀ p]
  rw [show 1/u*(W*y^2)/16 = W*y^2/(16*u) by field_simp,one_div,inv_mul_eq_div,le_div_iff₀ p]
  exact f

lemma factor_grow {A a y : ℝ} (ha : 0≤a) (h : a≤y) (hp : 0≤A) :
    A*(a^2/(1+a^2)) ≤ A*(y^2/(1+y^2)) := by
  refine mul_le_mul_of_nonneg_left ?_ hp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [pow_le_pow_left₀ ha h 2]

lemma shield_box {P L d u y A a b Z z W : ℝ}
    (hd : 0<d) (hu : d≤u) (hW : 0<W) (hp : 16≤P) (hw : d*P≤W*y^2)
    (e : A*(y^2/(1+y^2))-Z ≤ d*L)
    (ha : 0<a) (hy : a≤y) (hy' : y≤b) (hA : 0≤A)
    (hg : 4*u≤A*(a^2/(1+a^2))-Z) (hl : log (W*b^2/(16*u)) ≤ z)
    (hf : (5.8+4*z)*u ≤ A*(a^2/(1+a^2))-Z) :
    Shield P L := by
  have p := hd.trans_le hu
  have r := ha.trans_le hy
  have t := sub_le_sub (factor_grow ha.le hy hA) (le_refl Z)
  have v := log_le_log (show 0<W*y^2/(16*u) by positivity)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r.le hy' 2)
      (hW.le : (0:ℝ) ≤ W)) (by positivity : 0≤16*u))
  exact shield_d hd hu r hW hp hw (t.trans e) hg (by
    linarith only [hf,mul_le_mul_of_nonneg_right (v.trans hl) p.le])

lemma shield_rise {P L d u y A a b Z z W : ℝ}
    (hd : 0<d) (hu : d≤u) (hW : 0<W) (hp : 16≤P) (hw : d*P≤W*y^2)
    (e : A*(y^2/(1+y^2))-Z ≤ d*L)
    (ha : 0<a) (hy : a≤y) (hy' : y≤b) (hA : 0≤A)
    (hg : 4*u≤A*(a^2/(1+a^2))-Z) (hl : log (W*a^2/(16*u)) ≤ z)
    (hf : (5.8+4*z)*u ≤ A*(a^2/(1+a^2))-Z)
    (r1 : 8*u*(1+a^2)*(1+a^2) ≤ A*a*(a+a))
    (r2 : 8*u*(1+a^2)*(1+b^2) ≤ A*a*(a+b)) :
    Shield P L := by
  have p := hd.trans_le hu
  have r := ha.trans_le hy
  have t := sub_le_sub (factor_grow ha.le hy hA) (le_refl Z)
  apply shield_d hd hu r hW hp hw e (hg.trans t)
  have f : 8*u*(1+a^2)*(1+y^2) ≤ A*a*(a+y) := by
    rcases (hy.trans hy').eq_or_lt with g|g
    · have yy : a=y := le_antisymm hy (hy'.trans g.ge)
      rwa [←yy]
    apply le_of_mul_le_mul_left _ (sub_pos.mpr g)
    have v := mul_nonneg (show 0≤8*u*(1+a^2)*(b-a) by
      exact mul_nonneg (by positivity) (sub_nonneg.mpr g.le))
      (mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hy'))
    linarith only [mul_le_mul_of_nonneg_left r1 (sub_nonneg.mpr hy'),
      mul_le_mul_of_nonneg_left r2 (sub_nonneg.mpr hy),v]
  have v : 8*u*(y/a-1) ≤ A*(y^2/(1+y^2)) - A*(a^2/(1+a^2)) := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right f (sub_nonneg.mpr hy)]
  rw [show W*y^2/(16*u)=W*a^2/(16*u)*(y/a)^2 by field_simp,
      log_mul (by positivity) (by positivity),log_pow,Nat.cast_ofNat]
  linarith only [v,hf,mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos r ha)) p.le,
    mul_le_mul_of_nonneg_right hl p.le]
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.Saddle Sun.Fixed Sun.Reflect Finset
noncomputable section

lemma damp_power {z y h e : ℝ} (hz : 0<z) (hu : z ≤ 2)
    (hh : 0≤h) (he : 0≤e)
    (hb : z^2*(1+y^2) ≤ 2.4)
    (hc : 1≤h^2*(1+0.8*y^2)) (hf : z^2 ≤ 9.6*e) (k : ℕ) :
    (1-e)*(y^2/(1+y^2)) - (1+h)*exp (-(k*z)) ≤ z*partialLoss z (z*y) k := by
  let R := (1-z^2*(1+y^2)/12)*y^2
  have a : 0.8*y^2 ≤ R := mul_le_mul_of_nonneg_right (by linarith only [hb]) (sq_nonneg _)
  have r : 0≤R := (show 0≤0.8*y^2 by positivity).trans a
  have f := harmonic hz hh r (hc.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right a 1) (sq_nonneg _))) (mode_linear hz hu y) k
  apply le_trans _ f
  apply sub_le_sub _ le_rfl
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have u : z^2*(1+y^2) ≤ 12*e*(1+R) := by
    linarith only [mul_le_mul_of_nonneg_right hf (show 0≤1+y^2 by positivity),
      mul_le_mul_of_nonneg_left a he,he]
  dsimp only [R] at u ⊢
  linarith only [mul_le_mul_of_nonneg_right u (sq_nonneg y)]

lemma harmonic_sum {d y h e a b : ℝ} (hd : 0<d) (k r : ℕ) (hh : 0≤h) (he : 0≤e)
    (hb : (d*r)^2*(1+y^2) ≤ 2.4)
    (hc : 1≤h^2*(1+0.8*y^2)) (hf : (d*r)^2 ≤ 9.6*e)
    (hu : exp (-(k*d)) ≤ b) (_hs : 0≤a)
    (hg : a ≤ ∑ j ∈ range r, 1/(ix j)^2) (hg' : ∑ j ∈ range r, 1/(ix j)^2 ≤ 1.5)
    (h1 : e≤1) :
    (1-e)*a*(y^2/(1+y^2)) - (1+h)*(1+0.5*b)*exp (-(k*d)) ≤
      d*attenuation d y k := by
  let w := y^2/(1+y^2)
  let c := exp (-(k*d))
  let m := ∑ j ∈ range r, 1/(ix j)^2
  have c1 : c≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have c0 : 0<c := exp_pos _
  have r1 (j : ℕ) (hj : j∈range r) : (1-e)*w - (1+h)*c^ (j+1) ≤
      d*ix j * partialLoss (d*ix j) (d*ix j*y) k := by
    have l : d*ix j ≤ d*r := mul_le_mul_of_nonneg_left
      (by unfold ix; exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hj)) hd.le
    have p := mul_pos hd (ix_pos j)
    have s := pow_le_pow_left₀ p.le l 2
    have v : d*ix j≤2 := by
      nlinarith only [s,hb,show 0≤(d*r)^2*y^2 by positivity]
    have z : c^(j+1)=exp (-(k*(d*ix j))) := by
      rw [show c=exp (-(k*d)) from rfl,←exp_nat_mul,Nat.cast_add_one,ix]
      congr 1
      ring
    rw [z]
    exact damp_power p v hh he ((mul_le_mul_of_nonneg_right s (by positivity)).trans hb)
      hc (s.trans hf) k
  have g := (sum_le_sum (s:=range r)
    (fun j hj => div_le_div_of_nonneg_right (r1 j hj) (sq_nonneg _))).trans
      (harmonics hd y k r)
  have s : (∑ j ∈ range r, c^(j+1)/(ix j)^2) ≤ (1+0.5*b)*c := by
    have q (j : ℕ) : c^(j+1)/(ix j)^2 ≤ c^2*(1/(ix j)^2) + if j=0 then c-c^2 else 0 := by
      by_cases e : j=0
      · simp [e,ix]
      rw [if_neg e,add_zero,mul_one_div]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_of_le_one c0.le c1 (show 2≤j+1 by omega)) (sq_nonneg _)
    have t := sum_le_sum (s:=range r) (fun j _ => q j)
    rw [sum_add_distrib,←mul_sum,Finset.sum_ite_eq'] at t
    have nn : 0≤c-c^2 := by nlinarith only [mul_le_mul_of_nonneg_left c1 c0.le]
    have m1 := mul_le_mul_of_nonneg_left hg' (sq_nonneg c)
    have m2 := mul_le_mul_of_nonneg_right hu c0.le
    change c*c≤b*c at m2
    split_ifs at t <;> linarith only [t,nn,m1,m2]
  simp_rw [sub_div,show ∀ i : ℕ, (1-e)*w/(ix i)^2 = (1-e)*w*(1/(ix i)^2)
    by intro i;ring,show ∀ i : ℕ, (1+h)*c^(i+1)/(ix i)^2 = (1+h)*(c^(i+1)/(ix i)^2) by intro i;ring] at g
  rw [sum_sub_distrib,←mul_sum,←mul_sum] at g
  apply le_trans _ g
  apply sub_le_sub
  · change (1-e)*a*w≤_
    rw [mul_right_comm (1-e) a]
    exact mul_le_mul_of_nonneg_left hg (mul_nonneg (sub_nonneg.mpr h1) (by dsimp [w];positivity))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left s (by positivity)
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.Saddle Sun.Fixed Sun.Reflect Finset
noncomputable section

lemma damp_six {d y : ℝ} (hd : 0<d) (hu : d≤0.041) (hy : 0≤y)
    (hy1 : y≤3) (k : ℕ) :
    let v := exp (-(k*d))
    1.48*(y^2/(1+y^2)) - (2+v)*v ≤ d*attenuation d y k := by
  have a := pow_le_pow_left₀ hd.le hu 2
  have b := pow_le_pow_left₀ hy hy1 2
  have u : (d*(6:ℕ))^2*(1+y^2) ≤ 2.4 := by
    norm_num only [Nat.cast_ofNat]
    linarith only [mul_le_mul a (add_le_add_right b 1) (by positivity) (by positivity)]
  have r := harmonic_sum hd k 6 (h:=1) (e:=0.0064) (a:=1.491)
    (by norm_num) (by norm_num) u (by nlinarith [sq_nonneg y])
    (by norm_num only [Nat.cast_ofNat];linarith only [a]) le_rfl (by norm_num)
    (by norm_num [sum_range_succ,ix]) (by norm_num [sum_range_succ,ix]) (by norm_num)
  dsimp only
  linarith only [r,show 0≤y^2/(1+y^2) by positivity]

lemma damp_three {d y : ℝ} (hd : 0<d) (hu : d≤0.041) (hy : 3≤y)
    (hy1 : y≤10) (k : ℕ) :
    let v := exp (-(k*d))
    1.358*(y^2/(1+y^2)) - (1.35+0.675*v)*v ≤ d*attenuation d y k := by
  have a := pow_le_pow_left₀ hd.le hu 2
  have b := pow_le_pow_left₀ (by linarith only [hy]) hy1 2
  have u : (d*(3:ℕ))^2*(1+y^2) ≤ 2.4 := by
    norm_num only [Nat.cast_ofNat]
    linarith only [mul_le_mul a (add_le_add_right b 1) (by positivity) (by positivity)]
  have r := harmonic_sum hd k 3 (h:=0.35) (e:=0.0016) (a:=1.361)
    (by norm_num) (by norm_num) u (by linarith only [pow_le_pow_left₀ (by norm_num) hy 2])
    (by norm_num only [Nat.cast_ofNat];linarith only [a]) le_rfl (by norm_num)
    (by norm_num [sum_range_succ,ix]) (by norm_num [sum_range_succ,ix]) (by norm_num)
  dsimp only
  linarith only [r,show 0≤y^2/(1+y^2) by positivity]
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.Saddle Sun.Fixed Sun.Reflect Finset
noncomputable section

def site (d y : ℝ) (k : ℕ) := scaleSum d k 1 * y^2

def guarded (d y : ℝ) (k : ℕ) := Shield (site d y k) (attenuation d y k)
variable {d y : ℝ} {k : ℕ}

lemma Box.cap_site (b : Box d k) (y : ℝ) : d * site d y k ≤ 3.29*y^2 := by
  rw [site,←mul_assoc];exact mul_le_mul_of_nonneg_right b.cap (sq_nonneg _)

lemma Box.site_le (b : Box d k) (y : ℝ) : site d y k ≤ k*y^2 :=
  mul_le_mul_of_nonneg_right b.card (sq_nonneg _)

lemma Box.card_site (b : Box d k) {W : ℝ} (h : k*d≤W) (y : ℝ) :
    d * site d y k ≤ W*y^2 := by
  rw [site,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right b.card b.d0.le).trans h

lemma Box.d_le (b : Box d k) {v w : ℝ} (hw : k*d≤w) (hv : 0≤v) (h : w≤1840*v^2) : d≤v :=
  le_of_sq_le_sq (by linarith only [b.quad,hw,h]) hv

lemma weight_upper {l Q : ℝ} (h : l ≤ k*d) (g : exp (-l)≤Q) :
    exp (-(k*d)) ≤ Q := (exp_le_exp.mpr (neg_le_neg h)).trans g

lemma two_high (b : Box d k) (hy : 0≤y) (h3 : y≤3) {Q : ℝ} (u : exp (-(k*d)) ≤ Q) :
    1.48*(y^2/(1+y^2)) - (2+Q)*Q ≤ d*attenuation d y k := by
  have w := damp_six b.d0 b.lim hy h3 k
  have t := exp_pos (-(k*d))
  exact le_trans (sub_le_sub le_rfl (mul_le_mul (add_le_add_right u 2) u t.le
    (by have := t.trans_le u;positivity))) w

lemma three_high (b : Box d k) (hy : 3≤y) (h3 : y≤10) {Q : ℝ} (u : exp (-(k*d)) ≤ Q) :
    1.358*(y^2/(1+y^2)) - (1.35+0.675*Q)*Q ≤ d*attenuation d y k := by
  have w := damp_three b.d0 b.lim hy h3 k
  have t := exp_pos (-(k*d))
  exact le_trans (sub_le_sub le_rfl (mul_le_mul
    (add_le_add_right (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ)≤0.675)) 1.35) u t.le
    (by have := t.trans_le u;positivity))) w

lemma main_light (b : Box d k) (hp : 16 ≤ site d y k) (hy : 0≤y) (hu : y≤0.49) :
    guarded d y k := by
  have e := (log_central b.d0 k y).1
  have f := (cumulants b.d0 b.lim b.k48).2.2.1
  have g := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hu 2)
    (mul_nonneg b.pos.le (sq_nonneg y))
  apply shield_linear hp
  unfold site attenuation
  linarith only [e,g, mul_le_mul_of_nonneg_right f (show 0≤y^4 by positivity),
    mul_nonneg b.pos.le (sq_nonneg y)]

lemma card_light (b : Box d k) (hp : 16 ≤ site d y k) (hy : 0≤y)
    {S Y : ℝ} (hs : k*d≤S) (hu : y≤Y)
    (h : 6.1*Y^2 ≤ 3.3*(1-S^2/34)) : guarded d y k := by
  have e := (log_central b.d0 k y).1
  have f := scale_cap b.d0 k tight_atom3
  have u := b.d0
  have t := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 2)
    (Nat.cast_nonneg (α:=ℝ) k)
  have d1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hu 2) (scale_nn b.d0 k 3)
  have d2 : scaleSum d k 3*y^2 ≤ 3.3*scaleSum d k 1 := by
    linarith only [d1,mul_le_mul_of_nonneg_right f (sq_nonneg Y),
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) k),t,pile_factor b.d0 b.k48]
  apply shield_linear hp
  unfold site attenuation
  linarith only [e,mul_le_mul_of_nonneg_right d2 (sq_nonneg y)]
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real
noncomputable section
variable {d y : ℝ} {k : ℕ}

lemma partial_plane (b : Box d k) {T h c l u : ℝ} {r : ℕ}
    (ht : (k*d)^2*(1+y^2) ≤ T) (hb : 1≤h*k) (_hc : 0≤c) (_hl : 0≤l) (hu : 0≤u)
    (hr : r≤k) (ha : l*k ≤ r) (hz : (r:ℝ) ≤ u*k)
    (hw : 2*c ≤ l*(1-T*(u+h)*(2*u+h)/72))
    (hp : 0≤1-T*(u+h)*(2*u+h)/72) :
    k*(c*log (1+y^2)) ≤ attenuation d y k := by
  have d1 := b.d0
  have e := partial_log d1 y hr
  have a1 : (r:ℝ)+1 ≤ (u+h)*k := by linarith only [hb,hz]
  have a2 : (2*r:ℝ)+1 ≤ (2*u+h)*k := by linarith only [hb,hz]
  have a3 := mul_le_mul a1 a2 (by positivity) (by linarith only [a1,Nat.cast_nonneg (α:=ℝ) r])
  have v : 0≤h := nonneg_of_mul_nonneg_left (zero_le_one.trans hb)
    (by linarith only [b.kmin] : (0:ℝ)<k)
  have a4 := mul_le_mul_of_nonneg_left a3 (show 0≤d^2*(1+y^2) by positivity)
  have g : 1-T*(u+h)*(2*u+h)/72 ≤ 1-d^2*(1+y^2)*(r+1:ℝ)*(2*r+1:ℝ)/72 := by
    linarith only [a4,mul_le_mul_of_nonneg_right ht (show 0≤(u+h)*(2*u+h) by positivity)]
  have m := mul_le_mul ha g hp (Nat.cast_nonneg (α:=ℝ) r)
  have t : 2*k*c ≤ (r:ℝ)-d^2*(1+y^2)*r*(r+1:ℝ)*(2*r+1:ℝ)/72 := by
    linarith only [m,mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℝ) k)]
  linarith only [e,mul_le_mul_of_nonneg_right t
    (log_nonneg (show 1≤1+y^2 by simp [sq_nonneg]))]

lemma through (b : Box d k) {T a c : ℝ} (ht : (k*d)^2*(1+y^2) ≤ T)
    (ha : 0<a) (ha1 : a≤k) (hc : 0≤c)
    (hw : 2*c ≤ 1-T*(1+1/a)*(2+1/a)/72) :
    k*(c*log (1+y^2)) ≤ attenuation d y k := by
  apply partial_plane b (h:=1/a) (l:=1) (u:=1) (r:=k) ht _ hc
    (by norm_num) (by norm_num) le_rfl (by simp) (by simp) (by simpa using hw)
  · linarith only [hc,hw]
  rwa [one_div,inv_mul_eq_div,one_le_div ha]

lemma portion (b : Box d k) {T a c u : ℝ} (ht : (k*d)^2*(1+y^2) ≤ T)
    (ha : 0<a) (ha1 : a≤k) (hc : 0≤c) (hu : 0≤u) (hu1 : u≤1) (hu2 : 1/a≤u)
    (hw : 2*c ≤ (u-1/a)*(1-T*(u+1/a)*(2*u+1/a)/72))
    (hp : 0 ≤ 1-T*(u+1/a)*(2*u+1/a)/72) :
    k*(c*log (1+y^2)) ≤ attenuation d y k := by
  let r := ⌊u*k⌋₊
  have e : 1≤1/a*k := by rwa [one_div,inv_mul_eq_div,one_le_div ha]
  have m : (r:ℝ)≤u*k := Nat.floor_le (by positivity)
  have n := Nat.lt_floor_add_one (u*k)
  change u*k<(r:ℝ)+1 at n
  exact partial_plane b ht e hc (sub_nonneg.mpr hu2) hu
    (Nat.cast_le.mp (m.trans (mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) _) hu1)))
    (by linarith only [e,n]) m hw hp

lemma shell_end (b : Box d k) {A B : ℝ} (hs : k*d≤A)
    (hθ : k*d*y≤B) (hy : 0≤y) : (k*d)^2*(1+y^2) ≤ A^2+B^2 := by
  have e := b.d0
  linarith only [pow_le_pow_left₀ (by positivity) hs 2,pow_le_pow_left₀ (by positivity) hθ 2]

lemma shell_box (b : Box d k) {A Y : ℝ} (hs : k*d≤A)
    (hu : y≤Y) (hy : 0≤y) : (k*d)^2*(1+y^2) ≤ A^2*(1+Y^2) := by
  have e := b.d0
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hs 2)
    (add_le_add_right (pow_le_pow_left₀ hy hu 2) _) (by positivity) (sq_nonneg _)
end
end Sun.ColumnArc

/-! ## Exact checks for the intermediate intervals -/

namespace Sun.ColumnArc
open Real
noncomputable section
variable {d y : ℝ} {k : ℕ}

lemma span_0 (b : Box d k) (hp : 16 ≤ site d y k)
    (hs : k*d ≤ 1) (hy : 0≤y) (he : k*d*y ≤ 7) : guarded d y k := by
  rcases le_total y 2 with v|t0
  · have w := through b (c:=0.4264) (shell_box b hs v hy) (by norm_num) b.kmin
      (by norm_num) (by norm_num)
    exact shield_simple hp b.kmin (sq_nonneg _) (b.site_le y) (by
      linarith only [w,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k)
        (Real.log_nonneg (show 1≤1+y^2 by simp [sq_nonneg]))])
  rcases le_total y 5 with v|t1
  · have w := portion b (u:=0.68) (c:=0.2144) (shell_box b hs v hy) (by norm_num) b.kmin
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact shield_log (a:=(2:ℝ)^2) (m:=1.608) (z:=2.487) (w:=1)
      (by linarith only [hp]) (by norm_num) b.kmin (by norm_num) (by simpa using b.site_le y)
      (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) t0 2) w
      (log_lo (by norm_num) (by norm_num) (by norm_num))
      (log_hi (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
  have w := portion b (u:=0.49) (c:=0.1512) (shell_end b hs he hy) (by norm_num) b.kmin
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact shield_log (a:=(5:ℝ)^2) (m:=3.246) (z:=4.323) (w:=1)
    (by linarith only [hp]) (by norm_num) b.kmin (by norm_num) (by simpa using b.site_le y)
    (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) t1 2) w
    (log_lo (by norm_num) (by norm_num) (by norm_num))
    (log_hi (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)

lemma span_1 (b : Box d k) (hp : 16 ≤ site d y k)
    (hs : k*d ≤ 1.5) (hy : 0≤y) (hu : y ≤ 3) : guarded d y k := by
  rcases le_total y 1.1 with v|t0
  · have w := through b (c:=0.4268) (shell_box b hs v hy) (by norm_num) b.kmin
      (by norm_num) (by norm_num)
    exact shield_simple hp b.kmin (sq_nonneg _) (b.site_le y) (by
      linarith only [w,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k)
        (Real.log_nonneg (show 1≤1+y^2 by simp [sq_nonneg]))])
  rcases le_total y 2.1 with v|t1
  · have w := through b (c:=0.3209) (shell_box b hs v hy) (by norm_num) b.kmin
      (by norm_num) (by norm_num)
    exact shield_log (a:=(1.1:ℝ)^2) (m:=0.792) (z:=1.291) (w:=1)
      (by linarith only [hp]) (by norm_num) b.kmin (by norm_num) (by simpa using b.site_le y)
      (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) t0 2) w
      (log_lo (by norm_num) (by norm_num) (by norm_num))
      (log_hi (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
  have v := hu
  have w := portion b (u:=0.73) (c:=0.2313) (shell_box b hs v hy) (by norm_num) b.kmin
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact shield_log (a:=(2.1:ℝ)^2) (m:=1.686) (z:=2.584) (w:=1)
    (by linarith only [hp]) (by norm_num) b.kmin (by norm_num) (by simpa using b.site_le y)
    (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) t1 2) w
    (log_lo (by norm_num) (by norm_num) (by norm_num))
    (log_hi (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real
noncomputable section
variable {d y : ℝ} {k : ℕ}

lemma span_2 (b : Box d k) (hp : 16 ≤ site d y k)
    (hl : 1.5 ≤ k*d) (hs : k*d ≤ 2) (hy : 0≤y) (hu : y ≤ 1.5) : guarded d y k := by
  have hk : (52:ℝ)≤k := by
    have h := b.d0
    have p : 0≤k*d := by positivity
    by_contra! g
    have e : 1840*d ≤ k := le_of_mul_le_mul_right (by linarith only [b.quad]) h
    linarith only [hl,mul_lt_mul_of_pos_right g h,e,g]
  rcases le_total y 0.685 with e|t
  · exact card_light b hp hy hs e (by norm_num)
  rcases le_total y 1 with v|t0
  · have w := through b (c:=0.3823) (shell_box b hs v hy) (by norm_num) hk
      (by norm_num) (by norm_num)
    exact shield_log (a:=(0.685:ℝ)^2) (m:=0.384) (z:=0.423) (w:=1)
      (by linarith only [hp]) (by norm_num) hk (by norm_num) (by simpa using b.site_le y)
      (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) t 2) w
      (log_lo (by norm_num) (by norm_num) (by norm_num))
      (log_hi (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
  have v := hu
  have w := portion b (u:=0.96) (c:=0.3091) (shell_box b hs v hy) (by norm_num) hk
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact shield_log (a:=(1:ℝ)^2) (m:=0.693) (z:=1.18) (w:=1)
    (by linarith only [hp]) (by norm_num) hk (by norm_num) (by simpa using b.site_le y)
    (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) t0 2) w
    (log_lo (by norm_num) (by norm_num) (by norm_num))
    (log_hi (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)

lemma span_3 (b : Box d k) (hp : 16 ≤ site d y k)
    (hl : 2 ≤ k*d) (hs : k*d ≤ 2.5) (hy : 0≤y) (hu : y ≤ 1) : guarded d y k := by
  have hk : (66:ℝ)≤k := by
    linarith only [hl,mul_le_mul_of_nonneg_left (b.low (by linarith only [hs]))
      (Nat.cast_nonneg (α:=ℝ) k)]
  rcases le_total y 0.66 with e|t
  · exact card_light b hp hy hs e (by norm_num)
  rcases le_total y 0.8 with v|t0
  · have w := through b (c:=0.3492) (shell_box b hs v hy) (by norm_num) hk
      (by norm_num) (by norm_num)
    exact shield_log (a:=(0.66:ℝ)^2) (m:=0.361) (z:=0.588) (w:=1)
      (by linarith only [hp]) (by norm_num) hk (by norm_num) (by simpa using b.site_le y)
      (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) t 2) w
      (log_lo (by norm_num) (by norm_num) (by norm_num))
      (log_hi (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
  have v := hu
  have w := portion b (u:=0.98) (c:=0.3177) (shell_box b hs v hy) (by norm_num) hk
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact shield_log (a:=(0.8:ℝ)^2) (m:=0.494) (z:=0.972) (w:=1)
    (by linarith only [hp]) (by norm_num) hk (by norm_num) (by simpa using b.site_le y)
    (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) t0 2) w
    (log_lo (by norm_num) (by norm_num) (by norm_num))
    (log_hi (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real
noncomputable section
variable {d y : ℝ} {k : ℕ}

lemma span_4 (b : Box d k) (hp : 16 ≤ site d y k)
    (hl : 2.5 ≤ k*d) (hs : k*d ≤ 2.8) (hy : 0≤y) (hu : y ≤ 1) : guarded d y k := by
  have hk : (83:ℝ)≤k := by
    linarith only [hl,mul_le_mul_of_nonneg_left (b.low (by linarith only [hs]))
      (Nat.cast_nonneg (α:=ℝ) k)]
  rcases le_total y 0.64 with e|t
  · exact card_light b hp hy hs e (by norm_num)
  rcases le_total y 0.78 with v|t0
  · have w := portion b (u:=0.97) (c:=0.3181) (shell_box b hs v hy) (by norm_num) hk
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact shield_log (a:=(0.64:ℝ)^2) (m:=0.343) (z:=0.755) (w:=1)
      (by linarith only [hp]) (by norm_num) hk (by norm_num) (by simpa using b.site_le y)
      (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) t 2) w
      (log_lo (by norm_num) (by norm_num) (by norm_num))
      (log_hi (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
  have v := hu
  have w := portion b (u:=0.87) (c:=0.2846) (shell_box b hs v hy) (by norm_num) hk
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact shield_log (a:=(0.78:ℝ)^2) (m:=0.475) (z:=1.151) (w:=1)
    (by linarith only [hp]) (by norm_num) hk (by norm_num) (by simpa using b.site_le y)
    (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) t0 2) w
    (log_lo (by norm_num) (by norm_num) (by norm_num))
    (log_hi (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)

lemma span_5 (b : Box d k) (hp : 16 ≤ site d y k)
    (hl : 2.8 ≤ k*d) (hs : k*d ≤ 3) (hy : 0≤y) (hu : y ≤ 1) : guarded d y k := by
  have hk : (93:ℝ)≤k := by
    linarith only [hl,mul_le_mul_of_nonneg_left (b.low (by linarith only [hs]))
      (Nat.cast_nonneg (α:=ℝ) k)]
  rcases le_total y 0.625 with e|t
  · exact card_light b hp hy hs e (by norm_num)
  rcases le_total y 0.75 with v|t0
  · have w := portion b (u:=0.92) (c:=0.3016) (shell_box b hs v hy) (by norm_num) hk
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact shield_log (a:=(0.625:ℝ)^2) (m:=0.329) (z:=0.822) (w:=1)
      (by linarith only [hp]) (by norm_num) hk (by norm_num) (by simpa using b.site_le y)
      (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) t 2) w
      (log_lo (by norm_num) (by norm_num) (by norm_num))
      (log_hi (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
  have v := hu
  have w := portion b (u:=0.81) (c:=0.2659) (shell_box b hs v hy) (by norm_num) hk
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact shield_log (a:=(0.75:ℝ)^2) (m:=0.446) (z:=1.186) (w:=1)
    (by linarith only [hp]) (by norm_num) hk (by norm_num) (by simpa using b.site_le y)
    (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) t0 2) w
    (log_lo (by norm_num) (by norm_num) (by norm_num))
    (log_hi (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real
noncomputable section
variable {d y : ℝ} {k : ℕ}

lemma outer_0_0 (b : Box d k) (hp : 16 ≤ site d y k)
    (hl : 1 ≤ k*d) (hs : k*d ≤ 1.13) (ha : 3 ≤ y) (hr : y ≤ 6) : guarded d y k := by
  have ha0 : 3≤y := by linarith only [ha]
  have hr0 : y≤10 := by linarith only [hr]
  have t : exp (-(k*d)) ≤ 0.3679 := weight_upper hl (exp_cut (by norm_num) (by norm_num) (by norm_num))
  have z := three_high b ha0 hr0 t
  exact shield_box (z:=4.634) b.d0 (b.d_le (v:=0.0248) hs (by norm_num) (by norm_num))
    (by norm_num) hp (b.card_site hs y) z (by norm_num) ha hr (by norm_num) (by norm_num)
    (log_hi (by norm_num) (by norm_num) (by norm_num)) (by norm_num)

lemma outer_0_1 (b : Box d k) (hp : 16 ≤ site d y k)
    (hl : 1 ≤ k*d) (hs : k*d ≤ 1.13) (ha : 6 ≤ y) (hr : y ≤ 10) : guarded d y k := by
  have ha0 : 3≤y := by linarith only [ha]
  have hr0 : y≤10 := by linarith only [hr]
  have t : exp (-(k*d)) ≤ 0.3679 := weight_upper hl (exp_cut (by norm_num) (by norm_num) (by norm_num))
  have z := three_high b ha0 hr0 t
  exact shield_box (z:=5.66) b.d0 (b.d_le (v:=0.0248) hs (by norm_num) (by norm_num))
    (by norm_num) hp (b.card_site hs y) z (by norm_num) ha hr (by norm_num) (by norm_num)
    (log_hi (by norm_num) (by norm_num) (by norm_num)) (by norm_num)

lemma outer_1_0 (b : Box d k) (hp : 16 ≤ site d y k)
    (hl : 1.13 ≤ k*d) (hs : k*d ≤ 1.26) (ha : 3 ≤ y) (hr : y ≤ 6) : guarded d y k := by
  have ha0 : 3≤y := by linarith only [ha]
  have hr0 : y≤10 := by linarith only [hr]
  have t : exp (-(k*d)) ≤ 0.3231 := weight_upper hl (exp_cut (by norm_num) (by norm_num) (by norm_num))
  have z := three_high b ha0 hr0 t
  exact shield_box (z:=4.689) b.d0 (b.d_le (v:=0.0262) hs (by norm_num) (by norm_num))
    (by norm_num) hp (b.card_site hs y) z (by norm_num) ha hr (by norm_num) (by norm_num)
    (log_hi (by norm_num) (by norm_num) (by norm_num)) (by norm_num)

lemma outer_1_1 (b : Box d k) (hp : 16 ≤ site d y k)
    (hl : 1.13 ≤ k*d) (hs : k*d ≤ 1.26) (ha : 6 ≤ y) (hr : y ≤ 10) : guarded d y k := by
  have ha0 : 3≤y := by linarith only [ha]
  have hr0 : y≤10 := by linarith only [hr]
  have t : exp (-(k*d)) ≤ 0.3231 := weight_upper hl (exp_cut (by norm_num) (by norm_num) (by norm_num))
  have z := three_high b ha0 hr0 t
  exact shield_box (z:=5.714) b.d0 (b.d_le (v:=0.0262) hs (by norm_num) (by norm_num))
    (by norm_num) hp (b.card_site hs y) z (by norm_num) ha hr (by norm_num) (by norm_num)
    (log_hi (by norm_num) (by norm_num) (by norm_num)) (by norm_num)

lemma outer_2_0 (b : Box d k) (hp : 16 ≤ site d y k)
    (hl : 1.26 ≤ k*d) (hs : k*d ≤ 1.5) (ha : 3 ≤ y) (hr : y ≤ 6) : guarded d y k := by
  have ha0 : 3≤y := by linarith only [ha]
  have hr0 : y≤10 := by linarith only [hr]
  have t : exp (-(k*d)) ≤ 0.2837 := weight_upper hl (exp_cut (by norm_num) (by norm_num) (by norm_num))
  have z := three_high b ha0 hr0 t
  exact shield_box (z:=4.762) b.d0 (b.d_le (v:=0.029) hs (by norm_num) (by norm_num))
    (by norm_num) hp (b.card_site hs y) z (by norm_num) ha hr (by norm_num) (by norm_num)
    (log_hi (by norm_num) (by norm_num) (by norm_num)) (by norm_num)

lemma outer_2_1 (b : Box d k) (hp : 16 ≤ site d y k)
    (hl : 1.26 ≤ k*d) (hs : k*d ≤ 1.5) (ha : 6 ≤ y) (hr : y ≤ 10) : guarded d y k := by
  have ha0 : 3≤y := by linarith only [ha]
  have hr0 : y≤10 := by linarith only [hr]
  have t : exp (-(k*d)) ≤ 0.2837 := weight_upper hl (exp_cut (by norm_num) (by norm_num) (by norm_num))
  have z := three_high b ha0 hr0 t
  exact shield_box (z:=5.788) b.d0 (b.d_le (v:=0.029) hs (by norm_num) (by norm_num))
    (by norm_num) hp (b.card_site hs y) z (by norm_num) ha hr (by norm_num) (by norm_num)
    (log_hi (by norm_num) (by norm_num) (by norm_num)) (by norm_num)

lemma outer_3_0 (b : Box d k) (hp : 16 ≤ site d y k)
    (hl : 1.5 ≤ k*d) (hs : k*d ≤ 4) (ha : 3 ≤ y) (hr : y ≤ 6) : guarded d y k := by
  have ha0 : 3≤y := by linarith only [ha]
  have hr0 : y≤10 := by linarith only [hr]
  have t : exp (-(k*d)) ≤ 0.2232 := weight_upper hl (exp_cut (by norm_num) (by norm_num) (by norm_num))
  have z := three_high b ha0 hr0 t
  exact shield_box (z:=5.516) b.d0 (b.low (by linarith only [hs]))
    (by norm_num) hp (b.cap_site y) z (by norm_num) ha hr (by norm_num) (by norm_num)
    (log_hi (by norm_num) (by norm_num) (by norm_num)) (by norm_num)

lemma outer_3_1 (b : Box d k) (hp : 16 ≤ site d y k)
    (hl : 1.5 ≤ k*d) (hs : k*d ≤ 4) (ha : 6 ≤ y) (hr : y ≤ 10) : guarded d y k := by
  have ha0 : 3≤y := by linarith only [ha]
  have hr0 : y≤10 := by linarith only [hr]
  have t : exp (-(k*d)) ≤ 0.2232 := weight_upper hl (exp_cut (by norm_num) (by norm_num) (by norm_num))
  have z := three_high b ha0 hr0 t
  exact shield_box (z:=6.544) b.d0 (b.low (by linarith only [hs]))
    (by norm_num) hp (b.cap_site y) z (by norm_num) ha hr (by norm_num) (by norm_num)
    (log_hi (by norm_num) (by norm_num) (by norm_num)) (by norm_num)

lemma outer_4_0 (b : Box d k) (hp : 16 ≤ site d y k)
    (hl : 4 ≤ k*d) (ha : 3 ≤ y) (hr : y ≤ 6) : guarded d y k := by
  have ha0 : 3≤y := by linarith only [ha]
  have hr0 : y≤10 := by linarith only [hr]
  have t : exp (-(k*d)) ≤ 0.0184 := weight_upper hl (exp_cut (by norm_num) (by norm_num) (by norm_num))
  have z := three_high b ha0 hr0 t
  exact shield_box (z:=5.227) b.d0 b.top
    (by norm_num) hp (b.cap_site y) z (by norm_num) ha hr (by norm_num) (by norm_num)
    (log_hi (by norm_num) (by norm_num) (by norm_num)) (by norm_num)

lemma outer_4_1 (b : Box d k) (hp : 16 ≤ site d y k)
    (hl : 4 ≤ k*d) (ha : 6 ≤ y) (hr : y ≤ 10) : guarded d y k := by
  have ha0 : 3≤y := by linarith only [ha]
  have hr0 : y≤10 := by linarith only [hr]
  have t : exp (-(k*d)) ≤ 0.0184 := weight_upper hl (exp_cut (by norm_num) (by norm_num) (by norm_num))
  have z := three_high b ha0 hr0 t
  exact shield_box (z:=6.254) b.d0 b.top
    (by norm_num) hp (b.cap_site y) z (by norm_num) ha hr (by norm_num) (by norm_num)
    (log_hi (by norm_num) (by norm_num) (by norm_num)) (by norm_num)

theorem outer_grid (b : Box d k) (hp : 16 ≤ site d y k)
    (h : 1 ≤ k*d) (v : 3 ≤ y) (u : y ≤ 10) : guarded d y k := by
  rcases le_total (k*d) 1.13 with hs|hs
  · rcases le_total y 6 with e|e
    · exact outer_0_0 b hp h hs v e
    exact outer_0_1 b hp h hs e u
  have hnext0 := hs
  rcases le_total (k*d) 1.26 with hs|hs
  · rcases le_total y 6 with e|e
    · exact outer_1_0 b hp hnext0 hs v e
    exact outer_1_1 b hp hnext0 hs e u
  have hnext1 := hs
  rcases le_total (k*d) 1.5 with hs|hs
  · rcases le_total y 6 with e|e
    · exact outer_2_0 b hp hnext1 hs v e
    exact outer_2_1 b hp hnext1 hs e u
  have hnext2 := hs
  rcases le_total (k*d) 4 with hs|hs
  · rcases le_total y 6 with e|e
    · exact outer_3_0 b hp hnext2 hs v e
    exact outer_3_1 b hp hnext2 hs e u
  have hnext3 := hs
  rcases le_total y 6 with e|e
  · exact outer_4_0 b hp hnext3 v e
  exact outer_4_1 b hp hnext3 e u
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real
noncomputable section
variable {d y : ℝ} {k : ℕ}

lemma to_three (b : Box d k) (hp : 16 ≤ site d y k)
    (hl : 4.1 ≤ k*d) (ha : 1.5 ≤ y) (hr : y ≤ 3) : guarded d y k := by
  have hy : 0≤y := by linarith only [ha]
  have hr0 : y≤3 := by linarith only [hr]
  have t : exp (-(k*d)) ≤ 0.0167 := weight_upper hl (exp_cut (by norm_num) (by norm_num) (by norm_num))
  have z := two_high b hy hr0 t
  exact shield_box (z:=3.837) b.d0 b.top
    (by norm_num) hp (b.cap_site y) z (by norm_num) ha hr (by norm_num) (by norm_num)
    (log_hi (by norm_num) (by norm_num) (by norm_num)) (by norm_num)

lemma to_two (b : Box d k) (hp : 16 ≤ site d y k)
    (hl : 2 ≤ k*d) (hs : k*d ≤ 4.1) (ha : 1 ≤ y) (hr : y ≤ 3) : guarded d y k := by
  have hy : 0≤y := by linarith only [ha]
  have hr0 : y≤3 := by linarith only [hr]
  have t : exp (-(k*d)) ≤ 0.1354 := weight_upper hl (exp_cut (by norm_num) (by norm_num) (by norm_num))
  have z := two_high b hy hr0 t
  exact shield_rise (z:=1.926) b.d0 (b.low (by linarith only [hs]))
    (by norm_num) hp (b.cap_site y) z (by norm_num) ha hr (by norm_num) (by norm_num)
    (log_hi (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)

lemma to_small (b : Box d k) (hp : 16 ≤ site d y k)
    (hl : 1.5 ≤ k*d) (hs : k*d ≤ 4.1) (ha : 1.5 ≤ y) (hr : y ≤ 3) : guarded d y k := by
  have hy : 0≤y := by linarith only [ha]
  have hr0 : y≤3 := by linarith only [hr]
  have t : exp (-(k*d)) ≤ 0.2232 := weight_upper hl (exp_cut (by norm_num) (by norm_num) (by norm_num))
  have z := two_high b hy hr0 t
  exact shield_rise (z:=2.737) b.d0 (b.low (by linarith only [hs]))
    (by norm_num) hp (b.cap_site y) z (by norm_num) ha hr (by norm_num) (by norm_num)
    (log_hi (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real
noncomputable section
variable {d y : ℝ} {k : ℕ}

lemma trans_0 (b : Box d k) (hp : 16 ≤ site d y k)
    (hl : 3 ≤ k*d) (hs : k*d ≤ 3.3) (ha : 0.594 ≤ y) (hr : y ≤ 1.5) : guarded d y k := by
  have hy : 0≤y := by linarith only [ha]
  have hr0 : y≤3 := by linarith only [hr]
  have t : exp (-(k*d)) ≤ 0.0499 := weight_upper hl (exp_cut (by norm_num) (by norm_num) (by norm_num))
  have z := two_high b hy hr0 t
  exact shield_rise (z:=0.884) b.d0 (b.low (by linarith only [hs]))
    (by norm_num) hp (b.cap_site y) z (by norm_num) ha hr (by norm_num) (by norm_num)
    (log_hi (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)

lemma trans_1 (b : Box d k) (hp : 16 ≤ site d y k)
    (hl : 3.3 ≤ k*d) (hs : k*d ≤ 3.7) (ha : 0.55 ≤ y) (hr : y ≤ 1.5) : guarded d y k := by
  have hy : 0≤y := by linarith only [ha]
  have hr0 : y≤3 := by linarith only [hr]
  have t : exp (-(k*d)) ≤ 0.037 := weight_upper hl (exp_cut (by norm_num) (by norm_num) (by norm_num))
  have z := two_high b hy hr0 t
  exact shield_rise (z:=0.73) b.d0 (b.low (by linarith only [hs]))
    (by norm_num) hp (b.cap_site y) z (by norm_num) ha hr (by norm_num) (by norm_num)
    (log_hi (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)

lemma trans_2 (b : Box d k) (hp : 16 ≤ site d y k)
    (hl : 3.7 ≤ k*d) (hs : k*d ≤ 4.1) (ha : 0.51 ≤ y) (hr : y ≤ 1.5) : guarded d y k := by
  have hy : 0≤y := by linarith only [ha]
  have hr0 : y≤3 := by linarith only [hr]
  have t : exp (-(k*d)) ≤ 0.0248 := weight_upper hl (exp_cut (by norm_num) (by norm_num) (by norm_num))
  have z := two_high b hy hr0 t
  exact shield_rise (z:=0.579) b.d0 (b.low (by linarith only [hs]))
    (by norm_num) hp (b.cap_site y) z (by norm_num) ha hr (by norm_num) (by norm_num)
    (log_hi (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)

lemma trans_3 (b : Box d k) (hp : 16 ≤ site d y k)
    (hl : 4.1 ≤ k*d) (hs : k*d ≤ 7) (ha : 0.49 ≤ y) (hr : y ≤ 1.5) : guarded d y k := by
  have hy : 0≤y := by linarith only [ha]
  have hr0 : y≤3 := by linarith only [hr]
  have t : exp (-(k*d)) ≤ 0.0167 := weight_upper hl (exp_cut (by norm_num) (by norm_num) (by norm_num))
  have z := two_high b hy hr0 t
  exact shield_rise (z:=0.466) b.d0 (b.med (by linarith only [hs]))
    (by norm_num) hp (b.cap_site y) z (by norm_num) ha hr (by norm_num) (by norm_num)
    (log_hi (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)

lemma trans_4 (b : Box d k) (hp : 16 ≤ site d y k)
    (hl : 7 ≤ k*d) (ha : 0.49 ≤ y) (hr : y ≤ 1.5) : guarded d y k := by
  have hy : 0≤y := by linarith only [ha]
  have hr0 : y≤3 := by linarith only [hr]
  have t : exp (-(k*d)) ≤ 0.001 := weight_upper hl (exp_cut (by norm_num) (by norm_num) (by norm_num))
  have z := two_high b hy hr0 t
  exact shield_rise (z:=0.211) b.d0 b.top
    (by norm_num) hp (b.cap_site y) z (by norm_num) ha hr (by norm_num) (by norm_num)
    (log_hi (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)

theorem trans_grid (b : Box d k) (hp : 16 ≤ site d y k)
    (h : 3 ≤ k*d) (v : 0 ≤ y) (u : y ≤ 1.5) : guarded d y k := by
  rcases le_total (k*d) 3.3 with hs0|hs0
  · rcases le_total y 0.594 with e|e
    · exact card_light b hp v hs0 e (by norm_num)
    exact trans_0 b hp h hs0 e u
  rcases le_total (k*d) 3.7 with hs1|hs1
  · rcases le_total y 0.55 with e|e
    · exact card_light b hp v hs1 e (by norm_num)
    exact trans_1 b hp hs0 hs1 e u
  rcases le_total (k*d) 4.1 with hs2|hs2
  · rcases le_total y 0.51 with e|e
    · exact card_light b hp v hs2 e (by norm_num)
    exact trans_2 b hp hs1 hs2 e u
  rcases le_total (k*d) 7 with hs3|hs3
  · rcases le_total y 0.49 with e|e
    · exact main_light b hp v e
    exact trans_3 b hp hs2 hs3 e u
  rcases le_total y 0.49 with e|e
  · exact main_light b hp v e
  exact trans_4 b hp hs3 e u
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real
noncomputable section
variable {d y : ℝ} {k : ℕ}

lemma below_three (b : Box d k) (hp : 16 ≤ site d y k) (hy : 0≤y) (hr : y≤3) :
    guarded d y k := by
  rcases le_total (k*d) 1.5 with a|a
  · exact span_1 b hp a hy hr
  rcases le_total (k*d) 2 with u|u
  · rcases le_total y 1.5 with h|h
    · exact span_2 b hp a u hy h
    exact to_small b hp a (by linarith only [u]) h hr
  rcases le_total 3 (k*d) with e|e
  · rcases le_total y 1.5 with h|h
    · exact trans_grid b hp e hy h
    rcases le_total (k*d) 4.1 with w|w
    · exact to_small b hp a w h hr
    exact to_three b hp w h hr
  rcases le_total 1 y with h|h
  · exact to_two b hp u (by linarith only [e]) h hr
  rcases le_total (k*d) 2.5 with r|r
  · exact span_3 b hp u r hy h
  rcases le_total (k*d) 2.8 with w|w
  · exact span_4 b hp r w hy h
  exact span_5 b hp w e hy h

theorem middle (b : Box d k) (hp : 16 ≤ site d y k) (hy : 0≤y)
    (h : (k*d≤1 ∧ k*d*y≤7) ∨ (1≤k*d ∧ y≤10)) :
    guarded d y k := by
  rcases h with h|h
  · exact span_0 b hp h.1 hy h.2
  rcases le_total y 3 with u|u
  · exact below_three b hp hy u
  exact outer_grid b hp h.1 u h.2

lemma guard_radius (hp : 16 ≤ site d y k) (g : guarded d y k) :
    exp (-attenuation d y k) * site d y k ^ 4 ≤ 200 := by
  have p : 0 < site d y k := by linarith only [hp]
  have e := exp_le_exp.mpr g
  rw [exp_add,show (4:ℝ)*log (site d y k/16) = (↑(4:ℕ):ℝ)*log (site d y k/16) by norm_num,
    exp_nat_mul,exp_log (by positivity)] at e
  have a : 328 ≤ exp 5.8 := by
    have v : 18.12 ≤ exp 2.9 := (show (18.12:ℝ)≤(1+2.9/16+(2.9/16)^2/2+(2.9/16)^3/6)^16
      by norm_num).trans (exp_lo16 (by norm_num))
    rw [show (5.8:ℝ)=2.9+2.9 by norm_num,exp_add,←sq]
    exact (show (328:ℝ)≤18.12^2 by norm_num).trans (pow_le_pow_left₀ (by norm_num) v 2)
  rw [exp_neg,inv_mul_eq_div,div_le_iff₀ (exp_pos _)]
  linarith only [e,mul_le_mul_of_nonneg_right a (show 0≤(site d y k/16)^4 by positivity),
    show 0≤(site d y k)^4 by positivity]
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.Saddle Sun.Fixed Sun.Reflect Finset
noncomputable section

def Flat (d y : ℝ) (k : ℕ) :=
  exp (-attenuation d y k)^2 * scaleSum d k 1 ^ 3 ≤ 0.0006^2 * d^6

lemma exp_bound24 {x : ℝ} (hx : 0≤x) :
    2.718^24*(1+x/16+(x/16)^2/2+(x/16)^3/6)^16 ≤ exp (24+x) := by
  have w : (2.718:ℝ)≤exp 1 := by linarith only [exp_one_gt_d9]
  have a := mul_le_mul (pow_le_pow_left₀ (by norm_num) w 24) (exp_lo16 hx)
    (by positivity) (by positivity)
  rw [←exp_nat_mul,Nat.cast_ofNat,mul_one,←exp_add] at a
  exact a

lemma decay_bound {t x L z : ℝ} (ht : 0<t) (hz : 0≤z)
    (hx : 0≤x) (hL : 24+x+4.5*log t ≤ L)
    (e : 1 ≤ z * (2.718^24*(1+x/16+(x/16)^2/2+(x/16)^3/6)^16)^2) :
    exp (-L)^2 * t^9 ≤ z := by
  have b := pow_le_pow_left₀ (by positivity) (exp_bound24 hx) 2
  have f := e.trans (mul_le_mul_of_nonneg_left b hz)
  have k : exp (24+x)^2 ≤ exp L^2/t^9 := by
    rw [← exp_nat_mul,← exp_nat_mul,show t^9=exp (9*log t) by
      rw [←show (↑(9:ℕ):ℝ)=9 by norm_num,exp_nat_mul,exp_log ht],
      ← exp_sub,exp_le_exp]
    norm_num only [Nat.cast_ofNat]
    linarith only [hL]
  have g := f.trans (mul_le_mul_of_nonneg_left k hz)
  rw [exp_neg,inv_pow,inv_mul_eq_div,div_le_iff₀ (by positivity)]
  rw [←mul_div_assoc,le_div_iff₀ (by positivity),one_mul] at g
  exact g

lemma flat_limit {d u B W L x : ℝ} (hd : 0<d) (hu : d≤u)
    (hb : 0≤B) (hW : 0<W) (hc : d*B≤W) (hx : 0≤x)
    (hL : u*(24+x) ≤ d*L)
    (h : W^3 ≤ 0.0006^2 * u^9 * (2.718^24*(1+x/16+(x/16)^2/2+(x/16)^3/6)^16)^2) :
    exp (-L)^2 * B^3 ≤ 0.0006^2 * d^6 := by
  have hp := hd.trans_le hu
  have e := log_le_sub_one_of_pos (div_pos hp hd)
  have f := mul_le_mul_of_nonneg_left e hd.le
  rw [mul_sub,mul_div_cancel₀ _ hd.ne'] at f
  have l : 24+x+4.5*log (u/d) ≤ L := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [hL,f,hu,mul_le_mul_of_nonneg_right hu hx]
  have v := decay_bound (div_pos hp hd) (z:=0.0006^2*u^9/W^3) (by positivity) hx l
    (by rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul];exact h)
  rw [div_pow] at v
  field_simp at v
  have q := pow_le_pow_left₀ (mul_nonneg hd.le hb) hc 3
  apply le_of_mul_le_mul_left _ (show 0<d^3 by positivity)
  linarith only [mul_le_mul_of_nonneg_left q (sq_nonneg (exp (-L))),v]

lemma flat_far {d y u W x Q : ℝ} {k : ℕ} (b : Box d k) (hy : 10≤y) (hπ : d*y≤π)
    (hu : d≤u) (hW : 0<W) (hc : d*scaleSum d k 1 ≤ W)
    (hq : exp (-(k*d)) ≤ Q) (hx : 0≤x) (hL : u*(24+x) ≤ 0.989-1.102*Q)
    (h : W^3 ≤ 0.0006^2 * u^9 * (2.718^24*(1+x/16+(x/16)^2/2+(x/16)^3/6)^16)^2) : Flat d y k :=
  flat_limit b.d0 hu b.pos.le hW hc hx
    (hL.trans (le_trans (by linarith only [hq]) (harmonic_far b.d0 b.lim hy hπ k))) h
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real
noncomputable section
variable {d y : ℝ} {k : ℕ}

lemma long_0 (b : Box d k) (hy : 10≤y) (hπ : d*y≤π)
    (hl : 1 ≤ k*d) (hs : k*d ≤ 1.04) : Flat d y k := by
  have t : exp (-(k*d)) ≤ 0.3679 := weight_upper hl (exp_cut (by norm_num) (by norm_num) (by norm_num))
  have h : d*scaleSum d k 1 ≤ 1.04 := (mul_le_mul_of_nonneg_left b.card b.d0.le).trans (by rw [mul_comm]; exact hs)
  exact flat_far (x:=0.54) b hy hπ (b.d_le (v:=0.02378) hs (by norm_num) (by norm_num)) (by norm_num) h t (by norm_num)
    (by norm_num) (by norm_num)

lemma long_1 (b : Box d k) (hy : 10≤y) (hπ : d*y≤π)
    (hl : 1.04 ≤ k*d) (hs : k*d ≤ 1.1) : Flat d y k := by
  have t : exp (-(k*d)) ≤ 0.3535 := weight_upper hl (exp_cut (by norm_num) (by norm_num) (by norm_num))
  have h : d*scaleSum d k 1 ≤ 1.1 := (mul_le_mul_of_nonneg_left b.card b.d0.le).trans (by rw [mul_comm]; exact hs)
  exact flat_far (x:=0.5) b hy hπ (b.d_le (v:=0.02446) hs (by norm_num) (by norm_num)) (by norm_num) h t (by norm_num)
    (by norm_num) (by norm_num)

lemma long_2 (b : Box d k) (hy : 10≤y) (hπ : d*y≤π)
    (hl : 1.1 ≤ k*d) (hs : k*d ≤ 1.2) : Flat d y k := by
  have t : exp (-(k*d)) ≤ 0.3329 := weight_upper hl (exp_cut (by norm_num) (by norm_num) (by norm_num))
  have h : d*scaleSum d k 1 ≤ 1.2 := (mul_le_mul_of_nonneg_left b.card b.d0.le).trans (by rw [mul_comm]; exact hs)
  exact flat_far (x:=0.35) b hy hπ (b.d_le (v:=0.02554) hs (by norm_num) (by norm_num)) (by norm_num) h t (by norm_num)
    (by norm_num) (by norm_num)

lemma long_3 (b : Box d k) (hy : 10≤y) (hπ : d*y≤π)
    (hl : 1.2 ≤ k*d) (hs : k*d ≤ 1.35) : Flat d y k := by
  have t : exp (-(k*d)) ≤ 0.3013 := weight_upper hl (exp_cut (by norm_num) (by norm_num) (by norm_num))
  have h : d*scaleSum d k 1 ≤ 1.35 := (mul_le_mul_of_nonneg_left b.card b.d0.le).trans (by rw [mul_comm]; exact hs)
  exact flat_far (x:=0.25) b hy hπ (b.d_le (v:=0.02709) hs (by norm_num) (by norm_num)) (by norm_num) h t (by norm_num)
    (by norm_num) (by norm_num)

lemma long_4 (b : Box d k) (hy : 10≤y) (hπ : d*y≤π)
    (hl : 1.35 ≤ k*d) (hs : k*d ≤ 1.55) : Flat d y k := by
  have t : exp (-(k*d)) ≤ 0.2593 := weight_upper hl (exp_cut (by norm_num) (by norm_num) (by norm_num))
  have h : d*scaleSum d k 1 ≤ 1.55 := (mul_le_mul_of_nonneg_left b.card b.d0.le).trans (by rw [mul_comm]; exact hs)
  exact flat_far (x:=0.22) b hy hπ (b.d_le (v:=0.02903) hs (by norm_num) (by norm_num)) (by norm_num) h t (by norm_num)
    (by norm_num) (by norm_num)

lemma long_5 (b : Box d k) (hy : 10≤y) (hπ : d*y≤π)
    (hl : 1.55 ≤ k*d) (hs : k*d ≤ 1.85) : Flat d y k := by
  have t : exp (-(k*d)) ≤ 0.2123 := weight_upper hl (exp_cut (by norm_num) (by norm_num) (by norm_num))
  have h : d*scaleSum d k 1 ≤ 1.85 := (mul_le_mul_of_nonneg_left b.card b.d0.le).trans (by rw [mul_comm]; exact hs)
  exact flat_far (x:=1.16) b hy hπ (b.low (by linarith only [hs])) (by norm_num) h t (by norm_num)
    (by norm_num) (by norm_num)

lemma long_6 (b : Box d k) (hy : 10≤y) (hπ : d*y≤π)
    (hl : 1.85 ≤ k*d) (hs : k*d ≤ 4.1) : Flat d y k := by
  have t : exp (-(k*d)) ≤ 0.1573 := weight_upper hl (exp_cut (by norm_num) (by norm_num) (by norm_num))
  have h : d*scaleSum d k 1 ≤ 3.29 := b.cap
  exact flat_far (x:=2) b hy hπ (b.low hs) (by norm_num) h t (by norm_num)
    (by norm_num) (by norm_num)

lemma long_7 (b : Box d k) (hy : 10≤y) (hπ : d*y≤π)
    (hl : 4.1 ≤ k*d) : Flat d y k := by
  have t : exp (-(k*d)) ≤ 0.0167 := weight_upper hl (exp_cut (by norm_num) (by norm_num) (by norm_num))
  have h : d*scaleSum d k 1 ≤ 3.29 := b.cap
  exact flat_far (x:=0.26) b hy hπ (b.top) (by norm_num) h t (by norm_num)
    (by norm_num) (by norm_num)

lemma flat_long (b : Box d k) (hl : 1≤k*d) (hy : 10≤y) (hπ : d*y≤π) : Flat d y k := by
  rcases le_total (k*d) 1.04 with u0|u0
  · exact long_0 b hy hπ hl u0
  rcases le_total (k*d) 1.1 with u1|u1
  · exact long_1 b hy hπ u0 u1
  rcases le_total (k*d) 1.2 with u2|u2
  · exact long_2 b hy hπ u1 u2
  rcases le_total (k*d) 1.35 with u3|u3
  · exact long_3 b hy hπ u2 u3
  rcases le_total (k*d) 1.55 with u4|u4
  · exact long_4 b hy hπ u3 u4
  rcases le_total (k*d) 1.85 with u5|u5
  · exact long_5 b hy hπ u4 u5
  rcases le_total (k*d) 4.1 with u6|u6
  · exact long_6 b hy hπ u5 u6
  exact long_7 b hy hπ u6
end
end Sun.ColumnArc

/-! ## Far arcs and short products -/

namespace Sun.ColumnArc
open Finset Real
noncomputable section

def strip (k : ℕ) (v : ℝ) := ∑ j ∈ range k, sin (((j:ℝ)+1)*v)^2

def tent (k : ℕ) (v : ℝ) := ∑ j ∈ range k, ((k:ℝ)-(j+1))*sin (((j:ℝ)+1)*v)^2

lemma strip_eq (k : ℕ) (v : ℝ) :
    4*sin v * strip k v = (2*k+1:ℝ)*sin v - sin ((2*k+1:ℝ)*v) := by
  induction k with
  | zero => simp [strip]
  | succ k ih =>
    have e (x : ℝ) : 4*sin v*sin x^2 = 2*sin v - sin (2*x+v) + sin (2*x-v) := by
      rw [sin_add,sin_sub,cos_two_mul_eq_one_sub]
      ring
    have h : strip (k+1) v = strip k v + sin (((k:ℝ)+1)*v)^2 := sum_range_succ _ _
    rw [h,mul_add,ih,e,Nat.cast_add_one,
      show 2*(((k:ℝ)+1)*v)+v=(2*(k+1)+1:ℝ)*v by ring,
      show 2*(((k:ℝ)+1)*v)-v=(2*k+1:ℝ)*v by ring]
    ring

lemma tent_step (k : ℕ) (v : ℝ) : tent (k+1) v = tent k v + strip k v := by
  rw [tent,sum_range_succ,Nat.cast_add_one,sub_self,zero_mul,add_zero,tent,strip,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

lemma tent_eq (k : ℕ) (v : ℝ) :
    4*sin v^2 * tent k v = (k:ℝ)^2*sin v^2 - sin (k*v)^2 := by
  induction k with
  | zero => simp [tent]
  | succ k ih =>
    have e (x : ℝ) : sin (x+v)^2 - sin x^2 = sin (2*x+v)*sin v := by
      rw [sin_add,sin_add,sin_two_mul,cos_two_mul_eq_one_sub]
      linear_combination sin x^2 * (sin_sq_add_cos_sq v) +
        sin v^2 * (sin_sq_add_cos_sq x)
    have a := e (k*v)
    rw [show 2*((k:ℝ)*v)+v=(2*k+1:ℝ)*v by ring,show (k:ℝ)*v+v=(k+1:ℝ)*v by ring] at a
    rw [tent_step,mul_add,ih,Nat.cast_add_one]
    linear_combination a + sin v * strip_eq k v

lemma fejer_loss {k : ℕ} {v a : ℝ} (hv : 0 < sin v) (ha : 0 ≤ a) :
    let s := sin v
    (k:ℝ)^2*s^2 - 1 + k*a*s*((2*k+1:ℝ)*s-1) ≤
      4*s^2 * (tent k v + k*a*strip k v) := by
  dsimp only
  have u := sin_le_one ((2*k+1:ℝ)*v)
  have e := mul_le_mul_of_nonneg_left u (show 0 ≤ (k:ℝ)*a*sin v by positivity)
  have r := sin_sq_le_one (k*v)
  linarith only [tent_eq k v,congrArg (fun x => (k:ℝ)*a*sin v*x) (strip_eq k v),r,e]
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Finset Real Sun.Saddle Sun.Fixed
noncomputable section

lemma thermal_sum {r k : ℕ} (hr : 1 ≤ r) (hk : r ≤ k) {d a : ℝ} (hd : 0 < d)
    (ha : a ≤ log (2/(r*d))) (θ : ℝ) :
    tent r θ + r*a*strip r θ ≤ -(r:ℝ)*(residual (exp (-d)) k (2*θ)).re := by
  have pr : 0 < (r:ℝ) := by exact_mod_cast hr
  let f (j : ℕ) := -(centered (exp (-d)^(j+1)) (((j:ℝ)+1)*(2*θ))).re
  have h (j : ℕ) : 0 ≤ f j := by
    have t := exp_pos (-d)
    have b := pow_lt_one₀ t.le (exp_lt_one_iff.mpr (neg_neg_of_pos hd)) (Nat.succ_ne_zero j)
    apply le_trans _ (log_chord (pow_nonneg t.le _) b _)
    have u := Real.log_le_log (sub_pos.mpr b)
      (show 1-exp (-d)^(j+1) ≤ 1+exp (-d)^(j+1) by linarith only [pow_nonneg t.le (j+1)])
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr (cos_le_one _))) (by norm_num)
  have b := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (range_mono hk)
    (fun j _ _ => h j)) pr.le
  rw [Fixed.residual,Complex.re_sum,neg_mul,←mul_neg,←sum_neg_distrib]
  apply le_trans _ b
  rw [tent,strip,mul_sum,←sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro j hj
  have w := mul_le_mul_of_nonneg_left (thermal_line hr hd ha (mem_range.mp hj) θ) pr.le
  apply le_trans _ w
  apply le_of_eq
  field_simp
  ring

theorem far_loss {r k : ℕ} (hr : 1 ≤ r) (hk : r ≤ k) {d a v E : ℝ} (hd : 0 < d)
    (ha : a ≤ log (2/(r*d))) (hp : 0 ≤ a) (hs : 0 < sin v)
    (he : 1 ≤ (r:ℝ)*sin v*E) :
    (r:ℝ)*(1-E^2+(2-E)*a) + a ≤ -4*(residual (exp (-d)) k (2*v)).re := by
  have pr : 0 < (r:ℝ) := by exact_mod_cast hr
  have t := thermal_sum hr hk hd ha v
  have e := (fejer_loss (k:=r) hs hp).trans (mul_le_mul_of_nonneg_left t (by positivity))
  apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ)*sin v^2 by positivity)
  have f := mul_le_mul_of_nonneg_left he (show 0 ≤ (r:ℝ)*a*sin v by positivity)
  linarith only [e,f,pow_le_pow_left₀ zero_le_one he 2]
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.Saddle Sun.Fixed Sun.Reflect Finset
noncomputable section

lemma trig_entry {k : ℕ} {v : ℝ} (hk : (48:ℝ)≤k)
    (hv : 7≤2*k*v) (hu : v≤π/2) :
    0<sin v ∧ 1≤k*sin v*0.29 := by
  have p : (0:ℝ)<k := by linarith only [hk]
  let x := 3.5/(k:ℝ)
  have g : 0<x := by unfold x; positivity
  have m : x ≤ v := (div_le_iff₀ p).mpr (by linarith only [hv])
  have t : x ≤ 0.08 := (div_le_iff₀ p).mpr (by linarith only [hk])
  have r : 0.99*x ≤ sin v := by
    apply le_trans _ (sin_le_sin_of_le_of_le_pi_div_two (by linarith only [Real.pi_pos,g]) hu m)
    linarith only [(sin_fifth g.le).1,mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ g.le t 2) g.le,g]
  have e := mul_le_mul_of_nonneg_right r p.le
  rw [mul_assoc,show x*k=3.5 by unfold x;field_simp] at e
  exact ⟨lt_of_lt_of_le (by positivity) r,by linarith only [e]⟩

lemma flat_short {d y : ℝ} {k : ℕ} (b : Box d k) (hs : k*d≤1)
    (hv : 7≤k*d*y) (hu : d*y≤π) : Flat d y k := by
  have p := b.d0
  have g : (0:ℝ)<k := by linarith only [b.kmin]
  obtain ⟨a,e⟩ := trig_entry b.kmin (v:=d*y/2) (by linarith only [hv]) (by linarith only [hu])
  have w : 0≤log (2/(k*d)) := log_nonneg ((one_le_div (by positivity)).mpr (by linarith only [hs]))
  have v := far_loss (r:=k) (by exact_mod_cast (show (1:ℝ)≤k by linarith only [b.kmin]))
    le_rfl p le_rfl w a e
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)] at v
  have r : 0.69≤log 2 := log_lo (by norm_num) (by norm_num) (by norm_num)
  have m : log (k*d)≤0 := log_nonpos (by positivity) hs
  have t : log (2/(k*d))=log 2-log (k*d) := log_div (by norm_num) (by positivity)
  have h : 24+1.2+4.5*log (1/(48*d)) ≤ attenuation d y k := by
    have f := log_le_sub_one_of_pos (show 0<(k:ℝ)/48 by positivity)
    rw [show 1/(48*d)=(k/48:ℝ)/(k*d) by field_simp,log_div (by positivity) (by positivity)]
    rw [t] at v
    unfold attenuation
    linarith only [v,r,f,b.kmin,m,mul_le_mul_of_nonneg_left r g.le,
      mul_le_mul_of_nonpos_right b.kmin m]
  have j := decay_bound (by positivity : 0<1/(48*d)) (z:=0.0006^2/48^9) (by norm_num)
    (by norm_num) h (by norm_num)
  rw [div_pow,one_pow,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)] at j
  have o : exp (-attenuation d y k)^2 ≤ 0.0006^2*d^9 := by linarith only [j]
  have n : scaleSum d k 1*d ≤ 1 :=
    (mul_le_mul_of_nonneg_right b.card p.le).trans hs
  have q := pow_le_pow_left₀ (mul_nonneg b.pos.le p.le) n 3
  apply (mul_le_mul_of_nonneg_right o (show 0≤ scaleSum d k 1^3 by have := b.pos;positivity)).trans
  linarith only [mul_le_mul_of_nonneg_left q (show 0≤d^6 by positivity)]
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.Saddle Sun.Fixed Sun.Reflect Finset
noncomputable section

def axis (d : ℝ) (k : ℕ) := √(scaleSum d k 1)

def width (d : ℝ) (k : ℕ) := d / axis d k

def strength (d : ℝ) (k : ℕ) := skew d k / axis d k
variable {d y : ℝ} {k m : ℕ}
namespace Box

lemma axis_pos (b : Box d k) : 0<axis d k := sqrt_pos.mpr b.pos

lemma axis_sq (b : Box d k) : (axis d k)^2 = scaleSum d k 1 := sq_sqrt b.pos.le

lemma width_pos (b : Box d k) : 0<width d k := div_pos b.d0 b.axis_pos

lemma strength_pos (b : Box d k) : 0<strength d k :=
  div_pos (lt_of_lt_of_le (by norm_num) b.skew_bound.1) b.axis_pos

theorem strength_sq (b : Box d k) : (strength d k)^2 ≤ 0.004 := by
  have p := b.pos
  have h := (safe b).2.1
  rw [strength,div_pow,b.axis_sq,skew,div_pow]
  field_simp
  linarith only [h]

lemma width_small (b : Box d k) : width d k ≤ 0.0061 := by
  have a : 6.6 ≤ axis d k := by
    apply le_of_sq_le_sq _ b.axis_pos.le
    rw [b.axis_sq]
    linarith only [(safe b).1]
  rw [width,div_le_iff₀ b.axis_pos]
  linarith only [a,b.top]

lemma scale_axis (b : Box d k) (y : ℝ) :
    width d k * (axis d k * y) = d*y ∧
    strength d k * (axis d k * y) = skew d k*y ∧
    (axis d k * y)^2 = site d y k := by
  have t := b.axis_pos
  rw [width,strength,mul_pow,b.axis_sq,site]
  constructor
  · field_simp
  constructor
  · field_simp
  rfl

lemma skew_ax (b : Box d k) :
    scaleSum d k 2 = skew d k * (6 * scaleSum d k 1) := by
  unfold skew
  exact (div_mul_cancel₀ _ (mul_pos (by norm_num) b.pos).ne').symm
end Box

lemma profile_log (b : Box d k) (y : ℝ) :
    let x := axis d k*y
    x^2/2-0.008*x^4 ≤ attenuation d y k ∧ attenuation d y k ≤ x^2/2 := by
  intro x
  have v : x^2=scaleSum d k 1*y^2 := (b.scale_axis y).2.2
  have w : x^4=(scaleSum d k 1)^2*y^4 := by rw [show x^4=(x^2)^2 by ring,v];ring
  have h := log_central b.d0 k y
  rw [attenuation,v,w]
  refine ⟨le_trans ?_ h.1,h.2⟩
  linarith only [mul_le_mul_of_nonneg_right (safe b).2.2.1 (show 0≤y^4 by positivity)]

lemma profile_phase (b : Box d k) (a : Tuned d k m) (hy : 0≤y) :
    let x := axis d k*y
    let t := strength d k*x
    t*(4.7-x^2) ≤ phase (exp (-d)) m k (d*y) ∧
    phase (exp (-d)) m k (d*y) ≤ t*(4.7-x^2+0.03*x^4) := by
  intro x t
  have v : x^2=scaleSum d k 1*y^2 := (b.scale_axis y).2.2
  have w : x^4=(scaleSum d k 1)^2*y^4 := by rw [show x^4=(x^2)^2 by ring,v];ring
  have u : t=skew d k*y := (b.scale_axis y).2.1
  have h := arg_central b.d0 k hy
  unfold Tuned tune at a
  rw [u,v,w,phase]
  have j := mul_le_mul_of_nonneg_right (safe b).2.2.2 (show 0≤y^5 by positivity)
  rw [b.skew_ax] at h j
  constructor
  · linarith only [h.2,congrArg (· * y) a]
  linarith only [h.1,congrArg (· * y) a,j]
end
end Sun.ColumnArc

/-! ## Signed integrands for the four moments -/

namespace Sun.ColumnArc
open Sun.Disk Sun.Saddle Sun.Fixed Sun.Blend MeasureTheory OMA.S_mo_479342 Real
noncomputable section

def moment2 (q : ℝ) (m k : ℕ) :=
  ∫ x, (2-2*cos (ang x)) * realPart q m k (ang x) ∂cutMeasure

lemma step (q : ℝ) (m k : ℕ) (a : ℝ) :
    (2-2*cos a) * realPart q (m+1) k a =
      2*realPart q (m+1) k a - realPart q m k a - realPart q (m+2) k a := by
  have p : phase q m k a = phase q (m+1) k a + a := by
    unfold phase;push_cast;ring
  have r : phase q (m+2) k a = phase q (m+1) k a - a := by
    unfold phase;push_cast;ring
  rw [realPart,realPart,realPart,p,r,Real.cos_add,Real.cos_sub]
  ring

lemma difference {q : ℝ} (hq : 0 < q) (hu : q < 1) (m k : ℕ) :
    moment2 q (m+1) k =
    2*moment0 q (m+1) k - moment0 q m k - moment0 q (m+2) k := by
  simp only [moment2,step,moment0]
  have h₀ := (integrable hq hu m k).1
  have h₁ := (integrable hq hu (m+1) k).1.const_mul 2
  have h₂ := (integrable hq hu (m+2) k).1
  rw [integral_sub (f:=fun x => 2*realPart q (m+1) k (ang x) - realPart q m k (ang x)) (h₁.sub h₀) h₂,integral_sub h₁ h₀,integral_const_mul]

lemma pos {q : ℝ} (hq : 0 < q) (hu : q < 1) {m k : ℕ} (hk : 1 ≤ k) (h : k ≤ m) :
    0 < moment0 q m k := by
  have hp : 0 < (pnk m k:ℝ) := by
    simpa only [S0,Nat.add_sub_cancel] using Spos hk (show k < m+1 by omega)
  apply pos_of_mul_pos_right _ (mass_pos hq k).le
  rw [extract hq hu]
  positivity

def shift (q : ℝ) (m k : ℕ) := 1 - moment0 q (m-1) k / moment0 q m k

lemma shift_slope {q : ℝ} (hq : 0 < q) (hu : q < 1) {m k : ℕ} (hk : 1 ≤ k) (h : k < m) :
    slope m k * (1-shift q m k) = 1/q := by
  have p := (Spos hk h).ne'
  have a := extract hq hu (m-1) k
  have b := extract hq hu m k
  have e := congrArg (q * ·) a
  rw [←mul_assoc q (q^_),←pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ m)] at e
  have c := (pos hq hu hk h.le).ne'
  unfold shift Blend.slope
  rw [sub_sub_cancel]
  field_simp
  apply mul_left_cancel₀ (mass_pos hq k).ne'
  unfold F0 S0
  linear_combination (pnk m k:ℝ)*e - (pnk (m-1) k:ℝ)*b
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Sun.Disk Sun.Saddle Sun.Fixed Sun.Blend MeasureTheory OMA.S_mo_479342 Real
noncomputable section

theorem bend {q : ℝ} (hq : 0 < q) (hu : q < 1) {m k : ℕ} (hk : 1 ≤ k) (h : k < m) :
    curvature m k = Blend.slope m k^2 *
    (shift q m k ^ 2 + (1-shift q m k) * (moment2 q m k / moment0 q m k)) := by
  have pp := (Spos hk h).ne'
  have p := (pos hq hu hk h.le).ne'
  have w : moment2 q m k = 2*moment0 q m k - moment0 q (m-1) k - moment0 q (m+1) k := by
    simpa only [show m-1+2=m+1 by omega,show m-1+1=m by omega] using difference hq hu (m-1) k
  have d : Blend.slope m k * (moment0 q (m-1) k / moment0 q m k) = 1/q := by
    simpa only [shift,sub_sub_cancel] using shift_slope hq hu hk h
  have c : F0 m k * moment0 q (m+1) k = q * T0 m k * moment0 q m k := by
    apply mul_left_cancel₀ (mass_pos hq k).ne'
    rw [mul_left_comm (mass q k),extract hq hu,mul_left_comm (mass q k),extract hq hu]
    unfold F0 T0;ring
  have rel : Blend.slope m k * (1/q) * (moment0 q (m+1) k / moment0 q m k) =
      T0 m k / S0 m k := by
    unfold Blend.slope
    field_simp
    linear_combination c
  rw [←d] at rel
  unfold curvature
  rw [←rel,w,shift]
  field_simp
  ring

lemma lower_count {q : ℝ} (hq : 0 < q) (hu : q < 1) {m k r : ℕ}
    (hk : 1 ≤ k) (h : k ≤ m) (hr : r ≤ m) :
    (pnk (m-r) k:ℝ) = F0 m k * q^r * (moment0 q (m-r) k / moment0 q m k) := by
  have p := (pos hq hu hk h).ne'
  field_simp
  apply mul_left_cancel₀ (mass_pos hq k).ne'
  rw [mul_left_comm (mass q k),extract hq hu,mul_left_comm (mass q k),extract hq hu,
    show q^m=q^r*q^(m-r) by rw [←pow_add,Nat.add_sub_of_le hr]]
  unfold F0
  ring

lemma price_form {q : ℝ} (hq : 0 < q) (hu : q < 1) {m k : ℕ} (hk : 1 ≤ k) (h : k < m) :
    price m k = Blend.slope m k * q^k * (moment0 q (m-k) k / moment0 q m k) := by
  have c : C0 m k = (pnk (m-k) k:ℝ) := by
    simp [C0,coreCount]
  rw [price,c,lower_count hq hu hk h.le h.le,Blend.slope]
  ring

theorem drift_form {q : ℝ} (hq : 0 < q) (hu : q < 1) {m k : ℕ} (hk : 1 ≤ k) (h : k < m) :
    drift m k = Blend.slope m k^2 * q^k *
      ((1-shift q m k) * (moment0 q (m+1-k) k / moment0 q m k) -
      moment0 q (m-k) k / moment0 q m k) := by
  have c : C0 (m+1) k = (pnk (m-(k-1)) k:ℝ) := by
    simp [C0,coreCount,show m+1-k=m-(k-1) by omega]
  have e := shift_slope hq hu hk h
  have v : Blend.slope m k*(1-shift q m k)*q^k=q^(k-1) := by
    rw [e,show q^k=q*q^(k-1) by rw [←pow_succ',Nat.sub_add_cancel hk]]
    field_simp
  rw [drift,c,lower_count hq hu hk h.le (by omega : k-1 ≤ m),←v,price_form hq hu hk h,
    show m-(k-1)=m+1-k by omega]
  change F0 m k * _ * _ / S0 m k - _ = _
  unfold Blend.slope
  ring
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Sun.Disk Sun.Saddle Sun.Fixed Sun.Blend MeasureTheory OMA.S_mo_479342 Real
noncomputable section

def gap (q : ℝ) (m k j : ℕ) := 1 - moment0 q (m-j) k / moment0 q m k

def first (q : ℝ) (m k j : ℕ) := gap q m k (j+1) - gap q m k j - shift q m k

lemma first_step (q : ℝ) (hu : q < 1) (hq : 0 < q) (m k j : ℕ) (h : j+2 ≤ m) :
    first q m k (j+1) = first q m k j + moment2 q (m-(j+1)) k / moment0 q m k := by
  have e := difference hq hu (m-(j+2)) k
  rw [show m-(j+2)+1=m-(j+1) by omega,show m-(j+2)+2=m-j by omega] at e
  rw [first,first,gap,gap,gap,e]
  ring

lemma first_bounds {q U : ℝ} {m k : ℕ} (hq : 0 < q) (hu : q < 1)
    (hk : 1 ≤ k) (h : k < m)
    (a : ∀ j : ℕ, j < k → |moment2 q (m-j) k| ≤ U * moment0 q m k)
    (r : ℕ) (hr : r < k) :
    |first q m k r| ≤ r*U := by
  induction r with
  | zero =>
    have p := (pos hq hu hk h.le).ne'
    simp [first,gap,shift,p]
  | succ r ih =>
    rw [first_step q hu hq m k r (by omega), Nat.cast_add_one,add_mul,one_mul]
    have e := pos hq hu hk h.le
    apply (abs_add_le _ _).trans
    refine add_le_add (ih (by omega)) ?_
    rw [abs_div,abs_of_pos e,div_le_iff₀ e]
    exact a _ hr

lemma gap_bounds {q U : ℝ} {m k : ℕ} (hq : 0 < q) (hu : q < 1)
    (hk : 1 ≤ k) (h : k < m)
    (a : ∀ j : ℕ, j < k → |moment2 q (m-j) k| ≤ U * moment0 q m k)
    (r : ℕ) (hr : r ≤ k) :
    |gap q m k r - r*shift q m k| ≤ r*(r-1:ℝ)/2*U := by
  induction r with
  | zero =>
    have p := (pos hq hu hk h.le).ne'
    simp [gap,p]
  | succ r ih =>
    have b := first_bounds hq hu hk h a r hr
    have g := ih (by omega)
    rw [Nat.cast_add_one,show gap q m k (r+1) - ((r:ℝ)+1)*shift q m k =
      (gap q m k r - r*shift q m k) + first q m k r by unfold first; ring]
    exact (abs_add_le _ _).trans ((add_le_add g b).trans_eq (by ring))

lemma cap_shift {q U : ℝ} {m k : ℕ} (hq : 0 < q) (hu : q < 1)
    (hk : 1 ≤ k) (h : k < m)
    (a : ∀ j : ℕ, j < k → |moment2 q (m-j) k| ≤ U * moment0 q m k) :
    |first q m k (k-1) + shift q m k * gap q m k (k-1) -
        ((k:ℝ)-1)*shift q m k^2| ≤
      ((k:ℝ)-1)*U*(1+((k:ℝ)-2)*|shift q m k|/2) := by
  let t := shift q m k
  have b := first_bounds hq hu hk h a (k-1) (by omega)
  have c := gap_bounds hq hu hk h a (k-1) (by omega)
  rw [Nat.cast_sub hk,Nat.cast_one] at b c
  have d := mul_le_mul_of_nonneg_left c (abs_nonneg t)
  rw [←abs_mul] at d
  rw [show first q m k (k-1) + shift q m k * gap q m k (k-1) -
      ((k:ℝ)-1)*shift q m k^2 = first q m k (k-1) +
      t*(gap q m k (k-1) - ((k:ℝ)-1)*shift q m k) by dsimp [t];ring]
  exact (abs_add_le _ _).trans ((add_le_add b d).trans_eq (by dsimp [t]; ring))
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Sun.Disk Sun.Saddle Sun.Fixed Sun.Blend MeasureTheory OMA.S_mo_479342 Real
noncomputable section

def total2 (q : ℝ) (k : ℕ) :=
  ∫ x, (ang x)^2 * radius q k (ang x) ∂cutMeasure

lemma radial_cont {q : ℝ} (hq : 0 < q) (hu : q < 1) (k : ℕ) :
    Continuous (fun x => radius q k (ang x)) := by
  have h := blockC (q:=(q:ℂ)) (by simpa [abs_of_pos hq]) 0 k
  let F (x : ℝ) := ‖block q 0 k (x:Phase)‖ / mass q k
  have c : Continuous F :=
    (h.comp (AddCircle.continuous_mk' _)).norm.div_const _
  have f : (fun x => radius q k (ang x)) = F := by
    funext x
    have e : atAngle (ang x)=(x:Phase) := by
      unfold atAngle ang
      rw [mul_div_cancel_left₀ _ (show 2*Real.pi≠0 by positivity)]
    have v := block_phase hq hu 0 k (ang x)
    rw [e] at v
    dsimp [F]
    rw [v,norm_mul,norm_mul,cis_norm,mul_one,Complex.norm_exp,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos (mass_pos hq k),mul_div_cancel_left₀ _ (mass_pos hq k).ne']
    rfl
  rwa [f]

lemma moment2_abs {q : ℝ} (hq : 0 < q) (hu : q < 1) (m k : ℕ) :
    |moment2 q m k| ≤ total2 q k := by
  have h := radial_cont hq hu k
  have u : Continuous (fun x => (ang x)^2 * radius q k (ang x)) :=
    ((show Continuous ang by unfold ang;fun_prop).pow 2).mul h
  have v := (u.integrableOn_Icc (μ:=volume)).mono_set (Set.Ioc_subset_Icc_self (a:=-(1:ℝ)/2) (b:=1/2))
  have e (θ : ℝ) : |(2-2*cos θ)*realPart q m k θ| ≤ θ^2 * radius q k θ := by
    have a : 0≤2-2*cos θ := by linarith only [cos_le_one θ]
    have d : 2-2*cos θ ≤ θ^2 := by linarith only [one_sub_sq_div_two_le_cos (x:=θ)]
    have b : 0<radius q k θ := exp_pos _
    rw [abs_mul,abs_of_nonneg a,realPart,abs_mul,abs_of_pos b]
    exact mul_le_mul d (mul_le_of_le_one_right b.le (abs_cos_le_one _)) (by positivity) (sq_nonneg _)
  rw [moment2, ←Real.norm_eq_abs,total2]
  exact norm_integral_le_of_norm_le v (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]
    exact e _)

def relative (q : ℝ) (m k : ℕ) := total2 q k / moment0 q m k

theorem cap_control {q : ℝ} {m k : ℕ} (hq : 0 < q) (hu : q < 1)
    (hk : 1 ≤ k) (h : k < m) :
    let x := Blend.slope m k
    let t := shift q m k
    let U := relative q m k
    |drift m k - x^2*q^k*((k:ℝ)-1)*t^2| ≤
      x^2*q^k*((k:ℝ)-1)*U*(1+((k:ℝ)-2)*|t|/2) ∧
    |price m k - x*q^k*(1-k*t)| ≤ x*q^k*k*((k:ℝ)-1)/2*U := by
  have e := pos hq hu hk h.le
  have a (j : ℕ) (_ : j < k) :
      |moment2 q (m-j) k| ≤ relative q m k * moment0 q m k := by
    rw [relative,div_mul_cancel₀ _ e.ne']
    exact moment2_abs hq hu _ _
  have s : 0 ≤ Blend.slope m k := div_nonneg (Nat.cast_nonneg _) (Spos hk h).le
  dsimp only
  constructor
  · have b := mul_le_mul_of_nonneg_left (cap_shift hq hu hk h a)
      (show 0≤Blend.slope m k^2*q^k by positivity)
    rw [←abs_of_nonneg (show 0≤Blend.slope m k^2*q^k by positivity),←abs_mul] at b
    rw [drift_form hq hu hk h]
    unfold first gap at b
    rw [Nat.sub_add_cancel hk,show m-(k-1)=m+1-k by omega] at b
    rw [abs_of_nonneg (show 0≤Blend.slope m k^2*q^k by positivity)] at b
    exact (le_of_eq (by congr 1; ring)).trans (b.trans_eq (by ring))
  · have b := mul_le_mul_of_nonneg_left (gap_bounds hq hu hk h a k le_rfl)
      (show 0≤Blend.slope m k*q^k by positivity)
    rw [←abs_of_nonneg (show 0≤Blend.slope m k*q^k by positivity),←abs_mul] at b
    rw [price_form hq hu hk h,←abs_neg]
    unfold gap at b
    rw [abs_of_nonneg (show 0≤Blend.slope m k*q^k by positivity)] at b
    exact (le_of_eq (by congr 1; ring)).trans (b.trans_eq (by ring))
end
end Sun.ColumnArc

/-! ## Symmetry and numerical integration with certified enclosures -/

namespace Sun.ColumnArc
open Real Sun.Saddle Sun.Fixed
noncomputable section

lemma atom_sym {q : ℝ} (hq : 0<q) (hu : q<1) (θ : ℝ) :
    (centered q (-θ)).re = (centered q θ).re ∧
    (centered q (-θ)).im = -(centered q θ).im := by
  have a := single_series hq.le hu θ
  have b := single_series hq.le hu (-θ)
  constructor
  · apply (Complex.hasSum_re b).unique
    apply (Complex.hasSum_re a).congr_fun
    intro j
    simp [re_error]
  apply (Complex.hasSum_im b).unique
  apply (Complex.hasSum_im a).neg.congr_fun
  intro j
  simp [im_error]
  ring

lemma symmetries {q : ℝ} (hq : 0<q) (hu : q<1) (m k : ℕ) (θ : ℝ) :
    radius q k (-θ) = radius q k θ ∧ phase q m k (-θ) = -phase q m k θ := by
  have e (j : ℕ) := atom_sym (pow_pos hq (j+1))
    (pow_lt_one₀ hq.le hu (Nat.succ_ne_zero j)) (((j:ℝ)+1)*θ)
  simp only [radius,phase,Fixed.residual,Complex.re_sum,Complex.im_sum,mul_neg,
    fun j => (e j).1, fun j => (e j).2,Finset.sum_neg_distrib]
  constructor
  · trivial
  ring

lemma real_even {q : ℝ} (hq : 0<q) (hu : q<1) (m k : ℕ) (θ : ℝ) :
    realPart q m k (-θ) = realPart q m k θ ∧
    imagPart q m k (-θ) = -imagPart q m k θ := by
  obtain ⟨a,b⟩ := symmetries hq hu m k θ
  simp [realPart,imagPart,a,b]

lemma atom_nonpos {q : ℝ} (hq : 0<q) (hu : q<1) {θ : ℝ} (h : 0≤θ) :
    (centered q θ).im ≤ 0 := by
  apply hasSum_le _ (Complex.hasSum_im (single_series hq.le hu θ))
    (show HasSum (fun _ : ℕ => (0:ℝ)) 0 from hasSum_zero)
  intro j
  rw [im_error]
  apply mul_nonpos_of_nonneg_of_nonpos (by unfold rate;positivity)
  exact sub_nonpos.mpr ((le_abs_self _).trans (Real.abs_sin_le_abs.trans_eq
    (abs_of_nonneg (by positivity))))

lemma phase_upper {d y : ℝ} {m k : ℕ} (b : Box d k) (a : Tuned d k m) (hy : 0≤y) :
    phase (exp (-d)) m k (d*y) ≤ 4.7*skew d k*y := by
  have h := b.d0
  have v : (Fixed.residual (exp (-d)) k (d*y)).im ≤ 0 := by
    rw [Fixed.residual,Complex.im_sum]
    exact Finset.sum_nonpos fun j _ => atom_nonpos (pow_pos (exp_pos _) _)
      (pow_lt_one₀ (exp_pos _).le (exp_lt_one_iff.mpr (neg_neg_of_pos h))
        (Nat.succ_ne_zero _)) (by positivity)
  rw [phase]
  unfold Tuned tune at a
  linarith only [congrArg (· * y) a,v]
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real
noncomputable section

structure Profile (w t x M f : ℝ) : Prop where
  wp : 0 < w
  wu : w ≤ 0.0061
  tp : 0 < t
  ts : t^2 ≤ 0.004
  xp : 0 ≤ x
  ml : exp (-(x^2/2)) ≤ M
  mu : M ≤ exp (-(x^2/2)+0.008*x^4)
  fl : t*x*(4.7-x^2) ≤ f
  fu : f ≤ t*x*(4.7-x^2+0.03*x^4)
  ft : f ≤ 4.7*t*x
  tail : 4≤x → M*x^8 ≤ 200 ∨ (M ≤ 0.0006*w^3 ∧ 2≤t*x)
variable {d y : ℝ} {k m : ℕ}

lemma short_or_flat (b : Box d k) (hy : 0≤y) (hp : 16≤ site d y k) (hπ : d*y≤π) :
    exp (-attenuation d y k) * site d y k^4 ≤ 200 ∨
    (Flat d y k ∧ 7≤y) := by
  rcases le_total (k*d) 1 with h|h
  · rcases le_total (k*d*y) 7 with a|a
    · exact Or.inl (guard_radius hp (middle b hp hy (Or.inl ⟨h,a⟩)))
    exact Or.inr ⟨flat_short b h a hπ,a.trans (mul_le_of_le_one_left hy h)⟩
  rcases le_total y 10 with a|a
  · exact Or.inl (guard_radius hp (middle b hp hy (Or.inr ⟨h,a⟩)))
  exact Or.inr ⟨flat_long b h a hπ,by linarith only [a]⟩

lemma flat_upper (b : Box d k) (f : Flat d y k) :
    exp (-attenuation d y k) ≤ 0.0006*width d k^3 := by
  have a := b.axis_pos
  rw [width,div_pow,←mul_div_assoc,le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by have := b.d0; positivity)
  rw [mul_pow,mul_pow (0.0006:ℝ),pow_right_comm (axis _ _),b.axis_sq,←pow_mul]
  exact f

lemma profile_at (b : Box d k) (a : Tuned d k m) (hy : 0≤y) (hπ : d*y≤π) :
    Profile (width d k) (strength d k) (axis d k*y)
      (radius (exp (-d)) k (d*y)) (phase (exp (-d)) m k (d*y)) := by
  have ax := b.axis_pos
  obtain ⟨v,s,z⟩ := b.scale_axis y
  obtain ⟨r,i⟩ := profile_log b y
  obtain ⟨p,q⟩ := profile_phase b a hy
  have e : radius (exp (-d)) k (d*y) = exp (-attenuation d y k) := by
    simp only [radius,attenuation,neg_neg]
  rw [e]
  refine ⟨b.width_pos,b.width_small,b.strength_pos,b.strength_sq,by positivity,
    exp_le_exp.mpr (neg_le_neg i),exp_le_exp.mpr (by linarith only [r]),p,q,?_,?_⟩
  · have h := phase_upper b a hy
    rw [mul_assoc 4.7,s]
    linarith only [h]
  intro h
  have j : 16 ≤ site d y k := by
    rw [←z]
    linarith only [pow_le_pow_left₀ (by norm_num) h 2]
  rcases short_or_flat b hy j hπ with f|⟨f,l⟩
  · left
    rw [show (axis d k*y)^8=((axis d k*y)^2)^4 by ring,z]
    exact f
  right
  rw [s]
  have g : 0 ≤ skew d k := by linarith only [b.skew_bound.1]
  exact ⟨flat_upper b f, by linarith only [mul_le_mul b.skew_bound.1 l (by norm_num) g]⟩

theorem profile {x : ℝ} (b : Box d k) (a : Tuned d k m) (hx : 0≤x)
    (hπ : width d k*x≤π) :
    Profile (width d k) (strength d k) x
      (radius (exp (-d)) k (width d k*x)) (phase (exp (-d)) m k (width d k*x)) := by
  have p := b.axis_pos
  have e : d*(x/axis d k)=width d k*x := by rw [width]; ring
  have g := profile_at b a (div_nonneg hx p.le) (by rwa [e])
  rwa [mul_div_cancel₀ _ p.ne',e] at g
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.ArcDigits
noncomputable section

def pt (i : ℕ) : ℝ := i / 256

def sq (i : ℕ) := (pt i)^2

def flo (i : ℕ) := 4.7 - sq (i+1)

def fhi (i : ℕ) := 4.7 - sq i + 0.03*sq (i+1)^2

def clog (i : ℕ) := min 2 (0.002 * sq (i+1) * max (flo i ^ 2) (fhi i ^ 2))

def slo (i : ℕ) := flo i - 0.004*sq (i+1)*(max 0 (fhi i))^3/6 - 0.0013

def shi (i : ℕ) := fhi i + 0.004*sq (i+1)*(max 0 (-flo i))^3/6 + 0.0013

lemma sq_le {i : ℕ} (h : i ≤ 1024) : sq i ≤ 16 := by
  have g : (i:ℝ) ≤ 1024 := by exact_mod_cast h
  unfold sq pt
  exact (pow_le_pow_left₀ (by positivity) (show (i:ℝ)/256 ≤ 4 by linarith only [g]) 2).trans (by norm_num)

lemma sq0 (i : ℕ) : 0 ≤ sq i := sq_nonneg (pt i)

lemma sq_cell {i : ℕ} {x : ℝ} (h : x ∈ Set.Icc (pt i) (pt (i+1))) :
    sq i ≤ x^2 ∧ x^2 ≤ sq (i+1) := by
  have h0 : 0 ≤ pt i := by unfold pt; positivity
  exact ⟨pow_le_pow_left₀ h0 h.1 _,pow_le_pow_left₀ (h0.trans h.1) h.2 _⟩

lemma cast_head (i : ℕ) : (headX i : ℝ) = D * sq i := by
  norm_num [headX, D, S, sq, pt]
  ring

lemma cast_left (i : ℕ) : (leftX i : ℝ) = D * flo i := by
  unfold leftX flo
  rw [Int.cast_sub,cast_head]
  norm_num [D,S]
  ring

lemma cast_right (i : ℕ) : (rightX i : ℝ) = D * fhi i := by
  unfold rightX fhi
  rw [Int.cast_add,Int.cast_sub,cast_head]
  norm_num [D,S,sq,pt]
  ring

lemma dpos : (0:ℝ)<D := by norm_num [D,S]

lemma rpos : (0:ℝ)<R := by norm_num [R]

lemma lpos : (0:ℝ)<L := by norm_num [L,D,S]

lemma tpos : (0:ℝ)<T := by norm_num [T,D,S]

lemma cast_L : (L:ℝ) = 300000*D^3 := by simp [L]

lemma cast_T : (T:ℝ) = 30000*D^4 := by simp [T]
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.ArcDigits
noncomputable section

lemma cast_price (i : ℕ) : (price i : ℝ) = L * clog i := by
  unfold price clog
  simp only [Int.cast_min, Int.cast_mul, Int.cast_max, Int.cast_pow,
    Int.cast_ofNat,cast_head,cast_left,cast_right,mul_pow]
  rw [←mul_max_of_nonneg _ _ (sq_nonneg _),mul_min_of_nonneg _ _ lpos.le,cast_L]
  congr 1 <;> ring

lemma cast_sMin (i : ℕ) : (sMin i : ℝ) = T * slo i := by
  unfold sMin slo
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
    Int.cast_max,Int.cast_zero,cast_head,cast_left,cast_right,cast_T]
  rw [show max (0:ℝ) ((D:ℝ)*fhi i)=D*max (0:ℝ) (fhi i) by
    rw [mul_max_of_nonneg _ _ dpos.le,mul_zero]]
  ring

lemma cast_sMax (i : ℕ) : (sMax i : ℝ) = T * shi i := by
  unfold sMax shi
  simp only [Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_neg,
    Int.cast_max,Int.cast_zero,cast_head,cast_left,cast_right,cast_T]
  rw [show max (0:ℝ) (-((D:ℝ)*flo i))=D*max (0:ℝ) (-flo i) by
    rw [mul_max_of_nonneg _ _ dpos.le,mul_zero,mul_neg]]
  ring
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.ArcDigits Sun.Reflect
noncomputable section

lemma floor_left (n b : ℤ) (h : 0<(b:ℝ)) :
    (((n/b:ℤ):ℝ)) ≤ n/(b:ℝ) := by
  rw [le_div_iff₀ h]
  have hp : 0<b := by exact_mod_cast h
  exact_mod_cast Int.ediv_mul_le n hp.ne'

lemma floor_right (n b : ℤ) (h : 0<(b:ℝ)) :
    (n:ℝ)/(b:ℝ) ≤ (((n/b+1:ℤ):ℝ)) := by
  rw [div_le_iff₀ h]
  have hp : 0<b := by exact_mod_cast h
  exact_mod_cast (Int.lt_ediv_add_one_mul_self n hp).le

lemma fast_lo {b : ℝ} (hp : 0≤b) (h : b≤16) :
    ((64-b)/(64+b))^16 ≤ exp (-(b/2)) := by
  have z := exp_hi16 (show 0≤b/2 by positivity) (by linarith only [h])
  have g : 0<1-b/2/32 := by linarith only [h]
  rw [exp_neg]
  apply le_trans _ (inv_anti₀ (exp_pos _) z)
  rw [←inv_pow,inv_div]
  have e : (64-b)/(64+b)=(1-b/2/32)/(1+b/2/32) := by field_simp;ring
  rw [e]

lemma fast_hi {a : ℝ} (hp : 0≤a) (h : a≤16) :
    exp (-(a/2)+0.008*a^2) ≤
    1/(1+(a/2-0.008*a^2)/16+((a/2-0.008*a^2)/16)^2/2+
      ((a/2-0.008*a^2)/16)^3/6)^16 := by
  have z := exp_lo16 (show 0≤a/2-0.008*a^2 by
    nlinarith only [hp,mul_le_mul_of_nonneg_left h hp])
  rw [show -(a/2)+0.008*a^2=-(a/2-0.008*a^2) by ring,exp_neg,one_div]
  apply inv_anti₀ _ z
  have : 0≤(a/2-0.008*a^2)/16 := by
    nlinarith only [hp,mul_le_mul_of_nonneg_left h hp]
  positivity

lemma int_lo {i : ℕ} (hi : i+1≤1024) :
    (radialLo i : ℝ) ≤ R * exp (-(sq (i+1)/2)) := by
  unfold radialLo
  dsimp only
  apply le_trans (floor_left _ _ (by push_cast;norm_num [S]; positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_left (fast_lo (sq0 _) (sq_le hi)) rpos.le)
  push_cast
  rw [mul_div_assoc,←div_pow]
  apply le_of_eq
  congr 2
  norm_num [sq,pt,S]
  field_simp
  ring
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.ArcDigits
noncomputable section

lemma poly_denom (x h : ℤ) (p : (0:ℝ)<h) (u : 0≤(x:ℝ)) :
    0<(poly x h:ℝ) := by
  unfold poly
  push_cast
  positivity

lemma poly_eval (x h : ℤ) (p : (0:ℝ)<h) (u : 0≤(x:ℝ)) :
    (1+(x:ℝ)/h+((x:ℝ)/h)^2/2+((x:ℝ)/h)^3/6)⁻¹ = 6*(h:ℝ)^3/poly x h := by
  rw [←one_div]
  apply (div_eq_div_iff _ (poly_denom x h p u).ne').mpr
  · unfold poly
    push_cast
    field_simp
    ring
  positivity

lemma int_hi {i : ℕ} (hi : i≤1024) :
    R * exp (-(sq i/2)+0.008*(sq i)^2) ≤ (radialHi i : ℝ) := by
  let x := 125*S*(i:ℤ)^2-2*((i:ℤ)^2)^2
  let h := 4000*S^2
  have p : 0<(h:ℝ) := by norm_num [h,S]
  have e : (sq i/2-0.008*sq i^2)/16=(x:ℝ)/h := by
    norm_num [sq,pt,h,S,x]
    ring
  have u : 0≤(x:ℝ) := by
    have w := sq0 i
    have g : 0≤(sq i/2-0.008*sq i^2)/16 := by
      nlinarith only [w,mul_le_mul_of_nonneg_left (sq_le hi) w]
    rw [e] at g
    simpa using (le_div_iff₀ p).mp g
  apply le_trans (mul_le_mul_of_nonneg_left (fast_hi (sq0 i) (sq_le hi)) rpos.le)
  change _ ≤ ((R*(6*h^3)^16/(poly x h)^16+1:ℤ):ℝ)
  apply le_trans _ (floor_right _ _ (by rw [Int.cast_pow]; exact pow_pos (poly_denom x h p u) _))
  rw [e,one_div,←inv_pow,poly_eval x h p u,div_pow,←mul_div_assoc]
  push_cast
  exact le_rfl

lemma cell_radial {w t x M f : ℝ} {i : ℕ} (P : Profile w t x M f)
    (hi : i+1≤1024) (h : x ∈ Set.Icc (pt i) (pt (i+1))) :
    (radialLo i:ℝ) ≤ R*M ∧ R*M ≤ (radialHi i:ℝ) := by
  obtain ⟨a,b⟩ := sq_cell h
  constructor
  · apply (int_lo hi).trans
    apply mul_le_mul_of_nonneg_left _ rpos.le
    apply le_trans _ P.ml
    exact exp_le_exp.mpr (by linarith only [b])
  apply le_trans _ (int_hi (i:=i) (by omega))
  apply mul_le_mul_of_nonneg_left _ rpos.le
  apply le_trans P.mu
  apply exp_le_exp.mpr
  have y := sq_le hi
  have c := sub_nonneg.mpr a
  nlinarith only [c,mul_le_mul_of_nonneg_right (a.trans (b.trans y)) c,
    mul_le_mul_of_nonneg_right (b.trans y) c]
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.ArcDigits
noncomputable section
variable {w t x M f : ℝ} {i : ℕ}

def edge (w x : ℝ) := (2-2*cos (w*x))/w^2

lemma edge_bounds (hw : 0<w) (x : ℝ) :
    0 ≤ edge w x ∧ edge w x ≤ x^2 ∧ x^2-w^2*x^4/12 ≤ edge w x := by
  unfold edge
  have p := pow_pos hw 2
  refine ⟨div_nonneg (by linarith only [cos_le_one (w*x)]) p.le,?_,?_⟩
  · rw [div_le_iff₀ p]
    linarith only [Real.one_sub_sq_div_two_le_cos (x:=w*x)]
  rw [le_div_iff₀ p]
  linarith only [Sun.Reflect.cos_fourth (w*x)]

lemma cell_edge (P : Profile w t x M f) (h : x ∈ Set.Icc (pt i) (pt (i+1)))
    (g : 1-cos f ≤ clog i) :
    x^2*M - edge w x * (M*cos f) ≤ (x^2*M)*(clog i + sq (i+1)/300000) := by
  obtain ⟨a,b,c⟩ := edge_bounds P.wp x
  have z : 0≤M := (exp_pos _).le.trans P.ml
  have t0 := mul_le_mul (pow_le_pow_left₀ P.wp.le P.wu 2)
    (sq_cell h).2 (sq_nonneg _) (by norm_num)
  have q : w^2*x^2/12 ≤ sq (i+1)/300000 := by linarith only [t0,sq0 (i+1)]
  have e := mul_le_mul_of_nonneg_left q (sq_nonneg x)
  have l := mul_le_mul b g (sub_nonneg.mpr (cos_le_one _)) (sq_nonneg x)
  rw [show x^2*M - edge w x*(M*cos f)=(x^2-edge w x*cos f)*M by ring,mul_right_comm (x^2) M]
  apply mul_le_mul_of_nonneg_right _ z
  linarith only [e,l,c]
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.ArcDigits
noncomputable section

structure Gate (a : Block) (I U J Q : ℝ) : Prop where
  ilo : (a.imin:ℝ) ≤ R*(L:ℝ)*I
  ihi : R*I ≤ (a.imax:ℝ)
  ulo : (a.umin:ℝ) ≤ R*(D:ℝ)*U
  uhi : R*(D:ℝ)*U ≤ (a.umax:ℝ)
  gap : R*(D:ℝ)*L*(U-J) ≤ (a.loss:ℝ)
  qlo : (a.qmin:ℝ) ≤ R*(D:ℝ)*T*Q
  qhi : R*(D:ℝ)*T*Q ≤ (a.qmax:ℝ)
variable {w t x M f : ℝ} {i : ℕ}

lemma cell_U (P : Profile w t x M f) (hi : i+1≤1024)
    (h : x ∈ Set.Icc (pt i) (pt (i+1))) :
    (radialLo i:ℝ)*headX i ≤ R*(D:ℝ)*(x^2*M) ∧
    R*(D:ℝ)*(x^2*M) ≤ (radialHi i:ℝ)*headX (i+1) := by
  obtain ⟨a,b⟩ := cell_radial P hi h
  obtain ⟨c,d⟩ := sq_cell h
  have z := mul_nonneg rpos.le ((exp_pos _).le.trans P.ml)
  rw [cast_head,cast_head,show R*(D:ℝ)*(x^2*M)=R*M*(D*x^2) by ring]
  refine ⟨mul_le_mul a (mul_le_mul_of_nonneg_left c dpos.le)
    (mul_nonneg dpos.le (sq0 _)) z,?_⟩
  exact mul_le_mul b (mul_le_mul_of_nonneg_left d dpos.le)
    (mul_nonneg dpos.le (sq_nonneg _)) (z.trans b)

lemma cell_I (P : Profile w t x M f) (hi : i+1≤1024)
    (h : x ∈ Set.Icc (pt i) (pt (i+1))) (g : 1-cos f ≤ clog i) :
    (radialLo i:ℝ)*L - radialHi i*(ArcDigits.price i:ℝ) ≤ R*(L:ℝ)*(M*cos f) ∧
    R*(M*cos f) ≤ (radialHi i:ℝ) := by
  obtain ⟨a,b⟩ := cell_radial P hi h
  have z := mul_nonneg rpos.le ((exp_pos _).le.trans P.ml)
  have v := sub_nonneg.mpr (cos_le_one f)
  rw [cast_price]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right a lpos.le,
      mul_le_mul_of_nonneg_right (mul_le_mul b g v (z.trans b)) lpos.le]
  linarith only [b,mul_nonneg z v]

lemma cell_loss (P : Profile w t x M f) (hi : i+1≤1024)
    (h : x ∈ Set.Icc (pt i) (pt (i+1))) (g : 1-cos f ≤ clog i) :
    R*(D:ℝ)*L*(x^2*M-edge w x*(M*cos f)) ≤
     (radialHi i:ℝ)*headX (i+1)*((ArcDigits.price i:ℝ)+headX (i+1)*(D:ℝ)^2) := by
  have s := (cell_U P hi h).2
  have v := (sub_nonneg.mpr (cos_le_one _)).trans g
  have q := add_nonneg v (div_nonneg (sq0 (i+1)) (by norm_num : (0:ℝ)≤300000))
  have r := mul_le_mul_of_nonneg_left (cell_edge P h g)
    (mul_nonneg (mul_nonneg rpos.le dpos.le) lpos.le)
  have e := mul_le_mul_of_nonneg_right s (mul_nonneg lpos.le q)
  rw [cast_price, show (headX (i+1):ℝ)*(D:ℝ)^2=(L:ℝ)*(sq (i+1)/300000) by
    rw [cast_head,cast_L]; ring]
  linarith only [e,r]
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.ArcDigits
noncomputable section
open MeasureTheory
variable {I U J Q : ℝ → ℝ} {i : ℕ}

lemma pt_next (i : ℕ) : pt (i+1)-pt i=1/256 := by
  unfold pt
  push_cast
  ring

lemma integral_lower {F : ℝ → ℝ} (h : Continuous F) {a c : ℝ}
    (p : ∀ x ∈ Set.Icc (pt i) (pt (i+1)), a ≤ c*F x) :
    a ≤ c * (256 * ∫ x in pt i..pt (i+1), F x) := by
  have h0 : pt i ≤ pt (i+1) := sub_nonneg.mp (by rw [pt_next]; norm_num)
  have r := intervalIntegral.integral_mono_on (μ:=volume) h0
    (intervalIntegrable_const (c:=a)) (h.const_mul c |>.intervalIntegrable _ _) p
  rw [intervalIntegral.integral_const,smul_eq_mul,pt_next,
    intervalIntegral.integral_const_mul] at r
  linarith only [r]

lemma integral_upper {F : ℝ → ℝ} (h : Continuous F) {a c : ℝ}
    (p : ∀ x ∈ Set.Icc (pt i) (pt (i+1)), c*F x ≤ a) :
    c * (256 * ∫ x in pt i..pt (i+1), F x) ≤ a := by
  have h0 : pt i ≤ pt (i+1) := sub_nonneg.mp (by rw [pt_next]; norm_num)
  have r := intervalIntegral.integral_mono_on (μ:=volume) h0
    (h.const_mul c |>.intervalIntegrable _ _) (intervalIntegrable_const (c:=a)) p
  rw [intervalIntegral.integral_const,smul_eq_mul,pt_next,
    intervalIntegral.integral_const_mul] at r
  linarith only [r]

def sumArc (F : ℝ → ℝ) (i j : ℕ) := 256 * ∫ x in pt i..pt j, F x

structure Smooth (I U J Q : ℝ → ℝ) : Prop where
  i : Continuous I
  u : Continuous U
  j : Continuous J
  q : Continuous Q

theorem gate_integral {a : Block} (c : Smooth I U J Q)
    (p : ∀ x ∈ Set.Icc (pt i) (pt (i+1)), Gate a (I x) (U x) (J x) (Q x)) :
    Gate a (sumArc I i (i+1)) (sumArc U i (i+1)) (sumArc J i (i+1)) (sumArc Q i (i+1)) := by
  refine ⟨integral_lower c.i (fun x hx => (p x hx).ilo),
    integral_upper c.i (fun x hx => (p x hx).ihi),
    integral_lower c.u (fun x hx => (p x hx).ulo),
    integral_upper c.u (fun x hx => (p x hx).uhi),?_,
    integral_lower c.q (fun x hx => (p x hx).qlo),
    integral_upper c.q (fun x hx => (p x hx).qhi)⟩
  have e := integral_upper (c.u.sub c.j) (fun x hx => (p x hx).gap)
  simpa only [Pi.sub_apply,intervalIntegral.integral_sub (c.u.intervalIntegrable _ _)
    (c.j.intervalIntegrable _ _),mul_sub,sumArc] using e

lemma sumArc_add {F : ℝ → ℝ} (h : Continuous F) (i j k : ℕ) :
    sumArc F i k = sumArc F i j + sumArc F j k := by
  unfold sumArc
  rw [←mul_add,intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable _ _) (h.intervalIntegrable _ _)]
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.ArcDigits
noncomputable section
variable {w t x M f : ℝ} {i : ℕ}

lemma cell_phase (P : Profile w t x M f) (h : x ∈ Set.Icc (pt i) (pt (i+1))) :
    t*x*flo i ≤ f ∧ f ≤ t*x*fhi i := by
  obtain ⟨a,b⟩ := sq_cell h
  have z := mul_nonneg P.tp.le P.xp
  unfold flo fhi
  refine ⟨(mul_le_mul_of_nonneg_left (by linarith only [b]) z).trans P.fl,?_⟩
  apply P.fu.trans (mul_le_mul_of_nonneg_left _ z)
  linarith only [a,pow_le_pow_left₀ (sq_nonneg _) b 2]

lemma phase_clip (P : Profile w t x M f) (hi : i+1≤1024)
    (h : x ∈ Set.Icc (pt i) (pt (i+1))) : |f| ≤ 11.3*(t*x) := by
  have a := (sq_cell h).2.trans (sq_le hi)
  have z := mul_nonneg P.tp.le P.xp
  rw [abs_le]
  constructor
  · linarith only [P.fl,mul_le_mul_of_nonneg_left a z]
  linarith only [z,P.ft]

lemma cell_width (P : Profile w t x M f) (h : x ∈ Set.Icc (pt i) (pt (i+1))) :
    (t*x)^2 ≤ 0.004 * sq (i+1) := by
  rw [mul_pow]
  exact mul_le_mul P.ts (sq_cell h).2 (sq_nonneg _) (by norm_num)

lemma cell_cos (P : Profile w t x M f) (h : x ∈ Set.Icc (pt i) (pt (i+1))) :
    1-cos f ≤ clog i := by
  obtain ⟨a,b⟩ := cell_phase P h
  have g : f^2 ≤ (t*x)^2*max (flo i^2) (fhi i^2) := by
    rw [mul_max_of_nonneg _ _ (sq_nonneg _),←mul_pow,←mul_pow]
    rcases le_total f 0 with z|z
    · exact le_max_of_le_left (by nlinarith only [a,z])
    exact le_max_of_le_right (pow_le_pow_left₀ z b _)
  have r := g.trans (mul_le_mul_of_nonneg_right (cell_width P h)
    (le_max_of_le_left (sq_nonneg _)))
  apply le_min
  · linarith only [neg_one_le_cos f]
  linarith only [r,Real.one_sub_sq_div_two_le_cos (x:=f)]

lemma sin_price_lo {v a b l u : ℝ} (p : 0≤a) (q : a^2 ≤ 0.004*b)
    (h : a*l≤v) (j : v≤a*u) :
    a*(l - 0.004*b*(max 0 u)^3/6) ≤ sin v := by
  have r := mul_le_mul_of_nonneg_right q
    (mul_nonneg p (pow_nonneg (le_max_left (0:ℝ) u) 3))
  rcases le_total v 0 with z|z
  · have w := (neg_le_abs (sin v)).trans (abs_sin_le_abs.trans_eq (abs_of_nonpos z))
    have d' := mul_nonneg (sq_nonneg a) (mul_nonneg p (pow_nonneg (le_max_left (0:ℝ) u) 3))
    linarith only [r,w,d',h]
  have g : v≤a*max 0 u := j.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) p)
  linarith only [h,(sin_fifth z).1,pow_le_pow_left₀ z g 3,r]

lemma cell_sin (P : Profile w t x M f) (h : x ∈ Set.Icc (pt i) (pt (i+1))) :
    t*x*(slo i+0.0013) ≤ sin f ∧ sin f ≤ t*x*(shi i-0.0013) := by
  obtain ⟨a,b⟩ := cell_phase P h
  have z := mul_nonneg P.tp.le P.xp
  have g := cell_width P h
  refine ⟨by unfold slo; rw [sub_add_cancel]; exact sin_price_lo z g a b,?_⟩
  have s := sin_price_lo (v:=-f) (l:=-fhi i) (u:=-flo i) z g
    (by rw [mul_neg]; exact neg_le_neg b) (by rw [mul_neg]; exact neg_le_neg a)
  rw [sin_neg] at s
  unfold shi
  linarith only [s]
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.ArcDigits
noncomputable section
variable {w t x M f : ℝ} {i : ℕ}

def side (w t x M f : ℝ) := sin (w*x) * (M*sin f) / (w*t)

lemma cell_sinc (P : Profile w t x M f) (hi : i+1≤1024)
    (h : x ∈ Set.Icc (pt i) (pt (i+1))) :
    |sinc (w*x)*sin f - sin f| ≤ 0.0013*(t*x) := by
  have a := mul_le_mul (pow_le_pow_left₀ P.wp.le P.wu 2)
    ((sq_cell h).2.trans (sq_le hi)) (sq_nonneg _) (by norm_num)
  have g := Sun.Reflect.sinc_approx (w*x)
  have p : |sinc (w*x) - 1| ≤ 0.0001 := by
    rw [abs_le]
    constructor
    · linarith only [a,g]
    linarith only [(le_abs_self _).trans (abs_sinc_le_one (w*x))]
  rw [←sub_one_mul,abs_mul]
  have q := Real.abs_sin_le_abs.trans (phase_clip P hi h)
  linarith only [mul_le_mul p q (abs_nonneg _) (by norm_num),mul_nonneg P.tp.le P.xp]

lemma cell_side (P : Profile w t x M f) (hi : i+1≤1024)
    (h : x ∈ Set.Icc (pt i) (pt (i+1))) :
    x^2*M*slo i ≤ side w t x M f ∧ side w t x M f ≤ x^2*M*shi i := by
  obtain ⟨u,v⟩ := cell_sin P h
  obtain ⟨a,b⟩ := abs_le.mp (cell_sinc P hi h)
  have p := P.tp
  have q := P.wp
  have z := mul_nonneg P.xp ((exp_pos _).le.trans P.ml)
  unfold side
  rw [Sun.Reflect.sin_as_sinc, le_div_iff₀ (mul_pos q p), div_le_iff₀ (mul_pos q p)]
  have d := mul_nonneg q.le z
  constructor
  · linarith only [mul_le_mul_of_nonneg_left a d,mul_le_mul_of_nonneg_left u d]
  linarith only [mul_le_mul_of_nonneg_left b d,mul_le_mul_of_nonneg_left v d]

lemma endpoints {a b x : ℝ} (g : a≤x) (h : x≤b) (y : ℝ) :
    min (a*y) (b*y) ≤ x*y ∧ x*y ≤ max (b*y) (a*y) := by
  rcases le_total 0 y with p|p
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_right g p),
      le_max_of_le_left (mul_le_mul_of_nonneg_right h p)⟩
  exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right h p),
    le_max_of_le_right (mul_le_mul_of_nonpos_right g p)⟩
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.ArcDigits
noncomputable section
variable {w t x M f : ℝ} {i : ℕ}

lemma cell_Q (P : Profile w t x M f) (hi : i+1≤1024)
    (h : x ∈ Set.Icc (pt i) (pt (i+1))) :
    (min (radialLo i*headX i*sMin i) (radialHi i*headX (i+1)*sMin i):ℤ) ≤
      R*(D:ℝ)*T*side w t x M f ∧ R*(D:ℝ)*T*side w t x M f ≤
     (max (radialHi i*headX (i+1)*sMax i) (radialLo i*headX i*sMax i):ℤ) := by
  obtain ⟨a,b⟩ := cell_U P hi h
  obtain ⟨u,v⟩ := cell_side P hi h
  have z := mul_nonneg (mul_nonneg rpos.le dpos.le) tpos.le
  rw [Int.cast_min, Int.cast_max]
  simp only [Int.cast_mul]
  constructor
  · apply le_trans (endpoints a b (sMin i)).1
    rw [cast_sMin]
    linarith only [mul_le_mul_of_nonneg_left u z]
  apply le_trans _ (endpoints a b (sMax i)).2
  rw [cast_sMax]
  linarith only [mul_le_mul_of_nonneg_left v z]

theorem gate (P : Profile w t x M f) (hi : i+1≤1024)
    (h : x ∈ Set.Icc (pt i) (pt (i+1))) :
    Gate (packet i) (M*cos f) (x^2*M) (edge w x*(M*cos f)) (side w t x M f) := by
  have g := cell_cos P h
  obtain ⟨a,b⟩ := cell_I P hi h g
  obtain ⟨c,d⟩ := cell_U P hi h
  obtain ⟨u,v⟩ := cell_Q P hi h
  have y := cell_loss P hi h g
  constructor
  · simpa only [packet,Int.cast_sub,Int.cast_mul] using a
  · exact b
  · simpa only [packet,Int.cast_mul] using c
  · simpa only [packet,Int.cast_mul] using d
  · simpa only [packet,Int.cast_mul,Int.cast_add,Int.cast_pow] using y
  · exact u
  · exact v
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.ArcDigits
noncomputable section

lemma gate_add {a b : Block} {I U J Q A B C E : ℝ}
    (h : Gate a I U J Q) (g : Gate b A B C E) :
    Gate (combine a b) (I+A) (U+B) (J+C) (Q+E) := by
  constructor <;> simp only [combine,Int.cast_add,mul_add]
  · exact add_le_add h.ilo g.ilo
  · exact add_le_add h.ihi g.ihi
  · exact add_le_add h.ulo g.ulo
  · exact add_le_add h.uhi g.uhi
  · linarith only [h.gap,g.gap]
  · exact add_le_add h.qlo g.qlo
  · exact add_le_add h.qhi g.qhi
variable {I U J Q : ℝ → ℝ} {i n : ℕ}

theorem gate_fold (c : Smooth I U J Q)
    (p : ∀ j : ℕ, j+1≤1024 → ∀ x ∈ Set.Icc (pt j) (pt (j+1)),
      Gate (packet j) (I x) (U x) (J x) (Q x)) (h : i+2^n ≤ 1024) :
    Gate (fold i n) (sumArc I i (i+2^n)) (sumArc U i (i+2^n))
      (sumArc J i (i+2^n)) (sumArc Q i (i+2^n)) := by
  induction n generalizing i with
  | zero =>
    rw [fold,pow_zero]
    exact gate_integral c (p i h)
  | succ n ih =>
    rw [pow_succ] at h
    have u := ih (i:=i) (by omega)
    have v := ih (i:=i+2^n) (by omega)
    rw [fold,pow_succ,show i+2^n*2=i+2^n+2^n by omega,
        sumArc_add c.i i (i+2^n),sumArc_add c.u i (i+2^n),
        sumArc_add c.j i (i+2^n),sumArc_add c.q i (i+2^n)]
    exact gate_add u v
end
end Sun.ColumnArc

/-! ## Evaluating the enclosures and bounding the outer integrals -/

namespace Sun.ArcDigits
theorem computed : goal (fold 0 10) := certificates.1
end Sun.ArcDigits

namespace Sun.ColumnArc
open Real Sun.ArcDigits
noncomputable section

structure Inside (I U J Q : ℝ) : Prop where
  ilo : 1.219 ≤ I
  ihi : I ≤ 1.291
  ulo : 1.239 ≤ U
  uhi : U ≤ 1.453
  gap : U-J ≤ 0.152
  qlo : 1.470 ≤ Q
  qhi : Q ≤ 3.034

lemma read_gate {a : Block} {I U J Q : ℝ} (g : goal a)
    (h : Gate a (256*I) (256*U) (256*J) (256*Q)) : Inside I U J Q := by
  obtain ⟨i,l,u,v,r,y,z⟩ := g
  have i' : 1219*256*(R:ℝ)*L ≤ (1000:ℝ)*a.imin := by exact_mod_cast i
  have l' : 1000*(a.imax:ℝ) ≤ 1291*256*(R:ℝ) := by exact_mod_cast l
  have u' : 1239*256*(R:ℝ)*D ≤ (1000:ℝ)*a.umin := by exact_mod_cast u
  have v' : 1000*(a.umax:ℝ) ≤ 1453*256*(R:ℝ)*D := by exact_mod_cast v
  have r' : 1000*(a.loss:ℝ) ≤ 152*256*(R:ℝ)*D*L := by exact_mod_cast r
  have y' : 1470*256*(R:ℝ)*D*T ≤ (1000:ℝ)*a.qmin := by exact_mod_cast y
  have z' : 1000*(a.qmax:ℝ) ≤ 3034*256*(R:ℝ)*D*T := by exact_mod_cast z
  have rd := mul_pos rpos dpos
  have rt := mul_pos rd tpos
  constructor
  · apply le_of_mul_le_mul_left _ (mul_pos rpos lpos)
    linarith only [h.ilo,i']
  · apply le_of_mul_le_mul_left _ rpos
    linarith only [h.ihi,l']
  · apply le_of_mul_le_mul_left _ rd
    linarith only [h.ulo,u']
  · apply le_of_mul_le_mul_left _ rd
    linarith only [h.uhi,v']
  · apply le_of_mul_le_mul_left _ (mul_pos rd lpos)
    linarith only [h.gap,r']
  · apply le_of_mul_le_mul_left _ rt
    linarith only [h.qlo,y']
  · apply le_of_mul_le_mul_left _ rt
    linarith only [h.qhi,z']
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.ArcDigits
noncomputable section

structure Model (w t : ℝ) (I U J Q : ℝ → ℝ) : Prop extends Smooth I U J Q where
  wp : 0 < w
  wu : w ≤ 0.0061
  law : ∀ x ∈ Set.Icc (0:ℝ) (π/w), ∃ M f : ℝ, Profile w t x M f ∧
    I x=M*cos f ∧ U x=x^2*M ∧ J x=edge w x*(M*cos f) ∧ Q x=side w t x M f
variable {w t : ℝ} {I U J Q : ℝ → ℝ}

lemma Model.limit (h : Model w t I U J Q) : 4 ≤ π/w := by
  rw [le_div_iff₀ h.wp]
  linarith only [h.wu,Real.pi_gt_three]

theorem inside (h : Model w t I U J Q) :
    Inside (∫ x in (0:ℝ)..4, I x) (∫ x in (0:ℝ)..4, U x)
      (∫ x in (0:ℝ)..4, J x) (∫ x in (0:ℝ)..4, Q x) := by
  have p (j : ℕ) (hj : j+1≤1024) (x : ℝ) (hx : x ∈ Set.Icc (pt j) (pt (j+1))) :
      Gate (packet j) (I x) (U x) (J x) (Q x) := by
    have l : 0≤pt j := by unfold pt; positivity
    have r : pt (j+1) ≤ 4 := by
      unfold pt
      have : (((j+1:ℕ):ℝ))≤1024 := by exact_mod_cast hj
      linarith only [this]
    obtain ⟨M,f,P,a,b,c,d⟩ := h.law x ⟨l.trans hx.1,hx.2.trans (r.trans h.limit)⟩
    rw [a,b,c,d]
    exact gate P hj hx
  have v := gate_fold (i:=0) (n:=10) h.toSmooth p (by decide)
  rw [show (0:ℕ)+2^10=1024 by decide] at v
  have z := read_gate (I:=∫ x in pt 0..pt 1024, I x) (U:=∫ x in pt 0..pt 1024, U x)
    (J:=∫ x in pt 0..pt 1024, J x) (Q:=∫ x in pt 0..pt 1024, Q x) computed v
  rwa [show pt 0=0 by norm_num [pt],show pt 1024=4 by norm_num [pt]] at z
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.ArcDigits
noncomputable section
open MeasureTheory
variable {b : ℝ}

lemma high_zero (hb : 4≤b) : 0 ∉ Set.uIcc (4:ℝ) b := by
  rw [Set.uIcc_of_le hb]
  norm_num

lemma high_int (hb : 4≤b) (j : ℕ) :
    IntervalIntegrable (fun x : ℝ => (x^j)⁻¹) volume 4 b := by
  apply ContinuousOn.intervalIntegrable
  apply (continuous_id.pow j).continuousOn.inv₀
  intro x hx
  have p : x≠0 := by
    rintro rfl
    exact high_zero hb hx
  exact pow_ne_zero _ p

lemma high_eval (hb : 4≤b) :
    (∫ x in (4:ℝ)..b, (x^4)⁻¹) = (1/64-(b^3)⁻¹)/3 ∧
    (∫ x in (4:ℝ)..b, (x^6)⁻¹) = (1/1024-(b^5)⁻¹)/5 := by
  have a := integral_zpow (n:=(-4:ℤ)) (Or.inr ⟨by norm_num,high_zero hb⟩)
  have c := integral_zpow (n:=(-6:ℤ)) (Or.inr ⟨by norm_num,high_zero hb⟩)
  norm_num at a c
  constructor
  · linarith only [a]
  linarith only [c]

lemma flat_area {w : ℝ} (hw : 0<w) :
    w^3 * (∫ x in (4:ℝ)..(π/w), x^2) ≤ 10.35 := by
  rw [integral_pow]
  have g := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 3
  have e : w^3*(π/w)^3=π^3 := by field_simp
  norm_num
  linarith only [g,e,pow_pos hw 3]

lemma corner (hb : 4≤b) :
    200 * (∫ x in (4:ℝ)..b, (x^4)⁻¹) - 940 * (∫ x in (4:ℝ)..b, (x^6)⁻¹) ≤ 0.8581 := by
  obtain ⟨a,c⟩ := high_eval hb
  have p : 0<b := by linarith only [hb]
  have g : 188*(b^5)⁻¹≤200/3*(b^3)⁻¹ := by
    field_simp
    linarith only [pow_le_pow_left₀ (by norm_num) hb 2]
  linarith only [a,c,g]
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.ArcDigits
noncomputable section

def outerU (w x : ℝ) := 200*(x^6)⁻¹ + 0.0006*w^3*x^2

def outerQ (w x : ℝ) := 200*(x^4)⁻¹ - 940*(x^6)⁻¹ + 0.0003*w^3*x^2
variable {w t x M f : ℝ}

lemma outer_arithmetic (hx : 4≤x) :
    0≤x^2-4.7 ∧ 200*(x^6)⁻¹*(x^2-4.7) = 200*(x^4)⁻¹-940*(x^6)⁻¹ := by
  have x0 : 0<x := by linarith only [hx]
  refine ⟨by linarith only [pow_le_pow_left₀ (by norm_num) hx 2],?_⟩
  field_simp
  ring

lemma side_price (P : Profile w t x M f) :
    |side w t x M f| * t ≤ x*M*|sin f| := by
  have p := P.wp
  have q := P.tp
  have z : 0<M := (exp_pos _).trans_le P.ml
  have s := P.xp
  have g := @Real.abs_sin_le_abs (w*x)
  rw [abs_of_nonneg (mul_nonneg p.le s)] at g
  rw [side,abs_div,abs_of_pos (mul_pos p q), abs_mul,abs_mul,abs_of_pos z,
    div_mul_eq_mul_div,div_le_iff₀ (mul_pos p q)]
  linarith only [mul_le_mul_of_nonneg_right g (show 0≤M*|sin f| * t by positivity)]

lemma tail_small (P : Profile w t x M f) (hx : 4≤x) (h : M*x^8≤200) :
    x^2*M ≤ outerU w x ∧ |side w t x M f| ≤ outerQ w x := by
  have w0 := P.wp
  have z := (exp_pos _).trans_le P.ml
  have x0 : 0<x := by linarith only [hx]
  have u : x^2*M ≤ 200*(x^6)⁻¹ := by
    rw [←div_eq_mul_inv,le_div_iff₀ (by positivity)]
    linarith only [h]
  obtain ⟨a,b⟩ := outer_arithmetic hx
  refine ⟨u.trans (le_add_of_nonneg_right (by positivity)),?_⟩
  unfold outerQ
  rw [←b]
  apply le_trans _ (le_add_of_nonneg_right (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_right u a)
  apply le_of_mul_le_mul_right _ P.tp
  apply le_trans (side_price P)
  have g : |f| ≤ t*x*(x^2-4.7) := by
    rw [abs_le]
    refine ⟨by linarith only [P.fl],?_⟩
    have l : 9.4 ≤ x^2 := by linarith only [pow_le_pow_left₀ (by norm_num) hx 2]
    linarith only [P.ft,mul_le_mul_of_nonneg_left l (mul_nonneg P.tp.le P.xp)]
  linarith only [mul_le_mul_of_nonneg_left (abs_sin_le_abs.trans g) (mul_nonneg P.xp z.le)]

lemma tail_tiny (P : Profile w t x M f) (hx : 4≤x)
    (h : M≤0.0006*w^3) (a : 2≤t*x) :
    x^2*M ≤ outerU w x ∧ |side w t x M f| ≤ outerQ w x := by
  have z := (exp_pos _).trans_le P.ml
  have u := mul_le_mul_of_nonneg_right h (sq_nonneg x)
  have c := outer_arithmetic hx
  refine ⟨(by unfold outerU; linarith only [u,show 0≤200*(x^6)⁻¹ by positivity]),?_⟩
  unfold outerQ
  rw [←c.2]
  apply le_trans _ (le_add_of_nonneg_left (mul_nonneg (by positivity) c.1))
  apply le_of_mul_le_mul_right _ P.tp
  apply le_trans (side_price P)
  have d := mul_nonneg P.xp z.le
  linarith only [mul_le_mul_of_nonneg_left (abs_sin_le_one f) d,
    mul_le_mul_of_nonneg_left a d,mul_le_mul_of_nonneg_right u P.tp.le]
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.ArcDigits
noncomputable section
open MeasureTheory
variable {w : ℝ}

theorem area_high (p : 0<w) (h : 4≤π/w) :
    IntervalIntegrable (outerU w) volume 4 (π/w) ∧
    IntervalIntegrable (outerQ w) volume 4 (π/w) ∧
    (∫ x in (4:ℝ)..(π/w), outerU w x) ≤ 0.0453 ∧
    (∫ x in (4:ℝ)..(π/w), outerQ w x) ≤ 0.8613 := by
  have x : IntervalIntegrable (fun y : ℝ => y^2) volume 4 (π/w) :=
    (continuous_id.pow 2).intervalIntegrable _ _
  have a := (high_int h 6).const_mul (200:ℝ)
  have b := (high_int h 4).const_mul (200:ℝ)
  have c := (high_int h 6).const_mul (940:ℝ)
  have d := x.const_mul (0.0006*w^3)
  have e := x.const_mul (0.0003*w^3)
  refine ⟨a.add d,(b.sub c).add e,?_,?_⟩
  · unfold outerU
    rw [intervalIntegral.integral_add a d, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    linarith only [(high_eval h).2,flat_area p,show 0≤((π/w)^5)⁻¹ by positivity]
  unfold outerQ
  rw [intervalIntegral.integral_add (b.sub c) e,intervalIntegral.integral_sub b c,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  linarith only [corner h,flat_area p]

lemma model_prices {t : ℝ} {I U J Q : ℝ → ℝ} (h : Model w t I U J Q) {x : ℝ}
    (hx : x ∈ Set.Icc (4:ℝ) (π/w)) :
    0 ≤ U x ∧ U x ≤ outerU w x ∧ |Q x| ≤ outerQ w x ∧
      |16*I x| ≤ U x ∧ |J x| ≤ U x := by
  obtain ⟨M,f,P,a,b,c,d⟩ := h.law x ⟨le_trans (by norm_num) hx.1,hx.2⟩
  have v : x^2*M ≤ outerU w x ∧ |side w t x M f| ≤ outerQ w x := by
    rcases P.tail hx.1 with r|⟨r,s⟩
    · exact tail_small P hx.1 r
    exact tail_tiny P hx.1 r s
  rw [a,b,c,d]
  have p := (exp_pos _).trans_le P.ml
  have u : |M*cos f|≤M := by
    rw [abs_mul,abs_of_pos p]
    exact mul_le_of_le_one_right p.le (abs_cos_le_one _)
  obtain ⟨l,j,_⟩ := edge_bounds h.wp x
  refine ⟨by positivity,v.1,v.2,?_,?_⟩
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<16)]
    exact mul_le_mul (by linarith only [pow_le_pow_left₀ (by norm_num) hx.1 2]) u
      (abs_nonneg _) (sq_nonneg _)
  rw [abs_mul,abs_of_nonneg l]
  exact mul_le_mul j u (abs_nonneg _) (sq_nonneg _)
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.ArcDigits
noncomputable section
open MeasureTheory
variable {w t : ℝ} {I U J Q : ℝ → ℝ}

structure Outside (I U J Q : ℝ) : Prop where
  i : |I| ≤ 0.003
  u0 : 0 ≤ U
  u : U ≤ 0.0453
  j : |J| ≤ U
  q : |Q| ≤ 0.8613

lemma integral_range {a b : ℝ} (h : a≤b) {F G : ℝ → ℝ}
    (f : IntervalIntegrable F volume a b) (g : IntervalIntegrable G volume a b)
    (e : ∀ x ∈ Set.Icc a b, |F x| ≤ G x) :
    |∫ x in a..b, F x| ≤ ∫ x in a..b, G x := by
  rw [abs_le]
  constructor
  · have y := intervalIntegral.integral_mono_on h g.neg f (fun x hx => (abs_le.mp (e x hx)).1)
    simpa only [Pi.neg_apply,intervalIntegral.integral_neg] using y
  exact intervalIntegral.integral_mono_on h f g (fun x hx => (abs_le.mp (e x hx)).2)

theorem outside (h : Model w t I U J Q) :
    Outside (∫ x in (4:ℝ)..(π/w), I x) (∫ x in (4:ℝ)..(π/w), U x)
      (∫ x in (4:ℝ)..(π/w), J x) (∫ x in (4:ℝ)..(π/w), Q x) := by
  obtain ⟨a,b,c,d⟩ := area_high h.wp h.limit
  have u := h.u.intervalIntegrable (μ:=volume) 4 (π/w)
  have r := (intervalIntegral.integral_mono_on h.limit u a
    (fun x hx => (model_prices h hx).2.1)).trans c
  have j := integral_range h.limit (h.j.intervalIntegrable _ _) u
    (fun x hx => (model_prices h hx).2.2.2.2)
  have l := integral_range h.limit ((h.i.const_mul 16).intervalIntegrable _ _) u
    (fun x hx => (model_prices h hx).2.2.2.1)
  have q := integral_range h.limit (h.q.intervalIntegrable _ _) b
    (fun x hx => (model_prices h hx).2.2.1)
  refine ⟨?_,(abs_nonneg _).trans j,r,j,q.trans d⟩
  rw [intervalIntegral.integral_const_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<16)] at l
  linarith only [l,r]
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.ArcDigits
noncomputable section
open Sun.Saddle MeasureTheory

def half (w : ℝ) (F : ℝ → ℝ) := ∫ x in (0:ℝ)..(π/w), F x

lemma half_scale {w : ℝ} (p : 0<w) (H : ℝ → ℝ) {F : ℝ → ℝ}
    (c : Continuous F) (s : ∀ x, F (-x)=F x) (e : ∀ x, H (w*x)=F x) :
    (∫ x, H (ang x) ∂cutMeasure) = w/π * half w F := by
  let k := 2*π/w
  have kp : 0<k := div_pos (by positivity) p
  have v (x : ℝ) : H (ang x)=F (k*x) := by
    rw [←e,show w*(k*x)=ang x by dsimp [ang,k];field_simp]
  have l := intervalIntegral.integral_comp_neg (a:=(0:ℝ)) (b:=π/w) F
  simp only [s,neg_zero] at l
  simp_rw [v]
  rw [cutMeasure,unitCell,←intervalIntegral.integral_of_le (show -(1:ℝ)/2 ≤ 1/2 by norm_num),
    intervalIntegral.integral_comp_mul_left F kp.ne',smul_eq_mul,
    show k*(-1/2) = -(π/w) by dsimp [k];ring,
    show k*(1/2)=π/w by dsimp [k];ring,
    ←intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable _ 0)
      (c.intervalIntegrable _ _),←l,half]
  dsimp [k]
  rw [inv_div]
  ring

lemma half_combination {F G : ℝ → ℝ} (w a b : ℝ) (c : Continuous F) (d : Continuous G) :
    half w (fun x => a*F x + b*G x) = a*half w F + b*half w G := by
  unfold half
  rw [intervalIntegral.integral_add ((c.const_mul a).intervalIntegrable _ _)
    ((d.const_mul b).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

lemma continuous_at_angle {F : ℝ → ℝ} (h : Continuous (fun x => F (ang x))) :
    Continuous F := by
  have l (x : ℝ) : ang (x/(2*π))=x := mul_div_cancel₀ _ (by positivity)
  simpa only [Function.comp_def,l] using h.comp (continuous_id'.div_const (2*π))
end
end Sun.ColumnArc

/-! ## From integrals over one period to ratios of coefficients -/

namespace Sun.ColumnArc
open Real Sun.ArcDigits
noncomputable section

structure Period (I U J Q : ℝ) : Prop where
  ilo : 1.216 ≤ I
  ihi : I ≤ 1.294
  ulo : 1.239 ≤ U
  uhi : U ≤ 1.499
  gap : U-J ≤ 0.243
  jhi : J ≤ U
  qlo : 0.608 ≤ Q
  qhi : Q ≤ 3.896
variable {w t : ℝ} {I U J Q : ℝ → ℝ}

lemma half_join {F : ℝ → ℝ} (w : ℝ) (c : Continuous F) :
    half w F = (∫ x in (0:ℝ)..4, F x) + ∫ x in (4:ℝ)..(π/w), F x :=
  (intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)).symm

lemma model_compare (h : Model w t I U J Q) :
    half w J ≤ half w U := by
  have p : 0≤π/w := le_trans (by norm_num) h.limit
  apply intervalIntegral.integral_mono_on p (h.j.intervalIntegrable _ _)
    (h.u.intervalIntegrable _ _)
  intro x hx
  obtain ⟨M,f,P,_,b,c,_⟩ := h.law x hx
  rw [b,c]
  have z := (exp_pos _).le.trans P.ml
  obtain ⟨a,g,_⟩ := edge_bounds P.wp x
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right z (cos_le_one _)) a).trans
    (mul_le_mul_of_nonneg_right g z)

theorem period (h : Model w t I U J Q) :
    Period (half w I) (half w U) (half w J) (half w Q) := by
  have v := model_compare h
  have r := inside h
  have g := outside h
  obtain ⟨il,iu⟩ := abs_le.mp g.i
  obtain ⟨ql,qu⟩ := abs_le.mp g.q
  refine ⟨?_,?_,?_,?_,?_,v,?_,?_⟩
  · rw [half_join w h.i]
    linarith only [il,r.ilo]
  · rw [half_join w h.i]
    linarith only [iu,r.ihi]
  · rw [half_join w h.u]
    linarith only [g.u0,r.ulo]
  · rw [half_join w h.u]
    linarith only [g.u,r.uhi]
  · rw [half_join w h.u,half_join w h.j]
    linarith only [g.u,(abs_le.mp g.j).1,r.gap]
  · rw [half_join w h.q]
    linarith only [ql,r.qlo]
  rw [half_join w h.q]
  linarith only [qu,r.qhi]
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.ArcDigits
noncomputable section
variable {I U J Q : ℝ}
namespace Period

lemma positive (p : Period I U J Q) : 0<I := by linarith only [p.ilo]

lemma scale (p : Period I U J Q) :
    0.769*I ≤ J ∧ J ≤ U ∧ U ≤ 1.233*I ∧ U ≤ 1.244*J := by
  refine ⟨?_,p.jhi,?_,?_⟩
  · linarith only [p.ulo,p.gap,p.ihi]
  · linarith only [p.ilo,p.uhi]
  linarith only [p.ulo,p.gap]

lemma adjust {d : ℝ} {k : ℕ} (p : Period I U J Q) (b : Box d k) :
    0.156*I ≤ d/2*J+skew d k * Q ∧ d/2*J+skew d k * Q ≤ 1.7*I := by
  have j : 0 ≤ J := by linarith only [p.ulo,p.gap]
  have q : 0 ≤ Q := by linarith only [p.qlo]
  constructor
  · linarith only [mul_nonneg b.d0.le j,p.ihi,
      mul_le_mul b.skew_bound.1 p.qlo (by norm_num)
        (le_trans (by norm_num) b.skew_bound.1)]
  linarith only [mul_le_mul b.top (p.jhi.trans p.uhi) j (by norm_num),
    mul_le_mul b.skew_bound.2 p.qhi q (by norm_num), p.ilo]
end Period
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.ArcDigits
noncomputable section
open Sun.Saddle Sun.Fixed Sun.Disk

def fieldI (q : ℝ) (m k : ℕ) (w x : ℝ) := realPart q m k (w*x)

def fieldU (q : ℝ) (k : ℕ) (w x : ℝ) := x^2*radius q k (w*x)

def fieldJ (q : ℝ) (m k : ℕ) (w x : ℝ) := edge w x * realPart q m k (w*x)

def fieldQ (q : ℝ) (m k : ℕ) (w t x : ℝ) := sin (w*x) * imagPart q m k (w*x)/(w*t)

lemma pieces_cont {q : ℝ} (hq : 0<q) (hu : q<1) (m k : ℕ) :
    Continuous (realPart q m k) ∧ Continuous (imagPart q m k) := by
  have h := blockC (q:=(q:ℂ)) (by simpa [abs_of_pos hq]) m k
  have c := h.comp (AddCircle.continuous_mk' _)
  have p := (mass_pos hq k).ne'
  constructor
  · apply continuous_at_angle
    have e : (fun x => realPart q m k (ang x)) =
        fun x : ℝ => (block q m k (x:Phase)).re / Sun.Fixed.mass q k := by
      funext x
      rw [(real_imag hq hu m k x).1,mul_div_cancel_left₀ _ p]
    rw [e]
    exact (Complex.continuous_re.comp c).div_const _
  apply continuous_at_angle
  have e : (fun x => imagPart q m k (ang x)) =
      fun x : ℝ => (block q m k (x:Phase)).im / Sun.Fixed.mass q k := by
    funext x
    rw [(real_imag hq hu m k x).2,mul_div_cancel_left₀ _ p]
  rw [e]
  exact (Complex.continuous_im.comp c).div_const _

lemma smooth {q : ℝ} (hq : 0<q) (hu : q<1) (m k : ℕ) (w t : ℝ) :
    Smooth (fieldI q m k w) (fieldU q k w) (fieldJ q m k w) (fieldQ q m k w t) := by
  obtain ⟨a,b⟩ := pieces_cont hq hu m k
  have c := continuous_at_angle (F:=radius q k) (radial_cont hq hu k)
  have y : Continuous (fun x => w*x) := continuous_const.mul continuous_id
  refine ⟨a.comp y,(continuous_id'.pow _).mul (c.comp y),?_,?_⟩
  · exact (show Continuous (edge w) by unfold edge; fun_prop).mul (a.comp y)
  exact ((Real.continuous_sin.comp y).mul (b.comp y)).div_const _

lemma as_model {d : ℝ} {k m : ℕ} (b : Box d k) (a : Tuned d k m) :
    let q := exp (-d)
    let w := width d k
    let t := strength d k
    Model w t (fieldI q m k w) (fieldU q k w) (fieldJ q m k w) (fieldQ q m k w t) := by
  intro q w t
  have l : 0<q := exp_pos _
  have r : q<1 := exp_lt_one_iff.mpr (neg_neg_of_pos b.d0)
  refine ⟨smooth l r m k w t,b.width_pos,b.width_small,?_⟩
  intro x hx
  exact ⟨radius q k (w*x),phase q m k (w*x),profile b a hx.1
    (by rw [mul_comm]; exact (le_div_iff₀ b.width_pos).mp hx.2),rfl,rfl,rfl,rfl⟩
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.ArcDigits
noncomputable section
open Sun.Saddle MeasureTheory

structure Relations (q w t : ℝ) (m k : ℕ) (I U J Q : ℝ) : Prop where
  i : moment0 q m k = w/π * I
  u : total2 q k = w/π * (w^2*U)
  j : moment2 q m k = w/π * (w^2*J)
  h : moment0 q m k - moment0 q (m-1) k = w/π * (w^2/2*J+w*t*Q)

lemma shift_at (q : ℝ) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (a : ℝ) :
    realPart q m k a - realPart q (m-1) k a =
    (1-cos a)*realPart q m k a + sin a*imagPart q m k a := by
  have p : phase q (m-1) k a = phase q m k a + a := by
    unfold phase
    rw [Nat.cast_sub hm,Nat.cast_one]
    ring
  rw [realPart,realPart,imagPart,p,cos_add]
  ring

lemma relations {q w t : ℝ} (hq : 0<q) (hu : q<1) {m : ℕ} (hm : 1 ≤ m) (k : ℕ)
    (p : 0<w) (z : 0<t) :
    Relations q w t m k (half w (fieldI q m k w)) (half w (fieldU q k w))
      (half w (fieldJ q m k w)) (half w (fieldQ q m k w t)) := by
  have c := smooth hq hu m k w t
  have isym (x : ℝ) : fieldI q m k w (-x) = fieldI q m k w x := by
    rw [fieldI,fieldI,mul_neg,(real_even hq hu m k _).1]
  have jsym (x : ℝ) : fieldJ q m k w (-x) = fieldJ q m k w x := by
    simp only [fieldJ,edge,mul_neg,(real_even hq hu m k _).1,cos_neg]
  have qsym (x : ℝ) : fieldQ q m k w t (-x) = fieldQ q m k w t x := by
    simp only [fieldQ,mul_neg,(real_even hq hu m k _).2,sin_neg,neg_mul,neg_neg]
  constructor
  · exact half_scale p _ c.i isym (fun _ => rfl)
  · have v := half_scale p (fun a => a^2*radius q k a) (c.u.const_mul (w^2))
      (fun x => by simp only [fieldU,neg_sq,mul_neg,(symmetries hq hu m k _).1])
      (fun x => by dsimp [fieldU];ring)
    unfold total2
    rw [v,half,intervalIntegral.integral_const_mul]
    rfl
  · have v := half_scale p (fun a => (2-2*cos a)*realPart q m k a) (c.j.const_mul (w^2))
      (fun x => by rw [jsym]) (fun x => by dsimp [fieldJ,edge];field_simp)
    unfold moment2
    rw [v,half,intervalIntegral.integral_const_mul]
    rfl
  have e : Continuous (fun x => w^2/2*fieldJ q m k w x + w*t*fieldQ q m k w t x) :=
    (c.j.const_mul (w^2/2)).add (c.q.const_mul (w*t))
  have l := half_scale p (fun a => realPart q m k a - realPart q (m-1) k a)
    e
    (fun x => by rw [jsym,qsym]) (fun x => by
      dsimp [fieldQ,fieldJ,edge]
      rw [shift_at q hm]
      field_simp)
  rw [integral_sub (integrable hq hu m k).1 (integrable hq hu (m-1) k).1,
    half_combination _ _ _ c.j c.q] at l
  exact l
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.ArcDigits
noncomputable section
variable {I U J Q q w t d : ℝ} {m k : ℕ}

def second (q : ℝ) (m k : ℕ) := moment2 q m k / moment0 q m k

lemma Relations.ratios (r : Relations q w t m k I U J Q) (p : 0<w) (v : 0<I) :
    relative q m k * I = w^2*U ∧ second q m k * I = w^2*J ∧
    shift q m k * I = w^2/2*J+w*t*Q := by
  constructor
  · rw [relative,r.u,r.i]
    field_simp
  constructor
  · rw [second,r.j,r.i]
    field_simp
  rw [shift,r.i]
  have e := r.h
  rw [r.i] at e
  apply mul_left_cancel₀ (div_pos p Real.pi_pos).ne'
  rw [←e]
  field_simp

lemma Relations.h_shift
    (r : Relations q (width d k) (strength d k) m k I U J Q)
    (b : Box d k) (p : Period I U J Q) :
    shift q m k * scaleSum d k 1 * I = d*(d/2*J+skew d k*Q) := by
  have c := (r.ratios b.width_pos p.positive).2.2
  have z := b.axis_pos
  rw [mul_right_comm, c, ← b.axis_sq,width,strength]
  field_simp

structure MomentBounds (q d : ℝ) (m k : ℕ) : Prop where
  lo : 0.769*width d k^2 ≤ second q m k
  mid : second q m k ≤ relative q m k
  hi : relative q m k ≤ 1.233*width d k^2
  ratio : relative q m k ≤ 1.244*second q m k
  sl : 0.156*d ≤ shift q m k * scaleSum d k 1
  su : shift q m k * scaleSum d k 1 ≤ 1.7*d

lemma Relations.bounds (r : Relations q (width d k) (strength d k) m k I U J Q)
    (b : Box d k) (p : Period I U J Q) : MomentBounds q d m k := by
  obtain ⟨a,c,e,f⟩ := p.scale
  obtain ⟨u,v⟩ := p.adjust b
  obtain ⟨g,j,_⟩ := r.ratios b.width_pos p.positive
  have l := r.h_shift b p
  have z := sq_nonneg (width d k)
  constructor <;> apply le_of_mul_le_mul_right _ p.positive
  · linarith only [j,mul_le_mul_of_nonneg_left a z]
  · linarith only [j,g,mul_le_mul_of_nonneg_left c z]
  · linarith only [g,mul_le_mul_of_nonneg_left e z]
  · linarith only [g,j,mul_le_mul_of_nonneg_left f z]
  · linarith only [l,mul_le_mul_of_nonneg_left u b.d0.le]
  linarith only [l,mul_le_mul_of_nonneg_left v b.d0.le]

theorem moment_bounds (b : Box d k) (a : Tuned d k m) (hm : 1 ≤ m) :
    MomentBounds (exp (-d)) d m k := by
  have r := relations (exp_pos (-d)) (exp_lt_one_iff.mpr (neg_neg_of_pos b.d0)) hm k
    b.width_pos b.strength_pos
  exact r.bounds b (period (as_model b a))
end
end Sun.ColumnArc

/-! ## Existence of a suitable radius for all long columns -/

namespace Sun.ColumnArc
open Real Sun.Saddle Sun.Fixed Sun.Reflect Finset Set
noncomputable section

def target (m k : ℕ) (d : ℝ) := d * (mean (exp (-d)) k - m) - tune d k

lemma tune_cont {k : ℕ} (hk : 1 ≤ k) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun d => tune d k) (Icc a b) := by
  let s := Icc a b
  have h (z : ℝ) (hz : z∈s) : 0<z := ha.trans_le hz.1
  have c (j : ℕ) : ContinuousOn (fun d => ratio (d*ix j/2)) s := by
    unfold ratio
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    intro z hz
    exact (sinh_pos_iff.mpr (half_pos (mul_pos (h z hz) (ix_pos j)))).ne'
  unfold tune skew
  apply continuousOn_const.mul
  refine ContinuousOn.div ?_ (continuousOn_const.mul ?_) (fun z hz =>
    (mul_pos (by norm_num) (var_pos (h z hz) hk)).ne')
  · refine continuousOn_finsetSum _ fun j _ => ?_
    apply ContinuousOn.congr (continuousOn_const.mul (((c j).pow 3).mul
      (show ContinuousOn (fun d => cosh (d*ix j/2)) s by fun_prop))) (f:=fun d => 2*(ratio (d*ix j/2)^3*cosh (d*ix j/2)))
    exact fun z hz => atomPw2_eq (mul_pos (h z hz) (ix_pos j))
  refine continuousOn_finsetSum _ fun j _ => ?_
  exact ((c j).pow 2).congr (fun z hz => atom1_eq (mul_pos (h z hz) (ix_pos j)))

lemma target_cont (m : ℕ) {k : ℕ} (hk : 1 ≤ k) {a b : ℝ} (ha : 0<a) :
    ContinuousOn (target m k) (Icc a b) := by
  unfold target mean
  apply ContinuousOn.sub _ (tune_cont hk ha)
  apply continuousOn_id.mul
  apply ContinuousOn.sub _ continuousOn_const
  apply continuousOn_const.add
  refine continuousOn_finsetSum _ fun j _ => ?_
  unfold meanTerm
  apply ContinuousOn.div
  · fun_prop
  · fun_prop
  intro z hz
  exact (sub_pos.mpr (pow_lt_one₀ (exp_pos _).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos (ha.trans_le hz.1))) (Nat.succ_ne_zero j))).ne'

lemma target_lower {k m : ℕ} (hk : 48≤k) (hm : k ≤ m) {d : ℝ}
    (hd : 0 < d) (he : d * m ≤ 1) : 0 ≤ target m k d := by
  have a : (48:ℝ)≤k := by exact_mod_cast hk
  have b : d*k ≤ 1 := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) hd.le).trans he
  have u : d≤0.041 := by linarith only [mul_le_mul_of_nonneg_left a hd.le,b]
  have f := (cumulants hd u hk).2.1
  have p := var_pos hd (show 1≤k by omega)
  have w : tune d k ≤ 2.5 := by
    rw [tune,skew,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [p,f]
  have r (j : ℕ) (hj : j∈range k) : 1/2 ≤ atomPw 0 (d*ix j) := by
    have t : ix j ≤ k := by unfold ix;exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hj)
    apply le_trans _ (atom_mean (mul_pos hd (ix_pos j))).1
    linarith only [b,mul_le_mul_of_nonneg_left t hd.le]
  have v := sum_le_sum r
  rw [sum_const,card_range,nsmul_eq_mul] at v
  change k*(1/2:ℝ) ≤ scaleSum d k 0 at v
  rw [scale_mean hd] at v
  unfold target
  linarith only [a,v,w,he,show 0≤d*k by positivity]

theorem tuned_exists {k m : ℕ} (hk : 48 ≤ k) (hm : 1920 ≤ m) (hn : k+1024 ≤ m) :
    ∃ d, Box d k ∧ Tuned d k m := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0< m by omega)
  have h : 1≤k := by omega
  have r : 1/(m:ℝ) ≤ 0.04 :=
    (div_le_iff₀ mp).mpr (by linarith only [show (1920:ℝ)≤ m by exact_mod_cast hm])
  have p : 0<1/(m:ℝ) := by positivity
  have a : 0 ≤ target m k (1/m) := target_lower hk (by omega) p (by rw [one_div_mul_cancel mp.ne'])
  have b : target m k 0.04 ≤ 0 := by
    unfold target
    linarith only [mean_limit (by norm_num : (0:ℝ)<0.04) k,tune_min (by norm_num : (0:ℝ)<0.04) h,
      show (k:ℝ)+1024 ≤ m by exact_mod_cast hn]
  obtain ⟨d,hd,w⟩ := intermediate_value_Icc' r (target_cont m h p) (mem_Icc.mpr ⟨b,a⟩)
  have e : Tuned d k m := sub_eq_zero.mp w
  exact ⟨d,box_of_tuned (p.trans_le hd.1) hk hm hn e,e⟩
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.ArcDigits
noncomputable section
open Sun.Blend

structure Long (d : ℝ) (k m : ℕ) : Prop extends Box d k where
  tune_ok : Tuned d k m
  row : 1920 ≤ m
  room : k+1024 ≤ m
  bound : MomentBounds (exp (-d)) d m k
variable {d : ℝ} {m k : ℕ}

theorem long_exists (hk : 48 ≤ k) (hm : 1920 ≤ m) (hn : k+1024 ≤ m) :
    ∃ d, Long d k m := by
  obtain ⟨d,b,h⟩ := tuned_exists hk hm hn
  exact ⟨d,b,h,hm,hn,moment_bounds b h (by omega)⟩
namespace Long

lemma first (b : Long d k m) : 1≤k := le_trans (by decide) b.k48

lemma strict (b : Long d k m) : k < m := by have := b.room; omega

lemma limit (b : Long d k m) : exp (-d) < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos b.d0)

lemma wide (b : Long d k m) : 44 ≤ scaleSum d k 1 := (safe b.toBox).1

lemma shift_pos (b : Long d k m) : 0 < shift (exp (-d)) m k :=
  pos_of_mul_pos_left ((mul_pos (by norm_num) b.d0).trans_le b.bound.sl) b.pos.le

lemma small (b : Long d k m) : shift (exp (-d)) m k ≤ 0.00155 := by
  linarith only [mul_le_mul_of_nonneg_left b.wide b.shift_pos.le,b.bound.su,b.top]

lemma identity (b : Long d k m) :
    slope m k * (1-shift (exp (-d)) m k) = exp d := by
  rw [shift_slope (exp_pos _) b.limit b.first b.strict,exp_neg,one_div,inv_inv]

lemma growth (b : Long d k m) : 1+d ≤ slope m k := by
  have h : 0 < 1-shift (exp (-d)) m k := by linarith only [b.small]
  have p := pos_of_mul_pos_left (b.identity.symm ▸ exp_pos d : 0<slope m k *
    (1-shift (exp (-d)) m k)) h.le
  linarith only [b.identity,add_one_le_exp d,mul_pos p b.shift_pos]

lemma sx (b : Long d k m) : 1 ≤ slope m k := by linarith only [b.growth,b.d0]

lemma bend_eq (b : Long d k m) :
    curvature m k = slope m k^2 *
    (shift (exp (-d)) m k ^ 2 + (1-shift (exp (-d)) m k) * second (exp (-d)) m k) :=
  bend (exp_pos _) b.limit b.first b.strict

lemma bend_floor (b : Long d k m) : 0.769*width d k^2 ≤ curvature m k := by
  have q : 1 ≤ slope m k * exp d :=
    one_le_mul_of_one_le_of_one_le b.sx (one_le_exp_iff.mpr b.d0.le)
  have a : 0 ≤ second (exp (-d)) m k := le_trans (by positivity) b.bound.lo
  rw [b.bend_eq]
  rw [←b.identity] at q
  linarith only [b.bound.lo,mul_nonneg (sq_nonneg (slope m k))
    (sq_nonneg (shift (exp (-d)) m k)),mul_le_mul_of_nonneg_right q a]

lemma bend_pos (b : Long d k m) : 0 < curvature m k :=
  lt_of_lt_of_le (mul_pos (by norm_num) (pow_pos b.width_pos 2)) b.bend_floor
end Long
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.Blend
noncomputable section
variable {d : ℝ} {m k : ℕ}
namespace Long

lemma ratio_width (b : Long d k m) : width d k^2 * scaleSum d k 1 = d^2 := by
  rw [width,div_pow,b.axis_sq,div_mul_cancel₀ _ b.pos.ne']

lemma shift_sq (b : Long d k m) :
    shift (exp (-d)) m k ^ 2 ≤ 0.066 * width d k ^ 2 := by
  have h := pow_le_pow_left₀ (mul_nonneg b.shift_pos.le b.pos.le) b.bound.su 2
  apply le_of_mul_le_mul_right _ (pow_pos b.pos 2)
  rw [mul_pow (1.7:ℝ),←b.ratio_width] at h
  linarith only [h,mul_le_mul_of_nonneg_left b.wide (mul_nonneg (sq_nonneg (width d k)) b.pos.le),
    mul_nonneg (sq_nonneg (width d k)) b.pos.le]

lemma mass_ratio (b : Long d k m) :
    slope m k^2 * (shift (exp (-d)) m k^2 + relative (exp (-d)) m k)
      ≤ 1.246 * curvature m k := by
  have h : 0 ≤ second (exp (-d)) m k := le_trans (by positivity) b.bound.lo
  have c : shift (exp (-d)) m k^2 + relative (exp (-d)) m k ≤
      1.246*(shift (exp (-d)) m k^2+(1-shift (exp (-d)) m k)*second (exp (-d)) m k) := by
    linarith only [b.bound.ratio,sq_nonneg (shift (exp (-d)) m k),h,
      mul_le_mul_of_nonneg_right b.small h]
  rw [b.bend_eq]
  linarith only [mul_le_mul_of_nonneg_left c (sq_nonneg (slope m k))]
end Long
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.Blend
noncomputable section
variable {d : ℝ} {m k : ℕ}
namespace Long

lemma drift_near (b : Long d k m) :
    let h := shift (exp (-d)) m k
    let u := relative (exp (-d)) m k
    |drift m k| ≤ slope m k^2 * (h^2+u) * exp (-d)^k * ((k:ℝ)-1)*(1+k*h/2) := by
  intro h u
  have z := cap_control (exp_pos _) b.limit b.first b.strict
  have r : 0 ≤ h := b.shift_pos.le
  have p : 0 ≤ u := (le_trans (by positivity) b.bound.lo).trans b.bound.mid
  have a : 0 ≤ (k:ℝ)-1 := by linarith only [b.kmin]
  have l := z.1
  rw [abs_of_pos b.shift_pos] at l
  let s := slope m k^2 * exp (-d)^k * ((k:ℝ)-1)
  change |drift m k - s*h^2| ≤ s*u*(1+((k:ℝ)-2)*h/2) at l
  have pp : 0≤ s := by unfold s; positivity
  have j := abs_sub_le (drift m k) (s*h^2) 0
  rw [sub_zero,sub_zero,abs_of_nonneg (by positivity : 0≤ s*h^2)] at j
  have w : |drift m k| ≤ s*(h^2+u)*(1+k*h/2) := by
    linarith only [j,l,show 0 ≤ s*h^3*k by positivity,show 0 ≤ s*u*h by positivity]
  unfold s at w
  linarith only [w]

theorem drift_control (b : Long d k m) :
    |drift m k| ≤ 1.246 * curvature m k * ((k:ℝ)-1) * exp (-0.98*(k*d)) := by
  let h := shift (exp (-d)) m k
  have p : 0<h := b.shift_pos
  have y : 0 ≤ (k:ℝ)-1 := by linarith only [b.kmin]
  have c := b.d0
  have e : h/2 ≤ 0.02*d := by
    dsimp only [h]
    linarith only [mul_le_mul_of_nonneg_left b.wide b.shift_pos.le,b.bound.su,c]
  have v : 1+k*h/2 ≤ exp (0.02*(k*d)) := by
    linarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) k),
      Real.add_one_le_exp (0.02*(k*d))]
  have z := mul_le_mul b.mass_ratio v (by positivity) (mul_nonneg (by norm_num) b.bend_pos.le)
  have l := mul_le_mul_of_nonneg_right z
    (show 0 ≤ ((k:ℝ)-1)*exp (-d)^k by positivity)
  apply b.drift_near.trans
  rw [show exp (-0.98*(k*d))=exp (0.02*(k*d))*exp (-d)^k by
    rw [←exp_nat_mul,←exp_add];congr 1;ring]
  dsimp only [h] at l
  linarith only [l]
end Long
end
end Sun.ColumnArc

/-! ## Combining moments to compare the drift with the curvature -/

namespace Sun.ColumnArc
open Real Sun.Blend
noncomputable section
variable {d : ℝ} {m k : ℕ}

lemma Period.together {I U J Q : ℝ} (p : Period I U J Q) :
    U^2 ≤ 1.475*I*J := by
  have a : 0 ≤ J := by linarith only [p.ulo,p.gap]
  have e := mul_nonneg (sub_nonneg.mpr p.ulo) (sub_nonneg.mpr p.uhi)
  linarith only [e,p.uhi,p.gap,mul_le_mul_of_nonneg_right p.ilo a]

lemma Relations.refine {I U J Q q w t : ℝ}
    (r : Relations q w t m k I U J Q) (h : 0<w) (p : Period I U J Q) :
    relative q m k ^ 2 ≤ 1.475 * w^2 * second q m k := by
  obtain ⟨u,j,_⟩ := r.ratios h p.positive
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos p.positive)
  rw [← mul_pow,u]
  linarith only [mul_le_mul_of_nonneg_left p.together (sq_nonneg (w^2)),
    congrArg (fun x => w^2*I*x) j]

lemma Long.refine (b : Long d k m) :
    let q := exp (-d)
    relative q m k ^ 2 ≤ 1.48*width d k ^ 2*((1-shift q m k)*second q m k) := by
  let r := relations (exp_pos (-d)) b.limit (by have := b.row;omega : 1 ≤ m) k
    b.width_pos b.strength_pos
  have h := r.refine b.width_pos (period (as_model b.toBox b.tune_ok))
  have j := (le_trans (by positivity) b.bound.lo)
  dsimp only
  linarith only [h,mul_le_mul_of_nonneg_right b.small (mul_nonneg
    (sq_nonneg (width d k)) j),mul_nonneg (sq_nonneg (width d k)) j]

lemma paired {a v u A : ℝ} (p : 0<v) (h : 0≤a) (e : u^2 ≤ A*v) :
    (a+u)^2 ≤ (a+A)*(a+v) := by
  have t : 2*u≤A+v := by
    apply le_of_mul_le_mul_left _ p
    linarith only [e,sq_nonneg (v-u)]
  linarith only [e,mul_le_mul_of_nonneg_left t h]

theorem Long.joint (b : Long d k m) :
    let q := exp (-d)
    slope m k^2 * (shift q m k ^ 2 + relative q m k)^2 ≤
      1.55*width d k ^ 2 * curvature m k := by
  have j := (mul_pos (by norm_num : (0:ℝ)<0.769)
    (pow_pos b.width_pos 2)).trans_le b.bound.lo
  have p := mul_pos (show 0<1-shift (exp (-d)) m k by linarith only [b.small]) j
  have r := paired p (sq_nonneg (shift (exp (-d)) m k)) b.refine
  dsimp only
  rw [b.bend_eq,mul_left_comm (1.55*_)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply r.trans
  apply mul_le_mul_of_nonneg_right _ (add_nonneg (sq_nonneg _) p.le)
  linarith only [b.shift_sq,sq_nonneg (width d k)]
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.Blend
noncomputable section
variable {d : ℝ} {m k : ℕ}

def demand (s B : ℝ) := B+0.85*s

def supply (s B : ℝ) := B-1.7*s-0.617*s^2

def penalty (s B : ℝ) := 1.55*(demand s B / supply s B)^2
namespace Long
variable (b : Long d k m)
include b

lemma pay :
    let B := scaleSum d k 1
    let q := exp (-d)
    slope m k * q^k * supply (k*d) B ≤ price m k * B := by
  intro B q
  have z := (abs_le.mp (cap_control (exp_pos _) b.limit b.first b.strict).2).1
  have p : 0 ≤ relative q m k := (le_trans (by positivity) b.bound.lo).trans b.bound.mid
  have t : relative q m k * B ≤ 1.233*d^2 := by
    rw [←b.ratio_width]
    exact (mul_le_mul_of_nonneg_right b.bound.hi b.pos.le).trans_eq (by ring)
  have u : 0 < slope m k := lt_of_lt_of_le (by norm_num) b.sx
  have a : 0 ≤ slope m k*q^k*k := by unfold q;positivity
  have w : 0 ≤ B := b.pos.le
  have g : 0 ≤ slope m k*q^k*k*k := mul_nonneg a (Nat.cast_nonneg _)
  have e := mul_le_mul_of_nonneg_left t g
  have f := mul_le_mul_of_nonneg_left b.bound.su a
  unfold supply B q at *
  linarith only [e,f,mul_le_mul_of_nonneg_right z w,
    mul_nonneg (mul_nonneg a p) w,mul_nonneg g (sq_nonneg d)]

lemma collect :
    let B := scaleSum d k 1
    let q := exp (-d)
    let h := shift q m k
    let R := h^2+relative q m k
    |drift m k| * B ≤ slope m k^2 * R * q^k * ((k:ℝ)-1) * demand (k*d) B := by
  intro B q h R
  have p : 0 ≤ relative q m k := (le_trans (by positivity) b.bound.lo).trans b.bound.mid
  have a : 0 ≤ (k:ℝ)-1 := by linarith only [b.kmin]
  have e : (1+k*h/2)*B ≤ demand (k*d) B := by
    unfold demand B h q
    linarith only [mul_le_mul_of_nonneg_left b.bound.su (Nat.cast_nonneg k (α:=ℝ))]
  apply (mul_le_mul_of_nonneg_right b.drift_near b.pos.le).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left e (by unfold q at p; positivity)
end Long
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.Blend
noncomputable section
variable {d : ℝ} {m k : ℕ}

def stakes (d : ℝ) (k : ℕ) := ((k:ℝ)-1)^2 * width d k ^ 2

lemma dominate {A B D P R X Y : ℝ} (h : 0 < B) (q : 0 < X) (v : 0 < D)
    (c : X*D ≤ P*B) (g : |P*Y| * B ≤ X*R*A) :
    |Y| ≤ R*(A/D) := by
  rw [←mul_div_assoc,le_div_iff₀ v]
  apply le_of_mul_le_mul_left _ q
  have t := mul_le_mul_of_nonneg_right c (abs_nonneg Y)
  have p : 0 < P := pos_of_mul_pos_left ((mul_pos q v).trans_le c) h.le
  rw [abs_mul,abs_of_pos p] at g
  linarith only [g,t]
namespace Long
variable (b : Long d k m)
include b

lemma stakes_pos : 0 < stakes d k := by
  have p : 0 < (k:ℝ)-1 := by linarith only [b.kmin]
  have q := b.width_pos
  unfold stakes
  positivity

lemma change_sq {n : ℕ} (a : m=n+2*k) (h : 0 < supply (k*d) (scaleSum d k 1)) :
    (rate k n - slope m k)^2 ≤ curvature m k * (stakes d k *
      penalty (k*d) (scaleSum d k 1)) := by
  let R := shift (exp (-d)) m k ^ 2 + relative (exp (-d)) m k
  let W := demand (k*d) (scaleSum d k 1) / supply (k*d) (scaleSum d k 1)
  have p : 0 < slope m k := lt_of_lt_of_le (by norm_num) b.sx
  have z := b.collect
  dsimp only at z
  rw [drift_rate b.first (by omega),show m-2*k=n by omega] at z
  have e : |rate k n - slope m k| ≤ slope m k * R * ((k:ℝ)-1) * W := by
    apply dominate b.pos (by positivity) h b.pay
    exact z.trans_eq (by unfold R; ring)
  have t := pow_le_pow_left₀ (abs_nonneg _) e 2
  rw [sq_abs] at t
  have v := mul_le_mul_of_nonneg_right b.joint (sq_nonneg (((k:ℝ)-1)*W))
  apply t.trans
  change slope m k ^ 2 * R ^ 2 * _ ≤ _ at v
  change _ ≤ curvature m k * (stakes d k * (1.55 * W^2))
  unfold stakes
  linarith only [v]
end Long
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.Blend
noncomputable section
variable {d : ℝ} {m k : ℕ}

lemma previous {q : ℝ} (hq : 0<q) (hu : q<1) (hk : 1≤k) (a : k+2 ≤ m) :
    let A := 1-shift q m k
    let B := moment0 q (m-2) k / moment0 q m k
    let x := slope m k
    let y := slope (m-1) k
    y * B = x * A^2 ∧ 1-2*shift q m k - relative q m k ≤ B := by
  have p := pos hq hu hk (show k ≤ m by omega)
  have r := pos hq hu hk (show k ≤ m-1 by omega)
  have i := shift_slope hq hu hk (show k < m by omega)
  have j := shift_slope hq hu hk (show k < m-1 by omega)
  have e := i.trans j.symm
  simp only [shift,sub_sub_cancel, Nat.sub_sub,one_add_one_eq_two] at e
  constructor
  · dsimp only [shift]
    rw [sub_sub_cancel]
    field_simp at e ⊢
    exact e.symm
  have t := (abs_le.mp (moment2_abs hq hu (m-1) k)).2
  have f := difference hq hu (m-2) k
  rw [show m-2+1=m-1 by omega,show m-2+2=m by omega] at f
  dsimp only [shift,relative]
  field_simp
  linarith only [t,f]
namespace Long
variable (b : Long d k m)
include b

lemma speed : slope m k ≤ 1.05 := by
  have a : 0.96 ≤ exp (-d) := by linarith only [b.top,add_one_le_exp (-d)]
  have t := mul_le_mul a (show 0.998 ≤ 1-shift (exp (-d)) m k by
    linarith only [b.small]) (by norm_num) (exp_pos _).le
  have x : 0 < slope m k := lt_of_lt_of_le (by norm_num) b.sx
  have e := congrArg (exp (-d) * ·) b.identity
  rw [←exp_add,neg_add_cancel,exp_zero] at e
  linarith only [e,mul_le_mul_of_nonneg_left t x.le,x]

lemma thin : width d k ^ 2 ≤ 0.00004 := by
  linarith only [mul_le_mul_of_nonneg_left b.wide (sq_nonneg (width d k)),
    b.ratio_width,pow_le_pow_left₀ b.d0.le b.top 2]
end Long
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.Blend
noncomputable section
variable {d : ℝ} {m k : ℕ}
namespace Long
variable (b : Long d k m)
include b

theorem last_cost : delta k (m-k-2) ≤ 1.5*width d k ^ 2 := by
  let q := exp (-d)
  have r := b.room
  obtain ⟨a,c⟩ := previous (exp_pos _) b.limit b.first (by omega : k+2 ≤ m)
  have f := b.bound.hi
  have g : 0.99 ≤ moment0 q (m-2) k / moment0 q m k := by
    unfold q
    linarith only [f,b.thin,c,b.small]
  have p := lt_of_lt_of_le (by norm_num : (0:ℝ)<0.99) g
  have x : 0 ≤ slope m k := (le_trans (by norm_num) b.sx)
  have e : (1-shift q m k)^2 - moment0 q (m-2) k / moment0 q m k ≤
      1.30*width d k ^ 2 := by
    unfold q
    linarith only [c,f,b.shift_sq,sq_nonneg (width d k)]
  rw [delta,show m-k-2+1=m-k-1 by omega,←slope_rate b.strict,
    show m-k-2=m-1-k-1 by omega,←slope_rate (by omega : k < m-1)]
  apply le_of_mul_le_mul_right _ p
  have t := mul_le_mul_of_nonneg_left e x
  unfold q at *
  linarith only [a,t,mul_le_mul_of_nonneg_left g (sq_nonneg (width d k)),
    mul_le_mul_of_nonneg_right b.speed (sq_nonneg (width d k)),sq_nonneg (width d k)]

lemma final_step : delta k (m-k-2) ≤ 0.001 * stakes d k := by
  have h : 2209 ≤ ((k:ℝ)-1)^2 := by
    linarith only [sq_nonneg ((k:ℝ)-48),b.kmin]
  unfold stakes
  linarith only [b.last_cost,mul_le_mul_of_nonneg_right h (sq_nonneg (width d k)),
    sq_nonneg (width d k)]

lemma speed_near : rate k (m-k-2)-1 ≤ 1.2*(slope m k-1) := by
  have h : 44*width d k ^ 2 ≤ 0.04*d := by
    linarith only [b.ratio_width,mul_le_mul_of_nonneg_left b.wide (sq_nonneg (width d k)),
      mul_le_mul_of_nonneg_right b.top b.d0.le]
  have e := b.last_cost
  have r := b.room
  rw [delta,show m-k-2+1=m-k-1 by omega,←slope_rate b.strict] at e
  linarith only [h,b.d0,b.growth,e]
end Long
end
end Sun.ColumnArc

/-! ## Difference operators and exact finite recurrences -/

namespace Sun
open OMA.S_mo_479342
namespace Mixed

abbrev Seq := ℕ → ℤ

def jump (s : ℕ) (f : Seq) : Seq := fun n => f (n+s) - f n

def diffs : List ℕ → Seq → Seq
  | [], f => f
  | s::L, f => diffs L (jump s f)

def Kills (L : List ℕ) (f : Seq) : Prop := ∀ n, diffs L f n = 0

lemma diffsAdd (L : List ℕ) (f g : Seq) (n : ℕ) :
    diffs L (f+g) n = diffs L f n + diffs L g n := by
  induction L generalizing f g with
  | nil => rfl
  | cons s l ih =>
    have e : jump s (f+g) = jump s f + jump s g := by
      ext x
      simp only [jump, Pi.add_apply]
      ring
    simp only [diffs,e,ih]

lemma diffsSub (L : List ℕ) (f g : Seq) (n : ℕ) :
    diffs L (f-g) n = diffs L f n - diffs L g n := by
  induction L generalizing f g with
  | nil => rfl
  | cons s l ih =>
    have e : jump s (f-g) = jump s f - jump s g := by
      ext x
      simp only [jump, Pi.sub_apply]
      ring
    simp only [diffs,e,ih]

lemma Kills.zero (L : List ℕ) : Kills L 0 := by
  intro n
  have h := diffsSub L 0 0 n
  simpa only [sub_self] using h

lemma Kills.add {L : List ℕ} {f g : Seq} (hf : Kills L f) (hg : Kills L g) :
    Kills L (f+g) := by
  intro n
  rw [diffsAdd,hf n,hg n,add_zero]

lemma Kills.sub {L : List ℕ} {f g : Seq} (hf : Kills L f) (hg : Kills L g) :
    Kills L (f-g) := by
  intro n
  rw [diffsSub,hf n,hg n,sub_self]

def state (i j u v : ℕ) : Seq := fun n =>
  (pnk (2*n+u+1) i : ℤ) * pnk (2*n+v+1) j

def Block (L : List ℕ) (i j : ℕ) := ∀ u v, Kills L (state i j u v)

lemma Block.swap {L : List ℕ} {i j : ℕ} (h : Block L i j) : Block L j i := by
  intro u v
  have e : state j i u v = state i j v u := by ext n; exact mul_comm _ _
  rw [e]
  exact h v u

lemma Block.shift {L : List ℕ} {i j : ℕ} (h : Block L i j) (s : ℕ) :
    Block (s::L) i j := by
  intro u v
  change Kills L (jump s (state i j u v))
  have e : jump s (state i j u v) = state i j (u+2*s) (v+2*s) - state i j u v := by
    ext n
    simp only [jump,state,Pi.sub_apply]
    rw [show 2*(n+s)+u+1=2*n+(u+2*s)+1 by omega,
        show 2*(n+s)+v+1=2*n+(v+2*s)+1 by omega]
  rw [e]
  exact (h _ _).sub (h _ _)

lemma lowerFirst {L : List ℕ} {i j : ℕ} (h : Block L i j) (u v a : ℕ) :
    Kills L (state (i+1) j (u+(i+1)*a) v - state (i+1) j u v) := by
  induction a with
  | zero => rw [mul_zero, add_zero, sub_self]; exact Kills.zero _
  | succ a ih =>
    have e : state (i+1) j (u+(i+1)*(a+1)) v - state (i+1) j u v =
        (state (i+1) j (u+(i+1)*a) v - state (i+1) j u v) +
        state i j (u+(i+1)*a+i) v := by
      ext n
      simp only [state,Pi.sub_apply,Pi.add_apply]
      rw [show 2*n+(u+(i+1)*(a+1))+1=2*n+(u+(i+1)*a)+1+i+1 by ring,
        splitParts (2*n+(u+(i+1)*a)+1) i,
        show 2*n+(u+(i+1)*a)+1+i=2*n+(u+(i+1)*a+i)+1 by omega,Int.natCast_add]
      ring
    rw [e]
    exact ih.add (h _ _)

lemma lowerSecond {L : List ℕ} {i j : ℕ} (h : Block L i j) (u v a : ℕ) :
    Kills L (state i (j+1) u (v+(j+1)*a) - state i (j+1) u v) := by
  have e (w : ℕ) : state i (j+1) u w = state (j+1) i w u := by ext n; exact mul_comm _ _
  rw [e,e]
  exact lowerFirst h.swap _ _ _

lemma lowerBoth {L : List ℕ} {i j s : ℕ}
    (h₁ : Block L i (j+1)) (h₂ : Block L (i+1) j)
    (hi : i+1 ∣ 2*s) (hj : j+1 ∣ 2*s) : Block (s::L) (i+1) (j+1) := by
  intro u v
  obtain ⟨a,ha⟩ := hi
  obtain ⟨b,hb⟩ := hj
  change Kills L (jump s (state (i+1) (j+1) u v))
  have e : jump s (state (i+1) (j+1) u v) =
      (state (i+1) (j+1) (u+(i+1)*a) (v+2*s) - state (i+1) (j+1) u (v+2*s)) +
      (state (i+1) (j+1) u (v+(j+1)*b) - state (i+1) (j+1) u v) := by
    ext n
    rw [← ha,← hb]
    simp only [jump,state,Pi.sub_apply,Pi.add_apply]
    rw [show 2*(n+s)+u+1=2*n+(u+2*s)+1 by omega,
        show 2*(n+s)+v+1=2*n+(v+2*s)+1 by omega]
    ring
  rw [e]
  exact (lowerFirst h₁ _ _ _).add (lowerSecond h₂ _ _ _)

def eliminates : List ℕ → ℕ → ℕ → Bool
  | [], i, j => i == 0 || j == 0
  | s::L, i, j =>
    if i == 0 || j == 0 then true else
    if 2*s % i == 0 && 2*s % j == 0 then
      eliminates L (i-1) j && eliminates L i (j-1)
    else eliminates L i j

lemma elimBlock (L : List ℕ) (i j : ℕ) (h : eliminates L i j = true) :
    Block L i j := by
  induction L generalizing i j with
  | nil =>
    simp only [eliminates, Bool.or_eq_true, beq_iff_eq] at h
    intro u v
    rcases h with rfl|rfl <;> simp [state,lengthZero,Kills,diffs]
  | cons s L ih =>
    cases i with
    | zero =>
      intro u v
      rw [show state 0 j u v = 0 by ext n; simp [state,lengthZero]]
      exact Kills.zero _
    | succ i =>
      cases j with
      | zero =>
        intro u v
        rw [show state (i+1) 0 u v = 0 by ext n; simp [state,lengthZero]]
        exact Kills.zero _
      | succ j =>
        simp only [eliminates, Nat.succ_ne_zero, beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true,
          Nat.add_sub_cancel, or_self, if_false] at h
        split at h
        · rename_i hv
          rw [Bool.and_eq_true] at h
          exact lowerBoth (ih _ _ h.1) (ih _ _ h.2)
            (Nat.dvd_of_mod_eq_zero hv.1) (Nat.dvd_of_mod_eq_zero hv.2)
        · exact (ih _ _ h).shift _
end Mixed
end Sun

namespace Sun
open OMA.S_mo_479342

lemma capMonotone {k : ℕ} (hk : 1 ≤ k) : Monotone (cap k) :=
  monotone_nat_of_le_succ (fun b => capMono k b hk)

def mass (k n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => mass k n j +
      if j+1 ≤ n then (j+1) * cap k (n-(j+1)) else 0

lemma massMono (k n : ℕ) : Monotone (mass k n) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [mass]
  omega

lemma massSplit (k n j : ℕ) (hn : k+1 ≤ n) :
    mass (k+1) n j = mass k n j + mass (k+1) (n-(k+1)) j := by
  induction j with
  | zero => simp [mass]
  | succ j ih =>
    simp only [mass, ih]
    by_cases h : j+1 ≤ n-(k+1)
    · rw [if_pos h, if_pos (show j+1 ≤ n by omega), if_pos (show j+1 ≤ n by omega),
           capStep k (n-(j+1)), if_pos (by omega),
           show n-(j+1)-(k+1)=n-(k+1)-(j+1) by omega]
      ring
    · rw [if_neg h, capStep k (n-(j+1)), if_neg (show ¬ k+1 ≤ n-(j+1) by omega), add_zero]
      omega

lemma massFlat (k n j : ℕ) (hn : n < k+1) :
    mass (k+1) n j = mass k n j := by
  induction j with
  | zero => simp [mass]
  | succ j ih =>
    simp only [mass, ih]
    rw [capStep k (n-(j+1)), if_neg (show ¬ k+1 ≤ n-(j+1) by omega), add_zero]

lemma massBound (k n : ℕ) : mass k n k ≤ n * cap k n := by
  induction k generalizing n with
  | zero => simp [mass]
  | succ k ih =>
    induction n using Nat.strong_induction_on with
    | h n ih' =>
      rw [mass,capStep k n]
      by_cases h : k+1 ≤ n
      · rw [if_pos h,if_pos h,massSplit k n k h]
        have hx := (massMono (k+1) (n-(k+1)) (Nat.le_succ k)).trans (ih' (n-(k+1)) (by omega))
        have he : (n-(k+1)) * cap (k+1) (n-(k+1)) +
            (k+1)*cap (k+1) (n-(k+1)) = n*cap (k+1) (n-(k+1)) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel h]
        rw [Nat.mul_add]
        have hy := ih n
        omega
      · rw [if_neg h, if_neg h, add_zero, add_zero, massFlat k n k (by omega)]
        exact ih n
end Sun

namespace Sun
open OMA.S_mo_479342

def parts (n : ℕ) := cap n n

lemma capFull {k n : ℕ} (hk : n ≤ k) : cap k n = parts n := by
  induction k with
  | zero => rw [show n=0 by omega]; rfl
  | succ k ih =>
    by_cases e : n=k+1
    · rw [e]; rfl
    · rw [capStep k n, if_neg (by omega), add_zero, ih (by omega)]

lemma capExp (k n : ℕ) : cap k n ≤ 2^n ∧
    (0 < n → k ≤ n → cap k n + 2^(n-k) ≤ 2^n) := by
  induction k generalizing n with
  | zero =>
    cases n <;> simp
  | succ k ih =>
    induction n using Nat.strong_induction_on with
    | h n hh =>
      by_cases h : k+1 ≤ n
      · have hx := (ih n).2 (by omega) (by omega)
        have hy := (hh (n-(k+1)) (by omega)).1
        rw [show n-k = n-(k+1)+1 by omega, pow_succ] at hx
        rw [capStep k n, if_pos h]
        omega
      · rw [capStep k n, if_neg h, add_zero]
        exact ⟨(ih n).1, by omega⟩

def rowInt (B k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => rowInt B k n + B^n * cap k n

lemma rowShort (B k n N : ℕ) (hn : n ≤ N) :
    rowInt B k N ≡ rowInt B k n [MOD B^n] := by
  induction N with
  | zero => rw [show n=0 by omega]
  | succ N ih =>
    by_cases h : n=N+1
    · rw [h]
    · have hz : B^N * cap k N ≡ 0 [MOD B^n] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow B (by omega)) _)
      rw [rowInt]
      simpa only [Nat.add_zero] using (ih (by omega)).add hz

lemma rowBound (B k N : ℕ) (hB : 2^N < B) : rowInt B k N < B^N := by
  induction N with
  | zero => simp [rowInt]
  | succ n ih =>
    have hl : 2^n < B := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)) hB
    have hx := ih hl
    have hy : cap k n + 1 ≤ B := lt_of_le_of_lt (capExp k n).1 hl
    rw [rowInt,pow_succ]
    have hz := Nat.mul_le_mul_left (B^n) hy
    rw [Nat.mul_add, Nat.mul_one] at hz
    omega

lemma rowSplit (B k N : ℕ) :
    rowInt B (k+1) N = rowInt B k N + B^(k+1) * rowInt B (k+1) (N-(k+1)) := by
  induction N with
  | zero => simp [rowInt]
  | succ n ih =>
    rw [rowInt, rowInt, ih, capStep]
    by_cases h : k+1 ≤ n
    · rw [if_pos h, show n+1-(k+1)=n-(k+1)+1 by omega,
          rowInt, Nat.mul_add (B^(k+1)), ← mul_assoc,
          ← pow_add, Nat.add_sub_of_le h]
      ring
    · rw [if_neg h,show n-(k+1)=0 by omega,show n+1-(k+1)=0 by omega]
      simp [rowInt]

lemma rowStep (B k N : ℕ) : rowInt B (k+1) N ≡
    rowInt B k N + B^(k+1)*rowInt B (k+1) N [MOD B^N] := by
  have e := (rowShort B (k+1) (N-(k+1)) N (by omega)).symm.mul_left' (B^(k+1))
  rw [← pow_add] at e
  have f := (Nat.ModEq.of_dvd (pow_dvd_pow B (show N ≤ k+1+(N-(k+1)) by omega)) e).add_left (rowInt B k N)
  rwa [← rowSplit] at f

lemma geomLift (x y v m : ℕ) (hx : x ≡ y+v*x [MOD m]) (t : ℕ) :
    x ≡ y * (∑ i ∈ Finset.range t, v^i) + v^t * x [MOD m] := by
  induction t with
  | zero => simp; exact Nat.ModEq.rfl
  | succ t ih =>
    have f := (hx.mul_left (v^t)).add_left (y * (∑ i ∈ Finset.range t, v^i))
    rw [Finset.sum_range_succ,pow_succ]
    convert ih.trans f using 1
    ring

def packed (B M : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 =>
      let z := B^(k+1)
      packed B M k * ((z^(M/(k+1)+1)-1)/(z-1)) % B^(M+1)

lemma rowZero (B M : ℕ) : rowInt B 0 (M+1) = 1 := by
  induction M with
  | zero => simp [rowInt]
  | succ M ih => rw [rowInt,ih]; simp

lemma packCorrect (B M k : ℕ) (hB : 2 ≤ B) :
    packed B M k ≡ rowInt B k (M+1) [MOD B^(M+1)] := by
  induction k with
  | zero => rw [packed,rowZero]
  | succ k ih =>
    have h := geomLift _ _ _ _ (rowStep B k (M+1)) (M/(k+1)+1)
    have hpow : 2 ≤ B^(k+1) := hB.trans (Nat.le_self_pow (by omega) _)
    rw [Nat.geomSum_eq hpow, ← pow_mul] at h
    have hx := Nat.lt_mul_div_succ M (Nat.succ_pos k)
    have hm : B^((k+1)*(M/(k+1)+1))*rowInt B (k+1) (M+1) ≡ 0 [MOD B^(M+1)] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow B hx) _)
    have hf := h.trans (hm.add_left _)
    rw [Nat.add_zero,pow_mul] at hf
    rw [packed]
    exact ((Nat.mod_modEq _ _).trans (ih.mul_right _)).trans hf.symm

def digit (B v n : ℕ) := v / B^n % B

theorem digitPacked (B M k n : ℕ) (hB : 2^(M+1) < B) (hn : n ≤ M) :
    digit B (packed B M k) n = cap k n := by
  have hb : 2 ≤ B := by
    have := Nat.one_le_pow (M+1) 2 (by omega)
    omega
  have hs := (Nat.ModEq.of_dvd (pow_dvd_pow B (Nat.succ_le_succ hn)) (packCorrect B M k hb)).trans
    (rowShort B k (n+1) (M+1) (by omega))
  have ht : 2^(n+1) < B := lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ hn)) hB
  change packed B M k % B^(n+1) = rowInt B k (n+1) % B^(n+1) at hs
  rw [Nat.mod_eq_of_lt (rowBound B k (n+1) ht)] at hs
  rw [digit, ← Nat.mod_mul_right_div_self, ← pow_succ, hs, rowInt,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (rowBound B k n
        (lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (Nat.le_succ n)) ht)), zero_add]
end Sun

namespace Sun

def allBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => allBelow p i && p i

lemma addUpEq (f : ℕ → ℕ) (n : ℕ) : addUp f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [addUp]
  | succ i ih => rw [addUp,ih,Finset.sum_range_succ]

lemma allBelowEq (p : ℕ → Bool) (n : ℕ) (h : allBelow p n = true) (i : ℕ) (hi : i < n) :
    p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allBelow,Bool.and_eq_true] at h
    by_cases a : i=n
    · exact a.symm ▸ h.2
    · exact ih h.1 (by omega)

def lookupP (n : ℕ) := digit (2^330) (packed (2^330) 324 324) n

lemma lookupPEq (n : ℕ) (h : n ≤ 324) : lookupP n = parts n := by
  rw [lookupP,digitPacked _ _ _ _ (Nat.pow_lt_pow_right (by decide) (by decide)) h, capFull h]

def offset (c : ℕ) := (2*c-2)/3+1
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem midChecked :
    allBelow (fun i => decide (2 * addUp lookupP (offset (i+23)) ≤ lookupP (i+23))) 301 = true := by
  decide +kernel

theorem demandMid (c : ℕ) (hc : 23 ≤ c) (hc' : c < 324) :
    2 * ∑ a ∈ Finset.range (offset c), parts a ≤ parts c := by
  have h := allBelowEq _ _ midChecked (c-23) (by omega)
  simp only [Nat.sub_add_cancel hc,decide_eq_true_eq, addUpEq] at h
  rw [lookupPEq c (by omega)] at h
  have e : ∑ a ∈ Finset.range (offset c), lookupP a =
      ∑ a ∈ Finset.range (offset c), parts a := by
    apply Finset.sum_congr rfl
    intro a ha
    have := Finset.mem_range.mp ha
    unfold offset at this
    apply lookupPEq
    omega
  rwa [e] at h
end Sun

/-! ## Certifying the first degrees by finite differences -/

namespace Sun.Mixed
open OMA.S_mo_479342

def delta (i : ℕ) : Seq := fun n =>
  ∑ j ∈ Finset.range (i+1), (state (j+1) (i-j+1) 1 1 n - state (j+1) (i-j+1) 0 2 n)

lemma deltaEq (i n : ℕ) : delta i n =
    (pPoly (2*(n+1)) ^ 2 - pPoly (2*(n+1)-1) * pPoly (2*(n+1)+1)).coeff i := by
  rw [Polynomial.coeff_sub,sq,Polynomial.coeff_mul,Polynomial.coeff_mul,
     ← Finset.sum_sub_distrib, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold delta
  apply Finset.sum_congr rfl
  intro j _
  simp only [coeffExact,state,add_zero,show 2*(n+1)=2*n+1+1 by omega,
    Nat.add_sub_cancel,show 2*n+1+1+1=2*n+2+1 by omega]

lemma killSum (L : List ℕ) (f : ℕ → Seq) (m : ℕ) (h : ∀ j < m, Kills L (f j)) :
    Kills L (fun n => ∑ j ∈ Finset.range m, f j n) := by
  induction m with
  | zero => simp only [Finset.range_zero,Finset.sum_empty]; exact Kills.zero _
  | succ m ih =>
    have e : (fun n => ∑ j ∈ Finset.range (m+1), f j n) =
        (fun n => ∑ j ∈ Finset.range m, f j n) + f m := by
      ext n
      rw [Finset.sum_range_succ]; rfl
    rw [e]
    exact (ih fun j hj => h j (by omega)).add (h _ (by omega))

def covers (i : ℕ) (L : List ℕ) : Bool :=
  allBelow (fun j => eliminates L (j+1) (i-j+1)) (i+1)

lemma killDelta (L : List ℕ) (i : ℕ) (h : covers i L = true) : Kills L (delta i) := by
  let f := fun j => state (j+1) (i-j+1) 1 1 - state (j+1) (i-j+1) 0 2
  apply killSum L f (i+1)
  intro j hj
  have e := elimBlock L _ _ (allBelowEq _ _ h j hj)
  exact (e 1 1).sub (e 0 2)

def initial : List ℕ → Seq → Bool
  | [], _ => true
  | s::L, f => decide (0<s) && allBelow (fun n => decide (0 ≤ f n)) s && initial L (jump s f)

lemma positive (L : List ℕ) (f : Seq) (hz : Kills L f) (h : initial L f = true) :
    ∀ n, 0 ≤ f n := by
  induction L generalizing f with
  | nil =>
    intro n
    exact le_of_eq (hz n).symm
  | cons s L ih =>
    rw [initial,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    have hd := ih (jump s f) hz h.2
    have hs := h.1.1
    intro n
    induction n using Nat.strong_induction_on with
    | h n hh =>
      by_cases he : n < s
      · exact of_decide_eq_true (allBelowEq _ _ h.1.2 n he)
      · have hn := hh (n-s) (by omega)
        have hu := hd (n-s)
        rw [jump, Nat.sub_add_cancel (by omega)] at hu
        omega
end Sun.Mixed

namespace Sun.Mixed
open OMA.S_mo_479342

def canon {α : Sort u} (a : ℕ) (f : ℕ → α) : α :=
  match a with
  | 0 => f 0
  | n+1 => f (n+1)

@[simp] lemma canonEq {α : Sort u} (a : ℕ) (f : ℕ → α) : canon a f = f a := by cases a <;> rfl

def strideSum (f : ℕ → ℕ) (a r : ℕ) : ℕ → ℕ
  | 0 => f r
  | q+1 => strideSum f a r q + f (r+a*(q+1))

def bySize : ℕ → ℕ → ℕ
  | 0, n => if n=0 then 1 else 0
  | k+1, n => canon (n%(k+1)) (fun r => strideSum (bySize k) (k+1) r (n/(k+1)))

lemma sizeCorrect (k n : ℕ) : bySize k n = cap k n := by
  induction k generalizing n with
  | zero => rw [bySize,capZero]
  | succ k ih =>
    have h (r q : ℕ) (hr : r<k+1) :
        strideSum (bySize k) (k+1) r q = cap (k+1) (r+(k+1)*q) := by
      induction q with
      | zero => rw [strideSum,ih,mul_zero,add_zero,capStep k r,if_neg (by omega),add_zero]
      | succ q hh =>
        rw [strideSum,ih,hh,capStep k (r+(k+1)*(q+1)),mul_add,mul_one,if_pos (by omega),
          show r+((k+1)*q+(k+1))-(k+1)=r+(k+1)*q by omega,add_comm]
    rw [bySize,canonEq,h _ _ (Nat.mod_lt _ (by omega)), Nat.mod_add_div]

def countParts (k m : ℕ) : ℕ :=
  if k ≤ m then canon k (fun j => canon (m-k) (bySize j)) else 0

theorem countCorrect (k m : ℕ) : countParts k m = pnk m k := by
  unfold countParts
  split
  · rename_i h
    rw [canonEq,canonEq,sizeCorrect,cap,Nat.sub_add_cancel h]
  · rw [pnkZero m k (by omega)]
end Sun.Mixed

namespace Sun.Mixed
open OMA.S_mo_479342

def fastConv (i u v n : ℕ) : ℕ :=
  addUp (fun j => countParts (j+1) (2*n+u+1) * countParts (i-j+1) (2*n+v+1)) (i+1)

def direct (i : ℕ) : Seq :=
  fun n => canon n (fun t => (fastConv i 1 1 t : ℤ) - (fastConv i 0 2 t : ℤ))

lemma directEq (i : ℕ) : direct i = delta i := by
  ext n
  simp only [direct,canonEq, fastConv,addUpEq, countCorrect,Nat.cast_sum, Nat.cast_mul,
    delta,Finset.sum_sub_distrib,state]

def verified (i : ℕ) (L : List ℕ) : Bool := covers i L && initial L (direct i)

theorem degree (i : ℕ) (L : List ℕ) (hc : verified i L = true)
    (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ (pPoly (2*n) ^ 2 - pPoly (2*n-1) * pPoly (2*n+1)).coeff i := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [verified,Bool.and_eq_true,directEq] at hc
  rw [← deltaEq]
  exact positive L _ (killDelta _ _ hc.1) hc.2 t
end Sun.Mixed

namespace Sun.Centered
open Mixed

def z (k : ℕ) : ℕ → ℤ → ℤ
  | 0, n => if 0 ≤ n then (cap k n.toNat : ℤ) else 0
  | r+1, n => z k r n - z k r (n-1)

lemma z_neg (k r : ℕ) (x : ℤ) (hx : x < 0) : z k r x = 0 := by
  induction r generalizing x with
  | zero => rw [z,if_neg (by omega)]
  | succ r ih => rw [z, ih x hx, ih (x-1) (by omega), sub_zero]

lemma z_more (k r : ℕ) (x : ℤ) :
    z (k+1) r x = z k r x + z (k+1) r (x-(k+1:ℕ)) := by
  induction r generalizing x with
  | zero =>
    by_cases hx : 0 ≤ x
    · simp only [z,if_pos hx]
      rw [capStep]
      split_ifs with a b c
      · rw [show (x-↑(k+1:ℕ)).toNat=x.toNat-(k+1) by omega, Nat.cast_add]
      · omega
      · omega
      · simp
    · rw [z_neg _ _ x (by omega),z_neg k _ x (by omega), z_neg _ _ _ (by omega)]
      simp
  | succ r ih =>
    simp only [z]
    rw [ih x,ih (x-1),
      show x-1-↑(k+1)=x-↑(k+1)-1 by ring]
    ring

def seq (k r : ℕ) (x : ℤ) : Seq := fun n => z k r (x+n)

lemma drop_cap (k r : ℕ) (x : ℤ) :
    jump (k+1) (seq (k+1) r x) = seq k r (x+(k+1:ℕ)) := by
  ext n
  unfold jump seq
  rw [z_more k r (x+↑(n+(k+1))), Nat.cast_add,
    show x+(↑n+↑(k+1:ℕ))-↑(k+1:ℕ)=x+↑n by ring,
    show x+(↑n+↑(k+1:ℕ))=x+↑(k+1:ℕ)+↑n by ring]
  ring

def shift (a : ℕ) (f : Seq) : Seq := fun n => f (n+a)

lemma commute (f : Seq) (a b : ℕ) :
    jump a (jump b f) = jump b (jump a f) := by
  ext n
  simp only [jump,show n+a+b=n+b+a by omega]
  ring

lemma through (L : List ℕ) (f : Seq) (a : ℕ) :
    diffs L (jump a f) = jump a (diffs L f) := by
  induction L generalizing f with
  | nil => rfl
  | cons b L ih => rw [diffs,commute f b a,ih,diffs]

lemma shift_kill {L : List ℕ} {f : Seq} (a : ℕ) (hf : Kills L f) :
    Kills L (shift a f) := by
  have he : shift a f = jump a f + f := by ext n; simp [shift,jump]
  rw [he]
  refine Kills.add ?_ hf
  intro n
  rw [through, jump, hf, hf, sub_zero]

lemma extend_stride {L : List ℕ} {f : Seq} {a s : ℕ} (hs : a ∣ s)
    (hf : Kills L (jump a f)) : Kills L (jump s f) := by
  obtain ⟨w,rfl⟩ := hs
  induction w with
  | zero =>
    rw [mul_zero,show jump 0 f = 0 by ext n; simp [jump]]
    exact Kills.zero _
  | succ w ih =>
    have he : jump (a*(w+1)) f = shift (a*w) (jump a f) + jump (a*w) f := by
      ext n
      simp only [shift,jump,Pi.add_apply, Nat.mul_succ,add_assoc]
      ring
    rw [he]
    exact (shift_kill _ hf).add ih

lemma contract {L : List ℕ} {f : Seq} {a : ℕ}
    (h : Kills L (jump a (jump (a+1) f))) :
    Kills L (jump (a*(a+1)) (jump 1 f)) := by
  have A := extend_stride (dvd_mul_right a (a+1)) h
  rw [commute f a (a+1)] at h
  have B := extend_stride (dvd_mul_left (a+1) a) h
  have he : jump (a*(a+1)) (jump 1 f) =
      jump (a*(a+1)) (jump (a+1) f) - shift 1 (jump (a*(a+1)) (jump a f)) := by
    ext n
    simp only [shift,jump,Pi.sub_apply,
      show n+1+a*(a+1)=n+a*(a+1)+1 by omega,show n+1+a=n+(a+1) by omega]
    ring_nf
  rw [he]
  exact A.sub (shift_kill _ B)

def Cut (k r : ℕ) (L : List ℕ) := ∀ x : ℤ, (r:ℤ) ≤ x → Kills L (seq k r x)

lemma single : Cut 1 1 [] := by
  intro x hx n
  change z 1 1 (x+n) = 0
  rw [z, z, z, if_pos (by omega), if_pos (by omega),capOne,capOne,sub_self]

lemma Cut.pair {k r : ℕ} {L : List ℕ} (h : Cut k r L) :
    Cut (k+2) (r+1) ((k+1)*(k+2)::L) := by
  intro x hx
  have he : seq (k+2) (r+1) x = jump 1 (seq (k+2) r (x-1)) := by
    ext n
    unfold jump seq
    rw [z, show x-1+↑(n+1)=x+↑n by omega,show x-1+↑n=x+↑n-1 by omega]
  rw [he]
  change Kills L (jump ((k+1)*(k+1+1)) _)
  apply contract
  rw [drop_cap, drop_cap]
  apply h
  omega

lemma Cut.next {k r s : ℕ} {L : List ℕ} (h : Cut k r L) (hs : k+1 ∣ s) :
    Cut (k+1) r (s::L) := by
  intro x hx
  change Kills L (jump s _)
  apply extend_stride hs
  rw [drop_cap]
  apply h
  omega

end Sun.Centered

namespace Sun.Chain
open Mixed Centered

def times (c : ℤ) (f : Seq) : Seq := fun n => c*f n

def scale (f : Seq) : Seq := fun n => (n:ℤ)*f n

lemma reorder {L R : List ℕ} (p : L.Perm R) (f : Seq) : diffs L f = diffs R f := by
  induction p generalizing f with
  | nil => rfl
  | cons _ _ ih => rw [diffs,diffs,ih]
  | swap a b L => rw [diffs,diffs,diffs,diffs,commute]
  | trans _ _ l r => rw [l,r]

lemma by_perm {L R : List ℕ} {f : Seq} (h : Kills L f) (p : L.Perm R) : Kills R f := by
  intro n
  rw [←reorder p]; exact h _

lemma mul_kill (c : ℤ) {L : List ℕ} {f : Seq} (h : Kills L f) : Kills L (times c f) := by
  induction L generalizing f with
  | nil =>
    intro n
    change c*f n = 0
    rw [show f n = 0 from h n,mul_zero]
  | cons a L ih =>
    change Kills L (jump a (times c f))
    rw [show jump a (times c f) = times c (jump a f) by ext n; simp [jump,times,mul_sub]]
    exact ih h

lemma right_kill {U L : List ℕ} {f : Seq} (h : Kills U f) {a : ℕ} (p : links U (a::L)) :
    Kills L f := by
  induction U generalizing f a L with
  | nil => cases L <;> first | exact h | simp [links] at p
  | cons r U ih =>
    cases L with
    | nil => simp [links] at p
    | cons b L =>
      simp only [links,Bool.and_eq_true,decide_eq_true_eq] at p
      change Kills L (jump b f)
      apply extend_stride p.1.2
      exact ih h p.2

theorem scale_kill {U L : List ℕ} {f : Seq} (h : Kills U f) (p : links U L) :
    Kills L (scale f) := by
  induction U generalizing f L with
  | nil =>
    have g : f=0 := by ext n; exact h n
    rw [g,show scale 0=0 by ext n;simp [scale]]
    exact Kills.zero _
  | cons r U ih =>
    cases L with
    | nil => simp [links] at p
    | cons a L =>
      have e := right_kill h p
      cases L with
      | nil => simp [links] at p
      | cons b L =>
        simp only [links,Bool.and_eq_true,decide_eq_true_eq] at p
        change Kills (b::L) (jump a (scale f))
        apply extend_stride p.1.1
        rw [show jump r (scale f) = scale (jump r f) + times r (shift r f) by
          ext i;simp only [scale,jump,times,shift,Pi.add_apply,Nat.cast_add];ring]
        exact (ih h p.2).add (mul_kill _ (shift_kill r e))

lemma step_kill {k : ℕ} (hk : 1 ≤ k) : Cut k 1 (labels k) := by
  induction k, hk using Nat.le_induction with
  | base => exact single
  | succ k hk ih =>
    cases k with
    | zero => omega
    | succ j => exact ih.next (dvd_refl _)

structure Valid (k : ℕ) (L : List ℕ) : Prop where
  plain : Cut k 0 L
  scaled : ∀ x : ℤ, 1 ≤ x → Kills L (scale (seq k 1 x))

lemma of_proper {k : ℕ} (hk : 1 ≤ k) {U T L : List ℕ} (h : proper k U T L) :
    Valid k L := by
  simp only [proper,Bool.and_eq_true,decide_eq_true_eq] at h
  constructor
  · intro x hx
    apply by_perm _ h.2
    cases T with
    | nil => cases U <;> simp [links] at h
    | cons a T =>
      change Kills T (jump a _)
      apply extend_stride (one_dvd a)
      have e : Kills T (seq k 1 (x+1)) := right_kill (by_perm (step_kill hk (x+1) (by omega)) h.1.1) h.1.2
      rw [show jump 1 (seq k 0 x) = seq k 1 (x+1) by
        ext n; unfold jump seq; rw [show z k 1 (x+1+↑n) = z k 0 (x+1+↑n) - z k 0 (x+1+↑n-1) by rfl, show x+↑(n+1) = x+1+↑n by omega,
          show x+1+↑n-1=x+↑n by omega]]
      exact e
  intro x hx
  exact by_perm (scale_kill (by_perm (step_kill hk x hx) h.1.1) h.1.2) h.2
end Sun.Chain

namespace Sun.Packet

lemma mask_eq (b : ℕ) : mask b=2^b-1 := by simp [mask,Nat.shiftLeft_eq]
end Sun.Packet

namespace Sun.Packet
open OMA.S_mo_479342 Sun.Mixed

lemma bitDigit_eq (b v n : ℕ) : bitDigit b v n = digit (2^b) v n := by
  simp only [bitDigit,mask_eq,Nat.and_two_pow_sub_one_eq_mod,digit,Nat.shiftRight_eq_div_pow,pow_mul]

lemma pieces_eq (b v a w : ℕ) : pieces b v a w = (v/(2^b)^a) % (2^b)^w := by
  rw [pieces,mask_eq,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul,pow_mul]

lemma piece_read (b v a w j : ℕ) (hj : j<w) :
    bitDigit b (pieces b v a w) j = digit (2^b) v (a+j) := by
  rw [bitDigit_eq,pieces_eq]
  let B := 2^b
  change digit B (_ % B^w) j = digit B v (a+j)
  have erase (z : ℕ) : digit B (z % B^w) j = digit B z j := by
    simp only [digit,←Nat.mod_mul_right_div_self,←pow_succ]
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow B hj)]
  rw [erase,digit,Nat.div_div_eq_div_mul,←pow_add];rfl

lemma every_eq (f : ℕ → Bool) (n : ℕ) : every f n = allBelow f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [every,allBelow,ih]
end Sun.Packet

namespace Sun.RowPacket
open Sun.Packet

lemma advance (a bound v full j : ℕ) (bx : bound=mask j)
    (e : full ≡ v+2^a*full [MOD 2^j]) (h : ℕ) :
    full ≡ boost a bound v h + 2^(a*2^h)*full [MOD 2^j] := by
  induction h with
  | zero => simpa only [boost,pow_zero,Nat.mul_one] using e
  | succ h ih =>
    let x := boost a bound v h
    let z := 2^(a*2^h)
    have s := ((ih.mul_left z).add_left x)
    change x+z*full ≡ x+z*(x+z*full) [MOD 2^j] at s
    have f := ih.trans s
    have w : full ≡ (x+x*z)+z*z*full [MOD 2^j] := by
      convert f using 1; dsimp only [x,z]; ring
    have d : 2^(a*2^(h+1))=z*z := by
      dsimp only [z];rw [←pow_add,pow_succ];congr 1;ring
    have maskread (y : ℕ) : y &&& bound=y%2^j := by rw [bx,mask_eq,Nat.and_two_pow_sub_one_eq_mod]
    rw [boost,d,maskread,Nat.shiftLeft_eq]
    exact w.trans ((Nat.mod_modEq _ _).symm.add_right _)

lemma col_bound {b M k : ℕ} (hb : 0<b) : packed (2^b) M k < 2^(b*(M+1)) := by
  cases k with
  | zero =>
    rw [packed];apply Nat.one_lt_two_pow;positivity
  | succ k => rw [pow_mul,packed];exact Nat.mod_lt _ (by positivity)

theorem cols_eq (b M k : ℕ) (hb : 0<b) : cols b M k = packed (2^b) M k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let B := 2^b
    let a := b*(k+1)
    let j := b*(M+1)
    let v := packed B M k
    let x := packed B M (k+1)
    let h := (M/(k+1)).log2+1
    have B2 : 2≤B := by dsimp only [B];exact Nat.le_self_pow (by omega) _
    have r := packCorrect B M (k+1) B2
    have p := packCorrect B M k B2
    have f := (r.trans (rowStep B k (M+1))).trans (p.symm.add (r.symm.mul_left _))
    have fl : x ≡ v+2^a*x [MOD 2^j] := by simpa only [j,a,pow_mul,B,x,v] using f
    have ad := advance a (mask j) v x j rfl fl h
    have g : M/(k+1) < 2^h := Nat.lt_log2_self
    have g' := (Nat.div_lt_iff_lt_mul (by omega : 0<k+1)).mp g
    have big : j ≤ a*2^h := by
      dsimp only [j,a];rw [Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      rw [Nat.mul_comm];omega
    have dv : 2^(a*2^h)*x ≡ 0 [MOD 2^j] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow 2 big) _)
    have ad' := ad.trans (Nat.ModEq.rfl (a:=boost a (mask j) v h) |>.add dv)
    simp only [Nat.add_zero] at ad'
    have xlt : x < 2^j := col_bound hb
    have yy : boost a (mask j) v h < 2^j := by
      dsimp only [h];rw [boost,mask_eq,Nat.and_two_pow_sub_one_eq_mod];exact Nat.mod_lt _ (by positivity)
    change x % 2^j = (boost a (mask j) v h)%2^j at ad'
    rw [Nat.mod_eq_of_lt xlt,Nat.mod_eq_of_lt yy] at ad'
    rw [cols,ih];exact ad'.symm
end Sun.RowPacket

namespace Sun.Packet
open Finset Sun.Fixed
noncomputable section

lemma cap_tilt {q : ℝ} (q0 : 0<q) (q1 : q<1) (k n : ℕ) :
    (cap k n:ℝ)*q^n ≤ Real.exp (logWeight q k) := by
  induction k generalizing n with
  | zero =>
    cases n <;> simp [logWeight,capZero]
  | succ k ih =>
    let v := q^(k+1)
    let Z := Real.exp (logWeight q (k+1))
    have vr : 0<v := pow_pos q0 _
    have v1 : v<1 := pow_lt_one₀ q0.le q1 (Nat.succ_ne_zero k)
    have Z0 : 0<Z := Real.exp_pos _
    have e : Z*(1-v) = Real.exp (logWeight q k) := by
      change Real.exp (∑ j ∈ range (k+1),logfactor q (j+1))*(1-v)=_
      rw [sum_range_succ,Real.exp_add,logfactor,Real.exp_neg,Real.exp_log (sub_pos.mpr v1)]
      change Real.exp (logWeight q k)*(1-v)⁻¹*(1-v)=_
      field_simp [(sub_pos.mpr v1).ne']
    induction n using Nat.strong_induction_on with
    | h n H =>
      rw [capStep]
      by_cases l : k+1≤n
      · rw [if_pos l,Nat.cast_add,add_mul]
        have a := H (n-(k+1)) (by omega)
        have w := mul_le_mul_of_nonneg_right a vr.le
        have p : q^(n-(k+1))*v=q^n := by rw [show v=q^(k+1) from rfl,←pow_add,Nat.sub_add_cancel l]
        rw [mul_assoc,p] at w
        change _ ≤ Z
        linarith only [ih n,w,e]
      rw [if_neg l,add_zero]
      change _ ≤ Z
      linarith only [ih n,e,mul_nonneg Z0.le vr.le]

lemma log_price {T : ℝ} (t0 : 0<T) (k : ℕ) :
    logWeight (Real.exp (-(1/T))) k ≤ T*(Real.pi^2/6) := by
  let q := Real.exp (-(1/T))
  have q0 : 0<q := Real.exp_pos _
  have q1 : q<1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (one_div_pos.mpr t0))
  have h (j : ℕ) : HasSum (fun n : ℕ => (q^(j+1))^(n+1)/((n:ℝ)+1)) (logfactor q (j+1)) := by
    simpa only [logfactor,Nat.cast_add_one] using Real.hasSum_pow_div_log_of_abs_lt_one
      (x:=q^(j+1)) (by rw [abs_of_pos (pow_pos q0 _)];exact pow_lt_one₀ q0.le q1 (Nat.succ_ne_zero j))
  have A := hasSum_sum (s:=range k) (fun j _ => h j)
  have B : HasSum (fun n : ℕ => 1/((n:ℝ)+1)^2) (Real.pi^2/6) := by
    have hh := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa using hh
  apply hasSum_le _ A (B.mul_left T)
  intro n
  let r := (n:ℝ)+1
  let v := q^(n+1)
  have rp : 0<r := by dsimp [r];positivity
  have vp : 0<v := pow_pos q0 _
  have v1 : v<1 := pow_lt_one₀ q0.le q1 (Nat.succ_ne_zero n)
  have geo := geom_sum_mul_neg v k
  have ps := pow_nonneg vp.le k
  have aux : (∑ j ∈ range k,v^(j+1))*(1-v) ≤ v := by
    simp only [pow_succ,←sum_mul]
    have z := mul_le_mul_of_nonneg_right (show 1-v^k ≤ 1 by linarith only [ps]) vp.le
    linarith only [congrArg (fun u : ℝ => u*v) geo,z]
  have ev : Real.exp (r/T)*v=1 := by
    rw [show v=Real.exp (-(1/T))^(n+1) from rfl,← Real.exp_nat_mul,←Real.exp_add]
    dsimp only [r];push_cast
    rw [show ((n:ℝ)+1)/T+((n:ℝ)+1)* -(1/T)=0 by ring,Real.exp_zero]
  have ee := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (r/T)) vp.le
  rw [ev] at ee
  have vh : r*v ≤ T*(1-v) := by
    have t := mul_le_mul_of_nonneg_right ee t0.le
    field_simp [t0.ne'] at t
    linarith only [t]
  have vv : (∑ j ∈ range k,v^(j+1))*r ≤ T := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr v1)
    linarith only [mul_le_mul_of_nonneg_right aux rp.le,vh]
  have eq (j : ℕ) : (q^(j+1))^(n+1)=v^(j+1) := by
    dsimp only [v];rw [←pow_mul,←pow_mul,Nat.mul_comm]
  simp_rw [eq];rw [←sum_div]
  change (∑ j ∈ range k,v^(j+1))/r ≤ T*(1/r^2)
  field_simp [rp.ne']
  exact vv

theorem bits_bound (n k t : ℕ) (ht : 0<t) (hn : n≤t^2) : cap k n < 2^(4*t) := by
  let T : ℝ := t
  let q := Real.exp (-(1/T))
  have T0 : 0<T := by dsimp only [T];exact_mod_cast ht
  have t0 := T0
  have q0 : 0<q := Real.exp_pos _
  have q1 : q<1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (one_div_pos.mpr t0))
  have c := cap_tilt q0 q1 k n
  have e := Real.exp_le_exp.mpr (log_price T0 k)
  have j : (n:ℝ)/T ≤ T := (div_le_iff₀ T0).mpr (by simpa only [T,←sq] using (show (n:ℝ) ≤ (t:ℝ)^2 by exact_mod_cast hn))
  have p := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2
  have L : Real.pi^2/6+1 < 4*Real.log 2 := by linarith only [p,Real.log_two_gt_d9]
  have u := mul_lt_mul_of_pos_left L T0
  have x : T*(Real.pi^2/6) < ((4*t:ℕ):ℝ)*Real.log 2 - (n:ℝ)/T := by
    push_cast;dsimp only [T] at u j ⊢;linarith only [u,j]
  have b := (c.trans e).trans_lt (Real.exp_lt_exp.mpr x)
  rw [Real.exp_sub,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2),lt_div_iff₀ (Real.exp_pos _)] at b
  have Q : q^n*Real.exp ((n:ℝ)/T)=1 := by
    dsimp only [q];rw [←Real.exp_nat_mul,←Real.exp_add,show (n:ℝ)* -(1/T)+(n:ℝ)/T=0 by ring,Real.exp_zero]
  rw [mul_assoc,Q,mul_one] at b
  exact_mod_cast b
end
end Sun.Packet

/-! ## Encoding sign comparisons with guard bits -/

namespace Sun.Guards

def block (B n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, B^i * f i

lemma short (B n j : ℕ) (f : ℕ → ℕ) (hj : j ≤ n) :
    block B n f ≡ block B j f [MOD B^j] := by
  induction n with
  | zero => rw [show j=0 by omega]
  | succ n ih =>
    by_cases he : j=n+1
    · rw [he]
    have h : B^n*f n ≡ 0 [MOD B^j] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow B (by omega)) _)
    unfold block
    rw [Finset.sum_range_succ]
    simpa only [Nat.add_zero, block] using (ih (by omega)).add h

lemma less (B n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < B) :
    block B n f < B^n := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    have h1 := ih (fun i hi => hf i (by omega))
    have h2 := Nat.mul_le_mul_left (B^n) (show f n + 1 ≤ B from hf n (by omega))
    rw [Nat.mul_add, Nat.mul_one] at h2
    unfold block at *
    rw [Finset.sum_range_succ,pow_succ]
    omega

lemma extract (B n j : ℕ) (f : ℕ → ℕ) (hB : 1 ≤ B) (hj : j < n)
    (hf : ∀ i < n, f i < B) : digit B (block B n f) j = f j := by
  have h := short B n (j+1) f hj
  change block B n f % B^(j+1) = block B (j+1) f % B^(j+1) at h
  rw [Nat.mod_eq_of_lt (less _ _ _ (fun i hi => hf i (by omega)))] at h
  rw [digit,← Nat.mod_mul_right_div_self, ← pow_succ,h]
  have ht := less B j f (fun i hi => hf i (by omega))
  unfold block at *
  rw [Finset.sum_range_succ, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt ht, zero_add]

def radix (s : ℕ) := 2^(s+1)

def mark (s n : ℕ) : ℕ := ((radix s ^ n - 1) / (radix s - 1)) * 2^s

lemma radixGt (s : ℕ) : 2^s < radix s := by
  unfold radix
  rw [pow_succ]
  have := Nat.two_pow_pos s
  omega

lemma markEq (s n : ℕ) : mark s n = block (radix s) n (fun _ => 2^s) := by
  have h := radixGt s
  have h1 := Nat.two_pow_pos s
  unfold mark block
  rw [← Finset.sum_mul, Nat.geomSum_eq (by omega : 2 ≤ radix s)]

lemma bitDigit (s x i : ℕ) :
    (digit (radix s) x i).testBit s = x.testBit (s+(s+1)*i) := by
  unfold digit radix
  rw [Nat.testBit_mod_two_pow,← pow_mul, Nat.testBit_div_two_pow]
  simp

lemma detect (s n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < radix s)
    (hc : block (radix s) n f &&& mark s n = mark s n) (i : ℕ) (hi : i < n) :
    2^s ≤ f i := by
  have h := congrArg (fun x : ℕ => x.testBit (s+(s+1)*i)) hc
  rw [Nat.testBit_and, ←bitDigit, ←bitDigit, markEq,
    extract (radix s) n i _ (Nat.two_pow_pos (s+1)) hi hf,
    extract (radix s) n i _ (Nat.two_pow_pos (s+1)) hi (fun _ _ => radixGt s),
    Nat.testBit_two_pow_self] at h
  by_contra! hl
  simp [Nat.testBit_eq_false_of_lt hl] at h

theorem nonneg (s n v : ℕ) (f : ℕ → ℤ) (hf : ∀ i < n, -(2:ℤ)^s ≤ f i ∧ f i < 2^s)
    (he : (v:ℤ) = ∑ i ∈ Finset.range n, ((2:ℤ)^s + f i) * (radix s:ℤ)^i)
    (hc : v &&& mark s n = mark s n) (i : ℕ) (hi : i < n) : 0 ≤ f i := by
  let g (j : ℕ) := ((2:ℤ)^s + f j).toNat
  have hg (j : ℕ) (hj : j < n) : (g j : ℤ) = (2:ℤ)^s + f j :=
    Int.toNat_of_nonneg (by have := (hf j hj).1; omega)
  have hl (j : ℕ) (hj : j < n) : g j < radix s := by
    apply Int.ofNat_lt.mp
    unfold radix
    push_cast
    rw [hg j hj, pow_succ _ s]
    have := (hf j hj).2
    omega
  have hv : v = block (radix s) n g := by
    apply Int.ofNat_inj.mp
    unfold block
    rw [he]
    push_cast
    apply Finset.sum_congr rfl
    intro j hj
    rw [hg j (Finset.mem_range.mp hj),mul_comm]
  rw [hv] at hc
  have h := Int.ofNat_le.mpr (detect s n g hl hc i hi)
  rw [hg i hi] at h
  push_cast at h
  omega
end Sun.Guards

namespace Sun.Guards
open OMA.S_mo_479342

lemma allBound (k j M : ℕ) (hj : j ≤ M) (hM : 1 ≤ M) : cap k j ≤ parts M := by
  have hx : Monotone (fun t => cap t j) := by
    apply monotone_nat_of_le_succ
    intro t
    rw [capStep]
    exact Nat.le_add_right _ _
  rw [← capFull (show M ≤ k+M by omega)]
  apply le_trans (hx (show k ≤ k+M by omega))
  exact capMonotone (by omega : 1 ≤ k+M) hj

lemma pnkBound (m k M : ℕ) (hm : m ≤ M) (hM : 1 ≤ M) : pnk m (k+1) ≤ parts M := by
  by_cases he : k+1 ≤ m
  · have hx := allBound (k+1) (m-(k+1)) M (by omega) hM
    rwa [cap,Nat.sub_add_cancel he] at hx
  rw [pnkZero _ _ (by omega)]
  exact Nat.zero_le _

lemma packedExact (B M k j : ℕ) (hB : parts M < B) (hM : 1 ≤ M)
    (hj : j ≤ M) : digit B (packed B M k) j = cap k j := by
  have hmin := allBound k 0 M (by omega) hM
  rw [capEmpty] at hmin
  have eq (n : ℕ) : rowInt B k n = block B n (cap k) := by
    induction n with
    | zero => simp [rowInt,block]
    | succ n ih => rw [rowInt,ih]; unfold block; rw [Finset.sum_range_succ]
  have hf (i : ℕ) (hi : i < M+1) : cap k i < B :=
    lt_of_le_of_lt (allBound _ _ M (by omega) hM) hB
  have ha : packed B M k < B^(M+1) := by
    cases k with
    | zero =>
      rw [packed]
      exact lt_of_lt_of_le (show 1 < B by omega) (Nat.le_self_pow (by omega) _)
    | succ k => rw [packed]; exact Nat.mod_lt _ (pow_pos (by omega : 0 < B) _)
  have he := packCorrect B M k (by omega)
  rw [eq] at he
  change packed B M k % B^(M+1) = block B (M+1) (cap k) % B^(M+1) at he
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (less _ _ _ hf)] at he
  rw [he]
  exact extract _ _ _ _ (by omega) (by omega) hf

def value (B M x m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => value B M x m k + x^k * digit B (packed B M (k+1)) (m-(k+1))

lemma valueSpec (B M x m k : ℕ) (hB : parts M < B) (hM : 1 ≤ M) (hm : m ≤ M)
    (hk : k ≤ m) :
    (value B M x m k : ℤ) =
    ∑ j ∈ Finset.range k, (pPoly m).coeff j * (x:ℤ)^j := by
  induction k with
  | zero => simp [value]
  | succ k ih =>
    rw [value,Finset.sum_range_succ,packedExact B M _ _ hB hM (by omega),cap,
      Nat.sub_add_cancel hk, Nat.cast_add,ih (by omega),coeffExact]
    push_cast
    ring

lemma degreeBound (m : ℕ) (hm : 1 ≤ m) : (pPoly m).natDegree < m := by
  have hx : (pPoly m).natDegree ≤ m-1 := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeffExact,pnkZero m _ (by omega),Nat.cast_zero]
  omega

lemma valueEq (B M x m : ℕ) (hB : parts M < B) (hm : m ≤ M) (hp : 1 ≤ m) :
    (value B M x m m : ℤ) = (pPoly m).eval (x:ℤ) := by
  rw [valueSpec _ _ _ _ _ hB (by omega) hm le_rfl,Polynomial.eval_eq_sum_range' (degreeBound m hp)]
end Sun.Guards

namespace Sun.Guards
open OMA.S_mo_479342

lemma productBound (a b M i : ℕ) (ha : a ≤ M) (hb : b ≤ M) (hM : 1 ≤ M) :
    0 ≤ (pPoly a * pPoly b).coeff i ∧
    (pPoly a * pPoly b).coeff i ≤ ((i+1 : ℕ) : ℤ)*(parts M:ℤ)^2 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp_rw [coeffExact]
  constructor
  · exact Finset.sum_nonneg fun x _ => by positivity
  · calc
      _ ≤ ∑ _j ∈ Finset.range (i+1), (parts M:ℤ)^2 := by
        apply Finset.sum_le_sum
        intro j hj
        rw [sq]
        exact mul_le_mul (Int.ofNat_le.mpr (pnkBound _ _ _ ha hM))
          (Int.ofNat_le.mpr (pnkBound _ _ _ hb hM)) (by positivity) (by positivity)
      _ = _ := by simp

noncomputable def diff (m : ℕ) := pPoly m ^ 2 - pPoly (m-1)*pPoly (m+1)

lemma diffBound (M m i : ℕ) (hm : m+1 ≤ M) (hi : i < 2*m) :
    -((2*M:ℤ)*(parts M:ℤ)^2) ≤ (diff m).coeff i ∧
      (diff m).coeff i ≤ (2*M:ℤ)*(parts M:ℤ)^2 := by
  have x := productBound m m M i (by omega) (by omega) (by omega)
  have y := productBound (m-1) (m+1) M i (by omega) hm (by omega)
  have z := mul_le_mul_of_nonneg_right (show ((i+1:ℕ):ℤ) ≤ 2*M by omega)
    (sq_nonneg (parts M:ℤ))
  rw [diff, sq (pPoly m), Polynomial.coeff_sub]
  omega

lemma degreeDiff (m : ℕ) (hm : 2 ≤ m) : (diff m).natDegree < 2*m := by
  rw [diff,sq]
  apply lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _)
  apply max_lt
  · exact lt_of_le_of_lt Polynomial.natDegree_mul_le (by have := degreeBound m (by omega); omega)
  · have h1 := degreeBound (m+1) (by omega)
    have h2 := degreeBound (m-1) (by omega)
    exact lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)

def guards (B M s m : ℕ) : ℕ :=
  let f := fun j => value B M (radix s) j j
  f m ^ 2 + mark s (2*m) - f (m-1)*f (m+1)

def clear (B M s m : ℕ) : Bool :=
  let z := mark s (2*m)
  decide (guards B M s m &&& z = z)

lemma checks (B M s m : ℕ) (hB : parts M < B) (hs : 2*M*B^2 < 2^s)
    (hm : 2 ≤ m) (hu : m+1 ≤ M) (hc : clear B M s m = true) :
    ∀ i, 0 ≤ (diff m).coeff i := by
  have hz : (2*M:ℤ)*(parts M:ℤ)^2 < 2^s := by
    have hl := (Nat.mul_le_mul_left (2*M) (Nat.pow_le_pow_left hB.le 2)).trans_lt hs
    exact_mod_cast hl
  have h (i : ℕ) (hi : i < 2*m) :
      -(2:ℤ)^s ≤ (diff m).coeff i ∧ (diff m).coeff i < 2^s := by
    have hd := diffBound M m i hu hi
    omega
  let f := fun j => value B M (radix s) j j
  have hf (j : ℕ) (hj : j ≤ M) (hj' : 1 ≤ j) :
      (f j : ℤ) = (pPoly j).eval (radix s:ℤ) :=
    valueEq _ _ _ _ hB hj hj'
  have he : ((f m:ℤ)^2 + (mark s (2*m):ℤ) - (f (m-1):ℤ)*f (m+1)) =
      ∑ i ∈ Finset.range (2*m), ((2:ℤ)^s+(diff m).coeff i)*(radix s:ℤ)^i := by
    rw [hf m (by omega) (by omega),hf (m-1) (by omega) (by omega),hf (m+1) hu (by omega)]
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib,← Polynomial.eval_eq_sum_range' (degreeDiff m hm),markEq]
    unfold block diff
    push_cast
    simp only [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_mul]
    simp_rw [mul_comm ((2:ℤ)^s)]
    ring
  have hp : f (m-1)*f (m+1) ≤ f m^2 + mark s (2*m) := by
    have hd : 0 ≤ ((f m:ℤ)^2 + (mark s (2*m):ℤ) - (f (m-1):ℤ)*f (m+1)) := by
      rw [he]
      apply Finset.sum_nonneg
      intro i hi
      exact mul_nonneg (by have := (h i (Finset.mem_range.mp hi)).1; omega) (by positivity)
    exact_mod_cast sub_nonneg.mp hd
  have heq : (guards B M s m:ℤ) =
      ∑ i ∈ Finset.range (2*m), ((2:ℤ)^s+(diff m).coeff i)*(radix s:ℤ)^i := by
    change (↑(f m ^ 2 + mark s (2*m) - f (m-1)*f (m+1)) : ℤ) = _
    rw [Nat.cast_sub hp]
    push_cast
    exact he
  intro i
  by_cases hi : i < 2*m
  · exact nonneg _ _ _ _ h heq (of_decide_eq_true hc) i hi
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((degreeDiff m hm).trans_le (by omega))]
end Sun.Guards

namespace Sun.RowPacket
open Sun.Packet OMA.S_mo_479342

lemma flags_eq (s n : ℕ) : flags s n = Guards.mark s n := by
  simp only [flags,mask_eq,Nat.shiftLeft_eq,pow_mul,Guards.mark,Guards.radix]
end Sun.RowPacket

/-! ## Transposing short blocks of columns in the kernel

Separate the column indices according to their remainder modulo the number
of rows in a test. Each residue class leaves enough space between successive
columns to store all the entries needed at once. A shift and a periodic mask
select one row. The lemma stripes checks each bit of this operation, and
weave reassembles the residue classes. A column only needs entries up to
M minus the column index. Beyond the midpoint the partition bound is inactive.
-/
namespace Sun.RowPacket
open Sun.Packet Finset

lemma partbit {c n j u : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < 2^c) (hj : j < n) (hu : u < c) :
    (Guards.block (2^c) n f).testBit (u+c*j) = (f j).testBit u := by
  have h := Guards.extract (2^c) n j f (Nat.two_pow_pos _) hj hf
  have a := congrArg (fun x : ℕ => x.testBit u) h
  simpa only [digit,←pow_mul,Nat.testBit_mod_two_pow,decide_eq_true hu,
    Bool.true_and,Nat.testBit_div_two_pow] using a

lemma cutoff {c n i : ℕ} {f : ℕ → ℕ} (hf : ∀ j < n, f j < 2^c) (hi : c*n ≤ i) :
    (Guards.block (2^c) n f).testBit i = false := by
  apply Nat.testBit_eq_false_of_lt
  have h := Guards.less _ _ _ hf
  rw [←pow_mul] at h
  exact h.trans_le (Nat.pow_le_pow_right (by decide) hi)

lemma bitBound (b x t : ℕ) : bitDigit b x t < 2^b := by
  rw [bitDigit,mask_eq,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

lemma stripes (b c n t : ℕ) (f : ℕ → ℕ) (hu : 0 < c)
    (ht : b*(t+1) ≤ c) (hf : ∀ i < n, f i < 2^c) :
    ((Guards.block (2^c) n f >>> (b*t)) &&& ((mask (c*n)/mask c)*mask b)) =
      Guards.block (2^c) n (fun j => bitDigit b (f j) t) := by
  have w : 2≤2^c := Nat.one_lt_two_pow hu.ne'
  have bc : b ≤ c := by rw [Nat.mul_add,Nat.mul_one] at ht;omega
  have r := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) bc
  have hm (j : ℕ) (_ : j<n) : mask b < 2^c := by rw [mask_eq];omega
  have hg (j : ℕ) (_ : j<n) : bitDigit b (f j) t < 2^c := (bitBound _ _ _).trans_le r
  have e : mask (c*n)/mask c*mask b = Guards.block (2^c) n (fun _ => mask b) := by
    rw [Guards.block,←sum_mul,Nat.geomSum_eq w,mask_eq,mask_eq,pow_mul]
  rw [e]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases l : i<c*n
  · let u := i%c
    let j := i/c
    have hj : j<n := (Nat.div_lt_iff_lt_mul hu).mpr (by rw [mul_comm];assumption)
    have hu' : u<c := Nat.mod_lt _ hu
    have d : i=u+c*j := (Nat.mod_add_div _ _).symm
    rw [d,partbit hm hj hu',partbit hg hj hu',mask_eq,Nat.testBit_two_pow_sub_one,
      bitDigit,mask_eq,Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftRight,
      Nat.testBit_shiftRight,←Nat.add_assoc]
    by_cases g : u<b
    · rw [partbit hf hj (by rw [Nat.mul_add,Nat.mul_one] at ht;omega)]
    simp [g]
  rw [cutoff hm (by omega),cutoff hg (by omega),Bool.and_false]

end Sun.RowPacket

namespace Sun.RowPacket
open Sun.Packet Finset

lemma segform (s M p : ℕ) (get : ℕ → ℕ) (h j : ℕ) :
    segment s get M p h j =
      Guards.block (2^((s+1)*p)) (2^h)
        (fun i => if j+p*i < M then get (j+p*i+1) else 0) := by
  induction h generalizing j with
  | zero => simp [segment,Guards.block]
  | succ h ih =>
    rw [segment]
    split
    · dsimp only
      rw [ih,ih,Nat.shiftLeft_eq,Nat.mul_comm _ (2^_),←Nat.mul_assoc,
        pow_mul 2 ((s+1)*p),Guards.block,Guards.block,Guards.block,
        pow_succ (2:ℕ) h,mul_two,sum_range_add,mul_sum]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [pow_add,mul_assoc,Nat.mul_add,←Nat.add_assoc j]
    · rename_i l
      symm
      exact sum_eq_zero (fun i _ => by simp [if_neg (show ¬j+p*i < M by omega)])

lemma weave (q n p : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range p, (Guards.block (q^p) n (fun j => f (i+p*j)))*q^i =
      Guards.block q (p*n) f := by
  induction n with
  | zero => simp [Guards.block]
  | succ n ih =>
    simp only [Guards.block,sum_range_succ,add_mul,sum_add_distrib] at ih ⊢
    rw [Nat.mul_succ p n,sum_range_add,ih]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [←pow_mul,pow_add,Nat.add_comm i]
    ring

lemma rowform (b s m t : ℕ) (get : ℕ → ℕ) :
    evalRow b s get t m = Guards.block (2^(s+1)) m (fun i => bitDigit b (get (i+1)) t) := by
  induction m with
  | zero => simp [evalRow,Guards.block]
  | succ m ih =>
    rw [evalRow,ih,Guards.block,Guards.block,sum_range_succ,Nat.shiftLeft_eq,
      pow_mul,Nat.mul_comm (bitDigit _ _ _)]

end Sun.RowPacket

namespace Sun.RowPacket
open Sun.Packet Finset

lemma readRow_eq {b s p M m t : ℕ} {get : ℕ → ℕ} (hp : 0<p)
    (hb : b ≤ s+1) (ht : b*(t+1) ≤ (s+1)*p)
    (hg : ∀ i, get i < 2^((s+1)*p)) (hm : m ≤ M) :
    readRow b s p M get t m = evalRow b s get t m := by
  let h := (M/p).log2+1
  let c := (s+1)*p
  let f (j : ℕ) := bitDigit b (if j<M then get (j+1) else 0) t
  have inc (i : ℕ) :
      ((segment s get M p h i >>> (b*t)) &&& ((mask (c*2^h)/mask c)*mask b)) <<< ((s+1)*i)
        = Guards.block ((2^(s+1))^p) (2^h) (fun j => f (i+p*j))*(2^(s+1))^i := by
    rw [segform,Nat.shiftLeft_eq,stripes b c _ t _ (by unfold c;positivity) ht
      (fun j _ => by split;exact hg _;exact Nat.two_pow_pos _)]
    simp only [c,pow_mul,f]
  have len : m ≤ p*2^h := by
    rw [mul_comm]
    exact hm.trans ((Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_log2_self (n:=M/p))).le
  have small (j : ℕ) (_ : j < m) : f j < 2^(s+1) :=
    (bitBound _ _ _).trans_le (Nat.pow_le_pow_right (by decide) hb)
  rw [readRow]
  change (addUp (fun i => ((segment s get M p h i >>> (b*t)) &&& ((mask (c*2^h)/mask c)*mask b)) <<< ((s+1)*i)) p &&& mask ((s+1)*m)) = _
  rw [addUpEq]
  simp only [inc]
  rw [weave,mask_eq,Nat.and_two_pow_sub_one_eq_mod,pow_mul,
    show _ % (2^(s+1))^m = Guards.block (2^(s+1)) m f % (2^(s+1))^m from
      Guards.short (2^(s+1)) (p*2^h) m f len,
    Nat.mod_eq_of_lt (Guards.less _ _ _ small),rowform]
  apply sum_congr rfl
  intro j hj
  simp only [f,if_pos ((mem_range.mp hj).trans_le hm)]

end Sun.RowPacket

namespace Sun.RowPacket
open Sun.Packet Finset

lemma shortCol_mod (b M k : ℕ) (hb : 0<b) :
    shortCol b M k ≡ packed (2^b) M k [MOD (2^b)^(M+1-k)] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let B := 2^b
    let a := b*(k+1)
    let j := b*(M-k)
    let v := shortCol b M k
    let x := packed B M (k+1)
    let h := ((M-k-1)/(k+1)).log2+1
    have B2 : 2≤B := by dsimp only [B];exact Nat.le_self_pow (by omega) _
    have r := packCorrect B M (k+1) B2
    have g := packCorrect B M k B2
    have f := (r.trans (rowStep B k (M+1))).trans (g.symm.add (r.symm.mul_left _))
    have e := f.of_dvd (pow_dvd_pow B (show M-k≤M+1 by omega))
    have f' := e.trans ((ih.symm.of_dvd (pow_dvd_pow B (show M-k ≤ M+1-k by omega))).add_right _)
    have fl : x ≡ v+2^a*x [MOD 2^j] := by simpa only [j,a,pow_mul,B,x,v] using f'
    have ad := advance a (mask j) v x j rfl fl h
    have u : (M-k-1)/(k+1) < 2^h := Nat.lt_log2_self
    have q := (Nat.div_lt_iff_lt_mul (by omega : 0<k+1)).mp u
    have big : j ≤ a*2^h := by
      dsimp only [j,a];rw [Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      rw [Nat.mul_comm];omega
    have dv : 2^(a*2^h)*x ≡ 0 [MOD 2^j] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow 2 big) _)
    have ad' := ad.trans (Nat.ModEq.rfl (a:=boost a (mask j) v h) |>.add dv)
    rw [shortCol,show M+1-(k+1)=M-k by omega,←pow_mul]
    simpa only [Nat.add_zero] using ad'.symm

lemma ssread (b M a w t k : ℕ) (hb : 0<b) (ht : t<w) (hk : k ≤ a+t)
    (hP : parts M < 2^b) (hm : a+t≤M) (p : 1≤M) :
    bitDigit b (stripeSlab b M a w k) t = digit (2^b) (packed (2^b) M k) (a+t-k) := by
  let j := min k (M/2)
  let v := shortCol b M j
  rw [stripeSlab,piece_read _ _ _ _ _ ht,Nat.shiftLeft_eq,pow_mul,digit,
    show a-k+t=a+t-k+(k-a) by omega,pow_add,
    Nat.mul_div_mul_right _ _ (pow_pos (Nat.two_pow_pos _) _)]
  have u : a+t-k+1≤M+1-j := by dsimp only [j];omega
  have eq := (shortCol_mod b M j hb).of_dvd (pow_dvd_pow _ u)
  have d : digit (2^b) v (a+t-k) = digit (2^b) (packed (2^b) M j) (a+t-k) := by
    simp only [digit,←Nat.mod_mul_right_div_self,←pow_succ]
    exact congrArg (· / (2^b)^(a+t-k)) eq
  change digit (2^b) v (a+t-k) = _
  rw [d,Guards.packedExact _ _ _ _ hP p (by omega),
        Guards.packedExact _ _ _ _ hP p (by omega)]
  by_cases h : k≤M/2
  · rw [show j=k from min_eq_left h]
  rw [capFull (by dsimp [j];omega : a+t-k ≤ j),capFull (by omega : a+t-k ≤ k)]

end Sun.RowPacket

namespace Sun.RowPacket
open Sun.Packet Finset
open OMA.S_mo_479342

lemma stripeEval (b M a w t s k : ℕ) (hb : 0<b) (ht : t<w) (hk : k ≤ a+t)
    (hP : parts M < 2^b) (hm : a+t≤M) (p : 1≤M) :
    evalRow b s (stripeSlab b M a w) t k = Guards.value (2^b) M (Guards.radix s) (a+t) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [evalRow,Guards.value,ih (by omega),ssread _ _ _ _ _ _ hb ht hk hP hm p,
      Nat.shiftLeft_eq,Guards.radix,pow_mul,Nat.mul_comm (digit _ _ _)]

theorem stripe_spec (b M a w s n : ℕ) (h : testStripes b M s a w = true)
    (hb : 0<b) (hP : parts M < 2^b) (hs : 2*M*(2^b)^2 < 2^s)
    (hm : 2*(a+w)+1≤M) (lo : a<n) (up : n ≤ a+w) :
    ∀ i, 0 ≤ (pPoly (2*n)^2-pPoly (2*n-1)*pPoly (2*n+1)).coeff i := by
  let d := n-a-1
  have hd : d<w := by dsimp [d];omega
  let t := 2*d
  let m0 := 2*a+1
  have sz : 2*n=m0+(t+1) := by dsimp [m0,t,d];omega
  rw [testStripes,Bool.and_eq_true,decide_eq_true_eq,every_eq] at h
  obtain ⟨⟨hw,hu,he⟩,h⟩ := h
  have p := of_decide_eq_true (allBelowEq _ w h d hd)
  let get := stripeSlab b M m0 (2*w+1)
  let z := flags s (2*(m0+t+1))
  have r (j : ℕ) (hj : j<2*w+1) : readRow b s w M get j (m0+j) =
      Guards.value (2^b) M (Guards.radix s) (m0+j) (m0+j) := by
    have l : m0+j≤M := by unfold m0;omega
    have g (i : ℕ) : get i < 2^((s+1)*w) := by
      apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) he)
      unfold get stripeSlab
      rw [pieces_eq,pow_mul]
      exact Nat.mod_lt _ (by positivity)
    rw [readRow_eq hw hu ((Nat.mul_le_mul_left b hj).trans he) g l]
    exact stripeEval _ _ _ _ _ _ _ hb hj le_rfl hP l (by omega)
  change ((readRow b s w M get (t+1) (m0+t+1)*readRow b s w M get (t+1) (m0+t+1)+z-
    readRow b s w M get t (m0+t)*readRow b s w M get (t+2) (m0+t+2)) &&& z)=z at p
  rw [show m0+t+1=m0+(t+1) by omega,show m0+t+2=m0+(t+2) by omega] at p
  have l0 : t+2 < 2*w+1 := by dsimp [t];omega
  rw [r _ (by omega),r _ (by omega),r _ l0] at p
  have ze : z=Guards.mark s (2*(2*n)) := by dsimp [z];rw [flags_eq,show m0+t+1=2*n by omega]
  rw [ze,←sz,show m0+t=2*n-1 by omega,show m0+(t+2)=2*n+1 by omega] at p
  apply Guards.checks (2^b) M s (2*n) hP hs (by omega) (by omega)
  rw [Guards.clear,decide_eq_true_eq,Guards.guards,sq]
  exact p

end Sun.RowPacket

/-! ## Exact weighted finite differences of columns -/

namespace Sun.Chain
open Mixed Guards RowPacket

def pile (s n : ℕ) (f : Seq) := ∑ i ∈ Finset.range n, f i * (radix s:ℤ)^i

lemma pile_add (s n : ℕ) (f g : Seq) :
    pile s n (f+g) = pile s n f + pile s n g := by
  simp [pile,add_mul,Finset.sum_add_distrib]

lemma pile_sub (s n : ℕ) (f g : Seq) :
    pile s n (f-g) = pile s n f - pile s n g := by
  simp [pile,sub_mul,Finset.sum_sub_distrib]

lemma pile_mul (s n : ℕ) (f : Seq) (c : ℤ) :
    pile s n (times c f) = c*pile s n f := by
  simp [pile,times,mul_assoc,Finset.mul_sum]

lemma block_int (s n : ℕ) (g : ℕ → ℕ) :
    (block (radix s) n g:ℤ) = pile s n (fun j => (g j:ℤ)) := by
  unfold block pile
  push_cast
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

lemma of_block {s n : ℕ} {f : Seq} (h : ∀ i < n, 0 ≤ f i) :
    pile s n f = (block (radix s) n (fun j => (f j).toNat):ℤ) := by
  rw [block_int]
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only
  rw [Int.toNat_of_nonneg (h i (Finset.mem_range.mp hi))]

lemma plus_mark {s n : ℕ} {f : Seq} (h : ∀ i < n, -(2:ℤ)^s ≤ f i) :
    ((pile s n f + (flags s n:ℤ)).toNat:ℤ) =
      ∑ i ∈ Finset.range n, ((2:ℤ)^s + f i) * (radix s:ℤ)^i := by
  rw [flags_eq,markEq,block_int,add_comm,←pile_add]
  simp only [pile,Pi.add_apply,Nat.cast_pow,Nat.cast_ofNat]
  rw [Int.toNat_of_nonneg]
  refine Finset.sum_nonneg fun i hi => mul_nonneg ?_ (by positivity)
  have a := h i (Finset.mem_range.mp hi)
  omega

lemma block_cut (B a n : ℕ) (g : ℕ → ℕ) :
    block B (a+n) g = block B a g + B^a * block B n (fun j => g (a+j)) := by
  rw [block,Finset.sum_range_add,block,block,Finset.mul_sum]
  simp [pow_add,mul_assoc]

lemma block_drop (B a n : ℕ) (g : ℕ → ℕ) (hB : 0 < B)
    (h : ∀ i < a, g i < B) :
    block B (a+n) g / B^a = block B n (fun j => g (a+j)) := by
  rw [block_cut,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (less _ _ _ h),zero_add]

lemma block_take (B n w : ℕ) (g : ℕ → ℕ) (h : w ≤ n)
    (hb : ∀ i < w, g i < B) :
    block B n g % B^w = block B w g := by
  exact Eq.trans (short _ _ _ g h : block B n g % B^w = block B w g % B^w) (Nat.mod_eq_of_lt (less _ _ _ hb))

lemma pull_eq (s a n : ℕ) (f : Seq)
    (hf : ∀ i < a+n, 0 ≤ f i ∧ f i < 2^s) :
    pull s a n (pile s (a+n) f).toNat = pile s n (jump a f) := by
  let g (i : ℕ) := (f i).toNat
  have h (i : ℕ) (hi : i < a+n) : g i < radix s := by
    apply lt_trans _ (radixGt s)
    have e := (hf i hi).2
    unfold g
    apply Int.ofNat_lt.mp
    rw [Int.toNat_of_nonneg (hf i hi).1]
    exact_mod_cast e
  have p := of_block (s:=s) (f:=f) (n:=a+n) (fun i hi => (hf i hi).1)
  rw [pull,p,Int.toNat_natCast,Nat.shiftRight_eq_div_pow,Packet.mask_eq,
    Nat.and_two_pow_sub_one_eq_mod,pow_mul,pow_mul]
  change ((block (radix s) (a+n) g / (radix s)^a:ℕ):ℤ) -
      (block (radix s) (a+n) g % (radix s)^n:ℕ) = _
  rw [block_drop _ _ _ _ (by unfold radix;positivity) (fun i hi => h i (by omega)),
      block_take _ _ _ _ (by omega) (fun i hi => h i (by omega)),block_int,block_int,
      ←pile_sub]
  apply Finset.sum_congr rfl
  intro i hi
  have v := Finset.mem_range.mp hi
  simp only [Pi.sub_apply,g,Int.toNat_of_nonneg (hf (a+i) (by omega)).1,
    Int.toNat_of_nonneg (hf i (by omega)).1,jump,add_comm i a]
end Sun.Chain

namespace Sun.Chain
open Mixed Guards Packet RowPacket

lemma as_block (B k n : ℕ) : rowInt B k n = block B n (cap k) := by
  induction n with
  | zero => simp [rowInt,block]
  | succ n ih =>
    simp only [rowInt,block,Finset.sum_range_succ] at ih ⊢
    rw [ih]

lemma exp_limit (k n : ℕ) (hn : n ≤ 8100) : cap k n < 2^360 := bits_bound n k 90 (by decide) hn

lemma digit_max (k n : ℕ) (hn : n ≤ 8100) :
    cap k n < 2^width ∧ n*cap k n < 2^width := by
  have h := exp_limit k n hn
  have u := Nat.mul_le_mul hn h.le
  unfold width
  omega

lemma read_fields (s M j w v : ℕ) (g : ℕ → ℕ) (h : j+w ≤ M+1)
    (hs : ∀ n ≤ M, g n < 2^(s+1))
    (e : block (2^(s+1)) (M+1) g ≡ v [MOD 2^((s+1)*(M+1))]) :
    (pieces (s+1) v j w:ℤ) = pile s w (fun i => (g (j+i):ℤ)) := by
  let B := 2^(s+1)
  rw [pieces,mask_eq,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul,pow_mul]
  change ((v/B^j % B^w:ℕ):ℤ) = _
  have he := short B (M+1) (j+w) g h
  rw [pow_mul] at e
  have a := (e.symm.of_dvd (pow_dvd_pow B h)).trans he
  change v % B^(j+w) = block B (j+w) g % B^(j+w) at a
  rw [Nat.mod_eq_of_lt (less _ _ _ (fun i hi => hs i (by omega)))] at a
  rw [←Nat.mod_mul_right_div_self,←pow_add,a,block_drop _ _ _ _ (Nat.two_pow_pos _)
    (fun i hi => hs i (by omega))]
  exact block_int s w _

def part (j k : ℕ) : Seq := fun i => (cap k (j+i):ℤ)

lemma read_plain {M j w : ℕ} (k : ℕ) (h : j+w ≤ M+1) (hu : M ≤ 8100) :
    plain M j w k = pile bits w (part j k) := by
  apply read_fields bits _ _ _ _ (cap k) h (fun i hi => (digit_max k i (by omega)).1)
  rw [cols_eq _ _ _ (by decide),←as_block,pow_mul]
  exact (packCorrect _ _ _ (by decide)).symm

/-! The weight of field j is its index j. For each of thirteen bits, a
periodic mask selects just the fields whose indices have that bit set.
The sum of the shifted selections gives all weighted entries at once. -/

open Finset

lemma packet_bit {n i : ℕ} :
    n.testBit i = decide (2^i ≤ n % 2^(i+1)) := by
  have h := Nat.mod_lt n (Nat.two_pow_pos (i+1))
  have e := Nat.testBit_mod_two_pow n (i+1) i
  rw [decide_eq_true (show i < i+1 by omega),Bool.true_and] at e
  rw [←e]
  by_cases z : 2^i ≤ n%2^(i+1)
  · rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt z h,decide_eq_true z]
  rw [Nat.testBit_lt_two_pow (lt_of_not_ge z),decide_eq_false z]

lemma binary_sum (n d : ℕ) :
    (∑ i ∈ range d, if n.testBit i then 2^i else 0) = n%2^d := by
  induction d with
  | zero => simp [Nat.mod_one]
  | succ d ih =>
    rw [sum_range_succ,ih,packet_bit]
    simp only [decide_eq_true_eq]
    rw [←Nat.mod_mod_of_dvd n (pow_dvd_pow 2 (Nat.le_succ d))]
    let t := n%2^(d+1)
    change t%2^d + (if 2^d ≤ t then 2^d else 0) = t
    have h : t < 2^(d+1) := Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [pow_succ] at h
    by_cases z : 2^d ≤ t
    · have v : t%2^d = t-2^d := by
        calc
          _ = (t-2^d+2^d)%2^d := by rw [Nat.sub_add_cancel z]
          _ = t-2^d := by rw [Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
      rw [if_pos z,v,Nat.sub_add_cancel z]
    rw [if_neg z,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]

lemma indexMask_read (c w j u i : ℕ) (hu : u<c) (hj : j<w) :
    (indexMask c w i).testBit (u+c*j) = j.testBit i := by
  let p := 2^(i+1)
  let h := c*2^i
  let v := mask h <<< h
  let d := c*p
  have hd : d=h+h := by unfold d p h; rw [pow_succ,←Nat.mul_assoc,mul_two]
  have dp : 0<d := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  have w2 : 2 ≤ 2^d := Nat.one_lt_two_pow dp.ne'
  have val : v < 2^d := by
    rw [hd,pow_add]
    simpa only [v,mask_eq,Nat.shiftLeft_eq] using
      Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.two_pow_pos h) (by decide : 0<1)) (Nat.two_pow_pos h)
  have e : indexMask c w i = block (2^d) (w/p+1) (fun _ => v) := by
    change mask (d*(w/p+1)) / mask d * v = _
    rw [block,←sum_mul,Nat.geomSum_eq w2,mask_eq,mask_eq,pow_mul]
  let a := j%p
  let b := j/p
  have ah : a < p := Nat.mod_lt _ (Nat.two_pow_pos _)
  have bh : b < w/p+1 := Nat.lt_succ_of_le (Nat.div_le_div_right hj.le)
  have t : u+c*a < d := by
    have g := Nat.mul_le_mul_left c ah
    rw [Nat.mul_succ] at g
    unfold d
    omega
  have y : u+c*j = (u+c*a)+d*b := by
    have f : a+p*b=j := Nat.mod_add_div j p
    rw [show d*b=c*(p*b) from Nat.mul_assoc _ _ _,Nat.add_assoc,←Nat.mul_add,f]
  rw [e,y,partbit (fun _ _ => val) bh t]
  change (mask h <<< h).testBit (u+c*a) = j.testBit i
  rw [Nat.testBit_shiftLeft,mask_eq,Nat.testBit_two_pow_sub_one,packet_bit]
  by_cases z : 2^i ≤ a
  · have hz : h ≤ c*a := Nat.mul_le_mul_left c z
    have ht : u+c*a-h<h := by omega
    rw [decide_eq_true ht,decide_eq_true (show u+c*a≥h by omega),decide_eq_true z]
    rfl
  have l : a+1 ≤ 2^i := by omega
  have g := Nat.mul_le_mul_left c l
  rw [Nat.mul_succ] at g
  have x : ¬ u+c*a ≥ h := by unfold h;omega
  rw [decide_eq_false x,Bool.false_and,decide_eq_false z]

lemma select_mask (c w : ℕ) (f : ℕ → ℕ) (hc : 0<c) (hf : ∀ j<w, f j < 2^c) (i : ℕ) :
    block (2^c) w f &&& indexMask c w i =
      block (2^c) w (fun j => if j.testBit i then f j else 0) := by
  have v (j : ℕ) (hj : j<w) : (if j.testBit i then f j else 0) < 2^c := by
    split
    · exact hf j hj
    exact Nat.two_pow_pos _
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and]
  by_cases h : t<c*w
  · let u := t%c
    let j := t/c
    have a : u < c := Nat.mod_lt _ hc
    have b : j < w := (Nat.div_lt_iff_lt_mul hc).mpr (by rwa [mul_comm])
    have e : t=u+c*j := (Nat.mod_add_div _ _).symm
    rw [e,partbit hf b a,indexMask_read c w j u i a b,partbit v b a]
    cases j.testBit i <;> simp
  rw [cutoff hf (by omega),cutoff v (by omega),Bool.false_and]

lemma weighted_exact (c w : ℕ) (f : ℕ → ℕ) (hc : 0<c) (hw : w≤8101)
    (hf : ∀ j<w, f j < 2^c) :
    weighted c w (block (2^c) w f) = block (2^c) w (fun j => j*f j) := by
  rw [weighted,addUpEq]
  simp only [select_mask c w f hc hf]
  simp only [block,Nat.shiftLeft_eq,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have h : j < 2^13 := lt_of_lt_of_le (mem_range.mp hj) (by omega)
  have z := (binary_sum j 13).trans (Nat.mod_eq_of_lt h)
  calc
    _ = (2^c)^j*((∑ i ∈ range 13, if j.testBit i then 2^i else 0)*f j) := by
      rw [sum_mul,mul_sum]
      apply sum_congr rfl
      intro i _
      split <;> ring
    _ = _ := by rw [z]

lemma read_wt {M j w : ℕ} (k : ℕ) (h : j+w ≤ M+1) (hu : M ≤ 8100) :
    wt M j w k = pile bits w (scale (part j k)) := by
  let f (i : ℕ) := cap k (j+i)
  have u : ∀ i<w, f i < 2^width := fun i hi => (digit_max k _ (by omega : j+i ≤ 8100)).1
  have e : plain M j w k = (block (2^width) w f:ℤ) := by
    rw [read_plain k h hu]
    exact (block_int bits w f).symm
  have g : w≤8101 := by omega
  rw [wt,e,Int.toNat_natCast,weighted_exact _ _ _ (by decide) g u]
  change (block (radix bits) w (fun i => i*f i) : ℤ) = _
  rw [block_int]
  congr 1
end Sun.Chain

/-! ## Checking comparisons of ratios by integer products -/

namespace Sun.Hess.Grid
open Sun.Chain Sun.Guards Sun.RowPacket Sun.Mixed Sun.Packet
variable {k t j w : ℕ}

def entries (k : ℕ) (x : ℤ) (j : ℕ) : Seq :=
  times baseQ (part (j+1) k) - times x (part j k)

lemma judge_true {f : Seq} (h : ∀ i < w, -(2:ℤ)^gridBits ≤ f i ∧ f i < 2^gridBits)
    (a : judge w (pile gridBits w f)) (i : ℕ) (hi : i < w) : 0 ≤ f i := by
  simp only [judge,decide_eq_true_eq,flags_eq] at a
  exact Guards.nonneg gridBits w _ _ h
    (by rw [←flags_eq]; exact plus_mark (fun j hj => (h j hj).1)) a i hi

lemma read_grid (k : ℕ) (h : j+w ≤ 2001) :
    strip k j w = pile gridBits w (part j k) := by
  unfold strip
  apply read_fields gridBits 2000 j w _ (cap k) h
  · intro i hi
    exact (bits_bound i k 45 (by decide) (by omega)).trans_le (by decide)
  rw [cols_eq _ _ _ (by decide),←as_block,pow_mul]
  exact (packCorrect _ _ _ (by decide)).symm

lemma sample (k : ℕ) (l : j ≤ 2000) : strip k j 1 = (cap k j : ℤ) := by
  rw [read_grid k (by omega)]
  simp [pile,part]

lemma scan_eq (k : ℕ) (x : ℤ) (hj : j+w ≤ 2000) :
    compare k x j w = pile gridBits w (entries k x j) := by
  rw [compare,read_grid k (by omega),read_grid k (by omega),
    entries,pile_sub,pile_mul,pile_mul]

lemma warp (k : ℕ) (x : ℤ) (j i : ℕ) :
    entries k x j i = baseQ*cap k (j+i+1) - x*cap k (j+i) := by
  simp only [entries,Pi.sub_apply,times,part,show j+1+i=j+i+1 by omega]

lemma entry_bound (k : ℕ) {x : ℤ} (p : 0 ≤ x) (q : x ≤ 2097152)
    (hj : j+w ≤ 2000) (i : ℕ) (hi : i<w) :
    |entries k x j i| < (2:ℤ)^gridBits := by
  have h (a : ℕ) (z : ℤ) (ha : a ≤ 2000) (hz : z ≤ 2097152) :
      z*(cap k a:ℤ) < 2^gridBits := by
    have g : (cap k a:ℤ) ≤ 2^180 := by
      exact_mod_cast (bits_bound a k 45 (by decide) (by omega)).le
    exact (mul_le_mul hz g (by positivity) (by norm_num)).trans_lt (by decide)
  have u := h (j+i+1) baseQ (by omega) (by decide)
  have v := h (j+i) x (by omega) q
  have l : 0 ≤ baseQ * (cap k (j+i+1):ℤ) := mul_nonneg (by decide) (by positivity)
  have r : 0 ≤ x * (cap k (j+i):ℤ) := mul_nonneg p (by positivity)
  rw [warp,abs_lt]
  omega
end Sun.Hess.Grid

/-! ## Initial cases for short columns -/

namespace Sun.Centered
open Mixed

def values (k n h : ℕ) : ℤ := if h ≤ n then bySize k (n-h) else 0

def fastZ (k n : ℕ) : ℕ → ℕ → ℤ
  | 0, h => values k n h
  | r+1, h => fastZ k n r h - fastZ k n r (h+1)

lemma quickEq (k n r h : ℕ) :
    fastZ k n r h = z k r ((n:ℤ)-h) := by
  induction r generalizing h with
  | zero =>
    simp only [fastZ,values,z,sizeCorrect]
    split_ifs <;> first | omega | simp
  | succ r ih =>
    rw [fastZ, ih, ih, z,show (n:ℤ)-↑(h+1)=(n:ℤ)-h-1 by omega]

-- A single small column replaces a rectangular table.  The second backward
-- difference has just one possible negative position. For fixed n the
-- recurrence in k can encounter that position only when k = n-1.
def sevens : List ℕ := [7,6,10,4,6]

lemma cut7 : Cut 7 2 sevens := by
  have a : Cut 3 2 [6] := single.pair
  have b : Cut 4 2 [4,6] := a.next (by decide)
  have c : Cut 5 2 [10,4,6] := b.next (by decide)
  have d : Cut 6 2 [6,10,4,6] := c.next (by decide)
  exact d.next (by decide)

lemma from9 (n : ℕ) (hn : 9 ≤ n) : 1 ≤ z 7 2 n := by
  let f : Seq := fun t => canon (9+t) (fun i => fastZ 7 i 2 0 - 1)
  have eq : f = seq 7 2 9 - (fun _ => 1 : Seq) := by
    ext t
    simp only [f,canonEq,quickEq,seq,Pi.sub_apply,Nat.cast_zero,sub_zero]
    push_cast
    rfl
  have hc : Kills sevens (fun _ => 1) := by
    change Kills sevens.tail (jump 7 (fun _ => 1))
    rw [show jump 7 (fun _ => 1) = 0 by ext; simp [jump]]
    exact Kills.zero _
  have h : Kills sevens f := by
    rw [eq]
    exact (cut7 9 (by decide)).sub hc
  have hv : initial sevens f = true := by unfold f; decide +kernel
  have e := positive sevens f h hv (n-9)
  rw [eq, Pi.sub_apply, seq, show (9:ℤ)+↑(n-9)=↑n by omega] at e
  exact sub_nonneg.mp e

def allowance (k n : ℕ) : ℤ :=
  if n = 1 then -1 else if k+1 < n then 1 else 0

lemma at_seven (n : ℕ) : allowance 7 n ≤ z 7 2 n := by
  by_cases h : 9 ≤ n
  · exact le_trans (by unfold allowance; split_ifs <;> omega) (from9 n h)
  have b : allBelow (fun t => decide (allowance 7 t ≤ fastZ 7 t 2 0)) 9 = true := by
    decide +kernel
  have u := of_decide_eq_true (allBelowEq _ _ b n (by omega))
  simpa only [quickEq,Nat.cast_zero,sub_zero] using u

theorem second_seven (k n : ℕ) (hk : 7 ≤ k) : allowance k n ≤ z k 2 n := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    induction k, hk using Nat.le_induction with
    | base => exact at_seven n
    | succ k hk prev =>
      rw [z_more]
      by_cases u : n < k+1
      · rw [z_neg (k+1) 2 ((n:ℤ)-↑(k+1:ℕ)) (by omega), add_zero]
        apply le_trans _ prev
        unfold allowance
        split_ifs <;> omega
      have v := ih (n-(k+1)) (by omega) (k+1) (by omega)
      rw [show (n:ℤ)-↑(k+1:ℕ)=↑(n-(k+1)) by omega]
      apply le_trans _ (add_le_add prev v)
      unfold allowance
      split_ifs <;> omega

lemma second_positive (k n : ℕ) (hk : 7 ≤ k) : 0 ≤ z k 2 (n+2:ℕ) := by
  refine le_trans ?_ (second_seven k (n+2) hk)
  unfold allowance
  split_ifs <;> omega
end Sun.Centered

/-! ## Unrestricted partition counts and the upper half of the coefficients -/

namespace Sun
open OMA.S_mo_479342

lemma gapAppend (k a n : ℕ) (ha : 2 ≤ a) (hk : a ≤ k) :
    gap k n ≤ gap k (n+a) := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    have hn : 1 ≤ k := by omega
    by_cases h : a = k+1
    · subst a
      rw [gapStep k (n+(k+1)) hn, if_pos (by omega), Nat.add_sub_cancel]
      omega
    · induction n using Nat.strong_induction_on with
      | h n ih' =>
        rw [gapStep k n hn, gapStep k (n+a) hn]
        apply Nat.add_le_add (ih _ (by omega))
        by_cases hj : k+1 ≤ n
        · rw [if_pos hj, if_pos (by omega), show n+a-(k+1) = n-(k+1)+a by omega]
          exact ih' _ (by omega)
        · rw [if_neg hj]; omega

lemma gapIncrease (k n s : ℕ) (hk : 3 ≤ k) (hs : 2 ≤ s) :
    gap k n ≤ gap k (n+s) := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases h : s ≤ 3
    · exact gapAppend _ _ _ hs (by omega)
    · have h1 := ih (s-2) (by omega) (by omega)
      have h2 := gapAppend k 2 (n+(s-2)) (by omega) (by omega)
      rw [show n+(s-2)+2=n+s by omega] at h2
      exact h1.trans h2
end Sun

namespace Sun

lemma massExplicit (k n j : ℕ) (hj : j ≤ n) :
    mass k n j = ∑ i ∈ Finset.range j, (i+1)*cap k (n-(i+1)) := by
  induction j with
  | zero => simp [mass]
  | succ j ih =>
    rw [mass,if_pos hj,ih (by omega),Finset.sum_range_succ]

lemma firstMark (n s : ℕ) (hs : s ≤ n) :
    (n+1-s) * ∑ a ∈ Finset.range s, parts a ≤ n * parts n := by
  have e := massBound n n
  rw [massExplicit n n n le_rfl, ← Finset.sum_range_reflect] at e
  rw [Finset.mul_sum]
  apply le_trans _ e
  apply le_trans _ (Finset.sum_le_sum_of_subset (Finset.range_mono hs))
  apply Finset.sum_le_sum
  intro a ha
  have ha' := Finset.mem_range.mp ha
  rw [show n-(n-1-a+1) = a by omega,capFull (by omega : a ≤ n)]
  exact Nat.mul_le_mul_right _ (by omega)

lemma secondMark (c s i : ℕ) (hi : i+s ≤ c) :
    (3*(c+1-s)*i*(i+1)) * (∑ a ∈ Finset.range s, parts a) ≤
      6*c*mass c c i + (i*(i+1)*(2*i+1))*(∑ a ∈ Finset.range s, parts a) := by
  induction i with
  | zero => simp
  | succ i ih =>
    let S := ∑ a ∈ Finset.range s, parts a
    have hx := firstMark (c-(i+1)) s (by omega)
    have hy : (c-(i+1)+1-s)*S ≤ c * cap c (c-(i+1)) := by
      rw [capFull (Nat.sub_le c (i+1))]
      exact hx.trans (Nat.mul_le_mul_right _ (by omega))
    have hz := Nat.mul_le_mul_left (6*(i+1)) hy
    have he : c+1-s = (c-(i+1)+1-s)+(i+1) := by omega
    rw [mass,if_pos (by omega)]
    have hv := ih (by omega)
    rw [he] at hv ⊢
    dsimp [S] at hz
    linarith only [hv, hz]

lemma demandLarge (c : ℕ) (hc : 324 ≤ c) :
    2 * ∑ a ∈ Finset.range (offset c), parts a ≤ parts c := by
  let i := c-offset c
  have hu : i+offset c = c := by unfold i offset; omega
  have hx := secondMark c (offset c) i (le_of_eq hu)
  rw [show c+1-offset c = i+1 by omega] at hx
  let S := ∑ a ∈ Finset.range (offset c), parts a
  have he : i*(i+1)*(i+2)*S ≤ 6*c*mass c c i := by
    unfold S
    linarith only [hx]
  have hi : c-1 ≤ 3*i := by unfold i offset; omega
  have hi' : c+2 ≤ 3*(i+1) := by omega
  have ha : c*c ≤ 9*i*(i+1) := by
    have h := Nat.mul_le_mul hi hi'
    let u := c-1
    have hu' : c=u+1 := by unfold u; omega
    change u*(c+2) ≤ _ at h
    rw [hu'] at h ⊢
    have huu : 1 ≤ u := by omega
    nlinarith only [h,huu]
  have hb : 12*c*c ≤ i*(i+1)*(i+2) := by
    have h := Nat.mul_le_mul ha (show 324 ≤ 3*(i+2) by omega)
    linarith only [h]
  have hm : mass c c i ≤ c*parts c :=
    (massMono c c (show i ≤ c by omega)).trans (massBound c c)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 6*c*c by positivity)
  calc
    _ = 12*c*c*S := by dsimp [S]; ring
    _ ≤ i*(i+1)*(i+2)*S := Nat.mul_le_mul_right _ hb
    _ ≤ 6*c*mass c c i := he
    _ ≤ 6*c*(c*parts c) := Nat.mul_le_mul_left _ hm
    _ = _ := by ring

theorem demandBound (c : ℕ) (hc : 23 ≤ c) :
    2 * ∑ a ∈ Finset.range (offset c), parts a ≤ parts c := by
  by_cases h : c < 324
  · exact demandMid c hc h
  · exact demandLarge c (by omega)
end Sun

namespace Sun

def slots (k y : ℕ) : ℕ :=
  (if 3*k+2 ≤ 2*y ∧ 2*y ≤ 4*k+3 then 1 else 0) +
  (if 3*k+2 ≤ 2*y+1 ∧ 2*y+1 ≤ 4*k+3 then 1 else 0) +
  (if k=1 ∧ y=4 then 1 else 0)

lemma slotCap (k y : ℕ) : slots k y ≤ 2 := by
  unfold slots
  split_ifs <;> omega

lemma slotZero (d a c : ℕ) (hd : 1 ≤ d)
    (h : 2*c ≤ 3*a+d ∨ c ≤ a ∨ offset c ≤ a ∨ 2*c ≤ d) :
    slots (d+a) (d+c) = 0 := by
  unfold offset at h
  unfold slots
  split_ifs <;> omega

def smallP (n : ℕ) := digit (2^26) (packed (2^26) 23 23) n

lemma smallPEq (n : ℕ) (h : n ≤ 23) : smallP n = parts n := by
  rw [smallP,digitPacked _ _ _ _ (by decide) h, capFull h]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem smallCheck :
    allBelow (fun c => allBelow (fun u =>
      decide (addUp (fun a => smallP a * slots (u+1+a) (u+1+c)) c ≤ smallP c))
      (2*c)) 23 = true := by
  decide +kernel

lemma smallDemand (c d : ℕ) (hc : c < 23) (hd : 1 ≤ d) :
    (∑ a ∈ Finset.range c, parts a * slots (d+a) (d+c)) ≤ parts c := by
  by_cases h : 2*c ≤ d
  · simp [slotZero d _ c hd (Or.inr (Or.inr (Or.inr h)))]
  have hv := allBelowEq _ _ (allBelowEq _ _ smallCheck c hc) (d-1) (by omega)
  simp only [Nat.sub_add_cancel hd,decide_eq_true_eq,addUpEq] at hv
  rw [smallPEq c (by omega)] at hv
  refine le_trans (Finset.sum_le_sum ?_) hv
  intro a ha
  have := Finset.mem_range.mp ha
  rw [smallPEq a (by omega)]

lemma sumTrim (f : ℕ → ℕ) (j s : ℕ) (hz : ∀ i, s ≤ i → f i = 0) :
    ∑ i ∈ Finset.range j, f i ≤ ∑ i ∈ Finset.range s, f i := by
  by_cases h : j ≤ s
  · exact Finset.sum_le_sum_of_subset (Finset.range_mono h)
  · apply le_of_eq
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro x _ hx
    exact hz _ (by simp only [Finset.mem_range] at hx; omega)

theorem slotsBound (c d j : ℕ) (hd : 1 ≤ d) :
    (∑ a ∈ Finset.range j, parts a * slots (d+a) (d+c)) ≤ parts c := by
  by_cases h : c < 23
  · refine (sumTrim _ _ c ?_).trans (smallDemand c d h hd)
    intro i hi
    rw [slotZero d i c hd (by omega),mul_zero]
  · refine (sumTrim _ _ (offset c) ?_).trans (le_trans ?_ (demandBound c (by omega)))
    · intro i hi
      rw [slotZero d i c hd (by omega),mul_zero]
    · rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro a ha
      rw [mul_comm 2]
      exact Nat.mul_le_mul_left _ (slotCap _ _)
end Sun

namespace Sun
open OMA.S_mo_479342

lemma gapMonoCap {k l n : ℕ} (hk : 1 ≤ k) (h : k ≤ l) :
    gap k n ≤ gap l n := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases he : k=l+1
    · rw [he]
    · rw [gapStep l n (by omega)]
      exact (ih (by omega)).trans (Nat.le_add_right _ _)

lemma gapSizeOne (k : ℕ) (hk : 1 ≤ k) : gap k 1 = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k=0
    · subst k; simp [gap,capOne]
    · rw [gapStep k 1 (by omega), if_neg (by omega), ih (by omega), add_zero]

lemma gapLift (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    gap k n ≤ gap (k+1) (n+1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k=0
    · subst k; simp [gap,capOne,show n ≠ 0 by omega]
    · rw [gapStep k n (by omega), gapStep (k+1) (n+1) (by omega)]
      apply Nat.add_le_add (ih (by omega))
      by_cases hz : k+1 ≤ n
      · rw [if_pos hz,if_pos (by omega),show n+1-(k+1+1)=n-(k+1) by omega]
        exact gapMonoCap (by omega) (by omega)
      · rw [if_neg hz]; omega

lemma gapThreeOdd (n : ℕ) (hn : 3 ≤ n) (ho : n%2=1) :
    gap 3 n = gap 3 (n-3) := by
  have e : gap 2 n = 0 := by
    rw [gap, if_neg (by omega)]
    unfold cap
    rw [twoParts,twoParts]
    omega
  rw [show 3=2+1 by rfl, gapStep 2 n (by omega),e,if_pos hn,zero_add]

lemma gapFourOdd (n : ℕ) (hn : 3 ≤ n) (ho : n%2=1) :
    gap 4 n = gap 4 (n-3) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have e (v : ℕ) : gap 4 v = gap 3 v + if 4 ≤ v then gap 4 (v-4) else 0 :=
      gapStep 3 v (by decide)
    rw [e n, e (n-3),gapThreeOdd n hn ho]
    by_cases h : n ≥ 7
    · rw [if_pos (by omega),if_pos (by omega),ih (n-4) (by omega) (by omega) (by omega),
          show n-4-3=n-3-4 by omega]
    · rw [if_neg (show ¬ 4 ≤ n-3 by omega)]
      by_cases a : 4 ≤ n
      · rw [if_pos a,show n-4=1 by omega,gapSizeOne 4 (by decide)]
      · rw [if_neg a]

lemma gapFourLe (n : ℕ) (ho : n%2=1) : gap 4 n ≤ gap 4 (n+1) := by
  by_cases h : n=1
  · rw [h,gapSizeOne 4 (by decide)]; omega
  rw [gapFourOdd n (by omega) ho]
  have e := gapAppend 4 4 (n-3) (by decide) (by decide)
  rwa [show n-3+4=n+1 by omega] at e

lemma gapFiveBase (n : ℕ) (hn : n ≤ 9) (ho : n%2=1) : gap 5 n ≤ gap 5 (n+1) := by
  have e (v : ℕ) (hv : v ≤ 10) : cap 5 v = digit 4096 (packed 4096 10 5) v :=
    (digitPacked 4096 10 5 v (by decide) hv).symm
  rw [gap,gap,e n (by omega),e (n-1) (by omega),e (n+1) (by omega),
      Nat.add_sub_cancel,e n (by omega)]
  interval_cases n <;> first | omega | decide

lemma gapFiveLe (n : ℕ) (ho : n%2=1) : gap 5 n ≤ gap 5 (n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 9
    · exact gapFiveBase n h ho
    have h1 := ih (n-10) (by omega) (by omega)
    have e (v : ℕ) (hv : 5 ≤ v) : gap 5 v = gap 4 v + gap 5 (v-5) := by
      have g := gapStep 4 v (by decide)
      rw [if_pos hv] at g
      exact g
    have f (v : ℕ) (hv : 4 ≤ v) : gap 4 v = gap 3 v + gap 4 (v-4) := by
      have g := gapStep 3 v (by decide)
      rw [if_pos hv] at g
      exact g
    rw [e n (by omega),e (n+1) (by omega),e (n-5) (by omega),e (n+1-5) (by omega),
      gapFourOdd n (by omega) ho, gapFourOdd (n+1-5) (by omega) (by omega),
      f (n+1) (by omega), f (n-5) (by omega)]
    have h2 := gapIncrease 3 (n-5) 6 (by omega) (by omega)
    have h3 := gapAppend 4 2 (n-5-4) (by omega) (by omega)
    rw [show n-5+6=n+1 by omega] at h2
    rw [show n-5-4+2=n+1-5-3 by omega] at h3
    rw [show n+1-4=n-3 by omega, show n-5-5=n-10 by omega, show n+1-5-5=n-10+1 by omega]
    omega
end Sun

namespace Sun
open OMA.S_mo_479342

lemma capSlide (k w u : ℕ) (hk : 1 ≤ k) :
    cap k w = (∑ r ∈ Finset.range u, if r ≤ w then gap k (w-r) else 0) +
      if u ≤ w then cap k (w-u) else 0 := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : u < w
    · rw [if_pos (by omega),if_pos (by omega),if_pos (show u+1 ≤ w by omega), gap, if_neg (by omega),
          show w-u-1=w-(u+1) by omega]
      have hu := capMono k (w-(u+1)) hk
      rw [show w-(u+1)+1=w-u by omega] at hu
      omega
    · by_cases e : w=u
      · subst w
        simp
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma capToGaps (k w : ℕ) :
    cap (k+1) w =
      ∑ r ∈ Finset.range (k+2), if r ≤ w then gap (k+2) (w-r) else 0 := by
  have e := capSlide (k+2) w (k+2) (by omega)
  have t := capStep (k+1) w
  exact Nat.add_right_cancel (t.symm.trans e)

def slotKey (k r : ℕ) := if k=1 ∧ r=0 then 9 else 3*k+2+r

lemma slotKeyInj (k i j : ℕ) (hi : i < k+2) (hj : j < k+2)
    (h : slotKey k i = slotKey k j) : i=j := by
  unfold slotKey at h
  split_ifs at h <;> omega

lemma paid (k n r : ℕ) (hk : 1 ≤ k) (hr : r < k+2)
    (hs : 3*k+2+r ≤ 2*n) (hnz : gap (k+2) (2*n-(3*k+2+r)) ≠ 0) :
    k ≤ slotKey k r / 2 ∧ slotKey k r / 2 ≤ n ∧
    gap (k+2) (2*n-(3*k+2+r)) ≤
      gap (slotKey k r / 2) (2*(n-slotKey k r / 2)) := by
  by_cases he : k=1 ∧ r=0
  · obtain ⟨rfl,rfl⟩ := he
    have hh : 3 ≤ 2*n-(3*1+2+0) := by
      by_contra! h
      rw [show 2*n-(3*1+2+0)=1 by omega, gapSizeOne _ (by omega)] at hnz
      contradiction
    rw [slotKey,if_pos (by decide)]
    refine ⟨by omega,by omega,?_⟩
    rw [gapThreeOdd _ hh (by omega),show 2*n-(3*1+2+0)-3=2*(n-9/2) by omega]
    exact gapMonoCap (by decide) (by decide)
  rw [slotKey,if_neg he]
  refine ⟨by omega,by omega,?_⟩
  by_cases hv : (3*k+2+r)%2=0
  · rw [show 2*n-(3*k+2+r)=2*(n-(3*k+2+r)/2) by omega]
    exact gapMonoCap (by omega) (by omega)
  · rw [show 2*(n-(3*k+2+r)/2)=2*n-(3*k+2+r)+1 by omega]
    by_cases hm : k+3 ≤ (3*k+2+r)/2
    · exact (gapLift (k+2) _ (by omega) (by omega)).trans (gapMonoCap (by omega) hm)
    · have hw : (3*k+2+r)/2=k+2 := by omega
      rw [hw]
      have hc : k=1 ∨ k=2 ∨ k=3 := by omega
      rcases hc with rfl|rfl|rfl
      · have e : 2*n-(3*1+2+r)=1 ∨ 3 ≤ 2*n-(3*1+2+r) := by omega
        rcases e with e|e
        · rw [e, gapSizeOne _ (by omega)]; omega
        · rw [gapThreeOdd _ e (by omega)]
          have h := gapIncrease 3 (2*n-(3*1+2+r)-3) 4 (by decide) (by decide)
          rwa [show 2*n-(3*1+2+r)-3+4=2*n-(3*1+2+r)+1 by omega] at h
      · exact gapFourLe _ (by omega)
      · exact gapFiveLe _ (by omega)

def occupant (d k r : ℕ) := (slotKey k r/2-d, slotKey k r%2)

def seat (d n k : ℕ) (p : ℕ × ℕ) :=
  if (3*k+2 ≤ 2*(d+p.1)+p.2 ∧ 2*(d+p.1)+p.2 ≤ 4*k+3) ∨
    (k=1 ∧ 2*(d+p.1)+p.2=9) then gap (d+p.1) (2*(n-(d+p.1))) else 0

lemma seatPaid (d k n r : ℕ) (hd : 1 ≤ d) (hk : d ≤ k) (hr : r < k+2)
    (hs : 3*k+2+r ≤ 2*n) (hnz : gap (k+2) (2*n-(3*k+2+r)) ≠ 0) :
    occupant d k r ∈ Finset.range (n-d+1) ×ˢ Finset.range 2 ∧
    gap (k+2) (2*n-(3*k+2+r)) ≤ seat d n k (occupant d k r) := by
  obtain ⟨hl,hu,hv⟩ := paid k n r (by omega) hr hs hnz
  simp only [occupant, Finset.mem_product,Finset.mem_range,seat]
  simp only [Nat.add_sub_of_le (show d ≤ slotKey k r/2 by omega),
    show 2*(slotKey k r/2)+slotKey k r%2=slotKey k r by omega]
  rw [if_pos (by unfold slotKey; split <;> omega)]
  exact ⟨⟨by omega,by omega⟩,hv⟩

lemma seatSum (d k n c : ℕ) :
    (∑ e ∈ Finset.range 2, seat d n k (c,e)) =
      slots k (d+c) * gap (d+c) (2*(n-(d+c))) := by
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero]
  simp only [seat,slots,add_zero,zero_add]
  split_ifs <;> omega

lemma transfer {α β : Type} [DecidableEq β] (s : Finset α) (t : Finset β)
    (f : α → ℕ) (g : β → ℕ) (p : α → β)
    (inj : ∀ i ∈ s, ∀ j ∈ s, p i = p j → i = j)
    (hle : ∀ i ∈ s, f i ≠ 0 → p i ∈ t ∧ f i ≤ g (p i)) :
    ∑ i ∈ s, f i ≤ ∑ j ∈ t, g j := by
  let v := s.filter (fun i => f i ≠ 0)
  have eq : ∑ i ∈ v, f i = ∑ i ∈ s, f i := Finset.sum_filter_of_ne (fun _ _ h => h)
  rw [← eq]
  have hf : Set.InjOn p v := by
    intro i hi j hj h
    exact inj i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 h
  calc
    _ ≤ ∑ i ∈ v, g (p i) := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hi
      exact (hle i h1 h2).2
    _ = ∑ i ∈ v.image p, g i := (Finset.sum_image hf).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset
      intro j hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hi
      exact (hle i h1 h2).1

lemma capTransport (d k n : ℕ) (hd : 1 ≤ d) (hk : d ≤ k) (hm : 3*k+2 ≤ 2*n) :
    cap (k+1) (2*n-(3*k+2)) ≤
    ∑ c ∈ Finset.range (n-d+1), slots k (d+c) * gap (d+c) (2*(n-(d+c))) := by
  rw [capToGaps]
  simp_rw [← seatSum]
  rw [← Finset.sum_product]
  apply transfer _ _ _ _ (occupant d k)
  · intro i hi j hj he
    have h1 := Finset.mem_range.mp hi
    have h2 := Finset.mem_range.mp hj
    apply slotKeyInj k i j h1 h2
    simp only [occupant,Prod.mk.injEq] at he
    have t (u : ℕ) : d ≤ slotKey k u / 2 := by unfold slotKey; split <;> omega
    have := t i
    have := t j
    omega
  · intro r hr h
    have h1 := Finset.mem_range.mp hr
    split at h
    · rename_i h2
      rw [if_pos h2,show 2*n-(3*k+2)-r=2*n-(3*k+2+r) by omega] at *
      exact seatPaid d k n r hd hk h1 (by omega) h
    · contradiction
end Sun

namespace Sun
open OMA.S_mo_479342

def cost (n k : ℕ) : ℕ :=
  if 3*k+2 ≤ 2*n then cap (k+1) (2*n-(3*k+2)) else 0

theorem payAll (n d : ℕ) (hd : 1 ≤ d) :
    (∑ a ∈ Finset.range (n-d+1), parts a * cost n (d+a)) ≤
      ∑ c ∈ Finset.range (n-d+1), parts c * gap (d+c) (2*(n-(d+c))) := by
  let I := Finset.range (n-d+1)
  let v (c : ℕ) := gap (d+c) (2*(n-(d+c)))
  calc
    _ ≤ ∑ a ∈ I, parts a * ∑ c ∈ I, slots (d+a) (d+c) * v c := by
      apply Finset.sum_le_sum
      intro a _
      apply Nat.mul_le_mul_left
      unfold cost
      split
      · exact capTransport d (d+a) n hd (by omega) (by omega)
      · omega
    _ = ∑ c ∈ I, (∑ a ∈ I, parts a * slots (d+a) (d+c)) * v c := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro c _
      exact Nat.mul_le_mul_right _ (slotsBound c d _ hd)

lemma coreDiff (n k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) :
    coreCount (2*n) k - coreCount (2*n+1) (k+1) =
    (gap k (2*(n-k)) : ℤ) - cost n k := by
  have h : coreCount (2*n) k = cap k (2*(n-k)) := by
    simp only [coreCount,cap,show 2*(n-k)+k=2*n-k by omega]
  rw [h]
  by_cases he : k=n
  · subst n
    simp only [coreCount, Nat.add_sub_add_right,
      pnkZero (2*k-k) (k+1) (by omega), Int.ofNat_zero, cost,if_neg (show ¬ 3*k+2 ≤ 2*k by omega),
      tsub_self, mul_zero, gapEmpty, capEmpty]
  · have u : coreCount (2*n+1) (k+1) = cap (k+1) (2*(n-k)-1) := by
      simp only [coreCount, Nat.add_sub_add_right, cap,show 2*(n-k)-1+(k+1)=2*n-k by omega]
    rw [u,capStep k (2*(n-k)-1),gap,if_neg (show 2*(n-k) ≠ 0 by omega),cost,
       show 2*(n-k)-1-(k+1)=2*n-(3*k+2) by omega]
    have hv := capMono k (2*(n-k)-1) hk
    rw [show 2*(n-k)-1+1=2*(n-k) by omega] at hv
    split_ifs <;> omega

def shifted (m i k : ℕ) : ℤ :=
  (coreCount m k - coreCount (m+1) (k+1)) * (pnk m (i+2-k) : ℤ)

lemma lowerByShift (m i : ℕ) (hm : 2 ≤ m) (hi : m < i+2) :
    ∑ k ∈ Finset.range (i+1), shifted m i k ≤
    (pPoly m ^ 2 - pPoly (m-1) * pPoly (m+1)).coeff i := by
  let t (j : ℕ) := coreCount m j * (pnk m (i+2-j) : ℤ)
  have zero : t 0 = 0 := by simp [t,pnkZero m (i+2) hi]
  have pos : 0 ≤ t (i+1) := mul_nonneg (coreNonneg _ _) (Int.natCast_nonneg _)
  have vs := shiftBound i t zero pos
  simp_rw [shifted,sub_mul]
  rw [Finset.sum_sub_distrib, trimIdentity m i hm, Finset.sum_sub_distrib]
  apply sub_le_sub
  · apply le_trans vs
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro j hj
    have := Finset.mem_range.mp hj
    dsimp [t]
    rw [show i+2-(j+1) = i-j+1 by omega]
  · apply Finset.sum_le_sum
    intro j hj
    have := Finset.mem_range.mp hj
    apply mul_le_mul_of_nonneg_left _ (coreNonneg _ _)
    rw [show i+2-j=i-j+1+1 by omega]
    have hh := pnkStep (m-1) (i-j+1)
    rw [Nat.sub_add_cancel (show 1 ≤ m by omega)] at hh
    omega

lemma shiftedRange (n d i : ℕ) (_hn : 1 ≤ n) (hd : 1 ≤ d) (hd' : d ≤ n)
    (he : i+2=2*n+d) :
    ∑ k ∈ Finset.range (i+1), shifted (2*n) i k =
    ∑ a ∈ Finset.range (n-d+1), shifted (2*n) i (d+a) := by
  have hz : ∑ k ∈ Finset.range d, shifted (2*n) i k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have := Finset.mem_range.mp hk
    rw [shifted, pnkZero (2*n) _ (by omega),Int.ofNat_zero,mul_zero]
  have hs : ∑ k ∈ Finset.range (d+(n-d+1)), shifted (2*n) i k =
      ∑ k ∈ Finset.range (i+1), shifted (2*n) i k := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k hk hv
    simp only [Finset.mem_range] at *
    rw [shifted,coreCount,coreCount, Nat.add_sub_add_right,
        pnkZero (2*n-k) k (by omega), pnkZero (2*n-k) (k+1) (by omega),
        sub_self,zero_mul]
  rw [← hs,Finset.sum_range_add,hz,zero_add]

lemma shiftedExact (n d i a : ℕ) (hd : 1 ≤ d) (ha : d+a ≤ n)
    (he : i+2=2*n+d) :
    shifted (2*n) i (d+a) = (parts a : ℤ) * gap (d+a) (2*(n-(d+a))) -
      (parts a : ℤ) * cost n (d+a) := by
  have h : pnk (2*n) (i+2-(d+a)) = parts a := by
    have hh := capFull (show a ≤ i+2-(d+a) by omega)
    unfold cap at hh
    rwa [show a+(i+2-(d+a))=2*n by omega] at hh
  rw [shifted, coreDiff n (d+a) (by omega) ha,h]
  ring

theorem upperHalf (n i : ℕ) (hn : 1 ≤ n) (hi : 2*n < i+2) :
    0 ≤ (pPoly (2*n) ^ 2 - pPoly (2*n-1) * pPoly (2*n+1)).coeff i := by
  by_cases h : 5*(2*n) ≤ 4*(i+2)+1
  · exact highFiveQuarters n i hn h
  let d := i+2-2*n
  have hd : 1 ≤ d := by unfold d; omega
  have hx : d ≤ n := by unfold d; omega
  have he : i+2=2*n+d := by unfold d; omega
  apply le_trans _ (lowerByShift (2*n) i (by omega) hi)
  rw [shiftedRange n d i hn hd hx he]
  have hpay := payAll n d hd
  have hv : (0:ℤ) ≤ ∑ a ∈ Finset.range (n-d+1),
      ((parts a : ℤ) * gap (d+a) (2*(n-(d+a))) - (parts a : ℤ) * cost n (d+a)) := by
    rw [Finset.sum_sub_distrib, sub_nonneg]
    exact_mod_cast hpay
  refine hv.trans (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro a ha
  have := Finset.mem_range.mp ha
  exact (shiftedExact n d i a hd (by omega) he).symm
end Sun

namespace Sun
open OMA.S_mo_479342

lemma lowerAll (m i : ℕ) (hm : 2 ≤ m) :
    ∑ k ∈ Finset.range (i+1), shifted m i k ≤
    (pPoly m ^ 2 - pPoly (m-1) * pPoly (m+1)).coeff i := by
  let t (j : ℕ) := coreCount m j * (pnk m (i+2-j) : ℤ)
  have zero : t 0 = 0 := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    simp [t,coreCount,lengthZero]
  have pos : 0 ≤ t (i+1) := mul_nonneg (coreNonneg _ _) (Int.natCast_nonneg _)
  have vs := shiftBound i t zero pos
  simp_rw [shifted,sub_mul]
  rw [Finset.sum_sub_distrib, trimIdentity m i hm, Finset.sum_sub_distrib]
  apply sub_le_sub
  · apply le_trans vs
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro j hj
    have := Finset.mem_range.mp hj
    dsimp [t]
    rw [show i+2-(j+1) = i-j+1 by omega]
  · apply Finset.sum_le_sum
    intro j hj
    have := Finset.mem_range.mp hj
    apply mul_le_mul_of_nonneg_left _ (coreNonneg _ _)
    rw [show i+2-j=i-j+1+1 by omega]
    have hh := pnkStep (m-1) (i-j+1)
    rw [Nat.sub_add_cancel (show 1 ≤ m by omega)] at hh
    omega
end Sun

/-! ## Proving that the finite row checks suffice -/

namespace Sun.RowPacket
open Sun.Packet OMA.S_mo_479342

lemma tiles_spec (b M a w s c : ℕ) (hc : rowTiles b M s a w c)
    (hb : 0<b) (hP : parts M < 2^b) (hs : 2*M*(2^b)^2 < 2^s)
    (hm : 2*(a+w*c)+1≤M) (n : ℕ) (hn : a<n) (hu : n≤a+w*c) :
    ∀ i, 0 ≤ (pPoly (2*n)^2-pPoly (2*n-1)*pPoly (2*n+1)).coeff i := by
  induction c with
  | zero => simp only [Nat.mul_zero,Nat.add_zero] at hu;omega
  | succ c ih =>
    rw [rowTiles] at hc
    rw [Nat.mul_succ] at hm hu
    by_cases e : n≤a+w*c
    · exact ih hc.1 (by omega) e
    exact stripe_spec b M (a+w*c) w s n hc.2 hb hP hs (by omega) (by omega) (by omega)

lemma checked (b M a w s c t : ℕ) (hc : rowTiles b M s a w c)
    (ht : 0<t) (hT : M≤t^2) (hb : 4*t≤b) (hs : 2*M*(2^b)^2 < 2^s)
    (hm : 2*(a+w*c)+1≤M) (n : ℕ) (hn : a<n) (hu : n≤a+w*c) :
    ∀ i, 0 ≤ (pPoly (2*n)^2-pPoly (2*n-1)*pPoly (2*n+1)).coeff i := by
  apply tiles_spec b M a w s c hc (by omega) _ hs hm n hn hu
  exact (bits_bound M M t ht hT).trans_le (Nat.pow_le_pow_right (by decide) hb)
end Sun.RowPacket

namespace Sun
open OMA.S_mo_479342

def S (m k : ℕ) : ℤ := pnk (m-1) k

def G (m k : ℕ) : ℤ := (pnk m k : ℤ) - pnk (m-1) k

def H (m k : ℕ) : ℤ := (pnk (m+1) k : ℤ) - 2*pnk m k + pnk (m-1) k
end Sun

namespace Sun
open OMA.S_mo_479342

lemma gOne (m : ℕ) (hm : 2 ≤ m) : G m 1 = 0 := by
  obtain ⟨a,rfl⟩ : ∃ a, m=a+2 := ⟨m-2,by omega⟩
  simp [G,onePart]

lemma hOne (m : ℕ) (hm : 2 ≤ m) : H m 1 = 0 := by
  obtain ⟨a,rfl⟩ : ∃ a, m=a+2 := ⟨m-2,by omega⟩
  simp [H,onePart]
end Sun

/-! ## The middle coefficient, K = m -/

namespace Sun

def reserve (y : ℕ) : ℕ := if y=2 ∨ y=6 ∨ y=8 then 1 else 0

def spill (y : ℕ) : ℕ := if y=7 then 1 else 0

def centerOffset (c : ℕ) := (2*c-1)/3+1
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem centerMidChecked :
    allBelow (fun i => decide (2 * addUp lookupP (centerOffset (i+24)) ≤ lookupP (i+24))) 300 = true := by
  decide +kernel

theorem centerDemandMid (c : ℕ) (hc : 24 ≤ c) (hc' : c < 324) :
    2 * ∑ a ∈ Finset.range (centerOffset c), parts a ≤ parts c := by
  have h := allBelowEq _ _ centerMidChecked (c-24) (by omega)
  simp only [Nat.sub_add_cancel hc,decide_eq_true_eq, addUpEq] at h
  rw [lookupPEq c (by omega)] at h
  have e : ∑ a ∈ Finset.range (centerOffset c), lookupP a =
      ∑ a ∈ Finset.range (centerOffset c), parts a := by
    apply Finset.sum_congr rfl
    intro a ha
    have := Finset.mem_range.mp ha
    unfold centerOffset at this
    apply lookupPEq
    omega
  rwa [e] at h

lemma centerDemandLarge (c : ℕ) (hc : 324 ≤ c) :
    2 * ∑ a ∈ Finset.range (centerOffset c), parts a ≤ parts c := by
  let i := c-centerOffset c
  have hu : i+centerOffset c = c := by unfold i centerOffset; omega
  have hx := secondMark c (centerOffset c) i (le_of_eq hu)
  rw [show c+1-centerOffset c = i+1 by omega] at hx
  let S := ∑ a ∈ Finset.range (centerOffset c), parts a
  have he : i*(i+1)*(i+2)*S ≤ 6*c*mass c c i := by
    unfold S
    linarith only [hx]
  have hi : c-2 ≤ 3*i := by unfold i centerOffset; omega
  have hi' : c+4 ≤ 3*(i+2) := by omega
  have ha : c*c ≤ 9*i*(i+2) := by
    have h := Nat.mul_le_mul hi hi'
    let u := c-2
    have hu' : c=u+2 := by unfold u; omega
    change u*(c+4) ≤ _ at h
    rw [hu'] at h ⊢
    have huu : 2 ≤ u := by omega
    nlinarith only [h,huu]
  have hb : 12*c*c ≤ i*(i+1)*(i+2) := by
    have h := Nat.mul_le_mul ha (show 324 ≤ 3*(i+1) by omega)
    linarith only [h]
  have hm : mass c c i ≤ c*parts c :=
    (massMono c c (show i ≤ c by omega)).trans (massBound c c)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 6*c*c by positivity)
  calc
    _ = 12*c*c*S := by dsimp [S]; ring
    _ ≤ i*(i+1)*(i+2)*S := Nat.mul_le_mul_right _ hb
    _ ≤ 6*c*mass c c i := he
    _ ≤ 6*c*(c*parts c) := Nat.mul_le_mul_left _ hm
    _ = _ := by ring

theorem centerDemandBound (c : ℕ) (hc : 24 ≤ c) :
    2 * ∑ a ∈ Finset.range (centerOffset c), parts a ≤ parts c := by
  by_cases h : c < 324
  · exact centerDemandMid c hc h
  · exact centerDemandLarge c (by omega)

lemma simpleSlotsZero (a y : ℕ) (h : y ≤ a+1 ∨ centerOffset y ≤ a+1) :
    slots (a+1) y = 0 := by
  unfold centerOffset at h
  unfold slots
  split_ifs <;> omega
set_option maxRecDepth 5000 in
lemma centralCheck :
    allBelow (fun y => decide (
      addUp (fun a => smallP (a+1) * slots (a+1) y) y + reserve y ≤
      smallP y + spill y)) 24 = true := by
  decide +kernel

lemma centerCap (y j : ℕ) :
    (∑ a ∈ Finset.range j, parts (a+1) * slots (a+1) y) + reserve y ≤ parts y + spill y := by
  by_cases h : y < 24
  · have u := allBelowEq _ _ centralCheck y h
    simp only [decide_eq_true_eq, addUpEq] at u
    rw [smallPEq y (by omega)] at u
    refine le_trans (Nat.add_le_add ?_ le_rfl) u
    refine le_trans (sumTrim _ _ y ?_) ?_
    · intro i hi
      rw [simpleSlotsZero i y (by omega), mul_zero]
    · apply Finset.sum_le_sum
      intro i hi
      have := Finset.mem_range.mp hi
      rw [smallPEq (i+1) (by omega)]
  · rw [reserve, if_neg (by omega), spill, if_neg (by omega), add_zero,add_zero]
    have ht : centerOffset y = (centerOffset y - 1)+1 := by unfold centerOffset; omega
    have hx := centerDemandBound y (by omega)
    refine le_trans (sumTrim _ _ (centerOffset y - 1) ?_) (le_trans ?_ hx)
    · intro i hi
      rw [simpleSlotsZero i y (by omega),mul_zero]
    · nth_rw 2 [ht]
      rw [Finset.sum_range_succ']
      apply le_trans _ (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _))
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [mul_comm 2]
      exact Nat.mul_le_mul_left _ (slotCap _ _)

def column (n y : ℕ) := if y ≤ n then gap y (2*(n-y)) else 0

lemma columnDivide (n y : ℕ) (hy : 4 ≤ y) :
    column n y ≤ column n (y-1) + column n (y+1) := by
  by_cases h : y ≤ n
  · rw [column, if_pos h, column, if_pos (show y-1 ≤ n by omega)]
    have hu := gapStep (y-1) (2*(n-y)) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ y)] at hu
    rw [hu]
    apply Nat.add_le_add
    · have t := gapAppend (y-1) 2 (2*(n-y)) (by omega) (by omega)
      rwa [show 2*(n-y)+2=2*(n-(y-1)) by omega] at t
    · split
      · rename_i h1
        rw [column, if_pos (by omega)]
        have t := gapIncrease y (2*(n-y)-y) (y-2) (by omega) (by omega)
        rw [show 2*(n-y)-y+(y-2)=2*(n-(y+1)) by omega] at t
        exact t.trans (gapMonoCap (by omega) (by omega))
      · omega
  · rw [column, if_neg h]; omega

lemma oneColumn (n y : ℕ) (hy : 1 ≤ y) : (∑ a ∈ Finset.range n,
    (if a+1 = y then 1 else 0) * column n (a+1)) = column n y := by
  by_cases h : 1 ≤ y ∧ y ≤ n
  · rw [Finset.sum_eq_single (y-1)]
    · simp [Nat.sub_add_cancel h.1]
    · intro b _ hb
      rw [if_neg (by omega),zero_mul]
    · intro hz
      simp only [Finset.mem_range] at hz
      omega
  · have hv : column n y = 0 := if_neg (by omega)
    rw [hv]
    apply Finset.sum_eq_zero
    intro i hi
    have := Finset.mem_range.mp hi
    rw [if_neg (by omega),zero_mul]

lemma spillCovered (n : ℕ) (hn : 2 ≤ n) :
    (∑ a ∈ Finset.range n, spill (a+1)*column n (a+1)) + 1 ≤
      ∑ a ∈ Finset.range n, reserve (a+1)*column n (a+1) := by
  have e (a : ℕ) : reserve a = (if a=2 then 1 else 0)+(if a=6 then 1 else 0)+
      (if a=8 then 1 else 0) := by
    unfold reserve
    split_ifs <;> omega
  unfold spill
  simp_rw [e, add_mul,Finset.sum_add_distrib]
  rw [oneColumn n 7 (by decide),oneColumn n 2 (by decide),oneColumn n 6 (by decide),oneColumn n 8 (by decide)]
  have hh : 1 ≤ column n 2 := by rw [column, if_pos hn]; exact gapTwo _
  have hv : column n 7 ≤ column n 6 + column n 8 := columnDivide n 7 (by decide)
  omega
end Sun

namespace Sun
open OMA.S_mo_479342

lemma centralPayment (n : ℕ) (hn : 2 ≤ n) :
    (∑ a ∈ Finset.range n, parts (a+1) * cost n (a+1)) + 1 ≤
      ∑ a ∈ Finset.range n, parts (a+1) * column n (a+1) := by
  let I := Finset.range n
  let charge (y : ℕ) := ∑ a ∈ I, parts (a+1) * slots (a+1) y
  have he :
      (∑ a ∈ I, parts (a+1)*cost n (a+1)) ≤
      ∑ c ∈ I, charge (c+1) * column n (c+1) := by
    calc
      _ ≤ ∑ a ∈ I, parts (a+1) * ∑ c ∈ I, slots (a+1) (c+1) * column n (c+1) := by
        apply Finset.sum_le_sum
        intro a _
        apply Nat.mul_le_mul_left
        unfold cost
        split
        · have h := capTransport 1 (a+1) n le_rfl (by omega) (by omega)
          rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
          refine h.trans (le_of_eq ?_)
          apply Finset.sum_congr rfl
          intro c hc
          have := Finset.mem_range.mp hc
          rw [Nat.add_comm 1 c, column, if_pos (by omega)]
        · omega
      _ = _ := by
        unfold charge
        simp_rw [Finset.mul_sum,Finset.sum_mul,mul_assoc]
        rw [Finset.sum_comm]
  have hx :
      (∑ c ∈ I, charge (c+1) * column n (c+1)) +
      (∑ c ∈ I, reserve (c+1) * column n (c+1)) ≤
      (∑ c ∈ I, parts (c+1) * column n (c+1)) +
      (∑ c ∈ I, spill (c+1) * column n (c+1)) := by
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro c _
    rw [← add_mul,← add_mul]
    exact Nat.mul_le_mul_right _ (centerCap _ _)
  have hh := spillCovered n hn
  unfold I at he hx
  omega

lemma centralZero (n i : ℕ) (_hn : 1 ≤ n) (h : i+2 = 2*n) :
    shifted (2*n) i 0 = -1 := by
  have hm : pnk (2*n) (2*n) = 1 := by simpa only [cap, zero_add] using capEmpty (2*n)
  have hz : pnk (2*n) 0 = 0 := by rw [← h]; exact lengthZero _
  have hu : pnk (2*n) 1 = 1 := by rw [← h]; exact onePart _
  simp [shifted,h,hm,coreCount,hz,hu]

lemma centralIdentity (n i a : ℕ) (h : i+2 = 2*n) (ha : a < n) :
    shifted (2*n) i (a+1) = (parts (a+1) : ℤ) * column n (a+1) -
      (parts (a+1) : ℤ) * cost n (a+1) := by
  have hv : pnk (2*n) (i+2-(a+1)) = parts (a+1) := by
    have hh := capFull (show a+1 ≤ i+2-(a+1) by omega)
    unfold cap at hh
    rwa [show a+1+(i+2-(a+1))=2*n by omega] at hh
  rw [shifted, coreDiff n (a+1) (by omega) (by omega), hv, column,if_pos (by omega)]
  ring

theorem centralCoeff (n i : ℕ) (hn : 2 ≤ n) (h : i+2=2*n) :
    0 ≤ (pPoly (2*n) ^ 2 - pPoly (2*n-1) * pPoly (2*n+1)).coeff i := by
  apply le_trans _ (lowerAll (2*n) i (by omega))
  have hs : ∑ k ∈ Finset.range (n+1), shifted (2*n) i k =
      ∑ k ∈ Finset.range (i+1), shifted (2*n) i k := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k hk hv
    simp only [Finset.mem_range] at *
    rw [shifted,coreCount,coreCount, Nat.add_sub_add_right,
        pnkZero (2*n-k) k (by omega), pnkZero (2*n-k) (k+1) (by omega),
        sub_self,zero_mul]
  rw [← hs,Finset.sum_range_succ',centralZero n i (by omega) h]
  have e : (∑ a ∈ Finset.range n, shifted (2*n) i (a+1)) =
      ∑ a ∈ Finset.range n, ((parts (a+1) : ℤ) * column n (a+1) -
        (parts (a+1) : ℤ) * cost n (a+1)) := by
    apply Finset.sum_congr rfl
    intro a ha
    exact centralIdentity _ _ _ h (Finset.mem_range.mp ha)
  rw [e,Finset.sum_sub_distrib]
  have hk : (∑ a ∈ Finset.range n, (parts (a+1):ℤ) * cost n (a+1)) + 1 ≤
      ∑ a ∈ Finset.range n, (parts (a+1):ℤ) * column n (a+1) := by
    exact_mod_cast centralPayment n hn
  omega
end Sun

namespace Sun.Mixed
open OMA.S_mo_479342
set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem check1 : verified 1 [1, 1] = true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem check2 : verified 2 [3, 1, 1] = true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem check3 : verified 3 [2, 3, 3, 1, 1] = true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem check4 : verified 4 [5, 6, 6, 3, 1, 1] = true := by decide +kernel
end Sun.Mixed

namespace Sun
open OMA.S_mo_479342

lemma constantTerm (m : ℕ) (hm : 2 ≤ m) :
    (pPoly m^2 - pPoly (m-1)*pPoly (m+1)).coeff 0 = 0 := by
  rw [differenceIdentity,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_one]
  change G m 1*G m 1 - S m 1*H m 1 = 0
  rw [gOne m hm,hOne m hm]
  ring
end Sun

/-! ## Checking all small rows, grouped by bit width -/

namespace Sun.RowPacket
open OMA.S_mo_479342

-- The four bit widths correspond to n ≤ 256, 512, 768 and 1024.
private theorem allRows :
    rowTiles 92 513 195 0 16 16 ∧
    rowTiles 132 1025 276 256 16 16 ∧
    rowTiles 160 1537 332 512 16 16 ∧
    rowTiles 184 2049 381 768 16 16 := certificates.2.1

theorem first256 (n : ℕ) (hn : 1≤n) (hu : n≤256) :
    ∀ i, 0 ≤ (pPoly (2*n)^2-pPoly (2*n-1)*pPoly (2*n+1)).coeff i := by
  exact checked 92 513 0 16 195 16 23 allRows.1 (by decide) (by decide) (by decide)
    (by decide) (by decide) n (by omega) hu

theorem first512 (n : ℕ) (hn : 1≤n) (hu : n≤512) :
    ∀ i, 0 ≤ (pPoly (2*n)^2-pPoly (2*n-1)*pPoly (2*n+1)).coeff i := by
  by_cases l : n≤256
  · exact first256 n hn l
  exact checked 132 1025 256 16 276 16 33 allRows.2.1 (by decide) (by decide) (by decide)
    (by decide) (by decide) n (by omega) hu

theorem first768 (n : ℕ) (hn : 1≤n) (hu : n≤768) :
    ∀ i, 0 ≤ (pPoly (2*n)^2-pPoly (2*n-1)*pPoly (2*n+1)).coeff i := by
  by_cases l : n≤512
  · exact first512 n hn l
  exact checked 160 1537 512 16 332 16 40 allRows.2.2.1 (by decide) (by decide) (by decide)
    (by decide) (by decide) n (by omega) hu

theorem first1024 (n : ℕ) (hn : 1≤n) (hu : n≤1024) :
    ∀ i, 0 ≤ (pPoly (2*n)^2-pPoly (2*n-1)*pPoly (2*n+1)).coeff i := by
  by_cases l : n≤768
  · exact first768 n hn l
  exact checked 184 2049 768 16 381 16 46 allRows.2.2.2 (by decide) (by decide) (by decide)
    (by decide) (by decide) n (by omega) hu

end Sun.RowPacket

namespace Sun.Blend
open OMA.S_mo_479342 Real
noncomputable section

lemma C_eq {m k : ℕ} (hm : 1 ≤ m) :
    C0 m (k+1) = F0 m (k+1) - S0 m k := by
  have e := coreFormula (m-1) k
  rw [Nat.sub_add_cancel hm] at e
  unfold C0 F0 S0
  rw [←e]
  push_cast
  rfl
end
end Sun.Blend

/-! ## Positive semidefinite increments and their composition -/

namespace Sun.Hess
open Sun.Blend Finset OMA.S_mo_479342
noncomputable section

def z (m j : ℕ) := S0 m (j-1) / S0 m j

def inc (m j : ℕ) := curvature m j / z m j

def H (m j : ℕ) := ∑ i ∈ range j, inc m (i+1)

structure Link (m a b : ℕ) : Prop where
  grow : z m a ≤ z m b
  up : H m a ≤ H m b
  cross : (Blend.slope m b - Blend.slope m a)^2 ≤ (z m b-z m a)*(H m b-H m a)
variable {m a b c j : ℕ}

lemma H_succ (m j : ℕ) : H m (j+1)=H m j+inc m (j+1) := sum_range_succ _ j

lemma add_square {x y u v r s : ℝ}
    (a : 0 ≤ u) (b : 0 ≤ v) (c : 0 ≤ r) (d : 0 ≤ s)
    (l : x^2 ≤ u*r) (h : y^2 ≤ v*s) :
    (x+y)^2 ≤ (u+v)*(r+s) := by
  have k : 2*x*y ≤ u*s+v*r := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [sq_nonneg (u*s-v*r),
      mul_le_mul l h (sq_nonneg _) (mul_nonneg a c)]
  linarith only [k,l,h]

lemma Link.trans (f : Link m a b) (g : Link m b c) : Link m a c := by
  refine ⟨f.grow.trans g.grow, f.up.trans g.up,?_⟩
  have w := add_square (sub_nonneg.mpr f.grow) (sub_nonneg.mpr g.grow)
    (sub_nonneg.mpr f.up) (sub_nonneg.mpr g.up) f.cross g.cross
  linarith only [w]

lemma link_refl (m j : ℕ) : Link m j j := ⟨le_rfl,le_rfl,by simp⟩

lemma z_pos (p : 2 ≤ j) (q : j < m) : 0 < z m j :=
  div_pos (Spos (by omega) (by omega)) (Spos (by omega) q)

lemma cancel (a : 1 ≤ j) (b : j < m) :
    z m j * (H m j-H m (j-1)) = curvature m j := by
  rcases eq_or_lt_of_le a with h|h
  · subst j
    have l (s : ℕ) (hs : 0<s) : pnk s 1 = 1 := by
      simpa only [Nat.sub_add_cancel hs] using onePart (s-1)
    simp [H,z,inc,curvature,Blend.slope,S0,F0,T0,l _ (by omega : 0 < m-1),
      l _ (by omega : 0 < m),onePart]
  have e : H m j = H m (j-1) + inc m j := by
    simpa only [Nat.sub_add_cancel a] using H_succ m (j-1)
  rw [e,add_sub_cancel_left,inc,mul_div_cancel₀ _ (z_pos h b).ne']

lemma z_scale (a : 1 ≤ j) (b : j < m) : z m j * S0 m j = S0 m (j-1) :=
  div_mul_cancel₀ _ (Spos a b).ne'
end
end Sun.Hess

/-! ## Diagonal cancellation and the new summand -/

namespace Sun.Hess
open Sun.Blend Finset OMA.S_mo_479342
noncomputable section

def flux (m a b : ℕ) := S0 m a * S0 m b * (H m b - H m a)

def gain (m a b : ℕ) :=
  (A m a b:ℝ) + flux m a (b-1) - flux m (a-1) b

lemma gain_symm (m a b : ℕ) : gain m a b = gain m b a := by
  have l : A m a b = A m b a := add_comm _ _
  rw [gain,gain,l]
  unfold flux
  ring

lemma A_eq {m a b : ℕ} (ha : 1≤a) (hb : 1≤b) (u : a < m) (v : b < m) :
    (A m a b:ℝ) = S0 m a*S0 m b *
      (curvature m a+curvature m b-(Blend.slope m b-Blend.slope m a)^2) := by
  have p := Spos ha u
  have q := Spos hb v
  have t : (A m a b:ℝ) = 2*F0 m a*F0 m b-T0 m a*S0 m b-T0 m b*S0 m a := by
    unfold A ordinary S0 F0 T0
    push_cast
    ring
  rw [t]
  unfold curvature Blend.slope
  field_simp
  ring

lemma gain_eq {m a b : ℕ} (ha : 1≤a) (hb : 1≤b) (u : a < m) (v : b < m) :
    gain m a b = S0 m a*S0 m b *
      ((z m b-z m a)*(H m b-H m a)-(Blend.slope m b-Blend.slope m a)^2) := by
  rw [gain,A_eq ha hb u v, ←cancel ha u,←cancel hb v,flux,flux,
    ←z_scale ha u,←z_scale hb v]
  ring

lemma flux_sum {m : ℕ} (hm : 2 ≤ m) (i : ℕ) :
    ∑ j ∈ range (i+1), (flux m (j+1) (i-j) - flux m j (i-j+1)) = 0 := by
  let t (j : ℕ) := flux m j (i+1-j)
  have zero : S0 m 0 = 0 := by
    have f := lengthZero (m-2)
    rw [show m-2+1=m-1 by omega] at f
    simp [S0,f]
  have p : t (i+1) = 0 := by simp [t,flux,zero]
  have q : t 0 = 0 := by simp [t,flux,zero]
  rw [←sub_self (0:ℝ)]
  conv_rhs => lhs;rw [←p]
  conv_rhs => rhs;rw [←q]
  rw [←sum_range_sub t]
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  simp only [t, show i+1-(j+1)=i-j by omega,show i+1-j=i-j+1 by omega]

theorem balance {m : ℕ} (hm : 2 ≤ m) (i : ℕ) :
    ∑ j ∈ range (i+1), gain m (j+1) (i-j+1) =
    2 * ((pPoly m ^ 2 - pPoly (m-1) * pPoly (m+1)).coeff i : ℝ) := by
  simp only [gain,Nat.add_sub_cancel,add_sub_assoc, sum_add_distrib,
    flux_sum hm i, add_zero, A, symm_sum, ordinary_sum]
end
end Sun.Hess

/-! ## The determinant test for a single increment -/

namespace Sun.Hess
open Sun.Blend Finset OMA.S_mo_479342
noncomputable section
variable {m j : ℕ}

def vertical (m j : ℕ) := F0 m j^2 - S0 m j * T0 m j

def horizontal (m j : ℕ) := S0 m (j-1)^2 - S0 m j * S0 m (j-2)

def mixed (m j : ℕ) := F0 m j * S0 m (j-1) - S0 m j * F0 m (j-1)

structure Minor (m j : ℕ) : Prop where
  row : 0 ≤ horizontal m j
  col : 0 ≤ vertical m j
  det : mixed m j ^ 2 ≤ horizontal m j * vertical m j

lemma scaled_column (p : 1≤j) (q : j < m) :
    curvature m j * S0 m j^2 = vertical m j := by
  have u := Spos p q
  unfold curvature Blend.slope vertical
  field_simp

lemma scaled (p : 2≤j) (q : j < m) :
    let w := S0 m j * S0 m (j-1)
    (z m j-z m (j-1))*w = horizontal m j ∧
    (H m j-H m (j-1))*w = vertical m j ∧
    (Blend.slope m j-Blend.slope m (j-1))*w = mixed m j := by
  intro w
  have u := Spos (by omega : 1≤j) q
  have v := Spos (show 1≤j-1 by omega) (show j-1 < m by omega)
  dsimp only [w]
  refine ⟨?_,?_,?_⟩
  · rw [z,z,show j-1-1=j-2 by omega,horizontal]
    field_simp
  · rw [←scaled_column (by omega) q, ←cancel (by omega) q,z]
    field_simp
  unfold Blend.slope mixed
  field_simp

theorem minor_iff (p : 2≤j) (q : j < m) : Minor m j ↔ Link m (j-1) j := by
  obtain ⟨a,b,c⟩ := scaled p q
  let w := S0 m j * S0 m (j-1)
  have h : 0 < w := mul_pos (Spos (by omega) q) (Spos (by omega) (by omega))
  have r : (0 ≤ horizontal m j) ↔ z m (j-1) ≤ z m j := by
    rw [←a, mul_nonneg_iff_of_pos_right h, sub_nonneg]
  have s : (0 ≤ vertical m j) ↔ H m (j-1) ≤ H m j := by
    rw [←b, mul_nonneg_iff_of_pos_right h, sub_nonneg]
  have t : (mixed m j^2 ≤ horizontal m j*vertical m j) ↔
      (Blend.slope m j-Blend.slope m (j-1))^2 ≤ (z m j-z m (j-1))*(H m j-H m (j-1)) := by
    rw [←a,←b,←c,mul_pow,mul_mul_mul_comm (z m j-z m (j-1)),←sq,
      mul_le_mul_iff_left₀ (pow_pos h 2)]
  exact ⟨fun f => ⟨r.mp f.row,s.mp f.col,t.mp f.det⟩,
    fun f => ⟨r.mpr f.grow,s.mpr f.up,t.mpr f.cross⟩⟩
end
end Sun.Hess

/-! ## Composing the tests while skipping the exceptional link -/

namespace Sun.Hess
open Sun.Blend Finset OMA.S_mo_479342
noncomputable section

structure Base (m : ℕ) : Prop where
  two : Minor m 2
  four : Minor m 4
  skip : Link m 2 4
variable {m a b K j : ℕ}

lemma Base.start (f : Base m) (hm : 4 < m) (ha : 1≤a) (u : a≤4) :
    Link m a 4 := by
  interval_cases a
  · exact ((minor_iff (by decide : 2≤2) (by omega)).mp f.two).trans f.skip
  · exact f.skip
  · exact (minor_iff (by decide) hm).mp f.four
  exact link_refl _ _

lemma chain (f : Base m) (l : 1≤a) (p : a≤b) (h : 4≤b) (r : b < m)
    (g : ∀ j, 5≤j → j≤b → Minor m j) : Link m a b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases e : a=b
    · subst a
      exact link_refl _ _
    by_cases u : b=4
    · subst b
      exact f.start r l p
    apply Link.trans (b:=b-1)
    · exact ih (b-1) (by omega) (by omega) (by omega) (by omega)
        (fun j i hj => g j i (by omega))
    exact (minor_iff (by omega) r).mp (g b (by omega) le_rfl)

lemma gain_nonneg (ha : 1≤a) (hb : 1≤b) (u : a < m) (v : b < m) (e : Link m a b) :
    0 ≤ gain m a b := by
  rw [gain_eq ha hb u v]
  exact mul_nonneg (mul_nonneg (Spos ha u).le (Spos hb v).le) (sub_nonneg.mpr e.cross)
end
end Sun.Hess

/-! ## Initial links at lengths two, three and four -/

namespace Sun.Hess
open Sun.Blend Finset OMA.S_mo_479342
noncomputable section

def off3 : ℕ → ℝ
  | 0 => 0
  | 2 | 4 => -4
  | 3 => 3
  | _ => -1

def off4 : ℕ → ℝ
  | 0 => 0
  | 1 | 7 => 5
  | 2 => -20
  | 3 | 9 => -27
  | 4 => 32
  | 6 => -36
  | 8 => 16
  | 10 => -4
  | _ => -11

lemma two (n : ℕ) : (pnk n 2 : ℝ) = (n-(n%2:ℕ):ℝ)/2 := by
  rw [twoParts,eq_div_iff (by norm_num : (2:ℝ)≠0),eq_sub_iff_add_eq]
  exact_mod_cast (by omega : n/2*2+n%2=n)

lemma three (n : ℕ) : (pnk n 3 : ℝ) = ((n:ℝ)^2 + off3 (n%6))/12 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n<3
    · rw [pnkZero _ _ h]
      interval_cases n <;> norm_num [off3]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt h)
    rw [show pnk (m+3) 3=pnk (m+2) 2+pnk m 3 from splitParts m 2,
      Nat.cast_add,two,ih m (by omega),show (m+3)%6=(m%6+3)%6 by omega,
      show (m+2)%2=(m%6)%2 by omega]
    generalize e : m%6=r
    have : r≤5 := by omega
    interval_cases r <;> norm_num [off3] <;> ring

lemma four (n : ℕ) : (pnk n 4 : ℝ) = ((n:ℝ)^3 + 3*n^2 - 9*(n%2:ℕ)*n + off4 (n%12))/144 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n<4
    · rw [pnkZero _ _ h]
      interval_cases n <;> norm_num [off4]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt h)
    rw [show pnk (m+4) 4=pnk (m+3) 3+pnk m 4 from splitParts m 3,
      Nat.cast_add,three,ih m (by omega),show (m+3)%6=(m%12+3)%6 by omega,
      show (m+4)%12=(m%12+4)%12 by omega,show (m+4)%2=m%2 by omega,
      show m%2=(m%12)%2 by omega]
    generalize e : m%12=r
    have : r≤11 := by omega
    interval_cases r <;> norm_num [off3,off4] <;> ring
end
end Sun.Hess

namespace Sun.Hess
open Sun.Blend Finset OMA.S_mo_479342
noncomputable section

structure Starter (m k : ℕ) (a b c d e : ℝ) : Prop where
  row : a ≤ m*z m k ∧ m*z m k ≤ b
  speed : c ≤ m*(Blend.slope m k - 1) ∧ m*(Blend.slope m k - 1) ≤ d
  fuel : e ≤ m * inc m k
variable {m k : ℕ}

lemma starter {a b c d e h : ℝ} (p : 2≤k) (q : k < m)
    (z1 : a*S0 m k ≤ m*S0 m (k-1)) (z2 : m*S0 m (k-1) ≤ b*S0 m k)
    (r1 : c*S0 m k ≤ m*(F0 m k-S0 m k)) (r2 : m*(F0 m k-S0 m k) ≤ d*S0 m k)
    (v : (m:ℝ)^2*(T0 m k-2*F0 m k+S0 m k) ≤ h*S0 m k)
    (u : 0≤c) (w : ∀ y, a≤y → y≤b → e*y+h ≤ c^2) : Starter m k a b c d e := by
  have f := Spos (show 1≤k by omega) q
  have z0 := z_pos p q
  have x0 : 0<(m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have l : a ≤ m*z m k ∧ m*z m k ≤ b := by
    rw [z,←mul_div_assoc,le_div_iff₀ f,div_le_iff₀ f]
    exact ⟨z1,z2⟩
  have g : c ≤ m*(Blend.slope m k - 1) ∧ m*(Blend.slope m k - 1) ≤ d := by
    rw [Blend.slope,div_sub_one f.ne',←mul_div_assoc,le_div_iff₀ f,div_le_iff₀ f]
    exact ⟨r1,r2⟩
  refine ⟨l,g,?_⟩
  have idn : (m:ℝ)^2 * curvature m k =
      (m*(Blend.slope m k-1))^2 - (m:ℝ)^2*(T0 m k-2*F0 m k+S0 m k)/S0 m k := by
    unfold curvature Blend.slope
    field_simp
    ring
  rw [inc,←mul_div_assoc,le_div_iff₀ z0]
  apply le_of_mul_le_mul_left _ x0
  linarith only [idn,pow_le_pow_left₀ u g.1 2,(div_le_iff₀ f).mpr v,
    w _ l.1 l.2]

lemma link_basic {a b : ℕ} (p : 0 < (m:ℝ))
    {l r u : ℝ} (d : l ≤ m*(z m b-z m a)) (f : r ≤ m*(H m b-H m a))
    (v : -u ≤ m*(Blend.slope m b-Blend.slope m a))
    (w : m*(Blend.slope m b-Blend.slope m a) ≤ u)
    (g : 0 ≤ l) (h : 0 ≤ r) (e : u^2 ≤ l*r) : Link m a b := by
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right (g.trans d) p),
    sub_nonneg.mp (nonneg_of_mul_nonneg_right (h.trans f) p),?_⟩
  apply le_of_mul_le_mul_left _ (pow_pos p 2)
  have y := mul_le_mul d f h (g.trans d)
  have z := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨v,w⟩) 2
  rw [sq_abs] at z
  linarith only [z,e,y]
end
end Sun.Hess

namespace Sun.Hess
open Sun.Blend Finset OMA.S_mo_479342
noncomputable section

lemma low_off3 (n : ℕ) : -4 ≤ off3 n ∧ off3 n ≤ 3 := by
  unfold off3
  split <;> norm_num

lemma low_off4 (n : ℕ) : -36 ≤ off4 n ∧ off4 n ≤ 32 := by
  unfold off4
  split <;> norm_num
variable {m : ℕ}

lemma first_data (h : 2048 ≤ m) (v : Even m) :
    S0 m 1 = 1 ∧ S0 m 2 = m/2-1 ∧ F0 m 2 = m/2 ∧ T0 m 2 = m/2 := by
  have l : pnk (m-1) 1 = 1 := by
    simpa only [show m-2+1=m-1 by omega] using onePart (m-2)
  obtain ⟨j,rfl⟩ := v
  unfold S0 F0 T0
  rw [l,two,two,two,show (j+j-1)%2=1 by omega,show (j+j)%2=0 by omega,
    show (j+j+1)%2=1 by omega,Nat.cast_sub (by omega)]
  push_cast
  refine ⟨rfl,by ring,by ring,by ring⟩

lemma starter_two (h : 2048 ≤ m) (v : Even m) :
    Starter m 2 2 2.01 2 2.01 3 := by
  have p : (2048:ℝ) ≤ m := by exact_mod_cast h
  obtain ⟨a,b,c,d⟩ := first_data h v
  apply starter (h:=-4) (by decide) (by omega)
  all_goals norm_num [a,b,c,d]
  all_goals try intro y hy hz
  all_goals nlinarith

lemma starter_three (u : 2048 ≤ m) (v : Even m) :
    Starter m 3 5.95 6.05 1.95 2.05 (-1.4) := by
  have p : (2048:ℝ) ≤ m := by exact_mod_cast u
  have q : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have a := (first_data u v).2.1
  have s : (m:ℝ)^2 - 2*m - 3 ≤ 12*S0 m 3 ∧ 12*S0 m 3 ≤ (m:ℝ)^2 - 2*m + 4 := by
    rw [S0,three,Nat.cast_sub (by omega),Nat.cast_one]
    obtain ⟨x,y⟩ := low_off3 ((m-1)%6)
    constructor <;> linarith only [x,y]
  have r : (m:ℝ)^2-4≤12*F0 m 3 ∧ 12*F0 m 3 ≤ (m:ℝ)^2+3 := by
    rw [F0,three]
    obtain ⟨x,y⟩ := low_off3 (m%6)
    constructor <;> linarith only [x,y]
  have t : T0 m 3-2*F0 m 3+S0 m 3 ≤ 1 := by
    unfold T0 F0 S0
    have e := (hThree m (by omega)).1
    unfold Sun.h at e
    exact_mod_cast e
  apply starter (h:=12.03) (by decide) (by omega)
  · rw [show (3:ℕ)-1=2 by decide,a]
    nlinarith only [s.2,p]
  · rw [show (3:ℕ)-1=2 by decide,a]
    nlinarith only [s.1,p]
  · nlinarith only [mul_le_mul_of_nonneg_left r.1 q,mul_le_mul_of_nonneg_left s.2 q,s.2,p]
  · nlinarith only [mul_le_mul_of_nonneg_left r.2 q,mul_le_mul_of_nonneg_left s.1 q,s.1,p]
  · nlinarith only [mul_le_mul_of_nonneg_left t (sq_nonneg (m:ℝ)),s.1,p]
  · norm_num
  intro y hy _
  linarith only [hy]
end
end Sun.Hess

namespace Sun.Hess
open Sun.Blend Finset OMA.S_mo_479342
noncomputable section
variable {m : ℕ}

lemma fourth_data (u : 2048 ≤ m) (v : Even m) :
    (m:ℝ)^3-12*m-25 ≤ 144*S0 m 4 ∧ 144*S0 m 4 ≤ (m:ℝ)^3-12*m+43 ∧
    (m:ℝ)^3+3*m^2-36 ≤ 144*F0 m 4 ∧ 144*F0 m 4 ≤ (m:ℝ)^3+3*m^2+32 ∧
    144*T0 m 4 ≤ (m:ℝ)^3+6*m^2+27 := by
  have d : m%2=0 := Nat.even_iff.mp v
  have s : 144*S0 m 4=(m:ℝ)^3-12*m+11+off4 ((m-1)%12) := by
    rw [S0,four,show (m-1)%2=1 by omega,Nat.cast_sub (by omega),Nat.cast_one]
    ring
  have f : 144*F0 m 4=(m:ℝ)^3+3*m^2+off4 (m%12) := by
    rw [F0,four,d,Nat.cast_zero]
    ring
  have t : 144*T0 m 4=(m:ℝ)^3+6*m^2-5+off4 ((m+1)%12) := by
    rw [T0,four,show (m+1)%2=1 by omega,Nat.cast_add,Nat.cast_one]
    ring
  obtain ⟨a,b⟩ := low_off4 ((m-1)%12)
  obtain ⟨c,e⟩ := low_off4 (m%12)
  have g := (low_off4 ((m+1)%12)).2
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [s,f,t,a,b,c,e,g]

lemma starter_four (u : 2048 ≤ m) (v : Even m) :
    Starter m 4 11.9 12.1 2.95 3.05 1.68 := by
  have p : (2048:ℝ) ≤ m := by exact_mod_cast u
  have q : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have p2 := mul_le_mul_of_nonneg_right p q
  have p3 := mul_le_mul_of_nonneg_right p (sq_nonneg (m:ℝ))
  have s : (m:ℝ)^2 - 2*m - 3 ≤ 12*S0 m 3 ∧ 12*S0 m 3 ≤ (m:ℝ)^2 - 2*m + 4 := by
    rw [S0,three,Nat.cast_sub (by omega),Nat.cast_one]
    obtain ⟨x,y⟩ := low_off3 ((m-1)%6)
    constructor <;> linarith only [x,y]
  obtain ⟨a,b,c,d,e⟩ := fourth_data u v
  apply starter (h:=-11.8) (by decide) (by omega)
  · change _ ≤ (m:ℝ)*S0 m 3
    linarith only [mul_le_mul_of_nonneg_left s.1 q,b,p,p2,p3]
  · change (m:ℝ)*S0 m 3 ≤ _
    linarith only [mul_le_mul_of_nonneg_left s.2 q,a,p,p2,p3]
  · linarith only [mul_le_mul_of_nonneg_left c q,mul_le_mul_of_nonneg_left b q,b,p,p2,p3]
  · linarith only [mul_le_mul_of_nonneg_left d q,mul_le_mul_of_nonneg_left a q,a,p,p2,p3]
  · have r : 144*(T0 m 4-2*F0 m 4+S0 m 4) ≤ -(12*(m:ℝ))+142 := by
      linarith only [e,b,c]
    linarith only [mul_le_mul_of_nonneg_left r (sq_nonneg (m:ℝ)),b,p,p2,p3]
  · norm_num
  intro y _ hy
  linarith only [hy]
end
end Sun.Hess

namespace Sun.Hess
open Sun.Blend Finset OMA.S_mo_479342
noncomputable section

theorem base (m : ℕ) (u : 2048 ≤ m) (v : Even m) : Base m := by
  have p : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have a := starter_two u v
  have b := starter_three u v
  have c := starter_four u v
  have z1 : z m 1 = 0 := by
    have t := lengthZero (m-2)
    rw [show m-2+1=m-1 by omega] at t
    simp [z,S0,t]
  have s1 : Blend.slope m 1 = 1 := by
    have t := onePart (m-2)
    have g := onePart (m-1)
    rw [show m-2+1=m-1 by omega] at t
    rw [show m-1+1=m by omega] at g
    simp [Blend.slope,S0,F0,t,g]
  have e : H m 2 = H m 1+inc m 2 := H_succ m 1
  have f : H m 3 = H m 2+inc m 3 := H_succ m 2
  have g : H m 4 = H m 3+inc m 4 := H_succ m 3
  constructor
  · apply (minor_iff (by decide) (by omega)).mpr
    change Link m 1 2
    apply link_basic (l:=2) (r:=3) (u:=2.01) p
    · rw [z1,sub_zero]; exact a.row.1
    · rw [e,add_sub_cancel_left]; exact a.fuel
    · rw [s1]; linarith only [a.speed.1]
    · rw [s1]; exact a.speed.2
    all_goals norm_num
  · apply (minor_iff (by decide) (by omega)).mpr
    change Link m 3 4
    apply link_basic (l:=5.85) (r:=1.68) (u:=1.1) p
    · linarith only [c.row.1,b.row.2]
    · rw [g,add_sub_cancel_left]; exact c.fuel
    · linarith only [c.speed.1,b.speed.2]
    · linarith only [c.speed.2,b.speed.1]
    all_goals norm_num
  apply link_basic (l:=9.89) (r:=0.28) (u:=1.1) p
  · linarith only [c.row.1,a.row.2]
  · rw [g,f]
    linarith only [c.fuel,b.fuel]
  · linarith only [c.speed.1,a.speed.2]
  · linarith only [c.speed.2,a.speed.1]
  all_goals norm_num
end
end Sun.Hess

/-! ## Rewriting the determinant in terms of a single restricted partition sequence -/

namespace Sun.Hess
open Sun.Blend Finset OMA.S_mo_479342
noncomputable section
variable {m j : ℕ}

def credit (m j : ℕ) := C0 m j ^ 2 + S0 m j * (C0 m (j-1) - C0 (m+1) j)

def debit (m j : ℕ) := S0 m j*C0 (m+1) j - F0 m j*C0 m j

lemma single (p : 2≤j) (q : 1 ≤ m) :
    mixed m j = vertical m j + debit m j ∧
    horizontal m j = vertical m j + 2*debit m j + credit m j := by
  have h : C0 m j = F0 m j - S0 m (j-1) := by
    simpa only [Nat.sub_add_cancel (show 1≤j by omega)] using C_eq (k:=j-1) q
  have g : C0 m (j-1) = F0 m (j-1) - S0 m (j-2) := by
    simpa only [show j-2+1=j-1 by omega] using C_eq (k:=j-2) q
  have l : C0 (m+1) j = T0 m j - F0 m (j-1) := by
    simpa only [Nat.sub_add_cancel (show 1≤j by omega),F0,S0,T0,Nat.add_sub_cancel] using
      C_eq (m:=m+1) (k:=j-1) (by omega)
  unfold mixed vertical debit horizontal credit
  rw [h,g,l]
  constructor <;> ring

theorem single_iff (p : 2≤j) (q : 1 ≤ m) (v : 0 < vertical m j) :
    Minor m j ↔ debit m j^2 ≤ vertical m j*credit m j := by
  obtain ⟨a,b⟩ := single p q
  have e : horizontal m j * vertical m j - mixed m j^2 =
      vertical m j*credit m j - debit m j^2 := by rw [a,b];ring
  constructor
  · intro h
    linarith only [e,h.det]
  intro t
  have w : mixed m j^2 ≤ horizontal m j*vertical m j := by linarith only [t,e]
  exact ⟨nonneg_of_mul_nonneg_left ((sq_nonneg _).trans w) v,v.le,w⟩

theorem normalize_core (p : 2≤j) (q : j < m) (c : 0 < curvature m j) :
    Minor m j ↔ drift m j ^ 2 ≤ curvature m j *
      (price m j ^ 2 + (C0 m (j-1)-C0 (m+1) j)/S0 m j) := by
  have f := Spos (show 1≤j by omega) q
  have v := scaled_column (show 1≤j by omega) q
  have l : 0 < vertical m j := (mul_pos c (pow_pos f _)).trans_eq v
  rw [single_iff p (by omega) l,←v]
  have y : drift m j * S0 m j ^ 2 = debit m j := by
    unfold drift price Blend.slope debit
    field_simp
  have z : (price m j ^ 2 + (C0 m (j-1)-C0 (m+1) j)/S0 m j)*S0 m j ^ 2 =
      credit m j := by
    unfold price credit
    field_simp
  rw [←y,←z,mul_pow,mul_mul_mul_comm (curvature m j),←sq,
    mul_le_mul_iff_left₀ (pow_pos (pow_pos f 2) 2)]

lemma core_predecessor (p : 2≤j) (q : j ≤ m) :
    C0 m (j-1) = C0 (m+2) j - (pnk (m+2-j-j) j:ℝ) := by
  have h := pnkStep (m+2-j-1) (j-1)
  rw [show m+2-j-1+1=m+2-j by omega,Nat.sub_add_cancel (show 1≤j by omega),
    show m+2-j-1=m-(j-1) by omega,show m-(j-1)-(j-1)=m+2-j-j by omega] at h
  simp [C0,coreCount,h]
end
end Sun.Hess

namespace Sun.Hess
open Sun.Blend Finset OMA.S_mo_479342
noncomputable section

def P (k n : ℕ) : ℝ := cap k n

def Q (k n : ℕ) := P k n - P k (n-1)

def lag (k n : ℕ) : ℝ := pnk n k
variable {m k n : ℕ}

lemma P_pos (p : 1≤k) (n : ℕ) : 0 < P k n := cp p n

lemma lag_eq (h : k≤n) : lag k n = P k (n-k) := by simp only [lag,P,cap,Nat.sub_add_cancel h]

lemma lag_zero (h : n<k) : lag k n = 0 := by simp [lag,pnkZero n k h]

lemma price_eq (p : 2*k ≤ m) : price m k = P k (m-2*k) / P k (m-k-1) :=
  price_rate p

lemma plain (p : 1≤k) (u : 2*k ≤ m) : 0 < price m k := by
  rw [price_eq u]
  exact div_pos (P_pos p _) (P_pos p _)

lemma credit_at (p : 2≤k) (u : m=n+2*k) :
    C0 m (k-1) - C0 (m+1) k = Q k (n+2) - lag k (n+2) := by
  rw [core_predecessor p (by omega)]
  simp only [Q,P,cap,lag,C0,coreCount,Int.cast_natCast,
    show m+2-k=n+2+k by omega,show m+1-k=n+1+k by omega, show n+2-1=n+1 by omega,
    show n+2+k-k=n+2 by omega]
  ring

lemma scaled_price (p : 1≤k) (u : m=n+2*k) :
    price m k * S0 m k = P k n := by
  rw [price,div_mul_cancel₀ _ (Spos p (by omega)).ne']
  simp only [P,cap,C0,coreCount,Int.cast_natCast,show m-k=n+k by omega]

theorem test (p : 2≤k) (u : m=n+2*k) (c : 0 < curvature m k) :
    Minor m k ↔ drift m k * (rate k n - Blend.slope m k) ≤ curvature m k *
      (price m k + (Q k (n+2)-lag k (n+2))/P k n) := by
  have t := plain (show 1≤k by omega) (show 2*k ≤ m by omega)
  have q := Spos (show 1≤k by omega) (show k < m by omega)
  have r := drift_rate (show 1≤k by omega) (show 2*k ≤ m by omega)
  rw [show m-2*k=n by omega] at r
  have w : (price m k + (Q k (n+2)-lag k (n+2))/P k n)*price m k =
      price m k ^ 2 + (Q k (n+2)-lag k (n+2))/S0 m k := by
    rw [← scaled_price (by omega) u]
    field_simp
  rw [normalize_core p (by omega) c,credit_at p u,←w,←mul_assoc (curvature m k),r,
    show (price m k * (rate k n-Blend.slope m k))^2 =
      price m k*(rate k n-Blend.slope m k)*(rate k n-Blend.slope m k)*price m k by ring,
    mul_le_mul_iff_left₀ t]
end
end Sun.Hess

namespace Sun.Hess
open Sun.Blend Finset OMA.S_mo_479342
noncomputable section
variable {m k n a b r : ℕ} {x g : ℝ}

lemma stepP (p : 1≤k) (n : ℕ) : rate k n * P k n = P k (n+1) :=
  div_mul_cancel₀ _ (P_pos p n).ne'

lemma rateP (p : 1≤k) (n : ℕ) : 0 < rate k n :=
  div_pos (P_pos p (n+1)) (P_pos p n)

lemma walk (p : 1≤k) (h : 0 ≤ x)
    (z : ∀ j, a ≤ j → j < a+r → x ≤ rate k j) :
    x^r * P k a ≤ P k (a+r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have q := mul_le_mul (z (a+r) (by omega) (by omega))
      (ih fun j h1 h2 => z j h1 (by omega)) (by have := P_pos p a; positivity)
      (rateP p _).le
    rw [stepP p] at q
    rw [pow_succ',mul_assoc,Nat.add_succ a r]
    exact q

lemma walk_pair (p : 1≤k) (h : 0 ≤ x)
    (z : ∀ j, j < r → x * rate k (b+j) ≤ rate k (a+j)) :
    x^r * P k (b+r) * P k a ≤ P k (a+r) * P k b := by
  induction r with
  | zero => simp [mul_comm]
  | succ r ih =>
    have t := P_pos p (b+r)
    have v := P_pos p a
    have q := mul_le_mul (z r (by omega))
      (ih fun j h1 => z j (by omega)) (by positivity) (rateP p _).le
    rw [Nat.add_succ b r,Nat.add_succ a r,← stepP p (b+r),← stepP p (a+r),pow_succ]
    linarith only [q]

lemma accumulate (p : 1≤k) (h : 0 ≤ g)
    (z : ∀ j, a ≤ j → j < a+r → g * rate k j ≤ delta k j) :
    (1+r*g) * rate k (a+r) ≤ rate k a := by
  induction r with
  | zero => simp
  | succ r ih =>
    have e := z (a+r) (by omega) (by omega)
    unfold delta at e
    have f := ih fun j h1 h2 => z j h1 (by omega)
    have t : 0 ≤ (r:ℝ)*g := by positivity
    have u := mul_nonneg h (rateP p (a+r)).le
    have d : rate k (a+r+1) ≤ rate k (a+r) := by linarith only [u,e]
    rw [Nat.add_succ a r,Nat.cast_succ r]
    linarith only [e,f,mul_le_mul_of_nonneg_left d t,mul_le_mul_of_nonneg_left d h]
end
end Sun.Hess

/-! ## Ratio comparisons below the range of the integral estimates -/

namespace Sun.Hess.Grid
open Sun.Chain Sun.Guards Sun.RowPacket Sun.Mixed Sun.Packet
open Sun.Blend
variable {k j t w l : ℕ}
variable {x : ℤ}


lemma go (h : ∀ i < w, |entries k x j i| < (2:ℤ)^gridBits)
    (a : judge w (pile gridBits w (entries k x j))) (i : ℕ) (hi : i < w) :
    0 ≤ entries k x j i :=
  judge_true (fun i hi => ⟨(abs_lt.mp (h i hi)).1.le,(abs_lt.mp (h i hi)).2⟩) a i hi

lemma back (h : ∀ i < w, |entries k x j i| < (2:ℤ)^gridBits)
    (a : judge w (-pile gridBits w (entries k x j))) (i : ℕ) (hi : i < w) :
    entries k x j i ≤ 0 := by
  have d (i : ℕ) (hi : i<w) :
      -(2:ℤ)^gridBits ≤ times (-1) (entries k x j) i ∧ times (-1) (entries k x j) i < 2^gridBits := by
    have g := abs_lt.mp (h i hi)
    rw [times,neg_one_mul]
    exact ⟨(neg_le_neg g.2.le),neg_lt.mp g.1⟩
  have z := judge_true d (by simpa only [pile_mul,neg_one_mul]) i hi
  simpa only [times,neg_one_mul,neg_nonneg] using z

lemma box_end (ht : t ≤ 1999) (e : fence k t) :
    0 ≤ lowEnd k t ∧ lowEnd k t < 2097152 ∧
      lowEnd k t * cap k t ≤ baseQ*cap k (t+1) ∧
      baseQ*cap k (t+1) ≤ (lowEnd k t+1)*cap k t := by
  unfold fence at e
  dsimp only at e
  rw [decide_eq_true_eq,sample _ (by omega),sample _ (by omega)] at e
  exact e

lemma floor (p : 1 ≤ k) (ht : t ≤ 1999) (hj : j+w ≤ 2000)
    (e : fence k t) (a : judge w (compare k (lowEnd k t+1) j w)) (u : j ≤ l) (v : l < j+w) :
    rate k t ≤ rate k l := by
  obtain ⟨o,q,_,z⟩ := box_end ht e
  rw [scan_eq k _ hj] at a
  have h := go (entry_bound k (x:=lowEnd k t+1) (by omega) (by omega) hj) a (l-j) (by omega)
  rw [warp,Nat.add_sub_of_le u,sub_nonneg] at h
  have b : (0:ℝ) < ↑baseQ := by norm_num [baseQ]
  apply le_trans (b:=((lowEnd k t+1:ℤ):ℝ)/(baseQ:ℝ))
  · rw [rate,div_le_div_iff₀ (cp p _) b,mul_comm _ (baseQ:ℝ)]
    exact_mod_cast z
  rw [rate,div_le_div_iff₀ b (cp p _),mul_comm _ (baseQ:ℝ)]
  exact_mod_cast h

lemma ceiling (p : 1 ≤ k) (ht : t ≤ 1999) (hj : j+w ≤ 2000)
    (e : fence k t) (a : judge w (-compare k (lowEnd k t) j w)) (u : j ≤ l) (v : l < j+w) :
    rate k l ≤ rate k t := by
  obtain ⟨o,q,z,_⟩ := box_end ht e
  rw [scan_eq k _ hj] at a
  have h := back (entry_bound k o q.le hj) a (l-j) (by omega)
  rw [warp,Nat.add_sub_of_le u,sub_nonpos] at h
  have b : (0:ℝ) < ↑baseQ := by norm_num [baseQ]
  apply le_trans (b:=(lowEnd k t:ℝ)/(baseQ:ℝ))
  · rw [rate,div_le_div_iff₀ (cp p _) b,mul_comm _ (baseQ:ℝ)]
    exact_mod_cast h
  rw [rate,div_le_div_iff₀ b (cp p _),mul_comm _ (baseQ:ℝ)]
  exact_mod_cast z
end Sun.Hess.Grid

namespace Sun.Hess.Grid
open Sun.Chain Sun.Guards Sun.RowPacket Sun.Mixed Sun.Packet

theorem values : inspect 48 977 = true := certificates.2.2.1

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem rows {k : ℕ} (h : 48≤k) (u : k ≤ 1024) : scanRow k = true := by
  have f := values
  rw [inspect,every_eq] at f
  have t := allBelowEq _ 977 f (k-48) (by omega)
  simpa only [Nat.add_sub_of_le h] using t
end Sun.Hess.Grid

namespace Sun.Hess.Grid
open Sun.Chain Sun.Guards Sun.RowPacket Sun.Mixed Sun.Packet
open Sun.Blend

structure Chart (k : ℕ) : Prop where
  bound : rate k (bot k) ≤ 1.3
  first : ∀ l, 1 ≤ l → l ≤ top k → rate k (top k) ≤ rate k l
  low : ∀ l, 1 ≤ l → l ≤ bot k → rate k (bot k) ≤ rate k l
  high : ∀ l, bot k ≤ l → l ≤ top k → rate k l ≤ rate k (bot k)
variable {k : ℕ}

lemma chart (p : 48 ≤ k) (q : k ≤ 1024) : Chart k := by
  have y := rows p q
  have a : 600 ≤ bot k ∧ bot k ≤ 1999 ∧ bot k ≤ top k ∧ top k ≤ 1999 := by
    unfold bot top
    omega
  simp only [scanRow,Bool.and_eq_true,decide_eq_true_eq] at y
  obtain ⟨⟨⟨⟨⟨r,t⟩,s⟩,h⟩,l⟩,u⟩ := y
  have d : 1≤k := by omega
  constructor
  · rw [sample _ (by omega),sample _ (by omega)] at r
    rw [rate,div_le_iff₀ (cp d _)]
    have t : 10*(cap k (bot k+1):ℝ) ≤ 13*(cap k (bot k):ℝ) := by exact_mod_cast r
    linarith only [t]
  · intro i x z
    rcases z.eq_or_lt with hi|hi
    · exact hi ▸ le_rfl
    exact floor d (by omega) (by omega) t h x (by omega)
  · intro i x z
    rcases z.eq_or_lt with hi|hi
    · exact hi ▸ le_rfl
    exact floor d (by omega) (by omega) s l x (by omega)
  intro i x z
  rcases x.eq_or_lt with hi|hi
  · exact hi ▸ le_rfl
  exact ceiling d (by omega) (by omega) s u (by omega) (by omega)

lemma chart_full (p : 48 ≤ k) : Chart k := by
  rcases le_total k 1024 with q|q
  · exact chart p q
  have a : bot k = bot 1024 := by unfold bot;omega
  have f : top k = top 1024 := by unfold top;omega
  have e (j : ℕ) (hj : j ≤ 1023) : rate k j = rate 1024 j := by
    rw [rate,rate,capFull (show j+1≤k by omega),capFull (show j≤k by omega),
      capFull (show j+1≤1024 by omega),capFull (show j≤1024 by omega)]
  have h := chart (k:=1024) (by decide) le_rfl
  have y : top 1024 = 1023 := by decide
  have z : bot 1024 = 600 := by decide
  constructor
  · rw [a,e _ (by omega)]; exact h.bound
  · intro j x t
    rw [f,e _ (by omega),e _ (by omega)]
    exact h.first j x (by omega)
  · intro j x t
    rw [a,e _ (by omega),e _ (by omega)]
    exact h.low j x (by omega)
  intro j x t
  rw [a,e _ (by omega),e _ (by omega)]
  exact h.high j (by omega) (by omega)
end Sun.Hess.Grid

/-! ## Uniform difference bounds for lengths from 5 through 47 -/

namespace Sun.Chain
open Mixed Centered

def layer (k : ℕ) : ℕ → ℕ → Seq
  | 0, j => part j k
  | r+1, j => layer k r (j+1) - layer k r j

lemma plain_kill {k : ℕ} {L : List ℕ} (v : Valid k L) (r j : ℕ) :
    Kills L (layer k r j) := by
  induction r generalizing j with
  | zero =>
    have h : part j k = seq k 0 j := by
      ext n
      simp only [part,seq,z,← Nat.cast_add,if_pos (Int.natCast_nonneg _),Int.toNat_natCast]
    rw [layer,h]
    exact v.plain _ (by omega)
  | succ r ih =>
    rw [layer]
    exact (ih _).sub (ih _)

lemma distribute (f g : Seq) : scale (f-g) = scale f - scale g := by
  ext n
  simp [scale,mul_sub]

lemma scaled_kill {k : ℕ} {L : List ℕ} (v : Valid k L) (r j : ℕ) :
    Kills L (scale (layer k (r+1) j)) := by
  induction r generalizing j with
  | zero =>
    have h : layer k 1 j = seq k 1 ((j:ℤ)+1) := by
      ext n
      simp only [layer,part,Pi.sub_apply,seq,z,
        show (j:ℤ)+1+n-1=(j:ℤ)+n by omega,
        if_pos (show 0≤(j:ℤ)+1+n by omega), if_pos (show 0≤(j:ℤ)+n by omega)]
      simp only [←Nat.cast_one (R:=ℤ),←Nat.cast_add,Int.toNat_natCast]
    rw [h]
    exact v.scaled _ (by omega)
  | succ r ih =>
    rw [layer,distribute]
    exact (ih _).sub (ih _)

lemma plain_band {M j w r : ℕ} (k : ℕ) (h : j+w+r ≤ M+1) (hu : M ≤ 8100) :
    forward (fun u => plain M u w k) r j = pile bits w (layer k r j) := by
  induction r generalizing j with
  | zero => exact read_plain k (by omega) hu
  | succ r ih => rw [forward,layer,pile_sub,ih (by omega),ih (by omega)]

lemma scaled_band {M j w r : ℕ} (k : ℕ) (h : j+w+r ≤ M+1) (hu : M ≤ 8100) :
    forward (fun u => wt M u w k) r j = pile bits w (scale (layer k r j)) := by
  induction r generalizing j with
  | zero => exact read_wt k (by omega) hu
  | succ r ih => rw [forward,layer,distribute,pile_sub,ih (by omega),ih (by omega)]

lemma size_layer (k j r n : ℕ) (h : j+n+r ≤ 8100) :
    |layer k r j n| ≤ 2^r * (2:ℤ)^360 := by
  induction r generalizing j with
  | zero =>
    simp only [layer,part,abs_of_nonneg (Int.natCast_nonneg _),pow_zero,one_mul]
    exact_mod_cast (exp_limit k (j+n) (by omega)).le
  | succ r ih =>
    rw [layer,Pi.sub_apply,pow_succ]
    apply (abs_sub _ _).trans
    linarith only [ih j (by omega),ih (j+1) (by omega)]
end Sun.Chain

namespace Sun.Chain
open Sun.Mixed Sun.RowPacket

lemma checked {s : ℕ} {L : List ℕ} {f : Seq}
    (h : ∀ i < L.sum, |f i| * 2^L.length < (2:ℤ)^s)
    (a : scan s L (pile s L.sum f)) : initial L f = true := by
  induction L generalizing f with
  | nil => rfl
  | cons d L ih =>
    rw [List.sum_cons] at h a
    rw [scan,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at a
    rw [List.length_cons,pow_succ] at h
    have b (i : ℕ) (hi : i < d+L.sum) : -(2:ℤ)^s ≤ f i ∧ f i < 2^s := by
      have e := (le_mul_of_one_le_right (abs_nonneg (f i))
        (one_le_pow₀ (by norm_num : (1:ℤ) ≤ 2) (n:=L.length+1))).trans_lt (by
          rw [pow_succ]
          exact h i hi)
      exact ⟨(abs_lt.mp e).1.le,(abs_lt.mp e).2⟩
    rw [flags_eq] at a
    have g := Guards.nonneg s (d+L.sum) _ f b
      (by rw [←flags_eq];exact plus_mark fun i hi => (b i hi).1) a.1.2
    have t := a.2
    rw [pull_eq _ _ _ _ (fun i hi => ⟨g i hi,(b i hi).2⟩)] at t
    have w (i : ℕ) (hi : i<L.sum) :
        |jump d f i| * 2^L.length < (2:ℤ)^s := by
      unfold jump
      linarith only [h (i+d) (by omega),h i (by omega),
        mul_le_mul_of_nonneg_right (abs_sub (f (i+d)) (f i)) (show 0 ≤ (2:ℤ)^L.length by positivity)]
    have j := ih w t
    have c (n : ℕ) (hn : n ≤ d) : allBelow (fun i => decide (0 ≤ f i)) n = true := by
      induction n with
      | zero => rfl
      | succ n hx => simp only [allBelow,hx (by omega),g n (by omega),decide_true,Bool.and_self]
    simp only [initial,a.1.1,decide_true,c d le_rfl,j,Bool.and_self]

theorem certify {s : ℕ} {L : List ℕ} {f : Seq} (kill : Kills L f)
    (h : ∀ i < L.sum, |f i| * 2^L.length < (2:ℤ)^s)
    (a : scan s L (pile s L.sum f)) : ∀ i, 0 ≤ f i :=
  positive L f kill (checked h a)
end Sun.Chain

namespace Sun.Chain
open Mixed

def expr (k r j : ℕ) (A B C D : ℤ) : Seq :=
  times A (layer k r j) + times B (layer k (r+1) j) +
  times C (layer k (r+2) j) + times D (scale (layer k (r+1) j))

lemma expr_kill {L : List ℕ} {k : ℕ} (v : Valid k L) (r j : ℕ) (A B C D : ℤ) :
    Kills L (expr k r j A B C D) :=
  (((mul_kill A (plain_kill v r j)).add (mul_kill B (plain_kill v (r+1) j))).add
    (mul_kill C (plain_kill v (r+2) j))).add (mul_kill D (scaled_kill v r j))

lemma compute_eq {k r j w : ℕ} (A B C D : ℤ)
    (hr : r ≤ 2) (hj : j ≤ 1919) (hw : w ≤ 6100) :
    compute k r j w A B C D = pile bits w (expr k r j A B C D) := by
  have v (u : ℕ) (hu : u ≤ 4) := plain_band (M:=1923+w) (j:=j) (r:=u) (w:=w) k
    (by omega) (by omega)
  have t := scaled_band (M:=1923+w) (j:=j) (r:=r+1) (w:=w) k (by omega) (by omega)
  simp only [compute,v _ (show r ≤ 4 by omega),v _ (show r+1 ≤ 4 by omega),
    v _ (show r+2 ≤ 4 by omega),t,expr,pile_add,pile_mul]

lemma small_expr {k r j w u : ℕ} (hr : r ≤ 2) (hj : j ≤ 1919) (hw : w ≤ 6100) (hu : u ≤ 48)
    {A B C D : ℤ} (hb : ok A B C D) (i : ℕ) (hi : i < w) :
    |expr k r j A B C D i| * 2^u < (2:ℤ)^bits := by
  rw [ok,decide_eq_true_eq] at hb
  have h (t : ℕ) (ht : t ≤ 4) (z : ℤ) (hz : |z| ≤ 2^24) :
      |z * layer k t j i| ≤ 2^388 := by
    rw [abs_mul]
    apply le_trans (mul_le_mul hz (size_layer k j t i (by omega)) (abs_nonneg _) (by norm_num))
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) ht) (by positivity)) (by positivity))
    decide
  have hd : |D*i| ≤ 2^24 := by
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    linarith only [mul_le_mul hb.2.2.2 (show (i:ℤ)≤6100 by omega)
      (Int.natCast_nonneg _) (by norm_num)]
  have e : |expr k r j A B C D i| ≤ (4:ℤ)*2^388 := by
    simp only [expr,times,scale,Pi.add_apply,←mul_assoc]
    apply (abs_add_le _ _).trans
    apply le_trans (add_le_add (abs_add_le _ _) (h (r+1) (by omega) (D*i) hd))
    apply le_trans (add_le_add (add_le_add (abs_add_le _ _) (h (r+2) (by omega) C hb.2.2.1)) le_rfl)
    linarith only [h r (by omega) A hb.1,h (r+1) (by omega) B hb.2.1]
  have p := mul_le_mul e (pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) hu)
    (by positivity) (by positivity)
  exact lt_of_le_of_lt p (by decide)

lemma trial_valid {k r j : ℕ} {L : List ℕ} (v : Valid k L) (hr : r ≤ 2) (hj : j ≤ 1919)
    (hw : L.sum ≤ 6100) (hl : L.length ≤ 48)
    {A B C D : ℤ} (h : trial k r j L A B C D) (i : ℕ) :
    0 ≤ A * layer k r j i + (B+D*i) * layer k (r+1) j i + C * layer k (r+2) j i := by
  rw [trial,Bool.and_eq_true,compute_eq A B C D hr hj hw] at h
  have e := certify (expr_kill v r j A B C D) (small_expr hr hj hw hl h.1) h.2 i
  simp only [expr,times,scale,Pi.add_apply] at e
  linarith only [e]
end Sun.Chain

namespace Sun.Chain

def Enclosure (k r : ℕ) : Prop :=
  ∀ m : ℕ, 1920 ≤ m →
  let z := fun t => forward (fun i => (cap k i:ℤ)) t (m-k-1)
  let t := 18*(4*((m:ℤ)+r)+k*((k:ℤ)-5))
  let a := t*z (r+1) - 72*((k:ℤ)-1-r)*z r - charge k r * z (r+2)
  (-72 * down k r * z (r+1)) ≤ a ∧ a ≤ 72*up k r*z (r+1)

def Bands (k : ℕ) : Prop := Enclosure k 0 ∧ Enclosure k 1 ∧ (15 ≤ k → Enclosure k 2)

lemma fix_layer {k m : ℕ} (hk : k ≤ 47) (hm : 1920 ≤ m) (r : ℕ) :
    layer k r (1919-k) (m-1920) =
      forward (fun i => (cap k i:ℤ)) r (m-k-1) := by
  have e (j : ℕ) :
      layer k r j (m-1920) = forward (fun i => (cap k i:ℤ)) r (j+(m-1920)) := by
    induction r generalizing j with
    | zero => rfl
    | succ r ih =>
      rw [layer,Pi.sub_apply,ih,ih,forward,show j+1+(m-1920)=j+(m-1920)+1 by omega]
  rw [e,show 1919-k+(m-1920)=m-k-1 by omega]

lemma enclose {k r : ℕ} {L : List ℕ} (v : Valid k L) (hr : r ≤ 2) (hk : k ≤ 47)
    (hs : L.sum ≤ 6100) (hl : L.length ≤ 48) (h : pair k r L) : Enclosure k r := by
  unfold pair at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  intro m hm z t a
  have l := trial_valid v hr (by omega) hs hl h.1 (m-1920)
  have u := trial_valid v hr (by omega) hs hl h.2 (m-1920)
  rw [fix_layer hk hm,fix_layer hk hm,fix_layer hk hm,Nat.cast_sub hm] at l u
  norm_num only [Nat.cast_ofNat] at l u
  dsimp [a,t,z]
  constructor <;> linarith only [l,u]

theorem test_ok {k : ℕ} {U T L : List ℕ} (hk : 5 ≤ k) (hu : k ≤ 47)
    (h : tests k U T L) : Bands k := by
  simp only [tests,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨p,⟨s,l⟩⟩,a⟩,b⟩,c⟩ := h
  have v := of_proper (by omega) p
  exact ⟨enclose v (by decide) hu s l a,enclose v (by decide) hu s l b,
    fun h₁ => enclose v (by decide) hu s l (c.resolve_left (by omega))⟩
end Sun.Chain

/-! ## From the recurrence certificates to growth and curvature -/

namespace Sun.Chain
noncomputable section

def middle (m k : ℕ) : ℝ := (m:ℝ)+k*((k:ℝ)-5)/4

def adjust (k : ℕ) : ℝ :=
  if 15 ≤ k then ((k:ℝ)*((k:ℝ)+1)*(2*k+1)-6*k)/72 else 0

structure Input (M t c b : ℝ) : Prop where
  floor : 1920 ≤ M
  range : 5 ≤ t
  high : 51*t ≤ M
  low : 0 ≤ c
  shape : c ≤ 1.25*M
  small : b=1 ∨ b=25 ∧ t≤7 ∧ c=0

theorem input {m k : ℕ} (hm : 1920 ≤ m) (hk : 5 ≤ k) (hu : k ≤ 47) :
    Input (middle m k) k (adjust k) (if k ≤ 7 then 25 else 1) := by
  have x : (5:ℝ) ≤ k := by exact_mod_cast hk
  have y : (k:ℝ) ≤ 47 := by exact_mod_cast hu
  have z : (1920:ℝ) ≤ m := by exact_mod_cast hm
  have e : 51*(k:ℝ) ≤ middle m k := by
    unfold middle
    linarith only [z,y,sq_nonneg ((k:ℝ)-47)]
  refine ⟨?_,x,e,?_,?_,?_⟩
  · unfold middle
    exact z.trans (le_add_of_nonneg_right (by have := sub_nonneg.mpr x;positivity))
  · unfold adjust
    split
    · have u : 6 ≤ ((k:ℝ)+1)*(2*k+1) := by nlinarith only [x,sq_nonneg (k:ℝ)]
      linarith only [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg k (α:=ℝ))]
    exact le_rfl
  · unfold adjust
    split
    · have u := mul_le_mul (show (k:ℝ)+1≤48 by linarith only [y])
        (show 2*(k:ℝ)+1≤95 by linarith only [y]) (by positivity) (by norm_num)
      linarith only [e,x,mul_le_mul_of_nonneg_left u (Nat.cast_nonneg k (α:=ℝ))]
    linarith only [e,x]
  split
  · rename_i h
    exact Or.inr ⟨rfl,by exact_mod_cast h,if_neg (by omega)⟩
  exact Or.inl rfl

structure Fit (M t c b S G H L : ℝ) : Prop where
  p : 0 < S
  g : |M*G - (t-1)*S - c*H| ≤ G
  h : |(M+1)*H - (t-2)*G - c*L| ≤ b*H
  last : (M-62)*L ≤ (t-3)*H ∧ (t-3)*H ≤ (M+3)*L
variable {M t c b S G H L : ℝ}

lemma positive (p : Input M t c b) (h : Fit M t c b S G H L) :
    0 < G ∧ 0 < H ∧ 0 < L := by
  have g0 := (abs_nonneg _).trans h.g
  have bp : 0 < b := by rcases p.small with rfl|⟨rfl,_⟩ <;> norm_num
  have h0 := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h.h) bp
  have l0 : 0 ≤ L := nonneg_of_mul_nonneg_right
    ((mul_nonneg (show 0 ≤ t-3 by linarith only [p.range]) h0).trans h.last.2)
    (by linarith only [p.floor])
  have g1 : 0 < G := by
    by_contra! e
    linarith only [e,(abs_le.mp h.g).1,mul_nonneg p.low h0,
      mul_pos (show 0<t-1 by linarith only [p.range]) h.p,
      mul_nonpos_of_nonneg_of_nonpos (show 0≤M by linarith only [p.floor]) e]
  have h1 : 0 < H := by
    by_contra! e
    linarith only [e,(abs_le.mp h.h).1,mul_nonneg p.low l0,
      mul_pos (show 0<t-2 by linarith only [p.range]) g1,
      mul_nonpos_of_nonneg_of_nonpos bp.le e,
      mul_nonpos_of_nonneg_of_nonpos (show 0≤M by linarith only [p.floor]) e]
  exact ⟨g1,h1,pos_of_mul_pos_right
    ((mul_pos (show 0<t-3 by linarith only [p.range]) h1).trans_le h.last.2)
    (by linarith only [p.floor])⟩

structure Ratios (M t c b r z w : ℝ) : Prop where
  rp : 0 < r
  zp : 0 < z
  wp : 0 < w
  e : |M*r-(t-1)-c*r*z| ≤ r
  f : |(M+1)*z-(t-2)-c*z*w| ≤ b*z
  top : (M-62)*w ≤ t-3
  bot : t-3 ≤ (M+3)*w

theorem ratios (p : Input M t c b) (h : Fit M t c b S G H L) :
    Ratios M t c b (G/S) (H/G) (L/H) := by
  obtain ⟨g,u,l⟩ := positive p h
  have sp := h.p
  refine ⟨by positivity,by positivity,by positivity,?_,?_,?_,?_⟩
  · rw [show M*(G/S)-(t-1)-c*(G/S)*(H/G)=(M*G-(t-1)*S-c*H)/S by field_simp,
      abs_div,abs_of_pos sp]
    exact div_le_div_of_nonneg_right h.g sp.le
  · rw [show (M+1)*(H/G)-(t-2)-c*(H/G)*(L/H)=((M+1)*H-(t-2)*G-c*L)/G by field_simp,
      abs_div,abs_of_pos g,←mul_div_assoc]
    exact div_le_div_of_nonneg_right h.h g.le
  · rw [←mul_div_assoc,div_le_iff₀ u];exact h.last.1
  rw [←mul_div_assoc,le_div_iff₀ u];exact h.last.2
end
end Sun.Chain

namespace Sun.Chain
noncomputable section
open Sun.Blend OMA.S_mo_479342

theorem complete {k : ℕ} (hk : 5 ≤ k) (hu : k ≤ 47) : Bands k := by
  obtain ⟨U,T,L,h⟩ := certificates.2.2.2 k hk hu
  exact test_ok hk hu h

def level (m k r : ℕ) : ℝ :=
  (forward (fun i => (cap k i:ℤ)) r (m-k-1) : ℤ)

lemma enclosureR {k m r : ℕ} (hm : 1920 ≤ m) (h : Enclosure k r) :
    let z := level m k
    let a := (middle m k + r)*z (r+1) - ((k:ℝ)-1-r)*z r - (charge k r : ℝ)/72*z (r+2)
    (-(down k r:ℝ)*z (r+1)) ≤ a ∧ a ≤ (up k r:ℝ)*z (r+1) := by
  have g := h m hm
  dsimp only at g
  obtain ⟨l,u⟩ := g
  have a := Int.cast_le (R:=ℝ) |>.mpr l
  have b := Int.cast_le (R:=ℝ) |>.mpr u
  push_cast at a b
  dsimp only [level,middle]
  constructor <;> linarith only [a,b]

lemma coeff {r : ℕ} (h : r < 2) (k : ℕ) : (charge k r:ℝ)/72 = adjust k := by
  simp only [charge,h,and_true,adjust]
  split <;> push_cast <;> ring

lemma fit_level {m k : ℕ} (hm : 1920 ≤ m) (hk : 5 ≤ k) (hu : k ≤ 47) :
    ∃ l : ℝ, Fit (middle m k) k (adjust k) (if k ≤ 7 then 25 else 1)
      (level m k 0) (level m k 1) (level m k 2) l := by
  obtain ⟨u,v,w⟩ := complete hk hu
  have a := enclosureR hm u
  have b := enclosureR hm v
  dsimp only at a b
  rw [coeff (by decide)] at a b
  norm_num [down,up] at a b
  have p : 0 < level m k 0 := by
    unfold level
    rw [forward,Int.cast_natCast]
    exact cp (by omega) _
  let e : ℝ := if k ≤ 7 then 25 else 1
  have f : |(middle m k+1)*level m k 2 - ((k:ℝ)-2)*level m k 1 -
      adjust k * level m k 3| ≤ e * level m k 2 := by
    push_cast [apply_ite] at b
    unfold e
    rw [abs_le]
    split_ifs at b ⊢ <;> constructor <;> linarith only [b.1,b.2]
  have g : |middle m k*level m k 1 - ((k:ℝ)-1)*level m k 0 -
      adjust k * level m k 2| ≤ level m k 1 := by
    rw [abs_le]
    constructor <;> linarith only [a.1,a.2]
  by_cases hy : 15 ≤ k
  · refine ⟨level m k 3,p,g,f,?_⟩
    have c := enclosureR hm (w hy)
    norm_num [charge,down,up] at c
    constructor <;> linarith only [c.1,c.2]
  have d : adjust k = 0 := if_neg hy
  have ep : 0 < e := by unfold e;split <;> norm_num
  have t := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans f) ep
  have s := (input hm hk hu).floor
  have mp : 0 < middle m k := by linarith
  let L := ((k:ℝ)-3)*level m k 2 / middle m k
  have hL : 0 ≤ L := div_nonneg (mul_nonneg (by have : (5:ℝ) ≤ k := by exact_mod_cast hk
                                                linarith) t) mp.le
  have eq : middle m k*L = ((k:ℝ)-3)*level m k 2 := mul_div_cancel₀ _ mp.ne'
  refine ⟨L,p,g,?_,?_⟩
  · rwa [d,zero_mul] at f ⊢
  constructor <;> linarith only [eq,hL]
end
end Sun.Chain

namespace Sun.Chain
noncomputable section
variable {M t c b r z w : ℝ}

lemma adjust_max {k : ℕ} (hk : k ≤ 47) : adjust k ≤ 3000 := by
  unfold adjust
  split
  · have h : (k:ℝ) ≤ 47 := by exact_mod_cast hk
    have e := mul_le_mul (mul_le_mul h (show (k:ℝ)+1 ≤ 48 by linarith) (by positivity) (by norm_num))
      (by linarith : 2*(k:ℝ)+1 ≤ 95) (by positivity) (by norm_num)
    linarith only [e,Nat.cast_nonneg k (α:=ℝ)]
  norm_num

lemma small_rates (p : Input M t c b) (h : Ratios M t c b r z w) :
    w ≤ 0.02 ∧ z ≤ 0.0202 ∧ r ≤ 0.0202 := by
  have mp : 0 < M := by linarith only [p.floor]
  have a : w ≤ 0.02 := by
    apply le_of_mul_le_mul_left _ (show 0 < M-62 by linarith only [p.floor])
    linarith only [p.high,p.range,h.top]
  have d : z ≤ 0.0202 := by
    rcases p.small with eq|⟨eq,hl,hc⟩
    · have g := (abs_le.mp h.f).2
      rw [eq] at g
      have u := mul_le_mul p.shape a h.wp.le (by positivity)
      apply le_of_mul_le_mul_left _ mp
      linarith only [mul_le_mul_of_nonneg_right u h.zp.le,p.high,g,mp]
    have g := (abs_le.mp h.f).2
    rw [eq,hc] at g
    apply le_of_mul_le_mul_left _ (show 0<M-24 by linarith only [p.floor])
    linarith only [p.floor,hl,g]
  refine ⟨a,d,?_⟩
  have u := mul_le_mul p.shape d h.zp.le (by positivity)
  apply le_of_mul_le_mul_left _ (show 0<0.97475*M-1 by linarith only [p.floor])
  linarith only [mul_le_mul_of_nonneg_right u h.rp.le,p.high,(abs_le.mp h.e).2,mp]

lemma scaled_rates (p : Input M t c b) (h : Ratios M t c b r z w) :
    t-1 ≤ (M+1)*r ∧ 0.974*M*r ≤ t-1 := by
  have hz := (small_rates p h).2.1
  have mp : 0 < M := by linarith only [p.floor]
  have e := mul_le_mul p.shape hz h.zp.le (by positivity)
  constructor
  · linarith only [(abs_le.mp h.e).1,mul_nonneg (mul_nonneg p.low h.rp.le) h.zp.le]
  linarith only [(abs_le.mp h.e).2,mul_le_mul_of_nonneg_right e h.rp.le,
    mul_le_mul_of_nonneg_right p.floor h.rp.le,h.rp.le]

lemma curvature_rates (p : Input M t c b) (h : Ratios M t c b r z w) (hc : c ≤ 3000) :
    0.93 ≤ M*(r-z) ∧ M*(r-z) ≤ 1.15 := by
  obtain ⟨hw,hz,hr⟩ := small_rates p h
  have mp : 0 < M := by linarith only [p.floor]
  obtain ⟨u,v⟩ := abs_le.mp h.e
  obtain ⟨s,g⟩ := abs_le.mp h.f
  rcases p.small with eb|⟨eb,ht,ec⟩
  · rw [eb] at s g
    have b : 0 ≤ r-w := by
      apply nonneg_of_mul_nonneg_right _ mp
      linarith only [h.top,u,hr,hw,mul_nonneg (mul_nonneg p.low h.rp.le) h.zp.le]
    have t₁ : c*r*z ≤ 1.23 :=
      (mul_le_mul (mul_le_mul hc hr h.rp.le (by norm_num)) hz h.zp.le
        (by norm_num)).trans (by norm_num)
    have rw0 : M*(r-w) ≤ 3.32 := by linarith only [v,h.bot,hr,hw,t₁]
    have d : c*(r-w) ≤ 4.15 := by
      linarith only [mul_le_mul_of_nonneg_right p.shape b,rw0]
    have E := mul_le_mul d hz h.zp.le (by norm_num)
    constructor
    · linarith only [hr,g,u,mul_nonneg (mul_nonneg p.low b) h.zp.le]
    linarith only [hr,hz,s,v,E]
  rw [eb,ec] at s g
  rw [ec] at u v
  have zsmall : z ≤ 0.00264 := by
    linarith only [g,mul_le_mul_of_nonneg_right p.floor h.zp.le,ht]
  have rsmall : r ≤ 0.00313 := by
    linarith only [v,mul_le_mul_of_nonneg_right p.floor h.rp.le,ht]
  constructor <;> linarith only [s,g,u,v,zsmall,rsmall]
end
end Sun.Chain

namespace Sun.Chain
open Sun.Blend OMA.S_mo_479342
noncomputable section

lemma values {m k : ℕ} (h : k < m) :
    level m k 0 = S0 m k ∧ level m k 1 = F0 m k - S0 m k ∧
    level m k 2 = T0 m k - F0 m k - (F0 m k - S0 m k) := by
  simp only [level,forward,cap,S0,F0,T0,show m-k-1+k=m-1 by omega,
    show m-k-1+1+k=m by omega,show m-k-1+1+1+k=m+1 by omega,
    Int.cast_sub,Int.cast_natCast,and_self]

theorem rates {m k : ℕ} (hm : 1920 ≤ m) (hk : 5 ≤ k) (hu : k ≤ 47) :
    let M := middle m k
    let r := Blend.slope m k - 1
    0 < r ∧ r ≤ 0.0202 ∧ (k:ℝ)-1 ≤ (M+1)*r ∧ 0.974*M*r ≤ (k:ℝ)-1 ∧
    0.93*r ≤ M*curvature m k ∧ M*curvature m k ≤ 1.15*r := by
  intro M r
  obtain ⟨l,f⟩ := fit_level hm hk hu
  obtain ⟨a,b,c⟩ := values (show k < m by omega)
  rw [a,b,c] at f
  have p := input hm hk hu
  have g := ratios p f
  have e : (F0 m k - S0 m k) / S0 m k = r := by
    rw [sub_div,div_self f.p.ne'];rfl
  rw [e] at g
  have d := curvature_rates p g (adjust_max hu)
  have s := scaled_rates p g
  have E : curvature m k =
      r * (r - (T0 m k - F0 m k - (F0 m k - S0 m k))/(F0 m k - S0 m k)) := by
    have u := (positive p f).1
    have j := f.p
    unfold curvature
    rw [←e]
    unfold Blend.slope
    field_simp
    ring
  refine ⟨g.rp,(small_rates p g).2.2,s.1,s.2,?_⟩
  rw [E]
  dsimp [M]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left d.1 g.rp.le]
  linarith only [mul_le_mul_of_nonneg_left d.2 g.rp.le]

theorem decreasing {m k : ℕ} (hm : 1920 ≤ m) (hk : 5 ≤ k) (hu : k ≤ 47) :
    0 < delta k (m-k-1) ∧
    (pnk (m-1) k : ℕ) * pnk (m+1) k < pnk m k ^ 2 := by
  obtain ⟨r,_,_,_,b,_⟩ := rates hm hk hu
  have a := (input hm hk hu).floor
  have d : 0 < curvature m k := pos_of_mul_pos_right ((mul_pos (by norm_num) r).trans_le b)
    (by linarith only [a])
  constructor
  · rw [curvature_rate (by omega) (by omega)] at d
    exact pos_of_mul_pos_right d (by linarith only [r])
  have e : S0 m k * T0 m k < F0 m k^2 := by
    have p := Spos (show 1 ≤ k by omega) (show k < m by omega)
    unfold curvature Blend.slope at d
    field_simp at d
    linarith only [d]
  unfold S0 T0 F0 at e
  exact_mod_cast e
end
end Sun.Chain

/-! ## Log-concavity and comparison of consecutive ratios -/

namespace Sun.ColumnArc
open Real Sun.ArcDigits
noncomputable section
open Sun.Blend OMA.S_mo_479342

theorem decreasing {m k : ℕ} (hm : 1920 ≤ m) (hk : 5≤k) (hn : k+1024 ≤ m) :
    0 < delta k (m-k-1) ∧
    (pnk (m-1) k : ℕ) * pnk (m+1) k < pnk m k ^ 2 := by
  by_cases u : k≤47
  · exact Sun.Chain.decreasing hm hk u
  obtain ⟨d,b⟩ := long_exists (by omega : 48≤k) hm hn
  have h := b.bend_pos
  constructor
  · rw [curvature_rate b.first b.strict] at h
    exact pos_of_mul_pos_right h (le_trans (by norm_num) b.sx)
  have e : S0 m k * T0 m k < F0 m k^2 := by
    have p := Spos b.first b.strict
    unfold curvature Blend.slope at h
    field_simp at h
    linarith only [h]
  unfold S0 T0 F0 at e
  exact_mod_cast e
end
end Sun.ColumnArc

namespace Sun.Hess
open Sun.Blend Finset OMA.S_mo_479342
noncomputable section
namespace Grid
variable {k t u : ℕ}

lemma after_top (p : 48 ≤ k) (h : top k ≤ t) (r : t ≤ u) :
    rate k u ≤ rate k t := by
  induction u,r using Nat.le_induction with
  | base => exact le_rfl
  | succ u hu ih =>
    unfold top at h
    have z := (ColumnArc.decreasing (by omega : 1920 ≤ u+k+1) (by omega : 5≤k)
      (by omega)).1
    rw [show u+k+1-k-1=u by omega,delta] at z
    exact (sub_pos.mp z).le.trans ih

theorem bracket (p : 48 ≤ k) (h : top k ≤ u) (q : 1≤t) (r : t ≤ u) :
    rate k u ≤ rate k t := by
  rcases le_total (top k) t with e|e
  · exact after_top p e r
  exact (after_top p le_rfl h).trans ((chart_full p).first t q e)

lemma above (p : 48 ≤ k) (h : bot k ≤ t) : rate k t ≤ rate k (bot k) := by
  rcases le_total (top k) t with e|e
  · exact bracket p e (by unfold bot; omega) h
  exact (chart_full p).high t h e

lemma middle (p : 48 ≤ k) (a : 2048 ≤ t+2*k) (l : k-2 ≤ t) : bot k ≤ t := by
  unfold bot; omega

theorem paired (p : 48 ≤ k) (r : 1 ≤ t) (z : u=t+(k-2)) (q : bot k ≤ u) :
    rate k u ≤ rate k t := by
  by_cases h : top k ≤ u
  · exact bracket p h r (by omega)
  have v : t ≤ bot k := by unfold top at h; unfold bot; omega
  exact (above p q).trans ((chart_full p).low t r v)
end Grid
end
end Sun.Hess

namespace Sun.Hess
open Sun.Blend Finset OMA.S_mo_479342
noncomputable section
variable {m k n a b r : ℕ} {x g c : ℝ}

lemma lag_pair (p : 2≤k) (u : m=n+2*k)
    (z : lag k (n+2) * P k (m-k-2) ≤ (1-c) * P k n ^ 2) :
    lag k (n+2)/P k n ≤ price m k * ((1-c) * rate k (m-k-2)) := by
  have d : 1≤k := by omega
  have e := P_pos d n
  have b := P_pos d (m-k-2)
  have a := P_pos d (m-k-1)
  rw [price_eq (by omega),show m-2*k=n by omega]
  change _ ≤ _ * ((1-c) * (P k (m-k-2+1) / P k (m-k-2)))
  rw [show m-k-2+1=m-k-1 by omega]
  field_simp
  linarith only [z]

lemma discount (p : 1≤k) (w : r≤n) (h : 0 ≤ g)
    (z : ∀ j, n-r ≤ j → j < n+r → g * rate k j ≤ delta k j) :
    (1+(r:ℝ)^2*g) * P k (n+r) * P k (n-r) ≤ P k n ^ 2 := by
  have f : ∀ j, j<r → (1+r*g)*rate k (n+j) ≤ rate k (n-r+j) := by
    intro j hj
    have t := accumulate (a:=n-r+j) (r:=r) p h
      (fun i h1 h2 => z i (by omega) (by omega))
    rwa [show n-r+j+r=n+j by omega] at t
  have l := walk_pair p (by positivity : (0:ℝ)≤1+r*g) f
  rw [Nat.sub_add_cancel w,←sq] at l
  have a : 1+(r:ℝ)^2*g ≤ (1+r*g)^r := by
    have t := one_add_mul_le_pow (show -2 ≤ (r:ℝ)*g by
      linarith only [show 0≤(r:ℝ)*g by positivity]) r
    linarith only [t]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a (P_pos p _).le)
    (P_pos p _).le).trans l

lemma offer (p : 2≤k) (u : m=n+2*k) (w : k-2≤n)
    (h : 0 ≤ g) (hc : c*(1+((k:ℝ)-2)^2*g) ≤ ((k:ℝ)-2)^2*g)
    (z : ∀ j, n-(k-2) ≤ j → j < m-k-2 → g * rate k j ≤ delta k j) :
    lag k (n+2)/P k n ≤ price m k * ((1-c) * rate k (m-k-2)) := by
  apply lag_pair p u
  have d : 1≤k := by omega
  have a := discount d w h (fun i h1 h2 => z i h1 (by omega))
  rw [Nat.cast_sub p,Nat.cast_ofNat,show n+(k-2)=m-k-2 by omega] at a
  rw [lag_eq (by omega),show n+2-k=n-(k-2) by omega]
  apply le_of_mul_le_mul_left _ (show 0<1+((k:ℝ)-2)^2*g by positivity)
  linarith only [a,mul_le_mul_of_nonneg_right hc (sq_nonneg (P k n))]
end
end Sun.Hess

namespace Sun.Hess
open Sun.Blend Finset OMA.S_mo_479342
noncomputable section
variable {m k n : ℕ}

lemma p_two (p : 2≤k) : P k 2 = 2 := by
  rw [P,capFull p,parts,cap,twoParts]
  norm_num

lemma entrance (p : 48≤k) (q : Grid.bot k ≤ n) :
    P k (n+2) ≤ 2 * P k n := by
  have a := Grid.chart_full p
  have e := (Grid.above p q).trans a.bound
  have f := (Grid.above p (show Grid.bot k ≤ n+1 by omega)).trans a.bound
  have h : 1≤k := by omega
  have v : rate k (n+1) * rate k n ≤ 2 := by
    exact (mul_le_mul f e (rateP h _).le (by norm_num)).trans (by norm_num)
  rw [←stepP h (n+1),←stepP h n,← mul_assoc]
  exact mul_le_mul_of_nonneg_right v (P_pos h n).le

lemma matching (p : 48 ≤ k) (w : 2048 ≤ n+2*k) (t : k-2 ≤ n) :
    P k (n-(k-2)) * P k (n+(k-2)) ≤ P k n ^ 2 := by
  have h : 1≤k := by omega
  have f := Grid.middle p w t
  rcases t.eq_or_lt with r|r
  · have e := walk_pair (a:=2) (b:=n+2) (r:=k-4) h (by norm_num : (0:ℝ)≤1)
      (fun j _ => by rw [one_mul]; exact Grid.paired p (by omega) (by omega) (by omega))
    rw [one_pow,one_mul,show n+2+(k-4)=n+(k-2) by omega,
      show 2+(k-4)=n by omega,p_two (by omega)] at e
    rw [show n-(k-2)=0 by omega,show P k 0=1 by simp [P]]
    linarith only [e,mul_le_mul_of_nonneg_left (entrance p f) (P_pos h n).le]
  have e := walk_pair (a:=n-(k-2)) (b:=n) (r:=k-2) h (by norm_num : (0:ℝ)≤1)
    (fun j _ => by rw [one_mul]; exact Grid.paired p (by omega) (by omega) (by omega))
  rwa [one_pow,one_mul,Nat.sub_add_cancel t,←sq,mul_comm] at e

lemma lag_bound (p : 48 ≤ k) (u : m=n+2*k) (w : 2048 ≤ m) :
    lag k (n+2)/P k n ≤ price m k * rate k (m-k-2) := by
  have h : 1≤k := by omega
  rcases lt_or_ge n (k-2) with z|z
  · rw [lag_zero (by omega),zero_div]
    exact mul_nonneg (plain h (by omega : 2*k ≤ m)).le (rateP h _).le
  have e : lag k (n+2)*P k (m-k-2) ≤ (1-0)*P k n^2 := by
    rw [sub_zero,one_mul,lag_eq (by omega),show n+2-k=n-(k-2) by omega,
      show m-k-2=n+(k-2) by omega]
    exact matching p (by omega) z
  simpa only [sub_zero,one_mul] using lag_pair (by omega) u e
end
end Sun.Hess

/-! ## The midpoint and a direct link to all longer lengths needed -/

namespace Sun.Hess
open Sun.Blend Finset OMA.S_mo_479342
noncomputable section
open Sun.ColumnArc Real
variable {m k : ℕ} {d : ℝ}

lemma jump_size (b : Long d k m) : Blend.slope m k-1 ≤ 2*d := by
  have p := b.d0
  have a : shift (exp (-d)) m k ≤ 0.04*d := by
    linarith only [mul_le_mul_of_nonneg_left b.wide b.shift_pos.le,b.bound.su,p]
  have t := mul_le_mul_of_nonneg_right (add_one_le_exp (-d)) (exp_pos d).le
  rw [←exp_add,neg_add_cancel,exp_zero] at t
  have v : exp d ≤ 1.05 := by
    linarith only [b.identity,b.speed,mul_pos
      (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) b.sx) b.shift_pos]
  linarith only [t,b.identity,mul_le_mul_of_nonneg_left v p.le,p,
    mul_le_mul b.speed a b.shift_pos.le (by norm_num)]

lemma middle_pay (a : 1024 ≤ k) (b : Long d k (2*k)) :
    (Blend.slope (2*k) k-1)^2 ≤ curvature (2*k) k * P k (k-1) := by
  have r : (1024:ℝ) ≤ k := by exact_mod_cast a
  have v : 10*(k:ℝ) ≤ P k (k-1) := by
    have lo : cap 3 (k-1) ≤ cap k (k-1) := by
      have h (j : ℕ) (p : 3 ≤ j) : cap 3 (k-1) ≤ cap j (k-1) := by
        induction j,p using Nat.le_induction with
        | base => exact le_rfl
        | succ j _ ih => rw [capStep j];omega
      exact h k (by omega)
    apply le_trans _ (Nat.cast_le.mpr lo : (cap 3 (k-1):ℝ) ≤ P k (k-1))
    rw [cap,three,show (↑(k-1+3):ℝ)=(k:ℝ)+2 by
      rw [show k-1+3=k+2 by omega];push_cast;rfl]
    linarith only [(low_off3 ((k-1+3)%6)).1,r,mul_le_mul_of_nonneg_right r (Nat.cast_nonneg k (α:=ℝ))]
  apply le_trans (pow_le_pow_left₀ (sub_nonneg.mpr b.sx) (jump_size b) 2)
  apply le_trans _ (mul_le_mul b.bend_floor v (by positivity) b.bend_pos.le)
  linarith only [b.ratio_width,mul_le_mul_of_nonneg_left b.card (sq_nonneg (width d k)),
    sq_nonneg d]
end
end Sun.Hess

namespace Sun.Hess
open Sun.Blend Finset OMA.S_mo_479342
noncomputable section
open Sun.ColumnArc

theorem midpoint {k : ℕ} (h : 1024 ≤ k) : Minor (2*k) k := by
  obtain ⟨d,b⟩ := long_exists (by omega : 48≤k) (by omega : 1920 ≤ 2*k) (by omega)
  have p := b.first
  have a : P k 0=1 := by simp [P]
  have f : P k 1=1 := by rw [P,capFull p,parts,cap,onePart];simp
  have x : rate k 0=1 := by
    change P k 1/P k 0=1
    rw [f,a,div_one]
  have q : Q k 2=1 := by
    rw [Q,p_two (by omega),show 2-1=1 by rfl,f];norm_num
  have l := P_pos p (k-1)
  have e : price (2*k) k * P k (k-1) = 1 := by
    rw [price_eq (by omega),Nat.sub_self,a,show 2*k-k-1=k-1 by omega,div_mul_cancel₀ _ l.ne']
  have t := mul_le_mul_of_nonneg_left (middle_pay h b) (plain p (by omega : 2*k≤2*k)).le
  rw [test (by omega) (n:=0) (by omega) b.bend_pos,drift_rate p le_rfl,Nat.sub_self,x,
    Nat.zero_add,q,lag_zero (by omega : 2 < k),a,sub_zero,div_one]
  linarith only [t,congrArg (curvature (2*k) k * ·) e,
    mul_pos b.bend_pos (plain p (by omega : 2*k≤2*k))]
end
end Sun.Hess

namespace Sun.Hess
open Sun.Blend Finset OMA.S_mo_479342
noncomputable section
variable {m k j : ℕ}

lemma clear (s : m < 2*j) : C0 m j = 0 := by
  simp only [C0,coreCount,pnkZero (m-j) j (by omega),Int.ofNat_zero,Int.cast_zero]

lemma level (u : k ≤ j) (h : j+1 < 2*k) :
    z (2*k) (j+1) = Blend.slope (2*k) (j+1) ∧
    inc (2*k) (j+1) = Blend.slope (2*k) (j+1)-Blend.slope (2*k) j := by
  have f : F0 (2*k) (j+1) = S0 (2*k) j := by
    have v := C_eq (k:=j) (by omega : 1 ≤ 2*k)
    rw [clear (by omega)] at v
    linarith only [v]
  have g : T0 (2*k) (j+1) = F0 (2*k) j := by
    have v := C_eq (k:=j) (by omega : 1 ≤ 2*k+1)
    rw [clear (by omega)] at v
    simpa only [T0,F0,S0,Nat.add_sub_cancel] using (sub_eq_zero.mp v.symm)
  have a := Spos (by omega : 1≤j+1) h
  have b := Spos (by omega : 1≤j) (by omega : j < 2*k)
  rw [inc,curvature,z,Blend.slope,Blend.slope,g,f,Nat.add_sub_cancel]
  exact ⟨rfl,by field_simp⟩

lemma upper_level (u : k < j) (h : j < 2*k) :
    z (2*k) j = Blend.slope (2*k) j ∧
    H (2*k) j-H (2*k) k = Blend.slope (2*k) j-Blend.slope (2*k) k := by
  induction j,u using Nat.le_induction with
  | base =>
    obtain ⟨a,b⟩ := level le_rfl h
    refine ⟨a,?_⟩
    rw [H_succ,b,add_sub_cancel_left]
  | succ j h1 ih =>
    have t := (ih (by omega)).2
    obtain ⟨a,b⟩ := level (by omega : k≤j) h
    exact ⟨a,by rw [H_succ,b];linarith only [t]⟩
end
end Sun.Hess

namespace Sun.Hess
open Sun.Blend Finset OMA.S_mo_479342
noncomputable section
variable {k j : ℕ}

lemma tail_rate (p : 1024 ≤ k) (u : k ≤ j) (h : j+2 ≤ 2*k) :
    Blend.slope (2*k) k ≤ Blend.slope (2*k) j := by
  rw [slope_rate (by omega : k < 2*k),slope_rate (by omega : j < 2*k)]
  have e : rate j (2*k-j-1) = rate k (2*k-j-1) := by
    rw [rate,rate,capFull (show 2*k-j-1+1≤j by omega),capFull (show 2*k-j-1≤j by omega),
      capFull (show 2*k-j-1+1≤k by omega),capFull (show 2*k-j-1≤k by omega)]
  rw [e]
  exact Grid.bracket (by omega) (by unfold Grid.top;omega) (by omega) (by omega)

theorem tail_link (p : 1024 ≤ k) (u : k ≤ j) (h : j+2 ≤ 2*k) :
    Link (2*k) k j := by
  rcases u.eq_or_lt with e|e
  · exact e ▸ link_refl _ _
  obtain ⟨a,b⟩ := upper_level e (by omega)
  have r : z (2*k) k ≤ Blend.slope (2*k) k := by
    have g := C_eq (k:=k-1) (by omega : 1 ≤ 2*k)
    rw [Nat.sub_add_cancel (by omega : 1≤k)] at g
    have t : 0 ≤ C0 (2*k) k := by unfold C0;exact_mod_cast coreNonneg _ _
    rw [z,Blend.slope]
    exact div_le_div_of_nonneg_right (by linarith only [t,g]) (Spos (by omega : 1≤k) (by omega)).le
  have f := tail_rate p u h
  refine ⟨a.symm ▸ r.trans f,by linarith only [b,f],?_⟩
  rw [a,b,sq]
  exact mul_le_mul_of_nonneg_right (by linarith only [r]) (sub_nonneg.mpr f)
end
end Sun.Hess

namespace Sun.Hess
open Sun.Blend Finset OMA.S_mo_479342
noncomputable section
variable {m k n a b r : ℕ} {x g c : ℝ}

lemma floor_rate (p : 2≤k) (u : m=n+2*k)
    (z : ∀ j, n ≤ j → j < m-k-1 → 0 ≤ delta k j) :
    ∀ j, n ≤ j → j ≤ m-k-1 → Blend.slope m k ≤ rate k j := by
  intro j l r
  have h := accumulate (a:=j) (r:=m-k-1-j) (by omega : 1≤k)
    (le_refl 0) (fun i h1 h2 => by rw [zero_mul]; exact z i (by omega) (by omega))
  rw [Nat.add_sub_of_le r,mul_zero,add_zero,one_mul] at h
  rwa [slope_rate (by omega)]

lemma q_form (p : 1≤k) (n : ℕ) :
    Q k (n+2)/P k n = rate k n * (rate k (n+1)-1) := by
  unfold Q
  rw [show n+2-1=n+1 by omega, div_eq_iff (P_pos p _).ne']
  rw [mul_comm (rate k n),mul_assoc,stepP p,sub_mul,stepP p,one_mul]

lemma q_offer (p : 2≤k) (u : m=n+2*k) (s : 1 ≤ Blend.slope m k)
    (z : ∀ j, n ≤ j → j ≤ m-k-1 → Blend.slope m k ≤ rate k j) :
    price m k * (Blend.slope m k ^ k * (Blend.slope m k - 1)) ≤ Q k (n+2)/P k n := by
  have d : 1≤k := by omega
  have x : 0 ≤ Blend.slope m k := by linarith only [s]
  have b := walk (r:=k-1) d x (fun i h1 h2 => z i h1 (by omega))
  rw [show n+(k-1)=m-k-1 by omega] at b
  have f : price m k * Blend.slope m k ^ (k-1) ≤ 1 := by
    rw [price_eq (by omega),show m-2*k=n by omega,div_mul_eq_mul_div,
      div_le_iff₀ (P_pos d _),one_mul,mul_comm]
    exact b
  have e := mul_le_mul (z n le_rfl (by omega))
    (sub_le_sub (z (n+1) (by omega) (by omega)) (le_refl 1)) (sub_nonneg.mpr s) (rateP d _).le
  rw [q_form d]
  apply le_trans _ e
  rw [show Blend.slope m k ^ k = Blend.slope m k ^ (k-1) * Blend.slope m k by
    rw [←pow_succ,Nat.sub_add_cancel d]]
  linarith only [mul_le_mul_of_nonneg_right f (mul_nonneg x (sub_nonneg.mpr s))]
end
end Sun.Hess

/-! ## Sufficient bounds for the local determinant -/

namespace Sun.Hess
open Sun.Blend Finset OMA.S_mo_479342
noncomputable section
variable {m k n a b r : ℕ} {x g c : ℝ}

theorem criterion (p : 2≤k) (u : m=n+2*k) (s : 1 ≤ Blend.slope m k)
    (h : 0 < curvature m k) (a : 0 ≤ c)
    (z : ∀ j, n ≤ j → j ≤ m-k-1 → Blend.slope m k ≤ rate k j)
    (f : lag k (n+2)/P k n ≤ price m k * ((1-c) * rate k (m-k-2)))
    (e : (rate k n - Blend.slope m k)^2 ≤ curvature m k *
      ((Blend.slope m k ^ k - 1)*(Blend.slope m k-1) - delta k (m-k-2) + c)) :
    Minor m k := by
  have b := plain (k:=k) (m:=m) (by omega) (by omega)
  have w := q_offer p u s z
  have v := s.trans (z (m-k-2) (by omega) (by omega))
  have t : price m k * ((Blend.slope m k ^ k - 1)*(Blend.slope m k-1) -
      delta k (m-k-2) + c) ≤ price m k + (Q k (n+2)-lag k (n+2))/P k n := by
    rw [sub_div,delta,show m-k-2+1=m-k-1 by omega,←slope_rate (by omega)]
    linarith only [w,f,mul_le_mul_of_nonneg_left v (mul_nonneg b.le a)]
  rw [test p u h,drift_rate (by omega) (by omega),show m-2*k=n by omega,mul_assoc,←sq]
  apply (mul_le_mul_of_nonneg_left e b.le).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left t h.le

lemma upper_path (p : 2≤k) (u : m=n+2*k)
    (z : ∀ j, n ≤ j → j < m-k-1 → delta k j ≤ x) :
    rate k n - Blend.slope m k ≤ ((k:ℝ)-1)*x := by
  have w := Finset.sum_le_sum (s:=range (k-1))
    (fun i hi => z (n+i) (by omega) (by have := mem_range.mp hi; omega))
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_sub (by omega : 1≤k),Nat.cast_one] at w
  rw [slope_rate (by omega)]
  have e := Finset.sum_range_sub' (fun j => rate k (n+j)) (k-1)
  rw [show n+(k-1)=m-k-1 by omega,Nat.add_zero] at e
  unfold delta at w
  simp only [←Nat.add_assoc] at e
  rwa [e] at w

lemma clip {m k j : ℕ} (p : 1≤k) (u : m=j+k+1) :
    Blend.slope m k = rate k j ∧ curvature m k = rate k j * delta k j := by
  simp only [curvature_rate p (by omega : k < m),slope_rate (by omega : k < m),
    show m-k-1=j by omega,and_self]
end
end Sun.Hess

namespace Sun.ColumnArc
open Real Sun.Blend
noncomputable section
variable {d : ℝ} {m k : ℕ}

def Covered (d s B c : ℝ) : Prop :=
  0 < supply s B ∧ (penalty s B+0.001-c)*s^2 ≤ d*B*(exp s-1)
variable {s B c F : ℝ}

lemma proportional (hp : 0 < supply s B) (h : 0 ≤ s) (b : s*F ≤ d*B)
    (a : (penalty s B+0.001-c)*s ≤ F*(exp s-1)) : Covered d s B c := by
  refine ⟨hp,?_⟩
  linarith only [mul_le_mul_of_nonneg_right a h,
    mul_le_mul_of_nonneg_right b (sub_nonneg.mpr (one_le_exp h))]
namespace Long
variable (b : Long d k m)
include b

lemma scale_cost (v : Covered d (k*d) (scaleSum d k 1) c) :
    stakes d k * (penalty (k*d) (scaleSum d k 1)+0.001-c) ≤ d*(exp (k*d)-1) := by
  have p := b.d0
  have e := sub_nonneg.mpr (one_le_exp (by positivity : 0 ≤ k*d))
  rcases le_total (penalty (k*d) (scaleSum d k 1)+0.001-c) 0 with u|u
  · exact (mul_nonpos_of_nonneg_of_nonpos b.stakes_pos.le u).trans (mul_nonneg p.le e)
  have r : stakes d k * scaleSum d k 1 ≤ (k*d)^2 := by
    unfold stakes
    rw [mul_assoc,b.ratio_width,mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    linarith only [b.kmin]
  apply le_of_mul_le_mul_right _ b.pos
  linarith only [v.2,mul_le_mul_of_nonneg_right r u]

lemma power_gain : d*(exp (k*d)-1) ≤ (slope m k ^ k-1)*(slope m k-1) := by
  have x := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) b.sx
  have t : exp d ≤ slope m k := by linarith only [b.identity,mul_pos x b.shift_pos]
  have p := b.d0
  have z : 0 ≤ exp (k*d)-1 := sub_nonneg.mpr (one_le_exp (by positivity))
  rw [exp_nat_mul] at z ⊢
  rw [mul_comm d]
  exact mul_le_mul (sub_le_sub (pow_le_pow_left₀ (exp_pos _).le t k) le_rfl)
    (by linarith only [b.growth]) p.le
    (by linarith only [z,pow_le_pow_left₀ (exp_pos _).le t k])

lemma cover {n : ℕ} (a : m=n+2*k) (v : Covered d (k*d) (scaleSum d k 1) c) :
    (rate k n - slope m k)^2 ≤ curvature m k *
      ((slope m k ^ k - 1)*(slope m k-1) - delta k (m-k-2) + c*stakes d k) := by
  apply (b.change_sq a v.1).trans
  apply mul_le_mul_of_nonneg_left _ b.bend_pos.le
  linarith only [b.scale_cost v,b.power_gain,b.final_step]
end Long
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.Blend
noncomputable section
variable {d : ℝ} {m k : ℕ}

lemma Long.wide_mass (b : Long d k m) (h : 3.2 ≤ k*d) :
    2.2 ≤ d * scaleSum d k 1 := by
  have p := b.d0
  let r := ⌊3.2/d⌋₊
  have hi : (r:ℝ)*d ≤ 3.2 := (le_div_iff₀ p).mp (Nat.floor_le (by positivity))
  have lo : 3.2 < ((r:ℝ)+1)*d := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one _)
  have c : r≤k := Nat.cast_le.mp (le_of_mul_le_mul_right (hi.trans h) p)
  have l : (78:ℝ) ≤ r := by
    linarith only [lo,mul_le_mul_of_nonneg_left b.top (show 0≤ (r:ℝ)+1 by positivity)]
  have f : 48≤r := by exact_mod_cast (show (48:ℝ)≤r by linarith only [l])
  apply le_trans _ (mul_le_mul_of_nonneg_left (scale_grow p c _) p.le)
  apply le_trans _ (mul_le_mul_of_nonneg_left (pile_factor p f) p.le)
  linarith only [lo,b.top,mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hi 2) (show 0 ≤ (r:ℝ)*d by positivity)]

lemma exp_wide {s T : ℝ} (t : 0 ≤ T) (h : T ≤ s)
    {R : ℝ} (p : R ≤ 2.2*(1/2+T/6+T^2/24+T^3/120+T^4/720+T^5/5040)) :
    R*s^2 ≤ 2.2*(exp s - 1) := by
  have a := t.trans h
  have g := sum_le_exp_of_nonneg a 8
  norm_num [Finset.sum_range_succ,Nat.factorial] at g
  have f : R ≤ 2.2*(1/2+s/6+s^2/24+s^3/120+s^4/720+s^5/5040) := by
    apply p.trans
    gcongr
  linarith only [g,mul_le_mul_of_nonneg_right f (sq_nonneg s),a]
end
end Sun.ColumnArc

/-! ## The long columns, split according to the product of length and tilt -/

namespace Sun.ColumnArc
open Real Sun.Blend
noncomputable section
variable {d : ℝ} {m k : ℕ}
variable {s B c : ℝ}

lemma ratio_cost (h : 0 ≤ s) (b : 0 ≤ B) (l : 0 < supply s B)
    (t : demand s B ≤ c*supply s B) :
    penalty s B ≤ 1.55*c^2 := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1.55)
  exact pow_le_pow_left₀ (div_nonneg (by unfold demand; positivity) l.le)
    ((div_le_iff₀ l).mpr t) 2

lemma mild_cost (h : 0 ≤ s) (u : s ≤ 1.30) (b : 44 ≤ B) :
    0 < supply s B ∧ (penalty s B+0.001-0.605)*s ≤ 0.95*(exp s-1) := by
  have v : 40 ≤ supply s B := by
    unfold supply
    linarith only [b,u,pow_le_pow_left₀ h u 2]
  have p : 0 < supply s B := by linarith only [v]
  have g : demand s B ≤ (1+0.09*s)*supply s B := by
    have a := mul_le_mul_of_nonneg_left v h
    unfold supply at a ⊢
    unfold demand
    linarith only [a,h,mul_le_mul_of_nonneg_left u h]
  have r := ratio_cost h (by linarith only [b]) p g
  have w : penalty s B+0.001-0.605 ≤ 0.95*(1+s/2) := by
    linarith only [r,mul_le_mul_of_nonneg_left u h,h]
  have t := sum_le_exp_of_nonneg h 3
  norm_num [Finset.sum_range_succ,Nat.factorial] at t
  exact ⟨p,by linarith only [mul_le_mul_of_nonneg_right w h,t]⟩

lemma Long.mild_cover (b : Long d k m) (u : k*d≤1.30) :
    Covered d (k*d) (scaleSum d k 1) 0.605 := by
  have p := b.d0
  obtain ⟨f,g⟩ := mild_cost (by positivity) u b.wide
  apply proportional f (by positivity) _ g
  have r := slope_window b.toBox u
  linarith only [mul_le_mul_of_nonneg_left r p.le,
    show 0≤(k:ℝ)*d by positivity]
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.Blend
noncomputable section
variable {d : ℝ} {m k : ℕ}
variable {s B : ℝ}

lemma wide_cost (h : 3.2 ≤ s) (b : 70 ≤ B) (e : s^2 ≤ 0.6*B) :
    0 < supply s B ∧ (penalty s B + 0.001 - 0)*s^2 ≤ 2.2*(exp s - 1) := by
  have p : 0 ≤ s := by linarith only [h]
  have q : 0 ≤ B := by linarith only [b]
  rcases le_total s 4.8 with u|u
  · have w := pow_le_pow_left₀ p u 2
    have t : 0 < supply s B := by unfold supply;linarith only [w,b,u]
    have r := ratio_cost p q t (c:=1.6) (by unfold demand supply;linarith only [w,b,u])
    refine ⟨t,le_trans (mul_le_mul_of_nonneg_right
      (show penalty s B+0.001-0 ≤ 4 by linarith only [r]) (sq_nonneg s)) ?_⟩
    exact exp_wide (by norm_num) h (by norm_num)
  have x : s ≤ 0.093*B := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [e,mul_le_mul_of_nonneg_right b q,q]
  have t : 0 < supply s B := by unfold supply;linarith only [x,b,e]
  have r := ratio_cost p q t (c:=2.3) (by unfold demand supply;linarith only [x,b,e])
  refine ⟨t,le_trans (mul_le_mul_of_nonneg_right
    (show penalty s B+0.001-0 ≤ 8.3 by linarith only [r]) (sq_nonneg s)) ?_⟩
  exact exp_wide (by norm_num) u (by norm_num)

lemma Long.wide_cover (b : Long d k m) (h : 3.2 ≤ k*d)
    (w : (k*d)^2 ≤ 0.6*scaleSum d k 1) :
    Covered d (k*d) (scaleSum d k 1) 0 := by
  obtain ⟨p,t⟩ := wide_cost h (tall_var b.toBox h) w
  exact ⟨p,t.trans (mul_le_mul_of_nonneg_right (b.wide_mass h)
    (sub_nonneg.mpr (one_le_exp (by linarith only [h]))))⟩
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.Blend
noncomputable section
variable {d : ℝ} {m k : ℕ}

lemma cube_tail {s : ℝ} (h : 6.48 ≤ s) :
    1.246*s^3*exp (-0.98*s) ≤ 0.48*1.32 := by
  have p : 0 ≤ s := by linarith only [h]
  have e : exp (-(0.98*6.48)) ≤ 0.0018 := exp_cut (by norm_num) (by norm_num) (by norm_num)
  have t : s*100/648 ≤ exp (0.98*(s-6.48)/3) := by
    linarith only [h,add_one_le_exp (0.98*(s-6.48)/3)]
  have f := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) t 3)
    (exp_pos (-0.98*s)).le
  rw [←exp_nat_mul,Nat.cast_ofNat,←exp_add,
    show 3*(0.98*(s-6.48)/3)+-0.98*s = -(0.98*6.48) by ring] at f
  linarith only [f,e]
namespace Long
variable (b : Long d k m)
include b

lemma steep_size (h : 0.6 * scaleSum d k 1 ≤ (k*d)^2) :
    6.48 ≤ k*d ∧ 1.32*k ≤ (k*d)^3 := by
  have p := b.d0
  have v : 3.2 ≤ k*d := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [b.wide,h]
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    linarith only [tall_var b.toBox v,h]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (k:ℝ)*d by positivity),
    mul_le_mul_of_nonneg_left (b.wide_mass v) (Nat.cast_nonneg (α:=ℝ) k)]

lemma steep_drift (h : 0.6 * scaleSum d k 1 ≤ (k*d)^2) :
    drift m k ≤ 0.48 * curvature m k := by
  obtain ⟨p,q⟩ := b.steep_size h
  have a : 1.246*((k:ℝ)-1)*exp (-0.98*(k*d)) ≤ 0.48 := by
    linarith only [cube_tail p,
      mul_le_mul_of_nonneg_right q (exp_pos (-0.98*(k*d))).le,exp_pos (-0.98*(k*d))]
  linarith only [le_abs_self (drift m k),b.drift_control,
    mul_le_mul_of_nonneg_left a b.bend_pos.le]
end Long
end
end Sun.ColumnArc

namespace Sun.Hess
open Sun.Blend Finset OMA.S_mo_479342
noncomputable section
open Sun.ColumnArc Real
variable {m k n : ℕ} {d : ℝ}

structure Stable (m k n : ℕ) : Prop where
  pivot : m=n+2*k
  early : ∀ j, n ≤ j → j ≤ m-k-1 → Blend.slope m k ≤ rate k j
  later : lag k (n+2)/P k n ≤ price m k * rate k (m-k-2)

lemma gain_Q (p : 7≤k) (n : ℕ) :
    Q k (n+1) ≤ Q k (n+2) := by
  have f := Centered.second_positive k n p
  simp only [Centered.z,show (↑(n+2):ℤ)-1=↑(n+1) by omega,
    show (↑(n+1):ℤ)-1=↑n by omega,if_pos (Int.natCast_nonneg _),Int.toNat_natCast] at f
  have g : (cap k (n+1) : ℤ) - cap k n ≤
          (cap k (n+2):ℤ) - cap k (n+1) := sub_nonneg.mp f
  simp only [Q,P,show n+2-1=n+1 by omega,show n+1-1=n by omega]
  exact_mod_cast g

lemma step_Q (p : 7≤k) (x : ℝ) (t : 1 < x)
    (a : x ≤ rate k n) (b : x ≤ rate k (n+1)) :
    x-1 ≤ Q k (n+2)/P k n ∧ rate k n-x ≤ Q k (n+2)/P k n := by
  have h : 1 ≤ k := by omega
  constructor
  · rw [q_form h]
    exact (sub_le_sub b (le_refl 1)).trans (le_mul_of_one_le_left
        (sub_nonneg.mpr (t.le.trans b)) (t.le.trans a))
  have c : (rate k n-1)*P k n = Q k (n+1) := by rw [sub_mul,stepP h,one_mul,Q,Nat.add_sub_cancel]
  rw [le_div_iff₀ (P_pos h _)]
  linarith only [c,gain_Q p n,mul_le_mul_of_nonneg_right t.le (P_pos h n).le]
end
end Sun.Hess

namespace Sun.ColumnArc
open Real Sun.Blend
noncomputable section
variable {d : ℝ} {m k : ℕ}

def series4 (s : ℝ) := 1+s/2+s^2/6+s^3/24
set_option maxHeartbeats 1200000 in
lemma central_poly {s : ℝ} (h : 1.30 ≤ s) (u : s≤3.2) :
    1.55 * (demand s 44)^2 ≤
      ((1-s^2/34)*series4 s - 0.001) * (supply s 44)^2 := by
  let z := s-1.30
  have l : 0 ≤ z := sub_nonneg.mpr h
  have v : z ≤ 1.90 := by unfold z;linarith only [u]
  have r (i : ℕ) : z^(i+1) ≤ 1.90*z^i := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right v (pow_nonneg l i)
  rw [show s=1.30+z by unfold z;ring]
  unfold demand series4 supply
  linarith only [l,r 1,r 2,r 3,r 4,r 5,r 6,r 7,r 8,pow_nonneg l 5,pow_nonneg l 6]
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.Blend
noncomputable section
variable {d : ℝ} {m k : ℕ}
variable {s B : ℝ}

lemma window_cost (h : 1.30 ≤ s) (u : s≤3.2) (b : 44 ≤ B) :
    0 < supply s B ∧ (penalty s B+0.001-0)*s ≤ (1-s^2/34)*(exp s-1) := by
  have t : 0 ≤ s := by linarith only [h]
  have p : 0 < supply s 44 := by
    unfold supply
    linarith only [u,pow_le_pow_left₀ t u 2]
  have l : 0 < supply s B := by
    unfold supply at p ⊢
    linarith only [p,b]
  have z : demand s B ≤ demand s 44/supply s 44 * supply s B := by
    rw [div_mul_eq_mul_div,le_div_iff₀ p]
    unfold demand supply
    linarith only [mul_le_mul_of_nonneg_right b t,mul_le_mul_of_nonneg_right b (sq_nonneg s)]
  have e : penalty s B+0.001-0 ≤ (1-s^2/34)*series4 s := by
    rw [sub_zero,←le_sub_iff_add_le]
    apply (ratio_cost t (by linarith only [b]) l z).trans
    rw [div_pow,←mul_div_assoc,div_le_iff₀ (sq_pos_of_pos p)]
    exact central_poly h u
  have j : 0 ≤ 1-s^2/34 := by linarith only [pow_le_pow_left₀ t u 2]
  refine ⟨l,(mul_le_mul_of_nonneg_right e t).trans ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ j
  have a := sum_le_exp_of_nonneg t 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at a
  unfold series4
  linarith only [a]

lemma Long.window_cover (b : Long d k m) (h : 1.30 ≤ k*d) (u : k*d≤3.2) :
    Covered d (k*d) (scaleSum d k 1) 0 := by
  have p := b.d0
  obtain ⟨f,g⟩ := window_cost h u b.wide
  apply proportional f (by positivity) _ g
  linarith only [mul_le_mul_of_nonneg_left (slope_window b.toBox (le_refl (k*d))) p.le]
end
end Sun.ColumnArc

namespace Sun.Hess
open Sun.Blend Finset OMA.S_mo_479342
noncomputable section
open Sun.ColumnArc Real
variable {m k n : ℕ} {d : ℝ}
namespace Stable
variable (z : Stable m k n) (b : Long d k m)
include z b

lemma cheap (h : 0.6 * scaleSum d k 1 ≤ (k*d)^2) : price m k ≤ 0.025 := by
  have a := z.pivot
  have l := b.k48
  have t : exp d ≤ Blend.slope m k := by
    linarith only [b.identity,mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) b.sx)
      b.shift_pos]
  have v := walk (a:=n) (r:=k-1) b.first (exp_pos d).le
    (fun i h1 h2 => t.trans (z.early i h1 (by omega)))
  rw [show n+(k-1)=m-k-1 by omega,←exp_nat_mul,Nat.cast_sub b.first,Nat.cast_one] at v
  have u : 40 ≤ exp (((k:ℝ)-1)*d) := by
    apply le_trans _ (exp_le_exp.mpr (show 6 ≤ ((k:ℝ)-1)*d by
      linarith only [(b.steep_size h).1,b.top]))
    exact le_trans (by norm_num) (exp_lo16 (by norm_num : (0:ℝ) ≤ 6))
  rw [price_eq (by omega),show m-2*k=n by omega, div_le_iff₀ (P_pos b.first _)]
  linarith only [v,mul_le_mul_of_nonneg_right u (P_pos b.first n).le]

lemma steep (h : 0.6 * scaleSum d k 1 ≤ (k*d)^2) : Minor m k := by
  have l := b.k48
  have a := z.pivot
  have e := plain b.first (by omega : 2*k ≤ m)
  have p : 1 < Blend.slope m k := by linarith only [b.growth,b.d0]
  have f := z.early n le_rfl (by omega)
  obtain ⟨q,u⟩ := step_Q (by omega : 7 ≤ k) _ p f (z.early (n+1) (by omega) (by omega))
  have v := mul_le_mul_of_nonneg_left b.speed_near e.le
  have y := mul_le_mul_of_nonneg_right (z.cheap b h) (sub_nonneg.mpr p.le)
  have j : 0.48*(rate k n - Blend.slope m k) ≤
      price m k + (Q k (n+2)-lag k (n+2))/P k n := by
    rw [sub_div]
    linarith only [u,q,v,y,z.later,p]
  rw [test (by omega) a b.bend_pos]
  apply (mul_le_mul_of_nonneg_right (b.steep_drift h) (sub_nonneg.mpr f)).trans
  rw [mul_comm (0.48:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left j b.bend_pos.le

theorem complete (v : 1.30 ≤ k*d) : Minor m k := by
  have l := b.k48
  rcases le_total (0.6 * scaleSum d k 1) ((k*d)^2) with h|h
  · exact z.steep b h
  have r : Covered d (k*d) (scaleSum d k 1) 0 := by
    rcases le_total 3.2 (k*d) with t|t
    · exact b.wide_cover t h
    exact b.window_cover v t
  apply criterion (by omega) z.pivot b.sx b.bend_pos (le_refl 0) z.early
  · simpa using z.later
  simpa only [zero_mul] using b.cover z.pivot r
end Stable
end
end Sun.Hess

namespace Sun.ColumnArc
open Real Sun.Blend
noncomputable section
variable {d : ℝ} {m k : ℕ}
open Sun.Saddle Sun.Fixed Sun.Reflect Finset

lemma mean_atom {x : ℝ} (p : 0 < x) : atomPw 0 x = x / (exp x - 1) := by
  rw [atom_zero p,exp_neg]
  have h := exp_pos x
  field_simp

lemma tilt_atom {x y : ℝ} (p : 0 < x) (l : x ≤ y) : atomPw 0 y ≤ atomPw 0 x := by
  have q := p.trans_le l
  rw [mean_atom p,mean_atom q,div_le_div_iff₀ (sub_pos.mpr (one_lt_exp_iff.mpr q))
      (sub_pos.mpr (one_lt_exp_iff.mpr p))]
  have e := mul_le_mul_of_nonneg_left (add_one_le_exp (y-x))
    (mul_nonneg p.le (exp_pos x).le)
  have f := mul_le_mul_of_nonneg_left (add_one_le_exp (-x))
    (mul_nonneg (sub_nonneg.mpr l) (exp_pos x).le)
  rw [mul_assoc x _ (exp (y-x)),←exp_add,show x+(y-x)=y by ring] at e
  rw [mul_assoc (y-x) _ (exp (-x)),←exp_add,add_neg_cancel,exp_zero] at f
  linarith only [e,f]

lemma tilt_monotone {a : ℝ} (p : 0 < a) (e : a ≤ d) (k : ℕ) :
    scaleSum d k 0 ≤ scaleSum a k 0 :=
  sum_le_sum fun j _ => tilt_atom (mul_pos p (ix_pos j))
    (mul_le_mul_of_nonneg_right e (ix_pos j).le)

lemma mean_pile (p : 0 < d) (k : ℕ) :
    (k:ℝ)-d*k*(k+1:ℝ)/4 ≤ scaleSum d k 0 := by
  have a (r : ℕ) : ∑ j ∈ range r, ix j = (r:ℝ)*(r+1:ℝ)/2 := by
    induction r with
    | zero => simp
    | succ r ih => rw [sum_range_succ,ih,ix,Nat.cast_add_one];ring
  have e := sum_le_sum (s:=range k) (fun j _ => (atom_mean (mul_pos p (ix_pos j))).1)
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← Finset.sum_div,← mul_sum,a] at e
  exact le_trans (le_of_eq (by ring)) e
end
end Sun.ColumnArc

/-! ## Saving a factor by comparing the two halves of a product -/

namespace Sun.ColumnArc
open Real Sun.Blend
noncomputable section
variable {d : ℝ} {m k : ℕ}
namespace Long
variable (b : Long d k m)
include b

lemma bias :
    d*((m:ℝ)-k)+1.5 ≤ scaleSum d k 0 ∧
    scaleSum d k 0 ≤ d*((m:ℝ)-k)+2.5 := by
  have a := b.tune_ok
  unfold Tuned at a
  have t := tune_min b.d0 b.first
  have h : tune d k ≤ 2.5 := by
    unfold tune
    linarith only [b.skew_bound.2]
  rw [scale_mean b.d0]
  constructor <;> linarith only [a,t,h]

lemma burden (e : k*d ≤ 1.30) : 0.60*k ≤ d*((m:ℝ)-k) := by
  have p := mul_le_mul_of_nonneg_right e (show 0≤ (k:ℝ)+1 by positivity)
  linarith only [p,b.kmin,mean_pile b.d0 k,b.bias.2]

lemma stretch (e : k*d ≤ 1.30) (u : 2048 ≤ m) :
    1920+2*k ≤ m ∧ 1024+3*k ≤ m := by
  by_cases l : k≤64
  · omega
  have z : (65:ℝ) ≤ k := by exact_mod_cast (show 65≤k by omega)
  have f := mul_le_mul_of_nonneg_left b.bias.2 (Nat.cast_nonneg (α:=ℝ) k)
  have t := mul_le_mul_of_nonneg_left (mean_pile b.d0 k) (Nat.cast_nonneg (α:=ℝ) k)
  have p := b.d0
  have r := mul_le_mul_of_nonneg_right e (show 0 ≤ (k:ℝ)*((k:ℝ)+1) by positivity)
  constructor
  · by_contra! h
    have a : (m:ℝ) < 1920+2*k := by exact_mod_cast h
    have v : d*k*((m:ℝ)-k) ≤ 1.30*(1920+k) := by
      rw [mul_comm d]
      exact mul_le_mul e (by linarith only [a]) (sub_nonneg.mpr (Nat.cast_le.mpr b.strict.le))
        (by norm_num)
    linarith only [v,r,f,t,z,sq_nonneg ((k:ℝ)-65)]
  by_contra! h
  have a : (m:ℝ) < 1024+3*k := by exact_mod_cast h
  have v := mul_le_mul e (show (m:ℝ)-k ≤ 1024+2*k by linarith only [a])
    (sub_nonneg.mpr (Nat.cast_le.mpr b.strict.le)) (by norm_num)
  linarith only [v,mul_le_mul_of_nonneg_left (b.burden e) (Nat.cast_nonneg k (α:=ℝ)),
    z,sq_nonneg ((k:ℝ)-65)]

lemma tilt_rate {a : ℝ} {i : ℕ} (e : k*d ≤ 1.30) (bi : Long a k i) (h : i ≤ m) :
    0.96*d ≤ a := by
  rcases le_total d a with v|v
  · linarith only [v,b.d0]
  have t := tilt_monotone bi.d0 v k
  have p := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) bi.d0.le
  apply le_of_mul_le_mul_right _
    (sub_pos.mpr (Nat.cast_lt.mpr b.strict : (k:ℝ)< m))
  linarith only [p,t,b.kmin,b.burden e,b.bias.1,bi.bias.2]
end Long
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.Blend
noncomputable section
variable {d : ℝ} {m k : ℕ}
namespace Long
variable (b : Long d k m)
include b

lemma fit_width {a : ℝ} {i : ℕ} (e : k*d ≤ 1.30) (bi : Long a k i) (h : i ≤ m) :
    0.87 * width d k^2 ≤ width a k^2 := by
  have l := slope_window b.toBox e
  have t := b.tilt_rate e bi h
  have p := b.d0
  have z : 0 < (k:ℝ) := by linarith only [b.kmin]
  apply le_of_mul_le_mul_right _ z
  linarith only [pow_le_pow_left₀ (by positivity) t 2,
    mul_le_mul_of_nonneg_left l (sq_nonneg (width d k)),b.ratio_width,bi.ratio_width,
    mul_le_mul_of_nonneg_left bi.card (sq_nonneg (width a k)),
    mul_nonneg (sq_nonneg (width d k)) z.le]

lemma tax :
    0.76 * width d k^2 * slope m k ^ 2 ≤ curvature m k := by
  have j := b.bound.lo
  have p := (le_trans (by positivity) j)
  rw [b.bend_eq,mul_comm _ (slope m k ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right b.small p,j,sq_nonneg (width d k),
    sq_nonneg (shift (exp (-d)) m k)]

lemma local_cost (e : k*d ≤ 1.30) {j : ℕ} (u : 1920 ≤ j+k+1) (t : 1024 ≤ j+1)
    (h : j+k+1 ≤ m) :
    0.65 * width d k ^ 2 * rate k j ≤ delta k j := by
  obtain ⟨a,bi⟩ := long_exists b.k48 u (by omega)
  have f := mul_le_mul_of_nonneg_right (b.fit_width e bi h) (sq_nonneg (slope (j+k+1) k))
  have l := bi.tax
  have y : slope (j+k+1) k = rate k j := by
    rw [slope_rate bi.strict,show j+k+1-k-1=j by omega]
  rw [curvature_rate bi.first bi.strict,show j+k+1-k-1=j by omega,y] at l
  rw [y] at f
  have p := bi.sx
  rw [y] at p
  apply le_of_mul_le_mul_left _ (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) p)
  linarith only [l,f,mul_nonneg (sq_nonneg (width d k)) (sq_nonneg (rate k j))]
end Long
end
end Sun.ColumnArc

namespace Sun.ColumnArc
open Real Sun.Blend
noncomputable section
variable {d : ℝ} {m k : ℕ}

theorem Long.rebate (b : Long d k m) (u : k*d ≤ 1.30) :
    0.605 * stakes d k * (1+((k:ℝ)-2)^2*(0.65*width d k ^ 2)) ≤
      ((k:ℝ)-2)^2*(0.65*width d k ^ 2) := by
  have p := b.d0
  have f : ((k:ℝ)-2)^2*(0.65*width d k ^ 2) ≤ 0.025 := by
    have v : ((k:ℝ)-2)^2 ≤ (k:ℝ)^2 := by linarith only [b.kmin]
    have e := mul_le_mul_of_nonneg_left b.wide (sq_nonneg (width d k))
    linarith only [mul_le_mul_of_nonneg_right v (sq_nonneg (width d k)),
      mul_le_mul_of_nonneg_left e (sq_nonneg (k:ℝ)),
      congrArg (fun x => (k:ℝ)^2*x) b.ratio_width,pow_le_pow_left₀ (by positivity) u 2]
  have y : 0.605*((k:ℝ)-1)^2*1.025 ≤ ((k:ℝ)-2)^2*0.65 := by
    linarith only [sq_nonneg ((k:ℝ)-48),b.kmin]
  have z := mul_le_mul_of_nonneg_left f b.stakes_pos.le
  unfold stakes at z ⊢
  linarith only [z,mul_le_mul_of_nonneg_right y (sq_nonneg (width d k))]
end
end Sun.ColumnArc

namespace Sun.Hess
open Sun.Blend Finset OMA.S_mo_479342
noncomputable section
open Sun.ColumnArc

theorem soft {d : ℝ} {k m : ℕ} (b : Long d k m) (t : 2048 ≤ m)
    (u : k*d ≤ 1.30) : Minor m k := by
  obtain ⟨a,c⟩ := b.stretch u t
  have l := b.k48
  let n := m-2*k
  have v : m = n + 2*k := by unfold n; omega
  have p : 2≤k := by omega
  have w := b.stakes_pos
  apply criterion p v b.sx b.bend_pos (by positivity : 0 ≤ 0.605*stakes d k) _ _
    (b.cover v (b.mild_cover u))
  · exact floor_rate p v (fun j j1 j2 =>
      (mul_nonneg (by positivity : 0 ≤ 0.65 * width d k ^ 2) (rateP b.first j).le).trans
        (b.local_cost u (by omega) (by omega) (by omega)))
  exact offer p v (by omega) (by positivity) (b.rebate u) (fun j j1 j2 =>
    b.local_cost u (by omega) (by omega) (by omega))
end
end Sun.Hess

/-! ## The local determinant for short columns -/

namespace Sun.Hess
open Sun.Blend Finset OMA.S_mo_479342
noncomputable section
open Sun.Chain

def unitCost (m k : ℕ) := ((k:ℝ)-1)/middle m k ^ 2
variable {m k n j : ℕ}

structure Short (m k : ℕ) : Prop where
  big : 2048 ≤ m
  low : 5 ≤ k
  high : k ≤ 47
namespace Short
variable (b : Short m k)
include b

lemma info : 1920 ≤ middle m k ∧ 51*(k:ℝ) ≤ middle m k ∧
    5≤(k:ℝ) ∧ (k:ℝ)≤47 := by
  have e := input (by have := b.big; omega : 1920 ≤ m) b.low b.high
  exact ⟨e.floor,e.high,e.range,by exact_mod_cast b.high⟩

lemma costs :
    0 < unitCost m k ∧ middle m k ^ 2 * unitCost m k = (k:ℝ)-1 ∧
    ((k:ℝ)-2)^2 * unitCost m k ≤ 0.018 := by
  obtain ⟨l,h,p,q⟩ := b.info
  have d : 0 < middle m k := by linarith only [l]
  have t : 0 < (k:ℝ)-1 := by linarith only [p]
  unfold unitCost
  refine ⟨by positivity,mul_div_cancel₀ _ (by positivity),?_⟩
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  have a : ((k:ℝ)-2)^2 ≤ (k:ℝ)^2 := by linarith only [p]
  have c := mul_le_mul a (show (k:ℝ)-1≤46 by linarith only [q]) t.le (sq_nonneg _)
  linarith only [c,pow_le_pow_left₀ (by positivity) h 2,sq_nonneg (k:ℝ)]

lemma bend {i : ℕ} (l : 1920 ≤ i) (h : i ≤ m) :
    1 ≤ Blend.slope i k ∧ Blend.slope i k ≤ 1.0202 ∧
    0.929 * unitCost m k ≤ curvature i k := by
  obtain ⟨r,w,a,_,t,_⟩ := rates l b.low b.high
  have u := (input l b.low b.high).floor
  have v : middle i k ≤ middle m k := by
    unfold middle; gcongr
  have y : 0 < middle i k := by linarith only [u]
  have j := b.costs
  refine ⟨by linarith only [r],by linarith only [w],?_⟩
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos y)
  linarith only [j.2.1,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ y.le v 2) j.1.le,
    a,r,mul_le_mul_of_nonneg_left t y.le,mul_le_mul_of_nonneg_right u r.le]
end Short
end
end Sun.Hess

namespace Sun.Hess
open Sun.Blend Finset OMA.S_mo_479342
noncomputable section
open Sun.Chain
namespace Short
variable {m k n : ℕ} (b : Short m k)
include b

lemma cost_lower {j : ℕ} (l : 1920 ≤ j+k+1) (h : j+k+1 ≤ m) :
    0.89 * unitCost m k * rate k j ≤ delta k j := by
  have a := b.bend l h
  have hk := b.low
  obtain ⟨r,t⟩ := clip (by omega : 1 ≤ k) (m:=j+k+1) (j:=j) rfl
  rw [r,t] at a
  have d := rateP (by omega : 1 ≤ k) j
  apply le_of_mul_le_mul_left _ d
  linarith only [a.2.2,b.costs.1,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ d.le a.2.1 2) b.costs.1.le]

lemma cost_upper {j : ℕ} (l : m-2*k ≤ j) :
    delta k j ≤ 1.23 * unitCost m k := by
  have hk := b.low
  have w := b.high
  have a := b.big
  have hm : 1920 ≤ j+k+1 := by omega
  obtain ⟨r,_,_,c,_,z⟩ := rates hm hk w
  have u := (input hm hk w).floor
  have v : 0.98*middle m k ≤ middle (j+k+1) k := by
    have e : m ≤ j+2*k := by omega
    have g : (m:ℝ) ≤ (j:ℝ)+2*k := by exact_mod_cast e
    have f := b.info.2.1
    unfold middle at *
    push_cast
    linarith only [f,g,Nat.cast_nonneg (α:=ℝ) k]
  have t : 0 < middle (j+k+1) k := by linarith only [u]
  have y : 0 ≤ 0.98*middle m k := by linarith only [b.info.1]
  have d := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ y v 2) b.costs.1.le
  have p : curvature (j+k+1) k ≤ 1.23*unitCost m k := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos t)
    linarith only [d,b.costs.2.1,mul_le_mul_of_nonneg_left z t.le,c,
      show 5 ≤ (k:ℝ) by exact_mod_cast hk]
  obtain ⟨f,q⟩ := clip (by omega : 1≤k) (m:=j+k+1) (j:=j) rfl
  rw [q] at p
  rw [f] at r
  apply le_of_mul_le_mul_left _ (rateP (by omega : 1 ≤ k) j)
  exact p.trans (le_mul_of_one_le_left (by have := b.costs.1; positivity)
    (by linarith only [r]))

lemma gain :
    0.998 * k * ((k:ℝ)-1) * unitCost m k ≤
      (Blend.slope m k ^ k - 1)*(Blend.slope m k-1) := by
  have h := b.big
  obtain ⟨z,_,a,_⟩ := rates (by omega : 1920 ≤ m) b.low b.high
  have e := b.info.1
  have d := b.info.2.2.1
  have w : 0.999*((k:ℝ)-1) ≤ middle m k * (Blend.slope m k-1) := by
    linarith only [a,z,mul_le_mul_of_nonneg_right e z.le]
  have f : 0.998*((k:ℝ)-1)*unitCost m k ≤ (Blend.slope m k-1)^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos (show 0 < middle m k by linarith only [e]))
    linarith only [pow_le_pow_left₀ (by linarith only [d]) w 2,
      congrArg (fun t => ((k:ℝ)-1)*t) b.costs.2.1,sq_nonneg ((k:ℝ)-1)]
  have g := one_add_mul_le_pow (show -2 ≤ Blend.slope m k - 1 by linarith only [z]) k
  rw [add_sub_cancel] at g
  linarith only [mul_le_mul_of_nonneg_left f (Nat.cast_nonneg k (α:=ℝ)),
    mul_le_mul_of_nonneg_right g z.le]
end Short
end
end Sun.Hess

namespace Sun.Hess
open Sun.Blend Finset OMA.S_mo_479342
noncomputable section
variable {m k n : ℕ}

theorem short (b : Short m k) : Minor m k := by
  have t := b.big
  have w := b.high
  have l := b.low
  let n := m-2*k
  let U := unitCost m k
  have p : 2≤k := by omega
  have a : m=n+2*k := by dsimp only [n];omega
  have d : 0<U := b.costs.1
  have r : 5 ≤ (k:ℝ) := by exact_mod_cast l
  have s := b.bend (by omega : 1920 ≤ m) le_rfl
  have h : 0 < curvature m k := (mul_pos (by norm_num) d).trans_le s.2.2
  have y := floor_rate p a (fun j j1 j2 =>
    (mul_nonneg (by positivity : 0 ≤ 0.89*U) (rateP (by omega : 1≤k) j).le).trans
      (b.cost_lower (by omega) (by omega)))
  let C := ((k:ℝ)-2)^2*U
  have hc : 0≤C := by unfold C;positivity
  have dd : 0.86*C*(1+((k:ℝ)-2)^2*(0.89*U)) ≤ ((k:ℝ)-2)^2*(0.89*U) := by
    have e : C≤0.018 := b.costs.2.2
    have q := mul_le_mul_of_nonneg_left e hc
    unfold C at *
    linarith only [q,hc]
  apply criterion p a s.1 h (by positivity : 0≤0.86*C) y
    (offer p a (by omega) (by positivity) dd (fun j j1 j2 =>
      b.cost_lower (by omega) (by omega)))
  have z := b.cost_upper (by omega : m-2*k ≤ m-k-2)
  have o : 1.64 * ((k:ℝ)-1)^2 ≤
      0.998*k*((k:ℝ)-1) - 1.23 + 0.86*((k:ℝ)-2)^2 := by
    linarith only [sq_nonneg ((k:ℝ)-5),r]
  have e : 1.64 * ((k:ℝ)-1)^2 * U ≤ (Blend.slope m k ^ k - 1)*(Blend.slope m k-1) -
      delta k (m-k-2) + 0.86*C := by
    unfold C U
    linarith only [b.gain,z,mul_le_mul_of_nonneg_right o b.costs.1.le]
  have aa := upper_path (x:=1.23*U) p a (fun j j1 _ => b.cost_upper j1)
  have v := pow_le_pow_left₀ (sub_nonneg.mpr (y n le_rfl (by omega))) aa 2
  apply le_trans _ (mul_le_mul s.2.2 e (by positivity) h.le)
  change _ ≤ 0.929 * U * _
  linarith only [v,sq_nonneg (((k:ℝ)-1)*U)]
end
end Sun.Hess

/-! ## All interior minors -/

namespace Sun.Hess
open Sun.Blend Finset OMA.S_mo_479342
noncomputable section
open Sun.ColumnArc

theorem stable {m k : ℕ} (p : 48 ≤ k) (w : 2048 ≤ m) (h : 2*k < m) :
    Stable m k (m-2*k) := by
  have e : m=m-2*k+2*k := by omega
  refine ⟨e,?_,lag_bound p e w⟩
  intro t u v
  rw [slope_rate (by omega : k < m)]
  exact Grid.bracket p (by unfold Grid.top; omega) (by omega) v

theorem all_minor (m k : ℕ) (w : 2048 ≤ m) (p : 5 ≤ k) (r : 2*k < m) :
    Minor m k := by
  rcases le_or_gt k 47 with l|l
  · exact short ⟨w,p,l⟩
  obtain ⟨d,b⟩ := long_exists (by omega : 48≤k) (by omega : 1920 ≤ m) (by omega)
  rcases le_total (k*d) 1.30 with u|u
  · exact soft b w u
  exact (stable b.k48 w r).complete b u
end
end Sun.Hess

/-! ## Summing the corrected products and covering every degree -/

namespace Sun.Hess
open Sun.Blend Finset OMA.S_mo_479342
noncomputable section
variable {k i a b : ℕ}

lemma joined (p : 1024 ≤ k) (v : 1≤a) (q : a ≤ b) (r : a+b < 2*k) (t : 7 ≤ a+b) :
    Link (2*k) a b := by
  have l : a ≤ k := by omega
  have w : 2048 ≤ 2*k := by omega
  have z := base (2*k) w (even_two_mul k)
  have f (j : ℕ) (h : 5≤j) (u : j ≤ k) : Minor (2*k) j := by
    rcases u.eq_or_lt with e|e
    · subst j; exact midpoint p
    exact all_minor _ _ w h (by omega)
  rcases le_total b k with e|e
  · exact chain z v q (by omega) (by omega) (fun j l1 l2 => f j l1 (by omega))
  exact (chain z v l (by omega) (by omega) f).trans (tail_link p e (by omega))

theorem interior (p : 1024 ≤ k) (r : i+2 < 2*k) (t : 7 ≤ i+2) :
    0 ≤ (pPoly (2*k) ^ 2 - pPoly (2*k-1)*pPoly (2*k+1)).coeff i := by
  have u (a b : ℕ) (ha : 1≤a) (q : a≤b) (e : a+b=i+2) : 0 ≤ gain (2*k) a b :=
    gain_nonneg ha (by omega) (by omega) (by omega)
      (joined p ha q (by omega) (by omega))
  have l : 0 ≤ ∑ j ∈ range (i+1), gain (2*k) (j+1) (i-j+1) := by
    apply sum_nonneg
    intro j hj
    have := mem_range.mp hj
    rcases le_total (j+1) (i-j+1) with a|a
    · exact u _ _ (by omega) a (by omega)
    rw [gain_symm]
    exact u _ _ (by omega) a (by omega)
  rw [balance (by omega : 2 ≤ 2*k) i] at l
  exact_mod_cast (nonneg_of_mul_nonneg_right l (by norm_num : (0:ℝ)<2))

theorem partition_polynomials : type_of% @OMA.S_mo_479342.main := by
  intro n hn i
  by_cases h : n ≤ 1024
  · exact RowPacket.first1024 n hn h i
  by_cases t : 7 ≤ i+2
  · by_cases u : i+2 < 2*n
    · exact interior (by omega) u t
    rcases lt_or_eq_of_le (le_of_not_gt u) with a|a
    · exact upperHalf n i hn a
    exact centralCoeff n i (by omega) a.symm
  have v : i≤4 := by omega
  interval_cases i
  · exact le_of_eq (constantTerm _ (by omega)).symm
  · exact Mixed.degree _ _ Mixed.check1 n hn
  · exact Mixed.degree _ _ Mixed.check2 n hn
  · exact Mixed.degree _ _ Mixed.check3 n hn
  · exact Mixed.degree _ _ Mixed.check4 n hn
end
end Sun.Hess

theorem oma_root_main_mo_479342 : type_of% @OMA.S_mo_479342.main := by
  exact Sun.Hess.partition_polynomials

-- Step tail: the root proves `∀ n, 1 ≤ n → ∀ i, 0 ≤ (pPoly (2 * n) ^ 2 - pPoly (2 * n - 1) * pPoly (2 * n + 1)).coeff i`;
-- H1 is its restriction to 3 ≤ n and a range of degrees i.
theorem OMA.solution : OMA.R_mo_479342_R1.H1 := by
  intro n i hn _ _
  exact oma_root_main_mo_479342 n (by omega) i
