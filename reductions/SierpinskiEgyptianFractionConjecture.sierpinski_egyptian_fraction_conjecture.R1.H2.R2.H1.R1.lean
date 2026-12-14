import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R2
import Mathlib

/-! A complementary divisor search in the exceptional composite case.
The sixteen checked polynomial triples implement the modulo-17 part of Stewart's progression
cover directly from the allowed ancestor. Four further arithmetic progressions coming from
the prime pair 193 and 199 form the first new obligation. In the residual progression, the
smallest unit denominator x leaves (5x-p)/(px). Two complementary divisors of (px)^2
with the specified divisibility recover the other two denominators.
-/

/- The sixteen explicit triples are positive and satisfy the integer equation as polynomial identities. -/
namespace SierpinskiResidue17

private theorem class1 (t : ℕ) :
    ∃ x y z : ℕ, 0<x ∧ 0<y ∧ 0<z ∧ 5*x*y*z=(278460*t+16381)*(y*z+x*z+x*y) := by
  let x := 3283 + t*(55692)
  let y := 1582406 + t*(53731314 + t*(456117480))
  let z := 3703056098 + t*(188687061342 + t*(3204811733760 + t*(18144353354400)))
  refine ⟨x,y,z,?_,?_,?_,?_⟩
  · dsimp [x]; positivity
  · dsimp [y]; positivity
  · dsimp [z]; positivity
  · dsimp [x,y,z]; ring

private theorem class2 (t : ℕ) :
    ∃ x y z : ℕ, 0<x ∧ 0<y ∧ 0<z ∧ 5*x*y*z=(278460*t+32761)*(y*z+x*z+x*y) := by
  let x := 6562 + t*(55692)
  let y := 4388820 + t*(74551932 + t*(316599192))
  let z := 12664747380 + t*(215294077908 + t*(914971664880))
  refine ⟨x,y,z,?_,?_,?_,?_⟩
  · dsimp [x]; positivity
  · dsimp [y]; positivity
  · dsimp [z]; positivity
  · dsimp [x,y,z]; ring

private theorem class3 (t : ℕ) :
    ∃ x y z : ℕ, 0<x ∧ 0<y ∧ 0<z ∧ 5*x*y*z=(278460*t+49141)*(y*z+x*z+x*y) := by
  let x := 9852 + t*(55692)
  let y := 4068876 + t*(46054476 + t*(130319280))
  let z := 33324772586 + t*(566030369346 + t*(3204724854240 + t*(6048117784800)))
  refine ⟨x,y,z,?_,?_,?_,?_⟩
  · dsimp [x]; positivity
  · dsimp [y]; positivity
  · dsimp [z]; positivity
  · dsimp [x,y,z]; ring

private theorem class4 (t : ℕ) :
    ∃ x y z : ℕ, 0<x ∧ 0<y ∧ 0<z ∧ 5*x*y*z=(278460*t+65521)*(y*z+x*z+x*y) := by
  let x := 13107 + t*(55692)
  let y := 61341882 + t*(521340768 + t*(1107713880))
  let z := 20253522211454 + t*(344267325036960 + t*(2194434057442536 + t*(6216800975723520 + t*(6604544621001600))))
  refine ⟨x,y,z,?_,?_,?_,?_⟩
  · dsimp [x]; positivity
  · dsimp [y]; positivity
  · dsimp [z]; positivity
  · dsimp [x,y,z]; ring

private theorem class5 (t : ℕ) :
    ∃ x y z : ℕ, 0<x ∧ 0<y ∧ 0<z ∧ 5*x*y*z=(278460*t+81901)*(y*z+x*z+x*y) := by
  let x := 16387 + t*(55692)
  let y := 39476282 + t*(268371558 + t*(456117480))
  let z := 646897833134 + t*(6596317818090 + t*(22420545952896 + t*(25402094696160)))
  refine ⟨x,y,z,?_,?_,?_,?_⟩
  · dsimp [x]; positivity
  · dsimp [y]; positivity
  · dsimp [z]; positivity
  · dsimp [x,y,z]; ring

private theorem class6 (t : ℕ) :
    ∃ x y z : ℕ, 0<x ∧ 0<y ∧ 0<z ∧ 5*x*y*z=(278460*t+98281)*(y*z+x*z+x*y) := by
  let x := 19663 + t*(55692)
  let y := 56838215 + t*(322024248 + t*(456117480))
  let z := 15691401553037735 + t*(177803324553195432 + t*(755525768823411768 + t*(1426842916824648960 + t*(1010495327013244800))))
  refine ⟨x,y,z,?_,?_,?_,?_⟩
  · dsimp [x]; positivity
  · dsimp [y]; positivity
  · dsimp [z]; positivity
  · dsimp [x,y,z]; ring

private theorem class7 (t : ℕ) :
    ∃ x y z : ℕ, 0<x ∧ 0<y ∧ 0<z ∧ 5*x*y*z=(278460*t+114661)*(y*z+x*z+x*y) := by
  let x := 22939 + t*(55692)
  let y := 77359079 + t*(375685128 + t*(456117480))
  let z := 29067217283606663 + t*(282322938729063960 + t*(1028300719412119608 + t*(1664606523180706560 + t*(1010495327013244800))))
  refine ⟨x,y,z,?_,?_,?_,?_⟩
  · dsimp [x]; positivity
  · dsimp [y]; positivity
  · dsimp [z]; positivity
  · dsimp [x,y,z]; ring

private theorem class8 (t : ℕ) :
    ∃ x y z : ℕ, 0<x ∧ 0<y ∧ 0<z ∧ 5*x*y*z=(278460*t+131041)*(y*z+x*z+x*y) := by
  let x := 26214 + t*(55692)
  let y := 118465692 + t*(503419644 + t*(534820104))
  let z := 1026870298332 + t*(4364165408148 + t*(4636890301680))
  refine ⟨x,y,z,?_,?_,?_,?_⟩
  · dsimp [x]; positivity
  · dsimp [y]; positivity
  · dsimp [z]; positivity
  · dsimp [x,y,z]; ring

private theorem class9 (t : ℕ) :
    ∃ x y z : ℕ, 0<x ∧ 0<y ∧ 0<z ∧ 5*x*y*z=(278460*t+147421)*(y*z+x*z+x*y) := by
  let x := 29508 + t*(55692)
  let y := 36560408 + t*(138051108 + t*(130319280))
  let z := 269706129816 + t*(1527433584300 + t*(2883450905244 + t*(1814435335440)))
  refine ⟨x,y,z,?_,?_,?_,?_⟩
  · dsimp [x]; positivity
  · dsimp [y]; positivity
  · dsimp [z]; positivity
  · dsimp [x,y,z]; ring

private theorem class10 (t : ℕ) :
    ∃ x y z : ℕ, 0<x ∧ 0<y ∧ 0<z ∧ 5*x*y*z=(278460*t+163801)*(y*z+x*z+x*y) := by
  let x := 32946 + t*(55692)
  let y := 5809478 + t*(19696404 + t*(16694496))
  let z := 75126182043 + t*(255427403868 + t*(217111920480))
  refine ⟨x,y,z,?_,?_,?_,?_⟩
  · dsimp [x]; positivity
  · dsimp [y]; positivity
  · dsimp [z]; positivity
  · dsimp [x,y,z]; ring

private theorem class11 (t : ℕ) :
    ∃ x y z : ℕ, 0<x ∧ 0<y ∧ 0<z ∧ 5*x*y*z=(278460*t+180181)*(y*z+x*z+x*y) := by
  let x := 36040 + t*(55692)
  let y := 343785560 + t*(1062547668 + t*(821011464))
  let z := 58437383006 + t*(180623580228 + t*(139571948880))
  refine ⟨x,y,z,?_,?_,?_,?_⟩
  · dsimp [x]; positivity
  · dsimp [y]; positivity
  · dsimp [z]; positivity
  · dsimp [x,y,z]; ring

private theorem class12 (t : ℕ) :
    ∃ x y z : ℕ, 0<x ∧ 0<y ∧ 0<z ∧ 5*x*y*z=(278460*t+196561)*(y*z+x*z+x*y) := by
  let x := 39372 + t*(55692)
  let y := 25885932 + t*(73287396 + t*(51872184))
  let z := 224090154294 + t*(634918817988 + t*(449731835280))
  refine ⟨x,y,z,?_,?_,?_,?_⟩
  · dsimp [x]; positivity
  · dsimp [y]; positivity
  · dsimp [z]; positivity
  · dsimp [x,y,z]; ring

private theorem class13 (t : ℕ) :
    ∃ x y z : ℕ, 0<x ∧ 0<y ∧ 0<z ∧ 5*x*y*z=(278460*t+212941)*(y*z+x*z+x*y) := by
  let x := 42595 + t*(55692)
  let y := 266772485 + t*(697652046 + t*(456117480))
  let z := 56806799728385 + t*(222844190500386 + t*(291394301037840 + t*(127010473480800)))
  refine ⟨x,y,z,?_,?_,?_,?_⟩
  · dsimp [x]; positivity
  · dsimp [y]; positivity
  · dsimp [z]; positivity
  · dsimp [x,y,z]; ring

private theorem class14 (t : ℕ) :
    ∃ x y z : ℕ, 0<x ∧ 0<y ∧ 0<z ∧ 5*x*y*z=(278460*t+229321)*(y*z+x*z+x*y) := by
  let x := 45866 + t*(55692)
  let y := 1168671076 + t*(2838132752 + t*(1723110480))
  let z := 4556013936929732 + t*(16596617006953984 + t*(20152681696602000 + t*(8156894852433600)))
  refine ⟨x,y,z,?_,?_,?_,?_⟩
  · dsimp [x]; positivity
  · dsimp [y]; positivity
  · dsimp [z]; positivity
  · dsimp [x,y,z]; ring

private theorem class15 (t : ℕ) :
    ∃ x y z : ℕ, 0<x ∧ 0<y ∧ 0<z ∧ 5*x*y*z=(278460*t+245701)*(y*z+x*z+x*y) := by
  let x := 57812 + t*(65520)
  let y := 491402 + t*(556920)
  let z := 982804 + t*(1113840)
  refine ⟨x,y,z,?_,?_,?_,?_⟩
  · dsimp [x]; positivity
  · dsimp [y]; positivity
  · dsimp [z]; positivity
  · dsimp [x,y,z]; ring

private theorem class16 (t : ℕ) :
    ∃ x y z : ℕ, 0<x ∧ 0<y ∧ 0<z ∧ 5*x*y*z=(278460*t+262081)*(y*z+x*z+x*y) := by
  let x := 52428 + t*(55692)
  let y := 232968444 + t*(495000324 + t*(262938312))
  let z := 673127267914 + t*(1430389930788 + t*(759891721680))
  refine ⟨x,y,z,?_,?_,?_,?_⟩
  · dsimp [x]; positivity
  · dsimp [y]; positivity
  · dsimp [z]; positivity
  · dsimp [x,y,z]; ring

private theorem residue_formula (p : Nat) (h : p % 16380 = 1) :
    p = 278460 * (p/16380/17) + 16380 * (p/16380%17) + 1 := by
  let k := p / 16380
  let t := k / 17
  calc
    p = 16380 * k + 1 := by
      have hm := (Nat.mod_add_div p 16380).symm
      simpa only [h, Nat.add_comm 1] using hm
    _ = 16380 * (k % 17 + 17*t) + 1 :=
      congrArg (fun v => 16380*v+1) (Nat.mod_add_div k 17).symm
    _ = _ := by rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_comm (16380*(k%17)) _]

private theorem mod_seventeen (t v : Nat) :
    (278460*t + 16380*v + 1)%17 = (16380*v + 1)%17 := by
  calc
    _ = (278460*t + (16380*v + 1))%17 := congrArg (fun a => a%17) (Nat.add_assoc _ _ _)
    _ = ((16380*v+1) + 278460*t)%17 := congrArg (fun a => a%17) (Nat.add_comm _ _)
    _ = ((16380*v+1) + 17*(16380*t))%17 :=
      congrArg (fun a => (16380*v+1+a)%17) (Nat.mul_assoc 17 16380 t)
    _ = _ := Nat.add_mul_mod_self_left (16380*v+1) 17 (16380*t)

private theorem possibilities (a : Fin 17) : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ a.val = 4 ∨ a.val = 5 ∨ a.val = 6 ∨ a.val = 7 ∨ a.val = 8 ∨ a.val = 9 ∨ a.val = 10 ∨ a.val = 11 ∨ a.val = 12 ∨ a.val = 13 ∨ a.val = 14 ∨ a.val = 15 ∨ a.val = 16 := by
  exact (by decide +kernel : ∀ a : Fin 17, a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ a.val = 4 ∨ a.val = 5 ∨ a.val = 6 ∨ a.val = 7 ∨ a.val = 8 ∨ a.val = 9 ∨ a.val = 10 ∨ a.val = 11 ∨ a.val = 12 ∨ a.val = 13 ∨ a.val = 14 ∨ a.val = 15 ∨ a.val = 16) a

theorem cover (p : Nat) (h : p % 16380 = 1) (hex : p % 17 ≠ 1) :
    ∃ x y z : ℕ, 0<x ∧ 0<y ∧ 0<z ∧ 5*x*y*z=(p)*(y*z+x*z+x*y) := by
  let k := p/16380
  let t := k/17
  have hf : p = 278460*t + 16380*(k%17)+1 := residue_formula p h
  have hm : p % 17 = (16380*(k%17)+1)%17 :=
    (congrArg (fun v => v%17) hf).trans (mod_seventeen _ _)
  have hc := possibilities ⟨k%17, Nat.mod_lt _ (by decide)⟩
  change k%17 = 0 ∨ k%17 = 1 ∨ k%17 = 2 ∨ k%17 = 3 ∨ k%17 = 4 ∨ k%17 = 5 ∨ k%17 = 6 ∨ k%17 = 7 ∨ k%17 = 8 ∨ k%17 = 9 ∨ k%17 = 10 ∨ k%17 = 11 ∨ k%17 = 12 ∨ k%17 = 13 ∨ k%17 = 14 ∨ k%17 = 15 ∨ k%17 = 16 at hc
  rcases hc with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · exact (hex (by simpa only [hr] using hm)).elim
  · have hp : p = 278460*t+16381 := by simpa only [hr] using hf
    rw [hp]
    exact class1 t
  · have hp : p = 278460*t+32761 := by simpa only [hr] using hf
    rw [hp]
    exact class2 t
  · have hp : p = 278460*t+49141 := by simpa only [hr] using hf
    rw [hp]
    exact class3 t
  · have hp : p = 278460*t+65521 := by simpa only [hr] using hf
    rw [hp]
    exact class4 t
  · have hp : p = 278460*t+81901 := by simpa only [hr] using hf
    rw [hp]
    exact class5 t
  · have hp : p = 278460*t+98281 := by simpa only [hr] using hf
    rw [hp]
    exact class6 t
  · have hp : p = 278460*t+114661 := by simpa only [hr] using hf
    rw [hp]
    exact class7 t
  · have hp : p = 278460*t+131041 := by simpa only [hr] using hf
    rw [hp]
    exact class8 t
  · have hp : p = 278460*t+147421 := by simpa only [hr] using hf
    rw [hp]
    exact class9 t
  · have hp : p = 278460*t+163801 := by simpa only [hr] using hf
    rw [hp]
    exact class10 t
  · have hp : p = 278460*t+180181 := by simpa only [hr] using hf
    rw [hp]
    exact class11 t
  · have hp : p = 278460*t+196561 := by simpa only [hr] using hf
    rw [hp]
    exact class12 t
  · have hp : p = 278460*t+212941 := by simpa only [hr] using hf
    rw [hp]
    exact class13 t
  · have hp : p = 278460*t+229321 := by simpa only [hr] using hf
    rw [hp]
    exact class14 t
  · have hp : p = 278460*t+245701 := by simpa only [hr] using hf
    rw [hp]
    exact class15 t
  · have hp : p = 278460*t+262081 := by simpa only [hr] using hf
    rw [hp]
    exact class16 t

end SierpinskiResidue17


namespace OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R2_H1_R1

open SierpinskiEgyptianFractionConjecture

/-- Four explicit progressions. The assertion holds independent of primality. -/
def H1 : Prop :=
  ∀ p : ℕ, p % 210 = 1 →
    (193 ∣ p + 4 ∨ 193 ∣ 4 * p + 1 ∨ 199 ∣ p + 9 ∨ 199 ∣ 9 * p + 1) →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      5 * x * y * z = p * (y * z + x * z + x * y)

/-- A bounded first denominator and complementary divisors for the remaining primes. -/
def H2 : Prop :=
  ∀ k : ℕ, let p := 278460 * k + 1
    p.Prime → 18001 < p → ¬ ((p + 4) / 5).Prime →
    (∀ q : ℕ, q ∣ (p + 4) / 5 → q % 4 ≠ 3) →
    (¬ ∃ d : ℕ, d ∣ (p * ((p + 9) / 5)) ^ 2 ∧ d % 9 = 7) →
    (¬ ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∣ p + a ∧ 5 * a ∣ d + 1) →
    (∀ q : ℕ, q.Prime → q ∣ (5 * p + 1) / 6 → q % 5 = 1) →
    (∀ q : ℕ, q.Prime → q ∣ (4 * p + 1) / 5 → q % 4 = 1) →
    (∀ q : ℕ, q.Prime → q ∣ (p + 9) / 10 → q % 9 = 1) →
    (∀ q : ℕ, q.Prime → q ∣ (9 * p + 1) / 10 → q % 9 = 1) →
    (∀ q : ℕ, q.Prime → q ∣ (p + 14) / 15 → q % 14 = 1) →
    (∀ q : ℕ, q.Prime → q ∣ (14 * p + 1) / 15 → q % 14 = 1) →
    ¬ (193 ∣ p + 4 ∨ 193 ∣ 4 * p + 1 ∨ 199 ∣ p + 9 ∨ 199 ∣ 9 * p + 1) →
    ∃ x : ℕ, p < 5 * x ∧ 5 * x ≤ 3 * p ∧ ∃ u v : ℕ,
      u * v = (p * x) ^ 2 ∧ (5 * x - p) ∣ p * x + u ∧ (5 * x - p) ∣ p * x + v

/-- The three registered congruences have a single exact arithmetic parameter. -/
theorem residue_16380 {p : ℕ} (h180 : p % 180 = 1) (h7 : p % 7 = 1)
    (h13 : p % 13 = 1) : p % 16380 = 1 := by
  have h1260 : p ≡ 1 [MOD 1260] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : (180 : ℕ).Coprime 7)).mp ⟨h180, h7⟩
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : (1260 : ℕ).Coprime 13)).mp
    ⟨h1260, h13⟩

private theorem split_pair {p x u v : ℕ} (hp : 0 < p) (hx : p < 5 * x)
    (huv : u * v = (p * x) ^ 2)
    (hu : (5 * x - p) ∣ p * x + u) (hv : (5 * x - p) ∣ p * x + v) :
    HasSierpinskiDecomposition p := by
  let r := 5 * x - p
  let D := p * x
  have hr : 0 < r := Nat.sub_pos_of_lt hx
  have hs : 5 * x = p + r := by dsimp [r]; omega
  have hxpos : 0 < x := by omega
  have hD : 0 < D := Nat.mul_pos hp hxpos
  obtain ⟨y, hy : D + u = r * y⟩ := hu
  obtain ⟨z, hz : D + v = r * z⟩ := hv
  have hypos : 0 < y := by
    by_contra! hh
    rw [show y = 0 by omega, Nat.mul_zero] at hy
    omega
  have hzpos : 0 < z := by
    by_contra! hh
    rw [show z = 0 by omega, Nat.mul_zero] at hz
    omega
  have hpair : r * y * z = D * (y + z) := by
    apply Nat.eq_of_mul_eq_mul_left hr
    calc
      r * (r * y * z) = (r * y) * (r * z) := by ring
      _ = (D + u) * (D + v) := by rw [← hy, ← hz]
      _ = D ^ 2 + D * u + D * v + u * v := by ring
      _ = D * ((D + u) + (D + v)) := by
        change u * v = D ^ 2 at huv
        rw [huv]
        ring
      _ = r * (D * (y + z)) := by rw [hy, hz]; ring
  apply OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1.decomposition_of_identity hp hxpos hypos hzpos
  calc
    5 * x * y * z = (p + r) * y * z := by rw [hs]
    _ = p * (y * z) + r * y * z := by ring
    _ = p * (y * z + x * z + x * y) := by rw [hpair]; dsimp [D]; ring

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R2.H1 := by
  intro localFour rest p hp h180 hlarge hcomp hf4 h7 h13 hd9 hshift h5 h4 h9 h9' h14 h14'
  have hbase := residue_16380 h180 h7 h13
  by_cases h17 : p % 17 = 1
  · have hb : p ≡ 1 [MOD 16380] := by
      change p % 16380 = 1
      exact hbase
    have hs : p ≡ 1 [MOD 17] := by
      change p % 17 = 1
      exact h17
    have hc : p ≡ 1 [MOD 278460] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by decide : (16380 : ℕ).Coprime 17)).mp ⟨hb, hs⟩
    have hclass : p % 278460 = 1 := by
      change p % 278460 = 1 at hc
      exact hc
    have h210 : p % 210 = 1 := by
      rw [← Nat.mod_mod_of_dvd p (by decide : 210 ∣ 16380), hbase]
    by_cases hits : (193 ∣ p + 4 ∨ 193 ∣ 4 * p + 1 ∨ 199 ∣ p + 9 ∨ 199 ∣ 9 * p + 1)
    · obtain ⟨x, y, z, hx, hy, hz, he⟩ := localFour p h210 hits
      exact OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1.decomposition_of_identity hp.pos hx hy hz he
    · have hk : p = 278460 * (p / 278460) + 1 := by
        simpa only [hclass, Nat.add_comm 1] using (Nat.mod_add_div p 278460).symm
      have hrest := rest (p / 278460)
      dsimp only at hrest
      rw [← hk] at hrest
      obtain ⟨x, hx, _, u, v, huv, hu, hv⟩ :=
        hrest hp hlarge hcomp hf4 hd9 hshift h5 h4 h9 h9' h14 h14' hits
      exact split_pair hp.pos hx huv hu hv
  · obtain ⟨x, y, z, hx, hy, hz, he⟩ := SierpinskiResidue17.cover p hbase h17
    exact OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1.decomposition_of_identity hp.pos hx hy hz he

end OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R2_H1_R1
