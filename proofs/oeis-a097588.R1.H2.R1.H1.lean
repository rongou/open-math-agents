import OMAReductions.R_oeis_a097588_R1_H2_R1
import Mathlib

/-!
Finite band `7 <= p <= 100` of the lesser-Fortunate offset problem.
For each prime `p` in the band an explicit prime offset `q` with `p < q < 8 p` is given
such that `primorial p - q` is prime; primality of `q` and of `primorial p - q` is
certified by Lucas certificates (pattern copied from the merged reduction
`oeis-a067874.R1`). A prime `N` has no prime divisor `r` with `r ^ 2 <= N`.
-/

namespace OMAW_a097588

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a067874.R1.lean (via LTS Wiki)
def powerMod (a m e : ℕ) : ℕ :=
  if e = 0 then 1 % m else
    let half := powerMod a m (e / 2)
    if e % 2 = 0 then (half * half) % m else (half * half * a) % m
termination_by e
decreasing_by omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a067874.R1.lean (via LTS Wiki)
theorem powerMod_modEq (a m e : ℕ) : powerMod a m e ≡ a ^ e [MOD m] := by
  rw [powerMod]
  split
  · next he => simpa only [he, pow_zero] using Nat.mod_modEq 1 m
  · next he =>
    have hhalf := powerMod_modEq a m (e / 2)
    simp only
    split
    · next hpar =>
      have hp : a ^ e = a ^ (e/2) * a ^ (e/2) := by
        conv_lhs => rw [show e = e/2 + e/2 by omega]
        rw [pow_add]
      rw [hp]
      exact (Nat.mod_modEq _ _).trans (hhalf.mul hhalf)
    · next hpar =>
      have hp : a ^ e = a ^ (e/2) * a ^ (e/2) * a := by
        conv_lhs => rw [show e = (e/2 + e/2) + 1 by omega]
        rw [pow_succ, pow_add]
      rw [hp]
      exact (Nat.mod_modEq _ _).trans ((hhalf.mul hhalf).mul (Nat.ModEq.refl _))
termination_by e
decreasing_by omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a067874.R1.lean (via LTS Wiki)
theorem powerMod_lt (a m e : ℕ) (hm : 0 < m) : powerMod a m e < m := by
  rw [powerMod]
  split
  · exact Nat.mod_lt _ hm
  · split <;> exact Nat.mod_lt _ hm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a067874.R1.lean (via LTS Wiki)
theorem powerMod_iff (a m e : ℕ) (hm : 1 < m) :
    (a : ZMod m) ^ e = 1 ↔ powerMod a m e = 1 := by
  have hcast : (powerMod a m e : ZMod m) = (a : ZMod m) ^ e := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (powerMod_modEq a m e)
  rw [← hcast, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt (powerMod_lt a m e (by omega)), Nat.mod_eq_of_lt hm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a067874.R1.lean (via LTS Wiki)
theorem prime_dvd_list {q : ℕ} (hq : q.Prime) {L : List ℕ}
    (h : q ∣ L.prod) : ∃ p ∈ L, q ∣ p := by
  induction L with
  | nil => exact (hq.not_dvd_one h).elim
  | cons p ps ih =>
    rw [List.prod_cons] at h
    rcases hq.dvd_mul.mp h with h | h
    · exact ⟨p, List.mem_cons_self, h⟩
    · obtain ⟨r, hr, hd⟩ := ih h
      exact ⟨r, List.mem_cons_of_mem _ hr, hd⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a067874.R1.lean (via LTS Wiki)
structure PrimeEntry where
  p : ℕ
  witness : ℕ
  factors : List ℕ

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a067874.R1.lean (via LTS Wiki)
def verifyPrimeEntry (known : List ℕ) (e : PrimeEntry) : Bool :=
  if e.p ≤ 100 then decide e.p.Prime else
    decide (e.factors.prod = e.p - 1 ∧ powerMod e.witness e.p (e.p - 1) = 1) &&
      e.factors.all (fun q => decide (q ∈ known ∧ powerMod e.witness e.p ((e.p - 1) / q) ≠ 1))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a067874.R1.lean (via LTS Wiki)
theorem verifyPrimeEntry_sound (known : List ℕ) (e : PrimeEntry)
    (hk : ∀ p ∈ known, Nat.Prime p) (hv : verifyPrimeEntry known e = true) : e.p.Prime := by
  unfold verifyPrimeEntry at hv
  split at hv
  · exact of_decide_eq_true hv
  · next hs =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
    have hp : 1 < e.p := by omega
    refine lucas_primality e.p (e.witness : ZMod e.p) ((powerMod_iff _ _ _ hp).mpr hv.1.2) ?_
    intro q hq hd
    rw [← hv.1.1] at hd
    obtain ⟨r, hr, hqr⟩ := prime_dvd_list hq hd
    have hrec := hv.2 r hr
    have hqr' : q = r := (Nat.prime_dvd_prime_iff_eq hq (hk r hrec.1)).mp hqr
    subst q
    exact fun h => hrec.2 ((powerMod_iff _ _ _ hp).mp h)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a067874.R1.lean (via LTS Wiki)
def collectPrimes : List ℕ → List PrimeEntry → List ℕ
  | known, [] => known
  | known, e :: rest =>
      collectPrimes (if verifyPrimeEntry known e then e.p :: known else known) rest

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a067874.R1.lean (via LTS Wiki)
theorem collectPrimes_sound {known : List ℕ} {entries : List PrimeEntry}
    (hk : ∀ p ∈ known, Nat.Prime p) (p : ℕ) (hp : p ∈ collectPrimes known entries) : p.Prime := by
  induction entries generalizing known with
  | nil => exact hk p hp
  | cons e rest ih =>
    simp only [collectPrimes] at hp
    split at hp
    · next hv =>
      refine ih (fun q hq => ?_) hp
      rcases List.mem_cons.mp hq with rfl | hq
      · exact verifyPrimeEntry_sound known e hk hv
      · exact hk q hq
    · exact ih hk hp

/-- One band row: a prime `p`, its offset `q`, and a Lucas certificate list. -/
structure Row where
  p : ℕ
  q : ℕ
  cert : List PrimeEntry

def verifyRow (r : Row) : Bool :=
  decide (1 < r.q ∧ r.q < 8 * r.p ∧ r.p < r.q) &&
    (decide (r.q ∈ collectPrimes [] r.cert) &&
      decide (primorial r.p - r.q ∈ collectPrimes [] r.cert))

theorem row_sound (r : Row) (h : verifyRow r = true) :
    1 < r.q ∧ r.q < 8 * r.p ∧ r.q.Prime ∧ r.p < r.q ∧ (primorial r.p - r.q).Prime := by
  simp only [verifyRow, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := h
  have hk : ∀ x ∈ collectPrimes [] r.cert, Nat.Prime x :=
    fun x hx => collectPrimes_sound (known := []) (entries := r.cert) (by simp) x hx
  exact ⟨h1, h2, hk _ h4, h3, hk _ h5⟩

theorem no_large_factor {p N : ℕ} (hN : N.Prime) :
    ∀ r : ℕ, r.Prime → p < r → r ^ 2 ≤ N → ¬ r ∣ N := by
  intro r hr _ hle hdvd
  have hrN : r = N := (Nat.prime_dvd_prime_iff_eq hr hN).mp hdvd
  have h2 : 2 ≤ r := hr.two_le
  have hle' : r ^ 2 ≤ r := hle.trans_eq hrN.symm
  nlinarith

def row7 : Row := ⟨7, 11, [
    ⟨11, 0, []⟩,
    ⟨2, 0, []⟩,
    ⟨3, 0, []⟩,
    ⟨199, 3, [2, 3, 3, 11]⟩]⟩

set_option maxRecDepth 8000 in
theorem row7_ok : verifyRow row7 = true := by
  decide +kernel

def row11 : Row := ⟨11, 37, [
    ⟨37, 0, []⟩,
    ⟨2, 0, []⟩,
    ⟨71, 0, []⟩,
    ⟨2273, 3, [2, 2, 2, 2, 2, 71]⟩]⟩

set_option maxRecDepth 8000 in
theorem row11_ok : verifyRow row11 = true := by
  decide +kernel

def row13 : Row := ⟨13, 17, [
    ⟨17, 0, []⟩,
    ⟨2, 0, []⟩,
    ⟨3, 0, []⟩,
    ⟨41, 0, []⟩,
    ⟨61, 0, []⟩,
    ⟨30013, 2, [2, 2, 3, 41, 61]⟩]⟩

set_option maxRecDepth 8000 in
theorem row13_ok : verifyRow row13 = true := by
  decide +kernel

def row17 : Row := ⟨17, 61, [
    ⟨61, 0, []⟩,
    ⟨2, 0, []⟩,
    ⟨3, 0, []⟩,
    ⟨29, 0, []⟩,
    ⟨523, 2, [2, 3, 3, 29]⟩,
    ⟨510449, 3, [2, 2, 2, 2, 61, 523]⟩]⟩

set_option maxRecDepth 8000 in
theorem row17_ok : verifyRow row17 = true := by
  decide +kernel

def row19 : Row := ⟨19, 53, [
    ⟨53, 0, []⟩,
    ⟨2, 0, []⟩,
    ⟨3, 0, []⟩,
    ⟨5, 0, []⟩,
    ⟨101, 2, [2, 2, 5, 5]⟩,
    ⟨151, 6, [2, 3, 5, 5]⟩,
    ⟨9699637, 2, [2, 2, 3, 53, 101, 151]⟩]⟩

set_option maxRecDepth 8000 in
theorem row19_ok : verifyRow row19 = true := by
  decide +kernel

def row23 : Row := ⟨23, 97, [
    ⟨97, 0, []⟩,
    ⟨2, 0, []⟩,
    ⟨7, 0, []⟩,
    ⟨43, 0, []⟩,
    ⟨3, 0, []⟩,
    ⟨127, 3, [2, 3, 3, 7]⟩,
    ⟨1459, 3, [2, 3, 3, 3, 3, 3, 3]⟩,
    ⟨223092773, 2, [2, 2, 7, 43, 127, 1459]⟩]⟩

set_option maxRecDepth 8000 in
theorem row23_ok : verifyRow row23 = true := by
  decide +kernel

def row29 : Row := ⟨29, 173, [
    ⟨2, 0, []⟩,
    ⟨43, 0, []⟩,
    ⟨173, 2, [2, 2, 43]⟩,
    ⟨3, 0, []⟩,
    ⟨29, 0, []⟩,
    ⟨31, 0, []⟩,
    ⟨347, 2, [2, 173]⟩,
    ⟨6247, 5, [2, 3, 3, 347]⟩,
    ⟨6469693057, 10, [2, 2, 2, 2, 2, 2, 2, 3, 3, 29, 31, 6247]⟩]⟩

set_option maxRecDepth 8000 in
theorem row29_ok : verifyRow row29 = true := by
  decide +kernel

def row31 : Row := ⟨31, 83, [
    ⟨83, 0, []⟩,
    ⟨2, 0, []⟩,
    ⟨3, 0, []⟩,
    ⟨7, 0, []⟩,
    ⟨61, 0, []⟩,
    ⟨97, 0, []⟩,
    ⟨5, 0, []⟩,
    ⟨89671, 6, [2, 3, 5, 7, 7, 61]⟩,
    ⟨200560490047, 3, [2, 3, 3, 3, 7, 61, 97, 89671]⟩]⟩

set_option maxRecDepth 8000 in
theorem row31_ok : verifyRow row31 = true := by
  decide +kernel

def row37 : Row := ⟨37, 139, [
    ⟨2, 0, []⟩,
    ⟨3, 0, []⟩,
    ⟨23, 0, []⟩,
    ⟨139, 2, [2, 3, 23]⟩,
    ⟨5, 0, []⟩,
    ⟨7, 0, []⟩,
    ⟨13, 0, []⟩,
    ⟨127, 3, [2, 3, 3, 7]⟩,
    ⟨214631, 7, [2, 5, 13, 13, 127]⟩,
    ⟨84135353, 3, [2, 2, 2, 7, 7, 214631]⟩,
    ⟨106010544781, 6, [2, 2, 3, 3, 5, 7, 84135353]⟩,
    ⟨7420738134671, 7, [2, 5, 7, 106010544781]⟩]⟩

set_option maxRecDepth 8000 in
theorem row37_ok : verifyRow row37 = true := by
  decide +kernel

def row41 : Row := ⟨41, 47, [
    ⟨47, 0, []⟩,
    ⟨2, 0, []⟩,
    ⟨3, 0, []⟩,
    ⟨283, 3, [2, 3, 47]⟩,
    ⟨43, 0, []⟩,
    ⟨83, 0, []⟩,
    ⟨11, 0, []⟩,
    ⟨5, 0, []⟩,
    ⟨2113, 5, [2, 2, 2, 2, 2, 2, 3, 11]⟩,
    ⟨570511, 3, [2, 3, 3, 3, 5, 2113]⟩,
    ⟨12551243, 2, [2, 11, 570511]⟩,
    ⟨179181545069, 2, [2, 2, 43, 83, 12551243]⟩,
    ⟨304250263527163, 2, [2, 3, 283, 179181545069]⟩]⟩

set_option maxRecDepth 8000 in
theorem row41_ok : verifyRow row41 = true := by
  decide +kernel

def row43 : Row := ⟨43, 89, [
    ⟨89, 0, []⟩,
    ⟨2, 0, []⟩,
    ⟨3, 0, []⟩,
    ⟨5, 0, []⟩,
    ⟨7, 0, []⟩,
    ⟨23, 0, []⟩,
    ⟨61, 0, []⟩,
    ⟨78569, 3, [2, 2, 2, 7, 23, 61]⟩,
    ⟨11, 0, []⟩,
    ⟨179, 2, [2, 89]⟩,
    ⟨359, 7, [2, 179]⟩,
    ⟨15797, 2, [2, 2, 11, 359]⟩,
    ⟨277521697, 5, [2, 2, 2, 2, 2, 3, 3, 61, 15797]⟩,
    ⟨2775216971, 2, [2, 5, 277521697]⟩,
    ⟨13082761331669941, 10, [2, 2, 3, 5, 78569, 2775216971]⟩]⟩

set_option maxRecDepth 8000 in
theorem row43_ok : verifyRow row43 = true := by
  decide +kernel

def row47 : Row := ⟨47, 97, [
    ⟨97, 0, []⟩,
    ⟨2, 0, []⟩,
    ⟨7, 0, []⟩,
    ⟨3, 0, []⟩,
    ⟨5, 0, []⟩,
    ⟨11, 0, []⟩,
    ⟨727, 5, [2, 3, 11, 11]⟩,
    ⟨4363, 2, [2, 3, 727]⟩,
    ⟨151, 6, [2, 3, 5, 5]⟩,
    ⟨53, 0, []⟩,
    ⟨107, 2, [2, 53]⟩,
    ⟨643, 11, [2, 3, 107]⟩,
    ⟨388373, 2, [2, 2, 151, 643]⟩,
    ⟨466047601, 7, [2, 2, 2, 2, 3, 5, 5, 388373]⟩,
    ⟨5490087344540101, 6, [2, 2, 3, 3, 3, 5, 5, 4363, 466047601]⟩,
    ⟨614889782588491313, 3, [2, 2, 2, 2, 7, 5490087344540101]⟩]⟩

set_option maxRecDepth 8000 in
theorem row47_ok : verifyRow row47 = true := by
  decide +kernel

def row53 : Row := ⟨53, 229, [
    ⟨2, 0, []⟩,
    ⟨3, 0, []⟩,
    ⟨19, 0, []⟩,
    ⟨229, 6, [2, 2, 3, 19]⟩,
    ⟨5, 0, []⟩,
    ⟨23, 0, []⟩,
    ⟨15391, 12, [2, 3, 3, 3, 3, 5, 19]⟩,
    ⟨79, 0, []⟩,
    ⟨31, 0, []⟩,
    ⟨43, 0, []⟩,
    ⟨431, 7, [2, 5, 43]⟩,
    ⟨26723, 2, [2, 31, 431]⟩,
    ⟨184123180273, 11, [2, 2, 2, 2, 3, 23, 79, 79, 26723]⟩,
    ⟨32589158477190044501, 2, [2, 2, 5, 5, 5, 23, 15391, 184123180273]⟩]⟩

set_option maxRecDepth 8000 in
theorem row53_ok : verifyRow row53 = true := by
  decide +kernel

def row59 : Row := ⟨59, 277, [
    ⟨2, 0, []⟩,
    ⟨3, 0, []⟩,
    ⟨23, 0, []⟩,
    ⟨277, 5, [2, 2, 3, 23]⟩,
    ⟨47, 0, []⟩,
    ⟨283, 3, [2, 3, 47]⟩,
    ⟨5, 0, []⟩,
    ⟨7, 0, []⟩,
    ⟨61, 0, []⟩,
    ⟨13177, 5, [2, 2, 2, 3, 3, 3, 61]⟩,
    ⟨52709, 2, [2, 2, 13177]⟩,
    ⟨17, 0, []⟩,
    ⟨409, 21, [2, 2, 2, 3, 17]⟩,
    ⟨1381, 2, [2, 2, 3, 5, 23]⟩,
    ⟨101669221, 6, [2, 2, 3, 3, 5, 409, 1381]⟩,
    ⟨3000974463025841, 3, [2, 2, 2, 2, 5, 7, 52709, 101669221]⟩,
    ⟨1922760350154212638793, 3, [2, 2, 2, 283, 283, 3000974463025841]⟩]⟩

set_option maxRecDepth 8000 in
theorem row59_ok : verifyRow row59 = true := by
  decide +kernel

def row61 : Row := ⟨61, 241, [
    ⟨2, 0, []⟩,
    ⟨3, 0, []⟩,
    ⟨5, 0, []⟩,
    ⟨241, 7, [2, 2, 2, 2, 3, 5]⟩,
    ⟨11, 0, []⟩,
    ⟨73, 0, []⟩,
    ⟨439, 15, [2, 3, 73]⟩,
    ⟨4391, 14, [2, 5, 439]⟩,
    ⟨7, 0, []⟩,
    ⟨13, 0, []⟩,
    ⟨17, 0, []⟩,
    ⟨9283, 2, [2, 3, 7, 13, 17]⟩,
    ⟨612679, 3, [2, 3, 11, 9283]⟩,
    ⟨66169333, 5, [2, 2, 3, 3, 3, 612679]⟩,
    ⟨727, 5, [2, 3, 11, 11]⟩,
    ⟨2228983, 5, [2, 3, 7, 73, 727]⟩,
    ⟨9174494029, 10, [2, 2, 3, 7, 7, 7, 2228983]⟩,
    ⟨117288381359406970983029, 2, [2, 2, 11, 4391, 66169333, 9174494029]⟩]⟩

set_option maxRecDepth 8000 in
theorem row61_ok : verifyRow row61 = true := by
  decide +kernel

def row67 : Row := ⟨67, 163, [
    ⟨2, 0, []⟩,
    ⟨3, 0, []⟩,
    ⟨163, 2, [2, 3, 3, 3, 3]⟩,
    ⟨41, 0, []⟩,
    ⟨83, 0, []⟩,
    ⟨29, 0, []⟩,
    ⟨233, 3, [2, 2, 2, 29]⟩,
    ⟨5, 0, []⟩,
    ⟨821, 2, [2, 2, 5, 41]⟩,
    ⟨7, 0, []⟩,
    ⟨17, 0, []⟩,
    ⟨239, 7, [2, 7, 17]⟩,
    ⟨12907, 2, [2, 3, 3, 3, 239]⟩,
    ⟨13, 0, []⟩,
    ⟨157, 5, [2, 2, 3, 13]⟩,
    ⟨47, 0, []⟩,
    ⟨228421, 2, [2, 2, 3, 3, 3, 3, 3, 5, 47]⟩,
    ⟨2284211, 2, [2, 5, 228421]⟩,
    ⟨2868969017, 3, [2, 2, 2, 157, 2284211]⟩,
    ⟨7858321551080267055878927, 5, [2, 41, 83, 163, 233, 821, 12907, 2868969017]⟩]⟩

set_option maxRecDepth 8000 in
theorem row67_ok : verifyRow row67 = true := by
  decide +kernel

def row71 : Row := ⟨71, 239, [
    ⟨2, 0, []⟩,
    ⟨7, 0, []⟩,
    ⟨17, 0, []⟩,
    ⟨239, 7, [2, 7, 17]⟩,
    ⟨3, 0, []⟩,
    ⟨5, 0, []⟩,
    ⟨59, 0, []⟩,
    ⟨19, 0, []⟩,
    ⟨37, 0, []⟩,
    ⟨593, 3, [2, 2, 2, 2, 37]⟩,
    ⟨53, 0, []⟩,
    ⟨79, 0, []⟩,
    ⟨457, 13, [2, 2, 2, 3, 19]⟩,
    ⟨641, 3, [2, 2, 2, 2, 2, 2, 2, 5]⟩,
    ⟨3847, 5, [2, 3, 641]⟩,
    ⟨103055074823, 5, [2, 7, 53, 79, 457, 3847]⟩,
    ⟨27412649902919, 13, [2, 7, 19, 103055074823]⟩,
    ⟨1853149958737130239, 15, [2, 3, 19, 593, 27412649902919]⟩,
    ⟨45921055977506087322421, 2, [2, 2, 3, 5, 7, 59, 1853149958737130239]⟩,
    ⟨557940830126698960967415151, 6, [2, 3, 3, 3, 3, 3, 5, 5, 45921055977506087322421]⟩]⟩

set_option maxRecDepth 8000 in
theorem row71_ok : verifyRow row71 = true := by
  decide +kernel

def row73 : Row := ⟨73, 97, [
    ⟨97, 0, []⟩,
    ⟨2, 0, []⟩,
    ⟨7, 0, []⟩,
    ⟨3, 0, []⟩,
    ⟨71, 0, []⟩,
    ⟨853, 2, [2, 2, 3, 71]⟩,
    ⟨37, 0, []⟩,
    ⟨149, 2, [2, 2, 37]⟩,
    ⟨1193, 3, [2, 2, 2, 149]⟩,
    ⟨5, 0, []⟩,
    ⟨29, 0, []⟩,
    ⟨1451, 2, [2, 5, 5, 29]⟩,
    ⟨60943, 5, [2, 3, 7, 1451]⟩,
    ⟨43, 0, []⟩,
    ⟨2753, 3, [2, 2, 2, 2, 2, 2, 43]⟩,
    ⟨6475057, 5, [2, 2, 2, 2, 3, 7, 7, 2753]⟩,
    ⟨17, 0, []⟩,
    ⟨26113, 7, [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 17]⟩,
    ⟨2663527, 5, [2, 3, 17, 26113]⟩,
    ⟨10654109, 2, [2, 2, 2663527]⟩,
    ⟨21308219, 2, [2, 10654109]⟩,
    ⟨3622397231, 19, [2, 5, 17, 21308219]⟩,
    ⟨40729680599249024150621323373, 2, [2, 2, 7, 853, 1193, 60943, 6475057, 3622397231]⟩]⟩

set_option maxRecDepth 8000 in
theorem row73_ok : verifyRow row73 = true := by
  decide +kernel

def row79 : Row := ⟨79, 83, [
    ⟨83, 0, []⟩,
    ⟨2, 0, []⟩,
    ⟨3, 0, []⟩,
    ⟨7, 0, []⟩,
    ⟨37, 0, []⟩,
    ⟨149, 2, [2, 2, 37]⟩,
    ⟨2683, 2, [2, 3, 3, 149]⟩,
    ⟨43, 0, []⟩,
    ⟨173, 2, [2, 2, 43]⟩,
    ⟨5, 0, []⟩,
    ⟨11, 0, []⟩,
    ⟨991, 6, [2, 3, 3, 5, 11]⟩,
    ⟨2161, 23, [2, 2, 2, 2, 3, 3, 3, 5]⟩,
    ⟨12967, 3, [2, 3, 2161]⟩,
    ⟨17784811049, 3, [2, 2, 2, 173, 991, 12967]⟩,
    ⟨769, 11, [2, 2, 2, 2, 2, 2, 2, 2, 3]⟩,
    ⟨29, 0, []⟩,
    ⟨47, 0, []⟩,
    ⟨659693, 3, [2, 2, 11, 11, 29, 47]⟩,
    ⟨1175572927, 5, [2, 3, 3, 3, 3, 11, 659693]⟩,
    ⟨1605531671612689, 11, [2, 2, 2, 2, 3, 37, 769, 1175572927]⟩,
    ⟨3217644767340672907899084554047, 3, [2, 3, 7, 2683, 17784811049, 1605531671612689]⟩]⟩

set_option maxRecDepth 8000 in
theorem row79_ok : verifyRow row79 = true := by
  decide +kernel

def row83 : Row := ⟨83, 353, [
    ⟨2, 0, []⟩,
    ⟨11, 0, []⟩,
    ⟨353, 3, [2, 2, 2, 2, 2, 11]⟩,
    ⟨3, 0, []⟩,
    ⟨59, 0, []⟩,
    ⟨397, 5, [2, 2, 3, 3, 11]⟩,
    ⟨19, 0, []⟩,
    ⟨457, 13, [2, 2, 2, 3, 19]⟩,
    ⟨13, 0, []⟩,
    ⟨5, 0, []⟩,
    ⟨29, 0, []⟩,
    ⟨83, 0, []⟩,
    ⟨5993431, 11, [2, 3, 5, 29, 83, 83]⟩,
    ⟨2804925709, 6, [2, 2, 3, 3, 13, 5993431]⟩,
    ⟨7, 0, []⟩,
    ⟨167, 5, [2, 83]⟩,
    ⟨31541, 3, [2, 2, 5, 19, 83]⟩,
    ⟨17, 0, []⟩,
    ⟨379, 2, [2, 3, 3, 3, 7]⟩,
    ⟨19709, 2, [2, 2, 13, 379]⟩,
    ⟨3350531, 2, [2, 5, 17, 19709]⟩,
    ⟨247077731757599, 7, [2, 7, 167, 31541, 3350531]⟩,
    ⟨267064515689275851355624017992437, 2, [2, 2, 3, 3, 59, 397, 457, 2804925709, 247077731757599]⟩]⟩

set_option maxRecDepth 8000 in
theorem row83_ok : verifyRow row83 = true := by
  decide +kernel

def row89 : Row := ⟨89, 101, [
    ⟨2, 0, []⟩,
    ⟨5, 0, []⟩,
    ⟨101, 2, [2, 2, 5, 5]⟩,
    ⟨3, 0, []⟩,
    ⟨17, 0, []⟩,
    ⟨7, 0, []⟩,
    ⟨19, 0, []⟩,
    ⟨2129, 3, [2, 2, 2, 2, 7, 19]⟩,
    ⟨17033, 3, [2, 2, 2, 2129]⟩,
    ⟨37, 0, []⟩,
    ⟨223, 3, [2, 3, 37]⟩,
    ⟨46831, 3, [2, 3, 5, 7, 223]⟩,
    ⟨61, 0, []⟩,
    ⟨367, 6, [2, 3, 61]⟩,
    ⟨1684531, 2, [2, 3, 3, 3, 5, 17, 367]⟩,
    ⟨11, 0, []⟩,
    ⟨29, 0, []⟩,
    ⟨233, 3, [2, 2, 2, 29]⟩,
    ⟨3075601, 31, [2, 2, 2, 2, 3, 5, 5, 11, 233]⟩,
    ⟨79, 0, []⟩,
    ⟨11617, 10, [2, 2, 2, 2, 2, 3, 11, 11]⟩,
    ⟨2788081, 19, [2, 2, 2, 2, 3, 5, 11617]⟩,
    ⟨881033597, 2, [2, 2, 79, 2788081]⟩,
    ⟨23768741896345550770650537601358209, 23, [2, 2, 2, 2, 2, 2, 2, 3, 17, 17033, 46831, 1684531, 3075601, 881033597]⟩]⟩

set_option maxRecDepth 8000 in
theorem row89_ok : verifyRow row89 = true := by
  decide +kernel

def row97 : Row := ⟨97, 617, [
    ⟨2, 0, []⟩,
    ⟨7, 0, []⟩,
    ⟨11, 0, []⟩,
    ⟨617, 3, [2, 2, 2, 7, 11]⟩,
    ⟨3, 0, []⟩,
    ⟨5, 0, []⟩,
    ⟨211, 2, [2, 3, 5, 7]⟩,
    ⟨2111, 7, [2, 5, 211]⟩,
    ⟨16889, 3, [2, 2, 2, 2111]⟩,
    ⟨13, 0, []⟩,
    ⟨17, 0, []⟩,
    ⟨919, 7, [2, 3, 3, 3, 17]⟩,
    ⟨37, 0, []⟩,
    ⟨3701, 2, [2, 2, 5, 5, 37]⟩,
    ⟨285702397, 2, [2, 2, 3, 7, 919, 3701]⟩,
    ⟨2857023971, 6, [2, 5, 285702397]⟩,
    ⟨151, 6, [2, 3, 5, 5]⟩,
    ⟨401, 3, [2, 2, 2, 2, 5, 5]⟩,
    ⟨631, 3, [2, 3, 3, 5, 7]⟩,
    ⟨132511, 3, [2, 3, 5, 7, 631]⟩,
    ⟨5419964923, 2, [2, 3, 17, 401, 132511]⟩,
    ⟨10128700368944249, 3, [2, 2, 2, 7, 13, 17, 151, 5419964923]⟩,
    ⟨1504772866955813694490824509, 2, [2, 2, 13, 2857023971, 10128700368944249]⟩,
    ⟨21066820137381391722871543127, 5, [2, 7, 1504772866955813694490824509]⟩,
    ⟨1264009208242883503372292587621, 2, [2, 2, 3, 5, 21066820137381391722871543127]⟩,
    ⟨2305567963945518424753102147331755453, 5, [2, 2, 3, 3, 3, 16889, 1264009208242883503372292587621]⟩]⟩

set_option maxRecDepth 8000 in
theorem row97_ok : verifyRow row97 = true := by
  decide +kernel

def rows : List Row := [row7, row11, row13, row17, row19, row23, row29, row31, row37, row41, row43, row47, row53, row59, row61, row67, row71, row73, row79, row83, row89, row97]

theorem rows_ok : rows.all verifyRow = true := by
  simp only [rows, List.all_cons, List.all_nil, row7_ok, row11_ok, row13_ok, row17_ok, row19_ok, row23_ok, row29_ok, row31_ok, row37_ok, row41_ok, row43_ok, row47_ok, row53_ok, row59_ok, row61_ok, row67_ok, row71_ok, row73_ok, row79_ok, row83_ok, row89_ok, row97_ok, Bool.and_true, Bool.true_and]

set_option maxRecDepth 8000 in
theorem coverage : ∀ p : Fin 101, p.val.Prime → 7 ≤ p.val → p.val ∈ rows.map Row.p := by
  decide +kernel

end OMAW_a097588

theorem OMA.solution : OMA.R_oeis_a097588_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a097588_R1_H2_R1.H1
  intro p hp h7 h100
  obtain ⟨r, hr, hrp⟩ := List.mem_map.mp (OMAW_a097588.coverage ⟨p, by omega⟩ hp h7)
  have hv : OMAW_a097588.verifyRow r = true := List.all_eq_true.mp OMAW_a097588.rows_ok r hr
  obtain ⟨h1, h2, hq, hpq, hN⟩ := OMAW_a097588.row_sound r hv
  change r.p = p at hrp
  subst hrp
  exact ⟨r.q, h1, h2, hq, hpq, OMAW_a097588.no_large_factor hN⟩
