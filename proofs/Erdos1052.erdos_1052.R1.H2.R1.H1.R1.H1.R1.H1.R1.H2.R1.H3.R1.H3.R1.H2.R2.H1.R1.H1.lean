import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R2_H1_R1

/-! For even t the odd integer M=2^t-1 is divisible by three, so 9 divides 2^M+1.
When the Fermat seed is prime, the visit weights reconstruct a squarefree prime
forest at 2^M+1. Its total ternary valuation is at most three. The successor
forest argument from merged proof #89514 now terminates on every branch with a
fourth unit of ternary valuation and excludes the 75-bit window below 243/128.
This proves that none of the even levels in this step occur. -/
namespace OddIndexData

def weight (X : Finset ℕ) : ℚ := ∏ p ∈ X, (1 + 1/(p:ℚ))

def tops (K : Finset ℕ) : Finset ℕ := K.filter (fun t => ∀ p ∈ K, ¬ t ∣ p+1)

def spent (K : Finset ℕ) : ℕ := ∑ p ∈ K, (p+1).factorization 3

end OddIndexData

open scoped BigOperators

namespace OddIndexStructure

open OddIndexData (weight spent tops)
theorem two_mul_le_succ {t p : ℕ} (ht : t.Prime) (ht2 : t ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : t ∣ p+1) : 2*t ≤ p+1 := by
  have h2 : 2 ∣ p+1 := even_iff_two_dvd.mp ((hp.odd_of_ne_two hp2).add_one)
  have hc : Nat.Coprime 2 t := (Nat.coprime_primes Nat.prime_two ht).mpr (Ne.symm ht2)
  exact Nat.le_of_dvd (by omega) (hc.mul_dvd_of_dvd_of_dvd h2 hd)

section Graham

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
  (path_bound tail_bound exists_child two_mul_le B_step B_anti one_add_le_B)

end Graham

def target (s v : ℕ) : ℚ := (3:ℚ)^v / 2^s

end OddIndexStructure

open scoped BigOperators

namespace Odd23Bridge

open OddIndexData (weight spent tops)
open OddIndexStructure (target)
structure Core (s v B : ℕ) (X : Finset ℕ) : Prop where
  prime : ∀ r ∈ X, r.Prime ∧ 3 < r
  closed : ∀ r ∈ X, ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 3 → t ∣ r+1 → t ∈ X ∧ ¬ t*t ∣ r+1
  unique : ∀ t ∈ X, ∀ r ∈ X, ∀ u ∈ X, t ∣ r+1 → t ∣ u+1 → r = u
  budget : spent X ≤ v - 1
  window : (B:ℚ) * target s v < ((B:ℚ)+1) * weight X ∧ weight X < target s v

theorem Core.least_shift {s v B r : ℕ} {X K : Finset ℕ} (c : Core s v B X)
    (hK : K ⊆ X) (hr : r ∈ X \ K) (hmin : ∀ t ∈ X \ K, r ≤ t) :
    ∃ h : ℕ, 1 ≤ h ∧ ∃ U ⊆ tops K, r+1 = 2^h * 3^(r+1).factorization 3 * ∏ t ∈ U, t := by
  classical
  let n := r+1
  have hrx := (Finset.mem_sdiff.mp hr).1
  have hro := c.prime r hrx
  have hr2 : r ≠ 2 := by have := hro.2; omega
  have hn : n ≠ 0 := by dsimp [n]; omega
  have h2d : 2 ∣ n := even_iff_two_dvd.mp ((hro.1.odd_of_ne_two hr2).add_one)
  have h2mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, hn⟩
  let A := n.primeFactors.erase 2
  let U := A.erase 3
  have ht {t} (hm : t ∈ U) : t ∈ tops K ∧ n.factorization t = 1 := by
    obtain ⟨ht3, hA⟩ := Finset.mem_erase.mp hm
    obtain ⟨ht2, hpf⟩ := Finset.mem_erase.mp hA
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hd := Nat.dvd_of_mem_primeFactors hpf
    obtain ⟨htX, hsq⟩ := c.closed r hrx t hpr ht2 ht3 hd
    have hh := OddIndexStructure.two_mul_le_succ hpr ht2 hro.1 hr2 hd
    have htK : t ∈ K := by
      by_contra hnot
      have := hmin t (Finset.mem_sdiff.mpr ⟨htX, hnot⟩)
      have := hpr.two_le
      omega
    refine ⟨Finset.mem_filter.mpr ⟨htK, fun u hu hdu =>
      (Finset.mem_sdiff.mp hr).2 ((c.unique t htX r hrx u (hK hu) hd hdu).symm ▸ hu)⟩, ?_⟩
    have hpos := hpr.factorization_pos_of_dvd hn hd
    have hsq' : ¬ t^2 ∣ n := by simpa only [pow_two] using hsq
    have hlt : ¬ 2 ≤ n.factorization t := fun h => hsq' ((hpr.pow_dvd_iff_le_factorization hn).mpr h)
    omega
  have hprod : (∏ t ∈ U, t^n.factorization t) = ∏ t ∈ U, t :=
    Finset.prod_congr rfl (fun t hm => by rw [(ht hm).2, pow_one])
  have hself : (∏ t ∈ n.primeFactors, t^n.factorization t) = n :=
    Nat.prod_factorization_pow_eq_self hn
  rw [← Finset.mul_prod_erase _ _ h2mem] at hself
  change 2^n.factorization 2 * (∏ t ∈ A, t^n.factorization t) = n at hself
  refine ⟨_, Nat.prime_two.factorization_pos_of_dvd hn h2d, U, fun t hm => (ht hm).1, ?_⟩
  by_cases h3A : 3 ∈ A
  · rw [← Finset.mul_prod_erase _ _ h3A] at hself
    change 2^n.factorization 2 * (3^n.factorization 3 * ∏ t ∈ U, t^n.factorization t) = n at hself
    simpa only [← mul_assoc, hprod] using hself.symm
  · have hu : U = A := Finset.erase_eq_of_notMem h3A
    have h30 : n.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (fun h3 =>
      h3A (Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn⟩⟩))
    rw [← hu, hprod] at hself
    change n = 2^n.factorization 2 * 3^n.factorization 3 * ∏ t ∈ U, t
    rw [h30, pow_zero, mul_one]
    exact hself.symm

theorem extract {p s v B : ℕ} (hodd : Odd p) (hs : s ≤ p) (hB : B < 2^p) {T : Finset ℕ}
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r)
    (E : (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-s)*3^v*(∏ r ∈ T, r)) : Core s v B T := by
  classical
  have hpow : 2^(p+1) = 2^(p-s) * 2^(s+1) := by rw [← pow_add]; congr 1; omega
  have E' : (2^p+1) * 2^(s+1) * ∏ r ∈ T, (r+1) = 2^(p+1) * 3^v * ∏ r ∈ T, r := by
    rw [hpow, mul_right_comm, E]; ring
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^v → c ∈ ({3} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp
      (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts
    (fun r hr => ⟨(hT r hr).1, by have := (hT r hr).2; omega⟩) hK E'
  have hn3 {t : ℕ} (ht : t ≠ 3) : t ∉ ({3} : Finset ℕ) := by simpa using ht
  obtain ⟨d, hsource, _⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_quot_mod (z := 2) hodd
  change 1+2^p = 3*d at hsource
  have hA0 : ∀ r ∈ T, r+1 ≠ 0 := fun _ _ => Nat.succ_ne_zero _
  have hP0 : (∏ r ∈ T, (r+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hA0
  have hD0 : (∏ r ∈ T, r) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun r hr => (hT r hr).1.ne_zero)
  have hA3 : (∏ r ∈ T, (r+1)).factorization 3 = spent T := by
    rw [Nat.factorization_prod hA0, Finsupp.finsetSum_apply]; rfl
  have hD3 : (∏ r ∈ T, r).factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    obtain ⟨q, hq, hd⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hT q hq).1).mp hd
    have := (hT q hq).2
    omega
  have h3seed : 1 ≤ (2^p+1).factorization 3 :=
    (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp
      ⟨d, by rw [Nat.add_comm]; exact hsource⟩
  have hcount : (2^p+1).factorization 3 + spent T = v := by
    have h := congrArg (fun n => n.factorization 3) E
    rw [Nat.factorization_mul (by positivity) hP0, Nat.factorization_mul (by positivity) hD0,
      Nat.factorization_mul (by positivity) (by positivity)] at h
    simp only [Finsupp.coe_add, Pi.add_apply, hA3, hD3, Nat.factorization_pow,
      Nat.prime_two.factorization, Nat.prime_three.factorization, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul] at h
    norm_num at h
    omega
  have hEq : ((2:ℚ)^p+1) * ∏ r ∈ T, ((r:ℚ)+1) = 2^(p-s) * 3^v * ∏ r ∈ T, (r:ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    exact h
  have hDpos : (0:ℚ) < ∏ r ∈ T, (r:ℚ) :=
    Finset.prod_pos (fun r hr => by exact_mod_cast (hT r hr).1.pos)
  have hw : weight T * ∏ r ∈ T, (r:ℚ) = ∏ r ∈ T, ((r:ℚ)+1) := by
    rw [weight, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun r hr => ?_)
    have : (r:ℚ) ≠ 0 := by exact_mod_cast (hT r hr).1.ne_zero
    field_simp
  have h2p : (2:ℚ)^p = 2^(p-s) * 2^s := by rw [← pow_add, Nat.sub_add_cancel hs]
  have key : ((2:ℚ)^p+1) * weight T = target s v * 2^p := by
    apply mul_right_cancel₀ hDpos.ne'
    rw [mul_assoc, hw, hEq, target, h2p]
    field_simp
  have ht : 0 < target s v := by unfold target; positivity
  have hBp : (B:ℚ) < 2^p := by exact_mod_cast hB
  have h2pos : (0:ℚ) < 2^p := by positivity
  refine ⟨hT, fun r hr t ht ht2 ht3 hd => ⟨F1 t ht ht2 (hn3 ht3) r hr hd, F6 t ht ht2 (hn3 ht3) r hr⟩,
    fun t ht r hr u hu hd hd' => F3 t (hT t ht).1 (by have := (hT t ht).2; omega)
      (hn3 (by have := (hT t ht).2; omega)) r hr u hu hd hd',
    by omega, ?_, ?_⟩
  · have hpos : 0 < ((2:ℚ)^p+1) * (((B:ℚ)+1) * weight T - B * target s v) := by
      have e : ((2:ℚ)^p+1) * (((B:ℚ)+1) * weight T - B * target s v) = target s v * (2^p - B) := by
        linear_combination ((B:ℚ)+1) * key
      rw [e]
      exact mul_pos ht (by linarith)
    have := pos_of_mul_pos_right hpos (by positivity)
    linarith
  · nlinarith

end Odd23Bridge

namespace TernaryCheck

def powModAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => 1 % m
  | f+1, b, e, m =>
    cond (Nat.beq e 0) (1 % m) (powModAux f b (e / 256) m ^ 256 * b ^ (e % 256) % m)

def powMod (b e m : Nat) : Nat := powModAux (e + 1) b e m

def fermat (b r : Nat) : Bool := Nat.beq r b || Nat.beq (powMod b (r - 1) r) 1

abbrev Cand := Nat × List Nat × Nat

def jump (D w : Nat) : Nat := w * 2 ^ Nat.log2 ((D + 1) / w)

def update (tops g : List Nat) (p : Nat) : List Nat :=
  p :: tops.filter (fun t => !g.contains t)

abbrev State := Nat × Nat × List Nat × Nat × Nat

end TernaryCheck

namespace SharpCheck

open TernaryCheck (Cand update)
def cdiv (a b : Nat) : Nat := (a + b - 1) / b

def scan (P L r : Nat) (keep : Nat → Bool) (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => max acc (cdiv P ((L+1)*r))
  | n+1, acc =>
    if cdiv P (r*(L-n)) ≤ acc then acc
    else scan P L r keep f n (if keep (2*r*(L-n)-1) then max acc (f (2*r*(L-n)-1)) else acc)

def pathMass (P L : Nat) (keep : Nat → Bool) : Nat → Nat → Nat
  | 0, r => cdiv (2*P) (r+1)
  | d+1, r => cdiv (P + r * scan P L r keep (pathMass P L keep d) L 0) (r+1)

structure Cfg where
  s : Nat
  v : Nat
  bits : Nat

  P : Nat

  pm : Nat → Nat

  leaf : Nat → Nat → Nat

namespace Cfg
variable (C : Cfg)
def B : Nat := 2 ^ C.bits
def tnum : Nat := 3 ^ C.v
def tden : Nat := 2 ^ C.s

def lnum : Nat := 3 ^ C.v * 2 ^ C.bits
def lden : Nat := 2 ^ C.s * (2 ^ C.bits + 1)
end Cfg

def leafAt : List (Nat × Nat) → Nat → Nat → Nat
  | [], last, _ => last
  | (r, m) :: rest, last, n => cond (Nat.ble r n) (leafAt rest last n) m

def insFst : Nat × Nat → List (Nat × Nat) → List (Nat × Nat)
  | x, [] => [x]
  | x, y :: ys => cond (Nat.ble x.1 y.1) (x :: y :: ys) (y :: insFst x ys)

def knapTable (w : Nat → Nat) (b : Nat) : List (Nat × Nat) → List Nat
  | [] => List.replicate (b+1) 0
  | (r, j) :: rest =>
    let t := knapTable w b rest
    (List.range (b+1)).map (fun i =>
      if j ≤ i then max (t.getD i 0) (t.getD (i-j) 0 + w r) else t.getD i 0)

def suffixTab (w : Nat → Nat) (b beyond : Nat) : List (Nat × Nat) → List (Nat × Nat) × List Nat
  | [] => ([], List.replicate (b+1) 0)
  | (r, j) :: rest =>
    match suffixTab w b beyond rest with
    | (es, t) =>
      let t' := (List.range (b+1)).map (fun i =>
        if j ≤ i then max (t.getD i 0) (t.getD (i-j) 0 + w r) else t.getD i 0)
      ((r, beyond + t'.getD b 0) :: es, t')

def leafOf (tabs : List (List (Nat × Nat) × Nat)) (sp n : Nat) : Nat :=
  let t := tabs.getD sp ([], 0)
  leafAt t.1 t.2 n

def forcesNext (C : Cfg) (num den t sp n : Nat) : Bool :=
  Nat.blt (2 * t) n && Nat.blt (C.leaf sp n) C.P &&
    Nat.blt (num * n * C.P * C.lden) (den * C.lnum * (n - 2 * t) * (C.P - C.leaf sp n))

def parentsOf (t : Nat) (cs : List Cand) : List Nat :=
  cs.filterMap (fun c => cond (c.2.1.max? == some t) (some c.1) none)

def bestAt (P : Nat) (pm : Nat → Nat) (n : Nat) : List Nat → Nat → Nat
  | [], best => best
  | r :: rs, best =>
    cond (Nat.ble r n) (bestAt P pm n rs best) <|
      cond (Nat.ble (cdiv (2 * P) (r + 1)) best) best (bestAt P pm n rs (max best (pm r)))

def attachSum (P : Nat) (pm : Nat → Nat) (PE n : Nat) : List (List Nat) → Nat
  | [] => 0
  | ps :: rest => bestAt P pm n ps (cdiv (2 * P) (PE + 2)) + attachSum P pm PE n rest

def massCut (C : Cfg) (num den m : Nat) : Bool :=
  Nat.blt m C.P && Nat.blt (num * C.P * C.lden) (den * C.lnum * (C.P - m))

def attachCut (C : Cfg) (num den sp : Nat) (pars : List (List Nat)) (PE n : Nat) : Bool :=
  massCut C num den (C.leaf sp n + attachSum C.P C.pm PE n pars)

def findEnd (C : Cfg) (num den t sp : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | k+1, E => cond (Nat.ble C.B E) none <|
      cond (forcesNext C num den t sp E) (some E) (findEnd C num den t sp k (2 * E))

def insCand : Cand → List Cand → List Cand
  | x, [] => [x]
  | x, y :: ys => cond (Nat.ble x.1 y.1) (x :: y :: ys) (y :: insCand x ys)

def sortCands (cs : List Cand) : List Cand := cs.foldr insCand []

def bind0 (c : Nat) (k : Nat → Nat) : Nat :=
  match c with
  | 0 => 0
  | c+1 => k (c+1)

def loop (E : Nat) (cut : Nat → Bool) (rec : Nat → Nat → List Nat → Nat → Nat → Nat)
    (num den sp : Nat) (tops : List Nat) : List Cand → Nat → Nat
  | [], acc => acc
  | (p, g, e) :: rest, acc =>
    cond (Nat.blt E p || cut (p - 1)) acc <|
      bind0 (rec (num * (p + 1)) (den * p) (update tops g p) p (sp + e))
        (fun c => loop E cut rec num den sp tops rest (acc + c))

def body (C : Cfg) (rec : Nat → Nat → List Nat → Nat → Nat → Nat) (num den sp : Nat)
    (tops : List Nat) (E : Nat) (cs : List Cand) : Nat :=
  loop E (fun n => attachCut C num den sp (tops.map (fun t => parentsOf t cs)) (Nat.min (C.B - 1) (8 * E)) n ||
      forcesNext C num den tops.length sp n) rec num den sp tops cs 1

abbrev Frontier := List TernaryCheck.State

end SharpCheck

namespace TernaryData

def weight (X : Finset ℕ) : ℚ := ∏ p ∈ X, (1 + 1/(p:ℚ))

end TernaryData

namespace TernaryCheck

theorem ble_iff {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := by simp [Nat.ble_eq]
theorem blt_iff {a b : ℕ} : Nat.blt a b = true ↔ a < b := by simp [Nat.blt_eq]
theorem ble_false {a b : ℕ} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  cases hc : Nat.ble a b
  · rfl
  · exact absurd (ble_iff.mp hc) h
theorem blt_false {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  cases hc : Nat.blt a b
  · rfl
  · exact absurd (blt_iff.mp hc) h
theorem beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hc : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hc) h

theorem powModAux_eq {b m : ℕ} : ∀ f e, e < f → powModAux f b e m = b ^ e % m := by
  intro f
  induction f with
  | zero => intro e he; omega
  | succ f ih =>
    intro e he
    rw [powModAux]
    rcases Nat.eq_zero_or_pos e with h0 | hpos
    · subst h0; simp
    · rw [beq_false (by omega), cond_false, ih (e / 256) (by omega)]
      calc (b ^ (e / 256) % m) ^ 256 * b ^ (e % 256) % m
          = ((b ^ (e / 256) % m) ^ 256 % m) * (b ^ (e % 256) % m) % m := Nat.mul_mod _ _ _
        _ = ((b ^ (e / 256)) ^ 256 % m) * (b ^ (e % 256) % m) % m := by rw [← Nat.pow_mod]
        _ = (b ^ (e / 256)) ^ 256 * b ^ (e % 256) % m := (Nat.mul_mod _ _ _).symm
        _ = b ^ e % m := by rw [← pow_mul, ← pow_add, Nat.div_add_mod']

theorem powMod_eq {b e m : ℕ} : powMod b e m = b ^ e % m :=
  powModAux_eq (e + 1) e (by omega)

theorem fermat_ok {b r : ℕ} (hb : b.Prime) (hr : r.Prime) : fermat b r = true := by
  unfold fermat
  by_cases h : r = b
  · subst h; simp
  · have hcop : Nat.Coprime b r := (Nat.coprime_primes hb hr).mpr (Ne.symm h)
    have hf := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hr] at hf
    unfold Nat.ModEq at hf
    rw [powMod_eq, hf, Nat.mod_eq_of_lt hr.one_lt]
    simp

theorem jump_spec (D w : ℕ) : ∃ a, jump D w = 2 ^ a * w ∧ (a = 0 ∨ 2 ^ a * w ≤ D + 1) := by
  refine ⟨Nat.log2 ((D + 1) / w), by rw [jump, mul_comm], ?_⟩
  by_cases h : (D + 1) / w = 0
  · left; rw [h]; rfl
  · right
    calc 2 ^ Nat.log2 ((D + 1) / w) * w ≤ (D + 1) / w * w :=
          Nat.mul_le_mul_right _ (Nat.log2_self_le h)
      _ ≤ D + 1 := Nat.div_mul_le_self _ _

end TernaryCheck

namespace TernarySound
open TernaryCheck TernaryData

theorem weight_insert {K : Finset ℕ} {p : ℕ} (hp : p ∉ K) :
    weight (insert p K) = (1 + 1 / (p : ℚ)) * weight K := by
  unfold weight; rw [Finset.prod_insert hp]

theorem weight_mono {K X : Finset ℕ} (h : K ⊆ X) : weight K ≤ weight X := by
  unfold weight
  apply Finset.prod_le_prod_of_subset_of_one_le h
  · intro i _; positivity
  · intro i _ _
    have : (0 : ℚ) ≤ 1 / (i : ℚ) := by positivity
    linarith

end TernarySound

open scoped BigOperators

namespace TernarySupport

def weight (X : Finset ℕ) : ℚ := ∏ r ∈ X, (1 + 1/(r:ℚ))

def tops (K : Finset ℕ) : Finset ℕ := K.filter (fun t => ∀ r ∈ K, ¬ t ∣ r+1)

def spent (K : Finset ℕ) : ℕ := ∑ r ∈ K, (r+1).factorization 3

theorem two_mul_le_succ {t p : ℕ} (ht : t.Prime) (ht2 : t ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : t ∣ p+1) : 2*t ≤ p+1 := by
  have h2 : 2 ∣ p+1 := even_iff_two_dvd.mp ((hp.odd_of_ne_two hp2).add_one)
  have hc : Nat.Coprime 2 t := (Nat.coprime_primes Nat.prime_two ht).mpr (Ne.symm ht2)
  exact Nat.le_of_dvd (by omega) (hc.mul_dvd_of_dvd_of_dvd h2 hd)

end TernarySupport

open scoped BigOperators

namespace TernaryStructure

open TernarySupport

section Graham

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
  (path_bound tail_bound exists_child two_mul_le B_step B_anti one_add_le_B)

abbrev IsLeaf (p : ℕ) : Prop :=
  2 ∣ p+1 ∧ ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → r ∈ ({3} : Finset ℕ)

theorem leaf_form {p : ℕ} (hp : IsLeaf p) :
    p+1 = 2^(p+1).factorization 2 * 3^(p+1).factorization 3 := by
  have hm : p+1 ≠ 0 := by omega
  set c := ordCompl[2] (p+1) with hc
  have he : 2^(p+1).factorization 2 * c = p+1 := Nat.ordProj_mul_ordCompl_eq_self (p+1) 2
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0, mul_zero] at he; omega
  have hcq : c = 3 ^ c.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd hc0
    intro d hd hdc
    have hd2 : d ≠ 2 := by
      rintro rfl
      exact Nat.not_dvd_ordCompl Nat.prime_two hm hdc
    exact Finset.mem_singleton.mp (hp.2 d hd hd2 (hdc.trans (Dvd.intro_left _ he)))
  obtain ⟨n, hn⟩ : ∃ n, c = 3^n := ⟨_, hcq⟩
  have h3 : (p+1).factorization 3 = n := by
    rw [← he, hn, Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_pow,
      Nat.factorization_pow, Nat.prime_two.factorization, Nat.prime_three.factorization]
    simp
  rw [h3, ← hn, he]

theorem fiber_double {p p' : ℕ} (hp : IsLeaf p) (hp' : IsLeaf p')
    (hv : (p+1).factorization 3 = (p'+1).factorization 3) (hlt : p < p') : 2*p+1 ≤ p' := by
  have e := leaf_form hp
  have e' := leaf_form hp'
  rw [hv] at e
  set Q := 3 ^ (p'+1).factorization 3
  set h := (p+1).factorization 2
  set h' := (p'+1).factorization 2
  have hQ : 0 < Q := pow_pos (by norm_num) _
  have hhh : h < h' := by
    by_contra hge
    rw [not_lt] at hge
    have h1 := Nat.mul_le_mul_right Q (Nat.pow_le_pow_right (by norm_num : 0 < 2) hge)
    omega
  have h2 := Nat.mul_le_mul_right Q (Nat.pow_le_pow_right (by norm_num : 0 < 2) hhh)
  have h3 : 2*(p+1) ≤ p'+1 := by
    calc 2*(p+1) = 2^(h+1) * Q := by rw [e, pow_succ]; ring
      _ ≤ 2^h' * Q := h2
      _ = p'+1 := e'.symm
  omega

end Graham

end TernaryStructure

open scoped BigOperators

namespace TernaryPaths

open TernarySupport

structure Support (X : Finset ℕ) : Prop where
  prime : ∀ r ∈ X, r.Prime ∧ 3 < r
  closed : ∀ r ∈ X, ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 3 → t ∣ r+1 → t ∈ X ∧ ¬ t*t ∣ r+1
  unique : ∀ t ∈ X, ∀ r ∈ X, ∀ u ∈ X, t ∣ r+1 → t ∣ u+1 → r = u

def odd3 (n : ℕ) : Finset ℕ := n.primeFactors.filter (fun t => t ≠ 2 ∧ t ≠ 3)

theorem mem_odd3 {n t : ℕ} : t ∈ odd3 n ↔ t.Prime ∧ t ∣ n ∧ n ≠ 0 ∧ t ≠ 2 ∧ t ≠ 3 := by
  simp [odd3, Nat.mem_primeFactors, and_assoc]

def bigChild (p : ℕ) : ℕ := (odd3 (p+1)).sup id

theorem le_bigChild {p t : ℕ} (ht : t ∈ odd3 (p+1)) : t ≤ bigChild p :=
  Finset.le_sup (f := id) ht

theorem bigChild_mem {p : ℕ} (h : bigChild p ≠ 0) : bigChild p ∈ odd3 (p+1) := by
  have hne : (odd3 (p+1)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    exact h (by simp [bigChild, he])
  obtain ⟨t, ht, he⟩ := Finset.exists_mem_eq_sup _ hne id
  rw [bigChild, he]
  exact ht

theorem odd3_eq_empty {p : ℕ} (h : bigChild p = 0) : odd3 (p+1) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro t ht
  have h1 := le_bigChild ht
  have h2 := (mem_odd3.mp ht).1.two_le
  omega

theorem shift_split {n : ℕ} (hn : n ≠ 0) :
    n = 2^n.factorization 2 * 3^n.factorization 3 * ∏ t ∈ odd3 n, t^n.factorization t := by
  classical
  have hself : (∏ t ∈ n.primeFactors, t^n.factorization t) = n :=
    Nat.prod_factorization_pow_eq_self hn
  rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun t => t ≠ 2 ∧ t ≠ 3)] at hself
  have hsmall : (∏ t ∈ n.primeFactors.filter (fun t => ¬ (t ≠ 2 ∧ t ≠ 3)), t^n.factorization t) =
      ∏ t ∈ ({2, 3} : Finset ℕ), t^n.factorization t := by
    apply Finset.prod_subset
    · intro t ht
      have := (Finset.mem_filter.mp ht).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    · intro t ht hnot
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      have hprime : t.Prime := by rcases ht with rfl | rfl <;> norm_num
      have hnd : ¬ t ∣ n := fun hd => hnot (Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hprime, hd, hn⟩, by omega⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero]
  have hpair : ∏ t ∈ ({2, 3} : Finset ℕ), t^n.factorization t =
      2^n.factorization 2 * 3^n.factorization 3 := by
    rw [Finset.prod_pair (by decide)]
  rw [hsmall, hpair] at hself
  change (∏ t ∈ odd3 n, t^n.factorization t) * (2^n.factorization 2 * 3^n.factorization 3) = n
    at hself
  rw [mul_comm] at hself
  exact hself.symm

section Support

variable {X : Finset ℕ}

theorem shift_eq (c : Support X) {q : ℕ} (hq : q ∈ X) :
    q+1 = 2^(q+1).factorization 2 * 3^(q+1).factorization 3 * ∏ t ∈ odd3 (q+1), t := by
  have h := shift_split (n := q+1) (by omega)
  have hprod : (∏ t ∈ odd3 (q+1), t^(q+1).factorization t) = ∏ t ∈ odd3 (q+1), t := by
    refine Finset.prod_congr rfl (fun t ht => ?_)
    obtain ⟨htp, htd, -, ht2, ht3⟩ := mem_odd3.mp ht
    have hsq := (c.closed q hq t htp ht2 ht3 htd).2
    have hpos := htp.factorization_pos_of_dvd (by omega) htd
    have hlt : ¬ 2 ≤ (q+1).factorization t := fun h2 =>
      hsq (by simpa only [pow_two] using (htp.pow_dvd_iff_le_factorization (by omega)).mpr h2)
    rw [show (q+1).factorization t = 1 by omega, pow_one]
  rw [hprod] at h
  exact h

theorem bigChild_closed (c : Support X) {q : ℕ} (hq : q ∈ X) (h : bigChild q ≠ 0) :
    bigChild q ∈ X ∧ 2 * bigChild q ≤ q+1 := by
  obtain ⟨hp, hd, -, h2, h3⟩ := mem_odd3.mp (bigChild_mem h)
  exact ⟨(c.closed q hq _ hp h2 h3 hd).1,
    two_mul_le_succ hp h2 (c.prime q hq).1 (by have := (c.prime q hq).2; omega) hd⟩

theorem bigChild_inj (c : Support X) {q q' : ℕ} (hq : q ∈ X) (hq' : q' ∈ X)
    (h0 : bigChild q ≠ 0) (he : bigChild q = bigChild q') : q = q' := by
  have hd := (mem_odd3.mp (bigChild_mem h0)).2.1
  have hd' : bigChild q ∣ q'+1 := by
    rw [he]; exact (mem_odd3.mp (bigChild_mem (he ▸ h0))).2.1
  exact c.unique _ (bigChild_closed c hq h0).1 q hq q' hq' hd hd'

theorem parent_shape (c : Support X) {y : ℕ} (hy : y ∈ X) (h0 : bigChild y ≠ 0) :
    ∃ m : ℕ, y+1 = 2 * bigChild y * m ∧ (y+1).factorization 3 = m.factorization 3 ∧
      ∀ t ∈ odd3 m, t ∈ X ∧ t < bigChild y := by
  set r := bigChild y with hr
  obtain ⟨hrp, hrd, -, hr2, hr3⟩ := mem_odd3.mp (bigChild_mem h0)
  have hyo := c.prime y hy
  have h2 : 2 ∣ y+1 := even_iff_two_dvd.mp ((hyo.1.odd_of_ne_two (by omega)).add_one)
  have hcop : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hrp).mpr (Ne.symm hr2)
  obtain ⟨m, hm⟩ := hcop.mul_dvd_of_dvd_of_dvd h2 hrd
  have hm0 : m ≠ 0 := by rintro rfl; omega
  refine ⟨m, hm, ?_, ?_⟩
  · rw [hm, Nat.factorization_mul (by positivity) hm0, Nat.factorization_mul (by norm_num) hrp.ne_zero,
      Nat.prime_two.factorization, hrp.factorization]
    simp [Ne.symm hr3]
  · intro t ht
    obtain ⟨htp, htd, -, ht2, ht3⟩ := mem_odd3.mp ht
    have hty : t ∣ y+1 := htd.trans ⟨2 * r, by rw [hm]; ring⟩
    have htX := c.closed y hy t htp ht2 ht3 hty
    have hle : t ≤ r := le_bigChild (mem_odd3.mpr ⟨htp, hty, by omega, ht2, ht3⟩)
    refine ⟨htX.1, lt_of_le_of_ne hle (fun htr => htX.2 ?_)⟩
    rw [htr] at htd ⊢
    obtain ⟨m', hm'⟩ := htd
    exact ⟨2 * m', by rw [hm, hm']; ring⟩

end Support

noncomputable def mass (X : Finset ℕ) (r : ℕ) : ℚ :=
  if h : ∃ y ∈ X, bigChild y = r ∧ r < y then
    (1 + r * mass X h.choose) / (r + 1)
  else 1 / (r + 1)
termination_by X.sup id + 1 - r
decreasing_by
  obtain ⟨hy, -, _hlt⟩ := h.choose_spec
  have := Finset.le_sup (f := id) hy
  simp only [id] at this
  omega

theorem mass_le_of_parents {X : Finset ℕ} {r : ℕ} {M : ℚ} (hM : 0 ≤ M)
    (h : ∀ y ∈ X, bigChild y = r → r < y → mass X y ≤ M) :
    mass X r ≤ (1 + r * M) / ((r:ℚ) + 1) := by
  rw [mass]
  split_ifs with hex
  · obtain ⟨hy, hb, hlt⟩ := hex.choose_spec
    gcongr
    exact h _ hy hb hlt
  · gcongr
    linarith [mul_nonneg (Nat.cast_nonneg r) hM]

theorem mass_ge (X : Finset ℕ) (r : ℕ) : 1 / ((r:ℚ) + 1) ≤ mass X r := by
  induction r using mass.induct X with
  | case1 r h ih =>
    rw [mass, dif_pos h]
    have hm : 0 ≤ mass X h.choose := le_trans (by positivity) ih
    gcongr
    linarith [mul_nonneg (Nat.cast_nonneg r) hm]
  | case2 r h => rw [mass, dif_neg h]

section Support

variable {X : Finset ℕ}

theorem mass_le_two (c : Support X) (r : ℕ) (hr : 1 ≤ r) : mass X r ≤ 2 / ((r:ℚ) + 1) := by
  induction r using mass.induct X with
  | case1 r h ih =>
    obtain ⟨hy, hb, -⟩ := h.choose_spec
    have h0 : bigChild h.choose ≠ 0 := by omega
    have h2 := (bigChild_closed c hy h0).2
    rw [hb] at h2
    have ihy := ih (by omega)
    rw [mass, dif_pos h]
    have hy1 : (2:ℚ) * r ≤ (h.choose : ℚ) + 1 := by exact_mod_cast h2
    have hm : (r:ℚ) * mass X h.choose ≤ 1 := by
      calc (r:ℚ) * mass X h.choose ≤ r * (2 / ((h.choose : ℚ) + 1)) :=
            mul_le_mul_of_nonneg_left ihy (by positivity)
        _ = 2 * r / ((h.choose : ℚ) + 1) := by ring
        _ ≤ 1 := by rw [div_le_one (by positivity)]; exact hy1
    gcongr
    linarith
  | case2 r h =>
    rw [mass, dif_neg h]
    gcongr
    norm_num

theorem mass_lt_one (c : Support X) {r : ℕ} (hr : 2 ≤ r) : mass X r < 1 := by
  have h := mass_le_two c r (by omega)
  have hr' : (2:ℚ) ≤ r := by exact_mod_cast hr
  have : 2 / ((r:ℚ) + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
  linarith

theorem mass_parent (c : Support X) {y : ℕ} (hy : y ∈ X) (h0 : bigChild y ≠ 0) :
    mass X (bigChild y) = (1 + (bigChild y : ℚ) * mass X y) / ((bigChild y : ℚ) + 1) := by
  have hex : ∃ y' ∈ X, bigChild y' = bigChild y ∧ bigChild y < y' := by
    refine ⟨y, hy, rfl, ?_⟩
    have := (bigChild_closed c hy h0).2
    have := (mem_odd3.mp (bigChild_mem h0)).1.two_le
    omega
  conv_lhs => rw [mass, dif_pos hex]
  obtain ⟨hy', hb', -⟩ := hex.choose_spec
  rw [bigChild_inj c hy' hy (by rw [hb']; exact h0) hb']

theorem prod_le_bottoms (c : Support X) {R : Finset ℕ} (hR : R ⊆ X) :
    ∏ p ∈ R, (1 + 1/(p:ℚ)) ≤ ∏ q ∈ R.filter (fun q => bigChild q ∉ R), 1/(1 - mass X q) := by
  have hne {p : ℕ} (hg : bigChild p ∈ R) : bigChild p ≠ 0 := fun h => by
    rw [h] at hg; have := (c.prime 0 (hR hg)).2; omega
  apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1.path_bound bigChild (fun q => 1/(1 - mass X q))
    R.card R rfl
  · intro p hp
    exact (c.prime p (hR hp)).1.pos
  · intro p hp hg
    have := (bigChild_closed c (hR hp) (hne hg)).2
    have := (c.prime _ (hR hg)).2
    omega
  · intro p hp p' hp' hg he
    exact bigChild_inj c (hR hp) (hR hp') (hne hg) he
  · intro p hp
    have hp3 := (c.prime p (hR hp)).2
    have hlo := mass_ge X p
    have hhi := mass_lt_one c (r := p) (by omega)
    have hp0 : (0:ℚ) < p := by exact_mod_cast (show 0 < p by omega)
    show 1 + 1/(p:ℚ) ≤ 1/(1 - mass X p)
    rw [le_div_iff₀ (by linarith)]
    calc (1 + 1/(p:ℚ)) * (1 - mass X p) ≤ (1 + 1/(p:ℚ)) * (1 - 1/((p:ℚ)+1)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 := by field_simp; ring
  · intro p hp hg
    have h0 := hne hg
    have hhi := mass_lt_one c (r := p) (by have := (c.prime p (hR hp)).2; omega)
    have hc := (mem_odd3.mp (bigChild_mem h0)).1.two_le
    show (1 + 1/((bigChild p : ℕ) : ℚ)) * (1/(1 - mass X p)) ≤ 1/(1 - mass X (bigChild p))
    rw [mass_parent c (hR hp) h0]
    set C : ℚ := (bigChild p : ℚ) with hC
    have hC2 : (2:ℚ) ≤ C := by rw [hC]; exact_mod_cast hc
    have h1 : (0:ℚ) < 1 - mass X p := by linarith
    have e : 1 - (1 + C * mass X p) / (C + 1) = C * (1 - mass X p) / (C + 1) := by
      field_simp; ring
    rw [e]
    apply le_of_eq
    field_simp

def above (X : Finset ℕ) (n : ℕ) : Finset ℕ := X.filter (fun r => n < r)

def bottoms (X : Finset ℕ) (n : ℕ) : Finset ℕ :=
  (above X n).filter (fun q => bigChild q ∉ above X n)

theorem weight_split (X : Finset ℕ) (n : ℕ) :
    weight X = weight (X.filter (· ≤ n)) * ∏ p ∈ above X n, (1 + 1/(p:ℚ)) := by
  rw [weight, weight, above, ← Finset.prod_filter_mul_prod_filter_not X (fun r => r ≤ n)]
  congr 1
  rw [Finset.filter_congr (fun x _ => not_le)]

theorem sharp_envelope (c : Support X) (n : ℕ) :
    weight X ≤ weight (X.filter (· ≤ n)) * ∏ q ∈ bottoms X n, 1/(1 - mass X q) := by
  rw [weight_split X n]
  exact mul_le_mul_of_nonneg_left (prod_le_bottoms c (Finset.filter_subset _ _))
    (Finset.prod_nonneg (fun p _ => by positivity))

theorem mem_bottoms {X : Finset ℕ} {n q : ℕ} (h : q ∈ bottoms X n) :
    q ∈ X ∧ n < q ∧ bigChild q ∉ above X n := by
  obtain ⟨ha, hb⟩ := Finset.mem_filter.mp h
  obtain ⟨hx, hn⟩ := Finset.mem_filter.mp ha
  exact ⟨hx, hn, hb⟩

theorem mass_nonneg (X : Finset ℕ) (r : ℕ) : 0 ≤ mass X r :=
  le_trans (by positivity) (mass_ge X r)

theorem bottom_attach (c : Support X) {n q : ℕ} (hq : q ∈ bottoms X n) (h0 : bigChild q ≠ 0) :
    bigChild q ∈ odd3 (q+1) ∧ (∀ t ∈ odd3 (q+1), t ≤ bigChild q) ∧
      odd3 (q+1) ⊆ tops (X.filter (· ≤ n)) ∧
      q+1 = 2^(q+1).factorization 2 * 3^(q+1).factorization 3 * ∏ t ∈ odd3 (q+1), t := by
  obtain ⟨hqX, hnq, hb⟩ := mem_bottoms hq
  have hbn : bigChild q ≤ n := by
    by_contra h
    exact hb (Finset.mem_filter.mpr ⟨(bigChild_closed c hqX h0).1, by omega⟩)
  refine ⟨bigChild_mem h0, fun t ht => le_bigChild ht, fun t ht => ?_, shift_eq c hqX⟩
  obtain ⟨htp, htd, -, ht2, ht3⟩ := mem_odd3.mp ht
  have htX := (c.closed q hqX t htp ht2 ht3 htd).1
  have htn : t ≤ n := (le_bigChild ht).trans hbn
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨htX, htn⟩, fun u hu hdu => ?_⟩
  obtain ⟨huX, hun⟩ := Finset.mem_filter.mp hu
  have := c.unique t htX q hqX u huX htd hdu
  omega

theorem attach_sum_le (c : Support X) (n : ℕ) {f M : ℕ → ℚ} (hM : ∀ t, 0 ≤ M t)
    (h : ∀ q ∈ bottoms X n, bigChild q ≠ 0 → f q ≤ M (bigChild q)) :
    ∑ q ∈ (bottoms X n).filter (fun q => bigChild q ≠ 0), f q ≤
      ∑ t ∈ tops (X.filter (· ≤ n)), M t := by
  classical
  set A := (bottoms X n).filter (fun q => bigChild q ≠ 0)
  have hA {q} (hq : q ∈ A) := Finset.mem_filter.mp hq
  calc ∑ q ∈ A, f q ≤ ∑ q ∈ A, M (bigChild q) :=
        Finset.sum_le_sum (fun q hq => h q (hA hq).1 (hA hq).2)
    _ = ∑ t ∈ A.image bigChild, M t := by
        rw [Finset.sum_image (fun q hq q' hq' he => bigChild_inj c
          (mem_bottoms (hA hq).1).1 (mem_bottoms (hA hq').1).1 (hA hq).2 he)]
    _ ≤ ∑ t ∈ tops (X.filter (· ≤ n)), M t := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro t ht
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
          have hat := bottom_attach c (hA hq).1 (hA hq).2
          exact hat.2.2.1 hat.1
        · exact fun t _ _ => hM t

end Support

theorem one_sub_sum_le_prod {S : Finset ℕ} {φ : ℕ → ℚ} (h0 : ∀ s ∈ S, 0 ≤ φ s)
    (h1 : ∀ s ∈ S, φ s ≤ 1) : 1 - ∑ s ∈ S, φ s ≤ ∏ s ∈ S, (1 - φ s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hS := ih (fun s hs => h0 s (Finset.mem_insert_of_mem hs))
      (fun s hs => h1 s (Finset.mem_insert_of_mem hs))
    have ha0 := h0 a (Finset.mem_insert_self a S)
    have ha1 := h1 a (Finset.mem_insert_self a S)
    have hsum : 0 ≤ ∑ s ∈ S, φ s :=
      Finset.sum_nonneg (fun s hs => h0 s (Finset.mem_insert_of_mem hs))
    nlinarith [mul_le_mul_of_nonneg_left hS (by linarith : 0 ≤ 1 - φ a), mul_nonneg ha0 hsum]

theorem prod_inv_mul_le {S : Finset ℕ} {φ : ℕ → ℚ} (h0 : ∀ s ∈ S, 0 ≤ φ s)
    (hlt : ∑ s ∈ S, φ s < 1) : (∏ s ∈ S, 1/(1 - φ s)) * (1 - ∑ s ∈ S, φ s) ≤ 1 := by
  have h1 : ∀ s ∈ S, φ s < 1 := fun s hs =>
    (Finset.single_le_sum h0 hs).trans_lt hlt
  have hP := one_sub_sum_le_prod h0 (fun s hs => (h1 s hs).le)
  have hpos : 0 < ∏ s ∈ S, (1 - φ s) := Finset.prod_pos (fun s hs => by linarith [h1 s hs])
  rw [Finset.prod_div_distrib, Finset.prod_const_one, div_mul_eq_mul_div, one_mul,
    div_le_one hpos]
  exact hP

section Support

variable {X : Finset ℕ}

theorem sharp_additive (c : Support X) (n : ℕ) (hlt : ∑ q ∈ bottoms X n, mass X q < 1) :
    weight X * (1 - ∑ q ∈ bottoms X n, mass X q) ≤ weight (X.filter (· ≤ n)) := by
  have hK : 0 ≤ weight (X.filter (· ≤ n)) := Finset.prod_nonneg (fun p _ => by positivity)
  calc weight X * (1 - ∑ q ∈ bottoms X n, mass X q)
      ≤ (weight (X.filter (· ≤ n)) * ∏ q ∈ bottoms X n, 1/(1 - mass X q)) *
          (1 - ∑ q ∈ bottoms X n, mass X q) :=
        mul_le_mul_of_nonneg_right (sharp_envelope c n) (by linarith)
    _ = weight (X.filter (· ≤ n)) * ((∏ q ∈ bottoms X n, 1/(1 - mass X q)) *
          (1 - ∑ q ∈ bottoms X n, mass X q)) := by ring
    _ ≤ weight (X.filter (· ≤ n)) * 1 :=
        mul_le_mul_of_nonneg_left (prod_inv_mul_le (fun q _ => mass_nonneg X q) hlt) hK
    _ = _ := mul_one _

theorem sharp_split (c : Support X) (n : ℕ)
    (hA : ∑ q ∈ (bottoms X n).filter (fun q => bigChild q ≠ 0), mass X q < 1)
    (hL : ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q < 1) :
    weight X * (1 - ∑ q ∈ (bottoms X n).filter (fun q => bigChild q ≠ 0), mass X q) *
      (1 - ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q) ≤
      weight (X.filter (· ≤ n)) := by
  set A := (bottoms X n).filter (fun q => bigChild q ≠ 0)
  set L := (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0)
  have h0 : ∀ q ∈ bottoms X n, 0 ≤ mass X q := fun q _ => mass_nonneg X q
  have hPA := prod_inv_mul_le (S := A) (fun q hq => h0 q (Finset.mem_filter.mp hq).1) hA
  have hPL := prod_inv_mul_le (S := L) (fun q hq => h0 q (Finset.mem_filter.mp hq).1) hL
  have hsplit : (∏ q ∈ A, 1/(1 - mass X q)) * (∏ q ∈ L, 1/(1 - mass X q)) =
      ∏ q ∈ bottoms X n, 1/(1 - mass X q) :=
    Finset.prod_filter_mul_prod_filter_not _ _ _
  have hK : 0 ≤ weight (X.filter (· ≤ n)) := Finset.prod_nonneg (fun p _ => by positivity)
  have hA1 : 0 ≤ 1 - ∑ q ∈ A, mass X q := by linarith
  have hL1 : 0 ≤ 1 - ∑ q ∈ L, mass X q := by linarith
  have hPA0 : 0 ≤ ∏ q ∈ A, 1/(1 - mass X q) := Finset.prod_nonneg (fun q hq => by
    have := (Finset.single_le_sum (fun q hq => h0 q (Finset.mem_filter.mp hq).1) hq).trans_lt hA
    exact div_nonneg zero_le_one (by linarith))
  have hPL0 : 0 ≤ ∏ q ∈ L, 1/(1 - mass X q) := Finset.prod_nonneg (fun q hq => by
    have := (Finset.single_le_sum (fun q hq => h0 q (Finset.mem_filter.mp hq).1) hq).trans_lt hL
    exact div_nonneg zero_le_one (by linarith))
  calc weight X * (1 - ∑ q ∈ A, mass X q) * (1 - ∑ q ∈ L, mass X q)
      ≤ weight (X.filter (· ≤ n)) * ((∏ q ∈ A, 1/(1 - mass X q)) * (∏ q ∈ L, 1/(1 - mass X q))) *
          (1 - ∑ q ∈ A, mass X q) * (1 - ∑ q ∈ L, mass X q) := by
        rw [hsplit]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sharp_envelope c n) hA1) hL1
    _ = weight (X.filter (· ≤ n)) * (((∏ q ∈ A, 1/(1 - mass X q)) * (1 - ∑ q ∈ A, mass X q)) *
          ((∏ q ∈ L, 1/(1 - mass X q)) * (1 - ∑ q ∈ L, mass X q))) := by ring
    _ ≤ weight (X.filter (· ≤ n)) * (1 * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hPA hPL (mul_nonneg hPL0 hL1) zero_le_one) hK
    _ = _ := by ring

end Support

theorem geom_tail : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → (∀ q ∈ Q, a ≤ q) →
    (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 2*q+1 ≤ q') →
    ∑ q ∈ Q, 2/((q:ℚ)+1) ≤ 4/((a:ℚ)+1) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ _ _
    rw [Finset.card_eq_zero.mp hQ, Finset.sum_empty]
    positivity
  | succ n ih =>
    intro Q a hcard hge hdbl
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqQ, hqmin⟩ : ∃ q ∈ Q, ∀ p ∈ Q, q ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have ih' := ih (Q.erase q) (2*q+1) (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl)
      (fun x hx => hdbl q hqQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hdbl x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have haq : (a:ℚ) ≤ q := by exact_mod_cast hge q hqQ
    rw [← Finset.add_sum_erase Q _ hqQ]
    have e : 4/(((2*q+1 : ℕ) : ℚ)+1) = 2/((q:ℚ)+1) := by push_cast; field_simp; ring
    rw [e] at ih'
    calc 2/((q:ℚ)+1) + ∑ x ∈ Q.erase q, 2/((x:ℚ)+1) ≤ 2/((q:ℚ)+1) + 2/((q:ℚ)+1) := by linarith
      _ = 4/((q:ℚ)+1) := by ring
      _ ≤ 4/((a:ℚ)+1) := by gcongr

theorem card_image_le (F : Finset ℕ) (v : ℕ → ℕ) : (F.image v).card ≤ ∑ p ∈ F, v p + 1 := by
  classical
  set J := F.image v
  have hpos : (J.filter (fun j => j ≠ 0)).card ≤ ∑ p ∈ F, v p := calc
    (J.filter (fun j => j ≠ 0)).card = ∑ j ∈ J.filter (fun j => j ≠ 0), 1 :=
        Finset.card_eq_sum_ones _
    _ ≤ ∑ j ∈ J.filter (fun j => j ≠ 0), j :=
        Finset.sum_le_sum (fun j hj => by have := (Finset.mem_filter.mp hj).2; omega)
    _ ≤ ∑ j ∈ J, j := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ ∑ j ∈ J, ∑ p ∈ F.filter (fun p => v p = j), v p := Finset.sum_le_sum (fun j hj => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨hp, rfl⟩))
    _ = ∑ p ∈ F, v p := Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem v hp) v
  have hzero : (J.filter (fun j => ¬ j ≠ 0)).card ≤ 1 :=
    Finset.card_le_one.mpr (fun a ha b hb => by
      have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega)
  have := Finset.card_filter_add_card_filter_not (s := J) (fun j => j ≠ 0)
  omega

section Support

variable {X : Finset ℕ}

theorem leaf_mass_le (c : Support X) {N m : ℕ} {F : Finset ℕ} (hF : F ⊆ X)
    (hleaf : ∀ q ∈ F, bigChild q = 0) (hN : ∀ q ∈ F, N < q)
    (hsum : ∑ q ∈ F, (q+1).factorization 3 ≤ m) :
    ∑ q ∈ F, mass X q ≤ 4 * ((m:ℚ)+1) / ((N:ℚ)+2) := by
  classical
  let v : ℕ → ℕ := fun q => (q+1).factorization 3
  let J := F.image v
  have hform (q) (hq : q ∈ F) : TernaryStructure.IsLeaf q := by
    have hqX := c.prime q (hF hq)
    refine ⟨even_iff_two_dvd.mp ((hqX.1.odd_of_ne_two (by omega)).add_one), fun r hr hr2 hd => ?_⟩
    by_contra h3
    have hmem : r ∈ odd3 (q+1) :=
      mem_odd3.mpr ⟨hr, hd, by omega, hr2, fun h => h3 (Finset.mem_singleton.mpr h)⟩
    rw [odd3_eq_empty (hleaf q hq)] at hmem
    exact absurd hmem (Finset.notMem_empty r)
  have hfib : ∀ j ∈ J, ∑ q ∈ F.filter (fun q => v q = j), 2/((q:ℚ)+1) ≤ 4/((N:ℚ)+2) := by
    intro j _
    set G := F.filter (fun q => v q = j)
    have hG (q) (hq : q ∈ G) := Finset.mem_filter.mp hq
    have h := geom_tail G.card G (N+1) rfl (fun q hq => hN q (hG q hq).1)
      (fun q hq q' hq' hlt => TernaryStructure.fiber_double (hform q (hG q hq).1)
        (hform q' (hG q' hq').1) ((hG q hq).2.trans (hG q' hq').2.symm) hlt)
    have e : 4/(((N+1:ℕ):ℚ)+1) = 4/((N:ℚ)+2) := by push_cast; ring
    rwa [e] at h
  have hJ : (J.card : ℚ) ≤ (m:ℚ)+1 := by
    have h1 : J.card ≤ ∑ p ∈ F, v p + 1 := card_image_le F v
    have h2 : ∑ p ∈ F, v p ≤ m := hsum
    exact_mod_cast (show J.card ≤ m+1 by omega)
  calc ∑ q ∈ F, mass X q ≤ ∑ q ∈ F, 2/((q:ℚ)+1) :=
        Finset.sum_le_sum (fun q hq => mass_le_two c q (by have := (c.prime q (hF hq)).2; omega))
    _ = ∑ j ∈ J, ∑ q ∈ F.filter (fun q => v q = j), 2/((q:ℚ)+1) :=
        (Finset.sum_fiberwise_of_maps_to (fun q hq => Finset.mem_image_of_mem v hq) _).symm
    _ ≤ ∑ j ∈ J, 4/((N:ℚ)+2) := Finset.sum_le_sum hfib
    _ = (J.card : ℚ) * (4/((N:ℚ)+2)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((m:ℚ)+1) * (4/((N:ℚ)+2)) := mul_le_mul_of_nonneg_right hJ (by positivity)
    _ = 4 * ((m:ℚ)+1) / ((N:ℚ)+2) := by ring

end Support

def cdiv (a b : ℕ) : ℕ := (a + b - 1) / b

theorem le_cdiv {a b : ℕ} (hb : 0 < b) : (a:ℚ) / b ≤ cdiv a b := by
  have h : a ≤ b * cdiv a b := by
    unfold cdiv
    have e := Nat.div_add_mod (a + b - 1) b
    have hm := Nat.mod_lt (a + b - 1) hb
    set q := (a + b - 1) / b
    set t := b * q
    omega
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have : (a:ℚ) ≤ (b:ℚ) * (cdiv a b : ℚ) := by exact_mod_cast h
  linarith

def scan (P L r : ℕ) (keep : ℕ → Bool) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, acc => max acc (cdiv P ((L+1)*r))
  | n+1, acc =>
    if cdiv P (r*(L-n)) ≤ acc then acc
    else scan P L r keep f n (if keep (2*r*(L-n)-1) then max acc (f (2*r*(L-n)-1)) else acc)

def pathMass (P L : ℕ) (keep : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, r => cdiv (2*P) (r+1)
  | d+1, r => cdiv (P + r * scan P L r keep (pathMass P L keep d) L 0) (r+1)

section Support

variable {X : Finset ℕ}

theorem scan_spec (c : Support X) {P L r : ℕ} {keep : ℕ → Bool} {f : ℕ → ℕ}
    (hkeep : ∀ y ∈ X, keep y = true) {y m : ℕ} (hy : y ∈ X) (hym : y + 1 = 2 * r * m)
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hf : (P:ℚ) * mass X y ≤ f y) :
    ∀ n (acc : ℕ), n ≤ L → (L - n < m ∨ (P:ℚ) * mass X y ≤ acc) →
      (P:ℚ) * mass X y ≤ scan P L r keep f n acc := by
  have hG : ∀ k, 1 ≤ k → k ≤ m → (P:ℚ) * mass X y ≤ cdiv P (r*k) := by
    intro k hk hkm
    have h2 := mass_le_two c y (by have := (c.prime y hy).2; omega)
    have hy1 : (y:ℚ) + 1 = 2 * r * m := by exact_mod_cast hym
    have hrk : (0:ℚ) < r * k := by exact_mod_cast (show 0 < r * k by positivity)
    have hkm' : (r:ℚ) * k ≤ r * m := by exact_mod_cast Nat.mul_le_mul_left r hkm
    calc (P:ℚ) * mass X y ≤ P * (2 / ((y:ℚ) + 1)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = P / (r * m) := by rw [hy1]; field_simp
      _ ≤ P / (r * k) := div_le_div_of_nonneg_left (by positivity) hrk hkm'
      _ = ((P:ℕ):ℚ) / ((r*k : ℕ):ℚ) := by push_cast; ring
      _ ≤ cdiv P (r*k) := le_cdiv (by exact_mod_cast hrk)
  intro n
  induction n with
  | zero =>
    intro acc _ h
    unfold scan
    rcases h with h | h
    · have := hG (L+1) (by omega) (by omega)
      rw [mul_comm r] at this
      exact this.trans (by exact_mod_cast le_max_right _ _)
    · exact h.trans (by exact_mod_cast le_max_left _ _)
  | succ n ih =>
    intro acc hn h
    unfold scan
    by_cases h1 : cdiv P (r*(L-n)) ≤ acc
    · rw [if_pos h1]
      rcases h with h | h
      · exact (hG (L-n) (by omega) (by omega)).trans (by exact_mod_cast h1)
      · exact h
    · rw [if_neg h1]
      have hacc : acc ≤ (if keep (2*r*(L-n)-1) then max acc (f (2*r*(L-n)-1)) else acc) := by
        split
        · exact le_max_left _ _
        · exact le_rfl
      apply ih _ (by omega)
      rcases lt_trichotomy (L-n) m with hlt | heq | hgt
      · exact Or.inl hlt
      · right
        have hyk : 2*r*(L-n)-1 = y := by rw [heq]; omega
        rw [hyk, hkeep y hy, if_pos rfl]
        exact hf.trans (by exact_mod_cast le_max_right _ _)
      · right
        rcases h with h | h
        · omega
        · exact h.trans (by exact_mod_cast hacc)

theorem mass_le_pathMass (c : Support X) {P L : ℕ} {keep : ℕ → Bool}
    (hkeep : ∀ y ∈ X, keep y = true) :
    ∀ d r, 1 ≤ r → (P:ℚ) * mass X r ≤ pathMass P L keep d r := by
  intro d
  induction d with
  | zero =>
    intro r hr
    rw [pathMass]
    calc (P:ℚ) * mass X r ≤ P * (2 / ((r:ℚ) + 1)) :=
          mul_le_mul_of_nonneg_left (mass_le_two c r hr) (by positivity)
      _ = ((2*P : ℕ):ℚ) / ((r+1 : ℕ):ℚ) := by push_cast; ring
      _ ≤ cdiv (2*P) (r+1) := le_cdiv (by omega)
  | succ d ih =>
    intro r hr
    rw [pathMass]
    set S := scan P L r keep (pathMass P L keep d) L 0
    have hS : ∀ y ∈ X, bigChild y = r → r < y → (P:ℚ) * mass X y ≤ S := by
      intro y hy hb _
      have h0 : bigChild y ≠ 0 := by omega
      obtain ⟨m, hym, -, -⟩ := parent_shape c hy h0
      rw [hb] at hym
      have hm : 1 ≤ m := Nat.pos_of_ne_zero (by rintro rfl; simp at hym)
      exact scan_spec c hkeep hy hym hm hr (ih y (by omega)) L 0 le_rfl (Or.inl (by omega))
    rcases Nat.eq_zero_or_pos P with hP | hP
    · subst hP
      simp
    · have hP' : (0:ℚ) < P := by exact_mod_cast hP
      have hM := mass_le_of_parents (X := X) (r := r) (M := (S:ℚ) / P) (by positivity)
        (fun y hy hb hlt => by
          rw [le_div_iff₀ hP']
          linarith [hS y hy hb hlt])
      calc (P:ℚ) * mass X r ≤ P * ((1 + r * ((S:ℚ) / P)) / ((r:ℚ) + 1)) :=
            mul_le_mul_of_nonneg_left hM (by positivity)
        _ = ((P + r * S : ℕ):ℚ) / ((r+1 : ℕ):ℚ) := by push_cast; field_simp
        _ ≤ cdiv (P + r * S) (r+1) := le_cdiv (by omega)

end Support

section Support

variable {X : Finset ℕ}

theorem refute_additive (c : Support X) {B n : ℕ} {W M : ℚ}
    (hwin : (B:ℚ) * W < ((B:ℚ)+1) * weight X)
    (hM : ∑ q ∈ bottoms X n, mass X q ≤ M) (hM1 : M < 1)
    (hK : ((B:ℚ)+1) * weight (X.filter (· ≤ n)) ≤ (B:ℚ) * W * (1 - M)) : False := by
  have hs := sharp_additive c n (hM.trans_lt hM1)
  have hX : 0 ≤ weight X := Finset.prod_nonneg (fun p _ => by positivity)
  have h1 : weight X * (1 - M) ≤ weight (X.filter (· ≤ n)) :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) hX) hs
  have hB : (0:ℚ) ≤ (B:ℚ) + 1 := by positivity
  have h2 : ((B:ℚ)+1) * weight X * (1 - M) ≤ (B:ℚ) * W * (1 - M) := by
    calc ((B:ℚ)+1) * weight X * (1 - M) = ((B:ℚ)+1) * (weight X * (1 - M)) := by ring
      _ ≤ ((B:ℚ)+1) * weight (X.filter (· ≤ n)) := mul_le_mul_of_nonneg_left h1 hB
      _ ≤ _ := hK
  have h3 : ((B:ℚ)+1) * weight X ≤ (B:ℚ) * W := le_of_mul_le_mul_right h2 (by linarith)
  linarith

theorem refute_split (c : Support X) {B n : ℕ} {W MA ML : ℚ}
    (hwin : (B:ℚ) * W < ((B:ℚ)+1) * weight X)
    (hA : ∑ q ∈ (bottoms X n).filter (fun q => bigChild q ≠ 0), mass X q ≤ MA) (hA1 : MA < 1)
    (hL : ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q ≤ ML) (hL1 : ML < 1)
    (hK : ((B:ℚ)+1) * weight (X.filter (· ≤ n)) ≤ (B:ℚ) * W * (1 - MA) * (1 - ML)) : False := by
  have hs := sharp_split c n (hA.trans_lt hA1) (hL.trans_lt hL1)
  have hX : 0 ≤ weight X := Finset.prod_nonneg (fun p _ => by positivity)
  have h1 : weight X * (1 - MA) * (1 - ML) ≤ weight (X.filter (· ≤ n)) := by
    refine le_trans ?_ hs
    apply mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hX) (by linarith) (by linarith)
    exact mul_nonneg hX (by linarith [Finset.sum_nonneg (fun q (_ : q ∈ (bottoms X n).filter
      (fun q => bigChild q ≠ 0)) => mass_nonneg X q)])
  have hB : (0:ℚ) ≤ (B:ℚ) + 1 := by positivity
  have hpos : (0:ℚ) < (1 - MA) * (1 - ML) := mul_pos (by linarith) (by linarith)
  have h2 : ((B:ℚ)+1) * weight X * ((1 - MA) * (1 - ML)) ≤ (B:ℚ) * W * ((1 - MA) * (1 - ML)) := by
    calc ((B:ℚ)+1) * weight X * ((1 - MA) * (1 - ML)) =
          ((B:ℚ)+1) * (weight X * (1 - MA) * (1 - ML)) := by ring
      _ ≤ ((B:ℚ)+1) * weight (X.filter (· ≤ n)) := mul_le_mul_of_nonneg_left h1 hB
      _ ≤ _ := by linarith [hK]
  have h3 : ((B:ℚ)+1) * weight X ≤ (B:ℚ) * W := le_of_mul_le_mul_right h2 hpos
  linarith

end Support

end TernaryPaths

namespace SharpCheck

open TernaryCheck (Cand jump)
theorem cdiv_eq (a b : ℕ) : cdiv a b = TernaryPaths.cdiv a b := rfl

theorem scan_eq (P L r : ℕ) (kp : ℕ → Bool) (f : ℕ → ℕ) :
    ∀ n acc, scan P L r kp f n acc = TernaryPaths.scan P L r kp f n acc := by
  intro n
  induction n with
  | zero => intro acc; rfl
  | succ n ih =>
    intro acc
    rw [scan, TernaryPaths.scan, ← cdiv_eq]
    split <;> simp only [ih]

theorem pathMass_eq (P L : ℕ) (kp : ℕ → Bool) :
    ∀ d r, pathMass P L kp d r = TernaryPaths.pathMass P L kp d r := by
  intro d
  induction d with
  | zero => intro r; rfl
  | succ d ih =>
    intro r
    have hf : pathMass P L kp d = TernaryPaths.pathMass P L kp d := funext ih
    rw [pathMass, TernaryPaths.pathMass, scan_eq, hf, cdiv_eq]

theorem mem_insCand {x y : Cand} : ∀ {l : List Cand}, y ∈ insCand x l ↔ y = x ∨ y ∈ l := by
  intro l
  induction l with
  | nil => simp [insCand]
  | cons z zs ih =>
    unfold insCand
    cases Nat.ble x.1 z.1 <;> simp [ih] <;> tauto

theorem mem_sortCands {y : Cand} : ∀ {l : List Cand}, y ∈ sortCands l ↔ y ∈ l := by
  intro l
  induction l with
  | nil => simp [sortCands]
  | cons z zs ih =>
    simp only [sortCands, List.foldr_cons] at ih ⊢
    rw [mem_insCand, ih, List.mem_cons]

theorem insCand_sorted (x : Cand) :
    ∀ {l : List Cand}, l.Pairwise (fun a b => a.1 ≤ b.1) →
      (insCand x l).Pairwise (fun a b => a.1 ≤ b.1) := by
  intro l
  induction l with
  | nil => intro _; simp [insCand]
  | cons y ys ih =>
    intro h
    obtain ⟨hy, hys⟩ := List.pairwise_cons.mp h
    unfold insCand
    by_cases hxy : x.1 ≤ y.1
    · rw [TernaryCheck.ble_iff.mpr hxy, cond_true]
      refine List.Pairwise.cons ?_ h
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · exact hxy.trans (hy z hz)
    · rw [TernaryCheck.ble_false hxy, cond_false]
      refine List.Pairwise.cons ?_ (ih hys)
      intro z hz
      rcases mem_insCand.mp hz with rfl | hz
      · omega
      · exact hy z hz

theorem sorted_sortCands : ∀ l : List Cand, (sortCands l).Pairwise (fun a b => a.1 ≤ b.1) := by
  intro l
  induction l with
  | nil => simp [sortCands]
  | cons z zs ih =>
    simp only [sortCands, List.foldr_cons] at ih ⊢
    exact insCand_sorted z ih

theorem bind0_ne {c : ℕ} {k : ℕ → ℕ} (h : bind0 c k ≠ 0) : c ≠ 0 ∧ k c ≠ 0 := by
  cases c with
  | zero => exact absurd rfl h
  | succ c => exact ⟨by omega, h⟩

theorem loop_spec {E : ℕ} {cut : ℕ → Bool} {rec : ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ}
    {num den sp : ℕ} {ts : List ℕ} :
    ∀ (cs : List Cand) (acc : ℕ), cs.Pairwise (fun a b => a.1 ≤ b.1) →
      loop E cut rec num den sp ts cs acc ≠ 0 → ∀ x ∈ cs,
        (∃ y ∈ cs, y.1 ≤ x.1 ∧ (E < y.1 ∨ cut (y.1 - 1) = true)) ∨
          rec (num * (x.1 + 1)) (den * x.1) (TernaryCheck.update ts x.2.1 x.1) x.1 (sp + x.2.2) ≠ 0 := by
  intro cs
  induction cs with
  | nil => intro _ _ _ x hx; simp at hx
  | cons y rest ih =>
    intro acc hs h x hx
    obtain ⟨p, g, e⟩ := y
    obtain ⟨hy, hrest⟩ := List.pairwise_cons.mp hs
    rw [loop] at h
    by_cases hc : (Nat.blt E p || cut (p - 1)) = true
    · left
      refine ⟨(p, g, e), List.mem_cons_self, ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact le_rfl
        · exact hy x hx
      · rcases Bool.or_eq_true_iff.mp hc with h1 | h1
        · exact Or.inl (TernaryCheck.blt_iff.mp h1)
        · exact Or.inr h1
    · rw [Bool.not_eq_true] at hc
      rw [hc, cond_false] at h
      obtain ⟨h1, h2⟩ := bind0_ne h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr h1
      · rcases ih _ hrest h2 x hx with ⟨z, hz, hzx, hz'⟩ | h
        · exact Or.inl ⟨z, List.mem_cons_of_mem _ hz, hzx, hz'⟩
        · exact Or.inr h

theorem findEnd_spec {C : Cfg} {num den t sp : ℕ} :
    ∀ k E0 E, findEnd C num den t sp k E0 = some E →
      forcesNext C num den t sp E = true ∧ E < C.B ∧ E0 ≤ E := by
  intro k
  induction k with
  | zero => intro E0 E h; simp [findEnd] at h
  | succ k ih =>
    intro E0 E h
    rw [findEnd] at h
    by_cases hb : C.B ≤ E0
    · rw [TernaryCheck.ble_iff.mpr hb, cond_true] at h; simp at h
    rw [TernaryCheck.ble_false hb, cond_false] at h
    cases hf : forcesNext C num den t sp E0 <;> rw [hf] at h <;>
      simp only [cond_true, cond_false] at h
    · obtain ⟨a, b, c⟩ := ih _ _ h; exact ⟨a, b, by omega⟩
    · cases h; exact ⟨hf, by omega, le_rfl⟩

end SharpCheck

open scoped BigOperators

namespace TernaryPaths

open TernarySupport

def knap (w : ℕ → ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (r, j) :: rest, b =>
    if j ≤ b then max (knap w rest b) (knap w rest (b - j) + w r) else knap w rest b

def knapTable (w : ℕ → ℕ) (b : ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => List.replicate (b+1) 0
  | (r, j) :: rest =>
    let t := knapTable w b rest
    (List.range (b+1)).map (fun i =>
      if j ≤ i then max (t.getD i 0) (t.getD (i-j) 0 + w r) else t.getD i 0)

def knapBest (w : ℕ → ℕ) (b : ℕ) (items : List (ℕ × ℕ)) : ℕ := (knapTable w b items).getD b 0

theorem knapTable_getD (w : ℕ → ℕ) (b : ℕ) :
    ∀ (items : List (ℕ × ℕ)) (i : ℕ), i ≤ b → (knapTable w b items).getD i 0 = knap w items i := by
  intro items
  induction items with
  | nil =>
    intro i hi
    simp [knapTable, knap, List.getD_eq_getElem?_getD, hi]
  | cons x rest ih =>
    obtain ⟨r, j⟩ := x
    intro i hi
    simp only [knapTable, knap]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    simp only [Option.map_some, Option.getD_some]
    rw [ih i hi, ih (i - j) (by omega)]

theorem sum_le_knap (w : ℕ → ℕ) :
    ∀ (items : List (ℕ × ℕ)) (b : ℕ) (F : Finset ℕ) (cost : ℕ → ℕ),
      (∀ q ∈ F, (q, cost q) ∈ items) → ∑ q ∈ F, cost q ≤ b → ∑ q ∈ F, w q ≤ knap w items b := by
  classical
  intro items
  induction items with
  | nil =>
    intro b F cost hF _
    have : F = ∅ := Finset.eq_empty_of_forall_notMem (fun q hq => by simpa using hF q hq)
    simp [this]
  | cons x rest ih =>
    obtain ⟨r, j⟩ := x
    intro b F cost hF hb
    by_cases htake : r ∈ F ∧ cost r = j
    · obtain ⟨hrF, hcr⟩ := htake
      have hsplit := Finset.sum_erase_add F cost hrF
      have hjb : j ≤ b := by omega
      have hrest : ∀ q ∈ F.erase r, (q, cost q) ∈ rest := by
        intro q hq
        obtain ⟨hqr, hqF⟩ := Finset.mem_erase.mp hq
        rcases List.mem_cons.mp (hF q hqF) with h | h
        · exact absurd (Prod.mk.inj h).1 hqr
        · exact h
      have hih := ih (b - j) (F.erase r) cost hrest (by omega)
      simp only [knap, if_pos hjb]
      rw [← Finset.sum_erase_add F w hrF]
      exact le_max_of_le_right (by omega)
    · have hrest : ∀ q ∈ F, (q, cost q) ∈ rest := by
        intro q hq
        rcases List.mem_cons.mp (hF q hq) with h | h
        · obtain ⟨h1, h2⟩ := Prod.mk.inj h
          subst h1
          exact absurd ⟨hq, h2⟩ htake
        · exact h
      have hih := ih b F cost hrest hb
      simp only [knap]
      split
      · exact le_max_of_le_left hih
      · exact hih

theorem sum_le_knapBest {w : ℕ → ℕ} {b : ℕ} {items : List (ℕ × ℕ)} {F : Finset ℕ}
    {cost : ℕ → ℕ} (hF : ∀ q ∈ F, (q, cost q) ∈ items) (hb : ∑ q ∈ F, cost q ≤ b) :
    ∑ q ∈ F, w q ≤ knapBest w b items := by
  rw [knapBest, knapTable_getD w b items b le_rfl]
  exact sum_le_knap w items b F cost hF hb

def beyond (P B m : ℕ) : ℕ := cdiv (4 * P * (m+1)) (B+2)

section Support

variable {X : Finset ℕ}

theorem spent_union {K F : Finset ℕ} (h : Disjoint K F) :
    spent (K ∪ F) = spent K + ∑ q ∈ F, (q+1).factorization 3 := by
  unfold spent
  rw [Finset.sum_union h]

theorem mass_le_free (c : Support X) {P E q : ℕ} (hq : q ∈ X) (hE : E < q) :
    (P:ℚ) * mass X q ≤ cdiv (2*P) (E+2) := by
  have h2 := mass_le_two c q (by have := (c.prime q hq).2; omega)
  have hq' : (E:ℚ) + 2 ≤ (q:ℚ) + 1 := by exact_mod_cast (show E + 2 ≤ q + 1 by omega)
  calc (P:ℚ) * mass X q ≤ P * (2 / ((q:ℚ) + 1)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ P * (2 / ((E:ℚ) + 2)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) hq')
          (by positivity)
    _ = ((2*P : ℕ):ℚ) / ((E+2 : ℕ):ℚ) := by push_cast; ring
    _ ≤ cdiv (2*P) (E+2) := le_cdiv (by omega)

end Support

end TernaryPaths

open scoped BigOperators

namespace BalanceProfile

open TernarySupport (weight tops spent)
open TernaryStructure (IsLeaf)
def target (s v : ℕ) : ℚ := (3:ℚ)^v / 2^s

end BalanceProfile

open scoped BigOperators

namespace SharpLeafSound

open TernarySupport TernaryPaths

def specEntries (w : ℕ → ℕ) (b be : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (r, j) :: L => (r, be + knapBest w b ((r, j) :: L)) :: specEntries w b be L

theorem suffixTab_eq (w : ℕ → ℕ) (b be : ℕ) :
    ∀ ℓ, SharpCheck.suffixTab w b be ℓ = (specEntries w b be ℓ, knapTable w b ℓ) := by
  intro ℓ
  induction ℓ with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨r, j⟩ := x
    rw [SharpCheck.suffixTab, ih]
    simp only [specEntries, knapBest, knapTable]

theorem knapBest_nil (w : ℕ → ℕ) (b : ℕ) : knapBest w b [] = 0 := by
  simp [knapBest, knapTable, List.getD_eq_getElem?_getD]

theorem leafAt_suffix (w : ℕ → ℕ) (b be n : ℕ) :
    ∀ ℓ : List (ℕ × ℕ), ∃ ℓ' : List (ℕ × ℕ), (∀ x ∈ ℓ, n < x.1 → x ∈ ℓ') ∧
      SharpCheck.leafAt (specEntries w b be ℓ) be n = be + knapBest w b ℓ' := by
  intro ℓ
  induction ℓ with
  | nil => exact ⟨[], by simp, by simp [SharpCheck.leafAt, specEntries, knapBest_nil]⟩
  | cons x rest ih =>
    obtain ⟨r, j⟩ := x
    by_cases hr : r ≤ n
    · obtain ⟨ℓ', h1, h2⟩ := ih
      refine ⟨ℓ', fun x hx hxn => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with h | h
        · subst h; simp at hxn; omega
        · exact h1 x h hxn
      · rw [specEntries, SharpCheck.leafAt, TernaryCheck.ble_iff.mpr hr, cond_true]
        exact h2
    · refine ⟨(r, j) :: rest, fun x hx _ => hx, ?_⟩
      rw [specEntries, SharpCheck.leafAt, TernaryCheck.ble_false hr, cond_false]

theorem knap_mono (w : ℕ → ℕ) : ∀ (items : List (ℕ × ℕ)) (b b' : ℕ), b ≤ b' →
    knap w items b ≤ knap w items b' := by
  intro items
  induction items with
  | nil => intro b b' _; simp [knap]
  | cons x rest ih =>
    obtain ⟨r, j⟩ := x
    intro b b' hb
    simp only [knap]
    by_cases hj : j ≤ b
    · rw [if_pos hj, if_pos (by omega)]
      exact max_le_max (ih b b' hb) (Nat.add_le_add_right (ih _ _ (by omega)) _)
    · rw [if_neg hj]
      refine (ih b b' hb).trans ?_
      split
      · exact le_max_left _ _
      · exact le_rfl

theorem knapBest_mono (w : ℕ → ℕ) {b b' : ℕ} (hb : b ≤ b') (items : List (ℕ × ℕ)) :
    knapBest w b items ≤ knapBest w b' items := by
  rw [knapBest, knapBest, knapTable_getD w b items b le_rfl, knapTable_getD w b' items b' le_rfl]
  exact knap_mono w items b b' hb

theorem beyond_mono (P B : ℕ) {m m' : ℕ} (hm : m ≤ m') : beyond P B m ≤ beyond P B m' := by
  unfold beyond cdiv
  apply Nat.div_le_div_right
  have := Nat.mul_le_mul_left (4 * P) (show m + 1 ≤ m' + 1 by omega)
  omega

theorem mem_insFst (x y : ℕ × ℕ) : ∀ ys, y ∈ SharpCheck.insFst x ys ↔ y = x ∨ y ∈ ys := by
  intro ys
  induction ys with
  | nil => simp [SharpCheck.insFst]
  | cons z zs ih =>
    unfold SharpCheck.insFst
    cases Nat.ble x.1 z.1 <;> simp [ih] <;> tauto

theorem mem_foldr_insFst (y : ℕ × ℕ) :
    ∀ L : List (ℕ × ℕ), y ∈ L.foldr SharpCheck.insFst [] ↔ y ∈ L := by
  intro L
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.foldr_cons, mem_insFst, ih, List.mem_cons]

end SharpLeafSound

namespace FeCheck

open TernaryCheck (Cand fermat jump)
open SharpCheck (Cfg)
def excl : List Nat := [23, 137, 547]

def keep (r : Nat) : Bool :=
  Nat.blt 3 r && (Nat.blt 547 r || !excl.contains r) &&
    fermat 2 r && fermat 3 r && fermat 5 r && fermat 7 r

def emitW (D N : Nat) (g : List Nat) (e : Nat) : Nat → Nat → List Cand → List Cand
  | 0, _, acc => acc
  | f+1, w, acc =>
    cond (Nat.blt (N + 1) w) acc <|
    cond (Nat.ble w (D + 1)) (emitW D N g e f (2 * w) acc) <|
    emitW D N g e f (2 * w) (cond (keep (w - 1)) ((w - 1, g, e) :: acc) acc)

def emitV (D N : Nat) (g : List Nat) : Nat → Nat → Nat → List Cand → List Cand
  | 0, _, _, acc => acc
  | f+1, e, m, acc =>
    cond (Nat.blt (N + 1) (2 * m)) acc
      (emitV D N g f (e + 1) (3 * m) (emitW D N g e (N + 2) (jump D (2 * m)) acc))

def subsets (D N b : Nat) : List Nat → Nat → List Nat → List Cand → List Cand
  | [], _, _, acc => acc
  | t :: rest, m, g, acc =>
    subsets D N b rest m g <|
      cond (Nat.blt (N + 1) (2 * (m * t))) acc
        (subsets D N b rest (m * t) (t :: g) (emitV D N (t :: g) b 0 (m * t) acc))

def successors (tops : List Nat) (D N b : Nat) : List Cand :=
  subsets D N b tops 1 [] (emitV D N [] b 0 1 [])

def leavesW (B j : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | f+1, w => cond (Nat.blt (B + 1) w) [] <|
      cond (keep (w - 1)) ((w - 1, j) :: leavesW B j f (2 * w)) (leavesW B j f (2 * w))

def leaves (B f : Nat) : List (Nat × Nat) :=
  ((List.range f).map (fun j => leavesW B j (B + 2) (2 * 3 ^ j))).flatten.foldr SharpCheck.insFst []

def leafTable (v bits P : Nat) (pm : Nat → Nat) (sp : Nat) : List (Nat × Nat) × Nat :=
  let beyond := SharpCheck.cdiv (4 * P * (v - 1 - sp + 1)) (2 ^ bits + 2)
  ((SharpCheck.suffixTab pm (v - 1 - sp) beyond (leaves (2 ^ bits) (v - sp))).1, beyond)

def leafTables (v bits P : Nat) (pm : Nat → Nat) : List (List (Nat × Nat) × Nat) :=
  (List.range v).map (leafTable v bits P pm)

def pmOf (bits : Nat) : Nat → Nat := SharpCheck.pathMass (2 ^ (bits + 40)) 4 keep 3

def tablesOf (v bits : Nat) : List (List (Nat × Nat) × Nat) :=
  leafTables v bits (2 ^ (bits + 40)) (pmOf bits)

def cfgOf (s v bits : Nat) (tabs : List (List (Nat × Nat) × Nat)) : Cfg :=
  { s, v, bits, P := 2 ^ (bits + 40), pm := pmOf bits, leaf := SharpCheck.leafOf tabs }

def run (C : Cfg) (fr : SharpCheck.Frontier) : Nat → Nat → Nat → List Nat → Nat → Nat → Nat
  | 0, _, _, _, _, _ => 0
  | f+1, num, den, tops, H, sp =>
    cond (fr.contains (num, den, tops, H, sp)) 1 <|
    cond (Nat.ble (C.tnum * den) (num * C.tden)) 1 <|
    cond (Nat.ble (C.lnum * den) (num * C.lden)) 0 <|
    let D := Nat.max H (num * C.tden / (C.tnum * den - num * C.tden))
    match SharpCheck.findEnd C num den tops.length sp 128 (Nat.max D (2 * tops.length + 1)) with
    | none => 0
    | some E =>
      SharpCheck.body C (run C fr f) num den sp tops E
        (SharpCheck.sortCands (successors tops D (Nat.min (C.B - 1) (8 * E)) (C.v - sp)))

def rootState : TernaryCheck.State := (1, 1, [], 4, 0)

end FeCheck

namespace FeCheck

open TernaryCheck (Cand fermat jump ble_iff blt_iff ble_false blt_false beq_false fermat_ok)
theorem keep_of_prime {r : ℕ} (hr : r.Prime) (h3 : 3 < r)
    (hx : r ≠ 23 ∧ r ≠ 137 ∧ r ≠ 547) : keep r = true := by
  have hex : (Nat.blt 547 r || !excl.contains r) = true := by
    by_cases hb : 547 < r
    · rw [blt_iff.mpr hb]; rfl
    · obtain ⟨a1, a2, a3⟩ := hx
      simp [excl, a1, a2, a3]
  unfold keep
  rw [blt_iff.mpr h3, hex, fermat_ok Nat.prime_two hr, fermat_ok Nat.prime_three hr,
    fermat_ok Nat.prime_five hr, fermat_ok (by norm_num : Nat.Prime 7) hr]
  rfl

theorem pm_le {X : Finset ℕ} (c : TernaryPaths.Support X) (hkeep : ∀ y ∈ X, keep y = true)
    (bits : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    ((2 ^ (bits + 40) : ℕ) : ℚ) * TernaryPaths.mass X q ≤ pmOf bits q := by
  rw [pmOf, SharpCheck.pathMass_eq]
  exact TernaryPaths.mass_le_pathMass c hkeep 3 q hq

theorem emitW_acc {D N : ℕ} {g : List ℕ} {e : ℕ} {x : Cand} :
    ∀ f w acc, x ∈ acc → x ∈ emitW D N g e f w acc := by
  intro f
  induction f with
  | zero => intro w acc h; simpa [emitW] using h
  | succ f ih =>
    intro w acc h
    rw [emitW]
    cases Nat.blt (N + 1) w <;> cases Nat.ble w (D + 1) <;> simp only [cond_true, cond_false]
    · exact ih _ _ (by cases keep (w - 1) <;> simp [h])
    · exact ih _ _ h
    · exact h
    · exact h

theorem emitW_mem {D N : ℕ} {g : List ℕ} {e : ℕ} :
    ∀ f w acc, 1 ≤ w → N + 1 < f + w → ∀ i, D + 1 < 2 ^ i * w → 2 ^ i * w ≤ N + 1 →
      keep (2 ^ i * w - 1) = true → (2 ^ i * w - 1, g, e) ∈ emitW D N g e f w acc := by
  intro f
  induction f with
  | zero =>
    intro w acc hw hf i _ hle _
    have : w ≤ 2 ^ i * w := Nat.le_mul_of_pos_left w (by positivity)
    omega
  | succ f ih =>
    intro w acc hw hf i hlo hhi hk
    have hwle : w ≤ N + 1 := (Nat.le_mul_of_pos_left w (by positivity)).trans hhi
    rw [emitW]
    rw [blt_false (by omega), cond_false]
    rcases i with _ | i
    · simp only [pow_zero, one_mul] at hlo hhi hk ⊢
      rw [ble_false (by omega), cond_false]
      exact emitW_acc _ _ _ (by simp [hk])
    · have e2 : 2 ^ (i + 1) * w = 2 ^ i * (2 * w) := by ring
      rw [e2] at hlo hhi hk ⊢
      cases Nat.ble w (D + 1) <;> simp only [cond_true, cond_false] <;>
        exact ih _ _ (by omega) (by omega) i hlo hhi hk

theorem emitV_acc {D N : ℕ} {g : List ℕ} {x : Cand} :
    ∀ f e m acc, x ∈ acc → x ∈ emitV D N g f e m acc := by
  intro f
  induction f with
  | zero => intro e m acc h; simpa [emitV] using h
  | succ f ih =>
    intro e m acc h
    rw [emitV]
    cases Nat.blt (N + 1) (2 * m) <;> simp only [cond_true, cond_false]
    · exact ih _ _ _ (emitW_acc _ _ _ h)
    · exact h

theorem emitJ_mem {D N : ℕ} {g : List ℕ} {e : ℕ} :
    ∀ w acc, 1 ≤ w → ∀ i, D + 1 < 2 ^ i * w → 2 ^ i * w ≤ N + 1 →
      keep (2 ^ i * w - 1) = true →
      (2 ^ i * w - 1, g, e) ∈ emitW D N g e (N + 2) (jump D w) acc := by
  intro w acc hw i hlo hhi hk
  obtain ⟨a, hj, ha⟩ := TernaryCheck.jump_spec D w
  rw [hj]
  have hai : a ≤ i := by
    rcases ha with rfl | ha
    · exact Nat.zero_le _
    · by_contra hlt
      push Not at hlt
      have : 2 ^ i * w ≤ 2 ^ a * w :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hlt.le)
      omega
  have e2 : 2 ^ i * w = 2 ^ (i - a) * (2 ^ a * w) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hai]
  rw [e2] at hlo hhi hk ⊢
  have hpos : 1 ≤ 2 ^ a * w := Nat.mul_pos (by positivity) hw
  exact emitW_mem _ _ _ hpos (by omega) (i - a) hlo hhi hk

theorem emitV_mem {D N : ℕ} {g : List ℕ} :
    ∀ f e m acc, 1 ≤ m → ∀ k i, k < f → D + 1 < 2 ^ i * (2 * (3 ^ k * m)) →
      2 ^ i * (2 * (3 ^ k * m)) ≤ N + 1 → keep (2 ^ i * (2 * (3 ^ k * m)) - 1) = true →
      (2 ^ i * (2 * (3 ^ k * m)) - 1, g, e + k) ∈ emitV D N g f e m acc := by
  intro f
  induction f with
  | zero => intro e m acc _ k i hk; omega
  | succ f ih =>
    intro e m acc hm k i hk hlo hhi hkp
    rw [emitV]
    have h2m : 2 * m ≤ N + 1 := by
      have a : m ≤ 3 ^ k * m := Nat.le_mul_of_pos_left m (by positivity)
      have b : 2 * (3 ^ k * m) ≤ 2 ^ i * (2 * (3 ^ k * m)) := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    rw [blt_false (by omega), cond_false]
    rcases k with _ | k
    · simp only [pow_zero, one_mul, Nat.add_zero] at hlo hhi hkp ⊢
      exact emitV_acc _ _ _ _ (emitJ_mem _ _ (by omega) i hlo hhi hkp)
    · have e3 : 3 ^ (k + 1) * m = 3 ^ k * (3 * m) := by ring
      rw [e3] at hlo hhi hkp ⊢
      rw [show e + (k + 1) = (e + 1) + k by omega]
      exact ih _ _ _ (by omega) k i (by omega) hlo hhi hkp

theorem subsets_acc {D N b : ℕ} {x : Cand} :
    ∀ (ts : List ℕ) m g acc, x ∈ acc → x ∈ subsets D N b ts m g acc := by
  intro ts
  induction ts with
  | nil => intro m g acc h; simpa [subsets] using h
  | cons t rest ih =>
    intro m g acc h
    rw [subsets]
    apply ih
    cases Nat.blt (N + 1) (2 * (m * t))
    · exact ih _ _ _ (emitV_acc _ _ _ _ h)
    · exact h

theorem subsets_mem {D N b : ℕ} :
    ∀ (ts : List ℕ) m g acc, (∀ t ∈ ts, 1 ≤ t) → 1 ≤ m →
      ∀ s : List ℕ, s.Sublist ts → s ≠ [] → ∀ k i, k < b →
      D + 1 < 2 ^ i * (2 * (3 ^ k * (m * s.prod))) →
      2 ^ i * (2 * (3 ^ k * (m * s.prod))) ≤ N + 1 →
      keep (2 ^ i * (2 * (3 ^ k * (m * s.prod))) - 1) = true →
      (2 ^ i * (2 * (3 ^ k * (m * s.prod))) - 1, s.reverse ++ g, k) ∈ subsets D N b ts m g acc := by
  intro ts
  induction ts with
  | nil => intro m g acc _ _ s hs hne; exact absurd (List.sublist_nil.mp hs) hne
  | cons t rest ih =>
    intro m g acc hpos hm s hs hne k i hk hlo hhi hkp
    have hpos' : ∀ x ∈ rest, 1 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    have ht : 1 ≤ t := hpos t (List.mem_cons_self ..)
    rw [subsets]
    cases hs with
    | cons _ hs' => exact ih _ _ _ hpos' hm s hs' hne k i hk hlo hhi hkp
    | cons_cons _ hs' =>
      rename_i s'
      apply subsets_acc
      have hprod : 1 ≤ s'.prod := Nat.one_le_iff_ne_zero.mpr (List.prod_ne_zero (by
        intro h0; have := hpos' 0 (hs'.subset h0); omega))
      have hp : m * (t :: s').prod = m * t * s'.prod := by rw [List.prod_cons]; ring
      rw [hp] at hlo hhi hkp
      have hbig : 2 * (m * t) ≤ N + 1 := by
        have a : m * t ≤ m * t * s'.prod := Nat.le_mul_of_pos_right _ hprod
        have b : m * t * s'.prod ≤ 3 ^ k * (m * t * s'.prod) :=
          Nat.le_mul_of_pos_left _ (by positivity)
        have c : 2 * (3 ^ k * (m * t * s'.prod)) ≤ 2 ^ i * (2 * (3 ^ k * (m * t * s'.prod))) :=
          Nat.le_mul_of_pos_left _ (by positivity)
        omega
      rw [blt_false (by omega), cond_false]
      have hrev : (t :: s').reverse ++ g = s'.reverse ++ (t :: g) := by simp
      have hmt : 1 ≤ m * t := Nat.mul_pos (by omega) (by omega)
      rw [hrev, hp]
      rcases s' with _ | ⟨a, s''⟩
      · simp only [List.prod_nil, mul_one, List.reverse_nil, List.nil_append] at hlo hhi hkp ⊢
        have := emitV_mem (D := D) (N := N) (g := t :: g) b 0 (m * t) acc hmt k i hk hlo hhi hkp
        rw [Nat.zero_add] at this
        exact subsets_acc _ _ _ _ this
      · exact ih (m * t) (t :: g) _ hpos' hmt (a :: s'') hs' (by simp) k i hk hlo hhi hkp

theorem successors_mem {ts : List ℕ} (hnd : ts.Nodup) (hpos : ∀ t ∈ ts, 1 ≤ t)
    {D N b p j w : ℕ} {U : Finset ℕ} (hU : U ⊆ ts.toFinset) (hj : 1 ≤ j)
    (hp : p + 1 = 2 ^ j * 3 ^ w * ∏ t ∈ U, t) (hlo : D < p) (hhi : p ≤ N) (hw : w < b)
    (hk : keep p = true) :
    ∃ g : List ℕ, (p, g, w) ∈ successors ts D N b ∧ ∀ t, t ∈ g ↔ t ∈ U := by
  classical
  let s := ts.filter (· ∈ U)
  have hs : s.Sublist ts := List.filter_sublist
  have hsU : ∀ t, t ∈ s ↔ t ∈ U := by
    intro t
    simp only [s, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hU h), h⟩⟩
  have hsnd : s.Nodup := hnd.filter _
  have hUs : U = s.toFinset := by ext t; simp [hsU]
  have hprod : ∏ t ∈ U, t = s.prod := by rw [hUs, List.prod_toFinset _ hsnd]; simp
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hw' : p + 1 = 2 ^ i * (2 * (3 ^ w * (1 * s.prod))) := by rw [hp, hprod]; ring
  have hk' : keep (2 ^ i * (2 * (3 ^ w * (1 * s.prod))) - 1) = true := by rw [← hw']; simpa using hk
  by_cases hne : s = []
  · refine ⟨[], ?_, ?_⟩
    · apply subsets_acc
      rw [hne, List.prod_nil, mul_one] at hw' hk'
      have := emitV_mem (D := D) (N := N) (g := []) b 0 1 [] le_rfl w i hw
        (by rw [← hw']; omega) (by rw [← hw']; omega) hk'
      rwa [Nat.zero_add, ← hw', Nat.add_sub_cancel] at this
    · intro t; rw [← hsU, hne]
  · refine ⟨s.reverse ++ [], ?_, ?_⟩
    · have := subsets_mem (D := D) (N := N) (b := b) ts 1 [] (emitV D N [] b 0 1 []) hpos le_rfl
        s hs hne w i hw (by rw [← hw']; omega) (by rw [← hw']; omega) hk'
      rw [← hw', Nat.add_sub_cancel] at this
      exact this
    · intro t; simp [hsU]

theorem emitW_gt {D N : ℕ} {g : List ℕ} {e : ℕ} :
    ∀ f w (acc : List Cand), (∀ x ∈ acc, D < x.1) → ∀ x ∈ emitW D N g e f w acc, D < x.1 := by
  intro f
  induction f with
  | zero => intro w acc h x hx; exact h x hx
  | succ f ih =>
    intro w acc h x hx
    rw [emitW] at hx
    by_cases h1 : N + 1 < w
    · rw [blt_iff.mpr h1, cond_true] at hx; exact h x hx
    rw [blt_false h1, cond_false] at hx
    by_cases h2 : w ≤ D + 1
    · rw [ble_iff.mpr h2, cond_true] at hx; exact ih _ _ h x hx
    rw [ble_false h2, cond_false] at hx
    refine ih _ _ ?_ x hx
    intro y hy
    cases hk : keep (w - 1) <;> rw [hk] at hy <;> simp only [cond_true, cond_false] at hy
    · exact h y hy
    · rcases List.mem_cons.mp hy with rfl | hy
      · show D < w - 1; omega
      · exact h y hy

theorem emitV_gt {D N : ℕ} {g : List ℕ} :
    ∀ f e m (acc : List Cand), (∀ x ∈ acc, D < x.1) → ∀ x ∈ emitV D N g f e m acc, D < x.1 := by
  intro f
  induction f with
  | zero => intro e m acc h x hx; exact h x hx
  | succ f ih =>
    intro e m acc h x hx
    rw [emitV] at hx
    by_cases h1 : N + 1 < 2 * m
    · rw [blt_iff.mpr h1, cond_true] at hx; exact h x hx
    rw [blt_false h1, cond_false] at hx
    exact ih _ _ _ (emitW_gt _ _ _ h) x hx

theorem subsets_gt {D N b : ℕ} :
    ∀ (ts : List ℕ) m (g : List ℕ) (acc : List Cand), (∀ x ∈ acc, D < x.1) →
      ∀ x ∈ subsets D N b ts m g acc, D < x.1 := by
  intro ts
  induction ts with
  | nil => intro m g acc h x hx; exact h x hx
  | cons t rest ih =>
    intro m g acc h x hx
    rw [subsets] at hx
    refine ih _ _ _ ?_ x hx
    by_cases h1 : N + 1 < 2 * (m * t)
    · rw [blt_iff.mpr h1, cond_true]; exact h
    rw [blt_false h1, cond_false]
    exact ih _ _ _ (emitV_gt _ _ _ _ h)

theorem successors_gt {ts : List ℕ} {D N b : ℕ} {x : Cand} (hx : x ∈ successors ts D N b) :
    D < x.1 :=
  subsets_gt ts 1 [] _ (emitV_gt b 0 1 [] (by simp)) x hx

theorem mem_leavesW (B j : ℕ) : ∀ (fuel w i x : ℕ), i < fuel → x + 1 = w * 2^i → x ≤ B →
    keep x = true → (x, j) ∈ leavesW B j fuel w := by
  intro fuel
  induction fuel with
  | zero => intro w i x hi; omega
  | succ f ih =>
    intro w i x hi hx hxB hk
    have hw : w ≤ B + 1 := by
      have : w ≤ w * 2^i := Nat.le_mul_of_pos_right w (by positivity)
      omega
    rw [leavesW, blt_false (by omega), cond_false]
    rcases i with _ | i
    · have hxw : w - 1 = x := by simp at hx; omega
      rw [hxw, hk, cond_true]
      exact List.mem_cons_self
    · have hmem := ih (2 * w) i x (by omega) (by rw [hx, pow_succ]; ring) hxB hk
      cases keep (w - 1)
      · exact hmem
      · exact List.mem_cons_of_mem _ hmem

theorem mem_leaves {B f q a j : ℕ} (ha : 1 ≤ a) (hq : q + 1 = 2^a * 3^j) (hB : q ≤ B)
    (hk : keep q = true) (hj : j < f) : (q, j) ∈ leaves B f := by
  unfold leaves
  rw [SharpLeafSound.mem_foldr_insFst, List.mem_flatten]
  refine ⟨_, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
  have hx : q + 1 = 2 * 3^j * 2^i := by rw [hq, pow_succ]; ring
  have hi : i < B + 2 := by
    have h1 : 2^i ≤ 2 * 3^j * 2^i := Nat.le_mul_of_pos_left _ (by positivity)
    have h2 : i < 2^i := Nat.lt_two_pow_self
    omega
  exact mem_leavesW B j (B + 2) (2 * 3^j) i q hi hx hB hk

end FeCheck

namespace BalanceProfile

open TernarySupport (weight spent tops)
end BalanceProfile

namespace SharpCheck

open TernaryCheck (Cand update ble_iff blt_iff ble_false blt_false)
open TernarySupport (weight tops spent)
def Inv (X : Finset ℕ) (num den : ℕ) (ts : List ℕ) (H sp : ℕ) : Prop :=
  0 < den ∧ (num : ℚ) / den = weight (X.filter (· ≤ H)) ∧ ts.Nodup ∧
    ts.toFinset = tops (X.filter (· ≤ H)) ∧ sp = spent (X.filter (· ≤ H))

theorem weight_mono' {K X : Finset ℕ} (h : K ⊆ X) : weight K ≤ weight X :=
  TernarySound.weight_mono h

theorem weight_insert' {K : Finset ℕ} {p : ℕ} (hp : p ∉ K) :
    weight (insert p K) = (1 + 1 / (p : ℚ)) * weight K :=
  TernarySound.weight_insert hp

theorem filter_shift {X : Finset ℕ} {H n : ℕ} (hHn : H ≤ n) (hmiss : ∀ p ∈ X, H < p → n < p) :
    X.filter (· ≤ n) = X.filter (· ≤ H) := by
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx, hxn⟩
    refine ⟨hx, ?_⟩
    by_contra h
    have := hmiss x hx (by omega)
    omega
  · rintro ⟨hx, hxH⟩
    exact ⟨hx, by omega⟩

theorem inv_shift {X : Finset ℕ} {num den : ℕ} {ts : List ℕ} {H sp n : ℕ}
    (hI : Inv X num den ts H sp) (hHn : H ≤ n) (hmiss : ∀ p ∈ X, H < p → n < p) :
    Inv X num den ts n sp := by
  unfold Inv at hI ⊢
  rwa [filter_shift hHn hmiss]

theorem B_pos (C : Cfg) : 0 < C.B := by unfold Cfg.B; positivity

end SharpCheck

namespace FeCert

open TernaryCheck (Cand update ble_iff blt_iff ble_false blt_false)
open TernarySupport (weight tops spent)
open SharpCheck (Cfg Inv inv_shift B_pos weight_mono' weight_insert')
structure Data (s v B : ℕ) (X : Finset ℕ) : Prop where
  prime : ∀ r ∈ X, r.Prime ∧ 3 < r
  excl : ∀ r ∈ X, r ≠ 23 ∧ r ≠ 137 ∧ r ≠ 547
  closed : ∀ r ∈ X, ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 3 → t ∣ r+1 → t ∈ X ∧ ¬ t*t ∣ r+1
  unique : ∀ t ∈ X, ∀ r ∈ X, ∀ u ∈ X, t ∣ r+1 → t ∣ u+1 → r = u
  budget : spent X ≤ v - 1
  window : (B:ℚ) * BalanceProfile.target s v < ((B:ℚ)+1) * weight X ∧
    weight X < BalanceProfile.target s v

theorem Data.of_core {s v B : ℕ} {X : Finset ℕ} (c : Odd23Bridge.Core s v B X)
    (hE : ∀ r ∈ X, r ≠ 23 ∧ r ≠ 137 ∧ r ≠ 547) : Data s v B X :=
  ⟨c.prime, hE, c.closed, c.unique, c.budget, c.window⟩

theorem Data.core {s v B : ℕ} {X : Finset ℕ} (c : Data s v B X) : Odd23Bridge.Core s v B X :=
  ⟨c.prime, c.closed, c.unique, c.budget, c.window⟩

theorem Data.support {s v B : ℕ} {X : Finset ℕ} (c : Data s v B X) : TernaryPaths.Support X :=
  ⟨c.prime, c.closed, c.unique⟩

theorem Data.least_shift {s v B r : ℕ} {X K : Finset ℕ} (c : Data s v B X)
    (hK : K ⊆ X) (hr : r ∈ X \ K) (hmin : ∀ t ∈ X \ K, r ≤ t) :
    ∃ h : ℕ, 1 ≤ h ∧ ∃ U ⊆ tops K, r+1 = 2^h * 3^(r+1).factorization 3 * ∏ t ∈ U, t :=
  c.core.least_shift hK hr hmin

structure CutOK (C : Cfg) (X : Finset ℕ) : Prop where
  forces : ∀ (num den : ℕ) (ts : List ℕ) (n sp : ℕ), Inv X num den ts n sp → n < C.B →
    SharpCheck.forcesNext C num den ts.length sp n = true → False
  attach : ∀ (num den : ℕ) (ts : List ℕ) (n sp D E : ℕ), Inv X num den ts n sp → D ≤ n →
    n < C.B → E < C.B →
    SharpCheck.attachCut C num den sp
      (ts.map (fun t => SharpCheck.parentsOf t (SharpCheck.sortCands (FeCheck.successors ts D E (C.v - sp)))))
      E n = true → False

theorem tops_insert {X K U : Finset ℕ} (hprime : ∀ r ∈ X, r.Prime ∧ 3 < r) (hKX : K ⊆ X)
    {p j w : ℕ} (hpX : p ∈ X) (hpK : p ∉ K) (hlt : ∀ t ∈ K, t < p) (hU : U ⊆ tops K)
    (hshift : p + 1 = 2 ^ j * 3 ^ w * ∏ t ∈ U, t) :
    tops (insert p K) = insert p ((tops K).filter (· ∉ U)) := by
  have hpo := hprime p hpX
  ext t
  simp only [tops, Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨ht, hno⟩
    rcases ht with ht | htK
    · exact Or.inl ht
    · right
      refine ⟨⟨htK, fun r hr => hno r (Or.inr hr)⟩, fun htU => hno p (Or.inl rfl) ?_⟩
      rw [hshift]; exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ htU) _
  · rintro (ht | ⟨⟨htK, hno⟩, htU⟩)
    · subst ht
      refine ⟨Or.inl rfl, ?_⟩
      rintro r (hr | hr) hdvd
      · subst hr
        have := (Nat.dvd_add_right (dvd_refl r)).mp hdvd
        exact hpo.1.one_lt.ne' (Nat.dvd_one.mp this)
      · have hro := hprime r (hKX hr)
        have hrp := hlt r hr
        obtain ⟨a, ha⟩ := hro.1.odd_of_ne_two (by omega)
        obtain ⟨b, hb⟩ := hpo.1.odd_of_ne_two (by omega)
        obtain ⟨k, hk⟩ := hdvd
        rcases k with _ | _ | k
        · omega
        · omega
        · nlinarith
    · refine ⟨Or.inr htK, ?_⟩
      have hto := hprime t (hKX htK)
      rintro r (hr | hr) hdvd
      · subst hr
        rw [hshift] at hdvd
        rcases (Nat.Prime.dvd_mul hto.1).mp hdvd with h23 | hU'
        · rcases (Nat.Prime.dvd_mul hto.1).mp h23 with h2 | h3
          · have := (Nat.prime_dvd_prime_iff_eq hto.1 Nat.prime_two).mp (hto.1.dvd_of_dvd_pow h2)
            omega
          · have := (Nat.prime_dvd_prime_iff_eq hto.1 Nat.prime_three).mp (hto.1.dvd_of_dvd_pow h3)
            omega
        · obtain ⟨u, hu, htu⟩ := (Prime.dvd_finsetProd_iff hto.1.prime _).mp hU'
          have huK := (Finset.mem_filter.mp (hU hu)).1
          have hup := (hprime u (hKX huK)).1
          have := (Nat.prime_dvd_prime_iff_eq hto.1 hup).mp htu
          exact htU (this ▸ hu)
      · exact hno r hr hdvd

theorem run_sound {C : Cfg} {X : Finset ℕ} (c : Data C.s C.v C.B X) (hv : 1 ≤ C.v)
    (cut : CutOK C X) (fr : SharpCheck.Frontier)
    (hfr : ∀ st ∈ fr, Inv X st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 → False) :
    ∀ f num den (ts : List ℕ) H sp, FeCheck.run C fr f num den ts H sp ≠ 0 → Inv X num den ts H sp →
      False := by
  intro f
  induction f with
  | zero => intro num den ts H sp h; exact absurd rfl h
  | succ f ih =>
    intro num den ts H sp hrun hI
    classical
    obtain ⟨hden, hw, hnd, hts, hsp⟩ := hI
    set K := X.filter (· ≤ H) with hKdef
    have hKX : K ⊆ X := Finset.filter_subset _ _
    have hdq : (0 : ℚ) < den := by exact_mod_cast hden
    have h2s : (0 : ℚ) < 2 ^ C.s := by positivity
    have hupper : weight X < (3 : ℚ) ^ C.v / 2 ^ C.s := c.window.2
    rw [FeCheck.run] at hrun
    by_cases h0 : fr.contains (num, den, ts, H, sp) = true
    · exact hfr _ (List.contains_iff_mem.mp h0) ⟨hden, hw, hnd, hts, hsp⟩
    rw [Bool.not_eq_true] at h0
    rw [h0, cond_false] at hrun

    by_cases h1 : C.tnum * den ≤ num * C.tden
    · have h1q : ((3 ^ C.v * den : ℕ) : ℚ) ≤ ((num * 2 ^ C.s : ℕ) : ℚ) := by exact_mod_cast h1
      push_cast at h1q
      have hK : (3 : ℚ) ^ C.v / 2 ^ C.s ≤ weight K := by
        rw [← hw, div_le_div_iff₀ h2s hdq]; linarith
      linarith [weight_mono' hKX]
    rw [ble_false h1, cond_false] at hrun

    by_cases h2 : C.lnum * den ≤ num * C.lden
    · rw [ble_iff.mpr h2, cond_true] at hrun; exact hrun rfl
    rw [ble_false h2, cond_false] at hrun
    dsimp only at hrun
    generalize hD : Nat.max H (num * C.tden / (C.tnum * den - num * C.tden)) = D at hrun
    cases hEq : SharpCheck.findEnd C num den ts.length sp 128 (Nat.max D (2 * ts.length + 1)) with
    | none => rw [hEq] at hrun; exact hrun rfl
    | some E =>
      rw [hEq] at hrun
      dsimp only at hrun
      obtain ⟨hfE, hEB, hE0⟩ := SharpCheck.findEnd_spec _ _ _ hEq
      have hDE : D ≤ E := le_trans (Nat.le_max_left _ _) hE0
      have hHD : H ≤ D := by rw [← hD]; exact Nat.le_max_left _ _
      set PE := Nat.min (C.B - 1) (8 * E) with hPE
      have hPEB : PE < C.B := by
        have := B_pos C; rw [hPE]; exact lt_of_le_of_lt (Nat.min_le_left _ _) (by omega)
      have hEPE : E ≤ PE := by rw [hPE]; exact Nat.le_min.mpr ⟨by omega, by omega⟩
      set cs := SharpCheck.sortCands (FeCheck.successors ts D PE (C.v - sp)) with hcs
      rw [SharpCheck.body] at hrun

      have hcut : ∀ n, D ≤ n → n < C.B → (∀ p ∈ X, H < p → n < p) →
          (SharpCheck.attachCut C num den sp (ts.map (fun t => SharpCheck.parentsOf t cs)) PE n ||
            SharpCheck.forcesNext C num den ts.length sp n) = true → False := by
        intro n hDn hnB hmiss hc
        have hI' := inv_shift ⟨hden, hw, hnd, hts, hsp⟩ (hHD.trans hDn) hmiss
        rcases Bool.or_eq_true_iff.mp hc with ha | hf
        · exact cut.attach num den ts n sp D PE hI' hDn hnB hPEB ha
        · exact cut.forces num den ts n sp hI' hnB hf
      by_cases hex : ∃ p ∈ X, H < p ∧ p ≤ E
      ·
        have hne : (X.filter (fun x => H < x)).Nonempty :=
          let ⟨p, hp, hHp, _⟩ := hex; ⟨p, Finset.mem_filter.mpr ⟨hp, hHp⟩⟩
        obtain ⟨p, hpdef⟩ : ∃ p, p = (X.filter (fun x => H < x)).min' hne := ⟨_, rfl⟩
        have hpmem : p ∈ X.filter (fun x => H < x) := hpdef ▸ Finset.min'_mem _ hne
        have hpmin : ∀ x ∈ X, H < x → p ≤ x := fun x hx hHx =>
          hpdef ▸ Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hx, hHx⟩)
        obtain ⟨hpX, hHp⟩ := Finset.mem_filter.mp hpmem
        have hpE : p ≤ E := let ⟨r, hr, hHr, hrE⟩ := hex; (hpmin r hr hHr).trans hrE
        have hpK : p ∉ K := fun h => by have := (Finset.mem_filter.mp h).2; omega
        have hlt : ∀ t ∈ K, t < p := fun t ht => by have := (Finset.mem_filter.mp ht).2; omega
        have hmin' : ∀ t ∈ X \ K, p ≤ t := fun t ht => by
          obtain ⟨htX, htK⟩ := Finset.mem_sdiff.mp ht
          exact hpmin t htX (by
            by_contra h
            exact htK (Finset.mem_filter.mpr ⟨htX, by omega⟩))

        have hpD : D < p := by
          rw [← hD]
          refine Nat.max_lt.mpr ⟨hHp, ?_⟩
          by_contra hle
          push Not at hle
          have hmul : p * (C.tnum * den - num * C.tden) ≤ num * C.tden :=
            (Nat.le_div_iff_mul_le (by omega)).mp hle
          have hle2 : num * C.tden ≤ C.tnum * den := by omega
          have hmq : (p : ℚ) * (3 ^ C.v * den - num * 2 ^ C.s) ≤ num * 2 ^ C.s := by
            have : ((p * (C.tnum * den - num * C.tden) : ℕ) : ℚ) ≤ ((num * C.tden : ℕ) : ℚ) := by
              exact_mod_cast hmul
            simp only [Cfg.tnum, Cfg.tden] at this hle2
            push_cast [Nat.cast_sub hle2] at this
            linarith
          have hins := weight_mono' (Finset.insert_subset hpX hKX)
          rw [weight_insert' hpK, ← hw] at hins
          have hp0 : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
          have hge : (3 : ℚ) ^ C.v / 2 ^ C.s ≤ (1 + 1 / (p : ℚ)) * (num / den) := by
            rw [show (1 + 1 / (p : ℚ)) * (num / den) = (num * (p + 1)) / (den * p) by field_simp,
              div_le_div_iff₀ h2s (by positivity)]
            nlinarith
          linarith

        obtain ⟨j, hj, U, hU, hshift⟩ := c.least_shift hKX (Finset.mem_sdiff.mpr ⟨hpX, hpK⟩) hmin'
        set w := (p + 1).factorization 3 with hwdef
        have hpB : p < C.B := lt_of_le_of_lt hpE hEB
        have hcap : sp + w + 1 ≤ C.v := by
          have hsub : insert p K ⊆ X := Finset.insert_subset hpX hKX
          have hle := (Finset.sum_le_sum_of_subset (f := fun r => (r+1).factorization 3) hsub).trans
            c.budget
          rw [Finset.sum_insert hpK] at hle
          rw [hsp]
          unfold spent
          omega
        have hpo := c.prime p hpX
        have hkeep := FeCheck.keep_of_prime hpo.1 hpo.2 (c.excl p hpX)
        have hUts : U ⊆ ts.toFinset := by rw [hts]; exact hU
        have hpos : ∀ t ∈ ts, 1 ≤ t := fun t ht => by
          have h := List.mem_toFinset.mpr ht
          rw [hts] at h
          exact (c.prime t (hKX (Finset.mem_filter.mp h).1)).1.one_lt.le
        obtain ⟨g, hg, hgU⟩ := FeCheck.successors_mem hnd hpos hUts hj hshift hpD
          (hpE.trans hEPE) (show w < C.v - sp by omega) hkeep
        have hgc : (p, g, w) ∈ cs := SharpCheck.mem_sortCands.mpr hg
        rcases SharpCheck.loop_spec cs 1 (SharpCheck.sorted_sortCands _) hrun (p, g, w) hgc with
          ⟨y, hy, hyp, hyc⟩ | hchild
        ·
          have hyD : D < y.1 := FeCheck.successors_gt (SharpCheck.mem_sortCands.mp hy)
          rcases hyc with hyE | hyc
          · simp only at hyp; omega
          · exact hcut (y.1 - 1) (by omega) (by simp only at hyp; omega)
              (fun q hq hHq => by have := hpmin q hq hHq; simp only at hyp; omega) hyc
        ·
          have hK' : X.filter (· ≤ p) = insert p K := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_insert, hKdef]
            constructor
            · rintro ⟨hxX, hxp⟩
              by_cases hxH : x ≤ H
              · exact Or.inr ⟨hxX, hxH⟩
              · left; have := hpmin x hxX (by omega); omega
            · rintro (rfl | ⟨hxX, hxH⟩)
              · exact ⟨hpX, le_rfl⟩
              · exact ⟨hxX, by omega⟩
          refine ih _ _ _ _ _ hchild ⟨Nat.mul_pos hden (by omega), ?_, ?_, ?_, ?_⟩
          · simp only
            rw [hK', weight_insert' hpK, ← hw]
            have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
            push_cast
            field_simp
          · simp only [update]
            refine List.nodup_cons.mpr ⟨?_, hnd.filter _⟩
            intro hm
            have h := List.mem_toFinset.mpr (List.mem_of_mem_filter hm)
            rw [hts] at h
            exact hpK (Finset.mem_filter.mp h).1
          · simp only
            rw [hK']
            have ht := tops_insert c.prime hKX hpX hpK hlt hU hshift
            change tops (insert p K) = _ at ht
            rw [ht]
            ext t
            have hm : t ∈ ts ↔ t ∈ tops K := by
              rw [← List.mem_toFinset, hts]
            simp only [update, List.toFinset_cons, List.toFinset_filter, Finset.mem_insert,
              Finset.mem_filter, List.mem_toFinset, Bool.not_eq_true', List.contains_eq_mem,
              decide_eq_false_iff_not, hgU, hm]
          · simp only
            rw [hK']
            unfold spent at hsp ⊢
            rw [Finset.sum_insert hpK]
            omega
      ·
        push Not at hex
        exact hcut E hDE hEB (fun q hq hHq => hex q hq hHq) (by rw [hfE, Bool.or_true])

theorem root_inv {s v B : ℕ} {X : Finset ℕ} (c : Data s v B X) : Inv X 1 1 [] 4 0 := by
  have hK : X.filter (· ≤ 4) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_le]
    intro hx
    have hp := c.prime x hx
    have h4 : x ≠ 4 := by rintro rfl; exact absurd hp.1 (by decide)
    omega
  refine ⟨by norm_num, ?_, List.nodup_nil, ?_, ?_⟩
  · rw [hK, weight, Finset.prod_empty]; norm_num
  · rw [hK]; rfl
  · rw [hK]; rfl

def Refuted (C : Cfg) (st : TernaryCheck.State) : Prop :=
  ∀ X : Finset ℕ, Data C.s C.v C.B X → CutOK C X →
    Inv X st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 → False

theorem refuted_of_run {C : Cfg} (hv : 1 ≤ C.v) {fr : SharpCheck.Frontier}
    (hfr : ∀ st ∈ fr, Refuted C st) {st : TernaryCheck.State}
    (h : FeCheck.run C fr 96 st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 ≠ 0) : Refuted C st :=
  fun X c cut hI => run_sound c hv cut fr (fun st' hs => hfr st' hs X c cut) 96 _ _ _ _ _ h hI

theorem false_of_refuted {C : Cfg} (hcut : ∀ X, Data C.s C.v C.B X → CutOK C X)
    (h : Refuted C FeCheck.rootState) {X : Finset ℕ} (c : Data C.s C.v C.B X) : False :=
  h X c (hcut X c) (root_inv c)

end FeCert

namespace BalanceProfile

open TernaryPaths
open TernarySupport (tops spent)
end BalanceProfile

namespace BalanceProfile

open TernaryPaths
open TernarySupport (tops spent)
open SharpCheck (parentsOf bestAt sortCands attachSum)
open TernaryCheck (Cand)
private theorem ble_decide (x y : ℕ) : Nat.ble x y = decide (x ≤ y) := by
  by_cases h : x ≤ y
  · simp [h, Nat.ble_eq_true_of_le h]
  · simpa [h] using TernaryCheck.ble_false h

theorem mem_parentsOf {q t j : ℕ} {g : List ℕ} {cs : List Cand}
    (hm : (q,g,j) ∈ cs) (ht : g.max? = some t) : q ∈ parentsOf t cs := by
  exact List.mem_filterMap.mpr ⟨(q,g,j), hm, by simp [ht]⟩

theorem pairwise_parentsOf (t : ℕ) {cs : List Cand}
    (hs : cs.Pairwise (fun a b => a.1 ≤ b.1)) : (parentsOf t cs).Pairwise (· ≤ ·) := by
  induction cs with
  | nil => simp [parentsOf]
  | cons a cs ih =>
    obtain ⟨ha, hcs⟩ := List.pairwise_cons.mp hs
    by_cases h : (a.2.1.max? == some t) = true
    · simp only [parentsOf, List.filterMap_cons, h, cond_true, List.pairwise_cons]
      refine ⟨?_, ih hcs⟩
      intro z hz
      obtain ⟨b, hb, hval⟩ := List.mem_filterMap.mp hz
      cases hbval : (b.2.1.max? == some t) <;>
        simp only [hbval, cond_true, cond_false, reduceCtorEq, Option.some.injEq] at hval
      exact hval ▸ ha b hb
    · simpa [parentsOf, h] using ih hcs

theorem bestAt_ge_start (P : ℕ) (pm : ℕ → ℕ) (n : ℕ) (rs : List ℕ) (b : ℕ) :
    b ≤ bestAt P pm n rs b := by
  induction rs generalizing b with
  | nil => exact le_rfl
  | cons x xs ih =>
    by_cases h : x ≤ n
    · simpa [bestAt,ble_decide,h] using ih b
    · by_cases hc : SharpCheck.cdiv (2*P) (x+1) ≤ b
      · simp [bestAt,ble_decide,h,hc]
      · simpa [bestAt,ble_decide,h,hc] using (le_max_left b (pm x)).trans (ih _)

theorem bestAt_covers {X : Finset ℕ} (c : Support X) {P n q : ℕ} {pm : ℕ → ℕ}
    (hq : q ∈ X) (hn : n < q) (hw : (P:ℚ) * mass X q ≤ pm q) (rs : List ℕ)
    (hs : rs.Pairwise (· ≤ ·)) (hm : q ∈ rs) (b : ℕ) :
    (P:ℚ) * mass X q ≤ bestAt P pm n rs b := by
  induction rs generalizing b with
  | nil => simp at hm
  | cons r rs ih =>
    obtain ⟨hr, hsorted⟩ := List.pairwise_cons.mp hs
    by_cases h : r ≤ n
    · have htail : q ∈ rs := (List.mem_cons.mp hm).resolve_left (by omega)
      simpa [bestAt,ble_decide,h] using ih hsorted htail b
    · by_cases hc : SharpCheck.cdiv (2*P) (r+1) ≤ b
      · have hrq : r ≤ q := by
          rcases List.mem_cons.mp hm with rfl | hmem
          · rfl
          · exact hr _ hmem
        have he : r-1 < q := by omega
        have hb := mass_le_free (P := P) c hq he
        have hden : r-1+2 = r+1 := by omega
        rw [hden] at hb
        simpa [bestAt,ble_decide,h,hc] using hb.trans (by exact_mod_cast hc : (TernaryPaths.cdiv (2*P) (r+1) : ℚ) ≤ b)
      · simp only [bestAt, ble_decide, h, hc, decide_false, cond_false]
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hw.trans (by exact_mod_cast (le_max_right b (pm q)).trans (bestAt_ge_start ..))
        · exact ih hsorted hm _

theorem attachSum_eq (P : ℕ) (pm : ℕ → ℕ) (E n : ℕ) (cs : List Cand) {ts : List ℕ}
    (hd : ts.Nodup) :
    attachSum P pm E n (ts.map (fun t => parentsOf t cs)) =
    ∑ t ∈ ts.toFinset, bestAt P pm n (parentsOf t cs) (SharpCheck.cdiv (2*P) (E+2)) := by
  induction ts with
  | nil => simp [attachSum]
  | cons t ts ih =>
    obtain ⟨ht, hts⟩ := List.nodup_cons.mp hd
    simpa [attachSum, ht] using congrArg
      (fun a => bestAt P pm n (parentsOf t cs) (SharpCheck.cdiv (2*P) (E+2)) + a) (ih hts)

end BalanceProfile

namespace BalanceProfile

open TernarySupport (weight tops)
open TernaryPaths
open SharpCheck (Cfg)
end BalanceProfile

namespace TernaryCheck

end TernaryCheck

namespace TernaryCert
open TernaryData

end TernaryCert

namespace BalanceProfile

open TernaryPaths
open TernarySupport (spent)
open SharpCheck (Cfg)
end BalanceProfile

open scoped BigOperators

namespace FeCert

open TernaryPaths
open TernarySupport (weight tops spent)
open SharpCheck (Cfg parentsOf bestAt sortCands attachSum)
theorem bottom_cost_le {X : Finset ℕ} {v n q : ℕ} (hv : 1 ≤ v) (hbudget : spent X ≤ v - 1)
    (hq : q ∈ bottoms X n) : spent (X.filter (· ≤ n)) + (q+1).factorization 3 + 1 ≤ v := by
  classical
  obtain ⟨hqX, hnq, -⟩ := mem_bottoms hq
  have hnot : q ∉ X.filter (· ≤ n) := fun h => by have := (Finset.mem_filter.mp h).2; omega
  have hsub : insert q (X.filter (· ≤ n)) ⊆ X :=
    Finset.insert_subset hqX (Finset.filter_subset _ _)
  have h := Finset.sum_le_sum_of_subset (f := fun r => (r+1).factorization 3) hsub
  rw [Finset.sum_insert hnot] at h
  unfold spent at hbudget ⊢
  omega

section Leaves
variable {X : Finset ℕ}

theorem leaf_sum_le (c : Support X) {v B n P : ℕ} (hv : 1 ≤ v)
    (hbudget : spent X ≤ v - 1) (_hn : n ≤ B)
    {w : ℕ → ℕ} (hw : ∀ q ∈ X, (P:ℚ) * mass X q ≤ w q) {items : List (ℕ × ℕ)}
    (hcov : ∀ q ∈ X, n < q → q ≤ B → bigChild q = 0 →
      spent (X.filter (· ≤ n)) + (q+1).factorization 3 + 1 ≤ v →
      (q, (q+1).factorization 3) ∈ items) :
    (P:ℚ) * ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q ≤
      ((knapBest w (v - 1 - spent (X.filter (· ≤ n))) items +
        beyond P B (v - 1 - spent (X.filter (· ≤ n))) : ℕ) : ℚ) := by
  classical
  set K := X.filter (· ≤ n) with hKdef
  set Lf := (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0)
  set S := Lf.filter (· ≤ B)
  set G := Lf.filter (fun q => ¬ q ≤ B)
  have hLf {q} (hq : q ∈ Lf) : q ∈ bottoms X n ∧ bigChild q = 0 := by
    obtain ⟨hb, h0⟩ := Finset.mem_filter.mp hq
    exact ⟨hb, by simpa using h0⟩
  have hS {q} (hq : q ∈ S) : q ∈ bottoms X n ∧ bigChild q = 0 ∧ q ≤ B := by
    obtain ⟨hl, hB⟩ := Finset.mem_filter.mp hq
    exact ⟨(hLf hl).1, (hLf hl).2, hB⟩
  have hG {q} (hq : q ∈ G) : q ∈ bottoms X n ∧ bigChild q = 0 ∧ B < q := by
    obtain ⟨hl, hB⟩ := Finset.mem_filter.mp hq
    exact ⟨(hLf hl).1, (hLf hl).2, by omega⟩
  have hdisj {F : Finset ℕ} (hF : ∀ q ∈ F, q ∈ bottoms X n) : Disjoint K F :=
    Finset.disjoint_left.mpr (fun q hqK hqF => by
      have := (mem_bottoms (hF q hqF)).2.1
      have := (Finset.mem_filter.mp hqK).2
      omega)

  have hSsum : ∑ q ∈ S, (q+1).factorization 3 ≤ v - 1 - spent K := by
    have hsub : K ∪ S ⊆ X := by
      intro t ht
      rcases Finset.mem_union.mp ht with h | h
      · exact (Finset.mem_filter.mp h).1
      · exact (mem_bottoms (hS h).1).1
    have h1 : spent (K ∪ S) ≤ spent X := Finset.sum_le_sum_of_subset hsub
    have h2 := spent_union (hdisj (fun q hq => (hS hq).1))
    omega
  have hknap : ∑ q ∈ S, w q ≤ knapBest w (v - 1 - spent K) items :=
    sum_le_knapBest (cost := fun q => (q+1).factorization 3)
      (fun q hq => hcov q (mem_bottoms (hS hq).1).1 (mem_bottoms (hS hq).1).2.1 (hS hq).2.2
        (hS hq).2.1 (bottom_cost_le hv hbudget (hS hq).1)) hSsum
  have hSq : (P:ℚ) * ∑ q ∈ S, mass X q ≤ (knapBest w (v - 1 - spent K) items : ℚ) := by
    rw [Finset.mul_sum]
    calc ∑ q ∈ S, (P:ℚ) * mass X q ≤ ∑ q ∈ S, (w q : ℚ) :=
          Finset.sum_le_sum (fun q hq => hw q (mem_bottoms (hS hq).1).1)
      _ = ((∑ q ∈ S, w q : ℕ) : ℚ) := by push_cast; rfl
      _ ≤ _ := by exact_mod_cast hknap

  have hGsum : ∑ q ∈ G, (q+1).factorization 3 ≤ v - 1 - spent K := by
    have hsub : K ∪ G ⊆ X := by
      intro t ht
      rcases Finset.mem_union.mp ht with h | h
      · exact (Finset.mem_filter.mp h).1
      · exact (mem_bottoms (hG h).1).1
    have h1 : spent (K ∪ G) ≤ spent X := Finset.sum_le_sum_of_subset hsub
    have h2 := spent_union (hdisj (fun q hq => (hG hq).1))
    omega
  have hGm := leaf_mass_le c (N := B) (F := G) (fun q hq => (mem_bottoms (hG hq).1).1)
    (fun q hq => (hG hq).2.1) (fun q hq => (hG hq).2.2) hGsum
  have hGq : (P:ℚ) * ∑ q ∈ G, mass X q ≤ (beyond P B (v - 1 - spent K) : ℚ) := by
    calc (P:ℚ) * ∑ q ∈ G, mass X q ≤ P * (4 * (((v - 1 - spent K : ℕ) : ℚ) + 1) / ((B:ℚ) + 2)) :=
          mul_le_mul_of_nonneg_left hGm (by positivity)
      _ = ((4 * P * (v - 1 - spent K + 1) : ℕ) : ℚ) / ((B + 2 : ℕ) : ℚ) := by push_cast; ring
      _ ≤ _ := le_cdiv (by omega)
  rw [← Finset.sum_filter_add_sum_filter_not Lf (· ≤ B), mul_add]
  push_cast
  linarith

end Leaves

theorem leafOf_eq {s v bits sp n : ℕ} (hsp : sp ≤ v - 1) (hv : 1 ≤ v) :
    ∃ ℓ' : List (ℕ × ℕ),
      (∀ x ∈ FeCheck.leaves (2^bits) (v - sp), n < x.1 → x ∈ ℓ') ∧
      (FeCheck.cfgOf s v bits (FeCheck.tablesOf v bits)).leaf sp n =
        beyond (2^(bits+40)) (2^bits) (v - 1 - sp) +
          knapBest (FeCheck.pmOf bits) (v - 1 - sp) ℓ' := by
  obtain ⟨ℓ', hsub, hval⟩ := SharpLeafSound.leafAt_suffix (FeCheck.pmOf bits) (v - 1 - sp)
    (beyond (2^(bits+40)) (2^bits) (v - 1 - sp)) n (FeCheck.leaves (2^bits) (v - sp))
  refine ⟨ℓ', hsub, ?_⟩
  have htab : (FeCheck.tablesOf v bits).getD sp ([], 0) =
      FeCheck.leafTable v bits (2^(bits+40)) (FeCheck.pmOf bits) sp := by
    unfold FeCheck.tablesOf FeCheck.leafTables
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    rfl
  show SharpCheck.leafOf (FeCheck.tablesOf v bits) sp n = _
  unfold SharpCheck.leafOf
  rw [htab]
  unfold FeCheck.leafTable
  simp only []
  rw [SharpLeafSound.suffixTab_eq]
  exact hval

theorem leaf_sound {s v bits n sp : ℕ} {X : Finset ℕ} (c : Data s v (2^bits) X)
    (hv : 1 ≤ v) (hn : n ≤ 2^bits) (hsp : sp ≤ spent (X.filter (· ≤ n))) :
    ((2^(bits+40) : ℕ) : ℚ) * ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q ≤
      ((FeCheck.cfgOf s v bits (FeCheck.tablesOf v bits)).leaf sp n : ℚ) := by
  classical
  set spK := spent (X.filter (· ≤ n)) with hspK
  have cs : Support X := c.support
  have hK : spK ≤ v - 1 := by
    refine le_trans ?_ c.budget
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hkeep : ∀ y ∈ X, FeCheck.keep y = true := fun y hy =>
    FeCheck.keep_of_prime (c.prime y hy).1 (c.prime y hy).2 (c.excl y hy)
  have hw : ∀ q ∈ X, ((2^(bits+40) : ℕ) : ℚ) * mass X q ≤ FeCheck.pmOf bits q := fun q hq =>
    FeCheck.pm_le cs hkeep bits (by have := (c.prime q hq).2; omega)
  obtain ⟨ℓ', hsub, hval⟩ := leafOf_eq (s := s) (bits := bits) (n := n) (show sp ≤ v - 1 by omega) hv
  have hcov : ∀ q ∈ X, n < q → q ≤ 2^bits → bigChild q = 0 →
      spK + (q+1).factorization 3 + 1 ≤ v → (q, (q+1).factorization 3) ∈ ℓ' := by
    intro q hq hnq hqB h0 hcost
    refine hsub _ ?_ hnq
    have hsh := shift_eq cs hq
    rw [odd3_eq_empty h0, Finset.prod_empty, mul_one] at hsh
    have hqo := c.prime q hq
    have h2 : 2 ∣ q + 1 := even_iff_two_dvd.mp ((hqo.1.odd_of_ne_two (by omega)).add_one)
    have ha : 1 ≤ (q+1).factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2
    exact FeCheck.mem_leaves ha hsh hqB (hkeep q hq) (by omega)
  have hnode := leaf_sum_le cs hv c.budget hn hw hcov
  have hmono : knapBest (FeCheck.pmOf bits) (v - 1 - spK) ℓ' +
      beyond (2^(bits+40)) (2^bits) (v - 1 - spK) ≤
      beyond (2^(bits+40)) (2^bits) (v - 1 - sp) + knapBest (FeCheck.pmOf bits) (v - 1 - sp) ℓ' := by
    have h1 := SharpLeafSound.knapBest_mono (FeCheck.pmOf bits)
      (show v - 1 - spK ≤ v - 1 - sp by omega) ℓ'
    have h2 := SharpLeafSound.beyond_mono (2^(bits+40)) (2^bits)
      (show v - 1 - spK ≤ v - 1 - sp by omega)
    omega
  rw [hval]
  refine hnode.trans ?_
  exact_mod_cast hmono

private theorem shift_even_cost {q : ℕ} (hq : q.Prime) (h3 : 3 < q) :
    1 ≤ (q+1).factorization 2 :=
  Nat.prime_two.factorization_pos_of_dvd (by omega)
    (even_iff_two_dvd.mp ((hq.odd_of_ne_two (by omega)).add_one))

theorem attach_cover_of_spent_le {s v B D n E q sp : ℕ} {X : Finset ℕ} (c : Data s v B X)
    (hv : 1 ≤ v) (hn : n ≤ B) (hD : D ≤ n) (hE : E ≤ B)
    (hsp : sp ≤ spent (X.filter (· ≤ n)))
    {ts : List ℕ} (hnd : ts.Nodup) (hts : ts.toFinset = tops (X.filter (· ≤ n)))
    (hq : q ∈ bottoms X n) (h0 : bigChild q ≠ 0) (hsmall : q ≤ E) :
    ∃ g : List ℕ, (q, g, (q+1).factorization 3) ∈
      FeCheck.successors ts D E (v - sp) ∧
      g.max? = some (bigChild q) := by
  classical
  let support : Support X := c.support
  obtain ⟨qx, hnq, _⟩ := mem_bottoms hq
  obtain ⟨hb, hmax, hsub, hshift⟩ := bottom_attach support hq h0
  have cost := bottom_cost_le hv c.budget hq
  have hpos (t : ℕ) (ht : t ∈ ts) : 1 ≤ t := by
    have h := List.mem_toFinset.mpr ht
    rw [hts] at h
    have hxp := (c.prime t (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).2
    omega
  have keep := FeCheck.keep_of_prime (c.prime q qx).1 (c.prime q qx).2 (c.excl q qx)
  obtain ⟨g, hm, hg⟩ := FeCheck.successors_mem hnd hpos (hts.symm ▸ hsub)
    (shift_even_cost (c.prime q qx).1 (c.prime q qx).2) hshift (hD.trans_lt hnq) hsmall
    (by omega : (q+1).factorization 3 < v - sp) keep
  refine ⟨g, hm, List.max?_eq_some_iff.mpr ⟨(hg _).mpr hb, ?_⟩⟩
  exact fun t ht => hmax t ((hg t).mp ht)

theorem sharp_attach_sum {s v B D n E P sp : ℕ} {X : Finset ℕ} (c : Data s v B X)
    (hv : 1 ≤ v) (hn : n ≤ B) (hD : D ≤ n) (hE : E ≤ B)
    (hsp : sp ≤ spent (X.filter (· ≤ n)))
    {ts : List ℕ} (hd : ts.Nodup) (hts : ts.toFinset = tops (X.filter (· ≤ n)))
    {pm : ℕ → ℕ} (hw : ∀ q ∈ X, (P:ℚ) * mass X q ≤ pm q) :
    (P:ℚ) * ∑ q ∈ (bottoms X n).filter (fun q => bigChild q ≠ 0), mass X q ≤
      attachSum P pm E n (ts.map (fun t => parentsOf t
        (sortCands (FeCheck.successors ts D E (v - sp))))) := by
  classical
  let cands := FeCheck.successors ts D E (v - sp)
  let M (t : ℕ) := bestAt P pm n (parentsOf t (sortCands cands)) (SharpCheck.cdiv (2*P) (E+2))
  let support : Support X := c.support
  have hbound (q : ℕ) (hq : q ∈ bottoms X n) (h0 : bigChild q ≠ 0) :
      (P:ℚ) * mass X q ≤ M (bigChild q) := by
    have qx := (mem_bottoms hq).1
    by_cases hsmall : q ≤ E
    · obtain ⟨g, hm, hmax⟩ := attach_cover_of_spent_le c hv hn hD hE hsp hd hts hq h0 hsmall
      apply BalanceProfile.bestAt_covers support qx (mem_bottoms hq).2.1 (hw q qx) _
        (BalanceProfile.pairwise_parentsOf _ (SharpCheck.sorted_sortCands cands))
      exact BalanceProfile.mem_parentsOf (SharpCheck.mem_sortCands.mpr hm) hmax
    · exact (mass_le_free support qx (by omega : E < q)).trans (by
        exact_mod_cast BalanceProfile.bestAt_ge_start P pm n (parentsOf (bigChild q) (sortCands cands))
          (SharpCheck.cdiv (2*P) (E+2)))
  rw [Finset.mul_sum, BalanceProfile.attachSum_eq _ _ _ _ _ hd, hts, Nat.cast_sum]
  exact attach_sum_le support n (f := fun q => (P:ℚ) * mass X q) (M := fun t => (M t : ℚ))
    (fun _ => by positivity) hbound

theorem refute_massCut {C : Cfg} {X : Finset ℕ} (c : Data C.s C.v C.B X)
    {num den n m : ℕ} (hd : 0 < den) (hw : (num:ℚ)/den = weight (X.filter (· ≤ n)))
    (hm : (C.P:ℚ) * ∑ q ∈ bottoms X n, mass X q ≤ m)
    (hcut : SharpCheck.massCut C num den m = true) : False := by
  simp only [SharpCheck.massCut, Bool.and_eq_true, Nat.blt_eq] at hcut
  obtain ⟨hmP, hi⟩ := hcut
  have hP : (0:ℚ) < C.P := by exact_mod_cast (show 0 < C.P by omega)
  have hden : (0:ℚ) < den := by exact_mod_cast hd
  have hmlt : (m:ℚ) / C.P < 1 := (div_lt_one hP).mpr (by exact_mod_cast hmP)
  apply refute_additive (n := n) c.support c.window.1
    ((le_div_iff₀ hP).mpr (by linarith only [hm])) hmlt
  have hiq : (num:ℚ) * C.P * ((2:ℚ)^C.s * ((2:ℚ)^C.bits+1)) <
      (den:ℚ) * ((3:ℚ)^C.v * (2:ℚ)^C.bits) * ((C.P:ℚ)-m) := by
    unfold Cfg.lden Cfg.lnum at hi
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add,
      Nat.cast_one, Nat.cast_ofNat, Nat.cast_sub hmP.le] using
      (Nat.cast_lt (α := ℚ)).mpr hi
  rw [← hw]
  unfold BalanceProfile.target Cfg.B
  push_cast
  field_simp
  nlinarith only [hiq]

theorem refute_forcesNext {C : Cfg} {X : Finset ℕ} (c : Data C.s C.v C.B X)
    {num den n t sp : ℕ} (hd : 0 < den) (hw : (num:ℚ)/den = weight (X.filter (· ≤ n)))
    (ht : t = (tops (X.filter (· ≤ n))).card)
    (hleaf : (C.P:ℚ) * ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q ≤
      C.leaf sp n) (hcut : SharpCheck.forcesNext C num den t sp n = true) : False := by
  simp only [SharpCheck.forcesNext, Bool.and_eq_true, Nat.blt_eq] at hcut
  obtain ⟨⟨htn, hlP⟩, hi⟩ := hcut
  have hP : (0:ℚ) < C.P := by exact_mod_cast (show 0 < C.P by omega)
  have hn : (0:ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have hden : (0:ℚ) < den := by exact_mod_cast hd
  let support : Support X := c.support
  have hatt := attach_sum_le support n (f := mass X) (M := fun _ => 2 / (n:ℚ))
    (fun _ => by positivity) (fun q hq _ => by
      obtain ⟨hqx, hnq, _⟩ := mem_bottoms hq
      apply (mass_le_two support q (by omega)).trans
      apply div_le_div_of_nonneg_left (by norm_num) hn
      exact_mod_cast (show n ≤ q+1 by omega))
  simp only [Finset.sum_const, nsmul_eq_mul, ← ht] at hatt
  have hA : (t:ℚ) * (2/n) < 1 := by
    rw [mul_div_assoc', div_lt_one hn]
    exact_mod_cast (show t * 2 < n by omega)
  have hL : (C.leaf sp n:ℚ) / C.P < 1 := (div_lt_one hP).mpr (by exact_mod_cast hlP)
  apply refute_split support c.window.1 hatt hA
    ((le_div_iff₀ hP).mpr (by linarith only [hleaf])) hL
  unfold Cfg.lden Cfg.lnum at hi
  have hiq := (Nat.cast_lt (α := ℚ)).mpr hi
  push_cast [Nat.cast_sub htn.le, Nat.cast_sub hlP.le] at hiq
  rw [← hw]
  unfold BalanceProfile.target Cfg.B
  push_cast
  field_simp
  nlinarith only [hiq]

theorem refute_attachCut {C : Cfg} {X : Finset ℕ} (c : Data C.s C.v C.B X)
    {num den D n E sp : ℕ} (hd : 0 < den) (hw : (num:ℚ)/den = weight (X.filter (· ≤ n)))
    (hv : 1 ≤ C.v) (hn : n ≤ C.B) (hD : D ≤ n) (hE : E ≤ C.B)
    (hsp : sp ≤ TernarySupport.spent (X.filter (· ≤ n)))
    {ts : List ℕ} (hnd : ts.Nodup) (hts : ts.toFinset = tops (X.filter (· ≤ n)))
    (hpm : ∀ q ∈ X, (C.P:ℚ) * mass X q ≤ C.pm q)
    (hleaf : (C.P:ℚ) * ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q ≤
      C.leaf sp n)
    (hcut : SharpCheck.attachCut C num den sp
      (ts.map (fun t => SharpCheck.parentsOf t (SharpCheck.sortCands
        (FeCheck.successors ts D E (C.v - sp)))))
      E n = true) : False := by
  apply refute_massCut c hd hw _ hcut
  have ha := sharp_attach_sum c hv hn hD hE hsp hnd hts hpm
  rw [← Finset.sum_filter_add_sum_filter_not (bottoms X n) (fun q => bigChild q ≠ 0), mul_add]
  push_cast
  linarith only [ha, hleaf]

theorem cutOK_of_bounds {C : Cfg} {X : Finset ℕ} (c : Data C.s C.v C.B X) (hv : 1 ≤ C.v)
    (hpm : ∀ q ∈ X, (C.P:ℚ) * mass X q ≤ C.pm q)
    (hL : ∀ n < C.B, (C.P:ℚ) *
      ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q ≤
      C.leaf (spent (X.filter (· ≤ n))) n) : CutOK C X := by
  constructor
  · intro num den ts n sp hi hn hcut
    obtain ⟨hd, hw, hnd, ht, rfl⟩ := hi
    apply refute_forcesNext c hd hw _ (hL n hn) hcut
    rw [← ht, List.toFinset_card_of_nodup hnd]
  · intro num den ts n sp D E hi hD hn hE hcut
    obtain ⟨hd, hw, hnd, ht, rfl⟩ := hi
    exact refute_attachCut c hd hw hv hn.le hD hE.le le_rfl hnd ht hpm (hL n hn) hcut

abbrev oddCfg (s v bits : ℕ) : Cfg := FeCheck.cfgOf s v bits (FeCheck.tablesOf v bits)

theorem odd_cuts {s v bits : ℕ} {X : Finset ℕ} (c : Data s v (2^bits) X) (hv : 1 ≤ v) :
    CutOK (oddCfg s v bits) X := by
  refine cutOK_of_bounds c hv (fun q hq => ?_) (fun _ hn => leaf_sound c hv hn.le le_rfl)
  apply FeCheck.pm_le (X := X) c.support
  · intro y hy
    exact FeCheck.keep_of_prime (c.prime y hy).1 (c.prime y hy).2 (c.excl y hy)
  · have := (c.prime q hq).2
    omega

theorem false_of_odd {s v bits : ℕ} (hv : 1 ≤ v)
    (hr : Refuted (oddCfg s v bits) FeCheck.rootState) {X : Finset ℕ}
    (c : Data s v (2^bits) X) : False :=
  false_of_refuted (C := oddCfg s v bits) (fun _ c => odd_cuts c hv) hr c

end FeCert

namespace FeFast

abbrev Cand := Nat × List Nat × Nat

abbrev State := Nat × Nat × List Nat × Nat × Nat

universe u

noncomputable section

abbrev sel {α : Sort u} (c : Bool) (t e : α) : α := Bool.rec (motive := fun _ => α) e t c

def powModAuxF (b m f : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => Nat.mod 1 m)
    (fun _ ih e => sel (Nat.beq e 0) (Nat.mod 1 m)
      (Nat.mod (Nat.mul (Nat.pow (ih (Nat.div e 256)) 256) (Nat.pow b (Nat.mod e 256))) m))
    f

def powModF (b e m : Nat) : Nat := powModAuxF b m (Nat.succ e) e

def fermatF (b r : Nat) : Bool := sel (Nat.beq r b) true (Nat.beq (powModF b (Nat.sub r 1) r) 1)

def notExcl (r : Nat) : Bool :=
  sel (Nat.beq r 23) false (sel (Nat.beq r 137) false (sel (Nat.beq r 547) false true))

def keepF (r : Nat) : Bool :=
  sel (Nat.blt 3 r)
    (sel (sel (Nat.blt 547 r) true (notExcl r))
      (sel (fermatF 2 r) (sel (fermatF 3 r) (sel (fermatF 5 r) (fermatF 7 r) false) false) false)
      false)
    false

def keepLit (r : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) false (fun n _ => sel (keepF (Nat.succ n)) true false) r

def cdivF (a b : Nat) : Nat := Nat.div (Nat.sub (Nat.add a b) 1) b

def maxF (a b : Nat) : Nat := sel (Nat.ble a b) b a

def minF (a b : Nat) : Nat := sel (Nat.ble a b) a b

def scanF (P L r : Nat) (f : Nat → Nat) (n : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat)
    (fun acc => maxF acc (cdivF P (Nat.mul (Nat.add L 1) r)))
    (fun n ih acc =>
      sel (Nat.ble (cdivF P (Nat.mul r (Nat.sub L n))) acc) acc
        (ih (sel (keepLit (Nat.sub (Nat.mul (Nat.mul 2 r) (Nat.sub L n)) 1))
          (maxF acc (f (Nat.sub (Nat.mul (Nat.mul 2 r) (Nat.sub L n)) 1))) acc)))
    n

def pathMassF (P L d : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat)
    (fun r => cdivF (Nat.mul 2 P) (Nat.add r 1))
    (fun _ ih r => cdivF (Nat.add P (Nat.mul r (scanF P L r ih L 0))) (Nat.add r 1))
    d

def pmLit (P r : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (pathMassF P 4 3 0)
    (fun k _ => Nat.add (pathMassF P 4 3 (Nat.succ k)) 0) r

def leafAtF (ents : List (Nat × Nat)) (last n : Nat) : Nat :=
  List.rec (motive := fun _ => Nat) last (fun e _ ih => sel (Nat.ble e.1 n) ih e.2) ents

def getTab (tabs : List (List (Nat × Nat) × Nat)) (sp : Nat) : List (Nat × Nat) × Nat :=
  List.rec (motive := fun _ => Nat → List (Nat × Nat) × Nat) (fun _ => ([], 0))
    (fun x _ ih k => Nat.rec (motive := fun _ => List (Nat × Nat) × Nat) x (fun k' _ => ih k') k)
    tabs sp

def leafF (tabs : List (List (Nat × Nat) × Nat)) (sp n : Nat) : Nat :=
  (fun t => leafAtF t.1 t.2 n) (getTab tabs sp)

def emitW (D N : Nat) (g : List Nat) (e : Nat) (f : Nat) : Nat → List Cand → List Cand :=
  Nat.rec (motive := fun _ => Nat → List Cand → List Cand)
    (fun _ acc => acc)
    (fun _ ih w acc =>
      sel (Nat.blt (Nat.add N 1) w) acc
        (sel (Nat.ble w (Nat.add D 1)) (ih (Nat.mul 2 w) acc)
          (ih (Nat.mul 2 w) (sel (keepLit (Nat.sub w 1)) ((Nat.sub w 1, g, e) :: acc) acc))))
    f

def jump (D w : Nat) : Nat := Nat.mul w (Nat.pow 2 (Nat.log2 (Nat.div (Nat.add D 1) w)))

def emitV (D N : Nat) (g : List Nat) (f : Nat) : Nat → Nat → List Cand → List Cand :=
  Nat.rec (motive := fun _ => Nat → Nat → List Cand → List Cand)
    (fun _ _ acc => acc)
    (fun _ ih e m acc =>
      sel (Nat.blt (Nat.add N 1) (Nat.mul 2 m)) acc
        (ih (Nat.add e 1) (Nat.mul 3 m) (emitW D N g e (Nat.add N 2) (jump D (Nat.mul 2 m)) acc)))
    f

def subsets (D N b : Nat) (ts : List Nat) : Nat → List Nat → List Cand → List Cand :=
  List.rec (motive := fun _ => Nat → List Nat → List Cand → List Cand)
    (fun _ _ acc => acc)
    (fun t _ ih m g acc =>
      ih m g
        (sel (Nat.blt (Nat.add N 1) (Nat.mul 2 (Nat.mul m t))) acc
          (ih (Nat.mul m t) (t :: g) (emitV D N (t :: g) b 0 (Nat.mul m t) acc))))
    ts

def successors (ts : List Nat) (D N b : Nat) : List Cand :=
  subsets D N b ts 1 [] (emitV D N [] b 0 1 [])

def insCand (x : Cand) (l : List Cand) : List Cand :=
  List.rec (motive := fun _ => List Cand) [x]
    (fun y ys ih => sel (Nat.ble x.1 y.1) (x :: y :: ys) (y :: ih)) l

def sortCands (cs : List Cand) : List Cand :=
  List.rec (motive := fun _ => List Cand) [] (fun x _ ih => insCand x ih) cs

def foldMax (a : Nat) (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun acc => acc) (fun x _ ih acc => ih (maxF acc x)) l a

def isMax (t : Nat) (g : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a as _ => Nat.beq (foldMax a as) t) g

def parentsOf (t : Nat) (cs : List Cand) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun c _ ih => sel (isMax t c.2.1) (c.1 :: ih) ih) cs

def bestAt (P : Nat) (pm : Nat → Nat) (n : Nat) (rs : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun best => best)
    (fun r _ ih best =>
      sel (Nat.ble r n) (ih best)
        (sel (Nat.ble (cdivF (Nat.mul 2 P) (Nat.add r 1)) best) best (ih (maxF best (pm r)))))
    rs

def attachSum (P : Nat) (pm : Nat → Nat) (PE n : Nat) (cs : List Cand) (tops : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0
    (fun t _ ih => Nat.add (bestAt P pm n (parentsOf t cs) (cdivF (Nat.mul 2 P) (Nat.add PE 2))) ih)
    tops

structure K where
  P : Nat
  B : Nat
  tnum : Nat
  tden : Nat
  lnum : Nat
  lden : Nat
  v : Nat

def forcesNext (k : K) (leaf : Nat → Nat → Nat) (num den t sp n : Nat) : Bool :=
  sel (Nat.blt (Nat.mul 2 t) n)
    (sel (Nat.blt (leaf sp n) k.P)
      (Nat.blt (Nat.mul (Nat.mul (Nat.mul num n) k.P) k.lden)
        (Nat.mul (Nat.mul (Nat.mul den k.lnum) (Nat.sub n (Nat.mul 2 t))) (Nat.sub k.P (leaf sp n))))
      false)
    false

def massCut (k : K) (num den m : Nat) : Bool :=
  sel (Nat.blt m k.P)
    (Nat.blt (Nat.mul (Nat.mul num k.P) k.lden) (Nat.mul (Nat.mul den k.lnum) (Nat.sub k.P m)))
    false

def findEnd (k : K) (leaf : Nat → Nat → Nat) (num den t sp f : Nat) : Nat → Option Nat :=
  Nat.rec (motive := fun _ => Nat → Option Nat) (fun _ => none)
    (fun _ ih E => sel (Nat.ble k.B E) none
      (sel (forcesNext k leaf num den t sp E) (some E) (ih (Nat.mul 2 E))))
    f

def memNat (g : List Nat) (t : Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => sel (Nat.beq x t) true ih) g

def lenL (ts : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.succ ih) ts

def update (tops g : List Nat) (p : Nat) : List Nat :=
  p :: List.rec (motive := fun _ => List Nat) [] (fun t _ ih => sel (memNat g t) ih (t :: ih)) tops

def eqList (a b : List Nat) : Bool :=
  List.rec (motive := fun _ => List Nat → Bool)
    (fun b => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) b)
    (fun x _ ih b => List.rec (motive := fun _ => Bool) false
      (fun y ys _ => sel (Nat.beq x y) (ih ys) false) b)
    a b

def eqState (a b : State) : Bool :=
  sel (Nat.beq a.1 b.1)
    (sel (Nat.beq a.2.1 b.2.1)
      (sel (Nat.beq a.2.2.2.1 b.2.2.2.1)
        (sel (Nat.beq a.2.2.2.2 b.2.2.2.2) (eqList a.2.2.1 b.2.2.1) false) false) false) false

def memState (fr : List State) (st : State) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => sel (eqState x st) true ih) fr

def bind0 (c : Nat) (k : Nat → Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun c' _ => k (Nat.succ c')) c

def loop (E : Nat) (cut : Nat → Bool) (rec : Nat → Nat → List Nat → Nat → Nat → Nat)
    (num den sp : Nat) (tops : List Nat) (cs : List Cand) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun acc => acc)
    (fun c _ ih acc =>
      sel (sel (Nat.blt E c.1) true (cut (Nat.sub c.1 1))) acc
        (bind0 (rec (Nat.mul num (Nat.add c.1 1)) (Nat.mul den c.1) (update tops c.2.1 c.1) c.1
            (Nat.add sp c.2.2))
          (fun n => ih (Nat.add acc n))))
    cs

def body (k : K) (pm : Nat → Nat) (leaf : Nat → Nat → Nat)
    (rec : Nat → Nat → List Nat → Nat → Nat → Nat) (num den sp : Nat) (tops : List Nat) (E : Nat)
    (cs : List Cand) : Nat :=
  (fun PE t => loop E
      (fun n => sel (massCut k num den (Nat.add (leaf sp n) (attachSum k.P pm PE n cs tops))) true
        (forcesNext k leaf num den t sp n))
      rec num den sp tops cs 1)
    (minF (Nat.sub k.B 1) (Nat.mul 8 E)) (lenL tops)

def node (k : K) (pm : Nat → Nat) (leaf : Nat → Nat → Nat) (fr : List State)
    (rec : Nat → Nat → List Nat → Nat → Nat → Nat) (num den : Nat) (tops : List Nat) (H sp : Nat) :
    Nat :=
  sel (memState fr (num, den, tops, H, sp)) 1
    (sel (Nat.ble (Nat.mul k.tnum den) (Nat.mul num k.tden)) 1
      (sel (Nat.ble (Nat.mul k.lnum den) (Nat.mul num k.lden)) 0
        ((fun D t => Option.rec (motive := fun _ => Nat) 0
            (fun E => body k pm leaf rec num den sp tops E
              (sortCands (successors tops D (minF (Nat.sub k.B 1) (Nat.mul 8 E))
                (Nat.sub k.v sp))))
            (findEnd k leaf num den t sp 128 (maxF D (Nat.add (Nat.mul 2 t) 1))))
          (maxF H (Nat.div (Nat.mul num k.tden) (Nat.sub (Nat.mul k.tnum den) (Nat.mul num k.tden))))
          (lenL tops))))

def run (k : K) (pm : Nat → Nat) (leaf : Nat → Nat → Nat) (fr : List State) (f : Nat) :
    Nat → Nat → List Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat → Nat → Nat → Nat)
    (fun _ _ _ _ _ => 0) (fun _ ih => node k pm leaf fr ih) f

def kOf (s v bits : Nat) : K :=
  { P := Nat.pow 2 (Nat.add bits 40), B := Nat.pow 2 bits, tnum := Nat.pow 3 v,
    tden := Nat.pow 2 s, lnum := Nat.mul (Nat.pow 3 v) (Nat.pow 2 bits),
    lden := Nat.mul (Nat.pow 2 s) (Nat.add (Nat.pow 2 bits) 1), v := v }

def runOf (s v bits : Nat) (tabs : List (List (Nat × Nat) × Nat)) (fr : List State)
    (num den : Nat) (tops : List Nat) (H sp : Nat) : Nat :=
  run (kOf s v bits) (pmLit (Nat.pow 2 (Nat.add bits 40))) (leafF tabs) fr 96 num den tops H sp

end

end FeFast

namespace FeFast

open TernaryCheck (ble_iff blt_iff ble_false blt_false)
theorem sel_eq {α : Sort _} (c : Bool) (t e : α) :
    Bool.rec (motive := fun _ => α) e t c = cond c t e := by cases c <;> rfl

theorem sel_cond {α : Sort _} (c : Bool) (t e : α) : sel c t e = cond c t e := by cases c <;> rfl

theorem powModAuxF_eq (b m : ℕ) : ∀ f e, e < f → powModAuxF b m f e = b ^ e % m := by
  intro f
  induction f with
  | zero => intro e he; omega
  | succ f ih =>
    intro e he
    show Bool.rec (motive := fun _ => ℕ)
      ((powModAuxF b m f (e / 256)) ^ 256 * b ^ (e % 256) % m) (1 % m) (Nat.beq e 0) = _
    rcases Nat.eq_zero_or_pos e with h0 | hpos
    · subst h0; simp
    · rw [TernaryCheck.beq_false (by omega)]
      show (powModAuxF b m f (e / 256)) ^ 256 * b ^ (e % 256) % m = _
      rw [ih (e / 256) (by omega)]
      calc (b ^ (e / 256) % m) ^ 256 * b ^ (e % 256) % m
          = ((b ^ (e / 256) % m) ^ 256 % m) * (b ^ (e % 256) % m) % m := Nat.mul_mod _ _ _
        _ = ((b ^ (e / 256)) ^ 256 % m) * (b ^ (e % 256) % m) % m := by rw [← Nat.pow_mod]
        _ = (b ^ (e / 256)) ^ 256 * b ^ (e % 256) % m := (Nat.mul_mod _ _ _).symm
        _ = b ^ e % m := by rw [← pow_mul, ← pow_add, Nat.div_add_mod']

theorem powModF_eq (b e m : ℕ) : powModF b e m = TernaryCheck.powMod b e m := by
  rw [TernaryCheck.powMod_eq]; exact powModAuxF_eq b m _ _ (Nat.lt_succ_self e)

theorem fermatF_eq (b r : ℕ) : fermatF b r = TernaryCheck.fermat b r := by
  unfold fermatF TernaryCheck.fermat
  rw [powModF_eq]
  cases Nat.beq r b <;> rfl

theorem notExcl_eq (r : ℕ) : notExcl r = !FeCheck.excl.contains r := by
  unfold notExcl
  by_cases h23 : r = 23
  · subst h23; rfl
  by_cases h137 : r = 137
  · subst h137; rfl
  by_cases h547 : r = 547
  · subst h547; rfl
  rw [TernaryCheck.beq_false h23, TernaryCheck.beq_false h137, TernaryCheck.beq_false h547]
  simp [FeCheck.excl, h23, h137, h547]

theorem keepF_eq (r : ℕ) : keepF r = FeCheck.keep r := by
  unfold keepF FeCheck.keep
  simp only [fermatF_eq, notExcl_eq]
  cases Nat.blt 3 r <;> cases Nat.blt 547 r <;> cases FeCheck.excl.contains r <;>
    cases TernaryCheck.fermat 2 r <;> cases TernaryCheck.fermat 3 r <;>
    cases TernaryCheck.fermat 5 r <;> cases TernaryCheck.fermat 7 r <;> rfl

theorem keepLit_eq (r : ℕ) : keepLit r = FeCheck.keep r := by
  cases r with
  | zero => rfl
  | succ n =>
    show Bool.rec (motive := fun _ => Bool) false true (keepF (n + 1)) = _
    rw [keepF_eq]
    cases FeCheck.keep (n + 1) <;> rfl

theorem maxF_eq (a b : ℕ) : maxF a b = max a b := by
  unfold maxF sel
  by_cases h : a ≤ b
  · rw [ble_iff.mpr h]; exact (max_eq_right h).symm
  · rw [ble_false h]; show a = max a b; exact (max_eq_left (by omega)).symm

theorem minF_eq (a b : ℕ) : minF a b = min a b := by
  unfold minF sel
  by_cases h : a ≤ b
  · rw [ble_iff.mpr h]; exact (min_eq_left h).symm
  · rw [ble_false h]; show b = min a b; exact (min_eq_right (by omega)).symm

theorem natMax_eq (a b : ℕ) : Nat.max a b = max a b := rfl
theorem natMin_eq (a b : ℕ) : Nat.min a b = min a b := rfl

theorem scanF_eq (P L r : ℕ) {f f' : ℕ → ℕ} (hf : ∀ x, f x = f' x) :
    ∀ n acc, scanF P L r f n acc = SharpCheck.scan P L r FeCheck.keep f' n acc := by
  intro n
  induction n with
  | zero =>
    intro acc
    rw [SharpCheck.scan]
    show maxF acc (cdivF P ((L + 1) * r)) = _
    rw [maxF_eq]; rfl
  | succ n ih =>
    intro acc
    rw [SharpCheck.scan]
    show Bool.rec (motive := fun _ => ℕ)
      (scanF P L r f n (Bool.rec (motive := fun _ => ℕ) acc
        (maxF acc (f (2 * r * (L - n) - 1))) (keepLit (2 * r * (L - n) - 1))))
      acc (Nat.ble (SharpCheck.cdiv P (r * (L - n))) acc) = _
    by_cases h : SharpCheck.cdiv P (r * (L - n)) ≤ acc
    · rw [if_pos h, ble_iff.mpr h]
    · rw [if_neg h, ble_false h]
      show scanF P L r f n _ = _
      rw [ih, keepLit_eq, maxF_eq, hf, sel_eq]
      cases FeCheck.keep (2 * r * (L - n) - 1) <;> rfl

theorem pathMassF_eq (P L : ℕ) : ∀ d r, pathMassF P L d r =
    SharpCheck.pathMass P L FeCheck.keep d r := by
  intro d
  induction d with
  | zero => intro r; rw [SharpCheck.pathMass]; rfl
  | succ d ih =>
    intro r
    rw [SharpCheck.pathMass]
    show cdivF (P + r * scanF P L r (pathMassF P L d) L 0) (r + 1) = _
    rw [scanF_eq P L r ih]
    rfl

theorem pmLit_eq (P r : ℕ) : pmLit P r = SharpCheck.pathMass P 4 FeCheck.keep 3 r := by
  rw [← pathMassF_eq]
  cases r <;> rfl

theorem leafAtF_eq (last n : ℕ) : ∀ ents, leafAtF ents last n = SharpCheck.leafAt ents last n := by
  intro ents
  induction ents with
  | nil => rw [SharpCheck.leafAt]; rfl
  | cons e rest ih =>
    obtain ⟨r, m⟩ := e
    rw [SharpCheck.leafAt]
    show Bool.rec (motive := fun _ => ℕ) m (leafAtF rest last n) (Nat.ble r n) = _
    rw [sel_eq, ih]

theorem getTab_eq : ∀ (tabs : List (List (ℕ × ℕ) × ℕ)) (sp : ℕ),
    getTab tabs sp = tabs.getD sp ([], 0) := by
  intro tabs
  induction tabs with
  | nil => intro sp; simp [getTab]
  | cons x xs ih =>
    intro sp
    cases sp with
    | zero => rfl
    | succ k =>
      show getTab xs k = _
      rw [ih]; simp

theorem leafF_eq (tabs : List (List (ℕ × ℕ) × ℕ)) (sp n : ℕ) :
    leafF tabs sp n = SharpCheck.leafOf tabs sp n := by
  show leafAtF (getTab tabs sp).1 (getTab tabs sp).2 n = _
  rw [getTab_eq, leafAtF_eq]
  rfl

theorem emitW_eq (D N : ℕ) (g : List ℕ) (e : ℕ) : ∀ f w acc,
    emitW D N g e f w acc = FeCheck.emitW D N g e f w acc := by
  intro f
  induction f with
  | zero => intro w acc; rw [FeCheck.emitW]; rfl
  | succ f ih =>
    intro w acc
    rw [FeCheck.emitW]
    show Bool.rec (motive := fun _ => List Cand)
      (Bool.rec (motive := fun _ => List Cand)
        (emitW D N g e f (2 * w) (Bool.rec (motive := fun _ => List Cand) acc
          ((w - 1, g, e) :: acc) (keepLit (w - 1))))
        (emitW D N g e f (2 * w) acc) (Nat.ble w (D + 1)))
      acc (Nat.blt (N + 1) w) = _
    simp only [ih, keepLit_eq, sel_eq]

theorem emitV_eq (D N : ℕ) (g : List ℕ) : ∀ f e m acc,
    emitV D N g f e m acc = FeCheck.emitV D N g f e m acc := by
  intro f
  induction f with
  | zero => intro e m acc; rw [FeCheck.emitV]; rfl
  | succ f ih =>
    intro e m acc
    rw [FeCheck.emitV]
    show Bool.rec (motive := fun _ => List Cand)
      (emitV D N g f (e + 1) (3 * m) (emitW D N g e (N + 2) (TernaryCheck.jump D (2 * m)) acc))
      acc (Nat.blt (N + 1) (2 * m)) = _
    simp only [ih, emitW_eq, sel_eq]

theorem subsets_eq (D N b : ℕ) : ∀ (ts : List ℕ) m g acc,
    subsets D N b ts m g acc = FeCheck.subsets D N b ts m g acc := by
  intro ts
  induction ts with
  | nil => intro m g acc; rw [FeCheck.subsets]; rfl
  | cons t rest ih =>
    intro m g acc
    rw [FeCheck.subsets]
    show subsets D N b rest m g (Bool.rec (motive := fun _ => List Cand)
      (subsets D N b rest (m * t) (t :: g) (emitV D N (t :: g) b 0 (m * t) acc))
      acc (Nat.blt (N + 1) (2 * (m * t)))) = _
    simp only [ih, emitV_eq, sel_eq]

theorem successors_eq (ts : List ℕ) (D N b : ℕ) :
    successors ts D N b = FeCheck.successors ts D N b := by
  unfold successors FeCheck.successors
  rw [subsets_eq, emitV_eq]

theorem insCand_eq (x : Cand) : ∀ l, insCand x l = SharpCheck.insCand x l := by
  intro l
  induction l with
  | nil => rw [SharpCheck.insCand]; rfl
  | cons y ys ih =>
    rw [SharpCheck.insCand]
    show Bool.rec (motive := fun _ => List Cand) (y :: insCand x ys) (x :: y :: ys)
      (Nat.ble x.1 y.1) = _
    rw [sel_eq, ih]

theorem sortCands_eq : ∀ cs, sortCands cs = SharpCheck.sortCands cs := by
  intro cs
  induction cs with
  | nil => rfl
  | cons x cs ih =>
    show insCand x (sortCands cs) = _
    rw [ih, insCand_eq]
    rfl

theorem foldMax_eq : ∀ (l : List ℕ) (a : ℕ), foldMax a l = l.foldl max a := by
  intro l
  induction l with
  | nil => intro a; rfl
  | cons x xs ih =>
    intro a
    show foldMax (maxF a x) xs = _
    rw [ih, maxF_eq]
    rfl

theorem isMax_eq (t : ℕ) (g : List ℕ) : isMax t g = (g.max? == some t) := by
  cases g with
  | nil => rfl
  | cons a as =>
    show Nat.beq (foldMax a as) t = (some (as.foldl max a) == some t)
    rw [foldMax_eq]
    cases h : Nat.beq (as.foldl max a) t
    · have hne : as.foldl max a ≠ t := Nat.ne_of_beq_eq_false h
      simp [hne]
    · have := Nat.eq_of_beq_eq_true h
      simp [this]

theorem parentsOf_eq (t : ℕ) : ∀ cs, parentsOf t cs = SharpCheck.parentsOf t cs := by
  intro cs
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    show Bool.rec (motive := fun _ => List ℕ) (parentsOf t cs) (c.1 :: parentsOf t cs)
      (isMax t c.2.1) = _
    rw [isMax_eq, ih]
    unfold SharpCheck.parentsOf
    rw [List.filterMap_cons]
    cases (c.2.1.max? == some t) <;> rfl

theorem bestAt_eq (P : ℕ) {pm pm' : ℕ → ℕ} (hpm : ∀ r, pm r = pm' r) (n : ℕ) :
    ∀ rs best, bestAt P pm n rs best = SharpCheck.bestAt P pm' n rs best := by
  intro rs
  induction rs with
  | nil => intro best; rw [SharpCheck.bestAt]; rfl
  | cons r rs ih =>
    intro best
    rw [SharpCheck.bestAt]
    show Bool.rec (motive := fun _ => ℕ)
      (Bool.rec (motive := fun _ => ℕ) (bestAt P pm n rs (maxF best (pm r))) best
        (Nat.ble (SharpCheck.cdiv (2 * P) (r + 1)) best))
      (bestAt P pm n rs best) (Nat.ble r n) = _
    simp only [ih, maxF_eq, hpm, sel_eq]

theorem attachSum_eq (P : ℕ) {pm pm' : ℕ → ℕ} (hpm : ∀ r, pm r = pm' r) (PE n : ℕ)
    (cs : List Cand) : ∀ tops, attachSum P pm PE n cs tops =
      SharpCheck.attachSum P pm' PE n (tops.map (fun t => SharpCheck.parentsOf t cs)) := by
  intro tops
  induction tops with
  | nil => rw [List.map_nil, SharpCheck.attachSum]; rfl
  | cons t ts ih =>
    rw [List.map_cons, SharpCheck.attachSum]
    show bestAt P pm n (parentsOf t cs) (SharpCheck.cdiv (2 * P) (PE + 2)) +
      attachSum P pm PE n cs ts = _
    rw [ih, parentsOf_eq, bestAt_eq P hpm]

def Match (k : K) (C : SharpCheck.Cfg) : Prop :=
  k.P = C.P ∧ k.B = C.B ∧ k.tnum = C.tnum ∧ k.tden = C.tden ∧ k.lnum = C.lnum ∧
    k.lden = C.lden ∧ k.v = C.v

theorem forcesNext_eq {k : K} {C : SharpCheck.Cfg} (hk : Match k C) {leaf : ℕ → ℕ → ℕ}
    (hleaf : ∀ sp n, leaf sp n = C.leaf sp n) (num den t sp n : ℕ) :
    forcesNext k leaf num den t sp n = SharpCheck.forcesNext C num den t sp n := by
  obtain ⟨hP, -, -, -, hln, hld, -⟩ := hk
  show Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false
      (Nat.blt (num * n * k.P * k.lden) (den * k.lnum * (n - 2 * t) * (k.P - leaf sp n)))
      (Nat.blt (leaf sp n) k.P)) (Nat.blt (2 * t) n) = _
  rw [hP, hln, hld, hleaf]
  unfold SharpCheck.forcesNext
  cases Nat.blt (2 * t) n <;> cases Nat.blt (C.leaf sp n) C.P <;> rfl

theorem massCut_eq {k : K} {C : SharpCheck.Cfg} (hk : Match k C) (num den m : ℕ) :
    massCut k num den m = SharpCheck.massCut C num den m := by
  obtain ⟨hP, -, -, -, hln, hld, -⟩ := hk
  show Bool.rec (motive := fun _ => Bool) false
    (Nat.blt (num * k.P * k.lden) (den * k.lnum * (k.P - m))) (Nat.blt m k.P) = _
  rw [hP, hln, hld]
  unfold SharpCheck.massCut
  cases Nat.blt m C.P <;> rfl

theorem findEnd_eq {k : K} {C : SharpCheck.Cfg} (hk : Match k C) {leaf : ℕ → ℕ → ℕ}
    (hleaf : ∀ sp n, leaf sp n = C.leaf sp n) (num den t sp : ℕ) :
    ∀ f E, findEnd k leaf num den t sp f E = SharpCheck.findEnd C num den t sp f E := by
  intro f
  induction f with
  | zero => intro E; rw [SharpCheck.findEnd]; rfl
  | succ f ih =>
    intro E
    rw [SharpCheck.findEnd]
    show Bool.rec (motive := fun _ => Option ℕ)
      (Bool.rec (motive := fun _ => Option ℕ) (findEnd k leaf num den t sp f (2 * E)) (some E)
        (forcesNext k leaf num den t sp E)) none (Nat.ble k.B E) = _
    rw [hk.2.1, forcesNext_eq hk hleaf, ih]
    simp only [sel_eq]

theorem memNat_eq (t : ℕ) : ∀ g : List ℕ, memNat g t = g.contains t := by
  intro g
  induction g with
  | nil => rfl
  | cons x g ih =>
    show Bool.rec (motive := fun _ => Bool) (memNat g t) true (Nat.beq x t) = _
    rw [ih, List.contains_cons]
    by_cases h : x = t
    · subst h; rw [Nat.beq_refl]; simp
    · rw [TernaryCheck.beq_false h]; simp [Ne.symm h]

theorem update_eq (tops g : List ℕ) (p : ℕ) : update tops g p = TernaryCheck.update tops g p := by
  unfold update TernaryCheck.update
  congr 1
  induction tops with
  | nil => rfl
  | cons t ts ih =>
    show Bool.rec (motive := fun _ => List ℕ) (t :: _) _ (memNat g t) = _
    rw [ih, memNat_eq, List.filter_cons]
    cases g.contains t <;> rfl

theorem lenL_eq (ts : List ℕ) : lenL ts = ts.length := by
  induction ts with
  | nil => rfl
  | cons x ts ih => show Nat.succ (lenL ts) = _; rw [ih]; rfl

theorem eqList_iff : ∀ a b : List ℕ, eqList a b = true ↔ a = b := by
  intro a
  induction a with
  | nil =>
    intro b
    cases b with
    | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | cons y b => exact ⟨fun h => absurd h (by change ¬ (false = true); simp), fun h => by simp at h⟩
  | cons x a ih =>
    intro b
    cases b with
    | nil => exact ⟨fun h => absurd h (by change ¬ (false = true); simp), fun h => by simp at h⟩
    | cons y b =>
      show Bool.rec (motive := fun _ => Bool) false (eqList a b) (Nat.beq x y) = true ↔ _
      by_cases h : x = y
      · subst h; rw [Nat.beq_refl]; simp [ih]
      · rw [TernaryCheck.beq_false h]; simp [h]

theorem eqState_iff (a b : State) : eqState a b = true ↔ a = b := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := a
  obtain ⟨b1, b2, b3, b4, b5⟩ := b
  show Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (Bool.rec (motive := fun _ => Bool) false (eqList a3 b3) (Nat.beq a5 b5))
        (Nat.beq a4 b4)) (Nat.beq a2 b2)) (Nat.beq a1 b1) = true ↔ _
  by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;> by_cases h4 : a4 = b4 <;>
    by_cases h5 : a5 = b5 <;>
    simp [h1, h2, h4, h5, Nat.beq_refl, TernaryCheck.beq_false, eqList_iff]

theorem memState_eq (fr : List State) (st : State) : memState fr st = fr.contains st := by
  induction fr with
  | nil => rfl
  | cons x fr ih =>
    show Bool.rec (motive := fun _ => Bool) (memState fr st) true (eqState x st) = _
    rw [ih, List.contains_cons]
    by_cases h : x = st
    · subst h; rw [(eqState_iff x x).mpr rfl]; simp
    · have : eqState x st = false := by
        cases hc : eqState x st
        · rfl
        · exact absurd ((eqState_iff x st).mp hc) h
      rw [this]; simp [Ne.symm h]

theorem bind0_eq (c : ℕ) (kf : ℕ → ℕ) : bind0 c kf = SharpCheck.bind0 c kf := by
  cases c <;> rfl

theorem loop_eq (E : ℕ) {cut cut' : ℕ → Bool} (hcut : ∀ n, cut n = cut' n)
    {rec rec' : ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ}
    (hrec : ∀ a b c d e, rec a b c d e = rec' a b c d e) (num den sp : ℕ) (tops : List ℕ) :
    ∀ cs acc, loop E cut rec num den sp tops cs acc =
      SharpCheck.loop E cut' rec' num den sp tops cs acc := by
  intro cs
  induction cs with
  | nil => intro acc; rw [SharpCheck.loop]; rfl
  | cons c cs ih =>
    intro acc
    obtain ⟨p, g, e⟩ := c
    rw [SharpCheck.loop]
    show Bool.rec (motive := fun _ => ℕ)
      (bind0 (rec (num * (p + 1)) (den * p) (update tops g p) p (sp + e))
        (fun n => loop E cut rec num den sp tops cs (acc + n)))
      acc (Bool.rec (motive := fun _ => Bool) (cut (p - 1)) true (Nat.blt E p)) = _
    simp only [ih, hcut, hrec, update_eq, bind0_eq, sel_eq]
    cases Nat.blt E p <;> rfl

theorem body_eq {k : K} {C : SharpCheck.Cfg} (hk : Match k C) {pm : ℕ → ℕ}
    (hpm : ∀ r, pm r = C.pm r) {leaf : ℕ → ℕ → ℕ} (hleaf : ∀ sp n, leaf sp n = C.leaf sp n)
    {rec rec' : ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ}
    (hrec : ∀ a b c d e, rec a b c d e = rec' a b c d e) (num den sp : ℕ) (tops : List ℕ)
    (E : ℕ) (cs : List Cand) :
    body k pm leaf rec num den sp tops E cs = SharpCheck.body C rec' num den sp tops E cs := by
  unfold body SharpCheck.body
  dsimp only
  rw [minF_eq, lenL_eq]
  apply loop_eq E _ hrec
  intro n
  unfold SharpCheck.attachCut
  rw [massCut_eq hk, attachSum_eq _ hpm, forcesNext_eq hk hleaf, hleaf, sel_cond, hk.1, hk.2.1,
    natMin_eq]
  cases SharpCheck.massCut C num den _ <;> rfl

theorem run_eq {k : K} {C : SharpCheck.Cfg} (hk : Match k C) {pm : ℕ → ℕ}
    (hpm : ∀ r, pm r = C.pm r) {leaf : ℕ → ℕ → ℕ} (hleaf : ∀ sp n, leaf sp n = C.leaf sp n)
    (fr : List State) : ∀ f num den tops H sp,
      run k pm leaf fr f num den tops H sp = FeCheck.run C fr f num den tops H sp := by
  intro f
  induction f with
  | zero => intro num den tops H sp; rw [FeCheck.run]; rfl
  | succ f ih =>
    intro num den tops H sp
    rw [FeCheck.run]
    obtain ⟨hP, hB, htn, htd, hln, hld, hv⟩ := hk
    show Bool.rec (motive := fun _ => ℕ)
      (Bool.rec (motive := fun _ => ℕ)
        (Bool.rec (motive := fun _ => ℕ)
          (Option.rec (motive := fun _ => ℕ) 0
            (fun E => body k pm leaf (run k pm leaf fr f) num den sp tops E
              (sortCands (successors tops
                (maxF H (num * k.tden / (k.tnum * den - num * k.tden)))
                (minF (k.B - 1) (8 * E)) (k.v - sp))))
            (findEnd k leaf num den (lenL tops) sp 128
              (maxF (maxF H (num * k.tden / (k.tnum * den - num * k.tden)))
                (2 * lenL tops + 1))))
          0 (Nat.ble (k.lnum * den) (num * k.lden)))
        1 (Nat.ble (k.tnum * den) (num * k.tden)))
      1 (memState fr (num, den, tops, H, sp)) = _
    rw [memState_eq, htn, htd, hln, hld, hB, hv, lenL_eq, maxF_eq, maxF_eq, findEnd_eq
      ⟨hP, hB, htn, htd, hln, hld, hv⟩ hleaf]
    simp only [sel_eq, minF_eq, natMax_eq, natMin_eq, successors_eq, sortCands_eq]
    cases fr.contains (num, den, tops, H, sp) <;> try rfl
    cases Nat.ble (C.tnum * den) (num * C.tden) <;> try rfl
    cases Nat.ble (C.lnum * den) (num * C.lden) <;> try rfl
    cases SharpCheck.findEnd C num den tops.length sp 128
      (max (max H (num * C.tden / (C.tnum * den - num * C.tden))) (2 * tops.length + 1)) with
    | none => rfl
    | some E =>
      exact body_eq ⟨hP, hB, htn, htd, hln, hld, hv⟩ hpm hleaf ih num den sp tops E _

theorem kOf_match (s v bits : ℕ) (tabs : List (List (ℕ × ℕ) × ℕ)) :
    Match (kOf s v bits) (FeCheck.cfgOf s v bits tabs) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem runOf_eq (s v bits : ℕ) (tabs : List (List (ℕ × ℕ) × ℕ)) (fr : List State)
    (num den : ℕ) (tops : List ℕ) (H sp : ℕ) :
    runOf s v bits tabs fr num den tops H sp =
      FeCheck.run (FeCheck.cfgOf s v bits tabs) fr 96 num den tops H sp :=
  run_eq (kOf_match s v bits tabs) (fun r => pmLit_eq _ r) (fun sp n => leafF_eq tabs sp n) fr
    96 num den tops H sp

end FeFast

namespace FeCert

open SharpCheck (Cfg Frontier)
def FrontierOK (C : Cfg) : Frontier → Prop
  | [] => True
  | st :: rest => Refuted C st ∧ FrontierOK C rest

theorem forall_of_frontierOK {C : Cfg} : ∀ {fr : Frontier}, FrontierOK C fr →
    ∀ st ∈ fr, Refuted C st := by
  intro fr
  induction fr with
  | nil => intro _ st h; simp at h
  | cons a rest ih =>
    intro h st hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact h.1
    · exact ih h.2 st hs

end FeCert

open scoped BigOperators

namespace FeTab

def tab_7_5_75 : List (List (Nat × Nat) × Nat) := [
  ([(5, 28667214097039323545642815641645526), (7, 19340310480782318361060257420639059), (11, 11032635507126594155411463293886905), (17, 6792259739323151592111557958357159), (31, 4609571985827955533451515982925747), (47, 2532653242414024482039317451237707), (53, 1734577984528115790987407830264987), (71, 1573119988078305950378010452126433), (107, 1119194653146210294272682339394456), (127, 866991653728951498581328370316986), (191, 477569389338839426441541145625477), (383, 295879063309090635582082805710251), (431, 142408830641459662707548604312730), (647, 85542963715665905259666866447860), (863, 75101278771563749004375503748765), (1151, 64547696274478483610556962927220), (2591, 27850776398612264942661351678748), (6143, 24620614869141813726995678325792), (6911, 15894953237570834680026704595453), (8191, 10786790818873376943625174641938), (27647, 2673826977412708774046274127530), (73727, 1352183851619202935078415044887), (131071, 832603605599731131008161385399), (165887, 452308425531262310559150423785), (294911, 359191848581078928942670632284), (442367, 302850854763613041617255169326), (524287, 193032785530330109822877069774), (786431, 66267725507507169673206749234), (10616831, 4718213598825756450437933983), (18874367, 2885255942386680329830324274), (169869311, 341102151278436564868684876), (2147483647, 31055961076628409020830337), (7247757311, 7844585340027528866471757), (10871635967, 4584963130103639832449177), (51539607551, 1029476376073452943258424), (824633720831, 73878821726829115721503), (3710851743743, 15321477339245515071673), (7421703487487, 8605222785830908545527), (26388279066623, 2571549004099315733486), (79164837199871, 682603311671383122106), (108086391056891903, 484309070162462859), (2305843009213693951, 23140468319724068), (55340232221128654847, 1523190108345687), (83010348331692982271, 622470182871587), (31875973759370105192447, 23553982426135)],
   21990232555520),
  ([(5, 26724910457365184321632565264574313), (7, 18282620379969668288577424936694229), (11, 9974945406313944082928630809942075), (17, 6532644896396410210680635095385049), (31, 4285854712548932329446142547987959), (47, 2208935969135001278033944016299919), (53, 1474963141601374409556484967292877), (71, 1410860711249092586982034395327199), (107, 859579810219468912841759476422346), (127, 828705475600576925640861993909193), (191, 439283211210464853501074769217684), (383, 217954546412098045010618282653367), (431, 133619786479877272186106748911017), (863, 66312234609981358482933648347052), (1151, 64484313744467072136084081255846), (6143, 18085171774631831030436850844749), (6911, 15831570707559423205553822924079), (8191, 10723408288861965469152292970564), (27647, 2610444447401297299573392456156), (73727, 1246546301600183813888976600002), (131071, 739486061508892053290295317852), (294911, 359190881440423232841284356238), (442367, 239468324752201567144373497952), (524287, 193031818389674413721490793728), (786431, 66266758366851473571820473188), (18874367, 2885195496095695200325077860), (2147483647, 30088820420932307634554291), (7247757311, 6877444684331427480195711), (51539607551, 1029475914900453054008529), (824633720831, 62335720377351556982378), (3710851743743, 13432530741699610475089), (7421703487487, 6716276188285003948943), (26388279066623, 2571087831099426483591), (79164837199871, 682602406553411136902), (108086391056891903, 483704192165635688), (2305843009213693951, 23136070273212964), (55340232221128654847, 1518792061834583), (83010348331692982271, 618072136360483), (31875973759370105192447, 19155935915031)],
   17592186044416),
  ([(5, 25667220356552534249149732780629483), (7, 16340316740295529064567174559623016), (11, 8032641766639804858918380432870862), (17, 5474954795583760138197802611440219), (31, 3792265998836362295618475097341116), (47, 1715347255422431244206276565653076), (71, 1151245868322351205551111532355089), (127, 819916431438994535119420138507480), (191, 430494167048882462979632913815971), (383, 179668368283723472070151906245574), (1151, 55695269582884681614642225854133), (6143, 17472473984521520148648731117714), (8191, 9296127613049440508994995443036), (73727, 1183163771588772339416094928628), (131071, 676103531497480578817413646478), (294911, 295808351429011758368402684864), (524287, 190171768550648333280350516025), (786431, 63406708527825393130680195485), (18874367, 2884228355439999098938801814), (2147483647, 24238962704903787303770525), (51539607551, 1027586968302907149411945), (824633720831, 62335259204351667732483), (26388279066623, 1889429392222051735964), (79164837199871, 682141233553521887007), (108086391056891903, 483699794119124584), (2305843009213693951, 22531192276385793), (55340232221128654847, 913914065007412), (83010348331692982271, 613674089849379)],
   13194139533312),
  ([(5, 21167229745822350304418904582127627), (7, 15282626639482878992084342075678186), (11, 6974951665827154786435547948926032), (31, 3532651155909620914187552234369006), (47, 1455732412495689862775353702680966), (127, 657657154609781171723444081708246), (191, 268234890219669099583656857016737), (383, 170879324122141081548710050843861), (6143, 17409091454510108674175849446340), (8191, 8683429822939129627206875716001), (131071, 570465981478461457627975201593), (524287, 190170801409992637178964239979), (786431, 63405741387169697029293919439), (2147483647, 24178516413918657798524111), (51539607551, 967140677317777644165531), (824633720831, 60446312606805763135899), (26388279066623, 1888968219222162486069), (108086391056891903, 482794676147139380), (2305843009213693951, 22526794229874689), (55340232221128654847, 909516018496308)],
   8796093022208),
  ([(7, 10782636028752695047353513877176330), (31, 2474961055096970841704719750424176), (127, 398042311683039790292521218736136), (8191, 8620047292927718152733994044627), (131071, 507083451467049983155093530219), (524287, 126788271398581162706082568605), (2147483647, 23211375758222556412248065), (2305843009213693951, 21621676257889485)],
   4398046511104)]

theorem tab_7_5_75_ok : FeCheck.tablesOf 5 75 = tab_7_5_75 := by decide +kernel

end FeTab

open scoped BigOperators

namespace FermatErase

open OddIndexData (weight spent)
open OddIndexStructure (target)

theorem erase_core {s v a r B : ℕ} {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime ∧ 3 < q)
    (E : (2^a+1) * 2^(s+1) * ∏ q ∈ Q, (q+1) = 2^(a+1) * 3^v * ∏ q ∈ Q, q)
    (ha0 : 0 < a) (hr : r.Prime) (hra : r ∣ 2^a+1) (hr3 : r % 3 = 2) (hB : B < r)
    (ha : B * (B+2) < 2^a) :
    Odd23Bridge.Core s v B (Q.erase r) := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^v → c ∈ ({3} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp
      (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, F2, F3, F4, -, F6, -, -⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts
    (fun q hq => ⟨(hQ q hq).1, by have := (hQ q hq).2; omega⟩) hK E
  have hn3 {t : ℕ} (ht : t ≠ 3) : t ∉ ({3} : Finset ℕ) := by simpa using ht
  have hr2 : r ≠ 2 := by
    rintro rfl
    have : 2 ∣ 2^a := dvd_pow_self 2 ha0.ne'
    omega
  have hr3' : r ≠ 3 := by omega

  have hrQ : r ∈ Q := F2 r hr hr2 (hn3 hr3') hra
  have hfresh : ∀ q ∈ Q, ¬ r ∣ q+1 := F4 r hr hr2 (hn3 hr3') hra
  have hX {q : ℕ} (hq : q ∈ Q.erase r) : q ∈ Q := Finset.mem_of_mem_erase hq

  have hA0 : ∀ q ∈ Q, q+1 ≠ 0 := fun _ _ => Nat.succ_ne_zero _
  have hP0 : (∏ q ∈ Q, (q+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hA0
  have hD0 : (∏ q ∈ Q, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hQ q hq).1.ne_zero)
  have hA3 : (∏ q ∈ Q, (q+1)).factorization 3 = spent Q := by
    rw [Nat.factorization_prod hA0, Finsupp.finsetSum_apply]; rfl
  have hD3 : (∏ q ∈ Q, q).factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    obtain ⟨q, hq, hd⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hQ q hq).1).mp hd
    have := (hQ q hq).2
    omega
  have hcount : (2^a+1).factorization 3 + spent Q = v := by
    have h := congrArg (fun n => n.factorization 3) E
    rw [Nat.factorization_mul (by positivity) hP0, Nat.factorization_mul (by positivity) hD0,
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity)] at h
    simp only [Finsupp.coe_add, Pi.add_apply, hA3, hD3, Nat.factorization_pow,
      Nat.prime_two.factorization, Nat.prime_three.factorization, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul] at h
    norm_num at h
    omega

  have hrs : 1 ≤ (r+1).factorization 3 :=
    (Nat.prime_three.dvd_iff_one_le_factorization (by omega)).mp (by omega)
  have hsplit3 : (r+1).factorization 3 + spent (Q.erase r) = spent Q :=
    Finset.add_sum_erase Q (fun p => (p+1).factorization 3) hrQ

  have hEq : ((2:ℚ)^a+1) * 2^(s+1) * ∏ q ∈ Q, ((q:ℚ)+1) = 2^(a+1) * 3^v * ∏ q ∈ Q, (q:ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    exact h
  have hDpos : (0:ℚ) < ∏ q ∈ Q, (q:ℚ) :=
    Finset.prod_pos (fun q hq => by exact_mod_cast (hQ q hq).1.pos)
  have hw : weight Q * ∏ q ∈ Q, (q:ℚ) = ∏ q ∈ Q, ((q:ℚ)+1) := by
    rw [weight, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun q hq => ?_)
    have : (q:ℚ) ≠ 0 := by exact_mod_cast (hQ q hq).1.ne_zero
    field_simp
  have key : ((2:ℚ)^a+1) * weight Q = target s v * 2^a := by
    have h2 : (0:ℚ) < 2^(s+1) * ∏ q ∈ Q, (q:ℚ) := mul_pos (by positivity) hDpos
    apply mul_right_cancel₀ h2.ne'
    calc ((2:ℚ)^a+1) * weight Q * (2^(s+1) * ∏ q ∈ Q, (q:ℚ))
        = ((2:ℚ)^a+1) * 2^(s+1) * (weight Q * ∏ q ∈ Q, (q:ℚ)) := by ring
      _ = 2^(a+1) * 3^v * ∏ q ∈ Q, (q:ℚ) := by rw [hw, hEq]
      _ = target s v * 2^a * (2^(s+1) * ∏ q ∈ Q, (q:ℚ)) := by
        rw [target]; field_simp; ring
  have hsplit : (r:ℚ) * weight Q = ((r:ℚ)+1) * weight (Q.erase r) := by
    rw [weight, ← Finset.mul_prod_erase Q (fun p => 1 + 1/(p:ℚ)) hrQ, weight]
    have hr0 : (r:ℚ) ≠ 0 := by exact_mod_cast hr.ne_zero
    field_simp
  have key2 : ((2:ℚ)^a+1) * ((r:ℚ)+1) * weight (Q.erase r) = target s v * (2^a * r) := by
    linear_combination (r:ℚ) * key - ((2:ℚ)^a+1) * hsplit

  have hBr : (B:ℚ) + 1 ≤ r := by exact_mod_cast (hB : B + 1 ≤ r)
  have haQ : (B:ℚ) * ((B:ℚ) + 2) < 2^a := by exact_mod_cast ha
  have hBa : (B:ℚ) ≤ 2^a := by
    have : B ≤ 2^a := (Nat.le_mul_of_pos_right B (by omega)).trans ha.le
    exact_mod_cast this
  have hint : (B:ℚ) * (((2:ℚ)^a+1) * ((r:ℚ)+1)) < ((B:ℚ)+1) * (2^a * r) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hBa) (show (0:ℚ) ≤ r - B - 1 by linarith)]
  have htg : 0 < target s v := by unfold target; positivity
  have hDp : (0:ℚ) < ((2:ℚ)^a+1) * ((r:ℚ)+1) := by positivity
  refine ⟨fun q hq => hQ q (hX hq),
    fun q hq t ht ht2 ht3 hd => ⟨Finset.mem_erase.mpr ⟨fun htr => hfresh q (hX hq) (htr ▸ hd),
      F1 t ht ht2 (hn3 ht3) q (hX hq) hd⟩, F6 t ht ht2 (hn3 ht3) q (hX hq)⟩,
    fun t htX q hq u hu hd hd' => F3 t (hQ t (hX htX)).1 (by have := (hQ t (hX htX)).2; omega)
      (hn3 (by have := (hQ t (hX htX)).2; omega)) q (hX hq) u (hX hu) hd hd',
    by omega, ?_, ?_⟩
  · apply lt_of_mul_lt_mul_right _ hDp.le
    calc (B:ℚ) * target s v * (((2:ℚ)^a+1) * ((r:ℚ)+1))
        = target s v * ((B:ℚ) * (((2:ℚ)^a+1) * ((r:ℚ)+1))) := by ring
      _ < target s v * (((B:ℚ)+1) * (2^a * r)) := mul_lt_mul_of_pos_left hint htg
      _ = ((B:ℚ)+1) * weight (Q.erase r) * (((2:ℚ)^a+1) * ((r:ℚ)+1)) := by
        linear_combination (-((B:ℚ)+1)) * key2
  · have h0 : (0:ℚ) ≤ 2^a := by positivity
    have h1 : (0:ℚ) ≤ r := Nat.cast_nonneg r
    apply lt_of_mul_lt_mul_right _ hDp.le
    calc weight (Q.erase r) * (((2:ℚ)^a+1) * ((r:ℚ)+1)) = target s v * (2^a * r) := by
          linear_combination key2
      _ < target s v * (((2:ℚ)^a+1) * ((r:ℚ)+1)) :=
          mul_lt_mul_of_pos_left (by nlinarith) htg


end FermatErase




namespace SevenVisit

abbrev Weights := ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ

def Rules (w : Weights) : Prop := ∀ a b g,
  w a b g 2 = a ∧ w a b g 3 = b ∧
  (∀ x y, x ≠ 0 → y ≠ 0 → w a b g (x*y) = w a b g x + w a b g y) ∧
  ∀ p, p.Prime → 3 < p → w a b g p = w a b g (p+1) + g p

abbrev w₂ (w : Weights) := w 1 0 (fun _ => 0)
abbrev w₃ (w : Weights) := w 0 1 (fun _ => 0)
abbrev visits (w : Weights) (r : ℕ) := w 0 0 (fun p => if r = p then 1 else 0)

theorem expand (w : Weights) (law : Rules w) : ∀ n : ℕ, 0 < n →
    ∃ L : Multiset ℕ, (∀ p ∈ L, p.Prime ∧ 3 < p) ∧
    (∀ r, L.count r = visits w r n) ∧
    n * (L.map (·+1)).prod = 2^(w₂ w n) * 3^(w₃ w n) * L.prod := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have one (a b : ℕ) (g : ℕ → ℕ) : w a b g 1 = 0 := by
      have h := (law a b g).2.2.1 1 1 (by decide) (by decide)
      simp only [one_mul] at h
      omega
    by_cases h1 : n = 1
    · subst n
      exact ⟨0, by simp, by simp [visits, one], by simp [w₂, w₃, one]⟩
    by_cases h2 : n = 2
    · subst n
      exact ⟨0, by simp, by intro r; simp [visits, (law _ _ _).1], by simp [w₂, w₃, (law _ _ _).1]⟩
    by_cases h3 : n = 3
    · subst n
      exact ⟨0, by simp, by intro r; simp [visits, (law _ _ _).2.1], by simp [w₂, w₃, (law _ _ _).2.1]⟩
    by_cases hp : n.Prime
    · obtain ⟨k, hk⟩ := hp.odd_of_ne_two h2
      let m := k+1
      have hm : 0 < m := Nat.succ_pos _
      have hlt : m < n := by dsimp [m]; omega
      have he : n+1 = 2*m := by dsimp [m]; omega
      obtain ⟨L, hL, hV, hE⟩ := ih m hlt hm
      have ex (a b : ℕ) (g : ℕ → ℕ) : w a b g n = a + w a b g m + g n := by
        rw [(law a b g).2.2.2 n hp (by omega), he, (law a b g).2.2.1 2 m (by decide) hm.ne', (law a b g).1]
      refine ⟨n ::ₘ L, ?_, ?_, ?_⟩
      · intro p h
        rcases Multiset.mem_cons.mp h with rfl | hm
        · exact ⟨hp, by omega⟩
        · exact hL _ hm
      · intro r
        by_cases h : r = n <;> simp [Multiset.count_cons, visits, ex, h, hV, Nat.add_comm]
      · simp only [Multiset.map_cons, Multiset.prod_cons, w₂, w₃, ex, add_zero, zero_add]
        rw [he, pow_add]
        simp only [pow_one]
        change n * (2 * m * _) = 2 * 2^(w₂ w m) * 3^(w₃ w m) * (n * L.prod)
        calc
          _ = 2*n*(m*(L.map (·+1)).prod) := by ring
          _ = _ := by rw [hE]; ring
    · obtain ⟨a,b,ha,hb,he⟩ := (Nat.not_prime_iff_exists_mul_eq (n:=n) (by omega)).mp hp
      have hnz : a*b ≠ 0 := he ▸ hn.ne'
      have az := left_ne_zero_of_mul hnz
      have bz := right_ne_zero_of_mul hnz
      obtain ⟨A,hA,cA,eA⟩ := ih a ha (Nat.pos_of_ne_zero az)
      obtain ⟨B,hB,cB,eB⟩ := ih b hb (Nat.pos_of_ne_zero bz)
      have ex (u v : ℕ) (g : ℕ → ℕ) : w u v g n = w u v g a + w u v g b := by
        rw [← he]; exact (law u v g).2.2.1 a b az bz
      refine ⟨A+B, ?_, ?_, ?_⟩
      · intro p h
        exact (Multiset.mem_add.mp h).elim (hA p) (hB p)
      · intro r; simp [cA, cB, visits, ex]
      · simp only [Multiset.map_add, Multiset.prod_add, w₂, w₃, ex, pow_add]
        calc
          _ = (a*(A.map (·+1)).prod) * (b*(B.map (·+1)).prod) := by rw [← he]; ring
          _ = _ := by rw [eA,eB]; ring

end SevenVisit


namespace SevenVisit

open Odd23Bridge
open TernarySupport (spent)

theorem even_core {t : ℕ} (ht : 33 ≤ t) (et : Even t) (w : Weights) (law : Rules w)
    (dyad : w₂ w (2^(2^t)+1) + 7 = 2^t) (tern : w₃ w (2^(2^t)+1) = 5)
    (simple : ∀ r : ℕ, visits w r (2^(2^t)+1) ≤ if r ∈ ({23,137,547} : Finset ℕ) then 0 else 1)
    (fp : (2^(2^t)+1).Prime) :
    ∃ X : Finset ℕ, Core 7 5 (2^75) X ∧ (∀ r ∈ X, r ≠ 23 ∧ r ≠ 137 ∧ r ≠ 547) ∧ spent X ≤ 3 := by
  classical
  let a := 2^t
  let M := a-1
  let S := 2^M+1
  let F := 2^a+1
  have a80 : 80 ≤ a := (by decide : 80 ≤ 2^7).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hm : M+1 = a := by dsimp [M]; omega
  have hg : 3 < F := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ a by omega)
    dsimp [F]; omega
  have fe : F+1 = 2*S := by
    dsimp only [F,S]; rw [←hm, pow_succ]; ring
  have step (u v : ℕ) (g : ℕ → ℕ) : w u v g F = u + w u v g S + g F := by
    rw [(law u v g).2.2.2 F fp hg, fe, (law u v g).2.2.1 2 S (by decide) (by dsimp [S]; omega), (law u v g).1]
  change w₂ w F + 7 = a at dyad
  change w₃ w F = 5 at tern
  have ws₂ : w₂ w S = M-7 := by have h := step 1 0 (fun _ => 0); change w₂ w F = 1 + w₂ w S + 0 at h; omega
  have ws₃ : w₃ w S = 5 := by have h := step 0 1 (fun _ => 0); change w₃ w F = 0 + w₃ w S + 0 at h; omega
  obtain ⟨L, hL, hV, prod⟩ := expand w law S (by dsimp [S]; omega)
  have count (r : ℕ) : L.count r ≤ if r ∈ ({23,137,547} : Finset ℕ) then 0 else 1 := by
    have h := step 0 0 (fun p => if r=p then 1 else 0)
    change visits w r F = 0 + visits w r S + _ at h
    have hle := simple r
    change visits w r F ≤ _ at hle
    rw [hV]; omega
  have hnd : L.Nodup := Multiset.nodup_iff_count_le_one.mpr fun r => by
    have := count r; split_ifs at this <;> omega
  let X : Finset ℕ := ⟨L,hnd⟩
  have hp : ∀ r ∈ X, r.Prime ∧ 3 < r := fun r hr => hL r hr
  have hexc : ∀ r ∈ X, r ≠ 23 ∧ r ≠ 137 ∧ r ≠ 547 := by
    intro r hr
    have pos := Multiset.count_pos.mpr (show r ∈ L from hr)
    have h := count r
    by_contra! contra
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    split_ifs at h with hh
    · omega
    · grind
  have E : (2^M+1)*(∏ p ∈ X, (p+1)) = 2^(M-7)*3^5*(∏ p ∈ X,p) := by
    rw [ws₂,ws₃] at prod
    simpa [X, S, Finset.prod] using prod
  have even : Even a := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  have oddM : Odd M := by obtain ⟨z,hz⟩ := even; exact ⟨z-1,by omega⟩
  have big : 2^75 < 2^M := Nat.pow_lt_pow_right (by decide) (by omega)
  have d3 : 3 ∣ M := by
    obtain ⟨k,hk⟩ := et
    have a3 : a % 3 = 1 := by
      dsimp [a]; rw [hk,←two_mul, pow_mul, Nat.pow_mod]; norm_num
    omega
  have nine : 3^2 ∣ 2^M+1 := by
    obtain ⟨j,hj⟩ := oddM
    have hmod : M = 6 * (M/6)+3 := by omega
    apply Nat.dvd_of_mod_eq_zero
    conv_lhs => rw [hmod]
    rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]; norm_num
  refine ⟨X, Odd23Bridge.extract oddM (by omega) big hp E, hexc, ?_⟩
  have hA : ∀ r ∈ X, r+1 ≠ 0 := fun r _ => Nat.succ_ne_zero r
  have hB : ∀ r ∈ X, r ≠ 0 := fun r hr => (hp r hr).1.ne_zero
  have hA3 : (∏ r ∈ X, (r+1)).factorization 3 = spent X := by
    rw [Nat.factorization_prod hA, Finsupp.finsetSum_apply]; rfl
  have hB3 : (∏ r ∈ X, r).factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    obtain ⟨q,hq,hd⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp q hq).1).mp hd
    have := (hp q hq).2
    omega
  have h9 := (Nat.prime_three.pow_dvd_iff_le_factorization (by positivity : 2^M+1 ≠ 0)).mp nine
  have hcnt := congrArg (fun x : ℕ => x.factorization 3) E
  simp only [Nat.factorization_mul (by positivity : 2^M+1 ≠ 0) (Finset.prod_ne_zero_iff.mpr hA),
    Nat.factorization_mul (by positivity : 2^(M-7)*3^5 ≠ 0) (Finset.prod_ne_zero_iff.mpr hB),
    Nat.factorization_mul (by positivity : 2^(M-7) ≠ 0) (by decide : (3:ℕ)^5 ≠ 0),
    Finsupp.add_apply, hA3, hB3, Nat.Prime.factorization_pow Nat.prime_two,
    Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : 3 ≠ 2)] at hcnt
  omega

end SevenVisit


open scoped BigOperators
namespace FeCert
open TernaryPaths
open TernarySupport (weight tops spent)
open SharpCheck (Cfg Inv parentsOf bestAt sortCands attachSum)
structure ThreeCuts (C : Cfg) (X : Finset ℕ) : Prop where
  forces : ∀ (num den : ℕ) (ts : List ℕ) (n sp : ℕ), Inv X num den ts n sp → n < C.B →
    SharpCheck.forcesNext C num den ts.length sp n = true → False
  attach : ∀ (num den : ℕ) (ts : List ℕ) (n sp D E : ℕ), Inv X num den ts n sp → D ≤ n →
    n < C.B → E < C.B →
    SharpCheck.attachCut C num den sp
      (ts.map (fun t => SharpCheck.parentsOf t (SharpCheck.sortCands (FeCheck.successors ts D E (4 - sp)))))
      E n = true → False

theorem budget_leaf_sound {s orig v bits n sp : ℕ} {X : Finset ℕ} (c : Data s orig (2^bits) X) (budget : spent X ≤ v - 1)
    (hv : 1 ≤ v) (hn : n ≤ 2^bits) (hsp : sp ≤ spent (X.filter (· ≤ n))) :
    ((2^(bits+40) : ℕ) : ℚ) * ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q ≤
      ((FeCheck.cfgOf s v bits (FeCheck.tablesOf v bits)).leaf sp n : ℚ) := by
  classical
  set spK := spent (X.filter (· ≤ n)) with hspK
  have cs : Support X := c.support
  have hK : spK ≤ v - 1 := by
    refine le_trans ?_ budget
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hkeep : ∀ y ∈ X, FeCheck.keep y = true := fun y hy =>
    FeCheck.keep_of_prime (c.prime y hy).1 (c.prime y hy).2 (c.excl y hy)
  have hw : ∀ q ∈ X, ((2^(bits+40) : ℕ) : ℚ) * mass X q ≤ FeCheck.pmOf bits q := fun q hq =>
    FeCheck.pm_le cs hkeep bits (by have := (c.prime q hq).2; omega)
  obtain ⟨ℓ', hsub, hval⟩ := leafOf_eq (s := s) (bits := bits) (n := n) (show sp ≤ v - 1 by omega) hv
  have hcov : ∀ q ∈ X, n < q → q ≤ 2^bits → bigChild q = 0 →
      spK + (q+1).factorization 3 + 1 ≤ v → (q, (q+1).factorization 3) ∈ ℓ' := by
    intro q hq hnq hqB h0 hcost
    refine hsub _ ?_ hnq
    have hsh := shift_eq cs hq
    rw [odd3_eq_empty h0, Finset.prod_empty, mul_one] at hsh
    have hqo := c.prime q hq
    have h2 : 2 ∣ q + 1 := even_iff_two_dvd.mp ((hqo.1.odd_of_ne_two (by omega)).add_one)
    have ha : 1 ≤ (q+1).factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2
    exact FeCheck.mem_leaves ha hsh hqB (hkeep q hq) (by omega)
  have hnode := leaf_sum_le cs hv budget hn hw hcov
  have hmono : knapBest (FeCheck.pmOf bits) (v - 1 - spK) ℓ' +
      beyond (2^(bits+40)) (2^bits) (v - 1 - spK) ≤
      beyond (2^(bits+40)) (2^bits) (v - 1 - sp) + knapBest (FeCheck.pmOf bits) (v - 1 - sp) ℓ' := by
    have h1 := SharpLeafSound.knapBest_mono (FeCheck.pmOf bits)
      (show v - 1 - spK ≤ v - 1 - sp by omega) ℓ'
    have h2 := SharpLeafSound.beyond_mono (2^(bits+40)) (2^bits)
      (show v - 1 - spK ≤ v - 1 - sp by omega)
    omega
  rw [hval]
  refine hnode.trans ?_
  exact_mod_cast hmono

private theorem budget_shift_even_cost {q : ℕ} (hq : q.Prime) (h3 : 3 < q) :
    1 ≤ (q+1).factorization 2 :=
  Nat.prime_two.factorization_pos_of_dvd (by omega)
    (even_iff_two_dvd.mp ((hq.odd_of_ne_two (by omega)).add_one))

theorem budget_attach_cover {s orig v B D n E q sp : ℕ} {X : Finset ℕ} (c : Data s orig B X) (budget : spent X ≤ v - 1)
    (hv : 1 ≤ v) (hn : n ≤ B) (hD : D ≤ n) (hE : E ≤ B)
    (hsp : sp ≤ spent (X.filter (· ≤ n)))
    {ts : List ℕ} (hnd : ts.Nodup) (hts : ts.toFinset = tops (X.filter (· ≤ n)))
    (hq : q ∈ bottoms X n) (h0 : bigChild q ≠ 0) (hsmall : q ≤ E) :
    ∃ g : List ℕ, (q, g, (q+1).factorization 3) ∈
      FeCheck.successors ts D E (v - sp) ∧
      g.max? = some (bigChild q) := by
  classical
  let support : Support X := c.support
  obtain ⟨qx, hnq, _⟩ := mem_bottoms hq
  obtain ⟨hb, hmax, hsub, hshift⟩ := bottom_attach support hq h0
  have cost := bottom_cost_le hv budget hq
  have hpos (t : ℕ) (ht : t ∈ ts) : 1 ≤ t := by
    have h := List.mem_toFinset.mpr ht
    rw [hts] at h
    have hxp := (c.prime t (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).2
    omega
  have keep := FeCheck.keep_of_prime (c.prime q qx).1 (c.prime q qx).2 (c.excl q qx)
  obtain ⟨g, hm, hg⟩ := FeCheck.successors_mem hnd hpos (hts.symm ▸ hsub)
    (budget_shift_even_cost (c.prime q qx).1 (c.prime q qx).2) hshift (hD.trans_lt hnq) hsmall
    (by omega : (q+1).factorization 3 < v - sp) keep
  refine ⟨g, hm, List.max?_eq_some_iff.mpr ⟨(hg _).mpr hb, ?_⟩⟩
  exact fun t ht => hmax t ((hg t).mp ht)

theorem budget_attach_sum {s orig v B D n E P sp : ℕ} {X : Finset ℕ} (c : Data s orig B X) (budget : spent X ≤ v - 1)
    (hv : 1 ≤ v) (hn : n ≤ B) (hD : D ≤ n) (hE : E ≤ B)
    (hsp : sp ≤ spent (X.filter (· ≤ n)))
    {ts : List ℕ} (hd : ts.Nodup) (hts : ts.toFinset = tops (X.filter (· ≤ n)))
    {pm : ℕ → ℕ} (hw : ∀ q ∈ X, (P:ℚ) * mass X q ≤ pm q) :
    (P:ℚ) * ∑ q ∈ (bottoms X n).filter (fun q => bigChild q ≠ 0), mass X q ≤
      attachSum P pm E n (ts.map (fun t => parentsOf t
        (sortCands (FeCheck.successors ts D E (v - sp))))) := by
  classical
  let cands := FeCheck.successors ts D E (v - sp)
  let M (t : ℕ) := bestAt P pm n (parentsOf t (sortCands cands)) (SharpCheck.cdiv (2*P) (E+2))
  let support : Support X := c.support
  have hbound (q : ℕ) (hq : q ∈ bottoms X n) (h0 : bigChild q ≠ 0) :
      (P:ℚ) * mass X q ≤ M (bigChild q) := by
    have qx := (mem_bottoms hq).1
    by_cases hsmall : q ≤ E
    · obtain ⟨g, hm, hmax⟩ := budget_attach_cover c budget hv hn hD hE hsp hd hts hq h0 hsmall
      apply BalanceProfile.bestAt_covers support qx (mem_bottoms hq).2.1 (hw q qx) _
        (BalanceProfile.pairwise_parentsOf _ (SharpCheck.sorted_sortCands cands))
      exact BalanceProfile.mem_parentsOf (SharpCheck.mem_sortCands.mpr hm) hmax
    · exact (mass_le_free support qx (by omega : E < q)).trans (by
        exact_mod_cast BalanceProfile.bestAt_ge_start P pm n (parentsOf (bigChild q) (sortCands cands))
          (SharpCheck.cdiv (2*P) (E+2)))
  rw [Finset.mul_sum, BalanceProfile.attachSum_eq _ _ _ _ _ hd, hts, Nat.cast_sum]
  exact attach_sum_le support n (f := fun q => (P:ℚ) * mass X q) (M := fun t => (M t : ℚ))
    (fun _ => by positivity) hbound


abbrev threeCfg (s bits : ℕ) : Cfg := FeCheck.cfgOf s 5 bits (FeCheck.tablesOf 4 bits)

theorem three_cuts {s bits : ℕ} {X : Finset ℕ} (c : Data s 5 (2^bits) X) (budget : spent X ≤ 3) :
    ThreeCuts (threeCfg s bits) X := by
  let C := threeCfg s bits
  have hL (n : ℕ) (hn : n < 2^bits) :
      (C.P:ℚ) * ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q ≤
      C.leaf (spent (X.filter (· ≤ n))) n :=
    budget_leaf_sound (v := 4) c budget (by decide) hn.le le_rfl
  have hpm (q : ℕ) (hq : q ∈ X) : (C.P:ℚ) * mass X q ≤ C.pm q := by
    apply FeCheck.pm_le (X := X) c.support
    · intro y hy
      exact FeCheck.keep_of_prime (c.prime y hy).1 (c.prime y hy).2 (c.excl y hy)
    · have := (c.prime q hq).2
      omega
  constructor
  · intro num den ts n sp hi hn hc
    obtain ⟨hd, hw, hnd, ht, rfl⟩ := hi
    apply refute_forcesNext (C := C) c hd hw _ (hL n hn) hc
    rw [← ht, List.toFinset_card_of_nodup hnd]
  · intro num den ts n sp D E hi hD hn hE hc
    obtain ⟨hd, hw, hnd, ht, rfl⟩ := hi
    apply refute_massCut (C := C) c hd hw _ hc
    have ha := budget_attach_sum (v := 4) c budget (by decide) hn.le hD hE.le le_rfl hnd ht hpm
    have hl := hL n hn
    rw [← Finset.sum_filter_add_sum_filter_not (bottoms X n) (fun q => bigChild q ≠ 0), mul_add]
    push_cast
    linarith only [ha, hl]
end FeCert


namespace FeCheck
open SharpCheck
def capRun (C : Cfg) (fr : SharpCheck.Frontier) : Nat → Nat → Nat → List Nat → Nat → Nat → Nat
  | 0, _, _, _, _, _ => 0
  | f+1, num, den, tops, H, sp =>
    cond (Nat.ble 4 sp) 1 <|
    cond (fr.contains (num, den, tops, H, sp)) 1 <|
    cond (Nat.ble (C.tnum * den) (num * C.tden)) 1 <|
    cond (Nat.ble (C.lnum * den) (num * C.lden)) 0 <|
    let D := Nat.max H (num * C.tden / (C.tnum * den - num * C.tden))
    match SharpCheck.findEnd C num den tops.length sp 128 (Nat.max D (2 * tops.length + 1)) with
    | none => 0
    | some E =>
      SharpCheck.body C (capRun C fr f) num den sp tops E
        (SharpCheck.sortCands (successors tops D (Nat.min (C.B - 1) (8 * E)) (4 - sp)))

end FeCheck
namespace FeFast
noncomputable section
def threeNode (k : K) (pm : Nat → Nat) (leaf : Nat → Nat → Nat) (fr : List State)
    (rec : Nat → Nat → List Nat → Nat → Nat → Nat) (num den : Nat) (tops : List Nat) (H sp : Nat) :
    Nat :=
  sel (memState fr (num, den, tops, H, sp)) 1
    (sel (Nat.ble (Nat.mul k.tnum den) (Nat.mul num k.tden)) 1
      (sel (Nat.ble (Nat.mul k.lnum den) (Nat.mul num k.lden)) 0
        ((fun D t => Option.rec (motive := fun _ => Nat) 0
            (fun E => body k pm leaf rec num den sp tops E
              (sortCands (successors tops D (minF (Nat.sub k.B 1) (Nat.mul 8 E))
                (Nat.sub 4 sp))))
            (findEnd k leaf num den t sp 128 (maxF D (Nat.add (Nat.mul 2 t) 1))))
          (maxF H (Nat.div (Nat.mul num k.tden) (Nat.sub (Nat.mul k.tnum den) (Nat.mul num k.tden))))
          (lenL tops))))


def capRun (k : K) (pm : Nat → Nat) (leaf : Nat → Nat → Nat) (fr : List State) (f : Nat) :
    Nat → Nat → List Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat → Nat → Nat → Nat)
    (fun _ _ _ _ _ => 0) (fun _ ih num den ts H sp =>
      sel (Nat.ble 4 sp) 1 (threeNode k pm leaf fr ih num den ts H sp)) f
theorem capRun_eq {k : K} {C : SharpCheck.Cfg} (hk : Match k C) {pm : ℕ → ℕ}
    (hpm : ∀ r, pm r = C.pm r) {leaf : ℕ → ℕ → ℕ} (hleaf : ∀ sp n, leaf sp n = C.leaf sp n)
    (fr : List State) : ∀ f num den tops H sp,
      capRun k pm leaf fr f num den tops H sp = FeCheck.capRun C fr f num den tops H sp := by
  intro f
  induction f with
  | zero => intro num den tops H sp; rw [FeCheck.capRun]; rfl
  | succ f ih =>
    intro num den tops H sp
    rw [FeCheck.capRun]
    change sel (Nat.ble 4 sp) 1 (threeNode k pm leaf fr (capRun k pm leaf fr f) num den tops H sp) = _
    cases hsp : Nat.ble 4 sp <;> try rfl
    obtain ⟨hP, hB, htn, htd, hln, hld, hv⟩ := hk
    show Bool.rec (motive := fun _ => ℕ)
      (Bool.rec (motive := fun _ => ℕ)
        (Bool.rec (motive := fun _ => ℕ)
          (Option.rec (motive := fun _ => ℕ) 0
            (fun E => body k pm leaf (capRun k pm leaf fr f) num den sp tops E
              (sortCands (successors tops
                (maxF H (num * k.tden / (k.tnum * den - num * k.tden)))
                (minF (k.B - 1) (8 * E)) (4 - sp))))
            (findEnd k leaf num den (lenL tops) sp 128
              (maxF (maxF H (num * k.tden / (k.tnum * den - num * k.tden)))
                (2 * lenL tops + 1))))
          0 (Nat.ble (k.lnum * den) (num * k.lden)))
        1 (Nat.ble (k.tnum * den) (num * k.tden)))
      1 (memState fr (num, den, tops, H, sp)) = _
    rw [memState_eq, htn, htd, hln, hld, hB, lenL_eq, maxF_eq, maxF_eq, findEnd_eq
      ⟨hP, hB, htn, htd, hln, hld, hv⟩ hleaf]
    simp only [sel_eq, minF_eq, natMax_eq, natMin_eq, successors_eq, sortCands_eq]
    cases fr.contains (num, den, tops, H, sp) <;> try rfl
    cases Nat.ble (C.tnum * den) (num * C.tden) <;> try rfl
    cases Nat.ble (C.lnum * den) (num * C.lden) <;> try rfl
    cases SharpCheck.findEnd C num den tops.length sp 128
      (max (max H (num * C.tden / (C.tnum * den - num * C.tden))) (2 * tops.length + 1)) with
    | none => rfl
    | some E =>
      exact body_eq ⟨hP, hB, htn, htd, hln, hld, hv⟩ hpm hleaf ih num den sp tops E _

def capOf (s v bits : ℕ) (tabs : List (List (ℕ × ℕ) × ℕ)) (fr : List State)
    (num den : ℕ) (tops : List ℕ) (H sp : ℕ) :=
  capRun (kOf s v bits) (pmLit (2^(bits+40))) (leafF tabs) fr 96 num den tops H sp

theorem capOf_eq (s v bits : ℕ) (tabs : List (List (ℕ × ℕ) × ℕ)) (fr : List State)
    (num den : ℕ) (tops : List ℕ) (H sp : ℕ) : capOf s v bits tabs fr num den tops H sp =
    FeCheck.capRun (FeCheck.cfgOf s v bits tabs) fr 96 num den tops H sp :=
  capRun_eq (kOf_match s v bits tabs) (fun r => pmLit_eq _ r) (fun sp n => leafF_eq tabs sp n) fr
    96 num den tops H sp
end
end FeFast
namespace FeCert
open TernaryCheck (Cand update ble_iff blt_iff ble_false blt_false)
open TernarySupport (weight tops spent)
open SharpCheck (Cfg Frontier Inv inv_shift B_pos weight_mono' weight_insert')
theorem capRun_sound {C : Cfg} {X : Finset ℕ} (c : Data C.s C.v C.B X) (budget3 : spent X ≤ 3) (hv : 1 ≤ C.v)
    (cut : ThreeCuts C X) (fr : SharpCheck.Frontier)
    (hfr : ∀ st ∈ fr, Inv X st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 → False) :
    ∀ f num den (ts : List ℕ) H sp, FeCheck.capRun C fr f num den ts H sp ≠ 0 → Inv X num den ts H sp →
      False := by
  intro f
  induction f with
  | zero => intro num den ts H sp h; exact absurd rfl h
  | succ f ih =>
    intro num den ts H sp hrun hI
    classical
    obtain ⟨hden, hw, hnd, hts, hsp⟩ := hI
    set K := X.filter (· ≤ H) with hKdef
    have hKX : K ⊆ X := Finset.filter_subset _ _
    have hdq : (0 : ℚ) < den := by exact_mod_cast hden
    have h2s : (0 : ℚ) < 2 ^ C.s := by positivity
    have hupper : weight X < (3 : ℚ) ^ C.v / 2 ^ C.s := c.window.2
    have hb3 : sp ≤ 3 := by
      rw [hsp]
      exact (Finset.sum_le_sum_of_subset (f := fun r => (r+1).factorization 3) hKX).trans budget3
    rw [FeCheck.capRun, ble_false (by omega : ¬ 4 ≤ sp), cond_false] at hrun
    by_cases h0 : fr.contains (num, den, ts, H, sp) = true
    · exact hfr _ (List.contains_iff_mem.mp h0) ⟨hden, hw, hnd, hts, hsp⟩
    rw [Bool.not_eq_true] at h0
    rw [h0, cond_false] at hrun

    by_cases h1 : C.tnum * den ≤ num * C.tden
    · have h1q : ((3 ^ C.v * den : ℕ) : ℚ) ≤ ((num * 2 ^ C.s : ℕ) : ℚ) := by exact_mod_cast h1
      push_cast at h1q
      have hK : (3 : ℚ) ^ C.v / 2 ^ C.s ≤ weight K := by
        rw [← hw, div_le_div_iff₀ h2s hdq]; linarith
      linarith [weight_mono' hKX]
    rw [ble_false h1, cond_false] at hrun

    by_cases h2 : C.lnum * den ≤ num * C.lden
    · rw [ble_iff.mpr h2, cond_true] at hrun; exact hrun rfl
    rw [ble_false h2, cond_false] at hrun
    dsimp only at hrun
    generalize hD : Nat.max H (num * C.tden / (C.tnum * den - num * C.tden)) = D at hrun
    cases hEq : SharpCheck.findEnd C num den ts.length sp 128 (Nat.max D (2 * ts.length + 1)) with
    | none => rw [hEq] at hrun; exact hrun rfl
    | some E =>
      rw [hEq] at hrun
      dsimp only at hrun
      obtain ⟨hfE, hEB, hE0⟩ := SharpCheck.findEnd_spec _ _ _ hEq
      have hDE : D ≤ E := le_trans (Nat.le_max_left _ _) hE0
      have hHD : H ≤ D := by rw [← hD]; exact Nat.le_max_left _ _
      set PE := Nat.min (C.B - 1) (8 * E) with hPE
      have hPEB : PE < C.B := by
        have := B_pos C; rw [hPE]; exact lt_of_le_of_lt (Nat.min_le_left _ _) (by omega)
      have hEPE : E ≤ PE := by rw [hPE]; exact Nat.le_min.mpr ⟨by omega, by omega⟩
      set cs := SharpCheck.sortCands (FeCheck.successors ts D PE (4 - sp)) with hcs
      rw [SharpCheck.body] at hrun

      have hcut : ∀ n, D ≤ n → n < C.B → (∀ p ∈ X, H < p → n < p) →
          (SharpCheck.attachCut C num den sp (ts.map (fun t => SharpCheck.parentsOf t cs)) PE n ||
            SharpCheck.forcesNext C num den ts.length sp n) = true → False := by
        intro n hDn hnB hmiss hc
        have hI' := inv_shift ⟨hden, hw, hnd, hts, hsp⟩ (hHD.trans hDn) hmiss
        rcases Bool.or_eq_true_iff.mp hc with ha | hf
        · exact cut.attach num den ts n sp D PE hI' hDn hnB hPEB ha
        · exact cut.forces num den ts n sp hI' hnB hf
      by_cases hex : ∃ p ∈ X, H < p ∧ p ≤ E
      ·
        have hne : (X.filter (fun x => H < x)).Nonempty :=
          let ⟨p, hp, hHp, _⟩ := hex; ⟨p, Finset.mem_filter.mpr ⟨hp, hHp⟩⟩
        obtain ⟨p, hpdef⟩ : ∃ p, p = (X.filter (fun x => H < x)).min' hne := ⟨_, rfl⟩
        have hpmem : p ∈ X.filter (fun x => H < x) := hpdef ▸ Finset.min'_mem _ hne
        have hpmin : ∀ x ∈ X, H < x → p ≤ x := fun x hx hHx =>
          hpdef ▸ Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hx, hHx⟩)
        obtain ⟨hpX, hHp⟩ := Finset.mem_filter.mp hpmem
        have hpE : p ≤ E := let ⟨r, hr, hHr, hrE⟩ := hex; (hpmin r hr hHr).trans hrE
        have hpK : p ∉ K := fun h => by have := (Finset.mem_filter.mp h).2; omega
        have hlt : ∀ t ∈ K, t < p := fun t ht => by have := (Finset.mem_filter.mp ht).2; omega
        have hmin' : ∀ t ∈ X \ K, p ≤ t := fun t ht => by
          obtain ⟨htX, htK⟩ := Finset.mem_sdiff.mp ht
          exact hpmin t htX (by
            by_contra h
            exact htK (Finset.mem_filter.mpr ⟨htX, by omega⟩))

        have hpD : D < p := by
          rw [← hD]
          refine Nat.max_lt.mpr ⟨hHp, ?_⟩
          by_contra hle
          push Not at hle
          have hmul : p * (C.tnum * den - num * C.tden) ≤ num * C.tden :=
            (Nat.le_div_iff_mul_le (by omega)).mp hle
          have hle2 : num * C.tden ≤ C.tnum * den := by omega
          have hmq : (p : ℚ) * (3 ^ C.v * den - num * 2 ^ C.s) ≤ num * 2 ^ C.s := by
            have : ((p * (C.tnum * den - num * C.tden) : ℕ) : ℚ) ≤ ((num * C.tden : ℕ) : ℚ) := by
              exact_mod_cast hmul
            simp only [Cfg.tnum, Cfg.tden] at this hle2
            push_cast [Nat.cast_sub hle2] at this
            linarith
          have hins := weight_mono' (Finset.insert_subset hpX hKX)
          rw [weight_insert' hpK, ← hw] at hins
          have hp0 : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
          have hge : (3 : ℚ) ^ C.v / 2 ^ C.s ≤ (1 + 1 / (p : ℚ)) * (num / den) := by
            rw [show (1 + 1 / (p : ℚ)) * (num / den) = (num * (p + 1)) / (den * p) by field_simp,
              div_le_div_iff₀ h2s (by positivity)]
            nlinarith
          linarith

        obtain ⟨j, hj, U, hU, hshift⟩ := c.least_shift hKX (Finset.mem_sdiff.mpr ⟨hpX, hpK⟩) hmin'
        set w := (p + 1).factorization 3 with hwdef
        have hpB : p < C.B := lt_of_le_of_lt hpE hEB
        have hcap : sp + w + 1 ≤ 4 := by
          have hsub : insert p K ⊆ X := Finset.insert_subset hpX hKX
          have hle := (Finset.sum_le_sum_of_subset (f := fun r => (r+1).factorization 3) hsub).trans
            budget3
          rw [Finset.sum_insert hpK] at hle
          rw [hsp]
          unfold spent
          omega
        have hpo := c.prime p hpX
        have hkeep := FeCheck.keep_of_prime hpo.1 hpo.2 (c.excl p hpX)
        have hUts : U ⊆ ts.toFinset := by rw [hts]; exact hU
        have hpos : ∀ t ∈ ts, 1 ≤ t := fun t ht => by
          have h := List.mem_toFinset.mpr ht
          rw [hts] at h
          exact (c.prime t (hKX (Finset.mem_filter.mp h).1)).1.one_lt.le
        obtain ⟨g, hg, hgU⟩ := FeCheck.successors_mem hnd hpos hUts hj hshift hpD
          (hpE.trans hEPE) (show w < 4 - sp by omega) hkeep
        have hgc : (p, g, w) ∈ cs := SharpCheck.mem_sortCands.mpr hg
        rcases SharpCheck.loop_spec cs 1 (SharpCheck.sorted_sortCands _) hrun (p, g, w) hgc with
          ⟨y, hy, hyp, hyc⟩ | hchild
        ·
          have hyD : D < y.1 := FeCheck.successors_gt (SharpCheck.mem_sortCands.mp hy)
          rcases hyc with hyE | hyc
          · simp only at hyp; omega
          · exact hcut (y.1 - 1) (by omega) (by simp only at hyp; omega)
              (fun q hq hHq => by have := hpmin q hq hHq; simp only at hyp; omega) hyc
        ·
          have hK' : X.filter (· ≤ p) = insert p K := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_insert, hKdef]
            constructor
            · rintro ⟨hxX, hxp⟩
              by_cases hxH : x ≤ H
              · exact Or.inr ⟨hxX, hxH⟩
              · left; have := hpmin x hxX (by omega); omega
            · rintro (rfl | ⟨hxX, hxH⟩)
              · exact ⟨hpX, le_rfl⟩
              · exact ⟨hxX, by omega⟩
          refine ih _ _ _ _ _ hchild ⟨Nat.mul_pos hden (by omega), ?_, ?_, ?_, ?_⟩
          · simp only
            rw [hK', weight_insert' hpK, ← hw]
            have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
            push_cast
            field_simp
          · simp only [update]
            refine List.nodup_cons.mpr ⟨?_, hnd.filter _⟩
            intro hm
            have h := List.mem_toFinset.mpr (List.mem_of_mem_filter hm)
            rw [hts] at h
            exact hpK (Finset.mem_filter.mp h).1
          · simp only
            rw [hK']
            have ht := tops_insert c.prime hKX hpX hpK hlt hU hshift
            change tops (insert p K) = _ at ht
            rw [ht]
            ext t
            have hm : t ∈ ts ↔ t ∈ tops K := by
              rw [← List.mem_toFinset, hts]
            simp only [update, List.toFinset_cons, List.toFinset_filter, Finset.mem_insert,
              Finset.mem_filter, List.mem_toFinset, Bool.not_eq_true', List.contains_eq_mem,
              decide_eq_false_iff_not, hgU, hm]
          · simp only
            rw [hK']
            unfold spent at hsp ⊢
            rw [Finset.sum_insert hpK]
            omega
      ·
        push Not at hex
        exact hcut E hDE hEB (fun q hq hHq => hex q hq hHq) (by rw [hfE, Bool.or_true])

def CapRefuted (C : Cfg) (st : TernaryCheck.State) : Prop :=
  ∀ X : Finset ℕ, Data C.s C.v C.B X → spent X ≤ 3 → ThreeCuts C X →
    Inv X st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 → False

theorem cap_refuted {C : Cfg} (hv : 1 ≤ C.v) {fr : SharpCheck.Frontier}
    (hfr : ∀ st ∈ fr, CapRefuted C st) {st : TernaryCheck.State}
    (h : FeCheck.capRun C fr 96 st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 ≠ 0) : CapRefuted C st :=
  fun X c h3 cut inv => capRun_sound c h3 hv cut fr (fun st' hs => hfr st' hs X c h3 cut) 96 _ _ _ _ _ h inv
def CapFrontier (C : Cfg) : Frontier → Prop
  | [] => True
  | st :: rest => CapRefuted C st ∧ CapFrontier C rest

theorem forall_of_capFrontier {C : Cfg} : ∀ {fr : Frontier}, CapFrontier C fr →
    ∀ st ∈ fr, CapRefuted C st := by
  intro fr
  induction fr with
  | nil => intro _ st h; simp at h
  | cons a rest ih =>
    intro h st hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact h.1
    · exact ih h.2 st hs

end FeCert



namespace ThreeTab
def lit : List (List (Nat × Nat) × Nat) := FeTab.tab_7_5_75.tail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lit_ok : FeCheck.tablesOf 4 75 = lit := by decide +kernel
end ThreeTab

namespace FeFull

abbrev cfg := FeCheck.cfgOf 7 5 75 ThreeTab.lit
abbrev Closed := FeCert.CapRefuted cfg

noncomputable def scan (fr : List FeFast.State) (st : FeFast.State) : Nat :=
  FeFast.capOf 7 5 75 ThreeTab.lit fr st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2

theorem close {fr : List FeFast.State} {st : FeFast.State}
    (cert : scan fr st ≠ 0) (frontier : FeCert.CapFrontier cfg fr) : Closed st :=
  FeCert.cap_refuted (by decide) (FeCert.forall_of_capFrontier frontier)
    (by rw [← FeFast.capOf_eq]; exact cert)

def state0 : FeFast.State := (1, 1, [], 4, 0)

def state1 : FeFast.State := (5160960,2947945,[31,19,13,11],31,2)
def state2 : FeFast.State := (137069717650145280,72225125972394395,[3181,103,47,31],3181,3)
def state3 : FeFast.State := (170927919432990720,90071384700562265,[3967,103,47,43,37],3967,3)
def state4 : FeFast.State := (7706929304036810120232960,4059974240588927235920345,[8191,5503,3967,103,47,37],8191,3)
def state5 : FeFast.State := (6982459308610519952170857028467598295040,3678012766213340345784081517622500201895,[524287,131071,13183,8191,5503,3967,47,37],524287,3)
def state6 : FeFast.State := (126254915858731023389656350720,66506438035087217051611171445,[16381,5503,3967,103,47,37],16381,3)
def state7 : FeFast.State := (84676732384210430320988651520,44603935713821792722231512695,[8191,7933,7621,47,43],8191,3)
def state8 : FeFast.State := (20650284080002166063240144423485440,10877606406465434412963321232442345,[243871,8191,7933,47,43],243871,3)
def state9 : FeFast.State := (22194787678690164312294977427210240,11691182193885543912216824023999145,[262111,7933,7621,47,43],262111,3)
def state10 : FeFast.State := (39869043242434560,21024761218365905,[751,127,43,37,31,13],751,3)
def state11 : FeFast.State := (44573590345041838080,23484658280914715885,[1117,751,127,37,31],1117,3)
def state12 : FeFast.State := (365146852106582737551360,192362835978972437814035,[8191,1117,751,127,37,31],8191,3)
def state13 : FeFast.State := (16906113849296574176481145506370682880,8905402611253506506481521607836702285,[75181,16381,1117,751,31],75181,3)
def state14 : FeFast.State := (1815119202460073374550342340937869876935978229408753380229120,956112504398490960461221596530850377764342351070670776391245,[6152191,524287,253951,131071,75181,16381,1117],6152191,3)
def state15 : FeFast.State := (321831453838282031380024222151036372441503827367034880,169524500532733631171966656161266183278744979003947955,[571903,253951,131071,75181,16381,751],571903,3)
def state16 : FeFast.State := (66342087955411107840,34964177906142500015,[1663,751,127,43,37,31],1663,3)
def state17 : FeFast.State := (263245405007071275909120,138702893753667297559505,[3967,1663,751,127,43,37],3967,3)
def state18 : FeFast.State := (1085851361653947045629030986458071040,571979547879966628748925000622645445,[63463,8191,1663,751,127,43,37],63463,3)
def state19 : FeFast.State := (19558571338501496580672477018394012891565159381729280,10302472159502297930685728251582922610092205076661915,[524287,262111,131071,63463,1663,751,127,43,37],524287,3)
def state20 : FeFast.State := (529203472430555152214749647886946896283737938769845788301226010770145280,278757408270306956730079292045646773627001708158058078880288233020756495,[6152191,4194271,1048573,262111,63463,1663,127,43,37],6152191,3)
def state21 : FeFast.State := (96313802916807456263621565262855707728699698487795208025685360640,50733210435428914328346008139951309520147794195872239280802813995,[4696261,1048573,262111,131071,1663,751,127,43],4696261,3)
def state22 : FeFast.State := (365146852106582737551360,192407871017502177582545,[5503,1663,751,127,37,31],5503,3)
def state23 : FeFast.State := (232306010388677877088264053381624028961702241058866092404899840,122367354569462439617641838966744578577522139992318503617677465,[524221,253951,131071,75181,6007,5503,1663],524221,3)
def state24 : FeFast.State := (2991283012457125786020741120,1576012871504360336578626095,[8191,5503,1663,751,127,37,31],8191,3)
def state25 : FeFast.State := (398583264436109935902720,210029816682197997590105,[6007,1663,127,43,37,31],6007,3)
def state26 : FeFast.State := (29814077041193896020620951724676382366186858753491115210850403614720,15704543241101915282581917383713638486483083557695087712481553295265,[1202743,524287,253951,131071,16381,6007,1663,43],1202743,3)
def state27 : FeFast.State := (125048348539722404650201880432161859619791288437722686777643944069918883840,65869110284399771314190141206905986208339889356617333234917717021284426815,[4194271,1202743,524287,253951,16381,6007,1663,43],4194271,3)
def state28 : FeFast.State := (17048922390325975476837872348577523607345638683652972093827244163328008210260038694993920,8980503598375365619111746010338357870416559614585593259939342948549620037897218421354495,[16777183,8126431,4194271,1202743,16381,6007,1663,43],16777183,3)
def state29 : FeFast.State := (1203208206941690753089582082212957212197493069035615179704030481779891584850984960,633788824617208388798172629854800605655432540015678653198383882868928541601601545,[9621943,4194271,524287,253951,16381,6007,1663,43],9621943,3)
def state30 : FeFast.State := (91459585198144880640,48209777473713020165,[2293,751,127,43,13],2293,3)
def state31 : FeFast.State := (126863295597426769920,66879765435621943805,[3181,751,127,31,13],3181,3)
def state32 : FeFast.State := (2516766833192720791209246720,1326166024957849135257332135,[6007,3301,3181,31],6007,3)
def state33 : FeFast.State := (2665058354322917721982894080,1404318642376706900178440105,[6361,3301,751,31],6361,3)
def state34 : FeFast.State := (503393556930589423042560,265312029483112251074435,[3967,3181,751,127,13],3967,3)
def state35 : FeFast.State := (131647580786518917120,69402736781825852405,[3301,751,43,37,31],3301,3)
def state36 : FeFast.State := (153416078396888186880,80882256407053636535,[3847,751,127,43,31],3847,3)
def state37 : FeFast.State := (158200363585980334080,83405227753257545135,[3967,751,127,43,37,13],3967,3)
def state38 : FeFast.State := (535005757440,286101010195,[61,43,37,13],61,2)
def state39 : FeFast.State := (65878468948131840,34732376536662805,[1663,73,61,43],1663,2)
def state40 : FeFast.State := (1055839846690392977250682813808640,556168619394977071856616266118095,[242797,8191,4127,1951],242797,3)
def state41 : FeFast.State := (1085975886268826174115349046231040,572042985768561552340173932498645,[249727,8191,4127,1663,73],249727,3)
def state42 : FeFast.State := (707785621712690447646720,372899055026529316450165,[5503,1951,1663,73],5503,2)
def state43 : FeFast.State := (5798179813070360147121930240,3054416159722301631043301515,[8191,5503,1951,1663,73],8191,2)
def state44 : FeFast.State := (13672318047421287563087288495432936997610693483498045440,7201883511654256017674865767072608866434550627509880535,[2096893,524287,131071,15607,5503,1663,73],2096893,2)
def state45 : FeFast.State := (53113783636444700443879479553826019794334098502501734987857920,27977639403918569187014735261353357528232349937579676076310345,[3884767,2096893,524287,131071,15607,5503],3884767,2)
def state46 : FeFast.State := (57345420761393778629805247692316495526842598578418314043719680,30206651158309608041509176915725398262829309094996494141414985,[4194271,2096893,524287,15607,5503,1663,73],4194271,2)
def state47 : FeFast.State := (11952250604274700872313531602818826240,6295860626015086728621904679566726955,[132071,15607,8191,1663,73],132071,3)
def state48 : FeFast.State := (13529811575061215694578428650643783680,7126848825034515610460741686738681315,[149503,15607,8191,5503,1663],149503,2)
def state49 : FeFast.State := (21972731102858204785238209810567004160,11574199274743017107837546399169860185,[242797,15607,8191,5503],242797,2)
def state50 : FeFast.State := (23720609291807880512476864100475863040,12494902927557453169324197268635161155,[262111,15607,5503,1663,73],262111,2)
def state51 : FeFast.State := (94985781697718639930151461191680,50034391112411023018120322117215,[16381,5503,1951,1663,73],16381,2)
def state52 : FeFast.State := (3109107701095842514531367531377572320378880,1637724069627750212222955987750290258226655,[249727,131071,16381,5503,1663,73],249727,2)
def state53 : FeFast.State := (65418042824109275226330934910316585625669854455641130076733440,34458887983644853970175622101862192710331629338423277752137315,[38273023,1048573,249727,131071,16381,5503,1663],38273023,2)
def state54 : FeFast.State := (2442431736436159299850468808222290486025277614095073280,1286548852176385310386035096102823188815817619492994585,[1498361,524287,131071,16381,5503,1663,73],1498361,3)
def state55 : FeFast.State := (790086275400212592721920,416267289665267961285365,[6143,1951,1663,73,43],6143,3)
def state56 : FeFast.State := (807317974766037541847040,425347513792753865047735,[6277,1951,1663],6277,2)
def state57 : FeFast.State := (712329219951919026425538880797681283108165386240,375219770590085679976666451347938452167160086735,[262111,249727,131071,12553,1663],262111,2)
def state58 : FeFast.State := (1053448367200283456962560,555045640509231624758005,[8191,1951,1663,73,43],8191,2)
def state59 : FeFast.State := (192892157080130027520,101661666122812030235,[2927,1663,73,43],2927,3)
def state60 : FeFast.State := (271946319817888235520,143340517966807396235,[4127,1663,73,61],4127,3)
def state61 : FeFast.State := (362595093090517647360,191132268081255415915,[5503,1663,73,61],5503,2)
def state62 : FeFast.State := (55640598773760,29468404050085,[103,61,43,37],103,2)
def state63 : FeFast.State := (39639392700880605764327693761904640,20880121498659764166846985136527355,[262111,131071,13183,191,61,43,37],262111,3)
def state64 : FeFast.State := (21365989929123840,11286398751182555,[383,103,61,43,37],383,3)
def state65 : FeFast.State := (167528609945663552815292743680,88257445735074114947764481165,[3181,1951,1531,823],3181,3)
def state66 : FeFast.State := (82587473926985199585853440,43530509007151454884711115,[3061,823,61,43,37],3061,3)
def state67 : FeFast.State := (372799857306411190930542428160,196453187149274515894701261995,[4513,3061,823,43],4513,3)
def state68 : FeFast.State := (454561456494126538520537333760,239548391066354456230565265845,[5503,3061,823,61,37],5503,3)
def state69 : FeFast.State := (6832429286747843390038027075508023306286530560,3599138966337221980030570955698624141888610195,[24481,8191,5503,823,61,37],24481,3)
def state70 : FeFast.State := (14347005845527509073920,7562709978067491252005,[1663,487,257,127,37],1663,3)
def state71 : FeFast.State := (26296602989690880,13916239236894995,[383,127,61,43,37,13],383,3)
def state72 : FeFast.State := (8500447606210560,4478714327021935,[127,103,73,43,31],127,2)
def state73 : FeFast.State := (46786463624582922240,24646364941601708305,[5503,127,103,73,31],5503,2)
def state74 : FeFast.State := (182997001581122977894257131520,96394254062266277222514123715,[210943,18541,5503,31],210943,2)
def state75 : FeFast.State := (896335070119759624273920,472150413186263925998885,[19157,5503,127,73],19157,3)
def state76 : FeFast.State := (1224027461346338411642880,644773553237242290967105,[26161,5503,73,31],26161,2)
def state77 : FeFast.State := (1311518148324308476231680,690862255678037485497455,[28031,5503,127,103,31],28031,3)
def state78 : FeFast.State := (2970379002597520567173120,1564723771047467655159535,[63487,5503,127,103,73],63487,2)
def state79 : FeFast.State := (3470058434108066176696320,1827946948623773899856935,[74167,5503,103,31],74167,2)
def state80 : FeFast.State := (52226750092557680640,27512742110895746705,[6143,127,103,73,43,31],6143,3)
def state81 : FeFast.State := (529202843405819891213723502851116844974080,278757089605294647470121340206128069991185,[11184127,524287,131071,13183,6143,73,31],11184127,3)
def state82 : FeFast.State := (102942096476324810124731351040,54224809749004568823282678545,[149503,13183,6143,127,43,31],149503,3)
def state83 : FeFast.State := (174860547439236663773516267520,92108149405493262725440021265,[253951,13183,6143,127,73,43],253951,3)
def state84 : FeFast.State := (968388400216204514426880,510113751478118039657405,[18541,6143,103,43,31],18541,3)
def state85 : FeFast.State := (1283315703274327328686080,676015586406819392288555,[24571,127,103,73,43,31],24571,3)
def state86 : FeFast.State := (1311518148324308476231680,690872467146703095509255,[25111,6143,127,103,31],25111,3)
def state87 : FeFast.State := (1366356235921494040903680,719760846363143629549505,[26161,6143,73,43,31],26161,3)
def state88 : FeFast.State := (53365810071789895680,28112889830716685995,[6277,127,103,31],6277,2)
def state89 : FeFast.State := (703574839986477984645120,370612226638338071472085,[13183,6277,127,31],13183,2)
def state90 : FeFast.State := (1396156323098167250780160,735461310861379222315195,[26161,6277,31],26161,2)
def state91 : FeFast.State := (66932524451301949440,35260917896643694255,[7873,103,73,43],7873,2)
def state92 : FeFast.State := (882438402365964901416960,464844680631453821363665,[13183,7873,73,43],13183,2)
def state93 : FeFast.State := (1680809554021094554337280,885436909302619806437305,[25111,7873,103],25111,2)
def state94 : FeFast.State := (69635666790076907520,36685149052636669585,[8191,127,103,73,43,31],8191,2)
def state95 : FeFast.State := (650675670486478623866880,342749347598784403932655,[9343,8191,127,103,43,31],9343,2)
def state96 : FeFast.State := (22707693706670892024857657842604766658560,11961262265666660374584756591401012267665,[1048447,524287,63487,9343,127,103,43],1048447,2)
def state97 : FeFast.State := (42975826684290940149159690240,22637566160856913526540064785,[66047,9343,8191,127,103,31],66047,3)
def state98 : FeFast.State := (51471048238162405062365675520,27112501643106642704284808465,[79103,9343,8191,127,43,31],79103,3)
def state99 : FeFast.State := (61965145451768332308090716160,32640363121179837570910668305,[95231,9343,8191,127,103,43],95231,3)
def state100 : FeFast.State := (85280156076639834358488760320,44921757744339480332625562265,[131063,9343,8191,103,31],131063,3)
def state101 : FeFast.State := (85285361482003726187479695360,44924499739120270607857023505,[131071,9343,8191,127,103,43,31],131071,2)
def state102 : FeFast.State := (16636786035017430874844039133265920,8763467088609930307745277432143855,[195071,131071,9343,8191,103,43,31],195071,3)
def state103 : FeFast.State := (4360701261210488841467120785298596823040,2297001122062637442893422413016657977905,[262111,195071,131071,9343,103,43,31],262111,3)
def state104 : FeFast.State := (6799520999655764068272258169922314567680,3581655289516144346566418122349489970065,[408703,195071,131071,9343,8191,43],408703,3)
def state105 : FeFast.State := (8722467276727218798510231589101722664960,4594571869486034531256848269066405306385,[524287,195071,131071,9343,8191,103,43,31],524287,3)
def state106 : FeFast.State := (4257692570000792254660810845488393748480,2242741066529053401326018428422254922665,[253951,196583,131071,9343,127,103,43],253951,3)
def state107 : FeFast.State := (239313200648570993098636522678454951538443631643790960652850298880,126057986967418703556454314132093280230248987607368886955224110585,[8126431,4194271,3145327,524287,9343,127,103,43],8126431,3)
def state108 : FeFast.State := (9362693544194795336651614939527667370806322952929280,4931791552021534262813921949397270488570836042645705,[4194271,524287,253951,196583,9343,127,103,43],4194271,3)
def state109 : FeFast.State := (17990435292459794016891716858019840,9476508748469247242833184109215215,[210943,131071,9343,8191,127,43,31],210943,2)
def state110 : FeFast.State := (2395318267879489331620838259833099731693731840,1261732774814240616102402564857045488629161455,[524287,253951,210943,131071,9343,8191,127,43],524287,2)
def state111 : FeFast.State := (2511366647321714830759204631845493747494829760184320,1322859942555666131230715661916674771416778440010385,[1048447,524287,253951,210943,131071,9343,127,43],1048447,2)
def state112 : FeFast.State := (42133660333579516911176035802124108172570297935288210554880,22193863339625898370559731880942183391542461158508751045455,[16777183,1048447,253951,210943,131071,9343,127,43],16777183,2)
def state113 : FeFast.State := (81633801146111590782224739259109757781767617590856735784960,43000524151950165564931817320887726867461203190463451974895,[32505727,1048447,524287,210943,131071,9343,127,43],32505727,2)
def state114 : FeFast.State := (2511668457423467646414988857466232718061023170396160,1323018920885292725548344564639846759148345714353715,[1048573,253951,210943,131071,9343,8191,127,43],1048573,2)
def state115 : FeFast.State := (32289929315245462511346411471942448903945535925871580282880,17008687587276934064989574627639236820668080608322786367405,[12855967,1048573,253951,210943,131071,8191,127],12855967,2)
def state116 : FeFast.State := (81643611703186820131165802923828129917992306578595229204480,43005691858131923651760413720116712074710878292401841225805,[32505727,1048573,210943,131071,9343,8191,127,43],32505727,2)
def state117 : FeFast.State := (3564907265867521231826325691392230460059811840,1877814406348964150582973428913189633132201455,[780287,253951,210943,131071,9343,8191,43],780287,3)
def state118 : FeFast.State := (3592977401819233997431257389749649597540597760,1892600365505797515410507129650537092600274415,[786431,253951,210943,131071,9343,8191,127,43],786431,3)
def state119 : FeFast.State := (3670946955880420530278549766730071960862064640,1933670869895530296033340810767654889358434105,[803497,253951,210943,131071,8191,127],803497,2)
def state120 : FeFast.State := (4097801253075818266357450902396359398171607040,2158516599716972560980683528848770308971399055,[896927,253951,210943,131071,8191,127,43],896927,3)
def state121 : FeFast.State := (4790051741259984647291573775950419898023280640,2523159915381587052951371409012000624499135855,[1048447,253951,210943,131071,9343,127,43],1048447,2)
def state122 : FeFast.State := (4715508975377221529355521689089296302080,2483897184570022864066248720050509218865,[262111,210943,131071,9343,127,43,31],262111,2)
def state123 : FeFast.State := (3296178497860480866791744504846930829524336640,1736261519294737972142356319056346297551167055,[699007,262111,210943,131071,9343,31],699007,2)
def state124 : FeFast.State := (3708427154523859081774121632993873469437378560,1953413746758587651010484047158042015501220815,[786431,262111,210943,131071,9343,127,43,31],786431,3)
def state125 : FeFast.State := (3788902030697646744394102966139871400128675840,1995803936110459661208638647814424005830370905,[803497,262111,210943,131071,127,31],803497,2)
def state126 : FeFast.State := (4715796822341900886059791956559024619520,2484048808709998372022134050996256662305,[262127,210943,131071,9343,8191,31],262127,3)
def state127 : FeFast.State := (6091237562191621977827231277222073466880,3208565808565466200725702308882196709915,[338581,210943,131071,9343,8191],338581,2)
def state128 : FeFast.State := (9432169338613160485528124448057505873920,4968410342208696229203281597068117426705,[524287,210943,131071,9343,8191,127,43,31],524287,2)
def state129 : FeFast.State := (13599041999311528136544516339844629135360,7163321392494149398599332367708108664145,[755903,210943,131071,9343,8191,43],755903,3)
def state130 : FeFast.State := (14037720773482867753852403963710584913920,7394396581816823523368576729027212466705,[780287,210943,131071,9343,8191,43,31],780287,3)
def state131 : FeFast.State := (14148254007919740728292186672086258810880,7452620251567418578428543812194230747665,[786431,210943,131071,9343,8191,127,43,31],786431,3)
def state132 : FeFast.State := (21658388119077810272762843596062720,11408621633249331841135898976118255,[253951,131071,9343,8191,127,103,43],253951,2)
def state133 : FeFast.State := (2883320762251389850302313533393661548853985280,1518789172058342385105478596006864219781245805,[507901,262111,131071,9343,127,103,43],507901,2)
def state134 : FeFast.State := (101434285901277621820506096540782053867445060538934304440320,53430405990773713257055851607510784755686560068450525899655,[67108351,524221,507901,9343,127,103,43],67108351,2)
def state135 : FeFast.State := (1511690475799256681835299357795896026125558234480640,796281418650952154059796056664650821196450019366035,[524287,507901,262111,131071,9343,127,103,43],524287,2)
def state136 : FeFast.State := (127370923732719277270679738248523074827625128167466169227008928645120,67092503078711698035855739911122952032038872471163247862210260369555,[1560271871,54001663,524287,262111,131071,9343,127,43],1560271871,3)
def state137 : FeFast.State := (175307253085358299988095156620001839873586711312281994408858044334080,92342915280198963068790862736909376029614327835396549202740990399635,[2147483647,54001663,524287,507901,262111,131071,9343,127,43],2147483647,2)
def state138 : FeFast.State := (101447056564983998742955275328340934676635158196025326305280,53437132937606043638850868759067276601289607853572674258285,[67108351,524287,507901,262111,9343,127,103,43],67108351,2)
def state139 : FeFast.State := (54463557439038403976206411152287549535581629561275155220674107146240,28688622935447086872292527059856501087120163850629685171496561245995,[536866807,524287,507901,262111,9343,127,103,43],536866807,2)
def state140 : FeFast.State := (78524193690051793429011688396878486132313254387969255905805698334720,41362538388924870949803132883794051213013831311209012344996113454055,[774041123,67108351,524287,262111,9343,103,43],774041123,3)
def state141 : FeFast.State := (81047507023192179686480958522996477182075874711351265836163494051840,42691691097657065344865172868015558433642134390430927600647984949195,[798914327,67108351,524287,507901,9343,103,43],798914327,3)
def state142 : FeFast.State := (81057556368615507001396435672570502635064942190122164104987295088640,42696984580045864599548037435074831638062258138984902509760010661295,[799013387,67108351,507901,262111,9343,103,43],799013387,3)
def state143 : FeFast.State := (81057710973929712037010519936410103026649389382103254847584584335360,42697066018236461511158543043798820456591798504347271354515580287635,[799014911,67108351,524287,507901,262111,9343,103,43],799014911,3)
def state144 : FeFast.State := (81695336158557605964309616728431324303372444341912732831011160719360,43032934429889196777241812409210186010213884076589331684031178998135,[805300211,524287,507901,262111,9343,127,103,43],805300211,3)
def state145 : FeFast.State := (81695804843958936190383809181803341238490650396343598468018691112960,43033181309443368517163423900223852901031782034577615189786252274835,[805304831,67108351,507901,262111,9343,127,103,43],805304831,3)
def state146 : FeFast.State := (108921299121218050549732886164551075942060116982201248701441785200640,57374182480374259602921369715959651124474605571909948582295917787795,[1073676287,67108351,524287,507901,262111,9343,103],1073676287,3)
def state147 : FeFast.State := (109778737759069820505828243588048239789221811470086710441400116183040,57825837402933540892240428366780788471690833440656973110940883270595,[1082128367,67108351,507901,262111,9343,127,103],1082128367,3)
def state148 : FeFast.State := (131462885407697551302480924848324994484312048744396541435036848619520,69247939923928259552071677624255304482650350676619292174533276897155,[1295876783,67108351,524287,507901,9343,127,43],1295876783,3)
def state149 : FeFast.State := (136303361591963325037591059590106595536505890872896530677760,71797656113581365047199764187903275575099391396511455794405,[90166183,524287,507901,131071,9343,127,103],90166183,2)
def state150 : FeFast.State := (152152589684052083762892345588956199668657738648814731919360,80146220870542153849310452356240407230884299837553487789805,[100650623,524287,507901,131071,9343,127,103,43],100650623,3)
def state151 : FeFast.State := (163267290883985166917573020446551809608953853316717168558080,86000878408610442260130794743275139064429556212042221395235,[108003121,507901,262111,131071,9343,127,43],108003121,2)
def state152 : FeFast.State := (195018432504625240062050916297468920441560076824141690306560,102725759922534842848825463092116278786419711770201230437855,[129006853,524287,262111,131071,9343,103,43],129006853,2)
def state153 : FeFast.State := (294831016069984614896958865583575060825035706694765390069760,155301936668385685348711645099000544962164472737384940967405,[195033983,524287,262111,131071,9343,127,103,43],195033983,3)
def state154 : FeFast.State := (2267535713698885022752949036693844039188337351720960,1194422887371014260260886637736274235226784919671955,[786431,507901,262111,131071,9343,127,103,43],786431,3)
def state155 : FeFast.State := (2316742465827467241938208319454740267181079464509440,1220342543381361931405096735455727380001571660580085,[803497,507901,262111,131071,127,103],803497,2)
def state156 : FeFast.State := (2586131124644614595651953472879710065690507309219840,1362243015726772860445501600680648704055733456141235,[896927,507901,262111,131071,127,103,43],896927,3)
def state157 : FeFast.State := (2975968152574607089763732777391488996820910080,1567591279728916271994697972788622916981743405,[524221,253951,131071,9343,127,103,43],524221,2)
def state158 : FeFast.State := (1756684779039962493075902651860960675432303120322753941545387294720,925331906161049372821153898081815674524598210384924696522306920755,[67108351,16777183,524221,253951,9343,127,103,43],67108351,2)
def state159 : FeFast.State := (50717529894684027920964115196318733222885912882938243973120,26715408037930674845578848514636806504869976801793451324845,[32505727,524287,524221,131071,9343,127,103,43],32505727,2)
def state160 : FeFast.State := (1572453956329981192517720179849224522096219751710720,828288583157003966545374498955970942743564525564115,[528383,524221,253951,131071,9343,127,103],528383,3)
def state161 : FeFast.State := (1687112057312375654472137276296563810165735775272960,888684739982399652672786222451571006489037135471955,[566911,524221,253951,131071,9343,127],566911,2)
def state162 : FeFast.State := (2080225546394870952601567321258869940689790713200640,1095757277669470576538197845865056939330657512298835,[699007,524221,253951,131071,9343,103],699007,2)
def state163 : FeFast.State := (2340396586165553402817071895589543474747861956034560,1232802377708491352701062321438129509224869447737555,[786431,524221,253951,131071,9343,127,103,43],786431,3)
def state164 : FeFast.State := (2391184458657391647410979759168506625967607607459840,1259554890488345037798923837041740147926079880687285,[803497,524221,253951,131071,127,103],803497,2)
def state165 : FeFast.State := (2669229163152437187807605312560193442940585236234240,1406014943753417685091388468639381187059684167016435,[896927,524221,253951,131071,127,103,43],896927,3)
def state166 : FeFast.State := (2976342829520767159482142928745891975470776320,1567788641193760504625499962915313852889539535,[524287,262111,253951,131071,9343,127,103,43],524287,2)
def state167 : FeFast.State := (2080487448577652410615293764336808457989876413890560,1095895234714926949056756852577544790366758361741745,[699007,524287,262111,253951,131071,9343,103],699007,2)
def state168 : FeFast.State := (8726130251920687331576229407532474284710114926241586872320,4596481602003011369547232620817271365436373960660910542895,[4194271,699007,524287,262111,253951,9343,103],4194271,2)
def state169 : FeFast.State := (2340691244105675958765860627739489318053433562890240,1232957588882650267413136561335453188641773466049585,[786431,524287,262111,253951,131071,9343,127,103,43],786431,3)
def state170 : FeFast.State := (2391485510834277371109582878961466710506817831567360,1259713469833262984185075343702565934855186347753895,[803497,524287,262111,253951,131071,127,103],803497,2)
def state171 : FeFast.State := (2669565221396402646819999492794195397775052463144960,1406191962579996028132235805237743708130656026508945,[896927,524287,262111,253951,131071,127,103,43],896927,3)
def state172 : FeFast.State := (3120915706121908903486828539366794932287293808967680,1643940838862465033616674372613999392665943138833555,[1048573,262111,253951,131071,9343,127,103,43],1048573,2)
def state173 : FeFast.State := (11000338642455857993156793788127447613440,5794450336148968891444764225869437832755,[507901,131071,9343,8191,127,103,43],507901,2)
def state174 : FeFast.State := (3269577398273670049492633795960455866053032557936640,1722250097587777455391773112459278174877440004154035,[566911,524287,507901,131071,9343,8191,127],566911,2)
def state175 : FeFast.State := (4226734944429947258625315733976774757719896841471372820480,2226431513083181669819411009366527470019395850100006588365,[1048447,699007,524287,507901,131071,9343,103],1048447,2)
def state176 : FeFast.State := (4500190521534498221202776161701273190214334268047360,2370476780123289382875408073933144337013381339436595,[780287,524287,507901,131071,9343,8191,103,43],780287,3)
def state177 : FeFast.State := (4535625092570202931605947627541440695649092805591040,2389141975541228538555800682301917927764746176925235,[786431,524287,507901,131071,9343,8191,127,103,43],786431,3)
def state178 : FeFast.State := (4634050611661240787683506910749171595347919173058560,2440987715287737267533922468503332332023013155535445,[803497,524287,507901,131071,8191,127,103],803497,2)
def state179 : FeFast.State := (5172893706040454832762984458510703176202328379228160,2724823849385728041495361498434080473933823176134995,[896927,524287,507901,131071,8191,127,103,43],896927,3)
def state180 : FeFast.State := (6236223980471935366616504280014907581430497280,3284937634516548103217842732051868871204969805,[566911,507901,131071,9343,8191,127],566911,2)
def state181 : FeFast.State := (7689324713785784384080544112251390901375467520,4050361346120482297902130307232318131160574285,[699007,507901,131071,9343,8191,103],699007,2)
def state182 : FeFast.State := (8583432238644596521764328311350389843395870720,4521334269442670489398760743510986038206900685,[780287,507901,131071,9343,8191,103,43],780287,3)
def state183 : FeFast.State := (8651018319263845313274283652384644881532846080,4556935372307969754267797374914727864251347405,[786431,507901,131071,9343,8191,127,103,43],786431,3)
def state184 : FeFast.State := (11355232990175066992286285743292531343360,5981392010231392442993617066492111559185,[524287,253951,131071,9343,8191,127,103,43],524287,2)
def state185 : FeFast.State := (22354316668770960678452677910200320,11775205551120553249296012287919055,[262111,131071,9343,127,103,43,31],262111,2)
def state186 : FeFast.State := (9136298639793366713126323272610511585280,4812561834359623474647028110109381535665,[408703,262111,131071,9343,127,43],408703,2)
def state187 : FeFast.State := (4790051741259984647291573775950419898023280640,2523163606450903912652266426764917317189195855,[524287,408703,262111,131071,9343,127,43],524287,2)
def state188 : FeFast.State := (11718624592736450548779819719441032151040,6172810029213967544899204857585214931155,[524221,131071,9343,127,103,43,31],524221,2)
def state189 : FeFast.State := (102137861347603522545631887360,53801707841928786669712788005,[156971,9343,8191,43,31],156971,3)
def state190 : FeFast.State := (126928604393138358114960015360,66860457985442472459546943505,[195071,9343,8191,103,43,31],195071,3)
def state191 : FeFast.State := (127912426006913913794246737920,67378694999011834478293117865,[196583,9343,127,103,43,31],196583,3)
def state192 : FeFast.State := (137256128635099746832975134720,72300575630530378518766043665,[210943,9343,8191,127,43,31],210943,2)
def state193 : FeFast.State := (4789448745549758285088507438614427604258652160,2522849503855595708916370321993045631580440365,[524221,253951,210943,9343,127,43],524221,2)
def state194 : FeFast.State := (35976478388803264841884778511728640,18950776179093948043932286471076815,[262111,210943,9343,127,43,31],262111,2)
def state195 : FeFast.State := (165240387871382219488241909760,87041539572058898163101669905,[253951,9343,8191,127,103,43],253951,2)
def state196 : FeFast.State := (170549901342551885058995650560,89838374248464978899192134705,[262111,9343,127,103,43,31],262111,2)
def state197 : FeFast.State := (51068930673801761272815943680,26900820996043118593445441465,[74167,9887,8191,43,31],74167,3)
def state198 : FeFast.State := (90250605129928600657298718720,47540247128404379267888514545,[131071,9887,8191,127,73,43,31],131071,3)
def state199 : FeFast.State := (742594750649380141793280,391173744348264807784855,[10663,8191,127,103,73],10663,2)
def state200 : FeFast.State := (47509726957046042711650467840,25026122642168937607651668335,[63977,8191,127,103,73],63977,3)
def state201 : FeFast.State := (55076767466163226356523991040,29012183097077755998979340785,[74167,10663,8191,103],74167,2)
def state202 : FeFast.State := (7219022065324946405002312553594880,3802655850717078556542221176030735,[131071,74167,10663,8191,103],131071,2)
def state203 : FeFast.State := (63346302609394723615533957120,33368293914140032898471486065,[85303,8191,127,103,73],85303,2)
def state204 : FeFast.State := (8302926575618585213735266827632640,4373615651620248252035556150025615,[131071,85303,8191,127,103,73],131071,2)
def state205 : FeFast.State := (1619668492959068654813765970599954350080,853165578777213446772827973741646743665,[195071,131071,85303,8191,103,73],195071,3)
def state206 : FeFast.State := (1997750557506436551106415080863034245120,1052322541089393071177519058589213148305,[240607,131071,85303,8191,127],240607,2)
def state207 : FeFast.State := (828942977469075507118080,436663329173534278070255,[11903,8191,127,103,73,43],11903,3)
def state208 : FeFast.State := (918076630960373948743680,483620319960909215139055,[13183,8191,127,73,43,31],13183,2)
def state209 : FeFast.State := (3021830928030356026274780565995520,1591751108424201486260138457272455,[131071,25111,13183,8191,127,31],131071,2)
def state210 : FeFast.State := (1661265952651871539636496895683165625243402240,875070253443622607021970129550810194156237205,[1048573,131071,25111,13183,8191,127,31],1048573,2)
def state211 : FeFast.State := (2466583244383849939415194883665814968671928320,1299270772041203242924404764632691215478709385,[1556881,524287,131071,13183,8191,127],1556881,2)
def state212 : FeFast.State := (2284214085821858241685211728958277550080,1203209438111179176068497440267620551865,[755903,131071,25111,13183,8191],755903,3)
def state213 : FeFast.State := (2357898411170950443029895978279512309760,1242022697138994905109464656409752094585,[780287,131071,25111,13183,8191,31],780287,3)
def state214 : FeFast.State := (2376464540392768950455328230076988784640,1251802415949153199041046947091234058105,[786431,131071,25111,13183,8191,127,31],786431,3)
def state215 : FeFast.State := (3168232592831570715035741134856870952960,1668866674374028775664983385111933627385,[1048447,131071,25111,13183,127,31],1048447,2)
def state216 : FeFast.State := (5854797423058814800907387346616320,3084029157749879009370863282974855,[253951,25111,13183,8191,127],253951,2)
def state217 : FeFast.State := (25735524119081202531182837760,13556361188824246209562850705,[28031,13183,8191,127,43,31],28031,3)
def state218 : FeFast.State := (449122175227404249678907173718706199692574720,236574952135465032427639027776864895416871535,[524287,253951,131071,28031,13183,8191,127,43],524287,3)
def state219 : FeFast.State := (3826584428723980817916784652770769896020357074571409489920,2015649868031414032584702041698597907294049615739554668495,[8126431,1048447,524287,131071,28031,13183,127,43],8126431,3)
def state220 : FeFast.State := (470937835766900183702810410774918634636441844449280,248066107285540975447746738273070553981955236069555,[1048573,253951,131071,28031,13183,8191,127,43],1048573,3)
def state221 : FeFast.State := (805717996403159585455964607136579422949283966484480,424411442356837965269633145968223415674645446973905,[1793983,524287,253951,131071,13183,8191,127,43],1793983,3)
def state222 : FeFast.State := (884157932883229036754160316704243056640,465730834039389509520624081022752221105,[262111,131071,28031,13183,127,43,31],262111,3)
def state223 : FeFast.State := (6535587821088909545198944014827520,3442651480263106149164695499385455,[253951,28031,13183,8191,127,43],253951,3)
def state224 : FeFast.State := (30318562660835389283311288320,15970593826069105011537013265,[33023,13183,8191,127,73,31],33023,3)
def state225 : FeFast.State := (3973914645081016144142177182679040,2093281703376703662967167865656815,[131071,33023,13183,8191,127,73,31],131071,3)
def state226 : FeFast.State := (1009183571947614211837194179895707566080,531590981854217271914175246651413826065,[253951,131071,33023,13183,8191,127,73],253951,3)
def state227 : FeFast.State := (644459050048659826312807162920205363635200363817809186382842733527040,339468230506336553414621567015930211556661225637035867363174365653005,[4194271,2113471,524287,524221,253951,13183,127,73],4194271,3)
def state228 : FeFast.State := (87864673594890450148295053413240769402085560578511482558832249814180012167287275520,46282630089179952014983564808856703729314545251354264486431189094067162184334188365,[16777183,8126431,4194271,2113471,524221,13183,127,73],16777183,3)
def state229 : FeFast.State := (8631838115300146210126244618037500385743691938549541360150376008184359813120,4546812698221044833867042001236977090684476819912986903844039941827656300635,[13393927,4194271,2113471,524287,524221,253951,73],13393927,3)
def state230 : FeFast.State := (44772761138675516732331786240,23584712143533659694686295185,[48767,13183,8191,73,43,31],48767,3)
def state231 : FeFast.State := (87430273719618331886758133760,46055646690197345466907346705,[95231,13183,8191,127,73,43],95231,3)
def state232 : FeFast.State := (92218961426707642403405168640,48578210279113447933072657585,[100447,13183,8191,127,31],100447,2)
def state233 : FeFast.State := (945513083675664250306560,498074268687648062955545,[13577,8191,127,103,43],13577,3)
def state234 : FeFast.State := (1140771493355039898992640,600939426631241284471885,[16381,127,103,73,43,31],16381,2)
def state235 : FeFast.State := (21152185029789149807121530880,11142017909169844655393219785,[18541,16381,103,43,31],18541,2)
def state236 : FeFast.State := (1143131671418762386857556911141315365578997760,602143744236832664200454179884955531116010295,[786431,524287,131071,18541,16381,103,43,31],786431,3)
def state237 : FeFast.State := (1524172654757509042150848236774563621707448320,802857049538546086304663525171957204292440485,[1048573,131071,18541,16381,103,43,31],1048573,2)
def state238 : FeFast.State := (17169206554246076722955129256622149907888590581244194979840,9043863739228026503466267253061403548152563659384283533935,[4746493,1048573,131071,16381,103,43,31],4746493,2)
def state239 : FeFast.State := (4160966960725523564927141272822770294243386594426880,2191786096670388660328264244439515244445889552561755,[2729983,1048573,131071,18541,16381,103],2729983,2)
def state240 : FeFast.State := (6392794689015086965240122535752922510746142680023040,3367400040025087231951147388386510115204858645461435,[4194271,1048573,18541,16381,103,43,31],4194271,2)
def state241 : FeFast.State := (6441607842456350949824045601383864685294945419919360,3393112339893608708911140542443667216629528344434045,[4226297,1048573,131071,18541,103,31],4226297,3)
def state242 : FeFast.State := (7290998779499615588833870306773593500400072219688960,3840528516460449671887003431751495527437619577914845,[4783577,1048573,131071,16381,103,31],4783577,3)
def state243 : FeFast.State := (9589237758702273173131448329076487003027865243484160,5051124547177641773582353374817282917502018887626945,[6291437,131071,18541,16381,103,43,31],6291437,3)
def state244 : FeFast.State := (9721331705999487451778493742364791333866762959585280,5120704956232949408698033343889835760569227534699955,[6378103,1048573,131071,16381,103,31],6378103,2)
def state245 : FeFast.State := (9966967371040207609011524444203380007141135330836480,5250093398336581495966892917606548383612997243262555,[6539263,1048573,131071,18541,16381,43],6539263,2)
def state246 : FeFast.State := (1782236048261771631462978133434677715963740160,938791919939533328080255069997142420901747895,[1226111,524287,131071,18541,16381,43],1226111,3)
def state247 : FeFast.State := (1571740387850037034412262203620400824320,827914233261163822641848743840100608585,[566911,131071,18541,16381,31],566911,2)
def state248 : FeFast.State := (4461926518923842416913444209950720,2350330683814014541142611961107255,[210943,18541,16381,43,31],210943,2)
def state249 : FeFast.State := (5371639692685014171818127010037760,2829526590051591220081763557620535,[253951,18541,16381,103,43],253951,2)
def state250 : FeFast.State := (1818744147916973302269129617571840,958030888856458060994090663367445,[63487,25111,16381,127,103],63487,2)
def state251 : FeFast.State := (2096865240050657544530212924887065345130525527900160,1104521707648408720054080220723416439924112353937995,[16777183,131071,63487,25111,16381,127,103],16777183,2)
def state252 : FeFast.State := (29844863809154553837445447680,15721176340099903243068983485,[26161,16381,73,43,31],26161,2)
def state253 : FeFast.State := (1561542964222584565882820713512960,822547667290367037580612284918685,[52321,16381,73,43,31],52321,2)
def state254 : FeFast.State := (1370723535707111479726446740323576350045634560,722027316726827978556056811812329214265257245,[6697087,131071,16381,73,43,31],6697087,2)
def state255 : FeFast.State := (233456919323133282937745227953041571840,122973343902911743219414278432198163555,[149503,52321,16381,43,31],149503,2)
def state256 : FeFast.State := (396556958850253795675074085838043217920,208886802656055999560634070367384974435,[253951,52321,16381,73,43],253951,2)
def state257 : FeFast.State := (207910054841681862026893242315856002636840960,109516635104135631841646154850705166091602845,[524287,253951,52321,16381,73,43],524287,2)
def state258 : FeFast.State := (218009077845561716792987554668106392108922872791040,114836186621048811887090433530268468124170269990185,[1048573,253951,52321,16381,73,43],1048573,2)
def state259 : FeFast.State := (613911247126323786569435666593339146240,323378857561536768255554655529786576955,[393143,52321,73,43,31],393143,3)
def state260 : FeFast.State := (818698237626330416877572306246282772480,431251048840664663032026473023162602595,[524287,52321,16381,73,43,31],524287,2)
def state261 : FeFast.State := (2842186070273406471047604873461760,1497143344044053885740702366260035,[95231,26161,16381,73,43],95231,3)
def state262 : FeFast.State := (2997856879901956623863720328560640,1579144999834014981056550184117795,[100447,26161,16381,31],100447,2)
def state263 : FeFast.State := (3911825989193505680581649718312960,2060590304073234417972294734362435,[131071,26161,16381,73,43,31],131071,2)
def state264 : FeFast.State := (30314861664416830275830415360,15968763383871974652271400105,[26573,16381,127,73,31],26573,3)
def state265 : FeFast.State := (31978106501728478448561684480,16844933067900324445031408435,[28031,16381,127,103,43,31],28031,3)
def state266 : FeFast.State := (36495561615414436448572538880,19224653197360039931540073035,[31991,16381,127,103,73],31991,3)
def state267 : FeFast.State := (37672837796556837624332943360,19844822685643480937115058355,[33023,16381,127,103,73,31],33023,3)
def state268 : FeFast.State := (45119794105178538084956897280,23767755262692224042147523635,[39551,16381,127,73,43,31],39551,3)
def state269 : FeFast.State := (55633144187938585794073067520,29306013018525743719840415795,[48767,16381,103,73,43,31],48767,3)
def state270 : FeFast.State := (60629723328833660551660830720,31938127707170580545827272095,[53147,16381,127,73,31],53147,3)
def state271 : FeFast.State := (72425300570124773107244728320,38151841378537615427266562995,[63487,16381,127,103,73,43],63487,2)
def state272 : FeFast.State := (75345675593113675248665886720,39690246310713593115514588595,[66047,16381,127,103,73,31],66047,3)
def state273 : FeFast.State := (84608740119156599228486123520,44569874454959272345426294795,[74167,16381,103,43,31],74167,2)
def state274 : FeFast.State := (87419601078783417539603988480,46050589202178650870365019435,[76631,16381,127,73,43],76631,3)
def state275 : FeFast.State := (90239588210357076169913794560,47536111464811079325579519155,[79103,16381,127,73,43,31],79103,3)
def state276 : FeFast.State := (102929530302438540006307921920,54220961646657007374044767895,[90227,16381,127,43,31],90227,3)
def state277 : FeFast.State := (1291184533621606019235840,680179348584936490775485,[18541,8191,103,43,31],18541,2)
def state278 : FeFast.State := (1334080104364293394268160,702777400401360679239845,[19157,8191,127,73,43],19157,3)
def state279 : FeFast.State := (1748690864432411301642240,921200777860759409948935,[25111,8191,127,103,31],25111,2)
def state280 : FeFast.State := (30529097097193409054205551727305486594211840,16081255653601231631503072596479469443649685,[253951,52321,50221,8191],253951,2)
def state281 : FeFast.State := (31510059768537199289692247252817444643799040,16597981502813820084051261311575186612159285,[262111,52321,50221,31],262111,2)
def state282 : FeFast.State := (145871225761598414883823017694781767680,76838485889330051665713971546876811445,[63487,50221,26161,8191],63487,2)
def state283 : FeFast.State := (2393692279181879112345830408847360,1260911694849423519973551986239735,[52321,25111,8191,31],52321,2)
def state284 : FeFast.State := (85280156076639834358488760320,44924198333935654144979713145,[48767,25111,8191,103,31],48767,3)
def state285 : FeFast.State := (1821808314561992054538240,959720184366027913013185,[26161,8191,73,43,31],26161,2)
def state286 : FeFast.State := (2754229892881121846231040,1450934330180832918756335,[39551,8191,127,73,43,31],39551,3)
def state287 : FeFast.State := (3395992198018470625935360,1789024663849932465651695,[48767,8191,103,73,43,31],48767,3)
def state288 : FeFast.State := (90648773272629411840,47756530869034892905,[10663,127,103,73],10663,2)
def state289 : FeFast.State := (115419077597126983680,60807504417976811495,[13577,127,103,43],13577,3)
def state290 : FeFast.State := (157615299514356203520,83039842337313696835,[18541,103,43,31],18541,2)
def state291 : FeFast.State := (162851575239781908480,85798730362759208795,[19157,127,73,43],19157,3)
def state292 : FeFast.State := (9413591040,5126476355,[47,37,31,13,11],47,3)
def state293 : FeFast.State := (21793104285495459840,11484205004177770865,[1033,487,73,13],1033,3)
def state294 : FeFast.State := (696605736960,374232773915,[73,47,31,13,11],73,3)
def state295 : FeFast.State := (1318991448793237228172964003840,694992292227537844007978615105,[7933,6007,127,103,73,11],7933,3)
def state296 : FeFast.State := (1653985412625517034446104277230500960010240,871251769591670769543557667509027902597565,[16381,9343,7933,6007,127,103,11],16381,3)
def state297 : FeFast.State := (77920639882093097669099520,41048157339759811128282395,[8191,1033,991,127,103,73],8191,3)
def state298 : FeFast.State := (269269155886060052438147888484188160,141838185153295356555788025376944635,[262111,13183,1033,991,127,73],262111,3)
def state299 : FeFast.State := (1276495922548449126015188336640,672409865382605466092393912495,[16381,1033,991,127,103,73],16381,3)
def state300 : FeFast.State := (12159221760,6653511865,[61,37,13,11],61,2)
def state301 : FeFast.State := (93577370664960,50027755712935,[103,73,61,11],103,2)
def state302 : FeFast.State := (274350420182270257292315197440,144515997801700785499588694345,[74167,1951,823,191,11],74167,3)
def state303 : FeFast.State := (444469283090567759353494896640,234128503887968520814837848995,[120157,1951,191,127,11],120157,3)
def state304 : FeFast.State := (484840608808792567735658741760,255394668085088026429767817985,[131071,1951,823,191,127,73,11],131071,3)
def state305 : FeFast.State := (5086180397888868565647360,2679591654922156587768155,[2683,823,191,127,73],2683,3)
def state306 : FeFast.State := (7962790622924376197038080,4195663265869541492811785,[4201,823,127,73,61],4201,3)
def state307 : FeFast.State := (3162166509510328320,1670977068567741935,[263,127,103,73,61],263,3)
def state308 : FeFast.State := (4599514922924113920,2433400065632871335,[383,127,103,73,61,11],383,3)
def state309 : FeFast.State := (5845216881216061440,3094166663089316815,[487,127,103,73,11],487,2)
def state310 : FeFast.State := (12352212927774720,6553635998394485,[131,103,73,61],131,3)
def state311 : FeFast.State := (17966855167672320,9555301341170585,[191,103,73,61,11],191,3)
def state312 : FeFast.State := (227082240,126761635,[43,31,19,13],43,2)
def state313 : FeFast.State := (10899947520,5957796845,[47,43,31,19,13],47,3)
def state314 : FeFast.State := (24712162395038816025968640,13017953946726849253988855,[6007,607,127,103,61,43],6007,3)
def state315 : FeFast.State := (518560015697494515488925941760,273155727664169477896448144465,[20983,6007,607,127,103],20983,3)
def state316 : FeFast.State := (646519592579005504871391559680,340562693200321103333602435655,[26161,6007,607,61,43],26161,3)
def state317 : FeFast.State := (771810255921852302123052564480,406563719710226229051325930505,[31231,6007,607,127,103,43],31231,3)
def state318 : FeFast.State := (33695411840905123316367360,17750967334383156690431615,[8191,751,607,127,103,61,43],8191,3)
def state319 : FeFast.State := (3039590173574058894584386904375489986560,1601112000033952025567673145547324892695,[131071,52201,13183,8191,751,127,61],131071,3)
def state320 : FeFast.State := (551998236777707730168730091520,290778595904530489745960285315,[16381,751,607,127,103,61,43],16381,3)
def state321 : FeFast.State := (992403930612996865501784195737043792969072640,522748118142822801627131727768910958677409555,[524287,131071,26161,16381,751,607,61,43],524287,3)
def state322 : FeFast.State := (25607957923134560070741905007157444688786289935798092431360,13488969595294203695308295744849326937828390317943726506355,[6152191,4194271,524287,26161,16381,607,61,43],6152191,3)
def state323 : FeFast.State := (2742451845815010930821106998483173281214006100979514972949123883167907840,1444583839414952317152745998728926484310933880130954939279953403550595955,[13394431,7995391,6152191,4194271,524287,16381,607,43],13394431,3)
def state324 : FeFast.State := (3274043245127934661385970156212578077825014670829894869611890754810019840,1724599112289553070901787826171977128085252713060700507165555040477807705,[15990781,6152191,4194271,524287,26161,16381,607,43],15990781,3)
def state325 : FeFast.State := (230455846806130389747673568050932593213148317067582380257302282240,121392403663407536734094656485169370405734872744667367277940578965,[8999383,6152191,4194271,524287,16381,607,61],8999383,3)
def state326 : FeFast.State := (342217374592888398032094444847010029476869608250504197402074808320,180262691359298698159232120236696143741653575804198075293967883405,[13363711,6152191,4194271,524287,26161,16381,61],13363711,3)
def state327 : FeFast.State := (343004051060287091717467636168829906177709123077331914801566187520,180677072505266136096751991081977915065183663954765306572243109005,[13394431,6152191,4194271,524287,16381,607,61,43],13394431,3)
def state328 : FeFast.State := (429629421940686371065889956815601766513590322930232783569934090240,226306911381686794235463519129458465462776526959570083299068497965,[16777183,6152191,4194271,26161,16381,607,61,43],16777183,3)
def state329 : FeFast.State := (17240008931041367828629778218352640,9081306328694391725256085670672765,[31231,16381,751,607,127,103,43],31231,3)
def state330 : FeFast.State := (17123020617636103058403242991943680,9019712105133076934790703486331345,[26161,19423,8191,751,61,43],26161,3)
def state331 : FeFast.State := (20441333993196650512959639367188480,10767731690509197880449847505126495,[31231,19423,8191,751,127,103,43],31231,3)
def state332 : FeFast.State := (707064522069553107670652682240,372468547577361776835326577545,[20983,8191,751,607,127,103],20983,3)
def state333 : FeFast.State := (881539364581759836202802872320,464383056434797762178381480015,[26161,8191,751,607,61,43],26161,3)
def state334 : FeFast.State := (203216311888842609250302689280,107048709424013250030768816185,[8191,5503,823,607,127,61,47],8191,3)
def state335 : FeFast.State := (1663586032870557262717304651799613931520,876299519378682117385366429787426954585,[262111,31231,5503,823,607,127,47],262111,3)
def state336 : FeFast.State := (6765147127032053760,3570231749594404895,[751,127,103,61,43,19],751,3)
def state337 : FeFast.State := (86501983518720,46155052158215,[127,61,47,43,19,13],127,3)

theorem group0 :
    (scan [] state335 ≠ 0) ∧
    (scan [state335] state334 ≠ 0) ∧
    (scan [] state330 ≠ 0) ∧
    (scan [] state331 ≠ 0) ∧
    (scan [] state323 ≠ 0) ∧
    (scan [] state324 ≠ 0) ∧
    (scan [] state325 ≠ 0) ∧
    (scan [] state326 ≠ 0) ∧
    (scan [] state327 ≠ 0) ∧
    (scan [] state328 ≠ 0) ∧
    (scan [state323, state324, state325, state326, state327, state328] state322 ≠ 0) ∧
    (scan [state322] state321 ≠ 0) ∧
    (scan [] state329 ≠ 0) ∧
    (scan [] state319 ≠ 0) ∧
    (scan [state321, state329] state320 ≠ 0) ∧
    (scan [] state332 ≠ 0) := by decide +kernel

theorem group1 :
    (scan [] state333 ≠ 0) ∧
    (scan [] state315 ≠ 0) ∧
    (scan [] state316 ≠ 0) ∧
    (scan [] state317 ≠ 0) ∧
    (scan [state315, state316, state317] state314 ≠ 0) ∧
    (scan [state319, state320, state330, state331, state332, state333] state318 ≠ 0) ∧
    (scan [] state336 ≠ 0) ∧
    (scan [] state337 ≠ 0) ∧
    (scan [state314, state318, state334, state336, state337] state313 ≠ 0) ∧
    (scan [] state302 ≠ 0) ∧
    (scan [] state303 ≠ 0) ∧
    (scan [] state304 ≠ 0) ∧
    (scan [] state305 ≠ 0) ∧
    (scan [] state306 ≠ 0) ∧
    (scan [] state307 ≠ 0) ∧
    (scan [] state308 ≠ 0) := by decide +kernel

theorem group2 :
    (scan [] state309 ≠ 0) ∧
    (scan [] state310 ≠ 0) ∧
    (scan [] state311 ≠ 0) ∧
    (scan [state302, state303, state304, state305, state306, state307, state308, state309, state310, state311] state301 ≠ 0) ∧
    (scan [] state298 ≠ 0) ∧
    (scan [] state299 ≠ 0) ∧
    (scan [state298, state299] state297 ≠ 0) ∧
    (scan [] state296 ≠ 0) ∧
    (scan [state296] state295 ≠ 0) ∧
    (scan [] state293 ≠ 0) ∧
    (scan [state295, state297] state294 ≠ 0) ∧
    (scan [] state280 ≠ 0) ∧
    (scan [] state281 ≠ 0) ∧
    (scan [] state282 ≠ 0) ∧
    (scan [] state283 ≠ 0) ∧
    (scan [] state284 ≠ 0) := by decide +kernel

theorem group3 :
    (scan [] state258 ≠ 0) ∧
    (scan [state258] state257 ≠ 0) ∧
    (scan [] state254 ≠ 0) ∧
    (scan [] state255 ≠ 0) ∧
    (scan [state257] state256 ≠ 0) ∧
    (scan [] state259 ≠ 0) ∧
    (scan [] state260 ≠ 0) ∧
    (scan [state254, state255, state256, state259, state260] state253 ≠ 0) ∧
    (scan [] state261 ≠ 0) ∧
    (scan [] state262 ≠ 0) ∧
    (scan [] state263 ≠ 0) ∧
    (scan [] state251 ≠ 0) ∧
    (scan [state251] state250 ≠ 0) ∧
    (scan [] state238 ≠ 0) ∧
    (scan [] state239 ≠ 0) ∧
    (scan [] state240 ≠ 0) := by decide +kernel

theorem group4 :
    (scan [] state241 ≠ 0) ∧
    (scan [] state242 ≠ 0) ∧
    (scan [] state243 ≠ 0) ∧
    (scan [] state244 ≠ 0) ∧
    (scan [] state245 ≠ 0) ∧
    (scan [] state236 ≠ 0) ∧
    (scan [state238, state239, state240, state241, state242, state243, state244, state245] state237 ≠ 0) ∧
    (scan [] state246 ≠ 0) ∧
    (scan [] state247 ≠ 0) ∧
    (scan [] state248 ≠ 0) ∧
    (scan [] state249 ≠ 0) ∧
    (scan [state236, state237, state246, state247, state248, state249] state235 ≠ 0) ∧
    (scan [state253, state261, state262, state263] state252 ≠ 0) ∧
    (scan [] state264 ≠ 0) ∧
    (scan [] state265 ≠ 0) ∧
    (scan [] state266 ≠ 0) := by decide +kernel

theorem group5 :
    (scan [] state267 ≠ 0) ∧
    (scan [] state268 ≠ 0) ∧
    (scan [] state269 ≠ 0) ∧
    (scan [] state270 ≠ 0) ∧
    (scan [] state271 ≠ 0) ∧
    (scan [] state272 ≠ 0) ∧
    (scan [] state273 ≠ 0) ∧
    (scan [] state274 ≠ 0) ∧
    (scan [] state275 ≠ 0) ∧
    (scan [] state276 ≠ 0) ∧
    (scan [] state228 ≠ 0) ∧
    (scan [] state229 ≠ 0) ∧
    (scan [state228, state229] state227 ≠ 0) ∧
    (scan [state227] state226 ≠ 0) ∧
    (scan [state226] state225 ≠ 0) ∧
    (scan [] state219 ≠ 0) := by decide +kernel

theorem group6 :
    (scan [] state220 ≠ 0) ∧
    (scan [] state221 ≠ 0) ∧
    (scan [state219, state220, state221] state218 ≠ 0) ∧
    (scan [] state222 ≠ 0) ∧
    (scan [] state223 ≠ 0) ∧
    (scan [] state210 ≠ 0) ∧
    (scan [] state211 ≠ 0) ∧
    (scan [] state212 ≠ 0) ∧
    (scan [] state213 ≠ 0) ∧
    (scan [] state214 ≠ 0) ∧
    (scan [] state215 ≠ 0) ∧
    (scan [state210, state211, state212, state213, state214, state215] state209 ≠ 0) ∧
    (scan [] state216 ≠ 0) ∧
    (scan [state218, state222, state223] state217 ≠ 0) ∧
    (scan [state225] state224 ≠ 0) ∧
    (scan [] state230 ≠ 0) := by decide +kernel

theorem group7 :
    (scan [] state231 ≠ 0) ∧
    (scan [] state232 ≠ 0) ∧
    (scan [] state205 ≠ 0) ∧
    (scan [] state206 ≠ 0) ∧
    (scan [state205, state206] state204 ≠ 0) ∧
    (scan [] state202 ≠ 0) ∧
    (scan [] state200 ≠ 0) ∧
    (scan [state202] state201 ≠ 0) ∧
    (scan [state204] state203 ≠ 0) ∧
    (scan [] state197 ≠ 0) ∧
    (scan [] state198 ≠ 0) ∧
    (scan [] state193 ≠ 0) ∧
    (scan [] state194 ≠ 0) ∧
    (scan [] state187 ≠ 0) ∧
    (scan [state187] state186 ≠ 0) ∧
    (scan [] state188 ≠ 0) := by decide +kernel

theorem group8 :
    (scan [] state175 ≠ 0) ∧
    (scan [] state174 ≠ 0) ∧
    (scan [] state176 ≠ 0) ∧
    (scan [] state177 ≠ 0) ∧
    (scan [] state178 ≠ 0) ∧
    (scan [] state179 ≠ 0) ∧
    (scan [] state180 ≠ 0) ∧
    (scan [] state181 ≠ 0) ∧
    (scan [] state182 ≠ 0) ∧
    (scan [] state183 ≠ 0) ∧
    (scan [] state168 ≠ 0) ∧
    (scan [state168] state167 ≠ 0) ∧
    (scan [] state169 ≠ 0) ∧
    (scan [] state170 ≠ 0) ∧
    (scan [] state171 ≠ 0) ∧
    (scan [] state172 ≠ 0) := by decide +kernel

theorem group9 :
    (scan [] state158 ≠ 0) ∧
    (scan [] state159 ≠ 0) ∧
    (scan [] state160 ≠ 0) ∧
    (scan [] state161 ≠ 0) ∧
    (scan [] state162 ≠ 0) ∧
    (scan [] state163 ≠ 0) ∧
    (scan [] state164 ≠ 0) ∧
    (scan [] state165 ≠ 0) ∧
    (scan [] state139 ≠ 0) ∧
    (scan [] state140 ≠ 0) ∧
    (scan [] state141 ≠ 0) ∧
    (scan [] state142 ≠ 0) ∧
    (scan [] state143 ≠ 0) ∧
    (scan [] state144 ≠ 0) ∧
    (scan [] state145 ≠ 0) ∧
    (scan [] state146 ≠ 0) := by decide +kernel

theorem group10 :
    (scan [] state147 ≠ 0) ∧
    (scan [] state148 ≠ 0) ∧
    (scan [] state136 ≠ 0) ∧
    (scan [] state137 ≠ 0) ∧
    (scan [state139, state140, state141, state142, state143, state144, state145, state146, state147, state148] state138 ≠ 0) ∧
    (scan [] state149 ≠ 0) ∧
    (scan [] state150 ≠ 0) ∧
    (scan [] state151 ≠ 0) ∧
    (scan [] state152 ≠ 0) ∧
    (scan [] state153 ≠ 0) ∧
    (scan [] state134 ≠ 0) ∧
    (scan [state136, state137, state138, state149, state150, state151, state152, state153] state135 ≠ 0) ∧
    (scan [] state154 ≠ 0) ∧
    (scan [] state155 ≠ 0) ∧
    (scan [] state156 ≠ 0) ∧
    (scan [state134, state135, state154, state155, state156] state133 ≠ 0) := by decide +kernel

theorem group11 :
    (scan [state158, state159, state160, state161, state162, state163, state164, state165] state157 ≠ 0) ∧
    (scan [state167, state169, state170, state171, state172] state166 ≠ 0) ∧
    (scan [state174, state175, state176, state177, state178, state179, state180, state181, state182, state183] state173 ≠ 0) ∧
    (scan [] state184 ≠ 0) ∧
    (scan [] state123 ≠ 0) ∧
    (scan [] state124 ≠ 0) ∧
    (scan [] state125 ≠ 0) ∧
    (scan [] state115 ≠ 0) ∧
    (scan [] state116 ≠ 0) ∧
    (scan [] state112 ≠ 0) ∧
    (scan [] state113 ≠ 0) ∧
    (scan [state112, state113] state111 ≠ 0) ∧
    (scan [state115, state116] state114 ≠ 0) ∧
    (scan [state111, state114] state110 ≠ 0) ∧
    (scan [] state117 ≠ 0) ∧
    (scan [] state118 ≠ 0) := by decide +kernel

theorem group12 :
    (scan [] state119 ≠ 0) ∧
    (scan [] state120 ≠ 0) ∧
    (scan [] state121 ≠ 0) ∧
    (scan [state123, state124, state125] state122 ≠ 0) ∧
    (scan [] state126 ≠ 0) ∧
    (scan [] state127 ≠ 0) ∧
    (scan [] state128 ≠ 0) ∧
    (scan [] state129 ≠ 0) ∧
    (scan [] state130 ≠ 0) ∧
    (scan [] state131 ≠ 0) ∧
    (scan [] state107 ≠ 0) ∧
    (scan [] state108 ≠ 0) ∧
    (scan [state107, state108] state106 ≠ 0) ∧
    (scan [] state103 ≠ 0) ∧
    (scan [] state104 ≠ 0) ∧
    (scan [] state105 ≠ 0) := by decide +kernel

theorem group13 :
    (scan [state103, state104, state105] state102 ≠ 0) ∧
    (scan [state110, state117, state118, state119, state120, state121, state122, state126, state127, state128, state129, state130, state131] state109 ≠ 0) ∧
    (scan [state133, state157, state166, state173, state184] state132 ≠ 0) ∧
    (scan [state186, state188] state185 ≠ 0) ∧
    (scan [] state96 ≠ 0) ∧
    (scan [] state97 ≠ 0) ∧
    (scan [] state98 ≠ 0) ∧
    (scan [] state99 ≠ 0) ∧
    (scan [] state100 ≠ 0) ∧
    (scan [state102, state106, state109, state132, state185] state101 ≠ 0) ∧
    (scan [] state189 ≠ 0) ∧
    (scan [] state190 ≠ 0) ∧
    (scan [] state191 ≠ 0) ∧
    (scan [state193, state194] state192 ≠ 0) ∧
    (scan [] state195 ≠ 0) ∧
    (scan [] state196 ≠ 0) := by decide +kernel

theorem group14 :
    (scan [state96, state97, state98, state99, state100, state101, state189, state190, state191, state192, state195, state196] state95 ≠ 0) ∧
    (scan [state200, state201, state203] state199 ≠ 0) ∧
    (scan [] state207 ≠ 0) ∧
    (scan [state209, state216, state217, state224, state230, state231, state232] state208 ≠ 0) ∧
    (scan [] state233 ≠ 0) ∧
    (scan [state235, state250, state252, state264, state265, state266, state267, state268, state269, state270, state271, state272, state273, state274, state275, state276] state234 ≠ 0) ∧
    (scan [] state277 ≠ 0) ∧
    (scan [] state278 ≠ 0) ∧
    (scan [state280, state281, state282, state283, state284] state279 ≠ 0) ∧
    (scan [] state285 ≠ 0) ∧
    (scan [] state286 ≠ 0) ∧
    (scan [] state287 ≠ 0) ∧
    (scan [] state92 ≠ 0) ∧
    (scan [] state93 ≠ 0) ∧
    (scan [] state89 ≠ 0) ∧
    (scan [] state90 ≠ 0) := by decide +kernel

theorem group15 :
    (scan [] state81 ≠ 0) ∧
    (scan [] state82 ≠ 0) ∧
    (scan [] state83 ≠ 0) ∧
    (scan [] state84 ≠ 0) ∧
    (scan [] state85 ≠ 0) ∧
    (scan [] state86 ≠ 0) ∧
    (scan [] state87 ≠ 0) ∧
    (scan [] state74 ≠ 0) ∧
    (scan [] state75 ≠ 0) ∧
    (scan [] state76 ≠ 0) ∧
    (scan [] state77 ≠ 0) ∧
    (scan [] state78 ≠ 0) ∧
    (scan [] state79 ≠ 0) ∧
    (scan [state74, state75, state76, state77, state78, state79] state73 ≠ 0) ∧
    (scan [state81, state82, state83, state84, state85, state86, state87] state80 ≠ 0) ∧
    (scan [state89, state90] state88 ≠ 0) := by decide +kernel

theorem group16 :
    (scan [state92, state93] state91 ≠ 0) ∧
    (scan [state95, state197, state198, state199, state207, state208, state233, state234, state277, state278, state279, state285, state286, state287] state94 ≠ 0) ∧
    (scan [] state288 ≠ 0) ∧
    (scan [] state289 ≠ 0) ∧
    (scan [] state290 ≠ 0) ∧
    (scan [] state291 ≠ 0) ∧
    (scan [state73, state80, state88, state91, state94, state288, state289, state290, state291] state72 ≠ 0) ∧
    (scan [] state70 ≠ 0) ∧
    (scan [] state71 ≠ 0) ∧
    (scan [] state69 ≠ 0) ∧
    (scan [] state67 ≠ 0) ∧
    (scan [state69] state68 ≠ 0) ∧
    (scan [] state65 ≠ 0) ∧
    (scan [state67, state68] state66 ≠ 0) ∧
    (scan [] state63 ≠ 0) ∧
    (scan [state65, state66] state64 ≠ 0) := by decide +kernel

theorem group17 :
    (scan [] state57 ≠ 0) ∧
    (scan [] state53 ≠ 0) ∧
    (scan [] state54 ≠ 0) ∧
    (scan [state53, state54] state52 ≠ 0) ∧
    (scan [] state45 ≠ 0) ∧
    (scan [] state46 ≠ 0) ∧
    (scan [state45, state46] state44 ≠ 0) ∧
    (scan [] state47 ≠ 0) ∧
    (scan [] state48 ≠ 0) ∧
    (scan [] state49 ≠ 0) ∧
    (scan [] state50 ≠ 0) ∧
    (scan [state52] state51 ≠ 0) ∧
    (scan [state44, state47, state48, state49, state50, state51] state43 ≠ 0) ∧
    (scan [] state40 ≠ 0) ∧
    (scan [] state41 ≠ 0) ∧
    (scan [state43] state42 ≠ 0) := by decide +kernel

theorem group18 :
    (scan [] state55 ≠ 0) ∧
    (scan [state57] state56 ≠ 0) ∧
    (scan [] state58 ≠ 0) ∧
    (scan [] state59 ≠ 0) ∧
    (scan [] state60 ≠ 0) ∧
    (scan [] state61 ≠ 0) ∧
    (scan [state40, state41, state42, state55, state56, state58, state59, state60, state61] state39 ≠ 0) ∧
    (scan [state63, state64] state62 ≠ 0) ∧
    (scan [] state32 ≠ 0) ∧
    (scan [] state33 ≠ 0) ∧
    (scan [] state34 ≠ 0) ∧
    (scan [] state28 ≠ 0) ∧
    (scan [] state29 ≠ 0) ∧
    (scan [state28, state29] state27 ≠ 0) ∧
    (scan [state27] state26 ≠ 0) ∧
    (scan [] state23 ≠ 0) := by decide +kernel

theorem group19 :
    (scan [] state24 ≠ 0) ∧
    (scan [] state20 ≠ 0) ∧
    (scan [] state21 ≠ 0) ∧
    (scan [state20, state21] state19 ≠ 0) ∧
    (scan [state19] state18 ≠ 0) ∧
    (scan [state18] state17 ≠ 0) ∧
    (scan [state23, state24] state22 ≠ 0) ∧
    (scan [state26] state25 ≠ 0) ∧
    (scan [] state14 ≠ 0) ∧
    (scan [] state15 ≠ 0) ∧
    (scan [state14, state15] state13 ≠ 0) ∧
    (scan [state13] state12 ≠ 0) ∧
    (scan [state12] state11 ≠ 0) ∧
    (scan [state17, state22, state25] state16 ≠ 0) ∧
    (scan [] state30 ≠ 0) ∧
    (scan [state32, state33, state34] state31 ≠ 0) := by decide +kernel

theorem group20 :
    (scan [] state35 ≠ 0) ∧
    (scan [] state36 ≠ 0) ∧
    (scan [] state37 ≠ 0) ∧
    (scan [state11, state16, state30, state31, state35, state36, state37] state10 ≠ 0) ∧
    (scan [] state8 ≠ 0) ∧
    (scan [] state9 ≠ 0) ∧
    (scan [state8, state9] state7 ≠ 0) ∧
    (scan [] state5 ≠ 0) ∧
    (scan [] state6 ≠ 0) ∧
    (scan [state5, state6] state4 ≠ 0) ∧
    (scan [] state2 ≠ 0) ∧
    (scan [state4, state7] state3 ≠ 0) ∧
    (scan [state39, state62, state70, state71] state38 ≠ 0) ∧
    (scan [state293, state294] state292 ≠ 0) ∧
    (scan [state301] state300 ≠ 0) ∧
    (scan [state313] state312 ≠ 0) := by decide +kernel

theorem group21 :
    (scan [state2, state3, state10, state38, state72, state292, state300, state312] state1 ≠ 0) ∧
    (scan [state1] state0 ≠ 0) := by decide +kernel

theorem v335 : scan [] state335 ≠ 0 := group0.1

theorem v334 : scan [state335] state334 ≠ 0 := group0.2.1

theorem v330 : scan [] state330 ≠ 0 := group0.2.2.1

theorem v331 : scan [] state331 ≠ 0 := group0.2.2.2.1

theorem v323 : scan [] state323 ≠ 0 := group0.2.2.2.2.1

theorem v324 : scan [] state324 ≠ 0 := group0.2.2.2.2.2.1

theorem v325 : scan [] state325 ≠ 0 := group0.2.2.2.2.2.2.1

theorem v326 : scan [] state326 ≠ 0 := group0.2.2.2.2.2.2.2.1

theorem v327 : scan [] state327 ≠ 0 := group0.2.2.2.2.2.2.2.2.1

theorem v328 : scan [] state328 ≠ 0 := group0.2.2.2.2.2.2.2.2.2.1

theorem v322 : scan [state323, state324, state325, state326, state327, state328] state322 ≠ 0 := group0.2.2.2.2.2.2.2.2.2.2.1

theorem v321 : scan [state322] state321 ≠ 0 := group0.2.2.2.2.2.2.2.2.2.2.2.1

theorem v329 : scan [] state329 ≠ 0 := group0.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v319 : scan [] state319 ≠ 0 := group0.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v320 : scan [state321, state329] state320 ≠ 0 := group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v332 : scan [] state332 ≠ 0 := group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem v333 : scan [] state333 ≠ 0 := group1.1

theorem v315 : scan [] state315 ≠ 0 := group1.2.1

theorem v316 : scan [] state316 ≠ 0 := group1.2.2.1

theorem v317 : scan [] state317 ≠ 0 := group1.2.2.2.1

theorem v314 : scan [state315, state316, state317] state314 ≠ 0 := group1.2.2.2.2.1

theorem v318 : scan [state319, state320, state330, state331, state332, state333] state318 ≠ 0 := group1.2.2.2.2.2.1

theorem v336 : scan [] state336 ≠ 0 := group1.2.2.2.2.2.2.1

theorem v337 : scan [] state337 ≠ 0 := group1.2.2.2.2.2.2.2.1

theorem v313 : scan [state314, state318, state334, state336, state337] state313 ≠ 0 := group1.2.2.2.2.2.2.2.2.1

theorem v302 : scan [] state302 ≠ 0 := group1.2.2.2.2.2.2.2.2.2.1

theorem v303 : scan [] state303 ≠ 0 := group1.2.2.2.2.2.2.2.2.2.2.1

theorem v304 : scan [] state304 ≠ 0 := group1.2.2.2.2.2.2.2.2.2.2.2.1

theorem v305 : scan [] state305 ≠ 0 := group1.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v306 : scan [] state306 ≠ 0 := group1.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v307 : scan [] state307 ≠ 0 := group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v308 : scan [] state308 ≠ 0 := group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem v309 : scan [] state309 ≠ 0 := group2.1

theorem v310 : scan [] state310 ≠ 0 := group2.2.1

theorem v311 : scan [] state311 ≠ 0 := group2.2.2.1

theorem v301 : scan [state302, state303, state304, state305, state306, state307, state308, state309, state310, state311] state301 ≠ 0 := group2.2.2.2.1

theorem v298 : scan [] state298 ≠ 0 := group2.2.2.2.2.1

theorem v299 : scan [] state299 ≠ 0 := group2.2.2.2.2.2.1

theorem v297 : scan [state298, state299] state297 ≠ 0 := group2.2.2.2.2.2.2.1

theorem v296 : scan [] state296 ≠ 0 := group2.2.2.2.2.2.2.2.1

theorem v295 : scan [state296] state295 ≠ 0 := group2.2.2.2.2.2.2.2.2.1

theorem v293 : scan [] state293 ≠ 0 := group2.2.2.2.2.2.2.2.2.2.1

theorem v294 : scan [state295, state297] state294 ≠ 0 := group2.2.2.2.2.2.2.2.2.2.2.1

theorem v280 : scan [] state280 ≠ 0 := group2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v281 : scan [] state281 ≠ 0 := group2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v282 : scan [] state282 ≠ 0 := group2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v283 : scan [] state283 ≠ 0 := group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v284 : scan [] state284 ≠ 0 := group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem v258 : scan [] state258 ≠ 0 := group3.1

theorem v257 : scan [state258] state257 ≠ 0 := group3.2.1

theorem v254 : scan [] state254 ≠ 0 := group3.2.2.1

theorem v255 : scan [] state255 ≠ 0 := group3.2.2.2.1

theorem v256 : scan [state257] state256 ≠ 0 := group3.2.2.2.2.1

theorem v259 : scan [] state259 ≠ 0 := group3.2.2.2.2.2.1

theorem v260 : scan [] state260 ≠ 0 := group3.2.2.2.2.2.2.1

theorem v253 : scan [state254, state255, state256, state259, state260] state253 ≠ 0 := group3.2.2.2.2.2.2.2.1

theorem v261 : scan [] state261 ≠ 0 := group3.2.2.2.2.2.2.2.2.1

theorem v262 : scan [] state262 ≠ 0 := group3.2.2.2.2.2.2.2.2.2.1

theorem v263 : scan [] state263 ≠ 0 := group3.2.2.2.2.2.2.2.2.2.2.1

theorem v251 : scan [] state251 ≠ 0 := group3.2.2.2.2.2.2.2.2.2.2.2.1

theorem v250 : scan [state251] state250 ≠ 0 := group3.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v238 : scan [] state238 ≠ 0 := group3.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v239 : scan [] state239 ≠ 0 := group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v240 : scan [] state240 ≠ 0 := group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem v241 : scan [] state241 ≠ 0 := group4.1

theorem v242 : scan [] state242 ≠ 0 := group4.2.1

theorem v243 : scan [] state243 ≠ 0 := group4.2.2.1

theorem v244 : scan [] state244 ≠ 0 := group4.2.2.2.1

theorem v245 : scan [] state245 ≠ 0 := group4.2.2.2.2.1

theorem v236 : scan [] state236 ≠ 0 := group4.2.2.2.2.2.1

theorem v237 : scan [state238, state239, state240, state241, state242, state243, state244, state245] state237 ≠ 0 := group4.2.2.2.2.2.2.1

theorem v246 : scan [] state246 ≠ 0 := group4.2.2.2.2.2.2.2.1

theorem v247 : scan [] state247 ≠ 0 := group4.2.2.2.2.2.2.2.2.1

theorem v248 : scan [] state248 ≠ 0 := group4.2.2.2.2.2.2.2.2.2.1

theorem v249 : scan [] state249 ≠ 0 := group4.2.2.2.2.2.2.2.2.2.2.1

theorem v235 : scan [state236, state237, state246, state247, state248, state249] state235 ≠ 0 := group4.2.2.2.2.2.2.2.2.2.2.2.1

theorem v252 : scan [state253, state261, state262, state263] state252 ≠ 0 := group4.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v264 : scan [] state264 ≠ 0 := group4.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v265 : scan [] state265 ≠ 0 := group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v266 : scan [] state266 ≠ 0 := group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem v267 : scan [] state267 ≠ 0 := group5.1

theorem v268 : scan [] state268 ≠ 0 := group5.2.1

theorem v269 : scan [] state269 ≠ 0 := group5.2.2.1

theorem v270 : scan [] state270 ≠ 0 := group5.2.2.2.1

theorem v271 : scan [] state271 ≠ 0 := group5.2.2.2.2.1

theorem v272 : scan [] state272 ≠ 0 := group5.2.2.2.2.2.1

theorem v273 : scan [] state273 ≠ 0 := group5.2.2.2.2.2.2.1

theorem v274 : scan [] state274 ≠ 0 := group5.2.2.2.2.2.2.2.1

theorem v275 : scan [] state275 ≠ 0 := group5.2.2.2.2.2.2.2.2.1

theorem v276 : scan [] state276 ≠ 0 := group5.2.2.2.2.2.2.2.2.2.1

theorem v228 : scan [] state228 ≠ 0 := group5.2.2.2.2.2.2.2.2.2.2.1

theorem v229 : scan [] state229 ≠ 0 := group5.2.2.2.2.2.2.2.2.2.2.2.1

theorem v227 : scan [state228, state229] state227 ≠ 0 := group5.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v226 : scan [state227] state226 ≠ 0 := group5.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v225 : scan [state226] state225 ≠ 0 := group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v219 : scan [] state219 ≠ 0 := group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem v220 : scan [] state220 ≠ 0 := group6.1

theorem v221 : scan [] state221 ≠ 0 := group6.2.1

theorem v218 : scan [state219, state220, state221] state218 ≠ 0 := group6.2.2.1

theorem v222 : scan [] state222 ≠ 0 := group6.2.2.2.1

theorem v223 : scan [] state223 ≠ 0 := group6.2.2.2.2.1

theorem v210 : scan [] state210 ≠ 0 := group6.2.2.2.2.2.1

theorem v211 : scan [] state211 ≠ 0 := group6.2.2.2.2.2.2.1

theorem v212 : scan [] state212 ≠ 0 := group6.2.2.2.2.2.2.2.1

theorem v213 : scan [] state213 ≠ 0 := group6.2.2.2.2.2.2.2.2.1

theorem v214 : scan [] state214 ≠ 0 := group6.2.2.2.2.2.2.2.2.2.1

theorem v215 : scan [] state215 ≠ 0 := group6.2.2.2.2.2.2.2.2.2.2.1

theorem v209 : scan [state210, state211, state212, state213, state214, state215] state209 ≠ 0 := group6.2.2.2.2.2.2.2.2.2.2.2.1

theorem v216 : scan [] state216 ≠ 0 := group6.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v217 : scan [state218, state222, state223] state217 ≠ 0 := group6.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v224 : scan [state225] state224 ≠ 0 := group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v230 : scan [] state230 ≠ 0 := group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem v231 : scan [] state231 ≠ 0 := group7.1

theorem v232 : scan [] state232 ≠ 0 := group7.2.1

theorem v205 : scan [] state205 ≠ 0 := group7.2.2.1

theorem v206 : scan [] state206 ≠ 0 := group7.2.2.2.1

theorem v204 : scan [state205, state206] state204 ≠ 0 := group7.2.2.2.2.1

theorem v202 : scan [] state202 ≠ 0 := group7.2.2.2.2.2.1

theorem v200 : scan [] state200 ≠ 0 := group7.2.2.2.2.2.2.1

theorem v201 : scan [state202] state201 ≠ 0 := group7.2.2.2.2.2.2.2.1

theorem v203 : scan [state204] state203 ≠ 0 := group7.2.2.2.2.2.2.2.2.1

theorem v197 : scan [] state197 ≠ 0 := group7.2.2.2.2.2.2.2.2.2.1

theorem v198 : scan [] state198 ≠ 0 := group7.2.2.2.2.2.2.2.2.2.2.1

theorem v193 : scan [] state193 ≠ 0 := group7.2.2.2.2.2.2.2.2.2.2.2.1

theorem v194 : scan [] state194 ≠ 0 := group7.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v187 : scan [] state187 ≠ 0 := group7.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v186 : scan [state187] state186 ≠ 0 := group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v188 : scan [] state188 ≠ 0 := group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem v175 : scan [] state175 ≠ 0 := group8.1

theorem v174 : scan [] state174 ≠ 0 := group8.2.1

theorem v176 : scan [] state176 ≠ 0 := group8.2.2.1

theorem v177 : scan [] state177 ≠ 0 := group8.2.2.2.1

theorem v178 : scan [] state178 ≠ 0 := group8.2.2.2.2.1

theorem v179 : scan [] state179 ≠ 0 := group8.2.2.2.2.2.1

theorem v180 : scan [] state180 ≠ 0 := group8.2.2.2.2.2.2.1

theorem v181 : scan [] state181 ≠ 0 := group8.2.2.2.2.2.2.2.1

theorem v182 : scan [] state182 ≠ 0 := group8.2.2.2.2.2.2.2.2.1

theorem v183 : scan [] state183 ≠ 0 := group8.2.2.2.2.2.2.2.2.2.1

theorem v168 : scan [] state168 ≠ 0 := group8.2.2.2.2.2.2.2.2.2.2.1

theorem v167 : scan [state168] state167 ≠ 0 := group8.2.2.2.2.2.2.2.2.2.2.2.1

theorem v169 : scan [] state169 ≠ 0 := group8.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v170 : scan [] state170 ≠ 0 := group8.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v171 : scan [] state171 ≠ 0 := group8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v172 : scan [] state172 ≠ 0 := group8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem v158 : scan [] state158 ≠ 0 := group9.1

theorem v159 : scan [] state159 ≠ 0 := group9.2.1

theorem v160 : scan [] state160 ≠ 0 := group9.2.2.1

theorem v161 : scan [] state161 ≠ 0 := group9.2.2.2.1

theorem v162 : scan [] state162 ≠ 0 := group9.2.2.2.2.1

theorem v163 : scan [] state163 ≠ 0 := group9.2.2.2.2.2.1

theorem v164 : scan [] state164 ≠ 0 := group9.2.2.2.2.2.2.1

theorem v165 : scan [] state165 ≠ 0 := group9.2.2.2.2.2.2.2.1

theorem v139 : scan [] state139 ≠ 0 := group9.2.2.2.2.2.2.2.2.1

theorem v140 : scan [] state140 ≠ 0 := group9.2.2.2.2.2.2.2.2.2.1

theorem v141 : scan [] state141 ≠ 0 := group9.2.2.2.2.2.2.2.2.2.2.1

theorem v142 : scan [] state142 ≠ 0 := group9.2.2.2.2.2.2.2.2.2.2.2.1

theorem v143 : scan [] state143 ≠ 0 := group9.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v144 : scan [] state144 ≠ 0 := group9.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v145 : scan [] state145 ≠ 0 := group9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v146 : scan [] state146 ≠ 0 := group9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem v147 : scan [] state147 ≠ 0 := group10.1

theorem v148 : scan [] state148 ≠ 0 := group10.2.1

theorem v136 : scan [] state136 ≠ 0 := group10.2.2.1

theorem v137 : scan [] state137 ≠ 0 := group10.2.2.2.1

theorem v138 : scan [state139, state140, state141, state142, state143, state144, state145, state146, state147, state148] state138 ≠ 0 := group10.2.2.2.2.1

theorem v149 : scan [] state149 ≠ 0 := group10.2.2.2.2.2.1

theorem v150 : scan [] state150 ≠ 0 := group10.2.2.2.2.2.2.1

theorem v151 : scan [] state151 ≠ 0 := group10.2.2.2.2.2.2.2.1

theorem v152 : scan [] state152 ≠ 0 := group10.2.2.2.2.2.2.2.2.1

theorem v153 : scan [] state153 ≠ 0 := group10.2.2.2.2.2.2.2.2.2.1

theorem v134 : scan [] state134 ≠ 0 := group10.2.2.2.2.2.2.2.2.2.2.1

theorem v135 : scan [state136, state137, state138, state149, state150, state151, state152, state153] state135 ≠ 0 := group10.2.2.2.2.2.2.2.2.2.2.2.1

theorem v154 : scan [] state154 ≠ 0 := group10.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v155 : scan [] state155 ≠ 0 := group10.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v156 : scan [] state156 ≠ 0 := group10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v133 : scan [state134, state135, state154, state155, state156] state133 ≠ 0 := group10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem v157 : scan [state158, state159, state160, state161, state162, state163, state164, state165] state157 ≠ 0 := group11.1

theorem v166 : scan [state167, state169, state170, state171, state172] state166 ≠ 0 := group11.2.1

theorem v173 : scan [state174, state175, state176, state177, state178, state179, state180, state181, state182, state183] state173 ≠ 0 := group11.2.2.1

theorem v184 : scan [] state184 ≠ 0 := group11.2.2.2.1

theorem v123 : scan [] state123 ≠ 0 := group11.2.2.2.2.1

theorem v124 : scan [] state124 ≠ 0 := group11.2.2.2.2.2.1

theorem v125 : scan [] state125 ≠ 0 := group11.2.2.2.2.2.2.1

theorem v115 : scan [] state115 ≠ 0 := group11.2.2.2.2.2.2.2.1

theorem v116 : scan [] state116 ≠ 0 := group11.2.2.2.2.2.2.2.2.1

theorem v112 : scan [] state112 ≠ 0 := group11.2.2.2.2.2.2.2.2.2.1

theorem v113 : scan [] state113 ≠ 0 := group11.2.2.2.2.2.2.2.2.2.2.1

theorem v111 : scan [state112, state113] state111 ≠ 0 := group11.2.2.2.2.2.2.2.2.2.2.2.1

theorem v114 : scan [state115, state116] state114 ≠ 0 := group11.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v110 : scan [state111, state114] state110 ≠ 0 := group11.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v117 : scan [] state117 ≠ 0 := group11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v118 : scan [] state118 ≠ 0 := group11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem v119 : scan [] state119 ≠ 0 := group12.1

theorem v120 : scan [] state120 ≠ 0 := group12.2.1

theorem v121 : scan [] state121 ≠ 0 := group12.2.2.1

theorem v122 : scan [state123, state124, state125] state122 ≠ 0 := group12.2.2.2.1

theorem v126 : scan [] state126 ≠ 0 := group12.2.2.2.2.1

theorem v127 : scan [] state127 ≠ 0 := group12.2.2.2.2.2.1

theorem v128 : scan [] state128 ≠ 0 := group12.2.2.2.2.2.2.1

theorem v129 : scan [] state129 ≠ 0 := group12.2.2.2.2.2.2.2.1

theorem v130 : scan [] state130 ≠ 0 := group12.2.2.2.2.2.2.2.2.1

theorem v131 : scan [] state131 ≠ 0 := group12.2.2.2.2.2.2.2.2.2.1

theorem v107 : scan [] state107 ≠ 0 := group12.2.2.2.2.2.2.2.2.2.2.1

theorem v108 : scan [] state108 ≠ 0 := group12.2.2.2.2.2.2.2.2.2.2.2.1

theorem v106 : scan [state107, state108] state106 ≠ 0 := group12.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v103 : scan [] state103 ≠ 0 := group12.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v104 : scan [] state104 ≠ 0 := group12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v105 : scan [] state105 ≠ 0 := group12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem v102 : scan [state103, state104, state105] state102 ≠ 0 := group13.1

theorem v109 : scan [state110, state117, state118, state119, state120, state121, state122, state126, state127, state128, state129, state130, state131] state109 ≠ 0 := group13.2.1

theorem v132 : scan [state133, state157, state166, state173, state184] state132 ≠ 0 := group13.2.2.1

theorem v185 : scan [state186, state188] state185 ≠ 0 := group13.2.2.2.1

theorem v96 : scan [] state96 ≠ 0 := group13.2.2.2.2.1

theorem v97 : scan [] state97 ≠ 0 := group13.2.2.2.2.2.1

theorem v98 : scan [] state98 ≠ 0 := group13.2.2.2.2.2.2.1

theorem v99 : scan [] state99 ≠ 0 := group13.2.2.2.2.2.2.2.1

theorem v100 : scan [] state100 ≠ 0 := group13.2.2.2.2.2.2.2.2.1

theorem v101 : scan [state102, state106, state109, state132, state185] state101 ≠ 0 := group13.2.2.2.2.2.2.2.2.2.1

theorem v189 : scan [] state189 ≠ 0 := group13.2.2.2.2.2.2.2.2.2.2.1

theorem v190 : scan [] state190 ≠ 0 := group13.2.2.2.2.2.2.2.2.2.2.2.1

theorem v191 : scan [] state191 ≠ 0 := group13.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v192 : scan [state193, state194] state192 ≠ 0 := group13.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v195 : scan [] state195 ≠ 0 := group13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v196 : scan [] state196 ≠ 0 := group13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem v95 : scan [state96, state97, state98, state99, state100, state101, state189, state190, state191, state192, state195, state196] state95 ≠ 0 := group14.1

theorem v199 : scan [state200, state201, state203] state199 ≠ 0 := group14.2.1

theorem v207 : scan [] state207 ≠ 0 := group14.2.2.1

theorem v208 : scan [state209, state216, state217, state224, state230, state231, state232] state208 ≠ 0 := group14.2.2.2.1

theorem v233 : scan [] state233 ≠ 0 := group14.2.2.2.2.1

theorem v234 : scan [state235, state250, state252, state264, state265, state266, state267, state268, state269, state270, state271, state272, state273, state274, state275, state276] state234 ≠ 0 := group14.2.2.2.2.2.1

theorem v277 : scan [] state277 ≠ 0 := group14.2.2.2.2.2.2.1

theorem v278 : scan [] state278 ≠ 0 := group14.2.2.2.2.2.2.2.1

theorem v279 : scan [state280, state281, state282, state283, state284] state279 ≠ 0 := group14.2.2.2.2.2.2.2.2.1

theorem v285 : scan [] state285 ≠ 0 := group14.2.2.2.2.2.2.2.2.2.1

theorem v286 : scan [] state286 ≠ 0 := group14.2.2.2.2.2.2.2.2.2.2.1

theorem v287 : scan [] state287 ≠ 0 := group14.2.2.2.2.2.2.2.2.2.2.2.1

theorem v92 : scan [] state92 ≠ 0 := group14.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v93 : scan [] state93 ≠ 0 := group14.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v89 : scan [] state89 ≠ 0 := group14.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v90 : scan [] state90 ≠ 0 := group14.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem v81 : scan [] state81 ≠ 0 := group15.1

theorem v82 : scan [] state82 ≠ 0 := group15.2.1

theorem v83 : scan [] state83 ≠ 0 := group15.2.2.1

theorem v84 : scan [] state84 ≠ 0 := group15.2.2.2.1

theorem v85 : scan [] state85 ≠ 0 := group15.2.2.2.2.1

theorem v86 : scan [] state86 ≠ 0 := group15.2.2.2.2.2.1

theorem v87 : scan [] state87 ≠ 0 := group15.2.2.2.2.2.2.1

theorem v74 : scan [] state74 ≠ 0 := group15.2.2.2.2.2.2.2.1

theorem v75 : scan [] state75 ≠ 0 := group15.2.2.2.2.2.2.2.2.1

theorem v76 : scan [] state76 ≠ 0 := group15.2.2.2.2.2.2.2.2.2.1

theorem v77 : scan [] state77 ≠ 0 := group15.2.2.2.2.2.2.2.2.2.2.1

theorem v78 : scan [] state78 ≠ 0 := group15.2.2.2.2.2.2.2.2.2.2.2.1

theorem v79 : scan [] state79 ≠ 0 := group15.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v73 : scan [state74, state75, state76, state77, state78, state79] state73 ≠ 0 := group15.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v80 : scan [state81, state82, state83, state84, state85, state86, state87] state80 ≠ 0 := group15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v88 : scan [state89, state90] state88 ≠ 0 := group15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem v91 : scan [state92, state93] state91 ≠ 0 := group16.1

theorem v94 : scan [state95, state197, state198, state199, state207, state208, state233, state234, state277, state278, state279, state285, state286, state287] state94 ≠ 0 := group16.2.1

theorem v288 : scan [] state288 ≠ 0 := group16.2.2.1

theorem v289 : scan [] state289 ≠ 0 := group16.2.2.2.1

theorem v290 : scan [] state290 ≠ 0 := group16.2.2.2.2.1

theorem v291 : scan [] state291 ≠ 0 := group16.2.2.2.2.2.1

theorem v72 : scan [state73, state80, state88, state91, state94, state288, state289, state290, state291] state72 ≠ 0 := group16.2.2.2.2.2.2.1

theorem v70 : scan [] state70 ≠ 0 := group16.2.2.2.2.2.2.2.1

theorem v71 : scan [] state71 ≠ 0 := group16.2.2.2.2.2.2.2.2.1

theorem v69 : scan [] state69 ≠ 0 := group16.2.2.2.2.2.2.2.2.2.1

theorem v67 : scan [] state67 ≠ 0 := group16.2.2.2.2.2.2.2.2.2.2.1

theorem v68 : scan [state69] state68 ≠ 0 := group16.2.2.2.2.2.2.2.2.2.2.2.1

theorem v65 : scan [] state65 ≠ 0 := group16.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v66 : scan [state67, state68] state66 ≠ 0 := group16.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v63 : scan [] state63 ≠ 0 := group16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v64 : scan [state65, state66] state64 ≠ 0 := group16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem v57 : scan [] state57 ≠ 0 := group17.1

theorem v53 : scan [] state53 ≠ 0 := group17.2.1

theorem v54 : scan [] state54 ≠ 0 := group17.2.2.1

theorem v52 : scan [state53, state54] state52 ≠ 0 := group17.2.2.2.1

theorem v45 : scan [] state45 ≠ 0 := group17.2.2.2.2.1

theorem v46 : scan [] state46 ≠ 0 := group17.2.2.2.2.2.1

theorem v44 : scan [state45, state46] state44 ≠ 0 := group17.2.2.2.2.2.2.1

theorem v47 : scan [] state47 ≠ 0 := group17.2.2.2.2.2.2.2.1

theorem v48 : scan [] state48 ≠ 0 := group17.2.2.2.2.2.2.2.2.1

theorem v49 : scan [] state49 ≠ 0 := group17.2.2.2.2.2.2.2.2.2.1

theorem v50 : scan [] state50 ≠ 0 := group17.2.2.2.2.2.2.2.2.2.2.1

theorem v51 : scan [state52] state51 ≠ 0 := group17.2.2.2.2.2.2.2.2.2.2.2.1

theorem v43 : scan [state44, state47, state48, state49, state50, state51] state43 ≠ 0 := group17.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v40 : scan [] state40 ≠ 0 := group17.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v41 : scan [] state41 ≠ 0 := group17.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v42 : scan [state43] state42 ≠ 0 := group17.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem v55 : scan [] state55 ≠ 0 := group18.1

theorem v56 : scan [state57] state56 ≠ 0 := group18.2.1

theorem v58 : scan [] state58 ≠ 0 := group18.2.2.1

theorem v59 : scan [] state59 ≠ 0 := group18.2.2.2.1

theorem v60 : scan [] state60 ≠ 0 := group18.2.2.2.2.1

theorem v61 : scan [] state61 ≠ 0 := group18.2.2.2.2.2.1

theorem v39 : scan [state40, state41, state42, state55, state56, state58, state59, state60, state61] state39 ≠ 0 := group18.2.2.2.2.2.2.1

theorem v62 : scan [state63, state64] state62 ≠ 0 := group18.2.2.2.2.2.2.2.1

theorem v32 : scan [] state32 ≠ 0 := group18.2.2.2.2.2.2.2.2.1

theorem v33 : scan [] state33 ≠ 0 := group18.2.2.2.2.2.2.2.2.2.1

theorem v34 : scan [] state34 ≠ 0 := group18.2.2.2.2.2.2.2.2.2.2.1

theorem v28 : scan [] state28 ≠ 0 := group18.2.2.2.2.2.2.2.2.2.2.2.1

theorem v29 : scan [] state29 ≠ 0 := group18.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v27 : scan [state28, state29] state27 ≠ 0 := group18.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v26 : scan [state27] state26 ≠ 0 := group18.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v23 : scan [] state23 ≠ 0 := group18.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem v24 : scan [] state24 ≠ 0 := group19.1

theorem v20 : scan [] state20 ≠ 0 := group19.2.1

theorem v21 : scan [] state21 ≠ 0 := group19.2.2.1

theorem v19 : scan [state20, state21] state19 ≠ 0 := group19.2.2.2.1

theorem v18 : scan [state19] state18 ≠ 0 := group19.2.2.2.2.1

theorem v17 : scan [state18] state17 ≠ 0 := group19.2.2.2.2.2.1

theorem v22 : scan [state23, state24] state22 ≠ 0 := group19.2.2.2.2.2.2.1

theorem v25 : scan [state26] state25 ≠ 0 := group19.2.2.2.2.2.2.2.1

theorem v14 : scan [] state14 ≠ 0 := group19.2.2.2.2.2.2.2.2.1

theorem v15 : scan [] state15 ≠ 0 := group19.2.2.2.2.2.2.2.2.2.1

theorem v13 : scan [state14, state15] state13 ≠ 0 := group19.2.2.2.2.2.2.2.2.2.2.1

theorem v12 : scan [state13] state12 ≠ 0 := group19.2.2.2.2.2.2.2.2.2.2.2.1

theorem v11 : scan [state12] state11 ≠ 0 := group19.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v16 : scan [state17, state22, state25] state16 ≠ 0 := group19.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v30 : scan [] state30 ≠ 0 := group19.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v31 : scan [state32, state33, state34] state31 ≠ 0 := group19.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem v35 : scan [] state35 ≠ 0 := group20.1

theorem v36 : scan [] state36 ≠ 0 := group20.2.1

theorem v37 : scan [] state37 ≠ 0 := group20.2.2.1

theorem v10 : scan [state11, state16, state30, state31, state35, state36, state37] state10 ≠ 0 := group20.2.2.2.1

theorem v8 : scan [] state8 ≠ 0 := group20.2.2.2.2.1

theorem v9 : scan [] state9 ≠ 0 := group20.2.2.2.2.2.1

theorem v7 : scan [state8, state9] state7 ≠ 0 := group20.2.2.2.2.2.2.1

theorem v5 : scan [] state5 ≠ 0 := group20.2.2.2.2.2.2.2.1

theorem v6 : scan [] state6 ≠ 0 := group20.2.2.2.2.2.2.2.2.1

theorem v4 : scan [state5, state6] state4 ≠ 0 := group20.2.2.2.2.2.2.2.2.2.1

theorem v2 : scan [] state2 ≠ 0 := group20.2.2.2.2.2.2.2.2.2.2.1

theorem v3 : scan [state4, state7] state3 ≠ 0 := group20.2.2.2.2.2.2.2.2.2.2.2.1

theorem v38 : scan [state39, state62, state70, state71] state38 ≠ 0 := group20.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v292 : scan [state293, state294] state292 ≠ 0 := group20.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v300 : scan [state301] state300 ≠ 0 := group20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem v312 : scan [state313] state312 ≠ 0 := group20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem v1 : scan [state2, state3, state10, state38, state72, state292, state300, state312] state1 ≠ 0 := group21.1

theorem v0 : scan [state1] state0 ≠ 0 := group21.2
theorem closed335 : Closed state335 := close (fr := []) v335 trivial
theorem closed334 : Closed state334 := close (fr := [state335]) v334 ⟨closed335, trivial⟩
theorem closed330 : Closed state330 := close (fr := []) v330 trivial
theorem closed331 : Closed state331 := close (fr := []) v331 trivial
theorem closed323 : Closed state323 := close (fr := []) v323 trivial
theorem closed324 : Closed state324 := close (fr := []) v324 trivial
theorem closed325 : Closed state325 := close (fr := []) v325 trivial
theorem closed326 : Closed state326 := close (fr := []) v326 trivial
theorem closed327 : Closed state327 := close (fr := []) v327 trivial
theorem closed328 : Closed state328 := close (fr := []) v328 trivial
theorem closed322 : Closed state322 := close (fr := [state323, state324, state325, state326, state327, state328]) v322 ⟨closed323, closed324, closed325, closed326, closed327, closed328, trivial⟩
theorem closed321 : Closed state321 := close (fr := [state322]) v321 ⟨closed322, trivial⟩
theorem closed329 : Closed state329 := close (fr := []) v329 trivial
theorem closed319 : Closed state319 := close (fr := []) v319 trivial
theorem closed320 : Closed state320 := close (fr := [state321, state329]) v320 ⟨closed321, closed329, trivial⟩
theorem closed332 : Closed state332 := close (fr := []) v332 trivial
theorem closed333 : Closed state333 := close (fr := []) v333 trivial
theorem closed315 : Closed state315 := close (fr := []) v315 trivial
theorem closed316 : Closed state316 := close (fr := []) v316 trivial
theorem closed317 : Closed state317 := close (fr := []) v317 trivial
theorem closed314 : Closed state314 := close (fr := [state315, state316, state317]) v314 ⟨closed315, closed316, closed317, trivial⟩
theorem closed318 : Closed state318 := close (fr := [state319, state320, state330, state331, state332, state333]) v318 ⟨closed319, closed320, closed330, closed331, closed332, closed333, trivial⟩
theorem closed336 : Closed state336 := close (fr := []) v336 trivial
theorem closed337 : Closed state337 := close (fr := []) v337 trivial
theorem closed313 : Closed state313 := close (fr := [state314, state318, state334, state336, state337]) v313 ⟨closed314, closed318, closed334, closed336, closed337, trivial⟩
theorem closed302 : Closed state302 := close (fr := []) v302 trivial
theorem closed303 : Closed state303 := close (fr := []) v303 trivial
theorem closed304 : Closed state304 := close (fr := []) v304 trivial
theorem closed305 : Closed state305 := close (fr := []) v305 trivial
theorem closed306 : Closed state306 := close (fr := []) v306 trivial
theorem closed307 : Closed state307 := close (fr := []) v307 trivial
theorem closed308 : Closed state308 := close (fr := []) v308 trivial
theorem closed309 : Closed state309 := close (fr := []) v309 trivial
theorem closed310 : Closed state310 := close (fr := []) v310 trivial
theorem closed311 : Closed state311 := close (fr := []) v311 trivial
theorem closed301 : Closed state301 := close (fr := [state302, state303, state304, state305, state306, state307, state308, state309, state310, state311]) v301 ⟨closed302, closed303, closed304, closed305, closed306, closed307, closed308, closed309, closed310, closed311, trivial⟩
theorem closed298 : Closed state298 := close (fr := []) v298 trivial
theorem closed299 : Closed state299 := close (fr := []) v299 trivial
theorem closed297 : Closed state297 := close (fr := [state298, state299]) v297 ⟨closed298, closed299, trivial⟩
theorem closed296 : Closed state296 := close (fr := []) v296 trivial
theorem closed295 : Closed state295 := close (fr := [state296]) v295 ⟨closed296, trivial⟩
theorem closed293 : Closed state293 := close (fr := []) v293 trivial
theorem closed294 : Closed state294 := close (fr := [state295, state297]) v294 ⟨closed295, closed297, trivial⟩
theorem closed280 : Closed state280 := close (fr := []) v280 trivial
theorem closed281 : Closed state281 := close (fr := []) v281 trivial
theorem closed282 : Closed state282 := close (fr := []) v282 trivial
theorem closed283 : Closed state283 := close (fr := []) v283 trivial
theorem closed284 : Closed state284 := close (fr := []) v284 trivial
theorem closed258 : Closed state258 := close (fr := []) v258 trivial
theorem closed257 : Closed state257 := close (fr := [state258]) v257 ⟨closed258, trivial⟩
theorem closed254 : Closed state254 := close (fr := []) v254 trivial
theorem closed255 : Closed state255 := close (fr := []) v255 trivial
theorem closed256 : Closed state256 := close (fr := [state257]) v256 ⟨closed257, trivial⟩
theorem closed259 : Closed state259 := close (fr := []) v259 trivial
theorem closed260 : Closed state260 := close (fr := []) v260 trivial
theorem closed253 : Closed state253 := close (fr := [state254, state255, state256, state259, state260]) v253 ⟨closed254, closed255, closed256, closed259, closed260, trivial⟩
theorem closed261 : Closed state261 := close (fr := []) v261 trivial
theorem closed262 : Closed state262 := close (fr := []) v262 trivial
theorem closed263 : Closed state263 := close (fr := []) v263 trivial
theorem closed251 : Closed state251 := close (fr := []) v251 trivial
theorem closed250 : Closed state250 := close (fr := [state251]) v250 ⟨closed251, trivial⟩
theorem closed238 : Closed state238 := close (fr := []) v238 trivial
theorem closed239 : Closed state239 := close (fr := []) v239 trivial
theorem closed240 : Closed state240 := close (fr := []) v240 trivial
theorem closed241 : Closed state241 := close (fr := []) v241 trivial
theorem closed242 : Closed state242 := close (fr := []) v242 trivial
theorem closed243 : Closed state243 := close (fr := []) v243 trivial
theorem closed244 : Closed state244 := close (fr := []) v244 trivial
theorem closed245 : Closed state245 := close (fr := []) v245 trivial
theorem closed236 : Closed state236 := close (fr := []) v236 trivial
theorem closed237 : Closed state237 := close (fr := [state238, state239, state240, state241, state242, state243, state244, state245]) v237 ⟨closed238, closed239, closed240, closed241, closed242, closed243, closed244, closed245, trivial⟩
theorem closed246 : Closed state246 := close (fr := []) v246 trivial
theorem closed247 : Closed state247 := close (fr := []) v247 trivial
theorem closed248 : Closed state248 := close (fr := []) v248 trivial
theorem closed249 : Closed state249 := close (fr := []) v249 trivial
theorem closed235 : Closed state235 := close (fr := [state236, state237, state246, state247, state248, state249]) v235 ⟨closed236, closed237, closed246, closed247, closed248, closed249, trivial⟩
theorem closed252 : Closed state252 := close (fr := [state253, state261, state262, state263]) v252 ⟨closed253, closed261, closed262, closed263, trivial⟩
theorem closed264 : Closed state264 := close (fr := []) v264 trivial
theorem closed265 : Closed state265 := close (fr := []) v265 trivial
theorem closed266 : Closed state266 := close (fr := []) v266 trivial
theorem closed267 : Closed state267 := close (fr := []) v267 trivial
theorem closed268 : Closed state268 := close (fr := []) v268 trivial
theorem closed269 : Closed state269 := close (fr := []) v269 trivial
theorem closed270 : Closed state270 := close (fr := []) v270 trivial
theorem closed271 : Closed state271 := close (fr := []) v271 trivial
theorem closed272 : Closed state272 := close (fr := []) v272 trivial
theorem closed273 : Closed state273 := close (fr := []) v273 trivial
theorem closed274 : Closed state274 := close (fr := []) v274 trivial
theorem closed275 : Closed state275 := close (fr := []) v275 trivial
theorem closed276 : Closed state276 := close (fr := []) v276 trivial
theorem closed228 : Closed state228 := close (fr := []) v228 trivial
theorem closed229 : Closed state229 := close (fr := []) v229 trivial
theorem closed227 : Closed state227 := close (fr := [state228, state229]) v227 ⟨closed228, closed229, trivial⟩
theorem closed226 : Closed state226 := close (fr := [state227]) v226 ⟨closed227, trivial⟩
theorem closed225 : Closed state225 := close (fr := [state226]) v225 ⟨closed226, trivial⟩
theorem closed219 : Closed state219 := close (fr := []) v219 trivial
theorem closed220 : Closed state220 := close (fr := []) v220 trivial
theorem closed221 : Closed state221 := close (fr := []) v221 trivial
theorem closed218 : Closed state218 := close (fr := [state219, state220, state221]) v218 ⟨closed219, closed220, closed221, trivial⟩
theorem closed222 : Closed state222 := close (fr := []) v222 trivial
theorem closed223 : Closed state223 := close (fr := []) v223 trivial
theorem closed210 : Closed state210 := close (fr := []) v210 trivial
theorem closed211 : Closed state211 := close (fr := []) v211 trivial
theorem closed212 : Closed state212 := close (fr := []) v212 trivial
theorem closed213 : Closed state213 := close (fr := []) v213 trivial
theorem closed214 : Closed state214 := close (fr := []) v214 trivial
theorem closed215 : Closed state215 := close (fr := []) v215 trivial
theorem closed209 : Closed state209 := close (fr := [state210, state211, state212, state213, state214, state215]) v209 ⟨closed210, closed211, closed212, closed213, closed214, closed215, trivial⟩
theorem closed216 : Closed state216 := close (fr := []) v216 trivial
theorem closed217 : Closed state217 := close (fr := [state218, state222, state223]) v217 ⟨closed218, closed222, closed223, trivial⟩
theorem closed224 : Closed state224 := close (fr := [state225]) v224 ⟨closed225, trivial⟩
theorem closed230 : Closed state230 := close (fr := []) v230 trivial
theorem closed231 : Closed state231 := close (fr := []) v231 trivial
theorem closed232 : Closed state232 := close (fr := []) v232 trivial
theorem closed205 : Closed state205 := close (fr := []) v205 trivial
theorem closed206 : Closed state206 := close (fr := []) v206 trivial
theorem closed204 : Closed state204 := close (fr := [state205, state206]) v204 ⟨closed205, closed206, trivial⟩
theorem closed202 : Closed state202 := close (fr := []) v202 trivial
theorem closed200 : Closed state200 := close (fr := []) v200 trivial
theorem closed201 : Closed state201 := close (fr := [state202]) v201 ⟨closed202, trivial⟩
theorem closed203 : Closed state203 := close (fr := [state204]) v203 ⟨closed204, trivial⟩
theorem closed197 : Closed state197 := close (fr := []) v197 trivial
theorem closed198 : Closed state198 := close (fr := []) v198 trivial
theorem closed193 : Closed state193 := close (fr := []) v193 trivial
theorem closed194 : Closed state194 := close (fr := []) v194 trivial
theorem closed187 : Closed state187 := close (fr := []) v187 trivial
theorem closed186 : Closed state186 := close (fr := [state187]) v186 ⟨closed187, trivial⟩
theorem closed188 : Closed state188 := close (fr := []) v188 trivial
theorem closed175 : Closed state175 := close (fr := []) v175 trivial
theorem closed174 : Closed state174 := close (fr := []) v174 trivial
theorem closed176 : Closed state176 := close (fr := []) v176 trivial
theorem closed177 : Closed state177 := close (fr := []) v177 trivial
theorem closed178 : Closed state178 := close (fr := []) v178 trivial
theorem closed179 : Closed state179 := close (fr := []) v179 trivial
theorem closed180 : Closed state180 := close (fr := []) v180 trivial
theorem closed181 : Closed state181 := close (fr := []) v181 trivial
theorem closed182 : Closed state182 := close (fr := []) v182 trivial
theorem closed183 : Closed state183 := close (fr := []) v183 trivial
theorem closed168 : Closed state168 := close (fr := []) v168 trivial
theorem closed167 : Closed state167 := close (fr := [state168]) v167 ⟨closed168, trivial⟩
theorem closed169 : Closed state169 := close (fr := []) v169 trivial
theorem closed170 : Closed state170 := close (fr := []) v170 trivial
theorem closed171 : Closed state171 := close (fr := []) v171 trivial
theorem closed172 : Closed state172 := close (fr := []) v172 trivial
theorem closed158 : Closed state158 := close (fr := []) v158 trivial
theorem closed159 : Closed state159 := close (fr := []) v159 trivial
theorem closed160 : Closed state160 := close (fr := []) v160 trivial
theorem closed161 : Closed state161 := close (fr := []) v161 trivial
theorem closed162 : Closed state162 := close (fr := []) v162 trivial
theorem closed163 : Closed state163 := close (fr := []) v163 trivial
theorem closed164 : Closed state164 := close (fr := []) v164 trivial
theorem closed165 : Closed state165 := close (fr := []) v165 trivial
theorem closed139 : Closed state139 := close (fr := []) v139 trivial
theorem closed140 : Closed state140 := close (fr := []) v140 trivial
theorem closed141 : Closed state141 := close (fr := []) v141 trivial
theorem closed142 : Closed state142 := close (fr := []) v142 trivial
theorem closed143 : Closed state143 := close (fr := []) v143 trivial
theorem closed144 : Closed state144 := close (fr := []) v144 trivial
theorem closed145 : Closed state145 := close (fr := []) v145 trivial
theorem closed146 : Closed state146 := close (fr := []) v146 trivial
theorem closed147 : Closed state147 := close (fr := []) v147 trivial
theorem closed148 : Closed state148 := close (fr := []) v148 trivial
theorem closed136 : Closed state136 := close (fr := []) v136 trivial
theorem closed137 : Closed state137 := close (fr := []) v137 trivial
theorem closed138 : Closed state138 := close (fr := [state139, state140, state141, state142, state143, state144, state145, state146, state147, state148]) v138 ⟨closed139, closed140, closed141, closed142, closed143, closed144, closed145, closed146, closed147, closed148, trivial⟩
theorem closed149 : Closed state149 := close (fr := []) v149 trivial
theorem closed150 : Closed state150 := close (fr := []) v150 trivial
theorem closed151 : Closed state151 := close (fr := []) v151 trivial
theorem closed152 : Closed state152 := close (fr := []) v152 trivial
theorem closed153 : Closed state153 := close (fr := []) v153 trivial
theorem closed134 : Closed state134 := close (fr := []) v134 trivial
theorem closed135 : Closed state135 := close (fr := [state136, state137, state138, state149, state150, state151, state152, state153]) v135 ⟨closed136, closed137, closed138, closed149, closed150, closed151, closed152, closed153, trivial⟩
theorem closed154 : Closed state154 := close (fr := []) v154 trivial
theorem closed155 : Closed state155 := close (fr := []) v155 trivial
theorem closed156 : Closed state156 := close (fr := []) v156 trivial
theorem closed133 : Closed state133 := close (fr := [state134, state135, state154, state155, state156]) v133 ⟨closed134, closed135, closed154, closed155, closed156, trivial⟩
theorem closed157 : Closed state157 := close (fr := [state158, state159, state160, state161, state162, state163, state164, state165]) v157 ⟨closed158, closed159, closed160, closed161, closed162, closed163, closed164, closed165, trivial⟩
theorem closed166 : Closed state166 := close (fr := [state167, state169, state170, state171, state172]) v166 ⟨closed167, closed169, closed170, closed171, closed172, trivial⟩
theorem closed173 : Closed state173 := close (fr := [state174, state175, state176, state177, state178, state179, state180, state181, state182, state183]) v173 ⟨closed174, closed175, closed176, closed177, closed178, closed179, closed180, closed181, closed182, closed183, trivial⟩
theorem closed184 : Closed state184 := close (fr := []) v184 trivial
theorem closed123 : Closed state123 := close (fr := []) v123 trivial
theorem closed124 : Closed state124 := close (fr := []) v124 trivial
theorem closed125 : Closed state125 := close (fr := []) v125 trivial
theorem closed115 : Closed state115 := close (fr := []) v115 trivial
theorem closed116 : Closed state116 := close (fr := []) v116 trivial
theorem closed112 : Closed state112 := close (fr := []) v112 trivial
theorem closed113 : Closed state113 := close (fr := []) v113 trivial
theorem closed111 : Closed state111 := close (fr := [state112, state113]) v111 ⟨closed112, closed113, trivial⟩
theorem closed114 : Closed state114 := close (fr := [state115, state116]) v114 ⟨closed115, closed116, trivial⟩
theorem closed110 : Closed state110 := close (fr := [state111, state114]) v110 ⟨closed111, closed114, trivial⟩
theorem closed117 : Closed state117 := close (fr := []) v117 trivial
theorem closed118 : Closed state118 := close (fr := []) v118 trivial
theorem closed119 : Closed state119 := close (fr := []) v119 trivial
theorem closed120 : Closed state120 := close (fr := []) v120 trivial
theorem closed121 : Closed state121 := close (fr := []) v121 trivial
theorem closed122 : Closed state122 := close (fr := [state123, state124, state125]) v122 ⟨closed123, closed124, closed125, trivial⟩
theorem closed126 : Closed state126 := close (fr := []) v126 trivial
theorem closed127 : Closed state127 := close (fr := []) v127 trivial
theorem closed128 : Closed state128 := close (fr := []) v128 trivial
theorem closed129 : Closed state129 := close (fr := []) v129 trivial
theorem closed130 : Closed state130 := close (fr := []) v130 trivial
theorem closed131 : Closed state131 := close (fr := []) v131 trivial
theorem closed107 : Closed state107 := close (fr := []) v107 trivial
theorem closed108 : Closed state108 := close (fr := []) v108 trivial
theorem closed106 : Closed state106 := close (fr := [state107, state108]) v106 ⟨closed107, closed108, trivial⟩
theorem closed103 : Closed state103 := close (fr := []) v103 trivial
theorem closed104 : Closed state104 := close (fr := []) v104 trivial
theorem closed105 : Closed state105 := close (fr := []) v105 trivial
theorem closed102 : Closed state102 := close (fr := [state103, state104, state105]) v102 ⟨closed103, closed104, closed105, trivial⟩
theorem closed109 : Closed state109 := close (fr := [state110, state117, state118, state119, state120, state121, state122, state126, state127, state128, state129, state130, state131]) v109 ⟨closed110, closed117, closed118, closed119, closed120, closed121, closed122, closed126, closed127, closed128, closed129, closed130, closed131, trivial⟩
theorem closed132 : Closed state132 := close (fr := [state133, state157, state166, state173, state184]) v132 ⟨closed133, closed157, closed166, closed173, closed184, trivial⟩
theorem closed185 : Closed state185 := close (fr := [state186, state188]) v185 ⟨closed186, closed188, trivial⟩
theorem closed96 : Closed state96 := close (fr := []) v96 trivial
theorem closed97 : Closed state97 := close (fr := []) v97 trivial
theorem closed98 : Closed state98 := close (fr := []) v98 trivial
theorem closed99 : Closed state99 := close (fr := []) v99 trivial
theorem closed100 : Closed state100 := close (fr := []) v100 trivial
theorem closed101 : Closed state101 := close (fr := [state102, state106, state109, state132, state185]) v101 ⟨closed102, closed106, closed109, closed132, closed185, trivial⟩
theorem closed189 : Closed state189 := close (fr := []) v189 trivial
theorem closed190 : Closed state190 := close (fr := []) v190 trivial
theorem closed191 : Closed state191 := close (fr := []) v191 trivial
theorem closed192 : Closed state192 := close (fr := [state193, state194]) v192 ⟨closed193, closed194, trivial⟩
theorem closed195 : Closed state195 := close (fr := []) v195 trivial
theorem closed196 : Closed state196 := close (fr := []) v196 trivial
theorem closed95 : Closed state95 := close (fr := [state96, state97, state98, state99, state100, state101, state189, state190, state191, state192, state195, state196]) v95 ⟨closed96, closed97, closed98, closed99, closed100, closed101, closed189, closed190, closed191, closed192, closed195, closed196, trivial⟩
theorem closed199 : Closed state199 := close (fr := [state200, state201, state203]) v199 ⟨closed200, closed201, closed203, trivial⟩
theorem closed207 : Closed state207 := close (fr := []) v207 trivial
theorem closed208 : Closed state208 := close (fr := [state209, state216, state217, state224, state230, state231, state232]) v208 ⟨closed209, closed216, closed217, closed224, closed230, closed231, closed232, trivial⟩
theorem closed233 : Closed state233 := close (fr := []) v233 trivial
theorem closed234 : Closed state234 := close (fr := [state235, state250, state252, state264, state265, state266, state267, state268, state269, state270, state271, state272, state273, state274, state275, state276]) v234 ⟨closed235, closed250, closed252, closed264, closed265, closed266, closed267, closed268, closed269, closed270, closed271, closed272, closed273, closed274, closed275, closed276, trivial⟩
theorem closed277 : Closed state277 := close (fr := []) v277 trivial
theorem closed278 : Closed state278 := close (fr := []) v278 trivial
theorem closed279 : Closed state279 := close (fr := [state280, state281, state282, state283, state284]) v279 ⟨closed280, closed281, closed282, closed283, closed284, trivial⟩
theorem closed285 : Closed state285 := close (fr := []) v285 trivial
theorem closed286 : Closed state286 := close (fr := []) v286 trivial
theorem closed287 : Closed state287 := close (fr := []) v287 trivial
theorem closed92 : Closed state92 := close (fr := []) v92 trivial
theorem closed93 : Closed state93 := close (fr := []) v93 trivial
theorem closed89 : Closed state89 := close (fr := []) v89 trivial
theorem closed90 : Closed state90 := close (fr := []) v90 trivial
theorem closed81 : Closed state81 := close (fr := []) v81 trivial
theorem closed82 : Closed state82 := close (fr := []) v82 trivial
theorem closed83 : Closed state83 := close (fr := []) v83 trivial
theorem closed84 : Closed state84 := close (fr := []) v84 trivial
theorem closed85 : Closed state85 := close (fr := []) v85 trivial
theorem closed86 : Closed state86 := close (fr := []) v86 trivial
theorem closed87 : Closed state87 := close (fr := []) v87 trivial
theorem closed74 : Closed state74 := close (fr := []) v74 trivial
theorem closed75 : Closed state75 := close (fr := []) v75 trivial
theorem closed76 : Closed state76 := close (fr := []) v76 trivial
theorem closed77 : Closed state77 := close (fr := []) v77 trivial
theorem closed78 : Closed state78 := close (fr := []) v78 trivial
theorem closed79 : Closed state79 := close (fr := []) v79 trivial
theorem closed73 : Closed state73 := close (fr := [state74, state75, state76, state77, state78, state79]) v73 ⟨closed74, closed75, closed76, closed77, closed78, closed79, trivial⟩
theorem closed80 : Closed state80 := close (fr := [state81, state82, state83, state84, state85, state86, state87]) v80 ⟨closed81, closed82, closed83, closed84, closed85, closed86, closed87, trivial⟩
theorem closed88 : Closed state88 := close (fr := [state89, state90]) v88 ⟨closed89, closed90, trivial⟩
theorem closed91 : Closed state91 := close (fr := [state92, state93]) v91 ⟨closed92, closed93, trivial⟩
theorem closed94 : Closed state94 := close (fr := [state95, state197, state198, state199, state207, state208, state233, state234, state277, state278, state279, state285, state286, state287]) v94 ⟨closed95, closed197, closed198, closed199, closed207, closed208, closed233, closed234, closed277, closed278, closed279, closed285, closed286, closed287, trivial⟩
theorem closed288 : Closed state288 := close (fr := []) v288 trivial
theorem closed289 : Closed state289 := close (fr := []) v289 trivial
theorem closed290 : Closed state290 := close (fr := []) v290 trivial
theorem closed291 : Closed state291 := close (fr := []) v291 trivial
theorem closed72 : Closed state72 := close (fr := [state73, state80, state88, state91, state94, state288, state289, state290, state291]) v72 ⟨closed73, closed80, closed88, closed91, closed94, closed288, closed289, closed290, closed291, trivial⟩
theorem closed70 : Closed state70 := close (fr := []) v70 trivial
theorem closed71 : Closed state71 := close (fr := []) v71 trivial
theorem closed69 : Closed state69 := close (fr := []) v69 trivial
theorem closed67 : Closed state67 := close (fr := []) v67 trivial
theorem closed68 : Closed state68 := close (fr := [state69]) v68 ⟨closed69, trivial⟩
theorem closed65 : Closed state65 := close (fr := []) v65 trivial
theorem closed66 : Closed state66 := close (fr := [state67, state68]) v66 ⟨closed67, closed68, trivial⟩
theorem closed63 : Closed state63 := close (fr := []) v63 trivial
theorem closed64 : Closed state64 := close (fr := [state65, state66]) v64 ⟨closed65, closed66, trivial⟩
theorem closed57 : Closed state57 := close (fr := []) v57 trivial
theorem closed53 : Closed state53 := close (fr := []) v53 trivial
theorem closed54 : Closed state54 := close (fr := []) v54 trivial
theorem closed52 : Closed state52 := close (fr := [state53, state54]) v52 ⟨closed53, closed54, trivial⟩
theorem closed45 : Closed state45 := close (fr := []) v45 trivial
theorem closed46 : Closed state46 := close (fr := []) v46 trivial
theorem closed44 : Closed state44 := close (fr := [state45, state46]) v44 ⟨closed45, closed46, trivial⟩
theorem closed47 : Closed state47 := close (fr := []) v47 trivial
theorem closed48 : Closed state48 := close (fr := []) v48 trivial
theorem closed49 : Closed state49 := close (fr := []) v49 trivial
theorem closed50 : Closed state50 := close (fr := []) v50 trivial
theorem closed51 : Closed state51 := close (fr := [state52]) v51 ⟨closed52, trivial⟩
theorem closed43 : Closed state43 := close (fr := [state44, state47, state48, state49, state50, state51]) v43 ⟨closed44, closed47, closed48, closed49, closed50, closed51, trivial⟩
theorem closed40 : Closed state40 := close (fr := []) v40 trivial
theorem closed41 : Closed state41 := close (fr := []) v41 trivial
theorem closed42 : Closed state42 := close (fr := [state43]) v42 ⟨closed43, trivial⟩
theorem closed55 : Closed state55 := close (fr := []) v55 trivial
theorem closed56 : Closed state56 := close (fr := [state57]) v56 ⟨closed57, trivial⟩
theorem closed58 : Closed state58 := close (fr := []) v58 trivial
theorem closed59 : Closed state59 := close (fr := []) v59 trivial
theorem closed60 : Closed state60 := close (fr := []) v60 trivial
theorem closed61 : Closed state61 := close (fr := []) v61 trivial
theorem closed39 : Closed state39 := close (fr := [state40, state41, state42, state55, state56, state58, state59, state60, state61]) v39 ⟨closed40, closed41, closed42, closed55, closed56, closed58, closed59, closed60, closed61, trivial⟩
theorem closed62 : Closed state62 := close (fr := [state63, state64]) v62 ⟨closed63, closed64, trivial⟩
theorem closed32 : Closed state32 := close (fr := []) v32 trivial
theorem closed33 : Closed state33 := close (fr := []) v33 trivial
theorem closed34 : Closed state34 := close (fr := []) v34 trivial
theorem closed28 : Closed state28 := close (fr := []) v28 trivial
theorem closed29 : Closed state29 := close (fr := []) v29 trivial
theorem closed27 : Closed state27 := close (fr := [state28, state29]) v27 ⟨closed28, closed29, trivial⟩
theorem closed26 : Closed state26 := close (fr := [state27]) v26 ⟨closed27, trivial⟩
theorem closed23 : Closed state23 := close (fr := []) v23 trivial
theorem closed24 : Closed state24 := close (fr := []) v24 trivial
theorem closed20 : Closed state20 := close (fr := []) v20 trivial
theorem closed21 : Closed state21 := close (fr := []) v21 trivial
theorem closed19 : Closed state19 := close (fr := [state20, state21]) v19 ⟨closed20, closed21, trivial⟩
theorem closed18 : Closed state18 := close (fr := [state19]) v18 ⟨closed19, trivial⟩
theorem closed17 : Closed state17 := close (fr := [state18]) v17 ⟨closed18, trivial⟩
theorem closed22 : Closed state22 := close (fr := [state23, state24]) v22 ⟨closed23, closed24, trivial⟩
theorem closed25 : Closed state25 := close (fr := [state26]) v25 ⟨closed26, trivial⟩
theorem closed14 : Closed state14 := close (fr := []) v14 trivial
theorem closed15 : Closed state15 := close (fr := []) v15 trivial
theorem closed13 : Closed state13 := close (fr := [state14, state15]) v13 ⟨closed14, closed15, trivial⟩
theorem closed12 : Closed state12 := close (fr := [state13]) v12 ⟨closed13, trivial⟩
theorem closed11 : Closed state11 := close (fr := [state12]) v11 ⟨closed12, trivial⟩
theorem closed16 : Closed state16 := close (fr := [state17, state22, state25]) v16 ⟨closed17, closed22, closed25, trivial⟩
theorem closed30 : Closed state30 := close (fr := []) v30 trivial
theorem closed31 : Closed state31 := close (fr := [state32, state33, state34]) v31 ⟨closed32, closed33, closed34, trivial⟩
theorem closed35 : Closed state35 := close (fr := []) v35 trivial
theorem closed36 : Closed state36 := close (fr := []) v36 trivial
theorem closed37 : Closed state37 := close (fr := []) v37 trivial
theorem closed10 : Closed state10 := close (fr := [state11, state16, state30, state31, state35, state36, state37]) v10 ⟨closed11, closed16, closed30, closed31, closed35, closed36, closed37, trivial⟩
theorem closed8 : Closed state8 := close (fr := []) v8 trivial
theorem closed9 : Closed state9 := close (fr := []) v9 trivial
theorem closed7 : Closed state7 := close (fr := [state8, state9]) v7 ⟨closed8, closed9, trivial⟩
theorem closed5 : Closed state5 := close (fr := []) v5 trivial
theorem closed6 : Closed state6 := close (fr := []) v6 trivial
theorem closed4 : Closed state4 := close (fr := [state5, state6]) v4 ⟨closed5, closed6, trivial⟩
theorem closed2 : Closed state2 := close (fr := []) v2 trivial
theorem closed3 : Closed state3 := close (fr := [state4, state7]) v3 ⟨closed4, closed7, trivial⟩
theorem closed38 : Closed state38 := close (fr := [state39, state62, state70, state71]) v38 ⟨closed39, closed62, closed70, closed71, trivial⟩
theorem closed292 : Closed state292 := close (fr := [state293, state294]) v292 ⟨closed293, closed294, trivial⟩
theorem closed300 : Closed state300 := close (fr := [state301]) v300 ⟨closed301, trivial⟩
theorem closed312 : Closed state312 := close (fr := [state313]) v312 ⟨closed313, trivial⟩
theorem closed1 : Closed state1 := close (fr := [state2, state3, state10, state38, state72, state292, state300, state312]) v1 ⟨closed2, closed3, closed10, closed38, closed72, closed292, closed300, closed312, trivial⟩
theorem closed0 : Closed state0 := close (fr := [state1]) v0 ⟨closed1, trivial⟩
end FeFull

namespace SevenVisit

theorem impossible_even {t : ℕ} (ht : 33 ≤ t) (evenT : Even t) (w : Weights) (law : Rules w)
    (dyad : w₂ w (2^(2^t)+1)+7=2^t) (tern : w₃ w (2^(2^t)+1)=5)
    (simple : ∀ r : ℕ, visits w r (2^(2^t)+1) ≤ if r ∈ ({23,137,547} : Finset ℕ) then 0 else 1)
    (fp : (2^(2^t)+1).Prime) : False := by
  obtain ⟨X,core,excl,b3⟩ := even_core ht evenT w law dyad tern simple fp
  have cert : FeCert.CapRefuted (FeCert.threeCfg 7 75) FeCheck.rootState := by
    unfold FeCert.threeCfg
    rw [ThreeTab.lit_ok]
    exact FeFull.closed0
  have data := FeCert.Data.of_core core excl
  exact cert X data b3 (FeCert.three_cuts data b3) (FeCert.root_inv data)
end SevenVisit

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R2_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro t w ht law f dyad tern simple fp evenT
  exact (SevenVisit.impossible_even ht evenT w law dyad tern simple fp).elim

