import OMAReductions.R_OeisA53000_conjecture_R1_H2_R2
import Mathlib

/-!
# Primes in (x,x+250] up to 400 million
Credit: @damred

For each block write x = 6(a+i)+k with -1 ≤ k ≤ 4. In residue 1
the admissible indices relative to i include 0..41 for k ≤ 0,
and 1..41 otherwise. In residue 5 they include 0..40 for k ≤ 0
and 0..41 otherwise. The two OR masks below check both alternatives
at every position. Each reach uses two overlapping 32-bit stretches.

The initial sieve and wheel soundness lemmas are reused with credit.
The gap masks, their proofs and the interval certificates are new.
-/

namespace Gap250

-- Initial sieve from @Eloitor's reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA238902.conjecture_1.R1.H1.R2.lean (via LTS Wiki)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/OeisA238902.conjecture_2.R1.H1.lean (via LTS Wiki)
theorem geo_succ {q : ℕ} (hq : 2 ≤ q) (L : ℕ) :
    (q ^ (L + 1) - 1) / (q - 1) = q * ((q ^ L - 1) / (q - 1)) + 1 := by
  obtain ⟨s, hs⟩ : q - 1 ∣ q ^ L - 1 := by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 L
  have h1 : 1 ≤ q ^ L := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ q ^ (L + 1) := Nat.one_le_pow _ _ (by omega)
  have hpos : 0 < q - 1 := by omega
  have key : q ^ (L + 1) - 1 = (q - 1) * (q * s + 1) := by
    zify [h1, h2, (by omega : 1 ≤ q)] at hs ⊢
    rw [pow_succ]
    have hsm := congrArg (fun z : ℤ => (q : ℤ) * z) hs
    nlinarith only [hsm]
  rw [key, hs, Nat.mul_div_cancel_left _ hpos, Nat.mul_div_cancel_left _ hpos]

theorem stripe {d : ℕ} (hd : 0 < d) (L i : ℕ) (hi : i < d * L) :
    (((2^d)^L - 1) / (2^d - 1)).testBit i = true ↔ d ∣ i := by
  induction L generalizing i with
  | zero => simp at hi
  | succ L ih =>
    have h : 2 ≤ 2^d := (show 2 ≤ 2^1 by decide).trans (Nat.pow_le_pow_right (by decide) hd)
    rw [geo_succ h, Nat.testBit_two_pow_mul_add _ (show 1 < 2^d by omega)]
    rw [Nat.mul_succ] at hi
    split_ifs with hs
    · rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
      exact ⟨fun e => e.symm ▸ dvd_zero d, fun dv => Nat.eq_zero_of_dvd_of_lt dv hs⟩
    · rw [ih _ (by omega)]
      exact ⟨fun dv => by simpa [Nat.sub_add_cancel (by omega : d ≤ i)] using Nat.dvd_add dv (dvd_refl d),
         fun dv => Nat.dvd_sub dv (dvd_refl d)⟩

/-- Sieve the entire initial interval with one bit per integer. Each stripe begins at 2d. -/
theorem bit_sieve (N : ℕ) (ds : List ℕ)
    (hall : ∀ p : ℕ, p.Prime → p * p < N → p ∈ ds) (hds : ∀ d ∈ ds, 2 ≤ d)
    {i : ℕ} (hi : i < N) :
    (ds.foldl (fun B d =>
      let M := (((2^d)^(N/d+1) - 1) / (2^d - 1)) <<< (2*d)
      B ^^^ (B &&& M)) ((2^N-1) ^^^ 3)).testBit i = true ↔ i.Prime := by
  have aux (l : List ℕ) (hl : ∀ d ∈ l, 2 ≤ d) (B : ℕ) :
      (l.foldl (fun B d =>
        let M := (((2^d)^(N/d+1) - 1) / (2^d - 1)) <<< (2*d)
        B ^^^ (B &&& M)) B).testBit i = true ↔
      B.testBit i = true ∧ ∀ d ∈ l, ¬ (2*d ≤ i ∧ d ∣ i) := by
    induction l generalizing B with
    | nil => simp
    | cons d l ih =>
      have hd : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) (hl d List.mem_cons_self)
      have bound := Nat.lt_mul_div_succ N hd
      have hm : ((((2^d)^(N/d+1) - 1) / (2^d - 1)) <<< (2*d)).testBit i = true ↔
          2*d ≤ i ∧ d ∣ i := by
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff, stripe hd _ _ (by omega)]
        have dv : d ∣ 2*d := dvd_mul_left _ _
        exact ⟨fun ⟨a,b⟩ => ⟨a, by simpa [Nat.sub_add_cancel a] using Nat.dvd_add b dv⟩,
          fun ⟨a,b⟩ => ⟨a, Nat.dvd_sub b dv⟩⟩
      rw [List.foldl_cons, ih (fun e he => hl e (List.mem_cons_of_mem d he)),
        List.forall_mem_cons, ← hm, Nat.testBit_xor, Nat.testBit_land]
      cases B.testBit i <;> simp
      grind
  rw [aux ds hds]
  have hinit : ((2^N-1) ^^^ 3).testBit i = true ↔ 2 ≤ i := by
    rw [show (3:ℕ) = 2^2-1 by decide, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
      Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.true_xor, Bool.not_eq_true',
      decide_eq_false_iff_not]
    omega
  rw [hinit]
  constructor
  · rintro ⟨h2, hn⟩
    by_contra hc
    have hp := Nat.minFac_prime (show i ≠ 1 by omega)
    have hs := Nat.minFac_sq_le_self (show 0 < i by omega) hc
    rw [sq] at hs
    exact hn _ (hall _ hp (hs.trans_lt hi))
      ⟨(Nat.mul_le_mul_right _ hp.two_le).trans hs, Nat.minFac_dvd i⟩
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rintro d hd ⟨h, dv⟩
    have := hds d hd
    rcases hp.eq_one_or_self_of_dvd d dv with e | e <;> omega


-- Wheel checker by @ksepehr, including bands, comp_spec and supply.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/272451

-- Use Nat primitives directly in the kernel checks to avoid reducing typeclass projections.
def bands (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    let x := bands d k
    Nat.lor x (Nat.shiftLeft x (Nat.shiftLeft d k))

theorem bands_succ (d k : ℕ) :
    bands d (k+1) = bands d k ||| (bands d k <<< (d <<< k)) := by
  rw [bands] <;> rfl

def stripeFor (n d : ℕ) := bands d ((Nat.div n d).succ.log2.succ)

theorem stripeFor_eq (n d : ℕ) : stripeFor n d = bands d ((n/d+1).log2+1) := rfl

theorem bands_bit {d : ℕ} (hd : 0 < d) (k j : ℕ) :
    (bands d k).testBit j = true ↔ j < d*2^k ∧ d ∣ j := by
  induction k generalizing j with
  | zero =>
    rw [bands,Nat.testBit_one_eq_true_iff_self_eq_zero,pow_zero,mul_one]
    exact ⟨fun e => e.symm ▸ ⟨hd,dvd_zero _⟩,fun h => Nat.eq_zero_of_dvd_of_lt h.2 h.1⟩
  | succ k ih =>
    rw [bands_succ,Nat.testBit_or, Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_iff,Nat.shiftLeft_eq,ih,ih,pow_succ,← mul_assoc]
    have hdv : d ∣ d*2^k := dvd_mul_right _ _
    constructor
    · rintro (⟨a,b⟩|⟨a,b,c⟩)
      · exact ⟨by omega,b⟩
      · exact ⟨by omega,by simpa [Nat.sub_add_cancel a] using Nat.dvd_add c hdv⟩
    · rintro ⟨a,b⟩
      by_cases h : j < d*2^k
      · exact Or.inl ⟨h,b⟩
      · exact Or.inr ⟨by omega,by omega,Nat.dvd_sub b hdv⟩

lemma stripeFor_bit {d S x : ℕ} (hd : 0 < d) (hx : x < S+d) :
    (stripeFor S d).testBit x = true ↔ d ∣ x := by
  rw [stripeFor_eq,bands_bit hd,and_iff_right_iff_imp]
  intro
  have h := Nat.lt_log2_self (n:=S/d+1)
  have h' := Nat.mul_le_mul_left d h
  rw [Nat.mul_succ,Nat.mul_succ] at h'
  exact hx.trans_le (by have := Nat.lt_mul_div_succ S hd; rw [Nat.mul_succ] at this; omega)

/-- A word stores a prime and the inverse of six modulo that prime. -/
def composites (ps : List ℕ) (a S r : ℕ) : ℕ :=
  ps.foldl (fun (B c : ℕ) =>
    let p := Nat.mod c 65536
    let v := Nat.div c 65536
    let M := Nat.shiftRight (stripeFor S p) (Nat.mod (Nat.add a (Nat.mul r v)) p)
    Nat.lor B M) 0

theorem composites_eq (ps : List ℕ) (a S r : ℕ) :
    composites ps a S r = ps.foldl (fun (B c : ℕ) =>
      let p := c%65536
      let v := c/65536
      let M := stripeFor S p >>> ((a + r*v)%p)
      B ||| M) 0 := rfl

def correct (ps : List ℕ) (D : ℕ) : Prop :=
  (∀ p : ℕ, p.Prime → 5 ≤ p → p < D → ∃ c ∈ ps, p=c%65536) ∧
  (∀ c ∈ ps, 5 ≤ c%65536 ∧ c%65536 < D ∧ 6*(c/65536) ≡ 1 [MOD c%65536])

lemma progression {p v : ℕ} (he : 6*v ≡ 1 [MOD p]) (a r i : ℕ) :
    p ∣ (a+r*v)%p+i ↔ p ∣ 6*(a+i)+r := by
  have m : p ∣ (a+r*v)%p+i ↔ p ∣ a+r*v+i := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod,Nat.dvd_iff_mod_eq_zero]
  rw [m]
  have hm : 6*(a+r*v+i) ≡ 6*(a+i)+r [MOD p] := by
    convert (he.mul_left r).add_left (6*(a+i)) using 1 <;> ring
  have hn : (6*(a+i)+r)*v ≡ a+r*v+i [MOD p] := by
    convert (he.mul_left (a+i)).add_right (r*v) using 1 <;> ring
  constructor
  · intro h
    exact Nat.modEq_zero_iff_dvd.mp (hm.symm.trans (Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_right h 6)))
  · intro h
    exact Nat.modEq_zero_iff_dvd.mp (hn.symm.trans (Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left h v)))

lemma nonsmall {a i r p : ℕ} (hr : r=1 ∨ r=5) (hp : Nat.Prime p)
    (hd : p ∣ 6*(a+i)+r) : 5 ≤ p := by
  have := hp.two_le
  have h : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp
  by_contra! e
  have h' : p = 2 ∨ p = 3 := by omega
  rcases h' with rfl|rfl <;> omega



/- # Decoding the two residue classes of a wheel -/


theorem comp_spec {ps : List ℕ} {D a S i r : ℕ} (hc : correct ps D)
    (ha : D ≤ 6*a) (hd : 6 ≤ D) (hb : 6*(a+S) ≤ D*D)
    (hr : r=1 ∨ r=5) (hi : i < S) :
    (composites ps a S r).testBit i = false ↔ Nat.Prime (6*(a+i)+r) := by
  have aux (l : List ℕ) (hl : ∀ c ∈ l, 5 ≤ c%65536 ∧ c%65536 < D ∧
      6*(c/65536) ≡ 1 [MOD c%65536]) (B : ℕ) :
      (l.foldl (fun (B c : ℕ) =>
        let p := c%65536
        let v := c/65536
        let M := stripeFor S p >>> ((a + r*v)%p)
        B ||| M) B).testBit i = false ↔
      B.testBit i = false ∧ ∀ c ∈ l, ¬ c%65536 ∣ 6*(a+i)+r := by
    induction l generalizing B with
    | nil => simp
    | cons c l ih =>
      obtain ⟨h5,_,he⟩ := hl c List.mem_cons_self
      have hp : 0 < c % 65536 := by omega
      have hs := Nat.mod_lt (a+r*(c/65536)) hp
      have hit : ((stripeFor S (c%65536)) >>> ((a+r*(c/65536))%(c%65536))).testBit i = true ↔
          c%65536 ∣ 6*(a+i)+r := by
        rw [Nat.testBit_shiftRight,stripeFor_bit hp (by omega),progression he]
      rw [List.foldl_cons,ih (by exact fun z hz => hl z (List.mem_cons_of_mem c hz)),
        List.forall_mem_cons,Nat.testBit_or,Bool.or_eq_false_iff,← hit]
      simp [and_assoc]
  rw [composites_eq,aux ps hc.2, Nat.zero_testBit,eq_self,true_and]
  constructor
  · intro hn
    by_contra h
    have hlow : 2 ≤ 6*(a+i)+r := by omega
    have hp := Nat.minFac_prime (show 6*(a+i)+r ≠ 1 by omega)
    have hdiv := Nat.minFac_dvd (6*(a+i)+r)
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < 6*(a+i)+r) h
    have hlt : Nat.minFac (6*(a+i)+r) < D := by
      by_contra! hge
      have hm := Nat.mul_le_mul hge hge
      rw [sq] at hsq
      omega
    obtain ⟨c,hm,he⟩ := hc.1 _ hp (nonsmall hr hp hdiv) hlt
    exact hn c hm (he ▸ hdiv)
  · intro h c hm hv
    obtain ⟨h5,hD,_⟩ := hc.2 c hm
    rcases h.eq_one_or_self_of_dvd _ hv with he|he <;> omega

def primeBits (ps : List ℕ) (a S r : ℕ) : ℕ :=
  let m := 2^S-1
  m ^^^ (m &&& composites ps a S r)

lemma bits_spec {ps : List ℕ} {D a S i r : ℕ} (hc : correct ps D)
    (ha : D ≤ 6*a) (hd : 6 ≤ D) (hb : 6*(a+S) ≤ D*D)
    (hr : r=1 ∨ r=5) (hi : i < S) :
    (primeBits ps a S r).testBit i = true ↔ Nat.Prime (6*(a+i)+r) := by
  simp only [primeBits,Nat.testBit_xor,Nat.testBit_land,Nat.testBit_two_pow_sub_one,
    decide_eq_true hi,Bool.true_and,Bool.true_xor,Bool.not_eq_true']
  exact comp_spec hc ha hd hb hr hi



def hits (ps : List ℕ) : ℕ := ps.foldl (fun m c => m ||| (1 <<< (c%65536))) 12

lemma hits_spec {ps : List ℕ} {i : ℕ} (hi : 5 ≤ i)
    (hv : (hits ps).testBit i=true) : ∃ c ∈ ps, i=c%65536 := by
  have aux (l : List ℕ) (m : ℕ) (h : (l.foldl (fun m c => m ||| (1 <<< (c%65536))) m).testBit i=true) :
      m.testBit i=true ∨ ∃ c ∈ l, i=c%65536 := by
    induction l generalizing m with
    | nil => exact Or.inl h
    | cons c l ih =>
      rcases ih _ h with hm|⟨j,hj,he⟩
      · rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
          decide_eq_true_iff,Nat.testBit_one_eq_true_iff_self_eq_zero] at hm
        rcases hm with hm|⟨h₁,h₂⟩
        · exact Or.inl hm
        · exact Or.inr ⟨c,List.mem_cons_self,by omega⟩
      · exact Or.inr ⟨j,List.mem_cons_of_mem c hj,he⟩
  apply (aux ps 12 hv).resolve_left
  have hl : 12 < 2^i := lt_of_lt_of_le (by decide : 12 < 2^5)
    (Nat.pow_le_pow_right (by decide) hi)
  rw [Nat.testBit_eq_false_of_lt hl]
  decide

def basic (D : ℕ) : ℕ :=
  (List.range' 2 254).foldl (fun (B d : ℕ) =>
      let M := (((2^d)^(D/d+1) - 1) / (2^d - 1)) <<< (2*d)
      B ^^^ (B &&& M)) ((2^D-1) ^^^ 3)

lemma supply {ps : List ℕ} {D : ℕ} (hl : D ≤ 65536) (hp : basic D = hits ps)
    (hv : ps.all (fun c => decide (5 ≤ c%65536 ∧ c%65536 < D ∧
      6*(c/65536) % (c%65536) = 1)) = true) : correct ps D := by
  constructor
  · intro p h h5 hD
    apply hits_spec h5
    rw [← hp]
    unfold basic
    apply (bit_sieve D (List.range' 2 254) _ _ hD).mpr h
    · intro q hq hsq
      have ht := hq.two_le
      have hx : q < 256 := by nlinarith
      exact List.mem_range'.mpr ⟨q-2, by omega, by omega⟩
    · intro q hq
      obtain ⟨i, _, rfl⟩ := List.mem_range'.mp hq
      omega
  · intro c hc
    obtain ⟨h₁,h₂,h₃⟩ := of_decide_eq_true (List.all_eq_true.mp hv c hc)
    exact ⟨h₁,h₂,h₃.trans (Nat.mod_eq_of_lt (by omega : 1 < c%65536)).symm⟩


theorem initial {i : ℕ} (hi : i < 24250) : (basic 24250).testBit i = true ↔ Nat.Prime i := by
  unfold basic
  refine bit_sieve 24250 (List.range' 2 254) ?_ ?_ hi
  · intro p hp h
    have := hp.two_le
    have he : p < 256 := by nlinarith
    exact List.mem_range'.mpr ⟨p-2, by omega, by omega⟩
  · intro p h
    obtain ⟨i, _, rfl⟩ := List.mem_range'.mp h
    omega

def spread (B : ℕ) : ℕ → ℕ
  | 0 => B
  | k+1 =>
    let x := spread B k
    x ||| (x >>> (2^k))

def reach (B h : ℕ) :=
  let v := spread B 5
  v ||| (v >>> h)

def filled (B W : ℕ) : Prop := B &&& (2^W-1) = 2^W-1

def gaps (ps : List ℕ) (a W : ℕ) : Prop :=
  let A := primeBits ps a (W+42) 1
  let B := primeBits ps a (W+42) 5
  filled ((reach A 10 ||| reach B 9) &&& ((reach A 9 >>> 1) ||| reach B 10)) W

theorem filled_at {B W i : ℕ} (h : filled B W) (hi : i < W) : B.testBit i = true := by
  have he := congrArg (fun z : ℕ => z.testBit i) h
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hi,
    Bool.and_true] at he
  exact he

theorem spread_at (B k i : ℕ) (h : (spread B k).testBit i = true) :
    ∃ j : ℕ, i ≤ j ∧ j < i+2^k ∧ B.testBit j = true := by
  induction k generalizing i with
  | zero => exact ⟨i,Nat.le_refl _,by omega,h⟩
  | succ k ih =>
    rw [spread, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight] at h
    rw [Nat.pow_succ]
    rcases h with h | h
    · obtain ⟨j,h₁,h₂,h₃⟩ := ih i h
      exact ⟨j,h₁,by omega,h₃⟩
    · obtain ⟨j,h₁,h₂,h₃⟩ := ih _ h
      exact ⟨j,by omega,by omega,h₃⟩

theorem reach_at {B h i : ℕ} (ok : (reach B h).testBit i = true) :
    ∃ j : ℕ, i ≤ j ∧ j < i+32+h ∧ B.testBit j = true := by
  unfold reach at ok
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight] at ok
  rcases ok with hx | hx
  · obtain ⟨j,u,v,w⟩ := spread_at B 5 i hx
    exact ⟨j,u,by omega,w⟩
  · obtain ⟨j,u,v,w⟩ := spread_at B 5 _ hx
    exact ⟨j,by omega,by omega,w⟩

def Covered (l u : ℕ) : Prop :=
  ∀ x : ℕ, l ≤ x → x < u → ∃ p : ℕ, Nat.Prime p ∧ x < p ∧ p ≤ x+250

theorem join {l m u : ℕ} (left : Covered l m) (right : Covered m u) : Covered l u := by
  intro x hx hu
  by_cases h : x < m
  · exact left x hx h
  · exact right x (by omega) hu

theorem cover {ps : List ℕ} {a W D : ℕ} (hc : correct ps D)
    (ha : D ≤ 6*a) (hd : 6 ≤ D) (hb : 6*(a+(W+42)) ≤ D*D)
    (ok : gaps ps a W) : Covered (6*a-1) (6*(a+W)-1) := by
  intro x hx hu
  let i := (x+1)/6-a
  have hi : i < W := by unfold i; omega
  have hpos : 6*(a+i) ≤ x+1 ∧ x ≤ 6*(a+i)+4 := by unfold i; omega
  let A := primeBits ps a (W+42) 1
  let B := primeBits ps a (W+42) 5
  change filled ((reach A 10 ||| reach B 9) &&& ((reach A 9 >>> 1) ||| reach B 10)) W at ok
  have h := filled_at ok hi
  rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_or,Bool.or_eq_true,
      Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at h
  have blue (j : ℕ) (hj : j < W+42) (t : A.testBit j = true) :
      Nat.Prime (6*(a+j)+1) := (bits_spec hc ha hd hb (Or.inl rfl) hj).mp t
  have red (j : ℕ) (hj : j < W+42) (t : B.testBit j = true) :
      Nat.Prime (6*(a+j)+5) := (bits_spec hc ha hd hb (Or.inr rfl) hj).mp t
  by_cases he : x ≤ 6*(a+i)
  · rcases h.1 with h | h
    · obtain ⟨j,u,v,w⟩ := reach_at h
      exact ⟨_,blue j (by omega) w,by omega,by omega⟩
    · obtain ⟨j,u,v,w⟩ := reach_at h
      exact ⟨_,red j (by omega) w,by omega,by omega⟩
  · rcases h.2 with h | h
    · obtain ⟨j,u,v,w⟩ := reach_at h
      exact ⟨_,blue j (by omega) w,by omega,by omega⟩
    · obtain ⟨j,u,v,w⟩ := reach_at h
      exact ⟨_,red j (by omega) w,by omega,by omega⟩

theorem first : Covered 0 23999 := by
  have ok : filled (let v := spread (basic 24250 >>> 1) 7
                    v ||| (v >>> 122)) 23999 := by unfold filled; decide +kernel
  intro x _ hx
  have h := filled_at ok hx
  let B := basic 24250 >>> 1
  change (spread B 7 ||| (spread B 7 >>> 122)).testBit x = true at h
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at h
  have aux (j : ℕ) (hj : j ≤ x+249) (t : B.testBit j = true) : Nat.Prime (j+1) := by
    unfold B at t
    rw [Nat.testBit_shiftRight, Nat.add_comm 1 j] at t
    exact (initial (i := j+1) (by omega)).mp t
  rcases h with h | h
  · obtain ⟨j,u,v,w⟩ := spread_at B 7 _ h
    exact ⟨_,aux j (by omega) w,by omega,by omega⟩
  · obtain ⟨j,u,v,w⟩ := spread_at B 7 _ h
    exact ⟨_,aux j (by omega) w,by omega,by omega⟩

def ds6000 : List ℕ := (List.range 781).map (fun i => (0x3e6176303e5175d1361174103de173303dc17271348172303d8170f03d71709132516f903d416f7131b16ed03d216eb03d116e5131116e1130c16db03cf16d903ce16d3130216cf12f816c312f316bd03c916b503c816af03c716a912da169f03c4169712d0169312b7167512b2166f03bd166d12ad166903b9165503b8164f128f164503b5163d128516391280163303b11625126c161b03af16191267161503ae16131262160f125d160903ac1607124e15f703a415d7122b15cd03a115c5122115c1121c15bb121715b5039a159b11fe159711f915910398158f0396158311ea157f0395157d0392156b11d61567039115650390155f11bd154911b81543038b154111b3153d11ae153711a4152b03871529119f1525119a151f03841517038315110382150b03811505037c14e7116814e3037914d5115414cb037514bd037414b7037314b1113114a10370149f036f1499036d148d03691475110914710368146f1104146b10f5145910eb144d0361144510dc143b035e143310d2142f035b1421035a141b10aa13ff10a513f910a013f3109b13ed035213eb035013df034f13d9108713d5107813c3034a13bb034813af105a139f0345139d10501393034313910342138b1046138710411381103c137b033d136d102d1369033c13671023135d101e13570338134f03371349100f134503361343033413370ffb132d0ff61327032f1319032d130d032c13070fd312fd0fba12df032312d10fab12cd0fa112c1032012bf031f12b90f9712b5031e12b30f9212af0f7e12970318128f0315127d0f6512790f601273031312710310125f030e1253030c1247030b12410f2e12370f2912310f24122b03071229030612230f1a121f0305121d0f0b120d0efc11fb0ef711f50ef211ef02fc11e70ede11d70ed911d10ecf11c502f611c302f211ab0eb611a702f111a50eb111a10eac119b02ed118d0e98118302eb118102e8116f02e7116902e611630e7a115f0e7511590e66114702e1114502df113902dd112d02dc112702d911150e34110b0e2f110502d510fd0e2010f302d310f10e1610e70dfd10c902cb10c102ca10bb0de910b102c810af0ddf10a502c610a302c5109d0dd0109302c310910dc6108702c110850dbc107b02bf107902be10730dad10690d9910510d8a103f02b5103d0d85103902b2102b02b110250d71102102b0101f0d62100f0d5810030d530ffd02aa0ffb02a80fef02a70fe90d350fd90d300fd302a30fd10d1c0fbb0d170fb5029e0fb3029d0fad029c0fa70d080fa3029b0fa102990f950cea0f7f02920f6b0cd60f670ccc0f5b028f0f59028e0f530cc20f4f028d0f4d028c0f470cb80f430ca90f3102870f290c9f0f2502840f170c8b0f0d02820f0b0c860f07027f0ef90c720eef027d0eed027a0edb02790ed50c590ed102760ec30c450eb902740eb702730eb10c2c0e9b0c270e950c220e8f026c0e870c130e7d02690e750c090e710c040e6b02650e5d0bf50e5902640e5702620e4b0bdc0e3b0bd70e350bd20e2f025c0e27025b0e210bc30e1d0bbe0e1702570e090baa0dff02550dfd0ba00df30b960de702510de50b8c0ddb0b870dd5024e0dd3024d0dcd0b7d0dc9024c0dc70b730dbd0b6e0db70b640dab02460da30b4b0d8d02420d8b0b460d8702410d850b410d81023f0d790b2d0d6902390d5502380d4f0b0a0d3f02350d3d0afb0d2d02320d2b0af10d2102300d1f022e0d130ae20d0f0ad80d03022b0d01022a0cfb0ace0cf70ac90cf10ac40ceb0abf0ce502260ce30aa60cc70a9c0cbb021f0cb90a970cb5021e0cb30a830c9d02190c950a790c9102170c8902160c8302140c770a600c730a5b0c6d0a510c6102100c5f0a4c0c5b020b0c410a290c3102080c2f0a1f0c2502030c1102020c0b0a060c0709fc0bfb09f70bf509ed0be901fb0be109e30bdd01f80bcf09d40bcb01f60bc309c50bb901f40bb709ac0b9b01ef0b9901ee0b9301ed0b8d099d0b8901ea0b7b01e80b6f097f0b6501e50b5d01e40b5701e30b5109660b4701e00b3f01dd0b2d094d0b2909480b2301da0b1b01d90b1509390b1101d60b0309200af301d30af1091b0aed09160ae701d10ae501cf0ad909020acf01cb0ac108f30abd01c90ab508e40aab01c70aa908da0a9f08d50a9901c40a9708d00a9301c20a8b01c10a8508c10a8101c00a7f08bc0a7b08b70a7508b20a6f01bc0a6708a80a6301bb0a61089e0a5701b70a4901b50a3d08850a3901b30a3108710a2101b00a1f01ae0a13085309fd084e09f701a909f501a809ef084409eb01a609e3083509d9082609c7019d09ad080d09a9080809a3019a099b0198098f0197098907ef098501940977019309710192096b0190095f018f095907c7095507c2094f018d094d07bd094907b80943018909350188092f07a4092b079f0925018609230185091d0786090701810905017f08f9077708f5077208ef076d08e9017b08e1076308dd017a08db075408cb017608c3074a08bf017508bd073b08ad017108a50170089f072c089b07180883070908710167086906fa085f0165085d06f5085906f008530163085106e108410160083f015e083306cd0829015c082706c80823015b0821015908150158080f06af0805015407f7069b07ed015207eb069107e1068c07db014e07d3068207cf014d07cd067d07c9067807c3014a07bb014907b5065a079f0145079d064b078d0142078b013f0779013e0773013d076d013b0761061e075701390755061907510138074f0614074b060f07450134073705f607270130071f012e071305dd070905d306fd012a06fb05ce06f705c906f105ba06df05b506d905b006d305ab06cd012106c5059c06bb011f06b9011d06ad058806a3011b06a10583069d056f068501160683056a067f0565067901110665054c065b05470655010e0653010d064d053d0649010c0647010b06410533063d0108062f0524062b01060623051a061f0104061701030611050b060d0506060704fc05fb00fe05f300fc05e700fa05db00f905d504d905d100f805cf04d405cb00f705c904ca05bf04c005b304bb05ad00f205ab04b605a700f0059f00ef059904a7059500ee059304a2058f00eb0581048e0577047f056500e5055d00e4055700e305510452052f044d052900dc052700da051b043e051700d90515043905110434050b00d7050900d60503042a04ff00d504fd00d204eb041104e1040704d5040204cf00cd04cd00cc04c700cb04c103f304bd03e904b100c704a900c604a300c5049d03d0049300c2048b03c1048100c0047f03ad046903a8046303a3045d00b9045500b8044f00b70449038f044500b60443038a043f037b042d0376042700b10425036c041b00af04190362040f035d040900ac0407035303fd00aa03fb00a903f5034903f1033f03e5033a03df00a403d700a303d100a203cb032603c7009f03b9009e03b3009d03ad030d03a9009b03a102fe03970098038f02f4038b0094037702e003730093037102db036d0090035f02cc035b008f035902c70355008c034702b3033d008a033b02ae03370089033502a4032b008703290085031d029003130081030502810301007f02f9027702f5027202ef007c02e7026802e3026302dd025e02d7007802cf024f02c5007502bd024002b3007202ab007102a5023102a102270295006e0293006d028d006c028702180283006b0281020e02770204026b0067026901ff026501fa025f01f5025900640257006302510062024b01e1024101dc023b005f0239005e0233005d022d01c8022301c3021d01b4020b00570209005501fd005401f701a001f3005201eb019601e7005001df004e01d3018201cf004d01cd017d01c9004b01c1004a01bb016e01b7016901b1004801af015f01a5004601a30155019900430191014b018d004101850040017f013c017b013701750132016f003c0167003b01610123015d003a015b011901510114014b0035013d0105013900340137010001330031012500ec011b002f011900e7011500e2010f002d010d002c0107002b0101002a00fb00c900f1002800ef002700e900bf00e5002600e300ba00df00b000d300a600c7002100c500a100c1002000bf009700b5001e00b3001d00ad001c00a7008800a30083009d007e0097001900950074008b0017008900160083006a007f00130071005b006d0012006b005600670011006500510061000f0059000e00530042004f003d0049000c0047003800430033003d000a003b000900350008002f0024002b00070029001f0025001a001f0005001d000400170010001300030011000b000d0002000b0006000700010005 >>> (32*i)) % 4294967296)
set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
theorem val6000 : correct ds6000 6000 := by
  apply supply (by decide) (by decide +kernel) (by decide +kernel)

def ds10000 : List ℕ := (List.range 1227).map (fun i => (0x207726f5207226ef206326dd067926d5205426cb067726c9067626c3204026b3203b26ad0670269f202c269b2022268f20182683066b2681066a267b0668266f066726691fff26651ff526591ff026530662264b0660263f1fdc263b1fd726351fcd2629065c2627065926150658260f1fb4260b1faf26051fa525f9065425f71f9125e1064f25d91f8225cf064d25cd1f7325bd1f6925b11f6425ab1f5a259f0645259d064425971f5025931f4b258d1f412581063e25730638254f1f14254b063625430635253d063325311ef62527062f2519062e2513062c2507062b2501062a24fb1ece24f7062924f51eba24df062524dd1eb524d9062424d71eab24cd062224cb062124c51e9c24bb1e9724b51e9224af061b24a1061a249b1e6f24851e6a247f0615247d1e6524790612246b1e5624670610245f060d244d1e382443060b24411e33243d060724291e152419060424170602240b0601240505ff23f905fe23f31df223ef1de823e31de323dd05f923d505f723c91dcf23c51dca23bf05f323b11dbb23ad1db623a71da723951da2238f1d9823831d84236b05e623631d7523591d70235305e3235105e123451d57233505de23331d52232f1d4d232905dc23271d34230b05d7230905d6230305d422f71d1b22ed05d122e51d1122e11d0c22db1cf322bd1cee22b705c622a31cda229f05c5229d05c322911cc6228705c1228505c0227f1cb7227505be227305bc22671ca8226305b8224f1c94224b1c85223905b3223105b2222b05b122251c7122211c6c221b1c62220f1c5d22091c58220305aa21fb05a921f51c4921f105a721e91c3f21e505a521dd05a421d71c2621c71c2121c11c1721b5059e21b31c1221af059b21a11bfe2197059921951bef21850595217d1be021730590215f1bcc215b058f21591bc2214f1bbd2149058b2141058921351b9021131b8b210d058020ff1b7c20fb1b7220ef057d20ed057c20e71b6820e31b4f20c5057620c31b4520b9057320b1057220ab1b3120a11b1d20891b13207d1b0e2077056720691aff2065056620631afa205f056320511aeb204d1ae62047055e2033055d202d1acd2029055c20271ac3201d055a201b1ab920111aaa1fff1aa01ff305521feb1a961fe71a911fe1054e1fd3054a1fbb05491fb505481faf1a5f1fa505451f9d1a551f9905441f9705431f9105411f851a3c1f7b1a371f75053c1f671a191f511a141f4b05371f491a051f3919ec1f1b19e21f0f052d1f0d052b1f0119d31efd19ce1ef705281eef05261ee305251edd05221ecb19a61ec705211ec519a11ec1199c1ebb051d1ead051b1ea105191e9505181e8f05171e8905131e71195b1e6d19421e4f050d1e4d193d1e4919331e3d05081e2f19241e2b191f1e2505041e1719101e1305021e0b19061e0719011e0104ff1df918f71df504fb1de104fa1ddb18de1dd718cf1dc504f41db718c01db318b61da704f11da504f01d9f04ef1d9918a71d95189d1d8904ec1d8718931d7d04ea1d7b04e91d7518891d7104e71d6904e61d6304e51d5d18701d5304e21d4b18611d4104e01d3f04df1d3918571d3518481d2304db1d2104da1d1b04d71d0918251cf918201cf318111ce117fd1cc917ee1cb704c91cb517df1ca504c61ca317d51c9917cb1c8d04c21c8b17c11c8104be1c7304b91c5504b81c4f17941c4b178f1c4504b51c3d17801c33177b1c2d04b21c2b17761c2704af1c1904ae1c13175d1c09174e1bf704a81bef17351bd904a41bd704a31bd104a11bc504a01bbf049c1ba717031b9d16f91b9104961b8316ea1b7f16e01b7304921b6b04911b65048f1b5916c71b5516c21b4f048c1b47048b1b41048a1b3b16ae1b3716a91b3104881b2f169f1b2504861b2304811b0504801aff167c1afb047e1af316681ae3165e1ad704791ad504781acf04771ac916451ab904731ab1163b1aad04721aab16361aa7046e1a93161d1a89046c1a8716131a7d046a1a7b16041a6b04671a6904631a5115eb1a4d04601a3f15d71a3515d21a2f045d1a2d15c81a23045b1a2115be1a1715b91a1115af1a0504561a03045519fd159b19ed158c19db158219cf044c19c7044919b5156919b1156419ab044719a9044619a315551999044419971550199315411981043f1979043a195b1519195104371949150f1945150019330433193114ec191b14e7191514d318fd042918f514c418eb14bf18e514ba18df14b518d9042418d7042318d114a618c714a118c1041f18b9041e18b3041d18ad041c18a71483189d041a189b0418188f146f1885146a187f0415187d04141877041318711456186714471855040d184d143d184914381843040a183b142e1837040918350405181d1410181314061807040017ff13f717f503fe17f313ed17e903fb17e103f917d513d417cb03f717c913ca17bf13c517b913c017b303f117a503f0179f13ac179b13a7179503ed178d03ea177b138e177703e6176303e5175d1361174103de173303dc17271348172303d8170f03d71709132516f903d416f7131b16ed03d216eb03d116e5131116e1130c16db03cf16d903ce16d3130216cf12f816c312f316bd03c916b503c816af03c716a912da169f03c4169712d0169312b7167512b2166f03bd166d12ad166903b9165503b8164f128f164503b5163d128516391280163303b11625126c161b03af16191267161503ae16131262160f125d160903ac1607124e15f703a415d7122b15cd03a115c5122115c1121c15bb121715b5039a159b11fe159711f915910398158f0396158311ea157f0395157d0392156b11d61567039115650390155f11bd154911b81543038b154111b3153d11ae153711a4152b03871529119f1525119a151f03841517038315110382150b03811505037c14e7116814e3037914d5115414cb037514bd037414b7037314b1113114a10370149f036f1499036d148d03691475110914710368146f1104146b10f5145910eb144d0361144510dc143b035e143310d2142f035b1421035a141b10aa13ff10a513f910a013f3109b13ed035213eb035013df034f13d9108713d5107813c3034a13bb034813af105a139f0345139d10501393034313910342138b1046138710411381103c137b033d136d102d1369033c13671023135d101e13570338134f03371349100f134503361343033413370ffb132d0ff61327032f1319032d130d032c13070fd312fd0fba12df032312d10fab12cd0fa112c1032012bf031f12b90f9712b5031e12b30f9212af0f7e12970318128f0315127d0f6512790f601273031312710310125f030e1253030c1247030b12410f2e12370f2912310f24122b03071229030612230f1a121f0305121d0f0b120d0efc11fb0ef711f50ef211ef02fc11e70ede11d70ed911d10ecf11c502f611c302f211ab0eb611a702f111a50eb111a10eac119b02ed118d0e98118302eb118102e8116f02e7116902e611630e7a115f0e7511590e66114702e1114502df113902dd112d02dc112702d911150e34110b0e2f110502d510fd0e2010f302d310f10e1610e70dfd10c902cb10c102ca10bb0de910b102c810af0ddf10a502c610a302c5109d0dd0109302c310910dc6108702c110850dbc107b02bf107902be10730dad10690d9910510d8a103f02b5103d0d85103902b2102b02b110250d71102102b0101f0d62100f0d5810030d530ffd02aa0ffb02a80fef02a70fe90d350fd90d300fd302a30fd10d1c0fbb0d170fb5029e0fb3029d0fad029c0fa70d080fa3029b0fa102990f950cea0f7f02920f6b0cd60f670ccc0f5b028f0f59028e0f530cc20f4f028d0f4d028c0f470cb80f430ca90f3102870f290c9f0f2502840f170c8b0f0d02820f0b0c860f07027f0ef90c720eef027d0eed027a0edb02790ed50c590ed102760ec30c450eb902740eb702730eb10c2c0e9b0c270e950c220e8f026c0e870c130e7d02690e750c090e710c040e6b02650e5d0bf50e5902640e5702620e4b0bdc0e3b0bd70e350bd20e2f025c0e27025b0e210bc30e1d0bbe0e1702570e090baa0dff02550dfd0ba00df30b960de702510de50b8c0ddb0b870dd5024e0dd3024d0dcd0b7d0dc9024c0dc70b730dbd0b6e0db70b640dab02460da30b4b0d8d02420d8b0b460d8702410d850b410d81023f0d790b2d0d6902390d5502380d4f0b0a0d3f02350d3d0afb0d2d02320d2b0af10d2102300d1f022e0d130ae20d0f0ad80d03022b0d01022a0cfb0ace0cf70ac90cf10ac40ceb0abf0ce502260ce30aa60cc70a9c0cbb021f0cb90a970cb5021e0cb30a830c9d02190c950a790c9102170c8902160c8302140c770a600c730a5b0c6d0a510c6102100c5f0a4c0c5b020b0c410a290c3102080c2f0a1f0c2502030c1102020c0b0a060c0709fc0bfb09f70bf509ed0be901fb0be109e30bdd01f80bcf09d40bcb01f60bc309c50bb901f40bb709ac0b9b01ef0b9901ee0b9301ed0b8d099d0b8901ea0b7b01e80b6f097f0b6501e50b5d01e40b5701e30b5109660b4701e00b3f01dd0b2d094d0b2909480b2301da0b1b01d90b1509390b1101d60b0309200af301d30af1091b0aed09160ae701d10ae501cf0ad909020acf01cb0ac108f30abd01c90ab508e40aab01c70aa908da0a9f08d50a9901c40a9708d00a9301c20a8b01c10a8508c10a8101c00a7f08bc0a7b08b70a7508b20a6f01bc0a6708a80a6301bb0a61089e0a5701b70a4901b50a3d08850a3901b30a3108710a2101b00a1f01ae0a13085309fd084e09f701a909f501a809ef084409eb01a609e3083509d9082609c7019d09ad080d09a9080809a3019a099b0198098f0197098907ef098501940977019309710192096b0190095f018f095907c7095507c2094f018d094d07bd094907b80943018909350188092f07a4092b079f0925018609230185091d0786090701810905017f08f9077708f5077208ef076d08e9017b08e1076308dd017a08db075408cb017608c3074a08bf017508bd073b08ad017108a50170089f072c089b07180883070908710167086906fa085f0165085d06f5085906f008530163085106e108410160083f015e083306cd0829015c082706c80823015b0821015908150158080f06af0805015407f7069b07ed015207eb069107e1068c07db014e07d3068207cf014d07cd067d07c9067807c3014a07bb014907b5065a079f0145079d064b078d0142078b013f0779013e0773013d076d013b0761061e075701390755061907510138074f0614074b060f07450134073705f607270130071f012e071305dd070905d306fd012a06fb05ce06f705c906f105ba06df05b506d905b006d305ab06cd012106c5059c06bb011f06b9011d06ad058806a3011b06a10583069d056f068501160683056a067f0565067901110665054c065b05470655010e0653010d064d053d0649010c0647010b06410533063d0108062f0524062b01060623051a061f0104061701030611050b060d0506060704fc05fb00fe05f300fc05e700fa05db00f905d504d905d100f805cf04d405cb00f705c904ca05bf04c005b304bb05ad00f205ab04b605a700f0059f00ef059904a7059500ee059304a2058f00eb0581048e0577047f056500e5055d00e4055700e305510452052f044d052900dc052700da051b043e051700d90515043905110434050b00d7050900d60503042a04ff00d504fd00d204eb041104e1040704d5040204cf00cd04cd00cc04c700cb04c103f304bd03e904b100c704a900c604a300c5049d03d0049300c2048b03c1048100c0047f03ad046903a8046303a3045d00b9045500b8044f00b70449038f044500b60443038a043f037b042d0376042700b10425036c041b00af04190362040f035d040900ac0407035303fd00aa03fb00a903f5034903f1033f03e5033a03df00a403d700a303d100a203cb032603c7009f03b9009e03b3009d03ad030d03a9009b03a102fe03970098038f02f4038b0094037702e003730093037102db036d0090035f02cc035b008f035902c70355008c034702b3033d008a033b02ae03370089033502a4032b008703290085031d029003130081030502810301007f02f9027702f5027202ef007c02e7026802e3026302dd025e02d7007802cf024f02c5007502bd024002b3007202ab007102a5023102a102270295006e0293006d028d006c028702180283006b0281020e02770204026b0067026901ff026501fa025f01f5025900640257006302510062024b01e1024101dc023b005f0239005e0233005d022d01c8022301c3021d01b4020b00570209005501fd005401f701a001f3005201eb019601e7005001df004e01d3018201cf004d01cd017d01c9004b01c1004a01bb016e01b7016901b1004801af015f01a5004601a30155019900430191014b018d004101850040017f013c017b013701750132016f003c0167003b01610123015d003a015b011901510114014b0035013d0105013900340137010001330031012500ec011b002f011900e7011500e2010f002d010d002c0107002b0101002a00fb00c900f1002800ef002700e900bf00e5002600e300ba00df00b000d300a600c7002100c500a100c1002000bf009700b5001e00b3001d00ad001c00a7008800a30083009d007e0097001900950074008b0017008900160083006a007f00130071005b006d0012006b005600670011006500510061000f0059000e00530042004f003d0049000c0047003800430033003d000a003b000900350008002f0024002b00070029001f0025001a001f0005001d000400170010001300030011000b000d0002000b0006000700010005 >>> (32*i)) % 4294967296)
set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
theorem val10000 : correct ds10000 10000 := by
  apply supply (by decide) (by decide +kernel) (by decide +kernel)

def ds14000 : List ℕ := (List.range 1650).map (fun i => (0x2d9236af091d36ad0918368f2d74368b2d5b366d0912366b2d513661090f3659090e36532d42364f090d364d090a363b2d2e3637090936352d29363109063623090336112d063607090136052cf235ef08fc35e72ce335dd08f935d508f635c32cca35bf08f535bd08f435b72cb135a12cac359b08ef35992ca2358f08ed358d08eb35812c93357d08ea357b2c8e35772c89357108e8356f2c7f356508e335512c6135412c5c353b08de353308dd352d2c43351d2c3e351708d735092c2a34ff08d334f12c1134e108ce34d32bfd34c908ca34bb08c834af2bdf34a508c5349d08c4349708c3349108c2348b2bc1348108bd346d2bad34692ba834632b9e345708b934552b8f344508b434372b6c341b08af341908ae34132b62340f08ab34012b5333fd2b4933f12b4433eb2b3033d308a233cb2b2133c1089f33b9089d33ad2b0833a3089b33a1089633832aea337f2ae533792ae033730892336b2ad633670890335f2acc335b088c3347088b3341088933350888332f2aa4332b2a9f33252a863307087f32f9087e32f3087d32ed2a6d32e92a5932d1087832cf2a5432cb087732c9087432b72a4032b32a3b32ad2a3632a70870329f086f3299086d328d086a327b2a0e3277086932750868326f2a04326b086632630865325d29f5325929d7323529cd322929c3321d29be3217085932150857320929aa31ff085431f7299b31ed298c31db298731d5084c31c7297831c3296931b1084731a9295a319f29553199084331910840317f083e3173083d316d083c3167083b31612923315d2914314b290f3145083631432905313928fb312d28f6312728f13121082f311928dd310928d8310328d330fd082a30fb082830ef28bf30e528ba30df082430d7082330d1082230cb28a630c7082030bf081f30b9288d30a9288830a30819309528793091286f30850815307d286530790813307128563067284c305b080f305928473055080a303b282e30370807302908063023280b300d2801300107ff2ff927f72ff507fd2fed07fc2fe727e32fdd07fa2fdb27d92fd107f82fcf07f62fc327c02fb307f22fab07f12fa527982f8307eb2f8127932f7d07e92f7507e82f6f07e42f5707e32f51276b2f4d07e22f4b07e12f4527612f41274d2f2907dc2f2727392f1127342f0b07d72f09272f2f0507d22eeb27162ee707ce2ed307cd2ecd26f82ec307cb2ec126ee2eb726e92eb126df2ea507c62ea307c52e9d07c42e9726d02e9307c12e8507c02e7f07bf2e7926b22e6f07ba2e5b269e2e57268a2e3f26852e3907b42e3726802e33267b2e2d07b12e2507b02e1f07af2e1907ad2e0d07ac2e0726582e0307ab2e01263a2ddf26302dd326262dc707a12dc526172db5079e2db3260d2da9079b2da126032d9d07972d8907932d7107912d6525d12d61078d2d4d25bd2d4925b82d43078a2d3b259a2d1f07852d1d25862d0707802cff25722cef256d2ce925682ce3077b2ce1077a2cdb07782ccf25542ccb07742cb725402cb3253b2cad07702c9f076e2c93076c2c87076b2c81250e2c7707672c6924f52c5907642c5724e12c41075f2c3924d72c3524d22c2f24c82c2324be2c1707582c0f07572c0907552bfd24a52bf924a02bf307522beb24962be7074d2bcd24732bbd07472ba9245f2ba507462ba324552b9907442b97244b2b8d243c2b7b24322b6f073d2b6d242d2b6907392b5507382b4f24142b4b240a2b3f07352b3d24002b3307332b3123f62b27072e2b13072a2afb23c92af123c42aeb07262ae307252add23ab2acd07212ac5239c2abb071f2ab923832a9d237e2a9723742a8b07172a8907162a8323602a73235b2a6d07122a6b07112a6507102a5f23472a5523422a4f07082a2f231f2a2507052a1d23102a1323012a0106fe29f306fd29ed22ed29e922e829e322de29d706f929d506f629c322ca29bf06f229ab22b629a722b129a122ac299b22a2298f06ec29872298298306e9297506e8296f06e72969227f296506e5295d2266294706e0293f2248292306db292122392911222f290506d6290306d428f7221b28ed06d028df220c28db06cf28d9220728d506cb28c121f328bd06ca28bb21da289f06c4289721c1288121b7287506bc286706bb286121a3285d06ba285b2199285106b72849218a283f06b5283d06b328312171282106b0281f216c281b06ae281306ad280d06ac28072158280306a827ef06a627e306a327d106a127c5212127c1069f27b9069e27b3211227af069c27a72103279d069a279b0699279520ea277f0694277720e0277320db276d0692276b0690275f20c72755068e2753068d274d20ae2737068927352095271906842717207726f5207226ef206326dd067926d5205426cb067726c9067626c3204026b3203b26ad0670269f202c269b2022268f20182683066b2681066a267b0668266f066726691fff26651ff526591ff026530662264b0660263f1fdc263b1fd726351fcd2629065c2627065926150658260f1fb4260b1faf26051fa525f9065425f71f9125e1064f25d91f8225cf064d25cd1f7325bd1f6925b11f6425ab1f5a259f0645259d064425971f5025931f4b258d1f412581063e25730638254f1f14254b063625430635253d063325311ef62527062f2519062e2513062c2507062b2501062a24fb1ece24f7062924f51eba24df062524dd1eb524d9062424d71eab24cd062224cb062124c51e9c24bb1e9724b51e9224af061b24a1061a249b1e6f24851e6a247f0615247d1e6524790612246b1e5624670610245f060d244d1e382443060b24411e33243d060724291e152419060424170602240b0601240505ff23f905fe23f31df223ef1de823e31de323dd05f923d505f723c91dcf23c51dca23bf05f323b11dbb23ad1db623a71da723951da2238f1d9823831d84236b05e623631d7523591d70235305e3235105e123451d57233505de23331d52232f1d4d232905dc23271d34230b05d7230905d6230305d422f71d1b22ed05d122e51d1122e11d0c22db1cf322bd1cee22b705c622a31cda229f05c5229d05c322911cc6228705c1228505c0227f1cb7227505be227305bc22671ca8226305b8224f1c94224b1c85223905b3223105b2222b05b122251c7122211c6c221b1c62220f1c5d22091c58220305aa21fb05a921f51c4921f105a721e91c3f21e505a521dd05a421d71c2621c71c2121c11c1721b5059e21b31c1221af059b21a11bfe2197059921951bef21850595217d1be021730590215f1bcc215b058f21591bc2214f1bbd2149058b2141058921351b9021131b8b210d058020ff1b7c20fb1b7220ef057d20ed057c20e71b6820e31b4f20c5057620c31b4520b9057320b1057220ab1b3120a11b1d20891b13207d1b0e2077056720691aff2065056620631afa205f056320511aeb204d1ae62047055e2033055d202d1acd2029055c20271ac3201d055a201b1ab920111aaa1fff1aa01ff305521feb1a961fe71a911fe1054e1fd3054a1fbb05491fb505481faf1a5f1fa505451f9d1a551f9905441f9705431f9105411f851a3c1f7b1a371f75053c1f671a191f511a141f4b05371f491a051f3919ec1f1b19e21f0f052d1f0d052b1f0119d31efd19ce1ef705281eef05261ee305251edd05221ecb19a61ec705211ec519a11ec1199c1ebb051d1ead051b1ea105191e9505181e8f05171e8905131e71195b1e6d19421e4f050d1e4d193d1e4919331e3d05081e2f19241e2b191f1e2505041e1719101e1305021e0b19061e0719011e0104ff1df918f71df504fb1de104fa1ddb18de1dd718cf1dc504f41db718c01db318b61da704f11da504f01d9f04ef1d9918a71d95189d1d8904ec1d8718931d7d04ea1d7b04e91d7518891d7104e71d6904e61d6304e51d5d18701d5304e21d4b18611d4104e01d3f04df1d3918571d3518481d2304db1d2104da1d1b04d71d0918251cf918201cf318111ce117fd1cc917ee1cb704c91cb517df1ca504c61ca317d51c9917cb1c8d04c21c8b17c11c8104be1c7304b91c5504b81c4f17941c4b178f1c4504b51c3d17801c33177b1c2d04b21c2b17761c2704af1c1904ae1c13175d1c09174e1bf704a81bef17351bd904a41bd704a31bd104a11bc504a01bbf049c1ba717031b9d16f91b9104961b8316ea1b7f16e01b7304921b6b04911b65048f1b5916c71b5516c21b4f048c1b47048b1b41048a1b3b16ae1b3716a91b3104881b2f169f1b2504861b2304811b0504801aff167c1afb047e1af316681ae3165e1ad704791ad504781acf04771ac916451ab904731ab1163b1aad04721aab16361aa7046e1a93161d1a89046c1a8716131a7d046a1a7b16041a6b04671a6904631a5115eb1a4d04601a3f15d71a3515d21a2f045d1a2d15c81a23045b1a2115be1a1715b91a1115af1a0504561a03045519fd159b19ed158c19db158219cf044c19c7044919b5156919b1156419ab044719a9044619a315551999044419971550199315411981043f1979043a195b1519195104371949150f1945150019330433193114ec191b14e7191514d318fd042918f514c418eb14bf18e514ba18df14b518d9042418d7042318d114a618c714a118c1041f18b9041e18b3041d18ad041c18a71483189d041a189b0418188f146f1885146a187f0415187d04141877041318711456186714471855040d184d143d184914381843040a183b142e1837040918350405181d1410181314061807040017ff13f717f503fe17f313ed17e903fb17e103f917d513d417cb03f717c913ca17bf13c517b913c017b303f117a503f0179f13ac179b13a7179503ed178d03ea177b138e177703e6176303e5175d1361174103de173303dc17271348172303d8170f03d71709132516f903d416f7131b16ed03d216eb03d116e5131116e1130c16db03cf16d903ce16d3130216cf12f816c312f316bd03c916b503c816af03c716a912da169f03c4169712d0169312b7167512b2166f03bd166d12ad166903b9165503b8164f128f164503b5163d128516391280163303b11625126c161b03af16191267161503ae16131262160f125d160903ac1607124e15f703a415d7122b15cd03a115c5122115c1121c15bb121715b5039a159b11fe159711f915910398158f0396158311ea157f0395157d0392156b11d61567039115650390155f11bd154911b81543038b154111b3153d11ae153711a4152b03871529119f1525119a151f03841517038315110382150b03811505037c14e7116814e3037914d5115414cb037514bd037414b7037314b1113114a10370149f036f1499036d148d03691475110914710368146f1104146b10f5145910eb144d0361144510dc143b035e143310d2142f035b1421035a141b10aa13ff10a513f910a013f3109b13ed035213eb035013df034f13d9108713d5107813c3034a13bb034813af105a139f0345139d10501393034313910342138b1046138710411381103c137b033d136d102d1369033c13671023135d101e13570338134f03371349100f134503361343033413370ffb132d0ff61327032f1319032d130d032c13070fd312fd0fba12df032312d10fab12cd0fa112c1032012bf031f12b90f9712b5031e12b30f9212af0f7e12970318128f0315127d0f6512790f601273031312710310125f030e1253030c1247030b12410f2e12370f2912310f24122b03071229030612230f1a121f0305121d0f0b120d0efc11fb0ef711f50ef211ef02fc11e70ede11d70ed911d10ecf11c502f611c302f211ab0eb611a702f111a50eb111a10eac119b02ed118d0e98118302eb118102e8116f02e7116902e611630e7a115f0e7511590e66114702e1114502df113902dd112d02dc112702d911150e34110b0e2f110502d510fd0e2010f302d310f10e1610e70dfd10c902cb10c102ca10bb0de910b102c810af0ddf10a502c610a302c5109d0dd0109302c310910dc6108702c110850dbc107b02bf107902be10730dad10690d9910510d8a103f02b5103d0d85103902b2102b02b110250d71102102b0101f0d62100f0d5810030d530ffd02aa0ffb02a80fef02a70fe90d350fd90d300fd302a30fd10d1c0fbb0d170fb5029e0fb3029d0fad029c0fa70d080fa3029b0fa102990f950cea0f7f02920f6b0cd60f670ccc0f5b028f0f59028e0f530cc20f4f028d0f4d028c0f470cb80f430ca90f3102870f290c9f0f2502840f170c8b0f0d02820f0b0c860f07027f0ef90c720eef027d0eed027a0edb02790ed50c590ed102760ec30c450eb902740eb702730eb10c2c0e9b0c270e950c220e8f026c0e870c130e7d02690e750c090e710c040e6b02650e5d0bf50e5902640e5702620e4b0bdc0e3b0bd70e350bd20e2f025c0e27025b0e210bc30e1d0bbe0e1702570e090baa0dff02550dfd0ba00df30b960de702510de50b8c0ddb0b870dd5024e0dd3024d0dcd0b7d0dc9024c0dc70b730dbd0b6e0db70b640dab02460da30b4b0d8d02420d8b0b460d8702410d850b410d81023f0d790b2d0d6902390d5502380d4f0b0a0d3f02350d3d0afb0d2d02320d2b0af10d2102300d1f022e0d130ae20d0f0ad80d03022b0d01022a0cfb0ace0cf70ac90cf10ac40ceb0abf0ce502260ce30aa60cc70a9c0cbb021f0cb90a970cb5021e0cb30a830c9d02190c950a790c9102170c8902160c8302140c770a600c730a5b0c6d0a510c6102100c5f0a4c0c5b020b0c410a290c3102080c2f0a1f0c2502030c1102020c0b0a060c0709fc0bfb09f70bf509ed0be901fb0be109e30bdd01f80bcf09d40bcb01f60bc309c50bb901f40bb709ac0b9b01ef0b9901ee0b9301ed0b8d099d0b8901ea0b7b01e80b6f097f0b6501e50b5d01e40b5701e30b5109660b4701e00b3f01dd0b2d094d0b2909480b2301da0b1b01d90b1509390b1101d60b0309200af301d30af1091b0aed09160ae701d10ae501cf0ad909020acf01cb0ac108f30abd01c90ab508e40aab01c70aa908da0a9f08d50a9901c40a9708d00a9301c20a8b01c10a8508c10a8101c00a7f08bc0a7b08b70a7508b20a6f01bc0a6708a80a6301bb0a61089e0a5701b70a4901b50a3d08850a3901b30a3108710a2101b00a1f01ae0a13085309fd084e09f701a909f501a809ef084409eb01a609e3083509d9082609c7019d09ad080d09a9080809a3019a099b0198098f0197098907ef098501940977019309710192096b0190095f018f095907c7095507c2094f018d094d07bd094907b80943018909350188092f07a4092b079f0925018609230185091d0786090701810905017f08f9077708f5077208ef076d08e9017b08e1076308dd017a08db075408cb017608c3074a08bf017508bd073b08ad017108a50170089f072c089b07180883070908710167086906fa085f0165085d06f5085906f008530163085106e108410160083f015e083306cd0829015c082706c80823015b0821015908150158080f06af0805015407f7069b07ed015207eb069107e1068c07db014e07d3068207cf014d07cd067d07c9067807c3014a07bb014907b5065a079f0145079d064b078d0142078b013f0779013e0773013d076d013b0761061e075701390755061907510138074f0614074b060f07450134073705f607270130071f012e071305dd070905d306fd012a06fb05ce06f705c906f105ba06df05b506d905b006d305ab06cd012106c5059c06bb011f06b9011d06ad058806a3011b06a10583069d056f068501160683056a067f0565067901110665054c065b05470655010e0653010d064d053d0649010c0647010b06410533063d0108062f0524062b01060623051a061f0104061701030611050b060d0506060704fc05fb00fe05f300fc05e700fa05db00f905d504d905d100f805cf04d405cb00f705c904ca05bf04c005b304bb05ad00f205ab04b605a700f0059f00ef059904a7059500ee059304a2058f00eb0581048e0577047f056500e5055d00e4055700e305510452052f044d052900dc052700da051b043e051700d90515043905110434050b00d7050900d60503042a04ff00d504fd00d204eb041104e1040704d5040204cf00cd04cd00cc04c700cb04c103f304bd03e904b100c704a900c604a300c5049d03d0049300c2048b03c1048100c0047f03ad046903a8046303a3045d00b9045500b8044f00b70449038f044500b60443038a043f037b042d0376042700b10425036c041b00af04190362040f035d040900ac0407035303fd00aa03fb00a903f5034903f1033f03e5033a03df00a403d700a303d100a203cb032603c7009f03b9009e03b3009d03ad030d03a9009b03a102fe03970098038f02f4038b0094037702e003730093037102db036d0090035f02cc035b008f035902c70355008c034702b3033d008a033b02ae03370089033502a4032b008703290085031d029003130081030502810301007f02f9027702f5027202ef007c02e7026802e3026302dd025e02d7007802cf024f02c5007502bd024002b3007202ab007102a5023102a102270295006e0293006d028d006c028702180283006b0281020e02770204026b0067026901ff026501fa025f01f5025900640257006302510062024b01e1024101dc023b005f0239005e0233005d022d01c8022301c3021d01b4020b00570209005501fd005401f701a001f3005201eb019601e7005001df004e01d3018201cf004d01cd017d01c9004b01c1004a01bb016e01b7016901b1004801af015f01a5004601a30155019900430191014b018d004101850040017f013c017b013701750132016f003c0167003b01610123015d003a015b011901510114014b0035013d0105013900340137010001330031012500ec011b002f011900e7011500e2010f002d010d002c0107002b0101002a00fb00c900f1002800ef002700e900bf00e5002600e300ba00df00b000d300a600c7002100c500a100c1002000bf009700b5001e00b3001d00ad001c00a7008800a30083009d007e0097001900950074008b0017008900160083006a007f00130071005b006d0012006b005600670011006500510061000f0059000e00530042004f003d0049000c0047003800430033003d000a003b000900350008002f0024002b00070029001f0025001a001f0005001d000400170010001300030011000b000d0002000b0006000700010005 >>> (32*i)) % 4294967296)
set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
theorem val14000 : correct ds14000 14000 := by
  apply supply (by decide) (by decide +kernel) (by decide +kernel)

def ds17000 : List ℕ := (List.range 1958).map (fun i => (0x37514261374c425b374742550b0e4253373842430b08422f0b0742290b064223371a421f37154219370642070b0142050aff41f90afe41f336f241ef0afc41e736d441cb36ca41bf0af541bd0af441b70af241ab0aee41930aea417b368e41773684416b367f4165367541590ae0413f365c413b365741350ade41330adb41210ad94115363941113634410b0ad74109362540f90ad440f70ad240eb0ad040df360c40db35f340bd35ee40b735e940b10ac740a90ac640a30ac3409135c640870abd406d0abc40670abb406135a3405d358f40450ab64043358a403f0ab340310ab2402b0ab1402535714021356c401b35533ffd35493ff135443feb0aa73fe90aa53fdd35303fd3352b3fcd0aa03fbf0a9d3fad34f93f9134f43f8b0a953f7d34e53f7934d63f670a913f650a903f5f0a8f3f590a8b3f4134b33f3d0a8a3f3b34ae3f37348b3f0d0a823f0b0a803eff34723eef0a7c3ee70a7b3ee10a7a3edb345e3ed70a773ec9344f3ec50a763ec3344a3ebf0a753ebd34453eb934313ea10a6c3e870a6b3e81340e3e7733ff3e650a663e630a643e5733e13e410a5e3e3333d23e2f33cd3e2933c83e2333c33e1d33b93e110a583e0f0a573e0933af3e0533a03df333823dcf337d3dc90a4b3dc10a4a3dbb0a493db50a483daf33643dab0a453d9d0a443d970a433d910a413d85333c3d7b0a3f3d7933373d750a3e3d7333323d6f0a363d43330a3d3f0a343d3733003d3332fb3d2d32f13d210a303d1f32ec3d1b0a2f3d190a2d3d0d32d83d0332ce3cf732c93cf132ba3cdf0a253cdd0a233cd132a63cc70a203cbf32973cb50a1c3ca7327e3c970a173c89326f3c850a133c710a123c6b0a113c65324c3c5b0a0e3c5332423c4f32383c430a093c350a073c29321a3c1f0a043c170a033c11320b3c0d32013c010a003bff31f73bf531e83be309fb3be131de3bd731d93bd131d43bcb09f63bc331c53bb909f43bb731bb3bad31b63ba709f13ba509f03b9f31ac3b9b319d3b8909eb3b8109ea3b7b31893b71317a3b5f31753b5931703b5309e13b4509df3b3909dd3b2d31483b2309db3b2109da3b1b31393b1109d63b0309d53afd31203af309d23aeb09d13ae531113ae131073ad509cd3acd30ee3ab709c73aa930df3aa530c63a8709bf3a7909bd3a6d09bc3a6730a83a6309ba3a5b30993a5130943a4b09b33a3109b23a2b30763a2709b03a1f30673a1509ae3a1330583a0309aa39fb09a839ef304439eb303f39e509a539dd302b39cd09a039bf301c39bb099e39b3301239af099c39a7099b39a1099a399b099939952ff939912ff4398b099639830995397d2fe539790992396b2fcc395b098d394d098b39412fb3393d0988392f098739292f9f3925098639230985391d2f813901098038ff2f6838e3097b38e12f6338dd2f5e38d7097938d5097838cf097738c92f4f38c5097438b72f3638a7096f38992f22388f2f13387d2f0938710968386f2eff38652efa385f096438572ef038530962384b2ee638472ee138412ed73835095e3833095b38212eb4380b2eaf3805095437f72ea037f3095337f1095037df2e8737d52e7d37c92e6437ab094737a9094637a32e4b378d0940377f2e373775093b37612e23375d0938374f093737492e0f37452e0a373f2dec371b092c37072dd83703092b37012dce36f7092736e9092636e3092336d12dab36cd2d9c36bb091f36b92d9236af091d36ad0918368f2d74368b2d5b366d0912366b2d513661090f3659090e36532d42364f090d364d090a363b2d2e3637090936352d29363109063623090336112d063607090136052cf235ef08fc35e72ce335dd08f935d508f635c32cca35bf08f535bd08f435b72cb135a12cac359b08ef35992ca2358f08ed358d08eb35812c93357d08ea357b2c8e35772c89357108e8356f2c7f356508e335512c6135412c5c353b08de353308dd352d2c43351d2c3e351708d735092c2a34ff08d334f12c1134e108ce34d32bfd34c908ca34bb08c834af2bdf34a508c5349d08c4349708c3349108c2348b2bc1348108bd346d2bad34692ba834632b9e345708b934552b8f344508b434372b6c341b08af341908ae34132b62340f08ab34012b5333fd2b4933f12b4433eb2b3033d308a233cb2b2133c1089f33b9089d33ad2b0833a3089b33a1089633832aea337f2ae533792ae033730892336b2ad633670890335f2acc335b088c3347088b3341088933350888332f2aa4332b2a9f33252a863307087f32f9087e32f3087d32ed2a6d32e92a5932d1087832cf2a5432cb087732c9087432b72a4032b32a3b32ad2a3632a70870329f086f3299086d328d086a327b2a0e3277086932750868326f2a04326b086632630865325d29f5325929d7323529cd322929c3321d29be3217085932150857320929aa31ff085431f7299b31ed298c31db298731d5084c31c7297831c3296931b1084731a9295a319f29553199084331910840317f083e3173083d316d083c3167083b31612923315d2914314b290f3145083631432905313928fb312d28f6312728f13121082f311928dd310928d8310328d330fd082a30fb082830ef28bf30e528ba30df082430d7082330d1082230cb28a630c7082030bf081f30b9288d30a9288830a30819309528793091286f30850815307d286530790813307128563067284c305b080f305928473055080a303b282e30370807302908063023280b300d2801300107ff2ff927f72ff507fd2fed07fc2fe727e32fdd07fa2fdb27d92fd107f82fcf07f62fc327c02fb307f22fab07f12fa527982f8307eb2f8127932f7d07e92f7507e82f6f07e42f5707e32f51276b2f4d07e22f4b07e12f4527612f41274d2f2907dc2f2727392f1127342f0b07d72f09272f2f0507d22eeb27162ee707ce2ed307cd2ecd26f82ec307cb2ec126ee2eb726e92eb126df2ea507c62ea307c52e9d07c42e9726d02e9307c12e8507c02e7f07bf2e7926b22e6f07ba2e5b269e2e57268a2e3f26852e3907b42e3726802e33267b2e2d07b12e2507b02e1f07af2e1907ad2e0d07ac2e0726582e0307ab2e01263a2ddf26302dd326262dc707a12dc526172db5079e2db3260d2da9079b2da126032d9d07972d8907932d7107912d6525d12d61078d2d4d25bd2d4925b82d43078a2d3b259a2d1f07852d1d25862d0707802cff25722cef256d2ce925682ce3077b2ce1077a2cdb07782ccf25542ccb07742cb725402cb3253b2cad07702c9f076e2c93076c2c87076b2c81250e2c7707672c6924f52c5907642c5724e12c41075f2c3924d72c3524d22c2f24c82c2324be2c1707582c0f07572c0907552bfd24a52bf924a02bf307522beb24962be7074d2bcd24732bbd07472ba9245f2ba507462ba324552b9907442b97244b2b8d243c2b7b24322b6f073d2b6d242d2b6907392b5507382b4f24142b4b240a2b3f07352b3d24002b3307332b3123f62b27072e2b13072a2afb23c92af123c42aeb07262ae307252add23ab2acd07212ac5239c2abb071f2ab923832a9d237e2a9723742a8b07172a8907162a8323602a73235b2a6d07122a6b07112a6507102a5f23472a5523422a4f07082a2f231f2a2507052a1d23102a1323012a0106fe29f306fd29ed22ed29e922e829e322de29d706f929d506f629c322ca29bf06f229ab22b629a722b129a122ac299b22a2298f06ec29872298298306e9297506e8296f06e72969227f296506e5295d2266294706e0293f2248292306db292122392911222f290506d6290306d428f7221b28ed06d028df220c28db06cf28d9220728d506cb28c121f328bd06ca28bb21da289f06c4289721c1288121b7287506bc286706bb286121a3285d06ba285b2199285106b72849218a283f06b5283d06b328312171282106b0281f216c281b06ae281306ad280d06ac28072158280306a827ef06a627e306a327d106a127c5212127c1069f27b9069e27b3211227af069c27a72103279d069a279b0699279520ea277f0694277720e0277320db276d0692276b0690275f20c72755068e2753068d274d20ae2737068927352095271906842717207726f5207226ef206326dd067926d5205426cb067726c9067626c3204026b3203b26ad0670269f202c269b2022268f20182683066b2681066a267b0668266f066726691fff26651ff526591ff026530662264b0660263f1fdc263b1fd726351fcd2629065c2627065926150658260f1fb4260b1faf26051fa525f9065425f71f9125e1064f25d91f8225cf064d25cd1f7325bd1f6925b11f6425ab1f5a259f0645259d064425971f5025931f4b258d1f412581063e25730638254f1f14254b063625430635253d063325311ef62527062f2519062e2513062c2507062b2501062a24fb1ece24f7062924f51eba24df062524dd1eb524d9062424d71eab24cd062224cb062124c51e9c24bb1e9724b51e9224af061b24a1061a249b1e6f24851e6a247f0615247d1e6524790612246b1e5624670610245f060d244d1e382443060b24411e33243d060724291e152419060424170602240b0601240505ff23f905fe23f31df223ef1de823e31de323dd05f923d505f723c91dcf23c51dca23bf05f323b11dbb23ad1db623a71da723951da2238f1d9823831d84236b05e623631d7523591d70235305e3235105e123451d57233505de23331d52232f1d4d232905dc23271d34230b05d7230905d6230305d422f71d1b22ed05d122e51d1122e11d0c22db1cf322bd1cee22b705c622a31cda229f05c5229d05c322911cc6228705c1228505c0227f1cb7227505be227305bc22671ca8226305b8224f1c94224b1c85223905b3223105b2222b05b122251c7122211c6c221b1c62220f1c5d22091c58220305aa21fb05a921f51c4921f105a721e91c3f21e505a521dd05a421d71c2621c71c2121c11c1721b5059e21b31c1221af059b21a11bfe2197059921951bef21850595217d1be021730590215f1bcc215b058f21591bc2214f1bbd2149058b2141058921351b9021131b8b210d058020ff1b7c20fb1b7220ef057d20ed057c20e71b6820e31b4f20c5057620c31b4520b9057320b1057220ab1b3120a11b1d20891b13207d1b0e2077056720691aff2065056620631afa205f056320511aeb204d1ae62047055e2033055d202d1acd2029055c20271ac3201d055a201b1ab920111aaa1fff1aa01ff305521feb1a961fe71a911fe1054e1fd3054a1fbb05491fb505481faf1a5f1fa505451f9d1a551f9905441f9705431f9105411f851a3c1f7b1a371f75053c1f671a191f511a141f4b05371f491a051f3919ec1f1b19e21f0f052d1f0d052b1f0119d31efd19ce1ef705281eef05261ee305251edd05221ecb19a61ec705211ec519a11ec1199c1ebb051d1ead051b1ea105191e9505181e8f05171e8905131e71195b1e6d19421e4f050d1e4d193d1e4919331e3d05081e2f19241e2b191f1e2505041e1719101e1305021e0b19061e0719011e0104ff1df918f71df504fb1de104fa1ddb18de1dd718cf1dc504f41db718c01db318b61da704f11da504f01d9f04ef1d9918a71d95189d1d8904ec1d8718931d7d04ea1d7b04e91d7518891d7104e71d6904e61d6304e51d5d18701d5304e21d4b18611d4104e01d3f04df1d3918571d3518481d2304db1d2104da1d1b04d71d0918251cf918201cf318111ce117fd1cc917ee1cb704c91cb517df1ca504c61ca317d51c9917cb1c8d04c21c8b17c11c8104be1c7304b91c5504b81c4f17941c4b178f1c4504b51c3d17801c33177b1c2d04b21c2b17761c2704af1c1904ae1c13175d1c09174e1bf704a81bef17351bd904a41bd704a31bd104a11bc504a01bbf049c1ba717031b9d16f91b9104961b8316ea1b7f16e01b7304921b6b04911b65048f1b5916c71b5516c21b4f048c1b47048b1b41048a1b3b16ae1b3716a91b3104881b2f169f1b2504861b2304811b0504801aff167c1afb047e1af316681ae3165e1ad704791ad504781acf04771ac916451ab904731ab1163b1aad04721aab16361aa7046e1a93161d1a89046c1a8716131a7d046a1a7b16041a6b04671a6904631a5115eb1a4d04601a3f15d71a3515d21a2f045d1a2d15c81a23045b1a2115be1a1715b91a1115af1a0504561a03045519fd159b19ed158c19db158219cf044c19c7044919b5156919b1156419ab044719a9044619a315551999044419971550199315411981043f1979043a195b1519195104371949150f1945150019330433193114ec191b14e7191514d318fd042918f514c418eb14bf18e514ba18df14b518d9042418d7042318d114a618c714a118c1041f18b9041e18b3041d18ad041c18a71483189d041a189b0418188f146f1885146a187f0415187d04141877041318711456186714471855040d184d143d184914381843040a183b142e1837040918350405181d1410181314061807040017ff13f717f503fe17f313ed17e903fb17e103f917d513d417cb03f717c913ca17bf13c517b913c017b303f117a503f0179f13ac179b13a7179503ed178d03ea177b138e177703e6176303e5175d1361174103de173303dc17271348172303d8170f03d71709132516f903d416f7131b16ed03d216eb03d116e5131116e1130c16db03cf16d903ce16d3130216cf12f816c312f316bd03c916b503c816af03c716a912da169f03c4169712d0169312b7167512b2166f03bd166d12ad166903b9165503b8164f128f164503b5163d128516391280163303b11625126c161b03af16191267161503ae16131262160f125d160903ac1607124e15f703a415d7122b15cd03a115c5122115c1121c15bb121715b5039a159b11fe159711f915910398158f0396158311ea157f0395157d0392156b11d61567039115650390155f11bd154911b81543038b154111b3153d11ae153711a4152b03871529119f1525119a151f03841517038315110382150b03811505037c14e7116814e3037914d5115414cb037514bd037414b7037314b1113114a10370149f036f1499036d148d03691475110914710368146f1104146b10f5145910eb144d0361144510dc143b035e143310d2142f035b1421035a141b10aa13ff10a513f910a013f3109b13ed035213eb035013df034f13d9108713d5107813c3034a13bb034813af105a139f0345139d10501393034313910342138b1046138710411381103c137b033d136d102d1369033c13671023135d101e13570338134f03371349100f134503361343033413370ffb132d0ff61327032f1319032d130d032c13070fd312fd0fba12df032312d10fab12cd0fa112c1032012bf031f12b90f9712b5031e12b30f9212af0f7e12970318128f0315127d0f6512790f601273031312710310125f030e1253030c1247030b12410f2e12370f2912310f24122b03071229030612230f1a121f0305121d0f0b120d0efc11fb0ef711f50ef211ef02fc11e70ede11d70ed911d10ecf11c502f611c302f211ab0eb611a702f111a50eb111a10eac119b02ed118d0e98118302eb118102e8116f02e7116902e611630e7a115f0e7511590e66114702e1114502df113902dd112d02dc112702d911150e34110b0e2f110502d510fd0e2010f302d310f10e1610e70dfd10c902cb10c102ca10bb0de910b102c810af0ddf10a502c610a302c5109d0dd0109302c310910dc6108702c110850dbc107b02bf107902be10730dad10690d9910510d8a103f02b5103d0d85103902b2102b02b110250d71102102b0101f0d62100f0d5810030d530ffd02aa0ffb02a80fef02a70fe90d350fd90d300fd302a30fd10d1c0fbb0d170fb5029e0fb3029d0fad029c0fa70d080fa3029b0fa102990f950cea0f7f02920f6b0cd60f670ccc0f5b028f0f59028e0f530cc20f4f028d0f4d028c0f470cb80f430ca90f3102870f290c9f0f2502840f170c8b0f0d02820f0b0c860f07027f0ef90c720eef027d0eed027a0edb02790ed50c590ed102760ec30c450eb902740eb702730eb10c2c0e9b0c270e950c220e8f026c0e870c130e7d02690e750c090e710c040e6b02650e5d0bf50e5902640e5702620e4b0bdc0e3b0bd70e350bd20e2f025c0e27025b0e210bc30e1d0bbe0e1702570e090baa0dff02550dfd0ba00df30b960de702510de50b8c0ddb0b870dd5024e0dd3024d0dcd0b7d0dc9024c0dc70b730dbd0b6e0db70b640dab02460da30b4b0d8d02420d8b0b460d8702410d850b410d81023f0d790b2d0d6902390d5502380d4f0b0a0d3f02350d3d0afb0d2d02320d2b0af10d2102300d1f022e0d130ae20d0f0ad80d03022b0d01022a0cfb0ace0cf70ac90cf10ac40ceb0abf0ce502260ce30aa60cc70a9c0cbb021f0cb90a970cb5021e0cb30a830c9d02190c950a790c9102170c8902160c8302140c770a600c730a5b0c6d0a510c6102100c5f0a4c0c5b020b0c410a290c3102080c2f0a1f0c2502030c1102020c0b0a060c0709fc0bfb09f70bf509ed0be901fb0be109e30bdd01f80bcf09d40bcb01f60bc309c50bb901f40bb709ac0b9b01ef0b9901ee0b9301ed0b8d099d0b8901ea0b7b01e80b6f097f0b6501e50b5d01e40b5701e30b5109660b4701e00b3f01dd0b2d094d0b2909480b2301da0b1b01d90b1509390b1101d60b0309200af301d30af1091b0aed09160ae701d10ae501cf0ad909020acf01cb0ac108f30abd01c90ab508e40aab01c70aa908da0a9f08d50a9901c40a9708d00a9301c20a8b01c10a8508c10a8101c00a7f08bc0a7b08b70a7508b20a6f01bc0a6708a80a6301bb0a61089e0a5701b70a4901b50a3d08850a3901b30a3108710a2101b00a1f01ae0a13085309fd084e09f701a909f501a809ef084409eb01a609e3083509d9082609c7019d09ad080d09a9080809a3019a099b0198098f0197098907ef098501940977019309710192096b0190095f018f095907c7095507c2094f018d094d07bd094907b80943018909350188092f07a4092b079f0925018609230185091d0786090701810905017f08f9077708f5077208ef076d08e9017b08e1076308dd017a08db075408cb017608c3074a08bf017508bd073b08ad017108a50170089f072c089b07180883070908710167086906fa085f0165085d06f5085906f008530163085106e108410160083f015e083306cd0829015c082706c80823015b0821015908150158080f06af0805015407f7069b07ed015207eb069107e1068c07db014e07d3068207cf014d07cd067d07c9067807c3014a07bb014907b5065a079f0145079d064b078d0142078b013f0779013e0773013d076d013b0761061e075701390755061907510138074f0614074b060f07450134073705f607270130071f012e071305dd070905d306fd012a06fb05ce06f705c906f105ba06df05b506d905b006d305ab06cd012106c5059c06bb011f06b9011d06ad058806a3011b06a10583069d056f068501160683056a067f0565067901110665054c065b05470655010e0653010d064d053d0649010c0647010b06410533063d0108062f0524062b01060623051a061f0104061701030611050b060d0506060704fc05fb00fe05f300fc05e700fa05db00f905d504d905d100f805cf04d405cb00f705c904ca05bf04c005b304bb05ad00f205ab04b605a700f0059f00ef059904a7059500ee059304a2058f00eb0581048e0577047f056500e5055d00e4055700e305510452052f044d052900dc052700da051b043e051700d90515043905110434050b00d7050900d60503042a04ff00d504fd00d204eb041104e1040704d5040204cf00cd04cd00cc04c700cb04c103f304bd03e904b100c704a900c604a300c5049d03d0049300c2048b03c1048100c0047f03ad046903a8046303a3045d00b9045500b8044f00b70449038f044500b60443038a043f037b042d0376042700b10425036c041b00af04190362040f035d040900ac0407035303fd00aa03fb00a903f5034903f1033f03e5033a03df00a403d700a303d100a203cb032603c7009f03b9009e03b3009d03ad030d03a9009b03a102fe03970098038f02f4038b0094037702e003730093037102db036d0090035f02cc035b008f035902c70355008c034702b3033d008a033b02ae03370089033502a4032b008703290085031d029003130081030502810301007f02f9027702f5027202ef007c02e7026802e3026302dd025e02d7007802cf024f02c5007502bd024002b3007202ab007102a5023102a102270295006e0293006d028d006c028702180283006b0281020e02770204026b0067026901ff026501fa025f01f5025900640257006302510062024b01e1024101dc023b005f0239005e0233005d022d01c8022301c3021d01b4020b00570209005501fd005401f701a001f3005201eb019601e7005001df004e01d3018201cf004d01cd017d01c9004b01c1004a01bb016e01b7016901b1004801af015f01a5004601a30155019900430191014b018d004101850040017f013c017b013701750132016f003c0167003b01610123015d003a015b011901510114014b0035013d0105013900340137010001330031012500ec011b002f011900e7011500e2010f002d010d002c0107002b0101002a00fb00c900f1002800ef002700e900bf00e5002600e300ba00df00b000d300a600c7002100c500a100c1002000bf009700b5001e00b3001d00ad001c00a7008800a30083009d007e0097001900950074008b0017008900160083006a007f00130071005b006d0012006b005600670011006500510061000f0059000e00530042004f003d0049000c0047003800430033003d000a003b000900350008002f0024002b00070029001f0025001a001f0005001d000400170010001300030011000b000d0002000b0006000700010005 >>> (32*i)) % 4294967296)
set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
theorem val17000 : correct ds17000 17000 := by
  apply supply (by decide) (by decide +kernel) (by decide +kernel)

def ds20002 : List ℕ := (List.range 2260).map (fun i => (0xd054e1d41154e190d044e170d024e0b0d014e0540fc4dfb0cff4df90cfd4ded0cfb4de140de4dd70cf84dcf0cf74dc940c04db30cf34db140ac4d9b40a74d950ced4d8d40984d830ceb4d8140844d6b407f4d6540754d590ce34d5140614d410cde4d3340524d2f404d4d290cdc4d270cda4d1b0cd84d0f402f4d050cd54cfd40204cf30cd34cf140164ce740114ce10ccd4ccd3fd54c993fd04c933fcb4c8d0cc04c7f0cbf4c790cbe4c730cbc4c670cbb4c613f9e4c570cb94c553f944c4b3f804c333f7b4c2d3f714c213f6c4c1b3f674c153f624c0f0cad4c0d0cac4c070cab4c013f4e4bf73f494bf10ca74be93f3f4be50ca64be33f3a4bdf0ca54bdd3f354bd90ca24bcb0ca04bbf3f1c4bbb3f174bb50c9e4bb30c9d4bad3eef4b850c944b773edb4b6d0c914b650c8f4b593ebd4b493eb84b430c8a4b3b3ea94b313e9f4b253e9a4b1f3e904b133e8b4b0d0c824b0b3e864b073e724aef0c7d4aed0c7a4adb0c794ad53e4f4ac50c764ac30c734ab13e224a8f3e1d4a890c6c4a870c6b4a813e134a7d3e044a6b0c654a5d0c644a570c614a453de14a410c5f4a393dc84a233dc34a1d0c584a0f0c564a033d9649e70c5149e53d9149e10c5049df0c4e49d30c4949b53d6449ab0c4449970c3e49730c3d496d3d2d49693d2849630c3949553d0f49450c35493d0c3449370c32492b0c30491f0c2f49190c2d490d3cd849033cce48f70c2848ef3cbf48e53cab48cd0c1f48b90c1b48a10c1a489b3c7e48973c6548793c5b486d0c12486b3c4c485b0c0f48593c4748550c0c48473c33483d3c2948310c05481d3c1548193c1048130c02480b3c0648073c0148013bfc47fb0bfd47ed0bfb47e13be347dd3bd447cb0bf647c33bca47bf0bf347b10bf147a50bef47993b9d47890bec47873b9847833b93477d3b8947710be8476f0be5475d0be347513b6b474d0be2474b0bdf47393b5747353b52472f3b4d47293b4847233b3e47170bd8470f3b2f47053b2546f90bd146e50bd046df3b0746d50bce46d33b0246cf3afd46c90bcc46c73ae946b10bc746a90bc5469d3acb468d0bc2468b3ac146810bc0467f3abc467b0bbf46793aa3465d3a8f46450bb646430bb5463d3a8546393a8046333a7646270bb146250bae46133a5d46093a5846030bab46013a4e45f70ba945f50ba845ef0ba645e33a3545d93a2645c73a1c45bb3a1245af0b9d45ad3a0845a30b98458f39ea457f0b95457d0b94457739d1456139c745550b8e455339bd45490b8b454139a9453139a4452b399045130b8345110b814505397c44fb0b7f44f90b7a44db395e44d70b7744c9394a44bf0b7544bd393b44ad0b7244ab0b7144a5393144a13922448f391844830b68446f38ff446538f5445938f044530b6344510b62444b0b6144450b60443f38dc443b38cd442938c8442338be441738b4440b0b57440938a543f90b5343f1389b43ed0b5243eb389643e7389143e1388243cf0b4c43c7387343bd0b4943b50b4843af0b4743a9385f43a538504393384b438d0b42438b382d4369381e43570b38434f380543390b3443373800433337f643270b3143250b30431f37e2430f0b2c430737c942f10b2642e30b2542dd37b042d30b2242cb0b2142c5379742b53783429d377e4297377942910b174289376f42850b1642830b15427d3760427337514261374c425b374742550b0e4253373842430b08422f0b0742290b064223371a421f37154219370642070b0142050aff41f90afe41f336f241ef0afc41e736d441cb36ca41bf0af541bd0af441b70af241ab0aee41930aea417b368e41773684416b367f4165367541590ae0413f365c413b365741350ade41330adb41210ad94115363941113634410b0ad74109362540f90ad440f70ad240eb0ad040df360c40db35f340bd35ee40b735e940b10ac740a90ac640a30ac3409135c640870abd406d0abc40670abb406135a3405d358f40450ab64043358a403f0ab340310ab2402b0ab1402535714021356c401b35533ffd35493ff135443feb0aa73fe90aa53fdd35303fd3352b3fcd0aa03fbf0a9d3fad34f93f9134f43f8b0a953f7d34e53f7934d63f670a913f650a903f5f0a8f3f590a8b3f4134b33f3d0a8a3f3b34ae3f37348b3f0d0a823f0b0a803eff34723eef0a7c3ee70a7b3ee10a7a3edb345e3ed70a773ec9344f3ec50a763ec3344a3ebf0a753ebd34453eb934313ea10a6c3e870a6b3e81340e3e7733ff3e650a663e630a643e5733e13e410a5e3e3333d23e2f33cd3e2933c83e2333c33e1d33b93e110a583e0f0a573e0933af3e0533a03df333823dcf337d3dc90a4b3dc10a4a3dbb0a493db50a483daf33643dab0a453d9d0a443d970a433d910a413d85333c3d7b0a3f3d7933373d750a3e3d7333323d6f0a363d43330a3d3f0a343d3733003d3332fb3d2d32f13d210a303d1f32ec3d1b0a2f3d190a2d3d0d32d83d0332ce3cf732c93cf132ba3cdf0a253cdd0a233cd132a63cc70a203cbf32973cb50a1c3ca7327e3c970a173c89326f3c850a133c710a123c6b0a113c65324c3c5b0a0e3c5332423c4f32383c430a093c350a073c29321a3c1f0a043c170a033c11320b3c0d32013c010a003bff31f73bf531e83be309fb3be131de3bd731d93bd131d43bcb09f63bc331c53bb909f43bb731bb3bad31b63ba709f13ba509f03b9f31ac3b9b319d3b8909eb3b8109ea3b7b31893b71317a3b5f31753b5931703b5309e13b4509df3b3909dd3b2d31483b2309db3b2109da3b1b31393b1109d63b0309d53afd31203af309d23aeb09d13ae531113ae131073ad509cd3acd30ee3ab709c73aa930df3aa530c63a8709bf3a7909bd3a6d09bc3a6730a83a6309ba3a5b30993a5130943a4b09b33a3109b23a2b30763a2709b03a1f30673a1509ae3a1330583a0309aa39fb09a839ef304439eb303f39e509a539dd302b39cd09a039bf301c39bb099e39b3301239af099c39a7099b39a1099a399b099939952ff939912ff4398b099639830995397d2fe539790992396b2fcc395b098d394d098b39412fb3393d0988392f098739292f9f3925098639230985391d2f813901098038ff2f6838e3097b38e12f6338dd2f5e38d7097938d5097838cf097738c92f4f38c5097438b72f3638a7096f38992f22388f2f13387d2f0938710968386f2eff38652efa385f096438572ef038530962384b2ee638472ee138412ed73835095e3833095b38212eb4380b2eaf3805095437f72ea037f3095337f1095037df2e8737d52e7d37c92e6437ab094737a9094637a32e4b378d0940377f2e373775093b37612e23375d0938374f093737492e0f37452e0a373f2dec371b092c37072dd83703092b37012dce36f7092736e9092636e3092336d12dab36cd2d9c36bb091f36b92d9236af091d36ad0918368f2d74368b2d5b366d0912366b2d513661090f3659090e36532d42364f090d364d090a363b2d2e3637090936352d29363109063623090336112d063607090136052cf235ef08fc35e72ce335dd08f935d508f635c32cca35bf08f535bd08f435b72cb135a12cac359b08ef35992ca2358f08ed358d08eb35812c93357d08ea357b2c8e35772c89357108e8356f2c7f356508e335512c6135412c5c353b08de353308dd352d2c43351d2c3e351708d735092c2a34ff08d334f12c1134e108ce34d32bfd34c908ca34bb08c834af2bdf34a508c5349d08c4349708c3349108c2348b2bc1348108bd346d2bad34692ba834632b9e345708b934552b8f344508b434372b6c341b08af341908ae34132b62340f08ab34012b5333fd2b4933f12b4433eb2b3033d308a233cb2b2133c1089f33b9089d33ad2b0833a3089b33a1089633832aea337f2ae533792ae033730892336b2ad633670890335f2acc335b088c3347088b3341088933350888332f2aa4332b2a9f33252a863307087f32f9087e32f3087d32ed2a6d32e92a5932d1087832cf2a5432cb087732c9087432b72a4032b32a3b32ad2a3632a70870329f086f3299086d328d086a327b2a0e3277086932750868326f2a04326b086632630865325d29f5325929d7323529cd322929c3321d29be3217085932150857320929aa31ff085431f7299b31ed298c31db298731d5084c31c7297831c3296931b1084731a9295a319f29553199084331910840317f083e3173083d316d083c3167083b31612923315d2914314b290f3145083631432905313928fb312d28f6312728f13121082f311928dd310928d8310328d330fd082a30fb082830ef28bf30e528ba30df082430d7082330d1082230cb28a630c7082030bf081f30b9288d30a9288830a30819309528793091286f30850815307d286530790813307128563067284c305b080f305928473055080a303b282e30370807302908063023280b300d2801300107ff2ff927f72ff507fd2fed07fc2fe727e32fdd07fa2fdb27d92fd107f82fcf07f62fc327c02fb307f22fab07f12fa527982f8307eb2f8127932f7d07e92f7507e82f6f07e42f5707e32f51276b2f4d07e22f4b07e12f4527612f41274d2f2907dc2f2727392f1127342f0b07d72f09272f2f0507d22eeb27162ee707ce2ed307cd2ecd26f82ec307cb2ec126ee2eb726e92eb126df2ea507c62ea307c52e9d07c42e9726d02e9307c12e8507c02e7f07bf2e7926b22e6f07ba2e5b269e2e57268a2e3f26852e3907b42e3726802e33267b2e2d07b12e2507b02e1f07af2e1907ad2e0d07ac2e0726582e0307ab2e01263a2ddf26302dd326262dc707a12dc526172db5079e2db3260d2da9079b2da126032d9d07972d8907932d7107912d6525d12d61078d2d4d25bd2d4925b82d43078a2d3b259a2d1f07852d1d25862d0707802cff25722cef256d2ce925682ce3077b2ce1077a2cdb07782ccf25542ccb07742cb725402cb3253b2cad07702c9f076e2c93076c2c87076b2c81250e2c7707672c6924f52c5907642c5724e12c41075f2c3924d72c3524d22c2f24c82c2324be2c1707582c0f07572c0907552bfd24a52bf924a02bf307522beb24962be7074d2bcd24732bbd07472ba9245f2ba507462ba324552b9907442b97244b2b8d243c2b7b24322b6f073d2b6d242d2b6907392b5507382b4f24142b4b240a2b3f07352b3d24002b3307332b3123f62b27072e2b13072a2afb23c92af123c42aeb07262ae307252add23ab2acd07212ac5239c2abb071f2ab923832a9d237e2a9723742a8b07172a8907162a8323602a73235b2a6d07122a6b07112a6507102a5f23472a5523422a4f07082a2f231f2a2507052a1d23102a1323012a0106fe29f306fd29ed22ed29e922e829e322de29d706f929d506f629c322ca29bf06f229ab22b629a722b129a122ac299b22a2298f06ec29872298298306e9297506e8296f06e72969227f296506e5295d2266294706e0293f2248292306db292122392911222f290506d6290306d428f7221b28ed06d028df220c28db06cf28d9220728d506cb28c121f328bd06ca28bb21da289f06c4289721c1288121b7287506bc286706bb286121a3285d06ba285b2199285106b72849218a283f06b5283d06b328312171282106b0281f216c281b06ae281306ad280d06ac28072158280306a827ef06a627e306a327d106a127c5212127c1069f27b9069e27b3211227af069c27a72103279d069a279b0699279520ea277f0694277720e0277320db276d0692276b0690275f20c72755068e2753068d274d20ae2737068927352095271906842717207726f5207226ef206326dd067926d5205426cb067726c9067626c3204026b3203b26ad0670269f202c269b2022268f20182683066b2681066a267b0668266f066726691fff26651ff526591ff026530662264b0660263f1fdc263b1fd726351fcd2629065c2627065926150658260f1fb4260b1faf26051fa525f9065425f71f9125e1064f25d91f8225cf064d25cd1f7325bd1f6925b11f6425ab1f5a259f0645259d064425971f5025931f4b258d1f412581063e25730638254f1f14254b063625430635253d063325311ef62527062f2519062e2513062c2507062b2501062a24fb1ece24f7062924f51eba24df062524dd1eb524d9062424d71eab24cd062224cb062124c51e9c24bb1e9724b51e9224af061b24a1061a249b1e6f24851e6a247f0615247d1e6524790612246b1e5624670610245f060d244d1e382443060b24411e33243d060724291e152419060424170602240b0601240505ff23f905fe23f31df223ef1de823e31de323dd05f923d505f723c91dcf23c51dca23bf05f323b11dbb23ad1db623a71da723951da2238f1d9823831d84236b05e623631d7523591d70235305e3235105e123451d57233505de23331d52232f1d4d232905dc23271d34230b05d7230905d6230305d422f71d1b22ed05d122e51d1122e11d0c22db1cf322bd1cee22b705c622a31cda229f05c5229d05c322911cc6228705c1228505c0227f1cb7227505be227305bc22671ca8226305b8224f1c94224b1c85223905b3223105b2222b05b122251c7122211c6c221b1c62220f1c5d22091c58220305aa21fb05a921f51c4921f105a721e91c3f21e505a521dd05a421d71c2621c71c2121c11c1721b5059e21b31c1221af059b21a11bfe2197059921951bef21850595217d1be021730590215f1bcc215b058f21591bc2214f1bbd2149058b2141058921351b9021131b8b210d058020ff1b7c20fb1b7220ef057d20ed057c20e71b6820e31b4f20c5057620c31b4520b9057320b1057220ab1b3120a11b1d20891b13207d1b0e2077056720691aff2065056620631afa205f056320511aeb204d1ae62047055e2033055d202d1acd2029055c20271ac3201d055a201b1ab920111aaa1fff1aa01ff305521feb1a961fe71a911fe1054e1fd3054a1fbb05491fb505481faf1a5f1fa505451f9d1a551f9905441f9705431f9105411f851a3c1f7b1a371f75053c1f671a191f511a141f4b05371f491a051f3919ec1f1b19e21f0f052d1f0d052b1f0119d31efd19ce1ef705281eef05261ee305251edd05221ecb19a61ec705211ec519a11ec1199c1ebb051d1ead051b1ea105191e9505181e8f05171e8905131e71195b1e6d19421e4f050d1e4d193d1e4919331e3d05081e2f19241e2b191f1e2505041e1719101e1305021e0b19061e0719011e0104ff1df918f71df504fb1de104fa1ddb18de1dd718cf1dc504f41db718c01db318b61da704f11da504f01d9f04ef1d9918a71d95189d1d8904ec1d8718931d7d04ea1d7b04e91d7518891d7104e71d6904e61d6304e51d5d18701d5304e21d4b18611d4104e01d3f04df1d3918571d3518481d2304db1d2104da1d1b04d71d0918251cf918201cf318111ce117fd1cc917ee1cb704c91cb517df1ca504c61ca317d51c9917cb1c8d04c21c8b17c11c8104be1c7304b91c5504b81c4f17941c4b178f1c4504b51c3d17801c33177b1c2d04b21c2b17761c2704af1c1904ae1c13175d1c09174e1bf704a81bef17351bd904a41bd704a31bd104a11bc504a01bbf049c1ba717031b9d16f91b9104961b8316ea1b7f16e01b7304921b6b04911b65048f1b5916c71b5516c21b4f048c1b47048b1b41048a1b3b16ae1b3716a91b3104881b2f169f1b2504861b2304811b0504801aff167c1afb047e1af316681ae3165e1ad704791ad504781acf04771ac916451ab904731ab1163b1aad04721aab16361aa7046e1a93161d1a89046c1a8716131a7d046a1a7b16041a6b04671a6904631a5115eb1a4d04601a3f15d71a3515d21a2f045d1a2d15c81a23045b1a2115be1a1715b91a1115af1a0504561a03045519fd159b19ed158c19db158219cf044c19c7044919b5156919b1156419ab044719a9044619a315551999044419971550199315411981043f1979043a195b1519195104371949150f1945150019330433193114ec191b14e7191514d318fd042918f514c418eb14bf18e514ba18df14b518d9042418d7042318d114a618c714a118c1041f18b9041e18b3041d18ad041c18a71483189d041a189b0418188f146f1885146a187f0415187d04141877041318711456186714471855040d184d143d184914381843040a183b142e1837040918350405181d1410181314061807040017ff13f717f503fe17f313ed17e903fb17e103f917d513d417cb03f717c913ca17bf13c517b913c017b303f117a503f0179f13ac179b13a7179503ed178d03ea177b138e177703e6176303e5175d1361174103de173303dc17271348172303d8170f03d71709132516f903d416f7131b16ed03d216eb03d116e5131116e1130c16db03cf16d903ce16d3130216cf12f816c312f316bd03c916b503c816af03c716a912da169f03c4169712d0169312b7167512b2166f03bd166d12ad166903b9165503b8164f128f164503b5163d128516391280163303b11625126c161b03af16191267161503ae16131262160f125d160903ac1607124e15f703a415d7122b15cd03a115c5122115c1121c15bb121715b5039a159b11fe159711f915910398158f0396158311ea157f0395157d0392156b11d61567039115650390155f11bd154911b81543038b154111b3153d11ae153711a4152b03871529119f1525119a151f03841517038315110382150b03811505037c14e7116814e3037914d5115414cb037514bd037414b7037314b1113114a10370149f036f1499036d148d03691475110914710368146f1104146b10f5145910eb144d0361144510dc143b035e143310d2142f035b1421035a141b10aa13ff10a513f910a013f3109b13ed035213eb035013df034f13d9108713d5107813c3034a13bb034813af105a139f0345139d10501393034313910342138b1046138710411381103c137b033d136d102d1369033c13671023135d101e13570338134f03371349100f134503361343033413370ffb132d0ff61327032f1319032d130d032c13070fd312fd0fba12df032312d10fab12cd0fa112c1032012bf031f12b90f9712b5031e12b30f9212af0f7e12970318128f0315127d0f6512790f601273031312710310125f030e1253030c1247030b12410f2e12370f2912310f24122b03071229030612230f1a121f0305121d0f0b120d0efc11fb0ef711f50ef211ef02fc11e70ede11d70ed911d10ecf11c502f611c302f211ab0eb611a702f111a50eb111a10eac119b02ed118d0e98118302eb118102e8116f02e7116902e611630e7a115f0e7511590e66114702e1114502df113902dd112d02dc112702d911150e34110b0e2f110502d510fd0e2010f302d310f10e1610e70dfd10c902cb10c102ca10bb0de910b102c810af0ddf10a502c610a302c5109d0dd0109302c310910dc6108702c110850dbc107b02bf107902be10730dad10690d9910510d8a103f02b5103d0d85103902b2102b02b110250d71102102b0101f0d62100f0d5810030d530ffd02aa0ffb02a80fef02a70fe90d350fd90d300fd302a30fd10d1c0fbb0d170fb5029e0fb3029d0fad029c0fa70d080fa3029b0fa102990f950cea0f7f02920f6b0cd60f670ccc0f5b028f0f59028e0f530cc20f4f028d0f4d028c0f470cb80f430ca90f3102870f290c9f0f2502840f170c8b0f0d02820f0b0c860f07027f0ef90c720eef027d0eed027a0edb02790ed50c590ed102760ec30c450eb902740eb702730eb10c2c0e9b0c270e950c220e8f026c0e870c130e7d02690e750c090e710c040e6b02650e5d0bf50e5902640e5702620e4b0bdc0e3b0bd70e350bd20e2f025c0e27025b0e210bc30e1d0bbe0e1702570e090baa0dff02550dfd0ba00df30b960de702510de50b8c0ddb0b870dd5024e0dd3024d0dcd0b7d0dc9024c0dc70b730dbd0b6e0db70b640dab02460da30b4b0d8d02420d8b0b460d8702410d850b410d81023f0d790b2d0d6902390d5502380d4f0b0a0d3f02350d3d0afb0d2d02320d2b0af10d2102300d1f022e0d130ae20d0f0ad80d03022b0d01022a0cfb0ace0cf70ac90cf10ac40ceb0abf0ce502260ce30aa60cc70a9c0cbb021f0cb90a970cb5021e0cb30a830c9d02190c950a790c9102170c8902160c8302140c770a600c730a5b0c6d0a510c6102100c5f0a4c0c5b020b0c410a290c3102080c2f0a1f0c2502030c1102020c0b0a060c0709fc0bfb09f70bf509ed0be901fb0be109e30bdd01f80bcf09d40bcb01f60bc309c50bb901f40bb709ac0b9b01ef0b9901ee0b9301ed0b8d099d0b8901ea0b7b01e80b6f097f0b6501e50b5d01e40b5701e30b5109660b4701e00b3f01dd0b2d094d0b2909480b2301da0b1b01d90b1509390b1101d60b0309200af301d30af1091b0aed09160ae701d10ae501cf0ad909020acf01cb0ac108f30abd01c90ab508e40aab01c70aa908da0a9f08d50a9901c40a9708d00a9301c20a8b01c10a8508c10a8101c00a7f08bc0a7b08b70a7508b20a6f01bc0a6708a80a6301bb0a61089e0a5701b70a4901b50a3d08850a3901b30a3108710a2101b00a1f01ae0a13085309fd084e09f701a909f501a809ef084409eb01a609e3083509d9082609c7019d09ad080d09a9080809a3019a099b0198098f0197098907ef098501940977019309710192096b0190095f018f095907c7095507c2094f018d094d07bd094907b80943018909350188092f07a4092b079f0925018609230185091d0786090701810905017f08f9077708f5077208ef076d08e9017b08e1076308dd017a08db075408cb017608c3074a08bf017508bd073b08ad017108a50170089f072c089b07180883070908710167086906fa085f0165085d06f5085906f008530163085106e108410160083f015e083306cd0829015c082706c80823015b0821015908150158080f06af0805015407f7069b07ed015207eb069107e1068c07db014e07d3068207cf014d07cd067d07c9067807c3014a07bb014907b5065a079f0145079d064b078d0142078b013f0779013e0773013d076d013b0761061e075701390755061907510138074f0614074b060f07450134073705f607270130071f012e071305dd070905d306fd012a06fb05ce06f705c906f105ba06df05b506d905b006d305ab06cd012106c5059c06bb011f06b9011d06ad058806a3011b06a10583069d056f068501160683056a067f0565067901110665054c065b05470655010e0653010d064d053d0649010c0647010b06410533063d0108062f0524062b01060623051a061f0104061701030611050b060d0506060704fc05fb00fe05f300fc05e700fa05db00f905d504d905d100f805cf04d405cb00f705c904ca05bf04c005b304bb05ad00f205ab04b605a700f0059f00ef059904a7059500ee059304a2058f00eb0581048e0577047f056500e5055d00e4055700e305510452052f044d052900dc052700da051b043e051700d90515043905110434050b00d7050900d60503042a04ff00d504fd00d204eb041104e1040704d5040204cf00cd04cd00cc04c700cb04c103f304bd03e904b100c704a900c604a300c5049d03d0049300c2048b03c1048100c0047f03ad046903a8046303a3045d00b9045500b8044f00b70449038f044500b60443038a043f037b042d0376042700b10425036c041b00af04190362040f035d040900ac0407035303fd00aa03fb00a903f5034903f1033f03e5033a03df00a403d700a303d100a203cb032603c7009f03b9009e03b3009d03ad030d03a9009b03a102fe03970098038f02f4038b0094037702e003730093037102db036d0090035f02cc035b008f035902c70355008c034702b3033d008a033b02ae03370089033502a4032b008703290085031d029003130081030502810301007f02f9027702f5027202ef007c02e7026802e3026302dd025e02d7007802cf024f02c5007502bd024002b3007202ab007102a5023102a102270295006e0293006d028d006c028702180283006b0281020e02770204026b0067026901ff026501fa025f01f5025900640257006302510062024b01e1024101dc023b005f0239005e0233005d022d01c8022301c3021d01b4020b00570209005501fd005401f701a001f3005201eb019601e7005001df004e01d3018201cf004d01cd017d01c9004b01c1004a01bb016e01b7016901b1004801af015f01a5004601a30155019900430191014b018d004101850040017f013c017b013701750132016f003c0167003b01610123015d003a015b011901510114014b0035013d0105013900340137010001330031012500ec011b002f011900e7011500e2010f002d010d002c0107002b0101002a00fb00c900f1002800ef002700e900bf00e5002600e300ba00df00b000d300a600c7002100c500a100c1002000bf009700b5001e00b3001d00ad001c00a7008800a30083009d007e0097001900950074008b0017008900160083006a007f00130071005b006d0012006b005600670011006500510061000f0059000e00530042004f003d0049000c0047003800430033003d000a003b000900350008002f0024002b00070029001f0025001a001f0005001d000400170010001300030011000b000d0002000b0006000700010005 >>> (32*i)) % 4294967296)
set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
theorem val20002 : correct ds20002 20002 := by
  apply supply (by decide) (by decide +kernel) (by decide +kernel)

-- Check each window while elaborating its certificate. Scheduling all the
-- sieve proofs asynchronously can keep many large bit masks live at once.
structure GapCertificate (ps : List ℕ) (a W : ℕ) : Type where
  checked : gaps ps a W

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block4000 : GapCertificate ds6000 4000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block129000 : GapCertificate ds6000 129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block254000 : GapCertificate ds6000 254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block379000 : GapCertificate ds6000 379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block504000 : GapCertificate ds6000 504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block629000 : GapCertificate ds6000 629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block754000 : GapCertificate ds6000 754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block879000 : GapCertificate ds6000 879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block1004000 : GapCertificate ds6000 1004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block1129000 : GapCertificate ds6000 1129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block1254000 : GapCertificate ds6000 1254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block1379000 : GapCertificate ds6000 1379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block1504000 : GapCertificate ds6000 1504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block1629000 : GapCertificate ds6000 1629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block1754000 : GapCertificate ds6000 1754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block1879000 : GapCertificate ds6000 1879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block2004000 : GapCertificate ds6000 2004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block2129000 : GapCertificate ds6000 2129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block2254000 : GapCertificate ds6000 2254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block2379000 : GapCertificate ds6000 2379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block2504000 : GapCertificate ds6000 2504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block2629000 : GapCertificate ds6000 2629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block2754000 : GapCertificate ds6000 2754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block2879000 : GapCertificate ds6000 2879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block3004000 : GapCertificate ds6000 3004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block3129000 : GapCertificate ds6000 3129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block3254000 : GapCertificate ds6000 3254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block3379000 : GapCertificate ds6000 3379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block3504000 : GapCertificate ds6000 3504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block3629000 : GapCertificate ds6000 3629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block3754000 : GapCertificate ds6000 3754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block3879000 : GapCertificate ds6000 3879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block4004000 : GapCertificate ds6000 4004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block4129000 : GapCertificate ds6000 4129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block4254000 : GapCertificate ds6000 4254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block4379000 : GapCertificate ds6000 4379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block4504000 : GapCertificate ds6000 4504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block4629000 : GapCertificate ds6000 4629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block4754000 : GapCertificate ds6000 4754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block4879000 : GapCertificate ds6000 4879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block5004000 : GapCertificate ds6000 5004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block5129000 : GapCertificate ds6000 5129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block5254000 : GapCertificate ds6000 5254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block5379000 : GapCertificate ds6000 5379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block5504000 : GapCertificate ds6000 5504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block5629000 : GapCertificate ds6000 5629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block5754000 : GapCertificate ds6000 5754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block5879000 : GapCertificate ds10000 5879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block6004000 : GapCertificate ds10000 6004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block6129000 : GapCertificate ds10000 6129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block6254000 : GapCertificate ds10000 6254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block6379000 : GapCertificate ds10000 6379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block6504000 : GapCertificate ds10000 6504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block6629000 : GapCertificate ds10000 6629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block6754000 : GapCertificate ds10000 6754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block6879000 : GapCertificate ds10000 6879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block7004000 : GapCertificate ds10000 7004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block7129000 : GapCertificate ds10000 7129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block7254000 : GapCertificate ds10000 7254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block7379000 : GapCertificate ds10000 7379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block7504000 : GapCertificate ds10000 7504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block7629000 : GapCertificate ds10000 7629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block7754000 : GapCertificate ds10000 7754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block7879000 : GapCertificate ds10000 7879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block8004000 : GapCertificate ds10000 8004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block8129000 : GapCertificate ds10000 8129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block8254000 : GapCertificate ds10000 8254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block8379000 : GapCertificate ds10000 8379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block8504000 : GapCertificate ds10000 8504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block8629000 : GapCertificate ds10000 8629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block8754000 : GapCertificate ds10000 8754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block8879000 : GapCertificate ds10000 8879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block9004000 : GapCertificate ds10000 9004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block9129000 : GapCertificate ds10000 9129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block9254000 : GapCertificate ds10000 9254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block9379000 : GapCertificate ds10000 9379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block9504000 : GapCertificate ds10000 9504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block9629000 : GapCertificate ds10000 9629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block9754000 : GapCertificate ds10000 9754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block9879000 : GapCertificate ds10000 9879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block10004000 : GapCertificate ds10000 10004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block10129000 : GapCertificate ds10000 10129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block10254000 : GapCertificate ds10000 10254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block10379000 : GapCertificate ds10000 10379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block10504000 : GapCertificate ds10000 10504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block10629000 : GapCertificate ds10000 10629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block10754000 : GapCertificate ds10000 10754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block10879000 : GapCertificate ds10000 10879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block11004000 : GapCertificate ds10000 11004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block11129000 : GapCertificate ds10000 11129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block11254000 : GapCertificate ds10000 11254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block11379000 : GapCertificate ds10000 11379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block11504000 : GapCertificate ds10000 11504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block11629000 : GapCertificate ds10000 11629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block11754000 : GapCertificate ds10000 11754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block11879000 : GapCertificate ds10000 11879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block12004000 : GapCertificate ds10000 12004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block12129000 : GapCertificate ds10000 12129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block12254000 : GapCertificate ds10000 12254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block12379000 : GapCertificate ds10000 12379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block12504000 : GapCertificate ds10000 12504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block12629000 : GapCertificate ds10000 12629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block12754000 : GapCertificate ds10000 12754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block12879000 : GapCertificate ds10000 12879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block13004000 : GapCertificate ds10000 13004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block13129000 : GapCertificate ds10000 13129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block13254000 : GapCertificate ds10000 13254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block13379000 : GapCertificate ds10000 13379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block13504000 : GapCertificate ds10000 13504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block13629000 : GapCertificate ds10000 13629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block13754000 : GapCertificate ds10000 13754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block13879000 : GapCertificate ds10000 13879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block14004000 : GapCertificate ds10000 14004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block14129000 : GapCertificate ds10000 14129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block14254000 : GapCertificate ds10000 14254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block14379000 : GapCertificate ds10000 14379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block14504000 : GapCertificate ds10000 14504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block14629000 : GapCertificate ds10000 14629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block14754000 : GapCertificate ds10000 14754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block14879000 : GapCertificate ds10000 14879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block15004000 : GapCertificate ds10000 15004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block15129000 : GapCertificate ds10000 15129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block15254000 : GapCertificate ds10000 15254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block15379000 : GapCertificate ds10000 15379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block15504000 : GapCertificate ds10000 15504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block15629000 : GapCertificate ds10000 15629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block15754000 : GapCertificate ds10000 15754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block15879000 : GapCertificate ds10000 15879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block16004000 : GapCertificate ds10000 16004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block16129000 : GapCertificate ds10000 16129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block16254000 : GapCertificate ds10000 16254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block16379000 : GapCertificate ds10000 16379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block16504000 : GapCertificate ds10000 16504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block16629000 : GapCertificate ds14000 16629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block16754000 : GapCertificate ds14000 16754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block16879000 : GapCertificate ds14000 16879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block17004000 : GapCertificate ds14000 17004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block17129000 : GapCertificate ds14000 17129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block17254000 : GapCertificate ds14000 17254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block17379000 : GapCertificate ds14000 17379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block17504000 : GapCertificate ds14000 17504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block17629000 : GapCertificate ds14000 17629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block17754000 : GapCertificate ds14000 17754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block17879000 : GapCertificate ds14000 17879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block18004000 : GapCertificate ds14000 18004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block18129000 : GapCertificate ds14000 18129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block18254000 : GapCertificate ds14000 18254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block18379000 : GapCertificate ds14000 18379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block18504000 : GapCertificate ds14000 18504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block18629000 : GapCertificate ds14000 18629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block18754000 : GapCertificate ds14000 18754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block18879000 : GapCertificate ds14000 18879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block19004000 : GapCertificate ds14000 19004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block19129000 : GapCertificate ds14000 19129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block19254000 : GapCertificate ds14000 19254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block19379000 : GapCertificate ds14000 19379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block19504000 : GapCertificate ds14000 19504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block19629000 : GapCertificate ds14000 19629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block19754000 : GapCertificate ds14000 19754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block19879000 : GapCertificate ds14000 19879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block20004000 : GapCertificate ds14000 20004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block20129000 : GapCertificate ds14000 20129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block20254000 : GapCertificate ds14000 20254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block20379000 : GapCertificate ds14000 20379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block20504000 : GapCertificate ds14000 20504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block20629000 : GapCertificate ds14000 20629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block20754000 : GapCertificate ds14000 20754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block20879000 : GapCertificate ds14000 20879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block21004000 : GapCertificate ds14000 21004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block21129000 : GapCertificate ds14000 21129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block21254000 : GapCertificate ds14000 21254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block21379000 : GapCertificate ds14000 21379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block21504000 : GapCertificate ds14000 21504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block21629000 : GapCertificate ds14000 21629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block21754000 : GapCertificate ds14000 21754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block21879000 : GapCertificate ds14000 21879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block22004000 : GapCertificate ds14000 22004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block22129000 : GapCertificate ds14000 22129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block22254000 : GapCertificate ds14000 22254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block22379000 : GapCertificate ds14000 22379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block22504000 : GapCertificate ds14000 22504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block22629000 : GapCertificate ds14000 22629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block22754000 : GapCertificate ds14000 22754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block22879000 : GapCertificate ds14000 22879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block23004000 : GapCertificate ds14000 23004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block23129000 : GapCertificate ds14000 23129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block23254000 : GapCertificate ds14000 23254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block23379000 : GapCertificate ds14000 23379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block23504000 : GapCertificate ds14000 23504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block23629000 : GapCertificate ds14000 23629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block23754000 : GapCertificate ds14000 23754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block23879000 : GapCertificate ds14000 23879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block24004000 : GapCertificate ds14000 24004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block24129000 : GapCertificate ds14000 24129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block24254000 : GapCertificate ds14000 24254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block24379000 : GapCertificate ds14000 24379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block24504000 : GapCertificate ds14000 24504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block24629000 : GapCertificate ds14000 24629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block24754000 : GapCertificate ds14000 24754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block24879000 : GapCertificate ds14000 24879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block25004000 : GapCertificate ds14000 25004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block25129000 : GapCertificate ds14000 25129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block25254000 : GapCertificate ds14000 25254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block25379000 : GapCertificate ds14000 25379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block25504000 : GapCertificate ds14000 25504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block25629000 : GapCertificate ds14000 25629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block25754000 : GapCertificate ds14000 25754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block25879000 : GapCertificate ds14000 25879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block26004000 : GapCertificate ds14000 26004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block26129000 : GapCertificate ds14000 26129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block26254000 : GapCertificate ds14000 26254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block26379000 : GapCertificate ds14000 26379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block26504000 : GapCertificate ds14000 26504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block26629000 : GapCertificate ds14000 26629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block26754000 : GapCertificate ds14000 26754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block26879000 : GapCertificate ds14000 26879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block27004000 : GapCertificate ds14000 27004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block27129000 : GapCertificate ds14000 27129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block27254000 : GapCertificate ds14000 27254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block27379000 : GapCertificate ds14000 27379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block27504000 : GapCertificate ds14000 27504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block27629000 : GapCertificate ds14000 27629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block27754000 : GapCertificate ds14000 27754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block27879000 : GapCertificate ds14000 27879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block28004000 : GapCertificate ds14000 28004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block28129000 : GapCertificate ds14000 28129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block28254000 : GapCertificate ds14000 28254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block28379000 : GapCertificate ds14000 28379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block28504000 : GapCertificate ds14000 28504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block28629000 : GapCertificate ds14000 28629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block28754000 : GapCertificate ds14000 28754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block28879000 : GapCertificate ds14000 28879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block29004000 : GapCertificate ds14000 29004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block29129000 : GapCertificate ds14000 29129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block29254000 : GapCertificate ds14000 29254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block29379000 : GapCertificate ds14000 29379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block29504000 : GapCertificate ds14000 29504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block29629000 : GapCertificate ds14000 29629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block29754000 : GapCertificate ds14000 29754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block29879000 : GapCertificate ds14000 29879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block30004000 : GapCertificate ds14000 30004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block30129000 : GapCertificate ds14000 30129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block30254000 : GapCertificate ds14000 30254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block30379000 : GapCertificate ds14000 30379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block30504000 : GapCertificate ds14000 30504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block30629000 : GapCertificate ds14000 30629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block30754000 : GapCertificate ds14000 30754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block30879000 : GapCertificate ds14000 30879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block31004000 : GapCertificate ds14000 31004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block31129000 : GapCertificate ds14000 31129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block31254000 : GapCertificate ds14000 31254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block31379000 : GapCertificate ds14000 31379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block31504000 : GapCertificate ds14000 31504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block31629000 : GapCertificate ds14000 31629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block31754000 : GapCertificate ds14000 31754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block31879000 : GapCertificate ds14000 31879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block32004000 : GapCertificate ds14000 32004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block32129000 : GapCertificate ds14000 32129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block32254000 : GapCertificate ds14000 32254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block32379000 : GapCertificate ds14000 32379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block32504000 : GapCertificate ds14000 32504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block32629000 : GapCertificate ds17000 32629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block32754000 : GapCertificate ds17000 32754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block32879000 : GapCertificate ds17000 32879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block33004000 : GapCertificate ds17000 33004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block33129000 : GapCertificate ds17000 33129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block33254000 : GapCertificate ds17000 33254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block33379000 : GapCertificate ds17000 33379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block33504000 : GapCertificate ds17000 33504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block33629000 : GapCertificate ds17000 33629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block33754000 : GapCertificate ds17000 33754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block33879000 : GapCertificate ds17000 33879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block34004000 : GapCertificate ds17000 34004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block34129000 : GapCertificate ds17000 34129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block34254000 : GapCertificate ds17000 34254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block34379000 : GapCertificate ds17000 34379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block34504000 : GapCertificate ds17000 34504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block34629000 : GapCertificate ds17000 34629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block34754000 : GapCertificate ds17000 34754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block34879000 : GapCertificate ds17000 34879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block35004000 : GapCertificate ds17000 35004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block35129000 : GapCertificate ds17000 35129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block35254000 : GapCertificate ds17000 35254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block35379000 : GapCertificate ds17000 35379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block35504000 : GapCertificate ds17000 35504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block35629000 : GapCertificate ds17000 35629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block35754000 : GapCertificate ds17000 35754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block35879000 : GapCertificate ds17000 35879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block36004000 : GapCertificate ds17000 36004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block36129000 : GapCertificate ds17000 36129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block36254000 : GapCertificate ds17000 36254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block36379000 : GapCertificate ds17000 36379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block36504000 : GapCertificate ds17000 36504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block36629000 : GapCertificate ds17000 36629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block36754000 : GapCertificate ds17000 36754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block36879000 : GapCertificate ds17000 36879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block37004000 : GapCertificate ds17000 37004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block37129000 : GapCertificate ds17000 37129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block37254000 : GapCertificate ds17000 37254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block37379000 : GapCertificate ds17000 37379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block37504000 : GapCertificate ds17000 37504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block37629000 : GapCertificate ds17000 37629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block37754000 : GapCertificate ds17000 37754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block37879000 : GapCertificate ds17000 37879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block38004000 : GapCertificate ds17000 38004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block38129000 : GapCertificate ds17000 38129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block38254000 : GapCertificate ds17000 38254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block38379000 : GapCertificate ds17000 38379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block38504000 : GapCertificate ds17000 38504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block38629000 : GapCertificate ds17000 38629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block38754000 : GapCertificate ds17000 38754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block38879000 : GapCertificate ds17000 38879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block39004000 : GapCertificate ds17000 39004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block39129000 : GapCertificate ds17000 39129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block39254000 : GapCertificate ds17000 39254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block39379000 : GapCertificate ds17000 39379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block39504000 : GapCertificate ds17000 39504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block39629000 : GapCertificate ds17000 39629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block39754000 : GapCertificate ds17000 39754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block39879000 : GapCertificate ds17000 39879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block40004000 : GapCertificate ds17000 40004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block40129000 : GapCertificate ds17000 40129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block40254000 : GapCertificate ds17000 40254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block40379000 : GapCertificate ds17000 40379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block40504000 : GapCertificate ds17000 40504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block40629000 : GapCertificate ds17000 40629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block40754000 : GapCertificate ds17000 40754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block40879000 : GapCertificate ds17000 40879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block41004000 : GapCertificate ds17000 41004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block41129000 : GapCertificate ds17000 41129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block41254000 : GapCertificate ds17000 41254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block41379000 : GapCertificate ds17000 41379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block41504000 : GapCertificate ds17000 41504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block41629000 : GapCertificate ds17000 41629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block41754000 : GapCertificate ds17000 41754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block41879000 : GapCertificate ds17000 41879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block42004000 : GapCertificate ds17000 42004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block42129000 : GapCertificate ds17000 42129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block42254000 : GapCertificate ds17000 42254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block42379000 : GapCertificate ds17000 42379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block42504000 : GapCertificate ds17000 42504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block42629000 : GapCertificate ds17000 42629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block42754000 : GapCertificate ds17000 42754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block42879000 : GapCertificate ds17000 42879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block43004000 : GapCertificate ds17000 43004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block43129000 : GapCertificate ds17000 43129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block43254000 : GapCertificate ds17000 43254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block43379000 : GapCertificate ds17000 43379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block43504000 : GapCertificate ds17000 43504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block43629000 : GapCertificate ds17000 43629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block43754000 : GapCertificate ds17000 43754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block43879000 : GapCertificate ds17000 43879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block44004000 : GapCertificate ds17000 44004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block44129000 : GapCertificate ds17000 44129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block44254000 : GapCertificate ds17000 44254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block44379000 : GapCertificate ds17000 44379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block44504000 : GapCertificate ds17000 44504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block44629000 : GapCertificate ds17000 44629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block44754000 : GapCertificate ds17000 44754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block44879000 : GapCertificate ds17000 44879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block45004000 : GapCertificate ds17000 45004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block45129000 : GapCertificate ds17000 45129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block45254000 : GapCertificate ds17000 45254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block45379000 : GapCertificate ds17000 45379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block45504000 : GapCertificate ds17000 45504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block45629000 : GapCertificate ds17000 45629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block45754000 : GapCertificate ds17000 45754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block45879000 : GapCertificate ds17000 45879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block46004000 : GapCertificate ds17000 46004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block46129000 : GapCertificate ds17000 46129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block46254000 : GapCertificate ds17000 46254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block46379000 : GapCertificate ds17000 46379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block46504000 : GapCertificate ds17000 46504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block46629000 : GapCertificate ds17000 46629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block46754000 : GapCertificate ds17000 46754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block46879000 : GapCertificate ds17000 46879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block47004000 : GapCertificate ds17000 47004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block47129000 : GapCertificate ds17000 47129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block47254000 : GapCertificate ds17000 47254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block47379000 : GapCertificate ds17000 47379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block47504000 : GapCertificate ds17000 47504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block47629000 : GapCertificate ds17000 47629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block47754000 : GapCertificate ds17000 47754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block47879000 : GapCertificate ds17000 47879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block48004000 : GapCertificate ds17000 48004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block48129000 : GapCertificate ds20002 48129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block48254000 : GapCertificate ds20002 48254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block48379000 : GapCertificate ds20002 48379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block48504000 : GapCertificate ds20002 48504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block48629000 : GapCertificate ds20002 48629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block48754000 : GapCertificate ds20002 48754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block48879000 : GapCertificate ds20002 48879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block49004000 : GapCertificate ds20002 49004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block49129000 : GapCertificate ds20002 49129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block49254000 : GapCertificate ds20002 49254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block49379000 : GapCertificate ds20002 49379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block49504000 : GapCertificate ds20002 49504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block49629000 : GapCertificate ds20002 49629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block49754000 : GapCertificate ds20002 49754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block49879000 : GapCertificate ds20002 49879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block50004000 : GapCertificate ds20002 50004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block50129000 : GapCertificate ds20002 50129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block50254000 : GapCertificate ds20002 50254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block50379000 : GapCertificate ds20002 50379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block50504000 : GapCertificate ds20002 50504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block50629000 : GapCertificate ds20002 50629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block50754000 : GapCertificate ds20002 50754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block50879000 : GapCertificate ds20002 50879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block51004000 : GapCertificate ds20002 51004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block51129000 : GapCertificate ds20002 51129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block51254000 : GapCertificate ds20002 51254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block51379000 : GapCertificate ds20002 51379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block51504000 : GapCertificate ds20002 51504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block51629000 : GapCertificate ds20002 51629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block51754000 : GapCertificate ds20002 51754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block51879000 : GapCertificate ds20002 51879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block52004000 : GapCertificate ds20002 52004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block52129000 : GapCertificate ds20002 52129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block52254000 : GapCertificate ds20002 52254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block52379000 : GapCertificate ds20002 52379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block52504000 : GapCertificate ds20002 52504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block52629000 : GapCertificate ds20002 52629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block52754000 : GapCertificate ds20002 52754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block52879000 : GapCertificate ds20002 52879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block53004000 : GapCertificate ds20002 53004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block53129000 : GapCertificate ds20002 53129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block53254000 : GapCertificate ds20002 53254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block53379000 : GapCertificate ds20002 53379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block53504000 : GapCertificate ds20002 53504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block53629000 : GapCertificate ds20002 53629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block53754000 : GapCertificate ds20002 53754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block53879000 : GapCertificate ds20002 53879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block54004000 : GapCertificate ds20002 54004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block54129000 : GapCertificate ds20002 54129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block54254000 : GapCertificate ds20002 54254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block54379000 : GapCertificate ds20002 54379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block54504000 : GapCertificate ds20002 54504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block54629000 : GapCertificate ds20002 54629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block54754000 : GapCertificate ds20002 54754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block54879000 : GapCertificate ds20002 54879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block55004000 : GapCertificate ds20002 55004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block55129000 : GapCertificate ds20002 55129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block55254000 : GapCertificate ds20002 55254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block55379000 : GapCertificate ds20002 55379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block55504000 : GapCertificate ds20002 55504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block55629000 : GapCertificate ds20002 55629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block55754000 : GapCertificate ds20002 55754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block55879000 : GapCertificate ds20002 55879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block56004000 : GapCertificate ds20002 56004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block56129000 : GapCertificate ds20002 56129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block56254000 : GapCertificate ds20002 56254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block56379000 : GapCertificate ds20002 56379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block56504000 : GapCertificate ds20002 56504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block56629000 : GapCertificate ds20002 56629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block56754000 : GapCertificate ds20002 56754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block56879000 : GapCertificate ds20002 56879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block57004000 : GapCertificate ds20002 57004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block57129000 : GapCertificate ds20002 57129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block57254000 : GapCertificate ds20002 57254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block57379000 : GapCertificate ds20002 57379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block57504000 : GapCertificate ds20002 57504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block57629000 : GapCertificate ds20002 57629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block57754000 : GapCertificate ds20002 57754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block57879000 : GapCertificate ds20002 57879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block58004000 : GapCertificate ds20002 58004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block58129000 : GapCertificate ds20002 58129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block58254000 : GapCertificate ds20002 58254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block58379000 : GapCertificate ds20002 58379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block58504000 : GapCertificate ds20002 58504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block58629000 : GapCertificate ds20002 58629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block58754000 : GapCertificate ds20002 58754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block58879000 : GapCertificate ds20002 58879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block59004000 : GapCertificate ds20002 59004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block59129000 : GapCertificate ds20002 59129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block59254000 : GapCertificate ds20002 59254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block59379000 : GapCertificate ds20002 59379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block59504000 : GapCertificate ds20002 59504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block59629000 : GapCertificate ds20002 59629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block59754000 : GapCertificate ds20002 59754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block59879000 : GapCertificate ds20002 59879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block60004000 : GapCertificate ds20002 60004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block60129000 : GapCertificate ds20002 60129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block60254000 : GapCertificate ds20002 60254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block60379000 : GapCertificate ds20002 60379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block60504000 : GapCertificate ds20002 60504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block60629000 : GapCertificate ds20002 60629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block60754000 : GapCertificate ds20002 60754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block60879000 : GapCertificate ds20002 60879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block61004000 : GapCertificate ds20002 61004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block61129000 : GapCertificate ds20002 61129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block61254000 : GapCertificate ds20002 61254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block61379000 : GapCertificate ds20002 61379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block61504000 : GapCertificate ds20002 61504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block61629000 : GapCertificate ds20002 61629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block61754000 : GapCertificate ds20002 61754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block61879000 : GapCertificate ds20002 61879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block62004000 : GapCertificate ds20002 62004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block62129000 : GapCertificate ds20002 62129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block62254000 : GapCertificate ds20002 62254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block62379000 : GapCertificate ds20002 62379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block62504000 : GapCertificate ds20002 62504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block62629000 : GapCertificate ds20002 62629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block62754000 : GapCertificate ds20002 62754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block62879000 : GapCertificate ds20002 62879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block63004000 : GapCertificate ds20002 63004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block63129000 : GapCertificate ds20002 63129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block63254000 : GapCertificate ds20002 63254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block63379000 : GapCertificate ds20002 63379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block63504000 : GapCertificate ds20002 63504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block63629000 : GapCertificate ds20002 63629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block63754000 : GapCertificate ds20002 63754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block63879000 : GapCertificate ds20002 63879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block64004000 : GapCertificate ds20002 64004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block64129000 : GapCertificate ds20002 64129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block64254000 : GapCertificate ds20002 64254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block64379000 : GapCertificate ds20002 64379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block64504000 : GapCertificate ds20002 64504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block64629000 : GapCertificate ds20002 64629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block64754000 : GapCertificate ds20002 64754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block64879000 : GapCertificate ds20002 64879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block65004000 : GapCertificate ds20002 65004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block65129000 : GapCertificate ds20002 65129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block65254000 : GapCertificate ds20002 65254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block65379000 : GapCertificate ds20002 65379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block65504000 : GapCertificate ds20002 65504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block65629000 : GapCertificate ds20002 65629000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block65754000 : GapCertificate ds20002 65754000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block65879000 : GapCertificate ds20002 65879000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block66004000 : GapCertificate ds20002 66004000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block66129000 : GapCertificate ds20002 66129000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block66254000 : GapCertificate ds20002 66254000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block66379000 : GapCertificate ds20002 66379000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block66504000 : GapCertificate ds20002 66504000 125000 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
def block66629000 : GapCertificate ds20002 66629000 37668 :=
  ⟨by unfold gaps filled; decide +kernel⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
theorem part0 : Covered 23999 15023999 :=
  (join (join (join (join (cover (a := 4000) (W := 125000) val6000 (by decide) (by decide) (by decide) block4000.checked)
    (cover (a := 129000) (W := 125000) val6000 (by decide) (by decide) (by decide) block129000.checked))
    (join (cover (a := 254000) (W := 125000) val6000 (by decide) (by decide) (by decide) block254000.checked)
    (join (cover (a := 379000) (W := 125000) val6000 (by decide) (by decide) (by decide) block379000.checked)
    (cover (a := 504000) (W := 125000) val6000 (by decide) (by decide) (by decide) block504000.checked))))
    (join (join (cover (a := 629000) (W := 125000) val6000 (by decide) (by decide) (by decide) block629000.checked)
    (cover (a := 754000) (W := 125000) val6000 (by decide) (by decide) (by decide) block754000.checked))
    (join (cover (a := 879000) (W := 125000) val6000 (by decide) (by decide) (by decide) block879000.checked)
    (join (cover (a := 1004000) (W := 125000) val6000 (by decide) (by decide) (by decide) block1004000.checked)
    (cover (a := 1129000) (W := 125000) val6000 (by decide) (by decide) (by decide) block1129000.checked)))))
    (join (join (join (cover (a := 1254000) (W := 125000) val6000 (by decide) (by decide) (by decide) block1254000.checked)
    (cover (a := 1379000) (W := 125000) val6000 (by decide) (by decide) (by decide) block1379000.checked))
    (join (cover (a := 1504000) (W := 125000) val6000 (by decide) (by decide) (by decide) block1504000.checked)
    (join (cover (a := 1629000) (W := 125000) val6000 (by decide) (by decide) (by decide) block1629000.checked)
    (cover (a := 1754000) (W := 125000) val6000 (by decide) (by decide) (by decide) block1754000.checked))))
    (join (join (cover (a := 1879000) (W := 125000) val6000 (by decide) (by decide) (by decide) block1879000.checked)
    (cover (a := 2004000) (W := 125000) val6000 (by decide) (by decide) (by decide) block2004000.checked))
    (join (cover (a := 2129000) (W := 125000) val6000 (by decide) (by decide) (by decide) block2129000.checked)
    (join (cover (a := 2254000) (W := 125000) val6000 (by decide) (by decide) (by decide) block2254000.checked)
    (cover (a := 2379000) (W := 125000) val6000 (by decide) (by decide) (by decide) block2379000.checked))))))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
theorem part20 : Covered 15023999 30023999 :=
  (join (join (join (join (cover (a := 2504000) (W := 125000) val6000 (by decide) (by decide) (by decide) block2504000.checked)
    (cover (a := 2629000) (W := 125000) val6000 (by decide) (by decide) (by decide) block2629000.checked))
    (join (cover (a := 2754000) (W := 125000) val6000 (by decide) (by decide) (by decide) block2754000.checked)
    (join (cover (a := 2879000) (W := 125000) val6000 (by decide) (by decide) (by decide) block2879000.checked)
    (cover (a := 3004000) (W := 125000) val6000 (by decide) (by decide) (by decide) block3004000.checked))))
    (join (join (cover (a := 3129000) (W := 125000) val6000 (by decide) (by decide) (by decide) block3129000.checked)
    (cover (a := 3254000) (W := 125000) val6000 (by decide) (by decide) (by decide) block3254000.checked))
    (join (cover (a := 3379000) (W := 125000) val6000 (by decide) (by decide) (by decide) block3379000.checked)
    (join (cover (a := 3504000) (W := 125000) val6000 (by decide) (by decide) (by decide) block3504000.checked)
    (cover (a := 3629000) (W := 125000) val6000 (by decide) (by decide) (by decide) block3629000.checked)))))
    (join (join (join (cover (a := 3754000) (W := 125000) val6000 (by decide) (by decide) (by decide) block3754000.checked)
    (cover (a := 3879000) (W := 125000) val6000 (by decide) (by decide) (by decide) block3879000.checked))
    (join (cover (a := 4004000) (W := 125000) val6000 (by decide) (by decide) (by decide) block4004000.checked)
    (join (cover (a := 4129000) (W := 125000) val6000 (by decide) (by decide) (by decide) block4129000.checked)
    (cover (a := 4254000) (W := 125000) val6000 (by decide) (by decide) (by decide) block4254000.checked))))
    (join (join (cover (a := 4379000) (W := 125000) val6000 (by decide) (by decide) (by decide) block4379000.checked)
    (cover (a := 4504000) (W := 125000) val6000 (by decide) (by decide) (by decide) block4504000.checked))
    (join (cover (a := 4629000) (W := 125000) val6000 (by decide) (by decide) (by decide) block4629000.checked)
    (join (cover (a := 4754000) (W := 125000) val6000 (by decide) (by decide) (by decide) block4754000.checked)
    (cover (a := 4879000) (W := 125000) val6000 (by decide) (by decide) (by decide) block4879000.checked))))))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
theorem part40 : Covered 30023999 45023999 :=
  (join (join (join (join (cover (a := 5004000) (W := 125000) val6000 (by decide) (by decide) (by decide) block5004000.checked)
    (cover (a := 5129000) (W := 125000) val6000 (by decide) (by decide) (by decide) block5129000.checked))
    (join (cover (a := 5254000) (W := 125000) val6000 (by decide) (by decide) (by decide) block5254000.checked)
    (join (cover (a := 5379000) (W := 125000) val6000 (by decide) (by decide) (by decide) block5379000.checked)
    (cover (a := 5504000) (W := 125000) val6000 (by decide) (by decide) (by decide) block5504000.checked))))
    (join (join (cover (a := 5629000) (W := 125000) val6000 (by decide) (by decide) (by decide) block5629000.checked)
    (cover (a := 5754000) (W := 125000) val6000 (by decide) (by decide) (by decide) block5754000.checked))
    (join (cover (a := 5879000) (W := 125000) val10000 (by decide) (by decide) (by decide) block5879000.checked)
    (join (cover (a := 6004000) (W := 125000) val10000 (by decide) (by decide) (by decide) block6004000.checked)
    (cover (a := 6129000) (W := 125000) val10000 (by decide) (by decide) (by decide) block6129000.checked)))))
    (join (join (join (cover (a := 6254000) (W := 125000) val10000 (by decide) (by decide) (by decide) block6254000.checked)
    (cover (a := 6379000) (W := 125000) val10000 (by decide) (by decide) (by decide) block6379000.checked))
    (join (cover (a := 6504000) (W := 125000) val10000 (by decide) (by decide) (by decide) block6504000.checked)
    (join (cover (a := 6629000) (W := 125000) val10000 (by decide) (by decide) (by decide) block6629000.checked)
    (cover (a := 6754000) (W := 125000) val10000 (by decide) (by decide) (by decide) block6754000.checked))))
    (join (join (cover (a := 6879000) (W := 125000) val10000 (by decide) (by decide) (by decide) block6879000.checked)
    (cover (a := 7004000) (W := 125000) val10000 (by decide) (by decide) (by decide) block7004000.checked))
    (join (cover (a := 7129000) (W := 125000) val10000 (by decide) (by decide) (by decide) block7129000.checked)
    (join (cover (a := 7254000) (W := 125000) val10000 (by decide) (by decide) (by decide) block7254000.checked)
    (cover (a := 7379000) (W := 125000) val10000 (by decide) (by decide) (by decide) block7379000.checked))))))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
theorem part60 : Covered 45023999 60023999 :=
  (join (join (join (join (cover (a := 7504000) (W := 125000) val10000 (by decide) (by decide) (by decide) block7504000.checked)
    (cover (a := 7629000) (W := 125000) val10000 (by decide) (by decide) (by decide) block7629000.checked))
    (join (cover (a := 7754000) (W := 125000) val10000 (by decide) (by decide) (by decide) block7754000.checked)
    (join (cover (a := 7879000) (W := 125000) val10000 (by decide) (by decide) (by decide) block7879000.checked)
    (cover (a := 8004000) (W := 125000) val10000 (by decide) (by decide) (by decide) block8004000.checked))))
    (join (join (cover (a := 8129000) (W := 125000) val10000 (by decide) (by decide) (by decide) block8129000.checked)
    (cover (a := 8254000) (W := 125000) val10000 (by decide) (by decide) (by decide) block8254000.checked))
    (join (cover (a := 8379000) (W := 125000) val10000 (by decide) (by decide) (by decide) block8379000.checked)
    (join (cover (a := 8504000) (W := 125000) val10000 (by decide) (by decide) (by decide) block8504000.checked)
    (cover (a := 8629000) (W := 125000) val10000 (by decide) (by decide) (by decide) block8629000.checked)))))
    (join (join (join (cover (a := 8754000) (W := 125000) val10000 (by decide) (by decide) (by decide) block8754000.checked)
    (cover (a := 8879000) (W := 125000) val10000 (by decide) (by decide) (by decide) block8879000.checked))
    (join (cover (a := 9004000) (W := 125000) val10000 (by decide) (by decide) (by decide) block9004000.checked)
    (join (cover (a := 9129000) (W := 125000) val10000 (by decide) (by decide) (by decide) block9129000.checked)
    (cover (a := 9254000) (W := 125000) val10000 (by decide) (by decide) (by decide) block9254000.checked))))
    (join (join (cover (a := 9379000) (W := 125000) val10000 (by decide) (by decide) (by decide) block9379000.checked)
    (cover (a := 9504000) (W := 125000) val10000 (by decide) (by decide) (by decide) block9504000.checked))
    (join (cover (a := 9629000) (W := 125000) val10000 (by decide) (by decide) (by decide) block9629000.checked)
    (join (cover (a := 9754000) (W := 125000) val10000 (by decide) (by decide) (by decide) block9754000.checked)
    (cover (a := 9879000) (W := 125000) val10000 (by decide) (by decide) (by decide) block9879000.checked))))))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
theorem part80 : Covered 60023999 75023999 :=
  (join (join (join (join (cover (a := 10004000) (W := 125000) val10000 (by decide) (by decide) (by decide) block10004000.checked)
    (cover (a := 10129000) (W := 125000) val10000 (by decide) (by decide) (by decide) block10129000.checked))
    (join (cover (a := 10254000) (W := 125000) val10000 (by decide) (by decide) (by decide) block10254000.checked)
    (join (cover (a := 10379000) (W := 125000) val10000 (by decide) (by decide) (by decide) block10379000.checked)
    (cover (a := 10504000) (W := 125000) val10000 (by decide) (by decide) (by decide) block10504000.checked))))
    (join (join (cover (a := 10629000) (W := 125000) val10000 (by decide) (by decide) (by decide) block10629000.checked)
    (cover (a := 10754000) (W := 125000) val10000 (by decide) (by decide) (by decide) block10754000.checked))
    (join (cover (a := 10879000) (W := 125000) val10000 (by decide) (by decide) (by decide) block10879000.checked)
    (join (cover (a := 11004000) (W := 125000) val10000 (by decide) (by decide) (by decide) block11004000.checked)
    (cover (a := 11129000) (W := 125000) val10000 (by decide) (by decide) (by decide) block11129000.checked)))))
    (join (join (join (cover (a := 11254000) (W := 125000) val10000 (by decide) (by decide) (by decide) block11254000.checked)
    (cover (a := 11379000) (W := 125000) val10000 (by decide) (by decide) (by decide) block11379000.checked))
    (join (cover (a := 11504000) (W := 125000) val10000 (by decide) (by decide) (by decide) block11504000.checked)
    (join (cover (a := 11629000) (W := 125000) val10000 (by decide) (by decide) (by decide) block11629000.checked)
    (cover (a := 11754000) (W := 125000) val10000 (by decide) (by decide) (by decide) block11754000.checked))))
    (join (join (cover (a := 11879000) (W := 125000) val10000 (by decide) (by decide) (by decide) block11879000.checked)
    (cover (a := 12004000) (W := 125000) val10000 (by decide) (by decide) (by decide) block12004000.checked))
    (join (cover (a := 12129000) (W := 125000) val10000 (by decide) (by decide) (by decide) block12129000.checked)
    (join (cover (a := 12254000) (W := 125000) val10000 (by decide) (by decide) (by decide) block12254000.checked)
    (cover (a := 12379000) (W := 125000) val10000 (by decide) (by decide) (by decide) block12379000.checked))))))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
theorem part100 : Covered 75023999 90023999 :=
  (join (join (join (join (cover (a := 12504000) (W := 125000) val10000 (by decide) (by decide) (by decide) block12504000.checked)
    (cover (a := 12629000) (W := 125000) val10000 (by decide) (by decide) (by decide) block12629000.checked))
    (join (cover (a := 12754000) (W := 125000) val10000 (by decide) (by decide) (by decide) block12754000.checked)
    (join (cover (a := 12879000) (W := 125000) val10000 (by decide) (by decide) (by decide) block12879000.checked)
    (cover (a := 13004000) (W := 125000) val10000 (by decide) (by decide) (by decide) block13004000.checked))))
    (join (join (cover (a := 13129000) (W := 125000) val10000 (by decide) (by decide) (by decide) block13129000.checked)
    (cover (a := 13254000) (W := 125000) val10000 (by decide) (by decide) (by decide) block13254000.checked))
    (join (cover (a := 13379000) (W := 125000) val10000 (by decide) (by decide) (by decide) block13379000.checked)
    (join (cover (a := 13504000) (W := 125000) val10000 (by decide) (by decide) (by decide) block13504000.checked)
    (cover (a := 13629000) (W := 125000) val10000 (by decide) (by decide) (by decide) block13629000.checked)))))
    (join (join (join (cover (a := 13754000) (W := 125000) val10000 (by decide) (by decide) (by decide) block13754000.checked)
    (cover (a := 13879000) (W := 125000) val10000 (by decide) (by decide) (by decide) block13879000.checked))
    (join (cover (a := 14004000) (W := 125000) val10000 (by decide) (by decide) (by decide) block14004000.checked)
    (join (cover (a := 14129000) (W := 125000) val10000 (by decide) (by decide) (by decide) block14129000.checked)
    (cover (a := 14254000) (W := 125000) val10000 (by decide) (by decide) (by decide) block14254000.checked))))
    (join (join (cover (a := 14379000) (W := 125000) val10000 (by decide) (by decide) (by decide) block14379000.checked)
    (cover (a := 14504000) (W := 125000) val10000 (by decide) (by decide) (by decide) block14504000.checked))
    (join (cover (a := 14629000) (W := 125000) val10000 (by decide) (by decide) (by decide) block14629000.checked)
    (join (cover (a := 14754000) (W := 125000) val10000 (by decide) (by decide) (by decide) block14754000.checked)
    (cover (a := 14879000) (W := 125000) val10000 (by decide) (by decide) (by decide) block14879000.checked))))))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
theorem part120 : Covered 90023999 105023999 :=
  (join (join (join (join (cover (a := 15004000) (W := 125000) val10000 (by decide) (by decide) (by decide) block15004000.checked)
    (cover (a := 15129000) (W := 125000) val10000 (by decide) (by decide) (by decide) block15129000.checked))
    (join (cover (a := 15254000) (W := 125000) val10000 (by decide) (by decide) (by decide) block15254000.checked)
    (join (cover (a := 15379000) (W := 125000) val10000 (by decide) (by decide) (by decide) block15379000.checked)
    (cover (a := 15504000) (W := 125000) val10000 (by decide) (by decide) (by decide) block15504000.checked))))
    (join (join (cover (a := 15629000) (W := 125000) val10000 (by decide) (by decide) (by decide) block15629000.checked)
    (cover (a := 15754000) (W := 125000) val10000 (by decide) (by decide) (by decide) block15754000.checked))
    (join (cover (a := 15879000) (W := 125000) val10000 (by decide) (by decide) (by decide) block15879000.checked)
    (join (cover (a := 16004000) (W := 125000) val10000 (by decide) (by decide) (by decide) block16004000.checked)
    (cover (a := 16129000) (W := 125000) val10000 (by decide) (by decide) (by decide) block16129000.checked)))))
    (join (join (join (cover (a := 16254000) (W := 125000) val10000 (by decide) (by decide) (by decide) block16254000.checked)
    (cover (a := 16379000) (W := 125000) val10000 (by decide) (by decide) (by decide) block16379000.checked))
    (join (cover (a := 16504000) (W := 125000) val10000 (by decide) (by decide) (by decide) block16504000.checked)
    (join (cover (a := 16629000) (W := 125000) val14000 (by decide) (by decide) (by decide) block16629000.checked)
    (cover (a := 16754000) (W := 125000) val14000 (by decide) (by decide) (by decide) block16754000.checked))))
    (join (join (cover (a := 16879000) (W := 125000) val14000 (by decide) (by decide) (by decide) block16879000.checked)
    (cover (a := 17004000) (W := 125000) val14000 (by decide) (by decide) (by decide) block17004000.checked))
    (join (cover (a := 17129000) (W := 125000) val14000 (by decide) (by decide) (by decide) block17129000.checked)
    (join (cover (a := 17254000) (W := 125000) val14000 (by decide) (by decide) (by decide) block17254000.checked)
    (cover (a := 17379000) (W := 125000) val14000 (by decide) (by decide) (by decide) block17379000.checked))))))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
theorem part140 : Covered 105023999 120023999 :=
  (join (join (join (join (cover (a := 17504000) (W := 125000) val14000 (by decide) (by decide) (by decide) block17504000.checked)
    (cover (a := 17629000) (W := 125000) val14000 (by decide) (by decide) (by decide) block17629000.checked))
    (join (cover (a := 17754000) (W := 125000) val14000 (by decide) (by decide) (by decide) block17754000.checked)
    (join (cover (a := 17879000) (W := 125000) val14000 (by decide) (by decide) (by decide) block17879000.checked)
    (cover (a := 18004000) (W := 125000) val14000 (by decide) (by decide) (by decide) block18004000.checked))))
    (join (join (cover (a := 18129000) (W := 125000) val14000 (by decide) (by decide) (by decide) block18129000.checked)
    (cover (a := 18254000) (W := 125000) val14000 (by decide) (by decide) (by decide) block18254000.checked))
    (join (cover (a := 18379000) (W := 125000) val14000 (by decide) (by decide) (by decide) block18379000.checked)
    (join (cover (a := 18504000) (W := 125000) val14000 (by decide) (by decide) (by decide) block18504000.checked)
    (cover (a := 18629000) (W := 125000) val14000 (by decide) (by decide) (by decide) block18629000.checked)))))
    (join (join (join (cover (a := 18754000) (W := 125000) val14000 (by decide) (by decide) (by decide) block18754000.checked)
    (cover (a := 18879000) (W := 125000) val14000 (by decide) (by decide) (by decide) block18879000.checked))
    (join (cover (a := 19004000) (W := 125000) val14000 (by decide) (by decide) (by decide) block19004000.checked)
    (join (cover (a := 19129000) (W := 125000) val14000 (by decide) (by decide) (by decide) block19129000.checked)
    (cover (a := 19254000) (W := 125000) val14000 (by decide) (by decide) (by decide) block19254000.checked))))
    (join (join (cover (a := 19379000) (W := 125000) val14000 (by decide) (by decide) (by decide) block19379000.checked)
    (cover (a := 19504000) (W := 125000) val14000 (by decide) (by decide) (by decide) block19504000.checked))
    (join (cover (a := 19629000) (W := 125000) val14000 (by decide) (by decide) (by decide) block19629000.checked)
    (join (cover (a := 19754000) (W := 125000) val14000 (by decide) (by decide) (by decide) block19754000.checked)
    (cover (a := 19879000) (W := 125000) val14000 (by decide) (by decide) (by decide) block19879000.checked))))))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
theorem part160 : Covered 120023999 135023999 :=
  (join (join (join (join (cover (a := 20004000) (W := 125000) val14000 (by decide) (by decide) (by decide) block20004000.checked)
    (cover (a := 20129000) (W := 125000) val14000 (by decide) (by decide) (by decide) block20129000.checked))
    (join (cover (a := 20254000) (W := 125000) val14000 (by decide) (by decide) (by decide) block20254000.checked)
    (join (cover (a := 20379000) (W := 125000) val14000 (by decide) (by decide) (by decide) block20379000.checked)
    (cover (a := 20504000) (W := 125000) val14000 (by decide) (by decide) (by decide) block20504000.checked))))
    (join (join (cover (a := 20629000) (W := 125000) val14000 (by decide) (by decide) (by decide) block20629000.checked)
    (cover (a := 20754000) (W := 125000) val14000 (by decide) (by decide) (by decide) block20754000.checked))
    (join (cover (a := 20879000) (W := 125000) val14000 (by decide) (by decide) (by decide) block20879000.checked)
    (join (cover (a := 21004000) (W := 125000) val14000 (by decide) (by decide) (by decide) block21004000.checked)
    (cover (a := 21129000) (W := 125000) val14000 (by decide) (by decide) (by decide) block21129000.checked)))))
    (join (join (join (cover (a := 21254000) (W := 125000) val14000 (by decide) (by decide) (by decide) block21254000.checked)
    (cover (a := 21379000) (W := 125000) val14000 (by decide) (by decide) (by decide) block21379000.checked))
    (join (cover (a := 21504000) (W := 125000) val14000 (by decide) (by decide) (by decide) block21504000.checked)
    (join (cover (a := 21629000) (W := 125000) val14000 (by decide) (by decide) (by decide) block21629000.checked)
    (cover (a := 21754000) (W := 125000) val14000 (by decide) (by decide) (by decide) block21754000.checked))))
    (join (join (cover (a := 21879000) (W := 125000) val14000 (by decide) (by decide) (by decide) block21879000.checked)
    (cover (a := 22004000) (W := 125000) val14000 (by decide) (by decide) (by decide) block22004000.checked))
    (join (cover (a := 22129000) (W := 125000) val14000 (by decide) (by decide) (by decide) block22129000.checked)
    (join (cover (a := 22254000) (W := 125000) val14000 (by decide) (by decide) (by decide) block22254000.checked)
    (cover (a := 22379000) (W := 125000) val14000 (by decide) (by decide) (by decide) block22379000.checked))))))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
theorem part180 : Covered 135023999 150023999 :=
  (join (join (join (join (cover (a := 22504000) (W := 125000) val14000 (by decide) (by decide) (by decide) block22504000.checked)
    (cover (a := 22629000) (W := 125000) val14000 (by decide) (by decide) (by decide) block22629000.checked))
    (join (cover (a := 22754000) (W := 125000) val14000 (by decide) (by decide) (by decide) block22754000.checked)
    (join (cover (a := 22879000) (W := 125000) val14000 (by decide) (by decide) (by decide) block22879000.checked)
    (cover (a := 23004000) (W := 125000) val14000 (by decide) (by decide) (by decide) block23004000.checked))))
    (join (join (cover (a := 23129000) (W := 125000) val14000 (by decide) (by decide) (by decide) block23129000.checked)
    (cover (a := 23254000) (W := 125000) val14000 (by decide) (by decide) (by decide) block23254000.checked))
    (join (cover (a := 23379000) (W := 125000) val14000 (by decide) (by decide) (by decide) block23379000.checked)
    (join (cover (a := 23504000) (W := 125000) val14000 (by decide) (by decide) (by decide) block23504000.checked)
    (cover (a := 23629000) (W := 125000) val14000 (by decide) (by decide) (by decide) block23629000.checked)))))
    (join (join (join (cover (a := 23754000) (W := 125000) val14000 (by decide) (by decide) (by decide) block23754000.checked)
    (cover (a := 23879000) (W := 125000) val14000 (by decide) (by decide) (by decide) block23879000.checked))
    (join (cover (a := 24004000) (W := 125000) val14000 (by decide) (by decide) (by decide) block24004000.checked)
    (join (cover (a := 24129000) (W := 125000) val14000 (by decide) (by decide) (by decide) block24129000.checked)
    (cover (a := 24254000) (W := 125000) val14000 (by decide) (by decide) (by decide) block24254000.checked))))
    (join (join (cover (a := 24379000) (W := 125000) val14000 (by decide) (by decide) (by decide) block24379000.checked)
    (cover (a := 24504000) (W := 125000) val14000 (by decide) (by decide) (by decide) block24504000.checked))
    (join (cover (a := 24629000) (W := 125000) val14000 (by decide) (by decide) (by decide) block24629000.checked)
    (join (cover (a := 24754000) (W := 125000) val14000 (by decide) (by decide) (by decide) block24754000.checked)
    (cover (a := 24879000) (W := 125000) val14000 (by decide) (by decide) (by decide) block24879000.checked))))))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
theorem part200 : Covered 150023999 165023999 :=
  (join (join (join (join (cover (a := 25004000) (W := 125000) val14000 (by decide) (by decide) (by decide) block25004000.checked)
    (cover (a := 25129000) (W := 125000) val14000 (by decide) (by decide) (by decide) block25129000.checked))
    (join (cover (a := 25254000) (W := 125000) val14000 (by decide) (by decide) (by decide) block25254000.checked)
    (join (cover (a := 25379000) (W := 125000) val14000 (by decide) (by decide) (by decide) block25379000.checked)
    (cover (a := 25504000) (W := 125000) val14000 (by decide) (by decide) (by decide) block25504000.checked))))
    (join (join (cover (a := 25629000) (W := 125000) val14000 (by decide) (by decide) (by decide) block25629000.checked)
    (cover (a := 25754000) (W := 125000) val14000 (by decide) (by decide) (by decide) block25754000.checked))
    (join (cover (a := 25879000) (W := 125000) val14000 (by decide) (by decide) (by decide) block25879000.checked)
    (join (cover (a := 26004000) (W := 125000) val14000 (by decide) (by decide) (by decide) block26004000.checked)
    (cover (a := 26129000) (W := 125000) val14000 (by decide) (by decide) (by decide) block26129000.checked)))))
    (join (join (join (cover (a := 26254000) (W := 125000) val14000 (by decide) (by decide) (by decide) block26254000.checked)
    (cover (a := 26379000) (W := 125000) val14000 (by decide) (by decide) (by decide) block26379000.checked))
    (join (cover (a := 26504000) (W := 125000) val14000 (by decide) (by decide) (by decide) block26504000.checked)
    (join (cover (a := 26629000) (W := 125000) val14000 (by decide) (by decide) (by decide) block26629000.checked)
    (cover (a := 26754000) (W := 125000) val14000 (by decide) (by decide) (by decide) block26754000.checked))))
    (join (join (cover (a := 26879000) (W := 125000) val14000 (by decide) (by decide) (by decide) block26879000.checked)
    (cover (a := 27004000) (W := 125000) val14000 (by decide) (by decide) (by decide) block27004000.checked))
    (join (cover (a := 27129000) (W := 125000) val14000 (by decide) (by decide) (by decide) block27129000.checked)
    (join (cover (a := 27254000) (W := 125000) val14000 (by decide) (by decide) (by decide) block27254000.checked)
    (cover (a := 27379000) (W := 125000) val14000 (by decide) (by decide) (by decide) block27379000.checked))))))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
theorem part220 : Covered 165023999 180023999 :=
  (join (join (join (join (cover (a := 27504000) (W := 125000) val14000 (by decide) (by decide) (by decide) block27504000.checked)
    (cover (a := 27629000) (W := 125000) val14000 (by decide) (by decide) (by decide) block27629000.checked))
    (join (cover (a := 27754000) (W := 125000) val14000 (by decide) (by decide) (by decide) block27754000.checked)
    (join (cover (a := 27879000) (W := 125000) val14000 (by decide) (by decide) (by decide) block27879000.checked)
    (cover (a := 28004000) (W := 125000) val14000 (by decide) (by decide) (by decide) block28004000.checked))))
    (join (join (cover (a := 28129000) (W := 125000) val14000 (by decide) (by decide) (by decide) block28129000.checked)
    (cover (a := 28254000) (W := 125000) val14000 (by decide) (by decide) (by decide) block28254000.checked))
    (join (cover (a := 28379000) (W := 125000) val14000 (by decide) (by decide) (by decide) block28379000.checked)
    (join (cover (a := 28504000) (W := 125000) val14000 (by decide) (by decide) (by decide) block28504000.checked)
    (cover (a := 28629000) (W := 125000) val14000 (by decide) (by decide) (by decide) block28629000.checked)))))
    (join (join (join (cover (a := 28754000) (W := 125000) val14000 (by decide) (by decide) (by decide) block28754000.checked)
    (cover (a := 28879000) (W := 125000) val14000 (by decide) (by decide) (by decide) block28879000.checked))
    (join (cover (a := 29004000) (W := 125000) val14000 (by decide) (by decide) (by decide) block29004000.checked)
    (join (cover (a := 29129000) (W := 125000) val14000 (by decide) (by decide) (by decide) block29129000.checked)
    (cover (a := 29254000) (W := 125000) val14000 (by decide) (by decide) (by decide) block29254000.checked))))
    (join (join (cover (a := 29379000) (W := 125000) val14000 (by decide) (by decide) (by decide) block29379000.checked)
    (cover (a := 29504000) (W := 125000) val14000 (by decide) (by decide) (by decide) block29504000.checked))
    (join (cover (a := 29629000) (W := 125000) val14000 (by decide) (by decide) (by decide) block29629000.checked)
    (join (cover (a := 29754000) (W := 125000) val14000 (by decide) (by decide) (by decide) block29754000.checked)
    (cover (a := 29879000) (W := 125000) val14000 (by decide) (by decide) (by decide) block29879000.checked))))))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
theorem part240 : Covered 180023999 195023999 :=
  (join (join (join (join (cover (a := 30004000) (W := 125000) val14000 (by decide) (by decide) (by decide) block30004000.checked)
    (cover (a := 30129000) (W := 125000) val14000 (by decide) (by decide) (by decide) block30129000.checked))
    (join (cover (a := 30254000) (W := 125000) val14000 (by decide) (by decide) (by decide) block30254000.checked)
    (join (cover (a := 30379000) (W := 125000) val14000 (by decide) (by decide) (by decide) block30379000.checked)
    (cover (a := 30504000) (W := 125000) val14000 (by decide) (by decide) (by decide) block30504000.checked))))
    (join (join (cover (a := 30629000) (W := 125000) val14000 (by decide) (by decide) (by decide) block30629000.checked)
    (cover (a := 30754000) (W := 125000) val14000 (by decide) (by decide) (by decide) block30754000.checked))
    (join (cover (a := 30879000) (W := 125000) val14000 (by decide) (by decide) (by decide) block30879000.checked)
    (join (cover (a := 31004000) (W := 125000) val14000 (by decide) (by decide) (by decide) block31004000.checked)
    (cover (a := 31129000) (W := 125000) val14000 (by decide) (by decide) (by decide) block31129000.checked)))))
    (join (join (join (cover (a := 31254000) (W := 125000) val14000 (by decide) (by decide) (by decide) block31254000.checked)
    (cover (a := 31379000) (W := 125000) val14000 (by decide) (by decide) (by decide) block31379000.checked))
    (join (cover (a := 31504000) (W := 125000) val14000 (by decide) (by decide) (by decide) block31504000.checked)
    (join (cover (a := 31629000) (W := 125000) val14000 (by decide) (by decide) (by decide) block31629000.checked)
    (cover (a := 31754000) (W := 125000) val14000 (by decide) (by decide) (by decide) block31754000.checked))))
    (join (join (cover (a := 31879000) (W := 125000) val14000 (by decide) (by decide) (by decide) block31879000.checked)
    (cover (a := 32004000) (W := 125000) val14000 (by decide) (by decide) (by decide) block32004000.checked))
    (join (cover (a := 32129000) (W := 125000) val14000 (by decide) (by decide) (by decide) block32129000.checked)
    (join (cover (a := 32254000) (W := 125000) val14000 (by decide) (by decide) (by decide) block32254000.checked)
    (cover (a := 32379000) (W := 125000) val14000 (by decide) (by decide) (by decide) block32379000.checked))))))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
theorem part260 : Covered 195023999 210023999 :=
  (join (join (join (join (cover (a := 32504000) (W := 125000) val14000 (by decide) (by decide) (by decide) block32504000.checked)
    (cover (a := 32629000) (W := 125000) val17000 (by decide) (by decide) (by decide) block32629000.checked))
    (join (cover (a := 32754000) (W := 125000) val17000 (by decide) (by decide) (by decide) block32754000.checked)
    (join (cover (a := 32879000) (W := 125000) val17000 (by decide) (by decide) (by decide) block32879000.checked)
    (cover (a := 33004000) (W := 125000) val17000 (by decide) (by decide) (by decide) block33004000.checked))))
    (join (join (cover (a := 33129000) (W := 125000) val17000 (by decide) (by decide) (by decide) block33129000.checked)
    (cover (a := 33254000) (W := 125000) val17000 (by decide) (by decide) (by decide) block33254000.checked))
    (join (cover (a := 33379000) (W := 125000) val17000 (by decide) (by decide) (by decide) block33379000.checked)
    (join (cover (a := 33504000) (W := 125000) val17000 (by decide) (by decide) (by decide) block33504000.checked)
    (cover (a := 33629000) (W := 125000) val17000 (by decide) (by decide) (by decide) block33629000.checked)))))
    (join (join (join (cover (a := 33754000) (W := 125000) val17000 (by decide) (by decide) (by decide) block33754000.checked)
    (cover (a := 33879000) (W := 125000) val17000 (by decide) (by decide) (by decide) block33879000.checked))
    (join (cover (a := 34004000) (W := 125000) val17000 (by decide) (by decide) (by decide) block34004000.checked)
    (join (cover (a := 34129000) (W := 125000) val17000 (by decide) (by decide) (by decide) block34129000.checked)
    (cover (a := 34254000) (W := 125000) val17000 (by decide) (by decide) (by decide) block34254000.checked))))
    (join (join (cover (a := 34379000) (W := 125000) val17000 (by decide) (by decide) (by decide) block34379000.checked)
    (cover (a := 34504000) (W := 125000) val17000 (by decide) (by decide) (by decide) block34504000.checked))
    (join (cover (a := 34629000) (W := 125000) val17000 (by decide) (by decide) (by decide) block34629000.checked)
    (join (cover (a := 34754000) (W := 125000) val17000 (by decide) (by decide) (by decide) block34754000.checked)
    (cover (a := 34879000) (W := 125000) val17000 (by decide) (by decide) (by decide) block34879000.checked))))))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
theorem part280 : Covered 210023999 225023999 :=
  (join (join (join (join (cover (a := 35004000) (W := 125000) val17000 (by decide) (by decide) (by decide) block35004000.checked)
    (cover (a := 35129000) (W := 125000) val17000 (by decide) (by decide) (by decide) block35129000.checked))
    (join (cover (a := 35254000) (W := 125000) val17000 (by decide) (by decide) (by decide) block35254000.checked)
    (join (cover (a := 35379000) (W := 125000) val17000 (by decide) (by decide) (by decide) block35379000.checked)
    (cover (a := 35504000) (W := 125000) val17000 (by decide) (by decide) (by decide) block35504000.checked))))
    (join (join (cover (a := 35629000) (W := 125000) val17000 (by decide) (by decide) (by decide) block35629000.checked)
    (cover (a := 35754000) (W := 125000) val17000 (by decide) (by decide) (by decide) block35754000.checked))
    (join (cover (a := 35879000) (W := 125000) val17000 (by decide) (by decide) (by decide) block35879000.checked)
    (join (cover (a := 36004000) (W := 125000) val17000 (by decide) (by decide) (by decide) block36004000.checked)
    (cover (a := 36129000) (W := 125000) val17000 (by decide) (by decide) (by decide) block36129000.checked)))))
    (join (join (join (cover (a := 36254000) (W := 125000) val17000 (by decide) (by decide) (by decide) block36254000.checked)
    (cover (a := 36379000) (W := 125000) val17000 (by decide) (by decide) (by decide) block36379000.checked))
    (join (cover (a := 36504000) (W := 125000) val17000 (by decide) (by decide) (by decide) block36504000.checked)
    (join (cover (a := 36629000) (W := 125000) val17000 (by decide) (by decide) (by decide) block36629000.checked)
    (cover (a := 36754000) (W := 125000) val17000 (by decide) (by decide) (by decide) block36754000.checked))))
    (join (join (cover (a := 36879000) (W := 125000) val17000 (by decide) (by decide) (by decide) block36879000.checked)
    (cover (a := 37004000) (W := 125000) val17000 (by decide) (by decide) (by decide) block37004000.checked))
    (join (cover (a := 37129000) (W := 125000) val17000 (by decide) (by decide) (by decide) block37129000.checked)
    (join (cover (a := 37254000) (W := 125000) val17000 (by decide) (by decide) (by decide) block37254000.checked)
    (cover (a := 37379000) (W := 125000) val17000 (by decide) (by decide) (by decide) block37379000.checked))))))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
theorem part300 : Covered 225023999 240023999 :=
  (join (join (join (join (cover (a := 37504000) (W := 125000) val17000 (by decide) (by decide) (by decide) block37504000.checked)
    (cover (a := 37629000) (W := 125000) val17000 (by decide) (by decide) (by decide) block37629000.checked))
    (join (cover (a := 37754000) (W := 125000) val17000 (by decide) (by decide) (by decide) block37754000.checked)
    (join (cover (a := 37879000) (W := 125000) val17000 (by decide) (by decide) (by decide) block37879000.checked)
    (cover (a := 38004000) (W := 125000) val17000 (by decide) (by decide) (by decide) block38004000.checked))))
    (join (join (cover (a := 38129000) (W := 125000) val17000 (by decide) (by decide) (by decide) block38129000.checked)
    (cover (a := 38254000) (W := 125000) val17000 (by decide) (by decide) (by decide) block38254000.checked))
    (join (cover (a := 38379000) (W := 125000) val17000 (by decide) (by decide) (by decide) block38379000.checked)
    (join (cover (a := 38504000) (W := 125000) val17000 (by decide) (by decide) (by decide) block38504000.checked)
    (cover (a := 38629000) (W := 125000) val17000 (by decide) (by decide) (by decide) block38629000.checked)))))
    (join (join (join (cover (a := 38754000) (W := 125000) val17000 (by decide) (by decide) (by decide) block38754000.checked)
    (cover (a := 38879000) (W := 125000) val17000 (by decide) (by decide) (by decide) block38879000.checked))
    (join (cover (a := 39004000) (W := 125000) val17000 (by decide) (by decide) (by decide) block39004000.checked)
    (join (cover (a := 39129000) (W := 125000) val17000 (by decide) (by decide) (by decide) block39129000.checked)
    (cover (a := 39254000) (W := 125000) val17000 (by decide) (by decide) (by decide) block39254000.checked))))
    (join (join (cover (a := 39379000) (W := 125000) val17000 (by decide) (by decide) (by decide) block39379000.checked)
    (cover (a := 39504000) (W := 125000) val17000 (by decide) (by decide) (by decide) block39504000.checked))
    (join (cover (a := 39629000) (W := 125000) val17000 (by decide) (by decide) (by decide) block39629000.checked)
    (join (cover (a := 39754000) (W := 125000) val17000 (by decide) (by decide) (by decide) block39754000.checked)
    (cover (a := 39879000) (W := 125000) val17000 (by decide) (by decide) (by decide) block39879000.checked))))))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
theorem part320 : Covered 240023999 255023999 :=
  (join (join (join (join (cover (a := 40004000) (W := 125000) val17000 (by decide) (by decide) (by decide) block40004000.checked)
    (cover (a := 40129000) (W := 125000) val17000 (by decide) (by decide) (by decide) block40129000.checked))
    (join (cover (a := 40254000) (W := 125000) val17000 (by decide) (by decide) (by decide) block40254000.checked)
    (join (cover (a := 40379000) (W := 125000) val17000 (by decide) (by decide) (by decide) block40379000.checked)
    (cover (a := 40504000) (W := 125000) val17000 (by decide) (by decide) (by decide) block40504000.checked))))
    (join (join (cover (a := 40629000) (W := 125000) val17000 (by decide) (by decide) (by decide) block40629000.checked)
    (cover (a := 40754000) (W := 125000) val17000 (by decide) (by decide) (by decide) block40754000.checked))
    (join (cover (a := 40879000) (W := 125000) val17000 (by decide) (by decide) (by decide) block40879000.checked)
    (join (cover (a := 41004000) (W := 125000) val17000 (by decide) (by decide) (by decide) block41004000.checked)
    (cover (a := 41129000) (W := 125000) val17000 (by decide) (by decide) (by decide) block41129000.checked)))))
    (join (join (join (cover (a := 41254000) (W := 125000) val17000 (by decide) (by decide) (by decide) block41254000.checked)
    (cover (a := 41379000) (W := 125000) val17000 (by decide) (by decide) (by decide) block41379000.checked))
    (join (cover (a := 41504000) (W := 125000) val17000 (by decide) (by decide) (by decide) block41504000.checked)
    (join (cover (a := 41629000) (W := 125000) val17000 (by decide) (by decide) (by decide) block41629000.checked)
    (cover (a := 41754000) (W := 125000) val17000 (by decide) (by decide) (by decide) block41754000.checked))))
    (join (join (cover (a := 41879000) (W := 125000) val17000 (by decide) (by decide) (by decide) block41879000.checked)
    (cover (a := 42004000) (W := 125000) val17000 (by decide) (by decide) (by decide) block42004000.checked))
    (join (cover (a := 42129000) (W := 125000) val17000 (by decide) (by decide) (by decide) block42129000.checked)
    (join (cover (a := 42254000) (W := 125000) val17000 (by decide) (by decide) (by decide) block42254000.checked)
    (cover (a := 42379000) (W := 125000) val17000 (by decide) (by decide) (by decide) block42379000.checked))))))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
theorem part340 : Covered 255023999 270023999 :=
  (join (join (join (join (cover (a := 42504000) (W := 125000) val17000 (by decide) (by decide) (by decide) block42504000.checked)
    (cover (a := 42629000) (W := 125000) val17000 (by decide) (by decide) (by decide) block42629000.checked))
    (join (cover (a := 42754000) (W := 125000) val17000 (by decide) (by decide) (by decide) block42754000.checked)
    (join (cover (a := 42879000) (W := 125000) val17000 (by decide) (by decide) (by decide) block42879000.checked)
    (cover (a := 43004000) (W := 125000) val17000 (by decide) (by decide) (by decide) block43004000.checked))))
    (join (join (cover (a := 43129000) (W := 125000) val17000 (by decide) (by decide) (by decide) block43129000.checked)
    (cover (a := 43254000) (W := 125000) val17000 (by decide) (by decide) (by decide) block43254000.checked))
    (join (cover (a := 43379000) (W := 125000) val17000 (by decide) (by decide) (by decide) block43379000.checked)
    (join (cover (a := 43504000) (W := 125000) val17000 (by decide) (by decide) (by decide) block43504000.checked)
    (cover (a := 43629000) (W := 125000) val17000 (by decide) (by decide) (by decide) block43629000.checked)))))
    (join (join (join (cover (a := 43754000) (W := 125000) val17000 (by decide) (by decide) (by decide) block43754000.checked)
    (cover (a := 43879000) (W := 125000) val17000 (by decide) (by decide) (by decide) block43879000.checked))
    (join (cover (a := 44004000) (W := 125000) val17000 (by decide) (by decide) (by decide) block44004000.checked)
    (join (cover (a := 44129000) (W := 125000) val17000 (by decide) (by decide) (by decide) block44129000.checked)
    (cover (a := 44254000) (W := 125000) val17000 (by decide) (by decide) (by decide) block44254000.checked))))
    (join (join (cover (a := 44379000) (W := 125000) val17000 (by decide) (by decide) (by decide) block44379000.checked)
    (cover (a := 44504000) (W := 125000) val17000 (by decide) (by decide) (by decide) block44504000.checked))
    (join (cover (a := 44629000) (W := 125000) val17000 (by decide) (by decide) (by decide) block44629000.checked)
    (join (cover (a := 44754000) (W := 125000) val17000 (by decide) (by decide) (by decide) block44754000.checked)
    (cover (a := 44879000) (W := 125000) val17000 (by decide) (by decide) (by decide) block44879000.checked))))))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
theorem part360 : Covered 270023999 285023999 :=
  (join (join (join (join (cover (a := 45004000) (W := 125000) val17000 (by decide) (by decide) (by decide) block45004000.checked)
    (cover (a := 45129000) (W := 125000) val17000 (by decide) (by decide) (by decide) block45129000.checked))
    (join (cover (a := 45254000) (W := 125000) val17000 (by decide) (by decide) (by decide) block45254000.checked)
    (join (cover (a := 45379000) (W := 125000) val17000 (by decide) (by decide) (by decide) block45379000.checked)
    (cover (a := 45504000) (W := 125000) val17000 (by decide) (by decide) (by decide) block45504000.checked))))
    (join (join (cover (a := 45629000) (W := 125000) val17000 (by decide) (by decide) (by decide) block45629000.checked)
    (cover (a := 45754000) (W := 125000) val17000 (by decide) (by decide) (by decide) block45754000.checked))
    (join (cover (a := 45879000) (W := 125000) val17000 (by decide) (by decide) (by decide) block45879000.checked)
    (join (cover (a := 46004000) (W := 125000) val17000 (by decide) (by decide) (by decide) block46004000.checked)
    (cover (a := 46129000) (W := 125000) val17000 (by decide) (by decide) (by decide) block46129000.checked)))))
    (join (join (join (cover (a := 46254000) (W := 125000) val17000 (by decide) (by decide) (by decide) block46254000.checked)
    (cover (a := 46379000) (W := 125000) val17000 (by decide) (by decide) (by decide) block46379000.checked))
    (join (cover (a := 46504000) (W := 125000) val17000 (by decide) (by decide) (by decide) block46504000.checked)
    (join (cover (a := 46629000) (W := 125000) val17000 (by decide) (by decide) (by decide) block46629000.checked)
    (cover (a := 46754000) (W := 125000) val17000 (by decide) (by decide) (by decide) block46754000.checked))))
    (join (join (cover (a := 46879000) (W := 125000) val17000 (by decide) (by decide) (by decide) block46879000.checked)
    (cover (a := 47004000) (W := 125000) val17000 (by decide) (by decide) (by decide) block47004000.checked))
    (join (cover (a := 47129000) (W := 125000) val17000 (by decide) (by decide) (by decide) block47129000.checked)
    (join (cover (a := 47254000) (W := 125000) val17000 (by decide) (by decide) (by decide) block47254000.checked)
    (cover (a := 47379000) (W := 125000) val17000 (by decide) (by decide) (by decide) block47379000.checked))))))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
theorem part380 : Covered 285023999 300023999 :=
  (join (join (join (join (cover (a := 47504000) (W := 125000) val17000 (by decide) (by decide) (by decide) block47504000.checked)
    (cover (a := 47629000) (W := 125000) val17000 (by decide) (by decide) (by decide) block47629000.checked))
    (join (cover (a := 47754000) (W := 125000) val17000 (by decide) (by decide) (by decide) block47754000.checked)
    (join (cover (a := 47879000) (W := 125000) val17000 (by decide) (by decide) (by decide) block47879000.checked)
    (cover (a := 48004000) (W := 125000) val17000 (by decide) (by decide) (by decide) block48004000.checked))))
    (join (join (cover (a := 48129000) (W := 125000) val20002 (by decide) (by decide) (by decide) block48129000.checked)
    (cover (a := 48254000) (W := 125000) val20002 (by decide) (by decide) (by decide) block48254000.checked))
    (join (cover (a := 48379000) (W := 125000) val20002 (by decide) (by decide) (by decide) block48379000.checked)
    (join (cover (a := 48504000) (W := 125000) val20002 (by decide) (by decide) (by decide) block48504000.checked)
    (cover (a := 48629000) (W := 125000) val20002 (by decide) (by decide) (by decide) block48629000.checked)))))
    (join (join (join (cover (a := 48754000) (W := 125000) val20002 (by decide) (by decide) (by decide) block48754000.checked)
    (cover (a := 48879000) (W := 125000) val20002 (by decide) (by decide) (by decide) block48879000.checked))
    (join (cover (a := 49004000) (W := 125000) val20002 (by decide) (by decide) (by decide) block49004000.checked)
    (join (cover (a := 49129000) (W := 125000) val20002 (by decide) (by decide) (by decide) block49129000.checked)
    (cover (a := 49254000) (W := 125000) val20002 (by decide) (by decide) (by decide) block49254000.checked))))
    (join (join (cover (a := 49379000) (W := 125000) val20002 (by decide) (by decide) (by decide) block49379000.checked)
    (cover (a := 49504000) (W := 125000) val20002 (by decide) (by decide) (by decide) block49504000.checked))
    (join (cover (a := 49629000) (W := 125000) val20002 (by decide) (by decide) (by decide) block49629000.checked)
    (join (cover (a := 49754000) (W := 125000) val20002 (by decide) (by decide) (by decide) block49754000.checked)
    (cover (a := 49879000) (W := 125000) val20002 (by decide) (by decide) (by decide) block49879000.checked))))))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
theorem part400 : Covered 300023999 315023999 :=
  (join (join (join (join (cover (a := 50004000) (W := 125000) val20002 (by decide) (by decide) (by decide) block50004000.checked)
    (cover (a := 50129000) (W := 125000) val20002 (by decide) (by decide) (by decide) block50129000.checked))
    (join (cover (a := 50254000) (W := 125000) val20002 (by decide) (by decide) (by decide) block50254000.checked)
    (join (cover (a := 50379000) (W := 125000) val20002 (by decide) (by decide) (by decide) block50379000.checked)
    (cover (a := 50504000) (W := 125000) val20002 (by decide) (by decide) (by decide) block50504000.checked))))
    (join (join (cover (a := 50629000) (W := 125000) val20002 (by decide) (by decide) (by decide) block50629000.checked)
    (cover (a := 50754000) (W := 125000) val20002 (by decide) (by decide) (by decide) block50754000.checked))
    (join (cover (a := 50879000) (W := 125000) val20002 (by decide) (by decide) (by decide) block50879000.checked)
    (join (cover (a := 51004000) (W := 125000) val20002 (by decide) (by decide) (by decide) block51004000.checked)
    (cover (a := 51129000) (W := 125000) val20002 (by decide) (by decide) (by decide) block51129000.checked)))))
    (join (join (join (cover (a := 51254000) (W := 125000) val20002 (by decide) (by decide) (by decide) block51254000.checked)
    (cover (a := 51379000) (W := 125000) val20002 (by decide) (by decide) (by decide) block51379000.checked))
    (join (cover (a := 51504000) (W := 125000) val20002 (by decide) (by decide) (by decide) block51504000.checked)
    (join (cover (a := 51629000) (W := 125000) val20002 (by decide) (by decide) (by decide) block51629000.checked)
    (cover (a := 51754000) (W := 125000) val20002 (by decide) (by decide) (by decide) block51754000.checked))))
    (join (join (cover (a := 51879000) (W := 125000) val20002 (by decide) (by decide) (by decide) block51879000.checked)
    (cover (a := 52004000) (W := 125000) val20002 (by decide) (by decide) (by decide) block52004000.checked))
    (join (cover (a := 52129000) (W := 125000) val20002 (by decide) (by decide) (by decide) block52129000.checked)
    (join (cover (a := 52254000) (W := 125000) val20002 (by decide) (by decide) (by decide) block52254000.checked)
    (cover (a := 52379000) (W := 125000) val20002 (by decide) (by decide) (by decide) block52379000.checked))))))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
theorem part420 : Covered 315023999 330023999 :=
  (join (join (join (join (cover (a := 52504000) (W := 125000) val20002 (by decide) (by decide) (by decide) block52504000.checked)
    (cover (a := 52629000) (W := 125000) val20002 (by decide) (by decide) (by decide) block52629000.checked))
    (join (cover (a := 52754000) (W := 125000) val20002 (by decide) (by decide) (by decide) block52754000.checked)
    (join (cover (a := 52879000) (W := 125000) val20002 (by decide) (by decide) (by decide) block52879000.checked)
    (cover (a := 53004000) (W := 125000) val20002 (by decide) (by decide) (by decide) block53004000.checked))))
    (join (join (cover (a := 53129000) (W := 125000) val20002 (by decide) (by decide) (by decide) block53129000.checked)
    (cover (a := 53254000) (W := 125000) val20002 (by decide) (by decide) (by decide) block53254000.checked))
    (join (cover (a := 53379000) (W := 125000) val20002 (by decide) (by decide) (by decide) block53379000.checked)
    (join (cover (a := 53504000) (W := 125000) val20002 (by decide) (by decide) (by decide) block53504000.checked)
    (cover (a := 53629000) (W := 125000) val20002 (by decide) (by decide) (by decide) block53629000.checked)))))
    (join (join (join (cover (a := 53754000) (W := 125000) val20002 (by decide) (by decide) (by decide) block53754000.checked)
    (cover (a := 53879000) (W := 125000) val20002 (by decide) (by decide) (by decide) block53879000.checked))
    (join (cover (a := 54004000) (W := 125000) val20002 (by decide) (by decide) (by decide) block54004000.checked)
    (join (cover (a := 54129000) (W := 125000) val20002 (by decide) (by decide) (by decide) block54129000.checked)
    (cover (a := 54254000) (W := 125000) val20002 (by decide) (by decide) (by decide) block54254000.checked))))
    (join (join (cover (a := 54379000) (W := 125000) val20002 (by decide) (by decide) (by decide) block54379000.checked)
    (cover (a := 54504000) (W := 125000) val20002 (by decide) (by decide) (by decide) block54504000.checked))
    (join (cover (a := 54629000) (W := 125000) val20002 (by decide) (by decide) (by decide) block54629000.checked)
    (join (cover (a := 54754000) (W := 125000) val20002 (by decide) (by decide) (by decide) block54754000.checked)
    (cover (a := 54879000) (W := 125000) val20002 (by decide) (by decide) (by decide) block54879000.checked))))))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
theorem part440 : Covered 330023999 345023999 :=
  (join (join (join (join (cover (a := 55004000) (W := 125000) val20002 (by decide) (by decide) (by decide) block55004000.checked)
    (cover (a := 55129000) (W := 125000) val20002 (by decide) (by decide) (by decide) block55129000.checked))
    (join (cover (a := 55254000) (W := 125000) val20002 (by decide) (by decide) (by decide) block55254000.checked)
    (join (cover (a := 55379000) (W := 125000) val20002 (by decide) (by decide) (by decide) block55379000.checked)
    (cover (a := 55504000) (W := 125000) val20002 (by decide) (by decide) (by decide) block55504000.checked))))
    (join (join (cover (a := 55629000) (W := 125000) val20002 (by decide) (by decide) (by decide) block55629000.checked)
    (cover (a := 55754000) (W := 125000) val20002 (by decide) (by decide) (by decide) block55754000.checked))
    (join (cover (a := 55879000) (W := 125000) val20002 (by decide) (by decide) (by decide) block55879000.checked)
    (join (cover (a := 56004000) (W := 125000) val20002 (by decide) (by decide) (by decide) block56004000.checked)
    (cover (a := 56129000) (W := 125000) val20002 (by decide) (by decide) (by decide) block56129000.checked)))))
    (join (join (join (cover (a := 56254000) (W := 125000) val20002 (by decide) (by decide) (by decide) block56254000.checked)
    (cover (a := 56379000) (W := 125000) val20002 (by decide) (by decide) (by decide) block56379000.checked))
    (join (cover (a := 56504000) (W := 125000) val20002 (by decide) (by decide) (by decide) block56504000.checked)
    (join (cover (a := 56629000) (W := 125000) val20002 (by decide) (by decide) (by decide) block56629000.checked)
    (cover (a := 56754000) (W := 125000) val20002 (by decide) (by decide) (by decide) block56754000.checked))))
    (join (join (cover (a := 56879000) (W := 125000) val20002 (by decide) (by decide) (by decide) block56879000.checked)
    (cover (a := 57004000) (W := 125000) val20002 (by decide) (by decide) (by decide) block57004000.checked))
    (join (cover (a := 57129000) (W := 125000) val20002 (by decide) (by decide) (by decide) block57129000.checked)
    (join (cover (a := 57254000) (W := 125000) val20002 (by decide) (by decide) (by decide) block57254000.checked)
    (cover (a := 57379000) (W := 125000) val20002 (by decide) (by decide) (by decide) block57379000.checked))))))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
theorem part460 : Covered 345023999 360023999 :=
  (join (join (join (join (cover (a := 57504000) (W := 125000) val20002 (by decide) (by decide) (by decide) block57504000.checked)
    (cover (a := 57629000) (W := 125000) val20002 (by decide) (by decide) (by decide) block57629000.checked))
    (join (cover (a := 57754000) (W := 125000) val20002 (by decide) (by decide) (by decide) block57754000.checked)
    (join (cover (a := 57879000) (W := 125000) val20002 (by decide) (by decide) (by decide) block57879000.checked)
    (cover (a := 58004000) (W := 125000) val20002 (by decide) (by decide) (by decide) block58004000.checked))))
    (join (join (cover (a := 58129000) (W := 125000) val20002 (by decide) (by decide) (by decide) block58129000.checked)
    (cover (a := 58254000) (W := 125000) val20002 (by decide) (by decide) (by decide) block58254000.checked))
    (join (cover (a := 58379000) (W := 125000) val20002 (by decide) (by decide) (by decide) block58379000.checked)
    (join (cover (a := 58504000) (W := 125000) val20002 (by decide) (by decide) (by decide) block58504000.checked)
    (cover (a := 58629000) (W := 125000) val20002 (by decide) (by decide) (by decide) block58629000.checked)))))
    (join (join (join (cover (a := 58754000) (W := 125000) val20002 (by decide) (by decide) (by decide) block58754000.checked)
    (cover (a := 58879000) (W := 125000) val20002 (by decide) (by decide) (by decide) block58879000.checked))
    (join (cover (a := 59004000) (W := 125000) val20002 (by decide) (by decide) (by decide) block59004000.checked)
    (join (cover (a := 59129000) (W := 125000) val20002 (by decide) (by decide) (by decide) block59129000.checked)
    (cover (a := 59254000) (W := 125000) val20002 (by decide) (by decide) (by decide) block59254000.checked))))
    (join (join (cover (a := 59379000) (W := 125000) val20002 (by decide) (by decide) (by decide) block59379000.checked)
    (cover (a := 59504000) (W := 125000) val20002 (by decide) (by decide) (by decide) block59504000.checked))
    (join (cover (a := 59629000) (W := 125000) val20002 (by decide) (by decide) (by decide) block59629000.checked)
    (join (cover (a := 59754000) (W := 125000) val20002 (by decide) (by decide) (by decide) block59754000.checked)
    (cover (a := 59879000) (W := 125000) val20002 (by decide) (by decide) (by decide) block59879000.checked))))))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
theorem part480 : Covered 360023999 375023999 :=
  (join (join (join (join (cover (a := 60004000) (W := 125000) val20002 (by decide) (by decide) (by decide) block60004000.checked)
    (cover (a := 60129000) (W := 125000) val20002 (by decide) (by decide) (by decide) block60129000.checked))
    (join (cover (a := 60254000) (W := 125000) val20002 (by decide) (by decide) (by decide) block60254000.checked)
    (join (cover (a := 60379000) (W := 125000) val20002 (by decide) (by decide) (by decide) block60379000.checked)
    (cover (a := 60504000) (W := 125000) val20002 (by decide) (by decide) (by decide) block60504000.checked))))
    (join (join (cover (a := 60629000) (W := 125000) val20002 (by decide) (by decide) (by decide) block60629000.checked)
    (cover (a := 60754000) (W := 125000) val20002 (by decide) (by decide) (by decide) block60754000.checked))
    (join (cover (a := 60879000) (W := 125000) val20002 (by decide) (by decide) (by decide) block60879000.checked)
    (join (cover (a := 61004000) (W := 125000) val20002 (by decide) (by decide) (by decide) block61004000.checked)
    (cover (a := 61129000) (W := 125000) val20002 (by decide) (by decide) (by decide) block61129000.checked)))))
    (join (join (join (cover (a := 61254000) (W := 125000) val20002 (by decide) (by decide) (by decide) block61254000.checked)
    (cover (a := 61379000) (W := 125000) val20002 (by decide) (by decide) (by decide) block61379000.checked))
    (join (cover (a := 61504000) (W := 125000) val20002 (by decide) (by decide) (by decide) block61504000.checked)
    (join (cover (a := 61629000) (W := 125000) val20002 (by decide) (by decide) (by decide) block61629000.checked)
    (cover (a := 61754000) (W := 125000) val20002 (by decide) (by decide) (by decide) block61754000.checked))))
    (join (join (cover (a := 61879000) (W := 125000) val20002 (by decide) (by decide) (by decide) block61879000.checked)
    (cover (a := 62004000) (W := 125000) val20002 (by decide) (by decide) (by decide) block62004000.checked))
    (join (cover (a := 62129000) (W := 125000) val20002 (by decide) (by decide) (by decide) block62129000.checked)
    (join (cover (a := 62254000) (W := 125000) val20002 (by decide) (by decide) (by decide) block62254000.checked)
    (cover (a := 62379000) (W := 125000) val20002 (by decide) (by decide) (by decide) block62379000.checked))))))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
theorem part500 : Covered 375023999 390023999 :=
  (join (join (join (join (cover (a := 62504000) (W := 125000) val20002 (by decide) (by decide) (by decide) block62504000.checked)
    (cover (a := 62629000) (W := 125000) val20002 (by decide) (by decide) (by decide) block62629000.checked))
    (join (cover (a := 62754000) (W := 125000) val20002 (by decide) (by decide) (by decide) block62754000.checked)
    (join (cover (a := 62879000) (W := 125000) val20002 (by decide) (by decide) (by decide) block62879000.checked)
    (cover (a := 63004000) (W := 125000) val20002 (by decide) (by decide) (by decide) block63004000.checked))))
    (join (join (cover (a := 63129000) (W := 125000) val20002 (by decide) (by decide) (by decide) block63129000.checked)
    (cover (a := 63254000) (W := 125000) val20002 (by decide) (by decide) (by decide) block63254000.checked))
    (join (cover (a := 63379000) (W := 125000) val20002 (by decide) (by decide) (by decide) block63379000.checked)
    (join (cover (a := 63504000) (W := 125000) val20002 (by decide) (by decide) (by decide) block63504000.checked)
    (cover (a := 63629000) (W := 125000) val20002 (by decide) (by decide) (by decide) block63629000.checked)))))
    (join (join (join (cover (a := 63754000) (W := 125000) val20002 (by decide) (by decide) (by decide) block63754000.checked)
    (cover (a := 63879000) (W := 125000) val20002 (by decide) (by decide) (by decide) block63879000.checked))
    (join (cover (a := 64004000) (W := 125000) val20002 (by decide) (by decide) (by decide) block64004000.checked)
    (join (cover (a := 64129000) (W := 125000) val20002 (by decide) (by decide) (by decide) block64129000.checked)
    (cover (a := 64254000) (W := 125000) val20002 (by decide) (by decide) (by decide) block64254000.checked))))
    (join (join (cover (a := 64379000) (W := 125000) val20002 (by decide) (by decide) (by decide) block64379000.checked)
    (cover (a := 64504000) (W := 125000) val20002 (by decide) (by decide) (by decide) block64504000.checked))
    (join (cover (a := 64629000) (W := 125000) val20002 (by decide) (by decide) (by decide) block64629000.checked)
    (join (cover (a := 64754000) (W := 125000) val20002 (by decide) (by decide) (by decide) block64754000.checked)
    (cover (a := 64879000) (W := 125000) val20002 (by decide) (by decide) (by decide) block64879000.checked))))))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 32000000 in
theorem part520 : Covered 390023999 400000007 :=
  (join (join (join (cover (a := 65004000) (W := 125000) val20002 (by decide) (by decide) (by decide) block65004000.checked)
    (join (cover (a := 65129000) (W := 125000) val20002 (by decide) (by decide) (by decide) block65129000.checked)
    (cover (a := 65254000) (W := 125000) val20002 (by decide) (by decide) (by decide) block65254000.checked)))
    (join (join (cover (a := 65379000) (W := 125000) val20002 (by decide) (by decide) (by decide) block65379000.checked)
    (cover (a := 65504000) (W := 125000) val20002 (by decide) (by decide) (by decide) block65504000.checked))
    (join (cover (a := 65629000) (W := 125000) val20002 (by decide) (by decide) (by decide) block65629000.checked)
    (cover (a := 65754000) (W := 125000) val20002 (by decide) (by decide) (by decide) block65754000.checked))))
    (join (join (cover (a := 65879000) (W := 125000) val20002 (by decide) (by decide) (by decide) block65879000.checked)
    (join (cover (a := 66004000) (W := 125000) val20002 (by decide) (by decide) (by decide) block66004000.checked)
    (cover (a := 66129000) (W := 125000) val20002 (by decide) (by decide) (by decide) block66129000.checked)))
    (join (join (cover (a := 66254000) (W := 125000) val20002 (by decide) (by decide) (by decide) block66254000.checked)
    (cover (a := 66379000) (W := 125000) val20002 (by decide) (by decide) (by decide) block66379000.checked))
    (join (cover (a := 66504000) (W := 125000) val20002 (by decide) (by decide) (by decide) block66504000.checked)
    (cover (a := 66629000) (W := 37668) val20002 (by decide) (by decide) (by decide) block66629000.checked)))))

theorem total : Covered 0 400000007 :=
  (join (join (join (join first
    (join part0
    part20))
    (join (join part40
    part60)
    (join part80
    part100)))
    (join (join part120
    (join part140
    part160))
    (join (join part180
    part200)
    (join part220
    part240))))
    (join (join (join part260
    (join part280
    part300))
    (join (join part320
    part340)
    (join part360
    part380)))
    (join (join part400
    (join part420
    part440))
    (join (join part460
    part480)
    (join part500
    part520)))))

end Gap250

theorem OMA.solution : OMA.R_OeisA53000_conjecture_R1_H2_R2.H1 := by
  intro x hx
  exact Gap250.total x (Nat.zero_le x) (by omega)
