import OMAReductions.R_Oppermann_oppermann_conjecture_parts_ii_R1
import Mathlib

/-!
# Prime gaps crossing the next square in Oppermann's second interval
Credit: @ordinarybob (Solver B).

For consecutive primes p and q, put k = floor(sqrt(p)) + 1. There
are two remaining estimates. The first bounds q-p by 3k-3, without
using the position within the gaps between squares. The second concerns
only gaps of intermediate length, larger than k+1 but at most 3k-3.
It bounds the excess length by the distance from p to the next square.
Both estimates are necessary, and together they are sufficient.

There is also an unconditional finite bound for the number of indices
x in [N,2N) which fail Oppermann's inequality. Each such index belongs
to one prime gap. Its first N positions are disjoint from those of every
other failed interval in that gap. Summing over the gaps gives
(number of failures) times N squared at most their total squared length.

Theorem 1 of J. Stadlmann, On the mean square gap between primes,
https://arxiv.org/abs/2212.10867, gives exponent 1.23+e for this total.
The proved transfer gives O(N^(0.46+2e)) failed indices per dyadic block.
The external mean-square estimate is used only for this corollary.
-/
namespace SolverBOppermann
open Finset

lemma successor_exists (p : ℕ) : ∃ q : ℕ, p<q ∧ q.Prime := by
  obtain ⟨q,hq,pr⟩ := Nat.exists_infinite_primes (p+1)
  exact ⟨q,hq,pr⟩

lemma successor_spec (p : ℕ) :
    let q := Nat.find (successor_exists p)
    p<q ∧ q.Prime ∧ ∀ r, p<r → r<q → ¬Nat.Prime r := by
  obtain ⟨lt,pr⟩ := Nat.find_spec (successor_exists p)
  exact ⟨lt,pr,fun r hr hq rp => (Nat.find_min (successor_exists p) hq) ⟨hr,rp⟩⟩

lemma square_composite {x : ℕ} (hx : 1 < x) : ¬Nat.Prime (x^2) := by
  intro prime
  have dv : x ∣ x^2 := ⟨x,by ring⟩
  rcases (Nat.dvd_prime prime).mp dv with one|big
  · omega
  · nlinarith

lemma oblong_composite {x : ℕ} (hx : 1<x) : ¬Nat.Prime (x*(x+1)) := by
  intro prime
  rcases (Nat.dvd_prime prime).mp (dvd_mul_right x (x+1)) with one|big
  · omega
  · nlinarith

lemma square_bracket {x : ℕ} (hx : 2 ≤ x) :
    let p := Nat.findGreatest Nat.Prime (x^2)
    let q := Nat.find (successor_exists p)
    p.Prime ∧ p<x^2 ∧ x^2<q ∧ q.Prime ∧ ∀ r, p<r → r<q → ¬Nat.Prime r := by
  let p := Nat.findGreatest Nat.Prime (x^2)
  let q := Nat.find (successor_exists p)
  have pp : p.Prime := Nat.findGreatest_spec (show 2 ≤ x^2 by nlinarith) Nat.prime_two
  have ub : p ≤ x^2 := Nat.findGreatest_le _
  have lt : p<x^2 := lt_of_le_of_ne ub (fun eq => square_composite (by omega) (eq ▸ pp))
  obtain ⟨pq,qp,no⟩ := successor_spec p
  change p<q at pq
  change q.Prime at qp
  have qr : x^2<q := by
    by_contra! small
    exact (Nat.findGreatest_is_greatest (P:=Nat.Prime) pq small) qp
  exact ⟨pp,lt,qr,qp,no⟩

lemma anchor : Nat.Prime 1000003 := by norm_num1

/-- Past the previously settled range the square-bracketing prime is past 1000 squared. -/
lemma anchored {x : ℕ} (hx : 1000<x) : 1000^2 < Nat.findGreatest Nat.Prime (x^2) := by
  have b : 1000003 ≤ x^2 := by nlinarith
  have a := Nat.le_findGreatest b anchor
  norm_num
  omega

/-- Suppose the requested prime exists for every x>1000. Every large prime
gap then has a phase-independent length bound, and a stronger bound depending
on the location of its left endpoint below the next square. -/
theorem necessary (hit : ∀ x : ℕ, 1000<x → ∃ r ∈ Ioo (x^2) (x*(x+1)), r.Prime)
    {p q : ℕ} (pp : p.Prime) (large : 1000^2<p) (pq : p<q)
    (empty : ∀ r, p<r → r<q → ¬Nat.Prime r) :
    let k := p.sqrt+1
    q-p ≤ 3*k-3 ∧ q-p < (k^2-p)+k := by
  let k := p.sqrt+1
  have low : 1000 < k := by
    have h : 1000 ≤ p.sqrt := Nat.le_sqrt.mpr (by nlinarith)
    dsimp [k];omega
  have pk : p<k^2 := Nat.lt_succ_sqrt' p
  have prev : (p.sqrt)^2 < p := by
    have le := Nat.sqrt_mul_sqrt_lt_succ' p
    have spos : 1<p.sqrt := by dsimp [k] at low;omega
    by_contra! no
    have eq : p.sqrt^2=p := by omega
    exact square_composite spos (eq.symm ▸ pp)
  obtain ⟨r,rb,rp⟩ := hit k low
  obtain ⟨kl,ku⟩ := mem_Ioo.mp rb
  have qr : q ≤ r := le_of_not_gt (fun lt => empty r (pk.trans kl) lt rp)
  have z : q < k^2+k := by nlinarith only [qr,ku]
  have diff : p+(q-p)=q := by omega
  have other : p+(k^2-p)=k^2 := by omega
  have g : q-p+3 ≤ 3*k := by dsimp [k] at z ⊢; nlinarith only [prev,z,diff]
  change q-p ≤ 3*k-3 ∧ q-p < (k^2-p)+k
  exact ⟨by omega,by omega⟩

lemma safe_short {p q k : ℕ} (qp : q.Prime) (pk : p<k^2) (hk : 1<k)
    (pq : p<q) (short : q-p ≤ k+1) : q < k*(k+1) := by
  have z : q ≤ k^2+k := by omega
  have ub : q ≤ k*(k+1) := by nlinarith only [z]
  exact lt_of_le_of_ne ub (fun eq => oblong_composite hk (eq ▸ qp))

end SolverBOppermann

namespace SolverBOppermann
open Finset

/-- Each failed square interval in a fixed gap contributes N disjoint
integer positions. One such interval also forces the gap to have length N. -/
lemma gap_packing (N p q : ℕ) (T : Finset ℕ)
    (bounds : ∀ x ∈ T, N ≤ x ∧ p ≤ x^2 ∧ x^2+N ≤ q) :
    T.card*N^2 ≤ (q-p)^2 := by
  classical
  let f := fun z : ℕ × ℕ => z.1^2+z.2
  have into : Set.MapsTo f (T ×ˢ range N : Finset (ℕ×ℕ)) (Ico p q : Finset ℕ) := by
    rintro ⟨x,i⟩ mem
    obtain ⟨hx,hi⟩ := mem_product.mp mem
    obtain ⟨_,low,hi'⟩ := bounds x hx
    have il := mem_range.mp hi
    exact mem_Ico.mpr ⟨by dsimp [f];omega,by dsimp [f];omega⟩
  have gap {x y : ℕ} (nx : N ≤ x) (xy : x<y) : x^2+N ≤ y^2 := by
    have s := Nat.pow_le_pow_left (show x+1≤y by omega) 2
    nlinarith only [s,nx]
  have inj : Set.InjOn f (T ×ˢ range N : Finset (ℕ×ℕ)) := by
    rintro ⟨x,i⟩ xi ⟨y,j⟩ yj eq
    obtain ⟨hx,hi⟩ := mem_product.mp xi
    obtain ⟨hy,hj⟩ := mem_product.mp yj
    change x^2+i=y^2+j at eq
    have il := mem_range.mp hi
    have jl := mem_range.mp hj
    rcases lt_trichotomy x y with h|rfl|h
    · have := gap (x:=x) (y:=y) (bounds x hx).1 h;omega
    · have eq' : i=j := by omega
      rw [eq']
    · have := gap (x:=y) (y:=x) (bounds y hy).1 h;omega
  have card := card_le_card_of_injOn f into inj
  rw [card_product,card_range,Nat.card_Ico] at card
  by_cases em : T=∅
  · simp [em]
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr em
  obtain ⟨_,lo,hi⟩ := bounds x hx
  have big : N ≤ q-p := by omega
  simpa only [pow_two,Nat.mul_assoc] using Nat.mul_le_mul card big

end SolverBOppermann

namespace SolverBOppermann
open Finset

/-- The second moment of prime gaps controls the number of failures in a
dyadic block, including when several failed intervals occupy one long gap. -/
theorem exceptional_count (N : ℕ) (hN : 2 ≤ N) :
    let F := (Ico N (2*N)).filter (fun x => ((Ioo (x^2) (x*(x+1))).filter Nat.Prime).card = 0)
    let primes := (range ((2*N)^2+1)).filter Nat.Prime
    F.card*N^2 ≤ ∑ p ∈ primes, (Nat.find (successor_exists p)-p)^2 := by

  let F := (Ico N (2*N)).filter (fun x => ((Ioo (x^2) (x*(x+1))).filter Nat.Prime).card = 0)
  let primes := (range ((2*N)^2+1)).filter Nat.Prime
  let label := fun x : ℕ => Nat.findGreatest Nat.Prime (x^2)
  let q := fun p : ℕ => Nat.find (successor_exists p)
  have size (x : ℕ) (hx : x ∈ F) : N ≤ x ∧ x<2*N := mem_Ico.mp (mem_filter.mp hx).1
  have dest (x : ℕ) (hx : x ∈ F) : label x ∈ primes := by
    obtain ⟨lo,hi⟩ := size x hx
    have br := square_bracket (x:=x) (hN.trans lo)
    have strict := br.2.1
    have sq := Nat.pow_le_pow_left hi.le 2
    exact mem_filter.mpr ⟨mem_range.mpr (by change Nat.findGreatest Nat.Prime (x^2) < _;omega),br.1⟩
  have fiber (p : ℕ) : (F.filter (fun x => label x=p)).card*N^2 ≤ (q p-p)^2 := by
    apply gap_packing
    intro x hx
    obtain ⟨xf,bel⟩ := mem_filter.mp hx
    obtain ⟨lo,_⟩ := size x xf
    have bad := (mem_filter.mp xf).2
    obtain ⟨_,pl,qr,qp,_⟩ := square_bracket (x:=x) (hN.trans lo)
    change label x<x^2 at pl
    change x^2<q (label x) at qr
    change (q (label x)).Prime at qp
    rw [bel] at pl qr qp
    have stop : x*(x+1) ≤ q p := le_of_not_gt (fun lt => (card_ne_zero.mpr ⟨q p,mem_filter.mpr ⟨mem_Ioo.mpr ⟨qr,lt⟩,qp⟩⟩) bad)
    refine ⟨lo,pl.le,?_⟩
    nlinarith only [stop,lo]
  have count : F.card=∑ p ∈ primes, (F.filter (fun x => label x=p)).card :=
    card_eq_sum_card_fiberwise dest
  change F.card*N^2 ≤ ∑ p ∈ primes, (q p-p)^2
  rw [count,sum_mul]
  exact sum_le_sum (fun p _ => fiber p)

/-- Substitute any pointwise mean-square bound at X=(2N)^2. In particular,
Stadlmann's exponent 1.23+e yields exponent 0.46+2e for the failed indices. -/
theorem moment_transfer (N : ℕ) (hN : 2 ≤ N) (a C : ℝ)
    (moment : (∑ p ∈ (range ((2*N)^2+1)).filter Nat.Prime,
       ((Nat.find (successor_exists p)-p:ℕ):ℝ)^2) ≤ C*((2*(N:ℝ))^2)^a) :
    (((Ico N (2*N)).filter (fun x => ((Ioo (x^2) (x*(x+1))).filter Nat.Prime).card = 0)).card : ℝ) ≤
       (C*4^a)*(N:ℝ)^(2*a-2) := by
  let E := ((Ico N (2*N)).filter (fun x => ((Ioo (x^2) (x*(x+1))).filter Nat.Prime).card = 0)).card
  have npos : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have raw := exceptional_count N hN
  have c : (E:ℝ)*(N:ℝ)^2 ≤ ∑ p ∈ (range ((2*N)^2+1)).filter Nat.Prime,
      ((Nat.find (successor_exists p)-p:ℕ):ℝ)^2 := by exact_mod_cast raw
  have h := c.trans moment
  have rewritePower : ((2*(N:ℝ))^2)^a = 4^a*(N:ℝ)^(2*a) := by
    rw [show (2*(N:ℝ))^2=4*(N:ℝ)^2 by ring,Real.mul_rpow (by norm_num) (sq_nonneg _)]
    rw [←Real.rpow_natCast (N:ℝ) 2,←Real.rpow_mul npos.le]
    norm_num
  rw [rewritePower] at h
  change (E:ℝ) ≤ (C*4^a)*(N:ℝ)^(2*a-2)
  have endPower : (N:ℝ)^(2*a-2)*(N:ℝ)^2 = (N:ℝ)^(2*a) := by
    rw [←Real.rpow_natCast (N:ℝ) 2,←Real.rpow_add npos]
    congr 1 <;> ring
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos npos)
  rw [mul_assoc,endPower,mul_assoc]
  exact h

end SolverBOppermann

namespace OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R3
open Finset SolverBOppermann

/-- A square-root length bound independent of the distance to the next square. -/
def H1 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → 1000^2<p → p<q →
    (∀ r, p<r → r<q → ¬Nat.Prime r) →
    q-p ≤ 3*(p.sqrt+1)-3

/-- Only intermediate gaps need a square-position estimate. -/
def H2 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → 1000^2<p → p<q →
    (∀ r, p<r → r<q → ¬Nat.Prime r) → let k := p.sqrt+1
    k+1<q-p → q-p ≤ 3*k-3 → q-p < (k^2-p)+k

theorem main : H1 → H2 → OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1.H2 := by
  intro coarse phase x large
  let p := Nat.findGreatest Nat.Prime (x^2)
  let q := Nat.find (successor_exists p)
  let k := p.sqrt+1
  obtain ⟨pp,px,xq,qp,empty⟩ := square_bracket (x:=x) (by omega)
  change p<x^2 at px
  change x^2<q at xq
  have pq : p<q := px.trans xq
  have after : 1000^2 < p := anchored large
  have kx : k ≤ x := Nat.sqrt_lt'.mpr px
  have pk : p<k^2 := Nat.lt_succ_sqrt' p
  have kp : 1<k := by
    have : 1000 ≤ p.sqrt := Nat.le_sqrt.mpr (by nlinarith only [after])
    dsimp [k];omega
  have upper : q < k*(k+1) := by
    by_cases h : q-p ≤ k+1
    · exact safe_short qp pk kp pq h
    have cap := coarse p q pp qp after pq empty
    have gap := phase p q pp qp after pq empty (Nat.lt_of_not_ge h) cap
    change q-p < (k^2-p)+k at gap
    have eq : p+(q-p)=q := by omega
    have sq : p+(k^2-p)=k^2 := by omega
    nlinarith only [gap,eq,sq]
  exact ⟨q,mem_Ioo.mpr ⟨xq,upper.trans_le (Nat.mul_le_mul kx (by omega))⟩,qp⟩

/-- The split loses no information. Both remaining estimates are also
necessary consequences of the stated interval conjecture. -/
theorem converse (hit : ∀ x : ℕ, 1000<x → ∃ p ∈ Ioo (x^2) (x*(x+1)), Nat.Prime p) : H1 ∧ H2 := by
  constructor
  · intro p q pp _ large pq empty
    exact (necessary hit pp large pq empty).1
  · intro p q pp _ large pq empty k short cap
    exact (necessary hit pp large pq empty).2

end OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R3