import OMAReductions.R_OeisA247824_conjecture_1_R1_H1_R1_H3_R1
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.Count
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Twelve local prime-counting intervals for indices 201001 through 400000

For every input the search found a partner satisfying p_m+p_n=q*(m+n).
The 199000 recovered partners lie in the twelve specified intervals.
Their lengths are at most 36891073, even though the largest partner prime
is 554908861103. Absolute counts are needed only at the interval endpoints
specified in H1. All partner and input checks in H2 are differences of local
ranks. H3 proves the bounded primorial predicate computes the right counts.

The search matched p_m-q*m to q*n-p_n, using segmented sieves around
x-q*pi(x)=q*n-p_n for remote partners. Independent Lehmer counts confirmed
all 790 partners beyond the first 50000000 prime indices.
The endpoint certificate below counts rough numbers at cube-root cutoffs and subtracts semiprimes. Every prime-count lookup is at most 67520065.
The first nontrivial partner anchor is proved unconditionally: there are 803442 primes below 12251549.
The next partner anchor is certified as well: exactly 1998754 primes lie below 32431181.
Both input rank anchors are proved. The endpoint inputs 201001 and 400000 have certified partners 294281 and 803476, respectively.
The theorem first_window gives explicit divisibility witnesses for all 128 inputs from 201001 through 201128.
For n=201023 and n=201089 the partners are m=28048457 and m=70883561, with quotients 19 and 20.
Their partner primes, 533974901 and 1418926807, have absolute ranks proved by the two sieve certificates.
Source: https://oeis.org/A247824
-/
namespace A247824EndpointCounts

private theorem least_product {p q : ℕ} (left : p.Prime) (right : q.Prime) (ord : p ≤ q) :
    (p*q).minFac=p := by
  apply le_antisymm (Nat.minFac_le_of_dvd left.two_le (dvd_mul_right p q))
  have hp := left.two_le
  have hq := right.two_le
  have fac := Nat.minFac_prime (by nlinarith : p*q ≠ 1)
  rcases fac.dvd_mul.mp (Nat.minFac_dvd (p*q)) with h|h
  · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq fac left).mp h).symm
  · exact ord.trans_eq ((Nat.prime_dvd_prime_iff_eq fac right).mp h).symm

private theorem rough_composite {c x n : ℕ} (room : x < (c+1)^3) (lo : 2 ≤ n) (hi : n ≤ x)
    (rough : c < n.minFac) (composite : ¬n.Prime) :
    ∃ p q : ℕ, c < p ∧ p.Prime ∧ q.Prime ∧ p ≤ q ∧ p ≤ x.sqrt ∧ n=p*q := by
  let p := n.minFac
  let q := n/p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have ord : p ≤ q := Nat.minFac_le_div (by omega) composite
  have prod : p*q=n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have pq : q.Prime := by
    by_contra bad
    have q2 := hp.two_le.trans ord
    have fac := Nat.minFac_prime (by omega : q ≠ 1)
    have dvd : q.minFac∣n := prod ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd q) p
    have lb : p ≤ q.minFac := Nat.minFac_le_of_dvd fac.two_le dvd
    have sq := (Nat.pow_le_pow_left lb 2).trans (Nat.minFac_sq_le_self (by omega : 0 < q) bad)
    have cube : (c+1)^3 ≤ p^3 := Nat.pow_le_pow_left rough 3
    have pp : p^3 ≤ p*q := by simpa only [pow_succ, pow_one, Nat.mul_comm p q] using Nat.mul_le_mul_right p sq
    omega
  have sqrt : p ≤ x.sqrt := Nat.le_sqrt'.mpr ((Nat.minFac_sq_le_self (by omega) composite).trans hi)
  exact ⟨p,q,rough,hp,pq,ord,sqrt,prod.symm⟩

private theorem product_composite {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : ¬(p*q).Prime := by
  intro prime
  have two := hp.two_le
  have other := hq.two_le
  rcases (Nat.dvd_prime prime).mp (dvd_mul_right p q) with h|h <;> nlinarith

private def primeInterval (a b : ℕ) : Finset ℕ := (Finset.Icc a b).filter Nat.Prime

private theorem primeInterval_size {a b : ℕ} (within : a ≤ b+1) :
    (primeInterval a b).card+Nat.count Nat.Prime a=Nat.count Nat.Prime (b+1) := by
  rw [Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range]
  let A := (Finset.range a).filter Nat.Prime
  let B := (Finset.range (b+1)).filter Nat.Prime
  have sub : A ⊆ B := by
    intro t ht
    obtain ⟨bound,pr⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp bound).trans_le within),pr⟩
  have diff : B\A=primeInterval a b := by
    ext t
    simp only [A,B,primeInterval,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_range,Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hi,pr⟩,abs⟩
      exact ⟨⟨by by_contra h; exact abs ⟨by omega,pr⟩,by omega⟩,pr⟩
    · rintro ⟨⟨lo,hi⟩,pr⟩
      exact ⟨⟨by omega,pr⟩,fun h => by omega⟩
  simpa only [diff] using Finset.card_sdiff_add_card_eq_card sub

private theorem semiprime_count (c x : ℕ) (room : x < (c+1)^3) :
    ((Finset.Icc 2 x).filter (fun n => c < n.minFac ∧ ¬n.Prime)).card =
      ∑ p ∈ primeInterval (c+1) x.sqrt, (primeInterval p (x/p)).card := by
  let P := primeInterval (c+1) x.sqrt
  let Q := fun p : ℕ => primeInterval p (x/p)
  change _ = ∑ p ∈ P, (Q p).card
  rw [← Finset.card_sigma P Q]
  symm
  apply Finset.card_bij (fun z _ => z.1*z.2)
  · intro z hz
    obtain ⟨hp,hq⟩ := Finset.mem_sigma.mp hz
    obtain ⟨ip,pp⟩ := Finset.mem_filter.mp hp
    obtain ⟨iq,qp⟩ := Finset.mem_filter.mp hq
    obtain ⟨rough,small⟩ := Finset.mem_Icc.mp ip
    obtain ⟨ord,upper⟩ := Finset.mem_Icc.mp iq
    have lo := pp.two_le
    have qlo := qp.two_le
    have lim : z.1*z.2 ≤ x := by simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le pp.pos).mp upper
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith,lim⟩,
      by rw [least_product pp qp ord]; omega,product_composite pp qp⟩
  · rintro ⟨p,q⟩ h ⟨p',q'⟩ h' eq
    obtain ⟨a,b⟩ := Finset.mem_sigma.mp h
    obtain ⟨a',b'⟩ := Finset.mem_sigma.mp h'
    obtain ⟨_,pp⟩ := Finset.mem_filter.mp a
    obtain ⟨ord,qp⟩ := Finset.mem_filter.mp b
    obtain ⟨_,pp'⟩ := Finset.mem_filter.mp a'
    obtain ⟨ord',qp'⟩ := Finset.mem_filter.mp b'
    change p*q=p'*q' at eq
    have same := congrArg Nat.minFac eq
    rw [least_product pp qp (Finset.mem_Icc.mp ord).1,least_product pp' qp' (Finset.mem_Icc.mp ord').1] at same
    change p=p' at same
    subst p'
    have sameq := Nat.eq_of_mul_eq_mul_left pp.pos eq
    subst q'
    rfl
  · intro n hn
    obtain ⟨interval,rough,comp⟩ := Finset.mem_filter.mp hn
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp interval
    obtain ⟨p,q,cp,pp,qp,ord,small,prod⟩ := rough_composite room lo hi rough comp
    refine ⟨⟨p,q⟩,Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨cp,small⟩,pp⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ord,?_⟩,qp⟩⟩,prod.symm⟩
    exact (Nat.le_div_iff_mul_le pp.pos).mpr (by simpa only [Nat.mul_comm q p,←prod] using hi)

private def roughCount (c x : ℕ) : ℕ :=
  1+((Finset.Icc 2 x).filter (fun n => c < n.minFac)).card

private theorem meissel_rank {c x : ℕ} (positive : 0 < c) (within : c ≤ x) (room : x < (c+1)^3) :
    Nat.count Nat.Prime (x+1)+1+
      ∑ p ∈ primeInterval (c+1) x.sqrt,
        (Nat.count Nat.Prime (x/p+1)-Nat.count Nat.Prime p)
      = roughCount c x+Nat.count Nat.Prime (c+1) := by
  let R := (Finset.Icc 2 x).filter (fun n => c < n.minFac)
  let P := primeInterval (c+1) x
  let S := (Finset.Icc 2 x).filter (fun n => c < n.minFac ∧ ¬n.Prime)
  have primes : R.filter Nat.Prime=P := by
    ext n
    simp only [R,P,primeInterval,Finset.mem_filter,Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨_,hi⟩,above⟩,pr⟩
      rw [pr.minFac_eq] at above
      exact ⟨⟨above,hi⟩,pr⟩
    · rintro ⟨⟨above,hi⟩,pr⟩
      exact ⟨⟨⟨pr.two_le,hi⟩,pr.minFac_eq.symm ▸ above⟩,pr⟩
  have composites : R.filter (fun n => ¬n.Prime)=S := by
    ext n
    simp only [R,S,Finset.mem_filter,and_assoc]
  have part := Finset.card_filter_add_card_filter_not (s:=R) Nat.Prime
  rw [primes,composites] at part
  have absolute := primeInterval_size (a:=c+1) (b:=x) (by omega)
  have pair : S.card = ∑ p ∈ primeInterval (c+1) x.sqrt,
      (Nat.count Nat.Prime (x/p+1)-Nat.count Nat.Prime p) := by
    rw [semiprime_count c x room]
    apply Finset.sum_congr rfl
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have bounds := Finset.mem_Icc.mp hp'.1
    have sq := Nat.le_sqrt'.mp bounds.2
    have low : p ≤ x/p := (Nat.le_div_iff_mul_le hp'.2.pos).mpr (by simpa [pow_two] using sq)
    have counts := primeInterval_size (a:=p) (b:=x/p) (by omega)
    omega
  change Nat.count Nat.Prime (x+1)+1+_ = (1+R.card)+Nat.count Nat.Prime (c+1)
  change P.card+Nat.count Nat.Prime (c+1)=Nat.count Nat.Prime (x+1) at absolute
  omega

private def survivors (primes : Finset ℕ) (x : ℕ) : Finset ℕ :=
  (Finset.Icc 1 x).filter (fun n => ∀ p∈primes, ¬ p∣n)

private theorem sieve_step {p x : ℕ} (P : Finset ℕ) (newPrime : p.Prime) (fresh : p∉P)
    (valid : ∀ q∈P, q.Prime) :
    (survivors P x).card=(survivors (insert p P) x).card+(survivors P (x/p)).card := by
  let A := survivors P x
  let B := survivors (insert p P) x
  let C := survivors P (x/p)
  have sub : B⊆A := by
    intro n hn
    obtain ⟨bounds,ok⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨bounds,fun q hq => ok q (Finset.mem_insert_of_mem hq)⟩
  have card : C.card=(A\B).card := by
    apply Finset.card_bij (fun k _ => p*k)
    · intro k hk
      obtain ⟨bounds,avoid⟩ := Finset.mem_filter.mp hk
      obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp bounds
      have endp : p*k ≤ x := by simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le newPrime.pos).mp hi
      have start : 1 ≤ p*k := Nat.mul_pos newPrime.pos lo
      have safe : p*k∈A := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨start,endp⟩,by
        intro q hq h
        rcases (valid q hq).dvd_mul.mp h with h|h
        · have eq := (Nat.prime_dvd_prime_iff_eq (valid q hq) newPrime).mp h
          exact fresh (eq ▸ hq)
        · exact avoid q hq h⟩
      exact Finset.mem_sdiff.mpr ⟨safe,fun hb =>
        (Finset.mem_filter.mp hb).2 p (Finset.mem_insert_self _ _) (dvd_mul_right p k)⟩
    · intro i _ j _ eq
      exact Nat.eq_of_mul_eq_mul_left newPrime.pos eq
    · intro n hn
      obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hn
      obtain ⟨interval,clear⟩ := Finset.mem_filter.mp ha
      have dvd : p∣n := by
        by_contra none
        apply hb
        refine Finset.mem_filter.mpr ⟨interval,?_⟩
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl|h
        · exact none
        · exact clear _ h
      obtain ⟨k,rfl⟩ := dvd
      have bounds := Finset.mem_Icc.mp interval
      have hi : k ≤ x/p := (Nat.le_div_iff_mul_le newPrime.pos).mpr (by simpa [Nat.mul_comm] using bounds.2)
      have lo : 1 ≤ k := by
        cases k with
        | zero => simpa using bounds.1
        | succ k => omega
      refine ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo,hi⟩,?_⟩,rfl⟩
      intro q hq h
      exact clear q hq (dvd_mul_of_dvd_right h p)
  have sum := Finset.card_sdiff_add_card_eq_card sub
  rw [←card] at sum
  change A.card=B.card+C.card
  omega

private theorem survivors_at_cutoff {c x : ℕ} (positive : 0 < x) :
    (survivors (primeInterval 2 c) x).card=roughCount c x := by
  let R := (Finset.Icc 2 x).filter (fun n => c < n.minFac)
  have one : 1∉R := by simp [R]
  have eq : survivors (primeInterval 2 c) x=insert 1 R := by
    apply Finset.ext
    intro n
    constructor
    · intro hn
      obtain ⟨range,ok⟩ := Finset.mem_filter.mp hn
      obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp range
      apply Finset.mem_insert.mpr
      by_cases eq : n=1
      · exact Or.inl eq
      · right
        have prime := Nat.minFac_prime eq
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hi⟩,?_⟩
        by_contra small
        exact ok n.minFac (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨prime.two_le,by omega⟩,prime⟩) (Nat.minFac_dvd n)
    · intro hn
      apply Finset.mem_filter.mpr
      rcases Finset.mem_insert.mp hn with rfl|hn
      · refine ⟨Finset.mem_Icc.mpr ⟨by decide,positive⟩,?_⟩
        intro q h dvd
        exact (Finset.mem_filter.mp h).2.ne_one (Nat.dvd_one.mp dvd)
      · obtain ⟨range,big⟩ := Finset.mem_filter.mp hn
        obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp range
        refine ⟨Finset.mem_Icc.mpr ⟨by omega,hi⟩,?_⟩
        intro p hp dvd
        obtain ⟨prange,prime⟩ := Finset.mem_filter.mp hp
        have lim := (Finset.mem_Icc.mp prange).2
        have mine := Nat.minFac_le_of_dvd prime.two_le dvd
        omega
  change _=1+R.card
  rw [eq,Finset.card_insert_of_notMem one,Nat.add_comm]

private def phiEval : List ℕ → ℕ → ℕ
  | [], x => x
  | p::ps, x => phiEval ps x - phiEval ps (x/p)

private theorem phiEval_sound (ps : List ℕ) (distinct : ps.Nodup)
    (prime : ∀ p∈ps, Nat.Prime p) (x : ℕ) :
    phiEval ps x=(survivors ps.toFinset x).card := by
  induction ps generalizing x with
  | nil =>
    simp [phiEval,survivors,Nat.card_Icc]
  | cons p ps ih =>
    have clean := List.nodup_cons.mp distinct
    have pr := prime p (by simp)
    have rest : ∀ q∈ps, q.Prime := fun q h => prime q (by simp [h])
    have law := sieve_step (x:=x) ps.toFinset pr (by simpa using clean.1)
      (fun q h => rest q (by simpa using h))
    rw [phiEval,ih clean.2 rest x,ih clean.2 rest (x/p)]
    simp only [List.toFinset_cons]
    omega

private structure AnchorRow where
  upper : ℕ
  cutoff : ℕ
  cutoffCount : ℕ
  survivorsCount : ℕ
  pairCount : ℕ
  finalCount : ℕ
deriving DecidableEq

/-- The inclusive endpoint, cube-root cutoff, small prime count, sieve survivors,
semiprime correction, and final prime count. -/
private def anchorRows : List AnchorRow := [
  ⟨2764890,140,34,309310,108343,201000⟩,
  ⟨5800079,179,41,621575,221615,400000⟩,
  ⟨2,1,0,2,0,1⟩,
  ⟨12251548,230,50,1256748,453355,803442⟩,
  ⟨32431180,318,66,3138697,1140008,1998754⟩,
  ⟨80488326,431,83,7447070,2750904,4696248⟩,
  ⟨204663736,589,107,18054791,6732098,11322799⟩,
  ⟨533974900,811,141,44845648,16797332,28048456⟩,
  ⟨1418926806,1123,188,113524909,42641536,70883560⟩,
  ⟨3810541416,1561,246,291981601,110597529,181384317⟩,
  ⟨10286205948,2174,326,754858963,287385713,467473575⟩,
  ⟨27839672320,3030,434,1959387832,749065826,1210322439⟩,
  ⟨75423821658,4225,578,5100345157,1957779793,3142565941⟩,
  ⟨554879887636,8217,1029,34792013649,13450589832,21341424845⟩]

private def cutoffPrimes (c : ℕ) := (List.range (c+1)).filter (fun p => decide p.Prime)

private theorem in_cutoff {c p : ℕ} : p ∈ cutoffPrimes c ↔ p.Prime ∧ p ≤ c := by
  simp [cutoffPrimes, and_comm]

private theorem cutoffSet (c : ℕ) : (cutoffPrimes c).toFinset = primeInterval 2 c := by
  ext p
  simp only [List.mem_toFinset, in_cutoff, primeInterval, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨hp,le⟩ => ⟨⟨hp.two_le,le⟩,hp⟩, fun ⟨⟨_,le⟩,hp⟩ => ⟨hp,le⟩⟩

private theorem row_bounds (r : AnchorRow) (hr : r ∈ anchorRows) :
    0 < r.cutoff ∧ r.cutoff ≤ r.upper ∧ r.upper < (r.cutoff+1)^3 ∧
    r.upper.sqrt ≤ 67520065 ∧ r.upper/(r.cutoff+1)+1 ≤ 67520065 ∧ r.cutoff+1 ≤ 67520065 ∧
    r.finalCount+1+r.pairCount = r.survivorsCount+r.cutoffCount := by
  simp only [anchorRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- These are precisely the arguments at which a supplied prime-count function is read. -/
private def AnchorRow.queries (r : AnchorRow) (z : ℕ) : Prop := z = r.cutoff+1 ∨
    ∃ p ∈ primeInterval (r.cutoff+1) r.upper.sqrt, z = p ∨ z = r.upper/p+1

private theorem anchor_query_bound (r : AnchorRow) (hr : r ∈ anchorRows) {z : ℕ} (used : r.queries z) :
    z ≤ 67520065 := by
  obtain ⟨_,_,_,sqrtBound,quotientBound,smallBound,_⟩ := row_bounds r hr
  rcases used with rfl | ⟨p,member,rfl|rfl⟩
  · exact smallBound
  · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp member).1).2.trans sqrtBound
  · have lo := (Finset.mem_Icc.mp (Finset.mem_filter.mp member).1).1
    have hd : r.upper/p ≤ r.upper/(r.cutoff+1) := Nat.div_le_div_left lo (by omega)
    omega

private def AnchorRow.evidence (r : AnchorRow) (rank : ℕ → ℕ) : Prop :=
  rank (r.cutoff+1) = r.cutoffCount ∧ phiEval (cutoffPrimes r.cutoff) r.upper = r.survivorsCount ∧
  (∑ p ∈ primeInterval (r.cutoff+1) r.upper.sqrt, (rank (r.upper/p+1)-rank p)) = r.pairCount

private theorem anchor_count (r : AnchorRow) (hr : r ∈ anchorRows) (rank : ℕ → ℕ)
    (reads : ∀ z, r.queries z → rank z = Nat.count Nat.Prime z) (evidence : r.evidence rank) :
    Nat.count Nat.Prime (r.upper+1) = r.finalCount := by
  obtain ⟨pos,within,room,_,_,_,budget⟩ := row_bounds r hr
  obtain ⟨cut,phi,pairs⟩ := evidence
  rw [reads _ (Or.inl rfl)] at cut
  have clean : (cutoffPrimes r.cutoff).Nodup := List.Nodup.filter _ List.nodup_range
  have counted := phiEval_sound _ clean (fun _ h => (in_cutoff.mp h).1) r.upper
  rw [cutoffSet, survivors_at_cutoff (by omega)] at counted
  have sumEq : (∑ p ∈ primeInterval (r.cutoff+1) r.upper.sqrt,
      (rank (r.upper/p+1)-rank p)) = ∑ p ∈ primeInterval (r.cutoff+1) r.upper.sqrt,
      (Nat.count Nat.Prime (r.upper/p+1)-Nat.count Nat.Prime p) := by
    apply Finset.sum_congr rfl
    intro p member
    rw [reads _ (Or.inr ⟨p,member,Or.inr rfl⟩), reads _ (Or.inr ⟨p,member,Or.inl rfl⟩)]
  rw [sumEq] at pairs
  have identity := meissel_rank pos within room
  omega

private theorem fold_survivors (ps : List ℕ) (x : ℕ) :
    (ps.foldr (fun p (rest : ℕ → ℕ) t => rest t - rest (t/p)) (fun t => t)) x = phiEval ps x := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih => simp only [List.foldr_cons, phiEval, ih]


set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem phiEval_mono (ps : List ℕ) (distinct : ps.Nodup)
    (prime : ∀ p∈ps, Nat.Prime p) : Monotone (phiEval ps) := by
  intro x y xy
  rw [phiEval_sound ps distinct prime x,phiEval_sound ps distinct prime y]
  apply Finset.card_le_card
  intro n mem
  obtain ⟨interval,avoid⟩ := Finset.mem_filter.mp mem
  obtain ⟨start,stop⟩ := Finset.mem_Icc.mp interval
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨start,stop.trans xy⟩,avoid⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem phiEval_period (ps : List ℕ) (distinct : ps.Nodup)
    (prime : ∀ p∈ps, Nat.Prime p) (k x : ℕ) :
    phiEval ps (ps.prod*k+x)=(ps.map (fun p => p-1)).prod*k+phiEval ps x := by
  induction ps generalizing k x with
  | nil => simp [phiEval]
  | cons p ps ih =>
    have hp := prime p (by simp)
    have clean := (List.nodup_cons.mp distinct).2
    have rest : ∀ n∈ps, Nat.Prime n := fun n hn => prime n (by simp [hn])
    let m := ps.prod
    let a := (ps.map (fun n => n-1)).prod
    have index : p*m*k+x=m*(p*k)+x := by ring
    have divided : (p*m*k+x)/p=m*k+x/p := by
      rw [show p*m*k+x=x+(m*k)*p by ring, Nat.add_mul_div_right _ _ hp.pos, Nat.add_comm]
    have large : phiEval ps (m*(p*k)+x)=a*(p*k)+phiEval ps x := ih clean rest _ _
    have small : phiEval ps (m*k+x/p)=a*k+phiEval ps (x/p) := ih clean rest _ _
    have mono := phiEval_mono ps clean rest (Nat.div_le_self x p)
    have scale : a*(p*k)=(p-1)*a*k+a*k := by
      cases p with
      | zero => exact (Nat.not_prime_zero hp).elim
      | succ t => simp only [Nat.succ_sub_one]; ring
    change phiEval ps (p*m*k+x)-phiEval ps ((p*m*k+x)/p) =
      (p-1)*a*k+(phiEval ps x-phiEval ps (x/p))
    rw [divided,index,large,small,scale]
    omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem phiEval_wheel (ps : List ℕ) (distinct : ps.Nodup) (prime : ∀ p∈ps, Nat.Prime p) (x : ℕ) :
    phiEval ps x=(ps.map (fun p => p-1)).prod*(x/ps.prod)+phiEval ps (x%ps.prod) := by
  have result := phiEval_period ps distinct prime (x/ps.prod) (x%ps.prod)
  rwa [Nat.add_comm (ps.prod*(x/ps.prod)),Nat.mod_add_div] at result

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem phiEval_below_cutoff {ps : List ℕ} {c x : ℕ} (distinct : ps.Nodup)
    (prime : ∀ p∈ps, Nat.Prime p) (listed : ps.toFinset = primeInterval 2 c)
    (positive : 0 < x) (within : x ≤ c) : phiEval ps x = 1 := by
  rw [phiEval_sound ps distinct prime, listed, survivors_at_cutoff positive, roughCount]
  have empty : ((Finset.Icc 2 x).filter (fun n => c < n.minFac))=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n hn
    obtain ⟨h, large⟩ := Finset.mem_filter.mp hn
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp h
    have le := Nat.le_of_dvd (by omega : 0 < n) (Nat.minFac_dvd n)
    omega
  simp [empty]


private def completePrimePrefix : List ℕ → Prop
  | [] => True
  | p :: ps => (p :: ps).toFinset = primeInterval 2 p ∧ completePrimePrefix ps

private def orderedPrimes : ℕ → List ℕ
  | 0 => []
  | c+1 => if (c+1).Prime then (c+1) :: orderedPrimes c else orderedPrimes c

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem in_ordered (c p : ℕ) : p ∈ orderedPrimes c ↔ p.Prime ∧ p ≤ c := by
  induction c with
  | zero => simp [orderedPrimes]; exact fun hp => hp.ne_zero
  | succ c ih =>
    by_cases hp : (c+1).Prime
    · simp only [orderedPrimes, if_pos hp, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨hq, h⟩)
        · exact ⟨hp, le_rfl⟩
        · exact ⟨hq, by omega⟩
      · rintro ⟨hq, h⟩
        by_cases e : p = c+1
        · exact Or.inl e
        · exact Or.inr ⟨hq, by omega⟩
    · simp only [orderedPrimes, if_neg hp, ih]
      constructor
      · rintro ⟨hq,h⟩; exact ⟨hq,by omega⟩
      · rintro ⟨hq,h⟩
        have e : p ≠ c+1 := fun e => hp (e ▸ hq)
        exact ⟨hq,by omega⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem ordered_set (c : ℕ) : (orderedPrimes c).toFinset = primeInterval 2 c := by
  ext p
  simp only [List.mem_toFinset, in_ordered, primeInterval, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨hp,h⟩ => ⟨⟨hp.two_le,h⟩,hp⟩, fun ⟨⟨_,h⟩,hp⟩ => ⟨hp,h⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem ordered_valid (c : ℕ) : completePrimePrefix (orderedPrimes c) ∧ (orderedPrimes c).Nodup := by
  induction c with
  | zero => exact ⟨True.intro,List.nodup_nil⟩
  | succ c ih =>
    by_cases hp : (c+1).Prime
    · have listed := ordered_set (c+1)
      simp only [orderedPrimes, if_pos hp] at listed ⊢
      exact ⟨⟨listed,ih.1⟩,List.nodup_cons.mpr ⟨fun h => by have := (in_ordered c _).mp h; omega,ih.2⟩⟩
    · simpa only [orderedPrimes, if_neg hp] using ih

private def shortPhi : List ℕ → ℕ → ℕ
  | [], x => x
  | p :: ps, x => if x = 0 then 0 else if x ≤ p then 1 else shortPhi ps x - shortPhi ps (x / p)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem phiEval_zero_at (ps : List ℕ) : phiEval ps 0 = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [phiEval, ih]

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem shortPhi_correct (ps : List ℕ) (complete : completePrimePrefix ps)
    (distinct : ps.Nodup) (primes : ∀ p ∈ ps, p.Prime) (x : ℕ) : shortPhi ps x = phiEval ps x := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨members, rest⟩ := complete
    have recursive := ih rest (List.nodup_cons.mp distinct).2 (fun q h => primes q (List.mem_cons_of_mem _ h))
    by_cases hz : x = 0
    · subst x
      simpa [shortPhi] using (phiEval_zero_at (p :: ps)).symm
    by_cases small : x ≤ p
    · simpa [shortPhi, hz, small] using (phiEval_below_cutoff distinct primes members (by omega) small).symm
    · simp only [shortPhi, if_neg hz, if_neg small, phiEval, recursive]

private def firstCut : List ℕ := [229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7,5,3,2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstCut_exact : orderedPrimes 230 = firstCut := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstCut_value (calculated : shortPhi firstCut 12251548 = 1256748) :
    roughCount 230 12251548 = 1256748 := by
  have valid := ordered_valid 230
  have pr := fun p h => ((in_ordered 230 p).mp h).1
  have count := phiEval_sound _ valid.2 pr 12251548
  rw [ordered_set, survivors_at_cutoff (by decide : 0 < 12251548)] at count
  rw [← count, ← shortPhi_correct _ valid.1 valid.2 pr, firstCut_exact]
  exact calculated

private def wheelBasis : List ℕ := [7,5,3,2]
private def wheelRem (x : ℕ) := (0xc2fbefbefbefbefbeebadb6db6cb2baebaeaaaaaaaaa9a68a28a28a279e79e69a59659649249249238e38e38e28a186186186082081f7de79e79e79d75d75c71c71c71b6db6db6db6da69a6996586186175d65965955555555555545145145134d34d249249249145041040f3cf3cf3ce38d34d34d34c30c30c30b2cb2ca2892492482082082071c61861861851451441030c30c2081041041041041040 >>> (6*x)) % 64
private def wheel210 (x : ℕ) := 48*(x/210) + wheelRem (x%210)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem wheelRes : (List.range 210).all
    (fun n => decide (wheelRem n = phiEval wheelBasis n)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem wheel_agrees (x : ℕ) : wheel210 x = shortPhi wheelBasis x := by
  have specific : orderedPrimes 7 = wheelBasis := by decide +kernel
  have valid := ordered_valid 7
  rw [specific] at valid
  have primes (p : ℕ) (h : p ∈ wheelBasis) := ((in_ordered 7 p).mp (specific ▸ h)).1
  have period : phiEval wheelBasis x = 48*(x/210)+phiEval wheelBasis (x%210) :=
    phiEval_wheel wheelBasis valid.2 primes x
  have checked := List.all_eq_true.mp wheelRes (x%210) (List.mem_range.mpr (by omega))
  rw [shortPhi_correct _ valid.1 valid.2 primes, period]
  exact congrArg (48*(x/210)+·) (of_decide_eq_true checked)

private def aboveWheel : List ℕ → ℕ → ℕ
  | [], x => wheel210 x
  | p :: ps, x => if x = 0 then 0 else if x ≤ p then 1 else aboveWheel ps x - aboveWheel ps (x/p)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem aboveWheel_eq (ps : List ℕ) (x : ℕ) : aboveWheel ps x = shortPhi (ps++wheelBasis) x := by
  induction ps generalizing x with
  | nil => exact wheel_agrees x
  | cons p ps ih => simp only [List.cons_append,aboveWheel,shortPhi,ih]

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem addPrime {p x q prior below result : ℕ} (ps : List ℕ)
    (pos : p < x) (divided : x/p = q) (left : aboveWheel ps x = prior)
    (right : aboveWheel ps q = below) (sum : prior-below = result) :
    aboveWheel (p :: ps) x = result := by
  have nonzero : x ≠ 0 := by omega
  simp only [aboveWheel, if_neg nonzero, if_neg (Nat.not_le_of_gt pos), divided,left,right,sum]

private def extendAt (base : List ℕ) (x measured : ℕ) : List ℕ → ℕ
  | [] => measured
  | p :: ps => if x = 0 then 0 else if x ≤ p then 1 else
      extendAt base x measured ps - aboveWheel (ps++base) (x/p)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem extendAt_sound (base ps : List ℕ) (x measured : ℕ) (checked : aboveWheel base x = measured) :
    extendAt base x measured ps = aboveWheel (ps++base) x := by
  induction ps with
  | nil => simpa [extendAt] using checked.symm
  | cons p ps ih => simp only [List.cons_append, extendAt, aboveWheel, ih]

private abbrev PhiRow := ℕ × ℕ × ℕ

private def growPhi (prior : List ℕ) : List PhiRow → List ℕ
  | [] => prior
  | (p,_,_)::rs => growPhi (p::prior) rs

private def reducePhi (value : ℕ) : List PhiRow → ℕ
  | [] => value
  | (_,_,b)::rs => reducePhi (value-b) rs

private def phiRowOK (base trail : List ℕ) (x : ℕ) (row : PhiRow) : Bool :=
  let (p,a,b) := row
  decide (p < x ∧ aboveWheel base (x/p) = a ∧ extendAt base (x/p) a trail = b)

private def phiRowsOK (base : List ℕ) (x : ℕ) (trail : List ℕ) : List PhiRow → Bool
  | [] => true
  | row::rs => phiRowOK base trail x row && phiRowsOK base x (row.1::trail) rs

private theorem phiRows_cons {base trail : List ℕ} {x : ℕ} {row : PhiRow} {rs : List PhiRow}
    (one : phiRowOK base trail x row = true) (rest : phiRowsOK base x (row.1::trail) rs = true) :
    phiRowsOK base x trail (row::rs) = true := by
  simp only [phiRowsOK,one,rest,Bool.and_self]

private theorem phiRows_sound (base : List ℕ) (x : ℕ) (rows : List PhiRow) (trail : List ℕ) (value : ℕ)
    (known : aboveWheel (trail++base) x = value) (ok : phiRowsOK base x trail rows = true) :
    aboveWheel (growPhi trail rows ++ base) x = reducePhi value rows := by
  induction rows generalizing trail value with
  | nil => exact known
  | cons row rs ih =>
    rcases row with ⟨p,a,b⟩
    simp only [phiRowsOK, Bool.and_eq_true] at ok
    have cert : p < x ∧ aboveWheel base (x/p) = a ∧ extendAt base (x/p) a trail = b :=
      of_decide_eq_true ok.1
    have below := (extendAt_sound base trail (x/p) a cert.2.1).symm.trans cert.2.2
    have next : aboveWheel ((p::trail)++base) x = value-b :=
      addPrime (trail++base) cert.1 rfl known below rfl
    exact ih (p::trail) (value-b) next ok.2

private theorem phiRows_value {base trail final : List ℕ} {x initial result : ℕ} (rows : List PhiRow)
    (previous : aboveWheel (trail++base) x = initial) (ok : phiRowsOK base x trail rows = true)
    (last : growPhi trail rows++base = final) (difference : reducePhi initial rows = result) :
    aboveWheel final x = result := by
  rw [←last, ←difference]
  exact phiRows_sound base x rows trail initial previous ok

private def lastPhi : ℕ → List ℕ → ℕ
  | s, [] => s
  | _, v::rest => lastPhi v rest

private def phiSegments (y : ℕ) : List ℕ → ℕ → List ℕ → List ℕ → Bool
  | _, _, primes, [] => primes.isEmpty
  | base, s, primes, v::rest =>
      (extendAt base y s (primes.take 8).reverse == v) &&
      phiSegments y ((primes.take 8).reverse++base) v (primes.drop 8) rest

private theorem phiSegments_cons {y s v : ℕ} {base primes rest : List ℕ}
    (one : extendAt base y s (primes.take 8).reverse = v)
    (tail : phiSegments y ((primes.take 8).reverse++base) v (primes.drop 8) rest = true) :
    phiSegments y base s primes (v::rest) = true := by
  simp [phiSegments,one,tail]

private theorem phiSegments_sound (y s : ℕ) (base primes vals : List ℕ)
    (start : aboveWheel base y = s) (ok : phiSegments y base s primes vals = true) :
    aboveWheel (primes.reverse++base) y = lastPhi s vals := by
  induction vals generalizing s base primes with
  | nil =>
    cases primes with
    | nil => simpa [lastPhi] using start
    | cons p rest => simp [phiSegments] at ok
  | cons v vals ih =>
    simp only [phiSegments, Bool.and_eq_true, beq_iff_eq] at ok
    have step := (extendAt_sound base (primes.take 8).reverse y s start).symm.trans ok.1
    have whole := ih v ((primes.take 8).reverse++base) (primes.drop 8) step ok.2
    have split : (primes.drop 8).reverse ++ (primes.take 8).reverse = primes.reverse := by
      rw [←List.reverse_append, List.take_append_drop]
    simpa only [lastPhi, ←List.append_assoc, split] using whole

private def checkedPhiRows (base : List ℕ) (x : ℕ) (trail : List ℕ) (rs : List (PhiRow × List ℕ)) : Prop :=
  phiRowsOK base x trail (rs.map Prod.fst) = true

private theorem checkedPhiRows_cons {base trail : List ℕ} {x p a b : ℕ} {vals : List ℕ} {rs : List (PhiRow × List ℕ)}
    (pos : p < x) (initial : aboveWheel base (x/p) = a)
    (ok : phiSegments (x/p) base a trail.reverse vals = true) (last : lastPhi a vals = b)
    (tail : checkedPhiRows base x (p::trail) rs) :
    checkedPhiRows base x trail (((p,a,b),vals)::rs) := by
  have endCount := (phiSegments_sound (x/p) a base trail.reverse vals initial ok).trans last
  rw [List.reverse_reverse] at endCount
  apply phiRows_cons (base:=base) (trail:=trail) (x:=x) (row:=(p,a,b)) (rs:=rs.map Prod.fst) _ tail
  exact decide_eq_true ⟨pos,initial,(extendAt_sound base trail (x/p) a initial).trans endCount⟩



private def cut4 : List ℕ := []
private def cut5 := 11 :: cut4
private def cut6 := 13 :: cut5
private def cut7 := 17 :: cut6
private def cut8 := 19 :: cut7
private def cut9 := 23 :: cut8
private def cut10 := 29 :: cut9
private def cut11 := 31 :: cut10
private def cut12 := 37 :: cut11
private def cut13 := 41 :: cut12
private def cut14 := 43 :: cut13
private def cut15 := 47 :: cut14
private def cut16 := 53 :: cut15
private def cut17 := 59 :: cut16
private def cut18 := 61 :: cut17
private def cut19 := 67 :: cut18
private def cut20 := 71 :: cut19
private def cut21 := 73 :: cut20
private def cut22 := 79 :: cut21
private def cut23 := 83 :: cut22
private def cut24 := 89 :: cut23
private def cut25 := 97 :: cut24
private def cut26 := 101 :: cut25
private def cut27 := 103 :: cut26
private def cut28 := 107 :: cut27
private def cut29 := 109 :: cut28
private def cut30 := 113 :: cut29
private def cut31 := 127 :: cut30
private def cut32 := 131 :: cut31
private def cut33 := 137 :: cut32
private def cut34 := 139 :: cut33
private def cut35 := 149 :: cut34
private def cut36 := 151 :: cut35
private def cut37 := 157 :: cut36
private def cut38 := 163 :: cut37
private def cut39 := 167 :: cut38
private def cut40 := 173 :: cut39
private def cut41 := 179 :: cut40
private def cut42 := 181 :: cut41
private def cut43 := 191 :: cut42
private def cut44 := 193 :: cut43
private def cut45 := 197 :: cut44
private def cut46 := 199 :: cut45
private def cut47 := 211 :: cut46
private def cut48 := 223 :: cut47
private def cut49 := 227 :: cut48
private def cut50 := 229 :: cut49
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch12251548Base : aboveWheel cut4 12251548 = 2800353 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch12251548At12 : aboveWheel cut12 12251548 = 1822060 := by
  let rows : List PhiRow := [(11,254577,254577),(13,215411,195828),(17,164727,138233),(19,147387,116405),(23,121755,91100),(29,96564,69110),(31,90335,62423),(37,75684,50617)]
  have ok : phiRowsOK cut4 12251548 (cut4.take 0) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut4) (trail:=cut4.take 0) (initial:=2800353) rows batch12251548Base ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch12251548At20 : aboveWheel cut20 12251548 = 1565336 := by
  let rows : List PhiRow := [(41,44458,44458),(43,42392,41374),(47,38787,36994),(53,34402,32141),(59,30908,28330),(61,29896,26937),(67,27217,24106),(71,25687,22384)]
  have ok : phiRowsOK cut12 12251548 (cut12.take 0) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut12) (trail:=cut12.take 0) (initial:=1822060) rows batch12251548At12 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch12251548At32 : aboveWheel cut32 12251548 = 1386361 := by
  let rows : List PhiRow := [(73,21434,21434),(79,19800,19500),(83,18832,18280),(89,17555,16795),(97,16090,15189),(101,15444,14393),(103,15145,13940),(107,14567,13249),(109,14298,12856),(113,13786,12246),(127,12256,10764),(131,11876,10329)]
  have ok : phiRowsOK cut20 12251548 (cut20.take 0) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut20.take 0) (initial:=1565336) rows batch12251548At20 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch12251548At44 : aboveWheel cut44 12251548 = 1291564 := by
  let rows : List PhiRow := [(137,11343,9767),(139,11174,9538),(149,10423,8823),(151,10282,8636),(157,9879,8238),(163,9511,7875),(167,9281,7633),(173,8948,7316),(179,8648,7038),(181,8554,6933),(191,8101,6545),(193,8015,6455)]
  have ok : phiRowsOK cut20 12251548 (cut32.take 12) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut32.take 12) (initial:=1386361) rows batch12251548At32 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch12251548At50 : aboveWheel cut50 12251548 = 1256748 := by
  let rows : List PhiRow := [(197,7848,6307),(199,7770,6223),(211,7323,5871),(223,6921,5553),(227,6798,5456),(229,6737,5406)]
  have ok : phiRowsOK cut20 12251548 (cut44.take 24) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut44.take 24) (initial:=1291564) rows batch12251548At44 ok (by decide +kernel) (by decide +kernel)

private theorem fixed50 : aboveWheel cut50 12251548 = 1256748 := batch12251548At50

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem first_survivor_certificate : roughCount 230 12251548 = 1256748 :=
  firstCut_value ((aboveWheel_eq cut50 12251548).symm.trans fixed50)


private def rankFactor : ℕ := 0xfecc9d08ab401d3ca7eb484e126ccf0dcdfcc3e9412e11f500794ab11457fe67f0d8a8874e40adf2c782a6312403b5091bb9cd3fb7cc50d557b781053584c9f02a870e86b6c7bbc7d41d388d0dad78966907bad3319093fb502b31a7fa9c6c78b0ae33efc34755b719e3a4790b62c1022aaded1f6bc608dcec8fd9e18fcdb316539c40c5aed1009cf8710398b3f86740b4fe10d5f48bbcaf018fef34a2822b04ecba50c7e85dbb651095e86f7111f070c530de54beec38d608a400d8b5372fa172783ed1b216d0946a7dbd9c00
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem rankFactor_div : rankFactor ∣ Nat.factorial 1123 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem rankFactor_range : ∀ i : Fin 1122, i.val+2 ∣ rankFactor := by decide +kernel

private theorem rankFactor_contains (d : ℕ) (lower : 2 ≤ d) (upper : d ≤ 1123) : d ∣ rankFactor := by
  have h := rankFactor_range ⟨d-2,by omega⟩
  simpa only [show d-2+2 = d by omega] using h

private def smallPrimeFlag (n : ℕ) : Bool :=
  if n ≤ 230 then decide n.Prime else if n ≤ 53360 then n.gcd (Nat.factorial 230) == 1 else if n ≤ 1262592 then n.gcd rankFactor == 1 else decide n.Prime

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem smallFlag_iff (n : ℕ) : smallPrimeFlag n = true ↔ n.Prime := by
  by_cases little : n ≤ 230
  · simp [smallPrimeFlag, little]
  by_cases range : n ≤ 53360
  · simp only [smallPrimeFlag, if_neg little, if_pos range, beq_iff_eq]
    constructor
    · intro cop
      by_contra composite
      have hp := Nat.minFac_prime (by omega : n ≠ 1)
      have square := Nat.minFac_sq_le_self (by omega : 0 < n) composite
      have lim : n.minFac ≤ 230 := (Nat.le_sqrt'.mpr (square.trans range)).trans (by decide +kernel : Nat.sqrt 53360 ≤ 230)
      have one := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial hp.pos lim)
      rw [cop] at one
      have h := Nat.le_of_dvd (by decide : 0 < 1) one
      exact (not_lt_of_ge h) hp.one_lt
    · intro hp
      exact hp.coprime_iff_not_dvd.mpr (fun dvd => little (hp.dvd_factorial.mp dvd))
  · by_cases upper : n ≤ 1262592
    · simp only [smallPrimeFlag, if_neg little, if_neg range, if_pos upper, beq_iff_eq]
      constructor
      · intro cop
        by_contra composite
        have hp := Nat.minFac_prime (by omega : n ≠ 1)
        have square := Nat.minFac_sq_le_self (by omega : 0 < n) composite
        have lim : n.minFac ≤ 1123 := (Nat.le_sqrt'.mpr (square.trans upper)).trans (by decide +kernel : Nat.sqrt 1262592 ≤ 1123)
        have one := Nat.dvd_gcd (Nat.minFac_dvd n) (rankFactor_contains _ hp.two_le lim)
        rw [cop] at one
        exact (not_lt_of_ge (Nat.le_of_dvd (by decide : 0 < 1) one)) hp.one_lt
      · intro hp
        exact hp.coprime_iff_not_dvd.mpr (fun dvd => (by omega : ¬ n ≤ 1123) (hp.dvd_factorial.mp (dvd.trans rankFactor_div)))
    · simp [smallPrimeFlag, little, range, upper]

private def localRank (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => localRank start j + if smallPrimeFlag (start+j) then 1 else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem localRank_sound (start j : ℕ) :
    Nat.count Nat.Prime (start+j) = Nat.count Nat.Prime start + localRank start j := by
  induction j with
  | zero => simp [localRank]
  | succ j ih =>
    rw [show start+(j+1) = (start+j)+1 by omega, Nat.count_succ, ih]
    simp only [localRank, smallFlag_iff, Nat.add_assoc]



private def packedCell (code : ℕ → ℕ) (index : ℕ) : ℕ :=
  let page := code (index/256)
  let j := index%256
  (page >>> (2048+20*(j/16))) % 1048576 + (page >>> (8*j)) % 256

private def rankRowsOK (code : ℕ → ℕ) (start : ℕ) : ℕ → Bool
  | 0 => true
  | w+1 => (packedCell code start + localRank (64*start) 64 == packedCell code (start+1))
      && rankRowsOK code (start+1) w

private theorem rankRows_at (code : ℕ → ℕ) (start width off : ℕ) (lt : off < width)
    (ok : rankRowsOK code start width = true) :
    packedCell code (start+off) + localRank (64*(start+off)) 64 = packedCell code (start+off+1) := by
  induction width generalizing start off with
  | zero => omega
  | succ width ih =>
    simp only [rankRowsOK, Bool.and_eq_true, beq_iff_eq] at ok
    cases off with
    | zero => simpa using ok.1
    | succ off =>
      simpa only [Nat.add_assoc, Nat.add_comm 1 off, Nat.succ_eq_add_one] using
        ih (start+1) off (by omega) ok.2

private theorem rankRows_join (code : ℕ → ℕ) (start left right : ℕ)
    (a : rankRowsOK code start left = true) (b : rankRowsOK code (start+left) right = true) :
    rankRowsOK code start (left+right) = true := by
  induction left generalizing start with
  | zero => simpa using b
  | succ left ih =>
    simp only [rankRowsOK, Bool.and_eq_true] at a
    rw [show left+1+right = (left+right)+1 by omega]
    simp only [rankRowsOK, Bool.and_eq_true]
    exact ⟨a.1, ih (start+1) a.2 (by simpa only [Nat.add_assoc, Nat.add_comm 1 left] using b)⟩

private theorem packed_base (code : ℕ → ℕ) (width : ℕ) (init : packedCell code 0 = 0)
    (ok : rankRowsOK code 0 width = true) (i : ℕ) (bound : i ≤ width) :
    Nat.count Nat.Prime (64*i) = packedCell code i := by
  induction i with
  | zero => simpa using init.symm
  | succ i ih =>
    have advance := rankRows_at code 0 width i (by omega) ok
    simp only [Nat.zero_add] at advance
    rw [show 64*(i+1) = 64*i+64 by omega, localRank_sound, ih (by omega), advance]

private def packedRank (code : ℕ → ℕ) (x : ℕ) := packedCell code (x/64) + localRank (64*(x/64)) (x%64)

private theorem packed_correct (code : ℕ → ℕ) (width : ℕ) (init : packedCell code 0 = 0)
    (ok : rankRowsOK code 0 width = true) (x : ℕ) (bound : x/64 ≤ width) :
    packedRank code x = Nat.count Nat.Prime x := by
  unfold packedRank
  rw [← packed_base code width init ok (x/64) bound, ← localRank_sound, Nat.div_add_mod]

private theorem rankBlockStep (code : ℕ → ℕ) (start limit : ℕ) (room : start+8 ≤ limit)
    (first : rankRowsOK code start 8 = true)
    (rest : rankRowsOK code (start+8) (limit-(start+8)) = true) :
    rankRowsOK code start (limit-start) = true := by
  rw [show limit-start = 8+(limit-(start+8)) by omega]
  exact rankRows_join _ _ _ _ first rest


private def rankData : ℕ → ℕ
  | 0 => 0x702006910062c005bd00552004e600476004040039400321002ad00234001b700135000ac00000635f58534a443f36322a241a140e070069605a534c48413a3429231c130f05005f5b544f4a443d3530271f19140c060069645b564e473f39322d241d140d0600625d544e48403b2f2b251f1b130c0700665f58524b443d383129231d16110a006b645b5750494239332a261f150f06006a635d55504841382f28201d151007006a615b564d474239332a2019150d08006d685f5850484238332a2521170f06006c645f5a4f484136312a2117130c050070675d57524b433b332b241e180e0900766e645d564f473f342b271d160d06007a736c645c5148423a332921181109007f796f6a61594f463d322d231a120900a29a91877e736961564c42362b1f1200
  | 1 => 0xd5600cf200c9500c3400bc800b6600b0200aa500a3a009d50096d009080089d0083e007d20076c5d59524b453e332d28211a120d0905005d57524a47423b332b241e18130b050055504a433f3a352e281e1a15110905005b54504b423d373027231d19120c06006258524c47403c36302b251d180f06005e57524b47423d39322b241e17120800605b564e48413a342f28211b140e080056554b463f38322c26201a140f0a040065605953514a443a322d241d161109005f5b57504b443f362e28211d150e0700635e57504c453e352f2a231c151007005e554f4c453d373029221e16100b0600665d57514b423d342d26211a1411090056504a423c37312c27241e17130f0800665f585048423c332d28201b160e07005e56534b453e37302b262118130c0600
  | 2 => 0x135c012fa0129f01246011e70118f01127010c0010650100200fa600f4400ee000e8400e2300db859524c49423a342e29221a15100a05005c58514c464138322c232019120c090055524f49433c36302a231d18120d0600534e4b443e39332d28241d16100c04005c554e49423c343026231e1c140d06004f49453e3a342d28231c1a140f0b0700625c555046403b372c251f1a100c06005e57514b473d37312c26221a120c0600554e47423f37322b26221f19120c06005e554f4a433f38342d26211a120b070056514a423a35342e2a201b13100c04005c57544d463d36322a251f1a150e08005f564f4a423c35312a241f19140b0600554f4d48403c343028231e16100c07005c564f49413b362f26211917120c0600635f564e47413a323029231c140d0800
  | 3 => 0x1935018db0187e01823017ce0177301714016b60164f015f00159001538014db0147701420013bb554f49444039302a26201a15110c030055514d47433d38322f2b241e150e0600574e46423e3a342e28221e18140d070057544d4a453d372f2b26231d150f0700504a45423c39332f26231c160d0a040056504c463f39332f2c272119140f090057554d474037322928231d18120e080058564d473f3a353029221a15100b0700625b554d474239342c26201a140b05005a544f48433f372e29221915100b07005c555049443e39352f2a241c150c070055504a474139332d28221915110a0600575149443d37312d25201a13100a05005d58534c47413a342f28221a110a0700504d47403b342f2c27221a17110a05005e564f49453e37312b262018130e0900
  | 4 => 0x1eeb01e9001e3501de101d7e01d2901ccb01c7101c1601bb701b5701afa01aa401a4e019ec0198e59544f47413b37322c25221b170f080058504b423c37322e29231c14100d0500514d48423b37332c25201a130f0a07004d49453f38312d2a242018140e0904005d554f483f39342d26201b17110c0600504b474239342f2b24211a160e09060059514c423f3a322d26201c16150d0500525048423d37312c241e18130e080400534d46413b35302c2a251f19100a070056524e47453f39322d262119120b07005c58534b443b333029251d150e0a060058514c46413b352d26201a150e080400545249413c39312c27211f16120b0500534a44413e39332e29251d17100905005a544b46423b332e28221c16120a060057524c4744403c353028251e19110a00
  | 5 => 0x248d02437023dc0237f02328022c30226c02217021b60216402105020ab0205501ffb01fa701f494d4845423c36302a25221d15110b0400534c48453d38342c26201c18100c060056504e48423b373029241f1a120c080056514a44403b332d2a241b18110b0400524d484138342f2b29251f17120d05005f58544f4a423b342c26231d120d0700524d49413e37332f2b251f19130e09004e4b46403a37322c28211c15120d05005a524c463f3a362f29211b15110b06004b443f392f2b24201d18140f0b0704005a544e4a453d352e26211d17110b0500554e4a47413c39322d281f19120c0500534e48443f39312c27221c19100c050054504b463f3a373028231c18100b0500504a46413d36312d241f1a110f0a040058564d48453d37302c27221913100800
  | 6 => 0x2a09029b20295902903028b002854027fc027a70274e026f30269e0264d025ec025920253d024df4e47453f3b37322b26211b14100b0400534e4a46403c392f261f18100d080500534f4b48413b322d26231d1a110a0600514a44423c38322c27231a14100a08004a443f3d37312f2c25231c130f0b0700554f49433e3a322d292017130c080400514c47423d342f2a231f18130c080200514e49443f3b352f29251e1810080500544e463e3733302b241e1c17110b0800584f4a423e3a37322c272018110c0500524c47423c362f26221c19140f0704004a45423d3b322f2a25201d18120b06005d58514a453c353029251e19130d0600544e49433b36302d27221d18140c0800504c46413d38342f27211b170e0b06005b554f47423c332e29221d18140d0500
  | 7 => 0x2f8302f2f02ed302e7c02e2802dd102d7902d2202cc602c6b02c1202bbc02b6602b0d02ab202a5e514c4b45403d34302a231d17100b0700504b46423c39342e261f1a140f0a0400534d47443f38332e261f18130d080400534e47433a332c27231e19110d0804004e4b48413c36322b26211d15120d0500504e484139342f2b25211b14100905005450463f3c38322b291f1b150e0c0500544d47413c362f27231e18150f0b050054504b48423b35302b251f19140b04005956514a433d373028241f1c17100700544c45403b38322e29231f18130d0800504a423d3735312c26211d15120d0600524a46403e37312e27221f19130e0700514c48423e39322d26221e17100a050055524f48423d39332e27241f1c1108005049443f3c37302a26201a16110d0500
  | 8 => 0x34ea0348c0343c033e90339c03345032e80328d0323d031e9031880312d030db030890302d02fdb4f49433c36312d28221c18140e09030057524d47433c352f2b26211a140f08004b47433f3a352e2a252019150f0b05004e48433d3a36302c27231d17120904004a413f3936332e28221e19150b090400544e47433c37322c252018120d080400554f4943413c36302a231c16130b0600554e4a46403b36312b251f1c150f08004e4a44413e37322e2b241c17110a05004e49423e38332f2a26211b16110905005a54514a463f3b342f2b231c140c060056514c49433f3b342d242118130d07004f49433e3834302a26231e1a120d06004d47413f3a352f2925211c161009050055514946403a332b28201c16110906004e4b443f39332e28251e18140d070400
  | 9 => 0x3a43039f30399e03946038f1038a103847037f7037a20374f036f80369e03646035ef035900353f504b47403c36302c28231c18130d07004d443e38312c28261e1b1914100803004b49443d38332f2823201b140e0b0600514a413f3a34302d27221b15120f08004e47423c36312c29211c18130f0a07004d47403c37302d26231f1a160f0a040054514b47423d342b25201a15110d09004a46403c39352e2d26211e1d160f0800504945403a342e28241f1c16100a04004b48443e39322d29201b16100e080500544c443f3934332d28241c150f0a060054514845403936302925201a150e0800514b464139342f2b241f18130e0b0700524c47423b36302b251f19150e0d080059514c45423c322c26201b16100906004c45413d38322d2926221c16100b0500
  | 10 => 0x3f8803f2d03ee103e8303e3503de303d8e03d3603ce103c8703c3003be603b8f03b3f03aee03a975856514a423e36312a251e18110c060057514b483f38312e2a211c15110b050047423e38312c2623201d17110e09040058575049463e39352f28201a110d06004a423a352f2a241e1c17120d080402004c47423c39322e27231d18140e0905004c47413c36302925201b19160e090400524d49433f39332b26201c1511090400504b453f39322e27211c1915100b060056514b433d38352e2a241e170f0c0600524c47403b34302a26221a14100b060045403d37332e29221f1b16100e080300504d47443d3a362f2a24201a140d05004a443f39302c2a251f19150e0c0704004b473f3c362e28231d1a15110c060300524e49433f3c342e29221d19130a0800
  | 11 => 0x44d70448004431043d90438204330042df042880423a041e50418704132040d9040870403103fe54c46413f3a362f2b241e18130e070200534d48423d38322c25211c15110b04004b4743403d39342d29231c16100c0600554e4743403a363129251d1813100600535049433e38332c28241f18130d09004a4944403c36312b29241c17100b03004f49433f3b37332d28221d17120c06004e49433e3937312b271f1b120e0b060049413d3934342e27211e1b15100c06004d4a453d352f2c29241e17110b0a05005b544e48433b352f28221a170f0805004f4b453f38322d2925201a140e090500534f49443d37322e2b25231c150e08004d4b48423e37312c29221a150e090400514c433d372f2c271f1b17120e08070045413d383633312a27221f18140f0800
  | 12 => 0x4a1e049c90496e04916048c00486704812047bf0476d0471d046c60467604625045d50457d04528443b3634312c26241c1816120c0704005049433f38342f2925201a130d090300544e4944403d38322d27201a120d0800544d49433e36322d252018110e0a0400514e4a443e3a312b27201a15100a030054504c4440362f2a241e1814100b05004f4c4b43413a342e28211a170f0804004f4c47423b342c28241e18120e0904004c48443e38322b2523201a170e0904004b46423d3b352d261f1c1b150f0a0400514b46433f3a34302b28211d161008004b46403935312c29231d19130e0803004d4744413d34302c25231b18110c06004a45413b35302c2825221c1410080500514c48413b36302c26211b14110c06004f4a47423c332e29221d1b14100b0500
  | 13 => 0x4f4004eee04e9e04e4b04df804da404d5504cfd04cac04c5504bfd04baa04b5a04b0d04aba04a6557514a42403d372f2a231e19130d04004b47413b3833312d2a272019120a04004c463f3936352f2a23201915100a0500504a45413c35312d26211b18100c06004c48423d39322e2a242019150f0b07004d47433d39362f2a2722201a140f09004a474039322e2724201b17130f080200514c453e3a36322a25201b140f0d08004e46444037322c26231e19150d070500535149413c352d27201b16110c060300524b434039352f28231c160f0d0a06004c4944403c37302d28241d160f0903004b46403c36302926211d19140f0c07004a45403a352f2c29241e19120d090400514d48423a35302b241f1916100c07004e48423f3a36312c27231d17100a0500
  | 14 => 0x546d05417053c60536f05318052c7052750521e051d20518605133050e5050980504804ffc04f9b4b464039352e2b24231c1813100b0500504a423e38302824201915100c0701004b443d37312e2c251f1816130f0b0500504c473f3936312e28222018100a0600514a46403c342e2a261e1b160f0b04004b4843403a33302b261e19140f0a04004c45413c37302c2824201a140f090300524d48423d362e28231b18130e0905004947443e38352d28232017150f08030048423d3734302b26221e18120f0a06004e4a47433f3a363027231e17110c07004947403b322c28241e1917130d08030049443e38332f2c28241e19140f0a05004a4542403b342f2b261e1c19150d070048413b3835312b25201c15110d08030058514b48403b36312d251c18110a0600
  | 15 => 0x598d0593d058ed0589605847057fd057a30575605704056b40565a0560f055be0556305510054bf443f3938352f29251e19160f0a0603004a443e3a342f2b26201b15100d0a02004d46403e37322d26211d17130f0a0300544c49464139342c27211b15100d050049453d3b38312d2a242019120c08030046413e3936312b27211d1915120a0600544e48444038342e2823201b130d060047403b332f2b2926211d18140f0c05004b473e39322d27221b1513100c08050047433f3a36322e28231d19120d0b0400524d4b46413b332d29251c14100a0200453e3632302d2926231e1d19130c06004c4843403a342c28231e1a120f0b0900544e4a423e39332f28241d17110a05004e47443c37332c27231e1d18140b08004c463f3b34322d28211b16130d080400
  | 16 => 0x5eb005e6205e0b05db805d6e05d2105ccb05c7805c2505bd505b7505b2405acf05a8005a27059d84845403d36312c26231e1a16110a05004b47443d38332e2a251f1813100c0500524d47413c39312a22201c17110c05004c48433e38342f29251b17100c08060048443e37302b27211b171410090702004a44403c372f2923201b16120f0905004c45403938312d28211c18130e0904005049433f3a362e2c26221b160e0b04004d45413c36322d2a26201c17110e05004d46403b34302a221a16120f060403005b56534e4c463f38302a211a130b06004b45423f37302b27231a17150f0a0600514c433c39342e28242019150f0c08004a43413a353028221f1814120e070200534d47423c34312e29221a17100e07004b44413e38362f2a241f19160f0b0500
  | 17 => 0x63b40636e0631d062cd0627806220061d50618d06141060ec060990604b05ff405f9d05f4d05efe4e47413e3a37322e272019120f090300423e39332f2d2724201b17100a0804004b473f3b36302a26211c19150e0807004b47413f3934302824201a1410090700514d464039332d2826201b180e090500524e4944413b36302b251c160e090400473f3d37322d29231d1916110f0b040044413d3836332d242019130f0d0b070047423c342e292624211f1912100c0700504a433d3a38322e29231f1c170f07004e48413c36332b27201a17120f08030048423c383733312b23201a140f0a050051504b433f3a37332b261f1b140d0900504d49453f3832302b261d17130e09004a45433d3a322e29231e1b16120e08004b46423d3c362f2d28261e17130e0700
  | 18 => 0x68c40687506825067dc0678706738066de0668806637065e6065900653f064f4064a806454064074b45413f3935302a221e1c15100a05004a47403b3935312b27231d18110d08004d47413a35312a2824201b120e0b0200473f3b37352f2c2a241e1815100b05004f4944403a322f2825211b150f0904004845403c37332c2a241f18110a060100524e48403b352e2a272019120d090400504945413c38312b251e1a120c0705004b423c36302b28231c1914130c080300504a423d3a342e27261e1913110b0300514a464139332d27211d1a120d0803004a46403e39322f2a241f1814110b07004946403b36302a28251f1a16100b060048433c3a352d2b25201a1813100c07004f4d463e38332e2725201b14100c0700473f3a3635302d2824201915110d0500
  | 19 => 0x6de906d9906d4206cf306ca506c5206c0306bae06b5806b0106aab06a5706a0e069b706963069135049433d38302b26232018130d0c08004a433f3c3937342d25221e17130d0600524d47433f3a332f2b231b16120b06004b453c38323029221e1b16130d0a06004944403736302e27241e19150f0c07004c49443f3a36332a24201d15100c06004e484239352f2c26241d1715110a0600514c49423d38322a251f19160f0c06004e4a433f3a342e29262019140d090400514d453e3834322926211b1410090600514944403c37322d28211b150f0b0600504a463f3a34312c26221f19120b060044413d39342e2a26231d17140d080400524c463f3b352d28252019130a0705004c47433d39332d2825201a130e0b06004a3f3e37312d2b27221b18120e0b0700
  | 20 => 0x72ee0729f07251071fd071b70716807114070c1070710702506fd006f8206f3206ee006e8e06e3f4e49443f3a37312a24221b140e0905004c49443d3a35302d27231a16110c08004945403b37322b27201f19120d0904004e46413c38322b28231d1915110b040043403a352e2824211f1b18120c0703004c48423e3a34312d251f1710080804004a46423d36322d29241d1713100b04004f47433b352e2a26232017120c0804004a47413c37332d2925211c150f08050049413b36322d27221d1a14100a0602004e48433f3b332d27211c19140d0803004945413d3a322f2c281f1a16110a04004d47433b37332c27201a1712100b04004b453f3d3a342e29231e19120c0705004b443f3a37332b26201b16130e0903004c44413f3a322d2a27211b1612090500
  | 21 => 0x7801077a80775707710076c10766d0761a075c80757707526074d50748407434073e00739307340403e36312c2924221f1c17130e090500544d48443d39322f26221b140f0a06004f45403b39342f2e2a221d140c070500423d37332d2a221e1a1714110b0802004a46423b38362f2a25201c1812090600514f4c453d35322c28211c19150e07004c4a444138342d28231e16140f090600504b45403c36312c27251e1b140d05004b49423d3a352f28231f1c17120c06004d49413a36302c241e1a16140b0705004e48454138322d2724211c170e0705004c47433f39342f2d27201e140f0d06004e4a403b36322b28231e1a16130f0800514946413c3a352e2a241e150f0b06004844403b362e28221c1611100d0705005049433d37332e2826221f19130a0300
  | 22 => 0x7ce907c8c07c3e07bed07b9f07b5907b0907ac707a7807a25079d6079830792e078e40788e0784546413d3430292624201c17130c07030057534d47423c36332b261f170f0c060048403c3836322d26241e17110b0603004d4845413a38312d251f1c18130e06004841403b372f2a25211c17120c060200433e3b36332b251e18140f0e0a0602004a433f3730302d28231d17120e0703003e3a3835322d29241f1a17120e0804004a45413d38342f29221e1c18110c06004d4844413c37302b28201a120d0a04004e48413c362f28231e1a16130e0a05004b443f3b34312b26201c15120d0904004f48443c39332f2c28211c18110d0a0046403833302928201a15120f08050100524a433f38342c29231c18130f0a0600403b37302c2927201a160e0d0b070500
  | 23 => 0x81db0818b08136080e3080910804c07ffd07fab07f5b07f0807ebd07e6e07e2307dce07d8607d37554f49423d37322c28241f1a160f07004a44403b34302b251f1c1a160e0a0500504a44403a362e2a28251e160e0a06004c49423a37312c28231a1612100a06004c46403b37322b28261f1c17130d0600413d3836322d2823201c1714100c04004b45413f3d36312c27241b17110d03004c48433d3938312924211b16110c07004c48443f3a352e2c25221d15100a05004d49433c37312c26231e1a16120d050047423d36312c25211d1816100d0a05004a47433c39352e29221c1813100b060045403d3a34312e27241d18120d0905004f4a463e3b35312a251f1e17100c0600443f3b36302a25221f19140e0a05030049433f3b332e2c26201c1813100c0600
  | 24 => 0x86c30866e08624085d60858f0853f084f4084a9084620840f083be0836f08321082da08288082374b45403a352f2b29231e18150f0b0400514c45403c332f2b27211c17110b050044413d362f2824211e1c1813110c09004845403c3833302c26211b1610090500423d38332c29251f1818120f0c0b09004a45413c34302e25221c17130d09030049433e3935312b26231c1511100a0200463e3a36322c26211b17140f0c060200423c3833302926211c1b150f0a0805004f49423f39352f2b28221c17100a06005049443e37332e2a26221d19120c07004a44413b332f2a27231b17140d09050047433e39342d282727211a15100b0600433d3934302c2625201b17130f0907004d46403b35322c28201b16110e0a05004d48443f3a34312d242016110f090400
  | 25 => 0x8bc008b6d08b1b08acb08a8208a35089e00898d0893f088f4088a00884b0880a087b5087660871348413b3835312e28221e17120f0a04004f48413d38342e2a26221d18110b05004f4a423e3b363129262119130f07030046423e39372f2e2a241f19170d07040047443b35323029231e1b18100c060200463f3b39332f29241b16120f0b0802004d4b464039322c2924201918130e07004b46413e3b37322a251f1c161009040048433e38322e2a241f1812110b0902004946413d362b2925201b17150c0805004e47403b3733312e28211c17110c08004d47423e38322c26221c1513100906003d3933302d2c27221c14100b080401004d4743413e39352d261f1a14120c060049423d3934322c27221b1613100b05004e49443e38332f2825201b130e080300
  | 26 => 0x90b7090640901308fc908f8308f3708ee508e8d08e3f08de908d9708d4808cec08ca508c5508c0b4a463e38342d29251e1b17120d080400504b453f39352f2c27211a18110c06004c47413e3a34302a231d19120e08040046423d3b36302b26221d18140d0805003f3d3935312e2926221b19120d09050047423c3833302a27211d18120c0a05004f4a46403b35322c272118160e0a0500504c49433c342f2a27211e19120d06004a46423d38352f2a23201d17100c0400504944403b37312f29241d17110c07004e46433c36302c26211e19130f09040049423f37302823201b16120f09070500595248433e39322d261f19140f09040044413f3834302a241f1c18140f0a060049423d3934322e2a261d18130d0a0500463f3b342c2825211f1915120d0a0400
  | 27 => 0x959b0954b094fb094a90945c0941a093cd0937d09324092d7092910924a091ff091b10915e09106413b34302d2922221b18140f0c0803004a44403d38312d26211b17110c09040049433b36322d2b2724201a130f0a07004f49433c37302a25211d19120d0904004944403c37322b27251e19130f0c07003c3937342f2a231d1a1713100b0804004942403c39342f2d28241d17110d04004b48443f3936322e29251c160e0a0600554f48433c35302a241d1c17120c07004c46413b352e28251f1c140f0c08030045423c39342d28231f1a140f0b0704003f3d38332c2824201c16130e0b07030046413b36322c2a26221c17130f0905004c4943403c37322c261f1b18130d0700514a46403a36302b23201a15100a0700524e463f3a332c2a221b15140d080200
  | 28 => 0x9a7c09a28099e10998f09937098ef0989909844097fd097ab097580970a096c1096740962e095e04947433b38322e29241d18140d0a07004f49413b3934322d2a201a15100c050046423d39352f2a27211e19150f0b05004d49433e39342c27221d19150f090600554f4945413c332f29211d171009040044403c36312c2723201b15100a050300524b45403a322c27221e1b16120a05005149453f38302b231e1a17120d08040043403d37332d2926221e1714100a04004e4844413c3836322e27241c171109005048433f3a34302c27201b14100b060048423e38362f28251e1812110f0b080047433c372f2a24201d1915100c0703004a48423c39352f2a24201c18130a0400423d3633312d27221f1a150d0c0704004c47403e39352e2924211d170d080400
  | 29 => 0x9f6309f1409ec709e6e09e1f09dd609d9709d4809cf609cac09c5a09c0d09bb909b7009b2809acb4a473f3a35302d2a221d1815120d07004a47433c38332f29241e16120d09040047433e39342f2c27221e19120d070300534c453c37352f2b26211c14100b09004945423c3a332e2826211c150f0a0400423b38332e27241f1c1a15110d0906003b3936302b262422201b17120f0a05004b47423c37332f2b251d19150f0a05004e4642403c39352f29221b17100d050047403e3933312c25211a16120e0905005048413c352f2c2822201e160f0b03004b464138332e2922211e19130e0a05004e4a48433c362f2825201b170d080600433e3a36322d25211e19120f0c06030045423c38332e29241f1a17110c08030058524b463f38322b25211d1710090500
  | 30 => 0xa44a0a3ff0a3a60a3590a3110a2ca0a27c0a22f0a1d80a18d0a13f0a0f20a09b0a04b09ffb09fb348403c38322f2a27201c1b140e0b070047423d38322c27231c17140e0b0a050056524c43403a343029251f18100c06004846413b3632302924201916110a0600423f3a35312d26201c1712100d080600433e38342f2a2825201e18130d0905004946413f3b36322e251f1c15100803004644403b35302b241e1915100d0804004d47433d39352f2c241f19140f0c050047423c37322e2a27231d1914100b06004a433c37352e29251f1b16110b08040049483f3c38312d2b27221c17130a07004e4b463f3834302824211c18150d06004a46423b37312e28221e19150f0906004c48433f3a332a26201e1917110c040044403a373232302922201b15100b0500
  | 31 => 0xa92e0a8e50a8900a8410a7f50a7a70a7510a6f90a6b20a6640a6160a5cd0a57a0a5300a4e00a4944a433e3734302c28221d18120b07020045433f3c37322c27211b18120e0805004e49443f3c35312a25211b14110904004845403935302e29241e1918110903004a45403b34322d27231e17130e09040048433d3b37312824211d1813100c06004e4a46413d3b34322a241c16120c0500514f47423d3b332d29231c16120b0300433f3a35302b231e1b1816100c0803004d4b473e3a342d2a23211d17110c08004945413e37302d2c25211b15110c0700433c39342d28211b1713100d0a0705004e4944403c38322d26211c170f09060046443e3b36322b2a24211c15110c04004b45413c342e2825201c17130f0b080046423f3c37312c27231e1814100b0600
  | 32 => 0xae050adba0ad6d0ad1f0accb0ac840ac3a0abeb0ab9e0ab540ab050aab70aa6f0aa1c0a9c80a97e45403b37312c27201a1716140e0a050046443f3c38302b261f1c1a150f09020047413d39342c2a211c1918130e070300494746413c38332f29221b150e0904004f48423e37312c27221a18140f0b0500413f3b36332d2926221c1813120d05004743403a36322e261d1914100a0603004c49433d37332f2724211c15110b060047433d37322e2a23211a14130f0903004a43403b36312d28261f1a130f0a02004b463e3734302a22211b18110c0904004a453f3a342e2825201a16110d0b060045403c37332e29241f1b17130d0a07004f4a45403937302c29221b140f0b06004f4a454139352f2b261f1b16120d050047403a393328231d1b1614110c0a0400
  | 33 => 0xb2c80b2880b23a0b1e80b1a00b1510b1040b0b30b0660b0160afcd0af820af3a0aeea0ae9b0ae4e544d4a423a322d27221f1c150d0906003d3936332f2825221f1c17120d0b04004a443e36312a2623201b19140e0804004d48453f39342d28201d1c17110a0400453f3a34302c2923201d1713110b04004a45413935302a27221d1a15110c060049423e37312d28231f1b17120d0804004c4a413b362f2b26221f1a130f09060046403b37332c26211c18140f0a0805004b45413b352e29231e1917110e09040048433d3633302e27221d19120d08020044423b362f2b2927231f1914100b0500423f3b37322f2d2927211d17140d06004c46413c3a372f28231b19130d0a05004a48403b3736322d261d17120e0b050049433a37332e28231e1b1715110c0700
  | 34 => 0xb79f0b7540b6fe0b6b10b6660b6160b5cf0b57f0b5310b4f00b4940b45a0b4050b3b20b3660b3224d4843413d3935302a23201b130c080048423d38362e2a281f19140f0b070500524e4844403b35302928231b170e09004b4a454038322e28201a150f0b07010049423b37302824211c19130f0c0803004c463e3a362e2a241f1c15120d08020044403d38322e2a27231b170f0e0603004c46423e3a33312c2a262018120b06004944403c36302f2b26211f1b150c07003d38332e2b26201d1b1714100905030058514a433e3b352e28211d19130b04003735302927231f1c1b1715110b080500504a47433c37322c28241c18161007004b46423d38332f28221b17130e0b030046433e3a35302d29221b1514100b0600403d3935302924211b16140f09070500
  | 35 => 0xbc8d0bc400bbe40bb920bb420bafd0baa90ba5f0ba0b0b9c30b9740b9290b8d80b8870b83d0b7f0423d3a34312c2925211914110e08030048443e3c35322c29241f1a140d090400554f49423c37332d2a241e17120b06004e49423e38352f2b28221c18170c07004b47403d38352f2b29241b140f0a0600403936332c2824221e1c16110d0903004d4a433f38342e2723211b15100d040046423e3836332d27231f1a15100b0500504b46413b36312a25211e17120c050043403d37312f2827231f1a14110b070046413c3934302d27231f1c15110b080046403b35312c2926221c15100c0a05004b46403c37332e2824211e1b140b06004c47443f3833302924201a16100b040045413e39332d29261f1d18140e08050049453f3d36322e29251e18140f0d0800
  | 36 => 0xc1550c1060c0bc0c06a0c01e0bfcd0bf850bf3a0bef00bea00be4f0be000bdb00bd620bd1d0bcd44a453c38332c2927241c17120e0905004a46403b38302c26201b18140f0803004a464138302a24211d15110e0b0803004c48423e39342e2925201b160f0a040045413c37302b2724201e19160e0803004a45413936342d2925201b160e070500453f3b37332c28231e1b140e0a070200443f3935302a2623201a15120f09040047423d37352d27221f17130d0a05030049453d37352e2824211e1a12100b04004845423f3b3933302d261f19130b06004944423c37322c28221d17120c0904004c4a47443d39302d27221c16110a05004847413b343029251e1914100c070400413c38332d2a26211d1816100a07020043403a34302f2c26211c18110b090600
  | 37 => 0xc6280c5dd0c58e0c5490c5000c4a90c4540c4090c3bf0c3750c3240c2d60c28b0c2370c1f10c1a14741403b36322c26201d1814100906004844403936312e2a231e1a15100c06004b463f39332e2a28221f1b15100a050042413d37332d2a231e1a13120f0b040046423b35322e2b28231e1a140b080500514c463f3b362f2a25201914100c06004e4a453f37312e2a26211a15100c060045403b3935302c2923211a120c0703004842403a35312b2924201b15100c040046413933302c27231c17130d0a0706004a47413b332d27231c1a16120c0802004a46433e38353026211b15110b07030046403d3b37342e2b26221c17110d05004d48433e3a342e2b26201a17130c0500443e3936302a24231c181612110d03004c443c37302d27211f1b15100c090400
  | 38 => 0xcae70ca970ca4a0c9fd0c9aa0c9600c90e0c8c00c8770c82d0c7e80c79d0c75b0c70e0c6b80c67534312e2d2724211d1815120f080500004c47423a37312c26221b15110c0805004a443e3935312d2a25201916110c050048423f3a36322d281f1813100e0a07004d49433d37312d2a241d16120d090200443e3d3833302a24201b1714100a05004f4b46413e38352b26211d16130e08004b45413b352d28251f1a14130f0c050047403d37312f2c28251e1b16120a060044403935312b2723211d1a13100c07003e3d3936322c29261e1b15120c09040046403d3937302c28231c18130f0c07003d35322f2c26241e1917130e0905020044413b3935312c26211d1716120b0400514d46423f39322d29241e1814100800413e3b352e282524201a16110f0a0700
  | 39 => 0xcf9c0cf4c0cefa0ceb30ce6b0ce1b0cdd30cd810cd310ccea0cc8f0cc490cc000cbb70cb6a0cb1f4b443f3c38312c29231c18120c0804004c463f3c36302926201b15100a0504004e4947423f38332e28241e16110c0600403d3a34312f27211c1713130c080500423b37312e2a221e1d1b14100c0904004b4b46433f39322b281f1a130d09050046413a35302a28241f1a1916130c05004e48413d39332e28221d17130e0704004a453e3a332f2b29241e1c16130e090045413d37322f29231c19120c07060400564e4b443f39342e27211e16120e0a00413d3831302d25211c1712100d090600423d38332d2a28241e1c1715110b040047423b342f2c2925201816120e0a040049423c3936302a2823211e18110d080045433e3d352f29231f1c17120f0a0500
  | 40 => 0xd45c0d40e0d3c10d37d0d3310d2eb0d2960d2440d1fb0d1b40d1620d1100d0c70d07b0d0320cfec46433e3a35312b25221d18120e0806004a45403936312c25211d18150e06030044413f3b33302a28221d19130e0a05003f3b3432312f2d28241e1916110b07004a433d38322e2a27211e1a16110e0700443e383533302b26201a14120e0905004f4a47423e38322b25201e19141109004d4945403c37332c281e1b15120e0a0044423f3a34312c28231c191310090600423e39342f2c27221e17120f0c0905004e4a45423c39312d29231d18130e0500514b46403b352f2a251f1c17110a050045423e3a34322c26201a17150f08050048413b37302b2923201c1a17110c0500453f3c39332d2924211c17100b0804003f3836312e2b2823201e19140e070400
  | 41 => 0xd9270d8db0d88d0d8420d7f30d7af0d75e0d7100d6be0d66c0d6240d5dc0d58f0d5480d4f20d4a74c47443f3a35302b28221a150d0a0800473e3a342f292623211c17130f0c070048403e3c39312d28221e19130f0c080046413e3a322e2a23211a17100d0903004c463f37312a27261e19140f0b080400413e3d39322e2c28221d17110c0804004a47423d38332f29241f1b14120c07004b46423e3b36322d251f1a15100b07004a443e3835312c281f1b18110c0905004d493f3d332d29211c19140e0b06030046413f3937312b2924221d1a130e060044403a3834322e28231f1b16100a06004743433c35312d2a262019120f0b0800413834322e2b27231e19130e0c070500525049444037312c27221b17130d090048433f3d3a38332d27201a150e070400
  | 42 => 0xdde60dd980dd480dd000dcb80dc700dc240dbd50db8b0db3a0daef0daa10da540da110d9c50d9784944423b362f2a231e1915120c06040049463f3b342e2d2826201a15100c06004a433d39342e2b2624211d18140c0700413d3935312f29251f1a16120e080500423d38332e292721201c171411090500433d38322c2925201d1b1714120b060048403e3d38332e2927221b17130d07004d48443e38322f29241e1a15100b07004442403936342e2a25201a13100c06004a48443d36332e2b26251f19120f060047433f3936352e2a221c16120f0802004d46413e3835322c27221f1a140c06004a45403a352e29221b1713100c0602003b3633302c2724211e1a150f0a0702004743413a322c2824201a19130e09020047413d3935312a25201c18110d0a0500
  | 43 => 0xe2a40e25a0e2160e1d00e1810e1310e0f00e0a60e0570e00c0dfb80df750df1b0ded10de880de3447423f3935312e29251d16120e090300464038342e2c2925211d16110c0803003f3b36332f2c251d1a17120e0b070400423f3a362f2b27231f1d17120f0905004a453f3b36302b2724211d1a150f06004d48443d3a34302c261f1b16120b05003d3b362f2a292623201a17140f0905004945413b38302b251f1a17120d0603004946423b35312c2924201d17110b070046423c3835302e29242019130a0604004d48413d36302c2a27231d18110b07003f3935302c27221c1917110c07060300534e4a45403b35302a221a150f0a030045423e3b37342e2a25211a16100a050045423d39332d27221b17120d060401004f4a48454139342f28241d15100b0600
  | 44 => 0xe7750e7270e6d80e68b0e6400e5f10e5ac0e5600e5120e4c70e4790e4310e3e40e38d0e3420e2f0433e38322d28231f1c181515120a04004b47423a34302b29231e1c19110b050048423c3a342e29241e1b16110b08040046423e39342c2823201e19160f090300433f3c38342e2a2421201915140f08004b47433d39322b27201d1917120e0500433e3a352e26241f1815100d0a06020048443e3937312c251e18150f0b0702004a453d34302a24211a1714100907030047433f3b342e2a26231d1a150d08040047433f3937312926211c1611100a0300413c3835312c2824211c14110e0a03004845403a362f28211b1914110e080600504b44403f39342f29241f19130b040046433f3b37332f2b251e18160e0a04004e4b48443e3936342e272119130d0600
  | 45 => 0xec160ebc50eb740eb310eadf0ea950ea4d0ea020e9c00e9820e9370e8eb0e8a40e8570e8070e7bb413c39322e2b2925201e18140f0705004c4843403d35302b26221d18120c07004d4a464138332c26221c18150e0b0400413c3735322f28211d1b13100a050100504a44403a362e2a27221d14110a040044403d38342d2c28221e18120d0b0600433d3934302c2926201c18120d0906004844403c332e2a231d1a18120c070400413c38332f2b26231e1b16100a0704003835322c2924221f19140f0b0804010047433e382f2b26221f1c18100e07030048423b36332e2a271f1b19120f0b040042403b36302a26211f1d17130d0803004844403b37332d2924201d17130d08004a46403a342f2a241f1b1915100c05004945413c38332e2924201b150d090700
  | 46 => 0xf0de0f08e0f0490eff80efa30ef590ef090eec40ee700ee260edd50ed870ed440ecfd0ecaf0ec5d443f3c3933302c23221a18130d0a05004b47413c3935302d282219150f09050043413933302b281f1d1a130f0e0803004c45403b39352f2a261f19120e0904004e4843403d37342f29251f18110c050045403e39342f2c28251f1a17130d08004a46413d37312c26211d1915110b0600403c3935302b29211e1a1514100a0500514d47433e38312725201815120c05004643403b342e2a26201b130f0c0702004d463e36322d2925221c18140f09040047413d39342f29251f1a14100d0705003d3935302d26211c1814100e0b060300403c37342e2c27211d171511100a06004b47423f38322d28231f1b140d0a07004f4b48443d39312b261e1a13120b0700
  | 47 => 0xf5990f54a0f4fc0f4b80f4640f4170f3cf0f3800f3340f2ea0f2a50f25c0f20e0f1c40f1790f129453f3c38342f2a25211d1714100905004a413c37302e2a25211e1a16120c050047433d38322f2e2c2a2016110b0806003f3a362f2c25221e1c1912100e090600514b463e3b312d2924211d18110d060048423d38332d28201f18130f0d090300443d3b36312f2a26201a140d0a0902004b47433e39342e29221d1a110f0a030047433a37352d2b24211c17150e080600423c39322f2926211e1c150e0b0905003e3a35302d2925201b16120f0a070200443d3a36322b27211d1814110e0a050047423d38312c29241e1a14100c070300443f3b35312e2a231f1c17110c08050047413d3735322d26221b15120c0804004945403a34332d27201c1915120a0600
  | 48 => 0xfa5a0fa140f9bd0f9780f92d0f8db0f88c0f8480f7f20f7aa0f75b0f70f0f6c30f67c0f6280f5e2413c37312d292724201b13110b070500433e3934312d28221f1c18140c0603005048433b36302c28221d16120c090500413935302a26201e1a1813100b08060046413f3934312e27211a14110c0805004e473f3d3835302e2a261e17120c06004c46413e37322f2925221d16140d0800403b35332f2c25211917110d0b0a0500524c46413e3d352d28211a17130c0500433d3a38322f2a25231f1a17130f06004945423e35302c26201c14110b0a05004945403b36322e29231e19140f0b050047413d37332e2a241e1d1816100b0400433e3a3836302a241f1814110d0a05004f45413d38342d2624211914100c0700413c3935312d27221b17150e0a070400
  | 49 => 0xff020feba0fe6a0fe210fdd90fd8b0fd420fcf90fcaa0fc590fc130fbcb0fb880fb330fae40faa23d39342d2b2726221f1918161009040043403c39302c271f1c1916120f0905004a434039312c29231f1b1815100e070044403b3731312c25221b17120e08040045423d37322d2a241e1a17110e090500463f3c37332f2d2824201b18100a060044413f3c3a332e2b26211a140f08050045403c39332c28241e1b17130e0703004a44413c3a36322b251d16120d0a03004e49413936342f2b251e1a140e09050043403c37322b27251f1814100b08050044403c3835312b261f1d19120e090500403b3835332f2a28221e18140f0804004f4b45423f39332f29221d19110b06004944403c36302d2924201a15100a0500403b37313029221e1915120f0a060300
  | 50 => 0x103c31038110333102de102951024710204101ba1017010122100d210084100310ffe70ff970ff4444403a37322d2b27231c19160f0c07003d3939362f2c2624201b16120e0805004a45403c3933302d27211b18110b01004e4a423f3c36302e2c251f1a130a0500443e3b3835302b26231c17130f0c050048413b37332e2b26251e1a130d0a050042403c36312b29251e18140c090402004342403c36322b27201915110d08050047423e3b38332e29251f19140d0906004844413c36312c28251f1a15100b060049443f3b352f28241f1b13110d0801004b48423d3933302b251d16120d0805004d4743423d3a332d261f1b12110e0700443e3b37312d26211d1816130a0705004e48403b3831302a241d1a16120d07004d4944413d3b342e29232017100c0600
  | 51 => 0x108641081a107d41078710735106f0106af1065e10614105c51057710533104e81049f104561040a4d48413d39332f2b252019130e09030046423f3c3835332e27231b15110c0500423f3934322c2925201e18140e0a070046403b362f2b27211d1a15110d0b04004e4c45413d35332e2b25201a130d0400433c383733302921201a1614100b05003e393533312c29241f1914100a0903004c49423e362c2b26221d15100e0c070047433d3933302925201c16140d0a06004c4a453f39312a25221b140f0a0502004b4641413c38322a25211d150f0b0800403d3933322e29241d1a17120a07030045403b33302b2925221f1b120e0b0500433d3a332b2b29231d1715100c08050044413c37332e2c29221f1c17110c05004945423e38342e27241f19150f0a0600
  | 52 => 0x10d1b10cd210c8310c3610bed10b9f10b5410b0410aba10a7110a28109d41098810940108fd108b34944403a34322e2b25211c16100a0400453d3935302b26201d16110e0c0804004d48453d38342f29211d17130d0b070047413e38332d2b26221e17140f0b0600443e372f2d26211b1613100a090603004b46433e3834312c2a251e18130e0700443f3b362f29241e1b16110e0a0604004b463f39332e2826211c17130c030000463f39342f2a29221d1814100c060200443f3a342e2a24221e1b16131009050045423a36312d26231c1b15110b0703004c48403d37322d2b241f1914100c050048433e3a382d2926221e18130e080500453e393734322c29261e1914110e0600403a37302b25221f1c1714110c09050046413a33312b24231f1c18120c060400
  | 53 => 0x111d31118511141110f01109f110511100a10fc310f7310f2210edd10e9a10e4b10e0610dba10d6a43403c36312d28211d19150e0b0804004844403c35302c24211a17130d090700413b38312e2b25211d18120e0a0704004e4a443f3a36312b26221c16120c07004f4644403a36302d27201b18131109004a4644403b34302b27211d18120d070043403b38333128221d1b160e0a08060044423c35312c2923201d1a150e0a04004c48463f3a352e2a221e1c17110a03004b453f38302e292623201a140d070300413b37312d29231e1c1919140d0803003c3833302e2823211c1a18130e09040048423e382f2a25201c1815120c07040044413d3936342d28221c18150f0b070049453e39332f2a25211b17130f0b05004b43413c38312c26221b18140f090500
  | 54 => 0x1167111631115e4115991155611505114ba1146f11428113d41138d1134a112fc112b21125f1121946423c3a362f2b271d191715100a06003c37352e2a26201e1c1713120e0901004946423d3835312d28221d19120b060048443f3c39332e27221d19140d0a05003e393633302c29211c19120d0c0903004f48443d37302b29252019120e0905004744413c38342f2b23201b130c07030045403d3935322e2a241e1b17120b040044403a38322c2823201d17140e0904004e47433e372f2a26201c1915110c0600413c3834312d292523201c16110d0800423f3936332f2b25201b18160e08040047433d3a37312a26201d17130e0a060048423934312c27241f1b17120c0804004e4c47413b352f2c28221f1a120b070041403c37322c29231e1913100b080300
  | 55 => 0x11b1d11acf11a8111a4611a01119bb1197211923118cc1187e1182b117e6117911174d11708116bd413f3a37312b251f1a16120f0c07040046423e3b332c27241e1b19130f0702004c48453e37362f2b27201a15120a060038312d2724241f1b1815120f0d090600433e3a3835302b26201a1816140f050042403a37342e29231d19120d0b070400423d36302b25231f1b17130d0a0702004c49443b38342e29221e1a15100c0700514c49423b39332a25221c160d0702004b46413c38332f2a241d1b17100a05004c46423e3c35302b24201c16120a04003e3b39322e2b27231c16120e0a0803004d48433f39342c28201a140f0d0a0500413835322e2b26231f1b17120c070400413e3834312d27221d19130f0b06030046413c3634302b2725201813100b0600
  | 56 => 0x11fcc11f7d11f3a11ef411ea111e5d11e1a11dce11d7811d2c11cdf11c9011c4811bfe11bb411b63423b3834312d2a24201b16130f0b05004a46433f37322b2824211a14110d06003e3835322c2927241e1b15100e090600433e3b35312c2927211a16100e0904004d4a433d3834302a27211e15100c0800443d38342f2a27211e17130f0c0c05003f38352f2d2925221f1b16110d08040045423b37332d2926201915110a070400514b47423d39342f29201a17130e070047443e3933302c29241e17100b08050048413c352f2d27201d171512100d08004b45403e37312d2b231d1b141109060045403c3835302a25211b17120d07010047423b36302a2624201a15100b07040047453f3936302b28221c18130d0a06004e4a433f3a342e2a27231c15100a0400
  | 57 => 0x124621241e123d41239012348122ff122b71226d1221a121cf121881213e120f7120af120661201347423f3a322b2925221a14100b040400403a39322c2825211e1c17140e09050047433c38332e2a231f1a17140d050300403d3b35312a26211c1915100b070400453f3b342f2924201c1814100905030045423f3b36322e28241c17100e09070045413f3b352c2826211d1a130d090400433d3b332f2b26221e1a15120e0904004b46413e3b352f2a241b18140e0a040045413b36312c29241e1b17110b0603003f3d38342d292523201b14100d080300423f393634312b2823201a14100e0500433d37332d26211d1916140f0c080400413f39342e2a26201b18130d0905020047413d37322d28251f1b18130e0a05004b46403d38322b27231f1a17130b0500
  | 58 => 0x12909128bc1286d12822127d31278412740126f3126ad1266c12624125d81259112548124fe124b044413b352e29211d1a18110f0c07040049443f3935312b251f1d17100d0803004a44403d36312c2825201e17110c04004944413b36302a27231f1b16110e07004a44413e3a36332f2923201a110d03004a45423e3a342a241d1a171310090400403e3835312b28221e18130f0a06020046413d38322e2b2a231d18150f0c0600433a35322e2b241f1b18130d0a0601003b36342f2a231d1815100d0907050200403d3736312e2a231d17140e0b0a030047403b36322d28241c1a15110d090400433c37322f2a24201e1915110c05020045403d39342f29241e1a13100b080400453f39332f2a27241f1d17110f0a04004a48433b36302d27221c17140c070300
  | 59 => 0x12d9912d4d12d0912cc712c7712c3812bf312ba412b5a12b1512ac712a7112a2a129e2129901295245413d36312d2823211f1815100b05004943423c37332d2a241e1c15100b0600423b36352d2b24211b1713110d0703003e3b373431312b27241d18120d0904004c46433d3a35322c28221e16120a03003c37342f2c2825211b19140f0c080500423e3b38332d2622201a16130d0904004947423c39332f2a27211c19140e080046413d3a322d25221d19120d090602003f3c3835302e28231e1c18120d0804004b47413d3a35302a241f19150e080300514c4a453f3b342f2b242019130d0600443f3b39322f2d26201e171310090500413f3b362f2a27211e1914110b0904004c4b45403b352f2a25201a15100a05003b38332d2923201d1a18140e08060300
  | 60 => 0x13233131ea1319a1314b13103130bd130761302d12fdd12f9312f4f12f1012ebc12e7212e2a12ddf46423e3937312c25211c17130d09050045403c37342e2924221c17110b0705004a444039302a26211b1816100b0705004a463e3937312c2925211c16100d090045413e3b37332e27231c1913100b0700403a38322e2a241e1b1714110d090500413c3834302b25211e1b16110f0a060046413e3a312a26241e18140e0906020049463f3a342f2b2825201c16150d030045444039332c27231e1a16120d070200413c3a36332e2a25211a15110e0904003a342d292722201e1915100f0b0804004e47423d38332c29211b1814110d060047423b37342f2a25221b15110c08050044413a35342f2b26231e170e0b07050046433f3933302e2a241d19140f0a0300
  | 61 => 0x136ea1369f1365e13608135bc1357e1352d134d71349113442133f7133b11336113315132c71327c46403e39322b2422211e19100d0a040045423d3935332c27231c1613110b05003b37312d2924221d1816150e0b0905004f49423c352f2c26201b16110c0a050047413d3c38312d28231f1a150f0c04003a36322e2825221e1a17120e0a0602004946403c362f2b221f1c17110b040200504b463f39362e2a29221d18130b0200423e39352e2c28231e19150e0c0605004944413a332b221e1b16120f0d0a040047423c35322a26211b1713130c090400423c3935312d2923221b17140c0902004c48403c39362f2c28211a140e0b060045423c35332e26241d1c15130e0a040049423c38322e29221e1916130d06030044403b342e2a26211d1a16130e090400
  | 62 => 0x13b8f13b4b13afa13ab313a6c13a22139d11398913941138f8138a7138601380c137ca1377c137333a373432302b28231e1b150f0b0602003f3b3833302822201c17150f0b0804004e44403c36332f2b251f1a150e090500443f3936322c2a26201f1b18120e0800423b3a36322b2723201915120e09030046413a35302e2923211c15120d0803004c49423e3936302b26211c18110c0400433b3734302b25221f19130f0d08030041413b3934322e2a272019140e0a040046403c39342f2c24211b19140f0904004e4945403c3836312c261c19130d0900433c3733302c28241d1915130d0701004e49413b38332e27211d1815110c05003e37322c2926211e1a15100f0b0704004946403a36333029211f1915100d060045423e3935322d2826201b160f0c0600
  | 63 => 0x1402313fd813f9513f4913ef513eb313e6713e1813dd613d9113d4613cfe13cb413c6b13c1b13bcc41403b37332f2c2a221c17130f08030045423d37312d26201c18140f0e070300403c3534302a27211d1b1814110b070049423f3b352f2a24211e170f0b0703004f48443e36322e2a261f1c1410090500403d37332e2825221e1916120e07040047433d39352f2a27201b16130f0905004d453f3b33302e28221814100c0905003d3c39312a25211c1915130f0c0802003f3c3934302a26251f1b170f0b070300473f3b38302c27231f1b16130f08050042403c3835302b28201e1715100e0900433f3a35302c2a2723201a140f09040044403d3a33312823201c16130d0a030047423f3a3837312b27221e19110b03004c49413e3a322f29231e1b140f090400
  | 64 => 0x144a61445214416143ce1438714341142f0142ac1425e1421c141cf1418a14143140fe140b61406942403c38322f2b26231c16130d0a07004c45413c37322d25211e1b15100c040036322f2926231f1b1614110e0c0a0500433e38342c2825211d16140f0907020046413d3c37322c251f1a15110c090500433d3834312c27252019140f0a05030049433b37332f2925201c16120c080300403d35312c2a25231d1916120e0905004a47413d37352e28241f1a140f0903003d3c36312e27231e1b16120f0b08040049433f3b36302a241e1c170e0e0c0800443e38322e2b2522201815120d080400443f3b35342e28241f1b17120d0804003e39332f2d27261f1d18120e0b07010045423d3a33302b27241f1b150e0b050049413c3b37332e25201c19130e0a0700
  | 65 => 0x1494a148f5148af1486914825147d4147841473c146f4146ab1466214616145c81457e14539144f04c44423b36332c28201b16140f0905004d48453e39332d27221f1815100b0700423e3a322c26221c1912110e0b070200433c38342f2a26201915130f0b0804003f3b3835332d2824211b18130c0704004c453f3a3834322c221e1a130d08050048423e372f2a28211c1914100b080100443d3a36302d2925211b17130d0a0500403d38312c2623221e1b18120c0b06004846413d3834302b26231d17110c060045423e3a36332f2e27211b15100a040048433c3a35312d241e1814120d07020048463f3b372f2b28231f19140c09030047433e39342e29241d1b14120d080700403b37322f2b26211f1a130e0b060200444039342e2b28221f1d1713110b0600
  | 66 => 0x14dec14da314d5714d0314cb814c6e14c1614bd914b9114b4714b0314ab914a6f14a2b149e11499b45403b37312d2926221c17110e09030046413c35312b2826211d1a15130b06004a45403836322d27251f1c16120b08005048453d3a36333028241d171310080048423f3a36302b261f1c17110a08040047453e37332d28231d1a17130f0b0600524e48423e372f2e251f16110b0604003b352e2d28231e1c17130f0c0b060200433d3937322f2a28241e1c17120c0500463d3c3833312c27211d17110d0703003e3935302f2a28231e1916120f090500463f3a352e2724211e18120f0906030045403e3c35322b26231f19150d0a0700403b3835312b28221d1813100d090500443c39352e2b2522221f19150e0b070043413b34302c28231f170f0c0a070400
  | 67 => 0x1529f1524d15202151b41516b1511a150d3150881503a14feb14fa114f5614f0c14ec314e7b14e35423c37312e2a25231f1a17120f0b04004e4942403a342f2a231e1c13100d060046423f3c37312b27211d181410090700473d3a36322d2a231e1915100b09050046403a34312e2a25211b17110c0805004f4b474138342d27201b18130d090400423e36312f2d26201b1714120e0a050045403a37322e2a241e1b150e0a0603004743403c322b2824221c170f0d0907004b433b36322e2a26201c15110b0906004743403b342f2a2925201b16120c070047413a3a34312a27221c14120e0a040044413b352f2d241f1b18140f0f0c070044423f3b36302b28231d18120e0a0600413d38332a25211c18130d0a06060300413d3a362f2b28251e1b171410080400
  | 68 => 0x15725156d41568f15640155fb155b41556415529154e61548d154501540e153bd153751532f152e446403c34322f2b26231f1a130f0b07004c4944413b36342f27261f18110a0500423e38322e2a28221f1a16130e09040049413d37322f2927231d19120f0a05003d3a3532312d2a23201a17140f0b0700413e3932302a25231e1915110b0903004b47433d39352f2826221b15100a050035302d292826211f1c18130f0c0701003c39332e2926241f1e181511100b0400544f4b46403a362e28221d140f0c07003a36312e2b29221f1a15100d0b0803003e3c38342f27221c1916130e0b0703004c47423c35322a25201a17100d0a0300453e3834302b2826211c18111009050044413e3a36332c28241b17100c05010046413d37322d27231d1814100e050200
  | 69 => 0x15bb615b6a15b2215adb15a9715a4b15a04159bb1597615933158e51589d1585015803157bb1576d3d332d2a28221f1a14120f0d0805030046413d3936322f29211f1a14110c050046413c38332e29231d1812100b06040043413c3735302d2a25211d13110a05003f3c38342f2d28231e1916100b0803004945413c39343028232018120b070200413e3a36312b27221f1716140e08050045433d3633302925201d1a120f0a06003e3b38332c2a2926211d1b160d0904003f3b3734322d28221e1c16110e0a050046443f3b35322d29221f1a130c0a050046443e3a37302b27201a16110d0b040048423d3b37332c29221e18120e0d04004742403c37322b2a231d1815100c0600413b3833312e2b28241d18120b07040049433d39343028251f1d1a140e080300
  | 70 => 0x160521600515fba15f7715f2815edc15e9215e4315dfc15db215d6e15d2215cd115c8515c4715bfa575049443d37322d27221b130e0b07004948423d3934302a27221d15100c070048423d36312d2a2724201b15100c06003d3b37322d2825231f1b16130e0b06004c46403d3a34302b231d18120e09040048453f3d36332b2823201c18110c0500443f3d3a342f2a25221d17130c07050049423933302f28201c1914110e080400423d3834312e2a241f1c18120d0601004542403c36332f2a251f1c19100905003e3a36322c27221f1d191512100a03004742413d38322c2a241c18130e0902004b454239332e2926201c1a140f0a050047433e3c37302b26221e1b140f0d08003b38332c28241f1d1a14110d0b0702004846433f3a353029242019130e080400
  | 71 => 0x164f9164a91645f16413163cd163821633f162f7162ac162661621c161d41618916145160f9160b04c45423d37302a2523201913100c04004c47433e3c382f27231c1914120c060046403b3937312a26211e18150f0b060048453f3a3835302b261f1c16110a0400433f3835312e2a27231d19150d08040044403b362f2c28221e1a14100d0d0600413c3935312b29251e1a16120e0a0800423d3a3533302c221d1b14110e0903004544413a38322c2927221d17110b0500443f3c38312b2623201d17120e0a0500443f3b37343029231e1813120d0a0400423f3a35342f2c281f1b140f09070300453f3b3733302b27221d19140d080300403c3a332f2d231e1913100e0b08040048403b36312b29221f1d17100b050200473f3e3932302b27211a140f0a060200
  | 72 => 0x169ab1696216916168c91687f16839167ef167a21675616711166c7166771662c165e416595165493f3b38342e2726201a1816140f090500443e3a342f2a27221d18140f0c09070048433e36312c28221e1a17110d08040047413c3935322d2a251f1c160f09060048443f39352e2a26241f1b16100a0500413b36322e2a221f1c1915110f09060046413b362e2c27241f1c17110c0802004946413b35313029261e1917110a050046413b37332e29211b16120e0a060400403a3733302d2925221f1a120f0b0500473f37332f2c261d1c1a14120e0702004b47454038332d28252019150d0a060044443e3b37312e28231c18130e0a0600413f3c372e2822201f1c17120d0a06004c48423d3a38312d28251f18110a070047433f3b35322c2a231e141009050200
  | 73 => 0x16e1216dc616d8116d3f16cfb16cb416c6b16c2e16be316b9d16b5916b0f16ac616a8016a36169ee4c47423d3936312d29231c150e0905004844413c3934302a221c1916130f0a0044413c37322d2825201a16120c0904003e38332e2927231e18150f0e0a0802003f3a35312b2722211e1a1816100c070042403935302e2d29201a18110e0a0400443d3b35312b2a262019160f090504003b37312f2b2724201c1814100a06030046403f3c342e27221e1a16100d080600413d3b37352d2724211d1913100b0600413b34312e2826211d1912100f0a0500453f3a342e2a28221d1c16130a0806004644403a34302b241f1a130d09080500413c3933302e2a25231e18130e090400433f3936332e2d2725211d1710090600413f3a33322c29261e1b16120c080500
  | 74 => 0x172a91726a1721d171cf171891714117100170b4170691702716fe316f8c16f4b16eff16eb016e624744403a34302b25211c16150d0803003c3735312d2a26201f1915130f0d070048423d3733302a251f1e17130e06040049443d3836322c29261d18120e060400423f3d3a35322b25201b17110e0b060047423d3836302c26231e1914110b05003b37312e2c2a221e1c1613100e07040048413a3534312b28211d19140f0904004945433e3a3634322f2c231a120b0500403935322b2826201f1a15110d080400413a36332d2723221f18130f0b060200514c48423e39302a231e18130d0b05003d37312f2d2a2420201b16131008040046413b38342f2b27201c1a150d0804004744403c37312d2b221d1a150f0804004b4743403a342e2a241d17110c0a0700
  | 75 => 0x17727176d8176961764d17607175ba1756e17521174e1174991745917417173d8173821733f172f446423d3a362f2a26211e18110b0904004a443e37312b2824201a1511090605003d3c36312b2524211c1a18120e0b050043403734312c2a27211b150e0b0500003f3a3836302a25221d1a16130f08040047423b3935312d28211c16100c0704004744403a342d2926231b1813100b050049443e3a3635312a241f1c16100a06003d3b372e2a23211b1614100c070705004440393832312e28231f19140c0804003e38302d2a27211f1b16120f0c0704003f3e3937312a241f1b1814100b0803003a35332f2c27241d1815100e0a090400514a44413b38322c241f17140d090500413c3a36312d2a201c1713110d0803004844403d38322f29221b171310090400
  | 76 => 0x17bc317b7b17b3317ae417a9317a5417a00179b51797517930178ec178a01785417803177b11777144413e37322f2a2625211a16100a0600443f3b36332e2926211e1a17120b07004643403d39352d25221d18120e06030048413d38312b26211c1815130e0b05004c4a433c39352d29221c16100c0602003b37342f2d2c27211d1813100b0604004f48433d35302b2825201a160e09020047433e38332a25201b1812100b0704003c3838352f2a251f1c18130e0d0a0400433f38322c2a221c18150f0e070501003f3c39342f2b27231c1915120c05030048433f3934312e26211c16150d0a050048443c36312e2723211b18120d0901004847423935312d27241f18140f0a04004e4a46423e3a37332e2b231b170d06003c38342f2c27201c18130e0b07050400
  | 77 => 0x17c5217c0b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000423d3836302c29221f1b15110c050200
  | _ => 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile0 : rankRowsOK rankData 0 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 256 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile1 : rankRowsOK rankData 256 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 512 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile2 : rankRowsOK rankData 512 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 768 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile3 : rankRowsOK rankData 768 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 1024 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile4 : rankRowsOK rankData 1024 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 1280 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile5 : rankRowsOK rankData 1280 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 1536 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile6 : rankRowsOK rankData 1536 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 1792 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile7 : rankRowsOK rankData 1792 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 2048 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile8 : rankRowsOK rankData 2048 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 2304 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile9 : rankRowsOK rankData 2304 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 2560 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile10 : rankRowsOK rankData 2560 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 2816 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile11 : rankRowsOK rankData 2816 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 3072 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile12 : rankRowsOK rankData 3072 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 3328 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile13 : rankRowsOK rankData 3328 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 3584 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile14 : rankRowsOK rankData 3584 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 3840 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile15 : rankRowsOK rankData 3840 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 4096 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile16 : rankRowsOK rankData 4096 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 4352 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile17 : rankRowsOK rankData 4352 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 4608 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile18 : rankRowsOK rankData 4608 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 4864 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile19 : rankRowsOK rankData 4864 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 5120 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile20 : rankRowsOK rankData 5120 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 5376 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile21 : rankRowsOK rankData 5376 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 5632 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile22 : rankRowsOK rankData 5632 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 5888 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile23 : rankRowsOK rankData 5888 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 6144 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile24 : rankRowsOK rankData 6144 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 6400 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile25 : rankRowsOK rankData 6400 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 6656 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile26 : rankRowsOK rankData 6656 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 6912 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile27 : rankRowsOK rankData 6912 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 7168 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile28 : rankRowsOK rankData 7168 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 7424 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile29 : rankRowsOK rankData 7424 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 7680 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile30 : rankRowsOK rankData 7680 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 7936 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile31 : rankRowsOK rankData 7936 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 8192 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile32 : rankRowsOK rankData 8192 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 8448 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile33 : rankRowsOK rankData 8448 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 8704 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile34 : rankRowsOK rankData 8704 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 8960 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile35 : rankRowsOK rankData 8960 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 9216 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile36 : rankRowsOK rankData 9216 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 9472 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile37 : rankRowsOK rankData 9472 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 9728 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile38 : rankRowsOK rankData 9728 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 9984 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile39 : rankRowsOK rankData 9984 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 10240 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile40 : rankRowsOK rankData 10240 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 10496 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile41 : rankRowsOK rankData 10496 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 10752 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile42 : rankRowsOK rankData 10752 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 11008 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile43 : rankRowsOK rankData 11008 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 11264 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile44 : rankRowsOK rankData 11264 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 11520 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile45 : rankRowsOK rankData 11520 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 11776 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile46 : rankRowsOK rankData 11776 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 12032 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile47 : rankRowsOK rankData 12032 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 12288 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile48 : rankRowsOK rankData 12288 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 12544 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile49 : rankRowsOK rankData 12544 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 12800 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile50 : rankRowsOK rankData 12800 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 13056 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile51 : rankRowsOK rankData 13056 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 13312 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile52 : rankRowsOK rankData 13312 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 13568 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile53 : rankRowsOK rankData 13568 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 13824 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile54 : rankRowsOK rankData 13824 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 14080 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile55 : rankRowsOK rankData 14080 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 14336 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile56 : rankRowsOK rankData 14336 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 14592 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile57 : rankRowsOK rankData 14592 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 14848 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile58 : rankRowsOK rankData 14848 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 15104 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile59 : rankRowsOK rankData 15104 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 15360 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile60 : rankRowsOK rankData 15360 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 15616 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile61 : rankRowsOK rankData 15616 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 15872 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile62 : rankRowsOK rankData 15872 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 16128 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile63 : rankRowsOK rankData 16128 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 16384 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile64 : rankRowsOK rankData 16384 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 16640 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile65 : rankRowsOK rankData 16640 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 16896 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile66 : rankRowsOK rankData 16896 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 17152 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile67 : rankRowsOK rankData 17152 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 17408 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile68 : rankRowsOK rankData 17408 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 17664 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile69 : rankRowsOK rankData 17664 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 17920 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile70 : rankRowsOK rankData 17920 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 18176 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile71 : rankRowsOK rankData 18176 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 18432 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile72 : rankRowsOK rankData 18432 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 18688 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile73 : rankRowsOK rankData 18688 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 18944 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile74 : rankRowsOK rankData 18944 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 19200 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile75 : rankRowsOK rankData 19200 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 19456 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile76 : rankRowsOK rankData 19456 256 = true := by
  iterate 32 (apply rankBlockStep rankData _ 19712 (by decide); · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tile77 : rankRowsOK rankData 19712 16 = true := by
  iterate 2 (apply rankBlockStep rankData _ 19728 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
private theorem rankData_ok : rankRowsOK rankData 0 19728 = true := (rankRows_join rankData 0 256 19472 tile0 (rankRows_join rankData 256 256 19216 tile1 (rankRows_join rankData 512 256 18960 tile2 (rankRows_join rankData 768 256 18704 tile3 (rankRows_join rankData 1024 256 18448 tile4 (rankRows_join rankData 1280 256 18192 tile5 (rankRows_join rankData 1536 256 17936 tile6 (rankRows_join rankData 1792 256 17680 tile7 (rankRows_join rankData 2048 256 17424 tile8 (rankRows_join rankData 2304 256 17168 tile9 (rankRows_join rankData 2560 256 16912 tile10 (rankRows_join rankData 2816 256 16656 tile11 (rankRows_join rankData 3072 256 16400 tile12 (rankRows_join rankData 3328 256 16144 tile13 (rankRows_join rankData 3584 256 15888 tile14 (rankRows_join rankData 3840 256 15632 tile15 (rankRows_join rankData 4096 256 15376 tile16 (rankRows_join rankData 4352 256 15120 tile17 (rankRows_join rankData 4608 256 14864 tile18 (rankRows_join rankData 4864 256 14608 tile19 (rankRows_join rankData 5120 256 14352 tile20 (rankRows_join rankData 5376 256 14096 tile21 (rankRows_join rankData 5632 256 13840 tile22 (rankRows_join rankData 5888 256 13584 tile23 (rankRows_join rankData 6144 256 13328 tile24 (rankRows_join rankData 6400 256 13072 tile25 (rankRows_join rankData 6656 256 12816 tile26 (rankRows_join rankData 6912 256 12560 tile27 (rankRows_join rankData 7168 256 12304 tile28 (rankRows_join rankData 7424 256 12048 tile29 (rankRows_join rankData 7680 256 11792 tile30 (rankRows_join rankData 7936 256 11536 tile31 (rankRows_join rankData 8192 256 11280 tile32 (rankRows_join rankData 8448 256 11024 tile33 (rankRows_join rankData 8704 256 10768 tile34 (rankRows_join rankData 8960 256 10512 tile35 (rankRows_join rankData 9216 256 10256 tile36 (rankRows_join rankData 9472 256 10000 tile37 (rankRows_join rankData 9728 256 9744 tile38 (rankRows_join rankData 9984 256 9488 tile39 (rankRows_join rankData 10240 256 9232 tile40 (rankRows_join rankData 10496 256 8976 tile41 (rankRows_join rankData 10752 256 8720 tile42 (rankRows_join rankData 11008 256 8464 tile43 (rankRows_join rankData 11264 256 8208 tile44 (rankRows_join rankData 11520 256 7952 tile45 (rankRows_join rankData 11776 256 7696 tile46 (rankRows_join rankData 12032 256 7440 tile47 (rankRows_join rankData 12288 256 7184 tile48 (rankRows_join rankData 12544 256 6928 tile49 (rankRows_join rankData 12800 256 6672 tile50 (rankRows_join rankData 13056 256 6416 tile51 (rankRows_join rankData 13312 256 6160 tile52 (rankRows_join rankData 13568 256 5904 tile53 (rankRows_join rankData 13824 256 5648 tile54 (rankRows_join rankData 14080 256 5392 tile55 (rankRows_join rankData 14336 256 5136 tile56 (rankRows_join rankData 14592 256 4880 tile57 (rankRows_join rankData 14848 256 4624 tile58 (rankRows_join rankData 15104 256 4368 tile59 (rankRows_join rankData 15360 256 4112 tile60 (rankRows_join rankData 15616 256 3856 tile61 (rankRows_join rankData 15872 256 3600 tile62 (rankRows_join rankData 16128 256 3344 tile63 (rankRows_join rankData 16384 256 3088 tile64 (rankRows_join rankData 16640 256 2832 tile65 (rankRows_join rankData 16896 256 2576 tile66 (rankRows_join rankData 17152 256 2320 tile67 (rankRows_join rankData 17408 256 2064 tile68 (rankRows_join rankData 17664 256 1808 tile69 (rankRows_join rankData 17920 256 1552 tile70 (rankRows_join rankData 18176 256 1296 tile71 (rankRows_join rankData 18432 256 1040 tile72 (rankRows_join rankData 18688 256 784 tile73 (rankRows_join rankData 18944 256 528 tile74 (rankRows_join rankData 19200 256 272 tile75 (rankRows_join rankData 19456 256 16 tile76 (rankRows_join rankData 19712 16 0 tile77 (by rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem unifiedRank_sound (x : ℕ) (h : x ≤ 1262592) : packedRank rankData x = Nat.count Nat.Prime x :=
  packed_correct _ _ (by decide +kernel) rankData_ok x (by omega)


private def tabRank (z : ℕ) := packedRank rankData z
private theorem tabRank_sound {z : ℕ} (hz : z < 53248) : tabRank z = Nat.count Nat.Prime z :=
  unifiedRank_sound z (by omega)

private def pairedTerms (rank : ℕ → ℕ) (x start : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => pairedTerms rank x start k +
    if smallPrimeFlag (start+k) then rank (x/(start+k)+1) - rank (start+k) else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem pairedTerms_sum (rank : ℕ → ℕ) (x start k : ℕ) :
    pairedTerms rank x start k = ∑ p ∈ Finset.Ico start (start+k),
      if p.Prime then rank (x/p+1)-rank p else 0 := by
  induction k with
  | zero => simp [pairedTerms]
  | succ k ih =>
    rw [show start+(k+1) = (start+k)+1 by omega, Finset.sum_Ico_succ_top (by omega : start ≤ start+k)]
    simp only [pairedTerms, ih, smallFlag_iff]

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem pairedTerms_add (rank : ℕ → ℕ) (x start a b : ℕ) :
    pairedTerms rank x start (a+b) = pairedTerms rank x start a + pairedTerms rank x (start+a) b := by
  induction b with
  | zero => simp [pairedTerms]
  | succ b ih =>
    change pairedTerms rank x start (a+b) + _ = pairedTerms rank x start a + (pairedTerms rank x (start+a) b + _)
    rw [ih, Nat.add_assoc, Nat.add_assoc start a b]
    rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem pairedTerms_join {rank : ℕ → ℕ} {x start a b left right result : ℕ}
    (f : pairedTerms rank x start a = left) (g : pairedTerms rank x (start+a) b = right)
    (total : left+right = result) : pairedTerms rank x start (a+b) = result := by
  rw [pairedTerms_add,f,g,total]

private def pairChunksOK (rank : ℕ → ℕ) (x : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | start, (width,delta)::rest => (pairedTerms rank x start width == delta) &&
      pairChunksOK rank x (start+width) rest

private theorem pairChunks_cons {rank : ℕ → ℕ} {x start width delta : ℕ} {rest : List (ℕ × ℕ)}
    (term : pairedTerms rank x start width = delta) (tail : pairChunksOK rank x (start+width) rest = true) :
    pairChunksOK rank x start ((width,delta)::rest) = true := by simp [pairChunksOK,term,tail]

private theorem pairChunks_sound (rank : ℕ → ℕ) (x start : ℕ) (rows : List (ℕ × ℕ))
    (ok : pairChunksOK rank x start rows = true) :
    pairedTerms rank x start (rows.map Prod.fst).sum = (rows.map Prod.snd).sum := by
  induction rows generalizing start with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨width,delta⟩ := row
    simp only [pairChunksOK, Bool.and_eq_true, beq_iff_eq] at ok
    simp only [List.map_cons, List.sum_cons, pairedTerms_add, ok.1, ih (start+width) ok.2]

private theorem pairChunks_value {rank : ℕ → ℕ} {x start width delta : ℕ} (rows : List (ℕ × ℕ))
    (ok : pairChunksOK rank x start rows = true) (size : (rows.map Prod.fst).sum = width)
    (total : (rows.map Prod.snd).sum = delta) : pairedTerms rank x start width = delta := by
  have h := pairChunks_sound rank x start rows ok
  rwa [size,total] at h

private theorem sumFromRows {rank : ℕ → ℕ} {x start a b left total : ℕ}
    (rows : List (ℕ × ℕ)) (previous : pairedTerms rank x start a = left)
    (ok : pairChunksOK rank x (start+a) rows = true)
    (size : (rows.map Prod.fst).sum = b) (sum : left+(rows.map Prod.snd).sum = total) :
    pairedTerms rank x start (a+b) = total :=
  pairedTerms_join previous (pairChunks_value rows ok size rfl) sum


set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem pairTransfer (rank : ℕ → ℕ)
    (reads : ∀ z < 53248, rank z = Nat.count Nat.Prime z)
    (computed : (∑ p ∈ Finset.Ico 231 (231+3270), if p.Prime then rank (12251548/p+1)-rank p else 0) = 453355) :
    (∑ p ∈ primeInterval 231 (Nat.sqrt 12251548),
      (Nat.count Nat.Prime (12251548/p+1)-Nat.count Nat.Prime p)) = 453355 := by
  have sqrtEq : Nat.sqrt 12251548 = 3500 := by decide +kernel
  rw [sqrtEq]
  have transferred : (∑ p ∈ primeInterval 231 3500, (rank (12251548/p+1)-rank p)) =
      ∑ p ∈ primeInterval 231 3500, (Nat.count Nat.Prime (12251548/p+1)-Nat.count Nat.Prime p) := by
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    have ub : 12251548/p ≤ 12251548/231 := Nat.div_le_div_left lo (by decide : 0 < 231)
    rw [reads p (by omega),reads _ (by omega)]
  rw [← transferred, primeInterval, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_filter]
  rw [show 231+3270 = 3500+1 by decide] at computed
  exact computed

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem count_from_meissel_values {c x sv small correction answer : ℕ}
    (pos : 0 < c) (within : c ≤ x) (room : x < (c+1)^3)
    (rough : roughCount c x = sv) (cut : Nat.count Nat.Prime (c+1) = small)
    (pairs : (∑ p ∈ primeInterval (c+1) x.sqrt,
      (Nat.count Nat.Prime (x/p+1)-Nat.count Nat.Prime p)) = correction)
    (total : answer+1+correction = sv+small) : Nat.count Nat.Prime (x+1) = answer := by
  have law := meissel_rank pos within room
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem first_count_transfer
    (rough : roughCount 230 12251548 = 1256748)
    (pairs : (∑ p ∈ primeInterval (230+1) (Nat.sqrt 12251548),
      (Nat.count Nat.Prime (12251548/p+1)-Nat.count Nat.Prime p)) = 453355) :
    Nat.count Nat.Prime (12251548+1) = 803442 := by
  have cut : Nat.count Nat.Prime (230+1) = 50 := by decide +kernel
  exact @count_from_meissel_values 230 12251548 1256748 50 453355 803442
    (by decide) (by decide) (by decide) rough cut pairs (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check12251548_0 : pairedTerms tabRank 12251548 231 128 = 92281 := by
  let rows : List (ℕ × ℕ) := [(8,5320),(8,10348),(8,4966),(8,4860),(8,9423),(8,9180),(8,8941),(8,4311),(8,0),(8,4134),(8,12146),(8,0),(8,3859),(8,3791),(8,7365),(8,3637)]
  have ok : pairChunksOK tabRank 12251548 (231+0) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms tabRank 12251548 (231+0) 128 = 92281 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=0) (b:=128) (left:=0) (right:=92281) rfl here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check12251548_1 : pairedTerms tabRank 12251548 231 256 = 157501 := by
  let rows : List (ℕ × ℕ) := [(8,3574),(8,6953),(8,3393),(8,6669),(8,3251),(8,3219),(8,3163),(8,6180),(8,0),(8,6008),(8,5893),(8,2902),(8,5681),(8,5610),(8,0),(8,2724)]
  have ok : pairChunksOK tabRank 12251548 (231+128) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=128) rows check12251548_0 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check12251548_2 : pairedTerms tabRank 12251548 231 552 = 253033 := by
  let rows : List (ℕ × ℕ) := [(64,23030),(64,24776),(64,22430),(8,1933),(8,1911),(8,1885),(8,1860),(8,0),(8,1838),(8,3620),(8,1789),(8,1780),(8,3507),(8,1740),(8,3433),(8,0)]
  have ok : pairChunksOK tabRank 12251548 (231+256) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=296) rows check12251548_1 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check12251548_3 : pairedTerms tabRank 12251548 231 680 = 281090 := by
  let rows : List (ℕ × ℕ) := [(8,1678),(8,1657),(8,0),(8,3254),(8,1605),(8,4780),(8,0),(8,1565),(8,1537),(8,3057),(8,1520),(8,1500),(8,2978),(8,1480),(8,0),(8,1446)]
  have ok : pairChunksOK tabRank 12251548 (231+552) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=128) rows check12251548_2 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check12251548_4 : pairedTerms tabRank 12251548 231 808 = 306467 := by
  let rows : List (ℕ × ℕ) := [(8,1438),(8,1427),(8,1413),(8,2790),(8,1380),(8,1371),(8,0),(8,2695),(8,1333),(8,1322),(8,2611),(8,0),(8,2561),(8,2537),(8,0),(8,2499)]
  have ok : pairChunksOK tabRank 12251548 (231+680) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=128) rows check12251548_3 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check12251548_5 : pairedTerms tabRank 12251548 231 1664 = 404649 := by
  let rows : List (ℕ × ℕ) := [(8,1239),(8,2450),(8,1213),(64,11713),(64,7680),(64,9311),(64,9670),(64,6368),(64,5943),(64,8892),(64,6816),(64,7845),(64,4681),(64,5087),(64,4207),(64,5067)]
  have ok : pairChunksOK tabRank 12251548 (231+808) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=856) rows check12251548_4 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check12251548_6 : pairedTerms tabRank 12251548 231 2688 = 448352 := by
  let rows : List (ℕ × ℕ) := [(64,3739),(64,4488),(64,3770),(64,4418),(64,2472),(64,3078),(64,3245),(64,3360),(64,2493),(64,1442),(64,2161),(64,1731),(64,2710),(64,1630),(64,1659),(64,1307)]
  have ok : pairChunksOK tabRank 12251548 (231+1664) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows check12251548_5 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch51 : pairedTerms tabRank 12251548 231 3270 = 453355 := by
  let rows : List (ℕ × ℕ) := [(64,1013),(64,893),(64,774),(64,562),(64,623),(64,430),(64,447),(64,171),(64,89),(6,1)]
  have ok : pairChunksOK tabRank 12251548 (231+2688) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=582) rows check12251548_6 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partner_sum_witness : ∃ rank : ℕ → ℕ,
    (∀ z < 53248, rank z = Nat.count Nat.Prime z) ∧
    (∑ p ∈ Finset.Ico 231 (231+3270), if p.Prime then rank (12251548/p+1)-rank p else 0) = 453355 := by
  refine ⟨tabRank, fun _ h => tabRank_sound h, ?_⟩
  exact (pairedTerms_sum tabRank 12251548 231 3270).symm.trans batch51

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem first_partner_rank (rough : roughCount 230 12251548 = 1256748) :
    Nat.count Nat.Prime 12251549 = 803442 := by
  obtain ⟨rank,reads,sum⟩ := partner_sum_witness
  exact first_count_transfer rough (pairTransfer rank reads sum)


set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem first_partner_endpoint : Nat.count Nat.Prime 12251549 = 803442 := first_partner_rank first_survivor_certificate

private def cut51 := 233 :: cut50
private def cut52 := 239 :: cut51
private def cut53 := 241 :: cut52
private def cut54 := 251 :: cut53
private def cut55 := 257 :: cut54
private def cut56 := 263 :: cut55
private def cut57 := 269 :: cut56
private def cut58 := 271 :: cut57
private def cut59 := 277 :: cut58
private def cut60 := 281 :: cut59
private def cut61 := 283 :: cut60
private def cut62 := 293 :: cut61
private def cut63 := 307 :: cut62
private def cut64 := 311 :: cut63
private def cut65 := 313 :: cut64
private def cut66 := 317 :: cut65
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch32431180Base : aboveWheel cut4 32431180 = 7412841 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch32431180At12 : aboveWheel cut12 32431180 = 4823216 := by
  let rows : List PhiRow := [(11,673894,673894),(13,570219,518380),(17,436050,365918),(19,390150,308137),(23,322298,241155),(29,255615,182940),(31,239124,165231),(37,200347,133970)]
  have ok : phiRowsOK cut4 32431180 (cut4.take 0) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut4) (trail:=cut4.take 0) (initial:=7412841) rows batch32431180Base ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch32431180At20 : aboveWheel cut20 32431180 = 4143959 := by
  let rows : List PhiRow := [(41,117631,117631),(43,112168,109446),(47,102620,97824),(53,91008,84948),(59,81753,74908),(61,79074,71262),(67,71989,63852),(71,67943,59386)]
  have ok : phiRowsOK cut12 32431180 (cut12.take 0) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut12) (trail:=cut12.take 0) (initial:=4823216) rows batch32431180At12 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch32431180At32 : aboveWheel cut32 32431180 = 3664935 := by
  let rows : List PhiRow := [(73,56951,56951),(79,52617,51896),(83,50080,48749),(89,46706,44879),(97,42851,40655),(101,41147,38588),(103,40346,37415),(107,38825,35590),(109,38114,34552),(113,36766,32968),(127,32691,28973),(131,31698,27808)]
  have ok : phiRowsOK cut20 32431180 (cut20.take 0) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut20.take 0) (initial:=4143959) rows batch32431180At20 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch32431180At44 : aboveWheel cut44 32431180 = 3411107 := by
  let rows : List PhiRow := [(137,30297,26322),(139,29867,25707),(149,27850,23730),(151,27479,23221),(157,26417,22125),(163,25442,21133),(167,24829,20459),(173,23962,19586),(179,23149,18763),(181,22898,18428),(191,21684,17320),(193,21458,17034)]
  have ok : phiRowsOK cut20 32431180 (cut32.take 12) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut32.take 12) (initial:=3664935) rows batch32431180At32 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch32431180At56 : aboveWheel cut56 32431180 = 3244513 := by
  let rows : List PhiRow := [(197,21022,16588),(199,20811,16318),(211,19619,15295),(223,18542,14370),(227,18225,14060),(229,18067,13869),(233,17752,13565),(239,17298,13167),(241,17153,12998),(251,16463,12445),(257,16075,12118),(263,15702,11801)]
  have ok : phiRowsOK cut20 32431180 (cut44.take 24) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut44.take 24) (initial:=3411107) rows batch32431180At44 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch32431180At66 : aboveWheel cut66 32431180 = 3138697 := by
  let rows : List PhiRow := [(269,15346,11499),(271,15236,11387),(277,14899,11126),(281,14680,10947),(283,14576,10851),(293,14079,10492),(307,13427,10033),(311,13249,9903),(313,13169,9842),(317,13007,9736)]
  have ok : phiRowsOK cut20 32431180 (cut56.take 36) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut56.take 36) (initial:=3244513) rows batch32431180At56 ok (by decide +kernel) (by decide +kernel)

private theorem secondFixed66 : aboveWheel cut66 32431180 = 3138697 := batch32431180At66

private def advanceCut (start : ℕ) : ℕ → List ℕ
  | 0 => []
  | j+1 => if smallPrimeFlag (start+j+1) then (start+j+1) :: advanceCut start j else advanceCut start j

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem ordered_extend (start j : ℕ) :
    orderedPrimes (start+j) = advanceCut start j ++ orderedPrimes start := by
  induction j with
  | zero => simp [advanceCut]
  | succ j ih =>
    rw [show start+(j+1) = (start+j)+1 by omega, orderedPrimes, advanceCut]
    simp only [smallFlag_iff]
    split <;> simp_all

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondCut_exact : orderedPrimes 318 = cut66++wheelBasis := by
  have e := ordered_extend 230 88
  have small : advanceCut 230 88 = [317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233] := by decide +kernel
  rw [small, firstCut_exact] at e
  exact e
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem second_survivor_certificate : roughCount 318 32431180 = 3138697 := by
  have valid := ordered_valid 318
  have pr := fun p h => ((in_ordered 318 p).mp h).1
  have count := phiEval_sound _ valid.2 pr 32431180
  rw [ordered_set, survivors_at_cutoff (by decide : 0 < 32431180)] at count
  rw [←count, ←shortPhi_correct _ valid.1 valid.2 pr, secondCut_exact, ←aboveWheel_eq]
  exact secondFixed66
private def wideRank (z : ℕ) := packedRank rankData z
private theorem wideRank_sound {z : ℕ} (hz : z < 102400) : wideRank z = Nat.count Nat.Prime z :=
  unifiedRank_sound z (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check32431180_0 : pairedTerms wideRank 32431180 319 128 = 162704 := by
  let rows : List (ℕ × ℕ) := [(8,0),(8,9351),(8,9204),(8,17863),(8,8807),(8,8675),(8,16867),(8,8252),(8,16237),(8,7913),(8,7837),(8,7691),(8,15014),(8,0),(8,14637),(8,14356)]
  have ok : pairChunksOK wideRank 32431180 (319+0) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms wideRank 32431180 (319+0) 128 = 162704 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=0) (b:=128) (left:=0) (right:=162704) rfl here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check32431180_1 : pairedTerms wideRank 32431180 319 256 = 282996 := by
  let rows : List (ℕ × ℕ) := [(8,7064),(8,13823),(8,13654),(8,0),(8,6651),(8,13050),(8,6398),(8,12648),(8,0),(8,12294),(8,0),(8,5953),(8,5895),(8,5796),(8,5734),(8,11332)]
  have ok : pairChunksOK wideRank 32431180 (319+128) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=128) rows check32431180_0 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check32431180_2 : pairedTerms wideRank 32431180 319 384 = 390433 := by
  let rows : List (ℕ × ℕ) := [(8,5596),(8,5508),(8,5458),(8,10793),(8,10626),(8,10497),(8,0),(8,5142),(8,10134),(8,10012),(8,9864),(8,0),(8,9654),(8,4770),(8,4724),(8,4659)]
  have ok : pairChunksOK wideRank 32431180 (319+256) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=128) rows check32431180_1 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check32431180_3 : pairedTerms wideRank 32431180 319 512 = 471411 := by
  let rows : List (ℕ × ℕ) := [(8,4612),(8,0),(8,4554),(8,8981),(8,4436),(8,4416),(8,8724),(8,4321),(8,8522),(8,0),(8,4176),(8,4122),(8,0),(8,8134),(8,4014),(8,11966)]
  have ok : pairChunksOK wideRank 32431180 (319+384) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=128) rows check32431180_2 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check32431180_4 : pairedTerms wideRank 32431180 319 1024 = 694523 := by
  let rows : List (ℕ × ℕ) := [(32,15500),(32,18822),(32,10884),(32,17603),(32,13605),(32,19706),(32,15921),(32,9339),(32,21133),(32,5899),(32,14249),(32,11080),(32,13507),(32,7880),(32,20468),(32,7516)]
  have ok : pairChunksOK wideRank 32431180 (319+512) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=512) rows check32431180_3 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check32431180_5 : pairedTerms wideRank 32431180 319 1664 = 857495 := by
  let rows : List (ℕ × ℕ) := [(32,7261),(32,4757),(32,11594),(32,11372),(32,15488),(32,6458),(32,8434),(32,10340),(32,14127),(32,3944),(32,7746),(32,9458),(64,16492),(64,8807),(64,16939),(64,9755)]
  have ok : pairChunksOK wideRank 32431180 (319+1024) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=640) rows check32431180_4 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check32431180_6 : pairedTerms wideRank 32431180 319 2688 = 1016742 := by
  let rows : List (ℕ × ℕ) := [(64,15725),(64,12063),(64,13073),(64,8337),(64,13412),(64,10355),(64,12480),(64,8438),(64,9232),(64,6661),(64,8581),(64,12446),(64,7957),(64,6753),(64,7446),(64,6288)]
  have ok : pairChunksOK wideRank 32431180 (319+1664) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows check32431180_5 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check32431180_7 : pairedTerms wideRank 32431180 319 3712 = 1098929 := by
  let rows : List (ℕ × ℕ) := [(64,6933),(64,5030),(64,5647),(64,6995),(64,5221),(64,6486),(64,3476),(64,6001),(64,6376),(64,5486),(64,4665),(64,3900),(64,3743),(64,3601),(64,4437),(64,4190)]
  have ok : pairChunksOK wideRank 32431180 (319+2688) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows check32431180_6 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check32431180_8 : pairedTerms wideRank 32431180 319 4736 = 1134454 := by
  let rows : List (ℕ × ℕ) := [(64,3112),(64,3395),(64,2430),(64,3848),(64,2158),(64,2058),(64,2292),(64,2472),(64,2327),(64,2163),(64,2009),(64,1389),(64,1314),(64,1206),(64,1842),(64,1510)]
  have ok : pairChunksOK wideRank 32431180 (319+3712) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows check32431180_7 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem secondPair5376 : pairedTerms wideRank 32431180 319 5376 = 1140008 := by
  let rows : List (ℕ × ℕ) := [(64,1199),(64,787),(64,804),(64,696),(64,346),(64,705),(64,455),(64,333),(64,126),(64,103)]
  have ok : pairChunksOK wideRank 32431180 (319+4736) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=640) rows check32431180_8 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem second_witness_sum : ∃ rank : ℕ → ℕ, (∀ z < 102400, rank z = Nat.count Nat.Prime z) ∧
    (∑ p ∈ Finset.Ico 319 (319+5376), if p.Prime then rank (32431180/p+1)-rank p else 0) = 1140008 := by
  exact ⟨wideRank, fun _ h => wideRank_sound h, (pairedTerms_sum wideRank 32431180 319 5376).symm.trans secondPair5376⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem rank_interval_transfer {x lo length cap correction : ℕ} (rank : ℕ → ℕ)
    (hl : 0 < lo) (hroot : x.sqrt+1 = lo+length) (hi : x.sqrt < cap)
    (hdiv : x/lo+1 < cap) (reads : ∀ z < cap, rank z = Nat.count Nat.Prime z)
    (total : (∑ p ∈ Finset.Ico lo (lo+length), if p.Prime then rank (x/p+1)-rank p else 0) = correction) :
    (∑ p ∈ primeInterval lo x.sqrt, (Nat.count Nat.Prime (x/p+1)-Nat.count Nat.Prime p)) = correction := by
  have eqs : (∑ p ∈ primeInterval lo x.sqrt, (rank (x/p+1)-rank p)) =
      ∑ p ∈ primeInterval lo x.sqrt, (Nat.count Nat.Prime (x/p+1)-Nat.count Nat.Prime p) := by
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨left,right⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    have ub : x/p ≤ x/lo := Nat.div_le_div_left left hl
    rw [reads p (by omega), reads _ (by omega)]
  rw [←eqs, primeInterval, ←Finset.Ico_add_one_right_eq_Icc, Finset.sum_filter, hroot]
  exact total

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem second_partner_endpoint : Nat.count Nat.Prime 32431181 = 1998754 := by
  obtain ⟨rank,reads,total⟩ := second_witness_sum
  have p := @rank_interval_transfer 32431180 319 5376 102400 1140008 rank
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) reads total
  have h0 : Nat.count Nat.Prime 231 = 50 := by decide +kernel
  have h1 : Nat.count (fun k => (231+k).Prime) 44 = 8 := by decide +kernel
  have h2 : Nat.count (fun k => (275+k).Prime) 44 = 8 := by decide +kernel
  have cut : Nat.count Nat.Prime 319 = 66 := by
    rw [show (319:ℕ) = 275+44 by decide, Nat.count_add, h2,
      show (275:ℕ) = 231+44 by decide, Nat.count_add, h1, h0]
  exact @count_from_meissel_values 318 32431180 3138697 66 1140008 1998754
    (by decide) (by decide) (by decide) second_survivor_certificate cut p (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch2764890Base : aboveWheel cut4 2764890 = 631975 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch2764890At12 : aboveWheel cut12 2764890 = 411171 := by
  let rows : List PhiRow := [(11,57453,57453),(13,48613,44194),(17,37174,31195),(19,33263,26269),(23,27477,20557),(29,21793,15601),(31,20386,14097),(37,17080,11438)]
  have ok : phiRowsOK cut4 2764890 (cut4.take 0) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut4) (trail:=cut4.take 0) (initial:=631975) rows batch2764890Base ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch2764890At20 : aboveWheel cut20 2764890 = 353551 := by
  let rows : List PhiRow := [(41,10048,10048),(43,9581,9345),(47,8765,8342),(53,7772,7219),(59,6978,6337),(61,6753,6012),(67,6139,5355),(71,5794,4962)]
  have ok : phiRowsOK cut12 2764890 (cut12.take 0) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut12) (trail:=cut12.take 0) (initial:=411171) rows batch2764890At12 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch2764890At32 : aboveWheel cut32 2764890 = 313784 := by
  let rows : List PhiRow := [(73,4745,4745),(79,4379,4306),(83,4161,4031),(89,3873,3700),(97,3551,3350),(101,3413,3187),(103,3346,3092),(107,3217,2946),(109,3160,2869),(113,3047,2749),(127,2707,2437),(131,2621,2355)]
  have ok : phiRowsOK cut20 2764890 (cut20.take 0) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut20.take 0) (initial:=353551) rows batch2764890At20 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch2764890At34 : aboveWheel cut34 2764890 = 309310 := by
  let rows : List PhiRow := [(137,2507,2255),(139,2470,2219)]
  have ok : phiRowsOK cut20 2764890 (cut32.take 12) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut32.take 12) (initial:=313784) rows batch2764890At32 ok (by decide +kernel) (by decide +kernel)

private theorem lowerInputFixed34 : aboveWheel cut34 2764890 = 309310 := batch2764890At34

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputSurvivors : roughCount 140 2764890 = 309310 := by
  have valid := ordered_valid 140
  have pr := fun p h => ((in_ordered 140 p).mp h).1
  have count := phiEval_sound _ valid.2 pr 2764890
  rw [ordered_set, survivors_at_cutoff (by decide : 0 < 2764890)] at count
  have cut : orderedPrimes 140 = cut34++wheelBasis := by decide +kernel
  rw [←count, ←shortPhi_correct _ valid.1 valid.2 pr, cut, ←aboveWheel_eq]
  exact lowerInputFixed34

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch5800079Base : aboveWheel cut4 5800079 = 1325733 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch5800079At12 : aboveWheel cut12 5800079 = 862577 := by
  let rows : List PhiRow := [(11,120521,120521),(13,101979,92708),(17,77984,65442),(19,69775,55108),(23,57640,43127),(29,45715,32717),(31,42767,29554),(37,35830,23979)]
  have ok : phiRowsOK cut4 5800079 (cut4.take 0) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut4) (trail:=cut4.take 0) (initial:=1325733) rows batch5800079Base ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch5800079At20 : aboveWheel cut20 5800079 = 741203 := by
  let rows : List PhiRow := [(41,21062,21062),(43,20079,19602),(47,18377,17523),(53,16297,15211),(59,14646,13390),(61,14165,12708),(67,12897,11354),(71,12170,10524)]
  have ok : phiRowsOK cut12 5800079 (cut12.take 0) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut12) (trail:=cut12.take 0) (initial:=862577) rows batch5800079At12 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch5800079At32 : aboveWheel cut32 5800079 = 657399 := by
  let rows : List PhiRow := [(73,10060,10060),(79,9288,9139),(83,8831,8555),(89,8227,7853),(97,7546,7105),(101,7243,6734),(103,7095,6515),(107,6824,6193),(109,6699,6013),(113,6455,5728),(127,5735,5047),(131,5561,4862)]
  have ok : phiRowsOK cut20 5800079 (cut20.take 0) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut20.take 0) (initial:=741203) rows batch5800079At20 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch5800079At41 : aboveWheel cut41 5800079 = 621575 := by
  let rows : List PhiRow := [(137,5313,4609),(139,5232,4507),(149,4878,4183),(151,4811,4108),(157,4629,3940),(163,4451,3786),(167,4349,3693),(173,4190,3558),(179,4048,3440)]
  have ok : phiRowsOK cut20 5800079 (cut32.take 12) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut32.take 12) (initial:=657399) rows batch5800079At32 ok (by decide +kernel) (by decide +kernel)

private theorem upperInputFixed41 : aboveWheel cut41 5800079 = 621575 := batch5800079At41

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputSurvivors : roughCount 179 5800079 = 621575 := by
  have valid := ordered_valid 179
  have pr := fun p h => ((in_ordered 179 p).mp h).1
  have count := phiEval_sound _ valid.2 pr 5800079
  rw [ordered_set, survivors_at_cutoff (by decide : 0 < 5800079)] at count
  have cut : orderedPrimes 179 = cut41++wheelBasis := by decide +kernel
  rw [←count, ←shortPhi_correct _ valid.1 valid.2 pr, cut, ←aboveWheel_eq]
  exact upperInputFixed41

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch4169056Base : aboveWheel cut4 4169056 = 952926 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch4169056At12 : aboveWheel cut12 4169056 = 620011 := by
  let rows : List PhiRow := [(11,86629,86629),(13,73302,66638),(17,56054,47038),(19,50154,39612),(23,41432,30997),(29,32859,23515),(31,30740,21249),(37,25755,17237)]
  have ok : phiRowsOK cut4 4169056 (cut4.take 0) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut4) (trail:=cut4.take 0) (initial:=952926) rows batch4169056Base ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch4169056At20 : aboveWheel cut20 4169056 = 532890 := by
  let rows : List PhiRow := [(41,15150,15150),(43,14447,14100),(47,13213,12593),(53,11723,10919),(59,10529,9594),(61,10183,9106),(67,9270,8125),(71,8748,7534)]
  have ok : phiRowsOK cut12 4169056 (cut12.take 0) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut12) (trail:=cut12.take 0) (initial:=620011) rows batch4169056At12 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch4169056At32 : aboveWheel cut32 4169056 = 472860 := by
  let rows : List PhiRow := [(73,7202,7202),(79,6642,6533),(83,6319,6119),(89,5882,5616),(97,5402,5088),(101,5174,4812),(103,5068,4661),(107,4882,4439),(109,4790,4314),(113,4621,4121),(127,4098,3631),(131,3970,3494)]
  have ok : phiRowsOK cut20 4169056 (cut20.take 0) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut20.take 0) (initial:=532890) rows batch4169056At20 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch4169056At37 : aboveWheel cut37 4169056 = 457355 := by
  let rows : List PhiRow := [(137,3796,3326),(139,3741,3265),(149,3491,3042),(151,3438,2991),(157,3308,2881)]
  have ok : phiRowsOK cut20 4169056 (cut32.take 12) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut32.take 12) (initial:=472860) rows batch4169056At32 ok (by decide +kernel) (by decide +kernel)

private theorem firstInputWitnessFixed37 : aboveWheel cut37 4169056 = 457355 := batch4169056At37

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessSurvivors : roughCount 160 4169056 = 457355 := by
  have valid := ordered_valid 160
  have pr := fun p h => ((in_ordered 160 p).mp h).1
  have count := phiEval_sound _ valid.2 pr 4169056
  rw [ordered_set, survivors_at_cutoff (by decide : 0 < 4169056)] at count
  have cut : orderedPrimes 160 = cut37++wheelBasis := by decide +kernel
  rw [←count, ←shortPhi_correct _ valid.1 valid.2 pr, cut, ←aboveWheel_eq]
  exact firstInputWitnessFixed37
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check2764890_0 : pairedTerms tabRank 2764890 141 240 = 54707 := by
  let rows : List (ℕ × ℕ) := [(16,4154),(16,5785),(16,5328),(16,6499),(16,1513),(8,2841),(8,2769),(16,3955),(16,2487),(16,5871),(16,1107),(16,3136),(16,2002),(16,1899),(16,2757),(16,2604)]
  have ok : pairChunksOK tabRank 2764890 (141+0) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms tabRank 2764890 (141+0) 240 = 54707 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=0) (b:=240) (left:=0) (right:=54707) rfl here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check2764890_1 : pairedTerms tabRank 2764890 141 1216 = 106441 := by
  let rows : List (ℕ × ℕ) := [(16,1682),(64,8333),(64,7139),(64,4437),(64,5450),(64,3951),(64,3847),(64,3017),(64,2687),(64,2379),(64,2304),(64,1974),(64,1393),(64,1173),(64,1235),(64,733)]
  have ok : pairChunksOK tabRank 2764890 (141+240) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=976) rows check2764890_0 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPair1522 : pairedTerms tabRank 2764890 141 1522 = 108343 := by
  let rows : List (ℕ × ℕ) := [(64,500),(64,750),(64,341),(64,260),(50,51)]
  have ok : pairChunksOK tabRank 2764890 (141+1216) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=306) rows check2764890_1 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputPairs : ∃ rank : ℕ → ℕ, (∀ z < 53248, rank z = Nat.count Nat.Prime z) ∧
    (∑ p ∈ Finset.Ico 141 (141+1522), if p.Prime then rank (2764890/p+1)-rank p else 0) = 108343 := by
  exact ⟨tabRank, fun _ h => tabRank_sound h, (pairedTerms_sum tabRank 2764890 141 1522).symm.trans lowerInputPair1522⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check5800079_0 : pairedTerms tabRank 5800079 180 240 = 90941 := by
  let rows : List (ℕ × ℕ) := [(16,9840),(16,9235),(16,5579),(8,5445),(8,5272),(16,4995),(16,7125),(16,6816),(16,4266),(16,6156),(16,3866),(16,5552),(16,3580),(16,5147),(16,4921),(16,3146)]
  have ok : pairChunksOK tabRank 5800079 (180+0) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms tabRank 5800079 (180+0) 240 = 90941 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=0) (b:=240) (left:=0) (right:=90941) rfl here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check5800079_1 : pairedTerms tabRank 5800079 180 1216 = 200047 := by
  let rows : List (ℕ × ℕ) := [(16,4565),(64,15369),(64,9806),(64,12027),(64,10732),(64,7013),(64,6450),(64,8781),(64,5291),(64,4884),(64,6166),(64,4612),(64,3747),(64,3470),(64,4749),(64,1444)]
  have ok : pairChunksOK tabRank 5800079 (180+240) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=976) rows check5800079_0 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPair2229 : pairedTerms tabRank 5800079 180 2229 = 221615 := by
  let rows : List (ℕ × ℕ) := [(64,3647),(64,2717),(64,2461),(64,2234),(64,1768),(64,1580),(64,1231),(64,1545),(64,683),(64,1289),(64,850),(64,669),(64,266),(64,353),(64,209),(53,66)]
  have ok : pairChunksOK tabRank 5800079 (180+1216) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1013) rows check5800079_1 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputPairs : ∃ rank : ℕ → ℕ, (∀ z < 53248, rank z = Nat.count Nat.Prime z) ∧
    (∑ p ∈ Finset.Ico 180 (180+2229), if p.Prime then rank (5800079/p+1)-rank p else 0) = 221615 := by
  exact ⟨tabRank, fun _ h => tabRank_sound h, (pairedTerms_sum tabRank 5800079 180 2229).symm.trans upperInputPair2229⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check4169056_0 : pairedTerms tabRank 4169056 161 128 = 50943 := by
  let rows : List (ℕ × ℕ) := [(8,5497),(8,2642),(8,5084),(8,2406),(8,7028),(8,0),(8,2190),(8,2087),(8,4091),(8,3955),(8,1936),(8,1868),(8,3622),(8,3495),(8,1699),(8,3343)]
  have ok : pairChunksOK tabRank 4169056 (161+0) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms tabRank 4169056 (161+0) 128 = 50943 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=0) (b:=128) (left:=0) (right:=50943) rfl here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check4169056_1 : pairedTerms tabRank 4169056 161 256 = 76788 := by
  let rows : List (ℕ × ℕ) := [(8,1611),(8,0),(8,3070),(8,3016),(8,0),(8,1438),(8,1408),(8,2735),(8,2670),(8,1300),(8,1282),(8,2509),(8,1230),(8,1208),(8,1195),(8,1173)]
  have ok : pairChunksOK tabRank 4169056 (161+128) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=128) rows check4169056_0 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check4169056_2 : pairedTerms tabRank 4169056 161 384 = 97109 := by
  let rows : List (ℕ × ℕ) := [(8,2287),(8,1111),(8,2197),(8,1078),(8,1064),(8,3108),(8,1019),(8,993),(8,974),(8,966),(8,1896),(8,931),(8,0),(8,1818),(8,0),(8,879)]
  have ok : pairChunksOK tabRank 4169056 (161+256) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=128) rows check4169056_1 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check4169056_3 : pairedTerms tabRank 4169056 161 512 = 113378 := by
  let rows : List (ℕ × ℕ) := [(8,868),(8,846),(8,837),(8,1656),(8,818),(8,803),(8,1582),(8,1554),(8,764),(8,1512),(8,740),(8,0),(8,2171),(8,714),(8,1404),(8,0)]
  have ok : pairChunksOK tabRank 4169056 (161+384) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=128) rows check4169056_2 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check4169056_4 : pairedTerms tabRank 4169056 161 1024 = 147532 := by
  let rows : List (ℕ × ℕ) := [(32,3353),(32,2525),(32,3002),(32,2277),(32,3227),(32,2533),(32,1942),(32,1390),(32,2216),(32,2100),(32,1988),(32,1894),(32,1445),(32,2054),(32,975),(32,1233)]
  have ok : pairChunksOK tabRank 4169056 (161+512) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=512) rows check4169056_3 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check4169056_5 : pairedTerms tabRank 4169056 161 1664 = 162332 := by
  let rows : List (ℕ × ℕ) := [(32,1164),(32,1387),(32,1039),(32,1711),(32,693),(32,655),(32,420),(32,1186),(32,925),(32,1031),(32,478),(32,725),(64,1388),(64,643),(64,889),(64,466)]
  have ok : pairChunksOK tabRank 4169056 (161+1024) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=640) rows check4169056_4 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPair1881 : pairedTerms tabRank 4169056 161 1881 = 163111 := by
  let rows : List (ℕ × ℕ) := [(64,384),(64,263),(64,118),(25,14)]
  have ok : pairChunksOK tabRank 4169056 (161+1664) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=217) rows check4169056_5 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessPairs : ∃ rank : ℕ → ℕ, (∀ z < 53248, rank z = Nat.count Nat.Prime z) ∧
    (∑ p ∈ Finset.Ico 161 (161+1881), if p.Prime then rank (4169056/p+1)-rank p else 0) = 163111 := by
  exact ⟨tabRank, fun _ h => tabRank_sound h, (pairedTerms_sum tabRank 4169056 161 1881).symm.trans firstInputWitnessPair1881⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lowerInputEndpoint : Nat.count Nat.Prime 2764891 = 201000 := by
  obtain ⟨rank,reads,total⟩ := lowerInputPairs
  have p := @rank_interval_transfer 2764890 141 1522 53248 108343 rank
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) reads total
  exact @count_from_meissel_values 140 2764890 309310 34 108343 201000
    (by decide) (by decide) (by decide) lowerInputSurvivors (by decide +kernel) p (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem upperInputEndpoint : Nat.count Nat.Prime 5800080 = 400000 := by
  obtain ⟨rank,reads,total⟩ := upperInputPairs
  have p := @rank_interval_transfer 5800079 180 2229 53248 221615 rank
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) reads total
  exact @count_from_meissel_values 179 5800079 621575 41 221615 400000
    (by decide) (by decide) (by decide) upperInputSurvivors (by decide +kernel) p (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem firstInputWitnessEndpoint : Nat.count Nat.Prime 4169057 = 294280 := by
  obtain ⟨rank,reads,total⟩ := firstInputWitnessPairs
  have p := @rank_interval_transfer 4169056 161 1881 53248 163111 rank
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) reads total
  exact @count_from_meissel_values 160 4169056 457355 37 163111 294280
    (by decide) (by decide) (by decide) firstInputWitnessSurvivors (by decide +kernel) p (by decide)

namespace PartnerGap

private def covered (m low : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => covered m low k && (m % (low+k) == 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem covered_at {m low k : ℕ} (ok : covered m low k = true) {i : ℕ} (hi : i < k) :
    low+i ∣ m := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [covered, Bool.and_eq_true, beq_iff_eq] at ok
    by_cases eq : i=k
    · subst i; exact Nat.dvd_of_mod_eq_zero ok.2
    · exact ih ok.1 (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem covered_add (m low a b : ℕ) :
    covered m low (a+b) = (covered m low a && covered m (low+a) b) := by
  induction b with
  | zero => simp [covered]
  | succ b ih =>
    rw [show a+(b+1) = (a+b)+1 by omega, covered, ih, covered, Nat.add_assoc low a b, Bool.and_assoc]


private theorem coverTake (m low limit : ℕ) (room : low+100 ≤ limit)
    (first : covered m low 100 = true) (rest : covered m (low+100) (limit-(low+100)) = true) :
    covered m low (limit-low) = true := by
  rw [show limit-low = 100+(limit-(low+100)) by omega, covered_add, first, rest]
  rfl

private theorem cover_join (m low a b : ℕ) (first : covered m low a = true)
    (rest : covered m (low+a) b = true) : covered m low (a+b) = true := by
  rw [covered_add,first,rest]
  rfl

private def divisorModulus : ℕ := 0x4cc894d069e7ff05556e4a17d1501fefcd432c1bdd3555c020296b1e9e416319282597b16a9eb4b0ed048d9cb120b7f259caf909e97affa2a6e8a2aa1f32a8cf763b2322bac4922f3c2b26c14d214b75922739329c4e81baf9aae50396a1840363614619d353f8a0f8768d480f459ec2303aaf8754b813971720cf95ab2f2ae957b2e6ff65f5f29d8f78aee58cd262808a61f10fd5e489114731eda62b2539ca20673f69fed7270f515e5f357eb8d08fd088b7a91b2c091b5c4d12d655538c8434212a1c647a971808accf971cbc203eaeac7fc748f8dedb74b710596db4692e3b3cb78d10da3832e584480576ca41e1d34aea5f81f144fef5e335dbd26d38cc3002d678d2f4b310a4733a0d3d0f762f9da20e4f15626533a8b11dbe304fe826959f206c114f3dc9f4dabe38c2a2b6b0572699967e0275245c90e7d074df5f2e5e1cca27865353a61e5290e1971f46a4908232bfe20a6c5cbbb84382bd8603baed721dd3371f3cc4cf3095ac608f699367e4934c4cf30c9383d9eced57ca4360b9588f0304495692eb3b1ed0659ae74a987f816f04605ae0e890eb56d5b2fef5e0f7a5da853d9095567b4eebf709a118e76cef19b20e4179211b03555f557fcc76fe1491b6630ffd1e6f9f73aa6974075584ca42dddf5999457871a75057f572cc94ec883115ce4bb2fd6cc99a7be3c16ec8b87bf01b656a7e2ec654147760895f3ad7ef64fb715cf1321c5f153b81959ed56cf706a6775d8014f1b045f244795fa5473903aad7dd94f2d3af964a4c4cd58ead948620933b74a3574217812cd060e8e7e14b9549058f8dc42e4b9eb81308daad4a8f0c9325066909e96de52860cf14a7f80f9e5cd437d9a3b1419e6998a821dd84998cca8e2c1a0586b42ea6012b543f732868b50336b7a975431d756bd79845fbcf57554eb3b4b5a78220aa7df660b76f1f216b30a08377961b214794f082c47abd8e9561b442cb128c34fba896755a9989eb51208fcbe993b1385081f2f237002be69ad5620246f70419df49147e39add9e987af1a95447bdfc516997f57942d5c7f8c44c37250e58f494c622f9d1aa9117f756b427ec289e360e558829a73cddd72802af370eb0ee84213ed17f2cbca64877b1126c64ee236e3c3ae5d23d33d1fd9af9901d83ba67a6e3a6d5131c59f5e60bedaf4e1c890e978ec6b9c7e8c73913b884da0b24db29cad215a84a21e7afca66c9a374dddaf0d66f6fceb24c8551068717a9e105b8bff04bf4d30fb4558ce6a0be975a3f345b21a7e80c992100f95af21b09e49bce72bf6f265f8f8066ad0744637993370200e7669b4483182df0575895de0ba3ef373e65c003bc6cb0de9a81575d1043277a245b2723b7f83aec900ce187a7dbcc17a4d6cbd744655c8cf7e3b82597670d93439181894c2649219af0104d852de23d178feddeb73011d0ce417a90e51889a4bb0d90b250fcba2fdab2099da557d6892e8ec9bd7452647cdc1d8873c4a40fbafd2af6e973959bfd21fe69ffa5263a1a90559e4920363f09c6f5f51ce99967cbb9d54a618d0eeeac9d2e243b66ebf1db9df6b1f1c5c4786abf46df9882db0d6199d8312d0a83ea0acef73aba59e97ec2ec156a3f680f7d314a2d2f6519dd456bb56ac0607c6fc6ad39491b643b15a33497979a59d8978e5613143ffa653bd4e225c4eda76758f6547493b21ccd822f5de8fc5596e7d96e50956013ed3fc439774ef02f4f862500478ea18c519fd35f4410a9fca19e150bd7e85dc61decf137131b29fa7d88b7a1ce0d02cc624a00582450ff4aec6d42ce10b41f12e79ea81628ffde2512e20c27893dbd57e42c243610074eaf66c3ec67404196cec4c59bdc064486e9e3cd1a81d030c2438afa7924d56d72aa739ab2e2adafbdcd724abc971fb2d29999669b83455cd0ff41e383661ca04b124ad0ed52820d2cd4f44d1533e89ff275ae0bdee9894ab86b8d48c9b3c0a38593b5d233e948aee82d78efb865cd69610d86a4c2670bd3c2e919b391dfe6b8c37ae2ab90f31eecfe82604753a31ac688dbe42d15d08db5126f265dc78fb9f161c264be7e2bfc8eaf0d181fdd3a7d711bd476bd873be1366464371fc94b79b980d928319d156863cb9ab708e1e54571e6411cdb2fae144d2c887325a32fc9b9bfc1b5fa56fc83754352588e092e0f187420d1f38b15270df7bde84e033933c0d45870c19104ff0a6d1e727afdd457d247408fd1f7e51ee46ea3bb2ec1faa1f08ecceb86a09a593af7e3850c66664f219d93c224d7aa3c6378b626d48d376cb4df7120b7b668e650d05bbe69035b074e7c68d3a27a82b619ac42332a9f4812cd2ee6b2dc3d85be3f79f5fc51961f670844278753c3b4a3840de16e4e76088360c76267ebe22d76cb69d2caf0c6e5f4ff161c9245c2714f352926bc9b718fe896293a520617654ac05eb026ba2b89196434eeffaf5888cab8911cb6e1193ae5e67b02ab3940f431d0119081c18e2e606d019718e64c3a38d8a9a2bc93722b7d656bd227b1000592640bb46e7696360a830afa6ac402fd6e0ae0441d7d5f0f756aaf145500ea55d113d4ba3ddca7012de252f53a8afcd72e23d739bed6c417e1413082f5da4a9c2f4fc65eace2c25f23ffeee8e75b1823637ea8cb23dd481f113640390d2e52ac1516d74b65589c7533dec4d9a05e9b9d4bab6bcca0972523869b19d079f32b563d34c7262b8b46896a4289962594407aec120d9c7b3a542b8903ec39a3a2c9d2e32a55b3f666cefa5f29db7fc35a7c72d4f710206643e4f4654c79ab8b0d585e0b14cd038a03f4b39ec203e02e1faeb0936ac0323aa11458e7e48d8790ab71d74353139559db2dbaf68f026d614ae1a04ac8d3580121e5c2b18be85e77fc1ac2776d7933f255fb1c4a475680b6272134f1bc539d8b387cefce5457e59f9484a61ad1793ee7088b012c3d0260fa66b5b41637e0d745399bdfcef0ab291119dd4ffaf9c6cf73cab47ba68ecb381f06dfcb71a6198863960c7634dcea6b0d22c6d66db8b106cbc66b37dfd7b427de02f7c2de05f836d885ba6ad04a7e0f3fd7e5c62c83ab177554aaa0a9575cbab8633cfc854cc4f8e61ccec0ac312d9a44fe3667be078011464fe5870e99b74cd491bac9f85b35486c2a6b3555c24eff2efe35b7a120c200255620380c254c2a45cfcbcb1dd200c13060c09d3d0353e079cc353ce0d3199cf83218a807ce869ab19413c73b092276f3423afc22f71838cb534422571d622d34cb3826e51218a1c4430de755962318f2a6ec16f88426d1facfe313bec58ff5aaf53590d6e437d6aa8f38c60352eb2af5e2b582307f60000bf9c2e115a0e686933e77a509141d63e2eb10790bb55a2a6d8fa038f89644f36ebeb1976959baa30dca84b64df1303e28e356e3bc07103feda82676b0569e43200ba75868d1459f706a32565b51cfe64445bfbfd46a5a840696e137eb18f899a80a40fbd554e2ed74620b7af9d0e1018f9c8373974b8cbf94127ebbe08095688417cdfe82daf08dcb96afde7f8962300d0c5ecaee8154bc8bc7f96c38c4c342b77a0b9e4a7bc80aea5ca4fbb59dd42c48e3f04376f2d00a780bef4d6dd375791e04cc913f4f4d96debc956b8f92b42c0d57ab00dc3e0ac54719730a864da53dc906afd229cbf34cbc7dad674d5093a6bb2f497916084ed16b09f3d216374da9c5ef1bac14fb85771cf465eb2d8592bf307ffdf6a5d3fc9af07023898410a4ebbf6bbdf94e4ee5c3dd65f65da75e6f79013536378004ab5d5aa8550cdfd5592067e1355092d78517ea78ee7c3316b7b9144de45a21805e44d144e1c6ed52ee4657d86b9ede29f039b2d737b01b15c291b5004620c7c18f044c4ad3c2d1b825c8d4f6cc4890149362f4e2f04ab7e7197dd56fde524963335c45bf180310510721896ae914ece51d481b832d9cd22cb2fcbbfc00b967e14e35630478c28cacf31e38ce42dc036300cec43e414178f5ee9bf766a9610d22af7b403ed883d043356b83e27e7d53a1ca4db4d8e32f3355695ea3d54161ee69f6bf015a545bf7b5e6eed3765f3ca45575974558e2063f9ff27f8aac569cb0941039884d1909296ba38673a2386d5bc77fc4b18198843150643fc9f9333da6346d8b0239655dd93bc4cd3b8d37e90a0ecd7a06cd51281121176d35270efa2e8594dbb8854ab7a74076668463738a1af56d4911181219e067ea656b96ddd28d8e0d3d82d00f4b506a62aa8b05633105236bb72c91de56172d22badfce23476f0b0018fa1c79f681592306f932900a3b808253c73ad2c8ef462a01288fd8ea40f4e4c2afd211adca4f4572071be420e1ee64162669a5ec105948ae1055899134e44ed4575a17d75307993387677674149460075200049b0650ef7914cc90e3e76e6940fb3783b6bd60d700bfb6e1488b1356f214e18453cdc55de33c65322e50bea733b86aa1e50ff736ce104f4fb144f212db2e7e2635800461bd9038683dcbb9842e8d595cb3009098a1a0b0a9cd5ac13bd5d9dba0d011c528bba37624a82f35209e120474c375e5b1b320c89a2206b5e425ccbc91c78a5474fffad848a426647805c9fb3b8b0376a67c9831c700d143bd9952308a51223fe81b446773f74b439e5f06084e2e6da441426726448e42386bfb9a9f5312249a944dd93a7c84b35668001a7678c03da9c9665d1d799313f6dd4222103db67f9980a857e8183ecb9d0b8a3bac3ce2de33aa0d14607e632d69c90594fe3ad353ad41a2be55367badb94af2dfca14285a8f2f111a25822ec47b9715cb874a9578f89a8bbb7b1264ac12e7f345022a355f1fac87f6eff542080bc97597a7ac60db7ad41c11ad107d2450b75802e85e6b1677e7cf885c5f7ecbc4ec1f8003282c77d4e1d873bc4c9186990bc7e2dd3ce6bc709ec5ed90e97561c93ec55646bf081df487f7fe4cf9b4f5a08bacd13c2f156c3c8b5a2c42a9ff5856c9fbb75dcbb68fa450ec5edf153e4d85a2cecfa31070c514236b898f38a597fc49114fd914df14cec10e4592d6ff003b8dbf30d9e7feb57da42d5ff861b34ddf43950f25e76b1f20986184f6163dd27d2195ec2deef88bac93fedd487e6efab0c4460f90372cfc50b4382c8eebe1d21f5c5c4d3a83befe9087de546868a9e64994984da2bf5b91af4e38228fde89fd41977e067dbd171948a7d0b4d0d726688521992884745e225e45bf14e995e3eb3d60d2f60a5f6a063c4149e9cdb35d8c86d7901799d79d1cca2ef8a1edcf6ac662a252761ab1ca7cbcfc58e28d2ec3c33107413f35dfb04a11218b6985fc2459e6f68ec848eaeec1720c7fc20fe272c1b0c1dded9f4cfde38f5c64086a7805625d13e8de4561f2aec80cf74172ef2e7620b88ca7d0c7ad977b4a2ad1e1ff9667f9e40335c7b60c74576e12097955ed4ff18bf48023ebb3c281a87e6588793f5d76600cc40cfaa8df002ace5affc32a8cb19ba200ab8dc12728b7190a435ce714c681fabf9a2a77a2c19a433a508d82ed17dd88e475b229c855e09811d450c2a5794c978eb2abda1a04c777b867faa1ea5ded06f5529fe97c729e2260560de7b1ab67f5985af6b09dc6718bd7b0876fe4e92d886b75191d238e71503c656800ec4db85c9ce29db34939429d689bc7067b3d4268e963cb963138d2fa99e7f2e70572e4e150bf0b4a4c7bd8b677be00510080ec9d2702e60b11c19e20654894cfa6c2ee74ef9682dd2c4f4a90c1ab2a65d49f614e6f65b75646d5633f580419da92a371dce8cbb9466585eee8f1690c00314c8b5cb4a2c1ec4a0992af1e1652b7887b80fc19f65f06df4db3185877e2ccdd8a0d691ed78342b4e78da1ca46296a3ef23ccb5a2bbf4a6f724894013fb1fa9908db50eba48c5d33cc98566c1e9bebef84653c03a058afe4ead75e49cc4816183b6d9441a0e5e2c6d6b63061111f05bcef424006108265e4f796f64b6af75a8d54b970b7f259b077a312c50ae0314b32d2c6461db1b97a34e90ff803eaff066f396ad77cfe8f9309310de34020950f64109b199b950e3be14d82c82dba2b70eef54c0eb36a6acd958b2cda179f6a4b9761bfcd0d95ab4e037f30378b0bd01a06ded8c006f69d337566da2f90288fb2e7550ddaf7dde0ee3a2572dc2f47e7ab667c0d77bcbd58e6284fced2e38999677ccc7696817693fd14198978ae367fa5de4d8d2bb61733c8e53c79924565b1b10baa5c21580d848748819bffa65e02883ea72040e35bb3802aff29f37e6781db80589b5281bd2812d0dd65c6eafd78fd4557649335f3bc10669c7e34ec95dc1c7d82084f6d38d7e659e289d3e524cad1da024528e33ff35b42c525966c6a1e31f1c16de2c4aed01927bd4191f1f69c23bd0f8013add966de4163b664133330f71e68f040d09d9a82d07da37606111b0e3facdead021e56c5a508f6f60791edd0dbfecf8d28cacad8d517ad24976130d0633c6fdf928a5a50f54c25950205a0b4000958d46d8aa3646785ea779d894747706d30be15ccbd47d8b377176281fec8e82f3f9d0d95be0830fea1ffe4f0d1c850ae62d3443c65ad3fef7c179fb4729cdb10295ef9e6f246f8c1b2a056b70aa51d51294601179418ad35c2e668e6688365d02c3b0cece328fa704c3e4e671d9a20c9e6edb135e694366c4344a761f1f5d42de3d65b8c21596c9a309d3edf284f7292ecda6e0b404a9de8e623927ef6460915236fe4bfea544a0791578f963881ca32d8c37b8f3d5f201db8b077dc8c58eeef4d4ab5359f284e7856ffac973655d9ffca35299adf2acd5a9c8cbdef4c96716a8762e1538441176f4f2bbb830168b41783b950a895d89566f4d79d525e78cf501d5d0caeb054ded75d1b2edb6903d3c707ddd597b425ae18434638aa920efc702450bd8c3b76040f0661f6d806c2927ac97898d44ecaa71807052bced79cd057b0d648c1ff9d1bb24bb42f69d5e5fcb699fcae571fe0843b72564ecdb9d0b4aaa1822d279800acacf2492da95809398391d74be608390d75b9d74750ad6a360f705999507b2fc3f60ffd3b36f4deca4e583074e3da036e43b06dd295177ca711101cbf1851ce6fc2973d1e8ca75c10429cf87333bc9a4178971dfe0c8d6cda4b267194a530090e6650e36b927adf5aa5d7f74957c1f5b5dcfd210478a011c0a268ebf789026f0968b6d5fed004786be1b033cfe624555e08d58ac745abd5953eb33c249b77494d57820c74109c183ee882ad42d1043c402e0be7289df7670c86ffd13c01185e7ace06ea0a69effc8826958e714a4f4b8398fa98b1306ffe36bffdca64f71cf785dca60915068c3ba79f9816c21b9dc6ddb10a58691ff22a46a3a7cf9deb01ce2962422135eb9e727a8b122400b1ee30c2b63328daf19331b240c066f0091c98081fa96e7d801dd94c8e2c06edb29b9e0d1b9b0c342a2e61d1c07b0125414332c609b8c2e9d188a1966a59c762b094e331739194e30faf88c42ba3bddb481d753cab5cb95a8842be48d15debfa2cf52d7432c270171aea83081e66e87996d4487599cb3dd0d79254d936eed0ed56895bb8fc4f2cee6920b853704f4862889cf8a74cc2dee7daff419ff39f67b051aa1a24c79c40fc4d6a8c04946dd492ad1b9a21b5e97d68e974935dc0b47e96a70399a61aa1afd1c9662c24be614d58768c7e70a52a9b4f9527ab7c66ed4602faee2f85a553b4a3cd4619351882c788c805a82433541659dd1c305e2335bdafe1a8365780fb14531706c5c3165bc6f6f371bda1015be6ac6ac58d4d526f049efc5e914bfcd2c79887b6cde23d8e25b231c58ee59f26dbfa43fdbb0fc683da062b1f61bd423036dd4cbf3345be8600b1997a6c8d07b5f48173178a4581ad3286eb0c03223eb2e03832c1b8b80e967e9065753f96d14df0bb8af94d75f4af4f45bb31c685ee4e00b4f802f180ee616dbaa4dc931cf6959653b70daccbd55205bb6514d5fc3766b32740322e820654e9a56a80b93fa86dcb6a76b3b97053851b45e63c1c7e2d3dc4ff49231a118f309012cd34d5caae553e6dcb0b06909558c92d2eef35e202884ad51f272d7db0a78f21ab5795da49318ee86c5494efb8c735b322cc8ca76c6ab1e6b817eb8f035f0d6647d843ba158a249bcc1d62b2a558048c76c0d960b0601436d5b25634820feb7b2bb252e861daf9e1dfda3a040c238bd2f70457a6c6b402b1ad7c2b53ccad206c0ab4fbc181c8c1d05cab82c30c3f37db18273c2de76ef4e46dec380aff307b852bce4cf0358986ee45dc82fcbd4f8b623040147f02bf3099c0c831ba10cf0224fa6ffada09bd9192a4805ea27db94cbc046fad17837b769221f7c9d4d967ca8bb0152e6199444cdf88b5114b0947f6875d22fba84fa645c9d820ddf982726d00a6754617e51599136a2a3e4cd39e3fd9a07342fbb34d563ffbc72d2a6d8372455a9759c1d6f1e760908172234573852e04467bb2eb592cc5b06ce4b9e20f7a8c4c9e9263fc458d18303fce8df5d4297af44e57a11d1e3091990fa1077c1ee615b4cf077d46cd7a60604149d233b56e37506754d3ce3816de3eca2d1cfaf0d5a9cdb0ca58d97e56e470a8dd32cc8436cff78643aba4b0b5d8dc09aa607df40d1af17b5b8e5333dc3fb5c8e3b4a67c5364ff75717cdb4aea93c970a4be13b5b7758e74e75362075b1b8720f3b9bba17e347d9bcf1792f3f2f10b1ff9b66ffcc3079ed1e8a9135c01f2986533882bb000098ec7395f3af8bd0da4c41b7d738a6d7e7c6e6bcc21150c3c59b98dea6a5c1977d39d73966a78e6c5c6be330b81158f988c0f9e4db2de72fb0fbb1a80dc6780553816331eff3029da4253f9944a2c357d374a7edde8d6050f174599cb6c99b445fe64ed2dabe5c827b4c1341e7fff3927e911f309de2f2133a2b2d82cd45d3b0ce1e22d979b26b9925e41293e200ccbaf7c0c4d037f3f5832e8705cbefc14b6f0ce3ac1ef0013eb67d4ed18632d69324c9b0be226b4649b7afd554efaefe20de3a4c5686c64529e35aa435568dd989991f2aa375634847ffb2c605c73a7197f0bddffd1ac0ef22286d542d386ee8b0b375d16eb7ded7c715c48c540295f5f62f26d773aba61b3d40d0e8aee4788e15285f34e56bf22b54616c5b9627bf4ae0512d7eaf83244abdbfaf9c07a0273e25bffaf9c545a42b75a4e0154bc2245d4bbdac7b421437685ae0a4f0abac5741ccf557bb5f17be8ab7713082ab25fc0af6e45bfe0319d1aaf841d5f3b2d4d0ff16ce6050afa01373725ed634957bf024197a18a565b99e828700d8a293dc4e749623120b0fe045bb658eff1bdc05b30af03fb06cee0246ce4eacebbf31c023bfab3eb4a7906cf1bcfe7604dc7e71bb560fa70e5a3206bd6d4ccd14e19a65c3062da159fc77f018e3cbe9656cbb69a85898f84514ad73661643f13c4b3b32984c188ad39ec939077381ca62b51662cd172135af938a76ad824bb28803a91b45579e020edb9de0a86c5fc8cbccb76145c10deab286b77ff18171f105c091571cbe9ba6477dedbb8339f60f73f473262dc67573e7b388958bc865bfa1a226d9dfa2c7a6853056b0d02bf36385ead34373bb530f6d8fdf287bf6a25213ee5cc15f9ef81843284844c048b5ff637bff8855967bd5ac0ebe2c9742f4bc141594e9cf868ca9b517257b0e046821ad140f1b6bb9b2d008f8000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile0 : covered divisorModulus 2 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 1002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile1 : covered divisorModulus 1002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 2002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile2 : covered divisorModulus 2002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 3002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile3 : covered divisorModulus 3002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 4002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile4 : covered divisorModulus 4002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 5002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile5 : covered divisorModulus 5002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 6002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile6 : covered divisorModulus 6002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 7002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile7 : covered divisorModulus 7002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 8002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile8 : covered divisorModulus 8002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 9002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile9 : covered divisorModulus 9002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 10002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile10 : covered divisorModulus 10002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 11002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile11 : covered divisorModulus 11002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 12002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile12 : covered divisorModulus 12002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 13002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile13 : covered divisorModulus 13002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 14002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile14 : covered divisorModulus 14002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 15002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile15 : covered divisorModulus 15002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 16002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile16 : covered divisorModulus 16002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 17002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile17 : covered divisorModulus 17002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 18002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile18 : covered divisorModulus 18002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 19002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile19 : covered divisorModulus 19002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 20002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile20 : covered divisorModulus 20002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 21002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile21 : covered divisorModulus 21002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 22002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile22 : covered divisorModulus 22002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 23002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile23 : covered divisorModulus 23002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 24002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile24 : covered divisorModulus 24002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 25002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile25 : covered divisorModulus 25002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 26002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile26 : covered divisorModulus 26002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 27002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile27 : covered divisorModulus 27002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 28002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile28 : covered divisorModulus 28002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 29002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile29 : covered divisorModulus 29002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 30002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile30 : covered divisorModulus 30002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 31002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile31 : covered divisorModulus 31002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 32002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile32 : covered divisorModulus 32002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 33002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile33 : covered divisorModulus 33002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 34002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile34 : covered divisorModulus 34002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 35002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile35 : covered divisorModulus 35002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 36002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile36 : covered divisorModulus 36002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 37002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem modTile37 : covered divisorModulus 37002 1000 = true := by
  iterate 10 (apply coverTake divisorModulus _ 38002 (by decide); · decide +kernel)
  rfl

set_option maxRecDepth 12000 in
private theorem coverAll : covered divisorModulus 2 38000 = true :=
  (cover_join divisorModulus 2 1000 37000 modTile0 (cover_join divisorModulus 1002 1000 36000 modTile1 (cover_join divisorModulus 2002 1000 35000 modTile2 (cover_join divisorModulus 3002 1000 34000 modTile3 (cover_join divisorModulus 4002 1000 33000 modTile4 (cover_join divisorModulus 5002 1000 32000 modTile5 (cover_join divisorModulus 6002 1000 31000 modTile6 (cover_join divisorModulus 7002 1000 30000 modTile7 (cover_join divisorModulus 8002 1000 29000 modTile8 (cover_join divisorModulus 9002 1000 28000 modTile9 (cover_join divisorModulus 10002 1000 27000 modTile10 (cover_join divisorModulus 11002 1000 26000 modTile11 (cover_join divisorModulus 12002 1000 25000 modTile12 (cover_join divisorModulus 13002 1000 24000 modTile13 (cover_join divisorModulus 14002 1000 23000 modTile14 (cover_join divisorModulus 15002 1000 22000 modTile15 (cover_join divisorModulus 16002 1000 21000 modTile16 (cover_join divisorModulus 17002 1000 20000 modTile17 (cover_join divisorModulus 18002 1000 19000 modTile18 (cover_join divisorModulus 19002 1000 18000 modTile19 (cover_join divisorModulus 20002 1000 17000 modTile20 (cover_join divisorModulus 21002 1000 16000 modTile21 (cover_join divisorModulus 22002 1000 15000 modTile22 (cover_join divisorModulus 23002 1000 14000 modTile23 (cover_join divisorModulus 24002 1000 13000 modTile24 (cover_join divisorModulus 25002 1000 12000 modTile25 (cover_join divisorModulus 26002 1000 11000 modTile26 (cover_join divisorModulus 27002 1000 10000 modTile27 (cover_join divisorModulus 28002 1000 9000 modTile28 (cover_join divisorModulus 29002 1000 8000 modTile29 (cover_join divisorModulus 30002 1000 7000 modTile30 (cover_join divisorModulus 31002 1000 6000 modTile31 (cover_join divisorModulus 32002 1000 5000 modTile32 (cover_join divisorModulus 33002 1000 4000 modTile33 (cover_join divisorModulus 34002 1000 3000 modTile34 (cover_join divisorModulus 35002 1000 2000 modTile35 (cover_join divisorModulus 36002 1000 1000 modTile36 (cover_join divisorModulus 37002 1000 0 modTile37 (by rfl)))))))))))))))))))))))))))))))))))))))

private theorem prime_from_modulus {n : ℕ} (positive : 1 < n) (lim : n.sqrt ≤ 38000)
    (cop : n.gcd divisorModulus = 1) : Nat.Prime n := by
  by_contra composite
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  have sq := Nat.minFac_sq_le_self (by omega : 0 < n) composite
  have ub := (Nat.le_sqrt'.mpr sq).trans lim
  have two := hp.two_le
  have dp := covered_at coverAll (i:=n.minFac-2) (by omega)
  rw [show 2+(n.minFac-2) = n.minFac by omega] at dp
  have bad := Nat.dvd_gcd (Nat.minFac_dvd n) dp
  rw [cop] at bad
  exact (not_lt_of_ge (Nat.le_of_dvd (by decide : 0 < 1) bad)) hp.one_lt


private def primeChecks (xs : List ℕ) : Bool := xs.all fun p => decide (1 < p ∧ p ≤ 1444000000 ∧ p.gcd divisorModulus = 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem primes_of_checks {xs : List ℕ} (h : primeChecks xs = true) : ∀ p ∈ xs, Nat.Prime p := by
  intro p hp
  have hit := List.all_eq_true.mp h p hp
  obtain ⟨pos,upper,cop⟩ := of_decide_eq_true hit
  exact prime_from_modulus pos ((Nat.sqrt_le_sqrt upper).trans (by decide +kernel)) cop

private theorem primeChecks_cons {p : ℕ} {ps : List ℕ}
    (valid : 1 < p ∧ p ≤ 1444000000 ∧ p.gcd divisorModulus = 1) (tail : primeChecks ps = true) :
    primeChecks (p::ps) = true := by
  change (decide (1 < p ∧ p ≤ 1444000000 ∧ p.gcd divisorModulus = 1) && primeChecks ps) = true
  rw [decide_eq_true valid,tail]
  rfl

private def good (hits : List ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, d::ds => (if d=0 then hits.contains b else decide (1 < d ∧ d < b ∧ b%d=0)) && good hits (b+1) ds

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem certify (hits ds : List ℕ) (b : ℕ) (pr : ∀ p ∈ hits, Nat.Prime p)
    (ok : good hits b ds = true) :
    Nat.count Nat.Prime (b+ds.length) = Nat.count Nat.Prime b + ds.count 0 := by
  induction ds generalizing b with
  | nil => simp
  | cons d ds ih =>
    simp only [good, Bool.and_eq_true] at ok
    have h := ih (b+1) ok.2
    have eq : b+(d::ds).length = (b+1)+ds.length := by simp; omega
    rw [eq, h, Nat.count_succ]
    by_cases hd : d=0
    · subst d
      have prime : Nat.Prime b := pr b (by simpa using ok.1)
      simp [prime, Nat.add_left_comm, Nat.add_comm]
    · have facts : 1 < d ∧ d < b ∧ b%d=0 := by simpa [hd] using ok.1
      have comp : ¬ b.Prime := fun hp => (hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero facts.2.2)).elim (by omega) (by omega)
      simp [comp, hd]

private def marked : List ℕ := [12251549,12251567,12251581,12251587,12251597,12251609,12251623,12251633,12251641,12251647,12251653,12251671,12251677,12251719,12251731,12251737,12251741,12251761,12251797,12251803,12251807,12251887,12251909,12251929,12251963,12251969,12251971,12251977,12251983,12252029,12252041,12252043,12252059]
private def divisors : List ℕ := [0,2,13,2,3,2,5,2,79,2,3,2,7,2,127,2,3,2,0,2,11,2,3,2,113,2,5,2,3,2,41,2,0,2,3,2,5,2,0,2,3,2,11,2,359,2,3,2,0,2,19,2,3,2,7,2,5,2,3,2,0,2,17,2,3,2,5,2,7,2,3,2,167,2,0,2,3,2,197,2,13,2,3,2,0,2,5,2,3,2,53,2,0,2,3,2,5,2,0,2,3,2,89,2,0,2,3,2,11,2,7,2,3,2,23,2,5,2,3,2,677,2,0,2,3,2,5,2,0,2,3,2,13,2,3391,2,3,2,7,2,43,2,3,2,2399,2,5,2,3,2,37,2,7,2,3,2,5,2,13,2,3,2,1747,2,17,2,3,2,29,2,0,2,3,2,11,2,5,2,3,2,7,2,0,2,3,2,5,2,0,2,3,2,0,2,7,2,3,2,17,2,1447,2,3,2,401,2,5,2,3,2,13,2,0,2,3,2,5,2,11,2,3,2,7,2,37,2,3,2,811,2,97,2,3,2,821,2,5,2,3,2,11,2,829,2,3,2,5,2,0,2,3,2,23,2,0,2,3,2,0,2,73,2,3,2,7,2,5,2,3,2,47,2,67,2,3,2,5,2,7,2,3,2,71,2,11,2,3,2,13,2,233,2,3,2,223,2,5,2,3,2,17,2,31,2,3,2,5,2,239,2,3,2,43,2,13,2,3,2,619,2,7,2,3,2,79,2,5,2,3,2,83,2,59,2,3,2,5,2,0,2,3,2,29,2,23,2,3,2,7,2,11,2,3,2,19,2,5,2,3,2,0,2,7,2,3,2,5,2,17,2,3,2,11,2,491,2,3,2,109,2,0,2,3,2,379,2,5,2,3,2,7,2,13,2,3,2,5,2,43,2,3,2,17,2,7,2,3,2,53,2,1471,2,3,2,0,2,5,2,3,2,0,2,0,2,3,2,5,2,0,2,3,2,7,2,0,2,3,2,11,2,41,2,3,2,13,2,5,2,3,2,59,2,823,2,3,2,5,2,29,2,3,2,863,2,179,2,3,2,19,2,13,2,3,2,7,2,5,2,3,2,0,2,11,2,3,2,5,2,7,2,3,2,0,2,0,2,3,2,137,2,2237,2,3,2,11,2,5,2,3,2,0,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem marked_primes : ∀ p ∈ marked, Nat.Prime p := by
  apply primes_of_checks
  unfold marked
  repeat' (apply primeChecks_cons; · decide +kernel)
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partner_gap : Nat.count Nat.Prime 12252061 = Nat.count Nat.Prime 12251549 + 33 := by
  have h := certify marked divisors 12251549 marked_primes (by decide +kernel)
  have length : divisors.length = 512 := by decide +kernel
  have total : divisors.count 0 = 33 := by decide +kernel
  rw [length,total] at h
  exact h
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem boundary_partners
    (low : Nat.count Nat.Prime 2764891 = 201000)
    (high : Nat.count Nat.Prime 5800080 = 400000)
    (partner : Nat.count Nat.Prime 4169057 = 294280)
    (first : Nat.count Nat.Prime 12251549 = 803442)
    (gap : Nat.count Nat.Prime 12252061 = Nat.count Nat.Prime 12251549 + 33) :
    (294281 ∈ { m : ℕ | 0 < m ∧ (m+201001) ∣
      (Nat.nth Nat.Prime (m-1) + Nat.nth Nat.Prime (201001-1)) }) ∧
    (803476 ∈ { m : ℕ | 0 < m ∧ (m+400000) ∣
      (Nat.nth Nat.Prime (m-1) + Nat.nth Nat.Prime (400000-1)) }) := by
  have pv (n k : ℕ) (rank : Nat.count Nat.Prime n = k) (prime : n.Prime) :
      Nat.nth Nat.Prime k = n := rank ▸ Nat.nth_count prime
  have highPrime : Nat.Prime 5800079 := by norm_num
  have high' : Nat.count Nat.Prime 5800079 = 399999 := by
    change Nat.count Nat.Prime (5800079+1) = 400000 at high
    rw [Nat.count_succ, if_pos highPrime] at high
    omega
  rw [first] at gap
  change (0 < (294281:ℕ) ∧ (294281+201001) ∣
      (Nat.nth Nat.Prime 294280 + Nat.nth Nat.Prime 201000)) ∧
    (0 < (803476:ℕ) ∧ (803476+400000) ∣
      (Nat.nth Nat.Prime 803475 + Nat.nth Nat.Prime 399999))
  rw [pv 4169057 294280 partner (by norm_num), pv 2764891 201000 low (by norm_num),
    pv 12252061 803475 gap (by norm_num), pv 5800079 399999 high' highPrime]
  decide

end PartnerGap

namespace PartnerGap

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem good_take (hits ds : List ℕ) (b k : ℕ) (ok : good hits b ds = true) :
    good hits b (ds.take k) = true := by
  induction ds generalizing b k with
  | nil => simp [good]
  | cons d ds ih =>
    cases k with
    | zero => simp [good]
    | succ k =>
      simp only [good, Bool.and_eq_true] at ok
      simp only [List.take_succ_cons, good, Bool.and_eq_true]
      exact ⟨ok.1, ih (b+1) k ok.2⟩

private def rankAt (ds : List ℕ) (b a z : ℕ) : ℕ := a+(ds.take (z-b)).count 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem rankAt_sound (hits ds : List ℕ) (b a z : ℕ)
    (hp : ∀ p ∈ hits, Nat.Prime p) (ok : good hits b ds = true)
    (low : b ≤ z) (high : z ≤ b+ds.length) (anchor : Nat.count Nat.Prime b = a) :
    rankAt ds b a z = Nat.count Nat.Prime z := by
  have h := certify hits (ds.take (z-b)) b hp (good_take hits ds b (z-b) ok)
  have len : (ds.take (z-b)).length = z-b := by rw [List.length_take, min_eq_left (by omega)]
  rw [len, show b+(z-b) = z by omega, anchor] at h
  exact h.symm

private def rowOK (nPr mPr nDs mDs : List ℕ) (nb na mb ma : ℕ) (r : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (n,s,m,x) := r
  decide (0 < m ∧ nb ≤ s ∧ s ≤ nb+nDs.length ∧ mb ≤ x ∧ x ≤ mb+mDs.length ∧
    s ∈ nPr ∧ x ∈ mPr ∧ rankAt nDs nb na s = n-1 ∧ rankAt mDs mb ma x = m-1 ∧ (x+s)%(m+n)=0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem rowOK_sound (nPr mPr nDs mDs : List ℕ) (nb na mb ma : ℕ)
    (pn : ∀ p ∈ nPr, Nat.Prime p) (pm : ∀ p ∈ mPr, Nat.Prime p)
    (gn : good nPr nb nDs = true) (gm : good mPr mb mDs = true)
    (an : Nat.count Nat.Prime nb = na) (am : Nat.count Nat.Prime mb = ma)
    (n s m x : ℕ) (checked : rowOK nPr mPr nDs mDs nb na mb ma (n,s,m,x) = true) :
    0 < m ∧ (m+n) ∣ (Nat.nth Nat.Prime (m-1)+Nat.nth Nat.Prime (n-1)) := by
  obtain ⟨mp,slo,shi,xlo,xhi,sp,xp,nr,mr,div⟩ := of_decide_eq_true checked
  have ca := rankAt_sound nPr nDs nb na s pn gn slo shi an
  have cb := rankAt_sound mPr mDs mb ma x pm gm xlo xhi am
  have a : Nat.nth Nat.Prime (n-1) = s := (ca.symm.trans nr) ▸ Nat.nth_count (pn s sp)
  have b : Nat.nth Nat.Prime (m-1) = x := (cb.symm.trans mr) ▸ Nat.nth_count (pm x xp)
  rw [a,b]
  exact ⟨mp,Nat.dvd_of_mod_eq_zero div⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem good_append (hits xs ys : List ℕ) (b : ℕ)
    (left : good hits b xs = true) (right : good hits (b+xs.length) ys = true) :
    good hits b (xs++ys) = true := by
  induction xs generalizing b with
  | nil => simpa using right
  | cons d xs ih =>
    simp only [good, Bool.and_eq_true] at left
    simp only [List.cons_append, good, Bool.and_eq_true]
    refine ⟨left.1, ih (b+1) left.2 ?_⟩
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using right

private def inputPr : List ℕ := [2764891,2764901,2764903,2764907,2764913,2764933,2764939,2764967,2765039,2765053,2765093,2765099,2765117,2765123,2765131,2765143,2765173,2765177,2765183,2765197,2765207,2765209,2765219,2765227,2765233,2765239,2765251,2765281,2765297,2765299,2765303,2765309,2765333,2765351,2765363,2765369,2765383,2765387,2765419,2765429,2765437,2765453,2765461,2765471,2765473,2765513,2765519,2765531,2765551,2765579,2765591,2765597,2765617,2765641,2765671,2765677,2765689,2765731,2765753,2765767,2765771,2765779,2765783,2765797,2765813,2765821,2765831,2765837,2765839,2765857,2765863,2765879,2765891,2765921,2765927,2765929,2765941,2765953,2765969,2765977,2766007,2766013,2766059,2766109,2766119,2766131,2766151,2766163,2766193,2766199,2766217,2766227,2766251,2766259,2766263,2766277,2766287,2766293,2766301,2766317,2766329,2766331,2766341,2766349,2766367,2766389,2766431,2766487,2766493,2766521,2766539,2766551,2766581,2766583,2766593,2766611,2766623,2766637,2766649,2766661,2766667,2766671,2766677,2766679,2766691,2766713,2766727,2766737]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputPr_sound : ∀ p ∈ inputPr, Nat.Prime p := by
  apply primes_of_checks
  unfold inputPr
  repeat' (apply primeChecks_cons; · decide +kernel)
  rfl
private def inputSegment0 : List ℕ := [0,2,3,2,5,2,17,2,3,2,0,2,0,2,3,2,0,2,7,2,3,2,0,2,5,2,3,2,263,2,31,2,3,2,5,2,11,2,3,2,13,2,0,2,3,2,7,2,0,2,3,2,43,2,5,2,3,2,11,2,7,2,3,2,5,2,13,2,3,2,151,2,47,2,3,2,0,2,163,2,3,2,37,2,5,2,3,2,7,2,419,2,3,2,5,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputVerified0 : good inputPr 2764891 inputSegment0 = true := by decide +kernel
private def inputSegment1 : List ℕ := [107,2,3,2,23,2,7,2,3,2,113,2,17,2,3,2,109,2,5,2,3,2,13,2,233,2,3,2,5,2,131,2,3,2,7,2,67,2,3,2,1481,2,43,2,3,2,17,2,5,2,3,2,0,2,293,2,3,2,5,2,37,2,3,2,19,2,0,2,3,2,47,2,11,2,3,2,7,2,5,2,3,2,61,2,137,2,3,2,5,2,7,2,3,2,11,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputVerified1 : good inputPr 2764987 inputSegment1 = true := by decide +kernel
private def inputSegment2 : List ℕ := [23,2,3,2,13,2,19,2,3,2,0,2,5,2,3,2,0,2,17,2,3,2,5,2,31,2,3,2,193,2,13,2,3,2,0,2,7,2,3,2,0,2,5,2,3,2,23,2,0,2,3,2,5,2,181,2,3,2,89,2,0,2,3,2,7,2,307,2,3,2,59,2,5,2,3,2,593,2,7,2,3,2,5,2,73,2,3,2,127,2,0,2,3,2,0,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputVerified2 : good inputPr 2765083 inputSegment2 = true := by decide +kernel
private def inputSegment3 : List ℕ := [29,2,3,2,0,2,5,2,3,2,7,2,11,2,3,2,5,2,0,2,3,2,43,2,7,2,3,2,0,2,0,2,3,2,11,2,5,2,3,2,0,2,23,2,3,2,5,2,0,2,3,2,7,2,0,2,3,2,17,2,0,2,3,2,13,2,5,2,3,2,409,2,0,2,3,2,5,2,11,2,3,2,439,2,151,2,3,2,23,2,13,2,3,2,7,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputVerified3 : good inputPr 2765179 inputSegment3 = true := by decide +kernel
private def inputSegment4 : List ℕ := [5,2,3,2,11,2,0,2,3,2,5,2,7,2,3,2,67,2,31,2,3,2,0,2,0,2,3,2,0,2,5,2,3,2,0,2,83,2,3,2,5,2,19,2,3,2,13,2,11,2,3,2,41,2,7,2,3,2,0,2,5,2,3,2,17,2,1033,2,3,2,5,2,13,2,3,2,0,2,29,2,3,2,7,2,23,2,3,2,0,2,5,2,3,2,0,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputVerified4 : good inputPr 2765275 inputSegment4 = true := by decide +kernel
private def inputSegment5 : List ℕ := [7,2,3,2,5,2,359,2,3,2,53,2,0,2,3,2,0,2,11,2,3,2,19,2,5,2,3,2,7,2,389,2,3,2,5,2,17,2,3,2,11,2,7,2,3,2,31,2,0,2,3,2,223,2,5,2,3,2,0,2,19,2,3,2,5,2,0,2,3,2,7,2,907,2,3,2,103,2,113,2,3,2,0,2,5,2,3,2,43,2,0,2,3,2,5,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputVerified5 : good inputPr 2765371 inputSegment5 = true := by decide +kernel
private def inputSegment6 : List ℕ := [683,2,3,2,0,2,0,2,3,2,11,2,31,2,3,2,7,2,5,2,3,2,191,2,37,2,3,2,5,2,7,2,3,2,1583,2,13,2,3,2,19,2,17,2,3,2,0,2,5,2,3,2,0,2,11,2,3,2,5,2,29,2,3,2,0,2,1657,2,3,2,1097,2,7,2,3,2,11,2,5,2,3,2,421,2,0,2,3,2,5,2,61,2,3,2,577,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputVerified6 : good inputPr 2765467 inputSegment6 = true := by decide +kernel
private def inputSegment7 : List ℕ := [379,2,3,2,7,2,1663,2,3,2,41,2,5,2,3,2,0,2,7,2,3,2,5,2,11,2,3,2,0,2,53,2,3,2,0,2,941,2,3,2,31,2,5,2,3,2,7,2,17,2,3,2,5,2,0,2,3,2,19,2,7,2,3,2,293,2,107,2,3,2,13,2,5,2,3,2,37,2,0,2,3,2,5,2,1607,2,3,2,7,2,11,2,3,2,109,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputVerified7 : good inputPr 2765563 inputSegment7 = true := by decide +kernel
private def inputSegment8 : List ℕ := [13,2,3,2,71,2,5,2,3,2,1009,2,0,2,3,2,5,2,0,2,3,2,23,2,101,2,3,2,167,2,0,2,3,2,7,2,5,2,3,2,53,2,29,2,3,2,5,2,7,2,3,2,13,2,17,2,3,2,43,2,11,2,3,2,311,2,5,2,3,2,179,2,0,2,3,2,5,2,13,2,3,2,11,2,59,2,3,2,17,2,7,2,3,2,0,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputVerified8 : good inputPr 2765659 inputSegment8 = true := by decide +kernel
private def inputSegment9 : List ℕ := [5,2,3,2,29,2,97,2,3,2,5,2,0,2,3,2,0,2,19,2,3,2,7,2,0,2,3,2,0,2,5,2,3,2,13,2,7,2,3,2,5,2,0,2,3,2,61,2,43,2,3,2,11,2,47,2,3,2,0,2,5,2,3,2,7,2,0,2,3,2,5,2,67,2,3,2,0,2,7,2,3,2,0,2,0,2,3,2,107,2,5,2,3,2,17,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputVerified9 : good inputPr 2765755 inputSegment9 = true := by decide +kernel
private def inputSegment10 : List ℕ := [11,2,3,2,5,2,0,2,3,2,7,2,0,2,3,2,13,2,79,2,3,2,11,2,5,2,3,2,0,2,991,2,3,2,5,2,19,2,3,2,0,2,13,2,3,2,73,2,397,2,3,2,7,2,5,2,3,2,569,2,23,2,3,2,5,2,7,2,3,2,0,2,61,2,3,2,0,2,0,2,3,2,29,2,5,2,3,2,11,2,0,2,3,2,5,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputVerified10 : good inputPr 2765851 inputSegment10 = true := by decide +kernel
private def inputSegment11 : List ℕ := [71,2,3,2,17,2,0,2,3,2,23,2,7,2,3,2,19,2,5,2,3,2,0,2,13,2,3,2,5,2,0,2,3,2,313,2,11,2,3,2,7,2,521,2,3,2,719,2,5,2,3,2,211,2,7,2,3,2,5,2,0,2,3,2,617,2,0,2,3,2,53,2,17,2,3,2,13,2,5,2,3,2,7,2,89,2,3,2,5,2,31,2,3,2,467,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputVerified11 : good inputPr 2765947 inputSegment11 = true := by decide +kernel
private def inputSegment12 : List ℕ := [7,2,3,2,1153,2,11,2,3,2,17,2,5,2,3,2,0,2,43,2,3,2,5,2,409,2,3,2,7,2,691,2,3,2,19,2,367,2,3,2,37,2,5,2,3,2,71,2,47,2,3,2,5,2,59,2,3,2,13,2,823,2,3,2,29,2,0,2,3,2,7,2,5,2,3,2,0,2,17,2,3,2,5,2,7,2,3,2,0,2,541,2,3,2,11,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputVerified12 : good inputPr 2766043 inputSegment12 = true := by decide +kernel
private def inputSegment13 : List ℕ := [439,2,3,2,1381,2,5,2,3,2,97,2,0,2,3,2,5,2,37,2,3,2,31,2,0,2,3,2,61,2,7,2,3,2,1031,2,5,2,3,2,13,2,11,2,3,2,5,2,23,2,3,2,19,2,0,2,3,2,7,2,0,2,3,2,11,2,5,2,3,2,89,2,7,2,3,2,5,2,0,2,3,2,457,2,17,2,3,2,0,2,19,2,3,2,23,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputVerified13 : good inputPr 2766139 inputSegment13 = true := by decide +kernel
private def inputSegment14 : List ℕ := [5,2,3,2,7,2,1217,2,3,2,5,2,11,2,3,2,0,2,7,2,3,2,13,2,0,2,3,2,0,2,5,2,3,2,11,2,103,2,3,2,5,2,0,2,3,2,7,2,13,2,3,2,0,2,61,2,3,2,0,2,5,2,3,2,199,2,0,2,3,2,5,2,83,2,3,2,41,2,11,2,3,2,0,2,43,2,3,2,7,2,5,2,3,2,0,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputVerified14 : good inputPr 2766235 inputSegment14 = true := by decide +kernel
private def inputSegment15 : List ℕ := [0,2,3,2,5,2,7,2,3,2,0,2,19,2,3,2,31,2,0,2,3,2,113,2,5,2,3,2,17,2,13,2,3,2,5,2,0,2,3,2,23,2,47,2,3,2,307,2,7,2,3,2,1093,2,5,2,3,2,0,2,421,2,3,2,5,2,29,2,3,2,11,2,601,2,3,2,7,2,31,2,3,2,13,2,5,2,3,2,19,2,7,2,3,2,5,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputVerified15 : good inputPr 2766331 inputSegment15 = true := by decide +kernel
private def inputSegment16 : List ℕ := [17,2,3,2,0,2,337,2,3,2,433,2,13,2,3,2,173,2,5,2,3,2,7,2,59,2,3,2,5,2,19,2,3,2,17,2,7,2,3,2,11,2,613,2,3,2,83,2,5,2,3,2,1229,2,73,2,3,2,5,2,0,2,3,2,7,2,0,2,3,2,67,2,401,2,3,2,1013,2,5,2,3,2,23,2,11,2,3,2,5,2,13,2,3,2,0,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputVerified16 : good inputPr 2766427 inputSegment16 = true := by decide +kernel
private def inputSegment17 : List ℕ := [349,2,3,2,37,2,17,2,3,2,7,2,5,2,3,2,0,2,373,2,3,2,5,2,7,2,3,2,0,2,887,2,3,2,41,2,953,2,3,2,17,2,5,2,3,2,13,2,19,2,3,2,5,2,11,2,3,2,0,2,0,2,3,2,967,2,7,2,3,2,0,2,5,2,3,2,11,2,23,2,3,2,5,2,313,2,3,2,0,2,1291,2,3,2,7,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputVerified17 : good inputPr 2766523 inputSegment17 = true := by decide +kernel
private def inputSegment18 : List ℕ := [557,2,3,2,0,2,5,2,3,2,29,2,7,2,3,2,5,2,0,2,3,2,1511,2,11,2,3,2,13,2,0,2,3,2,53,2,5,2,3,2,7,2,0,2,3,2,5,2,0,2,3,2,0,2,7,2,3,2,0,2,0,2,3,2,103,2,5,2,3,2,167,2,0,2,3,2,5,2,199,2,3,2,7,2,673,2,3,2,911,2,11,2,3,2,0,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputVerified18 : good inputPr 2766619 inputSegment18 = true := by decide +kernel
private def inputSegment19 : List ℕ := [5,2,3,2,31,2,41,2,3,2,5,2,0,2,3,2,11,2,17,2,3,2,0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputVerified19 : good inputPr 2766715 inputSegment19 = true := by decide +kernel
private def inputSuffix19 := inputSegment19
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputGood19 : good inputPr 2766715 inputSuffix19 = true :=
  inputVerified19
private def inputSuffix18 := inputSegment18 ++ inputSuffix19
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputGood18 : good inputPr 2766619 inputSuffix18 = true :=
  good_append inputPr inputSegment18 inputSuffix19 2766619 inputVerified18 inputGood19
private def inputSuffix17 := inputSegment17 ++ inputSuffix18
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputGood17 : good inputPr 2766523 inputSuffix17 = true :=
  good_append inputPr inputSegment17 inputSuffix18 2766523 inputVerified17 inputGood18
private def inputSuffix16 := inputSegment16 ++ inputSuffix17
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputGood16 : good inputPr 2766427 inputSuffix16 = true :=
  good_append inputPr inputSegment16 inputSuffix17 2766427 inputVerified16 inputGood17
private def inputSuffix15 := inputSegment15 ++ inputSuffix16
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputGood15 : good inputPr 2766331 inputSuffix15 = true :=
  good_append inputPr inputSegment15 inputSuffix16 2766331 inputVerified15 inputGood16
private def inputSuffix14 := inputSegment14 ++ inputSuffix15
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputGood14 : good inputPr 2766235 inputSuffix14 = true :=
  good_append inputPr inputSegment14 inputSuffix15 2766235 inputVerified14 inputGood15
private def inputSuffix13 := inputSegment13 ++ inputSuffix14
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputGood13 : good inputPr 2766139 inputSuffix13 = true :=
  good_append inputPr inputSegment13 inputSuffix14 2766139 inputVerified13 inputGood14
private def inputSuffix12 := inputSegment12 ++ inputSuffix13
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputGood12 : good inputPr 2766043 inputSuffix12 = true :=
  good_append inputPr inputSegment12 inputSuffix13 2766043 inputVerified12 inputGood13
private def inputSuffix11 := inputSegment11 ++ inputSuffix12
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputGood11 : good inputPr 2765947 inputSuffix11 = true :=
  good_append inputPr inputSegment11 inputSuffix12 2765947 inputVerified11 inputGood12
private def inputSuffix10 := inputSegment10 ++ inputSuffix11
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputGood10 : good inputPr 2765851 inputSuffix10 = true :=
  good_append inputPr inputSegment10 inputSuffix11 2765851 inputVerified10 inputGood11
private def inputSuffix9 := inputSegment9 ++ inputSuffix10
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputGood9 : good inputPr 2765755 inputSuffix9 = true :=
  good_append inputPr inputSegment9 inputSuffix10 2765755 inputVerified9 inputGood10
private def inputSuffix8 := inputSegment8 ++ inputSuffix9
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputGood8 : good inputPr 2765659 inputSuffix8 = true :=
  good_append inputPr inputSegment8 inputSuffix9 2765659 inputVerified8 inputGood9
private def inputSuffix7 := inputSegment7 ++ inputSuffix8
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputGood7 : good inputPr 2765563 inputSuffix7 = true :=
  good_append inputPr inputSegment7 inputSuffix8 2765563 inputVerified7 inputGood8
private def inputSuffix6 := inputSegment6 ++ inputSuffix7
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputGood6 : good inputPr 2765467 inputSuffix6 = true :=
  good_append inputPr inputSegment6 inputSuffix7 2765467 inputVerified6 inputGood7
private def inputSuffix5 := inputSegment5 ++ inputSuffix6
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputGood5 : good inputPr 2765371 inputSuffix5 = true :=
  good_append inputPr inputSegment5 inputSuffix6 2765371 inputVerified5 inputGood6
private def inputSuffix4 := inputSegment4 ++ inputSuffix5
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputGood4 : good inputPr 2765275 inputSuffix4 = true :=
  good_append inputPr inputSegment4 inputSuffix5 2765275 inputVerified4 inputGood5
private def inputSuffix3 := inputSegment3 ++ inputSuffix4
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputGood3 : good inputPr 2765179 inputSuffix3 = true :=
  good_append inputPr inputSegment3 inputSuffix4 2765179 inputVerified3 inputGood4
private def inputSuffix2 := inputSegment2 ++ inputSuffix3
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputGood2 : good inputPr 2765083 inputSuffix2 = true :=
  good_append inputPr inputSegment2 inputSuffix3 2765083 inputVerified2 inputGood3
private def inputSuffix1 := inputSegment1 ++ inputSuffix2
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputGood1 : good inputPr 2764987 inputSuffix1 = true :=
  good_append inputPr inputSegment1 inputSuffix2 2764987 inputVerified1 inputGood2
private def inputSuffix0 := inputSegment0 ++ inputSuffix1
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem inputGood0 : good inputPr 2764891 inputSuffix0 = true :=
  good_append inputPr inputSegment0 inputSuffix1 2764891 inputVerified0 inputGood1
private def partnerPr : List ℕ := [4168831,4168861,4168883,4168889,4168891,4168933,4168939,4168943,4168951,4168981,4168987,4169057,4169083,4169093,4169101,4169119,4169129,4169147,4169161,4169171,4169177,4169203,4169213,4169251,4169257,4169273,4169281,4169293,4169299,4169327,4169329,4169387,4169393,4169401,4169423,4169441,4169443,4169453,4169491,4169497,4169513,4169521,4169527,4169549,4169551,4169579,4169597,4169603,4169609,4169621,4169623,4169651,4169653,4169657,4169663,4169677,4169689,4169713,4169719,4169723,4169729,4169731,4169747,4169771,4169783,4169807,4169821,4169827,4169849,4169909,4169929,4169941,4169951,4169953]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerPr_sound : ∀ p ∈ partnerPr, Nat.Prime p := by
  apply primes_of_checks
  unfold partnerPr
  repeat' (apply primeChecks_cons; · decide +kernel)
  rfl
private def partnerSegment0 : List ℕ := [0,2,3,2,5,2,29,2,3,2,83,2,7,2,3,2,19,2,31,2,3,2,13,2,5,2,3,2,17,2,0,2,3,2,5,2,317,2,3,2,7,2,283,2,3,2,239,2,11,2,3,2,0,2,5,2,3,2,0,2,0,2,3,2,5,2,397,2,3,2,11,2,983,2,3,2,71,2,79,2,3,2,7,2,5,2,3,2,1609,2,41,2,3,2,5,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerVerified0 : good partnerPr 4168831 partnerSegment0 = true := by decide +kernel
private def partnerSegment1 : List ℕ := [7,2,3,2,13,2,0,2,3,2,409,2,0,2,3,2,0,2,5,2,3,2,1973,2,0,2,3,2,5,2,13,2,3,2,17,2,97,2,3,2,11,2,7,2,3,2,31,2,5,2,3,2,43,2,0,2,3,2,5,2,0,2,3,2,839,2,193,2,3,2,7,2,19,2,3,2,23,2,5,2,3,2,13,2,7,2,3,2,5,2,631,2,3,2,373,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerVerified1 : good partnerPr 4168927 partnerSegment1 = true := by decide +kernel
private def partnerSegment2 : List ℕ := [1889,2,3,2,89,2,17,2,3,2,11,2,5,2,3,2,7,2,47,2,3,2,5,2,137,2,3,2,163,2,7,2,3,2,0,2,241,2,3,2,17,2,5,2,3,2,29,2,1787,2,3,2,5,2,11,2,3,2,7,2,0,2,3,2,13,2,179,2,3,2,0,2,5,2,3,2,11,2,0,2,3,2,5,2,797,2,3,2,197,2,13,2,3,2,59,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerVerified2 : good partnerPr 4169023 partnerSegment2 = true := by decide +kernel
private def partnerSegment3 : List ℕ := [0,2,3,2,7,2,5,2,3,2,0,2,17,2,3,2,5,2,7,2,3,2,23,2,11,2,3,2,0,2,211,2,3,2,863,2,5,2,3,2,31,2,0,2,3,2,5,2,41,2,3,2,0,2,83,2,3,2,0,2,7,2,3,2,439,2,5,2,3,2,19,2,13,2,3,2,5,2,37,2,3,2,1823,2,0,2,3,2,7,2,11,2,3,2,0,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerVerified3 : good partnerPr 4169119 partnerSegment3 = true := by decide +kernel
private def partnerSegment4 : List ℕ := [5,2,3,2,509,2,7,2,3,2,5,2,19,2,3,2,11,2,17,2,3,2,43,2,1381,2,3,2,13,2,5,2,3,2,7,2,0,2,3,2,5,2,0,2,3,2,151,2,7,2,3,2,17,2,13,2,3,2,0,2,5,2,3,2,23,2,0,2,3,2,5,2,1951,2,3,2,7,2,0,2,3,2,11,2,0,2,3,2,19,2,5,2,3,2,227,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerVerified4 : good partnerPr 4169215 partnerSegment4 = true := by decide +kernel
private def partnerSegment5 : List ℕ := [257,2,3,2,5,2,1051,2,3,2,13,2,43,2,3,2,0,2,0,2,3,2,7,2,5,2,3,2,83,2,11,2,3,2,5,2,7,2,3,2,53,2,59,2,3,2,433,2,29,2,3,2,11,2,5,2,3,2,17,2,23,2,3,2,5,2,163,2,3,2,101,2,79,2,3,2,0,2,7,2,3,2,0,2,5,2,3,2,13,2,0,2,3,2,5,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerVerified5 : good partnerPr 4169311 partnerSegment5 = true := by decide +kernel
private def partnerSegment6 : List ℕ := [11,2,3,2,61,2,41,2,3,2,7,2,37,2,3,2,0,2,5,2,3,2,11,2,7,2,3,2,5,2,17,2,3,2,0,2,0,2,3,2,179,2,157,2,3,2,0,2,5,2,3,2,7,2,587,2,3,2,5,2,149,2,3,2,17,2,7,2,3,2,13,2,907,2,3,2,607,2,5,2,3,2,167,2,0,2,3,2,5,2,0,2,3,2,7,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerVerified6 : good partnerPr 4169407 partnerSegment6 = true := by decide +kernel
private def partnerSegment7 : List ℕ := [13,2,3,2,1039,2,23,2,3,2,0,2,5,2,3,2,761,2,0,2,3,2,5,2,0,2,3,2,19,2,29,2,3,2,127,2,11,2,3,2,7,2,5,2,3,2,0,2,0,2,3,2,5,2,7,2,3,2,11,2,53,2,3,2,37,2,19,2,3,2,17,2,5,2,3,2,0,2,13,2,3,2,5,2,113,2,3,2,29,2,31,2,3,2,0,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerVerified7 : good partnerPr 4169503 partnerSegment7 = true := by decide +kernel
private def partnerSegment8 : List ℕ := [7,2,3,2,0,2,5,2,3,2,0,2,67,2,3,2,5,2,71,2,3,2,0,2,0,2,3,2,7,2,709,2,3,2,13,2,5,2,3,2,599,2,7,2,3,2,5,2,23,2,3,2,0,2,0,2,3,2,0,2,13,2,3,2,0,2,5,2,3,2,7,2,11,2,3,2,5,2,0,2,3,2,277,2,7,2,3,2,73,2,0,2,3,2,11,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerVerified8 : good partnerPr 4169599 partnerSegment8 = true := by decide +kernel
private def partnerSegment9 : List ℕ := [5,2,3,2,47,2,337,2,3,2,5,2,29,2,3,2,7,2,0,2,3,2,31,2,0,2,3,2,0,2,5,2,3,2,0,2,0,2,3,2,5,2,11,2,3,2,41,2,17,2,3,2,0,2,103,2,3,2,7,2,5,2,3,2,11,2,1117,2,3,2,5,2,7,2,3,2,0,2,881,2,3,2,17,2,31,2,3,2,0,2,5,2,3,2,13,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerVerified9 : good partnerPr 4169695 partnerSegment9 = true := by decide +kernel
private def partnerSegment10 : List ℕ := [127,2,3,2,5,2,19,2,3,2,1373,2,11,2,3,2,0,2,7,2,3,2,113,2,5,2,3,2,173,2,0,2,3,2,5,2,0,2,3,2,23,2,73,2,3,2,7,2,43,2,3,2,467,2,5,2,3,2,0,2,7,2,3,2,5,2,79,2,3,2,131,2,37,2,3,2,13,2,11,2,3,2,19,2,5,2,3,2,7,2,29,2,3,2,5,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerVerified10 : good partnerPr 4169791 partnerSegment10 = true := by decide +kernel
private def partnerSegment11 : List ℕ := [47,2,3,2,11,2,7,2,3,2,107,2,61,2,3,2,31,2,5,2,3,2,0,2,19,2,3,2,5,2,89,2,3,2,7,2,23,2,3,2,1237,2,0,2,3,2,97,2,5,2,3,2,29,2,0,2,3,2,5,2,17,2,3,2,0,2,0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerVerified11 : good partnerPr 4169887 partnerSegment11 = true := by decide +kernel
private def partnerSuffix11 := partnerSegment11
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerGood11 : good partnerPr 4169887 partnerSuffix11 = true :=
  partnerVerified11
private def partnerSuffix10 := partnerSegment10 ++ partnerSuffix11
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerGood10 : good partnerPr 4169791 partnerSuffix10 = true :=
  good_append partnerPr partnerSegment10 partnerSuffix11 4169791 partnerVerified10 partnerGood11
private def partnerSuffix9 := partnerSegment9 ++ partnerSuffix10
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerGood9 : good partnerPr 4169695 partnerSuffix9 = true :=
  good_append partnerPr partnerSegment9 partnerSuffix10 4169695 partnerVerified9 partnerGood10
private def partnerSuffix8 := partnerSegment8 ++ partnerSuffix9
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerGood8 : good partnerPr 4169599 partnerSuffix8 = true :=
  good_append partnerPr partnerSegment8 partnerSuffix9 4169599 partnerVerified8 partnerGood9
private def partnerSuffix7 := partnerSegment7 ++ partnerSuffix8
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerGood7 : good partnerPr 4169503 partnerSuffix7 = true :=
  good_append partnerPr partnerSegment7 partnerSuffix8 4169503 partnerVerified7 partnerGood8
private def partnerSuffix6 := partnerSegment6 ++ partnerSuffix7
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerGood6 : good partnerPr 4169407 partnerSuffix6 = true :=
  good_append partnerPr partnerSegment6 partnerSuffix7 4169407 partnerVerified6 partnerGood7
private def partnerSuffix5 := partnerSegment5 ++ partnerSuffix6
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerGood5 : good partnerPr 4169311 partnerSuffix5 = true :=
  good_append partnerPr partnerSegment5 partnerSuffix6 4169311 partnerVerified5 partnerGood6
private def partnerSuffix4 := partnerSegment4 ++ partnerSuffix5
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerGood4 : good partnerPr 4169215 partnerSuffix4 = true :=
  good_append partnerPr partnerSegment4 partnerSuffix5 4169215 partnerVerified4 partnerGood5
private def partnerSuffix3 := partnerSegment3 ++ partnerSuffix4
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerGood3 : good partnerPr 4169119 partnerSuffix3 = true :=
  good_append partnerPr partnerSegment3 partnerSuffix4 4169119 partnerVerified3 partnerGood4
private def partnerSuffix2 := partnerSegment2 ++ partnerSuffix3
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerGood2 : good partnerPr 4169023 partnerSuffix2 = true :=
  good_append partnerPr partnerSegment2 partnerSuffix3 4169023 partnerVerified2 partnerGood3
private def partnerSuffix1 := partnerSegment1 ++ partnerSuffix2
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerGood1 : good partnerPr 4168927 partnerSuffix1 = true :=
  good_append partnerPr partnerSegment1 partnerSuffix2 4168927 partnerVerified1 partnerGood2
private def partnerSuffix0 := partnerSegment0 ++ partnerSuffix1
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem partnerGood0 : good partnerPr 4168831 partnerSuffix0 = true :=
  good_append partnerPr partnerSegment0 partnerSuffix1 4168831 partnerVerified0 partnerGood1
private def portion0 : List (ℕ × ℕ × ℕ × ℕ) := [(201001,2764891,294281,4169057),(201002,2764901,294298,4169299),(201004,2764907,294293,4169251),(201005,2764913,294318,4169609)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem portionOK0 : portion0.all (rowOK inputPr partnerPr inputSuffix0 partnerSuffix0 2764891 201000 4168831 294269) = true := by decide +kernel
private def portion1 : List (ℕ × ℕ × ℕ × ℕ) := [(201006,2764933,294343,4169953),(201007,2764939,294303,4169401),(201008,2764967,294322,4169653),(201013,2765117,294277,4168943)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem portionOK1 : portion1.all (rowOK inputPr partnerPr inputSuffix0 partnerSuffix0 2764891 201000 4168831 294269) = true := by decide +kernel
private def portion2 : List (ℕ × ℕ × ℕ × ℕ) := [(201017,2765173,294277,4168943),(201018,2765177,294272,4168883),(201019,2765183,294275,4168933),(201020,2765197,294275,4168933)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem portionOK2 : portion2.all (rowOK inputPr partnerPr inputSuffix0 partnerSuffix0 2764891 201000 4168831 294269) = true := by decide +kernel
private def portion3 : List (ℕ × ℕ × ℕ × ℕ) := [(201022,2765209,294332,4169747),(201024,2765227,294330,4169729),(201025,2765233,294290,4169177),(201026,2765239,294284,4169101)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem portionOK3 : portion3.all (rowOK inputPr partnerPr inputSuffix0 partnerSuffix0 2764891 201000 4168831 294269) = true := by decide +kernel
private def portion4 : List (ℕ × ℕ × ℕ × ℕ) := [(201027,2765251,294298,4169299),(201029,2765297,294330,4169729),(201031,2765303,294283,4169093),(201033,2765333,294285,4169119)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem portionOK4 : portion4.all (rowOK inputPr partnerPr inputSuffix0 partnerSuffix0 2764891 201000 4168831 294269) = true := by decide +kernel
private def portion5 : List (ℕ × ℕ × ℕ × ℕ) := [(201034,2765351,294284,4169101),(201035,2765363,294298,4169299),(201036,2765369,294282,4169083),(201037,2765383,294282,4169083)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem portionOK5 : portion5.all (rowOK inputPr partnerPr inputSuffix0 partnerSuffix0 2764891 201000 4168831 294269) = true := by decide +kernel
private def portion6 : List (ℕ × ℕ × ℕ × ℕ) := [(201038,2765387,294322,4169653),(201039,2765419,294298,4169299),(201040,2765429,294283,4169093),(201041,2765437,294296,4169281)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem portionOK6 : portion6.all (rowOK inputPr partnerPr inputSuffix0 partnerSuffix0 2764891 201000 4168831 294269) = true := by decide +kernel
private def portion7 : List (ℕ × ℕ × ℕ × ℕ) := [(201042,2765453,294282,4169083),(201043,2765461,294294,4169257),(201044,2765471,294322,4169653),(201045,2765473,294318,4169609)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem portionOK7 : portion7.all (rowOK inputPr partnerPr inputSuffix0 partnerSuffix0 2764891 201000 4168831 294269) = true := by decide +kernel
private def portion8 : List (ℕ × ℕ × ℕ × ℕ) := [(201046,2765513,294283,4169093),(201048,2765531,294294,4169257),(201049,2765551,294282,4169083),(201051,2765591,294281,4169057)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem portionOK8 : portion8.all (rowOK inputPr partnerPr inputSuffix0 partnerSuffix0 2764891 201000 4168831 294269) = true := by decide +kernel
private def portion9 : List (ℕ × ℕ × ℕ × ℕ) := [(201052,2765597,294283,4169093),(201053,2765617,294284,4169101),(201055,2765671,294332,4169747),(201056,2765677,294334,4169783)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem portionOK9 : portion9.all (rowOK inputPr partnerPr inputSuffix0 partnerSuffix0 2764891 201000 4168831 294269) = true := by decide +kernel
private def portion10 : List (ℕ × ℕ × ℕ × ℕ) := [(201057,2765689,294330,4169729),(201061,2765771,294275,4168933),(201063,2765783,294332,4169747),(201064,2765797,294332,4169747)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem portionOK10 : portion10.all (rowOK inputPr partnerPr inputSuffix0 partnerSuffix0 2764891 201000 4168831 294269) = true := by decide +kernel
private def portion11 : List (ℕ × ℕ × ℕ × ℕ) := [(201065,2765813,294331,4169731),(201067,2765831,294334,4169783),(201069,2765839,294298,4169299),(201070,2765857,294281,4169057)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem portionOK11 : portion11.all (rowOK inputPr partnerPr inputSuffix0 partnerSuffix0 2764891 201000 4168831 294269) = true := by decide +kernel
private def portion12 : List (ℕ × ℕ × ℕ × ℕ) := [(201071,2765863,294283,4169093),(201072,2765879,294285,4169119),(201073,2765891,294283,4169093),(201075,2765927,294281,4169057)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem portionOK12 : portion12.all (rowOK inputPr partnerPr inputSuffix0 partnerSuffix0 2764891 201000 4168831 294269) = true := by decide +kernel
private def portion13 : List (ℕ × ℕ × ℕ × ℕ) := [(201076,2765929,294282,4169083),(201077,2765941,294296,4169281),(201079,2765969,294296,4169281),(201080,2765977,294295,4169273)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem portionOK13 : portion13.all (rowOK inputPr partnerPr inputSuffix0 partnerSuffix0 2764891 201000 4168831 294269) = true := by decide +kernel
private def portion14 : List (ℕ × ℕ × ℕ × ℕ) := [(201081,2766007,294298,4169299),(201082,2766013,294282,4169083),(201084,2766109,294271,4168861),(201087,2766151,294271,4168861)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem portionOK14 : portion14.all (rowOK inputPr partnerPr inputSuffix0 partnerSuffix0 2764891 201000 4168831 294269) = true := by decide +kernel
private def portion15 : List (ℕ × ℕ × ℕ × ℕ) := [(201093,2766251,294270,4168831),(201095,2766263,294271,4168861),(201096,2766277,294271,4168861),(201100,2766317,294275,4168933)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem portionOK15 : portion15.all (rowOK inputPr partnerPr inputSuffix0 partnerSuffix0 2764891 201000 4168831 294269) = true := by decide +kernel
private def portion16 : List (ℕ × ℕ × ℕ × ℕ) := [(201102,2766331,294331,4169731),(201104,2766349,294334,4169783),(201107,2766431,294271,4168861),(201125,2766691,294278,4168951)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem portionOK16 : portion16.all (rowOK inputPr partnerPr inputSuffix0 partnerSuffix0 2764891 201000 4168831 294269) = true := by decide +kernel
private def portion17 : List (ℕ × ℕ × ℕ × ℕ) := [(201126,2766713,294270,4168831),(201127,2766727,294270,4168831),(201128,2766737,294274,4168891)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem portionOK17 : portion17.all (rowOK inputPr partnerPr inputSuffix0 partnerSuffix0 2764891 201000 4168831 294269) = true := by decide +kernel
private def verifiedRows : List (ℕ × ℕ × ℕ × ℕ) := portion0 ++ portion1 ++ portion2 ++ portion3 ++ portion4 ++ portion5 ++ portion6 ++ portion7 ++ portion8 ++ portion9 ++ portion10 ++ portion11 ++ portion12 ++ portion13 ++ portion14 ++ portion15 ++ portion16 ++ portion17
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem rows_checked : verifiedRows.all (rowOK inputPr partnerPr inputSuffix0 partnerSuffix0 2764891 201000 4168831 294269) = true := by
  simp only [verifiedRows, List.all_append, portionOK0, portionOK1, portionOK2, portionOK3, portionOK4, portionOK5, portionOK6, portionOK7, portionOK8, portionOK9, portionOK10, portionOK11, portionOK12, portionOK13, portionOK14, portionOK15, portionOK16, portionOK17, Bool.and_self]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem near_interval_witnesses (start : Nat.count Nat.Prime 2764891 = 201000)
    (pivot : Nat.count Nat.Prime 4169057 = 294280) :
    ∀ r ∈ verifiedRows, 0 < r.2.2.1 ∧ (r.2.2.1+r.1) ∣
      (Nat.nth Nat.Prime (r.2.2.1-1)+Nat.nth Nat.Prime (r.1-1)) := by
  have extra := certify partnerPr (partnerSuffix0.take 226) 4168831 partnerPr_sound
    (good_take partnerPr partnerSuffix0 4168831 226 partnerGood0)
  have len : (partnerSuffix0.take 226).length = 226 := by decide +kernel
  have num : (partnerSuffix0.take 226).count 0 = 11 := by decide +kernel
  rw [len,num] at extra
  change Nat.count Nat.Prime 4169057 = Nat.count Nat.Prime 4168831 + 11 at extra
  rw [pivot] at extra
  have anchor : Nat.count Nat.Prime 4168831 = 294269 := by omega
  rintro ⟨n,s,m,x⟩ mem
  exact rowOK_sound inputPr partnerPr inputSuffix0 partnerSuffix0 2764891 201000 4168831 294269
    inputPr_sound partnerPr_sound inputGood0 partnerGood0 start anchor n s m x
    (List.all_eq_true.mp rows_checked (n,s,m,x) mem)

end PartnerGap

private def cut67 := 331 :: cut66
private def cut68 := 337 :: cut67
private def cut69 := 347 :: cut68
private def cut70 := 349 :: cut69
private def cut71 := 353 :: cut70
private def cut72 := 359 :: cut71
private def cut73 := 367 :: cut72
private def cut74 := 373 :: cut73
private def cut75 := 379 :: cut74
private def cut76 := 383 :: cut75
private def cut77 := 389 :: cut76
private def cut78 := 397 :: cut77
private def cut79 := 401 :: cut78
private def cut80 := 409 :: cut79
private def cut81 := 419 :: cut80
private def cut82 := 421 :: cut81
private def cut83 := 431 :: cut82
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch80488326Base : aboveWheel cut4 80488326 = 18397331 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch80488326At12 : aboveWheel cut12 80488326 = 11970320 := by
  let rows : List PhiRow := [(11,1672485,1672485),(13,1415179,1286526),(17,1082196,908137),(19,968281,764746),(23,799884,598498),(29,634390,454035),(31,593462,410090),(37,497225,332494)]
  have ok : phiRowsOK cut4 80488326 (cut4.take 0) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut4) (trail:=cut4.take 0) (initial:=18397331) rows batch80488326Base ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch80488326At20 : aboveWheel cut20 80488326 = 10285739 := by
  let rows : List PhiRow := [(41,291941,291941),(43,278350,271547),(47,254657,242668),(53,225833,210648),(59,202864,185711),(61,196211,176634),(67,178645,158256),(71,168581,147176)]
  have ok : phiRowsOK cut12 80488326 (cut12.take 0) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut12) (trail:=cut12.take 0) (initial:=11970320) rows batch80488326At12 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch80488326At32 : aboveWheel cut32 80488326 = 9091672 := by
  let rows : List PhiRow := [(73,141190,141190),(79,130492,128759),(83,124208,121054),(89,115847,111572),(97,106308,101237),(101,102105,96222),(103,100130,93395),(107,96387,88984),(109,94622,86482),(113,91283,82598),(127,81219,72708),(131,78753,69866)]
  have ok : phiRowsOK cut20 80488326 (cut20.take 0) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut20.take 0) (initial:=10285739) rows batch80488326At20 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch80488326At44 : aboveWheel cut44 80488326 = 8451632 := by
  let rows : List PhiRow := [(137,75300,66193),(139,74215,64679),(149,69246,59789),(151,68333,58522),(157,65717,55797),(163,63297,53305),(167,61783,51624),(173,59640,49418),(179,57636,47404),(181,57007,46552),(191,54011,43752),(193,53455,43005)]
  have ok : phiRowsOK cut20 80488326 (cut32.take 12) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut32.take 12) (initial:=9091672) rows batch80488326At32 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch80488326At56 : aboveWheel cut56 80488326 = 8033783 := by
  let rows : List PhiRow := [(197,52364,41837),(199,51845,41145),(211,48897,38514),(223,46265,36186),(227,45450,35352),(229,45055,34830),(233,44276,34019),(239,43162,32975),(241,42801,32529),(251,41098,31037),(257,40128,30130),(263,39204,29295)]
  have ok : phiRowsOK cut20 80488326 (cut44.take 24) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut44.take 24) (initial:=8451632) rows batch80488326At44 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch80488326At68 : aboveWheel cut68 80488326 = 7731315 := by
  let rows : List PhiRow := [(269,38332,28492),(271,38049,28154),(277,37226,27420),(281,36690,26911),(283,36431,26609),(293,35179,25590),(307,33569,24315),(311,33143,23926),(313,32927,23687),(317,32504,23315),(331,31130,22257),(337,30571,21792)]
  have ok : phiRowsOK cut20 80488326 (cut56.take 36) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut56.take 36) (initial:=8033783) rows batch80488326At56 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch80488326At80 : aboveWheel cut80 80488326 = 7498359 := by
  let rows : List PhiRow := [(347,29694,21141),(349,29529,20971),(353,29180,20665),(359,28692,20283),(367,28058,19807),(373,27616,19466),(379,27171,19142),(383,26884,18925),(389,26462,18604),(397,25926,18229),(401,25668,18036),(409,25160,17687)]
  have ok : phiRowsOK cut20 80488326 (cut68.take 48) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut68.take 48) (initial:=7731315) rows batch80488326At68 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch80488326At83 : aboveWheel cut83 80488326 = 7447070 := by
  let rows : List PhiRow := [(419,24556,17276),(421,24440,17193),(431,23874,16820)]
  have ok : phiRowsOK cut20 80488326 (cut80.take 60) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut80.take 60) (initial:=7498359) rows batch80488326At80 ok (by decide +kernel) (by decide +kernel)

private theorem thirdFixed83 : aboveWheel cut83 80488326 = 7447070 := batch80488326At83

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdCut_exact : orderedPrimes 431 = cut83++wheelBasis := by
  have s1 := ordered_extend 318 28
  have v1 : advanceCut 318 28 = [337,331] := by decide +kernel
  rw [v1, secondCut_exact] at s1
  have s2 := ordered_extend 346 28
  have v2 : advanceCut 346 28 = [373,367,359,353,349,347] := by decide +kernel
  rw [v2, s1] at s2
  have s3 := ordered_extend 374 28
  have v3 : advanceCut 374 28 = [401,397,389,383,379] := by decide +kernel
  rw [v3, s2] at s3
  have s4 := ordered_extend 402 29
  have v4 : advanceCut 402 29 = [431,421,419,409] := by decide +kernel
  rw [v4, s3] at s4
  exact s4
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem third_survivor_certificate : roughCount 431 80488326 = 7447070 := by
  have valid := ordered_valid 431
  have pr := fun p h => ((in_ordered 431 p).mp h).1
  have count := phiEval_sound _ valid.2 pr 80488326
  rw [ordered_set, survivors_at_cutoff (by decide : 0 < 80488326)] at count
  rw [←count, ←shortPhi_correct _ valid.1 valid.2 pr, thirdCut_exact, ←aboveWheel_eq]
  exact thirdFixed83

private def thirdRank (z : ℕ) := packedRank rankData z
private theorem thirdRank_sound {z : ℕ} (hz : z < 187392) : thirdRank z = Nat.count Nat.Prime z :=
  unifiedRank_sound z (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check80488326_0 : pairedTerms thirdRank 80488326 432 128 = 286416 := by
  let rows : List (ℕ × ℕ) := [(8,33265),(8,16378),(8,16184),(8,47441),(8,15608),(8,15249),(8,15020),(8,14916),(8,29287),(8,14434),(8,0),(8,28214),(8,0),(8,13637),(8,13502),(8,13281)]
  have ok : pairChunksOK thirdRank 80488326 (432+0) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms thirdRank 80488326 (432+0) 128 = 286416 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=0) (b:=128) (left:=0) (right:=286416) rfl here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check80488326_1 : pairedTerms thirdRank 80488326 432 256 = 551107 := by
  let rows : List (ℕ × ℕ) := [(8,13159),(8,26021),(8,12862),(8,12660),(8,24963),(8,24645),(8,12156),(8,24137),(8,11830),(8,0),(8,34865),(8,11466),(8,22708),(8,0),(8,22222),(8,10997)]
  have ok : pairChunksOK thirdRank 80488326 (432+128) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=128) rows check80488326_0 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check80488326_2 : pairedTerms thirdRank 80488326 432 384 = 722603 := by
  let rows : List (ℕ × ℕ) := [(8,10878),(8,10734),(8,10626),(8,10487),(8,10381),(8,10304),(8,20398),(8,10080),(8,10002),(8,9954),(8,19665),(8,0),(8,9659),(8,9534),(8,0),(8,18794)]
  have ok : pairChunksOK thirdRank 80488326 (432+256) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=128) rows check80488326_1 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check80488326_3 : pairedTerms thirdRank 80488326 432 512 = 888799 := by
  let rows : List (ℕ × ℕ) := [(8,18537),(8,18416),(8,9101),(8,0),(8,8955),(8,26669),(8,0),(8,8717),(8,25973),(8,0),(8,0),(8,16852),(8,8346),(8,0),(8,8266),(8,16364)]
  have ok : pairChunksOK thirdRank 80488326 (432+384) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=128) rows check80488326_2 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check80488326_4 : pairedTerms thirdRank 80488326 432 640 = 1041489 := by
  let rows : List (ℕ × ℕ) := [(8,8117),(8,8072),(8,7965),(8,7937),(8,15730),(8,7783),(8,7733),(8,0),(8,15262),(8,15136),(8,7496),(8,14916),(8,0),(8,14726),(8,14577),(8,7240)]
  have ok : pairChunksOK thirdRank 80488326 (432+512) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=128) rows check80488326_3 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check80488326_5 : pairedTerms thirdRank 80488326 432 768 = 1151085 := by
  let rows : List (ℕ × ℕ) := [(8,0),(8,7124),(8,14192),(8,14095),(8,6993),(8,6947),(8,6908),(8,6869),(8,0),(8,6741),(8,6728),(8,6682),(8,6639),(8,6592),(8,6561),(8,6525)]
  have ok : pairChunksOK thirdRank 80488326 (432+640) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=128) rows check80488326_4 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check80488326_6 : pairedTerms thirdRank 80488326 432 1280 = 1537195 := by
  let rows : List (ℕ × ℕ) := [(32,38345),(32,18749),(32,30427),(32,41778),(32,0),(32,22888),(32,16692),(32,38116),(32,26565),(32,20952),(32,20443),(32,30030),(32,24471),(32,19313),(32,18866),(32,18475)]
  have ok : pairChunksOK thirdRank 80488326 (432+768) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=512) rows check80488326_5 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check80488326_7 : pairedTerms thirdRank 80488326 432 1792 = 1793805 := by
  let rows : List (ℕ × ℕ) := [(32,18166),(32,13444),(32,22003),(32,12946),(32,16919),(32,20893),(32,16358),(32,8051),(32,23674),(32,19440),(32,11461),(32,18798),(32,11145),(32,21972),(32,7212),(32,14128)]
  have ok : pairChunksOK thirdRank 80488326 (432+1280) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=512) rows check80488326_6 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check80488326_8 : pairedTerms thirdRank 80488326 432 2304 = 2006293 := by
  let rows : List (ℕ × ℕ) := [(32,13919),(32,17151),(32,13548),(32,16626),(32,16393),(32,12956),(32,15923),(32,12533),(32,3082),(32,12181),(32,9062),(32,8924),(32,11735),(32,14440),(32,17109),(32,16906)]
  have ok : pairChunksOK thirdRank 80488326 (432+1792) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=512) rows check80488326_7 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check80488326_9 : pairedTerms thirdRank 80488326 432 2816 = 2153371 := by
  let rows : List (ℕ × ℕ) := [(32,11109),(32,10951),(32,8140),(32,16004),(32,5260),(32,12987),(32,7684),(32,7640),(32,12504),(32,7412),(32,9760),(32,7228),(32,4775),(32,9405),(32,9305),(32,6914)]
  have ok : pairChunksOK thirdRank 80488326 (432+2304) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=512) rows check80488326_8 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check80488326_10 : pairedTerms thirdRank 80488326 432 3648 = 2359902 := by
  let rows : List (ℕ × ℕ) := [(32,11377),(32,6729),(32,13343),(32,10944),(32,6476),(32,4273),(64,16824),(64,20489),(64,17984),(64,13660),(64,13377),(64,16737),(64,12692),(64,17732),(64,10358),(64,13536)]
  have ok : pairChunksOK thirdRank 80488326 (432+2816) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=832) rows check80488326_9 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check80488326_11 : pairedTerms thirdRank 80488326 432 4672 = 2527633 := by
  let rows : List (ℕ × ℕ) := [(64,13212),(64,8073),(64,17358),(64,7756),(64,12147),(64,11797),(64,11504),(64,8446),(64,10992),(64,8093),(64,9233),(64,10323),(64,7535),(64,12282),(64,10795),(64,8185)]
  have ok : pairChunksOK thirdRank 80488326 (432+3648) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows check80488326_10 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check80488326_12 : pairedTerms thirdRank 80488326 432 5696 = 2637640 := by
  let rows : List (ℕ × ℕ) := [(64,6856),(64,7812),(64,6533),(64,7430),(64,8267),(64,9062),(64,6866),(64,5750),(64,8384),(64,8182),(64,5308),(64,9472),(64,5017),(64,3270),(64,5582),(64,6216)]
  have ok : pairChunksOK thirdRank 80488326 (432+4672) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows check80488326_11 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check80488326_13 : pairedTerms thirdRank 80488326 432 6720 = 2707834 := by
  let rows : List (ℕ × ℕ) := [(64,4542),(64,5873),(64,7099),(64,6865),(64,2663),(64,3876),(64,4982),(64,3629),(64,5246),(64,3385),(64,4349),(64,3675),(64,3552),(64,4905),(64,2827),(64,2726)]
  have ok : pairChunksOK thirdRank 80488326 (432+5696) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows check80488326_12 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem check80488326_14 : pairedTerms thirdRank 80488326 432 7744 = 2742751 := by
  let rows : List (ℕ × ℕ) := [(64,3054),(64,2535),(64,2830),(64,1564),(64,2247),(64,3227),(64,3724),(64,1925),(64,3034),(64,1442),(64,1633),(64,2051),(64,1445),(64,1126),(64,1907),(64,1173)]
  have ok : pairChunksOK thirdRank 80488326 (432+6720) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows check80488326_13 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdPair8540 : pairedTerms thirdRank 80488326 432 8540 = 2750904 := by
  let rows : List (ℕ × ℕ) := [(64,1428),(64,1291),(64,740),(64,1064),(64,488),(64,747),(64,627),(64,593),(64,584),(64,255),(64,248),(64,78),(28,10)]
  have ok : pairChunksOK thirdRank 80488326 (432+7744) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=796) rows check80488326_14 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem third_witness_sum : ∃ rank : ℕ → ℕ, (∀ z < 187392, rank z = Nat.count Nat.Prime z) ∧
    (∑ p ∈ Finset.Ico 432 (432+8540), if p.Prime then rank (80488326/p+1)-rank p else 0) = 2750904 := by
  exact ⟨thirdRank, fun _ h => thirdRank_sound h, (pairedTerms_sum thirdRank 80488326 432 8540).symm.trans thirdPair8540⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem third_small_rank : Nat.count Nat.Prime 432 = 83 :=
  (thirdRank_sound (z:=432) (by decide)).symm.trans (by decide +kernel : thirdRank 432 = 83)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem third_partner_endpoint : Nat.count Nat.Prime 80488327 = 4696248 := by
  obtain ⟨rank,reads,total⟩ := third_witness_sum
  have p := @rank_interval_transfer 80488326 432 8540 187392 2750904 rank
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) reads total
  exact @count_from_meissel_values 431 80488326 7447070 83 2750904 4696248
    (by decide) (by decide) (by decide) third_survivor_certificate third_small_rank p (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem third_partner_value : Nat.nth Nat.Prime 4696248 = 80488327 := by
  rw [←third_partner_endpoint]
  exact Nat.nth_count (by norm_num : Nat.Prime 80488327)

private def cut84 := 433 :: cut83

private def cut85 := 439 :: cut84

private def cut86 := 443 :: cut85

private def cut87 := 449 :: cut86

private def cut88 := 457 :: cut87

private def cut89 := 461 :: cut88

private def cut90 := 463 :: cut89

private def cut91 := 467 :: cut90

private def cut92 := 479 :: cut91

private def cut93 := 487 :: cut92

private def cut94 := 491 :: cut93

private def cut95 := 499 :: cut94

private def cut96 := 503 :: cut95

private def cut97 := 509 :: cut96

private def cut98 := 521 :: cut97

private def cut99 := 523 :: cut98

private def cut100 := 541 :: cut99

private def cut101 := 547 :: cut100

private def cut102 := 557 :: cut101

private def cut103 := 563 :: cut102

private def cut104 := 569 :: cut103

private def cut105 := 571 :: cut104

private def cut106 := 577 :: cut105

private def cut107 := 587 :: cut106

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch204663736Base : aboveWheel cut4 204663736 = 46780283 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch204663736At12 : aboveWheel cut12 204663736 = 30437793 := by
  let rows : List PhiRow := [(11,4252753,4252753),(13,3598484,3271349),(17,2751781,2309188),(19,2462120,1944579),(23,2033925,1521841),(29,1613114,1154504),(31,1509042,1042782),(37,1264332,845494)]
  have ok : phiRowsOK cut4 204663736 (cut4.take 0) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut4) (trail:=cut4.take 0) (initial:=46780283) rows batch204663736Base ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch204663736At20 : aboveWheel cut20 204663736 = 26155710 := by
  let rows : List PhiRow := [(41,742370,742370),(43,707835,690548),(47,647602,617061),(53,574277,535525),(59,515876,471996),(61,498965,448823),(67,454269,401992),(71,428676,373768)]
  have ok : phiRowsOK cut12 204663736 (cut12.take 0) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut12) (trail:=cut12.take 0) (initial:=30437793) rows batch204663736At12 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch204663736At32 : aboveWheel cut32 204663736 = 23118994 := by
  let rows : List PhiRow := [(73,358501,358501),(79,331308,326870),(83,315349,307296),(89,294121,283272),(97,269903,257128),(101,259232,244512),(103,254197,237472),(107,244720,226463),(109,240232,220293),(113,231732,210586),(127,206222,185720),(131,199938,178603)]
  have ok : phiRowsOK cut20 204663736 (cut20.take 0) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut20.take 0) (initial:=26155710) rows batch204663736At20 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch204663736At44 : aboveWheel cut44 204663736 = 21473343 := by
  let rows : List PhiRow := [(137,191196,169419),(139,188451,165694),(149,175827,153331),(151,173514,150194),(157,166885,143377),(163,160748,137093),(167,156905,132869),(173,151484,127359),(179,146404,122209),(181,144787,120070),(191,137218,112958),(193,135801,111078)]
  have ok : phiRowsOK cut20 204663736 (cut32.take 12) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut32.take 12) (initial:=23118994) rows batch204663736At32 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch204663736At56 : aboveWheel cut56 204663736 = 20391979 := by
  let rows : List PhiRow := [(197,133045,108136),(199,131719,106389),(211,124237,99639),(223,117571,93653),(227,115502,91461),(229,114488,90150),(233,112529,88090),(239,109699,85365),(241,108799,84204),(251,104469,80362),(257,102032,78062),(263,99713,75853)]
  have ok : phiRowsOK cut20 204663736 (cut44.take 24) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut44.take 24) (initial:=21473343) rows batch204663736At44 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch204663736At68 : aboveWheel cut68 204663736 = 19612021 := by
  let rows : List PhiRow := [(269,97487,73771),(271,96771,72859),(277,94671,70906),(281,93332,69559),(283,92671,68739),(293,89505,66028),(307,85430,62682),(311,84337,61587),(313,83791,60931),(317,82740,59903),(331,79252,57124),(337,77841,55869)]
  have ok : phiRowsOK cut20 204663736 (cut56.take 36) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut56.take 36) (initial:=20391979) rows batch204663736At56 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch204663736At80 : aboveWheel cut80 204663736 = 19022814 := by
  let rows : List PhiRow := [(347,75596,54019),(349,75164,53500),(353,74317,52689),(359,73074,51596),(367,71482,50278),(373,70334,49296),(379,69220,48352),(383,68498,47711),(389,67453,46820),(397,66080,45705),(401,65423,45122),(409,64144,44119)]
  have ok : phiRowsOK cut20 204663736 (cut68.take 48) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut68.take 48) (initial:=19612021) rows batch204663736At68 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch204663736At92 : aboveWheel cut92 204663736 = 18545081 := by
  let rows : List PhiRow := [(419,62615,42924),(421,62317,42596),(431,60867,41507),(433,60585,41209),(439,59761,40535),(443,59218,40073),(449,58436,39469),(457,57407,38714),(461,56914,38315),(463,56668,38062),(467,56180,37671),(479,54768,36658)]
  have ok : phiRowsOK cut20 204663736 (cut80.take 60) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut80.take 60) (initial:=19022814) rows batch204663736At80 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch204663736At104 : aboveWheel cut104 204663736 = 18145379 := by
  let rows : List PhiRow := [(487,53865,36007),(491,53428,35660),(499,52568,35050),(503,52152,34730),(509,51541,34302),(521,50351,33502),(523,50156,33338),(541,48490,32245),(547,47957,31874),(557,47101,31331),(563,46595,30985),(569,46106,30678)]
  have ok : phiRowsOK cut20 204663736 (cut92.take 72) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut92.take 72) (initial:=18545081) rows batch204663736At92 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch204663736At107 : aboveWheel cut107 204663736 = 18054791 := by
  let rows : List PhiRow := [(571,45941,30559),(577,45466,30261),(587,44689,29768)]
  have ok : phiRowsOK cut20 204663736 (cut104.take 84) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut104.take 84) (initial:=18145379) rows batch204663736At104 ok (by decide +kernel) (by decide +kernel)

private theorem fourthFixed107 : aboveWheel cut107 204663736 = 18054791 := batch204663736At107

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourthCut_exact : orderedPrimes 589 = cut107++wheelBasis := by
  have s0 := ordered_extend 0 30
  have v0 : advanceCut 0 30 = [29,23,19,17,13,11,7,5,3,2] := by decide +kernel
  rw [v0, (show orderedPrimes 0 = [] by rfl)] at s0
  have s1 := ordered_extend 30 30
  have v1 : advanceCut 30 30 = [59,53,47,43,41,37,31] := by decide +kernel
  rw [v1, s0] at s1
  have s2 := ordered_extend 60 30
  have v2 : advanceCut 60 30 = [89,83,79,73,71,67,61] := by decide +kernel
  rw [v2, s1] at s2
  have s3 := ordered_extend 90 30
  have v3 : advanceCut 90 30 = [113,109,107,103,101,97] := by decide +kernel
  rw [v3, s2] at s3
  have s4 := ordered_extend 120 30
  have v4 : advanceCut 120 30 = [149,139,137,131,127] := by decide +kernel
  rw [v4, s3] at s4
  have s5 := ordered_extend 150 30
  have v5 : advanceCut 150 30 = [179,173,167,163,157,151] := by decide +kernel
  rw [v5, s4] at s5
  have s6 := ordered_extend 180 30
  have v6 : advanceCut 180 30 = [199,197,193,191,181] := by decide +kernel
  rw [v6, s5] at s6
  have s7 := ordered_extend 210 30
  have v7 : advanceCut 210 30 = [239,233,229,227,223,211] := by decide +kernel
  rw [v7, s6] at s7
  have s8 := ordered_extend 240 30
  have v8 : advanceCut 240 30 = [269,263,257,251,241] := by decide +kernel
  rw [v8, s7] at s8
  have s9 := ordered_extend 270 30
  have v9 : advanceCut 270 30 = [293,283,281,277,271] := by decide +kernel
  rw [v9, s8] at s9
  have s10 := ordered_extend 300 30
  have v10 : advanceCut 300 30 = [317,313,311,307] := by decide +kernel
  rw [v10, s9] at s10
  have s11 := ordered_extend 330 30
  have v11 : advanceCut 330 30 = [359,353,349,347,337,331] := by decide +kernel
  rw [v11, s10] at s11
  have s12 := ordered_extend 360 30
  have v12 : advanceCut 360 30 = [389,383,379,373,367] := by decide +kernel
  rw [v12, s11] at s12
  have s13 := ordered_extend 390 30
  have v13 : advanceCut 390 30 = [419,409,401,397] := by decide +kernel
  rw [v13, s12] at s13
  have s14 := ordered_extend 420 30
  have v14 : advanceCut 420 30 = [449,443,439,433,431,421] := by decide +kernel
  rw [v14, s13] at s14
  have s15 := ordered_extend 450 30
  have v15 : advanceCut 450 30 = [479,467,463,461,457] := by decide +kernel
  rw [v15, s14] at s15
  have s16 := ordered_extend 480 30
  have v16 : advanceCut 480 30 = [509,503,499,491,487] := by decide +kernel
  rw [v16, s15] at s16
  have s17 := ordered_extend 510 30
  have v17 : advanceCut 510 30 = [523,521] := by decide +kernel
  rw [v17, s16] at s17
  have s18 := ordered_extend 540 30
  have v18 : advanceCut 540 30 = [569,563,557,547,541] := by decide +kernel
  rw [v18, s17] at s18
  have s19 := ordered_extend 570 19
  have v19 : advanceCut 570 19 = [587,577,571] := by decide +kernel
  rw [v19, s18] at s19
  exact s19

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fourth_survivors : roughCount 589 204663736 = 18054791 := by
  have valid := ordered_valid 589
  have pr := fun p h => ((in_ordered 589 p).mp h).1
  have count := phiEval_sound _ valid.2 pr 204663736
  rw [ordered_set, survivors_at_cutoff (by decide : 0 < 204663736)] at count
  rw [←count, ←shortPhi_correct _ valid.1 valid.2 pr, fourthCut_exact, ←aboveWheel_eq]
  exact fourthFixed107

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem correction1024 : pairedTerms (packedRank rankData) 204663736 590 1024 = 2667969 := by
  let rows : List (ℕ × ℕ) := [(32,202034),(32,136748),(32,131502),(32,75822),(32,121371),(32,116946),(32,89385),(32,108362),(32,104380),(32,81166),(32,97557),(32,75659),(32,73668),(32,107104),(32,103862),(32,67086),(32,82119),(32,47686),(32,62235),(32,75787),(32,59404),(32,72142),(32,85089),(32,13993),(32,54285),(32,26530),(32,103861),(32,50734),(32,62523),(32,48754),(32,59875),(32,70300)]
  have ok : pairChunksOK (packedRank rankData) 204663736 (590+0) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms (packedRank rankData) 204663736 (590+0) 1024 = 2667969 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact here

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem correction2048 : pairedTerms (packedRank rankData) 204663736 590 2048 = 3826653 := by
  let rows : List (ℕ × ℕ) := [(32,46212),(32,45212),(32,44282),(32,43567),(32,32255),(32,52774),(32,31105),(32,30542),(32,60335),(32,39449),(32,19448),(32,47799),(32,56556),(32,18568),(32,54864),(32,27081),(32,53396),(32,17542),(32,34452),(32,33975),(32,33541),(32,41397),(32,32583),(32,40262),(32,39817),(32,31414),(32,38736),(32,7630),(32,22639),(32,29944),(32,22137),(32,29170)]
  have ok : pairChunksOK (packedRank rankData) 204663736 (590+1024) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows correction1024 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem correction3072 : pairedTerms (packedRank rankData) 204663736 590 3072 = 4616713 := by
  let rows : List (ℕ × ℕ) := [(32,28754),(32,49786),(32,42144),(32,20839),(32,34279),(32,20400),(32,40222),(32,13225),(32,26230),(32,25894),(32,19276),(32,25382),(32,25105),(32,24807),(32,12301),(32,18288),(32,24043),(32,23850),(32,17732),(32,29215),(32,17300),(32,28641),(32,33994),(32,11229),(32,16703),(32,32965),(32,10879),(32,26955),(32,26737),(32,21175),(32,20943),(32,20767)]
  have ok : pairChunksOK (packedRank rankData) 204663736 (590+2048) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows correction2048 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem correction4096 : pairedTerms (packedRank rankData) 204663736 590 4096 = 5165297 := by
  let rows : List (ℕ × ℕ) := [(32,20538),(32,20372),(32,15166),(32,20004),(32,19818),(32,24508),(32,14570),(32,19257),(32,28670),(32,4731),(32,23409),(32,13968),(32,18464),(32,18296),(32,22628),(32,13472),(32,8896),(32,22050),(32,21875),(32,21693),(32,4287),(32,21321),(32,12668),(32,12569),(32,16629),(32,16504),(32,20448),(32,8120),(32,12108),(32,16007),(32,19803),(32,15735)]
  have ok : pairChunksOK (packedRank rankData) 204663736 (590+3072) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows correction3072 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem correction5120 : pairedTerms (packedRank rankData) 204663736 590 5120 = 5573274 := by
  let rows : List (ℕ × ℕ) := [(32,7814),(32,15528),(32,7718),(32,26728),(32,7576),(32,11231),(32,11140),(32,14733),(32,21934),(32,14486),(32,14401),(32,10720),(32,17719),(32,10566),(32,6982),(32,17338),(32,6871),(32,13664),(32,10163),(32,13438),(32,10008),(32,6616),(32,19734),(32,16329),(32,12933),(32,9641),(32,12795),(32,15813),(32,3144),(32,9345),(32,18585),(32,12284)]
  have ok : pairChunksOK (packedRank rankData) 204663736 (590+4096) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows correction4096 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem correction6144 : pairedTerms (packedRank rankData) 204663736 590 6144 = 5892213 := by
  let rows : List (ℕ × ℕ) := [(32,12185),(32,6073),(32,12028),(32,11951),(32,23685),(32,8816),(32,8752),(32,5795),(32,5746),(32,8569),(32,11353),(32,14064),(32,8366),(32,11079),(32,5507),(32,16361),(32,5414),(32,13448),(32,13325),(32,10568),(32,15725),(32,5203),(32,5175),(32,10277),(32,5109),(32,5075),(32,15091),(32,7488),(32,7432),(32,7374),(32,12206),(32,9699)]
  have ok : pairChunksOK (packedRank rankData) 204663736 (590+5120) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows correction5120 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem correction7168 : pairedTerms (packedRank rankData) 204663736 590 7168 = 6142044 := by
  let rows : List (ℕ × ℕ) := [(32,7221),(32,9557),(32,9476),(32,7073),(32,9374),(32,9309),(32,4620),(32,13773),(32,11379),(32,6773),(32,6730),(32,4454),(32,6649),(32,6581),(32,10861),(32,8632),(32,4299),(32,8519),(32,6343),(32,6304),(32,2080),(32,6212),(32,6170),(32,10216),(32,8114),(32,12097),(32,9991),(32,5951),(32,5906),(32,9741),(32,7743),(32,7683)]
  have ok : pairChunksOK (packedRank rankData) 204663736 (590+6144) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows correction6144 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem correction8192 : pairedTerms (packedRank rankData) 204663736 590 8192 = 6328645 := by
  let rows : List (ℕ × ℕ) := [(32,3816),(32,3790),(32,7524),(32,9320),(32,3701),(32,9192),(32,3654),(32,5425),(32,3599),(32,5363),(32,8869),(32,5285),(32,6980),(32,3471),(32,10317),(32,5118),(32,8471),(32,5050),(32,3342),(32,6648),(32,4943),(32,6562),(32,1632),(32,4840),(32,6407),(32,4765),(32,4728),(32,7810),(32,6185),(32,7659),(32,7602),(32,4533)]
  have ok : pairChunksOK (packedRank rankData) 204663736 (590+7168) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows correction7168 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem correction9216 : pairedTerms (packedRank rankData) 204663736 590 9216 = 6480148 := by
  let rows : List (ℕ × ℕ) := [(32,4497),(32,7437),(32,5903),(32,2923),(32,5790),(32,5748),(32,2849),(32,5665),(32,7007),(32,1390),(32,5525),(32,5477),(32,4082),(32,6741),(32,4009),(32,5284),(32,3927),(32,5202),(32,2580),(32,7665),(32,5066),(32,6277),(32,3723),(32,4912),(32,1223),(32,3628),(32,6000),(32,3566),(32,3537),(32,4669),(32,4623),(32,4578)]
  have ok : pairChunksOK (packedRank rankData) 204663736 (590+8192) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows correction8192 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem correction10240 : pairedTerms (packedRank rankData) 204663736 590 10240 = 6584862 := by
  let rows : List (ℕ × ℕ) := [(32,4536),(32,4503),(32,4449),(32,4408),(32,2191),(32,2178),(32,2161),(32,3206),(32,5284),(32,3147),(32,4158),(32,5136),(32,2033),(32,4018),(32,3978),(32,3940),(32,4869),(32,1929),(32,1910),(32,2850),(32,4699),(32,2789),(32,2755),(32,1808),(32,2694),(32,3561),(32,4394),(32,1739),(32,4306),(32,1707),(32,2537),(32,841)]
  have ok : pairChunksOK (packedRank rankData) 204663736 (590+9216) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows correction9216 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem correction11264 : pairedTerms (packedRank rankData) 204663736 590 11264 = 6659420 := by
  let rows : List (ℕ × ℕ) := [(32,4982),(32,3289),(32,1631),(32,3222),(32,2393),(32,1588),(32,1574),(32,3888),(32,3067),(32,2273),(32,3741),(32,1474),(32,1455),(32,2887),(32,2140),(32,2818),(32,2081),(32,2055),(32,2028),(32,2003),(32,3297),(32,1955),(32,1287),(32,2539),(32,1257),(32,1243),(32,1844),(32,2423),(32,1195),(32,2343),(32,2309),(32,2277)]
  have ok : pairChunksOK (packedRank rankData) 204663736 (590+10240) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows correction10240 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem correction12288 : pairedTerms (packedRank rankData) 204663736 590 12288 = 6708519 := by
  let rows : List (ℕ × ℕ) := [(32,1127),(32,2223),(32,2732),(32,2685),(32,1585),(32,1557),(32,1536),(32,2009),(32,994),(32,2444),(32,961),(32,952),(32,2809),(32,1832),(32,897),(32,891),(32,1748),(32,1722),(32,1687),(32,1646),(32,1620),(32,1979),(32,1553),(32,1519),(32,1485),(32,733),(32,1441),(32,1049),(32,1028),(32,1009),(32,1320),(32,326)]
  have ok : pairChunksOK (packedRank rankData) 204663736 (590+11264) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows correction11264 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem correction13312 : pairedTerms (packedRank rankData) 204663736 590 13312 = 6730596 := by
  let rows : List (ℕ × ℕ) := [(32,1258),(32,1543),(32,1195),(32,1163),(32,1127),(32,828),(32,530),(32,1039),(32,1003),(32,976),(32,710),(32,689),(32,447),(32,655),(32,840),(32,403),(32,959),(32,366),(32,714),(32,515),(32,329),(32,473),(32,451),(32,436),(32,282),(32,932),(32,495),(32,463),(32,326),(32,305),(32,192),(32,433)]
  have ok : pairChunksOK (packedRank rankData) 204663736 (590+12288) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows correction12288 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem correction13717 : pairedTerms (packedRank rankData) 204663736 590 13717 = 6732098 := by
  let rows : List (ℕ × ℕ) := [(32,454),(32,69),(32,128),(32,228),(32,154),(32,166),(32,37),(32,95),(32,79),(32,52),(32,31),(32,6),(21,3)]
  have ok : pairChunksOK (packedRank rankData) 204663736 (590+13312) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=405) rows correction13312 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem fourth_partner_endpoint : Nat.count Nat.Prime 204663737 = 11322799 := by
  let rank := packedRank rankData
  have reads : ∀ z < 360448, rank z = Nat.count Nat.Prime z := fun z hz => unifiedRank_sound z (by omega)
  have cut : Nat.count Nat.Prime 590 = 107 :=
    (reads 590 (by decide)).symm.trans (by decide +kernel : packedRank rankData 590 = 107)
  have sum := (pairedTerms_sum (packedRank rankData) 204663736 590 13717).symm.trans correction13717
  have p := @rank_interval_transfer 204663736 590 13717 360448 6732098 rank
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) reads sum
  exact @count_from_meissel_values 589 204663736 18054791 107 6732098 11322799
    (by decide) (by decide) (by decide) fourth_survivors cut p (by decide)

private def cut108 := 593 :: cut107
private def cut109 := 599 :: cut108
private def cut110 := 601 :: cut109
private def cut111 := 607 :: cut110
private def cut112 := 613 :: cut111
private def cut113 := 617 :: cut112
private def cut114 := 619 :: cut113
private def cut115 := 631 :: cut114
private def cut116 := 641 :: cut115
private def cut117 := 643 :: cut116
private def cut118 := 647 :: cut117
private def cut119 := 653 :: cut118
private def cut120 := 659 :: cut119
private def cut121 := 661 :: cut120
private def cut122 := 673 :: cut121
private def cut123 := 677 :: cut122
private def cut124 := 683 :: cut123
private def cut125 := 691 :: cut124
private def cut126 := 701 :: cut125
private def cut127 := 709 :: cut126
private def cut128 := 719 :: cut127
private def cut129 := 727 :: cut128
private def cut130 := 733 :: cut129
private def cut131 := 739 :: cut130
private def cut132 := 743 :: cut131
private def cut133 := 751 :: cut132
private def cut134 := 757 :: cut133
private def cut135 := 761 :: cut134
private def cut136 := 769 :: cut135
private def cut137 := 773 :: cut136
private def cut138 := 787 :: cut137
private def cut139 := 797 :: cut138
private def cut140 := 809 :: cut139
private def cut141 := 811 :: cut140
private def cut142 := 821 :: cut141
private def cut143 := 823 :: cut142
private def cut144 := 827 :: cut143
private def cut145 := 829 :: cut144
private def cut146 := 839 :: cut145
private def cut147 := 853 :: cut146
private def cut148 := 857 :: cut147
private def cut149 := 859 :: cut148
private def cut150 := 863 :: cut149
private def cut151 := 877 :: cut150
private def cut152 := 881 :: cut151
private def cut153 := 883 :: cut152
private def cut154 := 887 :: cut153
private def cut155 := 907 :: cut154
private def cut156 := 911 :: cut155
private def cut157 := 919 :: cut156
private def cut158 := 929 :: cut157
private def cut159 := 937 :: cut158
private def cut160 := 941 :: cut159
private def cut161 := 947 :: cut160
private def cut162 := 953 :: cut161
private def cut163 := 967 :: cut162
private def cut164 := 971 :: cut163
private def cut165 := 977 :: cut164
private def cut166 := 983 :: cut165
private def cut167 := 991 :: cut166
private def cut168 := 997 :: cut167
private def cut169 := 1009 :: cut168
private def cut170 := 1013 :: cut169
private def cut171 := 1019 :: cut170
private def cut172 := 1021 :: cut171
private def cut173 := 1031 :: cut172
private def cut174 := 1033 :: cut173
private def cut175 := 1039 :: cut174
private def cut176 := 1049 :: cut175
private def cut177 := 1051 :: cut176
private def cut178 := 1061 :: cut177
private def cut179 := 1063 :: cut178
private def cut180 := 1069 :: cut179
private def cut181 := 1087 :: cut180
private def cut182 := 1091 :: cut181
private def cut183 := 1093 :: cut182
private def cut184 := 1097 :: cut183
private def cut185 := 1103 :: cut184
private def cut186 := 1109 :: cut185
private def cut187 := 1117 :: cut186
private def cut188 := 1123 :: cut187

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q19Base : aboveWheel cut4 533974900 = 122051405 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q19At12 : aboveWheel cut12 533974900 = 79413272 := by
  let rows : List PhiRow := [(11,11095583,11095583),(13,9388570,8535063),(17,7179494,6024751),(19,6423759,5073475),(23,5306583,3970547),(29,4208669,3012136),(31,3937141,2720644),(37,3298686,2205934)]
  have ok : phiRowsOK cut4 533974900 (cut4.take 0) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut4) (trail:=cut4.take 0) (initial:=122051405) rows q19Base ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q19At20 : aboveWheel cut20 533974900 = 68241721 := by
  let rows : List PhiRow := [(41,1936910,1936910),(43,1846818,1801757),(47,1689647,1610042),(53,1498360,1397334),(59,1345984,1231474),(61,1301857,1170860),(67,1185265,1048494),(71,1118493,974680)]
  have ok : phiRowsOK cut12 533974900 (cut12.take 0) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut12) (trail:=cut12.take 0) (initial:=79413272) rows q19At12 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q19At32 : aboveWheel cut32 533974900 = 60329543 := by
  let rows : List PhiRow := [(73,934664,934664),(79,863706,851956),(83,822093,800766),(89,766706,737973),(97,703500,669723),(101,675654,636766),(103,662540,618423),(107,637795,589764),(109,626104,573746),(113,603951,548569),(127,537416,484068),(131,521015,465760)]
  have ok : phiRowsOK cut20 533974900 (cut20.take 0) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut20.take 0) (initial:=68241721) rows q19At20 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q19At44 : aboveWheel cut44 533974900 = 56016502 := by
  let rows : List PhiRow := [(137,498218,442134),(139,491055,432697),(149,458115,400854),(151,452063,392953),(157,434810,375463),(163,418835,359340),(167,408788,348513),(173,394632,334321),(179,381422,321153),(181,377225,315714),(191,357482,297323),(193,353783,292576)]
  have ok : phiRowsOK cut20 533974900 (cut32.take 12) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut32.take 12) (initial:=60329543) rows q19At32 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q19At56 : aboveWheel cut56 533974900 = 53156908 := by
  let rows : List PhiRow := [(197,346622,285002),(199,343131,280541),(211,323635,262985),(223,306253,247402),(227,300847,241753),(229,298231,238417),(233,293133,233106),(239,285778,226065),(241,283407,223052),(251,272130,213012),(257,265787,206987),(263,259741,201272)]
  have ok : phiRowsOK cut20 533974900 (cut44.take 24) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut44.take 24) (initial:=56016502) rows q19At44 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q19At68 : aboveWheel cut68 533974900 = 51083912 := by
  let rows : List PhiRow := [(269,253949,195802),(271,252071,193463),(277,246631,188364),(281,243128,184794),(283,241408,182657),(293,233175,175523),(307,222558,166676),(311,219695,163823),(313,218300,162098),(317,215556,159365),(331,206435,151874),(337,202777,148557)]
  have ok : phiRowsOK cut20 533974900 (cut56.take 36) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut56.take 36) (initial:=53156908) rows q19At56 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q19At80 : aboveWheel cut80 533974900 = 49519099 := by
  let rows : List PhiRow := [(347,196944,143649),(349,195824,142284),(353,193609,140121),(359,190368,137206),(367,186221,133665),(373,183234,130988),(379,180344,128430),(383,178450,126615),(389,175713,124184),(397,172182,121236),(401,170469,119600),(409,167132,116835)]
  have ok : phiRowsOK cut20 533974900 (cut68.take 48) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut68.take 48) (initial:=51083912) rows q19At68 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q19At92 : aboveWheel cut92 533974900 = 48260318 := by
  let rows : List PhiRow := [(419,163152,113639),(421,162379,112731),(431,158617,109709),(433,157890,108865),(439,155736,107019),(443,154330,105727),(449,152277,103996),(457,149618,101824),(461,148314,100625),(463,147672,99901),(467,146410,98761),(479,142750,95984)]
  have ok : phiRowsOK cut20 533974900 (cut80.take 60) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut80.take 60) (initial:=49519099) rows q19At80 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q19At104 : aboveWheel cut104 533974900 = 47225811 := by
  let rows : List PhiRow := [(487,140398,94116),(491,139255,93091),(499,137027,91333),(503,135941,90367),(509,134346,89081),(521,131264,86806),(523,130773,86274),(541,126415,83168),(547,125029,82085),(557,122793,80401),(563,121488,79389),(569,120204,78396)]
  have ok : phiRowsOK cut20 533974900 (cut92.take 72) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut92.take 72) (initial:=48260318) rows q19At92 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q19At116 : aboveWheel cut116 533974900 = 46349897 := by
  let rows : List PhiRow := [(571,119784,77962),(577,118549,77003),(587,116531,75543),(593,115356,74621),(599,114202,73742),(601,113819,73378),(607,112700,72525),(613,111595,71706),(617,110867,71123),(619,110508,70786),(631,108414,69341),(641,106731,68184)]
  have ok : phiRowsOK cut20 533974900 (cut104.take 84) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut104.take 84) (initial:=47225811) rows q19At104 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q19At128 : aboveWheel cut128 533974900 = 45579178 := by
  let rows : List PhiRow := [(643,106397,67867),(647,105740,67359),(653,104772,66649),(659,103817,65968),(661,103507,65691),(673,101657,64457),(677,101062,64020),(683,100176,63395),(691,99016,62613),(701,97606,61677),(709,96505,60934),(719,95163,60089)]
  have ok : phiRowsOK cut20 533974900 (cut116.take 96) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut116.take 96) (initial:=46349897) rows q19At116 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q19At140 : aboveWheel cut140 533974900 = 44898956 := by
  let rows : List PhiRow := [(727,94120,59409),(733,93348,58897),(739,92588,58401),(743,92098,58060),(751,91118,57459),(757,90390,56986),(761,89915,56667),(769,88980,56093),(773,88522,55797),(787,86939,54834),(797,85853,54187),(809,84580,53432)]
  have ok : phiRowsOK cut20 533974900 (cut128.take 108) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut128.take 108) (initial:=45579178) rows q19At128 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q19At141 : aboveWheel cut141 533974900 = 44845648 := by
  let rows : List PhiRow := [(811,84377,53308)]
  have ok : phiRowsOK cut20 533974900 (cut140.take 120) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut140.take 120) (initial:=44898956) rows q19At140 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q19Cut : orderedPrimes 811 = cut141++wheelBasis := by
  have s0 := ordered_extend 589 30
  have v0 : advanceCut 589 30 = [619,617,613,607,601,599,593] := by decide +kernel
  rw [v0, fourthCut_exact] at s0
  have s1 := ordered_extend 619 30
  have v1 : advanceCut 619 30 = [647,643,641,631] := by decide +kernel
  rw [v1, s0] at s1
  have s2 := ordered_extend 649 30
  have v2 : advanceCut 649 30 = [677,673,661,659,653] := by decide +kernel
  rw [v2, s1] at s2
  have s3 := ordered_extend 679 30
  have v3 : advanceCut 679 30 = [709,701,691,683] := by decide +kernel
  rw [v3, s2] at s3
  have s4 := ordered_extend 709 30
  have v4 : advanceCut 709 30 = [739,733,727,719] := by decide +kernel
  rw [v4, s3] at s4
  have s5 := ordered_extend 739 30
  have v5 : advanceCut 739 30 = [769,761,757,751,743] := by decide +kernel
  rw [v5, s4] at s5
  have s6 := ordered_extend 769 30
  have v6 : advanceCut 769 30 = [797,787,773] := by decide +kernel
  rw [v6, s5] at s6
  have s7 := ordered_extend 799 12
  have v7 : advanceCut 799 12 = [811,809] := by decide +kernel
  rw [v7, s6] at s7
  exact s7

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q19Survivors : roughCount 811 533974900 = 44845648 := by
  have valid := ordered_valid 811
  have pr := fun p h => ((in_ordered 811 p).mp h).1
  have count := phiEval_sound _ valid.2 pr 533974900
  rw [ordered_set, survivors_at_cutoff (by decide : 0 < 533974900)] at count
  rw [←count, ←shortPhi_correct _ valid.1 valid.2 pr, q19Cut, ←aboveWheel_eq]
  exact q19At141

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q19Correction1024 : pairedTerms (packedRank rankData) 533974900 812 1024 = 5054154 := by
  let rows : List (ℕ × ℕ) := [(32,261567),(32,202560),(32,245539),(32,189092),(32,229093),(32,177939),(32,258731),(32,209561),(32,203334),(32,198487),(32,115264),(32,150497),(32,147020),(32,179945),(32,174306),(32,205587),(32,33818),(32,131300),(32,64198),(32,220137),(32,153936),(32,151443),(32,88833),(32,174427),(32,142295),(32,140329),(32,109688),(32,80748),(32,106189),(32,104585),(32,128130),(32,75576)]
  have ok : pairChunksOK (packedRank rankData) 533974900 (812+0) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms (packedRank rankData) 533974900 (812+0) 1024 = 5054154 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact here

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q19Correction2048 : pairedTerms (packedRank rankData) 533974900 812 2048 = 7727762 := by
  let rows : List (ℕ × ℕ) := [(32,74209),(32,122503),(32,96309),(32,71147),(32,93155),(32,137934),(32,67980),(32,133677),(32,65973),(32,130130),(32,42790),(32,63144),(32,103874),(32,81962),(32,101369),(32,79723),(32,78963),(32,117109),(32,76944),(32,75980),(32,37599),(32,55581),(32,73526),(32,54354),(32,71636),(32,70713),(32,122507),(32,103768),(32,51371),(32,67700),(32,67141),(32,82837)]
  have ok : pairChunksOK (packedRank rankData) 533974900 (812+1024) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q19Correction1024 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q19Correction3072 : pairedTerms (packedRank rankData) 533974900 812 3072 = 9463142 := by
  let rows : List (ℕ × ℕ) := [(32,49162),(32,64884),(32,48131),(32,63683),(32,62781),(32,62171),(32,61514),(32,30505),(32,45377),(32,44814),(32,74098),(32,44087),(32,72731),(32,43085),(32,71375),(32,70679),(32,42083),(32,41686),(32,68681),(32,40901),(32,54008),(32,80409),(32,53060),(32,52589),(32,52192),(32,51691),(32,51322),(32,38239),(32,50527),(32,37604),(32,62073),(32,49238)]
  have ok : pairChunksOK (packedRank rankData) 533974900 (812+2048) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q19Correction2048 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q19Correction4096 : pairedTerms (packedRank rankData) 533974900 812 4096 = 10740499 := by
  let rows : List (ℕ × ℕ) := [(32,36614),(32,84772),(32,11999),(32,47624),(32,47374),(32,46940),(32,46581),(32,57697),(32,34370),(32,22734),(32,56426),(32,56017),(32,55600),(32,11005),(32,54760),(32,21739),(32,43157),(32,42794),(32,31899),(32,63301),(32,20929),(32,31238),(32,31064),(32,61522),(32,40763),(32,20262),(32,40256),(32,20014),(32,59558),(32,29597),(32,19562),(32,29189)]
  have ok : pairChunksOK (packedRank rankData) 533974900 (812+3072) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q19Correction3072 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q19Correction5120 : pairedTerms (packedRank rankData) 533974900 812 5120 = 11828056 := by
  let rows : List (ℕ × ℕ) := [(32,48269),(32,47946),(32,47642),(32,37895),(32,28232),(32,37369),(32,37176),(32,18442),(32,36705),(32,27356),(32,27224),(32,35990),(32,35753),(32,26636),(32,17625),(32,52603),(32,43553),(32,34609),(32,25835),(32,34304),(32,34052),(32,16954),(32,25198),(32,50170),(32,33217),(32,24782),(32,24676),(32,32603),(32,32428),(32,56387),(32,32044),(32,23882)]
  have ok : pairChunksOK (packedRank rankData) 533974900 (812+4096) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q19Correction4096 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q19Correction6144 : pairedTerms (packedRank rankData) 533974900 812 6144 = 12648663 := by
  let rows : List (ℕ × ℕ) := [(32,15834),(32,15722),(32,15649),(32,38903),(32,38679),(32,23058),(32,30590),(32,15230),(32,37805),(32,22584),(32,37408),(32,29760),(32,37001),(32,44118),(32,14641),(32,14564),(32,28963),(32,14419),(32,14320),(32,42708),(32,21254),(32,14098),(32,28007),(32,27858),(32,27734),(32,27551),(32,27386),(32,20439),(32,27154),(32,27017),(32,26823),(32,13330)]
  have ok : pairChunksOK (packedRank rankData) 533974900 (812+5120) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q19Correction5120 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q19Correction7168 : pairedTerms (packedRank rankData) 533974900 812 7168 = 13349081 := by
  let rows : List (ℕ × ℕ) := [(32,39840),(32,33015),(32,19711),(32,19605),(32,12990),(32,19432),(32,19313),(32,25594),(32,31843),(32,12693),(32,18912),(32,25105),(32,18724),(32,6211),(32,18548),(32,18445),(32,30572),(32,24322),(32,36293),(32,30078),(32,17961),(32,17866),(32,29633),(32,23592),(32,17614),(32,11714),(32,17468),(32,17394),(32,34577),(32,11467),(32,22834),(32,17052)]
  have ok : pairChunksOK (packedRank rankData) 533974900 (812+6144) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q19Correction6144 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q19Correction8192 : pairedTerms (packedRank rankData) 533974900 812 8192 = 13936977 := by
  let rows : List (ℕ × ℕ) := [(32,16926),(32,11245),(32,16793),(32,27869),(32,16655),(32,22041),(32,10983),(32,27293),(32,16314),(32,32458),(32,16158),(32,10721),(32,21360),(32,10607),(32,21147),(32,10536),(32,15708),(32,20865),(32,15576),(32,15508),(32,25725),(32,20458),(32,25454),(32,25338),(32,15144),(32,15068),(32,24997),(32,19913),(32,9913),(32,14807),(32,24558),(32,9758)]
  have ok : pairChunksOK (packedRank rankData) 533974900 (812+7168) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q19Correction7168 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q19Correction9216 : pairedTerms (packedRank rankData) 533974900 812 9216 = 14449372 := by
  let rows : List (ℕ × ℕ) := [(32,19480),(32,24190),(32,4815),(32,14401),(32,23884),(32,14259),(32,23647),(32,14116),(32,14046),(32,18653),(32,18561),(32,9236),(32,22974),(32,22866),(32,22722),(32,13577),(32,18015),(32,4493),(32,8927),(32,26660),(32,8853),(32,17631),(32,17528),(32,17461),(32,17372),(32,17277),(32,17207),(32,12858),(32,21313),(32,8492),(32,8458),(32,8423)]
  have ok : pairChunksOK (packedRank rankData) 533974900 (812+8192) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q19Correction8192 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q19Correction10240 : pairedTerms (packedRank rankData) 533974900 812 10240 = 14869063 := by
  let rows : List (ℕ × ℕ) := [(32,8392),(32,20863),(32,16616),(32,16525),(32,20565),(32,8196),(32,12235),(32,20313),(32,16161),(32,20106),(32,8005),(32,7964),(32,11890),(32,15793),(32,15719),(32,11739),(32,7791),(32,11643),(32,15465),(32,19231),(32,7654),(32,15240),(32,11386),(32,11330),(32,3766),(32,18716),(32,18614),(32,7413),(32,11070),(32,14690),(32,7320),(32,7280)]
  have ok : pairChunksOK (packedRank rankData) 533974900 (812+9216) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q19Correction9216 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q19Correction11264 : pairedTerms (packedRank rankData) 533974900 812 11264 = 15235043 := by
  let rows : List (ℕ × ℕ) := [(32,18127),(32,10833),(32,10800),(32,21465),(32,3560),(32,10628),(32,14115),(32,10539),(32,13995),(32,10441),(32,10407),(32,6910),(32,13760),(32,17101),(32,10217),(32,6782),(32,10124),(32,10089),(32,6700),(32,10005),(32,13288),(32,6617),(32,9878),(32,13123),(32,16334),(32,6508),(32,12951),(32,16106),(32,12820),(32,12756),(32,9515),(32,9486)]
  have ok : pairChunksOK (packedRank rankData) 533974900 (812+10240) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q19Correction10240 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q19Correction12288 : pairedTerms (packedRank rankData) 533974900 812 12288 = 15563456 := by
  let rows : List (ℕ × ℕ) := [(32,9437),(32,9412),(32,15583),(32,6199),(32,6187),(32,15393),(32,12259),(32,9153),(32,6082),(32,12116),(32,12065),(32,12004),(32,11937),(32,11881),(32,14775),(32,8816),(32,14613),(32,8721),(32,8690),(32,11523),(32,8595),(32,5704),(32,11361),(32,11300),(32,2814),(32,11193),(32,11151),(32,11091),(32,13778),(32,8231),(32,10925),(32,5424)]
  have ok : pairChunksOK (packedRank rankData) 533974900 (812+11264) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q19Correction11264 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q19Correction13312 : pairedTerms (packedRank rankData) 533974900 812 13312 = 15828275 := by
  let rows : List (ℕ × ℕ) := [(32,10813),(32,10764),(32,10718),(32,5331),(32,10631),(32,5294),(32,7906),(32,10500),(32,5223),(32,10390),(32,7753),(32,10293),(32,7686),(32,5103),(32,7618),(32,5057),(32,10067),(32,5006),(32,14946),(32,12387),(32,9850),(32,7351),(32,7309),(32,4852),(32,9678),(32,14442),(32,4787),(32,2386),(32,9492),(32,9449),(32,9397),(32,2340)]
  have ok : pairChunksOK (packedRank rankData) 533974900 (812+12288) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q19Correction12288 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q19Correction14336 : pairedTerms (packedRank rankData) 533974900 812 14336 = 16056542 := by
  let rows : List (ℕ × ℕ) := [(32,6991),(32,6972),(32,4626),(32,9182),(32,2284),(32,4554),(32,11329),(32,2254),(32,11227),(32,8937),(32,6674),(32,6630),(32,6587),(32,13108),(32,4343),(32,8632),(32,6445),(32,6420),(32,8508),(32,10584),(32,8427),(32,8379),(32,6248),(32,10351),(32,4118),(32,8193),(32,6126),(32,4063),(32,2025),(32,10072),(32,6010),(32,7968)]
  have ok : pairChunksOK (packedRank rankData) 533974900 (812+13312) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q19Correction13312 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q19Correction15360 : pairedTerms (packedRank rankData) 533974900 812 15360 = 16257541 := by
  let rows : List (ℕ × ℕ) := [(32,5947),(32,5924),(32,7842),(32,7804),(32,9707),(32,7718),(32,5763),(32,9547),(32,3796),(32,9435),(32,5621),(32,3731),(32,5570),(32,5537),(32,5507),(32,9119),(32,9076),(32,0),(32,10798),(32,7148),(32,8878),(32,1766),(32,5270),(32,8716),(32,5199),(32,5164),(32,5137),(32,1701),(32,10161),(32,6730),(32,5019),(32,1668)]
  have ok : pairChunksOK (packedRank rankData) 533974900 (812+14336) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q19Correction14336 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q19Correction16384 : pairedTerms (packedRank rankData) 533974900 812 16384 = 16409966 := by
  let rows : List (ℕ × ℕ) := [(32,6620),(32,6567),(32,4901),(32,1629),(32,3240),(32,8048),(32,3203),(32,6352),(32,6313),(32,4702),(32,3118),(32,4643),(32,4619),(32,4586),(32,6077),(32,4527),(32,6000),(32,4476),(32,2972),(32,2957),(32,5880),(32,1460),(32,7268),(32,5770),(32,2869),(32,5710),(32,7090),(32,4230),(32,4194),(32,4168),(32,2758),(32,5478)]
  have ok : pairChunksOK (packedRank rankData) 533974900 (812+15360) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q19Correction15360 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q19Correction17408 : pairedTerms (packedRank rankData) 533974900 812 17408 = 16541400 := by
  let rows : List (ℕ × ℕ) := [(32,4085),(32,4062),(32,1345),(32,5349),(32,5309),(32,5272),(32,6540),(32,3892),(32,5161),(32,5129),(32,2546),(32,5059),(32,5031),(32,2499),(32,3723),(32,3700),(32,3671),(32,3641),(32,3621),(32,2401),(32,4776),(32,2368),(32,7056),(32,3502),(32,5800),(32,1153),(32,5720),(32,3405),(32,3384),(32,5605),(32,2220),(32,4409)]
  have ok : pairChunksOK (packedRank rankData) 533974900 (812+16384) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q19Correction16384 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q19Correction18432 : pairedTerms (packedRank rankData) 533974900 812 18432 = 16633983 := by
  let rows : List (ℕ × ℕ) := [(32,4372),(32,3260),(32,6446),(32,2128),(32,4229),(32,2099),(32,5209),(32,3105),(32,3079),(32,4072),(32,2023),(32,3009),(32,996),(32,1975),(32,2933),(32,3868),(32,2876),(32,2853),(32,1890),(32,1876),(32,934),(32,4628),(32,918),(32,2741),(32,2716),(32,2692),(32,3556),(32,885),(32,2625),(32,1739),(32,3447),(32,3404)]
  have ok : pairChunksOK (packedRank rankData) 533974900 (812+17408) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q19Correction17408 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q19Correction19456 : pairedTerms (packedRank rankData) 533974900 812 19456 = 16712362 := by
  let rows : List (ℕ × ℕ) := [(32,3357),(32,1662),(32,2479),(32,0),(32,4890),(32,4822),(32,3181),(32,3932),(32,2338),(32,3090),(32,2297),(32,2274),(32,0),(32,2247),(32,2969),(32,2927),(32,2176),(32,2863),(32,1417),(32,2109),(32,2082),(32,2062),(32,3397),(32,2670),(32,1975),(32,2605),(32,1931),(32,2552),(32,2527),(32,2494),(32,1840),(32,1214)]
  have ok : pairChunksOK (packedRank rankData) 533974900 (812+18432) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q19Correction18432 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q19Correction20480 : pairedTerms (packedRank rankData) 533974900 812 20480 = 16761797 := by
  let rows : List (ℕ × ℕ) := [(32,1804),(32,1189),(32,3515),(32,1732),(32,1711),(32,1692),(32,1665),(32,1648),(32,2165),(32,536),(32,1585),(32,1564),(32,1030),(32,1020),(32,2513),(32,2469),(32,1455),(32,0),(32,1421),(32,2322),(32,1372),(32,1362),(32,1336),(32,2622),(32,1283),(32,422),(32,1250),(32,2047),(32,2001),(32,1176),(32,387),(32,1141)]
  have ok : pairChunksOK (packedRank rankData) 533974900 (812+19456) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q19Correction19456 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q19Correction21504 : pairedTerms (packedRank rankData) 533974900 812 21504 = 16791317 := by
  let rows : List (ℕ × ℕ) := [(32,1494),(32,735),(32,1084),(32,1771),(32,347),(32,684),(32,1680),(32,1317),(32,1599),(32,1561),(32,615),(32,1196),(32,587),(32,1152),(32,846),(32,1098),(32,538),(32,1314),(32,763),(32,494),(32,728),(32,477),(32,936),(32,907),(32,1095),(32,844),(32,812),(32,586),(32,376),(32,361),(32,1028),(32,495)]
  have ok : pairChunksOK (packedRank rankData) 533974900 (812+20480) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q19Correction20480 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q19Correction22296 : pairedTerms (packedRank rankData) 533974900 812 22296 = 16797332 := by
  let rows : List (ℕ × ℕ) := [(32,158),(32,460),(32,585),(32,276),(32,400),(32,378),(32,242),(32,569),(32,108),(32,304),(32,377),(32,413),(32,302),(32,212),(32,259),(32,177),(32,107),(32,151),(32,126),(32,72),(32,95),(32,102),(32,87),(32,51),(24,4)]
  have ok : pairChunksOK (packedRank rankData) 533974900 (812+21504) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=792) rows q19Correction21504 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q19_partner_endpoint : Nat.count Nat.Prime 533974901 = 28048456 := by
  let rank := packedRank rankData
  have reads : ∀ z < 1262592, rank z = Nat.count Nat.Prime z := fun z hz => unifiedRank_sound z (by omega)
  have cut : Nat.count Nat.Prime 812 = 141 :=
    (reads 812 (by decide)).symm.trans (by decide +kernel : packedRank rankData 812 = 141)
  have sum := (pairedTerms_sum (packedRank rankData) 533974900 812 22296).symm.trans q19Correction22296
  have p := @rank_interval_transfer 533974900 812 22296 1262592 16797332 rank
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) reads sum
  exact @count_from_meissel_values 811 533974900 44845648 141 16797332 28048456
    (by decide) (by decide) (by decide) q19Survivors cut p (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q20Base : aboveWheel cut4 1418926806 = 324326127 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q20At12 : aboveWheel cut12 1418926806 = 211024220 := by
  let rows : List PhiRow := [(11,29484193,29484193),(13,24948164,22680149),(17,19078007,16009517),(19,17069796,13481697),(23,14101136,10550898),(29,11183659,8004130),(31,10462133,7229530),(37,8765571,5861793)]
  have ok : phiRowsOK cut4 1418926806 (cut4.take 0) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut4) (trail:=cut4.take 0) (initial:=324326127) rows q20Base ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q20At20 : aboveWheel cut20 1418926806 = 181336685 := by
  let rows : List PhiRow := [(41,5146952,5146952),(43,4907558,4787870),(47,4489899,4278512),(53,3981608,3713376),(59,3576694,3272712),(61,3459434,3111654),(67,3149634,2786405),(71,2972189,2590054)]
  have ok : phiRowsOK cut12 1418926806 (cut12.take 0) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut12) (trail:=cut12.take 0) (initial:=211024220) rows q20At12 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q20At32 : aboveWheel cut32 1418926806 = 160332755 := by
  let rows : List PhiRow := [(73,2483498,2483498),(79,2294867,2263369),(83,2184266,2127006),(89,2037004,1959787),(97,1869003,1778099),(101,1794963,1690250),(103,1760111,1641215),(107,1694306,1564818),(109,1663221,1522042),(113,1604361,1455054),(127,1427507,1283718),(131,1383913,1235074)]
  have ok : phiRowsOK cut20 1418926806 (cut20.take 0) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut20.take 0) (initial:=181336685) rows q20At20 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q20At44 : aboveWheel cut44 1418926806 = 148878073 := by
  let rows : List PhiRow := [(137,1323336,1172400),(139,1304283,1147437),(149,1216741,1063210),(151,1200650,1042410),(157,1154775,996302),(163,1112270,953851),(167,1085637,925580),(173,1047992,888408),(179,1012872,853919),(181,1001692,839914),(191,949264,791732),(193,939429,779519)]
  have ok : phiRowsOK cut20 1418926806 (cut32.take 12) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut32.take 12) (initial:=160332755) rows q20At32 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q20At52 : aboveWheel cut52 1418926806 = 143493005 := by
  let cert : List (PhiRow × List ℕ) := [((197,920366,759783),[842927,794437,759783]),((199,911113,748354),[834457,786471,752153,748354]),((211,859298,702146),[787073,741804,709325,702146]),((223,813089,661118),[744794,701957,671139,661118]),((227,798774,646414),[731706,689622,659306,646414]),((229,791797,637822),[725314,683610,653544,637822]),((233,778202,623958),[712880,671888,642310,623958]),((239,758676,605473),[695025,655044,626163,605473])]
  have ok : checkedPhiRows cut20 1418926806 (cut44.take 24) cert := by
    dsimp only [cert]
    iterate 8
      apply checkedPhiRows_cons
      · decide
      · decide +kernel
      · repeat' (apply phiSegments_cons; · decide +kernel)
        rfl
      · decide +kernel
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut44.take 24) (initial:=148878073)
    (cert.map Prod.fst) q20At44 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q20At60 : aboveWheel cut60 1418926806 = 139178508 := by
  let cert : List (PhiRow × List ℕ) := [((241,752384,597729),[689266,649604,620952,597729]),((251,722422,571230),[661860,623789,596181,573789,571230]),((257,705576,555420),[646455,609267,582263,560337,555420]),((263,689490,540376),[631738,595394,568967,547496,540376]),((269,674117,526029),[617670,582135,556253,535221,526029]),((271,669152,519960),[613135,577846,552125,531236,519960]),((277,654651,506526),[599873,565347,540149,519675,506526]),((281,645350,497227),[591353,557311,532448,512240,497227])]
  have ok : checkedPhiRows cut20 1418926806 (cut52.take 32) cert := by
    dsimp only [cert]
    iterate 8
      apply checkedPhiRows_cons
      · decide
      · decide +kernel
      · repeat' (apply phiSegments_cons; · decide +kernel)
        rfl
      · decide +kernel
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut52.take 32) (initial:=143493005)
    (cert.map Prod.fst) q20At52 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q20At68 : aboveWheel cut68 1418926806 = 135644431 := by
  let cert : List (PhiRow × List ℕ) := [((283,640784,491689),[587178,553366,528674,508599,491689]),((293,618930,472814),[567178,534502,510564,491111,474727,472814]),((307,590726,449254),[541362,510167,487215,468577,452868,449254]),((311,583137,441732),[534409,503616,480931,462509,446984,441732]),((313,579411,437233),[530999,500393,477843,459543,444099,437233]),((317,572104,430048),[524315,494096,471810,453710,438442,430048]),((331,547915,410061),[502175,473205,451764,434356,419673,410061]),((337,538174,401246),[493264,464812,443726,426593,412152,401246])]
  have ok : checkedPhiRows cut20 1418926806 (cut60.take 40) cert := by
    dsimp only [cert]
    iterate 8
      apply checkedPhiRows_cons
      · decide
      · decide +kernel
      · repeat' (apply phiSegments_cons; · decide +kernel)
        rfl
      · decide +kernel
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut60.take 40) (initial:=139178508)
    (cert.map Prod.fst) q20At60 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q20At76 : aboveWheel cut76 1418926806 = 132715099 := by
  let cert : List (PhiRow × List ℕ) := [((347,522678,388158),[479093,451426,430891,414212,400163,388158]),((349,519676,384548),[476328,448815,428393,411801,397826,385886,384548]),((353,513790,378800),[470949,443733,423510,407089,393262,381446,378800]),((359,505223,371117),[463106,436344,416428,400254,386641,375011,371117]),((367,494218,361661),[453024,426820,407302,391446,378105,366719,361661]),((373,486282,354524),[445741,419938,400707,385083,371932,360709,354524]),((379,478588,347682),[438715,413307,394364,378954,365992,354938,347682]),((383,473587,342842),[434134,408985,390226,374951,362115,351166,342842])]
  have ok : checkedPhiRows cut20 1418926806 (cut68.take 48) cert := by
    dsimp only [cert]
    iterate 8
      apply checkedPhiRows_cons
      · decide
      · decide +kernel
      · repeat' (apply phiSegments_cons; · decide +kernel)
        rfl
      · decide +kernel
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut68.take 48) (initial:=135644431)
    (cert.map Prod.fst) q20At68 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q20At84 : aboveWheel cut84 1418926806 = 130203554 := by
  let cert : List (PhiRow × List ℕ) := [((389,466286,336358),[427451,402673,384164,369102,356454,345668,336358]),((397,456901,328389),[418842,394549,376381,361598,349175,338577,329453,328389]),((401,452345,324022),[414686,390622,372607,357966,345653,335147,326107,324022]),((409,443520,316635),[406610,383007,365329,350955,338873,328555,319681,316635]),((419,432941,307976),[396911,373848,356543,342491,330673,320583,311911,307976]),((421,430893,305555),[395042,372078,354849,340851,329083,319032,310403,305555]),((431,420906,297451),[385902,363444,346577,332880,321379,311537,303104,297451]),((433,418968,295159),[384120,361766,344973,331332,319876,310069,301675,295159])]
  have ok : checkedPhiRows cut20 1418926806 (cut76.take 56) cert := by
    dsimp only [cert]
    iterate 8
      apply checkedPhiRows_cons
      · decide
      · decide +kernel
      · repeat' (apply phiSegments_cons; · decide +kernel)
        rfl
      · decide +kernel
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut76.take 56) (initial:=132715099)
    (cert.map Prod.fst) q20At76 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q20At92 : aboveWheel cut92 1418926806 = 127997243 := by
  let cert : List (PhiRow × List ℕ) := [((439,413235,290190),[378875,356812,340229,326753,315441,305763,297483,290190]),((443,409506,286663),[375468,353592,337138,323766,312550,302951,294740,287509,286663]),((449,404047,281886),[370450,348844,332587,319371,308289,298806,290697,283552,281886]),((457,396968,276058),[363964,342730,326723,313726,302830,293505,285529,278504,276058]),((461,393540,272824),[360825,339761,323870,310977,300158,290907,282997,276027,272824]),((463,391835,270835),[359261,338269,322442,309597,298823,289608,281738,274795,270835]),((467,388478,267719),[356197,335382,319683,306943,296250,287106,279294,272404,267719]),((479,378759,260136),[347294,326988,311642,299189,288735,279806,272177,265452,260136])]
  have ok : checkedPhiRows cut20 1418926806 (cut84.take 64) cert := by
    dsimp only [cert]
    iterate 8
      apply checkedPhiRows_cons
      · decide
      · decide +kernel
      · repeat' (apply phiSegments_cons; · decide +kernel)
        rfl
      · decide +kernel
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut84.take 64) (initial:=130203554)
    (cert.map Prod.fst) q20At84 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q20At100 : aboveWheel cut100 1418926806 = 126062887 := by
  let cert : List (PhiRow × List ℕ) := [((487,372549,255086),[341601,321616,306495,294231,283930,275148,267629,261015,255086]),((491,369530,252301),[338825,319002,303988,291827,281596,272883,265427,258866,252989,252301]),((499,363597,247522),[333405,313872,299083,287108,277034,268458,261118,254655,248864,247522]),((503,360713,244848),[330753,311364,296689,284802,274798,266278,258994,252579,246832,244848]),((509,356466,241240),[326857,307680,293154,281388,271490,263065,255856,249511,243839,241240]),((521,348271,234966),[319351,300584,286367,274855,265162,256926,249872,243665,238113,234966]),((523,346944,233455),[318133,299440,285269,273788,264127,255926,248895,242713,237184,233455]),((541,335401,224938),[307552,289438,275696,264562,255195,247242,240437,234458,229117,224938])]
  have ok : checkedPhiRows cut20 1418926806 (cut92.take 72) cert := by
    dsimp only [cert]
    iterate 8
      apply checkedPhiRows_cons
      · decide
      · decide +kernel
      · repeat' (apply phiSegments_cons; · decide +kernel)
        rfl
      · decide +kernel
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut92.take 72) (initial:=127997243)
    (cert.map Prod.fst) q20At92 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q20At108 : aboveWheel cut108 1418926806 = 124375373 := by
  let cert : List (PhiRow × List ℕ) := [((547,331734,221876),[304192,286263,272660,261631,252356,244483,237752,231840,226559,221876]),((557,325778,217254),[298743,281106,267721,256871,247755,240017,233393,227572,222382,217785,217254]),((563,322308,214378),[295564,278103,264839,254091,245071,237416,230853,225099,219972,215417,214378]),((569,318926,211580),[292453,275166,262031,251386,242444,234865,228372,222671,217604,213106,211580]),((571,317808,210318),[291423,274191,261099,250494,241585,234026,227550,221871,216817,212333,210318]),((577,314497,207611),[288393,271332,258374,247871,239049,231562,225146,219527,214525,210092,207611]),((587,309154,203523),[283500,266696,253930,243584,234916,227544,221231,215709,210789,206432,203523]),((593,306032,200974),[280631,263988,251351,241097,232508,225205,218963,213494,208620,204308,200974])]
  have ok : checkedPhiRows cut20 1418926806 (cut100.take 80) cert := by
    dsimp only [cert]
    iterate 8
      apply checkedPhiRows_cons
      · decide
      · decide +kernel
      · repeat' (apply phiSegments_cons; · decide +kernel)
        rfl
      · decide +kernel
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut100.take 80) (initial:=126062887)
    (cert.map Prod.fst) q20At100 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q20At116 : aboveWheel cut116 1418926806 = 122842972 := by
  let cert : List (PhiRow × List ℕ) := [((599,302960,198476),[277821,261335,248818,238655,230144,222912,216728,211315,206493,202219,198476]),((601,301948,197353),[276889,260453,247972,237842,229362,222152,215984,210588,205784,201523,197792,197353]),((607,298980,194948),[274164,257882,245510,235477,227075,219936,213829,208486,203723,199505,195811,194948]),((613,296060,192594),[271495,255356,243092,233141,224820,217748,211704,206415,201698,197524,193869,192594]),((617,294136,190906),[269735,253703,241510,231622,223345,216313,210303,205047,200358,196209,192583,190906]),((619,293196,189867),[268874,252880,240721,230856,222609,215597,209603,204363,199696,195562,191947,189867]),((631,287628,185796),[263765,248063,236127,226432,218328,211435,205544,200407,195825,191771,188229,185796]),((641,283147,182461),[259660,244175,232403,222844,214864,208072,202272,197207,192698,188709,185225,182461])]
  have ok : checkedPhiRows cut20 1418926806 (cut108.take 88) cert := by
    dsimp only [cert]
    iterate 8
      apply checkedPhiRows_cons
      · decide
      · decide +kernel
      · repeat' (apply phiSegments_cons; · decide +kernel)
        rfl
      · decide +kernel
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut108.take 88) (initial:=124375373)
    (cert.map Prod.fst) q20At108 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q20At124 : aboveWheel cut124 1418926806 = 121442137 := by
  let cert : List (PhiRow × List ℕ) := [((643,282266,181511),[258851,243419,231677,222144,214183,207411,201628,196578,192082,188105,184632,181511]),((647,280521,180012),[257257,241917,230235,220760,212845,206108,200362,195346,190879,186927,183477,180376,180012]),((653,277954,177982),[254894,239688,228104,218708,210858,204184,198493,193519,189092,185173,181761,178699,177982]),((659,275428,175981),[252574,237489,226009,216694,208909,202281,196644,191716,187331,183450,180068,177035,175981]),((661,274598,175102),[251811,236772,225324,216034,208270,201664,196040,191128,186759,182888,179518,176494,175102]),((673,269699,171606),[247329,232527,221265,212129,204494,198012,192484,187659,183359,179560,176256,173302,171606]),((677,268114,170240),[245871,231142,219933,210845,203253,196802,191310,186514,182240,178463,175184,172248,170240]),((683,265757,168401),[243716,229104,217982,208972,201446,195048,189594,184837,180604,176862,173614,170708,168401])]
  have ok : checkedPhiRows cut20 1418926806 (cut116.take 96) cert := by
    dsimp only [cert]
    iterate 8
      apply checkedPhiRows_cons
      · decide
      · decide +kernel
      · repeat' (apply phiSegments_cons; · decide +kernel)
        rfl
      · decide +kernel
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut116.take 96) (initial:=122842972)
    (cert.map Prod.fst) q20At116 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q20At132 : aboveWheel cut132 1418926806 = 120174907 := by
  let cert : List (PhiRow × List ℕ) := [((691,262689,166113),[240904,226446,215440,206529,199083,192751,187359,182655,178468,174772,171569,168699,166113]),((701,258944,163412),[237467,223197,212338,203539,196193,189946,184642,180000,175875,172234,169083,166261,163712,163412]),((709,256029,161231),[234789,220675,209918,201217,193938,187752,182501,177916,173830,170233,167122,164336,161816,161231]),((719,252472,158678),[231517,217587,206970,198379,191195,185089,179912,175388,171361,167813,164754,162014,159533,158678]),((727,249694,156652),[228976,215182,204671,196171,189055,183019,177893,173421,169442,165940,162921,160213,157765,156652]),((733,247663,155096),[227113,213421,202991,194556,187496,181510,176422,171984,168035,164562,161570,158882,156455,155096]),((739,245653,153567),[225261,211675,201319,192948,185940,180004,174955,170554,166634,163194,160229,157566,155159,153567]),((743,244335,152481),[224056,210532,200224,191894,184918,179014,173995,169614,165718,162298,159350,156699,154308,152481])]
  have ok : checkedPhiRows cut20 1418926806 (cut124.take 104) cert := by
    dsimp only [cert]
    iterate 8
      apply checkedPhiRows_cons
      · decide
      · decide +kernel
      · repeat' (apply phiSegments_cons; · decide +kernel)
        rfl
      · decide +kernel
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut124.take 104) (initial:=121442137)
    (cert.map Prod.fst) q20At124 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q20At140 : aboveWheel cut140 1418926806 = 119014039 := by
  let cert : List (PhiRow × List ℕ) := [((751,241739,150596),[221669,208283,198071,189815,182912,177066,172102,167768,163911,160532,157621,155002,152640,150596]),((757,239816,149151),[219907,206622,196482,188290,181440,175631,170706,166402,162579,159228,156346,153745,151406,149387,149151]),((761,238547,148120),[218749,205530,195440,187291,180471,174688,169792,165510,161710,158378,155507,152921,150596,148588,148120]),((769,236064,146320),[216468,203373,193374,185300,178544,172825,167970,163731,159971,156678,153840,151283,148988,147008,146320]),((773,234860,145349),[215364,202324,192375,184344,177623,171929,167099,162885,159144,155869,153047,150500,148223,146253,145349]),((787,230684,142517),[211523,198691,188898,180995,174388,168791,164040,159896,156225,153015,150251,147755,145536,143603,142517]),((797,227797,140540),[208880,196197,186511,178701,172166,166648,161955,157865,154243,151080,148349,145888,143709,141805,140540]),((809,224425,138275),[205792,193279,183726,176019,169577,164134,159513,155480,151915,148807,146116,143695,141566,139700,138275])]
  have ok : checkedPhiRows cut20 1418926806 (cut132.take 112) cert := by
    dsimp only [cert]
    iterate 8
      apply checkedPhiRows_cons
      · decide
      · decide +kernel
      · repeat' (apply phiSegments_cons; · decide +kernel)
        rfl
      · decide +kernel
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut132.take 112) (initial:=120174907)
    (cert.map Prod.fst) q20At132 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q20At148 : aboveWheel cut148 1418926806 = 117945025 := by
  let cert : List (PhiRow × List ℕ) := [((811,223872,137730),[205289,192804,183272,175582,169152,163720,159107,155082,151523,148421,145737,143325,141201,139341,137730]),((821,221154,135872),[202788,190440,181009,173409,167048,161675,157122,153151,149637,146579,143929,141552,139463,137635,136054,135872]),((823,220609,135358),[202286,189969,180560,172977,166630,161268,156723,152761,149254,146210,143565,141196,139115,137291,135715,135358]),((827,219536,134541),[201306,189042,179673,172129,165816,160485,155965,152020,148534,145504,142871,140517,138448,136634,135070,134541]),((829,219020,134058),[200831,188592,179243,171719,165421,160103,155593,151654,148176,145152,142528,140182,138119,136312,134751,134058]),((839,216412,132275),[198431,186325,177079,169635,163403,158146,153685,149796,146366,143377,140781,138471,136432,134656,133122,132275]),((853,212865,129961),[195171,183255,174160,166820,160688,155512,151120,147293,143919,140983,138433,136173,134173,132443,130941,129961]),((857,211872,129219),[194259,182394,173338,166030,159922,154777,150406,146597,143243,140327,137788,135545,133551,131833,130342,129219])]
  have ok : checkedPhiRows cut20 1418926806 (cut140.take 120) cert := by
    dsimp only [cert]
    iterate 8
      apply checkedPhiRows_cons
      · decide
      · decide +kernel
      · repeat' (apply phiSegments_cons; · decide +kernel)
        rfl
      · decide +kernel
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut140.take 120) (initial:=119014039)
    (cert.map Prod.fst) q20At140 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q20At156 : aboveWheel cut156 1418926806 = 116946552 := by
  let cert : List (PhiRow × List ℕ) := [((859,211378,128761),[193806,181966,172926,165631,159532,154403,150035,146235,142889,139977,137447,135211,133223,131511,130025,128761]),((863,210397,128024),[192898,181110,172112,164846,158780,153667,149321,145541,142212,139313,136798,134579,132600,130901,129424,128170,128024]),((877,207036,125847),[189817,178202,169329,162170,156195,151153,146879,143158,139890,137044,134570,132398,130456,128793,127349,126128,125847]),((881,206104,125168),[188973,177402,168569,161435,155485,150470,146214,142510,139260,136423,133964,131807,129876,128222,126791,125577,125168]),((883,205637,124757),[188544,176996,168180,161065,155126,150117,145869,142176,138933,136103,133653,131502,129577,127931,126507,125295,124757]),((887,204712,124051),[187683,176184,167403,160316,154400,149411,145178,141502,138273,135458,133019,130881,128967,127325,125911,124714,124051]),((907,200206,121250),[183560,172283,163688,156748,150962,146081,141941,138347,135193,132440,130069,127980,126125,124536,123171,122011,121250]),((911,199330,120615),[182758,171529,162968,156057,150296,145437,141314,137737,134599,131855,129501,127422,125577,123995,122640,121486,120615])]
  have ok : checkedPhiRows cut20 1418926806 (cut148.take 128) cert := by
    dsimp only [cert]
    iterate 8
      apply checkedPhiRows_cons
      · decide
      · decide +kernel
      · repeat' (apply phiSegments_cons; · decide +kernel)
        rfl
      · decide +kernel
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut148.take 128) (initial:=117945025)
    (cert.map Prod.fst) q20At148 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q20At164 : aboveWheel cut164 1418926806 = 116019390 := by
  let cert : List (PhiRow × List ℕ) := [((919,197596,119459),[181158,170018,161527,154666,148944,144129,140037,136494,133389,130670,128342,126283,124464,122904,121564,120429,119459]),((929,195477,118117),[179221,168184,159779,152983,147328,142562,138514,135010,131946,129258,126965,124927,123138,121599,120283,119171,118222,118117]),((937,193820,117038),[177701,166748,158400,151663,146057,141333,137318,133850,130813,128146,125877,123860,122092,120573,119278,118179,117244,117038]),((941,193002,116445),[176946,166030,157717,151005,145420,140711,136715,133264,130240,127588,125334,123325,121567,120054,118767,117673,116747,116445]),((947,191780,115614),[175823,164976,156709,150037,144484,139799,135824,132393,129385,126746,124507,122515,120773,119273,117999,116915,116001,115614]),((953,190568,114801),[174707,163914,155696,149064,143544,138890,134942,131536,128547,125926,123709,121727,119998,118511,117249,116177,115271,114801]),((967,187814,113119),[172181,161527,153420,146879,141438,136849,132964,129609,126668,124087,121904,119962,118263,116813,115576,114531,113651,113119]),((971,187034,112569),[171462,160846,152773,146252,140836,136262,132391,129046,126120,123550,121373,119443,117755,116316,115087,114047,113176,112569])]
  have ok : checkedPhiRows cut20 1418926806 (cut156.take 136) cert := by
    dsimp only [cert]
    iterate 8
      apply checkedPhiRows_cons
      · decide
      · decide +kernel
      · repeat' (apply phiSegments_cons; · decide +kernel)
        rfl
      · decide +kernel
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut156.take 136) (initial:=116946552)
    (cert.map Prod.fst) q20At156 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q20At172 : aboveWheel cut172 1418926806 = 115147318 := by
  let cert : List (PhiRow × List ℕ) := [((977,185887,111822),[170405,159855,151826,145340,139955,135407,131557,128238,125329,122781,120621,118709,117034,115607,114386,113356,112496,111822]),((983,184762,111087),[169373,158870,150892,144445,139087,134566,130736,127439,124547,122016,119872,117976,116312,114899,113690,112674,111818,111157,111087]),((991,183266,110140),[167995,157572,149653,143255,137932,133445,129653,126387,123514,121006,118877,117002,115356,113959,112766,111761,110921,110276,110140]),((997,182164,109419),[166982,156612,148736,142369,137076,132617,128844,125596,122740,120248,118132,116275,114639,113252,112070,111078,110253,109614,109419]),((1009,180005,108137),[165006,154755,146959,140666,135438,131028,127299,124096,121275,118819,116731,114903,113295,111930,110773,109799,108997,108379,108137]),((1013,179295,107697),[164358,154149,146379,140108,134898,130510,126799,123611,120803,118361,116280,114465,112865,111511,110361,109393,108597,107989,107697]),((1019,178232,107006),[163375,153216,145485,139248,134069,129705,126013,122843,120049,117625,115559,113754,112165,110822,109680,108725,107940,107343,107006]),((1021,177891,106764),[163063,152922,145206,138978,133806,129450,125768,122604,119814,117397,115338,113536,111953,110614,109475,108522,107742,107148,106764])]
  have ok : checkedPhiRows cut20 1418926806 (cut164.take 144) cert := by
    dsimp only [cert]
    iterate 8
      apply checkedPhiRows_cons
      · decide
      · decide +kernel
      · repeat' (apply phiSegments_cons; · decide +kernel)
        rfl
      · decide +kernel
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut164.take 144) (initial:=116019390)
    (cert.map Prod.fst) q20At164 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q20At180 : aboveWheel cut180 1418926806 = 114316649 := by
  let cert : List (PhiRow × List ℕ) := [((1031,176180,105727),[161490,151438,143784,137615,132492,128171,124522,121393,118630,116239,114203,112422,110862,109544,108419,107482,106723,106149,105727]),((1033,175830,105486),[161164,151131,143496,137338,132228,127919,124274,121151,118392,116007,113977,112203,110647,109332,108213,107279,106523,105953,105532,105486]),((1039,174817,104857),[160235,150251,142658,136532,131450,127158,123538,120436,117694,115324,113306,111546,110002,108701,107592,106670,105923,105363,104946,104857]),((1049,173161,103862),[158701,148806,141281,135206,130169,125921,122342,119262,116546,114206,112214,110475,108955,107670,106576,105668,104938,104397,103986,103862]),((1051,172828,103640),[158395,148518,141009,134946,129917,125675,122101,119030,116320,113987,111999,110263,108748,107465,106376,105470,104745,104206,103796,103640]),((1061,171207,102688),[156907,147115,139672,133663,128677,124469,120930,117888,115202,112893,110931,109214,107721,106454,105381,104494,103784,103259,102862,102688]),((1063,170880,102483),[156613,146840,139407,133409,128433,124234,120704,117668,114988,112684,110729,109015,107526,106262,105191,104308,103600,103079,102684,102483]),((1069,169918,101926),[155734,146012,138614,132651,127702,123526,120015,116999,114335,112051,110110,108405,106927,105674,104613,103745,103045,102534,102147,101926])]
  have ok : checkedPhiRows cut20 1418926806 (cut172.take 152) cert := by
    dsimp only [cert]
    iterate 8
      apply checkedPhiRows_cons
      · decide
      · decide +kernel
      · repeat' (apply phiSegments_cons; · decide +kernel)
        rfl
      · decide +kernel
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut172.take 152) (initial:=115147318)
    (cert.map Prod.fst) q20At172 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q20At188 : aboveWheel cut188 1418926806 = 113524909 := by
  let cert : List (PhiRow × List ℕ) := [((1087,167107,100309),[153148,143567,136281,130412,125541,121435,117984,115016,112398,110157,108259,106591,105145,103921,102889,102052,101386,100894,100533,100309]),((1091,166498,99951),[152592,143048,135785,129936,125079,120986,117548,114590,111983,109751,107862,106201,104766,103548,102525,101694,101035,100544,100190,99968,99951]),((1093,166203,99771),[152320,142793,135539,129699,124853,120769,117335,114382,111779,109549,107665,106008,104576,103361,102340,101516,100861,100373,100022,99803,99771]),((1097,165591,99419),[151755,142260,135033,129220,124389,120319,116900,113958,111366,109146,107269,105620,104192,102986,101969,101150,100502,100018,99674,99462,99419]),((1103,164689,98904),[150921,141482,134291,128506,123701,119654,116255,113329,110753,108547,106682,105047,103632,102434,101427,100616,99975,99495,99159,98955,98904]),((1109,163801,98394),[150105,140709,133554,127795,123015,118984,115604,112694,110136,107943,106089,104470,103065,101877,100883,100082,99452,98980,98650,98450,98394]),((1117,162627,97743),[149038,139707,132591,126865,122114,118113,114760,111872,109334,107159,105324,103719,102332,101154,100171,99384,98769,98301,97986,97799,97743]),((1123,161762,97249),[148249,138951,131874,126178,121448,117468,114137,111262,108742,106577,104754,103163,101782,100614,99639,98862,98255,97794,97485,97305,97249])]
  have ok : checkedPhiRows cut20 1418926806 (cut180.take 160) cert := by
    dsimp only [cert]
    iterate 8
      apply checkedPhiRows_cons
      · decide
      · decide +kernel
      · repeat' (apply phiSegments_cons; · decide +kernel)
        rfl
      · decide +kernel
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut180.take 160) (initial:=114316649)
    (cert.map Prod.fst) q20At180 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q20Cut : orderedPrimes 1123 = cut188++wheelBasis := by
  have s0 := ordered_extend 811 30
  have v0 : advanceCut 811 30 = [839,829,827,823,821] := by decide +kernel
  rw [v0, q19Cut] at s0
  have s1 := ordered_extend 841 30
  have v1 : advanceCut 841 30 = [863,859,857,853] := by decide +kernel
  rw [v1, s0] at s1
  have s2 := ordered_extend 871 30
  have v2 : advanceCut 871 30 = [887,883,881,877] := by decide +kernel
  rw [v2, s1] at s2
  have s3 := ordered_extend 901 30
  have v3 : advanceCut 901 30 = [929,919,911,907] := by decide +kernel
  rw [v3, s2] at s3
  have s4 := ordered_extend 931 30
  have v4 : advanceCut 931 30 = [953,947,941,937] := by decide +kernel
  rw [v4, s3] at s4
  have s5 := ordered_extend 961 30
  have v5 : advanceCut 961 30 = [991,983,977,971,967] := by decide +kernel
  rw [v5, s4] at s5
  have s6 := ordered_extend 991 30
  have v6 : advanceCut 991 30 = [1021,1019,1013,1009,997] := by decide +kernel
  rw [v6, s5] at s6
  have s7 := ordered_extend 1021 30
  have v7 : advanceCut 1021 30 = [1051,1049,1039,1033,1031] := by decide +kernel
  rw [v7, s6] at s7
  have s8 := ordered_extend 1051 30
  have v8 : advanceCut 1051 30 = [1069,1063,1061] := by decide +kernel
  rw [v8, s7] at s8
  have s9 := ordered_extend 1081 30
  have v9 : advanceCut 1081 30 = [1109,1103,1097,1093,1091,1087] := by decide +kernel
  rw [v9, s8] at s9
  have s10 := ordered_extend 1111 12
  have v10 : advanceCut 1111 12 = [1123,1117] := by decide +kernel
  rw [v10, s9] at s10
  exact s10

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q20Survivors : roughCount 1123 1418926806 = 113524909 := by
  have valid := ordered_valid 1123
  have pr := fun p h => ((in_ordered 1123 p).mp h).1
  have count := phiEval_sound _ valid.2 pr 1418926806
  rw [ordered_set, survivors_at_cutoff (by decide : 0 < 1418926806)] at count
  rw [←count, ←shortPhi_correct _ valid.1 valid.2 pr, q20Cut, ←aboveWheel_eq]
  exact q20At188

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q20Correction1024 : pairedTerms (packedRank rankData) 1418926806 1124 1024 = 9583409 := by
  let rows : List (ℕ × ℕ) := [(32,286715),(32,372979),(32,364226),(32,445584),(32,345938),(32,510047),(32,250662),(32,243153),(32,238433),(32,388532),(32,382222),(32,449393),(32,220234),(32,431164),(32,281945),(32,416558),(32,271439),(32,266485),(32,196817),(32,322949),(32,253347),(32,187279),(32,123140),(32,423420),(32,178570),(32,234274),(32,172506),(32,341236),(32,168374),(32,275834),(32,272128),(32,267826)]
  have ok : pairChunksOK (packedRank rankData) 1418926806 (1124+0) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms (packedRank rankData) 1418926806 (1124+0) 1024 = 9583409 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact here

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q20Correction2048 : pairedTerms (packedRank rankData) 1418926806 1124 2048 = 15113734 := by
  let rows : List (ℕ × ℕ) := [(32,158738),(32,103994),(32,257312),(32,203011),(32,201027),(32,198289),(32,244864),(32,289971),(32,143316),(32,235786),(32,93431),(32,137900),(32,227340),(32,134454),(32,133146),(32,175462),(32,260539),(32,257929),(32,212421),(32,84057),(32,249837),(32,164328),(32,122246),(32,161212),(32,119816),(32,197497),(32,116953),(32,154625),(32,114935),(32,114093),(32,150445),(32,111351)]
  have ok : pairChunksOK (packedRank rankData) 1418926806 (1124+1024) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q20Correction1024 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q20Correction3072 : pairedTerms (packedRank rankData) 1418926806 1124 3072 = 19171576 := by
  let rows : List (ℕ × ℕ) := [(32,147477),(32,146190),(32,144723),(32,71716),(32,248592),(32,140670),(32,139549),(32,69219),(32,102793),(32,170194),(32,101070),(32,200744),(32,165796),(32,131344),(32,130399),(32,129195),(32,128199),(32,127250),(32,126002),(32,93808),(32,93174),(32,123465),(32,122383),(32,182077),(32,90414),(32,89465),(32,148371),(32,88279),(32,145949),(32,86855),(32,143890),(32,28590)]
  have ok : pairChunksOK (packedRank rankData) 1418926806 (1124+2048) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q20Correction2048 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q20Correction4096 : pairedTerms (packedRank rankData) 1418926806 1124 4096 = 22222806 := by
  let rows : List (ℕ × ℕ) := [(32,113475),(32,169034),(32,139843),(32,27832),(32,110334),(32,82258),(32,81646),(32,134952),(32,107124),(32,79768),(32,105839),(32,78829),(32,104378),(32,103509),(32,128714),(32,76687),(32,101506),(32,50471),(32,150327),(32,74750),(32,24729),(32,73924),(32,97843),(32,121657),(32,120893),(32,144137),(32,71516),(32,71094),(32,117908),(32,46791),(32,69886),(32,69576)]
  have ok : pairChunksOK (packedRank rankData) 1418926806 (1124+3072) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q20Correction3072 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q20Correction5120 : pairedTerms (packedRank rankData) 1418926806 1124 5120 = 24719897 := by
  let rows : List (ℕ × ℕ) := [(32,92190),(32,91473),(32,68230),(32,67816),(32,22538),(32,111826),(32,155575),(32,44208),(32,131898),(32,87429),(32,65131),(32,64916),(32,21493),(32,149721),(32,85071),(32,63515),(32,84188),(32,62692),(32,103949),(32,103369),(32,102935),(32,61382),(32,61059),(32,40421),(32,40263),(32,80166),(32,79780),(32,79422),(32,79011),(32,58974),(32,78085),(32,58365)]
  have ok : pairChunksOK (packedRank rankData) 1418926806 (1124+4096) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q20Correction4096 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q20Correction6144 : pairedTerms (packedRank rankData) 1418926806 1124 6144 = 26824830 := by
  let rows : List (ℕ × ℕ) := [(32,96688),(32,76995),(32,95742),(32,95251),(32,75864),(32,37702),(32,37562),(32,74749),(32,37119),(32,73912),(32,73694),(32,55004),(32,54662),(32,90736),(32,72285),(32,35997),(32,71584),(32,53486),(32,88668),(32,88160),(32,52608),(32,34935),(32,104343),(32,69269),(32,86159),(32,34293),(32,34169),(32,68047),(32,33864),(32,50577),(32,83936),(32,66873)]
  have ok : pairChunksOK (packedRank rankData) 1418926806 (1124+5120) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q20Correction5120 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q20Correction7168 : pairedTerms (packedRank rankData) 1418926806 1124 7168 = 28566617 := by
  let rows : List (ℕ × ℕ) := [(32,33231),(32,66242),(32,49491),(32,32819),(32,32671),(32,65037),(32,64751),(32,64484),(32,80292),(32,79977),(32,63735),(32,63376),(32,47293),(32,62882),(32,62614),(32,46780),(32,31040),(32,61784),(32,46151),(32,76650),(32,60968),(32,45562),(32,15119),(32,45254),(32,45016),(32,74680),(32,59554),(32,29627),(32,59068),(32,44096),(32,58632),(32,72911)]
  have ok : pairChunksOK (packedRank rankData) 1418926806 (1124+6144) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q20Correction6144 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q20Correction8192 : pairedTerms (packedRank rankData) 1418926806 1124 8192 = 30100105 := by
  let rows : List (ℕ × ℕ) := [(32,58123),(32,28926),(32,57606),(32,28700),(32,71503),(32,28506),(32,28355),(32,70654),(32,28151),(32,56116),(32,55912),(32,41778),(32,83231),(32,55246),(32,55080),(32,41134),(32,54646),(32,81625),(32,27083),(32,26975),(32,53820),(32,26839),(32,66840),(32,66513),(32,26505),(32,26437),(32,52660),(32,65563),(32,39191),(32,52090),(32,51844),(32,25836)]
  have ok : pairChunksOK (packedRank rankData) 1418926806 (1124+7168) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q20Correction7168 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q20Correction9216 : pairedTerms (packedRank rankData) 1418926806 1124 9216 = 31525213 := by
  let rows : List (ℕ × ℕ) := [(32,64368),(32,38459),(32,38315),(32,89085),(32,50673),(32,37899),(32,50300),(32,25078),(32,24968),(32,62215),(32,37204),(32,49423),(32,24615),(32,49112),(32,61125),(32,36549),(32,72832),(32,36282),(32,36166),(32,48095),(32,23967),(32,23871),(32,23791),(32,47425),(32,59057),(32,35287),(32,58640),(32,35066),(32,23290),(32,69641),(32,34684),(32,57626)]
  have ok : pairChunksOK (packedRank rankData) 1418926806 (1124+8192) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q20Correction8192 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q20Correction10240 : pairedTerms (packedRank rankData) 1418926806 1124 10240 = 32647889 := by
  let rows : List (ℕ × ℕ) := [(32,34468),(32,22884),(32,34181),(32,45449),(32,33960),(32,45133),(32,11244),(32,22437),(32,55919),(32,44571),(32,44416),(32,33168),(32,44115),(32,21974),(32,21935),(32,32767),(32,54473),(32,43412),(32,21623),(32,43129),(32,32238),(32,10712),(32,53351),(32,31925),(32,42412),(32,42240),(32,31618),(32,10511),(32,52362),(32,41735),(32,41588),(32,20726)]
  have ok : pairChunksOK (packedRank rankData) 1418926806 (1124+9216) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q20Correction9216 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q20Correction11264 : pairedTerms (packedRank rankData) 1418926806 1124 11264 = 33690153 := by
  let rows : List (ℕ × ℕ) := [(32,31002),(32,30911),(32,30813),(32,51160),(32,30602),(32,30504),(32,20260),(32,30326),(32,20165),(32,30124),(32,30037),(32,39929),(32,19858),(32,39654),(32,59284),(32,19678),(32,29445),(32,48926),(32,48761),(32,19458),(32,19415),(32,38704),(32,28916),(32,48051),(32,47834),(32,0),(32,38089),(32,37954),(32,47265),(32,18847),(32,28195),(32,28097)]
  have ok : pairChunksOK (packedRank rankData) 1418926806 (1124+10240) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q20Correction10240 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q20Correction12288 : pairedTerms (packedRank rankData) 1418926806 1124 12288 = 34690891 := by
  let rows : List (ℕ × ℕ) := [(32,37372),(32,37261),(32,27849),(32,46307),(32,46148),(32,27582),(32,36684),(32,36580),(32,36466),(32,27246),(32,27177),(32,27105),(32,27013),(32,35919),(32,17905),(32,26772),(32,44521),(32,26624),(32,35403),(32,35299),(32,35160),(32,8773),(32,43712),(32,26131),(32,52093),(32,17311),(32,25917),(32,17240),(32,34345),(32,34249),(32,8531),(32,34043)]
  have ok : pairChunksOK (packedRank rankData) 1418926806 (1124+11264) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q20Correction11264 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q20Correction13312 : pairedTerms (packedRank rankData) 1418926806 1124 13312 = 35519718 := by
  let rows : List (ℕ × ℕ) := [(32,25471),(32,33850),(32,25318),(32,25246),(32,16771),(32,25093),(32,33355),(32,8313),(32,58033),(32,41314),(32,32957),(32,16438),(32,16413),(32,32728),(32,32616),(32,40626),(32,16211),(32,16164),(32,32206),(32,24075),(32,32003),(32,15969),(32,7953),(32,39700),(32,15831),(32,15787),(32,15761),(32,23561),(32,23492),(32,23427),(32,23341),(32,38804)]
  have ok : pairChunksOK (packedRank rankData) 1418926806 (1124+12288) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q20Correction12288 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q20Correction14336 : pairedTerms (packedRank rankData) 1418926806 1124 14336 = 36356443 := by
  let rows : List (ℕ × ℕ) := [(32,30951),(32,15438),(32,15398),(32,61400),(32,15294),(32,15259),(32,38069),(32,15177),(32,30267),(32,37730),(32,37631),(32,15007),(32,37409),(32,22367),(32,22327),(32,29641),(32,22183),(32,7378),(32,22066),(32,21986),(32,36545),(32,29128),(32,14541),(32,29001),(32,21674),(32,21620),(32,43119),(32,35779),(32,21396),(32,28451),(32,21275),(32,21218)]
  have ok : pairChunksOK (packedRank rankData) 1418926806 (1124+13312) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q20Correction13312 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q20Correction15360 : pairedTerms (packedRank rankData) 1418926806 1124 15360 = 37066529 := by
  let rows : List (ℕ × ℕ) := [(32,21175),(32,21125),(32,21053),(32,27980),(32,20925),(32,34779),(32,34681),(32,0),(32,34503),(32,27517),(32,34270),(32,13683),(32,6816),(32,40778),(32,27105),(32,13502),(32,20205),(32,13435),(32,26796),(32,33432),(32,20017),(32,13315),(32,26522),(32,13214),(32,26383),(32,13158),(32,13116),(32,19629),(32,26110),(32,13012),(32,32451),(32,19399)]
  have ok : pairChunksOK (packedRank rankData) 1418926806 (1124+14336) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q20Correction14336 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q20Correction16384 : pairedTerms (packedRank rankData) 1418926806 1124 16384 = 37709083 := by
  let rows : List (ℕ × ℕ) := [(32,12911),(32,19315),(32,25683),(32,12796),(32,19156),(32,31839),(32,25379),(32,6331),(32,25270),(32,6303),(32,25118),(32,6270),(32,24995),(32,31153),(32,18646),(32,24784),(32,18530),(32,30819),(32,6147),(32,30658),(32,6119),(32,18306),(32,30412),(32,12132),(32,6056),(32,18113),(32,30077),(32,17995),(32,29901),(32,23849),(32,17836),(32,29655)]
  have ok : pairChunksOK (packedRank rankData) 1418926806 (1124+15360) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q20Correction15360 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q20Correction17408 : pairedTerms (packedRank rankData) 1418926806 1124 17408 = 38319431 := by
  let rows : List (ℕ × ℕ) := [(32,17727),(32,11782),(32,29373),(32,17568),(32,11681),(32,17490),(32,17425),(32,23178),(32,17314),(32,11516),(32,17236),(32,17190),(32,28551),(32,11395),(32,34096),(32,11333),(32,22595),(32,16909),(32,11248),(32,33654),(32,11186),(32,22307),(32,22253),(32,22188),(32,22098),(32,16530),(32,21961),(32,16420),(32,16379),(32,27234),(32,10860),(32,21671)]
  have ok : pairChunksOK (packedRank rankData) 1418926806 (1124+16384) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q20Correction16384 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q20Correction18432 : pairedTerms (packedRank rankData) 1418926806 1124 18432 = 38815121 := by
  let rows : List (ℕ × ℕ) := [(32,16210),(32,16155),(32,5373),(32,5366),(32,21397),(32,16007),(32,15962),(32,15915),(32,15872),(32,5274),(32,10528),(32,15743),(32,15712),(32,15659),(32,10406),(32,15583),(32,15532),(32,15504),(32,10295),(32,15405),(32,10250),(32,25552),(32,20378),(32,10162),(32,15202),(32,5059),(32,25204),(32,25137),(32,25068),(32,29960),(32,9965),(32,19855)]
  have ok : pairChunksOK (packedRank rankData) 1418926806 (1124+17408) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q20Correction17408 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q20Correction19456 : pairedTerms (packedRank rankData) 1418926806 1124 19456 = 39302910 := by
  let rows : List (ℕ × ℕ) := [(32,19803),(32,14820),(32,0),(32,9830),(32,19606),(32,14661),(32,24351),(32,9709),(32,19377),(32,14491),(32,9629),(32,19194),(32,14353),(32,23857),(32,19010),(32,14219),(32,9462),(32,28292),(32,18792),(32,14062),(32,9347),(32,13980),(32,13938),(32,9262),(32,23094),(32,13829),(32,22996),(32,13749),(32,13707),(32,9112),(32,13641),(32,13616)]
  have ok : pairChunksOK (packedRank rankData) 1418926806 (1124+18432) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q20Correction18432 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q20Correction20480 : pairedTerms (packedRank rankData) 1418926806 1124 20480 = 39756846 := by
  let rows : List (ℕ × ℕ) := [(32,13567),(32,13529),(32,4498),(32,13465),(32,13427),(32,26780),(32,8908),(32,8889),(32,8863),(32,22091),(32,13213),(32,17556),(32,8759),(32,26186),(32,8697),(32,13016),(32,12975),(32,12930),(32,21491),(32,12861),(32,12820),(32,12773),(32,4247),(32,21193),(32,8442),(32,21061),(32,8409),(32,4193),(32,25093),(32,16677),(32,16615),(32,20712)]
  have ok : pairChunksOK (packedRank rankData) 1418926806 (1124+19456) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q20Correction19456 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q20Correction21504 : pairedTerms (packedRank rankData) 1418926806 1124 21504 = 40155813 := by
  let rows : List (ℕ × ℕ) := [(32,12392),(32,12339),(32,8209),(32,12274),(32,16322),(32,12207),(32,16214),(32,16160),(32,12088),(32,8040),(32,12032),(32,7995),(32,15954),(32,19882),(32,15857),(32,15814),(32,15768),(32,15728),(32,7845),(32,3912),(32,15599),(32,23310),(32,0),(32,15436),(32,11537),(32,7667),(32,11475),(32,11450),(32,11413),(32,11382),(32,11353),(32,11313)]
  have ok : pairChunksOK (packedRank rankData) 1418926806 (1124+20480) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q20Correction20480 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q20Correction22528 : pairedTerms (packedRank rankData) 1418926806 1124 22528 = 40529969 := by
  let rows : List (ℕ × ℕ) := [(32,15048),(32,11245),(32,18687),(32,14904),(32,14853),(32,11111),(32,0),(32,18431),(32,7340),(32,10987),(32,10961),(32,10928),(32,21776),(32,18074),(32,10808),(32,7186),(32,10747),(32,17864),(32,7127),(32,3555),(32,17729),(32,10598),(32,10576),(32,7029),(32,7004),(32,10476),(32,3486),(32,6957),(32,13869),(32,17288),(32,13779),(32,13733)]
  have ok : pairChunksOK (packedRank rankData) 1418926806 (1124+21504) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q20Correction21504 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q20Correction23552 : pairedTerms (packedRank rankData) 1418926806 1124 23552 = 40856950 := by
  let rows : List (ℕ × ℕ) := [(32,13679),(32,6829),(32,13614),(32,13572),(32,6761),(32,16856),(32,10074),(32,13390),(32,13342),(32,6646),(32,13257),(32,13204),(32,9866),(32,16379),(32,16329),(32,9776),(32,9741),(32,9714),(32,12909),(32,3217),(32,3206),(32,6404),(32,12771),(32,12711),(32,9504),(32,9469),(32,6296),(32,12558),(32,6259),(32,6232),(32,6217),(32,6199)]
  have ok : pairChunksOK (packedRank rankData) 1418926806 (1124+22528) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q20Correction22528 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q20Correction24576 : pairedTerms (packedRank rankData) 1418926806 1124 24576 = 41147332 := by
  let rows : List (ℕ × ℕ) := [(32,12370),(32,6168),(32,9222),(32,9189),(32,6111),(32,12174),(32,6066),(32,12092),(32,6020),(32,15005),(32,2989),(32,11923),(32,5939),(32,11838),(32,8839),(32,11746),(32,5857),(32,11678),(32,5825),(32,11595),(32,8671),(32,11530),(32,8608),(32,5715),(32,17095),(32,0),(32,5655),(32,5646),(32,16876),(32,8411),(32,11173),(32,8356)]
  have ok : pairChunksOK (packedRank rankData) 1418926806 (1124+23552) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q20Correction23552 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q20Correction25600 : pairedTerms (packedRank rankData) 1418926806 1124 25600 = 41418097 := by
  let rows : List (ℕ × ℕ) := [(32,5552),(32,13833),(32,5513),(32,8246),(32,8215),(32,8192),(32,8164),(32,13563),(32,5405),(32,10770),(32,8047),(32,5342),(32,10638),(32,5304),(32,10574),(32,10541),(32,5252),(32,13094),(32,5218),(32,10400),(32,7765),(32,7737),(32,10287),(32,7688),(32,7647),(32,5088),(32,7608),(32,5055),(32,5041),(32,7538),(32,10011),(32,17437)]
  have ok : pairChunksOK (packedRank rankData) 1418926806 (1124+24576) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q20Correction24576 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q20Correction26624 : pairedTerms (packedRank rankData) 1418926806 1124 26624 = 41636540 := by
  let rows : List (ℕ × ℕ) := [(32,7439),(32,7412),(32,4922),(32,9810),(32,9772),(32,7306),(32,7273),(32,7256),(32,9632),(32,7190),(32,9556),(32,9523),(32,4749),(32,2369),(32,7076),(32,2351),(32,9375),(32,11669),(32,2323),(32,4635),(32,2312),(32,9207),(32,9171),(32,6845),(32,2274),(32,11332),(32,4507),(32,4486),(32,4474),(32,4462),(32,8893),(32,8842)]
  have ok : pairChunksOK (packedRank rankData) 1418926806 (1124+25600) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q20Correction25600 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q20Correction27648 : pairedTerms (packedRank rankData) 1418926806 1124 27648 = 41860214 := by
  let rows : List (ℕ × ℕ) := [(32,13207),(32,10953),(32,6552),(32,4352),(32,6500),(32,4319),(32,12907),(32,6424),(32,6404),(32,4254),(32,10592),(32,6331),(32,4203),(32,4191),(32,6263),(32,2083),(32,8294),(32,8256),(32,4104),(32,2043),(32,8158),(32,8117),(32,4043),(32,6038),(32,8014),(32,9970),(32,7936),(32,9882),(32,9825),(32,5867),(32,5842),(32,7750)]
  have ok : pairChunksOK (packedRank rankData) 1418926806 (1124+26624) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q20Correction26624 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q20Correction28672 : pairedTerms (packedRank rankData) 1418926806 1124 28672 = 42030101 := by
  let rows : List (ℕ × ℕ) := [(32,3861),(32,5773),(32,7655),(32,3814),(32,7589),(32,5663),(32,1880),(32,9369),(32,3732),(32,3717),(32,3695),(32,9207),(32,5497),(32,7297),(32,7260),(32,1805),(32,7195),(32,7155),(32,1783),(32,10650),(32,7061),(32,3515),(32,3504),(32,5233),(32,3477),(32,6927),(32,5166),(32,3431),(32,5130),(32,3401),(32,6762),(32,1683)]
  have ok : pairChunksOK (packedRank rankData) 1418926806 (1124+27648) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q20Correction27648 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q20Correction29696 : pairedTerms (packedRank rankData) 1418926806 1124 29696 = 42176754 := by
  let rows : List (ℕ × ℕ) := [(32,3356),(32,5012),(32,8301),(32,3303),(32,3292),(32,3278),(32,4891),(32,3247),(32,3236),(32,9658),(32,6393),(32,3182),(32,7924),(32,3158),(32,6292),(32,3128),(32,4672),(32,4651),(32,4624),(32,3064),(32,3052),(32,6077),(32,4534),(32,6005),(32,2989),(32,0),(32,5941),(32,5905),(32,5875),(32,1462),(32,5817),(32,4334)]
  have ok : pairChunksOK (packedRank rankData) 1418926806 (1124+28672) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q20Correction28672 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q20Correction30720 : pairedTerms (packedRank rankData) 1418926806 1124 30720 = 42307278 := by
  let rows : List (ℕ × ℕ) := [(32,5751),(32,7152),(32,2845),(32,4251),(32,4224),(32,1404),(32,5585),(32,4166),(32,4145),(32,4122),(32,5466),(32,6790),(32,4052),(32,8052),(32,2671),(32,5301),(32,3953),(32,5242),(32,1307),(32,0),(32,5173),(32,3861),(32,5122),(32,3814),(32,2530),(32,3772),(32,3756),(32,2490),(32,6185),(32,3686),(32,2440),(32,1216)]
  have ok : pairChunksOK (packedRank rankData) 1418926806 (1124+29696) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q20Correction29696 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q20Correction31744 : pairedTerms (packedRank rankData) 1418926806 1124 31744 = 42420105 := by
  let rows : List (ℕ × ℕ) := [(32,4834),(32,3594),(32,0),(32,2381),(32,4732),(32,3534),(32,4672),(32,5802),(32,2304),(32,3438),(32,4547),(32,2261),(32,4484),(32,1116),(32,6632),(32,3295),(32,6549),(32,3246),(32,4301),(32,2136),(32,4252),(32,3164),(32,5218),(32,4145),(32,2062),(32,2054),(32,3055),(32,3039),(32,2016),(32,5999),(32,1985),(32,1980)]
  have ok : pairChunksOK (packedRank rankData) 1418926806 (1124+30720) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q20Correction30720 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q20Correction32768 : pairedTerms (packedRank rankData) 1418926806 1124 32768 = 42512093 := by
  let rows : List (ℕ × ℕ) := [(32,1967),(32,2934),(32,3888),(32,4813),(32,2865),(32,3786),(32,3754),(32,2794),(32,1849),(32,2754),(32,3644),(32,1805),(32,0),(32,3564),(32,4414),(32,3505),(32,2605),(32,1723),(32,2556),(32,3375),(32,2506),(32,2484),(32,4928),(32,4055),(32,2408),(32,796),(32,2376),(32,3136),(32,3107),(32,3069),(32,2275),(32,2253)]
  have ok : pairChunksOK (packedRank rankData) 1418926806 (1124+31744) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q20Correction31744 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q20Correction33792 : pairedTerms (packedRank rankData) 1418926806 1124 33792 = 42573869 := by
  let rows : List (ℕ × ℕ) := [(32,2230),(32,2214),(32,1466),(32,1451),(32,2165),(32,1432),(32,0),(32,3501),(32,2080),(32,1372),(32,2044),(32,3371),(32,2660),(32,2632),(32,2607),(32,1292),(32,1276),(32,1264),(32,3116),(32,2457),(32,1827),(32,1801),(32,1785),(32,1768),(32,2327),(32,1726),(32,1703),(32,2239),(32,1103),(32,2182),(32,1614),(32,1071)]
  have ok : pairChunksOK (packedRank rankData) 1418926806 (1124+32768) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q20Correction32768 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q20Correction34816 : pairedTerms (packedRank rankData) 1418926806 1124 34816 = 42613523 := by
  let rows : List (ℕ × ℕ) := [(32,1062),(32,1577),(32,521),(32,1029),(32,2025),(32,2493),(32,1476),(32,2431),(32,480),(32,954),(32,1414),(32,1397),(32,1834),(32,1352),(32,887),(32,1752),(32,1296),(32,853),(32,1259),(32,2069),(32,817),(32,1997),(32,0),(32,773),(32,0),(32,1132),(32,1116),(32,1461),(32,1074),(32,1059),(32,1042),(32,1022)]
  have ok : pairChunksOK (packedRank rankData) 1418926806 (1124+33792) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q20Correction33792 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q20Correction35840 : pairedTerms (packedRank rankData) 1418926806 1124 35840 = 42637252 := by
  let rows : List (ℕ × ℕ) := [(32,1005),(32,1314),(32,1289),(32,942),(32,921),(32,902),(32,888),(32,574),(32,564),(32,831),(32,812),(32,1305),(32,762),(32,497),(32,247),(32,480),(32,1165),(32,455),(32,880),(32,853),(32,826),(32,596),(32,384),(32,742),(32,710),(32,509),(32,817),(32,466),(32,304),(32,592),(32,830),(32,267)]
  have ok : pairChunksOK (packedRank rankData) 1418926806 (1124+34816) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows q20Correction34816 ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem q20Correction36545 : pairedTerms (packedRank rankData) 1418926806 1124 36545 = 42641536 := by
  let rows : List (ℕ × ℕ) := [(32,260),(32,618),(32,341),(32,216),(32,306),(32,98),(32,274),(32,340),(32,161),(32,227),(32,207),(32,196),(32,283),(32,99),(32,94),(32,85),(32,172),(32,110),(32,99),(32,57),(32,29),(32,12),(1,0)]
  have ok : pairChunksOK (packedRank rankData) 1418926806 (1124+35840) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=705) rows q20Correction35840 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q20_partner_endpoint : Nat.count Nat.Prime 1418926807 = 70883560 := by
  let rank := packedRank rankData
  have reads : ∀ z < 1262592, rank z = Nat.count Nat.Prime z := fun z hz => unifiedRank_sound z (by omega)
  have cut : Nat.count Nat.Prime 1124 = 188 :=
    (reads 1124 (by decide)).symm.trans (by decide +kernel : packedRank rankData 1124 = 188)
  have sum := (pairedTerms_sum (packedRank rankData) 1418926806 1124 36545).symm.trans q20Correction36545
  have p := @rank_interval_transfer 1418926806 1124 36545 1262592 42641536 rank
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) reads sum
  exact @count_from_meissel_values 1123 1418926806 113524909 188 42641536 70883560
    (by decide) (by decide) (by decide) q20Survivors cut p (by decide)

namespace PartnerGap

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem window_step {hits ds : List ℕ} {base rank width delta : ℕ}
    (prime : ∀ p ∈ hits, p.Prime) (ok : good hits base ds = true)
    (initial : Nat.count Nat.Prime base = rank) (size : ds.length = width) (zeros : ds.count 0 = delta) :
    Nat.count Nat.Prime (base+width) = rank+delta := by
  have h := certify hits ds base prime ok
  rw [size,zeros,initial] at h
  exact h

private def thirdPrBlock0 : List ℕ := [80488327,80488333,80488361,80488381,80488399,80488403,80488411,80488417]
private def thirdSpan0 : List ℕ := [0,2,3,2,7,2,0,2,3,2,83,2,23,2,3,2,13,2,5,2,3,2,6211,2,19,2,3,2,5,2,37,2,3,2,0,2,2833,2,3,2,139,2,13,2,3,2,7,2,5,2,3,2,389,2,0,2,3,2,5,2,7,2,3,2,5347,2,47,2,3,2,11,2,0,2,3,2,0,2,5,2,3,2,127,2,0,2,3,2,5,2,0,2,3,2,13,2]
private theorem thirdPrimeOK0 : primeChecks thirdPrBlock0 = true := by decide +kernel
private theorem thirdSpanOK0 : good thirdPrBlock0 80488327 thirdSpan0 = true := by decide +kernel
private theorem thirdBoundary1 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80488423 = 4696256 :=
  @window_step thirdPrBlock0 thirdSpan0 80488327 4696248 96 8
    (primes_of_checks thirdPrimeOK0) thirdSpanOK0 base
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock1 : List ℕ := [80488451,80488469,80488481]
private def thirdSpan1 : List ℕ := [103,2,3,2,19,2,7,2,3,2,7643,2,5,2,3,2,79,2,11,2,3,2,5,2,13,2,3,2,0,2,41,2,3,2,7,2,137,2,3,2,11,2,5,2,3,2,0,2,7,2,3,2,5,2,23,2,3,2,0,2,593,2,3,2,47,2,17,2,3,2,31,2,5,2,3,2,7,2,2657,2,3,2,5,2,11,2,3,2,71,2,7,2,3,2,2417,2]
private theorem thirdPrimeOK1 : primeChecks thirdPrBlock1 = true := by decide +kernel
private theorem thirdSpanOK1 : good thirdPrBlock1 80488423 thirdSpan1 = true := by decide +kernel
private theorem thirdBoundary2 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80488519 = 4696259 :=
  @window_step thirdPrBlock1 thirdSpan1 80488423 4696256 96 3
    (primes_of_checks thirdPrimeOK1) thirdSpanOK1 (thirdBoundary1 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock2 : List ℕ := [80488537,80488547,80488553,80488571,80488607,80488613]
private def thirdSpan2 : List ℕ := [317,2,3,2,17,2,5,2,3,2,11,2,733,2,3,2,5,2,0,2,3,2,7,2,29,2,3,2,0,2,1871,2,3,2,0,2,5,2,3,2,73,2,43,2,3,2,5,2,59,2,3,2,0,2,11,2,3,2,13,2,19,2,3,2,7,2,5,2,3,2,353,2,17,2,3,2,5,2,7,2,3,2,29,2,13,2,3,2,0,2,53,2,3,2,0,2]
private theorem thirdPrimeOK2 : primeChecks thirdPrBlock2 = true := by decide +kernel
private theorem thirdSpanOK2 : good thirdPrBlock2 80488519 thirdSpan2 = true := by decide +kernel
private theorem thirdBoundary3 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80488615 = 4696265 :=
  @window_step thirdPrBlock2 thirdSpan2 80488519 4696259 96 6
    (primes_of_checks thirdPrimeOK2) thirdSpanOK2 (thirdBoundary2 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock3 : List ℕ := [80488619,80488621,80488631,80488633,80488649,80488651,80488673,80488697]
private def thirdSpan3 : List ℕ := [5,2,3,2,0,2,0,2,3,2,5,2,131,2,3,2,0,2,0,2,3,2,7159,2,7,2,3,2,419,2,5,2,3,2,0,2,0,2,3,2,5,2,113,2,3,2,11,2,89,2,3,2,7,2,83,2,3,2,0,2,5,2,3,2,31,2,7,2,3,2,5,2,761,2,3,2,229,2,17,2,3,2,0,2,41,2,3,2,6521,2,5,2,3,2,7,2]
private theorem thirdPrimeOK3 : primeChecks thirdPrBlock3 = true := by decide +kernel
private theorem thirdSpanOK3 : good thirdPrBlock3 80488615 thirdSpan3 = true := by decide +kernel
private theorem thirdBoundary4 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80488711 = 4696273 :=
  @window_step thirdPrBlock3 thirdSpan3 80488615 4696265 96 8
    (primes_of_checks thirdPrimeOK3) thirdSpanOK3 (thirdBoundary3 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock4 : List ℕ := [80488711,80488763,80488787,80488789]
private def thirdSpan4 : List ℕ := [0,2,3,2,5,2,29,2,3,2,277,2,7,2,3,2,11,2,1217,2,3,2,13,2,5,2,3,2,613,2,31,2,3,2,5,2,239,2,3,2,7,2,23,2,3,2,97,2,13,2,3,2,0,2,5,2,3,2,19,2,11,2,3,2,5,2,919,2,3,2,41,2,263,2,3,2,0,2,0,2,3,2,7,2,5,2,3,2,23,2,37,2,3,2,5,2]
private theorem thirdPrimeOK4 : primeChecks thirdPrBlock4 = true := by decide +kernel
private theorem thirdSpanOK4 : good thirdPrBlock4 80488711 thirdSpan4 = true := by decide +kernel
private theorem thirdBoundary5 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80488807 = 4696277 :=
  @window_step thirdPrBlock4 thirdSpan4 80488711 4696273 96 4
    (primes_of_checks thirdPrimeOK4) thirdSpanOK4 (thirdBoundary4 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock5 : List ℕ := [80488813,80488817,80488831,80488847,80488867,80488871]
private def thirdSpan5 : List ℕ := [7,2,3,2,13,2,0,2,3,2,0,2,43,2,3,2,167,2,5,2,3,2,17,2,0,2,3,2,5,2,11,2,3,2,89,2,3181,2,3,2,0,2,7,2,3,2,587,2,5,2,3,2,11,2,3163,2,3,2,5,2,0,2,3,2,0,2,4597,2,3,2,7,2,283,2,3,2,19,2,5,2,3,2,13,2,7,2,3,2,5,2,17,2,3,2,3109,2]
private theorem thirdPrimeOK5 : primeChecks thirdPrBlock5 = true := by decide +kernel
private theorem thirdSpanOK5 : good thirdPrBlock5 80488807 thirdSpan5 = true := by decide +kernel
private theorem thirdBoundary6 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80488903 = 4696283 :=
  @window_step thirdPrBlock5 thirdSpan5 80488807 4696277 96 6
    (primes_of_checks thirdPrimeOK5) thirdSpanOK5 (thirdBoundary5 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock6 : List ℕ := [80488907,80488943,80488973,80488987]
private def thirdSpan6 : List ℕ := [11,2,3,2,0,2,67,2,3,2,79,2,5,2,3,2,7,2,19,2,3,2,5,2,31,2,3,2,17,2,7,2,3,2,23,2,241,2,3,2,0,2,5,2,3,2,29,2,61,2,3,2,5,2,47,2,3,2,7,2,4457,2,3,2,13,2,11,2,3,2,0,2,5,2,3,2,109,2,1307,2,3,2,5,2,0,2,3,2,11,2,13,2,3,2,19,2]
private theorem thirdPrimeOK6 : primeChecks thirdPrBlock6 = true := by decide +kernel
private theorem thirdSpanOK6 : good thirdPrBlock6 80488903 thirdSpan6 = true := by decide +kernel
private theorem thirdBoundary7 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80488999 = 4696287 :=
  @window_step thirdPrBlock6 thirdSpan6 80488903 4696283 96 4
    (primes_of_checks thirdPrimeOK6) thirdSpanOK6 (thirdBoundary6 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock7 : List ℕ := [80489011,80489047,80489053,80489063,80489081,80489093]
private def thirdSpan7 : List ℕ := [17,2,3,2,7,2,5,2,3,2,3709,2,0,2,3,2,5,2,7,2,3,2,101,2,37,2,3,2,41,2,23,2,3,2,17,2,5,2,3,2,59,2,103,2,3,2,5,2,0,2,3,2,31,2,0,2,3,2,11,2,7,2,3,2,0,2,5,2,3,2,3319,2,13,2,3,2,5,2,43,2,3,2,0,2,5323,2,3,2,7,2,1087,2,3,2,0,2]
private theorem thirdPrimeOK7 : primeChecks thirdPrBlock7 = true := by decide +kernel
private theorem thirdSpanOK7 : good thirdPrBlock7 80488999 thirdSpan7 = true := by decide +kernel
private theorem thirdBoundary8 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80489095 = 4696293 :=
  @window_step thirdPrBlock7 thirdSpan7 80488999 4696287 96 6
    (primes_of_checks thirdPrimeOK7) thirdSpanOK7 (thirdBoundary7 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock8 : List ℕ := [80489099,80489107,80489131,80489137,80489141,80489147,80489173,80489179,80489183]
private def thirdSpan8 : List ℕ := [5,2,3,2,0,2,7,2,3,2,5,2,0,2,3,2,19,2,31,2,3,2,7937,2,191,2,3,2,11,2,5,2,3,2,7,2,0,2,3,2,5,2,0,2,3,2,0,2,7,2,3,2,0,2,13,2,3,2,317,2,5,2,3,2,859,2,3761,2,3,2,5,2,11,2,3,2,7,2,0,2,3,2,67,2,0,2,3,2,0,2,5,2,3,2,11,2]
private theorem thirdPrimeOK8 : primeChecks thirdPrBlock8 = true := by decide +kernel
private theorem thirdSpanOK8 : good thirdPrBlock8 80489095 thirdSpan8 = true := by decide +kernel
private theorem thirdBoundary9 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80489191 = 4696302 :=
  @window_step thirdPrBlock8 thirdSpan8 80489095 4696293 96 9
    (primes_of_checks thirdPrimeOK8) thirdSpanOK8 (thirdBoundary8 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock9 : List ℕ := [80489209,80489231,80489243,80489251,80489257,80489261,80489267]
private def thirdSpan9 : List ℕ := [41,2,3,2,5,2,89,2,3,2,13,2,17,2,3,2,677,2,0,2,3,2,7,2,5,2,3,2,1103,2,71,2,3,2,5,2,7,2,3,2,0,2,11,2,3,2,17,2,29,2,3,2,0,2,5,2,3,2,43,2,0,2,3,2,5,2,0,2,3,2,0,2,19,2,3,2,0,2,7,2,3,2,41,2,5,2,3,2,13,2,137,2,3,2,5,2]
private theorem thirdPrimeOK9 : primeChecks thirdPrBlock9 = true := by decide +kernel
private theorem thirdSpanOK9 : good thirdPrBlock9 80489191 thirdSpan9 = true := by decide +kernel
private theorem thirdBoundary10 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80489287 = 4696309 :=
  @window_step thirdPrBlock9 thirdSpan9 80489191 4696302 96 7
    (primes_of_checks thirdPrimeOK9) thirdSpanOK9 (thirdBoundary9 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock10 : List ℕ := [80489287,80489303,80489323,80489327,80489341,80489369,80489371]
private def thirdSpan10 : List ℕ := [0,2,3,2,4831,2,4153,2,3,2,7,2,11,2,3,2,0,2,5,2,3,2,263,2,7,2,3,2,5,2,61,2,3,2,11,2,0,2,3,2,0,2,2087,2,3,2,47,2,5,2,3,2,7,2,0,2,3,2,5,2,157,2,3,2,23,2,7,2,3,2,13,2,107,2,3,2,71,2,5,2,3,2,0,2,0,2,3,2,5,2,19,2,3,2,7,2]
private theorem thirdPrimeOK10 : primeChecks thirdPrBlock10 = true := by decide +kernel
private theorem thirdSpanOK10 : good thirdPrBlock10 80489287 thirdSpan10 = true := by decide +kernel
private theorem thirdBoundary11 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80489383 = 4696316 :=
  @window_step thirdPrBlock10 thirdSpan10 80489287 4696309 96 7
    (primes_of_checks thirdPrimeOK10) thirdSpanOK10 (thirdBoundary10 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock11 : List ℕ := [80489399,80489401,80489419,80489447,80489473,80489477]
private def thirdSpan11 : List ℕ := [13,2,3,2,11,2,5879,2,3,2,37,2,5,2,3,2,0,2,0,2,3,2,5,2,17,2,3,2,3343,2,29,2,3,2,337,2,0,2,3,2,7,2,5,2,3,2,827,2,11,2,3,2,5,2,7,2,3,2,17,2,23,2,3,2,0,2,1721,2,3,2,11,2,5,2,3,2,1511,2,13,2,3,2,5,2,37,2,3,2,29,2,0,2,3,2,0,2]
private theorem thirdPrimeOK11 : primeChecks thirdPrBlock11 = true := by decide +kernel
private theorem thirdSpanOK11 : good thirdPrBlock11 80489383 thirdSpan11 = true := by decide +kernel
private theorem thirdBoundary12 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80489479 = 4696322 :=
  @window_step thirdPrBlock11 thirdSpan11 80489383 4696316 96 6
    (primes_of_checks thirdPrimeOK11) thirdSpanOK11 (thirdBoundary11 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock12 : List ℕ := [80489483,80489503,80489527,80489551]
private def thirdSpan12 : List ℕ := [7,2,3,2,0,2,5,2,3,2,23,2,19,2,3,2,5,2,11,2,3,2,191,2,0,2,3,2,7,2,17,2,3,2,13,2,5,2,3,2,11,2,7,2,3,2,5,2,0,2,3,2,1747,2,97,2,3,2,211,2,13,2,3,2,17,2,5,2,3,2,7,2,0,2,3,2,5,2,503,2,3,2,61,2,7,2,3,2,19,2,3221,2,3,2,107,2]
private theorem thirdPrimeOK12 : primeChecks thirdPrBlock12 = true := by decide +kernel
private theorem thirdSpanOK12 : good thirdPrBlock12 80489479 thirdSpan12 = true := by decide +kernel
private theorem thirdBoundary13 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80489575 = 4696326 :=
  @window_step thirdPrBlock12 thirdSpan12 80489479 4696322 96 4
    (primes_of_checks thirdPrimeOK12) thirdSpanOK12 (thirdBoundary12 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock13 : List ℕ := [80489603,80489623,80489639,80489641,80489657]
private def thirdSpan13 : List ℕ := [5,2,3,2,67,2,23,2,3,2,5,2,29,2,3,2,7,2,43,2,3,2,4919,2,311,2,3,2,0,2,5,2,3,2,31,2,17,2,3,2,5,2,13,2,3,2,5009,2,0,2,3,2,23,2,11,2,3,2,7,2,5,2,3,2,0,2,0,2,3,2,5,2,7,2,3,2,11,2,1637,2,3,2,0,2,103,2,3,2,739,2,5,2,3,2,13,2]
private theorem thirdPrimeOK13 : primeChecks thirdPrBlock13 = true := by decide +kernel
private theorem thirdSpanOK13 : good thirdPrBlock13 80489575 thirdSpan13 = true := by decide +kernel
private theorem thirdBoundary14 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80489671 = 4696331 :=
  @window_step thirdPrBlock13 thirdSpan13 80489575 4696326 96 5
    (primes_of_checks thirdPrimeOK13) thirdSpanOK13 (thirdBoundary13 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock14 : List ℕ := [80489687,80489693,80489699,80489707,80489711,80489741,80489743]
private def thirdSpan14 : List ℕ := [31,2,3,2,5,2,179,2,3,2,19,2,41,2,3,2,0,2,7,2,3,2,0,2,5,2,3,2,0,2,5527,2,3,2,5,2,0,2,3,2,0,2,17,2,3,2,7,2,19,2,3,2,479,2,5,2,3,2,199,2,7,2,3,2,5,2,293,2,3,2,0,2,0,2,3,2,13,2,5309,2,3,2,691,2,5,2,3,2,7,2,11,2,3,2,5,2]
private theorem thirdPrimeOK14 : primeChecks thirdPrBlock14 = true := by decide +kernel
private theorem thirdSpanOK14 : good thirdPrBlock14 80489671 thirdSpan14 = true := by decide +kernel
private theorem thirdBoundary15 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80489767 = 4696338 :=
  @window_step thirdPrBlock14 thirdSpan14 80489671 4696331 96 7
    (primes_of_checks thirdPrimeOK14) thirdSpanOK14 (thirdBoundary14 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock15 : List ℕ := [80489767,80489771,80489779,80489813,80489839]
private def thirdSpan15 : List ℕ := [0,2,3,2,0,2,7,2,3,2,1153,2,0,2,3,2,11,2,5,2,3,2,71,2,1019,2,3,2,5,2,1129,2,3,2,7,2,47,2,3,2,173,2,1607,2,3,2,0,2,5,2,3,2,29,2,3001,2,3,2,5,2,11,2,3,2,83,2,19,2,3,2,37,2,0,2,3,2,7,2,5,2,3,2,11,2,13,2,3,2,5,2,7,2,3,2,79,2]
private theorem thirdPrimeOK15 : primeChecks thirdPrBlock15 = true := by decide +kernel
private theorem thirdSpanOK15 : good thirdPrBlock15 80489767 thirdSpan15 = true := by decide +kernel
private theorem thirdBoundary16 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80489863 = 4696343 :=
  @window_step thirdPrBlock15 thirdSpan15 80489767 4696338 96 5
    (primes_of_checks thirdPrimeOK15) thirdSpanOK15 (thirdBoundary15 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock16 : List ℕ := [80489863,80489869,80489891,80489953]
private def thirdSpan16 : List ℕ := [0,2,3,2,7213,2,0,2,3,2,73,2,5,2,3,2,4217,2,53,2,3,2,5,2,227,2,3,2,0,2,11,2,3,2,47,2,7,2,3,2,13,2,5,2,3,2,19,2,37,2,3,2,5,2,17,2,3,2,97,2,401,2,3,2,7,2,13,2,3,2,127,2,5,2,3,2,4241,2,7,2,3,2,5,2,19,2,3,2,17,2,0,2,3,2,6569,2]
private theorem thirdPrimeOK16 : primeChecks thirdPrBlock16 = true := by decide +kernel
private theorem thirdSpanOK16 : good thirdPrBlock16 80489863 thirdSpan16 = true := by decide +kernel
private theorem thirdBoundary17 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80489959 = 4696347 :=
  @window_step thirdPrBlock16 thirdSpan16 80489863 4696343 96 4
    (primes_of_checks thirdPrimeOK16) thirdSpanOK16 (thirdBoundary16 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock17 : List ℕ := [80489963,80489989,80490017,80490029,80490037]
private def thirdSpan17 : List ℕ := [11,2,3,2,0,2,5,2,3,2,7,2,6277,2,3,2,5,2,1291,2,3,2,11,2,7,2,3,2,53,2,0,2,3,2,29,2,5,2,3,2,443,2,107,2,3,2,5,2,13,2,3,2,7,2,113,2,3,2,0,2,17,2,3,2,19,2,5,2,3,2,0,2,101,2,3,2,5,2,0,2,3,2,23,2,31,2,3,2,11,2,61,2,3,2,7,2]
private theorem thirdPrimeOK17 : primeChecks thirdPrBlock17 = true := by decide +kernel
private theorem thirdSpanOK17 : good thirdPrBlock17 80489959 thirdSpan17 = true := by decide +kernel
private theorem thirdBoundary18 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80490055 = 4696352 :=
  @window_step thirdPrBlock17 thirdSpan17 80489959 4696347 96 5
    (primes_of_checks thirdPrimeOK17) thirdSpanOK17 (thirdBoundary17 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock18 : List ℕ := [80490077,80490079,80490089,80490107,80490119,80490149]
private def thirdSpan18 : List ℕ := [5,2,3,2,13,2,19,2,3,2,5,2,7,2,3,2,103,2,71,2,3,2,0,2,0,2,3,2,233,2,5,2,3,2,0,2,11,2,3,2,5,2,151,2,3,2,59,2,137,2,3,2,0,2,7,2,3,2,11,2,5,2,3,2,0,2,17,2,3,2,5,2,199,2,3,2,383,2,23,2,3,2,7,2,461,2,3,2,2027,2,5,2,3,2,0,2]
private theorem thirdPrimeOK18 : primeChecks thirdPrBlock18 = true := by decide +kernel
private theorem thirdSpanOK18 : good thirdPrBlock18 80490055 thirdSpan18 = true := by decide +kernel
private theorem thirdBoundary19 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80490151 = 4696358 :=
  @window_step thirdPrBlock18 thirdSpan18 80490055 4696352 96 6
    (primes_of_checks thirdPrimeOK18) thirdSpanOK18 (thirdBoundary18 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock19 : List ℕ := [80490169,80490173,80490191,80490203,80490217,80490227]
private def thirdSpan19 : List ℕ := [7,2,3,2,5,2,11,2,3,2,2999,2,13,2,3,2,29,2,0,2,3,2,0,2,5,2,3,2,7,2,239,2,3,2,5,2,127,2,3,2,0,2,7,2,3,2,499,2,53,2,3,2,0,2,5,2,3,2,761,2,439,2,3,2,5,2,0,2,3,2,7,2,11,2,3,2,0,2,31,2,3,2,101,2,5,2,3,2,113,2,13,2,3,2,5,2]
private theorem thirdPrimeOK19 : primeChecks thirdPrBlock19 = true := by decide +kernel
private theorem thirdSpanOK19 : good thirdPrBlock19 80490151 thirdSpan19 = true := by decide +kernel
private theorem thirdBoundary20 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80490247 = 4696364 :=
  @window_step thirdPrBlock19 thirdSpan19 80490151 4696358 96 6
    (primes_of_checks thirdPrimeOK19) thirdSpanOK19 (thirdBoundary19 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock20 : List ℕ := [80490253,80490269,80490301,80490331]
private def thirdSpan20 : List ℕ := [149,2,3,2,19,2,0,2,3,2,17,2,2609,2,3,2,7,2,5,2,3,2,0,2,23,2,3,2,5,2,7,2,3,2,37,2,29,2,3,2,109,2,11,2,3,2,13,2,5,2,3,2,1693,2,0,2,3,2,5,2,2069,2,3,2,11,2,139,2,3,2,23,2,7,2,3,2,293,2,5,2,3,2,83,2,0,2,3,2,5,2,59,2,3,2,29,2]
private theorem thirdPrimeOK20 : primeChecks thirdPrBlock20 = true := by decide +kernel
private theorem thirdSpanOK20 : good thirdPrBlock20 80490247 thirdSpan20 = true := by decide +kernel
private theorem thirdBoundary21 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80490343 = 4696368 :=
  @window_step thirdPrBlock20 thirdSpan20 80490247 4696364 96 4
    (primes_of_checks thirdPrimeOK20) thirdSpanOK20 (thirdBoundary20 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock21 : List ℕ := [80490343,80490349,80490373,80490379,80490391,80490401]
private def thirdSpan21 : List ℕ := [0,2,3,2,7,2,0,2,3,2,31,2,5,2,3,2,17,2,7,2,3,2,5,2,43,2,3,2,13,2,0,2,3,2,11,2,0,2,3,2,67,2,5,2,3,2,7,2,0,2,3,2,5,2,13,2,3,2,0,2,7,2,3,2,1697,2,23,2,3,2,1847,2,5,2,3,2,4283,2,11,2,3,2,5,2,17,2,3,2,7,2,3917,2,3,2,1553,2]
private theorem thirdPrimeOK21 : primeChecks thirdPrBlock21 = true := by decide +kernel
private theorem thirdSpanOK21 : good thirdPrBlock21 80490343 thirdSpan21 = true := by decide +kernel
private theorem thirdBoundary22 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80490439 = 4696374 :=
  @window_step thirdPrBlock21 thirdSpan21 80490343 4696368 96 6
    (primes_of_checks thirdPrimeOK21) thirdSpanOK21 (thirdBoundary21 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock22 : List ℕ := [80490439,80490451,80490463,80490469,80490481,80490511,80490533]
private def thirdSpan22 : List ℕ := [0,2,3,2,11,2,5,2,3,2,13,2,0,2,3,2,5,2,29,2,3,2,17,2,0,2,3,2,347,2,0,2,3,2,7,2,5,2,3,2,19,2,0,2,3,2,5,2,7,2,3,2,6089,2,79,2,3,2,7001,2,71,2,3,2,37,2,5,2,3,2,11,2,0,2,3,2,5,2,19,2,3,2,541,2,229,2,3,2,13,2,7,2,3,2,0,2]
private theorem thirdPrimeOK22 : primeChecks thirdPrBlock22 = true := by decide +kernel
private theorem thirdSpanOK22 : good thirdPrBlock22 80490439 thirdSpan22 = true := by decide +kernel
private theorem thirdBoundary23 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80490535 = 4696381 :=
  @window_step thirdPrBlock22 thirdSpan22 80490439 4696374 96 7
    (primes_of_checks thirdPrimeOK22) thirdSpanOK22 (thirdBoundary22 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock23 : List ℕ := [80490583,80490607,80490611,80490617,80490629]
private def thirdSpan23 : List ℕ := [5,2,3,2,31,2,163,2,3,2,5,2,23,2,3,2,3049,2,11,2,3,2,7,2,397,2,3,2,17,2,5,2,3,2,421,2,7,2,3,2,5,2,37,2,3,2,1151,2,0,2,3,2,1277,2,2659,2,3,2,19,2,5,2,3,2,7,2,31,2,3,2,5,2,0,2,3,2,0,2,7,2,3,2,0,2,11,2,3,2,53,2,5,2,3,2,0,2]
private theorem thirdPrimeOK23 : primeChecks thirdPrBlock23 = true := by decide +kernel
private theorem thirdSpanOK23 : good thirdPrBlock23 80490535 thirdSpan23 = true := by decide +kernel
private theorem thirdBoundary24 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80490631 = 4696386 :=
  @window_step thirdPrBlock23 thirdSpan23 80490535 4696381 96 5
    (primes_of_checks thirdPrimeOK23) thirdSpanOK23 (thirdBoundary23 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock24 : List ℕ := [80490653,80490671,80490673,80490677,80490679,80490703,80490721]
private def thirdSpan24 : List ℕ := [13,2,3,2,5,2,101,2,3,2,7,2,107,2,3,2,191,2,47,2,3,2,0,2,5,2,3,2,61,2,83,2,3,2,5,2,41,2,3,2,0,2,0,2,3,2,0,2,0,2,3,2,7,2,5,2,3,2,29,2,59,2,3,2,5,2,7,2,3,2,151,2,0,2,3,2,11,2,13,2,3,2,389,2,5,2,3,2,467,2,0,2,3,2,5,2]
private theorem thirdPrimeOK24 : primeChecks thirdPrBlock24 = true := by decide +kernel
private theorem thirdSpanOK24 : good thirdPrBlock24 80490631 thirdSpan24 = true := by decide +kernel
private theorem thirdBoundary25 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80490727 = 4696393 :=
  @window_step thirdPrBlock24 thirdSpan24 80490631 4696386 96 7
    (primes_of_checks thirdPrimeOK24) thirdSpanOK24 (thirdBoundary24 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock25 : List ℕ := [80490727,80490737,80490769,80490779,80490793,80490811]
private def thirdSpan25 : List ℕ := [0,2,3,2,23,2,17,2,3,2,0,2,7,2,3,2,47,2,5,2,3,2,41,2,11,2,3,2,5,2,8431,2,3,2,13,2,2731,2,3,2,7,2,0,2,3,2,11,2,5,2,3,2,0,2,7,2,3,2,5,2,13,2,3,2,409,2,0,2,3,2,43,2,37,2,3,2,211,2,5,2,3,2,7,2,0,2,3,2,5,2,11,2,3,2,19,2]
private theorem thirdPrimeOK25 : primeChecks thirdPrBlock25 = true := by decide +kernel
private theorem thirdSpanOK25 : good thirdPrBlock25 80490727 thirdSpan25 = true := by decide +kernel
private theorem thirdBoundary26 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80490823 = 4696399 :=
  @window_step thirdPrBlock25 thirdSpan25 80490727 4696393 96 6
    (primes_of_checks thirdPrimeOK25) thirdSpanOK25 (thirdBoundary25 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock26 : List ℕ := [80490829,80490899]
private def thirdSpan26 : List ℕ := [7,2,3,2,83,2,0,2,3,2,2333,2,5,2,3,2,11,2,4259,2,3,2,5,2,7823,2,3,2,7,2,521,2,3,2,107,2,19,2,3,2,29,2,5,2,3,2,17,2,7411,2,3,2,5,2,859,2,3,2,181,2,11,2,3,2,263,2,6067,2,3,2,7,2,5,2,3,2,0,2,1361,2,3,2,5,2,7,2,3,2,31,2,41,2,3,2,13,2]
private theorem thirdPrimeOK26 : primeChecks thirdPrBlock26 = true := by decide +kernel
private theorem thirdSpanOK26 : good thirdPrBlock26 80490823 thirdSpan26 = true := by decide +kernel
private theorem thirdBoundary27 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80490919 = 4696401 :=
  @window_step thirdPrBlock26 thirdSpan26 80490823 4696399 96 2
    (primes_of_checks thirdPrimeOK26) thirdSpanOK26 (thirdBoundary26 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock27 : List ℕ := [80490929,80490959,80490983,80490997,80491001,80491009]
private def thirdSpan27 : List ℕ := [67,2,3,2,199,2,5,2,3,2,0,2,47,2,3,2,5,2,17,2,3,2,53,2,13,2,3,2,37,2,7,2,3,2,457,2,5,2,3,2,0,2,23,2,3,2,5,2,79,2,3,2,11,2,19,2,3,2,7,2,29,2,3,2,0,2,5,2,3,2,983,2,7,2,3,2,5,2,0,2,3,2,0,2,151,2,3,2,23,2,0,2,3,2,8819,2]
private theorem thirdPrimeOK27 : primeChecks thirdPrBlock27 = true := by decide +kernel
private theorem thirdSpanOK27 : good thirdPrBlock27 80490919 thirdSpan27 = true := by decide +kernel
private theorem thirdBoundary28 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80491015 = 4696407 :=
  @window_step thirdPrBlock27 thirdSpan27 80490919 4696401 96 6
    (primes_of_checks thirdPrimeOK27) thirdSpanOK27 (thirdBoundary27 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock28 : List ℕ := [80491043,80491051,80491057,80491063,80491079,80491091,80491093]
private def thirdSpan28 : List ℕ := [5,2,3,2,7,2,13,2,3,2,5,2,1171,2,3,2,359,2,7,2,3,2,11,2,17,2,3,2,0,2,5,2,3,2,19,2,0,2,3,2,5,2,0,2,3,2,7,2,0,2,3,2,71,2,2617,2,3,2,13,2,5,2,3,2,0,2,11,2,3,2,5,2,19,2,3,2,0,2,0,2,3,2,31,2,13,2,3,2,7,2,5,2,3,2,179,2]
private theorem thirdPrimeOK28 : primeChecks thirdPrBlock28 = true := by decide +kernel
private theorem thirdSpanOK28 : good thirdPrBlock28 80491015 thirdSpan28 = true := by decide +kernel
private theorem thirdBoundary29 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80491111 = 4696414 :=
  @window_step thirdPrBlock28 thirdSpan28 80491015 4696407 96 7
    (primes_of_checks thirdPrimeOK28) thirdSpanOK28 (thirdBoundary28 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock29 : List ℕ := [80491121,80491123,80491127,80491129,80491139,80491183,80491189]
private def thirdSpan29 : List ℕ := [937,2,3,2,5,2,7,2,3,2,0,2,0,2,3,2,0,2,0,2,3,2,4139,2,5,2,3,2,0,2,17,2,3,2,5,2,11,2,3,2,13,2,29,2,3,2,419,2,7,2,3,2,19,2,5,2,3,2,11,2,3947,2,3,2,5,2,13,2,3,2,223,2,0,2,3,2,7,2,0,2,3,2,163,2,5,2,3,2,137,2,7,2,3,2,5,2]
private theorem thirdPrimeOK29 : primeChecks thirdPrBlock29 = true := by decide +kernel
private theorem thirdSpanOK29 : good thirdPrBlock29 80491111 thirdSpan29 = true := by decide +kernel
private theorem thirdBoundary30 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80491207 = 4696421 :=
  @window_step thirdPrBlock29 thirdSpan29 80491111 4696414 96 7
    (primes_of_checks thirdPrimeOK29) thirdSpanOK29 (thirdBoundary29 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock30 : List ℕ := [80491217,80491219,80491223,80491273,80491297]
private def thirdSpan30 : List ℕ := [3469,2,3,2,29,2,11,2,3,2,0,2,0,2,3,2,0,2,5,2,3,2,7,2,157,2,3,2,5,2,23,2,3,2,41,2,7,2,3,2,131,2,227,2,3,2,3793,2,5,2,3,2,53,2,2221,2,3,2,5,2,5939,2,3,2,7,2,0,2,3,2,17,2,11,2,3,2,23,2,5,2,3,2,4639,2,1993,2,3,2,5,2,0,2,3,2,11,2]
private theorem thirdPrimeOK30 : primeChecks thirdPrBlock30 = true := by decide +kernel
private theorem thirdSpanOK30 : good thirdPrBlock30 80491207 thirdSpan30 = true := by decide +kernel
private theorem thirdBoundary31 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80491303 = 4696426 :=
  @window_step thirdPrBlock30 thirdSpan30 80491207 4696421 96 5
    (primes_of_checks thirdPrimeOK30) thirdSpanOK30 (thirdBoundary30 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock31 : List ℕ := [80491303,80491319,80491337,80491339,80491343,80491357,80491361,80491363,80491373,80491381,80491387]
private def thirdSpan31 : List ℕ := [0,2,3,2,13,2,569,2,3,2,7,2,5,2,3,2,0,2,67,2,3,2,5,2,7,2,3,2,719,2,13,2,3,2,0,2,0,2,3,2,0,2,5,2,3,2,241,2,71,2,3,2,5,2,0,2,3,2,0,2,0,2,3,2,11,2,7,2,3,2,0,2,5,2,3,2,17,2,0,2,3,2,5,2,0,2,3,2,19,2,313,2,3,2,7,2]
private theorem thirdPrimeOK31 : primeChecks thirdPrBlock31 = true := by decide +kernel
private theorem thirdSpanOK31 : good thirdPrBlock31 80491303 thirdSpan31 = true := by decide +kernel
private theorem thirdBoundary32 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80491399 = 4696437 :=
  @window_step thirdPrBlock31 thirdSpan31 80491303 4696426 96 11
    (primes_of_checks thirdPrimeOK31) thirdSpanOK31 (thirdBoundary31 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock32 : List ℕ := [80491403,80491417,80491451,80491483]
private def thirdSpan32 : List ℕ := [43,2,3,2,0,2,5,2,3,2,307,2,7,2,3,2,5,2,0,2,3,2,23,2,1063,2,3,2,5107,2,19,2,3,2,11,2,5,2,3,2,7,2,79,2,3,2,5,2,17,2,3,2,0,2,7,2,3,2,127,2,7243,2,3,2,13,2,5,2,3,2,31,2,53,2,3,2,5,2,11,2,3,2,7,2,0,2,3,2,41,2,13,2,3,2,71,2]
private theorem thirdPrimeOK32 : primeChecks thirdPrBlock32 = true := by decide +kernel
private theorem thirdSpanOK32 : good thirdPrBlock32 80491399 thirdSpan32 = true := by decide +kernel
private theorem thirdBoundary33 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80491495 = 4696441 :=
  @window_step thirdPrBlock32 thirdSpan32 80491399 4696437 96 4
    (primes_of_checks thirdPrimeOK32) thirdSpanOK32 (thirdBoundary32 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock33 : List ℕ := [80491507,80491529,80491553,80491561,80491573]
private def thirdSpan33 : List ℕ := [5,2,3,2,11,2,29,2,3,2,5,2,0,2,3,2,89,2,23,2,3,2,59,2,163,2,3,2,7,2,5,2,3,2,0,2,31,2,3,2,5,2,7,2,3,2,13,2,11,2,3,2,563,2,17,2,3,2,0,2,5,2,3,2,23,2,0,2,3,2,5,2,13,2,3,2,43,2,0,2,3,2,53,2,7,2,3,2,17,2,5,2,3,2,47,2]
private theorem thirdPrimeOK33 : primeChecks thirdPrBlock33 = true := by decide +kernel
private theorem thirdSpanOK33 : good thirdPrBlock33 80491495 thirdSpan33 = true := by decide +kernel
private theorem thirdBoundary34 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80491591 = 4696446 :=
  @window_step thirdPrBlock33 thirdSpan33 80491495 4696441 96 5
    (primes_of_checks thirdPrimeOK33) thirdSpanOK33 (thirdBoundary33 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock34 : List ℕ := [80491591,80491633,80491637,80491643,80491679,80491681]
private def thirdSpan34 : List ℕ := [0,2,3,2,5,2,547,2,3,2,5087,2,541,2,3,2,7,2,11,2,3,2,37,2,5,2,3,2,13,2,7,2,3,2,5,2,223,2,3,2,11,2,0,2,3,2,0,2,197,2,3,2,0,2,5,2,3,2,7,2,17,2,3,2,5,2,19,2,3,2,821,2,7,2,3,2,97,2,433,2,3,2,2437,2,5,2,3,2,0,2,0,2,3,2,5,2]
private theorem thirdPrimeOK34 : primeChecks thirdPrBlock34 = true := by decide +kernel
private theorem thirdSpanOK34 : good thirdPrBlock34 80491591 thirdSpan34 = true := by decide +kernel
private theorem thirdBoundary35 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80491687 = 4696452 :=
  @window_step thirdPrBlock34 thirdSpan34 80491591 4696446 96 6
    (primes_of_checks thirdPrimeOK34) thirdSpanOK34 (thirdBoundary34 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock35 : List ℕ := [80491699,80491721,80491727,80491739,80491759,80491769]
private def thirdSpan35 : List ℕ := [37,2,3,2,7,2,5011,2,3,2,11,2,0,2,3,2,139,2,5,2,3,2,283,2,127,2,3,2,5,2,31,2,3,2,0,2,13,2,3,2,0,2,6143,2,3,2,7,2,5,2,3,2,0,2,11,2,3,2,5,2,7,2,3,2,1949,2,17,2,3,2,61,2,0,2,3,2,11,2,5,2,3,2,0,2,19,2,3,2,5,2,47,2,3,2,449,2]
private theorem thirdPrimeOK35 : primeChecks thirdPrBlock35 = true := by decide +kernel
private theorem thirdSpanOK35 : good thirdPrBlock35 80491687 thirdSpan35 = true := by decide +kernel
private theorem thirdBoundary36 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80491783 = 4696458 :=
  @window_step thirdPrBlock35 thirdSpan35 80491687 4696452 96 6
    (primes_of_checks thirdPrimeOK35) thirdSpanOK35 (thirdBoundary35 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock36 : List ℕ := [80491783,80491819,80491837,80491843,80491877]
private def thirdSpan36 : List ℕ := [0,2,3,2,17,2,7,2,3,2,191,2,5,2,3,2,1093,2,13,2,3,2,5,2,11,2,3,2,8221,2,109,2,3,2,7,2,0,2,3,2,83,2,5,2,3,2,11,2,7,2,3,2,5,2,0,2,3,2,31,2,0,2,3,2,19,2,29,2,3,2,13,2,5,2,3,2,7,2,97,2,3,2,5,2,89,2,3,2,47,2,7,2,3,2,0,2]
private theorem thirdPrimeOK36 : primeChecks thirdPrBlock36 = true := by decide +kernel
private theorem thirdSpanOK36 : good thirdPrBlock36 80491783 thirdSpan36 = true := by decide +kernel
private theorem thirdBoundary37 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80491879 = 4696463 :=
  @window_step thirdPrBlock36 thirdSpan36 80491783 4696458 96 5
    (primes_of_checks thirdPrimeOK36) thirdSpanOK36 (thirdBoundary36 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock37 : List ℕ := [80491913,80491921,80491933,80491949,80491951,80491963]
private def thirdSpan37 : List ℕ := [13,2,3,2,173,2,5,2,3,2,17,2,3329,2,3,2,5,2,41,2,3,2,7,2,31,2,3,2,29,2,37,2,3,2,0,2,5,2,3,2,71,2,0,2,3,2,5,2,23,2,3,2,13,2,0,2,3,2,877,2,11,2,3,2,7,2,5,2,3,2,0,2,0,2,3,2,5,2,7,2,3,2,11,2,0,2,3,2,181,2,617,2,3,2,23,2]
private theorem thirdPrimeOK37 : primeChecks thirdPrBlock37 = true := by decide +kernel
private theorem thirdSpanOK37 : good thirdPrBlock37 80491879 thirdSpan37 = true := by decide +kernel
private theorem thirdBoundary38 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80491975 = 4696469 :=
  @window_step thirdPrBlock37 thirdSpan37 80491879 4696463 96 6
    (primes_of_checks thirdPrimeOK37) thirdSpanOK37 (thirdBoundary37 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock38 : List ℕ := [80492017,80492029]
private def thirdSpan38 : List ℕ := [5,2,3,2,41,2,139,2,3,2,5,2,3491,2,3,2,17,2,991,2,3,2,2713,2,7,2,3,2,3347,2,5,2,3,2,13,2,857,2,3,2,5,2,0,2,3,2,137,2,29,2,3,2,7,2,0,2,3,2,131,2,5,2,3,2,6079,2,7,2,3,2,5,2,113,2,3,2,101,2,1933,2,3,2,37,2,17,2,3,2,73,2,5,2,3,2,7,2]
private theorem thirdPrimeOK38 : primeChecks thirdPrBlock38 = true := by decide +kernel
private theorem thirdSpanOK38 : good thirdPrBlock38 80491975 thirdSpan38 = true := by decide +kernel
private theorem thirdBoundary39 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80492071 = 4696471 :=
  @window_step thirdPrBlock38 thirdSpan38 80491975 4696469 96 2
    (primes_of_checks thirdPrimeOK38) thirdSpanOK38 (thirdBoundary38 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock39 : List ℕ := [80492101,80492129]
private def thirdSpan39 : List ℕ := [11,2,3,2,5,2,577,2,3,2,29,2,7,2,3,2,13,2,31,2,3,2,11,2,5,2,3,2,977,2,0,2,3,2,5,2,53,2,3,2,7,2,13,2,3,2,199,2,353,2,3,2,61,2,5,2,3,2,0,2,37,2,3,2,5,2,11,2,3,2,107,2,41,2,3,2,397,2,271,2,3,2,7,2,5,2,3,2,11,2,17,2,3,2,5,2]
private theorem thirdPrimeOK39 : primeChecks thirdPrBlock39 = true := by decide +kernel
private theorem thirdSpanOK39 : good thirdPrBlock39 80492071 thirdSpan39 = true := by decide +kernel
private theorem thirdBoundary40 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80492167 = 4696473 :=
  @window_step thirdPrBlock39 thirdSpan39 80492071 4696471 96 2
    (primes_of_checks thirdPrimeOK39) thirdSpanOK39 (thirdBoundary39 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock40 : List ℕ := [80492177,80492201,80492239,80492257,80492261]
private def thirdSpan40 : List ℕ := [7,2,3,2,163,2,43,2,3,2,0,2,1889,2,3,2,179,2,5,2,3,2,19,2,13,2,3,2,5,2,29,2,3,2,0,2,11,2,3,2,5851,2,7,2,3,2,31,2,5,2,3,2,127,2,1201,2,3,2,5,2,19,2,3,2,79,2,683,2,3,2,7,2,0,2,3,2,13,2,5,2,3,2,23,2,7,2,3,2,5,2,0,2,3,2,0,2]
private theorem thirdPrimeOK40 : primeChecks thirdPrBlock40 = true := by decide +kernel
private theorem thirdSpanOK40 : good thirdPrBlock40 80492167 thirdSpan40 = true := by decide +kernel
private theorem thirdBoundary41 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80492263 = 4696478 :=
  @window_step thirdPrBlock40 thirdSpan40 80492167 4696473 96 5
    (primes_of_checks thirdPrimeOK40) thirdSpanOK40 (thirdBoundary40 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock41 : List ℕ := [80492287,80492299,80492311,80492317,80492327]
private def thirdSpan41 : List ℕ := [17,2,3,2,431,2,11,2,3,2,113,2,5,2,3,2,7,2,373,2,3,2,5,2,0,2,3,2,11,2,7,2,3,2,17,2,0,2,3,2,19,2,5,2,3,2,4729,2,0,2,3,2,5,2,0,2,3,2,7,2,317,2,3,2,0,2,181,2,3,2,149,2,5,2,3,2,3533,2,19,2,3,2,5,2,13,2,3,2,2377,2,37,2,3,2,11,2]
private theorem thirdPrimeOK41 : primeChecks thirdPrBlock41 = true := by decide +kernel
private theorem thirdSpanOK41 : good thirdPrBlock41 80492263 thirdSpan41 = true := by decide +kernel
private theorem thirdBoundary42 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80492359 = 4696483 :=
  @window_step thirdPrBlock41 thirdSpan41 80492263 4696478 96 5
    (primes_of_checks thirdPrimeOK41) thirdSpanOK41 (thirdBoundary41 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock42 : List ℕ := [80492359,80492383,80492411,80492441]
private def thirdSpan42 : List ℕ := [0,2,3,2,7,2,5,2,3,2,1039,2,29,2,3,2,5,2,7,2,3,2,5503,2,0,2,3,2,23,2,41,2,3,2,67,2,5,2,3,2,13,2,11,2,3,2,5,2,1951,2,3,2,0,2,233,2,3,2,19,2,7,2,3,2,11,2,5,2,3,2,29,2,43,2,3,2,5,2,251,2,3,2,0,2,97,2,3,2,7,2,607,2,3,2,919,2]
private theorem thirdPrimeOK42 : primeChecks thirdPrBlock42 = true := by decide +kernel
private theorem thirdSpanOK42 : good thirdPrBlock42 80492359 thirdSpan42 = true := by decide +kernel
private theorem thirdBoundary43 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80492455 = 4696487 :=
  @window_step thirdPrBlock42 thirdSpan42 80492359 4696483 96 4
    (primes_of_checks thirdPrimeOK42) thirdSpanOK42 (thirdBoundary42 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock43 : List ℕ := [80492483,80492507,80492509]
private def thirdSpan43 : List ℕ := [5,2,3,2,2029,2,7,2,3,2,5,2,11,2,3,2,41,2,127,2,3,2,13,2,23,2,3,2,0,2,5,2,3,2,7,2,211,2,3,2,5,2,163,2,3,2,17,2,7,2,3,2,0,2,0,2,3,2,151,2,5,2,3,2,223,2,8171,2,3,2,5,2,67,2,3,2,7,2,11,2,3,2,139,2,7529,2,3,2,103,2,5,2,3,2,347,2]
private theorem thirdPrimeOK43 : primeChecks thirdPrBlock43 = true := by decide +kernel
private theorem thirdSpanOK43 : good thirdPrBlock43 80492455 thirdSpan43 = true := by decide +kernel
private theorem thirdBoundary44 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80492551 = 4696490 :=
  @window_step thirdPrBlock43 thirdSpan43 80492455 4696487 96 3
    (primes_of_checks thirdPrimeOK43) thirdSpanOK43 (thirdBoundary43 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock44 : List ℕ := [80492593,80492609,80492639,80492641]
private def thirdSpan44 : List ℕ := [4903,2,3,2,5,2,131,2,3,2,811,2,1907,2,3,2,757,2,17,2,3,2,7,2,5,2,3,2,59,2,13,2,3,2,5,2,7,2,3,2,1831,2,0,2,3,2,479,2,11,2,3,2,17,2,5,2,3,2,0,2,61,2,3,2,5,2,23,2,3,2,11,2,47,2,3,2,557,2,7,2,3,2,13,2,5,2,3,2,0,2,0,2,3,2,5,2]
private theorem thirdPrimeOK44 : primeChecks thirdPrBlock44 = true := by decide +kernel
private theorem thirdSpanOK44 : good thirdPrBlock44 80492551 thirdSpan44 = true := by decide +kernel
private theorem thirdBoundary45 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80492647 = 4696494 :=
  @window_step thirdPrBlock44 thirdSpan44 80492551 4696490 96 4
    (primes_of_checks thirdPrimeOK44) thirdSpanOK44 (thirdBoundary44 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock45 : List ℕ := [80492677,80492681,80492693,80492701,80492707]
private def thirdSpan45 : List ℕ := [31,2,3,2,1733,2,83,2,3,2,7,2,13,2,3,2,23,2,5,2,3,2,643,2,7,2,3,2,5,2,0,2,3,2,0,2,19,2,3,2,11,2,43,2,3,2,0,2,5,2,3,2,7,2,0,2,3,2,5,2,0,2,3,2,13,2,7,2,3,2,41,2,29,2,3,2,37,2,5,2,3,2,1559,2,11,2,3,2,5,2,13,2,3,2,7,2]
private theorem thirdPrimeOK45 : primeChecks thirdPrBlock45 = true := by decide +kernel
private theorem thirdSpanOK45 : good thirdPrBlock45 80492647 thirdSpan45 = true := by decide +kernel
private theorem thirdBoundary46 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80492743 = 4696499 :=
  @window_step thirdPrBlock45 thirdSpan45 80492647 4696494 96 5
    (primes_of_checks thirdPrimeOK45) thirdSpanOK45 (thirdBoundary45 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock46 : List ℕ := [80492747,80492761,80492767,80492779,80492803,80492809]
private def thirdSpan46 : List ℕ := [53,2,3,2,0,2,103,2,3,2,11,2,5,2,3,2,19,2,0,2,3,2,5,2,0,2,3,2,31,2,17,2,3,2,29,2,0,2,3,2,7,2,5,2,3,2,13,2,1483,2,3,2,5,2,7,2,3,2,23,2,0,2,3,2,17,2,0,2,3,2,229,2,5,2,3,2,11,2,197,2,3,2,5,2,1237,2,3,2,97,2,31,2,3,2,4679,2]
private theorem thirdPrimeOK46 : primeChecks thirdPrBlock46 = true := by decide +kernel
private theorem thirdSpanOK46 : good thirdPrBlock46 80492743 thirdSpan46 = true := by decide +kernel
private theorem thirdBoundary47 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80492839 = 4696505 :=
  @window_step thirdPrBlock46 thirdSpan46 80492743 4696499 96 6
    (primes_of_checks thirdPrimeOK46) thirdSpanOK46 (thirdBoundary46 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock47 : List ℕ := [80492857,80492887,80492897]
private def thirdSpan47 : List ℕ := [7,2,3,2,137,2,5,2,3,2,53,2,5431,2,3,2,5,2,0,2,3,2,43,2,11,2,3,2,7,2,4691,2,3,2,19,2,5,2,3,2,233,2,7,2,3,2,5,2,0,2,3,2,1721,2,13,2,3,2,0,2,179,2,3,2,109,2,5,2,3,2,7,2,19,2,3,2,5,2,1049,2,3,2,173,2,7,2,3,2,1637,2,11,2,3,2,59,2]
private theorem thirdPrimeOK47 : primeChecks thirdPrBlock47 = true := by decide +kernel
private theorem thirdSpanOK47 : good thirdPrBlock47 80492839 thirdSpan47 = true := by decide +kernel
private theorem thirdBoundary48 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80492935 = 4696508 :=
  @window_step thirdPrBlock47 thirdSpan47 80492839 4696505 96 3
    (primes_of_checks thirdPrimeOK47) thirdSpanOK47 (thirdBoundary47 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock48 : List ℕ := [80492953,80492959,80492969,80492983,80492989,80493001]
private def thirdSpan48 : List ℕ := [5,2,3,2,23,2,397,2,3,2,5,2,43,2,3,2,7,2,0,2,3,2,31,2,0,2,3,2,41,2,5,2,3,2,0,2,13,2,3,2,5,2,17,2,3,2,127,2,0,2,3,2,19,2,0,2,3,2,7,2,5,2,3,2,47,2,0,2,3,2,5,2,7,2,3,2,17,2,463,2,3,2,11,2,31,2,3,2,13,2,5,2,3,2,3323,2]
private theorem thirdPrimeOK48 : primeChecks thirdPrBlock48 = true := by decide +kernel
private theorem thirdSpanOK48 : good thirdPrBlock48 80492935 thirdSpan48 = true := by decide +kernel
private theorem thirdBoundary49 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80493031 = 4696514 :=
  @window_step thirdPrBlock48 thirdSpan48 80492935 4696508 96 6
    (primes_of_checks thirdPrimeOK48) thirdSpanOK48 (thirdBoundary48 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock49 : List ℕ := [80493037,80493059,80493071,80493089,80493097,80493103,80493109]
private def thirdSpan49 : List ℕ := [23,2,3,2,5,2,0,2,3,2,6983,2,1433,2,3,2,389,2,7,2,3,2,181,2,5,2,3,2,0,2,11,2,3,2,5,2,29,2,3,2,0,2,809,2,3,2,7,2,17,2,3,2,11,2,5,2,3,2,0,2,7,2,3,2,5,2,0,2,3,2,13,2,0,2,3,2,4783,2,0,2,3,2,17,2,5,2,3,2,7,2,109,2,3,2,5,2]
private theorem thirdPrimeOK49 : primeChecks thirdPrBlock49 = true := by decide +kernel
private theorem thirdSpanOK49 : good thirdPrBlock49 80493031 thirdSpan49 = true := by decide +kernel
private theorem thirdBoundary50 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80493127 = 4696521 :=
  @window_step thirdPrBlock49 thirdSpan49 80493031 4696514 96 7
    (primes_of_checks thirdPrimeOK49) thirdSpanOK49 (thirdBoundary49 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock50 : List ℕ := [80493137,80493163,80493173]
private def thirdSpan50 : List ℕ := [11,2,3,2,401,2,7,2,3,2,0,2,19,2,3,2,31,2,5,2,3,2,11,2,83,2,3,2,5,2,379,2,3,2,7,2,0,2,3,2,37,2,23,2,3,2,0,2,5,2,3,2,13,2,17,2,3,2,5,2,47,2,3,2,499,2,11,2,3,2,67,2,4621,2,3,2,7,2,5,2,3,2,41,2,107,2,3,2,5,2,7,2,3,2,61,2]
private theorem thirdPrimeOK50 : primeChecks thirdPrBlock50 = true := by decide +kernel
private theorem thirdSpanOK50 : good thirdPrBlock50 80493127 thirdSpan50 = true := by decide +kernel
private theorem thirdBoundary51 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80493223 = 4696524 :=
  @window_step thirdPrBlock50 thirdSpan50 80493127 4696521 96 3
    (primes_of_checks thirdPrimeOK50) thirdSpanOK50 (thirdBoundary50 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock51 : List ℕ := [80493229,80493289]
private def thirdSpan51 : List ℕ := [2143,2,3,2,149,2,0,2,3,2,271,2,5,2,3,2,953,2,29,2,3,2,5,2,5881,2,3,2,307,2,19,2,3,2,13,2,7,2,3,2,101,2,5,2,3,2,677,2,229,2,3,2,5,2,241,2,3,2,11,2,13,2,3,2,7,2,0,2,3,2,281,2,5,2,3,2,29,2,7,2,3,2,5,2,23,2,3,2,199,2,7883,2,3,2,17,2]
private theorem thirdPrimeOK51 : primeChecks thirdPrBlock51 = true := by decide +kernel
private theorem thirdSpanOK51 : good thirdPrBlock51 80493223 thirdSpan51 = true := by decide +kernel
private theorem thirdBoundary52 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80493319 = 4696526 :=
  @window_step thirdPrBlock51 thirdSpan51 80493223 4696524 96 2
    (primes_of_checks thirdPrimeOK51) thirdSpanOK51 (thirdBoundary51 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock52 : List ℕ := [80493319,80493323,80493349,80493359,80493383,80493409]
private def thirdSpan52 : List ℕ := [0,2,3,2,0,2,5,2,3,2,7,2,67,2,3,2,5,2,79,2,3,2,2393,2,7,2,3,2,11,2,0,2,3,2,23,2,5,2,3,2,0,2,13,2,3,2,5,2,19,2,3,2,7,2,41,2,3,2,43,2,53,2,3,2,0,2,5,2,3,2,37,2,11,2,3,2,5,2,883,2,3,2,433,2,113,2,3,2,283,2,0,2,3,2,7,2]
private theorem thirdPrimeOK52 : primeChecks thirdPrBlock52 = true := by decide +kernel
private theorem thirdSpanOK52 : good thirdPrBlock52 80493319 thirdSpan52 = true := by decide +kernel
private theorem thirdBoundary53 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80493415 = 4696532 :=
  @window_step thirdPrBlock52 thirdSpan52 80493319 4696526 96 6
    (primes_of_checks thirdPrimeOK52) thirdSpanOK52 (thirdBoundary52 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock53 : List ℕ := [80493431,80493433,80493493]
private def thirdSpan53 : List ℕ := [5,2,3,2,17,2,3023,2,3,2,5,2,7,2,3,2,0,2,0,2,3,2,1087,2,13,2,3,2,19,2,5,2,3,2,2213,2,6397,2,3,2,5,2,11,2,3,2,337,2,37,2,3,2,1213,2,7,2,3,2,29,2,5,2,3,2,11,2,19,2,3,2,5,2,17,2,3,2,13,2,0,2,3,2,7,2,167,2,3,2,2087,2,5,2,3,2,2251,2]
private theorem thirdPrimeOK53 : primeChecks thirdPrBlock53 = true := by decide +kernel
private theorem thirdSpanOK53 : good thirdPrBlock53 80493415 thirdSpan53 = true := by decide +kernel
private theorem thirdBoundary54 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80493511 = 4696535 :=
  @window_step thirdPrBlock53 thirdSpan53 80493415 4696532 96 3
    (primes_of_checks thirdPrimeOK53) thirdSpanOK53 (thirdBoundary53 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock54 : List ℕ := [80493533,80493541,80493547,80493559,80493571,80493593,80493601]
private def thirdSpan54 : List ℕ := [7,2,3,2,5,2,13,2,3,2,17,2,11,2,3,2,239,2,907,2,3,2,0,2,5,2,3,2,7,2,0,2,3,2,5,2,0,2,3,2,3433,2,7,2,3,2,19,2,0,2,3,2,47,2,5,2,3,2,13,2,0,2,3,2,5,2,31,2,3,2,7,2,23,2,3,2,61,2,11,2,3,2,0,2,5,2,3,2,67,2,0,2,3,2,5,2]
private theorem thirdPrimeOK54 : primeChecks thirdPrBlock54 = true := by decide +kernel
private theorem thirdSpanOK54 : good thirdPrBlock54 80493511 thirdSpan54 = true := by decide +kernel
private theorem thirdBoundary55 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80493607 = 4696542 :=
  @window_step thirdPrBlock54 thirdSpan54 80493511 4696535 96 7
    (primes_of_checks thirdPrimeOK54) thirdSpanOK54 (thirdBoundary54 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock55 : List ℕ := [80493617,80493689]
private def thirdSpan55 : List ℕ := [97,2,3,2,11,2,173,2,3,2,0,2,41,2,3,2,7,2,5,2,3,2,23,2,1103,2,3,2,5,2,7,2,3,2,59,2,613,2,3,2,13,2,83,2,3,2,79,2,5,2,3,2,6619,2,5689,2,3,2,5,2,101,2,3,2,19,2,13,2,3,2,11,2,7,2,3,2,4637,2,5,2,3,2,0,2,17,2,3,2,5,2,53,2,3,2,31,2]
private theorem thirdPrimeOK55 : primeChecks thirdPrBlock55 = true := by decide +kernel
private theorem thirdSpanOK55 : good thirdPrBlock55 80493607 thirdSpan55 = true := by decide +kernel
private theorem thirdBoundary56 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80493703 = 4696544 :=
  @window_step thirdPrBlock55 thirdSpan55 80493607 4696542 96 2
    (primes_of_checks thirdPrimeOK55) thirdSpanOK55 (thirdBoundary55 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock56 : List ℕ := [80493713,80493719,80493731,80493737,80493739,80493761,80493781,80493797]
private def thirdSpan56 : List ℕ := [191,2,3,2,7,2,19,2,3,2,0,2,5,2,3,2,0,2,7,2,3,2,5,2,701,2,3,2,0,2,67,2,3,2,0,2,0,2,3,2,11,2,5,2,3,2,7,2,13,2,3,2,5,2,211,2,3,2,0,2,7,2,3,2,23,2,509,2,3,2,373,2,5,2,3,2,103,2,0,2,3,2,5,2,11,2,3,2,7,2,17,2,3,2,0,2]
private theorem thirdPrimeOK56 : primeChecks thirdPrBlock56 = true := by decide +kernel
private theorem thirdSpanOK56 : good thirdPrBlock56 80493703 thirdSpan56 = true := by decide +kernel
private theorem thirdBoundary57 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80493799 = 4696552 :=
  @window_step thirdPrBlock56 thirdSpan56 80493703 4696544 96 8
    (primes_of_checks thirdPrimeOK56) thirdSpanOK56 (thirdBoundary56 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock57 : List ℕ := [80493817,80493841,80493863,80493871,80493883]
private def thirdSpan57 : List ℕ := [563,2,3,2,13,2,5,2,3,2,11,2,79,2,3,2,5,2,0,2,3,2,29,2,19,2,3,2,17,2,13,2,3,2,7,2,5,2,3,2,293,2,0,2,3,2,5,2,7,2,3,2,1489,2,11,2,3,2,223,2,23,2,3,2,0,2,5,2,3,2,101,2,0,2,3,2,5,2,59,2,3,2,13,2,0,2,3,2,31,2,7,2,3,2,43,2]
private theorem thirdPrimeOK57 : primeChecks thirdPrBlock57 = true := by decide +kernel
private theorem thirdSpanOK57 : good thirdPrBlock57 80493799 thirdSpan57 = true := by decide +kernel
private theorem thirdBoundary58 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80493895 = 4696557 :=
  @window_step thirdPrBlock57 thirdSpan57 80493799 4696552 96 5
    (primes_of_checks thirdPrimeOK57) thirdSpanOK57 (thirdBoundary57 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock58 : List ℕ := [80493901,80493913,80493923,80493983,80493989]
private def thirdSpan58 : List ℕ := [5,2,3,2,19,2,0,2,3,2,5,2,13,2,3,2,3571,2,0,2,3,2,7,2,11,2,3,2,0,2,5,2,3,2,17,2,7,2,3,2,5,2,19,2,3,2,11,2,251,2,3,2,41,2,31,2,3,2,61,2,5,2,3,2,7,2,73,2,3,2,5,2,1583,2,3,2,2237,2,7,2,3,2,2503,2,43,2,3,2,0,2,5,2,3,2,0,2]
private theorem thirdPrimeOK58 : primeChecks thirdPrBlock58 = true := by decide +kernel
private theorem thirdSpanOK58 : good thirdPrBlock58 80493895 thirdSpan58 = true := by decide +kernel
private theorem thirdBoundary59 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80493991 = 4696562 :=
  @window_step thirdPrBlock58 thirdSpan58 80493895 4696557 96 5
    (primes_of_checks thirdPrimeOK58) thirdSpanOK58 (thirdBoundary58 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock59 : List ℕ := [80494019,80494021,80494039,80494061,80494069,80494079]
private def thirdSpan59 : List ℕ := [431,2,3,2,5,2,17,2,3,2,7,2,89,2,3,2,11,2,5407,2,3,2,19,2,5,2,3,2,0,2,0,2,3,2,5,2,3613,2,3,2,17,2,47,2,3,2,13,2,0,2,3,2,7,2,5,2,3,2,71,2,11,2,3,2,5,2,7,2,3,2,0,2,13,2,3,2,107,2,0,2,3,2,11,2,5,2,3,2,0,2,113,2,3,2,5,2]
private theorem thirdPrimeOK59 : primeChecks thirdPrBlock59 = true := by decide +kernel
private theorem thirdSpanOK59 : good thirdPrBlock59 80493991 thirdSpan59 = true := by decide +kernel
private theorem thirdBoundary60 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80494087 = 4696568 :=
  @window_step thirdPrBlock59 thirdSpan59 80493991 4696562 96 6
    (primes_of_checks thirdPrimeOK59) thirdSpanOK59 (thirdBoundary59 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock60 : List ℕ := [80494087,80494091,80494093,80494103,80494109,80494123,80494153,80494157,80494159,80494163]
private def thirdSpan60 : List ℕ := [0,2,3,2,0,2,0,2,3,2,739,2,7,2,3,2,0,2,5,2,3,2,0,2,29,2,3,2,5,2,11,2,3,2,53,2,0,2,3,2,7,2,37,2,3,2,17,2,5,2,3,2,11,2,7,2,3,2,5,2,83,2,3,2,43,2,0,2,3,2,0,2,0,2,3,2,0,2,5,2,3,2,7,2,1301,2,3,2,5,2,4423,2,3,2,23,2]
private theorem thirdPrimeOK60 : primeChecks thirdPrBlock60 = true := by decide +kernel
private theorem thirdSpanOK60 : good thirdPrBlock60 80494087 thirdSpan60 = true := by decide +kernel
private theorem thirdBoundary61 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80494183 = 4696578 :=
  @window_step thirdPrBlock60 thirdSpan60 80494087 4696568 96 10
    (primes_of_checks thirdPrimeOK60) thirdSpanOK60 (thirdBoundary60 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock61 : List ℕ := [80494217,80494223,80494229,80494243,80494247]
private def thirdSpan61 : List ℕ := [7,2,3,2,229,2,97,2,3,2,13,2,5,2,3,2,257,2,17,2,3,2,5,2,719,2,3,2,7,2,137,2,3,2,0,2,13,2,3,2,0,2,5,2,3,2,0,2,59,2,3,2,5,2,43,2,3,2,19,2,0,2,3,2,0,2,11,2,3,2,7,2,5,2,3,2,31,2,277,2,3,2,5,2,7,2,3,2,11,2,23,2,3,2,37,2]
private theorem thirdPrimeOK61 : primeChecks thirdPrBlock61 = true := by decide +kernel
private theorem thirdSpanOK61 : good thirdPrBlock61 80494183 thirdSpan61 = true := by decide +kernel
private theorem thirdBoundary62 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80494279 = 4696583 :=
  @window_step thirdPrBlock61 thirdSpan61 80494183 4696578 96 5
    (primes_of_checks thirdPrimeOK61) thirdSpanOK61 (thirdBoundary61 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock62 : List ℕ := [80494283,80494339,80494361,80494367,80494373]
private def thirdSpan62 : List ℕ := [19,2,3,2,0,2,5,2,3,2,2239,2,919,2,3,2,5,2,13,2,3,2,4219,2,17,2,3,2,113,2,7,2,3,2,83,2,5,2,3,2,23,2,31,2,3,2,5,2,881,2,3,2,179,2,53,2,3,2,7,2,0,2,3,2,29,2,5,2,3,2,13,2,7,2,3,2,5,2,41,2,3,2,0,2,887,2,3,2,0,2,2267,2,3,2,0,2]
private theorem thirdPrimeOK62 : primeChecks thirdPrBlock62 = true := by decide +kernel
private theorem thirdSpanOK62 : good thirdPrBlock62 80494279 thirdSpan62 = true := by decide +kernel
private theorem thirdBoundary63 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80494375 = 4696588 :=
  @window_step thirdPrBlock62 thirdSpan62 80494279 4696583 96 5
    (primes_of_checks thirdPrimeOK62) thirdSpanOK62 (thirdBoundary62 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock63 : List ℕ := [80494387,80494423,80494451]
private def thirdSpan63 : List ℕ := [5,2,3,2,7,2,11,2,3,2,5,2,0,2,3,2,131,2,7,2,3,2,103,2,73,2,3,2,11,2,5,2,3,2,43,2,23,2,3,2,5,2,281,2,3,2,7,2,0,2,3,2,13,2,109,2,3,2,751,2,5,2,3,2,17,2,61,2,3,2,5,2,11,2,3,2,0,2,13,2,3,2,23,2,29,2,3,2,7,2,5,2,3,2,11,2]
private theorem thirdPrimeOK63 : primeChecks thirdPrBlock63 = true := by decide +kernel
private theorem thirdSpanOK63 : good thirdPrBlock63 80494375 thirdSpan63 = true := by decide +kernel
private theorem thirdBoundary64 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80494471 = 4696591 :=
  @window_step thirdPrBlock63 thirdSpan63 80494375 4696588 96 3
    (primes_of_checks thirdPrimeOK63) thirdSpanOK63 (thirdBoundary63 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock64 : List ℕ := [80494471,80494511,80494543,80494553,80494559]
private def thirdSpan64 : List ℕ := [0,2,3,2,5,2,7,2,3,2,1879,2,139,2,3,2,137,2,1459,2,3,2,1327,2,5,2,3,2,37,2,167,2,3,2,5,2,17,2,3,2,0,2,11,2,3,2,29,2,7,2,3,2,313,2,5,2,3,2,397,2,13,2,3,2,5,2,67,2,3,2,17,2,0,2,3,2,7,2,23,2,3,2,0,2,5,2,3,2,0,2,7,2,3,2,5,2]
private theorem thirdPrimeOK64 : primeChecks thirdPrBlock64 = true := by decide +kernel
private theorem thirdSpanOK64 : good thirdPrBlock64 80494471 thirdSpan64 = true := by decide +kernel
private theorem thirdBoundary65 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80494567 = 4696596 :=
  @window_step thirdPrBlock64 thirdSpan64 80494471 4696591 96 5
    (primes_of_checks thirdPrimeOK64) thirdSpanOK64 (thirdBoundary64 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock65 : List ℕ := [80494567,80494571,80494607,80494637,80494639,80494649]
private def thirdSpan65 : List ℕ := [0,2,3,2,0,2,37,2,3,2,97,2,11,2,3,2,13,2,5,2,3,2,7,2,1471,2,3,2,5,2,47,2,3,2,11,2,7,2,3,2,0,2,13,2,3,2,1319,2,5,2,3,2,1021,2,19,2,3,2,5,2,151,2,3,2,7,2,29,2,3,2,0,2,0,2,3,2,17,2,5,2,3,2,0,2,53,2,3,2,5,2,653,2,3,2,13,2]
private theorem thirdPrimeOK65 : primeChecks thirdPrBlock65 = true := by decide +kernel
private theorem thirdSpanOK65 : good thirdPrBlock65 80494567 thirdSpan65 = true := by decide +kernel
private theorem thirdBoundary66 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80494663 = 4696602 :=
  @window_step thirdPrBlock65 thirdSpan65 80494567 4696596 96 6
    (primes_of_checks thirdPrimeOK65) thirdSpanOK65 (thirdBoundary65 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock66 : List ℕ := [80494663,80494669,80494681,80494741,80494751]
private def thirdSpan66 : List ℕ := [0,2,3,2,11,2,0,2,3,2,7,2,5,2,3,2,3733,2,0,2,3,2,5,2,7,2,3,2,29,2,31,2,3,2,19,2,4073,2,3,2,59,2,5,2,3,2,107,2,11,2,3,2,5,2,149,2,3,2,37,2,241,2,3,2,383,2,7,2,3,2,11,2,5,2,3,2,13,2,0,2,3,2,5,2,1453,2,3,2,0,2,43,2,3,2,7,2]
private theorem thirdPrimeOK66 : primeChecks thirdPrBlock66 = true := by decide +kernel
private theorem thirdSpanOK66 : good thirdPrBlock66 80494663 thirdSpan66 = true := by decide +kernel
private theorem thirdBoundary67 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80494759 = 4696607 :=
  @window_step thirdPrBlock66 thirdSpan66 80494663 4696602 96 5
    (primes_of_checks thirdPrimeOK66) thirdSpanOK66 (thirdBoundary66 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock67 : List ℕ := [80494783,80494793,80494819,80494829,80494831]
private def thirdSpan67 : List ℕ := [71,2,3,2,5581,2,5,2,3,2,487,2,7,2,3,2,5,2,11,2,3,2,3697,2,0,2,3,2,509,2,997,2,3,2,0,2,5,2,3,2,7,2,1499,2,3,2,5,2,29,2,3,2,19,2,7,2,3,2,13,2,0,2,3,2,5471,2,5,2,3,2,0,2,0,2,3,2,5,2,73,2,3,2,7,2,11,2,3,2,17,2,19,2,3,2,431,2]
private theorem thirdPrimeOK67 : primeChecks thirdPrBlock67 = true := by decide +kernel
private theorem thirdSpanOK67 : good thirdPrBlock67 80494759 thirdSpan67 = true := by decide +kernel
private theorem thirdBoundary68 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80494855 = 4696612 :=
  @window_step thirdPrBlock67 thirdSpan67 80494759 4696607 96 5
    (primes_of_checks thirdPrimeOK67) thirdSpanOK67 (thirdBoundary67 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock68 : List ℕ := [80494861,80494867,80494907,80494913,80494919,80494927,80494933]
private def thirdSpan68 : List ℕ := [5,2,3,2,271,2,0,2,3,2,5,2,0,2,3,2,23,2,659,2,3,2,607,2,31,2,3,2,7,2,5,2,3,2,6947,2,6491,2,3,2,5,2,7,2,3,2,71,2,199,2,3,2,0,2,11,2,3,2,0,2,5,2,3,2,0,2,13,2,3,2,5,2,0,2,3,2,11,2,0,2,3,2,4057,2,7,2,3,2,37,2,5,2,3,2,17,2]
private theorem thirdPrimeOK68 : primeChecks thirdPrBlock68 = true := by decide +kernel
private theorem thirdSpanOK68 : good thirdPrBlock68 80494855 thirdSpan68 = true := by decide +kernel
private theorem thirdBoundary69 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80494951 = 4696619 :=
  @window_step thirdPrBlock68 thirdSpan68 80494855 4696612 96 7
    (primes_of_checks thirdPrimeOK68) thirdSpanOK68 (thirdBoundary68 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock69 : List ℕ := [80494951,80494957,80494991,80495027,80495029,80495033]
private def thirdSpan69 : List ℕ := [0,2,3,2,5,2,0,2,3,2,239,2,19,2,3,2,7,2,53,2,3,2,13,2,5,2,3,2,281,2,7,2,3,2,5,2,7549,2,3,2,0,2,1009,2,3,2,11,2,13,2,3,2,31,2,5,2,3,2,7,2,43,2,3,2,5,2,17,2,3,2,521,2,7,2,3,2,0,2,0,2,3,2,0,2,5,2,3,2,19,2,11,2,3,2,5,2]
private theorem thirdPrimeOK69 : primeChecks thirdPrBlock69 = true := by decide +kernel
private theorem thirdSpanOK69 : good thirdPrBlock69 80494951 thirdSpan69 = true := by decide +kernel
private theorem thirdBoundary70 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80495047 = 4696625 :=
  @window_step thirdPrBlock69 thirdSpan69 80494951 4696619 96 6
    (primes_of_checks thirdPrimeOK69) thirdSpanOK69 (thirdBoundary69 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock70 : List ℕ := [80495053,80495099,80495111,80495123,80495131]
private def thirdSpan70 : List ℕ := [179,2,3,2,7,2,0,2,3,2,59,2,2347,2,3,2,11,2,5,2,3,2,2477,2,89,2,3,2,5,2,13,2,3,2,101,2,109,2,3,2,3931,2,193,2,3,2,7,2,5,2,3,2,0,2,23,2,3,2,5,2,7,2,3,2,0,2,4409,2,3,2,3061,2,17,2,3,2,0,2,5,2,3,2,11,2,0,2,3,2,5,2,107,2,3,2,1291,2]
private theorem thirdPrimeOK70 : primeChecks thirdPrBlock70 = true := by decide +kernel
private theorem thirdSpanOK70 : good thirdPrBlock70 80495047 thirdSpan70 = true := by decide +kernel
private theorem thirdBoundary71 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80495143 = 4696630 :=
  @window_step thirdPrBlock70 thirdSpan70 80495047 4696625 96 5
    (primes_of_checks thirdPrimeOK70) thirdSpanOK70 (thirdBoundary70 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock71 : List ℕ := [80495171,80495179,80495201,80495203,80495237]
private def thirdSpan71 : List ℕ := [83,2,3,2,23,2,7,2,3,2,17,2,5,2,3,2,97,2,47,2,3,2,5,2,4987,2,3,2,0,2,11,2,3,2,7,2,0,2,3,2,43,2,5,2,3,2,31,2,7,2,3,2,5,2,311,2,3,2,0,2,0,2,3,2,13,2,233,2,3,2,29,2,5,2,3,2,7,2,17,2,3,2,5,2,257,2,3,2,151,2,7,2,3,2,0,2]
private theorem thirdPrimeOK71 : primeChecks thirdPrBlock71 = true := by decide +kernel
private theorem thirdSpanOK71 : good thirdPrBlock71 80495143 thirdSpan71 = true := by decide +kernel
private theorem thirdBoundary72 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80495239 = 4696635 :=
  @window_step thirdPrBlock71 thirdSpan71 80495143 4696630 96 5
    (primes_of_checks thirdPrimeOK71) thirdSpanOK71 (thirdBoundary71 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock72 : List ℕ := [80495243,80495257,80495273,80495279,80495297,80495299,80495321,80495333]
private def thirdSpan72 : List ℕ := [11,2,3,2,0,2,5,2,3,2,89,2,31,2,3,2,5,2,0,2,3,2,7,2,8933,2,3,2,19,2,43,2,3,2,0,2,5,2,3,2,0,2,691,2,3,2,5,2,53,2,3,2,269,2,59,2,3,2,0,2,0,2,3,2,7,2,5,2,3,2,83,2,13,2,3,2,5,2,7,2,3,2,0,2,17,2,3,2,11,2,29,2,3,2,0,2]
private theorem thirdPrimeOK72 : primeChecks thirdPrBlock72 = true := by decide +kernel
private theorem thirdSpanOK72 : good thirdPrBlock72 80495239 thirdSpan72 = true := by decide +kernel
private theorem thirdBoundary73 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80495335 = 4696643 :=
  @window_step thirdPrBlock72 thirdSpan72 80495239 4696635 96 8
    (primes_of_checks thirdPrimeOK72) thirdSpanOK72 (thirdBoundary72 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock73 : List ℕ := [80495383,80495399,80495407,80495413]
private def thirdSpan73 : List ℕ := [5,2,3,2,359,2,41,2,3,2,5,2,419,2,3,2,107,2,97,2,3,2,17,2,7,2,3,2,13,2,5,2,3,2,277,2,11,2,3,2,5,2,23,2,3,2,19,2,0,2,3,2,7,2,13,2,3,2,11,2,5,2,3,2,0,2,7,2,3,2,5,2,0,2,3,2,59,2,0,2,3,2,61,2,19,2,3,2,23,2,5,2,3,2,7,2]
private theorem thirdPrimeOK73 : primeChecks thirdPrBlock73 = true := by decide +kernel
private theorem thirdSpanOK73 : good thirdPrBlock73 80495335 thirdSpan73 = true := by decide +kernel
private theorem thirdBoundary74 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80495431 = 4696647 :=
  @window_step thirdPrBlock73 thirdSpan73 80495335 4696643 96 4
    (primes_of_checks thirdPrimeOK73) thirdSpanOK73 (thirdBoundary73 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock74 : List ℕ := [80495447,80495473,80495489,80495491,80495497,80495501,80495507,80495509]
private def thirdSpan74 : List ℕ := [163,2,3,2,5,2,11,2,3,2,13,2,7,2,3,2,0,2,251,2,3,2,523,2,5,2,3,2,11,2,37,2,3,2,5,2,13,2,3,2,7,2,0,2,3,2,2609,2,439,2,3,2,337,2,5,2,3,2,0,2,0,2,3,2,5,2,0,2,3,2,0,2,11,2,3,2,0,2,0,2,3,2,7,2,5,2,3,2,13,2,127,2,3,2,5,2]
private theorem thirdPrimeOK74 : primeChecks thirdPrBlock74 = true := by decide +kernel
private theorem thirdSpanOK74 : good thirdPrBlock74 80495431 thirdSpan74 = true := by decide +kernel
private theorem thirdBoundary75 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80495527 = 4696655 :=
  @window_step thirdPrBlock74 thirdSpan74 80495431 4696647 96 8
    (primes_of_checks thirdPrimeOK74) thirdSpanOK74 (thirdBoundary74 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock75 : List ℕ := [80495531,80495543,80495551,80495557,80495563,80495573,80495581,80495603,80495617]
private def thirdSpan75 : List ℕ := [7,2,3,2,0,2,19,2,3,2,47,2,61,2,3,2,0,2,5,2,3,2,79,2,0,2,3,2,5,2,0,2,3,2,17,2,0,2,3,2,73,2,7,2,3,2,0,2,5,2,3,2,197,2,0,2,3,2,5,2,41,2,3,2,11,2,503,2,3,2,7,2,593,2,3,2,0,2,5,2,3,2,19,2,7,2,3,2,5,2,0,2,3,2,263,2]
private theorem thirdPrimeOK75 : primeChecks thirdPrBlock75 = true := by decide +kernel
private theorem thirdSpanOK75 : good thirdPrBlock75 80495527 thirdSpan75 = true := by decide +kernel
private theorem thirdBoundary76 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80495623 = 4696664 :=
  @window_step thirdPrBlock75 thirdSpan75 80495527 4696655 96 9
    (primes_of_checks thirdPrimeOK75) thirdSpanOK75 (thirdBoundary75 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock76 : List ℕ := [80495651,80495659,80495693,80495717]
private def thirdSpan76 : List ℕ := [13,2,3,2,157,2,17,2,3,2,103,2,5,2,3,2,7,2,83,2,3,2,5,2,19,2,3,2,0,2,7,2,3,2,11,2,0,2,3,2,17,2,5,2,3,2,41,2,283,2,3,2,5,2,29,2,3,2,7,2,37,2,3,2,101,2,173,2,3,2,0,2,5,2,3,2,23,2,11,2,3,2,5,2,79,2,3,2,53,2,73,2,3,2,0,2]
private theorem thirdPrimeOK76 : primeChecks thirdPrBlock76 = true := by decide +kernel
private theorem thirdSpanOK76 : good thirdPrBlock76 80495623 thirdSpan76 = true := by decide +kernel
private theorem thirdBoundary77 (base : Nat.count Nat.Prime 80488327 = 4696248) :
    Nat.count Nat.Prime 80495719 = 4696668 :=
  @window_step thirdPrBlock76 thirdSpan76 80495623 4696664 96 4
    (primes_of_checks thirdPrimeOK76) thirdSpanOK76 (thirdBoundary76 base)
    (by decide +kernel) (by decide +kernel)
private def thirdPrBlock77 : List ℕ := [80495719,80495729]
private def thirdSpan77 : List ℕ := [0,2,3,2,7,2,5,2,3,2,0]
private theorem thirdPrimeOK77 : primeChecks thirdPrBlock77 = true := by decide +kernel
private theorem thirdSpanOK77 : good thirdPrBlock77 80495719 thirdSpan77 = true := by decide +kernel
private def thirdRow0 : ℕ × ℕ × ℕ × ℕ := (201003,2764903,4696477,80492257)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdRowOK0 :
    rowOK inputPr thirdPrBlock40 inputSuffix0 thirdSpan40 2764891 201000 80492167 4696473 thirdRow0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdRowValue0 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 80488327 = 4696248) :
    0 < thirdRow0.2.2.1 ∧ (thirdRow0.2.2.1+thirdRow0.1) ∣
    (Nat.nth Nat.Prime (thirdRow0.2.2.1-1)+Nat.nth Nat.Prime (thirdRow0.1-1)) :=
  rowOK_sound inputPr thirdPrBlock40 inputSuffix0 thirdSpan40 2764891 201000 80492167 4696473
    inputPr_sound (primes_of_checks thirdPrimeOK40) inputGood0 thirdSpanOK40 start (thirdBoundary40 base)
    201003 2764903 4696477 80492257 thirdRowOK0
private def thirdRow1 : ℕ × ℕ × ℕ × ℕ := (201011,2765093,4696249,80488327)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdRowOK1 :
    rowOK inputPr thirdPrBlock0 inputSuffix0 thirdSpan0 2764891 201000 80488327 4696248 thirdRow1 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdRowValue1 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 80488327 = 4696248) :
    0 < thirdRow1.2.2.1 ∧ (thirdRow1.2.2.1+thirdRow1.1) ∣
    (Nat.nth Nat.Prime (thirdRow1.2.2.1-1)+Nat.nth Nat.Prime (thirdRow1.1-1)) :=
  rowOK_sound inputPr thirdPrBlock0 inputSuffix0 thirdSpan0 2764891 201000 80488327 4696248
    inputPr_sound (primes_of_checks thirdPrimeOK0) inputGood0 thirdSpanOK0 start base
    201011 2765093 4696249 80488327 thirdRowOK1
private def thirdRow2 : ℕ × ℕ × ℕ × ℕ := (201094,2766259,4696670,80495729)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdRowOK2 :
    rowOK inputPr thirdPrBlock77 inputSuffix0 thirdSpan77 2764891 201000 80495719 4696668 thirdRow2 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdRowValue2 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 80488327 = 4696248) :
    0 < thirdRow2.2.2.1 ∧ (thirdRow2.2.2.1+thirdRow2.1) ∣
    (Nat.nth Nat.Prime (thirdRow2.2.2.1-1)+Nat.nth Nat.Prime (thirdRow2.1-1)) :=
  rowOK_sound inputPr thirdPrBlock77 inputSuffix0 thirdSpan77 2764891 201000 80495719 4696668
    inputPr_sound (primes_of_checks thirdPrimeOK77) inputGood0 thirdSpanOK77 start (thirdBoundary77 base)
    201094 2766259 4696670 80495729 thirdRowOK2
private def thirdRow3 : ℕ × ℕ × ℕ × ℕ := (201116,2766611,4696668,80495717)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdRowOK3 :
    rowOK inputPr thirdPrBlock76 inputSuffix0 thirdSpan76 2764891 201000 80495623 4696664 thirdRow3 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdRowValue3 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 80488327 = 4696248) :
    0 < thirdRow3.2.2.1 ∧ (thirdRow3.2.2.1+thirdRow3.1) ∣
    (Nat.nth Nat.Prime (thirdRow3.2.2.1-1)+Nat.nth Nat.Prime (thirdRow3.1-1)) :=
  rowOK_sound inputPr thirdPrBlock76 inputSuffix0 thirdSpan76 2764891 201000 80495623 4696664
    inputPr_sound (primes_of_checks thirdPrimeOK76) inputGood0 thirdSpanOK76 start (thirdBoundary76 base)
    201116 2766611 4696668 80495717 thirdRowOK3
private def thirdRow4 : ℕ × ℕ × ℕ × ℕ := (201122,2766671,4696560,80493923)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdRowOK4 :
    rowOK inputPr thirdPrBlock58 inputSuffix0 thirdSpan58 2764891 201000 80493895 4696557 thirdRow4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdRowValue4 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 80488327 = 4696248) :
    0 < thirdRow4.2.2.1 ∧ (thirdRow4.2.2.1+thirdRow4.1) ∣
    (Nat.nth Nat.Prime (thirdRow4.2.2.1-1)+Nat.nth Nat.Prime (thirdRow4.1-1)) :=
  rowOK_sound inputPr thirdPrBlock58 inputSuffix0 thirdSpan58 2764891 201000 80493895 4696557
    inputPr_sound (primes_of_checks thirdPrimeOK58) inputGood0 thirdSpanOK58 start (thirdBoundary58 base)
    201122 2766671 4696560 80493923 thirdRowOK4
private def thirdRow5 : ℕ × ℕ × ℕ × ℕ := (201124,2766679,4696614,80494867)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdRowOK5 :
    rowOK inputPr thirdPrBlock68 inputSuffix0 thirdSpan68 2764891 201000 80494855 4696612 thirdRow5 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirdRowValue5 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 80488327 = 4696248) :
    0 < thirdRow5.2.2.1 ∧ (thirdRow5.2.2.1+thirdRow5.1) ∣
    (Nat.nth Nat.Prime (thirdRow5.2.2.1-1)+Nat.nth Nat.Prime (thirdRow5.1-1)) :=
  rowOK_sound inputPr thirdPrBlock68 inputSuffix0 thirdSpan68 2764891 201000 80494855 4696612
    inputPr_sound (primes_of_checks thirdPrimeOK68) inputGood0 thirdSpanOK68 start (thirdBoundary68 base)
    201124 2766679 4696614 80494867 thirdRowOK5
private def sixRows : List (ℕ × ℕ × ℕ × ℕ) := [thirdRow0,thirdRow1,thirdRow2,thirdRow3,thirdRow4,thirdRow5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem six_witnesses (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 80488327 = 4696248) :
    ∀ r ∈ sixRows, 0 < r.2.2.1 ∧ (r.2.2.1+r.1) ∣ (Nat.nth Nat.Prime (r.2.2.1-1)+Nat.nth Nat.Prime (r.1-1)) := by
  simp only [sixRows,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff]
  exact ⟨thirdRowValue0 start base, thirdRowValue1 start base, thirdRowValue2 start base, thirdRowValue3 start base, thirdRowValue4 start base, thirdRowValue5 start base,fun _ => trivial⟩

private def sixteenPrBlock0 : List ℕ := [32431181,32431183,32431213,32431237,32431253]
private def sixteenSpan0 : List ℕ := [0,2,0,2,3,2,4931,2,7,2,3,2,29,2,5,2,3,2,61,2,11,2,3,2,5,2,743,2,3,2,1291,2,0,2,3,2,7,2,23,2,3,2,11,2,5,2,3,2,199,2,7,2,3,2,5,2,0,2,3,2,2053,2,13,2,3,2,5147,2,4639,2,3,2,0,2,5,2,3,2,7,2,5653,2,3,2,5,2,11,2,3,2,19,2,7,2,3,2]
private theorem sixteenPrimeOK0 : primeChecks sixteenPrBlock0 = true := by decide +kernel
private theorem sixteenSpanOK0 : good sixteenPrBlock0 32431181 sixteenSpan0 = true := by decide +kernel
private theorem sixteenBoundary1 (base : Nat.count Nat.Prime 32431181 = 1998754) : Nat.count Nat.Prime 32431277 = 1998759 :=
  @window_step sixteenPrBlock0 sixteenSpan0 32431181 1998754 96 5
    (primes_of_checks sixteenPrimeOK0) sixteenSpanOK0 base
    (by decide +kernel) (by decide +kernel)
private def sixteenPrBlock1 : List ℕ := [32431279,32431303,32431307,32431313,32431349]
private def sixteenSpan1 : List ℕ := [37,2,0,2,3,2,53,2,5,2,3,2,11,2,17,2,3,2,5,2,59,2,3,2,7,2,0,2,3,2,0,2,19,2,3,2,0,2,5,2,3,2,263,2,13,2,3,2,5,2,151,2,3,2,43,2,11,2,3,2,83,2,113,2,3,2,7,2,5,2,3,2,0,2,37,2,3,2,5,2,7,2,3,2,2477,2,31,2,3,2,29,2,41,2,3,2]
private theorem sixteenPrimeOK1 : primeChecks sixteenPrBlock1 = true := by decide +kernel
private theorem sixteenSpanOK1 : good sixteenPrBlock1 32431277 sixteenSpan1 = true := by decide +kernel
private theorem sixteenBoundary2 (base : Nat.count Nat.Prime 32431181 = 1998754) : Nat.count Nat.Prime 32431373 = 1998764 :=
  @window_step sixteenPrBlock1 sixteenSpan1 32431277 1998759 96 5
    (primes_of_checks sixteenPrimeOK1) sixteenSpanOK1 (sixteenBoundary1 base)
    (by decide +kernel) (by decide +kernel)
private def sixteenPrBlock2 : List ℕ := [32431387,32431433,32431463]
private def sixteenSpan2 : List ℕ := [13,2,5,2,3,2,107,2,887,2,3,2,5,2,0,2,3,2,311,2,17,2,3,2,2011,2,7,2,3,2,23,2,5,2,3,2,379,2,3089,2,3,2,5,2,43,2,3,2,11,2,19,2,3,2,7,2,1427,2,3,2,0,2,5,2,3,2,577,2,7,2,3,2,5,2,269,2,3,2,13,2,4219,2,3,2,47,2,251,2,3,2,0,2,5,2,3,2]
private theorem sixteenPrimeOK2 : primeChecks sixteenPrBlock2 = true := by decide +kernel
private theorem sixteenSpanOK2 : good sixteenPrBlock2 32431373 sixteenSpan2 = true := by decide +kernel
private theorem sixteenBoundary3 (base : Nat.count Nat.Prime 32431181 = 1998754) : Nat.count Nat.Prime 32431469 = 1998767 :=
  @window_step sixteenPrBlock2 sixteenSpan2 32431373 1998764 96 3
    (primes_of_checks sixteenPrimeOK2) sixteenSpanOK2 (sixteenBoundary2 base)
    (by decide +kernel) (by decide +kernel)
private def sixteenPrBlock3 : List ℕ := [32431471,32431493,32431501,32431513,32431561]
private def sixteenSpan3 : List ℕ := [7,2,0,2,3,2,5,2,13,2,3,2,3011,2,7,2,3,2,11,2,149,2,3,2,0,2,5,2,3,2,19,2,0,2,3,2,5,2,103,2,3,2,7,2,0,2,3,2,283,2,197,2,3,2,349,2,5,2,3,2,13,2,11,2,3,2,5,2,19,2,3,2,23,2,953,2,3,2,2591,2,31,2,3,2,7,2,5,2,3,2,223,2,0,2,3,2]
private theorem sixteenPrimeOK3 : primeChecks sixteenPrBlock3 = true := by decide +kernel
private theorem sixteenSpanOK3 : good sixteenPrBlock3 32431469 sixteenSpan3 = true := by decide +kernel
private theorem sixteenBoundary4 (base : Nat.count Nat.Prime 32431181 = 1998754) : Nat.count Nat.Prime 32431565 = 1998772 :=
  @window_step sixteenPrBlock3 sixteenSpan3 32431469 1998767 96 5
    (primes_of_checks sixteenPrimeOK3) sixteenSpanOK3 (sixteenBoundary3 base)
    (by decide +kernel) (by decide +kernel)
private def sixteenPrBlock4 : List ℕ := [32431571,32431577,32431591,32431639,32431643]
private def sixteenSpan4 : List ℕ := [5,2,7,2,3,2,0,2,37,2,3,2,0,2,5417,2,3,2,239,2,5,2,3,2,43,2,0,2,3,2,5,2,11,2,3,2,53,2,1279,2,3,2,13,2,7,2,3,2,19,2,5,2,3,2,11,2,163,2,3,2,5,2,199,2,3,2,17,2,13,2,3,2,7,2,0,2,3,2,0,2,5,2,3,2,2099,2,7,2,3,2,5,2,29,2,3,2]
private theorem sixteenPrimeOK4 : primeChecks sixteenPrBlock4 = true := by decide +kernel
private theorem sixteenSpanOK4 : good sixteenPrBlock4 32431565 sixteenSpan4 = true := by decide +kernel
private theorem sixteenBoundary5 (base : Nat.count Nat.Prime 32431181 = 1998754) : Nat.count Nat.Prime 32431661 = 1998777 :=
  @window_step sixteenPrBlock4 sixteenSpan4 32431565 1998772 96 5
    (primes_of_checks sixteenPrimeOK4) sixteenSpanOK4 (sixteenBoundary4 base)
    (by decide +kernel) (by decide +kernel)
private def sixteenPrBlock5 : List ℕ := [32431691,32431703,32431709,32431723,32431741,32431747]
private def sixteenSpan5 : List ℕ := [347,2,11,2,3,2,229,2,83,2,3,2,31,2,5,2,3,2,7,2,3469,2,3,2,5,2,61,2,3,2,0,2,7,2,3,2,41,2,17,2,3,2,0,2,5,2,3,2,0,2,13,2,3,2,5,2,227,2,3,2,7,2,0,2,3,2,19,2,11,2,3,2,17,2,5,2,3,2,47,2,0,2,3,2,5,2,0,2,3,2,11,2,523,2,3,2]
private theorem sixteenPrimeOK5 : primeChecks sixteenPrBlock5 = true := by decide +kernel
private theorem sixteenSpanOK5 : good sixteenPrBlock5 32431661 sixteenSpan5 = true := by decide +kernel
private theorem sixteenBoundary6 (base : Nat.count Nat.Prime 32431181 = 1998754) : Nat.count Nat.Prime 32431757 = 1998783 :=
  @window_step sixteenPrBlock5 sixteenSpan5 32431661 1998777 96 6
    (primes_of_checks sixteenPrimeOK5) sixteenSpanOK5 (sixteenBoundary5 base)
    (by decide +kernel) (by decide +kernel)
private def sixteenPrBlock6 : List ℕ := [32431781,32431829,32431837,32431843,32431849]
private def sixteenSpan6 : List ℕ := [179,2,5113,2,3,2,7,2,5,2,3,2,59,2,23,2,3,2,5,2,7,2,3,2,0,2,73,2,3,2,149,2,13,2,3,2,5399,2,5,2,3,2,2693,2,17,2,3,2,5,2,101,2,3,2,461,2,53,2,3,2,11,2,7,2,3,2,2659,2,5,2,3,2,0,2,29,2,3,2,5,2,0,2,3,2,13,2,0,2,3,2,7,2,0,2,3,2]
private theorem sixteenPrimeOK6 : primeChecks sixteenPrBlock6 = true := by decide +kernel
private theorem sixteenSpanOK6 : good sixteenPrBlock6 32431757 sixteenSpan6 = true := by decide +kernel
private theorem sixteenBoundary7 (base : Nat.count Nat.Prime 32431181 = 1998754) : Nat.count Nat.Prime 32431853 = 1998788 :=
  @window_step sixteenPrBlock6 sixteenSpan6 32431757 1998783 96 5
    (primes_of_checks sixteenPrimeOK6) sixteenSpanOK6 (sixteenBoundary6 base)
    (by decide +kernel) (by decide +kernel)
private def sixteenPrBlock7 : List ℕ := [32431891,32431907,32431939]
private def sixteenSpan7 : List ℕ := [97,2,5,2,3,2,31,2,7,2,3,2,5,2,13,2,3,2,1321,2,137,2,3,2,71,2,19,2,3,2,11,2,5,2,3,2,7,2,0,2,3,2,5,2,139,2,3,2,167,2,7,2,3,2,0,2,23,2,3,2,193,2,5,2,3,2,13,2,31,2,3,2,5,2,11,2,3,2,7,2,43,2,3,2,17,2,0,2,3,2,37,2,5,2,3,2]
private theorem sixteenPrimeOK7 : primeChecks sixteenPrBlock7 = true := by decide +kernel
private theorem sixteenSpanOK7 : good sixteenPrBlock7 32431853 sixteenSpan7 = true := by decide +kernel
private theorem sixteenBoundary8 (base : Nat.count Nat.Prime 32431181 = 1998754) : Nat.count Nat.Prime 32431949 = 1998791 :=
  @window_step sixteenPrBlock7 sixteenSpan7 32431853 1998788 96 3
    (primes_of_checks sixteenPrimeOK7) sixteenSpanOK7 (sixteenBoundary7 base)
    (by decide +kernel) (by decide +kernel)
private def sixteenPrBlock8 : List ℕ := [32431951,32431957,32431967,32431979,32431999,32432011,32432033,32432041]
private def sixteenSpan8 : List ℕ := [11,2,0,2,3,2,5,2,0,2,3,2,157,2,821,2,3,2,0,2,109,2,3,2,7,2,5,2,3,2,0,2,1213,2,3,2,5,2,7,2,3,2,191,2,11,2,3,2,13,2,0,2,3,2,439,2,5,2,3,2,101,2,0,2,3,2,5,2,37,2,3,2,47,2,13,2,3,2,1777,2,7,2,3,2,0,2,5,2,3,2,17,2,0,2,3,2]
private theorem sixteenPrimeOK8 : primeChecks sixteenPrBlock8 = true := by decide +kernel
private theorem sixteenSpanOK8 : good sixteenPrBlock8 32431949 sixteenSpan8 = true := by decide +kernel
private theorem sixteenBoundary9 (base : Nat.count Nat.Prime 32431181 = 1998754) : Nat.count Nat.Prime 32432045 = 1998799 :=
  @window_step sixteenPrBlock8 sixteenSpan8 32431949 1998791 96 8
    (primes_of_checks sixteenPrimeOK8) sixteenSpanOK8 (sixteenBoundary8 base)
    (by decide +kernel) (by decide +kernel)
private def sixteenPrBlock9 : List ℕ := [32432051,32432077]
private def sixteenSpan9 : List ℕ := [5,2,23,2,3,2,0,2,61,2,3,2,7,2,11,2,3,2,29,2,5,2,3,2,19,2,7,2,3,2,5,2,0,2,3,2,11,2,283,2,3,2,67,2,1993,2,3,2,23,2,5,2,3,2,7,2,13,2,3,2,5,2,17,2,3,2,1459,2,7,2,3,2,127,2,983,2,3,2,59,2,5,2,3,2,4079,2,53,2,3,2,5,2,173,2,3,2]
private theorem sixteenPrimeOK9 : primeChecks sixteenPrBlock9 = true := by decide +kernel
private theorem sixteenSpanOK9 : good sixteenPrBlock9 32432045 sixteenSpan9 = true := by decide +kernel
private theorem sixteenBoundary10 (base : Nat.count Nat.Prime 32431181 = 1998754) : Nat.count Nat.Prime 32432141 = 1998801 :=
  @window_step sixteenPrBlock9 sixteenSpan9 32432045 1998799 96 2
    (primes_of_checks sixteenPrimeOK9) sixteenSpanOK9 (sixteenBoundary9 base)
    (by decide +kernel) (by decide +kernel)
private def sixteenPrBlock10 : List ℕ := [32432143,32432149,32432159,32432173,32432203,32432207,32432219]
private def sixteenSpan10 : List ℕ := [7,2,0,2,3,2,11,2,0,2,3,2,13,2,5,2,3,2,0,2,71,2,3,2,5,2,83,2,3,2,227,2,0,2,3,2,211,2,13,2,3,2,7,2,5,2,3,2,41,2,11,2,3,2,5,2,7,2,3,2,4229,2,0,2,3,2,0,2,17,2,3,2,11,2,5,2,3,2,0]
private theorem sixteenPrimeOK10 : primeChecks sixteenPrBlock10 = true := by decide +kernel
private theorem sixteenSpanOK10 : good sixteenPrBlock10 32432141 sixteenSpan10 = true := by decide +kernel
private def sixteenRow0 : ℕ × ℕ × ℕ × ℕ := (201014,2765123,1998755,32431181)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowOK0 : rowOK inputPr sixteenPrBlock0 inputSuffix0 sixteenSpan0 2764891 201000 32431181 1998754 sixteenRow0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowValue0 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 32431181 = 1998754) :
    0 < sixteenRow0.2.2.1 ∧ (sixteenRow0.2.2.1+sixteenRow0.1) ∣
      (Nat.nth Nat.Prime (sixteenRow0.2.2.1-1)+Nat.nth Nat.Prime (sixteenRow0.1-1)) :=
  rowOK_sound inputPr sixteenPrBlock0 inputSuffix0 sixteenSpan0 2764891 201000 32431181 1998754
    inputPr_sound (primes_of_checks sixteenPrimeOK0) inputGood0 sixteenSpanOK0 start base
    201014 2765123 1998755 32431181 sixteenRowOK0
private def sixteenRow1 : ℕ × ℕ × ℕ × ℕ := (201030,2765299,1998770,32431501)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowOK1 : rowOK inputPr sixteenPrBlock3 inputSuffix0 sixteenSpan3 2764891 201000 32431469 1998767 sixteenRow1 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowValue1 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 32431181 = 1998754) :
    0 < sixteenRow1.2.2.1 ∧ (sixteenRow1.2.2.1+sixteenRow1.1) ∣
      (Nat.nth Nat.Prime (sixteenRow1.2.2.1-1)+Nat.nth Nat.Prime (sixteenRow1.1-1)) :=
  rowOK_sound inputPr sixteenPrBlock3 inputSuffix0 sixteenSpan3 2764891 201000 32431469 1998767
    inputPr_sound (primes_of_checks sixteenPrimeOK3) inputGood0 sixteenSpanOK3 start (sixteenBoundary3 base)
    201030 2765299 1998770 32431501 sixteenRowOK1
private def sixteenRow2 : ℕ × ℕ × ℕ × ℕ := (201032,2765309,1998773,32431571)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowOK2 : rowOK inputPr sixteenPrBlock4 inputSuffix0 sixteenSpan4 2764891 201000 32431565 1998772 sixteenRow2 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowValue2 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 32431181 = 1998754) :
    0 < sixteenRow2.2.2.1 ∧ (sixteenRow2.2.2.1+sixteenRow2.1) ∣
      (Nat.nth Nat.Prime (sixteenRow2.2.2.1-1)+Nat.nth Nat.Prime (sixteenRow2.1-1)) :=
  rowOK_sound inputPr sixteenPrBlock4 inputSuffix0 sixteenSpan4 2764891 201000 32431565 1998772
    inputPr_sound (primes_of_checks sixteenPrimeOK4) inputGood0 sixteenSpanOK4 start (sixteenBoundary4 base)
    201032 2765309 1998773 32431571 sixteenRowOK2
private def sixteenRow3 : ℕ × ℕ × ℕ × ℕ := (201074,2765921,1998794,32431967)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowOK3 : rowOK inputPr sixteenPrBlock8 inputSuffix0 sixteenSpan8 2764891 201000 32431949 1998791 sixteenRow3 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowValue3 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 32431181 = 1998754) :
    0 < sixteenRow3.2.2.1 ∧ (sixteenRow3.2.2.1+sixteenRow3.1) ∣
      (Nat.nth Nat.Prime (sixteenRow3.2.2.1-1)+Nat.nth Nat.Prime (sixteenRow3.1-1)) :=
  rowOK_sound inputPr sixteenPrBlock8 inputSuffix0 sixteenSpan8 2764891 201000 32431949 1998791
    inputPr_sound (primes_of_checks sixteenPrimeOK8) inputGood0 sixteenSpanOK8 start (sixteenBoundary8 base)
    201074 2765921 1998794 32431967 sixteenRowOK3
private def sixteenRow4 : ℕ × ℕ × ℕ × ℕ := (201090,2766199,1998788,32431849)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowOK4 : rowOK inputPr sixteenPrBlock6 inputSuffix0 sixteenSpan6 2764891 201000 32431757 1998783 sixteenRow4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowValue4 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 32431181 = 1998754) :
    0 < sixteenRow4.2.2.1 ∧ (sixteenRow4.2.2.1+sixteenRow4.1) ∣
      (Nat.nth Nat.Prime (sixteenRow4.2.2.1-1)+Nat.nth Nat.Prime (sixteenRow4.1-1)) :=
  rowOK_sound inputPr sixteenPrBlock6 inputSuffix0 sixteenSpan6 2764891 201000 32431757 1998783
    inputPr_sound (primes_of_checks sixteenPrimeOK6) inputGood0 sixteenSpanOK6 start (sixteenBoundary6 base)
    201090 2766199 1998788 32431849 sixteenRowOK4
private def sixteenRow5 : ℕ × ℕ × ℕ × ℕ := (201091,2766217,1998779,32431703)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowOK5 : rowOK inputPr sixteenPrBlock5 inputSuffix0 sixteenSpan5 2764891 201000 32431661 1998777 sixteenRow5 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowValue5 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 32431181 = 1998754) :
    0 < sixteenRow5.2.2.1 ∧ (sixteenRow5.2.2.1+sixteenRow5.1) ∣
      (Nat.nth Nat.Prime (sixteenRow5.2.2.1-1)+Nat.nth Nat.Prime (sixteenRow5.1-1)) :=
  rowOK_sound inputPr sixteenPrBlock5 inputSuffix0 sixteenSpan5 2764891 201000 32431661 1998777
    inputPr_sound (primes_of_checks sixteenPrimeOK5) inputGood0 sixteenSpanOK5 start (sixteenBoundary5 base)
    201091 2766217 1998779 32431703 sixteenRowOK5
private def sixteenRow6 : ℕ × ℕ × ℕ × ℕ := (201097,2766287,1998798,32432033)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowOK6 : rowOK inputPr sixteenPrBlock8 inputSuffix0 sixteenSpan8 2764891 201000 32431949 1998791 sixteenRow6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowValue6 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 32431181 = 1998754) :
    0 < sixteenRow6.2.2.1 ∧ (sixteenRow6.2.2.1+sixteenRow6.1) ∣
      (Nat.nth Nat.Prime (sixteenRow6.2.2.1-1)+Nat.nth Nat.Prime (sixteenRow6.1-1)) :=
  rowOK_sound inputPr sixteenPrBlock8 inputSuffix0 sixteenSpan8 2764891 201000 32431949 1998791
    inputPr_sound (primes_of_checks sixteenPrimeOK8) inputGood0 sixteenSpanOK8 start (sixteenBoundary8 base)
    201097 2766287 1998798 32432033 sixteenRowOK6
private def sixteenRow7 : ℕ × ℕ × ℕ × ℕ := (201106,2766389,1998806,32432203)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowOK7 : rowOK inputPr sixteenPrBlock10 inputSuffix0 sixteenSpan10 2764891 201000 32432141 1998801 sixteenRow7 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowValue7 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 32431181 = 1998754) :
    0 < sixteenRow7.2.2.1 ∧ (sixteenRow7.2.2.1+sixteenRow7.1) ∣
      (Nat.nth Nat.Prime (sixteenRow7.2.2.1-1)+Nat.nth Nat.Prime (sixteenRow7.1-1)) :=
  rowOK_sound inputPr sixteenPrBlock10 inputSuffix0 sixteenSpan10 2764891 201000 32432141 1998801
    inputPr_sound (primes_of_checks sixteenPrimeOK10) inputGood0 sixteenSpanOK10 start (sixteenBoundary10 base)
    201106 2766389 1998806 32432203 sixteenRowOK7
private def sixteenRow8 : ℕ × ℕ × ℕ × ℕ := (201109,2766493,1998787,32431843)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowOK8 : rowOK inputPr sixteenPrBlock6 inputSuffix0 sixteenSpan6 2764891 201000 32431757 1998783 sixteenRow8 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowValue8 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 32431181 = 1998754) :
    0 < sixteenRow8.2.2.1 ∧ (sixteenRow8.2.2.1+sixteenRow8.1) ∣
      (Nat.nth Nat.Prime (sixteenRow8.2.2.1-1)+Nat.nth Nat.Prime (sixteenRow8.1-1)) :=
  rowOK_sound inputPr sixteenPrBlock6 inputSuffix0 sixteenSpan6 2764891 201000 32431757 1998783
    inputPr_sound (primes_of_checks sixteenPrimeOK6) inputGood0 sixteenSpanOK6 start (sixteenBoundary6 base)
    201109 2766493 1998787 32431843 sixteenRowOK8
private def sixteenRow9 : ℕ × ℕ × ℕ × ℕ := (201110,2766521,1998779,32431703)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowOK9 : rowOK inputPr sixteenPrBlock5 inputSuffix0 sixteenSpan5 2764891 201000 32431661 1998777 sixteenRow9 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowValue9 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 32431181 = 1998754) :
    0 < sixteenRow9.2.2.1 ∧ (sixteenRow9.2.2.1+sixteenRow9.1) ∣
      (Nat.nth Nat.Prime (sixteenRow9.2.2.1-1)+Nat.nth Nat.Prime (sixteenRow9.1-1)) :=
  rowOK_sound inputPr sixteenPrBlock5 inputSuffix0 sixteenSpan5 2764891 201000 32431661 1998777
    inputPr_sound (primes_of_checks sixteenPrimeOK5) inputGood0 sixteenSpanOK5 start (sixteenBoundary5 base)
    201110 2766521 1998779 32431703 sixteenRowOK9
private def sixteenRow10 : ℕ × ℕ × ℕ × ℕ := (201111,2766539,1998784,32431781)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowOK10 : rowOK inputPr sixteenPrBlock6 inputSuffix0 sixteenSpan6 2764891 201000 32431757 1998783 sixteenRow10 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowValue10 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 32431181 = 1998754) :
    0 < sixteenRow10.2.2.1 ∧ (sixteenRow10.2.2.1+sixteenRow10.1) ∣
      (Nat.nth Nat.Prime (sixteenRow10.2.2.1-1)+Nat.nth Nat.Prime (sixteenRow10.1-1)) :=
  rowOK_sound inputPr sixteenPrBlock6 inputSuffix0 sixteenSpan6 2764891 201000 32431757 1998783
    inputPr_sound (primes_of_checks sixteenPrimeOK6) inputGood0 sixteenSpanOK6 start (sixteenBoundary6 base)
    201111 2766539 1998784 32431781 sixteenRowOK10
private def sixteenRow11 : ℕ × ℕ × ℕ × ℕ := (201112,2766551,1998788,32431849)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowOK11 : rowOK inputPr sixteenPrBlock6 inputSuffix0 sixteenSpan6 2764891 201000 32431757 1998783 sixteenRow11 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowValue11 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 32431181 = 1998754) :
    0 < sixteenRow11.2.2.1 ∧ (sixteenRow11.2.2.1+sixteenRow11.1) ∣
      (Nat.nth Nat.Prime (sixteenRow11.2.2.1-1)+Nat.nth Nat.Prime (sixteenRow11.1-1)) :=
  rowOK_sound inputPr sixteenPrBlock6 inputSuffix0 sixteenSpan6 2764891 201000 32431757 1998783
    inputPr_sound (primes_of_checks sixteenPrimeOK6) inputGood0 sixteenSpanOK6 start (sixteenBoundary6 base)
    201112 2766551 1998788 32431849 sixteenRowOK11
private def sixteenRow12 : ℕ × ℕ × ℕ × ℕ := (201114,2766583,1998788,32431849)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowOK12 : rowOK inputPr sixteenPrBlock6 inputSuffix0 sixteenSpan6 2764891 201000 32431757 1998783 sixteenRow12 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowValue12 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 32431181 = 1998754) :
    0 < sixteenRow12.2.2.1 ∧ (sixteenRow12.2.2.1+sixteenRow12.1) ∣
      (Nat.nth Nat.Prime (sixteenRow12.2.2.1-1)+Nat.nth Nat.Prime (sixteenRow12.1-1)) :=
  rowOK_sound inputPr sixteenPrBlock6 inputSuffix0 sixteenSpan6 2764891 201000 32431757 1998783
    inputPr_sound (primes_of_checks sixteenPrimeOK6) inputGood0 sixteenSpanOK6 start (sixteenBoundary6 base)
    201114 2766583 1998788 32431849 sixteenRowOK12
private def sixteenRow13 : ℕ × ℕ × ℕ × ℕ := (201121,2766667,1998785,32431829)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowOK13 : rowOK inputPr sixteenPrBlock6 inputSuffix0 sixteenSpan6 2764891 201000 32431757 1998783 sixteenRow13 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowValue13 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 32431181 = 1998754) :
    0 < sixteenRow13.2.2.1 ∧ (sixteenRow13.2.2.1+sixteenRow13.1) ∣
      (Nat.nth Nat.Prime (sixteenRow13.2.2.1-1)+Nat.nth Nat.Prime (sixteenRow13.1-1)) :=
  rowOK_sound inputPr sixteenPrBlock6 inputSuffix0 sixteenSpan6 2764891 201000 32431757 1998783
    inputPr_sound (primes_of_checks sixteenPrimeOK6) inputGood0 sixteenSpanOK6 start (sixteenBoundary6 base)
    201121 2766667 1998785 32431829 sixteenRowOK13
private def sixteenRow14 : ℕ × ℕ × ℕ × ℕ := (201123,2766677,1998808,32432219)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowOK14 : rowOK inputPr sixteenPrBlock10 inputSuffix0 sixteenSpan10 2764891 201000 32432141 1998801 sixteenRow14 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem sixteenRowValue14 (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 32431181 = 1998754) :
    0 < sixteenRow14.2.2.1 ∧ (sixteenRow14.2.2.1+sixteenRow14.1) ∣
      (Nat.nth Nat.Prime (sixteenRow14.2.2.1-1)+Nat.nth Nat.Prime (sixteenRow14.1-1)) :=
  rowOK_sound inputPr sixteenPrBlock10 inputSuffix0 sixteenSpan10 2764891 201000 32432141 1998801
    inputPr_sound (primes_of_checks sixteenPrimeOK10) inputGood0 sixteenSpanOK10 start (sixteenBoundary10 base)
    201123 2766677 1998808 32432219 sixteenRowOK14
private def sixteenRows : List (ℕ × ℕ × ℕ × ℕ) := [sixteenRow0,sixteenRow1,sixteenRow2,sixteenRow3,sixteenRow4,sixteenRow5,sixteenRow6,sixteenRow7,sixteenRow8,sixteenRow9,sixteenRow10,sixteenRow11,sixteenRow12,sixteenRow13,sixteenRow14]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem fifteen_witnesses (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 32431181 = 1998754) :
    ∀ r ∈ sixteenRows, 0 < r.2.2.1 ∧ (r.2.2.1+r.1) ∣ (Nat.nth Nat.Prime (r.2.2.1-1)+Nat.nth Nat.Prime (r.1-1)) := by
  simp only [sixteenRows,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff]
  exact ⟨sixteenRowValue0 start base, sixteenRowValue1 start base, sixteenRowValue2 start base, sixteenRowValue3 start base, sixteenRowValue4 start base, sixteenRowValue5 start base, sixteenRowValue6 start base, sixteenRowValue7 start base, sixteenRowValue8 start base, sixteenRowValue9 start base, sixteenRowValue10 start base, sixteenRowValue11 start base, sixteenRowValue12 start base, sixteenRowValue13 start base, sixteenRowValue14 start base,fun _ => trivial⟩

end PartnerGap

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch12879858Base : aboveWheel cut4 12879858 = 2943967 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch12879858At12 : aboveWheel cut12 12879858 = 1915507 := by
  let rows : List PhiRow := [(11,267633,267633),(13,226459,205872),(17,173174,145321),(19,154945,122376),(23,127998,95770),(29,101517,72652),(31,94966,65622),(37,79566,53214)]
  have ok : phiRowsOK cut4 12879858 (cut4.take 0) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut4) (trail:=cut4.take 0) (initial:=2943967) rows batch12879858Base ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch12879858At20 : aboveWheel cut20 12879858 = 1645625 := by
  let rows : List PhiRow := [(41,46738,46738),(43,44559,43492),(47,40777,38889),(53,36165,33778),(59,32484,29780),(61,31427,28322),(67,28614,25349),(71,27001,23534)]
  have ok : phiRowsOK cut12 12879858 (cut12.take 0) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut12) (trail:=cut12.take 0) (initial:=1915507) rows batch12879858At12 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch12879858At32 : aboveWheel cut32 12879858 = 1457365 := by
  let rows : List PhiRow := [(73,22539,22539),(79,20822,20510),(83,19812,19235),(89,18458,17666),(97,16928,15979),(101,16239,15136),(103,15927,14667),(107,15324,13942),(109,15039,13520),(113,14497,12883),(127,12886,11322),(131,12489,10861)]
  have ok : phiRowsOK cut20 12879858 (cut20.take 0) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut20.take 0) (initial:=1645625) rows batch12879858At20 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch12879858At44 : aboveWheel cut44 12879858 = 1357702 := by
  let rows : List PhiRow := [(137,11939,10284),(139,11758,10038),(149,10964,9275),(151,10816,9080),(157,10398,8669),(163,10004,8278),(167,9759,8023),(173,9419,7699),(179,9097,7400),(181,8993,7275),(191,8523,6873),(193,8430,6769)]
  have ok : phiRowsOK cut20 12879858 (cut32.take 12) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut32.take 12) (initial:=1457365) rows batch12879858At32 ok (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem batch12879858At51 : aboveWheel cut51 12879858 = 1315634 := by
  let rows : List PhiRow := [(197,8257,6611),(199,8172,6524),(211,7703,6155),(223,7286,5829),(227,7150,5718),(229,7085,5664),(233,6964,5567)]
  have ok : phiRowsOK cut20 12879858 (cut44.take 24) rows = true := by
    dsimp only [rows]
    repeat' (apply phiRows_cons; · decide +kernel)
    rfl
  exact phiRows_value (base:=cut20) (trail:=cut44.take 24) (initial:=1357702) rows batch12879858At44 ok (by decide +kernel) (by decide +kernel)

private theorem nearFifteenFixed51 : aboveWheel cut51 12879858 = 1315634 := batch12879858At51

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenSurvivors : roughCount 234 12879858 = 1315634 := by
  have valid := ordered_valid 234
  have pr := fun p h => ((in_ordered 234 p).mp h).1
  have count := phiEval_sound _ valid.2 pr 12879858
  rw [ordered_set, survivors_at_cutoff (by decide : 0 < 12879858)] at count
  have cut : orderedPrimes 234 = cut51++wheelBasis := by
    have e := ordered_extend 230 4
    have d : advanceCut 230 4 = [233] := by decide +kernel
    rw [d, firstCut_exact] at e
    exact e
  rw [←count, ←shortPhi_correct _ valid.1 valid.2 pr, cut, ←aboveWheel_eq]
  exact nearFifteenFixed51
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenPacked0 : pairedTerms wideRank 12879858 235 128 = 94703 := by
  let rows : List (ℕ × ℕ) := [(8,10836),(8,0),(8,10287),(8,4977),(8,9721),(8,9436),(8,4658),(8,4511),(8,0),(8,12837),(8,4193),(8,0),(8,7999),(8,0),(8,11508),(8,3740)]
  have ok : pairChunksOK wideRank 12879858 (235+0) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  have here : pairedTerms wideRank 12879858 (235+0) 128 = 94703 :=
    pairChunks_value rows ok (by decide +kernel) (by decide +kernel)
  exact pairedTerms_join (a:=0) (b:=128) (left:=0) (right:=94703) rfl here (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenPacked1 : pairedTerms wideRank 12879858 235 256 = 162092 := by
  let rows : List (ℕ × ℕ) := [(8,3669),(8,3616),(8,7091),(8,3473),(8,6774),(8,3310),(8,0),(8,6456),(8,6297),(8,3104),(8,6114),(8,2986),(8,5908),(8,2920),(8,2858),(8,2813)]
  have ok : pairChunksOK wideRank 12879858 (235+128) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=128) rows nearFifteenPacked0 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenPacked2 : pairedTerms wideRank 12879858 235 384 = 211593 := by
  let rows : List (ℕ × ℕ) := [(8,2789),(8,5472),(8,2694),(8,2639),(8,2630),(8,0),(8,2548),(8,2517),(8,2480),(8,4877),(8,4812),(8,0),(8,4682),(8,4600),(8,2275),(8,4486)]
  have ok : pairChunksOK wideRank 12879858 (235+256) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=128) rows nearFifteenPacked1 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenPacked3 : pairedTerms wideRank 12879858 235 512 = 250269 := by
  let rows : List (ℕ × ℕ) := [(8,2230),(8,2193),(8,2156),(8,4283),(8,2114),(8,4189),(8,2049),(8,2039),(8,2024),(8,2006),(8,1980),(8,1955),(8,1926),(8,1906),(8,1890),(8,3736)]
  have ok : pairChunksOK wideRank 12879858 (235+384) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=128) rows nearFifteenPacked2 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenPacked4 : pairedTerms wideRank 12879858 235 1024 = 350837 := by
  let rows : List (ℕ × ℕ) := [(32,9081),(32,5219),(32,10073),(32,6430),(32,6231),(32,7469),(32,5765),(32,6963),(32,8012),(32,6435),(32,6193),(32,6015),(32,2328),(32,5670),(32,4390),(32,4294)]
  have ok : pairChunksOK wideRank 12879858 (235+512) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=512) rows nearFifteenPacked3 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenPacked5 : pairedTerms wideRank 12879858 235 1664 = 419269 := by
  let rows : List (ℕ × ℕ) := [(32,5158),(32,7029),(32,981),(32,3778),(32,1831),(32,5350),(32,4330),(32,5020),(32,2430),(32,3952),(32,4582),(32,3726),(64,4985),(64,5376),(64,5106),(64,4798)]
  have ok : pairChunksOK wideRank 12879858 (235+1024) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=640) rows nearFifteenPacked4 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenPacked6 : pairedTerms wideRank 12879858 235 2688 = 466942 := by
  let rows : List (ℕ × ℕ) := [(64,3981),(64,4830),(64,5020),(64,4224),(64,2218),(64,3757),(64,3129),(64,3638),(64,3046),(64,1270),(64,2388),(64,2175),(64,3007),(64,1822),(64,1864),(64,1304)]
  have ok : pairChunksOK wideRank 12879858 (235+1664) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=1024) rows nearFifteenPacked5 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenPacked7 : pairedTerms wideRank 12879858 235 3354 = 473702 := by
  let rows : List (ℕ × ℕ) := [(64,1186),(64,1212),(64,803),(64,706),(64,812),(64,596),(64,667),(64,348),(64,240),(64,181),(26,9)]
  have ok : pairChunksOK wideRank 12879858 (235+2688) rows = true := by
    dsimp only [rows]
    repeat' (apply pairChunks_cons; · decide +kernel)
    rfl
  exact sumFromRows (b:=666) rows nearFifteenPacked6 ok (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenPairs : ∃ rank : ℕ → ℕ, (∀ z < 102400, rank z = Nat.count Nat.Prime z) ∧
    (∑ p ∈ Finset.Ico 235 (235+3354), if p.Prime then rank (12879858/p+1)-rank p else 0) = 473702 := by
  exact ⟨wideRank, fun _ h => wideRank_sound h, (pairedTerms_sum wideRank 12879858 235 3354).symm.trans nearFifteenPacked7⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenEndpoint : Nat.count Nat.Prime 12879859 = 841982 := by
  obtain ⟨rank,reads,total⟩ := nearFifteenPairs
  have p := @rank_interval_transfer 12879858 235 3354 102400 473702 rank
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) reads total
  exact @count_from_meissel_values 234 12879858 1315634 51 473702 841982
    (by decide) (by decide) (by decide) nearFifteenSurvivors (by decide +kernel) p (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearFifteenPrime : Nat.nth Nat.Prime 841982 = 12879859 := by
  rw [←nearFifteenEndpoint]
  exact Nat.nth_count (by norm_num : Nat.Prime 12879859)

namespace PartnerGap

private def nearbyFifteenPr : List ℕ := [12879859,12879883,12879887,12879913,12879941,12879943,12879947,12879983,12880001,12880003,12880009,12880019,12880061,12880093,12880099,12880103,12880117,12880121,12880129,12880139,12880151,12880171,12880183,12880187,12880199,12880201,12880247,12880261,12880267,12880277,12880279,12880289,12880291,12880319,12880331,12880337,12880393,12880409,12880411,12880447,12880457,12880471,12880487,12880501,12880513,12880523,12880559,12880589,12880649,12880657,12880691,12880709,12880711,12880723,12880729,12880739,12880741,12880783,12880787,12880793,12880811,12880823,12880831,12880859,12880913,12880919,12880927,12880949,12880979,12880997,12880999]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem nearbyFifteenPr_sound : ∀ p ∈ nearbyFifteenPr, Nat.Prime p := by
  apply primes_of_checks
  unfold nearbyFifteenPr
  repeat' (apply primeChecks_cons; · decide +kernel)
  rfl
private def q15Span0 : List ℕ := [0,2,3,2,17,2,5,2,3,2,3181,2,397,2,3,2,5,2,59,2,3,2,7,2,0,2,3,2,0,2,11,2,3,2,13,2,5,2,3,2,263,2,53,2,3,2,5,2,383,2,3,2,11,2,0,2,3,2,3037,2,13,2,3,2,7,2,5,2,3,2,19,2,17,2,3,2,5,2,7,2,3,2,0,2,0,2,3,2,0,2,239,2,3,2,1231,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15SpanOK0 : good nearbyFifteenPr 12879859 q15Span0 = true := by decide +kernel
private def q15Span1 : List ℕ := [5,2,3,2,37,2,2711,2,3,2,5,2,19,2,3,2,13,2,29,2,3,2,11,2,7,2,3,2,0,2,5,2,3,2,269,2,89,2,3,2,5,2,13,2,3,2,0,2,0,2,3,2,7,2,0,2,3,2,67,2,5,2,3,2,0,2,7,2,3,2,5,2,41,2,3,2,29,2,17,2,3,2,1283,2,71,2,3,2,11,2,5,2,3,2,7,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15SpanOK1 : good nearbyFifteenPr 12879955 q15Span1 = true := by decide +kernel
private def q15Span2 : List ℕ := [131,2,3,2,5,2,197,2,3,2,0,2,7,2,3,2,17,2,23,2,3,2,211,2,5,2,3,2,113,2,19,2,3,2,5,2,11,2,3,2,7,2,0,2,3,2,31,2,0,2,3,2,0,2,5,2,3,2,11,2,1493,2,3,2,5,2,0,2,3,2,0,2,157,2,3,2,13,2,0,2,3,2,7,2,5,2,3,2,0,2,181,2,3,2,5,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15SpanOK2 : good nearbyFifteenPr 12880051 q15Span2 = true := by decide +kernel
private def q15Span3 : List ℕ := [7,2,3,2,0,2,11,2,3,2,19,2,31,2,3,2,1153,2,5,2,3,2,17,2,0,2,3,2,5,2,43,2,3,2,37,2,0,2,3,2,0,2,7,2,3,2,73,2,5,2,3,2,0,2,0,2,3,2,5,2,23,2,3,2,61,2,127,2,3,2,7,2,11,2,3,2,277,2,5,2,3,2,1913,2,7,2,3,2,5,2,17,2,3,2,11,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15SpanOK3 : good nearbyFifteenPr 12880147 q15Span3 = true := by decide +kernel
private def q15Span4 : List ℕ := [997,2,3,2,0,2,983,2,3,2,23,2,5,2,3,2,7,2,0,2,3,2,5,2,0,2,3,2,17,2,7,2,3,2,0,2,0,2,3,2,13,2,5,2,3,2,0,2,0,2,3,2,5,2,599,2,3,2,7,2,47,2,3,2,11,2,13,2,3,2,131,2,5,2,3,2,0,2,29,2,3,2,5,2,467,2,3,2,0,2,61,2,3,2,0,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15SpanOK4 : good nearbyFifteenPr 12880243 q15Span4 = true := by decide +kernel
private def q15Span5 : List ℕ := [17,2,3,2,7,2,5,2,3,2,43,2,11,2,3,2,5,2,7,2,3,2,13,2,2039,2,3,2,3121,2,173,2,3,2,11,2,5,2,3,2,29,2,1069,2,3,2,5,2,13,2,3,2,23,2,0,2,3,2,47,2,7,2,3,2,37,2,5,2,3,2,0,2,0,2,3,2,5,2,11,2,3,2,109,2,19,2,3,2,7,2,101,2,3,2,1867,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15SpanOK5 : good nearbyFifteenPr 12880339 q15Span5 = true := by decide +kernel
private def q15Span6 : List ℕ := [5,2,3,2,11,2,7,2,3,2,5,2,0,2,3,2,151,2,569,2,3,2,0,2,103,2,3,2,449,2,5,2,3,2,7,2,0,2,3,2,5,2,37,2,3,2,3229,2,7,2,3,2,0,2,1439,2,3,2,2333,2,5,2,3,2,19,2,0,2,3,2,5,2,1297,2,3,2,7,2,0,2,3,2,13,2,41,2,3,2,0,2,5,2,3,2,23,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15SpanOK6 : good nearbyFifteenPr 12880435 q15Span6 = true := by decide +kernel
private def q15Span7 : List ℕ := [31,2,3,2,5,2,19,2,3,2,587,2,13,2,3,2,673,2,11,2,3,2,7,2,5,2,3,2,0,2,359,2,3,2,5,2,7,2,3,2,11,2,293,2,3,2,17,2,3343,2,3,2,257,2,5,2,3,2,0,2,3371,2,3,2,5,2,3571,2,3,2,41,2,137,2,3,2,43,2,7,2,3,2,19,2,5,2,3,2,2693,2,13,2,3,2,5,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15SpanOK7 : good nearbyFifteenPr 12880531 q15Span7 = true := by decide +kernel
private def q15Span8 : List ℕ := [193,2,3,2,73,2,2609,2,3,2,7,2,109,2,3,2,53,2,5,2,3,2,0,2,7,2,3,2,5,2,0,2,3,2,179,2,487,2,3,2,23,2,29,2,3,2,13,2,5,2,3,2,7,2,11,2,3,2,5,2,83,2,3,2,0,2,7,2,3,2,683,2,13,2,3,2,11,2,5,2,3,2,0,2,0,2,3,2,5,2,31,2,3,2,7,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15SpanOK8 : good nearbyFifteenPr 12880627 q15Span8 = true := by decide +kernel
private def q15Span9 : List ℕ := [0,2,3,2,19,2,0,2,3,2,1709,2,5,2,3,2,0,2,0,2,3,2,5,2,11,2,3,2,13,2,151,2,3,2,113,2,23,2,3,2,7,2,5,2,3,2,11,2,619,2,3,2,5,2,7,2,3,2,17,2,0,2,3,2,0,2,479,2,3,2,0,2,5,2,3,2,307,2,461,2,3,2,5,2,2281,2,3,2,0,2,11,2,3,2,67,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15SpanOK9 : good nearbyFifteenPr 12880723 q15Span9 = true := by decide +kernel
private def q15Span10 : List ℕ := [7,2,3,2,0,2,5,2,3,2,13,2,0,2,3,2,5,2,131,2,3,2,19,2,29,2,3,2,7,2,17,2,3,2,83,2,5,2,3,2,0,2,7,2,3,2,5,2,47,2,3,2,79,2,2339,2,3,2,137,2,11,2,3,2,17,2,5,2,3,2,7,2,71,2,3,2,5,2,23,2,3,2,11,2,7,2,3,2,13,2,1667,2,3,2,0,2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15SpanOK10 : good nearbyFifteenPr 12880819 q15Span10 = true := by decide +kernel
private def q15Span11 : List ℕ := [5,2,3,2,0,2,37,2,3,2,5,2,0,2,3,2,7,2,13,2,3,2,1249,2,59,2,3,2,23,2,5,2,3,2,0,2,17,2,3,2,5,2,389,2,3,2,47,2,2377,2,3,2,11,2,613,2,3,2,7,2,5,2,3,2,0,2,107,2,3,2,5,2,7,2,3,2,139,2,19,2,3,2,0,2,0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15SpanOK11 : good nearbyFifteenPr 12880915 q15Span11 = true := by decide +kernel
private def q15Tail11 := q15Span11
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15Good11 : good nearbyFifteenPr 12880915 q15Tail11 = true :=
  q15SpanOK11
private def q15Tail10 := q15Span10 ++ q15Tail11
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15Good10 : good nearbyFifteenPr 12880819 q15Tail10 = true :=
  good_append nearbyFifteenPr q15Span10 q15Tail11 12880819 q15SpanOK10 q15Good11
private def q15Tail9 := q15Span9 ++ q15Tail10
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15Good9 : good nearbyFifteenPr 12880723 q15Tail9 = true :=
  good_append nearbyFifteenPr q15Span9 q15Tail10 12880723 q15SpanOK9 q15Good10
private def q15Tail8 := q15Span8 ++ q15Tail9
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15Good8 : good nearbyFifteenPr 12880627 q15Tail8 = true :=
  good_append nearbyFifteenPr q15Span8 q15Tail9 12880627 q15SpanOK8 q15Good9
private def q15Tail7 := q15Span7 ++ q15Tail8
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15Good7 : good nearbyFifteenPr 12880531 q15Tail7 = true :=
  good_append nearbyFifteenPr q15Span7 q15Tail8 12880531 q15SpanOK7 q15Good8
private def q15Tail6 := q15Span6 ++ q15Tail7
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15Good6 : good nearbyFifteenPr 12880435 q15Tail6 = true :=
  good_append nearbyFifteenPr q15Span6 q15Tail7 12880435 q15SpanOK6 q15Good7
private def q15Tail5 := q15Span5 ++ q15Tail6
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15Good5 : good nearbyFifteenPr 12880339 q15Tail5 = true :=
  good_append nearbyFifteenPr q15Span5 q15Tail6 12880339 q15SpanOK5 q15Good6
private def q15Tail4 := q15Span4 ++ q15Tail5
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15Good4 : good nearbyFifteenPr 12880243 q15Tail4 = true :=
  good_append nearbyFifteenPr q15Span4 q15Tail5 12880243 q15SpanOK4 q15Good5
private def q15Tail3 := q15Span3 ++ q15Tail4
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15Good3 : good nearbyFifteenPr 12880147 q15Tail3 = true :=
  good_append nearbyFifteenPr q15Span3 q15Tail4 12880147 q15SpanOK3 q15Good4
private def q15Tail2 := q15Span2 ++ q15Tail3
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15Good2 : good nearbyFifteenPr 12880051 q15Tail2 = true :=
  good_append nearbyFifteenPr q15Span2 q15Tail3 12880051 q15SpanOK2 q15Good3
private def q15Tail1 := q15Span1 ++ q15Tail2
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15Good1 : good nearbyFifteenPr 12879955 q15Tail1 = true :=
  good_append nearbyFifteenPr q15Span1 q15Tail2 12879955 q15SpanOK1 q15Good2
private def q15Tail0 := q15Span0 ++ q15Tail1
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15Good0 : good nearbyFifteenPr 12879859 q15Tail0 = true :=
  good_append nearbyFifteenPr q15Span0 q15Tail1 12879859 q15SpanOK0 q15Good1
private def q15Rows0 : List (ℕ × ℕ × ℕ × ℕ) := [(201009,2765039,842021,12880411),(201010,2765053,842006,12880187),(201012,2765099,842008,12880201)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15RowsOK0 : q15Rows0.all (rowOK inputPr nearbyFifteenPr inputSuffix0 q15Tail0 2764891 201000 12879859 841982) = true := by decide +kernel
private def q15Rows1 : List (ℕ × ℕ × ℕ × ℕ) := [(201015,2765131,842007,12880199),(201016,2765143,842006,12880187),(201021,2765207,842005,12880183)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15RowsOK1 : q15Rows1.all (rowOK inputPr nearbyFifteenPr inputSuffix0 q15Tail0 2764891 201000 12879859 841982) = true := by decide +kernel
private def q15Rows2 : List (ℕ × ℕ × ℕ × ℕ) := [(201028,2765281,842030,12880589),(201047,2765519,842035,12880711),(201054,2765641,842038,12880739)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15RowsOK2 : q15Rows2.all (rowOK inputPr nearbyFifteenPr inputSuffix0 q15Tail0 2764891 201000 12879859 841982) = true := by decide +kernel
private def q15Rows3 : List (ℕ × ℕ × ℕ × ℕ) := [(201058,2765731,842030,12880589),(201059,2765753,841999,12880117),(201060,2765767,841990,12879983)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15RowsOK3 : q15Rows3.all (rowOK inputPr nearbyFifteenPr inputSuffix0 q15Tail0 2764891 201000 12879859 841982) = true := by decide +kernel
private def q15Rows4 : List (ℕ × ℕ × ℕ × ℕ) := [(201066,2765821,842038,12880739),(201068,2765837,842036,12880723),(201078,2765953,842052,12880997)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15RowsOK4 : q15Rows4.all (rowOK inputPr nearbyFifteenPr inputSuffix0 q15Tail0 2764891 201000 12879859 841982) = true := by decide +kernel
private def q15Rows5 : List (ℕ × ℕ × ℕ × ℕ) := [(201083,2766059,842035,12880711),(201085,2766119,842039,12880741),(201092,2766227,841996,12880093)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15RowsOK5 : q15Rows5.all (rowOK inputPr nearbyFifteenPr inputSuffix0 q15Tail0 2764891 201000 12879859 841982) = true := by decide +kernel
private def q15Rows6 : List (ℕ × ℕ × ℕ × ℕ) := [(201098,2766293,842032,12880657),(201099,2766301,842031,12880649),(201101,2766329,842035,12880711)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15RowsOK6 : q15Rows6.all (rowOK inputPr nearbyFifteenPr inputSuffix0 q15Tail0 2764891 201000 12879859 841982) = true := by decide +kernel
private def q15Rows7 : List (ℕ × ℕ × ℕ × ℕ) := [(201103,2766341,842053,12880999),(201105,2766367,842047,12880913),(201108,2766487,841990,12879983)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15RowsOK7 : q15Rows7.all (rowOK inputPr nearbyFifteenPr inputSuffix0 q15Tail0 2764891 201000 12879859 841982) = true := by decide +kernel
private def q15Rows8 : List (ℕ × ℕ × ℕ × ℕ) := [(201113,2766581,841983,12879859),(201115,2766593,841999,12880117),(201117,2766623,841999,12880117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15RowsOK8 : q15Rows8.all (rowOK inputPr nearbyFifteenPr inputSuffix0 q15Tail0 2764891 201000 12879859 841982) = true := by decide +kernel
private def q15Rows9 : List (ℕ × ℕ × ℕ × ℕ) := [(201118,2766637,841990,12879983),(201119,2766649,841987,12879941),(201120,2766661,842030,12880589)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem q15RowsOK9 : q15Rows9.all (rowOK inputPr nearbyFifteenPr inputSuffix0 q15Tail0 2764891 201000 12879859 841982) = true := by decide +kernel
private def q15Rows : List (ℕ × ℕ × ℕ × ℕ) := q15Rows0 ++ q15Rows1 ++ q15Rows2 ++ q15Rows3 ++ q15Rows4 ++ q15Rows5 ++ q15Rows6 ++ q15Rows7 ++ q15Rows8 ++ q15Rows9
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem thirty_witnesses (start : Nat.count Nat.Prime 2764891 = 201000) (base : Nat.count Nat.Prime 12879859 = 841982) :
    ∀ r ∈ q15Rows, 0 < r.2.2.1 ∧ (r.2.2.1+r.1) ∣ (Nat.nth Nat.Prime (r.2.2.1-1)+Nat.nth Nat.Prime (r.1-1)) := by
  have all : q15Rows.all (rowOK inputPr nearbyFifteenPr inputSuffix0 q15Tail0 2764891 201000 12879859 841982) = true := by simp only [q15Rows, List.all_append, q15RowsOK0, q15RowsOK1, q15RowsOK2, q15RowsOK3, q15RowsOK4, q15RowsOK5, q15RowsOK6, q15RowsOK7, q15RowsOK8, q15RowsOK9, Bool.and_self]
  rintro ⟨n,s,m,x⟩ mem
  exact rowOK_sound inputPr nearbyFifteenPr inputSuffix0 q15Tail0 2764891 201000 12879859 841982
    inputPr_sound nearbyFifteenPr_sound inputGood0 q15Good0 start base n s m x (List.all_eq_true.mp all (n,s,m,x) mem)

private def last18Pr : List ℕ := [204663737,204663751,204663769,204663773,204663779,204663827,204663847,204663857,204663859,204663863,204663883,204663887,204663911,204663917,204663931,204663937,204663947,204663971,204663989,204663997,204664001,204664013,204664063,204664073,204664079,204664099,204664123,204664129,204664153,204664157,204664231,204664237,204664259,204664261,204664283,204664289,204664307,204664337,204664379,204664433,204664441,204664457,204664459,204664507,204664531,204664553,204664567,204664591,204664601,204664609,204664619,204664631,204664657,204664673,204664703,204664721,204664763,204664783,204664793,204664843,204664847,204664849,204664897,204664909,204664937,204664949,204664963,204664981,204664987,204665009,204665011,204665033,204665047,204665089,204665137,204665143,204665173,204665177,204665179,204665183,204665189,204665233,204665269,204665281,204665287,204665297,204665299,204665333,204665341,204665353,204665371,204665387,204665411,204665413,204665437,204665449,204665459,204665519,204665543,204665579,204665599,204665621,204665639,204665653,204665711,204665717,204665719,204665743,204665761,204665779,204665801]

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem last18Pr_sound : ∀ p ∈ last18Pr, Nat.Prime p := by
  apply primes_of_checks
  unfold last18Pr
  repeat' (apply primeChecks_cons; · decide +kernel)
  rfl

private def last18Span0 : List ℕ := [0,2,7,2,3,2,59,2,5,2,3,2,73,2,0,2,3,2,5,2,1181,2,3,2,37,2,19,2,3,2,7,2,0,2,3,2,0,2,5,2,3,2,0,2,7,2,3,2,5,2,157,2,3,2,3947,2,53,2,3,2,13,2,17,2,3,2,47,2,5,2,3,2,7,2,11,2,3,2,5,2,29,2,3,2,23,2,7,2,3,2,0,2,31,2,3,2]

private theorem last18SpanOK0 : good last18Pr 204663737 last18Span0 = true := by decide +kernel

private def last18Span1 : List ℕ := [11,2,5,2,3,2,19,2,41,2,3,2,5,2,0,2,3,2,7,2,13553,2,3,2,0,2,0,2,3,2,0,2,5,2,3,2,593,2,2731,2,3,2,5,2,11,2,3,2,211,2,0,2,3,2,0,2,97,2,3,2,7,2,5,2,3,2,11,2,13,2,3,2,5,2,7,2,3,2,0,2,23,2,3,2,0,2,12611,2,3,2,41,2,5,2,3,2]

private theorem last18SpanOK1 : good last18Pr 204663833 last18Span1 = true := by decide +kernel

private def last18Span2 : List ℕ := [107,2,0,2,3,2,5,2,0,2,3,2,163,2,11,2,3,2,0,2,7,2,3,2,13,2,5,2,3,2,23,2,43,2,3,2,5,2,61,2,3,2,0,2,83,2,3,2,7,2,13,2,3,2,37,2,5,2,3,2,0,2,7,2,3,2,5,2,0,2,3,2,0,2,17,2,3,2,587,2,11,2,3,2,0,2,5,2,3,2,7,2,491,2,3,2]

private theorem last18SpanOK2 : good last18Pr 204663929 last18Span2 = true := by decide +kernel

private def last18Span3 : List ℕ := [5,2,5323,2,3,2,11,2,7,2,3,2,17,2,8287,2,3,2,6269,2,5,2,3,2,29,2,23,2,3,2,5,2,13,2,3,2,7,2,0,2,3,2,19,2,719,2,3,2,0,2,5,2,3,2,0,2,10937,2,3,2,5,2,41,2,3,2,11897,2,383,2,3,2,11,2,0,2,3,2,7,2,5,2,3,2,13,2,53,2,3,2,5,2,7,2,3,2]

private theorem last18SpanOK3 : good last18Pr 204664025 last18Span3 = true := by decide +kernel

private def last18Span4 : List ℕ := [181,2,0,2,3,2,313,2,0,2,3,2,43,2,5,2,3,2,17,2,11,2,3,2,5,2,8233,2,3,2,467,2,0,2,3,2,0,2,7,2,3,2,11,2,5,2,3,2,41,2,233,2,3,2,5,2,109,2,3,2,19,2,127,2,3,2,7,2,23,2,3,2,103,2,5,2,3,2,7187,2,7,2,3,2,5,2,11,2,3,2,61,2,13,2,3,2]

private theorem last18SpanOK4 : good last18Pr 204664121 last18Span4 = true := by decide +kernel

private def last18Span5 : List ℕ := [53,2,19,2,3,2,29,2,5,2,3,2,7,2,0,2,3,2,5,2,0,2,3,2,17,2,7,2,3,2,3847,2,641,2,3,2,2531,2,5,2,3,2,0,2,0,2,3,2,5,2,163,2,3,2,7,2,11,2,3,2,97,2,37,2,3,2,0,2,5,2,3,2,0,2,13,2,3,2,5,2,67,2,3,2,1279,2,211,2,3,2,0,2,17,2,3,2]

private theorem last18SpanOK5 : good last18Pr 204664217 last18Span5 = true := by decide +kernel

private def last18Span6 : List ℕ := [7,2,5,2,3,2,509,2,419,2,3,2,5,2,7,2,3,2,191,2,19,2,3,2,0,2,11,2,3,2,13,2,5,2,3,2,271,2,499,2,3,2,5,2,107,2,3,2,11,2,173,2,3,2,47,2,7,2,3,2,23,2,5,2,3,2,0,2,1483,2,3,2,5,2,31,2,3,2,43,2,317,2,3,2,7,2,103,2,3,2,2903,2,5,2,3,2]

private theorem last18SpanOK6 : good last18Pr 204664313 last18Span6 = true := by decide +kernel

private def last18Span7 : List ℕ := [19,2,7,2,3,2,5,2,347,2,3,2,13,2,13901,2,3,2,11,2,53,2,3,2,0,2,5,2,3,2,7,2,0,2,3,2,5,2,13,2,3,2,59,2,7,2,3,2,0,2,0,2,3,2,149,2,5,2,3,2,11831,2,11,2,3,2,5,2,43,2,3,2,7,2,179,2,3,2,1583,2,89,2,3,2,11,2,5,2,3,2,13,2,37,2,3,2]

private theorem last18SpanOK7 : good last18Pr 204664409 last18Span7 = true := by decide +kernel

private def last18Span8 : List ℕ := [5,2,0,2,3,2,23,2,17,2,3,2,9601,2,421,2,3,2,7,2,5,2,3,2,71,2,0,2,3,2,5,2,7,2,3,2,5333,2,239,2,3,2,17,2,8429,2,3,2,0,2,5,2,3,2,11,2,19,2,3,2,5,2,0,2,3,2,29,2,31,2,3,2,13,2,7,2,3,2,113,2,5,2,3,2,79,2,0,2,3,2,5,2,6679,2,3,2]

private theorem last18SpanOK8 : good last18Pr 204664505 last18Span8 = true := by decide +kernel

private def last18Span9 : List ℕ := [0,2,11,2,3,2,7,2,0,2,3,2,109,2,5,2,3,2,0,2,7,2,3,2,5,2,821,2,3,2,0,2,2447,2,3,2,19,2,5471,2,3,2,1471,2,5,2,3,2,7,2,8543,2,3,2,5,2,0,2,3,2,41,2,7,2,3,2,89,2,11,2,3,2,0,2,5,2,3,2,167,2,13,2,3,2,5,2,29,2,3,2,7,2,947,2,3,2]

private theorem last18SpanOK9 : good last18Pr 204664601 last18Span9 = true := by decide +kernel

private def last18Span10 : List ℕ := [31,2,61,2,3,2,0,2,5,2,3,2,173,2,137,2,3,2,5,2,17,2,3,2,0,2,37,2,3,2,193,2,157,2,3,2,7,2,5,2,3,2,8237,2,23,2,3,2,5,2,7,2,3,2,17,2,313,2,3,2,11,2,13,2,3,2,0,2,5,2,3,2,661,2,73,2,3,2,5,2,257,2,3,2,3517,2,0,2,3,2,23,2,7,2,3,2]

private theorem last18SpanOK10 : good last18Pr 204664697 last18Span10 = true := by decide +kernel

private def last18Span11 : List ℕ := [0,2,5,2,3,2,8599,2,11,2,3,2,5,2,4871,2,3,2,13,2,71,2,3,2,7,2,17,2,3,2,11,2,5,2,3,2,1231,2,7,2,3,2,5,2,13,2,3,2,179,2,0,2,3,2,0,2,0,2,3,2,17,2,5,2,3,2,7,2,29,2,3,2,5,2,11,2,3,2,37,2,7,2,3,2,3767,2,23,2,3,2,31,2,5,2,3,2]

private theorem last18SpanOK11 : good last18Pr 204664793 last18Span11 = true := by decide +kernel

private def last18Span12 : List ℕ := [11,2,271,2,3,2,5,2,0,2,3,2,7,2,19,2,3,2,41,2,0,2,3,2,331,2,5,2,3,2,29,2,17,2,3,2,5,2,307,2,3,2,47,2,11,2,3,2,0,2,9649,2,3,2,7,2,5,2,3,2,0,2,521,2,3,2,5,2,7,2,3,2,1907,2,0,2,3,2,13,2,83,2,3,2,547,2,5,2,3,2,19,2,0,2,3,2]

private theorem last18SpanOK12 : good last18Pr 204664889 last18Span12 = true := by decide +kernel

private def last18Span13 : List ℕ := [5,2,0,2,3,2,5437,2,13,2,3,2,2297,2,7,2,3,2,491,2,5,2,3,2,0,2,0,2,3,2,5,2,19,2,3,2,11,2,17,2,3,2,7,2,2459,2,3,2,0,2,5,2,3,2,6607,2,7,2,3,2,5,2,0,2,3,2,277,2,97,2,3,2,17,2,149,2,3,2,23,2,5,2,3,2,7,2,13,2,3,2,5,2,1693,2,3,2]

private theorem last18SpanOK13 : good last18Pr 204664985 last18Span13 = true := by decide +kernel

private def last18Span14 : List ℕ := [5801,2,7,2,3,2,11,2,0,2,3,2,19,2,5,2,3,2,131,2,67,2,3,2,5,2,5711,2,3,2,7,2,193,2,3,2,349,2,47,2,3,2,13,2,5,2,3,2,139,2,11,2,3,2,5,2,0,2,3,2,601,2,0,2,3,2,211,2,13,2,3,2,7,2,5,2,3,2,17,2,3433,2,3,2,5,2,7,2,3,2,53,2,0,2,3,2]

private theorem last18SpanOK14 : good last18Pr 204665081 last18Span14 = true := by decide +kernel

private def last18Span15 : List ℕ := [0,2,0,2,3,2,0,2,5,2,3,2,0,2,1033,2,3,2,5,2,11,2,3,2,13,2,929,2,3,2,19,2,7,2,3,2,47,2,5,2,3,2,11,2,79,2,3,2,5,2,13,2,3,2,2879,2,0,2,3,2,7,2,71,2,3,2,227,2,5,2,3,2,151,2,7,2,3,2,5,2,367,2,3,2,17,2,11,2,3,2,29,2,0,2,3,2]

private theorem last18SpanOK15 : good last18Pr 204665177 last18Span15 = true := by decide +kernel

private def last18Span16 : List ℕ := [1319,2,5,2,3,2,7,2,0,2,3,2,5,2,0,2,3,2,257,2,7,2,3,2,0,2,0,2,3,2,1297,2,5,2,3,2,61,2,739,2,3,2,5,2,31,2,3,2,7,2,12743,2,3,2,953,2,11,2,3,2,0,2,5,2,3,2,23,2,0,2,3,2,5,2,167,2,3,2,11,2,0,2,3,2,13,2,19,2,3,2,7,2,5,2,3,2]

private theorem last18SpanOK16 : good last18Pr 204665273 last18Span16 = true := by decide +kernel

private def last18Span17 : List ℕ := [67,2,0,2,3,2,5,2,7,2,3,2,71,2,13,2,3,2,0,2,37,2,3,2,10627,2,5,2,3,2,41,2,47,2,3,2,5,2,139,2,3,2,0,2,0,2,3,2,11,2,7,2,3,2,43,2,5,2,3,2,103,2,17,2,3,2,5,2,0,2,3,2,29,2,1283,2,3,2,7,2,0,2,3,2,127,2,5,2,3,2,0,2,7,2,3,2]

private theorem last18SpanOK17 : good last18Pr 204665369 last18Span17 = true := by decide +kernel

private def last18Span18 : List ℕ := [5,2,83,2,3,2,2917,2,19,2,3,2,23,2,4423,2,3,2,11,2,5,2,3,2,7,2,101,2,3,2,5,2,3677,2,3,2,73,2,7,2,3,2,281,2,43,2,3,2,13,2,5,2,3,2,0,2,12577,2,3,2,5,2,11,2,3,2,7,2,17,2,3,2,37,2,13,2,3,2,0,2,5,2,3,2,11,2,151,2,3,2,5,2,29,2,3,2]

private theorem last18SpanOK18 : good last18Pr 204665465 last18Span18 = true := by decide +kernel

private def last18Span19 : List ℕ := [3221,2,41,2,3,2,17,2,23,2,3,2,7,2,5,2,3,2,0,2,1381,2,3,2,5,2,7,2,3,2,13,2,11,2,3,2,2089,2,0,2,3,2,3863,2,5,2,3,2,223,2,37,2,3,2,5,2,13,2,3,2,0,2,131,2,3,2,31,2,7,2,3,2,83,2,5,2,3,2,0,2,107,2,3,2,5,2,73,2,3,2,251,2,0,2,3,2]

private theorem last18SpanOK19 : good last18Pr 204665561 last18Span19 = true := by decide +kernel

private def last18Span20 : List ℕ := [7,2,11,2,3,2,19,2,5,2,3,2,13,2,7,2,3,2,5,2,433,2,3,2,11,2,47,2,3,2,617,2,31,2,3,2,101,2,5,2,3,2,7,2,19,2,3,2,5,2,23,2,3,2,0,2,7,2,3,2,0,2,0,2,3,2,2633,2,5,2,3,2,199,2,29,2,3,2,5,2,17,2,3,2,7,2,0,2,3,2,11,2,59,2,3,2]

private theorem last18SpanOK20 : good last18Pr 204665657 last18Span20 = true := by decide +kernel

private def last18Span21 : List ℕ := [23,2,5,2,3,2,37,2,0,2,3,2,5,2,43,2,3,2,17,2,13,2,3,2,19,2,0,2,3,2,7,2,5,2,3,2,29,2,11,2,3,2,5,2,7,2,3,2,0]

private theorem last18SpanOK21 : good last18Pr 204665753 last18Span21 = true := by decide +kernel

private def last18Tail21 := last18Span21

private theorem last18Good21 : good last18Pr 204665753 last18Tail21 = true := last18SpanOK21

private def last18Tail20 := last18Span20 ++ last18Tail21

private theorem last18Good20 : good last18Pr 204665657 last18Tail20 = true := good_append last18Pr last18Span20 last18Tail21 204665657 last18SpanOK20 last18Good21

private def last18Tail19 := last18Span19 ++ last18Tail20

private theorem last18Good19 : good last18Pr 204665561 last18Tail19 = true := good_append last18Pr last18Span19 last18Tail20 204665561 last18SpanOK19 last18Good20

private def last18Tail18 := last18Span18 ++ last18Tail19

private theorem last18Good18 : good last18Pr 204665465 last18Tail18 = true := good_append last18Pr last18Span18 last18Tail19 204665465 last18SpanOK18 last18Good19

private def last18Tail17 := last18Span17 ++ last18Tail18

private theorem last18Good17 : good last18Pr 204665369 last18Tail17 = true := good_append last18Pr last18Span17 last18Tail18 204665369 last18SpanOK17 last18Good18

private def last18Tail16 := last18Span16 ++ last18Tail17

private theorem last18Good16 : good last18Pr 204665273 last18Tail16 = true := good_append last18Pr last18Span16 last18Tail17 204665273 last18SpanOK16 last18Good17

private def last18Tail15 := last18Span15 ++ last18Tail16

private theorem last18Good15 : good last18Pr 204665177 last18Tail15 = true := good_append last18Pr last18Span15 last18Tail16 204665177 last18SpanOK15 last18Good16

private def last18Tail14 := last18Span14 ++ last18Tail15

private theorem last18Good14 : good last18Pr 204665081 last18Tail14 = true := good_append last18Pr last18Span14 last18Tail15 204665081 last18SpanOK14 last18Good15

private def last18Tail13 := last18Span13 ++ last18Tail14

private theorem last18Good13 : good last18Pr 204664985 last18Tail13 = true := good_append last18Pr last18Span13 last18Tail14 204664985 last18SpanOK13 last18Good14

private def last18Tail12 := last18Span12 ++ last18Tail13

private theorem last18Good12 : good last18Pr 204664889 last18Tail12 = true := good_append last18Pr last18Span12 last18Tail13 204664889 last18SpanOK12 last18Good13

private def last18Tail11 := last18Span11 ++ last18Tail12

private theorem last18Good11 : good last18Pr 204664793 last18Tail11 = true := good_append last18Pr last18Span11 last18Tail12 204664793 last18SpanOK11 last18Good12

private def last18Tail10 := last18Span10 ++ last18Tail11

private theorem last18Good10 : good last18Pr 204664697 last18Tail10 = true := good_append last18Pr last18Span10 last18Tail11 204664697 last18SpanOK10 last18Good11

private def last18Tail9 := last18Span9 ++ last18Tail10

private theorem last18Good9 : good last18Pr 204664601 last18Tail9 = true := good_append last18Pr last18Span9 last18Tail10 204664601 last18SpanOK9 last18Good10

private def last18Tail8 := last18Span8 ++ last18Tail9

private theorem last18Good8 : good last18Pr 204664505 last18Tail8 = true := good_append last18Pr last18Span8 last18Tail9 204664505 last18SpanOK8 last18Good9

private def last18Tail7 := last18Span7 ++ last18Tail8

private theorem last18Good7 : good last18Pr 204664409 last18Tail7 = true := good_append last18Pr last18Span7 last18Tail8 204664409 last18SpanOK7 last18Good8

private def last18Tail6 := last18Span6 ++ last18Tail7

private theorem last18Good6 : good last18Pr 204664313 last18Tail6 = true := good_append last18Pr last18Span6 last18Tail7 204664313 last18SpanOK6 last18Good7

private def last18Tail5 := last18Span5 ++ last18Tail6

private theorem last18Good5 : good last18Pr 204664217 last18Tail5 = true := good_append last18Pr last18Span5 last18Tail6 204664217 last18SpanOK5 last18Good6

private def last18Tail4 := last18Span4 ++ last18Tail5

private theorem last18Good4 : good last18Pr 204664121 last18Tail4 = true := good_append last18Pr last18Span4 last18Tail5 204664121 last18SpanOK4 last18Good5

private def last18Tail3 := last18Span3 ++ last18Tail4

private theorem last18Good3 : good last18Pr 204664025 last18Tail3 = true := good_append last18Pr last18Span3 last18Tail4 204664025 last18SpanOK3 last18Good4

private def last18Tail2 := last18Span2 ++ last18Tail3

private theorem last18Good2 : good last18Pr 204663929 last18Tail2 = true := good_append last18Pr last18Span2 last18Tail3 204663929 last18SpanOK2 last18Good3

private def last18Tail1 := last18Span1 ++ last18Tail2

private theorem last18Good1 : good last18Pr 204663833 last18Tail1 = true := good_append last18Pr last18Span1 last18Tail2 204663833 last18SpanOK1 last18Good2

private def last18Tail0 := last18Span0 ++ last18Tail1

private theorem last18Good0 : good last18Pr 204663737 last18Tail0 = true := good_append last18Pr last18Span0 last18Tail1 204663737 last18SpanOK0 last18Good1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem partner201050 (input_anchor : Nat.count Nat.Prime 2764891 = 201000)
    (partner_anchor : Nat.count Nat.Prime 204663737 = 11322799) :
    0 < (11322840 : ℕ) ∧ (11322840+201050) ∣ (Nat.nth Nat.Prime (11322840-1)+Nat.nth Nat.Prime (201050-1)) :=
  rowOK_sound inputPr last18Pr inputSuffix0 last18Tail0 2764891 201000 204663737 11322799
    inputPr_sound last18Pr_sound inputGood0 last18Good0 input_anchor partner_anchor 201050 2765579 11322840 204664441 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem partner201062 (input_anchor : Nat.count Nat.Prime 2764891 = 201000)
    (partner_anchor : Nat.count Nat.Prime 204663737 = 11322799) :
    0 < (11322800 : ℕ) ∧ (11322800+201062) ∣ (Nat.nth Nat.Prime (11322800-1)+Nat.nth Nat.Prime (201062-1)) :=
  rowOK_sound inputPr last18Pr inputSuffix0 last18Tail0 2764891 201000 204663737 11322799
    inputPr_sound last18Pr_sound inputGood0 last18Good0 input_anchor partner_anchor 201062 2765779 11322800 204663737 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem partner201086 (input_anchor : Nat.count Nat.Prime 2764891 = 201000)
    (partner_anchor : Nat.count Nat.Prime 204663737 = 11322799) :
    0 < (11322907 : ℕ) ∧ (11322907+201086) ∣ (Nat.nth Nat.Prime (11322907-1)+Nat.nth Nat.Prime (201086-1)) :=
  rowOK_sound inputPr last18Pr inputSuffix0 last18Tail0 2764891 201000 204663737 11322799
    inputPr_sound last18Pr_sound inputGood0 last18Good0 input_anchor partner_anchor 201086 2766131 11322907 204665743 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem partner201088 (input_anchor : Nat.count Nat.Prime 2764891 = 201000)
    (partner_anchor : Nat.count Nat.Prime 204663737 = 11322799) :
    0 < (11322910 : ℕ) ∧ (11322910+201088) ∣ (Nat.nth Nat.Prime (11322910-1)+Nat.nth Nat.Prime (201088-1)) :=
  rowOK_sound inputPr last18Pr inputSuffix0 last18Tail0 2764891 201000 204663737 11322799
    inputPr_sound last18Pr_sound inputGood0 last18Good0 input_anchor partner_anchor 201088 2766163 11322910 204665801 (by decide +kernel)

private def last19Pr : List ℕ := [533974901]

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem last19Pr_sound : ∀ p ∈ last19Pr, Nat.Prime p := by
  apply primes_of_checks
  unfold last19Pr
  repeat' (apply primeChecks_cons; · decide +kernel)
  rfl

private def last19Span0 : List ℕ := [0]

private theorem last19SpanOK0 : good last19Pr 533974901 last19Span0 = true := by decide +kernel

private def last19Tail0 := last19Span0

private theorem last19Good0 : good last19Pr 533974901 last19Tail0 = true := last19SpanOK0

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem partner201023 (input_anchor : Nat.count Nat.Prime 2764891 = 201000)
    (partner_anchor : Nat.count Nat.Prime 533974901 = 28048456) :
    0 < (28048457 : ℕ) ∧ (28048457+201023) ∣ (Nat.nth Nat.Prime (28048457-1)+Nat.nth Nat.Prime (201023-1)) :=
  rowOK_sound inputPr last19Pr inputSuffix0 last19Tail0 2764891 201000 533974901 28048456
    inputPr_sound last19Pr_sound inputGood0 last19Good0 input_anchor partner_anchor 201023 2765219 28048457 533974901 (by decide +kernel)

private def last20Pr : List ℕ := [1418926807]

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem last20Pr_sound : ∀ p ∈ last20Pr, Nat.Prime p := by
  apply primes_of_checks
  unfold last20Pr
  repeat' (apply primeChecks_cons; · decide +kernel)
  rfl

private def last20Span0 : List ℕ := [0]

private theorem last20SpanOK0 : good last20Pr 1418926807 last20Span0 = true := by decide +kernel

private def last20Tail0 := last20Span0

private theorem last20Good0 : good last20Pr 1418926807 last20Tail0 = true := last20SpanOK0

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem partner201089 (input_anchor : Nat.count Nat.Prime 2764891 = 201000)
    (partner_anchor : Nat.count Nat.Prime 1418926807 = 70883560) :
    0 < (70883561 : ℕ) ∧ (70883561+201089) ∣ (Nat.nth Nat.Prime (70883561-1)+Nat.nth Nat.Prime (201089-1)) :=
  rowOK_sound inputPr last20Pr inputSuffix0 last20Tail0 2764891 201000 1418926807 70883560
    inputPr_sound last20Pr_sound inputGood0 last20Good0 input_anchor partner_anchor 201089 2766193 70883561 1418926807 (by decide +kernel)

end PartnerGap

end A247824EndpointCounts

namespace OMA.R_OeisA247824_conjecture_1_R1_H1_R1_H3_R1_H2_R1

/-- Absolute ranks at the input endpoints and just below each partner interval. -/
def H1 : Prop := Nat.count Nat.Prime 2764891=201000 ∧ Nat.count Nat.Prime (5800079+1)=400000 ∧
    ∀ w ∈ ([(14,3,4169953,1),(15,12251549,12920507,803442),(16,32431181,34346903,1998754),(17,80488327,85624939,4696248),(18,204663737,213685123,11322799),(19,533974901,547484549,28048456),(20,1418926807,1437285061,70883560),(21,3810541417,3833883007,181384317),(22,10286205949,10312678847,467473575),(23,27839672321,27864080249,1210322439),(24,75423821659,75460712731,3142565941),(26,554879887637,554908861103,21341424845)] : List (ℕ × ℕ × ℕ × ℕ)), Nat.count Nat.Prime w.2.1=w.2.2.2

/-- Check the quotient using only local counts inside the twelve intervals.
The fields of a partner interval are its quotient, first and last prime
values, and the number of primes strictly below its first value. -/
def H2 : Prop :=
  let good := fun (c y : ℕ) => if y ≤ c.sqrt then y.Prime else 1 < y ∧ y.Coprime (((Finset.Icc 2 c.sqrt).filter Nat.Prime).prod id)
  let rank := fun c b a x : ℕ => a + Nat.count (fun k => good c (b+k)) (x-b) + 1
  ∀ s ∈ Finset.Icc 2764891 5800079, good 5800079 s →
    ∃ w ∈ ([(14,3,4169953,1),(15,12251549,12920507,803442),(16,32431181,34346903,1998754),(17,80488327,85624939,4696248),(18,204663737,213685123,11322799),(19,533974901,547484549,28048456),(20,1418926807,1437285061,70883560),(21,3810541417,3833883007,181384317),(22,10286205949,10312678847,467473575),(23,27839672321,27864080249,1210322439),(24,75423821659,75460712731,3142565941),(26,554879887637,554908861103,21341424845)] : List (ℕ × ℕ × ℕ × ℕ)),
    ∃ x ∈ Finset.Icc w.2.1 w.2.2.1, good w.2.2.1 x ∧
      x+s = w.1*(rank w.2.2.1 w.2.1 w.2.2.2 x + rank 5800079 2764891 201000 s)

/-- On a bounded interval the primorial test is exactly primality. -/
def H3 : Prop := ∀ c y : ℕ, y ≤ c → ((if y ≤ c.sqrt then y.Prime else 1 < y ∧ y.Coprime (((Finset.Icc 2 c.sqrt).filter Nat.Prime).prod id)) ↔ y.Prime)

theorem checked_primorial : H3 := by
  intro c y within
  by_cases low : y ≤ c.sqrt
  · simp [low]
  · simp only [if_neg low]
    constructor
    · rintro ⟨above,ok⟩
      by_contra composite
      let p := y.minFac
      have pp : p.Prime := Nat.minFac_prime (by omega)
      have bound : p ≤ c.sqrt := Nat.le_sqrt'.mpr ((Nat.minFac_sq_le_self (by omega) composite).trans within)
      have mem : p∈(Finset.Icc 2 c.sqrt).filter Nat.Prime := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨pp.two_le,bound⟩,pp⟩
      have cp := Nat.coprime_prod_right_iff.mp ok p mem
      have eq : y.gcd p=p := Nat.gcd_eq_right (Nat.minFac_dvd y)
      have one : y.gcd p=1 := cp
      have gt := pp.one_lt
      omega
    · intro prime
      refine ⟨prime.one_lt,Nat.coprime_prod_right_iff.mpr ?_⟩
      intro p hp
      have range := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      apply prime.coprime_iff_not_dvd.mpr
      intro dvd
      have le := Nat.le_of_dvd (by omega : 0 < p) dvd
      omega

private theorem local_count (good : ℕ → Prop) [DecidablePred good] {c b x a : ℕ}
    (sound : ∀ y ≤ c, good y ↔ y.Prime) (lo : b ≤ x) (hi : x ≤ c)
    (anchor : Nat.count Nat.Prime b=a) :
    a+Nat.count (fun k => good (b+k)) (x-b)=Nat.count Nat.Prime x := by
  have eq : Nat.count (fun k => good (b+k)) (x-b)=Nat.count (fun k => (b+k).Prime) (x-b) := by
    rw [Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range]
    congr 1
    ext k
    simp only [Finset.mem_filter,Finset.mem_range]
    constructor
    · rintro ⟨inside,ok⟩; exact ⟨inside,(sound _ (by omega)).mp ok⟩
    · rintro ⟨inside,pr⟩; exact ⟨inside,(sound _ (by omega)).mpr pr⟩
  rw [eq,←anchor,←Nat.count_add,show b+(x-b)=x by omega]

open A247824EndpointCounts

/-- It suffices to certify the small queried ranks, the recursive sieve counts,
and the semiprime sums in the fourteen rows. -/
private theorem anchors_from_meissel (rank : ℕ → ℕ)
    (reads : ∀ r ∈ anchorRows, ∀ z, r.queries z → rank z = Nat.count Nat.Prime z)
    (evidence : ∀ r ∈ anchorRows, r.evidence rank) : H1 := by
  have lookup (x v : ℕ) (mem : (x,v) ∈ anchorRows.map (fun r => (r.upper+1,r.finalCount))) :
      Nat.count Nat.Prime x = v := by
    obtain ⟨r,member,keys⟩ := List.mem_map.mp mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj keys
    exact anchor_count r member rank (reads r member) (evidence r member)
  refine ⟨lookup _ _ (by decide +kernel), lookup _ _ (by decide +kernel), ?_⟩
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact lookup _ _ (by decide +kernel)

/-- A prime-count table correct below 67,520,066 suffices for every lookup.
Each row consists of the inclusive endpoint, cutoff, cutoff rank, survivor count,
semiprime correction, and final rank. The fold computes the survivor count. -/
theorem anchors_from_bounded_counts (rank : ℕ → ℕ)
    (correct : ∀ z, z ≤ 67520065 → rank z = Nat.count Nat.Prime z) :
    let rows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (2764890,140,34,309310,108343,201000), (5800079,179,41,621575,221615,400000),
      (2,1,0,2,0,1), (12251548,230,50,1256748,453355,803442),
      (32431180,318,66,3138697,1140008,1998754), (80488326,431,83,7447070,2750904,4696248),
      (204663736,589,107,18054791,6732098,11322799), (533974900,811,141,44845648,16797332,28048456),
      (1418926806,1123,188,113524909,42641536,70883560), (3810541416,1561,246,291981601,110597529,181384317),
      (10286205948,2174,326,754858963,287385713,467473575), (27839672320,3030,434,1959387832,749065826,1210322439),
      (75423821658,4225,578,5100345157,1957779793,3142565941),
      (554879887636,8217,1029,34792013649,13450589832,21341424845)]
    let sieve := fun (ps : List ℕ) (x : ℕ) =>
      (ps.foldr (fun p (rest : ℕ → ℕ) t => rest t - rest (t/p)) (fun t => t)) x
    (∀ row ∈ rows, let x := row.1; let c := row.2.1
      rank (c+1) = row.2.2.1 ∧
      sieve ((List.range (c+1)).filter (fun p => decide p.Prime)) x = row.2.2.2.1 ∧
      (∑ p ∈ (Finset.Icc (c+1) x.sqrt).filter Nat.Prime, (rank (x/p+1)-rank p)) = row.2.2.2.2.1) → H1 := by
  intro rows sieve checks
  apply anchors_from_meissel rank
  · exact fun r hr z queried => correct z (anchor_query_bound r hr queried)
  · intro r hr
    let tuple := fun a : AnchorRow =>
      (a.upper,a.cutoff,a.cutoffCount,a.survivorsCount,a.pairCount,a.finalCount)
    have member : tuple r ∈ rows := by
      change tuple r ∈ anchorRows.map tuple
      exact List.mem_map.mpr ⟨r,hr,rfl⟩
    obtain ⟨cut,survivors,pairs⟩ := checks (tuple r) member
    refine ⟨cut,?_,pairs⟩
    rw [← fold_survivors]
    exact survivors

/-- There are exactly 803442 primes below the first endpoint of the second partner interval. -/
theorem first_partner_endpoint : Nat.count Nat.Prime 12251549 = 803442 :=
  A247824EndpointCounts.first_partner_endpoint

/-- The second nontrivial partner interval starts after exactly 1998754 primes. -/
theorem second_partner_endpoint : Nat.count Nat.Prime 32431181 = 1998754 :=
  A247824EndpointCounts.second_partner_endpoint

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- The 803443rd prime is the lower endpoint for quotient 15. -/
theorem first_partner_value : Nat.nth Nat.Prime 803442 = 12251549 := by
  rw [←first_partner_endpoint]
  exact Nat.nth_count (by norm_num : Nat.Prime 12251549)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- The 1998755th prime is the lower endpoint for quotient 16. -/
theorem second_partner_value : Nat.nth Nat.Prime 1998754 = 32431181 := by
  rw [←second_partner_endpoint]
  exact Nat.nth_count (by norm_num : Nat.Prime 32431181)

/-- Both input rank anchors required by H1 follow from the certified prime counts. -/
theorem input_endpoint_counts : Nat.count Nat.Prime 2764891 = 201000 ∧ Nat.count Nat.Prime 5800080 = 400000 :=
  ⟨A247824EndpointCounts.lowerInputEndpoint, A247824EndpointCounts.upperInputEndpoint⟩

/-- Explicit partners for the first and last indices of the leased interval. -/
theorem boundary_witnesses :
    (294281 ∈ { m : ℕ | 0 < m ∧ (m+201001) ∣
      (Nat.nth Nat.Prime (m-1) + Nat.nth Nat.Prime (201001-1)) }) ∧
    (803476 ∈ { m : ℕ | 0 < m ∧ (m+400000) ∣
      (Nat.nth Nat.Prime (m-1) + Nat.nth Nat.Prime (400000-1)) }) :=
  A247824EndpointCounts.PartnerGap.boundary_partners input_endpoint_counts.1 input_endpoint_counts.2
    A247824EndpointCounts.firstInputWitnessEndpoint first_partner_endpoint
    A247824EndpointCounts.PartnerGap.partner_gap

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem certified_indices_eq : ([201001,201002,201004,201005,201006,201007,201008,201013,201017,201018,201019,201020,201022,201024,201025,201026,201027,201029,201031,201033,201034,201035,201036,201037,201038,201039,201040,201041,201042,201043,201044,201045,201046,201048,201049,201051,201052,201053,201055,201056,201057,201061,201063,201064,201065,201067,201069,201070,201071,201072,201073,201075,201076,201077,201079,201080,201081,201082,201084,201087,201093,201095,201096,201100,201102,201104,201107,201125,201126,201127,201128] : List ℕ) = A247824EndpointCounts.PartnerGap.verifiedRows.map Prod.fst := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem certified_input_count :
    let indices := ([201001,201002,201004,201005,201006,201007,201008,201013,201017,201018,201019,201020,201022,201024,201025,201026,201027,201029,201031,201033,201034,201035,201036,201037,201038,201039,201040,201041,201042,201043,201044,201045,201046,201048,201049,201051,201052,201053,201055,201056,201057,201061,201063,201064,201065,201067,201069,201070,201071,201072,201073,201075,201076,201077,201079,201080,201081,201082,201084,201087,201093,201095,201096,201100,201102,201104,201107,201125,201126,201127,201128] : List ℕ)
    indices.length = 71 ∧ indices.Nodup := by decide +kernel

theorem certified_input_partners : ∀ n ∈ ([201001,201002,201004,201005,201006,201007,201008,201013,201017,201018,201019,201020,201022,201024,201025,201026,201027,201029,201031,201033,201034,201035,201036,201037,201038,201039,201040,201041,201042,201043,201044,201045,201046,201048,201049,201051,201052,201053,201055,201056,201057,201061,201063,201064,201065,201067,201069,201070,201071,201072,201073,201075,201076,201077,201079,201080,201081,201082,201084,201087,201093,201095,201096,201100,201102,201104,201107,201125,201126,201127,201128] : List ℕ),
    ({ m : ℕ | 0 < m ∧ (m+n) ∣ (Nat.nth Nat.Prime (m-1)+Nat.nth Nat.Prime (n-1)) }).Nonempty := by
  intro n mem
  rw [certified_indices_eq] at mem
  obtain ⟨⟨i,s,m,x⟩,hr,eq⟩ := List.mem_map.mp mem
  change i = n at eq
  subst n
  exact ⟨m, A247824EndpointCounts.PartnerGap.near_interval_witnesses
    input_endpoint_counts.1 A247824EndpointCounts.firstInputWitnessEndpoint (i,s,m,x) hr⟩

/-- The quotient-17 interval starts at the 4696249th prime. -/
theorem third_partner_endpoint : Nat.count Nat.Prime 80488327 = 4696248 :=
  A247824EndpointCounts.third_partner_endpoint

theorem third_partner_value : Nat.nth Nat.Prime 4696248 = 80488327 :=
  A247824EndpointCounts.third_partner_value

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem third_indices_eq : ([201003,201011,201094,201116,201122,201124] : List ℕ) = A247824EndpointCounts.PartnerGap.sixRows.map Prod.fst := by
  decide +kernel

theorem quotient_seventeen_partners : ∀ n ∈ ([201003,201011,201094,201116,201122,201124] : List ℕ),
    ({ m : ℕ | 0 < m ∧ (m+n) ∣ (Nat.nth Nat.Prime (m-1)+Nat.nth Nat.Prime (n-1)) }).Nonempty := by
  intro n mem
  rw [third_indices_eq] at mem
  obtain ⟨⟨i,s,m,x⟩,hr,eq⟩ := List.mem_map.mp mem
  change i = n at eq
  subst n
  exact ⟨m, A247824EndpointCounts.PartnerGap.six_witnesses
    input_endpoint_counts.1 third_partner_endpoint (i,s,m,x) hr⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem sixteen_indices_eq : ([201014,201030,201032,201074,201090,201091,201097,201106,201109,201110,201111,201112,201114,201121,201123] : List ℕ) = A247824EndpointCounts.PartnerGap.sixteenRows.map Prod.fst := by
  decide +kernel

theorem quotient_sixteen_partners : ∀ n ∈ ([201014,201030,201032,201074,201090,201091,201097,201106,201109,201110,201111,201112,201114,201121,201123] : List ℕ),
    ({ m : ℕ | 0 < m ∧ (m+n) ∣ (Nat.nth Nat.Prime (m-1)+Nat.nth Nat.Prime (n-1)) }).Nonempty := by
  intro n mem
  rw [sixteen_indices_eq] at mem
  obtain ⟨⟨i,s,m,x⟩,hr,eq⟩ := List.mem_map.mp mem
  change i = n at eq
  subst n
  exact ⟨m, A247824EndpointCounts.PartnerGap.fifteen_witnesses
    input_endpoint_counts.1 second_partner_endpoint (i,s,m,x) hr⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- All 93 certified inputs are distinct, and each has a partner for the original divisibility statement. -/
theorem verified_input_cases :
    let indices : List ℕ := [201001,201002,201004,201005,201006,201007,201008,201013,201017,201018,201019,201020,201022,201024,201025,201026,201027,201029,201031,201033,201034,201035,201036,201037,201038,201039,201040,201041,201042,201043,201044,201045,201046,201048,201049,201051,201052,201053,201055,201056,201057,201061,201063,201064,201065,201067,201069,201070,201071,201072,201073,201075,201076,201077,201079,201080,201081,201082,201084,201087,201093,201095,201096,201100,201102,201104,201107,201125,201126,201127,201128] ++ ([201003,201011,201094,201116,201122,201124] ++ ([201014,201030,201032,201074,201090,201091,201097,201106,201109,201110,201111,201112,201114,201121,201123] ++ [400000]))
    indices.length = 93 ∧ indices.Nodup ∧ ∀ n ∈ indices,
    ({ m : ℕ | 0 < m ∧ (m+n) ∣ (Nat.nth Nat.Prime (m-1)+Nat.nth Nat.Prime (n-1)) }).Nonempty := by
  dsimp only
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro n mem
  rcases List.mem_append.mp mem with a | b
  · exact certified_input_partners n a
  rcases List.mem_append.mp b with a | b
  · exact quotient_seventeen_partners n a
  rcases List.mem_append.mp b with a | b
  · exact quotient_sixteen_partners n a
  · have eq : n = 400000 := by simpa using b
    subst n
    exact ⟨803476, boundary_witnesses.2⟩

/-- The additional short quotient-15 window starts after exactly 841982 primes. -/
theorem nearby_quotient_fifteen_rank : Nat.count Nat.Prime 12879859 = 841982 :=
  A247824EndpointCounts.nearFifteenEndpoint

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem fifteen_indices_eq : ([201009,201010,201012,201015,201016,201021,201028,201047,201054,201058,201059,201060,201066,201068,201078,201083,201085,201092,201098,201099,201101,201103,201105,201108,201113,201115,201117,201118,201119,201120] : List ℕ) = A247824EndpointCounts.PartnerGap.q15Rows.map Prod.fst := by
  decide +kernel

theorem quotient_fifteen_partners : ∀ n ∈ ([201009,201010,201012,201015,201016,201021,201028,201047,201054,201058,201059,201060,201066,201068,201078,201083,201085,201092,201098,201099,201101,201103,201105,201108,201113,201115,201117,201118,201119,201120] : List ℕ), ({ m : ℕ | 0 < m ∧ (m+n) ∣ (Nat.nth Nat.Prime (m-1)+Nat.nth Nat.Prime (n-1)) }).Nonempty := by
  intro n mem
  rw [fifteen_indices_eq] at mem
  obtain ⟨⟨i,s,m,x⟩,hr,eq⟩ := List.mem_map.mp mem
  change i = n at eq
  subst n
  exact ⟨m, A247824EndpointCounts.PartnerGap.thirty_witnesses
    input_endpoint_counts.1 nearby_quotient_fifteen_rank (i,s,m,x) hr⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem first_window_routes : ∀ i : Fin 128,
    let n := 201001+i.val
    n ∈ ([201001,201002,201004,201005,201006,201007,201008,201013,201017,201018,201019,201020,201022,201024,201025,201026,201027,201029,201031,201033,201034,201035,201036,201037,201038,201039,201040,201041,201042,201043,201044,201045,201046,201048,201049,201051,201052,201053,201055,201056,201057,201061,201063,201064,201065,201067,201069,201070,201071,201072,201073,201075,201076,201077,201079,201080,201081,201082,201084,201087,201093,201095,201096,201100,201102,201104,201107,201125,201126,201127,201128] : List ℕ) ∨ n ∈ ([201009,201010,201012,201015,201016,201021,201028,201047,201054,201058,201059,201060,201066,201068,201078,201083,201085,201092,201098,201099,201101,201103,201105,201108,201113,201115,201117,201118,201119,201120] : List ℕ) ∨ n ∈ ([201014,201030,201032,201074,201090,201091,201097,201106,201109,201110,201111,201112,201114,201121,201123] : List ℕ) ∨
      n ∈ ([201003,201011,201094,201116,201122,201124] : List ℕ) ∨ n ∈ ([201023,201050,201062,201086,201088,201089] : List ℕ) := by decide +kernel

/-- Every input among the first 128 of the leased interval, with six explicitly listed exceptions, has a checked partner. -/
theorem first_window_except_six (n : ℕ) (lo : 201001 ≤ n) (hi : n ≤ 201128)
    (covered : n ∉ ([201023,201050,201062,201086,201088,201089] : List ℕ)) :
    ({ m : ℕ | 0 < m ∧ (m+n) ∣ (Nat.nth Nat.Prime (m-1)+Nat.nth Nat.Prime (n-1)) }).Nonempty := by
  have h := first_window_routes ⟨n-201001,by omega⟩
  dsimp only at h
  rw [show 201001 + (n-201001) = n by omega] at h
  rcases h with a | b | c | d | e
  · exact certified_input_partners n a
  · exact quotient_fifteen_partners n b
  · exact quotient_sixteen_partners n c
  · exact quotient_seventeen_partners n d
  · exact (covered e).elim

/-- The prime starting the quotient-18 interval has index 11,322,800. -/
theorem quotient_eighteen_endpoint : Nat.count Nat.Prime 204663737 = 11322799 :=
  A247824EndpointCounts.fourth_partner_endpoint

/-- All but two inputs in the opening 128-term window have unconditional divisibility witnesses. -/
theorem first_window_except_two (n : ℕ) (low : 201001 ≤ n) (high : n ≤ 201128)
    (covered : n ∉ ([201023,201089] : List ℕ)) :
    ({ m : ℕ | 0 < m ∧ (m+n) ∣ (Nat.nth Nat.Prime (m-1)+Nat.nth Nat.Prime (n-1)) }).Nonempty := by
  by_cases old : n ∈ ([201023,201050,201062,201086,201088,201089] : List ℕ)
  · have h : n = 201050 ∨ n = 201062 ∨ n = 201086 ∨ n = 201088 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at old covered
      omega
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨11322840, A247824EndpointCounts.PartnerGap.partner201050 input_endpoint_counts.1 quotient_eighteen_endpoint⟩
    · exact ⟨11322800, A247824EndpointCounts.PartnerGap.partner201062 input_endpoint_counts.1 quotient_eighteen_endpoint⟩
    · exact ⟨11322907, A247824EndpointCounts.PartnerGap.partner201086 input_endpoint_counts.1 quotient_eighteen_endpoint⟩
    · exact ⟨11322910, A247824EndpointCounts.PartnerGap.partner201088 input_endpoint_counts.1 quotient_eighteen_endpoint⟩
  · exact first_window_except_six n low high old

/-- Two absolute prime counts suffice for the two remaining indices. -/
theorem remaining_two_partners
    (a : Nat.count Nat.Prime 533974901 = 28048456)
    (b : Nat.count Nat.Prime 1418926807 = 70883560) :
    (28048457 ∈ { m : ℕ | 0 < m ∧ (m+201023) ∣ (Nat.nth Nat.Prime (m-1)+Nat.nth Nat.Prime (201023-1)) }) ∧
    (70883561 ∈ { m : ℕ | 0 < m ∧ (m+201089) ∣ (Nat.nth Nat.Prime (m-1)+Nat.nth Nat.Prime (201089-1)) }) :=
  ⟨A247824EndpointCounts.PartnerGap.partner201023 input_endpoint_counts.1 a,
   A247824EndpointCounts.PartnerGap.partner201089 input_endpoint_counts.1 b⟩

/-- The quotient-19 partner interval starts at prime number 28,048,457. -/
theorem quotient_nineteen_endpoint : Nat.count Nat.Prime 533974901 = 28048456 :=
  A247824EndpointCounts.q19_partner_endpoint

/-- Every index in the opening interval except 201089 has a verified divisibility witness. -/
theorem first_window_except_one (n : ℕ) (low : 201001 ≤ n) (high : n ≤ 201128) (excluded : n ≠ 201089) :
    ({ m : ℕ | 0 < m ∧ (m+n) ∣ (Nat.nth Nat.Prime (m-1)+Nat.nth Nat.Prime (n-1)) }).Nonempty := by
  by_cases first : n = 201023
  · subst n
    exact ⟨28048457,A247824EndpointCounts.PartnerGap.partner201023 input_endpoint_counts.1 quotient_nineteen_endpoint⟩
  · exact first_window_except_two n low high (by simp [first,excluded])

/-- The absolute prime indices needed for the final two inputs. -/
theorem last_two_ranks :
    Nat.count Nat.Prime 533974901 = 28048456 ∧ Nat.count Nat.Prime 1418926807 = 70883560 :=
  ⟨quotient_nineteen_endpoint, A247824EndpointCounts.q20_partner_endpoint⟩

/-- Every one of the first 128 indices in the leased interval has a divisibility witness. -/
theorem first_window (n : ℕ) (low : 201001 ≤ n) (high : n ≤ 201128) :
    ({ m : ℕ | 0 < m ∧ (m+n) ∣ (Nat.nth Nat.Prime (m-1)+Nat.nth Nat.Prime (n-1)) }).Nonempty := by
  by_cases exceptional : n = 201089
  · subst n
    exact ⟨70883561,(remaining_two_partners last_two_ranks.1 last_two_ranks.2).2⟩
  · exact first_window_except_one n low high exceptional

theorem main : H1 → H2 → H3 → OMA.R_OeisA247824_conjecture_1_R1_H1_R1_H3_R1.H2 := by
  intro anchors checks sieve n lower upper
  let s := Nat.nth Nat.Prime (n-1)
  have prime : s.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have count : Nat.count Nat.Prime s=n-1 := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime _
  obtain ⟨bottom,top,partners⟩ := anchors
  have lo : 2764891 ≤ s := by
    by_contra bad
    have mono := (Nat.count_monotone (p:=Nat.Prime)) (show s+1 ≤ 2764891 by omega)
    rw [Nat.count_succ,if_pos prime] at mono
    omega
  have hi : s ≤ 5800079 := by
    by_contra bad
    have mono := (Nat.count_monotone (p:=Nat.Prime)) (show 5800079+1 ≤ s by omega)
    omega
  let good := fun (c y : ℕ) => if y ≤ c.sqrt then y.Prime else 1 < y ∧ y.Coprime (((Finset.Icc 2 c.sqrt).filter Nat.Prime).prod id)
  have sound (c y : ℕ) (bound : y ≤ c) : good c y ↔ y.Prime := sieve c y bound
  obtain ⟨w,win,x,range,px,equation⟩ := checks s (Finset.mem_Icc.mpr ⟨lo,hi⟩) ((sound _ _ hi).mpr prime)
  obtain ⟨xl,xh⟩ := Finset.mem_Icc.mp range
  have xp := (sound _ _ xh).mp px
  let m := w.2.2.2 + Nat.count (fun k => good w.2.2.1 (w.2.1+k)) (x-w.2.1) + 1
  have xm := local_count (good w.2.2.1) (sound _) xl xh (partners w win)
  have sm := local_count (good 5800079) (sound _) lo hi bottom
  have input : 201000+Nat.count (fun k => good 5800079 (2764891+k)) (s-2764891)+1=n := by omega
  have output : Nat.count Nat.Prime x=m-1 := by dsimp [m]; omega
  have nth : Nat.nth Nat.Prime (m-1)=x := by rw [←output]; exact Nat.nth_count xp
  change x+s=w.1*(m+(201000+Nat.count (fun k => good 5800079 (2764891+k)) (s-2764891)+1)) at equation
  rw [input] at equation
  refine ⟨m,by dsimp [m]; omega,?_⟩
  change (m+n) ∣ (Nat.nth Nat.Prime (m-1)+s)
  rw [nth,equation]
  exact dvd_mul_left _ _

end OMA.R_OeisA247824_conjecture_1_R1_H1_R1_H3_R1_H2_R1
