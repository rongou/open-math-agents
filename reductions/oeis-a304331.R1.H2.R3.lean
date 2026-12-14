import OMAReductions.R_oeis_a304331_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Fib.Zeckendorf
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

-- Reduction oeis-a304331.R1.H2.R3 of step oeis-a304331.R1.H2
-- Credit: @zainhash

/-!
# A product gap and simultaneous shifted square divisors

Use the scale Y = 2^(3s) just large enough that n ≤ Y¹⁰. Label each
positive difference n − F(i) by the primes whose squares divide it.
The union of these labels has product exceeding √n at a first failure.
A stronger CRT comparison allows one to replace the labels outside a
retained set by fresh primes, each taking care of a different index.

H1 treats the case of a subproduct in [Y⁴,Y⁶], with the lower end
adjusted down to √n on the first four scales. Otherwise every prime
is below Y⁴. There is at most one in (Y²,Y³], and all those through
Y² together have product below Y. Reassignment now gives a lower bound
for the number of indices surviving all small primes.

H2 treats a pair of shifts where a prime divides the shift difference,
or where the cofactor product after removal of the gcd is at most Y⁶.
For the latter, writing a = du, b = dv gives d dividing the shift
difference and uv ≤ Y⁶. This keeps the possible cofactor ratios short.

H3 involves simultaneous equations n = F(i) + aᵢ pᵢ² on all remaining
indices. The prime of one shift cannot divide a different remaining
shift. The squarefree cofactors have pairwise gcd below Y. With at
most one exception, Y³ < aᵢ < Y⁴ and Y³ < pᵢ with pᵢ² < Y⁷.
-/

namespace OMA.R_oeis_a304331_R1_H2_R3
open Finset

theorem represented_small (n : ℕ) (hn : 1 < n) (hu : n ≤ 300) :
    ∃ k s : ℕ, 1 < k ∧ 0 < s ∧ Squarefree s ∧ Nat.fib k + s = n := by
  have lookup : ∀ v : Fin 301, 1 < v.val →
      [2,3,4,5,6,7,8,9,10,11,12,13].any (fun k : ℕ =>
        decide (1 < k ∧ Nat.fastFib k < v.val ∧ Squarefree (v.val-Nat.fastFib k))) = true := by
    decide +kernel
  obtain ⟨k,_,hh⟩ := List.any_eq_true.mp (lookup ⟨n,by omega⟩ hn)
  obtain ⟨hk,hf,hs⟩ := of_decide_eq_true hh
  simp only [Nat.fastFib_eq] at hf hs
  exact ⟨k,n-Nat.fib k,hk,by omega,hs,by omega⟩

theorem fib_six (k : ℕ) (hk : 2 ≤ k) : 16*Nat.fib k ≤ Nat.fib (k+6) := by
  obtain ⟨v,hh⟩ := Nat.exists_eq_add_of_le hk
  subst k
  simp only [show ∀ a : ℕ, 2+a=a+2 from fun _ => Nat.add_comm _ _]
  have h := Nat.fib_mono (show v ≤ v+1 by omega)
  simp only [show v+2+6=v+1+1+1+1+1+1+1+1 by omega]
  repeat' rw [Nat.fib_add_two]
  omega

theorem fib_six_pow (p : ℕ) : 16^p ≤ Nat.fib (6*p+2) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have h := Nat.mul_le_mul_left 16 ih
    have h' := fib_six (6*p+2) (by omega)
    rw [show 6*(p+1)+2=6*p+2+6 by omega,pow_succ']
    exact h.trans h'

/-- Exponential growth of the least common multiple gives enough fresh primes. -/
theorem supply (c : ℕ) : 2^c ≤ (c+1)*((Nat.primesLE (2^c)).card+1) := by
  let C := 2^c
  have pos : 0 < C := by unfold C; positivity
  have le : Nat.lcmUpto C ≤ (2^(c+1))^(Nat.primesLE C).card := by
    rw [Nat.lcmUpto_eq_prod_pow_log,←prod_const]
    apply prod_le_prod'
    intro p hp
    exact (Nat.pow_log_le_self _ pos.ne').trans (Nat.pow_le_pow_right (by decide) (by omega))
  have cp : C+1 ≤ 2^(c+1) := by rw [pow_succ]; unfold C at *; omega
  have b := (Chebyshev.two_pow_le_mul_lcmUpto C).trans (Nat.mul_le_mul cp le)
  rw [←pow_succ',←pow_mul] at b
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp b

/-- Every fresh prime can replace a different surviving shift. The
representative of all these congruences lies below the squared product. -/
theorem exchange_sets {n h : ℕ} {P Q : Finset ℕ} (hp : 3≤h)
    (least : ∀ r, 1<r → r<n → (∃ k t : ℕ, 1<k ∧ 0<t ∧ Squarefree t ∧ Nat.fib k+t=r)) (sub : P⊆Q)
    (prime : ∀ p ∈ Q, p.Prime)
    (height : (∏ p ∈ Q,p)^2≤n) (top : (∏ p ∈ Q,p)^2 ≤ Nat.fib (h+1)) :
    (Q \ P).card < (((Icc 2 h).filter (fun k => ∀ q ∈ P, ¬Nat.fib k ≡ n [MOD q*q]))).card := by
  classical
  let S := ((Icc 2 h).filter (fun k => ∀ q ∈ P, ¬Nat.fib k ≡ n [MOD q*q]))
  let T := Q \ P
  by_contra! hle
  have size : Fintype.card S ≤ Fintype.card T := by simpa only [Fintype.card_coe] using hle
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le size
  let assigned (q : ℕ) := ∃ k : S, (f k).val=q
  let label (q : ℕ) := if hq : assigned q then Nat.fib (Classical.choose hq).val else n
  have old {q : ℕ} (hq : q ∈ P) : label q=n := by
    apply dif_neg
    rintro ⟨k,rfl⟩
    exact (mem_sdiff.mp (f k).property).2 hq
  have fresh (k : S) : label (f k).val=Nat.fib k.val := by
    have ex : assigned (f k).val := ⟨k,rfl⟩
    have eq : Classical.choose ex=k := f.injective (Subtype.ext (Classical.choose_spec ex))
    simp only [label,dif_pos ex,eq]
  have nonzero : ∀ q ∈ Q, q*q≠0 := fun q hq =>
    Nat.mul_ne_zero (prime q hq).ne_zero (prime q hq).ne_zero
  have cop : Set.Pairwise (Q : Set ℕ) (fun p q => (p*p).Coprime (q*q)) := by
    intro p hp q hq hne
    have cp := (Nat.coprime_primes (prime p hp) (prime q hq)).mpr hne
    simpa only [pow_two] using (cp.pow_left 2).pow_right 2
  let y := Nat.chineseRemainderOfFinset label (fun q => q*q) Q nonzero cop
  have small : y.val < (∏ p ∈ Q,p)^2 := by
    rw [pow_two,←prod_mul_distrib]
    exact Nat.chineseRemainderOfFinset_lt_prod _ _ nonzero cop
  have allhit (k : ℕ) (hk : 1<k) (ku : k≤h) :
      ∃ p, p.Prime ∧ Nat.fib k ≡ y.val [MOD p*p] := by
    by_cases hs : k ∈ S
    · let i : S := ⟨k,hs⟩
      have ht := (mem_sdiff.mp (f i).property).1
      have eq := y.property _ ht
      rw [fresh i] at eq
      exact ⟨(f i).val,prime _ ht,eq.symm⟩
    · have fail : ¬∀ q ∈ P, ¬Nat.fib k ≡ n [MOD q*q] := fun g =>
        hs (mem_filter.mpr ⟨mem_Icc.mpr ⟨hk,ku⟩,g⟩)
      push Not at fail
      obtain ⟨q,hq,hit⟩ := fail
      have yc := y.property q (sub hq)
      rw [old hq] at yc
      exact ⟨q,prime q (sub hq),hit.trans yc.symm⟩
  have y1 : 1<y.val := by
    by_contra! le
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp le with yz|yo
    · obtain ⟨p,pp,e⟩ := allhit 2 (by decide) (by omega)
      have big : 1<p*p := by nlinarith [pp.two_le]
      simp [yz,Nat.ModEq,Nat.mod_eq_of_lt big] at e
    · have f3 : Nat.fib 3=2 := by decide
      obtain ⟨p,pp,e⟩ := allhit 3 (by decide) hp
      have big : 2<p*p := by nlinarith [pp.two_le]
      simp [yo,f3,Nat.ModEq,Nat.mod_eq_of_lt big,Nat.mod_eq_of_lt (by omega : 1<p*p)] at e
  have repr := least y.val y1 (small.trans_le height)
  obtain ⟨k,s,hk,hs,sf,e⟩ := repr
  have ku : k≤h := by
    by_contra! out
    have ge : Nat.fib (h+1) ≤ Nat.fib k := Nat.fib_mono out
    exact (small.trans_le (top.trans ge)).not_ge (by omega)
  obtain ⟨q,qp,hit⟩ := allhit k hk ku
  have dv := (Nat.modEq_iff_dvd' (by omega : Nat.fib k≤y.val)).mp hit
  exact Nat.squarefree_iff_prime_squarefree.mp sf q qp (by rwa [show y.val-Nat.fib k=s by omega] at dv)

theorem fresh_supply (c : ℕ) : 3*2^c ≤ (Nat.primesLE (2^(2*c+4))).card := by
  by_contra! h
  have b := (supply (2*c+4)).trans (Nat.mul_le_mul_left _ h)
  have f : c+1≤2^c := Nat.lt_pow_self (by decide)
  have g : 2*c+4+1 ≤ 5*2^c := by omega
  have e := b.trans (Nat.mul_le_mul_right (3*2^c) g)
  rw [pow_add, Nat.mul_comm 2 c, pow_mul] at e
  have pos : 0 < (2:ℕ)^c := by positivity
  nlinarith only [e,pos]

/-- If the retained product leaves k bits of height, one may insert
k/(4c+8) fresh prime squares while leaving every retained label untouched. -/
theorem fresh_count {S : Finset ℕ} {n h k w c : ℕ}
    (least : ∀ r, 1<r → r<n → (∃ k t : ℕ, 1<k ∧ 0<t ∧ Squarefree t ∧ Nat.fib k+t=r)) (hp : 3≤h)
    (prime : ∀ p ∈ S, p.Prime)
    (small : (∏ q ∈ S,q) ≤ 2^w) (wc : w≤2^c) (kc : k≤2^c)
    (low : 2^(2*w+k)≤n) (high : 2^(2*w+k)≤Nat.fib (h+1)) :
    k/(4*c+8) < (((Icc 2 h).filter (fun k => ∀ q ∈ S, ¬Nat.fib k ≡ n [MOD q*q]))).card := by
  let C := 2^(2*c+4)
  let A := Nat.primesLE C
  let t := k/(4*c+8)
  have size : S.card ≤ w := by
    have lb : 2^S.card ≤ ∏ p ∈ S,p := by
      rw [←prod_const]
      exact prod_le_prod' (fun p h => (prime p h).two_le)
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (lb.trans small)
  have room : t ≤ (A \ S).card := by
    have sk := card_le_card (show A ⊆ (A \ S) ∪ S from by
      intro p hp
      by_cases y : p ∈ S
      · exact mem_union_right _ y
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hp,y⟩))
    have cap := sk.trans (card_union_le _ _)
    have big : 3*2^c ≤ A.card := fresh_supply c
    have tk : t ≤ k := Nat.div_le_self _ _
    omega
  obtain ⟨R,rs,ct⟩ := le_card_iff_exists_subset_card.mp room
  have dis : Disjoint R S := disjoint_left.mpr (fun _ h => (mem_sdiff.mp (rs h)).2)
  have prod : (∏ q ∈ R,q) ≤ C^t := by
    rw [←ct,←prod_const]
    exact prod_le_prod' (fun p h => Nat.le_of_mem_primesLE (mem_sdiff.mp (rs h)).1)
  have limit : (∏ q ∈ R ∪ S,q)^2 ≤ 2^(2*w+k) := by
    rw [prod_union dis]
    apply (Nat.pow_le_pow_left (Nat.mul_le_mul prod small) 2).trans
    unfold C
    rw [←pow_mul,←pow_add,←pow_mul]
    have b : t*(4*c+8)≤k := Nat.div_mul_le_self _ _
    exact Nat.pow_le_pow_right (by decide) (by nlinarith only [b])
  have pr : ∀ p ∈ R ∪ S, p.Prime := by
    intro p pm
    rcases mem_union.mp pm with l|r
    · exact Nat.prime_of_mem_primesLE (mem_sdiff.mp (rs l)).1
    · exact prime p r
  have ex := exchange_sets hp least subset_union_right pr (limit.trans low) (limit.trans high)
  have sub : R ⊆ (R ∪ S) \ S := fun p pm =>
    mem_sdiff.mpr ⟨mem_union_left _ pm,(mem_sdiff.mp (rs pm)).2⟩
  change t < (((Icc 2 h).filter (fun k => ∀ q ∈ S, ¬Nat.fib k ≡ n [MOD q*q]))).card
  rw [←ct]
  exact lt_of_le_of_lt (card_le_card sub) ex

theorem prefix_top {n : ℕ} : n ≤ Nat.fib (Nat.greatestFib (n-1)+1) := by
  by_contra! bad
  have ge := Nat.le_greatestFib.mpr (by omega : Nat.fib (Nat.greatestFib (n-1)+1)≤n-1)
  omega

theorem obstruction {n k : ℕ} (hn : 2<n) (miss : (¬(∃ k t : ℕ, 1<k ∧ 0<t ∧ Squarefree t ∧ Nat.fib k+t=n)))
    (hk : k ∈ Icc 2 (Nat.greatestFib (n-1))) :
    ∃ p ∈ ((Nat.primesLE (Nat.sqrt n)).filter (fun p => ∃ i ∈ Icc 2 (Nat.greatestFib (n-1)), Nat.fib i ≡ n [MOD p*p])), Nat.fib k ≡ n [MOD p*p] := by
  obtain ⟨kl,ku⟩ := mem_Icc.mp hk
  have hf := Nat.le_greatestFib.mp ku
  have bad : ¬Squarefree (n-Nat.fib k) := fun s => miss ⟨k,n-Nat.fib k,kl,by omega,s,by omega⟩
  rw [Nat.squarefree_iff_prime_squarefree] at bad
  push Not at bad
  obtain ⟨q,hq,hd⟩ := bad
  have eq := (Nat.modEq_iff_dvd' (by omega : Nat.fib k≤n)).mpr hd
  have low := Nat.le_sqrt.mpr ((Nat.le_of_dvd (by omega : 0<n-Nat.fib k) hd).trans (Nat.sub_le _ _))
  exact ⟨q,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨low,hq⟩,k,hk,eq⟩,eq⟩

/-- Use all the labels twice, with no fresh prime. A product of cost at most n would leave an uncovered index. -/
theorem price {n : ℕ} {L : Finset ℕ} (hn : 2<n)
    (least : ∀ r, 1<r → r<n → (∃ k t : ℕ, 1<k ∧ 0<t ∧ Squarefree t ∧ Nat.fib k+t=r))
    (pr : ∀ p ∈ L, p.Prime)
    (cover : ∀ i ∈ Icc 2 (Nat.greatestFib (n-1)), ∃ p ∈ L, Nat.fib i ≡ n [MOD p*p]) :
    n < (∏ p ∈ L,p)^2 := by
  by_contra! little
  have hp : 3≤Nat.greatestFib (n-1) :=
    Nat.le_greatestFib.mpr (by rw [show Nat.fib 3=2 by decide]; omega)
  have u := exchange_sets hp least (Subset.rfl : L⊆L) pr little (little.trans prefix_top)
  obtain ⟨i,im⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) u)
  obtain ⟨ii,av⟩ := mem_filter.mp im
  obtain ⟨p,pm,hit⟩ := cover i ii
  exact av p pm hit

theorem no_single {Y : ℕ} {S : Finset ℕ} (gap : (∀ V ⊆ S, Y^4 ≤ (∏ p ∈ V,p) → Y^6 < (∏ p ∈ V,p)))
    {p : ℕ} (pm : p ∈ S) (small : p ≤ Y^6) : p < Y^4 := by
  by_contra! big
  have t := gap {p} (singleton_subset_iff.mpr pm) (by simpa using big)
  rw [prod_singleton] at t
  omega

/-- Two labels in the transition interval would form a forbidden subproduct. -/
theorem transition_unique {Y : ℕ} {S : Finset ℕ} (gap : (∀ V ⊆ S, Y^4 ≤ (∏ p ∈ V,p) → Y^6 < (∏ p ∈ V,p))) :
    ((S.filter (fun p => Y^2 < p ∧ p ≤ Y^3))).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨pm,pl,pu⟩ := mem_filter.mp hp
  obtain ⟨qm,ql,qu⟩ := mem_filter.mp hq
  by_contra ne
  have low : Y^4 ≤ p*q := by
    rw [show Y^4=Y^2*Y^2 by ring]
    exact Nat.mul_le_mul pl.le ql.le
  have high : p*q≤Y^6 := by
    rw [show Y^6=Y^3*Y^3 by ring]
    exact Nat.mul_le_mul pu qu
  have z := gap {p,q} (insert_subset pm (singleton_subset_iff.mpr qm))
    (by simpa [ne] using low)
  simp only [prod_insert (show p ∉ ({q}:Finset ℕ) by simp [ne]),prod_singleton] at z
  omega

/-- Adding any collection of labels up to Y² cannot take a product below
Y⁴ across the forbidden interval. -/
theorem append_small {Y : ℕ} {S T V : Finset ℕ} (gap : (∀ V ⊆ S, Y^4 ≤ (∏ p ∈ V,p) → Y^6 < (∏ p ∈ V,p)))
    (sub : T ⊆ S) (cheap : V ⊆ (S.filter (fun p => p ≤ Y^2))) (disj : Disjoint V T)
    (start : (∏ p ∈ T,p) < Y^4) : (∏ p ∈ V ∪ T,p) < Y^4 := by
  classical
  induction V using Finset.induction_on with
  | empty => simpa using start
  | @insert p V np ih =>
    obtain ⟨pm,pu⟩ := mem_filter.mp (cheap (mem_insert_self p V))
    obtain ⟨pt,vt⟩ := disjoint_insert_left.mp disj
    have rest : V ⊆ (S.filter (fun p => p ≤ Y^2)) := (subset_insert p V).trans cheap
    have prev := ih rest vt
    have out : p ∉ V ∪ T := fun h => (mem_union.mp h).elim np pt
    have upper : (∏ q ∈ (insert p V) ∪ T,q) ≤ Y^6 := by
      rw [insert_union,prod_insert out,show Y^6=Y^2*Y^4 by ring]
      exact Nat.mul_le_mul pu prev.le
    by_contra! ge
    exact (gap _ (union_subset (cheap.trans (filter_subset _ _)) sub) ge).not_ge upper

theorem has_high {Y : ℕ} {S : Finset ℕ} (gap : (∀ V ⊆ S, Y^4 ≤ (∏ p ∈ V,p) → Y^6 < (∏ p ∈ V,p)))
    (yp : 1<Y) (large : Y^4 ≤ ∏ p ∈ S,p) : ∃ p ∈ S, Y^3 < p := by
  by_contra! low
  let T := (S.filter (fun p => Y^2 < p ∧ p ≤ Y^3))
  have small : (∏ p ∈ T,p) < Y^4 := by
    have b : (∏ p ∈ T,p) ≤ (Y^3)^T.card := by
      rw [←prod_const]
      exact prod_le_prod' (fun p hp => (mem_filter.mp hp).2.2)
    rw [←pow_mul] at b
    have t : T.card ≤ 1 := transition_unique gap
    exact b.trans_lt (Nat.pow_lt_pow_right yp (by omega))
  have dis : Disjoint ((S.filter (fun p => p ≤ Y^2))) T := disjoint_left.mpr fun _ hm ht =>
    (mem_filter.mp ht).2.1.not_ge (mem_filter.mp hm).2
  have join : (S.filter (fun p => p ≤ Y^2)) ∪ T = S := by
    ext p
    simp only [T,mem_union,mem_filter]
    constructor
    · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
    · intro hm
      rcases le_or_gt p (Y^2) with le|gt
      · exact Or.inl ⟨hm,le⟩
      · exact Or.inr ⟨hm,gt,low p hm⟩
  have no := append_small gap (show T⊆S from filter_subset _ _) Subset.rfl dis small
  rw [join] at no
  omega

/-- Starting with one label above Y³, adjoin all labels through Y². The product stays below Y⁴. -/
theorem tiny_budget {Y : ℕ} {S : Finset ℕ} (gap : (∀ V ⊆ S, Y^4 ≤ (∏ p ∈ V,p) → Y^6 < (∏ p ∈ V,p)))
    (yp : 1<Y) (large : Y^4 ≤ ∏ p ∈ S,p) (lim : ∀ p ∈ S,p ≤ Y^6) :
    (∏ p ∈ (S.filter (fun p => p ≤ Y^2)),p) < Y := by
  obtain ⟨p,pm,hi⟩ := has_high gap yp large
  have upper := no_single gap pm (lim p pm)
  have out : p ∉ (S.filter (fun p => p ≤ Y^2)) := fun h => hi.not_ge
    ((mem_filter.mp h).2.trans (Nat.pow_le_pow_right (by omega) (by decide : 2≤3)))
  have dis : Disjoint ((S.filter (fun p => p ≤ Y^2))) {p} := disjoint_singleton_right.mpr out
  have b := append_small gap (singleton_subset_iff.mpr pm) Subset.rfl dis (by simpa using upper)
  rw [prod_union dis,prod_singleton] at b
  by_contra! high
  exact b.not_ge (by rw [show Y^4 = Y*Y^3 by ring]; exact Nat.mul_le_mul high hi.le)

theorem short_fib (s : ℕ) : Nat.fib (12*s+1) ≤ (2^(3*s))^3 := by
  have aux (v : ℕ) : Nat.fib (4*v+1) ≤ 8^v := by
    induction v with
    | zero => decide
    | succ v ih =>
      rw [Nat.mul_succ, Nat.fib_add, show Nat.fib 4=3 by decide,
        show Nat.fib (4+1)=5 by decide,pow_succ]
      have m : Nat.fib (4*v)≤Nat.fib (4*v+1) := Nat.fib_le_fib_succ
      omega
  have h := aux (3*s)
  rw [show 4*(3*s)=12*s by ring,show 8=(2:ℕ)^3 by decide,←pow_mul] at h
  rw [←pow_mul,Nat.mul_comm (3*s) 3]
  exact h

theorem unique_small_index {n i j h u : ℕ} (hi : i ∈ Icc 2 h) (hj : j ∈ Icc 2 h)
    (limit : Nat.fib h < u) (ei : Nat.fib i ≡ n [MOD u]) (ej : Nat.fib j ≡ n [MOD u]) : i=j := by
  have a := mem_Icc.mp hi
  have b := mem_Icc.mp hj
  have e := (ei.trans ej.symm).eq_of_lt_of_lt ((Nat.fib_mono a.2).trans_lt limit)
    ((Nat.fib_mono b.2).trans_lt limit)
  rcases lt_trichotomy i j with l|m|r
  · exact False.elim (((Nat.fib_lt_fib a.1).mpr l).ne e)
  · exact m
  · exact False.elim (((Nat.fib_lt_fib b.1).mpr r).ne e.symm)

/-- Choose the first scale containing n. The lower bounds also hold in the initial block by the cutoff at 300. -/
theorem dyadic {n : ℕ} (hn : 300<n) :
    ∃ s : ℕ, 0<s ∧ 2^(30*(s-1))<n ∧ n≤(2^(3*s))^10 ∧
      2^(2*(3*s)+2*s)≤n ∧ Nat.fib (12*s+1)<n := by
  have has : ∃ v : ℕ, n≤2^(30*v) :=
    ⟨n, (Nat.lt_pow_self (by decide : 1<2)).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega : n≤30*n))⟩
  let s := Nat.find has
  have hi : n≤2^(30*s) := Nat.find_spec has
  have sp : 0<s := by
    by_contra! h
    rw [show s=0 by omega] at hi
    norm_num at hi
    omega
  have lo : 2^(30*(s-1))<n := lt_of_not_ge (Nat.find_min has (by change s-1<s; omega))
  refine ⟨s,sp,lo,by rw [←pow_mul,show 3*s*10=30*s by omega]; exact hi,?_⟩
  by_cases e : s=1
  · rw [e,show Nat.fib (12*1+1)=233 by decide]
    omega
  have small : (2^(3*s))^3<n := by
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (by omega : 3*s*3≤30*(s-1))).trans_lt lo
  exact ⟨(Nat.pow_le_pow_right (by decide) (by omega : 2*(3*s)+2*s≤30*(s-1))).trans lo.le,
    (short_fib s).trans_lt small⟩

/-- The single possible transition prime removes at most one early index. -/
theorem remove_transition {n Y h : ℕ} {L : Finset ℕ} (gap : (∀ V ⊆ L, Y^4 ≤ (∏ p ∈ V,p) → Y^6 < (∏ p ∈ V,p)))
    (short : Nat.fib h ≤ Y^3) (yp : 1<Y) :
    ((let P := (L.filter (fun p => p ≤ Y^2)); ((Icc 2 h).filter (fun k => ∀ q ∈ P, ¬Nat.fib k ≡ n [MOD q*q])))).card ≤
      ((let P := (L.filter (fun q => q ≤ Y^3)); ((Icc 2 h).filter (fun k => ∀ q ∈ P, ¬Nat.fib k ≡ n [MOD q*q])))).card+1 := by
  let S := (let P := (L.filter (fun p => p ≤ Y^2)); ((Icc 2 h).filter (fun k => ∀ q ∈ P, ¬Nat.fib k ≡ n [MOD q*q])))
  let T := (let P := (L.filter (fun q => q ≤ Y^3)); ((Icc 2 h).filter (fun k => ∀ q ∈ P, ¬Nat.fib k ≡ n [MOD q*q])))
  have obs {i : ℕ} (hi : i ∈ S \ T) :
      ∃ p ∈ (L.filter (fun p => Y^2 < p ∧ p ≤ Y^3)), Nat.fib i ≡ n [MOD p*p] := by
    obtain ⟨si,nt⟩ := mem_sdiff.mp hi
    obtain ⟨ii,av⟩ := mem_filter.mp si
    by_contra! all
    apply nt
    refine mem_filter.mpr ⟨ii,?_⟩
    intro q hq hit
    obtain ⟨qm,qu⟩ := mem_filter.mp hq
    rcases le_or_gt q (Y^2) with l|r
    · exact av q (mem_filter.mpr ⟨qm,l⟩) hit
    · exact all q (mem_filter.mpr ⟨qm,r,qu⟩) hit
  have one : (S \ T).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨p,pm,ph⟩ := obs hi
    obtain ⟨q,qm,qh⟩ := obs hj
    have eq := card_le_one_iff.mp (transition_unique gap) pm qm
    subst q
    have large : Nat.fib h < p*p := by
      have b := (mem_filter.mp pm).2.1
      have hi4 : Y^3 < Y^2*Y^2 := by
        rw [←pow_add]
        exact Nat.pow_lt_pow_right yp (by decide)
      exact short.trans_lt (hi4.trans_le (Nat.mul_le_mul b.le b.le))
    exact unique_small_index (mem_filter.mp (mem_sdiff.mp hi).1).1
      (mem_filter.mp (mem_sdiff.mp hj).1).1 large ph qh
  have incl : S ⊆ (S \ T) ∪ T := by
    intro x hx
    by_cases t : x ∈ T
    · exact mem_union_right _ t
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,t⟩)
  have b := (card_le_card incl).trans (card_union_le _ _)
  change S.card ≤ T.card+1
  omega

/-- On a prefix of length 12s the cost of the small labels leaves at least 2s bits for fresh prime squares. -/
theorem survivors {n s c : ℕ} {L : Finset ℕ} (sp : 0<s)
    (least : ∀ r, 1<r → r<n → (∃ k t : ℕ, 1<k ∧ 0<t ∧ Squarefree t ∧ Nat.fib k+t=r))
    (lo : 2^(2*(3*s)+2*s)≤n)
    (prime : ∀ p∈L,p.Prime) (sc : 3*s≤2^c)
    (tiny : (∏ p ∈ (L.filter (fun p => p ≤ (2^(3*s))^2)),p) < 2^(3*s))
    (gap : (∀ V ⊆ L, (2^(3*s))^4 ≤ (∏ p ∈ V,p) → (2^(3*s))^6 < (∏ p ∈ V,p))) :
    let Y := 2^(3*s)
    2*s/(4*c+8) ≤ (let P := (L.filter (fun q => q ≤ Y^3)); ((Icc 2 (12*s+1)).filter (fun k => ∀ q ∈ P, ¬Nat.fib k ≡ n [MOD q*q]))).card := by
  let Y := 2^(3*s)
  have yp : 1<Y := one_lt_pow₀ (by decide) (by omega)
  have top := fib_six_pow (2*s)
  rw [show 6*(2*s)+2 = 12*s+1+1 by omega,show 16=(2:ℕ)^4 by decide,
    ←pow_mul,show 4*(2*s)=2*(3*s)+2*s by omega] at top
  have pr : ∀ p ∈ (L.filter (fun p => p ≤ Y^2)), p.Prime := fun p h => prime p (mem_filter.mp h).1
  have x := fresh_count least (by omega : 3≤12*s+1) pr tiny.le sc (by omega) lo top
  have b := remove_transition (n:=n) (Y:=Y) (L:=L) gap (short_fib s) yp
  exact Nat.le_of_lt_succ (x.trans_le b)

theorem label_from_square {n h i p : ℕ} (hi : i ∈ Icc 2 h)
    (hn : Nat.fib h<n) (pp : p.Prime) (dv : p*p ∣ n-Nat.fib i) :
    p ∈ ((Nat.primesLE (Nat.sqrt n)).filter (fun p => ∃ i ∈ Icc 2 (Nat.greatestFib (n-1)), Nat.fib i ≡ n [MOD p*p])) ∧ Nat.fib i ≡ n [MOD p*p] := by
  have lt := (Nat.fib_mono (mem_Icc.mp hi).2).trans_lt hn
  have hit := (Nat.modEq_iff_dvd' lt.le).mpr dv
  have b := Nat.le_sqrt.mpr ((Nat.le_of_dvd (by omega : 0<n-Nat.fib i) dv).trans (Nat.sub_le _ _))
  exact ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨b,pp⟩,i,
    mem_Icc.mpr ⟨(mem_Icc.mp hi).1,Nat.le_greatestFib.mpr (by omega)⟩,hit⟩,hit⟩

/-- Every square divisor of the cofactor would have a prime root small enough to have been excluded. -/
theorem force_private {n Y h i : ℕ} {L : Finset ℕ} (yp : 1<Y) (hn : Nat.fib h<n)
    (hi : n≤Y^10) (bad : ¬(∃ k t : ℕ, 1<k ∧ 0<t ∧ Squarefree t ∧ Nat.fib k+t=n))
    (active : ((Nat.primesLE (Nat.sqrt n)).filter (fun p => ∃ i ∈ Icc 2 (Nat.greatestFib (n-1)), Nat.fib i ≡ n [MOD p*p])) ⊆ L)
    (upper : ∀ p ∈ L, p<Y^4)
    (im : i ∈ (let P := (L.filter (fun q => q ≤ Y^3)); ((Icc 2 h).filter (fun k => ∀ q ∈ P, ¬Nat.fib k ≡ n [MOD q*q])))) :
    ∃ p a : ℕ, p.Prime ∧ Y^3<p ∧ p<Y^4 ∧ 0<a ∧ a<Y^4 ∧
      Squarefree a ∧ n=Nat.fib i+a*p^2 := by
  obtain ⟨ii,avoid⟩ := mem_filter.mp im
  have lt := (Nat.fib_mono (mem_Icc.mp ii).2).trans_lt hn
  have big {p : ℕ} (pp : p.Prime) (dv : p*p ∣ n-Nat.fib i) : Y^3<p ∧ p<Y^4 := by
    obtain ⟨mem,hit⟩ := label_from_square ii hn pp dv
    exact ⟨lt_of_not_ge (fun low => avoid p (mem_filter.mpr ⟨active mem,low⟩) hit),
      upper p (active mem)⟩
  have ns : ¬Squarefree (n-Nat.fib i) :=
    fun sf => bad ⟨i,n-Nat.fib i,(mem_Icc.mp ii).1,by omega,sf,by omega⟩
  rw [Nat.squarefree_iff_prime_squarefree] at ns
  push Not at ns
  obtain ⟨p,pp,dv⟩ := ns
  obtain ⟨pl,pu⟩ := big pp dv
  obtain ⟨a,e⟩ := dv
  have eq : n=Nat.fib i+a*p^2 := by rw [pow_two,Nat.mul_comm a]; omega
  have ap : 0<a := by
    by_contra! al
    rw [show a=0 by omega,mul_zero] at e
    omega
  have ps : Y^6 < p*p := by
    rw [show Y^6=Y^3*Y^3 by ring]
    exact Nat.mul_self_lt_mul_self pl
  have au : a < Y^4 := by
    by_contra! al
    have t := Nat.mul_lt_mul_of_pos_right ps ap
    have u := Nat.mul_le_mul_left (Y^6) al
    rw [←pow_add] at u
    rw [←e] at t
    exact (u.trans_lt t).not_ge ((Nat.sub_le _ _).trans hi)
  refine ⟨p,a,pp,pl,pu,ap,au,?_,eq⟩
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q qp q2
  have v : q*q∣n-Nat.fib i := by rw [e]; exact q2.trans (dvd_mul_left _ _)
  have b := (big qp v).1
  have lower : Y^4 ≤ q*q := by
    have t : Y^2 ≤ q := (Nat.pow_le_pow_right (by omega : 0<Y) (by decide : 2≤3)).trans b.le
    rw [show Y^4=Y^2*Y^2 by ring]
    exact Nat.mul_le_mul t t
  exact au.not_ge (lower.trans (Nat.le_of_dvd ap q2))

/-- The labels through Y³ cannot cover every index, even when n is in
the first four dyadic blocks. -/
theorem uncovered {n Y : ℕ} {L : Finset ℕ}
    (yp : 1<Y) (hn : 2<n)
    (least : ∀ r, 1<r → r<n → (∃ k t : ℕ, 1<k ∧ 0<t ∧ Squarefree t ∧ Nat.fib k+t=r))
    (prime : ∀ p∈L, p.Prime)
    (off : ¬(∃ T ⊆ L, min n (Y^8) ≤ (∏ p ∈ T,p)^2 ∧ (∏ p ∈ T,p) ≤ Y^6))
    (tiny : (∏ p ∈ L.filter (fun p => p≤Y^2),p) < Y)
    (one : (L.filter fun p => Y^2<p ∧ p≤Y^3).card ≤ 1) :
    let U := L.filter fun p => p≤Y^3
    ((Icc 2 (Nat.greatestFib (n-1))).filter (fun i => ∀ p∈U, ¬Nat.fib i ≡ n [MOD p*p])).Nonempty := by
  let U := L.filter fun p => p≤Y^3
  let A := L.filter fun p => p≤Y^2
  let B := L.filter fun p => Y^2<p ∧ p≤Y^3
  have subset : U ⊆ L := filter_subset _ _
  have dis : Disjoint A B := disjoint_left.mpr fun _ a b =>
    (mem_filter.mp b).2.1.not_ge (mem_filter.mp a).2
  have eq : U = A ∪ B := by
    have step : Y^2≤Y^3 := Nat.pow_le_pow_right (by omega) (by decide)
    ext p
    simp only [U,A,B,mem_filter,mem_union]
    constructor
    · rintro ⟨pm,pu⟩
      rcases le_or_gt p (Y^2) with le|gt
      · exact Or.inl ⟨pm,le⟩
      · exact Or.inr ⟨pm,gt,pu⟩
    · rintro (⟨pm,pu⟩|⟨pm,_,pu⟩)
      · exact ⟨pm,pu.trans step⟩
      · exact ⟨pm,pu⟩
  have up : (∏ p∈B,p) ≤ Y^3 := by
    have b : (∏ p∈B,p) ≤ (Y^3)^B.card := by
      rw [←prod_const]
      exact prod_le_prod' (fun p h => (mem_filter.mp h).2.2)
    exact b.trans ((Nat.pow_le_pow_right (pow_pos (show 0<Y by omega) _) one).trans_eq (pow_one _))
  have cost : (∏ p∈U,p) ≤ Y^6 := by
    rw [eq,prod_union dis]
    apply (Nat.mul_le_mul tiny.le up).trans
    rw [show Y*Y^3=Y^4 by ring]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have ht : (∏ p∈U,p)^2 ≤ n := by
    by_contra! high
    exact off ⟨U,subset,(min_le_left n _).trans high.le,cost⟩
  have h3 : 3≤Nat.greatestFib (n-1) :=
    Nat.le_greatestFib.mpr (by rw [show Nat.fib 3=2 by decide]; omega)
  have x := exchange_sets h3 least (Subset.rfl : U ⊆ U)
    (fun p pm => prime p (subset pm)) ht (ht.trans prefix_top)
  exact card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) x)

/-- Outside the low pair range all but one cofactor exceed Y³,
and the corresponding prime squares are below Y⁷. -/
theorem balanced {n Y : ℕ} {W : Finset ℕ} {p a : ℕ → ℕ}
    (yp : 1<Y) (hi : n≤Y^10)
    (data : ∀ i∈W, 0<a i ∧ a i<Y^4 ∧ n=Nat.fib i+a i*(p i)^2)
    (sep : ∀ i∈W, ∀ j∈W, i≠j → Y^6*(Nat.gcd (a i) (a j))^2<a i*a j) :
    (∀ i∈W, ∀ j∈W, i≠j → Nat.gcd (a i) (a j)<Y) ∧
    ∃ A ⊆ W, W.card ≤ A.card+1 ∧ ∀ i∈A, Y^3<a i ∧ (p i)^2<Y^7 := by
  have gpos (i : ℕ) (im : i∈W) (j : ℕ) : 0<Nat.gcd (a i) (a j) :=
    Nat.gcd_pos_of_pos_left _ (data i im).1
  constructor
  · intro i im j jm ne
    by_contra! high
    have b := Nat.mul_le_mul_left (Y^6) (Nat.pow_le_pow_left high 2)
    have c := b.trans_lt (sep i im j jm ne)
    have t := Nat.mul_le_mul (data i im).2.1.le (data j jm).2.1.le
    exact c.not_ge (t.trans_eq (by ring))
  let A := W.filter fun i => Y^3<a i
  have one : (W \ A).card ≤ 1 := by
    apply card_le_one.mpr
    intro i it j jt
    by_contra ne
    obtain ⟨im,ia⟩ := mem_sdiff.mp it
    obtain ⟨jm,ja⟩ := mem_sdiff.mp jt
    have l : a i≤Y^3 := le_of_not_gt (fun h => ia (mem_filter.mpr ⟨im,h⟩))
    have r : a j≤Y^3 := le_of_not_gt (fun h => ja (mem_filter.mpr ⟨jm,h⟩))
    apply (sep i im j jm ne).not_ge
    exact (Nat.mul_le_mul l r).trans ((show Y^3*Y^3=Y^6 by ring).le.trans
      (Nat.le_mul_of_pos_right _ (pow_pos (gpos i im j) 2)))
  have sub : A⊆W := filter_subset _ _
  have cnt := card_sdiff_add_card_eq_card sub
  refine ⟨A,sub,by omega,?_⟩
  intro i im
  obtain ⟨iw,low⟩ := mem_filter.mp im
  refine ⟨low,?_⟩
  by_contra! big
  have t := (Nat.mul_lt_mul_of_pos_right low (pow_pos (show 0<Y by omega) 7)).trans_le (Nat.mul_le_mul_left _ big)
  rw [←pow_add,show (3:ℕ)+7=10 by decide] at t
  have := (data i iw).2.2
  omega

/-- A subproduct near the square root of the scale. -/
def H1 : Prop :=
  ∀ n s : ℕ, 300<n → 0<s → 2^(30*(s-1))<n →
    let Y := 2^(3*s)
    let m := Nat.greatestFib (n-1)
    let L := (Nat.primesLE (Nat.sqrt n)).filter fun p =>
      ∃ i ∈ Icc 2 m, Nat.fib i ≡ n [MOD p*p]
    n ≤ Y^10 → n < (∏ p ∈ L,p)^2 →
    (∀ j : ℕ, 3≤j → ∀ P Q : Finset ℕ, P⊆Q → (∀ p ∈ Q, p.Prime) →
      (∏ p ∈ Q,p)^2 ≤ n → (∏ p ∈ Q,p)^2 ≤ Nat.fib (j+1) →
      (Q \ P).card < ((Icc 2 j).filter fun i => ∀ q ∈ P, ¬Nat.fib i ≡ n [MOD q*q]).card) →
    (∃ T ⊆ L, min n (Y^8) ≤ (∏ p ∈ T,p)^2 ∧ (∏ p ∈ T,p) ≤ Y^6) →
    ∃ i ∈ Icc 2 m, ∀ p ∈ L, ¬Nat.fib i ≡ n [MOD p*p]

/-- A pair sharing a prime with its shift difference, or with
small cofactor product after dividing out the common divisor. -/
def H2 : Prop :=
  ∀ n s : ℕ, 300<n → 0<s → 2^(30*(s-1))<n →
    let Y := 2^(3*s)
    let h := 12*s+1
    let m := Nat.greatestFib (n-1)
    let L := (Nat.primesLE (Nat.sqrt n)).filter fun p =>
      ∃ i ∈ Icc 2 m, Nat.fib i ≡ n [MOD p*p]
    n ≤ Y^10 → n < (∏ p ∈ L,p)^2 →
    (∀ j : ℕ, 3≤j → ∀ P Q : Finset ℕ, P⊆Q → (∀ p ∈ Q, p.Prime) →
      (∏ p ∈ Q,p)^2 ≤ n → (∏ p ∈ Q,p)^2 ≤ Nat.fib (j+1) →
      (Q \ P).card < ((Icc 2 j).filter fun i => ∀ q ∈ P, ¬Nat.fib i ≡ n [MOD q*q]).card) →
    (∀ T ⊆ L, Y^4 ≤ (∏ p ∈ T,p) → Y^6 < (∏ p ∈ T,p)) →
    (∀ p ∈ L, p<Y^4) →
    (∏ p ∈ L.filter (fun p => p ≤ Y^2),p) < Y →
    (L.filter fun p => Y^2<p ∧ p≤Y^3).card ≤ 1 →
    let S := (let P := L.filter (fun p => p≤Y^3); (Icc 2 h).filter fun i => ∀ p ∈ P, ¬Nat.fib i ≡ n [MOD p*p])
    (∀ c : ℕ, 3*s≤2^c → 2*s/(4*c+8) ≤ S.card) →
    let U := L.filter fun p => p≤Y^3
    let W := (Icc 2 m).filter fun i => ∀ p ∈ U, ¬Nat.fib i ≡ n [MOD p*p]
    W.Nonempty →
    (∃ i ∈ W, ∃ j ∈ W, i≠j ∧ ∃ p q a b : ℕ,
      p.Prime ∧ q.Prime ∧ Y^3<p ∧ Y^3<q ∧ 0<a ∧ a<Y^4 ∧ 0<b ∧ b<Y^4 ∧
      n=Nat.fib i+a*p^2 ∧ n=Nat.fib j+b*q^2 ∧
      ¬(((Nat.fib j:ℤ)-Nat.fib i).natAbs.Coprime (p*q) ∧ Y^6*(Nat.gcd a b)^2<a*b)) →
    ∃ i ∈ Icc 2 m, ∀ p ∈ L, ¬Nat.fib i ≡ n [MOD p*p]

/-- A simultaneous system over the entire surviving set. -/
def H3 : Prop :=
  ∀ n s : ℕ, 300<n → 0<s → 2^(30*(s-1))<n →
    let Y := 2^(3*s)
    let h := 12*s+1
    let m := Nat.greatestFib (n-1)
    let L := (Nat.primesLE (Nat.sqrt n)).filter fun p =>
      ∃ i ∈ Icc 2 m, Nat.fib i ≡ n [MOD p*p]
    n ≤ Y^10 → n < (∏ p ∈ L,p)^2 →
    (∀ j : ℕ, 3≤j → ∀ P Q : Finset ℕ, P⊆Q → (∀ p ∈ Q, p.Prime) →
      (∏ p ∈ Q,p)^2 ≤ n → (∏ p ∈ Q,p)^2 ≤ Nat.fib (j+1) →
      (Q \ P).card < ((Icc 2 j).filter fun i => ∀ q ∈ P, ¬Nat.fib i ≡ n [MOD q*q]).card) →
    (∀ T ⊆ L, Y^4 ≤ (∏ p ∈ T,p) → Y^6 < (∏ p ∈ T,p)) →
    (∀ p ∈ L, p<Y^4) →
    (∏ p ∈ L.filter (fun p => p ≤ Y^2),p) < Y →
    (L.filter fun p => Y^2<p ∧ p≤Y^3).card ≤ 1 →
    let S := (let P := L.filter (fun p => p≤Y^3); (Icc 2 h).filter fun i => ∀ p ∈ P, ¬Nat.fib i ≡ n [MOD p*p])
    (∀ c : ℕ, 3*s≤2^c → 2*s/(4*c+8) ≤ S.card) →
    let U := L.filter fun p => p≤Y^3
    let W := (Icc 2 m).filter fun i => ∀ p ∈ U, ¬Nat.fib i ≡ n [MOD p*p]
    W.Nonempty →
    ∀ p a : ℕ → ℕ,
    (∀ i∈W, (p i).Prime ∧ Y^3<p i ∧ p i<Y^4 ∧ 0<a i ∧ a i<Y^4 ∧ Squarefree (a i)) →
    (∀ i∈W, ∀ j∈W, i≠j →
      ((Nat.fib j:ℤ)-Nat.fib i).natAbs.Coprime (p i*p j) ∧
      Nat.gcd (a i) (a j)<Y ∧ Y^6*(Nat.gcd (a i) (a j))^2<a i*a j) →
    (∃ A ⊆ W, W.card ≤ A.card+1 ∧ ∀ i∈A, Y^3<a i ∧ (p i)^2<Y^7) →
    ∃ i ∈ W, n ≠ Nat.fib i+a i*(p i)^2

set_option maxHeartbeats 650000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a304331_R1.H2 := by
  classical
  intro h1 h2 h3 v hv hv1
  by_contra missing
  have exists_bad : ∃ u : ℕ, 1<u ∧ ¬(∃ k t : ℕ, 1<k ∧ 0<t ∧ Squarefree t ∧ Nat.fib k+t=u) := ⟨v,hv1,missing⟩
  let n := Nat.find exists_bad
  obtain ⟨hn,bad⟩ := Nat.find_spec exists_bad
  have least (r : ℕ) (hr : 1<r) (rl : r<n) : (∃ k t : ℕ, 1<k ∧ 0<t ∧ Squarefree t ∧ Nat.fib k+t=r) :=
    Classical.byContradiction fun no => Nat.find_min exists_bad rl ⟨hr,no⟩
  have big : 300<n := by
    by_contra! le
    exact bad (represented_small n hn le)
  obtain ⟨s,sp,bottom,hi,room,top⟩ := dyadic big
  let Y := 2^(3*s)
  let h := 12*s+1
  let m := Nat.greatestFib (n-1)
  let L := (Nat.primesLE (Nat.sqrt n)).filter fun p =>
    ∃ i ∈ Icc 2 m, Nat.fib i ≡ n [MOD p*p]
  have yp : 1<Y := one_lt_pow₀ (by decide) (by omega)
  have prime (p : ℕ) (pm : p∈L) := Nat.prime_of_mem_primesLE (mem_filter.mp pm).1
  have cover (i : ℕ) (im : i ∈ Icc 2 m) : ∃ p ∈ L, Nat.fib i ≡ n [MOD p*p] :=
    obstruction (by omega : 2<n) bad im
  have cost := price (by omega : 2<n) least prime cover
  have ex (j : ℕ) (j3 : 3≤j) (P Q : Finset ℕ) := exchange_sets (P:=P) (Q:=Q) j3 least
  have close : (∃ i ∈ Icc 2 m, ∀ p ∈ L, ¬Nat.fib i ≡ n [MOD p*p]) → False := by
    rintro ⟨i,im,ok⟩
    obtain ⟨p,pm,t⟩ := cover i im
    exact ok p pm t
  by_cases mid : (∃ T ⊆ L, min n (Y^8) ≤ (∏ p ∈ T,p)^2 ∧ (∏ p ∈ T,p) ≤ Y^6)
  · exact close (h1 n s big sp bottom hi cost ex mid)
  have gap : ∀ T ⊆ L, Y^4 ≤ (∏ p ∈ T,p) → Y^6 < (∏ p ∈ T,p) := by
    intro T sub low
    by_contra! up
    have sq := Nat.pow_le_pow_left low 2
    rw [←pow_mul] at sq
    exact mid ⟨T,sub,(min_le_right n (Y^8)).trans sq,up⟩
  have wide : Y^4 ≤ ∏ p ∈ L,p := by
    have w : Y^6 < ∏ p ∈ L,p :=
      lt_of_not_ge (fun u => mid ⟨L,Subset.rfl,(min_le_left n _).trans cost.le,u⟩)
    exact (Nat.pow_le_pow_right (by omega) (by decide : 4≤6)).trans w.le
  have lim (p : ℕ) (pm : p∈L) : p ≤ Y^6 := by
    have sq := Nat.le_sqrt'.mp (Nat.le_of_mem_primesLE (mem_filter.mp pm).1)
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    rw [←pow_mul]
    exact sq.trans (hi.trans (Nat.pow_le_pow_right (by omega : 0<Y) (by decide)))
  have upper (p : ℕ) (pm : p∈L) := no_single gap pm (lim p pm)
  have tiny := tiny_budget gap yp wide lim
  have one := transition_unique gap
  let S := (let P := L.filter (fun p => p≤Y^3); (Icc 2 h).filter fun i => ∀ p ∈ P, ¬Nat.fib i ≡ n [MOD p*p])
  have size (c : ℕ) (sc : 3*s≤2^c) : 2*s/(4*c+8) ≤ S.card :=
    survivors sp least room prime sc tiny gap
  let U := L.filter fun p => p≤Y^3
  let W := (Icc 2 m).filter fun i => ∀ p ∈ U, ¬Nat.fib i ≡ n [MOD p*p]
  have neW : W.Nonempty := uncovered yp (by omega : 2<n) least prime mid tiny one
  have fm : Nat.fib m<n := by
    have u : Nat.fib m≤n-1 := Nat.le_greatestFib.mp (le_refl m)
    omega
  have exi (i : ℕ) : ∃ p a : ℕ, i∈W →
      p.Prime ∧ Y^3<p ∧ p<Y^4 ∧ 0<a ∧ a<Y^4 ∧ Squarefree a ∧ n=Nat.fib i+a*p^2 := by
    by_cases im : i∈W
    · obtain ⟨p,a,all⟩ := force_private (L:=L) yp fm hi bad Subset.rfl upper im
      exact ⟨p,a,fun _ => all⟩
    · exact ⟨0,0,fun hm => (im hm).elim⟩
  choose p a data using exi
  by_cases weak : (∃ i ∈ W, ∃ j ∈ W, i≠j ∧ ∃ p q a b : ℕ,
      p.Prime ∧ q.Prime ∧ Y^3<p ∧ Y^3<q ∧ 0<a ∧ a<Y^4 ∧ 0<b ∧ b<Y^4 ∧
      n=Nat.fib i+a*p^2 ∧ n=Nat.fib j+b*q^2 ∧
      ¬(((Nat.fib j:ℤ)-Nat.fib i).natAbs.Coprime (p*q) ∧ Y^6*(Nat.gcd a b)^2<a*b))
  · exact close (h2 n s big sp bottom hi cost ex gap upper tiny one size neW weak)
  have sep (i : ℕ) (im : i∈W) (j : ℕ) (jm : j∈W) (ne : i≠j) :
      ((Nat.fib j:ℤ)-Nat.fib i).natAbs.Coprime (p i*p j) ∧
      Y^6*(Nat.gcd (a i) (a j))^2<a i*a j := by
    obtain ⟨pp,pl,_,ap,au,_,x⟩ := data i im
    obtain ⟨qp,ql,_,bp,bu,_,y⟩ := data j jm
    by_contra fail
    exact weak ⟨i,im,j,jm,ne,p i,p j,a i,a j,pp,qp,pl,ql,ap,au,bp,bu,x,y,fail⟩
  obtain ⟨gcds,range⟩ := balanced (W:=W) (p:=p) (a:=a) yp hi
    (fun i im => by
      obtain ⟨_,_,_,ap,au,_,x⟩ := data i im
      exact ⟨ap,au,x⟩) (fun i im j jm ne => (sep i im j jm ne).2)
  obtain ⟨i,im,no⟩ := h3 n s big sp bottom hi cost ex gap upper tiny one size neW p a
    (fun i im => by
      obtain ⟨pp,pl,pu,ap,au,sf,_⟩ := data i im
      exact ⟨pp,pl,pu,ap,au,sf⟩)
    (fun i im j jm ne => ⟨(sep i im j jm ne).1,gcds i im j jm ne,(sep i im j jm ne).2⟩) range
  exact no (data i im).2.2.2.2.2.2

end OMA.R_oeis_a304331_R1_H2_R3
