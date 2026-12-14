import OMAReductions.R_oeis_a236308_R1

/-!
# Short-gap bounds for Catalan numbers in multiplicative subgroups

This develops the odd-divisor sieve in @perturbedmuffin's reduction of
Zhi-Wei Sun's primitive-root conjecture for prime-index Catalan numbers.

For a prime p and exponent d, two hits at distance h give a polynomial
equation of degree at most dh. It is nonzero because evaluation at (p-1)/2
kills the numerator while preserving the denominator. Dividing the index
interval into blocks bounds the number of hits by one terminal point per
block and the sum of the short-gap bounds.

If p-1 has a unique odd prime divisor r, Chebyshev's lower bound for the
prime count gives the desired density whenever r is at least 4096 K³, where
K is the binary length of floor(p/2)+1. For several odd divisors, one can
combine a direct count for a selected subset with independently optimized
block lengths for the rest.
-/

namespace OMA.R_oeis_a236308_R1_H1_R1

open Finset Polynomial

private lemma cat_succ (n : ℕ) :
    (n+2)*catalan (n+1) = 2*(2*n+1)*catalan n := by
  have he := Nat.succ_mul_centralBinom_succ n
  rw [← succ_mul_catalan_eq_centralBinom, ← succ_mul_catalan_eq_centralBinom] at he
  apply Nat.mul_left_cancel (show 0<n+1 by omega)
  linear_combination he

private lemma shifted {K : Type*} [CommRing K] (n h : ℕ) :
    (catalan (n+h) : K) * (∏ i ∈ range h, ((n : K)+i+2)) =
      (catalan n : K) * (∏ i ∈ range h, 2*(2*((n : K)+i)+1)) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have st := congrArg (fun q : ℕ => (q : K)) (cat_succ (n+h))
    push_cast at st
    simp only [prod_range_succ]
    conv_rhs => rw [← mul_assoc, ← ih]
    change (catalan ((n+h)+1) : K) * _ = _
    linear_combination (∏ i ∈ range h, ((n : K)+i+2)) * st

private lemma few_pairs {p d h : ℕ} (hp : p.Prime) (hd : 0 < d)
    (hh : 0 < h) (hsmall : 2*h+1<p) (T : Finset ℕ)
    (bound : ∀ n ∈ T, n<p)
    (pair : ∀ n ∈ T, (catalan n : ZMod p)^d=1 ∧ (catalan (n+h) : ZMod p)^d=1) :
    T.card ≤ d*h := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let U : (ZMod p)[X] := ∏ i ∈ range h, C 2 * (C 2*(X+C (i : ZMod p))+1)
  let V : (ZMod p)[X] := ∏ i ∈ range h, (X + C (i : ZMod p) + C 2)
  have eu (x : ZMod p) : U.eval x = ∏ i ∈ range h, 2*(2*(x+i)+1) := by simp [U,eval_prod]
  have ev (x : ZMod p) : V.eval x = ∏ i ∈ range h, (x+i+2) := by simp [V,eval_prod]
  let P := U^d-V^d
  have roots (n : ℕ) (hn : n∈T) : P.eval (n : ZMod p)=0 := by
    have eqn := congrArg (fun z : ZMod p => z^d) (shifted (K:=ZMod p) n h)
    have hpairs := pair n hn
    simp only [mul_pow,hpairs.1,hpairs.2,one_mul] at eqn
    simpa only [P,eval_sub,eval_pow,eu,ev,sub_eq_zero] using eqn.symm
  let a := (p-1)/2
  have odd := hp.eq_two_or_odd.resolve_left (by omega)
  have twice : 2*a+1=p := by dsimp [a]; omega
  have u0 : U.eval (a : ZMod p)=0 := by
    rw [eu]
    apply Finset.prod_eq_zero (mem_range.mpr hh : 0∈range h)
    have zero : ((2*a+1 : ℕ) : ZMod p)=0 := by rw [twice,ZMod.natCast_self]
    push_cast at zero
    simp [zero]
  have v0 : V.eval (a : ZMod p)≠0 := by
    rw [ev]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have hi' := mem_range.mp hi
    have pos : 0 < a+i+2 := by omega
    have lt : a+i+2 < p := by omega
    have ndiv : ¬p ∣ a+i+2 := by intro e; exact lt.not_ge (Nat.le_of_dvd pos e)
    simpa only [Nat.cast_add,Nat.cast_ofNat] using (mt (ZMod.natCast_eq_zero_iff _ _).mp ndiv)
  have nonzero : P≠0 := by
    intro z
    have value := congrArg (fun f : (ZMod p)[X] => f.eval (a : ZMod p)) z
    exact (pow_ne_zero d v0) (by simpa only [P,eval_sub,eval_pow,u0,zero_pow hd.ne',zero_sub,eval_zero,neg_eq_zero] using value)
  have linU (i : ℕ) : (C 2 * (C 2*(X+C (i : ZMod p))+1)).natDegree ≤ 1 := by
    apply (natDegree_C_mul_le _ _).trans
    apply (natDegree_add_le _ _).trans
    apply max_le
    · apply (natDegree_C_mul_le _ _).trans
      exact (natDegree_add_le _ _).trans (by simp)
    · simp
  have linV (i : ℕ) : (X+C (i : ZMod p)+C 2).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (by simp)) (by simp))
  have deg {f : ℕ → (ZMod p)[X]} (lin : ∀ i, (f i).natDegree ≤ 1) :
      (∏ i ∈ range h, f i).natDegree ≤ h :=
    (natDegree_prod_le _ _).trans (by simpa using Finset.sum_le_sum (s:=range h) (fun i _ => lin i))
  have degP : P.natDegree ≤ d*h := (natDegree_sub_le _ _).trans (max_le
    (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (deg linU)))
    (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (deg linV))))
  by_contra! fail
  apply nonzero
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P (f:=fun i : T => (i.val : ZMod p))
  · intro i j eq
    apply Subtype.ext
    have modEq := (ZMod.natCast_eq_natCast_iff _ _ _).mp eq
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt (bound _ i.property),Nat.mod_eq_of_lt (bound _ j.property)] using modEq
  · exact fun i => roots _ i.property
  · simpa using degP.trans_lt fail

/-- Charge a point to its block's final point, or to a positive gap shorter
than the block. Each gap is counted only among points of the original set. -/
private lemma gap_bound {T : Finset ℕ} {L H d : ℕ}
    (bound : ∀ n∈T, n≤L) (hH : 0<H)
    (pairs : ∀ h∈Icc 1 H, (T.filter (fun n => n+h∈T)).card ≤ d*h) :
    T.card ≤ L/H+1 + ∑ h∈Icc 1 H, d*h := by
  classical
  let E := T.filter (fun n => ∀ m∈T, n/H=m/H → m≤n)
  let G (h : ℕ) := T.filter (fun n => n+h∈T)
  have ec : E.card ≤ L/H+1 := by
    have cmp : E.card ≤ (range (L/H+1)).card := by
      apply card_le_card_of_injOn (fun n : ℕ => n/H)
      · intro n hn
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (bound n (mem_filter.mp hn).1)))
      · intro n hn m hm heq
        exact Nat.le_antisymm ((mem_filter.mp hm).2 n (mem_filter.mp hn).1 heq.symm)
          ((mem_filter.mp hn).2 m (mem_filter.mp hm).1 heq)
    simpa using cmp
  have sub : T ⊆ E ∪ (Icc 1 H).biUnion G := by
    intro n hn
    by_cases h : ∀ m∈T, n/H=m/H → m≤n
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,h⟩)
    push Not at h
    obtain ⟨m,hm,same,lt⟩ := h
    have hm1 := Nat.div_add_mod m H
    have hn1 := Nat.div_add_mod n H
    rw [←same] at hm1
    have modlt := Nat.mod_lt m hH
    have gap : m-n ∈ Icc 1 H := mem_Icc.mpr ⟨by omega,by omega⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨m-n,gap,mem_filter.mpr ⟨hn,by simpa [Nat.add_sub_of_le lt.le] using hm⟩⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add ec
    (card_biUnion_le.trans (sum_le_sum pairs))))

private lemma bad_count {p d H : ℕ} (hp : p.Prime) (hd : 0<d) (hH : 0<H)
    (hs : 2*H+1<p) {Q : Finset ℕ} (bound : ∀ n ∈ Q, 2*n < p) :
    (Q.filter (fun n => (catalan n : ZMod p)^d=1)).card ≤
      (p/2)/H+1 + ∑ h∈Icc 1 H, d*h := by
  classical
  let T := Q.filter (fun n => (catalan n : ZMod p)^d=1)
  apply gap_bound (T:=T) (L:=p/2) (H:=H) (d:=d)
  · intro n hn
    have := bound _ (mem_filter.mp hn).1
    omega
  · exact hH
  · intro h hh
    have bounds := mem_Icc.mp hh
    apply few_pairs hp hd bounds.1 (by omega)
    · intro n hn
      have := bound _ (mem_filter.mp (mem_filter.mp hn).1).1
      omega
    · intro n hn
      exact ⟨(mem_filter.mp (mem_filter.mp hn).1).2,(mem_filter.mp (mem_filter.mp hn).2).2⟩

private lemma restore {N : ℕ} (Q R : Finset ℕ) (bad : ℕ → ℕ → Prop)
    [DecidableRel bad]
    (cover : N*(Q.filter (fun n => ∃ r∈R, bad n r)).card ≤ Q.card*(N-N.totient)) :
    Q.card*N.totient ≤ N*(Q.filter (fun n => ∀ r∈R, ¬bad n r)).card := by
  classical
  have partition := Q.card_filter_add_card_filter_not (fun n => ∃ r∈R, bad n r)
  simp only [not_exists, not_and] at partition
  have tot := Nat.sub_add_cancel (Nat.totient_le N)
  nlinarith only [cover,congrArg (fun t => N*t) partition,
    congrArg (fun t => Q.card*t) tot]

private lemma partial_cover {p : ℕ} (hp : p.Prime) (Q R S : Finset ℕ)
    (H : ℕ → ℕ) (bounds : ∀ n ∈ Q, 2*n<p)
    (valid : ∀ r∈R, r∣p-1 ∧ 0<r ∧ 0<H r ∧ 2*H r+1<p) :
    (Q.filter (fun n => ∃ r∈R, (catalan n : ZMod p)^((p-1)/r)=1)).card ≤
      (Q.filter (fun n => ∃ r∈S, (catalan n : ZMod p)^((p-1)/r)=1)).card +
      ∑ r∈R\S, ((p/2)/(H r)+1+∑ h∈Icc 1 (H r), ((p-1)/r)*h) := by
  classical
  let B (r : ℕ) := Q.filter (fun n => (catalan n : ZMod p)^((p-1)/r)=1)
  let U (F : Finset ℕ) := Q.filter (fun n => ∃ r∈F, (catalan n : ZMod p)^((p-1)/r)=1)
  have sub : U R ⊆ U S ∪ (R\S).biUnion B := by
    intro n hn
    obtain ⟨hq,r,hr,h⟩ := mem_filter.mp hn
    by_cases hs : r ∈ S
    · exact mem_union_left _ (mem_filter.mpr ⟨hq,r,hs,h⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨r,mem_sdiff.mpr ⟨hr,hs⟩,mem_filter.mpr ⟨hq,h⟩⟩)
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add_left
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro r hr
  obtain ⟨div,pos,Hpos,small⟩ := valid r (mem_sdiff.mp hr).1
  have pp := hp.two_le
  exact bad_count hp (Nat.div_pos (Nat.le_of_dvd (by omega) div) pos) Hpos small bounds

/-- An elementary logarithmic lower bound for the number of prime indices. -/
private lemma index_density {p K : ℕ} (hp : p.Prime) (h5 : 3<p)
    (hk : p/2+1 ≤ 2^K) :
    p/2 ≤ K*((((range p).filter (fun q => q.Prime ∧ 2*q<p)).card)+1) := by
  let n := p/2
  have n2 : 1<n := by dsimp [n]; omega
  have ent : (range p).filter (fun q => q.Prime ∧ 2*q<p) = n.primesLE := by
    ext q
    have ho := hp.eq_two_or_odd.resolve_left (by omega)
    simp only [mem_filter,mem_range,Nat.mem_primesLE]
    dsimp [n]
    constructor
    · rintro ⟨_,hq,lt⟩; exact ⟨by omega,hq⟩
    · rintro ⟨le,hq⟩; exact ⟨by omega,hq,by omega⟩
  rw [ent,Nat.primesLE_card_eq_primeCounting]
  have hreal : (n : ℝ)+1 ≤ (2:ℝ)^K := by exact_mod_cast hk
  have log1 : Real.log ((n:ℝ)+1) ≤ K*Real.log 2 := by
    simpa only [Real.log_pow] using Real.log_le_log (by positivity) hreal
  have logn : Real.log (n:ℝ) ≤ K*Real.log 2 :=
    (Real.log_le_log (by exact_mod_cast (by omega : 0<n)) (by linarith : (n:ℝ)≤n+1)).trans log1
  have pos : 0<Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast n2)
  have pi := (div_le_iff₀ pos).mp (Chebyshev.pi_ge n)
  have bound := mul_le_mul_of_nonneg_left logn (show 0≤(n.primeCounting:ℝ) by positivity)
  have half : 0<Real.log 2 := Real.log_pos (by norm_num)
  have cut : (n:ℝ)*Real.log 2 ≤ (K*((n.primeCounting:ℝ)+1))*Real.log 2 := by
    nlinarith only [pi,log1,bound]
  exact_mod_cast (le_of_mul_le_mul_right cut half)

/-- At most half the residue classes modulo an even number are units. -/
private lemma totient_half (n : ℕ) : (2*n).totient ≤ n := by
  rw [Nat.totient_eq_card_coprime]
  let T := (range (2*n)).filter ((2*n).Coprime ·)
  have odd {i : ℕ} (hi : i∈T) : i%2=1 := by
    have hc := (mem_filter.mp hi).2.of_dvd_left (dvd_mul_right 2 n)
    exact Nat.two_dvd_ne_zero.mp (Nat.prime_two.coprime_iff_not_dvd.mp hc)
  have le : T.card ≤ (range n).card := by
    apply card_le_card_of_injOn (fun i : ℕ => i/2)
    · intro i hi
      apply mem_range.mpr
      have b := mem_range.mp (mem_filter.mp hi).1
      change i/2<n
      omega
    · intro i hi j hj eq
      have e : i/2=j/2 := eq
      have x:=odd hi
      have y:=odd hj
      omega
  simpa using le

private lemma large_gap_budget {p K r : ℕ} (hp : p.Prime) (h5 : 3<p)
    (hK : 0<K) (hk : p/2+1 ≤ 2^K) (hr : r ∣ p-1) (hr0 : 0<r)
    (large : 4096*K^3 ≤ r) :
    let H := 8*K
    0<H ∧ 2*H+1<p ∧ (p-1)*((p/2)/H+1+∑ h∈Icc 1 H, ((p-1)/r)*h) ≤
      ((range p).filter (fun q => q.Prime ∧ 2*q<p)).card*((p-1)-(p-1).totient) := by
  let n := p/2
  let H := 8*K
  let d := (p-1)/r
  let Q := (range p).filter (fun q => q.Prime ∧ 2*q<p)
  have odd := hp.eq_two_or_odd.resolve_left (by omega)
  have eN : p-1=2*n := by dsimp [n]; omega
  have posD : 0<d := Nat.div_pos (Nat.le_of_dvd (by omega) hr) hr0
  have base : d*r=2*n := (Nat.div_mul_cancel hr).trans eN
  have mass : d*(4096*K^3) ≤ 2*n := base ▸ Nat.mul_le_mul_left d large
  have K3 : K≤K^3 := Nat.le_self_pow (by decide) K
  have K3d : K^3 ≤ d*K^3 := Nat.le_mul_of_pos_left _ posD
  have enough : 8*K+2 ≤ n := by nlinarith only [mass,K3,K3d,hK]
  have hpos : 0<H := by dsimp [H]; omega
  refine ⟨hpos,by dsimp [H,n] at *; omega,?_⟩
  have sumBd : (∑ h∈Icc 1 H, d*h) ≤ H*(d*H) := by
    calc
      _ ≤ ∑ _h∈Icc 1 H, d*H := sum_le_sum (fun h hh => Nat.mul_le_mul_left d (mem_Icc.mp hh).2)
      _ = _ := by simp
  let gap := n/H+1+∑ h∈Icc 1 H, d*h
  have divBd := Nat.div_mul_le_self n H
  have mag : 4*K*gap ≤ n := by
    dsimp [gap]
    dsimp [H] at divBd sumBd ⊢
    nlinarith only [mass,divBd,Nat.mul_le_mul_left (4*K) sumBd,K3,K3d]
  have cnt : n≤K*(Q.card+1) := index_density hp h5 hk
  have qle : 2*gap ≤ Q.card := by
    have cancel : K*(4*gap) ≤ K*(Q.card+1) := by nlinarith only [mag,cnt]
    have := Nat.le_of_mul_le_mul_left cancel hK
    dsimp [gap] at *
    omega
  have half : n ≤ (p-1)-(p-1).totient := by
    rw [eN]
    have := totient_half n
    omega
  change (p-1)*gap ≤ Q.card*((p-1)-(p-1).totient)
  calc
    (p-1)*gap = (2*gap)*n := by rw [eN]; ring
    _ ≤ _ := Nat.mul_le_mul qle half

/-- One odd divisor remains only when every admissible block length gives
too large a bound for its exceptional Catalan values. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 3<p → p≠41 →
    (∀ r : ℕ, r.Prime → p≠2*r+1) → (∀ r : ℕ, r.Prime → p≠4*r+1) →
    (∀ a : ℕ, p-1≠2^a) →
    let N := p-1
    let Q := (range p).filter (fun q => q.Prime ∧ 2*q<p)
    ∀ r : ℕ, N.primeFactors.erase 2 = {r} → r < 4096*(Nat.log 2 (p/2+1)+1)^3 →
    (∀ H : ℕ, 0<H → 2*H+1<p →
      Q.card*(N-N.totient) < N*((p/2)/H+1+∑ h∈Icc 1 H, (N/r)*h)) →
    N*(Q.filter (fun q => (catalan q : ZMod p)^(N/r)=1)).card ≤ Q.card*(N-N.totient)

/-- For several odd divisors, one may estimate a selected union directly
and charge the other divisors to short gaps of independently chosen lengths. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 3<p → p≠41 →
    (∀ r : ℕ, r.Prime → p≠2*r+1) → (∀ r : ℕ, r.Prime → p≠4*r+1) →
    (∀ a : ℕ, p-1≠2^a) →
    let N := p-1
    let Q := (range p).filter (fun q => q.Prime ∧ 2*q<p)
    let R := N.primeFactors.erase 2
    2 ≤ R.card →
    (∀ H : ℕ → ℕ, (∀ r∈R, 0<H r ∧ 2*H r+1<p) →
      Q.card*(N-N.totient) < N*(∑ r∈R, ((p/2)/(H r)+1+∑ h∈Icc 1 (H r), (N/r)*h))) →
    ∃ S ⊆ R, ∃ H : ℕ → ℕ, (∀ r∈R, 0<H r ∧ 2*H r+1<p) ∧
      N*((Q.filter (fun q => ∃ r∈S, (catalan q : ZMod p)^(N/r)=1)).card+
        ∑ r∈R\S, ((p/2)/(H r)+1+∑ h∈Icc 1 (H r), (N/r)*h)) ≤ Q.card*(N-N.totient)

theorem main : H1 → H2 → OMA.R_oeis_a236308_R1.H1 := by
  classical
  intro one many p hp big p41 safe twice power
  let N := p-1
  let Q := (range p).filter (fun q => q.Prime ∧ 2*q<p)
  let R := N.primeFactors.erase 2
  let B (n r : ℕ) := (catalan n : ZMod p)^(N/r)=1
  let gap (H r : ℕ) := (p/2)/H+1+∑ h∈Icc 1 H, (N/r)*h
  change Q.card*N.totient ≤ N*(Q.filter (fun n => ∀ r∈R, ¬B n r)).card
  apply restore Q R B
  have qsmall n (hn : n∈Q) : 2*n<p := (mem_filter.mp hn).2.2
  have info r (hr : r∈R) : r∣p-1 ∧ 0<r := by
    have hs := Nat.mem_primeFactors.mp (mem_erase.mp hr).2
    exact ⟨hs.2.1,hs.1.pos⟩
  have estimate (S : Finset ℕ) (H : ℕ → ℕ)
      (hh : ∀ r∈R, 0<H r ∧ 2*H r+1<p) :
      (Q.filter (fun n => ∃ r∈R, B n r)).card ≤
      (Q.filter (fun n => ∃ r∈S, B n r)).card + ∑ r∈R\S, gap (H r) r := by
    exact partial_cover hp Q R S H qsmall (fun r hr =>
      ⟨(info _ hr).1,(info _ hr).2,(hh _ hr).1,(hh _ hr).2⟩)
  by_cases cert : ∃ H : ℕ → ℕ, (∀ r∈R, 0<H r ∧ 2*H r+1<p) ∧
      N*(∑ r∈R, gap (H r) r) ≤ Q.card*(N-N.totient)
  · obtain ⟨H,hh,budget⟩ := cert
    have e := estimate ∅ H hh
    simp only [notMem_empty, false_and, exists_false, filter_false, card_empty, zero_add,
      sdiff_empty] at e
    exact (Nat.mul_le_mul_left _ e).trans budget
  push Not at cert
  rcases lt_trichotomy R.card 1 with small | single | multi
  · have emp : R=∅ := card_eq_zero.mp (by omega)
    simp [emp]
  · obtain ⟨r,hr⟩ := card_eq_one.mp single
    let K := Nat.log 2 (p/2+1)+1
    have restricted (H : ℕ) (pos : 0<H) (sm : 2*H+1<p) :
        Q.card*(N-N.totient) < N*gap H r := by
      have e := cert (fun _=>H) (fun _ _ => ⟨pos,sm⟩)
      simpa [hr] using e
    have smallr : r < 4096*K^3 := by
      by_contra! large
      have hrm : r∈R := hr ▸ mem_singleton_self _
      have hpow : p/2+1≤2^K := (Nat.lt_pow_succ_log_self (by decide : 1<2) _).le
      obtain ⟨pos,sm,bud⟩ := large_gap_budget hp big (show 0<K by dsimp [K]; omega) hpow
        (info r hrm).1 (info r hrm).2 large
      exact (restricted _ pos sm).not_ge bud
    have h := one p hp big p41 safe twice power r hr smallr restricted
    simpa only [hr,mem_singleton,exists_eq_left] using h
  · obtain ⟨S,_,H,hh,h⟩ := many p hp big p41 safe twice power (show 2≤R.card by omega) cert
    exact (Nat.mul_le_mul_left _ (estimate S H hh)).trans h

end OMA.R_oeis_a236308_R1_H1_R1
