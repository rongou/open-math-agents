import OMAReductions.R_oeis_a241492_R1_H2_R1
import Mathlib

/-!
A241492, Sun's conjecture on primitive roots among products of consecutive
integers. Source https://oeis.org/A241492 and https://arxiv.org/abs/1405.0290.
The least-exception method in the immediate parent (pronicEscapes, citing
Treviño) gives the starting point for the adjacent-pair argument below.

Write p-1 = 2 e q where e is a power of two and q an odd prime. Suppose
no pronic escapes both exponent tests. Except for the small case e=2,
two is a square. If n is the least positive nonsquare, n+1 is a square
and n(n+1)<p. Thus both u=n(n-1) and v=n(n+1) are nonsquares forced into
the cyclic group of order 2e. They have full order there and v=u^j with j odd.

Consequently p divides the resultant of X^e+1 and (X-X^j)^2-2(X+X^j).
This integer is nonzero: a common complex root would force the irreducible
first polynomial to divide the second, so both z and -z would be common
roots, an impossibility. On the unit circle the second polynomial has
absolute value at most 5 by the parallelogram law. Hence p ≤ 5^e.

H1 isolates the obstructions for e=8,16. The possible pair (2657,83) is
handled here with the pronic 6. H2 retains the bounded simultaneous equations
for larger e. H3 concerns a repeated odd prime divisor of p-1.
-/

namespace OMA.R_oeis_a241492_R1_H2_R1_H1_R1
open Polynomial


private theorem abs_prod (S : Multiset ℂ) (P : ℂ → ℂ)
    (h : ∀ z ∈ S, ‖P z‖ ≤ 5) : ‖(S.map P).prod‖ ≤ 5^S.card := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,norm_mul,Multiset.card_cons,pow_succ']
    exact mul_le_mul (h a (by simp)) (ih fun z hz => h z (by simp [hz]))
      (norm_nonneg _) (by norm_num)

private theorem fifth (u v : ℂ) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    ‖(u-v)^2-2*(u+v)‖ ≤ 5 := by
  apply le_trans (norm_sub_le _ _)
  rw [norm_pow,norm_mul]
  have h := parallelogram_law_with_norm ℝ u v
  rw [hu,hv] at h
  norm_num
  nlinarith [sq_nonneg (‖u+v‖-1)]

private theorem degree_plus {K : Type*} [CommRing K] [Nontrivial K] (e : ℕ) :
    (X^e+1 : K[X]).natDegree=e := by
  simpa only [map_one] using (natDegree_X_pow_add_C (R:=K) (n:=e) (r:=1))

theorem bound_res {e j : ℕ} (he : 0<e) :
    let F : ℤ[X] := X^e+1
    let G : ℤ[X] := (X-X^j)^2-2*(X+X^j)
    |F.resultant G| ≤ (5:ℤ)^e := by
  intro F G
  let ι := algebraMap ℤ ℂ
  let f := F.map ι
  let g := G.map ι
  have hf : f=X^e+1 := by simp [f,F]
  have hg : g=(X-X^j)^2-2*(X+X^j) := by simp [g,G]
  have deg : f.natDegree=e := hf ▸ degree_plus e
  have lead : f.leadingCoeff=1 := hf ▸ leadingCoeff_X_pow_add_one he
  have split := IsAlgClosed.splits f
  have hinj : Function.Injective ι := FaithfulSMul.algebraMap_injective ℤ ℂ
  have h : ‖ι (F.resultant G)‖ ≤ (5:ℝ)^e := by
    rw [← resultant_map_map,← natDegree_map_eq_of_injective hinj F]
    change ‖f.resultant g f.natDegree G.natDegree‖ ≤ _
    rw [resultant_eq_prod_eval f g _ natDegree_map_le split,lead,one_pow,one_mul,
      ← deg,split.natDegree_eq_card_roots]
    apply abs_prod
    intro z hz
    have root := (mem_roots (show f ≠ 0 from fun h => by rw [h] at lead;simp at lead)).mp hz
    rw [hf,IsRoot.def] at root
    simp only [eval_add,eval_pow,eval_X,eval_one] at root
    have hz1 : ‖z‖=1 := by
      apply (pow_left_inj₀ (norm_nonneg _) zero_le_one he.ne').mp
      rw [← norm_pow,show z^e= -1 by linear_combination root,norm_neg,norm_one,one_pow]
    rw [hg]
    simpa only [eval_sub,eval_pow,eval_add,eval_X,eval_mul,eval_ofNat] using
      fifth z (z^j) hz1 (by rw [norm_pow,hz1,one_pow])
  change ‖algebraMap ℤ ℂ (F.resultant G)‖ ≤ _ at h
  rw [algebraMap_int_eq, Int.coe_castRingHom, Complex.norm_intCast] at h
  exact_mod_cast h


theorem nonzero_res {e j t : ℕ} (ht : e=2^t) (he : Even e) (hj : Odd j) :
    let F : ℤ[X] := X^e+1
    let G : ℤ[X] := (X-X^j)^2-2*(X+X^j)
    F.resultant G ≠ 0 := by
  intro F G
  let ι := algebraMap ℤ ℚ
  have hinj : Function.Injective ι := FaithfulSMul.algebraMap_injective ℤ ℚ
  apply mt (congrArg ι)
  rw [map_zero,← resultant_map_map,← natDegree_map_eq_of_injective hinj F,
    ← natDegree_map_eq_of_injective hinj G]
  apply resultant_ne_zero
  have hf : F.map ι = X^e+1 := by simp [F]
  rw [hf]
  have irr : Irreducible (X^e+1 : ℚ[X]) := by
    have H := cyclotomic.irreducible_rat (show 0<2^(t+1) by positivity)
    rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two] at H
    simpa [ht,Finset.sum_range_succ,add_comm] using H
  rw [irr.coprime_iff_not_dvd]
  intro div
  have ep : 0<e := by rw [ht];positivity
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1:ℂ) ep
  have root (x : ℂ) (hx : x^e= -1) : (x-x^j)^2-2*(x+x^j)=0 := by
    have h := eval₂_dvd (algebraMap ℚ ℂ) x div
    simp [G,eval₂_add,eval₂_sub,eval₂_pow,eval₂_mul,hx] at h
    exact h
  have h := root z hz
  have h' := root (-z) (by rw [he.neg_pow,hz])
  rw [hj.neg_pow] at h'
  have eq : z+z^j=0 := by linear_combination (h'-h)/4
  have zero : z=0 := by
    have : (z-z^j)^2=0 := by rw [eq] at h; simpa using h
    have h0 := sq_eq_zero_iff.mp this
    linear_combination (h0+eq)/2
  rw [zero,zero_pow ep.ne'] at hz
  norm_num at hz

theorem prime_dvd_res {p e j : ℕ} (he : 0<e) (u : ZMod p)
    (hu : u^e= -1) (rel : (u-u^j)^2=2*(u+u^j)) :
    let F : ℤ[X] := X^e+1
    let G : ℤ[X] := (X-X^j)^2-2*(X+X^j)
    (p:ℤ) ∣ F.resultant G := by
  intro F G
  have deg : F.natDegree=e := by
    simpa only [map_one] using (natDegree_X_pow_add_C (R:=ℤ) (n:=e) (r:=1))
  obtain ⟨a,b,_,_,eq⟩ := exists_mul_add_mul_eq_C_resultant F G le_rfl le_rfl
    (Or.inl (by omega))
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  have h := congrArg (aeval u) eq
  simpa [F,G,hu,rel,map_ofNat] using h.symm


/-- Strengthen the parent's least-exception argument for even exponents.
In the delicate case p=n^2+r with 0<r<n, use p=n(n-r)+r(n+1). -/
theorem adjacent {p w : ℕ} (hp : p.Prime) (hw : Even w)
    (two : (2:ZMod p)^w=1)
    (hit : ∃ i : ℕ, 0< i ∧ i*(i+1)<p ∧ ((i*(i+1):ℕ):ZMod p)^w ≠ 1) :
    ∃ n : ℕ, 2<n ∧ n*(n+1)<p ∧
      (((n-1)*n:ℕ):ZMod p)^w ≠ 1 ∧ ((n*(n+1):ℕ):ZMod p)^w ≠ 1 := by
  classical
  obtain ⟨i,hi,lt,fail⟩ := hit
  have ex : ∃ x : ℕ, 0<x ∧ x≤ i+1 ∧ (x:ZMod p)^w≠1 := by
    by_contra! h
    rw [Nat.cast_mul,mul_pow,h i hi (by omega),h (i+1) (by omega) le_rfl,one_mul] at fail
    contradiction
  let n := Nat.find ex
  have spec : 0<n ∧ n≤ i+1 ∧ (n:ZMod p)^w≠1 := Nat.find_spec ex
  obtain ⟨hn,ni,bad⟩ := spec
  have early (k : ℕ) (hk : 0<k) (kn : k<n) : (k:ZMod p)^w=1 := by
    by_contra h
    exact Nat.find_min ex kn ⟨hk,by omega,h⟩
  have h3 : 2<n := by
    by_contra! h
    interval_cases n <;> simp_all
  have next : ((n+1:ℕ):ZMod p)^w=1 := by
    by_cases h : 2∣n
    · obtain ⟨t,ht⟩ := h
      have prod : (n:ZMod p) = (2:ZMod p)*t := by simp [ht]
      rw [prod,mul_pow,two,early t (by omega) (by omega),one_mul] at bad
      contradiction
    · have h' : 2∣n+1 := by omega
      obtain ⟨t,ht⟩ := h'
      rw [ht,Nat.cast_mul,mul_pow,early t (by omega) (by omega),mul_one]
      simpa using two
  have prev := early (n-1) (by omega) (by omega)
  have lower : (n-1)*n < p :=
    lt_of_le_of_lt (Nat.mul_le_mul (show n-1≤ i by omega) ni) lt
  have nd : ¬ n ∣ p := by
    have np : n < p := by nlinarith [Nat.mul_le_mul_right n (show 1 ≤ n-1 by omega)]
    intro h
    rcases (Nat.dvd_prime hp).mp h with h|h <;> omega
  have impossible (y x z : ℕ) (ypos : 0<y) (yl : y<n) (xp : 0<x) (xl : x<n)
      (hz : (z:ZMod p)^w=1) (eq : n*y+x*z=p) : False := by
    have eq' : (n:ZMod p)*y = -((x:ZMod p)*z) := by
      apply eq_neg_of_add_eq_zero_left
      simpa using congrArg (fun r : ℕ => (r:ZMod p)) eq
    have h := congrArg (fun a : ZMod p => a^w) eq'
    rw [mul_pow,early y ypos yl,mul_one,hw.neg_pow,mul_pow,early x xp xl,hz,one_mul] at h
    exact bad h
  have upper : n*(n+1)<p := by
    by_contra! h
    have hne (k : ℕ) : p≠n*k := fun e => nd ⟨k,e⟩
    by_cases hn' : p ≤ n*n
    · have l : n*(n-1)<p := by rwa [mul_comm]
      have r : p<n*n := lt_of_le_of_ne hn' (hne n)
      exact impossible (n-1) (p-n*(n-1)) 1 (by omega) (by omega) (by omega)
        (by rw [Nat.mul_sub_left_distrib]; omega) (by simp) (by rw [mul_one];omega)
    · let r := p-n*n
      have r0 : 0<r := by dsimp [r];omega
      have rn : r<n := by
        have strict := lt_of_le_of_ne h (hne (n+1))
        rw [Nat.mul_add,mul_one] at strict
        dsimp [r]; omega
      apply impossible (n-r) r (n+1) (by omega) (by omega) r0 rn next
      rw [Nat.mul_sub_left_distrib,Nat.mul_add,mul_one,mul_comm r n]
      have le := Nat.mul_le_mul_left n rn.le
      dsimp [r] at *
      omega
  refine ⟨n,h3,upper,?_,?_⟩
  · rw [Nat.cast_mul,mul_pow,prev,one_mul]; exact bad
  · rw [Nat.cast_mul,mul_pow,next,mul_one]; exact bad


private theorem indices {p e t : ℕ} (ht : e=2^t) (hp : 2<p)
    (u v : ZMod p) [Fact p.Prime] (hu : u^e= -1) (hv : v^e= -1) :
    ∃ j<2*e, Odd j ∧ u^j=v := by
  let : Fact (2<p) := ⟨hp⟩
  have ep : 0<e := by rw [ht];positivity
  have db (x : ZMod p) (h : x^e= -1) : x^(2*e)=1 := by
    rw [mul_comm,pow_mul,h];ring
  have root : IsPrimitiveRoot u (2*e) := by
    rw [IsPrimitiveRoot.iff_orderOf]
    have div := orderOf_dvd_of_pow_eq_one (db u hu)
    rw [ht,← pow_succ'] at div
    obtain ⟨k,le,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp div
    by_cases h : k=t+1
    · rw [hk,h,ht,pow_succ']
    · have hdiv : orderOf u ∣ e := by rw [hk,ht]; exact pow_dvd_pow _ (by omega)
      exact False.elim (ZMod.neg_one_ne_one (hu.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hdiv)))
  let : NeZero (2*e) := ⟨by omega⟩
  obtain ⟨j,hj,h⟩ := root.eq_pow_of_pow_eq_one (db v hv)
  refine ⟨j,hj,?_,h⟩
  by_contra hno
  have ev : Even j := by by_contra h; exact hno (Nat.not_even_iff_odd.mp h)
  rw [← h,← pow_mul,mul_comm,pow_mul,hu,ev.neg_one_pow] at hv
  exact ZMod.neg_one_ne_one hv.symm

theorem obstruction {p e t : ℕ} (hp : p.Prime) (hp2 : 2<p)
    (ht : e=2^t) (he : Even e)
    (u v : ZMod p) (hu : u^e= -1) (hv : v^e= -1) (rel : (u-v)^2=2*(u+v)) :
    p ≤ 5^e ∧ ∃ j<2*e, Odd j ∧ (u-u^j)^2=2*(u+u^j) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨j,hj,odd,rfl⟩ := indices ht hp2 u v hu hv
  refine ⟨?_,j,hj,odd,rel⟩
  have ep : 0<e := by rw [ht];positivity
  have hd := prime_dvd_res ep u hu rel
  have hn := nonzero_res ht he odd
  have hl := bound_res (j:=j) ep
  dsimp only at hd hn hl
  have hb := Int.le_of_dvd (abs_pos.mpr hn) ((dvd_abs _ _).mpr hd)
  exact_mod_cast hb.trans hl


/-- If the simultaneous test fails, the two neighboring nonsquares
lie in the same cyclic group of order 2e. -/
theorem shape {p q e t : ℕ} (big : 1000<p) (hp : p.Prime) (hq : q.Prime)
    (ht : e=2^t) (he : Even e) (h : p-1=2*e*q)
    (hit : ∃ i : ℕ, 0< i ∧ i*(i+1)<p ∧ ((i*(i+1):ℕ):ZMod p)^((p-1)/2) ≠ 1)
    (miss : ¬∃ k : ℕ, 0<k ∧ k*(k+1)<p ∧ ((k*(k+1):ℕ):ZMod p)^((p-1)/2) ≠ 1 ∧
        ((k*(k+1):ℕ):ZMod p)^((p-1)/q) ≠ 1) :
    p ≤ 5^e ∧ ∃ u : ZMod p, u^e= -1 ∧ ∃ j<2*e, Odd j ∧ (u-u^j)^2=2*(u+u^j) := by
  let : Fact p.Prime := ⟨hp⟩
  have ep : 0<e := by rw [ht];positivity
  have half : (p-1)/2=e*q := by rw [h,mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0<2)]
  have rem : (p-1)/q=2*e := by rw [h,Nat.mul_div_cancel _ hq.pos]
  have force (k : ℕ) (hk : 0<k) (lt : k*(k+1)<p)
      (bad : ((k*(k+1):ℕ):ZMod p)^((p-1)/2) ≠ 1) :
      ((k*(k+1):ℕ):ZMod p)^e= -1 := by
    have d : ((k*(k+1):ℕ):ZMod p)^(2*e)=1 := by
      rw [← rem]
      by_contra v
      exact miss ⟨k,hk,lt,bad,v⟩
    rw [mul_comm 2 e,pow_mul,sq_eq_one_iff] at d
    rcases d with d|d
    · rw [half,pow_mul,d,one_pow] at bad
      contradiction
    · exact d
  have two : (2:ZMod p)^((p-1)/2)=1 := by
    by_cases small : e≤2
    · have e2 : e=2 := by rw [Nat.even_iff] at he;omega
      by_contra no
      have hh := force 1 (by decide) (by omega) (by simpa using no)
      rw [e2] at hh
      have hz : ((5:ℕ):ZMod p)=0 := by
        norm_num at hh ⊢
        linear_combination hh
      have div := (ZMod.natCast_eq_zero_iff 5 p).mp hz
      have := Nat.le_of_dvd (by decide : 0<5) div
      omega
    · have t2 : 2≤ t := by
        by_contra! h'
        interval_cases t <;> norm_num at ht <;> omega
      have hd : 4∣e := by rw [ht]; exact pow_dvd_pow 2 t2
      have eight : 8∣p-1 := by
        rw [h];exact dvd_mul_of_dvd_left (mul_dvd_mul_left 2 hd) _
      have hs := (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).mpr (.inl (by omega))
      obtain ⟨x,hx⟩ := hs
      have nx : x ≠ 0 := by
        intro z
        rw [z,mul_zero] at hx
        have div := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hx)
        have := Nat.le_of_dvd (by decide : 0<2) div
        omega
      rw [hx,←pow_two,←pow_mul,half,←mul_assoc,←h]
      exact ZMod.pow_card_sub_one_eq_one nx
  have hw : Even ((p-1)/2) := half.symm ▸ he.mul_right q
  obtain ⟨n,hn,lt,l,r⟩ := adjacent hp hw two hit
  have ll : (n-1)*(n-1+1)<p := by
    rw [Nat.sub_add_cancel (by omega : 1≤ n)]
    exact lt_of_le_of_lt (Nat.mul_le_mul (by omega) (by omega)) lt
  have hu := force (n-1) (by omega) ll (by rwa [Nat.sub_add_cancel (by omega : 1≤ n)])
  rw [Nat.sub_add_cancel (by omega : 1≤ n)] at hu
  have hv := force n (by omega) lt r
  have rel : ((((n-1)*n:ℕ):ZMod p)-((n*(n+1):ℕ):ZMod p))^2 =
      2*((((n-1)*n:ℕ):ZMod p)+((n*(n+1):ℕ):ZMod p)) := by
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤ n)]
    push_cast
    ring
  obtain ⟨b,w⟩ := obstruction hp (by omega) ht he _ _ hu hv rel
  exact ⟨b,_,hu,w⟩


/-- Two explicit small cyclotomic obstructions. -/
def H1 : Prop :=
  ∀ p q e : ℕ, 1000<p → p.Prime → q.Prime → p-1=2*e*q → (e=8 ∨ e=16) →
    ∀ u : ZMod p, u^e= -1 → ∀ j<2*e, Odd j →
      (u-u^j)^2=2*(u+u^j) → p=2657 ∧ q=83

/-- Larger powers of two, with the size bound and the simultaneous equations. -/
def H2 : Prop :=
  ∀ p q e t : ℕ, 1000<p → p.Prime → q.Prime → 2<q → p-1=2*e*q →
    e=2^t → 32≤ e → p≤5^e →
    (∃ u : ZMod p, u^e= -1 ∧ ∃ j<2*e, Odd j ∧ (u-u^j)^2=2*(u+u^j)) →
    ∃ k : ℕ, 0<k ∧ k*(k+1)<p ∧ ((k*(k+1):ℕ):ZMod p)^((p-1)/2) ≠ 1 ∧
        ((k*(k+1):ℕ):ZMod p)^((p-1)/q) ≠ 1

/-- The odd prime appears at least twice in the group order. -/
def H3 : Prop :=
  ∀ p q : ℕ, 1000<p → p.Prime → q.Prime → 2<q → q^2 ∣ p-1 →
    (∀ r : ℕ, r.Prime → r ∣ p-1 → r=2 ∨ r=q) →
    ∃ k : ℕ, 0<k ∧ k*(k+1)<p ∧ ((k*(k+1):ℕ):ZMod p)^((p-1)/2) ≠ 1 ∧
        ((k*(k+1):ℕ):ZMod p)^((p-1)/q) ≠ 1

theorem main : H1 → H2 → H3 → OMA.R_oeis_a241492_R1_H2_R1.H1 := by
  intro small large repeated p q big hp hq q2 dq safe factors _
  dsimp only
  intro sep _
  by_cases sq : q^2 ∣ p-1
  · exact repeated p q big hp hq q2 sq factors
  obtain ⟨d,hd⟩ := dq
  have pos : 0<d := by
    by_contra! h
    rw [show d=0 by omega,mul_zero] at hd
    omega
  have pure := Nat.eq_prime_pow_of_unique_prime_dvd (p:=2) pos.ne' (by
    intro r hr div
    rcases factors r hr (hd.symm ▸ dvd_mul_of_dvd_right div q) with h|rfl
    · exact h
    · exfalso
      apply sq
      rw [hd,pow_two]
      exact mul_dvd_mul_left _ div)
  obtain ⟨a,ha⟩ : ∃ a : ℕ, d=2^a := ⟨_,pure⟩
  have a2 : 2≤ a := by
    by_contra! h
    interval_cases a
    · rw [ha,pow_zero,mul_one] at hd
      have ev := hp.even_sub_one (by omega); rw [hd] at ev; have := hq.even_iff.mp ev;omega
    · rw [ha,pow_one] at hd
      omega
  obtain ⟨t,ta⟩ : ∃ t, a=t+1 := ⟨a-1,by omega⟩
  let e := 2^t
  have he : Even e := by
    rw [even_iff_two_dvd]
    exact dvd_pow_self 2 (show t≠0 by omega)
  have form : p-1=2*e*q := by rw [hd,ha,ta,pow_succ',mul_comm q]
  obtain ⟨i,hi,lt,g,_⟩ := sep
  by_contra miss
  obtain ⟨bound,u,hu,j,hj,odd,rel⟩ :=
    shape big hp hq (show e=2^t from rfl) he form ⟨i,hi,lt,g⟩ miss
  by_cases le : 32≤ e
  · exact miss (large p q e t big hp hq q2 form rfl le bound ⟨u,hu,j,hj,odd,rel⟩)
  have t5 : t<5 := by
    by_contra! g5
    exact le (Nat.pow_le_pow_right (by decide : 0<2) g5)
  have e8 : e=8 ∨ e=16 := by
    dsimp [e] at *
    interval_cases t <;> norm_num at bound ⊢ <;> omega
  obtain ⟨rfl,rfl⟩ := small p q e big hp hq form e8 u hu j hj odd rel
  exact miss ⟨2,by decide,by decide,by decide +kernel,by decide +kernel⟩

end OMA.R_oeis_a241492_R1_H2_R1_H1_R1
