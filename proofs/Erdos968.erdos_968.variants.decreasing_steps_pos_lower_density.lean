import FormalConjectures.ErdosProblems.«968»
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Chebyshev

/-! Positive lower density of decreases of normalized primes.

A two-residue sieve limits how many successive prime gaps can lie in a short
interval. If the q2 of the normalized primes on a geometric q22 were
too small, most of its gaps would lie in just such an interval. Summing the
resulting q2 bound over a fixed number of blocks forces a positive
proportion of decreasing steps. -/

noncomputable section
open Finset Filter Asymptotics
namespace PairWindows

private def q20 (t p : ℕ) : Finset ℕ := {0, (p-t%p)%p}
private def q19 (t p : ℕ) := (q20 t p).card
private def q18 (t d : ℕ) := ∏ p ∈ d.primeFactors, q19 t p
private def q4 (t p r : ℕ) : ℝ := (q19 t p:ℝ)/p - (if r ∈ q20 t p then 1 else 0)
private def K (t d n : ℕ) : ℝ := ∏ p ∈ d.primeFactors, q4 t p (n%p)

private theorem q31 (t : ℕ) {p : ℕ} (hp : 0 < p) : q20 t p ⊆ range p := by
  intro r hr
  rcases mem_insert.mp hr with h|h
  · simpa [h] using hp
  · exact mem_range.mpr ((mem_singleton.mp h).trans_lt (Nat.mod_lt _ hp))

private theorem q30 (t : ℕ) {p : ℕ} (hp : p.Prime) (r : ℕ) : |q4 t p r| ≤ 1 := by
  have h : (q19 t p:ℝ)/(p:ℝ) ≤ 1 := (div_le_one (by exact_mod_cast hp.pos)).2 (by
    exact_mod_cast (card_le_card (q31 t hp.pos)).trans_eq (card_range p))
  unfold q4
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith [show (0:ℝ) ≤ (q19 t p:ℝ)/p by positivity]

private theorem q29 (t d n : ℕ) : |K t d n| ≤ 1 := by
  rw [K,abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) (fun p hp => q30 t (Nat.prime_of_mem_primeFactors hp) _)

private theorem q28 (t : ℕ) {d n : ℕ} (hd : Squarefree d) (hn : n.Prime)
    (hnt : (n+t).Prime) (hlt : d < n) : K t d n = (q18 t d:ℝ)/(d:ℝ) := by
  have no (p : ℕ) (hp : p ∈ d.primeFactors) : n%p ∉ q20 t p := by
    have pp := Nat.prime_of_mem_primeFactors hp
    have pl := (Nat.le_of_dvd (Nat.pos_of_ne_zero hd.ne_zero) (Nat.dvd_of_mem_primeFactors hp)).trans_lt hlt
    intro h
    rcases mem_insert.mp h with zero|other
    · have e := (Nat.prime_dvd_prime_iff_eq pp hn).mp (Nat.dvd_of_mod_eq_zero zero)
      omega
    · have e := mem_singleton.mp other
      have dvd : p ∣ n+t := by
        apply Nat.dvd_of_mod_eq_zero
        rw [Nat.add_mod,e]
        by_cases ht : t%p=0
        · simp [ht]
        · have r := Nat.mod_lt t pp.pos
          rw [Nat.mod_eq_of_lt (show p-t%p < p by omega),Nat.sub_add_cancel r.le,Nat.mod_self]
      have eq := (Nat.prime_dvd_prime_iff_eq pp hnt).mp dvd
      omega
  unfold K q18
  push_cast
  calc
    _ = ∏ p ∈ d.primeFactors, ((q19 t p:ℝ)/p) := by
      apply prod_congr rfl
      intro p hp
      simp [q4,no p hp]
    _ = _ := by
      rw [prod_div_distrib]
      congr 1
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]

private theorem q11 (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (start : ℕ)
    (g : ℕ → ℕ → ℝ) :
    ∑ i ∈ range (∏ p ∈ P, p), ∏ p ∈ P, g p ((start+i)%p) =
    ∏ p ∈ P, ∑ j ∈ range p, g p j := by
  classical
  let a (p : P) := p.val
  have hne (p : P) : a p ≠ 0 := (hp _ p.prop).ne_zero
  let (p : P) : NeZero (a p) := ⟨hne p⟩
  let m := ∏ p : P, a p
  have : NeZero m := ⟨prod_ne_zero_iff.mpr (fun p _ => hne p)⟩
  let e := ZMod.prodEquivPi a (fun i j hij => (Nat.coprime_primes (hp _ i.prop) (hp _ j.prop)).mpr
    (fun eq => hij (Subtype.ext eq)))
  let shift := Equiv.addLeft (start : ZMod m)
  let F (v : (p : P) → ZMod (a p)) := ∏ p, g p.val (v p).val
  have aux (q : ℕ) [NeZero q] (i : Fin q) : ZMod.finEquiv q i = (i.val : ZMod q) := by
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ q => apply Fin.ext; exact (Nat.mod_eq_of_lt i.isLt).symm
  have eqg (i : Fin m) : F (e (shift (ZMod.finEquiv m i))) = ∏ p ∈ P, g p ((start+i.val)%p) := by
    change (∏ p : P, g p.val ((e ((start:ZMod m)+ZMod.finEquiv m i)) p).val) = _
    rw [aux, ← Nat.cast_add]
    rw [map_natCast]
    change (∏ p : P, g p.val (((start+i.val:ℕ) : ZMod (a p)).val)) = _
    simp only [ZMod.val_natCast]
    exact prod_coe_sort P (fun p => g p ((start+i.val)%p))
  have hm : m = ∏ p ∈ P, p := prod_coe_sort P id
  rw [← hm,← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ i : Fin m, F (e (shift (ZMod.finEquiv m i))) := sum_congr rfl (fun i _ => (eqg i).symm)
    _ = ∑ v, F v := Equiv.sum_comp (((ZMod.finEquiv m).toEquiv.trans shift).trans e.toEquiv) F
    _ = ∏ p : P, ∑ j : ZMod (a p), g p.val j.val := (Fintype.prod_sum (fun (p : P) (j : ZMod (a p)) => g p.val j.val)).symm
    _ = ∏ p : P, ∑ j ∈ range p.val, g p.val j := by
      apply prod_congr rfl
      intro p _
      rw [← Fin.sum_univ_eq_sum_range]
      symm
      calc
        _ = ∑ i : Fin (a p), g p.val (ZMod.finEquiv (a p) i).val := by
          apply sum_congr rfl
          intro i _
          rw [aux,ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt]
        _ = _ := Equiv.sum_comp (ZMod.finEquiv (a p)).toEquiv (fun j => g p.val j.val)
    _ = _ := prod_coe_sort P (fun p => ∑ j ∈ range p, g p j)

private def q37 (t d p r : ℕ) : ℝ := if p ∈ d.primeFactors then q4 t p r else 1

private theorem K_extend (t : ℕ) {d : ℕ} {P : Finset ℕ} (h : d.primeFactors ⊆ P) (n : ℕ) :
    K t d n = ∏ p ∈ P, q37 t d p (n%p) := by
  calc
    _ = ∏ p ∈ d.primeFactors, q37 t d p (n%p) := by
      apply prod_congr rfl
      intro p hp
      simp [q37,hp]
    _ = _ := prod_subset h (by intro p _ hp; simp [q37,hp])

private theorem q36 (t : ℕ) {p : ℕ} (hp : 0 < p) (x : ℝ) :
    (∑ r ∈ range p, if r ∈ q20 t p then x else 0) = (q19 t p:ℝ)*x := by
  rw [← sum_filter]
  have eq : (range p).filter (· ∈ q20 t p) = q20 t p := by
    ext r
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun h => q31 t hp h)
  simp [eq,q19]

private theorem q38 (t : ℕ) {p : ℕ} (hp : 0 < p) :
    ∑ r ∈ range p, q4 t p r = 0 := by
  simp only [q4,sum_sub_distrib,q36 t hp,sum_const,card_range,nsmul_eq_mul]
  have h : (0:ℝ)<p := by exact_mod_cast hp
  field_simp
  ring

private theorem q39 (t : ℕ) {p : ℕ} (hp : 0 < p) :
    ∑ r ∈ range p, q4 t p r * q4 t p r ≤ (q19 t p:ℝ) := by
  let a := (q19 t p:ℝ)/p
  have e (r : ℕ) : q4 t p r * q4 t p r =
      a^2 + (if r ∈ q20 t p then 1-2*a else 0) := by
    unfold q4; dsimp [a]; split_ifs <;> ring
  simp_rw [e]
  rw [sum_add_distrib,q36 t hp]
  simp only [sum_const,card_range,nsmul_eq_mul]
  dsimp [a]
  have h : (0:ℝ)<p := by exact_mod_cast hp
  field_simp
  nlinarith [sq_nonneg (q19 t p:ℝ),mul_nonneg h.le (sq_nonneg (q19 t p:ℝ))]

private def q21 (d e : ℕ) := ∏ p ∈ d.primeFactors ∪ e.primeFactors, p

private theorem q17 {d e : ℕ} (hd : Squarefree d) (he : Squarefree e) :
    0 < q21 d e ∧ q21 d e ≤ d*e := by
  let P := d.primeFactors ∪ e.primeFactors
  have pp (p) (hp : p ∈ P) : p.Prime :=
    (mem_union.mp hp).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
  have h1 : 0 < q21 d e := prod_pos (fun p hp => (pp p hp).pos)
  have h2 : 0 < ∏ p ∈ d.primeFactors ∩ e.primeFactors, p :=
    prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors (mem_inter.mp hp).1).pos)
  refine ⟨h1, ?_⟩
  calc
    _ ≤ q21 d e * (∏ p ∈ d.primeFactors ∩ e.primeFactors, p) := Nat.le_mul_of_pos_right _ h2
    _ = d*e := by rw [q21,prod_union_inter,Nat.prod_primeFactors_of_squarefree hd,Nat.prod_primeFactors_of_squarefree he]

private theorem q22 (t : ℕ) {d e : ℕ} (hd : Squarefree d) (he : Squarefree e) (start : ℕ) :
    ∑ i ∈ range (q21 d e), K t d (start+i)*K t e (start+i) ≤
      if d=e then (q18 t d:ℝ) else 0 := by
  let P := d.primeFactors ∪ e.primeFactors
  have pp (p) (hp : p ∈ P) : p.Prime :=
    (mem_union.mp hp).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
  let g (p r : ℕ) := q37 t d p r * q37 t e p r
  have ec (n : ℕ) : K t d n*K t e n = ∏ p ∈ P, g p (n%p) := by
    rw [K_extend t (P := P) subset_union_left, K_extend t (d := e) (P := P) subset_union_right,
      ← prod_mul_distrib]
  simp_rw [ec]
  change ∑ i ∈ range (∏ p ∈ P, p), _ ≤ _
  rw [q11 P pp start g]
  by_cases eq : d=e
  · subst e
    rw [if_pos rfl]
    change _ ≤ ((∏ p ∈ d.primeFactors, q19 t p : ℕ):ℝ)
    push_cast
    dsimp [P]
    rw [union_idempotent]
    apply Finset.prod_le_prod
    · intro p _
      exact sum_nonneg fun i _ => mul_self_nonneg _
    · intro p hp
      simpa only [g,q37,if_pos hp] using q39 t (Nat.prime_of_mem_primeFactors hp).pos
  · rw [if_neg eq]
    apply le_of_eq
    apply prod_eq_zero_iff.mpr
    have neq : d.primeFactors ≠ e.primeFactors := by
      intro hp
      have := congrArg (fun x : Finset ℕ => ∏ p ∈ x, p) hp
      simp [Nat.prod_primeFactors_of_squarefree hd,Nat.prod_primeFactors_of_squarefree he] at this
      contradiction
    obtain ⟨p,hp⟩ := Finset.ext_iff.not.mp neq |> Classical.not_forall.mp
    by_cases hpd : p ∈ d.primeFactors
    · have hpe : p ∉ e.primeFactors := by tauto
      have hm : p ∈ P := mem_union_left _ hpd
      exact ⟨p,hm,by simpa only [g,q37,if_pos hpd,if_neg hpe,mul_one] using q38 t (pp p hm).pos⟩
    · have hpe : p ∈ e.primeFactors := by tauto
      have hm : p ∈ P := mem_union_right _ hpe
      exact ⟨p,hm,by simpa only [g,q37,if_neg hpd,if_pos hpe,one_mul] using q38 t (pp p hm).pos⟩
private theorem q13 (t : ℕ) {d e : ℕ} (hd : Squarefree d) (he : Squarefree e) (start h : ℕ) :
    ∑ i ∈ range h, K t d (start+i)*K t e (start+i) ≤
      (if d=e then (h:ℝ)*q18 t d/d else 0) + d*e := by
  let m := q21 d e
  have hm := (q17 hd he).1
  have hm0 : 0 < m := hm
  have hblocks (b : ℕ) :
      ∑ i ∈ range (b*m), K t d (start+i)*K t e (start+i) ≤ (b:ℝ)*(if d=e then (q18 t d:ℝ) else 0) := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.succ_mul,sum_range_add,Nat.cast_succ,add_mul,one_mul]
      apply add_le_add ih
      simpa [Nat.add_assoc] using q22 t hd he (start+b*m)
  have hrest (b r : ℕ) : ∑ i ∈ range r, K t d (start+(b+i))*K t e (start+(b+i)) ≤ r := by
    calc
      _ ≤ ∑ i ∈ range r, (1:ℝ) := sum_le_sum fun i _ =>
        (le_abs_self _).trans (by rw [abs_mul]; exact
          (mul_le_mul (q29 t d _) (q29 t e _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
      _ = _ := by simp
  have hx : h/m*m+h%m = h := Nat.div_add_mod' h m
  conv_lhs => rw [← hx,sum_range_add]
  have H := add_le_add (hblocks (h/m)) (hrest (h/m*m) (h%m))
  apply H.trans
  have hr : ((h%m:ℕ):ℝ) ≤ (d:ℝ)*e := by
    exact_mod_cast (Nat.mod_lt h hm0).le.trans (q17 hd he).2
  apply add_le_add _ hr
  by_cases eq : d=e
  · subst e
    have hdm : m=d := by simp [m,q21,Nat.prod_primeFactors_of_squarefree hd]
    simp only [if_true,hdm]
    rw [le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hd.ne_zero : (0:ℝ) < d)]
    have hd' : ((h/d:ℕ):ℝ)*d ≤ h := by exact_mod_cast Nat.div_mul_le_self h d
    nlinarith [mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg (q18 t d) : (0:ℝ) ≤ _)]
  · simp [eq]

private def q3 (Q : ℕ) : Finset ℕ := (Icc 1 Q).filter Squarefree
private def q23 (t Q : ℕ) : ℝ := ∑ d ∈ q3 Q, (q18 t d:ℝ)/(d:ℝ)
private def q24 (t Q n : ℕ) : ℝ := ∑ d ∈ q3 Q, K t d n

private theorem q25 (t start h Q : ℕ) :
    ∑ i ∈ range h, q24 t Q (start+i)^2 ≤ h*q23 t Q + (Q:ℝ)^4 := by
  let D := q3 Q
  have hd (d : ℕ) (h : d ∈ D) : d ≤ Q ∧ Squarefree d := by
    obtain ⟨h,h'⟩ := mem_filter.mp h
    exact ⟨(mem_Icc.mp h).2,h'⟩
  have hcard : D.card ≤ Q := (card_le_card (filter_subset _ _)).trans_eq
    (show (Icc 1 Q).card = Q by simp)
  have hsum (i : ℕ) : q24 t Q (start+i)^2 =
      ∑ d ∈ D, ∑ e ∈ D, K t d (start+i)*K t e (start+i) := by
    simp [q24,D,pow_two,mul_sum,mul_comm]
  simp_rw [hsum]
  rw [sum_comm]
  calc
    _ ≤ ∑ d ∈ D, ∑ e ∈ D, ((if d=e then (h:ℝ)*q18 t d/d else 0)+(Q:ℝ)^2) := by
      apply sum_le_sum
      intro d hD
      rw [sum_comm]
      apply sum_le_sum
      intro e hE
      apply (q13 t (hd d hD).2 (hd e hE).2 start h).trans
      apply add_le_add le_rfl
      exact_mod_cast (Nat.mul_le_mul (hd d hD).1 (hd e hE).1).trans_eq (pow_two Q).symm
    _ = h * q23 t Q + (D.card:ℝ)^2*Q^2 := by
      simp [sum_add_distrib, q23,← mul_sum,div_eq_mul_inv,D,mul_assoc,pow_two]
    _ ≤ _ := by
      apply add_le_add le_rfl
      calc
        _ ≤ (Q:ℝ)^2*Q^2 := by gcongr
        _ = _ := by ring


private def q26 (Q : ℕ) : ℝ := ∑ d ∈ q3 Q, 1/(d:ℝ)
private def q1 : ℝ := ∑' n : ℕ, 1/(n:ℝ)^2

private theorem q9 (Q : ℕ) : Real.log (Q+1 : ℕ) ≤ q1*q26 Q := by
  classical
  let I := Icc 1 Q
  let D := q3 Q
  choose a b eqn sf using Nat.sq_mul_squarefree
  let pair (n : ℕ) := (b n,a n)
  have hinj : Function.Injective pair := by
    intro n m h
    have eb : b n = b m := congrArg Prod.fst h
    have ea : a n = a m := congrArg Prod.snd h
    rw [←eqn n,eb,ea,eqn m]
  have sub : I.image pair ⊆ I ×ˢ D := by
    rintro u hu
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hu
    obtain ⟨hn1,hnQ⟩ := mem_Icc.mp hn
    have e := eqn n
    have ha : 0 < a n := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at e; omega
    have hb : 0 < b n := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at e; omega
    have ha' := Nat.le_mul_of_pos_left (a n) (pow_pos hb 2)
    have hb' := Nat.le_mul_of_pos_right (b n ^ 2) ha
    have hb2 : b n ≤ b n^2 := by nlinarith
    change (b n,a n) ∈ I ×ˢ D
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hb,by dsimp; omega⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨ha,by dsimp; omega⟩,sf n⟩⟩
  let wt (u : ℕ × ℕ) : ℝ := (1/(u.1:ℝ)^2)*(1/(u.2:ℝ))
  calc
    _ ≤ (harmonic Q : ℝ) := log_add_one_le_harmonic Q
    _ = ∑ n ∈ I, wt (pair n) := by
      simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
      apply sum_congr rfl
      intro n _
      have e := eqn n
      dsimp [wt,pair]
      conv_lhs => rw [←e]
      push_cast
      simp [one_div,mul_comm]
    _ = ∑ u ∈ I.image pair, wt u := (sum_image hinj.injOn).symm
    _ ≤ ∑ u ∈ I ×ˢ D, wt u := sum_le_sum_of_subset_of_nonneg sub
        (fun _ _ _ => by dsimp [wt]; positivity)
    _ = (∑ b ∈ I, 1/(b:ℝ)^2)*q26 Q := by
      rw [sum_product]
      simp [wt,D,q26,sum_mul,mul_sum]
      exact sum_comm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => by positivity)
      exact (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum I (fun _ _ => by positivity)

private def divMass (Q : ℕ) : ℝ := ∑ d ∈ q3 Q, (d.divisors.card:ℝ)/d

private theorem q5 (R : ℕ) :
    q26 R ^ 2 ≤ q1*divMass (R^2) := by
  classical
  let D := q3 R
  let E := q3 (R^2)
  let I := Icc 1 R
  let g (x : ℕ×ℕ) := x.1.gcd x.2
  let u (x : ℕ×ℕ) := x.1/g x
  let v (x : ℕ×ℕ) := x.2/g x
  let d (x : ℕ×ℕ) := u x*v x
  let T := I ×ˢ (E.sigma fun k : ℕ => k.divisors)
  let embed (x : ℕ×ℕ) : ℕ × (Σ _ : ℕ, ℕ) := (g x,⟨d x,u x⟩)
  let w (y : ℕ × (Σ _ : ℕ, ℕ)) : ℝ := (1/(y.1:ℝ)^2)*(1/(y.2.1:ℝ))
  have gu (x : ℕ×ℕ) : g x*u x = x.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have gv (x : ℕ×ℕ) : g x*v x = x.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have dataFor {a : ℕ} (ha : a ∈ D) : 0 < a ∧ a ≤ R ∧ Squarefree a := by
    have z := mem_filter.mp ha
    exact ⟨(mem_Icc.mp z.1).1,(mem_Icc.mp z.1).2,z.2⟩
  have up (x : ℕ×ℕ) (hx : x ∈ D ×ˢ D) : 0 < u x := by
    have a := (dataFor (mem_product.mp hx).1).1
    by_contra! hz
    have ee := gu x
    rw [show u x=0 by omega,mul_zero] at ee
    omega
  have map {x : ℕ×ℕ} (hx : x ∈ D ×ˢ D) : embed x ∈ T := by
    obtain ⟨ha,hb⟩ := mem_product.mp hx
    obtain ⟨ap,ar,asf⟩ := dataFor ha
    obtain ⟨bp,br,bsf⟩ := dataFor hb
    have gp : 0 < g x := Nat.gcd_pos_of_pos_left _ ap
    have ga := Nat.le_of_dvd ap (Nat.gcd_dvd_left x.1 x.2)
    have ua := Nat.div_le_self x.1 (g x)
    have vb := Nat.div_le_self x.2 (g x)
    have dsf : Squarefree (d x) := (Nat.squarefree_mul (Nat.coprime_div_gcd_div_gcd gp)).mpr
      ⟨asf.squarefree_of_dvd (dvd_of_mul_left_dvd (gu x).dvd),bsf.squarefree_of_dvd (dvd_of_mul_left_dvd (gv x).dvd)⟩
    have dr : d x ≤ R^2 := by rw [pow_two]; exact Nat.mul_le_mul (ua.trans ar) (vb.trans br)
    apply mem_product.mpr
    refine ⟨mem_Icc.mpr ⟨gp,ga.trans ar⟩,mem_sigma.mpr ⟨?_,?_⟩⟩
    · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero dsf.ne_zero,dr⟩,dsf⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,dsf.ne_zero⟩
  have inj : Set.InjOn embed ↑(D ×ˢ D) := by
    intro x hx y hy e
    have eg : g x = g y := congrArg Prod.fst e
    have ed : u x*v x = u y*v y := congrArg (fun z => z.2.1) e
    have eu : u x = u y := congrArg (fun z => z.2.2) e
    rw [←eu] at ed
    have ev := Nat.eq_of_mul_eq_mul_left (up x hx) ed
    exact Prod.ext (by rw [←gu x,←gu y,eg,eu]) (by rw [←gv x,←gv y,eg,ev])
  have sub : (D ×ˢ D).image embed ⊆ T := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact map hx
  have wh (x : ℕ×ℕ) : w (embed x) = (1/(x.1:ℝ))*(1/(x.2:ℝ)) := by
    have eq : g x^2*d x=x.1*x.2 := by rw [←gu x,←gv x]; dsimp [d]; ring
    dsimp [w,embed]
    simp only [one_div,←mul_inv_rev]
    congr 1
    exact_mod_cast (show d x*g x^2=x.2*x.1 by simpa [mul_comm] using eq)
  calc
    _ = ∑ x ∈ D ×ˢ D, w (embed x) := by
      simp_rw [wh]
      rw [sum_product,pow_two]
      dsimp [q26,D]
      simp only [sum_mul,mul_sum]
      exact sum_comm
    _ = ∑ y ∈ (D ×ˢ D).image embed, w y := (sum_image inj).symm
    _ ≤ ∑ y ∈ T, w y := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by dsimp [w]; positivity)
    _ = (∑ i ∈ I, 1/(i:ℝ)^2)*(∑ k ∈ E, (k.divisors.card:ℝ)/k) := by
      rw [sum_product,sum_mul]
      apply sum_congr rfl
      intro i _
      rw [sum_sigma,mul_sum]
      apply sum_congr rfl
      intro k _
      simp [w,div_eq_mul_inv]
      ring
    _ ≤ q1*divMass (R^2) := by
      apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => by positivity)
      exact (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum I (fun _ _ => by positivity)


private def q35 (t : ℕ) : ℝ := ∑ g ∈ t.divisors, (g.divisors.card:ℝ)/g

private theorem q27 {k t : ℕ} (hk : Squarefree k) (cop : k.Coprime t) :
    q18 t k = k.divisors.card := by
  rw [q18,Nat.card_divisors hk.ne_zero]
  apply prod_congr rfl
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  have pd := Nat.dvd_of_mem_primeFactors hp
  have npt : ¬ p ∣ t := by
    intro h
    exact pp.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd pd h)
  have z : t%p ≠ 0 := fun e => npt (Nat.dvd_of_mod_eq_zero e)
  have lt := Nat.mod_lt t pp.pos
  have r : (p-t%p)%p ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [Nat.factorization_eq_one_of_squarefree hk pp pd]
  simp [q19,q20,Ne.symm r]

private theorem q12 {t : ℕ} (ht : 0 < t) (Q : ℕ) :
    divMass Q ≤ q35 t * q23 t Q := by
  classical
  let D := q3 Q
  let pair (d : ℕ) := (d.gcd t,d/d.gcd t)
  let w (p : ℕ × ℕ) : ℝ := ((p.1.divisors.card:ℝ)/p.1)*((q18 t p.2:ℝ)/p.2)
  have ep (d : ℕ) : (pair d).1*(pair d).2=d := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have inj : Function.Injective pair := by
    intro d e h
    simpa only [ep] using congrArg (fun p : ℕ × ℕ => p.1*p.2) h
  have into {d : ℕ} (hd : d ∈ D) : pair d ∈ t.divisors ×ˢ D := by
    obtain ⟨hds,hs⟩ := mem_filter.mp hd
    have sk : Squarefree (pair d).2 := hs.squarefree_of_dvd (dvd_of_mul_left_dvd (ep d).dvd)
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,ht.ne'⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero sk.ne_zero,
        (Nat.div_le_self ..).trans (mem_Icc.mp hds).2⟩,sk⟩⟩
  have wh {d : ℕ} (hd : d ∈ D) : w (pair d)=(d.divisors.card:ℝ)/d := by
    have hs := (mem_filter.mp hd).2
    have sk := (mem_filter.mp (mem_product.mp (into hd)).2).2
    have cop : (pair d).1.Coprime (pair d).2 := Nat.coprime_of_squarefree_mul ((ep d).symm ▸ hs)
    have cnt : d.divisors.card = (pair d).1.divisors.card * (pair d).2.divisors.card := by
      simpa only [ep] using cop.card_divisors_mul
    dsimp only [w]
    rw [q27 sk (Nat.coprime_div_gcd_of_squarefree hs ht.ne'),div_mul_div_comm,cnt,Nat.cast_mul]
    congr 1
    exact_mod_cast ep d
  calc
    _ = ∑ p ∈ D.image pair, w p := by
      rw [sum_image inj.injOn]
      exact sum_congr rfl fun d hd => (wh hd).symm
    _ ≤ ∑ p ∈ t.divisors ×ˢ D, w p :=
      sum_le_sum_of_subset_of_nonneg (by rintro p hp; obtain ⟨d,hd,rfl⟩ := mem_image.mp hp; exact into hd)
        (fun p _ _ => by dsimp [w]; positivity)
    _ = _ := by
      rw [sum_product]
      simp [w,q35,q23,D,sum_mul,mul_sum]
      exact sum_comm


private theorem q14 (N : ℕ) (f : ℕ → ℕ → ℝ) (hf : ∀ a b, 0 ≤ f a b) :
    ∑ n ∈ Icc 1 N, ∑ a ∈ n.divisors, f a (n/a) ≤
    ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N/a), f a b := by
  classical
  let I := Icc 1 N
  let S := I.sigma fun n : ℕ => n.divisors
  let T := I.sigma fun a : ℕ => Icc 1 (N/a)
  let pair (z : Σ _ : ℕ, ℕ) : Σ _ : ℕ, ℕ := ⟨z.2,z.1/z.2⟩
  have recon {z : Σ _ : ℕ, ℕ} (hz : z ∈ S) : (pair z).1*(pair z).2=z.1 := by
    exact Nat.mul_div_cancel' (Nat.mem_divisors.mp (mem_sigma.mp hz).2).1
  have inj : Set.InjOn pair ↑S := by
    intro x hx y hy h
    have h₂ := congrArg Sigma.fst h
    have h₁ := congrArg (fun z : Σ _ : ℕ, ℕ => z.1*z.2) h
    change (pair x).1*(pair x).2=(pair y).1*(pair y).2 at h₁
    rw [recon hx, recon hy] at h₁
    cases x; cases y; simp_all [pair]
  have sub : S.image pair ⊆ T := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hxN,hxa⟩ := mem_sigma.mp hx
    obtain ⟨ha,hn⟩ := Nat.mem_divisors.mp hxa
    have a0 : 0 < x.2 := Nat.pos_of_mem_divisors hxa
    have aN := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ha
    have nN := (mem_Icc.mp hxN).2
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨a0,aN.trans nN⟩,
      mem_Icc.mpr ⟨Nat.div_pos aN a0,Nat.div_le_div_right nN⟩⟩
  calc
    _ = ∑ x ∈ S, f (pair x).1 (pair x).2 := by rw [sum_sigma]
    _ = ∑ z ∈ S.image pair, f z.1 z.2 := by rw [sum_image inj]
    _ ≤ ∑ z ∈ T, f z.1 z.2 := sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => hf ..)
    _ = _ := by rw [sum_sigma]



private def pairs (t start h : ℕ) : Finset ℕ :=
  (range h).filter fun i => (start+i).Prime ∧ (start+i+t).Prime

private theorem q8 {t R start h : ℕ} (ht : 0 < t) (hR : 1 ≤ R)
    (hr : R^2 < start) (hh : (R^2)^4 ≤ h) :
    ((pairs t start h).card:ℝ) * Real.log (R+1:ℕ)^2 ≤
      (2*q1^3)*(h:ℝ)*q35 t := by
  classical
  let M := q23 t (R^2)
  let P := pairs t start h
  have hQ : 1 ≤ R^2 := Nat.one_le_pow _ _ hR
  have h1 : 1 ≤ M := by
    have hm : 1 ∈ q3 (R^2) := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hQ⟩,by simp⟩
    have eq : (q18 t 1:ℝ)/(1:ℝ)=1 := by simp [q18]
    rw [←eq]
    simpa only [Nat.cast_one,M,q23] using single_le_sum (f:=fun d : ℕ => (q18 t d:ℝ)/(d:ℝ)) (fun d _ => by positivity) hm
  have cap : (P.card:ℝ)*M^2 ≤ h*M+((R^2:ℕ):ℝ)^4 := by
    calc
      _ = ∑ i ∈ P, q24 t (R^2) (start+i)^2 := by
        have same (i : ℕ) (hi : i ∈ P) : q24 t (R^2) (start+i) = M := by
          obtain ⟨_,hn,hn'⟩ := mem_filter.mp hi
          apply sum_congr rfl
          intro d hd
          obtain ⟨hb,hsf⟩ := mem_filter.mp hd
          exact q28 t hsf hn hn' ((mem_Icc.mp hb).2.trans_lt (by omega))
        rw [sum_congr rfl (fun i hi => congrArg (·^2) (same i hi))]
        simp
      _ ≤ ∑ i ∈ range h, q24 t (R^2) (start+i)^2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := q25 t start h _
  have cp : (P.card:ℝ)*M ≤ 2*h := by
    apply (le_of_mul_le_mul_right _ (by linarith : 0 < M))
    have hh' : ((R^2:ℕ):ℝ)^4 ≤ h := by exact_mod_cast hh
    nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg h : (0:ℝ) ≤ _)]
  have hZ : 0 ≤ q1 := tsum_nonneg fun _ => by positivity
  have hlog : 0 ≤ Real.log (R+1:ℕ) := Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 R)
  have hlog2 : Real.log (R+1:ℕ)^2 ≤ q1^3*(q35 t*M) := by
    calc
      _ ≤ (q1 * q26 R)^2 := by nlinarith only [sq_le_sq' (by linarith [q9 R]) (q9 R)]
      _ = q1^2*q26 R^2 := mul_pow .. 
      _ ≤ q1^2*(q1*divMass (R^2)) := by gcongr; exact q5 R
      _ ≤ q1^2*(q1*(q35 t*M)) := by gcongr; exact q12 ht _
      _ = _ := by ring
  have hL : 0 ≤ q35 t := sum_nonneg fun _ _ => by positivity
  calc
    _ ≤ P.card*(q1^3*(q35 t*M)) := by gcongr
    _ = (q1^3*q35 t)*(P.card*M) := by ring
    _ ≤ (q1^3*q35 t)*(2*h) := by gcongr
    _ = _ := by ring


private def Y (k : ℕ) : ℕ := (2^k)^16


private theorem logY (k : ℕ) : Real.log (Y k:ℝ)=16*k*Real.log 2 := by
  simp [Y,Real.log_pow]
  ring

private theorem Y_big : Tendsto Y atTop atTop := by
  have h : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide)
  apply tendsto_atTop_mono (f:=fun k : ℕ => 2^k) _ h
  intro k
  exact Nat.le_self_pow (by decide) _

private theorem logtwo : (1/2:ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  constructor
  · convert Real.one_sub_inv_le_log_of_pos (x:=(2:ℝ)) (by norm_num) using 1
    norm_num
  · convert Real.log_le_sub_one_of_pos (x:=(2:ℝ)) (by norm_num) using 1
    norm_num



private theorem many_primes : ∀ᶠ x : ℝ in atTop,
    x*Real.log 2/4 ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ)*Real.log x := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [Real.isLittleO_log_id_atTop.bound (show 0 < Real.log 2/4 by positivity),
    eventually_ge_atTop (8:ℝ)] with x hx h8
  have xp : 0 < x := by linarith
  have logx := Real.log_nonneg (by linarith : (1:ℝ) ≤ x)
  simp only [Real.norm_eq_abs,id_eq,abs_of_nonneg logx,abs_of_pos xp] at hx
  have hlog : Real.log (x+2) ≤ Real.log 2 + Real.log x := by
    rw [← Real.log_mul (by norm_num) xp.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have H := (div_le_iff₀ (Real.log_pos (by linarith : 1 < x))).mp
    (Chebyshev.pi_ge' (by linarith : 1 < x))
  nlinarith [mul_nonneg (sub_nonneg.mpr h8) hl.le]



set_option maxHeartbeats 800000 in
private theorem loss_two (H : ℕ) :
    ∑ s ∈ Icc 1 H, (s.divisors.card:ℝ)/(s:ℝ)^2 ≤ q1^2 := by
  let I := Icc 1 H
  have zbound (s : Finset ℕ) : ∑ a ∈ s, 1/(a:ℝ)^2 ≤ q1 :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum s (fun _ _ => by positivity)
  have hZ : 0 ≤ q1 := tsum_nonneg fun _ => by positivity
  calc
    _ = ∑ s ∈ I, ∑ a ∈ s.divisors, (1/(a:ℝ)^2)*(1/((s/a:ℕ):ℝ)^2) := by
      apply sum_congr rfl
      intro s hs
      have h (a : ℕ) (ha : a ∈ s.divisors) : (1/(a:ℝ)^2)*(1/((s/a:ℕ):ℝ)^2) = 1/(s:ℝ)^2 := by
        have e : (a:ℝ)*((s/a:ℕ):ℝ) = (s:ℝ) := by exact_mod_cast Nat.mul_div_cancel' (Nat.mem_divisors.mp ha).1
        rw [div_mul_div_comm,one_mul,←mul_pow,e]
      rw [sum_congr rfl h]
      simp [div_eq_mul_inv]
    _ ≤ ∑ a ∈ I, ∑ b ∈ Icc 1 (H/a), (1/(a:ℝ)^2)*(1/(b:ℝ)^2) :=
      q14 H (fun a b => (1/(a:ℝ)^2)*(1/(b:ℝ)^2)) (fun _ _ => by positivity)
    _ ≤ ∑ a ∈ I, (1/(a:ℝ)^2)*q1 := by
      apply sum_le_sum
      intro a _
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (zbound _) (by positivity)
    _ ≤ _ := by rw [←sum_mul,pow_two]; exact mul_le_mul_of_nonneg_right (zbound I) hZ

set_option maxHeartbeats 800000 in
private theorem loss_one (H : ℕ) :
    ∑ s ∈ Icc 1 H, (s.divisors.card:ℝ)/(s:ℝ) ≤ (1+Real.log H)^2 := by
  classical
  let I := Icc 1 H
  have hsum : ∑ a ∈ I, (a:ℝ)⁻¹ ≤ 1+Real.log H := by
    simpa only [I,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log H
  have hn : 0 ≤ ∑ a ∈ I, (a:ℝ)⁻¹ := sum_nonneg fun _ _ => by positivity
  calc
    _ = ∑ s ∈ I, ∑ a ∈ s.divisors, (a:ℝ)⁻¹*((s/a:ℕ):ℝ)⁻¹ := by
      apply sum_congr rfl
      intro s _
      have h (a : ℕ) (ha : a ∈ s.divisors) : (a:ℝ)⁻¹*((s/a:ℕ):ℝ)⁻¹ = (s:ℝ)⁻¹ := by
        rw [← mul_inv]
        congr 1
        exact_mod_cast Nat.mul_div_cancel' (Nat.mem_divisors.mp ha).1
      rw [sum_congr rfl h]
      simp [div_eq_mul_inv]
    _ ≤ ∑ a ∈ I, ∑ b ∈ Icc 1 (H/a), (a:ℝ)⁻¹*(b:ℝ)⁻¹ :=
      q14 H (fun a b => (a:ℝ)⁻¹*(b:ℝ)⁻¹) (fun _ _ => by positivity)
    _ ≤ ∑ a ∈ I, (a:ℝ)⁻¹*∑ b ∈ I, (b:ℝ)⁻¹ := by
      apply sum_le_sum
      intro a _
      rw [←mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.div_le_self ..)) (fun _ _ _ => by positivity)
    _ ≤ _ := by rw [←sum_mul,←sq]; exact pow_le_pow_left₀ hn hsum 2

private theorem multiples_window (a w s : ℕ) (hs : 0<s) :
    (((Ioc a (a+w)).filter (s ∣ ·)).card:ℝ) ≤ (w:ℝ)/s+1 := by
  classical
  let F (v : ℕ) := (Ioc 0 v).filter (s ∣ ·)
  let S := (Ioc a (a+w)).filter (s ∣ ·)
  have join : F a ∪ S = F (a+w) := by ext t; simp [F,S]; omega
  have dis : Disjoint (F a) S := by
    apply disjoint_left.mpr
    intro x hx hy
    have h := (mem_Ioc.mp (mem_filter.mp hx).1).2
    have h' := (mem_Ioc.mp (mem_filter.mp hy).1).1
    omega
  have he := card_union_of_disjoint dis
  rw [join] at he
  dsimp [F] at he
  simp only [Nat.Ioc_filter_dvd_card_eq_div] at he
  have hu := Nat.div_mul_le_self (a+w) s
  have hl := Nat.mod_add_div a s
  rw [Nat.mul_comm s (a/s)] at hl
  have hm := Nat.mod_lt a hs
  have hnat : S.card*s ≤ w+s := by
    rw [he,Nat.add_mul] at hu
    omega
  have hreal : (S.card:ℝ)*s ≤ w+s := by exact_mod_cast hnat
  change (S.card:ℝ) ≤ _
  have hsp : (0:ℝ)<s := by exact_mod_cast hs
  calc
    _ ≤ ((w:ℝ)+s)/s := (le_div_iff₀ hsp).2 hreal
    _ = _ := by field_simp

private theorem q15 (a w : ℕ) : ∑ t ∈ Ioc a (a+w), q35 t ≤
    w*q1^2 + (1+Real.log (a+w:ℕ))^2 := by
  classical
  let I := Icc 1 (a+w)
  let J := Ioc a (a+w)
  let f (s : ℕ) : ℝ := (s.divisors.card:ℝ)/s
  have eq (t : ℕ) (ht : t∈J) : I.filter (· ∣ t)=t.divisors := by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp ht
    ext s
    simp only [I,mem_filter,mem_Icc,Nat.mem_divisors]
    constructor
    · rintro ⟨_,hd⟩; exact ⟨hd,by omega⟩
    · rintro ⟨hd,_⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega),(Nat.le_of_dvd (by omega) hd).trans hu⟩,hd⟩
  have row (t : ℕ) (ht : t∈J) :
      q35 t = ∑ s ∈ I, if s∣t then f s else 0 := by rw [←sum_filter,eq t ht]; rfl
  calc
    _ = ∑ t ∈ J, ∑ s ∈ I, if s∣t then f s else 0 := sum_congr rfl row
    _ = ∑ s ∈ I, ∑ t ∈ J, if s∣t then f s else 0 := sum_comm
    _ ≤ ∑ s ∈ I, ((w:ℝ)/s+1)*f s := by
      apply sum_le_sum
      intro s hs
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (multiples_window a w s (mem_Icc.mp hs).1) (by dsimp [f]; positivity)
    _ = (w:ℝ)*(∑ s ∈ I, (s.divisors.card:ℝ)/(s:ℝ)^2) + ∑ s ∈ I, f s := by
      rw [mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro s _
      dsimp [f]; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (loss_two _) (by positivity)) (loss_one _)


private def X (k : ℕ) : ℕ := 134217728*k*Y k

private theorem y_pos (k : ℕ) : 0 < Y k := by unfold Y; positivity

private theorem y_step (k : ℕ) : Y (k+1) = 65536*Y k := by
  unfold Y; rw [pow_succ 2 k,mul_pow]; ring

private theorem prime_upper : ∀ᶠ k : ℕ in atTop, ∀ i ≤ 65536*Y k, Nat.nth Nat.Prime i ≤ X k := by
  have yk (k : ℕ) : k ≤ Y k := (Nat.lt_two_pow_self.le.trans (Nat.le_self_pow (by decide : 16≠0) _))
  have xge (k : ℕ) (hk : 1≤k) : Y k ≤ X k := by unfold X; nlinarith [y_pos k]
  have xt : Tendsto X atTop atTop := tendsto_atTop_mono' atTop
    ((eventually_ge_atTop 1).mono fun k hk => xge k hk) Y_big
  have tx : Tendsto (fun k : ℕ => (X k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp xt
  filter_upwards [tx.eventually many_primes,Y_big.eventually_ge_atTop 134217728,eventually_ge_atTop 1] with k hm hy hk i hi
  rw [Nat.floor_natCast] at hm
  have xcube : X k ≤ Y k ^ 3 := by
    unfold X; rw [pow_succ,pow_two]; gcongr; exact yk k
  have y : (0:ℝ)<Y k := by exact_mod_cast y_pos k
  have kr : (0:ℝ)<k := by exact_mod_cast hk
  have x : (0:ℝ)<X k := by exact_mod_cast (y_pos k).trans_le (xge k hk)
  have hlog := Real.log_le_log x (show (X k:ℝ) ≤ (Y k:ℝ)^3 by exact_mod_cast xcube)
  rw [Real.log_pow,logY] at hlog
  norm_num at hlog
  have hlu : Real.log (X k:ℝ) ≤ 48*k := by nlinarith [mul_le_mul_of_nonneg_left logtwo.2 kr.le]
  have hcount : 65536*Y k < (X k).primeCounting := by
    by_contra! hc
    have hcr : ((X k).primeCounting:ℝ) ≤ 65536*(Y k:ℝ) := by exact_mod_cast hc
    have hxp : (X k:ℝ)=134217728*(k:ℝ)*(Y k:ℝ) := by simp [X]
    have lo := mul_le_mul_of_nonneg_left logtwo.1 x.le
    have up := mul_le_mul_of_nonneg_left hlu (Nat.cast_nonneg (X k).primeCounting (α:=ℝ))
    have mid := mul_le_mul_of_nonneg_right hcr (show (0:ℝ)≤48*k by positivity)
    have chain := hm.trans (up.trans mid)
    rw [hxp] at lo chain
    nlinarith only [lo,chain,mul_pos kr y]
  exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count (hi.trans_lt hcount))

private def q34 (i : ℕ) : ℝ := Erdos968.u (i+1)-Erdos968.u i
private def gap (i : ℕ) : ℕ := Nat.nth Nat.Prime (i+1) - Nat.nth Nat.Prime i
private def q2 (a b : ℕ) : ℝ := ∑ i ∈ Ico a b, |q34 i|

private theorem gap_eq (i : ℕ) : (gap i:ℝ)=Erdos968.u i + (i+2)*q34 i := by
  have h := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Nat.lt_succ_self i)
  unfold gap q34 Erdos968.u
  rw [Nat.cast_sub h.le]
  push_cast
  field_simp
  ring

private theorem u_nonneg (i : ℕ) : 0 ≤ Erdos968.u i := by unfold Erdos968.u; positivity

private theorem u_bound {k i : ℕ} (hi : Y k ≤ i) (hp : Nat.nth Nat.Prime i ≤ X k) :
    Erdos968.u i ≤ 134217728*(k:ℝ) := by
  unfold Erdos968.u
  apply (div_le_iff₀ (by positivity)).2
  have h : (Nat.nth Nat.Prime i:ℝ) ≤ 134217728*(k:ℝ)*Y k := by exact_mod_cast hp
  have hy : (Y k:ℝ) ≤ i+1 := by exact_mod_cast (show Y k ≤ i+1 by omega)
  exact h.trans (mul_le_mul_of_nonneg_left hy (by positivity))

private theorem step_sum {a b : ℕ} (h : a≤b) : ∑ i ∈ Ico a b, q34 i = Erdos968.u b-Erdos968.u a := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hb ih => rw [sum_Ico_succ_top hb,ih,q34]; ring

private theorem drift {a i b : ℕ} (ha : a ≤ i) (hb : i ≤ b) :
    |Erdos968.u i-Erdos968.u a| ≤ q2 a b := by
  rw [←step_sum ha]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum_of_subset_of_nonneg
    (Ico_subset_Ico_right hb) (fun _ _ _ => abs_nonneg _))


private theorem small_error (B q : ℝ) (hB : 0<B) (hq : 0<q) :
    ∀ᶠ k : ℕ in atTop, ∀ t : ℕ, 1≤t → (t:ℝ)≤B*k → (1+Real.log t)^2 ≤ q*k := by
  have tend : Tendsto (fun k : ℕ => B*(k:ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hB tendsto_natCast_atTop_atTop
  have dl := (Real.isLittleO_pow_log_id_atTop (n:=2)).bound (show 0<q/(4*B) by positivity)
  filter_upwards [tend.eventually dl,tend.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1),
    eventually_ge_atTop 1] with k he hlarge hk t ht hb
  have k0 : (0:ℝ)<k := by exact_mod_cast hk
  have l0 : 0≤Real.log t := Real.log_nonneg (by exact_mod_cast ht)
  have l1 : Real.log t ≤ Real.log (B*k) := Real.log_le_log (by positivity) hb
  simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (Real.log (B*k))),id_eq,abs_of_pos (mul_pos hB k0)] at he
  have e : q/(4*B)*(B*k)=q*k/4 := by field_simp
  rw [e] at he
  nlinarith only [he,pow_le_pow_left₀ (by linarith : 0 ≤ 1+Real.log t)
    (by linarith : 1+Real.log t ≤ 2*Real.log (B*k)) 2]

private noncomputable def q16 (M : ℕ) (v : ℝ) : Finset ℕ := by
  classical exact (Ico M (2*M)).filter fun i => |q34 i| *M ≤ 2*v

private theorem many_small {M : ℕ} {v : ℝ} (hm : 0<M) (hv : 0<v)
    (h : q2 M (2*M) < v) : (M:ℝ) ≤ 2*(q16 M v).card := by
  classical
  let I := Ico M (2*M)
  let S := q16 M v
  let T := I \ S
  have sub : S⊆I := filter_subset ..
  have ht (i : ℕ) (hi : i∈T) : 2*v ≤ |q34 i| *M := by
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact le_of_lt (lt_of_not_ge fun he => hn (mem_filter.mpr ⟨hi,he⟩))
  have he : (T.card:ℝ)*(2*v) ≤ q2 M (2*M)*M := by
    calc
      _ = ∑ _i ∈ T, 2*v := by simp
      _ ≤ ∑ i ∈ T, |q34 i| *M := sum_le_sum ht
      _ ≤ _ := by
        rw [←sum_mul]
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => abs_nonneg _)
  have c : T.card+S.card=M := (card_sdiff_add_card_eq_card sub).trans (by simp [I]; omega)
  have cr : (T.card:ℝ)+S.card=M := by exact_mod_cast c
  have cm := mul_lt_mul_of_pos_right h (show (0:ℝ)<M by exact_mod_cast hm)
  have ct : 2*(T.card:ℝ)<M := (mul_lt_mul_iff_left₀ hv).mp (by nlinarith only [he,cm])
  change (M:ℝ) ≤ 2*(S.card:ℝ)
  linarith

private theorem gap_window {M : ℕ} {v : ℝ} (_hm : 0<M) (hv : 0<v)
    (h : q2 M (2*M) < v) {i : ℕ} (hi : i∈q16 M v) :
    ⌊Erdos968.u M-8*v⌋₊ < gap i ∧ gap i ≤ ⌊Erdos968.u M+8*v⌋₊+1 := by
  classical
  obtain ⟨hx,hd⟩ := mem_filter.mp hi
  obtain ⟨hl,hu⟩ := mem_Ico.mp hx
  have near := (drift hl hu.le).trans_lt h
  have ir : (i:ℝ)+2 ≤ 3*(M:ℝ) := by exact_mod_cast (show i+2≤3*M by omega)
  have diff : |(i+2:ℝ)*q34 i| ≤ 6*v := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤(i:ℝ)+2)]
    nlinarith only [hd,mul_le_mul_of_nonneg_right ir (abs_nonneg (q34 i))]
  have g0 : 0<gap i := Nat.sub_pos_of_lt ((Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Nat.lt_succ_self i))
  obtain ⟨l,r⟩ := abs_lt.mp near
  obtain ⟨sl,sr⟩ := abs_le.mp diff
  constructor
  · apply (Nat.floor_lt' g0.ne').2
    rw [gap_eq]; linarith
  · apply Nat.le_succ_of_le
    apply Nat.le_floor
    rw [gap_eq]; linarith

private theorem q7 {k a w : ℕ} (S : Finset ℕ)
    (hs : ∀ i∈S, Y k ≤ i ∧ Nat.nth Nat.Prime i ≤ X k ∧ gap i ∈ Ioc a (a+w))
    (hk : 1≤k) :
    (S.card:ℝ)*(k:ℝ)^2 ≤ 8*q1^3*(X k)*(w*q1^2+(1+Real.log (a+w:ℕ))^2) := by
  classical
  let R : ℕ := 2^k
  let M := Y k
  let H := X k
  let G := Ioc a (a+w)
  let P := G.sigma (fun t => pairs t M H)
  let tag (i : ℕ) : Σ _ : ℕ, ℕ := ⟨gap i,Nat.nth Nat.Prime i-M⟩
  have inj : Set.InjOn tag ↑S := by
    intro i hi j hj he
    have h := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) he
    have hi' := (hs i hi).1.trans ((Nat.le_add_right i 2).trans (Nat.add_two_le_nth_prime i))
    have hj' := (hs j hj).1.trans ((Nat.le_add_right j 2).trans (Nat.add_two_le_nth_prime j))
    change Nat.nth Nat.Prime i-Y k=Nat.nth Nat.Prime j-Y k at h
    have eq : Nat.nth Nat.Prime i = Nat.nth Nat.Prime j := by omega
    exact (Nat.nth_strictMono (p:=Nat.Prime) Nat.infinite_setOfPred_prime).injective eq
  have sub : S.image tag ⊆ P := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨hM,hH,hG⟩ := hs i hi
    have mp := hM.trans ((Nat.le_add_right i 2).trans (Nat.add_two_le_nth_prime i))
    have hh : Nat.nth Nat.Prime i-M<H := by
      dsimp [M,H]; have hy := y_pos k; omega
    have pn (n : ℕ) : (Nat.nth Nat.Prime n).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
    have succ := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Nat.lt_succ_self i)
    refine mem_sigma.mpr ⟨hG,mem_filter.mpr ⟨mem_range.mpr hh,?_,?_⟩⟩
    · simpa only [tag,M,Nat.add_sub_of_le mp] using pn i
    · simpa only [tag,M,gap,Nat.add_sub_of_le mp,Nat.add_sub_of_le succ.le] using pn (i+1)
  have cardn : S.card ≤ ∑ t ∈ G, (pairs t M H).card := by
    rw [←card_sigma,←card_image_of_injOn inj]; exact card_le_card sub
  have cardr : (S.card:ℝ) ≤ ∑ t ∈ G, ((pairs t M H).card:ℝ) := by exact_mod_cast cardn
  have r1 : 1<R := one_lt_pow₀ (by decide) (by omega : k≠0)
  have corners : R^2 < M ∧ (R^2)^4 ≤ H := by
    have e : (R^2)^4=R^8 := (pow_mul ..).symm
    have mh : M≤H := by dsimp [H,X,M]; nlinarith [y_pos k]
    exact ⟨pow_lt_pow_right₀ r1 (by decide : 2<16), e ▸ (pow_le_pow_right₀ r1.le (by decide : 8≤16)).trans mh⟩
  have lr : (k:ℝ)/2 ≤ Real.log (R+1:ℕ) := by
    have e : Real.log (R:ℝ) = k*Real.log 2 := by simp [R,Real.log_pow]
    have h := Real.log_le_log (by positivity : 0<(R:ℝ)) (by exact_mod_cast Nat.le_add_right R 1 : (R:ℝ) ≤ (R+1:ℕ))
    rw [e] at h
    nlinarith only [h,mul_le_mul_of_nonneg_left logtwo.1 (Nat.cast_nonneg k (α:=ℝ))]
  have z : 0≤q1 := tsum_nonneg (fun _ => by positivity)
  have each (t : ℕ) (ht : t∈G) : ((pairs t M H).card:ℝ)* (k:ℝ)^2 ≤ 8*q1^3*(X k)*q35 t := by
    have f := q8 (t:=t) (R:=R) (start:=M) (h:=H) (by have l := (mem_Ioc.mp ht).1; omega) r1.le corners.1 corners.2
    change _ ≤ _*(X k:ℝ)*_ at f
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) lr 2) (Nat.cast_nonneg (pairs t M H).card (α:=ℝ))
    nlinarith only [h,f]
  calc
    _ ≤ (∑ t ∈ G, ((pairs t M H).card:ℝ))*(k:ℝ)^2 := mul_le_mul_of_nonneg_right cardr (sq_nonneg _)
    _ ≤ ∑ t ∈ G, 8*q1^3*(X k)*q35 t := by rw [sum_mul]; exact sum_le_sum each
    _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left (q15 a w) (by positivity)


private theorem q6 : ∃ δ : ℝ, 0<δ ∧ ∀ᶠ k : ℕ in atTop,
    δ*k ≤ q2 (Y k) (2*Y k) := by
  let D := 1+8*q1^3*134217728
  let W := 1+q1^2
  let δ := 1/(1000*D*W)
  have z : (0:ℝ)≤q1 := tsum_nonneg (fun _ => by positivity)
  have d1 : (1:ℝ)≤D := by exact le_add_of_nonneg_right (by positivity)
  have w1 : (1:ℝ)≤W := by exact le_add_of_nonneg_right (sq_nonneg _)
  have dp : 0<D := by linarith
  have wp : 0<W := by linarith
  have small : 0<δ := by dsimp [δ]; positivity
  have ds : δ≤1 := by
    apply (div_le_iff₀ (by positivity : 0<1000*D*W)).2
    nlinarith only [d1,w1,mul_nonneg (sub_nonneg.mpr d1) (sub_nonneg.mpr w1)]
  have kt : Tendsto (fun k : ℕ => δ*(k:ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop small tendsto_natCast_atTop_atTop
  refine ⟨δ,small,?_⟩
  filter_upwards [prime_upper,kt.eventually_ge_atTop 1,eventually_ge_atTop 1,
    small_error 134217739 δ (by norm_num) small] with k hp hv hk he
  by_contra! h
  let M := Y k
  let v := δ*(k:ℝ)
  let u := Erdos968.u M
  let S := q16 M v
  let a := ⌊u-8*v⌋₊
  let b := ⌊u+8*v⌋₊+1
  let w := b-a
  have mp : 0<M := y_pos k
  have kr : (0:ℝ)<k := by exact_mod_cast hk
  have vp : 0<v := mul_pos small kr
  have un : 0≤u := u_nonneg _
  have ub : u≤134217728*(k:ℝ) := u_bound le_rfl (hp M (by dsimp [M]; omega))
  have ab : a≤b := Nat.le_succ_of_le (Nat.floor_mono (by linarith : u-8*v≤u+8*v))
  have aw : a+w=b := Nat.add_sub_of_le ab
  have bl : (b:ℝ)≤u+8*v+1 := by dsimp [b]; push_cast; linarith [Nat.floor_le (by linarith : 0≤u+8*v)]
  have bound : (b:ℝ)≤134217739*k := by
    have s := mul_le_mul_of_nonneg_right ds kr.le
    dsimp [v] at bl; have kk : (1:ℝ)≤k := by exact_mod_cast hk
    linarith
  have err : (1+Real.log (a+w:ℕ))^2 ≤ v := by rw [aw]; exact he b (by dsimp [b]; omega) bound
  have width : (w:ℝ)≤18*v := by
    have lower := Nat.lt_floor_add_one (u-8*v)
    change _ < (a:ℝ)+1 at lower
    have wb : (a:ℝ)+w=b := by exact_mod_cast aw
    change 1≤v at hv
    linarith
  have q23 : w*q1^2+(1+Real.log (a+w:ℕ))^2 ≤ 19*W*v := by
    have l := mul_le_mul_of_nonneg_right width (sq_nonneg q1)
    dsimp [W]
    nlinarith only [l,err,vp,sq_nonneg q1,mul_nonneg vp.le (sq_nonneg q1)]
  have count := many_small mp vp h
  change (M:ℝ) ≤ 2*(S.card:ℝ) at count
  have freq := q7 (k:=k) (a:=a) (w:=w) S (by
    intro i hi
    obtain ⟨hmi,hiM⟩ := mem_Ico.mp (mem_filter.mp hi).1
    refine ⟨hmi,hp i (by change i<2*Y k at hiM; omega),?_⟩
    rw [aw]
    exact mem_Ioc.mpr (gap_window mp vp h hi)) hk
  have f : (8*q1^3*(X k):ℝ) ≤ D*(k:ℝ)*M := by
    have x : (X k:ℝ) = 134217728*(k:ℝ)*M := by simp [X,M]
    rw [x]; dsimp [D]
    nlinarith only [mul_nonneg kr.le (Nat.cast_nonneg M (α:=ℝ))]
  have frac : D*(k:ℝ)*M*(19*W*v) = (19/1000:ℝ)*M*(k:ℝ)^2 := by
    dsimp [v,δ]; field_simp
  have cap : (S.card:ℝ)*(k:ℝ)^2 ≤ (19/1000:ℝ)*M*(k:ℝ)^2 := by
    rw [←frac]
    exact freq.trans (mul_le_mul f q23 (by positivity) (by positivity))
  have lo := mul_le_mul_of_nonneg_right count (sq_nonneg (k:ℝ))
  have m0 : (0:ℝ)<M := by exact_mod_cast mp
  nlinarith only [lo,cap,mul_pos m0 (sq_pos_of_pos kr)]


private theorem y_pow (k : ℕ) : Y k=65536^k := by
  induction k with
  | zero => simp [Y]
  | succ k ih => rw [y_step,ih,pow_succ,mul_comm]

private theorem y_mono : Monotone Y := by
  intro i j h; rw [y_pow,y_pow]; exact Nat.pow_le_pow_right (by decide) h

private theorem var_span {δ : ℝ} (hd : 0≤δ) {k : ℕ}
    (h : ∀ j≥k, δ*j ≤ q2 (Y j) (2*Y j)) (L : ℕ) :
    L*(δ*k) ≤ q2 (Y k) (Y (k+L)) := by
  induction L with
  | zero => simp [q2]
  | succ L ih =>
    have hj := h (k+L) (by omega)
    have hz : 2*Y (k+L) ≤ Y (k+L+1) := by rw [y_step]; omega
    have hpart : q2 (Y (k+L)) (2*Y (k+L)) ≤ q2 (Y (k+L)) (Y (k+L+1)) :=
      sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right hz) (fun _ _ _ => abs_nonneg _)
    have whole : q2 (Y k) (Y (k+L)) + q2 (Y (k+L)) (Y (k+L+1)) =
        q2 (Y k) (Y (k+L+1)) := sum_Ico_consecutive _ (y_mono (by omega)) (y_mono (by omega))
    push_cast at hj ⊢
    rw [←Nat.add_assoc k L 1]
    nlinarith only [ih,hj,hpart,whole,mul_nonneg hd (Nat.cast_nonneg L (α:=ℝ))]

private def q33 : Set ℕ := {i | Erdos968.u i > Erdos968.u (i+1)}

private noncomputable def q32 (S : Set ℕ) (n : ℕ) : Finset ℕ := by
  classical exact (range n).filter (· ∈ S)

private theorem down_ineq {a i H : ℕ} (ha : 0<a) (hi : a ≤ i)
    (hp : Nat.nth Nat.Prime i ≤ H) (dec : i∈q33) :
    -q34 i ≤ (H:ℝ)/(a:ℝ)^2 := by
  have neg : q34 i<0 := sub_neg.mpr dec
  have e := gap_eq i
  have g0 := Nat.cast_nonneg (gap i) (α:=ℝ)
  have g : (-q34 i)*((i:ℝ)+2) ≤ Erdos968.u i := by linarith only [e,g0]
  have p : Erdos968.u i*((i:ℝ)+1) ≤ H := by
    unfold Erdos968.u; rw [div_mul_cancel₀ _ (by positivity)]; exact_mod_cast hp
  have s : (a:ℝ)^2 ≤ ((i:ℝ)+2)*(i+1) := by
    rw [sq]; apply mul_le_mul <;> first | positivity | exact_mod_cast (show a ≤ i+2 by omega) | exact_mod_cast (show a ≤ i+1 by omega)
  have ar : (0:ℝ)<a := by exact_mod_cast ha
  apply (le_div_iff₀ (sq_pos_of_pos ar)).2
  nlinarith only [mul_le_mul_of_nonneg_left s (neg_nonneg.mpr neg.le),
    mul_le_mul_of_nonneg_right g (by positivity : (0:ℝ) ≤ i+1),p]

private theorem var_upper {a b H : ℕ} (ha : 0<a) (hab : a≤b)
    (hp : ∀ i∈Ico a b, Nat.nth Nat.Prime i ≤ H) :
    q2 a b ≤ Erdos968.u b+2*((H:ℝ)/(a:ℝ)^2)*(q32 q33 b).card := by
  classical
  let I := Ico a b
  let c := 2*((H:ℝ)/(a:ℝ)^2)
  have cp : 0≤c := by dsimp [c]; positivity
  have each (i : ℕ) (hi : i∈I) : |q34 i| ≤ q34 i+(if i∈q33 then c else 0) := by
    by_cases h : i∈q33
    · have neg : q34 i<0 := sub_neg.mpr h
      rw [if_pos h,abs_of_neg neg]
      have d := down_ineq ha (mem_Ico.mp hi).1 (hp i hi) h
      dsimp [c]; linarith
    · have nn : 0≤ q34 i := sub_nonneg.mpr (le_of_not_gt h)
      simp [h,abs_of_nonneg nn]
  have ct : (I.filter (·∈q33)).card ≤ (q32 q33 b).card := by
    apply card_le_card
    intro i hi
    obtain ⟨hy,hm⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (mem_Ico.mp hy).2,hm⟩
  have ct' : ((I.filter (·∈q33)).card:ℝ) ≤ (q32 q33 b).card := by exact_mod_cast ct
  have e := sum_le_sum each
  rw [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,step_sum hab] at e
  change _ ≤ Erdos968.u b+c*(q32 q33 b).card
  change q2 a b ≤ _ at e
  linarith [mul_le_mul_of_nonneg_right ct' cp,u_nonneg a]

private theorem q10 : ∃ q : ℝ, 0<q ∧
    ∀ᶠ n : ℕ in atTop, q*(Y n) ≤ (q32 q33 (Y n)).card := by
  obtain ⟨δ,hδ,hblock⟩ := q6
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hblock
  obtain ⟨L,hL⟩ := exists_nat_gt (536870912/δ)
  have gain : (536870912:ℝ)<L*δ := (div_lt_iff₀ hδ).mp hL
  let B : ℝ := (65536:ℝ)^L
  have bp : 0<B := by dsimp [B]; positivity
  let q := 1/(4*B^2)
  have qp : 0<q := by dsimp [q]; positivity
  refine ⟨q,qp,?_⟩
  filter_upwards [eventually_ge_atTop (N+2*L+1),prime_upper] with n hn hp
  let k := n-L
  have eq : k+L=n := by dsimp [k]; omega
  have nk : n≤2*k := by dsimp [k]; omega
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by dsimp [k]; omega)
  have nkr : (n:ℝ)≤2*k := by exact_mod_cast nk
  have ratio : (Y n:ℝ)=B*(Y k:ℝ) := by
    rw [←eq,y_pow,y_pow,pow_add]; push_cast; dsimp [B]; ring
  have m : (0:ℝ)<Y k := by exact_mod_cast y_pos k
  have yn := y_mono (show k≤n by omega)
  have ub := u_bound (k:=n) le_rfl (hp (Y n) (by omega))
  have hi := var_upper (H:=X n) (y_pos k) yn (by
    intro i hi; exact hp i ((mem_Ico.mp hi).2.le.trans (by omega)))
  have lo := var_span hδ.le (k:=k) (fun j hj => hN j (by dsimp [k] at hj; omega)) L
  rw [eq] at lo
  have force : 536870912*(k:ℝ) ≤ q2 (Y k) (Y n) := by nlinarith only [lo,mul_le_mul_of_nonneg_right gain.le kp.le]
  have x : (X n:ℝ) = 134217728*(n:ℝ)*(B*(Y k:ℝ)) := by simp [X,ratio]
  have coeff : 2*((X n:ℝ)/(Y k:ℝ)^2) ≤ 536870912*(k:ℝ)*B/(Y k:ℝ) := by
    rw [x]; field_simp
    linarith only [nkr]
  let A : ℝ := (q32 q33 (Y n)).card
  have ap : 0≤A := by dsimp [A]; positivity
  have c : 268435456*(k:ℝ) ≤ (536870912*(k:ℝ)*B/(Y k:ℝ))*A := by
    change _ ≤ _+_*A at hi
    linarith only [force,hi,ub,nkr,mul_le_mul_of_nonneg_right coeff ap]
  have cut : 268435456*(k:ℝ)*(Y k:ℝ) ≤ 536870912*(k:ℝ)*B*A := by
    apply (le_div_iff₀ m).mp
    simpa only [div_mul_eq_mul_div] using c
  have mA : (Y k:ℝ) ≤ 2*B*A := (mul_le_mul_iff_right₀ (by positivity : 0<268435456*(k:ℝ))).mp (by linarith only [cut])
  change q*(Y n:ℝ) ≤ A
  rw [ratio]; dsimp [q]; field_simp
  nlinarith only [mA,mul_nonneg bp.le ap]


private theorem full_counts : ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, c*n ≤ (q32 q33 n).card := by
  classical
  obtain ⟨q,hq,h⟩ := q10
  have tend : Tendsto (Nat.log 65536) atTop atTop := by
    apply Filter.tendsto_atTop_atTop.mpr
    intro k
    exact ⟨65536^k,fun n hn => Nat.le_log_of_pow_le (by decide) hn⟩
  refine ⟨q/65536,by positivity,?_⟩
  filter_upwards [tend.eventually h,eventually_ge_atTop 1] with n hm hn
  let k := Nat.log 65536 n
  have lo : Y k≤n := (y_pow k).symm ▸ Nat.pow_log_le_self 65536 (by omega)
  have hi : n≤65536*Y k := by
    have hu := Nat.lt_pow_succ_log_self (by decide : 1<65536) n
    change n < 65536^(k+1) at hu
    rw [pow_succ,mul_comm,←y_pow] at hu
    exact hu.le
  have sub : q32 q33 (Y k) ⊆ q32 q33 n := by
    intro a ha
    obtain ⟨hy,hd⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hy).trans_le lo),hd⟩
  have cr : ((q32 q33 (Y k)).card:ℝ) ≤ (q32 q33 n).card := by exact_mod_cast card_le_card sub
  change q*(Y k:ℝ) ≤ _ at hm
  have nr : (n:ℝ)≤65536*(Y k:ℝ) := by exact_mod_cast hi
  nlinarith only [mul_le_mul_of_nonneg_left nr hq.le,hm,cr]

private theorem density_real {S : Set ℕ} {c : ℝ} (hc : 0<c)
    (h : ∀ᶠ n : ℕ in atTop, c*n ≤ (q32 S n).card) : 0 < S.lowerDensity := by
  classical
  apply hc.trans_le
  change c ≤ atTop.liminf (fun n : ℕ => S.partialDensity Set.univ n)
  apply le_liminf_of_le (IsBoundedUnder.isCoboundedUnder_ge (u:=fun n : ℕ => S.partialDensity Set.univ n)
    ⟨1,by simpa only [eventually_map] using (Eventually.of_forall (fun n : ℕ => Set.partialDensity_le_one S Set.univ n) : ∀ᶠ n : ℕ in atTop, S.partialDensity Set.univ n ≤ 1)⟩)
  filter_upwards [h,eventually_ge_atTop 1] with n hn h1
  have eq : (↑(q32 S n):Set ℕ)=S ∩ Set.Iio n := by
    ext i
    simp [q32,and_comm]
  have ne : (0:ℝ)<n := by exact_mod_cast h1
  have eq' : (S ∩ Set.Iio n).ncard=(q32 S n).card := by rw [←eq,Set.ncard_coe_finset]
  have en : (Set.Iio n).ncard=n := by rw [←coe_range,Set.ncard_coe_finset,card_range]
  simpa only [Set.partialDensity,Set.inter_univ,Set.univ_inter,eq',en] using (le_div_iff₀ ne).mpr hn

end PairWindows

theorem OMA.solution : type_of% @Erdos968.erdos_968.variants.decreasing_steps_pos_lower_density := by
  obtain ⟨c,hc,h⟩ := PairWindows.full_counts
  exact PairWindows.density_real hc h