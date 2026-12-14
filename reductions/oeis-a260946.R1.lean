import OMAStatements.S_oeis_a260946

namespace OMA.R_oeis_a260946_R1

open Finset

/-- Mass surviving the small prime-divisor tests among integer triangles. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 500<p → ¬ (p/2).Prime →
  let P := (p-1).primeFactors
  let s := P.card
  let T := ((range p) ×ˢ ((range p) ×ˢ (range p))).filter
    (fun t => 0<t.1 ∧ t.1<t.2.1 ∧ t.1^2+t.2.1^2=t.2.2^2)
  let V := fun t : ℕ × ℕ × ℕ => ((t.1*t.2.1*t.2.2 : ℕ) : ZMod p)
  T.card ≤ 4*(s+1)*(T.filter (fun t => ∀ q ∈ P, q≤8*s*(s+1) → V t^((p-1)/q)≠1)).card

/-- Each remaining subgroup of prime index q captures at most twice its
uniform share of triangle volumes. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 500<p → ¬ (p/2).Prime →
  let P := (p-1).primeFactors
  let s := P.card
  let T := ((range p) ×ˢ ((range p) ×ˢ (range p))).filter
    (fun t => 0<t.1 ∧ t.1<t.2.1 ∧ t.1^2+t.2.1^2=t.2.2^2)
  let V := fun t : ℕ × ℕ × ℕ => ((t.1*t.2.1*t.2.2 : ℕ) : ZMod p)
  ∀ q ∈ P, 8*s*(s+1)<q → q*(T.filter (fun t => V t^((p-1)/q)=1)).card ≤ 2*T.card

lemma cast_ne {p k : ℕ} (hk : 0<k) (small : k<p) : (k : ZMod p)≠0 := by
  intro h
  exact small.not_ge (Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff k p).mp h))

lemma recognize {p : ℕ} [Fact p.Prime] {v : ZMod p} (hv : v≠0)
    (tests : ∀ q ∈ (p-1).primeFactors, v^((p-1)/q)≠1) : IsPrimitiveRoot v (p-1) := by
  have pos : 0<p-1 := by have := (Fact.out : p.Prime).two_le; omega
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_of_pow_and_pow_div_prime pos (ZMod.pow_card_sub_one_eq_one hv)
  intro q prime divides
  exact tests q (Nat.mem_primeFactors.mpr ⟨prime,divides,pos.ne'⟩)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma small_certificates : ∀ p : Fin 501, p.val.Prime → 31<p.val →
    ∃ t ∈ ({(7,24,25),(24,45,51),(3,4,5),(14,48,50),(13,84,85),(10,24,26),(11,60,61)} :
        Finset (ℕ × ℕ × ℕ)), 0<t.1 ∧ t.1<t.2.1 ∧ t.2.1<t.2.2 ∧ t.2.2<p.val ∧
      t.1^2+t.2.1^2=t.2.2^2 ∧ ∀ q ∈ (p.val-1).primeFactors,
        (t.1*t.2.1*t.2.2)^((p.val-1)/q)%p.val ≠ 1 := by
  decide +kernel

/-- The division p=25u+r places a quadratic nonresidue in a short interval
when the half-order is odd. -/
lemma short_negative {p : ℕ} [Fact p.Prime] (large : 500<p) (odd : Odd (p/2)) :
    ∃ t : ℕ, 0<t ∧ 20*t<p ∧ (t : ZMod p)^(p/2) = -1 := by
  let u := p/25
  let r := p%25
  have rel : r+25*u=p := Nat.mod_add_div p 25
  have lim : r<25 := Nat.mod_lt _ (by decide)
  have ur : 0<u := by omega
  have rr : 0<r := by
    by_contra! bad
    have d : 25∣p := ⟨u,by omega⟩
    have := (Fact.out : p.Prime).eq_one_or_self_of_dvd 25 d
    omega
  have hu := ZMod.pow_div_two_eq_neg_one_or_one p (cast_ne ur (by omega : u<p))
  rcases hu with one | neg
  · refine ⟨r,rr,by omega,?_⟩
    have ep : (r:ZMod p)+25*(u:ZMod p)=0 := calc
      _ = (p:ZMod p) := by simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using congrArg (fun n : ℕ => (n:ZMod p)) rel
      _ = 0 := ZMod.natCast_self p
    have oddp := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    have power : (25 : ZMod p)^(p/2)=1 := by
      rw [show (25:ZMod p)=(5:ZMod p)^2 by ring,← pow_mul,
        show 2*(p/2)=p-1 by obtain ⟨j,hj⟩ := oddp; omega]
      exact ZMod.pow_card_sub_one_eq_one (cast_ne (k:=5) (by decide) (by omega))
    have eq : (25:ZMod p)*u = -r := by linear_combination ep
    have h := congrArg (fun x : ZMod p => x^(p/2)) eq
    change ((25:ZMod p)*u)^(p/2) = (-(r:ZMod p))^(p/2) at h
    rw [mul_pow,power,one,one_mul,odd.neg_pow] at h
    linear_combination h
  · exact ⟨u,ur,by omega,neg⟩

/-- Both scales t and 4t have nonsquare volumes. They cannot both yield -1. -/
lemma safe_scale {p : ℕ} [Fact p.Prime] (large : 500<p) (safe : (p/2).Prime) :
    ∃ t : ℕ, 0<t ∧ 5*t<p ∧ IsPrimitiveRoot ((60:ZMod p)*(t:ZMod p)^3) (p-1) := by
  let q := p/2
  have hp := (Fact.out : p.Prime)
  have po := hp.odd_of_ne_two (by omega)
  have M : p-1=2*q := by obtain ⟨j,hj⟩ := po; dsimp [q]; omega
  have qo : Odd q := safe.odd_of_ne_two (by dsimp [q]; omega)
  have nz60 : (60:ZMod p)≠0 := cast_ne (k:=60) (by decide) (by omega)
  have minus : (-1:ZMod p)≠1 := by
    intro e
    apply cast_ne (k:=2) (by decide) (by omega : 2<p)
    linear_combination -e
  have seed : ∃ t : ℕ, 0<t ∧ 20*t<p ∧ ((60:ZMod p)*(t:ZMod p)^3)^q = -1 := by
    rcases ZMod.pow_div_two_eq_neg_one_or_one p nz60 with one | neg
    · obtain ⟨t,pt,lt,ht⟩ := short_negative large qo
      exact ⟨t,pt,lt,by rw [mul_pow,pow_right_comm,one,ht]; ring⟩
    exact ⟨1,by decide,by omega,by simpa [q] using neg⟩
  obtain ⟨t,pt,lt,neg⟩ := seed
  let A := (60:ZMod p)*(t:ZMod p)^3
  have Anz : A≠0 := mul_ne_zero nz60 (pow_ne_zero _ (cast_ne pt (by omega : t<p)))
  have sq64 : (64:ZMod p)^q=1 := by
    rw [show (64:ZMod p)=(8:ZMod p)^2 by ring,← pow_mul,← M]
    exact ZMod.pow_card_sub_one_eq_one (cast_ne (k:=8) (by decide) (by omega))
  have changeScale : (60:ZMod p)*((4*t:ℕ):ZMod p)^3=64*A := by dsimp [A]; push_cast; ring
  have distinguish : 64*A≠A := by
    intro bad
    have zero : (63:ZMod p)*A=0 := by linear_combination bad
    exact (mul_ne_zero (cast_ne (k:=63) (by decide) (by omega)) Anz) zero
  have finish (v : ZMod p) (nz : v≠0) (hn : v^q=-1) (hm : v≠-1) :
      IsPrimitiveRoot v (p-1) := by
    apply recognize nz
    intro l hl
    have prime := Nat.prime_of_mem_primeFactors hl
    have d := Nat.dvd_of_mem_primeFactors hl
    rw [M] at d
    rcases prime.dvd_mul.mp d with d | d
    · have := (Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp d
      subst l
      rw [M,Nat.mul_div_cancel_left _ (by decide : 0<2),hn]
      exact minus
    · have := (Nat.prime_dvd_prime_iff_eq prime safe).mp d
      subst l
      rw [M,Nat.mul_div_cancel _ safe.pos]
      intro h
      rcases sq_eq_one_iff.mp h with e | e
      · rw [e,one_pow] at hn; exact minus hn.symm
      exact hm e
  by_cases hm : A = -1
  · refine ⟨4*t,by omega,by omega,?_⟩
    rw [changeScale]
    exact finish _ (mul_ne_zero (cast_ne (k:=64) (by decide) (by omega)) Anz)
      (by rw [mul_pow,sq64,one_mul]; exact neg) (by simpa [← hm] using distinguish)
  exact ⟨t,pt,by omega,finish A Anz neg hm⟩

lemma survivor {α : Type*} [DecidableEq α] (T : Finset α) (P : Finset ℕ)
    (B : ℕ → α → Prop) [∀ q, DecidablePred (B q)] (pos : T.Nonempty)
    (lower : T.card ≤ 4*(P.card+1)*(T.filter (fun t => ∀ q ∈ P, q≤8*P.card*(P.card+1) → ¬B q t)).card)
    (upper : ∀ q ∈ P, 8*P.card*(P.card+1)<q → q*(T.filter (B q)).card ≤ 2*T.card) :
    ∃ t ∈ T, ∀ q ∈ P, ¬B q t := by
  classical
  let s := P.card
  let z := 8*s*(s+1)
  let G := T.filter (fun t => ∀ q ∈ P, q≤z → ¬B q t)
  let L := P.filter (fun q => z<q)
  change T.card ≤ 4*(s+1)*G.card at lower
  by_contra! none
  have cover : G ⊆ L.biUnion (fun q => T.filter (B q)) := by
    intro t ht
    obtain ⟨mem,ok⟩ := mem_filter.mp ht
    obtain ⟨q,hq,bad⟩ := none t mem
    have big : z<q := lt_of_not_ge (fun le => ok q hq le bad)
    exact mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨hq,big⟩,mem_filter.mpr ⟨mem,bad⟩⟩
  have gap : (z+1)*G.card ≤ s*(2*T.card) := calc
    _ ≤ (z+1)*(∑ q ∈ L, (T.filter (B q)).card) :=
      Nat.mul_le_mul_left _ ((card_le_card cover).trans card_biUnion_le)
    _ = ∑ q ∈ L, (z+1)*(T.filter (B q)).card := mul_sum ..
    _ ≤ ∑ _q ∈ L, 2*T.card := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hp,big⟩ := mem_filter.mp hq
      exact (Nat.mul_le_mul_right _ big).trans (upper q hp big)
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (2*T.card) (card_filter_le P (fun q => z<q))
  have hi : s*(2*T.card) ≤ z*G.card := calc
    _ ≤ s*(2*(4*(s+1)*G.card)) := by gcongr
    _ = _ := by dsimp [z]; ring
  have h := gap.trans hi
  have gpos : 0<G.card := by
    by_contra! hg
    have hz : G.card=0 := by omega
    rw [hz,Nat.mul_zero] at lower
    exact (card_pos.mpr pos).not_ge lower
  rw [Nat.add_mul,one_mul] at h
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a260946.main := by
  classical
  intro lower upper p hp gt
  let : Fact p.Prime := ⟨hp⟩
  by_cases small : p≤500
  · let j : Fin 501 := ⟨p,by omega⟩
    obtain ⟨⟨a,b,c⟩,_,pa,ab,bc,cp,eq,tests⟩ := small_certificates j hp gt
    dsimp only [j] at pa ab bc cp eq tests
    refine ⟨a,b,c,pa,ab,cp,eq,recognize ?_ ?_⟩
    · push_cast
      exact mul_ne_zero (mul_ne_zero (cast_ne pa (by omega)) (cast_ne (by omega) (by omega)))
        (cast_ne (by omega) cp)
    · intro q hq e
      apply tests q hq
      have h := congrArg ZMod.val e
      change (((a*b*c:ℕ):ZMod p)^((p-1)/q)).val = (1 : ZMod p).val at h
      rw [← Nat.cast_pow,ZMod.val_natCast,ZMod.val_one] at h
      exact h
  by_cases safe : (p/2).Prime
  · obtain ⟨t,pt,lt,ok⟩ := safe_scale (by omega : 500<p) safe
    exact ⟨3*t,4*t,5*t,by omega,by omega,lt,by ring,by
      convert ok using 1
      push_cast
      ring⟩
  let T := ((range p) ×ˢ ((range p) ×ˢ (range p))).filter
    (fun t => 0<t.1 ∧ t.1<t.2.1 ∧ t.1^2+t.2.1^2=t.2.2^2)
  let B := fun q (t : ℕ × ℕ × ℕ) => ((t.1*t.2.1*t.2.2 : ℕ) : ZMod p)^((p-1)/q)=1
  have pos : T.Nonempty := ⟨(3,4,5),by simp [T]; omega⟩
  obtain ⟨⟨a,b,c⟩,ht,ok⟩ := survivor T (p-1).primeFactors B pos
    (lower p hp (by omega) safe) (upper p hp (by omega) safe)
  obtain ⟨mem,pa,ab,eq⟩ := mem_filter.mp ht
  simp only [mem_product,mem_range] at mem
  obtain ⟨ap,bp,cp⟩ := mem
  refine ⟨a,b,c,pa,ab,cp,eq,recognize ?_ ok⟩
  dsimp only at pa ab eq
  have pc : 0<c := by
    by_contra! h
    have hc : c=0 := by omega
    rw [hc] at eq
    nlinarith
  push_cast
  exact mul_ne_zero (mul_ne_zero (cast_ne pa ap) (cast_ne (by omega) bp)) (cast_ne pc cp)

end OMA.R_oeis_a260946_R1
