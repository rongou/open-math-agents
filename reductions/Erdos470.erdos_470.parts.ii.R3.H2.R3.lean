import OMAReductions.R_Erdos470_erdos_470_parts_ii_R3
import Mathlib

/-!
For the two-prime primitive-weird criterion at scale M = 2^(k+1),
a fixed total b+c fills a single interval whenever q-p ≤ M. This
gives one remainder test in that range. For wider pairs, only the
coefficient of q is searched. An abundant pair cannot have both
primes at least 2M. Below 2M, the larger prime must be 2M-1, and
the exact remaining condition is a(a-1)<2M for a=2M-p.

The excess representation starting point is that of R3 and Iannucci
(arXiv:1504.02761, Section 3). This classification keeps the full search
in R3.H2, including both near and widely separated pairs.
-/

namespace OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R3

private abbrev excess (M p q : ℕ) : ℕ := (M - 1) * (p + 1) * (q + 1) - M * p * q

private abbrev Avoids (M p q e : ℕ) : Prop :=
  ∀ b c : ℕ, b < M → c < M → ¬ (b * p + c * q ≤ e ∧ e < b * p + c * q + M)

theorem excess_lt {M p q : ℕ} (hM : 0 < M) (hp : M < p) (hpq : p ≤ q)
    (hab : M * p * q < (M-1) * (p+1) * (q+1)) : excess M p q < M*p := by
  have id : ((excess M p q : ℕ) : ℤ) = ((M : ℤ)-1)*((p:ℤ)+1) -
      ((p:ℤ) - (M:ℤ) + 1)*(q:ℤ) := by
    unfold excess
    rw [Nat.cast_sub hab.le]
    push_cast [Nat.cast_sub (show 1 ≤ M by omega)]
    ring
  have pq : (p : ℤ) ≤ q := by exact_mod_cast hpq
  have ltZ : (M:ℤ)<p := by exact_mod_cast hp
  have a : 0 < (p : ℤ) - (M:ℤ) + 1 := by omega
  have b : 0 < (p : ℤ) + 1 := by positivity
  have c : 0 < ((p : ℤ) - (M:ℤ) + 1) * ((p : ℤ) + 1) := mul_pos a b
  have hd := mul_le_mul_of_nonneg_left pq a.le
  have ans : ((excess M p q : ℕ) : ℤ) < (M:ℤ)*p := by nlinarith only [id, hd, c]
  exact_mod_cast ans

private theorem mixed_eq {p q h c : ℕ} (hpq : p ≤ q) (hc : c ≤ h) :
    (h-c)*p+c*q = h*p+c*(q-p) := by
  have qeq : q=p+(q-p) := by omega
  calc
    (h-c)*p+c*q = (h-c+c)*p+c*(q-p) := by
      conv_lhs => rw [qeq]
      ring
    _ = _ := by rw [Nat.sub_add_cancel hc]

theorem fit_fixed_total {M p q h e : ℕ} (hM : 0 < M) (hpq : p ≤ q)
    (close : q-p ≤ M) (hh : h < M) (lower : h*p ≤ e) (upper : e < h*q+M) :
    ∃ b c : ℕ, b < M ∧ c < M ∧ b+c=h ∧ b*p+c*q ≤ e ∧ e < b*p+c*q+M := by
  let d := q-p
  let r := e-h*p
  have er : e=h*p+r := by dsimp [r]; omega
  have qshift : h*q=h*p+h*d := by
    simpa using (mixed_eq (p:=p) (q:=q) (h:=h) (c:=h) hpq le_rfl)
  have ru : r < h*d+M := by omega
  by_cases zero : d=0
  · have rr : r<M := by simpa [zero] using ru
    exact ⟨h,0,hh,hM,by simp,by simpa using lower,by simp; omega⟩
  have hd : 0 < d := Nat.pos_of_ne_zero zero
  let c := min h (r/d)
  have ch : c≤h := min_le_left _ _
  have cr : c≤r/d := min_le_right _ _
  have l : c*d≤r := (Nat.le_div_iff_mul_le hd).mp cr
  have u : r<c*d+M := by
    by_cases hdv : h≤r/d
    · simpa [c,min_eq_left hdv] using ru
    · have eq : c=r/d := min_eq_right (by omega)
      have dec := Nat.mod_add_div r d
      have bound := Nat.mod_lt r hd
      rw [← eq, mul_comm d c] at dec
      change d≤M at close
      omega
  refine ⟨h-c,c,(Nat.sub_le h c).trans_lt hh,ch.trans_lt hh,Nat.sub_add_cancel ch,?_,?_⟩
  · rw [mixed_eq hpq ch]
    change h*p+c*d≤e
    omega
  · rw [mixed_eq hpq ch]
    change e<h*p+c*d+M
    omega

private theorem total_le_div {p q b c e : ℕ} (hp : 0 < p) (hpq : p≤q)
    (h : b*p+c*q≤e) : b+c≤e/p := by
  apply (Nat.le_div_iff_mul_le hp).2
  rw [add_mul]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left c hpq) _).trans h

theorem close_criterion {M p q e : ℕ} (hM : 0 < M) (hp : 0<p) (hpq : p≤q)
    (close : q-p≤M) (small : e<M*p) :
    Avoids M p q e ↔ M+(e/p)*(q-p) ≤ e%p := by
  let h := e/p
  have hlt : h<M := (Nat.div_lt_iff_lt_mul hp).2 small
  have eu : e=e%p+h*p := by rw [mul_comm]; exact (Nat.mod_add_div e p).symm
  have qshift : h*q=h*p+h*(q-p) := by
    simpa using (mixed_eq (p:=p) (q:=q) (h:=h) (c:=h) hpq le_rfl)
  have bound_iff : h*q+M ≤ e ↔ M+h*(q-p)≤e%p := by omega
  change Avoids M p q e ↔ M+h*(q-p) ≤ e%p
  rw [← bound_iff]
  constructor
  · intro avoid
    by_contra! less
    obtain ⟨b,c,bSmall,cSmall,_,leE,ltE⟩ :=
      fit_fixed_total hM hpq close hlt (by omega : h*p≤e) less
    exact avoid b c bSmall cSmall ⟨leE,ltE⟩
  · intro no b c _ _ ⟨leE,ltE⟩
    have bc := total_le_div hp hpq leE
    have up : b*p+c*q ≤ h*q := calc
      b*p+c*q ≤ b*q+c*q := Nat.add_le_add_right (Nat.mul_le_mul_left b hpq) _
      _ = (b+c)*q := by ring
      _ ≤ h*q := Nat.mul_le_mul_right q bc
    omega

theorem remainder_criterion {M p q e : ℕ} (hp : 0 < p) (hpq : p ≤ q)
    (small : e < M*p) :
    Avoids M p q e ↔ ∀ c ≤ e/q, M ≤ (e-c*q)%p := by
  have hq : 0<q := hp.trans_le hpq
  constructor
  · intro avoid c hc
    let b := (e-c*q)/p
    have cq : c*q≤e := (Nat.le_div_iff_mul_le hq).mp hc
    have cSmall : c<M := by
      exact hc.trans_lt ((Nat.div_lt_iff_lt_mul hq).mpr
        (small.trans_le (Nat.mul_le_mul_left M hpq)))
    have bSmall : b<M := (Nat.div_lt_iff_lt_mul hp).2
      ((Nat.sub_le e (c*q)).trans_lt small)
    have divEq := Nat.mod_add_div (e-c*q) p
    rw [mul_comm p ((e-c*q)/p)] at divEq
    change (e-c*q)%p+b*p=e-c*q at divEq
    by_contra! less
    exact avoid b c bSmall cSmall ⟨by omega,by omega⟩
  · intro mods b c _ _ ⟨leE,ltE⟩
    have cq : c*q≤e := by omega
    have hc : c≤e/q := (Nat.le_div_iff_mul_le hq).2 cq
    have low := mods c hc
    have bd : b≤(e-c*q)/p := (Nat.le_div_iff_mul_le hp).2 (by omega)
    have qm := Nat.mul_le_mul_right p bd
    have divEq := Nat.mod_add_div (e-c*q) p
    rw [mul_comm p ((e-c*q)/p)] at divEq
    omega

private theorem below_excess {M p q a b : ℕ} (hM : 0<M)
    (pa : p+a=2*M) (qb : q+b=2*M) (hab : M*p*q < (M-1)*(p+1)*(q+1)) :
    ((excess M p q : ℕ) : ℤ) =
      ((a:ℤ)+(b:ℤ)-3)*(M:ℤ)-((a:ℤ)-1)*((b:ℤ)-1) := by
  have pz : (p:ℤ)=2*(M:ℤ)-a := by omega
  have qz : (q:ℤ)=2*(M:ℤ)-b := by omega
  unfold excess
  rw [Nat.cast_sub hab.le]
  push_cast [Nat.cast_sub (show 1≤M by omega)]
  rw [pz,qz]
  ring

theorem below_no_block_only_mersenne {M p q a b : ℕ} (hM : 0<M) (hp : M<p) (hpq : p<q)
    (ha : 0<a) (hb : 0<b) (oddA : Odd a) (oddB : Odd b)
    (pa : p+a=2*M) (qb : q+b=2*M) (hab : M*p*q < (M-1)*(p+1)*(q+1))
    (avoid : Avoids M p q (excess M p q)) : b=1 := by
  have aBig : b<a := by omega
  have aBound : a<M := by omega
  have close : q-p≤M := by omega
  by_contra! notOne
  obtain ⟨aHalf, aOdd⟩ := oddA
  obtain ⟨bHalf, bOdd⟩ := oddB
  have bBig : 3≤b := by omega
  let h := (a+b-4)/2
  have hz : 2*(h:ℤ) = (a:ℤ)+b-4 := by dsimp [h]; omega
  have hh : h<M := by dsimp [h]; omega
  let e := excess M p q
  have ez : (e:ℤ) = ((a:ℤ)+b-3)*(M:ℤ)-((a:ℤ)-1)*((b:ℤ)-1) :=
    below_excess hM pa qb hab
  have pz : (p:ℤ)=2*(M:ℤ)-a := by omega
  have qz : (q:ℤ)=2*(M:ℤ)-b := by omega
  have loid : 2*((e:ℤ)-(h:ℤ)*p)=2*(M:ℤ)+((a:ℤ)-b)*((a:ℤ)-2)-2 := by
    rw [ez,pz]
    linear_combination - (2*(M:ℤ)-a)*hz
  have hiid : 2*((h:ℤ)*q+(M:ℤ)-1-(e:ℤ))=((a:ℤ)-b)*((b:ℤ)-2) := by
    rw [ez,qz]
    linear_combination (2*(M:ℤ)-b)*hz
  have loZ : (h:ℤ)*p≤(e:ℤ) := by
    have prod := mul_nonneg (show 0≤(a:ℤ)-b by omega) (show 0≤(a:ℤ)-2 by omega)
    linarith
  have hiZ : (e:ℤ)<(h:ℤ)*q+M := by
    have prod := mul_nonneg (show 0≤(a:ℤ)-b by omega) (show 0≤(b:ℤ)-2 by omega)
    linarith
  obtain ⟨x,y,hx,hy,_,lo,hi⟩ := fit_fixed_total hM hpq.le close hh
    (show h*p≤e by exact_mod_cast loZ) (show e<h*q+M by exact_mod_cast hiZ)
  exact avoid x y hx hy ⟨lo,hi⟩

theorem mersenne_criterion {M p q a : ℕ} (hM : 0<M) (hp : M<p) (hpq : p<q)
    (pa : p+a=2*M) (qb : q+1=2*M) (oddA : Odd a)
    (hab : M*p*q < (M-1)*(p+1)*(q+1)) :
    Avoids M p q (excess M p q) ↔ a*(a-1)<2*M := by
  obtain ⟨aHalf,aOdd⟩ := oddA
  have aBig : 3≤a := by omega
  have aBound : a<M := by omega
  have close : q-p≤M := by omega
  let t := (a-1)/2
  have tPos : 0<t := by dsimp [t]; omega
  have tBound : t<M := by dsimp [t]; omega
  have tz : 2*(t:ℤ)=(a:ℤ)-1 := by dsimp [t]; omega
  let e := excess M p q
  have ez : (e:ℤ)=((a:ℤ)-2)*(M:ℤ) := by
    change ((excess M p q : ℕ):ℤ)=_
    rw [below_excess hM pa qb hab]
    ring
  have pz : (p:ℤ)=2*(M:ℤ)-a := by omega
  have qz : (q:ℤ)=2*(M:ℤ)-1 := by omega
  have thresholdID : 2*((t:ℤ)*p-(e:ℤ))=2*(M:ℤ)-(a:ℤ)*((a:ℤ)-1) := by
    rw [ez,pz]
    linear_combination (2*(M:ℤ)-a)*tz
  have thresholdZ : (e:ℤ)<(t:ℤ)*p ↔ (a:ℤ)*((a:ℤ)-1)<2*(M:ℤ) := by
    constructor <;> intro h <;> linarith
  have threshold : e<t*p ↔ a*(a-1)<2*M := by
    rw [← Nat.cast_lt (α:=ℤ), ← Nat.cast_lt (α:=ℤ)]
    push_cast [Nat.cast_sub (show 1≤a by omega)]
    exact thresholdZ
  have previousID : (e:ℤ)-((t:ℤ)-1)*q-M=(t:ℤ)-1 := by
    rw [ez,qz]
    linear_combination - (M:ℤ)*tz
  have previous : (t-1)*q+M≤e := by
    have h : ((t:ℤ)-1)*q+M≤(e:ℤ) := by linarith [show 1≤(t:ℤ) by omega]
    exact_mod_cast (show (((t-1 : ℕ):ℤ)*q+M≤(e:ℤ)) by
      simpa [Nat.cast_sub (show 1≤t by omega)] using h)
  have nextID : (t:ℤ)*q+M-(e:ℤ)=2*(M:ℤ)-t := by
    rw [ez,qz]
    linear_combination (M:ℤ)*tz
  have next : e<t*q+M := by
    have ans : (e:ℤ)<(t:ℤ)*q+M := by linarith [show (t:ℤ)<(M:ℤ) by omega]
    exact_mod_cast ans
  change Avoids M p q e ↔ a*(a-1)<2*M
  rw [← threshold]
  constructor
  · intro avoid
    by_contra! ge
    obtain ⟨x,y,hx,hy,_,lo,hi⟩ :=
      fit_fixed_total hM hpq.le close tBound ge next
    exact avoid x y hx hy ⟨lo,hi⟩
  · intro gap x y _ _ ⟨lo,hi⟩
    have xysmall : x+y<t := by
      by_contra! large
      have eq : t*p≤x*p+y*q := calc
        t*p ≤ (x+y)*p := Nat.mul_le_mul_right p large
        _ = x*p+y*p := by ring
        _ ≤ x*p+y*q := Nat.add_le_add_left (Nat.mul_le_mul_left y hpq.le) _
      omega
    have upper : x*p+y*q≤(t-1)*q := calc
      x*p+y*q ≤ x*q+y*q := Nat.add_le_add_right (Nat.mul_le_mul_left x hpq.le) _
      _ = (x+y)*q := by ring
      _ ≤ (t-1)*q := Nat.mul_le_mul_right q (by omega)
    omega

theorem not_both_above {M p q : ℕ} (hM : 0<M)
    (hp : 2*M≤p) (hq : 2*M≤q) (hab : M*p*q<(M-1)*(p+1)*(q+1)) : False := by
  let a := p-2*M
  let b := q-2*M
  have pz : (p:ℤ)=2*(M:ℤ)+a := by dsimp [a]; omega
  have qz : (q:ℤ)=2*(M:ℤ)+b := by dsimp [b]; omega
  have hcast := (Nat.cast_lt (α:=ℤ)).2 hab
  push_cast [Nat.cast_sub (show 1≤M by omega)] at hcast
  have id : ((M:ℤ)-1)*((p:ℤ)+1)*((q:ℤ)+1)-(M:ℤ)*p*q =
      -(((a:ℤ)+b+3)*(M:ℤ))-((a:ℤ)+1)*((b:ℤ)+1) := by rw [pz,qz]; ring
  have nonneg : 0≤((a:ℤ)+b+3)*(M:ℤ) := by positivity
  have pos : 0<((a:ℤ)+1)*((b:ℤ)+1) := by positivity
  linarith

/-- An exact arithmetic test after sorting the two primes. -/
private abbrev ArithmeticCase (M p q : ℕ) : Prop :=
  let e := excess M p q
  (q+1=2*M ∧ (2*M-p)*((2*M-p)-1)<2*M) ∨
    (p<2*M ∧ 2*M<q ∧
      ((q-p≤M ∧ M+(e/p)*(q-p)≤e%p) ∨
       (M<q-p ∧ ∀ c≤e/q, M≤(e-c*q)%p)))

private theorem odd_offset {M p : ℕ} (hp : p.Prime) (hpM : M<p)
    (hM : 2≤M) (below : p<2*M) : Odd (2*M-p) := by
  obtain ⟨j,hj⟩ := hp.odd_of_ne_two (by omega)
  exact ⟨(2*M-p-1)/2,by omega⟩

/-- The exact classification of all sorted abundant pairs. -/
def H1 : Prop :=
  ∀ k p q : ℕ, let M := 2^(k+1)
    let E := (M-1)*(p+1)*(q+1)-M*p*q
    p.Prime → q.Prime → M<p → p<q →
    M*p*q<(M-1)*(p+1)*(q+1) →
    ((∀ b c : ℕ, b<M → c<M → ¬ (b*p+c*q≤E ∧ E<b*p+c*q+M)) ↔
      ((q+1=2*M ∧ (2*M-p)*((2*M-p)-1)<2*M) ∨
       (p<2*M ∧ 2*M<q ∧
        ((q-p≤M ∧ M+(E/p)*(q-p)≤E%p) ∨
         (M<q-p ∧ ∀ c≤E/q, M≤(E-c*q)%p)))))

/-- Unbounded prime pairs satisfying the reduced test. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k p q : ℕ, let M := 2^(k+1)
    let E := (M-1)*(p+1)*(q+1)-M*p*q
    K≤k ∧ p.Prime ∧ q.Prime ∧ M<p ∧ p<q ∧ M*p*q<(M-1)*(p+1)*(q+1) ∧
      ((q+1=2*M ∧ (2*M-p)*((2*M-p)-1)<2*M) ∨
       (p<2*M ∧ 2*M<q ∧
        ((q-p≤M ∧ M+(E/p)*(q-p)≤E%p) ∨
         (M<q-p ∧ ∀ c≤E/q, M≤(E-c*q)%p))))

theorem arithmetic_classification : H1 := by
  intro k p q
  dsimp only
  set M : ℕ := 2^(k+1)
  intro pp pq hmp hpq hab
  have hM : 2≤M := by
    have h : 2^(k+1)=2^k*2 := pow_succ _ _
    have p0 : 0<2^k := by positivity
    omega
  have Mpos : 0<M := by omega
  have hp : 0<p := pp.pos
  let e := excess M p q
  have cap : e<M*p := excess_lt Mpos hmp hpq.le hab
  have pBelow : p<2*M := by
    by_contra! h
    exact not_both_above Mpos h (h.trans hpq.le) hab
  have notCenter : q≠2*M := by
    obtain ⟨j,hj⟩ := pq.odd_of_ne_two (by omega)
    omega
  let a := 2*M-p
  have aeq : p+a=2*M := by dsimp [a]; omega
  have aodd : Odd a := odd_offset pp hmp hM pBelow
  change Avoids M p q e ↔ ArithmeticCase M p q
  unfold ArithmeticCase
  by_cases qBelow : q<2*M
  · have crossFalse : ¬ 2*M<q := by omega
    simp only [crossFalse,false_and,and_false,or_false]
    let b := 2*M-q
    have beq : q+b=2*M := by dsimp [b]; omega
    have alower : 0<a := by dsimp [a]; omega
    have blower : 0<b := by dsimp [b]; omega
    have bodd : Odd b := odd_offset pq (hmp.trans hpq) hM qBelow
    constructor
    · intro avoid
      have bOne := below_no_block_only_mersenne Mpos hmp hpq alower blower aodd bodd aeq beq hab avoid
      have qone : q+1=2*M := by omega
      exact ⟨qone,(mersenne_criterion Mpos hmp hpq aeq qone aodd hab).mp avoid⟩
    · rintro ⟨qone,threshold⟩
      exact (mersenne_criterion Mpos hmp hpq aeq qone aodd hab).mpr threshold
  · have qAbove : 2*M<q := by omega
    have notOne : q+1≠2*M := by omega
    simp only [pBelow,qAbove,notOne,false_and,false_or,true_and]
    by_cases close : q-p≤M
    · have far : ¬ M<q-p := by omega
      simp only [close,far,true_and,false_and,or_false]
      exact close_criterion Mpos hp hpq.le close cap
    · have far : M<q-p := by omega
      simp only [close,far,false_and,false_or,true_and]
      exact remainder_criterion hp hpq.le cap

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_parts_ii_R3.H2 := by
  intro test hits K
  obtain ⟨k,p,q,hk,hp,hq,hpM,hpq,hab,condition⟩ := hits K
  exact ⟨k,p,q,hk,hp,hq,hpM,hpM.trans hpq,hpq.ne,hab,(test k p q hp hq hpM hpq hab).mpr condition⟩

private theorem swap_avoids {M p q : ℕ} (h : Avoids M p q (excess M p q)) :
    Avoids M q p (excess M q p) := by
  have equal : excess M q p=excess M p q := by
    unfold excess
    congr 1 <;> ring
  rw [equal]
  intro b c hb hc rep
  exact h c b hc hb (by simpa only [Nat.add_comm (c*p) (b*q)] using rep)

theorem equivalent_to_original : H2 ↔ OMA.R_Erdos470_erdos_470_parts_ii_R3.H2 := by
  refine ⟨main arithmetic_classification,?_⟩
  intro hits K
  obtain ⟨k,p,q,hk,hp,hq,hpM,hqM,hpq,hab,avoid⟩ := hits K
  rcases lt_or_gt_of_ne hpq with sorted | swapped
  · exact ⟨k,p,q,hk,hp,hq,hpM,sorted,hab,
      (arithmetic_classification k p q hp hq hpM sorted hab).mp avoid⟩
  · let M : ℕ := 2^(k+1)
    have hab' : M*q*p<(M-1)*(q+1)*(p+1) := by simpa only [Nat.mul_right_comm] using hab
    exact ⟨k,q,p,hk,hq,hp,hqM,swapped,hab',
      (arithmetic_classification k q p hq hp hqM swapped hab').mp (swap_avoids avoid)⟩

end OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R3
