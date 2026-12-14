import OMAReductions.R_Erdos470_erdos_470_parts_ii_R3_H2_R1
import Mathlib

/-!
# Disjoint prime intervals at one exponent in the construction of primitive weird numbers

Use the offset criterion of the merged reduction by @KoaOkano. At M = 65536 v³
and X = 2M, each quotient t < v gives a whole rectangle of admissible offsets.
Its center uses the integer square root of Mt/2 + M/8. The rectangles on either
side of X are disjoint. Each one admits v starting positions for a shorter
interval of length v. This gives v² distinct starts on either side at each scale.

H1 and H2 bound the number of prime-free intervals among ordinary integer
starts within distance 528 v² of X. The strict lower-side bound is needed at
unbounded dyadic scales and the weak upper-side bound at all sufficiently
large dyadic scales. Both are prime-distribution inputs. The empty count on any
complete run of consecutive gaps is exactly the sum of their truncated excesses
over v+1. A localized square-gap moment therefore gives another sufficient bound.

The arithmetic and both primalities are certified unconditionally in one of the
boxes at k=111. The independent unbounded-scale estimates are still required.
-/

namespace OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ J : ℕ, ∃ j ≥ J,
    let v := 2^j
    let X := 131072*v^3
    2*((range (528*v^2)).filter fun d =>
      ¬ ∃ p ∈ Icc (X-d-v) (X-d), Nat.Prime p).card < v^2

def H2 : Prop :=
  ∃ J : ℕ, ∀ j ≥ J,
    let v := 2^j
    let X := 131072*v^3
    2*((range (528*v^2)).filter fun d =>
      ¬ ∃ q ∈ Icc (X+d) (X+d+v), Nat.Prime q).card ≤ v^2

lemma center_bound {v t : ℕ} (hv : 0 < v) (ht : t < v) :
    (32768*v^3*t+8192*v^3).sqrt ≤ 256*v^2 := by
  apply Nat.le_of_lt
  apply Nat.sqrt_lt'.2
  have grow := Nat.mul_le_mul_left (v^3) (show 1 ≤ v by omega)
  have cap := Nat.mul_le_mul_left (v^3) ht.le
  nlinarith only [grow,cap,pow_pos hv 4]

lemma separated {v i j : ℕ} (hv : 0 < v) (hij : i < j) (hj : j < v) :
    (32768*v^3*i+8192*v^3).sqrt + 10*v < (32768*v^3*j+8192*v^3).sqrt := by
  let c := (32768*v^3*i+8192*v^3).sqrt
  have hsmall : c ≤ 256*v^2 := center_bound hv (hij.trans hj)
  have hc : c^2 ≤ 32768*v^3*i+8192*v^3 := Nat.sqrt_le' _
  have gap := Nat.mul_le_mul_left (v^3) (show i+1 ≤ j by omega)
  have prod := Nat.mul_le_mul hsmall (show 10*v+1 ≤ 11*v by omega)
  have extra := Nat.mul_le_mul (show 10*v+1 ≤ 11*v by omega) (show 10*v+1 ≤ 11*v by omega)
  have grow := Nat.mul_le_mul_left (v^2) (show 1 ≤ v by omega)
  change c+10*v+1 ≤ _
  apply Nat.le_sqrt'.2
  nlinarith only [hc, gap, prod, extra, grow]

lemma box_window {v t x y : ℕ} (hv : 0 < v) (ht : t < v) (hx : x ≤ v) (hy : y ≤ v) :
    let M := 65536*v^3
    let c := (32768*v^3*t+8192*v^3).sqrt
    let a := 2*c+4*v+2*y+5
    let b := 2*c+2*x+1
    ∃ u r : ℕ, 0 < M ∧ a < M ∧ a=b+4+2*u ∧
      (a-1)*(b+1)=2*M*t+r ∧ (u+t)*b ≤ r ∧ r+(u+t+1)*a < M := by
  dsimp only
  let c := (32768*v^3*t+8192*v^3).sqrt
  let a := 2*c+4*v+2*y+5
  let b := 2*c+2*x+1
  let u := 2*v+y-x
  let M := 65536*v^3
  let s := (a-1)*(b+1)
  let r := s-2*M*t
  have hsmall : c ≤ 256*v^2 := center_bound hv ht
  have hs : c^2 ≤ 32768*v^3*t+8192*v^3 := Nat.sqrt_le' _
  have hl : 32768*v^3*t+8192*v^3 < (c+1)^2 := Nat.lt_succ_sqrt' _
  have grow₂ : v ≤ v^2 := by nlinarith only [Nat.mul_le_mul_left v hv]
  have grow₃ : v^2 ≤ v^3 := by nlinarith only [Nat.mul_le_mul_left (v^2) hv]
  have am : a-1 = 2*c+4*v+2*y+4 := by dsimp [a]
  have b1 : b+1 = 2*c+2*x+2 := by dsimp [b]
  have hlow : 2*M*t+32768*v^3 ≤ s := by
    dsimp only [s]; rw [am,b1]
    have low := Nat.mul_le_mul (show 2*(c+1) ≤ 2*c+4*v+2*y+4 by omega)
      (show 2*(c+1) ≤ 2*c+2*x+2 by omega)
    dsimp [M]; nlinarith only [hl, low]
  have hhigh : s ≤ 2*M*t+41000*v^3 := by
    dsimp only [s]; rw [am,b1]
    have hi := Nat.mul_le_mul (show 2*c+4*v+2*y+4 ≤ 2*c+10*v by omega)
      (show 2*c+2*x+2 ≤ 2*c+4*v by omega)
    have cv := Nat.mul_le_mul_right v hsmall
    dsimp [M]; nlinarith only [hs,hi,cv,grow₃]
  have hu : u+x=2*v+y := by dsimp [u]; omega
  have acap : a ≤ 523*v^2 := by dsimp [a]; omega
  have bcap : b ≤ 515*v^2 := by dsimp [b]; omega
  have tail := Nat.mul_le_mul (show u+t+1 ≤ 5*v by omega) acap
  have head := Nat.mul_le_mul (show u+t ≤ 4*v by omega) bcap
  have rlow : 32768*v^3 ≤ r := by dsimp [r]; omega
  have rhigh : r ≤ 41000*v^3 := by dsimp [r]; omega
  change ∃ u r, 0<M ∧ a<M ∧ a=b+4+2*u ∧ s=2*M*t+r ∧ (u+t)*b≤r ∧ r+(u+t+1)*a<M
  refine ⟨u,r,by dsimp [M]; positivity,?_,?_,?_,?_,?_⟩
  · dsimp [M]; nlinarith only [acap,grow₃,pow_pos hv 3]
  · dsimp [a,b]; omega
  · dsimp [r]; omega
  · nlinarith only [head, rlow]
  · dsimp [M]; nlinarith only [tail,rhigh,pow_pos hv 3]

lemma select_packed (v : ℕ) (hv : 0 < v) (L R : Finset ℕ)
    (few : L.card+R.card < v^2) :
    ∃ t < v, ∃ s < v,
      let c := (32768*v^3*t+8192*v^3).sqrt
      2*c+4*v+5+s ∉ L ∧ 2*c+1+s ∉ R := by
  classical
  let grid := (range v) ×ˢ (range v)
  let f (z : ℕ × ℕ) := 2*(32768*v^3*z.1+8192*v^3).sqrt+z.2
  have inj (k : ℕ) : Set.InjOn (fun z => f z+k) (grid : Set (ℕ × ℕ)) := by
    intro z hz w hw eqn
    obtain ⟨i,l⟩ := z
    obtain ⟨j,m⟩ := w
    obtain ⟨hi,hl⟩ : i<v ∧ l<v := by simpa [grid] using hz
    obtain ⟨hj,hm⟩ : j<v ∧ m<v := by simpa [grid] using hw
    dsimp [f] at eqn
    rcases lt_trichotomy i j with h | rfl | h
    · have := separated hv h hj
      omega
    · congr 1; omega
    · have := separated hv h hi
      omega
  let A := grid.filter fun z => f z+(4*v+5) ∈ L
  let B := grid.filter fun z => f z+1 ∈ R
  have bound (D : Finset ℕ) (k : ℕ) :
      (grid.filter fun z => f z+k ∈ D).card ≤ D.card := by
    apply card_le_card_of_injOn (fun z => f z+k)
    · intro z hz
      exact (mem_filter.mp hz).2
    · exact (inj k).mono (filter_subset _ _)
  have hA : A.card ≤ L.card := bound L (4*v+5)
  have hB : B.card ≤ R.card := bound R 1
  have ex : ∃ z ∈ grid, z ∉ A ∪ B := by
    by_contra! no
    have inc : grid ⊆ A ∪ B := fun z hz => no z hz
    have hc := (card_le_card inc).trans (card_union_le A B)
    have size : grid.card = v^2 := by simp [grid,pow_two]
    omega
  obtain ⟨⟨t,s⟩,hz,good⟩ := ex
  obtain ⟨ht,hs⟩ : t<v ∧ s<v := by simpa [grid] using hz
  obtain ⟨h₁,h₂⟩ := not_or.mp (fun h => good (mem_union.mpr h))
  have l : f (t,s)+(4*v+5) ∉ L := fun h => h₁ (mem_filter.mpr ⟨hz,h⟩)
  have r : f (t,s)+1 ∉ R := fun h => h₂ (mem_filter.mpr ⟨hz,h⟩)
  refine ⟨t,ht,s,hs,?_⟩
  dsimp [f] at l r
  exact ⟨by simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using l,
    by simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using r⟩

lemma prime_box {v t s : ℕ} (hv : 0 < v) (ht : t < v) (hs : s < v) :
    let c := (32768*v^3*t+8192*v^3).sqrt
    let X := 131072*v^3
    let dl := 2*c+4*v+5+s
    let dr := 2*c+1+s
    (∃ p ∈ Icc (X-dl-v) (X-dl), Nat.Prime p) →
    (∃ q ∈ Icc (X+dr) (X+dr+v), Nat.Prime q) →
    ∃ x ≤ v, ∃ y ≤ v, Nat.Prime (X-(2*c+4*v+2*y+5)) ∧ Nat.Prime (X+(2*c+2*x+1)) := by
  dsimp only
  let c := (32768*v^3*t+8192*v^3).sqrt
  let X := 131072*v^3
  have ccap : c ≤ 256*v^2 := center_bound hv ht
  have grow₂ : v ≤ v^2 := by nlinarith only [Nat.mul_le_mul_left v hv]
  have grow₃ : v^2 ≤ v^3 := by nlinarith only [Nat.mul_le_mul_left (v^2) hv]
  have pos := pow_pos hv 3
  have room : 2*c+6*v+9 < X := by dsimp [X]; omega
  rintro ⟨p,pm,hp⟩ ⟨q,qm,hq⟩
  obtain ⟨pl,pu⟩ := mem_Icc.mp pm
  obtain ⟨ql,qu⟩ := mem_Icc.mp qm
  change X-(2*c+4*v+5+s)-v ≤ p at pl
  change p ≤ X-(2*c+4*v+5+s) at pu
  change X+(2*c+1+s) ≤ q at ql
  change q ≤ X+(2*c+1+s)+v at qu
  obtain ⟨i,hi⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨j,hj⟩ := hq.odd_of_ne_two (by omega)
  have evenX : X=2*(65536*v^3) := by dsimp [X]; ring
  let x := (q-(X+2*c+1))/2
  let y := (X-p-(2*c+4*v+5))/2
  have qeq : X+(2*c+2*x+1)=q := by dsimp [x]; omega
  have peq : X-(2*c+4*v+2*y+5)=p := by dsimp [y]; omega
  refine ⟨x,?_,y,?_,?_,?_⟩
  · dsimp [x]; omega
  · dsimp [y]; omega
  · exact peq.symm ▸ hp
  · exact qeq.symm ▸ hq

lemma gap_mass {p q v : ℕ} (hp : p.Prime) (hq : q.Prime)
    (next : ∀ n, p<n → n<q → ¬ n.Prime) :
    ((Ico p q).filter fun d => ¬ ∃ r ∈ Icc d (d+v), Nat.Prime r).card =
      q-p-v-1 := by
  classical
  have eqn : ((Ico p q).filter fun d => ¬ ∃ r ∈ Icc d (d+v), Nat.Prime r) =
      Ioo p (q-v) := by
    ext d
    simp only [mem_filter,mem_Ico,mem_Ioo]
    constructor
    · rintro ⟨⟨lo,hi⟩,miss⟩
      have ne : p ≠ d := by
        rintro rfl
        exact miss ⟨p,mem_Icc.mpr (by omega),hp⟩
      have endpt : d+v < q := by
        by_contra! le
        exact miss ⟨q,mem_Icc.mpr ⟨hi.le,le⟩,hq⟩
      omega
    · rintro ⟨lo,hi⟩
      refine ⟨⟨lo.le,by omega⟩,?_⟩
      rintro ⟨r,hr,pr⟩
      obtain ⟨lower,upper⟩ := mem_Icc.mp hr
      exact next r (by omega) (by omega) pr
  rw [eqn,Nat.card_Ioo]
  omega

lemma gap_sum (P : ℕ → ℕ) (n v : ℕ) (inc : StrictMono P)
    (hp : ∀ i ≤ n, (P i).Prime)
    (next : ∀ i < n, ∀ r, P i<r → r<P (i+1) → ¬r.Prime) :
    ((Ico (P 0) (P n)).filter fun d => ¬ ∃ r ∈ Icc d (d+v), Nat.Prime r).card =
      ∑ i ∈ range n, (P (i+1)-P i-v-1) := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    have old := ih (fun i hi => hp i (by omega)) (fun i hi => next i (by omega))
    have step := gap_mass (v:=v) (hp n (by omega)) (hp (n+1) (by omega)) (next n (by omega))
    rw [← Ico_union_Ico_eq_Ico (inc.monotone (Nat.zero_le n)) (inc.monotone (Nat.le_succ n)),
      filter_union,card_union_of_disjoint,old,step,sum_range_succ]
    exact (Ico_disjoint_Ico_consecutive _ _ _).mono (filter_subset _ _) (filter_subset _ _)

lemma localized_gap_energy (A : Finset ℕ) (f P : ℕ → ℕ) (n v : ℕ)
    (one : Set.InjOn f (A : Set ℕ)) (inside : ∀ d∈A, f d∈Ico (P 0) (P n))
    (inc : StrictMono P) (hp : ∀ i ≤ n, (P i).Prime)
    (next : ∀ i < n, ∀ r, P i<r → r<P (i+1) → ¬r.Prime) :
    4*(v+1)*(A.filter fun d => ¬ ∃ r ∈ Icc (f d) (f d+v), Nat.Prime r).card ≤
      ∑ i ∈ range n, (P (i+1)-P i)^2 := by
  classical
  have incard : (A.filter fun d => ¬ ∃ r ∈ Icc (f d) (f d+v), Nat.Prime r).card ≤
      ((Ico (P 0) (P n)).filter fun d => ¬ ∃ r ∈ Icc d (d+v), Nat.Prime r).card := by
    apply card_le_card_of_injOn f
    · intro d hd
      obtain ⟨da,miss⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨inside d da,miss⟩
    · exact one.mono (filter_subset _ _)
  apply (Nat.mul_le_mul_left (4*(v+1)) incard).trans
  rw [gap_sum P n v inc hp next,mul_sum]
  apply sum_le_sum
  intro i _
  let d := P (i+1)-P i
  change 4*(v+1)*(d-v-1) ≤ d^2
  by_cases small : d≤v+1
  · simp [show d-v-1=0 by omega]
  · have h : d-v-1+(v+1)=d := by omega
    have basic := sq_nonneg ((d:ℤ)-2*((v:ℤ)+1))
    zify at h ⊢
    nlinarith only [basic,congrArg (fun z : ℤ => z*(v+1)) h]

/-- Clipping to a prescribed range includes the partial first and last gaps. -/
lemma clipped_gaps (A B : ℕ) (P : ℕ → ℕ) (n v : ℕ) (inc : StrictMono P)
    (hp : ∀ i ≤ n, (P i).Prime)
    (next : ∀ i < n, ∀ r, P i<r → r<P (i+1) → ¬r.Prime) :
    (((Ico (P 0) (P n)) ∩ Ico A B).filter fun d => ¬ ∃ r ∈ Icc d (d+v), Nat.Prime r).card =
      ∑ i ∈ range n, (min B (P (i+1)-v)-max A (P i+1)) := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    have old := ih (fun i hi => hp i (by omega)) (fun i hi => next i (by omega))
    have segment :
        (((Ico (P n) (P (n+1))) ∩ Ico A B).filter
          fun d => ¬ ∃ r ∈ Icc d (d+v), Nat.Prime r) =
        Ico (max A (P n+1)) (min B (P (n+1)-v)) := by
      ext d
      simp only [mem_filter,mem_inter,mem_Ico, max_le_iff,lt_min_iff]
      constructor
      · rintro ⟨⟨⟨lo,hi⟩,ab⟩,miss⟩
        have ne : P n≠d := by
          intro eq
          exact miss ⟨P n,mem_Icc.mpr (by omega),hp n (by omega)⟩
        have endpt : d+v < P (n+1) := by
          by_contra! le
          exact miss ⟨P (n+1),mem_Icc.mpr ⟨hi.le,le⟩,hp (n+1) (by omega)⟩
        omega
      · rintro ⟨lo,hi⟩
        refine ⟨by omega,?_⟩
        rintro ⟨r,hr,prime⟩
        obtain ⟨l,u⟩ := mem_Icc.mp hr
        exact next n (by omega) r (by omega) (by omega) prime
    rw [← Ico_union_Ico_eq_Ico (inc.monotone (Nat.zero_le n)) (inc.monotone (Nat.le_succ n)),
      union_inter_distrib_right,filter_union,card_union_of_disjoint,old,segment,Nat.card_Ico,sum_range_succ]
    exact (Ico_disjoint_Ico_consecutive _ _ _).mono
      ((filter_subset _ _).trans inter_subset_left) ((filter_subset _ _).trans inter_subset_left)

set_option maxRecDepth 3000 in
/-- Lucas certification with modular repeated squaring, adapted from the merged
primary pseudoperfect number proof by @ivillar (Erdős 313, R1.H2.R1.H1). -/
lemma lucas_factors (p a : ℕ) (l : List ℕ) (hl : ∀ q ∈ l, q.Prime) :
    let pm := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun _ f e => (if e%2=1 then a else 1)*f (e/2)^2%p)
    (1 < p ∧ p < 2^128 ∧ l.prod^128%(p-1)=0 ∧ pm 128 (p-1)=1 ∧
      l.all (fun q => pm 128 ((p-1)/q) != 1)) → p.Prime := by
  intro pm data
  obtain ⟨hp,cap,divides,one,rest⟩ := data
  have modEq (f e : ℕ) (he : e < 2^f) : pm f e ≡ a^e [MOD p] := by
    induction f generalizing e with
    | zero =>
      obtain rfl : e=0 := by simpa using he
      rfl
    | succ f ih =>
      have ih' := ih (e/2) (by rw [pow_succ] at he; omega)
      have bit : (if e%2=1 then a else 1) ≡ a^(e%2) [MOD p] := by
        rcases Nat.mod_two_eq_zero_or_one e with h|h <;> simp [h] <;> rfl
      rw [show a^e=a^(e%2)*(a^(e/2))^2 by rw [←pow_mul,←pow_add,Nat.mul_comm (e/2) 2,Nat.mod_add_div]]
      exact (Nat.mod_modEq _ _).trans (bit.mul (ih'.pow 2))
  have val (e : ℕ) (he : e ≤ p-1) : (a : ZMod p)^e=1 ↔ pm 128 e=1 := by
    rw [← Nat.cast_pow,← Nat.cast_one,ZMod.natCast_eq_natCast_iff',
      ← modEq 128 e (by omega),Nat.one_mod_eq_one.mpr (by omega)]
    change (_%p)%p=1 ↔ _%p=1
    rw [Nat.mod_mod]
  apply lucas_primality p a ((val _ le_rfl).mpr one)
  intro q prime dq
  obtain ⟨r,mem,dr⟩ := (Prime.dvd_prod_iff prime.prime).mp
    (prime.dvd_of_dvd_pow (dq.trans (Nat.dvd_of_mod_eq_zero divides)))
  rw [(Nat.prime_dvd_prime_iff_eq prime (hl r mem)).mp dr,Ne,val _ (Nat.div_le_self _ _)]
  simpa using List.all_eq_true.mp rest r mem


set_option maxRecDepth 3000 in
/-- A pair in the quotient t=2^31 box at k=111. -/
lemma concrete_box :
    ∃ a b u t r : ℕ, let M := 2^(111+1)
      (0<M ∧ a<M ∧ a=b+4+2*u ∧ (a-1)*(b+1)=2*M*t+r ∧
        (u+t)*b≤r ∧ r+(u+t+1)*a<M) ∧
      2*M-a=10384593717064932890577822977622017 ∧ 2*M+b=10384593717074377623544139469815809 ∧ (2*M-a).Prime ∧ (2*M+b).Prime := by
  have hp : Nat.Prime 10384593717064932890577822977622017 :=
    lucas_factors _ 3 [2, 7, 757, 20807, 3326663, 8401087, 12855883] (by norm_num) (by decide +kernel)
  have hq : Nat.Prime 10384593717074377623544139469815809 :=
    lucas_factors _ 14 [2, 3, 11, 401, 5351, 9133, 65269, 339679, 920971] (by norm_num) (by decide +kernel)
  let v : ℕ := 2^32
  obtain ⟨u,r,ok⟩ := box_window (v:=v) (t:=2147483648) (x:=1144127492) (y:=3988914177)
    (by decide) (by decide) (by decide) (by decide)
  have root : (32768*v^3*2147483648+8192*v^3).sqrt=2361183241572261560316 :=
    Nat.le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt'.2 (by decide))) (Nat.le_sqrt'.2 (by decide))
  rw [root] at ok
  let a := 2*2361183241572261560316+4*v+2*3988914177+5
  let b := 2*2361183241572261560316+2*1144127492+1
  have base : (2:ℕ)^(111+1)=65536*v^3 := by decide
  have lp : 2*(2:ℕ)^(111+1)-a=10384593717064932890577822977622017 := by decide
  have rq : 2*(2:ℕ)^(111+1)+b=10384593717074377623544139469815809 := by decide
  exact ⟨a,b,u,2147483648,r,base.symm ▸ ok,lp,rq,lp.symm ▸ hp,rq.symm ▸ hq⟩

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R1.H2 := by
  classical
  intro left right K
  obtain ⟨J,hr⟩ := right
  obtain ⟨j,hj,hl⟩ := left (max J K)
  have hrj := hr j ((le_max_left J K).trans hj)
  let v := 2^j
  let X := 131072*v^3
  let L := (range (528*v^2)).filter fun d => ¬ ∃ p ∈ Icc (X-d-v) (X-d), Nat.Prime p
  let R := (range (528*v^2)).filter fun d => ¬ ∃ q ∈ Icc (X+d) (X+d+v), Nat.Prime q
  change 2*L.card < v^2 at hl
  change 2*R.card ≤ v^2 at hrj
  have hv : 0<v := Nat.two_pow_pos _
  obtain ⟨t,ht,s,hs,good⟩ := select_packed v hv L R (by omega)
  let c := (32768*v^3*t+8192*v^3).sqrt
  have cb : c ≤ 256*v^2 := center_bound hv ht
  have grow : v ≤ v^2 := by nlinarith only [Nat.mul_le_mul_left v hv]
  let dl := 2*c+4*v+5+s
  let dr := 2*c+1+s
  change dl ∉ L ∧ dr ∉ R at good
  have dlmem : dl ∈ range (528*v^2) := mem_range.mpr (by dsimp [dl]; omega)
  have drmem : dr ∈ range (528*v^2) := mem_range.mpr (by dsimp [dr]; omega)
  have lp : ∃ p ∈ Icc (X-dl-v) (X-dl), Nat.Prime p := by
    by_contra h
    exact good.1 (mem_filter.mpr ⟨dlmem,h⟩)
  have rp : ∃ q ∈ Icc (X+dr) (X+dr+v), Nat.Prime q := by
    by_contra h
    exact good.2 (mem_filter.mpr ⟨drmem,h⟩)
  obtain ⟨x,hx,y,hy,hp,hq⟩ := prime_box hv ht hs lp rp
  obtain ⟨u,r,arithmetic⟩ := box_window hv ht hx hy
  have dyadic : 2^(3*j+15+1)=65536*v^3 := by
    dsimp [v]
    rw [show 3*j+15+1=16+j*3 by omega, pow_add, pow_mul]
    rfl
  have jk := (le_max_right J K).trans hj
  refine ⟨3*j+15,2*c+4*v+2*y+5,2*c+2*x+1,u,t,r,by omega,?_,?_,?_⟩
  · simpa only [dyadic] using arithmetic
  · simpa only [dyadic, ← Nat.mul_assoc, c] using hp
  · simpa only [dyadic, ← Nat.mul_assoc, c] using hq

end OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R1_H2_R1
