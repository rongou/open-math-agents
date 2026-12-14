import OMAStatements.S_oeis_a300844

/-!
# Simultaneous local universality of Sun's two constrained four-square systems

For every nonnegative target and every positive modulus, both systems have
simultaneous solutions in nonnegative integers, with x a square and w positive.
The same x occurs in the ordinary four-square sum and the weighted-square
congruence. Eight dyadic seeds cover primitive 2-adic targets. For odd prime
divisors of the target, Chevalley–Warning supplies simultaneous zeros of the
two diagonal quadrics. Their smooth lifting keeps x fixed at zero or one.
Fourteen explicit seeds handle exceptional odd primes for the two pencils.
A binary norm handles unit targets, and the Chinese remainder theorem glues
the roots and coordinates. For 16-free targets the remaining issue is
finding small representatives of nonempty congruence fibers.

Conjectures by Zhi-Wei Sun, source OEIS A300844. Registered formalization by
@azmiozgen. The earlier PR #39793 separated the two original assertions.
The modular existence and bounded-representative criteria here are independent.
-/

namespace SunLocalFourSquares

/-- Every 2-adic unit congruent to one modulo eight has a square root at
all finite precisions. The error quotient is carried through the lift. -/
theorem unit_square_lift (b : ℤ) (k : ℕ) : ∃ a d : ℤ,
    1+8*b = (2*a+1)^2 + 2^(k+3)*d := by
  induction k with
  | zero => exact ⟨0,b,by ring⟩
  | succ k ih =>
    obtain ⟨a,d,h⟩ := ih
    refine ⟨a+2^(k+1)*d,-a*d-2^k*d^2,?_⟩
    rw [h]
    simp only [pow_succ]
    ring

/-- Lift the free square of a fixed integral witness at any 2-power modulus. -/
theorem free_square {n c s : ℤ} (h : n ≡ c+s^2 [ZMOD 8*s^2]) (k : ℕ) :
    ∃ w : ℤ, c+w^2 ≡ n [ZMOD 2^k] := by
  obtain ⟨d,hd⟩ := Int.modEq_iff_add_fac.mp h.symm
  obtain ⟨a,t,ht⟩ := unit_square_lift d k
  refine ⟨s*(2*a+1), Int.modEq_iff_add_fac.mpr ⟨8*s^2*t,?_⟩⟩
  calc
    n = c+s^2*(1+8*d) := by rw [hd]; ring
    _ = _ := by rw [ht,pow_add]; ring

/-- For both quadratic weight conditions, the stored vector records the
first square coordinate's root, y, z and the exact auxiliary square root. -/
private def seeds (second : Bool) : Fin 8 → ℕ × ℕ × ℕ × ℕ :=
  if second then ![(0,1,1,35),(0,2,2,70),(0,6,16,450),(1,1,6,163),
                   (0,3,8,225),(0,3,62,1665),(1,1,1,37),(0,22,12,590)]
  else ![(0,0,1,28),(0,5,2,119),(1,1,1,37),(0,0,2,56),
         (0,1,1,35),(0,2,2,70),(1,1,2,61),(0,6,20,574)]

private def start (v : ℕ × ℕ × ℕ × ℕ) : ℕ := v.1^4+v.2.1^2+v.2.2.1^2

private def weight (second : Bool) (x y z : ℕ) : ℕ :=
  144*x^2+(if second then 505 else 441)*y^2+(if second then 720 else 784)*z^2

theorem seed_weights : ∀ (b : Bool) (i : Fin 8), let v := seeds b i
    weight b (v.1^2) v.2.1 v.2.2.1 = v.2.2.2^2 := by decide +kernel

theorem seed_cover : ∀ (b : Bool) (r : Fin 128), r.val%16 ≠ 0 →
    ∃ (i : Fin 8) (j : Fin 3), let s : ℤ := 2^j.val
    (r.val : ℤ) ≡ (start (seeds b i):ℤ)+s^2 [ZMOD 8*s^2] := by decide +kernel

/-- If 16 does not divide n, one of eight exact triples per form suffices
at every 2-power precision, varying only the free fourth coordinate. -/
theorem primitive_dyadic (b : Bool) (n : ℕ) (hn : n%16 ≠ 0) :
    ∃ i : Fin 8, ∀ k : ℕ, ∃ w : ℤ, (start (seeds b i):ℤ)+w^2 ≡ n [ZMOD 2^k] := by
  let r : Fin 128 := ⟨n%128,Nat.mod_lt _ (by decide)⟩
  obtain ⟨i,j,h⟩ := seed_cover b r (by dsimp [r]; omega)
  refine ⟨i,fun k => free_square (s:=(2:ℤ)^j.val) ?_ k⟩
  apply Int.ModEq.trans _ h
  have divides : (8:ℤ)*((2:ℤ)^j.val)^2 ∣ 128 := by fin_cases j <;> decide
  apply Int.ModEq.of_dvd divides
  change (n:ℤ) ≡ ((n%128:ℕ):ℤ) [ZMOD 128]
  exact_mod_cast (Nat.mod_modEq n 128).symm

end SunLocalFourSquares

namespace SunLocalFourSquares

theorem all_dyadic (b : Bool) (n : ℕ) : ∃ u y z t : ℕ,
    weight b (u^2) y z = t^2 ∧ ∀ k : ℕ, ∃ w : ℤ,
    (u:ℤ)^4 + y^2 + z^2 + w^2 ≡ n [ZMOD 2^k] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · subst n
      exact ⟨0,0,0,0,by simp [weight],fun k => ⟨0,by simp⟩⟩
    by_cases hd : n%16=0
    · have eq : n=16*(n/16) := by omega
      obtain ⟨u,y,z,t,ht,hw⟩ := ih (n/16) (Nat.div_lt_self (by omega) (by decide))
      refine ⟨2*u,4*y,4*z,4*t,?_,?_⟩
      · unfold weight at ht ⊢
        calc
          _ = 16*(144*(u^2)^2+(if b then 505 else 441)*y^2+(if b then 720 else 784)*z^2) := by ring
          _ = _ := by rw [ht]; ring
      · intro k
        obtain ⟨w,h⟩ := hw k
        refine ⟨4*w,?_⟩
        have he : (n:ℤ) = 16*((n/16:ℕ):ℤ) := by exact_mod_cast eq
        convert h.mul_left 16 using 1 <;> push_cast <;> first | ring | exact he
    · obtain ⟨i,h⟩ := primitive_dyadic b n hd
      let v := seeds b i
      refine ⟨v.1,v.2.1,v.2.2.1,v.2.2.2,seed_weights b i,?_⟩
      intro k
      obtain ⟨w,hw⟩ := h k
      exact ⟨w,by simpa only [start,Nat.cast_add,Nat.cast_pow] using hw⟩

end SunLocalFourSquares

namespace SunLocalFourSquares
open Finset MvPolynomial

/-- Two diagonal quadratic forms on five variables over a prime field
always have a common nonzero zero. -/
theorem common_quadric {p : ℕ} [Fact p.Prime] (a b : Fin 5 → ZMod p) :
    ∃ v : Fin 5 → ZMod p, v ≠ 0 ∧ (∑ i, a i * (v i)^2)=0 ∧ (∑ i, b i * (v i)^2)=0 := by
  classical
  let Q (c : Fin 5 → ZMod p) : MvPolynomial (Fin 5) (ZMod p) := ∑ i, C (c i)*(X i)^2
  have deg (c : Fin 5 → ZMod p) : (Q c).totalDegree ≤ 2 := by
    apply totalDegree_finsetSum_le
    intro i _
    have bd := totalDegree_mul (C (c i) : MvPolynomial (Fin 5) (ZMod p)) ((X i)^2)
    have hX : ((X i)^2 : MvPolynomial (Fin 5) (ZMod p)).totalDegree = 2 :=
      totalDegree_X_pow i 2
    rw [totalDegree_C, hX] at bd
    exact bd

  have ev (v c : Fin 5 → ZMod p) : eval v (Q c) = ∑ i, c i*(v i)^2 := by simp [Q]
  have divides := char_dvd_card_solutions_of_add_lt p (f₁:=Q a) (f₂:=Q b)
    (by simp only [Fintype.card_fin]; have := deg a; have := deg b; omega)
  by_contra! h
  let S := {v : Fin 5 → ZMod p // eval v (Q a) = 0 ∧ eval v (Q b) = 0}
  let z : S := ⟨0,by rw [ev,ev]; simp⟩
  have unique : Fintype.card S=1 := Fintype.card_eq_one_iff.mpr ⟨z,fun v => by
    apply Subtype.ext
    by_contra hn
    have bad := h v.val hn
    have h1 := v.property.1; have h2 := v.property.2
    rw [ev] at h1 h2
    exact (bad h1) h2⟩
  change p ∣ Fintype.card S at divides
  rw [unique] at divides
  exact (Fact.out : p.Prime).not_dvd_one divides

end SunLocalFourSquares

namespace SunLocalFourSquares
open Finset

/-- A nonzero common zero of a nonsingular pencil of two diagonal quadrics
still has two independent Jacobian columns after its first coordinate is fixed. -/
theorem live_pair {K : Type*} [Field K] (a b v : Fin 5 → K) (a0 : a 0 ≠ 0)
    (separate : ∀ i j, i ≠ j → a i*b j-a j*b i ≠ 0)
    (nonzero : v ≠ 0) (ha : (∑ i, a i*(v i)^2)=0) (hb : (∑ i, b i*(v i)^2)=0) :
    ∃ i j : Fin 5, i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j ∧ v i ≠ 0 ∧ v j ≠ 0 := by
  classical
  obtain ⟨i,hi,hv⟩ : ∃ i, i ≠ 0 ∧ v i ≠ 0 := by
    by_contra! h
    have single : (∑ j, a j*(v j)^2)=a 0*(v 0)^2 :=
      sum_eq_single 0 (fun j _ hj => by simp [h j hj]) (by simp)
    have hzero : v 0=0 := by rw [single] at ha; simpa [a0] using ha
    exact nonzero (funext (fun j => by by_cases he : j=0 <;> simp_all))
  have elim : (∑ j, (a 0*b j-a j*b 0)*(v j)^2)=0 := by
    calc
      _ = a 0*(∑ j, b j*(v j)^2)-b 0*(∑ j, a j*(v j)^2) := by
        rw [mul_sum,mul_sum,←sum_sub_distrib]; apply sum_congr rfl; intros; ring
      _ = 0 := by rw [ha,hb]; ring
  by_contra! no
  have single : (∑ j, (a 0*b j-a j*b 0)*(v j)^2) = (a 0*b i-a i*b 0)*(v i)^2 := by
    apply sum_eq_single i
    · intro j _ hji
      by_cases hz : j=0
      · simp [hz]
      · have hvj : v j = 0 := no i j hi hz hji.symm hv
        simp [hvj]
    · simp
  exact (mul_ne_zero (separate 0 i hi.symm) (pow_ne_zero 2 hv)) (single.symm.trans elim)

end SunLocalFourSquares

namespace SunLocalFourSquares
open Finset

/-- Diagonal quadratic and bilinear expressions over any commutative ring. -/
private def diagonal {R : Type*} [CommRing R] (a x : Fin 5 → R) : R := ∑ i, a i*(x i)^2

private def polar {R : Type*} [CommRing R] (a x h : Fin 5 → R) : R := ∑ i, 2*a i*x i*h i

theorem quadratic_expansion {R : Type*} [CommRing R] (a x h : Fin 5 → R) (s : R) :
    diagonal a (fun i => x i+s*h i) = diagonal a x + s*polar a x h + s^2*diagonal a h := by
  unfold diagonal polar
  rw [mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intros
  ring

/-- The elementary two-by-two correction used at each lifting step. -/
theorem polar_solution {K : Type*} [Field K] (a b x : Fin 5 → K) (i j : Fin 5)
    (hi : i ≠ 0) (hj : j ≠ 0) (hne : i ≠ j)
    (det : (2*a i*x i)*(2*b j*x j)-(2*a j*x j)*(2*b i*x i) ≠ 0) (e f : K) :
    ∃ h : Fin 5 → K, h 0 = 0 ∧ polar a x h = e ∧ polar b x h = f := by
  classical
  let A := 2*a i*x i; let B := 2*a j*x j
  let C := 2*b i*x i; let D := 2*b j*x j
  let y := (D*e-B*f)/(A*D-B*C)
  let z := (A*f-C*e)/(A*D-B*C)
  have hd : A*D-B*C ≠ 0 := det
  let h : Fin 5 → K := fun l => (if l=i then y else 0)+(if l=j then z else 0)
  have val (c : Fin 5 → K) : polar c x h=2*c i*x i*y+2*c j*x j*z := by
    simp [h,polar,mul_add,sum_add_distrib,mul_ite]
  refine ⟨h,by simp [h,hi.symm,hj.symm],?_,?_⟩
  · rw [val]; change A*y+B*z=e; dsimp only [y,z]; rw [←mul_div_assoc,←mul_div_assoc,←add_div]; apply (div_eq_iff hd).mpr; ring
  · rw [val]; change C*y+D*z=f; dsimp only [y,z]; rw [←mul_div_assoc,←mul_div_assoc,←add_div]; apply (div_eq_iff hd).mpr; ring

end SunLocalFourSquares

namespace SunLocalFourSquares

theorem raise_precision {p : ℕ} [Fact p.Prime] (a b x : Fin 5 → ℤ) (m n : ℤ)
    (ha : diagonal a x ≡ m [ZMOD p]) (hb : diagonal b x ≡ n [ZMOD p])
    (solve : ∀ e f : ZMod p, ∃ h : Fin 5 → ZMod p, h 0=0 ∧
      polar (fun i => (a i : ZMod p)) (fun i => (x i : ZMod p)) h=e ∧
      polar (fun i => (b i : ZMod p)) (fun i => (x i : ZMod p)) h=f) (k : ℕ) :
    ∃ v : Fin 5 → ℤ, v 0=x 0 ∧ (∀ i, (v i : ZMod p)=(x i : ZMod p)) ∧
       diagonal a v ≡ m [ZMOD (p:ℤ)^(k+1)] ∧ diagonal b v ≡ n [ZMOD (p:ℤ)^(k+1)] := by
  induction k with
  | zero => exact ⟨x,rfl,fun i => rfl,by simpa using ha,by simpa using hb⟩
  | succ k ih =>
    obtain ⟨v,hv,hr,ham,hbn⟩ := ih
    obtain ⟨e,he⟩ := Int.modEq_iff_add_fac.mp ham
    obtain ⟨f,hf⟩ := Int.modEq_iff_add_fac.mp hbn
    obtain ⟨H,h0,h1,h2⟩ := solve e f
    let h : Fin 5 → ℤ := fun i => ((H i).val:ℤ)
    let M : ℤ := (p:ℤ)^(k+1)
    have liftH (i : Fin 5) : (h i : ZMod p)=H i := by simp [h]
    have lift0 : h 0=0 := by simp [h,h0]
    have castM : (M : ZMod p)=0 := by simp [M]
    have cpolar (c : Fin 5 → ℤ) : ((polar c v h:ℤ):ZMod p)=
        polar (fun i => (c i : ZMod p)) (fun i => (x i : ZMod p)) H := by
      simp [polar,Int.cast_sum,hr,liftH]
    have step (c : Fin 5 → ℤ) (t E : ℤ) (eqt : t=diagonal c v+M*E)
        (cc : polar (fun i => (c i : ZMod p)) (fun i => (x i : ZMod p)) H=(E:ZMod p)) :
        diagonal c (fun i => v i+M*h i) ≡ t [ZMOD (p:ℤ)^(k+1+1)] := by
      obtain ⟨q,hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp ((cpolar c).trans cc)
      apply Int.modEq_iff_dvd.mpr
      refine ⟨q-(p:ℤ)^k*diagonal c h,?_⟩
      rw [eqt,quadratic_expansion]
      change E-polar c v h=(p:ℤ)*q at hq
      have hE : E=polar c v h+(p:ℤ)*q := by omega
      rw [hE]
      dsimp only [M]
      ring
    exact ⟨fun i => v i+M*h i,by simp [lift0,hv],fun i => by simp [castM,hr],
      step a m e he h1,step b n f hf h2⟩

end SunLocalFourSquares

namespace SunLocalFourSquares
open Polynomial

theorem binary_residue {p : ℕ} [hp : Fact p.Prime] (odd : p%2=1)
    (hn : (2:ZMod p) ≠ 0) (t : ZMod p) : ∃ w y : ZMod p, w^2+2*y^2=t := by
  let f : (ZMod p)[X] := X^2
  let g : (ZMod p)[X] := C 2*X^2-C t
  have dg : (C (2:ZMod p) * X^2).degree = 2 := degree_C_mul_X_pow 2 hn
  obtain ⟨w,y,h⟩ := FiniteField.exists_root_sum_quadratic (f:=f) (g:=g) (degree_X_pow 2)
    (by dsimp [g]; rw [degree_sub_C (by rw [dg]; decide),dg])
    (by rw [ZMod.card,odd])
  exact ⟨w,y,by simpa [f,g,←add_sub_assoc,sub_eq_zero] using h⟩

private def unitA : Fin 5 → ℤ := ![0,1,2,0,0]
private def unitB : Fin 5 → ℤ := ![0,0,0,1,0]

theorem binary_unit {p : ℕ} [hp : Fact p.Prime] (odd : p%2=1)
    (two : (2:ZMod p) ≠ 0) (t : ℤ) (ht : (t:ZMod p) ≠ 0) (k : ℕ) :
    ∃ w y : ℤ, w^2+2*y^2 ≡ t [ZMOD (p:ℤ)^(k+1)] := by
  obtain ⟨w,y,he⟩ := binary_residue odd two (t:ZMod p)
  let x : Fin 5 → ℤ := ![0,w.val,y.val,1,0]
  have ha : diagonal unitA x ≡ t [ZMOD p] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
    simpa [diagonal,Fin.sum_univ_succ,unitA,x] using he
  have hb : diagonal unitB x ≡ 1 [ZMOD p] := by simp [diagonal,Fin.sum_univ_succ,unitB,x]
  obtain ⟨v,_,_,h,_⟩ := raise_precision unitA unitB x t 1 ha hb (fun e f => by
    by_cases hw : w=0
    · have hy : y≠0 := by rintro rfl; simp [hw] at he; exact ht he.symm
      apply polar_solution _ _ _ 2 3 (by decide) (by decide) (by decide) _ e f
      simpa [unitA,unitB,x,two,hy]
    · apply polar_solution _ _ _ 1 3 (by decide) (by decide) (by decide) _ e f
      simpa [unitA,unitB,x,two,hw]) k
  exact ⟨v 1,v 2,by simpa [diagonal,Fin.sum_univ_succ,unitA] using h⟩

end SunLocalFourSquares

namespace SunLocalFourSquares
open Finset

private def coeffA : Fin 5 → ℤ := ![1,1,1,1,0]
private def coeffB (b : Bool) : Fin 5 → ℤ := ![144,if b then 505 else 441,if b then 720 else 784,0,-1]

private def seed (p : ℕ) (b : Bool) : Prop :=
  let a := fun i => ((coeffA i:ℤ):ZMod p)
  let c := fun i => ((coeffB b i:ℤ):ZMod p)
  ∃ v : Fin 5 → ZMod p, (v 0=0 ∨ v 0=1) ∧ diagonal a v=0 ∧ diagonal c v=0 ∧
    ∃ i j, i≠0 ∧ j≠0 ∧ i≠j ∧ (2*a i*v i)*(2*c j*v j)-(2*a j*v j)*(2*c i*v i)≠0

theorem seed_from_separation {p : ℕ} [Fact p.Prime] (b : Bool) (two : (2:ZMod p)≠0)
    (sep : ∀ i j, i≠j →
      ((coeffA i:ZMod p)*(coeffB b j:ZMod p)-(coeffA j:ZMod p)*(coeffB b i:ZMod p))≠0) :
    seed p b := by
  let a := fun i => (coeffA i:ZMod p)
  let c := fun i => (coeffB b i:ZMod p)
  obtain ⟨v,hv,ha,hb⟩ := common_quadric a c
  obtain ⟨i,j,hi,hj,hd,vi,vj⟩ := live_pair a c v (by simp [a,coeffA]) sep hv ha hb
  let s := if v 0=0 then 1 else (v 0)⁻¹
  have hs : s≠0 := by by_cases h : v 0=0 <;> simp [s,h]
  let u : Fin 5 → ZMod p := fun l => s*v l
  have scale (d : Fin 5 → ZMod p) : diagonal d u = s^2*(∑ l,d l*(v l)^2) := by
    rw [mul_sum]; unfold diagonal; apply sum_congr rfl; intros; dsimp [u]; ring
  refine ⟨u,?_,by rw [scale a,ha,mul_zero],by rw [scale c,hb,mul_zero],i,j,hi,hj,hd,?_⟩
  · by_cases h : v 0=0
    · exact Or.inl (by simp [u,h])
    · exact Or.inr (by simp [u,s,h])
  · change (2*a i*u i)*(2*c j*u j)-(2*a j*u j)*(2*c i*u i)≠0
    have eq : (2*a i*u i)*(2*c j*u j)-(2*a j*u j)*(2*c i*u i) =
       (2*2)*(u i)*(u j)*(a i*c j-a j*c i) := by ring
    rw [eq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two two) (mul_ne_zero hs vi))
      (mul_ne_zero hs vj)) (sep i j hd)

private def commonMultiple : ℤ := (2*3*5*7*11*19*43*101)^10

private theorem divides_multiple (b : Bool) (i j : Fin 5) (h : i≠j) :
    coeffA i*coeffB b j-coeffA j*coeffB b i ∣ commonMultiple := by
  have audit : ∀ bu : Bool, ∀ r s : Fin 5, r≠s →
      coeffA r*coeffB bu s-coeffA s*coeffB bu r ∣ commonMultiple := by decide
  exact audit b i j h

theorem separation_of_unit {p : ℕ} (b : Bool) (hm : (commonMultiple:ZMod p)≠0)
    (i j : Fin 5) (h : i≠j) :
    ((coeffA i:ZMod p)*(coeffB b j:ZMod p)-(coeffA j:ZMod p)*(coeffB b i:ZMod p))≠0 := by
  obtain ⟨t,ht⟩ := divides_multiple b i j h
  intro zero
  apply hm
  simp [ht,zero]

end SunLocalFourSquares

namespace SunLocalFourSquares

private theorem seed3 (b : Bool) : seed 3 b := by
  cases b
  · exact ⟨![0,1,1,1,1],by decide,by decide,by decide,(1:Fin 5),(2:Fin 5),by decide,by decide,by decide,by decide⟩
  · exact ⟨![0,1,1,1,1],by decide,by decide,by decide,(1:Fin 5),(2:Fin 5),by decide,by decide,by decide,by decide⟩

private theorem seed5 (b : Bool) : seed 5 b := by
  cases b
  · exact ⟨![0,0,1,2,2],by decide,by decide,by decide,(2:Fin 5),(3:Fin 5),by decide,by decide,by decide,by decide⟩
  · exact ⟨![1,0,0,2,2],by decide,by decide,by decide,(3:Fin 5),(4:Fin 5),by decide,by decide,by decide,by decide⟩

private theorem seed7 (b : Bool) : seed 7 b := by
  cases b
  · exact ⟨![1,0,2,3,2],by decide,by decide,by decide,(2:Fin 5),(4:Fin 5),by decide,by decide,by decide,by decide⟩
  · exact ⟨![0,1,2,3,2],by decide,by decide,by decide,(1:Fin 5),(2:Fin 5),by decide,by decide,by decide,by decide⟩

private theorem seed11 (b : Bool) : seed 11 b := by
  cases b
  · exact ⟨![0,1,1,3,2],by decide,by decide,by decide,(1:Fin 5),(2:Fin 5),by decide,by decide,by decide,by decide⟩
  · exact ⟨![0,1,1,3,2],by decide,by decide,by decide,(1:Fin 5),(2:Fin 5),by decide,by decide,by decide,by decide⟩

private theorem seed19 (b : Bool) : seed 19 b := by
  cases b
  · exact ⟨![0,1,1,6,3],by decide,by decide,by decide,(1:Fin 5),(2:Fin 5),by decide,by decide,by decide,by decide⟩
  · exact ⟨![0,1,1,6,3],by decide,by decide,by decide,(1:Fin 5),(2:Fin 5),by decide,by decide,by decide,by decide⟩

private theorem seed43 (b : Bool) : seed 43 b := by
  cases b
  · exact ⟨![0,1,1,16,8],by decide,by decide,by decide,(1:Fin 5),(2:Fin 5),by decide,by decide,by decide,by decide⟩
  · exact ⟨![0,1,1,16,8],by decide,by decide,by decide,(1:Fin 5),(3:Fin 5),by decide,by decide,by decide,by decide⟩

private theorem seed101 (b : Bool) : seed 101 b := by
  cases b
  · exact ⟨![0,0,1,10,28],by decide,by decide,by decide,(2:Fin 5),(3:Fin 5),by decide,by decide,by decide,by decide⟩
  · exact ⟨![0,0,1,10,35],by decide,by decide,by decide,(2:Fin 5),(3:Fin 5),by decide,by decide,by decide,by decide⟩

private theorem prime_ne_zero {p q : ℕ} [hp : Fact p.Prime] (hq : q.Prime) (h : p ≠ q) : (q : ZMod p) ≠ 0 := by
  intro hz
  exact h ((Nat.prime_dvd_prime_iff_eq hp.out hq).mp ((ZMod.natCast_eq_zero_iff q p).mp hz))

theorem seed_all_odd {p : ℕ} [Fact p.Prime] (odd : p≠2) (b : Bool) : seed p b := by
  by_cases e3 : p=3
  · subst p; exact seed3 b
  by_cases e5 : p=5
  · subst p; exact seed5 b
  by_cases e7 : p=7
  · subst p; exact seed7 b
  by_cases e11 : p=11
  · subst p; exact seed11 b
  by_cases e19 : p=19
  · subst p; exact seed19 b
  by_cases e43 : p=43
  · subst p; exact seed43 b
  by_cases e101 : p=101
  · subst p; exact seed101 b
  have u2 : (2:ZMod p)≠0 := by exact_mod_cast prime_ne_zero (q:=2) (by decide) odd
  have u3 : (3:ZMod p)≠0 := by exact_mod_cast prime_ne_zero (q:=3) (by decide) e3
  have u5 : (5:ZMod p)≠0 := by exact_mod_cast prime_ne_zero (q:=5) (by decide) e5
  have u7 : (7:ZMod p)≠0 := by exact_mod_cast prime_ne_zero (q:=7) (by decide) e7
  have u11 : (11:ZMod p)≠0 := by exact_mod_cast prime_ne_zero (q:=11) (by decide) e11
  have u19 : (19:ZMod p)≠0 := by exact_mod_cast prime_ne_zero (q:=19) (by decide) e19
  have u43 : (43:ZMod p)≠0 := by exact_mod_cast prime_ne_zero (q:=43) (by decide) e43
  have u101 : (101:ZMod p)≠0 := by exact_mod_cast prime_ne_zero (q:=101) (by decide) e101
  apply seed_from_separation b u2
  apply separation_of_unit b
  unfold commonMultiple
  push_cast
  convert pow_ne_zero 10 (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero u2 u3) u5) u7) u11) u19) u43) u101) using 1 <;> norm_num

end SunLocalFourSquares

namespace SunLocalFourSquares

/-- The same square root u enters the unweighted and weighted conditions. -/
private def localSolution (b : Bool) (n M : ℤ) : Prop :=
  ∃ u y z w t : ℤ, u^4+y^2+z^2+w^2 ≡ n [ZMOD M] ∧
    144*u^4+(if b then 505 else 441)*y^2+(if b then 720 else 784)*z^2 ≡ t^2 [ZMOD M]

theorem zero_class {p : ℕ} [hp : Fact p.Prime] (b : Bool) (s : seed p b)
    (n : ℤ) (hn : (n:ZMod p)=0) (k : ℕ) : localSolution b n ((p:ℤ)^(k+1)) := by
  obtain ⟨v,v0,va,vb,i,j,hi,hj,hd,det⟩ := s
  let x : Fin 5 → ℤ := fun l => ((v l).val:ℤ)
  have castx (l : Fin 5) : (x l:ZMod p)=v l := by simp [x]
  have res (d : Fin 5 → ℤ) :
      ((diagonal d x:ℤ):ZMod p)=diagonal (fun l => (d l:ZMod p)) v := by
    simp [diagonal,Int.cast_sum,castx]
  have ha : diagonal coeffA x ≡ n [ZMOD p] :=
    (ZMod.intCast_eq_intCast_iff _ _ p).mp ((res _).trans (va.trans hn.symm))
  have hb : diagonal (coeffB b) x ≡ 0 [ZMOD p] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ p).mp; rw [res,vb]; simp
  obtain ⟨u,hu,_,ha,hb⟩ := raise_precision coeffA (coeffB b) x n 0 ha hb (fun e f => by
    simp only [castx]
    exact polar_solution _ _ _ i j hi hj hd det e f) k
  have first : (u 0)^4=(u 0)^2 := by
    rw [hu]; rcases v0 with h|h
    · simp [x,h]
    · simp only [x,h,ZMod.val_one'' hp.out.ne_one,Nat.cast_one,one_pow]
  refine ⟨u 0,u 1,u 2,u 3,u 4,?_,?_⟩
  · rw [first]; simpa [diagonal,Fin.sum_univ_succ,coeffA,add_assoc] using ha
  · rw [first]
    have val : diagonal (coeffB b) u = 144*(u 0)^2+(if b then 505 else 441)*(u 1)^2+
        (if b then 720 else 784)*(u 2)^2-(u 4)^2 := by
      simp [diagonal,Fin.sum_univ_succ,coeffB]; ring
    rw [val] at hb
    convert hb.add_right ((u 4)^2) using 1 <;> ring

theorem odd_local {p : ℕ} [hp : Fact p.Prime] (odd : p≠2) (b : Bool) (n : ℤ) (k : ℕ) :
    localSolution b n ((p:ℤ)^(k+1)) := by
  by_cases hn : (n:ZMod p)=0
  · exact zero_class b (seed_all_odd odd b) n hn k
  · have hpodd := hp.out.eq_two_or_odd.resolve_left odd
    have two : (2:ZMod p)≠0 := by
      change ((2:ℕ):ZMod p) ≠ 0
      intro hz; exact odd ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp hz))
    obtain ⟨w,y,hw⟩ := binary_unit hpodd two n hn k
    refine ⟨0,y,y,w,35*y,?_,?_⟩
    · convert hw using 1 <;> ring
    · apply congrArg (fun X : ℤ => X % ((p:ℤ)^(k+1)))
      cases b <;> simp <;> ring

end SunLocalFourSquares

namespace SunLocalFourSquares

theorem glue_local (b : Bool) (n : ℤ) {m l : ℕ} (co : m.Coprime l)
    (left : localSolution b n m) (right : localSolution b n l) :
    localSolution b n (m*l:ℕ) := by
  obtain ⟨a,c,d,e,f,A,B⟩ := left
  obtain ⟨a',c',d',e',f',A',B'⟩ := right
  obtain ⟨s,hs⟩ := Int.mod_coprime co
  let g (x y : ℤ) := x+(m:ℤ)*s*(y-x)
  have h1 (x y : ℤ) : g x y ≡ x [ZMOD m] := by
    dsimp [g]; rw [mul_assoc]; exact Int.modEq_add_fac_self
  have h2 (x y : ℤ) : g x y ≡ y [ZMOD l] := by
    have h := (hs.mul_right (y-x)).add_left x
    simpa [g] using h
  have poly {M : ℤ} (u v y z j q w k t h : ℤ) (hu : u ≡ v [ZMOD M]) (hy : y ≡ z [ZMOD M])
      (hj : j ≡ q [ZMOD M]) (hw : w ≡ k [ZMOD M]) (ht : t ≡ h [ZMOD M])
      (un : v^4+z^2+q^2+k^2 ≡ n [ZMOD M])
      (wt : 144*v^4+(if b then 505 else 441)*z^2+(if b then 720 else 784)*q^2 ≡ h^2 [ZMOD M]) :
      u^4+y^2+j^2+w^2 ≡ n [ZMOD M] ∧
      144*u^4+(if b then 505 else 441)*y^2+(if b then 720 else 784)*j^2 ≡ t^2 [ZMOD M] :=
    ⟨((((hu.pow 4).add (hy.pow 2)).add (hj.pow 2)).add (hw.pow 2)).trans un,
      ((((hu.pow 4).mul_left 144).add ((hy.pow 2).mul_left _)).add ((hj.pow 2).mul_left _)).trans
        (wt.trans (ht.pow 2).symm)⟩
  have L := poly _ _ _ _ _ _ _ _ _ _ (h1 a a') (h1 c c') (h1 d d') (h1 e e') (h1 f f') A B
  have R := poly _ _ _ _ _ _ _ _ _ _ (h2 a a') (h2 c c') (h2 d d') (h2 e e') (h2 f f') A' B'
  have prod {r s : ℤ} (L : r≡s [ZMOD m]) (R : r≡s [ZMOD l]) : r≡s [ZMOD (m*l:ℕ)] := by
    rw [Nat.cast_mul]; exact (Int.modEq_and_modEq_iff_modEq_mul (by simpa using co)).mp ⟨L,R⟩
  exact ⟨g a a',g c c',g d d',g e e',g f f',prod L.1 R.1,prod L.2 R.2⟩

theorem every_modulus (b : Bool) (n M : ℕ) (positive : 0<M) : localSolution b n M := by
  revert positive
  induction M using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => intro _; exact ⟨0,0,0,0,0,by simp [Int.ModEq],by simp [Int.ModEq]⟩
  | prime_pow p k hp hk =>
    intro _
    letI : Fact p.Prime := ⟨hp⟩
    by_cases he : p=2
    · subst p
      obtain ⟨u,y,z,t,h,hw⟩ := all_dyadic b n
      obtain ⟨w,h1⟩ := hw k
      refine ⟨u,y,z,w,t,by simpa using h1,?_⟩
      apply congrArg (fun X : ℤ => X % ((2^k:ℕ):ℤ))
      unfold weight at h
      push_cast
      have hv : (144:ℤ)*((u:ℤ)^2)^2+(if b then (505:ℤ) else 441)*(y:ℤ)^2+
          (if b then (720:ℤ) else 784)*(z:ℤ)^2=(t:ℤ)^2 := by
        cases b <;> exact_mod_cast h
      convert hv using 1 <;> ring
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      simpa using odd_local he b (n:ℤ) j
  | coprime a c ha hc h ac bc =>
    intro _
    exact glue_local b n h (ac (by omega)) (bc (by omega))

end SunLocalFourSquares

namespace SunLocalFourSquares

private def total (x y z w : ℕ) := x^2+y^2+z^2+w^2

/-- Both systems are locally solvable at every positive modulus using
nonnegative coordinates, a square first coordinate, and a positive last coordinate. -/
theorem natural_local (b : Bool) (n M : ℕ) (pos : 0<M) :
    ∃ u y z w t : ℕ, 0<w ∧ total (u^2) y z w ≡ n [MOD M] ∧
        weight b (u^2) y z ≡ t^2 [MOD M] := by
  obtain ⟨u,y,z,w,t,hs,ht⟩ := every_modulus b n M pos
  have sqn (a : ℤ) : ((a.natAbs:ℤ))^2 = a^2 := by rw [Int.natCast_natAbs,sq_abs]
  have inner : (u^2)^2=u^4 := by ring
  have fourth : (((u.natAbs:ℤ))^2)^2 = u^4 := by rw [sqn]; ring
  have shift : (w.natAbs+M:ℕ) ≡ w.natAbs [MOD M] := by simp [Nat.ModEq]
  have old : total (u.natAbs^2) y.natAbs z.natAbs w.natAbs ≡ n [MOD M] := by
    apply Int.natCast_modEq_iff.mp
    simpa only [total,Nat.cast_add,Nat.cast_pow, fourth,sqn,inner] using! hs
  refine ⟨u.natAbs,y.natAbs,z.natAbs,w.natAbs+M,t.natAbs,by omega,?_,?_⟩
  · exact ((shift.pow 2).add_left _).trans old
  · apply Int.natCast_modEq_iff.mp
    cases b <;> simpa only [weight,Bool.false_eq_true,if_false,if_true,Nat.cast_mul,
      Nat.cast_add,Nat.cast_ofNat,Nat.cast_pow,fourth,sqn,inner] using ht

end SunLocalFourSquares

namespace SunLocalFourSquares

private def allowed (b : Bool) (x y z : ℕ) := IsSquare x ∨ IsSquare (if b then y else 2*y) ∨ IsSquare z

private def exactWitness (b : Bool) (n : ℕ) := ∃ x y z w t : ℕ, allowed b x y z ∧
  (b=true → 0<w) ∧ total x y z w=n ∧ weight b x y z=t^2

private def bounded (b : Bool) (n : ℕ) := ∃ x y z w t : ℕ, allowed b x y z ∧ (b=true → 0<w) ∧
  total x y z w < 784*(n+1) ∧ t^2 < 784*(n+1) ∧
  total x y z w ≡ n [MOD 784*(n+1)] ∧ weight b x y z ≡ t^2 [MOD 784*(n+1)]

theorem no_wrap (b : Bool) (n : ℕ) : bounded b n ↔ exactWitness b n := by
  have bound (x y z w : ℕ) : weight b x y z ≤ 784*total x y z w := by
    cases b <;> simp [weight,total] <;> omega
  constructor
  · rintro ⟨x,y,z,w,t,hA,hW,hs,ht,sm,tm⟩
    have eq := Nat.ModEq.eq_of_lt_of_lt sm hs (by omega)
    have le := bound x y z w
    rw [eq] at le
    exact ⟨x,y,z,w,t,hA,hW,eq,Nat.ModEq.eq_of_lt_of_lt tm (by omega) ht⟩
  · rintro ⟨x,y,z,w,t,hA,hW,hs,ht⟩
    have le := bound x y z w
    rw [hs,ht] at le
    exact ⟨x,y,z,w,t,hA,hW,by omega,by omega,hs ▸ Nat.ModEq.refl _,ht ▸ Nat.ModEq.refl _⟩

theorem four_times_square (x : ℕ) (h : IsSquare x) : IsSquare (4*x) := by
  obtain ⟨r,hr⟩ := h
  exact ⟨2*r,by rw [hr]; ring⟩

theorem scale_exact (b : Bool) (n : ℕ) (h : exactWitness b n) : exactWitness b (16*n) := by
  obtain ⟨x,y,z,w,t,sq,wp,hs,ht⟩ := h
  refine ⟨4*x,4*y,4*z,4*w,4*t,?_,fun hb => by have := wp hb; omega,?_,?_⟩
  · unfold allowed at sq ⊢
    rcases sq with hx|hy|hz
    · exact Or.inl (four_times_square x hx)
    · right; left; convert four_times_square _ hy using 1 <;> cases b <;> simp <;> ring
    · exact Or.inr (Or.inr (four_times_square z hz))
  · rw [←hs]; unfold total; ring
  · rw [show (4*t)^2=16*t^2 by ring,←ht]; unfold weight; ring

theorem primitive_suffices (b : Bool) (h : ∀ n : ℕ, 0<n → ¬16∣n → bounded b n) :
    ∀ n : ℕ, 0<n → exactWitness b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hd : 16∣n
    · have eq := Nat.mul_div_cancel' hd
      rw [← eq]
      exact scale_exact b (n/16) (ih (n/16) (Nat.div_lt_self hn (by decide)) (by omega))
    · exact (no_wrap b n).mp (h n hn hd)

end SunLocalFourSquares

namespace OMA.R_oeis_a300844_R2
open SunLocalFourSquares

/-- In each primitive first-system congruence fiber, find representatives with both sizes below the modulus. -/
def H1 : Prop := ∀ n : ℕ, 0<n → ¬16∣n → ∃ x y z w t : ℕ,
  (IsSquare x ∨ IsSquare (2*y) ∨ IsSquare z) ∧
  x^2+y^2+z^2+w^2 < 784*(n+1) ∧ t^2 < 784*(n+1) ∧
  x^2+y^2+z^2+w^2 ≡ n [MOD 784*(n+1)] ∧
  144*x^2+441*y^2+784*z^2 ≡ t^2 [MOD 784*(n+1)]

/-- The positive-last-coordinate version for the second weight. -/
def H2 : Prop := ∀ n : ℕ, 0<n → ¬16∣n → ∃ x y z w t : ℕ,
  (IsSquare x ∨ IsSquare y ∨ IsSquare z) ∧ 0<w ∧
  x^2+y^2+z^2+w^2 < 784*(n+1) ∧ t^2 < 784*(n+1) ∧
  x^2+y^2+z^2+w^2 ≡ n [MOD 784*(n+1)] ∧
  144*x^2+505*y^2+720*z^2 ≡ t^2 [MOD 784*(n+1)]

theorem fiber1 : H1 ↔ ∀ n : ℕ, 0<n → ¬16∣n → bounded false n := by
  simp [H1,bounded,allowed,total,weight]
theorem fiber2 : H2 ↔ ∀ n : ℕ, 0<n → ¬16∣n → bounded true n := by
  simp [H2,bounded,allowed,total,weight]

theorem necessary (h : type_of% @OMA.S_oeis_a300844.main) : H1 ∧ H2 := by
  rw [fiber1,fiber2]
  constructor
  · intro n _ _
    obtain ⟨x,y,z,w,hs,sq,t,ht⟩ := h.1 n
    apply (no_wrap false n).mpr
    exact ⟨x,y,z,w,t,by simpa [allowed] using sq,by simp,hs,by
      calc
        weight false x y z=(12*x)^2+(21*y)^2+(28*z)^2 := by simp [weight]; ring
        _=t^2 := by rw [ht,pow_two]⟩
  · intro n hn _
    obtain ⟨x,y,z,w,hw,hs,sq,t,ht⟩ := h.2 n hn
    apply (no_wrap true n).mpr
    exact ⟨x,y,z,w,t,by simpa [allowed] using sq,fun _ => hw,hs,by simpa [weight,pow_two] using ht⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a300844.main := by
  intro h1 h2
  constructor
  · intro n
    by_cases hn : n=0
    · subst n; exact ⟨0,0,0,0,by decide,Or.inl ⟨0,rfl⟩,⟨0,rfl⟩⟩
    obtain ⟨x,y,z,w,t,ha,_,hs,ht⟩ := primitive_suffices false (fiber1.mp h1) n (by omega)
    exact ⟨x,y,z,w,hs,by simpa only [allowed,Bool.false_eq_true,if_false] using ha,
      t,by calc
        (12*x)^2+(21*y)^2+(28*z)^2 = weight false x y z := by simp [weight]; ring
        _=t*t := by rw [ht,pow_two]⟩
  · intro n hn
    obtain ⟨x,y,z,w,t,ha,hw,hs,ht⟩ := primitive_suffices true (fiber2.mp h2) n hn
    exact ⟨x,y,z,w,hw rfl,hs,by simpa only [allowed,if_true] using ha,
      t,by simpa only [weight,if_true,pow_two] using ht⟩

end OMA.R_oeis_a300844_R2
