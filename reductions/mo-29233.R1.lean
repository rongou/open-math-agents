import OMAStatements.S_mo_29233

/-!
This reduction proves the exact coefficient transfer from Zudilin's finite sum
to the two negative residue classes of the first Borwein polynomial. It expands
the twisted product in a triangular polynomial basis and adds the two cubic
twists. The two sign hypotheses are the finite-computation and analytic ranges
of Chen Wang, An analytic proof of the Borwein Conjecture, Adv. Math. 394
(2022), 108028, Theorem 12.1 and Section 13, doi:10.1016/j.aim.2021.108028.
The polynomial is also the one in the catalogue entry OEIS A265196.
-/

noncomputable section
namespace OMA.R_mo_29233_R1
open PowerSeries Finset OMA.S_mo_29233

/-- Finite sign checks in the range of Wang's Section 13. -/
def H1 : Prop := ∀ n k : ℕ, 1≤n → n≤7000 → k≤3*n^2 → ¬3∣k →
    (∏ j ∈ Finset.range n, (1-(Polynomial.X : Polynomial ℤ)^(3*j+1))*(1-Polynomial.X^(3*j+2))).coeff k ≤ 0

/-- The large-polynomial sign assertion of Wang's Theorem 12.1. -/
def H2 : Prop := ∀ n k : ℕ, 7000<n → k≤3*n^2 → ¬3∣k →
    (∏ j ∈ Finset.range n, (1-(Polynomial.X : Polynomial ℤ)^(3*j+1))*(1-Polynomial.X^(3*j+2))).coeff k ≤ 0

namespace Transfer
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
private theorem coefficient (n k : ℕ) :
    coeff k (P (n+1)) = if 3∣k then 0 else -((∏ j ∈ Finset.range (n+1), (1-(Polynomial.X : Polynomial ℤ)^(3*j+1))*(1-Polynomial.X^(3*j+2))).coeff k:ℚ) := by
  classical
  let fac {K : Type} [Field K] (q : K) (s m : ℕ) : K := ∏ j ∈ range m, (1-q^(s*(j+1)))
  let w {K : Type} [Field K] (q : K) (s r : ℕ) : K := q^(r^2)*fac q 1 (3*s+2*r)/(fac q 3 s*fac q 1 (2*r))
  let lin {K : Type} [Field K] (q v : K) (j : ℕ) : K := 1-q^j*v+q^(2*j+1)
  let basis {K : Type} [Field K] (q v : K) (r : ℕ) := ∏ j ∈ range r, lin q v j
  let product {K : Type} [Field K] (q v : K) (n : ℕ) := ∏ j ∈ range n, lin q v (3*j+1)
  have fac_succ {K : Type} [Field K] (q : K) (s m : ℕ) : fac q s (m+1)=fac q s m*(1-q^(s*(m+1))) := by
    exact prod_range_succ _ _
  have fac_ne {K : Type} [Field K] (q : K) (reg : ∀ k : ℕ, k≠0 → 1-q^k≠0) (s m : ℕ) (hs : s≠0) :
      fac q s m ≠ 0 := prod_ne_zero_iff.mpr fun j _ => reg _ (Nat.mul_ne_zero hs (by omega))
  have fac1 {K : Type} [Field K] (q : K) (m : ℕ) : fac q 1 (m+1)=fac q 1 m*(1-q^(m+1)) := by
    simpa only [one_mul] using fac_succ q 1 m
  have next_inner {K : Type} [Field K] (q : K) (reg : ∀ k : ℕ, k≠0 → 1-q^k≠0) (s r : ℕ) :
      w q (s+1) (r+1) =
       (1-q^(3*s+2*r+3))*(1-q^(3*s+4*r+6))*w q s (r+1) +
       q^(3*s+2*r+4)*w q (s+1) r := by
    unfold w
    rw [show 3*(s+1)+2*(r+1)=3*s+2*(r+1)+1+1+1 by omega,
        show 3*(s+1)+2*r=3*s+2*(r+1)+1 by omega,
        fac1 q (_+1+1),fac1 q (_+1),fac1 q (3*s+2*(r+1)),fac_succ q 3 s,
        show 2*(r+1)=2*r+1+1 by omega,fac1 q (2*r+1),fac1 q (2*r)]
    let c := q^(3*s+2*r+3)
    let u := q^(3*(s+1))
    let a := q^(2*r+1)
    let b := q^(2*r+1+1)
    have d1 : q^(3*s+(2*r+1+1)+1)=c := by rfl
    have d2 : q^(3*s+(2*r+1+1)+1+1)=u*a := by dsimp [u,a]; rw [←pow_add]; congr 1; omega
    have d3 : q^(3*s+(2*r+1+1)+1+1+1)=u*b := by dsimp [u,b]; rw [←pow_add]; congr 1; omega
    have d4 : q^(3*s+4*r+6)=u*a*b := by dsimp [u,a,b]; rw [←pow_add,←pow_add]; congr 1; omega
    have d5 : q^(3*s+2*r+4)=u*a := by dsimp [u,a]; rw [←pow_add]; congr 1; omega
    have sq : q^((r+1)^2) = q^(r^2)*a := by dsimp [a]; rw [←pow_add]; congr 1; ring
    rw [d1,d2,d3,d4,d5,sq]
    have F := fac_ne q reg 1 (2*r) (by decide)
    have G := fac_ne q reg 3 s (by decide)
    have U : 1-u≠0 := reg _ (by omega)
    have A : 1-a≠0 := reg _ (by omega)
    have B : 1-b≠0 := reg _ (by omega)
    rw [show q^(3*(s+1))=u from rfl,show q^(2*r+1)=a from rfl,
        show q^(2*r+1+1)=b from rfl,show q^(3*s+2*r+3)=c from rfl]
    field_simp [U,A,B,F,G]
    ring
  have next_bottom {K : Type} [Field K] (q : K) (reg : ∀ k : ℕ, k≠0 → 1-q^k≠0) (n : ℕ) :
      w q (n+1) 0 = (1-q^(3*n+1))*(1-q^(3*n+2))*w q n 0 := by
    simp only [w,mul_zero,add_zero,zero_pow (by decide : 2≠0),pow_zero,one_mul,
      show fac q 1 0=1 by simp [fac],mul_one]
    rw [show 3*(n+1)=3*n+1+1+1 by omega,fac1 q (_+1+1),fac1 q (_+1),fac1 q (3*n),
      fac_succ q 3 n, show 3*(n+1)=3*n+1+1+1 by omega]
    field_simp [fac_ne q reg 3 n (by decide),reg (3*n+1+1+1) (by omega)]
  have next_top {K : Type} [Field K] (q : K) (reg : ∀ k : ℕ, k≠0 → 1-q^k≠0) (n : ℕ) :
      w q 0 (n+1) = q^(2*n+1)*w q 0 n := by
    have diag (r : ℕ) : w q 0 r=q^(r^2) := by
      simp [w,fac_ne q reg 1 _ (by decide),show fac q 3 0=1 by simp [fac]]
    rw [diag,diag,←pow_add]; congr 1; ring
  have lin_step {K : Type} [Field K] (q v : K) (n r : ℕ) (hr : r≤n) :
      lin q v (3*n+1) = (1-q^(3*n-r+1))*(1-q^(3*n+r+2)) + q^(3*n-r+1)*lin q v r := by
    unfold lin
    have d1 : q^(3*n-r+1)*q^r=q^(3*n+1) := by rw [←pow_add]; congr 1; omega
    have d2 : q^(3*n-r+1)*q^(2*r+1)=q^(3*n+r+2) := by rw [←pow_add]; congr 1; omega
    have d3 : q^(3*n-r+1)*q^(3*n+r+2)=q^(2*(3*n+1)+1) := by rw [←pow_add]; congr 1; omega
    linear_combination v*d1 - d2 - d3
  have triangle {K : Type} [Field K] (n : ℕ) (H L U : ℕ → K) (bot : H 0=L 0)
      (inside : ∀ i<n, H (i+1)=L (i+1)+U i) (top : H (n+1)=U n) :
      ∑ i ∈ range (n+2),H i=∑ i ∈ range (n+1),(L i+U i) := by
    rw [sum_range_succ H (n+1),top,sum_range_succ' H n,bot,sum_add_distrib,
      sum_range_succ' L n,sum_range_succ U n]
    have h : ∑ i ∈ range n, H (i+1) = ∑ i ∈ range n, (L (i+1)+U i) :=
      sum_congr rfl fun i hi => inside i (mem_range.mp hi)
    rw [h,sum_add_distrib]
    ring
  have connection {K : Type} [Field K] (q : K) (reg : ∀ k : ℕ, k≠0 → 1-q^k≠0) (v : K) (n : ℕ) :
      product q v n=∑ r ∈ range (n+1),w q (n-r) r*basis q v r := by
    induction n with
    | zero => simp [product,w,fac,basis]
    | succ n ih =>
      rw [show product q v (n+1)=product q v n*lin q v (3*n+1) from prod_range_succ _ _,ih,sum_mul]
      let L (i : ℕ) := (1-q^(3*n-i+1))*(1-q^(3*n+i+2))*w q (n-i) i*basis q v i
      let U (i : ℕ) := q^(3*n-i+1)*w q (n-i) i*basis q v (i+1)
      have t := triangle n (fun i => w q (n+1-i) i*basis q v i) L U (by
        dsimp [L]
        simp only [Nat.sub_zero,Nat.add_zero,next_bottom q reg]) (by
        intro i hi
        dsimp [L,U]
        let s := n-(i+1)
        have en : n=s+i+1 := by dsimp [s]; omega
        have m := next_inner q reg s i
        rw [show n+1-(i+1)=s+1 by omega,show n-i=s+1 by omega,
          show n-(i+1)=s from rfl,show 3*n-(i+1)+1=3*s+2*i+3 by omega,
          show 3*n+(i+1)+2=3*s+4*i+6 by omega,show 3*n-i+1=3*s+2*i+4 by omega,m]
        ring) (by
        dsimp [U]
        simp only [Nat.sub_self,next_top q reg,show 3*n-n+1=2*n+1 by omega])
      rw [t]
      apply sum_congr rfl
      intro r hr
      have le : r≤n := by have := mem_range.mp hr; omega
      rw [lin_step q v n r le]
      dsimp only [L,U]
      rw [show basis q v (r+1)=basis q v r*lin q v r from prod_range_succ _ _]
      ring
  let bor {K : Type} [Field K] (x : K) (n : ℕ) := ∏ i ∈ range n, (1-x^(3*i+1))*(1-x^(3*i+2))
  let common {K : Type} [Field K] (q : K) (r : ℕ) := ∏ i ∈ range r, (1+q^(i+1)+(q^(i+1))^2)
  let term {K : Type} [Field K] (q : K) (n r : ℕ) := q^(r^2)*fac q 1 (3*n-r)*fac q 3 (r-1) /
      (fac q 1 r*fac q 1 (2*r-1)*fac q 3 (n-r))
  have product_twist {K : Type} [Field K] (q z t : K) (cz : z^3=1) (sq : z^2=t) (zt : z*t=1) (n : ℕ) :
      product q (z+q*t) n=bor (z*q) n := by
    apply prod_congr rfl
    intro j _
    have zp (i : ℕ) : z^(3*j+i)=z^i := by rw [pow_add,pow_mul,cz,one_pow,one_mul]
    have p1 : q^(3*j+1)*q=q^(3*j+2) := (pow_succ q (3*j+1)).symm
    have p2 : q^(3*j+1)*q^(3*j+2)=q^(2*(3*j+1)+1) := by rw [←pow_add]; congr 1; omega
    simp only [lin,mul_pow,zp,pow_one,sq]
    linear_combination t*p1 - (z*t)*p2 - q^(2*(3*j+1)+1)*(zt)
  have factor_lin {K : Type} [Field K] (q z t : K) (unit : z*t=1) (j : ℕ) :
      lin q (z+q*t) j=(1-z*q^j)*(1-t*q^(j+1)) := by
    unfold lin
    rw [show 2*j+1=j+(j+1) by omega,pow_add,pow_succ]
    linear_combination -(q^j*(q^j*q))*unit
  have basis_twist {K : Type} [Field K] (q z t : K) (unit : z*t=1) (sum : z+t = -1) (r : ℕ) :
      basis q (z+q*t) (r+1)=(1-z)*(1-t*q^(r+1))*common q r := by
    induction r with
    | zero => simp [basis,common,factor_lin q z t unit]
    | succ r ih =>
      rw [show basis q (z+q*t) (r+1+1)=basis q (z+q*t) (r+1)*lin q (z+q*t) (r+1)
            from prod_range_succ _ _,ih,factor_lin q z t unit,
          show common q (r+1)=common q r*(1+q^(r+1)+(q^(r+1))^2) from prod_range_succ _ _]
      have middle : (1-t*q^(r+1))*(1-z*q^(r+1))=1+q^(r+1)+(q^(r+1))^2 := by
        linear_combination -q^(r+1)*sum + (q^(r+1))^2*unit
      linear_combination (1-z)*common q r*(1-t*q^(r+1+1))*middle
  have basis_one {K : Type} [Field K] (q : K) (r : ℕ) : basis q (1+q) (r+1)=0 := by
    apply prod_eq_zero (mem_range.mpr (by omega : 0<r+1))
    simp [lin]
  have common_fac {K : Type} [Field K] (q : K) (r : ℕ) : common q r * fac q 1 r = fac q 3 r := by
    induction r with
    | zero => simp [common,fac]
    | succ r ih =>
      rw [show common q (r+1)=common q r*(1+q^(r+1)+(q^(r+1))^2) from prod_range_succ _ _,
          fac_succ,fac_succ q 3 r,one_mul,show 3*(r+1)=(r+1)*3 by omega,pow_mul,←ih]
      ring
  have term_basis {K : Type} [Field K] (q : K) (reg : ∀ k : ℕ, k≠0 → 1-q^k≠0) (n r : ℕ) (le : r+1≤n) :
      w q (n-(r+1)) (r+1)*(1+q^(r+1))*common q r=term q n (r+1) := by
    have H : common q r = fac q 3 r/fac q 1 r :=
      (eq_div_iff (fac_ne q reg 1 r (by decide))).mpr (common_fac q r)
    unfold w term
    rw [H,show 3*(n-(r+1))+2*(r+1)=3*n-(r+1) by omega,
        show 2*(r+1)=(2*(r+1)-1)+1 by omega,fac_succ q 1 (2*(r+1)-1),one_mul,
        show 2*(r+1)-1+1=(r+1)*2 by omega,pow_mul,fac_succ q 1 r,one_mul]
    simp only [Nat.add_sub_cancel]
    have f := fac_ne q reg 1 r (by decide)
    have g := fac_ne q reg 1 (2*(r+1)-1) (by decide)
    have h := fac_ne q reg 3 (n-(r+1)) (by decide)
    have a := reg (r+1) (by omega)
    have b : 1-(q^(r+1))^2≠0 := by rw [←pow_mul]; apply reg; omega
    simp only [show 2*(r+1)-1=2*r+1 by omega,show (r+1)*2-1=2*r+1 by omega] at g ⊢
    field_simp [f,g,h,a,b]
    ring
  have trace_identity {K : Type} [Field K] (q z t : K) (reg : ∀ k : ℕ, k≠0 → 1-q^k≠0)
      (cz : z^3=1) (ct : t^3=1) (sq : z^2=t) (tsq : t^2=z)
      (unit : z*t=1) (sum : z+t = -1) (n : ℕ) :
      3*(∑ r ∈ range n,term q n (r+1))=bor (z*q) n+bor (t*q) n-2*bor q n := by
    have ts : t+z = -1 := by rw [add_comm]; exact sum
    have tu : t*z=1 := by rw [mul_comm]; exact unit
    have init : product q (1+q) n=bor q n := by
      simpa only [one_pow,one_mul,mul_one] using
        product_twist q (1:K) 1 (by simp) (by simp) (by simp) n
    rw [←product_twist q z t cz sq unit n,←product_twist q t z ct tsq tu n,←init,
      connection q reg,connection q reg,connection q reg]
    simp only [sum_range_succ' _ n,show basis q (z+q*t) 0=1 by simp [basis],
      show basis q (t+q*z) 0=1 by simp [basis],show basis q (1+q) 0=1 by simp [basis],
      basis_one,mul_zero,mul_one,sum_const_zero,zero_add]
    rw [show ∀ a b c : K, a+c+(b+c)-2*c=a+b by intros; ring,←sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i hi
    have le := mem_range.mp hi
    rw [←term_basis q reg n i (by omega),basis_twist q z t unit sum,basis_twist q t z tu ts]
    have h : (1-z)*(1-t*q^(i+1))+(1-t)*(1-z*q^(i+1))=3*(1+q^(i+1)) := by
      linear_combination -(1+q^(i+1))*sum + (2*q^(i+1))*unit
    linear_combination -w q (n-(i+1)) (i+1)*common q i*h
  let toS : (PowerSeries ℚ) →+* (PowerSeries ℂ) := PowerSeries.map (Rat.castHom ℂ)
  let toF : (PowerSeries ℂ) →+* (FractionRing (PowerSeries ℂ)) := algebraMap (PowerSeries ℂ) (FractionRing (PowerSeries ℂ))
  have const_poch (s m : ℕ) (hs : s≠0) : constantCoeff (qPoch s m)=1 := by
    simp [qPoch, hs, zero_pow]
  have image_poch {K : Type} [Field K] (g : (PowerSeries ℚ) →+* K) (s m : ℕ) :
      g (qPoch s m)=fac (g X) s m := by simp [qPoch,fac]
  have image_P {K : Type} [Field K] (g : (PowerSeries ℚ) →+* K) (n : ℕ) :
      g (P n)= ∑ r ∈ range n,term (g X) n (r+1) := by
    unfold P
    rw [map_sum,show Icc 1 n=Ico 1 (n+1) by ext i; simp,sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    apply sum_congr rfl
    intro i _
    rw [Nat.add_comm 1 i]
    let d := qPoch 1 (i+1)*qPoch 1 (2*(i+1)-1)*qPoch 3 (n-(i+1))
    have cd : constantCoeff d≠0 := by simp [d,const_poch]
    have inv : g (d⁻¹)=(g d)⁻¹ := by
      have eqn := congrArg g (PowerSeries.mul_inv_cancel d cd)
      rw [map_mul,map_one] at eqn
      exact eq_inv_of_mul_eq_one_right eqn
    change g (_ * d⁻¹)=_
    rw [map_mul,inv]
    simp [d,term,image_poch,div_eq_mul_inv]
  let ordinary {A : Type} [CommRing A] (x : A) (n : ℕ) : A :=
    ∏ j ∈ range n, (1-x^(3*j+1))*(1-x^(3*j+2))
  have ordinary_map {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) (x : A) (n : ℕ) :
      g (ordinary x n) = ordinary (g x) n := by simp [ordinary]
  have series_trace (z t : ℂ) (cz : z^3=1) (ct : t^3=1) (sq : z^2=t) (tsq : t^2=z)
      (unit : z*t=1) (sum : z+t = -1) (n : ℕ) :
      3*toS (P n)=rescale z (ordinary (X:(PowerSeries ℂ)) n)+rescale t (ordinary (X:(PowerSeries ℂ)) n)-2*ordinary (X:(PowerSeries ℂ)) n := by
    let q := toF (X:(PowerSeries ℂ))
    let h : ℂ →+* (FractionRing (PowerSeries ℂ)) := toF.comp C
    have regular (k : ℕ) (hk : k≠0) : 1-q^k≠0 := by
      intro eqn
      have inj := IsFractionRing.injective (PowerSeries ℂ) (FractionRing (PowerSeries ℂ))
      have eqs : 1-(X:(PowerSeries ℂ))^k=0 := inj (by simpa [q] using eqn)
      have c := congrArg (fun f : (PowerSeries ℂ) => constantCoeff f) eqs
      simp [hk] at c
    have raw := trace_identity q (h z) (h t) regular (by simpa using congrArg h cz)
      (by simpa using congrArg h ct) (by simpa using congrArg h sq) (by simpa using congrArg h tsq)
      (by simpa using congrArg h unit) (by simpa using congrArg h sum) n
    apply IsFractionRing.injective (PowerSeries ℂ) (FractionRing (PowerSeries ℂ))
    have image := image_P (toF.comp toS) n
    change toF (toS (P n))=_ at image
    have xmap : (toF.comp toS) (X:(PowerSeries ℚ))=q := by simp [q,toS]
    rw [xmap] at image
    rw [map_mul,map_ofNat,image]
    simpa only [map_mul,map_sub,map_add,map_ofNat,map_prod,map_pow,map_one,image,ordinary_map,rescale_X,
      h,RingHom.comp_apply,ordinary,bor,q] using! raw
  let T (n k : ℕ) : ℤ := (ordinary (Polynomial.X : Polynomial ℤ) (n+1)).coeff k
  have official_coeff (n k : ℕ) : coeff k (ordinary (X:(PowerSeries ℂ)) (n+1))=(T n k:ℂ) := by
    let phi : Polynomial ℤ →+* (PowerSeries ℂ) := (PowerSeries.map (Int.castRingHom ℂ)).comp
      Polynomial.coeToPowerSeries.ringHom
    have xp : phi Polynomial.X=(X:(PowerSeries ℂ)) := by simp [phi]
    have h := ordinary_map phi Polynomial.X (n+1)
    rw [xp] at h
    rw [←h]
    change coeff k (PowerSeries.map (Int.castRingHom ℂ) ((ordinary Polynomial.X (n+1):Polynomial ℤ):PowerSeries ℤ))=_
    simp [T]
  have phases (z t : ℂ) (z3 : z^3=1) (t3 : t^3=1)
      (z2 : z^2=t) (t2 : t^2=z) (s : z+t= -1) (k : ℕ) :
      z^k+t^k = if 3∣k then 2 else -1 := by
    have red (x : ℂ) (hx : x^3=1) : x^k=x^(k%3) := by
      nth_rw 1 [←Nat.mod_add_div k 3]
      rw [pow_add,pow_mul,hx,one_pow,mul_one]
    rw [red z z3,red t t3]
    have hk := Nat.mod_lt k (by decide : 0<3)
    rcases (by omega : k%3=0 ∨ k%3=1 ∨ k%3=2) with h|h|h
    · simp [h,Nat.dvd_of_mod_eq_zero h]
      ring
    · have hn : ¬3∣k := fun d => by have := Nat.mod_eq_zero_of_dvd d; omega
      simp [h,hn,s]
    · have hn : ¬3∣k := fun d => by have := Nat.mod_eq_zero_of_dvd d; omega
      simp [h,hn,z2,t2,add_comm t z,s]
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ 3
  let t := z^2
  have z3 := hz.pow_eq_one
  have t3 : t^3=1 := by dsimp [t]; rw [←pow_mul,show 2*3=3*2 by decide,pow_mul,z3,one_pow]
  have t2 : t^2=z := by dsimp [t]; rw [←pow_mul,show 2*2=3+1 by decide,pow_succ,z3,one_mul]
  have unit : z*t=1 := by dsimp [t]; rw [←pow_succ',z3]
  have sum : z+t = -1 := by
    have h := hz.geom_sum_eq_zero (by decide : 1<3)
    simp only [sum_range_succ,pow_zero,pow_one,sum_range_zero,zero_add] at h
    dsimp [t]
    linear_combination h
  have h := congrArg (fun u : (PowerSeries ℂ) => coeff k u) (series_trace z t z3 t3 rfl t2 unit sum (n+1))
  change coeff k (3*toS (P (n+1))) = _ at h
  rw [show (3:(PowerSeries ℂ))=C (3:ℂ) from (map_ofNat (PowerSeries.C (R:=ℂ)) 3).symm,coeff_C_mul,
      show (2:(PowerSeries ℂ))=C (2:ℂ) from (map_ofNat (PowerSeries.C (R:=ℂ)) 2).symm] at h
  simp only [map_sub,map_add,coeff_rescale,
    coeff_C_mul,official_coeff,toS,coeff_map] at h
  change 3*((coeff (R:=ℚ) k (P (n+1)) : ℚ):ℂ)=_ at h
  rw [←add_mul,phases z t z3 t3 rfl t2 sum] at h
  split <;> rename_i hdiv
  · rw [if_pos hdiv] at h
    have s : ((coeff (R:=ℚ) k (P (n+1)):ℚ):ℂ)=0 := by linear_combination h / 3
    exact_mod_cast s
  · rw [if_neg hdiv] at h
    have s : ((coeff (R:=ℚ) k (P (n+1)):ℚ):ℂ)=-(T n k:ℂ) := by linear_combination h / 3
    exact_mod_cast s

end Transfer

private theorem degreeBound (n : ℕ) : (∏ j ∈ Finset.range n, (1-(Polynomial.X : Polynomial ℤ)^(3*j+1))*(1-Polynomial.X^(3*j+2))).natDegree ≤ 3*n^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ]
    have lin (j : ℕ) : (1-(Polynomial.X:Polynomial ℤ)^j).natDegree ≤ j := by
      exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
    apply (Polynomial.natDegree_mul_le).trans
    have bound := Polynomial.natDegree_mul_le (p:=1-(Polynomial.X:Polynomial ℤ)^(3*n+1))
      (q:=1-Polynomial.X^(3*n+2))
    nlinarith only [ih,bound,lin (3*n+1),lin (3*n+2)]

theorem main : H1 → H2 → type_of% @OMA.S_mo_29233.main := by
  intro h₁ h₂ n hn k
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  rw [Transfer.coefficient]
  split
  · rfl
  · rename_i hk
    apply neg_nonneg.mpr
    apply Int.cast_nonpos.mpr
    by_cases lim : k≤3*(n+1)^2
    · by_cases small : n+1≤7000
      · exact h₁ (n+1) k (by omega) small lim hk
      · exact h₂ (n+1) k (by omega) lim hk
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((degreeBound (n+1)).trans_lt (by omega))]

end OMA.R_mo_29233_R1
end
