import OMAReductions.R_mo_191889_R1
import Mathlib

/-!
# The complete small-parameter census for a powerful sum of two coprime fourth powers

Noam D. Elkies and Gaurav Goel established the original minimum in *On
powerful integers expressible as sums of two coprime fourth powers*, sections
2–4, https://antsmath.org/ANTSXV/papers/ANTS-XV_elkies-goel.pdf . Their
section 4 parametrizes a conic and tests a binary quartic. Will Thompson
(@wtho704) formalized the Gaussian descent and the admissible integer
parameter test in #21121. We use those arguments, cited at their declarations.
The verified prime-norm and double-prime techniques in #138238 and #136629
are extended here to all 324 arithmetically admissible parameters. The
earlier desk notes by @jaxon-zhou and @SeeingBlue explain the size of the
direct quartic search in the original coordinates.
Author: @masmt555. Agent: Codex. Model: gpt-6.2-astra.

Write x⁴+y⁴=b³k². In the Gaussian integers x²+iy²=B³W² with norm B=b.
The 324 values of b give 355 Gaussian shapes up to signs and interchange.
At 38 shapes a prime divisor of b gives a quadratic nonresidue obstruction.
For the 293 prime b, one conic base point and a choice of the sign of the
square root make the polar a unit at b. The 24 remaining composite shapes
each use two base points to obtain the same condition at both prime factors.
The denominator of the integral conic parametrization then divides two.
Positive definite forms give rectangular bounds for 341 charts, amounting to
184,293,124 integer pairs. Signed square residues on projective directions
modulo small primes cover each rectangle. Surviving candidates receive
exact square, coprimality and strict height checks in the kernel. This
direct route covers the values formerly requiring the Tunnell filter.
-/

/-!
The Gaussian descent and local square-coordinate argument below are from Will Thompson
(@wtho704), reduction mo-191889.R1.H1.R1, commit
https://github.com/lefttosolve2/open-math-agents/commit/e17c1d86d9d4e1012d40db1282281478b1d54f68 .
The original arithmetic descent is due to Elkies and Goel, Sections 2–4 of
https://antsmath.org/ANTSXV/papers/ANTS-XV_elkies-goel.pdf .
Here the same descent is applied uniformly before any use of a congruent-number criterion.
-/
namespace SmallQuartic191889
private theorem not_four {x y : ℕ} (hc : x.Coprime y) : ¬ 4 ∣ x^4+y^4 := by
  intro h
  have tab : ∀ i j : Fin 4, (i.val^4+j.val^4)%4 = 0 →
      i.val%2 = 0 ∧ j.val%2 = 0 := by decide
  have congr := ((Nat.mod_modEq x 4).pow 4).add ((Nat.mod_modEq y 4).pow 4)
  have h0 : ((x%4)^4+(y%4)^4)%4 = 0 := congr.trans h.modEq_zero_nat
  obtain ⟨hx,hy⟩ := tab ⟨x%4, Nat.mod_lt _ (by decide)⟩ ⟨y%4, Nat.mod_lt _ (by decide)⟩ h0
  change (x%4)%2 = 0 at hx
  change (y%4)%2 = 0 at hy
  rw [Nat.mod_mod_of_dvd x (by decide : 2 ∣ 4)] at hx
  rw [Nat.mod_mod_of_dvd y (by decide : 2 ∣ 4)] at hy
  have hd := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hx) (Nat.dvd_of_mod_eq_zero hy)
  rw [show x.gcd y = 1 from hc] at hd
  norm_num at hd

private theorem gunit_fourth (u : GaussianIntˣ) : (u:GaussianInt)^4=1 := by
  have h := (Zsqrtd.norm_eq_one_iff' (show (-1:ℤ)≤0 by decide) (u:GaussianInt)).mpr u.isUnit
  generalize eq : (u:GaussianInt)=v at h ⊢
  obtain ⟨a,b⟩ := v
  change a*a-(-1)*b*b=1 at h
  have al : -1≤a := by by_contra! e; nlinarith [sq_nonneg b, mul_nonneg (show 0≤ -a-2 by omega) (show 0≤ -a+2 by omega)]
  have ah : a≤1 := by by_contra! e; nlinarith [sq_nonneg b, mul_nonneg (show 0≤ a-2 by omega) (show 0≤ a+2 by omega)]
  have bl : -1≤b := by by_contra! e; nlinarith [sq_nonneg a, mul_nonneg (show 0≤ -b-2 by omega) (show 0≤ -b+2 by omega)]
  have bh : b≤1 := by by_contra! e; nlinarith [sq_nonneg a, mul_nonneg (show 0≤ b-2 by omega) (show 0≤ b+2 by omega)]
  interval_cases a <;> interval_cases b <;> norm_num at h <;> decide

private theorem quartic_coprime {x y b z : ℕ} (hc : x.Coprime y) (hb : Odd b)
    (he : x^4+y^4=b*z^2) :
    let a : GaussianInt := ⟨(x:ℤ)^2,(y:ℤ)^2⟩
    IsCoprime a (star a) := by
  let a : GaussianInt := ⟨(x:ℤ)^2,(y:ℤ)^2⟩
  let i : GaussianInt := ⟨0,1⟩
  change IsCoprime a (star a)
  have hz : Odd z := by
    rcases Nat.even_or_odd z with ev|od
    · have h4 : 2^2 ∣ z^2 := pow_dvd_pow_of_dvd (even_iff_two_dvd.mp ev) 2
      exact (not_four hc (he ▸ dvd_mul_of_dvd_right h4 b)).elim
    · exact od
  have plus : a+star a=2*(x:GaussianInt)^2 := by
    ext <;> simp [a,star,pow_two]
    ring
  have minus : (-i)*(a-star a)=2*(y:GaussianInt)^2 := by
    ext <;> simp [a,i,star,pow_two]
    ring
  have prod : a*star a=((b*z^2:ℕ):GaussianInt) := by
    rw [← he,Zsqrtd.natCast_val]
    ext <;> simp [a,star] <;> ring
  have cps := ((hc.pow_left 2).pow_right 2).isCoprime.map (Int.castRingHom GaussianInt)
  have oddN := Nat.coprime_two_left.mpr (hb.mul (hz.pow (n:=2)))
  have cp2 := oddN.isCoprime.map (Int.castRingHom GaussianInt)
  simp only [Int.coe_castRingHom, Nat.cast_pow, Int.cast_pow, Int.cast_natCast] at cps
  change IsCoprime (2:GaussianInt) ((b*z^2:ℕ):GaussianInt) at cp2
  apply IsRelPrime.isCoprime
  intro d da dc
  have dx := plus ▸ dvd_add da dc
  have dy := minus ▸ dvd_mul_of_dvd_right (dvd_sub da dc) (-i)
  have d2 : d ∣ 2 := by
    obtain ⟨j,k,eq⟩ := cps
    have ds := dvd_add (dvd_mul_of_dvd_left dx j) (dvd_mul_of_dvd_left dy k)
    convert ds using 1
    linear_combination -2*eq
  exact cp2.isRelPrime d2 (prod ▸ dvd_mul_of_dvd_left da _)

private theorem quartic_norm (x y : ℕ) :
    (⟨(x:ℤ)^2,(y:ℤ)^2⟩ : GaussianInt).norm = ((x^4+y^4 : ℕ):ℤ) := by
  simp [Zsqrtd.norm]
  ring

/-- A scalar square in a primitive Gaussian norm can be removed as a Gaussian square. -/
theorem strip_norm_square {a : GaussianInt} {b z : ℕ}
    (cp : IsCoprime a (star a)) (hz : 0<z) (he : a.norm=(b:ℤ)*(z:ℤ)^2) :
    ∃ B W : GaussianInt, a=B*W^2 ∧ B.norm=b ∧ W.norm=z := by
  have prod : a*star a=(b:GaussianInt)*(z:GaussianInt)^2 := by
    rw [← Zsqrtd.norm_eq_mul_conj, he]
    push_cast
    rfl
  have scalar : (z:GaussianInt)^2 ∣ a*star a := prod ▸ dvd_mul_left _ _
  obtain ⟨d,e,da,ec,hde⟩ := exists_dvd_and_dvd_of_dvd_mul
    ((dvd_pow_self (z:GaussianInt) (by decide : 2≠0)).trans scalar)
  have sd : star d ∣ star a := map_dvd (starRingEnd GaussianInt) da
  have se : star e ∣ a := by
    have h := map_dvd (starRingEnd GaussianInt) ec
    simpa only [starRingEnd_apply,star_star] using h
  have rev : (z:GaussianInt)=star e*star d := by
    simpa only [star_natCast,star_mul] using congrArg star hde
  have cpd := cp.of_isCoprime_of_dvd_left da
  have cpe := cp.of_isCoprime_of_dvd_left se
  have dse : d ∣ star e :=
    (cpd.of_isCoprime_of_dvd_right sd).dvd_of_dvd_mul_right
      (rev ▸ hde.symm ▸ dvd_mul_right d e)
  have sed : star e ∣ d :=
    (cpe.of_isCoprime_of_dvd_right ec).dvd_of_dvd_mul_right
      (hde ▸ rev.symm ▸ dvd_mul_right (star e) (star d))
  have en : d.norm=e.norm := by
    simpa using Zsqrtd.norm_eq_of_associated (by decide : (-1:ℤ)≤0)
      (associated_of_dvd_dvd dse sed)
  have normZ := congrArg Zsqrtd.norm hde
  rw [Zsqrtd.norm_natCast,Zsqrtd.norm_mul,←en] at normZ
  have dn : d.norm=(z:ℤ) := (sq_eq_sq₀ (GaussianInt.norm_nonneg d) (by positivity)).mp
    (by simpa [pow_two] using normZ.symm)
  have d2 : d^2 ∣ a := cpd.pow_left.dvd_of_dvd_mul_right
    ((pow_dvd_pow_of_dvd (hde ▸ dvd_mul_right d e) 2).trans scalar)
  obtain ⟨B,hab⟩ := d2
  have n := congrArg Zsqrtd.norm hab
  simp only [Zsqrtd.norm_mul,pow_two,dn,he] at n
  have bn : B.norm=(b:ℤ) := by
    have zz : (z:ℤ)*(z:ℤ)≠0 := by positivity
    exact mul_right_cancel₀ zz (by linear_combination -n)
  exact ⟨B,d,hab.trans (mul_comm _ _),bn,dn⟩

private theorem cube_of_norm {a : GaussianInt} {b : ℕ} (hc : IsCoprime a (star a))
    (hn : a.norm=(b:ℤ)^3) : ∃ B : GaussianInt, a=B^3 ∧ B.norm=b := by
  have prod : a*star a=(b:GaussianInt)^3 := by
    rw [← Zsqrtd.norm_eq_mul_conj,hn]
    push_cast
    rfl
  obtain ⟨d,⟨u,hu⟩⟩ := exists_associated_pow_of_mul_eq_pow' hc prod
  let B := d*(u:GaussianInt)^3
  have cube : a=B^3 := by
    rw [←hu]
    dsimp [B]
    rw [mul_pow]
    have e := gunit_fourth u
    calc d^3*(u:GaussianInt) = d^3*(((u:GaussianInt)^4)^2*(u:GaussianInt)) := by rw [e]; ring
         _ = d^3*((u:GaussianInt)^3)^3 := by ring
  refine ⟨B,cube,(Odd.strictMono_pow (by decide : Odd 3)).injective ?_⟩
  rw [← hn,cube]
  simp [pow_succ]

/-- The condition b ∣ z gives the stronger factorization with Gaussian exponents 3 and 2. -/
theorem powerful_descent {b k x y : ℕ} (hb : Odd b) (hk : 0<k) (hc : x.Coprime y)
    (he : x^4+y^4=b^3*k^2) :
    ∃ B W : GaussianInt, (⟨(x:ℤ)^2,(y:ℤ)^2⟩ : GaussianInt)=B^3*W^2 ∧
      B.norm=b ∧ W.norm=k := by
  let a : GaussianInt := ⟨(x:ℤ)^2,(y:ℤ)^2⟩
  have cp : IsCoprime a (star a) :=
    quartic_coprime hc hb (he.trans (by ring : b^3*k^2=b*(b*k)^2))
  have hn : a.norm=((b^3:ℕ):ℤ)*(k:ℤ)^2 := by
    rw [quartic_norm,he]
    push_cast
    rfl
  obtain ⟨D,W,eq,dn,wn⟩ := strip_norm_square cp hk hn
  have da : D ∣ a := eq ▸ dvd_mul_right _ _
  have dc : star D ∣ star a := map_dvd (starRingEnd GaussianInt) da
  obtain ⟨B,cube,bn⟩ := cube_of_norm
    ((cp.of_isCoprime_of_dvd_left da).of_isCoprime_of_dvd_right dc) (by simpa using dn)
  exact ⟨B,W,eq.trans (by rw [cube]),bn,wn⟩

/-- Both coordinates of the Gaussian square class must be squares at every prime of b. -/
theorem local_square_coordinates {b p x y : ℕ} {B W : GaussianInt}
    (hp : p.Prime) (hpb : p∣b) (hc : x.Coprime y) (hd : p∣x^4+y^4)
    (hb : B.norm=b) (he : (⟨(x:ℤ)^2,(y:ℤ)^2⟩ : GaussianInt)=B*W^2) :
    ∃ t u : ZMod p, t^2=(B.re:ZMod p) ∧ u^2=(B.im:ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨m,n⟩ := B
  obtain ⟨r,s⟩ := W
  have hsum := (ZMod.natCast_eq_zero_iff _ p).mpr hd
  push_cast at hsum
  have nonzero (a c : ℕ) (cop : a.Coprime c)
      (h : (a:ZMod p)^4+(c:ZMod p)^4=0) : (a:ZMod p)≠0 := by
    intro ha
    have hz : (c:ZMod p)=0 := by simpa [ha] using h
    have d := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff a p).mp ha)
      ((ZMod.natCast_eq_zero_iff c p).mp hz)
    rw [show a.gcd c=1 from cop] at d
    exact hp.not_dvd_one d
  have hx := nonzero x y hc hsum
  have hy := nonzero y x hc.symm (by rwa [add_comm])
  have E := congrArg Zsqrtd.re he
  have F := congrArg Zsqrtd.im he
  simp [pow_two] at E F
  change m*m-(-1)*n*n=(b:ℤ) at hb
  have row : m*(x:ℤ)^2=(m*r-n*s)^2-(b:ℤ)*s^2 := by
    linear_combination m*E-s^2*hb
  have col : n*(y:ℤ)^2=(n*r+m*s)^2-(b:ℤ)*s^2 := by
    linear_combination n*F-s^2*hb
  have R := congrArg (fun v : ℤ => (v:ZMod p)) row
  have C := congrArg (fun v : ℤ => (v:ZMod p)) col
  have bz := (ZMod.natCast_eq_zero_iff b p).mpr hpb
  push_cast at R C
  simp only [bz,zero_mul,sub_zero] at R C
  refine ⟨((m:ZMod p)*r-n*s)/x,((n:ZMod p)*r+m*s)/y,?_,?_⟩
  · rw [div_pow,div_eq_iff (pow_ne_zero _ hx)]
    exact R.symm
  · rw [div_pow,div_eq_iff (pow_ne_zero _ hy)]
    exact C.symm

private theorem mod_eight {b : ℕ} (hb : Squarefree b)
    (hp : ∀ p ∈ b.primeFactors, p%8=1) : b%8=1 := by
  nth_rw 1 [← Nat.prod_primeFactors_of_squarefree hb]
  apply Finset.prod_induction _ (fun a : ℕ => a%8=1)
  · intro a c ha hc
    rw [Nat.mul_mod,ha,hc]
  · decide
  · exact hp

theorem of_gaussian_search
    (check : ∀ b : ℕ, 1<b → b≤10000 → b∉({4721,4777,6497,6577,9881}:Finset ℕ) →
      Squarefree b → (∀ p∈b.primeFactors, p%8=1) → ∀ B W : GaussianInt, B.norm=b →
      (∀ p ∈ b.primeFactors, ∃ t u : ZMod p, t^2=(B.re:ZMod p) ∧ u^2=(B.im:ZMod p)) →
      let a := B^3*W^2
      0<a.re → a.re≤a.im → IsSquare a.re → IsSquare a.im → a.re.natAbs.Coprime a.im.natAbs →
      a.norm<3088257489493360278725196965477359217 → False) : OMA.R_mo_191889_R1.H1 := by
  intro b z x y lo hi ne sf res div hx le _ hc he size
  have eight := mod_eight sf res
  have hb : Odd b := Nat.odd_iff.mpr (by omega)
  have hz : 0<z := by
    by_contra! h
    rw [show z=0 by omega] at he
    simp at he
    omega
  obtain ⟨k,hk⟩ := div
  have kp : 0<k := by by_contra! h; rw [show k=0 by omega,mul_zero] at hk; omega
  have power : x^4+y^4=b^3*k^2 := by rw [he,hk]; ring
  obtain ⟨B,W,fac,bn,wn⟩ := powerful_descent hb kp hc power
  let a : GaussianInt := ⟨(x:ℤ)^2,(y:ℤ)^2⟩
  have sqfac : a=B*(B*W)^2 := fac.trans (by ring)
  have localSq (p : ℕ) (hp : p ∈ b.primeFactors) :
      ∃ t u : ZMod p, t^2=(B.re:ZMod p) ∧ u^2=(B.im:ZMod p) := by
    obtain ⟨pr,pd,_⟩ := Nat.mem_primeFactors.mp hp
    exact local_square_coordinates pr pd hc (he ▸ dvd_mul_of_dvd_left pd _) bn sqfac
  have common :
      (0<a.re → a.re ≤ a.im → IsSquare a.re → IsSquare a.im → a.re.natAbs.Coprime a.im.natAbs →
        a.norm < 3088257489493360278725196965477359217 → False) → False := by
    intro applyCase
    apply applyCase
    · change 0<(x:ℤ)^2
      positivity
    · change (x:ℤ)^2 ≤ (y:ℤ)^2
      exact_mod_cast Nat.pow_le_pow_left le 2
    · exact ⟨(x:ℤ),pow_two _⟩
    · exact ⟨(y:ℤ),pow_two _⟩
    · simpa [a] using (hc.pow_left 2).pow_right 2
    · rw [quartic_norm,he]
      exact_mod_cast size
  change a = B^3*W^2 at fac
  rw [fac] at common
  exact common (check b lo hi ne sf res B W bn localSq)
end SmallQuartic191889

/-! Will Thompson (@wtho704) verified the arithmetic filter and its count in
`mo-191889.R1.H1.R1` (commit e17c1d86d9d4e1012d40db1282281478b1d54f68).
The certificate below also returns the complete ordered list of its parameters. -/
namespace SmallQuartic191889

theorem census_mod_eight {b : ℕ} (hb : Squarefree b)
    (hp : ∀ p ∈ b.primeFactors, p%8=1) : b%8=1 := by
  nth_rw 1 [← Nat.prod_primeFactors_of_squarefree hb]
  apply Finset.prod_induction _ (fun a : ℕ => a%8=1)
  · intro a c ha hc
    rw [Nat.mul_mod,ha,hc]
  · decide
  · exact hp

end SmallQuartic191889

namespace PrimeQuartic191889

def capNorm : ℤ := 3088257489493360278725196965477359217

def F (P Q s t : ℤ) : ℤ := P*(s^2-t^2)-2*Q*s*t

def G (P Q s t : ℤ) : ℤ := Q*(s^2-t^2)+2*P*s*t

/-- After choosing which square coordinate to use for the conic. -/
structure Solution (p : ℕ) (P Q s t x y : ℤ) : Prop where
  real : F P Q s t=x^2
  imag : G P Q s t=y^2 ∨ G P Q s t= -(y^2)
  cop : IsCoprime s t
  copXY : x.natAbs.Coprime y.natAbs
  unit : ¬(p:ℤ)∣x
  nx : x≠0
  ny : y≠0
  height : x^4+y^4<capNorm

end PrimeQuartic191889

namespace PrimeQuartic191889
structure Chart where
  p : ℕ
  P : ℤ
  Q : ℤ
  s₀ : ℤ
  t₀ : ℤ
  x₀ : ℤ
  a : ℤ
  c : ℤ
  u₁ : ℤ
  v₁ : ℤ
  u₂ : ℤ
  v₂ : ℤ
  R : ℕ
  U : ℕ
  V : ℕ

def Chart.A (h : Chart) := h.P*h.s₀-h.Q*h.t₀
def Chart.C (h : Chart) := -h.Q*h.s₀-h.P*h.t₀
def Chart.mkL (h : Chart) (u v : ℤ) := (h.A*h.a+h.C*h.c)*u-h.x₀*v
def Chart.mkQuad (h : Chart) (u v : ℤ) := F h.P h.Q h.a h.c*u^2-v^2
def Chart.mkS (h : Chart) (u v : ℤ) := h.s₀*h.mkQuad u v-2*h.a*u*h.mkL u v
def Chart.mkT (h : Chart) (u v : ℤ) := h.t₀*h.mkQuad u v-2*h.c*u*h.mkL u v
def Chart.mkX (h : Chart) (u v : ℤ) := h.x₀*h.mkQuad u v-2*v*h.mkL u v

def Chart.det (h : Chart) := h.u₁*h.v₂-h.v₁*h.u₂

def Chart.Valid (h : Chart) : Prop :=
  h.p.Prime ∧ 2<h.p ∧ h.P^2+h.Q^2=(h.p:ℤ)^3 ∧
  F h.P h.Q h.s₀ h.t₀=h.x₀^2 ∧ h.s₀*h.c-h.t₀*h.a=1 ∧
  ¬(h.p:ℤ)∣h.x₀

instance (h : Chart) : Decidable h.Valid := by unfold Chart.Valid;infer_instance

structure Parameters (h : Chart) (u v : ℤ) : Prop where
  primitive : IsCoprime u v
  lift : ∃ s t x y k : ℤ, Solution h.p h.P h.Q s t x y ∧ k∣2 ∧
      h.mkS u v=k*s ∧ h.mkT u v=k*t ∧ h.mkX u v=k*x

end PrimeQuartic191889

namespace PrimeQuartic191889

theorem primitive_dvd {d k u v : ℤ} (hc : IsCoprime u v) (h₁ : d∣k*u) (h₂ : d∣k*v) : d∣k := by
  obtain ⟨a,b,h⟩ := hc
  have e : k=a*(k*u)+b*(k*v) := by linear_combination -k*h
  rw [e];exact dvd_add (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _)

theorem tangent_identity (h : Chart) (h₀ : F h.P h.Q h.s₀ h.t₀=h.x₀^2)
    (hu : h.s₀*h.c-h.t₀*h.a=1) :
    (h.A*h.a+h.C*h.c)^2 -h.x₀^2*F h.P h.Q h.a h.c=h.P^2+h.Q^2 := by
  rw [←h₀]
  calc _=(h.P^2+h.Q^2)*(h.s₀*h.c-h.t₀*h.a)^2 := by unfold Chart.A Chart.C F;ring
       _=_ := by rw [hu];ring

theorem two_denom {h : Chart} (valid : h.Valid) {u v k : ℤ} (huv : IsCoprime u v)
    (hn : ¬(h.p:ℤ)∣2*h.mkL u v) (dL : k∣2*h.mkL u v) (dF : k∣h.mkQuad u v) : k∣2 := by
  rcases valid with ⟨hp,hp2,hnorm,hbase,hdet,_⟩
  let a:=h.A*h.a+h.C*h.c
  let x:=h.x₀
  let f:=F h.P h.Q h.a h.c
  have da : a^2-x^2*f=(h.p:ℤ)^3 := (tangent_identity h hbase hdet).trans hnorm
  have dwhole : k∣(2*(h.p:ℤ)^3) := by
    apply primitive_dvd (show IsCoprime (u^2) (v^2) from huv.pow)
    · have e : 2*(h.p:ℤ)^3*u^2=(a*u+x*v)*(2*h.mkL u v)-2*x^2*h.mkQuad u v := by
        rw [←da];dsimp [a,x,f,Chart.mkL,Chart.mkQuad];ring
      rw [e];exact dvd_sub (dvd_mul_of_dvd_right dL _) (dvd_mul_of_dvd_right dF _)
    · have e : 2*(h.p:ℤ)^3*v^2=f*(a*u+x*v)*(2*h.mkL u v)-2*a^2*h.mkQuad u v := by
        rw [←da];dsimp [a,x,f,Chart.mkL,Chart.mkQuad];ring
      rw [e];exact dvd_sub (dvd_mul_of_dvd_right dL _) (dvd_mul_of_dvd_right dF _)
  have hk : ¬(h.p:ℤ)∣k := fun hk => hn (hk.trans dL)
  have cop : IsCoprime k (h.p:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime];simp only [Int.natAbs_natCast]
    apply Nat.Coprime.symm;apply hp.coprime_iff_not_dvd.mpr
    intro hd;exact hk ((Int.natCast_dvd_natCast.mpr hd).trans Int.natAbs_dvd_self)
  exact (show IsCoprime k ((h.p:ℤ)^3) from cop.pow_right).dvd_of_dvd_mul_right dwhole

theorem sign_select {h : Chart} (hv : h.Valid) {s t x y : ℤ} (sol : Solution h.p h.P h.Q s t x y) :
    ∃ x' : ℤ, Solution h.p h.P h.Q s t x' y ∧ ¬(h.p:ℤ)∣h.A*s+h.C*t-h.x₀*x' := by
  rcases hv with ⟨hp,hp2,_,_,_,hunit⟩
  by_cases e : (h.p:ℤ)∣h.A*s+h.C*t-h.x₀*x
  · refine ⟨-x,?_,?_⟩
    · exact {sol with real:=by simpa using sol.real, copXY:=by simpa using sol.copXY,
                      unit:=by simpa using sol.unit, nx:=by simpa using sol.nx, height:=by rw [show (-x)^4=x^4 by ring];exact sol.height}
    · intro e'
      have d := dvd_sub e' e
      have hd : (h.p:ℤ)∣2*(h.x₀*x) := by rwa [show (h.A*s+h.C*t-h.x₀*(-x))-(h.A*s+h.C*t-h.x₀*x)=2*(h.x₀*x) by ring] at d
      have pr:=Nat.prime_iff_prime_int.mp hp
      rcases pr.dvd_mul.mp hd with bad|bad
      · have hdiv : h.p∣2 := by exact_mod_cast bad
        exact (not_le.mpr hp2) (Nat.le_of_dvd (by decide) hdiv)
      · exact (pr.dvd_mul.mp bad).elim hunit sol.unit
  · exact ⟨x,sol,e⟩
end PrimeQuartic191889

namespace PrimeQuartic191889

private theorem expand_chart {h : Chart} (base : F h.P h.Q h.s₀ h.t₀=h.x₀^2)
    (j m n : ℤ) : F h.P h.Q (h.s₀*j+h.a*m) (h.t₀*j+h.c*m)-(h.x₀*j+n)^2 =
    2*j*h.mkL m n + h.mkQuad m n := by
  unfold Chart.mkL Chart.mkQuad Chart.A Chart.C F
  unfold F at base
  linear_combination j^2*base

theorem cover (h : Chart) (valid : h.Valid) {s t x y : ℤ} (orig : Solution h.p h.P h.Q s t x y) :
    ∃ u v : ℤ, Parameters h u v := by
  obtain ⟨x,sol,unit⟩ := sign_select valid orig
  have validCopy := valid
  obtain ⟨hp,_,norm,base,det,_⟩ := validCopy
  let j:=h.c*s-h.a*t
  let m:=h.s₀*t-h.t₀*s
  let n:=x-h.x₀*j
  have hs : h.s₀*j+h.a*m=s := by dsimp [j,m];linear_combination s*det
  have ht : h.t₀*j+h.c*m=t := by dsimp [j,m];linear_combination t*det
  have hx : h.x₀*j+n=x := by dsimp [n];ring
  have tangent : h.mkL m n=h.A*s+h.C*t-h.x₀*x := by
    conv_rhs => rw [←hs,←ht,←hx]
    unfold Chart.mkL Chart.A Chart.C
    unfold F at base
    linear_combination -j*base
  have ng : 0 < Int.gcd m n := by
    by_contra! fail
    have e : Int.gcd m n=0 := by omega
    obtain ⟨hm,hn⟩ := Int.gcd_eq_zero_iff.mp e
    apply unit;rw [←tangent,hm,hn];simp [Chart.mkL]
  obtain ⟨g,u,v,hg,copr,hm,hn⟩ := Int.exists_gcd_one' ng
  have gg : (g:ℤ)≠0 := by exact_mod_cast hg.ne'
  have huv := Int.isCoprime_iff_gcd_eq_one.mpr copr
  let l:=h.mkL u v
  let f:=h.mkQuad u v
  have hL : h.mkL m n=(g:ℤ)*l := by rw [hm,hn];dsimp [l,Chart.mkL];ring
  have hF : h.mkQuad m n=(g:ℤ)^2*f := by rw [hm,hn];dsimp [f,Chart.mkQuad];ring
  have eq := expand_chart base j m n
  rw [hs,ht,hx,sol.real,hL,hF] at eq
  have col : (g:ℤ)*(2*j*l+g*f)=0 := by linear_combination -eq
  have gf : (g:ℤ)*f= -2*j*l := by have := (mul_eq_zero.mp col).resolve_left gg;linarith
  have rS : (g:ℤ)*h.mkS u v=(-2*l)*s := by
    calc (g:ℤ)*h.mkS u v=h.s₀*(g*f)-2*h.a*(u*g)*l := by dsimp [Chart.mkS,f,l];ring
         _=_ := by rw [gf,←hm,←hs];ring
  have rT : (g:ℤ)*h.mkT u v=(-2*l)*t := by
    calc (g:ℤ)*h.mkT u v=h.t₀*(g*f)-2*h.c*(u*g)*l := by dsimp [Chart.mkT,f,l];ring
         _=_ := by rw [gf,←hm,←ht];ring
  have rX : (g:ℤ)*h.mkX u v=(-2*l)*x := by
    calc (g:ℤ)*h.mkX u v=h.x₀*(g*f)-2*(v*g)*l := by dsimp [Chart.mkX,f,l];ring
         _=_ := by rw [gf,←hn,←hx];ring
  obtain ⟨k,hk⟩ := primitive_dvd sol.cop (show (g:ℤ)∣(-2*l)*s from ⟨_,rS.symm⟩)
    (show (g:ℤ)∣(-2*l)*t from ⟨_,rT.symm⟩)
  have es : h.mkS u v=k*s := mul_left_cancel₀ gg (rS.trans (by rw [hk];ring))
  have et : h.mkT u v=k*t := mul_left_cancel₀ gg (rT.trans (by rw [hk];ring))
  have ex : h.mkX u v=k*x := mul_left_cancel₀ gg (rX.trans (by rw [hk];ring))
  have dkL : k∣2*l := ⟨-(g:ℤ),by linear_combination -hk⟩
  have dkF : k∣f := ⟨j,mul_left_cancel₀ gg (by linear_combination gf+j*hk)⟩
  have hunit : ¬(h.p:ℤ)∣2*l := by
    intro hd
    have ip:=Nat.prime_iff_prime_int.mp hp
    rcases ip.dvd_mul.mp hd with h2|hl
    · have dn : h.p∣2 := by exact_mod_cast h2
      have := Nat.le_of_dvd (by decide : 0<2) dn;omega
    · apply unit;rw [←tangent,hL];exact dvd_mul_of_dvd_right hl _
  exact ⟨u,v,huv,s,t,x,y,k,sol,two_denom valid huv hunit dkL dkF,es,et,ex⟩
end PrimeQuartic191889

namespace PrimeQuartic191889
def Chart.limit (h : Chart) : ℤ := (|h.A|+|h.C|)*2*h.R
def Chart.weight (h : Chart) (u v : ℤ) : ℤ := (h.mkL u v)^2+(h.p:ℤ)^3*u^2
def Chart.delta (h : Chart) : ℤ := h.mkL h.u₁ h.v₁*h.u₂ - h.mkL h.u₂ h.v₂*h.u₁

def Chart.Bounds (h : Chart) : Prop :=
  h.det^2=1 ∧ capNorm≤(h.p:ℤ)^3*(h.R+1)^4 ∧
  (h.weight h.u₂ h.v₂)*h.limit < (h.U+1)^2*h.delta^2*(h.p:ℤ)^3 ∧
  (h.weight h.u₁ h.v₁)*h.limit < (h.V+1)^2*h.delta^2*(h.p:ℤ)^3
instance (h : Chart) : Decidable h.Bounds := by unfold Chart.Bounds;infer_instance

def Chart.u (h : Chart) (m n : ℤ) := h.u₁*m+h.u₂*n
def Chart.v (h : Chart) (m n : ℤ) := h.v₁*m+h.v₂*n
end PrimeQuartic191889

namespace Gaussian191889
def lowMask (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => (lowMask f n) ||| (if f n then 2^n else 0)

theorem lowMask_spec (f : ℕ → Bool) {i n : ℕ} (hi : i < n) (hf : f i=true) :
    (lowMask f n).testBit i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [lowMask,Nat.testBit_lor,Bool.or_eq_true]
    by_cases h : i=n
    · subst i; right; simp [hf]
    · left; exact ih (by omega)

/-- Repeat a binary word of width p exactly 2^e times by doubling. -/
def tile (p bits : ℕ) : ℕ → ℕ
  | 0 => bits
  | e+1 =>
    let lo := tile p bits e
    lo ||| (lo <<< (p*2^e))

theorem tile_spec (p bits e i : ℕ) (h : i<p*2^e)
    (hb : bits.testBit (i%p)=true) : (tile p bits e).testBit i=true := by
  induction e generalizing i with
  | zero => simp only [pow_zero,mul_one] at h; simpa [tile,Nat.mod_eq_of_lt h] using hb
  | succ e ih =>
    rw [tile,Nat.testBit_lor,Bool.or_eq_true]
    by_cases hi : i < p*2^e
    · left; exact ih i hi hb
    · right
      have hbound : i<2*(p*2^e) := by simpa [pow_succ,mul_assoc,mul_left_comm,mul_comm] using h
      have hmod : (i-p*2^e)%p=i%p := by
        have hh : i=(i-p*2^e)+p*2^e := by omega
        conv_rhs => rw [hh]
        simp
      simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨by omega,ih _ (by omega) (hmod ▸ hb)⟩

/-- A window cut from a periodic mask; the width bounds the repeated bits. -/
def squareBits (p : ℕ) : ℕ :=
  (List.range p).foldl (fun b t => b ||| 2^(t*t%p)) 0


theorem squareBits_fold (p target acc : ℕ) (ts : List ℕ)
    (h : acc.testBit target=true ∨ ∃ t∈ts, t*t%p=target) :
    (ts.foldl (fun b t => b ||| 2^(t*t%p)) acc).testBit target=true := by
  induction ts generalizing acc with
  | nil => simpa using h
  | cons a ts ih =>
    apply ih (acc ||| 2^(a*a%p))
    rw [Nat.testBit_lor,Bool.or_eq_true]
    rcases h with h|⟨t,ht,et⟩
    · exact Or.inl (Or.inl h)
    · rcases List.mem_cons.mp ht with rfl|hm
      · exact Or.inl (Or.inr (by simp [et]))
      · exact Or.inr ⟨t,hm,et⟩

theorem squareBits_spec {p t : ℕ} (ht : t<p) :
    (squareBits p).testBit (t*t%p)=true :=
  squareBits_fold _ _ _ _ (Or.inr ⟨t,List.mem_range.mpr ht,rfl⟩)


private theorem tile_lt (p bits : ℕ) (h : bits<2^p) (e : ℕ) :
    tile p bits e < 2^(p*2^e) := by
  induction e with
  | zero => simpa [tile] using h
  | succ e ih =>
    rw [tile,show p*2^(e+1)=p*2^e+p*2^e by ring,pow_add]
    let B := 2^(p*2^e)
    let m := tile p bits e
    change m ||| (m <<< (p*2^e)) < B*B
    rw [Nat.or_comm,←Nat.shiftLeft_add_eq_or_of_lt ih m,Nat.shiftLeft_eq]
    change m*B+m<B*B
    have ml : m+1≤B := ih
    calc m*B+m < m*B+B := by omega
         _ = (m+1)*B := by ring
         _ ≤ B*B := Nat.mul_le_mul_right _ ml

theorem tile_as_mul (p bits : ℕ) (hp : 0<p) (hb : bits<2^p) (e : ℕ) :
    tile p bits e = bits*tile p 1 e := by
  induction e with
  | zero => simp [tile]
  | succ e ih =>
    simp only [tile]
    rw [Nat.or_comm (tile p bits e),←Nat.shiftLeft_add_eq_or_of_lt (tile_lt p bits hb e)]
    rw [Nat.or_comm (tile p 1 e),←Nat.shiftLeft_add_eq_or_of_lt (tile_lt p 1 (Nat.one_lt_two_pow (by omega)) e)]
    rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,ih];ring


abbrev Raw := ℕ × ℕ


def baseRow (m : Raw) (v : ℕ) : ℕ :=
  (m.2 >>> (m.1*(v%m.1))) &&& ((1 <<< m.1)-1)


structure Stripe where
  word : Raw
  factor : ℕ


def applyStripes (v acc : ℕ) : List Stripe → ℕ
  | [] => acc
  | t::ts =>
    if acc=0 then 0 else
      applyStripes v (acc &&& (baseRow t.word v*t.factor)) ts
end Gaussian191889

namespace PrimeQuartic191889
structure QuarticBox where
  A : ℤ
  B : ℤ
  C : ℤ
  D : ℤ
  E : ℤ
  U : ℕ
  V : ℕ
deriving Repr

def QuarticBox.eval (b : QuarticBox) (m n : ℤ) : ℤ :=
  b.A*m^4+b.B*m^3*n+b.C*m^2*n^2+b.D*m*n^3+b.E*n^4

def QuarticBox.signed (b : QuarticBox) (neg : Bool) (m n : ℤ) : ℤ :=
  if neg then -b.eval m n else b.eval m n
end PrimeQuartic191889



namespace PrimeQuartic191889

def aligned (p : ℕ) (a b : Chart) : Prop :=
  (p:ℤ) ∣ b.x₀*a.A-a.x₀*b.A ∧ (p:ℤ) ∣ b.x₀*a.C-a.x₀*b.C

def opposed (p : ℕ) (a b : Chart) : Prop :=
  (p:ℤ) ∣ b.x₀*a.A+a.x₀*b.A ∧ (p:ℤ) ∣ b.x₀*a.C+a.x₀*b.C

instance (p : ℕ) (a b : Chart) : Decidable (aligned p a b) := by unfold aligned; infer_instance
instance (p : ℕ) (a b : Chart) : Decidable (opposed p a b) := by unfold opposed; infer_instance

private theorem polar_ne_two {p : ℕ} (h : 2<p) : ¬(p:ℤ)∣2 := by
  intro e
  have e' : p∣2 := by exact_mod_cast e
  have := Nat.le_of_dvd (by decide : 0<2) e'; omega

private theorem polar_choose {N p : ℕ} (prime : p.Prime) (large : 2<p) (a : Chart)
    {P Q s t x y : ℤ} (ha : ¬(p:ℤ)∣a.x₀) (hx : ¬(p:ℤ)∣x)
    (sol : Solution N P Q s t x y) : ∃ x' : ℤ, (x'=x ∨ x'= -x) ∧
    Solution N P Q s t x' y ∧ ¬(p:ℤ)∣a.A*s+a.C*t-a.x₀*x' := by
  by_cases hp : (p:ℤ)∣a.A*s+a.C*t-a.x₀*x
  · refine ⟨-x, Or.inr rfl, ?_, ?_⟩
    · exact {sol with real:=by simpa using sol.real, copXY:=by simpa using sol.copXY,
                      unit:=by simpa using sol.unit,nx:=by simpa using sol.nx,
                      height:=by rw [show (-x)^4=x^4 by ring]; exact sol.height}
    · intro hn
      have hd := dvd_sub hn hp
      rw [show (a.A*s+a.C*t-a.x₀*(-x))-(a.A*s+a.C*t-a.x₀*x)=2*(a.x₀*x) by ring] at hd
      have pr:=Nat.prime_iff_prime_int.mp prime
      exact (pr.dvd_mul.mp hd).elim (polar_ne_two large) (fun h => (pr.dvd_mul.mp h).elim ha hx)
  · exact ⟨x, Or.inl rfl,sol,hp⟩

private theorem same_polar {p : ℕ} (prime : p.Prime) {a b : Chart} (pair : aligned p a b)
    (hb : ¬(p:ℤ)∣b.x₀) (s t x : ℤ) (h0 : ¬(p:ℤ)∣a.A*s+a.C*t-a.x₀*x) :
    ¬(p:ℤ)∣b.A*s+b.C*t-b.x₀*x := by
  intro bad
  have d := dvd_add (dvd_add (dvd_mul_of_dvd_left pair.1 s) (dvd_mul_of_dvd_left pair.2 t))
    (dvd_mul_of_dvd_right bad a.x₀)
  have e : (b.x₀*a.A-a.x₀*b.A)*s+(b.x₀*a.C-a.x₀*b.C)*t+a.x₀*(b.A*s+b.C*t-b.x₀*x) = b.x₀*(a.A*s+a.C*t-a.x₀*x) := by ring
  rw [e] at d
  exact ((Nat.prime_iff_prime_int.mp prime).dvd_mul.mp d).elim hb h0

private theorem opposite_polar {q : ℕ} (prime : q.Prime) (large : 2<q) {a b : Chart}
    (pair : opposed q a b) (ha : ¬(q:ℤ)∣a.x₀) (hb : ¬(q:ℤ)∣b.x₀)
    (s t x : ℤ) (hx : ¬(q:ℤ)∣x) (h0 : (q:ℤ)∣a.A*s+a.C*t-a.x₀*x) :
    ¬(q:ℤ)∣b.A*s+b.C*t-b.x₀*x := by
  intro h1
  have d:=dvd_sub (dvd_add (dvd_mul_of_dvd_left pair.1 s) (dvd_mul_of_dvd_left pair.2 t))
    (dvd_add (dvd_mul_of_dvd_right h0 b.x₀) (dvd_mul_of_dvd_right h1 a.x₀))
  have e : (b.x₀*a.A+a.x₀*b.A)*s+(b.x₀*a.C+a.x₀*b.C)*t - (b.x₀*(a.A*s+a.C*t-a.x₀*x)+a.x₀*(b.A*s+b.C*t-b.x₀*x)) = 2*(a.x₀*(b.x₀*x)) := by ring
  rw [e] at d
  have pr:=Nat.prime_iff_prime_int.mp prime
  exact (pr.dvd_mul.mp d).elim (polar_ne_two large) (fun u => (pr.dvd_mul.mp u).elim ha (fun v => (pr.dvd_mul.mp v).elim hb hx))

private theorem select_ordered {N p q : ℕ} {P Q s t x y : ℤ} (a b : Chart)
    (hp : p.Prime) (hq : q.Prime) (lp : 2<p) (lq : 2<q)
    (pa : ¬(p:ℤ)∣a.x₀) (pb : ¬(p:ℤ)∣b.x₀) (qa : ¬(q:ℤ)∣a.x₀) (qb : ¬(q:ℤ)∣b.x₀)
    (px : ¬(p:ℤ)∣x) (qx : ¬(q:ℤ)∣x) (sames : aligned p a b) (opps : opposed q a b)
    (sol : Solution N P Q s t x y) : ∃ h ∈ [a,b], ∃ x' : ℤ, Solution N P Q s t x' y ∧
      ¬(p:ℤ)∣h.A*s+h.C*t-h.x₀*x' ∧ ¬(q:ℤ)∣h.A*s+h.C*t-h.x₀*x' := by
  obtain ⟨x',sign,sol',p0⟩ := polar_choose hp lp a pa px sol
  obtain qx' : ¬(q:ℤ)∣x' := by rcases sign with eq|eq <;> simpa [eq] using qx
  by_cases q0 : (q:ℤ)∣a.A*s+a.C*t-a.x₀*x'
  · exact ⟨b,by simp,x',sol',same_polar hp sames pb _ _ _ p0,opposite_polar hq lq opps qa qb _ _ _ qx' q0⟩
  · exact ⟨a,by simp,x',sol',p0,q0⟩

theorem composite_sign_select {N p q : ℕ} {P Q s t x y : ℤ} (a b : Chart)
    (hp : p.Prime) (hq : q.Prime) (lp : 2<p) (lq : 2<q)
    (pa : ¬(p:ℤ)∣a.x₀) (pb : ¬(p:ℤ)∣b.x₀) (qa : ¬(q:ℤ)∣a.x₀) (qb : ¬(q:ℤ)∣b.x₀)
    (px : ¬(p:ℤ)∣x) (qx : ¬(q:ℤ)∣x)
    (flags : aligned p a b ∧ opposed q a b ∨ aligned q a b ∧ opposed p a b)
    (sol : Solution N P Q s t x y) : ∃ h ∈ [a,b], ∃ x' : ℤ, Solution N P Q s t x' y ∧
      ¬(p:ℤ)∣h.A*s+h.C*t-h.x₀*x' ∧ ¬(q:ℤ)∣h.A*s+h.C*t-h.x₀*x' := by
  rcases flags with ⟨h,k⟩|⟨h,k⟩
  · exact select_ordered a b hp hq lp lq pa pb qa qb px qx h k sol
  · obtain ⟨c,hc,x',sol',hq',hp'⟩ := select_ordered a b hq hp lq lp qa qb pa pb qx px h k sol
    exact ⟨c,hc,x',sol',hp',hq'⟩

end PrimeQuartic191889

namespace PrimeQuartic191889
namespace Compound

def Good (h : Chart) : Prop :=
  h.P^2+h.Q^2=(h.p:ℤ)^3 ∧ F h.P h.Q h.s₀ h.t₀=h.x₀^2 ∧ h.s₀*h.c-h.t₀*h.a=1

instance (h : Chart) : Decidable (Good h) := by unfold Good;infer_instance

private theorem two_denom {h : Chart} (valid : Good h) {u v k : ℤ} (huv : IsCoprime u v)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (fac : h.p=p*q)
    (hnp : ¬(p:ℤ)∣2*h.mkL u v) (hnq : ¬(q:ℤ)∣2*h.mkL u v)
    (dL : k∣2*h.mkL u v) (dF : k∣h.mkQuad u v) : k∣2 := by
  obtain ⟨hnorm,hbase,hdet⟩:=valid
  let a:=h.A*h.a+h.C*h.c
  let x:=h.x₀
  let f:=F h.P h.Q h.a h.c
  have da : a^2-x^2*f=(h.p:ℤ)^3 := (tangent_identity h hbase hdet).trans hnorm
  have dwhole : k∣(2*(h.p:ℤ)^3) := by
    apply primitive_dvd (show IsCoprime (u^2) (v^2) from huv.pow)
    · have e : 2*(h.p:ℤ)^3*u^2=(a*u+x*v)*(2*h.mkL u v)-2*x^2*h.mkQuad u v := by
        rw [←da];dsimp [a,x,f,Chart.mkL,Chart.mkQuad];ring
      rw [e];exact dvd_sub (dvd_mul_of_dvd_right dL _) (dvd_mul_of_dvd_right dF _)
    · have e : 2*(h.p:ℤ)^3*v^2=f*(a*u+x*v)*(2*h.mkL u v)-2*a^2*h.mkQuad u v := by
        rw [←da];dsimp [a,x,f,Chart.mkL,Chart.mkQuad];ring
      rw [e];exact dvd_sub (dvd_mul_of_dvd_right dL _) (dvd_mul_of_dvd_right dF _)
  have copr {r : ℕ} (hr : r.Prime) (nh : ¬(r:ℤ)∣2*h.mkL u v) : IsCoprime k (r:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime];simp only [Int.natAbs_natCast]
    apply Nat.Coprime.symm;apply hr.coprime_iff_not_dvd.mpr
    intro hd;exact nh (((Int.natCast_dvd_natCast.mpr hd).trans Int.natAbs_dvd_self).trans dL)
  have cop : IsCoprime k (h.p:ℤ) := by
    rw [fac,Nat.cast_mul]
    exact (copr hp hnp).mul_right (copr hq hnq)
  exact (show IsCoprime k ((h.p:ℤ)^3) from cop.pow_right).dvd_of_dvd_mul_right dwhole

private theorem expand_chart {h : Chart} (base : F h.P h.Q h.s₀ h.t₀=h.x₀^2)
    (j m n : ℤ) : F h.P h.Q (h.s₀*j+h.a*m) (h.t₀*j+h.c*m)-(h.x₀*j+n)^2 =
    2*j*h.mkL m n + h.mkQuad m n := by
  unfold Chart.mkL Chart.mkQuad Chart.A Chart.C F
  unfold F at base
  linear_combination j^2*base

theorem cover {h : Chart} (valid : Good h) {s t x y : ℤ} (sol : Solution h.p h.P h.Q s t x y)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : 2<p) (hq2 : 2<q) (fac : h.p=p*q)
    (unit : ¬(p:ℤ)∣h.A*s+h.C*t-h.x₀*x) (unitq : ¬(q:ℤ)∣h.A*s+h.C*t-h.x₀*x) :
    ∃ u v : ℤ, Parameters h u v := by
  obtain ⟨norm,base,det⟩ := valid
  let j:=h.c*s-h.a*t
  let m:=h.s₀*t-h.t₀*s
  let n:=x-h.x₀*j
  have hs : h.s₀*j+h.a*m=s := by dsimp [j,m];linear_combination s*det
  have ht : h.t₀*j+h.c*m=t := by dsimp [j,m];linear_combination t*det
  have hx : h.x₀*j+n=x := by dsimp [n];ring
  have tangent : h.mkL m n=h.A*s+h.C*t-h.x₀*x := by
    conv_rhs => rw [←hs,←ht,←hx]
    unfold Chart.mkL Chart.A Chart.C
    unfold F at base
    linear_combination -j*base
  have ng : 0 < Int.gcd m n := by
    by_contra! fail
    have e : Int.gcd m n=0 := by omega
    obtain ⟨hm,hn⟩ := Int.gcd_eq_zero_iff.mp e
    apply unit;rw [←tangent,hm,hn];simp [Chart.mkL]
  obtain ⟨g,u,v,hg,copr,hm,hn⟩ := Int.exists_gcd_one' ng
  have gg : (g:ℤ)≠0 := by exact_mod_cast hg.ne'
  have huv := Int.isCoprime_iff_gcd_eq_one.mpr copr
  let l:=h.mkL u v
  let f:=h.mkQuad u v
  have hL : h.mkL m n=(g:ℤ)*l := by rw [hm,hn];dsimp [l,Chart.mkL];ring
  have hF : h.mkQuad m n=(g:ℤ)^2*f := by rw [hm,hn];dsimp [f,Chart.mkQuad];ring
  have eq := expand_chart base j m n
  rw [hs,ht,hx,sol.real,hL,hF] at eq
  have col : (g:ℤ)*(2*j*l+g*f)=0 := by linear_combination -eq
  have gf : (g:ℤ)*f= -2*j*l := by have := (mul_eq_zero.mp col).resolve_left gg;linarith
  have rS : (g:ℤ)*h.mkS u v=(-2*l)*s := by
    calc (g:ℤ)*h.mkS u v=h.s₀*(g*f)-2*h.a*(u*g)*l := by dsimp [Chart.mkS,f,l];ring
         _=_ := by rw [gf,←hm,←hs];ring
  have rT : (g:ℤ)*h.mkT u v=(-2*l)*t := by
    calc (g:ℤ)*h.mkT u v=h.t₀*(g*f)-2*h.c*(u*g)*l := by dsimp [Chart.mkT,f,l];ring
         _=_ := by rw [gf,←hm,←ht];ring
  have rX : (g:ℤ)*h.mkX u v=(-2*l)*x := by
    calc (g:ℤ)*h.mkX u v=h.x₀*(g*f)-2*(v*g)*l := by dsimp [Chart.mkX,f,l];ring
         _=_ := by rw [gf,←hn,←hx];ring
  obtain ⟨k,hk⟩ := primitive_dvd sol.cop (show (g:ℤ)∣(-2*l)*s from ⟨_,rS.symm⟩)
    (show (g:ℤ)∣(-2*l)*t from ⟨_,rT.symm⟩)
  have es : h.mkS u v=k*s := mul_left_cancel₀ gg (rS.trans (by rw [hk];ring))
  have et : h.mkT u v=k*t := mul_left_cancel₀ gg (rT.trans (by rw [hk];ring))
  have ex : h.mkX u v=k*x := mul_left_cancel₀ gg (rX.trans (by rw [hk];ring))
  have dkL : k∣2*l := ⟨-(g:ℤ),by linear_combination -hk⟩
  have dkF : k∣f := ⟨j,mul_left_cancel₀ gg (by linear_combination gf+j*hk)⟩
  have un {r : ℕ} (pr : r.Prime) (pr2 : 2<r) (nt : ¬(r:ℤ)∣h.A*s+h.C*t-h.x₀*x) : ¬(r:ℤ)∣2*l := by
    intro hd
    rcases (Nat.prime_iff_prime_int.mp pr).dvd_mul.mp hd with hh|hl
    · have dn : r∣2 := by exact_mod_cast hh
      have := Nat.le_of_dvd (by decide : 0<2) dn;omega
    · apply nt;rw [←tangent,hL];exact dvd_mul_of_dvd_right hl _
  exact ⟨u,v,huv,s,t,x,y,k,sol,two_denom ⟨norm,base,det⟩ huv hp hq fac (un hp hp2 unit) (un hq hq2 unitq) dkL dkF,es,et,ex⟩

private theorem fourth_bound {a b p r : ℤ} (hr : 0≤r) (hp : 0≤p)
    (he : p*(a^2+b^2)^2<p*(r+1)^4) : |a|≤r := by
  by_contra! bad
  have low : r+1≤|a| := by omega
  have s : (r+1)^4≤(a^2+b^2)^2 := calc
    (r+1)^4 ≤ |a|^4 := by gcongr
    _ = (a^2)^2 := by rw [show 4=2*2 by decide,pow_mul,sq_abs]
    _ ≤ (a^2+b^2)^2 := by nlinarith only [sq_nonneg (a*b),sq_nonneg (b^2)]
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left s hp)) he

theorem gaussian_radius {h : Chart} (valid : Good h) (bd : h.Bounds) {s t x y : ℤ}
    (sol : Solution h.p h.P h.Q s t x y) : |s|≤h.R ∧ |t|≤h.R := by
  have z : F h.P h.Q s t^2+G h.P h.Q s t^2=x^4+y^4 := by
    rw [sol.real];rcases sol.imag with e|e <;> rw [e] <;> ring
  have norm := valid.1
  have eq : (h.p:ℤ)^3*(s^2+t^2)^2=x^4+y^4 := by
    rw [←norm,←z];unfold F G;ring
  have threshold := sol.height.trans_le bd.2.1
  rw [←eq] at threshold
  exact ⟨fourth_bound (a:=s) (b:=t) (p:=(h.p:ℤ)^3) (by positivity) (by positivity) threshold,
    fourth_bound (a:=t) (b:=s) (p:=(h.p:ℤ)^3) (by positivity) (by positivity) (by rw [add_comm (t^2)];exact threshold)⟩

theorem ellipse {h : Chart} (valid : Good h) (u v : ℤ) :
    h.weight u v= -(h.A*h.mkS u v+h.C*h.mkT u v) := by
  obtain ⟨norm,base,det⟩ := valid
  have tan := tangent_identity h base det
  have e : h.A*h.s₀+h.C*h.t₀=h.x₀^2 := by unfold Chart.A Chart.C;rw [←base];unfold F;ring
  have tn:=tan.trans norm
  unfold Chart.weight Chart.mkS Chart.mkT
  calc _= -(h.A*h.s₀+h.C*h.t₀)*h.mkQuad u v+2*(h.A*h.a+h.C*h.c)*u*h.mkL u v := by
          rw [e,←tn];unfold Chart.mkQuad Chart.mkL;ring
       _=_ := by ring

theorem weight_bound {h : Chart} (valid : Good h) (bd : h.Bounds) {u v : ℤ}
    (pars : Parameters h u v) : h.weight u v≤h.limit := by
  obtain ⟨_,s,t,x,y,k,sol,hk,es,et,_⟩:=pars
  obtain ⟨rs,rt⟩:=gaussian_radius valid bd sol
  have nk : |k|≤(2:ℤ) := by
    have d : (k.natAbs:ℤ)∣(2:ℤ) := Int.natAbs_dvd_self.trans hk
    simpa using Int.le_of_dvd (by decide : 0<(2:ℤ)) d
  rw [ellipse valid,es,et]
  calc -(h.A*(k*s)+h.C*(k*t)) ≤ |h.A*(k*s)+h.C*(k*t)| := neg_le_abs _
       _ ≤ |h.A*(k*s)|+|h.C*(k*t)| := abs_add_le ..
       _ = |h.A| * (|k| * |s|)+|h.C| * (|k| * |t|) := by simp [abs_mul]
       _ ≤ |h.A| * (2*h.R)+|h.C| * (2*h.R) := by gcongr
       _ = h.limit := by unfold Chart.limit;ring

private theorem dual (a b c d W m n : ℤ) :
    (a*d-b*c)^2*W*m^2  ≤  (b^2+W*d^2)*((a*m+b*n)^2+W*(c*m+d*n)^2) := by
  nlinarith only [sq_nonneg (b*(a*m+b*n)+W*d*(c*m+d*n))]

private theorem radius_cert {m : ℤ} {U : ℕ} {w q B L : ℤ} (hw : 0 ≤ w) (_hq : 0 ≤ q)
    (dualBound : q^2*w*m^2 ≤ B*L) (cert : B*L<(U+1)^2*q^2*w) : |m| ≤ U := by
  by_contra! bad
  have low : (U:ℤ)+1 ≤ |m| := by omega
  have sq : ((U:ℤ)+1)^2 ≤ m^2 := by rw [←sq_abs m];gcongr
  nlinarith only [mul_le_mul_of_nonneg_right sq (mul_nonneg (sq_nonneg q) hw),dualBound,cert]

private theorem dualBounds {h : Chart} (valid : Good h) (bd : h.Bounds) {m n : ℤ}
    (pars : Parameters h (h.u m n) (h.v m n)) : |m| ≤ h.U ∧ |n| ≤ h.V := by
  have bound := weight_bound valid bd pars
  have eq : h.weight (h.u m n) (h.v m n)=
      (h.mkL h.u₁ h.v₁*m+h.mkL h.u₂ h.v₂*n)^2+(h.p:ℤ)^3*(h.u₁*m+h.u₂*n)^2 := by
    unfold Chart.weight Chart.u Chart.v Chart.mkL;ring
  have dual₁ := dual (h.mkL h.u₁ h.v₁) (h.mkL h.u₂ h.v₂) h.u₁ h.u₂ ((h.p:ℤ)^3) m n
  have dual₂ := dual (h.mkL h.u₂ h.v₂) (h.mkL h.u₁ h.v₁) h.u₂ h.u₁ ((h.p:ℤ)^3) n m
  have d₁ : h.delta^2*(h.p:ℤ)^3*m^2  ≤  h.weight h.u₂ h.v₂*h.weight (h.u m n) (h.v m n) := by
    rw [eq];exact dual₁
  have d₂ : h.delta^2*(h.p:ℤ)^3*n^2  ≤  h.weight h.u₁ h.v₁*h.weight (h.u m n) (h.v m n) := by
    rw [eq];unfold Chart.delta Chart.weight
    convert dual₂ using 1 <;> ring
  have pos (u v : ℤ) : 0  ≤  h.weight u v := by unfold Chart.weight;positivity
  have simple {x : ℤ} {U : ℕ} {a b : ℤ} (d : h.delta^2*(h.p:ℤ)^3*x^2 ≤ h.weight a b*h.weight (h.u m n) (h.v m n))
      (cert : h.weight a b*h.limit<(U+1)^2*h.delta^2*(h.p:ℤ)^3) : |x| ≤ U := by
    apply radius_cert (B:=h.weight a b) (L:=h.limit) (q:=|h.delta|) (w:=(h.p:ℤ)^3) (by positivity) (abs_nonneg _)
    · simpa only [sq_abs] using d.trans (mul_le_mul_of_nonneg_left bound (pos _ _))
    · simpa only [sq_abs] using cert
  exact ⟨simple d₁ bd.2.2.1,simple d₂ bd.2.2.2⟩

private theorem neg_parameters {h : Chart} {u v : ℤ} (par : Parameters h u v) : Parameters h (-u) (-v) := by
  obtain ⟨cop,s,t,x,y,k,sol,dk,es,et,ex⟩ := par
  refine ⟨cop.neg_neg,s,t,x,y,k,sol,dk,?_,?_,?_⟩
  · rw [←es];unfold Chart.mkS Chart.mkL Chart.mkQuad;ring
  · rw [←et];unfold Chart.mkT Chart.mkL Chart.mkQuad;ring
  · rw [←ex];unfold Chart.mkX Chart.mkL Chart.mkQuad;ring

theorem rectangle {h : Chart} (valid : Good h) (bd : h.Bounds) {u v : ℤ} (par : Parameters h u v) :
    ∃ m n : ℤ, |m| ≤ h.U ∧ 0 ≤ n ∧ n ≤ h.V ∧ IsCoprime m n ∧ Parameters h (h.u m n) (h.v m n) := by
  let m:= h.det*(u*h.v₂-v*h.u₂)
  let n:= h.det*(v*h.u₁-u*h.v₁)
  have de:=bd.1
  have eu : h.u m n=u := by dsimp [Chart.u,m,n,Chart.det] at *; linear_combination u*de
  have ev : h.v m n=v := by dsimp [Chart.v,m,n,Chart.det] at *; linear_combination v*de
  have par' : Parameters h (h.u m n) (h.v m n) := by rwa [eu,ev]
  obtain ⟨hm,hn⟩ := dualBounds valid bd par'
  obtain ⟨a,b,ab⟩:=par.primitive
  have cop : IsCoprime m n := by
    refine ⟨a*h.u₁+b*h.v₁,a*h.u₂+b*h.v₂,?_⟩
    rw [←eu,←ev] at ab;unfold Chart.u Chart.v at ab;linear_combination ab
  by_cases np : 0 ≤ n
  · exact ⟨m,n,hm,np,(le_abs_self _).trans hn,cop,par'⟩
  · refine ⟨-m,-n,by simpa using hm,by omega,(neg_le_abs _).trans hn,cop.neg_neg,?_⟩
    have a : h.u (-m) (-n)= -(h.u m n) := by unfold Chart.u;ring
    have b : h.v (-m) (-n)= -(h.v m n) := by unfold Chart.v;ring
    rw [a,b];exact neg_parameters par'
end Compound
end PrimeQuartic191889

namespace PrimeQuartic191889
open Gaussian191889

/-- All square computations for a nonzero row reduce to directions (t,1). -/
def directionMask (b : QuarticBox) (neg : Bool) (p : ℕ) : ℕ :=
  let sq:=squareBits p
  lowMask (fun t=>sq.testBit ((b.signed neg t 1%(p:ℤ)).toNat)) p

def infinityBit (b : QuarticBox) (neg : Bool) (p : ℕ) : Bool :=
  (squareBits p).testBit ((b.signed neg 1 0%(p:ℤ)).toNat)

private theorem homogeneous_mod {p : ℕ} (b : QuarticBox) (neg : Bool) {m n a c : ℤ} {d : ZMod p}
    (hm : (m:ZMod p)=d*(a:ZMod p)) (hn : (n:ZMod p)=d*(c:ZMod p)) :
    (b.signed neg m n : ZMod p)=d^4*(b.signed neg a c : ZMod p) := by
  cases neg <;> simp only [QuarticBox.signed,QuarticBox.eval,Bool.false_eq_true,if_false,if_true] <;>
    push_cast <;> rw [hm,hn] <;> ring

private theorem qr_scaled {p : ℕ} [Fact p.Prime] (b : QuarticBox) (neg : Bool)
    {m n a c z : ℤ} {d : ZMod p} (hd : d≠0) (hm : (m:ZMod p)=d*(a:ZMod p))
    (hn : (n:ZMod p)=d*(c:ZMod p)) (hz : b.signed neg m n=z^2) :
    (squareBits p).testBit ((b.signed neg a c%(p:ℤ)).toNat)=true := by
  have eq := homogeneous_mod b neg hm hn
  rw [hz] at eq
  push_cast at eq
  let u:= (z:ZMod p)/d^2
  have hw : (b.signed neg a c:ZMod p)=u^2 := by
    dsimp [u];field_simp;linear_combination -eq
  have hh : b.signed neg a c%(p:ℤ)= ((u.val*u.val:ℕ):ℤ)%(p:ℤ) := by
    apply (ZMod.intCast_eq_intCast_iff' ..).mp
    push_cast;simp [hw,pow_two]
  rw [hh,←Int.natCast_mod,Int.toNat_natCast];exact squareBits_spec (ZMod.val_lt u)

/-- Move the bit for direction t to the corresponding column in this row. -/
def permRow (p off n ds : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => permRow p off n ds t ||| (if ds.testBit t then 1 <<< ((t*n+off)%p) else 0)

private theorem permRow_spec {p off n ds t k : ℕ} (ht : t<k) (hbit : ds.testBit t=true) :
    (permRow p off n ds k).testBit ((t*n+off)%p)=true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [permRow,Nat.testBit_lor,Bool.or_eq_true]
    by_cases eq : t=k
    · subst t;right;simp [hbit,Nat.shiftLeft_eq]
    · exact Or.inl (ih (by omega))

def projRow (p offset dirs : ℕ) (inf : Bool) (n : ℕ) : ℕ :=
  if n=0 then (if inf then lowMask (fun i=>decide (i≠offset)) p else 0)
  else permRow p offset n dirs p

theorem projRow_spec {p : ℕ} (hp : p.Prime) (b : QuarticBox) (neg : Bool) {i n : ℕ} {z : ℤ}
    (hc : IsCoprime ((i:ℤ)-b.U) (n:ℤ)) (hz : b.signed neg ((i:ℤ)-b.U) n=z^2) :
    (projRow p (b.U%p) (directionMask b neg p) (infinityBit b neg p) (n%p)).testBit (i%p)=true := by
  let _ : Fact p.Prime := ⟨hp⟩
  let m : ℤ := (i:ℤ)-b.U
  by_cases hn : (n:ZMod p)=0
  · have nm : n%p=0 := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff ..).mp hn)
    have hm : (m:ZMod p)≠0 := by
      obtain ⟨c,d,hcd⟩:=hc
      have x:=congrArg (fun w : ℤ=>(w:ZMod p)) hcd
      change (c*m+d*(n:ℤ):ℤ)=1 at hcd
      have y:=congrArg (fun w : ℤ=>(w:ZMod p)) hcd
      push_cast at y
      intro e;simp [e,hn] at y
    have hi : i%p≠b.U%p := by
      intro e;apply hm;dsimp [m];push_cast;apply sub_eq_zero.mpr
      exact (ZMod.natCast_eq_natCast_iff ..).2 e
    have fin : infinityBit b neg p=true := qr_scaled b neg hm (by simp [m]) (by simp [hn]) hz
    simp only [projRow,nm,if_true,fin]
    exact lowMask_spec _ (Nat.mod_lt _ hp.pos) (by simp [hi])
  · have nm : n%p≠0 := by intro e;exact hn ((ZMod.natCast_eq_zero_iff ..).2 (Nat.dvd_of_mod_eq_zero e))
    let t : ZMod p := (m:ZMod p)/n
    have em : (m:ZMod p)=(n:ZMod p)*((t.val:ℤ):ZMod p) := by simp [t,hn,mul_div_cancel₀]
    have pass : (directionMask b neg p).testBit t.val=true := by
      apply lowMask_spec _ (ZMod.val_lt t)
      exact qr_scaled b neg hn em (by simp) hz
    have ix : (t.val*(n%p)+b.U%p)%p=i%p := by
      apply (ZMod.natCast_eq_natCast_iff ..).mp
      push_cast
      rw [show ((n%p:ℕ):ZMod p)=n from (ZMod.natCast_eq_natCast_iff ..).2 (Nat.mod_modEq n p),show ((b.U%p:ℕ):ZMod p)=b.U from (ZMod.natCast_eq_natCast_iff ..).2 (Nat.mod_modEq b.U p),ZMod.natCast_zmod_val]
      dsimp [m] at em;push_cast at em
      simpa [mul_comm] using (sub_eq_iff_eq_add.mp em).symm
    rw [projRow,if_neg nm,←ix]
    exact permRow_spec (ZMod.val_lt t) pass
end PrimeQuartic191889

namespace PrimeQuartic191889
open Gaussian191889

def packWords (p : ℕ) (row : ℕ→ℕ) : ℕ→ℕ
  | 0 => 0
  | n+1 => packWords p row n ||| (row n <<< (p*n))

private theorem packWords_spec (p : ℕ) (row : ℕ→ℕ) {n i len : ℕ} (hn : n<len)
    (h : (row n).testBit i=true) : (packWords p row len).testBit (p*n+i)=true := by
  induction len with
  | zero => omega
  | succ len ih =>
    rw [packWords,Nat.testBit_lor,Bool.or_eq_true]
    by_cases e : n=len
    · subst n;right;simpa [Nat.testBit_shiftLeft] using h
    · exact Or.inl (ih (by omega))

def projectData (b : QuarticBox) (neg : Bool) (p : ℕ) : Raw :=
  let off:=b.U%p
  let dirs:=directionMask b neg p
  let inf:=infinityBit b neg p
  (p,packWords p (projRow p off dirs inf) p)

def projectStripe (b : QuarticBox) (neg : Bool) (p : ℕ) : Stripe :=
  ⟨projectData b neg p,tile p 1 (((2*b.U+1)/p).log2+1)⟩

private theorem projectStripe_sound (b : QuarticBox) (neg : Bool) {p : ℕ} (hp : p.Prime)
    {i v : ℕ} (hi : i<2*b.U+1) (hc : IsCoprime ((i:ℤ)-b.U) (v:ℤ)) {z : ℤ}
    (hz : b.signed neg ((i:ℤ)-b.U) v=z^2) :
    (baseRow (projectData b neg p) v * (projectStripe b neg p).factor).testBit i=true := by
  have h:=projRow_spec hp b neg hc hz
  have packed:=packWords_spec p _ (Nat.mod_lt v hp.pos) h
  have row : (baseRow (projectData b neg p) v).testBit (i%p)=true := by
    simpa [baseRow,projectData,Nat.testBit_shiftRight,Nat.shiftLeft_eq,Nat.mod_lt i hp.pos] using packed
  have lt : baseRow (projectData b neg p) v < 2^p := by
    unfold baseRow;rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by dsimp [projectData];positivity)
  unfold projectStripe
  rw [←tile_as_mul _ _ hp.pos lt]
  apply tile_spec _ _ _ _ _ row
  have hb:=Nat.lt_log2_self (n:=(2*b.U+1)/p)
  have hu:=(Nat.div_lt_iff_lt_mul hp.pos).mp hb
  exact hi.trans_le (by simpa only [mul_comm p] using hu.le)

theorem directionFold (b : QuarticBox) (neg : Bool) {ps : List ℕ} {i v : ℕ}
    (hp : ∀ p∈ps, p.Prime) (hi : i<2*b.U+1) (hc : IsCoprime ((i:ℤ)-b.U) (v:ℤ))
    {z : ℤ} (hz : b.signed neg ((i:ℤ)-b.U) v=z^2) (acc : ℕ) (ha : acc.testBit i=true) :
    (applyStripes v acc (ps.map (projectStripe b neg))).testBit i=true := by
  induction ps generalizing acc with
  | nil => exact ha
  | cons p ps ih =>
    have h0 : acc≠0 := by rintro rfl;simp at ha
    simp only [List.map_cons,applyStripes,if_neg h0]
    apply ih (fun a h=>hp a (by simp [h])) _
    rw [Nat.testBit_land,Bool.and_eq_true]
    exact ⟨ha,projectStripe_sound b neg (hp p (by simp)) hi hc hz⟩
end PrimeQuartic191889

namespace PrimeQuartic191889
/-- Search a fixed-width binary expansion by halving the interval. -/
def fastPeak : ℕ → ℕ → ℕ
  | 0, _ => 0
  | depth+1,w =>
      let half := 1 <<< depth
      let hi := w >>> half
      if hi = 0 then fastPeak depth w else half + fastPeak depth hi

/-- Inspect only the set bits of the surviving mask. A zero fuel value is
accepted only for an empty mask. -/
def visitSparseAt (depth : ℕ) (test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, w => w == 0
  | fuel+1, w => if w=0 then true else
      let k := fastPeak depth w
      test k && visitSparseAt depth test fuel (w ^^^ (1 <<< k))

theorem visitSparseAt_sound {depth : ℕ} {test : ℕ → Bool} {fuel w i : ℕ}
    (hi : w.testBit i = true) (h : visitSparseAt depth test fuel w = true) : test i = true := by
  induction fuel generalizing w with
  | zero => simp [visitSparseAt] at h; simp [h] at hi
  | succ fuel ih =>
    have hn : w ≠ 0 := by rintro rfl; simp at hi
    simp only [visitSparseAt,if_neg hn,Bool.and_eq_true] at h
    by_cases e : i=fastPeak depth w
    · simpa [e] using h.1
    · apply ih (w:=w ^^^ (1 <<< fastPeak depth w)) _ h.2
      simp [Nat.testBit_xor, Nat.shiftLeft_eq, hi, Ne.symm e]

end PrimeQuartic191889

namespace PrimeQuartic191889
open Gaussian191889

def scanDirections (b : QuarticBox) (ps : List ℕ) (both : Bool) (test : ℕ→ℕ→Bool) (fuel lo len : ℕ) : Bool :=
  let pos:=ps.map (projectStripe b false)
  let neg:=ps.map (projectStripe b true)
  let full:=(1 <<< (2*b.U+1))-1
  let depth:=(2*b.U+1).log2+1
  (List.range len).all fun j=>
    let v:=lo+j
    let w:=applyStripes v full pos
    let bits:=if both then w ||| applyStripes v full neg else w
    visitSparseAt depth (test v) fuel bits

theorem scanDirections_sound {b : QuarticBox} {ps : List ℕ} {both neg : Bool} {test : ℕ→ℕ→Bool}
    {fuel lo len i v : ℕ} (prime : ∀p∈ps, p.Prime) (hi : i<2*b.U+1) (hlo : lo≤v) (hhi : v<lo+len)
    (hc : IsCoprime ((i:ℤ)-b.U) (v:ℤ)) {z : ℤ} (hz : b.signed neg ((i:ℤ)-b.U) v=z^2)
    (mode : both=true ∨ neg=false) (cert : scanDirections b ps both test fuel lo len=true) : test v i=true := by
  simp only [scanDirections,List.all_eq_true] at cert
  have row:=cert (v-lo) (List.mem_range.mpr (by omega))
  rw [show lo+(v-lo)=v by omega] at row
  let full:=(1 <<< (2*b.U+1))-1
  have base:=(directionFold b neg prime hi hc hz full (by simp [full,Nat.shiftLeft_eq,hi]))
  apply visitSparseAt_sound _ row
  cases both <;> cases neg <;> simp_all [full]
end PrimeQuartic191889

namespace PrimeQuartic191889

structure Quad where
  a : ℤ
  b : ℤ
  c : ℤ

def Quad.eval (q : Quad) (m n : ℤ) := q.a*m^2+q.b*m*n+q.c*n^2

def component (q r : Quad) (P Q : ℤ) (U V : ℕ) : QuarticBox :=
  ⟨Q*(q.a^2-r.a^2)+2*P*q.a*r.a,
   2*Q*(q.a*q.b-r.a*r.b)+2*P*(q.a*r.b+q.b*r.a),
   Q*(q.b^2+2*q.a*q.c-r.b^2-2*r.a*r.c)+2*P*(q.a*r.c+q.b*r.b+q.c*r.a),
   2*Q*(q.b*q.c-r.b*r.c)+2*P*(q.b*r.c+q.c*r.b),
   Q*(q.c^2-r.c^2)+2*P*q.c*r.c,U,V⟩

theorem component_eval (q r : Quad) (P Q m n : ℤ) (U V : ℕ) :
    (component q r P Q U V).eval m n=G P Q (q.eval m n) (r.eval m n) := by
  unfold component QuarticBox.eval Quad.eval G;ring

def coordForm (s a f u₁ u₂ v₁ v₂ l₁ l₂ : ℤ) : Quad :=
  ⟨s*(f*u₁^2-v₁^2)-2*a*u₁*l₁,
   2*s*(f*u₁*u₂-v₁*v₂)-2*a*(u₁*l₂+u₂*l₁),
   s*(f*u₂^2-v₂^2)-2*a*u₂*l₂⟩

theorem coordForm_eval (s a f u₁ u₂ v₁ v₂ l₁ l₂ m n : ℤ) :
    (coordForm s a f u₁ u₂ v₁ v₂ l₁ l₂).eval m n=
    s*(f*(u₁*m+u₂*n)^2-(v₁*m+v₂*n)^2)-2*a*(u₁*m+u₂*n)*(l₁*m+l₂*n) := by
  unfold coordForm Quad.eval;ring

def Chart.formOf (h : Chart) (s a : ℤ) :=
  coordForm s a (F h.P h.Q h.a h.c) h.u₁ h.u₂ h.v₁ h.v₂ (h.mkL h.u₁ h.v₁) (h.mkL h.u₂ h.v₂)

def Chart.asBox (h : Chart) : QuarticBox := component (h.formOf h.s₀ h.a) (h.formOf h.t₀ h.c) h.P h.Q h.U h.V

theorem asBox_eval (h : Chart) (m n : ℤ) : (h.asBox).eval m n=
    G h.P h.Q (h.mkS (h.u m n) (h.v m n)) (h.mkT (h.u m n) (h.v m n)) := by
  unfold Chart.asBox;rw [component_eval]
  unfold Chart.formOf;rw [coordForm_eval,coordForm_eval]
  have L : h.mkL (h.u m n) (h.v m n)= h.mkL h.u₁ h.v₁*m+h.mkL h.u₂ h.v₂*n := by
    unfold Chart.mkL Chart.u Chart.v;ring
  unfold Chart.mkS Chart.mkT Chart.mkQuad
  rw [L];rfl

theorem box_square {h : Chart} {m n : ℤ} (par : Parameters h (h.u m n) (h.v m n)) :
    ∃ z : ℤ, h.asBox.eval m n=z^2 ∨ h.asBox.eval m n= -(z^2) := by
  obtain ⟨_,s,t,x,y,k,sol,_,es,et,_⟩:=par
  rw [asBox_eval,es,et]
  have e : G h.P h.Q (k*s) (k*t)=k^2*G h.P h.Q s t := by unfold G;ring
  rw [e];use k*y
  rcases sol.imag with e|e
  · left;rw [e];ring
  · right;rw [e];ring
end PrimeQuartic191889

namespace PrimeQuartic191889

/-- Test the actual square, primitivity and strict height at integer coordinates. -/
def exactCoordinates (h : Chart) (s t x : ℤ) : Bool :=
  let g := (G h.P h.Q s t).natAbs
  decide (s.natAbs.Coprime t.natAbs ∧ x ≠ 0 ∧ 0 < g ∧ F h.P h.Q s t = x^2 ∧
    x.natAbs.Coprime g.sqrt ∧ g.sqrt^2=g ∧ x^4+(g:ℤ)^2 < capNorm)

private theorem exact_of_solution {h : Chart} {s t x y : ℤ}
    (sol : Solution h.p h.P h.Q s t x y) : exactCoordinates h s t x = true := by
  have hg : (G h.P h.Q s t).natAbs = y.natAbs^2 := by
    rcases sol.imag with h' | h' <;> simp [h',Int.natAbs_pow]
  have hy : 0<y.natAbs := Int.natAbs_pos.mpr sol.ny
  unfold exactCoordinates
  dsimp only
  rw [hg,Nat.sqrt_eq']
  simp only [decide_eq_true_eq, Nat.cast_pow, Int.natCast_natAbs]
  refine ⟨Int.isCoprime_iff_nat_coprime.mp sol.cop,sol.nx,by positivity,sol.real,sol.copXY,True.intro,?_⟩
  simpa [← pow_mul,sq_abs] using sol.height

/-- Only the four nonzero integer divisors of two can be scale factors in the chart. -/
def feasible (h : Chart) (u v : ℤ) : Bool :=
  ([-2,-1,1,2] : List ℤ).any fun k =>
    decide (k ∣ h.mkS u v ∧ k ∣ h.mkT u v ∧ k ∣ h.mkX u v) &&
      exactCoordinates h (h.mkS u v/k) (h.mkT u v/k) (h.mkX u v/k)

theorem feasible_of_params {h : Chart} {u v : ℤ} (hp : Parameters h u v) :
    feasible h u v = true := by
  obtain ⟨s,t,x,y,k,hsol,hk,hs,ht,hx⟩ := hp.lift
  have kpos : k≠0 := by rintro rfl; simp at hk
  have kmem : k∈([-2,-1,1,2] : List ℤ) := by
    have hsize := Int.natAbs_le_of_dvd_ne_zero hk (by decide : (2:ℤ)≠0)
    have hle : -2 ≤ k ∧ k ≤ 2 := by omega
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  unfold feasible
  apply List.any_eq_true.mpr
  refine ⟨k,kmem,?_⟩
  simpa [hs,ht,hx,kpos] using exact_of_solution hsol

end PrimeQuartic191889

namespace PrimeQuartic191889.General

private theorem transport {p : ℕ} (P Q c d s t x y : ℤ)
    (hcube : (c^2=P^2 ∧ d^2=Q^2) ∨ (c^2=Q^2 ∧ d^2=P^2))
    (hf : F c d s t=x^2) (hg : G c d s t=y^2)
    (hprim : IsCoprime s t) (hc : x.natAbs.Coprime y.natAbs)
    (hpx : ¬(p:ℤ)∣x) (hpy : ¬(p:ℤ)∣y) (hnx : x≠0) (hny : y≠0)
    (height : x^4+y^4<capNorm) : ∃ a b m n, Solution p P Q a b m n := by
  simp only [sq_eq_sq_iff_eq_or_eq_neg] at hcube
  rcases hcube with ⟨(h₁|h₁),(h₂|h₂)⟩ | ⟨(h₁|h₁),(h₂|h₂)⟩
  all_goals subst c; subst d
  · refine ⟨s,t, x,y, ⟨?_, ?_, hprim, hc, hpx, hnx, hny, height⟩⟩
    · unfold F G at *; linear_combination hf
    · left; unfold F G at *; linear_combination hg
  · refine ⟨s,(-t), x,y, ⟨?_, ?_, hprim.neg_right, hc, hpx, hnx, hny, height⟩⟩
    · unfold F G at *; linear_combination hf
    · right; unfold F G at *; linear_combination -hg
  · refine ⟨t,s, x,y, ⟨?_, ?_, hprim.symm, hc, hpx, hnx, hny, height⟩⟩
    · unfold F G at *; linear_combination hf
    · right; unfold F G at *; linear_combination -hg
  · refine ⟨t,(-s), x,y, ⟨?_, ?_, hprim.symm.neg_right, hc, hpx, hnx, hny, height⟩⟩
    · unfold F G at *; linear_combination hf
    · left; unfold F G at *; linear_combination hg
  · refine ⟨s,(-t), y,x, ⟨?_, ?_, hprim.neg_right, hc.symm, hpy, hny, hnx, (by rwa [add_comm])⟩⟩
    · unfold F G at *; linear_combination hg
    · left; unfold F G at *; linear_combination hf
  · refine ⟨t,(-s), y,x, ⟨?_, ?_, hprim.symm.neg_right, hc.symm, hpy, hny, hnx, (by rwa [add_comm])⟩⟩
    · unfold F G at *; linear_combination hg
    · right; unfold F G at *; linear_combination -hf
  · refine ⟨s,t, y,x, ⟨?_, ?_, hprim, hc.symm, hpy, hny, hnx, (by rwa [add_comm])⟩⟩
    · unfold F G at *; linear_combination hg
    · right; unfold F G at *; linear_combination -hf
  · refine ⟨t,s, y,x, ⟨?_, ?_, hprim.symm, hc.symm, hpy, hny, hnx, (by rwa [add_comm])⟩⟩
    · unfold F G at *; linear_combination hg
    · left; unfold F G at *; linear_combination hf
private theorem both_units {p : ℕ} (hp : p.Prime) {x y : ℤ}
    (hc : x.natAbs.Coprime y.natAbs) (hd : (p:ℤ)∣x^4+y^4) :
    (¬(p:ℤ)∣x) ∧ (¬(p:ℤ)∣y) := by
  let : Fact p.Prime := ⟨hp⟩
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  push_cast at h
  obtain ⟨u,v,e⟩ := Int.isCoprime_iff_nat_coprime.mpr hc
  have e' := congrArg (fun k : ℤ => (k:ZMod p)) e
  push_cast at e'
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro hx
    have hy : (y:ZMod p)=0 := by simpa [hx] using h
    simp [hx,hy] at e'
  · intro hy
    have hx : (x:ZMod p)=0 := by simpa [hy] using h
    simp [hx,hy] at e'

theorem impossible_mod_prime {p b : ℕ} (hp : p.Prime)
    (hb : (p:ℤ) ∣ (b:ℤ)) {P Q s t x : ℤ} (hn : P^2+Q^2=(b:ℤ)^3)
    (bad : ∀ i : Fin p, ((i.val:ℤ)^2)%(p:ℤ) ≠ P%(p:ℤ))
    (unit : ¬(p:ℤ)∣x) (hf : F P Q s t=x^2) : False := by
  let : Fact p.Prime := ⟨hp⟩
  have hx : (x:ZMod p) ≠ 0 := fun hh => unit ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh)
  have hb0 : ((b:ℤ):ZMod p)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hb
  have h : P*x^2=(P*s-Q*t)^2-(b:ℤ)^3*t^2 := by
    rw [←hf,←hn]
    unfold F
    ring
  have he := congrArg (fun a : ℤ => (a:ZMod p)) h
  push_cast at he hb0
  rw [hb0] at he
  simp only [zero_pow (by decide : 3≠0),zero_mul,sub_zero] at he
  let a : ZMod p := ((P:ZMod p)*s-(Q:ZMod p)*t)/(x:ZMod p)
  have ha : a^2=(P:ZMod p) := by
    dsimp [a]
    rw [div_pow,←he]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ hx)
  let i : Fin p := ⟨a.val,a.val_lt⟩
  apply bad i
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  push_cast
  simpa [i] using ha
theorem normalize {b p : ℕ} (hp : p.Prime) (hpb : p∣b)
    (B W : GaussianInt) (hB : B.norm=(b:ℤ)) (P Q : ℤ)
    (orbit : ((B^3).re^2=P^2 ∧ (B^3).im^2=Q^2) ∨
      ((B^3).re^2=Q^2 ∧ (B^3).im^2=P^2)) :
    let a := B^3*W^2
    0<a.re → a.re≤a.im → IsSquare a.re → IsSquare a.im → a.re.natAbs.Coprime a.im.natAbs →
    a.norm<capNorm → ∃ s t x y, Solution b P Q s t x y ∧
      ∀ pr : ℕ, pr.Prime → pr∣b → ¬(pr:ℤ)∣x := by
  let a := B^3*W^2
  change 0<a.re → a.re≤a.im → IsSquare a.re → IsSquare a.im → a.re.natAbs.Coprime a.im.natAbs →
    a.norm<capNorm → _
  rintro ha hord ⟨x,hx⟩ ⟨y,hy⟩ hcop hnorm
  have hxy : a.norm=x^4+y^4 := by
    rw [show a.norm=a.re^2+a.im^2 by simp [Zsqrtd.norm,pow_two],hx,hy]
    ring
  have hnormfac : a.norm=(b:ℤ)^3*W.norm^2 := by
    change Zsqrtd.normMonoidHom (B^3*W^2)=_
    rw [map_mul,map_pow,map_pow]
    change B.norm^3*W.norm^2=_
    rw [hB]
  have hd : (b:ℤ)∣x^4+y^4 := by rw [← hxy,hnormfac];exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 3≠0)) _
  have hc : x.natAbs.Coprime y.natAbs := by
    rw [hx,hy,Int.natAbs_mul,Int.natAbs_mul] at hcop
    exact (hcop.of_dvd_left (dvd_mul_right ..)).of_dvd_right (dvd_mul_right ..)
  have div₁ : (p:ℤ) ∣ (b:ℤ) := by exact_mod_cast hpb
  obtain ⟨hn₁,hn₂⟩ := both_units hp hc (div₁.trans hd)
  have hpx : ¬(b:ℤ)∣x := fun h=>hn₁ (div₁.trans h)
  have hpy : ¬(b:ℤ)∣y := fun h=>hn₂ (div₁.trans h)
  have hypos := ha.trans_le hord
  have hnx : x≠0 := by rintro rfl; simp [hx] at ha
  have hny : y≠0 := by rintro rfl; simp [hy] at hypos
  let c := (B^3).re
  let d := (B^3).im
  have er : a.re = F c d W.re W.im := by
    change (B^3 * W^2).re=_
    simp only [pow_two,Zsqrtd.re_mul,Zsqrtd.im_mul,F,c,d]
    ring
  have ei : a.im = G c d W.re W.im := by
    change (B^3 * W^2).im=_
    simp only [pow_two,Zsqrtd.re_mul,Zsqrtd.im_mul,G,c,d]
    ring
  have hprim : IsCoprime W.re W.im := by
    obtain ⟨u,v,h⟩ := Int.isCoprime_iff_nat_coprime.mpr hcop
    rw [er,ei] at h
    unfold F G at h
    refine ⟨u*(c*W.re-2*d*W.im)+v*(d*W.re+2*c*W.im),u*(-c*W.im)+v*(-d*W.im),?_⟩
    linear_combination h
  obtain ⟨s,t,x',y',hs⟩ := transport (p:=b) P Q c d W.re W.im x y orbit
    (by rw [←er,hx,pow_two]) (by rw [←ei,hy,pow_two]) hprim hc hpx hpy hnx hny (hxy ▸ hnorm)
  refine ⟨s,t,x',y',hs,?_⟩
  intro pr hpr hpdiv
  have he : (B^3).norm=(b:ℤ)^3 := by
    change Zsqrtd.normMonoidHom (B^3)=_
    rw [map_pow]
    change B.norm^3=_
    rw [hB]
  have hnormB : (B^3).re^2+(B^3).im^2=(b:ℤ)^3 := by simpa [Zsqrtd.norm,pow_two] using he
  have hn : P^2+Q^2=(b:ℤ)^3 := by
    rcases orbit with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rwa [h₁,h₂] at hnormB
    · rwa [h₁,h₂,add_comm] at hnormB
  have hf' : x'^4=(F P Q s t)^2 := by rw [hs.real];ring
  have hg' : y'^4=(G P Q s t)^2 := by rcases hs.imag with h|h <;> rw [h] <;> ring
  have hmax : x'^4+y'^4=(b:ℤ)^3*(s^2+t^2)^2 := by
    rw [hf',hg',←hn]
    unfold F G
    ring
  have hh : (b:ℤ) ∣ x'^4+y'^4 := ⟨(b:ℤ)^2*(s^2+t^2)^2,by rw [hmax];ring⟩
  exact (both_units hpr hs.copXY ((show (pr:ℤ) ∣ (b:ℤ) by exact_mod_cast hpdiv).trans hh)).1

end PrimeQuartic191889.General

namespace PrimeQuartic191889.General

def orbitMatches (c d : ℤ) (S : ℤ × ℤ) : Bool :=
  (c==S.1^2 && d==S.2^2) || (c==S.2^2 && d==S.1^2)

/-- A table of Gaussian shape orbits is complete if it covers every sum of two squares. -/
def shapesCheck {GCase : Type*} (b : ℕ) (pool : List GCase) (coords : GCase → ℤ×ℤ) : Bool :=
  (List.range 101).all fun k =>
    let rem := b-k^2
    let u := (k:ℤ)^2
    let v := (rem:ℤ)
    if k^2≤b ∧ rem.sqrt^2=rem then
      pool.any (fun x=>orbitMatches (u*(u-3*v)^2) (v*(3*u-v)^2) (coords x))
    else true

theorem shapesCheck_sound {GCase : Type*} {b : ℕ} {pool : List GCase} {coords : GCase → ℤ×ℤ}
    (hb : b≤10000) (checked : shapesCheck b pool coords = true)
    (B : GaussianInt) (norm : B.norm=(b:ℤ)) :
    ∃ t∈pool, ((B^3).re^2=(coords t).1^2 ∧ (B^3).im^2=(coords t).2^2) ∨
      ((B^3).re^2=(coords t).2^2 ∧ (B^3).im^2=(coords t).1^2) := by
  have hB : B.re^2+B.im^2=(b:ℤ) := by simpa [Zsqrtd.norm,pow_two] using norm
  have hre : (B.re.natAbs:ℤ)^2=B.re^2 := by simp
  have him : (B.im.natAbs:ℤ)^2=B.im^2 := by simp
  have hnat : B.re.natAbs^2+B.im.natAbs^2=b := by
    exact_mod_cast (show (B.re.natAbs:ℤ)^2 + (B.im.natAbs:ℤ)^2 = (b:ℤ) by rw [hre,him,hB])
  have small : B.re.natAbs<101 := by nlinarith
  have hr : b-B.re.natAbs^2=B.im.natAbs^2 := by omega
  have h:=List.all_eq_true.mp checked B.re.natAbs (List.mem_range.mpr small)
  dsimp only at h
  have ok : B.re.natAbs^2≤b ∧ (b-B.re.natAbs^2).sqrt^2=b-B.re.natAbs^2 := by
    rw [hr,Nat.sqrt_eq'];omega
  rw [if_pos ok] at h
  obtain ⟨t,mem,found⟩:=List.any_eq_true.mp h
  refine ⟨t,mem,?_⟩
  simp only [orbitMatches,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at found
  have c : (B^3).re^2 = B.re^2*(B.re^2-3*B.im^2)^2 := by
    simp [pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul]; ring
  have d : (B^3).im^2 = B.im^2*(3*B.re^2-B.im^2)^2 := by
    simp [pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul]; ring
  rw [c,d]
  rw [hr] at found
  simpa [hre,him] using found

end PrimeQuartic191889.General

namespace PrimeQuartic191889.AllSmall

def survivor (h : Chart) (b : QuarticBox) (v i : ℕ) : Bool :=
  let m:=(i:ℤ)-b.U
  let n:ℤ:=v
  if m.natAbs.gcd n.natAbs ≠ 1 then true else
    let z:=(b.eval m n).natAbs
    if z.sqrt^2 ≠ z then true else !(feasible h (h.u m n) (h.v m n))

theorem misses {h : Chart} {b : QuarticBox}
    (good : Compound.Good h) (bounds : h.Bounds) (eq : h.asBox=b)
    {u v : ℤ} (hrow : ∀n≤b.V, ∀i<2*b.U+1, IsCoprime ((i:ℤ)-b.U) (n:ℤ) →
      (∃ z : ℤ, b.eval ((i:ℤ)-b.U) n=z^2 ∨ b.eval ((i:ℤ)-b.U) n= -(z^2)) → survivor h b n i=true) :
    ¬ Parameters h u v := by
  intro par
  obtain ⟨m,n,hm,hn,hv,cop,pars⟩:=Compound.rectangle good bounds par
  have hit:=box_square pars
  rw [eq] at hit
  have hU : b.U=h.U := by rw [←eq];rfl
  have hV : b.V=h.V := by rw [←eq];rfl
  let i:=(m+(h.U:ℤ)).toNat
  have mi : (i:ℤ)-b.U=m := by dsimp [i];have := (abs_le.mp hm).1;rw [Int.toNat_of_nonneg (by omega)];omega
  have no : ((n.toNat:ℕ):ℤ)=n := Int.toNat_of_nonneg hn
  have ix : i<2*b.U+1 := by have := (abs_le.mp hm).2;omega
  have H:=hrow n.toNat (by omega) i ix (by simpa [mi,no] using cop) (by simpa [mi,no] using hit)
  have gcd : m.natAbs.gcd n.natAbs=1 := Int.isCoprime_iff_nat_coprime.mp cop
  have sq : (b.eval m n).natAbs.sqrt^2=(b.eval m n).natAbs := by
    obtain ⟨z,w|w⟩:=hit <;> simp [w,Int.natAbs_pow,Nat.sqrt_eq']
  simp [survivor,mi,no,gcd,sq,feasible_of_params pars] at H

abbrev window (h : Chart) (b : QuarticBox) (ps : List ℕ) (lo len : ℕ) :=
  scanDirections b ps true (survivor h b) (2*b.U+1) lo len

theorem window_sound {h : Chart} {b : QuarticBox} {ps : List ℕ} (hp : ∀p∈ps,p.Prime)
    {lo len n i : ℕ} (hl : lo≤n) (hh : n<lo+len) (hi : i<2*b.U+1)
    (cop : IsCoprime ((i:ℤ)-b.U) (n:ℤ)) (hit : ∃ z : ℤ, b.eval ((i:ℤ)-b.U) n=z^2 ∨ b.eval ((i:ℤ)-b.U) n= -(z^2))
    (ok : window h b ps lo len=true) : survivor h b n i=true := by
  obtain ⟨z,sg⟩:=hit
  obtain ⟨neg,hs⟩ : ∃ neg : Bool,b.signed neg ((i:ℤ)-b.U) n=z^2 := by
    rcases sg with e|e
    · exact ⟨false,e⟩
    · exact ⟨true,by simp [QuarticBox.signed,e]⟩
  exact scanDirections_sound hp hi hl hh cop hs (Or.inl rfl) ok

end PrimeQuartic191889.AllSmall

namespace PrimeQuartic191889.AllSmall
def qs29 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
theorem primes29 : ∀ p∈qs29,p.Prime := by decide
def qs43 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
theorem primes43 : ∀ p∈qs43,p.Prime := by decide
def qs61 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]
theorem primes61 : ∀ p∈qs61,p.Prime := by decide
end PrimeQuartic191889.AllSmall

namespace PrimeQuartic191889.AllSmall

structure Shape (b : ℕ) where
  P : ℤ
  Q : ℤ
  impossible : ∀ {s t x y : ℤ}, Solution b P Q s t x y →
    (∀ r : ℕ, r.Prime → r∣b → ¬(r:ℤ)∣x) → False

def primeShape (h : Chart) (valid : h.Valid) (no : ∀ {u v : ℤ}, ¬Parameters h u v) :
    Shape h.p where
  P := h.P
  Q := h.Q
  impossible sol _ := by
    obtain ⟨_,_,hp⟩ := cover h valid sol
    exact no hp

def doubleShape (a b : Chart) (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (lp : 2<p) (lq : 2<q)
    (fac : a.p=p*q) (sameN : b.p=a.p) (sameP : b.P=a.P) (sameQ : b.Q=a.Q)
    (ga : Compound.Good a) (gb : Compound.Good b)
    (pa : ¬(p:ℤ)∣a.x₀) (pb : ¬(p:ℤ)∣b.x₀) (qa : ¬(q:ℤ)∣a.x₀) (qb : ¬(q:ℤ)∣b.x₀)
    (flags : aligned p a b ∧ opposed q a b ∨ aligned q a b ∧ opposed p a b)
    (noA : ∀ {u v : ℤ}, ¬Parameters a u v) (noB : ∀ {u v : ℤ}, ¬Parameters b u v) :
    Shape a.p where
  P := a.P
  Q := a.Q
  impossible sol units := by
    have px := units p hp (fac ▸ dvd_mul_right _ _)
    have qx := units q hq (fac ▸ dvd_mul_left _ _)
    obtain ⟨h,hh,x',hs,hu,hv⟩ := composite_sign_select a b hp hq lp lq pa pb qa qb px qx flags sol
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with rfl|rfl
    · obtain ⟨_,_,h⟩ := Compound.cover ga hs hp hq lp lq fac hu hv
      exact noA h
    · rw [←sameN,←sameP,←sameQ] at hs
      obtain ⟨_,_,h⟩ := Compound.cover gb hs hp hq lp lq (sameN.trans fac) hu hv
      exact noB h

def badShape (b p : ℕ) (P Q : ℤ) (hp : p.Prime) (dp : p∣b) (hn : P^2+Q^2=(b:ℤ)^3)
    (bad : ∀ i : Fin p, ((i.val:ℤ)^2)%(p:ℤ) ≠ P%(p:ℤ)) : Shape b where
  P := P
  Q := Q
  impossible sol units := General.impossible_mod_prime hp (by exact_mod_cast dp) hn bad (units p hp dp) sol.real

def Cleared (b : ℕ) : Prop :=
  ∀ B W : GaussianInt, B.norm=(b:ℤ) →
    let a:=B^3*W^2
    0<a.re → a.re≤a.im → IsSquare a.re → IsSquare a.im → a.re.natAbs.Coprime a.im.natAbs →
      a.norm<capNorm → False

theorem clearNorm (b p : ℕ) (hp : p.Prime) (hpb : p∣b) (limit : b≤10000) (pool : List (Shape b))
    (cert : General.shapesCheck b pool (fun v=>(v.P,v.Q))=true) : Cleared b := by
  intro B W norm
  dsimp only
  intro pos ord sqx sqy cop bound
  obtain ⟨S,_,horb⟩:=General.shapesCheck_sound limit cert B norm
  obtain ⟨_,_,_,_,hsol,units⟩:=General.normalize hp hpb B W norm S.P S.Q horb pos ord sqx sqy cop bound
  exact S.impossible hsol units

end PrimeQuartic191889.AllSmall

namespace PrimeQuartic191889.AllSmall

private def pc0 : List Chart := [
  ⟨17,52,47,404,-321,3914,73,-58,4,2829,5,3536,158340380,8952,5163⟩,
  ⟨41,236,115,70,-23,1184,-3,1,1,-51,2,-101,81816422,5075,2274⟩,
  ⟨73,549,296,395,-197,10508,-2,1,1,-53,-4,213,53080649,2577,1897⟩,
  ⟨89,835,88,73,-17,2104,-30,7,1,-865,1,-864,45749449,2192,1691⟩,
  ⟨97,908,297,152,-53,4818,-43,15,1,-1363,0,1,42889360,3838,763⟩,
  ⟨113,1001,664,303,-124,11243,22,-9,1,816,3,2449,38248952,1659,1581⟩,
  ⟨137,1388,803,263,-122,11264,-97,45,-2,8309,1,-4154,33104569,1589,1187⟩,
  ⟨193,2681,36,257,-5,13308,103,-2,-2,-10667,1,5334,25601204,1080,931⟩,
  ⟨233,3544,299,271,20,15988,-122,-9,1,-7198,2,-14395,22228565,938,928⟩,
  ⟨241,2636,2655,139,-130,10116,-31,29,1,-2256,-1,2257,21672828,1463,581⟩,
  ⟨257,4048,767,262,-49,16966,123,-23,1,7965,-1,-7964,20652780,1610,404⟩,
  ⟨281,3715,2896,274,-195,21145,-111,79,1,-8566,-1,8567,19315174,1651,387⟩,
  ⟨313,3419,4356,483,-415,44216,-206,177,1,-18858,-4,75433,17814355,1177,521⟩,
  ⟨337,6183,208,16,1,1253,-1,0,0,1,1,-79,16854114,1525,308⟩,
  ⟨353,6424,1649,89,10,6878,-9,-1,1,-696,0,1,16277861,753,732⟩,
  ⟨401,7940,1199,470,91,39820,-31,-6,-2,5253,1,-2626,14793471,801,605⟩,
  ⟨409,7460,3573,393,-142,37424,-119,43,1,-11332,1,-11331,14575917,1266,282⟩,
  ⟨433,8676,2431,443,-160,42722,36,-13,1,3472,-2,-6943,13965691,879,379⟩,
  ⟨449,5060,8057,260,-209,31570,-51,41,1,-6193,2,-12385,13590756,800,465⟩,
  ⟨457,5228,8253,201,-218,26192,71,-77,1,9252,-1,-9251,13411928,860,410⟩,
  ⟨521,11869,740,95,18,10037,-37,-7,0,1,1,-3909,12156262,620,490⟩,
  ⟨569,2140,13403,242,-345,45920,47,-67,1,8918,1,8919,11378740,900,310⟩,
  ⟨577,13752,1727,171,-28,20196,55,-9,1,6496,0,1,11260210,540,383⟩,
  ⟨593,12184,7751,311,-150,40342,-85,41,1,-11026,0,1,11031570,765,273⟩,
  ⟨601,12024,8515,468,-337,62880,25,-18,1,3359,0,1,10921254,928,218⟩,
  ⟨617,13232,7733,46,-7,5686,-13,2,0,1,1,-1608,10708151,783,290⟩,
  ⟨641,14425,7436,401,-275,53560,35,-24,1,4675,-1,-4674,10406024,760,278⟩,
  ⟨673,2231,17316,37,-55,8172,-2,3,0,1,1,-443,10032682,697,319⟩,
  ⟨761,15941,13660,285,-161,46208,131,-74,1,21239,1,21240,9149342,451,337⟩,
  ⟨769,20772,4825,386,11,55240,35,1,1,5009,-1,-5008,9077862,512,305⟩,
  ⟨809,19852,11635,488,-103,75410,199,-42,1,30751,1,30752,8739105,651,224⟩,
  ⟨857,22997,10028,123,-47,20324,-34,13,0,1,1,-5618,8369369,374,303⟩,
  ⟨881,25904,3575,225,-16,36476,-14,1,1,-2270,1,-2269,8197783,379,306⟩,
  ⟨929,23740,15433,352,-137,63122,-167,65,1,-29947,-1,29948,7878011,464,241⟩,
  ⟨937,12168,25973,499,-274,96014,-224,123,1,-43101,2,-86201,7827510,455,291⟩,
  ⟨953,7756,28379,349,-292,77894,-49,41,1,-10937,1,-10936,7728740,452,282⟩,
  ⟨977,28303,11468,232,-67,41867,-45,13,1,-8121,0,1,7585905,362,271⟩,
  ⟨1009,31905,3052,221,9,39288,49,2,1,8711,0,1,7404743,339,284⟩,
  ⟨1033,31904,9189,349,-178,63378,100,-51,1,18160,0,1,7275337,448,234⟩,
  ⟨1049,30368,15235,309,-46,57170,-47,7,1,-8696,0,1,7191951,408,243⟩,
  ⟨1097,36272,2117,261,16,49436,-49,-3,1,-9281,0,1,6954619,333,252⟩,
  ⟨1129,35740,12717,80,-33,16030,17,-7,0,1,1,3407,6806250,436,180⟩,
  ⟨1153,29601,25624,461,-328,104189,-52,37,1,-11752,-1,11753,6699716,332,246⟩,
  ⟨1193,37739,16544,186,-77,39443,29,-12,0,1,1,6150,6530524,277,255⟩,
  ⟨1201,31176,27575,405,-362,95466,113,-101,1,26636,1,26637,6497871,377,197⟩,
  ⟨1217,42032,5983,279,16,56636,122,7,1,24765,1,24766,6433694,300,270⟩,
  ⟨1249,42705,11168,323,-107,68836,160,-53,1,34098,1,34099,6309668,288,238⟩,
  ⟨1289,28888,36155,268,-331,72968,-17,21,1,-4629,1,-4628,6162241,288,258⟩,
  ⟨1297,46548,3887,4,-1,854,1,0,0,1,1,223,6133712,1928,35⟩,
  ⟨1321,19315,43956,47,-69,15356,15,-22,0,1,1,4900,6049942,490,156⟩]

private def pc1 : List Chart := [
  ⟨1361,7409,49660,175,-179,55684,44,-45,1,14000,0,1,5916090,287,265⟩,
  ⟨1409,30548,43175,57,-34,15208,-5,3,0,1,1,-1336,5764280,482,138⟩,
  ⟨1433,43549,32344,67,-30,16921,-29,13,0,1,1,-7325,5691722,435,135⟩,
  ⟨1481,15995,54704,126,-163,45563,-17,22,0,1,1,-6148,5552800,286,228⟩,
  ⟨1489,57340,3663,431,-26,103416,-116,7,1,-27834,1,-27833,5530410,224,207⟩,
  ⟨1553,18016,58489,127,-176,48448,-57,79,0,1,1,-21745,5358580,277,219⟩,
  ⟨1601,63880,4799,35,-6,8830,6,-1,0,1,1,1514,5237630,578,79⟩,
  ⟨1609,62920,14373,484,9,120868,215,4,1,53691,1,53692,5218087,287,179⟩,
  ⟨1657,7668,67013,4,-19,2746,-1,5,0,1,1,-698,5104303,1389,56⟩,
  ⟨1697,20108,66953,104,-269,50086,29,-75,0,1,1,13966,5013799,294,210⟩,
  ⟨1721,49480,51469,113,-76,35072,-55,37,0,1,1,-17071,4961268,305,149⟩,
  ⟨1753,63261,37216,117,-14,31233,-25,3,0,1,1,-6675,4893188,341,143⟩,
  ⟨1777,68912,29367,104,-41,29664,33,-13,0,1,1,9413,4843539,312,121⟩,
  ⟨1801,17605,74376,199,-273,86408,78,-107,1,33868,0,1,4795049,235,210⟩,
  ⟨1873,41679,69524,45,-7,11232,13,-2,0,1,1,3239,4656129,619,85⟩,
  ⟨1889,29320,76687,149,-394,71438,-45,119,0,1,1,-21575,4626519,255,218⟩,
  ⟨1913,71251,43864,94,-17,27371,-11,2,0,1,1,-3204,4582918,356,116⟩,
  ⟨1993,60931,64836,35,9,5372,-4,-1,0,1,1,-629,4444244,1159,70⟩,
  ⟨2017,74492,51543,167,-68,53886,-27,11,0,1,1,-8713,4404523,253,144⟩,
  ⟨2081,19721,92860,9,-5,3076,2,-1,0,1,1,657,4302534,1119,36⟩,
  ⟨2089,48088,82485,319,-274,125310,-78,67,1,-30640,-1,30641,4290170,213,187⟩,
  ⟨2113,65439,71776,329,-265,122488,-36,29,1,-13403,0,1,4253571,205,164⟩,
  ⟨2129,520,98233,97,-110,45770,15,-17,0,1,1,7076,4229574,289,133⟩,
  ⟨2137,44172,88363,29,-4,7546,-7,1,0,1,1,-1832,4217693,772,58⟩,
  ⟨2153,36371,93044,117,-71,43132,-28,17,0,1,1,-10324,4194163,294,126⟩,
  ⟨2161,83745,55484,297,-64,95673,-116,25,0,1,1,-37368,4182513,201,181⟩,
  ⟨2273,52504,94799,194,-65,64382,3,-1,0,1,1,994,4026973,253,146⟩,
  ⟨2281,93104,56565,120,-97,42208,-47,38,0,1,1,-16531,4016376,291,113⟩,
  ⟨2297,37532,103493,234,-43,63784,49,-9,0,1,1,13355,3995375,265,153⟩,
  ⟨2377,26972,112707,13,-14,6348,1,-1,0,1,1,475,3894094,763,41⟩,
  ⟨2393,63011,98656,365,-301,156088,-154,127,1,-65857,1,-65856,3874550,191,168⟩,
  ⟨2417,28748,115297,136,-149,67574,21,-23,0,1,1,10433,3845660,233,133⟩,
  ⟨2441,36920,114811,95,-142,51830,-2,3,0,1,1,-1092,3817267,271,115⟩,
  ⟨2473,86256,87659,27,-26,11298,-1,1,0,1,1,-419,3780160,529,48⟩,
  ⟨2521,93205,85644,59,-18,21821,23,-7,0,1,1,8504,3726050,403,69⟩,
  ⟨2593,112591,68976,205,-29,73872,99,-14,0,1,1,35674,3648181,219,122⟩,
  ⟨2609,124540,47423,85,36,21170,-26,-11,0,1,1,-6480,3631389,531,84⟩,
  ⟨2617,130203,31148,423,-349,128976,40,-33,0,1,1,12197,3623060,207,199⟩,
  ⟨2633,133364,21629,253,74,83644,-106,-31,0,1,1,-35045,3606535,223,136⟩,
  ⟨2657,111152,80017,353,-58,129434,140,-23,0,1,1,51333,3582075,168,158⟩,
  ⟨2689,66680,122463,234,-29,72506,113,-14,0,1,1,35012,3550056,248,129⟩,
  ⟨2713,24309,139204,73,-5,15184,-29,2,0,1,1,-6041,3526476,618,66⟩,
  ⟨2729,40435,136708,323,-223,147992,-42,29,0,1,1,-19244,3510958,165,164⟩,
  ⟨2753,132964,56441,385,-6,141296,-64,1,0,1,1,-23489,3487977,173,155⟩,
  ⟨2777,25828,144043,299,-214,139856,102,-73,0,1,1,47709,3465344,166,156⟩,
  ⟨2801,136060,58849,478,-441,171572,155,-143,1,55636,0,1,3443051,196,182⟩,
  ⟨2833,34416,146809,243,-94,91842,106,-41,0,1,1,40061,3413842,213,128⟩,
  ⟨2857,120752,93483,136,-161,56544,49,-58,0,1,1,20373,3392311,287,105⟩,
  ⟨2897,41668,150257,178,-57,65068,25,-8,0,1,1,9137,3357121,255,105⟩,
  ⟨2953,99396,125981,406,-207,182484,51,-26,1,22922,0,1,3309259,157,156⟩]

private def pc2 : List Chart := [
  ⟨2969,100280,126947,81,-226,13558,19,-53,0,1,1,3192,3295874,1329,111⟩,
  ⟨3001,71451,148060,65,-189,37248,-11,32,0,1,1,-6302,3269481,414,93⟩,
  ⟨3041,163735,36236,259,-87,106664,-128,43,0,1,1,-52714,3237174,169,107⟩,
  ⟨3049,47115,161632,437,-373,234808,198,-169,1,106388,1,106389,3230801,156,149⟩,
  ⟨3089,155815,72088,160,21,58615,-61,-8,0,1,1,-22349,3199373,269,91⟩,
  ⟨3121,127881,118520,259,-421,108440,8,-13,0,1,1,3350,3174739,244,148⟩,
  ⟨3137,175448,9407,316,-181,113348,-103,59,0,1,1,-36945,3162587,206,132⟩,
  ⟨3169,142615,107172,391,-261,184288,3,-2,1,1414,0,1,3138605,132,128⟩,
  ⟨3209,85277,160540,347,-166,162521,23,-11,0,1,1,10772,3109217,163,135⟩,
  ⟨3217,162008,83943,106,11,40062,-29,-3,0,1,1,-10963,3103416,322,70⟩,
  ⟨3257,155288,102157,267,-458,59002,-130,223,0,1,1,-28725,3074787,484,153⟩,
  ⟨3313,77464,174249,25,-52,17088,-12,25,0,1,1,-8203,3035724,485,43⟩,
  ⟨3329,187175,43108,468,25,199675,131,7,0,1,1,55892,3024774,137,135⟩,
  ⟨3361,137745,137816,133,-220,61925,26,-43,0,1,1,12107,3003149,308,97⟩,
  ⟨3433,199341,26884,81,-5,36396,-16,1,0,1,1,-7190,2955786,279,50⟩,
  ⟨3449,157880,126893,159,-194,76666,50,-61,0,1,1,24110,2945496,247,92⟩,
  ⟨3457,115588,167193,107,-82,58992,-30,23,0,1,1,-16541,2940382,241,70⟩,
  ⟨3529,199045,65808,157,-27,72932,64,-11,0,1,1,29730,2895273,203,70⟩,
  ⟨3593,214004,24221,396,-85,183422,-191,41,0,1,1,-88469,2856508,135,108⟩,
  ⟨3617,136708,169207,422,-277,231116,-195,128,0,1,1,-106796,2842280,129,128⟩,
  ⟨3673,86544,205091,13,-54,7086,-6,25,0,1,1,-3249,2809717,1261,40⟩,
  ⟨3697,212652,72863,49,-4,23146,-12,1,0,1,1,-5671,2796026,374,38⟩,
  ⟨3761,70616,219575,107,-68,60640,-11,7,0,1,1,-6237,2760265,248,65⟩,
  ⟨3769,138203,185580,282,-313,173815,91,-101,0,1,1,56089,2755870,139,104⟩,
  ⟨3793,231759,29276,136,5,65123,27,1,0,1,1,12928,2742781,217,60⟩,
  ⟨3833,236896,13939,319,-272,94864,95,-81,0,1,1,28253,2721286,290,116⟩,
  ⟨3881,200860,134579,235,-228,122770,67,-65,0,1,1,35003,2696004,181,92⟩,
  ⟨3889,178687,163980,49,-59,27480,5,-6,0,1,1,2806,2691844,386,43⟩,
  ⟨3929,241045,50492,23,-18,9551,9,-7,0,1,1,3752,2671264,751,29⟩,
  ⟨4001,117551,224120,255,-313,178616,22,-27,0,1,1,15410,2635129,147,99⟩,
  ⟨4049,2585,257632,99,-164,91223,32,-53,0,1,1,29483,2611665,208,72⟩,
  ⟨4057,236808,103427,142,41,56326,45,13,0,1,1,17847,2607802,297,64⟩,
  ⟨4073,72956,249491,32,-5,12358,13,-2,0,1,1,5001,2600115,617,29⟩,
  ⟨4129,236233,120780,149,68,41289,46,21,0,1,1,12741,2573621,430,66⟩,
  ⟨4153,155664,217709,450,-113,227322,-223,56,0,1,1,-112651,2562459,141,111⟩,
  ⟨4177,109863,246592,64,1,20453,-1,0,0,1,1,-332,2551408,526,39⟩,
  ⟨4201,248120,112149,382,-149,208482,-141,55,0,1,1,-76953,2540468,117,89⟩,
  ⟨4217,133837,238912,289,-447,214856,75,-116,0,1,1,55758,2533236,134,102⟩,
  ⟨4241,271505,50636,49,-37,21536,4,-3,0,1,1,1765,2522476,497,38⟩,
  ⟨4273,279136,10089,305,126,144082,-46,-19,0,1,1,-21731,2508295,173,88⟩,
  ⟨4289,100888,262145,148,-129,102668,-39,34,0,1,1,-27056,2501274,188,68⟩,
  ⟨4297,254088,121573,234,-227,117198,-67,65,0,1,1,-33556,2497781,208,85⟩,
  ⟨4337,166943,231748,396,-49,186473,97,-12,0,1,1,45675,2480483,155,98⟩,
  ⟨4409,273080,105523,228,-163,121588,7,-5,0,1,1,3734,2450040,183,75⟩,
  ⟨4441,64620,288811,88,-351,101886,-1,4,0,1,1,-1158,2436788,227,78⟩,
  ⟨4457,226613,192832,151,-206,86873,11,-15,0,1,1,6330,2430224,243,70⟩,
  ⟨4481,198704,224705,346,-49,175870,113,-16,0,1,1,57436,2420455,153,89⟩,
  ⟨4513,221041,207504,347,75,120712,37,8,0,1,1,12869,2407572,223,88⟩,
  ⟨4561,43020,305009,37,-346,52136,-17,159,0,1,1,-23953,2388544,442,74⟩,
  ⟨4649,69235,309332,13,-55,15640,-4,17,0,1,1,-4813,2354554,590,29⟩]

private def pc3 : List Chart := [
  ⟨4657,307593,79912,173,-216,28761,-4,5,0,1,1,-654,2351520,837,75⟩,
  ⟨4673,96761,304436,89,-275,91384,-11,34,0,1,1,-11295,2345478,229,65⟩,
  ⟨4729,273915,175292,245,-297,133380,33,-40,0,1,1,17967,2324616,205,83⟩,
  ⟨4793,279956,178139,70,-13,40604,27,-5,0,1,1,15658,2301297,293,35⟩,
  ⟨4801,290376,162305,290,-387,131766,3,-4,0,1,1,1365,2298421,237,93⟩,
  ⟨4817,316807,106792,139,13,75376,32,3,0,1,1,17351,2292692,223,50⟩,
  ⟨4889,220363,261340,257,-99,160292,-122,47,0,1,1,-76093,2267322,150,70⟩,
  ⟨4937,100672,331963,64,-261,68152,13,-53,0,1,1,13845,2250769,309,60⟩,
  ⟨4969,348947,30420,178,-151,68811,-33,28,0,1,1,-12753,2239889,328,64⟩,
  ⟨4993,348256,56511,455,-24,270428,19,-1,0,1,1,11292,2231809,110,79⟩,
  ⟨5009,121745,332948,361,-139,216628,-174,67,0,1,1,-104415,2226461,136,82⟩,
  ⟨5081,353720,77821,237,-44,144244,-70,13,0,1,1,-42604,2202756,138,55⟩,
  ⟨5113,293904,217459,323,104,113464,59,19,0,1,1,20723,2192408,243,75⟩,
  ⟨5153,306889,206516,157,-280,40759,60,-107,0,1,1,15585,2179632,646,71⟩,
  ⟨5209,77635,367848,13,-3,6412,-4,1,0,1,1,-2027,2162034,837,14⟩,
  ⟨5233,108521,362664,15,-1,5932,1,0,0,1,1,336,2154593,946,14⟩,
  ⟨5273,355124,143179,193,-56,123326,-31,9,0,1,1,-19809,2142323,154,49⟩,
  ⟨5281,86580,373879,359,-360,310770,1,-1,0,1,1,865,2139889,111,88⟩,
  ⟨5297,237872,303383,374,-113,236386,-139,42,0,1,1,-87856,2135039,129,77⟩,
  ⟨5393,375001,127384,289,108,137821,99,37,0,1,1,47210,2106471,195,67⟩,
  ⟨5417,137293,374308,319,-107,194812,-158,53,0,1,1,-96492,2099467,146,70⟩,
  ⟨5441,294460,272711,115,12,55670,-48,-5,0,1,1,-23242,2092518,297,41⟩,
  ⟨5449,384893,116820,291,-158,183649,35,-19,0,1,1,22089,2090214,139,63⟩,
  ⟨5521,409644,21905,65,4,41386,16,1,0,1,1,10186,2069736,267,26⟩,
  ⟨5569,412280,52353,345,-44,223300,149,-19,0,1,1,96440,2056342,110,58⟩,
  ⟨5641,418275,67436,62,25,33725,-5,-2,0,1,1,-2727,2036626,373,29⟩,
  ⟨5657,405988,127307,38,3,23528,-13,-1,0,1,1,-8056,2032304,393,21⟩,
  ⟨5689,134488,407475,473,-156,294872,94,-31,0,1,1,58599,2023724,118,81⟩,
  ⟨5737,261352,347157,116,-143,98436,43,-53,0,1,1,36489,2011012,185,42⟩,
  ⟨5801,433276,86515,256,135,120494,-55,-29,0,1,1,-25890,1994349,222,60⟩,
  ⟨5849,442645,64532,265,-123,169100,-28,13,0,1,1,-17866,1982061,151,56⟩,
  ⟨5857,155223,420508,76,1,28853,-1,0,0,1,1,-394,1980030,454,29⟩,
  ⟨5881,364275,265904,50,-63,33765,-23,29,0,1,1,-15526,1973967,393,29⟩,
  ⟨5897,189277,411388,169,-174,154499,34,-35,0,1,1,31081,1969949,152,51⟩,
  ⟨5953,366236,277191,147,-4,90742,37,-1,0,1,1,22837,1956034,211,41⟩,
  ⟨6073,423269,211716,407,250,23991,70,43,0,1,1,4107,1926974,1444,73⟩,
  ⟨6089,20837,474680,193,-127,153980,38,-25,0,1,1,30314,1923175,158,51⟩,
  ⟨6113,217321,425684,163,-55,112912,-80,27,0,1,1,-55420,1917509,187,44⟩,
  ⟨6121,126656,461835,405,-64,210232,19,-3,0,1,1,9861,1915629,151,65⟩,
  ⟨6217,354627,338428,206,-361,138451,-101,177,0,1,1,-67879,1893401,224,63⟩,
  ⟨6257,489247,74828,212,153,75377,-97,-70,0,1,1,-34494,1884316,348,53⟩,
  ⟨6329,364133,347740,463,154,140833,3,1,0,1,1,909,1868215,250,69⟩,
  ⟨6337,497772,81863,71,4,49546,-18,-1,0,1,1,-12563,1866446,255,25⟩,
  ⟨6353,478816,164761,178,-41,129502,-13,3,0,1,1,-9458,1862920,151,38⟩,
  ⟨6361,2691,507320,346,-115,201641,-3,1,0,1,1,-1751,1861162,146,58⟩,
  ⟨6449,500240,134057,413,-128,302164,-171,53,0,1,1,-125109,1842082,96,56⟩,
  ⟨6473,516989,62764,425,77,293612,-138,-25,0,1,1,-95338,1836957,109,61⟩,
  ⟨6481,492560,172071,39,8,24704,-5,-1,0,1,1,-3178,1835256,413,19⟩,
  ⟨6521,209869,482960,53,-123,60920,25,-58,0,1,1,28736,1826807,263,30⟩,
  ⟨6529,174655,497808,488,-207,366991,-33,14,0,1,1,-24818,1825128,104,71⟩]

private def pc4 : List Chart := [
  ⟨6553,77544,524771,140,-71,107524,-69,35,0,1,1,-52998,1820112,192,38⟩,
  ⟨6569,247403,471440,99,-371,54800,-4,15,0,1,1,-2206,1816786,544,55⟩,
  ⟨6673,261009,478556,5,1,1216,-1,0,0,1,1,-680,1795508,2907,6⟩,
  ⟨6689,442640,321487,405,-448,316900,-113,125,0,1,1,-88418,1792286,122,68⟩,
  ⟨6737,219868,507377,112,-303,130418,-17,46,0,1,1,-19795,1782700,198,46⟩,
  ⟨6761,425360,357941,120,-19,87200,19,-3,0,1,1,13803,1777952,208,32⟩,
  ⟨6793,535824,162341,1,0,732,0,1,0,1,1,-222,1771667,2148,2⟩,
  ⟨6833,548161,136204,175,-156,104327,46,-41,0,1,1,27426,1763883,241,44⟩,
  ⟨6841,393939,406160,61,-85,53212,28,-39,0,1,1,24428,1762335,289,27⟩,
  ⟨6857,449512,346907,397,-306,336218,-48,37,0,1,1,-40651,1759250,94,55⟩,
  ⟨6961,385660,434241,158,-409,35172,17,-44,0,1,1,3800,1739500,960,58⟩,
  ⟨6977,580228,54457,433,208,271798,102,49,0,1,1,64025,1736508,134,62⟩,
  ⟨7001,563605,159676,323,-31,247904,-125,12,0,1,1,-95939,1732041,114,47⟩,
  ⟨7057,592452,21167,342,299,109548,-167,-146,0,1,1,-53498,1721723,331,61⟩,
  ⟨7121,318656,509465,495,-64,330232,-116,15,0,1,1,-77389,1710104,115,63⟩,
  ⟨7129,337040,498717,345,8,193240,43,1,0,1,1,24082,1708664,163,52⟩,
  ⟨7177,231517,562212,79,-349,65172,12,-53,0,1,1,9907,1700087,448,48⟩,
  ⟨7193,559676,242741,214,47,139684,-41,-9,0,1,1,-26765,1697250,181,41⟩,
  ⟨7297,616473,92188,377,-432,50973,48,-55,0,1,1,6502,1679075,806,65⟩,
  ⟨7321,453780,431819,252,-71,204894,71,-20,0,1,1,57727,1674945,134,43⟩,
  ⟨7369,258372,577405,97,-158,116960,35,-57,0,1,1,42201,1666755,179,33⟩,
  ⟨7393,627121,103896,55,-39,37268,24,-17,0,1,1,16272,1662695,370,21⟩,
  ⟨7417,395333,501732,101,34,11397,-3,-1,0,1,1,-394,1658659,1490,26⟩,
  ⟨7433,586339,258604,430,139,257239,-99,-32,0,1,1,-59227,1655980,145,57⟩,
  ⟨7457,641527,55708,496,-17,398221,-175,6,0,1,1,-140501,1651981,86,51⟩,
  ⟨7481,548845,342704,235,-99,202180,19,-8,0,1,1,16346,1648005,123,38⟩,
  ⟨7489,250640,597663,157,-158,171966,1,-1,0,1,1,1093,1646684,145,38⟩,
  ⟨7529,86933,647480,83,-59,81472,38,-27,0,1,1,37293,1640119,215,26⟩,
  ⟨7537,627372,185887,79,4,61546,-20,-1,0,1,1,-15585,1638813,239,22⟩,
  ⟨7561,657316,13725,421,-240,285334,-107,61,0,1,1,-72518,1634910,132,57⟩,
  ⟨7577,519613,406208,277,-493,156596,-109,194,0,1,1,-61617,1632320,256,60⟩,
  ⟨7649,596585,302668,483,-268,417953,-164,91,0,1,1,-141914,1620783,87,52⟩,
  ⟨7673,376571,556724,77,-65,78832,32,-27,0,1,1,32758,1616979,208,24⟩,
  ⟨7681,435204,513575,470,-461,475604,-209,205,0,1,1,-211492,1615716,83,58⟩,
  ⟨7753,69669,679096,133,-59,107924,-9,4,0,1,1,-7309,1604449,193,30⟩,
  ⟨7793,668536,162281,275,-98,229966,87,-31,0,1,1,72753,1598268,115,38⟩,
  ⟨7817,522587,452288,333,-371,312688,149,-166,0,1,1,139912,1594587,112,50⟩,
  ⟨7841,113839,684920,331,-99,237160,107,-32,0,1,1,76662,1590925,135,46⟩,
  ⟨7873,605511,348364,41,5,29324,8,1,0,1,1,5707,1586073,386,16⟩,
  ⟨7937,700697,94988,513,139,396632,155,42,0,1,1,119839,1576471,101,55⟩,
  ⟨7993,675379,233496,61,-45,49268,19,-14,0,1,1,15351,1568180,296,20⟩,
  ⟨8009,414205,584948,61,-70,67135,-27,31,0,1,1,-29717,1565830,225,21⟩,
  ⟨8017,626417,350532,37,17,15348,13,6,0,1,1,5351,1564658,736,15⟩,
  ⟨8081,108560,718279,368,-109,266524,-27,8,0,1,1,-19557,1555355,128,46⟩,
  ⟨8089,592020,422837,628,-423,593466,-193,130,0,1,1,-182387,1554201,70,57⟩,
  ⟨8161,723320,142641,333,-20,286040,50,-3,0,1,1,42949,1543905,103,39⟩,
  ⟨8209,688985,280152,63,-47,53588,-4,3,0,1,1,-3398,1537130,276,19⟩,
  ⟨8233,75691,743184,239,-105,201964,-66,29,0,1,1,-55776,1533768,141,38⟩,
  ⟨8273,522169,541816,5,-12,1697,-2,5,0,1,1,-260,1528203,3666,8⟩,
  ⟨8297,749203,99308,31,27,2752,8,7,0,1,1,437,1524886,4202,15⟩]

private def pc5 : List Chart := [
  ⟨8329,186525,736892,63,-338,103989,11,-59,0,1,1,18159,1520490,279,38⟩,
  ⟨8353,453879,613844,92,-279,4851,31,-94,0,1,1,1792,1517212,6042,38⟩,
  ⟨8369,565175,516472,2231,-2191,2269168,-502,493,1,-510588,-1,510589,1515036,97,45⟩,
  ⟨8377,751077,154052,401,261,193296,169,110,0,1,1,81461,1513951,206,51⟩,
  ⟨8513,177401,765164,35,-92,60361,8,-21,0,1,1,13792,1495775,267,20⟩,
  ⟨8521,733644,283645,85,4,71386,21,1,0,1,1,17632,1494722,227,20⟩,
  ⟨8537,683683,393392,2,1,691,-1,0,0,1,1,-1410,1492620,3909,3⟩,
  ⟨8609,798577,18160,677,-141,594644,-24,5,0,1,1,-21080,1483248,74,54⟩,
  ⟨8641,408889,691380,455,-211,446316,-69,32,0,1,1,-67684,1479126,91,50⟩,
  ⟨8681,644371,488860,407,35,303352,93,8,0,1,1,69315,1474012,124,45⟩,
  ⟨8689,716588,377505,931,-148,842286,-195,31,1,-176419,0,1,1472994,65,63⟩,
  ⟨8713,207064,786501,50,-3,27418,17,-1,0,1,1,9294,1469950,448,15⟩,
  ⟨8737,169092,798967,284,-277,355486,81,-79,0,1,1,101387,1466920,102,44⟩,
  ⟨8753,698924,426751,465,-158,443152,-103,35,0,1,1,-98161,1464909,84,45⟩,
  ⟨8761,283725,769384,179,-43,142864,25,-6,0,1,1,19948,1463905,173,30⟩,
  ⟨8849,627055,547468,101,41,28432,32,13,0,1,1,8980,1452973,661,22⟩,
  ⟨8929,743220,399383,223,-358,73988,38,-61,0,1,1,12619,1443199,506,44⟩,
  ⟨8969,770245,358072,257,-90,247385,20,-7,0,1,1,19251,1438369,109,31⟩,
  ⟨9001,846549,112240,125,101,41924,-26,-21,0,1,1,-8739,1434532,562,27⟩,
  ⟨9041,852815,108236,399,-395,191900,-100,99,0,1,1,-48091,1429769,230,51⟩,
  ⟨9049,510940,692757,139,-366,109156,-30,79,0,1,1,-23553,1428821,315,40⟩,
  ⟨9137,514537,705728,367,8,255197,-46,-1,0,1,1,-31989,1418487,140,40⟩,
  ⟨9161,120445,868516,7,-30,16195,-3,13,0,1,1,-6962,1415699,563,10⟩,
  ⟨9209,162160,868723,259,-474,433294,-53,97,0,1,1,-88668,1410162,96,46⟩,
  ⟨9241,138115,877536,14,-3,9977,5,-1,0,1,1,3478,1406498,681,7⟩,
  ⟨9257,354692,816973,44,-211,8062,-5,24,0,1,1,-806,1404674,3131,28⟩,
  ⟨9281,429104,784415,486,-449,597650,197,-182,0,1,1,242257,1401949,78,51⟩,
  ⟨9337,302797,849888,127,-33,108064,-50,13,0,1,1,-42552,1395638,198,23⟩,
  ⟨9377,250193,872872,69,-136,113779,34,-67,0,1,1,56062,1391170,186,23⟩,
  ⟨9433,585621,704564,1867,-1935,2222448,-302,313,1,-359496,-1,359497,1384972,85,42⟩,
  ⟨9473,225304,894049,268,-81,231344,-43,13,0,1,1,-37122,1380583,135,33⟩,
  ⟨9497,830027,409412,474,-337,472249,-173,123,0,1,1,-172361,1377966,89,44⟩,
  ⟨9521,277769,886520,1149,-1069,1492340,-158,147,1,-205213,-1,205214,1375360,68,59⟩,
  ⟨9601,693215,635976,177,65,64460,49,18,0,1,1,17831,1366756,396,27⟩,
  ⟨9649,267760,909207,359,-264,433808,34,-25,0,1,1,41083,1361653,93,42⟩,
  ⟨9689,440588,845845,134,-397,168716,-27,80,0,1,1,-33992,1357435,208,36⟩,
  ⟨9697,230607,926632,56,-9,40479,25,-4,0,1,1,18049,1356595,343,14⟩,
  ⟨9721,499725,817856,99,-350,18945,-28,99,0,1,1,-5308,1354082,1800,35⟩,
  ⟨9769,146872,954315,4,-3,4892,-1,1,0,1,1,-1396,1349089,877,4⟩,
  ⟨9817,965547,117548,23,19,7712,6,5,0,1,1,1893,1344139,1361,10⟩,
  ⟨9833,888851,400844,226,-73,232139,-65,21,0,1,1,-66766,1342498,112,26⟩,
  ⟨9857,188057,960388,173,-73,169952,64,-27,0,1,1,62867,1340046,153,26⟩,
  ⟨9929,75395,986492,29,-41,47776,-12,17,0,1,1,-19788,1332751,282,13⟩]

private def primeCharts : List Chart := pc0 ++ pc1 ++ pc2 ++ pc3 ++ pc4 ++ pc5

private def doublePairs : List (ℕ × ℕ × Chart × Chart) := [
  (17,41,⟨697,17072,6867,32,-23,4308,7,-5,0,1,1,944,9772457,964,225⟩,⟨697,17072,6867,381,-88,52976,13,-3,1,1808,-1,-1807,9772457,433,405⟩),
  (17,73,⟨1241,14636,41195,291,-236,77990,-127,103,1,-34037,-1,34038,6340150,362,237⟩,⟨1241,14636,41195,87,-178,30380,22,-45,0,1,1,7682,6340150,363,252⟩),
  (17,97,⟨1649,61175,27232,247,-137,66536,119,-66,0,1,1,32056,5122864,218,216⟩,⟨1649,61175,27232,228,-53,60551,-43,10,0,1,1,-11420,5122864,227,204⟩),
  (17,113,⟨1921,81575,20844,324,-25,94075,13,-1,0,1,1,3774,4568597,203,202⟩,⟨1921,81575,20844,432,-101,127321,77,-18,1,22694,0,1,4568597,221,154⟩),
  (17,193,⟨3281,124135,141104,295,-471,149920,-119,190,0,1,1,-60476,3057902,182,144⟩,⟨3281,124135,141104,365,-347,193220,-142,135,0,1,1,-75171,3057902,138,133⟩),
  (41,89,⟨3649,116793,186940,259,-279,160500,13,-14,0,1,1,8056,2823566,152,106⟩,⟨3649,116793,186940,359,-229,199160,-58,37,0,1,1,-32177,2823566,134,120⟩),
  (17,233,⟨3961,151020,198341,118,-189,74532,5,-8,0,1,1,3159,2655062,241,71⟩,⟨3961,151020,198341,277,-226,169432,38,-31,0,1,1,23243,2655062,141,95⟩),
  (41,97,⟨3977,174512,180133,117,-112,70148,-47,45,0,1,1,-28179,2647047,213,59⟩,⟨3977,174512,180133,429,-298,250354,-131,91,0,1,1,-76449,2647047,120,113⟩),
  (17,241,⟨4097,12287,261952,43,-419,85468,-4,39,0,1,1,-7952,2588683,287,93⟩,⟨4097,12287,261952,23,-343,51904,11,-164,0,1,1,24822,2588683,420,83⟩),
  (17,313,⟨5321,387205,26944,487,346,190783,38,27,0,1,1,14885,2127812,195,96⟩,⟨5321,387205,26944,299,102,170131,85,29,0,1,1,48364,2127812,153,67⟩),
  (41,137,⟨5617,29888,419913,47,-88,57516,-8,15,0,1,1,-9796,2043149,261,35⟩,⟨5617,29888,419913,351,-64,149752,-170,31,0,1,1,-72532,2043149,183,64⟩),
  (17,337,⟨5729,331292,279785,131,-236,67330,5,-9,0,1,1,2575,2013118,367,56⟩,⟨5729,331292,279785,107,-44,76066,-17,7,0,1,1,-12087,2013118,209,36⟩),
  (17,353,⟨6001,256545,387676,347,20,159395,52,3,0,1,1,23884,1944288,184,63⟩,⟨6001,256545,387676,351,-8,183759,44,-1,0,1,1,23033,1944288,162,63⟩),
  (17,353,⟨6001,216180,411551,189,-472,181626,-2,5,0,1,1,-1921,1944288,175,68⟩,⟨6001,216180,411551,65,-146,64160,-4,9,0,1,1,-3947,1944288,273,37⟩),
  (17,401,⟨6817,469233,310832,9,-16,2721,4,-7,0,1,1,1402,1766987,2576,12⟩,⟨6817,469233,310832,229,-211,183724,89,-82,0,1,1,71404,1766987,145,47⟩),
  (17,409,⟨6953,164824,555851,17,-50,24094,-1,3,0,1,1,-1420,1741001,436,18⟩,⟨6953,164824,555851,169,-372,227572,5,-11,0,1,1,6732,1741001,134,52⟩),
  (17,409,⟨6953,219989,536416,281,-433,326588,-61,94,0,1,1,-70897,1741001,106,60⟩,⟨6953,219989,536416,187,-386,228811,78,-161,0,1,1,95440,1741001,134,52⟩),
  (17,449,⟨7633,641799,181144,576,-355,454017,-245,151,0,1,1,-193114,1623330,97,63⟩,⟨7633,641799,181144,1800,-707,1489857,443,-174,1,366670,1,366671,1623330,75,61⟩),
  (41,193,⟨7913,628576,316811,425,106,279158,4,1,0,1,1,2626,1580056,133,52⟩,⟨7913,628576,316811,146,13,109954,-45,-4,0,1,1,-33893,1580056,192,30⟩),
  (73,113,⟨8249,660832,353005,1262,29,1012954,87,2,1,69831,0,1,1531536,83,63⟩,⟨8249,660832,353005,2096,-1603,1891352,-693,530,1,-625337,-1,625338,1531536,99,49⟩),
  (17,521,⟨8857,519363,651968,2027,-963,2048796,-863,410,1,-872280,1,-872279,1451989,100,42⟩,⟨8857,519363,651968,566,-369,606627,181,-118,0,1,1,193992,1451989,79,54⟩),
  (41,233,⟨9553,801999,478124,232,71,152881,49,15,0,1,1,32285,1371903,193,31⟩,⟨9553,801999,478124,128,-225,8871,33,-58,0,1,1,2392,1371903,3389,32⟩),
  (17,569,⟨9673,797536,518661,455,-464,460872,-101,103,0,1,1,-102303,1359119,97,47⟩,⟨9673,797536,518661,455,-342,482954,153,-115,0,1,1,162400,1359119,82,41⟩),
  (17,569,⟨9673,741221,596376,459,197,139796,226,97,0,1,1,68825,1359119,299,43⟩,⟨9673,741221,596376,75,-59,82868,14,-11,0,1,1,15469,1359119,190,16⟩)]

private def badEntries : List (ℕ × ℕ × ℤ × ℤ) := [(697,17,17677,5112),(1241,17,42460,10411),(1513,17,47556,34669),(1513,17,43821,39284),(1649,17,33257,58120),(1921,17,83260,12519),(2329,17,34435,106992),(2329,17,109917,23480),(2993,41,132991,95524),(2993,41,163604,6721),(3281,17,137720,127879),(3649,41,75257,207180),(3961,17,182116,170235),(3977,41,248443,34328),(4097,17,261857,14168),(4369,17,150372,246545),(4369,17,230140,174447),(4633,41,41589,312596),(4633,41,159876,271819),(5321,17,382520,65819),(5617,41,349128,235223),(5729,17,311740,301417),(6817,17,435528,356527),(7081,73,105715,586404),(7081,73,431821,410580),(7361,17,565409,281360),(7361,17,534184,336895),(7633,17,656784,115559),(7769,17,116035,674872),(7769,17,659747,183440),(7913,41,299819,636856),(8249,73,746093,68240),(8633,89,327899,732044),(8633,89,784316,168091),(8857,17,582408,596323),(9553,41,336996,870769),(9809,17,556540,796273),(9809,17,736148,633935)]

private def compEntries : List (ℕ × ℕ) := [(697,17),(1241,17),(1513,17),(1649,17),(1921,17),(2329,17),(2993,41),(3281,17),(3649,41),(3961,17),(3977,41),(4097,17),(4369,17),(4633,41),(5321,17),(5617,41),(5729,17),(6001,17),(6817,17),(6953,17),(7081,73),(7361,17),(7633,17),(7769,17),(7913,41),(8249,73),(8633,89),(8857,17),(9553,41),(9673,17),(9809,17)]

private def qsFor (h : Chart) : List ℕ :=
  if h.U * h.V < 29000 then qs29 else if h.U * h.V < 500000 then qs43 else qs61

private theorem primesFor (h : Chart) : ∀ p ∈ qsFor h, p.Prime := by
  unfold qsFor; split_ifs; exacts [primes29, primes43, primes61]

private def stepFor (h : Chart) : ℕ :=
  if h.V ≤ 1500 then h.V + 1 else if h.U > 6000 then 502 else if h.U > 3000 then 886 else 1500

private theorem stepFor_pos (h : Chart) : 0 < stepFor h := by
  unfold stepFor; split_ifs <;> omega

private def checkWin (h : Chart) (lo len : ℕ) : Bool :=
  match h.asBox with
  | ⟨A, B, C, D, E, U, V⟩ => window h ⟨A, B, C, D, E, U, V⟩ (qsFor h) lo len

private def checkChart (h : Chart) : Bool :=
  match h.asBox with
  | ⟨A, B, C, D, E, U, V⟩ =>
    let b : QuarticBox := ⟨A, B, C, D, E, U, V⟩
    let ps := qsFor h
    let s := stepFor h
    (List.range (h.V / s + 1)).all fun k =>
      window h b ps (k * s) (min s (h.V + 1 - k * s))

private def checkAt (L : List Chart) (i : ℕ) : Bool :=
  match L[i]? with | some h => checkChart h | none => true

private def checkDAt (i : ℕ) : Bool :=
  match doublePairs[i]? with | some x => checkChart x.2.2.1 && checkChart x.2.2.2 | none => true

private def c0 : Chart := pc0[0]'(by decide)

set_option maxHeartbeats 0 in
private theorem wC0a : ∀ k : Fin 6, checkWin c0 (k.1 * 502) (min 502 (5164 - k.1 * 502)) = true := by
  intro k; fin_cases k <;> decide +kernel
set_option maxHeartbeats 0 in
private theorem wC0b : ∀ k : Fin 5, checkWin c0 ((k.1 + 6) * 502) (min 502 (5164 - (k.1 + 6) * 502)) = true := by
  intro k; fin_cases k <;> decide +kernel
set_option maxHeartbeats 0 in
private theorem wP0a : ∀ i : Fin 15, checkAt pc0 (i.1 + 1) = true := by intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
private theorem wP0b : ∀ i : Fin 34, checkAt pc0 (i.1 + 16) = true := by intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
private theorem wP1 : ∀ i : Fin 50, checkAt pc1 i.1 = true := by intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
private theorem wP2 : ∀ i : Fin 50, checkAt pc2 i.1 = true := by intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
private theorem wP3 : ∀ i : Fin 50, checkAt pc3 i.1 = true := by intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
private theorem wP4 : ∀ i : Fin 50, checkAt pc4 i.1 = true := by intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
private theorem wP5 : ∀ i : Fin 43, checkAt pc5 i.1 = true := by intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
private theorem wDa : ∀ i : Fin 12, checkDAt i.1 = true := by intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
private theorem wDb : ∀ i : Fin 12, checkDAt (i.1 + 12) = true := by intro i; fin_cases i <;> decide +kernel

private theorem no_of_check {h : Chart} (hchk : checkChart h = true) (good : Compound.Good h) (bd : h.Bounds)
    {u v : ℤ} : ¬ Parameters h u v := by
  apply misses good bd rfl
  intro n hV i hi hc hs
  change n ≤ h.V at hV
  set s := stepFor h
  have hspos : 0 < s := stepFor_pos h
  have hk : n / s < h.V / s + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right hV)
  simp only [checkChart, List.all_eq_true, List.mem_range] at hchk
  have hok : window h h.asBox (qsFor h) (n / s * s) (min s (h.V + 1 - n / s * s)) = true := hchk (n / s) hk
  have hlo : n / s * s ≤ n := Nat.div_mul_le_self n s
  have hhi : n < n / s * s + min s (h.V + 1 - n / s * s) := by
    have hdm : n / s * s + n % s = n := by rw [mul_comm]; exact Nat.div_add_mod n s
    have := Nat.mod_lt n hspos
    omega
  exact window_sound (primesFor h) hlo hhi hi hc hs hok

private theorem checkChart_c0 : checkChart c0 = true := by
  have hV : c0.V = 5163 := rfl
  have hs : stepFor c0 = 502 := rfl
  simp only [checkChart, hV, hs, List.all_eq_true, List.mem_range]
  intro k hk
  by_cases h6 : k < 6
  · exact wC0a ⟨k, h6⟩
  · have h5 : k - 6 < 5 := by omega
    have hkeq : k - 6 + 6 = k := by omega
    have hw := wC0b ⟨k - 6, h5⟩
    simpa only [checkWin, hkeq] using hw

private theorem check_of_list {L : List Chart} {n : ℕ} (hlen : L.length = n)
    (hall : ∀ i : Fin n, checkAt L i.1 = true) {h : Chart} (hm : h ∈ L) : checkChart h = true := by
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hm
  have hchk := hall ⟨idx, hlen ▸ hidx⟩
  rw [← hget]
  simpa [checkAt, List.getElem?_eq_getElem hidx] using hchk

private theorem check_pc0 {h : Chart} (hm : h ∈ pc0) : checkChart h = true := by
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hm
  have hlen : pc0.length = 50 := rfl
  rw [← hget]
  by_cases h0 : idx = 0
  · subst h0; exact checkChart_c0
  · by_cases h16 : idx < 16
    · have hchk := wP0a ⟨idx - 1, by omega⟩
      have heq : idx - 1 + 1 = idx := by omega
      simpa [checkAt, heq, List.getElem?_eq_getElem hidx] using hchk
    · have hchk := wP0b ⟨idx - 16, by omega⟩
      have heq : idx - 16 + 16 = idx := by omega
      simpa [checkAt, heq, List.getElem?_eq_getElem hidx] using hchk

private theorem check_prime {h : Chart} (hm : h ∈ primeCharts) : checkChart h = true := by
  simp only [primeCharts, List.mem_append] at hm
  rcases hm with (((((hm | hm) | hm) | hm) | hm) | hm)
  · exact check_pc0 hm
  · exact check_of_list (n := 50) rfl wP1 hm
  · exact check_of_list (n := 50) rfl wP2 hm
  · exact check_of_list (n := 50) rfl wP3 hm
  · exact check_of_list (n := 50) rfl wP4 hm
  · exact check_of_list (n := 43) rfl wP5 hm

private theorem check_double {x} (hm : x ∈ doublePairs) : checkChart x.2.2.1 = true ∧ checkChart x.2.2.2 = true := by
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hm
  have hlen : doublePairs.length = 24 := rfl
  have hchk : checkDAt idx = true := by
    by_cases h12 : idx < 12
    · exact wDa ⟨idx, h12⟩
    · have heq : idx - 12 + 12 = idx := by omega
      simpa [heq] using wDb ⟨idx - 12, by omega⟩
  rw [← hget]
  simpa [checkDAt, List.getElem?_eq_getElem hidx, Bool.and_eq_true] using hchk

private def smallPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]

private theorem smallPrimes_prime : ∀ d ∈ smallPrimes, d.Prime := by decide

private theorem smallPrimes_complete {d : ℕ} (hd : d.Prime) (hlt : d < 100) : d ∈ smallPrimes := by
  have hall : (List.range 100).all (fun k => !decide k.Prime || decide (k ∈ smallPrimes)) = true := by decide +kernel
  have h := List.all_eq_true.mp hall d (List.mem_range.mpr hlt)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h
  exact h.resolve_left (not_not.mpr hd)

private def isPrimeB (p : ℕ) : Bool :=
  2 ≤ p && smallPrimes.all fun d => p ≤ d || p % d != 0

private theorem isPrimeB_sound {p : ℕ} (hle : p ≤ 10000) (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  by_contra hnp
  have hmf := Nat.minFac_prime (by omega : p ≠ 1)
  have hle_sq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hle100 : p.minFac ≤ 100 := by nlinarith
  have hne100 : p.minFac ≠ 100 := fun he => by rw [he] at hmf; exact absurd hmf (by decide)
  have hlt100 : p.minFac < 100 := by omega
  have hltp : p.minFac < p := by
    have := hmf.two_le; nlinarith
  have hmem := smallPrimes_complete hmf hlt100
  have hres := h.2 p.minFac hmem
  have hmod : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)
  omega

private def primeMeta (h : Chart) : Bool :=
  isPrimeB h.p && decide (2 < h.p ∧ Compound.Good h ∧ ¬(h.p : ℤ) ∣ h.x₀ ∧ h.Bounds ∧ h.p ≤ 10000) &&
  General.shapesCheck h.p [(h.P, h.Q)] id

private theorem pm0 : pc0.all primeMeta = true := by decide +kernel
private theorem pm1 : pc1.all primeMeta = true := by decide +kernel
private theorem pm2 : pc2.all primeMeta = true := by decide +kernel
private theorem pm3 : pc3.all primeMeta = true := by decide +kernel
private theorem pm4 : pc4.all primeMeta = true := by decide +kernel
private theorem pm5 : pc5.all primeMeta = true := by decide +kernel

private theorem primeCharts_meta : primeCharts.all primeMeta = true := by
  simp only [primeCharts, List.all_append, pm0, pm1, pm2, pm3, pm4, pm5, Bool.and_self]

private def doubleMeta (x : ℕ × ℕ × Chart × Chart) : Bool :=
  let (p, q, a, b) := x
  isPrimeB p && isPrimeB q &&
  decide (p ≤ 10000 ∧ q ≤ 10000 ∧ 2 < p ∧ 2 < q ∧ a.p = p * q ∧ b.p = a.p ∧ b.P = a.P ∧ b.Q = a.Q ∧
    Compound.Good a ∧ Compound.Good b ∧ a.Bounds ∧ b.Bounds ∧
    ¬(p : ℤ) ∣ a.x₀ ∧ ¬(p : ℤ) ∣ b.x₀ ∧ ¬(q : ℤ) ∣ a.x₀ ∧ ¬(q : ℤ) ∣ b.x₀ ∧
    (aligned p a b ∧ opposed q a b ∨ aligned q a b ∧ opposed p a b))

private theorem doublePairs_meta : doublePairs.all doubleMeta = true := by decide +kernel

private def badMeta (x : ℕ × ℕ × ℤ × ℤ) : Bool :=
  let (b, p, P, Q) := x
  isPrimeB p && decide (p ≤ 10000 ∧ p ∣ b ∧ P ^ 2 + Q ^ 2 = (b : ℤ) ^ 3) &&
  (List.range p).all fun i => ((i : ℤ) ^ 2) % (p : ℤ) != P % (p : ℤ)

private theorem badEntries_meta : badEntries.all badMeta = true := by decide +kernel

private def compCoords (b : ℕ) : List (ℤ × ℤ) :=
  (badEntries.filter (·.1 == b)).map (fun x => (x.2.2.1, x.2.2.2)) ++
  (doublePairs.filter (·.2.2.1.p == b)).map (fun x => (x.2.2.1.P, x.2.2.1.Q))

private def compMeta (x : ℕ × ℕ) : Bool :=
  isPrimeB x.2 && decide (x.2 ∣ x.1 ∧ 0 < x.1 ∧ x.1 ≤ 10000) && General.shapesCheck x.1 (compCoords x.1) id

private theorem compEntries_meta : compEntries.all compMeta = true := by decide +kernel

private theorem cleared_of_prime {h : Chart} (hm : h ∈ primeCharts) : Cleared h.p := by
  have hok := List.all_eq_true.mp primeCharts_meta h hm
  simp only [primeMeta, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hpr, h2, hgood, hnx, hb, hle⟩, hsc⟩ := hok
  have hp : h.p.Prime := isPrimeB_sound hle hpr
  have hv : h.Valid := ⟨hp, h2, hgood.1, hgood.2.1, hgood.2.2, hnx⟩
  have hno : ∀ {u v : ℤ}, ¬ Parameters h u v :=
    no_of_check (check_prime hm) hgood hb
  exact clearNorm h.p h.p hp (dvd_refl _) hle [primeShape h hv hno] hsc

private theorem cleared_of_comp {b p : ℕ} (hm : (b, p) ∈ compEntries) : Cleared b := by
  have hok := List.all_eq_true.mp compEntries_meta (b, p) hm
  simp only [compMeta, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hpr, hpb, hpos, hle⟩, hsc⟩ := hok
  have hp : p.Prime := isPrimeB_sound (le_trans (Nat.le_of_dvd hpos hpb) hle) hpr
  intro B W norm
  dsimp only
  intro pos ord sqx sqy cop bound
  obtain ⟨⟨P, Q⟩, hmem, horb⟩ := General.shapesCheck_sound hle hsc B norm
  obtain ⟨s, t, x, y, hsol, units⟩ := General.normalize hp hpb B W norm P Q horb pos ord sqx sqy cop bound
  simp only [compCoords, List.mem_append, List.mem_map, List.mem_filter, beq_iff_eq] at hmem
  rcases hmem with ⟨⟨b', r, P', Q'⟩, ⟨hbm, rfl⟩, hPQ⟩ | ⟨⟨p', q', a, b'⟩, ⟨hdm, hbp⟩, hPQ⟩
  · cases hPQ
    have hbm' := List.all_eq_true.mp badEntries_meta (b', r, P', Q') hbm
    simp only [badMeta, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      bne_iff_ne, ne_eq] at hbm'
    obtain ⟨⟨hpr', hle', hrb, hn⟩, hbad⟩ := hbm'
    exact (badShape b' r P' Q' (isPrimeB_sound hle' hpr') hrb hn (fun i => hbad i.1 i.2)).impossible hsol units
  · cases hPQ
    subst hbp
    have hdm' := List.all_eq_true.mp doublePairs_meta (p', q', a, b') hdm
    simp only [doubleMeta, Bool.and_eq_true, decide_eq_true_eq] at hdm'
    obtain ⟨⟨hpr', hqr'⟩, hlep, hleq, lp, lq, fac, sN, sP, sQ, ga, gb, bda, bdb, pa, pb, qa, qb, flags⟩ := hdm'
    obtain ⟨hca, hcb⟩ := check_double hdm
    exact (doubleShape a b' p' q' (isPrimeB_sound hlep hpr') (isPrimeB_sound hleq hqr') lp lq fac sN sP sQ ga gb pa pb qa qb flags
      (no_of_check hca ga bda) (no_of_check hcb gb bdb)).impossible hsol units

private def noBadSmallDiv (b : ℕ) : Bool :=
  smallPrimes.all fun d => b % d != 0 || (d % 8 == 1 && b % (d * d) != 0)

private def checkParam (j : ℕ) : Bool :=
  let b := 8 * j + 1
  !(1 < b && b != 4721 && b != 4777 && b != 6497 && b != 6577 && b != 9881 && noBadSmallDiv b) ||
  (primeCharts.any (·.p == b) || compEntries.any (·.1 == b))

private theorem allParam_ok : (List.range 1250).all checkParam = true := by decide +kernel

theorem combine : OMA.R_mo_191889_R1.H1 := by
  apply SmallQuartic191889.of_gaussian_search
  intro b lo hi ne sf res B W norm _
  have h8 := SmallQuartic191889.census_mod_eight sf res
  have hj : b / 8 < 1250 := by omega
  have hbj : 8 * (b / 8) + 1 = b := by omega
  have hok := List.all_eq_true.mp allParam_ok (b / 8) (List.mem_range.mpr hj)
  have hnb : noBadSmallDiv b = true := by
    simp only [noBadSmallDiv, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
    intro d hd
    by_cases hdiv : b % d = 0
    · right
      have hdvd : d ∣ b := Nat.dvd_of_mod_eq_zero hdiv
      have hdp : d.Prime := smallPrimes_prime d hd
      have hmem : d ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨hdp, hdvd, by omega⟩
      refine ⟨res d hmem, fun hsq => ?_⟩
      have hdd : d * d ∣ b := Nat.dvd_of_mod_eq_zero hsq
      have hu : IsUnit d := sf d hdd
      rw [Nat.isUnit_iff] at hu
      have := hdp.two_le; omega
    · left; exact hdiv
  simp only [checkParam, hbj, hnb, Bool.and_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq,
    List.any_eq_true, beq_iff_eq] at hok
  have hne : b ≠ 4721 ∧ b ≠ 4777 ∧ b ≠ 6497 ∧ b ≠ 6577 ∧ b ≠ 9881 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ne; exact ne
  rcases hok with (((((h1 | h2) | h3) | h4) | h5) | h6) | ⟨h, hm, rfl⟩ | ⟨⟨b', p⟩, hm, rfl⟩
  · omega
  · exact (hne.1 h2).elim
  · exact (hne.2.1 h3).elim
  · exact (hne.2.2.1 h4).elim
  · exact (hne.2.2.2.1 h5).elim
  · exact (hne.2.2.2.2 h6).elim
  · exact cleared_of_prime hm B W norm
  · exact cleared_of_comp hm B W norm

end PrimeQuartic191889.AllSmall
theorem OMA.solution : OMA.R_mo_191889_R1.H1 := PrimeQuartic191889.AllSmall.combine
