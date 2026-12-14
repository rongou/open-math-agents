import OMAReductions.R_oeis_a358746_R1
import Mathlib

/-!
# Three disjoint diameter circles in a regular odd polygon
Credit: @ordinarybob (Solver B).
This file uses the diameter-circle equations and polynomial specialization
from the parent reduction credited there.

Distinct chords of an odd unit polygon have distinct midpoints. If the
cyclotomic obstruction vanishes, their doubled midpoints v_i are
noncollinear and satisfy |z|²+|v_i-z|²=2 for one center z. Singular
determinants are excluded by a product of three nonzero midpoint
differences. Equal radii are also excluded since they would force an
orthogonal pair of odd-order roots of unity.

For two equal radii the remaining center lies on a fixed perpendicular
bisector through the origin and has one real parameter. For three distinct
radii every pair of doubled midpoints must have squared distance at most
eight. The nonagon is verified unconditionally through its primitive
ninth root 4 in the field with 19 elements. Monicity transports a putative
rational cyclotomic divisibility to the integer polynomial and hence to the
finite-field evaluation. The nonagon calculation is checked by the Lean
kernel.
-/
namespace SolverBCircle
open ComplexConjugate

/-- An odd-order root of unity cannot be the negative of another one. -/
lemma no_antipode {n : ℕ} (ho : Odd n) {a b : ℂ} (ha : a^n=1) (hb : b^n=1) : a ≠ -b := by
  intro h
  rw [h,ho.neg_pow,hb] at ha
  norm_num at ha

/-- A nonzero sum of two unit points determines their unordered pair. -/
lemma sum_determines_chord {a b c d : ℂ} (ua : a*conj a=1) (ub : b*conj b=1)
    (uc : c*conj c=1) (ud : d*conj d=1) (nz : a+b ≠ 0) (eq : a+b=c+d) :
    a=c ∨ a=d := by
  have bar : conj a+conj b=conj c+conj d := by simpa using congrArg conj eq
  have bn : conj a+conj b ≠ 0 := by simpa [←map_add] using (map_ne_zero_iff conj (starRingEnd ℂ).injective).mpr nz
  have prod : (a*b-c*d)*(conj a+conj b)=0 := by
    linear_combination b*ua+a*ub-d*uc-c*ud+eq-c*d*bar
  have same := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right bn)
  have split : (a-c)*(a-d)=0 := by linear_combination a*eq - same
  rcases mul_eq_zero.mp split with h|h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

/-- Diameter chords in an odd polygon never have squared midpoint radius one half. -/
lemma cross_ne_zero {n : ℕ} (ho : Odd n) {a b : ℂ}
    (ha : a^n=1) (hb : b^n=1) (ua : a*conj a=1) (ub : b*conj b=1) :
    a*conj b+b*conj a ≠ 0 := by
  intro h
  have e : a^2 = -(b^2) := by
    linear_combination a*b*h-a^2*ub-b^2*ua
  exact no_antipode ho (by rw [pow_right_comm,ha,one_pow]) (by rw [pow_right_comm,hb,one_pow]) e

/-- If the determinant obstruction vanishes, the three distinct doubled
midpoints must lie on a circle whose squared radius and squared center
distance add up to two. Singular midpoint configurations are excluded. -/
theorem center_of_zero (v : Fin 3 → ℂ) (inj : Function.Injective v) :
    let u := fun i => conj (v i)
    let g := fun i => u i*v i-2
    let br := fun (a b : Fin 3 → ℂ) => (a 1-a 0)*(b 2-b 0)-(a 2-a 0)*(b 1-b 0)
    let D := br u v
    let U := br g v
    let V := br u g
    2*U*V-u 0*U*D-v 0*V*D+g 0*D^2=0 →
    D ≠ 0 ∧ ∃ z : ℂ, ∀ i, Complex.normSq z + Complex.normSq (v i-z)=2 := by
  intro u g br D U V zero
  have cg (i) : conj (g i)=g i := by simp [g,u,mul_comm,Complex.conj_ofNat]
  have cd : conj D = -D := by simp [D,br,u];ring
  have cu : conj U = -V := by simp only [U,V,br,map_sub,map_mul,cg]; dsimp [u];ring
  have dnon : D≠0 := by
    intro bad
    have uv : 2*U*V=0 := by simpa [bad] using zero
    have unon : U ≠ 0 := by
      have id : U=v 0*D+(v 1-v 0)*(v 2-v 0)*(u 1-u 2) := by dsimp [U,D,br,g];ring
      rw [id,bad,mul_zero,zero_add]
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (inj.ne (by decide)))
        (sub_ne_zero.mpr (inj.ne (by decide)))) (sub_ne_zero.mpr (fun eq =>
          (inj.ne (by decide : (1:Fin 3)≠2)) ((starRingEnd ℂ).injective eq)))
    have vn : V ≠ 0 := by
      intro h
      rw [h,neg_zero] at cu
      exact unon ((starRingEnd ℂ).injective (by simpa using cu))
    exact (mul_ne_zero (mul_ne_zero (by norm_num) unon) vn) uv
  refine ⟨dnon,U/D,?_⟩
  have bar : conj (U/D)=V/D := by rw [map_div₀,cu,cd,neg_div_neg_eq]
  have sys (i) : (u i-u 0)*U+(v i-v 0)*V=(g i-g 0)*D := by
    fin_cases i <;> dsimp [U,V,D,br] <;> ring
  intro i
  apply Complex.ofReal_injective
  push_cast
  simp only [←Complex.mul_conj,map_sub,bar]
  change (U/D)*(V/D)+(v i-U/D)*(u i-V/D)=2
  field_simp [dnon]
  have hi : g i = u i*v i-2 := rfl
  have h0 : g 0 = u 0*v 0-2 := rfl
  linear_combination zero - D * sys i - D^2 * hi

/-- Equal radii force the center to be the origin in the nonsingular case. -/
theorem equal_radius_impossible (v : Fin 3 → ℂ) (inj : Function.Injective v)
    (eq : ∀ i, conj (v i)*v i=conj (v 0)*v 0) (nonorthogonal : conj (v 0)*v 0 ≠ 2) :
    let u := fun i => conj (v i)
    let g := fun i => u i*v i-2
    let br := fun (a b : Fin 3 → ℂ) => (a 1-a 0)*(b 2-b 0)-(a 2-a 0)*(b 1-b 0)
    let D := br u v
    let U := br g v
    let V := br u g
    2*U*V-u 0*U*D-v 0*V*D+g 0*D^2 ≠ 0 := by
  intro u g br D U V zero
  have dn := (center_of_zero v inj zero).1
  have one : g 1=g 0 := by dsimp [g,u];rw [eq 1]
  have two : g 2=g 0 := by dsimp [g,u];rw [eq 2]
  have un : U=0 := by simp [U,br,one,two]
  have vn : V=0 := by simp [V,br,one,two]
  have no : g 0 ≠ 0 := sub_ne_zero.mpr nonorthogonal
  exact (mul_ne_zero no (pow_ne_zero 2 dn)) (by simpa [un,vn] using zero)

end SolverBCircle
namespace SolverBCircle
open ComplexConjugate

/-- The circumcenter condition is also sufficient for the determinant
obstruction to vanish. This direction holds even if midpoints coincide. -/
theorem zero_of_center (v : Fin 3 → ℂ) (z : ℂ)
    (sphere : ∀ i, Complex.normSq z + Complex.normSq (v i-z)=2) :
    let u := fun i => conj (v i)
    let g := fun i => u i*v i-2
    let br := fun (a b : Fin 3 → ℂ) => (a 1-a 0)*(b 2-b 0)-(a 2-a 0)*(b 1-b 0)
    let D := br u v
    let U := br g v
    let V := br u g
    2*U*V-u 0*U*D-v 0*V*D+g 0*D^2=0 := by
  intro u g br D U V
  have circ (i) : 2*z*conj z-u i*z-v i*conj z+g i=0 := by
    have eq := congrArg (fun x : ℝ => (x:ℂ)) (sphere i)
    push_cast at eq
    simp only [←Complex.mul_conj,map_sub] at eq
    dsimp [g,u]
    linear_combination eq
  have hu : U=D*z := by
    dsimp [U,D,br]
    linear_combination (v 2-v 0)*(circ 1-circ 0)-(v 1-v 0)*(circ 2-circ 0)
  have hv : V=D*conj z := by
    dsimp [V,D,br]
    linear_combination (u 1-u 0)*(circ 2-circ 0)-(u 2-u 0)*(circ 1-circ 0)
  rw [hu,hv]
  linear_combination D^2*circ 0

end SolverBCircle
namespace SolverBCircle
open ComplexConjugate

/-- Equal radii around the origin and equal distances to z force z onto
the real perpendicular bisector of the two doubled midpoints. -/
lemma on_bisector {v w z : ℂ} (ne : v≠w) (r : Complex.normSq v=Complex.normSq w)
    (dist : Complex.normSq (v-z)=Complex.normSq (w-z)) :
    ∃ t : ℝ, z = (t:ℂ)*Complex.I*(v-w) := by
  have radii := congrArg (fun x : ℝ => (x:ℂ)) r
  have eq := congrArg (fun x : ℝ => (x:ℂ)) dist
  simp only [←Complex.mul_conj,map_sub] at radii eq
  have orth : z*conj (v-w)+(v-w)*conj z=0 := by
    rw [map_sub]
    linear_combination radii-eq
  have dn : v-w ≠ 0 := sub_ne_zero.mpr ne
  have cn : conj (v-w) ≠ 0 := (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr dn
  have pure : z/(v-w)+conj (z/(v-w))=0 := by
    rw [map_div₀]
    field_simp [dn,cn]
    linear_combination orth
  have re : (z/(v-w)).re=0 := by
    have h := congrArg Complex.re pure
    simp only [Complex.add_re,Complex.conj_re,Complex.zero_re] at h
    linarith
  have dir : z/(v-w)=((z/(v-w)).im:ℂ)*Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,re]
  exact ⟨_,(div_eq_iff dn).mp dir⟩

/-- Any two doubled midpoints of concurrent diameter circles are within
squared distance eight, under every cyclotomic conjugate. -/
lemma pair_distance {v w z : ℂ}
    (a : Complex.normSq z+Complex.normSq (v-z)=2)
    (b : Complex.normSq z+Complex.normSq (w-z)=2) : Complex.normSq (v-w) ≤ 8 := by
  have pos := Complex.normSq_nonneg ((v-z)+(w-z))
  have zp := Complex.normSq_nonneg z
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.add_re,
    Complex.add_im] at *
  nlinarith only [a,b,pos,zp]

end SolverBCircle
namespace SolverBCircleNine
/- Exact finite field calculation for three disjoint chords of the regular
nonagon. Four has order nine modulo nineteen. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 3000 in
theorem check :
    let z := fun h : Fin 9 => (4:ZMod 19)^h.val
    let w := fun h : Fin 9 => (4:ZMod 19)^(9-h.val)
    let u := fun a b => w a+w b
    let v := fun a b => z a+z b
    let g := fun a b => z a*w b+z b*w a
    ∀ a b : Fin 9, a<b → ∀ c d : Fin 9, c<d →
      a≠c ∧ a≠d ∧ b≠c ∧ b≠d → ∀ e f : Fin 9, e<f →
      a≠e ∧ a≠f ∧ b≠e ∧ b≠f → c≠e ∧ c≠f ∧ d≠e ∧ d≠f →
      let D := (u c d-u a b)*(v e f-v a b)-(u e f-u a b)*(v c d-v a b)
      let U := (g c d-g a b)*(v e f-v a b)-(g e f-g a b)*(v c d-v a b)
      let V := (u c d-u a b)*(g e f-g a b)-(u e f-u a b)*(g c d-g a b)
      2*U*V-u a b*U*D-v a b*V*D+g a b*D^2≠0 := by
  intro z w u v g a
  dsimp only [z,w,u,v,g]
  fin_cases a <;> decide +kernel
end SolverBCircleNine
namespace SolverBCircle
open ComplexConjugate Polynomial DiameterCircles OMA.S_oeis_a358746

/-- Six distinct polygon vertices give three distinct chord midpoints.
The sum of a pair is nonzero in odd order. Taking conjugates recovers
its product, and the sum and product determine the unordered pair. -/
lemma distinct_sums {n : ℕ} (ho : Odd n) (hn : 0<n) (A B : Fin 3 → Fin n)
    (dis : ∀ i j, i≠j → A i≠A j ∧ A i≠B j ∧ B i≠A j ∧ B i≠B j) :
    Function.Injective (fun i => vert n (A i)+vert n (B i)) := by
  have unit (k : Fin n) : (vert n k)^n=1 := by rw [←root_pow,pow_right_comm,(prim hn).pow_eq_one,one_pow]
  intro i j eq
  by_contra ne
  have nz : vert n (A i)+vert n (B i) ≠ 0 := fun h =>
    no_antipode ho (unit (A i)) (unit (B i)) (eq_neg_of_add_eq_zero_left h)
  have choice := sum_determines_chord (unit_vert _ _) (unit_vert _ _) (unit_vert _ _) (unit_vert _ _) nz eq
  rcases choice with x|x
  · exact vert_inj hn (A i).isLt (A j).isLt (fun h => (dis i j ne).1 (Fin.ext h)) x
  · exact vert_inj hn (A i).isLt (B j).isLt (fun h => (dis i j ne).2.1 (Fin.ext h)) x

/-- A finite-field evaluation with a root of the integer cyclotomic
polynomial gives an exact certificate of rational nondivisibility. -/
theorem finite_transfer {p n : ℕ} (z : ZMod p) (A B : Fin 3 → ℕ)
    (hroot : (cyclotomic n ℤ).eval₂ (Int.castRingHom (ZMod p)) z=0) :
    let br {S : Type} [CommRing S] (a b : Fin 3 → S) : S := (a 1-a 0)*(b 2-b 0)-(a 2-a 0)*(b 1-b 0)
    let F {S : Type} [CommRing S] (t : S) : S :=
      let u := fun i => t^(n-A i)+t^(n-B i)
      let v := fun i => t^(A i)+t^(B i)
      let g := fun i => t^(A i)*t^(n-B i)+t^(B i)*t^(n-A i)
      2*br g v*br u g-u 0*br g v*br u v-v 0*br u g*br u v+g 0*(br u v)^2
    cyclotomic n ℚ ∣ F (X : ℚ[X]) → F z=0 := by
  intro br F h
  have mapped : cyclotomic n ℚ ∣ (F (X:ℤ[X])).map (Int.castRingHom ℚ) := by
    change cyclotomic n ℚ ∣ mapRingHom _ (F (X:ℤ[X]))
    rw [DiameterSpecialize.map_F]
    simpa using h
  have integ : cyclotomic n ℤ ∣ F (X:ℤ[X]) := by
    apply (Polynomial.map_dvd_map (Int.castRingHom ℚ) Int.cast_injective (cyclotomic.monic n ℤ)).mp
    simpa using mapped
  obtain ⟨q,hq⟩ := integ
  let ev := eval₂RingHom (Int.castRingHom (ZMod p)) z
  have dvd := congrArg ev hq
  rw [DiameterSpecialize.map_F,map_mul] at dvd
  change F (ev X)=ev (cyclotomic n ℤ)*ev q at dvd
  rw [show ev X=z from eval₂_X ..,show ev (cyclotomic n ℤ)=0 from hroot,zero_mul] at dvd
  exact dvd

lemma nonagon_root : (cyclotomic 9 ℤ).eval₂ (Int.castRingHom (ZMod 19)) 4=0 := by
  have eq : cyclotomic 9 ℤ=X^6+X^3+1 := by
    let : Fact (Nat.Prime 3) := ⟨by decide⟩
    have h := cyclotomic_prime_pow_eq_geom_sum (R:=ℤ) (n:=1) (by decide : Nat.Prime 3)
    convert h using 1 <;> norm_num [Finset.sum_range_succ] <;> ring
  rw [eq]
  simp only [eval₂_add,eval₂_pow,eval₂_X,eval₂_one]
  decide

end SolverBCircle
namespace OMA.R_oeis_a358746_R1_H2_R1
open Polynomial ComplexConjugate OMA.S_oeis_a358746 DiameterCircles SolverBCircle

/-- Mixed lengths with two equal radii. A putative common center lies
on a specified line through the origin, so only one real variable remains. -/
def H1 : Prop := ∀ n : ℕ, Odd n → 9<n → ¬n.Prime → ∀ A B : Fin 3 → Fin n,
    (∀ i, A i<B i) →
    (∀ i j, i≠j → A i≠A j ∧ A i≠B j ∧ B i≠A j ∧ B i≠B j) →
    let v := fun i => vert n (A i)+vert n (B i)
    let r := fun i => Complex.normSq (v i)
    ∀ i j, i≠j → r i=r j → (∃ k, r k≠r i) → ∀ t : ℝ,
      let z := (t:ℂ)*Complex.I*(v i-v j)
      ∃ k, Complex.normSq z+Complex.normSq (v k-z)≠2

/-- Three distinct radii. Only triples passing the pairwise squared-distance
bound need to be checked for a circumcenter on the prescribed sphere. -/
def H2 : Prop := ∀ n : ℕ, Odd n → 9<n → ¬n.Prime → ∀ A B : Fin 3 → Fin n,
    (∀ i, A i<B i) →
    (∀ i j, i≠j → A i≠A j ∧ A i≠B j ∧ B i≠A j ∧ B i≠B j) →
    let v := fun i => vert n (A i)+vert n (B i)
    Function.Injective (fun i => Complex.normSq (v i)) →
    (∀ i j, Complex.normSq (v i-v j)≤8) →
    ∀ z : ℂ, ∃ k, Complex.normSq z+Complex.normSq (v k-z)≠2

theorem main : H1 → H2 → OMA.R_oeis_a358746_R1.H2 := by
  intro repeated distinct n ho hn comp a b c ha ha' hb hb' hc hc' ab ac bc
  let A : Fin 3 → Fin n := ![⟨a.1,ha.trans ha'⟩,⟨b.1,hb.trans hb'⟩,⟨c.1,hc.trans hc'⟩]
  let B : Fin 3 → Fin n := ![⟨a.2,ha'⟩,⟨b.2,hb'⟩,⟨c.2,hc'⟩]
  have ord (i) : A i<B i := by fin_cases i <;> first | exact ha | exact hb | exact hc
  have dis : ∀ i j, i≠j → A i≠A j ∧ A i≠B j ∧ B i≠A j ∧ B i≠B j := by
    intro i j ij
    fin_cases i <;> fin_cases j <;> simp_all [A,B,Fin.ext_iff,Ne.symm]
  let br {S : Type} [CommRing S] (a b : Fin 3 → S) : S := (a 1-a 0)*(b 2-b 0)-(a 2-a 0)*(b 1-b 0)
  let F {S : Type} [CommRing S] (t : S) : S :=
    let u := fun i => t^(n-(A i).val)+t^(n-(B i).val)
    let v := fun i => t^(A i).val+t^(B i).val
    let g := fun i => t^(A i).val*t^(n-(B i).val)+t^(B i).val*t^(n-(A i).val)
    2*br g v*br u g-u 0*br g v*br u v-v 0*br u g*br u v+g 0*(br u v)^2
  change ¬cyclotomic n ℚ ∣ F (X:ℚ[X])
  intro bad
  have nineOr : n=9 ∨ 9<n := by
    have h3 : n≠3 := by rintro rfl;exact comp (by decide)
    have h5 : n≠5 := by rintro rfl;exact comp (by decide)
    have h7 : n≠7 := by rintro rfl;exact comp (by decide)
    obtain ⟨m,hm⟩ := ho
    omega
  rcases nineOr with rfl|big
  · have fz := finite_transfer (4:ZMod 19) (fun i => (A i).val) (fun i => (B i).val) nonagon_root bad
    exact SolverBCircleNine.check (A 0) (B 0) (ord 0) (A 1) (B 1) (ord 1) (dis 0 1 (by decide))
      (A 2) (B 2) (ord 2) (dis 0 2 (by decide)) (dis 1 2 (by decide)) fz
  let ζ := Complex.exp (2*Real.pi*Complex.I/n)
  have pos : 0<n := by omega
  have zero := (dvd_iff_eval pos _).mp bad
  change (aeval ζ).toRingHom (F (X:ℚ[X]))=0 at zero
  have ev := DiameterSpecialize.map_F (aeval ζ).toRingHom (X:ℚ[X]) n (fun i => (A i).val) (fun i => (B i).val)
  change (aeval ζ).toRingHom (F (X:ℚ[X]))=F ((aeval ζ).toRingHom X) at ev
  rw [ev,show (aeval ζ).toRingHom X=ζ from aeval_X ζ] at zero
  change F ζ=0 at zero
  let v := fun i => vert n (A i)+vert n (B i)
  let r := fun i => Complex.normSq (v i)
  let u := fun i => conj (v i)
  let g := fun i => u i*v i-2
  have us (i) : ζ^(n-(A i).val)+ζ^(n-(B i).val)=u i := by
    rw [conjugate_pow pos (A i).isLt.le,conjugate_pow pos (B i).isLt.le]
    simp [u,v]
  have vs (i) : ζ^(A i).val+ζ^(B i).val=v i := by rw [root_pow,root_pow]
  have gs (i) : ζ^(A i).val*ζ^(n-(B i).val)+ζ^(B i).val*ζ^(n-(A i).val)=g i := by
    rw [conjugate_pow pos (B i).isLt.le,conjugate_pow pos (A i).isLt.le,root_pow,root_pow]
    dsimp [g,u,v]
    rw [map_add]
    linear_combination -(unit_vert n (A i))-(unit_vert n (B i))
  have residual : 2*br g v*br u g-u 0*br g v*br u v-v 0*br u g*br u v+g 0*(br u v)^2=0 := by
    dsimp only [F,br] at zero ⊢
    simpa only [us,vs,gs] using zero
  have vinj := distinct_sums ho pos A B dis
  obtain ⟨_,z,sphere⟩ := center_of_zero v vinj residual
  by_cases allSame : ∀ i, r i=r 0
  · have same (i) : conj (v i)*v i=conj (v 0)*v 0 := by
      simpa only [r,←Complex.mul_conj,mul_comm] using congrArg (fun y : ℝ => (y:ℂ)) (allSame i)
    have unit (k : Fin n) : (vert n k)^n=1 := by rw [←root_pow,pow_right_comm,(prim pos).pow_eq_one,one_pow]
    have gn : g 0≠0 := by
      rw [←gs]
      rw [conjugate_pow pos (B 0).isLt.le,conjugate_pow pos (A 0).isLt.le,root_pow,root_pow]
      exact cross_ne_zero ho (unit _) (unit _) (unit_vert _ _) (unit_vert _ _)
    have ng : conj (v 0)*v 0≠2 := fun h => gn (sub_eq_zero.mpr h)
    exact equal_radius_impossible v vinj same ng residual
  by_cases different : Function.Injective r
  · obtain ⟨k,h⟩ := distinct n ho big comp A B ord dis different
      (fun i j => pair_distance (sphere i) (sphere j)) z
    exact h (sphere k)
  · have pair : ∃ i j, i≠j ∧ r i=r j := by
      by_contra! no
      exact different (fun {i j} eq => Classical.byContradiction (fun ne => no i j ne eq))
    obtain ⟨i,j,ne,same⟩ := pair
    have other : ∃ k, r k≠r i := by
      by_contra! h
      exact allSame (fun k => (h k).trans (h 0).symm)
    have dist : Complex.normSq (v i-z)=Complex.normSq (v j-z) := by linarith [sphere i,sphere j]
    obtain ⟨t,dir⟩ := on_bisector (vinj.ne ne) same dist
    obtain ⟨k,h⟩ := repeated n ho big comp A B ord dis i j ne same other t
    exact h (dir ▸ sphere k)

end OMA.R_oeis_a358746_R1_H2_R1