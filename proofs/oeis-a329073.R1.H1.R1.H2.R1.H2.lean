import OMAReductions.R_oeis_a329073_R1_H1_R1_H2_R1

/- Hasse zeros p >= 7 for A329073: modules shared with A329105, A328786 and A329107, inlined. -/
section
namespace A329073.Deck
structure Eis where
 re : ℤ
 im : ℤ
deriving DecidableEq
lemma Eis.ext : ∀ {x y : Eis}, x.re = y.re → x.im = y.im → x = y
 | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl
namespace Eis
instance : Zero Eis := ⟨⟨0,0⟩⟩
instance : One Eis := ⟨⟨1,0⟩⟩
instance : Add Eis := ⟨fun x y => ⟨x.re+y.re,x.im+y.im⟩⟩
instance : Neg Eis := ⟨fun x => ⟨-x.re,-x.im⟩⟩
instance : Mul Eis := ⟨fun x y => ⟨x.re*y.re-x.im*y.im,x.re*y.im+x.im*y.re-x.im*y.im⟩⟩
@[simp] lemma zero_re : (0:Eis).re=0 := rfl
@[simp] lemma zero_im : (0:Eis).im=0 := rfl
@[simp] lemma one_re : (1:Eis).re=1 := rfl
@[simp] lemma one_im : (1:Eis).im=0 := rfl
@[simp] lemma add_re (x y : Eis) : (x+y).re=x.re+y.re := rfl
@[simp] lemma add_im (x y : Eis) : (x+y).im=x.im+y.im := rfl
@[simp] lemma neg_re (x : Eis) : (-x).re= -x.re := rfl
@[simp] lemma neg_im (x : Eis) : (-x).im= -x.im := rfl
@[simp] lemma mul_re (x y : Eis) : (x*y).re=x.re*y.re-x.im*y.im := rfl
@[simp] lemma mul_im (x y : Eis) : (x*y).im=x.re*y.im+x.im*y.re-x.im*y.im := rfl
instance : CommRing Eis where
 add_assoc a b c := by apply Eis.ext <;> simp <;> ring
 zero_add a := by apply Eis.ext <;> simp
 add_zero a := by apply Eis.ext <;> simp
 add_comm a b := by apply Eis.ext <;> simp <;> ring
 mul_assoc a b c := by apply Eis.ext <;> simp <;> ring
 one_mul a := by apply Eis.ext <;> simp
 mul_one a := by apply Eis.ext <;> simp
 zero_mul a := by apply Eis.ext <;> simp
 mul_zero a := by apply Eis.ext <;> simp
 left_distrib a b c := by apply Eis.ext <;> simp <;> ring
 right_distrib a b c := by apply Eis.ext <;> simp <;> ring
 mul_comm a b := by apply Eis.ext <;> simp <;> ring
 neg_add_cancel a := by apply Eis.ext <;> simp
 nsmul := nsmulRec
 zsmul := zsmulRec
 natCast n := ⟨n,0⟩
 natCast_zero := by apply Eis.ext <;> rfl
 natCast_succ n := by apply Eis.ext <;> simp
 intCast n := ⟨n,0⟩
 intCast_ofNat n := by apply Eis.ext <;> rfl
 intCast_negSucc n := by
   apply Eis.ext
   · change (Int.negSucc n : ℤ)= -((n:ℤ)+1)
     rfl
   · change (0:ℤ)= -0
     rfl
@[simp] lemma intCast_re (n : ℤ) : (n:Eis).re=n := rfl
@[simp] lemma intCast_im (n : ℤ) : (n:Eis).im=0 := rfl
@[simp] lemma natCast_re (n : ℕ) : (n:Eis).re=n := rfl
@[simp] lemma natCast_im (n : ℕ) : (n:Eis).im=0 := rfl
@[simp] lemma sub_re (x y : Eis) : (x-y).re=x.re-y.re := by rw [sub_eq_add_neg]; simp; ring
@[simp] lemma sub_im (x y : Eis) : (x-y).im=x.im-y.im := by rw [sub_eq_add_neg]; simp; ring
def norm (x : Eis) : ℤ := x.re^2-x.re*x.im+x.im^2
lemma norm_mul (x y : Eis) : norm (x*y)=norm x*norm y := by
 simp [norm]
 ring
lemma eq_zero_of_norm (x : Eis) (h : norm x=0) : x=0 := by
 have h4 : (2*x.re-x.im)^2+3*x.im^2=0 := by unfold norm at h; linear_combination 4*h
 have hb : x.im=0 := by nlinarith [sq_nonneg (2*x.re-x.im),sq_nonneg x.im]
 have ha : x.re=0 := by rw [hb] at h4; nlinarith
 apply Eis.ext <;> simp [ha,hb]
instance : Nontrivial Eis := ⟨⟨0,1,fun h => by simpa using congrArg Eis.re h⟩⟩
instance : NoZeroDivisors Eis where
 eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
   have hn := congrArg norm h
   rw [norm_mul] at hn
   have h0 : norm (0:Eis)=0 := rfl
   rw [h0] at hn
   rcases mul_eq_zero.mp hn with h|h
   · exact Or.inl (eq_zero_of_norm x h)
   · exact Or.inr (eq_zero_of_norm y h)
instance : IsDomain Eis := NoZeroDivisors.to_isDomain _
instance : CharZero Eis where
 cast_injective m n h := by simpa using congrArg Eis.re h
end Eis
open Eis
def ζ : Eis := ⟨0,1⟩
def πE : Eis := 1-ζ
lemma zeta_sq : ζ^2+ζ+1=0 := by decide
lemma zeta_cube : ζ^3=1 := by decide
lemma pi_eq : πE=1-ζ := rfl
lemma zeta_ne_one : ζ≠1 := by decide
lemma zeta_sq_ne_one : ζ^2≠1 := by decide
lemma zeta_ne_zeta_sq : ζ≠ζ^2 := by decide
lemma zeta_ne_zero : ζ≠0 := by decide
lemma three_pi_ne_zero : (3:Eis)*πE≠0 := by decide
lemma cube_expand {A : Type*} [CommRing A] (f : Eis →+* A) (y : A) :
   (1+f πE*y)^3=1+3*f πE*(y-f ζ*y^3+f πE*y^2) := by
 have h1 : f πE=1-f ζ := by rw [pi_eq,map_sub,map_one]
 have h2 : f ζ^2+f ζ+1=0 := by rw [←map_pow,←map_one f,←map_add,←map_add,zeta_sq,map_zero]
 rw [h1]
 linear_combination (y^3*(1-f ζ)) * h2
def rho : Eis →+* ZMod 3 where
 toFun x := ((x.re+x.im : ℤ) : ZMod 3)
 map_one' := by simp
 map_zero' := by simp
 map_add' x y := by simp; ring
 map_mul' x y := by
   have h3 : (3:ZMod 3)=0 := rfl
   simp only [mul_re,mul_im]
   push_cast
   linear_combination (-(x.im:ZMod 3)*(y.im:ZMod 3))*h3
lemma rho_zeta : rho ζ=1 := rfl
lemma rho_pi : rho πE=0 := by decide
lemma pi_dvd_of_rho (x : Eis) (h : rho x=0) : πE ∣ x := by
 have h3 : (3:ℤ) ∣ x.re+x.im := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h
 obtain ⟨s,hs⟩ := h3
 refine ⟨⟨x.re-s,s⟩,?_⟩
 apply Eis.ext
 · simp [πE,ζ]
 · simp [πE,ζ]; linarith
end A329073.Deck
end
section
namespace A329105.CurveCusp
open PowerSeries
open scoped PowerSeries
noncomputable section
section Root
variable {R : Type*} [CommRing R]
def rootCoeff (q : R⟦X⟧) (half : R) (n : ℕ) : R :=
 match n with
 | 0 => 1
 | n+1 => half*(coeff (n+1) q-
     ∑ i ∈ Finset.range n,
       if hi : i< n then rootCoeff q half (i+1)*rootCoeff q half (n-i) else 0)
termination_by n
decreasing_by all_goals omega
def root (q : R⟦X⟧) (half : R) : R⟦X⟧ := mk (rootCoeff q half)
@[simp] lemma coeff_root (q : R⟦X⟧) (half : R) (n : ℕ) :
   coeff n (root q half)=rootCoeff q half n := coeff_mk ..
@[simp] lemma root_const (q : R⟦X⟧) (half : R) : constantCoeff (root q half)=1 := by
 rw [← coeff_zero_eq_constantCoeff_apply,coeff_root,rootCoeff]
lemma root_sq (q : R⟦X⟧) (h0 : constantCoeff q=1) (half : R) (hh : 2*half=1) :
   (root q half)^2=q := by
 ext n
 cases n with
 | zero => simp [coeff_zero_eq_constantCoeff_apply,h0]
 | succ n =>
   rw [pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ',Finset.sum_range_succ]
   simp only [coeff_root,Nat.sub_zero,Nat.sub_self,rootCoeff.eq_1,one_mul,mul_one]
   have he (i : ℕ) (hi : i ∈ Finset.range n) : n+1-(i+1)=n-i := by omega
   have he' : (∑ i ∈ Finset.range n, rootCoeff q half (i+1)*rootCoeff q half (n+1-(i+1))) =
       ∑ i ∈ Finset.range n, if hi : i< n then rootCoeff q half (i+1)*rootCoeff q half (n-i) else 0 := by
     apply Finset.sum_congr rfl
     intro i hi
     rw [dif_pos (Finset.mem_range.mp hi),he i hi]
   rw [he',rootCoeff.eq_2]
   linear_combination (coeff (n+1) q -
     ∑ i ∈ Finset.range n, if hi : i< n then rootCoeff q half (i+1)*rootCoeff q half (n-i) else 0)*hh
end Root
section Branch
variable {R : Type*} [CommRing R]
@[simp] private lemma coeff_one_const (n : ℕ) : coeff 1 (n:R⟦X⟧)=0 := by
 rw [← map_natCast (C : R →+* R⟦X⟧),coeff_C]
 rfl
end Branch
end
end A329105.CurveCusp
end
section
namespace A329105.CartierResidue
open scoped BigOperators
open AddMonoidAlgebra
variable {G : Type*} [AddCommGroup G]
abbrev Laurent (G : Type*) := AddMonoidAlgebra ℤ G
noncomputable def act (f : Laurent G) (v : G → ℤ) (e : G) : ℤ :=
 f.coeff.sum fun a c => c * v (e - a)
@[simp] lemma act_single (a : G) (c : ℤ) (v : G → ℤ) (e : G) :
   act (single a c : Laurent G) v e = c * v (e - a) := by
 simp [act, Finsupp.sum_single_index]
@[simp] lemma act_add (f g : Laurent G) (v : G → ℤ) (e : G) :
   act (f + g) v e = act f v e + act g v e := by
 classical
 simp only [act, coeff_add]
 exact Finsupp.sum_add_index (fun _ _ => zero_mul _) (fun _ _ _ _ => add_mul _ _ _)
@[simp] lemma act_add_right (f : Laurent G) (v w : G → ℤ) (e : G) :
   act f (v + w) e = act f v e + act f w e := by
 simp only [act, Finsupp.sum, Pi.add_apply, mul_add, Finset.sum_add_distrib]
@[simp] lemma act_one (v : G → ℤ) (e : G) : act (1 : Laurent G) v e = v e := by
 change act (single 0 1 : Laurent G) v e = _
 simp
lemma induction_single_add {R : Type*} [Semiring R] {P : AddMonoidAlgebra R G → Prop} (f : AddMonoidAlgebra R G)
   (hs : ∀ a c, P (single a c))
   (ha : ∀ a b, P a → P b → P (a+b)) : P f := by
 have h : ∀ fc : G →₀ R, P (ofCoeff fc) := by
   intro fc
   induction fc using Finsupp.induction_linear with
   | zero => simpa using hs 0 0
   | add f g hf hg => exact ha (ofCoeff f) (ofCoeff g) hf hg
   | single a c => exact hs a c
 exact h f.coeff
lemma act_mul (f g : Laurent G) (v : G → ℤ) (e : G) :
   act (f*g) v e = act f (act g v) e := by
 induction f using induction_single_add with
 | hs a c =>
   induction g using induction_single_add with
   | hs b d => simp [single_mul_single, mul_assoc, sub_sub]
   | ha f g hf hg => simp [mul_add, hf, hg, mul_add]
 | ha f g hf hg => simp [add_mul, hf, hg]
lemma act_coeff (f g : Laurent G) (e : G) : act f g.coeff e = (f*g).coeff e := by
 rw [coeff_mul_apply_left]
 simp only [act, sub_eq_add_neg, add_comm e]
@[simp] lemma act_zsmul_left (f : Laurent G) (k : ℤ) (v : G → ℤ) (e : G) :
   act (k • f) v e = k * act f v e := by
 induction f using induction_single_add with
 | hs a c => simp [smul_single, mul_assoc]
 | ha f g hf hg => simp only [smul_add, act_add, hf, hg, mul_add]
lemma coeff_int_mul (f : Laurent G) (z : ℤ) (a : G) :
   ((z : Laurent G)*f).coeff a = z*f.coeff a := by
 have hz : (z : Laurent G) = z • (1 : Laurent G) := by simp [zsmul_eq_mul]
 rw [hz, ← act_coeff, act_zsmul_left, act_one]
@[simp] lemma act_int_mul (f : Laurent G) (k : ℤ) (v : G → ℤ) (e : G) :
   act f (fun a => k * v a) e = k * act f v e := by
 simp only [act, Finsupp.sum, Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro a _
 ring
noncomputable def logPolyOver {R : Type*} [CommRing R] (w : G →+ ℤ) (f : AddMonoidAlgebra R G) : AddMonoidAlgebra R G :=
 ofCoeff (Finsupp.onFinset f.coeff.support (fun a => (w a : R) * f.coeff a) (by
   intro a ha
   exact Finsupp.mem_support_iff.mpr (fun h => ha (by rw [h, mul_zero]))))
@[simp] lemma logPolyOver_coeff {R : Type*} [CommRing R] (w : G →+ ℤ) (f : AddMonoidAlgebra R G) (a : G) :
   (logPolyOver w f).coeff a = (w a : R) * f.coeff a := rfl
lemma logPolyOver_add {R : Type*} [CommRing R] (w : G →+ ℤ) (f g : AddMonoidAlgebra R G) :
   logPolyOver w (f+g) = logPolyOver w f + logPolyOver w g := by
 ext e
 simp [mul_add]
lemma logPolyOver_single {R : Type*} [CommRing R] (w : G →+ ℤ) (a : G) (c : R) :
   logPolyOver w (single a c) = single a ((w a:R)*c) := by
 classical
 ext e
 by_cases h : a=e
 · subst e; simp
 · simp [coeff_single, h]
lemma logPolyOver_mul {R : Type*} [CommRing R] (w : G →+ ℤ) (f g : AddMonoidAlgebra R G) :
   logPolyOver w (f*g) = logPolyOver w f*g + f*logPolyOver w g := by
 induction f using induction_single_add with
 | hs a c =>
   induction g using induction_single_add with
   | hs b d => simp only [single_mul_single, logPolyOver_single, map_add, Int.cast_add, ← single_add]; congr 1; ring
   | ha f g hf hg => simp only [mul_add, logPolyOver_add, hf, hg]; abel
 | ha f g hf hg => simp only [add_mul, logPolyOver_add, hf, hg]; abel
noncomputable abbrev logPoly (w : G →+ ℤ) (f : Laurent G) : Laurent G := logPolyOver w f
@[simp] lemma logPoly_coeff (w : G →+ ℤ) (f : Laurent G) (a : G) :
   (logPoly w f).coeff a = w a * f.coeff a := by
 simpa only [Int.cast_id] using logPolyOver_coeff w f a
lemma logPoly_add (w : G →+ ℤ) (f g : Laurent G) :
   logPoly w (f+g) = logPoly w f + logPoly w g := logPolyOver_add w f g
lemma logPoly_single (w : G →+ ℤ) (a : G) (c : ℤ) :
   logPoly w (single a c) = single a (w a*c) := by
 simpa only [Int.cast_id] using logPolyOver_single w a c
lemma logPoly_mul (w : G →+ ℤ) (f g : Laurent G) :
   logPoly w (f*g) = logPoly w f*g + f*logPoly w g := logPolyOver_mul w f g
lemma logPoly_pow_succ (w : G →+ ℤ) (f : Laurent G) (n : ℕ) :
   logPoly w (f^(n+1)) = (n+1 : ℤ) • (f^n * logPoly w f) := by
 induction n with
 | zero => simp
 | succ n ih =>
   rw [pow_succ f (n+1), logPoly_mul, ih, smul_mul_assoc, Nat.cast_succ, add_smul, one_smul]
   have h : f^n * logPoly w f * f = f^(n+1) * logPoly w f := by
     rw [mul_assoc, mul_comm (logPoly w f) f, ← mul_assoc, ← pow_succ]
   rw [h, add_smul, add_smul, one_smul]
lemma act_log_zero (w : G →+ ℤ) (f : Laurent G) (v : G → ℤ) :
   act f (fun a => w a*v a) 0 = -act (logPoly w f) v 0 := by
 classical
 induction f using induction_single_add with
 | hs a c => simp [logPoly_single]; ring
 | ha f g hf hg => simp only [act_add, logPoly_add, hf, hg]; ring
lemma dvd_act_log (w : G →+ ℤ) (f : Laurent G) (v : G → ℤ) (n : ℕ) :
   (n+1 : ℤ) ∣ act (f^(n+1)) (fun a => w a*v a) 0 := by
 rw [act_log_zero, logPoly_pow_succ]
 refine ⟨-act (f^n * logPoly w f) v 0, ?_⟩
 rw [act_zsmul_left, mul_neg]
@[simp] lemma act_sub_right (f : Laurent G) (v w : G → ℤ) (e : G) :
   act f (v - w) e = act f v e - act f w e := by
 simp only [act, Finsupp.sum, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
lemma dvd_act_of_pointwise (f : Laurent G) (v : G → ℤ) (e : G) (m : ℤ)
   (h : ∀ a, m ∣ v a) : m ∣ act f v e := by
 exact Finset.dvd_sum fun a _ => dvd_mul_of_dvd_right (h (e-a)) _
abbrev XYZ := ℤ × ℤ × ℤ
def xExp : XYZ →+ ℤ where
 toFun := Prod.fst
 map_zero' := rfl
 map_add' _ _ := rfl
def yExp : XYZ →+ ℤ where
 toFun e := e.2.1
 map_zero' := rfl
 map_add' _ _ := rfl
def zExp : XYZ →+ ℤ where
 toFun e := e.2.2
 map_zero' := rfl
 map_add' _ _ := rfl
def CartierCondition (p r : ℕ) (W : XYZ → ℤ) : Prop :=
 ∀ s ≤ r, ∀ e : XYZ, (p : ℤ)^s ∣ e.1 → (p : ℤ)^s ∣ e.2.1 →
   (p : ℤ)^s ∣ e.2.2 → (p : ℤ)^s ∣ W e
lemma cartier_decompose (p r : ℕ) (hp : p.Prime) (W : XYZ → ℤ)
   (hw : CartierCondition p r W) :
   ∃ Vx Vy Vz R : XYZ → ℤ,
     ∀ e, W e = e.1*Vx e + e.2.1*Vy e + e.2.2*Vz e + (p : ℤ)^r*R e := by
 have hv : ∀ e : XYZ, ∃ vx vy vz R : ℤ,
     W e = e.1*vx + e.2.1*vy + e.2.2*vz + (p : ℤ)^r*R := by
   intro e
   let m : ℤ := (p : ℤ)^r
   let g₁ := Int.gcd e.2.2 m
   let g₂ := Int.gcd e.2.1 (g₁ : ℤ)
   let g := Int.gcd e.1 (g₂ : ℤ)
   have hg₁z : (g₁ : ℤ) ∣ e.2.2 := Int.gcd_dvd_left _ _
   have hg₁m : (g₁ : ℤ) ∣ m := Int.gcd_dvd_right _ _
   have hg₂y : (g₂ : ℤ) ∣ e.2.1 := Int.gcd_dvd_left _ _
   have hg₂₁ : (g₂ : ℤ) ∣ (g₁ : ℤ) := Int.gcd_dvd_right _ _
   have hgx : (g : ℤ) ∣ e.1 := Int.gcd_dvd_left _ _
   have hg₂ : (g : ℤ) ∣ (g₂ : ℤ) := Int.gcd_dvd_right _ _
   have hgm : g ∣ p^r := by
     have hd : (g : ℤ) ∣ (p : ℤ)^r := hg₂.trans (hg₂₁.trans hg₁m)
     exact_mod_cast hd
   obtain ⟨s, hs, he⟩ := (Nat.dvd_prime_pow hp).1 hgm
   have hg' : (g : ℤ) = (p : ℤ)^s := by exact_mod_cast he
   have hf : (g : ℤ) ∣ W e := by
     rw [hg'] at hgx hg₂ ⊢
     exact hw s hs e hgx (hg₂.trans hg₂y) (hg₂.trans (hg₂₁.trans hg₁z))
   obtain ⟨k, hk⟩ := hf
   refine ⟨Int.gcdA e.1 (g₂ : ℤ)*k,
     Int.gcdA e.2.1 (g₁ : ℤ)*Int.gcdB e.1 (g₂ : ℤ)*k,
     Int.gcdA e.2.2 m*Int.gcdB e.2.1 (g₁ : ℤ)*Int.gcdB e.1 (g₂ : ℤ)*k,
     Int.gcdB e.2.2 m*Int.gcdB e.2.1 (g₁ : ℤ)*Int.gcdB e.1 (g₂ : ℤ)*k, ?_⟩
   change W e = _ + m * _
   rw [hk]
   have h₀ : (g : ℤ) = _ := Int.gcd_eq_gcd_ab e.1 (g₂ : ℤ)
   have h₁ : (g₂ : ℤ) = _ := Int.gcd_eq_gcd_ab e.2.1 (g₁ : ℤ)
   have h₂ : (g₁ : ℤ) = _ := Int.gcd_eq_gcd_ab e.2.2 m
   linear_combination k*h₀ + k*(Int.gcdB e.1 (g₂ : ℤ))*h₁ +
     k*(Int.gcdB e.1 (g₂ : ℤ))*(Int.gcdB e.2.1 (g₁ : ℤ))*h₂
 choose vx vy vz rem h using hv
 exact ⟨vx, vy, vz, rem, h⟩
lemma dvd_const_of_cartier (p r k : ℕ) (hp : p.Prime) (hn : p^r ∣ k+2)
   (F H : Laurent XYZ) (W : XYZ → ℤ) (hw : CartierCondition p r W)
   (hW : ∀ e, (p : ℤ)^r ∣ act (F^2) W e - H.coeff e) :
   (p : ℤ)^r ∣ (F^k * H).coeff 0 := by
 have hn' : (p : ℤ)^r ∣ (k : ℤ)+1+1 := by
   exact_mod_cast hn
 obtain ⟨vx, vy, vz, rem, h⟩ := cartier_decompose p r hp W hw
 let vx' : XYZ → ℤ := fun e => xExp e*vx e
 let vy' : XYZ → ℤ := fun e => yExp e*vy e
 let vz' : XYZ → ℤ := fun e => zExp e*vz e
 have he : W = vx'+vy'+vz'+fun e => (p : ℤ)^r*rem e := funext h
 have d1 := hn'.trans (dvd_act_log xExp F vx (k+1))
 have d2 := hn'.trans (dvd_act_log yExp F vy (k+1))
 have d3 := hn'.trans (dvd_act_log zExp F vz (k+1))
 have dW : (p : ℤ)^r ∣ act (F^(k+2)) W 0 := by
   rw [he, act_add_right, act_add_right, act_add_right, act_int_mul]
   exact dvd_add (dvd_add (dvd_add d1 d2) d3) (dvd_mul_right _ _)
 have hd := dvd_act_of_pointwise (F^k) (act (F^2) W - H.coeff) 0 ((p : ℤ)^r) hW
 rw [act_sub_right, ← act_mul, ← pow_add, act_coeff] at hd
 exact (dvd_sub dW hd).trans (by rw [sub_sub_cancel])
end A329105.CartierResidue
end
section
namespace A329105.SparseLaurent
open AddMonoidAlgebra A329105.CartierResidue
abbrev Exp := ℤ × ℤ × ℤ × ℤ
abbrev Term := Exp × ℤ
abbrev Data := List Term
noncomputable def eval (xs : Data) : Laurent Exp :=
 (xs.map (fun t => single t.1 t.2)).sum
@[simp] lemma eval_nil : eval [] = 0 := rfl
@[simp] lemma eval_cons (t : Term) (xs : Data) :
   eval (t::xs)=single t.1 t.2+eval xs := rfl
@[simp] lemma eval_append (xs ys : Data) : eval (xs++ys)=eval xs+eval ys := by
 simp [eval]
@[simp] lemma eval_perm {xs ys : Data} (h : xs.Perm ys) : eval xs=eval ys :=
 (h.map _).sum_eq
def insertHead (t : Term) : Data → Data
 | [] => if t.2=0 then [] else [t]
 | u::us => if t.1=u.1 then
     if t.2+u.2=0 then us else (t.1,t.2+u.2)::us
   else if t.2=0 then u::us else t::u::us
private lemma eval_insert (t : Term) (xs : Data) : eval (insertHead t xs)=single t.1 t.2+eval xs := by
 rcases xs with _|⟨u,us⟩
 · simp only [insertHead]; split <;> simp_all
 · simp only [insertHead]; split
   · rename_i h
     simp only [eval_cons,← h]
     split <;> rename_i hh
     · have hz : single t.1 t.2 + (single t.1 u.2 : Laurent Exp) = 0 := by
         rw [← single_add,hh,single_zero]
       simp only [← add_assoc,hz,zero_add]
     · rw [eval_cons,← add_assoc,← single_add]
   · split <;> simp_all
def squash : Data → Data
 | [] => []
 | t::ts => insertHead t (squash ts)
lemma eval_squash (xs : Data) : eval (squash xs) = eval xs := by
 induction xs with
 | nil => rfl
 | cons _ xs h => simp [squash,eval_insert,h]
def leExp (a b : Exp) : Bool :=
 if a.1≠b.1 then decide (a.1< b.1)
 else if a.2.1≠b.2.1 then decide (a.2.1< b.2.1)
 else if a.2.2.1≠b.2.2.1 then decide (a.2.2.1< b.2.2.1)
 else decide (a.2.2.2≤ b.2.2.2)
def mergeFuel : ℕ → Data → Data → Data
 | 0, xs, ys => xs++ys
 | _+1, [], ys => ys
 | _+1, xs, [] => xs
 | n+1, x::xs, y::ys =>
   if x.1=y.1 then insertHead (x.1,x.2+y.2) (mergeFuel n xs ys)
   else if leExp x.1 y.1 then x::mergeFuel n xs (y::ys) else y::mergeFuel n (x::xs) ys
private lemma eval_mergeFuel (n : ℕ) (xs ys : Data) : eval (mergeFuel n xs ys)=eval xs+eval ys := by
 induction n generalizing xs ys with
 | zero => simp [mergeFuel]
 | succ n ih =>
   cases xs with
   | nil => simp [mergeFuel]
   | cons x xs =>
     cases ys with
     | nil => simp [mergeFuel]
     | cons y ys =>
       simp only [mergeFuel]
       split
       · rename_i h
         simp only [eval_insert,ih,eval_cons,← h,single_add]
         abel
       · split <;> simp only [eval_cons,ih] <;> abel
def merge (xs ys : Data) : Data := mergeFuel (xs.length+ys.length) xs ys
@[simp] lemma eval_merge (xs ys : Data) : eval (merge xs ys)=eval xs+eval ys := eval_mergeFuel _ xs ys
private def sortFuel : ℕ → Data → Data
 | 0, xs => xs
 | n+1, xs =>
   if xs.length≤ 1 then squash xs else
     let cut := xs.length/2
     merge (sortFuel n (xs.take cut)) (sortFuel n (xs.drop cut))
private lemma eval_sortFuel (n : ℕ) (xs : Data) : eval (sortFuel n xs)=eval xs := by
 induction n generalizing xs with
 | zero => rfl
 | succ n ih =>
   simp only [sortFuel]
   split
   · exact eval_squash xs
   · rw [merge,eval_mergeFuel,ih,ih,← eval_append,List.take_append_drop]
def normalize (xs : Data) : Data := sortFuel xs.length xs
@[simp] lemma eval_normalize (xs : Data) : eval (normalize xs)=eval xs := by
 exact eval_sortFuel _ _
def sum (xs : List Data) : Data := normalize xs.flatten
def mulTerm (t u : Term) : Term := (t.1+u.1,t.2*u.2)
@[simp] lemma eval_sum (xs : List Data) : eval (sum xs)=(xs.map eval).sum := by
 rw [sum,eval_normalize]
 induction xs with
 | nil => rfl
 | cons _ xs h => simp [h]
def paramExp : Exp →+ ℤ :=
 { toFun := fun e => e.2.2.2
   map_zero' := rfl
   map_add' := fun _ _ => rfl }
def xExp : Exp →+ ℤ :=
 { toFun := Prod.fst
   map_zero' := rfl
   map_add' := fun _ _ => rfl }
def yExp : Exp →+ ℤ :=
 { toFun := fun e => e.2.1
   map_zero' := rfl
   map_add' := fun _ _ => rfl }
end A329105.SparseLaurent
end
section
namespace A329105.PackedLaurent
open AddMonoidAlgebra A329105.CartierResidue
open scoped Pointwise
open SparseLaurent (Exp)
inductive Form where
 | atom (e : Exp) (n : ℤ)
 | add (x y : Form)
 | mul (x y : Form)
namespace Form
def constant (n : ℤ) := Form.atom 0 n
def scale (n : ℤ) (x : Form) := Form.mul (constant n) x
def sub (x y : Form) := Form.add x (scale (-1) y)
def pow (x : Form) : ℕ → Form
 | 0 => constant 1
 | n+1 => Form.mul x (pow x n)
def sum (xs : List Form) : Form := xs.foldr Form.add (constant 0)
def subst (f : Exp →+ Exp) : Form → Form
 | .atom e n => .atom (f e) n
 | .add x y => .add (subst f x) (subst f y)
 | .mul x y => .mul (subst f x) (subst f y)
def logDiff (f : Exp →+ ℤ) : Form → Form
 | .atom e n => .atom e (f e*n)
 | .add x y => .add (logDiff f x) (logDiff f y)
 | .mul x y => .add (.mul (logDiff f x) y) (.mul x (logDiff f y))
noncomputable def denotation : Form → Laurent Exp
 | .atom e n => single e n
 | .add x y => denotation x + denotation y
 | .mul x y => denotation x * denotation y
@[simp] lemma denote_subst (f : Exp →+ Exp) (x : Form) :
   denotation (subst f x) = mapDomainRingHom ℤ f (denotation x) := by
 induction x with
 | atom e n => change _ = mapDomain f (single e n : Laurent Exp); rw [mapDomain_single]; rfl
 | add x y hx hy => simp only [subst,denotation,hx,hy,map_add]
 | mul x y hx hy => simp only [subst,denotation,hx,hy,map_mul]
@[simp] lemma denote_logDiff (f : Exp →+ ℤ) (x : Form) :
   denotation (logDiff f x) = logPoly f (denotation x) := by
 induction x <;> simp only [logDiff,denotation,logPoly_add,logPoly_mul,logPoly_single, *]
def boundCoord (w : Exp →+ ℤ) : Form → ℕ
 | .atom e _ => (w e).natAbs
 | .add x y => max (boundCoord w x) (boundCoord w y)
 | .mul x y => boundCoord w x + boundCoord w y
def zExp : Exp →+ ℤ where
 toFun e := e.2.2.1
 map_zero' := rfl
 map_add' _ _ := rfl
def radius (x : Form) := max (boundCoord SparseLaurent.xExp x)
 (max (boundCoord SparseLaurent.yExp x) (boundCoord zExp x))
def box (n : ℕ) : Set Exp := {e | e.1.natAbs≤ n ∧ e.2.1.natAbs≤ n ∧ e.2.2.1.natAbs≤ n}
private lemma support_coord (w : Exp →+ ℤ) (x : Form) {e : Exp}
   (he : e ∈ (denotation x).coeff.support) : (w e).natAbs ≤ boundCoord w x := by
 classical
 induction x generalizing e with
 | atom v c =>
   have hv : e=v := Finset.mem_singleton.mp (Finsupp.support_single_subset he)
   subst e
   rfl
 | add x y hx hy =>
   change e ∈ ((denotation x).coeff+(denotation y).coeff).support at he
   rcases Finset.mem_union.mp (Finsupp.support_add he) with h|h
   · exact (hx h).trans (le_max_left ..)
   · exact (hy h).trans (le_max_right ..)
 | mul x y hx hy =>
   have hm := support_coeff_mul_subset (denotation x) (denotation y) he
   obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hm
   rw [map_add]
   exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (hx ha) (hy hb))
lemma support_denotation (x : Form) : ↑(denotation x).coeff.support ⊆ box (radius x) := by
 intro e he
 exact ⟨(support_coord SparseLaurent.xExp x he).trans (le_max_left ..),
   (support_coord SparseLaurent.yExp x he).trans ((le_max_left ..).trans (le_max_right ..)),
   (support_coord zExp x he).trans ((le_max_right ..).trans (le_max_right ..))⟩
def weight : Exp →+ ℤ where
 toFun e := e.1+9*e.2.1+81*e.2.2.1+729*e.2.2.2
 map_zero' := by decide
 map_add' a b := by
   rcases a with ⟨a₁,a₂,a₃,a₄⟩
   rcases b with ⟨b₁,b₂,b₃,b₄⟩
   change (a₁+b₁)+9*(a₂+b₂)+81*(a₃+b₃)+729*(a₄+b₄)=_
   change _ = (a₁+9*a₂+81*a₃+729*a₄)+(b₁+9*b₂+81*b₃+729*b₄)
   ring
lemma weight_inj : Set.InjOn weight (box 4) := by
 rintro ⟨a,b,c,d⟩ ha ⟨e,f,g,h⟩ hb hw
 change a+9*b+81*c+729*d=e+9*f+81*g+729*h at hw
 change a.natAbs≤ 4 ∧ b.natAbs≤ 4 ∧ c.natAbs≤ 4 at ha
 change e.natAbs≤ 4 ∧ f.natAbs≤ 4 ∧ g.natAbs≤ 4 at hb
 have h₁ : a=e := by
   have hh : a-e=9*((f-b)+9*(g-c)+81*(h-d)) := by linarith
   omega
 have h₂ : b=f := by
   have hh : b-f=9*((g-c)+9*(h-d)) := by linarith
   omega
 have h₃ : c=g := by
   have hh : c-g=9*(h-d) := by linarith
   omega
 have h₄ : d=h := by linarith
 cases h₁; cases h₂; cases h₃; cases h₄; rfl
def lowest : Form → ℤ
 | .atom e _ => weight e
 | .add x y => min (lowest x) (lowest y)
 | .mul x y => lowest x + lowest y
def pack {S : Type*} [Ring S] (t : S) : Form → S
 | .atom _ n => n
 | .add x y =>
   let l := min (lowest x) (lowest y)
   t^((lowest x-l).toNat)*pack t x + t^((lowest y-l).toNat)*pack t y
 | .mul x y => pack t x*pack t y
def pack2 (bits : ℕ) : Form → ℤ
 | .atom _ n => n
 | .add x y =>
   let l := min (lowest x) (lowest y)
   (pack2 bits x <<< (bits*(lowest x-l).toNat)) +
     (pack2 bits y <<< (bits*(lowest y-l).toNat))
 | .mul x y => pack2 bits x*pack2 bits y
lemma pack2_eq (bits : ℕ) (x : Form) : pack2 bits x = pack ((2 : ℤ)^bits) x := by
 induction x with
 | atom e n => rfl
 | add x y hx hy =>
   simp only [pack2,pack,Int.shiftLeft_eq',Int.natCast_pow,hx,hy,pow_mul]
   ring
 | mul x y hx hy => simp only [pack2,pack,hx,hy]
def mass : Form → ℕ
 | .atom _ n => n.natAbs
 | .add x y => mass x+mass y
 | .mul x y => mass x*mass y
noncomputable def majorant (t : Polynomial ℕ) : Form → Polynomial ℕ
 | .atom _ n => Polynomial.C n.natAbs
 | .add x y =>
   let l := min (lowest x) (lowest y)
   t^((lowest x-l).toNat)*majorant t x + t^((lowest y-l).toNat)*majorant t y
 | .mul x y => majorant t x*majorant t y
lemma eval_pack (B : ℤ) (x : Form) : (pack (Polynomial.X : Polynomial ℤ) x).eval B = pack B x := by
 induction x <;> simp [pack, *]
lemma eval_majorant (x : Form) : (majorant Polynomial.X x).eval 1 = mass x := by
 induction x <;> simp [majorant,mass, *]
private def Dominated (p : Polynomial ℤ) (q : Polynomial ℕ) :=
 ∀ n, (p.coeff n).natAbs ≤ q.coeff n
private lemma Dominated.add {p p' : Polynomial ℤ} {q q' : Polynomial ℕ}
   (h : Dominated p q) (h' : Dominated p' q') : Dominated (p+p') (q+q') := by
 intro n
 rw [Polynomial.coeff_add,Polynomial.coeff_add]
 exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (h n) (h' n))
private lemma abs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
   (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | @insert a s ha ih =>
   simp only [Finset.sum_insert ha]
   exact (Int.natAbs_add_le ..).trans (Nat.add_le_add_left ih _)
private lemma Dominated.mul {p p' : Polynomial ℤ} {q q' : Polynomial ℕ}
   (h : Dominated p q) (h' : Dominated p' q') : Dominated (p*p') (q*q') := by
 intro n
 rw [Polynomial.coeff_mul,Polynomial.coeff_mul]
 apply (abs_sum_le _ _).trans
 apply Finset.sum_le_sum
 intro i _
 rw [Int.natAbs_mul]
 exact Nat.mul_le_mul (h i.1) (h' i.2)
private lemma Dominated.shift {p : Polynomial ℤ} {q : Polynomial ℕ} (h : Dominated p q) (a : ℕ) :
   Dominated (Polynomial.X^a*p) (Polynomial.X^a*q) := by
 intro n
 rw [Polynomial.coeff_X_pow_mul',Polynomial.coeff_X_pow_mul']
 split_ifs with h₀
 · exact h _
 · simp
private lemma pack_dominated (x : Form) : Dominated (pack Polynomial.X x) (majorant Polynomial.X x) := by
 induction x with
 | atom e c =>
   intro n
   simp only [pack,majorant,← Polynomial.C_eq_intCast c,Polynomial.coeff_C]
   split_ifs <;> simp
 | add x y hx hy => exact (hx.shift _).add (hy.shift _)
 | mul x y hx hy => exact hx.mul hy
lemma pack_coeff_le (x : Form) (n : ℕ) : ((pack (Polynomial.X : Polynomial ℤ) x).coeff n).natAbs ≤ mass x := by
 apply (pack_dominated x n).trans
 rw [← eval_majorant x]
 by_cases hn : n ≤ (majorant Polynomial.X x).natDegree
 · simp only [Polynomial.eval_eq_sum_range, one_pow, mul_one]
   exact Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_range_succ_iff.mpr hn)
 · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
   exact Nat.zero_le _
private lemma polynomial_zero_of_eval (B : ℤ) (hB : B≠0) (p : Polynomial ℤ)
   (h : p.eval B=0) (hb : ∀ n, (p.coeff n).natAbs < B.natAbs) : p=0 := by
 ext n
 rw [Polynomial.coeff_zero]
 induction n generalizing p with
 | zero =>
   have he := congrArg (Polynomial.eval B) p.X_mul_divX_add
   simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,h] at he
   have hd : B ∣ p.coeff 0 := ⟨-p.divX.eval B,by linear_combination he⟩
   by_contra hn
   exact (not_le_of_gt (hb 0)) (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr hd))
 | succ n ih =>
   have he := congrArg (Polynomial.eval B) p.X_mul_divX_add
   simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,h] at he
   have hd : B ∣ p.coeff 0 := ⟨-p.divX.eval B,by linear_combination he⟩
   have h₀ : p.coeff 0=0 := by
     by_contra hn
     exact (not_le_of_gt (hb 0)) (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr hd))
   rw [h₀,add_zero] at he
   rw [← Polynomial.coeff_divX]
   exact ih p.divX ((mul_eq_zero.mp he).resolve_left hB) (by intro j; rw [Polynomial.coeff_divX]; exact hb _)
lemma pack_correct (x : Form) :
   LaurentPolynomial.T (lowest x) * Polynomial.toLaurent (pack Polynomial.X x) =
     mapDomainRingHom ℤ weight (denotation x) := by
 induction x with
 | atom e c =>
   simp only [lowest,pack,denotation,← Polynomial.C_eq_intCast c,Polynomial.toLaurent_C]
   change (single (weight e) 1 : Laurent ℤ) * single 0 c = mapDomain weight (single e c : Laurent Exp)
   simp [mapDomain_single]
 | add x y hx hy =>
   let m := min (lowest x) (lowest y)
   have hm₁ : m+(((lowest x-m).toNat : ℕ):ℤ)=lowest x := by dsimp [m]; omega
   have hm₂ : m+(((lowest y-m).toNat : ℕ):ℤ)=lowest y := by dsimp [m]; omega
   simp only [lowest,pack,denotation,map_add,map_mul,Polynomial.toLaurent_X_pow,mul_add]
   change LaurentPolynomial.T m * (LaurentPolynomial.T ((lowest x-m).toNat : ℕ) * _) +
     LaurentPolynomial.T m * (LaurentPolynomial.T ((lowest y-m).toNat : ℕ) * _) = _
   rw [← mul_assoc,← LaurentPolynomial.T_add,hm₁,hx,← mul_assoc,← LaurentPolynomial.T_add,hm₂,hy]
 | mul x y hx hy =>
   simp only [lowest,pack,denotation,map_mul,LaurentPolynomial.T_add,← hx,← hy]
   ring
lemma zero_of_pack_zero_inBox (B : ℤ) (hB : B≠0) (x : Form)
   (hx : ↑(denotation x).coeff.support ⊆ box 4)
   (hm : mass x < B.natAbs) (h : pack B x=0) : denotation x=0 := by
 have hp : pack Polynomial.X x=0 := polynomial_zero_of_eval B hB _ (by rwa [eval_pack])
   (fun n => (pack_coeff_le x n).trans_lt hm)
 have he := pack_correct x
 rw [hp,map_zero,mul_zero] at he
 have hz : (Finsupp.mapDomain weight (denotation x).coeff) = Finsupp.mapDomain weight (0 : (Exp →₀ ℤ)) := by
   have h := congrArg (fun P : Laurent ℤ => P.coeff) he.symm
   change Finsupp.mapDomain weight (denotation x).coeff = 0 at h
   rwa [Finsupp.mapDomain_zero]
 exact AddMonoidAlgebra.coeff_injective (Finsupp.mapDomain_injOn (box 4) weight_inj hx (by simp) hz)
lemma zero_of_pack_zero (B : ℤ) (hB : B≠0) (x : Form) (hr : radius x ≤ 4)
   (hm : mass x < B.natAbs) (h : pack B x=0) : denotation x=0 := by
 apply zero_of_pack_zero_inBox B hB x _ hm h
 intro e he
 have ⟨a,b,c⟩ := support_denotation x he
 exact ⟨a.trans hr,b.trans hr,c.trans hr⟩
end Form
end A329105.PackedLaurent
end
section
namespace A329105
open PowerSeries
open scoped BigOperators
namespace PeriodEquation
variable {R : Type*} [CommRing R]
def operator : Fin 7 → Fin 4 → ℤ :=
 ![![0,0,0,1], ![-1,-3,-3,7], ![-24,-80,-84,-10], ![-102,-428,-504,-178],
   ![-36,-414,-810,-387], ![999,1863,891,27], ![1620,3510,2430,540]]
noncomputable def euler (H : PowerSeries R) : PowerSeries R := X * derivative R H
@[simp] lemma coeff_euler (H : PowerSeries R) (n : ℕ) :
   coeff n (euler H) = (n:R)*coeff n H := by
 cases n with
 | zero => simp [euler]
 | succ n =>
   rw [euler,← pow_one (X : PowerSeries R),coeff_X_pow_mul',
     if_pos (by omega : 1≤ n+1),Nat.add_sub_cancel,coeff_derivative]
   push_cast
   ring
@[simp] lemma coeff_iterate_euler (H : PowerSeries R) (k n : ℕ) :
   coeff n ((euler (R:=R))^[k] H) = (n:R)^k * coeff n H := by
 induction k with
 | zero => simp
 | succ k ih => rw [Function.iterate_succ_apply', coeff_euler, ih, pow_succ', mul_assoc]
noncomputable def row (j : Fin 7) (H : PowerSeries R) : PowerSeries R :=
 ∑ k : Fin 4, C (operator j k : R) * ((euler (R:=R))^[k.val] H)
noncomputable def applyOperator (H : PowerSeries R) : PowerSeries R :=
 ∑ j : Fin 7, X^j.val * row j H
end PeriodEquation
end A329105
end
section
namespace A329105.PeriodPullback
variable {K : Type*} [Field K] [Algebra ℤ K]
variable (D : Derivation ℤ K K)
private lemma dMul (a b : K) : D (a*b)=a*D b+b*D a := by
 simpa only [smul_eq_mul] using D.leibniz a b
private lemma dDiv (a b : K) : D (a/b)=(b*D a-a*D b)/b^2 := by
 rw [D.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,div_eq_mul_inv,inv_pow,mul_comm]
private lemma dSq (a : K) : D (a^2)=2*a*D a := by
 rw [pow_two,dMul]
 ring
private lemma dTwo : D (2:K)=0 := D.map_natCast 2
private lemma dThree : D (3:K)=0 := D.map_natCast 3
private lemma dFour : D (4:K)=0 := D.map_natCast 4
noncomputable def normal (I f : K) : K := D (D (D f))+4*I*D f+2*D I*f
noncomputable def gauge (P Q : K) : K := Q-D P/2-P^2/4
lemma normal_gauge (h₂ : (2:K)≠0) (P Q G H : K) (hG : D G=P*G) :
   normal D (gauge D P Q) (G*H) = G*(D (D (D H))+3*P*D (D H)+
     (D P+4*Q+2*P^2)*D H+(2*D Q+4*P*Q)*H) := by
 have h₄ : (4:K)≠0 := by rw [show (4:K)=2^2 by ring]; exact pow_ne_zero _ h₂
 simp only [normal,gauge,dMul,dDiv,dSq,map_sub,map_add,dTwo,dFour,mul_zero,sub_zero,hG]
 field_simp [h₂,h₄]
 ring
noncomputable def halfSchwarzian (u : K) : K :=
 (D (D u)/u-(3/2)*(D u/u)^2)/2
lemma normal_pullback (h₂ : (2:K)≠0) (u I I₁ f f₁ f₂ f₃ : K) (hu : u≠0)
   (hf₀ : D f=u*f₁) (hf₁ : D f₁=u*f₂) (hf₂ : D f₂=u*f₃) (hI : D I=u*I₁) :
   normal D (u^2*I+halfSchwarzian D u) (f/u) = u^2*(f₃+4*I*f₁+2*I₁*f) := by
 simp only [normal,halfSchwarzian,dMul,dDiv,dSq,map_sub,map_add,dTwo,dThree,
   mul_zero,sub_zero,add_zero,zero_div,hf₀,hf₁,hf₂,hI]
 field_simp [hu,h₂]
 ring
noncomputable def rebase (t : K) : Derivation ℤ K K := (D t)⁻¹ • D
lemma rebase_apply (t f : K) : rebase D t f = (D t)⁻¹*D f := by
 rw [rebase,Derivation.smul_apply,smul_eq_mul]
lemma rebase_chain (t f : K) (ht : D t≠0) : D f=D t*(rebase D t) f := by
 rw [rebase_apply,← mul_assoc,mul_inv_cancel₀ ht,one_mul]
lemma normal_rebase (h₂ : (2:K)≠0) (t I f : K) (ht : D t≠0) :
   normal D ((D t)^2*I+halfSchwarzian D (D t)) (f/D t) =
     (D t)^2*normal (rebase D t) I f :=
 normal_pullback D h₂ _ _ _ _ _ _ _ ht
   (rebase_chain D t f ht) (rebase_chain D t _ ht)
   (rebase_chain D t _ ht) (rebase_chain D t I ht)
end A329105.PeriodPullback
end
section
namespace A329105.PeriodOperator
open PeriodEquation
variable {K : Type*} [Field K] [Algebra ℤ K]
def discriminant (z : K) := (1-z)*(1+4*z)*(1-5*z)
def P (z : K) := (50*z^3-38*z^2-3*z+1)/(z*discriminant z)
def Q (z : K) := (360*z^4+33*z^3-68*z^2-27*z-2)/(4*z*discriminant z*(3*z+1)^2)
def I (z : K) :=
 (2700*z^8-2340*z^7+2613*z^6+1386*z^5+311*z^4+112*z^3+15*z^2+2*z+1)/
   (4*z^2*(discriminant z)^2*(3*z+1)^2)
noncomputable def col (z : K) (k : Fin 4) : K :=
 ∑ j : Fin 7, (operator j k : K)*z^j.val
private lemma dMul (D : Derivation ℤ K K) (a b : K) : D (a*b)=a*D b+b*D a := by
 simpa only [smul_eq_mul] using D.leibniz a b
private lemma dDiv (D : Derivation ℤ K K) (a b : K) :
   D (a/b)=(b*D a-a*D b)/b^2 := by
 rw [D.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,div_eq_mul_inv,inv_pow,mul_comm]
private lemma dPow (D : Derivation ℤ K K) (a : K) (n : ℕ) :
   D (a^n) = n*a^(n-1)*D a := by
 rw [D.leibniz_pow,nsmul_eq_mul,smul_eq_mul,mul_assoc]
private lemma d1 (D : Derivation ℤ K K) : D 1=0 := D.map_one_eq_zero
private lemma d2 (D : Derivation ℤ K K) : D 2=0 := D.map_natCast 2
private lemma d3 (D : Derivation ℤ K K) : D 3=0 := D.map_natCast 3
private lemma d4 (D : Derivation ℤ K K) : D 4=0 := D.map_natCast 4
private lemma d5 (D : Derivation ℤ K K) : D 5=0 := D.map_natCast 5
private lemma d27 (D : Derivation ℤ K K) : D 27=0 := D.map_natCast 27
private lemma d33 (D : Derivation ℤ K K) : D 33=0 := D.map_natCast 33
private lemma d38 (D : Derivation ℤ K K) : D 38=0 := D.map_natCast 38
private lemma d50 (D : Derivation ℤ K K) : D 50=0 := D.map_natCast 50
private lemma d68 (D : Derivation ℤ K K) : D 68=0 := D.map_natCast 68
private lemma d360 (D : Derivation ℤ K K) : D 360=0 := D.map_natCast 360
private lemma dR (D : Derivation ℤ K K) (z : K) (hz : D z=1) :
   D (discriminant z) = 60*z^2-38*z-2 := by
 simp only [discriminant,dMul,map_add,map_sub,hz,d1,d4,d5]
 ring
private lemma col0 (z : K) : col z 0 =
   (0:K)*z^0 + (-1:K)*z^1 + (-24:K)*z^2 + (-102:K)*z^3 + (-36:K)*z^4 + (999:K)*z^5 + (1620:K)*z^6 := by
 simp only [col,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
 change (((0:ℤ):K)*z^0 + (((-1:ℤ):K)*z^1 + (((-24:ℤ):K)*z^2 + (((-102:ℤ):K)*z^3 + (((-36:ℤ):K)*z^4 + (((999:ℤ):K)*z^5 + (((1620:ℤ):K)*z^6))))))) = _
 push_cast
 ring
private lemma col1 (z : K) : col z 1 =
   (0:K)*z^0 + (-3:K)*z^1 + (-80:K)*z^2 + (-428:K)*z^3 + (-414:K)*z^4 + (1863:K)*z^5 + (3510:K)*z^6 := by
 simp only [col,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
 change (((0:ℤ):K)*z^0 + (((-3:ℤ):K)*z^1 + (((-80:ℤ):K)*z^2 + (((-428:ℤ):K)*z^3 + (((-414:ℤ):K)*z^4 + (((1863:ℤ):K)*z^5 + (((3510:ℤ):K)*z^6))))))) = _
 push_cast
 ring
private lemma col2 (z : K) : col z 2 =
   (0:K)*z^0 + (-3:K)*z^1 + (-84:K)*z^2 + (-504:K)*z^3 + (-810:K)*z^4 + (891:K)*z^5 + (2430:K)*z^6 := by
 simp only [col,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
 change (((0:ℤ):K)*z^0 + (((-3:ℤ):K)*z^1 + (((-84:ℤ):K)*z^2 + (((-504:ℤ):K)*z^3 + (((-810:ℤ):K)*z^4 + (((891:ℤ):K)*z^5 + (((2430:ℤ):K)*z^6))))))) = _
 push_cast
 ring
private lemma col3 (z : K) : col z 3 =
   (1:K)*z^0 + (7:K)*z^1 + (-10:K)*z^2 + (-178:K)*z^3 + (-387:K)*z^4 + (27:K)*z^5 + (540:K)*z^6 := by
 simp only [col,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
 change (((1:ℤ):K)*z^0 + (((7:ℤ):K)*z^1 + (((-10:ℤ):K)*z^2 + (((-178:ℤ):K)*z^3 + (((-387:ℤ):K)*z^4 + (((27:ℤ):K)*z^5 + (((540:ℤ):K)*z^6))))))) = _
 push_cast
 ring
variable [CharZero K]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2000 in
lemma symmetric_square (D : Derivation ℤ K K) (z : K) (hz : D z=1)
   (hnz : z≠0) (hR : discriminant z≠0) (h3 : 3*z+1≠0) :
   let c₀ := col z 0
   let c₁ := col z 1
   let c₂ := col z 2
   let c₃ := col z 3
   c₃=(3*z+1)^3*discriminant z ∧
   (3*c₃+c₂)*z^2 = z^3*c₃*(3*P z) ∧
   (c₃+c₂+c₁)*z = z^3*c₃*(D (P z)+4*Q z+2*(P z)^2) ∧
   c₀ = z^3*c₃*(2*D (Q z)+4*P z*Q z) := by
 have h2₀ : (2:K)≠0 := by norm_num
 have h4₀ : (4:K)≠0 := by norm_num
 dsimp only
 refine ⟨?_,?_,?_,?_⟩ <;>
   simp only [col0,col1,col2,col3,P,Q,dDiv,dMul,dPow,map_add,map_sub,dR D z hz,
     hz,d1,d2,d3,d4,d27,d33,d38,d50,d68,d360] <;>
   generalize hb : (3*z+1) = b at * <;>
   field_simp [hnz,h3,hR,h2₀,h4₀] <;> (try rw [← hb]) <;> unfold discriminant <;> ring
lemma gauge_identity (D : Derivation ℤ K K) (z : K) (hz : D z=1)
   (hnz : z≠0) (hR : discriminant z≠0) (h3 : 3*z+1≠0) :
   P z=1/z+D (discriminant z)/(2*discriminant z) ∧
   PeriodPullback.gauge D (P z) (Q z)=I z := by
 have h2₀ : (2:K)≠0 := by norm_num
 have h4₀ : (4:K)≠0 := by norm_num
 constructor <;>
   simp only [PeriodPullback.gauge,P,Q,I,dDiv,dMul,dPow,map_add,map_sub,dR D z hz,
     hz,d1,d3,d38,d50] <;>
   generalize hb : (3*z+1) = b at * <;>
   field_simp [hnz,h3,hR,h2₀,h4₀] <;> (try rw [← hb]) <;> unfold discriminant <;> ring
lemma gauge_derivative (D : Derivation ℤ K K) (z G : K) (hz : D z=1)
   (hnz : z≠0) (hR : discriminant z≠0) (h3 : 3*z+1≠0)
   (hG : G^2=z^2*discriminant z) : D G=P z*G := by
 have h2 : (2:K)≠0 := by norm_num
 have hG0 : G≠0 := by
   intro h
   rw [h,zero_pow (by decide : 2≠0)] at hG
   exact (mul_ne_zero (pow_ne_zero _ hnz) hR) hG.symm
 have hd := congrArg D hG
 simp only [dMul,dPow,hz,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] at hd
 rw [(gauge_identity D z hz hnz hR h3).1]
 apply mul_left_cancel₀ (mul_ne_zero h2 hG0)
 calc
   _ = z^2*D (discriminant z)+discriminant z*(2*z) := hd
   _ = _ := by
     field_simp [hnz,hR,h2]
     linear_combination -(z*D (discriminant z)+2*discriminant z)*hG
lemma normal_of_operator {R : Type*} [CommRing R]
   (ev : PowerSeries R →+* K) (D : Derivation ℤ K K)
   (hder : ∀ F, D (ev F)=ev (PowerSeries.derivative R F))
   (F : PowerSeries R) (hF : applyOperator F=0)
   (z G : K) (hz : ev PowerSeries.X=z) (hnz : z≠0)
   (hR : discriminant z≠0) (h3 : 3*z+1≠0) (hG : G^2=z^2*discriminant z) :
   PeriodPullback.normal D (I z) (G*ev F)=0 := by
 have hd : D z=1 := by rw [←hz,hder,PowerSeries.derivative_X,map_one]
 have he (f : PowerSeries R) : ev (euler f)=z*D (ev f) := by
   rw [euler,map_mul,hz,← hder]
 have hem (n : ℕ) : ev ((euler (R:=R))^[n] F)=((fun q : K => z*D q)^[n]) (ev F) := by
   induction n with
   | zero => rfl
   | succ n ih => rw [Function.iterate_succ_apply',he,ih,Function.iterate_succ_apply']
 have hE := congrArg ev hF
 have hC (a : ℤ) : ev (PowerSeries.C (a:R))=(a:K) := by
   rw [map_intCast (PowerSeries.C : R →+* PowerSeries R) a,map_intCast]
 simp only [applyOperator,row,map_sum,map_mul,map_pow,hC,
   hz,hem,map_zero,Finset.mul_sum,mul_comm (z^_) _,mul_assoc] at hE
 have hE' : (∑ k : Fin 4, col z k*((fun q : K => z*D q)^[k.val]) (ev F))=0 := by
   unfold PeriodOperator.col
   simp only [Finset.sum_mul]
   rw [Finset.sum_comm]
   simpa only [mul_assoc,mul_left_comm,mul_comm] using hE
 have hD₁ : ∀ q : K, D (z*q)=z*D q+q := by intro q; simp only [dMul,hd,mul_one]
 have hD₂ : ∀ q : K, D (z*(z*D (D q)+D q))=z^2*D (D (D q))+3*z*D (D q)+D q := by
   intro q
   simp only [hD₁,map_add]
   ring
 have hform : col z 3*z^3*D (D (D (ev F)))+
     (3*col z 3+col z 2)*z^2*D (D (ev F))+
     (col z 3+col z 2+col z 1)*z*D (ev F)+col z 0*ev F=0 := by
   simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,Fin.sum_univ_zero,add_zero] at hE'
   let E := fun q : K => z*D q
   change col z 0*(E^[0]) (ev F)+(col z 1*(E^[1]) (ev F)+
     (col z 2*(E^[2]) (ev F)+col z 3*(E^[3]) (ev F)))=0 at hE'
   have h1 (q : K) : (E^[1]) q=z*D q := rfl
   have h2 (q : K) : (E^[2]) q=z*(z*D (D q)+D q) := by
     change z*D (z*D q)=_
     rw [hD₁]
   have h3' (q : K) : (E^[3]) q=z*(z^2*D (D (D q))+3*z*D (D q)+D q) := by
     rw [Function.iterate_succ_apply',h2]
     change z*D (z*(z*D (D q)+D q))=_
     rw [hD₂]
   rw [Function.iterate_zero_apply,h1,h2,h3'] at hE'
   linear_combination hE'
 obtain ⟨hc3,hc2,hc1,hc0⟩ := symmetric_square D z hd hnz hR h3
 have hn : z^3*col z 3≠0 := mul_ne_zero (pow_ne_zero _ hnz) (by rw [hc3]; exact mul_ne_zero (pow_ne_zero _ h3) hR)
 rw [hc2,hc1,hc0] at hform
 have hs : D (D (D (ev F)))+3*P z*D (D (ev F))+
     (D (P z)+4*Q z+2*(P z)^2)*D (ev F)+(2*D (Q z)+4*P z*Q z)*ev F=0 := by
   apply (mul_eq_zero.mp ?_).resolve_left hn
   linear_combination hform
 rw [← (gauge_identity D z hd hnz hR h3).2,
   PeriodPullback.normal_gauge D (by norm_num) _ _ _ _ (gauge_derivative D z G hd hnz hR h3 hG),hs,mul_zero]
end A329105.PeriodOperator
end
section
namespace A329105.CurveCertificate
section Formula
end Formula
end A329105.CurveCertificate
end
section
namespace A329105.CurvePullback
end A329105.CurvePullback
end
section
namespace A329105.LaurentDerivative
variable {R : Type*} [CommRing R]
noncomputable def euler (s : LaurentSeries R) : LaurentSeries R :=
 HahnSeries.ofSuppBddBelow (fun n => n • s.coeff n) ⟨s.order,fun n h => by
   exact le_of_not_gt (fun hl => h (by dsimp only; rw [HahnSeries.coeff_eq_zero_of_lt_order hl,smul_zero]))⟩
@[simp] lemma coeff_euler (s : LaurentSeries R) (n : ℤ) : (euler s).coeff n = n • s.coeff n := rfl
private lemma supp_euler (s : LaurentSeries R) : (euler s).support ⊆ s.support := by
 intro n hn
 contrapose! hn
 simp only [HahnSeries.mem_support,ne_eq,not_not] at hn ⊢
 simp [hn]
private noncomputable def eulerAdd : LaurentSeries R →+ LaurentSeries R where
 toFun := euler
 map_zero' := by ext1; funext n; simp only [coeff_euler,HahnSeries.coeff_zero,smul_zero]
 map_add' s t := by ext1; funext n; simp only [coeff_euler,HahnSeries.coeff_add,smul_add]
noncomputable def eulerDeriv [Algebra ℤ (LaurentSeries R)] : Derivation ℤ (LaurentSeries R) (LaurentSeries R) where
 toFun := eulerAdd
 map_add' := map_add eulerAdd
 map_smul' c s := by
   rw [Algebra.smul_def c s, eq_intCast (algebraMap ℤ (LaurentSeries R)) c, ← zsmul_eq_mul]
   exact map_zsmul eulerAdd c s
 map_one_eq_zero' := by
   ext1; funext n
   change (euler 1).coeff n = _
   simp only [coeff_euler,HahnSeries.coeff_zero,HahnSeries.coeff_one]
   split_ifs with h
   · subst n; simp
   · simp
 leibniz' s t := by
   change euler (s*t)=s*euler t+t*euler s
   rw [mul_comm t]
   ext1; funext n
   simp only [coeff_euler,HahnSeries.coeff_add',Pi.add_apply]
   rw [HahnSeries.coeff_mul,HahnSeries.coeff_mul_right' t.isPWO_support (supp_euler t),
     HahnSeries.coeff_mul_left' s.isPWO_support (supp_euler s),Finset.smul_sum,← Finset.sum_add_distrib]
   apply Finset.sum_congr rfl
   intro ij hij
   rw [← (Finset.mem_antidiagonal.mp hij).2.2]
   simp only [coeff_euler,add_smul,zsmul_eq_mul]
   ring
open scoped PowerSeries
noncomputable def ins : R⟦X⟧ →+* LaurentSeries R := HahnSeries.ofPowerSeries ℤ R
noncomputable def v : LaurentSeries R := HahnSeries.single 1 1
noncomputable def vneg : LaurentSeries R := HahnSeries.single (-1) 1
@[simp] lemma ins_X : ins (PowerSeries.X : R⟦X⟧)=v := HahnSeries.ofPowerSeries_X
lemma v_mul_vneg : (v : LaurentSeries R)*vneg=1 := by
 simp [v,vneg,HahnSeries.single_mul_single]
variable [Algebra ℤ (LaurentSeries R)]
noncomputable def diff : Derivation ℤ (LaurentSeries R) (LaurentSeries R) := (vneg : LaurentSeries R) • (eulerDeriv (R:=R))
@[simp] lemma diff_coeff (f : LaurentSeries R) (n : ℤ) :
   (diff f).coeff n = (n+1) • f.coeff (n+1) := by
 rw [diff,Derivation.smul_apply,smul_eq_mul]
 change (vneg * euler f).coeff n = _
 simp [vneg,HahnSeries.coeff_single_mul,sub_neg_eq_add,coeff_euler]
@[simp] lemma diff_v : diff (v : LaurentSeries R)=1 := by
 ext1; funext n
 simp only [diff_coeff,v,HahnSeries.coeff_single,HahnSeries.coeff_one]
 by_cases hn : n=0
 · subst n; simp
 · have h : n+1≠1 := by omega
   simp [h,hn]
@[simp] lemma ins_coeff_neg (f : R⟦X⟧) (n : ℤ) (hn : n<0) : (ins f).coeff n=0 := by
 change (HahnSeries.ofPowerSeries ℤ R f).coeff n=0
 rw [HahnSeries.ofPowerSeries_apply]
 apply HahnSeries.embDomain_notin_image_support
 intro h
 rcases h with ⟨j,_,hj⟩
 change (j:ℤ)=n at hj
 omega
@[simp] lemma diff_ins (F : R⟦X⟧) : diff (ins F)=ins (PowerSeries.derivative R F) := by
 ext1; funext n
 rw [diff_coeff]
 by_cases hn : 0≤ n
 · lift n to ℕ using hn
   rw [← Int.natCast_succ]
   rw [ins,HahnSeries.ofPowerSeries_apply_coeff,HahnSeries.ofPowerSeries_apply_coeff,PowerSeries.coeff_derivative]
   simp only [zsmul_eq_mul,Int.cast_add,Int.cast_one,Int.cast_natCast,Nat.succ_eq_add_one,Nat.cast_succ]
   ring
 · rw [ins_coeff_neg (PowerSeries.derivative R F) n (by omega)]
   by_cases h : n+1=0
   · rw [h,zero_smul]
   · rw [ins_coeff_neg _ _ (by omega),smul_zero]
end A329105.LaurentDerivative
end
section
namespace A329105.CurveCoordinates
open LaurentDerivative CurveCertificate
open scoped PowerSeries
noncomputable section
abbrev L := LaurentSeries ℚ
abbrev S := PowerSeries ℚ
abbrev inL := LaurentDerivative.ins (R:=ℚ)
instance : CharZero L := charZero_of_injective_ringHom
 (f := (HahnSeries.C : ℚ →+* L)) HahnSeries.C_injective
abbrev v₀ : L := v
def h : L := v₀⁻¹
lemma v_ne : v₀≠0 := by
 intro he
 have heq := congrArg (fun f : L => f.coeff 1) he
 simpa [v] using heq
lemma h_ne : h≠0 := inv_ne_zero v_ne
lemma inv_ins (f : S) (hf : PowerSeries.constantCoeff f≠0) : inL f⁻¹=(inL f)⁻¹ := by
 have hu : IsUnit f := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hf)
 have he : f*f⁻¹=1 := by
   rw [← PowerSeries.invOfUnit_eq f hf]
   exact PowerSeries.mul_invOfUnit f _ rfl
 have hz : inL f≠0 := fun h => hf (by rw [HahnSeries.ofPowerSeries_injective (show inL f=inL 0 by simpa using h),map_zero])
 apply mul_right_cancel₀ hz
 rw [inv_mul_cancel₀ hz,← map_mul,mul_comm f⁻¹ f,he,map_one]
lemma inL_ne_const (f : S) (hf : PowerSeries.constantCoeff f≠0) : inL f≠0 := by
 intro h
 have he := HahnSeries.ofPowerSeries_injective (show inL f=inL 0 by simpa using h)
 exact hf (by rw [he,map_zero])
end
end A329105.CurveCoordinates
end
section
namespace A329105.CuspUniqueness
open PowerSeries
open scoped PowerSeries
variable {R : Type*} [CommRing R]
noncomputable def regularNormal (J f : R⟦X⟧) : R⟦X⟧ :=
 euler (euler (euler f))-3*euler (euler f)+2*euler f+
   (4*J)*euler f+(2*euler J-4*J)*f
where euler := PeriodEquation.euler
lemma unique [IsDomain R] [CharZero R] (J f g : R⟦X⟧)
   (hj : 4*constantCoeff J=1) (hf : regularNormal J f=0) (hg : regularNormal J g=0)
   (h₁ : coeff 1 f=coeff 1 g) : f=g := by
 have ce (F : R⟦X⟧) (n : ℕ) : coeff n (regularNormal J F) =
     (n:R)^3*coeff n F-3*((n:R)^2*coeff n F)+2*((n:R)*coeff n F)+
     ∑ i ∈ Finset.range (n+1), (4*(((n-i:ℕ):R)-1)+2*(i:R))*coeff i J*coeff (n-i) F := by
   simp only [regularNormal,regularNormal.euler,map_add,map_sub,PeriodEquation.coeff_euler]
   have cN (m : ℕ) (H : R⟦X⟧) (i : ℕ) : coeff i ((m:R⟦X⟧)*H)=(m:R)*coeff i H := by
     rw [← map_natCast (PowerSeries.C : R →+* R⟦X⟧),coeff_C_mul]
   have c2 (H : R⟦X⟧) (i : ℕ) := cN 2 H i
   have c3 (H : R⟦X⟧) (i : ℕ) := cN 3 H i
   have c4 (H : R⟦X⟧) (i : ℕ) := cN 4 H i
   simp only [Nat.cast_ofNat] at c2 c3 c4
   rw [c3,c2,coeff_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
     Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,add_assoc,← Finset.sum_add_distrib]
   have he : (∑ i ∈ Finset.range (n+1),
       ((coeff i (4*J))*(coeff (n-i) (PeriodEquation.euler F))+
       (coeff i (2*PeriodEquation.euler J-4*J))*(coeff (n-i) F))) =
       ∑ i ∈ Finset.range (n+1), (4*(((n-i:ℕ):R)-1)+2*(i:R))*coeff i J*coeff (n-i) F := by
     apply Finset.sum_congr rfl
     intro i hi
     simp only [c2,c4,map_sub,PeriodEquation.coeff_euler]
     ring
   rw [he]
   simp only [PeriodEquation.coeff_euler]
   ring
 ext n
 induction n using Nat.strong_induction_on with
 | h n ih =>
   by_cases hn : n=1
   · simpa only [hn] using h₁
   have he := congrArg (coeff n) (hf.trans hg.symm)
   simp only [ce,Finset.sum_range_succ',Nat.sub_zero,Nat.cast_zero,mul_zero,add_zero,sub_zero,
     coeff_zero_eq_constantCoeff_apply] at he
   have ht : (∑ i ∈ Finset.range n, (4*(((n-(i+1):ℕ):R)-1)+2*((i+1:ℕ):R))*coeff (i+1) J*coeff (n-(i+1)) f)=
       ∑ i ∈ Finset.range n, (4*(((n-(i+1):ℕ):R)-1)+2*((i+1:ℕ):R))*coeff (i+1) J*coeff (n-(i+1)) g := by
     apply Finset.sum_congr rfl
     intro i hi
     rw [ih _ (by have := Finset.mem_range.mp hi; omega)]
   rw [ht] at he
   have hne : (n:R)-1≠0 := by
     intro hh
     apply hn
     exact Nat.cast_injective (R:=R) (by simpa using sub_eq_zero.mp hh)
   have hprod : ((n:R)-1)^3*(coeff n f-coeff n g)=0 := by
     linear_combination he - ((n:R)-1)*(coeff n f-coeff n g)*hj
   exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (pow_ne_zero _ hne))
end A329105.CuspUniqueness
end
section
namespace A329105.CurveConnection
open LaurentDerivative CurveCoordinates PeriodPullback PeriodOperator CuspUniqueness
open scoped PowerSeries
noncomputable section
abbrev E := LaurentDerivative.eulerDeriv (R:=ℚ)
def dh : Derivation ℤ L L := (-v₀) • E
private lemma dMul (D : Derivation ℤ L L) (x y : L) : D (x*y)=x*D y+y*D x := by
 simpa only [smul_eq_mul] using D.leibniz x y
private lemma Ev : E v₀=v₀ := by
 ext1; funext n
 change (LaurentDerivative.euler v₀).coeff n = v₀.coeff n
 simp only [coeff_euler,v,HahnSeries.coeff_single]
 split_ifs with h
 · subst n; simp
 · simp
private lemma Eh : E h= -h := by
 have hz : h*v₀=1 := inv_mul_cancel₀ v_ne
 rw [E.leibniz_of_mul_eq_one hz,Ev,smul_eq_mul]
 calc
   _ = -(h*(h*v₀)) := by ring
   _ = _ := by rw [hz,mul_one]
@[simp] lemma dh_h : dh h=1 := by
 rw [dh,Derivation.smul_apply,smul_eq_mul,Eh,neg_mul_neg,h,mul_inv_cancel₀ v_ne]
private lemma E_ins (f : S) : E (inL f)=inL (PeriodEquation.euler f) := by
 have he : v₀ * diff (inL f)=E (inL f) := by
   rw [diff,Derivation.smul_apply,smul_eq_mul,←mul_assoc,v_mul_vneg,one_mul]
 rw [←he,diff_ins,PeriodEquation.euler,map_mul,ins_X]
@[simp] lemma dh_eq (f : L) : dh f= -(v₀^2)*diff f := by
 rw [dh,diff,Derivation.smul_apply,Derivation.smul_apply,smul_eq_mul,smul_eq_mul,←mul_assoc]
 have he : (vneg:L)=h := by
   apply mul_right_cancel₀ v_ne
   rw [h,inv_mul_cancel₀ v_ne,mul_comm,v_mul_vneg]
 rw [he,h]
 field_simp [v_ne]
lemma regularization (g J : S) :
   normal dh (v₀^2*inL J) (h^2*inL g)= -v₀*inL (regularNormal J g) := by
 have hD (f : L) : dh f= -v₀*E f := by rw [dh,Derivation.smul_apply,smul_eq_mul]
 have heh : E (h^2)=(-2:L)*h^2 := by rw [pow_two,dMul,Eh]; ring
 have hev : E (v₀^2)=2*v₀^2 := by rw [pow_two,dMul,Ev]; ring
 have vh : v₀*h=1 := mul_inv_cancel₀ v_ne
 have h₁ : dh (h^2*inL g)=h*(2*inL g-E (inL g)) := by
   rw [hD,dMul,heh]
   rw [show -v₀*(h^2*E (inL g)+inL g*(-2*h^2)) = (v₀*h)*(h*(2*inL g-E (inL g))) by ring,vh,one_mul]
 have h₂ : dh (dh (h^2*inL g))=2*inL g-3*E (inL g)+E (E (inL g)) := by
   rw [h₁,hD,dMul,Eh,map_sub,dMul,show E (2:L)=0 from E.map_natCast 2,mul_zero,add_zero]
   rw [show -v₀*(h*(2*E (inL g)-E (E (inL g)))+(2*inL g-E (inL g))*(-h)) =
       (v₀*h)*(2*inL g-3*E (inL g)+E (E (inL g))) by ring,vh,one_mul]
 rw [normal,h₂,hD (2*inL g-3*E (inL g)+E (E (inL g))),h₁,hD (v₀^2*inL J)]
 simp only [regularNormal,regularNormal.euler,map_add,map_sub,map_mul,map_ofNat,
   dMul,hev,show E (2:L)=0 from E.map_natCast 2,show E (3:L)=0 from E.map_natCast 3,
   mul_zero,add_zero,←E_ins]
 unfold h
 field_simp [v_ne]
 ring
def ev (q : S) (hq : PowerSeries.HasSubst q) : S →+* L :=
 inL.comp (PowerSeries.substAlgHom hq).toRingHom
private lemma ev_X (q : S) (hq : PowerSeries.HasSubst q) : ev q hq PowerSeries.X=inL q := by
 change inL ((PowerSeries.substAlgHom hq) PowerSeries.X)=inL q
 rw [PowerSeries.substAlgHom_X]
private lemma ev_apply (q : S) (hq : PowerSeries.HasSubst q) (F : S) :
   ev q hq F=inL (PowerSeries.subst q F) := by
 change inL (PowerSeries.substAlgHom hq F)=_
 rw [PowerSeries.coe_substAlgHom hq]
private lemma ev_chain (q : S) (hq : PowerSeries.HasSubst q) (hd : dh (inL q)≠0) (F : S) :
   rebase dh (inL q) (ev q hq F)=ev q hq (PowerSeries.derivative ℚ F) := by
 rw [rebase_apply,ev_apply,ev_apply,dh_eq,dh_eq,diff_ins,diff_ins,PowerSeries.derivative_subst hq,map_mul]
 have he : -(v₀^2)*inL (PowerSeries.derivative ℚ q)≠0 := by
   simpa only [dh_eq,diff_ins] using hd
 rw [mul_comm (inL _) (inL (PowerSeries.derivative ℚ q)),
   ←mul_assoc (-(v₀^2)),inv_mul_cancel_left₀ he]
lemma branch_solution_for (J₀ F : S) (hF : PeriodEquation.applyOperator F=0)
   (q G quot : S) (hq : PowerSeries.HasSubst q)
   (hd : dh (inL q)≠0) (hqn : inL q≠0) (hR : discriminant (inL q)≠0)
   (h3 : 3*inL q+1≠0) (hG : (inL G)^2=(inL q)^2*discriminant (inL q))
   (hi : inL quot=inL G/diff (inL q))
   (hp : I (inL q)*(dh (inL q))^2+halfSchwarzian dh (dh (inL q))=v₀^2*inL J₀) :
   regularNormal J₀ (-quot*PowerSeries.subst q F)=0 := by
 have hn := normal_of_operator (ev q hq) (rebase dh (inL q)) (ev_chain q hq hd)
   F hF (inL q) (inL G) (ev_X q hq) hqn hR h3 hG
 have he := normal_rebase dh (by norm_num) (inL q) (I (inL q)) (inL G*ev q hq F) hd
 rw [hn,mul_zero,mul_comm ((dh (inL q))^2) (I (inL q)),hp] at he
 have heq : inL G*ev q hq F/dh (inL q)=h^2*inL (-quot*PowerSeries.subst q F) := by
   simp only [ev_apply,
     dh_eq,map_mul,map_neg,hi,h]
   have hdn : diff (inL q)≠0 := by intro hl; apply hd; rw [dh_eq,hl,mul_zero]
   field_simp [v_ne,hdn]
 rw [heq,regularization] at he
 have hp₀ := (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr v_ne)
 exact HahnSeries.ofPowerSeries_injective (Γ:=ℤ) (hp₀.trans (map_zero inL).symm)
end
end A329105.CurveConnection
end
section
namespace A329105.CurveRelation
open LaurentDerivative CurveCoordinates CurveCertificate CurveConnection PeriodOperator PeriodPullback
open PowerSeries
open scoped PowerSeries
noncomputable section
def rad (q : S) : S := (1-q)*(1+4*q)*(1-5*q)
def G (q : S) : S := q*CurveCusp.root (rad q) (1/2:ℚ)
end
end A329105.CurveRelation
end
section
namespace A328786.HeckePeriod
open A329105 LaurentDerivative CurveCoordinates CurveConnection PeriodOperator PeriodPullback
open PowerSeries
noncomputable section
abbrev dot := PowerSeries.derivative ℚ
abbrev gauge := CurveRelation.G
def rad (f : S) : S := CurveRelation.rad f
def J : S :=
 (2700*X^8-2340*X^7+2613*X^6+1386*X^5+311*X^4+112*X^3+15*X^2+2*X+1)*
   (4*(rad X)^2*(3*X+1)^2)⁻¹
lemma J_const : 4*constantCoeff J=1 := by
 simp [J,rad,CurveRelation.rad,constantCoeff_inv,map_ofNat]
private lemma gauge_sq (q : S) (h0 : constantCoeff q=0) :
   (inL (gauge q))^2=(inL q)^2*discriminant (inL q) := by
 have hr : constantCoeff (CurveRelation.rad q)=1 := by simp [CurveRelation.rad,h0]
 change (inL (q*CurveCusp.root (CurveRelation.rad q) (1/2:ℚ)))^2=_
 rw [map_mul,mul_pow,←map_pow inL (CurveCusp.root (CurveRelation.rad q) (1/2:ℚ)) 2,
   CurveCusp.root_sq _ hr _ (by norm_num)]
 simp only [CurveRelation.rad,discriminant,map_mul,map_sub,map_add,map_one,map_ofNat]
private lemma params (q : S) (h0 : constantCoeff q=0) : discriminant (inL q)≠0 ∧ 3*inL q+1≠0 := by
 constructor
 · have hh : inL (rad q)=discriminant (inL q) := by simp [rad,CurveRelation.rad,discriminant,map_ofNat]
   rw [←hh]
   exact inL_ne_const _ (by simp [rad,CurveRelation.rad,h0])
 · have hh : inL (3*q+1)=3*inL q+1 := by simp [map_ofNat]
   rw [←hh]
   exact inL_ne_const _ (by simp [h0])
lemma pot_base : I (inL X)*(dh (inL X))^2+halfSchwarzian dh (dh (inL X))=v₀^2*inL J := by
 have H := params X (constantCoeff_X)
 have hd : dh (inL X)= -(v₀^2) := by rw [dh_eq,ins_X,diff_v,mul_one]
 have hD (q : L) : dh q= -(v₀^2)*diff q := dh_eq q
 have dMul (x y : L) : diff (x*y)=x*diff y+y*diff x := by simpa only [smul_eq_mul] using diff.leibniz x y
 have hs : halfSchwarzian dh (dh (inL X))=0 := by
   rw [hd]
   simp only [halfSchwarzian,hD,map_neg,pow_two,dMul,diff_v,mul_one,map_add]
   field_simp [v_ne]
   ring
 rw [hs,add_zero,hd,neg_sq,J,map_mul,inv_ins]
 · simp only [rad,CurveRelation.rad,discriminant,I,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,ins_X] at H ⊢
   have hh := mul_ne_zero (mul_ne_zero (by norm_num : (4:L)≠0) (pow_ne_zero 2 H.1)) (pow_ne_zero 2 H.2)
   field_simp [v_ne,H.1,H.2,hh]
 · simp [rad,CurveRelation.rad,map_ofNat]
private lemma subst_c (F q : S) (hF : constantCoeff F=1) (hq : constantCoeff q=0) :
   constantCoeff (subst q F)=1 := by
 let r : HasSubst q := HasSubst.of_constantCoeff_zero' hq
 have he : constantCoeff (subst q (F-1))=0 :=
   constantCoeff_subst_eq_zero hq _ (by rw [map_sub,map_one,hF,sub_self])
 rw [subst_sub r,map_sub,←coe_substAlgHom r,map_one,map_one] at he
 rw [←coe_substAlgHom r]
 exact sub_eq_zero.mp he
lemma derivative_power (n : ℕ) (u : S) : dot (X^(n+1)*u) = X^n*(C (n+1:ℚ)*u+X*dot u) := by
 rw [dot.leibniz,dot.leibniz_pow,smul_eq_mul,smul_eq_mul,smul_eq_mul,nsmul_eq_mul,Nat.add_sub_cancel,derivative_X,mul_one,pow_succ]
 rw [map_add, map_natCast, map_one, Nat.cast_succ]
 ring
set_option maxHeartbeats 1500000 in
lemma compare (F : S) (hF : PeriodEquation.applyOperator F=0) (hF₀ : constantCoeff F=1)
   (n : ℕ) (u : S) (hu : constantCoeff u=1)
   (hp : let q : S := X^(n+1)*u
     I (inL q)*(dh (inL q))^2+halfSchwarzian dh (dh (inL q))=v₀^2*inL J) :
   let q : S := X^(n+1)*u
   gauge X * F * dot q = C (n+1:ℚ)*gauge q * subst q F := by
 let q : S := X^(n+1)*u
 let w : S := C (n+1:ℚ)*u+X*dot u
 have hw : constantCoeff w=(n+1:ℚ) := by simp [w,hu]
 have hwn : constantCoeff w≠0 := by rw [hw]; positivity
 have hD : dot q=X^n*w := derivative_power n u
 have h0 : constantCoeff q=0 := by simp [q]
 have hs : HasSubst q := HasSubst.of_constantCoeff_zero' h0
 have ht : HasSubst (X:S) := HasSubst.of_constantCoeff_zero' constantCoeff_X
 have hdn : diff (inL q)≠0 := by
   rw [diff_ins,hD,map_mul,map_pow,ins_X]
   exact mul_ne_zero (pow_ne_zero _ v_ne) (inL_ne_const _ hwn)
 have hd : dh (inL q)≠0 := by rw [dh_eq]; exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ v_ne)) hdn
 have hqn : inL q≠0 := by intro H; exact hdn (by rw [H,map_zero])
 have hdx : dh (inL X)≠0 := by simp [v_ne]
 have hQ : inL (gauge X)=inL (gauge X)/diff (inL X) := by rw [ins_X,diff_v,div_one]
 obtain ⟨hRx,h₃x⟩ := params X constantCoeff_X
 obtain ⟨hRq,h₃q⟩ := params q h0
 let quot : S := X*(u*CurveCusp.root (rad q) (1/2:ℚ)*w⁻¹)
 have hquot : inL quot=inL (gauge q)/diff (inL q) := by
   change inL (X*(u*CurveCusp.root (rad q) (1/2:ℚ)*w⁻¹)) = inL (q*CurveCusp.root (rad q) (1/2:ℚ))/diff (inL q)
   rw [diff_ins,hD]
   simp only [map_mul,map_pow,inv_ins _ hwn,ins_X]
   rw [show inL q=v₀^(n+1)*inL u by simp [q],pow_succ]
   change v₀*(inL u*inL (CurveCusp.root (rad q) (1/2:ℚ))*(inL w)⁻¹) = _
   field_simp [pow_ne_zero n v_ne,inL_ne_const _ hwn]
 let A := -gauge X*subst X F
 let B := -quot*subst q F
 have hA : CuspUniqueness.regularNormal J A=0 :=
   branch_solution_for J F hF X (gauge X) (gauge X) ht hdx (by simpa using v_ne) hRx h₃x
     (gauge_sq X constantCoeff_X) hQ pot_base
 have hB : CuspUniqueness.regularNormal J B=0 :=
   branch_solution_for J F hF q (gauge q) quot hs hd hqn hRq h₃q (gauge_sq q h0) hquot hp
 have hc : CuspUniqueness.regularNormal J (C (n+1:ℚ)*B)=0 := by
   have hl : ∀ s : S, PeriodEquation.euler (C (n+1:ℚ)*s)=C (n+1:ℚ)*PeriodEquation.euler s := by
     intro s
     simp [PeriodEquation.euler,dot.leibniz,smul_eq_mul]
     ring
   have hL : CuspUniqueness.regularNormal J (C (n+1:ℚ)*B)=C (n+1:ℚ)*CuspUniqueness.regularNormal J B := by
     simp only [CuspUniqueness.regularNormal,CuspUniqueness.regularNormal.euler,hl]
     ring
   rw [hL,hB,mul_zero]
 have ha₁ : coeff 1 A= -1 := by
   rw [show A=X*(-CurveCusp.root (rad X) (1/2:ℚ)*subst X F) by
       change -(X*CurveCusp.root (rad X) (1/2:ℚ))*subst X F=_
       ring,
     coeff_succ_X_mul,coeff_zero_eq_constantCoeff_apply]
   simp [hF₀]
 have hb₁ : coeff 1 (C (n+1:ℚ)*B)= -1 := by
   rw [show C (n+1:ℚ)*B=X*(-(C (n+1:ℚ)*u*CurveCusp.root (rad q) (1/2:ℚ)*w⁻¹)*subst q F) by unfold B quot; ring,
     coeff_succ_X_mul,coeff_zero_eq_constantCoeff_apply]
   simp [hw,hu,constantCoeff_inv,subst_c F q hF₀ h0,mul_inv_cancel₀ (show (n+1:ℚ)≠0 by positivity)]
 have hAB := CuspUniqueness.unique J _ _ J_const hA hc (ha₁.trans hb₁.symm)
 have h := congrArg inL hAB
 have hsub : subst (X:S) F=F := PowerSeries.X_subst F
 simp only [A,B,map_mul,map_neg,hsub,hquot] at h
 apply HahnSeries.ofPowerSeries_injective (Γ:=ℤ)
 change inL (gauge X*F*dot q)=inL (C (n+1:ℚ)*gauge q*subst q F)
 simp only [map_mul]
 rw [←diff_ins]
 field_simp [hdn] at h
 exact neg_injective h
end
end A328786.HeckePeriod
end
section
namespace A329073.HeckeData
def terms : List (ℕ × ℕ × ℤ) := [
 (0,0,225),
 (0,1,180),
 (0,2,126),
 (0,3,66),
 (0,4,21),
 (0,5,6),
 (0,6,1),
 (1,0,180),
 (1,1,-564),
 (1,2,-426),
 (1,3,-13),
 (1,4,60),
 (1,5,13),
 (2,0,126),
 (2,1,-426),
 (2,2,-70),
 (2,3,114),
 (2,4,31),
 (3,0,66),
 (3,1,-13),
 (3,2,114),
 (3,3,54),
 (3,5,-1),
 (4,0,21),
 (4,1,60),
 (4,2,31),
 (4,4,-1),
 (5,0,6),
 (5,1,13),
 (5,3,-1),
 (6,0,1)
]
end A329073.HeckeData
end
section
namespace A329073.HeckeData
set_option maxRecDepth 10000 in
lemma newton_data :
   ((terms.filter fun (i,_,_) => i=6)=[(6,0,1)]) ∧
   ((terms.filter fun (_,j,_) => j=6)=[(0,6,1)]) ∧
   terms.all (fun (i,j,_) => decide (i≤ 6 ∧ j≤ 6 ∧ i+3*j≤ 18 ∧ 3*i+j≤ 18))=true ∧
   ((terms.filter fun (i,j,_) => i+3*j=18)=[(0,6,1),(3,5,-1)]) ∧
   ((terms.filter fun (i,j,_) => 3*i+j=18)=[(5,3,-1),(6,0,1)]) := by decide +kernel
end A329073.HeckeData
end
section
namespace A329073.HeckeCusp
open Polynomial
open A329073.HeckeData
noncomputable section
abbrev PS (R : Type*) := PowerSeries R
variable {R : Type*} [CommRing R]
def qterm (e : ℕ×ℕ×ℤ) : (PS R)[X] :=
 monomial e.2.1 (PowerSeries.C (e.2.2:R)*PowerSeries.X^(18-e.1-3*e.2.1))
private def lowTest (e : ℕ×ℕ×ℤ) : Bool := decide (e.2.1<6)
def lower : List (ℕ×ℕ×ℤ) := terms.filter lowTest
def highEq : (PS R)[X] := X^6+(lower.map (qterm (R:=R))).sum
private lemma qterm_degree (e : ℕ×ℕ×ℤ) (he : e ∈ lower) : (qterm (R:=R) e).degree < ((6:ℕ):WithBot ℕ) := by
 have h : e.2.1<6 := of_decide_eq_true (List.mem_filter.mp he).2
 exact (degree_monomial_le _ _).trans_lt (by exact_mod_cast h)
private lemma lower_degree : ((lower.map (qterm (R:=R))).sum).degree < ((6:ℕ):WithBot ℕ) := by
 generalize he : lower=es
 have hs : ∀ e∈es,(qterm (R:=R) e).degree < ((6:ℕ):WithBot ℕ) := by
   intro e hh
   exact qterm_degree e (he.symm ▸ hh)
 clear he
 induction es with
 | nil => rw [List.map_nil,List.sum_nil,degree_zero]
          exact bot_lt_iff_ne_bot.mpr (by decide)
 | cons e es ih =>
   rw [List.map_cons,List.sum_cons]
   exact (degree_add_le _ _).trans_lt (max_lt (hs e (by simp)) (ih fun a ha => hs a (by simp [ha])))
private lemma high_monic [Nontrivial R] : (highEq (R:=R)).Monic := by
 have h := lower_degree (R:=R)
 rw [←degree_X_pow (R:=PS R)] at h
 unfold highEq
 exact Monic.add_of_left (p:=(X:(PS R)[X])^6) (q:=(lower.map (qterm (R:=R))).sum) (monic_X_pow 6) h
private lemma total_bound (e : ℕ×ℕ×ℤ) (he : e ∈ terms) : e.1+3*e.2.1≤ 18 :=
 (of_decide_eq_true (List.all_eq_true.mp newton_data.2.2.1 _ he)).2.2.1
private lemma qterm_map (e : ℕ×ℕ×ℤ) (he : e ∈ terms) :
   (qterm (R:=R) e).map PowerSeries.constantCoeff =
     if e.1+3*e.2.1=18 then monomial e.2.1 (e.2.2:R) else 0 := by
 have hB := total_bound e he
 by_cases h : e.1+3*e.2.1=18
 · have hh : 18-e.1-3*e.2.1=0 := by omega
   simp [qterm,h,hh]
 · have hh : 18-e.1-3*e.2.1≠0 := by omega
   simp [qterm,h,PowerSeries.constantCoeff_X,zero_pow hh]
private lemma map_lower (es : List (ℕ×ℕ×ℤ)) (hs : ∀ e∈es, e∈terms) :
   ((es.map (qterm (R:=R))).sum).map PowerSeries.constantCoeff =
     ((es.filter (fun e => e.1+3*e.2.1=18)).map (fun e => monomial e.2.1 (e.2.2:R))).sum := by
 induction es with
 | nil => simp
 | cons e es ih =>
   have he := hs e (by simp)
   have H := ih fun f hf => hs f (by simp [hf])
   by_cases h : e.1+3*e.2.1=18 <;>
     simp [h,qterm_map e he,H,Polynomial.map_add]
private lemma top_lower : lower.filter (fun (e : ℕ×ℕ×ℤ) => e.1+3*e.2.1=18) = [(3,5,-1)] := by decide +kernel
lemma high_mod : (highEq (R:=R)).map PowerSeries.constantCoeff = X^6-X^5 := by
 unfold highEq
 have h := map_lower (R:=R) lower (fun e he => (List.mem_filter.mp he).1)
 rw [Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,h,top_lower]
 simp [monomial_one_right_eq_X_pow,sub_eq_add_neg]
lemma integral_root : ∃ Z : PS ℤ, (highEq (R:=ℤ)).IsRoot Z ∧ PowerSeries.constantCoeff Z=1 := by
 let I : Ideal (PS ℤ) := Ideal.span {PowerSeries.X}
 have hI : ∀ z : PS ℤ, z ∈ I ↔ PowerSeries.constantCoeff z=0 := by
   intro z
   change z ∈ Ideal.span {PowerSeries.X} ↔ _
   rw [Ideal.mem_span_singleton,PowerSeries.X_dvd_iff]
 have he (f : (PS ℤ)[X]) : PowerSeries.constantCoeff (f.eval 1) = (f.map PowerSeries.constantCoeff).eval 1 := by
   rw [Polynomial.eval_map]
   exact (eval₂_at_one (p:=f) PowerSeries.constantCoeff).symm
 have h₀ : (highEq (R:=ℤ)).eval 1 ∈ I := by rw [hI,he,high_mod]; simp
 have hd : PowerSeries.constantCoeff ((highEq (R:=ℤ)).derivative.eval 1)=1 := by
   rw [he,←derivative_map,high_mod,derivative_sub,derivative_X_pow,derivative_X_pow]
   norm_num
 have hu : IsUnit (Ideal.Quotient.mk I ((highEq (R:=ℤ)).derivative.eval 1)) := by
   have H : ((highEq (R:=ℤ)).derivative.eval 1)-1 ∈ I := by rw [hI,map_sub,map_one,hd,sub_self]
   have h := Ideal.Quotient.eq.mpr H
   rw [h,map_one]
   exact isUnit_one
 obtain ⟨Z,hZ,h1⟩ := HenselianRing.is_henselian (I:=I) _ high_monic 1 h₀ hu
 rw [hI,map_sub,map_one,sub_eq_zero] at h1
 exact ⟨Z,hZ,h1⟩
private lemma complementary : terms.filter (fun e => !lowTest e) = [(0,6,1)] := by decide +kernel
lemma sum_partition {S T : Type*} [AddCommMonoid T] (f : S → T) (r : S → Bool) (ts : List S)
   (t : S) (h : ts.filter (fun e => !r e)=[t]) : (ts.map f).sum=( (ts.filter r).map f).sum+f t := by
 have p := List.filter_append_perm r ts
 rw [h] at p
 simpa only [List.map_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.sum_append,add_zero] using
   (p.map f).sum_eq.symm
lemma high_eq_sum : highEq (R:=R) = (terms.map (qterm (R:=R))).sum := by
 have H := sum_partition (qterm (R:=R)) lowTest terms (0,6,1) complementary
 have he : qterm (R:=R) (0,6,1)=(X:(PS R)[X])^6 := by
   simp [qterm,monomial_one_right_eq_X_pow]
 have h₂ : (lower.map (qterm (R:=R))).sum+qterm (R:=R) (0,6,1) = (terms.map (qterm (R:=R))).sum := by
   unfold lower
   exact H.symm
 calc
   _ = (lower.map (qterm (R:=R))).sum+(X:(PS R)[X])^6 := add_comm _ _
   _ = (lower.map (qterm (R:=R))).sum+qterm (0,6,1) := congrArg (fun u => (lower.map (qterm (R:=R))).sum+u) he.symm
   _ = _ := h₂
lemma high_map {S : Type*} [CommRing S] (f : R →+* S) :
   (highEq (R:=R)).map (PowerSeries.map f)=highEq (R:=S) := by
 rw [high_eq_sum,high_eq_sum]
 generalize terms=ts
 induction ts with
 | nil => simp
 | cons e ts ih =>
   simp [qterm,Polynomial.map_add,map_mul,map_pow,PowerSeries.map_C,PowerSeries.map_X,ih]
end
end A329073.HeckeCusp
end
section
namespace A329073.HeckeJet
open Polynomial A329073.HeckeData A329073.HeckeCusp
open PowerSeries (coeff)
noncomputable section
lemma deriv_const {R : Type*} [CommRing R] (v : PS R) (hv : PowerSeries.constantCoeff v=1) :
   PowerSeries.constantCoeff ((highEq (R:=R)).derivative.eval v)=1 := by
 rw [←eval₂_at_apply, hv, ←eval_map,←derivative_map,high_mod,derivative_sub,derivative_X_pow,derivative_X_pow]
 norm_num
end
end A329073.HeckeJet
end
section
namespace A328786.ParamPacked
open A329105
open PackedLaurent (Form)
open PackedLaurent.Form (denotation mass)
open AddMonoidAlgebra A329105.CartierResidue
open SparseLaurent (Exp)
variable (weight : Exp →+ ℤ)
def lowest : Form → ℤ
 | .atom e _ => weight e
 | .add x y => min (lowest x) (lowest y)
 | .mul x y => lowest x + lowest y
def pack {S : Type*} [Ring S] (t : S) : Form → S
 | .atom _ n => n
 | .add x y =>
   let l := min (lowest weight x) (lowest weight y)
   t^((lowest weight x-l).toNat)*pack t x + t^((lowest weight y-l).toNat)*pack t y
 | .mul x y => pack t x*pack t y
def pack2 (bits : ℕ) : Form → ℤ
 | .atom _ n => n
 | .add x y =>
   let l := min (lowest weight x) (lowest weight y)
   (pack2 bits x <<< (bits*(lowest weight x-l).toNat)) +
     (pack2 bits y <<< (bits*(lowest weight y-l).toNat))
 | .mul x y => pack2 bits x*pack2 bits y
def pack2WithLowest (bits : ℕ) : Form → ℤ × ℤ
 | .atom e n => (weight e,n)
 | .add x y =>
   let (a,A) := pack2WithLowest bits x
   let (b,B) := pack2WithLowest bits y
   let l := min a b
   (l,(A <<< (bits*(a-l).toNat))+(B <<< (bits*(b-l).toNat)))
 | .mul x y =>
   let (a,A) := pack2WithLowest bits x
   let (b,B) := pack2WithLowest bits y
   (a+b,A*B)
lemma pack2WithLowest_correct (bits : ℕ) (f : Form) : pack2WithLowest weight bits f=(lowest weight f,pack2 weight bits f) := by
 induction f with
 | atom e n => rfl
 | add x y hx hy => simp only [pack2WithLowest,hx,hy,lowest,pack2]
 | mul x y hx hy => simp only [pack2WithLowest,hx,hy,lowest,pack2]
lemma pack2_eq (bits : ℕ) (x : Form) : pack2 weight bits x = pack weight ((2 : ℤ)^bits) x := by
 induction x with
 | atom e n => rfl
 | add x y hx hy =>
   simp only [pack2,pack,Int.shiftLeft_eq',Int.natCast_pow,hx,hy,pow_mul]
   ring
 | mul x y hx hy => simp only [pack2,pack,hx,hy]
noncomputable def majorant (t : Polynomial ℕ) : Form → Polynomial ℕ
 | .atom _ n => Polynomial.C n.natAbs
 | .add x y =>
   let l := min (lowest weight x) (lowest weight y)
   t^((lowest weight x-l).toNat)*majorant t x + t^((lowest weight y-l).toNat)*majorant t y
 | .mul x y => majorant t x*majorant t y
lemma eval_pack (B : ℤ) (x : Form) : (pack weight (Polynomial.X : Polynomial ℤ) x).eval B = pack weight B x := by
 induction x <;> simp [pack, *]
lemma eval_majorant (x : Form) : (majorant weight Polynomial.X x).eval 1 = mass x := by
 induction x <;> simp [majorant,mass, *]
private def Dominated (p : Polynomial ℤ) (q : Polynomial ℕ) :=
 ∀ n, (p.coeff n).natAbs ≤ q.coeff n
private lemma Dominated.add {p p' : Polynomial ℤ} {q q' : Polynomial ℕ}
   (h : Dominated p q) (h' : Dominated p' q') : Dominated (p+p') (q+q') := by
 intro n
 rw [Polynomial.coeff_add,Polynomial.coeff_add]
 exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (h n) (h' n))
private lemma abs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
   (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | @insert a s ha ih =>
   simp only [Finset.sum_insert ha]
   exact (Int.natAbs_add_le ..).trans (Nat.add_le_add_left ih _)
private lemma Dominated.mul {p p' : Polynomial ℤ} {q q' : Polynomial ℕ}
   (h : Dominated p q) (h' : Dominated p' q') : Dominated (p*p') (q*q') := by
 intro n
 rw [Polynomial.coeff_mul,Polynomial.coeff_mul]
 apply (abs_sum_le _ _).trans
 apply Finset.sum_le_sum
 intro i _
 rw [Int.natAbs_mul]
 exact Nat.mul_le_mul (h i.1) (h' i.2)
private lemma Dominated.shift {p : Polynomial ℤ} {q : Polynomial ℕ} (h : Dominated p q) (a : ℕ) :
   Dominated (Polynomial.X^a*p) (Polynomial.X^a*q) := by
 intro n
 rw [Polynomial.coeff_X_pow_mul',Polynomial.coeff_X_pow_mul']
 split_ifs with h₀
 · exact h _
 · simp
private lemma pack_dominated (x : Form) : Dominated (pack weight Polynomial.X x) (majorant weight Polynomial.X x) := by
 induction x with
 | atom e c =>
   intro n
   simp only [pack,majorant,← Polynomial.C_eq_intCast c,Polynomial.coeff_C]
   split_ifs <;> simp
 | add x y hx hy => exact (hx.shift _).add (hy.shift _)
 | mul x y hx hy => exact hx.mul hy
lemma pack_coeff_le (x : Form) (n : ℕ) : ((pack weight (Polynomial.X : Polynomial ℤ) x).coeff n).natAbs ≤ mass x := by
 apply (pack_dominated weight x n).trans
 rw [← eval_majorant weight x]
 by_cases hn : n ≤ (majorant weight Polynomial.X x).natDegree
 · simp only [Polynomial.eval_eq_sum_range, one_pow, mul_one]
   exact Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_range_succ_iff.mpr hn)
 · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
   exact Nat.zero_le _
private lemma polynomial_zero_of_eval (B : ℤ) (hB : B≠0) (p : Polynomial ℤ)
   (h : p.eval B=0) (hb : ∀ n, (p.coeff n).natAbs < B.natAbs) : p=0 := by
 ext n
 rw [Polynomial.coeff_zero]
 induction n generalizing p with
 | zero =>
   have he := congrArg (Polynomial.eval B) p.X_mul_divX_add
   simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,h] at he
   have hd : B ∣ p.coeff 0 := ⟨-p.divX.eval B,by linear_combination he⟩
   by_contra hn
   exact (not_le_of_gt (hb 0)) (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr hd))
 | succ n ih =>
   have he := congrArg (Polynomial.eval B) p.X_mul_divX_add
   simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,h] at he
   have hd : B ∣ p.coeff 0 := ⟨-p.divX.eval B,by linear_combination he⟩
   have h₀ : p.coeff 0=0 := by
     by_contra hn
     exact (not_le_of_gt (hb 0)) (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr hd))
   rw [h₀,add_zero] at he
   rw [← Polynomial.coeff_divX]
   exact ih p.divX ((mul_eq_zero.mp he).resolve_left hB) (by intro j; rw [Polynomial.coeff_divX]; exact hb _)
lemma pack_correct (x : Form) :
   LaurentPolynomial.T (lowest weight x) * Polynomial.toLaurent (pack weight Polynomial.X x) =
     mapDomainRingHom ℤ weight (denotation x) := by
 induction x with
 | atom e c =>
   simp only [lowest,pack,denotation,← Polynomial.C_eq_intCast c,Polynomial.toLaurent_C]
   change (single (weight e) 1 : Laurent ℤ) * single 0 c = mapDomain weight (single e c : Laurent Exp)
   simp [mapDomain_single]
 | add x y hx hy =>
   let m := min (lowest weight x) (lowest weight y)
   have hm₁ : m+(((lowest weight x-m).toNat : ℕ):ℤ)=lowest weight x := by dsimp [m]; omega
   have hm₂ : m+(((lowest weight y-m).toNat : ℕ):ℤ)=lowest weight y := by dsimp [m]; omega
   simp only [lowest,pack,denotation,map_add,map_mul,Polynomial.toLaurent_X_pow,mul_add]
   change LaurentPolynomial.T m * (LaurentPolynomial.T ((lowest weight x-m).toNat : ℕ) * _) +
     LaurentPolynomial.T m * (LaurentPolynomial.T ((lowest weight y-m).toNat : ℕ) * _) = _
   rw [← mul_assoc,← LaurentPolynomial.T_add,hm₁,hx,← mul_assoc,← LaurentPolynomial.T_add,hm₂,hy]
 | mul x y hx hy =>
   simp only [lowest,pack,denotation,map_mul,LaurentPolynomial.T_add,← hx,← hy]
   ring
lemma zero_of_pack_zero (B : ℤ) (hB : B≠0) (x : Form) (box : Set Exp)
   (hi : Set.InjOn weight box) (hx : ↑(denotation x).coeff.support ⊆ box)
   (hm : mass x < B.natAbs) (h : pack weight B x=0) : denotation x=0 := by
 have hp : pack weight Polynomial.X x=0 := polynomial_zero_of_eval B hB _ (by rwa [eval_pack])
   (fun n => (pack_coeff_le weight x n).trans_lt hm)
 have he := pack_correct weight x
 rw [hp,map_zero,mul_zero] at he
 have hz : (Finsupp.mapDomain weight (denotation x).coeff) = Finsupp.mapDomain weight (0 : (Exp →₀ ℤ)) := by
   have h := congrArg (fun P : Laurent ℤ => P.coeff) he.symm
   change Finsupp.mapDomain weight (denotation x).coeff = 0 at h
   rwa [Finsupp.mapDomain_zero]
 exact AddMonoidAlgebra.coeff_injective (Finsupp.mapDomain_injOn box hi hx (by simp) hz)
end A328786.ParamPacked
end
section
namespace A329073.SchwarzCertificate
open A329105
open PackedLaurent (Form)
open PackedLaurent.Form (denotation mass sum mul add sub scale pow constant logDiff boundCoord zExp)
open A328786.ParamPacked
open CartierResidue AddMonoidAlgebra
open SparseLaurent (Exp)
noncomputable section
abbrev X : Form := .atom (1,0,0,0) 1
abbrev Y : Form := .atom (0,1,0,0) 1
def phi : Form := sum (HeckeData.terms.map fun (i,j,c) => .atom (i,j,0,0) c)
def dx (f : Form) := mul (.atom (-1,0,0,0) 1) (logDiff SparseLaurent.xExp f)
def dy (f : Form) := mul (.atom (0,-1,0,0) 1) (logDiff SparseLaurent.yExp f)
def a := dy phi
def b := scale (-1) (dx phi)
def d (f : Form) := add (mul a (dx f)) (mul b (dy f))
def normalNum (z : Form) : Form :=
 [1,2,15,112,311,1386,2613,-2340,2700].foldl (fun u c => add (mul u z) (constant c)) (constant 0)
def normalDen (z : Form) : Form :=
 pow (mul (mul (mul (mul z (sub z (constant 1))) (add z (constant 3))) (add z (constant 4))) (sub z (constant 5))) 2
def cleared : Form :=
 let A := pow a 2
 let B := pow b 2
 let C := sub (mul (mul (normalNum X) A) (normalDen Y)) (mul (mul (normalNum Y) B) (normalDen X))
 let S := mul (sub (scale 2 (mul (d (d a)) a)) (scale 3 (pow (d a) 2))) B
 let T := mul (sub (scale 2 (mul (d (d b)) b)) (scale 3 (pow (d b) 2))) A
 add (mul C (mul A B)) (mul (sub S T) (mul (normalDen X) (normalDen Y)))
def encode : Exp →+ ℤ where
 toFun e := e.1+257*e.2.1
 map_zero' := rfl
 map_add' e f := by
   rcases e with ⟨a,b,c,d⟩
   rcases f with ⟨u,v,w,s⟩
   change (a+u)+257*(b+v)=(a+257*b)+(u+257*v)
   ring
abbrev bits : ℕ := 128
abbrev B : ℤ := 2^bits
def certWord : ℤ := (pack2WithLowest encode bits cleared).2 / (pack2WithLowest encode bits phi).2
def digitAt (e : ℤ) : Exp := (((e+128)%257)-128,(e+128)/257,0,0)
def takeDigits : ℕ → ℤ → ℤ → Form
 | 0,v,e => Form.atom (digitAt e) v
 | n+1,v,e =>
   if v=0 then Form.atom (digitAt e) 0 else
     let len : ℕ := 2^n
     let places := bits*len
     let radix := (1:ℤ) <<< places
     let lo := v % radix
     let lo' := if lo < radix/2 then lo else lo-radix
     let hi := (v / radix) + (if lo=lo' then 0 else 1)
     add (takeDigits n lo' e) (takeDigits n hi (e+len))
def quotient : Form := takeDigits 14 certWord (lowest encode cleared-lowest encode phi)
def residual : Form := sub cleared (mul phi quotient)
def box2 : Set Exp := {e | e.1.natAbs≤ 128 ∧ e.2.2.1=0 ∧ e.2.2.2=0}
private lemma encode_inj : Set.InjOn encode box2 := by
 rintro ⟨i,j,k,l⟩ hi ⟨a,b,c,d⟩ hj hj'
 change i+257*j=a+257*b at hj'
 have he := hj'
 change i.natAbs≤ 128 ∧ k=0 ∧ l=0 at hi
 change a.natAbs≤ 128 ∧ c=0 ∧ d=0 at hj
 have h : i=a := by
   have H : i-a=257*(b-j) := by linarith
   omega
 have h' : j=b := by omega
 rw [h,h',hi.2.1,hi.2.2,hj.2.1,hj.2.2]
private def lastWeight : Exp →+ ℤ where
 toFun e := e.2.2.2
 map_zero' := rfl
 map_add' _ _ := rfl
private def nzBound (w : Exp →+ ℤ) : Form → ℕ
 | .atom e n => if n=0 then 0 else (w e).natAbs
 | .add a b => max (nzBound w a) (nzBound w b)
 | .mul a b => nzBound w a+nzBound w b
private lemma bound_coord (w : Exp →+ ℤ) (f : Form) (e : Exp)
   (he : e ∈ (denotation f).coeff.support) : (w e).natAbs≤ nzBound w f := by
 classical
 induction f generalizing e with
 | atom a n =>
   have he' : e=a := Finset.mem_singleton.mp (Finsupp.support_single_subset he)
   subst e
   have hn : n≠0 := by
     intro hn
     subst n
     simp [denotation] at he
   simp [nzBound,hn]
 | add a b ha hb =>
   change e ∈ ((denotation a).coeff+(denotation b).coeff).support at he
   change _≤ max (nzBound w a) (nzBound w b)
   rcases Finset.mem_union.mp (Finsupp.support_add he) with h|h
   · exact (ha _ h).trans (le_max_left ..)
   · exact (hb _ h).trans (le_max_right ..)
 | mul a b ha hb =>
   obtain ⟨s,hs,t,ht,rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset (denotation a) (denotation b) he)
   change _≤ nzBound w a+nzBound w b
   rw [map_add]
   exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (ha _ hs) (hb _ ht))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma bounds : nzBound SparseLaurent.xExp residual≤ 128 ∧
   nzBound zExp residual=0 ∧ nzBound lastWeight residual=0 := by decide +kernel
private lemma boxed : ↑(denotation residual).coeff.support ⊆ box2 := by
 intro e he
 have h₁ := (bound_coord SparseLaurent.xExp residual e he).trans bounds.1
 have h₂ := bound_coord zExp residual e he
 have h₃ := bound_coord lastWeight residual e he
 rw [bounds.2.1] at h₂
 rw [bounds.2.2] at h₃
 exact ⟨h₁,Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero h₂),Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero h₃)⟩
private lemma digitAt_weight (e : ℤ) : encode (digitAt e)=e := by
 change (e+128)%257-128+257*((e+128)/257)=e
 have h := Int.emod_add_mul_ediv (e+128) 257
 linarith
private lemma digits_lowest (n : ℕ) (v e : ℤ) : lowest encode (takeDigits n v e)=e := by
 induction n generalizing v e with
 | zero => exact digitAt_weight e
 | succ n ih =>
   by_cases h : v=0
   · simp [takeDigits,h,lowest,digitAt_weight]
   · simp only [takeDigits,h,if_false,lowest,ih]
     have hn : 0 ≤ ((2^n : ℕ):ℤ) := Int.natCast_nonneg _
     omega
private lemma pack_digits (n : ℕ) (v e : ℤ) : pack encode B (takeDigits n v e)=v := by
 induction n generalizing v e with
 | zero => rfl
 | succ n ih =>
   by_cases hz : v=0
   · simp [takeDigits,hz,pack]
   · let len : ℕ := 2^n
     let radix := (1:ℤ) <<< (bits*len)
     let lo := v % radix
     let lo' := if lo < radix/2 then lo else lo-radix
     let hi := (v / radix)+(if lo=lo' then 0 else 1)
     have he : pack encode B (takeDigits (n+1) v e)=lo'+radix*hi := by
       simp only [takeDigits,hz,if_false,pack,digits_lowest]
       have hn : 0 ≤ ((2^n : ℕ):ℤ) := Int.natCast_nonneg _
       rw [show min e (e+((2^n:ℕ):ℤ))=e by omega]
       rw [show (e+((2^n:ℕ):ℤ)-e).toNat=(2^n:ℕ) by rw [add_sub_cancel_left,Int.toNat_natCast]]
       simp only [sub_self,Int.toNat_zero,pow_zero,one_mul,ih]
       have hr : B^len=radix := by simp [radix,Int.shiftLeft_eq',pow_mul]
       rw [hr]
     rw [he]
     have h := Int.emod_add_mul_ediv v radix
     change lo+radix*(v/radix)=v at h
     by_cases hl : lo < radix/2
     · have hk : lo'=lo := if_pos hl
       simpa [hi,hk] using h
     · have hk : lo'=lo-radix := if_neg hl
       have hr : radix≠0 := by simp [radix,Int.shiftLeft_eq']
       have he : lo≠lo-radix := by omega
       simp only [hi,hk,if_neg he,mul_add,mul_one]
       linarith
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma hMass : mass residual < B.natAbs := by decide +kernel
private def numerical : Bool :=
 ((pack2WithLowest encode bits cleared).2 % (pack2WithLowest encode bits phi).2 == 0) &&
 (lowest encode phi + (lowest encode cleared-lowest encode phi) == lowest encode cleared)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma hNumeric : numerical=true := by rfl
private lemma pack_sub (x y : Form) (h : lowest encode x=lowest encode y) :
   pack encode B (sub x y)=pack encode B x-pack encode B y := by
 simp only [sub,scale,constant,pack,lowest,map_zero,zero_add,←h,min_self,sub_self,Int.toNat_zero,
   pow_zero,one_mul,Int.cast_id,neg_one_mul,sub_eq_add_neg]
private lemma packed : pack encode B residual=0 := by
 have H := hNumeric
 simp only [numerical,Bool.and_eq_true,beq_iff_eq,pack2WithLowest_correct,pack2_eq] at H
 have hL : lowest encode (mul phi quotient)=lowest encode cleared := by
   change lowest encode phi + lowest encode (takeDigits 14 certWord (lowest encode cleared-lowest encode phi))=_
   rw [digits_lowest]
   exact H.2
 rw [residual,pack_sub _ _ hL.symm]
 change pack encode B cleared - pack encode B phi*pack encode B quotient=0
 rw [quotient,pack_digits]
 change pack encode B cleared - pack encode B phi*certWord=0
 have hw : certWord = pack encode B cleared / pack encode B phi := by
   simp only [certWord,pack2WithLowest_correct,pack2_eq]
 rw [hw]
 have he := Int.emod_add_mul_ediv (pack encode B cleared) (pack encode B phi)
 change pack encode B cleared % pack encode B phi + pack encode B phi *(pack encode B cleared/pack encode B phi) = _ at he
 rw [H.1,zero_add] at he
 exact sub_eq_zero.mpr he.symm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma exact_quotient : denotation cleared=denotation phi*denotation quotient := by
 have hR : denotation residual=0 := A328786.ParamPacked.zero_of_pack_zero encode B (pow_ne_zero bits (by decide : (2:ℤ)≠0))
   residual box2 encode_inj boxed hMass packed
 have hneg : (single (0:Exp) (-1):Laurent Exp)= -1 := by
   change (AddMonoidAlgebra.singleZeroRingHom : ℤ →+* Laurent Exp) (-1)=_
   rw [map_neg,map_one]
 change denotation cleared+single (0:Exp) (-1)*(denotation phi*denotation quotient)=0 at hR
 rw [hneg,neg_one_mul,←sub_eq_add_neg,sub_eq_zero] at hR
 exact hR
end
end A329073.SchwarzCertificate
end
section
namespace A329073.SchwarzEvaluation
open A329105 CartierResidue AddMonoidAlgebra SchwarzCertificate PeriodPullback
open PackedLaurent (Form)
open PackedLaurent.Form (denotation sum mul add sub scale pow constant logDiff)
open SparseLaurent (Exp)
noncomputable section
variable {K : Type*} [Field K]
variable (x y : K) (hx : x≠0) (hy : y≠0)
private def mono : Multiplicative Exp →* K where
 toFun e := x^((Multiplicative.toAdd e).1) * y^((Multiplicative.toAdd e).2.1)
 map_one' := by change x^(0:ℤ)*y^(0:ℤ)=1; simp
 map_mul' e f := by
   change x^((e.toAdd).1+(f.toAdd).1)*y^((e.toAdd).2.1+(f.toAdd).2.1)=_
   rw [zpow_add₀ hx,zpow_add₀ hy]
   change _ = (x^(e.toAdd.1)*y^(e.toAdd.2.1))*(x^(f.toAdd.1)*y^(f.toAdd.2.1))
   ring
def evRing : Laurent Exp →+* K :=
 liftNCRingHom (Int.castRingHom K) (mono x y hx hy) (fun _ _ => Commute.all ..)
def ev (f : Form) : K := evRing x y hx hy (denotation f)
@[simp] lemma ev_atom (e : Exp) (c : ℤ) : (ev x y hx hy) (.atom e c)=(c:K)*x^e.1*y^e.2.1 := by
 change (evRing x y hx hy) (single e c)=_
 rw [evRing,liftNCRingHom_single]
 change (c:K)*(x^e.1*y^e.2.1)=_
 ring
@[simp] lemma ev_X : (ev x y hx hy) SchwarzCertificate.X=x := by simp
@[simp] lemma ev_Y : (ev x y hx hy) SchwarzCertificate.Y=y := by simp
@[simp] lemma ev_constant (c : ℤ) : (ev x y hx hy) (constant c)=(c:K) := by simp [constant]
@[simp] lemma ev_add (a b : Form) : (ev x y hx hy) (add a b)=(ev x y hx hy) a+(ev x y hx hy) b := map_add (evRing x y hx hy) ..
@[simp] lemma ev_mul (a b : Form) : (ev x y hx hy) (mul a b)=(ev x y hx hy) a*(ev x y hx hy) b := map_mul (evRing x y hx hy) ..
@[simp] lemma ev_scale (c : ℤ) (f : Form) : (ev x y hx hy) (scale c f)=(c:K)*(ev x y hx hy) f := by simp [scale]
@[simp] lemma ev_sub (a b : Form) : (ev x y hx hy) (sub a b)=(ev x y hx hy) a-(ev x y hx hy) b := by simp [sub,sub_eq_add_neg]
@[simp] lemma ev_pow (f : Form) (n : ℕ) : (ev x y hx hy) (pow f n)=((ev x y hx hy) f)^n := by
 induction n with
 | zero => simp [pow]
 | succ n ih => simp only [pow,ev_mul,ih,pow_succ']
@[simp] lemma ev_sum (l : List Form) : (ev x y hx hy) (sum l)=(l.map (ev x y hx hy)).sum := by
 induction l with
 | nil => simp [sum]
 | cons a l ih => change (ev x y hx hy) (add a (sum l))=_; rw [ev_add,ih,List.map_cons,List.sum_cons]
variable [Algebra ℤ K]
private lemma dMul (D : Derivation ℤ K K) (r s : K) : D (r*s)=r*D s+s*D r := by
 simpa only [smul_eq_mul] using D.leibniz r s
private lemma D_zpow (D : Derivation ℤ K K) (t : K) (m : ℤ) : D (t^m)=(m:K)*t^(m-1)*D t := by
 rw [D.leibniz_zpow,smul_eq_mul,zsmul_eq_mul,mul_assoc]
lemma ev_chain (D : Derivation ℤ K K) (f : Form) :
   D ((ev x y hx hy) f)=D x*(ev x y hx hy) (dx f)+D y*(ev x y hx hy) (dy f) := by
 induction f with
 | atom e c =>
   rcases e with ⟨i,j,k,l⟩
   have ex : x^(i-1)=x^(-1:ℤ)*x^i := by rw [←zpow_add₀ hx]; congr 1; omega
   have ey : y^(j-1)=y^(-1:ℤ)*y^j := by rw [←zpow_add₀ hy]; congr 1; omega
   simp only [dx,dy,logDiff,ev_mul,ev_atom,SparseLaurent.xExp,SparseLaurent.yExp,
     AddMonoidHom.coe_mk,ZeroHom.coe_mk,Int.cast_mul,Int.cast_one,zpow_zero,mul_one,one_mul,
     dMul,D.map_intCast,D_zpow,ex,ey,mul_zero,add_zero]
   ring
 | add a b ha hb => simp only [dx,dy,logDiff,ev_mul,ev_add,map_add] at ha hb ⊢; rw [ha,hb]; ring
 | mul a b ha hb => simp only [dx,dy,logDiff,ev_mul,ev_add,dMul] at ha hb ⊢; rw [ha,hb]; ring
lemma ev_tangent (D : Derivation ℤ K K) (hX : D x=(ev x y hx hy) a) (hY : D y=(ev x y hx hy) b) (f : Form) :
   (ev x y hx hy) (d f)=D ((ev x y hx hy) f) := by rw [ev_chain _ _ _ _ D f,hX,hY]; simp [d]
private lemma normal_den_eval (z : Form) : (ev x y hx hy) (normalDen z)=
   ((ev x y hx hy) z*((ev x y hx hy) z-1)*((ev x y hx hy) z+3)*((ev x y hx hy) z+4)*((ev x y hx hy) z-5))^2 := by simp [normalDen]
private lemma normal_num_eval (z : Form) : (ev x y hx hy) (normalNum z)=
   ((ev x y hx hy) z)^8+2*((ev x y hx hy) z)^7+15*((ev x y hx hy) z)^6+112*((ev x y hx hy) z)^5+311*((ev x y hx hy) z)^4+1386*((ev x y hx hy) z)^3+2613*((ev x y hx hy) z)^2-2340*((ev x y hx hy) z)+2700 := by
 simp only [normalNum,List.foldl_cons,List.foldl_nil,ev_add,ev_mul,ev_constant, Int.cast_ofNat,Int.cast_neg,Int.cast_zero]
 ring
def pot (D : Derivation ℤ K K) (t : K) : K :=
 PeriodOperator.I (1/t)*(D (1/t))^2+halfSchwarzian D (D (1/t))
variable [CharZero K]
private lemma reciprocal (D : Derivation ℤ K K) (f : K) (hf : f≠0) (hg : D f≠0) :
   halfSchwarzian D (D (1/f))=halfSchwarzian D (D f) := by
 have h2 : (2:K)≠0 := by norm_num
 have dDiv (a b : K) : D (a/b)=(b*D a-a*D b)/b^2 := by
   rw [D.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,div_eq_mul_inv,inv_pow,mul_comm]
 have dp (a : K) (n : ℕ) : D (a^n) = (n:K)*a^(n-1)*D a := by
   rw [D.leibniz_pow,nsmul_eq_mul,smul_eq_mul,mul_assoc]
 have h1 : D (1/f)= -D f/f^2 := by rw [dDiv,D.map_one_eq_zero,mul_zero,one_mul,zero_sub]
 rw [h1]
 have h2d : D (2:K)=0 := D.map_natCast 2
 simp only [halfSchwarzian,dDiv,dp,dMul,map_neg,map_sub,Nat.cast_ofNat,Nat.reduceSub,pow_one,h2d,mul_zero]
 field_simp [hf,hg,h2]
 ring
private lemma pot_eval (D : Derivation ℤ K K) (z : Form) (hz : (ev x y hx hy) z≠0) (hd : D ((ev x y hx hy) z)≠0)
   (hden : (ev x y hx hy) (normalDen z)≠0) : pot D ((ev x y hx hy) z)=
   (ev x y hx hy) (normalNum z)*(D ((ev x y hx hy) z))^2/(4*(ev x y hx hy) (normalDen z))+halfSchwarzian D (D ((ev x y hx hy) z)) := by
 rw [pot,reciprocal D _ hz hd,add_left_inj,normal_num_eval,normal_den_eval] at *
 generalize he : (ev x y hx hy) z=t at *
 have h1 : t-1≠0 := by intro h0; simp [h0] at hden
 have h3 : t+3≠0 := by intro h0; simp [h0] at hden
 have h4 : t+4≠0 := by intro h0; simp [h0] at hden
 have h5 : t-5≠0 := by intro h0; simp [h0] at hden
 have d : D (1/t)= -D t/t^2 := by
   rw [D.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,D.map_one_eq_zero,mul_zero,one_mul,zero_sub,inv_pow,div_eq_mul_inv,mul_comm]
 change PeriodOperator.I (1/t)*(D (1/t))^2=_
 rw [d]
 unfold PeriodOperator.I PeriodOperator.discriminant
 have g1 : 1-1/t=(t-1)/t := by field_simp
 have g3 : 3*(1/t)+1=(t+3)/t := by field_simp; ring
 have g4 : 1+4*(1/t)=(t+4)/t := by field_simp
 have g5 : 1-5*(1/t)=(t-5)/t := by field_simp
 rw [g1,g3,g4,g5]
 field_simp [hz,h1,h3,h4,h5]
 ring
lemma tangent_potential (D : Derivation ℤ K K) (hphi : (ev x y hx hy) phi=0)
   (hX : D x=(ev x y hx hy) a) (hY : D y=(ev x y hx hy) b) (ha : (ev x y hx hy) a≠0) (hb : (ev x y hx hy) b≠0)
   (hnx : (ev x y hx hy) (normalDen SchwarzCertificate.X)≠0) (hny : (ev x y hx hy) (normalDen SchwarzCertificate.Y)≠0) :
   pot D x=pot D y := by
 have Q := congrArg (evRing x y hx hy) exact_quotient
 change (ev x y hx hy) cleared=(evRing x y hx hy) (denotation phi*denotation quotient) at Q
 rw [map_mul,show (evRing x y hx hy) (denotation phi)=0 from hphi,zero_mul] at Q
 have Ha : D ((ev x y hx hy) a)=(ev x y hx hy) (d a) := (ev_tangent _ _ _ _ D hX hY a).symm
 have Hb : D ((ev x y hx hy) b)=(ev x y hx hy) (d b) := (ev_tangent _ _ _ _ D hX hY b).symm
 have Haa : D (D ((ev x y hx hy) a))=(ev x y hx hy) (d (d a)) := by rw [Ha,←ev_tangent _ _ _ _ D hX hY]
 have Hbb : D (D ((ev x y hx hy) b))=(ev x y hx hy) (d (d b)) := by rw [Hb,←ev_tangent _ _ _ _ D hX hY]
 simp only [cleared,ev_add,ev_sub,ev_mul,ev_pow,ev_scale,Int.cast_ofNat] at Q
 have hp := pot_eval x y hx hy D SchwarzCertificate.X (by simpa using hx) (by simpa [hX] using ha) hnx
 have hp' := pot_eval x y hx hy D SchwarzCertificate.Y (by simpa using hy) (by simpa [hY] using hb) hny
 rw [ev_X,hX,halfSchwarzian,Haa,Ha] at hp
 rw [ev_Y,hY,halfSchwarzian,Hbb,Hb] at hp'
 rw [hp,hp']
 field_simp [ha,hb,hnx,hny]
 linear_combination 4*Q
private lemma schwarzian_scale (D : Derivation ℤ K K) (c u : K) (hc : c≠0) (hu : u≠0) :
   halfSchwarzian (c • D) (c*u)=c^2*halfSchwarzian D u+c*D (D c)/2-(D c)^2/4 := by
 have h2 : (2:K)≠0 := by norm_num
 have h4 : (4:K)≠0 := by norm_num
 simp only [halfSchwarzian,Derivation.smul_apply,smul_eq_mul,dMul,map_add]
 field_simp [hc,hu,h2,h4]
 ring
private lemma pot_scale (D : Derivation ℤ K K) (c t : K) (hc : c≠0) (ht : D (1/t)≠0) :
   pot (c • D) t = c^2*pot D t+c*D (D c)/2-(D c)^2/4 := by
 unfold pot
 have h : (c • D) (1/t)=c*D (1/t) := rfl
 rw [h,schwarzian_scale D c (D (1/t)) hc ht]
 ring
lemma base_potential (D : Derivation ℤ K K) (hphi : (ev x y hx hy) phi=0)
   (hX : D x=1) (ha : (ev x y hx hy) a≠0) (hdY : D y≠0)
   (hnx : (ev x y hx hy) (normalDen SchwarzCertificate.X)≠0) (hny : (ev x y hx hy) (normalDen SchwarzCertificate.Y)≠0) :
   pot D x=pot D y := by
 let c := (ev x y hx hy) a
 let E : Derivation ℤ K K := c • D
 have dh := ev_chain x y hx hy D phi
 rw [hphi,map_zero,hX,one_mul] at dh
 have hb : (ev x y hx hy) b=c*D y := by
   change (ev x y hx hy) (scale (-1) (dx phi))=_
   rw [ev_scale,Int.cast_neg,Int.cast_one]
   change -1*(ev x y hx hy) (dx phi)=(ev x y hx hy) (dy phi)*D y
   change 0=(ev x y hx hy) (dx phi)+D y*(ev x y hx hy) (dy phi) at dh
   linear_combination dh
 have hEX : E x=(ev x y hx hy) a := by rw [show E x=c*D x from rfl,hX,mul_one]
 have hEY : E y=(ev x y hx hy) b := hb.symm
 have ht := tangent_potential x y hx hy E hphi hEX hEY ha (hb.symm ▸ mul_ne_zero ha hdY) hnx hny
 have dInv (t : K) (ht : t≠0) (hd : D t≠0) : D (1/t)≠0 := by
   rw [one_div,D.leibniz_inv,smul_eq_mul]
   exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero ht))) hd
 have hxD := dInv x hx (hX ▸ one_ne_zero)
 have hyD := dInv y hy hdY
 have ht' : pot (c • D) x=pot (c • D) y := ht
 rw [pot_scale D c x ha hxD,pot_scale D c y ha hyD,sub_left_inj,add_left_inj] at ht'
 exact mul_left_cancel₀ (pow_ne_zero 2 ha) ht'
end
end A329073.SchwarzEvaluation
end
section
namespace A329073.HeckeIdentity
open A329105 LaurentDerivative CurveCoordinates CurveConnection
open SchwarzCertificate SchwarzEvaluation
open PackedLaurent (Form)
open PackedLaurent.Form (sum logDiff)
open A329073.HeckeCusp A329073.HeckeData
noncomputable section
abbrev Zpos (z : S) := (CurveCoordinates.h)^3*inL z
private lemma Zpos_ne (z : S) (hz : PowerSeries.constantCoeff z=1) : Zpos z≠0 :=
 mul_ne_zero (pow_ne_zero _ h_ne) (inL_ne_const _ (by rw [hz]; norm_num))
private def atom (e : ℕ×ℕ×ℤ) : Form := .atom (e.1,e.2.1,0,0) e.2.2
private lemma term_eq (z : S) (hz : PowerSeries.constantCoeff z=1) (e : ℕ×ℕ×ℤ)
   (he : e ∈ terms) :
   v₀^18*ev h (Zpos z) h_ne (Zpos_ne _ hz) (atom e)=inL ((qterm (R:=ℚ) e).eval z) := by
 rcases e with ⟨i,j,a⟩
 have hd := (of_decide_eq_true (List.all_eq_true.mp newton_data.2.2.1 _ he)).2.2.1
 change i+3*j≤ 18 at hd
 have hsum : (18-i-3*j)+i+3*j=18 := by omega
 rw [atom,ev_atom]
 simp only [qterm,Polynomial.eval_monomial,map_mul,map_pow,ins_X,zpow_natCast,
   Zpos,h,inv_pow,mul_pow,←pow_mul]
 have hcoe : inL (PowerSeries.C (a:ℚ))=(a:L) := by
   exact (congrArg inL (map_intCast (PowerSeries.C : ℚ →+* S) a)).trans (map_intCast inL a)
 have hpow : v₀^18=v₀^(18-i-3*j)*v₀^i*v₀^(3*j) := by rw [←pow_add,←pow_add,hsum]
 rw [hcoe,hpow]
 field_simp [v_ne]
private lemma scale_sum {α R S} [CommRing R] [CommRing S] (l : List α) (f : α → R) (g : α → S)
   (M : R →+* S) (c : S) (hf : ∀ a∈l, c*g a=M (f a)) :
   c*(l.map g).sum=M ((l.map f).sum) := by
 induction l with
 | nil => simp
 | cons a l ih =>
   simp only [List.map_cons,List.sum_cons,mul_add,map_add]
   rw [hf a (by simp),ih (fun a ha => hf a (by simp [ha]))]
private lemma phi_vanish (z : S) (hz : PowerSeries.constantCoeff z=1) (hZ : (highEq (R:=ℚ)).IsRoot z) :
   ev h (Zpos z) h_ne (Zpos_ne _ hz) phi=0 := by
 let E := ev h (Zpos z) h_ne (Zpos_ne _ hz)
 have hh := scale_sum terms (fun e => ((qterm (R:=ℚ) e).eval z)) (fun e => E (atom e))
   inL (v₀^18) (fun e he => term_eq z hz e he)
 have H (l : List (ℕ×ℕ×ℤ)) : ((l.map fun e => (qterm (R:=ℚ) e).eval z).sum)=
     ((l.map (qterm (R:=ℚ))).sum).eval z := by
   induction l with
   | nil => simp
   | cons a l ih => simp only [List.map_cons,List.sum_cons,Polynomial.eval_add,ih]
 rw [H,←high_eq_sum,hZ,map_zero] at hh
 have hp : E phi= (terms.map fun e => E (atom e)).sum := by
   simp only [E,phi,ev_sum,List.map_map]
   rfl
 rw [←hp] at hh
 exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ v_ne)
private lemma dy_add (f g : Form) (z : S) (hz : PowerSeries.constantCoeff z=1) :
   ev h (Zpos z) h_ne (Zpos_ne _ hz) (dy (PackedLaurent.Form.add f g))=
     ev h (Zpos z) h_ne (Zpos_ne _ hz) (dy f)+ev h (Zpos z) h_ne (Zpos_ne _ hz) (dy g) := by
 simp [dy,logDiff,mul_add]
private lemma dy_list (l : List (ℕ×ℕ×ℤ)) (z : S) (hz : PowerSeries.constantCoeff z=1) :
   ev h (Zpos z) h_ne (Zpos_ne _ hz) (dy (sum (l.map atom)))=
     (l.map fun e => ev h (Zpos z) h_ne (Zpos_ne _ hz) (dy (atom e))).sum := by
 induction l with
 | nil => simp [sum,dy,logDiff,PackedLaurent.Form.constant]
 | cons a l ih =>
   change ev h (Zpos z) h_ne (Zpos_ne _ hz) (dy (PackedLaurent.Form.add (atom a) (sum (l.map atom)))) = _
   rw [dy_add _ _ _ hz,ih,List.map_cons,List.sum_cons]
private lemma term_dy (z : S) (hz : PowerSeries.constantCoeff z=1) (e : ℕ×ℕ×ℤ)
   (he : e ∈ terms) :
   v₀^15*ev h (Zpos z) h_ne (Zpos_ne _ hz) (dy (atom e))=inL (((qterm (R:=ℚ) e).derivative).eval z) := by
 rcases e with ⟨i,j,a⟩
 have hd := (of_decide_eq_true (List.all_eq_true.mp newton_data.2.2.1 _ he)).2.2.1
 change i+3*j≤ 18 at hd
 have hh : Zpos z≠0 := Zpos_ne _ hz
 have hcoe : inL (PowerSeries.C (a:ℚ))=(a:L) := by
   exact (congrArg inL (map_intCast (PowerSeries.C : ℚ →+* S) a)).trans (map_intCast inL a)
 by_cases hj : j=0
 · subst j
   have H : (qterm (R:=ℚ) (i,0,a)).derivative=0 := by
     rw [qterm,Polynomial.derivative_monomial]
     simp
   rw [H,Polynomial.eval_zero,map_zero]
   simp [dy,atom,logDiff,SparseLaurent.yExp]
 · have hh' : (j:ℤ)+(-1)=((j-1:ℕ):ℤ) := by omega
   have hsum : (18-i-3*j)+i+3*(j-1)=15 := by omega
   simp only [qterm,Polynomial.derivative_monomial,Polynomial.eval_monomial,map_mul,map_pow,ins_X,
     dy,atom,logDiff,ev_mul,ev_atom,SparseLaurent.yExp,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
     Int.cast_one,Int.cast_mul,Int.cast_natCast,zpow_zero,zpow_neg_one,zpow_natCast,one_mul,mul_one,map_natCast]
   rw [hcoe]
   have he : (Zpos z)⁻¹*(Zpos z)^j=(Zpos z)^(j-1) := by
     rw [←zpow_neg_one,←zpow_natCast,←zpow_add₀ hh,show (-1:ℤ)+j=((j-1:ℕ):ℤ) by omega,zpow_natCast]
   have hL : (Zpos z)⁻¹ * ((j:L)*(a:L)*h^i*(Zpos z)^j) =
       (j:L)*(a:L)*h^i*((Zpos z)⁻¹*(Zpos z)^j) := by ring
   rw [hL,he]
   simp only [Zpos,h,inv_pow,mul_pow,←pow_mul]
   have hpow : v₀^15=v₀^(18-i-3*j)*v₀^i*v₀^(3*(j-1)) := by rw [←pow_add,←pow_add,hsum]
   rw [hpow]
   field_simp [v_ne]
private lemma a_nonzero (z : S) (hz : PowerSeries.constantCoeff z=1) :
   ev h (Zpos z) h_ne (Zpos_ne _ hz) SchwarzCertificate.a≠0 := by
 let E := ev h (Zpos z) h_ne (Zpos_ne _ hz)
 have hh := scale_sum terms (fun e => ((qterm (R:=ℚ) e).derivative.eval z)) (fun e => E (dy (atom e)))
   inL (v₀^15) (fun e he => term_dy z hz e he)
 have H (l : List (ℕ×ℕ×ℤ)) : ((l.map fun e => (qterm (R:=ℚ) e).derivative.eval z).sum)=
     ((l.map (qterm (R:=ℚ))).sum).derivative.eval z := by
   induction l with
   | nil => simp
   | cons a l ih => simp only [List.map_cons,List.sum_cons,Polynomial.derivative_add,Polynomial.eval_add,ih]
 rw [H,←high_eq_sum] at hh
 have hp : E SchwarzCertificate.a= (terms.map fun e => E (dy (atom e))).sum := dy_list terms z hz
 rw [←hp] at hh
 apply right_ne_zero_of_mul
 exact hh.symm ▸ inL_ne_const _ (by
   have hh := HeckeJet.deriv_const z hz
   rw [hh]; norm_num)
private lemma den_ne (x y : L) (hx : x≠0) (hy : y≠0) (q : S) (hq : PowerSeries.constantCoeff q=0)
   (t : L) (ht : t≠0) (hyq : t * inL q=1) (zm : Form) (hV : ev x y hx hy zm=t) :
   ev x y hx hy (normalDen zm)≠0 := by
 have h (c : ℤ) : t-(c:L)≠0 := by
   intro H
   have H' := sub_eq_zero.mp H
   have hC : (c:L)*inL q=1 := H' ▸ hyq
   have hI : inL ((c:S)*q)=inL 1 := by rw [map_mul,map_intCast,map_one,hC]
   have he := HahnSeries.ofPowerSeries_injective (Γ:=ℤ) hI
   have hc := congrArg PowerSeries.constantCoeff he
   simp [hq] at hc
 change ev x y hx hy (normalDen zm)≠0
 simp only [normalDen,ev_pow,ev_mul,ev_sub,ev_add,ev_constant,hV,Int.cast_ofNat,Int.cast_one]
 have t3 : t+3≠0 := by simpa only [Int.cast_neg,Int.cast_ofNat,sub_neg_eq_add] using h (-3)
 have t4 : t+4≠0 := by simpa only [Int.cast_neg,Int.cast_ofNat,sub_neg_eq_add] using h (-4)
 exact pow_ne_zero _ (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ht (by simpa using h 1)) t3) t4)
   (by simpa using h 5))
private lemma q_inverse (z : S) (hz : PowerSeries.constantCoeff z=1) :
   Zpos z * inL ((PowerSeries.X:S)^3*z⁻¹)=1 := by
 have hz0 : PowerSeries.constantCoeff z≠0 := by rw [hz]; norm_num
 rw [Zpos,map_mul,map_pow,ins_X,inv_ins _ hz0,h]
 have hz1 := inL_ne_const _ hz0
 field_simp [v_ne,hz1]
private lemma q_deriv_nonzero (z : S) (hz : PowerSeries.constantCoeff z=1) :
   dh (Zpos z)≠0 := by
 let q : S := PowerSeries.X^3*z⁻¹
 have Hr := q_inverse z hz
 have q_inv : inL q=(Zpos z)⁻¹ := by
   apply mul_left_cancel₀ (Zpos_ne _ hz)
   rw [mul_inv_cancel₀ (Zpos_ne _ hz)]
   exact Hr
 have qd : dh (inL q)≠0 := by
   have ht : PowerSeries.derivative ℚ q=PowerSeries.X^2*(PowerSeries.C 3*z⁻¹+PowerSeries.X*PowerSeries.derivative ℚ z⁻¹) :=
     by simpa only [q, Nat.reduceAdd, Nat.cast_ofNat, show (2:ℚ)+1=3 by norm_num] using
       A328786.HeckePeriod.derivative_power 2 z⁻¹
   rw [dh_eq,diff_ins,ht,map_mul,map_pow,ins_X]
   have h₀ : PowerSeries.constantCoeff (PowerSeries.C 3*z⁻¹+PowerSeries.X*PowerSeries.derivative ℚ z⁻¹)≠0 := by
     simp [PowerSeries.constantCoeff_inv,hz]
   exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ v_ne))
     (mul_ne_zero (pow_ne_zero _ v_ne) (inL_ne_const _ h₀))
 intro hh
 apply qd
 rw [q_inv,dh.leibniz_inv,hh,smul_zero]
set_option maxHeartbeats 1500000 in
lemma high_potential (z : S) (hz : PowerSeries.constantCoeff z=1) (hZ : (highEq (R:=ℚ)).IsRoot z) :
   let q : S := PowerSeries.X^3*z⁻¹
   PeriodOperator.I (inL q)*(dh (inL q))^2+PeriodPullback.halfSchwarzian dh (dh (inL q))=v₀^2*inL A328786.HeckePeriod.J := by
 let q : S := PowerSeries.X^3*z⁻¹
 let y := Zpos z
 have yn : y≠0 := Zpos_ne _ hz
 have q₀ : PowerSeries.constantCoeff q=0 := by simp [q]
 have q_inv : 1/y=inL q := by
   apply mul_left_cancel₀ yn
   rw [one_div,mul_inv_cancel₀ yn]
   exact (q_inverse z hz).symm
 have ht := base_potential h y h_ne yn dh (phi_vanish z hz hZ) dh_h (a_nonzero z hz) (q_deriv_nonzero z hz)
   (den_ne h y h_ne yn PowerSeries.X PowerSeries.constantCoeff_X h h_ne (by
     rw [ins_X,h,inv_mul_cancel₀ v_ne]) SchwarzCertificate.X (ev_X ..))
   (den_ne h y h_ne yn q q₀ y yn (q_inverse z hz) SchwarzCertificate.Y (ev_Y ..))
 have h1 : 1/h=inL PowerSeries.X := by rw [one_div,h,inv_inv,ins_X]
 rw [pot,pot,h1,q_inv] at ht
 exact ht.symm.trans A328786.HeckePeriod.pot_base
lemma period_identity (F : S) (hF : PeriodEquation.applyOperator F=0) (hF₀ : PowerSeries.constantCoeff F=1)
   (z : S) (hz : PowerSeries.constantCoeff z=1) (hZ : (highEq (R:=ℚ)).IsRoot z) :
   let q : S := PowerSeries.X^3*z⁻¹
   A328786.HeckePeriod.gauge PowerSeries.X * F * PowerSeries.derivative ℚ q =
     PowerSeries.C 3 * A328786.HeckePeriod.gauge q * PowerSeries.subst q F := by
 simpa only [Nat.reduceAdd,Nat.cast_ofNat,show (2:ℚ)+1=3 by norm_num] using
   A328786.HeckePeriod.compare F hF hF₀ 2 z⁻¹ (by simp [PowerSeries.constantCoeff_inv,hz]) (high_potential z hz hZ)
end
end A329073.HeckeIdentity
end
section
namespace A329105.PFCertificate
open SparseLaurent (Exp paramExp xExp yExp)
open PackedLaurent (Form)
open PackedLaurent.Form
def parameter : Form := atom (0,0,0,1) 1
def derivParam (x : Form) : Form := mul (atom (0,0,0,-1) 1) (logDiff paramExp x)
abbrev Lxyz := ℤ × ℤ × ℤ
abbrev Witness := ℕ × Lxyz × Bool × List ℤ
set_option maxHeartbeats 0 in
def witnesses : List Witness := [
 (1,(0,1,0),true,[1656,-1524,-2054,689,1374,517,-226,-309,-110,-13]),
 (1,(0,1,1),true,[432,-648,-324,586,178,-164,-64,2,2]),
 (2,(0,1,0),true,[111888,-150120,-191412,188110,223148,-56765,-154248,-37354,43810,27174,464,-3560,-1042,-93]),
 (2,(0,1,1),true,[33696,-74880,-16944,91976,21190,-44758,-28053,3223,11468,4224,-509,-553,-80]),
 (2,(0,1,2),true,[0,-3888,4536,4860,-4302,-3360,942,1068,174,-24,-6]),
 (2,(0,2,0),true,[10944,-20568,-10772,28674,6969,-12987,-4872,342,921,921,378,50]),
 (2,(0,2,1),true,[5472,-16800,4112,19808,-4474,-10918,-748,2420,974,146,8]),
 (2,(0,2,2),true,[0,-1296,1944,972,-1758,-534,492,192,-6,-6]),
 (2,(1,0,0),false,[271296,-257472,-515232,334912,462924,-120676,-215400,-10652,43864,11156,-2760,-1668,-276,-16]),
 (2,(1,1,0),false,[177120,-184608,-313944,244492,269824,-102285,-122830,6553,25236,3269,-2102,-669,-56]),
 (2,(1,1,0),true,[-10800,25560,-3300,-32834,15012,20299,-9484,-8403,1822,2021,204,-83,-14]),
 (2,(1,1,1),false,[109440,-120000,-187904,165232,153944,-76664,-67048,11112,13256,24,-1208,-184]),
 (2,(1,1,1),true,[0,11520,-15648,-16352,22032,11504,-10994,-4890,1964,940,-42,-34]),
 (2,(1,2,0),false,[5184,-6048,-6480,5736,4480,-1256,-1424,-232,32,8]),
 (2,(1,2,0),true,[-4176,4920,4492,-3386,-3434,-137,1201,604,-8,-65,-11]),
 (2,(1,2,1),false,[2592,-3024,-3240,2868,2240,-628,-712,-116,16,4]),
 (3,(0,1,0),true,[-1026432,-2906496,2847744,8448912,-416360,-9334160,-3835804,4106873,3519323,-207102,-1096465,-284979,118497,68995,3377,-4658,-1176,-89]),
 (3,(0,1,1),true,[-1589760,-1088640,4211712,3949216,-3056896,-4998008,-506720,2417318,1363730,-226696,-437994,-94456,38710,18664,682,-758,-104]),
 (3,(0,1,2),true,[-556416,244800,1182720,-9248,-1031448,-410220,321740,300492,36972,-53992,-26544,-1620,2068,636,60]),
 (3,(0,1,3),true,[-41472,38016,74304,-42432,-63296,9320,25732,4432,-3268,-1304,-68,32,4]),
 (3,(0,2,0),true,[-1067904,-193536,2535840,1521120,-2028616,-2221072,152126,1103870,466474,-96310,-144178,-40226,5174,5790,1340,108]),
 (3,(0,2,1),true,[-1022976,123264,2457024,585984,-2163936,-1315240,581580,809700,160000,-139380,-79296,-5156,6384,1884,164]),
 (3,(0,2,2),true,[-289152,211008,566528,-187936,-500824,-40684,196412,84460,-15940,-20956,-4364,900,492,56]),
 (3,(0,2,3),true,[-20736,24192,31104,-28992,-24400,10760,10176,-328,-1552,-264,32,8]),
 (3,(0,3,0),true,[-252288,179712,512064,-196688,-440984,22568,165248,30495,-15982,-3163,108,-727,-326,-37]),
 (3,(0,3,1),true,[-220032,194880,408896,-235648,-337848,66100,127792,12918,-12986,-3056,-612,-346,-58]),
 (3,(0,3,2),true,[-51840,60480,77760,-72480,-61000,26900,25440,-820,-3880,-660,80,20]),
 (3,(0,3,3),true,[-3456,5184,3456,-5984,-2072,2484,868,-344,-144,4,4]),
 (3,(1,0,0),false,[3960576,-7959168,-5800896,16411776,5522576,-15195496,-5304836,7515820,3667296,-1728224,-1358264,18568,212128,48968,-6052,-4116,-624,-32]),
 (3,(1,1,0),false,[2488320,-5294592,-3103488,10941696,2066432,-10157728,-1865584,5194368,1503824,-1384384,-630496,126848,112160,10080,-5808,-1536,-112]),
 (3,(1,1,0),true,[145152,-62208,-606528,144192,1097616,-96720,-1028636,-71828,524700,121704,-132240,-53568,9936,7848,780,-172,-28]),
 (3,(1,1,1),false,[1437696,-3241728,-1469952,6770560,246016,-6261808,-59232,3251536,310144,-947552,-203840,130720,45696,-4464,-3424,-368]),
 (3,(1,1,1),true,[82944,-34560,-366336,114240,677056,-161104,-623376,73996,315856,7744,-84752,-13544,9520,2544,-160,-68]),
 (3,(1,1,2),true,[0,0,9216,-21504,256,27392,-6976,-15040,3248,4304,-352,-544,-16,16]),
 (3,(1,2,0),false,[58752,-136512,-14112,171232,34312,-120484,-75990,50424,56640,-5424,-18348,-3288,1928,788,82]),
 (3,(2,1,0),true,[0,34560,-62208,-39744,97856,28688,-63504,-19644,18876,8100,-1668,-1236,-108,28,4]),
 (3,(2,1,1),true,[0,27648,-55296,-20736,82432,6464,-52096,-5296,16160,3248,-1984,-592,32,16]),
 (3,(2,1,2),true,[0,4608,-10752,128,13696,-3488,-7520,1624,2152,-176,-272,-8,8])
]
def lambda : Form := mul (mul parameter (pow (sub parameter (constant 4)) 2)) (sub parameter (constant 1))
def family : Form :=
 sub (mul (mul (sum [atom (1,0,0,0) 1,atom (-1,0,0,0) 1,parameter,constant (-3)])
   (sum [atom (0,1,0,0) 1,parameter,atom (0,-1,0,1) 1]))
   (sum [atom (0,0,1,0) 1,parameter,atom (0,0,-1,1) 1])) lambda
def thetaNumerator : ℕ → Form
 | 0 => scale (-1) lambda
 | k+1 =>
   let b := thetaNumerator k
   mul (sub (constant 4) parameter)
     (sub (mul (derivParam b) family) (scale (k+1 : ℤ) (mul b (derivParam family))))
def thetaTarget : Form := sum <| (List.ofFn fun j : Fin 7 => (List.ofFn fun k : Fin 4 =>
 let r := PeriodEquation.operator j k
 if r=0 then constant 0 else scale r (mul (mul (thetaNumerator k) (pow family (3-k.val)))
   (pow (sub parameter (constant 4)) (6-j.val))))).flatten
def sg (b : Bool) : ℤ := if b then -1 else 1
def flip (x y z : Bool) : Exp →+ Exp where
 toFun e := (sg x*e.1,sg y*e.2.1,sg z*e.2.2.1,
   e.2.2.2+(if y then e.2.1 else 0)+(if z then e.2.2.1 else 0))
 map_zero' := by simp
 map_add' e f := by
   rcases e with ⟨a,b,c,d⟩
   rcases f with ⟨e,f,g,h⟩
   cases y <;> cases z <;> simp [sg, Prod.ext_iff,mul_add] <;> ring
def swapYZ : Exp →+ Exp where
 toFun e := (e.1,e.2.2.1,e.2.1,e.2.2.2)
 map_zero' := rfl
 map_add' _ _ := rfl
def signs : List (Bool × Bool × Bool) :=
 [false,true].flatMap fun x => [false,true].flatMap fun y => [false,true].map fun z => (x,y,z)
def symSum (p : Form) : Form :=
 let r := sum (signs.map fun (x,y,z) => subst (flip x y z) p)
 add r (subst swapYZ r)
def equivariant (e : Lxyz) (i : Bool) : Form :=
 sum <| signs.map fun (x,y,z) => atom (flip x y z (e.1,e.2.1,e.2.2,0)) (sg (if i then y else x))
def column (k : ℕ) (e : Lxyz) (i : Bool) : Form :=
 let p := equivariant e i
 let deriv := logDiff (if i then yExp else xExp)
 let b := sub (mul (deriv p) family) (scale k (mul p (deriv family)))
 let v := if i || e.2.1 != e.2.2 then add b (subst swapYZ b) else b
 mul v (pow family (3-k))
def polynomialAt (p : Form) (cs : List ℤ) : Form :=
 cs.foldr (fun a s => add (constant a) (mul p s)) (constant 0)
def leftSide : Form := mul parameter (symSum thetaTarget)
def rightSide : Form := scale 2 (sum <| witnesses.map fun (k,e,i,cs) =>
 mul (polynomialAt (sub parameter (constant 3)) cs) (column k e i))
def difference : Form := sub leftSide rightSide
def bits : ℕ := 62
def checkOK : Bool := pack2 bits difference == 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma radius_bound : radius difference ≤ 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma mass_bound : mass difference < ((2 : ℤ)^bits).natAbs := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma check : checkOK = true := by rfl
lemma identity : denotation leftSide = denotation rightSide := by
 have h : pack2 bits difference = 0 := eq_of_beq check
 rw [pack2_eq] at h
 have hz := zero_of_pack_zero _ (pow_ne_zero _ (by norm_num)) difference radius_bound mass_bound h
 have hr : (AddMonoidAlgebra.single 0 (-1) : A329105.CartierResidue.Laurent Exp) = -1 := by
   rw [AddMonoidAlgebra.single_neg]
   rfl
 change denotation leftSide + AddMonoidAlgebra.single 0 (-1) * denotation rightSide = 0 at hz
 rw [hr,neg_one_mul,← sub_eq_add_neg] at hz
 exact sub_eq_zero.mp hz
end A329105.PFCertificate
end
section
namespace A329105.CuspSeries
open AddMonoidAlgebra CartierResidue
open PackedLaurent (Form)
open PackedLaurent.Form PFCertificate
open SparseLaurent (Exp)
open scoped PowerSeries
abbrev Coeff := Laurent XYZ
abbrev Series := LaurentSeries Coeff
noncomputable def ins : Coeff⟦X⟧ →+* Series := HahnSeries.ofPowerSeries ℤ Coeff
noncomputable def logAdd (w : XYZ →+ ℤ) : Coeff →+ Coeff where
 toFun := logPoly w
 map_zero' := by ext; simp
 map_add' := logPoly_add w
lemma log_one (w : XYZ →+ ℤ) : logPoly w (1:Coeff)=0 := by
 change logPoly w (single 0 1)=0
 rw [logPoly_single,map_zero,zero_mul,single_zero]
private noncomputable def logSeriesAdd (w : XYZ →+ ℤ) : Series →+ Series where
 toFun s := s.map (logAdd w)
 map_zero' := by ext1; funext n; simp only [HahnSeries.map_coeff,HahnSeries.coeff_zero,map_zero]
 map_add' s t := by ext1; funext n; simp only [HahnSeries.map_coeff,HahnSeries.coeff_add,map_add]
noncomputable def logTorus (w : XYZ →+ ℤ) : Derivation ℤ Series Series where
 toFun := logSeriesAdd w
 map_add' := map_add (logSeriesAdd w)
 map_smul' c s := by
   change logSeriesAdd w ((algebraMap ℤ Series c)*s) = c • logSeriesAdd w s
   rw [eq_intCast (algebraMap ℤ Series) c,← zsmul_eq_mul,map_zsmul]
 map_one_eq_zero' := by
   ext1; funext n
   change ((1:Series).map (logAdd w)).coeff n = _
   simp only [HahnSeries.map_coeff,HahnSeries.coeff_zero,HahnSeries.coeff_one]
   split_ifs with h
   · exact log_one w
   · exact map_zero (logAdd w)
 leibniz' s t := by
   change (s*t).map (logAdd w) = s*t.map (logAdd w)+t*s.map (logAdd w)
   rw [mul_comm t]
   ext1; funext n
   simp only [HahnSeries.map_coeff,HahnSeries.coeff_add',Pi.add_apply]
   rw [HahnSeries.coeff_mul,HahnSeries.coeff_mul_right' t.isPWO_support,
     HahnSeries.coeff_mul_left' s.isPWO_support]
   · simp only [HahnSeries.map_coeff,map_sum,← Finset.sum_add_distrib]
     apply Finset.sum_congr rfl
     intro ij _
     exact (logPoly_mul w _ _).trans (add_comm _ _)
   all_goals exact Function.support_comp_subset (map_zero (logAdd w)) _
@[simp] lemma coeff_logTorus (w : XYZ →+ ℤ) (s : Series) (n : ℤ) :
   (logTorus w s).coeff n = logPoly w (s.coeff n) := rfl
noncomputable abbrev euler := LaurentDerivative.euler (R:=Coeff)
noncomputable abbrev eulerDeriv : Derivation ℤ Series Series := LaurentDerivative.eulerDeriv
@[simp] lemma coeff_euler (s : Series) (n : ℤ) : (euler s).coeff n = n • s.coeff n :=
 LaurentDerivative.coeff_euler s n
noncomputable def ctCoeff : Coeff →+ ℤ where
 toFun f := f.coeff 0
 map_zero' := rfl
 map_add' _ _ := rfl
noncomputable def ct : Series →+ LaurentSeries ℤ where
 toFun s := s.map ctCoeff
 map_zero' := by ext; rfl
 map_add' _ _ := by ext; rfl
@[simp] lemma coeff_ct (s : Series) (n : ℤ) : (ct s).coeff n = (s.coeff n).coeff 0 := rfl
@[simp] lemma ct_logTorus (w : XYZ →+ ℤ) (s : Series) : ct (logTorus w s)=0 := by
 ext1; funext n
 simp
noncomputable def t : Seriesˣ where
 val := HahnSeries.single 1 1
 inv := HahnSeries.single (-1) 1
 val_inv := by simp [HahnSeries.single_mul_single]
 inv_val := by simp [HahnSeries.single_mul_single]
@[simp] lemma ins_X : ins PowerSeries.X = (t:Series) := HahnSeries.ofPowerSeries_X ..
noncomputable def cPlus : Coeff⟦X⟧ := 1+4*PowerSeries.X
noncomputable def cMinus : Coeff⟦X⟧ := 1+3*PowerSeries.X
private lemma unit_cPlus : IsUnit cPlus := by
 rw [PowerSeries.isUnit_iff_constantCoeff]
 simp [cPlus]
private lemma unit_cMinus : IsUnit cMinus := by
 rw [PowerSeries.isUnit_iff_constantCoeff]
 simp [cMinus]
noncomputable def cUnit : Seriesˣ := t⁻¹ * Units.map ins.toMonoidHom unit_cPlus.unit
@[simp] lemma val_cUnit : (cUnit:Series) = (↑t⁻¹:Series)*ins cPlus := by
 simp [cUnit,IsUnit.unit_spec]
private noncomputable def monomial : Multiplicative Exp →* Series where
 toFun e :=
   let x := Multiplicative.toAdd e
   HahnSeries.C (single (x.1,x.2.1,x.2.2.1) (1:ℤ)) * (↑(cUnit^x.2.2.2):Series)
 map_one' := by simp; rfl
 map_mul' e f := by
   change HahnSeries.C (single _ (1:ℤ)) * (↑(cUnit^((Multiplicative.toAdd e).2.2.2+(Multiplicative.toAdd f).2.2.2)):Series) = _
   rw [zpow_add,Units.val_mul]
   rw [show (single ((Multiplicative.toAdd (e*f)).1,(Multiplicative.toAdd (e*f)).2.1,(Multiplicative.toAdd (e*f)).2.2.1) (1:ℤ) : Coeff) =
     single ((Multiplicative.toAdd e).1,(Multiplicative.toAdd e).2.1,(Multiplicative.toAdd e).2.2.1) 1 *
     single ((Multiplicative.toAdd f).1,(Multiplicative.toAdd f).2.1,(Multiplicative.toAdd f).2.2.1) 1 by simp [single_mul_single]]
   rw [map_mul]
   change _ = (HahnSeries.C (single _ (1:ℤ)) * (↑(cUnit^((Multiplicative.toAdd e).2.2.2)):Series)) *
     (HahnSeries.C (single _ (1:ℤ)) * (↑(cUnit^((Multiplicative.toAdd f).2.2.2)):Series))
   ring
noncomputable def specialize : Laurent Exp →+* Series :=
 liftNCRingHom (Int.castRingHom Series) monomial (fun _ _ => Commute.all _ _)
noncomputable def value (f : Form) := specialize (denotation f)
@[simp] lemma atom_value (e : Exp) (n : ℤ) : value (atom e n) =
   (n:Series)* (HahnSeries.C (single (e.1,e.2.1,e.2.2.1) (1:ℤ)) * (↑(cUnit^e.2.2.2):Series)) := by
 simp [value,specialize,denotation,liftNCRingHom_single,monomial]
@[simp] lemma value_add (f g : Form) : value (Form.add f g) = value f+value g := map_add ..
@[simp] lemma value_mul (f g : Form) : value (Form.mul f g) = value f*value g := map_mul ..
private lemma origin_one : (single ((0,0,0):XYZ) (1:ℤ):Coeff)=1 := rfl
@[simp] lemma value_constant (n : ℤ) : value (constant n) = (n:Series) := by
 rw [constant,atom_value]
 simp [origin_one]
@[simp] lemma value_scale (n : ℤ) (f : Form) : value (scale n f) = (n:Series)*value f := by
 simp [scale]
@[simp] lemma value_sub (f g : Form) : value (PackedLaurent.Form.sub f g) = value f-value g := by
 simp only [PackedLaurent.Form.sub,value_add,value_scale,Int.cast_neg,Int.cast_one,sub_eq_add_neg]
 ring
@[simp] lemma value_pow (f : Form) (k : ℕ) : value (PackedLaurent.Form.pow f k) = value f^k := by
 induction k with
 | zero => simp [PackedLaurent.Form.pow]
 | succ k ih => simp [PackedLaurent.Form.pow,ih,pow_succ']
@[simp] lemma value_sum (fs : List Form) : value (PackedLaurent.Form.sum fs) = (fs.map value).sum := by
 induction fs with
 | nil => simp [PackedLaurent.Form.sum]
 | cons f fs ih =>
   change value (Form.add f (PackedLaurent.Form.sum fs)) = _
   rw [value_add,ih,List.map_cons,List.sum_cons]
@[simp] lemma value_parameter : value PFCertificate.parameter = (cUnit:Series) := by
 simp [PFCertificate.parameter,origin_one]
@[simp] lemma ins_C (r : Coeff) : ins (PowerSeries.C r) = HahnSeries.C r := HahnSeries.ofPowerSeries_C _
noncomputable def axis (v : XYZ) : Coeff := single v 1
noncomputable def PA : Coeff⟦X⟧ :=
 1+PowerSeries.X*(1+PowerSeries.C (axis (1,0,0))+PowerSeries.C (axis (-1,0,0)))
noncomputable def PB (v : XYZ) : Coeff⟦X⟧ :=
 cPlus+PowerSeries.X*PowerSeries.C (axis v)+cPlus*PowerSeries.C (axis (-v))
noncomputable def lambdaBar : Coeff⟦X⟧ := cPlus*cMinus
noncomputable def familyBar : Coeff⟦X⟧ :=
 PowerSeries.X*PA*PB (0,1,0)*PB (0,0,1)-lambdaBar
private lemma tc : (t:Series)*(cUnit:Series)=ins cPlus := by
 rw [val_cUnit,← mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,one_mul]
lemma tc4 : (t:Series)*((cUnit:Series)-4)=1 := by
 rw [mul_sub,tc,cPlus,map_add,map_mul,ins_X,map_one,map_ofNat]
 ring
private lemma tc1 : (t:Series)*((cUnit:Series)-1)=ins cMinus := by
 rw [mul_sub,tc]
 simp only [cPlus,cMinus,map_add,map_mul,ins_X,map_one,map_ofNat]
 ring
lemma scaled_lambda : (t:Series)^4*value PFCertificate.lambda = ins lambdaBar := by
 simp only [PFCertificate.lambda,value_mul,value_pow,value_sub,value_parameter,value_constant,Int.cast_ofNat]
 calc
   _ = ((t:Series)*(cUnit:Series))*((t:Series)*((cUnit:Series)-4))^2*
     ((t:Series)*((cUnit:Series)-1)) := by ring
   _ = _ := by rw [tc,tc4,tc1,one_pow,mul_one,lambdaBar,map_mul]
lemma scaled_family : (t:Series)^4*value PFCertificate.family = ins familyBar := by
 have hx : (t:Series)*(HahnSeries.C (axis (1,0,0))+HahnSeries.C (axis (-1,0,0))+
     (cUnit:Series)-3)=ins PA := by
   rw [mul_sub,mul_add,mul_add,tc]
   simp only [PA,map_add,map_mul,map_one,ins_X,ins_C,cPlus,map_ofNat]
   ring
 have hy (v : XYZ) : (t:Series)*(HahnSeries.C (axis v)+(cUnit:Series)+
     HahnSeries.C (axis (-v))*(cUnit:Series))=ins (PB v) := by
   rw [mul_add,mul_add,tc,show (t:Series)*(HahnSeries.C (axis (-v))*(cUnit:Series)) =
     ((t:Series)*(cUnit:Series))*HahnSeries.C (axis (-v)) by ring,tc]
   simp only [PB,map_add,map_mul,ins_X,ins_C]
   ring
 simp only [PFCertificate.family,value_sub,value_mul,value_sum,value_parameter,
   List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,atom_value,value_constant,Int.cast_one,
   Int.cast_neg,Int.cast_ofNat,zpow_zero,zpow_one,Units.val_one,one_mul,mul_one,add_zero]
 have hy₁ := hy (0,1,0)
 have hy₂ := hy (0,0,1)
 clear hy
 simp only [show -((0,1,0):XYZ) = (0,-1,0) by rfl,show -((0,0,1):XYZ) = (0,0,-1) by rfl,axis] at hx hy₁ hy₂
 rw [mul_sub,scaled_lambda,familyBar,map_sub,map_mul,map_mul,map_mul,ins_X, ← hx, ← hy₁, ← hy₂]
 ring
lemma constant_family : PowerSeries.constantCoeff familyBar = -1 := by
 simp [familyBar,lambdaBar,cPlus,cMinus]
private lemma unit_family : IsUnit familyBar := by
 rw [PowerSeries.isUnit_iff_constantCoeff,constant_family]
 simp
lemma value_family_isUnit : IsUnit (value PFCertificate.family) := by
 have h := unit_family.map ins
 rw [← scaled_family] at h
 exact isUnit_of_mul_isUnit_right h
noncomputable def psi : Coeff⟦X⟧ := -lambdaBar*(↑unit_family.unit⁻¹:Coeff⟦X⟧)
lemma psi_mul_family : psi*familyBar = -lambdaBar := by
 have h : (↑unit_family.unit⁻¹:Coeff⟦X⟧)*familyBar=1 := by
   calc
     _ = (↑unit_family.unit⁻¹:Coeff⟦X⟧)*(↑unit_family.unit:Coeff⟦X⟧) := congrArg _ unit_family.unit_spec.symm
     _ = 1 := by rw [← Units.val_mul,inv_mul_cancel,Units.val_one]
 rw [psi,mul_assoc,h,mul_one]
lemma psi_constant : PowerSeries.constantCoeff psi=1 := by
 have h := congrArg PowerSeries.constantCoeff psi_mul_family
 rw [map_mul,constant_family,map_neg] at h
 simpa [lambdaBar,cPlus,cMinus] using h
lemma psi_matches_certificate : ins psi * value PFCertificate.family = -value PFCertificate.lambda := by
 have he := congrArg ins psi_mul_family
 rw [map_mul,map_neg,← scaled_family,← scaled_lambda] at he
 apply (t^4).isUnit.mul_left_cancel
 push_cast
 linear_combination he
private lemma unit_lambda : IsUnit lambdaBar := unit_cPlus.mul unit_cMinus
noncomputable def f : Coeff⟦X⟧ := -familyBar*(↑unit_lambda.unit⁻¹:Coeff⟦X⟧)
lemma f_mul_lambda : f*lambdaBar = -familyBar := by
 have h : (↑unit_lambda.unit⁻¹:Coeff⟦X⟧)*lambdaBar=1 := by
   calc
     _ = (↑unit_lambda.unit⁻¹:Coeff⟦X⟧)*(↑unit_lambda.unit:Coeff⟦X⟧) := congrArg _ unit_lambda.unit_spec.symm
     _ = 1 := by rw [← Units.val_mul,inv_mul_cancel,Units.val_one]
 rw [f,mul_assoc,h,mul_one]
lemma f_mul_psi : f*psi=1 := by
 apply unit_lambda.mul_right_cancel
 calc
   (f*psi)*lambdaBar = psi*(f*lambdaBar) := by ring
   _ = -(psi*familyBar) := by rw [f_mul_lambda,mul_neg]
   _ = 1*lambdaBar := by rw [psi_mul_family,neg_neg,one_mul]
lemma f_constant : PowerSeries.constantCoeff f=1 := by
 have h := congrArg PowerSeries.constantCoeff f_mul_psi
 rwa [map_mul,psi_constant,mul_one,map_one] at h
noncomputable def ctPS : Coeff⟦X⟧ →+ ℤ⟦X⟧ where
 toFun g := PowerSeries.mk fun n => (PowerSeries.coeff n g).coeff 0
 map_zero' := by apply PowerSeries.ext; intro n; simp
 map_add' g h := by
   apply PowerSeries.ext
   intro n
   simp only [PowerSeries.coeff_mk,map_add,coeff_add,Finsupp.add_apply]
@[simp] lemma coeff_ctPS (g : Coeff⟦X⟧) (n : ℕ) :
   PowerSeries.coeff n (ctPS g) = (PowerSeries.coeff n g).coeff 0 := by
 simp [ctPS]
noncomputable def period : ℤ⟦X⟧ := ctPS psi
lemma constant_period : PowerSeries.constantCoeff period=1 := by
 rw [← PowerSeries.coeff_zero_eq_constantCoeff,period,coeff_ctPS,
   PowerSeries.coeff_zero_eq_constantCoeff,psi_constant]
 simp
end A329105.CuspSeries
end
section
namespace A329105.CuspSeries
open AddMonoidAlgebra CartierResidue
open PackedLaurent (Form)
open PackedLaurent.Form PFCertificate
open SparseLaurent (Exp paramExp)
private lemma dMul (D : Derivation ℤ Series Series) (a b : Series) : D (a*b)=a*D b+b*D a := by
 simpa only [smul_eq_mul] using D.leibniz a b
private lemma dPow (D : Derivation ℤ Series Series) (a : Series) (n : ℕ) :
   D (a^n) = (n:Series)*a^(n-1)*D a := by
 rw [D.leibniz_pow,nsmul_eq_mul,smul_eq_mul,mul_assoc]
private lemma dUnit (D : Derivation ℤ Series Series) (u : Seriesˣ) (z : ℤ) :
   D (↑(u^z):Series) = (z:Series)*(↑(u^z):Series)*(↑u⁻¹:Series)*D (u:Series) := by
 let L : ℤ →+ Series := {
   toFun := fun n => D (↑(u^n):Series)*(↑((u^n)⁻¹):Series)
   map_zero' := by simp [Derivation.map_one_eq_zero]
   map_add' := fun a b => by
     simp only [zpow_add, mul_inv_rev, Units.val_mul,dMul]
     have ha : (↑(u^a):Series)*(↑((u^a)⁻¹):Series)=1 := by rw [← Units.val_mul,mul_inv_cancel,Units.val_one]
     have hb : (↑(u^b):Series)*(↑((u^b)⁻¹):Series)=1 := by rw [← Units.val_mul,mul_inv_cancel,Units.val_one]
     linear_combination D (↑(u^b):Series)*(↑((u^b)⁻¹):Series)*ha +
       D (↑(u^a):Series)*(↑((u^a)⁻¹):Series)*hb
 }
 have he : L z = z • L 1 := by
   rw [← map_zsmul,zsmul_eq_mul,Int.cast_id,mul_one]
 change D (↑(u^z):Series)*(↑((u^z)⁻¹):Series)=z • (D (↑(u^(1:ℤ)):Series)*(↑((u^(1:ℤ))⁻¹):Series)) at he
 have h := congrArg (fun x : Series => x*(↑(u^z):Series)) he
 simp only [zpow_one,zsmul_eq_mul,mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,mul_one] at h
 rw [Units.val_mul] at h
 linear_combination h
private lemma euler_C (c : Coeff) : eulerDeriv (HahnSeries.C c)=0 := by
 ext1; funext n
 change (euler _).coeff n = _
 simp only [coeff_euler,HahnSeries.C_apply,HahnSeries.coeff_single,HahnSeries.coeff_zero]
 split_ifs with h
 · subst n; simp
 · simp
private lemma euler_t_inv : eulerDeriv (↑t⁻¹:Series) = -(↑t⁻¹:Series) := by
 ext1; funext n
 change (euler (HahnSeries.single (-1) 1 : Series)).coeff n =
   (-(HahnSeries.single (-1) 1 : Series)).coeff n
 simp only [coeff_euler,HahnSeries.coeff_neg,HahnSeries.coeff_single]
 split_ifs with h
 · subst n; simp
 · simp
private lemma c_eq : (cUnit:Series) = 4+(↑t⁻¹:Series) := by
 apply t.isUnit.mul_left_cancel
 have h := tc4
 have he : (t:Series)*(↑t⁻¹:Series)=1 := by rw [← Units.val_mul,mul_inv_cancel,Units.val_one]
 linear_combination h-he
private lemma euler_c : eulerDeriv (cUnit:Series) = 4-(cUnit:Series) := by
 rw [c_eq,map_add,(show eulerDeriv (4:Series)=0 from eulerDeriv.map_natCast 4),euler_t_inv]
 ring
private lemma log_C (w : XYZ →+ ℤ) (c : Coeff) :
   logTorus w (HahnSeries.C c)=HahnSeries.C (logPoly w c) := by
 ext1; funext n
 simp only [coeff_logTorus,HahnSeries.C_apply,HahnSeries.coeff_single]
 split_ifs
 · rfl
 · exact map_zero (logAdd w)
private lemma log_t_inv (w : XYZ →+ ℤ) : logTorus w (↑t⁻¹:Series) = 0 := by
 ext1; funext n
 simp only [coeff_logTorus,HahnSeries.coeff_zero]
 change logPoly w ((HahnSeries.single (-1) (1:Coeff)).coeff n)=0
 simp only [HahnSeries.coeff_single]
 split_ifs
 · exact log_one w
 · exact map_zero (logAdd w)
lemma log_c (w : XYZ →+ ℤ) : logTorus w (cUnit:Series)=0 := by
 rw [c_eq,map_add,(show logTorus w (4:Series)=0 from (logTorus w).map_natCast 4),log_t_inv,add_zero]
def xyz : Exp →+ XYZ where
 toFun e := (e.1,e.2.1,e.2.2.1)
 map_zero' := rfl
 map_add' _ _ := rfl
lemma log_value (w : XYZ →+ ℤ) (g : Form) :
   logTorus w (value g) = value (logDiff (w.comp xyz) g) := by
 induction g with
 | atom e n =>
   rw [logDiff,atom_value,atom_value,dMul,(logTorus w).map_intCast,mul_zero,add_zero,dMul,
     dUnit,log_c,mul_zero,mul_zero,zero_add,log_C,logPoly_single,mul_one]
   have he : (single (xyz e) (w (xyz e)) : Coeff) = ((w (xyz e):ℤ):Coeff)*single (xyz e) 1 := by
     ext i
     simp only [coeff_int_mul,coeff_single,Finsupp.single_apply]
     split_ifs <;> ring
   change (n:Series)*((↑(cUnit^e.2.2.2):Series)*HahnSeries.C (single (xyz e) (w (xyz e)))) =
     (↑(w (xyz e)*n):Series)*(HahnSeries.C (single (xyz e) (1:ℤ))*(↑(cUnit^e.2.2.2):Series))
   rw [he,map_mul,map_intCast,Int.cast_mul]
   ring
 | add g h hg hh => simp only [value_add,map_add,logDiff,hg,hh]
 | mul g h hg hh => simp only [value_mul,dMul,logDiff,value_add,hg,hh]; ring
lemma euler_value (g : Form) : eulerDeriv (value g) =
   (4-(cUnit:Series))*(↑cUnit⁻¹:Series)*value (logDiff paramExp g) := by
 induction g with
 | atom e n =>
   rw [logDiff,atom_value,atom_value,dMul,eulerDeriv.map_intCast,mul_zero,add_zero,dMul,
     euler_C,mul_zero,add_zero,dUnit,euler_c]
   rw [show paramExp e=e.2.2.2 from rfl, Int.cast_mul]
   ring
 | add g h hg hh => simp only [value_add,map_add,logDiff,hg,hh,mul_add]
 | mul g h hg hh => simp only [value_mul,dMul,logDiff,value_add,hg,hh]; ring
open scoped BigOperators
noncomputable def seriesOperator (q : Series) : Series :=
 ∑ j : Fin 7, ∑ k : Fin 4,
   (PeriodEquation.operator j k : Series)*(t:Series)^j.val*(eulerDeriv^[k.val] q)
noncomputable def familyUnit : Seriesˣ := value_family_isUnit.unit
@[simp] lemma familyUnit_val : (familyUnit:Series)=value family := value_family_isUnit.unit_spec
private lemma value_atom_zero (n : ℤ) : value (atom 0 n) = (n:Series) := value_constant n
private lemma swap_family : value (subst swapYZ family)=value family := by
 let x := Form.sum [atom (1,0,0,0) 1,atom (-1,0,0,0) 1,parameter,constant (-3)]
 let y := Form.sum [atom (0,1,0,0) 1,parameter,atom (0,-1,0,1) 1]
 let z := Form.sum [atom (0,0,1,0) 1,parameter,atom (0,0,-1,1) 1]
 change value (Form.sub (Form.mul (Form.mul x z) y) lambda) =
   value (Form.sub (Form.mul (Form.mul x y) z) lambda)
 simp only [value_sub,value_mul]
 ring
private lemma swap_deriv (i : Bool) (g : Form) :
   subst swapYZ (logDiff (if i then SparseLaurent.yExp else SparseLaurent.xExp) g) =
   logDiff ((if i then CartierResidue.zExp else CartierResidue.xExp).comp xyz) (subst swapYZ g) := by
 induction g with
 | atom e n => cases i <;> rfl
 | add g h hg hh => simp only [subst,logDiff,hg,hh]
 | mul g h hg hh => simp only [subst,logDiff,hg,hh]
private lemma value_polynomialAt (w : XYZ →+ ℤ) (cs : List ℤ) :
   logTorus w (value (polynomialAt (Form.sub parameter (constant 3)) cs))=0 := by
 induction cs with
 | nil => simp [polynomialAt,Derivation.map_zero]
 | cons a cs ih =>
   change logTorus w (value (Form.add (constant a)
     (Form.mul (Form.sub parameter (constant 3)) (polynomialAt (Form.sub parameter (constant 3)) cs))))=0
   simp only [value_add,value_mul,value_constant,value_sub,value_parameter,map_add,dMul,ih,
     Derivation.map_intCast,map_sub,log_c,mul_zero,sub_zero,add_zero]
private lemma exact_pole (D : Derivation ℤ Series Series) (a u : Series) (ha : D a=0)
   (k : ℕ) (hk : k≤ 3) :
   a*(D u*value family-(k:Series)*u*D (value family))*value family^(3-k)*((↑familyUnit⁻¹:Series)^4) =
     D (a*u*(↑familyUnit⁻¹:Series)^k) := by
 let F : Series := value family
 let v : Series := ↑familyUnit⁻¹
 have hv : F*v=1 := by
   change value family*(↑familyUnit⁻¹:Series)=1
   rw [← familyUnit_val,← Units.val_mul,mul_inv_cancel,Units.val_one]
 have hdv : D v = -v^2*D F := by
   rw [D.leibniz_of_mul_eq_one (by rw [mul_comm,hv] : v*F=1),smul_eq_mul]
 have hp : D (v^k)=-(k:Series)*v^(k+1)*D F := by
   cases k with
   | zero => simp [Derivation.map_one_eq_zero]
   | succ k => rw [dPow,Nat.add_sub_cancel,hdv,show k+1+1=k+2 by omega,pow_add]; ring
 have hcancel : F^(3-k)*v^4=v^(k+1) := by
   conv_lhs => rw [show (4:ℕ)=3-k+(k+1) by omega,pow_add,← mul_assoc,← mul_pow,hv,one_pow,one_mul]
 change a*(D u*F-(k:Series)*u*D F)*F^(3-k)*v^4=D (a*u*v^k)
 rw [mul_assoc (a*(D u*F-(k:Series)*u*D F)),hcancel,dMul,dMul,ha,hp,mul_zero,add_zero,pow_succ]
 linear_combination a*D u*v^k*hv
private lemma column_ct (a : Series) (ha : ∀ w, logTorus w a=0)
   (k : ℕ) (hk : k≤ 3) (e : Lxyz) (i : Bool) :
   ct (a*value (column k e i)*(↑familyUnit⁻¹:Series)^4)=0 := by
 let p := equivariant e i
 let w := if i then CartierResidue.yExp else CartierResidue.xExp
 let w' := if i then CartierResidue.zExp else CartierResidue.xExp
 let b := Form.sub (Form.mul (logDiff (if i then SparseLaurent.yExp else SparseLaurent.xExp) p) family)
   (Form.scale k (Form.mul p (logDiff (if i then SparseLaurent.yExp else SparseLaurent.xExp) family)))
 have hlog : w.comp xyz = if i then SparseLaurent.yExp else SparseLaurent.xExp := by cases i <;> rfl
 have hb : value b = logTorus w (value p)*value family-
     (k:Series)*value p*logTorus w (value family) := by
   simp only [b,value_sub,value_mul,value_scale,Int.cast_natCast,log_value,hlog]
   ring
 have hb' : value (subst swapYZ b) = logTorus w' (value (subst swapYZ p))*value family-
     (k:Series)*value (subst swapYZ p)*logTorus w' (value family) := by
   simp only [b,Form.sub,Form.scale,Form.constant,subst,map_zero,value_add,value_mul,value_atom_zero,
     Int.cast_natCast,swap_deriv,swap_family,← log_value,w']
   ring
 change ct (a*value (Form.mul (if i || e.2.1 != e.2.2 then Form.add b (subst swapYZ b) else b)
   (Form.pow family (3-k)))*(↑familyUnit⁻¹:Series)^4)=0
 split_ifs
 · simp only [value_mul,value_pow,value_add,mul_add,add_mul,map_add,hb,hb',← mul_assoc]
   rw [exact_pole _ _ _ (ha w) k hk,exact_pole _ _ _ (ha w') k hk,ct_logTorus,ct_logTorus,add_zero]
 · simp only [value_mul,value_pow,hb]
   have he := congrArg ct (exact_pole (logTorus w) a (value p) (ha w) k hk)
   rw [ct_logTorus] at he
   simpa only [mul_assoc] using he
private lemma witness_bound : ∀ x ∈ witnesses, x.1≤ 3 := by decide +kernel
lemma right_residue_zero (a : Series) (ha : ∀ w, logTorus w a=0) :
   ct (a*value rightSide*(↑familyUnit⁻¹:Series)^4)=0 := by
 let I : Series →+ LaurentSeries ℤ := {
   toFun x := ct ((a*2)*x*(↑familyUnit⁻¹:Series)^4)
   map_zero' := by simp
   map_add' x y := by simp [mul_add,add_mul]
 }
 simp only [rightSide,value_scale,Int.cast_ofNat,value_sum,List.map_map,← mul_assoc]
 change I (List.map _ witnesses).sum=0
 rw [map_list_sum,List.map_map]
 apply List.sum_eq_zero
 intro y hy
 obtain ⟨⟨k,e,i,cs⟩,hx,rfl⟩ := List.mem_map.mp hy
 change ct ((a*2)*value (Form.mul (polynomialAt (Form.sub parameter (constant 3)) cs) (column k e i))*_)=0
 rw [value_mul,← mul_assoc]
 apply column_ct _ _ k (witness_bound _ hx) e i
 intro w
 have h2 : logTorus w (2:Series)=0 := (logTorus w).map_natCast 2
 simp only [dMul,h2,ha,value_polynomialAt,mul_zero,add_zero]
lemma symmetrized_residue_zero :
   ct ((t:Series)^6*value (symSum thetaTarget)*(↑familyUnit⁻¹:Series)^4)=0 := by
 let a : Series := (t:Series)^6*(↑cUnit⁻¹:Series)
 have ha (w : XYZ →+ ℤ) : logTorus w a=0 := by
   have ht : logTorus w (t:Series)=0 := by
     have h := (logTorus w).leibniz_of_mul_eq_one
       (show (t:Series)*(↑t⁻¹:Series)=1 by rw [← Units.val_mul,mul_inv_cancel,Units.val_one])
     rw [h,log_t_inv,smul_zero]
   have hc : logTorus w (↑cUnit⁻¹:Series)=0 := by
     have h := (logTorus w).leibniz_of_mul_eq_one
       (show (↑cUnit⁻¹:Series)*(cUnit:Series)=1 by rw [← Units.val_mul,inv_mul_cancel,Units.val_one])
     rw [h,log_c,smul_zero]
   simp only [a,dMul,dPow,ht,hc,mul_zero,add_zero]
 have hr := right_residue_zero a ha
 have he : value leftSide = value rightSide := congrArg specialize PFCertificate.identity
 rw [←he,leftSide,value_mul,value_parameter] at hr
 have hc : (↑cUnit⁻¹:Series)*(cUnit:Series)=1 := by rw [← Units.val_mul,inv_mul_cancel,Units.val_one]
 have hac : a*(cUnit:Series)=(t:Series)^6 := by
   change ((t:Series)^6*(↑cUnit⁻¹:Series))*(cUnit:Series)=_
   rw [mul_assoc,hc,mul_one]
 rwa [← mul_assoc a (cUnit:Series),hac] at hr
end A329105.CuspSeries
end
section
namespace A329105.CuspSeries
open AddMonoidAlgebra CartierResidue
open scoped PowerSeries
private lemma coeff_lower (q : Coeff⟦X⟧) (n : ℤ) (hn : n<0) : (ins q).coeff n=0 := by
 rw [ins,HahnSeries.ofPowerSeries_apply,HahnSeries.embDomain_notin_image_support]
 rintro ⟨i,hi,he⟩
 change (i:ℤ)=n at he
 omega
private lemma coeff_iterate (q : Series) (k : ℕ) (n : ℤ) :
   ((eulerDeriv^[k] q).coeff n).coeff 0 = n^k*(q.coeff n).coeff 0 := by
 induction k with
 | zero => simp
 | succ k ih =>
   rw [Function.iterate_succ_apply']
   change ((euler (eulerDeriv^[k] q)).coeff n).coeff 0 = _
   rw [coeff_euler,zsmul_eq_mul,coeff_int_mul,ih,pow_succ',mul_assoc]
lemma coeff_times_t (q : Series) (j : ℕ) (a : ℤ) (n : ℤ) :
   ((((a:Series)*(t:Series)^j*q).coeff n).coeff 0) = a*(q.coeff (n-j)).coeff 0 := by
 have ha : (a:Series)=HahnSeries.single 0 (a:Coeff) :=
   (map_intCast (HahnSeries.C : Coeff →+* Series) a).symm
 have ht : (t:Series)^j=HahnSeries.single (j:ℤ) (1:Coeff) := by
   rw [← ins_X,← map_pow]
   exact HahnSeries.ofPowerSeries_X_pow _
 rw [ha,ht,mul_assoc,HahnSeries.coeff_single_zero_mul,HahnSeries.coeff_single_mul,one_mul,coeff_int_mul]
lemma operator_constant_term (q : Coeff⟦X⟧) (n : ℕ) :
   (ct (seriesOperator (ins q))).coeff n = PowerSeries.coeff n (PeriodEquation.applyOperator (ctPS q)) := by
 simp only [coeff_ct,seriesOperator,HahnSeries.coeff_sum,map_sum,
   PeriodEquation.applyOperator,PeriodEquation.row]
 apply Finset.sum_congr rfl
 intro j _
 rw [PowerSeries.coeff_X_pow_mul']
 by_cases hj : j.val≤ n
 · rw [if_pos hj,map_sum]
   apply Finset.sum_congr rfl
   intro k _
   rw [coeff_times_t,coeff_iterate,PowerSeries.coeff_C_mul,PeriodEquation.coeff_iterate_euler,coeff_ctPS]
   have he : (n:ℤ)-(j.val:ℤ)=(↑(n-j.val):ℤ) := (Int.natCast_sub hj).symm
   rw [he,show (ins q).coeff (↑(n-j.val):ℤ)=PowerSeries.coeff (n-j.val) q from HahnSeries.ofPowerSeries_apply_coeff _ _]
   simp only [Int.cast_id]
 · rw [if_neg hj]
   apply Finset.sum_eq_zero
   intro k _
   rw [coeff_times_t,coeff_iterate,coeff_lower q _ (by omega)]
   simp
lemma period_equation_of_cusp_operator (h : ct (seriesOperator (ins psi))=0) :
   PeriodEquation.applyOperator period=0 := by
 apply PowerSeries.ext
 intro n
 rw [period,← operator_constant_term,h,HahnSeries.coeff_zero,map_zero]
lemma period_equation_of_symmetry
   (h : ct ((t:Series)^6*value (PFCertificate.symSum PFCertificate.thetaTarget)*
       (↑familyUnit⁻¹:Series)^4) = (16:ℕ) • ct (seriesOperator (ins psi))) :
   PeriodEquation.applyOperator period=0 := by
 apply period_equation_of_cusp_operator
 rw [symmetrized_residue_zero] at h
 ext1; funext n
 have he := congrArg (HahnSeries.coeff.addMonoidHom (R:=ℤ) n) h
 rw [map_zero,map_nsmul,nsmul_eq_mul] at he
 have hn : (16:ℤ)≠0 := by decide
 exact (mul_eq_zero.mp he.symm).resolve_left hn
end A329105.CuspSeries
end
section
namespace A329105.CuspSymmetry
open AddMonoidAlgebra CartierResidue CuspSeries PFCertificate
open PackedLaurent (Form)
open PackedLaurent.Form
open SparseLaurent (Exp paramExp)
private def error (s : Exp →+ Exp) := Form.sub (subst s family) family
private lemma equal_of_bounds (s : Exp →+ Exp) (hr : radius (error s) ≤ 4)
   (hm : mass (error s) < ((2:ℤ)^bits).natAbs) (hp : pack2 bits (error s)=0) :
   denotation (subst s family)=denotation family := by
 rw [pack2_eq] at hp
 have hz := zero_of_pack_zero _ (pow_ne_zero _ (by norm_num)) _ hr hm hp
 change denotation (subst s family) + (single 0 (-1) : Laurent Exp)*denotation family=0 at hz
 have h : (single 0 (-1) : Laurent Exp)= -1 := by rw [single_neg]; rfl
 rw [h,neg_one_mul,← sub_eq_add_neg] at hz
 exact sub_eq_zero.mp hz
private lemma flip_denotation (x y z : Bool) : denotation (subst (flip x y z) family)=denotation family := by
 cases x <;> cases y <;> cases z <;> apply equal_of_bounds <;> decide +kernel
lemma flip_family (x y z : Bool) : value (subst (flip x y z) family)=value family :=
 congrArg specialize (flip_denotation x y z)
private lemma subst_logDiff (s : Exp →+ Exp) (w : Exp →+ ℤ) (g : Form) :
   subst s (logDiff (w.comp s) g)=logDiff w (subst s g) := by
 induction g with
 | atom e n => rfl
 | add g h hg hh => simp only [subst,logDiff,hg,hh]
 | mul g h hg hh => simp only [subst,logDiff,hg,hh]
private lemma logPoly_sub (u v : Exp →+ ℤ) (g : Laurent Exp) :
   logPoly (u-v) g=logPoly u g-logPoly v g := by
 ext e
 simp [sub_mul,coeff_sub,Finsupp.sub_apply]
lemma parameter_chain_rule_shifted (s : Exp →+ Exp) (w : XYZ →+ ℤ)
   (hs : paramExp.comp s=paramExp-(w.comp xyz).comp s) (g : Form) :
   value (logDiff paramExp (subst s g)) =
     value (subst s (logDiff paramExp g))-logTorus w (value (subst s g)) := by
 rw [← subst_logDiff s paramExp,log_value,← subst_logDiff s (w.comp xyz),hs]
 simp only [value,denote_subst,denote_logDiff,logPoly_sub,map_sub]
private noncomputable def factor : Series := (4-(cUnit:Series))*(↑cUnit⁻¹:Series)
private lemma log_factor (w : XYZ →+ ℤ) : logTorus w factor=0 := by
 have h : logTorus w (↑cUnit⁻¹:Series)=0 := by
   rw [(logTorus w).leibniz_of_mul_eq_one
     (show (↑cUnit⁻¹:Series)*(cUnit:Series)=1 by rw [← Units.val_mul,inv_mul_cancel,Units.val_one]),log_c,smul_zero]
 have h4 : logTorus w (4:Series)=0 := (logTorus w).map_natCast 4
 simp only [factor,Derivation.leibniz,smul_eq_mul,h,h4,map_sub,log_c,mul_zero,add_zero,sub_zero]
noncomputable def transformedEuler (w : XYZ →+ ℤ) : Derivation ℤ Series Series :=
 eulerDeriv + factor • logTorus w
lemma transformedEuler_value (s : Exp →+ Exp) (w : XYZ →+ ℤ)
   (hs : paramExp.comp s=paramExp-(w.comp xyz).comp s) (g : Form) :
   transformedEuler w (value (subst s g)) = factor*value (subst s (logDiff paramExp g)) := by
 simp only [transformedEuler,Derivation.add_apply,Derivation.smul_apply,smul_eq_mul,
   euler_value,parameter_chain_rule_shifted s w hs,factor]
 ring
@[simp] private lemma val_mul_subst (s : Exp →+ Exp) (g h : Form) :
   value (subst s (Form.mul g h))=value (subst s g)*value (subst s h) := by
 rw [subst,value_mul]
@[simp] private lemma val_constant_subst (s : Exp →+ Exp) (n : ℤ) :
   value (subst s (Form.constant n))=(n:Series) := by
 rw [Form.constant,subst,map_zero]
 exact value_constant n
@[simp] private lemma val_scale_subst (s : Exp →+ Exp) (n : ℤ) (g : Form) :
   value (subst s (Form.scale n g))=(n:Series)*value (subst s g) := by
 simp only [Form.scale,val_mul_subst,val_constant_subst]
@[simp] private lemma val_sub_subst (s : Exp →+ Exp) (g h : Form) :
   value (subst s (Form.sub g h))=value (subst s g)-value (subst s h) := by
 simp only [Form.sub,subst,value_add,val_scale_subst]
 ring
@[simp] private lemma val_pow_subst (s : Exp →+ Exp) (g : Form) (k : ℕ) :
   value (subst s (Form.pow g k))=value (subst s g)^k := by
 induction k with
 | zero => simp [Form.pow]
 | succ k ih => simp only [Form.pow,val_mul_subst,ih,pow_succ']
private lemma val_param_subst (s : Exp →+ Exp) (hs : ∀ j : ℤ, s (0,0,0,j)=(0,0,0,j)) :
   value (subst s parameter)=(cUnit:Series) := by
 rw [show subst s parameter=parameter by simp only [parameter,subst,hs],value_parameter]
private lemma val_deriv_subst (s : Exp →+ Exp) (hs : ∀ j : ℤ, s (0,0,0,j)=(0,0,0,j)) (g : Form) :
   value (subst s (derivParam g))=(↑cUnit⁻¹:Series)*value (subst s (logDiff paramExp g)) := by
 have ho : (single ((0,0,0):XYZ) (1:ℤ):Coeff)=1 := rfl
 have hc := map_one (HahnSeries.C : Coeff →+* Series)
 simp only [derivParam,subst,hs,value_mul,atom_value,Int.cast_one,one_mul,zpow_neg_one,ho,hc]
private lemma dMul (D : Derivation ℤ Series Series) (a b : Series) : D (a*b)=a*D b+b*D a := by
 simpa only [smul_eq_mul] using D.leibniz a b
private lemma dPow (D : Derivation ℤ Series Series) (a : Series) (n : ℕ) :
   D (a^n) = (n:Series)*a^(n-1)*D a := by
 rw [D.leibniz_pow,nsmul_eq_mul,smul_eq_mul,mul_assoc]
lemma transformed_numerator (s : Exp →+ Exp) (w : XYZ →+ ℤ)
   (hs : paramExp.comp s=paramExp-(w.comp xyz).comp s)
   (hc : ∀ j : ℤ, s (0,0,0,j)=(0,0,0,j))
   (hf : value (subst s family)=value family) (n : ℕ) :
   value (subst s (thetaNumerator n))=value family^(n+1)*((transformedEuler w)^[n] (ins psi)) := by
 have hl : value (subst s lambda)=value lambda := by
   simp only [lambda,val_mul_subst,val_pow_subst,val_sub_subst,val_param_subst s hc,val_constant_subst,
     value_mul,value_pow,value_sub,value_parameter,value_constant]
 induction n with
 | zero =>
   simp only [thetaNumerator,val_scale_subst,hl,Nat.zero_add,pow_one,Function.iterate_zero_apply]
   linear_combination -psi_matches_certificate
 | succ n ih =>
   have h₀ (g : Form) : (4-(cUnit:Series))*value (subst s (derivParam g)) =
       transformedEuler w (value (subst s g)) := by
     rw [val_deriv_subst s hc,transformedEuler_value s w hs,factor,mul_assoc]
   simp only [thetaNumerator,val_mul_subst,val_sub_subst,val_constant_subst,
     val_param_subst s hc,val_scale_subst,Int.cast_ofNat]
   push_cast
   calc
     _ = transformedEuler w (value (subst s (thetaNumerator n)))*value family-
         ((n:Series)+1)*value (subst s (thetaNumerator n))*transformedEuler w (value family) := by
       rw [←hf]
       linear_combination value (subst s family)*h₀ (thetaNumerator n) -
         ((n:Series)+1)*value (subst s (thetaNumerator n))*h₀ family
     _ = _ := by
       rw [ih,dMul,dPow,Nat.add_sub_cancel,Function.iterate_succ_apply',pow_succ (value family) (n+1)]
       push_cast
       ring
@[simp] lemma ct_euler_coeff (s : Series) (n : ℤ) :
   (ct (eulerDeriv s)).coeff n = n*(ct s).coeff n := by
 change ((euler s).coeff n).coeff 0=n*(s.coeff n).coeff 0
 rw [coeff_euler,zsmul_eq_mul,coeff_int_mul]
lemma ct_iterate_transformed (w : XYZ →+ ℤ) (r : ℕ) (g : Series) :
   ct (((transformedEuler w)^[r]) g)=ct (eulerDeriv^[r] g) := by
 have hz (q : Series) : ct (factor*logTorus w q)=0 := by
   have h := (logTorus w).leibniz factor q
   rw [log_factor,smul_zero,add_zero,smul_eq_mul] at h
   rw [←h,ct_logTorus]
 induction r with
 | zero => rfl
 | succ r ih =>
   rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
   ext1; funext n
   simp only [transformedEuler,Derivation.add_apply,Derivation.smul_apply,smul_eq_mul,
     map_add,hz,add_zero,ct_euler_coeff]
   exact congrArg (fun q : LaurentSeries ℤ => n*q.coeff n) ih
private lemma subst_comp (s u : Exp →+ Exp) (g : Form) : subst s (subst u g)=subst (s.comp u) g := by
 induction g with
 | atom e n => rfl
 | add g h hg hh => simp only [subst,hg,hh]
 | mul g h hg hh => simp only [subst,hg,hh]
private lemma val_sum_subst (s : Exp →+ Exp) (gs : List Form) :
   value (subst s (Form.sum gs))=(gs.map fun g=>value (subst s g)).sum := by
 induction gs with
 | nil => simp [Form.sum]
 | cons g gs ih =>
   change value (Form.add (subst s g) (subst s (Form.sum gs))) = _
   rw [value_add,ih,List.map_cons,List.sum_cons]
private lemma transformed_term (s : Exp →+ Exp) (w : XYZ →+ ℤ)
   (hs : paramExp.comp s=paramExp-(w.comp xyz).comp s)
   (hc : ∀ j : ℤ, s (0,0,0,j)=(0,0,0,j))
   (hf : value (subst s family)=value family) :
   ct ((t:Series)^6*value (subst s thetaTarget)*(↑familyUnit⁻¹:Series)^4) =
     ct (seriesOperator (ins psi)) := by
 have h₀ (j : Fin 7) : (t:Series)^6*((cUnit:Series)-4)^(6-j.val)=(t:Series)^j.val := by
   have hj : j.val≤ 6 := by omega
   rw [show (6:ℕ)=j.val+(6-j.val) by omega,pow_add,
     show j.val+(6-j.val)-j.val=6-j.val by omega,mul_assoc,←mul_pow,tc4,one_pow,mul_one]
 have huv : value family*(↑familyUnit⁻¹:Series)=1 := by
   rw [← familyUnit_val,← Units.val_mul,mul_inv_cancel,Units.val_one]
 have h₁ (k : Fin 4) : value family^(k.val+1)*value family^(3-k.val)*(↑familyUnit⁻¹:Series)^4=1 := by
   rw [← pow_add,show k.val+1+(3-k.val)=4 by omega,←mul_pow,huv,one_pow]
 ext1; funext n
 simp only [coeff_ct,thetaTarget,val_sum_subst,List.map_flatten,List.sum_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_apply,
   seriesOperator,Finset.mul_sum,Finset.sum_mul,HahnSeries.coeff_sum,map_sum]
 apply Finset.sum_congr rfl
 intro j _
 apply Finset.sum_congr rfl
 intro k _
 split_ifs with h
 · simp [h]
 · simp only [val_scale_subst,val_mul_subst,val_pow_subst,val_param_subst s hc,val_sub_subst,val_constant_subst,Int.cast_ofNat,
     hf,transformed_numerator s w hs hc hf]
   have he : (t:Series)^6*((PeriodEquation.operator j k : Series)*
       (value family^(k.val+1)*((transformedEuler w)^[k.val] (ins psi))*value family^(3-k.val)*
         ((cUnit:Series)-4)^(6-j.val)))*(↑familyUnit⁻¹:Series)^4 =
       (PeriodEquation.operator j k : Series)*(t:Series)^j.val*((transformedEuler w)^[k.val] (ins psi)) := by
     calc
       _ = ((t:Series)^6*((cUnit:Series)-4)^(6-j.val)) *
           (value family^(k.val+1)*value family^(3-k.val)*(↑familyUnit⁻¹:Series)^4) *
           ((PeriodEquation.operator j k : Series)*((transformedEuler w)^[k.val] (ins psi))) := by ring
       _ = _ := by rw [h₀,h₁]; ring
   rw [he,coeff_times_t,coeff_times_t]
   exact congrArg (fun q : LaurentSeries ℤ => PeriodEquation.operator j k*q.coeff (n-j.val))
     (ct_iterate_transformed w k.val (ins psi))
private lemma transformed_term_concrete (sw x y z : Bool) :
   ct ((t:Series)^6*value (subst (if sw then swapYZ.comp (flip x y z) else flip x y z) thetaTarget)*
       (↑familyUnit⁻¹:Series)^4)=ct (seriesOperator (ins psi)) := by
 let w := (if y then (if sw then CartierResidue.zExp else CartierResidue.yExp) else 0)+
   (if z then (if sw then CartierResidue.yExp else CartierResidue.zExp) else 0)
 apply transformed_term _ w
 · ext e
   cases sw <;> cases y <;> cases z <;>
     simp [w,paramExp,PFCertificate.flip,sg,swapYZ,xyz,CartierResidue.yExp,CartierResidue.zExp,sub_eq_add_neg,add_assoc] <;> ring
 · intro j
   cases sw <;> cases x <;> cases y <;> cases z <;> simp [PFCertificate.flip,sg,swapYZ]
 · cases sw
   · exact flip_family x y z
   · change value (subst (swapYZ.comp (flip x y z)) family)=value family
     rw [← subst_comp]
     apply congrArg specialize
     rw [denote_subst,flip_denotation x y z,← denote_subst]
     apply equal_of_bounds <;> decide +kernel
lemma period_equation : PeriodEquation.applyOperator period=0 := by
 apply period_equation_of_symmetry
 let M : Series →+ LaurentSeries ℤ := {
   toFun x := ct ((t:Series)^6*x*(↑familyUnit⁻¹:Series)^4)
   map_zero' := by simp
   map_add' x y := by simp [mul_add,add_mul]
 }
 change M (value (symSum thetaTarget)) = _
 simp only [symSum,value_add,map_add,value_sum,val_sum_subst,map_list_sum,List.map_map]
 have h (sw x y z : Bool) : M (value (subst (if sw then swapYZ.comp (flip x y z) else flip x y z) thetaTarget))=
     ct (seriesOperator (ins psi)) := transformed_term_concrete sw x y z
 have h₀ (x y z : Bool) := h false x y z
 have h₁ (x y z : Bool) := h true x y z
 simp only [Bool.false_eq_true,if_false] at h₀
 simp only [if_true] at h₁
 simp only [Function.comp_apply,subst_comp,h₀,h₁,signs,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,
   List.nil_append,List.cons_append,List.append_nil,List.sum_cons,List.sum_nil]
 abel
end A329105.CuspSymmetry
end
section
namespace A329105.OrdinaryRatios
open scoped BigOperators
variable {R : Type*} [CommRing R]
def twist (σ : R →+* R) : ℕ → R →+* R
 | 0 => RingHom.id R
 | i+1 => σ.comp (twist σ i)
@[simp] lemma twist_zero (σ : R →+* R) (x : R) : twist σ 0 x = x := rfl
@[simp] lemma twist_succ (σ : R →+* R) (i : ℕ) (x : R) :
   twist σ (i+1) x = σ (twist σ i x) := rfl
private lemma ratios_map_dvd {S : Type*} [CommRing S] {x y : R}
   (σ : R →+* S) (h : x ∣ y) : σ x ∣ σ y := by
 obtain ⟨z,hz⟩ := h
 exact ⟨σ z, by rw [hz,map_mul]⟩
private lemma twist_dvd (q : R) (σ : R →+* R) (hq : σ q = q)
   {r : ℕ} {x : R} (hd : q^r ∣ x) : q^r ∣ σ x := by
 simpa only [map_pow,hq] using ratios_map_dvd σ hd
lemma telescope (q : R) (σ : R →+* R) (hq : σ q=q) (X : ℕ → R)
   (n m : ℕ) (hm : m≤ n)
   (h : ∀ k, 0< k → k≤ n → q^k ∣ X k-σ (X (k-1))) :
   q^(m+1) ∣ X n-twist σ (n-m) (X m) := by
 induction n with
 | zero =>
   have hm' : m=0 := by omega
   simp [hm']
 | succ n ih =>
   by_cases he : m=n+1
   · simp [he]
   have hmn : m≤ n := by omega
   have h₁ := (pow_dvd_pow q (show m+1 ≤ n+1 by omega)).trans (h (n+1) (by omega) (by omega))
   have h₂ := twist_dvd q σ hq (ih hmn (fun k hk hkn => h k hk (by omega)))
   rw [map_sub] at h₂
   rw [show n+1-m=(n-m)+1 by omega,twist_succ]
   convert dvd_add h₁ h₂ using 1
   simp only [Nat.add_sub_cancel]
   ring
variable [Algebra ℤ R]
variable (D : Derivation ℤ R R)
end A329105.OrdinaryRatios
end
section
namespace A329105.PaddedBlocks
open OrdinaryRatios (twist telescope)
open scoped BigOperators
variable {R : Type*} [CommRing R]
def digits (Q : ℕ → R) : ℕ → R
 | 0 => 1
 | n+1 => digits Q n*Q n
def block (σ : R →+* R) (Q : ℕ → R) (n : ℕ) : R :=
 digits Q (n+1) - ∑ j ∈ Finset.range n,
   if hj : j< n then block σ Q j * twist σ (j+1) (digits Q (n-j)) else 0
termination_by n
decreasing_by omega
private lemma cut (σ : R →+* R) (Q : ℕ → R) (n : ℕ) :
   ∑ j ∈ Finset.range n, (if _hj : j< n then block σ Q j * twist σ (j+1) (digits Q (n-j)) else 0) =
     ∑ j ∈ Finset.range n, block σ Q j * twist σ (j+1) (digits Q (n-j)) := by
 apply Finset.sum_congr rfl
 intro j hj
 rw [dif_pos (Finset.mem_range.mp hj)]
lemma block_eq (σ : R →+* R) (Q : ℕ → R) (n : ℕ) :
   block σ Q n = digits Q (n+1) - ∑ j ∈ Finset.range n,
     block σ Q j * twist σ (j+1) (digits Q (n-j)) := by
 rw [block.eq_1,cut]
lemma digits_cut (σ : R →+* R) (Q : ℕ → R) (n : ℕ) (hn : 0 < n) :
   digits Q n = ∑ j ∈ Finset.range n, block σ Q j * twist σ (j+1) (digits Q (n-1-j)) := by
 obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
 rw [Finset.sum_range_succ]
 simp only [Nat.succ_sub_one,Nat.sub_self,digits.eq_1,map_one,mul_one]
 rw [block_eq]
 ring
lemma block_step (σ : R →+* R) (Q : ℕ → R) (n : ℕ) (hn : 0 < n) :
   block σ Q n = ∑ j ∈ Finset.range n,
     block σ Q j * twist σ (j+1) (digits Q (n-1-j)) *
       (Q n - twist σ (j+1) (Q (n-1-j))) := by
 rw [block_eq, digits, digits_cut σ Q n hn,Finset.sum_mul,← Finset.sum_sub_distrib]
 apply Finset.sum_congr rfl
 intro j hj
 have h := Finset.mem_range.mp hj
 have hn' : digits Q (n-j) = digits Q (n-1-j)*Q (n-1-j) := by
   rw [show n-j=(n-1-j)+1 by omega,digits]
 rw [hn',map_mul]
 ring
lemma block_precision (q : R) (σ : R →+* R) (hq : σ q=q) (Q : ℕ → R)
   (hQ : ∀ n>0, q^n ∣ Q n - σ (Q (n-1))) (n : ℕ) : q^n ∣ block σ Q n := by
 induction n using Nat.strong_induction_on with
 | h n ih =>
   by_cases hn : n=0
   · simp [hn]
   rw [block_step σ Q n (Nat.pos_of_ne_zero hn)]
   apply Finset.dvd_sum
   intro j hj
   have hjn := Finset.mem_range.mp hj
   have hd := telescope q σ hq Q n (n-1-j) (by omega) (fun k hk _ => hQ k hk)
   rw [show n - (n-1-j)=j+1 by omega, show n-1-j+1=n-j by omega] at hd
   have hp := mul_dvd_mul (dvd_mul_of_dvd_left (ih j hjn) (twist σ (j+1) (digits Q (n-1-j)))) hd
   rwa [← pow_add,show j+(n-j)=n by omega] at hp
lemma raise_precision (p : ℕ) (hp : p.Prime) (x y : R) (r : ℕ) (hr : 0< r)
   (h : (p:R)^r ∣ x-y) : (p:R)^(r+1) ∣ x^p-y^p := by
 have h₁ : (p:R)^(r+1) ∣ (x-y)^p := by
   apply (pow_dvd_pow (p:R) (show r+1≤ r*p by have := hp.two_le; nlinarith)).trans
   rw [pow_mul]
   exact pow_dvd_pow_of_dvd h p
 have h₂ : (p:R)^(r+1) ∣ (p:R)*(x-y) := by
   rw [pow_succ']
   exact mul_dvd_mul_left _ h
 have he := hp.dvd_add_pow_sub_pow_of_dvd (x-y) y h₁ h₂
 rwa [sub_add_cancel] at he
lemma power_precision (p : ℕ) (hp : p.Prime) (σ : R →+* R) (g : R)
   (hg : (p:R) ∣ g^p-σ g) (n : ℕ) (hn : 0 < n) :
   (p:R)^n ∣ g^(p^n)-σ (g^(p^(n-1))) := by
 obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
 simp only [Nat.succ_sub_one]
 induction k with
 | zero => simpa using hg
 | succ k ih =>
   have he (j : ℕ) : g^(p^(j+1))=(g^(p^j))^p := by rw [pow_succ p j,pow_mul]
   change (p:R)^((k+1)+1) ∣ g^(p^((k+1)+1))-σ (g^(p^(k+1)))
   have h := raise_precision p hp _ _ (k+1) (by omega) (ih (Nat.succ_pos k))
   rwa [← he (k+1),← map_pow,← he k] at h
lemma mul_sub_one (a b : ℕ) (ha : 1≤ a) (hb : 1≤ b) : (a-1)+(b-1)*a=a*b-1 := by
 have hle : a≤ a*b := by simpa only [mul_one] using Nat.mul_le_mul_left a hb
 rw [Nat.sub_mul,one_mul,Nat.mul_comm b a]
 omega
lemma digits_powers (p : ℕ) (hp : 0< p) (f : R) (n : ℕ) :
   digits (fun j => (f^(p-1))^(p^j)) n = f^(p^n-1) := by
 induction n with
 | zero => simp [digits]
 | succ n ih =>
   rw [digits,ih,← pow_mul,← pow_add,pow_succ]
   rw [mul_sub_one _ _ (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero n (Nat.ne_of_gt hp))) hp]
end A329105.PaddedBlocks
end
section
namespace A329105.CuspPrecision
open PowerSeries
open scoped PowerSeries
variable {R : Type*} [CommRing R]
private lemma first_precision (p : ℕ) (hp : p.Prime) (x : R) (n : ℕ) :
   (p:R) ∣ x^(p^n)-1-(x-1)^(p^n) := by
 obtain ⟨z,hz⟩ := exists_add_pow_prime_pow_eq hp (x-1) (1:R) n
 rw [sub_add_cancel,one_pow,mul_one] at hz
 exact ⟨(x-1)*z,by linear_combination hz⟩
private lemma raise_precision (p : ℕ) (hp : p.Prime) (x : R) (r : ℕ) (hr : 0< r)
   (h : (p:R)^r ∣ x-1) : (p:R)^(r+1) ∣ x^p-1 := by
 have h₁ : (p:R)^(r+1) ∣ (x-1)^p := by
   apply (pow_dvd_pow (p:R) (show r+1≤ r*p by have := hp.two_le; nlinarith)).trans
   rw [pow_mul]
   exact pow_dvd_pow_of_dvd h p
 have h₂ : (p:R)^(r+1) ∣ (p:R)*(x-1) := by
   rw [pow_succ']
   exact mul_dvd_mul_left _ h
 have he := hp.dvd_add_pow_sub_pow_of_dvd (x-1) (1:R) h₁ h₂
 rwa [sub_add_cancel,one_pow] at he
lemma nilpotent_precision (p : ℕ) (hp : p.Prime) (x t : R) (d : ℕ)
   (ht : t^(d+1)=0) (hx : t ∣ x-1) (h : ℕ) : (p:R)^h ∣ x^(p^(d+h))-1 := by
 have hbound : d+1 ≤ p^d := by
   clear ht
   induction d with
   | zero => simp
   | succ d ih =>
     rw [pow_succ]
     have := hp.two_le
     nlinarith
 have hzero : (x-1)^(p^d)=0 := by
   obtain ⟨u,hu⟩ := hx
   rw [hu,mul_pow,← Nat.add_sub_of_le hbound,pow_add,ht,zero_mul,zero_mul]
 have hone := first_precision p hp x d
 rw [hzero,sub_zero] at hone
 cases h with
 | zero => simp
 | succ h =>
   induction h with
   | zero =>
     rw [pow_one,Nat.zero_add,pow_succ,pow_mul]
     exact hone.trans (by simpa only [one_pow] using sub_dvd_pow_sub_pow (x^(p^d)) (1:R) p)
   | succ h ih =>
     rw [show d+(h+1+1)=(d+(h+1))+1 by omega,pow_succ p,pow_mul]
     exact raise_precision p hp _ _ (by omega) ih
lemma coeff_power_precision (p : ℕ) (hp : p.Prime) (f psi : R⟦X⟧)
   (h₀ : constantCoeff f=1) (d h : ℕ) :
   (p:R)^h ∣ coeff d ((f^(p^(d+h))-1)*psi) := by
 let I := Ideal.span ({(X:R⟦X⟧)^(d+1)} : Set (R⟦X⟧))
 let q := Ideal.Quotient.mk I
 have ht : (q X)^(d+1)=0 := by
   rw [← map_pow]
   exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
 have hx : (X:R⟦X⟧) ∣ f-1 := by
   rw [X_dvd_iff, map_sub,h₀,map_one,sub_self]
 have hqx : q X ∣ q f-1 := by simpa only [map_sub,map_one] using map_dvd q hx
 obtain ⟨v,hv⟩ := nilpotent_precision p hp (q f) (q X) d ht hqx h
 obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective v
 change q f^(p^(d+h))-1=(p:_)^h*q u at hv
 have hmem : f^(p^(d+h))-1-(↑p:R⟦X⟧)^h*u ∈ I := by
   apply Ideal.Quotient.eq_zero_iff_mem.mp
   change q _=0
   simp only [map_sub,map_pow,map_one,map_mul,map_natCast,hv,sub_self]
 obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp hmem
 have hf : (f^(p^(d+h))-1)*psi = (↑p:R⟦X⟧)^h*(u*psi)+X^(d+1)*(w*psi) := by
   linear_combination psi*hw
 rw [hf,map_add,coeff_X_pow_mul',if_neg (by omega),add_zero]
 rw [← map_natCast C,← map_pow,coeff_C_mul]
 exact dvd_mul_right _ _
open CuspSeries CartierResidue
noncomputable def cuspMoment (n : ℕ) : ℤ⟦X⟧ := ctPS (f^(n-1))
lemma cuspMoment_approx (p : ℕ) (hp : p.Prime) (d h : ℕ) :
   (p:ℤ)^h ∣ coeff d (cuspMoment (p^(d+h)))-coeff d period := by
 have hn : 1≤ p^(d+h) := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
 have hf : f^(p^(d+h))=f^(p^(d+h)-1)*f := by
   rw [← pow_succ,Nat.sub_add_cancel hn]
 have hdiv := coeff_power_precision p hp f psi f_constant d h
 rw [sub_mul,one_mul,hf,mul_assoc,f_mul_psi,mul_one,map_sub] at hdiv
 obtain ⟨z,hz⟩ := hdiv
 have he := congrArg (fun q : Coeff => q.coeff 0) hz
 simp only [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply] at he
 rw [show (p:Coeff)^h=(↑((p:ℤ)^h):Coeff) by push_cast; rfl,coeff_int_mul] at he
 exact ⟨z.coeff 0,by simpa only [cuspMoment,period,coeff_ctPS] using he⟩
lemma cuspMoment_approx_ge (p : ℕ) (hp : p.Prime) (d h n : ℕ) (hn : d+h≤ n) :
   (p:ℤ)^h ∣ coeff d (cuspMoment (p^n))-coeff d period := by
 have hd : d+(n-d)=n := by omega
 rw [←hd]
 exact (pow_dvd_pow (p:ℤ) (by omega : h≤ n-d)).trans (cuspMoment_approx p hp d (n-d))
end A329105.CuspPrecision
end
section
namespace A329105.CartierResidue
open AddMonoidAlgebra
variable {G : Type*} [AddCommGroup G]
noncomputable def dilate {R : Type*} [CommSemiring R] (p : ℕ) :
   AddMonoidAlgebra R G →+* AddMonoidAlgebra R G :=
 AddMonoidAlgebra.mapDomainRingHom R (nsmulAddMonoidHom p)
def select (p : ℕ) (v : G → ℤ) (e : G) : ℤ := v (p • e)
lemma cartierCondition_iff_select (p r : ℕ) (W : XYZ → ℤ) :
   CartierCondition p r W ↔ ∀ s ≤ r, ∀ e : XYZ, (p : ℤ)^s ∣ select (p^s) W e := by
 constructor
 · intro h s hs e
   apply h s hs (p^s • e)
   · change (p : ℤ)^s ∣ (p^s : ℕ) • e.1
     simp
   · change (p : ℤ)^s ∣ (p^s : ℕ) • e.2.1
     simp
   · change (p : ℤ)^s ∣ (p^s : ℕ) • e.2.2
     simp
 · intro h s hs e hx hy hz
   obtain ⟨x, hx⟩ := hx
   obtain ⟨y, hy⟩ := hy
   obtain ⟨z, hz⟩ := hz
   have he : e = (p^s : ℕ) • (x,y,z) := by
     apply Prod.ext
     · change e.1 = (p^s : ℕ) • x
       simpa only [nsmul_eq_mul, Nat.cast_pow] using hx
     · apply Prod.ext
       · change e.2.1 = (p^s : ℕ) • y
         simpa only [nsmul_eq_mul, Nat.cast_pow] using hy
       · change e.2.2 = (p^s : ℕ) • z
         simpa only [nsmul_eq_mul, Nat.cast_pow] using hz
   rw [he]
   exact h s hs (x,y,z)
lemma select_act (p : ℕ) (f : Laurent G) (v : G → ℤ) (e : G) :
   select p (act (dilate p f) v) e = act f (select p v) e := by
 induction f using induction_single_add with
 | hs a c => simp [dilate, mapDomain_single, select, smul_sub]
 | ha f g hf hg => simp only [map_add, select, act_add] at hf hg ⊢; rw [hf, hg]
lemma dilate_frobenius_zmod (p : ℕ) [Fact p.Prime] (f : Laurent G) :
   AddMonoidAlgebra.mapRingHom G (Int.castRingHom (ZMod p)) (f^p) =
     AddMonoidAlgebra.mapRingHom G (Int.castRingHom (ZMod p)) (dilate p f) := by
 have : CharP (AddMonoidAlgebra (ZMod p) G) p :=
   charP_of_injective_algebraMap' (ZMod p) p
 induction f using induction_single_add with
 | hs a c => simp [dilate, mapDomain_single, single_pow, ZMod.pow_card]
 | ha f g hf hg =>
   simp only [map_add, map_pow] at hf hg ⊢
   rw [add_pow_char, hf, hg]
lemma dvd_frobenius_coeff (p : ℕ) (hp : p.Prime) (f : Laurent G) (e : G) :
   (p : ℤ) ∣ (dilate p f - f^p).coeff e := by
 have : Fact p.Prime := ⟨hp⟩
 have he := congrArg (fun f : AddMonoidAlgebra (ZMod p) G => f.coeff e)
   (dilate_frobenius_zmod p f)
 simp only [coeff_mapRingHom, Int.coe_castRingHom] at he
 apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
 simpa only [coeff_sub, Finsupp.sub_apply, Int.cast_sub, sub_eq_zero] using he.symm
@[simp] lemma act_sub_left (f g : Laurent G) (v : G → ℤ) (e : G) :
   act (f-g) v e = act f v e - act g v e := by
 have h := act_add (f-g) g v e
 rw [sub_add_cancel] at h
 omega
open scoped Pointwise
def InBox (f : Laurent XYZ) (r : ℕ) : Prop :=
 ∀ e, f.coeff e ≠ 0 → e.1.natAbs ≤ r ∧ e.2.1.natAbs ≤ r ∧ e.2.2.natAbs ≤ r
lemma InBox.mul {f g : Laurent XYZ} {r s : ℕ} (hf : InBox f r) (hg : InBox g s) :
   InBox (f*g) (r+s) := by
 intro e hne
 have h := support_coeff_mul_subset f g (Finsupp.mem_support_iff.mpr hne)
 obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 h
 obtain ⟨a₁, a₂, a₃⟩ := hf a (Finsupp.mem_support_iff.mp ha)
 obtain ⟨b₁, b₂, b₃⟩ := hg b (Finsupp.mem_support_iff.mp hb)
 exact ⟨(Int.natAbs_add_le _ _).trans (Nat.add_le_add a₁ b₁),
   (Int.natAbs_add_le _ _).trans (Nat.add_le_add a₂ b₂),
   (Int.natAbs_add_le _ _).trans (Nat.add_le_add a₃ b₃)⟩
lemma InBox.pow {f : Laurent XYZ} (h : InBox f 1) (k : ℕ) : InBox (f^k) k := by
 induction k with
 | zero =>
   intro e hn
   by_cases hz : e = 0
   · subst e; simp
   · exfalso
     apply hn
     rw [pow_zero]
     change (single (0 : XYZ) 1 : Laurent XYZ).coeff e = 0
     simp [coeff_single, Ne.symm hz]
 | succ k ih => simpa only [pow_succ] using ih.mul h
lemma select_scalar_of_box {f : Laurent XYZ} {k p : ℕ} (hb : InBox f k) (hk : k < p) :
   select p f.coeff = (single (0 : XYZ) (f.coeff 0) : Laurent XYZ).coeff := by
 classical
 funext e
 by_cases he : e = 0
 · subst e; simp [select]
 · have hh : f.coeff (p • e) = 0 := by
     by_contra hn
     have h := hb (p • e) hn
     change (p • e.1).natAbs ≤ k ∧ (p • e.2.1).natAbs ≤ k ∧ (p • e.2.2).natAbs ≤ k at h
     simp only [nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast] at h
     have hvan : ∀ a : ℤ, p*a.natAbs ≤ k → a = 0 := by
       intro a ha
       by_contra hne
       have h₀ : 1 ≤ a.natAbs := by
         have h₀ : a.natAbs ≠ 0 := fun h₀ => hne (Int.natAbs_eq_zero.mp h₀)
         omega
       have h₁ := Nat.mul_le_mul_left p h₀
       omega
     exact he (Prod.ext (hvan _ h.1) (Prod.ext (hvan _ h.2.1) (hvan _ h.2.2)))
   rw [select, hh]
   simp [coeff_single, Ne.symm he]
end A329105.CartierResidue
end
section
namespace A329105.CartierResidue
open AddMonoidAlgebra
variable {G : Type*} [AddCommGroup G]
def AtMost (w : G →+ ℤ) (b : ℤ) (v : G → ℤ) : Prop :=
 ∀ e, b < w e → v e = 0
lemma AtMost.mono {w : G →+ ℤ} {b c : ℤ} {v : G → ℤ}
   (h : AtMost w b v) (hbc : b ≤ c) : AtMost w c v :=
 fun e he => h e (hbc.trans_lt he)
lemma AtMost.sub {w : G →+ ℤ} {b : ℤ} {v v' : G → ℤ}
   (h : AtMost w b v) (h' : AtMost w b v') : AtMost w b (v-v') := by
 intro e he
 simp [h e he, h' e he]
lemma AtMost.act {w : G →+ ℤ} {a b : ℤ} {f : Laurent G} {v : G → ℤ}
   (hf : AtMost w a f.coeff) (hv : AtMost w b v) : AtMost w (a+b) (act f v) := by
 classical
 intro e he
 apply Finset.sum_eq_zero
 intro t ht
 have hta : w t ≤ a := by
   by_contra! h
   exact (Finsupp.mem_support_iff.mp ht) (hf t h)
 have het : b < w (e-t) := by rw [map_sub]; omega
 change f.coeff t * v (e-t) = 0
 rw [hv _ het, mul_zero]
lemma AtMost.single (w : G →+ ℤ) (t : G) (c : ℤ) :
   AtMost w (w t) (single t c : Laurent G).coeff := by
 classical
 intro e he
 have ht : t ≠ e := by intro h; rw [h] at he; exact (lt_irrefl _ he)
 simp only [coeff_single, Finsupp.single_apply, ht, if_false]
lemma AtMost.one (w : G →+ ℤ) : AtMost w 0 (1 : Laurent G).coeff := by
 change AtMost w 0 (AddMonoidAlgebra.single 0 1 : Laurent G).coeff
 simpa only [map_zero] using AtMost.single w 0 1
lemma AtMost.pow {w : G →+ ℤ} {a : ℤ} {f : Laurent G}
   (hf : AtMost w a f.coeff) (n : ℕ) : AtMost w ((n : ℤ)*a) (f^n).coeff := by
 induction n with
 | zero => simpa only [Nat.cast_zero, zero_mul, pow_zero] using AtMost.one w
 | succ n ih =>
   have h := ih.act hf
   simp only [Nat.cast_succ, add_mul, one_mul, pow_succ]
   exact fun e he => (act_coeff (f^n) f e).symm.trans (h e he)
lemma act_sum_left {ι : Type*} (s : Finset ι) (f : ι → Laurent G) (v : G → ℤ) (e : G) :
   act (∑ i ∈ s, f i) v e = ∑ i ∈ s, act (f i) v e := by
 classical
 induction s using Finset.induction_on with
 | empty => simp [act]
 | @insert a s ha ih => simp [ha, ih]
noncomputable def geomInverse (w : G →+ ℤ) (R : Laurent G) (b : ℤ)
   (v : G → ℤ) (e : G) : ℤ :=
 ∑ i ∈ Finset.range ((b-w e).toNat+1), act (R^i) v e
private lemma geom_term_vanish {w : G →+ ℤ} {R : Laurent G} {b : ℤ} {v : G → ℤ}
   (hR : AtMost w (-1) R.coeff) (hv : AtMost w b v) {e : G} {i : ℕ}
   (hi : b - w e < i) : act (R^i) v e = 0 := by
 apply (hR.pow i).act hv
 omega
lemma geomInverse_truncate {w : G →+ ℤ} {R : Laurent G} {b : ℤ} {v : G → ℤ}
   (hR : AtMost w (-1) R.coeff) (hv : AtMost w b v) {e : G} {n : ℕ}
   (hn : b - w e < n) :
   geomInverse w R b v e = act (∑ i ∈ Finset.range n, R^i) v e := by
 rw [act_sum_left, geomInverse]
 let m := (b-w e).toNat+1
 have hm : b-w e < m := by dsimp [m]; omega
 rcases le_total m n with h | h
 · apply Finset.sum_subset (Finset.range_subset_range.mpr h)
   intro i _ hi
   apply geom_term_vanish hR hv
   have hi' : m ≤ i := by simpa only [Finset.mem_range, not_lt] using hi
   omega
 · symm
   apply Finset.sum_subset (Finset.range_subset_range.mpr h)
   intro i _ hi
   apply geom_term_vanish hR hv
   have hi' : n ≤ i := by simpa only [Finset.mem_range, not_lt] using hi
   omega
lemma geomInverse_bound {w : G →+ ℤ} {R : Laurent G} {b : ℤ} {v : G → ℤ}
   (hR : AtMost w (-1) R.coeff) (hv : AtMost w b v) :
   AtMost w b (geomInverse w R b v) := by
 intro e he
 rw [geomInverse_truncate hR hv (n := 1) (by omega)]
 simp [hv _ he]
lemma act_geomInverse {w : G →+ ℤ} {R : Laurent G} {b : ℤ} {v : G → ℤ}
   (hR : AtMost w (-1) R.coeff) (hv : AtMost w b v) :
   act (1-R) (geomInverse w R b v) = v := by
 classical
 funext e
 let n := (b-w e).toNat+1
 let S : Laurent G := ∑ i ∈ Finset.range n, R^i
 have hn : b-w e < n := by dsimp [n]; omega
 have h0 := (AtMost.one w).sub (hR.mono (by decide : (-1 : ℤ) ≤ 0))
 have htr : act (1-R) (geomInverse w R b v) e = act (1-R) (act S v) e := by
   change (1-R).coeff.sum (fun a c => c * geomInverse w R b v (e-a)) =
     (1-R).coeff.sum (fun a c => c * act S v (e-a))
   apply Finset.sum_congr rfl
   intro a ha
   change (1-R).coeff a * geomInverse w R b v (e-a) = (1-R).coeff a * act S v (e-a)
   congr 1
   have ha' : w a ≤ 0 := by
     by_contra! hh
     exact (Finsupp.mem_support_iff.mp ha) (h0 a hh)
   exact geomInverse_truncate hR hv (show b-w (e-a) < n by rw [map_sub]; omega)
 rw [htr, ← act_mul, mul_comm (1-R) S, show S*(1-R)=1-R^n from geom_sum_mul_neg R n,
   act_sub_left, act_one, geom_term_vanish hR hv hn, sub_zero]
lemma bounded_solution_unique {w : G →+ ℤ} {R : Laurent G} {b : ℤ} {v : G → ℤ}
   (hR : AtMost w (-1) R.coeff) (hv : AtMost w b v)
   (h0 : act (1-R) v = 0) : v = 0 := by
 have h : ∀ e, v e = act R v e := by
   intro e
   have he := congrFun h0 e
   rw [act_sub_left, act_one, Pi.zero_apply] at he
   omega
 have hn : ∀ n : ℕ, ∀ e, v e = act (R^n) v e := by
   intro n
   induction n with
   | zero => simp
   | succ n ih =>
     intro e
     rw [pow_succ, act_mul, show act R v = v from (funext h).symm]
     exact ih e
 funext e
 let n := (b-w e).toNat+1
 rw [hn n e, geom_term_vanish hR hv (show b-w e < n by dsimp [n]; omega)]
 rfl
def Bounded (w : G →+ ℤ) (v : G → ℤ) : Prop := ∃ b, AtMost w b v
lemma Bounded.sub {w : G →+ ℤ} {v v' : G → ℤ}
   (hv : Bounded w v) (hv' : Bounded w v') : Bounded w (v-v') := by
 obtain ⟨a, ha⟩ := hv
 obtain ⟨b, hb⟩ := hv'
 exact ⟨max a b, (ha.mono (le_max_left ..)).sub (hb.mono (le_max_right ..))⟩
structure MonicVertex (w : G →+ ℤ) (F : Laurent G) where
 u : G
 R : Laurent G
 lower : AtMost w (-1) R.coeff
 factor : F = single u 1 * (1-R)
noncomputable def MonicVertex.of_top (w : G →+ ℤ) (F : Laurent G) (u : G)
   (hu : F.coeff u = 1) (htop : ∀ e, w u ≤ w e → e ≠ u → F.coeff e = 0) :
   MonicVertex w F := by
 classical
 let R : Laurent G := 1 - single (-u) 1 * F
 refine ⟨u, R, ?_, ?_⟩
 · intro e he
   have hprod : (single (-u) 1 * F).coeff e = F.coeff (u+e) := by
     rw [coeff_single_mul_apply, neg_neg, one_mul]
   change (1 - single (-u) 1 * F).coeff e = 0
   rw [coeff_sub, Finsupp.sub_apply, hprod]
   change (single 0 1 : Laurent G).coeff e - _ = 0
   by_cases hz : e = 0
   · subst e; simp [hu]
   · rw [show F.coeff (u+e) = 0 from htop _ (by rw [map_add]; omega) (by simpa using hz)]
     simp [coeff_single, Ne.symm hz]
 · dsimp [R]
   rw [sub_sub_cancel, ← mul_assoc, single_mul_single, add_neg_cancel, one_mul]
   change F = 1*F
   rw [one_mul]
lemma Bounded.coeff (w : G →+ ℤ) (F : Laurent G) : Bounded w F.coeff := by
 classical
 refine ⟨(∑ e ∈ F.coeff.support, (w e).natAbs : ℕ), ?_⟩
 intro e he
 by_contra hn
 have h := Finset.single_le_sum (f := fun a => (w a).natAbs)
   (fun a _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hn)
 omega
lemma Bounded.act {w : G →+ ℤ} {v : G → ℤ} (f : Laurent G) (hv : Bounded w v) :
   Bounded w (act f v) := by
 obtain ⟨a, ha⟩ := Bounded.coeff w f
 obtain ⟨b, hb⟩ := hv
 exact ⟨a+b, ha.act hb⟩
lemma MonicVertex.solve {w : G →+ ℤ} {F : Laurent G}
   (hF : MonicVertex w F) {v : G → ℤ} (hv : Bounded w v) :
   ∃ V, Bounded w V ∧ act F V = v := by
 let T : Laurent G := single (-hF.u) 1
 obtain ⟨b, hb⟩ := hv.act T
 refine ⟨geomInverse w hF.R b (act T v), ⟨b, geomInverse_bound hF.lower hb⟩, ?_⟩
 funext e
 calc
   act F (geomInverse w hF.R b (act T v)) e =
       act (single hF.u 1 * (1-hF.R)) (geomInverse w hF.R b (act T v)) e :=
     congrArg (fun Q => act Q (geomInverse w hF.R b (act T v)) e) hF.factor
   _ = v e := by
     rw [act_mul, act_geomInverse hF.lower hb, ← act_mul]
     simp [T, single_mul_single]
lemma MonicVertex.cancel_dvd {w : G →+ ℤ} {F : Laurent G}
   (hF : MonicVertex w F) {v : G → ℤ} (hv : Bounded w v) (m : ℤ)
   (hd : ∀ e, m ∣ act F v e) : ∀ e, m ∣ v e := by
 let S := act (1-hF.R) v
 have hS : ∀ e, m ∣ S e := by
   intro e
   have h := hd (e+hF.u)
   have he := congrArg (fun Q => act Q v (e+hF.u)) hF.factor
   rw [act_mul, act_single, one_mul, add_sub_cancel_right] at he
   rw [he] at h
   exact h
 obtain ⟨a, ha⟩ := hv.act (1-hF.R)
 let V := geomInverse w hF.R a S
 have hV : Bounded w V := ⟨a, geomInverse_bound hF.lower ha⟩
 have hvV : Bounded w (v-V) := hv.sub hV
 have hV0 : act (1-hF.R) (v-V) = 0 := by
   funext e
   rw [act_sub_right, show act (1-hF.R) V = S from act_geomInverse hF.lower ha]
   exact sub_self _
 obtain ⟨b, hb⟩ := hvV
 have hv' : v = V := sub_eq_zero.mp (bounded_solution_unique hF.lower hb hV0)
 intro e
 rw [hv', show V e = geomInverse w hF.R a S e from rfl, geomInverse]
 exact Finset.dvd_sum fun n _ => dvd_act_of_pointwise (hF.R^n) S e m hS
lemma MonicVertex.solve_pow {w : G →+ ℤ} {F : Laurent G}
   (hF : MonicVertex w F) {v : G → ℤ} (hv : Bounded w v) (k : ℕ) :
   ∃ V, Bounded w V ∧ act (F^k) V = v := by
 induction k with
 | zero => exact ⟨v, hv, by funext e; simp⟩
 | succ k ih =>
   obtain ⟨V, hV, hk⟩ := ih
   obtain ⟨Z,hZ,hz⟩ := hF.solve hV
   exact ⟨Z, hZ, by funext e; rw [pow_succ, act_mul, hz, hk]⟩
lemma MonicVertex.cancel_pow_dvd {w : G →+ ℤ} {F : Laurent G}
   (hF : MonicVertex w F) {v : G → ℤ} (hv : Bounded w v) (m : ℤ) (k : ℕ)
   (hd : ∀ e, m ∣ act (F^k) v e) : ∀ e, m ∣ v e := by
 induction k with
 | zero => simpa only [pow_zero, act_one] using hd
 | succ k ih =>
   have h : ∀ e, m ∣ act F (act (F^k) v) e := by
     intro e
     rw [← act_mul, ← pow_succ']
     exact hd e
   exact ih (hF.cancel_dvd (hv.act _) m h)
end A329105.CartierResidue
end
section
namespace A329105.CartierResidue
open AddMonoidAlgebra
open scoped BigOperators
variable {G : Type*} [AddCommGroup G]
noncomputable def pole {w : G →+ ℤ} {F : Laurent G} (hF : MonicVertex w F)
   (k : ℕ) (H : Laurent G) : G → ℤ :=
 Classical.choose (hF.solve_pow (Bounded.coeff w H) k)
lemma pole_bounded {w : G →+ ℤ} {F : Laurent G} (hF : MonicVertex w F)
   (k : ℕ) (H : Laurent G) : Bounded w (pole hF k H) :=
 (Classical.choose_spec (hF.solve_pow (Bounded.coeff w H) k)).1
@[simp] lemma act_pole {w : G →+ ℤ} {F : Laurent G} (hF : MonicVertex w F)
   (k : ℕ) (H : Laurent G) : act (F^k) (pole hF k H) = H.coeff :=
 (Classical.choose_spec (hF.solve_pow (Bounded.coeff w H) k)).2
lemma act_pole_of_le {w : G →+ ℤ} {F : Laurent G} (hF : MonicVertex w F)
   {k n : ℕ} (hkn : k ≤ n) (H : Laurent G) :
   act (F^n) (pole hF k H) = (F^(n-k)*H).coeff := by
 funext e
 have he : F^n = F^(n-k)*F^k := by rw [← pow_add, Nat.sub_add_cancel hkn]
 rw [he, act_mul, act_pole, act_coeff]
lemma Bounded.select {w : G →+ ℤ} {v : G → ℤ} (h : Bounded w v) {p : ℕ} (hp : 0 < p) :
   Bounded w (select p v) := by
 obtain ⟨b,hb⟩ := h
 refine ⟨max b 0, fun e he => hb _ ?_⟩
 rw [map_nsmul, nsmul_eq_mul]
 have he0 : 0 ≤ w e := (le_max_right b 0).trans he.le
 have hep : 1 ≤ (p:ℤ) := by exact_mod_cast hp
 exact ((le_max_left b 0).trans_lt he).trans_le (by
   simpa using mul_le_mul_of_nonneg_right hep he0)
lemma Bounded.sum {ι : Type*} (s : Finset ι) {w : G →+ ℤ} (f : ι → G → ℤ)
   (hf : ∀ i ∈ s, Bounded w (f i)) : Bounded w (∑ i ∈ s, f i) := by
 classical
 induction s using Finset.induction_on with
 | empty => exact ⟨0, by simp [AtMost]⟩
 | @insert a s ha ih =>
   rw [Finset.sum_insert ha]
   obtain ⟨b,hb⟩ := hf a (Finset.mem_insert_self _ _)
   obtain ⟨c,hc⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
   refine ⟨max b c, fun e he => ?_⟩
   simp only [Pi.add_apply, hb e ((le_max_left b c).trans_lt he),
     hc e ((le_max_right b c).trans_lt he), zero_add]
lemma Bounded.const_mul {w : G →+ ℤ} {v : G → ℤ} (h : Bounded w v) (c : ℤ) :
   Bounded w (fun e => c * v e) := by
 obtain ⟨b,hb⟩ := h
 exact ⟨b, fun e he => by change c*v e = 0; rw [hb e he, mul_zero]⟩
lemma act_sum_right {ι : Type*} (s : Finset ι) (f : Laurent G) (v : ι → G → ℤ) (e : G) :
   act f (∑ i ∈ s, v i) e = ∑ i ∈ s, act f (v i) e := by
 classical
 induction s using Finset.induction_on with
 | empty => simp [act]
 | @insert a s ha ih => simp only [Finset.sum_insert ha, act_add_right, ih]
lemma coeff_select_poly (p : ℕ) (hp : p ≠ 0) : Function.Injective (fun e : XYZ => p • e) := by
 intro a b hab
 rcases a with ⟨a₁,a₂,a₃⟩
 rcases b with ⟨b₁,b₂,b₃⟩
 have hx : p • a₁ = p • b₁ := congrArg Prod.fst hab
 have hy : p • a₂ = p • b₂ := congrArg (fun e : XYZ => e.2.1) hab
 have hz : p • a₃ = p • b₃ := congrArg (fun e : XYZ => e.2.2) hab
 simp only [nsmul_eq_mul] at hx hy hz
 have hpn : (p:ℤ) ≠ 0 := by exact_mod_cast hp
 exact Prod.ext (mul_left_cancel₀ hpn hx) (Prod.ext (mul_left_cancel₀ hpn hy) (mul_left_cancel₀ hpn hz))
noncomputable def stride (p : ℕ) (hp : p ≠ 0) (f : Laurent XYZ) : Laurent XYZ :=
 ofCoeff (Finsupp.comapDomain (fun e => p • e) f.coeff (coeff_select_poly p hp).injOn)
@[simp] lemma stride_coeff (p : ℕ) (hp : p ≠ 0) (f : Laurent XYZ) :
   (stride p hp f).coeff = select p f.coeff := rfl
lemma InBox.stride {p m : ℕ} (hp : 0 < p) (hm : 0 < m) {F : Laurent XYZ}
   (hb : InBox F (p*m-1)) : InBox (stride p hp.ne' F) (m-1) := by
 intro e he
 have hh := hb (p • e) he
 change (p • e.1).natAbs ≤ p*m-1 ∧ (p • e.2.1).natAbs ≤ p*m-1 ∧
   (p • e.2.2).natAbs ≤ p*m-1 at hh
 simp only [nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast] at hh
 have bound : ∀ a : ℕ, p*a ≤ p*m-1 → a ≤ m-1 := by
   intro a ha
   by_contra! h
   have hl := Nat.mul_le_mul_left p (show m ≤ a by omega)
   have hp0 : 0 < p*m := Nat.mul_pos hp hm
   omega
 exact ⟨bound _ hh.1, bound _ hh.2.1, bound _ hh.2.2⟩
noncomputable def correction (p : ℕ) (F : Laurent G) : Laurent G :=
 ofCoeff ((dilate p F - F^p).coeff.mapRange (fun c => c/(p:ℤ)) (by simp))
lemma correction_eq (p : ℕ) (hp : p.Prime) (F : Laurent G) :
   F^p = dilate p F - ((p:ℤ) : Laurent G)*correction p F := by
 ext e
 have hd := dvd_frobenius_coeff p hp F e
 have hh : (correction p F).coeff e = (dilate p F - F^p).coeff e / (p:ℤ) :=
   Finsupp.mapRange_apply (hf := by simp)
 simp only [coeff_sub, Finsupp.sub_apply, coeff_int_mul, hh] at hd ⊢
 rw [Int.mul_ediv_cancel' hd]
 ring
def shiftSum {l r : ℕ} (a : Fin l → Fin r) : ℕ := ∑ i, (a i).val
lemma shiftSum_le {l r : ℕ} (a : Fin l → Fin r) : shiftSum a ≤ l*(r-1) := by
 unfold shiftSum
 simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ : Fin l => r-1)
   (fun i _ => show (a i).val ≤ r-1 by have := (a i).isLt; omega)
lemma homogeneous_geom_pow {R : Type*} [CommRing R] (T D : R) (l r : ℕ) :
   (∑ i : Fin r, T^(i.val)*D^(r-1-i.val))^l =
     ∑ a : Fin l → Fin r, T^(shiftSum a)*D^(l*(r-1)-shiftSum a) := by
 rw [Fintype.sum_pow]
 apply Finset.sum_congr rfl
 intro a _
 simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, shiftSum]
 have hsum : (∑ i, (r-1-(a i).val)) = l*(r-1) - (∑ i, (a i).val) := by
   rw [Finset.sum_tsub_distrib]
   · simp
   · intro i _; have := (a i).isLt; omega
 rw [hsum]
lemma dvd_act_polynomial (m : ℤ) (R : Laurent G) (V : G → ℤ) (e : G)
   (h : (m : Laurent G) ∣ R) : m ∣ act R V e := by
 obtain ⟨Q,hQ⟩ := h
 rw [hQ, ← zsmul_eq_mul, act_zsmul_left]
 exact dvd_mul_right _ _
lemma pole_cartier_expansion {w : XYZ →+ ℤ} {F : Laurent XYZ} (hF : MonicVertex w F)
   (p : ℕ) (hp : p.Prime) (k l r : ℕ) (hkl : k ≤ p*l) (hr : 0 < r)
   (H : Laurent XYZ) (e : XYZ) :
   (p : ℤ)^r ∣ select p (pole hF k H) e -
     ∑ a : Fin l → Fin r, (p : ℤ)^(shiftSum a) *
       pole hF (l+shiftSum a)
         (stride p hp.ne_zero (correction p F ^ shiftSum a * (F^(p*l-k)*H))) e := by
 classical
 let D := dilate p F
 let E := correction p F
 let T : Laurent XYZ := ((p:ℤ):Laurent XYZ)*E
 let A := F^(p*l-k)*H
 let n := l*(r-1)
 let N := l+n
 let S : Laurent XYZ := ∑ i : Fin r, T^(i.val)*D^(r-1-i.val)
 let V := pole hF k H
 let term (a : Fin l → Fin r) : XYZ → ℤ :=
   fun e => (p : ℤ)^shiftSum a * pole hF (l+shiftSum a)
     (stride p hp.ne_zero (E^shiftSum a*A)) e
 let W : XYZ → ℤ := ∑ a, term a
 have hDN : N = r*l := by
   dsimp [N,n]
   rw [Nat.add_comm l, ← Nat.mul_succ, show (r-1).succ=r by omega, Nat.mul_comm]
 have hSt : (D-T)*S = D^r-T^r := by
   dsimp only [S]
   rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => T^i*D^(r-1-i))]
   exact (Commute.all T D).mul_neg_geom_sum₂ r
 have hfd : ((↑((p:ℤ)^r)) : Laurent XYZ) ∣ D^N - (F^(p*l))*S^l := by
   rw [hDN, pow_mul D, pow_mul F p l, correction_eq p hp F, ← mul_pow, hSt]
   apply Dvd.dvd.trans _ ((Commute.all (D^r) (D^r-T^r)).sub_dvd_pow_sub_pow l)
   rw [sub_sub_cancel, show T^r = ((↑((p:ℤ)^r)) : Laurent XYZ)*E^r from by
     simp [T, mul_pow]]
   exact dvd_mul_right _ _
 have hnum : ∀ x, (p : ℤ)^r ∣ act (D^N) V x - (S^l*A).coeff x := by
   intro x
   have hh := dvd_act_polynomial _ _ V x hfd
   rw [act_sub_left, mul_comm (F^(p*l)) (S^l), act_mul, act_pole_of_le hF hkl H,
     act_coeff] at hh
   exact hh
 have hb : Bounded w (select p V - W) :=
   ((pole_bounded hF k H).select hp.pos).sub (Bounded.sum Finset.univ term (fun a _ =>
     (pole_bounded hF _ _).const_mul _))
 have hd : ∀ x, (p : ℤ)^r ∣ act (F^N) (select p V - W) x := by
   intro x
   have h := hnum (p • x)
   have hL : act (D^N) V (p • x) = act (F^N) (select p V) x := by
     change select p (act ((dilate p F)^N) V) x = _
     rw [← map_pow, select_act]
   have hR : (S^l*A).coeff (p • x) = act (F^N) W x := by
     change (S^l*A).coeff (p • x) = act (F^N) (∑ a, term a) x
     have hS : S^l = ∑ a : Fin l → Fin r, T^(shiftSum a)*D^(n-shiftSum a) :=
       homogeneous_geom_pow T D l r
     rw [hS, Finset.sum_mul, coeff_sum,
       Finsupp.finsetSum_apply, act_sum_right]
     apply Finset.sum_congr rfl
     intro a _
     let j := shiftSum a
     have hj : j ≤ n := shiftSum_le a
     have hjN : l+j ≤ N := by dsimp [N]; omega
     have heN : N-(l+j)=n-j := by dsimp [N]; omega
     have hrearrange : T^j*D^(n-j)*A =
         ((↑((p:ℤ)^j)) : Laurent XYZ)*(D^(n-j)*(E^j*A)) := by
       simp only [T, mul_pow, Int.cast_pow]
       ring
     change (T^j*D^(n-j)*A).coeff (p • x) =
       act (F^N) (fun y => (p:ℤ)^j*pole hF (l+j) (stride p hp.ne_zero (E^j*A)) y) x
     rw [hrearrange, coeff_int_mul, ← act_coeff, act_int_mul, act_pole_of_le hF hjN,
       heN, ← act_coeff, stride_coeff]
     congr 1
     change select p (act ((dilate p F)^(n-j)) (E^j*A).coeff) x = _
     rw [← map_pow, select_act]
   rwa [hL, hR, ← act_sub_right] at h
 have h := hF.cancel_pow_dvd hb ((p:ℤ)^r) N hd e
 simpa only [Pi.sub_apply, V, W, Finset.sum_apply, term, E, A] using h
end A329105.CartierResidue
end
section
namespace A329105.CartierResidue
open AddMonoidAlgebra
open scoped BigOperators
variable {w : XYZ →+ ℤ} {F : Laurent XYZ}
lemma InBox.pow_support {f : Laurent XYZ} {a : ℕ} (h : InBox f a) (k : ℕ) :
   InBox (f^k) (k*a) := by
 induction k with
 | zero => simpa only [zero_mul, pow_zero] using InBox.pow (f := (0 : Laurent XYZ)) (by
     intro e he
     exact (he (by rfl)).elim) 0
 | succ k ih => simpa only [pow_succ, Nat.succ_mul] using ih.mul h
lemma InBox.sub {f g : Laurent XYZ} {r : ℕ} (hf : InBox f r) (hg : InBox g r) :
   InBox (f-g) r := by
 intro e he
 by_cases h : f.coeff e = 0
 · apply hg
   intro h'
   apply he
   rw [coeff_sub, Finsupp.sub_apply, h, h', sub_zero]
 · exact hf e h
lemma InBox.dilate {f : Laurent XYZ} {p a : ℕ} (hp : p ≠ 0) (h : InBox f a) :
   InBox (dilate p f) (p*a) := by
 intro e he
 let E : XYZ ↪ XYZ := ⟨fun e => p • e, coeff_select_poly p hp⟩
 have he' : e ∈ (f.coeff.mapDomain E).support := Finsupp.mem_support_iff.mpr he
 rw [Finsupp.support_mapDomain_embedding] at he'
 obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp he'
 obtain ⟨h₁,h₂,h₃⟩ := h u (Finsupp.mem_support_iff.mp hu)
 change (p • u.1).natAbs ≤ p*a ∧ (p • u.2.1).natAbs ≤ p*a ∧ (p • u.2.2).natAbs ≤ p*a
 simp only [nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
 exact ⟨Nat.mul_le_mul_left p h₁, Nat.mul_le_mul_left p h₂, Nat.mul_le_mul_left p h₃⟩
lemma InBox.correction {f : Laurent XYZ} {p : ℕ} (hp : p ≠ 0) (h : InBox f 1) :
   InBox (correction p f) p := by
 intro e he
 have hD : InBox (CartierResidue.dilate p f) p := by simpa only [mul_one] using h.dilate hp
 have hd := hD.sub (h.pow p)
 apply hd
 intro he'
 apply he
 change ((CartierResidue.dilate p f - f^p).coeff.mapRange (fun c => c/(p:ℤ)) (by simp) : XYZ →₀ ℤ) e = 0
 rw [Finsupp.mapRange_apply, he', Int.zero_ediv]
lemma lift_numerator_box {p k l j : ℕ} (hp : p.Prime) (hk : 0 < k) (hl : 0 < l)
   (hkl : k ≤ p*l) (hf : InBox F 1) {H : Laurent XYZ} (hH : InBox H (k-1)) :
   InBox (stride p hp.ne_zero (correction p F^j * (F^(p*l-k)*H))) (l+j-1) := by
 apply InBox.stride hp.pos (by omega)
 have hb := ((hf.correction hp.ne_zero).pow_support j).mul ((hf.pow (p*l-k)).mul hH)
 rw [Nat.mul_add]
 have he : j*p+(p*l-k+(k-1)) = p*l+p*j-1 := by
   rw [Nat.mul_comm j p]
   omega
 rwa [← he]
def poleWeight (k : ℕ) : ℕ := (k-1)/3
def firstPole (p k : ℕ) : ℕ := (k-1)/p+1
lemma firstPole_bound {p k : ℕ} (hp : 0 < p) (hk : 0 < k) : k ≤ p*firstPole p k := by
 have hd := Nat.mod_add_div (k-1) p
 have hm := Nat.mod_lt (k-1) hp
 unfold firstPole
 rw [Nat.mul_add, mul_one]
 omega
lemma firstPole_pos (p k : ℕ) : 0 < firstPole p k := Nat.succ_pos _
lemma weight_large_pole {p k : ℕ} (hp : 3 ≤ p) (hl : 1 < firstPole p k) :
   poleWeight (firstPole p k) + 1 ≤ poleWeight k := by
 have h := Nat.div_mul_le_self (k-1) p
 have h' := Nat.mul_le_mul_left ((k-1)/p) hp
 unfold firstPole at hl ⊢
 unfold poleWeight
 omega
lemma weight_correction {p k j : ℕ} (hp : 3 ≤ p) (hk : 0 < k) (hj : 0 < j) :
   poleWeight (firstPole p k+j) + 1 ≤ j+poleWeight k := by
 have h := Nat.div_mul_le_self (k-1) p
 have h' := Nat.mul_le_mul_left ((k-1)/p) hp
 rcases Nat.eq_or_lt_of_le hk with h₁ | h₂
 · subst k
   simp [firstPole, poleWeight]
   omega
 · have hl : firstPole p k + 1 ≤ k := by unfold firstPole; omega
   unfold poleWeight
   omega
lemma weight_low_remainder {j : ℕ} (hj : 2 ≤ j) : poleWeight (1+j)+2 ≤ j := by
 unfold poleWeight
 omega
lemma pole_eq {hF : MonicVertex w F} {k : ℕ} {H : Laurent XYZ} {V : XYZ → ℤ}
   (hV : Bounded w V) (he : act (F^k) V = H.coeff) : V = pole hF k H := by
 have hb := hV.sub (pole_bounded hF k H)
 have hd : ∀ e, (0:ℤ) ∣ act (F^k) (V-pole hF k H) e := by
   intro e
   rw [act_sub_right, he, act_pole, sub_self]
 funext e
 exact sub_eq_zero.mp (zero_dvd_iff.mp (hF.cancel_pow_dvd hb 0 k hd e))
lemma pole_const_mul (hF : MonicVertex w F) (k : ℕ) (H : Laurent XYZ) (z : ℤ) :
   pole hF k ((z : Laurent XYZ)*H) = fun e => z * pole hF k H e := by
 symm
 apply pole_eq ((pole_bounded hF k H).const_mul z)
 funext e
 rw [act_int_mul, act_pole, coeff_int_mul]
lemma pole_over_one (hF : MonicVertex w F) : pole hF 2 F = pole hF 1 1 := by
 symm
 apply pole_eq (pole_bounded hF 1 1)
 simpa using act_pole_of_le hF (by decide : 1≤ 2) (1 : Laurent XYZ)
end A329105.CartierResidue
end
section
namespace A329105.CuspMomentCuts
open PowerSeries CartierResidue CuspSeries PaddedBlocks OrdinaryRatios
open scoped PowerSeries
noncomputable section
abbrev L := Coeff⟦X⟧
def sigma (p : ℕ) (hp : p≠0) : L →+* L := (PowerSeries.map (dilate (G:=XYZ) p)).comp (PowerSeries.expand p hp).toRingHom
def tau (p : ℕ) (hp : p≠0) : ℤ⟦X⟧ →+* ℤ⟦X⟧ := (PowerSeries.expand p hp).toRingHom
lemma coeff_sigma (p : ℕ) (hp : p≠0) (f : L) (n : ℕ) :
   coeff n (sigma p hp f)=if p∣n then dilate p (coeff (n/p) f) else 0 := by
 change coeff n (PowerSeries.map (dilate p) (PowerSeries.expand p hp f))=_
 rw [coeff_map,coeff_expand]
 split_ifs <;> simp
private lemma map_twice {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
   (r : A→+*B) (s : B→+*C) (f : A⟦X⟧) :
   PowerSeries.map s (PowerSeries.map r f)=PowerSeries.map (s.comp r) f := by
 apply PowerSeries.ext
 intro n
 simp only [PowerSeries.coeff_map,RingHom.comp_apply]
lemma sigma_mul (p q : ℕ) (hp : p≠0) (hq : q≠0) (f : L) :
   sigma p hp (sigma q hq f)=sigma (p*q) (Nat.mul_ne_zero hp hq) f := by
 have hd : (dilate (G:=XYZ) (R:=ℤ) p).comp (dilate q)=dilate (p*q) := by
   apply RingHom.ext
   intro F
   induction F using induction_single_add with
   | hs e c => simp [dilate,AddMonoidAlgebra.mapDomain_single,smul_smul,mul_assoc]
   | ha f g hf hg => simp only [map_add,hf,hg]
 change PowerSeries.map (dilate p) (PowerSeries.expand p hp (PowerSeries.map (dilate q) (PowerSeries.expand q hq f)))=_
 rw [← PowerSeries.map_expand,← PowerSeries.expand_mul,map_twice,hd]
 rfl
lemma twist_sigma (p : ℕ) (hp : p≠0) (n : ℕ) (f : L) :
   twist (sigma p hp) n f=sigma (p^n) (pow_ne_zero n hp) f := by
 induction n with
 | zero =>
   simp only [twist_zero,pow_zero]
   have he : dilate (G:=XYZ) (R:=ℤ) 1=RingHom.id Coeff := by
     apply RingHom.ext
     intro F
     induction F using induction_single_add with
     | hs e c => simp [dilate,AddMonoidAlgebra.mapDomain_single]
     | ha f g hf hg => simp only [map_add,hf,hg]
   simp [sigma,he,PowerSeries.map_id]
 | succ n ih =>
   rw [twist_succ,ih,sigma_mul]
   simp only [pow_succ' p n]
lemma twist_tau (p : ℕ) (hp : p≠0) (n : ℕ) (f : ℤ⟦X⟧) :
   twist (tau p hp) n f=tau (p^n) (pow_ne_zero n hp) f := by
 induction n with
 | zero => simp [tau,PowerSeries.expand_one_apply]
 | succ n ih =>
   rw [twist_succ,ih]
   change PowerSeries.expand p hp (PowerSeries.expand (p^n) (pow_ne_zero n hp) f)=_
   rw [← PowerSeries.expand_mul]
   simp only [tau, pow_succ' p n,AlgHom.toRingHom_eq_coe]
   rfl
def Bounded (f : L) (r : ℕ) := ∀ n : ℕ, InBox (coeff n f) r
private lemma box_zero (r : ℕ) : InBox (0:Coeff) r := by intro e he; exact (he rfl).elim
private lemma box_add (a b : Coeff) (r : ℕ) (ha : InBox a r) (hb : InBox b r) : InBox (a+b) r := by
 intro e he
 by_cases hn : a.coeff e=0
 · apply hb
   intro H
   exact he (by simp [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hn,H])
 · exact ha e hn
private lemma box_sum {ι : Type*} (s : Finset ι) (g : ι → Coeff) (r : ℕ)
   (h : ∀ i∈s, InBox (g i) r) : InBox (∑ i∈s,g i) r := by
 classical
 induction s using Finset.induction_on with
 | empty => simpa only [Finset.sum_empty] using box_zero r
 | @insert j s hj ih =>
   rw [Finset.sum_insert hj]
   exact box_add _ _ _ (h _ (Finset.mem_insert_self ..)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
lemma Bounded.one : Bounded (1:L) 0 := by
 intro n
 rw [coeff_one]
 split_ifs <;> rename_i h
 · exact InBox.pow (f:=(0:Coeff)) (box_zero 1) 0
 · exact box_zero 0
lemma Bounded.sub {f g : L} {r : ℕ} (hf : Bounded f r) (hg : Bounded g r) : Bounded (f-g) r := by
 intro n; rw [map_sub]; exact (hf n).sub (hg n)
lemma Bounded.mul {f g : L} {r s : ℕ} (hf : Bounded f r) (hg : Bounded g s) : Bounded (f*g) (r+s) := by
 intro n
 rw [coeff_mul]
 exact box_sum _ _ _ (fun i _ => (hf i.1).mul (hg i.2))
lemma Bounded.pow {f : L} (hf : Bounded f 1) (k : ℕ) : Bounded (f^k) k := by
 induction k with
 | zero => simpa only [pow_zero] using Bounded.one
 | succ k ih => simpa only [pow_succ] using ih.mul hf
lemma Bounded.sigma {f : L} {r : ℕ} (hf : Bounded f r) (p : ℕ) (hp : p≠0) : Bounded (sigma p hp f) (p*r) := by
 intro n
 rw [coeff_sigma]
 split_ifs
 · exact (hf (n/p)).dilate hp
 · exact box_zero _
lemma Bounded.sum {ι : Type*} (s : Finset ι) (g : ι → L) (r : ℕ)
   (h : ∀ i∈s, Bounded (g i) r) : Bounded (∑ i∈s,g i) r := by
 intro n
 rw [map_sum]
 exact box_sum _ _ _ (fun i hi => h i hi n)
private lemma ct_cut_poly (p k : ℕ) (hk : k< p) {f g : Coeff} (hf : InBox f k) :
   (f*dilate p g).coeff 0=f.coeff 0*g.coeff 0 := by
 have h : act (dilate p g) f.coeff 0=act g (select p f.coeff) 0 := by
   simpa only [select,smul_zero] using select_act p g f.coeff 0
 rw [select_scalar_of_box hf hk,act_coeff,act_coeff,AddMonoidAlgebra.coeff_mul_single_apply,neg_zero,add_zero] at h
 simpa only [mul_comm] using h
lemma ct_cut (p k : ℕ) (hp : p≠0) (hk : k< p) {f : L} (hf : Bounded f k) (g : L) :
   ctPS (f*sigma p hp g)=ctPS f*tau p hp (ctPS g) := by
 ext n
 rw [coeff_ctPS]
 change ctCoeff (coeff n (f*sigma p hp g))=_
 rw [coeff_mul,coeff_mul,map_sum]
 apply Finset.sum_congr rfl
 intro i _
 rw [coeff_ctPS]
 change ((coeff i.1 f)*(coeff i.2 (sigma p hp g))).coeff 0 =
   ((coeff i.1 f).coeff 0)*coeff i.2 (PowerSeries.expand p hp (ctPS g))
 rw [coeff_sigma,coeff_expand]
 split_ifs
 · rw [ct_cut_poly p k hk (hf i.1),coeff_ctPS]
 · simp
private lemma padded_index (p a b : ℕ) (hp : 0< p) :
   (p^a-1)+p^a*(p^b-1)=p^(a+b)-1 := by
 rw [pow_add,Nat.mul_sub,mul_one]
 have hp0 : 1≤ p^a := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Nat.ne_of_gt hp))
 have hle : p^a≤ p^a*p^b := by
   have hb : 1≤ p^b := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Nat.ne_of_gt hp))
   simpa only [mul_one] using Nat.mul_le_mul_left (p^a) hb
 omega
abbrev low (p : ℕ) (f : L) := fun j => (f^(p-1))^(p^j)
lemma block_bound (p : ℕ) (hp : 0< p) (f : L) (hf : Bounded f 1) (n : ℕ) :
   Bounded (block (sigma p (Nat.ne_of_gt hp)) (low p f) n) (p^(n+1)-1) := by
 induction n using Nat.strong_induction_on with
 | h n ih =>
   rw [block_eq,digits_powers p hp]
   apply (hf.pow _).sub
   apply Bounded.sum
   intro j hj
   have jn := Finset.mem_range.mp hj
   rw [twist_sigma,digits_powers p hp]
   have hb := (ih j jn).mul (Bounded.sigma (hf.pow (p^(n-j)-1)) (p^(j+1)) (pow_ne_zero (j+1) (Nat.ne_of_gt hp)))
   rwa [padded_index p (j+1) (n-j) hp,show j+1+(n-j)=n+1 by omega] at hb
lemma ct_dvd {m : ℤ} {f : L} (hf : (m:L) ∣ f) : (m:ℤ⟦X⟧) ∣ ctPS f := by
 obtain ⟨g,rfl⟩ := hf
 refine ⟨ctPS g,?_⟩
 ext n
 rw [← map_intCast (PowerSeries.C : Coeff →+* L),coeff_ctPS,coeff_C_mul,coeff_int_mul]
 rw [← map_intCast (PowerSeries.C : ℤ →+* ℤ⟦X⟧),coeff_C_mul,coeff_ctPS]
 rfl
lemma pure_recurrence (p : ℕ) (hp : p.Prime) (f : L) (hf : Bounded f 1) (n : ℕ) (hn : 0 < n) :
   ctPS (f^(p^n-1)) = ∑ j ∈ Finset.range n,
     ctPS (block (sigma p hp.ne_zero) (low p f) j)*
       twist (tau p hp.ne_zero) (j+1) (ctPS (f^(p^(n-1-j)-1))) := by
 rw [← digits_powers p hp.pos,digits_cut _ _ n hn,map_sum]
 apply Finset.sum_congr rfl
 intro j hj
 have hnum := pow_ne_zero (j+1) hp.ne_zero
 rw [twist_sigma,twist_tau,digits_powers p hp.pos,ct_cut _ _ hnum (by omega) (block_bound p hp.pos f hf j)]
private lemma dvd_of_coeff (m : ℤ) (f : L) (hf : ∀ n e, m ∣ (coeff n f).coeff e) : (m:L) ∣ f := by
 refine ⟨PowerSeries.mk (fun n => AddMonoidAlgebra.ofCoeff ((coeff n f).coeff.mapRange (fun c => c/m) (by simp))),?_⟩
 apply PowerSeries.ext
 intro n
 rw [← map_intCast (PowerSeries.C : Coeff →+* L),coeff_C_mul,coeff_mk]
 apply AddMonoidAlgebra.coeff_injective
 ext e
 rw [coeff_int_mul]
 change _ = m*((coeff n f).coeff e/m)
 exact (Int.mul_ediv_cancel' (hf n e)).symm
lemma frobenius_precision (p : ℕ) (hp : p.Prime) (g : L) :
   (p:L) ∣ g^p-sigma p hp.ne_zero g := by
 letI : Fact p.Prime := ⟨hp⟩
 let A := AddMonoidAlgebra (ZMod p) XYZ
 letI : CharP A p := charP_of_injective_algebraMap' (ZMod p) p
 let ρ : Coeff →+* A := AddMonoidAlgebra.mapRingHom XYZ (Int.castRingHom (ZMod p))
 have he : (frobenius A p).comp ρ=ρ.comp (dilate (G:=XYZ) p) := by
   apply RingHom.ext
   intro a
   change (ρ a)^p=ρ (dilate p a)
   rw [← map_pow]
   exact dilate_frobenius_zmod p a
 have hz : PowerSeries.map ρ (g^p)=PowerSeries.map ρ (sigma p hp.ne_zero g) := by
   rw [map_pow]
   have ht : PowerSeries.map (frobenius A p) (PowerSeries.expand p hp.ne_zero (PowerSeries.map ρ g)) = (PowerSeries.map ρ g)^p :=
     MvPowerSeries.map_frobenius_expand p hp.ne_zero
   rw [← ht,← PowerSeries.map_expand,map_twice,he,← map_twice]
   rfl
 have hzero : PowerSeries.map ρ (g^p-sigma p hp.ne_zero g)=0 := by rw [map_sub,hz,sub_self]
 have hd : ((p:ℤ):L) ∣ g^p-sigma p hp.ne_zero g := by
   apply dvd_of_coeff
   intro n e
   have H := congrArg (fun q : A⟦X⟧ => (PowerSeries.coeff n q).coeff e) hzero
   rw [PowerSeries.coeff_map,map_zero,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] at H
   change ((AddMonoidAlgebra.mapRingHom XYZ (Int.castRingHom (ZMod p))) _).coeff e=0 at H
   rw [AddMonoidAlgebra.coeff_mapRingHom] at H
   have hZ : (↑((coeff n (g^p-sigma p hp.ne_zero g)).coeff e):ZMod p)=0 := H
   exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hZ
 simpa only [Int.cast_natCast] using hd
end
end A329105.CuspMomentCuts
end
section
namespace A329105.CuspFamilySupport
open PowerSeries CartierResidue CuspSeries CuspMomentCuts
open scoped PowerSeries Pointwise
noncomputable section
private def CBound (w : XYZ →+ ℤ) (f : Coeff) (r : ℕ) :=
 ∀ e, f.coeff e≠0 → (w e).natAbs ≤ r
private def WBound (w : XYZ →+ ℤ) (F : L) (r : ℕ) := ∀ n : ℕ, CBound w (coeff n F) r
private lemma cb_zero (w : XYZ →+ ℤ) (r : ℕ) : CBound w 0 r := by intro e he; exact (he rfl).elim
private lemma cb_add {w : XYZ →+ ℤ} {r : ℕ} {a b : Coeff} (ha : CBound w a r) (hb : CBound w b r) :
   CBound w (a+b) r := by
 intro e he
 by_cases hn : a.coeff e=0
 · apply hb
   intro H
   exact he (by simp [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hn,H])
 · exact ha e hn
private lemma cb_mul {w : XYZ →+ ℤ} {r s : ℕ} {a b : Coeff} (ha : CBound w a r) (hb : CBound w b s) :
   CBound w (a*b) (r+s) := by
 intro e he
 have h := AddMonoidAlgebra.support_coeff_mul_subset a b (Finsupp.mem_support_iff.mpr he)
 obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.1 h
 rw [map_add]
 exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (ha x (Finsupp.mem_support_iff.mp hx)) (hb y (Finsupp.mem_support_iff.mp hy)))
private lemma cb_sum {ι : Type*} (w : XYZ →+ ℤ) (r : ℕ) (s : Finset ι) (g : ι → Coeff)
   (h : ∀ i∈s, CBound w (g i) r) : CBound w (∑ i∈s,g i) r := by
 classical
 induction s using Finset.induction_on with
 | empty => simpa only [Finset.sum_empty] using cb_zero w r
 | @insert j s hj ih =>
   rw [Finset.sum_insert hj]
   exact cb_add (h _ (Finset.mem_insert_self ..)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
private lemma WBound.mono {w : XYZ →+ ℤ} {r s : ℕ} {F : L} (h : WBound w F r) (hr : r ≤ s) : WBound w F s :=
 fun n e he => (h n e he).trans hr
private lemma WBound.add {w : XYZ →+ ℤ} {r : ℕ} {F G : L} (hF : WBound w F r) (hG : WBound w G r) :
   WBound w (F+G) r := by intro n; rw [map_add]; exact cb_add (hF n) (hG n)
private lemma WBound.neg {w : XYZ →+ ℤ} {r : ℕ} {F : L} (hF : WBound w F r) : WBound w (-F) r := by
 intro n e he
 simp only [map_neg,AddMonoidAlgebra.coeff_neg,Finsupp.neg_apply,neg_ne_zero] at he
 exact hF n e he
private lemma WBound.mul {w : XYZ →+ ℤ} {r s : ℕ} {F G : L} (hF : WBound w F r) (hG : WBound w G s) :
   WBound w (F*G) (r+s) := by
 intro n; rw [coeff_mul]
 exact cb_sum _ _ _ _ (fun i _ => cb_mul (hF i.1) (hG i.2))
private lemma WBound.scalar (w : XYZ →+ ℤ) (a : ℤ⟦X⟧) : WBound w (a.map (Int.castRingHom Coeff)) 0 := by
 intro n e hn
 rw [coeff_map] at hn
 have h₀ : e=0 := by
   by_contra he
   apply hn
   have H := coeff_int_mul (1:Coeff) (coeff n a) e
   rw [mul_one] at H
   change (↑(coeff n a):Coeff).coeff e=0
   rw [H]
   change coeff n a * (AddMonoidAlgebra.single (0:XYZ) (1:ℤ)).coeff e=0
   simp [AddMonoidAlgebra.coeff_single,Ne.symm he]
 simp [h₀]
private lemma WBound.axis (w : XYZ →+ ℤ) (v : XYZ) (r : ℕ) (h : (w v).natAbs ≤ r) :
   WBound w (PowerSeries.C (CuspSeries.axis v)) r := by
 intro n e he
 rw [PowerSeries.coeff_C] at he
 split_ifs at he with hn
 · have H : e=v := by
     by_contra hn
     exact he (by simp [CuspSeries.axis,AddMonoidAlgebra.coeff_single,Ne.symm hn])
   simpa only [H] using h
 · exact (he rfl).elim
private lemma WBound.one (w : XYZ →+ ℤ) : WBound w (1:L) 0 := by
 simpa only [map_one] using WBound.scalar w (1:ℤ⟦X⟧)
private lemma WBound.X (w : XYZ →+ ℤ) : WBound w (PowerSeries.X:L) 0 := by
 simpa only [map_X] using WBound.scalar w (PowerSeries.X:ℤ⟦X⟧)
private lemma WBound.cPlus (w : XYZ →+ ℤ) : WBound w CuspSeries.cPlus 0 := by
 have he : PowerSeries.map (Int.castRingHom Coeff) (1+4*PowerSeries.X:ℤ⟦X⟧)=CuspSeries.cPlus := by
   simp only [CuspSeries.cPlus,map_add,map_one,map_mul,map_ofNat,map_X]
 rw [←he]
 exact WBound.scalar w _
private lemma WBound.PA (w : XYZ →+ ℤ) (r : ℕ) (h : (w (1,0,0)).natAbs ≤ r) : WBound w CuspSeries.PA r := by
 have hn : (w (-1,0,0)).natAbs ≤ r := by
   change (w (-((1,0,0):XYZ))).natAbs ≤ r
   rwa [map_neg,Int.natAbs_neg]
 have hone := (WBound.one w).mono (Nat.zero_le r)
 exact hone.add (by simpa only [zero_add] using (WBound.X w).mul ((hone.add (WBound.axis w _ _ h)).add (WBound.axis w _ _ hn)))
private lemma WBound.PB (w : XYZ →+ ℤ) (v : XYZ) (r : ℕ) (h : (w v).natAbs ≤ r) : WBound w (CuspSeries.PB v) r := by
 have hn : (w (-v)).natAbs ≤ r := by rwa [map_neg,Int.natAbs_neg]
 have h1 := (WBound.cPlus w).mono (Nat.zero_le r)
 have h2 := (WBound.X w).mul (WBound.axis w _ _ h)
 have h3 := (WBound.cPlus w).mul (WBound.axis w _ _ hn)
 simpa only [CuspSeries.PB,zero_add] using (h1.add (by simpa only [zero_add] using h2)).add (by simpa only [zero_add] using h3)
private def scale : ℤ⟦X⟧ := (1+4*PowerSeries.X)*(1+3*PowerSeries.X)
private lemma scale_unit : IsUnit scale := by rw [isUnit_iff_constantCoeff]; simp [scale]
private lemma scale_map : PowerSeries.map (Int.castRingHom Coeff) scale=lambdaBar := by
 simp only [scale,lambdaBar,cPlus,cMinus,map_mul,map_add,map_one,map_ofNat,map_X]
private lemma bound_f (w : XYZ →+ ℤ) (r s t : ℕ) (h₁ : (w (1,0,0)).natAbs ≤ r)
   (h₂ : (w (0,1,0)).natAbs ≤ s) (h₃ : (w (0,0,1)).natAbs ≤ t) : WBound w CuspSeries.f (r+s+t) := by
 let inv : ℤ⟦X⟧ := (↑(scale_unit.unit⁻¹):ℤ⟦X⟧)
 have hInv : (PowerSeries.map (Int.castRingHom Coeff) inv)*lambdaBar=1 := by
   rw [←scale_map,←map_mul,←scale_unit.unit_spec]
   change PowerSeries.map (Int.castRingHom Coeff) (((↑(scale_unit.unit⁻¹):ℤ⟦X⟧))*↑scale_unit.unit)=1
   rw [←Units.val_mul,inv_mul_cancel,Units.val_one,map_one]
 have he : CuspSeries.f = (-familyBar)*PowerSeries.map (Int.castRingHom Coeff) inv := by
   calc
     _ = CuspSeries.f*lambdaBar*(PowerSeries.map (Int.castRingHom Coeff) inv) := by rw [mul_assoc,mul_comm lambdaBar, hInv,mul_one]
     _ = _ := by rw [f_mul_lambda]
 have hScale := (WBound.scalar w scale).mono (Nat.zero_le (r+s+t))
 rw [scale_map] at hScale
 have hfamily : WBound w familyBar (r+s+t) := by
   have hm : WBound w (PowerSeries.X*CuspSeries.PA*CuspSeries.PB (0,1,0)*CuspSeries.PB (0,0,1)) (r+s+t) := by
     simpa only [zero_add] using (((WBound.X w).mul (WBound.PA w r h₁)).mul (WBound.PB w _ s h₂)).mul (WBound.PB w _ t h₃)
   simpa only [familyBar,sub_eq_add_neg] using hm.add hScale.neg
 rw [he]
 simpa only [add_zero] using hfamily.neg.mul (WBound.scalar w inv)
private def wx : XYZ →+ ℤ where
 toFun e := e.1
 map_zero' := rfl
 map_add' _ _ := rfl
private def wy : XYZ →+ ℤ where
 toFun e := e.2.1
 map_zero' := rfl
 map_add' _ _ := rfl
private def wz : XYZ →+ ℤ where
 toFun e := e.2.2
 map_zero' := rfl
 map_add' _ _ := rfl
lemma bounded_f : Bounded CuspSeries.f 1 := by
 have Hx := bound_f wx 1 0 0 (by decide) (by decide) (by decide)
 have Hy := bound_f wy 0 1 0 (by decide) (by decide) (by decide)
 have Hz := bound_f wz 0 0 1 (by decide) (by decide) (by decide)
 intro n e he
 exact ⟨Hx n e he,Hy n e he,Hz n e he⟩
end
end A329105.CuspFamilySupport
end
section
namespace A329105.CuspMomentConnection
open PowerSeries CuspSeries CuspPrecision CuspMomentCuts OrdinaryRatios
open scoped PowerSeries
noncomputable section
abbrev S := ℤ⟦X⟧
def U (p : ℕ) (hp : p.Prime) (j : ℕ) : S :=
 ctPS (PaddedBlocks.block (sigma p hp.ne_zero) (low p CuspSeries.f) j)
def A (p n : ℕ) : S := cuspMoment (p^n)
lemma U_dvd (p : ℕ) (hp : p.Prime) (j : ℕ) : (p:S)^j ∣ U p hp j := by
 have hd := PaddedBlocks.block_precision (p:L) (sigma p hp.ne_zero) (map_natCast _ _)
   (low p CuspSeries.f) (fun n hn => PaddedBlocks.power_precision p hp _ _ (frobenius_precision p hp _) n hn) j
 have hc : (p:L)^j=(↑((p:ℤ)^j):L) := by push_cast; rfl
 rw [hc] at hd
 simpa only [U,Int.cast_pow,Int.cast_natCast] using ct_dvd hd
lemma U_zero (p : ℕ) (hp : p.Prime) : U p hp 0=cuspMoment p := by
 rw [U,PaddedBlocks.block_eq,Finset.range_zero,Finset.sum_empty,sub_zero,PaddedBlocks.digits_powers p hp.pos]
 simp [cuspMoment]
lemma A_rec (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 0 < n) :
   A p n=∑ j ∈ Finset.range n, U p hp j * twist (tau p hp.ne_zero) (j+1) (A p (n-1-j)) :=
 pure_recurrence p hp _ CuspFamilySupport.bounded_f n hn
private lemma series_dvd (a : ℤ) (F : S) (h : ∀ i, a ∣ coeff i F) : (a:S) ∣ F := by
 refine ⟨PowerSeries.mk (fun n => coeff n F/a),?_⟩
 ext n
 rw [← map_intCast (PowerSeries.C : ℤ →+* S),coeff_C_mul,coeff_mk]
 exact (Int.mul_ediv_cancel' (h n)).symm
private lemma extract (a : ℤ) (F : S) (h : (a:S) ∣ F) (i : ℕ) : a ∣ coeff i F := by
 obtain ⟨g,rfl⟩ := h
 rw [← map_intCast (PowerSeries.C : ℤ →+* S),coeff_C_mul]
 exact dvd_mul_right _ _
private lemma mul_coeff_precision (a : ℤ) (A B : S) (j : ℕ) (h : ∀ i≤ j, a ∣ coeff i B) :
   a ∣ coeff j (A*B) := by
 rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 apply Finset.dvd_sum
 intro i hi
 exact dvd_mul_of_dvd_right (h (j-i) (Nat.sub_le _ _)) _
lemma digit_step (p : ℕ) (hp : p.Prime) (n : ℕ) :
   (p:S) ∣ A p (n+1)-cuspMoment p*tau p hp.ne_zero (A p n) := by
 rw [A_rec p hp (n+1) (by omega),Finset.sum_range_succ']
 simp only [Nat.add_sub_cancel,Nat.sub_zero,U_zero,twist_succ,twist_zero,add_sub_cancel_right]
 apply Finset.dvd_sum
 intro j hj
 exact dvd_mul_of_dvd_left ((dvd_pow_self (p:S) (Nat.succ_ne_zero j)).trans (U_dvd p hp (j+1))) _
lemma period_digit (p : ℕ) (hp : p.Prime) :
   (p:S) ∣ period-cuspMoment p*tau p hp.ne_zero period := by
 rw [← Int.cast_natCast]
 apply series_dvd
 intro d
 let n := d+1
 have he : period-cuspMoment p*tau p hp.ne_zero period =
     (period-A p (n+1))+(A p (n+1)-cuspMoment p*tau p hp.ne_zero (A p n))+
       cuspMoment p*tau p hp.ne_zero (A p n-period) := by
   rw [map_sub]
   ring
 rw [he,map_add,map_add]
 have hap (j : ℕ) (hj : j≤ d) : (p:ℤ) ∣ coeff j (A p n)-coeff j period := by
   simpa only [A,pow_one] using cuspMoment_approx_ge p hp j 1 n (by dsimp [n]; omega)
 have hap' : (p:ℤ) ∣ coeff d (A p (n+1))-coeff d period := by
   simpa only [A,pow_one] using cuspMoment_approx_ge p hp d 1 (n+1) (by dsimp [n]; omega)
 apply dvd_add
 · apply dvd_add
   · rw [map_sub,← neg_sub]
     exact dvd_neg.mpr hap'
   · exact extract (p:ℤ) _ (by simpa only [Int.cast_natCast] using digit_step p hp n) d
 · apply mul_coeff_precision
   intro j hj
   change (p:ℤ) ∣ coeff j (PowerSeries.expand p hp.ne_zero (A p n-period))
   rw [coeff_expand]
   split_ifs
   · rw [map_sub]
     exact hap _ ((Nat.div_le_self _ _).trans hj)
   · exact dvd_zero _
private lemma red_tau (p : ℕ) (hp : p.Prime) (G : S) :
   let red := PowerSeries.map (Int.castRingHom (ZMod p))
   red (tau p hp.ne_zero G)=(red G)^p := by
 let _ : Fact p.Prime := ⟨hp⟩
 let red := PowerSeries.map (Int.castRingHom (ZMod p))
 change PowerSeries.map (Int.castRingHom (ZMod p)) (PowerSeries.expand p hp.ne_zero G) = _
 rw [PowerSeries.map_expand]
 have hf : PowerSeries.map (frobenius (ZMod p) p) (PowerSeries.expand p hp.ne_zero (red G)) = (red G)^p :=
   MvPowerSeries.map_frobenius_expand p hp.ne_zero
 rw [ZMod.frobenius_zmod,PowerSeries.map_id] at hf
 exact hf
private lemma red_step (p : ℕ) (hp : p.Prime) (G T : S)
   (h : (p:S) ∣ G - cuspMoment p*tau p hp.ne_zero T) :
   let red := PowerSeries.map (Int.castRingHom (ZMod p))
   red G=red (cuspMoment p)*(red T)^p := by
 let red := PowerSeries.map (Int.castRingHom (ZMod p))
 have he := map_dvd red h
 have hz : red (p:S)=0 := by
   rw [map_natCast,← map_natCast (PowerSeries.C : ZMod p →+* PowerSeries (ZMod p)),ZMod.natCast_self,map_zero]
 rw [hz,zero_dvd_iff,map_sub,map_mul,sub_eq_zero,red_tau p hp] at he
 exact he
lemma period_frobenius (p : ℕ) (hp : p.Prime) :
   let red := PowerSeries.map (Int.castRingHom (ZMod p))
   red period=red (cuspMoment p)*(red period)^p :=
 red_step p hp _ _ (period_digit p hp)
end
end A329105.CuspMomentConnection
end
section
namespace A329105.MomentPolynomials
open PowerSeries CuspSeries CuspPrecision CuspMomentCuts
open scoped PowerSeries
noncomputable section
abbrev ZP := Polynomial ℤ
abbrev LP := Polynomial Coeff
abbrev S := PowerSeries ℤ
def scale : ZP := (1+4*Polynomial.X)*(1+3*Polynomial.X)
def ca : LP := 1+Polynomial.X*(1+Polynomial.C (axis (1,0,0))+Polynomial.C (axis (-1,0,0)))
def c4 : LP := 1+4*Polynomial.X
def cb (v : CartierResidue.XYZ) : LP := c4+Polynomial.X*Polynomial.C (axis v)+c4*Polynomial.C (axis (-v))
def negFamily : LP := scale.map (Int.castRingHom Coeff)-Polynomial.X*ca*cb (0,1,0)*cb (0,0,1)
def ctPoly (f : LP) : ZP :=
 ⟨AddMonoidAlgebra.ofCoeff (f.toFinsupp.coeff.mapRange ctCoeff (map_zero ctCoeff))⟩
@[simp] lemma ctPoly_coeff (f : LP) (n : ℕ) : (ctPoly f).coeff n=ctCoeff (f.coeff n) := by
 rw [ctPoly,Polynomial.coeff_ofFinsupp]
 change (Finsupp.mapRange ctCoeff (map_zero ctCoeff) f.toFinsupp.coeff) n=ctCoeff (f.coeff n)
 rw [Finsupp.mapRange_apply,Polynomial.toFinsupp_apply]
def numerator (m : ℕ) : ZP := ctPoly (negFamily^(m-1))
private lemma ct_swap (s : S) (F : L) : ctPS (PowerSeries.map (Int.castRingHom Coeff) s*F)=s*ctPS F := by
 apply PowerSeries.ext
 intro n
 rw [coeff_ctPS]
 change ctCoeff (coeff n (PowerSeries.map (Int.castRingHom Coeff) s*F))=_
 rw [coeff_mul,coeff_mul,map_sum]
 apply Finset.sum_congr rfl
 intro i hi
 rw [coeff_map,coeff_ctPS]
 exact CartierResidue.coeff_int_mul (coeff i.2 F) (coeff i.1 s) 0
private lemma coe_nat {R : Type*} [Semiring R] (n : ℕ) : ((n:Polynomial R):PowerSeries R)=(n:PowerSeries R) :=
 map_natCast Polynomial.coeToPowerSeries.ringHom n
private lemma mapScale : PowerSeries.map (Int.castRingHom Coeff) (scale: S)=lambdaBar := by
 have h4 := coe_nat (R:=ℤ) 4
 have h3 := coe_nat (R:=ℤ) 3
 simp only [Nat.cast_ofNat] at h4 h3
 have he : (scale:S)=(1+4*X)*(1+3*X) := by
   simp only [scale,Polynomial.coe_mul,Polynomial.coe_add,Polynomial.coe_one,Polynomial.coe_X,h4,h3]
 rw [he]
 simp only [lambdaBar,cPlus,cMinus,map_mul,map_add,map_one,map_ofNat,map_X]
private lemma family_eq : (negFamily:L)= -familyBar := by
 have hσ : ((scale.map (Int.castRingHom Coeff):LP):L)=lambdaBar := by
   rw [Polynomial.polynomial_map_coe, mapScale]
 have ha : (ca:L)=PA := by simp [ca,PA]
 have h4 := coe_nat (R:=Coeff) 4
 simp only [Nat.cast_ofNat] at h4
 have hc : (c4:L)=cPlus := by
   simp only [c4,cPlus,Polynomial.coe_add,Polynomial.coe_mul,Polynomial.coe_one,Polynomial.coe_X,h4]
 have hb (v:CartierResidue.XYZ) : (cb v:L)=PB v := by
   simp only [cb,PB,Polynomial.coe_mul,Polynomial.coe_add,Polynomial.coe_X,Polynomial.coe_C,hc]
 simp only [negFamily,Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_X,hσ,ha,hb,familyBar,neg_sub]
lemma moment_numerator (m : ℕ) : (scale:S)^(m-1)*cuspMoment m=(numerator m:S) := by
 rw [cuspMoment,← ct_swap, map_pow,mapScale,← mul_pow,mul_comm lambdaBar,f_mul_lambda,← family_eq]
 apply PowerSeries.ext
 intro n
 rw [← Polynomial.coe_pow,coeff_ctPS,Polynomial.coeff_coe,Polynomial.coeff_coe]
 rw [numerator,ctPoly_coeff]
 rfl
def derivativeNumerator (m : ℕ) : ZP :=
 (numerator m).derivative*scale-((m-1:ℕ):ZP)*numerator m*scale.derivative
end
end A329105.MomentPolynomials
end
section
namespace A329105.PeriodDiagonal
end A329105.PeriodDiagonal
end
section
namespace A329105.PeriodPrecision
end A329105.PeriodPrecision
end
section
namespace A329105.MomentTransport
end A329105.MomentTransport
end
section
namespace A329105.CurveIntegralChart
open PowerSeries
open scoped PowerSeries
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]
def atBranch (x : R⟦X⟧) (hx : constantCoeff x=0) : ℤ⟦X⟧ →+* R⟦X⟧ :=
 (substAlgHom (HasSubst.of_constantCoeff_zero' hx)).toRingHom.comp (PowerSeries.map (Int.castRingHom R))
lemma atBranch_apply (x : R⟦X⟧) (hx : constantCoeff x=0) (f : ℤ⟦X⟧) :
   atBranch x hx f = subst x (PowerSeries.map (Int.castRingHom R) f) := by
 simp only [atBranch,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,coe_substAlgHom]
lemma unit_period (x : R⟦X⟧) (hx : constantCoeff x=0) : IsUnit (atBranch x hx CuspSeries.period) := by
 have H : IsUnit CuspSeries.period := by rw [isUnit_iff_constantCoeff,CuspSeries.constant_period]; exact isUnit_one
 exact H.map (atBranch x hx)
end
end A329105.CurveIntegralChart
end
section
namespace A329105.PeriodCorrespondence
end A329105.PeriodCorrespondence
end
section
namespace A329105.PeriodCurve
end A329105.PeriodCurve
end
section
namespace A329105.CurveReduction
noncomputable section
section Integral
end Integral
section Equation
end Equation
section Precision
end Precision
end
end A329105.CurveReduction
end
section
namespace A329105.IntegralCorrespondence
open PowerSeries CurveIntegralChart CurveReduction
open scoped PowerSeries
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]
def rad {U : Type*} [CommRing U] (x : U) := (1-x)*(1+4*x)*(1-5*x)
def gauge (half : R) (x : R⟦X⟧) : R⟦X⟧ := x*CurveCusp.root (rad x) half
lemma gauge_sq (half : R) (hh : (2:R)*half=1) (x : R⟦X⟧) (hx : constantCoeff x=0) :
   gauge half x^2=x^2*rad x := by
 rw [gauge,mul_pow,CurveCusp.root_sq _ (by simp [rad,hx]) _ hh]
lemma map_derivative (φ : R →+* S) (f : R⟦X⟧) :
   map φ (derivative R f)=derivative S (map φ f) := by
 ext n; simp only [coeff_map,coeff_derivative,map_mul,map_add,map_natCast,map_one]
private lemma map_chart_const (φ : R →+* S) (x : R⟦X⟧) (hx : constantCoeff x=0) : constantCoeff (map φ x)=0 := by
 rw [← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,hx,map_zero]
lemma map_atBranch (φ : R →+* S) (x : R⟦X⟧) (hx : constantCoeff x=0) (f : ℤ⟦X⟧) :
   map φ (atBranch x hx f)=atBranch (map φ x) (map_chart_const φ x hx) f := by
 unfold atBranch
 simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom]
 rw [coe_substAlgHom,coe_substAlgHom]
 have he := PowerSeries.map_subst (h:=φ) (HasSubst.of_constantCoeff_zero' hx) (PowerSeries.map (Int.castRingHom R) f)
 change (map φ) (subst x ((map (Int.castRingHom R)) f)) = subst ((map φ) x) ((map φ) ((map (Int.castRingHom R)) f)) at he
 rw [he]
 congr 1
 ext n
 simp only [coeff_map,Int.coe_castRingHom,map_intCast]
def num (t' s' : R⟦X⟧) := t'^2*rad t'*(derivative R s')^2
lemma compare_hasse {K : Type*} [CommRing K] (p m : ℕ) (hm : p=2*m+1)
   (N Q Ht Hs Bt Bs : K) (hHt : IsUnit Ht) (hHs : IsUnit Hs)
   (h : N*Ht^2=Q*Hs^2) (ht : Ht=Bt*Ht^p) (hs : Hs=Bs*Hs^p) : Bs*N^m=Bt*Q^m := by
 have he := congrArg (·^m) h
 simp only [mul_pow,←pow_mul] at he
 have hx : Ht^p=Ht^(2*m)*Ht := by rw [hm,pow_succ]
 have hy : Hs^p=Hs^(2*m)*Hs := by rw [hm,pow_succ]
 apply ((hHt.pow p).mul hHs).mul_right_cancel
 calc
   _ = Bs*(N^m*Ht^(2*m))*Ht*Hs := by rw [hx]; ring
   _ = Bs*(Q^m*Hs^(2*m))*Ht*Hs := by rw [he]
   _ = Q^m*Ht*(Bs*Hs^p) := by rw [hy]; ring
   _ = Q^m*Ht*Hs := by rw [← hs]
   _ = _ := by nth_rw 1 [ht]; ring
end
end A329105.IntegralCorrespondence
end
section
namespace A329073.IntegralHecke
open A329105 PowerSeries IntegralCorrespondence CurveIntegralChart
open HeckeCusp
noncomputable section
abbrev ZS := PowerSeries ℤ
abbrev RS := PowerSeries ℚ
abbrev castQ : ℤ →+* ℚ := Int.castRingHom ℚ
variable {R : Type*} [CommRing R]
def branch (z : (PowerSeries R)ˣ) : PowerSeries R := X^3*(↑z⁻¹ : PowerSeries R)
@[simp] lemma branch_const (z : (PowerSeries R)ˣ) : constantCoeff (branch z)=0 := by simp [branch]
def branchDen (q : PowerSeries R) := 9*q^2*rad q
private lemma map_euler (ρ : ℤ →+* R) (f : ZS) :
   PowerSeries.map ρ (PeriodEquation.euler f)=PeriodEquation.euler (PowerSeries.map ρ f) := by
 ext n
 simp [PeriodEquation.coeff_euler]
private lemma map_iterate_euler (ρ : ℤ →+* R) (f : ZS) (k : ℕ) :
   PowerSeries.map ρ ((PeriodEquation.euler (R:=ℤ))^[k] f)=
     (PeriodEquation.euler (R:=R))^[k] (PowerSeries.map ρ f) := by
 induction k with
 | zero => rfl
 | succ k ih => rw [Function.iterate_succ_apply',map_euler,ih,Function.iterate_succ_apply']
private lemma map_operator (ρ : ℤ →+* R) (f : ZS) :
   PowerSeries.map ρ (PeriodEquation.applyOperator f)=PeriodEquation.applyOperator (PowerSeries.map ρ f) := by
 simp only [PeriodEquation.applyOperator,PeriodEquation.row,map_sum,map_mul,map_pow,map_X,map_intCast,map_iterate_euler]
private lemma constantCoeff_map {S : Type*} [CommRing S] (ρ : R →+* S) (f : PowerSeries R) :
   constantCoeff (PowerSeries.map ρ f)=ρ (constantCoeff f) := by
 rw [←coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply]
private lemma cast_q_inv (z : ZSˣ) (hz : constantCoeff (z:ZS)=1) :
   PowerSeries.map castQ (↑z⁻¹:ZS) = (PowerSeries.map castQ (z:ZS))⁻¹ := by
 let Z : RS := PowerSeries.map castQ (z:ZS)
 have hz0 : constantCoeff Z≠0 := by
   change constantCoeff (PowerSeries.map castQ (z:ZS))≠0
   rw [constantCoeff_map,hz,map_one]; norm_num
 have hu : IsUnit Z := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hz0)
 apply hu.mul_left_cancel
 rw [← PowerSeries.invOfUnit_eq Z hz0, PowerSeries.mul_invOfUnit Z _ rfl]
 change (PowerSeries.map castQ (z:ZS))*PowerSeries.map castQ (↑z⁻¹:ZS)=1
 rw [←map_mul,Units.mul_inv,map_one]
lemma numerator_map {S : Type*} [CommRing S] (ρ : R →+* S) (q : PowerSeries R) :
   PowerSeries.map ρ (num X q)=num X (PowerSeries.map ρ q) := by
 simp only [num,rad,map_mul,map_pow,map_sub,map_add,map_ofNat,map_one,map_X,map_derivative]
lemma denominator_map {S : Type*} [CommRing S] (ρ : R →+* S) (q : PowerSeries R) :
   PowerSeries.map ρ (branchDen q)=branchDen (PowerSeries.map ρ q) := by
 simp only [branchDen,rad,map_mul,map_pow,map_sub,map_add,map_ofNat,map_one]
lemma relation (z : ZSˣ) (hz : constantCoeff (z:ZS)=1) (hZ : (highEq (R:=ℤ)).IsRoot (z:ZS)) :
   num X (branch z)*CuspSeries.period^2 =
     branchDen (branch z)*(atBranch (branch z) (branch_const z) CuspSeries.period)^2 := by
 let Z := PowerSeries.map castQ (z:ZS)
 let F := PowerSeries.map castQ CuspSeries.period
 let q : RS := X^3*Z⁻¹
 have hOp : PeriodEquation.applyOperator F=0 := by
   rw [←map_operator,CuspSymmetry.period_equation,map_zero]
 have hf : constantCoeff F=1 := by rw [constantCoeff_map,CuspSeries.constant_period,map_one]
 have hz₀ : constantCoeff Z=1 := by rw [constantCoeff_map,hz,map_one]
 have hroot : (highEq (R:=ℚ)).IsRoot Z := by
   change (highEq (R:=ℚ)).eval Z=0
   change (highEq (R:=ℤ)).eval (z:ZS)=0 at hZ
   rw [←high_map castQ,Polynomial.eval_map]
   change (highEq (R:=ℤ)).eval₂ (PowerSeries.map castQ) (PowerSeries.map castQ (z:ZS))=0
   rw [Polynomial.eval₂_at_apply,hZ,map_zero]
 have hrel := HeckeIdentity.period_identity F hOp hf Z hz₀ hroot
 change A328786.HeckePeriod.gauge X*F*derivative ℚ q=C 3*A328786.HeckePeriod.gauge q*subst q F at hrel
 have hq : constantCoeff q=0 := by simp [q]
 have he := congrArg (·^2) hrel
 have hG (x : RS) (h0 : constantCoeff x=0) : A328786.HeckePeriod.gauge x^2=x^2*rad x :=
   gauge_sq (1/2:ℚ) (by norm_num) x h0
 simp only [mul_pow,hG X constantCoeff_X,hG q hq] at he
 have hm : PowerSeries.map castQ (branch z)=q := by
   simp only [branch,map_mul,map_pow,map_X,cast_q_inv z hz,Z,q]
 apply PowerSeries.map_injective castQ (Int.cast_injective (α:=ℚ))
 simp only [map_mul,map_pow,numerator_map,denominator_map,map_atBranch,hm]
 rw [atBranch_apply]
 change num X q*F^2=branchDen q*(subst q F)^2
 unfold num branchDen
 rw [map_ofNat] at he
 linear_combination he
end
end A329073.IntegralHecke
end
section
namespace A329073.Deck
open PowerSeries
open A329073.HeckeCusp A329073.IntegralHecke
noncomputable section
section Generic
variable {A : Type*} [CommRing A]
lemma subst_congr (f a b : PowerSeries A) (ha : constantCoeff a=0) (hb : constantCoeff b=0) (n : ℕ)
   (h : (X:PowerSeries A)^n ∣ a-b) : (X:PowerSeries A)^n ∣ f.subst a-f.subst b := by
 have hA : HasSubst a := HasSubst.of_constantCoeff_zero' ha
 have hB : HasSubst b := HasSubst.of_constantCoeff_zero' hb
 obtain ⟨g,hg⟩ : (X:PowerSeries A)^n ∣ f-(trunc n f : PowerSeries A) := by
   rw [X_pow_dvd_iff]
   intro m hm
   simp [Polynomial.coeff_coe,coeff_trunc,hm]
 have hf : f=(trunc n f : PowerSeries A)+X^n*g := by rw [←hg]; ring
 have hXa : (X:PowerSeries A) ∣ a := X_dvd_iff.mpr ha
 have hXb : (X:PowerSeries A) ∣ b := X_dvd_iff.mpr hb
 rw [hf,subst_add hA,subst_add hB,subst_mul hA,subst_mul hB,subst_pow hA,subst_pow hB,subst_X hA,
   subst_X hB,subst_coe hA,subst_coe hB]
 have hp : a-b ∣ Polynomial.aeval a (trunc n f)-Polynomial.aeval b (trunc n f) := by
   simp only [Polynomial.aeval_def,←Polynomial.eval_map]
   exact Polynomial.sub_dvd_eval_sub _ _ _
 have e : Polynomial.aeval a (trunc n f)+a^n*g.subst a-(Polynomial.aeval b (trunc n f)+b^n*g.subst b) =
     (Polynomial.aeval a (trunc n f)-Polynomial.aeval b (trunc n f))+(a^n*g.subst a-b^n*g.subst b) := by ring
 rw [e]
 exact dvd_add (h.trans hp) (dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hXa n) _)
   (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hXb n) _))
open Classical in
def cdiv (d : A) (g : PowerSeries A) : PowerSeries A :=
 mk fun n => if h : d ∣ coeff n g then Classical.choose h else 0
lemma cdiv_spec (d : A) (g : PowerSeries A) (h : ∀ n, d ∣ coeff n g) : C d*cdiv d g=g := by
 ext n
 rw [coeff_C_mul,cdiv,coeff_mk,dif_pos (h n)]
 exact (Classical.choose_spec (h n)).symm
lemma cdiv_congr [IsDomain A] (d : A) (hd : d≠0) (g g' : PowerSeries A) (h : ∀ n, d ∣ coeff n g)
   (h' : ∀ n, d ∣ coeff n g') (k : ℕ) (hk : (X:PowerSeries A)^k ∣ g-g') :
   (X:PowerSeries A)^k ∣ cdiv d g-cdiv d g' := by
 rw [X_pow_dvd_iff] at hk ⊢
 intro m hm
 have e1 := congrArg (coeff m) (cdiv_spec d g h)
 have e2 := congrArg (coeff m) (cdiv_spec d g' h')
 rw [coeff_C_mul] at e1 e2
 have hm' := hk m hm
 rw [map_sub,sub_eq_zero] at hm' ⊢
 exact mul_left_cancel₀ hd (by rw [e1,e2,hm'])
lemma exists_fixed (Φ : PowerSeries A → PowerSeries A)
   (hΦ : ∀ a b (n : ℕ), (X:PowerSeries A)^n ∣ a-b → (X:PowerSeries A)^(n+1) ∣ Φ a-Φ b) :
   ∃ y, Φ y=y := by
 let s : ℕ → PowerSeries A := fun k => Φ^[k] 0
 have hs : ∀ k, s (k+1)=Φ (s k) := fun k => Function.iterate_succ_apply' Φ k 0
 have step : ∀ k, (X:PowerSeries A)^k ∣ s (k+1)-s k := by
   intro k
   induction k with
   | zero => simp
   | succ k ih =>
     have h := hΦ _ _ _ ih
     rwa [←hs,←hs] at h
 have chain : ∀ k m, k≤ m → (X:PowerSeries A)^k ∣ s m-s k := by
   intro k m hkm
   induction m,hkm using Nat.le_induction with
   | base => simp
   | succ m hkm ih =>
     have h1 : (X:PowerSeries A)^k ∣ s (m+1)-s m := (pow_dvd_pow X hkm).trans (step m)
     have e : s (m+1)-s k=(s (m+1)-s m)+(s m-s k) := by ring
     rw [e]
     exact dvd_add h1 ih
 let y : PowerSeries A := mk fun n => coeff n (s (n+1))
 have hy : ∀ n, (X:PowerSeries A)^(n+1) ∣ y-s (n+1) := by
   intro n
   rw [X_pow_dvd_iff]
   intro m hm
   rw [map_sub,coeff_mk,sub_eq_zero]
   have h := chain (m+1) (n+1) (by omega)
   rw [X_pow_dvd_iff] at h
   have h' := h m (by omega)
   rw [map_sub,sub_eq_zero] at h'
   exact h'.symm
 refine ⟨y,?_⟩
 ext n
 have h1 := hΦ _ _ _ (hy n)
 rw [←hs] at h1
 have h2 := hy (n+1)
 have h3 : (X:PowerSeries A)^(n+1+1) ∣ Φ y-y := by
   have e : Φ y-y=(Φ y-s (n+1+1))-(y-s (n+1+1)) := by ring
   rw [e]
   exact dvd_sub h1 h2
 rw [X_pow_dvd_iff] at h3
 have h4 := h3 n (by omega)
 rwa [map_sub,sub_eq_zero] at h4
lemma constantCoeff_subst_of (f a : PowerSeries A) (ha : constantCoeff a=0) :
   constantCoeff (f.subst a)=constantCoeff f := by
 have hA : HasSubst a := HasSubst.of_constantCoeff_zero' ha
 have e : f=C (constantCoeff f)+(f-C (constantCoeff f)) := by ring
 have h0 : constantCoeff (f-C (constantCoeff f))=0 := by simp
 have h1 : constantCoeff ((f-C (constantCoeff f)).subst a)=0 :=
   constantCoeff_subst_eq_zero ha _ h0
 conv_lhs => rw [e]
 rw [subst_add hA,map_add,h1,add_zero]
 rw [←coe_substAlgHom hA]
 have h2 : (substAlgHom hA) (C (constantCoeff f))=C (constantCoeff f) :=
   (substAlgHom hA).commutes (constantCoeff f)
 rw [h2,constantCoeff_C]
lemma coeff_one_subst (f a : PowerSeries A) (hf : constantCoeff f=0) (ha : constantCoeff a=0) :
   coeff 1 (f.subst a)=coeff 1 f*coeff 1 a := by
 obtain ⟨g,rfl⟩ := X_dvd_iff.mpr hf
 have hA : HasSubst a := HasSubst.of_constantCoeff_zero' ha
 rw [subst_mul hA,subst_X hA]
 have e : coeff 1 (X*g)=constantCoeff g := by
   rw [show (1:ℕ)=0+1 from rfl,coeff_succ_X_mul,coeff_zero_eq_constantCoeff_apply]
 rw [e,←constantCoeff_subst_of g a ha]
 rw [coeff_mul,Finset.Nat.sum_antidiagonal_succ]
 simp [ha,coeff_zero_eq_constantCoeff_apply]
 ring
end Generic
abbrev ZS := PowerSeries ℤ
abbrev PE := PowerSeries Eis
abbrev ι : ℤ →+* Eis := Int.castRingHom Eis
abbrev r3 : ℤ →+* ZMod 3 := Int.castRingHom (ZMod 3)
def phiE (z : ZSˣ) : PE := PowerSeries.map ι (branch z)
section ModThree
def oneSum (n : ℕ) : ℤ := (HeckeData.terms.map fun e => if n=18-e.1-3*e.2.1 then e.2.2 else 0).sum
lemma coeff_high_one {S : Type*} [CommRing S] (n : ℕ) :
   coeff n ((highEq (R:=S)).eval 1)=(oneSum n : S) := by
 rw [high_eq_sum,oneSum]
 generalize HeckeData.terms=ts
 induction ts with
 | nil => simp
 | cons e ts ih =>
   simp only [List.map_cons,List.sum_cons,Polynomial.eval_add,map_add,ih,Int.cast_add]
   congr 1
   simp only [qterm,Polynomial.eval_monomial,one_pow,mul_one,coeff_C_mul_X_pow]
   split_ifs <;> simp
set_option maxRecDepth 10000 in
private lemma one_sum_mod : ∀ n, n<19 → oneSum n % 3=0 := by decide +kernel
private lemma one_sum_large (n : ℕ) (h : 19≤ n) : oneSum n=0 := by
 unfold oneSum
 generalize HeckeData.terms=ts
 induction ts with
 | nil => rfl
 | cons e ts ih =>
   rw [List.map_cons,List.sum_cons,ih,if_neg (by omega)]
   rfl
lemma high_one_mod3 : (highEq (R:=ZMod 3)).eval 1=0 := by
 ext n
 rw [coeff_high_one,map_zero]
 by_cases h : n<19
 · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (Int.dvd_of_emod_eq_zero (one_sum_mod n h))
 · rw [one_sum_large n (by omega),Int.cast_zero]
lemma z_mod3 (z : ZSˣ) (hz : constantCoeff (z:ZS)=1) (hZ : (highEq (R:=ℤ)).IsRoot (z:ZS)) :
   PowerSeries.map r3 (z:ZS)=1 := by
 have hu : (highEq (R:=ZMod 3)).eval (PowerSeries.map r3 (z:ZS))=0 := by
   change (highEq (R:=ℤ)).eval (z:ZS)=0 at hZ
   rw [←high_map r3,Polynomial.eval_map]
   change (highEq (R:=ℤ)).eval₂ (PowerSeries.map r3) (PowerSeries.map r3 (z:ZS))=0
   rw [Polynomial.eval₂_at_apply,hZ,map_zero]
 set f := highEq (R:=ZMod 3)
 set u := PowerSeries.map r3 (z:ZS)
 obtain ⟨k,hk⟩ := Polynomial.binomExpansion f 1 (u-1)
 rw [add_sub_cancel,hu,high_one_mod3,zero_add] at hk
 have he (g : Polynomial (PowerSeries (ZMod 3))) :
     constantCoeff (g.eval 1)=(g.map constantCoeff).eval 1 := by
   rw [Polynomial.eval_map]
   exact (Polynomial.eval₂_at_one (p:=g) constantCoeff).symm
 have hd : constantCoeff (f.derivative.eval 1)=1 := by
   rw [he,←Polynomial.derivative_map,high_mod,Polynomial.derivative_sub,Polynomial.derivative_X_pow,
     Polynomial.derivative_X_pow]
   simp
   decide
 have hu0 : constantCoeff u=1 := by
   simp [u,←coeff_zero_eq_constantCoeff_apply,coeff_map,hz]
 have hne : f.derivative.eval 1+k*(u-1)≠0 := by
   intro h0
   have h1 := congrArg constantCoeff h0
   rw [map_add,map_mul,map_sub,hd,hu0,map_one,sub_self,mul_zero,add_zero,map_zero] at h1
   exact one_ne_zero h1
 have h2 : (u-1)*(f.derivative.eval 1+k*(u-1))=0 := by linear_combination -hk
 rcases mul_eq_zero.mp h2 with h|h
 · exact sub_eq_zero.mp h
 · exact absurd h hne
lemma w_split (z : ZSˣ) (hz : constantCoeff (z:ZS)=1) (hZ : (highEq (R:=ℤ)).IsRoot (z:ZS)) :
   ∃ w₁ : ZS, (↑z⁻¹ : ZS)=1+C 3*w₁ ∧ constantCoeff w₁=0 := by
 have hm : PowerSeries.map r3 (↑z⁻¹ : ZS)=1 := by
   have h := congrArg (PowerSeries.map r3) (Units.inv_mul z)
   rw [map_mul,z_mod3 z hz hZ,mul_one,map_one] at h
   exact h
 have hd : ∀ n, (3:ℤ) ∣ coeff n ((↑z⁻¹ : ZS)-1) := by
   intro n
   apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
   have h := congrArg (coeff n) (congrArg (· - 1) hm)
   simp only [sub_self,map_zero,map_sub,coeff_map] at h
   simpa using h
 refine ⟨cdiv 3 ((↑z⁻¹ : ZS)-1),?_,?_⟩
 · rw [cdiv_spec 3 _ hd]; ring
 · have hw : constantCoeff (↑z⁻¹ : ZS)=1 := by
     have h := congrArg constantCoeff (Units.inv_mul z)
     rwa [map_mul,hz,mul_one,map_one] at h
   have h := congrArg constantCoeff (cdiv_spec 3 _ hd)
   rw [map_mul,constantCoeff_C,map_sub,hw,map_one,sub_self] at h
   exact (mul_eq_zero.mp h).resolve_left (by norm_num)
end ModThree
section Construction
variable (w₁ : PE) (hw₁ : constantCoeff w₁=0)
def wOf : PE := 1+C 3*w₁
def psiOf (y : PE) : PE := C ζ*X*(1+C πE*y)
def WOf (y : PE) : PE := (wOf w₁).subst (psiOf y)
def plus (y : PE) : PE := y-C (constantCoeff y)
lemma psi_const (y : PE) : constantCoeff (psiOf y)=0 := by simp [psiOf]
lemma psi_rho (y : PE) : PowerSeries.map rho (psiOf y)=X := by
 simp [psiOf,map_mul,map_add,map_C,map_X,rho_zeta,rho_pi]
lemma W_eq (y : PE) : WOf w₁ y=1+C 3*w₁.subst (psiOf y) := by
 have hA : HasSubst (psiOf y) := HasSubst.of_constantCoeff_zero' (psi_const y)
 rw [WOf,wOf,←coe_substAlgHom hA,map_add,map_mul,map_one,show (C (3:Eis):PE)=3 from map_ofNat C 3,map_ofNat]
include hw₁ in
lemma W_const (y : PE) : constantCoeff (WOf w₁ y)=1 := by
 have h : constantCoeff (w₁.subst (psiOf y))=0 := constantCoeff_subst_eq_zero (psi_const y) _ hw₁
 rw [W_eq,map_add,map_mul,constantCoeff_C,map_one,h,mul_zero,add_zero]
lemma div_three_pi (y : PE) : ∀ n, 3*πE ∣ coeff n (wOf w₁-WOf w₁ y) := by
 intro n
 have e : wOf w₁-WOf w₁ y=C 3*(w₁-w₁.subst (psiOf y)) := by rw [W_eq,wOf]; ring
 rw [e,coeff_C_mul]
 apply mul_dvd_mul_left
 apply pi_dvd_of_rho
 have hA : HasSubst (psiOf y) := HasSubst.of_constantCoeff_zero' (psi_const y)
 have h : PowerSeries.map rho (w₁-w₁.subst (psiOf y))=0 := by
   rw [map_sub]
   have hm : PowerSeries.map rho (w₁.subst (psiOf y))=(PowerSeries.map rho w₁).subst (PowerSeries.map rho (psiOf y)) :=
     map_subst hA w₁
   rw [hm,psi_rho,X_subst,sub_self]
 have h' := congrArg (coeff n) h
 rwa [coeff_map,map_zero] at h'
def Fof (y : PE) : PE := cdiv (3*πE) (wOf w₁-WOf w₁ y)
def Φ (y : PE) : PE :=
 Fof w₁ y-plus y*(WOf w₁ y-1)+C ζ*plus y^3*WOf w₁ y-C πE*plus y^2*WOf w₁ y
lemma plus_const (y : PE) : constantCoeff (plus y)=0 := by simp [plus]
lemma plus_congr (y y' : PE) (n : ℕ) (h : (X:PE)^n ∣ y-y') : (X:PE)^n ∣ plus y-plus y' := by
 rcases Nat.eq_zero_or_pos n with hn|hn
 · subst hn; simp
 · have h0 : constantCoeff y=constantCoeff y' := by
     have h1 := (X_pow_dvd_iff.mp h) 0 hn
     rw [map_sub,coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,sub_eq_zero] at h1
     exact h1
   have e : plus y-plus y'=y-y' := by simp [plus,h0]
   rw [e]
   exact h
include hw₁ in
lemma Φ_contract (y y' : PE) (n : ℕ) (h : (X:PE)^n ∣ y-y') :
   (X:PE)^(n+1) ∣ Φ w₁ y-Φ w₁ y' := by
 have hψ : (X:PE)^(n+1) ∣ psiOf y-psiOf y' := by
   have e : psiOf y-psiOf y'=(C ζ*C πE)*(X*(y-y')) := by simp only [psiOf]; ring
   rw [e,pow_succ']
   exact dvd_mul_of_dvd_right (mul_dvd_mul_left X h) _
 have hW : (X:PE)^(n+1) ∣ WOf w₁ y-WOf w₁ y' :=
   subst_congr _ _ _ (psi_const y) (psi_const y') (n+1) hψ
 have hF : (X:PE)^(n+1) ∣ Fof w₁ y-Fof w₁ y' := by
   apply cdiv_congr _ three_pi_ne_zero _ _ (div_three_pi w₁ y) (div_three_pi w₁ y')
   have e : wOf w₁-WOf w₁ y-(wOf w₁-WOf w₁ y')= -(WOf w₁ y-WOf w₁ y') := by ring
   rw [e]
   exact (dvd_neg).mpr hW
 have hp := plus_congr y y' n h
 have hXp : (X:PE) ∣ plus y := X_dvd_iff.mpr (plus_const y)
 have hXp' : (X:PE) ∣ plus y' := X_dvd_iff.mpr (plus_const y')
 have hXW : (X:PE) ∣ WOf w₁ y-1 := X_dvd_iff.mpr (by rw [map_sub,W_const w₁ hw₁,map_one,sub_self])
 set p := plus y
 set p' := plus y'
 set W := WOf w₁ y
 set W' := WOf w₁ y'
 have key : Φ w₁ y-Φ w₁ y'=(Fof w₁ y-Fof w₁ y')-((p-p')*(W-1)+p'*(W-W'))+
     C ζ*((p-p')*(p^2+p*p'+p'^2)*W+p'^3*(W-W'))-C πE*((p-p')*(p+p')*W+p'^2*(W-W')) := by
   simp only [Φ,p,p',W,W']; ring
 have hX2 : (X:PE) ∣ p^2+p*p'+p'^2 :=
   dvd_add (dvd_add (dvd_pow hXp two_ne_zero) (dvd_mul_of_dvd_left hXp _)) (dvd_pow hXp' two_ne_zero)
 have hXs : (X:PE) ∣ p+p' := dvd_add hXp hXp'
 have hpow : (X:PE)^(n+1)=X^n*X := pow_succ _ _
 rw [key]
 refine dvd_sub (dvd_add (dvd_sub hF (dvd_add ?_ (dvd_mul_of_dvd_right hW _)))
   (dvd_mul_of_dvd_right (dvd_add ?_ (dvd_mul_of_dvd_right hW _)) _))
   (dvd_mul_of_dvd_right (dvd_add ?_ (dvd_mul_of_dvd_right hW _)) _)
 · rw [hpow]; exact mul_dvd_mul hp hXW
 · rw [hpow]; exact dvd_mul_of_dvd_left (mul_dvd_mul hp hX2) _
 · rw [hpow]; exact dvd_mul_of_dvd_left (mul_dvd_mul hp hXs) _
include hw₁ in
lemma exists_c : ∃ y : PE, constantCoeff y=0 ∧
   (1+C πE*y)^3*WOf w₁ y=wOf w₁ := by
 obtain ⟨y,hy⟩ := exists_fixed (Φ w₁) (Φ_contract w₁ hw₁)
 have hF := cdiv_spec (3*πE) _ (div_three_pi w₁ y)
 change C (3*πE)*Fof w₁ y=wOf w₁-WOf w₁ y at hF
 have hF0 : constantCoeff (Fof w₁ y)=0 := by
   have h := congrArg constantCoeff hF
   rw [map_mul,constantCoeff_C,map_sub,W_const w₁ hw₁,wOf,map_add,map_one,map_mul,constantCoeff_C,
     hw₁,mul_zero,add_zero,sub_self] at h
   exact (mul_eq_zero.mp h).resolve_left three_pi_ne_zero
 have hy0 : constantCoeff y=0 := by
   have h := congrArg constantCoeff hy
   rw [←h]
   simp [Φ,hF0,plus_const]
 have hp : plus y=y := by simp [plus,hy0]
 refine ⟨y,hy0,?_⟩
 have hfix : y=Fof w₁ y-y*(WOf w₁ y-1)+C ζ*y^3*WOf w₁ y-C πE*y^2*WOf w₁ y := by
   conv_lhs => rw [←hy]
   simp only [Φ,hp]
 have hc := cube_expand (C (R:=Eis)) y
 have h3 : C (3*πE)=3*C πE := by rw [map_mul,map_ofNat]
 rw [h3] at hF
 rw [hc]
 linear_combination (3*C πE)*hfix+hF
end Construction
lemma phiE_split (z : ZSˣ) (hz : constantCoeff (z:ZS)=1) (hZ : (highEq (R:=ℤ)).IsRoot (z:ZS)) :
   ∃ w₁ : PE, constantCoeff w₁=0 ∧ phiE z=X^3*wOf w₁ := by
 obtain ⟨w,hw,hw0⟩ := w_split z hz hZ
 refine ⟨PowerSeries.map ι w,?_,?_⟩
 · rw [←coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,hw0,map_zero]
 · rw [phiE,branch,map_mul,map_pow,map_X,hw,map_add,map_one,map_mul,map_C,wOf]
   rfl
lemma deck_exists (z : ZSˣ) (hz : constantCoeff (z:ZS)=1) (hZ : (highEq (R:=ℤ)).IsRoot (z:ZS)) :
   ∃ ψ : PE, constantCoeff ψ=0 ∧ coeff 1 ψ=ζ ∧ (phiE z).subst ψ=phiE z := by
 obtain ⟨w₁,hw₁,hφ⟩ := phiE_split z hz hZ
 obtain ⟨y,hy0,hy⟩ := exists_c w₁ hw₁
 refine ⟨psiOf y,psi_const y,?_,?_⟩
 · have e : psiOf y=X*(C ζ*(1+C πE*y)) := by simp only [psiOf]; ring
   rw [e,show (1:ℕ)=0+1 from rfl,coeff_succ_X_mul,coeff_zero_eq_constantCoeff_apply]
   simp [hy0]
 · have hA : HasSubst (psiOf y) := HasSubst.of_constantCoeff_zero' (psi_const y)
   rw [hφ,subst_mul hA,subst_pow hA,subst_X hA]
   change psiOf y^3*WOf w₁ y=_
   have hz3 : C ζ^3=(1:PE) := by rw [←map_pow,zeta_cube,map_one]
   rw [psiOf,mul_pow,mul_pow,hz3,one_mul,mul_assoc,hy]
lemma deck_exists_sq (z : ZSˣ) (hz : constantCoeff (z:ZS)=1) (hZ : (highEq (R:=ℤ)).IsRoot (z:ZS)) :
   ∃ ψ : PE, constantCoeff ψ=0 ∧ coeff 1 ψ=ζ ∧ (phiE z).subst ψ=phiE z ∧
     constantCoeff (ψ.subst ψ)=0 ∧ coeff 1 (ψ.subst ψ)=ζ^2 ∧ (phiE z).subst (ψ.subst ψ)=phiE z := by
 obtain ⟨ψ,h0,h1,hd⟩ := deck_exists z hz hZ
 have hA : HasSubst ψ := HasSubst.of_constantCoeff_zero' h0
 refine ⟨ψ,h0,h1,hd,?_,?_,?_⟩
 · rw [constantCoeff_subst_of ψ ψ h0,h0]
 · rw [coeff_one_subst ψ ψ h0 h0,h1,sq]
 · rw [←subst_comp_subst_apply hA hA,hd,hd]
lemma deck_distinct (ψ : PE) (h0 : constantCoeff ψ=0) (h1 : coeff 1 ψ=ζ) :
   ψ≠X ∧ ψ.subst ψ≠X ∧ ψ≠ψ.subst ψ := by
 have h2 : coeff 1 (ψ.subst ψ)=ζ^2 := by rw [coeff_one_subst ψ ψ h0 h0,h1,sq]
 have hX : coeff 1 (X:PE)=1 := coeff_one_X
 refine ⟨fun h => zeta_ne_one ?_,fun h => zeta_sq_ne_one ?_,fun h => zeta_ne_zeta_sq ?_⟩
 · rw [←h1,←hX,h]
 · rw [←h2,←hX,h]
 · rw [←h2,←h,h1]
end
end A329073.Deck
end
section
namespace A329073.DeckData
set_option maxHeartbeats 0 in
def Dl_0 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(6,0,0,1),
  (0,0,0,-875),
  (1,0,0,-240),
  (2,0,0,223),
  (3,0,0,96),
  (4,0,0,-5)]
def Dl : List (ℕ × ℕ × ℕ × ℤ) :=
 Dl_0
set_option maxHeartbeats 0 in
def Kl_0 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(0,0,0,-1425),
  (0,0,1,-4800),
  (0,0,2,-875),
  (0,1,0,-1740),
  (0,1,1,-1790),
  (0,2,0,352),
  (0,2,1,-708),
  (0,3,0,414),
  (0,3,1,-256),
  (0,4,0,101),
  (0,4,1,-54),
  (0,5,0,48),
  (0,5,1,-17),
  (1,0,0,-3180),
  (1,0,1,-2960),
  (1,0,2,-240),
  (1,1,0,-13463),
  (1,1,1,2112),
  (1,2,0,-5838),
  (1,2,1,761),
  (1,3,0,284),
  (1,3,1,-408),
  (1,4,0,558),
  (1,4,1,-215),
  (1,5,0,-11),
  (2,0,0,520),
  (2,0,1,-204),
  (2,0,2,223),
  (2,1,0,-5094),
  (2,1,1,1482),
  (2,2,0,1053),
  (2,2,1,-648),
  (2,3,0,882),
  (2,3,1,-438),
  (2,4,0,-126),
  (3,0,0,1494),
  (3,0,1,312),
  (3,0,2,96),
  (3,1,0,1350),
  (3,1,1,60),
  (3,2,0,1350),
  (3,2,1,-387),
  (3,3,0,93),
  (3,3,1,-42),
  (3,4,0,-42),
  (3,4,1,18),
  (3,5,0,1),
  (4,0,0,639),
  (4,0,1,66),
  (4,0,2,-5)]
set_option maxHeartbeats 0 in
def Kl_1 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(4,1,0,1050),
  (4,1,1,-56),
  (4,2,0,84),
  (4,2,1,54),
  (4,3,0,12),
  (4,3,1,23),
  (4,4,0,24),
  (5,0,0,168),
  (5,0,1,4),
  (5,1,0,174),
  (5,1,1,54),
  (5,2,0,108),
  (5,2,1,18),
  (5,3,0,24),
  (6,0,0,27),
  (6,0,1,6),
  (6,0,2,1),
  (6,1,0,60),
  (6,1,1,13),
  (6,2,0,31),
  (6,3,1,-1),
  (6,4,0,-1),
  (7,0,0,6),
  (7,0,1,1),
  (7,1,0,13),
  (7,3,0,-1),
  (8,0,0,1)]
def Kl : List (ℕ × ℕ × ℕ × ℤ) :=
 Kl_0 ++ Kl_1
set_option maxHeartbeats 0 in
def alphaL_0 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(0,0,0,28186962890625),
  (0,0,1,24820605468750),
  (0,0,2,954638671875),
  (0,0,3,301464843750),
  (0,0,4,586181640625),
  (0,1,0,-2271035156250),
  (0,1,1,3225673828125),
  (0,1,2,-2351425781250),
  (0,1,3,-1199160156250),
  (0,2,0,9041935546875),
  (0,2,1,5217351562500),
  (0,2,2,-821994140625),
  (0,2,3,-474304687500),
  (0,3,0,3050824218750),
  (0,3,1,1886500000000),
  (0,3,2,-277347656250),
  (0,3,3,-171500000000),
  (0,4,0,744283203125),
  (0,4,1,397933593750),
  (0,4,2,-67662109375),
  (0,4,3,-36175781250),
  (0,5,0,353718750000),
  (0,5,1,125275390625),
  (0,5,2,-32156250000),
  (0,5,3,-11388671875),
  (1,0,0,45743414062500),
  (1,0,1,-37078931640625),
  (1,0,2,1722656250),
  (1,0,3,6850142578125),
  (1,0,4,643125000000),
  (1,1,0,-17583764843750),
  (1,1,1,-17994063281250),
  (1,1,2,-2726735156250),
  (1,1,3,428137500000),
  (1,2,0,-28594876406250),
  (1,2,1,-2136775156250),
  (1,2,2,2125229531250),
  (1,2,3,119525546875),
  (1,3,0,6489728437500),
  (1,3,1,4281581718750),
  (1,3,2,-761475312500),
  (1,3,3,-414448125000),
  (1,4,0,5122352812500),
  (1,4,1,1844145625000),
  (1,4,2,-501844218750),
  (1,4,3,-173800703125),
  (1,5,0,335274843750),
  (1,5,1,70927500000),
  (1,5,2,-41868203125),
  (1,5,3,-9371250000)]
set_option maxHeartbeats 0 in
def alphaL_1 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(2,0,0,16588116562500),
  (2,0,1,-78506272031250),
  (2,0,2,3111360000000),
  (2,0,3,6327254062500),
  (2,0,4,-332970312500),
  (2,1,0,-51360097687500),
  (2,1,1,-27902097781250),
  (2,1,2,5985637218750),
  (2,1,3,2803259812500),
  (2,2,0,-34837720115625),
  (2,2,1,-525573431250),
  (2,2,2,3211864271875),
  (2,2,3,240982087500),
  (2,3,0,10859260518750),
  (2,3,1,3923633481250),
  (2,3,2,-1426867050000),
  (2,3,3,-425918981250),
  (2,4,0,3898131934375),
  (2,4,1,587426175000),
  (2,4,2,-534327434375),
  (2,4,3,-99024581250),
  (2,5,0,-186383400000),
  (2,5,1,-109375787500),
  (2,5,2,4649400000),
  (2,5,3,6137053125),
  (3,0,0,-15571255293750),
  (3,0,1,27557231871875),
  (3,0,2,3161291981250),
  (3,0,3,-5612403028125),
  (3,0,4,-700581000000),
  (3,1,0,-48444287588125),
  (3,1,1,7251766241250),
  (3,1,2,10253827160000),
  (3,1,3,967613452500),
  (3,2,0,29870503499250),
  (3,2,1,9217123925125),
  (3,2,2,-2238196938000),
  (3,2,3,-545932695750),
  (3,3,0,6780131872875),
  (3,3,1,-1454861964750),
  (3,3,2,-1095928725375),
  (3,3,3,2544992250),
  (3,4,0,-3207557447250),
  (3,4,1,-1810412020250),
  (3,4,2,150238056000),
  (3,4,3,116007689625),
  (3,5,0,-304418964875),
  (3,5,1,-86542272000),
  (3,5,2,31040638000),
  (3,5,3,8290152000)]
set_option maxHeartbeats 0 in
def alphaL_2 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(4,0,0,-17962215746250),
  (4,0,1,84548494365000),
  (4,0,2,-4746093131250),
  (4,0,3,-8541853691250),
  (4,0,4,-101391608750),
  (4,1,0,13509339650250),
  (4,1,1,28896616653500),
  (4,1,2,1010824206000),
  (4,1,3,-1538102922250),
  (4,2,0,43854505544825),
  (4,2,1,1083411556050),
  (4,2,2,-4251584224825),
  (4,2,3,-301964408550),
  (4,3,0,-5493509820600),
  (4,3,1,-4987854106400),
  (4,3,2,409916891850),
  (4,3,3,353811398275),
  (4,4,0,-4226722364275),
  (4,4,1,-1122593895600),
  (4,4,2,467480019900),
  (4,4,3,115711995600),
  (4,5,0,-21325795200),
  (4,5,1,27773486200),
  (4,5,2,11503465200),
  (4,5,3,297013800),
  (5,0,0,-6777321086250),
  (5,0,1,6675129328750),
  (5,0,2,-6255595604250),
  (5,0,3,6364627250),
  (5,0,4,262636272000),
  (5,1,0,50994180387500),
  (5,1,1,7796979822750),
  (5,1,2,-6557087843250),
  (5,1,3,-1022815658250),
  (5,2,0,-4316806755240),
  (5,2,1,-8504192310760),
  (5,2,2,-134907342210),
  (5,2,3,386600735085),
  (5,3,0,-8839402716305),
  (5,3,1,-1935921899820),
  (5,3,2,1096483486655),
  (5,3,3,213258071970),
  (5,4,0,10611769080),
  (5,4,1,579556177170),
  (5,4,2,137407529070),
  (5,4,3,-10188741570),
  (5,5,0,92594904340),
  (5,5,1,37292276160),
  (5,5,2,-5856742515),
  (5,5,3,-2344437360)]
set_option maxHeartbeats 0 in
def alphaL_3 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(6,0,0,554220687725),
  (6,0,1,-42418017923850),
  (6,0,2,770422958800),
  (6,0,3,4044952534800),
  (6,0,4,113397011900),
  (6,1,0,21885853570440),
  (6,1,1,-11006157962115),
  (6,1,2,-3582900750990),
  (6,1,3,229210992415),
  (6,2,0,-22319491953859),
  (6,2,1,-3099157016376),
  (6,2,2,2078768046429),
  (6,2,3,269477243106),
  (6,3,0,-1911270357738),
  (6,3,1,1607831215393),
  (6,3,2,424043731728),
  (6,3,3,-46486157158),
  (6,4,0,1497577486768),
  (6,4,1,581882163102),
  (6,4,2,-114380119433),
  (6,4,3,-40406784912),
  (6,5,0,26298707664),
  (6,5,1,995559821),
  (6,5,2,-4443109584),
  (6,5,3,-622936576),
  (7,0,0,2210620422990),
  (7,0,1,-13490019188015),
  (7,0,2,3700316097390),
  (7,0,3,1258341614105),
  (7,0,4,-34709406720),
  (7,1,0,-12934895763894),
  (7,1,1,-6502962328836),
  (7,1,2,1047662983579),
  (7,1,3,319101953826),
  (7,2,0,-4936322833014),
  (7,2,1,2940001089715),
  (7,2,2,733420870320),
  (7,2,3,-78293913026),
  (7,3,0,2462029932397),
  (7,3,1,1337498206320),
  (7,3,2,-202791415705),
  (7,3,3,-83041315872),
  (7,4,0,358690141134),
  (7,4,1,-32024098521),
  (7,4,2,-71042658336),
  (7,4,3,-7486910992),
  (7,5,0,-10829514963),
  (7,5,1,-6887579568),
  (7,5,2,-197867608),
  (7,5,3,222224544)]
set_option maxHeartbeats 0 in
def alphaL_4 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(8,0,0,1313494789001),
  (8,0,1,10656100559754),
  (8,0,2,974396484890),
  (8,0,3,-792248681316),
  (8,0,4,-28690574129),
  (8,1,0,-12997313047464),
  (8,1,1,1381862803955),
  (8,1,2,1388192470302),
  (8,1,3,13958176347),
  (8,2,0,4811514744018),
  (8,2,1,1758741541464),
  (8,2,2,-361870952360),
  (8,2,3,-93210970104),
  (8,3,0,1419900560202),
  (8,3,1,-34961276536),
  (8,3,2,-192960852276),
  (8,3,3,-15257285379),
  (8,4,0,-222821522694),
  (8,4,1,-132261847092),
  (8,4,2,3297647629),
  (8,4,3,5565380796),
  (8,5,0,-4109355888),
  (8,5,1,-1141692886),
  (8,5,2,405013968),
  (8,5,3,85802298),
  (9,0,0,294021891222),
  (9,0,1,5660009024985),
  (9,0,2,-832043808780),
  (9,0,3,-455140938190),
  (9,0,4,-111280512),
  (9,1,0,-798759688409),
  (9,1,1,1873146802638),
  (9,1,2,166803592440),
  (9,1,3,-43914778512),
  (9,2,0,2147606954010),
  (9,2,1,-330588090794),
  (9,2,2,-246271272540),
  (9,2,3,-2843896506),
  (9,3,0,-73283590323),
  (9,3,1,-300228094644),
  (9,3,2,-22804709763),
  (9,3,3,9751567488),
  (9,4,0,-79206877752),
  (9,4,1,-15537574469),
  (9,4,2,9980926644),
  (9,4,3,1712292918),
  (9,5,0,812160244),
  (9,5,1,517330656),
  (9,5,2,50612182),
  (9,5,3,-10210608)]
set_option maxHeartbeats 0 in
def alphaL_5 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(10,0,0,-72929941707),
  (10,0,1,-1218149316948),
  (10,0,2,-441880400680),
  (10,0,3,47203280088),
  (10,0,4,2799055384),
  (10,1,0,2610305007144),
  (10,1,1,140986374000),
  (10,1,2,-193023147540),
  (10,1,3,-1978793008),
  (10,2,0,-320594797870),
  (10,2,1,-391338403188),
  (10,2,2,521354270),
  (10,2,3,13187920968),
  (10,3,0,-230658141732),
  (10,3,1,-59691276623),
  (10,3,2,20727804336),
  (10,3,3,3353324260),
  (10,4,0,18630357593),
  (10,4,1,14039749632),
  (10,4,2,999038466),
  (10,4,3,-368983908),
  (10,5,0,123158160),
  (10,5,1,66379648),
  (10,5,2,-4789584),
  (10,5,3,-1433406),
  (11,0,0,-74871440460),
  (11,0,1,-1114877212059),
  (11,0,2,50708139588),
  (11,0,3,64166333009),
  (11,0,4,42567552),
  (11,1,0,730871905647),
  (11,1,1,-254517937212),
  (11,1,2,-53630928483),
  (11,1,3,5524649208),
  (11,2,0,-293140462524),
  (11,2,1,-17992220854),
  (11,2,2,25922480976),
  (11,2,3,1683052284),
  (11,3,0,-36016621250),
  (11,3,1,26090179332),
  (11,3,2,5941433066),
  (11,3,3,-487488636),
  (11,4,0,5364542028),
  (11,4,1,2112943236),
  (11,4,2,-455256288),
  (11,4,3,-101264070),
  (11,5,0,-160568006),
  (11,5,1,-31502160),
  (11,5,2,9964584),
  (11,5,3,2428416)]
set_option maxHeartbeats 0 in
def alphaL_6 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(12,0,0,-27343406356),
  (12,0,1,40078513008),
  (12,0,2,65199497335),
  (12,0,3,186100284),
  (12,0,4,-188557636),
  (12,1,0,-220754539596),
  (12,1,1,-49820563731),
  (12,1,2,12847632144),
  (12,1,3,-54989540),
  (12,2,0,-5921431486),
  (12,2,1,35720628324),
  (12,2,2,2527296126),
  (12,2,3,-890740668),
  (12,3,0,11607692112),
  (12,3,1,7612806616),
  (12,3,2,-544893660),
  (12,3,3,-151943050),
  (12,4,0,-2626268654),
  (12,4,1,-922830912),
  (12,4,2,72646312),
  (12,4,3,42506784),
  (12,5,0,-7013904),
  (12,5,1,6559688),
  (12,5,2,3558864),
  (12,5,3,309536),
  (13,0,0,-5285860116),
  (13,0,1,119416628215),
  (13,0,2,1193732796),
  (13,0,3,-4948882372),
  (13,0,4,38615808),
  (13,1,0,-99851585595),
  (13,1,1,20195432076),
  (13,1,2,4006663348),
  (13,1,3,-727660788),
  (13,2,0,13839562896),
  (13,2,1,2691047032),
  (13,2,2,-991195476),
  (13,2,3,-14886446),
  (13,3,0,1263087526),
  (13,3,1,-1561510536),
  (13,3,2,-31486570),
  (13,3,3,92419716),
  (13,4,0,-200218608),
  (13,4,1,15027828),
  (13,4,2,52865532),
  (13,4,3,5238044),
  (13,5,0,13024560),
  (13,5,1,4232064),
  (13,5,2,161666),
  (13,5,3,-61200)]
set_option maxHeartbeats 0 in
def alphaL_7 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(14,0,0,123527066),
  (14,0,1,-2940917940),
  (14,0,2,-4622605000),
  (14,0,3,516844752),
  (14,0,4,23455576),
  (14,1,0,14982557520),
  (14,1,1,4317658466),
  (14,1,2,-1551270300),
  (14,1,3,-64521810),
  (14,2,0,-2229897558),
  (14,2,1,-1934024352),
  (14,2,2,264580954),
  (14,2,3,85711716),
  (14,3,0,-1075464132),
  (14,3,1,-247998382),
  (14,3,2,184970544),
  (14,3,3,19682892),
  (14,4,0,306573264),
  (14,4,1,89221500),
  (14,4,2,-6822218),
  (14,4,3,-3305088),
  (14,5,0,-596112),
  (14,5,1,22538),
  (14,5,2,95760),
  (14,5,3,12648),
  (15,0,0,244834476),
  (15,0,1,-9631457598),
  (15,0,2,560325324),
  (15,0,3,475313786),
  (15,0,4,-800256),
  (15,1,0,7546806724),
  (15,1,1,-1796690472),
  (15,1,2,-373514298),
  (15,1,3,23547684),
  (15,2,0,-1061122428),
  (15,2,1,284872126),
  (15,2,2,173045136),
  (15,2,3,-1844652),
  (15,3,0,-24467574),
  (15,3,1,232500576),
  (15,3,2,32857806),
  (15,3,3,-4320912),
  (15,4,0,931836),
  (15,4,1,-5147666),
  (15,4,2,-2448096),
  (15,4,3,-152232),
  (15,5,0,-549326),
  (15,5,1,41904),
  (15,5,2,49144),
  (15,5,3,4896)]
set_option maxHeartbeats 0 in
def alphaL_8 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(16,0,0,-12628773),
  (16,0,1,1082854194),
  (16,0,2,490863239),
  (16,0,3,-50096514),
  (16,0,4,-411041),
  (16,1,0,-1850113290),
  (16,1,1,-288209637),
  (16,1,2,115585818),
  (16,1,3,-7119724),
  (16,2,0,200857055),
  (16,2,1,224694228),
  (16,2,2,5301743),
  (16,2,3,-4695372),
  (16,3,0,88991778),
  (16,3,1,35220232),
  (16,3,2,-3997362),
  (16,3,3,-214766),
  (16,4,0,-18503215),
  (16,4,1,-3833106),
  (16,4,2,433491),
  (16,4,3,125910),
  (16,5,0,185472),
  (16,5,1,51949),
  (16,5,2,2304),
  (16,5,3,-255),
  (17,0,0,-186048),
  (17,0,1,806813817),
  (17,0,2,-43889742),
  (17,0,3,-27824311),
  (17,0,4,300096),
  (17,1,0,-626634744),
  (17,1,1,148782138),
  (17,1,2,18539214),
  (17,1,3,-3481632),
  (17,2,0,59920122),
  (17,2,1,1422890),
  (17,2,2,-2203254),
  (17,2,3,352623),
  (17,3,0,6769702),
  (17,3,1,-8143482),
  (17,3,2,367526),
  (17,3,3,376920),
  (17,4,0,2828676),
  (17,4,1,616278),
  (17,4,2,-53334),
  (17,4,3,-16617),
  (17,5,0,29302),
  (17,5,1,2304),
  (17,5,2,399),
  (18,0,0,12485174)]
set_option maxHeartbeats 0 in
def alphaL_9 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(18,0,1,-88863642),
  (18,0,2,-27094040),
  (18,0,3,4554084),
  (18,0,4,37916),
  (18,1,0,135887172),
  (18,1,1,17827542),
  (18,1,2,-7724298),
  (18,1,3,6100),
  (18,2,0,-3041893),
  (18,2,1,-3601002),
  (18,2,2,1278831),
  (18,2,3,127068),
  (18,3,0,-1552698),
  (18,3,1,291868),
  (18,3,2,547488),
  (18,3,3,6878),
  (18,4,0,883537),
  (18,4,1,3096),
  (18,4,2,-43691),
  (18,4,3,-5130),
  (18,5,0,-6288),
  (18,5,1,212),
  (18,5,2,336),
  (18,5,3,17),
  (19,0,0,3265122),
  (19,0,1,-36378971),
  (19,0,2,4617498),
  (19,0,3,852677),
  (19,0,4,-6720),
  (19,1,0,30156393),
  (19,1,1,-7846998),
  (19,1,2,-356750),
  (19,1,3,21540),
  (19,2,0,1385034),
  (19,2,1,1669441),
  (19,2,2,227712),
  (19,2,3,-35510),
  (19,3,0,484711),
  (19,3,1,662394),
  (19,3,2,15749),
  (19,3,3,-10446),
  (19,4,0,-251514),
  (19,4,1,-49026),
  (19,4,2,1440),
  (19,4,3,485),
  (19,5,0,753),
  (19,5,1,336),
  (19,5,2,8),
  (20,0,0,75854),
  (20,0,1,8795880)]
set_option maxHeartbeats 0 in
def alphaL_10 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(20,0,2,897740),
  (20,0,3,-382026),
  (20,0,4,1042),
  (20,1,0,-9132990),
  (20,1,1,-71458),
  (20,1,2,437952),
  (20,1,3,-27546),
  (20,2,0,734709),
  (20,2,1,268698),
  (20,2,2,-18101),
  (20,2,3,-3726),
  (20,3,0,162120),
  (20,3,1,-1048),
  (20,3,2,-9678),
  (20,3,3,1527),
  (20,4,0,-18879),
  (20,4,1,1440),
  (20,4,2,-260),
  (20,5,0,336),
  (20,5,1,8),
  (21,0,0,54366),
  (21,0,1,1200324),
  (21,0,2,-375234),
  (21,0,3,-24790),
  (21,0,4,384),
  (21,1,0,-670706),
  (21,1,1,464358),
  (21,1,2,-5250),
  (21,1,3,-2994),
  (21,2,0,50616),
  (21,2,1,-25328),
  (21,2,2,822),
  (21,2,3,657),
  (21,3,0,3195),
  (21,3,1,-13308),
  (21,3,2,2043),
  (21,3,3,330),
  (21,4,0,10200),
  (21,4,1,-62),
  (21,4,2,-330),
  (21,4,3,-18),
  (21,5,0,-20),
  (21,5,2,1),
  (22,0,0,37689),
  (22,0,1,-496578),
  (22,0,2,-24808),
  (22,0,3,11328),
  (22,0,4,-20),
  (22,1,0,530952),
  (22,1,1,-7671)]
set_option maxHeartbeats 0 in
def alphaL_11 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(22,1,2,-12918),
  (22,1,3,251),
  (22,2,0,14153),
  (22,2,1,1416),
  (22,2,2,953),
  (22,2,3,-54),
  (22,3,0,174),
  (22,3,1,2461),
  (22,3,2,384),
  (22,3,3,-38),
  (22,4,0,-976),
  (22,4,1,-330),
  (22,4,2,3),
  (22,5,1,1),
  (23,0,0,3366),
  (23,0,1,-10827),
  (23,0,2,11430),
  (23,0,3,-1291),
  (23,1,0,4962),
  (23,1,1,-12324),
  (23,1,2,1743),
  (23,1,3,-54),
  (23,2,0,3954),
  (23,2,1,1151),
  (23,2,3,-18),
  (23,3,0,505),
  (23,3,1,384),
  (23,3,2,-37),
  (23,4,0,-330),
  (23,4,1,3),
  (23,5,0,1),
  (24,0,0,-85),
  (24,0,1,15702),
  (24,0,2,-1268),
  (24,0,3,-384),
  (24,0,4,1),
  (24,1,0,-14580),
  (24,1,1,1869),
  (24,1,2,330),
  (24,1,3,-13),
  (24,2,0,164),
  (24,2,2,-6),
  (24,3,0,54),
  (24,3,1,-48),
  (24,3,3,1),
  (24,4,0,32),
  (24,4,2,-1),
  (25,0,0,102),
  (25,0,1,-1609),
  (25,0,2,-384)]
set_option maxHeartbeats 0 in
def alphaL_12 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(25,0,3,32),
  (25,1,0,1847),
  (25,1,1,330),
  (25,1,2,-44),
  (25,2,0,54),
  (25,2,1,-6),
  (25,3,0,1),
  (25,3,2,1),
  (25,4,1,-1),
  (26,0,0,17),
  (26,0,1,-384),
  (26,0,2,32),
  (26,1,0,384),
  (26,1,1,-44),
  (26,2,0,12),
  (26,3,1,1),
  (26,4,0,-1),
  (27,0,1,43),
  (27,0,3,-1),
  (27,1,0,-43),
  (27,1,2,1),
  (28,0,2,-1),
  (28,1,1,1),
  (29,0,1,-1),
  (29,1,0,1)]
def alphaL : List (ℕ × ℕ × ℕ × ℤ) :=
 alphaL_0 ++ alphaL_1 ++ alphaL_2 ++ alphaL_3 ++ alphaL_4 ++ alphaL_5 ++ alphaL_6 ++ alphaL_7 ++ alphaL_8 ++ alphaL_9 ++ alphaL_10 ++ alphaL_11 ++ alphaL_12
set_option maxHeartbeats 0 in
def betaL_0 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(0,0,0,-334391503906250),
  (0,0,1,348191894531250),
  (0,0,2,357939257812500),
  (0,0,3,-31653808593750),
  (0,0,4,-34015283203125),
  (0,1,0,471109160156250),
  (0,1,1,109615966796875),
  (0,1,2,-36416953125000),
  (0,1,3,-9965087890625),
  (0,1,4,-582832031250),
  (0,2,0,-194022103515625),
  (0,2,2,54034558593750),
  (0,2,4,-3308744140625),
  (0,3,0,30419812500000),
  (0,3,2,-2013785156250),
  (0,3,4,-68332031250),
  (0,4,0,-16978500000000),
  (0,4,2,3673181640625),
  (0,4,4,-193607421875),
  (1,0,0,-158147882812500),
  (1,0,1,1907043154296875),
  (1,0,2,47814046875000),
  (1,0,3,-208858193359375),
  (1,0,4,-11730714843750),
  (1,1,0,808293453515625),
  (1,1,1,83847421875000),
  (1,1,2,-45459233203125),
  (1,1,3,-12098789062500),
  (1,1,4,-3453370703125),
  (1,2,0,479561522343750),
  (1,2,1,54034558593750),
  (1,2,2,-34959195468750),
  (1,2,3,-6617488281250),
  (1,2,4,-785209687500),
  (1,3,0,-174989423984375),
  (1,3,1,-2013785156250),
  (1,3,2,42709188593750),
  (1,3,3,-136664062500),
  (1,3,4,-2436459921875),
  (1,4,0,-12202286250000),
  (1,4,1,3673181640625),
  (1,4,2,2861722500000),
  (1,4,3,-387214843750),
  (1,4,4,-159311250000),
  (2,0,0,417953486015625),
  (2,0,1,1130491556250000),
  (2,0,2,-634600192734375),
  (2,0,3,-121886657812500),
  (2,0,4,37328075859375),
  (2,1,0,660610365843750)]
set_option maxHeartbeats 0 in
def betaL_1 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(2,1,1,-107724681640625),
  (2,1,2,-72703308562500),
  (2,1,3,-1246246093750),
  (2,1,4,-304039312500),
  (2,2,0,359701160700000),
  (2,2,1,-34959195468750),
  (2,2,2,-30877008728125),
  (2,2,3,-1570419375000),
  (2,2,4,-621554237500),
  (2,3,0,-171631366462500),
  (2,3,1,42709188593750),
  (2,3,2,36354242268750),
  (2,3,3,-4872919843750),
  (2,3,4,-1921768931250),
  (2,4,0,12634426481250),
  (2,4,1,2861722500000),
  (2,4,2,-2543109821875),
  (2,4,3,-318622500000),
  (2,4,4,104329903125),
  (3,0,0,257654320181250),
  (3,0,1,-1795737880562500),
  (3,0,2,-227653649456250),
  (3,0,3,183306421812500),
  (3,0,4,14453092087500),
  (3,1,0,165139997648125),
  (3,1,1,-203129123531250),
  (3,1,2,-90895516818125),
  (3,1,3,11301798375000),
  (3,1,4,6177857498125),
  (3,2,0,-708579412254750),
  (3,2,1,-27568264587500),
  (3,2,2,91298035114500),
  (3,2,3,-1243108475000),
  (3,2,4,-2946860241000),
  (3,3,0,133471906767625),
  (3,3,1,36422574300000),
  (3,3,2,-32597003551500),
  (3,3,3,-3843537862500),
  (3,3,4,1548769780750),
  (3,4,0,12208174164000),
  (3,4,1,-2349502400000),
  (3,4,2,-2877869598000),
  (3,4,3,208659806250),
  (3,4,4,140932584000),
  (4,0,0,-267318716665625),
  (4,0,1,-1798345071210000),
  (4,0,2,446992737575625),
  (4,0,3,172762742047500),
  (4,0,4,-19892149685000),
  (4,1,0,-510338514861750)]
set_option maxHeartbeats 0 in
def betaL_2 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(4,1,1,-106402376951250),
  (4,1,2,5330846391000),
  (4,1,3,14079372345000),
  (4,1,4,4231983758250),
  (4,2,0,-504156237322275),
  (4,2,1,92083244802000),
  (4,2,2,38319914705300),
  (4,2,3,-5893720482000),
  (4,2,4,312945167600),
  (4,3,0,161657782850550),
  (4,3,1,-30160543629625),
  (4,3,2,-38181367358850),
  (4,3,3,3097539561500),
  (4,3,4,1912477600800),
  (4,4,0,-2660245287775),
  (4,4,1,-2718558348000),
  (4,4,2,303298156925),
  (4,4,3,281865168000),
  (4,4,4,5049234600),
  (5,0,0,-255947337066000),
  (5,0,1,429728036138000),
  (5,0,2,251172394164000),
  (5,0,3,-41608242499250),
  (5,0,4,-7853098386750),
  (5,1,0,-653843827090750),
  (5,1,1,54747868567500),
  (5,1,2,93136109713875),
  (5,1,3,3999150892500),
  (5,1,4,-1962587786875),
  (5,2,0,348707257686180),
  (5,2,1,38941468942800),
  (5,2,2,-65037970927260),
  (5,2,3,625890335200),
  (5,2,4,2994483380580),
  (5,3,0,-28411073342785),
  (5,3,1,-36259598427600),
  (5,3,2,5463305188120),
  (5,3,3,3824955201600),
  (5,3,4,-68594749335),
  (5,4,0,-4492755755520),
  (5,4,1,198968253800),
  (5,4,2,1036981052640),
  (5,4,3,10098469200),
  (5,4,4,-39855435120),
  (6,0,0,47151574441850),
  (6,0,1,965700982697100),
  (6,0,2,-141095631025675),
  (6,0,3,-81977258648100),
  (6,0,4,6960431457325),
  (6,1,0,-123468624335730)]
set_option maxHeartbeats 0 in
def betaL_3 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(6,1,1,108163493441050),
  (6,1,2,50975932588710),
  (6,1,3,-5852924776050),
  (6,1,4,-2914835578230),
  (6,2,0,320465435802978),
  (6,2,1,-62091110686260),
  (6,2,2,-34148316317296),
  (6,2,3,5988966761160),
  (6,2,4,868233532218),
  (6,3,0,-63279035606166),
  (6,3,1,3914535407370),
  (6,3,2,15532068612312),
  (6,3,3,-137189498670),
  (6,3,4,-651237915696),
  (6,4,0,60624944743),
  (6,4,1,896048468640),
  (6,4,2,134728971324),
  (6,4,3,-79710870240),
  (6,4,4,-10589921792),
  (7,0,0,124017075882780),
  (7,0,1,104028120293045),
  (7,0,2,-118472695286730),
  (7,0,3,-6554737233870),
  (7,0,4,2690860076400),
  (7,1,0,252637943438553),
  (7,1,1,40253289773820),
  (7,1,2,-18212755463601),
  (7,1,3,-5239611242220),
  (7,1,4,-489351522002),
  (7,2,0,-58466174372916),
  (7,2,1,-34461261484896),
  (7,2,2,18600354106692),
  (7,2,3,1736467064436),
  (7,2,4,-879867931296),
  (7,3,0,-116284727570),
  (7,3,1,13619591011512),
  (7,3,2,1499396945805),
  (7,3,3,-1302475831392),
  (7,3,4,-134503659320),
  (7,4,0,830428297728),
  (7,4,1,129679736724),
  (7,4,2,-167968878096),
  (7,4,3,-21179843584),
  (7,4,4,3777817248),
  (8,0,0,28463262401245),
  (8,0,1,-248770208568126),
  (8,0,2,15430838968771),
  (8,0,3,17940866668086),
  (8,0,4,-1728249005401),
  (8,1,0,152678596033032)]
set_option maxHeartbeats 0 in
def betaL_4 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(8,1,1,-21615305038849),
  (8,1,2,-23909414696850),
  (8,1,3,-490963283811),
  (8,1,4,558701093418),
  (8,2,0,-95980504558139),
  (8,2,1,15605870726112),
  (8,2,2,12981858276872),
  (8,2,3,-1759735862592),
  (8,2,4,-437540798155),
  (8,3,0,13414885291362),
  (8,3,1,1567991695140),
  (8,3,2,-3115510322802),
  (8,3,3,-269007318640),
  (8,3,4,91504053324),
  (8,4,0,-14470486309),
  (8,4,1,-128113442976),
  (8,4,2,-35169250699),
  (8,4,3,7555634496),
  (8,4,4,1458639066),
  (9,0,0,-23754274678164),
  (9,0,1,-71171234559721),
  (9,0,2,26981040287076),
  (9,0,3,3783651268395),
  (9,0,4,-615440905836),
  (9,1,0,-17452017754265),
  (9,1,1,-21015388574364),
  (9,1,2,-3389030259595),
  (9,1,3,1119293955540),
  (9,1,4,261058322796),
  (9,2,0,-691868855406),
  (9,2,1,12113624744654),
  (9,2,2,-2398451239482),
  (9,2,3,-875081596310),
  (9,2,4,88021306632),
  (9,3,0,189291615693),
  (9,3,1,-2464272407106),
  (9,3,2,-598718048156),
  (9,3,3,183008106648),
  (9,3,4,29707211578),
  (9,4,0,-110485314144),
  (9,4,1,-24579328907),
  (9,4,2,15263499648),
  (9,4,3,2917278132),
  (9,4,4,-173580336),
  (10,0,0,-13331914450490),
  (10,0,1,32603722139940),
  (10,0,2,553047608231),
  (10,0,3,-1986658350696),
  (10,0,4,322499570027),
  (10,1,0,-37342726666320)]
set_option maxHeartbeats 0 in
def betaL_5 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(10,1,1,-2376255380785),
  (10,1,2,3331483275012),
  (10,1,3,474532704064),
  (10,1,4,4004567976),
  (10,2,0,14906147444822),
  (10,2,1,-1518583308186),
  (10,2,2,-2411084146399),
  (10,2,3,176042613264),
  (10,2,4,69605975528),
  (10,3,0,-2031333334854),
  (10,3,1,-464214388836),
  (10,3,2,364371231660),
  (10,3,3,59414423156),
  (10,3,4,-6364883844),
  (10,4,0,13851685967),
  (10,4,1,11485682400),
  (10,4,2,2112955658),
  (10,4,3,-347160672),
  (10,4,4,-24367902),
  (11,0,0,407448012534),
  (11,0,1,13560234686606),
  (11,0,2,-3114938925540),
  (11,0,3,-380358866580),
  (11,0,4,92743923144),
  (11,1,0,-5657930667391),
  (11,1,1,2780742313818),
  (11,1,2,1164971490138),
  (11,1,3,7285487568),
  (11,1,4,-16225796731),
  (11,2,0,283824629190),
  (11,2,1,-1973543348244),
  (11,2,2,246837476520),
  (11,2,3,139211951056),
  (11,2,4,-6058257264),
  (11,3,0,126424497603),
  (11,3,1,272867178336),
  (11,3,2,68722601125),
  (11,3,3,-12729767688),
  (11,3,4,-1915255020),
  (11,4,0,13171359936),
  (11,4,1,654316592),
  (11,4,2,-1471536144),
  (11,4,3,-48735804),
  (11,4,4,41283072),
  (12,0,0,1753518883428),
  (12,0,1,-2504715718080),
  (12,0,2,134151791719),
  (12,0,3,185962182504),
  (12,0,4,-50174516459),
  (12,1,0,3392666823876)]
set_option maxHeartbeats 0 in
def betaL_6 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(12,1,1,868652889410),
  (12,1,2,-65195814720),
  (12,1,3,-29246113650),
  (12,1,4,-2802751500),
  (12,2,0,-1682574676977),
  (12,2,1,158816169888),
  (12,2,2,282115204568),
  (12,2,3,-12116514528),
  (12,2,4,-5452049016),
  (12,3,0,260872446684),
  (12,3,1,39015389547),
  (12,3,2,-34060146516),
  (12,3,3,-3830510040),
  (12,3,4,703397712),
  (12,4,0,-2241740918),
  (12,4,1,-1297955808),
  (12,4,2,-312534),
  (12,4,3,82566144),
  (12,4,4,5262112),
  (13,0,0,213772490880),
  (13,0,1,-1095041207664),
  (13,0,2,294100763376),
  (13,0,3,-17922357522),
  (13,0,4,-10379177052),
  (13,1,0,755542397108),
  (13,1,1,-61979226600),
  (13,1,2,-36656538609),
  (13,1,3,-6261971736),
  (13,1,4,-1339443806),
  (13,2,0,150229998552),
  (13,2,1,212509229040),
  (13,2,2,-40797714216),
  (13,2,3,-10904098032),
  (13,2,4,1400142408),
  (13,3,0,-32743570781),
  (13,3,1,-27695262672),
  (13,3,2,-2930044728),
  (13,3,3,1406795424),
  (13,3,4,91560538),
  (13,4,0,-825489984),
  (13,4,1,24055368),
  (13,4,2,108122208),
  (13,4,3,10524224),
  (13,4,4,-1040400),
  (14,0,0,-99873325775),
  (14,0,1,283745150808),
  (14,0,2,-86833022564),
  (14,0,3,-28248200520),
  (14,0,4,5868119642),
  (14,1,0,-204441412548)]
set_option maxHeartbeats 0 in
def betaL_7 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(14,1,1,-16044549166),
  (14,1,2,11011339932),
  (14,1,3,-3077632404),
  (14,1,4,-734517228),
  (14,2,0,204242088916),
  (14,2,1,-34739456952),
  (14,2,2,-28066867960),
  (14,2,3,2800284816),
  (14,2,4,557678468),
  (14,3,0,-22274699964),
  (14,3,1,-1014789708),
  (14,3,2,2843443488),
  (14,3,3,183121076),
  (14,3,4,-58854816),
  (14,4,0,332451542),
  (14,4,1,66839136),
  (14,4,2,-12399592),
  (14,4,3,-2080800),
  (14,4,4,215016),
  (15,0,0,2937144552),
  (15,0,1,46900605575),
  (15,0,2,-38440461972),
  (15,0,3,4139956404),
  (15,0,4,730594416),
  (15,1,0,-1760390723),
  (15,1,1,13664443560),
  (15,1,2,-3390368218),
  (15,1,3,-1455430104),
  (15,1,4,-140031588),
  (15,2,0,-17572590264),
  (15,2,1,-22614818944),
  (15,2,2,4116757512),
  (15,2,3,1115356936),
  (15,2,4,-84200352),
  (15,3,0,5629704948),
  (15,3,1,2140045776),
  (15,3,2,-119957126),
  (15,3,3,-117709632),
  (15,3,4,-3208376),
  (15,4,0,26824320),
  (15,4,1,-17661704),
  (15,4,2,-4152048),
  (15,4,3,430032),
  (15,4,4,83232),
  (16,0,0,14276893600),
  (16,0,1,-37544682954),
  (16,0,2,8807270090),
  (16,0,3,2323315926),
  (16,0,4,-468986911),
  (16,1,0,29933083914)]
set_option maxHeartbeats 0 in
def betaL_8 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(16,1,1,-2127789079),
  (16,1,2,-2874685836),
  (16,1,3,-273075479),
  (16,1,4,-42377262),
  (16,2,0,-14791660759),
  (16,2,1,2716615104),
  (16,2,2,1607757878),
  (16,2,3,-168400704),
  (16,2,4,-13661623),
  (16,3,0,1143440292),
  (16,3,1,-211517664),
  (16,3,2,-173939070),
  (16,3,3,-6416752),
  (16,3,4,2184534),
  (16,4,0,-27969802),
  (16,4,1,-3111648),
  (16,4,2,1151459),
  (16,4,3,166464),
  (16,4,4,-4335),
  (17,0,0,504057732),
  (17,0,1,-2345179207),
  (17,0,2,2032338672),
  (17,0,3,-457580217),
  (17,0,4,19006626),
  (17,1,0,-338575705),
  (17,1,1,-2084050656),
  (17,1,2,-185229771),
  (17,1,3,-89856156),
  (17,1,4,-20502565),
  (17,2,0,2184435594),
  (17,2,1,1050079410),
  (17,2,2,-437410242),
  (17,2,3,-27323246),
  (17,2,4,9627588),
  (17,3,0,-631067061),
  (17,3,1,-115084254),
  (17,3,2,23421718),
  (17,3,3,4369068),
  (17,3,4,-293607),
  (17,4,0,1229808),
  (17,4,1,936443),
  (17,4,2,-50400),
  (17,4,3,-8670),
  (18,0,0,-780082947),
  (18,0,1,2080208184),
  (18,0,2,-933528041),
  (18,0,3,-32756196),
  (18,0,4,40863181),
  (18,1,0,-1717513626),
  (18,1,1,-38107891)]
set_option maxHeartbeats 0 in
def betaL_9 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(18,1,2,-77209644),
  (18,1,3,-41649702),
  (18,1,4,-2537220),
  (18,2,0,679299852),
  (18,2,1,-353209890),
  (18,2,2,-64946731),
  (18,2,3,19255176),
  (18,2,4,633732),
  (18,3,0,-16555056),
  (18,3,1,26630094),
  (18,3,2,3968982),
  (18,3,3,-587214),
  (18,3,4,-92922),
  (18,4,0,1173472),
  (18,4,1,-133632),
  (18,4,2,-57279),
  (18,4,4,289),
  (19,0,0,66922062),
  (19,0,1,-311655936),
  (19,0,2,-16891458),
  (19,0,3,67827708),
  (19,0,4,-2119668),
  (19,1,0,239299703),
  (19,1,1,-36089022),
  (19,1,2,-75265377),
  (19,1,3,-4960200),
  (19,1,4,-59585),
  (19,2,0,-224557746),
  (19,2,1,-51285108),
  (19,2,2,28034772),
  (19,2,3,1267464),
  (19,2,4,-290280),
  (19,3,0,39937471),
  (19,3,1,1784448),
  (19,3,2,-1891290),
  (19,3,3,-185844),
  (19,3,4,8398),
  (19,4,0,-290784),
  (19,4,1,-52944),
  (19,4,2,6720),
  (19,4,3,578),
  (20,0,0,47498287),
  (20,0,1,-108077664),
  (20,0,2,79804303),
  (20,0,3,2322444),
  (20,0,4,-1175350),
  (20,1,0,38823234),
  (20,1,1,-54567958),
  (20,1,2,-7179240),
  (20,1,3,-136884)]
set_option maxHeartbeats 0 in
def betaL_10 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(20,1,4,-245262),
  (20,2,0,-28994909),
  (20,2,1,18407184),
  (20,2,2,685316),
  (20,2,3,-580560),
  (20,2,4,39224),
  (20,3,0,-4519410),
  (20,3,1,-1597683),
  (20,3,2,95718),
  (20,3,3,16796),
  (20,4,0,-37147),
  (20,4,1,6720),
  (20,4,2,-175),
  (21,0,0,-6773232),
  (21,0,1,33736472),
  (21,0,2,-2346672),
  (21,0,3,-1877550),
  (21,0,4,412698),
  (21,1,0,-36681518),
  (21,1,1,-4570212),
  (21,1,2,587441),
  (21,1,3,-497052),
  (21,1,4,-45927),
  (21,2,0,9607236),
  (21,2,1,51584),
  (21,2,2,-1073724),
  (21,2,3,78448),
  (21,2,4,11604),
  (21,3,0,-1597347),
  (21,3,1,188640),
  (21,3,2,55408),
  (21,3,4,-323),
  (21,4,0,10944),
  (21,4,1,-464),
  (21,4,2,-384),
  (22,0,0,-1534268),
  (22,0,1,1856220),
  (22,0,2,-2421115),
  (22,0,3,636012),
  (22,0,4,45233),
  (22,1,0,-1682922),
  (22,1,1,643286),
  (22,1,2,-828210),
  (22,1,3,-91514),
  (22,1,4,3378),
  (22,2,0,-276502),
  (22,2,1,-783444),
  (22,2,2,100952),
  (22,2,3,23208),
  (22,2,4,-1006)]
set_option maxHeartbeats 0 in
def betaL_11 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(22,3,0,404850),
  (22,3,1,47010),
  (22,3,2,-11208),
  (22,3,3,-646),
  (22,4,0,-973),
  (22,4,1,-384),
  (22,4,2,20),
  (23,0,0,463164),
  (23,0,1,-1491901),
  (23,0,2,760734),
  (23,0,3,112842),
  (23,0,4,-11904),
  (23,1,0,956843),
  (23,1,1,-582948),
  (23,1,2,-148437),
  (23,1,3,6756),
  (23,1,4,-922),
  (23,2,0,-429012),
  (23,2,1,61728),
  (23,2,2,28980),
  (23,2,3,-2012),
  (23,3,0,24510),
  (23,3,1,-11208),
  (23,3,2,313),
  (23,4,0,-384),
  (23,4,1,20),
  (24,0,0,20477),
  (24,0,1,272598),
  (24,0,2,99031),
  (24,0,3,-16950),
  (24,0,4,1237),
  (24,1,0,-337164),
  (24,1,1,-102323),
  (24,1,2,14838),
  (24,1,3,-1861),
  (24,1,4,-378),
  (24,2,0,23131),
  (24,2,1,17376),
  (24,2,2,-3460),
  (24,2,4,35),
  (24,3,0,-15366),
  (24,3,1,636),
  (24,3,2,378),
  (24,4,0,31),
  (24,4,2,-1),
  (25,0,0,-15900),
  (25,0,1,59749),
  (25,0,2,-21804),
  (25,0,3,1933),
  (25,0,4,432)]
set_option maxHeartbeats 0 in
def betaL_12 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(25,1,0,-56791),
  (25,1,1,11460),
  (25,1,2,-2949),
  (25,1,3,-756),
  (25,1,4,14),
  (25,2,0,6366),
  (25,2,1,-2454),
  (25,2,2,-54),
  (25,2,3,70),
  (25,3,0,1311),
  (25,3,1,378),
  (25,3,2,-32),
  (25,4,1,-1),
  (26,0,0,1348),
  (26,0,1,-9900),
  (26,0,2,2257),
  (26,0,3,864),
  (26,0,4,-31),
  (26,1,0,8676),
  (26,1,1,-2027),
  (26,1,2,-1188),
  (26,1,3,28),
  (26,2,0,-1250),
  (26,2,1,-54),
  (26,2,2,87),
  (26,3,0,378),
  (26,3,1,-32),
  (26,4,0,-1),
  (27,0,0,378),
  (27,0,1,822),
  (27,0,2,864),
  (27,0,3,-44),
  (27,1,0,-1077),
  (27,1,1,-810),
  (27,1,2,52),
  (27,1,4,-1),
  (27,2,0,-54),
  (27,2,1,52),
  (27,3,0,-43),
  (27,3,2,1),
  (28,0,0,-42),
  (28,0,1,432),
  (28,0,2,-55),
  (28,0,4,1),
  (28,1,0,-432),
  (28,1,1,38),
  (28,1,3,-2),
  (28,2,0,17),
  (28,3,1,1),
  (29,0,1,-24)]
set_option maxHeartbeats 0 in
def betaL_13 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(29,0,3,2),
  (29,1,0,24),
  (29,1,2,-3),
  (29,3,0,1),
  (30,0,0,1),
  (30,0,2,2),
  (30,1,1,-2),
  (31,0,1,1),
  (31,1,0,-1)]
def betaL : List (ℕ × ℕ × ℕ × ℤ) :=
 betaL_0 ++ betaL_1 ++ betaL_2 ++ betaL_3 ++ betaL_4 ++ betaL_5 ++ betaL_6 ++ betaL_7 ++ betaL_8 ++ betaL_9 ++ betaL_10 ++ betaL_11 ++ betaL_12 ++ betaL_13
set_option maxHeartbeats 0 in
def lamL_0 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(18,5,0,-1),
  (0,0,0,-20097656250),
  (0,0,1,-6948046875),
  (0,0,2,-344531250),
  (0,0,3,-669921875),
  (0,1,0,73021484375),
  (0,1,1,-2687343750),
  (0,1,2,-7338515625),
  (0,2,0,-4019531250),
  (0,2,1,-8978484375),
  (0,2,2,542062500),
  (0,3,0,-16078125000),
  (0,3,1,-316968750),
  (0,3,2,865921875),
  (0,4,1,592593750),
  (0,4,2,41343750),
  (0,5,0,669921875),
  (0,5,1,-36750000),
  (0,5,2,13015625),
  (1,0,0,-17628515625),
  (1,0,1,-7256812500),
  (1,0,2,304828125),
  (1,0,3,-551250000),
  (1,1,0,58754062500),
  (1,1,1,6360440625),
  (1,1,2,-8031450000),
  (1,2,0,-3038000000),
  (1,2,1,-3386433750),
  (1,2,2,-285280625),
  (1,3,0,-12913031250),
  (1,3,1,-587317500),
  (1,3,2,971145000),
  (1,4,0,77328125),
  (1,4,1,40267500),
  (1,4,2,187289375),
  (1,5,0,588000000),
  (1,5,1,-24753750),
  (1,5,2,7140000),
  (2,0,0,7796906250),
  (2,0,1,513236250),
  (2,0,2,1417436250),
  (2,0,3,361003125),
  (2,1,0,-50387750000),
  (2,1,1,12006961500),
  (2,1,2,2075900875),
  (2,2,0,-2155860000),
  (2,2,1,6741170925),
  (2,2,2,-59011200),
  (2,3,0,9055392500),
  (2,3,1,-1076739150)]
set_option maxHeartbeats 0 in
def lamL_1 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(2,3,2,60542225),
  (2,4,0,469638750),
  (2,4,1,-652586100),
  (2,4,2,72336900),
  (2,5,0,-349265000),
  (2,5,1,13447200),
  (2,5,2,-5655050),
  (3,0,0,14166231250),
  (3,0,1,3237201750),
  (3,0,2,828908125),
  (3,0,3,487656000),
  (3,1,0,-62130246750),
  (3,1,1,1691925450),
  (3,1,2,5881385700),
  (3,2,0,1163086325),
  (3,2,1,3077488830),
  (3,2,2,626875205),
  (3,3,0,12360588150),
  (3,3,1,-654849315),
  (3,3,2,-477671190),
  (3,4,0,104293600),
  (3,4,1,-261518910),
  (3,4,2,-100153160),
  (3,5,0,-508243200),
  (3,5,1,14432195),
  (3,5,2,-4675680),
  (4,0,0,3336144750),
  (4,0,1,866992800),
  (4,0,2,-411550650),
  (4,0,3,17471400),
  (4,1,0,1946767700),
  (4,1,1,-6183743910),
  (4,1,2,1340869190),
  (4,2,0,3425878770),
  (4,2,1,-2290827023),
  (4,2,2,123722982),
  (4,3,0,652617565),
  (4,3,1,308143164),
  (4,3,2,-272183651),
  (4,4,0,-298473990),
  (4,4,1,192252881),
  (4,4,2,-66024054),
  (4,5,0,-26248545),
  (4,5,1,635088),
  (4,5,2,210783),
  (5,0,0,-2336547400),
  (5,0,1,-304005390),
  (5,0,2,-539343100),
  (5,0,3,-137908080),
  (5,1,0,21778695330)]
set_option maxHeartbeats 0 in
def lamL_2 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(5,1,1,-3221780903),
  (5,1,2,-1328310558),
  (5,2,0,1063631538),
  (5,2,1,-1239331572),
  (5,2,2,-320845431),
  (5,3,0,-3627921894),
  (5,3,1,482578241),
  (5,3,2,10443348),
  (5,4,0,-109571121),
  (5,4,1,133740336),
  (5,4,2,11095149),
  (5,5,0,141948672),
  (5,5,1,-1912112),
  (5,5,2,768672),
  (6,0,0,-1446156360),
  (6,0,1,-33311981),
  (6,0,2,-94772862),
  (6,0,3,-36643328),
  (6,1,0,5274714185),
  (6,1,1,598228704),
  (6,1,2,-615621459),
  (6,2,0,-897056418),
  (6,2,1,423706181),
  (6,2,2,-118705116),
  (6,3,0,-1107305862),
  (6,3,1,121010286),
  (6,3,2,58727529),
  (6,4,0,70191798),
  (6,4,1,-1451366),
  (6,4,2,14954904),
  (6,5,0,38344657),
  (6,5,1,-247584),
  (6,5,2,89012),
  (7,0,0,-284880975),
  (7,0,1,82133262),
  (7,0,2,71928615),
  (7,0,3,13072032),
  (7,1,0,-2707434642),
  (7,1,1,810788684),
  (7,1,2,85647192),
  (7,2,0,-500791822),
  (7,2,1,301374642),
  (7,2,2,49934125),
  (7,3,0,320183214),
  (7,3,1,-51958979),
  (7,3,2,15766902),
  (7,4,0,26999545),
  (7,4,1,-17564250),
  (7,4,2,824798),
  (7,5,0,-13593120)]
set_option maxHeartbeats 0 in
def lamL_3 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(7,5,1,25305),
  (7,5,2,-24480),
  (8,0,0,-36848244),
  (8,0,1,222812),
  (8,0,2,30172074),
  (8,0,3,5047194),
  (8,1,0,-1143242443),
  (8,1,1,110972802),
  (8,1,2,78896134),
  (8,2,0,17550054),
  (8,2,1,-20473269),
  (8,2,2,26602002),
  (8,3,0,151007434),
  (8,3,1,-30576036),
  (8,3,2,-1939525),
  (8,4,0,-10462686),
  (8,4,1,-3187461),
  (8,4,2,-1098054),
  (8,5,0,-5161511),
  (8,5,1,-59184),
  (8,5,2,8007),
  (9,0,0,12185045),
  (9,0,1,-21300846),
  (9,0,2,780856),
  (9,0,3,-600624),
  (9,1,0,69067602),
  (9,1,1,-53422539),
  (9,1,2,-1201194),
  (9,2,0,32548922),
  (9,2,1,-33891276),
  (9,2,2,-1794129),
  (9,3,0,-12677874),
  (9,3,1,-3710607),
  (9,3,2,-883872),
  (9,4,0,-2684531),
  (9,4,1,94716),
  (9,4,2,17385),
  (9,5,0,684288),
  (9,5,1,-17278),
  (9,5,2,3264),
  (10,0,0,24746940),
  (10,0,1,-7140447),
  (10,0,2,-366642),
  (10,0,3,-84318),
  (10,1,0,45726845),
  (10,1,1,-10735860),
  (10,1,2,-4440795),
  (10,2,0,-1024746),
  (10,2,1,-2437073),
  (10,2,2,-1501896)]
set_option maxHeartbeats 0 in
def lamL_4 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(10,3,0,-1420694),
  (10,3,1,-270450),
  (10,3,2,197883),
  (10,4,0,1603962),
  (10,4,1,-153592),
  (10,4,2,66660),
  (10,5,0,93589),
  (10,5,1,768),
  (10,5,2,-170),
  (11,0,0,11076665),
  (11,0,1,-840702),
  (11,0,2,425787),
  (11,0,3,142848),
  (11,1,0,-11947398),
  (11,1,1,2136106),
  (11,1,2,614148),
  (11,2,0,3992156),
  (11,2,1,616290),
  (11,2,2,297815),
  (11,3,0,5183298),
  (11,3,1,-419857),
  (11,3,2,35286),
  (11,4,0,220525),
  (11,4,1,-80178),
  (11,4,2,-10628),
  (11,5,0,-146880),
  (11,5,1,-411),
  (12,0,0,2361228),
  (12,0,1,-198860),
  (12,0,2,92994),
  (12,0,3,18208),
  (12,1,0,80971),
  (12,1,1,-102234),
  (12,1,2,277862),
  (12,2,0,2851878),
  (12,2,1,-356493),
  (12,2,2,69018),
  (12,3,0,743284),
  (12,3,1,-113460),
  (12,3,2,-19865),
  (12,4,0,-129330),
  (12,4,1,-6945),
  (12,4,2,-3402),
  (12,5,0,-17627),
  (12,5,1,-240),
  (12,5,2,17),
  (13,0,0,656339),
  (13,0,1,-105546),
  (13,0,2,-8464),
  (13,0,3,-3600)]
set_option maxHeartbeats 0 in
def lamL_5 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(13,1,0,1846758),
  (13,1,1,-301017),
  (13,1,2,-44274),
  (13,2,0,273782),
  (13,2,1,-118836),
  (13,2,2,-23477),
  (13,3,0,-151074),
  (13,3,1,-6069),
  (13,3,2,-2268),
  (13,4,0,-635),
  (13,4,1,-24),
  (13,4,2,395),
  (13,5,0,3840),
  (13,5,1,4),
  (14,0,0,243768),
  (14,0,1,-21699),
  (14,0,2,-426),
  (14,0,3,744),
  (14,1,0,157163),
  (14,1,1,-25416),
  (14,1,2,-8861),
  (14,2,0,7482),
  (14,2,1,-2401),
  (14,2,2,-2268),
  (14,3,0,25582),
  (14,3,1,-942),
  (14,3,2,395),
  (14,4,0,7026),
  (14,4,1,-302),
  (14,5,0,-765),
  (15,0,0,44339),
  (15,0,1,-1638),
  (15,0,2,577),
  (15,0,3,288),
  (15,1,0,-4038),
  (15,1,1,3008),
  (15,1,2,1728),
  (15,2,0,37278),
  (15,2,1,-210),
  (15,2,2,567),
  (15,3,0,13722),
  (15,3,1,-521),
  (15,3,2,-54),
  (15,4,0,-837),
  (15,4,1,-54),
  (15,4,2,-18),
  (15,5,0,-288),
  (15,5,1,-1),
  (16,0,0,5934),
  (16,0,1,-277)]
set_option maxHeartbeats 0 in
def lamL_6 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(16,0,3,-15),
  (16,1,0,18888),
  (16,1,1,-1020),
  (16,1,2,-9),
  (16,2,0,6132),
  (16,2,1,-536),
  (16,2,2,-54),
  (16,3,0,-978),
  (16,3,1,-54),
  (16,3,2,-18),
  (16,4,0,-234),
  (16,4,1,-1),
  (16,5,0,16),
  (17,0,0,1992),
  (17,0,1,-102),
  (17,0,2,-9),
  (17,1,0,2946),
  (17,1,1,-230),
  (17,1,2,-54),
  (17,2,0,-226),
  (17,2,1,-54),
  (17,2,2,-18),
  (17,3,0,-180),
  (17,3,1,-1),
  (17,4,0,34),
  (18,0,0,330),
  (18,0,1,-11),
  (18,0,3,1),
  (18,1,0,-65),
  (18,2,0,114),
  (18,3,0,58),
  (19,0,0,17),
  (19,1,0,60),
  (19,2,0,31),
  (19,4,0,-1),
  (20,0,0,6),
  (20,1,0,13),
  (20,3,0,-1),
  (21,0,0,1)]
def lamL : List (ℕ × ℕ × ℕ × ℤ) :=
 lamL_0 ++ lamL_1 ++ lamL_2 ++ lamL_3 ++ lamL_4 ++ lamL_5 ++ lamL_6
set_option maxHeartbeats 0 in
def gammaL_0 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(0,0,0,586181640625),
  (0,0,1,341660156250),
  (0,0,2,-144492578125),
  (0,0,3,-56617968750),
  (0,0,4,16097265625),
  (0,1,1,-1435642578125),
  (0,1,2,332909062500),
  (0,1,3,133651328125),
  (0,1,4,-31490156250),
  (0,2,1,418031250000),
  (0,2,2,-2619203125),
  (0,2,3,-81410437500),
  (0,2,4,15170093750),
  (0,3,1,125275390625),
  (0,3,2,-67473000000),
  (0,3,3,12287515625),
  (0,3,4,78093750),
  (0,4,1,-32156250000),
  (0,4,2,13152671875),
  (0,4,3,-1249500000),
  (0,4,4,221265625),
  (1,0,0,301464843750),
  (1,0,1,318232031250),
  (1,0,2,-80321062500),
  (1,0,3,-66591656250),
  (1,0,4,16157531250),
  (1,1,0,1435642578125),
  (1,1,1,-1123631250000),
  (1,1,2,-111234725000),
  (1,1,3,183558112500),
  (1,1,4,-26715521875),
  (1,2,0,-418031250000),
  (1,2,1,105366843750),
  (1,2,2,48019492500),
  (1,2,3,-43731502500),
  (1,2,4,9231442500),
  (1,3,0,-125275390625),
  (1,3,1,173717250000),
  (1,3,2,-43259728750),
  (1,3,3,-5184795000),
  (1,3,4,2763105625),
  (1,4,0,32156250000),
  (1,4,1,-34007531250),
  (1,4,2,12029430000),
  (1,4,3,-841627500),
  (1,4,4,121380000),
  (2,0,0,-506709765625),
  (2,0,1,-80983218750),
  (2,0,2,130802833750),
  (2,0,3,-11370513750)]
set_option maxHeartbeats 0 in
def gammaL_1 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(2,0,4,-2140800625),
  (2,1,0,790722187500),
  (2,1,1,1146950240625),
  (2,1,2,-579242624250),
  (2,1,3,4919459625),
  (2,1,4,13505468250),
  (2,2,0,-102747640625),
  (2,2,1,-277728622500),
  (2,2,2,20923675025),
  (2,2,3,29017317300),
  (2,2,4,-4424635850),
  (2,3,0,-106244250000),
  (2,3,1,-67421064375),
  (2,3,2,61233731700),
  (2,3,3,-17044760475),
  (2,3,4,1458329700),
  (2,4,0,20854859375),
  (2,4,1,12452790000),
  (2,4,2,-6234899975),
  (2,4,3,457204800),
  (2,4,4,-96135850),
  (3,0,0,-482658750000),
  (3,0,1,-232947302500),
  (3,0,2,143029911000),
  (3,0,3,21558035750),
  (3,0,4,-9174890250),
  (3,1,0,-1169366843750),
  (3,1,1,1357123250250),
  (3,1,2,-138825675400),
  (3,1,3,-110544918300),
  (3,1,4,19016847975),
  (3,2,0,311119567500),
  (3,2,1,-135516439675),
  (3,2,2,6587992440),
  (3,2,3,16719938980),
  (3,2,4,-5012758260),
  (3,3,0,98393277500),
  (3,3,1,-161004575400),
  (3,3,2,49777488820),
  (3,3,3,-2074848060),
  (3,3,4,-1457256405),
  (3,4,0,-23232720000),
  (3,4,1,26739098575),
  (3,4,2,-9726795360),
  (3,4,3,490694630),
  (3,4,4,-79486560),
  (4,0,0,51247250625),
  (4,0,1,-104518507500),
  (4,0,2,10326272700),
  (4,0,3,15774804900)]
set_option maxHeartbeats 0 in
def gammaL_2 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(4,0,4,-3250693425),
  (4,1,0,-929948582250),
  (4,1,1,-75281538500),
  (4,1,2,265217059320),
  (4,1,3,-48229759910),
  (4,1,4,269269770),
  (4,2,0,143154173400),
  (4,2,1,36617173620),
  (4,2,2,12750281256),
  (4,2,3,-3668041848),
  (4,2,4,-1154132934),
  (4,3,0,104877544950),
  (4,3,1,-19070153890),
  (4,3,2,-12991104852),
  (4,3,3,6648964466),
  (4,3,4,-1111612422),
  (4,4,0,-19883836725),
  (4,4,1,4229465520),
  (4,4,2,-687760374),
  (4,4,3,21592992),
  (4,4,4,3583311),
  (5,0,0,219337851000),
  (5,0,1,9109490800),
  (5,0,2,-47329806480),
  (5,0,3,4271041240),
  (5,0,4,976051770),
  (5,1,0,235903276150),
  (5,1,1,-523363242930),
  (5,1,2,129861935186),
  (5,1,3,16636976832),
  (5,1,4,-4681598159),
  (5,2,0,-81453925860),
  (5,2,1,29759354843),
  (5,2,2,-2635845012),
  (5,2,3,1545548336),
  (5,2,4,181208916),
  (5,3,0,-16425680080),
  (5,3,1,50298720444),
  (5,3,2,-17616277700),
  (5,3,3,2351781360),
  (5,3,4,156111629),
  (5,4,0,4918745040),
  (5,4,1,-6459803657),
  (5,4,2,2556341136),
  (5,4,3,-65011808),
  (5,4,4,13067424),
  (6,0,0,74544013275),
  (6,0,1,30481218960),
  (6,0,2,-23595404569),
  (6,0,3,-515342148)]
set_option maxHeartbeats 0 in
def gammaL_3 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(6,0,4,868346656),
  (6,1,0,355185633660),
  (6,1,1,-131864284296),
  (6,1,2,-36404451366),
  (6,1,3,14569647430),
  (6,1,4,-563688000),
  (6,2,0,-54804939229),
  (6,2,1,2654216160),
  (6,2,2,-11302727062),
  (6,2,3,2908597944),
  (6,2,4,359682704),
  (6,3,0,-36691097232),
  (6,3,1,15362463528),
  (6,3,2,-485667270),
  (6,3,3,-654434002),
  (6,3,4,250024440),
  (6,4,0,6753005251),
  (6,4,1,-2269312512),
  (6,4,2,689706271),
  (6,4,3,-8417856),
  (6,4,4,1513204),
  (7,0,0,-24460733850),
  (7,0,1,16352689470),
  (7,0,2,-232078350),
  (7,0,3,-1112225646),
  (7,0,4,116523534),
  (7,1,0,31215261045),
  (7,1,1,67661142372),
  (7,1,2,-31170022739),
  (7,1,3,209961612),
  (7,1,4,653430227),
  (7,2,0,8662428960),
  (7,2,1,863093292),
  (7,2,2,-3956025276),
  (7,2,3,-390899796),
  (7,2,4,191305404),
  (7,3,0,-2937893889),
  (7,3,1,-5934936924),
  (7,3,2,2078069033),
  (7,3,3,-375688404),
  (7,3,4,14451751),
  (7,4,0,-229135056),
  (7,4,1,472231758),
  (7,4,2,-240305760),
  (7,4,3,860370),
  (7,4,4,-416160),
  (8,0,0,-22468206845),
  (8,0,1,3826909236),
  (8,0,2,3040447170),
  (8,0,3,-511036728)]
set_option maxHeartbeats 0 in
def gammaL_4 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(8,0,4,-42962793),
  (8,1,0,-48162937608),
  (8,1,1,32047213766),
  (8,1,2,60235632),
  (8,1,3,-1652964268),
  (8,1,4,50590458),
  (8,2,0,10048218368),
  (8,2,1,1862996688),
  (8,2,2,866242638),
  (8,2,3,-803287152),
  (8,2,4,3244650),
  (8,3,0,5180435256),
  (8,3,1,-2288033342),
  (8,3,2,-45646560),
  (8,3,3,-13369148),
  (8,3,4,-19673046),
  (8,4,0,-1100509532),
  (8,4,1,191935728),
  (8,4,2,-85087962),
  (8,4,3,-2012256),
  (8,4,4,136119),
  (9,0,0,-4166821020),
  (9,0,1,-720609770),
  (9,0,2,957634206),
  (9,0,3,-87812752),
  (9,0,4,-9007338),
  (9,1,0,-10765240298),
  (9,1,1,-578558724),
  (9,1,2,2691386511),
  (9,1,3,-109911984),
  (9,1,4,-85813033),
  (9,2,0,-996778272),
  (9,2,1,689814552),
  (9,2,2,742765188),
  (9,2,3,-110625680),
  (9,2,4,-22194228),
  (9,3,0,708286682),
  (9,3,1,473931564),
  (9,3,2,-128759289),
  (9,3,3,-4126200),
  (9,3,4,1819),
  (9,4,0,43720464),
  (9,4,1,-45252714),
  (9,4,2,14487216),
  (9,4,3,-587452),
  (9,4,4,55488),
  (10,0,0,723096974),
  (10,0,1,-884398140),
  (10,0,2,143999905),
  (10,0,3,3865392)]
set_option maxHeartbeats 0 in
def gammaL_5 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(10,0,4,2467772),
  (10,1,0,872049480),
  (10,1,1,-1367258734),
  (10,1,2,-22938486),
  (10,1,3,137288296),
  (10,1,4,-6043800),
  (10,2,0,-1524840098),
  (10,2,1,-176839656),
  (10,2,2,186259352),
  (10,2,3,38976864),
  (10,2,4,-638960),
  (10,3,0,-302621040),
  (10,3,1,99403954),
  (10,3,2,83190006),
  (10,3,3,-6572536),
  (10,3,4,1146276),
  (10,4,0,127967102),
  (10,4,1,4569216),
  (10,4,2,1790119),
  (10,4,3,26112),
  (10,4,4,-2890),
  (11,0,0,363844680),
  (11,0,1,-303754130),
  (11,0,2,48589482),
  (11,0,3,93738),
  (11,0,4,395682),
  (11,1,0,-324593736),
  (11,1,1,161241240),
  (11,1,2,-146881567),
  (11,1,3,11479740),
  (11,1,4,6058213),
  (11,2,0,46056216),
  (11,2,1,-239062690),
  (11,2,2,48028644),
  (11,2,3,1990716),
  (11,2,4,1739556),
  (11,3,0,28272732),
  (11,3,1,-80969148),
  (11,3,2,27533221),
  (11,3,3,-149028),
  (11,3,4,-187663),
  (11,4,0,-16628016),
  (11,4,1,11902444),
  (11,4,2,-2491200),
  (11,4,3,-13974),
  (12,0,0,101972134),
  (12,0,1,-70995672),
  (12,0,2,18520586),
  (12,0,3,-1304580),
  (12,0,4,-203039)]
set_option maxHeartbeats 0 in
def gammaL_6 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(12,1,0,-78981228),
  (12,1,1,-23209688),
  (12,1,2,21352956),
  (12,1,3,-5829418),
  (12,1,4,-168042),
  (12,2,0,160184368),
  (12,2,1,-75767976),
  (12,2,2,8468828),
  (12,2,3,-2682696),
  (12,2,4,-114970),
  (12,3,0,21578388),
  (12,3,1,-14531620),
  (12,3,2,-2854020),
  (12,3,3,135934),
  (12,3,4,-61914),
  (12,4,0,-13241230),
  (12,4,1,955728),
  (12,4,2,-258518),
  (12,4,3,-8160),
  (12,4,4,289),
  (13,0,0,66163944),
  (13,0,1,-24151526),
  (13,0,2,2603934),
  (13,0,3,-79424),
  (13,0,4,-32706),
  (13,1,0,118615992),
  (13,1,1,-54942120),
  (13,1,2,4186047),
  (13,1,3,644304),
  (13,1,4,-329397),
  (13,2,0,10956696),
  (13,2,1,-10383718),
  (13,2,2,352548),
  (13,2,3,139424),
  (13,2,4,-99684),
  (13,3,0,-6430884),
  (13,3,1,2075700),
  (13,3,2,-45129),
  (13,3,3,-61056),
  (13,3,4,6783),
  (13,4,0,1453872),
  (13,4,1,-196424),
  (13,4,2,69840),
  (13,4,3,136),
  (14,0,0,26525006),
  (14,0,1,-7908672),
  (14,0,2,51345),
  (14,0,3,90372),
  (14,0,4,7308),
  (14,1,0,28153224)]
set_option maxHeartbeats 0 in
def gammaL_7 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(14,1,1,-7115600),
  (14,1,2,-2553210),
  (14,1,3,480314),
  (14,1,4,43848),
  (14,2,0,563134),
  (14,2,1,-3246912),
  (14,2,2,618126),
  (14,2,3,164808),
  (14,2,4,14616),
  (14,3,0,-218928),
  (14,3,1,-311296),
  (14,3,2,501462),
  (14,3,3,3154),
  (14,4,0,471806),
  (14,4,1,164160),
  (14,4,2,-12975),
  (15,0,0,5413380),
  (15,0,1,-1360646),
  (15,0,2,55638),
  (15,0,3,9758),
  (15,0,4,858),
  (15,1,0,2700758),
  (15,1,1,-397956),
  (15,1,2,-133737),
  (15,1,3,6612),
  (15,1,4,11489),
  (15,2,0,3837504),
  (15,2,1,-1340244),
  (15,2,2,136908),
  (15,2,3,3700),
  (15,2,4,3348),
  (15,3,0,408154),
  (15,3,1,-250836),
  (15,3,2,17835),
  (15,3,3,3636),
  (15,3,4,-323),
  (15,4,0,-225840),
  (15,4,1,35586),
  (15,4,2,-4608),
  (15,4,3,-34),
  (16,0,0,1180723),
  (16,0,1,-209406),
  (16,0,2,15063),
  (16,0,3,-1530),
  (16,0,4,-288),
  (16,1,0,2474904),
  (16,1,1,-602513),
  (16,1,2,17316),
  (16,1,3,-3585),
  (16,1,4,-1728)]
set_option maxHeartbeats 0 in
def gammaL_8 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(16,2,0,697664),
  (16,2,1,-208512),
  (16,2,2,-30585),
  (16,2,3,-1620),
  (16,2,4,-576),
  (16,3,0,-127656),
  (16,3,1,-9115),
  (16,3,2,-11016),
  (16,3,3,-285),
  (16,4,0,-23036),
  (16,4,1,-3168),
  (16,4,2,291),
  (17,0,0,396198),
  (17,0,1,-67728),
  (17,0,2,-3906),
  (17,0,3,306),
  (17,1,0,585333),
  (17,1,1,-105804),
  (17,1,2,-27147),
  (17,1,3,1836),
  (17,2,0,6480),
  (17,2,1,-23526),
  (17,2,2,-3240),
  (17,2,3,612),
  (17,3,0,-18657),
  (17,3,1,1044),
  (17,3,2,2163),
  (17,4,0,7776),
  (17,4,1,684),
  (18,0,0,73515),
  (18,0,1,-10710),
  (18,0,2,-879),
  (18,0,3,102),
  (18,0,4,9),
  (18,1,0,38028),
  (18,1,1,-811),
  (18,1,2,-2544),
  (18,1,3,239),
  (18,1,4,54),
  (18,2,0,35795),
  (18,2,1,-6420),
  (18,2,2,991),
  (18,2,3,108),
  (18,2,4,18),
  (18,3,0,6336),
  (18,3,1,-803),
  (18,3,2,390),
  (18,3,3,19),
  (18,4,0,-941),
  (18,4,1,336)]
set_option maxHeartbeats 0 in
def gammaL_9 : List (ℕ × ℕ × ℕ × ℤ) :=
 [(18,4,2,-16),
  (19,0,0,8568),
  (19,0,1,-578),
  (19,0,2,54),
  (19,1,0,20054),
  (19,1,1,-1986),
  (19,1,2,99),
  (19,2,0,7932),
  (19,2,1,-955),
  (19,2,2,-108),
  (19,3,0,-752),
  (19,3,1,-108),
  (19,3,2,-45),
  (19,4,0,-336),
  (19,4,1,-11),
  (20,0,0,2481),
  (20,0,1,-204),
  (20,0,2,-18),
  (20,1,0,4422),
  (20,1,1,-460),
  (20,1,2,-108),
  (20,2,0,-72),
  (20,2,1,-108),
  (20,2,2,-36),
  (20,3,0,-282),
  (20,3,1,-2),
  (20,4,0,27),
  (21,0,0,432),
  (21,0,1,-34),
  (21,0,2,-6),
  (21,1,0,122),
  (21,1,1,-6),
  (21,1,2,-13),
  (21,2,0,108),
  (21,2,1,-13),
  (21,3,0,28),
  (21,3,2,1),
  (21,4,1,1),
  (22,0,0,23),
  (22,1,0,60),
  (22,2,0,31),
  (22,4,0,-1),
  (23,0,0,6),
  (23,1,0,13),
  (23,3,0,-1),
  (24,0,0,1)]
def gammaL : List (ℕ × ℕ × ℕ × ℤ) :=
 gammaL_0 ++ gammaL_1 ++ gammaL_2 ++ gammaL_3 ++ gammaL_4 ++ gammaL_5 ++ gammaL_6 ++ gammaL_7 ++ gammaL_8 ++ gammaL_9
end A329073.DeckData
end
section
namespace A329073.DeckCert
open A329105
open PackedLaurent (Form)
open PackedLaurent.Form (denotation mass sum mul add sub pow constant)
open A328786.ParamPacked
open CartierResidue AddMonoidAlgebra
open SparseLaurent (Exp)
open A329073.DeckData
abbrev Mono := ℕ × ℕ × ℕ × ℤ
def atom3 (e : Mono) : Form := .atom ((e.1:ℤ),(e.2.1:ℤ),(e.2.2.1:ℤ),0) e.2.2.2
def poly (L : List Mono) : Form := sum (L.map atom3)
def PXYl : List Mono := HeckeData.terms.map fun e => (e.1,e.2.1,0,e.2.2)
def PXTl : List Mono := HeckeData.terms.map fun e => (e.1,0,e.2.1,e.2.2)
def PTYl : List Mono := HeckeData.terms.map fun e => (0,e.2.1,e.1,e.2.2)
def TmXl : List Mono := [(0,0,1,1),(1,0,0,-1)]
def lhsA : Form := mul (pow (poly Dl) 5) (poly PXTl)
def rhsA : Form := add (mul (poly alphaL) (poly Kl)) (mul (poly betaL) (poly PXYl))
def lhsB : Form := mul (pow (poly Dl) 4) (poly PTYl)
def rhsB : Form := add (mul (mul (poly TmXl) (poly Kl)) (poly lamL)) (mul (poly gammaL) (poly PXYl))
def w1 : Exp →+ ℤ where
 toFun e := e.1
 map_zero' := rfl
 map_add' _ _ := rfl
def w2 : Exp →+ ℤ where
 toFun e := e.2.1
 map_zero' := rfl
 map_add' _ _ := rfl
def w3 : Exp →+ ℤ where
 toFun e := e.2.2.1
 map_zero' := rfl
 map_add' _ _ := rfl
def w4 : Exp →+ ℤ where
 toFun e := e.2.2.2
 map_zero' := rfl
 map_add' _ _ := rfl
def encode : Exp →+ ℤ where
 toFun e := e.1+75*e.2.1+1575*e.2.2.1
 map_zero' := rfl
 map_add' e f := by
   rcases e with ⟨a,b,c,d⟩
   rcases f with ⟨u,v,w,s⟩
   change (a+u)+75*(b+v)+1575*(c+w)=(a+75*b+1575*c)+(u+75*v+1575*w)
   ring
def box3 : Set Exp := {e | e.1.natAbs≤ 37 ∧ e.2.1.natAbs≤ 10 ∧ e.2.2.1.natAbs≤ 6 ∧ e.2.2.2=0}
lemma encode_inj : Set.InjOn encode box3 := by
 rintro ⟨i,j,k,l⟩ hi ⟨a,b,c,d⟩ hj hj'
 change i+75*j+1575*k=a+75*b+1575*c at hj'
 change i.natAbs≤ 37 ∧ j.natAbs≤ 10 ∧ k.natAbs≤ 6 ∧ l=0 at hi
 change a.natAbs≤ 37 ∧ b.natAbs≤ 10 ∧ c.natAbs≤ 6 ∧ d=0 at hj
 obtain ⟨h1,h2,h3,h4⟩ := hi
 obtain ⟨g1,g2,g3,g4⟩ := hj
 have hk : k=c := by omega
 have hb : j=b := by omega
 have ha : i=a := by omega
 rw [ha,hb,hk,h4,g4]
def nzBound (w : Exp →+ ℤ) : Form → ℕ
 | .atom e n => if n=0 then 0 else (w e).natAbs
 | .add a b => max (nzBound w a) (nzBound w b)
 | .mul a b => nzBound w a+nzBound w b
lemma bound_coord (w : Exp →+ ℤ) (f : Form) (e : Exp)
   (he : e ∈ (denotation f).coeff.support) : (w e).natAbs≤ nzBound w f := by
 classical
 induction f generalizing e with
 | atom a n =>
   have he' : e=a := Finset.mem_singleton.mp (Finsupp.support_single_subset he)
   subst e
   have hn : n≠0 := by
     intro hn
     subst n
     simp [denotation] at he
   simp [nzBound,hn]
 | add a b ha hb =>
   change e ∈ ((denotation a).coeff+(denotation b).coeff).support at he
   change _≤ max (nzBound w a) (nzBound w b)
   rcases Finset.mem_union.mp (Finsupp.support_add he) with h|h
   · exact (ha _ h).trans (le_max_left ..)
   · exact (hb _ h).trans (le_max_right ..)
 | mul a b ha hb =>
   obtain ⟨s,hs,t,ht,rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset (denotation a) (denotation b) he)
   change _≤ nzBound w a+nzBound w b
   rw [map_add]
   exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (ha _ hs) (hb _ ht))
abbrev bits : ℕ := 80
abbrev B : ℤ := 2^bits
def Checks (f g : Form) : Prop :=
 nzBound w1 (sub f g)≤ 37 ∧ nzBound w2 (sub f g)≤ 10 ∧ nzBound w3 (sub f g)≤ 6 ∧
   nzBound w4 (sub f g)=0 ∧ mass (sub f g)< B.natAbs ∧ (pack2WithLowest encode bits (sub f g)).2=0
lemma eq_of_checks (f g : Form) (h : Checks f g) : denotation f=denotation g := by
 obtain ⟨h1,h2,h3,h4,hm,hp⟩ := h
 have hbox : ↑(denotation (sub f g)).coeff.support ⊆ box3 := by
   intro e he
   have e1 := (bound_coord w1 _ e he).trans h1
   have e2 := (bound_coord w2 _ e he).trans h2
   have e3 := (bound_coord w3 _ e he).trans h3
   have e4 := (bound_coord w4 _ e he).trans h4.le
   exact ⟨e1,e2,e3,Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero e4)⟩
 have hp' : pack encode B (sub f g)=0 := by
   rw [pack2WithLowest_correct,pack2_eq] at hp
   exact hp
 have hR := zero_of_pack_zero encode B (pow_ne_zero bits (by decide : (2:ℤ)≠0)) (sub f g) box3
   encode_inj hbox hm hp'
 have hneg : (single (0:Exp) (-1):Laurent Exp)= -1 := by
   change (AddMonoidAlgebra.singleZeroRingHom : ℤ →+* Laurent Exp) (-1)=_
   rw [map_neg,map_one]
 change denotation f+single (0:Exp) (-1)*denotation g=0 at hR
 rw [hneg,neg_one_mul,←sub_eq_add_neg,sub_eq_zero] at hR
 exact hR
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checksA : Checks lhsA rhsA := by unfold Checks; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checksB : Checks lhsB rhsB := by unfold Checks; decide +kernel
lemma certA : denotation lhsA=denotation rhsA := eq_of_checks _ _ checksA
lemma certB : denotation lhsB=denotation rhsB := eq_of_checks _ _ checksB
end A329073.DeckCert
end
section
namespace A329073.Deck
open PowerSeries
open A329073.HeckeCusp A329073.IntegralHecke
open A329105 CartierResidue AddMonoidAlgebra
open PackedLaurent (Form)
open PackedLaurent.Form (denotation mul add sub pow sum constant)
open SparseLaurent (Exp)
open A329073.DeckCert A329073.DeckData
noncomputable section
def curveG {S : Type*} [CommRing S] (a b : S) : S :=
 (HeckeData.terms.map fun e => (e.2.2:S)*a^(6-e.1)*b^(6-e.2.1)).sum
def evL {S : Type*} [CommRing S] (L : List Mono) (a b c : S) : S :=
 (L.map fun e => (e.2.2.2:S)*a^e.1*b^e.2.1*c^e.2.2.1).sum
def homL {S : Type*} [CommRing S] (L : List Mono) (nA nB nC : ℕ) (a b c : S) : S :=
 (L.map fun e => (e.2.2.2:S)*a^(nA-e.1)*b^(nB-e.2.1)*c^(nC-e.2.2.1)).sum
section Maps
variable {S S' F : Type*} [CommRing S] [CommRing S'] [FunLike F S S'] [RingHomClass F S S'] (f : F)
lemma curveG_map (a b : S) : f (curveG a b)=curveG (f a) (f b) := by
 unfold curveG
 generalize HeckeData.terms=ts
 induction ts with
 | nil => simp
 | cons e ts ih => simp only [List.map_cons,List.sum_cons,map_add,map_mul,map_pow,map_intCast,ih]
lemma homL_map (L : List Mono) (nA nB nC : ℕ) (a b c : S) :
   f (homL L nA nB nC a b c)=homL L nA nB nC (f a) (f b) (f c) := by
 unfold homL
 induction L with
 | nil => simp
 | cons e ts ih => simp only [List.map_cons,List.sum_cons,map_add,map_mul,map_pow,map_intCast,ih]
end Maps
lemma curveG_XY {S : Type*} [CommRing S] (a b c : S) : curveG a b=homL PXYl 6 6 0 a b c := by
 unfold curveG homL PXYl
 rw [List.map_map]
 congr 1
 apply List.map_congr_left
 intro e _
 simp
lemma curveG_TY {S : Type*} [CommRing S] (a b c : S) : curveG c b=homL PTYl 0 6 6 a b c := by
 unfold curveG homL PTYl
 rw [List.map_map]
 congr 1
 apply List.map_congr_left
 intro e _
 simp
 ring
lemma curveG_XT {S : Type*} [CommRing S] (a b c : S) : curveG a c=homL PXTl 6 0 6 a b c := by
 unfold curveG homL PXTl
 rw [List.map_map]
 congr 1
 apply List.map_congr_left
 intro e _
 simp
lemma evL_hom {K : Type*} [Field K] (L : List Mono) (nA nB nC : ℕ)
   (hL : ∀ e ∈ L, e.1≤ nA ∧ e.2.1≤ nB ∧ e.2.2.1≤ nC) (a b c : K) (ha : a≠0) (hb : b≠0) (hc : c≠0) :
   evL L a⁻¹ b⁻¹ c⁻¹*(a^nA*b^nB*c^nC)=homL L nA nB nC a b c := by
 induction L with
 | nil => simp [evL,homL]
 | cons e L ih =>
   have ih' := ih (fun f hf => hL f (List.mem_cons_of_mem _ hf))
   simp only [evL,homL,List.map_cons,List.sum_cons] at ih' ⊢
   rw [add_mul,ih']
   congr 1
   obtain ⟨hi,hj,hk⟩ := hL e List.mem_cons_self
   have ea : a^nA=a^(nA-e.1)*a^e.1 := by rw [←pow_add,Nat.sub_add_cancel hi]
   have eb : b^nB=b^(nB-e.2.1)*b^e.2.1 := by rw [←pow_add,Nat.sub_add_cancel hj]
   have ec : c^nC=c^(nC-e.2.2.1)*c^e.2.2.1 := by rw [←pow_add,Nat.sub_add_cancel hk]
   rw [ea,eb,ec]
   simp only [inv_pow]
   field_simp
section Eval
variable {K : Type*} [Field K] (x y t : K) (hx : x≠0) (hy : y≠0) (ht : t≠0)
private def mono3 : Multiplicative Exp →* K where
 toFun e := x^((Multiplicative.toAdd e).1)*y^((Multiplicative.toAdd e).2.1)*t^((Multiplicative.toAdd e).2.2.1)
 map_one' := by change x^(0:ℤ)*y^(0:ℤ)*t^(0:ℤ)=1; simp
 map_mul' e f := by
   change x^((e.toAdd).1+(f.toAdd).1)*y^((e.toAdd).2.1+(f.toAdd).2.1)*t^((e.toAdd).2.2.1+(f.toAdd).2.2.1)=_
   rw [zpow_add₀ hx,zpow_add₀ hy,zpow_add₀ ht]
   change _=(x^(e.toAdd.1)*y^(e.toAdd.2.1)*t^(e.toAdd.2.2.1))*(x^(f.toAdd.1)*y^(f.toAdd.2.1)*t^(f.toAdd.2.2.1))
   ring
def evRing3 : Laurent Exp →+* K :=
 liftNCRingHom (Int.castRingHom K) (mono3 x y t hx hy ht) (fun _ _ => Commute.all ..)
lemma ev_single (e : Exp) (n : ℤ) : (evRing3 x y t hx hy ht) (single e n)=(n:K)*(x^e.1*y^e.2.1*t^e.2.2.1) := by
 rw [evRing3,liftNCRingHom_single]
 rfl
lemma ev_poly (L : List Mono) : (evRing3 x y t hx hy ht) (denotation (poly L))=evL L x y t := by
 induction L with
 | nil =>
   change (evRing3 x y t hx hy ht) (single 0 0)=_
   rw [ev_single]
   simp [evL]
 | cons e L ih =>
   change (evRing3 x y t hx hy ht) (single ((e.1:ℤ),(e.2.1:ℤ),(e.2.2.1:ℤ),0) e.2.2.2+denotation (poly L))=_
   rw [map_add,ev_single,ih]
   simp only [evL,List.map_cons,List.sum_cons,zpow_natCast]
   ring
lemma ev_pow (f : Form) (n : ℕ) : (evRing3 x y t hx hy ht) (denotation (pow f n))=((evRing3 x y t hx hy ht) (denotation f))^n := by
 induction n with
 | zero =>
   change (evRing3 x y t hx hy ht) (single 0 1)=_
   rw [ev_single]
   simp
 | succ n ih =>
   change (evRing3 x y t hx hy ht) (denotation f*denotation (pow f n))=_
   rw [map_mul,ih,pow_succ']
include hx hy ht in
lemma evA : (evL Dl x y t)^5*evL PXTl x y t=
   evL alphaL x y t*evL Kl x y t+evL betaL x y t*evL PXYl x y t := by
 have h := congrArg (evRing3 x y t hx hy ht) certA
 simp only [lhsA,rhsA] at h
 change (evRing3 x y t hx hy ht) (denotation (pow (poly Dl) 5)*denotation (poly PXTl))=
   (evRing3 x y t hx hy ht) (denotation (poly alphaL)*denotation (poly Kl)+denotation (poly betaL)*denotation (poly PXYl)) at h
 simpa only [map_mul,map_add,ev_pow,ev_poly] using h
include hx hy ht in
lemma evB : (evL Dl x y t)^4*evL PTYl x y t=
   evL TmXl x y t*evL Kl x y t*evL lamL x y t+evL gammaL x y t*evL PXYl x y t := by
 have h := congrArg (evRing3 x y t hx hy ht) certB
 simp only [lhsB,rhsB] at h
 change (evRing3 x y t hx hy ht) (denotation (pow (poly Dl) 4)*denotation (poly PTYl))=
   (evRing3 x y t hx hy ht) (denotation (poly TmXl)*denotation (poly Kl)*denotation (poly lamL)+
     denotation (poly gammaL)*denotation (poly PXYl)) at h
 simpa only [map_mul,map_add,ev_pow,ev_poly] using h
end Eval
section Order
lemma dvd_term (nA nB nC : ℕ) (e : Mono) (φ τ : PE) (hφ : (X:PE)^3 ∣ φ) (hτ : (X:PE) ∣ τ)
   (h : e.1≤ nA ∧ e.2.1≤ nB ∧ e.2.2.1≤ nC) :
   (X:PE)^((nA-e.1)+3*(nB-e.2.1)+(nC-e.2.2.1)) ∣ (e.2.2.2:PE)*X^(nA-e.1)*φ^(nB-e.2.1)*τ^(nC-e.2.2.1) := by
 have h1 : (X:PE)^(nA-e.1)*(X^3)^(nB-e.2.1)*X^(nC-e.2.2.1) ∣ X^(nA-e.1)*φ^(nB-e.2.1)*τ^(nC-e.2.2.1) :=
   mul_dvd_mul (mul_dvd_mul dvd_rfl (pow_dvd_pow_of_dvd hφ _)) (pow_dvd_pow_of_dvd hτ _)
 rw [pow_add,pow_add,pow_mul]
 exact h1.trans ⟨(e.2.2.2:PE),by ring⟩
lemma coeff_head (nA nB nC N : ℕ) (d : Mono) (rest : List Mono) (φ τ : PE) (hφ : (X:PE)^3 ∣ φ)
   (hτ : (X:PE) ∣ τ) (hrest : ∀ e ∈ rest, e.1≤ nA ∧ e.2.1≤ nB ∧ e.2.2.1≤ nC ∧
     N+1≤(nA-e.1)+3*(nB-e.2.1)+(nC-e.2.2.1)) :
   coeff N (homL (d::rest) nA nB nC X φ τ)=coeff N ((d.2.2.2:PE)*X^(nA-d.1)*φ^(nB-d.2.1)*τ^(nC-d.2.2.1)) := by
 have hd : (X:PE)^(N+1) ∣ homL rest nA nB nC X φ τ := by
   induction rest with
   | nil => simp [homL]
   | cons e rest ih =>
     have ih' := ih (fun f hf => hrest f (List.mem_cons_of_mem _ hf))
     simp only [homL,List.map_cons,List.sum_cons] at ih' ⊢
     obtain ⟨h1,h2,h3,h4⟩ := hrest e List.mem_cons_self
     exact dvd_add ((pow_dvd_pow X h4).trans (dvd_term nA nB nC e φ τ hφ hτ ⟨h1,h2,h3⟩)) ih'
 have h0 := (X_pow_dvd_iff.mp hd) N (Nat.lt_succ_self N)
 simp only [homL,List.map_cons,List.sum_cons] at h0 ⊢
 rw [map_add,h0,add_zero]
lemma lamL_cons : lamL=(18,5,0,-1)::lamL.tail := rfl
lemma Dl_cons : Dl=(6,0,0,1)::Dl.tail := rfl
set_option maxRecDepth 100000 in
private lemma lam_rest : ∀ e ∈ lamL.tail, e.1≤ 21 ∧ e.2.1≤ 5 ∧ e.2.2.1≤ 3 ∧
   6+1≤(21-e.1)+3*(5-e.2.1)+(3-e.2.2.1) := by decide +kernel
private lemma D_rest : ∀ e ∈ Dl.tail, e.1≤ 6 ∧ e.2.1≤ 0 ∧ e.2.2.1≤ 0 ∧
   0+1≤(6-e.1)+3*(0-e.2.1)+(0-e.2.2.1) := by decide +kernel
lemma lam_ne_zero (φ τ u : PE) (hφ : (X:PE)^3 ∣ φ) (hτ : τ=X*u) (hu : constantCoeff u≠0) :
   homL lamL 21 5 3 X φ τ≠0 := by
 intro h
 have h6 := congrArg (PowerSeries.coeff 6) h
 rw [lamL_cons,coeff_head 21 5 3 6 _ _ φ τ hφ ⟨u,hτ⟩ lam_rest,map_zero] at h6
 have e : (((18,5,0,-1):Mono).2.2.2:PE)*X^(21-(18,5,0,-1).1)*φ^(5-((18,5,0,-1):Mono).2.1)*
     τ^(3-((18,5,0,-1):Mono).2.2.1)=X^6*(-u^3) := by
   rw [hτ]
   norm_num
   ring
 rw [e,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,coeff_zero_eq_constantCoeff_apply,map_neg,map_pow] at h6
 exact hu (pow_eq_zero_iff (n:=3) (by norm_num) |>.mp (neg_eq_zero.mp h6))
lemma D_ne_zero (φ τ : PE) (hφ : (X:PE)^3 ∣ φ) (hτ : (X:PE) ∣ τ) : homL Dl 6 0 0 X φ τ≠0 := by
 intro h
 have h0 := congrArg (PowerSeries.coeff 0) h
 rw [Dl_cons,coeff_head 6 0 0 0 _ _ φ τ hφ hτ D_rest,map_zero] at h0
 norm_num at h0
end Order
private lemma term_eq (i j : ℕ) (c : ℤ) (hi : i≤ 6) (hj : j≤ 6) (hij : i+3*j≤ 18) (z w : ZS) (hwz : w*z=1) :
   z^6*((c:ZS)*X^(6-i)*(X^3*w)^(6-j))=X^6*(C c*X^(18-i-3*j)*z^j) := by
 have e1 : z^6=z^(6-j)*z^j := by rw [←pow_add,Nat.sub_add_cancel hj]
 have e2 : (X:ZS)^6*X^(18-i-3*j)=X^(6-i)*(X^3)^(6-j) := by
   rw [←pow_mul,←pow_add,←pow_add]
   congr 1
   omega
 have e3 : (C c : ZS)=(c:ZS) := map_intCast C c
 have e4 : w^(6-j)*z^(6-j)=1 := by rw [←mul_pow,hwz,one_pow]
 rw [e1,e3,mul_pow]
 linear_combination (z^j*(c:ZS)*X^(6-i)*(X^3)^(6-j))*e4-((c:ZS)*z^j)*e2
lemma curve_branch (z : ZSˣ) (hz : constantCoeff (z:ZS)=1) (hZ : (highEq (R:=ℤ)).IsRoot (z:ZS)) :
   curveG (X:ZS) (branch z)=0 := by
 have hwz : (↑z⁻¹ : ZS)*(z:ZS)=1 := Units.inv_mul z
 have hb : ∀ e ∈ HeckeData.terms, e.1≤ 6 ∧ e.2.1≤ 6 ∧ e.1+3*e.2.1≤ 18 := by decide +kernel
 have key : (z:ZS)^6*curveG (X:ZS) (branch z)=X^6*(highEq (R:=ℤ)).eval (z:ZS) := by
   rw [high_eq_sum]
   unfold curveG branch
   generalize HeckeData.terms=ts at hb
   induction ts with
   | nil => simp
   | cons e ts ih =>
     have ih' := ih (fun f hf => hb f (List.mem_cons_of_mem _ hf))
     obtain ⟨hi,hj,hij⟩ := hb e List.mem_cons_self
     obtain ⟨i,j,c⟩ := e
     simp only [List.map_cons,List.sum_cons,mul_add,Polynomial.eval_add,qterm,Polynomial.eval_monomial,
       Int.cast_id] at ih' ⊢
     rw [ih',term_eq i j c hi hj hij _ _ hwz]
 have h0 : (highEq (R:=ℤ)).eval (z:ZS)=0 := hZ
 rw [h0,mul_zero] at key
 exact ((Units.isUnit z).pow 6).mul_right_eq_zero.mp key
lemma curve_phi (z : ZSˣ) (hz : constantCoeff (z:ZS)=1) (hZ : (highEq (R:=ℤ)).IsRoot (z:ZS)) :
   curveG (X:PE) (phiE z)=0 := by
 have h := congrArg (PowerSeries.map ι) (curve_branch z hz hZ)
 rwa [curveG_map,map_X,map_zero] at h
set_option maxRecDepth 10000 in
private lemma boundsXY : ∀ e ∈ PXYl, e.1≤ 6 ∧ e.2.1≤ 6 ∧ e.2.2.1≤ 0 := by decide +kernel
set_option maxRecDepth 10000 in
private lemma boundsTY : ∀ e ∈ PTYl, e.1≤ 0 ∧ e.2.1≤ 6 ∧ e.2.2.1≤ 6 := by decide +kernel
set_option maxRecDepth 10000 in
private lemma boundsXT : ∀ e ∈ PXTl, e.1≤ 6 ∧ e.2.1≤ 0 ∧ e.2.2.1≤ 6 := by decide +kernel
private lemma boundsD : ∀ e ∈ Dl, e.1≤ 6 ∧ e.2.1≤ 0 ∧ e.2.2.1≤ 0 := by decide +kernel
set_option maxRecDepth 100000 in
private lemma boundsLam : ∀ e ∈ lamL, e.1≤ 21 ∧ e.2.1≤ 5 ∧ e.2.2.1≤ 3 := by decide +kernel
lemma curve_of_deck (z : ZSˣ) (hz : constantCoeff (z:ZS)=1) (hZ : (highEq (R:=ℤ)).IsRoot (z:ZS))
   (τ : PE) (h0 : constantCoeff τ=0) (h1 : coeff 1 τ≠0) (h1' : coeff 1 τ≠1)
   (hd : (phiE z).subst τ=phiE z) : curveG (X:PE) τ=0 := by
 obtain ⟨w₁,hw₁,hφ⟩ := phiE_split z hz hZ
 obtain ⟨u,hu⟩ := X_dvd_iff.mpr h0
 have hu0 : constantCoeff u≠0 := by
   rwa [hu,show (1:ℕ)=0+1 from rfl,coeff_succ_X_mul,coeff_zero_eq_constantCoeff_apply] at h1
 have hA : HasSubst τ := HasSubst.of_constantCoeff_zero' h0
 have G1 := curve_phi z hz hZ
 have G2 : curveG τ (phiE z)=0 := by
   have h := congrArg (substAlgHom hA) G1
   rw [curveG_map,map_zero,coe_substAlgHom,subst_X hA,hd] at h
   exact h
 have hφ3 : (X:PE)^3 ∣ phiE z := ⟨_,hφ⟩
 have hφne : phiE z≠0 := by
   intro h
   have h3 := congrArg (PowerSeries.coeff 3) h
   rw [hφ,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,coeff_zero_eq_constantCoeff_apply,wOf,map_add,
     map_one,map_mul,constantCoeff_C,hw₁,mul_zero,add_zero,map_zero] at h3
   exact one_ne_zero h3
 have hτne : τ≠0 := by intro h; apply h1; rw [h,map_zero]
 have hXτ : τ≠X := by intro h; apply h1'; rw [h,coeff_one_X]
 let K := FractionRing PE
 let emb : PE →+* K := algebraMap PE K
 have inj : Function.Injective emb := IsFractionRing.injective PE K
 have ne (p : PE) (hp : p≠0) : emb p≠0 := (map_ne_zero_iff emb inj).mpr hp
 set a := emb X
 set b := emb (phiE z)
 set c := emb τ
 have ha : a≠0 := ne _ X_ne_zero
 have hb : b≠0 := ne _ hφne
 have hc : c≠0 := ne _ hτne
 have M (nA nB nC : ℕ) : a^nA*b^nB*c^nC≠0 :=
   mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)) (pow_ne_zero _ hc)
 have hom (L : List Mono) (nA nB nC : ℕ) (hL : ∀ e ∈ L, e.1≤ nA ∧ e.2.1≤ nB ∧ e.2.2.1≤ nC) :
     evL L a⁻¹ b⁻¹ c⁻¹*(a^nA*b^nB*c^nC)=emb (homL L nA nB nC X (phiE z) τ) := by
   rw [evL_hom L nA nB nC hL a b c ha hb hc,homL_map]
 have zero_of (L : List Mono) (nA nB nC : ℕ) (hL : ∀ e ∈ L, e.1≤ nA ∧ e.2.1≤ nB ∧ e.2.2.1≤ nC)
     (h : homL L nA nB nC X (phiE z) τ=0) : evL L a⁻¹ b⁻¹ c⁻¹=0 := by
   have e := hom L nA nB nC hL
   rw [h,map_zero] at e
   exact (mul_eq_zero.mp e).resolve_right (M nA nB nC)
 have nonzero_of (L : List Mono) (nA nB nC : ℕ) (hL : ∀ e ∈ L, e.1≤ nA ∧ e.2.1≤ nB ∧ e.2.2.1≤ nC)
     (h : homL L nA nB nC X (phiE z) τ≠0) : evL L a⁻¹ b⁻¹ c⁻¹≠0 := by
   intro h'
   have e := hom L nA nB nC hL
   rw [h',zero_mul] at e
   exact ne _ h e.symm
 have hPXY : evL PXYl a⁻¹ b⁻¹ c⁻¹=0 := zero_of _ _ _ _ boundsXY (by rw [←curveG_XY]; exact G1)
 have hPTY : evL PTYl a⁻¹ b⁻¹ c⁻¹=0 := zero_of _ _ _ _ boundsTY (by rw [←curveG_TY]; exact G2)
 have hΛ : evL lamL a⁻¹ b⁻¹ c⁻¹≠0 := nonzero_of _ _ _ _ boundsLam (lam_ne_zero _ τ u hφ3 hu hu0)
 have hD : evL Dl a⁻¹ b⁻¹ c⁻¹≠0 := nonzero_of _ _ _ _ boundsD (D_ne_zero _ τ hφ3 ⟨u,hu⟩)
 have hTX : evL TmXl a⁻¹ b⁻¹ c⁻¹≠0 := by
   have e : evL TmXl a⁻¹ b⁻¹ c⁻¹=c⁻¹-a⁻¹ := by simp [evL,TmXl]; ring
   rw [e,sub_ne_zero]
   intro h
   exact hXτ (inj (inv_injective h))
 have hx := inv_ne_zero ha
 have hy := inv_ne_zero hb
 have ht := inv_ne_zero hc
 have eB := evB a⁻¹ b⁻¹ c⁻¹ hx hy ht
 rw [hPTY,hPXY,mul_zero,mul_zero,add_zero] at eB
 have hK : evL Kl a⁻¹ b⁻¹ c⁻¹=0 := by
   rcases mul_eq_zero.mp eB.symm with h|h
   · exact (mul_eq_zero.mp h).resolve_left hTX
   · exact absurd h hΛ
 have eA := evA a⁻¹ b⁻¹ c⁻¹ hx hy ht
 rw [hK,hPXY,mul_zero,mul_zero,add_zero] at eA
 have hPXT : evL PXTl a⁻¹ b⁻¹ c⁻¹=0 := (mul_eq_zero.mp eA).resolve_left (pow_ne_zero _ hD)
 have e := hom PXTl 6 0 6 boundsXT
 rw [hPXT,zero_mul,←curveG_XT] at e
 exact inj (by rw [←e,map_zero])
lemma deck_on_curve (z : ZSˣ) (hz : constantCoeff (z:ZS)=1) (hZ : (highEq (R:=ℤ)).IsRoot (z:ZS)) :
   ∃ ψ : PE, constantCoeff ψ=0 ∧ coeff 1 ψ=ζ ∧ (phiE z).subst ψ=phiE z ∧
     constantCoeff (ψ.subst ψ)=0 ∧ coeff 1 (ψ.subst ψ)=ζ^2 ∧ (phiE z).subst (ψ.subst ψ)=phiE z ∧
     curveG (X:PE) ψ=0 ∧ curveG (X:PE) (ψ.subst ψ)=0 ∧
     ψ≠X ∧ ψ.subst ψ≠X ∧ ψ≠ψ.subst ψ := by
 obtain ⟨ψ,h0,h1,hd,h0',h1',hd'⟩ := deck_exists_sq z hz hZ
 obtain ⟨n1,n2,n3⟩ := deck_distinct ψ h0 h1
 refine ⟨ψ,h0,h1,hd,h0',h1',hd',?_,?_,n1,n2,n3⟩
 · exact curve_of_deck z hz hZ ψ h0 (by rw [h1]; exact zeta_ne_zero) (by rw [h1]; exact zeta_ne_one) hd
 · exact curve_of_deck z hz hZ _ h0' (by rw [h1']; exact pow_ne_zero 2 zeta_ne_zero)
     (by rw [h1']; exact zeta_sq_ne_one) hd'
end
end A329073.Deck
end
section
namespace A329073.BranchDatum
open A329105 PowerSeries IntegralCorrespondence CurveIntegralChart
noncomputable section
variable {R R' : Type*} [CommRing R] [CommRing R']
def per (f : PowerSeries R) : PowerSeries R :=
 subst f (PowerSeries.map (Int.castRingHom R) CuspSeries.period)
lemma per_eq (f : PowerSeries R) (hf : constantCoeff f=0) :
   per f=atBranch f hf CuspSeries.period := (atBranch_apply f hf _).symm
def IsBranch (t s : PowerSeries R) (κ₁ κ₂ : R) : Prop :=
 C κ₁*num t s*(per t)^2=C κ₂*num s t*(per s)^2
lemma IsBranch.swap {t s : PowerSeries R} {κ₁ κ₂ : R} (h : IsBranch t s κ₁ κ₂) :
   IsBranch s t κ₂ κ₁ := h.symm
lemma per_subst {σ t : PowerSeries R} (hσ : constantCoeff σ=0) (ht : constantCoeff t=0) :
   per (subst σ t)=subst σ (per t) := by
 unfold per
 rw [subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' ht) (HasSubst.of_constantCoeff_zero' hσ)]
lemma num_subst {σ t s : PowerSeries R} (hσ : constantCoeff σ=0) :
   num (subst σ t) (subst σ s)=subst σ (num t s)*(derivative R σ)^2 := by
 have hS := HasSubst.of_constantCoeff_zero' hσ
 rw [←coe_substAlgHom hS]
 simp only [num,rad,map_mul,map_pow,map_sub,map_add,map_one,map_ofNat]
 rw [coe_substAlgHom hS,derivative_subst hS]
 ring
lemma subst_C' {σ : PowerSeries R} (hσ : constantCoeff σ=0) (k : R) : subst σ (C k)=C k := by
 have hS := HasSubst.of_constantCoeff_zero' hσ
 rw [←coe_substAlgHom hS]
 exact (substAlgHom hS).commutes k
lemma IsBranch.comp {t s σ : PowerSeries R} {κ₁ κ₂ : R} (ht : constantCoeff t=0)
   (hs : constantCoeff s=0) (hσ : constantCoeff σ=0) (h : IsBranch t s κ₁ κ₂) :
   IsBranch (subst σ t) (subst σ s) κ₁ κ₂ := by
 have hS := HasSubst.of_constantCoeff_zero' hσ
 unfold IsBranch at h ⊢
 have hE := congrArg (substAlgHom (R:=R) hS) h
 simp only [map_mul,map_pow] at hE
 rw [coe_substAlgHom hS] at hE
 rw [num_subst hσ,num_subst hσ,per_subst hσ ht,per_subst hσ hs]
 rw [subst_C' hσ,subst_C' hσ] at hE
 linear_combination (derivative R σ)^2*hE
lemma IsBranch.div [IsDomain R] {t₁ t₂ s : PowerSeries R} {κ₁ μ₁ κ₂ μ₂ : R}
   (hs : derivative R s≠0) (h₁ : IsBranch t₁ s κ₁ μ₁) (h₂ : IsBranch t₂ s κ₂ μ₂) :
   IsBranch t₁ t₂ (μ₂*κ₁) (μ₁*κ₂) := by
 unfold IsBranch at h₁ h₂ ⊢
 have hs2 : (derivative R s)^2≠0 := pow_ne_zero 2 hs
 refine mul_left_cancel₀ hs2 ?_
 unfold num at h₁ h₂ ⊢
 rw [map_mul,map_mul]
 linear_combination C μ₂*(derivative R t₂)^2*h₁-C μ₁*(derivative R t₁)^2*h₂
lemma map_const (ρ : R →+* R') {f : PowerSeries R} (hf : constantCoeff f=0) :
   constantCoeff (PowerSeries.map ρ f)=0 := by
 rw [←coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,hf,map_zero]
lemma num_map (ρ : R →+* R') (t s : PowerSeries R) :
   PowerSeries.map ρ (num t s)=num (PowerSeries.map ρ t) (PowerSeries.map ρ s) := by
 simp only [num,rad,map_mul,map_pow,map_sub,map_add,map_ofNat,map_one,map_derivative]
lemma per_map (ρ : R →+* R') {f : PowerSeries R} (hf : constantCoeff f=0) :
   PowerSeries.map ρ (per f)=per (PowerSeries.map ρ f) := by
 rw [per_eq f hf,per_eq _ (map_const ρ hf),map_atBranch]
lemma IsBranch.map (ρ : R →+* R') {t s : PowerSeries R} {κ₁ κ₂ : R} (ht : constantCoeff t=0)
   (hs : constantCoeff s=0) (h : IsBranch t s κ₁ κ₂) :
   IsBranch (PowerSeries.map ρ t) (PowerSeries.map ρ s) (ρ κ₁) (ρ κ₂) := by
 unfold IsBranch at h ⊢
 have hm := congrArg (PowerSeries.map ρ) h
 simpa only [map_mul,map_pow,map_C,num_map,per_map ρ ht,per_map ρ hs] using hm
lemma per_X : per (X:PowerSeries R)=PowerSeries.map (Int.castRingHom R) CuspSeries.period := by
 rw [per,X_subst]
lemma high (z : (PowerSeries ℤ)ˣ) (hz : constantCoeff (z:PowerSeries ℤ)=1)
   (hZ : (HeckeCusp.highEq (R:=ℤ)).IsRoot (z:PowerSeries ℤ)) :
   IsBranch (X:PowerSeries ℤ) (IntegralHecke.branch z) 1 9 := by
 have h := IntegralHecke.relation z hz hZ
 have hX : PowerSeries.map (Int.castRingHom ℤ) CuspSeries.period=CuspSeries.period := by
   ext n; simp
 unfold IsBranch
 rw [per_X,hX,per_eq _ (IntegralHecke.branch_const z)]
 unfold IntegralHecke.branchDen at h
 unfold num at h ⊢
 rw [derivative_X,map_one,map_ofNat]
 linear_combination h
lemma high_map (z : (PowerSeries ℤ)ˣ) (hz : constantCoeff (z:PowerSeries ℤ)=1)
   (hZ : (HeckeCusp.highEq (R:=ℤ)).IsRoot (z:PowerSeries ℤ)) :
   IsBranch (X:PowerSeries R) (PowerSeries.map (Int.castRingHom R) (IntegralHecke.branch z)) 1 9 := by
 have h := (high z hz hZ).map (Int.castRingHom R) constantCoeff_X (IntegralHecke.branch_const z)
 rwa [map_X,map_one,map_ofNat] at h
end
end A329073.BranchDatum
end
section
namespace A329073.Cleared
open Polynomial A329105
noncomputable section
abbrev P := (ℤ[X])[X]
abbrev x₀ : P := C X
abbrev y₀ : P := X
private scoped instance : Differential ℤ[X] where
 deriv := derivative'.restrictScalars ℤ
def dX : Derivation ℤ P P := Differential.mapCoeffs
def dY : Derivation ℤ P P := derivative'.restrictScalars ℤ
lemma dX_monomial (n : ℕ) (f : ℤ[X]) : dX (monomial n f)=monomial n (derivative f) :=
 Differential.mapCoeffs_monomial n f
lemma dY_apply (f : P) : dY f=derivative f := rfl
@[simp] lemma dX_x : dX x₀=1 := by
 have h := dX_monomial 0 (X:ℤ[X])
 rwa [monomial_zero_left,derivative_X,monomial_zero_left,map_one] at h
@[simp] lemma dX_y : dX y₀=0 := by
 have h := dX_monomial 1 (1:ℤ[X])
 rwa [monomial_one_one_eq_X,derivative_one,map_zero] at h
@[simp] lemma dY_x : dY x₀=0 := by rw [dY_apply]; exact derivative_C
@[simp] lemma dY_y : dY y₀=1 := by rw [dY_apply]; exact derivative_X
lemma dMul {M : Type*} [CommRing M] [Algebra ℤ M] (D : Derivation ℤ M M) (u v : M) :
   D (u*v)=u*D v+v*D u := by
 simpa only [smul_eq_mul] using D.leibniz u v
section curve
variable (φ : P)
def a : P := dY φ
def b : P := -dX φ
def δ (f : P) : P := a φ*dX f+b φ*dY f
def rX : P := (x₀-1)*(x₀+4)*(x₀-5)
def rY : P := (y₀-1)*(y₀+4)*(y₀-5)
end curve
variable {K : Type*} [CommRing K]
def ev (x y : K) : P →+* K := eval₂RingHom (eval₂RingHom (Int.castRingHom K) x) y
@[simp] lemma ev_x (x y : K) : ev x y x₀=x := by simp [ev]
@[simp] lemma ev_y (x y : K) : ev x y y₀=y := by simp [ev]
lemma ev_Cx (x y : K) (f : ℤ[X]) : ev x y (C f)=f.eval₂ (Int.castRingHom K) x := by
 simp [ev]
lemma ev_Cy (x y : K) (f : ℤ[X]) : ev x y (f.map C)=f.eval₂ (Int.castRingHom K) y := by
 rw [ev,coe_eval₂RingHom,eval₂_map]
 congr 1
 exact RingHom.ext_int _ _
lemma chain (D : Derivation ℤ K K) (x y : K) (h : P) :
   D (ev x y h)=D x*ev x y (dX h)+D y*ev x y (dY h) := by
 let f := Int.castRingHom K
 have dI (k : ℤ[X]) : D (eval₂ f x k)=D x*eval₂ f x (derivative k) := by
   induction k using Polynomial.induction_on' with
   | add f₁ f₂ h₁ h₂ => simp only [eval₂_add,map_add,h₁,h₂,mul_add]
   | monomial n c =>
     simp only [eval₂_monomial,dMul,derivative_monomial,map_mul,map_natCast]
     have hn : D (x^n)=(n:K)*x^(n-1)*D x := by rw [D.leibniz_pow,smul_eq_mul,nsmul_eq_mul,mul_assoc]
     have hc : D (f c)=0 := by rw [eq_intCast f,D.map_intCast]
     rw [hn,hc]
     ring
 change D (eval₂ (eval₂RingHom f x) y h)=D x*eval₂ (eval₂RingHom f x) y (dX h)+
   D y*eval₂ (eval₂RingHom f x) y (dY h)
 induction h using Polynomial.induction_on' with
 | add g₁ g₂ h₁ h₂ => simp only [eval₂_add,map_add,h₁,h₂,mul_add]; ring
 | monomial n c =>
   rw [dX_monomial,dY_apply,derivative_monomial,eval₂_monomial,eval₂_monomial,eval₂_monomial,dMul]
   simp only [coe_eval₂RingHom,map_mul,map_natCast,dI]
   rw [D.leibniz_pow,smul_eq_mul,nsmul_eq_mul]
   ring
lemma ev_δ (φ : P) (x y : K) (f : P) :
   ev x y (δ φ f)=ev x y (a φ)*ev x y (dX f)+ev x y (b φ)*ev x y (dY f) := by
 simp only [δ,map_add,map_mul]
lemma ev_rX (x y : K) : ev x y rX=(x-1)*(x+4)*(x-5) := by
 simp only [rX,map_mul,map_sub,map_add,map_one,map_ofNat,ev_x]
lemma ev_rY (x y : K) : ev x y rY=(y-1)*(y+4)*(y-5) := by
 simp only [rY,map_mul,map_sub,map_add,map_one,map_ofNat,ev_y]
lemma reflect_eval (x τ : K) (hτ : x*τ=1) (f : ℤ[X]) (e : ℕ) (hf : f.natDegree≤ e) :
   (reflect e f).eval₂ (Int.castRingHom K) x=x^e*f.eval₂ (Int.castRingHom K) τ := by
 letI : Invertible τ := ⟨x,hτ,by rw [mul_comm]; exact hτ⟩
 have h := eval₂_reflect_mul_pow (Int.castRingHom K) τ e f hf
 change eval₂ (Int.castRingHom K) x (reflect e f)*τ^e=_ at h
 rw [←h]
 calc _ = eval₂ (Int.castRingHom K) x (reflect e f)*(x*τ)^e := by rw [hτ,one_pow,mul_one]
   _ = _ := by ring
def Nn (D : Derivation ℤ K K) (τ σ : K) : K := τ^2*IntegralCorrespondence.rad τ*(D σ)^2
end
end A329073.Cleared
end
section
namespace A329073.Cleared
open Polynomial
noncomputable section
variable {K : Type*} [CommRing K]
def term (e : ℕ×ℕ×ℤ) : P := monomial e.2.1 (monomial e.1 e.2.2)
def sumT (l : List (ℕ×ℕ×ℤ)) : P := (l.map term).sum
def curve3 : P := sumT HeckeData.terms
def dXe (e : ℕ×ℕ×ℤ) : ℕ×ℕ×ℤ := (e.1-1,e.2.1,e.2.2*e.1)
def dYe (e : ℕ×ℕ×ℤ) : ℕ×ℕ×ℤ := (e.1,e.2.1-1,e.2.2*e.2.1)
lemma dX_term (e : ℕ×ℕ×ℤ) : dX (term e)=term (dXe e) := by
 rcases e with ⟨i,j,c⟩
 simp only [term,dXe,dX_monomial,derivative_monomial]
lemma dY_term (e : ℕ×ℕ×ℤ) : dY (term e)=term (dYe e) := by
 rcases e with ⟨i,j,c⟩
 simp only [term,dYe,dY_apply,derivative_monomial]
 rw [←map_natCast (C : ℤ →+* ℤ[X]) j,monomial_mul_C]
lemma ev_term (x y : K) (e : ℕ×ℕ×ℤ) : ev x y (term e)=(e.2.2:K)*x^e.1*y^e.2.1 := by
 rcases e with ⟨i,j,c⟩
 simp [term,ev,eval₂_monomial]
lemma dX_sumT (l : List (ℕ×ℕ×ℤ)) : dX (sumT l)=sumT (l.map dXe) := by
 induction l with
 | nil => simp [sumT]
 | cons h t ih =>
   simp only [sumT,List.map_cons,List.sum_cons,map_add] at ih ⊢
   rw [ih,dX_term]
lemma dY_sumT (l : List (ℕ×ℕ×ℤ)) : dY (sumT l)=sumT (l.map dYe) := by
 induction l with
 | nil => simp [sumT]
 | cons h t ih =>
   simp only [sumT,List.map_cons,List.sum_cons,map_add] at ih ⊢
   rw [ih,dY_term]
lemma ev_sumT (x y : K) (l : List (ℕ×ℕ×ℤ)) :
   ev x y (sumT l)=(l.map fun e => (e.2.2:K)*x^e.1*y^e.2.1).sum := by
 induction l with
 | nil => simp [sumT]
 | cons h t ih =>
   simp only [sumT,List.map_cons,List.sum_cons,map_add] at ih ⊢
   rw [ih,ev_term]
def evL (x y : ℤ) (l : List (ℕ×ℕ×ℤ)) : ℤ := (l.map fun e => e.2.2*x^e.1*y^e.2.1).sum
lemma ev_sumT_int (x y : ℤ) (l : List (ℕ×ℕ×ℤ)) : ev x y (sumT l)=evL x y l := by
 rw [ev_sumT]; rfl
set_option maxRecDepth 100000 in
lemma diag_values :
   evL (-5) (-5) HeckeData.terms=0 ∧
   evL (-5) (-5) (HeckeData.terms.map dYe)=138240 ∧
   evL (-5) (-5) (HeckeData.terms.map dXe)=138240 ∧
   evL (-5) (-5) ((HeckeData.terms.map dYe).map dXe)= -255744 ∧
   evL (-5) (-5) ((HeckeData.terms.map dYe).map dYe)= -154368 ∧
   evL (-5) (-5) ((HeckeData.terms.map dXe).map dXe)= -154368 ∧
   evL (-5) (-5) ((HeckeData.terms.map dXe).map dYe)= -255744 := by decide +kernel
lemma diag_on_curve : ev (-5:ℤ) (-5) curve3=0 := by
 rw [curve3,ev_sumT_int]; exact diag_values.1
lemma val_a : ev (-5:ℤ) (-5) (a curve3)=138240 := by
 rw [a,curve3,dY_sumT,ev_sumT_int]; exact diag_values.2.1
lemma val_b : ev (-5:ℤ) (-5) (b curve3)= -138240 := by
 rw [b,map_neg,curve3,dX_sumT,ev_sumT_int,diag_values.2.2.1]
lemma natDegree_ctPoly (f : A329105.MomentPolynomials.LP) :
   (A329105.MomentPolynomials.ctPoly f).natDegree≤ f.natDegree := by
 rw [natDegree_le_iff_coeff_eq_zero]
 intro n hn
 rw [A329105.MomentPolynomials.ctPoly_coeff,coeff_eq_zero_of_natDegree_lt hn,map_zero]
lemma natDegree_negFamily : A329105.MomentPolynomials.negFamily.natDegree≤ 4 := by
 unfold A329105.MomentPolynomials.negFamily A329105.MomentPolynomials.ca A329105.MomentPolynomials.cb
   A329105.MomentPolynomials.c4 A329105.MomentPolynomials.scale
 simp only [Polynomial.map_mul,Polynomial.map_add,Polynomial.map_one,Polynomial.map_X,Polynomial.map_ofNat]
 compute_degree
lemma natDegree_numerator (n : ℕ) : (A329105.MomentPolynomials.numerator n).natDegree≤ 4*(n-1) := by
 unfold A329105.MomentPolynomials.numerator
 refine (natDegree_ctPoly _).trans ((natDegree_pow_le).trans ?_)
 have := natDegree_negFamily
 nlinarith
end
end A329073.Cleared
end
section
namespace A329073.Branches
open PowerSeries
open A329073.Deck A329073.HeckeCusp A329073.IntegralHecke
open A329105 A329105.IntegralCorrespondence A329105.CurveIntegralChart
open scoped PowerSeries
noncomputable section
lemma Dl_emb (F : PE) : (@LaurentDerivative.diff Eis _ (Ring.toIntAlgebra (LaurentSeries Eis))) ((LaurentDerivative.ins (R:=Eis)) F)=(LaurentDerivative.ins (R:=Eis)) (derivative Eis F) := LaurentDerivative.diff_ins F
lemma curveG_ev {S : Type*} [CommRing S] (a b x y : S) (hx : x*a=1) (hy : y*b=1) :
   curveG a b=a^6*b^6*Cleared.ev x y Cleared.curve3 := by
 rw [Cleared.curve3,Cleared.ev_sumT]
 unfold curveG
 have hb : ∀ e ∈ HeckeData.terms, e.1≤ 6 ∧ e.2.1≤ 6 := by decide +kernel
 generalize HeckeData.terms=ts at hb ⊢
 induction ts with
 | nil => simp
 | cons e ts ih =>
   simp only [List.map_cons,List.sum_cons,mul_add]
   rw [ih (fun f hf => hb f (List.mem_cons_of_mem _ hf))]
   congr 1
   obtain ⟨hi,hj⟩ := hb e List.mem_cons_self
   obtain ⟨i,j,c⟩ := e
   dsimp only at hi hj ⊢
   have e1 : a^6=a^(6-i)*a^i := by rw [←pow_add]; congr 1; omega
   have e2 : b^6=b^(6-j)*b^j := by rw [←pow_add]; congr 1; omega
   have hxa : (x*a)^i=1 := by rw [hx,one_pow]
   have hyb : (y*b)^j=1 := by rw [hy,one_pow]
   rw [e1,e2]
   linear_combination (-((c:S)*a^(6-i)*b^(6-j))*(y*b)^j)*hxa+(-((c:S)*a^(6-i)*b^(6-j)))*hyb
lemma curveG_symm {S : Type*} [CommRing S] (a b : S) : curveG a b=curveG b a := by
 have hp : (HeckeData.terms.map fun e : ℕ×ℕ×ℤ => (e.2.1,e.1,e.2.2)).Perm HeckeData.terms := by
   decide +kernel
 unfold curveG
 rw [←(hp.map fun e : ℕ×ℕ×ℤ => (e.2.2:S)*b^(6-e.1)*a^(6-e.2.1)).sum_eq,List.map_map]
 congr 1
 apply List.map_congr_left
 intro e _
 simp only [Function.comp]
 ring
lemma curve_subst (a b σ : PE) (hσ : constantCoeff σ=0) (h : curveG a b=0) :
   curveG (a.subst σ) (b.subst σ)=0 := by
 have hA : HasSubst σ := HasSubst.of_constantCoeff_zero' hσ
 have h' := congrArg (substAlgHom hA) h
 rwa [curveG_map,map_zero,coe_substAlgHom] at h'
lemma sumT_coeff (l : List (ℕ×ℕ×ℤ)) (j : ℕ) :
   (Cleared.sumT l).coeff j=((l.filter fun e => e.2.1=j).map fun e => Polynomial.monomial e.1 e.2.2).sum := by
 induction l with
 | nil => simp [Cleared.sumT]
 | cons e l ih =>
   simp only [Cleared.sumT,List.map_cons,List.sum_cons,Polynomial.coeff_add] at ih ⊢
   rw [ih,Cleared.term,Polynomial.coeff_monomial,List.filter_cons]
   by_cases h : e.2.1=j
   · simp [h]
   · simp [h]
lemma curve3_coeff6 : Cleared.curve3.coeff 6=1 := by
 rw [Cleared.curve3,sumT_coeff]
 have h : (HeckeData.terms.filter fun e => e.2.1=6)=[(0,6,1)] := by decide +kernel
 rw [h]
 simp
lemma curve3_natDegree_le : Cleared.curve3.natDegree≤ 6 := by
 rw [Cleared.curve3]
 have hb : ∀ e ∈ HeckeData.terms, e.2.1≤ 6 := by decide +kernel
 generalize HeckeData.terms=ts at hb ⊢
 induction ts with
 | nil => simp [Cleared.sumT]
 | cons e ts ih =>
   simp only [Cleared.sumT,List.map_cons,List.sum_cons] at ih ⊢
   refine Polynomial.natDegree_add_le_of_degree_le ?_ (ih fun f hf => hb f (List.mem_cons_of_mem _ hf))
   rw [Cleared.term]
   exact (Polynomial.natDegree_monomial_le _).trans (hb e List.mem_cons_self)
lemma curve3_monic : Cleared.curve3.Monic :=
 Polynomial.monic_of_natDegree_le_of_coeff_eq_one 6 curve3_natDegree_le curve3_coeff6
lemma curve3_natDegree : Cleared.curve3.natDegree=6 :=
 le_antisymm curve3_natDegree_le (Polynomial.le_natDegree_of_ne_zero (by rw [curve3_coeff6]; exact one_ne_zero))
lemma inv_exists (k : ℕ) (g : PE) (hg : IsUnit (constantCoeff g)) :
   ∃ y : (LaurentSeries Eis), y*(LaurentDerivative.ins (R:=Eis)) (X^k*g)=1 := by
 obtain ⟨gu,hgu⟩ := isUnit_iff_constantCoeff.mpr hg
 refine ⟨LaurentDerivative.vneg^k*(LaurentDerivative.ins (R:=Eis)) (↑gu⁻¹ : PE),?_⟩
 rw [map_mul,map_pow,LaurentDerivative.ins_X,←hgu]
 have h1 : (LaurentDerivative.ins (R:=Eis)) (↑gu⁻¹ : PE)*(LaurentDerivative.ins (R:=Eis)) (gu : PE)=1 := by rw [←map_mul,Units.inv_mul,map_one]
 have h2 := LaurentDerivative.v_mul_vneg (R:=Eis)
 calc _ = (LaurentDerivative.v*LaurentDerivative.vneg)^k*((LaurentDerivative.ins (R:=Eis)) (↑gu⁻¹ : PE)*(LaurentDerivative.ins (R:=Eis)) (gu : PE)) := by ring
   _ = 1 := by rw [h1,h2,one_pow,one_mul]
lemma base_point (w : PE) (hw : constantCoeff w=1) :
   ∃ (x : (LaurentSeries Eis)) (wi : PE), constantCoeff wi=1 ∧ x*(LaurentDerivative.ins (R:=Eis)) (X^3*w)=1 ∧ (LaurentDerivative.ins (R:=Eis)) X^3*x=(LaurentDerivative.ins (R:=Eis)) wi := by
 obtain ⟨wu,hwu⟩ := isUnit_iff_constantCoeff.mpr (by rw [hw]; exact isUnit_one : IsUnit (constantCoeff w))
 refine ⟨LaurentDerivative.vneg^3*(LaurentDerivative.ins (R:=Eis)) (↑wu⁻¹ : PE),↑wu⁻¹,?_,?_,?_⟩
 · have h := congrArg constantCoeff (Units.inv_mul wu)
   rw [map_mul,hwu,hw,mul_one,map_one] at h
   exact h
 · rw [map_mul,map_pow,LaurentDerivative.ins_X,←hwu]
   have h1 : (LaurentDerivative.ins (R:=Eis)) (↑wu⁻¹ : PE)*(LaurentDerivative.ins (R:=Eis)) (wu : PE)=1 := by rw [←map_mul,Units.inv_mul,map_one]
   have h2 := LaurentDerivative.v_mul_vneg (R:=Eis)
   calc _ = (LaurentDerivative.v*LaurentDerivative.vneg)^3*((LaurentDerivative.ins (R:=Eis)) (↑wu⁻¹ : PE)*(LaurentDerivative.ins (R:=Eis)) (wu : PE)) := by ring
     _ = 1 := by rw [h1,h2,one_pow,one_mul]
 · rw [LaurentDerivative.ins_X]
   have h2 := LaurentDerivative.v_mul_vneg (R:=Eis)
   calc _ = (LaurentDerivative.v*LaurentDerivative.vneg)^3*(LaurentDerivative.ins (R:=Eis)) (↑wu⁻¹ : PE) := by ring
     _ = _ := by rw [h2,one_pow,one_mul]
lemma lead_eq (wi : PE) (x : (LaurentSeries Eis)) (hx : (LaurentDerivative.ins (R:=Eis)) X^3*x=(LaurentDerivative.ins (R:=Eis)) wi) (a : Polynomial ℤ) (d : ℕ)
   (ha : a.natDegree≤ d) :
   (LaurentDerivative.ins (R:=Eis)) X^(3*d)*a.eval₂ (Int.castRingHom (LaurentSeries Eis)) x =
     (LaurentDerivative.ins (R:=Eis)) (∑ m ∈ Finset.range (d+1), (a.coeff m:PE)*X^(3*(d-m))*wi^m) := by
 rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le ha),Finset.mul_sum,map_sum]
 apply Finset.sum_congr rfl
 intro m hm
 have hm' : m≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
 rw [map_mul,map_mul,map_pow,map_pow,map_intCast,←hx,eq_intCast]
 have e : ((LaurentDerivative.ins (R:=Eis)) X:(LaurentSeries Eis))^(3*d)=(LaurentDerivative.ins (R:=Eis)) X^(3*(d-m))*((LaurentDerivative.ins (R:=Eis)) X^3)^m := by
   rw [←pow_mul,←pow_add]; congr 1; omega
 rw [e]
 ring
lemma lead_coeff (wi : PE) (hwi : constantCoeff wi=1) (a : Polynomial ℤ) (d : ℕ) :
   constantCoeff (∑ m ∈ Finset.range (d+1), (a.coeff m:PE)*X^(3*(d-m))*wi^m)=(a.coeff d:Eis) := by
 rw [map_sum,Finset.sum_range_succ,Finset.sum_eq_zero]
 · simp [hwi]
 · intro m hm
   have : m< d := Finset.mem_range.mp hm
   rw [map_mul,map_mul,map_pow constantCoeff X,constantCoeff_X,zero_pow (by omega)]
   simp
lemma deriv_split (w₁ : PE) :
   derivative Eis (X^3*wOf w₁)=3*(X^2*(wOf w₁+X*derivative Eis w₁)) := by
 have e1 : derivative Eis ((X:PE)^3)=3*X^2 := by
   rw [Derivation.leibniz_pow,derivative_X]
   simp only [nsmul_eq_mul,smul_eq_mul,mul_one]
   norm_num
 have e2 : derivative Eis (wOf w₁)=3*derivative Eis w₁ := by
   unfold wOf
   rw [map_add,Derivation.map_one_eq_zero,Derivation.leibniz,derivative_C,smul_eq_mul,smul_eq_mul,
     mul_zero,add_zero,zero_add,map_ofNat]
 rw [Derivation.leibniz,e1,e2,smul_eq_mul,smul_eq_mul]
 ring
lemma deriv_inv {M : Type*} [CommRing M] (D : Derivation ℤ M M) (x t : M) (hx : x*t=1) :
   D x= -(x^2*D t) := by
 have hl := D.leibniz x t
 rw [hx,Derivation.map_one_eq_zero,smul_eq_mul,smul_eq_mul] at hl
 linear_combination (-(D x))*hx-x*hl
lemma dx_split (w₁ : PE) (hw₁ : constantCoeff w₁=0) (x : (LaurentSeries Eis)) (hx : x*(LaurentDerivative.ins (R:=Eis)) (X^3*wOf w₁)=1) :
   ∃ U : (LaurentSeries Eis)ˣ, (@LaurentDerivative.diff Eis _ (Ring.toIntAlgebra (LaurentSeries Eis))) x=3*(U:(LaurentSeries Eis)) := by
 obtain ⟨h,hh⟩ : ∃ h, h=wOf w₁+X*derivative Eis w₁ := ⟨_,rfl⟩
 have hc : IsUnit (constantCoeff h) := by
   rw [hh]; simp [wOf,hw₁]
 obtain ⟨y,hy⟩ := inv_exists 2 h hc
 have hxu : IsUnit x := IsUnit.of_mul_eq_one _ hx
 have hu : IsUnit ((LaurentDerivative.ins (R:=Eis)) (X^2*h)) := IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact hy)
 refine ⟨(((hxu.pow 2).mul hu).neg).unit,?_⟩
 rw [IsUnit.unit_spec]
 have hD : (@LaurentDerivative.diff Eis _ (Ring.toIntAlgebra (LaurentSeries Eis))) ((LaurentDerivative.ins (R:=Eis)) (X^3*wOf w₁))=3*(LaurentDerivative.ins (R:=Eis)) (X^2*h) := by
   rw [Dl_emb,deriv_split,map_mul,map_ofNat,hh]
 rw [deriv_inv (@LaurentDerivative.diff Eis _ (Ring.toIntAlgebra (LaurentSeries Eis))) x _ hx,hD]
 ring
lemma emb_at (t : PE) (ht : constantCoeff t=0) (f : Polynomial ℤ) :
   (LaurentDerivative.ins (R:=Eis)) (atBranch t ht (f:ℤ⟦X⟧))=f.eval₂ (Int.castRingHom (LaurentSeries Eis)) ((LaurentDerivative.ins (R:=Eis)) t) := by
 rw [←Polynomial.eval₂_C_X_eq_coe,Polynomial.hom_eval₂,Polynomial.hom_eval₂]
 congr 1
 · exact RingHom.ext_int _ _
 · rw [atBranch_apply,map_X,subst_X (HasSubst.of_constantCoeff_zero' ht)]
lemma emb_rad (t : PE) : (LaurentDerivative.ins (R:=Eis)) (rad t)=rad ((LaurentDerivative.ins (R:=Eis)) t) := by
 simp only [rad,map_mul,map_sub,map_add,map_one,map_ofNat]
lemma emb_num (t s : PE) : (LaurentDerivative.ins (R:=Eis)) (num t s)=Cleared.Nn (@LaurentDerivative.diff Eis _ (Ring.toIntAlgebra (LaurentSeries Eis))) ((LaurentDerivative.ins (R:=Eis)) t) ((LaurentDerivative.ins (R:=Eis)) s) := by
 simp only [num,Cleared.Nn,map_mul,map_pow,emb_rad,Dl_emb]
def Good (φ s : PE) : Prop :=
 (∃ k g, 1≤ k ∧ s=X^k*g ∧ IsUnit (constantCoeff g)) ∧ curveG φ s=0 ∧
   ∃ κ₁ κ₂ : Eis, κ₁≠0 ∧ κ₂≠0 ∧ BranchDatum.IsBranch φ s κ₁ κ₂
lemma subst_fac (w g : PE) (k : ℕ) (hφ0 : constantCoeff (X^3*w : PE)=0) :
   (X^k*g).subst (X^3*w)=X^(3*k)*(w^k*g.subst (X^3*w)) := by
 have hA : HasSubst (X^3*w : PE) := HasSubst.of_constantCoeff_zero' hφ0
 rw [subst_mul hA,subst_pow hA,subst_X hA,mul_pow,←pow_mul]
 ring
lemma zeta_unit : IsUnit ζ := IsUnit.of_mul_eq_one (ζ^2) (by decide)
lemma zeta_sq_unit : IsUnit (ζ^2) := IsUnit.of_mul_eq_one ζ (by decide)
def c1 : Fin 6 → Eis := ![1,ζ,ζ^2,0,0,0]
def c3 : Fin 6 → Eis := ![0,0,0,0,ζ,ζ^2]
lemma key_table : ∀ i j : Fin 6, c1 i=c1 j → (3≤(i:ℕ) → 3≤(j:ℕ) → c3 i=c3 j) → i=j := by
 decide +kernel
lemma coeff_fac (k n : ℕ) (g : PE) : coeff n (X^k*g)=if k≤ n then coeff (n-k) g else 0 :=
 coeff_X_pow_mul' g k n
end
end A329073.Branches
end
section
namespace A329073.HasseP
open PowerSeries
open A329073.Deck A329073.HeckeCusp A329073.IntegralHecke A329073.Branches
open A329105 A329105.IntegralCorrespondence A329105.CurveIntegralChart
open scoped PowerSeries
noncomputable section
lemma int_dvd_of_map (p : ℕ) (hp : p.Prime) (f : PowerSeries ℤ)
   (h : PowerSeries.map (Int.castRingHom (ZMod p)) f=0) : (p:PowerSeries ℤ) ∣ f := by
 haveI : NeZero p := ⟨hp.ne_zero⟩
 have hn : ∀ n, (p:ℤ) ∣ coeff n f := by
   intro n
   have e := congrArg (coeff n) h
   rw [coeff_map,map_zero,eq_intCast] at e
   exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp e
 refine ⟨PowerSeries.mk fun n => coeff n f/p,?_⟩
 ext n
 rw [←map_natCast (C : ℤ →+* PowerSeries ℤ) p,coeff_C_mul,coeff_mk,Int.mul_ediv_cancel' (hn n)]
lemma series_hasse {R : Type*} [CommRing R] (t s : PowerSeries R) (ht : constantCoeff t=0)
   (hs : constantCoeff s=0) (κ₁ κ₂ : R) (h : BranchDatum.IsBranch t s κ₁ κ₂)
   (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) :
   (p:PowerSeries R) ∣ atBranch s hs (CuspPrecision.cuspMoment p)*(C κ₁*num t s)^m -
     atBranch t ht (CuspPrecision.cuspMoment p)*(C κ₂*num s t)^m := by
 have hF : (p:PowerSeries ℤ) ∣ CuspSeries.period-CuspPrecision.cuspMoment p*CuspSeries.period^p := by
   apply int_dvd_of_map p hp
   have e := CuspMomentConnection.period_frobenius p hp
   dsimp only at e
   rw [map_sub,map_mul,map_pow]
   exact sub_eq_zero.mpr e
 let π := Ideal.Quotient.mk (Ideal.span {(p:PowerSeries R)})
 have hp0 : π (p:PowerSeries R)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
 have dig (x : PowerSeries R) (hx : constantCoeff x=0) :
     π (atBranch x hx CuspSeries.period) =
       π (atBranch x hx (CuspPrecision.cuspMoment p))*(π (atBranch x hx CuspSeries.period))^p := by
   obtain ⟨c,hc⟩ := hF
   have e := congrArg (fun f => π (atBranch x hx f)) hc
   simp only [map_sub,map_mul,map_pow,map_natCast,hp0,zero_mul] at e
   exact sub_eq_zero.mp e
 have hrel : π (C κ₁*num t s)*(π (atBranch t ht CuspSeries.period))^2 =
     π (C κ₂*num s t)*(π (atBranch s hs CuspSeries.period))^2 := by
   unfold BranchDatum.IsBranch at h
   rw [BranchDatum.per_eq t ht,BranchDatum.per_eq s hs] at h
   have e := congrArg π h
   simpa only [map_mul,map_pow] using e
 have hu (x : PowerSeries R) (hx : constantCoeff x=0) : IsUnit (π (atBranch x hx CuspSeries.period)) :=
   (unit_period x hx).map π
 have key := compare_hasse p m hm _ _ _ _ _ _ (hu t ht) (hu s hs) hrel (dig t ht) (dig s hs)
 rw [←Ideal.mem_span_singleton,←Ideal.Quotient.eq_zero_iff_mem]
 rw [map_sub,map_mul,map_mul,map_pow,map_pow,key,sub_self]
def Nine (κ : Eis) : Prop := κ=1 ∨ κ=9 ∨ κ=9*1
lemma nine_dvd (p m : ℕ) (hp : p.Prime) (h5 : 5≤ p) (hm : p=2*m+1) (κ : Eis) (hκ : Nine κ) :
   ((p:ℤ):Eis) ∣ κ^m-1 := by
 have h3 : IsCoprime (3:ℤ) p := by
   have := Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes Nat.prime_three hp).mpr (by omega))
   simpa using this
 have hd : (p:ℤ) ∣ 9^m-1 := by
   have e := (Int.ModEq.pow_card_sub_one_eq_one hp h3).symm.dvd
   have e2 : (3:ℤ)^(p-1)=9^m := by rw [hm,Nat.add_sub_cancel,pow_mul]; norm_num
   rwa [e2] at e
 have hd' := map_dvd (Int.castRingHom Eis) hd
 rcases hκ with rfl|rfl|rfl
 · rw [one_pow,sub_self]; exact dvd_zero _
 · simpa using hd'
 · simpa using hd'
def GoodK (φ s : PE) : Prop :=
 Good φ s ∧ ∃ κ₁ κ₂ : Eis, Nine κ₁ ∧ Nine κ₂ ∧ BranchDatum.IsBranch φ s κ₁ κ₂
lemma six_branches_k : ∃ (w₁ : PE) (σ : Fin 6 → PE), constantCoeff w₁=0 ∧ Function.Injective σ ∧
   ∀ i, GoodK (X^3*wOf w₁) (σ i) := by
 obtain ⟨Z,hZ,hZ1⟩ := HeckeCusp.integral_root
 have hZu : IsUnit Z := isUnit_iff_constantCoeff.mpr (by rw [hZ1]; exact isUnit_one)
 have hz : constantCoeff (hZu.unit:PowerSeries ℤ)=1 := by rw [IsUnit.unit_spec]; exact hZ1
 have hZ' : (highEq (R:=ℤ)).IsRoot (hZu.unit:PowerSeries ℤ) := by rw [IsUnit.unit_spec]; exact hZ
 obtain ⟨ψ,h0,h1,hd,h0',h1',hd',G2,G3,-,-,-⟩ := deck_on_curve _ hz hZ'
 obtain ⟨w₁,hw₁,hφ⟩ := phiE_split _ hz hZ'
 have G1 := curve_phi _ hz hZ'
 have hm := BranchDatum.high_map (R:=Eis) _ hz hZ'
 change BranchDatum.IsBranch X (phiE hZu.unit) 1 9 at hm
 rw [hφ] at G1 hm hd hd'
 have hw1 : constantCoeff (wOf w₁)=1 := by simp [wOf,hw₁]
 have hφ0 : constantCoeff (X^3*wOf w₁ : PE)=0 := by simp
 have hAφ : HasSubst (X^3*wOf w₁ : PE) := HasSubst.of_constantCoeff_zero' hφ0
 have hAψ : HasSubst ψ := HasSubst.of_constantCoeff_zero' h0
 have hAψψ : HasSubst (ψ.subst ψ) := HasSubst.of_constantCoeff_zero' h0'
 have hDφ : derivative Eis (X^3*wOf w₁)≠0 := by
   have h2 : coeff 2 (derivative Eis (X^3*wOf w₁))=3 := by
     rw [deriv_split,←map_ofNat (C : Eis →+* PE) 3,coeff_C_mul,coeff_fac,if_pos le_rfl,Nat.sub_self,
       coeff_zero_eq_constantCoeff_apply]
     simp [wOf,hw₁]
   intro h
   rw [h,map_zero] at h2
   exact absurd h2.symm (by decide)
 obtain ⟨u,hu⟩ := X_dvd_iff.mpr h0
 have hu1 : constantCoeff u=ζ := by
   rwa [hu,show (1:ℕ)=0+1 from rfl,coeff_succ_X_mul,coeff_zero_eq_constantCoeff_apply] at h1
 obtain ⟨u₂,hu₂⟩ := X_dvd_iff.mpr h0'
 have hu₂1 : constantCoeff u₂=ζ^2 := by
   rwa [hu₂,show (1:ℕ)=0+1 from rfl,coeff_succ_X_mul,coeff_zero_eq_constantCoeff_apply] at h1'
 have f3 : (X^3*wOf w₁ : PE).subst (X^3*wOf w₁)=X^(3*3)*(wOf w₁^3*(wOf w₁).subst (X^3*wOf w₁)) :=
   subst_fac _ _ 3 hφ0
 have k3 : constantCoeff (wOf w₁^3*(wOf w₁).subst (X^3*wOf w₁))=1 := by
   rw [map_mul,map_pow,constantCoeff_subst_of _ _ hφ0,hw1,one_pow,one_mul]
 have f4 : ψ.subst (X^3*wOf w₁)=X^(3*1)*(wOf w₁^1*u.subst (X^3*wOf w₁)) := by
   have e := subst_fac (wOf w₁) u 1 hφ0
   rw [pow_one (X:PE)] at e
   rw [hu]; exact e
 have k4 : constantCoeff (wOf w₁^1*u.subst (X^3*wOf w₁))=ζ := by
   rw [map_mul,map_pow,constantCoeff_subst_of _ _ hφ0,hw1,hu1,one_pow,one_mul]
 have f5 : PowerSeries.subst (X^3*wOf w₁ : PE) (ψ.subst ψ)=X^(3*1)*(wOf w₁^1*u₂.subst (X^3*wOf w₁)) := by
   have e := subst_fac (wOf w₁) u₂ 1 hφ0
   rw [pow_one (X:PE)] at e
   rw [hu₂]; exact e
 have k5 : constantCoeff (wOf w₁^1*u₂.subst (X^3*wOf w₁))=ζ^2 := by
   rw [map_mul,map_pow,constantCoeff_subst_of _ _ hφ0,hw1,hu₂1,one_pow,one_mul]
 have hB1 : BranchDatum.IsBranch ψ (X^3*wOf w₁) 1 9 := by
   have := hm.comp constantCoeff_X hφ0 h0
   rwa [subst_X hAψ,hd] at this
 have hB2 : BranchDatum.IsBranch (ψ.subst ψ) (X^3*wOf w₁) 1 9 := by
   have := hm.comp constantCoeff_X hφ0 h0'
   rwa [subst_X hAψψ,hd'] at this
 have n9 : (9:Eis)≠0 := by decide
 have n91 : (9*1:Eis)≠0 := by decide
 have N1 : Nine 1 := Or.inl rfl
 have N9 : Nine 9 := Or.inr (Or.inl rfl)
 have N91 : Nine (9*1) := Or.inr (Or.inr rfl)
 let σ : Fin 6 → PE := ![X,ψ,ψ.subst ψ,(X^3*wOf w₁ : PE).subst (X^3*wOf w₁),ψ.subst (X^3*wOf w₁),
   PowerSeries.subst (X^3*wOf w₁ : PE) (ψ.subst ψ)]
 have P0 : GoodK (X^3*wOf w₁) X :=
   ⟨⟨⟨1,1,le_rfl,by ring,by simp⟩,by rw [curveG_symm]; exact G1,9,1,n9,one_ne_zero,hm.swap⟩,9,1,N9,N1,hm.swap⟩
 have P1 : GoodK (X^3*wOf w₁) ψ := by
   refine ⟨⟨⟨1,u,le_rfl,by rw [pow_one]; exact hu,by rw [hu1]; exact zeta_unit⟩,?_,9,1,n9,one_ne_zero,hB1.swap⟩,9,1,N9,N1,hB1.swap⟩
   have := curve_subst X (X^3*wOf w₁) ψ h0 G1
   rw [subst_X hAψ,hd] at this
   rw [curveG_symm]; exact this
 have P2 : GoodK (X^3*wOf w₁) (ψ.subst ψ) := by
   refine ⟨⟨⟨1,u₂,le_rfl,by rw [pow_one]; exact hu₂,by rw [hu₂1]; exact zeta_sq_unit⟩,?_,9,1,n9,one_ne_zero,
     hB2.swap⟩,9,1,N9,N1,hB2.swap⟩
   have := curve_subst X (X^3*wOf w₁) (ψ.subst ψ) h0' G1
   rw [subst_X hAψψ,hd'] at this
   rw [curveG_symm]; exact this
 have hB3 : BranchDatum.IsBranch (X^3*wOf w₁) ((X^3*wOf w₁ : PE).subst (X^3*wOf w₁)) 1 9 := by
   have := hm.comp constantCoeff_X hφ0 hφ0
   rwa [subst_X hAφ] at this
 have hB4 : BranchDatum.IsBranch (X^3*wOf w₁) (ψ.subst (X^3*wOf w₁)) (9*1) (9*1) := by
   have := (BranchDatum.IsBranch.div hDφ hm hB1).comp constantCoeff_X h0 hφ0
   rwa [subst_X hAφ] at this
 have hB5 : BranchDatum.IsBranch (X^3*wOf w₁) (PowerSeries.subst (X^3*wOf w₁ : PE) (ψ.subst ψ)) (9*1) (9*1) := by
   have := (BranchDatum.IsBranch.div hDφ hm hB2).comp constantCoeff_X h0' hφ0
   rwa [subst_X hAφ] at this
 have P3 : GoodK (X^3*wOf w₁) ((X^3*wOf w₁ : PE).subst (X^3*wOf w₁)) := by
   refine ⟨⟨⟨3*3,_,by norm_num,f3,by rw [k3]; exact isUnit_one⟩,?_,1,9,one_ne_zero,n9,hB3⟩,1,9,N1,N9,hB3⟩
   have := curve_subst X (X^3*wOf w₁) (X^3*wOf w₁) hφ0 G1
   rwa [subst_X hAφ] at this
 have P4 : GoodK (X^3*wOf w₁) (ψ.subst (X^3*wOf w₁)) := by
   refine ⟨⟨⟨3*1,_,by norm_num,f4,by rw [k4]; exact zeta_unit⟩,?_,9*1,9*1,n91,n91,hB4⟩,9*1,9*1,N91,N91,hB4⟩
   have := curve_subst X ψ (X^3*wOf w₁) hφ0 G2
   rwa [subst_X hAφ] at this
 have P5 : GoodK (X^3*wOf w₁) (PowerSeries.subst (X^3*wOf w₁ : PE) (ψ.subst ψ)) := by
   refine ⟨⟨⟨3*1,_,by norm_num,f5,by rw [k5]; exact zeta_sq_unit⟩,?_,9*1,9*1,n91,n91,hB5⟩,9*1,9*1,N91,N91,hB5⟩
   have := curve_subst X (ψ.subst ψ) (X^3*wOf w₁) hφ0 G3
   rwa [subst_X hAφ] at this
 refine ⟨w₁,σ,hw₁,?_,?_⟩
 · have hc1 : ∀ i, coeff 1 (σ i)=c1 i := by
     intro i
     fin_cases i
     · exact coeff_one_X
     · exact h1
     · exact h1'
     · show coeff 1 ((X^3*wOf w₁ : PE).subst (X^3*wOf w₁))=0
       rw [f3,coeff_fac,if_neg (by norm_num)]
     · show coeff 1 (ψ.subst (X^3*wOf w₁))=0
       rw [f4,coeff_fac,if_neg (by norm_num)]
     · show coeff 1 (PowerSeries.subst (X^3*wOf w₁ : PE) (ψ.subst ψ))=0
       rw [f5,coeff_fac,if_neg (by norm_num)]
   have hc3 : ∀ i : Fin 6, 3≤(i:ℕ) → coeff 3 (σ i)=c3 i := by
     intro i hi
     fin_cases i
     · exact absurd hi (by norm_num)
     · exact absurd hi (by norm_num)
     · exact absurd hi (by norm_num)
     · show coeff 3 ((X^3*wOf w₁ : PE).subst (X^3*wOf w₁))=0
       rw [f3,coeff_fac,if_neg (by norm_num)]
     · show coeff 3 (ψ.subst (X^3*wOf w₁))=ζ
       rw [f4,coeff_fac,if_pos (by norm_num),Nat.sub_self,coeff_zero_eq_constantCoeff_apply,k4]
     · show coeff 3 (PowerSeries.subst (X^3*wOf w₁ : PE) (ψ.subst ψ))=ζ^2
       rw [f5,coeff_fac,if_pos (by norm_num),Nat.sub_self,coeff_zero_eq_constantCoeff_apply,k5]
   intro i j hij
   apply key_table i j
   · rw [←hc1 i,←hc1 j,hij]
   · intro hi hj
     rw [←hc3 i hi,←hc3 j hj,hij]
 · intro i
   fin_cases i
   · exact P0
   · exact P1
   · exact P2
   · exact P3
   · exact P4
   · exact P5
end
end A329073.HasseP
end
section
namespace A329073.HasseP
open Polynomial A329105
noncomputable section
def sX : Cleared.P := (Cleared.x₀+4)*(Cleared.x₀+3)
def sY : Cleared.P := (Cleared.y₀+4)*(Cleared.y₀+3)
def hU (m n e : ℕ) : Cleared.P :=
 Cleared.rX^m*(Cleared.b Cleared.curve3)^(2*m)*sX^n*Cleared.x₀^e*Cleared.y₀^(m+2*n)
def hV (m n e : ℕ) : Cleared.P :=
 Cleared.rY^m*(Cleared.a Cleared.curve3)^(2*m)*sY^n*Cleared.y₀^e*Cleared.x₀^(m+2*n)
def hP (p m e : ℕ) : Cleared.P :=
 hU m (p-1) e*(reflect e (MomentPolynomials.numerator p)).map C -
   hV m (p-1) e*C (reflect e (MomentPolynomials.numerator p))
variable {K : Type*} [CommRing K]
lemma ev_hP (p m e : ℕ) (x y : K) :
   Cleared.ev x y (hP p m e) =
     ((x-1)*(x+4)*(x-5))^m*(Cleared.ev x y (Cleared.b Cleared.curve3))^(2*m)*((x+4)*(x+3))^(p-1)*
         x^e*y^(m+2*(p-1))*(reflect e (MomentPolynomials.numerator p)).eval₂ (Int.castRingHom K) y -
       ((y-1)*(y+4)*(y-5))^m*(Cleared.ev x y (Cleared.a Cleared.curve3))^(2*m)*((y+4)*(y+3))^(p-1)*
         y^e*x^(m+2*(p-1))*(reflect e (MomentPolynomials.numerator p)).eval₂ (Int.castRingHom K) x := by
 simp only [hP,hU,hV,sX,sY,map_sub,map_mul,map_pow,map_add,map_ofNat,Cleared.ev_x,Cleared.ev_y,
   Cleared.ev_Cx,Cleared.ev_Cy,Cleared.ev_rX,Cleared.ev_rY,eval₂_X]
lemma alg (m n e : ℕ) (x y A Bb Dx Dy T2 S2 dτ dσ sτ sσ Nσ Nτ k1 k2 : K)
   (hsx : x^2*sτ=(x+4)*(x+3)) (hsy : y^2*sσ=(y+4)*(y+3))
   (p1 : x^5*T2=(x-1)*(x+4)*(x-5)) (p5 : y^5*S2=(y-1)*(y+4)*(y-5))
   (p2 : x^2*dτ= -Dx) (p6 : y^2*dσ= -Dy) (r3 : A*Dy=Bb*Dx) :
   x^(e+5*m+2*n)*y^(e+5*m+2*n)*A^(2*m)*(k1^m*sτ^n*Nσ*(T2*dσ^2)^m-k2^m*sσ^n*Nτ*(S2*dτ^2)^m) =
     Dx^(2*m)*(k1^m*((x-1)*(x+4)*(x-5))^m*Bb^(2*m)*((x+4)*(x+3))^n*(y^e*Nσ)*x^e*y^(m+2*n) -
       k2^m*((y-1)*(y+4)*(y-5))^m*A^(2*m)*((y+4)*(y+3))^n*(x^e*Nτ)*y^e*x^(m+2*n)) := by
 have hq : (y^2*dσ)^2*A^2=Bb^2*Dx^2 := by rw [p6]; linear_combination (A*Dy+Bb*Dx)*r3
 have hq' : (x^2*dτ)^2=Dx^2 := by rw [p2]; ring
 calc _ = k1^m*(x^2*sτ)^n*(y^e*Nσ)*(x^5*T2)^m*((y^2*dσ)^2*A^2)^m*x^e*y^(m+2*n) -
       k2^m*(y^2*sσ)^n*(x^e*Nτ)*(y^5*S2)^m*((x^2*dτ)^2)^m*A^(2*m)*y^e*x^(m+2*n) := by ring
   _ = _ := by rw [hsx,hsy,p1,p5,hq,hq']; ring
lemma dX_Cx (f : ℤ[X]) : Cleared.dX (C f)=C (derivative f) := by
 have h := Cleared.dX_monomial 0 f
 rwa [monomial_zero_left,monomial_zero_left] at h
lemma dY_Cx (f : ℤ[X]) : Cleared.dY (C f)=0 := by rw [Cleared.dY_apply]; exact derivative_C
lemma dY_Cy (f : ℤ[X]) : Cleared.dY (f.map C)=(derivative f).map C := by
 rw [Cleared.dY_apply,derivative_map]
lemma dX_Cy (f : ℤ[X]) : Cleared.dX (f.map C)=0 := by
 induction f using Polynomial.induction_on' with
 | add f g hf hg => rw [Polynomial.map_add,map_add,hf,hg,add_zero]
 | monomial n c => rw [Polynomial.map_monomial,Cleared.dX_monomial,derivative_C,monomial_zero_right]
lemma ev_hU_diag (m n e : ℕ) :
   Cleared.ev (-5:ℤ) (-5) (hU m n e)=(-60)^m*138240^(2*m)*2^n*(-5)^e*(-5)^(m+2*n) := by
 simp only [hU,sX,map_mul,map_pow,map_add,map_ofNat,Cleared.ev_x,Cleared.ev_y,Cleared.ev_rX,Cleared.val_b,
   (even_two_mul m).neg_pow]
 norm_num
lemma ev_hV_diag (m n e : ℕ) :
   Cleared.ev (-5:ℤ) (-5) (hV m n e)=(-60)^m*138240^(2*m)*2^n*(-5)^e*(-5)^(m+2*n) := by
 simp only [hV,sY,map_mul,map_pow,map_add,map_ofNat,Cleared.ev_x,Cleared.ev_y,Cleared.ev_rY,Cleared.val_a]
 norm_num
lemma diag_delta (p m e : ℕ) : ∃ M : ℤ,
   Cleared.ev (-5:ℤ) (-5) (Cleared.δ Cleared.curve3 (hP p m e)) =
     (reflect e (MomentPolynomials.numerator p)).eval₂ (Int.castRingHom ℤ) (-5)*M -
       138240*(2*((-60)^m*138240^(2*m)*2^(p-1)*(-5)^e*(-5)^(m+2*(p-1))))*
         (derivative (reflect e (MomentPolynomials.numerator p))).eval₂ (Int.castRingHom ℤ) (-5) := by
 refine ⟨138240*(Cleared.ev (-5:ℤ) (-5) (Cleared.dX (hU m (p-1) e))-Cleared.ev (-5:ℤ) (-5) (Cleared.dX (hV m (p-1) e))) -
   138240*(Cleared.ev (-5:ℤ) (-5) (Cleared.dY (hU m (p-1) e))-Cleared.ev (-5:ℤ) (-5) (Cleared.dY (hV m (p-1) e))),?_⟩
 have hu := ev_hU_diag m (p-1) e
 have hv := ev_hV_diag m (p-1) e
 simp only [hP,Cleared.ev_δ,map_sub,Cleared.dMul,dX_Cx,dY_Cx,dY_Cy,dX_Cy,map_add,map_mul,map_zero,
   Cleared.ev_Cx,Cleared.ev_Cy,Cleared.val_a,Cleared.val_b]
 rw [hu,hv]
 ring
lemma reflect_derivative (f : ℤ[X]) (e : ℕ) (hf : f.natDegree≤ e+1) :
   X*derivative (reflect (e+1) f)+reflect e (derivative f)=C ((e:ℤ)+1)*reflect (e+1) f := by
 ext n
 rw [coeff_add,coeff_C_mul,coeff_reflect,coeff_reflect,coeff_derivative]
 rcases n with _|n
 · rw [mul_comm X,coeff_mul_X_zero,zero_add,revAt_le (Nat.zero_le _),revAt_le (Nat.zero_le _),
     Nat.sub_zero,Nat.sub_zero]
   ring
 · rw [coeff_X_mul,coeff_derivative,coeff_reflect]
   rcases Nat.lt_or_ge n e with h|h
   · rw [revAt_le (by omega : n+1≤ e+1),revAt_le (by omega : n+1≤ e)]
     have e1 : e+1-(n+1)=e-n := by omega
     have e2 : e-(n+1)+1=e-n := by omega
     rw [e1,e2,Nat.cast_sub (by omega : n+1≤ e)]
     push_cast; ring
   · rcases Nat.eq_or_lt_of_le h with h|h
     · rw [←h,revAt_le (le_refl _),Nat.sub_self,revAt_eq_self_of_lt (by omega : e< e+1),
         coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree< e+1+1)]
       push_cast; ring
     · rw [revAt_eq_self_of_lt (by omega : e+1< n+1),revAt_eq_self_of_lt (by omega : e< n+1),
         coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree< n+1),
         coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree< n+1+1)]
       ring
lemma translate {F : Type*} [CommRing F] (f : ℤ[X]) (e : ℕ) (hf : f.natDegree≤ e+1) (x t : F)
   (hxt : x*t=1) (h0 : f.eval₂ (Int.castRingHom F) t=0)
   (hd : (derivative (reflect (e+1) f)).eval₂ (Int.castRingHom F) x=0) :
   (derivative f).eval₂ (Int.castRingHom F) t=0 := by
 have h := congrArg (eval₂ (Int.castRingHom F) x) (reflect_derivative f e hf)
 simp only [eval₂_add,eval₂_mul,eval₂_X,eval₂_C,hd,mul_zero,zero_add] at h
 have hd' : (derivative f).natDegree≤ e :=
   (natDegree_derivative_le f).trans (by omega)
 rw [Cleared.reflect_eval x t hxt _ e hd',Cleared.reflect_eval x t hxt _ (e+1) hf,h0,mul_zero,
   mul_zero] at h
 calc _ = (x*t)^e*(derivative f).eval₂ (Int.castRingHom F) t := by rw [hxt,one_pow,one_mul]
   _ = t^e*(x^e*(derivative f).eval₂ (Int.castRingHom F) t) := by ring
   _ = 0 := by rw [h,mul_zero]
end
end A329073.HasseP
end
section
namespace A329073.BranchesP
open PowerSeries
open A329073.Deck A329073.HeckeCusp A329073.IntegralHecke
open A329105 A329105.IntegralCorrespondence A329105.CurveIntegralChart
noncomputable section
lemma eis_int_dvd (p : ℕ) (m : ℤ) (k : ℕ) (g : Eis) (h : (m:Eis)=((p:ℕ):Eis)^k*g) :
   (p:ℤ)^k ∣ m := by
 have e : ((p:ℕ):Eis)^k=(((p:ℤ)^k:ℤ):Eis) := by rw [Int.cast_pow,Int.cast_natCast]
 rw [e] at h
 have h' := congrArg Eis.re h
 simp only [Eis.intCast_re,Eis.mul_re,Eis.intCast_im,zero_mul,sub_zero] at h'
 exact ⟨g.re,h'⟩
lemma coeff_zero_dvd (p : ℕ) (F : PE) (k : ℕ) (G : LaurentSeries Eis)
   (h : LaurentDerivative.ins (R:=Eis) F=((p:ℕ):LaurentSeries Eis)^k*G) :
   ∃ g : Eis, constantCoeff F=((p:ℕ):Eis)^k*g := by
 refine ⟨G.coeff 0,?_⟩
 have h1 : (LaurentDerivative.ins (R:=Eis) F).coeff 0=(((p:ℕ):LaurentSeries Eis)^k*G).coeff 0 := by
   rw [h]
 have h2 : (LaurentDerivative.ins (R:=Eis) F).coeff 0=constantCoeff F := by
   have := HahnSeries.ofPowerSeries_apply_coeff (Γ:=ℤ) F 0
   simp only [Nat.cast_zero,coeff_zero_eq_constantCoeff_apply] at this
   exact this
 rw [←map_natCast (HahnSeries.C (Γ:=ℤ) (R:=Eis)) p,←map_pow,HahnSeries.C_mul_eq_smul,
   HahnSeries.coeff_smul,smul_eq_mul] at h1
 rw [←h2,h1]
lemma lead_dvd (p : ℕ) (wi : PE) (hwi : constantCoeff wi=1) (x : LaurentSeries Eis)
   (hx : LaurentDerivative.ins (R:=Eis) X^3*x=LaurentDerivative.ins (R:=Eis) wi)
   (k : ℕ) (a : Polynomial ℤ) (d : ℕ) (ha : a.natDegree≤ d)
   (hdv : ((p:ℕ):LaurentSeries Eis)^k ∣ a.eval₂ (Int.castRingHom (LaurentSeries Eis)) x) :
   (p:ℤ)^k ∣ a.coeff d := by
 obtain ⟨G,hG⟩ := hdv
 have e := Branches.lead_eq wi x hx a d ha
 rw [hG] at e
 obtain ⟨g,hg⟩ := coeff_zero_dvd p _ k (LaurentDerivative.ins (R:=Eis) X^(3*d)*G) (by rw [←e]; ring)
 rw [Branches.lead_coeff wi hwi a d] at hg
 exact eis_int_dvd p _ k g hg
lemma detect_coeff (p : ℕ) (wi : PE) (hwi : constantCoeff wi=1) (x : LaurentSeries Eis)
   (hx : LaurentDerivative.ins (R:=Eis) X^3*x=LaurentDerivative.ins (R:=Eis) wi) (k : ℕ) :
   ∀ d (a : Polynomial ℤ), a.natDegree≤ d →
     ((p:ℕ):LaurentSeries Eis)^k ∣ a.eval₂ (Int.castRingHom (LaurentSeries Eis)) x →
     ∀ m, (p:ℤ)^k ∣ a.coeff m := by
 intro d
 induction d with
 | zero =>
   intro a ha hdv m
   rcases Nat.eq_zero_or_pos m with rfl|hm
   · exact lead_dvd p wi hwi x hx k a 0 ha hdv
   · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; exact dvd_zero _
 | succ d ih =>
   intro a ha hdv m
   obtain ⟨q,hq⟩ := lead_dvd p wi hwi x hx k a (d+1) ha hdv
   obtain ⟨a',ha'⟩ : ∃ a', a'=a-Polynomial.C (a.coeff (d+1))*Polynomial.X^(d+1) := ⟨_,rfl⟩
   have hdeg : a'.natDegree≤ d := by
     rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
     intro N hN
     rw [ha',Polynomial.coeff_sub,Polynomial.coeff_C_mul_X_pow]
     split_ifs with h
     · rw [h,sub_self]
     · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),sub_zero]
   have hdv' : ((p:ℕ):LaurentSeries Eis)^k ∣ a'.eval₂ (Int.castRingHom (LaurentSeries Eis)) x := by
     rw [ha',Polynomial.eval₂_sub,Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_X_pow,hq]
     refine dvd_sub hdv (Dvd.intro (((q:ℤ):LaurentSeries Eis)*x^(d+1)) ?_)
     simp only [eq_intCast]
     push_cast
     ring
   have e : a.coeff m=a'.coeff m+(Polynomial.C (a.coeff (d+1))*Polynomial.X^(d+1)).coeff m := by
     rw [ha',Polynomial.coeff_sub]; ring
   rw [e]
   refine dvd_add (ih a' hdeg hdv' m) ?_
   rw [Polynomial.coeff_C_mul_X_pow]
   split_ifs
   · exact ⟨q,hq⟩
   · exact dvd_zero _
lemma detect (p : ℕ) (wi : PE) (hwi : constantCoeff wi=1) (x : LaurentSeries Eis)
   (hx : LaurentDerivative.ins (R:=Eis) X^3*x=LaurentDerivative.ins (R:=Eis) wi)
   (a : Polynomial ℤ) (k : ℕ)
   (h : ((p:ℕ):LaurentSeries Eis)^k ∣ Polynomial.eval₂RingHom (Int.castRingHom (LaurentSeries Eis)) x a) :
   (p:ℤ)^k ∣ Polynomial.eval₂RingHom (Int.castRingHom ℤ) (-5) a := by
 have hall := detect_coeff p wi hwi x hx k a.natDegree a le_rfl h
 obtain ⟨q,rfl⟩ := (Polynomial.C_dvd_iff_dvd_coeff _ _).mpr hall
 rw [map_mul,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C]
 simp only [eq_intCast,Int.cast_id]
 exact dvd_mul_right _ _
end
end A329073.BranchesP
end
section
namespace A329073P3
lemma root_dvd (p : ℕ) (hp : p.Prime) (n : ℕ) (γ : ℤ) :
   ∀ (r : ℕ) (a : ℕ → ℤ), (∀ m, (p : ℤ) ^ (r * m) ∣ a m) →
     γ ^ n + ∑ m ∈ Finset.Ico 1 (n + 1), a m * γ ^ (n - m) = 0 → (p : ℤ) ^ r ∣ γ := by
 intro r
 induction r with
 | zero => intro a _ _; simp
 | succ r ih =>
   intro a ha h
   have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
   have hp0 : (p : ℤ) ≠ 0 := hp'.ne_zero
   have hr : (p : ℤ) ^ r ∣ γ :=
     ih a (fun m => (pow_dvd_pow (p : ℤ) (Nat.mul_le_mul_right m (Nat.le_succ r))).trans (ha m)) h
   obtain ⟨δ, rfl⟩ := hr
   choose b hb using ha
   have key : (p : ℤ) ^ (r * n) * (δ ^ n + ∑ m ∈ Finset.Ico 1 (n + 1),
       (p : ℤ) ^ m * b m * δ ^ (n - m)) = 0 := by
     rw [← h, mul_add, Finset.mul_sum]
     congr 1
     · rw [mul_pow, ← pow_mul]
     · apply Finset.sum_congr rfl
       intro m hm
       obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm
       rw [hb m, mul_pow, ← pow_mul]
       have e1 : (r + 1) * m = r * m + m := by ring
       have e2 : r * n = r * m + r * (n - m) := by
         rw [← Nat.mul_add]; congr 1; omega
       rw [e1, e2, pow_add, pow_add]
       ring
   have h0 := (mul_eq_zero.mp key).resolve_left (pow_ne_zero _ hp0)
   have hdiv : (p : ℤ) ∣ δ ^ n := by
     have : δ ^ n = -∑ m ∈ Finset.Ico 1 (n + 1), (p : ℤ) ^ m * b m * δ ^ (n - m) := by linarith
     rw [this]
     apply Dvd.dvd.neg_right
     apply Finset.dvd_sum
     intro m hm
     obtain ⟨hm1, _⟩ := Finset.mem_Ico.mp hm
     exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_pow_self _ (by omega)) _) _
   have hδ := hp'.dvd_of_dvd_pow hdiv
   rw [pow_succ]
   exact mul_dvd_mul_left _ hδ
end A329073P3
namespace A329073P3
open Polynomial
lemma pow_card_dvd_prod {B : Type*} [CommRing B] (x : B) (t : Multiset B)
   (h : ∀ a ∈ t, x ∣ a) : x ^ Multiset.card t ∣ t.prod := by
 induction t using Multiset.induction_on with
 | empty => simp
 | cons a t ih =>
   rw [Multiset.card_cons, Multiset.prod_cons, pow_succ']
   exact mul_dvd_mul (h a (Multiset.mem_cons_self a t))
     (ih (fun b hb => h b (Multiset.mem_cons_of_mem hb)))
lemma esymm_dvd {B : Type*} [CommRing B] (q : B) (r : ℕ) (s : Multiset B)
   (hs : ∀ e ∈ s, q ^ r ∣ e) (m : ℕ) : q ^ (r * m) ∣ s.esymm m := by
 rw [Multiset.esymm]
 apply Multiset.dvd_sum
 intro x hx
 obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hx
 obtain ⟨hle, hcard⟩ := Multiset.mem_powersetCard.mp ht
 have := pow_card_dvd_prod (q ^ r) t (fun a ha => hs a (Multiset.mem_of_le hle ha))
 rwa [hcard, ← pow_mul] at this
lemma prod_coeff_dvd {B : Type*} [CommRing B] (q : B) (r : ℕ) (s : Multiset B)
   (hs : ∀ e ∈ s, q ^ r ∣ e) (m : ℕ) (hm : m ≤ Multiset.card s) :
   q ^ (r * m) ∣ ((s.map (fun e => X - C e)).prod).coeff (Multiset.card s - m) := by
 rw [Multiset.prod_X_sub_C_coeff s (Nat.sub_le _ _), Nat.sub_sub_self hm]
 exact Dvd.dvd.mul_left (esymm_dvd q r s hs m) _
end A329073P3
namespace A329073P3
open Polynomial
lemma charpoly_branches {A B S : Type*} [CommRing A] [CommRing B] [IsDomain B] [CommRing S]
   [Algebra A S] (pb : PowerBasis A S) (ι : A →+* B) (ev : Fin pb.dim → S →+* B)
   (hι : ∀ i a, ev i (algebraMap A S a) = ι a)
   (hy : Function.Injective (fun i => ev i pb.gen)) (x : S) :
   ((Algebra.leftMulMatrix pb.basis x).charpoly).map ι = ∏ i, (X - C (ev i x)) := by
 classical
 have hevb : ∀ i j, ev i (pb.basis j) = (ev i pb.gen) ^ (j : ℕ) := by
   intro i j
   rw [PowerBasis.coe_basis, map_pow]
 have hsm : ∀ i (a : A) (w : S), ev i (a • w) = ι a * ev i w := by
   intro i a w
   rw [Algebra.smul_def, map_mul, hι]
 have hVM : Matrix.vandermonde (fun i => ev i pb.gen) * (Algebra.leftMulMatrix pb.basis x).map ι =
     Matrix.diagonal (fun i => ev i x) * Matrix.vandermonde (fun i => ev i pb.gen) := by
   ext i j
   rw [Matrix.mul_apply, Matrix.diagonal_mul]
   simp only [Matrix.vandermonde_apply, Matrix.map_apply]
   have h1 : x * pb.basis j = ∑ k, (Algebra.leftMulMatrix pb.basis x) k j • pb.basis k := by
     have := pb.basis.sum_repr (x * pb.basis j)
     rw [← this]
     apply Finset.sum_congr rfl
     intro k _
     rw [Algebra.leftMulMatrix_eq_repr_mul]
   have h2 := congrArg (ev i) h1
   rw [map_mul, map_sum] at h2
   simp only [hsm, hevb] at h2
   rw [h2]
   apply Finset.sum_congr rfl
   intro k _
   ring
 have hchar : (Matrix.vandermonde (fun i => ev i pb.gen)).map C *
     ((Algebra.leftMulMatrix pb.basis x).map ι).charmatrix =
     (Matrix.diagonal (fun i => ev i x)).charmatrix *
       (Matrix.vandermonde (fun i => ev i pb.gen)).map C := by
   have e1 : ((Algebra.leftMulMatrix pb.basis x).map ι).charmatrix =
       Matrix.scalar _ (X : B[X]) - ((Algebra.leftMulMatrix pb.basis x).map ι).map C := rfl
   have e2 : (Matrix.diagonal (fun i => ev i x)).charmatrix =
       Matrix.scalar _ (X : B[X]) - (Matrix.diagonal (fun i => ev i x)).map C := rfl
   rw [e1, e2, Matrix.mul_sub, Matrix.sub_mul]
   congr 1
   · ext i j
     simp [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
   · rw [← Matrix.map_mul, ← Matrix.map_mul, hVM]
 have hdet := congrArg Matrix.det hchar
 rw [Matrix.det_mul, Matrix.det_mul] at hdet
 have hVdet : ((Matrix.vandermonde (fun i => ev i pb.gen)).map C).det =
     C (Matrix.vandermonde (fun i => ev i pb.gen)).det := by
   rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
 have hV0 : (Matrix.vandermonde (fun i => ev i pb.gen)).det ≠ 0 :=
   Matrix.det_vandermonde_ne_zero_iff.mpr hy
 have hD : (Matrix.diagonal (fun i => ev i x)).charmatrix.det = ∏ i, (X - C (ev i x)) := by
   have : (Matrix.diagonal (fun i => ev i x)).charmatrix =
       Matrix.diagonal (fun i => X - C (ev i x)) := by
     ext i j
     rw [Matrix.charmatrix_apply]
     by_cases h : i = j
     · subst h; simp
     · simp [h]
   rw [this, Matrix.det_diagonal]
 have hfin : ((Algebra.leftMulMatrix pb.basis x).map ι).charpoly = ∏ i, (X - C (ev i x)) := by
   have hc : (C (Matrix.vandermonde (fun i => ev i pb.gen)).det : B[X]) ≠ 0 := by simpa using hV0
   apply mul_left_cancel₀ hc
   rw [← hVdet, ← hD]
   exact hdet.trans (mul_comm _ _)
 rw [← Matrix.charpoly_map, hfin]
end A329073P3
namespace A329073P3
open Polynomial
lemma root_dvd_poly (p : ℕ) (hp : p.Prime) (f : ℤ[X]) (hf : f.Monic) (r : ℕ)
   (hc : ∀ m, m ≤ f.natDegree → (p : ℤ) ^ (r * m) ∣ f.coeff (f.natDegree - m))
   (γ : ℤ) (hγ : f.eval γ = 0) : (p : ℤ) ^ r ∣ γ := by
 set n := f.natDegree with hn
 let a : ℕ → ℤ := fun m => if m ≤ n then f.coeff (n - m) else 0
 have ha : ∀ m, (p : ℤ) ^ (r * m) ∣ a m := by
   intro m
   by_cases h : m ≤ n
   · simp only [a, if_pos h]; exact hc m h
   · simp only [a, if_neg h]; exact dvd_zero _
 apply root_dvd p hp n γ r a ha
 have hsum : ∑ m ∈ Finset.Ico 1 (n + 1), a m * γ ^ (n - m) =
     ∑ j ∈ Finset.range n, f.coeff j * γ ^ j := by
   rw [Finset.sum_Ico_eq_sum_range, show n + 1 - 1 = n by omega,
     ← Finset.sum_range_reflect (fun j => f.coeff j * γ ^ j) n]
   apply Finset.sum_congr rfl
   intro k hk
   have hk' := Finset.mem_range.mp hk
   have h1 : 1 + k ≤ n := by omega
   simp only [a, if_pos h1]
   rw [show n - (1 + k) = n - 1 - k by omega]
 rw [hsum]
 have he := hγ
 rw [Polynomial.eval_eq_sum_range, ← hn, Finset.sum_range_succ] at he
 have hlead : f.coeff n = 1 := hf.coeff_natDegree
 rw [hlead, one_mul] at he
 linarith
lemma transport {A B S : Type*} [CommRing A] [CommRing B] [IsDomain B] [CommRing S]
   [Algebra A S] (p : ℕ) (hp : p.Prime) (pb : PowerBasis A S) (ι : A →+* B)
   (ev : Fin pb.dim → S →+* B) (hι : ∀ i a, ev i (algebraMap A S a) = ι a)
   (hy : Function.Injective (fun i => ev i pb.gen))
   (e₀ : A →+* ℤ) (ev₀ : S →+* ℤ) (h₀ : ∀ a, ev₀ (algebraMap A S a) = e₀ a)
   (hdet : ∀ (a : A) (k : ℕ), (p : B) ^ k ∣ ι a → (p : ℤ) ^ k ∣ e₀ a)
   (x : S) (r : ℕ) (hd : ∀ i, (p : B) ^ r ∣ ev i x) : (p : ℤ) ^ r ∣ ev₀ x := by
 classical
 haveI : Nontrivial A := e₀.domain_nontrivial
 have hmon : (Algebra.leftMulMatrix pb.basis x).charpoly.Monic := Matrix.charpoly_monic _
 have hdeg : (Algebra.leftMulMatrix pb.basis x).charpoly.natDegree = pb.dim := by
   rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
 have hsplit := charpoly_branches pb ι ev hι hy x
 have hcoef : ∀ m, m ≤ pb.dim →
     (p : ℤ) ^ (r * m) ∣ e₀ ((Algebra.leftMulMatrix pb.basis x).charpoly.coeff (pb.dim - m)) := by
   intro m hm
   apply hdet
   rw [← Polynomial.coeff_map]
   have hs : (Algebra.leftMulMatrix pb.basis x).charpoly.map ι =
       ((Finset.univ.val.map (fun i => ev i x)).map (fun e => X - C e)).prod := by
     rw [hsplit, Multiset.map_map]
     rfl
   have hcard : Multiset.card (Finset.univ.val.map (fun i : Fin pb.dim => ev i x)) = pb.dim := by
     simp
   have := prod_coeff_dvd (p : B) r (Finset.univ.val.map (fun i => ev i x))
     (by
       intro e he
       obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp he
       exact hd i) m (by rw [hcard]; exact hm)
   rw [hcard] at this
   rw [hs]
   exact this
 have hCH : aeval x (Algebra.leftMulMatrix pb.basis x).charpoly = 0 := by
   have h1 := Matrix.aeval_self_charpoly (Algebra.leftMulMatrix pb.basis x)
   have h2 := Polynomial.aeval_algHom_apply (Algebra.leftMulMatrix pb.basis) x
     (Algebra.leftMulMatrix pb.basis x).charpoly
   rw [h1] at h2
   exact Algebra.leftMulMatrix_injective pb.basis (by rw [← h2, map_zero])
 have hcomp : ev₀.comp (algebraMap A S) = e₀ := RingHom.ext h₀
 have hzero : ((Algebra.leftMulMatrix pb.basis x).charpoly.map e₀).eval (ev₀ x) = 0 := by
   have := congrArg ev₀ hCH
   rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂, hcomp] at this
   rwa [Polynomial.eval_map]
 have hmon' := hmon.map e₀
 have hdeg' : ((Algebra.leftMulMatrix pb.basis x).charpoly.map e₀).natDegree = pb.dim := by
   rw [hmon.natDegree_map, hdeg]
 apply root_dvd_poly p hp _ hmon' r _ _ hzero
 intro m hm
 rw [hdeg'] at hm ⊢
 rw [Polynomial.coeff_map]
 exact hcoef m hm
end A329073P3
end
section
namespace A329105.BiquadraticCertificate
open PackedLaurent.Form CartierResidue AddMonoidAlgebra
open SparseLaurent (Exp)
noncomputable section
abbrev LF (R : Type*) [CommRing R] := AddMonoidAlgebra R Exp
abbrev evalF {R : Type*} [CommRing R] (f : PackedLaurent.Form) : LF R :=
 AddMonoidAlgebra.mapRingHom _ (Int.castRingHom R) (denotation f)
private lemma eval_form_scale {R : Type*} [CommRing R] (n : ℤ) (f : PackedLaurent.Form) :
   evalF (R:=R) (scale n f)=(n:LF R)*evalF f := by
 have h : (single (0:Exp) n : Laurent Exp)=(n:Laurent Exp) := rfl
 simp only [evalF,scale,constant,denotation,map_mul,h,map_intCast]
structure Pair where
 re : PackedLaurent.Form
 im : PackedLaurent.Form
namespace Pair
def zero : Pair := ⟨constant 0,constant 0⟩
def add (a b : Pair) : Pair := ⟨PackedLaurent.Form.add a.re b.re,PackedLaurent.Form.add a.im b.im⟩
def smul (n : ℤ) (a : Pair) : Pair := ⟨scale n a.re,scale n a.im⟩
def mul (k : ℤ) (a b : Pair) : Pair :=
 ⟨PackedLaurent.Form.add (.mul a.re b.re) (scale k (.mul a.im b.im)),
   PackedLaurent.Form.add (.mul a.re b.im) (.mul a.im b.re)⟩
variable {R : Type*} [CommRing R]
def eval (r : LF R) (p : Pair) : LF R := evalF p.re+r*evalF p.im
lemma eval_zero (r : LF R) : eval r zero=0 := by
 simp only [evalF,eval,zero,constant,denotation,single_zero,map_zero,mul_zero,add_zero]
lemma eval_add (r : LF R) (a b : Pair) : eval r (add a b)=eval r a+eval r b := by
 simp only [evalF,eval,add,denotation,map_add]
 ring
lemma eval_smul (r : LF R) (n : ℤ) (a : Pair) : eval r (smul n a)=(n:LF R)*eval r a := by
 simp only [eval,smul,eval_form_scale]
 ring
lemma eval_mul (r : LF R) (n : ℤ) (hn : r^2=(n:LF R)) (a b : Pair) : eval r (mul n a b)=eval r a*eval r b := by
 simp only [mul,eval,eval_form_scale,evalF,denotation,map_add,map_mul]
 linear_combination -(evalF a.im*evalF b.im)*hn
end Pair
structure BiForm where
 re : Pair
 im : Pair
namespace BiForm
def zero : BiForm := ⟨Pair.zero,Pair.zero⟩
def atom (e : Exp) (a b c d : ℤ) : BiForm := ⟨⟨.atom e a,.atom e b⟩,⟨.atom e c,.atom e d⟩⟩
def add (a b : BiForm) : BiForm := ⟨Pair.add a.re b.re,Pair.add a.im b.im⟩
def scale (n : ℤ) (a : BiForm) : BiForm := ⟨Pair.smul n a.re,Pair.smul n a.im⟩
def sub (a b : BiForm) : BiForm := add a (scale (-1) b)
def sum (xs : List BiForm) : BiForm := xs.foldr add zero
def mapForm (f : PackedLaurent.Form → PackedLaurent.Form) (a : BiForm) : BiForm :=
 ⟨⟨f a.re.re,f a.re.im⟩,⟨f a.im.re,f a.im.im⟩⟩
def logDiff (f : Exp →+ ℤ) := mapForm (PackedLaurent.Form.logDiff f)
variable {R : Type*} [CommRing R]
def eval (r₃ r₅ : LF R) (a : BiForm) : LF R := Pair.eval r₃ a.re+r₅*Pair.eval r₃ a.im
@[simp] lemma eval_zero (r₃ r₅ : LF R) : eval r₃ r₅ zero=0 := by simp [zero,eval,Pair.eval_zero]
@[simp] lemma eval_add (r₃ r₅ : LF R) (a b : BiForm) :
   eval r₃ r₅ (add a b)=eval r₃ r₅ a+eval r₃ r₅ b := by
 simp only [eval,add,Pair.eval_add]
 ring
@[simp] lemma eval_scale (r₃ r₅ : LF R) (n : ℤ) (a : BiForm) :
   eval r₃ r₅ (scale n a)=(n:LF R)*eval r₃ r₅ a := by
 simp only [eval,scale,Pair.eval_smul]
 ring
@[simp] lemma eval_sub (r₃ r₅ : LF R) (a b : BiForm) :
   eval r₃ r₅ (sub a b)=eval r₃ r₅ a-eval r₃ r₅ b := by
 simp [sub,sub_eq_add_neg]
@[simp] lemma eval_sum (r₃ r₅ : LF R) (xs : List BiForm) :
   eval r₃ r₅ (sum xs)=(xs.map (eval r₃ r₅)).sum := by
 induction xs with
 | nil => simp [sum]
 | cons a xs ih =>
   change eval r₃ r₅ (add a (sum xs))=eval r₃ r₅ a+(xs.map (eval r₃ r₅)).sum
   rw [eval_add,ih]
end BiForm
end
end A329105.BiquadraticCertificate
end
section
namespace A329073.GraphData
open A329105.BiquadraticCertificate A329105.BiquadraticCertificate.BiForm
def h0 : BiForm := sum [
 atom (0,0,0,0) 2 1 0 1,
 atom (0,1,0,0) 1 3 1 1,
 atom (1,0,0,0) (-1) 0 3 (-2),
 atom (1,1,0,0) 2 0 0 0
]
def h1 : BiForm := sum [
 atom (0,0,0,0) (-2) 1 (-12) 7,
 atom (0,0,1,0) (-52) 1 (-2) 7,
 atom (0,0,2,0) 2 (-1) (-8) (-7),
 atom (0,1,0,0) 4 (-2) 0 0,
 atom (0,1,1,0) 9 3 5 5,
 atom (0,1,2,0) (-14) (-8) 0 0,
 atom (1,0,0,0) 1 0 3 (-2),
 atom (1,0,1,0) 1 0 3 (-2),
 atom (1,0,2,0) (-1) 0 (-3) 2,
 atom (1,1,0,0) (-2) 0 0 0,
 atom (1,1,1,0) (-2) 0 0 0,
 atom (1,1,2,0) 2 0 0 0
]
def h2 : BiForm := sum [
 atom (0,0,0,0) 2 (-1) 2 (-1),
 atom (0,0,1,0) 11 7 5 3,
 atom (1,0,0,0) (-1) 0 (-1) 0,
 atom (1,0,1,0) 2 0 0 0
]
def h3 : BiForm := sum [
 atom (0,0,0,0) 5 (-5) (-5) 5,
 atom (0,0,1,0) (-10) 10 0 0,
 atom (0,1,0,0) (-15) 5 1 1,
 atom (0,1,1,0) (-10) 0 (-2) 8,
 atom (0,2,0,0) 0 0 (-2) (-2),
 atom (0,2,1,0) 5 5 (-1) (-1),
 atom (1,0,0,0) (-25) 15 25 (-15),
 atom (1,0,1,0) 50 (-30) 0 0
]
end A329073.GraphData
end
section
namespace A329105.IntegralTransform
open PackedLaurent.Form AddMonoidAlgebra
open PackedLaurent (Form)
open SparseLaurent (Exp)
noncomputable section
abbrev LF (R : Type*) [CommRing R] := AddMonoidAlgebra R Exp
abbrev castForm (R : Type*) [CommRing R] (f : Form) : LF R :=
 mapRingHom _ (Int.castRingHom R) (denotation f)
variable {R : Type*} [CommRing R]
@[simp] lemma cast_atom (e : Exp) (a : ℤ) : castForm R (.atom e a)=single e (a:R) := by
 simp only [castForm,denotation,mapRingHom_single,Int.coe_castRingHom]
@[simp] lemma cast_add (f g : Form) : castForm R (.add f g)=castForm R f+castForm R g := by
 simp only [castForm,denotation,map_add]
@[simp] lemma cast_mul (f g : Form) : castForm R (.mul f g)=castForm R f*castForm R g := by
 simp only [castForm,denotation,map_mul]
end
end A329105.IntegralTransform
end
section
namespace A329105.GraphMoment
variable {R M : Type*} [CommRing R] [AddCommGroup M]
abbrev Vec (R : Type*) := R×R×R
def det (u v w : Vec R) : R := u.1*(v.2.1*w.2.2-v.2.2*w.2.1)-
 u.2.1*(v.1*w.2.2-v.2.2*w.1)+u.2.2*(v.1*w.2.1-v.2.1*w.1)
variable (d₁ d₂ d₃ : Derivation ℤ R R)
def closed (v : Vec R) : Prop := d₁ v.2.1=d₂ v.1 ∧ d₁ v.2.2=d₃ v.1 ∧ d₂ v.2.2=d₃ v.2.1
def grad (a : R) : Vec R := (d₁ a,d₂ a,d₃ a)
def weighted (k : ℕ) (a : R) : Vec R := (a^k*d₁ a,a^k*d₂ a,a^k*d₃ a)
private lemma weighted_symm (d e : Derivation ℤ R R) (h : ∀ x, d (e x)=e (d x)) (a : R) (k : ℕ) :
   d (a^k*e a)=e (a^k*d a) := by
 simp only [d.leibniz,e.leibniz,d.leibniz_pow,e.leibniz_pow,smul_eq_mul,nsmul_eq_mul,h]
 ring
lemma weighted_closed (h₁₂ : ∀ x, d₁ (d₂ x)=d₂ (d₁ x)) (h₁₃ : ∀ x, d₁ (d₃ x)=d₃ (d₁ x))
   (h₂₃ : ∀ x, d₂ (d₃ x)=d₃ (d₂ x)) (a : R) (k : ℕ) : closed d₁ d₂ d₃ (weighted d₁ d₂ d₃ k a) :=
 ⟨weighted_symm d₁ d₂ h₁₂ a k,weighted_symm d₁ d₃ h₁₃ a k,weighted_symm d₂ d₃ h₂₃ a k⟩
lemma det_grad (L : R →+ M) (h₁ : ∀ x, L (d₁ x)=0) (h₂ : ∀ x, L (d₂ x)=0) (h₃ : ∀ x, L (d₃ x)=0)
   (a : R) (v w : Vec R) (hv : closed d₁ d₂ d₃ v) (hw : closed d₁ d₂ d₃ w) :
   L (det (grad d₁ d₂ d₃ a) v w)=0 := by
 obtain ⟨v12,v13,v23⟩ := hv
 obtain ⟨w12,w13,w23⟩ := hw
 have he : det (grad d₁ d₂ d₃ a) v w =
     d₁ (a*(v.2.1*w.2.2-v.2.2*w.2.1))-d₂ (a*(v.1*w.2.2-v.2.2*w.1))+
     d₃ (a*(v.1*w.2.1-v.2.1*w.1)) := by
   simp only [det,grad,d₁.leibniz,d₂.leibniz,d₃.leibniz,smul_eq_mul,map_sub,v12,v13,v23,w12,w13,w23]
   ring
 rw [he,map_add,map_sub,h₁,h₂,h₃,sub_zero,add_zero]
def numerator (a b c d : R) : R :=
 a*det (grad d₁ d₂ d₃ b) (grad d₁ d₂ d₃ c) (grad d₁ d₂ d₃ d)-
 b*det (grad d₁ d₂ d₃ a) (grad d₁ d₂ d₃ c) (grad d₁ d₂ d₃ d)+
 c*det (grad d₁ d₂ d₃ a) (grad d₁ d₂ d₃ b) (grad d₁ d₂ d₃ d)-
 d*det (grad d₁ d₂ d₃ a) (grad d₁ d₂ d₃ b) (grad d₁ d₂ d₃ c)
private lemma grad_prod (a b : R) (i j : ℕ) (d : Derivation ℤ R R) :
   d (a^(i+1)*b^(j+1)) = (i+1:R)*b^(j+1)*(a^i*d a)+(j+1:R)*a^(i+1)*(b^j*d b) := by
 simp only [d.leibniz,d.leibniz_pow,smul_eq_mul,nsmul_eq_mul,Nat.add_sub_cancel]
 push_cast
 ring
private lemma cofactor_scaling (L : R →+ M) (h₁ : ∀ x, L (d₁ x)=0) (h₂ : ∀ x, L (d₂ x)=0) (h₃ : ∀ x, L (d₃ x)=0)
   (h₁₂ : ∀ x, d₁ (d₂ x)=d₂ (d₁ x)) (h₁₃ : ∀ x, d₁ (d₃ x)=d₃ (d₁ x)) (h₂₃ : ∀ x, d₂ (d₃ x)=d₃ (d₂ x))
   (a b c d : R) (i j : ℕ) (hz : (i+1:R)+(j+1:R)=0) :
   L ((i+1:R)*((a*b)^i*(c*d)^j*numerator d₁ d₂ d₃ a b c d))=0 := by
 let wa := weighted d₁ d₂ d₃ i a
 let wb := weighted d₁ d₂ d₃ i b
 let wc := weighted d₁ d₂ d₃ j c
 let wd := weighted d₁ d₂ d₃ j d
 let A := a^(i+1)*det wb wc wd
 let B := -b^(i+1)*det wa wc wd
 let C := c^(j+1)*det wa wb wd
 let D := -d^(j+1)*det wa wb wc
 have hc : closed d₁ d₂ d₃ wc := weighted_closed d₁ d₂ d₃ h₁₂ h₁₃ h₂₃ c j
 have hd : closed d₁ d₂ d₃ wd := weighted_closed d₁ d₂ d₃ h₁₂ h₁₃ h₂₃ d j
 have hb : closed d₁ d₂ d₃ wb := weighted_closed d₁ d₂ d₃ h₁₂ h₁₃ h₂₃ b i
 have pB : det (grad d₁ d₂ d₃ (a^(i+1)*b^(i+1))) wc wd=(i+1:R)*A-(i+1:R)*B := by
   simp only [A,B,wa,wb,wc,wd,det,grad,weighted,grad_prod]
   ring
 have pC : det (grad d₁ d₂ d₃ (a^(i+1)*c^(j+1))) wb wd=(i+1:R)*C-(j+1:R)*A := by
   simp only [A,C,wa,wb,wc,wd,det,grad,weighted,grad_prod]
   ring
 have pD : det (grad d₁ d₂ d₃ (a^(i+1)*d^(j+1))) wb wc=(j+1:R)*A-(i+1:R)*D := by
   simp only [A,D,wa,wb,wc,wd,det,grad,weighted,grad_prod]
   ring
 have hB := det_grad d₁ d₂ d₃ L h₁ h₂ h₃ (a^(i+1)*b^(i+1)) wc wd hc hd
 have hC := det_grad d₁ d₂ d₃ L h₁ h₂ h₃ (a^(i+1)*c^(j+1)) wb wd hb hd
 have hD := det_grad d₁ d₂ d₃ L h₁ h₂ h₃ (a^(i+1)*d^(j+1)) wb wc hb hc
 rw [pB] at hB
 rw [pC] at hC
 rw [pD] at hD
 have he : (a*b)^i*(c*d)^j*numerator d₁ d₂ d₃ a b c d=A+B+C+D := by
   simp only [numerator,A,B,C,D,wa,wb,wc,wd,det,grad,weighted,pow_succ,mul_pow]
   ring
 rw [he]
 have he' : (i+1:R)*(A+B+C+D)= -((i+1:R)*A-(i+1:R)*B)+((i+1:R)*C-(j+1:R)*A)-((j+1:R)*A-(i+1:R)*D) := by
   linear_combination 2*A*hz
 rw [he',map_sub,map_add,map_neg,hB,hC,hD,neg_zero,add_zero,sub_zero]
lemma graph_vanish (L : R →+ M) (h₁ : ∀ x, L (d₁ x)=0) (h₂ : ∀ x, L (d₂ x)=0) (h₃ : ∀ x, L (d₃ x)=0)
   (h₁₂ : ∀ x, d₁ (d₂ x)=d₂ (d₁ x)) (h₁₃ : ∀ x, d₁ (d₃ x)=d₃ (d₁ x)) (h₂₃ : ∀ x, d₂ (d₃ x)=d₃ (d₂ x))
   (a b c d : R) (k : ℕ) (hz : (k+2:R)=0) :
   L ((a*b+c*d)^k*numerator d₁ d₂ d₃ a b c d)=0 := by
 rw [add_pow,Finset.sum_mul,map_sum]
 apply Finset.sum_eq_zero
 intro i hi
 have hi' : i≤ k := by have := Finset.mem_range.mp hi; omega
 let j := k-i
 have eq : (i+1:R)+(j+1:R)=(k+2:R) := by
   have H : (i+1)+(j+1)=k+2 := by dsimp [j]; omega
   simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using congrArg (fun x : ℕ => (x:R)) H
 have hh := cofactor_scaling d₁ d₂ d₃ L h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ a b c d i j (eq.trans hz)
 let F := (a*b)^i*(c*d)^j*numerator d₁ d₂ d₃ a b c d
 have H := congrArg (fun x : ℕ => (x:R)) (Nat.add_one_mul_choose_eq k i)
 simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at H
 have hn : (k+1:R)= -1 := by linear_combination hz
 have hy : (-(k.choose i:R))*F = ((k+1).choose (i+1):R)*((i+1:R)*F) := by
   rw [hn] at H
   linear_combination F*H
 have h' := congrArg L hy
 rw [← nsmul_eq_mul, map_nsmul] at h'
 change _ = _ • L ((i+1:R)*F) at h'
 rw [hh,smul_zero,neg_mul,map_neg,neg_eq_zero] at h'
 convert h' using 1
 dsimp only [F,j]
 ring
end A329105.GraphMoment
end
section
namespace A329105.ToricGraphMoment
open AddMonoidAlgebra CartierResidue
noncomputable section
variable {R G : Type*} [CommRing R] [AddCommGroup G]
abbrev LA (R G : Type*) [Semiring R] [AddMonoid G] := AddMonoidAlgebra R G
def coefficient (e : G) : LA R G →+ R where
 toFun f := f.coeff e
 map_zero' := rfl
 map_add' _ _ := rfl
private def logAdd (w : G →+ ℤ) : LA R G →+ LA R G where
 toFun := logPolyOver w
 map_zero' := by ext e; simp
 map_add' := logPolyOver_add w
def logDer (w : G →+ ℤ) : Derivation ℤ (LA R G) (LA R G) where
 toFun := logAdd w
 map_add' := map_add (logAdd w)
 map_smul' a s := by
   change logAdd w (a • s)=a • logAdd w s
   exact map_zsmul (logAdd w) a s
 map_one_eq_zero' := by
   change logPolyOver w (single 0 1 : LA R G)=0
   rw [logPolyOver_single,map_zero,Int.cast_zero,zero_mul,single_zero]
 leibniz' x y := by
   change logPolyOver w (x*y)=x*logPolyOver w y+y*logPolyOver w x
   rw [logPolyOver_mul, mul_comm (logPolyOver w x) y,add_comm]
@[simp] lemma logDer_coeff (w : G →+ ℤ) (f : LA R G) (e : G) :
   (logDer w f).coeff e=(w e:R)*f.coeff e := rfl
lemma logDer_comm (w u : G →+ ℤ) (f : LA R G) : logDer w (logDer u f)=logDer u (logDer w f) := by
 ext e
 simp only [logDer_coeff]
 ring
lemma char_laurent (n : ℕ) (h : (n:R)=0) : (n:LA R G)=0 := by
 rw [← map_natCast (AddMonoidAlgebra.singleZeroRingHom : R →+* LA R G),h,map_zero]
lemma exact_vanish (w : G →+ ℤ) (F M : LA R G) (k : ℕ) (hz : (k+2:R)=0) :
   (F^k*(F*logDer w M-M*logDer w F)).coeff 0=0 := by
 have hz' : (k+2:LA R G)=0 := by
   simpa only [Nat.cast_add,Nat.cast_ofNat] using char_laurent (R:=R) (G:=G) (k+2) (by simpa only [Nat.cast_add,Nat.cast_ofNat] using hz)
 have he : (k+1:LA R G)= -1 := by linear_combination hz'
 have hp := (logDer w).leibniz_pow F (k+1)
 simp only [nsmul_eq_mul,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,he] at hp
 have hh : logDer w (F^(k+1)*M)=F^k*(F*logDer w M-M*logDer w F) := by
   rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,hp,pow_succ F k]
   ring
 rw [←hh,logDer_coeff,map_zero,Int.cast_zero,zero_mul]
abbrev XYZ := CartierResidue.XYZ
def xWeight : XYZ →+ ℤ where
 toFun := Prod.fst
 map_zero' := rfl
 map_add' _ _ := rfl
def yWeight : XYZ →+ ℤ where
 toFun e := e.2.1
 map_zero' := rfl
 map_add' _ _ := rfl
def zWeight : XYZ →+ ℤ where
 toFun e := e.2.2
 map_zero' := rfl
 map_add' _ _ := rfl
lemma graph_vanish (a b c d : LA R XYZ) (k : ℕ) (hz : (k+2:R)=0) :
   ((a*b+c*d)^k*GraphMoment.numerator (logDer xWeight) (logDer yWeight) (logDer zWeight) a b c d).coeff
     ((k+2:ℤ), (k+2:ℤ), (k+2:ℤ))=0 := by
 let e : XYZ := ((k+2:ℤ),(k+2:ℤ),(k+2:ℤ))
 let L : LA R XYZ →+ R := coefficient e
 have hL (w : XYZ →+ ℤ) (hw : w e=(k+2:ℤ)) (x : LA R XYZ) : L (logDer w x)=0 := by
   change (logDer w x).coeff e=0
   rw [logDer_coeff,hw,Int.cast_add,Int.cast_natCast,Int.cast_ofNat,hz,zero_mul]
 have h0 : (k+2:LA R XYZ)=0 := by
   simpa only [Nat.cast_add,Nat.cast_ofNat] using char_laurent (R:=R) (G:=XYZ) (k+2) (by simpa only [Nat.cast_add,Nat.cast_ofNat] using hz)
 exact GraphMoment.graph_vanish (logDer xWeight) (logDer yWeight) (logDer zWeight) L
   (hL xWeight rfl) (hL yWeight rfl) (hL zWeight rfl) (logDer_comm _ _) (logDer_comm _ _) (logDer_comm _ _) a b c d k h0
def inverseVolume : LA R XYZ := single (-1,-1,-1) 1
lemma graph_laurent_vanish (a b c d : LA R XYZ) (k : ℕ) (hz : (k+2:R)=0) :
   (((inverseVolume*(a*b+c*d))^k)*
     (inverseVolume^2*GraphMoment.numerator (logDer xWeight) (logDer yWeight) (logDer zWeight) a b c d)).coeff 0=0 := by
 have he : (inverseVolume*(a*b+c*d))^k*
     (inverseVolume^2*GraphMoment.numerator (logDer xWeight) (logDer yWeight) (logDer zWeight) a b c d) =
     inverseVolume^(k+2)*((a*b+c*d)^k*GraphMoment.numerator (logDer xWeight) (logDer yWeight) (logDer zWeight) a b c d) := by
   rw [mul_pow,pow_add]
   ring
 rw [he,inverseVolume,single_pow,one_pow,coeff_single_mul_apply,one_mul]
 convert graph_vanish a b c d k hz using 2
 ext <;> simp [Prod.smul_mk,Nat.cast_add]
end
end A329105.ToricGraphMoment
end
section
namespace A329105.ToricSymmetries
open AddMonoidAlgebra CartierResidue ToricGraphMoment
noncomputable section
variable {R G : Type*} [CommRing R] [AddCommGroup G]
private def exponentMap (α : G →+ G) (w : G →+ ℤ) (u : Rˣ) : Multiplicative G →* LA R G where
 toFun e := single (α e.toAdd) (↑(u^(w e.toAdd)))
 map_one' := by change single (α 0) (↑(u^(w 0)):R)=1; simp only [map_zero,zpow_zero,Units.val_one]; rfl
 map_mul' a b := by
   change single (α (a.toAdd+b.toAdd)) (↑(u^(w (a.toAdd+b.toAdd))):R) =
     single (α a.toAdd) (↑(u^(w a.toAdd)):R)*single (α b.toAdd) (↑(u^(w b.toAdd)):R)
   rw [single_mul_single,map_add,map_add,zpow_add,Units.val_mul]
def transform (α : G →+ G) (w : G →+ ℤ) (u : Rˣ) : LA R G →+* LA R G :=
 AddMonoidAlgebra.liftNCRingHom AddMonoidAlgebra.singleZeroRingHom (exponentMap α w u) (fun _ _ => Commute.all ..)
@[simp] lemma transform_single (α : G →+ G) (w : G →+ ℤ) (u : Rˣ) (e : G) (a : R) :
   transform α w u (single e a)=single (α e) (a*(↑(u^(w e)):R)) := by
 rw [transform,AddMonoidAlgebra.liftNCRingHom_single]
 change single 0 a*single (α e) (↑(u^(w e)):R)=_
 rw [single_mul_single,zero_add]
lemma ct_transform (α : G →+ G) (hα : Function.Injective α) (w : G →+ ℤ) (u : Rˣ) (a : LA R G) :
   (transform α w u a).coeff 0=a.coeff 0 := by
 induction a using induction_single_add with
 | hs e c =>
   rw [transform_single,coeff_single,coeff_single]
   by_cases hz : e=0
   · subst e; simp
   · have he : α e≠0 := by intro H; exact hz (hα (H.trans (map_zero α).symm))
     simp [Ne.symm hz,Ne.symm he]
 | ha a b ha hb => simp only [map_add,coeff_add,Finsupp.add_apply,ha,hb]
lemma ct_weighted (α : G →+ G) (hα : Function.Injective α) (w : G →+ ℤ) (u : Rˣ)
   (F b : LA R G) (hF : transform α w u F=F) (k : ℕ) :
   (F^k*transform α w u b).coeff 0=(F^k*b).coeff 0 := by
 have he := ct_transform α hα w u (F^k*b)
 simpa only [map_mul,map_pow,hF] using he
end
end A329105.ToricSymmetries
end
section
namespace A329105.FiniteMomentEvaluation
open Polynomial CuspSeries MomentPolynomials ToricGraphMoment
noncomputable section
variable {R : Type*} [CommRing R]
abbrev Torus (R : Type*) [CommRing R] := LA R XYZ
abbrev scalar (R : Type*) [CommRing R] : R →+* Torus R := AddMonoidAlgebra.singleZeroRingHom
abbrev coeffMap (R : Type*) [CommRing R] : Coeff →+* Torus R := AddMonoidAlgebra.mapRingHom _ (Int.castRingHom R)
def evaluate (t : R) : LP →+* Torus R := Polynomial.eval₂RingHom (coeffMap R) (scalar R t)
private lemma ctPoly_add (f g : LP) : ctPoly (f+g)=ctPoly f+ctPoly g := by
 ext n
 simp only [ctPoly_coeff,Polynomial.coeff_add,map_add]
private lemma ctPoly_mono (k : ℕ) (u : Coeff) : ctPoly (monomial k u) = monomial k (ctCoeff u) := by
 ext n
 simp only [ctPoly_coeff,coeff_monomial]
 split_ifs <;> simp
lemma coeff_scal_mul (a : R) (F : Torus R) (e : XYZ) : (scalar R a*F).coeff e=a*F.coeff e := by
 change (AddMonoidAlgebra.single (0:XYZ) a*F).coeff e=_
 rw [AddMonoidAlgebra.coeff_single_mul_apply]
 simp
lemma coeff_at (t : R) (f : LP) : (evaluate t f).coeff 0=(ctPoly f).eval₂ (Int.castRingHom R) t := by
 induction f using Polynomial.induction_on' with
 | add f g hf hg => simp only [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,ctPoly_add,eval₂_add,hf,hg]
 | monomial n a =>
   rw [evaluate,Polynomial.coe_eval₂RingHom,eval₂_monomial,←map_pow,mul_comm,coeff_scal_mul,
     ctPoly_mono,eval₂_monomial,AddMonoidAlgebra.coeff_mapRingHom]
   change t^n*(Int.castRingHom R (a.coeff 0))=(Int.castRingHom R (a.coeff 0))*t^n
   exact mul_comm _ _
lemma numerator_at (t : R) (m : ℕ) :
   (numerator m).eval₂ (Int.castRingHom R) t=((evaluate t negFamily)^(m-1)).coeff 0 := by
 rw [numerator,←coeff_at,map_pow]
lemma derivative_at (t : R) (k : ℕ) :
   (derivativeNumerator (k+2)).eval₂ (Int.castRingHom R) t =
     (scale.eval₂ (Int.castRingHom R) t)*((k+1:R)*
       ((evaluate t negFamily)^k*(evaluate t negFamily.derivative)).coeff 0)-
     (k+1:R)*((evaluate t negFamily)^(k+1)).coeff 0*(scale.derivative.eval₂ (Int.castRingHom R) t) := by
 have cdiff (a : LP) : (ctPoly a).derivative=ctPoly a.derivative := by
   ext n
   simp only [coeff_derivative,ctPoly_coeff]
   simpa only [nsmul_eq_mul,Nat.cast_succ,mul_comm] using (map_nsmul ctCoeff (n+1) (a.coeff (n+1))).symm
 have cd : (numerator (k+2)).derivative=ctPoly ((negFamily^(k+1)).derivative) := by
   rw [numerator,cdiff,show k+2-1=k+1 by omega]
 have hnum := (coeff_at t ((negFamily^(k+1)).derivative)).symm
 have hc : evaluate t (C ((k+1:ℕ):Coeff))=scalar R ((k+1:ℕ):R) := by simp only [map_natCast]
 conv_rhs at hnum =>
   rw [derivative_pow,map_mul,map_mul,hc,map_pow,Nat.add_sub_cancel,
     mul_assoc (scalar R ((k+1:ℕ):R)),coeff_scal_mul]
 rw [derivativeNumerator,eval₂_sub,eval₂_mul,eval₂_mul,eval₂_mul,eval₂_natCast,
   cd,hnum,numerator_at,show k+2-1=k+1 by omega]
 push_cast
 ring
end
end A329105.FiniteMomentEvaluation
end
section
namespace A329105.DiagonalLaurent
noncomputable section
end
end A329105.DiagonalLaurent
end
section
namespace A329105.FixedToricSymmetries
open ToricSymmetries FiniteMomentEvaluation ToricGraphMoment DiagonalLaurent
open AddMonoidAlgebra
noncomputable section
variable {R : Type*} [CommRing R]
def flip (l m n : Bool) : XYZ →+ XYZ where
 toFun e := (if l then -e.1 else e.1,if m then -e.2.1 else e.2.1,if n then -e.2.2 else e.2.2)
 map_zero' := by cases l <;> cases m <;> cases n <;> simp
 map_add' a b := by cases l <;> cases m <;> cases n <;> simp [Prod.ext_iff,add_comm]
def weight (m n : Bool) : XYZ →+ ℤ := (if m then yWeight else 0)+(if n then zWeight else 0)
def swap : XYZ →+ XYZ where
 toFun e := (e.1,e.2.2,e.2.1)
 map_zero' := rfl
 map_add' _ _ := rfl
private abbrev θ (u : Rˣ) (l m n : Bool) := transform (flip l m n) (weight m n) u
private abbrev τ (u : Rˣ) := transform swap 0 u
def project (u : Rˣ) (a : Torus R) : Torus R :=
 let b := (PFCertificate.signs.map fun (l,m,n) => θ u l m n a).sum
 b+τ u b
end
end A329105.FixedToricSymmetries
end
section
namespace A329105.GraphPolynomialData
noncomputable section
end
end A329105.GraphPolynomialData
end
section
namespace A329105.ConcreteGraphMoments
open BiquadraticCertificate BiquadraticCertificate.BiForm GraphPolynomialData
open ToricGraphMoment FiniteMomentEvaluation DiagonalLaurent AddMonoidAlgebra
open SparseLaurent (Exp)
noncomputable section
def exponent : Exp →+ XYZ where
 toFun e := (e.1,e.2.1,e.2.2.1)
 map_zero' := rfl
 map_add' _ _ := rfl
abbrev dropParam (R : Type*) [CommRing R] : LF R →+* Torus R := mapDomainRingHom R exponent
lemma drop_single {R : Type*} [CommRing R] (e : Exp) (c : R) :
   dropParam R (single e c)=single (exponent e) c := by
 change mapDomain exponent (single e c)=_
 rw [mapDomain_single]
variable {R : Type*} [CommRing R]
abbrev graphPart (r₃ r₅ : LF R) (h : BiForm) : Torus R := dropParam R (eval r₃ r₅ h)
end
end A329105.ConcreteGraphMoments
end
section
namespace A329105.CertificateTransfer
noncomputable section
end
end A329105.CertificateTransfer
end
section
namespace A329105.ProjectedCertificate
open BiquadraticCertificate BiquadraticCertificate.BiForm ConcreteGraphMoments
open ToricSymmetries
open FixedToricSymmetries (project swap weight)
open CartierResidue (induction_single_add)
open FiniteMomentEvaluation ToricGraphMoment AddMonoidAlgebra
open SparseLaurent (Exp)
noncomputable section
set_option maxHeartbeats 1200000 in
abbrev Form := PackedLaurent.Form
set_option maxHeartbeats 1200000 in
def extendExp (f : XYZ →+ XYZ) : Exp →+ Exp where
 toFun e := let xyz := f (exponent e); (xyz.1,xyz.2.1,xyz.2.2,e.2.2.2)
 map_zero' := by
   change ((f (exponent 0)).1,(f (exponent 0)).2.1,(f (exponent 0)).2.2,(0:ℤ))=0
   rw [map_zero,map_zero]
   rfl
 map_add' a b := by
   change ((f (exponent (a+b))).1, (f (exponent (a+b))).2.1, (f (exponent (a+b))).2.2, (a+b).2.2.2) = _
   rw [map_add,map_add]
   rfl
set_option maxHeartbeats 1200000 in
lemma drop_transform {R : Type*} [CommRing R] (α : XYZ →+ XYZ) (w : XYZ →+ ℤ) (u : Rˣ) (a : LF R) :
   dropParam R (transform (extendExp α) (w.comp exponent) u a) = transform α w u (dropParam R a) := by
 induction a using induction_single_add with
 | hs e c =>
   rw [transform_single,drop_single,drop_single,transform_single]
   rfl
 | ha a b ha hb => simp only [map_add,ha,hb]
set_option maxHeartbeats 1200000 in
lemma transform_scalar {R : Type*} [CommRing R] (α : Exp →+ Exp) (w : Exp →+ ℤ) (u : Rˣ) (s : R) :
   transform α w u ((singleZeroRingHom : R →+* LF R) s) = singleZeroRingHom s := by
 change transform α w u (single 0 s)=single 0 s
 rw [transform_single,map_zero,map_zero,zpow_zero,Units.val_one,mul_one]
set_option maxHeartbeats 1200000 in
abbrev Spec := (XYZ →+ XYZ) × (XYZ →+ ℤ)
set_option maxHeartbeats 1200000 in
def masks : List Spec := PFCertificate.signs.flatMap fun (l,m,n) =>
 [(FixedToricSymmetries.flip l m n,weight m n),(swap.comp (FixedToricSymmetries.flip l m n),weight m n)]
set_option maxHeartbeats 1200000 in
private lemma swap_transform {R : Type*} [CommRing R] (α : XYZ →+ XYZ) (w : XYZ →+ ℤ) (u : Rˣ) (a : Torus R) :
   transform (swap.comp α) w u a = transform swap 0 u (transform α w u a) := by
 induction a using induction_single_add with
 | hs e c => simp only [transform_single,AddMonoidHom.comp_apply,AddMonoidHom.zero_apply,zpow_zero,Units.val_one,mul_one]
 | ha a b ha hb => simp only [map_add,ha,hb]
set_option maxHeartbeats 1200000 in
lemma sum_masks {R : Type*} [CommRing R] (u : Rˣ) (a : Torus R) :
   (masks.map fun q => transform q.1 q.2 u a).sum = project u a := by
 unfold masks project
 generalize PFCertificate.signs = xs
 induction xs with
 | nil => simp
 | cons t xs ih =>
   obtain ⟨l,m,n⟩ := t
   simp only [List.flatMap_cons,List.map_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
     List.sum_append,add_zero,swap_transform,ih,map_add]
   abel
end
end A329105.ProjectedCertificate
end
section
namespace A329105.SparseCheck
open PackedLaurent (Form)
open PackedLaurent.Form (denotation)
open SparseLaurent AddMonoidAlgebra
noncomputable section
private lemma eval_shift (t : Term) (xs : Data) :
   eval (xs.map (mulTerm t))=single t.1 t.2*eval xs := by
 induction xs with
 | nil => simp
 | cons _ xs ih => simp [mulTerm,single_mul_single,mul_add,ih]
private def convolution (a b : Data) : Data :=
 a.foldr (fun t rest => merge (b.map (mulTerm t)) rest) []
private lemma eval_convolution (a b : Data) : eval (convolution a b)=eval a*eval b := by
 induction a with
 | nil => simp [convolution]
 | cons t ts ih =>
   change eval (merge (b.map (mulTerm t)) (convolution ts b))=_
   rw [eval_merge,eval_shift,eval_cons,ih,add_mul]
def collect : Form → Data
 | .atom e a => if a=0 then [] else [(e,a)]
 | .add a b => merge (collect a) (collect b)
 | .mul a b => convolution (collect a) (collect b)
@[simp] lemma eval_collect (f : Form) : eval (collect f)=denotation f := by
 induction f with
 | atom e a => by_cases h : a=0 <;> simp [collect,denotation,h]
 | add a b ha hb => rw [collect,eval_merge,ha,hb,denotation]
 | mul a b ha hb => rw [collect,eval_convolution,ha,hb,denotation]
def asForm (xs : Data) : Form := xs.foldr (fun t rest => .add (.atom t.1 t.2) rest) (.atom 0 0)
@[simp] lemma denote_asForm (xs : Data) : denotation (asForm xs)=eval xs := by
 induction xs with
 | nil => simp [asForm,denotation]
 | cons a xs ih =>
   change AddMonoidAlgebra.single a.1 a.2+denotation (asForm xs)=_
   rw [ih,eval_cons]
end
end A329105.SparseCheck
end
section
namespace A329073.Projection
open A329105
open ProjectedCertificate ToricSymmetries ConcreteGraphMoments
open AddMonoidAlgebra BiquadraticCertificate BiquadraticCertificate.BiForm
open FiniteMomentEvaluation
open SparseLaurent (Exp Term Data)
noncomputable section
abbrev bound : ℕ := 4
def shifted (q : Spec) (xs : Data) : Data :=
 xs.map fun (e,c) => (extendExp q.1 e, ((-1):ℤ)^((bound:ℤ)+q.2 (exponent e)).toNat*c)
def fits (q : Spec) (xs : Data) : Bool := xs.all fun t => decide (-(bound:ℤ)≤ q.2 (exponent t.1))
def fitsForm (f : Form) : Bool := masks.all fun q => fits q (SparseCheck.collect f)
def normalized (f : Form) : Form :=
 let a := SparseCheck.collect f
 SparseCheck.asForm (SparseLaurent.sum (masks.map fun q => shifted q a))
def projectTight (f : BiForm) : BiForm := mapForm normalized f
def fitsBi (f : BiForm) : Bool := fitsForm f.re.re && fitsForm f.re.im && fitsForm f.im.re && fitsForm f.im.im
variable {R : Type*} [CommRing R]
private abbrev castData (R : Type*) [CommRing R] (xs : Data) : LF R :=
 mapRingHom _ (Int.castRingHom R) (SparseLaurent.eval xs)
private lemma coeff_scale (u : Rˣ) (hu : (u:R)=(-1)) (k : ℤ) (hk : -(bound:ℤ)≤ k) :
   ((-1):R)^((bound:ℤ)+k).toNat=((-1):R)^bound*(↑(u^k):R) := by
 have he : (((bound:ℤ)+k).toNat:ℤ)=(bound:ℤ)+k := Int.toNat_of_nonneg (by omega)
 have huv (m : ℕ) : ((u^m:Rˣ):R)=((-1):R)^m := by
   change Units.coeHom R (u^m)=((-1):R)^m
   rw [map_pow]
   change (u:R)^m=(-1)^m
   rw [hu]
 calc
   _ = ↑(u^((bound:ℤ)+k).toNat) := (huv _).symm
   _ = _ := by rw [← zpow_natCast,he,zpow_add,Units.val_mul,zpow_natCast,huv]
private lemma shifted_correct (u : Rˣ) (hu : (u:R)=(-1)) (q : Spec) (xs : Data) (hf : fits q xs=true) :
   castData R (shifted q xs)=((-1):LF R)^bound*transform (extendExp q.1) (q.2.comp exponent) u (castData R xs) := by
 induction xs with
 | nil => simp [shifted,castData]
 | cons t xs ih =>
   obtain ⟨e,c⟩ := t
   have hb := List.all_eq_true.mp hf (e,c) (by simp)
   have hp : -(bound:ℤ)≤ q.2 (exponent e) := of_decide_eq_true hb
   have htail : fits q xs=true := by
     apply List.all_eq_true.mpr
     intro t ht
     exact List.all_eq_true.mp hf t (by simp [ht])
   change castData R ((extendExp q.1 e, ((-1):ℤ)^((bound:ℤ)+q.2 (exponent e)).toNat*c)::shifted q xs)=_
   simp only [castData,SparseLaurent.eval_cons,map_add,mapRingHom_single,transform_single,AddMonoidHom.comp_apply,
     Int.coe_castRingHom,Int.cast_mul,Int.cast_pow,mul_add]
   rw [show (mapRingHom _ (Int.castRingHom R)) (SparseLaurent.eval (shifted q xs))=_ from ih htail]
   have hn : (singleZeroRingHom : R →+* LF R) (-1)=(-1:LF R) := by rw [map_neg,map_one]
   rw [Int.cast_neg,Int.cast_one,←hn,←map_pow]
   change single (extendExp q.1 e) (((-1):R)^((bound:ℤ)+q.2 (exponent e)).toNat*(c:R))+_=
     single 0 (((-1):R)^bound)*single (extendExp q.1 e) ((c:R)*↑(u^(q.2 (exponent e))))+_
   rw [single_mul_single,zero_add,coeff_scale u hu _ hp]
   congr 2
   ring
private lemma transfer_one (u : Rˣ) (hu : (u:R)=(-1)) (f : Form) (hf : fitsForm f=true) :
   evalF (R:=R) (normalized f)=((-1):LF R)^bound*
     ((masks.map fun q => transform (extendExp q.1) (q.2.comp exponent) u (evalF f)).sum) := by
 let ds := SparseCheck.collect f
 let target (q : Spec) := transform (extendExp q.1) (q.2.comp exponent) u (evalF (R:=R) f)
 have he (q : Spec) (hq : q∈masks) : castData R (shifted q ds)=((-1):LF R)^bound*target q := by
   have h := shifted_correct u hu q ds (List.all_eq_true.mp hf q hq)
   simpa only [ds,castData,evalF,SparseCheck.eval_collect] using h
 let ρ : LF ℤ →+* LF R := mapRingHom _ (Int.castRingHom R)
 have hsum (xs : List (LF ℤ)) : ρ xs.sum=(xs.map ρ).sum := by
   induction xs with
   | nil => simp only [List.sum_nil,List.map_nil,map_zero]
   | cons h xs ih => rw [List.sum_cons,List.map_cons,List.sum_cons,map_add,ih]
 change ρ (PackedLaurent.Form.denotation (normalized f))=_
 simp only [normalized,SparseCheck.denote_asForm,SparseLaurent.eval_sum,hsum,List.map_map]
 change (masks.map (fun q => castData R (shifted q ds))).sum = ((-1):LF R)^bound*(masks.map target).sum
 rw [List.map_congr_left he]
 let K : LF R := ((-1):LF R)^bound
 change (masks.map fun q => K*target q).sum=K*(masks.map target).sum
 generalize masks = xs
 induction xs <;> simp [mul_add, *]
lemma projectTight_correct (u : Rˣ) (hu : (u:R)=(-1)) (x y : R) (f : BiForm) (hf : fitsBi f=true) :
   graphPart (singleZeroRingHom x) (singleZeroRingHom y) (projectTight f) =
     ((-1):Torus R)^bound * FixedToricSymmetries.project u (graphPart (singleZeroRingHom x) (singleZeroRingHom y) f) := by
 simp only [fitsBi,Bool.and_eq_true] at hf
 have h₀ := transfer_one u hu f.re.re hf.1.1.1
 have h₁ := transfer_one u hu f.re.im hf.1.1.2
 have h₂ := transfer_one u hu f.im.re hf.1.2
 have h₃ := transfer_one u hu f.im.im hf.2
 let s : R →+* LF R := singleZeroRingHom
 let ρ := dropParam R
 let T (q : Spec) := transform (extendExp q.1) (q.2.comp exponent) u
 let K : LF R := ((-1):LF R)^bound
 have hl (xs : List Spec) :
     K*(xs.map fun q => T q (evalF f.re.re)).sum+s x*(K*(xs.map fun q => T q (evalF f.re.im)).sum)+
     s y*(K*(xs.map fun q => T q (evalF f.im.re)).sum+s x*(K*(xs.map fun q => T q (evalF f.im.im)).sum)) =
     K*(xs.map fun q => T q (eval (s x) (s y) f)).sum := by
   induction xs with
   | nil => simp
   | cons q qs ih =>
     simp only [List.map_cons,List.sum_cons,eval,Pair.eval,map_add,map_mul,T,s,transform_scalar] at ih ⊢
     linear_combination ih
 have hs (xs : List (LF R)) : ρ xs.sum=(xs.map ρ).sum := by
   induction xs with
   | nil => simp only [List.sum_nil,List.map_nil,map_zero]
   | cons h xs ih => rw [List.sum_cons,List.map_cons,List.sum_cons,map_add,ih]
 change ρ (eval (s x) (s y) (projectTight f))=_
 simp only [projectTight,mapForm,eval,Pair.eval,h₀,h₁,h₂,h₃]
 rw [hl, map_mul,hs,List.map_map]
 have he (q : Spec) (_ : q∈masks) : ρ (T q (eval (s x) (s y) f))=
     transform q.1 q.2 u (ρ (eval (s x) (s y) f)) := drop_transform q.1 q.2 u _
 change ρ K*(masks.map (fun q => ρ (T q (eval (s x) (s y) f)))).sum=_
 rw [List.map_congr_left he,sum_masks]
 simp only [ρ,K,map_pow,map_neg,map_one]
 rfl
end
end A329073.Projection
end
section
namespace A329073.LaurentGraph
open A329105
open BiquadraticCertificate BiquadraticCertificate.BiForm ConcreteGraphMoments
open ToricGraphMoment FiniteMomentEvaluation AddMonoidAlgebra
open IntegralTransform (castForm)
open SparseLaurent (Exp)
open CartierResidue (induction_single_add logPolyOver_single logPolyOver_add)
open GraphData
noncomputable section
abbrev Form := PackedLaurent.Form
def inverseForm : BiForm := atom (-1,-1,-1,0) 1 0 0 0
def mul5 (a b : BiForm) : BiForm :=
 ⟨Pair.add (Pair.mul 3 a.re b.re) (Pair.smul 5 (Pair.mul 3 a.im b.im)),
   Pair.add (Pair.mul 3 a.re b.im) (Pair.mul 3 a.im b.re)⟩
variable {R : Type*} [CommRing R]
@[simp] lemma eval_mul5 (r₃ r₅ : LF R) (h₃ : r₃^2=3) (h₅ : r₅^2=5) (a b : BiForm) :
   eval r₃ r₅ (mul5 a b)=eval r₃ r₅ a*eval r₃ r₅ b := by
 have h3 : r₃^2=((3:ℤ):LF R) := by simpa only [Int.cast_ofNat] using h₃
 simp only [mul5,eval,Pair.eval_add,Pair.eval_smul,Pair.eval_mul r₃ 3 h3,Int.cast_ofNat]
 linear_combination -(Pair.eval r₃ a.im*Pair.eval r₃ b.im)*h₅
def mono (a b c n : ℤ) := atom (a,b,c,0) n 0 0 0
def XForm := sum [mono 1 0 0 1,mono 0 0 0 (-4),mono (-1) 0 0 1]
def BForm (y : Bool) := if y then sum [mono 0 1 0 1,mono 0 0 0 (-1),mono 0 (-1) 0 (-1)]
 else sum [mono 0 0 1 1,mono 0 0 0 (-1),mono 0 0 (-1) (-1)]
def FForm : BiForm := sub (mul5 (mul5 XForm (BForm true)) (BForm false)) (mono 0 0 0 50)
def dxForm (w : XYZ →+ ℤ) (e : XYZ) : BiForm :=
 let m := mono e.1 e.2.1 e.2.2 1
 let w' := w.comp exponent
 sub (mul5 FForm (logDiff w' m)) (mul5 m (logDiff w' FForm))
def volumeForm : BiForm := mono 1 1 1 1
def Sp (s t : ℤ) (h : BiForm) : BiForm :=
 ⟨⟨h.re.re,PackedLaurent.Form.scale s h.re.im⟩,
   Pair.smul t ⟨h.im.re,PackedLaurent.Form.scale s h.im.im⟩⟩
private abbrev Vec := BiForm×BiForm×BiForm
private def det (u v w : Vec) : BiForm :=
 add (sub (mul5 u.1 (sub (mul5 v.2.1 w.2.2) (mul5 v.2.2 w.2.1)))
   (mul5 u.2.1 (sub (mul5 v.1 w.2.2) (mul5 v.2.2 w.1))))
   (mul5 u.2.2 (sub (mul5 v.1 w.2.1) (mul5 v.2.1 w.1)))
private def grad (f : BiForm) : Vec :=
 (logDiff (xWeight.comp exponent) f,logDiff (yWeight.comp exponent) f,logDiff (zWeight.comp exponent) f)
def graphForm (s t : ℤ) : BiForm :=
 let a := Sp s t h0
 let c := Sp s t h1
 let e := Sp s t h2
 let f := Sp s t h3
 let ga := grad a
 let gc := grad c
 let ge := grad e
 let gf := grad f
 mul5 (mul5 inverseForm inverseForm)
   (sub (add (sub (mul5 a (det gc ge gf)) (mul5 c (det ga ge gf))) (mul5 e (det ga gc gf))) (mul5 f (det ga gc ge)))
private lemma log_single {G : Type*} [AddCommGroup G] (w : G →+ ℤ) (e : G) (a : R) :
   logDer w (single e a)=single e ((w e:R)*a) := logPolyOver_single w e a
private lemma cast_log (w : Exp →+ ℤ) (f : Form) :
   castForm R (PackedLaurent.Form.logDiff w f)=logDer w (castForm R f) := by
 induction f with
 | atom e a => simp only [PackedLaurent.Form.logDiff,IntegralTransform.cast_atom,Int.cast_mul,log_single]
 | add a b ha hb => simp only [PackedLaurent.Form.logDiff,IntegralTransform.cast_add,map_add,ha,hb]
 | mul a b ha hb =>
   simp only [PackedLaurent.Form.logDiff,IntegralTransform.cast_add,IntegralTransform.cast_mul,ha,hb,Derivation.leibniz,smul_eq_mul]
   ring
private lemma drop_log (w : XYZ →+ ℤ) (a : LF R) :
   dropParam R (logDer (w.comp exponent) a)=logDer w (dropParam R a) := by
 induction a using induction_single_add with
 | hs e c => rw [log_single,drop_single,drop_single,log_single]; rfl
 | ha a b ha hb => simp only [map_add,ha,hb]
abbrev value (x y : R) (a : BiForm) : Torus R := graphPart (singleZeroRingHom x) (singleZeroRingHom y) a
private lemma root_sq (x : R) (n : ℕ) (h : x^2=(n:R)) : ((singleZeroRingHom : R →+* LF R) x)^2=(n:LF R) := by
 rw [← map_pow,h,map_natCast]
variable (x y : R)
@[simp] lemma value_atom (e : Exp) (n : ℤ) : value x y (atom e n 0 0 0) = single (exponent e) (n:R) := by
 simp only [value,graphPart,eval,Pair.eval,atom,IntegralTransform.cast_atom,
   Int.cast_zero,single_zero,mul_zero,add_zero,drop_single]
@[simp] lemma value_add (a b : BiForm) : value x y (add a b)=value x y a+value x y b := by simp only [value,graphPart,eval_add,map_add]
@[simp] lemma value_sub (a b : BiForm) : value x y (sub a b)=value x y a-value x y b := by simp only [value,graphPart,eval_sub,map_sub]
@[simp] lemma value_mul5 (hx : x^2=3) (hy : y^2=5) (a b : BiForm) : value x y (mul5 a b)=value x y a*value x y b := by
 have h₃ : ((singleZeroRingHom : R →+* LF R) x)^2=3 := root_sq x 3 hx
 have h₅ : ((singleZeroRingHom : R →+* LF R) y)^2=5 := root_sq y 5 hy
 simp only [value,graphPart,eval_mul5 _ _ h₃ h₅,map_mul]
@[simp] lemma value_scale (n : ℤ) (a : BiForm) : value x y (scale n a)=(n:Torus R)*value x y a := by
 simp only [value,graphPart,eval_scale,map_mul,map_intCast]
@[simp] lemma value_sum (l : List BiForm) : value x y (sum l)=(l.map (value x y)).sum := by
 induction l with
 | nil => simp [sum,value,graphPart,eval_zero]
 | cons a l ih => change value x y (add a (sum l))=value x y a+(l.map (value x y)).sum; rw [value_add,ih]
@[simp] lemma value_log (w : XYZ →+ ℤ) (a : BiForm) :
   value x y (logDiff (w.comp exponent) a)=logDer w (value x y a) := by
 unfold value graphPart
 rw [← drop_log]
 have hs (r : R) : logDer (w.comp exponent) ((singleZeroRingHom : R →+* LF R) r)=0 := by
   change logDer (w.comp exponent) (single 0 r)=0
   rw [log_single,map_zero,Int.cast_zero,zero_mul,single_zero]
 apply congrArg (dropParam R)
 simp only [logDiff,mapForm,eval,Pair.eval,cast_log,map_add,
   Derivation.leibniz,smul_eq_mul,hs,mul_zero,add_zero]
private lemma vol_eval : value x y inverseForm=(inverseVolume:Torus R) := by
 rw [inverseForm,value_atom,Int.cast_one]
 rfl
def XPoly : Torus R := single (1,0,0) 1-4+single (-1,0,0) 1
def BPoly (y : Bool) : Torus R := if y then single (0,1,0) 1-1-single (0,-1,0) 1
 else single (0,0,1) 1-1-single (0,0,-1) 1
def FL : Torus R := XPoly*BPoly true*BPoly false-50
lemma mono_zero (n : ℤ) : (single (0:XYZ) (n:R):Torus R)=(n:Torus R) := by
 change scalar R (n:R)=(n:Torus R)
 exact map_intCast _ _
lemma mono_mul (e : XYZ) (n : ℤ) : (single e (n:R):Torus R)=(n:Torus R)*single e 1 := by
 rw [←map_intCast (scalar R) n]
 change single e (n:R)=single 0 (n:R)*single e 1
 rw [single_mul_single,zero_add,mul_one]
@[simp] lemma F_eval (hx : x^2=3) (hy : y^2=5) : value x y FForm=(FL:Torus R) := by
 simp only [FForm,XForm,BForm,FL,XPoly,BPoly,if_true,Bool.false_eq_true,if_false,value_sum,value_add,value_sub,
   value_mul5 x y hx hy,value_scale,mono,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
   add_zero,value_atom,exponent,AddMonoidHom.coe_mk,ZeroHom.coe_mk,mono_zero,Int.cast_one]
 rw [mono_mul (0,-1,0) (-1),mono_mul (0,0,-1) (-1)]
 rw [show (single (0,0,0) ((-4:ℤ):R):Torus R)=(-4:ℤ) from mono_zero (-4),
     show (single (0,0,0) ((-1:ℤ):R):Torus R)=(-1:ℤ) from mono_zero (-1),
     show (single (0,0,0) ((50:ℤ):R):Torus R)=(50:ℤ) from mono_zero 50]
 push_cast
 ring
def EForm (y : Bool) : BiForm := if y then add (mono 0 0 0 1) (mono 0 (-1) 0 1)
 else add (mono 0 0 0 1) (mono 0 0 (-1) 1)
def TForm : BiForm := add (add (mul5 (BForm true) (BForm false))
 (mul5 XForm (add (mul5 (EForm true) (BForm false)) (mul5 (BForm true) (EForm false))))) (mono 0 0 0 95)
def WForm : BiForm := add (scale 10 TForm) (scale 17 FForm)
@[simp] lemma value_mono (a b c n : ℤ) : value x y (mono a b c n)=single (a,b,c) (n:R) := by
 rw [mono,value_atom]; rfl
@[simp] lemma dx_eval (hx : x^2=3) (hy : y^2=5) (w : XYZ →+ ℤ) (e : XYZ) :
   value x y (dxForm w e)=FL*logDer w (single e 1)-single e 1*logDer w (FL:Torus R) := by
 rcases e with ⟨i,j,k⟩
 simp only [dxForm,value_sub,value_mul5 x y hx hy,value_log,F_eval x y hx hy,value_mono,Int.cast_one]
@[simp] lemma vol_pos_eval : value x y volumeForm=(single (1,1,1) 1:Torus R) := by
 rw [volumeForm,mono,value_atom,Int.cast_one]
 rfl
lemma inverse_pos : (inverseVolume:Torus R)*single (1,1,1) 1=1 := by
 rw [inverseVolume,single_mul_single,one_mul]
 change (single (0:XYZ) 1:Torus R)=1
 rfl
private def decomp : BiForm :=
 sub (add (mul5 h0 h1) (mul5 h2 h3)) (scale 4 (mul5 volumeForm FForm))
def check (h : BiForm) : Bool :=
 (SparseCheck.collect h.re.re).isEmpty && (SparseCheck.collect h.re.im).isEmpty &&
 (SparseCheck.collect h.im.re).isEmpty && (SparseCheck.collect h.im.im).isEmpty
private lemma checked_component (f : Form) (h : (SparseCheck.collect f).isEmpty=true) : evalF (R:=R) f=0 := by
 have hz : SparseCheck.collect f=[] := List.isEmpty_iff.mp h
 have h0 := SparseCheck.eval_collect f
 rw [hz,SparseLaurent.eval_nil] at h0
 simp [evalF,←h0]
lemma checked (h : BiForm) (hh : check h=true) : value x y h=0 := by
 simp only [check,Bool.and_eq_true] at hh
 simp only [value,graphPart,eval,Pair.eval,checked_component _ hh.1.1.1,checked_component _ hh.1.1.2,
   checked_component _ hh.1.2,checked_component _ hh.2,map_zero,add_zero,mul_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma decomp_checked : check decomp=true := by decide +kernel
lemma decomp_eval (hx : x^2=3) (hy : y^2=5) :
   value x y h0*value x y h1+value x y h2*value x y h3 = (4:Torus R)*(single (1,1,1) 1*FL) := by
 have hz := checked x y decomp decomp_checked
 simpa only [decomp,value_sub,value_add,value_mul5 x y hx hy,value_scale,vol_pos_eval,F_eval x y hx hy,
   Int.cast_ofNat,sub_eq_zero] using hz
private lemma eval_scaleF (s : ℤ) (f : Form) :
   evalF (R:=R) (PackedLaurent.Form.scale s f) = (s:LF R)*evalF f := by
 have he : (single (0:Exp) s : CartierResidue.Laurent Exp)=(s:CartierResidue.Laurent Exp) := rfl
 simp only [evalF,PackedLaurent.Form.scale,PackedLaurent.Form.constant,PackedLaurent.Form.denotation,map_mul,he,map_intCast]
lemma rootSp (s t : ℤ) (h : BiForm) :
   value x y (Sp s t h)=value ((s:R)*x) ((t:R)*y) h := by
 change dropParam R (eval (singleZeroRingHom x) (singleZeroRingHom y) (Sp s t h)) = _
 apply congrArg (dropParam R)
 simp only [value,graphPart,Sp,eval,Pair.eval,Pair.smul,eval_scaleF,map_mul,map_intCast]
 ring
@[simp] lemma graph_eval (hx : x^2=3) (hy : y^2=5) (s t : ℤ) :
   value x y (graphForm s t)=
     inverseVolume^2*GraphMoment.numerator (logDer xWeight) (logDer yWeight) (logDer zWeight)
       (value ((s:R)*x) ((t:R)*y) h0) (value ((s:R)*x) ((t:R)*y) h1)
       (value ((s:R)*x) ((t:R)*y) h2) (value ((s:R)*x) ((t:R)*y) h3) := by
 simp only [graphForm,det,grad,value_mul5 x y hx hy,value_add,value_sub,value_log,vol_eval,pow_two,rootSp,
   GraphMoment.numerator,GraphMoment.det,GraphMoment.grad]
 rfl
lemma graph_moment (hx : x^2=3) (hy : y^2=5) (s t : ℤ) (hs : s^2=1) (ht : t^2=1)
   (k : ℕ) (hz : (k+2:R)=0) (h4 : IsUnit (4:R)) : ((FL^k*value x y (graphForm s t)):Torus R).coeff 0=0 := by
 have ht' : ((t:R)*y)^2=5 := by rw [mul_pow,hy,←Int.cast_pow,ht,Int.cast_one,one_mul]
 have hs' : ((s:R)*x)^2=3 := by rw [mul_pow,hx,←Int.cast_pow,hs,Int.cast_one,one_mul]
 rw [graph_eval x y hx hy]
 let a := value ((s:R)*x) ((t:R)*y) h0
 let b := value ((s:R)*x) ((t:R)*y) h1
 let c := value ((s:R)*x) ((t:R)*y) h2
 let d := value ((s:R)*x) ((t:R)*y) h3
 have hd : a*b+c*d=(4:Torus R)*(single (1,1,1) 1*FL) := decomp_eval _ _ hs' ht'
 have he : inverseVolume*(a*b+c*d)=(4:Torus R)*FL := by
   rw [hd,mul_left_comm inverseVolume 4,←mul_assoc inverseVolume,inverse_pos,one_mul]
 have hm := graph_laurent_vanish a b c d k hz
 rw [he,mul_pow,mul_assoc (4^k:Torus R),←map_ofNat (scalar R) 4,←map_pow,coeff_scal_mul] at hm
 exact (h4.pow k).mul_left_cancel (hm.trans (mul_zero _).symm)
end
end A329073.LaurentGraph
end
section
namespace A329073.LaurentSymmetry
open A329105
open ToricSymmetries FiniteMomentEvaluation ToricGraphMoment AddMonoidAlgebra LaurentGraph
open FixedToricSymmetries (weight swap project)
noncomputable section
variable {R : Type*} [CommRing R]
private lemma flip_inj (l m n : Bool) : Function.Injective (FixedToricSymmetries.flip l m n) := by
 intro a b h
 cases l <;> cases m <;> cases n <;> simpa [FixedToricSymmetries.flip,Prod.ext_iff] using h
private lemma swap_inj : Function.Injective swap := by
 intro a b h
 have h₁ := congrArg Prod.fst h
 have h₂ := congrArg (fun e : XYZ => e.2.2) h
 have h₃ := congrArg (fun e : XYZ => e.2.1) h
 exact Prod.ext h₁ (Prod.ext h₂ h₃)
private abbrev θ (u : Rˣ) (l m n : Bool) := transform (FixedToricSymmetries.flip l m n) (weight m n) u
private abbrev τ (u : Rˣ) := transform swap 0 u
private lemma FL_flip (u : Rˣ) (hu : (u:R)=(-1)) (l m n : Bool) : θ u l m n (FL:Torus R)=FL := by
 have hi : (↑u⁻¹:R)= -1 := by
   have H : (u:R)*(↑u⁻¹:R)=1 := by rw [←Units.val_mul,mul_inv_cancel,Units.val_one]
   rw [hu] at H
   linear_combination -H
 cases l <;> cases m <;> cases n <;>
   simp [FL,XPoly,BPoly,FixedToricSymmetries.flip,weight,yWeight,zWeight,hu,hi,map_ofNat,single_neg] <;> ring
private lemma FL_swap (u : Rˣ) : τ u (FL:Torus R)=FL := by
 simp [FL,XPoly,BPoly,swap,map_ofNat]
 ring
lemma project_moment (u : Rˣ) (hu : (u:R)=(-1)) (a : Torus R) (k : ℕ) :
   ((FL^k*project u a):Torus R).coeff 0=16*((FL^k*a):Torus R).coeff 0 := by
 have ha (l m n : Bool) : ((FL^k*θ u l m n a):Torus R).coeff 0=((FL^k*a):Torus R).coeff 0 :=
   ct_weighted _ (flip_inj l m n) _ _ _ a (FL_flip u hu l m n) k
 have hs (b : Torus R) : ((FL^k*τ u b):Torus R).coeff 0=((FL^k*b):Torus R).coeff 0 :=
   ct_weighted _ swap_inj _ _ _ b (FL_swap u) k
 have hm (xs : List (Bool×Bool×Bool)) :
     ((FL^k*(xs.map fun (l,m,n) => θ u l m n a).sum):Torus R).coeff 0=xs.length*((FL^k*a):Torus R).coeff 0 := by
   induction xs with
   | nil => simp
   | cons h xs ih =>
     rcases h with ⟨l,m,n⟩
     simp only [List.map_cons,List.sum_cons,mul_add,coeff_add,Finsupp.add_apply,ha,ih,List.length_cons,Nat.cast_succ]
     ring
 simp only [project,mul_add,coeff_add,Finsupp.add_apply,hs,hm]
 rw [show PFCertificate.signs.length=8 by decide]
 push_cast
 ring
def moment (k : ℕ) : Torus R →ₗ[R] R where
 toFun a := ((FL^k*a):Torus R).coeff 0
 map_add' a b := by simp [mul_add,coeff_add,Finsupp.add_apply]
 map_smul' a b := by
   change ((FL^k*(a • b)):Torus R).coeff 0=a*((FL^k*b):Torus R).coeff 0
   rw [mul_smul_comm]
   rfl
lemma cube_moment (u : Rˣ) (hu : (u:R)=(-1)) (k : ℕ)
   (hr : ∀ x y z : ℤ, 0≤ x → x≤ 1 → 0≤ z → z≤ y → y≤ 1 →
     ((FL^k*single (x,y,z) 1):Torus R).coeff 0=0)
   (H : Torus R) (hH : ∀ e, H.coeff e≠0 →
     e.1.natAbs≤ 1 ∧ e.2.1.natAbs≤ 1 ∧ e.2.2.natAbs≤ 1) :
   ((FL^k*H):Torus R).coeff 0=0 := by
 have hm (e : XYZ) (he : H.coeff e≠0) : moment (R:=R) k (single e 1)=0 := by
   obtain ⟨hx,hy,hz⟩ := hH e he
   let l := decide (e.1<0)
   let m := decide (e.2.1<0)
   let n := decide (e.2.2<0)
   have ha (a : ℤ) : (if decide (a<0) then -a else a)=(a.natAbs:ℤ) := by
     by_cases h : a<0 <;> simp [h,abs_of_neg,abs_of_nonneg,show ¬ a<0 → 0≤ a by omega]
   have hf : FixedToricSymmetries.flip l m n e=((e.1.natAbs:ℤ),(e.2.1.natAbs:ℤ),(e.2.2.natAbs:ℤ)) := by
     simp only [l,m,n,FixedToricSymmetries.flip,AddMonoidHom.coe_mk,ZeroHom.coe_mk,ha]
   have hflip := ct_weighted _ (flip_inj l m n) _ u _ (single e (1:R)) (FL_flip u hu l m n) k
   rw [transform_single,hf,one_mul] at hflip
   change _ = moment (R:=R) k (single e 1) at hflip
   rw [← hflip]
   have hz' : ((FL^k*single ((e.1.natAbs:ℤ),(e.2.1.natAbs:ℤ),(e.2.2.natAbs:ℤ)) 1):Torus R).coeff 0=0 := by
     by_cases hb : e.2.2.natAbs≤ e.2.1.natAbs
     · exact hr _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
     · let a : Torus R := single ((e.1.natAbs:ℤ),(e.2.1.natAbs:ℤ),(e.2.2.natAbs:ℤ)) 1
       have hs := ct_weighted _ swap_inj _ u _ a (FL_swap u) k
       change ((FL^k*τ u a):Torus R).coeff 0=_ at hs
       rw [← hs]
       simpa [a,swap] using hr (↑e.1.natAbs) (↑e.2.2.natAbs) (↑e.2.1.natAbs)
         (by omega) (by omega) (by omega) (by omega) (by omega)
   have heq : (((FL^k)*single ((e.1.natAbs:ℤ),(e.2.1.natAbs:ℤ),(e.2.2.natAbs:ℤ)) (↑(u^(weight m n e)):R)):Torus R).coeff 0=0 := by
     have hs (a : R) (v : XYZ) : (single v a:Torus R)=scalar R a*single v 1 := by
       change single v a=single 0 a*single v 1
       rw [single_mul_single,zero_add,mul_one]
     rw [hs,mul_left_comm,coeff_scal_mul,hz',mul_zero]
   exact heq
 change moment k H=0
 rw [← sum_coeff_single H,Finsupp.sum,map_sum]
 refine Finset.sum_eq_zero (fun e he => ?_)
 have he' := hm e (Finsupp.mem_support_iff.mp he)
 change ((FL^k*single e (H.coeff e)):Torus R).coeff 0=0
 have hs : (single e (H.coeff e):Torus R)=scalar R (H.coeff e)*single e 1 := by
   change single e (H.coeff e)=single 0 (H.coeff e)*single e 1
   rw [single_mul_single,zero_add,mul_one]
 rw [hs,mul_left_comm,coeff_scal_mul]
 change moment (R:=R) k (single e 1)=0 at he'
 change H.coeff e * moment k (single e 1)=0
 rw [he',mul_zero]
end
end A329073.LaurentSymmetry
end
section
namespace A329073.ProjectedGraphData
open A329105.BiquadraticCertificate A329105.BiquadraticCertificate.BiForm
def rawGraph : BiForm := sum [
 atom (-1,-1,-1,0) (-2640) 80 (-432) (-336),
 atom (-1,-1,0,0) (-240) 1680 592 496,
 atom (-1,-1,1,0) 6240 1520 1856 1168,
 atom (-1,-1,2,0) (-2800) (-1600) (-1424) (-832),
 atom (-1,0,-1,0) (-6360) 120 (-3752) 360,
 atom (-1,0,0,0) (-48320) 11680 (-19248) 3440,
 atom (-1,0,1,0) 54600 23240 26536 9800,
 atom (-1,0,2,0) (-6640) (-3360) (-2864) (-1440),
 atom (-1,1,-1,0) (-160) (-1920) 112 (-688),
 atom (-1,1,0,0) (-26960) (-17600) (-13392) (-7072),
 atom (-1,1,1,0) 33560 22040 14664 9384,
 atom (-1,1,2,0) 200 (-120) 344 24,
 atom (-1,2,-1,0) 2280 1320 1160 584,
 atom (-1,2,0,0) (-880) (-560) (-80) (-144),
 atom (-1,2,1,0) (-5240) (-3000) (-2280) (-1192),
 atom (-1,2,2,0) 2960 1680 1200 688,
 atom (0,-1,-1,0) (-2400) 480 (-2688) 1664,
 atom (0,-1,0,0) (-38720) 20480 (-37472) 21056,
 atom (0,-1,1,0) 14080 (-2880) 6304 (-2272),
 atom (0,-1,2,0) 320 800 384 608,
 atom (0,0,-1,0) 6240 (-4160) 1856 (-640),
 atom (0,0,0,0) 4960 (-3680) 6144 (-3840),
 atom (0,0,1,0) (-9120) 3840 (-10688) 1920,
 atom (0,0,2,0) 5280 1920 1952 640,
 atom (0,1,-1,0) 560 400 (-368) 112,
 atom (0,1,0,0) 2480 1840 2928 2128,
 atom (0,1,1,0) (-7040) (-7360) 544 (-416),
 atom (0,1,2,0) (-320) 160 (-256) 224,
 atom (0,2,-1,0) (-1280) (-800) (-704) (-416),
 atom (0,2,0,0) 960 800 64 96,
 atom (0,2,1,0) 2720 1600 992 448,
 atom (0,2,2,0) (-1440) (-800) (-608) (-352),
 atom (1,-1,-1,0) 720 (-400) 720 (-400),
 atom (1,-1,0,0) 880 (-400) 240 (-400),
 atom (1,-1,1,0) (-1760) 400 (-800) 400,
 atom (1,-1,2,0) 240 0 80 0,
 atom (1,0,-1,0) (-1560) 920 (-1448) 872,
 atom (1,0,0,0) 5600 (-2880) (-1232) 848,
 atom (1,0,1,0) 1320 (-920) 1544 (-1016),
 atom (1,0,2,0) (-560) 0 (-176) 64,
 atom (1,1,-1,0) 320 (-160) 112 (-48),
 atom (1,1,0,0) (-80) 0 (-272) 128,
 atom (1,1,1,0) 280 120 (-216) 104,
 atom (1,1,2,0) 200 40 24 (-136),
 atom (1,2,-1,0) 40 40 8 8,
 atom (1,2,0,0) (-80) (-80) (-48) (-48),
 atom (1,2,1,0) 40 40 56 56,
 atom (1,2,2,0) (-80) (-80) 16 16
]
def projectedGraph : BiForm := sum [
 atom (-1,-2,-2,0) 5760 3200 2432 1408,
 atom (-1,-2,-1,0) 4560 2800 1680 1008,
 atom (-1,-2,0,0) (-16320) (-8000) (-6336) (-3136),
 atom (-1,-2,1,0) (-4560) (-2800) (-1680) (-1008),
 atom (-1,-2,2,0) 5760 3200 2432 1408,
 atom (-1,-1,-2,0) 4560 2800 1680 1008,
 atom (-1,-1,-1,0) 54560 44000 26912 15840,
 atom (-1,-1,0,0) (-72320) (-4800) (-37568) (-1024),
 atom (-1,-1,1,0) (-54560) (-44000) (-26912) (-15840),
 atom (-1,-1,2,0) 4560 2800 1680 1008,
 atom (-1,0,-2,0) (-16320) (-8000) (-6336) (-3136),
 atom (-1,0,-1,0) (-72320) (-4800) (-37568) (-1024),
 atom (-1,0,0,0) (-341760) 70400 (-163840) 34304,
 atom (-1,0,1,0) 72320 4800 37568 1024,
 atom (-1,0,2,0) (-16320) (-8000) (-6336) (-3136),
 atom (-1,1,-2,0) (-4560) (-2800) (-1680) (-1008),
 atom (-1,1,-1,0) (-54560) (-44000) (-26912) (-15840),
 atom (-1,1,0,0) 72320 4800 37568 1024,
 atom (-1,1,1,0) 54560 44000 26912 15840,
 atom (-1,1,2,0) (-4560) (-2800) (-1680) (-1008),
 atom (-1,2,-2,0) 5760 3200 2432 1408,
 atom (-1,2,-1,0) 4560 2800 1680 1008,
 atom (-1,2,0,0) (-16320) (-8000) (-6336) (-3136),
 atom (-1,2,1,0) (-4560) (-2800) (-1680) (-1008),
 atom (-1,2,2,0) 5760 3200 2432 1408,
 atom (0,-2,-2,0) (-5760) (-3200) (-2432) (-1408),
 atom (0,-2,-1,0) (-6720) (-3520) (-2112) (-960),
 atom (0,-2,0,0) 24960 10880 8064 2944,
 atom (0,-2,1,0) 6720 3520 2112 960,
 atom (0,-2,2,0) (-5760) (-3200) (-2432) (-1408),
 atom (0,-1,-2,0) (-6720) (-3520) (-2112) (-960),
 atom (0,-1,-1,0) (-96320) (-17600) (-32320) 13632,
 atom (0,-1,0,0) (-103360) 42560 (-111424) 65472,
 atom (0,-1,1,0) 96320 17600 32320 (-13632),
 atom (0,-1,2,0) (-6720) (-3520) (-2112) (-960),
 atom (0,0,-2,0) 24960 10880 8064 2944,
 atom (0,0,-1,0) (-103360) 42560 (-111424) 65472,
 atom (0,0,0,0) 79360 (-58880) 98304 (-61440),
 atom (0,0,1,0) 103360 (-42560) 111424 (-65472),
 atom (0,0,2,0) 24960 10880 8064 2944,
 atom (0,1,-2,0) 6720 3520 2112 960,
 atom (0,1,-1,0) 96320 17600 32320 (-13632),
 atom (0,1,0,0) 103360 (-42560) 111424 (-65472),
 atom (0,1,1,0) (-96320) (-17600) (-32320) 13632,
 atom (0,1,2,0) 6720 3520 2112 960,
 atom (0,2,-2,0) (-5760) (-3200) (-2432) (-1408),
 atom (0,2,-1,0) (-6720) (-3520) (-2112) (-960),
 atom (0,2,0,0) 24960 10880 8064 2944,
 atom (0,2,1,0) 6720 3520 2112 960,
 atom (0,2,2,0) (-5760) (-3200) (-2432) (-1408),
 atom (1,-2,-2,0) 5760 3200 2432 1408,
 atom (1,-2,-1,0) 4560 2800 1680 1008,
 atom (1,-2,0,0) (-16320) (-8000) (-6336) (-3136),
 atom (1,-2,1,0) (-4560) (-2800) (-1680) (-1008),
 atom (1,-2,2,0) 5760 3200 2432 1408,
 atom (1,-1,-2,0) 4560 2800 1680 1008,
 atom (1,-1,-1,0) 54560 44000 26912 15840,
 atom (1,-1,0,0) (-72320) (-4800) (-37568) (-1024),
 atom (1,-1,1,0) (-54560) (-44000) (-26912) (-15840),
 atom (1,-1,2,0) 4560 2800 1680 1008,
 atom (1,0,-2,0) (-16320) (-8000) (-6336) (-3136),
 atom (1,0,-1,0) (-72320) (-4800) (-37568) (-1024),
 atom (1,0,0,0) (-341760) 70400 (-163840) 34304,
 atom (1,0,1,0) 72320 4800 37568 1024,
 atom (1,0,2,0) (-16320) (-8000) (-6336) (-3136),
 atom (1,1,-2,0) (-4560) (-2800) (-1680) (-1008),
 atom (1,1,-1,0) (-54560) (-44000) (-26912) (-15840),
 atom (1,1,0,0) 72320 4800 37568 1024,
 atom (1,1,1,0) 54560 44000 26912 15840,
 atom (1,1,2,0) (-4560) (-2800) (-1680) (-1008),
 atom (1,2,-2,0) 5760 3200 2432 1408,
 atom (1,2,-1,0) 4560 2800 1680 1008,
 atom (1,2,0,0) (-16320) (-8000) (-6336) (-3136),
 atom (1,2,1,0) (-4560) (-2800) (-1680) (-1008),
 atom (1,2,2,0) 5760 3200 2432 1408
]
end A329073.ProjectedGraphData
end
section
namespace A329073.RowCertificate
open A329105
open BiquadraticCertificate BiquadraticCertificate.BiForm
open ToricGraphMoment FiniteMomentEvaluation AddMonoidAlgebra LaurentGraph LaurentSymmetry
open Projection
open ProjectedGraphData (projectedGraph rawGraph)
open ConcreteGraphMoments (graphPart dropParam drop_single)
noncomputable section
inductive Axis where | x | y | z
def Axis.weight : Axis → XYZ →+ ℤ
 | .x => xWeight
 | .y => yWeight
 | .z => zWeight
def part (f : PackedLaurent.Form) : BiForm := ⟨⟨f,PackedLaurent.Form.constant 0⟩,Pair.zero⟩
def col0 : BiForm := part projectedGraph.re.re
def col1 : BiForm := part projectedGraph.re.im
def col2 : BiForm := part projectedGraph.im.re
def col3 : BiForm := part projectedGraph.im.im
structure Row where
 target : BiForm
 multiplier : ℤ
 exacts : List (ℤ × XYZ × Axis)
 g0 : ℤ
 g1 : ℤ
 g2 : ℤ
 g3 : ℤ
 f : ℤ
 w : ℤ
def exactTerm (q : ℤ × XYZ × Axis) := scale q.1 (projectTight (dxForm q.2.2.weight q.2.1))
def graphTerms (r : Row) : BiForm := sum [scale r.g0 col0,scale r.g1 col1,scale r.g2 col2,scale r.g3 col3]
def residual (r : Row) : BiForm := sub (scale r.multiplier (projectTight r.target))
 (add (sum (r.exacts.map exactTerm))
   (add (graphTerms r) (add (scale r.f (projectTight FForm)) (scale r.w (projectTight WForm)))))
def valid (r : Row) : Bool := fitsBi r.target &&
 (r.exacts.all (fun (_,e,a) => fitsBi (dxForm a.weight e))) && check (residual r)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma fits_graph : fitsBi rawGraph=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma checked_graph : check (sub (projectTight rawGraph) projectedGraph)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma checked_raw : check (sub (graphForm 1 1) rawGraph)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma fits_F : fitsBi FForm=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma fits_W : fitsBi WForm=true := by decide +kernel
variable {R : Type*} [CommRing R]
abbrev rat (R : Type*) [CommRing R] (f : PackedLaurent.Form) : Torus R := dropParam R (evalF f)
lemma of_mul_ct (k : ℕ) (s : R) (a : Torus R) : moment k (scalar R s*a)=s*moment k a := by
 change ((FL^k*(scalar R s*a)):Torus R).coeff 0=s*((FL^k*a):Torus R).coeff 0
 rw [mul_left_comm,coeff_scal_mul]
lemma of_int_mul_ct (k : ℕ) (s : ℤ) (a : Torus R) : moment k ((s:Torus R)*a)=(s:R)*moment k a := by
 rw [←map_intCast (scalar R) s,of_mul_ct]
lemma project_ct (u : Rˣ) (hu : (u:R)=(-1)) (x y : R) (a : BiForm) (hf : fitsBi a=true) (k : ℕ) :
   moment k (value x y (projectTight a))=16*moment k (value x y a) := by
 have hp : value x y (projectTight a)=(-1:Torus R)^bound*FixedToricSymmetries.project u (value x y a) :=
   projectTight_correct u hu x y a hf
 have hb : (-1:Torus R)^bound=1 := by change (-1:Torus R)^4=1; ring
 rw [hp,hb,one_mul]
 exact project_moment u hu _ k
private lemma evalF_zero : evalF (R:=R) (PackedLaurent.Form.constant 0)=0 := by
 simp only [evalF,PackedLaurent.Form.constant,PackedLaurent.Form.denotation,single_zero,map_zero]
@[simp] lemma value_part (x y : R) (f : PackedLaurent.Form) : value x y (part f)=rat R f := by
 simp only [value,graphPart,part,eval,Pair.eval,Pair.zero,evalF_zero,mul_zero,add_zero]
private lemma drop_scalar (r : R) : dropParam R ((singleZeroRingHom : R →+* LF R) r)=scalar R r := by
 change dropParam R (single 0 r)=single 0 r
 rw [drop_single]
 rfl
lemma value_split (x y : R) (G : BiForm) :
   value x y G=rat R G.re.re+scalar R x*rat R G.re.im+scalar R y*(rat R G.im.re+scalar R x*rat R G.im.im) := by
 change dropParam R (evalF G.re.re+singleZeroRingHom x*evalF G.re.im+
   singleZeroRingHom y*(evalF G.im.re+singleZeroRingHom x*evalF G.im.im))=_
 simp only [map_add,map_mul,drop_scalar]
private lemma zero_exacts (u : Rˣ) (hu : (u:R)=(-1)) (x y : R) (hx : x^2=3) (hy : y^2=5)
   (k : ℕ) (hz : (k+2:R)=0) (xs : List (ℤ × XYZ × Axis))
   (hxs : (xs.all fun (_,e,a) => fitsBi (dxForm a.weight e))=true) :
   moment k (value x y (sum (xs.map exactTerm)))=0 := by
 induction xs with
 | nil => simp [sum,value,graphPart,eval_zero]
 | cons q qs ih =>
   rcases q with ⟨a,e,w⟩
   simp only [List.all_cons,Bool.and_eq_true] at hxs
   have H := exact_vanish (R:=R) w.weight FL (single e 1) k hz
   change moment k _=0 at H
   change moment k (value x y (add (exactTerm (a,e,w)) (sum (qs.map exactTerm))))=0
   rw [value_add,map_add,ih hxs.2,add_zero,exactTerm,value_scale,of_int_mul_ct,project_ct u hu _ _ _ hxs.1,
     dx_eval x y hx hy,H,mul_zero,mul_zero]
lemma projected_moment (u : Rˣ) (hu : (u:R)=(-1)) (x y : R) (hx : x^2=3) (hy : y^2=5)
   (k : ℕ) (hz : (k+2:R)=0) (h4 : IsUnit (4:R)) : moment k (value x y projectedGraph)=0 := by
 have H := graph_moment x y hx hy 1 1 (by decide) (by decide) k hz h4
 change moment k (value x y (graphForm 1 1))=0 at H
 have hraw := checked x y _ checked_raw
 rw [value_sub,sub_eq_zero] at hraw
 have hg := checked x y _ checked_graph
 rw [value_sub,sub_eq_zero] at hg
 rw [←hg,project_ct u hu _ _ _ fits_graph,←hraw,H,mul_zero]
lemma column_combination (u : Rˣ) (hu : (u:R)=(-1)) (x y : R) (hx : x^2=3) (hy : y^2=5)
   (k : ℕ) (hz : (k+2:R)=0) (h4 : IsUnit (4:R)) :
   moment k (rat R projectedGraph.re.re)+x*moment k (rat R projectedGraph.re.im)+
     y*(moment k (rat R projectedGraph.im.re)+x*moment k (rat R projectedGraph.im.im))=0 := by
 have H := projected_moment u hu x y hx hy k hz h4
 rw [value_split] at H
 simpa only [map_add,of_mul_ct] using H
def ColumnsVanish (R : Type*) [CommRing R] (k : ℕ) : Prop :=
 moment k (rat R projectedGraph.re.re)=0 ∧ moment k (rat R projectedGraph.re.im)=0 ∧
   moment k (rat R projectedGraph.im.re)=0 ∧ moment k (rat R projectedGraph.im.im)=0
private lemma zero_graphs (x y : R) (k : ℕ) (hc : ColumnsVanish R k) (r : Row) :
   moment k (value x y (graphTerms r))=0 := by
 obtain ⟨h0,h1,h2,h3⟩ := hc
 simp only [graphTerms,value_sum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,value_scale,map_add,
   of_int_mul_ct,col0,col1,col2,col3,value_part,h0,h1,h2,h3,mul_zero,add_zero]
lemma row_identity (u : Rˣ) (hu : (u:R)=(-1)) (x y : R) (hx : x^2=3) (hy : y^2=5)
   (k : ℕ) (hz : (k+2:R)=0) (hc : ColumnsVanish R k) (r : Row) (hr : valid r=true) :
   16*((r.multiplier:R)*moment k (value x y r.target)) =
     16*((r.f:R)*moment k FL+(r.w:R)*moment k (value x y WForm)) := by
 simp only [valid,Bool.and_eq_true] at hr
 have ht := checked x y _ hr.2
 rw [residual,value_sub,sub_eq_zero] at ht
 have hv := congrArg (moment (R:=R) k) ht
 simp only [value_scale,value_add,map_add,of_int_mul_ct] at hv
 rw [zero_exacts u hu x y hx hy k hz _ hr.1.2,zero_graphs x y k hc,
     project_ct u hu _ _ _ fits_F,F_eval x y hx hy,
     project_ct u hu _ _ _ fits_W,
     project_ct u hu _ _ _ hr.1.1] at hv
 linear_combination hv
end
end A329073.RowCertificate
end
section
namespace A329073.Rows
open A329105 A329073.LaurentGraph A329073.RowCertificate
def cube000 : Row := ⟨mono 0 0 0 1,240000,[((-6320),(-1,-1,-1),.x), (1840,(-1,-1,0),.x), (4640,(-1,0,0),.x), (2760,(0,-1,-1),.y), (3640,(0,-1,0),.y)],6,5,0,0,(-3240),440⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma cube000_valid : valid cube000 = true := by decide +kernel
def cube010 : Row := ⟨mono 0 1 0 1,80000,[((-2720),(-1,-1,-1),.x), (640,(-1,-1,0),.x), (440,(-1,0,0),.x), (960,(0,-1,-1),.y), ((-2160),(0,-1,0),.y)],1,5,0,0,(-40),(-160)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma cube010_valid : valid cube010 = true := by decide +kernel
def cube011 : Row := ⟨mono 0 1 1 1,80000,[(2640,(-1,-1,-1),.x), ((-1680),(-1,-1,0),.x), ((-11280),(-1,0,0),.x), ((-2520),(0,-1,-1),.y), ((-15880),(0,-1,0),.y)],(-12),15,0,0,(-520),(-280)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma cube011_valid : valid cube011 = true := by decide +kernel
def cube100 : Row := ⟨mono 1 0 0 1,240000,[(5680,(-1,-1,-1),.x), ((-560),(-1,-1,0),.x), (11840,(-1,0,0),.x), ((-840),(0,-1,-1),.y), (12040,(0,-1,0),.y)],6,(-25),0,0,(-2040),(-760)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma cube100_valid : valid cube100 = true := by decide +kernel
def cube110 : Row := ⟨mono 1 1 0 1,80000,[(16480,(-1,-1,-1),.x), ((-4160),(-1,-1,0),.x), ((-4760),(-1,0,0),.x), ((-6240),(0,-1,-1),.y), ((-3760),(0,-1,0),.y)],(-9),(-25),0,0,(-440),(-160)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma cube110_valid : valid cube110 = true := by decide +kernel
def cube111 : Row := ⟨mono 1 1 1 1,240000,[(37520,(-1,-1,-1),.x), ((-13840),(-1,-1,0),.x), ((-56240),(-1,0,0),.x), ((-20760),(0,-1,-1),.y), ((-72040),(0,-1,0),.y)],(-66),25,0,0,4440,1960⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma cube111_valid : valid cube111 = true := by decide +kernel
end A329073.Rows
end
section
namespace A329073.Certificate
open A329105
open BiquadraticCertificate BiquadraticCertificate.BiForm
open LaurentGraph LaurentSymmetry RowCertificate Rows FiniteMomentEvaluation
open Polynomial ToricGraphMoment AddMonoidAlgebra
open ProjectedGraphData (projectedGraph)
open ConcreteGraphMoments (dropParam drop_single)
open CartierResidue (induction_single_add)
noncomputable section
section Polys
variable {R : Type*} [CommRing R]
abbrev yv : XYZ := (0,1,0)
abbrev zv : XYZ := (0,0,1)
def E (v : XYZ) : Torus R := 1+single (-v) 1
def TP : Torus R := BPoly true*BPoly false+XPoly*(E yv*BPoly false+BPoly true*E zv)+95
def WP : Torus R := 10*TP+17*FL
def UP : Torus R := 27*FL+2000
lemma map_FL {S : Type*} [CommRing S] (f : R →+* S) : mapRingHom _ f (FL:Torus R)=(FL:Torus S) := by
 simp only [FL,XPoly,BPoly,if_true,Bool.false_eq_true,if_false,map_sub,map_neg,map_mul,map_add,map_ofNat,
   mapRingHom_single,map_one]
lemma map_WP {S : Type*} [CommRing S] (f : R →+* S) : mapRingHom _ f (WP:Torus R)=(WP:Torus S) := by
 simp only [WP,TP,FL,XPoly,BPoly,if_true,Bool.false_eq_true,if_false,E,map_add,map_mul,map_sub,map_neg,map_ofNat,
   mapRingHom_single,map_one]
lemma W_value (x y : R) (hx : x^2=3) (hy : y^2=5) : value x y WForm=WP := by
 rw [WForm,LaurentGraph.value_add,LaurentGraph.value_scale,LaurentGraph.value_scale,LaurentGraph.F_eval x y hx hy,TForm]
 simp only [WP,TP,EForm,E,XForm,XPoly,BForm,BPoly,if_true,Bool.false_eq_true,if_false,
   LaurentGraph.value_sum,LaurentGraph.value_add,LaurentGraph.value_sub,LaurentGraph.value_mul5 x y hx hy,
   List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,value_mono,Int.cast_one]
 rw [mono_mul (0,-1,0) (-1),mono_mul (0,0,-1) (-1)]
 have he (n : ℤ) : (single (0,0,0) (n:R):Torus R)=(n:Torus R) := mono_zero n
 rw [he (-4),he (-1),he 95]
 have h1 : (single (0,0,0) (1:R):Torus R)=1 := rfl
 have hY : (-yv) = ((0,-1,0):XYZ) := rfl
 have hZ : (-zv) = ((0,0,-1):XYZ) := rfl
 rw [h1,hY,hZ]
 push_cast
 ring
end Polys
section Maps
variable {A B : Type*} [CommRing A] [CommRing B]
lemma map_ct (i : A →+* B) (k : ℕ) (a : Torus A) : i (moment k a)=moment k (mapRingHom _ i a) := by
 change i (((FL^k*a):Torus A).coeff 0)=((FL^k*mapRingHom _ i a):Torus B).coeff 0
 rw [←AddMonoidAlgebra.coeff_mapRingHom,map_mul,map_pow,map_FL]
lemma map_rat (i : A →+* B) (f : PackedLaurent.Form) : mapRingHom _ i (rat A f)=rat B f := by
 unfold rat evalF
 generalize PackedLaurent.Form.denotation f = a
 induction a using induction_single_add with
 | hs e c => simp only [mapRingHom_single,drop_single,Int.coe_castRingHom,map_intCast]
 | ha a b ha hb => simp only [map_add,ha,hb]
end Maps
private def q (R : Type*) [CommRing R] (n : ℕ) : R[X] := X^2-C (n:R)
private lemma q_deg (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) : (q R n).degree=2 := by
 unfold q
 have h : (C (n:R)).degree < (X^2:R[X]).degree := degree_C_le.trans_lt (by rw [degree_X_pow]; decide)
 rw [degree_sub_eq_left_of_degree_lt h,degree_X_pow]
 rfl
private lemma q_monic (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) : (q R n).Monic := by
 unfold q
 have h : (C (n:R)).degree < (X^2:R[X]).degree := degree_C_le.trans_lt (by rw [degree_X_pow]; decide)
 exact (monic_X_pow 2).sub_of_left h
private lemma q_root (R : Type*) [CommRing R] (n : ℕ) :
   (AdjoinRoot.root (q R n))^2=(n:AdjoinRoot (q R n)) := by
 have h := AdjoinRoot.eval₂_root (q R n)
 change (X^2-C (n:R)).eval₂ (AdjoinRoot.of (q R n)) (AdjoinRoot.root (q R n))=0 at h
 rwa [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,map_natCast,sub_eq_zero] at h
private lemma q_indep (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) (a b : R)
   (h : AdjoinRoot.of (q R n) a+AdjoinRoot.of (q R n) b*AdjoinRoot.root (q R n)=0) : a=0 ∧ b=0 := by
 have hm : AdjoinRoot.mk (q R n) (C a+C b*X)=0 := by
   rw [map_add,map_mul,AdjoinRoot.mk_C,AdjoinRoot.mk_C,AdjoinRoot.mk_X]
   exact h
 have h' := congrArg (AdjoinRoot.modByMonicHom (q_monic R n)) hm
 rw [AdjoinRoot.modByMonicHom_mk,map_zero] at h'
 have hdeg : (C a+C b*X).degree < (q R n).degree := by
   rw [q_deg,add_comm]
   exact degree_linear_le.trans_lt (by decide)
 rw [(modByMonic_eq_self_iff (q_monic R n)).mpr hdeg] at h'
 have h0 := congrArg (fun p : R[X] => p.coeff 0) h'
 have h1 := congrArg (fun p : R[X] => p.coeff 1) h'
 simp at h0 h1
 exact ⟨h0,h1⟩
private lemma q_injective (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) :
   Function.Injective (AdjoinRoot.of (q R n)) := by
 intro a b h
 have H := q_indep R n (a-b) 0 (by rw [map_sub,h,sub_self,map_zero,zero_mul,add_zero])
 exact sub_eq_zero.mp H.1
section Base
variable {A : Type} [CommRing A] [Nontrivial A]
lemma columns_vanish (k : ℕ) (hz : (k+2:A)=0) (h2 : IsUnit (2:A)) : ColumnsVanish A k := by
 let E3 := AdjoinRoot (q A 3)
 letI : Nontrivial E3 := Function.Injective.nontrivial (q_injective A 3)
 let i₁ : A →+* E3 := AdjoinRoot.of (q A 3)
 let i₂ : E3 →+* AdjoinRoot (q E3 5) := AdjoinRoot.of (q E3 5)
 let i : A →+* AdjoinRoot (q E3 5) := i₂.comp i₁
 let x := i₂ (AdjoinRoot.root (q A 3))
 let y := AdjoinRoot.root (q E3 5)
 have hx : x^2=3 := by
   simpa only [map_pow,map_natCast,Nat.cast_ofNat,map_ofNat] using congrArg i₂ (q_root A 3)
 have hy : y^2=5 := by simpa only [Nat.cast_ofNat] using q_root E3 5
 let u : (AdjoinRoot (q E3 5))ˣ := -1
 have hu : (u:AdjoinRoot (q E3 5))=(-1) := by simp [u]
 have hz' : (k+2:AdjoinRoot (q E3 5))=0 := by
   simpa only [map_add,map_natCast,map_ofNat,map_zero] using congrArg i hz
 have h4 : IsUnit (4:AdjoinRoot (q E3 5)) := by
   have := (h2.map i).pow 2
   simpa only [map_ofNat,show (2:AdjoinRoot (q E3 5))^2=4 by norm_num] using this
 have H := column_combination u hu x y hx hy k hz' h4
 rw [←map_rat i,←map_rat i,←map_rat i,←map_rat i,←map_ct i,←map_ct i,←map_ct i,←map_ct i] at H
 simp only [i,x,RingHom.comp_apply] at H
 have H' : i₂ (i₁ (moment k (rat A projectedGraph.re.re))+i₁ (moment k (rat A projectedGraph.re.im))*AdjoinRoot.root (q A 3))+
     i₂ (i₁ (moment k (rat A projectedGraph.im.re))+i₁ (moment k (rat A projectedGraph.im.im))*AdjoinRoot.root (q A 3))*y=0 := by
   simp only [map_add,map_mul]
   linear_combination H
 obtain ⟨e0,e1⟩ := q_indep E3 5 _ _ H'
 obtain ⟨a0,a1⟩ := q_indep A 3 _ _ e0
 obtain ⟨a2,a3⟩ := q_indep A 3 _ _ e1
 exact ⟨a0,a1,a2,a3⟩
lemma row_identity_base (k : ℕ) (hz : (k+2:A)=0) (h2 : IsUnit (2:A)) (r : Row) (hr : valid r=true)
   (T : Torus A) (hT : ∀ (B : Type) [CommRing B] (i : A →+* B) (x y : B), x^2=3 → y^2=5 →
     value x y r.target=mapRingHom _ i T) :
   (r.multiplier:A)*moment k T=(r.f:A)*moment k FL+(r.w:A)*moment k WP := by
 let E3 := AdjoinRoot (q A 3)
 letI : Nontrivial E3 := Function.Injective.nontrivial (q_injective A 3)
 let i₂ : E3 →+* AdjoinRoot (q E3 5) := AdjoinRoot.of (q E3 5)
 let i : A →+* AdjoinRoot (q E3 5) := i₂.comp (AdjoinRoot.of (q A 3))
 have hi : Function.Injective i := (q_injective E3 5).comp (q_injective A 3)
 let x := i₂ (AdjoinRoot.root (q A 3))
 let y := AdjoinRoot.root (q E3 5)
 have hx : x^2=3 := by
   simpa only [map_pow,map_natCast,Nat.cast_ofNat,map_ofNat] using congrArg i₂ (q_root A 3)
 have hy : y^2=5 := by simpa only [Nat.cast_ofNat] using q_root E3 5
 let u : (AdjoinRoot (q E3 5))ˣ := -1
 have hu : (u:AdjoinRoot (q E3 5))=(-1) := by simp [u]
 have hz' : (k+2:AdjoinRoot (q E3 5))=0 := by
   simpa only [map_add,map_natCast,map_ofNat,map_zero] using congrArg i hz
 have hc : ColumnsVanish (AdjoinRoot (q E3 5)) k := by
   obtain ⟨c0,c1,c2,c3⟩ := columns_vanish k hz h2
   refine ⟨?_,?_,?_,?_⟩ <;> rw [←map_rat i,←map_ct i] <;> simp only [c0,c1,c2,c3,map_zero]
 have H := row_identity u hu x y hx hy k hz' hc r hr
 rw [hT _ i x y hx hy,W_value x y hx hy,←map_WP i,←map_FL i,←map_ct,←map_ct,←map_ct] at H
 have H' : i (16*((r.multiplier:A)*moment k T))=i (16*((r.f:A)*moment k FL+(r.w:A)*moment k WP)) := by
   simpa only [map_mul,map_add,map_intCast,map_ofNat] using H
 have h16 : IsUnit (16:A) := by simpa only [show (16:A)=2^4 by norm_num] using h2.pow 4
 exact h16.mul_left_cancel (hi H')
end Base
end
end A329073.Certificate
end
section
namespace A329073.Seven
open A329105
open A329073.LaurentGraph
open Polynomial MomentPolynomials ToricGraphMoment AddMonoidAlgebra FiniteMomentEvaluation
def IsOrdinary (p : ℕ) : Prop := ((FL : Torus (ZMod p))^(p-1)).coeff 0 ≠ 0
def AtDiagonal {R : Type} [CommRing R] (t : R) (k : ℕ) : Prop :=
 (derivativeNumerator (k+2)).eval₂ (Int.castRingHom R) t -
   5*(scale*numerator (k+2)).eval₂ (Int.castRingHom R) t = 0
def HasseTransport : Prop :=
 ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ t : ZMod p, 5*t+1 = 0 →
   (numerator p).eval₂ (Int.castRingHom (ZMod p)) t = 0 →
   (derivativeNumerator p).eval₂ (Int.castRingHom (ZMod p)) t = 0
end A329073.Seven
end
section
namespace A329073.HasseP
open PowerSeries
open A329073.Deck
open A329105 A329105.IntegralCorrespondence A329105.CurveIntegralChart
noncomputable section
lemma cancel3 {K : Type*} [CommRing K] (p : ℕ) (hp : p.Prime) (h3 : p≠3) (k : ℕ) (U : Kˣ) (z : K)
   (h : (p:K) ∣ (3*(U:K))^k*z) : (p:K) ∣ z := by
 have hc : IsCoprime (p:ℤ) (3^k) := by
   have := Nat.isCoprime_iff_coprime.mpr (((Nat.coprime_primes hp Nat.prime_three).mpr h3).pow_right k)
   simpa using this
 obtain ⟨u,v,huv⟩ := hc
 have e := congrArg (Int.cast : ℤ → K) huv
 push_cast at e
 have h' : (p:K) ∣ 3^k*z := by
   have := Dvd.dvd.mul_right h ((↑U⁻¹:K)^k)
   have e1 : (3*(U:K))^k*z*(↑U⁻¹:K)^k=3^k*z := by
     calc _ = 3^k*z*((U:K)*↑U⁻¹)^k := by ring
       _ = _ := by rw [Units.mul_inv,one_pow,mul_one]
   rwa [e1] at this
 have e2 : z=(u:K)*(p:K)*z+(v:K)*(3^k*z) := by linear_combination (-z)*e
 rw [e2]
 exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) z) (dvd_mul_of_dvd_right h' _)
lemma hasse_generic {K : Type*} [CommRing K] (D : Derivation ℤ K K) (p m : ℕ) (hp : p.Prime)
   (h3 : p≠3) (x y τ s k1 k2 : K) (U : Kˣ) (hx : x*τ=1) (hy : y*s=1)
   (hc : Cleared.ev x y Cleared.curve3=0) (hD : D x=3*(U:K))
   (hk1 : (p:K) ∣ k1^m-1) (hk2 : (p:K) ∣ k2^m-1)
   (hE : (p:K) ∣ (MomentPolynomials.scale.eval₂ (Int.castRingHom K) τ)^(p-1)*
       (MomentPolynomials.numerator p).eval₂ (Int.castRingHom K) s*(k1*Cleared.Nn D τ s)^m -
     (MomentPolynomials.scale.eval₂ (Int.castRingHom K) s)^(p-1)*
       (MomentPolynomials.numerator p).eval₂ (Int.castRingHom K) τ*(k2*Cleared.Nn D s τ)^m) :
   (p:K) ∣ Cleared.ev x y (Cleared.δ Cleared.curve3 (hP p m (4*p+1))) := by
 have hdeg : (MomentPolynomials.numerator p).natDegree≤ 4*p+1 :=
   (Cleared.natDegree_numerator p).trans (by omega)
 have hsc (z : K) : MomentPolynomials.scale.eval₂ (Int.castRingHom K) z=(1+4*z)*(1+3*z) := by
   change (Polynomial.eval₂RingHom (Int.castRingHom K) z) MomentPolynomials.scale=_
   simp only [MomentPolynomials.scale,map_mul,map_add,map_one,map_ofNat,Polynomial.coe_eval₂RingHom,
     Polynomial.eval₂_X]
 have hsx : x^2*MomentPolynomials.scale.eval₂ (Int.castRingHom K) τ=(x+4)*(x+3) := by
   rw [hsc]; linear_combination (7*x+12*(x*τ+1))*hx
 have hsy : y^2*MomentPolynomials.scale.eval₂ (Int.castRingHom K) s=(y+4)*(y+3) := by
   rw [hsc]; linear_combination (7*y+12*(y*s+1))*hy
 have p1 : x^5*(τ^2*IntegralCorrespondence.rad τ)=(x-1)*(x+4)*(x-5) := by
   unfold IntegralCorrespondence.rad
   linear_combination (20*τ^4*x^4 - 19*τ^3*x^4 + 20*τ^3*x^3 - 2*τ^2*x^4 - 19*τ^2*x^3 + 20*τ^2*x^2 +
     τ*x^4 - 2*τ*x^3 - 19*τ*x^2 + 20*τ*x + x^3 - 2*x^2 - 19*x + 20)*hx
 have p5 : y^5*(s^2*IntegralCorrespondence.rad s)=(y-1)*(y+4)*(y-5) := by
   unfold IntegralCorrespondence.rad
   linear_combination (20*s^4*y^4 - 19*s^3*y^4 + 20*s^3*y^3 - 2*s^2*y^4 - 19*s^2*y^3 + 20*s^2*y^2 +
     s*y^4 - 2*s*y^3 - 19*s*y^2 + 20*s*y + y^3 - 2*y^2 - 19*y + 20)*hy
 have h0 : x*D τ+τ*D x=0 := by
   have h := congrArg D hx
   rwa [Cleared.dMul,D.map_one_eq_zero] at h
 have p2 : x^2*D τ= -D x := by linear_combination x*h0-D x*hx
 have k0 : y*D s+s*D y=0 := by
   have h := congrArg D hy
   rwa [Cleared.dMul,D.map_one_eq_zero] at h
 have p6 : y^2*D s= -D y := by linear_combination y*k0-D y*hy
 have r3 : Cleared.ev x y (Cleared.a Cleared.curve3)*D y=Cleared.ev x y (Cleared.b Cleared.curve3)*D x := by
   have h := Cleared.chain D x y Cleared.curve3
   rw [hc,D.map_zero] at h
   rw [show Cleared.b Cleared.curve3= -Cleared.dX Cleared.curve3 from rfl,map_neg,
     show Cleared.a Cleared.curve3=Cleared.dY Cleared.curve3 from rfl]
   linear_combination -h
 have halg := alg m (p-1) (4*p+1) x y (Cleared.ev x y (Cleared.a Cleared.curve3))
   (Cleared.ev x y (Cleared.b Cleared.curve3)) (D x) (D y) (τ^2*IntegralCorrespondence.rad τ)
   (s^2*IntegralCorrespondence.rad s) (D τ) (D s) _ _
   ((MomentPolynomials.numerator p).eval₂ (Int.castRingHom K) s)
   ((MomentPolynomials.numerator p).eval₂ (Int.castRingHom K) τ) k1 k2 hsx hsy p1 p5 p2 p6 r3
 obtain ⟨q0,hq0⟩ := hE
 obtain ⟨q1,hq1⟩ := hk1
 obtain ⟨q2,hq2⟩ := hk2
 have hN (a b : K) : Cleared.Nn D a b=a^2*IntegralCorrespondence.rad a*(D b)^2 := rfl
 rw [hN,hN] at hq0
 have hdx : (p:K) ∣ (3*(U:K))^(2*m)*Cleared.ev x y (hP p m (4*p+1)) := by
   rw [←hD,ev_hP,Cleared.reflect_eval x τ hx _ _ hdeg,Cleared.reflect_eval y s hy _ _ hdeg]
   refine ⟨x^(4*p+1+5*m+2*(p-1))*y^(4*p+1+5*m+2*(p-1))*(Cleared.ev x y (Cleared.a Cleared.curve3))^(2*m)*q0 -
     (D x)^(2*m)*(q1*(((x-1)*(x+4)*(x-5))^m*(Cleared.ev x y (Cleared.b Cleared.curve3))^(2*m)*
         ((x+4)*(x+3))^(p-1)*(y^(4*p+1)*(MomentPolynomials.numerator p).eval₂ (Int.castRingHom K) s)*
         x^(4*p+1)*y^(m+2*(p-1))) -
       q2*(((y-1)*(y+4)*(y-5))^m*(Cleared.ev x y (Cleared.a Cleared.curve3))^(2*m)*((y+4)*(y+3))^(p-1)*
         (x^(4*p+1)*(MomentPolynomials.numerator p).eval₂ (Int.castRingHom K) τ)*y^(4*p+1)*
         x^(m+2*(p-1)))),?_⟩
   linear_combination -halg+(x^(4*p+1+5*m+2*(p-1))*y^(4*p+1+5*m+2*(p-1))*
       (Cleared.ev x y (Cleared.a Cleared.curve3))^(2*m))*hq0 -
     ((D x)^(2*m)*(((x-1)*(x+4)*(x-5))^m*(Cleared.ev x y (Cleared.b Cleared.curve3))^(2*m)*
         ((x+4)*(x+3))^(p-1)*(y^(4*p+1)*(MomentPolynomials.numerator p).eval₂ (Int.castRingHom K) s)*
         x^(4*p+1)*y^(m+2*(p-1))))*hq1 +
     ((D x)^(2*m)*(((y-1)*(y+4)*(y-5))^m*(Cleared.ev x y (Cleared.a Cleared.curve3))^(2*m)*((y+4)*(y+3))^(p-1)*
         (x^(4*p+1)*(MomentPolynomials.numerator p).eval₂ (Int.castRingHom K) τ)*y^(4*p+1)*
         x^(m+2*(p-1))))*hq2
 obtain ⟨G,hG⟩ := cancel3 p hp h3 (2*m) U _ hdx
 have hch := Cleared.chain D x y (hP p m (4*p+1))
 rw [hG,Cleared.dMul,D.map_natCast,mul_zero,add_zero] at hch
 apply cancel3 p hp h3 1 U
 refine ⟨Cleared.ev x y (Cleared.a Cleared.curve3)*D G,?_⟩
 rw [Cleared.ev_δ,pow_one,←hD]
 linear_combination (-Cleared.ev x y (Cleared.a Cleared.curve3))*hch +
   (-Cleared.ev x y (Cleared.dY (hP p m (4*p+1))))*r3
set_option maxHeartbeats 1000000 in
lemma branch_hasse (p m : ℕ) (hp : p.Prime) (h7 : 7≤ p) (hm : p=2*m+1) (φ σ : PE)
   (hφ0 : constantCoeff φ=0) (hσ0 : constantCoeff σ=0) (κ₁ κ₂ : Eis) (n₁ : Nine κ₁) (n₂ : Nine κ₂)
   (hB : BranchDatum.IsBranch φ σ κ₁ κ₂) (x y : LaurentSeries Eis)
   (hx : x*LaurentDerivative.ins (R:=Eis) φ=1) (hy : y*LaurentDerivative.ins (R:=Eis) σ=1)
   (hc : Cleared.ev x y Cleared.curve3=0) (U : (LaurentSeries Eis)ˣ)
   (hD : @LaurentDerivative.diff Eis _ (Ring.toIntAlgebra (LaurentSeries Eis)) x=3*(U:LaurentSeries Eis)) :
   (p:LaurentSeries Eis) ∣ Cleared.ev x y (Cleared.δ Cleared.curve3 (hP p m (4*p+1))) := by
 have hk (κ : Eis) (hκ : Nine κ) :
     (p:LaurentSeries Eis) ∣ (LaurentDerivative.ins (R:=Eis) (C κ))^m-1 := by
   have h := map_dvd ((LaurentDerivative.ins (R:=Eis)).comp (C : Eis →+* PE)) (nine_dvd p m hp (by omega) hm κ hκ)
   simpa only [RingHom.comp_apply,map_sub,map_pow,map_one,map_intCast,map_natCast,Int.cast_natCast] using h
 obtain ⟨c,hc'⟩ := series_hasse φ σ hφ0 hσ0 κ₁ κ₂ hB p m hp hm
 have hmn := MomentPolynomials.moment_numerator p
 have hS := congrArg (atBranch σ hσ0) hmn
 have hT := congrArg (atBranch φ hφ0) hmn
 rw [map_mul,map_pow] at hS hT
 have hE := congrArg (LaurentDerivative.ins (R:=Eis))
   (show atBranch φ hφ0 (MomentPolynomials.scale:PowerSeries ℤ)^(p-1)*
       atBranch σ hσ0 (MomentPolynomials.numerator p:PowerSeries ℤ)*(C κ₁*num φ σ)^m -
     atBranch σ hσ0 (MomentPolynomials.scale:PowerSeries ℤ)^(p-1)*
       atBranch φ hφ0 (MomentPolynomials.numerator p:PowerSeries ℤ)*(C κ₂*num σ φ)^m =
     (p:PE)*(c*atBranch φ hφ0 (MomentPolynomials.scale:PowerSeries ℤ)^(p-1)*
       atBranch σ hσ0 (MomentPolynomials.scale:PowerSeries ℤ)^(p-1)) by
     rw [←hS,←hT]
     linear_combination (atBranch φ hφ0 (MomentPolynomials.scale:PowerSeries ℤ)^(p-1)*
       atBranch σ hσ0 (MomentPolynomials.scale:PowerSeries ℤ)^(p-1))*hc')
 simp only [map_sub,map_mul,map_pow,map_natCast,Branches.emb_at,Branches.emb_num] at hE
 exact hasse_generic (@LaurentDerivative.diff Eis _ (Ring.toIntAlgebra (LaurentSeries Eis))) p m hp
   (by omega) x y (LaurentDerivative.ins (R:=Eis) φ) (LaurentDerivative.ins (R:=Eis) σ)
   (LaurentDerivative.ins (R:=Eis) (C κ₁)) (LaurentDerivative.ins (R:=Eis) (C κ₂)) U hx hy hc hD
   (hk κ₁ n₁) (hk κ₂ n₂) ⟨_,hE⟩
lemma transport_delta (p m : ℕ) (hp : p.Prime) (h7 : 7≤ p) (hm : p=2*m+1) :
   (p:ℤ) ∣ Cleared.ev (-5:ℤ) (-5) (Cleared.δ Cleared.curve3 (hP p m (4*p+1))) := by
 obtain ⟨w₁,σ,hw₁,hinj,hgood⟩ := six_branches_k
 have hw1 : constantCoeff (wOf w₁)=1 := by simp [wOf,hw₁]
 obtain ⟨x,wi,hwi,hx,hx3⟩ := Branches.base_point (wOf w₁) hw1
 obtain ⟨U,hU⟩ := Branches.dx_split w₁ hw₁ x hx
 have hφ0 : constantCoeff (X^3*wOf w₁ : PE)=0 := by simp
 have hex : ∀ i, ∃ y : LaurentSeries Eis, y*LaurentDerivative.ins (R:=Eis) (σ i)=1 := by
   intro i
   obtain ⟨⟨⟨k,g,-,hk,hg⟩,-,-⟩,-⟩ := hgood i
   rw [hk]; exact Branches.inv_exists k g hg
 choose y hy using hex
 have hσ0 : ∀ i, constantCoeff (σ i)=0 := by
   intro i
   obtain ⟨⟨⟨k,g,hk1,hk,-⟩,-,-⟩,-⟩ := hgood i
   rw [hk,map_mul,map_pow,constantCoeff_X,zero_pow (by omega),zero_mul]
 have hc : ∀ i, Cleared.ev x (y i) Cleared.curve3=0 := by
   intro i
   have e0 : curveG (LaurentDerivative.ins (R:=Eis) (X^3*wOf w₁))
       (LaurentDerivative.ins (R:=Eis) (σ i))=0 := by
     rw [←curveG_map (LaurentDerivative.ins (R:=Eis)),(hgood i).1.2.1,map_zero]
   have e : (LaurentDerivative.ins (R:=Eis) (X^3*wOf w₁))^6*(LaurentDerivative.ins (R:=Eis) (σ i))^6*
       Cleared.ev x (y i) Cleared.curve3=0 := by
     rw [←Branches.curveG_ev _ _ x (y i) hx (hy i)]
     exact e0
   have ha : IsUnit (LaurentDerivative.ins (R:=Eis) (X^3*wOf w₁)) := IsUnit.of_mul_eq_one_right x hx
   have hb : IsUnit (LaurentDerivative.ins (R:=Eis) (σ i)) := IsUnit.of_mul_eq_one_right (y i) (hy i)
   exact ((ha.pow 6).mul (hb.pow 6)).mul_right_eq_zero.mp e
 have yinj : Function.Injective y := by
   intro i j hij
   apply hinj
   apply HahnSeries.ofPowerSeries_injective (Γ:=ℤ) (R:=Eis)
   change LaurentDerivative.ins (R:=Eis) (σ i)=LaurentDerivative.ins (R:=Eis) (σ j)
   calc LaurentDerivative.ins (R:=Eis) (σ i)
       = LaurentDerivative.ins (R:=Eis) (σ i)*(y j*LaurentDerivative.ins (R:=Eis) (σ j)) := by
         rw [hy j,mul_one]
     _ = (y i*LaurentDerivative.ins (R:=Eis) (σ i))*LaurentDerivative.ins (R:=Eis) (σ j) := by
         rw [hij]; ring
     _ = LaurentDerivative.ins (R:=Eis) (σ j) := by rw [hy i,one_mul]
 let pb := AdjoinRoot.powerBasis' Branches.curve3_monic
 have hdim : pb.dim=6 := by
   simp only [pb,AdjoinRoot.powerBasis'_dim,Branches.curve3_natDegree]
 let iota : Polynomial ℤ →+* LaurentSeries Eis := Polynomial.eval₂RingHom (Int.castRingHom _) x
 have hc' : ∀ i, Cleared.curve3.eval₂ iota (y i)=0 := fun i => hc i
 let ev : Fin pb.dim → AdjoinRoot Cleared.curve3 →+* LaurentSeries Eis :=
   fun i => AdjoinRoot.lift iota (y (Fin.cast hdim i)) (hc' _)
 let e₀ : Polynomial ℤ →+* ℤ := Polynomial.eval₂RingHom (Int.castRingHom ℤ) (-5)
 have hd₀ : Cleared.curve3.eval₂ e₀ (-5)=0 := Cleared.diag_on_curve
 let ev₀ : AdjoinRoot Cleared.curve3 →+* ℤ := AdjoinRoot.lift e₀ (-5) hd₀
 have hι : ∀ i a, ev i (algebraMap (Polynomial ℤ) (AdjoinRoot Cleared.curve3) a)=iota a := by
   intro i a
   simp only [ev]
   rw [AdjoinRoot.algebraMap_eq,AdjoinRoot.lift_of]
 have hy' : Function.Injective (fun i => ev i pb.gen) := by
   intro i j hij
   simp only [ev,pb,AdjoinRoot.powerBasis'_gen,AdjoinRoot.lift_root] at hij
   exact Fin.cast_injective hdim (yinj hij)
 have h₀ : ∀ a, ev₀ (algebraMap (Polynomial ℤ) (AdjoinRoot Cleared.curve3) a)=e₀ a := by
   intro a
   simp only [ev₀]
   rw [AdjoinRoot.algebraMap_eq,AdjoinRoot.lift_of]
 have hdet : ∀ (a : Polynomial ℤ) (k : ℕ), ((p:ℕ):LaurentSeries Eis)^k ∣ iota a → (p:ℤ)^k ∣ e₀ a :=
   fun a k h => BranchesP.detect p wi hwi x hx3 a k h
 have hd : ∀ i, ((p:ℕ):LaurentSeries Eis)^1 ∣
     ev i (AdjoinRoot.mk Cleared.curve3 (Cleared.δ Cleared.curve3 (hP p m (4*p+1)))) := by
   intro i
   simp only [ev]
   rw [AdjoinRoot.lift_mk,pow_one]
   obtain ⟨-,κ₁,κ₂,n₁,n₂,hB⟩ := hgood (Fin.cast hdim i)
   exact branch_hasse p m hp h7 hm _ _ hφ0 (hσ0 _) κ₁ κ₂ n₁ n₂ hB x _ hx (hy _) (hc _) U hU
 have ht := A329073P3.transport p hp pb iota ev hι hy' e₀ ev₀ h₀ hdet _ 1 hd
 rw [AdjoinRoot.lift_mk,pow_one] at ht
 exact ht
lemma cast_eval (p : ℕ) (f : Polynomial ℤ) :
   ((f.eval₂ (Int.castRingHom ℤ) (-5) : ℤ) : ZMod p)=f.eval₂ (Int.castRingHom (ZMod p)) (-5) := by
 rw [←eq_intCast (Int.castRingHom (ZMod p)),Polynomial.hom_eval₂,
   RingHom.ext_int ((Int.castRingHom (ZMod p)).comp (Int.castRingHom ℤ)) (Int.castRingHom (ZMod p)),
   map_neg,map_ofNat]
lemma hasse_transport : A329073.Seven.HasseTransport := by
 unfold A329073.Seven.HasseTransport
 intro p hp h7 t ht h0
 haveI : NeZero p := ⟨hp.ne_zero⟩
 obtain ⟨m,hm⟩ := hp.odd_of_ne_two (by omega)
 have hxt : (-5:ZMod p)*t=1 := by linear_combination (-1)*ht
 have hdeg : (MomentPolynomials.numerator p).natDegree≤ 4*p+1 :=
   (Cleared.natDegree_numerator p).trans (by omega)
 have hT := transport_delta p m hp h7 hm
 obtain ⟨M,hM⟩ := diag_delta p m (4*p+1)
 rw [hM] at hT
 have hρ : (p:ℤ) ∣ (Polynomial.reflect (4*p+1) (MomentPolynomials.numerator p)).eval₂ (Int.castRingHom ℤ) (-5) := by
   rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,cast_eval,Cleared.reflect_eval _ t hxt _ _ hdeg,h0,mul_zero]
 have h2 := dvd_sub (dvd_mul_of_dvd_left hρ M) hT
 rw [sub_sub_cancel] at h2
 have cop (q : ℕ) (hq : q.Prime) (hlt : q<7) : IsCoprime (p:ℤ) q :=
   Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp hq).mpr (by omega))
 have c2 : IsCoprime (p:ℤ) 2 := by simpa using cop 2 Nat.prime_two (by norm_num)
 have c3 : IsCoprime (p:ℤ) 3 := by simpa using cop 3 Nat.prime_three (by norm_num)
 have c5 : IsCoprime (p:ℤ) 5 := by simpa using cop 5 (by norm_num) (by norm_num)
 have c138 : IsCoprime (p:ℤ) 138240 := by
   rw [show (138240:ℤ)=2^10*3^3*5 by norm_num]
   exact ((c2.pow_right).mul_right (c3.pow_right)).mul_right c5
 have c60 : IsCoprime (p:ℤ) (-60) := by
   rw [show (-60:ℤ)= -(2^2*3*5) by norm_num]
   exact (((c2.pow_right).mul_right c3).mul_right c5).neg_right
 have cX : IsCoprime (p:ℤ) (138240*(2*((-60)^m*138240^(2*m)*2^(p-1)*(-5)^(4*p+1)*(-5)^(m+2*(p-1))))) :=
   c138.mul_right (c2.mul_right (((((c60.pow_right).mul_right (c138.pow_right)).mul_right
     (c2.pow_right)).mul_right (c5.neg_right.pow_right)).mul_right (c5.neg_right.pow_right)))
 have hρ' := cX.dvd_of_dvd_mul_left h2
 rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,cast_eval] at hρ'
 have hd := translate (MomentPolynomials.numerator p) (4*p) hdeg (-5) t hxt h0 hρ'
 unfold MomentPolynomials.derivativeNumerator
 simp only [Polynomial.eval₂_sub,Polynomial.eval₂_mul,hd,h0,zero_mul,mul_zero,sub_zero]
end
end A329073.HasseP
end
section
namespace A329073.Tangent
open A329105
open A329073.LaurentGraph
open A329073.Certificate (TP WP E yv zv)
open FiniteMomentEvaluation ToricGraphMoment
open Polynomial MomentPolynomials CuspSeries AddMonoidAlgebra
noncomputable section
variable {R : Type*} [CommRing R]
private lemma evX (t : R) : evaluate t X=scalar R t := by rw [evaluate,Polynomial.coe_eval₂RingHom,eval₂_X]
private lemma evAxis (t : R) (v : XYZ) : evaluate t (C (axis v))=single v 1 := by
 rw [evaluate,Polynomial.coe_eval₂RingHom,eval₂_C,axis,mapRingHom_single,map_one]
private lemma pal (t : R) (h : 5*t+1=0) : (5:Torus R)*scalar R t+1=0 := by
 simpa only [map_add,map_mul,map_ofNat,map_one,map_zero] using congrArg (scalar R) h
private lemma ea (t : R) (ht : 5*t+1=0) : evaluate t ca=scalar R t*XPoly := by
 simp only [ca,map_add,map_mul,map_one,evX,evAxis,XPoly]
 linear_combination pal t ht
private lemma bb (a : Bool) : (BPoly a : Torus R)=
   single (if a then yv else zv) 1-1-single (-(if a then yv else zv)) 1 := by cases a <;> rfl
private lemma eb (t : R) (ht : 5*t+1=0) (a : Bool) :
   evaluate t (cb (if a then yv else zv))=scalar R t*BPoly a := by
 simp only [cb,c4,map_add,map_mul,map_one,map_ofNat,evX,evAxis,bb]
 linear_combination (1+single (-(if a then yv else zv)) 1)*pal t ht
private lemma derA (t : R) : evaluate t ca.derivative=XPoly+5 := by
 simp only [ca,derivative_add,derivative_mul,derivative_X,derivative_one,derivative_C,add_zero,mul_zero,zero_mul,one_mul,
   map_add,map_one,map_zero,evAxis,XPoly]
 ring
private lemma derB (t : R) (a : Bool) : evaluate t (cb (if a then yv else zv)).derivative=
   BPoly a+5*E (if a then yv else zv) := by
 simp only [cb,c4,derivative_add,derivative_mul,derivative_X,derivative_one,derivative_C,derivative_ofNat,
   add_zero,zero_add,mul_zero,zero_mul,one_mul,mul_one,map_add,map_mul,map_one,map_ofNat,evAxis,bb,E]
 ring
private abbrev scaleC : LP := scale.map (Int.castRingHom Coeff)
private lemma scaleC_eq : scaleC=(1+4*X)*(1+3*X) := by
 change Polynomial.map (Int.castRingHom Coeff) scale=_
 simp only [scale,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_one,Polynomial.map_ofNat,Polynomial.map_X]
lemma scaleEval (t : R) : scale.eval₂ (Int.castRingHom R) t=(1+4*t)*(1+3*t) := by
 change (Polynomial.eval₂RingHom (Int.castRingHom R) t) scale=_
 simp only [scale,map_mul,map_add,map_one,map_ofNat,Polynomial.coe_eval₂RingHom,eval₂_X]
lemma scaleDeriv (t : R) : scale.derivative.eval₂ (Int.castRingHom R) t=7+24*t := by
 change (Polynomial.eval₂RingHom (Int.castRingHom R) t) scale.derivative=_
 simp only [scale,derivative_mul,derivative_X,derivative_ofNat,derivative_one,mul_zero,zero_mul,add_zero,zero_add,mul_one,
   map_mul,map_add,map_ofNat,map_one,Polynomial.coe_eval₂RingHom,eval₂_X]
 ring
private lemma scaleF (t : R) (ht : 5*t+1=0) : evaluate t scaleC=50*(scalar R t)^4 := by
 rw [scaleC_eq]
 simp only [map_mul,map_add,map_one,map_ofNat,evX]
 let u := scalar R t
 change (1+4*u)*(1+3*u)=50*u^4
 have h := pal t ht
 linear_combination (-10*u^3+2*u^2+2*u+1)*h
private lemma scaleD (t : R) : evaluate t scaleC.derivative=7+24*scalar R t := by
 rw [scaleC_eq]
 simp only [derivative_mul,derivative_add,derivative_one,derivative_ofNat,derivative_X,mul_zero,zero_mul,add_zero,zero_add,
   mul_one,map_add,map_mul,map_one,map_ofNat,evX]
 ring
lemma flip_F (t : R) (ht : 5*t+1=0) : evaluate t negFamily=scalar R (-t^4)*FL := by
 have hy : evaluate t (cb yv)=scalar R t*BPoly true := eb t ht true
 have hz : evaluate t (cb zv)=scalar R t*BPoly false := eb t ht false
 simp only [negFamily,map_sub,map_mul,evX,ea t ht,hy,hz,scaleF t ht,map_neg,map_pow,FL]
 ring
lemma flip_F_derivative (t : R) (ht : 5*t+1=0) :
   evaluate t negFamily.derivative=scalar R (-(4*t^3))*FL+scalar R (t^2)*TP := by
 have hy : evaluate t (cb yv)=scalar R t*BPoly true := eb t ht true
 have hz : evaluate t (cb zv)=scalar R t*BPoly false := eb t ht false
 have hy' : evaluate t (cb yv).derivative= BPoly true+5*E yv := derB t true
 have hz' : evaluate t (cb zv).derivative= BPoly false+5*E zv := derB t false
 simp only [negFamily,derivative_sub,derivative_mul,derivative_X,map_sub,map_add,map_mul,map_one,map_pow,map_neg,map_ofNat,
   evX,ea t ht,hy,hz,derA,hy',hz',scaleD,FL,TP]
 let u := scalar R t
 have h : 5*u+1=0 := pal t ht
 linear_combination (-u^2*(BPoly true*BPoly false+XPoly*(E yv*BPoly false+BPoly true*E zv))-40*u^2-11*u+7)*h
lemma moment_at_neg (t : R) (ht : 5*t+1=0) (m : ℕ) :
   (numerator m).eval₂ (Int.castRingHom R) t=(-t^4)^(m-1)*((FL:Torus R)^(m-1)).coeff 0 := by
 rw [numerator_at,flip_F t ht,mul_pow,←map_pow,coeff_scal_mul]
lemma tangent_at (t : R) (ht : 5*t+1=0) (k : ℕ) :
   ((evaluate t negFamily)^k*evaluate t negFamily.derivative).coeff 0 =
     (-t^4)^k*(-(4*t^3)*((FL:Torus R)^(k+1)).coeff 0+t^2*((FL^k*TP):Torus R).coeff 0) := by
 rw [flip_F t ht,flip_F_derivative t ht,mul_pow,←map_pow,mul_assoc,coeff_scal_mul,mul_add]
 have he (v : R) (x : Torus R) : FL^k*(scalar R v*x)=scalar R v*(FL^k*x) := by ring
 rw [he,he,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_scal_mul,coeff_scal_mul,←pow_succ (FL:Torus R) k]
lemma weighted_at_neg (t : R) (ht : 5*t+1=0) (k : ℕ) (hz : (k+2:R)=0) :
   3125*((derivativeNumerator (k+2)).eval₂ (Int.castRingHom R) t-
       5*(scale*numerator (k+2)).eval₂ (Int.castRingHom R) t) =
     -((-t^4)^k*((FL^k*WP):Torus R).coeff 0) := by
 have hn : (k+1:R)= -1 := by linear_combination hz
 have hw : ((FL^k*WP):Torus R).coeff 0 =
     10*((FL^k*TP):Torus R).coeff 0+17*((FL:Torus R)^(k+1)).coeff 0 := by
   rw [WP,mul_add]
   have he (v : R) (x : Torus R) : FL^k*(scalar R v*x)=scalar R v*(FL^k*x) := by ring
   rw [←map_ofNat (scalar R) 10,←map_ofNat (scalar R) 17,he,he]
   simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_scal_mul,←pow_succ]
 have hM : ((evaluate t negFamily)^(k+1)).coeff 0=(-t^4)^(k+1)*((FL:Torus R)^(k+1)).coeff 0 := by
   rw [flip_F t ht,mul_pow,←map_pow,coeff_scal_mul]
 rw [hw,derivative_at,tangent_at t ht,hM,hn,Polynomial.eval₂_mul,moment_at_neg t ht,
   show k+2-1=k+1 by omega,pow_succ (-t^4) k,scaleEval,scaleDeriv]
 linear_combination (-t^4)^k*(37500*((FL:Torus R)^(k+1)).coeff 0*t^5+29375*((FL:Torus R)^(k+1)).coeff 0*t^4+
   10375*((FL:Torus R)^(k+1)).coeff 0*t^3+425*((FL:Torus R)^(k+1)).coeff 0*t^2-85*((FL:Torus R)^(k+1)).coeff 0*t+
   17*((FL:Torus R)^(k+1)).coeff 0-7500*((FL^k*TP):Torus R).coeff 0*t^3-2875*((FL^k*TP):Torus R).coeff 0*t^2-
   50*((FL^k*TP):Torus R).coeff 0*t+10*((FL^k*TP):Torus R).coeff 0)*ht
end
end A329073.Tangent
end
section
namespace A329105.CartierResidue
open AddMonoidAlgebra
open scoped BigOperators
variable {w : XYZ →+ ℤ} {F : Laurent XYZ}
lemma pole_add (hF : MonicVertex w F) (k : ℕ) (H J : Laurent XYZ) :
   pole hF k (H+J) = pole hF k H + pole hF k J := by
 symm
 apply pole_eq
 · obtain ⟨a,ha⟩ := pole_bounded hF k H
   obtain ⟨b,hb⟩ := pole_bounded hF k J
   refine ⟨max a b, fun e he => ?_⟩
   simp only [Pi.add_apply, ha e ((le_max_left a b).trans_lt he),
     hb e ((le_max_right a b).trans_lt he), add_zero]
 · funext e
   rw [act_add_right, act_pole, act_pole, coeff_add, Finsupp.add_apply]
lemma InBox.zero_eq_cast {H : Laurent XYZ} (h : InBox H 0) :
   H = ((H.coeff 0 : ℤ) : Laurent XYZ) := by
 classical
 ext e
 change H.coeff e = (single (0 : XYZ) (H.coeff 0) : Laurent XYZ).coeff e
 by_cases he : e = 0
 · subst e; simp
 · rw [coeff_single, Finsupp.single_apply, if_neg (Ne.symm he)]
   by_contra hn
   obtain ⟨hx,hy,hz⟩ := h e hn
   exact he (Prod.ext (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hx))
     (Prod.ext (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hy))
       (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hz))))
lemma cube_first_term {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hkp : k ≤ p)
   (hf : InBox F 1) {H : Laurent XYZ} (hH : InBox H (k-1)) :
   stride p hp.ne_zero (F^(p-k)*H) =
     ((F^(p-k)*H).coeff 0 : Laurent XYZ) := by
 have hb := (hf.pow (p-k)).mul hH
 have hb' : InBox (F^(p-k)*H) (p*1-1) := by
   simpa only [mul_one, show p-k+(k-1)=p-1 by omega] using hb
 have hs := (InBox.stride hp.pos (by decide : 0<1) hb').zero_eq_cast
 simpa only [stride_coeff, select, smul_zero] using hs
lemma pow_dvd_mul_of_weighted (P : ℤ) {u v s t : ℕ} {x : ℤ}
   (huv : u ≤ v) (hst : t ≤ (v-u)+s) (h : P^s ∣ P^u*x) : P^t ∣ P^v*x := by
 apply (pow_dvd_pow P hst).trans
 have hh := mul_dvd_mul (dvd_refl (P^(v-u))) h
 rw [← pow_add, ← mul_assoc, ← pow_add, Nat.sub_add_cancel huv] at hh
 exact hh
lemma pole_iterate_expansion (hF : MonicVertex w F) (p : ℕ) (hp : p.Prime)
   (k l r n : ℕ) (hkl : k ≤ p*l) (hr : 0< r) (H : Laurent XYZ) (e : XYZ) :
   (p : ℤ)^r ∣ select (p^(n+1)) (pole hF k H) e -
     ∑ a : Fin l → Fin r, (p : ℤ)^shiftSum a *
       select (p^n) (pole hF (l+shiftSum a)
         (stride p hp.ne_zero (correction p F^shiftSum a*(F^(p*l-k)*H)))) e := by
 simpa only [select, smul_smul, pow_succ' p n] using
   pole_cartier_expansion hF p hp k l r hkl hr H ((p^n) • e)
lemma iterates_of_pole_two_certificate (hF : MonicVertex w F) (p : ℕ) (hp : p.Prime)
   (hp5 : 3 ≤ p) (hbox : InBox F 1) (S : Laurent XYZ → Prop)
   (hseed : S F) (hS : ∀ H, S H → InBox H 1)
   (hzero : ∀ H, S H → (p : ℤ) ∣ (F^(p-2)*H).coeff 0)
   (hstep : ∀ H, S H → ∃ J Q : Laurent XYZ, S J ∧ InBox Q 1 ∧
     stride p hp.ne_zero (correction p F*(F^(p-2)*H)) = J+((p:ℤ):Laurent XYZ)*Q)
   (n : ℕ) :
   (∀ H, S H → ∀ e, (p : ℤ)^n ∣ select (p^n) (pole hF 2 H) e) ∧
   (∀ k : ℕ, 0< k → ∀ H, InBox H (k-1) → ∀ e,
     (p : ℤ)^(n-1) ∣ (p : ℤ)^poleWeight k * select (p^n) (pole hF k H) e) := by
 induction n with
 | zero => simp
 | succ n ih =>
   constructor
   · intro H hH e
     have hex := pole_iterate_expansion hF p hp 2 1 (n+1) n (by omega) (by omega) H e
     refine dvd_add hex (Finset.dvd_sum fun a _ => ?_) |>.trans (by rw [sub_add_cancel])
     let j := shiftSum a
     let K := stride p hp.ne_zero (correction p F^j * (F^(p*1-2)*H))
     have hK : InBox K (1+j-1) := lift_numerator_box hp (by decide) (by decide)
       (by omega) hbox (hS H hH)
     change (p:ℤ)^(n+1) ∣ (p:ℤ)^j*select (p^n) (pole hF (1+j) K) e
     by_cases hj : j=0
     · have hb := cube_first_term hp (by decide : 0<2) (by omega : 2≤ p) hbox (hS H hH)
       obtain ⟨b,hb0⟩ := hzero H hH
       have hK0 : K = ((F^(p-2)*H).coeff 0 : Laurent XYZ) := by
         simpa only [K, hj, pow_zero, one_mul, mul_one] using hb
       rw [hj, pow_zero, one_mul, add_zero, hK0]
       rw [← mul_one ((F^(p-2)*H).coeff 0 : Laurent XYZ), pole_const_mul, ← pole_over_one hF]
       change (p:ℤ)^(n+1) ∣ (F^(p-2)*H).coeff 0 * select (p^n) (pole hF 2 F) e
       rw [hb0, mul_assoc, pow_succ']
       exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right (ih.1 F hseed e) _)
     by_cases hj1 : j=1
     · obtain ⟨J,Q,hJ,hQ,hK1⟩ := hstep H hH
       have heK : K = J+((p:ℤ):Laurent XYZ)*Q := by
         simpa only [K, hj1, pow_one, mul_one] using hK1
       rw [hj1, pow_one, heK, pole_add, pole_const_mul]
       change (p:ℤ)^(n+1) ∣ (p:ℤ)*(select (p^n) (pole hF 2 J) e +
         (p:ℤ)*select (p^n) (pole hF 2 Q) e)
       rw [mul_add]
       apply dvd_add
       · rw [pow_succ']; exact mul_dvd_mul (dvd_refl _) (ih.1 J hJ e)
       · rw [← mul_assoc, ← pow_two]
         apply pow_dvd_mul_of_weighted (u := poleWeight 2) (s := n-1)
         · decide
         · have : poleWeight 2 = 0 := rfl
           omega
         · exact ih.2 2 (by decide) Q hQ e
     · apply pow_dvd_mul_of_weighted (u := poleWeight (1+j)) (s := n-1)
       · have hh := weight_low_remainder (j := j) (by omega); omega
       · have hh := weight_low_remainder (j := j) (by omega); omega
       · exact ih.2 _ (by omega) K hK e
   · intro k hk H hH e
     by_cases hn : n=0
     · simp [hn]
     let l := firstPole p k
     have hl : 0< l := firstPole_pos p k
     have hkl : k≤ p*l := firstPole_bound hp.pos hk
     have hex := pole_iterate_expansion hF p hp k l (n+1) n hkl (by omega) H e
     have hex' : (p:ℤ)^n ∣ (p:ℤ)^poleWeight k *
         (select (p^(n+1)) (pole hF k H) e -
           ∑ a : Fin l → Fin (n+1), (p:ℤ)^shiftSum a *
             select (p^n) (pole hF (l+shiftSum a)
               (stride p hp.ne_zero (correction p F^shiftSum a*(F^(p*l-k)*H)))) e) :=
       dvd_mul_of_dvd_right ((pow_dvd_pow (p:ℤ) (Nat.le_succ n)).trans hex) _
     rw [mul_sub, Finset.mul_sum] at hex'
     refine dvd_add hex' (Finset.dvd_sum fun a _ => ?_) |>.trans (by rw [sub_add_cancel])
     let j := shiftSum a
     let K := stride p hp.ne_zero (correction p F^j*(F^(p*l-k)*H))
     have hK : InBox K (l+j-1) := lift_numerator_box hp hk hl hkl hbox hH
     change (p:ℤ)^n ∣ (p:ℤ)^poleWeight k * ((p:ℤ)^j * select (p^n) (pole hF (l+j) K) e)
     by_cases hj : j=0
     · by_cases hl1 : l=1
       · have hb := cube_first_term hp hk (by simpa only [hl1,mul_one] using hkl) hbox hH
         have heK : K = ((F^(p-k)*H).coeff 0 : Laurent XYZ) := by
           simpa only [K, hj, hl1, pow_zero, one_mul, mul_one] using hb
         rw [hj, hl1, add_zero, pow_zero, one_mul, heK,
           ← mul_one ((F^(p-k)*H).coeff 0 : Laurent XYZ), pole_const_mul, ← pole_over_one hF]
         exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (ih.1 F hseed e) _) _
       · rw [← mul_assoc, ← pow_add]
         have hh := weight_large_pole hp5 (show 1 < firstPole p k by change 1< l; omega)
         apply pow_dvd_mul_of_weighted (u := poleWeight (l+j)) (s := n-1)
         · simpa only [hj, add_zero] using (Nat.le_of_succ_le hh)
         · simp only [hj, add_zero]; change poleWeight l + 1 ≤ poleWeight k at hh; omega
         · exact ih.2 _ (by omega) K hK e
     · rw [← mul_assoc, ← pow_add]
       have hh := weight_correction hp5 hk (show 0< j by omega)
       change poleWeight (l+j)+1≤ j+poleWeight k at hh
       apply pow_dvd_mul_of_weighted (u := poleWeight (l+j)) (s := n-1)
       · omega
       · omega
       · exact ih.2 _ (by omega) K hK e
lemma cartier_of_cube_vanishing (hF : MonicVertex w F) (p : ℕ) (hp : p.Prime)
   (hp5 : 3 ≤ p) (hbox : InBox F 1)
   (hzero : ∀ H, InBox H 1 → (p : ℤ) ∣ (F^(p-2)*H).coeff 0)
   (H : Laurent XYZ) (hH : InBox H 1) (r : ℕ) :
   CartierCondition p r (pole hF 2 H) := by
 apply (cartierCondition_iff_select ..).2
 intro s _ e
 have hstep : ∀ A, InBox A 1 → ∃ J Q : Laurent XYZ, InBox J 1 ∧ InBox Q 1 ∧
     stride p hp.ne_zero (correction p F*(F^(p-2)*A)) = J+((p:ℤ):Laurent XYZ)*Q := by
   intro A hA
   have hb := lift_numerator_box (F := F) (k := 2) (l := 1) (j := 1) hp
     (by decide) (by decide) (by omega) hbox hA
   refine ⟨stride p hp.ne_zero (correction p F*(F^(p-2)*A)),0,?_,?_,by rw [mul_zero,add_zero]⟩
   · simpa only [pow_one, mul_one] using hb
   · intro a ha; exact (ha (by rfl)).elim
 exact (iterates_of_pole_two_certificate hF p hp hp5 hbox (fun A => InBox A 1)
   hbox (fun _ h => h) hzero hstep s).1 H hH e
lemma InBox.const_mul {H : Laurent XYZ} {r : ℕ} (h : InBox H r) (z : ℤ) :
   InBox ((z : Laurent XYZ)*H) r := by
 intro e he
 apply h
 intro hh
 exact he (by rw [coeff_int_mul, hh, mul_zero])
end A329105.CartierResidue
end
section
namespace A329105
open Polynomial
noncomputable def T (k : ℕ) (b c : ℤ) : ℤ :=
 ((Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) ^ k).coeff k
end A329105
end
section
namespace A329105
end A329105
end
section
namespace A329105
end A329105
end
section
namespace A329105
end A329105
end
section
namespace A329105
noncomputable def bt (g : ℤ) (D : ℕ → ℤ) (n : ℕ) : ℤ :=
 ∑ j ∈ Finset.range (n+1), (n.choose j : ℤ)*g^(n-j)*D j
noncomputable def adjacent (g α β : ℤ) (D : ℕ → ℤ) (j : ℕ) : ℤ :=
 (α*j+β)*D j+α*g*j*D (j-1)
lemma bt_weighted (g α β : ℤ) (D : ℕ → ℤ) (n : ℕ) :
   bt g (adjacent g α β D) n = (α*n+β)*bt g D n := by
 have shift : (∑ j ∈ Finset.range (n+1), (n.choose j : ℤ)*g^(n-j)*(α*g*j*D (j-1))) =
     ∑ j ∈ Finset.range (n+1), (n.choose j : ℤ)*g^(n-j)*(α*((n:ℤ)-j)*D j) := by
   rw [Finset.sum_range_succ', Finset.sum_range_succ (f := fun j =>
     (n.choose j : ℤ)*g^(n-j)*(α*((n:ℤ)-j)*D j))]
   simp only [Nat.cast_zero, mul_zero, zero_mul, sub_self, add_zero, Nat.add_sub_cancel]
   apply Finset.sum_congr rfl
   intro j hj
   have hjn := Finset.mem_range.mp hj
   have hC : (n.choose (j+1) : ℤ)*((j:ℤ)+1) = (n.choose j : ℤ)*((n:ℤ)-j) := by
     rw [← Int.ofNat_sub hjn.le]
     exact_mod_cast (Nat.choose_succ_right_eq n j)
   have he : n-j=(n-(j+1))+1 := by omega
   push_cast
   conv_rhs => rw [he, pow_succ]
   linear_combination α*g^(n-(j+1))*g*D j*hC
 unfold bt adjacent
 simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
 rw [shift, ← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro j _
 ring
noncomputable def geoBT (g : ℤ) (H : ℕ → ℤ) (n : ℕ) : ℤ :=
 ∑ j ∈ Finset.range n, (n.choose (j+1) : ℤ)*g^(n-1-j)*H j
lemma geoBT_succ (g : ℤ) (H : ℕ → ℤ) (n : ℕ) :
   geoBT g H (n+1) = g*geoBT g H n + bt g H n := by
 unfold geoBT bt
 simp only [Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.cast_add, add_mul, Finset.sum_add_distrib]
 rw [add_comm]
 congr 1
 rw [Finset.sum_range_succ (f := fun j => (n.choose (j+1) : ℤ)*g^(n-j)*H j)]
 simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero, zero_mul, add_zero, Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro j hj
 have hjn := Finset.mem_range.mp hj
 have he : n-j=(n-1-j)+1 := by omega
 rw [he,pow_succ]
 ring
end A329105
end
section
namespace A329105
open CartierResidue AddMonoidAlgebra
section Tensor
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
private noncomputable def leftEmbed : Laurent A →+* Laurent (A × B) :=
 AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.inl A B)
private noncomputable def rightEmbed : Laurent B →+* Laurent (A × B) :=
 AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.inr A B)
noncomputable def tensor (f : Laurent A) (g : Laurent B) : Laurent (A × B) :=
 leftEmbed f * rightEmbed g
lemma tensor_pow (f : Laurent A) (g : Laurent B) (k : ℕ) :
   tensor f g ^ k = tensor (f^k) (g^k) := by
 simp [tensor, mul_pow]
@[simp] lemma tensor_add_left (f g : Laurent A) (h : Laurent B) :
   tensor (f+g) h = tensor f h + tensor g h := by simp [tensor, add_mul]
@[simp] lemma tensor_add_right (f : Laurent A) (g h : Laurent B) :
   tensor f (g+h) = tensor f g + tensor f h := by simp [tensor, mul_add]
lemma tensor_coeff (f : Laurent A) (g : Laurent B) (a : A) (b : B) :
   (tensor f g).coeff (a,b) = f.coeff a * g.coeff b := by
 classical
 induction f using induction_single_add with
 | hs i c =>
   induction g using induction_single_add with
   | hs j d =>
     by_cases hi : i=a <;> by_cases hj : j=b <;>
       simp [tensor, leftEmbed, rightEmbed, mapDomain_single, single_mul_single,
         coeff_single, hi, hj]
   | ha f g hf hg => simp only [tensor_add_right, coeff_add, Finsupp.add_apply, hf, hg, mul_add]
 | ha f g hf hg => simp only [tensor_add_left, coeff_add, Finsupp.add_apply, hf, hg, add_mul]
end Tensor
noncomputable def shiftedTri (b c : ℤ) : Laurent ℤ :=
 LaurentPolynomial.T (-1) * (Polynomial.toLaurent
   (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c))
lemma shiftedTri_explicit (b c : ℤ) : shiftedTri b c =
   single 1 1 + single 0 b + single (-1) c := by
 simp only [shiftedTri, map_add, map_mul, Polynomial.toLaurent_X_pow,
   Polynomial.toLaurent_X, Polynomial.toLaurent_C, LaurentPolynomial.T, LaurentPolynomial.C,
   mul_add, single_mul_single]
 norm_num
lemma shiftedTri_moment (b c : ℤ) (k : ℕ) : (shiftedTri b c ^ k).coeff 0 = T k b c := by
 rw [shiftedTri, mul_pow, LaurentPolynomial.T_pow, ← map_pow]
 unfold LaurentPolynomial.T
 rw [coeff_single_mul_apply, one_mul]
 simp only [mul_neg, mul_one, neg_neg, add_zero, LaurentPolynomial.coeff_toLaurent]
 exact Finsupp.mapDomain_apply (Nat.castEmbedding (R := ℤ)).injective _ k
lemma shiftedTri_bound (b c e : ℤ) (h : (shiftedTri b c).coeff e ≠ 0) :
   e.natAbs ≤ 1 := by
 classical
 by_contra! hne
 have h1 : (1 : ℤ) ≠ e := by intro hh; subst e; simp at hne
 have h0 : (0 : ℤ) ≠ e := by intro hh; subst e; simp at hne
 have hm : (-1 : ℤ) ≠ e := by intro hh; subst e; simp at hne
 exact h (by simp only [shiftedTri_explicit, coeff_add, Finsupp.add_apply,
   coeff_single, Finsupp.single_apply, h1, h0, hm, if_false, add_zero])
@[simp] lemma const_coeff_off_zero {A : Type*} [AddCommGroup A] (z : ℤ) (e : A) (he : e ≠ 0) :
   (z : Laurent A).coeff e = 0 := by
 have h : ((1 : Laurent A).coeff e) = 0 := by
   change (single (0 : A) 1 : Laurent A).coeff e = 0
   simp [coeff_single, Ne.symm he]
 simpa only [mul_one, h, mul_zero] using coeff_int_mul (1 : Laurent A) z e
end A329105
end
section
namespace A329105
open CartierResidue AddMonoidAlgebra
def vertexWeight : XYZ →+ ℤ := xExp + yExp + zExp
noncomputable def cubeVertex (F : Laurent XYZ) (hF : InBox F 1)
   (hTop : F.coeff (1,1,1) = 1) : MonicVertex vertexWeight F :=
 MonicVertex.of_top vertexWeight F (1,1,1) hTop (by
   intro e he ht
   by_contra hn
   obtain ⟨hx,hy,hz⟩ := hF e hn
   change 3 ≤ e.1+e.2.1+e.2.2 at he
   have hx' : e.1 ≤ (e.1.natAbs : ℤ) := Int.le_natAbs
   have hy' : e.2.1 ≤ (e.2.1.natAbs : ℤ) := Int.le_natAbs
   have hz' : e.2.2 ≤ (e.2.2.natAbs : ℤ) := Int.le_natAbs
   exact ht (Prod.ext (by change e.1 = (1:ℤ); omega)
     (Prod.ext (by change e.2.1 = (1:ℤ); omega) (by change e.2.2 = (1:ℤ); omega))))
end A329105
end
section
namespace A329105
open CartierResidue AddMonoidAlgebra
lemma boxedAdd {H J : Laurent XYZ} (hH : InBox H 1) (hJ : InBox J 1) :
   InBox (H+J) 1 := by
 intro e he
 by_cases hh : H.coeff e = 0
 · apply hJ
   intro hj
   exact he (by simp only [coeff_add, Finsupp.add_apply, hh, hj, add_zero])
 · exact hH e hh
lemma boxedScalar (c : ℤ) : InBox (c : Laurent XYZ) 1 := by
 classical
 intro e he
 change (single (0 : XYZ) c : Laurent XYZ).coeff e ≠ 0 at he
 have h : e = 0 := by
   by_contra hn
   exact he (by simp only [coeff_single, Finsupp.single_apply, Ne.symm hn, if_false])
 subst e
 simp
end A329105
end
section
namespace A329105
open Polynomial CartierResidue AddMonoidAlgebra
open scoped BigOperators
private noncomputable def triP (b c : ℤ) : ℤ[X] := X^2+C b*X+C c
private lemma triP_coeff_succ (b c : ℤ) (n k : ℕ) :
   ((triP b c)^(n+1)).coeff k =
     (if 2≤ k then ((triP b c)^n).coeff (k-2) else 0)+
     b*(if 1≤ k then ((triP b c)^n).coeff (k-1) else 0)+c*((triP b c)^n).coeff k := by
 rw [pow_succ', triP, add_mul, add_mul, Polynomial.coeff_add, Polynomial.coeff_add, mul_assoc,
   coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', ← pow_one X, coeff_X_pow_mul']
def denseStep (b c : ℤ) (xs : List ℤ) : List ℤ :=
 List.ofFn fun k : Fin (xs.length+2) =>
   (if 2≤ k.val then xs[k.val-2]?.getD 0 else 0)+
   b*(if 1≤ k.val then xs[k.val-1]?.getD 0 else 0)+c*xs[k.val]?.getD 0
def denseRow (b c : ℤ) : ℕ → List ℤ
 | 0 => [1]
 | n+1 => denseStep b c (denseRow b c n)
lemma denseRow_length (b c : ℤ) (n : ℕ) : (denseRow b c n).length=2*n+1 := by
 induction n with
 | zero => rfl
 | succ n ih => simp only [denseRow,denseStep,List.length_ofFn,ih]; omega
private lemma denseRow_eq (b c : ℤ) (n k : ℕ) :
   (denseRow b c n)[k]?.getD 0 = ((triP b c)^n).coeff k := by
 induction n generalizing k with
 | zero => cases k <;> simp [denseRow, Polynomial.coeff_one]
 | succ n ih =>
   by_cases hk : k < (denseRow b c (n+1)).length
   · have h' : k < (denseRow b c n).length+2 := by
       simpa only [denseRow,denseStep,List.length_ofFn] using hk
     simp only [denseRow,denseStep,List.getElem?_ofFn,h',dif_pos,Option.getD_some,ih]
     exact (triP_coeff_succ b c n k).symm
   · rw [List.getElem?_eq_none (Nat.le_of_not_gt hk),Option.getD_none]
     symm
     apply Polynomial.coeff_eq_zero_of_natDegree_lt
     rw [denseRow_length] at hk
     have hd : (triP b c).natDegree ≤ 2 := by unfold triP; compute_degree!
     have hn : ((triP b c)^(n+1)).natDegree ≤ (n+1)*2 :=
       Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hd)
     omega
def fastDenseStep (b c : ℤ) (xs : List ℤ) : List ℤ :=
 (List.zipWith (fun x y => x+b*y) ([0,0]++xs) ([0]++xs++[0])).zipWith
   (fun x y => x+c*y) (xs++[0,0])
private lemma padded_entry (xs : List ℤ) (a b k : ℕ) (hk : k< a+xs.length+b) :
   (List.replicate a 0 ++ xs ++ List.replicate b 0)[k]? =
     some (if a≤ k then xs[k-a]?.getD 0 else 0) := by
 by_cases ha : a≤ k
 · by_cases hx : k< a+xs.length
   · have h' : k-a< xs.length := by omega
     simp [List.getElem?_append, h', Nat.not_lt_of_ge ha, ha]
   · have h' : xs.length≤ k-a := by omega
     have h'' : k-a-xs.length< b := by omega
     simp [List.getElem?_append, h', h'', ha]
 · have h' : k< a := by omega
   simp [List.getElem?_append, h', ha]
private lemma fastDenseStep_eq (b c : ℤ) (xs : List ℤ) : fastDenseStep b c xs = denseStep b c xs := by
 apply List.ext_getElem?
 intro k
 by_cases hk : k< xs.length+2
 · have h₁ := padded_entry xs 2 0 k (by omega)
   have h₂ := padded_entry xs 1 1 k (by omega)
   have h₀ := padded_entry xs 0 2 k (by omega)
   simp only [List.replicate, List.append_nil, List.nil_append, zero_le, ↓reduceIte, Nat.sub_zero] at h₁ h₂ h₀
   simp only [fastDenseStep,denseStep,List.getElem?_zipWith,List.getElem?_ofFn,hk,dif_pos]
   rw [h₁,h₂,h₀]
 · have h₁ : k ≥ (fastDenseStep b c xs).length := by
     simp [fastDenseStep,List.length_zipWith,Nat.add_comm,Nat.add_left_comm]
     omega
   have h₂ : k ≥ (denseStep b c xs).length := by simp only [denseStep,List.length_ofFn]; omega
   rw [List.getElem?_eq_none h₁,List.getElem?_eq_none h₂]
def fastDenseRow (b c : ℤ) : ℕ → List ℤ
 | 0 => [1]
 | n+1 => fastDenseStep b c (fastDenseRow b c n)
lemma fastDenseRow_eq (b c : ℤ) (n : ℕ) : fastDenseRow b c n = denseRow b c n := by
 induction n with
 | zero => rfl
 | succ n ih => rw [fastDenseRow, ih, fastDenseStep_eq, denseRow]
def fastTri (b c : ℤ) (n : ℕ) (e : ℤ) : ℤ :=
 if 0≤ e+n then (fastDenseRow b c n)[(e+n).toNat]?.getD 0 else 0
lemma shiftedTri_coeff_formula (b c : ℤ) (n : ℕ) (e : ℤ) :
   (shiftedTri b c ^ n).coeff e = fastTri b c n e := by
 rw [shiftedTri, mul_pow, LaurentPolynomial.T_pow, ← map_pow]
 unfold LaurentPolynomial.T
 rw [coeff_single_mul_apply, one_mul]
 simp only [mul_neg, mul_one, neg_neg, add_comm (n:ℤ) e]
 unfold fastTri
 split_ifs with h
 · rw [fastDenseRow_eq,denseRow_eq]
   have he : (((e+(n:ℤ)).toNat : ℕ) : ℤ)=e+n := Int.toNat_of_nonneg h
   rw [← he]
   rw [LaurentPolynomial.coeff_toLaurent]
   exact Finsupp.mapDomain_apply (Nat.castEmbedding (R := ℤ)).injective _ (e+n).toNat
 · by_contra hn
   have hs := Finsupp.mem_support_iff.mpr hn
   rw [LaurentPolynomial.support_coeff_toLaurent] at hs
   obtain ⟨k,_,hk⟩ := Finset.mem_map.mp hs
   change (k : ℤ) = e+n at hk
   omega
end A329105
end
section
namespace A329073.Tangent
noncomputable section
end
end A329073.Tangent
end
section
namespace A329105.CorrespondenceLocalization
noncomputable section
section Localize
end Localize
end
end A329105.CorrespondenceLocalization
end
section
namespace A329105.LocalizedDerivation
noncomputable section
end
end A329105.LocalizedDerivation
end
section
namespace A329105.LocalizedCoordinates
noncomputable section
end
end A329105.LocalizedCoordinates
end
section
namespace A329105.CorrespondenceDerivation
noncomputable section
end
end A329105.CorrespondenceDerivation
end
section
namespace A329105.LocalizedMoments
noncomputable section
end
end A329105.LocalizedMoments
end
section
namespace A329105.AlgebraicDiagonal
noncomputable section
end
end A329105.AlgebraicDiagonal
end
section
namespace A329105.MultipleMoments
noncomputable section
end
end A329105.MultipleMoments
end
section
namespace A329073.Seven
open A329105
open A329073.LaurentGraph
open Polynomial MomentPolynomials
noncomputable section
lemma small_units (p r : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hr : 0 < r) :
   IsUnit (2:ZMod (p^r)) ∧ IsUnit (3:ZMod (p^r)) ∧ IsUnit (5:ZMod (p^r)) := by
 have h (n : ℕ) (hn : 0 < n) (hn7 : n < 7) : IsUnit (n : ZMod (p^r)) :=
   (ZMod.isUnit_natCast_iff_not_dvd_pow hp hr).mpr (fun hd => by
     have := Nat.le_of_dvd hn hd
     omega)
 exact ⟨by simpa using h 2 (by norm_num) (by norm_num), by simpa using h 3 (by norm_num) (by norm_num),
   by simpa using h 5 (by norm_num) (by norm_num)⟩
end
end A329073.Seven
end
section
namespace A329073.Seven
open A329105
open A329073.LaurentGraph
open Polynomial MomentPolynomials ToricGraphMoment AddMonoidAlgebra FiniteMomentEvaluation
noncomputable section
lemma pure_hasse (hh : HasseTransport) (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hO : ¬ IsOrdinary p)
   (t : ZMod p) (ht : 5*t+1 = 0) : AtDiagonal t (p-2) := by
 unfold AtDiagonal
 rw [show p-2+2 = p by omega]
 have h0 : (numerator p).eval₂ (Int.castRingHom (ZMod p)) t = 0 := by
   have hz : ((FL:Torus (ZMod p))^(p-1)).coeff 0 = 0 := by
     unfold IsOrdinary at hO
     exact not_not.mp hO
   rw [A329073.Tangent.moment_at_neg t ht, hz, mul_zero]
 rw [eval₂_mul, h0, hh p hp h7 t ht h0]
 ring
end
end A329073.Seven
end
section
namespace A328786.Trinomial
open Polynomial
open OMA.S_oeis_a329073 (T)
lemma evenTerms (k : ℕ) (b c : ℤ) : T k b c =
   ∑ j ∈ Finset.range (k+1),
     if 2∣k-j then (k.choose j : ℤ)*b^j*c^((k-j)/2)*((k-j).choose ((k-j)/2):ℤ) else 0 := by
 have h : (X:ℤ[X])^2+C b*X+C c = C b*X+expand ℤ 2 (X+C c) := by
   simp only [map_add,expand_X,expand_C]
   ring
 rw [T,h,add_pow,finsetSum_coeff]
 apply Finset.sum_congr rfl
 intro j hj
 have hjk : j≤ k := by simpa using Finset.mem_range.mp hj
 have he : (C b*X)^j*(expand ℤ 2 (X+C c))^(k-j)*(k.choose j:ℤ[X]) =
     X^j*(C ((k.choose j:ℤ)*b^j)*expand ℤ 2 ((X+C c)^(k-j))) := by
   rw [mul_pow,map_pow,C_mul,C_pow,C_eq_natCast]; ring
 rw [he,coeff_X_pow_mul',if_pos hjk,coeff_C_mul,coeff_expand (by decide : 0<2)]
 split_ifs with h2
 · rw [coeff_X_add_C_pow, show k-j-(k-j)/2=(k-j)/2 by omega]
   ring
 · ring
end A328786.Trinomial
end
section
namespace A329073.Bridge3
open A329105 A329105.CartierResidue AddMonoidAlgebra
open A329073.LaurentGraph A329105.FiniteMomentEvaluation
noncomputable section
def L0 : Laurent XYZ :=
 tensor (shiftedTri (-4) 1) (tensor (shiftedTri (-1) (-1)) (shiftedTri (-1) (-1)))
private lemma tensor_single' {A B : Type*} [AddCommGroup A] [AddCommGroup B] (a : A) (b : B) (s t : ℤ) :
   tensor (single a s) (single b t) = single (a,b) (s*t) := by
 ext e
 rcases e with ⟨i,j⟩
 rw [tensor_coeff]
 classical
 by_cases h : a=i <;> by_cases l : b=j <;> simp [coeff_single,Prod.ext_iff,h,l]
lemma FL_eq : (FL : Torus ℤ) = L0 - 50 := by
 simp only [L0,shiftedTri_explicit,tensor_add_left,tensor_add_right,
   tensor_single',FL,XPoly,BPoly,if_true,Bool.false_eq_true,if_false,neg_add,sub_eq_add_neg,add_mul,mul_add,
   neg_mul,mul_neg,one_mul,mul_one,single_mul_single,Prod.mk_add_mk]
 have h4 : (4:Torus ℤ)=single 0 4 := rfl
 have h50 : (50:Torus ℤ)=single 0 50 := rfl
 simp only [h4,h50,add_mul,mul_add,neg_mul,mul_neg,single_mul_single,Prod.mk_add_mk,←single_neg]
 norm_num
 abel
lemma FL_eq' : (FL : Torus ℤ) = L0 + ((-50 : ℤ) : Laurent XYZ) := by
 rw [FL_eq]; push_cast; ring
private lemma T_neg (k : ℕ) (b c : ℤ) :
   OMA.S_oeis_a329073.T k (-b) c = (-1)^k*OMA.S_oeis_a329073.T k b c := by
 change OMA.S_oeis_a329073.T k (-b) c=(-1)^k*OMA.S_oeis_a329073.T k b c
 rw [A328786.Trinomial.evenTerms,A328786.Trinomial.evenTerms,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro j hj
 have h : j≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
 split_ifs with he
 · obtain ⟨q,hq⟩ := he
   have hk : k=j+2*q := by omega
   have hm : (-1:ℤ)^k=(-1:ℤ)^j := by rw [hk,pow_add,pow_mul]; norm_num
   rw [hm,neg_pow]
   ring
 · simp
lemma L0_moment (k : ℕ) : (L0^k).coeff 0 = (-1)^k * OMA.S_oeis_a329073.U k := by
 change (L0^k).coeff (0,(0,0)) = _
 rw [L0,tensor_pow,tensor_coeff,tensor_pow,tensor_coeff]
 simp only [shiftedTri_moment]
 have h4 : A329105.T k (-4) 1 = (-1)^k * OMA.S_oeis_a329073.T k 4 1 := T_neg k 4 1
 have h1 : A329105.T k (-1) (-1) = (-1)^k * OMA.S_oeis_a329073.T k 1 (-1) := T_neg k 1 (-1)
 rw [h4, h1, OMA.S_oeis_a329073.U]
 have h : (-1:ℤ)^k * (-1)^k = 1 := by rw [← mul_pow]; norm_num
 linear_combination ((-1:ℤ)^k * OMA.S_oeis_a329073.T k 4 1 * OMA.S_oeis_a329073.T k 1 (-1)^2) * h
lemma L0_box : InBox L0 1 := by
 rintro ⟨x,y,z⟩ hs
 rw [L0, tensor_coeff, tensor_coeff] at hs
 exact ⟨shiftedTri_bound (-4) 1 x (left_ne_zero_of_mul hs),
   shiftedTri_bound (-1) (-1) y (left_ne_zero_of_mul (right_ne_zero_of_mul hs)),
   shiftedTri_bound (-1) (-1) z (right_ne_zero_of_mul (right_ne_zero_of_mul hs))⟩
lemma FL_box : InBox (FL : Torus ℤ) 1 := by
 rw [FL_eq']
 exact boxedAdd L0_box (boxedScalar (-50))
lemma UP_box : InBox (A329073.Certificate.UP : Torus ℤ) 1 := by
 have h : (A329073.Certificate.UP : Torus ℤ) =
     ((27:ℤ):Laurent XYZ) * (FL : Torus ℤ) + ((2000:ℤ):Laurent XYZ) := by
   rw [A329073.Certificate.UP]; push_cast; ring
 rw [h]
 exact boxedAdd (FL_box.const_mul 27) (boxedScalar 2000)
def calcFL (n : ℕ) (e : XYZ) : ℤ :=
 ∑ k ∈ Finset.range (n+1), (n.choose k : ℤ)*(-50)^(n-k)*
   fastTri (-4) 1 k e.1*fastTri (-1) (-1) k e.2.1*fastTri (-1) (-1) k e.2.2
lemma calcFL_eq (n : ℕ) (e : XYZ) : ((FL : Torus ℤ)^n).coeff e = calcFL n e := by
 rw [FL_eq', add_pow, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, calcFL]
 apply Finset.sum_congr rfl
 intro k _
 have he : L0^k * ((-50:ℤ):Laurent XYZ)^(n-k) * (n.choose k : Laurent XYZ) =
     ((((n.choose k : ℤ)*(-50)^(n-k)) : ℤ) : Laurent XYZ) * L0^k := by
   push_cast
   ring
 rw [he,coeff_int_mul]
 rcases e with ⟨x,y,z⟩
 rw [L0,tensor_pow,tensor_coeff,tensor_pow,tensor_coeff]
 simp only [shiftedTri_coeff_formula, mul_assoc]
end
end A329073.Bridge3
end
section
namespace A329073.Bridge3
open A329105 A329105.CartierResidue AddMonoidAlgebra
open A329073.LaurentGraph A329073.Certificate A329105.FiniteMomentEvaluation
noncomputable section
def D3 (k : ℕ) : ℤ := ((FL : Torus ℤ)^k).coeff 0
def c3 (k : ℕ) : ℤ := (-1)^k * OMA.S_oeis_a329073.U k
def S3 (n : ℕ) : ℤ := ∑ k ∈ Finset.range n, 50^(n-1-k)*((40*k+13)*c3 k)
lemma catalogue_eq (n : ℕ) :
   ∑ k ∈ Finset.range n, (40 * (k : ℤ) + 13) * (-1) ^ k * 50 ^ (n - 1 - k) * OMA.S_oeis_a329073.U k =
     S3 n := by
 unfold S3 c3
 apply Finset.sum_congr rfl
 intro k _
 ring
lemma bt_D (k : ℕ) : bt 50 D3 k = c3 k := by
 have h : L0 = (FL : Torus ℤ) + ((50:ℤ):Laurent XYZ) := by rw [FL_eq]; push_cast; ring
 rw [c3, ← L0_moment, h, add_pow, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, bt]
 apply Finset.sum_congr rfl
 intro j _
 have hj : (FL : Torus ℤ)^j * ((50:ℤ):Laurent XYZ)^(k-j) * (k.choose j : Laurent XYZ) =
     ((((k.choose j : ℤ)*50^(k-j)) : ℤ) : Laurent XYZ) * (FL : Torus ℤ)^j := by
   push_cast
   ring
 rw [hj,coeff_int_mul,D3]
lemma S_as_geo (n : ℕ) : S3 n = geoBT 50 (adjacent 50 40 13 D3) n := by
 induction n with
 | zero => simp [S3,geoBT]
 | succ n ih =>
   rw [geoBT_succ,← ih,bt_weighted,bt_D]
   unfold S3
   rw [Finset.sum_range_succ,Finset.mul_sum]
   simp only [Nat.succ_sub_one,Nat.sub_self,pow_zero,one_mul]
   congr 1
   apply Finset.sum_congr rfl
   intro j hj
   have hl := Finset.mem_range.mp hj
   rw [show n-j=(n-1-j)+1 by omega,pow_succ]
   ring
lemma shifted (k : ℕ) :
   adjacent 50 40 13 D3 (k+1)+((FL : Torus ℤ)^k*UP).coeff 0 =
     ((k:ℤ)+2)*(40*D3 (k+1)+40*50*D3 k) := by
 have h : (FL : Torus ℤ)^k*UP =
     ((27:ℤ):Laurent XYZ)*(FL : Torus ℤ)^(k+1)+((2000:ℤ):Laurent XYZ)*(FL : Torus ℤ)^k := by
   rw [UP]
   push_cast
   rw [pow_succ]
   ring
 rw [h,coeff_add,Finsupp.add_apply,coeff_int_mul,coeff_int_mul]
 simp only [adjacent,Nat.add_sub_cancel,Nat.cast_succ,D3]
 ring
lemma geo_dvd (g : ℤ) (D3 E : ℕ → ℤ) (p r n : ℕ) (hp : p.Prime) (hn : p^r ∣ n)
   (hshift : ∀ k, adjacent g 40 13 D3 (k+1)+E k =
     ((k:ℤ)+2)*(40*D3 (k+1)+40*g*D3 k))
   (hLocal : ∀ s k : ℕ, p^s ∣ k+2 → (p:ℤ)^s ∣ E k) :
   (p:ℤ)^r ∣ geoBT g (adjacent g 40 13 D3) n := by
 rw [geoBT]
 apply Finset.dvd_sum
 intro j hj
 let d := (p^r).gcd (j+1)
 have hjn := Finset.mem_range.mp hj
 have hc : n * (n-1).choose j = n.choose (j+1)*(j+1) := by
   obtain ⟨i,rfl⟩ : ∃ i, n=i+1 := ⟨n-1,by omega⟩
   simpa using Nat.add_one_mul_choose_eq i j
 have ht : p^r ∣ n.choose (j+1)*d := by
   have h1 : p^r ∣ n.choose (j+1)*(p^r) := dvd_mul_left _ _
   have h2 : p^r ∣ n.choose (j+1)*(j+1) := hc ▸ hn.trans (dvd_mul_right _ _)
   simpa only [d,Nat.gcd_mul_left] using Nat.dvd_gcd h1 h2
 obtain ⟨s,_,he⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p^r) (j+1))
 have hd : (d:ℤ) ∣ (j:ℤ)+1 := by exact_mod_cast Nat.gcd_dvd_right (p^r) (j+1)
 have hdj : (d:ℤ) ∣ adjacent g 40 13 D3 j := by
   cases j with
   | zero => have hd1 : d=1 := Nat.dvd_one.mp (Nat.gcd_dvd_right (p^r) (0+1)); simp [hd1]
   | succ k =>
     have hn' : p^s ∣ k+2 := he ▸ Nat.gcd_dvd_right (p^r) (k+1+1)
     have hm : (d:ℤ) ∣ E k := by
       change ((p^r).gcd (k+1+1) : ℤ) ∣ _
       rw [he,Nat.cast_pow]
       exact hLocal s k hn'
     have hh := hd.trans (dvd_mul_right ((k:ℤ)+1+1) (40*D3 (k+1)+40*g*D3 k))
     rw [show (k:ℤ)+1+1=(k:ℤ)+2 by ring, ← hshift k] at hh
     simpa only [add_sub_cancel_right] using dvd_sub hh hm
 have hm := (show (p:ℤ)^r ∣ (n.choose (j+1):ℤ)*(d:ℤ) by exact_mod_cast ht).trans
   (mul_dvd_mul (dvd_refl (n.choose (j+1):ℤ)) hdj)
 simpa only [mul_assoc, mul_comm, mul_left_comm] using dvd_mul_of_dvd_left hm (g^(n-1-j))
lemma numerator_dvd (p r n : ℕ) (hp : p.Prime) (hn : p^r ∣ n)
   (hLocal : ∀ s k : ℕ, p^s ∣ k+2 → (p:ℤ)^s ∣ ((FL : Torus ℤ)^k*UP).coeff 0) :
   (p:ℤ)^r ∣ S3 n := by
 rw [S_as_geo]
 exact geo_dvd 50 D3 (fun k => ((FL : Torus ℤ)^k*UP).coeff 0) p r n hp hn shifted hLocal
end
end A329073.Bridge3
end
section
namespace A329073.Seven
open A329105 A329105.CartierResidue
open A329073.LaurentGraph A329073.Certificate
open Polynomial MomentPolynomials AddMonoidAlgebra FiniteMomentEvaluation
noncomputable section
private lemma hchar7 {m k : ℕ} (h : m∣k+2) : (k+2:ZMod m)=0 := by
 obtain ⟨z,hz⟩ := h
 simpa only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul,ZMod.natCast_self,zero_mul] using
   congrArg (fun n : ℕ => (n:ZMod m)) hz
private lemma chart7 {R : Type} [CommRing R] (h : IsUnit (5:R)) : ∃ t : R, 5*t+1=0 := by
 let u := h.unit
 have he : (u:R)=5 := h.unit_spec
 refine ⟨-↑u⁻¹,?_⟩
 rw [mul_neg,←he,←Units.val_mul,mul_inv_cancel,Units.val_one,neg_add_cancel]
private lemma diagonal_zero7 {R : Type} [CommRing R] (t : R) (ht : 5*t+1=0) (k : ℕ)
   (hz : (k+2:R)=0) (hc : AtDiagonal t k) : ((FL^k*WP):Torus R).coeff 0=0 := by
 have htU : IsUnit t := isUnit_of_mul_isUnit_right (show IsUnit (5*t) by
   rw [show (5:R)*t = -1 by linear_combination ht]; exact isUnit_one.neg)
 have he := A329073.Tangent.weighted_at_neg t ht k hz
 unfold AtDiagonal at hc
 have h0 : (-t^4)^k*((FL^k*WP):Torus R).coeff 0=(-t^4)^k*0 := by
   linear_combination he-3125*hc
 exact ((htU.pow 4).neg.pow k).mul_left_cancel h0
private lemma cube_vanish7 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hO : ¬ IsOrdinary p)
   (hc : ∀ t : ZMod p, 5*t+1=0 → AtDiagonal t (p-2)) (H : Laurent CartierResidue.XYZ) (hH : InBox H 1) :
   (p:ℤ) ∣ ((FL:Torus ℤ)^(p-2)*H).coeff 0 := by
 haveI : Fact p.Prime := ⟨hp⟩
 obtain ⟨h2,h3,h5⟩ := small_units p 1 hp h7 one_pos
 rw [pow_one] at h2 h3 h5
 obtain ⟨t,ht⟩ := chart7 h5
 have hz : ((p-2:ℕ)+2 : ZMod p) = 0 := hchar7 (show p ∣ (p-2)+2 by rw [show p-2+2=p by omega])
 have hW := diagonal_zero7 t ht (p-2) hz (hc t ht)
 have hF : ((FL:Torus (ZMod p))^(p-2)*FL).coeff 0 = 0 := by
   rw [←pow_succ,show p-2+1 = p-1 by omega]
   exact Classical.not_not.mp hO
 have hrow (r : A329073.RowCertificate.Row) (hr : A329073.RowCertificate.valid r = true) (a b c : ℤ)
     (ht : r.target = mono a b c 1) (hm : IsUnit ((r.multiplier:ℤ) : ZMod p)) :
     (((FL:Torus (ZMod p))^(p-2)*single (a,b,c) 1)).coeff 0 = 0 := by
   have hE := row_identity_base (A:=ZMod p) (p-2) hz h2 r hr (single (a,b,c) 1) (by
     intro B _ i x y hx hy
     simp only [ht,value_mono,mapRingHom_single,map_one,Int.cast_one])
   apply hm.mul_left_cancel
   refine hE.trans ?_
   exact (congrArg₂ (fun u v => (r.f:ZMod p)*u+(r.w:ZMod p)*v) hF hW).trans (by ring)
 have u240 : IsUnit ((240000:ℤ):ZMod p) := by
   convert ((h2.pow 7).mul h3).mul (h5.pow 4) using 1
   norm_num
 have u80 : IsUnit ((80000:ℤ):ZMod p) := by
   convert (h2.pow 7).mul (h5.pow 4) using 1
   norm_num
 have hcube : ∀ a b c : ℤ, 0≤ a → a≤ 1 → 0≤ c → c≤ b → b≤ 1 →
     (((FL:Torus (ZMod p))^(p-2)*single (a,b,c) 1)).coeff 0 = 0 := by
   intro a b c ha ha' hc0 hb hb'
   have hb0 : 0≤ b := by omega
   have hc1 : c≤ 1 := by omega
   interval_cases a <;> interval_cases b <;> interval_cases c
   all_goals try omega
   all_goals first
   | exact hrow A329073.Rows.cube000 A329073.Rows.cube000_valid _ _ _ rfl u240
   | exact hrow A329073.Rows.cube010 A329073.Rows.cube010_valid _ _ _ rfl u80
   | exact hrow A329073.Rows.cube011 A329073.Rows.cube011_valid _ _ _ rfl u80
   | exact hrow A329073.Rows.cube100 A329073.Rows.cube100_valid _ _ _ rfl u240
   | exact hrow A329073.Rows.cube110 A329073.Rows.cube110_valid _ _ _ rfl u80
   | exact hrow A329073.Rows.cube111 A329073.Rows.cube111_valid _ _ _ rfl u240
 have hmod := A329073.LaurentSymmetry.cube_moment (R:=ZMod p) (-1) (by simp) (p-2) hcube
   (mapRingHom _ (Int.castRingHom (ZMod p)) H) (by
     intro e he
     apply hH e
     intro h0
     apply he
     rw [AddMonoidAlgebra.coeff_mapRingHom,h0,map_zero])
 have key : (Int.castRingHom (ZMod p)) (((FL:Torus ℤ)^(p-2)*H).coeff 0) = 0 :=
   (map_ct (Int.castRingHom (ZMod p)) (p-2) H).trans hmod
 rw [eq_intCast] at key
 exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp key
private def vertexFL7 : MonicVertex vertexWeight (FL:Torus ℤ) :=
 cubeVertex FL A329073.Bridge3.FL_box (by
   rw [←pow_one (FL:Torus ℤ),A329073.Bridge3.calcFL_eq]
   decide +kernel)
private lemma hasse_lift7 (p r k : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hk : p^r ∣ k+2)
   (hzero : ∀ H, InBox H 1 → (p:ℤ) ∣ ((FL:Torus ℤ)^(p-2)*H).coeff 0) :
   (p:ℤ)^r ∣ ((FL:Torus ℤ)^k*UP).coeff 0 :=
 dvd_const_of_cartier p r k hp hk FL UP (pole vertexFL7 2 UP)
   (cartier_of_cube_vanishing vertexFL7 p hp (by omega) A329073.Bridge3.FL_box hzero UP
     A329073.Bridge3.UP_box r)
   (fun e => by rw [act_pole,sub_self]; exact dvd_zero _)
lemma local_hasse (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hO : ¬ IsOrdinary p)
   (hd : ∀ t : ZMod p, 5*t+1=0 → AtDiagonal t (p-2)) :
   ∀ s k : ℕ, p^s ∣ k+2 → (p:ℤ)^s ∣ ((FL:Torus ℤ)^k*UP).coeff 0 := by
 intro s k hk
 rcases Nat.eq_zero_or_pos s with hs | hs
 · simp [hs]
 exact hasse_lift7 p s k hp h7 hk (cube_vanish7 p hp h7 hO hd)
end
end A329073.Seven
end
section
namespace A329073.Seven
open A329105 A329105.CartierResidue AddMonoidAlgebra
open A329073.LaurentGraph A329105.FiniteMomentEvaluation
noncomputable section
lemma choose_pred_cast (p : ℕ) (hp : p.Prime) :
   ∀ j, j < p → (((p-1).choose j : ℕ) : ZMod p) = (-1)^j := by
 intro j
 induction j with
 | zero => intro _; simp
 | succ j ih =>
   intro hj
   have hc : p.choose (j+1) = (p-1).choose j + (p-1).choose (j+1) := by
     have h : ((p-1)+1).choose (j+1) = (p-1).choose j + (p-1).choose (j+1) :=
       Nat.choose_succ_succ (p-1) j
     rwa [show p-1+1 = p by omega] at h
   have hd : ((p.choose (j+1) : ℕ) : ZMod p) = 0 :=
     (ZMod.natCast_eq_zero_iff _ p).mpr (hp.dvd_choose_self (by omega) hj)
   rw [hc, Nat.cast_add, ih (by omega)] at hd
   have hn : ((p-1).choose (j+1) : ZMod p) = -(-1)^j := by linear_combination hd
   rw [hn, pow_succ]
   ring
lemma ct_expand (n : ℕ) : ((FL : Torus ℤ)^n).coeff 0 =
   ∑ j ∈ Finset.range (n+1), (n.choose j : ℤ)*(-50)^(n-j)*((-1)^j*OMA.S_oeis_a329073.U j) := by
 rw [A329073.Bridge3.FL_eq', add_pow, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
 apply Finset.sum_congr rfl
 intro j _
 have hj : A329073.Bridge3.L0^j * ((-50:ℤ):Laurent XYZ)^(n-j) * (n.choose j : Laurent XYZ) =
     ((((n.choose j : ℤ)*(-50)^(n-j)) : ℤ) : Laurent XYZ) * A329073.Bridge3.L0^j := by
   push_cast
   ring
 rw [hj, coeff_int_mul, A329073.Bridge3.L0_moment]
lemma ordinary_iff (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) : IsOrdinary p ↔
   ¬ (p:ℤ) ∣ ∑ k ∈ Finset.range p, (-1)^k*50^(p-1-k)*OMA.S_oeis_a329073.U k := by
 haveI : Fact p.Prime := ⟨hp⟩
 have hodd : (-1:ZMod p)^(p-1) = 1 := by
   obtain ⟨m, hm⟩ := hp.eq_two_or_odd'.resolve_left (by omega)
   rw [show p-1 = 2*m by omega, pow_mul]
   norm_num
 have hmap : ((FL:Torus (ZMod p))^(p-1)).coeff 0 =
     ((((FL:Torus ℤ)^(p-1)).coeff 0 : ℤ) : ZMod p) := by
   have h : (Int.castRingHom (ZMod p)) (((FL:Torus ℤ)^(p-1)*1).coeff 0) =
       ((FL:Torus (ZMod p))^(p-1)*mapRingHom _ (Int.castRingHom (ZMod p)) 1).coeff 0 :=
     A329073.Certificate.map_ct (Int.castRingHom (ZMod p)) (p-1) (1:Torus ℤ)
   rw [map_one, mul_one, mul_one, eq_intCast] at h
   exact h.symm
 have hsum : ((((FL:Torus ℤ)^(p-1)).coeff 0 : ℤ) : ZMod p) =
     (((∑ k ∈ Finset.range p, (-1)^k*50^(p-1-k)*OMA.S_oeis_a329073.U k : ℤ)) : ZMod p) := by
   rw [ct_expand, show p-1+1 = p by omega]
   push_cast
   apply Finset.sum_congr rfl
   intro j hj
   have hjp := Finset.mem_range.mp hj
   have e : (-1:ZMod p)^j * (-1)^(p-1-j) = 1 := by
     rw [← pow_add, show j + (p-1-j) = p-1 by omega, hodd]
   rw [choose_pred_cast p hp j hjp, neg_pow (50:ZMod p)]
   linear_combination ((-1:ZMod p)^j*50^(p-1-j)*(OMA.S_oeis_a329073.U j : ZMod p))*e
 unfold IsOrdinary
 rw [hmap, hsum, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
end
end A329073.Seven
end
section
namespace A329073.Final7
lemma hasse_part : ∀ n p r : ℕ, p.Prime → 7 ≤ p →
   (p : ℤ) ∣ ∑ k ∈ Finset.range p, (-1) ^ k * 50 ^ (p - 1 - k) * OMA.S_oeis_a329073.U k →
   p ^ r ∣ n → (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n,
     (40 * (k : ℤ) + 13) * (-1) ^ k * 50 ^ (n - 1 - k) * OMA.S_oeis_a329073.U k := by
 intro n p r hp h7 hd hn
 have hO : ¬ A329073.Seven.IsOrdinary p := fun h =>
   ((A329073.Seven.ordinary_iff p hp (by omega)).mp h) hd
 rw [A329073.Bridge3.catalogue_eq]
 exact A329073.Bridge3.numerator_dvd p r n hp hn (A329073.Seven.local_hasse p hp h7 hO
   (A329073.Seven.pure_hasse A329073.HasseP.hasse_transport p hp h7 hO))
end A329073.Final7
end
theorem OMA.solution : OMA.R_oeis_a329073_R1_H1_R1_H2_R1.H2 := A329073.Final7.hasse_part
