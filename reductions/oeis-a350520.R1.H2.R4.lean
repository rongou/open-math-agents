import OMAReductions.R_oeis_a350520_R1
import Mathlib

/-!
For q a power of two write each input as X^q plus a tail. For a monomial of
exponent m = w v with v odd and w a power of two, the degree of its difference
at two monic degree-q inputs separated in degree b is q(m-w)+wb.
At an adjacent odd exponent the competing degree is q(m-2)+b.
For w at least four these two degrees cannot tie, since w-1 is odd and
coprime to q. Formal differentiation separately rules out a difference
of degree m-1. The remaining degree estimates give the two residual cases.
-/
namespace OMA.R_oeis_a350520_R1_H2_R4
open Polynomial
open OMA.R_oeis_a350520_R1

private abbrev Poly := (ZMod 2)[X]

private theorem comp_bound {r f g : Poly} {q m : ℕ} (hf : f.natDegree=q)
    (hg : g.natDegree=q) (hr : r.natDegree ≤ m) :
    (r.comp f-r.comp g).natDegree ≤ q*(m-1)+(f-g).natDegree := by
  have expandAt (u : Poly) : r.comp u = ∑ i ∈ Finset.range (m+1), C (r.coeff i)*u^i := by
    conv_lhs => lhs; rw [r.as_sum_range_C_mul_X_pow' (show r.natDegree < m+1 by omega)]
    simp
  rw [expandAt,expandAt,←Finset.sum_sub_distrib]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [←mul_sub]
  apply (natDegree_mul_le ..).trans
  simp only [natDegree_C,zero_add]
  apply (powerSubBound hf hg i).trans
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  have := Finset.mem_range.mp hi
  omega

private theorem two_scale {f g : Poly} {m q : ℕ} (hf : IsMonicOfDegree f q)
    (hg : IsMonicOfDegree g q) (hne : f ≠ g) (hm : m%4=2) :
    (f^m-g^m).natDegree=q*(m-2)+2*(f-g).natDegree := by
  obtain ⟨v,hv⟩ : ∃ v, m=v*2 ∧ Odd v := by
    refine ⟨m/2,by omega,⟨m/4,by omega⟩⟩
  obtain ⟨hvm,hvo⟩ := hv
  have hx : f^m-g^m=(f^v-g^v)^2 := by
    rw [hvm,pow_mul,pow_mul]
    exact (sub_pow_char _ _).symm
  have a := powerSubOdd hf hg hvo hne
  have b := powerSubBound hf.1 hg.1 v
  have c : (f^v-g^v).natDegree=q*(v-1)+(f-g).natDegree := by omega
  rw [hx,natDegree_pow,c,show m-2=(v-1)*2 by omega]
  ring

private theorem odd_scale {f g : Poly} {q m : ℕ} (hf : IsMonicOfDegree f q)
    (hg : IsMonicOfDegree g q) (hne : f ≠ g) (hm : Odd m) :
    (f^m-g^m).natDegree=q*(m-1)+(f-g).natDegree :=
  (powerSubBound hf.1 hg.1 m).antisymm (powerSubOdd hf hg hm hne)

private theorem regular_scale {r f g : Poly} {q m w : ℕ} (hr : IsMonicOfDegree r m)
    (hf : IsMonicOfDegree f q) (hg : IsMonicOfDegree g q) (hq : 0 < q) (hm : 2 < m)
    (hw : (w=1 ∧ Odd m) ∨ (w=2 ∧ m%4=2)) (hne : f≠g) :
    (r.comp f-r.comp g).natDegree ≤ q*(m-w)+w*(f-g).natDegree ∧
    (0 < (f-g).natDegree → (r.comp f-r.comp g).natDegree = q*(m-w)+w*(f-g).natDegree) := by
  obtain ⟨t,hrt,ht⟩ := hr.exists_natDegree_lt (by omega)
  have htop : (f^m-g^m).natDegree=q*(m-w)+w*(f-g).natDegree := by
    rcases hw with ⟨rfl,h⟩|⟨rfl,h⟩
    · simpa using odd_scale hf hg hne h
    · exact two_scale hf hg hne h
  have hid : r.comp f-r.comp g=(f^m-g^m)+(t.comp f-t.comp g) := by
    rw [hrt]; simp;ring
  have hlow := comp_bound hf.1 hg.1 (m:=m-1) (r:=t) (by omega)
  have sub : m-1-1=m-2 := by omega
  rw [sub] at hlow
  have hstep : q*(m-1)=q*(m-2)+q := by
    rw [show m-1=(m-2)+1 by omega,Nat.mul_succ]
  rw [hid]
  constructor
  · apply (natDegree_add_le ..).trans
    apply max_le htop.le
    rcases hw with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp only [one_mul,two_mul] at * <;> omega
  · intro hpos
    rw [natDegree_add_eq_left_of_natDegree_lt,htop]
    rw [htop]
    rcases hw with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp only [one_mul,two_mul] at * <;> omega

private theorem frob_comp (k : ℕ) (p : Poly) : p.comp (X^(2^k))=p^(2^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_mul,pow_mul]
    calc
      p.comp ((X^(2^k))^2) = (p.comp (X^(2^k))).comp (X^2) := by
        rw [comp_assoc,pow_comp,X_comp,←pow_mul,←pow_mul,Nat.mul_comm 2]
      _ = _ := by rw [ih];exact expand_as_square _

private theorem collision_balance {k : ℕ} {f g r s : Poly}
    (hfr : f=X^(2^k)+r) (hgs : g=X^(2^k)+s) (hc : f.comp f=g.comp g) :
    r.comp f-r.comp g = (f-g).comp g-(f-g).comp (X^(2^k)) := by
  have h {u v : Poly} (eq : u=X^(2^k)+v) : u.comp u=u^(2^k)+v.comp u := by
    conv_lhs => lhs; rw [eq]
    simp
  have hd : f-g=r-s := by rw [hfr,hgs];ring
  have hcmp : (f-g).comp g=r.comp g-s.comp g := by rw [hd,sub_comp]
  rw [h hfr,h hgs] at hc
  calc
    r.comp f-r.comp g = -((f-g).comp g)-(f-g).comp (X^(2^k)) := by
      rw [hcmp,frob_comp,sub_pow_char_pow]
      linear_combination hc
    _ = _ := by rw [CharTwo.neg_eq]

private theorem window_lt {q m b l w : ℕ} (hm : 2 < m) (hb : b < m)
    (hl : l ≤ m) (hmq : m < q) (hw : w=1 ∨ w=2) :
    q*(b-1)+l < q*(m-w)+w*b := by
  rcases hw with rfl|rfl
  · have hle := Nat.mul_le_mul_left q (show b-1 ≤ m-2 by omega)
    rw [show m-1=(m-2)+1 by omega,Nat.mul_succ]
    omega
  · by_cases hb' : b=m-1
    · have hle := Nat.mul_le_mul_left q (show b-1 ≤ m-2 by omega)
      omega
    · have hle := Nat.mul_le_mul_left q (show b-1 ≤ m-3 by omega)
      rw [show m-2=(m-3)+1 by omega,Nat.mul_succ]
      omega

private theorem oriented_regular {k : ℕ} {f g r s : Poly}
    (hf : IsMonicOfDegree f (2^k)) (hg : IsMonicOfDegree g (2^k))
    (hfr : f=X^(2^k)+r) (hgs : g=X^(2^k)+s) (hc : f.comp f=g.comp g)
    (hsr : s.natDegree ≤ r.natDegree) (hrq : r.natDegree < 2^k)
    (hm : 2 < r.natDegree) (hm4 : ¬ 4 ∣ r.natDegree) :
    (f-g).natDegree=0 := by
  let q := 2^k
  let m := r.natDegree
  let l := s.natDegree
  let b := (f-g).natDegree
  have hq : 0 < q := by dsimp [q]; positivity
  have hr : IsMonicOfDegree r m := ⟨rfl,P_monic _ (by intro he; simp [he] at hm)⟩
  have hd : f-g=r-s := by rw [hfr,hgs];ring
  have hsg : (g-X^q).natDegree=l := by rw [hgs];simp [q,l]
  have hY : IsMonicOfDegree (X^q : Poly) q := ⟨natDegree_X_pow _,monic_X_pow _⟩
  have hbal := congrArg Polynomial.natDegree (collision_balance hfr hgs hc)
  by_contra hzero
  have hb : 0 < b := Nat.pos_of_ne_zero hzero
  have hfg : f ≠ g := by rintro rfl;simp at hzero
  have hbm : b ≤ m := by
    change (f-g).natDegree ≤ _
    rw [hd]
    exact (natDegree_sub_le ..).trans (max_le le_rfl hsr)
  obtain ⟨w,hw⟩ : ∃ w : ℕ, (w=1 ∧ Odd m) ∨ (w=2 ∧ m%4=2) := by
    change ¬4 ∣ m at hm4
    by_cases ho : Odd m
    · exact ⟨1,Or.inl ⟨rfl,ho⟩⟩
    · exact ⟨2,Or.inr ⟨rfl,by rw [Nat.odd_iff] at ho;omega⟩⟩
  have hw12 := hw.imp And.left And.left
  have e := (regular_scale hr hf hg hq hm hw hfg).2 hb
  change _=q*(m-w)+w*b at e
  rw [e] at hbal
  by_cases hsmall : b < m
  · have hu := comp_bound hg.1 hY.1 (r:=f-g) (m:=b) le_rfl
    rw [hsg] at hu
    exact (window_lt hm hsmall hsr hrq hw12).not_ge (hbal.le.trans hu)
  · have hbm' : b=m := by omega
    have hlm : l < m := by
      by_contra! h
      have he : l=m := le_antisymm hsr h
      have hs : IsMonicOfDegree s m := ⟨he,P_monic _ (by
        intro hz; simp [l,hz] at he;omega)⟩
      have := hr.natDegree_sub_lt (by omega) hs
      rw [←hd] at this
      exact hsmall this
    have hdM : IsMonicOfDegree (f-g) m := ⟨hbm',P_monic _ (sub_ne_zero.mpr hfg)⟩
    have upper : ((f-g).comp g-(f-g).comp (X^q)).natDegree ≤ q*(m-w)+w*l := by
      by_cases he : g=(X^q : Poly)
      · rw [he];simp
      · have hu := (regular_scale hdM hg hY hq hm hw he).1
        simpa only [hsg] using hu
    have := hbal.le.trans upper
    rcases hw12 with rfl|rfl <;> omega

private theorem shift_same {k : ℕ} {f g r s : Poly}
    (hfr : f=X^(2^k)+r) (hgs : g=X^(2^k)+s) (hc : f.comp f=g.comp g) :
    r.comp f-r.comp (X^(2^k))=s.comp g-s.comp (X^(2^k)) := by
  have hfrob (u : Poly) : u.comp (X^(2^k)) = u^(2^k) := frob_comp k u
  have he (u v : Poly) (hu : u=X^(2^k)+v) : u.comp u=u^(2^k)+v.comp u := by
    conv_lhs => lhs;rw [hu]
    simp
  rw [he f r hfr,he g s hgs] at hc
  have hy (u v : Poly) (eq : u=X^(2^k)+v) : u^(2^k)=(X^(2^k))^(2^k)+v.comp (X^(2^k)) := by
    rw [eq,add_pow_char_pow,hfrob]
  rw [hy f r hfr,hy g s hgs] at hc
  have h' := add_left_cancel (show (X^(2^k))^(2^k)+(r.comp _+r.comp f)=_ by
    simpa only [add_assoc] using hc)
  rw [CharTwo.sub_eq_add,CharTwo.sub_eq_add]
  simpa only [add_comm] using h'

private noncomputable def quad (a b c : ZMod 2) : Poly := C a*X^2+C b*X+C c

private theorem shift_quad (Y : Poly) (a b c : ZMod 2) :
    (quad a b c).comp (Y+quad a b c)-(quad a b c).comp Y =
      C a*X^4+C b*X+C ((a+b)*c) := by
  rcases binary a with rfl|rfl <;> rcases binary b with rfl|rfl <;> rcases binary c with rfl|rfl <;>
    simp [quad,add_sq,show (2 : Poly)=0 from CharTwo.two_eq_zero] <;>
    ring_nf <;> simp [show (2 : Poly)=0 from CharTwo.two_eq_zero]

private theorem quad_repr {r : Poly} (h : r.natDegree ≤ 2) :
    r=quad (r.coeff 2) (r.coeff 1) (r.coeff 0) := by
  conv_lhs => rw [r.as_sum_range_C_mul_X_pow' (show r.natDegree < 3 by omega)]
  simp [Finset.sum_range_succ,quad];ring

private theorem small_collision {k : ℕ} {f g r s : Poly}
    (hfr : f=X^(2^k)+r) (hgs : g=X^(2^k)+s) (hc : f.comp f=g.comp g)
    (hr : r.natDegree ≤ 2) (hs : s.natDegree ≤ 2) : (f-g).natDegree=0 := by
  have he := shift_same hfr hgs hc
  rw [hfr,hgs] at he
  conv at he => lhs;rw [quad_repr hr,shift_quad]
  conv at he => rhs;rw [quad_repr hs,shift_quad]
  have h2 := congrArg (fun z : Poly => z.coeff 4) he
  have h1 := congrArg (fun z : Poly => z.coeff 1) he
  simp [coeff_C_mul,coeff_X_pow,coeff_C] at h1 h2
  have e : f-g=C (r.coeff 0-s.coeff 0) := by
    rw [hfr,hgs]
    conv_lhs => rw [quad_repr hr,quad_repr hs]
    simp only [quad,h1,h2,map_sub]
    ring
  rw [e,natDegree_C]
private theorem even_monomial {n : ℕ} (h : 2 ∣ n) : (X^n : Poly).derivative=0 := by
  obtain ⟨t,rfl⟩ := h
  simp [derivative_X_pow,Nat.cast_mul,show (2 : ZMod 2)=0 by decide]

private theorem subleading_gap {k : ℕ} {f g r s : Poly} (hk : 0 < k)
    (hf : IsMonicOfDegree f (2^k)) (hg : IsMonicOfDegree g (2^k))
    (hfr : f=X^(2^k)+r) (hgs : g=X^(2^k)+s) (hc : f.comp f=g.comp g)
    (hsr : s.natDegree ≤ r.natDegree) (hm : 4 ≤ r.natDegree) (h4 : 4 ∣ r.natDegree) :
    (f-g).natDegree ≠ r.natDegree-1 := by
  let m := r.natDegree
  intro hb
  change (f-g).natDegree=m-1 at hb
  have hq : 2 ∣ 2^k := dvd_pow_self _ (by omega)
  have hu (u v : Poly) (he : u=X^(2^k)+v) (hv : v.natDegree ≤ m) :
      u.derivative.natDegree ≤ m-2 := by
    rw [he,map_add,even_monomial hq,zero_add]
    by_cases ht : v.natDegree=m
    · have hV : IsMonicOfDegree v m := ⟨ht,P_monic _ (by intro hz;simp [hz] at ht;omega)⟩
      obtain ⟨t,hvt,htt⟩ := hV.exists_natDegree_lt (by omega)
      rw [hvt,map_add,even_monomial (show 2 ∣ m by omega),zero_add]
      exact (natDegree_derivative_le t).trans (by omega)
    · exact (natDegree_derivative_le v).trans (by omega)
  have hdf := hu f r hfr le_rfl
  have hdg := hu g s hgs hsr
  have hdiff : ((f-g).derivative).coeff (m-2) ≠ 0 := by
    rw [coeff_derivative,show m-2+1=m-1 by omega,←hb,coeff_natDegree]
    apply mul_ne_zero (leadingCoeff_ne_zero.mpr (by intro he;simp [he] at hb;omega))
    rw [←Nat.cast_add_one,show m-2+1=m-1 by omega]
    obtain ⟨u,hu⟩ : Odd (m-1) := Nat.odd_iff.mpr (by omega)
    simp [hu,show (2 : ZMod 2)=0 by decide]
  rw [map_sub] at hdiff
  have hfn : f.derivative ≠ 0 := by
    intro he
    have hz := collision_derivative_zero (g:=g) (by rw [hg.1];positivity) hc he
    simp [he,hz] at hdiff
  have hgn : g.derivative ≠ 0 := by
    intro he
    exact hfn (collision_derivative_zero (by rw [hf.1];positivity) hc.symm he)
  have hsub (a t : Poly) (ht : t.natDegree=2^k) (ha : a ≠ 0) : a.comp t ≠ 0 := by
    intro he
    apply ha
    apply comp_inj (t:=t) (by rw [ht];positivity)
    simpa using he
  have hd := congrArg (fun p : Poly => p.derivative.natDegree) hc
  simp only [derivative_comp,natDegree_mul hfn (hsub _ _ hf.1 hfn),
    natDegree_mul hgn (hsub _ _ hg.1 hgn),natDegree_comp,hf.1,hg.1] at hd
  have hdeq : f.derivative.natDegree=g.derivative.natDegree := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2^k+1 by positivity)
    simpa [Nat.mul_add,Nat.add_comm] using hd
  have hle := le_natDegree_of_ne_zero hdiff
  by_cases hzero : f.derivative.natDegree=0
  · have := natDegree_sub_le f.derivative g.derivative
    omega
  · have hh := (show IsMonicOfDegree f.derivative f.derivative.natDegree from ⟨rfl,P_monic _ hfn⟩).natDegree_sub_lt hzero
        (show IsMonicOfDegree g.derivative f.derivative.natDegree from ⟨hdeq.symm,P_monic _ hgn⟩)
    omega

private theorem dyadic_scale {f g : Poly} {q m t v : ℕ} (hf : IsMonicOfDegree f q)
    (hg : IsMonicOfDegree g q) (hne : f≠g) (hv : Odd v) (hm : m=2^t*v) :
    (f^m-g^m).natDegree=q*(m-2^t)+2^t*(f-g).natDegree := by
  have h : f^m-g^m=(f^v-g^v)^(2^t) := by
    rw [hm,Nat.mul_comm (2^t) v,pow_mul,pow_mul]
    exact (sub_pow_char_pow _ _ t).symm
  have vpos : 0 < v := by obtain ⟨_,h⟩ := hv;omega
  rw [h,natDegree_pow,odd_scale hf hg hne hv]
  have hs : m-2^t=2^t*(v-1) := by rw [hm,Nat.mul_sub,Nat.mul_one]
  rw [hs];ring

private theorem no_tie {k t m b : ℕ} (ht : 2 ≤ t) (hw : 2^t ≤ m) :
    (2^k)*(m-2^t)+2^t*b ≠ (2^k)*(m-2)+b := by
  let w := 2^t
  let q := 2^k
  have h4 : 4 ≤ w := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have hsub : m-2=m-w+(w-2) := by omega
  change q*(m-w)+w*b ≠ q*(m-2)+b
  rw [hsub,Nat.mul_add]
  intro he
  have eq : (w-1)*b=(w-2)*q := by
    have hb : (w-1)*b+b=w*b := by rw [←Nat.succ_mul,show (w-1).succ=w by omega]
    nlinarith only [hb,he]
  have hodd : Odd (w-1) := Nat.odd_iff.mpr (by
    have : 2 ∣ w := dvd_pow_self _ (by omega : t ≠ 0)
    omega)
  have cop : (w-1).Coprime q := hodd.coprime_two_right.pow_right _
  have dvd : w-1 ∣ w-2 := cop.dvd_of_dvd_mul_right ⟨b,eq.symm⟩
  have := Nat.le_of_dvd (by omega : 0 < w-2) dvd
  omega
private theorem binomial_bound {r f g : Poly} {q m t v : ℕ} (hr : IsMonicOfDegree r m)
    (hf : IsMonicOfDegree f q) (hg : IsMonicOfDegree g q) (hm : m=2^t*v)
    (hv : Odd v) (hm0 : 0 < m) :
    (r.comp f-r.comp g).natDegree ≤ max (q*(m-2^t)+2^t*(f-g).natDegree)
        (q*(m-2)+(f-g).natDegree) := by
  by_cases he : f=g
  · subst g;simp
  obtain ⟨z,hrz,hz⟩ := hr.exists_natDegree_lt hm0.ne'
  have hid : r.comp f-r.comp g=(f^m-g^m)+(z.comp f-z.comp g) := by rw [hrz];simp;ring
  rw [hid]
  apply (natDegree_add_le ..).trans
  apply max_le_max (dyadic_scale hf hg he hv hm).le
  simpa only [show m-1-1=m-2 by omega] using comp_bound hf.1 hg.1 (m:=m-1) (r:=z) (by omega)

private theorem adjacent_exact {r f g : Poly} {k m t v : ℕ} (hr : IsMonicOfDegree r m)
    (hf : IsMonicOfDegree f (2^k)) (hg : IsMonicOfDegree g (2^k)) (hm : m=2^t*v)
    (hv : Odd v) (ht : 2 ≤ t) (hm4 : 4 ≤ m) (h4 : 4 ∣ m)
    (hc : r.coeff (m-1) ≠ 0) (he : 0 < (f-g).natDegree) :
    (r.comp f-r.comp g).natDegree =
      max ((2^k)*(m-2^t)+2^t*(f-g).natDegree) ((2^k)*(m-2)+(f-g).natDegree) := by
  obtain ⟨z,hrz,hz⟩ := hr.exists_natDegree_lt (by omega)
  have hzcoeff : z.coeff (m-1) ≠ 0 := by
    simpa [hrz,coeff_X_pow,show m-1 ≠ m by omega] using hc
  have hzm : IsMonicOfDegree z (m-1) :=
    ⟨by have := le_natDegree_of_ne_zero hzcoeff;omega,P_monic _ (by rintro rfl;simp at hzcoeff)⟩
  have hfg : f≠g := by rintro rfl;simp at he
  have hscore := (regular_scale hzm hf hg (by positivity) (by omega) (w:=1)
      (Or.inl ⟨rfl,Nat.odd_iff.mpr (by omega)⟩) hfg).2 he
  rw [one_mul,show m-1-1=m-2 by omega] at hscore
  have top := dyadic_scale hf hg hfg hv hm
  have hw : 2^t ≤ m := Nat.le_of_dvd (by omega) ⟨v,hm⟩
  have noeq := no_tie (k:=k) (b:=(f-g).natDegree) ht hw
  have hid : r.comp f-r.comp g=(f^m-g^m)+(z.comp f-z.comp g) := by rw [hrz];simp;ring
  rw [hid,←top,←hscore]
  rw [←top,←hscore] at noeq
  rcases lt_or_gt_of_ne noeq with h|h
  · rw [natDegree_add_eq_right_of_natDegree_lt h,max_eq_right h.le]
  · rw [natDegree_add_eq_left_of_natDegree_lt h,max_eq_left h.le]

private theorem shifted_ceiling {r f g : Poly} {q m t v : ℕ} (hr : IsMonicOfDegree r m)
    (hf : IsMonicOfDegree f q) (hg : IsMonicOfDegree g q) (hm : m=2^t*v)
    (hv : Odd v) (hm4 : 4 ≤ m) (hz : r.coeff (m-1)=0) (he : 0 < (f-g).natDegree) :
    q*(m-2^t)+2^t*(f-g).natDegree ≤
      max (r.comp f-r.comp g).natDegree (q*(m-3)+(f-g).natDegree) := by
  obtain ⟨z,hrz,hzlt⟩ := hr.exists_natDegree_lt (by omega)
  have hk : z.coeff (m-1)=0 := by simpa [hrz,coeff_X_pow,show m-1 ≠ m by omega] using hz
  have hdeg : z.natDegree ≤ m-2 := by
    by_contra! h
    have hzm : z.natDegree=m-1 := by omega
    have hn : z≠0 := by rintro rfl;simp at hzm;omega
    exact (leadingCoeff_ne_zero.mpr hn) (by rwa [←hzm,coeff_natDegree] at hk)
  have hfg : f≠g := by rintro rfl;simp at he
  have htop := dyadic_scale hf hg hfg hv hm
  have hid : f^m-g^m=(r.comp f-r.comp g)-(z.comp f-z.comp g) := by rw [hrz];simp;ring
  rw [←htop,hid]
  apply (natDegree_sub_le ..).trans
  apply max_le_max le_rfl
  simpa only [show m-2-1=m-3 by omega] using comp_bound hf.1 hg.1 (r:=z) hdeg
private theorem restrictions {k m t v : ℕ} {f g r s : Poly} (hk : 0 < k)
    (hf : IsMonicOfDegree f (2^k)) (hg : IsMonicOfDegree g (2^k))
    (hfr : f=X^(2^k)+r) (hgs : g=X^(2^k)+s) (hc : f.comp f=g.comp g)
    (hr : IsMonicOfDegree r m) (hs : s.natDegree ≤ m) (hmq : m < 2^k)
    (hm : m=2^t*v) (ht : 2 ≤ t) (hv : Odd v) (hm4 : 4 ≤ m) (h4 : 4 ∣ m)
    (hb : 0 < (f-g).natDegree) :
    let b := (f-g).natDegree
    let q := 2^k
    let T := q*(m-2^t)+2^t*b
    r.coeff (m-1)=0 ∧
    (b=m → T ≤ q*(m-2)+s.natDegree) ∧
    (b < m → b ≤ m-2 ∧ T ≤ q*(m-3)+m) := by
  let b := (f-g).natDegree
  let q := 2^k
  let l := s.natDegree
  let T (i : ℕ) := q*(m-2^t)+2^t*i
  have tid : StrictMono T := by
    intro i j hij
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hij (by positivity)) _
  change r.coeff (m-1)=0 ∧ (b=m → T b ≤ q*(m-2)+l) ∧
    (b < m → b ≤ m-2 ∧ T b ≤ q*(m-3)+m)
  have hd : f-g=r-s := by rw [hfr,hgs];ring
  have hsg : (g-X^q).natDegree=l := by rw [hgs];simp [q,l]
  have hY : IsMonicOfDegree (X^q : Poly) q := ⟨natDegree_X_pow _,monic_X_pow _⟩
  have bal := congrArg Polynomial.natDegree (collision_balance hfr hgs hc)
  have hbm : b ≤ m := by
    change (f-g).natDegree ≤ m
    rw [hd];exact (natDegree_sub_le ..).trans (max_le hr.1.le hs)
  have hgap : b ≠ m-1 := by
    simpa only [hr.1] using subleading_gap hk hf hg hfr hgs hc (hr.1 ▸ hs) (hr.1 ▸ hm4) (hr.1 ▸ h4)
  have stair : q*(m-2)=q*(m-3)+q := by rw [show m-2=(m-3)+1 by omega,Nat.mul_succ]
  have hbig (h : b=m) : l < b ∧
      (r.comp f-r.comp g).natDegree ≤ max (T l) (q*(m-2)+l) := by
    have hl : l < m := by
      by_contra! he
      have hsm : l=m := le_antisymm hs he
      have hS : IsMonicOfDegree s m := ⟨hsm,P_monic _ (by intro hz;simp [l,hz] at hsm;omega)⟩
      have hl := hr.natDegree_sub_lt (by omega) hS
      rw [←hd] at hl
      exact (Nat.ne_of_lt hl) h
    have hdM : IsMonicOfDegree (f-g) m := ⟨h,P_monic _ (by rintro he;simp [he] at hb)⟩
    have hh := binomial_bound hdM hg hY hm hv (by omega)
    rw [hsg] at hh
    exact ⟨h ▸ hl,bal.le.trans hh⟩
  have hsmall (h : b < m) : (r.comp f-r.comp g).natDegree ≤ q*(m-3)+m := by
    have hh := comp_bound hg.1 hY.1 (r:=f-g) (m:=b) le_rfl
    rw [hsg] at hh
    exact (bal.le.trans hh).trans
      (Nat.add_le_add (Nat.mul_le_mul_left q (show b-1 ≤ m-3 by omega)) hs)
  have hbit : r.coeff (m-1)=0 := by
    by_contra hz
    have e := adjacent_exact hr hf hg hm hv ht hm4 h4 hz hb
    change _=max (T b) (q*(m-2)+b) at e
    by_cases h : b=m
    · obtain ⟨hl,bound⟩ := hbig h
      rw [e] at bound
      have hstrict : max (T l) (q*(m-2)+l) < max (T b) (q*(m-2)+b) :=
        max_lt_iff.mpr ⟨(tid hl).trans_le (le_max_left ..),
          (Nat.add_lt_add_left hl _).trans_le (le_max_right ..)⟩
      exact hstrict.not_ge bound
    · have hl := hsmall (by omega)
      rw [e] at hl
      have hh := (le_max_right ..).trans hl
      change m < q at hmq
      omega
  have htbound := shifted_ceiling hr hf hg hm hv hm4 hbit hb
  change T b ≤ max _ (q*(m-3)+b) at htbound
  refine ⟨hbit,?_,?_⟩
  · intro he
    obtain ⟨hl,hu⟩ := hbig he
    rcases le_max_iff.mp htbound with h|h
    · exact (le_max_iff.mp (h.trans hu)).resolve_left (tid hl).not_ge
    · change m < q at hmq
      omega
  · intro he
    exact ⟨by omega,htbound.trans (max_le (hsmall he) (Nat.add_le_add_left hbm _))⟩
/-- Equal-degree tails. Both coefficients immediately below their leading terms
    vanish. The degree of their difference satisfies the displayed upper bound. -/
def H1 : Prop := ∀ k t v : ℕ, 2 ≤ k → 2 ≤ t → Odd v →
  ∀ r s : (ZMod 2)[X],
  let q := 2^k
  let w := 2^t
  let m := w*v
  let b := (r-s).natDegree
  IsMonicOfDegree r m → IsMonicOfDegree s m → m < q →
  r.coeff (m-1)=0 → s.coeff (m-1)=0 → b ≤ m-2 →
  q*(m-w)+w*b ≤ q*(m-3)+m →
  (X^q+r).derivative ≠ 0 → r.comp (X^q+r)-r.comp (X^q)=s.comp (X^q+s)-s.comp (X^q) → b=0

/-- Unequal-degree tails. The larger tail has degree divisible by four,
    and its next coefficient vanishes. Its degree is bounded in terms
    of the degree of the smaller tail. -/
def H2 : Prop := ∀ k t v : ℕ, 2 ≤ k → 2 ≤ t → Odd v →
  ∀ r s : (ZMod 2)[X],
  let q := 2^k
  let w := 2^t
  let m := w*v
  IsMonicOfDegree r m → s.natDegree < m → m < q →
  r.coeff (m-1)=0 → q*(m-w)+w*m ≤ q*(m-2)+s.natDegree →
  (X^q+r).derivative ≠ 0 → r.comp (X^q+r)-r.comp (X^q) ≠ s.comp (X^q+s)-s.comp (X^q)

theorem main : H1 → H2 → OMA.R_oeis_a350520_R1.H2 := by
  intro h1 h2
  have finish_ordered {k : ℕ} {f g r s : Poly}
      (hk : 2 ≤ k) (hf : IsMonicOfDegree f (2^k)) (hg : IsMonicOfDegree g (2^k))
      (hfr : f=X^(2^k)+r) (hgs : g=X^(2^k)+s) (hc : f.comp f=g.comp g)
      (hsr : s.natDegree ≤ r.natDegree) (hmq : r.natDegree < 2^k)
      (hsep : f.derivative ≠ 0) : (f-g).natDegree=0 := by
    by_cases hsmall : r.natDegree ≤ 2
    · exact small_collision hfr hgs hc hsmall (hsr.trans hsmall)
    by_cases hdiv : 4 ∣ r.natDegree
    · by_contra he
      let m := r.natDegree
      let b := (f-g).natDegree
      have hb : 0 < b := Nat.pos_of_ne_zero he
      have hm4 : 4 ≤ m := by dsimp [m];omega
      have hr : IsMonicOfDegree r m := ⟨rfl,P_monic _ (by rintro hz;simp [hz] at hsmall)⟩
      obtain ⟨t,v,hv,hm⟩ := Nat.exists_eq_two_pow_mul_odd (show m ≠ 0 by omega)
      have ht : 2 ≤ t := by
        by_contra! bad
        change 4 ∣ m at hdiv
        rw [Nat.odd_iff] at hv
        interval_cases t <;> simp at hm <;> omega
      have hrest := restrictions (by omega) hf hg hfr hgs hc hr hsr hmq hm ht hv hm4 hdiv hb
      obtain ⟨hbit,hlarge,hlittle⟩ := hrest
      have hd : f-g=r-s := by rw [hfr,hgs];ring
      have hresp : r.comp (X^(2^k)+r)-r.comp (X^(2^k))=s.comp (X^(2^k)+s)-s.comp (X^(2^k)) := by
        simpa only [←hfr,←hgs] using shift_same hfr hgs hc
      have hder : (X^(2^k)+r).derivative ≠ 0 := hfr ▸ hsep
      rcases lt_or_eq_of_le hsr with hlt|hsdeg
      · have heq : b=m := by change (f-g).natDegree=m;rw [hd,natDegree_sub_eq_left_of_natDegree_lt hlt]
        have cap := hlarge heq
        have bound : 2^k*(m-2^t)+2^t*m ≤ 2^k*(m-2)+s.natDegree := by simpa only [←heq] using cap
        exact h2 k t v hk ht hv r s (hm ▸ hr) (hm ▸ hlt) (hm ▸ hmq)
          (hm ▸ hbit) (hm ▸ bound) hder hresp
      · have hs : IsMonicOfDegree s m := ⟨hsdeg,P_monic _ (by rintro hz;simp [hz] at hsdeg;omega)⟩
        have blt : b < m := by change (f-g).natDegree < m;rw [hd];exact hr.natDegree_sub_lt (by omega) hs
        obtain ⟨hgap,hcap⟩ := hlittle blt
        have rev : (g-f).natDegree=(f-g).natDegree := by rw [←natDegree_neg (g-f),neg_sub]
        have other := (restrictions (by omega) hg hf hgs hfr hc.symm hs hr.1.le
          hmq hm ht hv hm4 hdiv (by rw [rev];exact hb)).1
        apply he
        rw [hd] at hgap hcap ⊢
        exact h1 k t v hk ht hv r s (hm ▸ hr) (hm ▸ hs) (hm ▸ hmq)
          (hm ▸ hbit) (hm ▸ other) (hm ▸ hgap) (hm ▸ hcap) hder hresp
    · exact oriented_regular hf hg hfr hgs hc hsr hmq (by omega) hdiv
  intro k hk f g hfm hfd hgm hgd hsep hc
  have hf : IsMonicOfDegree f (2^k) := ⟨hfd,hfm⟩
  have hg : IsMonicOfDegree g (2^k) := ⟨hgd,hgm⟩
  obtain ⟨r,hfr,hrq⟩ := hf.exists_natDegree_lt (by positivity)
  obtain ⟨s,hgs,hsq⟩ := hg.exists_natDegree_lt (by positivity)
  rcases le_total s.natDegree r.natDegree with h|h
  · exact finish_ordered hk hf hg hfr hgs hc h hrq hsep
  · have hgsep : g.derivative ≠ 0 := by
      intro hz
      exact hsep (collision_derivative_zero (by rw [hfd];positivity) hc.symm hz)
    rw [←natDegree_neg (f-g),neg_sub]
    exact finish_ordered hk hg hf hgs hfr hc.symm h hsq hgsep

end OMA.R_oeis_a350520_R1_H2_R4
