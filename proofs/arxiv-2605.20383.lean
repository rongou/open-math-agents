import OMAStatements.S_arxiv_2605_20383
import Mathlib

section
open OMA.S_arxiv_2605_20383
namespace Astra260520383

def swapInt (z : ℤ) := if z%2=0 then z+1 else z-1

theorem swap_twice (z : ℤ) : swapInt (swapInt z)=z := by
  unfold swapInt;split_ifs <;> omega

def swap : AffinePermutation 2 where
  perm := ⟨swapInt,swapInt,swap_twice,swap_twice⟩
  periodic := by intro z;change swapInt (z+2)=swapInt z+2;unfold swapInt;split_ifs <;> omega

def layer (z : ℤ) := z/2
def residue (z : ℤ) : Fin 2 := ⟨(z%2).toNat,by omega⟩
def coord (t : ℤ) (r : Fin 2) : ℤ := 2*t+r.val

theorem coord_layer (t : ℤ) (r : Fin 2) : layer (coord t r)=t := by
  unfold layer coord;omega

theorem coord_residue (t : ℤ) (r : Fin 2) : residue (coord t r)=r := by
  apply Fin.ext;unfold residue coord;simp only;omega

theorem coord_recover (x : ℤ) : coord (layer x) (residue x)=x := by
  unfold coord layer residue;simp only;omega

theorem strict_iff (a b : ℤ) : (a<b ∧ swap.perm a<swap.perm b) ↔ layer a<layer b := by
  change (a<b ∧ swapInt a<swapInt b) ↔ a/2<b/2
  unfold swapInt;split_ifs <;> omega

def adjacent (η : CommonRadical swap) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun a b=>η.entry (a.val:ℤ) (2+(b.val:ℤ))

theorem displace : displacementBound swap=2 := by decide +kernel

theorem window_mem (d : ℕ) (x : ℤ) :
    x∈quotientIndices swap (2*(d:ℤ)) 0 ↔ 1≤x ∧ (x<2*(d:ℤ) ∨ x=2*(d:ℤ)+1) := by
  simp only [quotientIndices,displace,Finset.mem_filter,Finset.mem_Icc,zero_add]
  change (1≤x ∧ x≤2*(d:ℤ)+2) ∧ swapInt x≤2*(d:ℤ) ↔ _
  unfold swapInt;split_ifs <;> omega

abbrev Window (d : ℕ) := ↥(quotientIndices swap (2*(d:ℤ)) 0)

theorem window_layers {d : ℕ} (a : Window d) : 0≤layer a.val ∧ layer a.val≤(d:ℤ) := by
  have h:=(window_mem _ _).mp a.property
  unfold layer;omega

theorem first_residue {d : ℕ} (a : Window d) (h : layer a.val=0) : residue a.val=1 := by
  have m:=(window_mem _ _).mp a.property
  apply Fin.ext;unfold layer at h;unfold residue;simp only;omega

theorem last_residue {d : ℕ} (a : Window d) (h : layer a.val=(d:ℤ)) : residue a.val=1 := by
  have m:=(window_mem _ _).mp a.property
  apply Fin.ext;unfold layer at h;unfold residue;simp only;omega

def inside {d : ℕ} (t : ℤ) (hp : 0<t) (ht : t<(d:ℤ)) (r : Fin 2) : Window d :=
  ⟨coord t r,(window_mem _ _).mpr ⟨by unfold coord;omega,Or.inl (by unfold coord;omega)⟩⟩

theorem translate_entry (η : CommonRadical swap) (a b t : ℤ) :
    η.entry (a+2*t) (b+2*t)=η.entry a b := by
  induction t using Int.induction_on with
  | zero => simp
  | succ t ih =>
    rw [show a+2*(t+1)=(a+2*t)+2 by ring,show b+2*(t+1)=(b+2*t)+2 by ring]
    exact (η.periodic _ _).trans ih
  | pred t ih =>
    let u : ℤ := -(t:ℤ)
    have p:=η.periodic (a+2*(u-1)) (b+2*(u-1))
    change η.entry (a+2*(u-1)+2) (b+2*(u-1)+2)=_ at p
    rw [show a+2*(u-1)+2=a+2*u by ring,show b+2*(u-1)+2=b+2*u by ring] at p
    simpa [u,Int.negSucc_eq,sub_eq_add_neg,neg_add_rev,add_comm,add_left_comm,add_assoc] using p.symm.trans ih

theorem adjacent_entry (η : CommonRadical swap) {a b : ℤ} (h : layer b=layer a+1) :
    η.entry a b=adjacent η (residue a) (residue b) := by
  have ea:=coord_recover a
  have eb:=coord_recover b
  unfold coord at ea eb
  rw [h] at eb
  have ha : a=(residue a).val+2*layer a := by omega
  have hb : b=(2+(residue b).val)+2*layer a := by omega
  exact (congrArg₂ η.entry ha hb).trans (translate_entry η _ _ _)

end Astra260520383
end

section
open OMA.S_arxiv_2605_20383 Set Filter Polynomial
namespace Astra260520383
theorem polynomial_eventual {p : ℂ[X]} (h : p≠0) : ∀ᶠ z in cofinite,p.eval z≠0 := by
  filter_upwards [p.roots.toFinset.eventually_cofinite_notMem] with z hz
  exact fun he => hz (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots h).mpr he))

theorem open_on_line {n : ℕ} {w : AffinePermutation n} (line : ℂ → CommonRadical w)
    (pol : ℤ×ℤ→ℂ[X]) (ev : ∀z a, (pol a).eval z=(line z).entry a.1 a.2)
    {U : Set (CommonRadical w)} (hu : @IsOpen _ (coefficientZariski w) U) :
    ∀ {x : ℂ},line x∈U → ∀ᶠ z in cofinite,line z∈U := by
  change TopologicalSpace.GenerateOpen _ U at hu
  induction hu with
  | basic T ht =>
    obtain ⟨p,rfl⟩ := ht
    let q : ℂ[X] := MvPolynomial.eval₂ Polynomial.C pol p
    have eq (z : ℂ) : q.eval z=MvPolynomial.eval (fun a : ℤ×ℤ => (line z).entry a.1 a.2) p := by
      rw [show q=MvPolynomial.eval₂ Polynomial.C pol p by rfl,MvPolynomial.polynomial_eval_eval₂]
      have h : (Polynomial.evalRingHom z).comp (Polynomial.C (R:=ℂ))=RingHom.id ℂ := by ext;simp
      simp_rw [ev];rw [h];rfl
    intro x hx
    change MvPolynomial.eval _ p≠0 at hx
    have non : q≠0 := by intro hz;rw [←eq,hz,Polynomial.eval_zero] at hx;exact hx rfl
    filter_upwards [polynomial_eventual non] with z hz
    exact (eq z) ▸ hz
  | univ => simp
  | inter s t _ _ hs ht => intro x hx;exact (hs hx.1).and (ht hx.2)
  | sUnion s _ ih =>
    rintro x ⟨v,hv,hx⟩
    filter_upwards [ih v hv hx] with z hz using mem_sUnion_of_mem hz hv
end Astra260520383
end

section
open OMA.S_arxiv_2605_20383
namespace Astra260520383

theorem shift_layer (x : ℤ) : layer (x+2)=layer x+1 := by unfold layer;omega
theorem shift_residue (x : ℤ) : residue (x+2)=residue x := by
  apply Fin.ext;unfold residue;simp only;omega

def perturb (η : CommonRadical swap) (D : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) : CommonRadical swap where
  entry a b := η.entry a b + z*(if layer b=layer a+1 then D (residue a) (residue b) else 0)
  periodic := by
    intro a b
    change η.entry (a+2) (b+2)+z*(if layer (b+2)=layer (a+2)+1 then D (residue (a+2)) (residue (b+2)) else 0)=_
    have hp : η.entry (a+2) (b+2)=η.entry a b:=η.periodic a b
    simp only [hp,shift_layer,shift_residue,add_left_inj]
  supported := by
    intro a b h
    have ne : layer b≠layer a+1 := fun e=>h ((strict_iff a b).mpr (by omega))
    rw [η.supported a b h,if_neg ne,mul_zero,add_zero]

theorem perturb_entry (η : CommonRadical swap) (D : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) (a b : ℤ) :
    (perturb η D z).entry a b = η.entry a b+z*(if layer b=layer a+1 then D (residue a) (residue b) else 0) := rfl

theorem perturb_zero (η : CommonRadical swap) (D : Matrix (Fin 2) (Fin 2) ℂ) :
    perturb η D 0=η := by
  cases η with
  | mk f h p =>
    unfold perturb
    congr 1
    funext a b; simp

theorem adjacent_perturb (η : CommonRadical swap) (D : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    adjacent (perturb η D z)=adjacent η+z • D := by
  ext a b
  have ha : (a.val:ℤ)=coord 0 a := by simp [coord]
  have hb : 2+(b.val:ℤ)=coord 1 b := by simp [coord]
  simp only [adjacent,perturb_entry,ha,hb,coord_layer,coord_residue,zero_add,if_true,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]

end Astra260520383
end

section
open Filter Set Polynomial OMA.S_arxiv_2605_20383
namespace Astra260520383
theorem perturb_usually {U : Set (CommonRadical swap)} (h : @IsOpen _ (coefficientZariski swap) U)
    {η : CommonRadical swap} (inside : η∈U) (D : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ᶠ x in cofinite,perturb η D x∈U := by
  let pol (ab : ℤ×ℤ) : ℂ[X] := C (η.entry ab.1 ab.2)+X*C (if layer ab.2=layer ab.1+1 then D (residue ab.1) (residue ab.2) else 0)
  apply open_on_line (perturb η D) pol (fun z ab => by simp only [pol,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,perturb_entry]) h (x:=0)
  rwa [perturb_zero]
def disc (B : Matrix (Fin 2) (Fin 2) ℂ) := (B 0 0-B 1 1)^2+4*B 0 1*B 1 0
def transversal : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;1,0]
theorem good_matrix {U : Set (CommonRadical swap)} (h : @IsOpen _ (coefficientZariski swap) U)
    {η : CommonRadical swap} (inside : η∈U) :
    ∃ μ∈U,(adjacent μ) 0 1≠0 ∧ (adjacent μ) 1 0≠0 ∧ disc (adjacent μ)≠0 := by
  let B:=adjacent η
  let p : ℂ[X] := C ((B 0 0-B 1 1)^2)+C 4*(C (B 0 1)+X)*(C (B 1 0)+X)
  have nz : p≠0 := by
    intro e
    have t:=congrArg (fun f : ℂ[X] => f.coeff 2) e
    let h := (B 0 0-B 1 1)^2
    change (C h+C 4*(C (B 0 1)+X)*(C (B 1 0)+X)).coeff 2=(0:ℂ[X]).coeff 2 at t
    generalize hh : h=v at t
    simp only [add_mul,mul_add,mul_assoc] at t
    norm_num [Polynomial.coeff_X_mul,Polynomial.coeff_C_mul,Polynomial.coeff_mul_X,Polynomial.coeff_C] at t
  have ub := (perturb_usually h inside transversal).and (polynomial_eventual nz)
  obtain ⟨x,⟨hu,hx⟩,hb,hc⟩:= (ub.and ((eventually_cofinite_ne (-(B 0 1))).and
    (eventually_cofinite_ne (-(B 1 0))))).exists
  refine ⟨perturb η transversal x,hu,?_⟩
  rw [adjacent_perturb]
  have e1 : B 0 1+x≠0 := fun eq => hb (by linear_combination eq)
  have e2 : B 1 0+x≠0 := fun eq => hc (by linear_combination eq)
  have e3 : (B 0 0-B 1 1)^2+4*(B 0 1+x)*(B 1 0+x)≠0 := by simpa [p] using hx
  simpa [disc,Matrix.add_apply,Matrix.smul_apply,transversal,smul_eq_mul,B] using And.intro e1 (And.intro e2 e3)
end Astra260520383
end

section
open Filter Topology
namespace Astra260520383
theorem shifted_powers (s t a : ℂ) (sep : s≠t) (ha : a≠0) (hb : a≠1) :
    ∃ shift : ℕ→ℂ, Tendsto shift atTop cofinite ∧ ∀n,
      a*(s+shift n)^(n+1)+(1-a)*(t+shift n)^(n+1)=0 := by
  let c := (a-1)/a
  have c0 : c≠0 := div_ne_zero (sub_ne_zero.mpr hb) ha
  have c1 : c≠1 := by
    intro eq
    have h : a-1=a := (div_eq_one_iff_eq ha).mp eq
    exact one_ne_zero (show (1:ℂ)=0 by linear_combination -h)
  let z (n : ℕ) := Complex.exp (Complex.log c / (n+1:ℕ))
  have roots (n : ℕ) : z n^(n+1)=c := by
    dsimp only [z]
    rw [←Complex.exp_nat_mul,show ((n+1:ℕ):ℂ)*(Complex.log c/(n+1:ℕ))=Complex.log c by
      field_simp];exact Complex.exp_log c0
  have z1 (n : ℕ) : z n≠1 := by intro eq;have h:=roots n;rw [eq,one_pow] at h;exact c1 h.symm
  have lim : Tendsto z atTop (𝓝 1) := by
    have t₁ := (tendsto_const_div_atTop_nhds_zero_nat (Complex.log c)).comp (tendsto_add_atTop_nat 1)
    simpa [z,Function.comp_def] using Complex.continuous_exp.continuousAt.tendsto.comp t₁
  have avoid (v : ℂ) : ∀ᶠ n in atTop,z n≠v := by
    by_cases h : v=1
    · subst v;exact Eventually.of_forall z1
    · exact lim.eventually (eventually_ne_nhds (Ne.symm h))
  let shift (n : ℕ) := (s-z n*t)/(z n-1)
  have same (n : ℕ) : s+shift n=z n*(t+shift n) := by
    dsimp [shift];field_simp [sub_ne_zero.mpr (z1 n)];ring
  refine ⟨shift,?_,?_⟩
  · apply Filter.le_cofinite_iff_eventually_ne.mpr
    intro v;rw [Filter.eventually_map]
    by_cases e : t+v=0
    · filter_upwards [] with n
      intro eq;have p:=same n;rw [eq,e,mul_zero] at p
      exact sep (by linear_combination p-e)
    · filter_upwards [avoid ((s+v)/(t+v))] with n hn
      intro eq;apply hn;apply (eq_div_iff e).mpr;simpa [eq] using (same n).symm
  · intro n;rw [same,mul_pow,roots]
    dsimp [c];field_simp [ha];ring
end Astra260520383
end

section
namespace Astra260520383

private theorem diagonal_power (B : Matrix (Fin 2) (Fin 2) ℂ) (s t x : ℂ)
    (sum : B 0 0=s+t-B 1 1) (prod : B 1 0 * B 0 1=(s-B 1 1)*(B 1 1-t)) (d : ℕ) :
    let M := B+x • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    (s-t)*(M^d) 1 0 = B 1 0*((s+x)^d-(t+x)^d) ∧
    (s-t)*(M^d) 1 1 = (B 1 1-t)*(s+x)^d+(s-B 1 1)*(t+x)^d := by
  let M := B+x • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  change (s-t)*(M^d) 1 0 = _ ∧ (s-t)*(M^d) 1 1 = _
  have m00 : M 0 0=B 0 0 + x := by simp [M]
  have m01 : M 0 1=B 0 1 := by simp [M]
  have m10 : M 1 0=B 1 0 := by simp [M]
  have m11 : M 1 1=B 1 1+x := by simp [M]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ M, pow_succ (s+x),pow_succ (t+x)]
    simp only [Matrix.mul_apply, Fin.sum_univ_two,m00,m10,m01,m11]
    constructor
    · calc
        _ = ((s-t)*(M^d) 1 0)*(B 0 0+x) + ((s-t)*(M^d) 1 1)*(B 1 0) := by ring
        _ = _ := by rw [ih.1, ih.2, sum]; ring
    · calc
        _ = ((s-t)*(M^d) 1 0)*(B 0 1) + ((s-t)*(M^d) 1 1)*(B 1 1+x) := by ring
        _ = _ := by rw [ih.1,ih.2]; linear_combination ((s+x)^d-(t+x)^d)*prod

theorem spectral_shift (B : Matrix (Fin 2) (Fin 2) ℂ)
    (h01 : B 0 1≠0) (h10 : B 1 0≠0)
    (hdisc : (B 0 0 - B 1 1)^2+4*B 0 1*B 1 0 ≠ 0) :
    ∃ s t a : ℂ, s≠t ∧ a≠0 ∧ a≠1 ∧
      ∀ (x : ℂ) (d : ℕ), ((B+x • (1 : Matrix (Fin 2) (Fin 2) ℂ))^d) 1 1 =
        a*(s+x)^d + (1-a)*(t+x)^d := by
  obtain ⟨q,hq⟩ := IsAlgClosed.exists_pow_nat_eq ((B 0 0-B 1 1)^2+4*B 0 1*B 1 0) (by decide : 0 < 2)
  have hqn : q≠0 := by intro h; apply hdisc; rw [←hq,h]; norm_num
  let s := (B 0 0+B 1 1+q)/2
  let t := (B 0 0+B 1 1-q)/2
  have hst : s-t=q := by dsimp [s,t]; ring
  have hn : s-t≠0 := hst ▸ hqn
  have sum : B 0 0 = s+t-B 1 1 := by dsimp [s,t]; ring
  have prod : B 1 0 * B 0 1=(s-B 1 1)*(B 1 1-t) := by
    dsimp [s,t]
    linear_combination -hq/4
  have h1 : s-B 1 1 ≠ 0 := by intro e; rw [e,zero_mul] at prod; exact (mul_ne_zero h10 h01) prod
  have h2 : B 1 1-t ≠ 0 := by intro e; rw [e,mul_zero] at prod; exact (mul_ne_zero h10 h01) prod
  let a := (B 1 1-t)/(s-t)
  have ha : a*(s-t)=B 1 1-t := div_mul_cancel₀ _ hn
  have hb : (1-a)*(s-t)=s-B 1 1 := by linear_combination -ha
  refine ⟨s,t,a,sub_ne_zero.mp hn,div_ne_zero h2 hn,?_,?_⟩
  · intro e
    rw [e,sub_self,zero_mul] at hb
    exact h1 hb.symm
  · intro x d
    apply mul_left_cancel₀ hn
    calc
      _ = (B 1 1-t)*(s+x)^d+(s-B 1 1)*(t+x)^d := (diagonal_power B s t x sum prod d).2
      _ = _ := by rw [←ha,←hb]; ring

end Astra260520383
end

section
open OMA.S_arxiv_2605_20383 Finset
namespace Astra260520383

noncomputable def mat (η : CommonRadical swap) (d : ℕ) : Matrix (Window d) (Window d) ℂ :=
  quotientMatrix η (2*(d:ℤ)) 0

theorem mat_lower (η : CommonRadical swap) {d : ℕ} (a b : Window d)
    (h : layer b.val≤layer a.val) : mat η d a b=0 :=
  η.supported _ _ (fun w=> (not_lt_of_ge h) ((strict_iff _ _).mp w))

theorem short_power (η : CommonRadical swap) {d : ℕ} (k : ℕ) (a b : Window d)
    (h : layer b.val < layer a.val+(k:ℤ)) : (mat η d ^ k) a b=0 := by
  classical
  induction k generalizing a b with
  | zero =>
    have ne : a≠b := by rintro rfl;omega
    simp [Matrix.one_apply,ne]
  | succ k ih =>
    rw [pow_succ,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro z hz
    by_cases e : layer z.val < layer a.val+(k:ℤ)
    · rw [ih _ _ e,zero_mul]
    · rw [mat_lower _ _ _ (by push_cast at h;omega),mul_zero]

theorem border_power (η : CommonRadical swap) {d : ℕ} (k : ℕ) (a b : Window d)
    (h : layer b.val=layer a.val+((k+1:ℕ):ℤ)) :
    (mat η d ^ (k+1)) a b=(adjacent η ^ (k+1)) (residue a.val) (residue b.val) := by
  classical
  induction k generalizing a b with
  | zero => simpa [mat,quotientMatrix] using adjacent_entry η (by simpa using h)
  | succ k ih =>
    let mid:=layer a.val+((k+1:ℕ):ℤ)
    have hp : 0 < mid := by have:=window_layers a;dsimp [mid];omega
    have hu : mid < (d:ℤ) := by have:=window_layers b;dsimp [mid];omega
    let x:=inside mid hp hu (0 : Fin 2)
    let y:=inside mid hp hu (1 : Fin 2)
    have lx : layer x.val=mid := coord_layer .. 
    have ly : layer y.val=mid := coord_layer ..
    have rx : residue x.val=0 := coord_residue ..
    have ry : residue y.val=1 := coord_residue ..
    have xy : x≠y := by intro e;rw [e,ry] at rx;exact (by decide : (1:Fin 2)≠0) rx
    rw [pow_succ (mat η d) (k+1),Matrix.mul_apply]
    have supp (z : Window d) (hz : z∉({x,y} : Finset (Window d))) :
        (mat η d ^ (k+1)) a z * mat η d z b=0 := by
      by_cases lo : layer z.val < mid
      · rw [short_power _ _ _ _ lo,zero_mul]
      by_cases hi : mid < layer z.val
      · rw [mat_lower _ _ _ (by dsimp [mid] at hi;omega),mul_zero]
      have eq : layer z.val=mid := by omega
      have rr : residue z.val=0 ∨ residue z.val=1 := by omega
      rcases rr with r|r
      · apply (hz (Finset.mem_insert.mpr (Or.inl ?_))).elim
        apply Subtype.ext
        change z.val=coord mid 0
        exact (coord_recover z.val).symm.trans (by rw [eq,r])
      · apply (hz (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ?_)))).elim
        apply Subtype.ext
        change z.val=coord mid 1
        exact (coord_recover z.val).symm.trans (by rw [eq,r])
    rw [←Finset.sum_subset (Finset.subset_univ ({x,y} : Finset (Window d))) (fun z _ hz=>supp z hz)]
    rw [Finset.sum_pair xy,ih a x lx,ih a y ly,rx,ry,pow_succ (adjacent η) (k+1),Matrix.mul_apply,Fin.sum_univ_two]
    have ax : mat η d x b=adjacent η 0 (residue b.val) := by
      change η.entry x.val b.val=_
      rw [adjacent_entry η (by dsimp [mid] at lx;omega),rx]
    have ay : mat η d y b=adjacent η 1 (residue b.val) := by
      change η.entry y.val b.val=_
      rw [adjacent_entry η (by dsimp [mid] at ly;omega),ry]
    rw [ax,ay]

theorem window_vanish (η : CommonRadical swap) (d : ℕ) (hd : (adjacent η ^ d) 1 1=0) :
    ((quotientMatrix η (2*(d:ℤ)) 0) ^ d).rank=0 := by
  classical
  change (mat η d ^ d).rank=0
  have vanish : mat η d ^ d=0 := by
    ext a b
    change (mat η d^d) a b=0
    have ha:=window_layers a
    have hb:=window_layers b
    by_cases lt : layer b.val<layer a.val+(d:ℤ)
    · exact short_power _ _ _ _ lt
    have first : layer a.val=0 := by omega
    have last : layer b.val=(d:ℤ) := by omega
    cases d with
    | zero => simp at hd
    | succ m => rw [border_power _ m _ _ (by omega),first_residue a first,last_residue b last,hd]
  rw [vanish,Matrix.rank_zero]

end Astra260520383
end

section
open OMA.S_arxiv_2605_20383
namespace Astra260520383

def blockIndices : ℕ → List ℤ
  | 0 => [1]
  | k+1 => blockIndices k ++ [2*(k:ℤ)+2,2*(k:ℤ)+3]

def blockWord : ℕ → List ℤ
  | 0 => [0]
  | k+1 => blockWord k ++ [2*(k:ℤ)+3,2*(k:ℤ)+2]

def upperRow : ℕ → List ℤ
  | 0 => [0]
  | k+1 => upperRow k ++ [2*(k:ℤ)+2]

def lowerRow : ℕ → List ℤ
  | 0 => []
  | k+1 => lowerRow k ++ [2*(k:ℤ)+3]

def lowerRows (k : ℕ) := if k=0 then [] else [lowerRow k]

theorem mem_blockIndices (k : ℕ) (x : ℤ) : x ∈ blockIndices k ↔ 1≤x ∧ x≤2*(k:ℤ)+1 := by
  induction k with
  | zero => simp [blockIndices]; omega
  | succ k ih => simp [blockIndices,ih]; omega

theorem sorted_blockIndices (k : ℕ) : (blockIndices k).Pairwise (· < ·) := by
  induction k with
  | zero => simp [blockIndices]
  | succ k ih =>
    rw [blockIndices,List.pairwise_append]
    refine ⟨ih,?_,?_⟩
    · simp
    · intro x hx y hy
      have := (mem_blockIndices k x).mp hx
      simp at hy
      omega

theorem upper_bound (k : ℕ) (x : ℤ) (hx : x∈upperRow k) : x≤2*(k:ℤ) := by
  induction k with
  | zero => simp [upperRow] at hx; omega
  | succ k ih =>
    simp [upperRow] at hx
    rcases hx with h|h
    · have := ih h; omega
    · omega

theorem lower_bound (k : ℕ) (x : ℤ) (hx : x∈lowerRow k) : x≤2*(k:ℤ)+1 := by
  induction k with
  | zero => simp [lowerRow] at hx
  | succ k ih =>
    simp [lowerRow] at hx
    rcases hx with h|h
    · have := ih h; omega
    · omega

@[simp] theorem upper_length (k : ℕ) : (upperRow k).length=k+1 := by
  induction k <;> simp_all [upperRow]
@[simp] theorem lower_length (k : ℕ) : (lowerRow k).length=k := by
  induction k <;> simp_all [lowerRow]

theorem bump_prefix (x : ℤ) (l tail : List ℤ) (h : ∀ z∈l,z≤x) :
    bumpRow x (l++tail) = (l ++ (bumpRow x tail).1, (bumpRow x tail).2) := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    have hy : ¬x<y := not_lt.mpr (h y (by simp))
    simp [bumpRow,hy,ih (fun z hz => h z (by simp [hz]))]

theorem bump_append (x : ℤ) (l : List ℤ) (h : ∀ z∈l,z≤x) :
    bumpRow x l = (l++[x],none) := by simpa [bumpRow] using bump_prefix x l [] h

theorem append_lower (k : ℕ) : rowInsert (lowerRows k) (2*(k:ℤ)+3) = lowerRows (k+1) := by
  cases k with
  | zero => decide
  | succ k =>
    change rowInsert [lowerRow (k+1)] _ = [lowerRow (k+1)++[_]]
    rw [rowInsert,bump_append]
    intro z hz
    have := lower_bound (k+1) z hz
    omega

theorem block_tableau (k : ℕ) : (blockWord k).foldl rowInsert [] = upperRow k :: lowerRows k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [blockWord,List.foldl_append,ih]
    simp only [List.foldl_cons,List.foldl_nil]
    have h1 (z : ℤ) (hz : z∈upperRow k) : z≤2*(k:ℤ)+3 := by have := upper_bound k z hz; omega
    have h2 (z : ℤ) (hz : z∈upperRow k) : z≤2*(k:ℤ)+2 := by have := upper_bound k z hz; omega
    rw [rowInsert,bump_append _ _ h1]
    change rowInsert ((upperRow k ++ [2*(k:ℤ)+3]) :: lowerRows k) (2*(k:ℤ)+2) = _
    rw [rowInsert, bump_prefix _ _ _ h2]
    simp [bumpRow,show 2*(k:ℤ)+2<2*(k:ℤ)+3 by omega,append_lower,upperRow]

theorem final_tableau (k : ℕ) :
    (blockWord k ++ [2*(k:ℤ)+2]).foldl rowInsert [] = upperRow (k+1) :: lowerRows k := by
  rw [List.foldl_append,block_tableau]
  simp only [List.foldl_cons,List.foldl_nil,rowInsert]
  rw [bump_append]
  · rfl
  · intro z hz; have := upper_bound k z hz; omega

end Astra260520383
end

section
open OMA.S_arxiv_2605_20383
namespace Astra260520383

def windowList : ℕ → List ℤ
  | 0 => [1]
  | k+1 => blockIndices k ++ [2*(k:ℤ)+3]

theorem window_sorted (d : ℕ) :
    (quotientIndices swap (2*(d:ℤ)) 0).sort (· ≤ ·) = windowList d := by
  apply (quotientIndices swap (2*(d:ℤ)) 0).sortedLT_sort.eq_of_mem_iff
  · cases d with
    | zero => apply List.Pairwise.sortedLT; simp [windowList]
    | succ k =>
      apply List.Pairwise.sortedLT
      rw [windowList,List.pairwise_append]
      refine ⟨sorted_blockIndices k,by simp,?_⟩
      intro x hx y hy
      have h := (mem_blockIndices _ _).mp hx
      simp at hy
      omega
  · intro x
    rw [Finset.mem_sort,window_mem]
    cases d with
    | zero => simp [windowList]; omega
    | succ k => simp [windowList,mem_blockIndices]; omega

theorem block_values (k : ℕ) : (blockIndices k).map swap.perm = blockWord k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [blockIndices,blockWord,List.map_append,ih]
    have h1 : swap.perm (2*(k:ℤ)+2) = 2*(k:ℤ)+3 := by
      change swapInt _=_
      unfold swapInt
      split_ifs <;> omega
    have h2 : swap.perm (2*(k:ℤ)+3) = 2*(k:ℤ)+2 := by
      change swapInt _=_
      unfold swapInt
      split_ifs <;> omega
    simp [h1,h2]

theorem window_values (k : ℕ) :
    ((quotientIndices swap (2*((k+1:ℕ):ℤ)) 0).sort (· ≤ ·)).map swap.perm =
      blockWord k ++ [2*(k:ℤ)+2] := by
  rw [window_sorted,windowList,List.map_append,block_values]
  have h : swap.perm (2*(k:ℤ)+3) = 2*(k:ℤ)+2 := by
    change swapInt _=_
    unfold swapInt
    split_ifs <;> omega
  simp [h]

theorem window_shape_zero : growthPartition swap 0 0 = [1] := by
  change growthPartition swap (2*((0:ℕ):ℤ)) 0 = _
  rw [growthPartition,window_sorted]
  rfl

theorem window_shape_succ (k : ℕ) :
    growthPartition swap (2*((k+1:ℕ):ℤ)) 0 =
      (k+2) :: (if k=0 then [] else [k]) := by
  rw [growthPartition,window_values,final_tableau]
  by_cases hk : k=0 <;> simp [lowerRows,hk]

theorem window_rhs (d : ℕ) :
    ((growthPartition swap (2*(d:ℤ)) 0).map (fun row => row-d)).sum = 1 := by
  cases d with
  | zero => simp [window_shape_zero]
  | succ k =>
    rw [window_shape_succ]
    by_cases hk : k=0 <;> simp [hk]

theorem window_positive (d : ℕ) :
    0 < ((growthPartition swap (2*(d:ℤ)) 0).map (fun row => row-d)).sum := by
  rw [window_rhs]
  decide

end Astra260520383
end

section
open OMA.S_arxiv_2605_20383 Filter
namespace Astra260520383
theorem impossible : ¬ ∃ (U : Set (CommonRadical swap)), U.Nonempty ∧ @IsOpen _ (coefficientZariski swap) U ∧
    ∀ η∈U, ∀ i j : ℤ, ∀ d : ℕ, ((quotientMatrix η i j)^d).rank=
      ((growthPartition swap i j).map (fun row=>row-d)).sum := by
  rintro ⟨U,⟨ν,hν⟩,op,correct⟩
  obtain ⟨η,hη,h01,h10,hd⟩:=good_matrix op hν
  obtain ⟨s,t,a,st,a0,a1,formula⟩:=spectral_shift (adjacent η) h01 h10 hd
  obtain ⟨shift,large,zeros⟩:=shifted_powers s t a st a0 a1
  obtain ⟨n,inside⟩:=(large.eventually (perturb_usually op hη (1 : Matrix (Fin 2) (Fin 2) ℂ))).exists
  let μ:=perturb η (1 : Matrix (Fin 2) (Fin 2) ℂ) (shift n)
  have zero : (adjacent μ^(n+1)) 1 1=0 := by rw [show adjacent μ=_ by exact adjacent_perturb ..,formula,zeros]
  have conflict:=correct μ inside (2*((n+1:ℕ):ℤ)) 0 (n+1)
  rw [window_vanish μ _ zero] at conflict
  exact (window_positive _).ne' conflict.symm
end Astra260520383
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2605_20383.main) := by
  intro universal
  exact Astra260520383.impossible (universal 2 (by decide) Astra260520383.swap)
