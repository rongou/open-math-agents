import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R2_H2_R2_H2_R1

/-! # A uniform bound for zero-carry prime divisors at the ends of blocks

For p=2h+1 a zero-carry cofactor occupies at most (h+1)^d digit strings at length d.
Grouping primes by floor(log_p T) retains the full cutoff p^(D+1)<=T and avoids a
loss in the exponent. Each logarithm class has reciprocal-prime mass at most 5.
For the related unshifted prime-power problem see Ford and Konyagin, Divisibility
of the central binomial coefficient, section 2, https://par.nsf.gov/servlets/purl/10252034. -/
-- Credit: @Aranduil

open Finset
namespace Erdos396Power

/-- A square interval of primes has bounded reciprocal mass, uniformly in its endpoint. -/
theorem prime_shell (y : ℕ) (hy : 2≤y) (S : Finset ℕ)
    (bounds : ∀ p∈S, p.Prime ∧ y<p ∧ p≤y^2) : ∑ p ∈ S, 1/(p:ℝ) ≤ 4 := by
  let x := y^2
  let f := x.factorial
  have yp : 0<(y:ℝ) := by exact_mod_cast (show 0<y by omega)
  have yl : 0<Real.log y := Real.log_pos (by exact_mod_cast (show 1<y by omega))
  have xp : 0<(x:ℝ) := by dsimp [x]; positivity
  have fp : 0<f := Nat.factorial_pos _
  have sub : S⊆f.primeFactors := by
    intro p pm
    obtain ⟨prime,_,up⟩ := bounds p pm
    exact Nat.mem_primeFactors.mpr ⟨prime,prime.dvd_factorial.mpr up,fp.ne'⟩
  have logs : ∑ p ∈ f.primeFactors,(f.factorization p:ℝ)*Real.log p=Real.log f := by
    have eq : (f:ℝ) = ∏ p ∈ f.primeFactors, (p:ℝ)^f.factorization p := by
      exact_mod_cast Nat.prod_primeFactors_pow_factorization fp.ne'
    have nz (p : ℕ) (pm : p∈f.primeFactors) : (p:ℝ)^f.factorization p≠0 := by
      have := (Nat.prime_of_mem_primeFactors pm).pos
      positivity
    conv_rhs => rw [eq,Real.log_prod nz]
    simp only [Real.log_pow]
  have upper : Real.log f ≤ (x:ℝ)*Real.log x := by
    have le : (f:ℝ)≤(x:ℝ)^x := by exact_mod_cast Nat.factorial_le_pow x
    simpa only [Real.log_pow] using Real.log_le_log (by exact_mod_cast fp) le
  have term (p : ℕ) (pm : p∈S) :
      ((x:ℝ)*Real.log y/2)*(1/(p:ℝ)) ≤ (f.factorization p:ℝ)*Real.log p := by
    obtain ⟨prime,lo,up⟩ := bounds p pm
    have pos := prime.pos
    have pr : 0<(p:ℝ) := by exact_mod_cast pos
    have qpos : 1≤x/p := (Nat.le_div_iff_mul_le pos).mpr (by simpa using up)
    have less := Nat.mod_lt x pos
    have div := Nat.mod_add_div x p
    have psmall : p ≤ p*(x/p) := by simpa using Nat.mul_le_mul_left p qpos
    have twice : x≤2*(x/p)*p := by nlinarith only [less,div,psmall]
    have vlow : x/p≤f.factorization p := by
      change x/p≤x.factorial.factorization p
      rw [Nat.factorization_factorial prime (show Nat.log p x < Nat.log p x+2 by omega)]
      simpa only [pow_one] using (Finset.single_le_sum (f:=fun i => x/p^i)
        (fun i _ => Nat.zero_le _) (show 1 ∈ Ico 1 (Nat.log p x+2) by simp))
    have mult : (x:ℝ)≤2*(f.factorization p:ℝ)*(p:ℝ) := by
      exact_mod_cast twice.trans (Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 vlow))
    have v : (x:ℝ)/(2*(p:ℝ)) ≤ f.factorization p := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have logle := Real.log_le_log yp (show (y:ℝ)≤p by exact_mod_cast lo.le)
    calc _ = ((x:ℝ)/(2*p))*Real.log y := by ring
         _ ≤ _ := mul_le_mul v logle yl.le (by positivity)
  have sums := Finset.sum_le_sum term
  rw [← Finset.mul_sum] at sums
  have mono := Finset.sum_le_sum_of_subset_of_nonneg sub (f:=fun p : ℕ => (f.factorization p:ℝ)*Real.log p)
    (fun p hp _ => mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)))
  have xl : Real.log (x:ℝ)=2*Real.log y := by simp [x,Real.log_pow]
  rw [xl] at upper
  have endLe := sums.trans (mono.trans (logs.le.trans upper))
  by_contra! h
  nlinarith only [endLe,mul_pos (mul_pos xp yl) (sub_pos.mpr h)]

end Erdos396Power

open Finset
namespace Erdos396Blocks

def lowDigits (p n : ℕ) : Prop := ∀ d ∈ Nat.digits p n, 2*d<p

private def allowed (p h : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | d+1 => ((range h) ×ˢ allowed p h d).image (fun z => z.1+p*z.2)

private lemma allowed_count (p h d : ℕ) : (allowed p h d).card≤h^d := by
  induction d with
  | zero => simp [allowed]
  | succ d ih =>
    calc _ ≤ ((range h) ×ˢ allowed p h d).card := Finset.card_image_le
         _ ≤ h*h^d := by rw [Finset.card_product,Finset.card_range]; exact Nat.mul_le_mul_left _ ih
         _ = _ := (pow_succ' h d).symm

private lemma allowed_of_low (h x d : ℕ) (hp : 1<2*h+1) (low : lowDigits (2*h+1) x) :
    let p := 2*h+1
    x%p^d∈allowed p (h+1) d := by
  intro p
  induction d generalizing x with
  | zero => simpa only [pow_zero,allowed,Finset.mem_singleton] using Nat.mod_one x
  | succ d ih =>
    have data : x%p<h+1 ∧ lowDigits p (x/p) := by
      by_cases z : x=0
      · simp [z,lowDigits]
      · change ∀ a ∈ Nat.digits p x,2*a<p at low
        rw [Nat.digits_eq_cons_digits_div hp z] at low
        have first := low (x%p) List.mem_cons_self
        exact ⟨by dsimp [p] at first ⊢; omega,fun a ha => low a (List.mem_cons_of_mem _ ha)⟩
    rw [pow_succ',Nat.mod_mul]
    exact Finset.mem_image.mpr ⟨(x%p,(x/p)%p^d),Finset.mem_product.mpr ⟨Finset.mem_range.mpr data.1,ih _ data.2⟩,rfl⟩

noncomputable def exceptional (p M a T : ℕ) : Finset ℕ := by
  classical
  exact (range T).filter (fun t => p∣M*t+a ∧ lowDigits p ((M*t+a)/p))

/-- The factor 1/p for divisibility and the exact per-digit factor (p+1)/(2p)
both survive uniformly in the affine progression. -/
theorem one_prime (h M a d T : ℕ) (hp : 1<2*h+1) (cop : (2*h+1).Coprime M)
    (fit : (2*h+1)^(d+1)≤T) :
    let p := 2*h+1
    ((exceptional p M a T).card:ℝ) ≤ 2*(T:ℝ)*(((h:ℝ)+1)/(p:ℝ))^d/(p:ℝ) := by
  classical
  intro p
  let P := p*p^d
  let A := exceptional p M a T
  let f := fun t : ℕ => (t/P,((M*t+a)/p)%p^d)
  have incl : A.image f ⊆ (range (T/P+1)) ×ˢ allowed p (h+1) d := by
    intro z hz
    obtain ⟨t,tm,rfl⟩ := Finset.mem_image.mp hz
    simp only [A,exceptional,Finset.mem_filter] at tm
    have le := Nat.div_le_div_right (c:=P) (Finset.mem_range.mp tm.1).le
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp [f]; omega),allowed_of_low h _ d hp tm.2.2⟩
  have inj : Set.InjOn f (↑A : Set ℕ) := by
    intro x hx y hy eq
    have block : x/P=y/P := congrArg Prod.fst eq
    have res : (M*x+a)/p ≡ (M*y+a)/p [MOD p^d] := congrArg Prod.snd eq
    have lift := res.mul_left' p
    have xm : x∈A := hx
    have ym : y∈A := hy
    simp only [A,exceptional,Finset.mem_filter] at xm ym
    rw [Nat.mul_div_cancel' xm.2.1,Nat.mul_div_cancel' ym.2.1] at lift
    have cm : P.Coprime M := cop.mul_left (cop.pow_left d)
    have qr := Nat.ModEq.cancel_left_of_coprime cm (Nat.ModEq.add_right_cancel' a lift)
    change x%P=y%P at qr
    calc x = x%P+P*(x/P) := (Nat.mod_add_div x P).symm
         _ = y%P+P*(y/P) := by rw [qr,block]
         _ = y := Nat.mod_add_div _ _
  have bound := Finset.card_le_card incl
  rw [Finset.card_image_of_injOn inj,Finset.card_product,Finset.card_range] at bound
  have pf : P≤T := by change p*p^d≤T; rw [←pow_succ']; exact fit
  have room : (T/P+1)*P≤2*T := by rw [Nat.add_mul,one_mul]; have := Nat.div_mul_le_self T P; omega
  have nat : A.card*P≤(2*T)*(h+1)^d := calc
    _ ≤ ((T/P+1)*(h+1)^d)*P := Nat.mul_le_mul_right _ (bound.trans (Nat.mul_le_mul_left _ (allowed_count p (h+1) d)))
    _ = ((T/P+1)*P)*(h+1)^d := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ room
  have pr : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  have cast : (A.card:ℝ)*((p:ℝ)*(p:ℝ)^d)≤(2*(T:ℝ))*((h:ℝ)+1)^d := by exact_mod_cast nat
  rw [div_pow]
  apply (le_div_iff₀ pr).mpr
  rw [←mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [cast]

end Erdos396Blocks

namespace Erdos396Blocks
open Finset
open scoped Classical

noncomputable def theta (B : ℕ) : ℝ := (1+1/((B:ℝ)+1))/2

lemma theta_nonneg (B : ℕ) : 0≤theta B := by dsimp [theta]; positivity
lemma theta_lt_one (B : ℕ) (hb : 0<B) : theta B<1 := by
  have br : 0<(B:ℝ) := by exact_mod_cast hb
  have inv : 1/((B:ℝ)+1)<1 := (div_lt_one (by positivity)).mpr (by linarith)
  dsimp [theta]; linarith

private lemma prime_mass (S : Finset ℕ) (d T : ℕ)
    (bounds : ∀ p∈S,p.Prime ∧ p^(d+1)≤T ∧ T<p^(d+2)) :
    ∑ p ∈ S,1/(p:ℝ) ≤ 5 := by
  by_cases ne : S.Nonempty
  · let y := S.min' ne
    have ym : y∈S := Finset.min'_mem _ _
    obtain ⟨yp,_,yt⟩ := bounds y ym
    have sub (p : ℕ) (pm : p∈S.erase y) : p.Prime ∧ y<p ∧ p≤y^2 := by
      obtain ⟨diff,mem⟩ := Finset.mem_erase.mp pm
      obtain ⟨pp,pt,_⟩ := bounds p mem
      have low := Finset.min'_le S p mem
      refine ⟨pp,by change y≤p at low; omega,?_⟩
      by_contra! h
      have size := Nat.pow_le_pow_left h.le (d+1)
      have ex : y^(d+2)≤(y^2)^(d+1) := by
        rw [←pow_mul y]
        exact Nat.pow_le_pow_right yp.one_le (by omega)
      omega
    have mass := Erdos396Power.prime_shell y yp.two_le (S.erase y) sub
    have add := Finset.add_sum_erase S (fun p : ℕ => 1/(p:ℝ)) ym
    have one : 1/(y:ℝ)≤1 := (div_le_one (by exact_mod_cast yp.pos)).mpr (by exact_mod_cast yp.one_le)
    linarith
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

noncomputable def group (B M d T : ℕ) : Finset ℕ :=
  (Ioc B T).filter (fun p => p.Prime ∧ p.Coprime M ∧ p^(d+1)≤T ∧ T<p^(d+2))

theorem group_count (B M a d T : ℕ) (hb : 2≤B) :
    (((group B M d T).biUnion (fun p => exceptional p M a T)).card:ℝ) ≤
      10*(T:ℝ)*(theta B)^d := by
  let S := group B M d T
  have mass := prime_mass S d T (fun p pm => by
    simp only [S,group,Finset.mem_filter] at pm
    exact ⟨pm.2.1,pm.2.2.2⟩)
  have each (p : ℕ) (pm : p∈S) :
      ((exceptional p M a T).card:ℝ) ≤ (2*(T:ℝ)*(theta B)^d)*(1/(p:ℝ)) := by
    simp only [S,group,Finset.mem_filter,Finset.mem_Ioc] at pm
    obtain ⟨⟨lp,_⟩,pp,cop,fit,_⟩ := pm
    have pr : 0<(p:ℝ) := by exact_mod_cast pp.pos
    have cmp : 1/(p:ℝ)≤1/((B:ℝ)+1) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast lp)
    obtain ⟨h,hh⟩ := pp.odd_of_ne_two (by omega)
    have hreal : (p:ℝ)=2*(h:ℝ)+1 := by exact_mod_cast hh
    have ratio : ((h:ℝ)+1)/(p:ℝ)≤theta B := by
      have eq : ((h:ℝ)+1)/(p:ℝ)=(1+1/(p:ℝ))/2 := by field_simp; linarith
      rw [eq]; dsimp [theta]; linarith
    have count : ((exceptional p M a T).card:ℝ) ≤ 2*(T:ℝ)*(((h:ℝ)+1)/(p:ℝ))^d/(p:ℝ) := by
      subst p; exact one_prime h M a d T pp.one_lt cop fit
    calc _ ≤ _ := count
         _ ≤ 2*(T:ℝ)*(theta B)^d/(p:ℝ) := by gcongr
         _ = _ := by ring
  have cv : (S.biUnion (fun p => exceptional p M a T)).card ≤ ∑ p ∈ S,(exceptional p M a T).card := Finset.card_biUnion_le
  calc _ ≤ ∑ p ∈ S,((exceptional p M a T).card:ℝ) := by exact_mod_cast cv
       _ ≤ ∑ p ∈ S,(2*(T:ℝ)*(theta B)^d)*(1/(p:ℝ)) := Finset.sum_le_sum each
       _ = (2*(T:ℝ)*(theta B)^d)*(∑ p ∈ S,1/(p:ℝ)) := (Finset.mul_sum ..).symm
       _ ≤ (2*(T:ℝ)*(theta B)^d)*5 := mul_le_mul_of_nonneg_left mass (by have := theta_nonneg B; positivity)
       _ = _ := by ring

noncomputable def smallStarts (B M a D T : ℕ) : Finset ℕ :=
  (range T).filter (fun t => ∃ p∈Ioc B T,p.Prime ∧ p.Coprime M ∧ p^(D+1)≤T ∧
    p∣M*t+a ∧ lowDigits p ((M*t+a)/p))

theorem sharp_cutoff (B M a D T : ℕ) (hb : 2≤B) :
    ((smallStarts B M a D T).card:ℝ) ≤ 10*(T:ℝ)*(theta B)^D/(1-theta B) := by
  let S := Ico D (T+1)
  let A := fun d : ℕ => (group B M d T).biUnion (fun p => exceptional p M a T)
  have incl : smallStarts B M a D T ⊆ S.biUnion A := by
    intro t ht
    simp only [smallStarts,Finset.mem_filter] at ht
    obtain ⟨lim,p,pm,pp,cop,fit,dv,low⟩ := ht
    have tp : T≠0 := Nat.ne_of_gt ((pow_pos pp.pos _).trans_le fit)
    let d := Nat.log p T-1
    have dle : D+1≤Nat.log p T := (Nat.le_log_iff_pow_le pp.one_lt tp).mpr fit
    have eq : d+1=Nat.log p T := by dsimp [d]; omega
    have cap := Nat.log_le_self p T
    have dm : d∈S := Finset.mem_Ico.mpr ⟨by omega,by omega⟩
    have nxt : T<p^(d+2) := by simpa only [show d+2=Nat.log p T+1 by omega] using Nat.lt_pow_succ_log_self pp.one_lt T
    have gm : p∈group B M d T := by
      simp only [group,Finset.mem_filter]
      exact ⟨pm,pp,cop,eq ▸ Nat.pow_log_le_self p tp,nxt⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨d,dm,Finset.mem_biUnion.mpr ⟨p,gm,?_⟩⟩
    simp only [exceptional,Finset.mem_filter]
    exact ⟨lim,dv,low⟩
  have cv := (Finset.card_le_card incl).trans Finset.card_biUnion_le
  have qlt := theta_lt_one B (by omega)
  have qn := theta_nonneg B
  have geom : ∑ d ∈ S,(theta B)^d ≤ (theta B)^D/(1-theta B) := by
    by_cases h : D≤T+1
    · rw [show S=Ico D (T+1) by rfl,geom_sum_Ico' qlt.ne h]
      gcongr; exact sub_le_self _ (by positivity)
    · have empty : S=∅ := Finset.Ico_eq_empty (by omega)
      rw [empty,Finset.sum_empty]; positivity
  calc _ ≤ ∑ d ∈ S,((A d).card:ℝ) := by exact_mod_cast cv
       _ ≤ ∑ d ∈ S,10*(T:ℝ)*(theta B)^d := Finset.sum_le_sum (fun d _ => group_count B M a d T hb)
       _ = (10*(T:ℝ))*(∑ d ∈ S,(theta B)^d) := (Finset.mul_sum ..).symm
       _ ≤ (10*(T:ℝ))*((theta B)^D/(1-theta B)) := mul_le_mul_of_nonneg_left geom (by positivity)
       _ = _ := by ring

end Erdos396Blocks

open Finset
open scoped Classical
namespace Erdos396Blocks

/-- Each start belongs to the unique offset given by its residue relative to the end of the block. -/
theorem starts_bound (k B M D T : ℕ) (hb : 2≤B) (hm : k+1<M)
    (smooth : ∀ p : ℕ,p.Prime → p∣M → p≤B) :
    let S := (range (M*T)).filter (fun s => M ≤ s % M+k+1 ∧ ∃ p∈s.primeFactors,
      B<p ∧ p^(D+1)≤T ∧ ∀ x∈Nat.digits p (s/p),2*x<p)
    ((S.image (fun s => s/M)).card:ℝ) ≤ ((k:ℝ)+1)*(10*(T:ℝ)*(theta B)^D/(1-theta B)) := by
  intro S
  let f := fun i : ℕ => M-1-i
  let Z := fun i => smallStarts B M (f i) D T
  have incl : S.image (fun s => s/M) ⊆ (range (k+1)).biUnion Z := by
    intro t ht
    obtain ⟨s,sm,rfl⟩ := Finset.mem_image.mp ht
    simp only [S,Finset.mem_filter] at sm
    obtain ⟨lim,near,p,pm,lo,fit,low⟩ := sm
    let i := M-1-s%M
    have modlt := Nat.mod_lt s (by omega : 0<M)
    have im : i∈range (k+1) := Finset.mem_range.mpr (by dsimp [i]; omega)
    have coord : M*(s/M)+f i=s := by
      have := Nat.mod_add_div s M
      dsimp [f,i]
      omega
    have tt : s/M<T := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa only [Nat.mul_comm] using Finset.mem_range.mp lim)
    obtain ⟨pp,dv,_⟩ := Nat.mem_primeFactors.mp pm
    have cop : p.Coprime M := pp.coprime_iff_not_dvd.mpr (fun bad => (Nat.not_le_of_lt lo) (smooth p pp bad))
    have cap := (Nat.le_self_pow (by omega : D+1≠0) p).trans fit
    apply Finset.mem_biUnion.mpr
    refine ⟨i,im,?_⟩
    simp only [Z,smallStarts,Finset.mem_filter,coord]
    exact ⟨Finset.mem_range.mpr tt,p,Finset.mem_Ioc.mpr ⟨lo,cap⟩,pp,cop,fit,dv,low⟩
  have cv := (Finset.card_le_card incl).trans Finset.card_biUnion_le
  calc _ ≤ ∑ i ∈ range (k+1),((Z i).card:ℝ) := by exact_mod_cast cv
       _ ≤ ∑ _i ∈ range (k+1),10*(T:ℝ)*(theta B)^D/(1-theta B) :=
            Finset.sum_le_sum (fun i _ => sharp_cutoff B M (f i) D T hb)
       _ = _ := by simp

private lemma logr_budget (A : ℕ) :
    let D := 2*Nat.clog 2 A
    A*2^D ≤ 3^D := by
  intro D
  let L := Nat.clog 2 A
  have al : A≤2^L := Nat.le_pow_clog (by decide : 1<2) _
  calc A*2^D ≤ 2^L*2^D := Nat.mul_le_mul_right _ al
       _ = 8^L := by
         change 2^L*2^(2*L)=8^L
         rw [pow_mul 2 2 L,←mul_pow]
         norm_num
       _ ≤ 9^L := Nat.pow_le_pow_left (by decide : 8≤9) _
       _ = 3^D := by change 9^L=3^(2*L); rw [pow_mul]; norm_num

theorem factorial_free (k B M T : ℕ) (hb : 2*k+2≤B) (hm : k+1<M)
    (smooth : ∀ p : ℕ,p.Prime → p∣M → p≤B) :
    let D := 2*Nat.clog 2 (60*B*(k+1))
    let small := (range (M*T)).filter (fun s => M ≤ s % M+k+1 ∧ ∃ p∈s.primeFactors,
      B<p ∧ p^(D+1)≤T ∧ ∀ x∈Nat.digits p (s/p),2*x<p)
    2*B*(small.image (fun s => s/M)).card≤T := by
  intro D S
  have h2 : 2≤B := by omega
  have br : 2≤(B:ℝ) := by exact_mod_cast h2
  have qr : theta B≤2/3 := by
    have inv : 1/((B:ℝ)+1)≤1/3 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp [theta]; linarith
  have qlt := theta_lt_one B (by omega)
  have thetaPos := theta_nonneg B
  have bound := starts_bound k B M D T h2 hm smooth
  let C := (S.image (fun s => s/M)).card
  change (C:ℝ)≤((k:ℝ)+1)*(10*(T:ℝ)*(theta B)^D/(1-theta B)) at bound
  have powCmp := pow_le_pow_left₀ thetaPos qr D
  have divbound : 10*(T:ℝ)*(theta B)^D/(1-theta B)≤30*(T:ℝ)*(2/3:ℝ)^D := by
    apply (div_le_iff₀ (by linarith)).mpr
    have prod := mul_le_mul_of_nonneg_left powCmp (show 0≤10*(T:ℝ) by positivity)
    have factor := mul_le_mul_of_nonneg_left (show 1/3≤1-theta B by linarith)
       (show 0≤30*(T:ℝ)*(2/3:ℝ)^D by positivity)
    linarith
  have result := bound.trans (mul_le_mul_of_nonneg_left divbound (by positivity))
  have raw : (60*B*(k+1))*2^D ≤ 3^D := logr_budget _
  have real : (60*(B:ℝ)*((k:ℝ)+1))*(2:ℝ)^D≤(3:ℝ)^D := by exact_mod_cast raw
  have cost : 60*(B:ℝ)*((k:ℝ)+1)*(2/3:ℝ)^D ≤ 1 := by
    rw [div_pow,←mul_div_assoc,div_le_one (by positivity)]
    exact real
  have res : 2*(B:ℝ)*(C:ℝ)≤T := calc
    _ ≤ 2*(B:ℝ)*(((k:ℝ)+1)*(30*(T:ℝ)*(2/3:ℝ)^D)) := mul_le_mul_of_nonneg_left result (by positivity)
    _ = (T:ℝ)*(60*(B:ℝ)*((k:ℝ)+1)*(2/3:ℝ)^D) := by ring
    _ ≤ (T:ℝ)*1 := mul_le_mul_of_nonneg_left cost (by positivity)
    _ = _ := mul_one _
  exact_mod_cast res

end Erdos396Blocks

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R2_H2_R2_H2_R1.H1 := Erdos396Blocks.factorial_free
