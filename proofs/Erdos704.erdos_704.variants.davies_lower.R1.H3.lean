import OMAReductions.R_Erdos704_erdos_704_variants_davies_lower_R1
import Mathlib
abbrev Fs:=Finset
abbrev Zm:=ZMod
abbrev Ms:=Multiset
abbrev Mx := Matrix
abbrev ES := EuclideanSpace
abbrev Qt := Quaternion
namespace OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H3_R1
open Finset Matrix MvPolynomial MeasureTheory Filter Set
open scoped Topology FourierTransform Real
theorem qK {n : ℕ} (W : Fs (Fin (n+1)->ℤ)) (h : ∀ w ∈ W,w ≠ 0) :
    ∃ (L : ℤ) (A : Mx (Fin (n+1)) (Fin (n+1)) ℤ),0 < L /\
      (∀ w,(A *ᵥ w) ⬝ᵥ (A *ᵥ w) = L^2 * (w ⬝ᵥ w)) /\
      ∀ w ∈ W,(A *ᵥ w) 0 ≠ 0:=by
  let rC (w : Fin (n+1)->ℤ) : MvPolynomial (Fin n) ℤ:=
    ((∑ i : Fin n,X i ^ 2) - 1) * C (w 0) -
      2 * ∑ i : Fin n,X i * C (w i.succ)
  have nf (w : Fin (n+1)->ℤ) (u : Fin n->ℤ) :
      eval u (rC w) = ((∑ i,u i ^ 2)-1)*w 0 - 2*∑ i,u i*w i.succ:=by
    simp [rC]
  have sv (w : Fin (n+1)->ℤ) (hn : w ≠ 0) : rC w ≠ 0:=by
    intro h
    have z (u : Fin n->ℤ):=congrArg (eval u) h
    apply hn
    funext j
    refine Fin.cases ?_ (fun i=>?_) j
    · have hz:=z 0
      rw [nf] at hz
      simpa using hz
    · have hz:=z (fun j=>if j = i then 1 else 0)
      simp [nf,ite_pow,zero_pow,ite_mul] at hz
      simpa using hz
  have nX (W : Fs (Fin (n+1)->ℤ)) (h : ∀ w ∈ W,w ≠ 0) :
      ∃ u : Fin n->ℤ,∀ w ∈ W,eval u (rC w) ≠ 0:=by
    classical
    by_contra! fail
    have sJ : (∏ w ∈ W,rC w) = 0:=by
      apply MvPolynomial.funext
      intro u
      obtain ⟨w,hw,he⟩:=fail u
      simpa using Finset.prod_eq_zero hw he
    exact (Finset.prod_ne_zero_iff.mpr (fun w hw=>sv w (h w hw))) sJ
  let reflection (v : Fin (n+1)->ℤ) : Mx (Fin (n+1)) (Fin (n+1)) ℤ:=
    (v ⬝ᵥ v) • 1 - (2 : ℤ) • vecMulVec v v
  have rL (v w : Fin (n+1)->ℤ) :
      reflection v *ᵥ w = (v ⬝ᵥ v) • w - (2 * (v ⬝ᵥ w)) • v:=by
    dsimp only [reflection]
    rw [sub_mulVec,smul_mulVec,smul_mulVec,one_mulVec,vecMulVec_mulVec]
    ext i
    simp [mul_assoc]
  have qh (v w : Fin (n+1)->ℤ) :
      (reflection v *ᵥ w) ⬝ᵥ (reflection v *ᵥ w) = (v ⬝ᵥ v)^2 * (w ⬝ᵥ w):=by
    simp only [rL,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
      smul_eq_mul]
    rw [dotProduct_comm w v]
    ring
  obtain ⟨u,hu⟩:=nX W h
  let v : Fin (n+1)->ℤ:=Fin.cons 1 u
  have dot (w) : v ⬝ᵥ w = w 0 + ∑ i,u i * w i.succ:=by
    simp [dotProduct,Fin.sum_univ_succ,v]
  have tM : v ⬝ᵥ v = 1 + ∑ i,u i^2:=by simp [dot,v,pow_two]
  refine ⟨_,reflection v,?_,qh v,?_⟩
  · rw [tM]
    positivity
  · intro w hw
    have he:=hu w hw
    rw [nf] at he
    rw [rL]
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,tM,dot]
    have hv : v 0 = 1:=rfl
    rw [hv]
    intro eq
    apply he
    linarith
theorem decay (g : ℝ->ℝ) (hg : Continuous g) :
    Tendsto (fun t : ℝ=>∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*g u) atTop (𝓝 0):=by
  classical
  let S:=Ioc (-1:ℝ) 1
  let f : ℝ->ℂ:=S.indicator fun u=>(g u : ℂ)
  have hm : MeasurableSet S:=measurableSet_Ioc
  have h:=(Real.tendsto_integral_exp_smul_cocompact f).mono_left atTop_le_cocompact
  have hr:=(Complex.continuous_re.tendsto 0).comp h
  change Tendsto _ atTop (𝓝 (0:ℝ)) at hr
  convert hr using 1
  funext t
  change _ = (∫ u : ℝ,Real.fourierChar (-(u*t)) • f u).re
  have eq : (fun u : ℝ=>Real.fourierChar (-(u*t)) • f u) =
      S.indicator (fun u=>(Complex.exp ((2*Real.pi*(-(u*t)):ℝ)*Complex.I)) * (g u : ℂ)):=by
    funext u
    by_cases hu : u ∈ S <;> simp [f,hu,Circle.smul_def,Real.fourierChar_apply]
  rw [eq,integral_indicator hm,intervalIntegral.integral_of_le (by norm_num)]
  let b (u : ℝ):=Complex.exp ((2*Real.pi*(-(u*t)):ℝ)*Complex.I) * (g u : ℂ)
  have hb : Continuous b:=by dsimp [b]; fun_prop
  have hi : IntegrableOn b S:=hb.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  change _ = (∫ u in S,b u).re
  change _ = RCLike.re (∫ u in S,b u)
  rw [← integral_re hi]
  apply setIntegral_congr_fun hm
  intro u _
  change _ = (Complex.exp (↑(2*Real.pi*(-(u*t))) * Complex.I) * (g u : ℂ)).re
  rw [Complex.mul_re,Complex.exp_re]
  simp [mul_left_comm,mul_comm,mul_assoc]
theorem oy {I : Type*} [Fintype I] [Nonempty I] (bad : Fs I)
    (g : I->ℝ) (D M ε : ℝ) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (bC : 2*D*M < ε) (frac : (bad.card:ℝ) ≤ D*Fintype.card I)
    (mZ : ∀ i ∉ bad,-(D*M) ≤ g i) (qI : ∀ i ∈ bad,-M ≤ g i) :
    0 < ε + (1/(Fintype.card I:ℝ))*∑ i,g i:=by
  classical
  let N : ℝ:=Fintype.card I
  have hn : 0 < N:=by dsimp [N]; exact_mod_cast (Fintype.card_pos (α:=I))
  have lo (i : I) : -(D*M) - (if i ∈ bad then M else 0) ≤ g i:=by
    by_cases hi : i ∈ bad
    · simp only [hi,if_true]; linarith [qI i hi,mul_nonneg hD hM]
    · simpa [hi] using mZ i hi
  have ec:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>lo i)
  simp [sum_sub_distrib] at ec
  have hbad:=mul_le_mul_of_nonneg_right frac hM
  change 0 < ε + (1/N)*_
  rw [one_div,← div_eq_inv_mul]
  suffices H : -ε < (∑ i,g i) / N by linarith
  apply (lt_div_iff₀ hn).mpr
  dsimp [N] at *
  nlinarith [mul_lt_mul_of_pos_right bC hn]
def H1 : Prop:=∀ d : ℕ,5 ≤ d->
  let sq (w : (Fin d->ℤ)) : ℝ:=∑ i,(w i : ℝ)^2
  let Sim (L : ℕ) (A : (Mx (Fin d) (Fin d) ℤ)):=∀ w : (Fin d->ℤ),sq (A *ᵥ w) = (L:ℝ)^2 * sq w
  let aF (A : (Mx (Fin d) (Fin d) ℤ)) (θ : Fin d->ℝ) (j : Fin d):=∑ i,(A i j : ℝ)*θ i
  let oz (q : ℕ) (γ : ℝ) (θ : Fin d->ℝ):=
    ∀ v : (Fin d->ℤ),(∃ i,¬ (q:ℤ) ∣ v i)->γ^2 ≤ ∑ i,(θ i - (v i:ℝ)/q)^2
  ∀ q : ℕ,0 < q->∀ δ : ℝ,0 < δ->
    ∃ (L m : ℕ) (B : Fin m->(Mx (Fin d) (Fin d) ℤ)) (γ : ℝ),0 < L /\ 0 < m /\ 0 < γ /\
    (∀ i,Sim L (B i)) /\ ∀ θ,∃ bad : Fs (Fin m),
      (bad.card:ℝ) ≤ δ*m /\ ∀ i ∉ bad,oz q γ (aF (B i) θ)
def H2 : Prop:=∀ d : ℕ,5 ≤ d->
  let sq (w : (Fin d->ℤ)) : ℝ:=∑ i,(w i : ℝ)^2
  let Sim (L : ℕ) (A : (Mx (Fin d) (Fin d) ℤ)):=∀ w : (Fin d->ℤ),sq (A *ᵥ w) = (L:ℝ)^2 * sq w
  let aB (w : (Fin d->ℤ)) (θ : Fin d->ℝ):=
    Real.cos (2*Real.pi*∑ i,(w i : ℝ)*θ i)
  let oz (q : ℕ) (γ : ℝ) (θ : Fin d->ℝ):=
    ∀ v : (Fin d->ℤ),(∃ i,¬ (q:ℤ) ∣ v i)->γ^2 ≤ ∑ i,(θ i - (v i:ℝ)/q)^2
  let aj (d : ℕ) (t : ℝ) : ℝ:=
    (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
    (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))
  ∀ (W : Fs ((Fin d->ℤ))) (δ : ℝ),0 < δ->
    (∀ w ∈ W,∃ i : Fin d,i.val < 4 /\ w i ≠ 0)->
    ∃ q : ℕ,0 < q /\ ∀ γ : ℝ,0 < γ->
      ∃ (L j : ℕ) (G : Fin j->(Mx (Fin d) (Fin d) ℤ)) (neg : Fin j->Fin j),
        0 < L /\ 0 < j /\ Function.Involutive neg /\ (∀ i,G (neg i) = -(G i)) /\
        (∀ i,Sim L (G i)) /\ ∀ θ,oz q γ θ->
        ∃ τ : ℝ,0 ≤ τ /\ ∀ w ∈ W,
          |(1/(j:ℝ))* (∑ i,aB (G i *ᵥ w) θ) - aj d (Real.sqrt (sq w)*τ)| ≤ δ
lemma nm {j : ℕ} (hj : 0 < j) (f : Fin j->ℝ) (h : ∀ i,|f i| ≤ 1) :
    |(1/(j:ℝ)) * ∑ i,f i| ≤ 1:=by
  have hj' : 0 < (j:ℝ):=by exact_mod_cast hj
  rw [abs_mul,abs_of_pos (by positivity),one_div,← div_eq_inv_mul]
  apply (div_le_iff₀ hj').mpr
  calc
    |∑ i,f i| ≤ ∑ i,|f i|:=Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin j,(1:ℝ):=Finset.sum_le_sum (fun i _=>h i)
    _ = _:=by simp
lemma jS {α : Type*} (W : Fs α) (c k r : α->ℝ) (δ z : ℝ)
    (pZ : ∀ i ∈ W,|k i - r i| ≤ δ) (pos : 0 ≤ z + ∑ i ∈ W,c i * r i) :
    -(δ * ∑ i ∈ W,|c i|) ≤ z + ∑ i ∈ W,c i * k i:=by
  have h (i) (hi : i ∈ W) : -(δ*|c i|) ≤ c i*k i - c i*r i:=by
    have h1:=mul_le_mul_of_nonneg_left (pZ i hi) (abs_nonneg (c i))
    rw [← abs_mul] at h1
    have h2:=(abs_le.mp h1).1
    linarith only [h2,mul_sub (c i) (k i) (r i),mul_comm δ |c i|]
  have hh:=Finset.sum_le_sum h
  rw [Finset.sum_neg_distrib,← Finset.mul_sum,Finset.sum_sub_distrib] at hh
  linarith
theorem main : H1->H2->OMA.R_Erdos704_erdos_704_variants_davies_lower_R1.H3:=by
  classical
  let sq {d : ℕ} (w : (Fin d->ℤ)) : ℝ:=∑ i,(w i : ℝ)^2
  let Sim {d : ℕ} (L : ℕ) (A : (Mx (Fin d) (Fin d) ℤ)):=∀ w : (Fin d->ℤ),sq (A *ᵥ w) = (L:ℝ)^2 * sq w
  let aF {d : ℕ} (A : (Mx (Fin d) (Fin d) ℤ)) (θ : Fin d->ℝ) (j : Fin d):=∑ i,(A i j : ℝ)*θ i
  let aB {d : ℕ} (w : (Fin d->ℤ)) (θ : Fin d->ℝ):=
    Real.cos (2*Real.pi*∑ i,(w i : ℝ)*θ i)
  let oz {d : ℕ} (q : ℕ) (γ : ℝ) (θ : Fin d->ℝ):=
    ∀ v : (Fin d->ℤ),(∃ i,¬ (q:ℤ) ∣ v i)->γ^2 ≤ ∑ i,(θ i - (v i:ℝ)/q)^2
  let aj (d : ℕ) (t : ℝ) : ℝ:=
    (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
    (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))
  have qN (d : ℕ) (hd : 5 ≤ d) : Tendsto (aj d) atTop (𝓝 0):=by
    have hd' : 5 ≤ (d:ℝ):=by exact_mod_cast hd
    have hc:=(Real.continuous_rpow_const (by linarith : 0 ≤ ((d:ℝ)-3)/2)).comp
      (show Continuous (fun u : ℝ=>1-u^2) by fun_prop)
    unfold aj
    simpa [aj] using (decay _ hc).div_const (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))
  have sS {ι : Type} (d : ℕ) (hd : 5 ≤ d) (W : Fs ι) (r c : ι->ℝ)
      (hr : ∀ i ∈ W,0 < r i) (cInf : ℝ)
      (hf : ∀ t : ℝ,0 ≤ t->0 ≤ cInf + ∑ i ∈ W,c i * aj d (r i * t)) : 0 ≤ cInf:=by
    have hi (i) (h : i ∈ W) : Tendsto (fun t : ℝ=>c i * aj d (r i * t)) atTop (𝓝 (0:ℝ)):=by
      simpa using ((qN d hd).comp (tendsto_id.const_mul_atTop (hr i h))).const_mul (c i)
    have hs:=tendsto_finsetSum W hi
    have hh : Tendsto (fun t : ℝ=>cInf + ∑ i ∈ W,c i * aj d (r i * t)) atTop (𝓝 cInf):=by
      simpa using hs.const_add cInf
    apply ge_of_tendsto hh
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht using hf t ht
  have eZ {d : ℕ} (A : (Mx (Fin d) (Fin d) ℤ)) (w : (Fin d->ℤ)) (θ) : aB (A *ᵥ w) θ = aB w (aF A θ):=by
    unfold aB aF
    congr 2
    simp only [mulVec,dotProduct,Int.cast_sum,Int.cast_mul,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have pS {d L K : ℕ} {A B : (Mx (Fin d) (Fin d) ℤ)} (a : Sim L A) (b : Sim K B) : Sim (L*K) (A*B):=by
    intro w
    rw [← mulVec_mulVec,a,b]
    push_cast
    ring
  have sN {d : ℕ} {w : (Fin d->ℤ)} (h : w ≠ 0) : 0 < sq w:=by
    obtain ⟨i,hi⟩ : ∃ i,w i ≠ 0:=by simpa [funext_iff] using h
    apply Finset.sum_pos' (fun j _=>sq_nonneg _) ⟨i,mem_univ _,?_⟩
    exact sq_pos_of_ne_zero (by exact_mod_cast hi)
  have kf {n : ℕ} (W : Fs ((Fin (n+1)->ℤ))) (h : ∀ w ∈ W,w ≠ 0) :
      ∃ (l : ℕ) (A : (Mx (Fin (n+1)) (Fin (n+1)) ℤ)),0 < l /\ Sim l A /\ ∀ w ∈ W,(A *ᵥ w) 0 ≠ 0:=by
    obtain ⟨L,A,hL,hs,hp⟩:=qK W h
    refine ⟨L.toNat,A,by omega,?_,hp⟩
    intro w
    have eq:=hs w
    simp only [dotProduct,← pow_two] at eq
    have oi : (L.toNat:ℝ) = (L:ℝ):=by exact_mod_cast Int.toNat_of_nonneg hL.le
    rw [oi]
    unfold sq
    exact_mod_cast eq
  intro filterH arcH d hd
  cases d with
  | zero=>omega
  | succ n=>
    let d:=n+1
    dsimp only
    intro W z c hn hf ε he
    obtain ⟨l,A,hl,hA,hproj⟩:=kf W hn
    let M:=∑ w ∈ W,|c w|
    have hM : 0 ≤ M:=Finset.sum_nonneg fun _ _=>abs_nonneg _
    let δ:=ε/(4*(M+1))
    have hδ : 0 < δ:=by dsimp [δ]; positivity
    have th : 2*δ*M < ε:=by
      have hr : δ*(4*(M+1)) = ε:=div_mul_cancel₀ _ (by positivity)
      nlinarith [mul_nonneg hδ.le hM]
    let AW:=W.image (A *ᵥ ·)
    obtain ⟨q,hq,hq'⟩:=arcH d hd AW δ hδ (by
      intro v hv
      obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hv
      exact ⟨0,by simp [d],hproj w hw⟩)
    obtain ⟨b,m,B,γ,hb,hm,hγ,hB,hfilter⟩:=filterH d hd q hq δ hδ
    obtain ⟨k,j,G,neg,hk,hj,hneg,oX,hG,harc⟩:=hq' γ hγ
    have hz : 0 ≤ z:=sS d hd W (fun w=>Real.sqrt (sq w)) c
      (fun w hw=>Real.sqrt_pos.2 (sN (hn w hw))) z hf
    let e:=Fintype.equivFin (Fin m × Fin j)
    let jf (p : Fin m × Fin j):=B p.1 * (G p.2 * A)
    let nb (p : Fin m × Fin j):=(p.1,neg p.2)
    refine ⟨b*(k*l),_,fun t=>jf (e.symm t),fun t=>e (nb (e.symm t)),
      by positivity,by simpa using Nat.mul_pos hm hj,?_,?_,?_,?_⟩
    · intro t
      simp [nb,hneg (e.symm t).2]
    · intro t
      simp [jf,nb,oX]
    · intro t
      exact pS (hB _) (pS (hG _) hA)
    · intro θ
      let K (i : Fin m) (w : (Fin d->ℤ)):=
        (1/(j:ℝ)) * ∑ a,aB (G a *ᵥ (A *ᵥ w)) (aF (B i) θ)
      let F (i : Fin m):=z + ∑ w ∈ W,c w * K i w
      obtain ⟨bad,hfrac,hgood⟩:=hfilter θ
      have qI (i : Fin m) : -M ≤ F i:=by
        have hh:=jS W c (K i) (fun _=>0) 1 z (fun w _=>by
          simp only [sub_zero]
          exact nm hj _ (fun a=>abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)) (by simpa using hz)
        simpa [M,F] using hh
      have mZ (i) (hi : i ∉ bad) : -(δ*M) ≤ F i:=by
        obtain ⟨τ,hτ,happrox⟩:=harc _ (hgood i hi)
        apply jS W c (K i) (fun w=>aj d (Real.sqrt (sq w)*((l:ℝ)*τ))) δ z
        · intro w hw
          have H:=happrox (A *ᵥ w) (Finset.mem_image_of_mem _ hw)
          change |K i w - aj d (Real.sqrt (sq (A *ᵥ w)) * τ)| ≤ δ at H
          rw [hA w,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)] at H
          simpa [K,mul_assoc,mul_left_comm,mul_comm] using H
        · exact hf _ (by positivity)
      let _ : Nonempty (Fin m):=⟨⟨0,hm⟩⟩
      have lL:=oy bad F δ M ε hδ.le hM th
        (by simpa using hfrac) mZ (fun i _=>qI i)
      change 0 < z + ε + (1/_) * ∑ t,∑ w ∈ W,c w * aB (jf (e.symm t) *ᵥ w) θ
      rw [show (∑ t,∑ w ∈ W,c w * aB (jf (e.symm t) *ᵥ w) θ) =
        ∑ p : Fin m × Fin j,∑ w ∈ W,c w * aB (jf p *ᵥ w) θ from e.symm.sum_comp (fun p=>∑ w ∈ W,c w * aB (jf p *ᵥ w) θ)]
      simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Fintype.sum_prod_type] at *
      simp only [F,K,Finset.sum_add_distrib,Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at lL
      have ec (i : Fin m) :
          (∑ w ∈ W,c w * ((1/(j:ℝ))*∑ a,aB (G a *ᵥ (A *ᵥ w)) (aF (B i) θ))) =
          (1/(j:ℝ))*∑ a,∑ w ∈ W,c w * aB (jf (i,a) *ᵥ w) θ:=by
        rw [Finset.sum_comm (s:=Finset.univ) (t:=W),Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro w _
        simp only [jf,← mulVec_mulVec,eZ (B i),Finset.mul_sum]
        ring
      simp_rw [ec] at lL
      rw [← Finset.mul_sum] at lL
      have hm' : (m:ℝ) ≠ 0:=by positivity
      have hj' : (j:ℝ) ≠ 0:=by positivity
      convert lL using 1
      field_simp
      ring
end OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H3_R1
namespace OMACombCase1
open Finset Matrix
open scoped Classical
namespace Erdos704Filter
def ay {d : ℕ} (k : ℤ) (w : Fin d->ℤ) : Prop:=
  ∀ i,k ∣ w i
def ag {d : ℕ} (L : ℕ) (A : Mx (Fin d) (Fin d) ℤ) : Prop:=
  Aᵀ * A = ((L : ℤ) ^ 2) • (1 : Mx (Fin d) (Fin d) ℤ) /\
  A * Aᵀ = ((L : ℤ) ^ 2) • (1 : Mx (Fin d) (Fin d) ℤ)
lemma jb {d : ℕ} : ag 1 (1 : Mx (Fin d) (Fin d) ℤ):=by
  constructor <;> simp
lemma ag.mul {d L₁ L₂ : ℕ} {A B : Mx (Fin d) (Fin d) ℤ}
    (hA : ag L₁ A) (hB : ag L₂ B) :
    ag (L₁ * L₂) (A * B):=by
  constructor
  · calc
      (A * B)ᵀ * (A * B) = Bᵀ * Aᵀ * (A * B):=by rw [Matrix.transpose_mul]
      _ = Bᵀ * (Aᵀ * A) * B:=by simp only [Matrix.mul_assoc]
      _ = Bᵀ * (((L₁ : ℤ) ^ 2) • (1 : Mx (Fin d) (Fin d) ℤ)) * B:=by rw [hA.1]
      _ = ((L₁ : ℤ) ^ 2) • (Bᵀ * B):=by
        rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
      _ = ((L₁ : ℤ) ^ 2) • (((L₂ : ℤ) ^ 2) • (1 : Mx (Fin d) (Fin d) ℤ)):=by rw [hB.1]
      _ = (((L₁ * L₂ : ℕ) : ℤ) ^ 2) • (1 : Mx (Fin d) (Fin d) ℤ):=by
        rw [smul_smul]; congr 1; push_cast; ring
  · calc
      (A * B) * (A * B)ᵀ = A * B * (Bᵀ * Aᵀ):=by rw [Matrix.transpose_mul]
      _ = A * (B * Bᵀ) * Aᵀ:=by simp only [Matrix.mul_assoc]
      _ = A * (((L₂ : ℤ) ^ 2) • (1 : Mx (Fin d) (Fin d) ℤ)) * Aᵀ:=by rw [hB.2]
      _ = ((L₂ : ℤ) ^ 2) • (A * Aᵀ):=by
        rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
      _ = ((L₂ : ℤ) ^ 2) • (((L₁ : ℤ) ^ 2) • (1 : Mx (Fin d) (Fin d) ℤ)):=by rw [hA.2]
      _ = (((L₁ * L₂ : ℕ) : ℤ) ^ 2) • (1 : Mx (Fin d) (Fin d) ℤ):=by
        rw [smul_smul]; congr 1; push_cast; ring
lemma ag.smul {d L : ℕ} (c : ℕ) {A : Mx (Fin d) (Fin d) ℤ}
    (hA : ag L A) : ag (c * L) ((c : ℤ) • A):=by
  constructor
  · rw [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,hA.1,smul_smul,smul_smul]
    congr 1; push_cast; ring
  · rw [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,hA.2,smul_smul,smul_smul]
    congr 1; push_cast; ring
lemma ag.mulVec_dot {d L : ℕ} {A : Mx (Fin d) (Fin d) ℤ}
    (hA : ag L A) (w : Fin d->ℤ) :
    (A *ᵥ w) ⬝ᵥ (A *ᵥ w) = (L : ℤ) ^ 2 * (w ⬝ᵥ w):=by
  calc
    (A *ᵥ w) ⬝ᵥ (A *ᵥ w) = (A *ᵥ w) ᵥ* A ⬝ᵥ w:=by rw [Matrix.dotProduct_mulVec]
    _ = (Aᵀ *ᵥ (A *ᵥ w)) ⬝ᵥ w:=by rw [← Matrix.mulVec_transpose]
    _ = ((Aᵀ * A) *ᵥ w) ⬝ᵥ w:=by rw [Matrix.mulVec_mulVec]
    _ = (((L : ℤ) ^ 2) • w) ⬝ᵥ w:=by rw [hA.1,Matrix.smul_mulVec,Matrix.one_mulVec]
    _ = (L : ℤ) ^ 2 * (w ⬝ᵥ w):=by rw [smul_dotProduct,smul_eq_mul]
lemma ag.sim {d L : ℕ} {A : Mx (Fin d) (Fin d) ℤ}
    (hA : ag L A) (w : Fin d->ℤ) :
    ∑ i,((A *ᵥ w) i : ℝ) ^ 2 = (L : ℝ) ^ 2 * ∑ i,(w i : ℝ) ^ 2:=by
  have h:=hA.mulVec_dot w
  simp only [dotProduct,← pow_two] at h
  exact_mod_cast h
lemma ag.transpose_mulVec_ne_zero {d L : ℕ} {A : Mx (Fin d) (Fin d) ℤ}
    (hL : 0 < L) (hA : ag L A) {w : Fin d->ℤ} (hw : w ≠ 0) :
    Aᵀ *ᵥ w ≠ 0:=by
  intro hz
  have h1 : A *ᵥ (Aᵀ *ᵥ w) = 0:=by rw [hz,Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec,hA.2,Matrix.smul_mulVec,Matrix.one_mulVec] at h1
  apply hw
  funext i
  have hi:=congrFun h1 i
  simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hi
  have rB : ((L : ℤ) ^ 2) ≠ 0:=pow_ne_zero 2 (Int.natCast_ne_zero.mpr (by omega))
  exact (mul_eq_zero.mp hi).resolve_left rB
lemma ag.mulVec_ne_zero {d L : ℕ} {A : Mx (Fin d) (Fin d) ℤ}
    (hL : 0 < L) (hA : ag L A) {w : Fin d->ℤ} (hw : w ≠ 0) :
    A *ᵥ w ≠ 0:=by
  intro hz
  have h1 : Aᵀ *ᵥ (A *ᵥ w) = 0:=by rw [hz,Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec,hA.1,Matrix.smul_mulVec,Matrix.one_mulVec] at h1
  apply hw
  funext i
  have hi:=congrFun h1 i
  simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hi
  have rB : ((L : ℤ) ^ 2) ≠ 0:=pow_ne_zero 2 (Int.natCast_ne_zero.mpr (by omega))
  exact (mul_eq_zero.mp hi).resolve_left rB
lemma ag.real_map {d L : ℕ} {A : Mx (Fin d) (Fin d) ℤ}
    (hA : ag L A) :
    let AR : Mx (Fin d) (Fin d) ℝ:=A.map (Int.cast : ℤ->ℝ)
    ARᵀ * AR = ((L : ℝ) ^ 2) • (1 : Mx (Fin d) (Fin d) ℝ) /\
    AR * ARᵀ = ((L : ℝ) ^ 2) • (1 : Mx (Fin d) (Fin d) ℝ):=by
  intro AR
  constructor
  · ext i j
    have hij:=congrFun (congrFun hA.1 i) j
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,Matrix.one_apply,
      smul_eq_mul,AR,Matrix.map_apply] at hij ⊢
    exact_mod_cast hij
  · ext i j
    have hij:=congrFun (congrFun hA.2 i) j
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,Matrix.one_apply,
      smul_eq_mul,AR,Matrix.map_apply] at hij ⊢
    exact_mod_cast hij
lemma ag.real_mulVec_sq {d L : ℕ} {A : Mx (Fin d) (Fin d) ℤ}
    (hA : ag L A) (r : Fin d->ℝ) :
    let AR : Mx (Fin d) (Fin d) ℝ:=A.map (Int.cast : ℤ->ℝ)
    ∑ i,((AR *ᵥ r) i) ^ 2 = (L : ℝ) ^ 2 * ∑ i,(r i) ^ 2:=by
  intro AR
  have hR:=(hA.real_map).1
  have hdot : (AR *ᵥ r) ⬝ᵥ (AR *ᵥ r) = (L : ℝ) ^ 2 * (r ⬝ᵥ r):=by
    calc
      (AR *ᵥ r) ⬝ᵥ (AR *ᵥ r) = (AR *ᵥ r) ᵥ* AR ⬝ᵥ r:=by rw [Matrix.dotProduct_mulVec]
      _ = (ARᵀ *ᵥ (AR *ᵥ r)) ⬝ᵥ r:=by rw [← Matrix.mulVec_transpose]
      _ = ((ARᵀ * AR) *ᵥ r) ⬝ᵥ r:=by rw [Matrix.mulVec_mulVec]
      _ = (((L : ℝ) ^ 2) • r) ⬝ᵥ r:=by rw [hR,Matrix.smul_mulVec,Matrix.one_mulVec]
      _ = (L : ℝ) ^ 2 * (r ⬝ᵥ r):=by rw [smul_dotProduct,smul_eq_mul]
  simpa only [dotProduct,← pow_two] using hdot
def dX {d : ℕ} (q L m : ℕ) (B : Fin m->Mx (Fin d) (Fin d) ℤ) (δ : ℝ) : Prop:=
  0 < L /\ 0 < m /\
  (∀ r : ℕ,r.Prime->r ∣ L->r ∣ q) /\
  (∀ i,ag L (B i)) /\
  ∀ w : Fin d->ℤ,w ≠ 0->
    ((univ.filter fun i : Fin m=>
      ay ((L : ℤ) ^ 2) ((B i)ᵀ *ᵥ w) /\
      ¬ ay ((q : ℤ) * (L : ℤ) ^ 2) ((B i)ᵀ *ᵥ w)).card : ℝ) ≤ δ * (m : ℝ)
lemma filter_of_alg {d q L m : ℕ} {B : Fin m->Mx (Fin d) (Fin d) ℤ} {δ : ℝ}
    (hq : 0 < q) (hδ : 0 < δ) (hF : dX q L m B δ) :
    ∃ γ : ℝ,0 < γ /\ ∀ θ : Fin d->ℝ,∃ bad : Fs (Fin m),
      (bad.card : ℝ) ≤ δ * (m : ℝ) /\
      ∀ i ∉ bad,∀ v : Fin d->ℤ,(∃ k,¬ (q : ℤ) ∣ v k)->
        γ ^ 2 ≤ ∑ k,((∑ j,(B i j k : ℝ) * θ j) - (v k : ℝ) / (q : ℝ)) ^ 2:=by
  obtain ⟨hL,hm,-,fh,halg⟩:=hF
  let γ : ℝ:=1 / (3 * (q : ℝ) * (L : ℝ))
  have hγ : 0 < γ:=by dsimp [γ]; positivity
  refine ⟨γ,hγ,fun θ=>?_⟩
  let aF (A : Mx (Fin d) (Fin d) ℤ) (k : Fin d) : ℝ:=∑ j,(A j k : ℝ) * θ j
  let oz (i : Fin m) : Prop:=
    ∀ v : Fin d->ℤ,(∃ k,¬ (q : ℤ) ∣ v k)->
      γ ^ 2 ≤ ∑ k,(aF (B i) k - (v k : ℝ) / (q : ℝ)) ^ 2
  let bad : Fs (Fin m):=univ.filter fun i=>¬ oz i
  refine ⟨bad,?_,fun i hi=>by
    have : ¬ ¬ oz i:=fun hc=>hi (mem_filter.mpr ⟨mem_univ i,hc⟩)
    exact not_not.mp this⟩
  by_cases dk : bad = ∅
  · rw [dk,card_empty,Nat.cast_zero]
    positivity
  · obtain ⟨i₀,hi₀⟩:=Finset.nonempty_iff_ne_empty.mpr dk
    have pY : ∀ i ∈ bad,∃ v : Fin d->ℤ,(∃ k,¬ (q : ℤ) ∣ v k) /\
        ∀ k,|(q : ℝ) * (L : ℝ) ^ 2 * θ k - ((B i *ᵥ v) k : ℝ)| < 1 / 3:=by
      intro i hi
      have hng : ¬ oz i:=(mem_filter.mp hi).2
      dsimp only [oz] at hng
      push Not at hng
      obtain ⟨v,hndvd,hlt⟩:=hng
      refine ⟨v,hndvd,fun k=>?_⟩
      let r : Fin d->ℝ:=fun j=>(q : ℝ) * aF (B i) j - (v j : ℝ)
      have ud : ∑ j,(r j) ^ 2 < ((q : ℝ) * γ) ^ 2:=by
        have sG : (0 : ℝ) < (q : ℝ):=by exact_mod_cast hq
        have hqne : (q : ℝ) ≠ 0:=sG.ne'
        have heq : ∑ j,(r j) ^ 2 = (q : ℝ) ^ 2 * ∑ j,(aF (B i) j - (v j : ℝ) / (q : ℝ)) ^ 2:=by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _=>?_
          dsimp only [r]
          field_simp
        rw [heq,mul_pow]
        exact mul_lt_mul_of_pos_left hlt (by positivity)
      let AR : Mx (Fin d) (Fin d) ℝ:=(B i).map (Int.cast : ℤ->ℝ)
      have hAR_r : ∀ j,(AR *ᵥ r) j = (q : ℝ) * (L : ℝ) ^ 2 * θ j - ((B i *ᵥ v) j : ℝ):=by
        intro j
        have qm : aF (B i) = ARᵀ *ᵥ θ:=by
          funext a
          simp [aF,AR,Matrix.mulVec,dotProduct]
        have ue : r = (q : ℝ) • (ARᵀ *ᵥ θ) - (fun a=>(v a : ℝ)):=by
          funext a
          simp [r,qm]
        have ls : AR *ᵥ r = (q : ℝ) • ((AR * ARᵀ) *ᵥ θ) - AR *ᵥ (fun a=>(v a : ℝ)):=by
          rw [ue,Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_mulVec]
        rw [ls,((fh i).real_map).2,Matrix.smul_mulVec,Matrix.one_mulVec]
        simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
        have tb : (AR *ᵥ fun a=>(v a : ℝ)) j = ((B i *ᵥ v) j : ℝ):=by
          simp [AR,Matrix.mulVec,dotProduct]
        rw [tb]
        ring
      have ed : ∑ j,((AR *ᵥ r) j) ^ 2 < (1 / 3 : ℝ) ^ 2:=by
        rw [(fh i).real_mulVec_sq r]
        have hLpos : (0 : ℝ) < (L : ℝ):=by exact_mod_cast hL
        have sG : (0 : ℝ) < (q : ℝ):=by exact_mod_cast hq
        calc
          (L : ℝ) ^ 2 * ∑ j,(r j) ^ 2 < (L : ℝ) ^ 2 * ((q : ℝ) * γ) ^ 2:=
            mul_lt_mul_of_pos_left ud (by positivity)
          _ = (1 / 3 : ℝ) ^ 2:=by
            dsimp only [γ]
            field_simp
      have oU : ((AR *ᵥ r) k) ^ 2 ≤ ∑ j,((AR *ᵥ r) j) ^ 2:=
        Finset.single_le_sum (f:=fun j=>((AR *ᵥ r) j) ^ 2) (fun j _=>sq_nonneg _) (mem_univ k)
      have hsq : ((q : ℝ) * (L : ℝ) ^ 2 * θ k - ((B i *ᵥ v) k : ℝ)) ^ 2 < (1 / 3 : ℝ) ^ 2:=by
        rw [← hAR_r k]
        exact lt_of_le_of_lt oU ed
      rw [abs_lt]
      constructor <;> nlinarith
    obtain ⟨v₀,hv₀_ndvd,hv₀_close⟩:=pY i₀ hi₀
    let w : Fin d->ℤ:=B i₀ *ᵥ v₀
    have hv₀_ne : v₀ ≠ 0:=by
      intro hz
      obtain ⟨k,hk⟩:=hv₀_ndvd
      rw [hz] at hk
      exact hk (dvd_zero _)
    have tU : w ≠ 0:=(fh i₀).mulVec_ne_zero hL hv₀_ne
    have cR : bad ⊆ univ.filter fun i : Fin m=>
        ay ((L : ℤ) ^ 2) ((B i)ᵀ *ᵥ w) /\
        ¬ ay ((q : ℤ) * (L : ℤ) ^ 2) ((B i)ᵀ *ᵥ w):=by
      intro i hi
      obtain ⟨v,hv_ndvd,hv_close⟩:=pY i hi
      have heq_w : B i *ᵥ v = w:=by
        funext k
        have h1:=hv_close k
        have h2:=hv₀_close k
        have hdiff : |(((B i *ᵥ v) k - w k : ℤ) : ℝ)| < 1:=by
          push_cast
          rw [abs_lt] at h1 h2 ⊢
          constructor <;> linarith
        have hlt1 : |(B i *ᵥ v) k - w k| < (1 : ℤ):=by exact_mod_cast hdiff
        rw [abs_lt] at hlt1
        omega
      have pV : (B i)ᵀ *ᵥ w = ((L : ℤ) ^ 2) • v:=by
        rw [← heq_w,Matrix.mulVec_mulVec,(fh i).1,Matrix.smul_mulVec,Matrix.one_mulVec]
      refine mem_filter.mpr ⟨mem_univ i,?_,?_⟩
      · intro k
        rw [pV]
        exact ⟨v k,rfl⟩
      · intro pK
        obtain ⟨k,hk⟩:=hv_ndvd
        have hdk:=pK k
        rw [pV] at hdk
        simp only [Pi.smul_apply,smul_eq_mul] at hdk
        obtain ⟨c,hc⟩:=hdk
        apply hk
        refine ⟨c,?_⟩
        have rB : ((L : ℤ) ^ 2) ≠ 0:=pow_ne_zero 2 (Int.natCast_ne_zero.mpr (by omega))
        have hc' : (L : ℤ) ^ 2 * v k = (L : ℤ) ^ 2 * ((q : ℤ) * c):=by linarith
        exact mul_left_cancel₀ rB hc'
    have dE : (bad.card : ℝ) ≤ ((univ.filter fun i : Fin m=>
        ay ((L : ℤ) ^ 2) ((B i)ᵀ *ᵥ w) /\
        ¬ ay ((q : ℤ) * (L : ℤ) ^ 2) ((B i)ᵀ *ᵥ w)).card : ℝ):=by
      exact_mod_cast Finset.card_le_card cR
    exact dE.trans (halg w tU)
lemma dH {q₁ q₂ a b : ℕ} (lz : Nat.Coprime q₁ q₂)
    (ha : ∀ r : ℕ,r.Prime->r ∣ a->r ∣ q₁)
    (hb : ∀ r : ℕ,r.Prime->r ∣ b->r ∣ q₂) : Nat.Coprime a b:=by
  by_contra hnc
  have hgt : 1 < Nat.gcd a b:=by
    have hne : Nat.gcd a b ≠ 1:=hnc
    by_cases hz : Nat.gcd a b = 0
    · exfalso
      have ha0 : a = 0:=(Nat.gcd_eq_zero_iff.mp hz).1
      have hb0 : b = 0:=(Nat.gcd_eq_zero_iff.mp hz).2
      have h21 : 2 ∣ q₁:=ha 2 Nat.prime_two (ha0 ▸ dvd_zero 2)
      have h22 : 2 ∣ q₂:=hb 2 Nat.prime_two (hb0 ▸ dvd_zero 2)
      have h2g : 2 ∣ Nat.gcd q₁ q₂:=Nat.dvd_gcd h21 h22
      rw [lz.gcd_eq_one] at h2g
      omega
    · omega
  let r:=(Nat.gcd a b).minFac
  have hr : r.Prime:=Nat.minFac_prime (by omega)
  have hrd : r ∣ Nat.gcd a b:=Nat.minFac_dvd _
  have hr1 : r ∣ q₁:=ha r hr (hrd.trans (Nat.gcd_dvd_left a b))
  have hr2 : r ∣ q₂:=hb r hr (hrd.trans (Nat.gcd_dvd_right a b))
  have hrg : r ∣ Nat.gcd q₁ q₂:=Nat.dvd_gcd hr1 hr2
  rw [lz.gcd_eq_one] at hrg
  exact hr.not_dvd_one hrg
lemma fV {d : ℕ} {k : ℤ} (M : Mx (Fin d) (Fin d) ℤ)
    {w : Fin d->ℤ} (h : ay k w) : ay k (M *ᵥ w):=by
  intro i
  simp only [Matrix.mulVec,dotProduct]
  exact Finset.dvd_sum fun j _=>dvd_mul_of_dvd_right (h j) (M i j)
lemma gU {d : ℕ} {a b : ℕ} (lz : Nat.Coprime a b)
    {w : Fin d->ℤ} (h : ay (a : ℤ) ((b : ℤ) • w)) : ay (a : ℤ) w:=by
  intro i
  have hi:=h i
  simp only [Pi.smul_apply,smul_eq_mul] at hi
  have rt : IsCoprime (a : ℤ) (b : ℤ):=Nat.isCoprime_iff_coprime.mpr lz
  exact rt.dvd_of_dvd_mul_left hi
lemma nN {d q₁ q₂ L₁ L₂ m₁ m₂ : ℕ}
    {B₁ : Fin m₁->Mx (Fin d) (Fin d) ℤ}
    {B₂ : Fin m₂->Mx (Fin d) (Fin d) ℤ}
    {δ₁ δ₂ : ℝ} (_hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (lz : Nat.Coprime q₁ q₂)
    (hF₁ : dX q₁ L₁ m₁ B₁ δ₁) (hF₂ : dX q₂ L₂ m₂ B₂ δ₂) :
    ∃ B : Fin (m₁ * m₂)->Mx (Fin d) (Fin d) ℤ,
      dX (q₁ * q₂) (L₁ * L₂) (m₁ * m₂) B (δ₁ + δ₂):=by
  obtain ⟨hL₁,hm₁,hsupp₁,hsim₁,halg₁⟩:=hF₁
  obtain ⟨hL₂,hm₂,hsupp₂,hsim₂,halg₂⟩:=hF₂
  let e : (Fin m₁ × Fin m₂) ≃ Fin (m₁ * m₂):=
    (Fintype.equivFin (Fin m₁ × Fin m₂)).trans
      (finCongr (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]))
  let B : Fin (m₁ * m₂)->Mx (Fin d) (Fin d) ℤ:=fun t=>
    B₁ (e.symm t).1 * B₂ (e.symm t).2
  have tz : Nat.Coprime (L₁ ^ 2) (L₂ ^ 2):=
    dH lz
      (fun r hr hd=>hsupp₁ r hr (hr.dvd_of_dvd_pow hd))
      (fun r hr hd=>hsupp₂ r hr (hr.dvd_of_dvd_pow hd))
  have sn : Nat.Coprime (q₁ * L₁ ^ 2) (q₂ * L₂ ^ 2):=
    dH lz
      (fun r hr hd=>by
        rcases hr.dvd_mul.mp hd with h1 | h2
        · exact h1
        · exact hsupp₁ r hr (hr.dvd_of_dvd_pow h2))
      (fun r hr hd=>by
        rcases hr.dvd_mul.mp hd with h1 | h2
        · exact h1
        · exact hsupp₂ r hr (hr.dvd_of_dvd_pow h2))
  refine ⟨B,Nat.mul_pos hL₁ hL₂,Nat.mul_pos hm₁ hm₂,?_,?_,?_⟩
  · intro r hr hd
    rcases hr.dvd_mul.mp hd with h1 | h2
    · exact dvd_mul_of_dvd_left (hsupp₁ r hr h1) q₂
    · exact dvd_mul_of_dvd_right (hsupp₂ r hr h2) q₁
  · intro t
    exact (hsim₁ _).mul (hsim₂ _)
  · intro w hw
    let P (t : Fin (m₁ * m₂)) : Prop:=
      ay (((L₁ * L₂ : ℕ) : ℤ) ^ 2) ((B t)ᵀ *ᵥ w) /\
      ¬ ay (((q₁ * q₂ : ℕ) : ℤ) * ((L₁ * L₂ : ℕ) : ℤ) ^ 2) ((B t)ᵀ *ᵥ w)
    let Q (pr : Fin m₁ × Fin m₂) : Prop:=
      ay (((L₁ * L₂ : ℕ) : ℤ) ^ 2) ((B₁ pr.1 * B₂ pr.2)ᵀ *ᵥ w) /\
      ¬ ay (((q₁ * q₂ : ℕ) : ℤ) * ((L₁ * L₂ : ℕ) : ℤ) ^ 2) ((B₁ pr.1 * B₂ pr.2)ᵀ *ᵥ w)
    have bv : ((univ.filter P).card : ℝ) =
        ∑ i : Fin m₁,∑ j : Fin m₂,if Q (i,j) then (1 : ℝ) else 0:=by
      have tZ : ((univ.filter P).card : ℝ) = ∑ t : Fin (m₁ * m₂),if P t then (1 : ℝ) else 0:=by
        rw [Finset.sum_boole]
      have rc:=Fintype.sum_prod_type (f:=fun pr : Fin m₁ × Fin m₂=>if Q pr then (1 : ℝ) else 0)
      rw [tZ,← rc]
      symm
      refine Fintype.sum_equiv e (fun pr=>if Q pr then (1 : ℝ) else 0)
        (fun t=>if P t then (1 : ℝ) else 0) fun pr=>?_
      simp only [P,Q,B,Equiv.symm_apply_apply]
    rw [bv]
    let Hit₁ (i : Fin m₁) : Prop:=
      ay ((L₁ : ℤ) ^ 2) ((B₁ i)ᵀ *ᵥ w) /\
      ¬ ay ((q₁ : ℤ) * (L₁ : ℤ) ^ 2) ((B₁ i)ᵀ *ᵥ w)
    have pE : ∀ i : Fin m₁,
        (∑ j : Fin m₂,if Q (i,j) then (1 : ℝ) else 0) ≤
          (if Hit₁ i then (m₂ : ℝ) else 0) + δ₂ * (m₂ : ℝ):=by
      intro i
      by_cases hi : Hit₁ i
      · rw [if_pos hi]
        have hle : (∑ j : Fin m₂,if Q (i,j) then (1 : ℝ) else 0) ≤ ∑ _j : Fin m₂,(1 : ℝ):=
          Finset.sum_le_sum fun j _=>by split_ifs <;> norm_num
        simp only [Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hle
        have hnonneg : 0 ≤ δ₂ * (m₂ : ℝ):=by positivity
        linarith
      · rw [if_neg hi,zero_add]
        let u : Fin d->ℤ:=(B₁ i)ᵀ *ᵥ w
        have tW : u ≠ 0:=(hsim₁ i).transpose_mulVec_ne_zero hL₁ hw
        have tg : ∀ j : Fin m₂,Q (i,j)->
            ay ((L₂ : ℤ) ^ 2) ((B₂ j)ᵀ *ᵥ u) /\
            ¬ ay ((q₂ : ℤ) * (L₂ : ℤ) ^ 2) ((B₂ j)ᵀ *ᵥ u):=by
          intro j ⟨hd1,hnd2⟩
          have heq_v : (B₁ i * B₂ j)ᵀ *ᵥ w = (B₂ j)ᵀ *ᵥ u:=by
            rw [Matrix.transpose_mul,Matrix.mulVec_mulVec]
          rw [heq_v] at hd1 hnd2
          have hdL₁ : ay ((L₁ : ℤ) ^ 2) ((B₂ j)ᵀ *ᵥ u):=fun k=>
            dvd_trans ⟨(L₂ : ℤ) ^ 2,by push_cast; ring⟩ (hd1 k)
          have hdL₂ : ay ((L₂ : ℤ) ^ 2) ((B₂ j)ᵀ *ᵥ u):=fun k=>
            dvd_trans ⟨(L₁ : ℤ) ^ 2,by push_cast; ring⟩ (hd1 k)
          have hdL₁_u : ay ((L₁ : ℤ) ^ 2) u:=by
            have ls:=fV (B₂ j) hdL₁
            rw [Matrix.mulVec_mulVec,(hsim₂ j).2,Matrix.smul_mulVec,Matrix.one_mulVec] at ls
            exact_mod_cast gU tz (by exact_mod_cast ls)
          have hdq₁_u : ay ((q₁ : ℤ) * (L₁ : ℤ) ^ 2) u:=by
            by_contra hc
            exact hi ⟨hdL₁_u,hc⟩
          have hdq₁_v : ay ((q₁ : ℤ) * (L₁ : ℤ) ^ 2) ((B₂ j)ᵀ *ᵥ u):=
            fV (B₂ j)ᵀ hdq₁_u
          refine ⟨hdL₂,fun hdq₂_v=>hnd2 fun k=>?_⟩
          have rt : IsCoprime ((q₁ * L₁ ^ 2 : ℕ) : ℤ) ((q₂ * L₂ ^ 2 : ℕ) : ℤ):=
            Nat.isCoprime_iff_coprime.mpr sn
          have h1k : ((q₁ * L₁ ^ 2 : ℕ) : ℤ) ∣ ((B₂ j)ᵀ *ᵥ u) k:=by exact_mod_cast hdq₁_v k
          have h2k : ((q₂ * L₂ ^ 2 : ℕ) : ℤ) ∣ ((B₂ j)ᵀ *ᵥ u) k:=by exact_mod_cast hdq₂_v k
          have rc:=rt.mul_dvd h1k h2k
          have sd :
              ((q₁ * L₁ ^ 2 : ℕ) : ℤ) * ((q₂ * L₂ ^ 2 : ℕ) : ℤ) =
                ((q₁ * q₂ : ℕ) : ℤ) * ((L₁ * L₂ : ℕ) : ℤ) ^ 2:=by
            push_cast; ring
          rwa [sd] at rc
        have hle_j : (∑ j : Fin m₂,if Q (i,j) then (1 : ℝ) else 0) ≤
            ((univ.filter fun j : Fin m₂=>
              ay ((L₂ : ℤ) ^ 2) ((B₂ j)ᵀ *ᵥ u) /\
              ¬ ay ((q₂ : ℤ) * (L₂ : ℤ) ^ 2) ((B₂ j)ᵀ *ᵥ u)).card : ℝ):=by
          rw [← Finset.sum_boole]
          refine Finset.sum_le_sum fun j _=>?_
          by_cases hqij : Q (i,j)
          · rw [if_pos hqij,if_pos (tg j hqij)]
          · rw [if_neg hqij]; split_ifs <;> norm_num
        exact hle_j.trans (halg₂ u tW)
    calc
      (∑ i : Fin m₁,∑ j : Fin m₂,if Q (i,j) then (1 : ℝ) else 0)
          ≤ ∑ i : Fin m₁,((if Hit₁ i then (m₂ : ℝ) else 0) + δ₂ * (m₂ : ℝ)):=
        Finset.sum_le_sum fun i _=>pE i
      _ = ((univ.filter Hit₁).card : ℝ) * (m₂ : ℝ) + (m₁ : ℝ) * (δ₂ * (m₂ : ℝ)):=by
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_boole,Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _=>?_
          split_ifs <;> ring
        · simp
      _ ≤ (δ₁ * (m₁ : ℝ)) * (m₂ : ℝ) + (m₁ : ℝ) * (δ₂ * (m₂ : ℝ)):=by
        have h1:=halg₁ w hw
        have hm₂_nn : (0 : ℝ) ≤ (m₂ : ℝ):=Nat.cast_nonneg m₂
        nlinarith
      _ = (δ₁ + δ₂) * ((m₁ * m₂ : ℕ) : ℝ):=by push_cast; ring
lemma algFilter_of_primePower {d : ℕ}
    (hpp : ∀ p a : ℕ,p.Prime->1 ≤ a->∀ δ : ℝ,0 < δ->
      ∃ (L m : ℕ) (B : Fin m->Mx (Fin d) (Fin d) ℤ),dX (p ^ a) L m B δ) :
    ∀ q : ℕ,0 < q->∀ δ : ℝ,0 < δ->
      ∃ (L m : ℕ) (B : Fin m->Mx (Fin d) (Fin d) ℤ),dX q L m B δ:=by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih=>
    intro hq δ hδ
    by_cases hq1 : q = 1
    · subst hq1
      refine ⟨1,1,fun _=>(1 : Mx (Fin d) (Fin d) ℤ),by omega,by omega,
        fun r hr hd=>by exact absurd hd hr.not_dvd_one,fun _=>jb,fun w _=>?_⟩
      dsimp only
      have dk : (univ.filter fun _ : Fin 1=>
          ay (((1 : ℕ) : ℤ) ^ 2) ((1 : Mx (Fin d) (Fin d) ℤ)ᵀ *ᵥ w) /\
          ¬ ay (((1 : ℕ) : ℤ) * ((1 : ℕ) : ℤ) ^ 2) ((1 : Mx (Fin d) (Fin d) ℤ)ᵀ *ᵥ w)) = ∅:=by
        ext i
        simp [ay]
      rw [dk,card_empty,Nat.cast_zero]
      positivity
    · let p:=q.minFac
      have hp : p.Prime:=Nat.minFac_prime hq1
      have hpd : p ∣ q:=Nat.minFac_dvd q
      let a:=q.factorization p
      have ha : 1 ≤ a:=by
        have eN : 0 < q.factorization p:=hp.factorization_pos_of_dvd (by omega) hpd
        omega
      let q₁:=p ^ a
      let q₂:=q / q₁
      have hq₁_dvd : q₁ ∣ q:=Nat.ordProj_dvd q p
      have qZ : q₁ * q₂ = q:=Nat.mul_div_cancel' hq₁_dvd
      have hq₁_ge : 2 ≤ q₁:=by
        have h1 : p ≤ p ^ a:=Nat.le_self_pow (by omega) p
        have h2 : 2 ≤ p:=hp.two_le
        omega
      have hq₂_pos : 0 < q₂:=by
        rcases Nat.eq_zero_or_pos q₂ with h0 | eN
        · rw [h0,mul_zero] at qZ; omega
        · exact eN
      by_cases hq₂1 : q₂ = 1
      · have heq : q = p ^ a:=by rw [← qZ,hq₂1,mul_one]
        rw [heq]
        exact hpp p a hp ha δ hδ
      · have hq₂_lt : q₂ < q:=by nlinarith
        have lz : Nat.Coprime q₁ q₂:=
          (Nat.coprime_ordCompl hp (show q ≠ 0 by omega)).pow_left a
        obtain ⟨L₁,m₁,B₁,hF₁⟩:=hpp p a hp ha (δ / 2) (by linarith)
        obtain ⟨L₂,m₂,B₂,hF₂⟩:=ih q₂ hq₂_lt hq₂_pos (δ / 2) (by linarith)
        obtain ⟨B,hF⟩:=nN (by linarith) (by linarith) lz hF₁ hF₂
        rw [qZ,add_halves] at hF
        exact ⟨L₁ * L₂,m₁ * m₂,B,hF⟩
noncomputable def vecVal {d : ℕ} (p : ℕ) (w : Fin d->ℤ) : ℕ:=
  if h : (univ.filter fun i : Fin d=>w i ≠ 0).Nonempty then
    ((univ.filter fun i : Fin d=>w i ≠ 0).image (fun i=>padicValNat p (w i).natAbs)).min'
      (Finset.Nonempty.image h _)
  else 0
lemma bJ {p k : ℕ} (hp : p.Prime) {x : ℤ} (hx : x ≠ 0) :
    ((p : ℤ) ^ k ∣ x) ↔ k ≤ padicValNat p x.natAbs:=by
  have h1 : ((p : ℤ) ^ k ∣ x) ↔ (p ^ k ∣ x.natAbs):=by
    rw [← Int.natCast_pow,Int.natCast_dvd]
  rw [h1]
  exact padicValNat_dvd_iff_le_of_ne_one hp.ne_one (Int.natAbs_ne_zero.mpr hx)
lemma aE {d p k : ℕ} (hp : p.Prime) {w : Fin d->ℤ} (hw : w ≠ 0) :
    ay ((p : ℤ) ^ k) w ↔ k ≤ vecVal p w:=by
  have hne : (univ.filter fun i : Fin d=>w i ≠ 0).Nonempty:=by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hw
    funext i
    by_contra hi
    have : i ∈ univ.filter fun j : Fin d=>w j ≠ 0:=mem_filter.mpr ⟨mem_univ i,hi⟩
    rw [h] at this
    exact notMem_empty i this
  unfold vecVal
  rw [dif_pos hne,Finset.le_min'_iff]
  constructor
  · intro hd m hm
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hm
    have hwi : w i ≠ 0:=(mem_filter.mp hi).2
    exact (bJ hp hwi).mp (hd i)
  · intro hle i
    by_cases hwi : w i = 0
    · rw [hwi]; exact dvd_zero _
    · rw [bJ hp hwi]
      exact hle _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ i,hwi⟩,rfl⟩)
lemma em {d p c : ℕ} (hp : p.Prime) {w : Fin d->ℤ} (hw : w ≠ 0) :
    vecVal p (((p : ℤ) ^ c) • w) = c + vecVal p w:=by
  have hpne : ((p : ℤ) ^ c) ≠ 0:=pow_ne_zero c (Int.natCast_ne_zero.mpr hp.ne_zero)
  have ra : ((p : ℤ) ^ c) • w ≠ 0:=by
    intro hz
    apply hw
    funext i
    have hi:=congrFun hz i
    simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left hpne
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hd : ay ((p : ℤ) ^ (c + vecVal p w + 1)) (((p : ℤ) ^ c) • w):=
      (aE hp ra).mpr (by omega)
    have hd' : ay ((p : ℤ) ^ (vecVal p w + 1)) w:=by
      intro i
      obtain ⟨t,ht⟩:=hd i
      simp only [Pi.smul_apply,smul_eq_mul] at ht
      refine ⟨t,?_⟩
      have ht' : (p : ℤ) ^ c * w i = (p : ℤ) ^ c * ((p : ℤ) ^ (vecVal p w + 1) * t):=by
        rw [ht,← mul_assoc,← pow_add,add_assoc]
      exact mul_left_cancel₀ hpne ht'
    have:=(aE hp hw).mp hd'
    omega
  · rw [← aE hp ra]
    have hd : ay ((p : ℤ) ^ vecVal p w) w:=(aE hp hw).mpr le_rfl
    intro i
    obtain ⟨t,ht⟩:=hd i
    refine ⟨t,?_⟩
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [ht,pow_add,mul_assoc]
lemma gf {d p : ℕ} (hp : p.Prime) {w : Fin d->ℤ} (hw : w ≠ 0) :
    ∃ w₀ : Fin d->ℤ,w = ((p : ℤ) ^ vecVal p w) • w₀ /\ ¬ ay (p : ℤ) w₀ /\ w₀ ≠ 0:=by
  have hd : ay ((p : ℤ) ^ vecVal p w) w:=(aE hp hw).mpr le_rfl
  let w₀ : Fin d->ℤ:=fun i=>w i / (p : ℤ) ^ vecVal p w
  have heq : w = ((p : ℤ) ^ vecVal p w) • w₀:=by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,w₀]
    exact (Int.mul_ediv_cancel' (hd i)).symm
  have hnd : ¬ ay (p : ℤ) w₀:=by
    intro h
    have hd1 : ay ((p : ℤ) ^ (vecVal p w + 1)) w:=by
      intro i
      have hi : w i = (p : ℤ) ^ vecVal p w * w₀ i:=by
        simpa [Pi.smul_apply,smul_eq_mul] using congrFun heq i
      rw [hi,pow_succ]
      obtain ⟨t,ht⟩:=h i
      exact ⟨t,by rw [ht]; ring⟩
    have:=(aE hp hw).mp hd1
    omega
  have hne : w₀ ≠ 0:=by
    intro hz
    rw [hz,smul_zero] at heq
    exact hw heq
  exact ⟨w₀,heq,hnd,hne⟩
lemma ic {d p s : ℕ} (hp : p.Prime) {A : Mx (Fin d) (Fin d) ℤ}
    (hA : ag (p ^ s) A) {w₀ : Fin d->ℤ} (hnd : ¬ ay (p : ℤ) w₀) :
    vecVal p (Aᵀ *ᵥ w₀) ≤ 2 * s:=by
  have hw₀ : w₀ ≠ 0:=fun hz=>hnd (hz ▸ fun _=>dvd_zero _)
  have hne : Aᵀ *ᵥ w₀ ≠ 0:=hA.transpose_mulVec_ne_zero (pow_pos hp.pos s) hw₀
  by_contra hgt
  push Not at hgt
  have hd : ay ((p : ℤ) ^ (2 * s + 1)) (Aᵀ *ᵥ w₀):=(aE hp hne).mpr (by omega)
  have ls:=fV A hd
  rw [Matrix.mulVec_mulVec,hA.2,Matrix.smul_mulVec,Matrix.one_mulVec] at ls
  apply hnd
  intro i
  obtain ⟨t,ht⟩:=ls i
  simp only [Pi.smul_apply,smul_eq_mul] at ht
  refine ⟨t,?_⟩
  have hne_p : ((p : ℤ) ^ (2 * s)) ≠ 0:=pow_ne_zero (2 * s) (Int.natCast_ne_zero.mpr hp.ne_zero)
  have ht' : (p : ℤ) ^ (2 * s) * w₀ i = (p : ℤ) ^ (2 * s) * ((p : ℤ) * t):=by
    calc
      (p : ℤ) ^ (2 * s) * w₀ i = ((p ^ s : ℕ) : ℤ) ^ 2 * w₀ i:=by
        push_cast; rw [← pow_mul,mul_comm s 2]
      _ = (p : ℤ) ^ (2 * s + 1) * t:=ht
      _ = (p : ℤ) ^ (2 * s) * ((p : ℤ) * t):=by rw [pow_succ]; ring
  exact mul_left_cancel₀ hne_p ht'
lemma jN {d : ℕ} (S : Fs (Fin d)) (i₀ : Fin d) :
    ((univ : Fs (Equiv.Perm (Fin d))).filter fun σ=>σ i₀ ∈ S).card * d =
      S.card * Fintype.card (Equiv.Perm (Fin d)):=by
  have oq : ∀ j₁ j₂ : Fin d,
      ((univ : Fs (Equiv.Perm (Fin d))).filter fun σ=>σ i₀ = j₁).card =
      ((univ : Fs (Equiv.Perm (Fin d))).filter fun σ=>σ i₀ = j₂).card:=by
    intro j₁ j₂
    refine Finset.card_bij (fun σ _=>Equiv.swap j₁ j₂ * σ) ?_ ?_ ?_
    · intro σ hσ
      have h1 : σ i₀ = j₁:=(mem_filter.mp hσ).2
      exact mem_filter.mpr ⟨mem_univ _,by simp [Equiv.Perm.mul_apply,h1]⟩
    · intro σ₁ _ σ₂ _ heq
      exact mul_left_cancel heq
    · intro τ hτ
      have h2 : τ i₀ = j₂:=(mem_filter.mp hτ).2
      refine ⟨Equiv.swap j₁ j₂ * τ,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · simp [Equiv.Perm.mul_apply,h2]
      · rw [← mul_assoc,Equiv.swap_mul_self,one_mul]
  let c:=((univ : Fs (Equiv.Perm (Fin d))).filter fun σ=>σ i₀ = i₀).card
  have qX : Fintype.card (Equiv.Perm (Fin d)) = d * c:=by
    have oY : (univ : Fs (Equiv.Perm (Fin d))).card =
        ∑ j : Fin d,((univ : Fs (Equiv.Perm (Fin d))).filter fun σ=>σ i₀ = j).card:=by
      rw [← Finset.card_biUnion]
      · congr 1; ext σ; simp
      · intro j₁ _ j₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro σ h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [← Finset.card_univ,oY]
    have mT : ∀ j : Fin d,
        ((univ : Fs (Equiv.Perm (Fin d))).filter fun σ=>σ i₀ = j).card = c:=
      fun j=>oq j i₀
    simp [mT]
  have te : ((univ : Fs (Equiv.Perm (Fin d))).filter fun σ=>σ i₀ ∈ S).card =
      S.card * c:=by
    have oY : ((univ : Fs (Equiv.Perm (Fin d))).filter fun σ=>σ i₀ ∈ S) =
        S.biUnion (fun j=>(univ : Fs (Equiv.Perm (Fin d))).filter fun σ=>σ i₀ = j):=by
      ext σ; simp
    rw [oY,Finset.card_biUnion]
    · have mT : ∀ j ∈ S,
          ((univ : Fs (Equiv.Perm (Fin d))).filter fun σ=>σ i₀ = j).card = c:=
        fun j _=>oq j i₀
      rw [Finset.sum_congr rfl mT,Finset.sum_const,smul_eq_mul]
    · intro j₁ _ j₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro σ h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  rw [qX,te]
  ring
lemma gT {d : ℕ} {A B : Fs (Fin d)} (dE : A.card = B.card) :
    ∃ τ : Equiv.Perm (Fin d),∀ i,τ i ∈ B ↔ i ∈ A:=by
  have rx : (Aᶜ : Fs (Fin d)).card = (Bᶜ : Fs (Fin d)).card:=by
    rw [Finset.card_compl,Finset.card_compl,dE]
  let e₁ : {x // x ∈ A} ≃ {y // y ∈ B}:=Finset.equivOfCardEq dE
  let e₂ : {x // x ∈ Aᶜ} ≃ {y // y ∈ Bᶜ}:=Finset.equivOfCardEq rx
  let f : Fin d->Fin d:=fun i=>
    if hi : i ∈ A then (e₁ ⟨i,hi⟩).1 else (e₂ ⟨i,mem_compl.mpr hi⟩).1
  let g : Fin d->Fin d:=fun j=>
    if hj : j ∈ B then (e₁.symm ⟨j,hj⟩).1 else (e₂.symm ⟨j,mem_compl.mpr hj⟩).1
  have hfg : ∀ i,g (f i) = i:=by
    intro i
    by_cases hi : i ∈ A
    · have hfi : f i ∈ B:=by dsimp [f]; rw [dif_pos hi]; exact (e₁ ⟨i,hi⟩).2
      dsimp [g]; rw [dif_pos hfi]
      have : (⟨f i,hfi⟩ : {y // y ∈ B}) = e₁ ⟨i,hi⟩:=by
        apply Subtype.ext; dsimp [f]; rw [dif_pos hi]
      rw [this,Equiv.symm_apply_apply]
    · have hfi : f i ∉ B:=by
        dsimp [f]; rw [dif_neg hi]; exact mem_compl.mp (e₂ ⟨i,mem_compl.mpr hi⟩).2
      dsimp [g]; rw [dif_neg hfi]
      have : (⟨f i,mem_compl.mpr hfi⟩ : {y // y ∈ Bᶜ}) = e₂ ⟨i,mem_compl.mpr hi⟩:=by
        apply Subtype.ext; dsimp [f]; rw [dif_neg hi]
      rw [this,Equiv.symm_apply_apply]
  have hgf : ∀ j,f (g j) = j:=by
    intro j
    by_cases hj : j ∈ B
    · have hgj : g j ∈ A:=by dsimp [g]; rw [dif_pos hj]; exact (e₁.symm ⟨j,hj⟩).2
      dsimp [f]; rw [dif_pos hgj]
      have : (⟨g j,hgj⟩ : {x // x ∈ A}) = e₁.symm ⟨j,hj⟩:=by
        apply Subtype.ext; dsimp [g]; rw [dif_pos hj]
      rw [this,Equiv.apply_symm_apply]
    · have hgj : g j ∉ A:=by
        dsimp [g]; rw [dif_neg hj]; exact mem_compl.mp (e₂.symm ⟨j,mem_compl.mpr hj⟩).2
      dsimp [f]; rw [dif_neg hgj]
      have : (⟨g j,mem_compl.mpr hgj⟩ : {x // x ∈ Aᶜ}) = e₂.symm ⟨j,mem_compl.mpr hj⟩:=by
        apply Subtype.ext; dsimp [g]; rw [dif_neg hj]
      rw [this,Equiv.apply_symm_apply]
  refine ⟨⟨f,g,hfg,hgf⟩,fun i=>?_⟩
  change f i ∈ B ↔ i ∈ A
  by_cases hi : i ∈ A
  · simp [f,hi,(e₁ ⟨i,hi⟩).2]
  · have : (e₂ ⟨i,mem_compl.mpr hi⟩).1 ∉ B:=mem_compl.mp (e₂ ⟨i,mem_compl.mpr hi⟩).2
    simp [f,hi,this]
lemma bH {d : ℕ} (S₀ S : Fs (Fin d))
    (dE : S.card = S₀.card) :
    ((univ : Fs (Equiv.Perm (Fin d))).filter fun σ=>∀ i,σ i ∈ S₀ ↔ i ∈ S).card *
      d.choose S₀.card = Fintype.card (Equiv.Perm (Fin d)):=by
  let r:=S₀.card
  let np : Fs (Fs (Fin d)):=(univ : Fs (Fin d)).powersetCard r
  have pe : np.card = d.choose r:=by
    simp [np,Finset.card_powersetCard]
  have oq : ∀ T₁ ∈ np,∀ T₂ ∈ np,
      ((univ : Fs (Equiv.Perm (Fin d))).filter fun σ=>∀ i,σ i ∈ S₀ ↔ i ∈ T₁).card =
      ((univ : Fs (Equiv.Perm (Fin d))).filter fun σ=>∀ i,σ i ∈ S₀ ↔ i ∈ T₂).card:=by
    intro T₁ hT₁ T₂ hT₂
    have hc1 : T₁.card = r:=(mem_powersetCard.mp hT₁).2
    have hc2 : T₂.card = r:=(mem_powersetCard.mp hT₂).2
    obtain ⟨τ,hτ⟩:=gT (A:=T₂) (B:=T₁) (by omega)
    refine Finset.card_bij (fun σ _=>σ * τ) ?_ ?_ ?_
    · intro σ hσ
      have h1:=(mem_filter.mp hσ).2
      refine mem_filter.mpr ⟨mem_univ _,fun i=>?_⟩
      simp only [Equiv.Perm.mul_apply]
      rw [h1 (τ i),hτ i]
    · intro σ₁ _ σ₂ _ heq
      exact mul_right_cancel heq
    · intro ρ hρ
      have h2:=(mem_filter.mp hρ).2
      refine ⟨ρ * τ⁻¹,mem_filter.mpr ⟨mem_univ _,fun i=>?_⟩,by simp⟩
      simp only [Equiv.Perm.mul_apply]
      rw [h2 (τ⁻¹ i),← hτ (τ⁻¹ i)]
      simp
  have hS_in : S ∈ np:=mem_powersetCard.mpr ⟨subset_univ S,dE⟩
  let c:=((univ : Fs (Equiv.Perm (Fin d))).filter fun σ=>∀ i,σ i ∈ S₀ ↔ i ∈ S).card
  have oY : (univ : Fs (Equiv.Perm (Fin d))) =
      np.biUnion (fun T=>(univ : Fs (Equiv.Perm (Fin d))).filter fun σ=>∀ i,σ i ∈ S₀ ↔ i ∈ T):=by
    ext σ
    simp only [mem_univ,mem_biUnion,mem_filter,true_and,true_iff]
    let T:=univ.filter fun i=>σ i ∈ S₀
    have os : T.card = r:=by
      have : T = S₀.map σ.symm.toEmbedding:=by
        ext i; simp [T]
      rw [this,Finset.card_map]
    exact ⟨T,mem_powersetCard.mpr ⟨subset_univ T,os⟩,fun i=>by simp [T]⟩
  have htot : Fintype.card (Equiv.Perm (Fin d)) = np.card * c:=by
    rw [← Finset.card_univ,oY,Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun T hT=>oq T hT S hS_in),Finset.sum_const,smul_eq_mul]
    · intro T₁ _ T₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro σ h1 h2
      apply hne
      ext i
      rw [← (mem_filter.mp h1).2 i,(mem_filter.mp h2).2 i]
  rw [htot,pe]
  ring
lemma ig {d : ℕ} (P : (Fin d->Bool)->Prop) [DecidablePred P] (i₀ : Fin d)
    (hcover : ∀ ε : Fin d->Bool,P ε \/ P (Function.update ε i₀ (!ε i₀))) :
    Fintype.card (Fin d->Bool) ≤ 2 * ((univ : Fs (Fin d->Bool)).filter P).card:=by
  let nb : (Fin d->Bool)->(Fin d->Bool):=fun ε=>Function.update ε i₀ (!ε i₀)
  have lu : Function.Involutive nb:=by
    intro ε; funext j
    by_cases hj : j = i₀
    · subst hj; simp [nb]
    · simp [nb,hj]
  have pM :
      ((univ : Fs (Fin d->Bool)).filter fun ε=>P (nb ε)).card =
      ((univ : Fs (Fin d->Bool)).filter P).card:=by
    refine Finset.card_bij (fun ε _=>nb ε) ?_ ?_ ?_
    · intro ε hε; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hε).2⟩
    · intro ε₁ _ ε₂ _ heq; exact lu.injective heq
    · intro ε hε
      exact ⟨nb ε,mem_filter.mpr ⟨mem_univ _,by rw [lu ε]; exact (mem_filter.mp hε).2⟩,
        lu ε⟩
  have tc : (univ : Fs (Fin d->Bool)) ⊆
      ((univ : Fs (Fin d->Bool)).filter P) ∪
      ((univ : Fs (Fin d->Bool)).filter fun ε=>P (nb ε)):=by
    intro ε _
    rcases hcover ε with h1 | h2
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ ε,h1⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ ε,h2⟩)
  have hle:=(Finset.card_le_card tc).trans (Finset.card_union_le _ _)
  rw [Finset.card_univ,pM] at hle
  omega
lemma ie {d : ℕ} (S : Fs (Fin d)) (hS : S.Nonempty)
    (Q : (Fin d->Bool)->Prop) [DecidablePred Q]
    (huniq : ∀ k₀ ∈ S,∀ ε₁ ε₂ : Fin d->Bool,
      Q ε₁->Q ε₂->ε₁ k₀ = ε₂ k₀->∀ k ∈ S,ε₁ k = ε₂ k) :
    ((univ : Fs (Fin d->Bool)).filter Q).card * 2 ^ (S.card - 1) ≤
      Fintype.card (Fin d->Bool):=by
  obtain ⟨k₀,hk₀⟩:=hS
  let T:=S.erase k₀
  have os : T.card = S.card - 1:=Finset.card_erase_of_mem hk₀
  let Φ : {ε : Fin d->Bool // Q ε} × (T->Bool)->(Fin d->Bool):=
    fun ⟨⟨ε,_⟩,b⟩ i=>if hi : i ∈ T then xor (ε i) (b ⟨i,hi⟩) else ε i
  have hΦ_inj : Function.Injective Φ:=by
    rintro ⟨⟨ε₁,hQ₁⟩,b₁⟩ ⟨⟨ε₂,hQ₂⟩,b₂⟩ heq
    have hk₀_nt : k₀ ∉ T:=notMem_erase k₀ S
    have heq_k₀ : ε₁ k₀ = ε₂ k₀:=by
      have h:=congrFun heq k₀
      simpa [Φ,hk₀_nt] using h
    have heq_S : ∀ k ∈ S,ε₁ k = ε₂ k:=huniq k₀ hk₀ ε₁ ε₂ hQ₁ hQ₂ heq_k₀
    have hε : ε₁ = ε₂:=by
      funext i
      by_cases hi : i ∈ S
      · exact heq_S i hi
      · have hi_nt : i ∉ T:=fun hc=>hi (mem_of_mem_erase hc)
        have h:=congrFun heq i
        simpa [Φ,hi_nt] using h
    have hb : b₁ = b₂:=by
      funext ⟨i,hi⟩
      have h:=congrFun heq i
      simp only [Φ,dif_pos hi,hε] at h
      cases ε₂ i <;> cases h1 : b₁ ⟨i,hi⟩ <;> cases h2 : b₂ ⟨i,hi⟩ <;> simp_all
    cases hε
    cases hb
    rfl
  have hle:=Fintype.card_le_of_injective Φ hΦ_inj
  rw [Fintype.card_prod,Fintype.card_pi] at hle
  simp only [Fintype.card_bool,Finset.prod_const,Finset.card_univ,Fintype.card_coe,os] at hle
  have ql : Fintype.card {ε : Fin d->Bool // Q ε} =
      ((univ : Fs (Fin d->Bool)).filter Q).card:=by
    rw [Fintype.card_subtype]
  rw [ql] at hle
  exact hle
def ad {d : ℕ} (u₀ : Fin d->ℤ) (σ : Equiv.Perm (Fin d)) (ε : Fin d->Bool)
    (i : Fin d) : ℤ:=
  (if ε i then (1 : ℤ) else -1) * u₀ (σ i)
lemma bU {d : ℕ} (u₀ : Fin d->ℤ) (σ : Equiv.Perm (Fin d))
    (ε : Fin d->Bool) : ad u₀ σ ε ⬝ᵥ ad u₀ σ ε = u₀ ⬝ᵥ u₀:=by
  simp only [dotProduct,ad]
  have hsq : ∀ i : Fin d,
      ((if ε i then (1 : ℤ) else -1) * u₀ (σ i)) * ((if ε i then (1 : ℤ) else -1) * u₀ (σ i)) =
        u₀ (σ i) * u₀ (σ i):=by
    intro i; cases ε i <;> simp
  simp_rw [hsq]
  exact Equiv.sum_comp σ (fun j=>u₀ j * u₀ j)
def ax {d : ℕ} (N : ℤ) (u : Fin d->ℤ) : Mx (Fin d) (Fin d) ℤ:=
  N • (1 : Mx (Fin d) (Fin d) ℤ) - (2 : ℤ) • Matrix.vecMulVec u u
lemma bj {d : ℕ} (u w : Fin d->ℤ) (k : Fin d) :
    (Matrix.vecMulVec u u *ᵥ w) k = (u ⬝ᵥ w) * u k:=by
  simp only [Matrix.mulVec,Matrix.vecMulVec_apply,dotProduct,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _=>?_
  ring
lemma bP {d : ℕ} (N : ℤ) (u : Fin d->ℤ) :
    (ax N u)ᵀ = ax N u:=by
  ext i j
  simp only [ax,Matrix.transpose_apply,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.one_apply,Matrix.vecMulVec_apply,smul_eq_mul]
  by_cases h : i = j
  · subst h; ring
  · have h' : j ≠ i:=Ne.symm h
    simp [h,h']; ring
lemma fj {d : ℕ} {L : ℕ} {u : Fin d->ℤ} (hu : u ⬝ᵥ u = (L : ℤ)) :
    ag L (ax (L : ℤ) u):=by
  have hsq : ax (L : ℤ) u * ax (L : ℤ) u =
      ((L : ℤ) ^ 2) • (1 : Mx (Fin d) (Fin d) ℤ):=by
    ext i j
    simp only [ax,Matrix.mul_apply,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.one_apply,Matrix.vecMulVec_apply,smul_eq_mul]
    have or : ∀ k : Fin d,
        ((L : ℤ) * (if i = k then 1 else 0) - 2 * (u i * u k)) *
        ((L : ℤ) * (if k = j then 1 else 0) - 2 * (u k * u j)) =
        (L : ℤ) ^ 2 * (if i = k then 1 else 0) * (if k = j then 1 else 0)
        - 2 * (L : ℤ) * (if i = k then 1 else 0) * (u k * u j)
        - 2 * (L : ℤ) * (u i * u k) * (if k = j then 1 else 0)
        + 4 * (u i * u j) * (u k * u k):=fun k=>by ring
    simp_rw [or,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    have h1 : (∑ k : Fin d,(L : ℤ) ^ 2 * (if i = k then 1 else 0) * (if k = j then 1 else 0)) =
        (L : ℤ) ^ 2 * (if i = j then 1 else 0):=by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki.symm]
      · intro hi; exact absurd (mem_univ i) hi
    have h2 : (∑ k : Fin d,2 * (L : ℤ) * (if i = k then 1 else 0) * (u k * u j)) =
        2 * (L : ℤ) * (u i * u j):=by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki.symm]
      · intro hi; exact absurd (mem_univ i) hi
    have h3 : (∑ k : Fin d,2 * (L : ℤ) * (u i * u k) * (if k = j then 1 else 0)) =
        2 * (L : ℤ) * (u i * u j):=by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro hj; exact absurd (mem_univ j) hj
    have h4 : (∑ k : Fin d,4 * (u i * u j) * (u k * u k)) = 4 * (u i * u j) * (L : ℤ):=by
      rw [← Finset.mul_sum]
      simpa [dotProduct] using congrArg (fun t=>4 * (u i * u j) * t) hu
    rw [h1,h2,h3,h4]
    ring
  exact ⟨by rw [bP]; exact hsq,by rw [bP]; exact hsq⟩
def ao {d : ℕ} (u : Fin d->ℤ) : Mx (Fin d) (Fin d) ℤ:=
  (16 : ℤ) • (1 : Mx (Fin d) (Fin d) ℤ) - Matrix.vecMulVec u u
lemma bO {d : ℕ} (u : Fin d->ℤ) : (ao u)ᵀ = ao u:=by
  ext i j
  simp only [ao,Matrix.transpose_apply,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.one_apply,Matrix.vecMulVec_apply,smul_eq_mul]
  by_cases h : i = j
  · subst h; ring
  · have h' : j ≠ i:=Ne.symm h
    simp [h,h']; ring
lemma fi {d : ℕ} {u : Fin d->ℤ} (hu : u ⬝ᵥ u = 32) :
    ag 16 (ao u):=by
  have hsq : ao u * ao u = ((16 : ℤ) ^ 2) • (1 : Mx (Fin d) (Fin d) ℤ):=by
    ext i j
    simp only [ao,Matrix.mul_apply,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.one_apply,Matrix.vecMulVec_apply,smul_eq_mul]
    have or : ∀ k : Fin d,
        (16 * (if i = k then 1 else 0) - u i * u k) *
        (16 * (if k = j then 1 else 0) - u k * u j) =
        256 * (if i = k then 1 else 0) * (if k = j then 1 else 0)
        - 16 * (if i = k then 1 else 0) * (u k * u j)
        - 16 * (u i * u k) * (if k = j then 1 else 0)
        + (u i * u j) * (u k * u k):=fun k=>by ring
    simp_rw [or,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    have h1 : (∑ k : Fin d,(256 : ℤ) * (if i = k then 1 else 0) * (if k = j then 1 else 0)) =
        256 * (if i = j then 1 else 0):=by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki.symm]
      · intro hi; exact absurd (mem_univ i) hi
    have h2 : (∑ k : Fin d,(16 : ℤ) * (if i = k then 1 else 0) * (u k * u j)) =
        16 * (u i * u j):=by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki.symm]
      · intro hi; exact absurd (mem_univ i) hi
    have h3 : (∑ k : Fin d,(16 : ℤ) * (u i * u k) * (if k = j then 1 else 0)) =
        16 * (u i * u j):=by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro hj; exact absurd (mem_univ j) hj
    have h4 : (∑ k : Fin d,(u i * u j) * (u k * u k)) = (u i * u j) * 32:=by
      rw [← Finset.mul_sum]
      simpa [dotProduct] using congrArg (fun t=>(u i * u j) * t) hu
    rw [h1,h2,h3,h4]
    ring
  exact ⟨by rw [bO]; exact hsq,by rw [bO]; exact hsq⟩
lemma nj {d r : ℕ} (hd : 5 ≤ d) (hr1 : 2 ≤ r) (hr2 : r ≤ 5) :
    d ≤ (r - 1) * 2 ^ (r - 2) * d.choose r:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le' hd
  have h2 : 2 * (k + 5) ≤ (k + 5).choose 2:=by
    rw [Nat.choose_two_right]
    have cR : (k + 5) - 1 = k + 4:=by omega
    rw [cR]
    have : 4 * (k + 5) ≤ (k + 5) * (k + 4):=by nlinarith
    omega
  have h3 : 2 * (k + 5) ≤ (k + 5).choose 3:=by
    have h : (k + 5).choose 3 * 3 = (k + 5).choose 2 * ((k + 5) - 2):=
      Nat.choose_succ_right_eq (k + 5) 2
    have cR : (k + 5) - 2 = k + 3:=by omega
    rw [cR] at h
    have : 6 * (k + 5) ≤ (k + 5).choose 2 * (k + 3):=by nlinarith
    omega
  have h4 : k + 5 ≤ (k + 5).choose 4:=by
    have h : (k + 5).choose 4 * 4 = (k + 5).choose 3 * ((k + 5) - 3):=
      Nat.choose_succ_right_eq (k + 5) 3
    have cR : (k + 5) - 3 = k + 2:=by omega
    rw [cR] at h
    have : 4 * (k + 5) ≤ (k + 5).choose 3 * (k + 2):=by nlinarith
    omega
  interval_cases r
  · norm_num; omega
  · norm_num; omega
  · norm_num; omega
  · norm_num
    match k with
    | 0=>decide
    | 1=>decide
    | k' + 2=>
      have h4' : 2 * (k' + 2 + 5) ≤ (k' + 2 + 5).choose 4:=by
        have h : (k' + 2 + 5).choose 4 * 4 = (k' + 2 + 5).choose 3 * ((k' + 2 + 5) - 3):=
          Nat.choose_succ_right_eq (k' + 2 + 5) 3
        have cR : (k' + 2 + 5) - 3 = k' + 4:=by omega
        rw [cR] at h
        have : 8 * (k' + 2 + 5) ≤ (k' + 2 + 5).choose 3 * (k' + 4):=by nlinarith
        omega
      have h5 : k' + 2 + 5 ≤ (k' + 2 + 5).choose 5:=by
        have h : (k' + 2 + 5).choose 5 * 5 = (k' + 2 + 5).choose 4 * ((k' + 2 + 5) - 4):=
          Nat.choose_succ_right_eq (k' + 2 + 5) 4
        have cR : (k' + 2 + 5) - 4 = k' + 3:=by omega
        rw [cR] at h
        have : 5 * (k' + 2 + 5) ≤ (k' + 2 + 5).choose 4 * (k' + 3):=by nlinarith
        omega
      omega
lemma nk {d : ℕ} (hd : 5 ≤ d) : d ≤ d.choose 4:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le' hd
  have h2 : 2 * (k + 5) ≤ (k + 5).choose 2:=by
    rw [Nat.choose_two_right]
    have cR : (k + 5) - 1 = k + 4:=by omega
    rw [cR]
    have : 4 * (k + 5) ≤ (k + 5) * (k + 4):=by nlinarith
    omega
  have h3 : 2 * (k + 5) ≤ (k + 5).choose 3:=by
    have h : (k + 5).choose 3 * 3 = (k + 5).choose 2 * ((k + 5) - 2):=
      Nat.choose_succ_right_eq (k + 5) 2
    have cR : (k + 5) - 2 = k + 3:=by omega
    rw [cR] at h
    have : 6 * (k + 5) ≤ (k + 5).choose 2 * (k + 3):=by nlinarith
    omega
  have h : (k + 5).choose 4 * 4 = (k + 5).choose 3 * ((k + 5) - 3):=
    Nat.choose_succ_right_eq (k + 5) 3
  have cR : (k + 5) - 3 = k + 2:=by omega
  rw [cR] at h
  have : 4 * (k + 5) ≤ (k + 5).choose 3 * (k + 2):=by nlinarith
  omega
lemma oQ {d p : ℕ} (hp : p.Prime) (cJ : ¬ (p : ℤ) ∣ 2)
    (u₀ w₀ : Fin d->ℤ) (hu₀ : u₀ ⬝ᵥ u₀ = (p : ℤ) ^ 2) (hw₀_ne : w₀ ≠ 0)
    (i₀ : Fin d) (hwi₀ : ¬ (p : ℤ) ∣ w₀ i₀)
    (σ : Equiv.Perm (Fin d)) (hσ : ¬ (p : ℤ) ∣ u₀ (σ i₀)) :
    Fintype.card (Fin d->Bool) ≤
      2 * ((univ : Fs (Fin d->Bool)).filter fun ε=>
        vecVal p ((ax ((p : ℤ) ^ 2) (ad u₀ σ ε))ᵀ *ᵥ w₀) = 0).card:=by
  have bu : Prime (p : ℤ):=Nat.prime_iff_prime_int.mp hp
  apply ig _ i₀
  intro ε
  let ε':=Function.update ε i₀ (!ε i₀)
  have lv : ¬ (p : ℤ) ∣ (ad u₀ σ ε ⬝ᵥ w₀) \/ ¬ (p : ℤ) ∣ (ad u₀ σ ε' ⬝ᵥ w₀):=by
    by_contra hboth
    push Not at hboth
    have gq : (p : ℤ) ∣ (ad u₀ σ ε ⬝ᵥ w₀) - (ad u₀ σ ε' ⬝ᵥ w₀):=
      dvd_sub hboth.1 hboth.2
    have mS : (ad u₀ σ ε ⬝ᵥ w₀) - (ad u₀ σ ε' ⬝ᵥ w₀) =
        (if ε i₀ then (2 : ℤ) else -2) * u₀ (σ i₀) * w₀ i₀:=by
      simp only [dotProduct,← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i₀]
      · simp only [ad,ε',Function.update_self]
        cases ε i₀ <;> simp <;> ring
      · intro j _ hji
        simp only [ad,ε',Function.update_of_ne hji]
        ring
      · intro hi; exact absurd (mem_univ i₀) hi
    rw [mS] at gq
    have hnd_s : ¬ (p : ℤ) ∣ (if ε i₀ then (2 : ℤ) else -2):=by
      cases ε i₀ <;> simpa using cJ
    rcases bu.dvd_or_dvd gq with h12 | h3
    · rcases bu.dvd_or_dvd h12 with h1 | h2
      · exact hnd_s h1
      · exact hσ h2
    · exact hwi₀ h3
  have lS : ∀ δ₀ : Fin d->Bool,¬ (p : ℤ) ∣ (ad u₀ σ δ₀ ⬝ᵥ w₀)->
      vecVal p ((ax ((p : ℤ) ^ 2) (ad u₀ σ δ₀))ᵀ *ᵥ w₀) = 0:=by
    intro δ₀ hnd_dot
    have fh : ag (p ^ 2) (ax ((p : ℤ) ^ 2) (ad u₀ σ δ₀)):=by
      have rp : ad u₀ σ δ₀ ⬝ᵥ ad u₀ σ δ₀ = ((p ^ 2 : ℕ) : ℤ):=by
        rw [bU,hu₀]; push_cast; rfl
      exact_mod_cast fj rp
    have hne : (ax ((p : ℤ) ^ 2) (ad u₀ σ δ₀))ᵀ *ᵥ w₀ ≠ 0:=
      fh.transpose_mulVec_ne_zero (pow_pos hp.pos 2) hw₀_ne
    by_contra eN
    have h1 : 1 ≤ vecVal p ((ax ((p : ℤ) ^ 2) (ad u₀ σ δ₀))ᵀ *ᵥ w₀):=by omega
    have hd1:=(aE hp hne).mpr h1 i₀
    rw [pow_one] at hd1
    have mu : ((ax ((p : ℤ) ^ 2) (ad u₀ σ δ₀))ᵀ *ᵥ w₀) i₀ =
        (p : ℤ) ^ 2 * w₀ i₀ - 2 * (ad u₀ σ δ₀ ⬝ᵥ w₀) * ad u₀ σ δ₀ i₀:=by
      rw [bP]
      simp only [ax,Matrix.sub_mulVec,Matrix.smul_mulVec,
        Matrix.one_mulVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,bj]
      ring
    rw [mu] at hd1
    have si : (p : ℤ) ∣ (p : ℤ) ^ 2 * w₀ i₀:=
      dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
    have qt : (p : ℤ) ∣ 2 * (ad u₀ σ δ₀ ⬝ᵥ w₀) * ad u₀ σ δ₀ i₀:=by
      have:=dvd_sub si hd1
      simpa using this
    have mQ : ¬ (p : ℤ) ∣ ad u₀ σ δ₀ i₀:=by
      dsimp [ad]; cases δ₀ i₀ <;> simpa using hσ
    rcases bu.dvd_or_dvd qt with h12 | h3
    · rcases bu.dvd_or_dvd h12 with h1' | h2'
      · exact cJ h1'
      · exact hnd_dot h2'
    · exact mQ h3
  rcases lv with h1 | h2
  · exact Or.inl (lS ε h1)
  · exact Or.inr (lS ε' h2)
lemma gJ {d p : ℕ} (hd : 5 ≤ d) (hp : p.Prime) (hp2 : p ≠ 2)
    (u₀ w₀ : Fin d->ℤ) (hu₀ : u₀ ⬝ᵥ u₀ = (p : ℤ) ^ 2) (hu₀_0 : u₀ ⟨0,by omega⟩ = 1)
    (hw₀_nd : ¬ ay (p : ℤ) w₀) (hw₀_ne : w₀ ≠ 0)
    (σ : Equiv.Perm (Fin d)) (ε : Fin d->Bool)
    (h3 : 3 ≤ vecVal p ((ax ((p : ℤ) ^ 2) (ad u₀ σ ε))ᵀ *ᵥ w₀)) :
    ∃ lam : ℤ,¬ (p : ℤ) ∣ lam /\ ∀ k,(p : ℤ) ∣ w₀ k - 2 * lam * ad u₀ σ ε k:=by
  have fh : ag (p ^ 2) (ax ((p : ℤ) ^ 2) (ad u₀ σ ε)):=by
    have rp : ad u₀ σ ε ⬝ᵥ ad u₀ σ ε = ((p ^ 2 : ℕ) : ℤ):=by
      rw [bU,hu₀]; push_cast; rfl
    exact_mod_cast fj rp
  have hne : (ax ((p : ℤ) ^ 2) (ad u₀ σ ε))ᵀ *ᵥ w₀ ≠ 0:=
    fh.transpose_mulVec_ne_zero (pow_pos hp.pos 2) hw₀_ne
  have hd3:=(aE hp hne).mpr h3
  have mu : ∀ k,((ax ((p : ℤ) ^ 2) (ad u₀ σ ε))ᵀ *ᵥ w₀) k =
      (p : ℤ) ^ 2 * w₀ k - 2 * (ad u₀ σ ε ⬝ᵥ w₀) * ad u₀ σ ε k:=fun k=>by
    rw [bP]
    simp only [ax,Matrix.sub_mulVec,Matrix.smul_mulVec,
      Matrix.one_mulVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,bj]
    ring
  let k0 : Fin d:=σ.symm ⟨0,by omega⟩
  have huk0 : ad u₀ σ ε k0 = 1 \/ ad u₀ σ ε k0 = -1:=by
    simp only [ad,k0,Equiv.apply_symm_apply,hu₀_0]
    cases ε k0 <;> simp
  have tw : (p : ℤ) ^ 2 ∣ 2 * (ad u₀ σ ε ⬝ᵥ w₀) * ad u₀ σ ε k0:=by
    have h1 : (p : ℤ) ^ 2 ∣ ((ax ((p : ℤ) ^ 2) (ad u₀ σ ε))ᵀ *ᵥ w₀) k0:=
      dvd_trans ⟨(p : ℤ),by ring⟩ (hd3 k0)
    rw [mu k0] at h1
    have:=dvd_sub (dvd_mul_right ((p : ℤ) ^ 2) (w₀ k0)) h1
    simpa using this
  have rq : (p : ℤ) ^ 2 ∣ 2 * (ad u₀ σ ε ⬝ᵥ w₀):=by
    rcases huk0 with h1 | h1 <;> simpa [h1] using tw
  have qv : IsCoprime ((p : ℤ) ^ 2) 2:=by
    have rs : Nat.Coprime (p ^ 2) 2:=
      (hp.coprime_iff_not_dvd.mpr fun h=>by
        have:=Nat.le_of_dvd (by decide) h; have:=hp.two_le; omega).pow_left 2
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr rs
  have sl : (p : ℤ) ^ 2 ∣ (ad u₀ σ ε ⬝ᵥ w₀):=qv.dvd_of_dvd_mul_left rq
  obtain ⟨lam,hlam⟩:=sl
  have tl : ((p : ℤ) ^ 2) ≠ 0:=pow_ne_zero 2 (Int.natCast_ne_zero.mpr hp.ne_zero)
  have jV : ∀ k,(p : ℤ) ∣ w₀ k - 2 * lam * ad u₀ σ ε k:=by
    intro k
    obtain ⟨t,ht⟩:=hd3 k
    rw [mu k,hlam] at ht
    refine ⟨t,?_⟩
    have ht' : (p : ℤ) ^ 2 * (w₀ k - 2 * lam * ad u₀ σ ε k) = (p : ℤ) ^ 2 * ((p : ℤ) * t):=by
      linarith [show (p : ℤ) ^ 3 = (p : ℤ) ^ 2 * (p : ℤ) by ring]
    exact mul_left_cancel₀ tl ht'
  have gP : ¬ (p : ℤ) ∣ lam:=by
    intro hpl
    apply hw₀_nd
    intro k
    have h1:=jV k
    have h2 : (p : ℤ) ∣ 2 * lam * ad u₀ σ ε k:=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpl 2) _
    have:=dvd_add h1 h2
    simpa using this
  exact ⟨lam,gP,jV⟩
lemma py {d p : ℕ} (hd : 5 ≤ d) (hp : p.Prime) (hp2 : p ≠ 2)
    (cJ : ¬ (p : ℤ) ∣ 2)
    (u₀ w₀ : Fin d->ℤ) (hu₀ : u₀ ⬝ᵥ u₀ = (p : ℤ) ^ 2) (hu₀_0 : u₀ ⟨0,by omega⟩ = 1)
    (hw₀_nd : ¬ ay (p : ℤ) w₀) (hw₀_ne : w₀ ≠ 0)
    (S₀ S_x : Fs (Fin d))
    (hS₀_def : ∀ i,i ∈ S₀ ↔ ¬ (p : ℤ) ∣ u₀ i)
    (hSx_def : ∀ i,i ∈ S_x ↔ ¬ (p : ℤ) ∣ w₀ i)
    (kk : S_x.Nonempty) :
    ((univ : Fs (Equiv.Perm (Fin d) × (Fin d->Bool))).filter fun q=>
      3 ≤ vecVal p ((ax ((p : ℤ) ^ 2) (ad u₀ q.1 q.2))ᵀ *ᵥ w₀)).card *
      (2 ^ (S₀.card - 1) * d.choose S₀.card) ≤
      Fintype.card (Equiv.Perm (Fin d) × (Fin d->Bool)):=by
  have bu : Prime (p : ℤ):=Nat.prime_iff_prime_int.mp hp
  have lT : ∀ σ ε,3 ≤ vecVal p ((ax ((p : ℤ) ^ 2) (ad u₀ σ ε))ᵀ *ᵥ w₀)->
      ∀ k,σ k ∈ S₀ ↔ k ∈ S_x:=by
    intro σ ε h3 k
    obtain ⟨lam,gP,jV⟩:=gJ hd hp hp2 u₀ w₀ hu₀ hu₀_0 hw₀_nd hw₀_ne σ ε h3
    rw [hS₀_def,hSx_def]
    constructor
    · intro mQ hd_w
      have h1:=dvd_sub hd_w (jV k)
      have heq : w₀ k - (w₀ k - 2 * lam * ad u₀ σ ε k) = 2 * lam * ad u₀ σ ε k:=by ring
      have h2 : (p : ℤ) ∣ 2 * lam * ad u₀ σ ε k:=heq ▸ h1
      have pG : ¬ (p : ℤ) ∣ ad u₀ σ ε k:=by
        dsimp [ad]; cases ε k <;> simpa using mQ
      rcases bu.dvd_or_dvd h2 with h12 | h3'
      · rcases bu.dvd_or_dvd h12 with h1' | h2'
        · exact cJ h1'
        · exact gP h2'
      · exact pG h3'
    · intro hnd_w hd_u
      have ro : (p : ℤ) ∣ ad u₀ σ ε k:=by dsimp [ad]; exact dvd_mul_of_dvd_right hd_u _
      have h1:=dvd_add (jV k) (dvd_mul_of_dvd_right ro (2 * lam))
      have heq : (w₀ k - 2 * lam * ad u₀ σ ε k) + 2 * lam * ad u₀ σ ε k = w₀ k:=by ring
      exact hnd_w (heq ▸ h1)
  by_cases bv : S_x.card = S₀.card
  · have om : ∀ σ : Equiv.Perm (Fin d),
        ((univ : Fs (Fin d->Bool)).filter fun ε=>
          3 ≤ vecVal p ((ax ((p : ℤ) ^ 2) (ad u₀ σ ε))ᵀ *ᵥ w₀)).card * 2 ^ (S₀.card - 1) ≤
          if (∀ k,σ k ∈ S₀ ↔ k ∈ S_x) then Fintype.card (Fin d->Bool) else 0:=by
      intro σ
      by_cases co : ∀ k,σ k ∈ S₀ ↔ k ∈ S_x
      · rw [if_pos co,← bv]
        refine ie S_x kk _ fun k₀ hk₀ ε₁ ε₂ hQ₁ hQ₂ heq_k₀ k hk=>?_
        obtain ⟨lam₁,hlam₁_nd,hc₁⟩:=gJ hd hp hp2 u₀ w₀ hu₀ hu₀_0 hw₀_nd hw₀_ne σ ε₁ hQ₁
        obtain ⟨lam₂,-,hc₂⟩:=gJ hd hp hp2 u₀ w₀ hu₀ hu₀_0 hw₀_nd hw₀_ne σ ε₂ hQ₂
        have hsub_k₀ : (p : ℤ) ∣ 2 * (lam₁ - lam₂) * ad u₀ σ ε₁ k₀:=by
          have h1:=hc₁ k₀
          have h2:=hc₂ k₀
          have qV : ad u₀ σ ε₁ k₀ = ad u₀ σ ε₂ k₀:=by simp [ad,heq_k₀]
          rw [← qV] at h2
          have cR:=dvd_sub h2 h1
          have heq : (w₀ k₀ - 2 * lam₂ * ad u₀ σ ε₁ k₀) - (w₀ k₀ - 2 * lam₁ * ad u₀ σ ε₁ k₀) =
              2 * (lam₁ - lam₂) * ad u₀ σ ε₁ k₀:=by ring
          exact heq ▸ cR
        have hu_k₀_nd : ¬ (p : ℤ) ∣ ad u₀ σ ε₁ k₀:=by
          have hσk₀ : ¬ (p : ℤ) ∣ u₀ (σ k₀):=(hS₀_def _).mp ((co k₀).mpr hk₀)
          dsimp [ad]; cases ε₁ k₀ <;> simpa using hσk₀
        have oo : (p : ℤ) ∣ lam₁ - lam₂:=by
          rcases bu.dvd_or_dvd hsub_k₀ with h12 | h3
          · rcases bu.dvd_or_dvd h12 with h1 | h2
            · exact absurd h1 cJ
            · exact h2
          · exact absurd h3 hu_k₀_nd
        have tf : (p : ℤ) ∣ 2 * lam₁ * (ad u₀ σ ε₁ k - ad u₀ σ ε₂ k):=by
          have h1:=hc₁ k
          have h2:=hc₂ k
          have h3 : (p : ℤ) ∣ 2 * (lam₁ - lam₂) * ad u₀ σ ε₂ k:=
            dvd_mul_of_dvd_left (dvd_mul_of_dvd_right oo 2) _
          have h4:=dvd_sub (dvd_sub h2 h1) h3
          have heq : ((w₀ k - 2 * lam₂ * ad u₀ σ ε₂ k) - (w₀ k - 2 * lam₁ * ad u₀ σ ε₁ k)) -
              2 * (lam₁ - lam₂) * ad u₀ σ ε₂ k =
              2 * lam₁ * (ad u₀ σ ε₁ k - ad u₀ σ ε₂ k):=by ring
          exact heq ▸ h4
        have gO : (p : ℤ) ∣ ad u₀ σ ε₁ k - ad u₀ σ ε₂ k:=by
          rcases bu.dvd_or_dvd tf with h12 | h3
          · rcases bu.dvd_or_dvd h12 with h1 | h2
            · exact absurd h1 cJ
            · exact absurd h2 hlam₁_nd
          · exact h3
        by_contra hne_ε
        have pH : ¬ (p : ℤ) ∣ u₀ (σ k):=(hS₀_def _).mp ((co k).mpr hk)
        have lw : ad u₀ σ ε₁ k - ad u₀ σ ε₂ k = 2 * u₀ (σ k) \/
            ad u₀ σ ε₁ k - ad u₀ σ ε₂ k = -(2 * u₀ (σ k)):=by
          dsimp [ad]
          cases h1 : ε₁ k <;> cases h2 : ε₂ k
          · exact absurd (h1.trans h2.symm) hne_ε
          · right; simp; ring
          · left; simp; ring
          · exact absurd (h1.trans h2.symm) hne_ε
        have h2u : (p : ℤ) ∣ 2 * u₀ (σ k):=by
          rcases lw with he | he
          · rwa [he] at gO
          · rw [he,dvd_neg] at gO; exact gO
        rcases bu.dvd_or_dvd h2u with h1 | h2
        · exact cJ h1
        · exact pH h2
      · rw [if_neg co]
        have dk : ((univ : Fs (Fin d->Bool)).filter fun ε=>
            3 ≤ vecVal p ((ax ((p : ℤ) ^ 2) (ad u₀ σ ε))ᵀ *ᵥ w₀)) = ∅:=by
          ext ε
          simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false]
          intro h3
          exact co (lT σ ε h3)
        rw [dk,card_empty,zero_mul]
    have rz :
        ((univ : Fs (Equiv.Perm (Fin d) × (Fin d->Bool))).filter fun q=>
          3 ≤ vecVal p ((ax ((p : ℤ) ^ 2) (ad u₀ q.1 q.2))ᵀ *ᵥ w₀)).card =
        ∑ σ : Equiv.Perm (Fin d),
          ((univ : Fs (Fin d->Bool)).filter fun ε=>
            3 ≤ vecVal p ((ax ((p : ℤ) ^ 2) (ad u₀ σ ε))ᵀ *ᵥ w₀)).card:=by
      simp only [Finset.card_filter,Fintype.sum_prod_type]
    have oj :
        ((univ : Fs (Equiv.Perm (Fin d) × (Fin d->Bool))).filter fun q=>
          3 ≤ vecVal p ((ax ((p : ℤ) ^ 2) (ad u₀ q.1 q.2))ᵀ *ᵥ w₀)).card * 2 ^ (S₀.card - 1) ≤
        ((univ : Fs (Equiv.Perm (Fin d))).filter fun σ=>∀ k,σ k ∈ S₀ ↔ k ∈ S_x).card *
          Fintype.card (Fin d->Bool):=by
      rw [rz,Finset.sum_mul]
      calc
        (∑ σ : Equiv.Perm (Fin d),
            ((univ : Fs (Fin d->Bool)).filter fun ε=>
              3 ≤ vecVal p ((ax ((p : ℤ) ^ 2) (ad u₀ σ ε))ᵀ *ᵥ w₀)).card * 2 ^ (S₀.card - 1))
            ≤ ∑ σ : Equiv.Perm (Fin d),
                if (∀ k,σ k ∈ S₀ ↔ k ∈ S_x) then Fintype.card (Fin d->Bool) else 0:=
          Finset.sum_le_sum fun σ _=>om σ
        _ = ((univ : Fs (Equiv.Perm (Fin d))).filter fun σ=>∀ k,σ k ∈ S₀ ↔ k ∈ S_x).card *
              Fintype.card (Fin d->Bool):=by
          rw [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul]
    have jU:=bH S₀ S_x bv
    rw [Fintype.card_prod]
    calc
      ((univ : Fs (Equiv.Perm (Fin d) × (Fin d->Bool))).filter fun q=>
          3 ≤ vecVal p ((ax ((p : ℤ) ^ 2) (ad u₀ q.1 q.2))ᵀ *ᵥ w₀)).card *
          (2 ^ (S₀.card - 1) * d.choose S₀.card)
          = (((univ : Fs (Equiv.Perm (Fin d) × (Fin d->Bool))).filter fun q=>
              3 ≤ vecVal p ((ax ((p : ℤ) ^ 2) (ad u₀ q.1 q.2))ᵀ *ᵥ w₀)).card *
              2 ^ (S₀.card - 1)) * d.choose S₀.card:=by ring
      _ ≤ (((univ : Fs (Equiv.Perm (Fin d))).filter fun σ=>∀ k,σ k ∈ S₀ ↔ k ∈ S_x).card *
            Fintype.card (Fin d->Bool)) * d.choose S₀.card:=Nat.mul_le_mul_right _ oj
      _ = (((univ : Fs (Equiv.Perm (Fin d))).filter fun σ=>∀ k,σ k ∈ S₀ ↔ k ∈ S_x).card *
            d.choose S₀.card) * Fintype.card (Fin d->Bool):=by ring
      _ = Fintype.card (Equiv.Perm (Fin d)) * Fintype.card (Fin d->Bool):=by rw [jU]
  · have dk :
        ((univ : Fs (Equiv.Perm (Fin d) × (Fin d->Bool))).filter fun q=>
          3 ≤ vecVal p ((ax ((p : ℤ) ^ 2) (ad u₀ q.1 q.2))ᵀ *ᵥ w₀)) = ∅:=by
      ext ⟨σ,ε⟩
      simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false]
      intro h3
      apply bv
      have co:=lT σ ε h3
      have pd : S_x = S₀.map σ.symm.toEmbedding:=by ext k; simp [← co k]
      rw [pd,Finset.card_map]
    rw [dk,card_empty,zero_mul]
    exact Nat.zero_le _
lemma jC {d p : ℕ} (hd : 5 ≤ d) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ (M : ℕ) (A : Fin M->Mx (Fin d) (Fin d) ℤ),0 < M /\
      (∀ i,ag (p ^ 2) (A i)) /\
      ∀ w : Fin d->ℤ,w ≠ 0->
        (∀ i,(-2 : ℤ) ≤ (vecVal p ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal p w : ℤ) - 2 /\
              (vecVal p ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal p w : ℤ) - 2 ≤ 2) /\
        (∑ i : Fin M,(((vecVal p ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal p w : ℤ) - 2 : ℤ) : ℝ)) ≤
          -(1 / (d : ℝ)) * (M : ℝ):=by
  obtain ⟨a,b,c,e,h4⟩:=Nat.sum_four_squares (p ^ 2 - 1)
  let u₀ : Fin d->ℤ:=fun i=>
    if i.val = 0 then 1
    else if i.val = 1 then (a : ℤ)
    else if i.val = 2 then (b : ℤ)
    else if i.val = 3 then (c : ℤ)
    else if i.val = 4 then (e : ℤ)
    else 0
  have hu₀_0 : u₀ ⟨0,by omega⟩ = 1:=by simp [u₀]
  have hu₀_dot : u₀ ⬝ᵥ u₀ = (p : ℤ) ^ 2:=by
    let F5 : Fs (Fin d):=
      {⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,⟨3,by omega⟩,⟨4,by omega⟩}
    have cR : ∑ i : Fin d,u₀ i * u₀ i = ∑ i ∈ F5,u₀ i * u₀ i:=by
      symm
      refine Finset.sum_subset (subset_univ F5) fun i _ hi=>?_
      have hi5 : 5 ≤ i.val:=by
        by_contra hlt
        push Not at hlt
        apply hi
        rcases i with ⟨v,hv⟩
        interval_cases v <;> simp [F5]
      have hz : u₀ i = 0:=by dsimp [u₀]; split_ifs <;> omega
      simp [hz]
    change ∑ i : Fin d,u₀ i * u₀ i = (p : ℤ) ^ 2
    rw [cR]
    have ua : ∑ i ∈ F5,u₀ i * u₀ i = 1 + (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (e : ℤ) ^ 2:=by
      simp only [F5,Finset.sum_insert,Finset.sum_singleton,Finset.mem_insert,
        Finset.mem_singleton,Fin.mk.injEq,Nat.reduceEqDiff,or_self,not_false_eq_true,u₀]
      norm_num
      ring
    rw [ua]
    have hp1 : 1 ≤ p ^ 2:=by have:=hp.two_le; nlinarith
    have h4Z : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (e : ℤ) ^ 2 = (p : ℤ) ^ 2 - 1:=by
      have h4' : a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2 + 1 = p ^ 2:=by omega
      have h4'' : ((a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2 + 1 : ℕ) : ℤ) = ((p ^ 2 : ℕ) : ℤ):=by
        exact_mod_cast h4'
      push_cast at h4''
      linarith
    linarith
  let S₀ : Fs (Fin d):=univ.filter fun i : Fin d=>¬ (p : ℤ) ∣ u₀ i
  have hS₀_le : S₀.card ≤ 5:=by
    let F5 : Fs (Fin d):=
      {⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,⟨3,by omega⟩,⟨4,by omega⟩}
    have cR : S₀ ⊆ F5:=by
      intro i hi
      have hnd:=(mem_filter.mp hi).2
      have hi5 : i.val < 5:=by
        by_contra hge
        have hz : u₀ i = 0:=by dsimp [u₀]; split_ifs <;> omega
        exact hnd (hz ▸ dvd_zero _)
      rcases i with ⟨v,hv⟩
      interval_cases v <;> simp [F5]
    have hF5 : F5.card ≤ 5:=by
      refine (Finset.card_insert_le _ _).trans ?_
      have:=Finset.card_insert_le (⟨1,by omega⟩ : Fin d) {⟨2,by omega⟩,⟨3,by omega⟩,⟨4,by omega⟩}
      have:=Finset.card_insert_le (⟨2,by omega⟩ : Fin d) {⟨3,by omega⟩,⟨4,by omega⟩}
      have:=Finset.card_insert_le (⟨3,by omega⟩ : Fin d) {⟨4,by omega⟩}
      simp only [card_singleton] at *
      omega
    exact (Finset.card_le_card cR).trans hF5
  have tD : (⟨0,by omega⟩ : Fin d) ∈ S₀:=by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp only [u₀,↓reduceIte]
    intro hd1
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hd1)
  have hS₀_ge : 2 ≤ S₀.card:=by
    by_contra hlt
    have hle1 : S₀.card ≤ 1:=by omega
    have hS₀_eq : S₀ = {⟨0,by omega⟩}:=by
      have cR : ({⟨0,by omega⟩} : Fs (Fin d)) ⊆ S₀:=Finset.singleton_subset_iff.mpr tD
      exact (Finset.eq_of_subset_of_card_le cR (by simp; omega)).symm
    have pL : ∀ i : Fin d,i ≠ ⟨0,by omega⟩->(p : ℤ) ∣ u₀ i:=by
      intro i hi
      by_contra hnd
      have him : i ∈ S₀:=mem_filter.mpr ⟨mem_univ i,hnd⟩
      rw [hS₀_eq,mem_singleton] at him
      exact hi him
    have qW : (p : ℤ) ∣ ∑ i ∈ univ.erase ⟨0,by omega⟩,u₀ i * u₀ i:=
      Finset.dvd_sum fun i hi=>dvd_mul_of_dvd_left (pL i (mem_erase.mp hi).1) _
    have mO : (p : ℤ) ^ 2 = 1 + ∑ i ∈ univ.erase ⟨0,by omega⟩,u₀ i * u₀ i:=by
      rw [← hu₀_dot]
      change ∑ i : Fin d,u₀ i * u₀ i = _
      rw [← Finset.add_sum_erase univ (fun i=>u₀ i * u₀ i) (mem_univ ⟨0,by omega⟩)]
      simp [u₀]
    have qq : (p : ℤ) ∣ (p : ℤ) ^ 2:=dvd_pow_self _ (by decide)
    have rd : (p : ℤ) ∣ 1:=by
      have:=dvd_sub qq qW
      rwa [mO,add_sub_cancel_right] at this
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp rd)
  let ι:=Equiv.Perm (Fin d) × (Fin d->Bool)
  let M:=Fintype.card ι
  have hM : 0 < M:=Fintype.card_pos
  let eqv : ι ≃ Fin M:=Fintype.equivFin ι
  let A_ι : ι->Mx (Fin d) (Fin d) ℤ:=fun q=>ax ((p : ℤ) ^ 2) (ad u₀ q.1 q.2)
  let A : Fin M->Mx (Fin d) (Fin d) ℤ:=fun i=>A_ι (eqv.symm i)
  have kl : ∀ q : ι,ag (p ^ 2) (A_ι q):=fun q=>by
    have rp : ad u₀ q.1 q.2 ⬝ᵥ ad u₀ q.1 q.2 = ((p ^ 2 : ℕ) : ℤ):=by
      rw [bU,hu₀_dot]; push_cast; rfl
    exact_mod_cast fj rp
  refine ⟨M,A,hM,fun i=>kl (eqv.symm i),fun w hw=>?_⟩
  obtain ⟨w₀,hw_eq,hw₀_nd,hw₀_ne⟩:=gf hp hw
  have mP : ∀ q : ι,
      (vecVal p ((A_ι q)ᵀ *ᵥ w) : ℤ) - (vecVal p w : ℤ) - 2 =
        (vecVal p ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 2:=by
    intro q
    have ls : (A_ι q)ᵀ *ᵥ w = ((p : ℤ) ^ vecVal p w) • ((A_ι q)ᵀ *ᵥ w₀):=by
      calc
        (A_ι q)ᵀ *ᵥ w = (A_ι q)ᵀ *ᵥ (((p : ℤ) ^ vecVal p w) • w₀):=congrArg ((A_ι q)ᵀ *ᵥ ·) hw_eq
        _ = ((p : ℤ) ^ vecVal p w) • ((A_ι q)ᵀ *ᵥ w₀):=Matrix.mulVec_smul _ _ _
    have hne : (A_ι q)ᵀ *ᵥ w₀ ≠ 0:=(kl q).transpose_mulVec_ne_zero (pow_pos hp.pos 2) hw₀_ne
    rw [ls,em hp hne]
    push_cast; ring
  have kT : ∀ q : ι,
      (-2 : ℤ) ≤ (vecVal p ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 2 /\
      (vecVal p ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 2 ≤ 2:=by
    intro q
    have hle:=ic hp (kl q) hw₀_nd
    omega
  refine ⟨fun i=>by rw [mP (eqv.symm i)]; exact kT (eqv.symm i),?_⟩
  have ol :
      (∑ i : Fin M,(((vecVal p ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal p w : ℤ) - 2 : ℤ) : ℝ)) =
      ∑ q : ι,(((vecVal p ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 2 : ℤ) : ℝ):=by
    symm
    refine Fintype.sum_equiv eqv _ _ fun q=>?_
    simp only [A,Equiv.symm_apply_apply]
    rw [mP q]
  rw [ol]
  have cJ : ¬ (p : ℤ) ∣ 2:=by
    intro h2
    have : p ∣ 2:=Int.natCast_dvd_natCast.mp h2
    have hle:=Nat.le_of_dvd (by decide) this
    have:=hp.two_le
    omega
  let S_x : Fs (Fin d):=univ.filter fun i : Fin d=>¬ (p : ℤ) ∣ w₀ i
  have kk : S_x.Nonempty:=by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hw₀_nd
    intro i
    by_contra hi
    have : i ∈ S_x:=mem_filter.mpr ⟨mem_univ i,hi⟩
    rw [h] at this
    exact notMem_empty i this
  obtain ⟨i₀,hi₀⟩:=kk
  have hwi₀ : ¬ (p : ℤ) ∣ w₀ i₀:=(mem_filter.mp hi₀).2
  let aP : Fs ι:=univ.filter fun q : ι=>vecVal p ((A_ι q)ᵀ *ᵥ w₀) = 0
  have ot : S₀.card * M ≤ 2 * d * aP.card:=by
    have mY : aP.card =
        ∑ σ : Equiv.Perm (Fin d),
          ((univ : Fs (Fin d->Bool)).filter fun ε=>vecVal p ((A_ι (σ,ε))ᵀ *ᵥ w₀) = 0).card:=by
      simp only [aP,Finset.card_filter]
      exact Fintype.sum_prod_type _
    have rA : M = Fintype.card (Equiv.Perm (Fin d)) * Fintype.card (Fin d->Bool):=
      Fintype.card_prod _ _
    have rZ : ((univ : Fs (Equiv.Perm (Fin d))).filter fun σ=>σ i₀ ∈ S₀).card *
        Fintype.card (Fin d->Bool) ≤ 2 * aP.card:=by
      rw [mY,Finset.mul_sum]
      calc
        ((univ : Fs (Equiv.Perm (Fin d))).filter fun σ=>σ i₀ ∈ S₀).card *
            Fintype.card (Fin d->Bool)
            = ∑ _σ ∈ (univ : Fs (Equiv.Perm (Fin d))).filter (fun σ=>σ i₀ ∈ S₀),
                Fintype.card (Fin d->Bool):=by rw [Finset.sum_const,smul_eq_mul]
        _ ≤ ∑ σ ∈ (univ : Fs (Equiv.Perm (Fin d))).filter (fun σ=>σ i₀ ∈ S₀),
              2 * ((univ : Fs (Fin d->Bool)).filter fun ε=>
                vecVal p ((A_ι (σ,ε))ᵀ *ᵥ w₀) = 0).card:=
          Finset.sum_le_sum fun σ hσ=>
            oQ hp cJ u₀ w₀ hu₀_dot hw₀_ne i₀ hwi₀ σ (mem_filter.mp (mem_filter.mp hσ).2).2
        _ ≤ ∑ σ : Equiv.Perm (Fin d),
              2 * ((univ : Fs (Fin d->Bool)).filter fun ε=>
                vecVal p ((A_ι (σ,ε))ᵀ *ᵥ w₀) = 0).card:=
          Finset.sum_le_univ_sum_of_nonneg fun _=>Nat.zero_le _
    have jU:=jN S₀ i₀
    rw [rA]
    nlinarith
  let dW : Fs ι:=univ.filter fun q : ι=>3 ≤ vecVal p ((A_ι q)ᵀ *ᵥ w₀)
  have st : dW.card * (2 ^ (S₀.card - 1) * d.choose S₀.card) ≤ M:=
    py hd hp hp2 cJ u₀ w₀ hu₀_dot hu₀_0 hw₀_nd hw₀_ne S₀ S_x
      (fun i=>by simp [S₀]) (fun i=>by simp [S_x]) ⟨i₀,hi₀⟩
  have hpt : ∀ q : ι,
      (((vecVal p ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 2 : ℤ) : ℝ) ≤
        (if q ∈ aP then (-2 : ℝ) else 0) + (if q ∈ dW then (2 : ℝ) else 0):=by
    intro q
    have hb:=kT q
    by_cases h0 : vecVal p ((A_ι q)ᵀ *ᵥ w₀) = 0
    · have hm1 : q ∈ aP:=mem_filter.mpr ⟨mem_univ q,h0⟩
      have hm2 : q ∉ dW:=fun hc=>by have:=(mem_filter.mp hc).2; omega
      rw [if_pos hm1,if_neg hm2,h0]; norm_num
    · by_cases h3 : 3 ≤ vecVal p ((A_ι q)ᵀ *ᵥ w₀)
      · have hm1 : q ∉ aP:=fun hc=>h0 (mem_filter.mp hc).2
        have hm2 : q ∈ dW:=mem_filter.mpr ⟨mem_univ q,h3⟩
        rw [if_neg hm1,if_pos hm2]
        have : ((vecVal p ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 2 : ℤ) ≤ 2:=hb.2
        have : (((vecVal p ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 2 : ℤ) : ℝ) ≤ 2:=by exact_mod_cast this
        linarith
      · have hm1 : q ∉ aP:=fun hc=>h0 (mem_filter.mp hc).2
        have hm2 : q ∉ dW:=fun hc=>h3 (mem_filter.mp hc).2
        rw [if_neg hm1,if_neg hm2]
        have : ((vecVal p ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 2 : ℤ) ≤ 0:=by omega
        have : (((vecVal p ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 2 : ℤ) : ℝ) ≤ 0:=by exact_mod_cast this
        linarith
  have ok :
      (∑ q : ι,(((vecVal p ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 2 : ℤ) : ℝ)) ≤
        -2 * (aP.card : ℝ) + 2 * (dW.card : ℝ):=by
    calc
      (∑ q : ι,(((vecVal p ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 2 : ℤ) : ℝ))
          ≤ ∑ q : ι,((if q ∈ aP then (-2 : ℝ) else 0) + (if q ∈ dW then (2 : ℝ) else 0)):=
        Finset.sum_le_sum fun q _=>hpt q
      _ = -2 * (aP.card : ℝ) + 2 * (dW.card : ℝ):=by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
        ring
  have ly : (0 : ℝ) < (d : ℝ):=by exact_mod_cast (show 0 < d by omega)
  have tC : (S₀.card : ℝ) * (M : ℝ) / (d : ℝ) ≤ 2 * (aP.card : ℝ):=by
    rw [div_le_iff₀ ly]
    have h : ((S₀.card * M : ℕ) : ℝ) ≤ ((2 * d * aP.card : ℕ) : ℝ):=by exact_mod_cast ot
    push_cast at h; linarith
  have hcomb : d ≤ (S₀.card - 1) * 2 ^ (S₀.card - 2) * d.choose S₀.card:=
    nj hd hS₀_ge hS₀_le
  have hPos_R : 2 * (dW.card : ℝ) ≤ ((S₀.card : ℝ) - 1) * (M : ℝ) / (d : ℝ):=by
    rw [le_div_iff₀ ly]
    have sa : 2 ^ (S₀.card - 1) = 2 * 2 ^ (S₀.card - 2):=by
      rw [← pow_succ']
      congr 1; omega
    have h1 : (dW.card : ℝ) * (2 * ((2 ^ (S₀.card - 2) : ℕ) : ℝ) * (d.choose S₀.card : ℝ)) ≤ (M : ℝ):=by
      have h : ((dW.card * (2 ^ (S₀.card - 1) * d.choose S₀.card) : ℕ) : ℝ) ≤ (M : ℝ):=
        Nat.cast_le.mpr st
      rw [sa] at h
      push_cast at h ⊢
      linarith
    have h2 : (d : ℝ) ≤ ((S₀.card - 1 : ℕ) : ℝ) * ((2 ^ (S₀.card - 2) : ℕ) : ℝ) *
        (d.choose S₀.card : ℝ):=by exact_mod_cast hcomb
    have hS1 : ((S₀.card - 1 : ℕ) : ℝ) = (S₀.card : ℝ) - 1:=by
      have : 1 ≤ S₀.card:=by omega
      simpa using Nat.cast_sub (R:=ℝ) this
    rw [hS1] at h2
    have sb : (0 : ℝ) ≤ 2 * (dW.card : ℝ):=
      mul_nonneg (by norm_num) (Nat.cast_nonneg _)
    have hch_pos : (0 : ℝ) < ((2 ^ (S₀.card - 2) : ℕ) : ℝ) * (d.choose S₀.card : ℝ):=by
      have hcpos : 0 < d.choose S₀.card:=Nat.choose_pos (by omega)
      positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 sb]
  have pJ : -2 * (aP.card : ℝ) + 2 * (dW.card : ℝ) ≤ -(1 / (d : ℝ)) * (M : ℝ):=by
    have : -((S₀.card : ℝ) * (M : ℝ) / (d : ℝ)) + ((S₀.card : ℝ) - 1) * (M : ℝ) / (d : ℝ) =
        -(1 / (d : ℝ)) * (M : ℝ):=by ring
    linarith
  exact ok.trans pJ
lemma oC {d : ℕ} (u₀ w₀ : Fin d->ℤ) (hu₀ : u₀ ⬝ᵥ u₀ = 32) (hw₀_ne : w₀ ≠ 0)
    (i₀ : Fin d) (hwi₀ : ¬ (2 : ℤ) ∣ w₀ i₀)
    (σ : Equiv.Perm (Fin d)) (hσ : ¬ (2 : ℤ) ∣ u₀ (σ i₀)) :
    Fintype.card (Fin d->Bool) ≤
      2 * ((univ : Fs (Fin d->Bool)).filter fun ε=>
        vecVal 2 ((ao (ad u₀ σ ε))ᵀ *ᵥ w₀) ≤ 1).card:=by
  have hp : Nat.Prime 2:=Nat.prime_two
  apply ig _ i₀
  intro ε
  let ε':=Function.update ε i₀ (!ε i₀)
  have lv : ¬ (4 : ℤ) ∣ (ad u₀ σ ε ⬝ᵥ w₀) \/ ¬ (4 : ℤ) ∣ (ad u₀ σ ε' ⬝ᵥ w₀):=by
    by_contra hboth
    push Not at hboth
    have gq : (4 : ℤ) ∣ (ad u₀ σ ε ⬝ᵥ w₀) - (ad u₀ σ ε' ⬝ᵥ w₀):=
      dvd_sub hboth.1 hboth.2
    have mS : (ad u₀ σ ε ⬝ᵥ w₀) - (ad u₀ σ ε' ⬝ᵥ w₀) =
        (if ε i₀ then (2 : ℤ) else -2) * u₀ (σ i₀) * w₀ i₀:=by
      simp only [dotProduct,← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i₀]
      · simp only [ad,ε',Function.update_self]
        cases ε i₀ <;> simp <;> ring
      · intro j _ hji
        simp only [ad,ε',Function.update_of_ne hji]
        ring
      · intro hi; exact absurd (mem_univ i₀) hi
    rw [mS] at gq
    have qr : ¬ (2 : ℤ) ∣ u₀ (σ i₀) * w₀ i₀:=by
      intro h2
      rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h2 with h1 | h2'
      · exact hσ h1
      · exact hwi₀ h2'
    apply qr
    obtain ⟨t,ht⟩:=gq
    cases hε : ε i₀ <;> rw [hε] at ht
    · simp only [Bool.false_eq_true,↓reduceIte] at ht
      exact ⟨-t,by linarith⟩
    · simp only [↓reduceIte] at ht
      exact ⟨t,by linarith⟩
  have mR : ∀ δ₀ : Fin d->Bool,¬ (4 : ℤ) ∣ (ad u₀ σ δ₀ ⬝ᵥ w₀)->
      vecVal 2 ((ao (ad u₀ σ δ₀))ᵀ *ᵥ w₀) ≤ 1:=by
    intro δ₀ hnd_dot
    have fh : ag 16 (ao (ad u₀ σ δ₀)):=
      fi (by rw [bU,hu₀])
    have hne : (ao (ad u₀ σ δ₀))ᵀ *ᵥ w₀ ≠ 0:=
      fh.transpose_mulVec_ne_zero (by decide) hw₀_ne
    by_contra hgt
    have h2 : 2 ≤ vecVal 2 ((ao (ad u₀ σ δ₀))ᵀ *ᵥ w₀):=by omega
    have hd4:=(aE hp hne).mpr h2 i₀
    have mu : ((ao (ad u₀ σ δ₀))ᵀ *ᵥ w₀) i₀ =
        16 * w₀ i₀ - (ad u₀ σ δ₀ ⬝ᵥ w₀) * ad u₀ σ δ₀ i₀:=by
      rw [bO]
      simp only [ao,Matrix.sub_mulVec,Matrix.smul_mulVec,
        Matrix.one_mulVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,bj]
    rw [mu] at hd4
    have sj : (4 : ℤ) ∣ 16 * w₀ i₀:=⟨4 * w₀ i₀,by ring⟩
    have qu : (4 : ℤ) ∣ (ad u₀ σ δ₀ ⬝ᵥ w₀) * ad u₀ σ δ₀ i₀:=by
      have:=dvd_sub sj (by norm_num at hd4; exact hd4)
      simpa using this
    have mQ : ¬ (2 : ℤ) ∣ ad u₀ σ δ₀ i₀:=by
      dsimp [ad]; cases δ₀ i₀ <;> simpa using hσ
    have hcop4 : IsCoprime (4 : ℤ) (ad u₀ σ δ₀ i₀):=by
      have h2c : IsCoprime (2 : ℤ) (ad u₀ σ δ₀ i₀):=
        (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr mQ
      have h4c : IsCoprime ((2 : ℤ) ^ 2) (ad u₀ σ δ₀ i₀):=h2c.pow_left
      simpa [show (2 : ℤ) ^ 2 = 4 by norm_num] using h4c
    exact hnd_dot (hcop4.dvd_of_dvd_mul_right qu)
  rcases lv with h1 | h2
  · exact Or.inl (mR ε h1)
  · exact Or.inr (mR ε' h2)
lemma gE {d : ℕ} (hd : 5 ≤ d)
    (u₀ w₀ : Fin d->ℤ) (hu₀ : u₀ ⬝ᵥ u₀ = 32) (hu₀_2 : u₀ ⟨2,by omega⟩ = 1)
    (hw₀_nd : ¬ ay (2 : ℤ) w₀) (hw₀_ne : w₀ ≠ 0)
    (m_exp : ℕ) (hm_exp : 1 ≤ m_exp) (σ : Equiv.Perm (Fin d)) (ε : Fin d->Bool)
    (hv : 4 + m_exp ≤ vecVal 2 ((ao (ad u₀ σ ε))ᵀ *ᵥ w₀)) :
    ∃ lam : ℤ,¬ (2 : ℤ) ∣ lam /\ ∀ k,(2 : ℤ) ^ m_exp ∣ w₀ k - lam * ad u₀ σ ε k:=by
  have hp : Nat.Prime 2:=Nat.prime_two
  have fh : ag 16 (ao (ad u₀ σ ε)):=
    fi (by rw [bU,hu₀])
  have hne : (ao (ad u₀ σ ε))ᵀ *ᵥ w₀ ≠ 0:=
    fh.transpose_mulVec_ne_zero (by decide) hw₀_ne
  have hdm:=(aE hp hne).mpr hv
  have mu : ∀ k,((ao (ad u₀ σ ε))ᵀ *ᵥ w₀) k =
      16 * w₀ k - (ad u₀ σ ε ⬝ᵥ w₀) * ad u₀ σ ε k:=fun k=>by
    rw [bO]
    simp only [ao,Matrix.sub_mulVec,Matrix.smul_mulVec,
      Matrix.one_mulVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,bj]
  let k2 : Fin d:=σ.symm ⟨2,by omega⟩
  have huk2 : ad u₀ σ ε k2 = 1 \/ ad u₀ σ ε k2 = -1:=by
    simp only [ad,k2,Equiv.apply_symm_apply,hu₀_2]
    cases ε k2 <;> simp
  have rr : (16 : ℤ) ∣ (ad u₀ σ ε ⬝ᵥ w₀):=by
    have h1 : (16 : ℤ) ∣ ((ao (ad u₀ σ ε))ᵀ *ᵥ w₀) k2:=
      dvd_trans (show (16 : ℤ) ∣ (2 : ℤ) ^ (4 + m_exp) by
        rw [pow_add]; exact ⟨(2 : ℤ) ^ m_exp,by norm_num⟩) (hdm k2)
    rw [mu k2] at h1
    have h2:=dvd_sub (dvd_mul_right (16 : ℤ) (w₀ k2)) h1
    have h3 : (16 : ℤ) ∣ (ad u₀ σ ε ⬝ᵥ w₀) * ad u₀ σ ε k2:=by simpa using h2
    rcases huk2 with hu | hu <;> simpa [hu] using h3
  obtain ⟨lam,hlam⟩:=rr
  have jV : ∀ k,(2 : ℤ) ^ m_exp ∣ w₀ k - lam * ad u₀ σ ε k:=by
    intro k
    obtain ⟨t,ht⟩:=hdm k
    rw [mu k,hlam] at ht
    refine ⟨t,?_⟩
    have ht' : (16 : ℤ) * (w₀ k - lam * ad u₀ σ ε k) = (16 : ℤ) * ((2 : ℤ) ^ m_exp * t):=by
      have hp4 : ((2 : ℕ) : ℤ) ^ (4 + m_exp) = 16 * (2 : ℤ) ^ m_exp:=by
        push_cast; rw [pow_add]; norm_num
      rw [hp4] at ht
      linarith
    exact mul_left_cancel₀ (by norm_num : (16 : ℤ) ≠ 0) ht'
  have gP : ¬ (2 : ℤ) ∣ lam:=by
    intro h2l
    apply hw₀_nd
    intro k
    have h1 : (2 : ℤ) ∣ w₀ k - lam * ad u₀ σ ε k:=
      dvd_trans (dvd_pow_self _ (by omega)) (jV k)
    have h2 : (2 : ℤ) ∣ lam * ad u₀ σ ε k:=dvd_mul_of_dvd_left h2l _
    have:=dvd_add h1 h2
    simpa using this
  exact ⟨lam,gP,jV⟩
lemma oB {d : ℕ} (hd : 5 ≤ d)
    (u₀ w₀ : Fin d->ℤ) (hu₀ : u₀ ⬝ᵥ u₀ = 32) (hu₀_2 : u₀ ⟨2,by omega⟩ = 1)
    (hw₀_nd : ¬ ay (2 : ℤ) w₀) (hw₀_ne : w₀ ≠ 0)
    (S₀ S_x : Fs (Fin d)) (hS₀_card : S₀.card = 4)
    (hS₀_def : ∀ i,i ∈ S₀ ↔ ¬ (2 : ℤ) ∣ u₀ i)
    (hSx_def : ∀ i,i ∈ S_x ↔ ¬ (2 : ℤ) ∣ w₀ i)
    (kk : S_x.Nonempty) :
    ((univ : Fs (Equiv.Perm (Fin d) × (Fin d->Bool))).filter fun q=>
      5 ≤ vecVal 2 ((ao (ad u₀ q.1 q.2))ᵀ *ᵥ w₀)).card * d.choose 4 ≤
      Fintype.card (Equiv.Perm (Fin d) × (Fin d->Bool)) /\
    ((univ : Fs (Equiv.Perm (Fin d) × (Fin d->Bool))).filter fun q=>
      6 ≤ vecVal 2 ((ao (ad u₀ q.1 q.2))ᵀ *ᵥ w₀)).card * (8 * d.choose 4) ≤
      Fintype.card (Equiv.Perm (Fin d) × (Fin d->Bool)):=by
  have hp : Nat.Prime 2:=Nat.prime_two
  have fC : ∀ σ ε,5 ≤ vecVal 2 ((ao (ad u₀ σ ε))ᵀ *ᵥ w₀)->
      ∀ k,σ k ∈ S₀ ↔ k ∈ S_x:=by
    intro σ ε h5 k
    obtain ⟨lam,gP,jV⟩:=gE hd u₀ w₀ hu₀ hu₀_2 hw₀_nd hw₀_ne 1 le_rfl σ ε h5
    rw [hS₀_def,hSx_def]
    have hck : (2 : ℤ) ∣ w₀ k - lam * ad u₀ σ ε k:=by simpa using jV k
    constructor
    · intro mQ hd_w
      have h1 : (2 : ℤ) ∣ lam * ad u₀ σ ε k:=by
        have cR:=dvd_sub hd_w hck
        have heq : w₀ k - (w₀ k - lam * ad u₀ σ ε k) = lam * ad u₀ σ ε k:=by ring
        exact heq ▸ cR
      have pG : ¬ (2 : ℤ) ∣ ad u₀ σ ε k:=by
        dsimp [ad]; cases ε k <;> simpa using mQ
      rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h1 with h1' | h2'
      · exact gP h1'
      · exact pG h2'
    · intro hnd_w hd_u
      have ro : (2 : ℤ) ∣ ad u₀ σ ε k:=by dsimp [ad]; exact dvd_mul_of_dvd_right hd_u _
      have h1:=dvd_add hck (dvd_mul_of_dvd_right ro lam)
      have heq : (w₀ k - lam * ad u₀ σ ε k) + lam * ad u₀ σ ε k = w₀ k:=by ring
      exact hnd_w (heq ▸ h1)
  constructor
  · by_cases bv : S_x.card = 4
    · have qy :
          ((univ : Fs (Equiv.Perm (Fin d) × (Fin d->Bool))).filter fun q=>
            5 ≤ vecVal 2 ((ao (ad u₀ q.1 q.2))ᵀ *ᵥ w₀)) ⊆
          ((univ : Fs (Equiv.Perm (Fin d))).filter fun σ=>∀ k,σ k ∈ S₀ ↔ k ∈ S_x) ×ˢ
            (univ : Fs (Fin d->Bool)):=by
        intro ⟨σ,ε⟩ hq
        exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,fC σ ε (mem_filter.mp hq).2⟩,
          mem_univ _⟩
      have hle:=Finset.card_le_card qy
      rw [Finset.card_product,Finset.card_univ] at hle
      have jU:=bH S₀ S_x (by rw [hS₀_card,bv])
      rw [hS₀_card] at jU
      rw [Fintype.card_prod]
      calc
        ((univ : Fs (Equiv.Perm (Fin d) × (Fin d->Bool))).filter fun q=>
            5 ≤ vecVal 2 ((ao (ad u₀ q.1 q.2))ᵀ *ᵥ w₀)).card * d.choose 4
            ≤ (((univ : Fs (Equiv.Perm (Fin d))).filter fun σ=>∀ k,σ k ∈ S₀ ↔ k ∈ S_x).card *
                Fintype.card (Fin d->Bool)) * d.choose 4:=Nat.mul_le_mul_right _ hle
        _ = (((univ : Fs (Equiv.Perm (Fin d))).filter fun σ=>∀ k,σ k ∈ S₀ ↔ k ∈ S_x).card *
                d.choose 4) * Fintype.card (Fin d->Bool):=by ring
        _ = Fintype.card (Equiv.Perm (Fin d)) * Fintype.card (Fin d->Bool):=by rw [jU]
    · have dk :
          ((univ : Fs (Equiv.Perm (Fin d) × (Fin d->Bool))).filter fun q=>
            5 ≤ vecVal 2 ((ao (ad u₀ q.1 q.2))ᵀ *ᵥ w₀)) = ∅:=by
        ext ⟨σ,ε⟩
        simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false]
        intro h5
        apply bv
        have co:=fC σ ε h5
        have pd : S_x = S₀.map σ.symm.toEmbedding:=by ext k; simp [← co k]
        rw [pd,Finset.card_map,hS₀_card]
      rw [dk,card_empty,zero_mul]
      exact Nat.zero_le _
  · by_cases bv : S_x.card = 4
    · have om : ∀ σ : Equiv.Perm (Fin d),
          ((univ : Fs (Fin d->Bool)).filter fun ε=>
            6 ≤ vecVal 2 ((ao (ad u₀ σ ε))ᵀ *ᵥ w₀)).card * 8 ≤
            if (∀ k,σ k ∈ S₀ ↔ k ∈ S_x) then Fintype.card (Fin d->Bool) else 0:=by
        intro σ
        by_cases co : ∀ k,σ k ∈ S₀ ↔ k ∈ S_x
        · rw [if_pos co]
          have h8 : 8 = 2 ^ (S_x.card - 1):=by rw [bv]; norm_num
          rw [h8]
          refine ie S_x kk _ fun k₀ hk₀ ε₁ ε₂ hQ₁ hQ₂ heq_k₀ k hk=>?_
          obtain ⟨lam₁,hlam₁_nd,hc₁⟩:=
            gE hd u₀ w₀ hu₀ hu₀_2 hw₀_nd hw₀_ne 2 (by decide) σ ε₁ hQ₁
          obtain ⟨lam₂,-,hc₂⟩:=
            gE hd u₀ w₀ hu₀ hu₀_2 hw₀_nd hw₀_ne 2 (by decide) σ ε₂ hQ₂
          have h4k₀ : (4 : ℤ) ∣ (lam₁ - lam₂) * ad u₀ σ ε₁ k₀:=by
            have h1 : (4 : ℤ) ∣ w₀ k₀ - lam₁ * ad u₀ σ ε₁ k₀:=by
              simpa [show (2 : ℤ) ^ 2 = 4 by norm_num] using hc₁ k₀
            have h2 : (4 : ℤ) ∣ w₀ k₀ - lam₂ * ad u₀ σ ε₂ k₀:=by
              simpa [show (2 : ℤ) ^ 2 = 4 by norm_num] using hc₂ k₀
            have qV : ad u₀ σ ε₁ k₀ = ad u₀ σ ε₂ k₀:=by simp [ad,heq_k₀]
            rw [← qV] at h2
            have cR:=dvd_sub h2 h1
            have heq : (w₀ k₀ - lam₂ * ad u₀ σ ε₁ k₀) - (w₀ k₀ - lam₁ * ad u₀ σ ε₁ k₀) =
                (lam₁ - lam₂) * ad u₀ σ ε₁ k₀:=by ring
            exact heq ▸ cR
          have hu_k₀_odd : ¬ (2 : ℤ) ∣ ad u₀ σ ε₁ k₀:=by
            have hσk₀ : ¬ (2 : ℤ) ∣ u₀ (σ k₀):=(hS₀_def _).mp ((co k₀).mpr hk₀)
            dsimp [ad]; cases ε₁ k₀ <;> simpa using hσk₀
          have so : IsCoprime (4 : ℤ) (ad u₀ σ ε₁ k₀):=by
            have h2c : IsCoprime (2 : ℤ) (ad u₀ σ ε₁ k₀):=
              (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hu_k₀_odd
            have h4c : IsCoprime ((2 : ℤ) ^ 2) (ad u₀ σ ε₁ k₀):=h2c.pow_left
            simpa [show (2 : ℤ) ^ 2 = 4 by norm_num] using h4c
          have oo : (4 : ℤ) ∣ lam₁ - lam₂:=so.dvd_of_dvd_mul_right h4k₀
          have h4k : (4 : ℤ) ∣ lam₁ * (ad u₀ σ ε₁ k - ad u₀ σ ε₂ k):=by
            have h1 : (4 : ℤ) ∣ w₀ k - lam₁ * ad u₀ σ ε₁ k:=by
              simpa [show (2 : ℤ) ^ 2 = 4 by norm_num] using hc₁ k
            have h2 : (4 : ℤ) ∣ w₀ k - lam₂ * ad u₀ σ ε₂ k:=by
              simpa [show (2 : ℤ) ^ 2 = 4 by norm_num] using hc₂ k
            have h3 : (4 : ℤ) ∣ (lam₁ - lam₂) * ad u₀ σ ε₂ k:=dvd_mul_of_dvd_left oo _
            have h4:=dvd_sub (dvd_sub h2 h1) h3
            have heq : ((w₀ k - lam₂ * ad u₀ σ ε₂ k) - (w₀ k - lam₁ * ad u₀ σ ε₁ k)) -
                (lam₁ - lam₂) * ad u₀ σ ε₂ k =
                lam₁ * (ad u₀ σ ε₁ k - ad u₀ σ ε₂ k):=by ring
            exact heq ▸ h4
          have sp : IsCoprime (4 : ℤ) lam₁:=by
            have h2c : IsCoprime (2 : ℤ) lam₁:=
              (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hlam₁_nd
            have h4c : IsCoprime ((2 : ℤ) ^ 2) lam₁:=h2c.pow_left
            simpa [show (2 : ℤ) ^ 2 = 4 by norm_num] using h4c
          have gO : (4 : ℤ) ∣ ad u₀ σ ε₁ k - ad u₀ σ ε₂ k:=
            sp.dvd_of_dvd_mul_left h4k
          by_contra hne_ε
          have pH : ¬ (2 : ℤ) ∣ u₀ (σ k):=(hS₀_def _).mp ((co k).mpr hk)
          have lw : ad u₀ σ ε₁ k - ad u₀ σ ε₂ k = 2 * u₀ (σ k) \/
              ad u₀ σ ε₁ k - ad u₀ σ ε₂ k = -(2 * u₀ (σ k)):=by
            dsimp [ad]
            cases h1 : ε₁ k <;> cases h2 : ε₂ k
            · exact absurd (h1.trans h2.symm) hne_ε
            · right; simp; ring
            · left; simp; ring
            · exact absurd (h1.trans h2.symm) hne_ε
          have h4u : (4 : ℤ) ∣ 2 * u₀ (σ k):=by
            rcases lw with he | he
            · rwa [he] at gO
            · rw [he,dvd_neg] at gO; exact gO
          obtain ⟨t,ht⟩:=h4u
          exact pH ⟨t,by linarith⟩
        · rw [if_neg co]
          have dk : ((univ : Fs (Fin d->Bool)).filter fun ε=>
              6 ≤ vecVal 2 ((ao (ad u₀ σ ε))ᵀ *ᵥ w₀)) = ∅:=by
            ext ε
            simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false]
            intro h6
            exact co (fC σ ε (by omega))
          rw [dk,card_empty,zero_mul]
      have qx :
          ((univ : Fs (Equiv.Perm (Fin d) × (Fin d->Bool))).filter fun q=>
            6 ≤ vecVal 2 ((ao (ad u₀ q.1 q.2))ᵀ *ᵥ w₀)).card =
          ∑ σ : Equiv.Perm (Fin d),
            ((univ : Fs (Fin d->Bool)).filter fun ε=>
              6 ≤ vecVal 2 ((ao (ad u₀ σ ε))ᵀ *ᵥ w₀)).card:=by
        simp only [Finset.card_filter,Fintype.sum_prod_type]
      have oj :
          ((univ : Fs (Equiv.Perm (Fin d) × (Fin d->Bool))).filter fun q=>
            6 ≤ vecVal 2 ((ao (ad u₀ q.1 q.2))ᵀ *ᵥ w₀)).card * 8 ≤
          ((univ : Fs (Equiv.Perm (Fin d))).filter fun σ=>∀ k,σ k ∈ S₀ ↔ k ∈ S_x).card *
            Fintype.card (Fin d->Bool):=by
        rw [qx,Finset.sum_mul]
        calc
          (∑ σ : Equiv.Perm (Fin d),
              ((univ : Fs (Fin d->Bool)).filter fun ε=>
                6 ≤ vecVal 2 ((ao (ad u₀ σ ε))ᵀ *ᵥ w₀)).card * 8)
              ≤ ∑ σ : Equiv.Perm (Fin d),
                  if (∀ k,σ k ∈ S₀ ↔ k ∈ S_x) then Fintype.card (Fin d->Bool) else 0:=
            Finset.sum_le_sum fun σ _=>om σ
          _ = ((univ : Fs (Equiv.Perm (Fin d))).filter fun σ=>∀ k,σ k ∈ S₀ ↔ k ∈ S_x).card *
                Fintype.card (Fin d->Bool):=by
            rw [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul]
      have jU:=bH S₀ S_x (by rw [hS₀_card,bv])
      rw [hS₀_card] at jU
      rw [Fintype.card_prod]
      calc
        ((univ : Fs (Equiv.Perm (Fin d) × (Fin d->Bool))).filter fun q=>
            6 ≤ vecVal 2 ((ao (ad u₀ q.1 q.2))ᵀ *ᵥ w₀)).card * (8 * d.choose 4)
            = (((univ : Fs (Equiv.Perm (Fin d) × (Fin d->Bool))).filter fun q=>
                6 ≤ vecVal 2 ((ao (ad u₀ q.1 q.2))ᵀ *ᵥ w₀)).card * 8) * d.choose 4:=by ring
        _ ≤ (((univ : Fs (Equiv.Perm (Fin d))).filter fun σ=>∀ k,σ k ∈ S₀ ↔ k ∈ S_x).card *
              Fintype.card (Fin d->Bool)) * d.choose 4:=Nat.mul_le_mul_right _ oj
        _ = (((univ : Fs (Equiv.Perm (Fin d))).filter fun σ=>∀ k,σ k ∈ S₀ ↔ k ∈ S_x).card *
              d.choose 4) * Fintype.card (Fin d->Bool):=by ring
        _ = Fintype.card (Equiv.Perm (Fin d)) * Fintype.card (Fin d->Bool):=by rw [jU]
    · have dk :
          ((univ : Fs (Equiv.Perm (Fin d) × (Fin d->Bool))).filter fun q=>
            6 ≤ vecVal 2 ((ao (ad u₀ q.1 q.2))ᵀ *ᵥ w₀)) = ∅:=by
        ext ⟨σ,ε⟩
        simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false]
        intro h6
        apply bv
        have co:=fC σ ε (by omega)
        have pd : S_x = S₀.map σ.symm.toEmbedding:=by ext k; simp [← co k]
        rw [pd,Finset.card_map,hS₀_card]
      rw [dk,card_empty,zero_mul]
      exact Nat.zero_le _
lemma jB {d : ℕ} (hd : 5 ≤ d) :
    ∃ (M : ℕ) (A : Fin M->Mx (Fin d) (Fin d) ℤ),0 < M /\
      (∀ i,ag (2 ^ 4) (A i)) /\
      ∀ w : Fin d->ℤ,w ≠ 0->
        (∀ i,(-4 : ℤ) ≤ (vecVal 2 ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal 2 w : ℤ) - 4 /\
              (vecVal 2 ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal 2 w : ℤ) - 4 ≤ 4) /\
        (∑ i : Fin M,(((vecVal 2 ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal 2 w : ℤ) - 4 : ℤ) : ℝ)) ≤
          -(1 / (d : ℝ)) * (M : ℝ):=by
  have hp : Nat.Prime 2:=Nat.prime_two
  let u₀ : Fin d->ℤ:=fun i=>
    if i.val = 0 then 5
    else if i.val = 1 then 2
    else if i.val ≤ 4 then 1
    else 0
  have hu₀_2 : u₀ ⟨2,by omega⟩ = 1:=by simp [u₀]
  have hu₀_dot : u₀ ⬝ᵥ u₀ = 32:=by
    let F5 : Fs (Fin d):=
      {⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,⟨3,by omega⟩,⟨4,by omega⟩}
    have cR : ∑ i : Fin d,u₀ i * u₀ i = ∑ i ∈ F5,u₀ i * u₀ i:=by
      symm
      refine Finset.sum_subset (subset_univ F5) fun i _ hi=>?_
      have hi5 : 5 ≤ i.val:=by
        by_contra hlt
        push Not at hlt
        apply hi
        rcases i with ⟨v,hv⟩
        interval_cases v <;> simp [F5]
      have hz : u₀ i = 0:=by dsimp [u₀]; split_ifs <;> omega
      simp [hz]
    change ∑ i : Fin d,u₀ i * u₀ i = 32
    rw [cR]
    simp only [F5,Finset.sum_insert,Finset.sum_singleton,Finset.mem_insert,
      Finset.mem_singleton,Fin.mk.injEq,Nat.reduceEqDiff,or_self,not_false_eq_true,u₀]
    norm_num
  let S₀ : Fs (Fin d):=univ.filter fun i : Fin d=>¬ (2 : ℤ) ∣ u₀ i
  have hS₀_eq : S₀ = {⟨0,by omega⟩,⟨2,by omega⟩,⟨3,by omega⟩,⟨4,by omega⟩}:=by
    ext ⟨v,hv⟩
    simp only [S₀,mem_filter,mem_univ,true_and,mem_insert,mem_singleton,Fin.mk.injEq,u₀]
    by_cases hv5 : v < 5
    · interval_cases v <;> norm_num
    · have h1 : v ≠ 0:=by omega
      have h2 : v ≠ 1:=by omega
      have h3 : ¬ v ≤ 4:=by omega
      simp [h1,h2,h3]
      omega
  have hS₀_card : S₀.card = 4:=by
    rw [hS₀_eq]
    simp [Finset.card_insert_of_notMem]
  let ι:=Equiv.Perm (Fin d) × (Fin d->Bool)
  let M:=Fintype.card ι
  have hM : 0 < M:=Fintype.card_pos
  let eqv : ι ≃ Fin M:=Fintype.equivFin ι
  let A_ι : ι->Mx (Fin d) (Fin d) ℤ:=fun q=>ao (ad u₀ q.1 q.2)
  let A : Fin M->Mx (Fin d) (Fin d) ℤ:=fun i=>A_ι (eqv.symm i)
  have kl : ∀ q : ι,ag (2 ^ 4) (A_ι q):=fun q=>
    fi (by rw [bU,hu₀_dot])
  refine ⟨M,A,hM,fun i=>kl (eqv.symm i),fun w hw=>?_⟩
  obtain ⟨w₀,hw_eq,hw₀_nd,hw₀_ne⟩:=gf hp hw
  have mP : ∀ q : ι,
      (vecVal 2 ((A_ι q)ᵀ *ᵥ w) : ℤ) - (vecVal 2 w : ℤ) - 4 =
        (vecVal 2 ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 4:=by
    intro q
    have ls : (A_ι q)ᵀ *ᵥ w = (((2 : ℕ) : ℤ) ^ vecVal 2 w) • ((A_ι q)ᵀ *ᵥ w₀):=by
      calc
        (A_ι q)ᵀ *ᵥ w = (A_ι q)ᵀ *ᵥ ((((2 : ℕ) : ℤ) ^ vecVal 2 w) • w₀):=
          congrArg ((A_ι q)ᵀ *ᵥ ·) hw_eq
        _ = (((2 : ℕ) : ℤ) ^ vecVal 2 w) • ((A_ι q)ᵀ *ᵥ w₀):=Matrix.mulVec_smul _ _ _
    have hne : (A_ι q)ᵀ *ᵥ w₀ ≠ 0:=(kl q).transpose_mulVec_ne_zero (by decide) hw₀_ne
    have hvv:=em (p:=2) (c:=vecVal 2 w) hp hne
    rw [ls,hvv]
    push_cast; ring
  have kT : ∀ q : ι,
      (-4 : ℤ) ≤ (vecVal 2 ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 4 /\
      (vecVal 2 ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 4 ≤ 4:=by
    intro q
    have hle:=ic hp (kl q) hw₀_nd
    omega
  refine ⟨fun i=>by rw [mP (eqv.symm i)]; exact kT (eqv.symm i),?_⟩
  have ol :
      (∑ i : Fin M,(((vecVal 2 ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal 2 w : ℤ) - 4 : ℤ) : ℝ)) =
      ∑ q : ι,(((vecVal 2 ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 4 : ℤ) : ℝ):=by
    symm
    refine Fintype.sum_equiv eqv _ _ fun q=>?_
    simp only [A,Equiv.symm_apply_apply]
    rw [mP q]
  rw [ol]
  let S_x : Fs (Fin d):=univ.filter fun i : Fin d=>¬ (2 : ℤ) ∣ w₀ i
  have kk : S_x.Nonempty:=by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hw₀_nd
    intro i
    by_contra hi
    have : i ∈ S_x:=mem_filter.mpr ⟨mem_univ i,hi⟩
    rw [h] at this
    exact notMem_empty i this
  obtain ⟨i₀,hi₀⟩:=kk
  have hwi₀ : ¬ (2 : ℤ) ∣ w₀ i₀:=(mem_filter.mp hi₀).2
  let aP : Fs ι:=univ.filter fun q : ι=>vecVal 2 ((A_ι q)ᵀ *ᵥ w₀) ≤ 1
  have ot : 4 * M ≤ 2 * d * aP.card:=by
    have mY : aP.card =
        ∑ σ : Equiv.Perm (Fin d),
          ((univ : Fs (Fin d->Bool)).filter fun ε=>vecVal 2 ((A_ι (σ,ε))ᵀ *ᵥ w₀) ≤ 1).card:=by
      simp only [aP,Finset.card_filter]
      exact Fintype.sum_prod_type _
    have rA : M = Fintype.card (Equiv.Perm (Fin d)) * Fintype.card (Fin d->Bool):=
      Fintype.card_prod _ _
    have rZ : ((univ : Fs (Equiv.Perm (Fin d))).filter fun σ=>σ i₀ ∈ S₀).card *
        Fintype.card (Fin d->Bool) ≤ 2 * aP.card:=by
      rw [mY,Finset.mul_sum]
      calc
        ((univ : Fs (Equiv.Perm (Fin d))).filter fun σ=>σ i₀ ∈ S₀).card *
            Fintype.card (Fin d->Bool)
            = ∑ _σ ∈ (univ : Fs (Equiv.Perm (Fin d))).filter (fun σ=>σ i₀ ∈ S₀),
                Fintype.card (Fin d->Bool):=by rw [Finset.sum_const,smul_eq_mul]
        _ ≤ ∑ σ ∈ (univ : Fs (Equiv.Perm (Fin d))).filter (fun σ=>σ i₀ ∈ S₀),
              2 * ((univ : Fs (Fin d->Bool)).filter fun ε=>
                vecVal 2 ((A_ι (σ,ε))ᵀ *ᵥ w₀) ≤ 1).card:=
          Finset.sum_le_sum fun σ hσ=>
            oC u₀ w₀ hu₀_dot hw₀_ne i₀ hwi₀ σ (mem_filter.mp (mem_filter.mp hσ).2).2
        _ ≤ ∑ σ : Equiv.Perm (Fin d),
              2 * ((univ : Fs (Fin d->Bool)).filter fun ε=>
                vecVal 2 ((A_ι (σ,ε))ᵀ *ᵥ w₀) ≤ 1).card:=
          Finset.sum_le_univ_sum_of_nonneg fun _=>Nat.zero_le _
    have jU:=jN S₀ i₀
    rw [hS₀_card] at jU
    rw [rA]
    nlinarith
  let lK : Fs ι:=univ.filter fun q : ι=>5 ≤ vecVal 2 ((A_ι q)ᵀ *ᵥ w₀)
  let lJ : Fs ι:=univ.filter fun q : ι=>6 ≤ vecVal 2 ((A_ι q)ᵀ *ᵥ w₀)
  obtain ⟨mX,mW⟩:=oB hd u₀ w₀ hu₀_dot hu₀_2 hw₀_nd hw₀_ne S₀ S_x
    hS₀_card (fun i=>by simp [S₀]) (fun i=>by simp [S_x]) ⟨i₀,hi₀⟩
  have hpt : ∀ q : ι,
      (((vecVal 2 ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 4 : ℤ) : ℝ) ≤
        (if q ∈ aP then (-3 : ℝ) else 0) +
        (if q ∈ lK then (1 : ℝ) else 0) +
        (if q ∈ lJ then (3 : ℝ) else 0):=by
    intro q
    have hb:=kT q
    by_cases h1 : vecVal 2 ((A_ι q)ᵀ *ᵥ w₀) ≤ 1
    · have hm1 : q ∈ aP:=mem_filter.mpr ⟨mem_univ q,h1⟩
      have hm2 : q ∉ lK:=fun hc=>by have:=(mem_filter.mp hc).2; omega
      have hm3 : q ∉ lJ:=fun hc=>by have:=(mem_filter.mp hc).2; omega
      rw [if_pos hm1,if_neg hm2,if_neg hm3]
      have : ((vecVal 2 ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 4 : ℤ) ≤ -3:=by omega
      have : (((vecVal 2 ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 4 : ℤ) : ℝ) ≤ -3:=by exact_mod_cast this
      linarith
    · by_cases h6 : 6 ≤ vecVal 2 ((A_ι q)ᵀ *ᵥ w₀)
      · have hm1 : q ∉ aP:=fun hc=>h1 (mem_filter.mp hc).2
        have hm2 : q ∈ lK:=mem_filter.mpr ⟨mem_univ q,by omega⟩
        have hm3 : q ∈ lJ:=mem_filter.mpr ⟨mem_univ q,h6⟩
        rw [if_neg hm1,if_pos hm2,if_pos hm3]
        have : ((vecVal 2 ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 4 : ℤ) ≤ 4:=hb.2
        have : (((vecVal 2 ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 4 : ℤ) : ℝ) ≤ 4:=by exact_mod_cast this
        linarith
      · by_cases h5 : 5 ≤ vecVal 2 ((A_ι q)ᵀ *ᵥ w₀)
        · have hm1 : q ∉ aP:=fun hc=>h1 (mem_filter.mp hc).2
          have hm2 : q ∈ lK:=mem_filter.mpr ⟨mem_univ q,h5⟩
          have hm3 : q ∉ lJ:=fun hc=>h6 (mem_filter.mp hc).2
          rw [if_neg hm1,if_pos hm2,if_neg hm3]
          have : ((vecVal 2 ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 4 : ℤ) ≤ 1:=by omega
          have : (((vecVal 2 ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 4 : ℤ) : ℝ) ≤ 1:=by exact_mod_cast this
          linarith
        · have hm1 : q ∉ aP:=fun hc=>h1 (mem_filter.mp hc).2
          have hm2 : q ∉ lK:=fun hc=>h5 (mem_filter.mp hc).2
          have hm3 : q ∉ lJ:=fun hc=>h6 (mem_filter.mp hc).2
          rw [if_neg hm1,if_neg hm2,if_neg hm3]
          have : ((vecVal 2 ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 4 : ℤ) ≤ 0:=by omega
          have : (((vecVal 2 ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 4 : ℤ) : ℝ) ≤ 0:=by exact_mod_cast this
          linarith
  have ok :
      (∑ q : ι,(((vecVal 2 ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 4 : ℤ) : ℝ)) ≤
        -3 * (aP.card : ℝ) + (lK.card : ℝ) + 3 * (lJ.card : ℝ):=by
    calc
      (∑ q : ι,(((vecVal 2 ((A_ι q)ᵀ *ᵥ w₀) : ℤ) - 4 : ℤ) : ℝ))
          ≤ ∑ q : ι,((if q ∈ aP then (-3 : ℝ) else 0) +
              (if q ∈ lK then (1 : ℝ) else 0) + (if q ∈ lJ then (3 : ℝ) else 0)):=
        Finset.sum_le_sum fun q _=>hpt q
      _ = -3 * (aP.card : ℝ) + (lK.card : ℝ) + 3 * (lJ.card : ℝ):=by
        rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
        simp only [Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
        ring
  have ly : (0 : ℝ) < (d : ℝ):=by exact_mod_cast (show 0 < d by omega)
  have hch4 : (d : ℝ) ≤ (d.choose 4 : ℝ):=by exact_mod_cast nk hd
  have tC : 6 * ((M : ℝ) / (d : ℝ)) ≤ 3 * (aP.card : ℝ):=by
    rw [← mul_div_assoc,div_le_iff₀ ly]
    have h : ((4 * M : ℕ) : ℝ) ≤ ((2 * d * aP.card : ℕ) : ℝ):=by exact_mod_cast ot
    push_cast at h; linarith
  have mX' : lK.card * d.choose 4 ≤ M:=mX
  have mW' : lJ.card * (8 * d.choose 4) ≤ M:=mW
  have hPos1_R : (lK.card : ℝ) ≤ (M : ℝ) / (d : ℝ):=by
    rw [le_div_iff₀ ly]
    have h : ((lK.card * d.choose 4 : ℕ) : ℝ) ≤ (M : ℝ):=Nat.cast_le.mpr mX'
    push_cast at h
    nlinarith [Nat.cast_nonneg (α:=ℝ) lK.card]
  have hPos2_R : 3 * (lJ.card : ℝ) ≤ (M : ℝ) / (d : ℝ):=by
    rw [le_div_iff₀ ly]
    have h : ((lJ.card * (8 * d.choose 4) : ℕ) : ℝ) ≤ (M : ℝ):=Nat.cast_le.mpr mW'
    push_cast at h
    nlinarith [Nat.cast_nonneg (α:=ℝ) lJ.card]
  have pJ : -3 * (aP.card : ℝ) + (lK.card : ℝ) + 3 * (lJ.card : ℝ) ≤
      -(1 / (d : ℝ)) * (M : ℝ):=by
    have hMnn : (0 : ℝ) ≤ (M : ℝ) / (d : ℝ):=by positivity
    have hrew : -(1 / (d : ℝ)) * (M : ℝ) = -((M : ℝ) / (d : ℝ)):=by ring
    rw [hrew]
    linarith
  exact ok.trans pJ
lemma pf {x : ℝ} (hx : |x| ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2:=by
  have hb:=Real.exp_bound hx (n:=2) (by decide)
  have ec : (∑ m ∈ Finset.range 2,x ^ m / (m.factorial : ℝ)) = 1 + x:=by
    simp [Finset.sum_range_succ]
  rw [ec] at hb
  have h1:=(abs_le.mp hb).2
  have hsq : |x| ^ 2 = x ^ 2:=sq_abs x
  rw [hsq] at h1
  norm_num [Nat.factorial] at h1
  nlinarith [sq_nonneg x]
def lb (T M : ℕ) : (Fin (T + 1)->Fin M) ≃ Fin M × (Fin T->Fin M) where
  toFun f:=(f 0,fun j=>f j.succ)
  invFun pr:=Fin.cons pr.1 pr.2
  left_inv f:=by
    funext k
    refine Fin.cases ?_ (fun j=>?_) k
    · simp
    · simp
  right_inv pr:=by
    rcases pr with ⟨i,g⟩
    ext
    · simp
    · simp
def oF {T t : ℕ} (ht : t ≤ T) (M : ℕ) :
    (Fin T->Fin M) ≃ (Fin t->Fin M) × (Fin (T - t)->Fin M) where
  toFun f:=(fun j=>f ⟨j.val,by omega⟩,fun j=>f ⟨t + j.val,by omega⟩)
  invFun pr k:=
    if hk : k.val < t then pr.1 ⟨k.val,hk⟩
    else pr.2 ⟨k.val - t,by omega⟩
  left_inv f:=by
    funext ⟨k,hk⟩
    by_cases hlt : k < t
    · simp [hlt]
    · simp only [dif_neg hlt]
      congr 1
      apply Fin.ext
      change t + (k - t) = k
      omega
  right_inv pr:=by
    rcases pr with ⟨g,h⟩
    apply Prod.ext
    · funext ⟨k,hk⟩
      simp [hk]
    · funext ⟨k,hk⟩
      have hnot : ¬ (t + k < t):=by omega
      simp only [dif_neg hnot]
      congr 1
      apply Fin.ext
      change t + k - t = k
      omega
def fA {d M : ℕ} (A : Fin M->Mx (Fin d) (Fin d) ℤ) :
    ∀ T : ℕ,(Fin T->Fin M)->Mx (Fin d) (Fin d) ℤ
  | 0,_=>1
  | T + 1,f=>A (f 0) * fA A T (fun j=>f j.succ)
lemma fQ {d p s M : ℕ} {A : Fin M->Mx (Fin d) (Fin d) ℤ}
    (hA : ∀ i,ag (p ^ s) (A i)) :
    ∀ T : ℕ,∀ f : Fin T->Fin M,ag (p ^ (s * T)) (fA A T f)
  | 0,_=>by simpa [fA] using jb
  | T + 1,f=>by
    have h1:=hA (f 0)
    have h2:=fQ hA T (fun j=>f j.succ)
    have ls:=h1.mul h2
    have or : p ^ s * p ^ (s * T) = p ^ (s * (T + 1)):=by
      rw [← pow_add]; congr 1; ring
    rwa [or] at ls
def af {d M : ℕ} (A : Fin M->Mx (Fin d) (Fin d) ℤ)
    (w : Fin d->ℤ) (T : ℕ) (f : Fin T->Fin M) : Fin d->ℤ:=
  (fA A T f)ᵀ *ᵥ w
lemma kP {d M : ℕ} (A : Fin M->Mx (Fin d) (Fin d) ℤ)
    (w : Fin d->ℤ) (f : Fin 0->Fin M) : af A w 0 f = w:=by
  simp [af,fA]
lemma kQ {d M : ℕ} (A : Fin M->Mx (Fin d) (Fin d) ℤ)
    (w : Fin d->ℤ) (T : ℕ) (f : Fin (T + 1)->Fin M) :
    af A w (T + 1) f = af A ((A (f 0))ᵀ *ᵥ w) T (fun j=>f j.succ):=by
  simp only [af,fA,Matrix.transpose_mul,Matrix.mulVec_mulVec]
lemma qz {d p s M : ℕ} (hp : p.Prime)
    {A : Fin M->Mx (Fin d) (Fin d) ℤ}
    (hA : ∀ i,ag (p ^ s) (A i))
    {lam ρ : ℝ} (hρ : 0 ≤ ρ)
    (oV : ∀ w : Fin d->ℤ,w ≠ 0->
      ∑ i : Fin M,Real.exp (lam * (((vecVal p ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal p w : ℤ) - (s : ℤ) : ℤ) : ℝ)) ≤
        ρ * (M : ℝ)) :
    ∀ T : ℕ,∀ w : Fin d->ℤ,w ≠ 0->∀ K : ℤ,
      ∑ f : Fin T->Fin M,
        Real.exp (lam * (((vecVal p (af A w T f) : ℤ) - (s : ℤ) * (T : ℤ) - K : ℤ) : ℝ)) ≤
        (ρ * (M : ℝ)) ^ T * Real.exp (lam * (((vecVal p w : ℤ) - K : ℤ) : ℝ)):=by
  intro T
  induction T with
  | zero=>
    intro w _ K
    rw [Fintype.sum_unique]
    simp [kP]
  | succ T ih=>
    intro w hw K
    have mO :
        (∑ f : Fin (T + 1)->Fin M,
          Real.exp (lam * (((vecVal p (af A w (T + 1) f) : ℤ) - (s : ℤ) * ((T + 1 : ℕ) : ℤ) - K : ℤ) : ℝ))) =
        ∑ i : Fin M,∑ g : Fin T->Fin M,
          Real.exp (lam * (((vecVal p (af A ((A i)ᵀ *ᵥ w) T g) : ℤ) - (s : ℤ) * (T : ℤ) - (K + (s : ℤ)) : ℤ) : ℝ)):=by
      have h1:=Fintype.sum_equiv (lb T M)
        (fun f : Fin (T + 1)->Fin M=>
          Real.exp (lam * (((vecVal p (af A w (T + 1) f) : ℤ) - (s : ℤ) * ((T + 1 : ℕ) : ℤ) - K : ℤ) : ℝ)))
        (fun pr : Fin M × (Fin T->Fin M)=>
          Real.exp (lam * (((vecVal p (af A ((A pr.1)ᵀ *ᵥ w) T pr.2) : ℤ) - (s : ℤ) * (T : ℤ) - (K + (s : ℤ)) : ℤ) : ℝ)))
        (fun f=>by
          simp only [lb,Equiv.coe_fn_mk,kQ]
          congr 2; push_cast; ring)
      rw [h1,Fintype.sum_prod_type]
    rw [mO]
    have h1 : ∀ i : Fin M,
        (∑ g : Fin T->Fin M,
          Real.exp (lam * (((vecVal p (af A ((A i)ᵀ *ᵥ w) T g) : ℤ) - (s : ℤ) * (T : ℤ) - (K + (s : ℤ)) : ℤ) : ℝ))) ≤
        (ρ * (M : ℝ)) ^ T * Real.exp (lam * (((vecVal p ((A i)ᵀ *ᵥ w) : ℤ) - (K + (s : ℤ)) : ℤ) : ℝ)):=
      fun i=>ih ((A i)ᵀ *ᵥ w) ((hA i).transpose_mulVec_ne_zero (pow_pos hp.pos s) hw) (K + (s : ℤ))
    calc
      (∑ i : Fin M,∑ g : Fin T->Fin M,
          Real.exp (lam * (((vecVal p (af A ((A i)ᵀ *ᵥ w) T g) : ℤ) - (s : ℤ) * (T : ℤ) - (K + (s : ℤ)) : ℤ) : ℝ)))
          ≤ ∑ i : Fin M,(ρ * (M : ℝ)) ^ T *
              Real.exp (lam * (((vecVal p ((A i)ᵀ *ᵥ w) : ℤ) - (K + (s : ℤ)) : ℤ) : ℝ)):=
        Finset.sum_le_sum fun i _=>h1 i
      _ = (ρ * (M : ℝ)) ^ T * Real.exp (lam * (((vecVal p w : ℤ) - K : ℤ) : ℝ)) *
          ∑ i : Fin M,
            Real.exp (lam * (((vecVal p ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal p w : ℤ) - (s : ℤ) : ℤ) : ℝ)):=by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _=>?_
        rw [mul_assoc,← Real.exp_add]
        congr 2
        push_cast; ring
      _ ≤ (ρ * (M : ℝ)) ^ T * Real.exp (lam * (((vecVal p w : ℤ) - K : ℤ) : ℝ)) * (ρ * (M : ℝ)):=by
        have hnn : 0 ≤ (ρ * (M : ℝ)) ^ T * Real.exp (lam * (((vecVal p w : ℤ) - K : ℤ) : ℝ)):=by
          positivity
        exact mul_le_mul_of_nonneg_left (oV w hw) hnn
      _ = (ρ * (M : ℝ)) ^ (T + 1) * Real.exp (lam * (((vecVal p w : ℤ) - K : ℤ) : ℝ)):=by
        rw [pow_succ]; ring
noncomputable def hitSum {d p s M a : ℕ} (A : Fin M->Mx (Fin d) (Fin d) ℤ)
    (T : ℕ) (w : Fin d->ℤ) (K : ℤ) : ℝ:=
  ∑ f : Fin T->Fin M,∑ t : Fin T,
    if K ≤ (vecVal p (af A w t.val (fun j=>f ⟨j.val,by omega⟩)) : ℤ) - (s : ℤ) * (t.val : ℤ) /\
       (vecVal p (af A w t.val (fun j=>f ⟨j.val,by omega⟩)) : ℤ) - (s : ℤ) * (t.val : ℤ) < K + (a : ℤ)
    then (1 : ℝ) else 0
lemma op {d p s M a : ℕ} (hp : p.Prime)
    {A : Fin M->Mx (Fin d) (Fin d) ℤ}
    (hA : ∀ i,ag (p ^ s) (A i))
    {lam ρ : ℝ} (hlam : 0 < lam) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (oV : ∀ w : Fin d->ℤ,w ≠ 0->
      ∑ i : Fin M,Real.exp (lam * (((vecVal p ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal p w : ℤ) - (s : ℤ) : ℤ) : ℝ)) ≤
        ρ * (M : ℝ)) :
    ∀ T : ℕ,∀ w : Fin d->ℤ,w ≠ 0->∀ K : ℤ,
      hitSum (p:=p) (s:=s) (a:=a) A T w K ≤
        (Real.exp (lam * (a : ℝ)) / (1 - ρ)) * (M : ℝ) ^ T:=by
  let C₀ : ℝ:=Real.exp (lam * (a : ℝ)) / (1 - ρ)
  have h1mr : 0 < 1 - ρ:=by linarith
  have hC₀_nn : 0 ≤ C₀:=div_nonneg (Real.exp_pos _).le h1mr.le
  intro T
  induction T with
  | zero=>
    intro w _ K
    simp only [hitSum,Fin.sum_univ_zero,Finset.sum_const_zero,pow_zero,mul_one]
    exact hC₀_nn
  | succ T ih=>
    intro w hw K
    by_cases hhi : K + (a : ℤ) ≤ (vecVal p w : ℤ)
    · have mO : hitSum (p:=p) (s:=s) (a:=a) A (T + 1) w K =
          ∑ i : Fin M,hitSum (p:=p) (s:=s) (a:=a) A T ((A i)ᵀ *ᵥ w) (K + (s : ℤ)):=by
        unfold hitSum
        have ta : ∀ f : Fin (T + 1)->Fin M,
            (∑ t : Fin (T + 1),
              if K ≤ (vecVal p (af A w t.val (fun j=>f ⟨j.val,by omega⟩)) : ℤ) - (s : ℤ) * (t.val : ℤ) /\
                 (vecVal p (af A w t.val (fun j=>f ⟨j.val,by omega⟩)) : ℤ) - (s : ℤ) * (t.val : ℤ) < K + (a : ℤ)
              then (1 : ℝ) else 0) =
            ∑ t : Fin T,
              if K + (s : ℤ) ≤ (vecVal p (af A ((A (f 0))ᵀ *ᵥ w) t.val (fun j=>f ⟨j.val + 1,by omega⟩)) : ℤ) - (s : ℤ) * (t.val : ℤ) /\
                 (vecVal p (af A ((A (f 0))ᵀ *ᵥ w) t.val (fun j=>f ⟨j.val + 1,by omega⟩)) : ℤ) - (s : ℤ) * (t.val : ℤ) < K + (s : ℤ) + (a : ℤ)
              then (1 : ℝ) else 0:=by
          intro f
          rw [Fin.sum_univ_succ]
          have h0_eq :
              (if K ≤ (vecVal p (af A w 0 (fun j=>f ⟨j.val,by omega⟩)) : ℤ) - (s : ℤ) * ((0 : ℕ) : ℤ) /\
                  (vecVal p (af A w 0 (fun j=>f ⟨j.val,by omega⟩)) : ℤ) - (s : ℤ) * ((0 : ℕ) : ℤ) < K + (a : ℤ)
               then (1 : ℝ) else 0) = 0:=by
            rw [kP]
            exact if_neg (fun hc=>by omega)
          change (if K ≤ (vecVal p (af A w 0 (fun j=>f ⟨j.val,by omega⟩)) : ℤ) - (s : ℤ) * ((0 : ℕ) : ℤ) /\
                     (vecVal p (af A w 0 (fun j=>f ⟨j.val,by omega⟩)) : ℤ) - (s : ℤ) * ((0 : ℕ) : ℤ) < K + (a : ℤ)
                  then (1 : ℝ) else 0) + _ = _
          rw [h0_eq,zero_add]
          refine Finset.sum_congr rfl fun t _=>?_
          have qY :
              af A w t.succ.val (fun j=>f ⟨j.val,by omega⟩) =
              af A ((A (f 0))ᵀ *ᵥ w) t.val (fun j=>f ⟨j.val + 1,by omega⟩):=by
            change af A w (t.val + 1) (fun j=>f ⟨j.val,by omega⟩) = _
            rw [kQ]
            rfl
          rw [qY]
          have hiff :
              (K ≤ (vecVal p (af A ((A (f 0))ᵀ *ᵥ w) t.val (fun j=>f ⟨j.val + 1,by omega⟩)) : ℤ) - (s : ℤ) * (t.succ.val : ℤ) /\
               (vecVal p (af A ((A (f 0))ᵀ *ᵥ w) t.val (fun j=>f ⟨j.val + 1,by omega⟩)) : ℤ) - (s : ℤ) * (t.succ.val : ℤ) < K + (a : ℤ)) ↔
              (K + (s : ℤ) ≤ (vecVal p (af A ((A (f 0))ᵀ *ᵥ w) t.val (fun j=>f ⟨j.val + 1,by omega⟩)) : ℤ) - (s : ℤ) * (t.val : ℤ) /\
               (vecVal p (af A ((A (f 0))ᵀ *ᵥ w) t.val (fun j=>f ⟨j.val + 1,by omega⟩)) : ℤ) - (s : ℤ) * (t.val : ℤ) < K + (s : ℤ) + (a : ℤ)):=by
            have hts : (t.succ.val : ℤ) = (t.val : ℤ) + 1:=by simp
            rw [hts]; constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
          simp only [hiff]
        simp_rw [ta]
        have heq1:=Fintype.sum_equiv (lb T M)
          (fun f : Fin (T + 1)->Fin M=>
            ∑ t : Fin T,
              if K + (s : ℤ) ≤ (vecVal p (af A ((A (f 0))ᵀ *ᵥ w) t.val (fun j=>f ⟨j.val + 1,by omega⟩)) : ℤ) - (s : ℤ) * (t.val : ℤ) /\
                 (vecVal p (af A ((A (f 0))ᵀ *ᵥ w) t.val (fun j=>f ⟨j.val + 1,by omega⟩)) : ℤ) - (s : ℤ) * (t.val : ℤ) < K + (s : ℤ) + (a : ℤ)
              then (1 : ℝ) else 0)
          (fun pr : Fin M × (Fin T->Fin M)=>
            ∑ t : Fin T,
              if K + (s : ℤ) ≤ (vecVal p (af A ((A pr.1)ᵀ *ᵥ w) t.val (fun j=>pr.2 ⟨j.val,by omega⟩)) : ℤ) - (s : ℤ) * (t.val : ℤ) /\
                 (vecVal p (af A ((A pr.1)ᵀ *ᵥ w) t.val (fun j=>pr.2 ⟨j.val,by omega⟩)) : ℤ) - (s : ℤ) * (t.val : ℤ) < K + (s : ℤ) + (a : ℤ)
              then (1 : ℝ) else 0)
          (fun _=>rfl)
        rw [heq1,Fintype.sum_prod_type]
      rw [mO]
      calc
        (∑ i : Fin M,hitSum (p:=p) (s:=s) (a:=a) A T ((A i)ᵀ *ᵥ w) (K + (s : ℤ)))
            ≤ ∑ _i : Fin M,C₀ * (M : ℝ) ^ T:=
          Finset.sum_le_sum fun i _=>
            ih ((A i)ᵀ *ᵥ w) ((hA i).transpose_mulVec_ne_zero (pow_pos hp.pos s) hw) (K + (s : ℤ))
        _ = C₀ * (M : ℝ) ^ (T + 1):=by
          rw [Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_succ]
          ring
    · have hlo : (vecVal p w : ℤ) - K ≤ (a : ℤ):=by omega
      unfold hitSum
      rw [Finset.sum_comm]
      have oU : ∀ t : Fin (T + 1),
          (∑ f : Fin (T + 1)->Fin M,
            if K ≤ (vecVal p (af A w t.val (fun j=>f ⟨j.val,by omega⟩)) : ℤ) - (s : ℤ) * (t.val : ℤ) /\
               (vecVal p (af A w t.val (fun j=>f ⟨j.val,by omega⟩)) : ℤ) - (s : ℤ) * (t.val : ℤ) < K + (a : ℤ)
            then (1 : ℝ) else 0) ≤
          Real.exp (lam * (a : ℝ)) * ρ ^ t.val * (M : ℝ) ^ (T + 1):=by
        intro t
        have hpref :
            (∑ f : Fin (T + 1)->Fin M,
              if K ≤ (vecVal p (af A w t.val (fun j=>f ⟨j.val,by omega⟩)) : ℤ) - (s : ℤ) * (t.val : ℤ) /\
                 (vecVal p (af A w t.val (fun j=>f ⟨j.val,by omega⟩)) : ℤ) - (s : ℤ) * (t.val : ℤ) < K + (a : ℤ)
              then (1 : ℝ) else 0) =
            (M : ℝ) ^ (T + 1 - t.val) *
              ∑ g : Fin t.val->Fin M,
                if K ≤ (vecVal p (af A w t.val g) : ℤ) - (s : ℤ) * (t.val : ℤ) /\
                   (vecVal p (af A w t.val g) : ℤ) - (s : ℤ) * (t.val : ℤ) < K + (a : ℤ)
                then (1 : ℝ) else 0:=by
          have h1:=Fintype.sum_equiv (oF (show t.val ≤ T + 1 by omega) M)
            (fun f : Fin (T + 1)->Fin M=>
              if K ≤ (vecVal p (af A w t.val (fun j=>f ⟨j.val,by omega⟩)) : ℤ) - (s : ℤ) * (t.val : ℤ) /\
                 (vecVal p (af A w t.val (fun j=>f ⟨j.val,by omega⟩)) : ℤ) - (s : ℤ) * (t.val : ℤ) < K + (a : ℤ)
              then (1 : ℝ) else 0)
            (fun pr : (Fin t.val->Fin M) × (Fin (T + 1 - t.val)->Fin M)=>
              if K ≤ (vecVal p (af A w t.val pr.1) : ℤ) - (s : ℤ) * (t.val : ℤ) /\
                 (vecVal p (af A w t.val pr.1) : ℤ) - (s : ℤ) * (t.val : ℤ) < K + (a : ℤ)
              then (1 : ℝ) else 0)
            (fun _=>rfl)
          rw [h1,Fintype.sum_prod_type]
          have mT : ∀ g : Fin t.val->Fin M,
              (∑ _h : Fin (T + 1 - t.val)->Fin M,
                if K ≤ (vecVal p (af A w t.val g) : ℤ) - (s : ℤ) * (t.val : ℤ) /\
                   (vecVal p (af A w t.val g) : ℤ) - (s : ℤ) * (t.val : ℤ) < K + (a : ℤ)
                then (1 : ℝ) else 0) =
              (M : ℝ) ^ (T + 1 - t.val) *
                (if K ≤ (vecVal p (af A w t.val g) : ℤ) - (s : ℤ) * (t.val : ℤ) /\
                    (vecVal p (af A w t.val g) : ℤ) - (s : ℤ) * (t.val : ℤ) < K + (a : ℤ)
                 then (1 : ℝ) else 0):=fun g=>by
            rw [Finset.sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
              nsmul_eq_mul,Nat.cast_pow]
          simp_rw [mT,← Finset.mul_sum]
        rw [hpref]
        have se :
            (∑ g : Fin t.val->Fin M,
              if K ≤ (vecVal p (af A w t.val g) : ℤ) - (s : ℤ) * (t.val : ℤ) /\
                 (vecVal p (af A w t.val g) : ℤ) - (s : ℤ) * (t.val : ℤ) < K + (a : ℤ)
              then (1 : ℝ) else 0) ≤
            ∑ g : Fin t.val->Fin M,
              Real.exp (lam * (((vecVal p (af A w t.val g) : ℤ) - (s : ℤ) * (t.val : ℤ) - K : ℤ) : ℝ)):=by
          refine Finset.sum_le_sum fun g _=>?_
          split_ifs with hc
          · have hnn : (0 : ℝ) ≤ lam * (((vecVal p (af A w t.val g) : ℤ) - (s : ℤ) * (t.val : ℤ) - K : ℤ) : ℝ):=by
              have hge : (0 : ℝ) ≤ (((vecVal p (af A w t.val g) : ℤ) - (s : ℤ) * (t.val : ℤ) - K : ℤ) : ℝ):=by
                have : (0 : ℤ) ≤ (vecVal p (af A w t.val g) : ℤ) - (s : ℤ) * (t.val : ℤ) - K:=by omega
                exact_mod_cast this
              exact mul_nonneg hlam.le hge
            exact Real.one_le_exp hnn
          · exact (Real.exp_pos _).le
        have hdec:=qz hp hA hρ0 oV t.val w hw K
        have sf : Real.exp (lam * (((vecVal p w : ℤ) - K : ℤ) : ℝ)) ≤
            Real.exp (lam * (a : ℝ)):=by
          apply Real.exp_le_exp.mpr
          have hloR : (((vecVal p w : ℤ) - K : ℤ) : ℝ) ≤ (a : ℝ):=by exact_mod_cast hlo
          exact mul_le_mul_of_nonneg_left hloR hlam.le
        have hMpow : (M : ℝ) ^ (T + 1 - t.val) * (M : ℝ) ^ t.val = (M : ℝ) ^ (T + 1):=by
          rw [← pow_add]; congr 1; omega
        calc
          (M : ℝ) ^ (T + 1 - t.val) *
              (∑ g : Fin t.val->Fin M,
                if K ≤ (vecVal p (af A w t.val g) : ℤ) - (s : ℤ) * (t.val : ℤ) /\
                   (vecVal p (af A w t.val g) : ℤ) - (s : ℤ) * (t.val : ℤ) < K + (a : ℤ)
                then (1 : ℝ) else 0)
              ≤ (M : ℝ) ^ (T + 1 - t.val) *
                  ((ρ * (M : ℝ)) ^ t.val * Real.exp (lam * (((vecVal p w : ℤ) - K : ℤ) : ℝ))):=
            mul_le_mul_of_nonneg_left (se.trans hdec) (by positivity)
          _ ≤ (M : ℝ) ^ (T + 1 - t.val) *
                  ((ρ * (M : ℝ)) ^ t.val * Real.exp (lam * (a : ℝ))):=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left sf (by positivity)) (by positivity)
          _ = Real.exp (lam * (a : ℝ)) * ρ ^ t.val * ((M : ℝ) ^ (T + 1 - t.val) * (M : ℝ) ^ t.val):=by
            rw [mul_pow]; ring
          _ = Real.exp (lam * (a : ℝ)) * ρ ^ t.val * (M : ℝ) ^ (T + 1):=by rw [hMpow]
      have hgeom : (∑ t : Fin (T + 1),ρ ^ t.val) ≤ 1 / (1 - ρ):=by
        rw [le_div_iff₀ h1mr]
        have hfin : (∑ t : Fin (T + 1),ρ ^ t.val) = ∑ k ∈ Finset.range (T + 1),ρ ^ k:=
          Fin.sum_univ_eq_sum_range (fun k=>ρ ^ k) (T + 1)
        rw [hfin,geom_sum_mul_neg]
        have hnn : 0 ≤ ρ ^ (T + 1):=pow_nonneg hρ0 _
        linarith
      calc
        (∑ t : Fin (T + 1),∑ f : Fin (T + 1)->Fin M,
            if K ≤ (vecVal p (af A w t.val (fun j=>f ⟨j.val,by omega⟩)) : ℤ) - (s : ℤ) * (t.val : ℤ) /\
               (vecVal p (af A w t.val (fun j=>f ⟨j.val,by omega⟩)) : ℤ) - (s : ℤ) * (t.val : ℤ) < K + (a : ℤ)
            then (1 : ℝ) else 0)
            ≤ ∑ t : Fin (T + 1),(Real.exp (lam * (a : ℝ)) * ρ ^ t.val * (M : ℝ) ^ (T + 1)):=
          Finset.sum_le_sum fun t _=>oU t
        _ = Real.exp (lam * (a : ℝ)) * (M : ℝ) ^ (T + 1) * (∑ t : Fin (T + 1),ρ ^ t.val):=by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _=>by ring
        _ ≤ Real.exp (lam * (a : ℝ)) * (M : ℝ) ^ (T + 1) * (1 / (1 - ρ)):=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = (Real.exp (lam * (a : ℝ)) / (1 - ρ)) * (M : ℝ) ^ (T + 1):=by ring
lemma algFilter_primePower {d p a : ℕ} (hd : 5 ≤ d) (hp : p.Prime) (ha : 1 ≤ a)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (L m : ℕ) (B : Fin m->Mx (Fin d) (Fin d) ℤ),dX (p ^ a) L m B δ:=by
  have hfam : ∃ (s M : ℕ) (A : Fin M->Mx (Fin d) (Fin d) ℤ),
      1 ≤ s /\ 0 < M /\ (∀ i,ag (p ^ s) (A i)) /\
      ∀ w : Fin d->ℤ,w ≠ 0->
        (∀ i,-(s : ℤ) ≤ (vecVal p ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal p w : ℤ) - (s : ℤ) /\
              (vecVal p ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal p w : ℤ) - (s : ℤ) ≤ (s : ℤ)) /\
        (∑ i : Fin M,(((vecVal p ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal p w : ℤ) - (s : ℤ) : ℤ) : ℝ)) ≤
          -(1 / (d : ℝ)) * (M : ℝ):=by
    by_cases hp2 : p = 2
    · subst hp2
      obtain ⟨M,A,hM,fh,hdrift⟩:=jB hd
      exact ⟨4,M,A,by decide,hM,fh,hdrift⟩
    · obtain ⟨M,A,hM,fh,hdrift⟩:=jC hd hp hp2
      exact ⟨2,M,A,by decide,hM,fh,hdrift⟩
  obtain ⟨s,M,A,hs,hM,hA,hdrift⟩:=hfam
  let c : ℝ:=1 / (d : ℝ)
  let lam : ℝ:=c / (2 * (s : ℝ) ^ 2)
  let ρ : ℝ:=1 - c ^ 2 / (4 * (s : ℝ) ^ 2)
  have hd_ge5 : (5 : ℝ) ≤ (d : ℝ):=by exact_mod_cast hd
  have hs_ge1 : (1 : ℝ) ≤ (s : ℝ):=by exact_mod_cast hs
  have hc_pos : 0 < c:=by dsimp [c]; positivity
  have hc_le1 : c ≤ 1 / 5:=by
    dsimp [c]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have kS : 0 < lam:=by dsimp [lam]; positivity
  have hρ0 : 0 ≤ ρ:=by
    dsimp [ρ]
    have h1 : c ^ 2 / (4 * (s : ℝ) ^ 2) ≤ 1:=by
      rw [div_le_one (by positivity)]
      nlinarith
    linarith
  have hρ1 : ρ < 1:=by
    dsimp [ρ]
    have : 0 < c ^ 2 / (4 * (s : ℝ) ^ 2):=by positivity
    linarith
  have oV : ∀ w : Fin d->ℤ,w ≠ 0->
      ∑ i : Fin M,Real.exp (lam * (((vecVal p ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal p w : ℤ) - (s : ℤ) : ℤ) : ℝ)) ≤
        ρ * (M : ℝ):=by
    intro w hw
    obtain ⟨hb,ec⟩:=hdrift w hw
    have oU : ∀ i : Fin M,
        Real.exp (lam * (((vecVal p ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal p w : ℤ) - (s : ℤ) : ℤ) : ℝ)) ≤
          1 + lam * (((vecVal p ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal p w : ℤ) - (s : ℤ) : ℤ) : ℝ) +
          lam ^ 2 * (s : ℝ) ^ 2:=by
      intro i
      let Δ : ℝ:=(((vecVal p ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal p w : ℤ) - (s : ℤ) : ℤ) : ℝ)
      have hΔ : |Δ| ≤ (s : ℝ):=by
        rw [abs_le]
        have h1 : -(s : ℝ) ≤ Δ:=by dsimp only [Δ]; exact_mod_cast (hb i).1
        have h2 : Δ ≤ (s : ℝ):=by dsimp only [Δ]; exact_mod_cast (hb i).2
        exact ⟨h1,h2⟩
      have hlamΔ : |lam * Δ| ≤ 1:=by
        rw [abs_mul,abs_of_pos kS]
        have h1 : lam * |Δ| ≤ lam * (s : ℝ):=mul_le_mul_of_nonneg_left hΔ kS.le
        have h2 : lam * (s : ℝ) ≤ 1:=by
          dsimp [lam]
          rw [div_mul_eq_mul_div,div_le_one (by positivity)]
          nlinarith
        exact h1.trans h2
      have hq:=pf hlamΔ
      have hsq : (lam * Δ) ^ 2 ≤ lam ^ 2 * (s : ℝ) ^ 2:=by
        rw [mul_pow]
        have : Δ ^ 2 ≤ (s : ℝ) ^ 2:=by nlinarith [abs_le.mp hΔ]
        exact mul_le_mul_of_nonneg_left this (sq_nonneg lam)
      linarith
    calc
      (∑ i : Fin M,Real.exp (lam * (((vecVal p ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal p w : ℤ) - (s : ℤ) : ℤ) : ℝ)))
          ≤ ∑ i : Fin M,(1 + lam * (((vecVal p ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal p w : ℤ) - (s : ℤ) : ℤ) : ℝ) +
              lam ^ 2 * (s : ℝ) ^ 2):=Finset.sum_le_sum fun i _=>oU i
      _ = (M : ℝ) + lam * (∑ i : Fin M,(((vecVal p ((A i)ᵀ *ᵥ w) : ℤ) - (vecVal p w : ℤ) - (s : ℤ) : ℤ) : ℝ)) +
          lam ^ 2 * (s : ℝ) ^ 2 * (M : ℝ):=by
        simp only [Finset.sum_add_distrib,Finset.sum_const,card_univ,Fintype.card_fin,
          nsmul_eq_mul,← Finset.mul_sum]
        ring
      _ ≤ (M : ℝ) + lam * (-c * (M : ℝ)) + lam ^ 2 * (s : ℝ) ^ 2 * (M : ℝ):=by
        have h1:=mul_le_mul_of_nonneg_left ec kS.le
        have h2 : -(1 / (d : ℝ)) * (M : ℝ) = -c * (M : ℝ):=rfl
        linarith
      _ = ρ * (M : ℝ):=by
        dsimp [ρ,lam]
        field_simp
        ring
  let C₀ : ℝ:=Real.exp (lam * (a : ℝ)) / (1 - ρ)
  let T : ℕ:=Nat.ceil (C₀ / δ) + 1
  have tB : 0 < T:=Nat.succ_pos _
  have hC₀_le : C₀ ≤ δ * (T : ℝ):=by
    have hceil : C₀ / δ ≤ (Nat.ceil (C₀ / δ) : ℝ):=Nat.le_ceil _
    have hT_ge : C₀ / δ ≤ (T : ℝ):=by
      have : (Nat.ceil (C₀ / δ) : ℝ) ≤ (T : ℝ):=by exact_mod_cast Nat.le_succ _
      exact hceil.trans this
    linarith [(div_le_iff₀ hδ).mp hT_ge]
  let m : ℕ:=T * M ^ T
  have tn : 0 < m:=Nat.mul_pos tB (pow_pos hM T)
  let gM:=Fin T × (Fin T->Fin M)
  have qw : Fintype.card gM = m:=by
    simp [gM,m,Fintype.card_prod,Fintype.card_fin]
  let sw : gM ≃ Fin m:=(Fintype.equivFin gM).trans (finCongr qw)
  let nV : gM->Mx (Fin d) (Fin d) ℤ:=fun ⟨t,f⟩=>
    ((p : ℤ) ^ (s * (T - t.val))) • fA A t.val (fun j=>f ⟨j.val,by omega⟩)
  let B : Fin m->Mx (Fin d) (Fin d) ℤ:=fun i=>nV (sw.symm i)
  refine ⟨p ^ (s * T),m,B,pow_pos hp.pos _,tn,?_,?_,?_⟩
  · intro r hr hd
    have hrp : r ∣ p:=hr.dvd_of_dvd_pow hd
    have hreq : r = p:=(Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
    rw [hreq]
    exact dvd_pow_self p (by omega)
  · intro i
    rcases htf : sw.symm i with ⟨t,f⟩
    change ag (p ^ (s * T)) (nV (sw.symm i))
    rw [htf]
    dsimp only [nV]
    have h1:=(fQ hA t.val (fun j=>f ⟨j.val,by omega⟩)).smul (p ^ (s * (T - t.val)))
    have or : p ^ (s * (T - t.val)) * p ^ (s * t.val) = p ^ (s * T):=by
      rw [← pow_add,← mul_add]; congr 2; omega
    rw [or] at h1
    simpa only [Nat.cast_pow] using h1
  · intro w hw
    have rv : ∀ q : gM,
        (ay (((p ^ (s * T) : ℕ) : ℤ) ^ 2) ((nV q)ᵀ *ᵥ w) /\
         ¬ ay (((p ^ a : ℕ) : ℤ) * ((p ^ (s * T) : ℕ) : ℤ) ^ 2) ((nV q)ᵀ *ᵥ w)) ↔
        (((s * T : ℕ) : ℤ) ≤
          (vecVal p (af A w q.1.val (fun j=>q.2 ⟨j.val,by omega⟩)) : ℤ) - (s : ℤ) * (q.1.val : ℤ) /\
         (vecVal p (af A w q.1.val (fun j=>q.2 ⟨j.val,by omega⟩)) : ℤ) - (s : ℤ) * (q.1.val : ℤ) <
          ((s * T : ℕ) : ℤ) + (a : ℤ)):=by
      rintro ⟨t,f⟩
      dsimp only [nV]
      have hvec : (((p : ℤ) ^ (s * (T - t.val))) • fA A t.val (fun j=>f ⟨j.val,by omega⟩))ᵀ *ᵥ w =
          ((p : ℤ) ^ (s * (T - t.val))) • af A w t.val (fun j=>f ⟨j.val,by omega⟩):=by
        rw [Matrix.transpose_smul,Matrix.smul_mulVec]; rfl
      rw [hvec]
      have pa : af A w t.val (fun j=>f ⟨j.val,by omega⟩) ≠ 0:=
        (fQ hA t.val _).transpose_mulVec_ne_zero (pow_pos hp.pos _) hw
      have qo : ((p : ℤ) ^ (s * (T - t.val))) ≠ 0:=
        pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero)
      have oW : ((p : ℤ) ^ (s * (T - t.val))) • af A w t.val (fun j=>f ⟨j.val,by omega⟩) ≠ 0:=by
        intro hz
        apply pa
        funext j
        have hj:=congrFun hz j
        simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hj
        exact (mul_eq_zero.mp hj).resolve_left qo
      have hp2 : (((p ^ a : ℕ) : ℤ) * ((p ^ (s * T) : ℕ) : ℤ) ^ 2) = (p : ℤ) ^ (2 * (s * T) + a):=by
        push_cast; rw [← pow_mul,← pow_add]; congr 1; ring
      have hp1 : (((p ^ (s * T) : ℕ) : ℤ) ^ 2) = (p : ℤ) ^ (2 * (s * T)):=by
        push_cast; rw [← pow_mul,mul_comm]
      rw [hp2,hp1,aE hp oW,aE hp oW,
        em hp pa]
      have tY : t.val ≤ T:=t.isLt.le
      have hsub_nat : s * (T - t.val) + s * t.val = s * T:=by
        rw [← mul_add,Nat.sub_add_cancel tY]
      push_cast
      omega
    have bv : ((univ.filter fun i : Fin m=>
          ay (((p ^ (s * T) : ℕ) : ℤ) ^ 2) ((B i)ᵀ *ᵥ w) /\
          ¬ ay (((p ^ a : ℕ) : ℤ) * ((p ^ (s * T) : ℕ) : ℤ) ^ 2) ((B i)ᵀ *ᵥ w)).card : ℝ) =
        hitSum (p:=p) (s:=s) (a:=a) A T w ((s * T : ℕ) : ℤ):=by
      rw [← Finset.sum_boole]
      unfold hitSum
      rw [Finset.sum_comm]
      have h1:=Fintype.sum_equiv sw
        (fun q : gM=>
          if ((s * T : ℕ) : ℤ) ≤
               (vecVal p (af A w q.1.val (fun j=>q.2 ⟨j.val,by omega⟩)) : ℤ) - (s : ℤ) * (q.1.val : ℤ) /\
             (vecVal p (af A w q.1.val (fun j=>q.2 ⟨j.val,by omega⟩)) : ℤ) - (s : ℤ) * (q.1.val : ℤ) <
               ((s * T : ℕ) : ℤ) + (a : ℤ)
          then (1 : ℝ) else 0)
        (fun i : Fin m=>
          if ay (((p ^ (s * T) : ℕ) : ℤ) ^ 2) ((B i)ᵀ *ᵥ w) /\
             ¬ ay (((p ^ a : ℕ) : ℤ) * ((p ^ (s * T) : ℕ) : ℤ) ^ 2) ((B i)ᵀ *ᵥ w)
          then (1 : ℝ) else 0)
        (fun q=>by simp only [B,Equiv.symm_apply_apply,rv q])
      rw [← h1,Fintype.sum_prod_type]
    rw [bv]
    have hhit:=op (p:=p) (s:=s) (a:=a) hp hA kS hρ0 hρ1 oV T w hw ((s * T : ℕ) : ℤ)
    calc
      hitSum (p:=p) (s:=s) (a:=a) A T w ((s * T : ℕ) : ℤ)
          ≤ C₀ * (M : ℝ) ^ T:=hhit
      _ ≤ (δ * (T : ℝ)) * (M : ℝ) ^ T:=mul_le_mul_of_nonneg_right hC₀_le (by positivity)
      _ = δ * (m : ℝ):=by dsimp [m]; push_cast; ring
end Erdos704Filter
theorem bd : OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H3_R1.H1:=by
  intro d hd
  dsimp only
  intro q hq δ hδ
  obtain ⟨L,m,B,hF⟩:=
    Erdos704Filter.algFilter_of_primePower
      (fun p a hp ha δ' hδ'=>Erdos704Filter.algFilter_primePower hd hp ha hδ')
      q hq δ hδ
  obtain ⟨γ,hγ,hfilt⟩:=Erdos704Filter.filter_of_alg hq hδ hF
  refine ⟨L,m,B,γ,hF.1,hF.2.1,hγ,fun i=>(hF.2.2.2.1 i).sim,hfilt⟩
end OMACombCase1
namespace OMACombCase2
section
section
open MeasureTheory Finset Polynomial
open scoped InnerProductSpace
namespace Davies704ShellR2.SphereMoment
theorem nK (k : ℕ) :
    ((2*(k+1)).choose 2 : ℝ) = (k+1:ℝ)*(2*k+1):=by
  have h : (2*(k+1)).choose 2 = (k+1)*(2*k+1):=by
    rw [Nat.choose_two_right,show 2*(k+1)-1=2*k+1 by omega]
    have h' : 2*(k+1)*(2*k+1) = (k+1)*(2*k+1)*2:=by ring
    rw [h',Nat.mul_div_cancel]
    decide
  exact_mod_cast h
theorem oh {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (a b : Ω->ℝ) (k : ℕ)
    (hi : ∀ u v : ℕ,Integrable (fun x ↦ b x^u*a x^v) μ)
    (rad : ∀ t : ℝ,(∫ x,(a x+t*b x)^(2*(k+1)) ∂μ) =
      (1+t^2)^(k+1) * ∫ x,a x^(2*(k+1)) ∂μ) :
    (2*k+1:ℝ) * (∫ x,a x^(2*k)*b x^2 ∂μ) = ∫ x,a x^(2*(k+1)) ∂μ:=by
  let m:=2*(k+1)
  let A:=∫ x,a x^m ∂μ
  let I (i : ℕ):=∫ x,b x^i*a x^(m-i) ∂μ
  let P : ℝ[X]:=∑ i ∈ range (m+1),C ((m.choose i:ℝ)*I i)*X^i
  let Q : ℝ[X]:=∑ i ∈ range (k+2),C (((k+1).choose i:ℝ)*A)*X^(2*i)
  have rk (t : ℝ) : P.eval t = ∫ x,(a x+t*b x)^m ∂μ:=by
    have tt : (fun x ↦ (a x+t*b x)^m) = fun x ↦ ∑ i ∈ range (m+1),
          (((m.choose i:ℝ)*t^i)*(b x^i*a x^(m-i))):=by
      funext x
      rw [add_comm (a x),add_pow]
      apply sum_congr rfl
      intro i _
      rw [mul_pow]
      ring
    rw [tt,integral_finsetSum _ (fun i _ ↦ (hi i _).const_mul _)]
    simp only [P,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,integral_const_mul]
    apply sum_congr rfl
    intro i _
    dsimp [I]
    ring
  have hq (t : ℝ) : Q.eval t = (1+t^2)^(k+1)*A:=by
    rw [add_comm 1,add_pow,sum_mul]
    simp only [Q,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one]
    apply sum_congr rfl
    intro i _
    rw [pow_mul]
    ring
  have he : P = Q:=Polynomial.funext fun t ↦ (rk t).trans ((rad t).trans (hq t).symm)
  have hc:=congrArg (fun p : ℝ[X] ↦ p.coeff 2) he
  simp only [P,Q,finsetSum_coeff,coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero] at hc
  have hp2 : (∑ i ∈ range (m+1),if 2=i then (m.choose i:ℝ)*I i else 0) =
      (m.choose 2:ℝ)*I 2:=by simp [m]
  have hq2 : (∑ i ∈ range (k+2),if 2=2*i then ((k+1).choose i:ℝ)*A else 0) =
      (k+1:ℝ)*A:=by
    simp only [show ∀ i : ℕ,(2=2*i) ↔ i=1 by intro i; omega]
    simp
  rw [hp2,hq2] at hc
  dsimp [m,I,A] at hc ⊢
  rw [nK,show 2*(k+1)-2 = 2*k by omega] at hc
  rw [show (fun x ↦ b x^2*a x^(2*k)) = fun x ↦ a x^(2*k)*b x^2 by funext x; ring] at hc
  nlinarith [show 0 < (k:ℝ)+1 by positivity]
theorem fG {d : ℕ} (j : Fin d)
    (μ : Measure (ES ℝ (Fin d))) [IsFiniteMeasure μ]
    (hsphere : ∀ᵐ x ∂μ,‖x‖ = 1)
    (hinv : ∀ e : ES ℝ (Fin d) ≃ₗᵢ[ℝ] ES ℝ (Fin d),
      MeasurePreserving e μ μ) (k : ℕ) :
    ((d:ℝ)+2*k) * (∫ x,(x j)^(2*(k+1)) ∂μ) =
      (2*k+1:ℝ) * ∫ x,(x j)^(2*k) ∂μ:=by
  let M:=∫ x,(x j)^(2*(k+1)) ∂μ
  let L (i : Fin d):=∫ x,(x j)^(2*k)*(x i)^2 ∂μ
  have mE {x : (ES ℝ (Fin d))} (hx : ‖x‖=1) (i : Fin d) : |x i| ≤ 1:=by
    simpa [Real.norm_eq_abs,hx] using PiLp.norm_apply_le x i
  have fB (i i' : Fin d) (u v : ℕ) :
      Integrable (fun x : (ES ℝ (Fin d)) ↦ (x i)^u*(x i')^v) μ:=by
    apply (integrable_const (μ:=μ) (1:ℝ)).mono' (by fun_prop)
    filter_upwards [hsphere] with x hx
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_pow]
    exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) (mE hx _))
      (by positivity) (pow_le_one₀ (abs_nonneg _) (mE hx _))
  have hL (i : Fin d) (hij : i ≠ j) : (2*k+1:ℝ)*L i = M:=by
    apply oh μ (fun x : (ES ℝ (Fin d)) ↦ x j) (fun x : (ES ℝ (Fin d)) ↦ x i) k (fB i j)
    intro t
    let v : (ES ℝ (Fin d)):=EuclideanSpace.single j 1 + t • EuclideanSpace.single i 1
    let w : (ES ℝ (Fin d)):=‖v‖ • EuclideanSpace.single j 1
    have he : ‖v‖ = ‖w‖:=by simp [w,norm_smul,EuclideanSpace.single,PiLp.norm_single]
    let g:=(ℝ ∙ (v-w))ᗮ.reflection
    have hg : g v = w:=Submodule.reflection_sub he
    have hv (x : (ES ℝ (Fin d))) : inner ℝ v x = x j+t*x i:=by
      simp [v,inner_add_left,real_inner_smul_left,EuclideanSpace.inner_single_left]
    have hw (x : (ES ℝ (Fin d))) : inner ℝ w x = ‖v‖*x j:=by
      simp [w,real_inner_smul_left,EuclideanSpace.inner_single_left]
    have ed : ‖v‖^2 = 1+t^2:=by
      rw [← real_inner_self_eq_norm_sq,hv]
      simp [v,EuclideanSpace.single,PiLp.add_apply,PiLp.smul_apply,hij,hij.symm]
      ring
    have rf:=(hinv g).integral_comp g.toHomeomorph.measurableEmbedding
      (fun x : (ES ℝ (Fin d)) ↦ (inner ℝ w x)^(2*(k+1)))
    simp only [← hg,g.inner_map_map] at rf
    calc (∫ x,(x j+t*x i)^(2*(k+1)) ∂μ) =
          ∫ x,(inner ℝ v x)^(2*(k+1)) ∂μ:=by simp_rw [hv]
         _ = ∫ x,(inner ℝ w x)^(2*(k+1)) ∂μ:=by simpa only [hg] using rf
         _ = (1+t^2)^(k+1) * ∫ x,(x j)^(2*(k+1)) ∂μ:=by
           simp_rw [hw,mul_pow]
           rw [integral_const_mul,pow_mul ‖v‖,ed]
  have ub : L j = M:=by
    dsimp [L,M]
    simp_rw [← pow_add,show 2*k+2=2*(k+1) by omega]
  have ec : ∑ i,L i = ∫ x,(x j)^(2*k) ∂μ:=by
    dsimp [L]
    rw [← integral_finsetSum _ (fun i _ ↦ fB j i (2*k) 2)]
    apply integral_congr_ae
    filter_upwards [hsphere] with x hx
    rw [← mul_sum,← EuclideanSpace.real_norm_sq_eq,hx]
    ring
  have ec' : (∑ i ∈ (univ.erase j),(2*k+1:ℝ)*L i) = (d-1:ℕ)*M:=by
    calc _ = ∑ _i ∈ (univ.erase j),M:=by
            apply sum_congr rfl
            exact fun i hi ↦ hL i (mem_erase.mp hi).1
         _ = _:=by simp
  have heq:=sum_erase_add univ (fun i ↦ (2*k+1:ℝ)*L i) (mem_univ j)
  rw [ec',ub,← mul_sum,ec] at heq
  have hd : 1 ≤ d:=by have:=j.isLt; omega
  rw [Nat.cast_sub hd,Nat.cast_one] at heq
  change ((d:ℝ)+2*k)*M = _
  linarith
theorem eI {d : ℕ} (j : Fin d)
    (μ : Measure (ES ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hsphere : ∀ᵐ x ∂μ,‖x‖ = 1)
    (hinv : ∀ e : ES ℝ (Fin d) ≃ₗᵢ[ℝ] ES ℝ (Fin d),
      MeasurePreserving e μ μ) (W : ℕ->ℝ)
    (hW : ∀ k : ℕ,((d:ℝ)+2*k) * W (k+1) = (2*k+1:ℝ)*W k) (k : ℕ) :
    (∫ x,(x j)^(2*k) ∂μ)*W 0 = W k:=by
  induction k with
  | zero=>simp
  | succ k ih=>
    have h:=fG j μ hsphere hinv k
    have hdn : 0 < d:=by have:=j.isLt; omega
    have hd : (d:ℝ)+2*k ≠ 0:=by positivity
    apply mul_left_cancel₀ hd
    calc ((d:ℝ)+2*k) * ((∫ x,(x j)^(2*(k+1)) ∂μ)*W 0) =
          (2*k+1) * ((∫ x,(x j)^(2*k) ∂μ)*W 0):=by
            rw [← mul_assoc,h,mul_assoc]
         _ = ((d:ℝ)+2*k)*W (k+1):=by rw [ih,hW]
end Davies704ShellR2.SphereMoment
open MeasureTheory Set Finset Filter
open scoped InnerProductSpace
namespace Davies704ShellR2.SphereMoment
theorem iL {d : ℕ} (j : Fin d)
    (μ : Measure (ES ℝ (Fin d))) [IsFiniteMeasure μ]
    (hsphere : ∀ᵐ x ∂μ,‖x‖=1) (t : ℝ) :
    HasSum (fun n : ℕ ↦ ((-1:ℝ)^n*t^(2*n)/(2*n).factorial) * ∫ x,(x j)^(2*n) ∂μ)
      (∫ x,Real.cos (t*x j) ∂μ):=by
  let F (n : ℕ) (x : ES ℝ (Fin d)):=(-1:ℝ)^n*(t*x j)^(2*n)/(2*n).factorial
  let B (n : ℕ):=|t|^(2*n)/(2*n).factorial
  have hB : HasSum B (Real.cosh |t|):=Real.hasSum_cosh |t|
  have ec : HasSum (fun n ↦ ∫ x,F n x ∂μ) (∫ x,Real.cos (t*x j) ∂μ):=by
    apply MeasureTheory.hasSum_integral_of_dominated_convergence (fun n _ ↦ B n)
    · intro n
      dsimp [F]
      fun_prop
    · intro n
      filter_upwards [hsphere] with x hx
      have kj : |x j| ≤ 1:=by simpa [Real.norm_eq_abs,hx] using PiLp.norm_apply_le x j
      simp only [F,B,Real.norm_eq_abs,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
        abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)]
      gcongr
      exact mul_le_of_le_one_right (abs_nonneg _) kj
    · exact Eventually.of_forall (fun _ ↦ hB.summable)
    · simp only [hB.tsum_eq]
      exact integrable_const _
    · exact Eventually.of_forall (fun x ↦ Real.hasSum_cos (t*x j))
  convert ec using 1
  funext n
  dsimp only [F]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [mul_pow]
  ring
set_option maxHeartbeats 1500000 in
theorem gF {d : ℕ} (j : Fin d) (hd : 3 ≤ d)
    (μ : Measure (ES ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hsphere : ∀ᵐ x ∂μ,‖x‖=1)
    (hinv : ∀ e : ES ℝ (Fin d) ≃ₗᵢ[ℝ] ES ℝ (Fin d),
      MeasurePreserving e μ μ) (t : ℝ) :
    (∫ x,Real.cos (t*x j) ∂μ) =
      (∫ u in (-1:ℝ)..1,Real.cos (t*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
      (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2)):=by
  let ew (a : ℝ) (n : ℕ) : ℝ:=
    ∫ u in (-1:ℝ)..1,u^(2*n) * (1-u^2)^a
  have kJ (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
      (2*n+2*a+3) * ew a (n+1) = (2*n+1) * ew a n:=by
    let w (u : ℝ):=(1-u^2)^a
    have wc : Continuous w:=
      (Real.continuous_rpow_const ha).comp (by fun_prop : Continuous (fun u : ℝ=>1-u^2))
    let f (u : ℝ):=u^(2*n+1)*(1-u^2)^(a+1)
    let df (u : ℝ):=(2*(n:ℝ)+1)*(u^(2*n)*w u) -
      (2*(n:ℝ)+2*a+3)*(u^(2*(n+1))*w u)
    have fc : Continuous f:=by
      exact (continuous_id.pow _).mul ((Real.continuous_rpow_const (by linarith : 0 ≤ a+1)).comp
        (by fun_prop : Continuous (fun u : ℝ=>1-u^2)))
    have deriv (u : ℝ) (hu : u ∈ Ioo (-1:ℝ) 1) : HasDerivAt f (df u) u:=by
      have hu' : 0 < 1-u^2:=by nlinarith [hu.1,hu.2,mul_pos (sub_pos.mpr hu.2) (show 0 < u+1 by linarith [hu.1])]
      have ry:=(hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_pow 2 u)
      have sa:=(Real.hasDerivAt_rpow_const (Or.inl hu'.ne') (p:=a+1)).comp u ry
      convert (hasDerivAt_pow (2*n+1) u).mul sa using 1
      all_goals try rfl
      simp only [df,w,Function.comp_apply,Pi.sub_apply]
      rw [show a+1-1=a by ring,Real.rpow_add_one hu'.ne']
      simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
        pow_add,pow_one,Nat.reduceSub,zero_sub,Nat.mul_add,Nat.mul_one]
      ring
    have dc : Continuous df:=by dsimp [df]; fun_prop
    have h:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1:ℝ) ≤ 1)
      fc.continuousOn deriv (dc.intervalIntegrable _ _)
    have zero : f 1 - f (-1) = 0:=by
      have hp : a+1 ≠ 0:=by linarith
      simp [f,Real.zero_rpow hp]
    rw [zero] at h
    dsimp only [df] at h
    rw [intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at h
    · exact (sub_eq_zero.mp h).symm
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  have nD (a : ℝ) (ha : 0 ≤ a) : 0 < ew a 0:=by
    simp only [ew,mul_zero,pow_zero,one_mul]
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · exact ((Real.continuous_rpow_const ha).comp
        (by fun_prop : Continuous (fun u : ℝ=>1-u^2))).intervalIntegrable _ _
    · intro u hu
      apply Real.rpow_pos_of_pos
      nlinarith [mul_pos (sub_pos.mpr hu.2) (show 0 < u+1 by linarith [hu.1])]
    · norm_num
  have ng (a x : ℝ) (ha : 0 ≤ a) :
      HasSum (fun n : ℕ=>((-1:ℝ)^n*x^(2*n)/(2*n).factorial)*ew a n)
        (∫ u in (-1:ℝ)..1,Real.cos (x*u)*(1-u^2)^a):=by
    let w (u : ℝ):=(1-u^2)^a
    have wc : Continuous w:=(Real.continuous_rpow_const ha).comp
      (by fun_prop : Continuous (fun u : ℝ=>1-u^2))
    let F (n : ℕ) (u : ℝ):=((-1:ℝ)^n*(x*u)^(2*n)/(2*n).factorial)*w u
    let b (n : ℕ) (u : ℝ):=(|x|^(2*n)/(2*n).factorial)*w u
    have hb (u : ℝ) : HasSum (fun n=>b n u) (Real.cosh |x| * w u):=
      (Real.hasSum_cosh |x|).mul_right _
    have ec : HasSum (fun n=>∫ u in (-1:ℝ)..1,F n u)
        (∫ u in (-1:ℝ)..1,Real.cos (x*u)*w u):=by
      apply intervalIntegral.hasSum_integral_of_dominated_convergence b
      · intro n
        exact (by dsimp [F]; fun_prop : Continuous (F n)).aestronglyMeasurable
      · intro n
        filter_upwards [] with u hu
        rw [Set.uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hu
        have hu' : |u| ≤ 1:=abs_le.mpr ⟨hu.1.le,hu.2⟩
        have ry : 0 ≤ 1-u^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0 ≤ u+1 by linarith [hu.1])]
        have hw : 0 ≤ w u:=Real.rpow_nonneg ry _
        simp only [F,b,Real.norm_eq_abs,abs_mul,abs_div,abs_pow,abs_neg,abs_one,one_pow,one_mul,
          abs_of_nonneg hw,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (2*n).factorial)]
        gcongr
        exact mul_le_of_le_one_right (abs_nonneg _) hu'
      · exact Filter.Eventually.of_forall (fun u _=>(hb u).summable)
      · convert (wc.intervalIntegrable (μ:=volume) (-1:ℝ) 1).const_mul (Real.cosh |x|) using 1
        exact funext (fun u=>(hb u).tsum_eq)
      · exact Filter.Eventually.of_forall (fun u _=>(Real.hasSum_cos (x*u)).mul_right (w u))
    convert ec using 1
    funext n
    dsimp only [F,ew]
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext u
    dsimp [w]
    rw [mul_pow]
    ring
  let a:=((d:ℝ)-3)/2
  have hd' : 3 ≤ (d:ℝ):=by exact_mod_cast hd
  have ha : 0 ≤ a:=by dsimp [a]; linarith
  have hw:=(ng a t ha).div_const (ew a 0)
  have hc:=iL j μ hsphere t
  have hm (k : ℕ) : (∫ x,(x j)^(2*k) ∂μ) = ew a k / ew a 0:=by
    apply (eq_div_iff (nD a ha).ne').mpr
    apply eI j μ hsphere hinv
    intro n
    rw [show (d:ℝ)+2*(n:ℝ) = 2*n+2*a+3 by dsimp [a]; ring]
    exact kJ a ha n
  have hx : HasSum (fun n : ℕ ↦ ((-1:ℝ)^n*t^(2*n)/(2*n).factorial * ew a n) / ew a 0)
      (∫ x,Real.cos (t*x j) ∂μ):=by
    convert hc using 1
    funext n
    rw [hm,mul_div_assoc]
  simpa [ew,a] using hx.unique hw
theorem sphere_cosine_projection {d : ℕ} (j : Fin d) (hd : 3 ≤ d)
    (μ : Measure (ES ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hsphere : ∀ᵐ x ∂μ,‖x‖=1)
    (hinv : ∀ e : ES ℝ (Fin d) ≃ₗᵢ[ℝ] ES ℝ (Fin d),
      MeasurePreserving e μ μ) (t : ℝ) (v : ES ℝ (Fin d)) :
    (∫ x,Real.cos (t*inner ℝ v x) ∂μ) =
      (∫ u in (-1:ℝ)..1,Real.cos ((t*‖v‖)*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
      (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2)):=by
  let w : ES ℝ (Fin d):=‖v‖ • EuclideanSpace.single j 1
  have he : ‖v‖ = ‖w‖:=by simp [w,norm_smul,EuclideanSpace.single,PiLp.norm_single]
  let g:=(ℝ ∙ (v-w))ᗮ.reflection
  have hg : g v = w:=Submodule.reflection_sub he
  have rf:=(hinv g).integral_comp g.toHomeomorph.measurableEmbedding
    (fun x ↦ Real.cos (t*inner ℝ w x))
  simp only [← hg,g.inner_map_map] at rf
  calc (∫ x,Real.cos (t*inner ℝ v x) ∂μ) = ∫ x,Real.cos (t*inner ℝ w x) ∂μ:=by
         simpa only [hg] using rf
       _ = ∫ x,Real.cos ((t*‖v‖)*x j) ∂μ:=by
         simp [w,real_inner_smul_left,EuclideanSpace.inner_single_left,mul_assoc]
       _ = _:=gF j hd μ hsphere hinv _
end Davies704ShellR2.SphereMoment
end
section
open Matrix Set Filter Topology Submodule EuclideanSpace WithLp
open scoped InnerProductSpace
namespace Davies704ShellR2.Radial
theorem fp (d : ℕ) :
    Dense {M : Matrix.unitaryGroup (Fin d) ℝ | ∀ i j,∃ q : ℚ,M.val i j = (q:ℝ)}:=by
  classical
  let aC (d : ℕ) : ((ES ℝ (Fin d)) ≃ₗᵢ[ℝ] (ES ℝ (Fin d))) ≃* (Matrix.unitaryGroup (Fin d) ℝ):=
    let h:=(Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=Fin d)).symm
    let s : ((ES ℝ (Fin d)) →L[ℝ] (ES ℝ (Fin d))) ≃⋆* Mx (Fin d) (Fin d) ℝ:=
      { h.toAlgEquiv.toRingEquiv.toMulEquiv with map_star':=fun x=>h.map_star' x }
    Unitary.linearIsometryEquiv.symm.trans (Unitary.mapEquiv s).toMulEquiv
  have aM (d : ℕ) (e : (ES ℝ (Fin d)) ≃ₗᵢ[ℝ] (ES ℝ (Fin d))) (x : (ES ℝ (Fin d))) :
      Matrix.toEuclideanCLM (𝕜:=ℝ) ((aC d e).val) x = e x:=by
    let h:=Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=Fin d)
    change h (h.symm _) x = _
    rw [StarAlgEquiv.apply_symm_apply]
    rfl
  have gk (d : ℕ) (v : (ES ℝ (Fin d))) (i j : Fin d) :
      ((aC d ((ℝ ∙ v)ᗮ.reflection)).val i j) =
        (if i=j then 1 else 0) - 2*v i*v j/(∑ k,(v k)^2):=by
    let g:=(ℝ ∙ v)ᗮ.reflection
    have q:=congrArg (fun y : (ES ℝ (Fin d))=>y i) (aM d g (EuclideanSpace.single j 1))
    rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply] at q
    simp only [Matrix.ofLp_toEuclideanCLM,EuclideanSpace.single,PiLp.ofLp_single,Matrix.mulVec_single,
      MulOpposite.op_one,one_smul,Matrix.col_apply,PiLp.neg_apply,PiLp.sub_apply,
      PiLp.single_apply,EuclideanSpace.inner_single_right,one_mul,
      RCLike.ofReal_real_eq_id,id_eq,starRingEnd_apply,star_trivial,EuclideanSpace.real_norm_sq_eq,
      two_nsmul,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at q
    change _ = _ at q
    rw [q]
    ring
  let me (d : ℕ) : Submonoid ((Matrix.unitaryGroup (Fin d) ℝ)):={
    carrier:={M | ∀ i j,∃ q : ℚ,M.val i j = (q:ℝ)}
    one_mem':=by
      intro i j
      use if i=j then 1 else 0
      by_cases h : i=j <;> simp [h]
    mul_mem':=by
      intro a b ha hb i j
      choose r hr using ha
      choose s hs using hb
      refine ⟨∑ k,r i k * s k j,?_⟩
      change (∑ k,a.val i k * b.val k j) = _
      simp [hr,hs]
  }
  let R:=me d
  let I:=aC d
  have refl (v : (ES ℝ (Fin d))) : I ((ℝ ∙ v)ᗮ.reflection) ∈ R.topologicalClosure:=by
    by_cases hv : v = 0
    · subst v
      have he : ((ℝ ∙ (0 : (ES ℝ (Fin d))))ᗮ.reflection) = 1:=by
        simp only [span_zero_singleton,bot_orthogonal_eq_top]
        exact LinearIsometryEquiv.ext fun y=>Submodule.reflection_mem_subspace_eq_self (by simp)
      rw [he,map_one]
      exact R.topologicalClosure.one_mem
    choose q hq using fun i : Fin d=>Real.exists_seq_rat_strictMono_tendsto (v i)
    let V (n : ℕ) : (ES ℝ (Fin d)):=toLp 2 fun i=>(q i n : ℝ)
    let M (n : ℕ):=I ((ℝ ∙ V n)ᗮ.reflection)
    have kj (i : Fin d) : Tendsto (fun n=>(q i n : ℝ)) atTop (𝓝 (v i)):=(hq i).2.2
    have tv : (∑ i,(v i)^2) ≠ 0:=by
      rw [← EuclideanSpace.real_norm_sq_eq]
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr hv)
    have ts : Tendsto M atTop (𝓝 (I ((ℝ ∙ v)ᗮ.reflection))):=by
      apply tendsto_subtype_rng.mpr
      apply tendsto_pi_nhds.mpr
      intro i
      apply tendsto_pi_nhds.mpr
      intro j
      simp only [M,I,gk,V]
      exact tendsto_const_nhds.sub
        (((tendsto_const_nhds.mul (kj i)).mul (kj j)).div
          (tendsto_finsetSum _ fun k _=>(kj k).pow 2) tv)
    apply mem_closure_of_tendsto ts (Eventually.of_forall ?_)
    intro n i j
    refine ⟨(if i=j then 1 else 0) - 2*q i n*q j n/(∑ k,(q k n)^2),?_⟩
    simp only [M,I,gk,V]
    push_cast
    split_ifs <;> norm_num
  intro A
  obtain ⟨u,rfl⟩:=I.surjective A
  obtain ⟨L,_,rfl⟩:=u.reflections_generate_dim
  change I _ ∈ R.topologicalClosure
  rw [map_list_prod]
  apply R.topologicalClosure.list_prod_mem
  intro x hx
  obtain ⟨_,hy,rfl⟩:=List.mem_map.mp hx
  obtain ⟨v,_,rfl⟩:=List.mem_map.mp hy
  exact refl v
theorem bR (d : ℕ) : CompactSpace (Matrix.unitaryGroup (Fin d) ℝ):=by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).matrix.of_isClosed_subset
  · exact isClosed_unitary
  · intro M hM i j
    exact abs_le.mp (by simpa [Real.norm_eq_abs] using entry_norm_bound_of_unitary hM i j)
end Davies704ShellR2.Radial
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace Davies704ShellR2.Cubature
theorem ji {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure X) [IsProbabilityMeasure μ]
    (D : Set X) (hD : Dense D) (f : C(X,E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ,0 < n /\ ∃ u : Fin n->X,(∀ i,u i ∈ D) /\
      ‖(n:ℝ)⁻¹ • (∑ i,f (u i)) - ∫ x,f x ∂μ‖ < ε:=by
  classical
  let sY:=fun _ : ℕ=>μ
  let P:=Measure.infinitePi sY
  let F (i : ℕ) (ω : ℕ->X):=f (ω i)
  have hf : Integrable f μ:=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have pre (i : ℕ) : MeasurePreserving (Function.eval i) P μ:=
    measurePreserving_eval_infinitePi sY i
  have hi : iIndepFun F P:=
    iIndepFun_infinitePi (P:=sY) (X:=fun _=>(f : X->E)) (fun _=>f.continuous.measurable)
  have hL:=strong_law_ae F ((pre 0).integrable_comp hf.1 |>.2 hf)
    (fun _ _ hij=>hi.indepFun hij)
    (fun i=>((pre i).hasLaw.identDistrib (pre 0).hasLaw).comp f.continuous.measurable)
  have hmean : ∫ w,F 0 w ∂P = ∫ x,f x ∂μ:=by
    have q:=integral_map ((pre 0).measurable.aemeasurable)
      (f:=(f : X->E)) (by rw [(pre 0).map_eq]; exact hf.1)
    simpa [(pre 0).map_eq,F,Function.eval] using q.symm
  rw [hmean] at hL
  obtain ⟨ω,hω⟩:=hL.exists
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp hω ε hε
  let n:=N + 1
  let avg (v : Fin n->X) : E:=(n:ℝ)⁻¹ • ∑ i,f (v i)
  have ss : Continuous avg:=by
    dsimp [avg]
    fun_prop
  let U:=avg ⁻¹' Metric.ball (∫ x,f x ∂μ) ε
  have hopen : IsOpen U:=ss.isOpen_preimage _ Metric.isOpen_ball
  have hne : U.Nonempty:=by
    refine ⟨fun i=>ω i,?_⟩
    change dist ((n:ℝ)⁻¹ • ∑ i : Fin n,f (ω (i:ℕ))) (∫ x,f x ∂μ) < ε
    rw [Fin.sum_univ_eq_sum_range (fun i=>f (ω i))]
    exact hN n (Nat.le_succ _)
  have hd : Dense ((Set.univ : Set (Fin n)).pi (fun _=>D)):=dense_pi _ fun _ _=>hD
  obtain ⟨v,hv,hvU⟩:=hd.exists_mem_open hopen hne
  exact ⟨n,Nat.succ_pos _,v,fun i=>hv i (Set.mem_univ _),
    by simpa [U,avg,Metric.mem_ball,dist_eq_norm] using hvU⟩
theorem dense_uniform_average {X T : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace T] [CompactSpace T]
    (μ : Measure X) [IsProbabilityMeasure μ] (D : Set X) (hD : Dense D)
    (K : C(X × T,ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ,0 < n /\ ∃ u : Fin n->X,(∀ i,u i ∈ D) /\
      ∀ t,|(n:ℝ)⁻¹ * (∑ i,K (u i,t)) - ∫ x,K (x,t) ∂μ| < ε:=by
  let : MeasurableSpace C(T,ℝ):=borel _
  let : BorelSpace C(T,ℝ):=⟨rfl⟩
  have hf : Integrable K.curry μ:=
    K.curry.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨n,hn,u,hu,he⟩:=ji μ D hD K.curry hε
  refine ⟨n,hn,u,hu,fun t=>?_⟩
  have ht:=(ContinuousMap.norm_coe_le_norm
    ((n:ℝ)⁻¹ • (∑ i,K.curry (u i)) - ∫ x,K.curry x ∂μ) t).trans_lt he
  simpa only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.sum_apply,
    ContinuousMap.integral_apply hf,ContinuousMap.curry_apply,smul_eq_mul,Real.norm_eq_abs] using ht
end Davies704ShellR2.Cubature
open MeasureTheory TopologicalSpace
namespace Davies704ShellR2.Radial
theorem haar_rational_cubature (d : ℕ) [MeasurableSpace (Matrix.unitaryGroup (Fin d) ℝ)]
    [BorelSpace (Matrix.unitaryGroup (Fin d) ℝ)] {T : Type*} [TopologicalSpace T] [CompactSpace T] :
    ∃ μ : Measure (Matrix.unitaryGroup (Fin d) ℝ),μ.IsHaarMeasure /\ IsProbabilityMeasure μ /\
      ∀ K : C(Matrix.unitaryGroup (Fin d) ℝ × T,ℝ),∀ ε : ℝ,0 < ε->
        ∃ n : ℕ,0 < n /\ ∃ R : Fin n->Matrix.unitaryGroup (Fin d) ℝ,
          (∀ a i j,∃ q : ℚ,(R a).val i j = (q:ℝ)) /\
          ∀ t,|(n:ℝ)⁻¹ * (∑ a,K (R a,t)) - ∫ x,K (x,t) ∂μ| < ε:=by
  let : CompactSpace (Matrix.unitaryGroup (Fin d) ℝ):=bR d
  let μ : Measure (Matrix.unitaryGroup (Fin d) ℝ):=Measure.haarMeasure ⊤
  let : IsProbabilityMeasure μ:=⟨Measure.haarMeasure_self⟩
  exact ⟨μ,inferInstanceAs (Measure.haarMeasure _).IsHaarMeasure,inferInstance,
    fun K ε hε=>Davies704ShellR2.Cubature.dense_uniform_average μ _ (fp d) K hε⟩
end Davies704ShellR2.Radial
end
namespace Davies704ShellR2.Design
section
open Finset Matrix MeasureTheory Set Filter Topology Submodule EuclideanSpace WithLp
open scoped InnerProductSpace Topology Classical
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem bW {n : ℕ}
    [MeasurableSpace (Matrix.unitaryGroup (Fin (4+n)) ℝ)]
    [BorelSpace (Matrix.unitaryGroup (Fin (4+n)) ℝ)]
    [MeasurableSpace (Matrix.unitaryGroup (Fin 4) ℝ)] [BorelSpace (Matrix.unitaryGroup (Fin 4) ℝ)]
    (μ : Measure (Matrix.unitaryGroup (Fin (4+n)) ℝ)) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
    (ν : Measure (Matrix.unitaryGroup (Fin 4) ℝ)) [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν]
    (w : Fin (4+n)->ℤ) (u : Fin (4+n)->ℝ) :
  let as {R : Type} {n : ℕ} (v : Fin (4+n)->R) (i : Fin 4) : R:=
    v (finSumFinEquiv (Sum.inl i))
  let aG {R : Type} {n : ℕ} (v : Fin (4+n)->R) (i : Fin n) : R:=
    v (finSumFinEquiv (Sum.inr i))
  let au {I : Type} [Fintype I] (w : I->ℤ) (θ : I->ℝ) : ℝ:=
    2*Real.pi*∑ i,(w i:ℝ)*θ i
  let sqR {I : Type} [Fintype I] (u : I->ℝ) : ℝ:=∑ i,(u i)^2
  let ak {I : Type} [Fintype I] (w : I->ℤ) : ℝ:=
    Real.sqrt (sqR (fun i=>(w i:ℝ)))
  let aj (d : ℕ) (t : ℝ) : ℝ:=
    (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
    (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))
  let ai {n : ℕ} (w : Fin (4+n)->ℤ) (u : Fin (4+n)->ℝ) : ℝ:=
    Real.cos (au (aG w) (aG u)) *
      aj 4 (ak (as w)*Real.sqrt (sqR (as u)))
  (∫ A,ai w (A.val.transpose *ᵥ u) ∂μ) =
        aj (4+n) (ak w * Real.sqrt (sqR u)):=by
  classical
  let as {R : Type} {n : ℕ} (v : Fin (4+n)->R) (i : Fin 4) : R:=
    v (finSumFinEquiv (Sum.inl i))
  let aG {R : Type} {n : ℕ} (v : Fin (4+n)->R) (i : Fin n) : R:=
    v (finSumFinEquiv (Sum.inr i))
  let au {I : Type} [Fintype I] (w : I->ℤ) (θ : I->ℝ) : ℝ:=
    2*Real.pi*∑ i,(w i:ℝ)*θ i
  let sqR {I : Type} [Fintype I] (u : I->ℝ) : ℝ:=∑ i,(u i)^2
  let ak {I : Type} [Fintype I] (w : I->ℤ) : ℝ:=
    Real.sqrt (sqR (fun i=>(w i:ℝ)))
  let aj (d : ℕ) (t : ℝ) : ℝ:=
    (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
    (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))
  let ai {n : ℕ} (w : Fin (4+n)->ℤ) (u : Fin (4+n)->ℝ) : ℝ:=
    Real.cos (au (aG w) (aG u)) *
      aj 4 (ak (as w)*Real.sqrt (sqR (as u)))
  let aC (d : ℕ) : ((ES ℝ (Fin d)) ≃ₗᵢ[ℝ] (ES ℝ (Fin d))) ≃* (Matrix.unitaryGroup (Fin d) ℝ):=
    let h:=(Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=Fin d)).symm
    let s : ((ES ℝ (Fin d)) →L[ℝ] (ES ℝ (Fin d))) ≃⋆* Mx (Fin d) (Fin d) ℝ:=
      { h.toAlgEquiv.toRingEquiv.toMulEquiv with map_star':=fun x=>h.map_star' x }
    Unitary.linearIsometryEquiv.symm.trans (Unitary.mapEquiv s).toMulEquiv
  have aM (d : ℕ) (e : (ES ℝ (Fin d)) ≃ₗᵢ[ℝ] (ES ℝ (Fin d))) (x : (ES ℝ (Fin d))) :
      Matrix.toEuclideanCLM (𝕜:=ℝ) ((aC d e).val) x = e x:=by
    let h:=Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=Fin d)
    change h (h.symm _) x = _
    rw [StarAlgEquiv.apply_symm_apply]
    rfl
  have mV (d : ℕ) [MeasurableSpace (Matrix.unitaryGroup (Fin d) ℝ)]
      [BorelSpace (Matrix.unitaryGroup (Fin d) ℝ)]
      (μ : Measure (Matrix.unitaryGroup (Fin d) ℝ)) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
      (u : ES ℝ (Fin d)) (hu : ‖u‖ = 1) :
      let bI:=fun A : Matrix.unitaryGroup (Fin d) ℝ=>Matrix.toEuclideanCLM (𝕜:=ℝ) A.val u
      let ν:=μ.map bI
      IsProbabilityMeasure ν /\ (∀ᵐ x ∂ν,‖x‖ = 1) /\
        ∀ e : ES ℝ (Fin d) ≃ₗᵢ[ℝ] ES ℝ (Fin d),MeasurePreserving e ν ν:=by
    let bI (A : (Matrix.unitaryGroup (Fin d) ℝ)):=Matrix.toEuclideanCLM (𝕜:=ℝ) A.val u
    change IsProbabilityMeasure (μ.map bI) /\ _ /\ _
    have hc : Continuous bI:=
      (PiLp.continuous_toLp 2 _).comp (continuous_subtype_val.matrix_mulVec continuous_const)
    have hm:=hc.measurable
    refine ⟨Measure.isProbabilityMeasure_map hm.aemeasurable,?_,?_⟩
    · apply (ae_map_iff hm.aemeasurable (by exact measurableSet_eq_fun (by fun_prop) (by fun_prop))).mpr
      apply ae_of_all
      intro A
      obtain ⟨e,rfl⟩:=(aC d).surjective A
      change ‖Matrix.toEuclideanCLM (𝕜:=ℝ) _ u‖ = 1
      rw [aM,e.norm_map,hu]
    · intro e
      let A:=aC d e
      have pg (B : (Matrix.unitaryGroup (Fin d) ℝ)) : e (bI B) = bI (A*B):=by
        change e _ = Matrix.toEuclideanCLM (𝕜:=ℝ) (A.val*B.val) u
        rw [map_mul]
        change e _ = Matrix.toEuclideanCLM (𝕜:=ℝ) A.val (bI B)
        exact (aM d e _).symm
      refine ⟨e.continuous.measurable,?_⟩
      change Measure.map e (Measure.map bI μ) = Measure.map bI μ
      rw [Measure.map_map e.continuous.measurable hm]
      have tt : (e ∘ bI) = bI ∘ (fun B=>A * B):=funext pg
      rw [tt,← Measure.map_map hm (by fun_prop),map_mul_left_eq_self]
  have iR {d : ℕ} (j : Fin d)
      [MeasurableSpace (Matrix.unitaryGroup (Fin d) ℝ)] [BorelSpace (Matrix.unitaryGroup (Fin d) ℝ)]
      (μ : Measure (Matrix.unitaryGroup (Fin d) ℝ)) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
      (Φ : ℝ->ℝ)
      (hΦ : ∀ (ν : Measure (ES ℝ (Fin d))) [IsProbabilityMeasure ν],
        (∀ᵐ x ∂ν,‖x‖ = 1)->
        (∀ e : ES ℝ (Fin d) ≃ₗᵢ[ℝ] ES ℝ (Fin d),MeasurePreserving e ν ν)->
        ∀ (t : ℝ) (v : ES ℝ (Fin d)),
          (∫ x,Real.cos (t * inner ℝ v x) ∂ν) = Φ (t * ‖v‖)) (t : ℝ)
      (w v : ES ℝ (Fin d)) :
      (∫ A,Real.cos (t * inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val w)) ∂μ) =
        Φ (t * ‖w‖ * ‖v‖):=by
    obtain ⟨u,hu,hwu⟩ : ∃ u : ES ℝ (Fin d),‖u‖=1 /\ ‖w‖ • u = w:=by
      by_cases hw : w = 0
      · refine ⟨EuclideanSpace.single j 1,?_,by simp [hw]⟩
        simp [EuclideanSpace.single,PiLp.norm_single]
      · exact ⟨NormedSpace.normalize w,NormedSpace.norm_normalize hw,NormedSpace.norm_smul_normalize w⟩
    let bI (A : Matrix.unitaryGroup (Fin d) ℝ):=Matrix.toEuclideanCLM (𝕜:=ℝ) A.val u
    have hc : Continuous bI:=
      (PiLp.continuous_toLp 2 _).comp (continuous_subtype_val.matrix_mulVec continuous_const)
    obtain ⟨hn,hs,hi⟩:=mV d μ u hu
    let : IsProbabilityMeasure (μ.map bI):=hn
    have h:=hΦ (μ.map bI) hs hi (t * ‖w‖) v
    rw [integral_map hc.measurable.aemeasurable (by fun_prop)] at h
    convert h using 1
    apply integral_congr_ae
    filter_upwards with A
    congr 1
    calc _ = t * inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val (‖w‖ • u)):=by rw [hwu]
         _ = _:=by rw [map_smul,real_inner_smul_right]; dsimp [bI]; ring
  have je {d : ℕ}
      [MeasurableSpace (Matrix.unitaryGroup (Fin d) ℝ)] [BorelSpace (Matrix.unitaryGroup (Fin d) ℝ)]
      {S : Type} [MeasurableSpace S] [TopologicalSpace S] [BorelSpace S] [SecondCountableTopology S]
      (μ : Measure (Matrix.unitaryGroup (Fin d) ℝ)) [IsProbabilityMeasure μ]
      (ν : Measure S) [IsProbabilityMeasure ν] (f : C(S,ES ℝ (Fin d)))
      (r c : ℝ) (hr : ∀ s,‖f s‖ = r) (t : ℝ) (v : ES ℝ (Fin d))
      (h : ∀ w : ES ℝ (Fin d),‖w‖ = r->
        (∫ A,Real.cos (t * inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val w)) ∂μ) = c) :
      (∫ A,(∫ s,Real.cos (t * inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val (f s))) ∂ν) ∂μ) = c:=by
    let K (A : Matrix.unitaryGroup (Fin d) ℝ) (s : S):=
      Real.cos (t * inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val (f s)))
    have hc : Continuous (Function.uncurry K):=by
      apply Real.continuous_cos.comp
      apply continuous_const.mul
      apply continuous_const.inner
      apply (PiLp.continuous_toLp 2 _).comp
      exact (continuous_subtype_val.comp continuous_fst).matrix_mulVec
        ((PiLp.continuous_ofLp 2 _).comp (f.continuous.comp continuous_snd))
    have hInt : Integrable (Function.uncurry K) (μ.prod ν):=by
      apply (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable
      exact ae_of_all _ fun _=>by simp [K,Function.uncurry,Real.norm_eq_abs,abs_le,Real.neg_one_le_cos,Real.cos_le_one]
    change (∫ A,∫ s,K A s ∂ν ∂μ) = c
    rw [integral_integral_swap hInt]
    calc _ = ∫ _s,c ∂ν:=integral_congr_ae (ae_of_all _ fun s=>h _ (hr s))
         _ = c:=by simp
  have dF {d : ℕ} (hd : 3 ≤ d)
      [MeasurableSpace (Matrix.unitaryGroup (Fin d) ℝ)] [BorelSpace (Matrix.unitaryGroup (Fin d) ℝ)]
      (μ : Measure (Matrix.unitaryGroup (Fin d) ℝ)) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
      (t : ℝ) (w v : ES ℝ (Fin d)) :
      (∫ A,Real.cos (t * inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val w)) ∂μ) =
        (∫ u in (-1:ℝ)..1,Real.cos ((t*‖w‖*‖v‖)*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
        (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2)):=by
    let j : Fin d:=⟨0,by omega⟩
    exact iR j μ (fun s=>
      (∫ u in (-1:ℝ)..1,Real.cos (s*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
      (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))) (fun ν _ hs hi a b=>
      Davies704ShellR2.SphereMoment.sphere_cosine_projection j hd ν hs hi a b) t w v
  have mU {d : ℕ}
      [MeasurableSpace (Matrix.unitaryGroup (Fin d) ℝ)] [BorelSpace (Matrix.unitaryGroup (Fin d) ℝ)]
      (μ : Measure (Matrix.unitaryGroup (Fin d) ℝ)) [μ.IsMulLeftInvariant]
      (t : ℝ) (w v : ES ℝ (Fin d)) :
      (∫ A,Real.sin (t * inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val w)) ∂μ) = 0:=by
    let f (A : Matrix.unitaryGroup (Fin d) ℝ):=Real.sin (t * inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val w))
    let g:=LinearIsometryEquiv.neg ℝ (E:=ES ℝ (Fin d))
    let N:=aC d g
    have hN (A : Matrix.unitaryGroup (Fin d) ℝ) : f (N * A) = - f A:=by
      have h : Matrix.toEuclideanCLM (𝕜:=ℝ) (N.val * A.val) w = -Matrix.toEuclideanCLM (𝕜:=ℝ) A.val w:=by
        rw [map_mul]
        exact aM d g _
      change Real.sin (t * inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) (N.val * A.val) w)) = _
      rw [h]
      simp [f]
    have h:=integral_mul_left_eq_self (μ:=μ) f N
    simp_rw [hN] at h
    rw [integral_neg] at h
    change ∫ A,f A ∂μ = 0
    linarith
  have jH {d : ℕ} (hd : 3 ≤ d)
      [MeasurableSpace (Matrix.unitaryGroup (Fin d) ℝ)] [BorelSpace (Matrix.unitaryGroup (Fin d) ℝ)]
      (μ : Measure (Matrix.unitaryGroup (Fin d) ℝ)) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
      (b t : ℝ) (w v : ES ℝ (Fin d)) :
      (∫ A,Real.cos (b+t * inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val w)) ∂μ) =
        Real.cos b * ((∫ u in (-1:ℝ)..1,Real.cos ((t*‖w‖*‖v‖)*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
        (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))):=by
    let p (A : Matrix.unitaryGroup (Fin d) ℝ):=t * inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val w)
    have sH : Continuous p:=continuous_const.mul (continuous_const.inner <|
      (PiLp.continuous_toLp 2 _).comp (continuous_subtype_val.matrix_mulVec continuous_const))
    have ty : Integrable (fun A=>Real.cos (p A)) μ:=
      (integrable_const (1:ℝ)).mono' (Real.continuous_cos.comp sH).aestronglyMeasurable <|
        ae_of_all _ fun A=>by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (p A)
    have hsin : Integrable (fun A=>Real.sin (p A)) μ:=
      (integrable_const (1:ℝ)).mono' (Real.continuous_sin.comp sH).aestronglyMeasurable <|
        ae_of_all _ fun A=>by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one (p A)
    change (∫ A,Real.cos (b+p A) ∂μ) = _
    simp_rw [Real.cos_add]
    rw [integral_sub (ty.const_mul _) (hsin.const_mul _),integral_const_mul,integral_const_mul]
    dsimp only [p]
    rw [dF hd,mU,mul_zero,sub_zero]
  let ff {n : ℕ} (a : Fin 4->ℝ) (b : Fin n->ℝ) (i : Fin (4+n)) : ℝ:=
    Sum.elim a b (finSumFinEquiv.symm i)
  have ka {n : ℕ} (f : Fin (4+n)->ℝ) :
      ∑ i,f i = ∑ i,as f i + ∑ i,aG f i:=by
    rw [← finSumFinEquiv.sum_comp f]
    simp [Fintype.sum_sum_type,as,aG]
  have qO {n : ℕ} (h : Fin 4->ℝ) (b : Fin n->ℝ) (z : Fin (4+n)->ℝ) :
      inner ℝ (toLp 2 z) (toLp 2 (ff h b)) =
        (∑ i,as z i*h i) + (∑ i,aG z i*b i):=by
    rw [PiLp.inner_apply,ka]
    simp [ff,as,aG,mul_comm]
  have qk {n : ℕ} (h : Fin 4->ℝ) (b : Fin n->ℝ) :
      ‖(toLp 2 (ff h b) : ES ℝ (Fin (4+n)))‖^2 =
        (∑ i,(h i)^2) + ∑ i,(b i)^2:=by
    rw [EuclideanSpace.real_norm_sq_eq,ka]
    simp [ff,as,aG]
  have nC {d : ℕ} (w : Fin d->ℤ) :
      ‖(toLp 2 (fun i=>(w i:ℝ)) : ES ℝ (Fin d))‖ = ak w:=by
    dsimp only [ak,sqR]
    rw [← EuclideanSpace.real_norm_sq_eq (toLp 2 (fun i=>(w i:ℝ))),Real.sqrt_sq (norm_nonneg _)]
  have jP {d : ℕ} (u : Fin d->ℝ) :
      ‖(toLp 2 u : ES ℝ (Fin d))‖ = Real.sqrt (sqR u):=by
    dsimp only [sqR]
    rw [← EuclideanSpace.real_norm_sq_eq (toLp 2 u),Real.sqrt_sq (norm_nonneg _)]
  have bW {n : ℕ}
      [MeasurableSpace (Matrix.unitaryGroup (Fin (4+n)) ℝ)]
      [BorelSpace (Matrix.unitaryGroup (Fin (4+n)) ℝ)]
      [MeasurableSpace (Matrix.unitaryGroup (Fin 4) ℝ)] [BorelSpace (Matrix.unitaryGroup (Fin 4) ℝ)]
      (μ : Measure (Matrix.unitaryGroup (Fin (4+n)) ℝ)) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
      (ν : Measure (Matrix.unitaryGroup (Fin 4) ℝ)) [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν]
      (w : Fin (4+n)->ℤ) (u : Fin (4+n)->ℝ) :
      (∫ A,ai w (A.val.transpose *ᵥ u) ∂μ) =
        aj (4+n) (ak w * Real.sqrt (sqR u)):=by
    let w₄ : ES ℝ (Fin 4):=toLp 2 fun i=>((as (R:=ℤ) w i:ℤ):ℝ)
    let V (R : Matrix.unitaryGroup (Fin 4) ℝ):=
      Matrix.toEuclideanCLM (𝕜:=ℝ) R.val w₄
    let Y (R : Matrix.unitaryGroup (Fin 4) ℝ) : ES ℝ (Fin (4+n)):=
      toLp 2 <| ff (V R).ofLp (fun i=>((aG (R:=ℤ) w i:ℤ):ℝ))
    have hV : Continuous V:=
      (PiLp.continuous_toLp 2 _).comp (continuous_subtype_val.matrix_mulVec continuous_const)
    have hY : Continuous Y:=by
      apply (PiLp.continuous_toLp 2 _).comp
      apply continuous_pi
      intro i
      change Continuous (fun R=>Sum.elim (V R).ofLp (fun k=>((aG (R:=ℤ) w k:ℤ):ℝ)) (finSumFinEquiv.symm i))
      cases finSumFinEquiv.symm i with
      | inl k=>exact (continuous_apply k).comp ((PiLp.continuous_ofLp 2 _).comp hV)
      | inr k=>exact continuous_const
    have ed (R : Matrix.unitaryGroup (Fin 4) ℝ) : ‖Y R‖ = ak w:=by
      have hv : ‖V R‖ = ‖w₄‖:=by
        obtain ⟨e,rfl⟩:=(aC 4).surjective R
        change ‖Matrix.toEuclideanCLM (𝕜:=ℝ) _ w₄‖ = _
        rw [aM,e.norm_map]
      rw [← nC]
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [show ‖Y R‖^2 = _ from qk _ _,← EuclideanSpace.real_norm_sq_eq,hv,
        EuclideanSpace.real_norm_sq_eq w₄,EuclideanSpace.real_norm_sq_eq,ka]
    let c:=aj (4+n) (ak w * Real.sqrt (sqR u))
    let : SecondCountableTopology (Mx (Fin 4) (Fin 4) ℝ):=
      inferInstanceAs (SecondCountableTopology (Fin 4->Fin 4->ℝ))
    let : SecondCountableTopology (Matrix.unitaryGroup (Fin 4) ℝ):=
      (show Topology.IsEmbedding (fun R : Matrix.unitaryGroup (Fin 4) ℝ=>(R.val : Mx (Fin 4) (Fin 4) ℝ)) from ⟨⟨rfl⟩,Subtype.val_injective⟩).secondCountableTopology
    have hmix:=je μ ν (⟨Y,hY⟩ : C(_,_)) (ak w) c ed
      (2*Real.pi) (toLp 2 u) (fun x hx=>by
        rw [dF (by omega : 3 ≤ 4+n),hx,jP]
        simp only [c,aj,mul_assoc])
    change (∫ A,ai w (A.val.transpose *ᵥ u) ∂μ) = c
    rw [← hmix]
    apply integral_congr_ae
    filter_upwards with A
    let z:=A.val.transpose *ᵥ u
    let b:=au (aG w) (aG z)
    let v₄ : ES ℝ (Fin 4):=toLp 2 (as z)
    have tk (R : Matrix.unitaryGroup (Fin 4) ℝ) :
        (2*Real.pi) * inner ℝ (toLp 2 u) (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val (Y R)) =
        b+(2*Real.pi)*inner ℝ v₄ (V R):=by
      have pC : inner ℝ (toLp 2 u) (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val (Y R)) =
          inner ℝ (toLp 2 z) (Y R):=by
        rw [Matrix.inner_toEuclideanCLM,EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial,z]
        exact (Matrix.dotProduct_transpose_mulVec A.val (Y R).ofLp u).symm
      rw [pC,show inner ℝ (toLp 2 z) (Y R) = _ from qO _ _ _]
      dsimp [b,au,v₄]
      rw [PiLp.inner_apply]
      simp only [Real.inner_apply]
      simp_rw [mul_comm (aG z _) ((aG (R:=ℤ) w _:ℤ):ℝ)]
      ring
    change ai w z = ∫ R,Real.cos ((2*Real.pi)*inner ℝ (toLp 2 u)
       (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val (Y R))) ∂ν
    simp_rw [tk]
    rw [show (∫ R,Real.cos (b+2*Real.pi*inner ℝ v₄ (V R)) ∂ν) = _ from
      jH (by decide : 3 ≤ 4) ν b (2*Real.pi) w₄ v₄]
    simp only [ai,b,aj,w₄,v₄,jP,ak,mul_assoc]
  exact bW μ ν w u
end
section
open Finset Matrix MeasureTheory Set Filter Topology TopologicalSpace Davies704ShellR2.Radial
open scoped Classical Topology
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem bounded_angular :
  let as {R : Type} {n : ℕ} (v : Fin (4+n)->R) (i : Fin 4) : R:=
    v (finSumFinEquiv (Sum.inl i))
  let aG {R : Type} {n : ℕ} (v : Fin (4+n)->R) (i : Fin n) : R:=
    v (finSumFinEquiv (Sum.inr i))
  let au {I : Type} [Fintype I] (w : I->ℤ) (θ : I->ℝ) : ℝ:=
    2*Real.pi*∑ i,(w i:ℝ)*θ i
  let avg {I : Type} [Fintype I] (f : I->ℝ) : ℝ:=
    (1/(Fintype.card I:ℝ))*∑ i,f i
  let aF {I : Type} [Fintype I] (A : Mx I I ℤ) (θ : I->ℝ) (j : I) : ℝ:=
    ∑ i,(A i j:ℝ)*θ i
  let sim {I : Type} [Fintype I] (p : ℕ) (A : Mx I I ℤ) : Prop:=
    ∀ w : I->ℤ,(∑ i,((A *ᵥ w) i:ℝ)^2) = (p:ℝ)^2*(∑ i,(w i:ℝ)^2)
  let sqR {I : Type} [Fintype I] (u : I->ℝ) : ℝ:=∑ i,(u i)^2
  let ak {I : Type} [Fintype I] (w : I->ℤ) : ℝ:=
    Real.sqrt (sqR (fun i=>(w i:ℝ)))
  let aj (d : ℕ) (t : ℝ) : ℝ:=
    (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
    (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))
  let ai {n : ℕ} (w : Fin (4+n)->ℤ) (u : Fin (4+n)->ℝ) : ℝ:=
    Real.cos (au (aG w) (aG u)) *
      aj 4 (ak (as w)*Real.sqrt (sqR (as u)))
  let ct : Prop:=∀ n : ℕ,0 < n->∀ L J : ℕ,0 < L->0 < J->
      ∀ A : Fin J->Mx (Fin (4+n)) (Fin (4+n)) ℤ,(∀ l,sim L (A l))->
      ∀ W : Fs (Fin (4+n)->ℤ),∀ T e : ℝ,0 < T->0 < e->
      ∃ (k : ℕ) (H : Fin k->Matrix.unitaryGroup (Fin (4+n)) ℝ),0 < k /\
        (∀ i s t,∃ q : ℚ,(H i).val s t=(q:ℝ)) /\
        ∀ u : Fin (4+n)->ℝ,sqR u ≤ T->∀ w ∈ W,
          |avg (fun i=>avg (fun l=>ai w (aF (A l) ((H i).val.transpose *ᵥ u)))) -
           aj (4+n) (ak w*(L*Real.sqrt (sqR u)))| ≤ e
  ct:=by
  classical
  let as {R : Type} {n : ℕ} (v : Fin (4+n)->R) (i : Fin 4) : R:=
    v (finSumFinEquiv (Sum.inl i))
  let aG {R : Type} {n : ℕ} (v : Fin (4+n)->R) (i : Fin n) : R:=
    v (finSumFinEquiv (Sum.inr i))
  let au {I : Type} [Fintype I] (w : I->ℤ) (θ : I->ℝ) : ℝ:=
    2*Real.pi*∑ i,(w i:ℝ)*θ i
  let avg {I : Type} [Fintype I] (f : I->ℝ) : ℝ:=
    (1/(Fintype.card I:ℝ))*∑ i,f i
  let aF {I : Type} [Fintype I] (A : Mx I I ℤ) (θ : I->ℝ) (j : I) : ℝ:=
    ∑ i,(A i j:ℝ)*θ i
  let sim {I : Type} [Fintype I] (p : ℕ) (A : Mx I I ℤ) : Prop:=
    ∀ w : I->ℤ,(∑ i,((A *ᵥ w) i:ℝ)^2) = (p:ℝ)^2*(∑ i,(w i:ℝ)^2)
  let sqR {I : Type} [Fintype I] (u : I->ℝ) : ℝ:=∑ i,(u i)^2
  let ak {I : Type} [Fintype I] (w : I->ℤ) : ℝ:=
    Real.sqrt (sqR (fun i=>(w i:ℝ)))
  let aj (d : ℕ) (t : ℝ) : ℝ:=
    (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
    (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))
  let ai {n : ℕ} (w : Fin (4+n)->ℤ) (u : Fin (4+n)->ℝ) : ℝ:=
    Real.cos (au (aG w) (aG u)) *
      aj 4 (ak (as w)*Real.sqrt (sqR (as u)))
  have nF {I : Type} [Fintype I] [DecidableEq I] (A : Mx I I ℤ) (L : ℕ)
      (h : ∀ w : I->ℤ,(∑ t,((A *ᵥ w) t)^2)=(L:ℤ)^2 * ∑ t,(w t)^2) :
      A.transpose * A = (L:ℤ)^2 • (1:Mx I I ℤ):=by
    classical
    have qM (x y : I->ℤ) :
        (∑ t,(A *ᵥ x) t*(A *ᵥ y) t) = (L:ℤ)^2*∑ t,x t*y t:=by
      have e:=h (x+y)
      rw [Matrix.mulVec_add] at e
      simp only [Pi.add_apply,add_sq,Finset.sum_add_distrib] at e
      have hx:=h x
      have hy:=h y
      simp_rw [mul_assoc (2:ℤ),← Finset.mul_sum] at e
      nlinarith only [e,hx,hy]
    ext i j
    have e:=qM (Pi.single i 1) (Pi.single j 1)
    simp only [Matrix.mulVec_single_one,Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply] at *
    have single : (∑ t,Pi.single i (1:ℤ) t * Pi.single j (1:ℤ) t) =
        (if i=j then (1:ℤ) else 0):=by
      rw [Finset.sum_eq_single i]
      · by_cases h : i=j <;> simp [h]
      · intro x _ hx
        simp [Pi.single_eq_of_ne hx]
      · simp
    simpa only [single,Matrix.col_apply] using e
  have gK {I : Type} [Fintype I] [DecidableEq I]
      (A : Mx I I ℤ) (L : ℕ) (hL : 0 < L)
      (h : ∀ w : I->ℤ,(∑ t,((A *ᵥ w) t)^2)=(L:ℤ)^2 * ∑ t,(w t)^2) :
      ∃ O : Matrix.unitaryGroup I ℝ,∀ i j,(O.val i j)=(A i j:ℝ)/L:=by
    classical
    let O:=Matrix.of (fun i j=>(A i j:ℝ)/L)
    refine ⟨⟨O,Matrix.mem_unitaryGroup_iff'.mpr ?_⟩,fun _ _=>rfl⟩
    have g:=nF A L h
    ext i j
    have e:=congrArg (fun M : Mx I I ℤ=>M i j) g
    change (∑ t,(A t i:ℤ)*(A t j:ℤ))=(L:ℤ)^2 * (if i=j then 1 else 0) at e
    have er : (∑ t,(A t i:ℝ)*(A t j:ℝ))=(L:ℝ)^2 * (if i=j then 1 else 0):=by exact_mod_cast e
    simp only [Matrix.mul_apply,Matrix.star_apply,star_trivial,Matrix.one_apply,O,Matrix.of_apply]
    simp_rw [div_mul_div_comm,← sum_div]
    rw [er]
    have hl : (L:ℝ) ≠ 0:=by exact_mod_cast hL.ne'
    field_simp
  let ct : Prop:=∀ n : ℕ,0 < n->∀ L J : ℕ,0 < L->0 < J->
      ∀ A : Fin J->Mx (Fin (4+n)) (Fin (4+n)) ℤ,(∀ l,sim L (A l))->
      ∀ W : Fs (Fin (4+n)->ℤ),∀ T e : ℝ,0 < T->0 < e->
      ∃ (k : ℕ) (H : Fin k->Matrix.unitaryGroup (Fin (4+n)) ℝ),0 < k /\
        (∀ i s t,∃ q : ℚ,(H i).val s t=(q:ℝ)) /\
        ∀ u : Fin (4+n)->ℝ,sqR u ≤ T->∀ w ∈ W,
          |avg (fun i=>avg (fun l=>ai w (aF (A l) ((H i).val.transpose *ᵥ u)))) -
           aj (4+n) (ak w*(L*Real.sqrt (sqR u)))| ≤ e
  have iy {G : Type} [Group G] [TopologicalSpace G]
      [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G]
      [BorelSpace G] [SecondCountableTopology G] (μ : Measure G)
      [μ.IsHaarMeasure] [IsProbabilityMeasure μ] : μ.IsMulRightInvariant:=by
    constructor
    intro g
    let : IsProbabilityMeasure (μ.map (fun x=>x*g)):=
      Measure.isProbabilityMeasure_map (by fun_prop)
    calc
      μ.map (fun x=>x*g) = Measure.haarMeasure ⊤:=
        ((Measure.haarMeasure_eq_iff ⊤ _).mpr (by simp)).symm
      _ = μ:=(Measure.haarMeasure_eq_iff ⊤ _).mpr (by simp)
  have mh {d : ℕ} (L : ℕ) (hL : 0 < L)
      (A : Mx (Fin d) (Fin d) ℤ) (O H : Matrix.unitaryGroup (Fin d) ℝ)
      (hO : ∀ i j,O.val i j = (A i j:ℝ)/L) (u : Fin d->ℝ) :
      aF A (H.val.transpose *ᵥ u) = (H*O).val.transpose *ᵥ ((L:ℝ) • u):=by
    change _ = (H.val * O.val).transpose *ᵥ ((L:ℝ) • u)
    rw [Matrix.transpose_mul,← Matrix.mulVec_mulVec,Matrix.mulVec_smul,Matrix.mulVec_smul]
    funext j
    change (∑ i,(A i j:ℝ)*((H.val.transpose *ᵥ u) i)) =
      (L:ℝ) * ∑ i,O.val i j*((H.val.transpose *ᵥ u) i)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hO]
    field_simp [show (L:ℝ) ≠ 0 by exact_mod_cast hL.ne']
  have pq {d : ℕ} (s : ℝ) (hs : 0 ≤ s) (u : Fin d->ℝ) :
      Real.sqrt (sqR (s • u)) = s*Real.sqrt (sqR u):=by
    dsimp only [sqR]
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow,←Finset.mul_sum]
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs]
  have jk {n : ℕ}
      [MeasurableSpace (Matrix.unitaryGroup (Fin (4+n)) ℝ)] [BorelSpace (Matrix.unitaryGroup (Fin (4+n)) ℝ)]
      [MeasurableSpace (Matrix.unitaryGroup (Fin 4) ℝ)] [BorelSpace (Matrix.unitaryGroup (Fin 4) ℝ)]
      (μ : Measure (Matrix.unitaryGroup (Fin (4+n)) ℝ))
      [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
      (ν : Measure (Matrix.unitaryGroup (Fin 4) ℝ)) [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν]
      (L : ℕ) (hL : 0 < L) (A : Mx (Fin (4+n)) (Fin (4+n)) ℤ)
      (hA : sim L A) (w : Fin (4+n)->ℤ) (u : Fin (4+n)->ℝ) :
      (∫ H,ai w (aF A (H.val.transpose *ᵥ u)) ∂μ) =
        aj (4+n) (ak w*(L*Real.sqrt (sqR u))):=by
    let : CompactSpace (Matrix.unitaryGroup (Fin (4+n)) ℝ):=bR _
    let : SecondCountableTopology (Mx (Fin (4+n)) (Fin (4+n)) ℝ):=
      inferInstanceAs (SecondCountableTopology (Fin (4+n)->Fin (4+n)->ℝ))
    let : SecondCountableTopology (Matrix.unitaryGroup (Fin (4+n)) ℝ):=
      (show Topology.IsEmbedding (fun R : Matrix.unitaryGroup (Fin (4+n)) ℝ=>(R.val : Mx (Fin (4+n)) (Fin (4+n)) ℝ)) from ⟨⟨rfl⟩,Subtype.val_injective⟩).secondCountableTopology
    let : μ.IsMulRightInvariant:=iy μ
    obtain ⟨O,hO⟩:=gK A L hL (fun z=>by exact_mod_cast hA z)
    simp_rw [mh L hL A O _ hO]
    rw [show (∫ H,ai w ((H*O).val.transpose *ᵥ ((L:ℝ) • u)) ∂μ) = _ from
      integral_mul_right_eq_self (fun H : Matrix.unitaryGroup (Fin (4+n)) ℝ=>
        ai w (H.val.transpose *ᵥ ((L:ℝ) • u))) O]
    rw [bW μ ν,pq _ (by positivity)]
  have iM : Continuous (aj 4):=by
    dsimp only [aj]
    apply Continuous.div_const
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    change Continuous (fun z : ℝ × ℝ=>Real.cos (2*Real.pi*z.1*z.2) *
      (1-z.2^2)^((((4:ℕ):ℝ)-3)/2))
    apply Continuous.mul
    · fun_prop
    · exact (Real.continuous_rpow_const (by norm_num : 0 ≤ (((4:ℕ):ℝ)-3)/2)).comp (by fun_prop)
  have eA {n : ℕ} {P : Type} [TopologicalSpace P]
      (w : P->Fin (4+n)->ℤ) (v : P->Fin (4+n)->ℝ)
      (hw : Continuous w) (hv : Continuous v) : Continuous (fun p=>ai (w p) (v p)):=by
    dsimp only [ai,au,sqR,ak,as,aG]
    apply Continuous.mul
    · fun_prop
    · apply iM.comp
      fun_prop
  have bounded_angular : ct:=by
    classical
    intro n hn L J hL hJ A hA W T e hT he
    let M:=Real.sqrt T
    let P:=↥W × (Fin (4+n)->↥(Set.Icc (-M) M))
    let : CompactSpace ↥(Set.Icc (-M) M):=isCompact_iff_compactSpace.mp isCompact_Icc
    let : CompactSpace P:=inferInstanceAs (CompactSpace (↥W × (Fin (4+n)->↥(Set.Icc (-M) M))))
    let G:=Matrix.unitaryGroup (Fin (4+n)) ℝ
    let : MeasurableSpace G:=borel _
    let : BorelSpace G:=⟨rfl⟩
    let : CompactSpace G:=bR _
    let : MeasurableSpace (Matrix.unitaryGroup (Fin 4) ℝ):=borel _
    let : BorelSpace (Matrix.unitaryGroup (Fin 4) ℝ):=⟨rfl⟩
    let : CompactSpace (Matrix.unitaryGroup (Fin 4) ℝ):=bR _
    let ν : Measure (Matrix.unitaryGroup (Fin 4) ℝ):=Measure.haarMeasure ⊤
    let : IsProbabilityMeasure ν:=⟨Measure.haarMeasure_self⟩
    let U (p : P) (i : Fin (4+n)) : ℝ:=(p.2 i).val
    have hU : Continuous U:=continuous_pi fun i=>continuous_subtype_val.comp
      ((continuous_apply i).comp continuous_snd)
    let F (l : Fin J) (z : G × P):=ai z.2.1.val (aF (A l) (z.1.val.transpose *ᵥ U z.2))
    have hF (l : Fin J) : Continuous (F l):=by
      apply eA (n:=n) (P:=G × P)
        (fun z : G × P=>z.2.1.val) (fun z : G × P=>aF (A l) (z.1.val.transpose *ᵥ U z.2))
      · exact continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
      · have hm : Continuous (fun z : G × P=>z.1.val.transpose *ᵥ U z.2):=
          (continuous_subtype_val.comp continuous_fst).matrix_transpose.matrix_mulVec (hU.comp continuous_snd)
        dsimp only [aF]
        fun_prop
    let K : C(G × P,ℝ):=⟨fun z=>avg (fun l=>F l z),by
      exact continuous_const.mul (continuous_finsetSum _ fun l _=>hF l)⟩
    obtain ⟨μ,hμ,hprob,hsample⟩:=haar_rational_cubature (T:=P) (4+n)
    let : μ.IsHaarMeasure:=hμ
    let : IsProbabilityMeasure μ:=hprob
    obtain ⟨k,hk,H,hH,happrox⟩:=hsample K e he
    refine ⟨k,H,hk,hH,?_⟩
    intro u hu w hw
    have kj (i : Fin (4+n)) : u i ∈ Set.Icc (-M) M:=by
      have hi : (u i)^2 ≤ sqR u:=
        Finset.single_le_sum (s:=Finset.univ) (fun j _=>sq_nonneg (u j)) (Finset.mem_univ i)
      have ha : |u i| ≤ M:=(Real.le_sqrt (abs_nonneg _) hT.le).mpr (by simpa using hi.trans hu)
      exact abs_le.mp ha
    let p : P:=(⟨w,hw⟩,fun i=>⟨u i,kj i⟩)
    have hm (l : Fin J) : Integrable (fun R : G=>F l (R,p)) μ:=
      ((hF l).comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hc : (∫ R,K (R,p) ∂μ) = aj (4+n) (ak w*(L*Real.sqrt (sqR u))):=by
      change (∫ R,(1/(Fintype.card (Fin J):ℝ))*∑ l,F l (R,p) ∂μ) = _
      rw [integral_const_mul,integral_finsetSum _ (fun l _=>hm l)]
      have mu (l : Fin J) : (∫ R,F l (R,p) ∂μ) = _:=jk μ ν L hL (A l) (hA l) w u
      calc
        _ = 1/(Fintype.card (Fin J):ℝ) * ∑ _l : Fin J,aj (4+n) (ak w*(L*Real.sqrt (sqR u))):=by
          congr 1
          exact Finset.sum_congr rfl fun l _=>mu l
        _ = _:=by simp [Fintype.card_fin,hJ.ne']
    have ha:=(happrox p).le
    rw [hc] at ha
    simpa [K,F,p,U,avg,one_div] using ha
  exact @bounded_angular
end
section
open Polynomial Finset Matrix MeasureTheory Set Filter
open scoped Classical Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem finite_design_of_bounded :
  (let as {R : Type} {n : ℕ} (v : Fin (4+n)->R) (i : Fin 4) : R:=
      v (finSumFinEquiv (Sum.inl i))
    let aG {R : Type} {n : ℕ} (v : Fin (4+n)->R) (i : Fin n) : R:=
      v (finSumFinEquiv (Sum.inr i))
    let au {I : Type} [Fintype I] (w : I->ℤ) (θ : I->ℝ) : ℝ:=
      2*Real.pi*∑ i,(w i:ℝ)*θ i
    let avg {I : Type} [Fintype I] (f : I->ℝ) : ℝ:=
      (1/(Fintype.card I:ℝ))*∑ i,f i
    let aF {I : Type} [Fintype I] (A : Mx I I ℤ) (θ : I->ℝ) (j : I) : ℝ:=
      ∑ i,(A i j:ℝ)*θ i
    let sim {I : Type} [Fintype I] (p : ℕ) (A : Mx I I ℤ) : Prop:=
      ∀ w : I->ℤ,(∑ i,((A *ᵥ w) i:ℝ)^2) = (p:ℝ)^2*(∑ i,(w i:ℝ)^2)
    let sqR {I : Type} [Fintype I] (u : I->ℝ) : ℝ:=∑ i,(u i)^2
    let ak {I : Type} [Fintype I] (w : I->ℤ) : ℝ:=
      Real.sqrt (sqR (fun i=>(w i:ℝ)))
    let aj (d : ℕ) (t : ℝ) : ℝ:=
      (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
      (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))
    let ai {n : ℕ} (w : Fin (4+n)->ℤ) (u : Fin (4+n)->ℝ) : ℝ:=
      Real.cos (au (aG w) (aG u)) *
        aj 4 (ak (as w)*Real.sqrt (sqR (as u)))
    ∀ n : ℕ,0 < n->∀ L J : ℕ,0 < L->0 < J->
        ∀ A : Fin J->Mx (Fin (4+n)) (Fin (4+n)) ℤ,(∀ l,sim L (A l))->
        ∀ W : Fs (Fin (4+n)->ℤ),∀ T e : ℝ,0 < T->0 < e->
        ∃ (k : ℕ) (H : Fin k->Matrix.unitaryGroup (Fin (4+n)) ℝ),0 < k /\
          (∀ i s t,∃ q : ℚ,(H i).val s t=(q:ℝ)) /\
          ∀ u : Fin (4+n)->ℝ,sqR u ≤ T->∀ w ∈ W,
            |avg (fun i=>avg (fun l=>ai w (aF (A l) ((H i).val.transpose *ᵥ u)))) -
             aj (4+n) (ak w*(L*Real.sqrt (sqR u)))| ≤ e)->
  (let as {R : Type} {n : ℕ} (v : Fin (4+n)->R) (i : Fin 4) : R:=
      v (finSumFinEquiv (Sum.inl i))
    let aG {R : Type} {n : ℕ} (v : Fin (4+n)->R) (i : Fin n) : R:=
      v (finSumFinEquiv (Sum.inr i))
    let au {I : Type} [Fintype I] (w : I->ℤ) (θ : I->ℝ) : ℝ:=
      2*Real.pi*∑ i,(w i:ℝ)*θ i
    let avg {I : Type} [Fintype I] (f : I->ℝ) : ℝ:=
      (1/(Fintype.card I:ℝ))*∑ i,f i
    let aF {I : Type} [Fintype I] (A : Mx I I ℤ) (θ : I->ℝ) (j : I) : ℝ:=
      ∑ i,(A i j:ℝ)*θ i
    let sim {I : Type} [Fintype I] (p : ℕ) (A : Mx I I ℤ) : Prop:=
      ∀ w : I->ℤ,(∑ i,((A *ᵥ w) i:ℝ)^2) = (p:ℝ)^2*(∑ i,(w i:ℝ)^2)
    let sqR {I : Type} [Fintype I] (u : I->ℝ) : ℝ:=∑ i,(u i)^2
    let ak {I : Type} [Fintype I] (w : I->ℤ) : ℝ:=
      Real.sqrt (sqR (fun i=>(w i:ℝ)))
    let aj (d : ℕ) (t : ℝ) : ℝ:=
      (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
      (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))
    let ai {n : ℕ} (w : Fin (4+n)->ℤ) (u : Fin (4+n)->ℝ) : ℝ:=
      Real.cos (au (aG w) (aG u)) *
        aj 4 (ak (as w)*Real.sqrt (sqR (as u)))
    ∀ n : ℕ,0 < n->∀ W : Fs (Fin (4+n)->ℤ),
        (∀ w ∈ W,as w ≠ 0)->∀ e : ℝ,0 < e->
        ∃ (h J : ℕ) (R : Fin J->Mx (Fin (4+n)) (Fin (4+n)) ℤ),0 < h /\ 0 < J /\
        (∀ i,sim h (R i)) /\
        (∀ S : Fs (Fin J),e*J < S.card->
          Function.Injective (Matrix.of (fun (j : S) i=>
            ((R j.val i (finSumFinEquiv (Sum.inl (0:Fin 4)))):ℚ))).mulVec) /\
        ∀ u : Fin (4+n)->ℝ,∀ w ∈ W,|avg (fun i=>ai w (aF (R i) u)) -
          aj (4+n) (ak w*((h:ℝ)*Real.sqrt (sqR u)))| ≤ e):=by
  classical
  intro integralEstimate
  let as {R : Type} {n : ℕ} (v : Fin (4+n)->R) (i : Fin 4) : R:=
    v (finSumFinEquiv (Sum.inl i))
  let aG {R : Type} {n : ℕ} (v : Fin (4+n)->R) (i : Fin n) : R:=
    v (finSumFinEquiv (Sum.inr i))
  let au {I : Type} [Fintype I] (w : I->ℤ) (θ : I->ℝ) : ℝ:=
    2*Real.pi*∑ i,(w i:ℝ)*θ i
  let avg {I : Type} [Fintype I] (f : I->ℝ) : ℝ:=
    (1/(Fintype.card I:ℝ))*∑ i,f i
  let aF {I : Type} [Fintype I] (A : Mx I I ℤ) (θ : I->ℝ) (j : I) : ℝ:=
    ∑ i,(A i j:ℝ)*θ i
  let sim {I : Type} [Fintype I] (p : ℕ) (A : Mx I I ℤ) : Prop:=
    ∀ w : I->ℤ,(∑ i,((A *ᵥ w) i:ℝ)^2) = (p:ℝ)^2*(∑ i,(w i:ℝ)^2)
  have mG {I : Type} [Fintype I] {p q : ℕ} {A B : Mx I I ℤ}
      (hA : sim p A) (hB : sim q B) : sim (p*q) (A*B):=by
    intro w
    rw [← Matrix.mulVec_mulVec,hA,hB,Nat.cast_mul,mul_pow,mul_assoc]
  have kY {I J : Type} [Fintype I] [Fintype J] (f : I × J->ℝ) :
      avg f = avg (fun i=>avg (fun j=>f (i,j))):=by
    simp only [avg,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,← mul_sum]
    ring
  have gZ {I : Type} [Fintype I] [Nonempty I] (f : I->ℝ) (a : ℝ)
      (h : ∀ i,|f i| ≤ a) : |avg f| ≤ a:=by
    have hp : (0:ℝ) < Fintype.card I:=by positivity
    dsimp only [avg]
    rw [abs_mul,abs_of_pos (one_div_pos.mpr hp),one_div,← div_eq_inv_mul,div_le_iff₀ hp]
    calc
      _ ≤ ∑ i,|f i|:=Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : I,a:=sum_le_sum (fun i _=>h i)
      _ = _:=by simp [mul_comm]
  let sqR {I : Type} [Fintype I] (u : I->ℝ) : ℝ:=∑ i,(u i)^2
  let ak {I : Type} [Fintype I] (w : I->ℤ) : ℝ:=
    Real.sqrt (sqR (fun i=>(w i:ℝ)))
  have kb {I : Type} [Fintype I] [Nonempty I] (B : Fs I) (e : ℝ) (he : 0 ≤ e)
      (f : I->ℝ) (all : ∀ i,|f i| ≤ 1) (outside : ∀ i ∉ B,|f i| ≤ e)
      (sparse : (B.card:ℝ) ≤ e*Fintype.card I) : |avg f| ≤ 2*e:=by
    classical
    have hp : 0 < (Fintype.card I:ℝ):=by positivity
    have da (i : I) : |f i| ≤ e + (if i ∈ B then 1 else 0):=by
      by_cases h : i ∈ B
      · rw [if_pos h]; linarith [all i]
      · simpa [h] using outside i h
    have sum:=Finset.sum_le_sum (s:=univ) (fun i _=>da i)
    simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_boole,
      filter_mem_eq_inter,Finset.univ_inter] at sum
    dsimp only [avg]
    rw [abs_mul,abs_of_pos (one_div_pos.mpr hp),one_div,← div_eq_inv_mul,div_le_iff₀ hp]
    have tri:=abs_sum_le_sum_abs (s:=univ) (f:=f)
    nlinarith only [tri,sum,sparse]
  have gY {ι : Type} [Fintype ι] (r : ι->ℚ) :
      ∃ D : ℕ,0 < D /\ ∃ v : ι->ℤ,∀ i,(v i:ℚ) = D * r i:=by
    classical
    let D:=∏ i,(r i).den
    have hp : 0 < D:=Finset.prod_pos (fun i _=>(r i).pos)
    refine ⟨D,hp,fun i=>(r i).num * (D/(r i).den:ℕ),?_⟩
    intro i
    have pK : (r i).den ∣ D:=Finset.dvd_prod_of_mem _ (mem_univ i)
    have he : (D/(r i).den:ℕ)*(r i).den = D:=Nat.div_mul_cancel pK
    have tm:=Rat.num_div_den (r i)
    change (↑((r i).num * ((D / (r i).den:ℕ):ℤ)):ℚ) = D*r i
    simp only [Int.cast_mul,Int.cast_natCast]
    have eQ : ((D/(r i).den:ℕ):ℚ)*((r i).den:ℚ) = D:=by exact_mod_cast he
    have ne : ((r i).den:ℚ) ≠ 0:=by exact_mod_cast (r i).den_nz
    calc
      _ = (D:ℚ) * (((r i).num:ℚ)/(r i).den):=by field_simp; linear_combination (r i).num * eQ
      _ = _:=congrArg (fun x : ℚ=>D*x) tm
  have cn {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      (A : Mx J I ℤ) (hinj : Function.Injective (A.map (Int.castRingHom ℚ)).mulVec) :
      ∃ D : ℕ,0 < D /\ ∃ B : Mx I J ℤ,
        ∀ θ : I->ℝ,∀ i,(∑ j,(B i j:ℝ) * ∑ s,(A j s:ℝ)*θ s) = D*θ i:=by
    classical
    let A':=A.map (Int.castRingHom ℚ)
    obtain ⟨g,hg⟩:=A'.toLin'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
    let L:=LinearMap.toMatrix' g
    have hL : L * A' = 1:=by
      have h:=congrArg LinearMap.toMatrix' hg
      simpa only [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',LinearMap.toMatrix'_id] using h
    obtain ⟨D,hD,v,hv⟩:=gY (fun p : I × J=>L p.1 p.2)
    let B : Mx I J ℤ:=Matrix.of (fun i j=>v (i,j))
    have ent (i : I) (j : J) : (B i j:ℚ)=D*L i j:=hv (i,j)
    have qT (i s : I) : (∑ j,(B i j:ℝ)*(A j s:ℝ)) = if i=s then D else 0:=by
      have e:=congrArg (fun M : Mx I I ℚ=>M i s) hL
      change (∑ j,L i j * (A j s:ℚ)) = (1 : Mx I I ℚ) i s at e
      have z : (∑ j,(B i j:ℚ)*(A j s:ℚ)) = (if i=s then (D:ℚ) else 0):=by
        simp_rw [ent,mul_assoc]
        rw [← mul_sum,e,Matrix.one_apply]
        split_ifs <;> simp
      exact_mod_cast z
    refine ⟨D,hD,B,?_⟩
    intro θ i
    simp_rw [mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← sum_mul,qT]
    simp
  let aj (d : ℕ) (t : ℝ) : ℝ:=
    (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
    (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))
  let ai {n : ℕ} (w : Fin (4+n)->ℤ) (u : Fin (4+n)->ℝ) : ℝ:=
    Real.cos (au (aG w) (aG u)) *
      aj 4 (ak (as w)*Real.sqrt (sqR (as u)))
  let Design : Prop:=∀ n : ℕ,0 < n->∀ W : Fs (Fin (4+n)->ℤ),
      (∀ w ∈ W,as w ≠ 0)->∀ e : ℝ,0 < e->
      ∃ (h J : ℕ) (R : Fin J->Mx (Fin (4+n)) (Fin (4+n)) ℤ),0 < h /\ 0 < J /\
      (∀ i,sim h (R i)) /\
      (∀ S : Fs (Fin J),e*J < S.card->
        Function.Injective (Matrix.of (fun (j : S) i=>
          ((R j.val i (finSumFinEquiv (Sum.inl (0:Fin 4)))):ℚ))).mulVec) /\
      ∀ u : Fin (4+n)->ℝ,∀ w ∈ W,|avg (fun i=>ai w (aF (R i) u)) -
        aj (4+n) (ak w*((h:ℝ)*Real.sqrt (sqR u)))| ≤ e
  have oP {I : Type} [Fintype I] [DecidableEq I] (H : Matrix.unitaryGroup I ℝ) (u : I->ℝ) :
      (∑ i,((H.val *ᵥ u) i)^2) = ∑ i,(u i)^2:=by
    have h:=Matrix.mem_unitaryGroup_iff'.mp H.property
    have ht : H.val.transpose*H.val = 1:=by simpa [Matrix.star_eq_conjTranspose] using h
    change (∑ i,((H.val *ᵥ u) i)^2) = _
    simp only [pow_two]
    change (H.val *ᵥ u) ⬝ᵥ (H.val *ᵥ u) = u ⬝ᵥ u
    rw [← Matrix.dotProduct_transpose_mulVec,Matrix.mulVec_mulVec,ht,Matrix.one_mulVec]
  have bM {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
      (H : J->Matrix.unitaryGroup I ℝ)
      (rat : ∀ k i j,∃ q : ℚ,(H k).val i j = (q:ℝ)) :
      ∃ D : ℕ,0 < D /\ ∃ B : J->Mx I I ℤ,
        (∀ k i j,(B k i j:ℝ) = D*(H k).val i j) /\
        (∀ k (w : I->ℤ),(∑ t,((B k *ᵥ w) t:ℝ)^2)=(D:ℝ)^2 * ∑ t,(w t:ℝ)^2) /\
        ∀ k,Function.Injective ((B k).map (Int.castRingHom ℚ)).transpose.mulVec:=by
    classical
    choose q hq using rat
    obtain ⟨D,hD,v,hv⟩:=gY (fun t : J × I × I=>q t.1 t.2.1 t.2.2)
    let B (k : J) : Mx I I ℤ:=Matrix.of (fun i j=>v (k,i,j))
    have ent (k : J) (i j : I) : (B k i j:ℝ)=D*(H k).val i j:=by
      rw [hq]
      exact_mod_cast hv (k,i,j)
    have dpos : (D:ℝ) ≠ 0:=by exact_mod_cast hD.ne'
    refine ⟨D,hD,B,ent,?_,?_⟩
    · intro k w
      have e (t : I) : ((B k *ᵥ w) t:ℝ) = D*((H k).val *ᵥ (fun i=>(w i:ℝ))) t:=by
        simp only [Matrix.mulVec,dotProduct,Int.cast_sum,Int.cast_mul,ent,mul_assoc,Finset.mul_sum]
      simp only [e,mul_pow,← Finset.mul_sum,oP]
    · intro k u u' hu
      have sQ (t : I) : ((H k).val.transpose *ᵥ (fun i=>(u i:ℝ))) t =
          ((H k).val.transpose *ᵥ (fun i=>(u' i:ℝ))) t:=by
        have eq:=congrFun hu t
        change ∑ j,(B k j t:ℚ)*u j=∑ j,(B k j t:ℚ)*u' j at eq
        have er : ∑ j,(B k j t:ℝ)*(u j:ℝ)=∑ j,(B k j t:ℝ)*(u' j:ℝ):=by exact_mod_cast eq
        simp only [ent,mul_assoc,← Finset.mul_sum] at er
        exact mul_left_cancel₀ dpos er
      have eq:=congrArg ((H k).val.mulVec) (funext sQ)
      have ht : (H k).val * (H k).val.transpose=1:=by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (H k).property
      simp only [Matrix.mulVec_mulVec,ht,Matrix.one_mulVec] at eq
      funext j
      exact_mod_cast congrFun eq j
  have oT {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      (S : Fs (I × J)) (b : ℝ) (hb : (Fintype.card I:ℝ)*b < S.card) :
      ∃ i : I,b < ((Finset.univ.filter (fun j=>(i,j) ∈ S)).card:ℝ):=by
    classical
    by_contra! no
    have ec:=Finset.sum_le_sum (s:=univ) (fun i _=>no i)
    have eq : (∑ i : I,((Finset.univ.filter (fun j : J=>(i,j) ∈ S)).card:ℝ)) = S.card:=by
      calc
        _ = ∑ i : I,∑ j : J,if (i,j) ∈ S then (1:ℝ) else 0:=by simp
        _ = ∑ p : I × J,if p ∈ S then (1:ℝ) else 0:=(Fintype.sum_prod_type (fun p : I × J=>if p ∈ S then (1:ℝ) else 0)).symm
        _ = _:=by simp
    rw [eq] at ec
    have hh : (S.card:ℝ) ≤ (Fintype.card I:ℝ)*b:=by simpa using ec
    exact hb.not_ge hh
  have od {D I J : Type} [Fintype D] [Fintype I] [Fintype J]
      [DecidableEq I] [DecidableEq J] (j₀ : D) (e : ℝ)
      (A : J->Mx D D ℤ) (B : I->Mx D D ℤ)
      (mf : ∀ S : Fs J,e*Fintype.card J < S.card->
        Function.Injective (Matrix.of (fun (j : S) i=>(A j.val i j₀:ℚ))).mulVec)
      (inv : ∀ i,Function.Injective ((B i).map (Int.castRingHom ℚ)).transpose.mulVec) :
      ∀ S : Fs (I × J),e*Fintype.card (I × J) < S.card->
        Function.Injective (Matrix.of (fun (j : S) i=>((B j.val.1*A j.val.2) i j₀:ℚ))).mulVec:=by
    classical
    intro S hS
    have hi' : (Fintype.card I:ℝ)*(e*Fintype.card J) < S.card:=by
      simpa only [Fintype.card_prod,Nat.cast_mul,mul_left_comm] using hS
    obtain ⟨i,hi⟩:=oT S _ hi'
    let U:=Finset.univ.filter (fun j=>(i,j) ∈ S)
    intro x y hxy
    apply inv i
    apply mf U hi
    funext j
    have lt : (i,j.val) ∈ S:=(Finset.mem_filter.mp j.property).2
    have val (w : D->ℚ) : (∑ t,(A j.val t j₀:ℚ)*((((B i).map (Int.castRingHom ℚ)).transpose *ᵥ w) t)) =
        ∑ t,((B i*A j.val) t j₀:ℚ)*w t:=by
      simp only [Matrix.mul_apply,Matrix.mulVec,dotProduct,Matrix.transpose_apply,Matrix.map_apply,
        Int.coe_castRingHom,Int.cast_sum,Int.cast_mul,mul_sum,sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      apply sum_congr rfl
      intro z _
      ring
    have h:=congrFun hxy ⟨(i,j.val),lt⟩
    change (∑ t,(A j.val t j₀:ℚ)*_) = (∑ t,(A j.val t j₀:ℚ)*_)
    rw [val x,val y]
    exact h
  have oc {I : Type} [Fintype I] (A B : Mx I I ℤ) (θ : I->ℝ) :
      aF (B*A) θ = aF A (aF B θ):=by
    funext j
    simp only [aF,Matrix.mul_apply,Int.cast_sum,Int.cast_mul,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro s _
    apply sum_congr rfl
    intro t _
    ring
  have gH {I : Type} [Fintype I] [DecidableEq I] (D : ℕ)
      (B : Mx I I ℤ) (H : Matrix.unitaryGroup I ℝ)
      (hB : ∀ i j,(B i j:ℝ)=D*H.val i j) (u : I->ℝ) :
      aF B u = H.val.transpose *ᵥ (fun i=>(D:ℝ)*u i):=by
    funext j
    simp only [aF,hB,Matrix.mulVec,dotProduct,Matrix.transpose_apply]
    apply sum_congr rfl
    intro i _
    ring
  have ke {I : Type} [Fintype I] [DecidableEq I]
      (H : Matrix.unitaryGroup I ℝ) (u : I->ℝ) :
      sqR (H.val.transpose *ᵥ u) = sqR u:=by
    exact oP (⟨_,Matrix.transpose_mem_unitaryGroup_iff.mpr H.property⟩ : Matrix.unitaryGroup I ℝ) u
  have qc {I : Type} [Fintype I] (r : ℝ) (u : I->ℝ) :
      sqR (fun i=>r*u i) = r^2*sqR u:=by simp [sqR,mul_pow,Finset.mul_sum]
  have mc {d k J : ℕ} [NeZero d] (h k₀ : ℕ) (e : ℝ)
      (A : Fin J->Mx (Fin d) (Fin d) ℤ) (B : Fin k->Mx (Fin d) (Fin d) ℤ)
      (hA : ∀ j,sim h (A j)) (hB : ∀ i,sim k₀ (B i))
      (mf : ∀ S : Fs (Fin J),e*J < S.card->
        Function.Injective (Matrix.of (fun (j : S) i=>(A j.val i 0:ℚ))).mulVec)
      (hinv : ∀ i,Function.Injective ((B i).map (Int.castRingHom ℚ)).transpose.mulVec) :
      ∃ R : Fin (k*J)->Mx (Fin d) (Fin d) ℤ,(∀ t,sim (k₀*h) (R t)) /\
        (∀ S : Fs (Fin (k*J)),e*(k*J:ℕ) < S.card->
          Function.Injective (Matrix.of (fun (j : S) i=>(R j.val i 0:ℚ))).mulVec) /\
        ∀ f : Mx (Fin d) (Fin d) ℤ->ℝ,avg (fun t=>f (R t)) =
          avg (fun i=>avg (fun j=>f (B i*A j))):=by
    classical
    let E : Fin k × Fin J ≃ Fin (k*J):=finProdFinEquiv
    let R (t : Fin (k*J)):=B (E.symm t).1 * A (E.symm t).2
    refine ⟨R,fun t=>mG (hB _) (hA _),?_,?_⟩
    · intro S hS
      let U:=S.map E.symm.toEmbedding
      have dE : U.card=S.card:=Finset.card_map _
      have h:=od (0:Fin d) e A B (by simpa using mf) hinv U
        (by simpa only [Fintype.card_prod,Fintype.card_fin,dE] using hS)
      intro w w' hww'
      apply h
      funext j
      obtain ⟨t,ht,htj⟩:=Finset.mem_map.mp j.property
      have val:=congrFun hww' ⟨t,ht⟩
      change (∑ i,((B j.val.1*A j.val.2) i 0:ℚ)*w i) =
        ∑ i,((B j.val.1*A j.val.2) i 0:ℚ)*w' i
      change E.symm t=j.val at htj
      rw [← htj]
      exact val
    · intro f
      rw [← kY (fun t : Fin k × Fin J=>f (B t.1*A t.2))]
      simp only [avg,Fintype.card_fin,Fintype.card_prod]
      rw [E.symm.sum_comp (fun t : Fin k × Fin J=>f (B t.1*A t.2))]
  have dv {d : ℕ} [NeZero d] (hd : 2 ≤ d)
      {ι : Type} [Fintype ι] (t : ι->ℚ) (ht : Function.Injective t)
      (dE : 2 * (d-1) < Fintype.card ι) (w : Fin d->ℚ)
      (hz : ∀ j,w 0 * (∑ i : Fin d,(t j)^(2*i.val)) -
        2 * ∑ i : Fin d,w i * (t j)^i.val = 0) : w = 0:=by
    classical
    let A : ℚ[X]:=∑ i : Fin d,monomial (2*i.val) (w 0)
    let B : ℚ[X]:=∑ i : Fin d,monomial i.val (2*w i)
    have degA : A.natDegree ≤ 2*(d-1):=
      natDegree_sum_le_of_forall_le _ _ fun i _=>(natDegree_monomial_le _).trans (by have:=i.isLt; omega)
    have degB : B.natDegree ≤ d-1:=
      natDegree_sum_le_of_forall_le _ _ fun i _=>(natDegree_monomial_le _).trans (by have:=i.isLt; omega)
    have hAB : A = B:=by
      apply sub_eq_zero.mp
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ ht ?_ ?_
      · intro j
        simp only [eval_sub,A,B,eval_finsetSum,eval_monomial,Finset.mul_sum,mul_assoc] at hz ⊢
        simpa [Finset.mul_sum,mul_assoc] using hz j
      · exact lt_of_le_of_lt ((natDegree_sub_le A B).trans (max_le degA (by omega))) dE
    let last : Fin d:=⟨d-1,by omega⟩
    have rM : A.coeff (2*(d-1)) = w 0:=by
      rw [show A = _ from rfl,finsetSum_coeff]
      rw [Finset.sum_eq_single last]
      · simp [last]
      · intro i _ hi
        exact coeff_monomial_of_ne _ (by have : i.val ≠ last.val:=fun h=>hi (Fin.ext h)
                                         dsimp [last] at this; omega)
      · simp
    have tJ : w 0 = 0:=by
      rw [hAB,coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt degB (by omega))] at rM
      exact rM.symm
    have hB : B = 0:=by rw [← hAB]; simp [A,tJ]
    funext j
    have cj:=congrArg (fun p : ℚ[X]=>p.coeff j.val) hB
    change B.coeff j.val = (0:ℚ[X]).coeff j.val at cj
    have cB : B.coeff j.val = 2 * w j:=by
      rw [show B = _ from rfl,finsetSum_coeff,Finset.sum_eq_single j]
      · simp
      · intro i _ hne
        exact coeff_monomial_of_ne _ (fun h=>hne (Fin.ext h.symm))
      · simp
    rw [cB,coeff_zero] at cj
    change w j = 0
    linarith
  have lq {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]
      (u w : ι->R) :
      let D:=∑ i,(u i)^2
      let A : Mx ι ι R:=fun i j=>(if i=j then D else 0) - 2*u i*u j
      ∑ i,((A *ᵥ w) i)^2 = D^2 * ∑ i,(w i)^2:=by
    classical
    dsimp only
    let D:=∑ i,(u i)^2
    let S:=∑ i,u i * w i
    have pE (i : ι) :
        (∑ j,((if i=j then D else 0) - 2*u i*u j)*w j) = D*w i - (2*u i)*S:=by
      simp only [sub_mul,Finset.sum_sub_distrib]
      simp [S,Finset.mul_sum,ite_mul,mul_assoc]
    change ∑ i,(∑ j,((if i=j then D else 0)-2*u i*u j)*w j)^2 = _
    simp_rw [pE]
    calc
      _ = ∑ i,(D^2*(w i)^2 - (4*D*S) * (u i*w i) + (4*S^2) * (u i)^2):=by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _:=by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
          ← Finset.mul_sum]
        change D^2 * _ - (4*D*S)*S + (4*S^2)*D = D^2 * _
        ring
  have fW {d : ℕ} [NeZero d] (hd : 2 ≤ d)
      {ι : Type} [Fintype ι] (t : ι->ℤ) (ht : Function.Injective t) :
      ∃ L : ℕ,0 < L /\ ∃ A : ι->Mx (Fin d) (Fin d) ℤ,
        (∀ s (w : Fin d->ℤ),∑ i,((A s *ᵥ w) i)^2 = (L:ℤ)^2 * ∑ i,(w i)^2) /\
        ∀ S : Fs ι,2*(d-1) < S.card->
          Function.Injective ((Matrix.of fun (s : S) (i : Fin d)=>(A s.val i 0:ℚ)).mulVec):=by
    classical
    let u (s : ι) (i : Fin d):=(t s)^i.val
    let D (s : ι):=∑ i,(u s i)^2
    have hD (s : ι) : 0 < D s:=by
      apply Finset.sum_pos' (fun i _=>sq_nonneg _)
      exact ⟨0,mem_univ _,by simp [u]⟩
    let c (s : ι):=∏ j ∈ Finset.univ.erase s,D j
    have hc (s : ι) : 0 < c s:=Finset.prod_pos fun j _=>hD j
    let Z:=∏ s,D s
    have hZ : 0 < Z:=Finset.prod_pos fun s _=>hD s
    have hcD (s : ι) : c s * D s = Z:=Finset.prod_erase_mul _ _ (mem_univ s)
    let A (s : ι) : Mx (Fin d) (Fin d) ℤ:=Matrix.of fun i j=>
      c s * ((if i = j then D s else 0) - 2*u s i*u s j)
    have pD : (Z.toNat : ℤ) = Z:=Int.toNat_of_nonneg hZ.le
    refine ⟨Z.toNat,by omega,A,?_,?_⟩
    · intro s w
      have hh:=lq (u s) w
      let A' : Mx (Fin d) (Fin d) ℤ:=fun i j=>(if i=j then D s else 0) - 2*u s i*u s j
      change ∑ i,((A' *ᵥ w) i)^2 = (D s)^2 * ∑ i,(w i)^2 at hh
      have pE (i : Fin d) : (A s *ᵥ w) i = c s * ((A' *ᵥ w) i):=by
        simp only [A,A',Matrix.mulVec,dotProduct,Matrix.of_apply,Finset.mul_sum,mul_assoc]
      simp only [pE,mul_pow]
      rw [← Finset.mul_sum,hh,pD,← mul_assoc,← mul_pow,hcD]
    · intro S hS
      let M : Mx S (Fin d) ℚ:=Matrix.of fun s i=>(A s.val i 0:ℚ)
      change Function.Injective M.mulVec
      change Function.Injective M.toLin'
      apply LinearMap.ker_eq_bot.mp
      rw [LinearMap.ker_eq_bot']
      intro w hw
      refine dv hd (fun s : S=>(t s.val:ℚ)) ?_ (by simpa using hS) w ?_
      · intro a b hab
        change (t a.val:ℚ) = t b.val at hab
        exact Subtype.ext (ht (by exact_mod_cast hab))
      · intro j
        have e:=congrFun hw j
        change (∑ i,(A j.val i 0:ℚ) * w i) = 0 at e
        have hcq : (c j.val:ℚ) ≠ 0:=by exact_mod_cast (hc j.val).ne'
        have hr (i : Fin d) : (A j.val i 0:ℚ) =
            (c j.val:ℚ) * ((if i=0 then (D j.val:ℚ) else 0) - 2*(t j.val:ℚ)^i.val):=by
          by_cases he : i=0 <;> simp [A,u,he]
        simp_rw [hr,mul_assoc] at e
        rw [← Finset.mul_sum] at e
        have e':=(mul_eq_zero.mp e).resolve_left hcq
        have hDq : (D j.val:ℚ) = ∑ i : Fin d,(t j.val:ℚ)^(2*i.val):=by
          simp only [D,u,Int.cast_sum,Int.cast_pow]
          apply Finset.sum_congr rfl
          intro i _
          rw [← pow_mul,Nat.mul_comm]
        simp only [sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',
          Finset.mem_univ,if_true] at e'
        rw [← hDq,mul_comm (w 0)]
        convert e' using 2
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
  have oM {I J : Type} [Fintype I] [Fintype J]
      [DecidableEq I] [DecidableEq J] (A : Mx J I ℤ)
      (hinj : Function.Injective (A.map (Int.castRingHom ℚ)).mulVec) :
      ∃ C : ℝ,0 ≤ C /\ ∀ (u : I->ℝ) (δ : ℝ),0 ≤ δ->
        (∀ j,(∑ i,(A j i:ℝ)*u i)^2 ≤ δ)->sqR u ≤ C*δ:=by
    classical
    obtain ⟨D,hD,B,hB⟩:=cn A hinj
    let N:=∑ i,∑ j,(B i j:ℝ)^2
    have hN : 0 ≤ N:=by dsimp [N]; positivity
    refine ⟨N * (Fintype.card J : ℝ),by positivity,?_⟩
    intro u δ _ hδ
    let y (j : J):=∑ i,(A j i:ℝ)*u i
    have hy : ∑ j,y j ^ 2 ≤ (Fintype.card J:ℝ)*δ:=by
      simpa using Finset.sum_le_sum (s:=univ) (fun j _=>hδ j)
    have hD' : (1:ℝ) ≤ D:=by exact_mod_cast hD
    have one (i : I) : (u i)^2 ≤ (∑ j,(B i j:ℝ)^2)*((Fintype.card J:ℝ)*δ):=by
      have cs:=sum_mul_sq_le_sq_mul_sq univ (fun j=>(B i j:ℝ)) y
      change (∑ j,(B i j:ℝ)*∑ i,(A j i:ℝ)*u i)^2 ≤ _ at cs
      rw [hB,mul_pow] at cs
      calc
        (u i)^2 ≤ (D:ℝ)^2 * (u i)^2:=by
          exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith)
        _ ≤ _:=cs
        _ ≤ _:=mul_le_mul_of_nonneg_left hy (by positivity)
    simpa [sqR,N,← Finset.sum_mul,mul_assoc] using Finset.sum_le_sum (s:=univ) (fun i _=>one i)
  have gG {I J : Type} [Fintype I] [Fintype J]
      [DecidableEq I] [DecidableEq J] (A : Mx J I ℤ) (b : ℝ)
      (mf : ∀ S : Fs J,b < S.card->
        Function.Injective (Matrix.of (fun (j : S) i=>(A j.val i:ℚ))).mulVec) :
      ∃ κ : ℝ,0 < κ /\ ∀ u : I->ℝ,0 < sqR u->
        ((univ.filter (fun j=>(∑ i,(A j i:ℝ)*u i)^2 ≤ κ*sqR u)).card:ℝ) ≤ b:=by
    classical
    let K:={S : Fs J // b < S.card}
    have get (k : K):=oM (Matrix.of (fun (j : k.val) i=>A j.val i))
      (mf k.val k.property)
    choose C hC hc using get
    let M:=1+∑ k,C k
    have hM : 0 < M:=by
      dsimp [M]
      linarith [sum_nonneg (s:=univ) (fun k _=>hC k)]
    refine ⟨M⁻¹,inv_pos.mpr hM,?_⟩
    intro u hu
    let S:=univ.filter (fun j=>(∑ i,(A j i:ℝ)*u i)^2 ≤ M⁻¹*sqR u)
    change (S.card:ℝ) ≤ b
    by_contra! big
    let k : K:=⟨S,big⟩
    have bC (j : k.val) : (∑ i,(A j.val i:ℝ)*u i)^2 ≤ M⁻¹*sqR u:=
      (mem_filter.mp j.property).2
    have sC:=hc k u (M⁻¹*sqR u) (by positivity) bC
    have less : C k < M:=by
      have:=single_le_sum (s:=univ) (f:=C) (fun l _=>hC l) (mem_univ k)
      dsimp [M]
      linarith
    have coef : C k * M⁻¹ < 1:=by rwa [← div_eq_mul_inv,div_lt_one hM]
    linarith only [mul_lt_mul_of_pos_right coef hu,show sqR u ≤ (C k * M⁻¹)*sqR u by simpa [mul_assoc] using sC]
  have kG (d : ℕ) (hd : 3 ≤ d) (t : ℝ) : |aj d t| ≤ 1:=by
    let a:=((d:ℝ)-3)/2
    let w (u:ℝ):=(1-u^2)^a
    have ha : 0 ≤ a:=by
      dsimp [a]
      have hd' : (3:ℝ) ≤ d:=by exact_mod_cast hd
      linarith
    have wc : Continuous w:=(Real.continuous_rpow_const ha).comp (show Continuous (fun u:ℝ=>1-u^2) by fun_prop)
    have cc : Continuous (fun u=>Real.cos (2*Real.pi*t*u)*w u):=by fun_prop
    have oZ : 0 < ∫ u in (-1:ℝ)..1,w u:=by
      apply intervalIntegral.intervalIntegral_pos_of_pos_on (wc.intervalIntegrable _ _)
      · intro u hu
        apply Real.rpow_pos_of_pos
        nlinarith [mul_pos (sub_pos.mpr hu.2) (show 0 < u+1 by linarith [hu.1])]
      · norm_num
    have non (u : ℝ) (hu : u ∈ Set.Icc (-1:ℝ) 1) : 0 ≤ w u:=by
      apply Real.rpow_nonneg
      nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0 ≤ u+1 by linarith [hu.1])]
    change |(∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*w u)/(∫ u in (-1:ℝ)..1,w u)| ≤ 1
    rw [abs_div,abs_of_pos oZ,div_le_one oZ,abs_le]
    constructor
    · rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_mono_on (by norm_num) (wc.neg.intervalIntegrable _ _) (cc.intervalIntegrable _ _)
      intro u hu
      change -w u ≤ _
      nlinarith only [mul_le_mul_of_nonneg_right (Real.neg_one_le_cos (2*Real.pi*t*u)) (non u hu)]
    · apply intervalIntegral.integral_mono_on (by norm_num) (cc.intervalIntegrable _ _) (wc.intervalIntegrable _ _)
      intro u hu
      exact mul_le_of_le_one_left (non u hu) (Real.cos_le_one _)
  have eG {ι : Type} (d : ℕ) (hd : 3 ≤ d) (W : Fs ι)
      (L : ι->ℝ) (hL : ∀ w ∈ W,0 < L w) (e : ℝ) (he : 0 < e) :
      ∃ D : ℝ,0 ≤ D /\ ∀ t,D ≤ t->∀ w ∈ W,|aj d (L w*t)| ≤ e:=by
    have ha : 0 ≤ ((d:ℝ)-3)/2:=by
      have hd' : (3:ℝ) ≤ d:=by exact_mod_cast hd
      linarith
    have hc:=(Real.continuous_rpow_const ha).comp (show Continuous (fun u : ℝ=>1-u^2) by fun_prop)
    have ht : Tendsto (aj d) atTop (𝓝 0):=by
      dsimp only [aj]
      simpa using (OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H3_R1.decay _ hc).div_const
        (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))
    have ow (w : ι) (hw : w ∈ W) : ∀ᶠ t : ℝ in atTop,|aj d (L w*t)| ≤ e:=by
      have h:=(ht.comp (tendsto_id.const_mul_atTop (hL w hw))).norm
      simpa [Function.comp_def,Real.norm_eq_abs] using h.eventually_le_const (by simpa using he : ‖(0:ℝ)‖ < e)
    obtain ⟨D,hD⟩:=Filter.eventually_atTop.1 ((Finset.eventually_all W).mpr ow)
    exact ⟨max 0 D,le_max_left _ _,fun t ht=>hD t ((le_max_right _ _).trans ht)⟩
  have gW {n J : ℕ} (hJ : 0 < J)
      (R : Fin J->Mx (Fin (4+n)) (Fin (4+n)) ℤ)
      (W : Fs (Fin (4+n)->ℤ)) (hW : ∀ w ∈ W,as w ≠ 0)
      (e : ℝ) (he : 0 < e)
      (mf : ∀ S : Fs (Fin J),e*J < S.card->
        Function.Injective (Matrix.of (fun (j : S) i=>
          ((R j.val i (finSumFinEquiv (Sum.inl (0:Fin 4)))):ℚ))).mulVec) :
      ∃ T : ℝ,0 < T /\ ∀ u : Fin (4+n)->ℝ,T ≤ sqR u->∀ w ∈ W,
        |avg (fun j=>ai w (aF (R j) u))| ≤ 2*e:=by
    classical
    let A:=Matrix.of (fun (j:Fin J) i=>R j i (finSumFinEquiv (Sum.inl (0:Fin 4))))
    obtain ⟨κ,hκ,hsparse⟩:=gG A (e*J) mf
    have hL (w : Fin (4+n)->ℤ) (hw : w ∈ W) : 0 < ak (as w):=by
      apply Real.sqrt_pos.mpr
      apply Finset.sum_pos'
      · exact fun i _=>sq_nonneg _
      · obtain ⟨i,hi⟩:=Function.ne_iff.mp (hW w hw)
        exact ⟨i,mem_univ _,sq_pos_of_ne_zero (by change ((as w i : ℤ):ℝ) ≠ 0; exact_mod_cast (show as w i ≠ 0 from hi))⟩
    obtain ⟨D,hD,far⟩:=eG 4 (by decide) W (fun w=>ak (as w)) hL e he
    refine ⟨D^2/κ+1,by positivity,?_⟩
    intro u hu w hw
    let B:=univ.filter (fun j=>(∑ i,(A j i:ℝ)*u i)^2 ≤ κ*sqR u)
    have hq : 0 < sqR u:=lt_of_lt_of_le (by positivity) hu
    have hb : (B.card:ℝ) ≤ e*J:=hsparse u hq
    have : Nonempty (Fin J):=⟨⟨0,hJ⟩⟩
    apply kb B e he.le _ _ _ (by simpa using hb)
    · intro j
      dsimp only [ai]
      rw [abs_mul]
      exact mul_le_one₀ (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩) (abs_nonneg _)
        (kG 4 (by decide) _)
    · intro j hj
      have hp : κ*sqR u < (∑ i,(A j i:ℝ)*u i)^2:=by
        simpa only [B,mem_filter,Finset.mem_univ,true_and,not_le] using hj
      have hfirst : (∑ i,(A j i:ℝ)*u i)^2 ≤ sqR (as (aF (R j) u)):=by
        exact single_le_sum (s:=univ) (f:=fun r:Fin 4=>(as (aF (R j) u) r)^2)
          (fun r _=>sq_nonneg _) (mem_univ 0)
      have hrad : D ≤ Real.sqrt (sqR (as (aF (R j) u))):=by
        apply Real.le_sqrt_of_sq_le
        have h1 : D^2/κ ≤ sqR u:=by linarith
        have h2:=(div_le_iff₀ hκ).mp h1
        linarith
      dsimp only [ai]
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)).trans
        (far _ hrad w hw)
  let ct : Prop:=∀ n : ℕ,0 < n->∀ L J : ℕ,0 < L->0 < J->
      ∀ A : Fin J->Mx (Fin (4+n)) (Fin (4+n)) ℤ,(∀ l,sim L (A l))->
      ∀ W : Fs (Fin (4+n)->ℤ),∀ T e : ℝ,0 < T->0 < e->
      ∃ (k : ℕ) (H : Fin k->Matrix.unitaryGroup (Fin (4+n)) ℝ),0 < k /\
        (∀ i s t,∃ q : ℚ,(H i).val s t=(q:ℝ)) /\
        ∀ u : Fin (4+n)->ℝ,sqR u ≤ T->∀ w ∈ W,
          |avg (fun i=>avg (fun l=>ai w (aF (A l) ((H i).val.transpose *ᵥ u)))) -
           aj (4+n) (ak w*(L*Real.sqrt (sqR u)))| ≤ e
  have kV (bounded : ct) : Design:=by
    classical
    intro n hn W hw ε hε
    let e:=ε/4
    have he : 0 < e:=by dsimp [e]; positivity
    obtain ⟨J,hJ⟩:=exists_nat_gt ((2*(4+n-1):ℕ)/e)
    have nump : (0:ℝ) < ((2*(4+n-1):ℕ):ℝ):=by exact_mod_cast (show 0 < 2*(4+n-1) by omega)
    have jR : 0 < (J:ℝ):=(div_pos nump he).trans hJ
    have sA : 0 < J:=by exact_mod_cast jR
    have : NeZero J:=⟨sA.ne'⟩
    obtain ⟨L,hL,A,fh,hrank⟩:=fW (d:=4+n) (by omega)
      (fun i : Fin J=>(i.val:ℤ)) (fun i j h=>Fin.ext (by change (i.val:ℤ) = (j.val:ℤ) at h; exact_mod_cast h))
    have fh' (l : Fin J) : sim L (A l):=fun w=>by exact_mod_cast fh l w
    have mf (S : Fs (Fin J)) (hs : e*J < S.card) :
        Function.Injective (Matrix.of (fun (j : S) i=>
          ((A j.val i (0:Fin (4+n))):ℚ))).mulVec:=by
      apply hrank
      have lo:=(div_lt_iff₀ he).mp hJ
      exact_mod_cast (show ((2*(4+n-1):ℕ):ℝ)<S.card by linarith)
    have f0 : finSumFinEquiv (Sum.inl (0:Fin 4)) = (0:Fin (4+n)):=Fin.ext rfl
    obtain ⟨T₀,hT₀,jZ⟩:=gW sA A W hw e he (by simpa only [f0] using mf)
    have wpos (w : Fin (4+n)->ℤ) (h : w ∈ W) : 0 < ak w:=by
      obtain ⟨i,hi⟩:=Function.ne_iff.mp (hw w h)
      apply Real.sqrt_pos.mpr
      apply Finset.sum_pos' (fun i _=>sq_nonneg _)
      refine ⟨finSumFinEquiv (Sum.inl i),mem_univ _,sq_pos_of_ne_zero ?_⟩
      change (w (finSumFinEquiv (Sum.inl i)):ℝ) ≠ 0
      exact_mod_cast (show w (finSumFinEquiv (Sum.inl i))≠0 from hi)
    obtain ⟨D,hD,decay⟩:=eG (4+n) (by omega) W ak wpos e he
    let T:=max T₀ (D^2)
    have hTp : 0 < T:=hT₀.trans_le (le_max_left _ _)
    obtain ⟨k,H,hk,hRat,compact⟩:=bounded n hn L J hL sA A fh' W T e hTp he
    have : NeZero k:=⟨hk.ne'⟩
    obtain ⟨M,hM,B,hEnt,hB,hinv⟩:=bM H hRat
    obtain ⟨R,ed,hrank',heq⟩:=mc L M e A B fh' hB mf hinv
    refine ⟨M*L,k*J,R,Nat.mul_pos hM hL,Nat.mul_pos hk sA,ed,?_,?_⟩
    · intro S hS
      rw [f0]
      apply hrank'
      have hp : 0 ≤ ((k*J:ℕ):ℝ):=by positivity
      have eε : e ≤ ε:=by dsimp [e]; linarith
      exact (mul_le_mul_of_nonneg_right eε hp).trans_lt hS
    intro u w lt
    let v (s : Fin (4+n)):=(M:ℝ)*u s
    have tO (i : Fin k) : aF (B i) u = (H i).val.transpose *ᵥ v:=
      gH M _ _ (hEnt i) u
    have rad : (M*L:ℕ)*Real.sqrt (sqR u) = (L:ℝ)*Real.sqrt (sqR v):=by
      change ((M*L:ℕ):ℝ)*_ = (L:ℝ)*Real.sqrt (sqR (fun s=>(M:ℝ)*u s))
      rw [qc,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)]
      push_cast
      ring
    rw [heq (fun C=>ai w (aF C u)),rad]
    simp only [oc,tO]
    by_cases lA : sqR v ≤ T
    · have h:=compact v lA w lt
      exact h.trans (by dsimp [e]; linarith)
    · have ri : T ≤ sqR v:=le_of_not_ge lA
      have hq : T₀ ≤ sqR v:=(le_max_left _ _).trans ri
      have rN:=gZ (fun i : Fin k=>avg (fun l=>ai w (aF (A l) ((H i).val.transpose *ᵥ v)))) (2*e)
        (fun i=>jZ _ (by rwa [ke]) w lt)
      have hdsq : D^2 ≤ sqR v:=(le_max_right _ _).trans ri
      have uc : D ≤ Real.sqrt (sqR v):=Real.le_sqrt_of_sq_le hdsq
      have hLR : (1:ℝ) ≤ L:=by exact_mod_cast hL
      have tX:=uc.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hLR)
      have rm:=decay _ tX w lt
      refine (abs_sub _ _).trans ?_
      dsimp only [e] at rN rm
      linarith only [rN,rm,hε]
  exact kV integralEstimate
end
open Finset Matrix MeasureTheory Set Filter
open scoped Classical Topology
end Davies704ShellR2.Design
open Finset Matrix
namespace OMA.DaviesDirectRotation
def H1 : Prop:=
  let au {I : Type} [Fintype I] (w : I->ℤ) (θ : I->ℝ) : ℝ:=
    2*Real.pi*∑ i,(w i:ℝ)*θ i
  let aB {I : Type} [Fintype I] (w : I->ℤ) (θ : I->ℝ) : ℝ:=
    Real.cos (au w θ)
  let avg {I : Type} [Fintype I] (f : I->ℝ) : ℝ:=
    (1/(Fintype.card I:ℝ))*∑ i,f i
  let sqR {I : Type} [Fintype I] (u : I->ℝ) : ℝ:=∑ i,(u i)^2
  let jp:=Qt ℤ
  let jj:=Quaternion.equivProd ℤ
  let quatShell (N : ℕ) : Fs jp:=
    let I:=Finset.Icc (-(N:ℤ)) (N:ℤ)
    ((I ×ˢ (I ×ˢ (I ×ˢ I))).map jj.symm.toEmbedding).filter (fun q=>Quaternion.normSq q=N)
  let mx (q : Qt ℤ) : Fin 4->ℤ:=![q.re,q.imI,q.imJ,q.imK]
  let aA (p : ℕ):=↥(quatShell (p^2))
  let kc (p : ℕ) (θ : Fin 4->ℝ) : ℝ:=
    avg (fun z : aA p=>aB (mx z.val) θ)
  ∀ (e : ℝ),0 < e->∃ (q : ℕ) (C : ℝ),0 < q /\ 0 < C /\
      ∃ P : ℕ,∀ p : ℕ,P ≤ p->p.Prime->2 < p->∀ θ : Fin 4->ℝ,
      (∀ z : Fin 4->ℤ,(C/p)^2 ≤ sqR (fun i=>θ i-(z i:ℝ)/q))->|kc p θ| ≤ e
def H2 : Prop:=
  let sq (u : Fin 4->ℝ):=∑ j,(u j)^2
  let db (r : ℝ):=
    (∫ x in (-1:ℝ)..1,Real.cos (2*Real.pi*r*x)*(1-x^2)^(((4:ℝ)-3)/2)) /
    (∫ x in (-1:ℝ)..1,(1-x^2)^(((4:ℝ)-3)/2))
  ∀ T e : ℝ,0 < T->0 < e->∃ n : ℕ,0 < n /\
    ∃ O : Fin n->Matrix.unitaryGroup (Fin 4) ℝ,
      (∀ i k j,∃ q : ℚ,(O i).val k j = (q:ℝ)) /\
      ∀ u v : Fin 4->ℝ,sq u ≤ T->sq v = 1->
        |(n:ℝ)⁻¹ * ∑ i,Real.cos (2*Real.pi*(∑ k,u k * ((O i).val *ᵥ v) k)) -
          db (Real.sqrt (sq u))| ≤ e
end OMA.DaviesDirectRotation
namespace OMA.DaviesDirectRotation
open Finset Matrix MeasureTheory Set Filter
open scoped Classical Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 24000000 in
theorem main : H1->H2->OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H3_R1.H2:=by
  classical
  intro minor cubature
  let jo:=Fin 4->ℝ
  let dI:=Fin 4->ℤ
  let bB (u : jo) : ℝ:=∑ i,(u i)^2
  let db (r : ℝ) : ℝ:=
    (∫ x in (-1:ℝ)..1,Real.cos (2*Real.pi*r*x) * (1-x^2)^(((4:ℝ)-3)/2)) /
    (∫ x in (-1:ℝ)..1,(1-x^2)^(((4:ℝ)-3)/2))
  let fM (v : dI) (θ : jo) : ℝ:=
    Real.cos (2*Real.pi*∑ j,(v j:ℝ)*θ j)
  let aV {I : Type} [Fintype I] (v : I->dI) (θ : jo) : ℝ:=
    (1/(Fintype.card I:ℝ))*∑ i,fM (v i) θ
  let cI {I : Type} (r : ℕ) (v : I->dI) : Prop:=
    ∀ i,∑ j,(v i j)^2 = (r:ℤ)^2
  let kU (q : ℕ) (C : ℝ) (r : ℕ) (θ : jo) : Prop:=
    ∀ z : dI,(C/(r:ℝ))^2 ≤ bB (fun i=>θ i - (z i:ℝ)/q)
  let nq : Prop:=∀ e : ℝ,0 < e->
    ∃ (q : ℕ) (C : ℝ),0 < q /\ 0 < C /\ ∀ M : ℝ,
      ∃ (r N : ℕ) (x : Fin N->dI),
        M < r /\ 0 < r /\ 0 < N /\ cI r x /\
        ∀ θ,kU q C r θ->|aV x θ| ≤ e
  let lV : Prop:=∀ e : ℝ,0 < e->
    ∃ (q : ℕ) (C : ℝ),0 < q /\ 0 < C /\ ∀ T M : ℝ,
      ∃ (r N : ℕ) (x : Fin N->dI),
        M < r /\ 0 < r /\ 0 < N /\ cI r x /\
        (∀ u : jo,bB u ≤ T->
          |aV x (fun k=>u k/(r:ℝ)) - db (Real.sqrt (bB u))| ≤ e) /\
        ∀ θ,kU q C r θ->|aV x θ| ≤ e
  have ko (hs : lV) :
      OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H3_R1.H2:=by
    classical
    have sk:=Davies704ShellR2.Design.finite_design_of_bounded Davies704ShellR2.Design.bounded_angular
    let aQ (x : Fin 4->ℤ) : Mx (Fin 4) (Fin 4) ℤ:=
      !![x 0,-x 1,-x 2,-x 3;
         x 1,x 0,-x 3,x 2;
         x 2,x 3,x 0,-x 1;
         x 3,-x 2,x 1,x 0]
    have qJ (x w : Fin 4->ℤ) :
        (∑ i,((aQ x *ᵥ w) i)^2) = (∑ i,(x i)^2)*(∑ i,(w i)^2):=by
      simp [aQ,Matrix.mulVec,dotProduct,Fin.sum_univ_four]
      ring
    let eP (n p : ℕ) (x : Fin 4->ℤ) : Mx (Fin 4 ⊕ Fin n) (Fin 4 ⊕ Fin n) ℤ:=
      Matrix.fromBlocks (aQ x) 0 0 (Matrix.diagonal (fun _=>(p:ℤ)))
    let bz (n p : ℕ) (x : Fin 4->ℤ) : Mx (Fin (4+n)) (Fin (4+n)) ℤ:=
      (eP n p x).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
    have qF (n p : ℕ) (x : Fin 4->ℤ)
        (hn : (∑ i,(x i)^2)=(p:ℤ)^2) (w : Fin 4 ⊕ Fin n->ℤ) :
        (∑ i,((eP n p x *ᵥ w) i)^2) = (p:ℤ)^2*(∑ i,(w i)^2):=by
      dsimp only [eP]
      rw [Matrix.fromBlocks_mulVec]
      simp only [zero_mulVec,add_zero,zero_add,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
        Matrix.mulVec_diagonal,mul_pow,← Finset.mul_sum,qJ,hn,mul_add]
      rfl
    have mL (n p : ℕ) (x : Fin 4->ℤ)
        (hn : (∑ i,(x i)^2)=(p:ℤ)^2) (w : Fin (4+n)->ℤ) :
        (∑ i,(((bz n p x *ᵥ w) i:ℤ):ℝ)^2) =
          (p:ℝ)^2*(∑ i,(w i:ℝ)^2):=by
      suffices h : (∑ i,((bz n p x *ᵥ w) i)^2) = (p:ℤ)^2*(∑ i,(w i)^2) by
        exact_mod_cast h
      dsimp only [bz]
      rw [Matrix.submatrix_mulVec_equiv]
      have a:=qF n p x hn (w ∘ finSumFinEquiv)
      calc
        _ = ∑ i,((eP n p x *ᵥ (w ∘ finSumFinEquiv)) i)^2:=
          finSumFinEquiv.symm.sum_comp _
        _ = _:=a.trans (congrArg (fun z : ℤ=>(p:ℤ)^2*z) (finSumFinEquiv.sum_comp (fun i=>(w i)^2)))
    have ml {ι : Type} [Fintype ι] (A : Mx ι ι ℤ)
        (w : ι->ℤ) (θ : ι->ℝ) :
        ∑ i,((A *ᵥ w) i:ℝ)*θ i = ∑ j,(w j:ℝ)*(∑ i,(A i j:ℝ)*θ i):=by
      simp only [Matrix.mulVec,dotProduct,Int.cast_sum,Int.cast_mul,sum_mul,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro i _
      ring
    let as {R : Type} {n : ℕ} (v : Fin (4+n)->R) (i : Fin 4) : R:=
      v (finSumFinEquiv (Sum.inl i))
    let aG {R : Type} {n : ℕ} (v : Fin (4+n)->R) (i : Fin n) : R:=
      v (finSumFinEquiv (Sum.inr i))
    let au {I : Type} [Fintype I] (w : I->ℤ) (θ : I->ℝ) : ℝ:=
      2*Real.pi*∑ i,(w i:ℝ)*θ i
    let aB {I : Type} [Fintype I] (w : I->ℤ) (θ : I->ℝ) : ℝ:=
      Real.cos (au w θ)
    have oa (n p : ℕ) (x : Fin 4->ℤ) (w : Fin (4+n)->ℤ) (θ : Fin (4+n)->ℝ) :
        au (bz n p x *ᵥ w) θ =
          au (aQ x *ᵥ as w) (as θ) + p*au (aG w) (aG θ):=by
      dsimp only [au]
      dsimp only [bz]
      rw [Matrix.submatrix_mulVec_equiv]
      simp only [Equiv.symm_symm,Function.comp_apply]
      rw [← finSumFinEquiv.sum_comp (fun i : Fin (4+n)=>
        (((eP n p x *ᵥ (w ∘ finSumFinEquiv)) (finSumFinEquiv.symm i)):ℝ)*θ i)]
      simp only [Equiv.symm_apply_apply,Fintype.sum_sum_type,eP,Matrix.fromBlocks_mulVec,
        zero_mulVec,add_zero,zero_add,Sum.elim_inl,Sum.elim_inr,Matrix.mulVec_diagonal,
        Int.cast_mul,Int.cast_natCast,Function.comp_apply,as,aG]
      change _ = 2 * Real.pi * (∑ i,((aQ x *ᵥ ((w ∘ finSumFinEquiv) ∘ Sum.inl)) i:ℝ) * θ (finSumFinEquiv (Sum.inl i))) + _
      simp_rw [mul_assoc (p:ℝ),← mul_sum]
      ring
    have ob (x : Fin 4->ℤ) : aQ (-x) = -aQ x:=by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [aQ]
    have lO {I : Type} [Fintype I] (w : I->ℤ) (θ : I->ℝ) :
        au (-w) θ = -au w θ:=by simp [au]
    have nw (n p : ℕ) (x : Fin 4->ℤ) (w : Fin (4+n)->ℤ) (θ : Fin (4+n)->ℝ) :
        aB (bz n p x *ᵥ w) θ + aB (bz n p (-x) *ᵥ w) θ =
        2 * aB (aQ x *ᵥ as w) (as θ) *
          Real.cos (p*au (aG w) (aG θ)):=by
      simp only [aB,oa,ob,Matrix.neg_mulVec,lO,Real.cos_add,
        Real.cos_neg,Real.sin_neg]
      ring
    have iv {I α : Type} [Fintype I] [Fintype α] [Nonempty α]
        (p : ℕ) (A : α->Mx I I ℤ)
        (norm : ∀ a (w : I->ℤ),(∑ i,((A a *ᵥ w) i:ℝ)^2) = (p:ℝ)^2*(∑ i,(w i:ℝ)^2)) :
        ∃ (j : ℕ) (G : Fin j->Mx I I ℤ) (neg : Fin j->Fin j),0 < j /\
          Function.Involutive neg /\ (∀ i,G (neg i) = -(G i)) /\
          (∀ i (w : I->ℤ),(∑ t,((G i *ᵥ w) t:ℝ)^2) = (p:ℝ)^2*(∑ t,(w t:ℝ)^2)) /\
          ∀ (w : I->ℤ) (θ : I->ℝ),
            (1/(j:ℝ))*(∑ i,aB (G i *ᵥ w) θ) =
            (1/(Fintype.card α:ℝ))*(∑ a,aB (A a *ᵥ w) θ):=by
      classical
      let e:=(Fintype.equivFin (α ⊕ α)).symm
      let f : α ⊕ α->Mx I I ℤ:=Sum.elim A (fun a=>-A a)
      let neg (i : Fin (Fintype.card (α ⊕ α))):=e.symm ((e i).swap)
      refine ⟨_,fun i=>f (e i),neg,Fintype.card_pos,?_,?_,?_,?_⟩
      · intro i
        simp [neg]
      · intro i
        dsimp [neg]
        rw [Equiv.apply_symm_apply]
        cases e i <;> simp [f]
      · intro i w
        change (∑ t,((f (e i) *ᵥ w) t:ℝ)^2) = _
        rcases h : e i with a|a
        · exact norm a w
        · simpa [f,Matrix.neg_mulVec] using norm a w
      · intro w θ
        rw [e.sum_comp (fun v=>aB (f v *ᵥ w) θ)]
        simp only [Fintype.card_sum,Fintype.sum_sum_type,f,Sum.elim_inl,Sum.elim_inr,
          Matrix.neg_mulVec,aB,lO,Real.cos_neg,Nat.cast_add]
        have nz : (Fintype.card α:ℝ) ≠ 0:=by positivity
        field_simp
    let avg {I : Type} [Fintype I] (f : I->ℝ) : ℝ:=
      (1/(Fintype.card I:ℝ))*∑ i,f i
    let aF {I : Type} [Fintype I] (A : Mx I I ℤ) (θ : I->ℝ) (j : I) : ℝ:=
      ∑ i,(A i j:ℝ)*θ i
    let sim {I : Type} [Fintype I] (p : ℕ) (A : Mx I I ℤ) : Prop:=
      ∀ w : I->ℤ,(∑ i,((A *ᵥ w) i:ℝ)^2) = (p:ℝ)^2*(∑ i,(w i:ℝ)^2)
    have mG {I : Type} [Fintype I] {p q : ℕ} {A B : Mx I I ℤ}
        (hA : sim p A) (hB : sim q B) : sim (p*q) (A*B):=by
      intro w
      rw [← Matrix.mulVec_mulVec,hA,hB,Nat.cast_mul,mul_pow,mul_assoc]
    have eZ {I : Type} [Fintype I] (A : Mx I I ℤ) (w : I->ℤ) (θ : I->ℝ) :
        aB (A *ᵥ w) θ = aB w (aF A θ):=by
      simp only [aB,au,aF,ml]
    have kY {I J : Type} [Fintype I] [Fintype J] (f : I × J->ℝ) :
        avg f = avg (fun i=>avg (fun j=>f (i,j))):=by
      simp only [avg,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,← mul_sum]
      ring
    have gZ {I : Type} [Fintype I] [Nonempty I] (f : I->ℝ) (a : ℝ)
        (h : ∀ i,|f i| ≤ a) : |avg f| ≤ a:=by
      have hp : (0:ℝ) < Fintype.card I:=by positivity
      dsimp only [avg]
      rw [abs_mul,abs_of_pos (one_div_pos.mpr hp),one_div,← div_eq_inv_mul,div_le_iff₀ hp]
      calc
        _ ≤ ∑ i,|f i|:=Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : I,a:=sum_le_sum (fun i _=>h i)
        _ = _:=by simp [mul_comm]
    have mI {ι κ : Type} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
        (n h p : ℕ) (R : ι->Mx (Fin (4+n)) (Fin (4+n)) ℤ) (x : κ->Fin 4->ℤ)
        (hR : ∀ i,sim h (R i)) (hx : ∀ j,(∑ s,(x j s)^2)=(p:ℤ)^2) :
        ∃ (j : ℕ) (G : Fin j->Mx (Fin (4+n)) (Fin (4+n)) ℤ) (neg : Fin j->Fin j),
          0 < j /\ Function.Involutive neg /\ (∀ i,G (neg i) = -(G i)) /\ (∀ i,sim (h*p) (G i)) /\
          ∀ (w : Fin (4+n)->ℤ) (θ : Fin (4+n)->ℝ),
            avg (fun i=>aB (G i *ᵥ w) θ) =
              avg (fun i=>(Real.cos (p*au (aG w) (aG (aF (R i) θ)))) *
                avg (fun j=>aB (aQ (x j) *ᵥ as w) (as (aF (R i) θ)))):=by
      classical
      let M (a : ι × κ × Bool):=R a.1 * bz n p (if a.2.2 then -(x a.2.1) else x a.2.1)
      have hn (a : ι × κ × Bool) : sim (h*p) (M a):=by
        apply mG (hR a.1)
        apply mL
        split <;> simpa using hx a.2.1
      obtain ⟨j,G,neg,hj,inv,hs,ed,he⟩:=iv (h*p) M hn
      refine ⟨j,G,neg,hj,inv,hs,ed,?_⟩
      intro w θ
      change (1/(Fintype.card (Fin j):ℝ))*_ = _
      rw [Fintype.card_fin,he]
      change avg (fun i=>aB (M i *ᵥ w) θ) = _
      rw [kY]
      congr 1
      funext i
      rw [kY]
      have tP (k : κ) :
          avg (fun z : Bool=>aB (M (i,k,z) *ᵥ w) θ) =
          Real.cos (p*au (aG w) (aG (aF (R i) θ))) *
            aB (aQ (x k) *ᵥ as w) (as (aF (R i) θ)):=by
        dsimp only [avg]
        rw [Fintype.card_bool,Fintype.sum_bool]
        change (1/(2:ℝ))*(aB ((R i*bz n p (-(x k))) *ᵥ w) θ +
          aB ((R i*bz n p (x k)) *ᵥ w) θ) = _
        rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,eZ (R i),eZ (R i)]
        have h:=nw n p (x k) w (aF (R i) θ)
        linarith only [h]
      simp_rw [tP]
      simp only [avg,← Finset.mul_sum]
      ring
    let sqR {I : Type} [Fintype I] (u : I->ℝ) : ℝ:=∑ i,(u i)^2
    let ak {I : Type} [Fintype I] (w : I->ℤ) : ℝ:=
      Real.sqrt (sqR (fun i=>(w i:ℝ)))
    have jz {I : Type} [Fintype I] (w z : I->ℤ) (θ : I->ℝ) :
        aB w (fun i=>θ i-(z i:ℝ)) = aB w θ:=by
      let k : ℤ:=∑ i,w i*z i
      have h : au w (fun i=>θ i-(z i:ℝ)) = au w θ - (k:ℝ)*(2*Real.pi):=by
        simp only [k,au,mul_sub,sum_sub_distrib,Int.cast_sum,Int.cast_mul]
        ring
      dsimp only [aB]
      rw [h,Real.cos_sub_int_mul_two_pi]
    have sz {I : Type} [Fintype I] (f g : I->ℝ) :
        avg f - avg g = avg (fun i=>f i-g i):=by simp [avg,sum_sub_distrib,mul_sub]
    have kb {I : Type} [Fintype I] [Nonempty I] (B : Fs I) (e : ℝ) (he : 0 ≤ e)
        (f : I->ℝ) (all : ∀ i,|f i| ≤ 1) (outside : ∀ i ∉ B,|f i| ≤ e)
        (sparse : (B.card:ℝ) ≤ e*Fintype.card I) : |avg f| ≤ 2*e:=by
      classical
      have hp : 0 < (Fintype.card I:ℝ):=by positivity
      have da (i : I) : |f i| ≤ e + (if i ∈ B then 1 else 0):=by
        by_cases h : i ∈ B
        · rw [if_pos h]; linarith [all i]
        · simpa [h] using outside i h
      have sum:=Finset.sum_le_sum (s:=univ) (fun i _=>da i)
      simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_boole,
        filter_mem_eq_inter,Finset.univ_inter] at sum
      dsimp only [avg]
      rw [abs_mul,abs_of_pos (one_div_pos.mpr hp),one_div,← div_eq_inv_mul,div_le_iff₀ hp]
      have tri:=abs_sum_le_sum_abs (s:=univ) (f:=f)
      nlinarith only [tri,sum,sparse]
    have mv {ι : Type} [Fintype ι] (n : ℕ)
        (R : ι->Mx (Fin (4+n)) (Fin (4+n)) ℤ) :
        ∃ K : ℝ,0 < K /\ ∀ i (θ : Fin (4+n)->ℝ),
          sqR (as (aF (R i) θ)) ≤ K*sqR θ:=by
      let row (i : ι):=∑ a : Fin 4,∑ s,(R i s (finSumFinEquiv (Sum.inl a)):ℝ)^2
      have non (i : ι) : 0 ≤ row i:=by dsimp [row]; positivity
      refine ⟨1+∑ i,row i,by linarith [sum_nonneg (s:=univ) (fun i _=>non i)],?_⟩
      intro i θ
      have ei:=single_le_sum (s:=univ) (f:=row) (fun a _=>non a) (mem_univ i)
      calc
        _ ≤ row i * sqR θ:=by
          dsimp [sqR,as,aF,row]
          rw [sum_mul]
          exact sum_le_sum (fun a _=>sum_mul_sq_le_sq_mul_sq univ _ _)
        _ ≤ _:=mul_le_mul_of_nonneg_right (by linarith) (by dsimp [sqR]; positivity)
    have pv {I : Type} [Fintype I] (A : Mx I I ℤ) (θ : I->ℝ) (p : ℝ) :
        aF A (fun j=>p*θ j) = fun j=>p*aF A θ j:=by
      funext j
      simp only [aF,mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    have nA {I : Type} [Fintype I] (w : I->ℤ) (θ : I->ℝ) (p : ℝ) :
        au w (fun j=>p*θ j) = p*au w θ:=by
      dsimp only [au]
      simp_rw [mul_left_comm (w _:ℝ) p,← mul_sum]
      ring
    have nx {I J : Type} [Fintype I] [Fintype J]
        (D q : ℕ) (hD : 0 < D) (hq : 0 < q)
        (T : I->J->ℤ) (θ : I->ℝ) (y : J->ℝ)
        (hinv : ∀ i,∑ j,(T i j:ℝ)*y j = (D:ℝ)*θ i)
        (z : J->ℤ) :
        ∃ v : I->ℤ,(∑ i,(θ i - (v i:ℝ)/(D*q:ℕ))^2) ≤
          ((∑ i,∑ j,(T i j:ℝ)^2)/(D:ℝ)^2) *
            ∑ j,(y j - (z j:ℝ)/q)^2:=by
      classical
      let v (i : I) : ℤ:=∑ j,T i j * z j
      let e (j : J):=y j - (z j:ℝ)/q
      have dR : (0:ℝ) < D:=by exact_mod_cast hD
      have qR : (0:ℝ) < q:=by exact_mod_cast hq
      have coord (i : I) :
          θ i - (v i:ℝ)/(D*q:ℕ) = (∑ j,(T i j:ℝ)*e j)/D:=by
        simp only [e,mul_sub,← mul_div_assoc,sum_sub_distrib,← sum_div,hinv]
        dsimp [v]
        push_cast
        field_simp
      refine ⟨v,?_⟩
      simp_rw [coord,div_pow]
      rw [← sum_div,div_mul_eq_mul_div,sum_mul]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      apply Finset.sum_le_sum
      intro i _
      exact sum_mul_sq_le_sq_mul_sq univ (fun j=>(T i j:ℝ)) e
    have gY {ι : Type} [Fintype ι] (r : ι->ℚ) :
        ∃ D : ℕ,0 < D /\ ∃ v : ι->ℤ,∀ i,(v i:ℚ) = D * r i:=by
      classical
      let D:=∏ i,(r i).den
      have hp : 0 < D:=Finset.prod_pos (fun i _=>(r i).pos)
      refine ⟨D,hp,fun i=>(r i).num * (D/(r i).den:ℕ),?_⟩
      intro i
      have pK : (r i).den ∣ D:=Finset.dvd_prod_of_mem _ (mem_univ i)
      have he : (D/(r i).den:ℕ)*(r i).den = D:=Nat.div_mul_cancel pK
      have tm:=Rat.num_div_den (r i)
      change (↑((r i).num * ((D / (r i).den:ℕ):ℤ)):ℚ) = D*r i
      simp only [Int.cast_mul,Int.cast_natCast]
      have eQ : ((D/(r i).den:ℕ):ℚ)*((r i).den:ℚ) = D:=by exact_mod_cast he
      have ne : ((r i).den:ℚ) ≠ 0:=by exact_mod_cast (r i).den_nz
      calc
        _ = (D:ℚ) * (((r i).num:ℚ)/(r i).den):=by field_simp; linear_combination (r i).num * eQ
        _ = _:=congrArg (fun x : ℚ=>D*x) tm
    have cn {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        (A : Mx J I ℤ) (hinj : Function.Injective (A.map (Int.castRingHom ℚ)).mulVec) :
        ∃ D : ℕ,0 < D /\ ∃ B : Mx I J ℤ,
          ∀ θ : I->ℝ,∀ i,(∑ j,(B i j:ℝ) * ∑ s,(A j s:ℝ)*θ s) = D*θ i:=by
      classical
      let A':=A.map (Int.castRingHom ℚ)
      obtain ⟨g,hg⟩:=A'.toLin'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
      let L:=LinearMap.toMatrix' g
      have hL : L * A' = 1:=by
        have h:=congrArg LinearMap.toMatrix' hg
        simpa only [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',LinearMap.toMatrix'_id] using h
      obtain ⟨D,hD,v,hv⟩:=gY (fun p : I × J=>L p.1 p.2)
      let B : Mx I J ℤ:=Matrix.of (fun i j=>v (i,j))
      have ent (i : I) (j : J) : (B i j:ℚ)=D*L i j:=hv (i,j)
      have qT (i s : I) : (∑ j,(B i j:ℝ)*(A j s:ℝ)) = if i=s then D else 0:=by
        have e:=congrArg (fun M : Mx I I ℚ=>M i s) hL
        change (∑ j,L i j * (A j s:ℚ)) = (1 : Mx I I ℚ) i s at e
        have z : (∑ j,(B i j:ℚ)*(A j s:ℚ)) = (if i=s then (D:ℚ) else 0):=by
          simp_rw [ent,mul_assoc]
          rw [← mul_sum,e,Matrix.one_apply]
          split_ifs <;> simp
        exact_mod_cast z
      refine ⟨D,hD,B,?_⟩
      intro θ i
      simp_rw [mul_sum,← mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [← sum_mul,qT]
      simp
    have jI {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        (A : Mx J I ℤ) (hinj : Function.Injective (A.map (Int.castRingHom ℚ)).mulVec) :
        ∃ D : ℕ,0 < D /\ ∃ C : ℝ,0 < C /\ ∀ q : ℕ,0 < q->∀ (θ : I->ℝ) (z : J->ℤ),
          ∃ v : I->ℤ,(∑ i,(θ i - (v i:ℝ)/(D*q:ℕ))^2) ≤ C *
            ∑ j,((∑ s,(A j s:ℝ)*θ s) - (z j:ℝ)/q)^2:=by
      obtain ⟨D,hD,B,hB⟩:=cn A hinj
      let K:=(∑ i,∑ j,(B i j:ℝ)^2)/(D:ℝ)^2
      have hK : 0 ≤ K:=by dsimp [K]; positivity
      refine ⟨D,hD,K+1,by positivity,?_⟩
      intro q hq θ z
      obtain ⟨v,hv⟩:=nx D q hD hq B θ _ (hB θ) z
      refine ⟨v,hv.trans ?_⟩
      exact mul_le_mul_of_nonneg_right (show K ≤ K+1 by linarith) (by positivity)
    let tI {I : Type} [Fintype I] (q : ℕ) (δ : ℝ) (θ : I->ℝ) : Prop:=
      ∀ z : I->ℤ,(∃ i,¬ (q:ℤ) ∣ z i)->δ^2 ≤ ∑ i,(θ i-(z i:ℝ)/q)^2
    let lQ {I : Type} [Fintype I] (E : ℝ) (θ : I->ℝ) : Prop:=
      ∃ z : I->ℤ,(∑ i,(θ i-(z i:ℝ))^2) ≤ E
    have iX {I : Type} [Fintype I]
        (q : ℕ) (hq : 0 < q) (γ E : ℝ) (hE : E < γ^2) (θ : I->ℝ)
        (mZ : tI q γ θ) (v : I->ℤ) (hv : (∑ i,(θ i-(v i:ℝ)/q)^2) ≤ E) :
        lQ E θ:=by
      classical
      have divs : ∀ i,(q:ℤ) ∣ v i:=by
        intro i
        by_contra h
        exact (not_lt_of_ge (mZ v ⟨i,h⟩)) (hv.trans_lt hE)
      choose z hz using divs
      refine ⟨z,?_⟩
      have he (i : I) : (v i:ℝ)/q = z i:=by
        rw [hz]
        push_cast
        field_simp
      simpa only [he] using hv
    have jK {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
        [DecidableEq I] [DecidableEq J] (A : K->Mx J I ℤ)
        (hinj : ∀ k,Function.Injective ((A k).map (Int.castRingHom ℚ)).mulVec) :
        ∃ D : ℕ,0 < D /\ ∃ C : ℝ,0 < C /\
          ∀ q : ℕ,0 < q->∀ (θ : I->ℝ) (k : K) (z : J->ℤ),
            ∃ v : I->ℤ,(∑ i,(θ i - (v i:ℝ)/(D*q:ℕ))^2) ≤ C *
              ∑ j,((∑ s,(A k j s:ℝ)*θ s) - (z j:ℝ)/q)^2:=by
      classical
      choose D hD C hC hf using (fun k=>jI (A k) (hinj k))
      let D₀:=∏ k,D k
      let C₀:=1 + ∑ k,C k
      have pos : 0 < D₀:=prod_pos (fun i _=>hD i)
      have cp : 0 < C₀:=by dsimp [C₀]; linarith [Finset.sum_nonneg (s:=univ) (fun i _=>(hC i).le)]
      refine ⟨D₀,pos,C₀,cp,?_⟩
      intro q hq θ k z
      obtain ⟨v,hv⟩:=hf k q hq θ z
      have div : D k ∣ D₀:=Finset.dvd_prod_of_mem _ (mem_univ k)
      obtain ⟨l,hl⟩:=div
      have lp : l ≠ 0:=by intro h; simp [hl,h] at pos
      refine ⟨fun i=>(l:ℤ)*v i,?_⟩
      have e (i : I) : (((l:ℤ)*v i:ℤ):ℝ)/(D₀*q:ℕ) = (v i:ℝ)/(D k*q:ℕ):=by
        rw [hl]; push_cast
        field_simp
      simp only [e]
      refine hv.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have z:=Finset.single_le_sum (s:=univ) (f:=C) (fun i _=>(hC i).le) (mem_univ k)
      dsimp [C₀]; linarith
    let pz {I J : Type} [DecidableEq J] (A : Mx J I ℤ) (S : Fs J) : Mx J I ℤ:=
      Matrix.of (fun j i=>if j ∈ S then A j i else 0)
    have eb {I J : Type} [Fintype I] [DecidableEq J]
        (A : Mx J I ℤ) (S : Fs J)
        (h : Function.Injective (Matrix.of (fun (j : S) i=>(A j.val i:ℚ))).mulVec) :
        Function.Injective ((pz A S).map (Int.castRingHom ℚ)).mulVec:=by
      intro x y hxy
      apply h
      funext j
      have h':=congrFun hxy j.val
      simpa [Matrix.mulVec,dotProduct,pz,j.property] using h'
    have ms {I J : Type} [Fintype I] [Fintype J]
        [DecidableEq I] [DecidableEq J] (A : Mx J I ℤ) (b : ℝ)
        (mf : ∀ S : Fs J,b < S.card->
          Function.Injective (Matrix.of (fun (j : S) i=>(A j.val i:ℚ))).mulVec) :
        ∃ D : ℕ,0 < D /\ ∃ C : ℝ,0 < C /\
        ∀ q : ℕ,0 < q->∀ (θ : I->ℝ) (γ η : ℝ),
          C * η^2 < γ^2->tI (D*q) γ θ->
          lQ (C*η^2) θ \/
          ((Finset.univ.filter (fun j=>∃ z : ℤ,((∑ i,(A j i:ℝ)*θ i)-(z:ℝ)/q)^2 ≤ η^2)).card:ℝ) ≤ b:=by
      classical
      let K:={S : Fs J // b < S.card}
      obtain ⟨D,hD,C,hC,h⟩:=jK (fun k : K=>pz A k.val)
        (fun k=>eb A k.val (mf k.val k.property))
      let C₀:=C*(Fintype.card J+1)
      have hC₀ : 0 < C₀:=by dsimp [C₀]; positivity
      refine ⟨D,hD,C₀,hC₀,?_⟩
      intro q hq θ γ η bC mZ
      let S:=Finset.univ.filter (fun j=>∃ z : ℤ,((∑ i,(A j i:ℝ)*θ i)-(z:ℝ)/q)^2 ≤ η^2)
      change _ \/ (S.card:ℝ) ≤ b
      by_cases hS : (S.card:ℝ) ≤ b
      · exact Or.inr hS
      left
      let k : K:=⟨S,lt_of_not_ge hS⟩
      have ex (j : J) : ∃ z : ℤ,((∑ i,(pz A S j i:ℝ)*θ i)-(z:ℝ)/q)^2 ≤ η^2:=by
        by_cases hjs : j ∈ S
        · have hz:=(Finset.mem_filter.mp hjs).2
          simpa [pz,hjs] using hz
        · refine ⟨0,?_⟩
          simpa [pz,hjs] using sq_nonneg η
      choose z hz using ex
      have ee:=sum_le_sum (s:=univ) (fun j _=>hz j)
      have err : (∑ j,((∑ i,(pz A S j i:ℝ)*θ i)-(z j:ℝ)/q)^2) ≤
          (Fintype.card J:ℝ)*η^2:=by simpa using ee
      obtain ⟨v,hh⟩:=h q hq θ k z
      apply iX (D*q) (Nat.mul_pos hD hq) γ _ bC θ mZ v
      refine hh.trans ?_
      have ee:=mul_le_mul_of_nonneg_left err hC.le
      dsimp only [k,C₀]
      nlinarith only [ee,mul_nonneg hC.le (sq_nonneg η)]
    let aj (d : ℕ) (t : ℝ) : ℝ:=
      (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
      (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))
    let ai {n : ℕ} (w : Fin (4+n)->ℤ) (u : Fin (4+n)->ℝ) : ℝ:=
      Real.cos (au (aG w) (aG u)) *
        aj 4 (ak (as w)*Real.sqrt (sqR (as u)))
    let Design : Prop:=∀ n : ℕ,0 < n->∀ W : Fs (Fin (4+n)->ℤ),
        (∀ w ∈ W,as w ≠ 0)->∀ e : ℝ,0 < e->
        ∃ (h J : ℕ) (R : Fin J->Mx (Fin (4+n)) (Fin (4+n)) ℤ),0 < h /\ 0 < J /\
        (∀ i,sim h (R i)) /\
        (∀ S : Fs (Fin J),e*J < S.card->
          Function.Injective (Matrix.of (fun (j : S) i=>
            ((R j.val i (finSumFinEquiv (Sum.inl (0:Fin 4)))):ℚ))).mulVec) /\
        ∀ u : Fin (4+n)->ℝ,∀ w ∈ W,|avg (fun i=>ai w (aF (R i) u)) -
          aj (4+n) (ak w*((h:ℝ)*Real.sqrt (sqR u)))| ≤ e
    let rO : Prop:=∀ W : Fs (Fin 4->ℤ),(∀ w ∈ W,w ≠ 0)->∀ e : ℝ,0 < e->
        ∃ (q : ℕ) (C : ℝ),0 < q /\ 0 < C /\ ∀ T M : ℝ,
        ∃ (p N : ℕ) (x : Fin N->Fin 4->ℤ),M < p /\ 0 < p /\ 0 < N /\
        (∀ j,(∑ s,(x j s)^2)=(p:ℤ)^2) /\
        (∀ w ∈ W,∀ u : Fin 4->ℝ,sqR u ≤ T->
          |avg (fun j=>aB (aQ (x j) *ᵥ w) (fun i=>u i/p)) -
            aj 4 (ak w*Real.sqrt (sqR u))| ≤ e) /\
        ∀ w ∈ W,∀ θ : Fin 4->ℝ,(∀ z : Fin 4->ℤ,(C/p)^2 ≤ sqR (fun i=>θ i-(z i:ℝ)/q))->
          |avg (fun j=>aB (aQ (x j) *ᵥ w) θ)| ≤ e
    have qg (n : ℕ) (hn : 0 < n) (W : Fs (Fin (4+n)->ℤ))
        (hW : ∀ w ∈ W,as w ≠ 0) (e : ℝ) (he : 0 < e) :
        ∃ t : ℝ,0 ≤ t /\ ∀ w ∈ W,|aj (4+n) (ak w*t)| ≤ e:=by
      have hr (w : Fin (4+n)->ℤ) (hw : w ∈ W) : 0 < ak w:=by
        apply Real.sqrt_pos.mpr
        apply Finset.sum_pos'
        · exact fun i _=>sq_nonneg _
        · have h:=hW w hw
          obtain ⟨i,hi⟩:=Function.ne_iff.mp h
          exact ⟨finSumFinEquiv (Sum.inl i),mem_univ _,sq_pos_of_ne_zero
            (by change (w (finSumFinEquiv (Sum.inl i)):ℝ) ≠ 0; exact_mod_cast (show w (finSumFinEquiv (Sum.inl i)) ≠ 0 from hi))⟩
      have hd : 5 ≤ ((4+n:ℕ):ℝ):=by exact_mod_cast (show 5 ≤ 4+n by omega)
      have hc:=(Real.continuous_rpow_const (by linarith : 0 ≤ (((4+n:ℕ):ℝ)-3)/2)).comp
        (show Continuous (fun u : ℝ=>1-u^2) by fun_prop)
      have ht : Tendsto (aj (4+n)) atTop (𝓝 0):=by
        dsimp only [aj]
        simpa using (OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H3_R1.decay _ hc).div_const
          (∫ u in (-1:ℝ)..1,(1-u^2)^((((4+n:ℕ):ℝ)-3)/2))
      have ow (w : Fin (4+n)->ℤ) (hw : w ∈ W) :
          ∀ᶠ t : ℝ in atTop,|aj (4+n) (ak w*t)| ≤ e:=by
        have h:=(ht.comp (tendsto_id.const_mul_atTop (hr w hw))).norm
        simpa [Function.comp_def,Real.norm_eq_abs] using h.eventually_le_const (by simpa using he : ‖(0:ℝ)‖ < e)
      exact ((eventually_ge_atTop (0:ℝ)).and ((Finset.eventually_all W).mpr ow)).exists
    have nv (design : Design) (oI : rO)
        (n : ℕ) (hn : 0 < n) (W : Fs (Fin (4+n)->ℤ)) (hw : ∀ w ∈ W,as w ≠ 0)
        (δ : ℝ) (hδ : 0 < δ) :
        ∃ q : ℕ,0 < q /\ ∀ γ : ℝ,0 < γ->
        ∃ (L j : ℕ) (G : Fin j->Mx (Fin (4+n)) (Fin (4+n)) ℤ) (neg : Fin j->Fin j),
          0 < L /\ 0 < j /\ Function.Involutive neg /\ (∀ i,G (neg i) = -(G i)) /\ (∀ i,sim L (G i)) /\
          ∀ θ,tI q γ θ->∃ τ : ℝ,0 ≤ τ /\ ∀ w ∈ W,
            |avg (fun i=>aB (G i *ᵥ w) θ) - aj (4+n) (ak w*τ)| ≤ δ:=by
      classical
      let e:=δ/4
      have he : 0 < e:=by dsimp [e]; positivity
      obtain ⟨h,J,R,hh,hJ,fh,hrank,hr⟩:=design n hn W hw e he
      have : NeZero J:=⟨hJ.ne'⟩
      let W4:=W.image as
      have w4 (w : Fin 4->ℤ) (h : w ∈ W4) : w ≠ 0:=by
        obtain ⟨v,hv,rfl⟩:=mem_image.mp h
        exact hw v hv
      obtain ⟨q,C,hq,hC,ar⟩:=oI W4 w4 e he
      let A : Mx (Fin J) (Fin (4+n)) ℤ:=
        Matrix.of (fun i s=>R i s (finSumFinEquiv (Sum.inl (0:Fin 4))))
      obtain ⟨D,hD,V,hV,split⟩:=ms A (e*J) hrank
      obtain ⟨K,hK,hK'⟩:=mv n R
      obtain ⟨τfar,htfar,hfar⟩:=qg n hn W hw e he
      refine ⟨D*q,Nat.mul_pos hD hq,?_⟩
      intro γ hγ
      obtain ⟨p,N,x,big,hp,hN,hx,localEst,farEst⟩:=ar (K*V*C^2) (Real.sqrt V*C/γ)
      have : NeZero N:=⟨hN.ne'⟩
      have pR : 0 < (p:ℝ):=by exact_mod_cast hp
      have err : V*(C/(p:ℝ))^2 < γ^2:=by
        have h:=(div_lt_iff₀ hγ).mp big
        have hi : Real.sqrt V*(C/(p:ℝ)) < γ:=by
          rw [← mul_div_assoc,div_lt_iff₀ pR]
          linarith
        have hhi:=sq_lt_sq' (by nlinarith only [hγ,show 0 ≤ Real.sqrt V*(C/(p:ℝ)) by positivity]) hi
        rwa [mul_pow,Real.sq_sqrt hV.le] at hhi
      obtain ⟨j,G,neg,hj,inv,sgn,norm,rR⟩:=mI n h p R x fh hx
      refine ⟨h*p,j,G,neg,Nat.mul_pos hh hp,hj,inv,sgn,norm,?_⟩
      intro θ mZ
      rcases split q hq θ γ (C/p) err mZ with near|few
      · obtain ⟨z,hz⟩:=near
        let θ₀ (s : Fin (4+n)):=θ s-(z s:ℝ)
        let u (s : Fin (4+n)):=(p:ℝ)*θ₀ s
        refine ⟨(h:ℝ)*Real.sqrt (sqR u),by positivity,?_⟩
        intro w lt
        have h4 : as w ∈ W4:=mem_image_of_mem _ lt
        have rQ : avg (fun i=>aB (G i *ᵥ w) θ) = avg (fun i=>aB (G i *ᵥ w) θ₀):=by
          congr 1
          funext i
          exact (jz _ z θ).symm
        rw [rQ,rR]
        have atI (i : Fin J) :
            |Real.cos (p*au (aG w) (aG (aF (R i) θ₀))) *
              avg (fun j=>aB (aQ (x j) *ᵥ as w) (as (aF (R i) θ₀))) -
              ai w (aF (R i) u)| ≤ e:=by
          let b:=as (aF (R i) θ₀)
          let s : Fin 4->ℝ:=fun l=>(p:ℝ)*b l
          have hs : sqR s = (p:ℝ)^2*sqR b:=by simp [s,sqR,mul_pow,Finset.mul_sum]
          have hz' : sqR θ₀ ≤ V*(C/p)^2:=hz
          have aI:=(hK' i θ₀).trans (mul_le_mul_of_nonneg_left hz' hK.le)
          have hT : sqR s ≤ K*V*C^2:=by
            rw [hs]
            calc
              _ ≤ (p:ℝ)^2*(K*(V*(C/p)^2)):=mul_le_mul_of_nonneg_left aI (sq_nonneg _)
              _ = _:=by field_simp
          have sD':=localEst (as w) h4 s hT
          have bs : (fun l=>s l/(p:ℝ)) = b:=by funext l; dsimp [s]; field_simp
          rw [bs] at sD'
          have ru : aF (R i) u = fun j=>(p:ℝ) * aF (R i) θ₀ j:=pv _ _ _
          have jZ : aG (aF (R i) u) = fun j=>(p:ℝ)*aG (aF (R i) θ₀) j:=by rw [ru]
          have sh : as (aF (R i) u) = s:=by rw [ru]
          dsimp only [ai]
          rw [jZ,sh,nA,← mul_sub,abs_mul]
          exact (mul_le_mul (Real.abs_cos_le_one _) sD' (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have m:=gZ _ e atI
        rw [← sz] at m
        have td:=abs_sub_le
          (avg (fun i=>Real.cos (p*au (aG w) (aG (aF (R i) θ₀))) *
            avg (fun j=>aB (aQ (x j) *ᵥ as w) (as (aF (R i) θ₀)))))
          (avg (fun i=>ai w (aF (R i) u)))
          (aj (4+n) (ak w*((h:ℝ)*Real.sqrt (sqR u))))
        have hr':=hr u w lt
        dsimp only [e] at m hr'
        linarith only [td,m,hr',hδ]
      · refine ⟨τfar,htfar,?_⟩
        intro w lt
        have h4 : as w ∈ W4:=mem_image_of_mem _ lt
        let B:=Finset.univ.filter (fun j=>∃ z : ℤ,
          ((∑ i,(A j i:ℝ)*θ i)-(z:ℝ)/q)^2 ≤ (C/p)^2)
        let val (i : Fin J):=Real.cos (p*au (aG w) (aG (aF (R i) θ))) *
          avg (fun j=>aB (aQ (x j) *ᵥ as w) (as (aF (R i) θ)))
        have pQ (i : Fin J) : |val i| ≤ 1:=by
          dsimp only [val]
          rw [abs_mul]
          exact (mul_le_mul (Real.abs_cos_le_one _) (gZ _ 1 (fun _=>Real.abs_cos_le_one _))
            (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have sm (i : Fin J) (hi : i ∉ B) : |val i| ≤ e:=by
          have far (z : Fin 4->ℤ) : (C/(p:ℝ))^2 ≤ sqR (fun s=>as (aF (R i) θ) s-(z s:ℝ)/q):=by
            have h0 : (C/(p:ℝ))^2 ≤ ((∑ l,(A i l:ℝ)*θ l)-(z 0:ℝ)/q)^2:=by
              by_contra! hh
              exact hi (Finset.mem_filter.mpr ⟨mem_univ _,z 0,hh.le⟩)
            exact h0.trans (Finset.single_le_sum (s:=univ)
              (f:=fun s=>(as (aF (R i) θ) s-(z s:ℝ)/q)^2) (fun _ _=>sq_nonneg _) (mem_univ 0))
          have h:=farEst _ h4 _ far
          dsimp only [val]
          rw [abs_mul]
          exact (mul_le_mul (Real.abs_cos_le_one _) h (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have h:=kb B e he.le val pQ sm (by simpa using few)
        rw [rR]
        change |avg val - _| ≤ δ
        have h1:=hfar w lt
        have tri:=abs_sub (avg val) (aj (4+n) (ak w*τfar))
        dsimp only [e] at h h1
        linarith only [tri,h,h1,hδ]
    have lc : Design->rO->
        OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H3_R1.H2:=by
      intro hD hS
      dsimp only [OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H3_R1.H2]
      intro d hd
      obtain ⟨n,rfl⟩ : ∃ n : ℕ,d = 4+n:=⟨d-4,by omega⟩
      intro W δ hδ first
      have hw (w : Fin (4+n)->ℤ) (h : w ∈ W) : as w ≠ 0:=by
        obtain ⟨i,hi,hn⟩:=first w h
        let k : Fin 4:=⟨i.val,hi⟩
        have eq : finSumFinEquiv (Sum.inl k) = i:=Fin.ext rfl
        intro z
        have he:=congrFun z k
        exact hn (by simpa only [as,eq,Pi.zero_apply] using he)
      obtain ⟨q,hq,h⟩:=nv hD hS n (by omega) W hw δ hδ
      refine ⟨q,hq,?_⟩
      intro γ hγ
      obtain ⟨L,j,G,neg,hL,hj,inv,sgn,hn,hw⟩:=h γ hγ
      refine ⟨L,j,G,neg,hL,hj,inv,sgn,hn,?_⟩
      intro θ mZ
      obtain ⟨τ,ht,hw⟩:=hw θ mZ
      refine ⟨τ,ht,?_⟩
      intro w lt
      simpa only [avg,Fintype.card_fin,aB,au,aj,ak,sqR] using hw w lt
    let aT (w : Fin 4->ℤ) : Mx (Fin 4) (Fin 4) ℤ:=
      !![w 0,-w 1,-w 2,-w 3;
         w 1,w 0,w 3,-w 2;
         w 2,-w 3,w 0,w 1;
         w 3,w 2,-w 1,w 0]
    have lf (w x : Fin 4->ℤ) :
        aQ x *ᵥ w = aT w *ᵥ x:=by
      funext i
      fin_cases i <;> simp [aQ,aT,Matrix.mulVec,dotProduct,Fin.sum_univ_four] <;> ring
    have eE {K : Type} [CommRing K] (w : Fin 4->ℤ) (u : Fin 4->K) :
        (∑ i,((((aT w)ᵀ.map (Int.castRingHom K)) *ᵥ u) i)^2) =
          (∑ i,(w i : K)^2) * (∑ i,(u i)^2):=by
      simp [aT,Matrix.mulVec,dotProduct,Fin.sum_univ_four,Matrix.transpose_apply]
      ring
    have eF (w : Fin 4->ℤ) (u : Fin 4->ℝ) :
        sqR (aF (aT w) u) = sqR (fun i=>(w i:ℝ)) * sqR u:=by
      exact eE w u
    have ea (w : Fin 4->ℤ) (hw : w ≠ 0) :
        Function.Injective (((aT w)ᵀ.map (Int.castRingHom ℚ)).mulVec):=by
      intro x y h
      have qU : (((aT w)ᵀ.map (Int.castRingHom ℚ)) *ᵥ (x-y)) = 0:=by
        rw [Matrix.mulVec_sub,h,sub_self]
      have hn:=eE w (x-y)
      rw [qU] at hn
      simp only [Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),sum_const_zero] at hn
      have tT : 0 < ∑ i,(w i : ℚ)^2:=by
        obtain ⟨i,hi⟩:=Function.ne_iff.mp hw
        have hz : (w i:ℚ) ≠ 0:=by exact_mod_cast (show w i ≠ 0 from hi)
        exact Finset.sum_pos' (fun _ _=>sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hz⟩
      have hxy:=(mul_eq_zero.mp hn.symm).resolve_left tT.ne'
      funext i
      have hi:=Finset.single_le_sum (s:=univ) (f:=fun j=>((x-y) j)^2)
        (fun _ _=>sq_nonneg _) (mem_univ i)
      rw [hxy] at hi
      change (x i-y i)^2 ≤ 0 at hi
      nlinarith [sq_nonneg (x i-y i)]
    have ma : rO:=by
      classical
      intro W hW e he
      obtain ⟨q,C,hq,hC,estimates⟩:=hs e he
      obtain ⟨D,hD,K,hK,hgrid⟩:=jK (fun w : W=>(aT w.val)ᵀ)
        (fun w=>ea w.val (hW w.val w.property))
      refine ⟨D*q,Real.sqrt K*C,Nat.mul_pos hD hq,mul_pos (Real.sqrt_pos.mpr hK) hC,?_⟩
      intro T M
      let L : ℝ:=∑ w ∈ W,sqR (fun i=>(w i:ℝ))
      obtain ⟨p,N,x,hM,hp,hN,ed,hlocal,hminor⟩:=estimates (L * max T 0) M
      have ss (w : Fin 4->ℤ) (θ : Fin 4->ℝ) :
          avg (fun j=>aB (aQ (x j) *ᵥ w) θ) = aV x (aF (aT w) θ):=by
        simp_rw [lf,eZ]
        rfl
      refine ⟨p,N,x,hM,hp,hN,ed,?_,?_⟩
      · intro w hw u hu
        have rk : aF (aT w) (fun i=>u i / (p:ℝ)) =
            fun i=>aF (aT w) u i / (p:ℝ):=by
          funext i
          simp only [aF,← mul_div_assoc,Finset.sum_div]
        have hlen : sqR (fun i=>(w i:ℝ)) ≤ L:=
          Finset.single_le_sum (s:=W) (f:=fun w=>sqR (fun i=>(w i:ℝ)))
            (fun i _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _)) hw
        have lA : sqR (aF (aT w) u) ≤ L * max T 0:=by
          rw [eF]
          exact mul_le_mul hlen (hu.trans (le_max_left _ _))
            (Finset.sum_nonneg (fun _ _=>sq_nonneg _))
            ((Finset.sum_nonneg (fun _ _=>sq_nonneg _)).trans hlen)
        have hr:=hlocal (aF (aT w) u) lA
        change |aV x (fun j=>aF (aT w) u j / (p:ℝ)) -
          aj 4 (Real.sqrt (sqR (aF (aT w) u)))| ≤ e at hr
        rw [ss,rk]
        have hw0 : 0 ≤ sqR (fun i=>(w i:ℝ)):=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
        rw [eF,Real.sqrt_mul hw0] at hr
        exact hr
      · intro w hw θ hθ
        rw [ss]
        apply hminor
        intro z
        obtain ⟨v,hv⟩:=hgrid q hq θ ⟨w,hw⟩ z
        have tp:=hθ v
        change sqR _ ≤ K * sqR (fun i=>aF (aT w) θ i-(z i:ℝ)/q) at hv
        have pD : (Real.sqrt K*C/(p:ℝ))^2 = K*(C/p)^2:=by
          rw [mul_div_assoc,mul_pow,Real.sq_sqrt hK.le]
        rw [pD] at tp
        exact (mul_le_mul_iff_right₀ hK).mp (tp.trans hv)
    exact lc sk ma
  let ii (p : ℕ) : Fs (Qt ℤ):=
    let N:=p^2
    let I:=Finset.Icc (-(N:ℤ)) (N:ℤ)
    ((I ×ˢ (I ×ˢ (I ×ˢ I))).map (Quaternion.equivProd ℤ).symm.toEmbedding).filter
      (fun q=>Quaternion.normSq q = N)
  let cu (q : Qt ℤ) : dI:=![q.re,q.imI,q.imJ,q.imK]
  have fJ (p : ℕ) (hp : 0 < p) : (ii p).Nonempty:=by
    let z : Qt ℤ:=⟨p,0,0,0⟩
    refine ⟨z,Finset.mem_filter.mpr ⟨?_,?_⟩⟩
    · rw [Finset.mem_map_equiv]
      simp only [Finset.mem_product,Finset.mem_Icc]
      change (-((p^2:ℕ):ℤ) ≤ p /\ (p:ℤ) ≤ (p^2:ℕ)) /\
        (-((p^2:ℕ):ℤ) ≤ 0 /\ (0:ℤ) ≤ (p^2:ℕ)) /\
        (-((p^2:ℕ):ℤ) ≤ 0 /\ (0:ℤ) ≤ (p^2:ℕ)) /\
        -((p^2:ℕ):ℤ) ≤ 0 /\ (0:ℤ) ≤ (p^2:ℕ)
      push_cast
      have h : (1:ℤ) ≤ p:=by exact_mod_cast hp
      have pp : (p:ℤ) ≤ (p:ℤ)^2:=by nlinarith [mul_nonneg (by omega : 0 ≤ (p:ℤ)) (by omega : 0 ≤ (p:ℤ)-1)]
      have kx : -(p:ℤ)^2 ≤ 0 /\ 0 ≤ (p:ℤ)^2:=⟨neg_nonpos.mpr (sq_nonneg _),sq_nonneg _⟩
      exact ⟨⟨by linarith [kx.1],pp⟩,kx,kx,kx⟩
    · calc
        Quaternion.normSq z = (p:ℤ)^2 + 0^2 + 0^2 + 0^2:=Quaternion.normSq_def' z
        _ = _:=by simp
  have kM (raw : H1) :
      nq:=by
    classical
    intro e he
    obtain ⟨q,C,hq,hC,P,hP⟩:=raw e he
    refine ⟨q,C,hq,hC,?_⟩
    intro M
    obtain ⟨m,hm⟩:=exists_nat_gt M
    obtain ⟨p,hp,prime⟩:=Nat.exists_infinite_primes (max P (max m 3))
    have hPp : P ≤ p:=(le_max_left _ _).trans hp
    have hmp : m ≤ p:=((le_max_left _ _).trans (le_max_right _ _)).trans hp
    have h3p : 3 ≤ p:=((le_max_right _ _).trans (le_max_right _ _)).trans hp
    let S:=↥(ii p)
    let x (i : Fin (Fintype.card S)):=cu ((Fintype.equivFin S).symm i).val
    have posS : 0 < Fintype.card S:=Fintype.card_pos_iff.mpr
      (by obtain ⟨z,hz⟩:=fJ p prime.pos; exact ⟨⟨z,hz⟩⟩)
    refine ⟨p,Fintype.card S,x,hm.trans_le (by exact_mod_cast hmp),prime.pos,posS,?_,?_⟩
    · intro i
      let z:=(Fintype.equivFin S).symm i
      have norm : Quaternion.normSq z.val = (p^2:ℕ):=(Finset.mem_filter.mp z.property).2
      simpa [x,z,cu,Fin.sum_univ_four,Quaternion.normSq_def'] using norm
    · intro θ far
      have gu:=hP p hPp prime (by omega) θ far
      change |(1/(Fintype.card S : ℝ)) * ∑ z : S,fM (cu z.val) θ| ≤ e at gu
      unfold aV
      simp only [Fintype.card_fin]
      rw [(Fintype.equivFin S).symm.sum_comp (fun z=>fM (cu z.val) θ)]
      exact gu
  have oe (e : ℝ) (he : 0 < e) :
      ∃ D : ℝ,∀ t : ℝ,D ≤ t->|db t| ≤ e:=by
    let g (u : ℝ):=(1-u^2)^(((4:ℝ)-3)/2)
    have cg : Continuous g:=(Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ (4-3)/2)).comp
      (show Continuous (fun u : ℝ=>1-u^2) by fun_prop)
    have qN : Tendsto db atTop (𝓝 0):=by
      change Tendsto (fun t=>(∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*g u) /
        (∫ u in (-1:ℝ)..1,g u)) atTop (𝓝 0)
      simpa only [db,g,zero_div] using
        (OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H3_R1.decay g cg).div_const
          (∫ u in (-1:ℝ)..1,g u)
    exact eventually_atTop.mp (by simpa only [Real.norm_eq_abs,norm_zero] using
      (qN.norm.eventually_le_const (by simpa using he : ‖(0:ℝ)‖ < e)))
  let gB:=Mx (Fin 4) (Fin 4) ℤ
  let mD (B : gB) (u : jo) : jo:=fun i=>∑ j,(B j i : ℝ)*u j
  let aH {I : Type} [Fintype I] (f : I->ℝ) : ℝ:=
    (1/(Fintype.card I : ℝ))*∑ i,f i
  let cM (B : gB) (m : ℕ) (u v : jo) : ℝ:=
    Real.cos (2*Real.pi*∑ j,u j * ((∑ k,(B j k:ℝ)*v k)/(m:ℝ)))
  let pX (B : gB) (m : ℕ) : Prop:=
    B.transpose * B = (m:ℤ)^2 • 1 /\ B * B.transpose = (m:ℤ)^2 • 1
  let is : Prop:=∀ T : ℝ,0 < T->∀ e : ℝ,0 < e->
    ∃ (m J : ℕ) (B : Fin J->gB),0 < m /\ 0 < J /\ (∀ i,pX (B i) m) /\
      ∀ (u v : jo),bB u ≤ T->bB v = 1->
        |aH (fun i=>cM (B i) m u v) - db (Real.sqrt (bB u))| ≤ e
  have kt {ι : Type} [Fintype ι] (r : ι->ℚ) :
      ∃ m : ℕ,0 < m /\ ∃ b : ι->ℤ,∀ j,(b j : ℝ) = (m : ℝ) * (r j : ℝ):=by
    classical
    let m:=∏ j,(r j).den
    have hm : 0 < m:=Finset.prod_pos (fun j _=>(r j).den_pos)
    have dvd (j : ι) : (r j).den ∣ m:=Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    choose k hk using dvd
    refine ⟨m,hm,fun j=>(r j).num * (k j : ℤ),?_⟩
    intro j
    rw [hk j,Rat.cast_def]
    push_cast
    have hn : ((r j).den : ℝ) ≠ 0:=by exact_mod_cast (r j).den_ne_zero
    field_simp
  have kO {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ)
      {X Y : Mx ι ι ℤ} {A C : Mx ι ι ℝ}
      (hx : ∀ i j,(X i j : ℝ) = (m:ℝ)*A i j)
      (hy : ∀ i j,(Y i j : ℝ) = (m:ℝ)*C i j) (hac : A*C = 1) :
      X*Y = (m:ℤ)^2 • (1 : Mx ι ι ℤ):=by
    ext i j
    have h:=congrArg (fun M : Mx ι ι ℝ=>M i j) hac
    change (∑ k,A i k * C k j) = (1 : Mx ι ι ℝ) i j at h
    apply Int.cast_injective (α:=ℝ)
    change ((∑ k,X i k * Y k j : ℤ) : ℝ) = (((m : ℤ)^2*((1 : Mx ι ι ℤ) i j):ℤ):ℝ)
    push_cast
    simp_rw [hx,hy]
    calc
      _ = (m : ℝ)^2 * ∑ k,A i k * C k j:=by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun k _=>by ring)
      _ = _:=by rw [h]; by_cases eq : i = j <;> simp [Matrix.one_apply,eq]
  have bM {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq ι]
      (O : κ->Matrix.unitaryGroup ι ℝ)
      (rational : ∀ k i j,∃ r : ℚ,(O k).val i j = (r:ℝ)) :
      ∃ m : ℕ,0 < m /\ ∃ B : κ->Mx ι ι ℤ,
        (∀ k i j,(B k i j:ℝ) = (m:ℝ) * (O k).val i j) /\
        (∀ k,(B k)ᵀ * B k = (m:ℤ)^2 • (1 : Mx ι ι ℤ)) /\
        (∀ k,B k * (B k)ᵀ = (m:ℤ)^2 • (1 : Mx ι ι ℤ)):=by
    classical
    choose r hr using rational
    obtain ⟨m,hm,b,hb⟩:=kt (fun a : κ × ι × ι=>r a.1 a.2.1 a.2.2)
    let B (k : κ) : Mx ι ι ℤ:=Matrix.of (fun i j=>b (k,i,j))
    have oJ (k : κ) (i j : ι) : (B k i j : ℝ) = (m:ℝ)*(O k).val i j:=by
      rw [hr k i j]
      exact hb (k,i,j)
    refine ⟨m,hm,B,oJ,?_,?_⟩
    · intro k
      exact kO m (A:=(O k).valᵀ) (C:=(O k).val)
        (fun i j=>oJ k j i) (oJ k) (by
          simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using (O k).property.1)
    · intro k
      exact kO m (A:=(O k).val) (C:=(O k).valᵀ)
        (oJ k) (fun i j=>oJ k j i) (by
          simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using (O k).property.2)
  have eM (oI : ∀ (T e : ℝ),0 < T->0 < e->
      ∃ n : ℕ,0 < n /\ ∃ O : Fin n->Matrix.unitaryGroup (Fin 4) ℝ,
        (∀ i k j,∃ q : ℚ,(O i).val k j = (q:ℝ)) /\
        ∀ u v : Fin 4->ℝ,bB u ≤ T->bB v = 1->
          |(n:ℝ)⁻¹ * ∑ i,Real.cos (2*Real.pi*(∑ k,u k * ((O i).val *ᵥ v) k)) -
            db (Real.sqrt (bB u))| ≤ e) : is:=by
    intro T hT e he
    obtain ⟨N,hN,O,rational,aI⟩:=oI T e hT he
    obtain ⟨m,hm,B,entries,leftGram,rightGram⟩:=
      bM O rational
    refine ⟨m,N,B,hm,hN,fun i=>⟨leftGram i,rightGram i⟩,?_⟩
    intro u v hu hv
    have mpos : (0:ℝ) < m:=by exact_mod_cast hm
    have qD (i : Fin N) (j : Fin 4) :
        (∑ k,(B i j k:ℝ)*v k)/(m:ℝ) = ((O i).val *ᵥ v) j:=by
      apply (div_eq_iff mpos.ne').mpr
      change (∑ k,(B i j k:ℝ)*v k) = (∑ k,(O i).val j k*v k) * (m:ℝ)
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [entries]; ring
    simpa only [aH,Fintype.card_fin,one_div,cM,qD] using aI u v hu hv
  let sq4 (u : Fin 4->ℝ) : ℝ:=∑ i,(u i)^2
  let kC (B : Mx (Fin 4) (Fin 4) ℤ) (u : Fin 4->ℝ) (i : Fin 4) : ℝ:=
    ∑ j,(B j i : ℝ)*u j
  let mK (B : Mx (Fin 4) (Fin 4) ℤ) : Mx (Fin 4) (Fin 4) ℝ:=
    fun i j=>(B i j : ℝ)
  have mJ {B D : Mx (Fin 4) (Fin 4) ℤ} {m : ℕ}
      (h : B*D = (m:ℤ)^2 • (1 : Mx (Fin 4) (Fin 4) ℤ)) :
      mK B * mK D = (m:ℝ)^2 • (1 : Mx (Fin 4) (Fin 4) ℝ):=by
    ext i j
    change (∑ k,(B i k:ℝ)*(D k j:ℝ)) = _
    have hh:=congrArg (fun A : Mx (Fin 4) (Fin 4) ℤ=>A i j) h
    change (B*D) i j = _ at hh
    by_cases e : i = j
    · subst j
      simp [Matrix.mul_apply,mK,smul_eq_mul] at hh ⊢
      exact_mod_cast hh
    · simp [Matrix.mul_apply,mK,smul_eq_mul,e] at hh ⊢
      exact_mod_cast hh
  have oD {B : Mx (Fin 4) (Fin 4) ℤ} {m : ℕ}
      (h : B*B.transpose = (m:ℤ)^2 • (1 : Mx (Fin 4) (Fin 4) ℤ))
      (u : Fin 4->ℝ) : sq4 (kC B u) = (m:ℝ)^2 * sq4 u:=by
    let R:=mK B
    have hr : R * R.transpose = (m:ℝ)^2 • 1:=mJ h
    have sB (v : Fin 4->ℝ) : sq4 v = dotProduct v v:=by simp [sq4,dotProduct,pow_two]
    rw [sB,sB]
    change (R.transpose *ᵥ u) ⬝ᵥ (R.transpose *ᵥ u) = _
    rw [Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,Matrix.mulVec_mulVec,hr,
      Matrix.smul_mulVec,Matrix.one_mulVec,smul_dotProduct,smul_eq_mul]
  have ln {B : Mx (Fin 4) (Fin 4) ℤ} {m : ℕ}
      (left : B.transpose*B = (m:ℤ)^2 • (1 : Mx (Fin 4) (Fin 4) ℤ))
      (z : Fin 4->ℤ) : (∑ j,((B *ᵥ z) j)^2) = (m:ℤ)^2 * (∑ j,(z j)^2):=by
    have trans : (B *ᵥ z) ᵥ* B = B.transpose *ᵥ (B *ᵥ z):=by
      simpa only [Matrix.transpose_transpose] using Matrix.vecMul_transpose B.transpose (B *ᵥ z)
    calc
      _ = (B *ᵥ z) ⬝ᵥ (B *ᵥ z):=by simp [dotProduct,pow_two]
      _ = _:=by
        rw [Matrix.dotProduct_mulVec,trans,Matrix.mulVec_mulVec,left,
          Matrix.smul_mulVec,Matrix.one_mulVec,smul_dotProduct,smul_eq_mul]
        simp [dotProduct,pow_two]
  have kn {B : Mx (Fin 4) (Fin 4) ℤ} {m : ℕ} (hm : 0 < m)
      (left : B.transpose*B = (m:ℤ)^2 • (1 : Mx (Fin 4) (Fin 4) ℤ))
      (right : B*B.transpose = (m:ℤ)^2 • (1 : Mx (Fin 4) (Fin 4) ℤ))
      {C q p : ℝ} (hq : 0 < q) (hp : 0 < p) (θ : Fin 4->ℝ)
      (far : ∀ z : Fin 4->ℤ,(C/((m:ℝ)*p))^2 ≤ sq4 (fun i=>θ i - (z i:ℝ)/((m:ℝ)^2*q))) :
      ∀ v : Fin 4->ℤ,(C/p)^2 ≤ sq4 (fun i=>kC B θ i - (v i:ℝ)/q):=by
    intro v
    let R:=mK B
    let w (i : Fin 4) : ℝ:=v i
    let z:=B *ᵥ v
    have mr : 0 < (m:ℝ):=by exact_mod_cast hm
    have hl : R.transpose * R = (m:ℝ)^2 • 1:=mJ left
    have castZ (i : Fin 4) : (z i:ℝ) = (R *ᵥ w) i:=by
      simp [z,R,w,Matrix.mulVec,dotProduct,mK]
    let x:=θ - (((m:ℝ)^2*q)⁻¹ • (R *ᵥ w))
    have hx : (fun i=>θ i - (z i:ℝ)/((m:ℝ)^2*q)) = x:=by
      funext i
      simp only [x,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,castZ,div_eq_mul_inv]
      ring
    have sV : kC B x = fun i=>kC B θ i - (v i:ℝ)/q:=by
      change R.transpose *ᵥ (θ - (((m:ℝ)^2*q)⁻¹ • (R *ᵥ w))) = _
      rw [Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_mulVec,hl,Matrix.smul_mulVec,
        Matrix.one_mulVec]
      funext i
      change kC B θ i - ((m:ℝ)^2*q)⁻¹*((m:ℝ)^2*(v i:ℝ)) = _
      field_simp [mr.ne',hq.ne']
    have h:=far z
    rw [hx] at h
    rw [← sV,oD right]
    calc
      (C/p)^2 = (m:ℝ)^2*(C/((m:ℝ)*p))^2:=by field_simp [hp.ne',mr.ne']
      _ ≤ _:=mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have ir (u : Fin 4->ℝ) (i : Fin 4) : (u i)^2 ≤ sq4 u:=
    Finset.single_le_sum (fun j _=>sq_nonneg (u j)) (Finset.mem_univ i)
  have iH {C T p q : ℝ} (hC : 0 ≤ C) (hp : 0 < p) (hq : 0 < q)
      (u : Fin 4->ℝ) (lo : C ≤ Real.sqrt (sq4 u)) (hi : Real.sqrt (sq4 u) ≤ Real.sqrt T)
      (tj : 2*q*max (Real.sqrt T) C ≤ p) (z : Fin 4->ℤ) :
      (C/p)^2 ≤ sq4 (fun i=>u i/p-(z i:ℝ)/q):=by
    have tL : 0 ≤ sq4 u:=Finset.sum_nonneg (fun i _=>sq_nonneg (u i))
    by_cases hz : z = 0
    · subst z
      have he : sq4 (fun i=>u i/p-((0 : Fin 4->ℤ) i:ℝ)/q) = sq4 u/p^2:=by
        simp [sq4,div_pow,Finset.sum_div]
      rw [he,div_pow]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact (pow_le_pow_left₀ hC lo 2).trans_eq (Real.sq_sqrt tL)
    · obtain ⟨i,hzi⟩ : ∃ i,z i ≠ 0:=by
        by_contra! h
        exact hz (funext h)
      have abs1 : 1 ≤ |(z i : ℝ)|:=by
        rcases lt_or_gt_of_ne hzi with hn | hn
        · rw [abs_of_neg (by exact_mod_cast hn)]
          exact_mod_cast (show (1:ℤ) ≤ -(z i) by omega)
        · rw [abs_of_pos (by exact_mod_cast hn)]
          exact_mod_cast (show (1:ℤ) ≤ z i by omega)
      have comp : |u i| ≤ Real.sqrt T:=
        (by simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt (ir u i) :
          |u i| ≤ Real.sqrt (sq4 u)) |>.trans hi
      have hmax : q*(Real.sqrt T+C) ≤ p:=by
        nlinarith only [tj,mul_le_mul_of_nonneg_left (le_max_left (Real.sqrt T) C) hq.le,
          mul_le_mul_of_nonneg_left (le_max_right (Real.sqrt T) C) hq.le]
      have sU : C/p + Real.sqrt T/p ≤ 1/q:=by
        rw [← add_div,div_le_div_iff₀ hp hq]
        linarith only [hmax]
      have pZ : |(z i:ℝ)/q| ≤ |u i/p| + |u i/p-(z i:ℝ)/q|:=by
        calc
          _ = |u i/p - (u i/p-(z i:ℝ)/q)|:=by congr 1; ring
          _ ≤ _:=abs_sub _ _
      have harg : C/p ≤ |u i/p-(z i:ℝ)/q|:=by
        rw [abs_div,abs_of_pos hq,abs_div,abs_of_pos hp] at pZ
        linarith only [pZ,sU,div_le_div_of_nonneg_right comp hp.le,
          div_le_div_of_nonneg_right abs1 hq.le]
      have pU:=pow_le_pow_left₀ (div_nonneg hC hp.le) harg 2
      rw [sq_abs] at pU
      exact pU.trans (ir (fun j=>u j/p-(z j:ℝ)/q) i)
  have dq {I : Type} [Fintype I] [Nonempty I] {f : I->ℝ} {e : ℝ}
      (h : ∀ i,|f i| ≤ e) : |aH f| ≤ e:=by
    have pos : 0 < (Fintype.card I : ℝ):=by exact_mod_cast Fintype.card_pos
    change |(1/(Fintype.card I:ℝ)) * ∑ i,f i| ≤ e
    rw [one_div,← div_eq_inv_mul,abs_div,abs_of_pos pos,div_le_iff₀ pos]
    calc
      _ ≤ ∑ i,|f i|:=Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i:I,e:=Finset.sum_le_sum (fun i _=>h i)
      _ = _:=by simp [mul_comm]
  have lC {I : Type} [Fintype I] [Nonempty I] {f : I->ℝ} {a e : ℝ}
      (h : ∀ i,|f i - a| ≤ e) : |aH f - a| ≤ e:=by
    have pos : 0 < (Fintype.card I : ℝ):=by exact_mod_cast Fintype.card_pos
    have eq : aH (fun i=>f i-a) = aH f-a:=by
      simp [aH,Finset.sum_sub_distrib,mul_sub,pos.ne']
    rw [←eq]
    exact dq h
  have my {I J : Type} [Fintype I] [Fintype J] (f : I->J->ℝ) :
      aH (fun i=>aH (f i)) = aH (fun j=>aH (fun i=>f i j)):=by
    simp only [aH,← Finset.mul_sum]
    rw [Finset.sum_comm]
    ring
  let gL {J N : ℕ} (B : Fin J->gB) (x : Fin N->dI) (k : Fin (J*N)) : dI:=
    let ij:=finProdFinEquiv.symm k
    B ij.1 *ᵥ x ij.2
  have iZ {J N : ℕ} (B : Fin J->gB) (x : Fin N->dI) (θ : jo) :
      aV (gL B x) θ =
      aH (fun i=>aH (fun j=>fM (B i *ᵥ x j) θ)):=by
    let f (ij : Fin J × Fin N):=fM (B ij.1 *ᵥ x ij.2) θ
    have eq:=finProdFinEquiv.symm.sum_comp f
    change (1/(Fintype.card (Fin (J*N)):ℝ)) * (∑ k,f (finProdFinEquiv.symm k)) = _
    rw [eq,Fintype.sum_prod_type]
    simp only [aH,Fintype.card_fin,Nat.cast_mul,← Finset.mul_sum]
    dsimp [f]
    ring
  have oO (B : gB) (z : dI) (θ : jo) :
      fM (B *ᵥ z) θ = fM z (mD B θ):=by
    unfold fM
    congr 2
    change (∑ j,((B *ᵥ z) j:ℝ)*θ j) = ∑ k,(z k:ℝ)*∑ j,(B j k:ℝ)*θ j
    simp only [Matrix.mulVec,dotProduct,Int.cast_sum,Int.cast_mul,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have jQ {J N : ℕ} (B : Fin J->gB) (x : Fin N->dI) (θ : jo) :
      aV (gL B x) θ = aH (fun i=>aV x (mD (B i) θ)):=by
    rw [iZ]
    simp only [aV,aH,oO]
  have mm (B : gB) (z : dI) (u : jo) (m p : ℕ) :
      fM (B *ᵥ z) (fun k=>u k / ((m:ℝ)*p)) =
        cM B m u (fun k=>(z k:ℝ)/p):=by
    unfold fM cM
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    simp only [Matrix.mulVec,dotProduct,Int.cast_sum,Int.cast_mul]
    have ou : (∑ k,(B j k:ℝ)*((z k:ℝ)/p)) = (∑ k,(B j k:ℝ)*(z k:ℝ))/(p:ℝ):=by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [ou]
    ring
  have kH {p : ℕ} (hp : 0 < p) (z : dI)
      (hn : ∑ j,(z j)^2 = (p:ℤ)^2) : bB (fun j=>(z j:ℝ)/(p:ℝ)) = 1:=by
    have hR : (∑ j,(z j:ℝ)^2) = (p:ℝ)^2:=by exact_mod_cast hn
    simp only [bB,div_pow,← Finset.sum_div,hR]
    exact div_self (by positivity)
  have iD {m p J N : ℕ} (B : Fin J->gB) (x : Fin N->dI)
      (hp : 0 < p) (hN : 0 < N) (sphere : cI p x) (u : jo) {e : ℝ}
      (cub : ∀ v : jo,bB v = 1->
        |aH (fun i=>cM (B i) m u v) - db (Real.sqrt (bB u))| ≤ e) :
      |aV (gL B x) (fun j=>u j/((m*p:ℕ):ℝ))-db (Real.sqrt (bB u))| ≤ e:=by
    let : NeZero N:=⟨hN.ne'⟩
    rw [iZ]
    simp only [Nat.cast_mul,mm]
    rw [my]
    exact lC (fun j=>cub _ (kH hp (x j) (sphere j)))
  have jF {J N m p : ℕ} (B : Fin J->gB) (x : Fin N->dI)
      (gram : ∀ i,pX (B i) m) (sphere : cI p x) :
      cI (m*p) (gL B x):=by
    intro k
    let ij:=finProdFinEquiv.symm k
    change (∑ j,(((B ij.1) *ᵥ (x ij.2)) j)^2) = _
    rw [ln (gram ij.1).1,sphere ij.2,Nat.cast_mul,mul_pow]
  have iE {J N m p q : ℕ} {C e : ℝ} (B : Fin J->gB) (x : Fin N->dI)
      (hm : 0 < m) (hp : 0 < p) (hJ : 0 < J) (hq : 0 < q)
      (gram : ∀ i,pX (B i) m) (raw : ∀ θ,kU q C p θ->|aV x θ| ≤ e)
      (θ : jo) (far : kU (m^2*q) C (m*p) θ) : |aV (gL B x) θ| ≤ e:=by
    let _ : NeZero J:=⟨Nat.ne_of_gt hJ⟩
    rw [jQ]
    apply dq
    intro i
    apply raw
    apply kn hm (gram i).1 (gram i).2 (by exact_mod_cast hq) (by exact_mod_cast hp)
    intro z
    simpa only [Nat.cast_mul,Nat.cast_pow,bB,sq4] using far z
  have fP {J N m p q : ℕ} {C T e : ℝ} (B : Fin J->gB) (x : Fin N->dI)
      (hm : 0 < m) (hp : 0 < p) (hJ : 0 < J) (hq : 0 < q) (hC : 0 ≤ C)
      (gram : ∀ i,pX (B i) m) (raw : ∀ θ,kU q C p θ->|aV x θ| ≤ e)
      (u : jo) (lo : C ≤ Real.sqrt (bB u)) (hi : bB u ≤ T)
      (sep : 2*(q:ℝ)*max (Real.sqrt T) C ≤ p) :
      |aV (gL B x) (fun k=>u k / ((m*p : ℕ):ℝ))| ≤ e:=by
    let _ : NeZero J:=⟨Nat.ne_of_gt hJ⟩
    have mr : (m:ℝ) ≠ 0:=by exact_mod_cast hm.ne'
    rw [jQ]
    apply dq
    intro i
    let v (k : Fin 4):=kC (B i) u k / (m:ℝ)
    have norm : sq4 v = bB u:=calc
      _ = sq4 (kC (B i) u)/(m:ℝ)^2:=by simp [sq4,v,div_pow,Finset.sum_div]
      _ = _:=by
        change sq4 (kC (B i) u)/(m:ℝ)^2 = sq4 u
        rw [oD (gram i).2]
        field_simp [mr]
    have tF : mD (B i) (fun k=>u k / ((m*p : ℕ):ℝ)) = fun k=>v k / (p:ℝ):=by
      funext k
      simp only [mD,v,kC,Nat.cast_mul,← mul_div_assoc,← Finset.sum_div,div_div]
    rw [tF]
    apply raw
    apply iH (T:=T) hC (by exact_mod_cast hp) (by exact_mod_cast hq) v
    · rwa [norm]
    · rw [norm]
      exact Real.sqrt_le_sqrt hi
    · exact sep
  have lZ (raw : nq) (cubature : is)
      (decay : ∀ e : ℝ,0 < e->∃ D : ℝ,∀ t : ℝ,D ≤ t->|db t| ≤ e) :
      lV:=by
    intro e he
    let a:=e / 2
    have ha : 0 < a:=half_pos he
    obtain ⟨q,C,hq,hC,rawRows⟩:=raw a ha
    obtain ⟨D,hD⟩:=decay a ha
    let K:=max (max 1 C) D
    have hKC : C ≤ K:=(le_max_right _ _).trans (le_max_left _ _)
    have hKD : D ≤ K:=le_max_right _ _
    have hK : 0 < K:=hC.trans_le hKC
    obtain ⟨m,J,B,hm,hJ,gram,cub⟩:=cubature (K^2) (sq_pos_of_pos hK) a ha
    refine ⟨m^2*q,C,Nat.mul_pos (pow_pos hm 2) hq,hC,?_⟩
    intro T M
    let ju:=2*(q:ℝ)*max (Real.sqrt T) C
    obtain ⟨p,N,x,large,hp,hN,sphere,minor⟩:=rawRows (max M ju)
    have hM : M < (m*p:ℕ):=by
      have grow : (p:ℝ) ≤ (m:ℝ)*p:=le_mul_of_one_le_left (Nat.cast_nonneg _)
        (by exact_mod_cast (show 1 ≤ m by omega))
      simpa only [Nat.cast_mul] using ((le_max_left M ju).trans_lt large).trans_le grow
    have tj : ju ≤ p:=((le_max_right M ju).trans_lt large).le
    refine ⟨m*p,J*N,gL B x,hM,Nat.mul_pos hm hp,Nat.mul_pos hJ hN,
      jF B x gram sphere,?_,?_⟩
    · intro u hu
      by_cases bC : bB u ≤ K^2
      · exact (iD B x hp hN sphere u (cub u · bC ·)).trans (by dsimp [a]; linarith)
      · have usq : 0 ≤ bB u:=Finset.sum_nonneg (fun i _=>sq_nonneg _)
        have uk : K ≤ Real.sqrt (bB u):=by
          have hl : K^2 ≤ bB u:=(lt_of_not_ge bC).le
          exact Real.le_sqrt_of_sq_le hl
        have hs:=fP B x hm hp hJ hq hC.le gram minor u
          (hKC.trans uk) hu tj
        have hk:=hD _ (hKD.trans uk)
        exact (abs_sub _ _).trans (by dsimp [a] at hs hk; linarith only [hs,hk])
    · intro θ far
      exact (iE B x hm hp hJ hq gram minor θ far).trans (by dsimp [a]; linarith)
  exact ko (lZ (kM minor)
    (eM cubature) oe)
end OMA.DaviesDirectRotation
end
section
open MeasureTheory Matrix Set Filter TopologicalSpace WithLp
open scoped InnerProductSpace
namespace Davies704ShellR2.Child
def bB (u : (Fin 4->ℝ)) : ℝ:=∑ i,(u i)^2
noncomputable def db (r : ℝ) : ℝ:=
  (∫ x in (-1:ℝ)..1,Real.cos (2*Real.pi*r*x) * (1-x^2)^(((4:ℝ)-3)/2)) /
  (∫ x in (-1:ℝ)..1,(1-x^2)^(((4:ℝ)-3)/2))
abbrev E4:=ES ℝ (Fin 4)
abbrev O4:=Matrix.unitaryGroup (Fin 4) ℝ
noncomputable def matrixOfIsometry : (E4 ≃ₗᵢ[ℝ] E4) ≃* O4:=
  let h:=(Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=Fin 4)).symm
  let e : (E4 →L[ℝ] E4) ≃⋆* Mx (Fin 4) (Fin 4) ℝ:=
    { h.toAlgEquiv.toRingEquiv.toMulEquiv with map_star':=h.map_star' }
  Unitary.linearIsometryEquiv.symm.trans (Unitary.mapEquiv e).toMulEquiv
theorem dh (e : E4 ≃ₗᵢ[ℝ] E4) (x : E4) :
    Matrix.toEuclideanCLM (𝕜:=ℝ) (matrixOfIsometry e).val x = e x:=by
  let h:=Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=Fin 4)
  change h (h.symm _) x = _
  rw [StarAlgEquiv.apply_symm_apply]
  rfl
theorem ky [MeasurableSpace O4] [BorelSpace O4]
    (μ : Measure O4) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
    (u v : E4) (hv : ‖v‖ = 1) :
    (∫ A,Real.cos (2*Real.pi*inner ℝ u (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val v)) ∂μ) =
      db ‖u‖:=by
  let bI (A : O4):=Matrix.toEuclideanCLM (𝕜:=ℝ) A.val v
  have hc : Continuous bI:=
    (PiLp.continuous_toLp 2 _).comp (continuous_subtype_val.matrix_mulVec continuous_const)
  let ν:=μ.map bI
  let : IsProbabilityMeasure ν:=Measure.isProbabilityMeasure_map hc.measurable.aemeasurable
  have hs : ∀ᵐ x ∂ν,‖x‖=1:=by
    apply (ae_map_iff hc.measurable.aemeasurable (measurableSet_eq_fun (by fun_prop) (by fun_prop))).mpr
    apply ae_of_all
    intro A
    obtain ⟨e,rfl⟩:=matrixOfIsometry.surjective A
    change ‖Matrix.toEuclideanCLM (𝕜:=ℝ) _ v‖ = 1
    rw [dh,e.norm_map,hv]
  have hi (e : E4 ≃ₗᵢ[ℝ] E4) : MeasurePreserving e ν ν:=by
    let H:=matrixOfIsometry e
    have eq (A : O4) : e (bI A) = bI (H*A):=by
      change e _ = Matrix.toEuclideanCLM (𝕜:=ℝ) (H.val*A.val) v
      rw [map_mul]
      exact (dh e (bI A)).symm
    refine ⟨e.continuous.measurable,?_⟩
    change Measure.map e (Measure.map bI μ) = Measure.map bI μ
    rw [Measure.map_map e.continuous.measurable hc.measurable,show e ∘ bI =
        bI ∘ (fun A=>H*A) from funext eq,
      ← Measure.map_map hc.measurable (by fun_prop),map_mul_left_eq_self]
  have h:=Davies704ShellR2.SphereMoment.sphere_cosine_projection (0 : Fin 4) (by decide) ν hs hi
    (2*Real.pi) u
  change (∫ x,Real.cos (2*Real.pi*inner ℝ u x) ∂μ.map bI) = _ at h
  rw [integral_map hc.measurable.aemeasurable (by fun_prop)] at h
  exact h
theorem uniform_shell_cubature (T e : ℝ) (_hT : 0 < T) (he : 0 < e) :
    ∃ n : ℕ,0<n /\ ∃ O : Fin n->Matrix.unitaryGroup (Fin 4) ℝ,
      (∀ i k j,∃ q : ℚ,(O i).val k j = (q:ℝ)) /\
      ∀ u v : Fin 4->ℝ,bB u ≤ T->bB v = 1->
        |(n:ℝ)⁻¹ * ∑ i,Real.cos (2*Real.pi*(∑ k,u k * ((O i).val *ᵥ v) k)) -
          db (Real.sqrt (bB u))| ≤ e:=by
  classical
  let ball:=Metric.closedBall (0 : E4) (Real.sqrt T)
  let sphere:=Metric.sphere (0 : E4) 1
  let : CompactSpace ball:=isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace sphere:=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let P:=ball × sphere
  let : CompactSpace P:=inferInstanceAs (CompactSpace (ball × sphere))
  letI : MeasurableSpace O4:=borel _
  let : BorelSpace O4:=⟨rfl⟩
  let K : C(O4 × P,ℝ):=⟨fun z=>
    Real.cos (2*Real.pi*inner ℝ (z.2.1:E4) (Matrix.toEuclideanCLM (𝕜:=ℝ) z.1.val (z.2.2:E4))),by
      apply Real.continuous_cos.comp
      apply continuous_const.mul
      apply (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).inner
      apply (PiLp.continuous_toLp 2 _).comp
      exact (continuous_subtype_val.comp continuous_fst).matrix_mulVec
        ((PiLp.continuous_ofLp 2 _).comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))⟩
  obtain ⟨μ,hμ,hprob,hsample⟩:=Davies704ShellR2.Radial.haar_rational_cubature (T:=P) 4
  let : μ.IsHaarMeasure:=hμ
  let : IsProbabilityMeasure μ:=hprob
  obtain ⟨n,hn,O,hO,hclose⟩:=hsample K e he
  refine ⟨n,hn,O,hO,?_⟩
  intro u v hu hv
  let U : E4:=toLp 2 u
  let V : E4:=toLp 2 v
  have normSq (w : Fin 4->ℝ) : ‖(toLp 2 w : E4)‖ = Real.sqrt (bB w):=by
    dsimp only [bB]
    rw [← EuclideanSpace.real_norm_sq_eq (toLp 2 w),Real.sqrt_sq (norm_nonneg _)]
  have hU : U ∈ ball:=by
    change dist (toLp 2 u) (0:E4) ≤ Real.sqrt T
    rw [dist_zero_right,normSq]
    exact Real.sqrt_le_sqrt hu
  have hV : ‖V‖=1:=by simpa [V,normSq,hv]
  have hVs : V ∈ sphere:=by
    change dist V (0:E4) = 1
    simpa only [dist_zero_right] using hV
  let p : P:=(⟨U,hU⟩,⟨V,hVs⟩)
  have hi:=ky μ U V hV
  have pP:=hclose p
  change |(n:ℝ)⁻¹ * (∑ i,Real.cos (2*Real.pi*inner ℝ U (Matrix.toEuclideanCLM (𝕜:=ℝ) (O i).val V))) -
    (∫ A,Real.cos (2*Real.pi*inner ℝ U (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val V)) ∂μ)| < e at pP
  rw [hi] at pP
  have hend (A : O4) : inner ℝ U (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val V) =
      ∑ k,u k * (A.val *ᵥ v) k:=by
    rw [EuclideanSpace.inner_eq_star_dotProduct,Matrix.ofLp_toEuclideanCLM]
    change (A.val *ᵥ v) ⬝ᵥ star u = _
    simp [dotProduct,mul_comm]
  simpa only [hend,U,normSq] using pP.le
end Davies704ShellR2.Child
end
section
section
namespace OMA.DaviesGauss
noncomputable def modGauss (q : ℕ) [NeZero q] (s : Zm q) : ℂ:=
  ∑ x : Zm q,ZMod.stdAddChar (s*x^2)
end OMA.DaviesGauss
end
section
open Finset
namespace OMA.DaviesKloosterman
noncomputable def unitSum (q : ℕ) [NeZero q] (a b : Zm q) : ℂ:=
  ∑ u : (Zm q)ˣ,ZMod.stdAddChar (a*(u:Zm q) + b*((u⁻¹ : (Zm q)ˣ) : Zm q))
variable {m n : ℕ} [NeZero m] [NeZero n]
theorem split_character (h : m.Coprime n) (r s : ℤ) (bez : (m:ℤ)*r + (n:ℤ)*s = 1)
    (x : Zm (m*n)) :
    ZMod.stdAddChar x = ZMod.stdAddChar ((s:Zm m)*((ZMod.chineseRemainder h) x).1) *
      ZMod.stdAddChar ((r:Zm n)*((ZMod.chineseRemainder h) x).2):=by
  obtain ⟨z,rfl⟩:=ZMod.intCast_surjective x
  simp only [map_intCast]
  change ZMod.stdAddChar (z : Zm (m*n)) = ZMod.stdAddChar ((s:Zm m)*(z:Zm m)) *
    ZMod.stdAddChar ((r:Zm n)*(z:Zm n))
  rw [← Int.cast_mul,← Int.cast_mul]
  rw [ZMod.stdAddChar_coe z,ZMod.stdAddChar_coe (s*z),ZMod.stdAddChar_coe (r*z),
    ← Complex.exp_add]
  congr 1
  push_cast
  have hb : (m:ℂ)*(r:ℂ)+(n:ℂ)*(s:ℂ)=1:=by exact_mod_cast bez
  have hm : (m:ℂ) ≠ 0:=by exact_mod_cast NeZero.ne m
  have hn : (n:ℂ) ≠ 0:=by exact_mod_cast NeZero.ne n
  field_simp
  linear_combination -(z : ℂ)*hb
theorem oA (h : m.Coprime n) (r s : ℤ) (bez : (m:ℤ)*r+(n:ℤ)*s=1)
    (a b : Zm (m*n)) :
    let e:=ZMod.chineseRemainder h
    unitSum (m*n) a b = unitSum m ((s:Zm m)*(e a).1) ((s:Zm m)*(e b).1) *
      unitSum n ((r:Zm n)*(e a).2) ((r:Zm n)*(e b).2):=by
  classical
  let e:=ZMod.chineseRemainder h
  let φ : (Zm (m*n))ˣ ≃* ((Zm m)ˣ × (Zm n)ˣ):=
    (Units.mapEquiv e.toMulEquiv).trans MulEquiv.prodUnits
  let f (u : (Zm m)ˣ):=ZMod.stdAddChar ((s:Zm m)*(e a).1*(u:Zm m) +
    (s:Zm m)*(e b).1*((u⁻¹ : (Zm m)ˣ) : Zm m))
  let g (u : (Zm n)ˣ):=ZMod.stdAddChar ((r:Zm n)*(e a).2*(u:Zm n) +
    (r:Zm n)*(e b).2*((u⁻¹ : (Zm n)ˣ) : Zm n))
  change _ = (∑ u,f u)*(∑ u,g u)
  rw [Fintype.sum_mul_sum,← Fintype.sum_prod_type (fun v : (Zm m)ˣ × (Zm n)ˣ=>f v.1*g v.2)]
  apply Fintype.sum_equiv φ.toEquiv
  intro u
  rw [split_character h r s bez]
  change _ = f ((φ u).1)*g ((φ u).2)
  have f1 : (((φ u).1 : (Zm m)ˣ) : Zm m) = (e (u : Zm (m*n))).1:=rfl
  have f2 : (((φ u).2 : (Zm n)ˣ) : Zm n) = (e (u : Zm (m*n))).2:=rfl
  have g1 : ((((φ u).1)⁻¹ : (Zm m)ˣ) : Zm m) = (e ((u⁻¹ : (Zm (m*n))ˣ) : Zm (m*n))).1:=rfl
  have g2 : ((((φ u).2)⁻¹ : (Zm n)ˣ) : Zm n) = (e ((u⁻¹ : (Zm (m*n))ˣ) : Zm (m*n))).2:=rfl
  simp only [f,g,f1,f2,g1,g2,e,map_add,map_mul,Prod.fst_add,Prod.snd_add,Prod.fst_mul,
    Prod.snd_mul,mul_add,mul_assoc]
end OMA.DaviesKloosterman
end
section
namespace DaviesKloosterman
open Finset
variable {K : Type*} [Field K]
theorem eu {a b c d : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hs : a + b = c + d) (hrec : a⁻¹ + b⁻¹ = c⁻¹ + d⁻¹) (hn : a + b ≠ 0) :
    (a = c /\ b = d) \/ (a = d /\ b = c):=by
  have sI : (a+b)*(c*d) = (c+d)*(a*b):=by
    field_simp [ha,hb,hc,hd] at hrec
    linear_combination hrec
  rw [← hs] at sI
  have prod : c*d = a*b:=mul_left_cancel₀ hn sI
  have tN : (a-c)*(a-d) = 0:=by linear_combination a*hs + prod
  rcases mul_eq_zero.mp tN with hit | hit
  · left
    exact ⟨sub_eq_zero.mp hit,by linear_combination hs - hit⟩
  · right
    exact ⟨sub_eq_zero.mp hit,by linear_combination hs - hit⟩
theorem kp {G : Type*} [AddGroup G] [DecidableEq G] (S : Fs G)
    (h : ∀ a ∈ S,∀ b ∈ S,∀ c ∈ S,∀ d ∈ S,a+b=c+d->
      (b = -a /\ d = -c) \/ (a = c /\ b = d) \/ (a = d /\ b = c)) :
    S.addEnergy S ≤ 3 * S.card ^ 2:=by
  let P:=S ×ˢ S
  let D:=P.image (fun ab=>((ab.1,ab.1),(ab.2,ab.2)))
  let T:=P.image (fun ab=>((ab.1,ab.2),(ab.2,ab.1)))
  let Z:=P.image (fun ac=>(ac,(-ac.1,-ac.2)))
  have incl : ((P ×ˢ P).filter fun x=>x.1.1 + x.2.1 = x.1.2 + x.2.2) ⊆ (D ∪ T) ∪ Z:=by
    rintro ⟨⟨a,c⟩,b,d⟩ hx
    simp only [P,mem_filter,mem_product] at hx
    rcases hx with ⟨⟨⟨ha,hc⟩,hb,hd⟩,heq⟩
    simp only [mem_union]
    rcases h a ha b hb c hc d hd heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inr (mem_image.mpr ⟨(a,c),mem_product.mpr ⟨ha,hc⟩,rfl⟩)
    · exact Or.inl (Or.inl (mem_image.mpr ⟨(_,_),mem_product.mpr ⟨ha,hb⟩,rfl⟩))
    · exact Or.inl (Or.inr (mem_image.mpr ⟨(_,_),mem_product.mpr ⟨ha,hb⟩,rfl⟩))
  have hd : D.card ≤ P.card:=card_image_le
  have ht : T.card ≤ P.card:=card_image_le
  have hz : Z.card ≤ P.card:=card_image_le
  have hP : P.card = S.card^2:=by simp [P,pow_two]
  have h1:=card_union_le D T
  have h2:=card_union_le (D ∪ T) Z
  change ((P ×ˢ P).filter fun x=>x.1.1 + x.2.1 = x.1.2 + x.2.2).card ≤ _
  exact (card_le_card incl).trans (by omega)
def da (x : K) : K × K:=(x,x⁻¹)
theorem nP (x : K) : da (-x) = -da x:=by simp [da]
def aX (K : Type*) [Field K] [Fintype K] [DecidableEq K] : Fs (K × K):=
  univ.image (fun x : Kˣ=>da (x : K))
theorem mN [Fintype K] [DecidableEq K] : (aX K).card = Fintype.card Kˣ:=by
  classical
  change (univ.image (fun x : Kˣ=>da (x : K))).card = _
  rw [card_image_of_injective]
  · simp
  · intro x y hxy
    exact Units.ext (congrArg Prod.fst hxy)
theorem dj [Fintype K] [DecidableEq K] :
    (aX K).addEnergy (aX K) ≤ 3 * (Fintype.card Kˣ)^2:=by
  classical
  rw [← mN]
  apply kp
  rintro _ ha _ hb _ hc _ hd eq
  obtain ⟨a,_,rfl⟩:=mem_image.mp ha
  obtain ⟨b,_,rfl⟩:=mem_image.mp hb
  obtain ⟨c,_,rfl⟩:=mem_image.mp hc
  obtain ⟨d,_,rfl⟩:=mem_image.mp hd
  have hs : (a : K) + b = c + d:=congrArg Prod.fst eq
  have hr : (a : K)⁻¹ + (b : K)⁻¹ = (c : K)⁻¹ + (d : K)⁻¹:=congrArg Prod.snd eq
  by_cases zero : (a : K) + b = 0
  · have zero':=hs.symm.trans zero
    obtain h₁ : (b : K) = -(a : K):=by linear_combination zero
    obtain h₂ : (d : K) = -(c : K):=by linear_combination zero'
    exact Or.inl ⟨(congrArg da h₁).trans (nP _),(congrArg da h₂).trans (nP _)⟩
  · rcases eu a.ne_zero b.ne_zero c.ne_zero d.ne_zero hs hr zero with
      ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Or.inr (Or.inl ⟨congrArg da h₁,congrArg da h₂⟩)
    · exact Or.inr (Or.inr ⟨congrArg da h₁,congrArg da h₂⟩)
theorem zmod_hyperbola_energy (p : ℕ) [Fact p.Prime] :
    (aX (Zm p)).addEnergy (aX (Zm p)) ≤ 3 * p ^ 2:=by
  apply (dj (K:=Zm p)).trans
  rw [ZMod.card_units]
  gcongr
  omega
end DaviesKloosterman
end
section
open Finset ComplexConjugate
namespace OMA.DaviesKloosterman
variable {p : ℕ} [NeZero p]
noncomputable def char (a x : Zm p × Zm p) : ℂ:=
  ZMod.stdAddChar (x.1*a.1+x.2*a.2)
noncomputable def fourierSum (s : Fs (Zm p × Zm p)) (a : Zm p × Zm p) : ℂ:=
  ∑ x ∈ s,char a x
theorem rI (a x y : Zm p × Zm p) :
    char a (x+y) = char a x * char a y:=by
  unfold char
  rw [← AddChar.map_add_eq_mul]
  congr 1
  simp [add_mul]
  ring
theorem rH (a x : Zm p × Zm p) : char a (-x) = conj (char a x):=by
  unfold char
  simp only [Prod.fst_neg,Prod.snd_neg,neg_mul,← neg_add,ZMod.stdAddChar_apply,
    AddChar.map_neg_eq_inv]
  exact Circle.coe_inv_eq_conj _
theorem nB (x : Zm p × Zm p) :
    ∑ a : Zm p × Zm p,char a x = if x=0 then (p:ℂ)^2 else 0:=by
  have single (t : Zm p) : ∑ a : Zm p,ZMod.stdAddChar (t*a) =
      if t=0 then (p:ℂ) else 0:=by
    split_ifs with h
    · simp [h]
    · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p h)
  rw [Fintype.sum_prod_type]
  simp only [char,AddChar.map_add_eq_mul,← Finset.mul_sum,← Finset.sum_mul,single]
  rcases x with ⟨x,y⟩
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx,hy,Prod.ext_iff,pow_two]
theorem kF {I J : Type*} (s : Fs I) (t : Fs J)
    (f : I->ℂ) (g : J->ℂ) :
    ∑ z ∈ s ×ˢ t,f z.1*g z.2 = (∑ i ∈ s,f i)*(∑ j ∈ t,g j):=by
  rw [Finset.sum_product,Finset.sum_mul_sum]
theorem jd (s : Fs (Zm p × Zm p)) :
    ∑ a : Zm p × Zm p,‖fourierSum s a‖ ^ 4 = (p:ℝ)^2 * s.addEnergy s:=by
  classical
  let nQ:=s ×ˢ s
  let rT:=nQ ×ˢ nQ
  let sx (z : ((Zm p × Zm p) × (Zm p × Zm p)) ×
      ((Zm p × Zm p) × (Zm p × Zm p))):=z.1.1 + z.2.1 - (z.1.2 + z.2.2)
  have oS (a : Zm p × Zm p) : (‖fourierSum s a‖:ℂ)^4 =
      ∑ z ∈ rT,char a (sx z):=by
    have pc:=kF s s (char a) (fun x=>conj (char a x))
    change ∑ z ∈ nQ,char a z.1 * conj (char a z.2) = _ at pc
    have dc:=kF nQ nQ (fun z=>char a z.1 * conj (char a z.2))
       (fun z=>char a z.1 * conj (char a z.2))
    rw [pc,← map_sum] at dc
    change ∑ z ∈ rT,_ = (fourierSum s a * conj (fourierSum s a)) *
      (fourierSum s a * conj (fourierSum s a)) at dc
    simp only [Complex.mul_conj'] at dc
    calc
      _ = (‖fourierSum s a‖:ℂ)^2 * (‖fourierSum s a‖:ℂ)^2:=by ring
      _ = _:=dc.symm.trans <| Finset.sum_congr rfl (fun z _=>by
        simp only [sx,sub_eq_add_neg,rI,rH,map_mul]
        ring)
  apply Complex.ofReal_injective
  push_cast
  simp_rw [oS]
  rw [Finset.sum_comm]
  simp only [nB]
  have tx : s.addEnergy s = (rT.filter fun z=>sx z=0).card:=by
    unfold Finset.addEnergy
    simp only [sx,sub_eq_zero,rT,nQ]
  rw [tx,← Finset.sum_filter]
  simp [mul_comm]
end OMA.DaviesKloosterman
end
section
namespace OMA.DaviesKloosterman
open Finset
open _root_.OMACombCase2.DaviesKloosterman
variable {p : ℕ} [Fact p.Prime]
def dn (a : Zm p × Zm p) (t : (Zm p)ˣ) : Zm p × Zm p:=
  (a.1 * (t : Zm p),a.2 * ((t⁻¹ : (Zm p)ˣ) : Zm p))
theorem fS {a : Zm p × Zm p} (ha : a ≠ 0) :
    Function.Injective (dn a):=by
  intro u v huv
  by_cases h : a.1 = 0
  · have hn : a.2 ≠ 0:=fun hz=>ha (Prod.ext h hz)
    have e : ((u⁻¹ : (Zm p)ˣ) : Zm p) = ((v⁻¹ : (Zm p)ˣ) : Zm p):=
      mul_left_cancel₀ hn (congrArg Prod.snd huv)
    exact inv_injective (Units.ext e)
  · exact Units.ext (mul_left_cancel₀ h (congrArg Prod.fst huv))
theorem cD (a : Zm p × Zm p) :
    fourierSum (aX (Zm p)) a =
      ∑ u : (Zm p)ˣ,char a (da (u : Zm p)):=by
  unfold fourierSum aX
  apply Finset.sum_image
  intro u _ v _ eq
  exact Units.ext (congrArg Prod.fst eq)
theorem fu (a : Zm p × Zm p) (t : (Zm p)ˣ) :
    fourierSum (aX (Zm p)) (dn a t) =
      fourierSum (aX (Zm p)) a:=by
  rw [cD,cD]
  calc
    _ = ∑ u : (Zm p)ˣ,char a (da (((t * u : (Zm p)ˣ)) : Zm p)):=by
      apply sum_congr rfl
      intro u _
      unfold char da dn
      congr 1
      simp only [Units.val_mul,Units.val_inv_eq_inv_val,mul_inv_rev]
      ring
    _ = _:=Equiv.sum_comp (Equiv.mulLeft t) (fun u : (Zm p)ˣ=>char a (da (u : Zm p)))
theorem gN {a : Zm p × Zm p} (ha : a ≠ 0) :
    (Fintype.card (Zm p)ˣ : ℝ) * ‖fourierSum (aX (Zm p)) a‖ ^ 4 ≤
      ∑ b : Zm p × Zm p,‖fourierSum (aX (Zm p)) b‖ ^ 4:=by
  let O:=Finset.univ.image (dn a)
  let F:=fun b : Zm p × Zm p=>‖fourierSum (aX (Zm p)) b‖ ^ 4
  calc
    _ = ∑ b ∈ O,F b:=by
      rw [Finset.sum_image (fun u _ v _ huv=>fS ha huv)]
      simp [F,fu]
    _ ≤ _:=Finset.sum_le_univ_sum_of_nonneg (fun b=>by dsimp [F]; positivity)
theorem dO {a : Zm p × Zm p} (ha : a ≠ 0) :
    ‖fourierSum (aX (Zm p)) a‖ ^ 4 ≤ 3 * (p : ℝ) ^ 3:=by
  have aI:=gN ha
  rw [jd] at aI
  have kq : ((aX (Zm p)).addEnergy (aX (Zm p)) : ℝ) ≤
      3 * (Fintype.card (Zm p)ˣ : ℝ)^2:=by exact_mod_cast dj (K:=Zm p)
  have sM:=aI.trans (mul_le_mul_of_nonneg_left kq (sq_nonneg _))
  have eN : (0 : ℝ) < Fintype.card (Zm p)ˣ:=by exact_mod_cast Fintype.card_pos
  have hp : (Fintype.card (Zm p)ˣ : ℝ) ≤ p:=by
    exact_mod_cast (ZMod.card_units p ▸ Nat.sub_le p 1)
  apply (mul_le_mul_iff_right₀ eN).mp
  calc
    _ ≤ _:=sM
    _ = (Fintype.card (Zm p)ˣ : ℝ) * (3 * (p:ℝ)^2 * Fintype.card (Zm p)ˣ):=by ring
    _ ≤ (Fintype.card (Zm p)ˣ : ℝ) * (3 * (p:ℝ)^2 * p):=by gcongr
    _ = _:=by ring
theorem fe {a b : Zm p} (hab : (a,b) ≠ (0,0)) :
    ‖∑ u : (Zm p)ˣ,ZMod.stdAddChar ((u : Zm p)*a + (u : Zm p)⁻¹*b)‖ ≤
      (3 : ℝ)^(1/4 : ℝ) * (p : ℝ)^(3/4 : ℝ):=by
  have h:=dO hab
  rw [cD] at h
  let X : ℝ:=‖∑ u : (Zm p)ˣ,ZMod.stdAddChar ((u : Zm p)*a + (u : Zm p)⁻¹*b)‖
  change X^4 ≤ 3*(p:ℝ)^3 at h
  have hX : 0 ≤ X:=norm_nonneg _
  change X ≤ _
  calc
    X = (X^4)^(1/4 : ℝ):=by
      rw [← Real.rpow_natCast X 4,← Real.rpow_mul hX]
      norm_num
    _ ≤ (3*(p:ℝ)^3)^(1/4 : ℝ):=Real.rpow_le_rpow (by positivity) h (by norm_num)
    _ = _:=by
      rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_natCast (p:ℝ) 3,
        ← Real.rpow_mul (by positivity : (0:ℝ) ≤ p)]
      norm_num
end OMA.DaviesKloosterman
end
section
namespace OMA.DaviesKloosterman
def av (q : ℕ) (T : ℝ) : Prop:=∀ [NeZero q],∀ a b : Zm q,
  IsUnit a->‖unitSum q a b‖ ≤ T
theorem pj {p : ℕ} (hp : p.Prime) :
    av p ((3:ℝ)^(1/4:ℝ)*(p:ℝ)^(3/4:ℝ)):=by
  let : Fact p.Prime:=⟨hp⟩
  intro _ a b ha
  have hab : (a,b) ≠ (0,0):=fun h=>ha.ne_zero (congrArg Prod.fst h)
  simpa only [unitSum,Units.val_inv_eq_inv_val,mul_comm a,mul_comm b] using
    fe hab
theorem qE : av 1 1:=by
  intro _ a b _
  simp [unitSum,Subsingleton.elim a 0,Subsingleton.elim b 0]
theorem nM {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (cop : m.Coprime n)
    {A B : ℝ} (hA : av m A) (hB : av n B) : av (m*n) (A*B):=by
  let : NeZero m:=⟨hm.ne'⟩
  let : NeZero n:=⟨hn.ne'⟩
  intro _ a b ha
  let r:=m.gcdA n
  let s:=m.gcdB n
  have bez : (m:ℤ)*r+(n:ℤ)*s=1:=by
    rw [← Nat.gcd_eq_gcd_ab,cop.gcd_eq_one]
    rfl
  have sm : IsUnit (s:Zm m):=by
    have eq:=congrArg (Int.castRingHom (Zm m)) bez
    have inv : (n:Zm m)*(s:Zm m)=1:=by simpa using eq
    exact (IsUnit.mul_iff.mp (inv ▸ isUnit_one)).2
  have rn : IsUnit (r:Zm n):=by
    have eq:=congrArg (Int.castRingHom (Zm n)) bez
    have inv : (m:Zm n)*(r:Zm n)=1:=by simpa using eq
    exact (IsUnit.mul_iff.mp (inv ▸ isUnit_one)).2
  let e:=ZMod.chineseRemainder cop
  have im : IsUnit (e a):=ha.map e.toMonoidHom
  have left : IsUnit (e a).1:=im.map (MonoidHom.fst _ _)
  have right : IsUnit (e a).2:=im.map (MonoidHom.snd _ _)
  rw [oA cop r s bez,norm_mul]
  exact mul_le_mul (hA _ _ (sm.mul left)) (hB _ _ (rn.mul right)) (norm_nonneg _)
    ((norm_nonneg _).trans (hA _ 0 (sm.mul left)))
theorem gx (F : ℕ->ℝ) (h1 : 1 ≤ F 1)
    (lz : ∀ a b : ℕ,1 < a->1 < b->a.Coprime b->F a * F b ≤ F (a*b))
    (localBound : ∀ p k : ℕ,p.Prime->0 < k->av (p^k) (F (p^k))) :
    ∀ q : ℕ,av q (F q):=by
  refine Nat.recOnPosPrimePosCoprime (motive:=fun q=>av q (F q)) localBound ?_ ?_ ?_
  · intro inst
    exact (inst.out rfl).elim
  · intro _ a b ha
    exact (qE a b ha).trans h1
  · intro a b ha hb h ia ib inst x y hx
    have m:=nM (by omega : 0 < a) (by omega : 0 < b) h ia ib
    exact (m x y hx).trans (lz a b ha hb h)
end OMA.DaviesKloosterman
end
section
namespace OMA.DaviesGauss
open Finset
open OMA.DaviesKloosterman
variable {q : ℕ} [NeZero q]
def fy (h : Odd q) : Zm q:=↑((ZMod.unitOfCoprime 2 h.coprime_two_left)⁻¹)
omit [NeZero q] in
lemma lY (h : Odd q) : 2 * fy h = 1:=by
  exact (ZMod.unitOfCoprime 2 h.coprime_two_left).val_inv
noncomputable def modComplete (q : ℕ) [NeZero q] (s b : Zm q) : ℂ:=
  ∑ x : Zm q,ZMod.stdAddChar (s*x^2 + b*x)
theorem iC (h : Odd q) (s : (Zm q)ˣ) (b : Zm q) :
    modComplete q s b =
      ZMod.stdAddChar (-(b^2 * (fy h)^2 * (↑(s⁻¹) : Zm q))) * modGauss q s:=by
  let t:=b * fy h * (↑(s⁻¹) : Zm q)
  have pT : (s : Zm q) * (↑(s⁻¹) : Zm q) = 1:=s.val_inv
  have sW : 2*(s : Zm q)*t=b:=by
    calc
      _ = b*(2*fy h)*((s : Zm q)*↑(s⁻¹)):=by dsimp [t]; ring
      _ = _:=by rw [lY h,pT,mul_one,mul_one]
  have rF : (s : Zm q)*t^2 = b^2*(fy h)^2*↑(s⁻¹):=by
    calc
      _ = (b^2*(fy h)^2*↑(s⁻¹))*((s : Zm q)*↑(s⁻¹)):=by dsimp [t]; ring
      _ = _:=by rw [pT,mul_one]
  have aB (x : Zm q) : (s : Zm q)*x^2 + b*x =
      -(b^2*(fy h)^2*↑(s⁻¹)) + (s : Zm q)*(x+t)^2:=by
    calc
      _ = (s : Zm q)*x^2+(2*(s : Zm q)*t)*x:=by rw [sW]
      _ = -((s : Zm q)*t^2) + (s : Zm q)*(x+t)^2:=by ring
      _ = _:=by rw [rF]
  simp only [modComplete,modGauss,aB,AddChar.map_add_eq_mul,← mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.addRight t) (fun x : Zm q=>ZMod.stdAddChar ((s : Zm q)*x^2))
def kL (h : Odd q) (b : Fin 4->Zm q) : Zm q:=
  -(∑ i,b i ^ 2) * (fy h)^2
noncomputable def modMultiplier (q : ℕ) [NeZero q] (n : Zm q) (b : Fin 4->Zm q) : ℂ:=
  ∑ s : (Zm q)ˣ,ZMod.stdAddChar (-(s : Zm q)*n) * ∏ i : Fin 4,modComplete q s (b i)
theorem modComplete_product_raw (s : Zm q) (b : Fin 4->Zm q) :
    ∏ i : Fin 4,modComplete q s (b i) =
      ∑ x : Fin 4->Zm q,ZMod.stdAddChar (s*(∑ i,x i^2) + ∑ i,b i*x i):=by
  unfold modComplete
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fin.prod_univ_four,Fin.sum_univ_four,Fin.sum_univ_four]
  simp only [← AddChar.map_add_eq_mul]
  congr 1
  ring
theorem eH (h : Odd q)
    (fourth : ∀ s : (Zm q)ˣ,(modGauss q s)^4 = (q:ℂ)^2)
    (s : (Zm q)ˣ) (b : Fin 4->Zm q) :
    ∏ i : Fin 4,modComplete q s (b i) =
      (q:ℂ)^2 * ZMod.stdAddChar (kL h b * (↑(s⁻¹):Zm q)):=by
  simp_rw [iC h s]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,fourth s]
  rw [mul_comm]
  congr 1
  rw [Fin.prod_univ_four,kL,Fin.sum_univ_four]
  simp only [← AddChar.map_add_eq_mul]
  congr 1
  ring
theorem fO (h : Odd q)
    (fourth : ∀ s : (Zm q)ˣ,(modGauss q s)^4 = (q:ℂ)^2)
    (n : Zm q) (b : Fin 4->Zm q) :
    modMultiplier q n b = (q:ℂ)^2 * unitSum q (-n) (kL h b):=by
  unfold modMultiplier unitSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [eH h fourth s b,mul_left_comm,← AddChar.map_add_eq_mul]
  congr 2
  ring
theorem iA (h : Odd q)
    (fourth : ∀ s : (Zm q)ˣ,(modGauss q s)^4 = (q:ℂ)^2)
    {T : ℝ} (aI : av q T)
    (n : Zm q) (hn : IsUnit n) (b : Fin 4->Zm q) :
    ‖modMultiplier q n b‖ ≤ (q:ℝ)^2*T:=by
  rw [fO h fourth,norm_mul,norm_pow,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (aI _ _ hn.neg) (sq_nonneg _)
end OMA.DaviesGauss
end
section
namespace OMA.KloostermanPower
open Finset
variable {R : Type*} [CommRing R]
def aB (a b : R) (u : Rˣ) : R:=a*(u : R) + b*((u⁻¹ : Rˣ) : R)
noncomputable def kloosterman [Fintype Rˣ] (ψ : AddChar R ℂ) (a b : R) : ℂ:=
  ∑ u : Rˣ,ψ (aB a b u)
def fN (t : R) (ht : t^2=0) (y : R) : Rˣ where
  val:=1+t*y
  inv:=1-t*y
  val_inv:=by linear_combination -y^2*ht
  inv_val:=by linear_combination -y^2*ht
theorem oG (a b t y : R) (ht : t^2=0) (u : Rˣ) :
    aB a b (u*fN t ht y) =
      aB a b u + y*(t*(a*(u : R)-b*((u⁻¹ : Rˣ) : R))):=by
  change a*((u : R)*(1+t*y)) + b*((1-t*y)*((u⁻¹ : Rˣ) : R)) = _
  unfold aB
  ring
theorem gi (t a b : R) (u : Rˣ) :
    t*(a*(u : R)-b*((u⁻¹ : Rˣ) : R))=0 ↔ t*(a*(u : R)^2-b)=0:=by
  have qG : t*(a*(u : R)-b*((u⁻¹ : Rˣ) : R))*(u : R) = t*(a*(u : R)^2-b):=by
    calc
      _ = t*(a*(u : R)^2 - b*(((u⁻¹ : Rˣ) : R)*(u : R))):=by ring
      _ = _:=by simp
  rw [← qG,u.mul_left_eq_zero]
theorem la [Fintype R] [Fintype Rˣ] [DecidableEq R] (ψ : AddChar R ℂ)
    (hψ : ψ.IsPrimitive) (a b t : R) (ht : t^2=0) :
    kloosterman ψ a b =
      ∑ u ∈ univ.filter (fun u : Rˣ=>t*(a*(u : R)^2-b)=0),ψ (aB a b u):=by
  classical
  let f (u : Rˣ):=ψ (aB a b u)
  let D (u : Rˣ):=t*(a*(u : R)-b*((u⁻¹ : Rˣ) : R))
  let N : ℂ:=Fintype.card R
  have hN : N ≠ 0:=by dsimp [N]; exact_mod_cast (Fintype.card_ne_zero : Fintype.card R ≠ 0)
  have ow (y : R) : (∑ u : Rˣ,f u*ψ (y*D u)) = kloosterman ψ a b:=by
    calc
      _ = ∑ u : Rˣ,f (u*fN t ht y):=by
        apply sum_congr rfl
        intro u _
        simp [f,D,oG,AddChar.map_add_eq_mul]
      _ = _:=Equiv.sum_comp (Equiv.mulRight (fN t ht y)) f
  have orth (u : Rˣ) : ∑ y : R,ψ (y*D u) = if D u=0 then N else 0:=by
    rw [AddChar.sum_mulShift _ hψ]
    split_ifs <;> simp [N]
  apply mul_left_cancel₀ hN
  calc
    N*kloosterman ψ a b = ∑ y : R,∑ u : Rˣ,f u*ψ (y*D u):=by simp [ow,N,nsmul_eq_mul]
    _ = ∑ u : Rˣ,f u*(∑ y : R,ψ (y*D u)):=by rw [sum_comm]; simp_rw [mul_sum]
    _ = N*(∑ u ∈ univ.filter (fun u : Rˣ=>t*(a*(u : R)^2-b)=0),ψ (aB a b u)):=by
      rw [sum_filter,mul_sum]
      apply sum_congr rfl
      intro u _
      rw [orth u]
      by_cases h : D u=0
      · simp [h,(gi t a b u).mp h,f,mul_comm]
      · have hn : t*(a*(u : R)^2-b) ≠ 0:=fun hz=>h ((gi t a b u).mpr hz)
        simp [h,hn]
end OMA.KloostermanPower
end
section
namespace OMA.KloostermanPower
open Finset
def fI (H L : ℕ) : Zm (H*L) →+* Zm L:=ZMod.castHom (dvd_mul_left L H) _
theorem mC (H L : ℕ) [NeZero H] [NeZero L] (x : Zm (H*L)) :
    (H : Zm (H*L))*x=0 ↔ fI H L x=0:=by
  obtain ⟨k,rfl⟩:=ZMod.natCast_zmod_surjective x
  rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff,map_natCast,ZMod.natCast_eq_zero_iff]
  exact Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero (NeZero.ne H))
noncomputable def unitRoots (L : ℕ) [NeZero L] (a b : Zm L) : Fs (Zm L):=
  by classical exact univ.filter (fun x=>IsUnit x /\ a*x^2=b)
noncomputable def stationaryUnits (H L : ℕ) [NeZero H] [NeZero L] (a b : Zm (H*L)) :
    Fs (Zm (H*L))ˣ:=
  by classical exact univ.filter (fun u : (Zm (H*L))ˣ=>(H : Zm (H*L))*(a*(u : Zm (H*L))^2-b)=0)
theorem iw (H L : ℕ) [NeZero H] [NeZero L] (a b : Zm (H*L)) :
    (stationaryUnits H L a b).card ≤ (unitRoots L (fI H L a) (fI H L b)).card*H:=by
  classical
  let D:=fI H L
  let T:=unitRoots L (D a) (D b)
  let S:=stationaryUnits H L a b
  have hL:=Nat.pos_of_ne_zero (NeZero.ne L)
  have inT (u : S) : D (u.val : Zm (H*L)) ∈ T:=by
    obtain h:=(mem_filter.mp u.property).2
    have red:=(mC H L _).mp h
    simp only [map_sub,map_mul,map_pow,sub_eq_zero] at red
    exact mem_filter.mpr ⟨mem_univ _,u.val.isUnit.map D,red⟩
  let f (u : S) : T × Fin H:=
    (⟨D (u.val : Zm (H*L)),inT u⟩,
      ⟨(u.val : Zm (H*L)).val/L,(Nat.div_lt_iff_lt_mul hL).mpr (ZMod.val_lt _)⟩)
  have f_inj : Function.Injective f:=by
    intro u v h
    have hc : D (u.val : Zm (H*L)) = D (v.val : Zm (H*L)):=congrArg (fun z : T × Fin H=>z.1.val) h
    have hd : (u.val : Zm (H*L)).val/L = (v.val : Zm (H*L)).val/L:=
      congrArg (fun z : T × Fin H=>z.2.val) h
    have comp (x : Zm (H*L)) : (D x).val = x.val % L:=by
      calc
        _ = (D (x.val : Zm (H*L))).val:=by rw [ZMod.natCast_zmod_val]
        _ = _:=by rw [map_natCast,ZMod.val_natCast]
    have hr:=congrArg ZMod.val hc
    rw [comp,comp] at hr
    apply Subtype.ext
    apply Units.ext
    apply ZMod.val_injective
    calc
      _ = (u.val : Zm (H*L)).val%L + L*((u.val : Zm (H*L)).val/L):=(Nat.mod_add_div _ _).symm
      _ = (v.val : Zm (H*L)).val%L + L*((v.val : Zm (H*L)).val/L):=by rw [hr,hd]
      _ = _:=Nat.mod_add_div _ _
  simpa [S,T,D] using Fintype.card_le_of_injective f f_inj
theorem fs (H L : ℕ) [NeZero H] [NeZero L] (div : L ∣ H)
    (a b : Zm (H*L)) :
    ‖kloosterman ZMod.stdAddChar a b‖ ≤ (unitRoots L (fI H L a) (fI H L b)).card*(H : ℝ):=by
  classical
  have nil : (H : Zm (H*L))^2 = 0:=by
    rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff,pow_two]
    exact Nat.mul_dvd_mul_left _ div
  rw [la _ (ZMod.isPrimitive_stdAddChar _) a b (H : Zm (H*L)) nil]
  let S:=stationaryUnits H L a b
  change ‖∑ u ∈ S,ZMod.stdAddChar (aB a b u)‖ ≤ _
  calc
    _ ≤ ∑ u ∈ S,‖ZMod.stdAddChar (aB a b u)‖:=norm_sum_le _ _
    _ = (S.card : ℝ):=by simp [ZMod.stdAddChar_apply,Circle.norm_coe]
    _ ≤ _:=by exact_mod_cast iw H L a b
end OMA.KloostermanPower
end
section
namespace OMA.KloostermanPower
open Finset
theorem en {p l : ℕ} [Fact p.Prime] (hl : 0 < l) (x : Zm (p^l)) :
    IsUnit x ↔ ZMod.castHom (dvd_pow_self p hl.ne') (Zm p) x ≠ 0:=by
  obtain ⟨n,rfl⟩:=ZMod.natCast_zmod_surjective x
  rw [ZMod.isUnit_iff_coprime,Nat.coprime_pow_right_iff hl,Nat.coprime_comm,
    (Fact.out : p.Prime).coprime_iff_not_dvd,map_natCast,ne_eq,ZMod.natCast_eq_zero_iff]
theorem pn {p l : ℕ} [Fact p.Prime] (bl : 2 < p) (hl : 0 < l)
    {x y : Zm (p^l)} (hx : IsUnit x) (hxy : x^2=y^2) : x=y \/ x = -y:=by
  let D:=ZMod.castHom (dvd_pow_self p hl.ne') (Zm p)
  have h2 : (2 : Zm p) ≠ 0:=by
    change ((2 : ℕ) : Zm p) ≠ 0
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact fun h=>bl.not_ge (Nat.le_of_dvd (by decide) h)
  have tK : IsUnit (x-y) \/ IsUnit (x+y):=by
    by_contra! hn
    have hm : D (x-y)=0:=by by_contra hz; exact hn.1 ((en hl _).mpr hz)
    have hp : D (x+y)=0:=by by_contra hz; exact hn.2 ((en hl _).mpr hz)
    have dx : D x ≠ 0:=(en hl _).mp hx
    apply mul_ne_zero h2 dx
    calc
      2*D x = D (x-y)+D (x+y):=by rw [map_sub,map_add]; ring
      _ = 0:=by rw [hm,hp,add_zero]
  have prod : (x-y)*(x+y)=0:=by linear_combination hxy
  rcases tK with hm|hp
  · exact Or.inr (eq_neg_of_add_eq_zero_left (hm.mul_right_eq_zero.mp prod))
  · exact Or.inl (sub_eq_zero.mp (hp.mul_left_eq_zero.mp prod))
theorem it {p l : ℕ} [Fact p.Prime] (bl : 2 < p) (hl : 0 < l)
    {a b : Zm (p^l)} (ha : IsUnit a) : (unitRoots (p^l) a b).card ≤ 2:=by
  classical
  let S:=unitRoots (p^l) a b
  by_cases h : S.Nonempty
  · obtain ⟨y,hy⟩:=h
    have sub : S ⊆ {y,-y}:=by
      intro x hx
      obtain ⟨hux,hex⟩:=(mem_filter.mp hx).2
      have hey:=(mem_filter.mp hy).2.2
      have sq : x^2=y^2:=ha.mul_right_inj.mp (hex.trans hey.symm)
      simpa using pn bl hl hux sq
    exact (card_le_card sub).trans (by simpa using (card_insert_le y ({-y} : Fs (Zm (p^l)))))
  · change S.card ≤ 2
    simp [not_nonempty_iff_eq_empty.mp h]
theorem ik (p h l : ℕ) [Fact p.Prime] (bl : 2 < p) (hl : 0 < l) (hle : l ≤ h)
    (a b : Zm (p^h*p^l)) (ha : IsUnit a) :
    ‖kloosterman ZMod.stdAddChar a b‖ ≤ 2*(p : ℝ)^h:=by
  have aI:=fs (p^h) (p^l) (pow_dvd_pow p hle) a b
  have n:=it (b:=fI (p^h) (p^l) b) bl hl (ha.map (fI (p^h) (p^l)))
  have nr : ((unitRoots (p^l) (fI (p^h) (p^l) a) (fI (p^h) (p^l) b)).card : ℝ) ≤ 2:=
    by exact_mod_cast n
  push_cast at aI
  exact aI.trans (mul_le_mul_of_nonneg_right nr (by positivity))
end OMA.KloostermanPower
end
section
namespace OMA.KloostermanPower
open Finset
theorem ll {R : Type*} [CommRing R] [Fintype Rˣ] (ψ : AddChar R ℂ) (a b : R) :
    kloosterman ψ a b = kloosterman ψ b a:=by
  calc
    _ = ∑ u : Rˣ,ψ (aB b a u⁻¹):=by
      unfold kloosterman
      apply sum_congr rfl
      intro u _
      simp [aB,add_comm]
    _ = _:=Equiv.sum_comp (Equiv.inv Rˣ) (fun u=>ψ (aB b a u))
theorem dd (p r : ℕ) [Fact p.Prime] (bl : 2 < p) (hr : 2 ≤ r)
    (a b : Zm (p^r)) (hu : IsUnit a \/ IsUnit b) :
    ‖kloosterman ZMod.stdAddChar a b‖ ≤ 2*(p : ℝ)^(r-r/2):=by
  let h:=r-r/2
  let l:=r/2
  have hl : 0 < l:=by dsimp [l]; omega
  have hle : l ≤ h:=by dsimp [h,l]; omega
  have su (N : ℕ) [NeZero N] (hm : N=p^h*p^l) (x y : Zm N) (hu : IsUnit x \/ IsUnit y) :
      ‖kloosterman ZMod.stdAddChar x y‖ ≤ 2*(p : ℝ)^h:=by
    subst N
    rcases hu with hx | hy
    · exact ik p h l bl hl hle x y hx
    · rw [ll]
      exact ik p h l bl hl hle y x hy
  apply su (p^r) _ a b hu
  rw [← pow_add]
  congr 1
  dsimp [h,l]
  omega
theorem odd_prime_power_three_quarters (p r : ℕ) [Fact p.Prime] (bl : 2 < p) (hr : 2 ≤ r)
    (a b : Zm (p^r)) (hu : IsUnit a \/ IsUnit b) :
    ‖kloosterman ZMod.stdAddChar a b‖ ≤ 2*(((p^r : ℕ) : ℝ)^(3/4 : ℝ)):=by
  have ex : 4*(r-r/2) ≤ 3*r:=by omega
  have eR : (4 : ℝ)*((r-r/2 : ℕ) : ℝ) ≤ 3*(r : ℝ):=by exact_mod_cast ex
  have po : (1 : ℝ) ≤ p:=by exact_mod_cast (le_trans (by decide : 1 ≤ 2) bl.le)
  apply (dd p r bl hr a b hu).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Nat.cast_pow,← Real.rpow_natCast (p : ℝ) r,← Real.rpow_mul (Nat.cast_nonneg _),
    ← Real.rpow_natCast (p : ℝ) (r-r/2)]
  exact Real.rpow_le_rpow_of_exponent_le po (by linarith)
end OMA.KloostermanPower
end
section
namespace OMA.KloostermanPower
open Finset Filter
theorem kD (A ε : ℝ) (hA : 1 ≤ A) (hε : 0 < ε) :
    ∃ C > (0 : ℝ),∀ q : ℕ,0 < q->A^q.primeFactors.card ≤ C*(q : ℝ)^ε:=by
  have tE : Tendsto (fun n : ℕ=>(n : ℝ)^ε) atTop atTop:=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  obtain ⟨T,hT⟩:=eventually_atTop.mp (tE.eventually_ge_atTop A)
  have hA0 : 0 < A:=lt_of_lt_of_le zero_lt_one hA
  refine ⟨A^T,pow_pos hA0 _,fun q hq=>?_⟩
  let S:=q.primeFactors
  have bC : S.filter (fun p=>p < T) ⊆ range T:=
    fun p hp=>mem_range.mpr (mem_filter.mp hp).2
  have sc : (S.filter (fun p=>p < T)).card ≤ T:=by simpa using card_le_card bC
  have rad : (∏ p ∈ S,(p : ℝ)) ≤ (q : ℝ):=by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have ja (p : ℕ) (hp : p ∈ S) :
      A ≤ (if p<T then A else 1)*(p : ℝ)^ε:=by
    by_cases h : p<T
    · have hp1 : (1 : ℝ) ≤ p:=by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
      simpa [h] using (le_mul_of_one_le_right hA0.le (Real.one_le_rpow hp1 hε.le))
    · simpa [h] using hT p (by omega)
  calc
    _ = ∏ _p ∈ S,A:=by simp [S]
    _ ≤ ∏ p ∈ S,(if p<T then A else 1)*(p : ℝ)^ε:=
      prod_le_prod (fun _ _=>hA0.le) ja
    _ = A^(S.filter (fun p=>p<T)).card*(∏ p ∈ S,(p : ℝ))^ε:=by
      rw [prod_mul_distrib,←prod_filter,prod_const,Real.finsetProd_rpow S _ (fun _ _=>Nat.cast_nonneg _) ε]
    _ ≤ _:=mul_le_mul (pow_le_pow_right₀ hA sc) (Real.rpow_le_rpow (by positivity) rad hε.le)
      (by positivity) (pow_nonneg hA0.le _)
theorem two_pow_card_primeFactors_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ),∀ q : ℕ,0 < q->(2 : ℝ)^q.primeFactors.card ≤ C*(q : ℝ)^ε:=
  kD 2 ε (by norm_num) hε
end OMA.KloostermanPower
end
section
open Finset
namespace OMA.DaviesKloosterman
noncomputable def localProduct (q : ℕ) : ℝ:=
  (2:ℝ)^q.primeFactors.card * ((ordProj[2] q : ℕ):ℝ)^(1/4:ℝ) * (q:ℝ)^(3/4:ℝ)
theorem mi {a b : ℕ} (ha : a≠0) (hb : b≠0) (h : a.Coprime b) :
    localProduct (a*b) = localProduct a * localProduct b:=by
  unfold localProduct
  rw [Nat.primeFactors_mul ha hb,Finset.card_union_of_disjoint h.disjoint_primeFactors,
    Nat.ordProj_mul 2 ha hb,pow_add]
  push_cast
  rw [Real.mul_rpow (by positivity : (0:ℝ) ≤ ordProj[2] a) (by positivity),
    Real.mul_rpow (by positivity : (0:ℝ) ≤ a) (by positivity)]
  ring
theorem nL (q : ℕ) : av q q:=by
  intro _ a b _
  calc
    _ ≤ ∑ u : (Zm q)ˣ,‖ZMod.stdAddChar (a*(u:Zm q) + b*((u⁻¹ : (Zm q)ˣ):Zm q))‖:=
      norm_sum_le _ _
    _ = Fintype.card (Zm q)ˣ:=by simp [ZMod.stdAddChar_apply,Circle.norm_coe]
    _ ≤ _:=by
      have h:=Fintype.card_le_of_injective _ (Units.val_injective (α:=Zm q))
      rw [ZMod.card] at h
      exact_mod_cast h
theorem ku {p : ℕ} (hp : p.Prime) :
    av p (2 * (p:ℝ)^(3/4:ℝ)):=by
  intro _ a b ha
  apply (pj hp a b ha).trans
  gcongr
  calc
    (3:ℝ)^(1/4:ℝ) ≤ (16:ℝ)^(1/4:ℝ):=by gcongr; norm_num
    _ = 2:=by
      rw [show (16:ℝ) = 2^(4:ℝ) by norm_num,← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
      norm_num
theorem jy {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    av (p^k) (localProduct (p^k)):=by
  by_cases rY : p=2
  · subst p
    have eq : localProduct (2^k) = 2 * (((2^k:ℕ):ℝ)):=by
      unfold localProduct
      rw [Nat.primeFactors_prime_pow hk.ne' Nat.prime_two,Finset.card_singleton,pow_one,
        Nat.ordProj_self_pow Nat.prime_two,mul_assoc,← Real.rpow_add (by positivity)]
      norm_num
    rw [eq]
    intro a b ha
    exact (nL _ _ _ ha).trans (by linarith [Nat.cast_nonneg (2^k) (α:=ℝ)])
  · have bl : 2 < p:=by have hh:=hp.two_le; omega
    have two_le : 2*((p^k:ℕ):ℝ)^(3/4:ℝ) ≤ localProduct (p^k):=by
      unfold localProduct
      rw [Nat.primeFactors_prime_pow hk.ne' hp,Finset.card_singleton,pow_one]
      have eN : 1 ≤ ((ordProj[2] (p^k) : ℕ):ℝ):=by exact_mod_cast Nat.ordProj_pos (p^k) 2
      have hh:=Real.one_le_rpow eN (by norm_num : (0:ℝ) ≤ 1/4)
      gcongr
      linarith
    by_cases one : k=1
    · have hbp : av (p^k) (2 * ((p^k:ℕ):ℝ)^(3/4:ℝ)):=by
        rw [one,pow_one]
        intro _ x y hy
        exact ku hp x y hy
      intro a b ha
      exact (hbp a b ha).trans two_le
    · let : Fact p.Prime:=⟨hp⟩
      intro a b ha
      exact (OMA.KloostermanPower.odd_prime_power_three_quarters p k bl (by omega) a b (Or.inl ha)).trans two_le
theorem gz (q : ℕ) : av q (localProduct q):=by
  have lz (a b : ℕ) (ha : 1 < a) (hb : 1 < b) (h : a.Coprime b) :
      localProduct a * localProduct b ≤ localProduct (a*b):=
    (mi (by omega) (by omega) h).ge
  intro inst a b ha
  exact gx localProduct (by simp [localProduct]) lz
    (fun _ _ hp hk=>jy hp hk) q a b ha
theorem ds (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0:ℝ),∀ q : ℕ,0 < q->av q
      (C * ((ordProj[2] q:ℕ):ℝ)^(1/4:ℝ) * (q:ℝ)^(3/4+ε:ℝ)):=by
  obtain ⟨C,hC,loss⟩:=OMA.KloostermanPower.two_pow_card_primeFactors_le_rpow ε hε
  refine ⟨C,hC,?_⟩
  intro q hq inst a b ha
  apply (gz q a b ha).trans
  unfold localProduct
  have pos : (0:ℝ) < q:=by exact_mod_cast hq
  rw [Real.rpow_add pos]
  calc
    _ ≤ (C*(q:ℝ)^ε)*((ordProj[2] q:ℕ):ℝ)^(1/4:ℝ)*(q:ℝ)^(3/4:ℝ):=by
      gcongr
      exact loss q hq
    _ = _:=by ring
end OMA.DaviesKloosterman
end
section
namespace OMA.DaviesGauss
open OMA.DaviesKloosterman
variable {q : ℕ} [NeZero q]
omit [NeZero q] in
theorem lP (h : Odd q) : ordProj[2] q = 1:=by
  rw [Nat.factorization_eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp h.coprime_two_left),
    pow_zero]
theorem aY (h : Odd q)
    (fourth : ∀ s : (Zm q)ˣ,(modGauss q s)^4 = (q:ℂ)^2)
    {C t : ℝ} (aI : av q (C*(q:ℝ)^t))
    (n : Zm q) (hn : IsUnit n) (b : Fin 4->Zm q) :
    ‖modMultiplier q n b‖ / (q:ℝ)^4 ≤ C*(q:ℝ)^(t-2):=by
  have hq : (0:ℝ) < q:=by exact_mod_cast NeZero.pos q
  apply (div_le_iff₀ (pow_pos hq 4)).mpr
  calc
    _ ≤ _:=iA h fourth aI n hn b
    _ = C*((q:ℝ)^2*(q:ℝ)^t):=by ring
    _ = C*((q:ℝ)^(t-2)*(q:ℝ)^4):=by
      rw [← Real.rpow_natCast (q:ℝ) 2,← Real.rpow_natCast (q:ℝ) 4,
        ← Real.rpow_add hq,← Real.rpow_add hq]
      congr 2
      ring
    _ = _:=by ring
theorem normalized_modMultiplier_odd (h : Odd q)
    (fourth : ∀ s : (Zm q)ˣ,(modGauss q s)^4 = (q:ℂ)^2)
    (n : Zm q) (hn : IsUnit n) (b : Fin 4->Zm q) :
    ‖modMultiplier q n b‖ / (q:ℝ)^4 ≤
      (2:ℝ)^q.primeFactors.card * (q:ℝ)^(-5/4:ℝ):=by
  have aI : av q ((2:ℝ)^q.primeFactors.card * (q:ℝ)^(3/4:ℝ)):=by
    intro inst a b' ha
    simpa only [localProduct,lP h,Nat.cast_one,Real.one_rpow,mul_one]
      using gz q a b' ha
  exact (show (3/4:ℝ)-2 = -5/4 by norm_num) ▸
    aY h fourth aI n hn b
theorem dg (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0:ℝ),∀ (m : ℕ) [NeZero m] (h : Odd m),
      (∀ s : (Zm m)ˣ,(modGauss m s)^4 = (m:ℂ)^2)->
      ∀ (n : Zm m),IsUnit n->∀ b : Fin 4->Zm m,
        ‖modMultiplier m n b‖ / (m:ℝ)^4 ≤ C*(m:ℝ)^(-5/4+ε):=by
  obtain ⟨C,hC,cE⟩:=ds ε hε
  refine ⟨C,hC,?_⟩
  intro m _ h fourth n hn b
  have aI : av m (C*(m:ℝ)^(3/4+ε:ℝ)):=by
    intro inst a b' ha
    simpa only [lP h,Nat.cast_one,Real.one_rpow,mul_one]
      using cE m (NeZero.pos m) a b' ha
  exact (show (3/4+ε:ℝ)-2 = -5/4+ε by ring) ▸
    aY h fourth aI n hn b
end OMA.DaviesGauss
end
section
namespace OMA.DaviesGauss
open Finset
variable {m n : ℕ} [NeZero m] [NeZero n]
theorem il (h : m.Coprime n) (r t : ℤ)
    (bez : (m:ℤ)*r+(n:ℤ)*t=1) (s b : Zm (m*n)) :
    let e:=ZMod.chineseRemainder h
    modComplete (m*n) s b =
      modComplete m ((t:Zm m)*(e s).1) ((t:Zm m)*(e b).1) *
      modComplete n ((r:Zm n)*(e s).2) ((r:Zm n)*(e b).2):=by
  classical
  let e:=ZMod.chineseRemainder h
  let f (x : Zm m):=ZMod.stdAddChar ((t:Zm m)*(e s).1*x^2 + (t:Zm m)*(e b).1*x)
  let g (y : Zm n):=ZMod.stdAddChar ((r:Zm n)*(e s).2*y^2 + (r:Zm n)*(e b).2*y)
  change _ = (∑ x,f x) * (∑ y,g y)
  rw [Fintype.sum_mul_sum,← Fintype.sum_prod_type (fun z : Zm m × Zm n=>f z.1*g z.2)]
  apply Fintype.sum_equiv e.toEquiv
  intro x
  rw [OMA.DaviesKloosterman.split_character h r t bez]
  change _ = f (e x).1 * g (e x).2
  simp only [f,g,e,pow_two,map_add,map_mul,Prod.fst_add,Prod.snd_add,Prod.fst_mul,
    Prod.snd_mul,mul_add,mul_assoc]
theorem fx (h : m.Coprime n) (r t : ℤ)
    (bez : (m:ℤ)*r+(n:ℤ)*t=1) (N : Zm (m*n)) (b : Fin 4->Zm (m*n)) :
    let e:=ZMod.chineseRemainder h
    modMultiplier (m*n) N b =
      modMultiplier m (e N).1 (fun i=>(t:Zm m)*(e (b i)).1) *
      modMultiplier n (e N).2 (fun i=>(r:Zm n)*(e (b i)).2):=by
  classical
  let e:=ZMod.chineseRemainder h
  have ht : IsUnit (t:Zm m):=by
    have eq:=congrArg (Int.castRingHom (Zm m)) bez
    have inv : (n:Zm m)*(t:Zm m)=1:=by simpa using eq
    exact (IsUnit.mul_iff.mp (inv ▸ isUnit_one)).2
  have hr : IsUnit (r:Zm n):=by
    have eq:=congrArg (Int.castRingHom (Zm n)) bez
    have inv : (m:Zm n)*(r:Zm n)=1:=by simpa using eq
    exact (IsUnit.mul_iff.mp (inv ▸ isUnit_one)).2
  let φ:=(Units.mapEquiv e.toMulEquiv).trans MulEquiv.prodUnits
  let φ':=φ.toEquiv.trans (Equiv.prodCongr (Equiv.mulLeft ht.unit) (Equiv.mulLeft hr.unit))
  let f (u : (Zm m)ˣ):=ZMod.stdAddChar (-(u:Zm m)*(e N).1) *
    ∏ i : Fin 4,modComplete m u ((t:Zm m)*(e (b i)).1)
  let g (v : (Zm n)ˣ):=ZMod.stdAddChar (-(v:Zm n)*(e N).2) *
    ∏ i : Fin 4,modComplete n v ((r:Zm n)*(e (b i)).2)
  change _ = (∑ u,f u)*(∑ v,g v)
  rw [Fintype.sum_mul_sum,← Fintype.sum_prod_type (fun z : (Zm m)ˣ × (Zm n)ˣ=>f z.1*g z.2)]
  apply Fintype.sum_equiv φ'
  intro u
  have rh : (((φ' u).1 : (Zm m)ˣ) : Zm m) = (t:Zm m)*(e (u:Zm (m*n))).1:=by
    change (ht.unit : Zm m)*(e (u:Zm (m*n))).1 = _
    rw [ht.unit_spec]
  have pF : (((φ' u).2 : (Zm n)ˣ) : Zm n) = (r:Zm n)*(e (u:Zm (m*n))).2:=by
    change (hr.unit : Zm n)*(e (u:Zm (m*n))).2 = _
    rw [hr.unit_spec]
  change ZMod.stdAddChar (-(u:Zm (m*n))*N) * _ = f (φ' u).1 * g (φ' u).2
  rw [OMA.DaviesKloosterman.split_character h r t bez]
  simp_rw [il h r t bez]
  rw [Finset.prod_mul_distrib]
  simp only [f,g,rh,pF,e,map_mul,map_neg,Prod.fst_mul,Prod.snd_mul,Prod.fst_neg,
    Prod.snd_neg,neg_mul,mul_neg,mul_assoc]
  ring
theorem modMultiplier_crt_integer (h : m.Coprime n) (r t : ℤ)
    (bez : (m:ℤ)*r+(n:ℤ)*t=1) (N : ℤ) (b : Fin 4->ℤ) :
    modMultiplier (m*n) (N:Zm (m*n)) (fun i=>(b i:Zm (m*n))) =
      modMultiplier m (N:Zm m) (fun i=>((t*b i : ℤ):Zm m)) *
      modMultiplier n (N:Zm n) (fun i=>((r*b i : ℤ):Zm n)):=by
  simpa only [map_intCast,Int.cast_mul,Prod.fst_intCast,Prod.snd_intCast] using
    fx h r t bez (N:Zm (m*n)) (fun i=>(b i:Zm (m*n)))
end OMA.DaviesGauss
end
section
namespace OMA.DaviesGauss
open Finset
theorem og {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (r t : ℤ) (bez : (m:ℤ)*r+(n:ℤ)*t=1) (s : Zm (m*n)) :
    let e:=ZMod.chineseRemainder h
    modGauss (m*n) s = modGauss m ((t:Zm m)*(e s).1) * modGauss n ((r:Zm n)*(e s).2):=by
  classical
  let e:=ZMod.chineseRemainder h
  let f (x : Zm m):=ZMod.stdAddChar ((t:Zm m)*(e s).1*x^2)
  let g (y : Zm n):=ZMod.stdAddChar ((r:Zm n)*(e s).2*y^2)
  change _ = (∑ x,f x) * (∑ y,g y)
  rw [Fintype.sum_mul_sum,← Fintype.sum_prod_type (fun z : Zm m × Zm n=>f z.1*g z.2)]
  apply Fintype.sum_equiv e.toEquiv
  intro x
  rw [OMA.DaviesKloosterman.split_character h r t bez]
  change _ = f (e x).1 * g (e x).2
  simp only [f,g,e,pow_two,map_mul,Prod.fst_mul,Prod.snd_mul,mul_assoc]
def aK (q : ℕ) : Prop:=∀ [NeZero q],∀ s : Zm q,IsUnit s->
    modGauss q s ^ 4 = (q:ℂ)^2
theorem fD : aK 1:=by
  intro _ s _
  simp [modGauss,Subsingleton.elim s 0]
theorem iI {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (cop : m.Coprime n) (gm : aK m) (gn : aK n) :
    aK (m*n):=by
  let : NeZero m:=⟨hm.ne'⟩
  let : NeZero n:=⟨hn.ne'⟩
  intro _ s hs
  let r:=m.gcdA n
  let t:=m.gcdB n
  have bez : (m:ℤ)*r+(n:ℤ)*t=1:=by
    rw [← Nat.gcd_eq_gcd_ab,cop.gcd_eq_one]
    rfl
  have ht : IsUnit (t:Zm m):=by
    have eq:=congrArg (Int.castRingHom (Zm m)) bez
    have inv : (n:Zm m)*(t:Zm m)=1:=by simpa using eq
    exact (IsUnit.mul_iff.mp (inv ▸ isUnit_one)).2
  have hr : IsUnit (r:Zm n):=by
    have eq:=congrArg (Int.castRingHom (Zm n)) bez
    have inv : (m:Zm n)*(r:Zm n)=1:=by simpa using eq
    exact (IsUnit.mul_iff.mp (inv ▸ isUnit_one)).2
  let e:=ZMod.chineseRemainder cop
  have im : IsUnit (e s):=hs.map e.toMonoidHom
  have left : IsUnit (e s).1:=im.map (MonoidHom.fst _ _)
  have right : IsUnit (e s).2:=im.map (MonoidHom.snd _ _)
  rw [og cop r t bez,mul_pow,gm _ (ht.mul left),gn _ (hr.mul right)]
  simp [mul_pow]
theorem cW
    (primePowers : ∀ p k : ℕ,p.Prime->p ≠ 2->0 < k->aK (p^k)) :
    ∀ q : ℕ,Odd q->aK q:=by
  apply Nat.recOnPosPrimePosCoprime (motive:=fun q=>Odd q->aK q)
  · intro p k hp hk ho
    have hn : p ≠ 2:=by
      intro heq
      subst p
      exact ho.not_two_dvd_nat (dvd_pow_self 2 hk.ne')
    intro inst s hs
    exact primePowers p k hp hn hk s hs
  · intro h
    simp at h
  · intro _
    exact fD
  · intro a b ha hb cop ia ib bl
    obtain ⟨hao,hbo⟩:=Nat.odd_mul.mp bl
    exact iI (by omega) (by omega) cop (ia hao) (ib hbo)
end OMA.DaviesGauss
end
section
namespace OMA.DaviesGauss
open Finset
noncomputable def natChar (q : ℕ) [NeZero q] (n : ℕ) : ℂ:=
  ZMod.stdAddChar (n : Zm q)
def eK (n : ℕ) [NeZero n] : Fin n ≃ Zm n where
  toFun i:=(i.val : Zm n)
  invFun x:=⟨x.val,ZMod.val_lt x⟩
  left_inv i:=Fin.ext (by simp [ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt])
  right_inv:=ZMod.natCast_zmod_val
theorem jW (q c : ℕ) [NeZero q] :
    modGauss q (c : Zm q) = ∑ i : Fin q,natChar q (c*i.val^2):=by
  unfold modGauss
  rw [← Equiv.sum_comp (eK q)]
  apply sum_congr rfl
  intro i _
  simp [natChar,eK]
theorem iS (m n : ℕ) (f : ℕ->ℂ) :
    ∑ x : Fin (m*n),f x.val = ∑ i : Fin m,∑ j : Fin n,f (j.val+n*i.val):=by
  rw [← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
  rfl
theorem iY {q n : ℕ} [NeZero q] [NeZero n] (m x : ℕ) (hn : n=q*m) :
    natChar n (m*x) = natChar q x:=by
  have hn' : (n:ℂ) = (q:ℂ)*(m:ℂ):=by exact_mod_cast hn
  have hm : (m:ℂ) ≠ 0:=by
    have hh : m ≠ 0:=by rintro rfl; simp [NeZero.ne n] at hn
    exact_mod_cast hh
  unfold natChar
  rw [← Int.cast_natCast (R:=Zm n) (m*x),← Int.cast_natCast (R:=Zm q) x]
  rw [ZMod.stdAddChar_coe,ZMod.stdAddChar_coe]
  congr 1
  push_cast
  rw [hn']
  field_simp
theorem mM (q d : ℕ) [NeZero q] : ∑ i : Fin q,natChar q (d*i.val) =
    if (d:Zm q) = 0 then (q:ℂ) else 0:=by
  have eq : ∑ i : Fin q,natChar q (d*i.val) =
      ∑ x : Zm q,ZMod.stdAddChar ((d:Zm q)*x):=by
    rw [← Equiv.sum_comp (eK q)]
    apply sum_congr rfl
    intro i _
    simp [natChar,eK]
  rw [eq]
  split_ifs with h
  · simp [h]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q h)
theorem pI (p r : ℕ) [NeZero p] [NeZero r] (c a b t : ℕ) :
    natChar (p*(r*p)) (c*(a+p*b+(r*p)*t)^2) =
      natChar (p*(r*p)) (c*(a+p*b)^2) * natChar p (2*c*a*t):=by
  rw [← iY (n:=p*(r*p)) (r*p) (2*c*a*t) rfl]
  unfold natChar
  rw [← AddChar.map_add_eq_mul]
  congr 1
  push_cast
  have hz : (p:Zm (p*(r*p)))*((r:Zm (p*(r*p)))*p)=0:=by
    simpa only [Nat.cast_mul] using ZMod.natCast_self (p*(r*p))
  linear_combination (2*c*b*t+c*r*t^2)*hz
end OMA.DaviesGauss
end
section
namespace OMA.DaviesGauss
open Finset
theorem lB (p r c : ℕ) [Fact p.Prime] [NeZero r] (ho : 2<p)
    (hc : (c:Zm p) ≠ 0) : modGauss (p*(r*p)) (c:Zm (p*(r*p))) =
      (p:ℂ)*modGauss r (c:Zm r):=by
  have h2 : (2:Zm p) ≠ 0:=by
    exact_mod_cast (ZMod.natCast_eq_zero_iff 2 p).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) ho)
  have tF (a : Fin p) : (↑(2*c*a.val) : Zm p) = 0 ↔ a=0:=by
    simp only [Nat.cast_mul,Nat.cast_ofNat,mul_eq_zero,hc,h2,false_or]
    rw [ZMod.natCast_eq_zero_iff]
    constructor
    · intro hd
      apply Fin.ext
      exact Nat.eq_zero_of_dvd_of_lt hd a.isLt
    · rintro rfl
      simp
  have dil (b : Fin r) : natChar (p*(r*p)) (c*(p*b.val)^2) = natChar r (c*b.val^2):=by
    rw [show c*(p*b.val)^2=(p*p)*(c*b.val^2) by ring]
    exact iY (p*p) _ (by ring)
  rw [jW,jW,iS p (r*p) (fun x=>natChar (p*(r*p)) (c*x^2))]
  have split (t : Fin p):=iS r p
    (fun x=>natChar (p*(r*p)) (c*(x+(r*p)*t.val)^2))
  simp_rw [split]
  change (∑ t : Fin p,∑ b : Fin r,∑ a : Fin p,
    natChar (p*(r*p)) (c*(a.val+p*b.val+(r*p)*t.val)^2)) = _
  rw [Finset.sum_comm,Finset.mul_sum]
  apply sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  simp_rw [pI,← mul_sum,mM]
  simp only [tF]
  simp [dil]
  ring
end OMA.DaviesGauss
end
section
namespace OMA.DaviesGauss
open Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
noncomputable def completeSum (ψ : AddChar F ℂ) (s b : F) : ℂ:=
  ∑ x : F,ψ (s*x^2 + b*x)
omit [DecidableEq F] in
theorem completeSum_translate (hF : ringChar F ≠ 2) (ψ : AddChar F ℂ) (s b : F) (hs : s ≠ 0) :
    completeSum ψ s b = ψ (-(b^2/(4*s))) * completeSum ψ s 0:=by
  have h2 : (2:F) ≠ 0:=by
    intro he
    apply Ring.neg_one_ne_one_of_char_ne_two hF
    linear_combination -he
  have h4 : (4:F) ≠ 0:=by
    rw [show (4:F) = 2*2 by ring]
    exact mul_ne_zero h2 h2
  let t:=b/(2*s)
  have oH (x : F) : s*x^2+b*x = -(b^2/(4*s)) + s*(x+t)^2:=by
    dsimp [t]
    field_simp [h4,h2,hs]
    ring
  simp only [completeSum,zero_mul,add_zero,oH,AddChar.map_add_eq_mul,← mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.addRight t) (fun x : F=>ψ (s*x^2))
noncomputable def complexQuadratic (F : Type*) [Field F] [Fintype F] [DecidableEq F] : MulChar F ℂ:=
  (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
theorem jw (hF : ringChar F ≠ 2) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) :
    ∑ x : F,ψ (x^2) = gaussSum (complexQuadratic F) ψ:=by
  have count (a : F) : ((univ.filter (fun x : F=>x^2=a)).card : ℂ) =
      (quadraticChar F a : ℂ) + 1:=by
    have hz:=quadraticChar_card_sqrts hF a
    have sets : ({x : F | x^2 = a} : Set F).toFinset = univ.filter (fun x : F=>x^2=a):=by
      ext x
      simp
    rw [sets] at hz
    exact_mod_cast hz
  calc
    _ = ∑ a : F,∑ _x ∈ univ.filter (fun x : F=>x^2=a),ψ a:=
      (Finset.sum_fiberwise' univ (fun x : F=>x^2) ψ).symm
    _ = ∑ a : F,((quadraticChar F a : ℂ) + 1) * ψ a:=by
      simp only [sum_const,nsmul_eq_mul,count]
    _ = _:=by simp [add_mul,sum_add_distrib,AddChar.sum_eq_zero_of_ne_one hψ,
      gaussSum,complexQuadratic]
theorem gw (hF : ringChar F ≠ 2) (ψ : AddChar F ℂ)
    (hp : ψ.IsPrimitive) (s : F) (hs : s ≠ 0) :
    (completeSum ψ s 0)^4 = (Fintype.card F : ℂ)^2:=by
  have he : ψ.mulShift s ≠ 1:=hp hs
  have hq:=gaussSum_sq
    ((MulChar.ringHomComp_ne_one_iff (show Function.Injective (Int.castRingHom ℂ) from
      Int.cast_injective)).mpr (quadraticChar_ne_one hF))
    ((quadraticChar_isQuadratic F).comp (Int.castRingHom ℂ)) (AddChar.IsPrimitive.of_ne_one he)
  have hgs : completeSum ψ s 0 = gaussSum (complexQuadratic F) (ψ.mulShift s):=by
    simpa [completeSum,AddChar.mulShift_apply] using jw hF (ψ.mulShift s) he
  change gaussSum (complexQuadratic F) (ψ.mulShift s) ^ 2 =
    complexQuadratic F (-1) * Fintype.card F at hq
  have oX : (complexQuadratic F (-1))^2 = 1:=by
    change ((quadraticChar F (-1) : ℤ) : ℂ)^2 = 1
    exact_mod_cast quadraticChar_sq_one (F:=F) (neg_ne_zero.mpr one_ne_zero)
  rw [hgs,show 4=2*2 by rfl,pow_mul,hq,mul_pow,oX,one_mul]
end OMA.DaviesGauss
end
section
namespace OMA.DaviesGauss
theorem jJ (p : ℕ) [Fact p.Prime] (ho : 2 < p) : aK p:=by
  intro _ s hs
  have h:=gw ((ZMod.ringChar_zmod_n p).trans_ne (by omega)) _
    (ZMod.isPrimitive_stdAddChar p) s hs.ne_zero
  simpa only [completeSum,modGauss,zero_mul,add_zero,ZMod.card] using h
theorem fT (p k : ℕ) [Fact p.Prime] (ho : 2<p) : aK (p^k):=by
  induction k using Nat.twoStepInduction with
  | zero=>
    rw [pow_zero]
    intro _ s hs
    exact fD s hs
  | one=>
    rw [pow_one]
    intro _ s hs
    exact jJ p ho s hs
  | more k ih _=>
    rw [show p^(k+2) = p*(p^k*p) by ring]
    intro _ s hs
    obtain ⟨c,rfl⟩:=ZMod.natCast_zmod_surjective s
    have hp : p ∣ p*(p^k*p):=dvd_mul_right p _
    have hk : p^k ∣ p*(p^k*p):=dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have rb:=hs.map (ZMod.castHom hp (Zm p))
    have rj:=hs.map (ZMod.castHom hk (Zm (p^k)))
    rw [map_natCast] at rb rj
    rw [lB p (p^k) c ho rb.ne_zero,mul_pow,ih _ rj]
    push_cast
    ring
theorem dp {q : ℕ} (h : Odd q) : aK q:=
  cW (fun p k hp hp2 _=>by
    let : Fact p.Prime:=⟨hp⟩
    intro _ s hs
    exact fT p k (by have:=hp.two_le; omega) s hs) q h
end OMA.DaviesGauss
end
section
open Finset ComplexConjugate
namespace OMA.DaviesGauss
variable {q : ℕ} [NeZero q]
theorem px (k : Zm q) : ∑ y : Zm q,ZMod.stdAddChar (k*y) =
    if k=0 then (q:ℂ) else 0:=by
  split_ifs with h
  · simp [h]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q h)
theorem qC (t : Zm q) : conj (ZMod.stdAddChar t) = ZMod.stdAddChar (-t):=by
  change conj (ZMod.toCircle t : ℂ) = ((ZMod.toCircle (-t) : Circle) : ℂ)
  rw [AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]
theorem jg : (#(univ.filter fun x : Zm q=>2*x=0)) ≤ 2:=by
  classical
  have pm : (univ.filter fun x : Zm q=>2*x=0) ⊆ {0,((q/2 : ℕ):Zm q)}:=by
    intro x hx
    have eq : -x = x:=neg_eq_iff_add_eq_zero.mpr (by simpa [two_mul] using (mem_filter.mp hx).2)
    rcases (ZMod.neg_eq_self_iff x).mp eq with hz | hh
    · simp [hz]
    · have val : q/2 = x.val:=by omega
      simp [val]
  exact (card_le_card pm).trans (by simpa using card_insert_le (0 : Zm q) {((q/2:ℕ):Zm q)})
theorem fz (s : (Zm q)ˣ) (b : Zm q) : ‖modComplete q s b‖^2 ≤ 2*q:=by
  classical
  let ψ:=(ZMod.stdAddChar (N:=q))
  let g (x : Zm q):=ψ ((s : Zm q)*x^2+b*x)
  have qM (y h : Zm q) : g (h+y)*conj (g y) = g h * ψ ((2*(s:Zm q)*h)*y):=by
    unfold g ψ
    rw [qC,← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
    congr 1
    ring
  have eq : (‖modComplete q s b‖:ℂ)^2 = ∑ h : Zm q,
      if 2*h=0 then g h * (q:ℂ) else 0:=by
    rw [← Complex.mul_conj']
    change (∑ x,g x)*conj (∑ y,g y) = _
    rw [map_sum,Finset.mul_sum]
    simp only [Finset.sum_mul]
    calc
      _ = ∑ y : Zm q,∑ h : Zm q,g (h+y)*conj (g y):=by
        apply Finset.sum_congr rfl
        intro y _
        exact (Equiv.sum_comp (Equiv.addRight y) (fun h=>g h * conj (g y))).symm
      _ = _:=by
        rw [Finset.sum_comm]
        simp only [qM,← Finset.mul_sum,ψ,px]
        apply Finset.sum_congr rfl
        intro h _
        have hk : 2*(s:Zm q)*h=0 ↔ 2*h=0:=by
          rw [show 2*(s:Zm q)*h=(s:Zm q)*(2*h) by ring]
          exact s.isUnit.mul_right_eq_zero
        simp [hk]
  have hn:=congrArg norm eq
  simp only [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_norm] at hn
  rw [hn,← Finset.sum_filter]
  calc
    _ ≤ ∑ h ∈ univ.filter (fun x : Zm q=>2*x=0),‖g h*(q:ℂ)‖:=norm_sum_le _ _
    _ = ((univ.filter fun x : Zm q=>2*x=0).card:ℝ)*q:=by
      simp [g,ψ,ZMod.stdAddChar_apply,Circle.norm_coe]
    _ ≤ _:=by gcongr; exact_mod_cast (jg (q:=q))
theorem jD (n : Zm q) (b : Fin 4->Zm q) :
    ‖modMultiplier q n b‖ ≤ 4*(q:ℝ)^3:=by
  have dE : (Fintype.card (Zm q)ˣ:ℝ) ≤ q:=by
    have h:=Fintype.card_le_of_injective _ (Units.val_injective (α:=Zm q))
    rw [ZMod.card] at h
    exact_mod_cast h
  have ja (s : (Zm q)ˣ) :
      ‖ZMod.stdAddChar (-(s:Zm q)*n) * ∏ i : Fin 4,modComplete q s (b i)‖ ≤ (2*(q:ℝ))^2:=by
    rw [norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,one_mul,norm_prod]
    calc
      _ ≤ ∏ _ : Fin 4,Real.sqrt (2*(q:ℝ)):=by
        apply Finset.prod_le_prod (fun _ _=>norm_nonneg _)
        exact fun i _=>Real.le_sqrt_of_sq_le (fz s (b i))
      _ = (Real.sqrt (2*(q:ℝ)))^4:=by simp
      _ = _:=by rw [show 4=2*2 by rfl,pow_mul,Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ s : (Zm q)ˣ,‖ZMod.stdAddChar (-(s:Zm q)*n) *
        ∏ i : Fin 4,modComplete q s (b i)‖:=norm_sum_le _ _
    _ ≤ ∑ _ : (Zm q)ˣ,(2*(q:ℝ))^2:=Finset.sum_le_sum fun s _=>ja s
    _ = (Fintype.card (Zm q)ˣ:ℝ)*(2*q)^2:=by simp
    _ ≤ (q:ℝ)*(2*q)^2:=by gcongr
    _ = _:=by ring
end OMA.DaviesGauss
end
section
namespace OMA.DaviesMagyar
open Filter
open scoped Topology
noncomputable def dyadicWeight (s b : ℝ) (q : ℕ) : ℝ:=
  (q : ℝ)^(-s) * (2 : ℝ)^((q.factorization 2 : ℝ)*b)
def bN (q : ℕ) : ℕ × ℕ:=(q.factorization 2,ordCompl[2] q)
theorem jO (q : ℕ) : 2^(bN q).1 * (bN q).2 = q:=
  Nat.ordProj_mul_ordCompl_eq_self q 2
theorem mn : Function.Injective bN:=
  (show Function.LeftInverse (fun p : ℕ × ℕ=>2^p.1*p.2) bN from jO).injective
theorem nI (s b : ℝ) (q : ℕ) :
    dyadicWeight s b q = ((2 : ℝ)^(b-s))^(bN q).1 * ((bN q).2 : ℝ)^(-s):=by
  let j:=(bN q).1
  let m:=(bN q).2
  have ou : (q : ℝ) = (2 : ℝ)^j*(m : ℝ):=by exact_mod_cast (jO q).symm
  change (q : ℝ)^(-s)*(2 : ℝ)^((j : ℝ)*b) = ((2 : ℝ)^(b-s))^j*(m : ℝ)^(-s)
  rw [ou,Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast 2 j,
    ← Real.rpow_mul (by norm_num),← Real.rpow_mul_natCast (by norm_num)]
  calc
    _ = ((2 : ℝ)^((j : ℝ)*(-s))*(2 : ℝ)^((j : ℝ)*b))*(m : ℝ)^(-s):=by ring
    _ = _:=by rw [← Real.rpow_add (by norm_num)]; ring_nf
theorem dA (s b : ℝ) (hs : 1 < s) (hb : b < s) :
    Summable (dyadicWeight s b):=by
  have geo : Summable (fun j : ℕ=>((2 : ℝ)^(b-s))^j):=
    summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have rU : Summable (fun m : ℕ=>(m : ℝ)^(-s)):=Real.summable_nat_rpow.mpr (by linarith)
  have prod:=geo.mul_of_nonneg rU (fun j=>by positivity) (fun m=>by positivity)
  exact (prod.comp_injective mn).congr (fun q=>(nI s b q).symm)
noncomputable def modulusWeight:=dyadicWeight (11/8) (1/2)
theorem lk (q : ℕ) : modulusWeight q =
    (q : ℝ)^(-(11/8 : ℝ))*(2 : ℝ)^((q.factorization 2 : ℝ)/2):=by
  unfold modulusWeight dyadicWeight
  simp only [div_eq_mul_inv,one_mul]
theorem cm (q : ℕ) : 0 ≤ modulusWeight q:=by
  unfold modulusWeight dyadicWeight
  positivity
theorem cX : Summable modulusWeight:=
  dA _ _ (by norm_num) (by norm_num)
theorem fb :
    Tendsto (fun N : ℕ=>∑' k : ℕ,modulusWeight (k+N)) atTop (𝓝 0):=
  tendsto_sum_nat_add _
theorem exists_modulusWeight_tail_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℕ,0 < Q /\ ∀ N ≥ Q,(∑' k : ℕ,modulusWeight (k+N)) < ε:=by
  obtain ⟨Q,hQ⟩:=eventually_atTop.mp (fb.eventually_lt_const hε)
  exact ⟨Q+1,Nat.succ_pos _,fun N hN=>hQ N (by omega)⟩
theorem cL {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℕ,0 < Q /\ ∀ S : Fs ℕ,(∀ q ∈ S,Q ≤ q)->∑ q ∈ S,modulusWeight q < ε:=by
  obtain ⟨T,hT⟩:=summable_iff_vanishing_norm.mp cX ε hε
  refine ⟨T.sup id + 1,Nat.succ_pos _,fun S hS=>?_⟩
  have dis : Disjoint S T:=Finset.disjoint_left.mpr fun {q} hq ht=>
    (Nat.not_succ_le_self (T.sup id)) ((hS q hq).trans (Finset.le_sup (f:=id) ht))
  exact (le_abs_self _).trans_lt (hT S dis)
end OMA.DaviesMagyar
end
section
namespace OMA.DaviesGauss
open OMA.DaviesMagyar
theorem fL {m k : ℕ} [NeZero m] [NeZero k]
    (cop : m.Coprime k) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (oddBound : ∀ n : Zm k,IsUnit n->∀ b : Fin 4->Zm k,
      ‖modMultiplier k n b‖ / (k:ℝ)^4 ≤ C*(k:ℝ)^(-5/4+ε))
    (n : Zm (m*k)) (hn : IsUnit n) (b : Fin 4->Zm (m*k)) :
    ‖modMultiplier (m*k) n b‖ / (((m*k:ℕ):ℝ)^4) ≤
      (4*C)*(m:ℝ)^(1/4:ℝ)*((m*k:ℕ):ℝ)^(-5/4+ε):=by
  let r:=m.gcdA k
  let t:=m.gcdB k
  have bez : (m:ℤ)*r+(k:ℤ)*t=1:=by
    rw [← Nat.gcd_eq_gcd_ab,cop.gcd_eq_one]; rfl
  let e:=ZMod.chineseRemainder cop
  let bm:=fun i=>(t:Zm m)*(e (b i)).1
  let bk:=fun i=>(r:Zm k)*(e (b i)).2
  have hcrt : modMultiplier (m*k) n b =
      modMultiplier m (e n).1 bm * modMultiplier k (e n).2 bk:=
    fx cop r t bez n b
  have hnk : IsUnit (e n).2:=
    (hn.map e.toMonoidHom).map (MonoidHom.snd _ _)
  have hm : (0:ℝ) < m:=by exact_mod_cast NeZero.pos m
  have hm1 : (1:ℝ) ≤ m:=by exact_mod_cast NeZero.pos m
  have hk : (0:ℝ) < k:=by exact_mod_cast NeZero.pos k
  have qj : ‖modMultiplier m (e n).1 bm‖ / (m:ℝ)^4 ≤ 4*(m:ℝ)^(-1:ℝ):=by
    apply (div_le_iff₀ (pow_pos hm 4)).mpr
    apply (jD _ _).trans
    rw [Real.rpow_neg_one]
    field_simp
    rfl
  have ou : (m:ℝ)^(-1:ℝ) ≤ (m:ℝ)^(1/4:ℝ)*(m:ℝ)^(-5/4+ε):=by
    rw [← Real.rpow_add hm]
    apply Real.rpow_le_rpow_of_exponent_le hm1
    linarith
  calc
    _ = (‖modMultiplier m (e n).1 bm‖ / (m:ℝ)^4) *
        (‖modMultiplier k (e n).2 bk‖ / (k:ℝ)^4):=by
          rw [hcrt,norm_mul,Nat.cast_mul,mul_pow]
          ring
    _ ≤ (4*(m:ℝ)^(-1:ℝ))*(C*(k:ℝ)^(-5/4+ε)):=by
      apply mul_le_mul qj (oddBound _ hnk _)
      · positivity
      · positivity
    _ ≤ (4*((m:ℝ)^(1/4:ℝ)*(m:ℝ)^(-5/4+ε)))*(C*(k:ℝ)^(-5/4+ε)):=by gcongr
    _ = _:=by rw [Nat.cast_mul,Real.mul_rpow hm.le hk.le]; ring
theorem cl
    (fourth : ∀ q : ℕ,Odd q->aK q) (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0:ℝ),∀ q : ℕ,∀ [NeZero q] (n : Zm q),IsUnit n->∀ b : Fin 4->Zm q,
      ‖modMultiplier q n b‖ / (q:ℝ)^4 ≤ C*((ordProj[2] q:ℕ):ℝ)^(1/4:ℝ)*(q:ℝ)^(-5/4+ε):=by
  obtain ⟨C,hC,cE⟩:=dg ε hε
  refine ⟨4*C,by positivity,?_⟩
  intro q inst n hn b
  let m:=ordProj[2] q
  let k:=ordCompl[2] q
  let : NeZero m:=⟨(Nat.ordProj_pos q 2).ne'⟩
  let : NeZero k:=⟨(Nat.ordCompl_pos 2 (NeZero.ne q)).ne'⟩
  have hk : Nat.Coprime 2 k:=Nat.coprime_ordCompl Nat.prime_two (NeZero.ne q)
  have cop : Nat.Coprime m k:=hk.pow_left _
  have aI:=cE k (Nat.coprime_two_left.mp hk) (fun s=>fourth k hk.odd_of_left _ s.isUnit)
  have ni (q' : ℕ) [NeZero q'] (eq : q' = m*k) (N : Zm q') (hN : IsUnit N)
      (B : Fin 4->Zm q') :
      ‖modMultiplier q' N B‖ / (q':ℝ)^4 ≤ (4*C)*(m:ℝ)^(1/4:ℝ)*(q':ℝ)^(-5/4+ε):=by
    subst q'
    exact fL cop hC.le hε.le aI N hN B
  exact ni q (Nat.ordProj_mul_ordCompl_eq_self q 2).symm n hn b
theorem normalized_modMultiplier_all (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0:ℝ),∀ q : ℕ,∀ [NeZero q] (n : Zm q),IsUnit n->∀ b : Fin 4->Zm q,
      ‖modMultiplier q n b‖ / (q:ℝ)^4 ≤ C*((ordProj[2] q:ℕ):ℝ)^(1/4:ℝ)*(q:ℝ)^(-5/4+ε):=
  cl (fun _=>dp) ε hε
theorem es (ε : ℝ) (hε : ε < 1/4) :
    Summable (fun q : ℕ=>((ordProj[2] q:ℕ):ℝ)^(1/4:ℝ)*(q:ℝ)^(-5/4+ε)):=by
  apply (dA (5/4-ε) (1/4) (by linarith) (by linarith)).congr
  intro q
  unfold dyadicWeight
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast (2:ℝ) (q.factorization 2),
    ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  rw [show -(5/4-ε) = (-5/4+ε:ℝ) by ring,mul_comm]
end OMA.DaviesGauss
end
section
namespace OMA.DaviesGauss
noncomputable def logWeight (q : ℕ) : ℝ:=
  (1+Real.log q) * (((ordProj[2] q:ℕ):ℝ)^(1/4:ℝ) * (q:ℝ)^(-5/4+1/16:ℝ))
theorem jT {q : ℕ} (hq : 0 < q) :
    1+Real.log q ≤ 17 * (q:ℝ)^(1/16:ℝ):=by
  have h1 : 1 ≤ (q:ℝ):=by exact_mod_cast hq
  have sa:=Real.one_le_rpow h1 (by norm_num : (0:ℝ) ≤ 1/16)
  have tq:=Real.log_natCast_le_rpow_div q (by norm_num : (0:ℝ)<1/16)
  linarith
theorem eU : Summable logWeight:=by
  have base:=es (1/8:ℝ) (by norm_num)
  apply Summable.of_nonneg_of_le (fun q=>by unfold logWeight; positivity) _ (base.mul_left 17)
  intro q
  rcases q.eq_zero_or_pos with rfl | hq
  · norm_num [logWeight,Real.zero_rpow]
  · have hq' : (0:ℝ)<q:=by exact_mod_cast hq
    calc
      logWeight q ≤ (17*(q:ℝ)^(1/16:ℝ)) *
        (((ordProj[2] q:ℕ):ℝ)^(1/4:ℝ) * (q:ℝ)^(-5/4+1/16:ℝ)):=
        mul_le_mul_of_nonneg_right (jT hq) (by positivity)
      _ = 17 * (((ordProj[2] q:ℕ):ℝ)^(1/4:ℝ) *
        ((q:ℝ)^(1/16:ℝ)*(q:ℝ)^(-5/4+1/16:ℝ))):=by ring
      _ = _:=by rw [← Real.rpow_add hq']; norm_num
theorem iJ (C δ : ℝ) (hδ : 0 < δ) : ∃ Q : ℕ,0 < Q /\
    ∀ S : Fs ℕ,(∀ q ∈ S,Q ≤ q)->(∑ q ∈ S,C*logWeight q) < δ:=by
  obtain ⟨T,hT⟩:=summable_iff_vanishing_norm.mp (eU.mul_left C) δ hδ
  refine ⟨T.sup id+1,Nat.succ_pos _,?_⟩
  intro S hS
  have dis : Disjoint S T:=Finset.disjoint_left.mpr fun {q} hq ht=>
    (Nat.not_succ_le_self (T.sup id)) ((hS q hq).trans (Finset.le_sup (f:=id) ht))
  exact (le_abs_self _).trans_lt (hT S dis)
theorem mj (p : ℕ) (hp : 0 < p) :
    (1 + Real.log p) / (p:ℝ) ≤ 17*(p:ℝ)^(-15/16:ℝ):=by
  have hp' : (0:ℝ)<p:=by exact_mod_cast hp
  rw [div_le_iff₀ hp']
  calc
    _ ≤ _:=jT hp
    _ = _:=by
      rw [mul_assoc,← Real.rpow_add_one hp'.ne']
      norm_num
end OMA.DaviesGauss
end
section
namespace OMA.DaviesGauss
open Finset OMA.DaviesKloosterman
noncomputable def twistedMultiplier (q : ℕ) [NeZero q] (t n : Zm q) (b : Fin 4->Zm q) : ℂ:=
  ∑ s : (Zm q)ˣ,ZMod.stdAddChar (t*(↑(s⁻¹):Zm q)) *
    (ZMod.stdAddChar (-(s:Zm q)*n) * ∏ i : Fin 4,modComplete q s (b i))
variable {q : ℕ} [NeZero q]
@[simp] theorem twistedMultiplier_zero (n : Zm q) (b : Fin 4->Zm q) :
    twistedMultiplier q 0 n b = modMultiplier q n b:=by
  simp only [twistedMultiplier,modMultiplier,zero_mul,AddChar.map_zero_eq_one,one_mul]
theorem bS (h : Odd q)
    (fourth : ∀ s : (Zm q)ˣ,(modGauss q s)^4 = (q:ℂ)^2)
    (t n : Zm q) (b : Fin 4->Zm q) :
    twistedMultiplier q t n b = (q:ℂ)^2 * unitSum q (-n) (kL h b + t):=by
  unfold twistedMultiplier unitSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [eH h fourth s b]
  rw [mul_left_comm (ZMod.stdAddChar (-(s:Zm q)*n)),mul_left_comm _ ((q:ℂ)^2)]
  simp only [← AddChar.map_add_eq_mul]
  congr 2
  ring
theorem fr (h : Odd q)
    (fourth : ∀ s : (Zm q)ˣ,(modGauss q s)^4 = (q:ℂ)^2)
    {T : ℝ} (aI : av q T)
    (t n : Zm q) (hn : IsUnit n) (b : Fin 4->Zm q) :
    ‖twistedMultiplier q t n b‖ ≤ (q:ℝ)^2*T:=by
  rw [bS h fourth,norm_mul,norm_pow,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (aI _ _ hn.neg) (sq_nonneg _)
end OMA.DaviesGauss
end
section
namespace OMA.DaviesGauss
open Finset OMA.DaviesKloosterman
theorem kB {p q : ℕ} (hp : p.Prime) (hq : 0 < q) (hqp : q < p) :
    IsUnit ((p:Zm q)^2):=
  ((ZMod.isUnit_iff_coprime p q).mpr (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hq hqp))).pow 2
theorem jY {p : ℕ} [Fact p.Prime] (d : Zm p) :
    unitSum p 0 d = (if d=0 then (p:ℂ) else 0) - 1:=by
  let f:=fun x : Zm p=>ZMod.stdAddChar (d*x)
  let e : (Zm p)ˣ ↪ Zm p:=⟨Units.val,Units.val_injective⟩
  have er : univ.map e = univ \ {(0:Zm p)}:=by
    ext x
    simpa only [mem_map,mem_univ,Function.Embedding.coeFn_mk,true_and,mem_sdiff,
      mem_singleton,e] using! (isUnit_iff_ne_zero : IsUnit x ↔ x ≠ 0)
  have tot : ∑ x : Zm p,f x = if d=0 then (p:ℂ) else 0:=by
    split_ifs with h
    · simp [f,h]
    · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p h)
  calc
    _ = ∑ u : (Zm p)ˣ,f ((u⁻¹ : (Zm p)ˣ) : Zm p):=by simp only [unitSum,f,zero_mul,zero_add]
    _ = ∑ u : (Zm p)ˣ,f (u:Zm p):=Equiv.sum_comp (Equiv.inv (Zm p)ˣ) (fun u=>f (u:Zm p))
    _ = ∑ x ∈ univ \ {(0:Zm p)},f x:=by rw [← er,Finset.sum_map]; rfl
    _ = _:=by
      have eq:=Finset.sum_sdiff ({(0:Zm p)} : Fs (Zm p)).subset_univ (f:=f)
      rw [sum_singleton,tot] at eq
      simpa only [f,mul_zero,AddChar.map_zero_eq_one] using eq_sub_of_add_eq eq
theorem cz (p : ℕ) [Fact p.Prime] (bl : Odd p)
    (t : Zm p) (b : Fin 4->Zm p) :
    twistedMultiplier p t ((p:Zm p)^2) b =
      (p:ℂ)^2 * ((if kL bl b + t=0 then (p:ℂ) else 0)-1):=by
  rw [bS bl (fun s=>dp bl _ s.isUnit)]
  simp only [ZMod.natCast_self,zero_pow (by decide : 2 ≠ 0),neg_zero,jY]
theorem cA (p : ℕ) [Fact p.Prime] (bl : Odd p)
    (t : Zm p) (b : Fin 4->Zm p) :
    ‖twistedMultiplier p t ((p:Zm p)^2) b‖ / (p:ℝ)^4 ≤ (p:ℝ)⁻¹:=by
  have hp : 0 < (p:ℝ):=by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : 1 ≤ (p:ℝ):=by exact_mod_cast (Fact.out : p.Prime).one_le
  rw [cz p bl t b,norm_mul,norm_pow,Complex.norm_natCast]
  apply (div_le_iff₀ (pow_pos hp 4)).mpr
  have heq : (p:ℝ)⁻¹*(p:ℝ)^4 = (p:ℝ)^2*p:=by field_simp
  rw [heq]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  split_ifs
  · have h : ‖(p:ℂ)-1‖ = (p:ℝ)-1:=by
      rw [← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    linarith [h]
  · simpa using hp1
end OMA.DaviesGauss
end
section
namespace OMA.DaviesGauss
open OMA.DaviesKloosterman
theorem cC (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0:ℝ),∀ (q : ℕ) [NeZero q],Odd q->
      ∀ t n : Zm q,IsUnit n->∀ b : Fin 4->Zm q,
        ‖twistedMultiplier q t n b‖ / (q:ℝ)^4 ≤ C*(q:ℝ)^(-5/4+ε):=by
  obtain ⟨C,hC,cE⟩:=ds ε hε
  refine ⟨C,hC,?_⟩
  intro q _ h t n hn b
  have hq : (0:ℝ) < q:=by exact_mod_cast NeZero.pos q
  have ord : ordProj[2] q = 1:=by
    rw [Nat.factorization_eq_zero_of_not_dvd h.not_two_dvd_nat,pow_zero]
  have aI : av q (C*(q:ℝ)^(3/4+ε:ℝ)):=by
    intro _ a b' ha
    simpa only [ord,Nat.cast_one,Real.one_rpow,mul_one] using cE q (NeZero.pos q) a b' ha
  apply (div_le_iff₀ (pow_pos hq 4)).mpr
  calc
    _ ≤ _:=fr h (fun s=>dp h _ s.isUnit) aI t n hn b
    _ = C*((q:ℝ)^2*(q:ℝ)^(3/4+ε)):=by ring
    _ = C*((q:ℝ)^(-5/4+ε)*(q:ℝ)^4):=by
      rw [← Real.rpow_natCast (q:ℝ) 2,← Real.rpow_natCast (q:ℝ) 4,
        ← Real.rpow_add hq,← Real.rpow_add hq]
      congr 2
      ring
    _ = _:=by ring
end OMA.DaviesGauss
end
section
namespace OMA.DaviesGauss
open Finset
variable {m n : ℕ} [NeZero m] [NeZero n]
theorem dB {R : Type*} [CommRing R] (v u : Rˣ) (w : R) :
    ((v:R)^2*w)*(↑((v*u)⁻¹):R) = (v:R)*(w*(↑(u⁻¹):R)):=by
  rw [mul_inv_rev,Units.val_mul]
  calc
    _ = ((v:R)*(↑(v⁻¹):R))*((v:R)*(w*(↑(u⁻¹):R))):=by ring
    _ = _:=by rw [show (v:R)*(↑(v⁻¹):R) = 1 from v.val_inv,one_mul]
theorem dz (h : m.Coprime n) (r t : ℤ)
    (bez : (m:ℤ)*r+(n:ℤ)*t=1) (w N : Zm (m*n)) (b : Fin 4->Zm (m*n)) :
    let e:=ZMod.chineseRemainder h
    twistedMultiplier (m*n) w N b =
      twistedMultiplier m ((t:Zm m)^2*(e w).1) (e N).1 (fun i=>(t:Zm m)*(e (b i)).1) *
      twistedMultiplier n ((r:Zm n)^2*(e w).2) (e N).2 (fun i=>(r:Zm n)*(e (b i)).2):=by
  classical
  let e:=ZMod.chineseRemainder h
  have ht : IsUnit (t:Zm m):=by
    have eq:=congrArg (Int.castRingHom (Zm m)) bez
    have inv : (n:Zm m)*(t:Zm m)=1:=by simpa using eq
    exact (IsUnit.mul_iff.mp (inv ▸ isUnit_one)).2
  have hr : IsUnit (r:Zm n):=by
    have eq:=congrArg (Int.castRingHom (Zm n)) bez
    have inv : (m:Zm n)*(r:Zm n)=1:=by simpa using eq
    exact (IsUnit.mul_iff.mp (inv ▸ isUnit_one)).2
  let φ:=(Units.mapEquiv e.toMulEquiv).trans MulEquiv.prodUnits
  let φ':=φ.toEquiv.trans (Equiv.prodCongr (Equiv.mulLeft ht.unit) (Equiv.mulLeft hr.unit))
  let f (u : (Zm m)ˣ):=ZMod.stdAddChar (((t:Zm m)^2*(e w).1)*(↑(u⁻¹):Zm m)) *
    (ZMod.stdAddChar (-(u:Zm m)*(e N).1) * ∏ i : Fin 4,modComplete m u ((t:Zm m)*(e (b i)).1))
  let g (v : (Zm n)ˣ):=ZMod.stdAddChar (((r:Zm n)^2*(e w).2)*(↑(v⁻¹):Zm n)) *
    (ZMod.stdAddChar (-(v:Zm n)*(e N).2) * ∏ i : Fin 4,modComplete n v ((r:Zm n)*(e (b i)).2))
  change _ = (∑ u,f u)*(∑ v,g v)
  rw [Fintype.sum_mul_sum,← Fintype.sum_prod_type
    (fun z : (Zm m)ˣ × (Zm n)ˣ=>f z.1*g z.2)]
  apply Fintype.sum_equiv φ'
  intro u
  have rh : (((φ' u).1 : (Zm m)ˣ) : Zm m) = (t:Zm m)*(e (u:Zm (m*n))).1:=by
    change (ht.unit : Zm m)*(e (u:Zm (m*n))).1 = _
    rw [ht.unit_spec]
  have pF : (((φ' u).2 : (Zm n)ˣ) : Zm n) = (r:Zm n)*(e (u:Zm (m*n))).2:=by
    change (hr.unit : Zm n)*(e (u:Zm (m*n))).2 = _
    rw [hr.unit_spec]
  have sL : ((t:Zm m)^2*(e w).1)*(↑(((φ' u).1)⁻¹):Zm m) =
      (t:Zm m)*((e w).1*(e (↑(u⁻¹):Zm (m*n))).1):=by
    rw [show (φ' u).1 = ht.unit*(φ u).1 from rfl,
      ← (show (↑(((φ u).1)⁻¹):Zm m) = (e (↑(u⁻¹):Zm (m*n))).1 from rfl)]
    simpa only [ht.unit_spec] using dB ht.unit (φ u).1 (e w).1
  have sK : ((r:Zm n)^2*(e w).2)*(↑(((φ' u).2)⁻¹):Zm n) =
      (r:Zm n)*((e w).2*(e (↑(u⁻¹):Zm (m*n))).2):=by
    rw [show (φ' u).2 = hr.unit*(φ u).2 from rfl,
      ← (show (↑(((φ u).2)⁻¹):Zm n) = (e (↑(u⁻¹):Zm (m*n))).2 from rfl)]
    simpa only [hr.unit_spec] using dB hr.unit (φ u).2 (e w).2
  change ZMod.stdAddChar (w*(↑(u⁻¹):Zm (m*n))) *
    (ZMod.stdAddChar (-(u:Zm (m*n))*N) * _) = f (φ' u).1 * g (φ' u).2
  rw [OMA.DaviesKloosterman.split_character h r t bez (w*(↑(u⁻¹):Zm (m*n))),
    OMA.DaviesKloosterman.split_character h r t bez (-(u:Zm (m*n))*N)]
  simp_rw [il h r t bez]
  rw [Finset.prod_mul_distrib]
  dsimp only [f,g]
  rw [sL,sK]
  simp only [rh,pF,e,map_mul,map_neg,Prod.fst_mul,Prod.snd_mul,
    Prod.fst_neg,Prod.snd_neg,neg_mul,mul_neg,mul_assoc]
  ring
theorem twistedMultiplier_crt_integer (h : m.Coprime n) (r t : ℤ)
    (bez : (m:ℤ)*r+(n:ℤ)*t=1) (w N : ℤ) (b : Fin 4->ℤ) :
    twistedMultiplier (m*n) (w:Zm (m*n)) (N:Zm (m*n)) (fun i=>(b i:Zm (m*n))) =
      twistedMultiplier m ((t^2*w:ℤ):Zm m) (N:Zm m) (fun i=>((t*b i:ℤ):Zm m)) *
      twistedMultiplier n ((r^2*w:ℤ):Zm n) (N:Zm n) (fun i=>((r*b i:ℤ):Zm n)):=by
  simpa only [map_intCast,Int.cast_mul,Int.cast_pow,Prod.fst_intCast,Prod.snd_intCast] using
    dz h r t bez (w:Zm (m*n)) (N:Zm (m*n)) (fun i=>(b i:Zm (m*n)))
end OMA.DaviesGauss
end
section
open Finset
namespace OMA.DaviesGauss
theorem gg {q : ℕ} [NeZero q] (t n : Zm q) (b : Fin 4->Zm q) :
    ‖twistedMultiplier q t n b‖ ≤ 4*(q:ℝ)^3:=by
  have dE : (Fintype.card (Zm q)ˣ:ℝ) ≤ q:=by
    have h:=Fintype.card_le_of_injective _ (Units.val_injective (α:=Zm q))
    rw [ZMod.card] at h
    exact_mod_cast h
  unfold twistedMultiplier
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,one_mul,norm_prod]
  calc
    _ ≤ ∑ _ : (Zm q)ˣ,∏ _ : Fin 4,Real.sqrt (2*(q:ℝ)):=by
      apply Finset.sum_le_sum
      intro s _
      apply Finset.prod_le_prod (fun _ _=>norm_nonneg _)
      exact fun i _=>Real.le_sqrt_of_sq_le (fz s (b i))
    _ = (Fintype.card (Zm q)ˣ:ℝ)*(2*q)^2:=by
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.sum_const,nsmul_eq_mul]
      rw [show 4=2*2 by rfl,pow_mul,Real.sq_sqrt (by positivity)]
    _ ≤ (q:ℝ)*(2*q)^2:=by gcongr
    _ = _:=by ring
end OMA.DaviesGauss
end
section
namespace OMA.DaviesGauss
theorem eL {m k : ℕ} [NeZero m] [NeZero k]
    {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε) {X Y : ℂ}
    (left : ‖X‖ ≤ 4*(m:ℝ)^3) (right : ‖Y‖/(k:ℝ)^4 ≤ C*(k:ℝ)^(-5/4+ε)) :
    ‖X*Y‖/((m*k:ℕ):ℝ)^4 ≤ (4*C)*(m:ℝ)^(1/4:ℝ)*((m*k:ℕ):ℝ)^(-5/4+ε):=by
  have hm : (0:ℝ) < m:=by exact_mod_cast NeZero.pos m
  have hm1 : (1:ℝ) ≤ m:=by exact_mod_cast NeZero.pos m
  have hk : (0:ℝ) < k:=by exact_mod_cast NeZero.pos k
  have bC : ‖X‖/(m:ℝ)^4 ≤ 4*(m:ℝ)^(-1:ℝ):=by
    apply (div_le_iff₀ (pow_pos hm 4)).mpr
    apply left.trans
    rw [Real.rpow_neg_one]
    field_simp
    rfl
  have correction : (m:ℝ)^(-1:ℝ) ≤ (m:ℝ)^(1/4:ℝ)*(m:ℝ)^(-5/4+ε):=by
    rw [← Real.rpow_add hm]
    apply Real.rpow_le_rpow_of_exponent_le hm1
    linarith
  calc
    _ = (‖X‖/(m:ℝ)^4)*(‖Y‖/(k:ℝ)^4):=by rw [norm_mul,Nat.cast_mul,mul_pow]; ring
    _ ≤ (4*(m:ℝ)^(-1:ℝ))*(C*(k:ℝ)^(-5/4+ε)):=mul_le_mul bC right (by positivity) (by positivity)
    _ ≤ (4*((m:ℝ)^(1/4:ℝ)*(m:ℝ)^(-5/4+ε)))*(C*(k:ℝ)^(-5/4+ε)):=by gcongr
    _ = _:=by rw [Nat.cast_mul,Real.mul_rpow hm.le hk.le]; ring
theorem iu {m k : ℕ} [NeZero m] [NeZero k]
    (cop : m.Coprime k) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (oddBound : ∀ t n : Zm k,IsUnit n->∀ b : Fin 4->Zm k,
      ‖twistedMultiplier k t n b‖ / (k:ℝ)^4 ≤ C*(k:ℝ)^(-5/4+ε))
    (w n : Zm (m*k)) (hn : IsUnit n) (b : Fin 4->Zm (m*k)) :
    ‖twistedMultiplier (m*k) w n b‖ / (((m*k:ℕ):ℝ)^4) ≤
      (4*C)*(m:ℝ)^(1/4:ℝ)*((m*k:ℕ):ℝ)^(-5/4+ε):=by
  let r:=m.gcdA k
  let t:=m.gcdB k
  have bez : (m:ℤ)*r+(k:ℤ)*t=1:=by
    rw [← Nat.gcd_eq_gcd_ab,cop.gcd_eq_one]; rfl
  let e:=ZMod.chineseRemainder cop
  have hnk : IsUnit (e n).2:=(hn.map e.toMonoidHom).map (MonoidHom.snd _ _)
  rw [dz cop r t bez]
  exact eL hC hε (gg _ _ _) (oddBound _ _ hnk _)
theorem de (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0:ℝ),∀ q : ℕ,∀ [NeZero q] (t n : Zm q),IsUnit n->∀ b : Fin 4->Zm q,
      ‖twistedMultiplier q t n b‖ / (q:ℝ)^4 ≤ C*((ordProj[2] q:ℕ):ℝ)^(1/4:ℝ)*(q:ℝ)^(-5/4+ε):=by
  obtain ⟨C,hC,cE⟩:=cC ε hε
  refine ⟨4*C,by positivity,?_⟩
  intro q inst t n hn b
  let m:=ordProj[2] q
  let k:=ordCompl[2] q
  let : NeZero m:=⟨(Nat.ordProj_pos q 2).ne'⟩
  let : NeZero k:=⟨(Nat.ordCompl_pos 2 (NeZero.ne q)).ne'⟩
  have hk : Nat.Coprime 2 k:=Nat.coprime_ordCompl Nat.prime_two (NeZero.ne q)
  have cop : Nat.Coprime m k:=hk.pow_left _
  have ni (q' : ℕ) [NeZero q'] (eq : q' = m*k) (T N : Zm q') (hN : IsUnit N)
      (B : Fin 4->Zm q') :
      ‖twistedMultiplier q' T N B‖ / (q':ℝ)^4 ≤ (4*C)*(m:ℝ)^(1/4:ℝ)*(q':ℝ)^(-5/4+ε):=by
    subst q'
    exact iu cop hC.le hε.le (cE k hk.odd_of_left) T N hN B
  exact ni q (Nat.ordProj_mul_ordCompl_eq_self q 2).symm t n hn b
end OMA.DaviesGauss
end
section
namespace OMA.DaviesGauss
open Finset Filter
open scoped Topology
noncomputable def logRadiusTerm (p q : ℕ) (t : Zm q) (b : Fin 4->Zm q) : ℝ:=
  if h : q=0 then 0 else
    letI : NeZero q:=⟨h⟩
    (1+Real.log q)*(‖twistedMultiplier q t ((p:Zm q)^2) b‖/(q:ℝ)^4)
theorem gh : ∃ C > (0:ℝ),∀ (p : ℕ) [Fact p.Prime],
    Odd p->∀ (S : Fs ℕ),(∀ q ∈ S,0 < q /\ q ≤ p)->
    ∀ (t : ∀ q : ℕ,Zm q) (b : ∀ q : ℕ,Fin 4->Zm q),
      (∑ q ∈ S,logRadiusTerm p q (t q) (b q)) ≤
        (∑ q ∈ S,C*logWeight q) + 17*(p:ℝ)^(-15/16:ℝ):=by
  obtain ⟨C,hC,coeff⟩:=de (1/16:ℝ) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro p _ bl S hS t b
  let E : ℝ:=17*(p:ℝ)^(-15/16:ℝ)
  have hE : 0 ≤ E:=by dsimp [E]; positivity
  calc
    _ ≤ ∑ q ∈ S,(C*logWeight q + if q=p then E else 0):=by
      apply sum_le_sum
      intro q hq
      obtain ⟨hq0,hqp⟩:=hS q hq
      let : NeZero q:=⟨hq0.ne'⟩
      rw [logRadiusTerm,dif_neg hq0.ne']
      have tq : 0 ≤ 1+Real.log q:=by positivity
      by_cases e : q=p
      · subst q
        rw [if_pos rfl]
        have h:=mul_le_mul_of_nonneg_left (cA p bl (t p) (b p)) tq
        rw [← div_eq_mul_inv] at h
        have hW : 0 ≤ C*logWeight p:=by unfold logWeight; positivity
        exact (h.trans (mj p hq0)).trans (le_add_of_nonneg_left hW)
      · rw [if_neg e,add_zero]
        have h:=coeff q (t q) ((p:Zm q)^2)
          (kB Fact.out hq0 (lt_of_le_of_ne hqp e)) (b q)
        exact (mul_le_mul_of_nonneg_left h tq).trans_eq (by unfold logWeight; ring)
    _ ≤ _:=by
      rw [sum_add_distrib]
      refine add_le_add le_rfl ?_
      change (∑ q ∈ S,if q=p then E else 0) ≤ E
      by_cases hpS : p ∈ S <;> simp [hpS,hE]
theorem fn (δ : ℝ) (hδ : 0 < δ) :
    ∃ Q : ℕ,0<Q /\ ∀ (p : ℕ) [Fact p.Prime],Odd p->Q ≤ p->
      ∀ (S : Fs ℕ),(∀ q ∈ S,Q ≤ q /\ q ≤ p)->
      ∀ (t : ∀ q : ℕ,Zm q) (b : ∀ q : ℕ,Fin 4->Zm q),
        (∑ q ∈ S,logRadiusTerm p q (t q) (b q)) < δ:=by
  obtain ⟨C,_,aI⟩:=gh
  obtain ⟨Q,hQ,jZ⟩:=iJ C (δ/2) (by linarith)
  have van : Tendsto (fun p : ℕ=>17*(p:ℝ)^(-15/16:ℝ)) atTop (𝓝 0):=by
    have h:=(tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<15/16)).comp tendsto_natCast_atTop_atTop
    convert (tendsto_const_nhds (x:=(17:ℝ))).mul h using 1 <;> norm_num
  obtain ⟨P,hP⟩:=eventually_atTop.mp (van.eventually_lt_const (show 0<δ/2 by linarith))
  refine ⟨max Q P,lt_of_lt_of_le hQ (le_max_left _ _),?_⟩
  intro p _ ho hp S hs t b
  have qs (q) (hq : q ∈ S):=(le_max_left Q P).trans (hs q hq).1
  have H:=aI p ho S (fun q hq=>⟨hQ.trans_le (qs q hq),(hs q hq).2⟩) t b
  exact H.trans_lt (by linarith [jZ S qs,hP p ((le_max_right Q P).trans hp)])
end OMA.DaviesGauss
end
section
namespace OMA.DaviesGauss
open Finset
def fv {q : ℕ} (k : Zm q) : Bool × ℕ:=
  (decide (k.valMinAbs < 0),k.valMinAbs.natAbs)
theorem ix (q : ℕ) : Function.Injective (fv (q:=q)):=by
  intro k l eq
  have oX : decide (k.valMinAbs < 0) = decide (l.valMinAbs < 0):=congrArg Prod.fst eq
  have hmag : k.valMinAbs.natAbs = l.valMinAbs.natAbs:=congrArg Prod.snd eq
  apply ZMod.valMinAbs_inj.mp
  rcases Int.natAbs_eq_natAbs_iff.mp hmag with qG | opposite
  · exact qG
  · have dirs : k.valMinAbs < 0 ↔ l.valMinAbs < 0:=by simpa using oX
    omega
theorem eV (q M : ℕ) [NeZero q] (hM : q/2 ≤ M) :
    (∑ k ∈ univ.erase (0:Zm q),(2*(k.valMinAbs.natAbs:ℝ))⁻¹) ≤ (harmonic M:ℝ):=by
  let S:=univ.erase (0:Zm q)
  let R:=(univ : Fs Bool) ×ˢ Icc 1 M
  let w (z : Bool × ℕ) : ℝ:=(2*(z.2:ℝ))⁻¹
  have pm : S.image fv ⊆ R:=by
    rintro z hz
    obtain ⟨k,hk,rfl⟩:=mem_image.mp hz
    have hn : k.valMinAbs ≠ 0:=(ZMod.valMinAbs_eq_zero k).not.mpr (mem_erase.mp hk).1
    exact mem_product.mpr ⟨mem_univ _,mem_Icc.mpr
      ⟨Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn),k.natAbs_valMinAbs_le.trans hM⟩⟩
  change ∑ k ∈ S,w (fv k) ≤ _
  calc
    _ = ∑ z ∈ S.image fv,w z:=(sum_image (fun _ _ _ _ h=>ix q h)).symm
    _ ≤ ∑ z ∈ R,w z:=sum_le_sum_of_subset_of_nonneg pm (fun _ _ _=>by
      dsimp [w]; positivity)
    _ = (harmonic M:ℝ):=by
      rw [Finset.sum_product]
      simp only [w,sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat,
        harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_inv_rev]
      ring
theorem signed_harmonic_half (q : ℕ) [NeZero q] :
    (∑ k ∈ univ.erase (0:Zm q),(2*(k.valMinAbs.natAbs:ℝ))⁻¹) ≤ (harmonic (q/2):ℝ):=
  eV q (q/2) le_rfl
theorem jx (q : ℕ) [NeZero q] :
    (∑ k ∈ univ.erase (0:Zm q),(2*(k.valMinAbs.natAbs:ℝ))⁻¹) ≤ 1 + Real.log q:=
  (eV q q (Nat.div_le_self _ _)).trans (harmonic_le_one_add_log q)
end OMA.DaviesGauss
end
section
open Finset
namespace OMA.DaviesCompletion
variable {q : ℕ} [NeZero q]
noncomputable def intervalWeight (a : Zm q) (L : ℕ) (y : Zm q) : ℂ:=
  ∑ j ∈ range L,if y=a+j then 1 else 0
noncomputable def intervalCoeff (a : Zm q) (L : ℕ) (k : Zm q) : ℂ:=
  (q:ℂ)⁻¹ * ∑ j ∈ range L,ZMod.stdAddChar (k*(a+(j : Zm q)))
theorem px (t : Zm q) : ∑ k : Zm q,ZMod.stdAddChar (t*k) =
    if t=0 then (q:ℂ) else 0:=by
  split_ifs with h
  · simp [h]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q h)
theorem mt (a : Zm q) (L : ℕ) (y : Zm q) :
    intervalWeight a L y = ∑ k,intervalCoeff a L k * ZMod.stdAddChar (-k*y):=by
  simp only [intervalWeight,intervalCoeff,mul_assoc,← Finset.mul_sum]
  simp only [Finset.sum_mul,← AddChar.map_add_eq_mul]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [show ∀ k : Zm q,k*(a+(j:Zm q))+ -k*y = (a+(j:Zm q)-y)*k by intro k; ring]
  rw [px]
  by_cases eq : y=a+j
  · simp [eq,NeZero.ne q]
  · simp [eq,sub_ne_zero.mpr (Ne.symm eq)]
theorem ph (k : Zm q) :
    4*(k.valMinAbs.natAbs:ℝ)/q ≤ ‖ZMod.stdAddChar k-1‖:=by
  let z:=k.valMinAbs
  have hq : 0 < (q:ℝ):=by exact_mod_cast NeZero.pos q
  have sE : |(z:ℝ)|=(z.natAbs:ℝ):=by
    rw [← Int.cast_abs]
    rw [← Int.natCast_natAbs,Int.cast_natCast]
  have hz : |(z:ℝ)| ≤ (q:ℝ)/2:=by
    rw [sE]
    have h:=k.natAbs_valMinAbs_le
    have hn : 2*z.natAbs ≤ q:=by dsimp [z]; omega
    exact (le_div_iff₀ (by norm_num)).2 (by exact_mod_cast (by omega : z.natAbs*2≤q))
  let x : ℝ:=Real.pi*(z:ℝ)/q
  have hax : |x| = Real.pi * |(z:ℝ)| / q:=by simp [x,abs_div,abs_mul,abs_of_pos Real.pi_pos]
  have hang : |x| ≤ Real.pi/2:=by
    rw [hax,div_le_iff₀ hq]
    nlinarith [mul_le_mul_of_nonneg_left hz Real.pi_pos.le]
  have hchar : ZMod.stdAddChar k = Complex.exp (Complex.I*(2*x : ℝ)):=by
    rw [← k.coe_valMinAbs,ZMod.stdAddChar_coe]
    congr 1
    dsimp [x,z]
    push_cast
    ring
  rw [hchar,Complex.norm_exp_I_mul_ofReal_sub_one]
  have h:=Real.mul_abs_le_abs_sin hang
  rw [hax] at h
  have hiden : 2 / Real.pi * (Real.pi * |(z:ℝ)| / q) = 2 * |(z:ℝ)|/q:=by field_simp
  rw [hiden] at h
  rw [sE] at h
  simp only [mul_div_cancel_left₀ x (by norm_num : (2:ℝ)≠0),Real.norm_eq_abs,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  change 4*(z.natAbs:ℝ)/q ≤ 2*|Real.sin x|
  calc _ = 2*(2*(z.natAbs:ℝ)/q):=by ring
       _ ≤ _:=by linarith
theorem iF (a : Zm q) (L : ℕ) {k : Zm q} (hk : k≠0) :
    ‖intervalCoeff a L k‖ ≤ (2*(k.valMinAbs.natAbs:ℝ))⁻¹:=by
  have hq : 0 < (q:ℝ):=by exact_mod_cast NeZero.pos q
  have hn : 0 < (k.valMinAbs.natAbs:ℝ):=by
    have hn : k.valMinAbs ≠ 0:=by simpa using hk
    exact_mod_cast Int.natAbs_pos.mpr hn
  let w:=ZMod.stdAddChar k
  have hw : ‖w‖=1:=Circle.norm_coe _
  have rR : intervalCoeff a L k = (q:ℂ)⁻¹ * ZMod.stdAddChar (k*a) * ∑ j ∈ range L,w^j:=by
    rw [intervalCoeff,mul_assoc]
    apply congrArg ((q:ℂ)⁻¹ * ·)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_add,AddChar.map_add_eq_mul]
    congr 1
    simpa [w,nsmul_eq_mul,mul_comm] using (ZMod.stdAddChar (N:=q)).map_nsmul_eq_pow j k
  have rD:=ph k
  have pos : 0 < ‖w-1‖:=(div_pos (by positivity) hq).trans_le rD
  have geom : ‖∑ j ∈ range L,w^j‖ * ‖w-1‖ ≤ 2:=by
    rw [← norm_mul,geom_sum_mul]
    have aI:=norm_sub_le (w^L) (1:ℂ)
    simpa [norm_pow,hw,one_add_one_eq_two] using aI
  have bC : (4*(k.valMinAbs.natAbs:ℝ)/q) * ‖∑ j ∈ range L,w^j‖ ≤ 2:=
    (mul_le_mul_of_nonneg_right rD (norm_nonneg _)).trans (by simpa [mul_comm] using geom)
  rw [rR,norm_mul,norm_mul,norm_inv,Complex.norm_natCast,ZMod.stdAddChar_apply,Circle.norm_coe,mul_one]
  rw [← div_eq_inv_mul,inv_eq_one_div,div_le_div_iff₀ hq (by positivity)]
  field_simp at bC
  nlinarith
theorem ki (a : Zm q) (L : ℕ) (hL : L≤q) :
    ‖intervalCoeff a L 0‖ ≤ 1:=by
  simp only [intervalCoeff,zero_mul,AddChar.map_zero_eq_one,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,mul_one,norm_mul,norm_inv,Complex.norm_natCast]
  rw [← div_eq_inv_mul,div_le_one (by exact_mod_cast NeZero.pos q)]
  exact_mod_cast hL
theorem intervalWeight_eq_ite (a : Zm q) (L : ℕ) (hL : L≤q) (y : Zm q) :
    intervalWeight a L y = if (y-a).val < L then 1 else 0:=by
  classical
  let j:=(y-a).val
  have sF : y=a+(j:Zm q):=by rw [show (j:Zm q)=y-a by exact ZMod.natCast_zmod_val _]; ring
  have unique (i : ℕ) (hi : i<L) (eq : y=a+(i:Zm q)) : i=j:=by
    have e : (i:Zm q)=(j:Zm q):=add_left_cancel (eq.symm.trans sF)
    have h:=congrArg ZMod.val e
    simpa [ZMod.val_natCast,Nat.mod_eq_of_lt (hi.trans_le hL),
      Nat.mod_eq_of_lt (show j<q from (y-a).val_lt)] using h
  rw [intervalWeight]
  by_cases hj : j<L
  · rw [if_pos hj,Finset.sum_eq_single j]
    · simp [sF]
    · intro i hi hij
      exact if_neg (fun e=>hij (unique i (mem_range.mp hi) e))
    · exact fun nh=>(nh (mem_range.mpr hj)).elim
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro i hi
    apply if_neg
    intro e
    apply hj
    simpa [← unique i (mem_range.mp hi) e] using mem_range.mp hi
theorem iN {ι : Type*} (s : Fs ι) (a : Zm q) (L : ℕ)
    (v : ι->Zm q) (f : ι->ℂ) :
    ∑ u ∈ s,intervalWeight a L (v u) * f u =
    ∑ k,intervalCoeff a L k * ∑ u ∈ s,ZMod.stdAddChar (-k*v u) * f u:=by
  simp_rw [mt,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm
end OMA.DaviesCompletion
end
section
namespace OMA.DaviesGauss
open Finset OMA.DaviesCompletion
variable {q : ℕ} [NeZero q]
theorem lm (a : Zm q) (L : ℕ) (hL : L≤q) :
    ∑ k : Zm q,‖intervalCoeff a L k‖ ≤ 2+Real.log q:=by
  rw [← Finset.sum_erase_add univ _ (mem_univ (0:Zm q))]
  have rW:=Finset.sum_le_sum (s:=univ.erase (0:Zm q))
    (fun k hk=>iF a L (mem_erase.mp hk).1)
  linarith [rW.trans (jx q),ki a L hL]
noncomputable def intervalMultiplier (q : ℕ) [NeZero q] (a : Zm q) (L : ℕ)
    (n : Zm q) (b : Fin 4->Zm q) : ℂ:=
  ∑ s : (Zm q)ˣ,intervalWeight a L (↑(s⁻¹):Zm q) *
    (ZMod.stdAddChar (-(s:Zm q)*n) * ∏ i : Fin 4,modComplete q s (b i))
theorem intervalMultiplier_eq_filter (a : Zm q) (L : ℕ) (hL : L ≤ q)
    (n : Zm q) (b : Fin 4->Zm q) :
    intervalMultiplier q a L n b =
      ∑ s ∈ (univ.filter fun s : (Zm q)ˣ=>(((↑(s⁻¹):Zm q)-a).val < L)),
        ZMod.stdAddChar (-(s:Zm q)*n) * ∏ i : Fin 4,modComplete q s (b i):=by
  simp only [intervalMultiplier,intervalWeight_eq_ite a L hL,Finset.sum_filter,
    ite_mul,one_mul,zero_mul]
theorem ez (a : Zm q) (L : ℕ) (n : Zm q) (b : Fin 4->Zm q) :
    intervalMultiplier q a L n b =
      ∑ k : Zm q,intervalCoeff a L k * twistedMultiplier q (-k) n b:=
  iN univ a L (fun s : (Zm q)ˣ=>(↑(s⁻¹):Zm q)) _
theorem cb (a : Zm q) (L : ℕ) (hL : L ≤ q)
    (n : Zm q) (b : Fin 4->Zm q) : ∃ t : Zm q,‖intervalMultiplier q a L n b‖ ≤
      2*(1+Real.log q)*‖twistedMultiplier q t n b‖:=by
  obtain ⟨t,_,ht⟩:=Finset.exists_max_image univ
    (fun t : Zm q=>‖twistedMultiplier q t n b‖) univ_nonempty
  refine ⟨t,?_⟩
  rw [ez]
  have oZ : (∑ k : Zm q,‖intervalCoeff a L k‖) ≤ 2 * (1+Real.log q):=by
    linarith [lm a L hL,Real.log_natCast_nonneg q]
  calc
    _ ≤ ∑ k : Zm q,‖intervalCoeff a L k * twistedMultiplier q (-k) n b‖:=norm_sum_le _ _
    _ ≤ ∑ k : Zm q,‖intervalCoeff a L k‖ * ‖twistedMultiplier q t n b‖:=by
      apply sum_le_sum
      intro k _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (ht (-k) (mem_univ _)) (norm_nonneg _)
    _ = _:=Finset.sum_mul .. |>.symm
    _ ≤ _:=mul_le_mul_of_nonneg_right oZ (norm_nonneg _)
noncomputable def intervalRadiusTerm (p q : ℕ) (a : Zm q) (L : ℕ) (b : Fin 4->Zm q) : ℝ:=
  if h : q=0 then 0 else
    letI : NeZero q:=⟨h⟩
    ‖intervalMultiplier q a L ((p:Zm q)^2) b‖/(q:ℝ)^4
theorem cy (δ : ℝ) (hδ : 0 < δ) :
    ∃ Q : ℕ,0<Q /\ ∀ (p : ℕ) [Fact p.Prime],Odd p->Q ≤ p->
      ∀ (S : Fs ℕ),(∀ q ∈ S,Q ≤ q /\ q ≤ p)->
      ∀ (a : ∀ q : ℕ,Zm q) (L : ℕ->ℕ) (b : ∀ q : ℕ,Fin 4->Zm q),
        (∀ q ∈ S,L q ≤ q)->(∑ q ∈ S,intervalRadiusTerm p q (a q) (L q) (b q)) < δ:=by
  obtain ⟨Q,hQ,jZ⟩:=fn (δ/2) (by linarith)
  refine ⟨Q,hQ,?_⟩
  intro p _ ho hp S hs a L b hL
  have choice (q : ℕ) : ∃ t : Zm q,q∈S->
      intervalRadiusTerm p q (a q) (L q) (b q) ≤ 2*logRadiusTerm p q t (b q):=by
    by_cases hq : q∈S
    · have eN : 0<q:=hQ.trans_le (hs q hq).1
      let : NeZero q:=⟨eN.ne'⟩
      obtain ⟨t,ht⟩:=cb (a q) (L q) (hL q hq) ((p:Zm q)^2) (b q)
      refine ⟨t,fun _=>?_⟩
      rw [intervalRadiusTerm,logRadiusTerm,dif_neg eN.ne',dif_neg eN.ne']
      calc
        _ ≤ _:=div_le_div_of_nonneg_right ht (by positivity : 0 ≤ (q:ℝ)^4)
        _ = _:=by ring
    · exact ⟨0,fun h=>(hq h).elim⟩
  choose t ht using choice
  have qA:=Finset.sum_le_sum (s:=S) ht
  rw [← Finset.mul_sum] at qA
  have bC:=jZ p ho hp S hs t b
  linarith
end OMA.DaviesGauss
end
section
namespace OMA.DaviesAssembly
open Finset OMA.DaviesGauss
abbrev eO (q : ℕ):=Zm q × Fin (q+1) × (Fin 4->Zm q)
noncomputable def maximizingData (p q : ℕ) : eO q:=
  if h : q=0 then default else
    letI : NeZero q:=⟨h⟩
    Classical.choose (Finset.exists_max_image (univ : Fs (eO q))
      (fun D=>intervalRadiusTerm p q D.1 D.2.1.val D.2.2) univ_nonempty)
noncomputable def intervalPeak (p q : ℕ) : ℝ:=
  let D:=maximizingData p q
  intervalRadiusTerm p q D.1 D.2.1.val D.2.2
theorem bE (p q : ℕ) : 0 ≤ intervalPeak p q:=by
  by_cases hz : q=0
  · simp only [intervalPeak,intervalRadiusTerm,dif_pos hz,le_refl]
  · simp only [intervalPeak,intervalRadiusTerm,dif_neg hz]
    positivity
theorem fg (p q : ℕ) [NeZero q] (a : Zm q) (L : ℕ)
    (hL : L ≤ q) (b : Fin 4->Zm q) :
    intervalRadiusTerm p q a L b ≤ intervalPeak p q:=by
  let S:=(univ : Fs (eO q))
  let f:=fun D : eO q=>intervalRadiusTerm p q D.1 D.2.1.val D.2.2
  let H:=Finset.exists_max_image S f univ_nonempty
  change _ ≤ f (maximizingData p q)
  rw [maximizingData,dif_neg (NeZero.ne q)]
  exact (Classical.choose_spec H).2 (a,⟨L,Nat.lt_succ_of_le hL⟩,b) (mem_univ _)
theorem kR (δ : ℝ) (hδ : 0<δ) :
    ∃ Q : ℕ,0<Q /\ ∀ (p : ℕ) [Fact p.Prime],Odd p->Q ≤ p->
      ∀ S : Fs ℕ,(∀ q ∈ S,Q ≤ q /\ q ≤ p)->(∑ q ∈ S,intervalPeak p q) < δ:=by
  obtain ⟨Q,hQ,jZ⟩:=cy δ hδ
  refine ⟨Q,hQ,?_⟩
  intro p _ bl hP S hS
  exact jZ p bl hP S hS (fun q=>(maximizingData p q).1) (fun q=>(maximizingData p q).2.1.val)
    (fun q=>(maximizingData p q).2.2) (fun q _=>Nat.le_of_lt_succ (maximizingData p q).2.1.isLt)
theorem kh :
    ∃ K > (0:ℝ),∀ (p : ℕ) [Fact p.Prime],Odd p->
    ∀ S : Fs ℕ,(∀ q ∈ S,0 < q /\ q ≤ p)->∑ q ∈ S,intervalPeak p q ≤ K:=by
  obtain ⟨C,hC,aI⟩:=gh
  let T:=∑' q : ℕ,logWeight q
  have hT : 0≤T:=tsum_nonneg (fun q=>by unfold logWeight; positivity)
  refine ⟨2*(C*T+17),by positivity,?_⟩
  intro p _ bl S hS
  let b:=fun q : ℕ=>(maximizingData p q).2.2
  have sy (q : ℕ) : ∃ t : Zm q,q∈S->intervalPeak p q ≤ 2*logRadiusTerm p q t (b q):=by
    by_cases hq : q∈S
    · have eN:=(hS q hq).1
      let : NeZero q:=⟨eN.ne'⟩
      let D:=maximizingData p q
      obtain ⟨t,ht⟩:=cb D.1 D.2.1.val (Nat.le_of_lt_succ D.2.1.isLt)
        ((p:Zm q)^2) D.2.2
      refine ⟨t,fun _=>?_⟩
      simp only [intervalPeak,intervalRadiusTerm,logRadiusTerm,dif_neg eN.ne']
      exact (div_le_div_of_nonneg_right ht (by positivity : 0 ≤ (q:ℝ)^4)).trans_eq (by dsimp [D,b]; ring)
    · exact ⟨0,fun H=>(hq H).elim⟩
  choose t ht using sy
  have est:=Finset.sum_le_sum (s:=S) ht
  rw [← Finset.mul_sum] at est
  have lL:=aI p bl S hS t b
  rw [← Finset.mul_sum] at lL
  have part : (∑ q ∈ S,logWeight q) ≤ T:=
    eU.sum_le_tsum S (fun q _=>by unfold logWeight; positivity)
  have pp : (1:ℝ)≤p:=by exact_mod_cast (Fact.out : p.Prime).one_le
  have ep:=Real.rpow_le_one_of_one_le_of_nonpos pp (by norm_num : (-15/16:ℝ) ≤ 0)
  linarith [mul_le_mul_of_nonneg_left part hC.le]
end OMA.DaviesAssembly
end
section
namespace OMA.DaviesAssembly
open OMA.DaviesGauss
theorem kE (p q : ℕ) [NeZero q] (a : Zm q) (L : ℕ) (hL : L≤q)
    (D : (Fin 4->ℤ)->ℂ) (hD : Summable fun k=>‖D k‖) :
    ‖∑' k : Fin 4->ℤ,intervalMultiplier q a L ((p:Zm q)^2) (fun i=>(k i:Zm q))*D k‖ ≤
      (intervalPeak p q*(q:ℝ)^4) * ∑' k,‖D k‖:=by
  let B:=intervalPeak p q*(q:ℝ)^4
  let W:=fun k : Fin 4->ℤ=>intervalMultiplier q a L ((p:Zm q)^2) (fun i=>(k i:Zm q))
  have hq : (0:ℝ)<q:=by exact_mod_cast NeZero.pos q
  have aI (k : Fin 4->ℤ) : ‖W k*D k‖ ≤ B*‖D k‖:=by
    have h:=fg p q a L hL (fun i=>(k i:Zm q))
    rw [intervalRadiusTerm,dif_neg (NeZero.ne q)] at h
    have hW : ‖W k‖ ≤ B:=(div_le_iff₀ (pow_pos hq 4)).mp h
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hW (norm_nonneg _)
  have fd : Summable (fun k=>B*‖D k‖):=hD.mul_left B
  have hm:=fd.of_nonneg_of_le (fun k=>norm_nonneg (W k*D k)) aI
  calc
    _ ≤ ∑' k,‖W k*D k‖:=norm_tsum_le_tsum_norm hm
    _ ≤ ∑' k,B*‖D k‖:=hm.tsum_le_tsum aI fd
    _ = _:=tsum_mul_left
end OMA.DaviesAssembly
end
section
namespace OMA.DaviesTheta
open Finset AddCircle MeasureTheory
noncomputable def thetaSum {I : Type*} [Fintype I] (deg : I->ℤ) (w : I->ℂ)
    (α : UnitAddCircle) : ℂ:=∑ t : I,w t*fourier (deg t) α
theorem ny {I : Type*} (s : Fs I) (k : I->ℤ) (α : UnitAddCircle) :
    ∏ i ∈ s,fourier (k i) α = fourier (∑ i ∈ s,k i) α:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp only [prod_empty,sum_empty,fourier_zero]
  | insert a s ha ih=>rw [prod_insert ha,sum_insert ha,ih,fourier_add]
theorem cx {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I] (deg : I->ℤ)
    (w : J->I->ℂ) (N : ℤ) :
    fourierCoeff (fun α : UnitAddCircle=>∏ i : J,thetaSum deg (w i) α) N =
      ∑ x ∈ univ.filter (fun x : J->I=>∑ i,deg (x i)=N),∏ i,w i (x i):=by
  classical
  let E (x : J->I) (α : UnitAddCircle):=(∏ i,w i (x i))*fourier (∑ i,deg (x i)) α
  have pO : (fun α : UnitAddCircle=>∏ i : J,thetaSum deg (w i) α) = ∑ x : J->I,E x:=by
    funext α
    simp only [thetaSum,Finset.sum_apply]
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro x _
    rw [prod_mul_distrib,ny]
  have pB (x : J->I) : Integrable (E x) haarAddCircle:=
    (continuous_const.mul (fourier (∑ i,deg (x i))).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [pO,fourierCoeff.sum univ E (fun x _=>pB x),Finset.sum_apply,sum_filter]
  apply sum_congr rfl
  intro x _
  dsimp only [E]
  rw [fourierCoeff.const_mul,fourierCoeff_fourier]
  by_cases h : ∑ i,deg (x i)=N <;> simp [Pi.single_apply,h,eq_comm]
end OMA.DaviesTheta
end
section
section
namespace TunnellQuaternion
open Finset Quaternion
abbrev jp:=Qt ℤ
lemma normSq_mk (a b c d : ℤ) : Quaternion.normSq (⟨a,b,c,d⟩:jp) = a^2+b^2+c^2+d^2:=Quaternion.normSq_def' _
abbrev jj:=Quaternion.equivProd ℤ
noncomputable def quatShell (N : ℕ) : Fs jp:=
  let I:=Icc (-(N:ℤ)) (N:ℤ)
  ((I ×ˢ (I ×ˢ (I ×ˢ I))).map jj.symm.toEmbedding).filter (fun q=>Quaternion.normSq q=N)
@[simp] lemma mem_quatShell {q : jp} {N : ℕ} : q ∈ quatShell N ↔ Quaternion.normSq q=N:=by
  simp only [quatShell,mem_filter,mem_map_equiv]
  refine ⟨And.right,fun hn=>⟨?_,hn⟩⟩
  rw [Quaternion.normSq_def'] at hn
  obtain ⟨a,b,c,d⟩:=q
  change a^2+b^2+c^2+d^2 = (N:ℤ) at hn
  simp only [mem_product,mem_Icc]
  change (- (N:ℤ) ≤ a /\ a ≤ N) /\ (- (N:ℤ) ≤ b /\ b ≤ N) /\
    (- (N:ℤ) ≤ c /\ c ≤ N) /\ - (N:ℤ) ≤ d /\ d ≤ N
  have hb (x : ℤ) (h : x^2 ≤ N) : -(N:ℤ) ≤ x /\ x ≤ N:=by
    constructor <;> by_contra! he
    · have:=mul_nonneg_of_nonpos_of_nonpos (by omega : x ≤ 0) (by omega : x+1 ≤ 0)
      nlinarith
    · have:=mul_nonneg (by omega : 0 ≤ x) (by omega : 0 ≤ x-1)
      nlinarith
  exact ⟨hb _ (by nlinarith [sq_nonneg b,sq_nonneg c,sq_nonneg d]),
    hb _ (by nlinarith [sq_nonneg a,sq_nonneg c,sq_nonneg d]),
    hb _ (by nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg d]),
    hb _ (by nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg c])⟩
end TunnellQuaternion
end
section
namespace TunnellQuaternion
open Matrix Quaternion
variable {K : Type*} [Field K]
def aR (a b : K) (x : Qt K) : Mx (Fin 2) (Fin 2) K:=
  !![x.re + a*x.imJ + b*x.imK,x.imI+b*x.imJ-a*x.imK;
     -x.imI+b*x.imJ-a*x.imK,x.re-a*x.imJ-b*x.imK]
def dZ (a b : K) (hab : a^2+b^2 = -1) : Qt K →+* Mx (Fin 2) (Fin 2) K where
  toFun:=aR a b
  map_zero':=by ext i j; fin_cases i <;> fin_cases j <;> simp [aR]
  map_one':=by ext i j; fin_cases i <;> fin_cases j <;> simp [aR]
  map_add' x y:=by ext i j; fin_cases i <;> fin_cases j <;> simp [aR] <;> ring
  map_mul' x y:=by
    have hb : b^2= -1-a^2:=by linear_combination hab
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [aR,Matrix.mul_apply,Fin.sum_univ_two] <;> ring_nf <;> rw [hb] <;> ring
lemma qe (a b : K) (hab : a^2+b^2 = -1) (x : Qt K) :
    (dZ a b hab x).det = normSq x:=by
  change (aR a b x).det = _
  simp [Matrix.det_fin_two,aR,normSq_def']
  linear_combination -(x.imJ^2+x.imK^2)*hab
lemma oE (a b : K) (hab : a^2+b^2 = -1) (x : Qt K) :
    (dZ a b hab x).trace = 2*x.re:=by
  change (aR a b x).trace = _
  simp [Matrix.trace_fin_two,aR]
  ring
lemma pt (a b : K) (hab : a^2+b^2 = -1) (x : Qt K) :
    dZ a b hab (star x) = (dZ a b hab x).adjugate:=by
  change aR a b (star x) = (aR a b x).adjugate
  rw [Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [aR] <;> ring
def cv (a b : K) (m : Mx (Fin 2) (Fin 2) K) : Qt K:=
  ⟨(m 0 0+m 1 1)/2,(m 0 1-m 1 0)/2,
    -(a*(m 0 0-m 1 1) + b*(m 0 1+m 1 0))/2,
    -(b*(m 0 0-m 1 1) - a*(m 0 1+m 1 0))/2⟩
lemma qd (a b : K) (hab : a^2+b^2 = -1) (rY : (2:K) ≠ 0) :
    Function.Bijective (dZ a b hab):=by
  have hb : b^2 = -1-a^2:=by linear_combination hab
  have left : Function.LeftInverse (cv a b) (dZ a b hab):=by
    intro x
    change cv a b (aR a b x) = x
    ext <;> dsimp [aR,cv] <;> field_simp <;> ring_nf <;> rw [hb] <;> ring
  have right : Function.RightInverse (cv a b) (dZ a b hab):=by
    intro M
    change aR a b (cv a b M) = M
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp [aR,cv] <;> field_simp <;> ring_nf <;> rw [hb] <;> ring
  exact ⟨left.injective,right.surjective⟩
lemma lD (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∃ a b : Zm p,a^2+b^2 = -1 /\ (2:Zm p) ≠ 0:=by
  obtain ⟨a,b,ha,hb,h⟩:=Nat.sq_add_sq_zmodEq p (-1)
  refine ⟨a,b,?_,?_⟩
  · exact_mod_cast ((ZMod.intCast_eq_intCast_iff _ _ _).mpr h)
  · intro he
    have hh:=(ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using he)
    have:=(Nat.dvd_prime Nat.prime_two).mp hh
    have:=(Fact.out : p.Prime).ne_one
    tauto
end TunnellQuaternion
end
section
namespace TunnellQuaternion
open Matrix
variable {K : Type*} [Field K]
abbrev M2 (K : Type*):=Mx (Fin 2) (Fin 2) K
abbrev V2 (K : Type*):=Fin 2->K
def bo (l : Option K) (M : M2 K) : Prop:=
  match l with
  | none=>∀ j,M 0 j = 0
  | some r=>∀ j,M 1 j = r*M 0 j
def eS (l : Option K) : V2 K:=match l with
  | none=>![0,1]
  | some r=>![1,r]
def qH (l : Option K) (M : M2 K) : V2 K:=match l with
  | none=>M 1
  | some _=>M 0
lemma nE {l : Option K} {M : M2 K} (h : bo l M) :
    vecMulVec (eS l) (qH l M) = M:=by
  ext i j
  cases l <;> fin_cases i <;> fin_cases j <;> simp_all [bo,qH,eS,vecMulVec]
lemma kN {l : Option K} {M : M2 K} (h : bo l M) (B : M2 K) :
    bo l (M*B):=by
  cases l with
  | none=>change ∀ j,M 0 j = 0 at h; intro j; simp [Matrix.mul_apply,h]
  | some r=>
    intro j
    change ∀ j,M 1 j=r*M 0 j at h
    simp [Matrix.mul_apply,h,mul_assoc,mul_add]
lemma qi {l : Option K} {M : M2 K} (h : bo l M) (t : K) :
    bo l (t • M):=by
  cases l with
  | none=>change ∀ j,M 0 j = 0 at h; intro j; simp [h]
  | some r=>intro j; change ∀ j,M 1 j = r*M 0 j at h; simp [h,mul_left_comm]
lemma rE {l : Option K} {M : M2 K} (h : bo l M) : M.det=0:=by
  cases l <;> simp_all [bo,Matrix.det_fin_two] <;> ring
lemma lR (M : M2 K) (h : M≠0) (hd : M.det=0) : ∃! l,bo l M:=by
  by_cases h0 : ∀ j,M 0 j=0
  · refine ⟨none,h0,?_⟩
    rintro (_|r) he
    · rfl
    · change ∀ j,M 1 j=r*M 0 j at he; exfalso; apply h; ext i j; fin_cases i <;> simp [h0,he]
  · obtain ⟨j,hj⟩:=not_forall.mp h0
    refine ⟨some (M 1 j/M 0 j),?_,?_⟩
    · intro k
      rw [div_mul_eq_mul_div,eq_div_iff hj]
      rw [Matrix.det_fin_two] at hd
      fin_cases j <;> fin_cases k
      · rfl
      · change M 1 1 * M 0 0 = M 1 0 * M 0 1; linear_combination hd
      · change M 1 0 * M 0 1 = M 1 1 * M 0 0; linear_combination -hd
      · rfl
    · rintro (_|r) he
      · exact False.elim (hj (he j))
      · congr 1
        exact (eq_div_iff hj).mpr (he j).symm
lemma lH {l : Option K} {A : M2 K} (hA : A≠0)
    (hdl : bo l A) (B : M2 K) : A.adjugate * B = 0 ↔ bo l B:=by
  by_cases hr : qH l A = 0
  · have:=nE hdl
    rw [hr,Matrix.vecMulVec_zero] at this
    exact False.elim (hA this.symm)
  obtain ⟨i,hi⟩:=Function.ne_iff.mp hr
  rw [Matrix.adjugate_fin_two]
  cases l with
  | none=>
    change ∀ j,A 0 j=0 at hdl
    change A 1 i ≠ 0 at hi
    constructor
    · intro h j
      have h₀:=congrArg (fun M:M2 K=>M 0 j) h
      have h₁:=congrArg (fun M:M2 K=>M 1 j) h
      simp [Matrix.mul_apply,Fin.sum_univ_two,hdl] at h₀ h₁
      fin_cases i <;> grind
    · intro h; change ∀ j,B 0 j=0 at h; ext i j; fin_cases i <;> simp [Matrix.mul_apply,Fin.sum_univ_two,hdl,h]
  | some r=>
    change ∀ j,A 1 j=r*A 0 j at hdl
    change A 0 i ≠ 0 at hi
    constructor
    · intro h j
      have h₀:=congrArg (fun M:M2 K=>M 0 j) h
      have h₁:=congrArg (fun M:M2 K=>M 1 j) h
      simp [Matrix.mul_apply,Fin.sum_univ_two,hdl] at h₀ h₁
      fin_cases i
      · apply mul_left_cancel₀ hi
        change A 0 0 * B 1 j = A 0 0 * (r*B 0 j)
        linear_combination h₁
      · apply mul_left_cancel₀ hi
        change A 0 1 * B 1 j = A 0 1 * (r*B 0 j)
        linear_combination -h₀
    · intro h; change ∀ j,B 1 j=r*B 0 j at h
      ext i j; fin_cases i <;> simp [Matrix.mul_apply,Fin.sum_univ_two,hdl,h] <;> ring
end TunnellQuaternion
end
section
namespace TunnellQuaternion
open Quaternion
def cP (p : ℕ) (q : Qt ℤ) : Qt (Zm p):=⟨q.re,q.imI,q.imJ,q.imK⟩
def red (p : ℕ) : Qt ℤ →+* Qt (Zm p) where
  toFun:=cP p
  map_add' x y:=by apply QuaternionAlgebra.ext <;> simp only [Quaternion.re_add,Quaternion.imI_add,Quaternion.imJ_add,Quaternion.imK_add] <;> simp [cP]
  map_mul' x y:=by
    apply QuaternionAlgebra.ext <;> simp only [Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul] <;> simp [cP]
  map_zero':=by ext <;> simp [cP]
  map_one':=by ext <;> simp [cP]
lemma qf (p : ℕ) (x : Qt ℤ) : red p x = cP p x:=rfl
lemma oK (p : ℕ) (x : Qt ℤ) : red p (star x) = star (red p x):=by
  change cP p (star x) = star (cP p x)
  apply QuaternionAlgebra.ext <;> simp only [Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star] <;> simp [cP]
lemma go (p : ℕ) (x : Qt ℤ) : ((normSq x:ℤ) : Zm p) = normSq (red p x):=by
  rw [normSq_def',normSq_def']
  simp [qf,cP]
lemma mH (p : ℕ) (t : ℤ) (x : Qt ℤ) :
    red p (t • x) = (t:Zm p) • red p x:=by
  change cP p (t • x) = (t:Zm p) • cP p x
  apply QuaternionAlgebra.ext <;> simp only [Quaternion.re_smul,Quaternion.imI_smul,Quaternion.imJ_smul,Quaternion.imK_smul] <;> simp [cP,smul_eq_mul]
lemma cw (t : ℤ) (x : Qt ℤ) : normSq (t • x) = t^2*normSq x:=by
  rw [← coe_mul_eq_smul,map_mul,normSq_coe]
lemma gV (m : ℕ) (q : Qt ℤ) : red m q = 0 ↔ ∃ v : Qt ℤ,q = (m:ℤ) • v:=by
  constructor
  · intro h
    have hd (a : ℤ) (ha : (a:Zm m)=0) : a=(m:ℤ)*(a/m):=
      (Int.mul_ediv_cancel' (ZMod.intCast_zmod_eq_zero_iff_dvd a m |>.mp ha)).symm
    refine ⟨⟨q.re/m,q.imI/m,q.imJ/m,q.imK/m⟩,?_⟩
    cases q with | mk a b c d=>
      exact QuaternionAlgebra.ext (hd a (congrArg (fun q : Qt (Zm m)=>q.re) h)) (hd b (congrArg (fun q : Qt (Zm m)=>q.imI) h))
        (hd c (congrArg (fun q : Qt (Zm m)=>q.imJ) h)) (hd d (congrArg (fun q : Qt (Zm m)=>q.imK) h))
  · rintro ⟨v,rfl⟩
    rw [mH]; simp
def oi (m : ℕ) (x : Qt (Zm m)) : Qt ℤ:=
  ⟨x.re.valMinAbs,x.imI.valMinAbs,x.imJ.valMinAbs,x.imK.valMinAbs⟩
@[simp] lemma red_lift (m : ℕ) (x : Qt (Zm m)) : red m (oi m x)=x:=by
  change cP m (oi m x)=x
  apply QuaternionAlgebra.ext <;> dsimp only [cP,oi] <;> simp
lemma kI {m : ℕ} [NeZero m] (hm : Odd m) (x : Qt (Zm m)) :
    normSq (oi m x) < (m:ℤ)^2:=by
  have hn : 0<(m:ℤ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have h (a : Zm m) : 4*a.valMinAbs^2 < (m:ℤ)^2:=by
    obtain ⟨hl,hu⟩:=a.valMinAbs_mem_Ioc
    have hm':=hm
    rcases hm' with ⟨k,hk⟩
    have hu2 : a.valMinAbs*2 < (m:ℤ):=by omega
    nlinarith [mul_pos (sub_pos.mpr hu2) (by linarith [hl] : 0<(m:ℤ)+a.valMinAbs*2)]
  rw [normSq_def']
  dsimp only [oi]
  linarith [h x.re,h x.imI,h x.imJ,h x.imK]
lemma ov (x : Qt ℤ) (h : Even (normSq x)) :
    ∃ r : Qt ℤ,normSq r=2 /\ red 2 (x*r)=0:=by
  let i : Qt ℤ:=⟨1,1,0,0⟩
  let j : Qt ℤ:=⟨1,0,1,0⟩
  let k : Qt ℤ:=⟨1,0,0,1⟩
  have ee : normSq (red 2 x)=0:=by rw [←go]; exact h.intCast_zmod_two
  letI : DecidableEq (Qt (Zm 2)):=(Quaternion.equivProd _).decidableEq
  have claim : ∀ w : Qt (Zm 2),normSq w=0->
      w*red 2 i=0 \/ w*red 2 j=0 \/ w*red 2 k=0:=by
    intro ⟨a,b,c,d⟩
    revert a b c d
    decide
  rcases claim _ ee with h|h|h
  · exact ⟨i,by decide,by simpa using h⟩
  · exact ⟨j,by decide,by simpa using h⟩
  · exact ⟨k,by decide,by simpa using h⟩
theorem nc {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (S : Set (Qt (Zm p)))
    (hS : ∀ a ∈ S,∀ b,a*b ∈ S)
    (hSc : ∀ (r : Zm p) a,a ∈ S->r • a ∈ S)
    (qU : ∀ a ∈ S,normSq a=0) (hne : ∃ a ∈ S,a≠0) :
    ∃ q : Qt ℤ,normSq q = p /\ red p q ∈ S:=by
  classical
  letI : Fact p.Prime:=⟨hp⟩
  have bl:=hp.odd_of_ne_two ho
  have rX : ∃ m : ℕ,0 < m /\ m < p /\ ∃ x : Qt ℤ,normSq x = (m:ℤ)*p /\ red p x ∈ S:=by
    obtain ⟨a,ha,ha0⟩:=hne
    let x:=oi p a
    have hr : red p x = a:=red_lift p a
    have hd : (p:ℤ) ∣ normSq x:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (by rw [go,hr,qU _ ha])
    obtain ⟨v,hv⟩:=hd
    have hx : 0 < normSq x:=(normSq_nonneg (a:=x)).lt_of_ne' (normSq_ne_zero.mpr
      (fun he=>ha0 (by rw [←hr,he,map_zero])))
    have eN : 0 < v:=pos_of_mul_pos_right (hv ▸ hx) (by positivity : (0:ℤ) ≤ p)
    have hlt:=kI bl a
    change normSq x < (p:ℤ)^2 at hlt
    refine ⟨v.toNat,by omega,?_,x,?_,hr ▸ ha⟩
    · rw [hv,sq] at hlt
      have:=lt_of_mul_lt_mul_left hlt (by positivity : (0:ℤ) ≤ p)
      omega
    · rw [Int.toNat_of_nonneg eN.le,hv,mul_comm]
  obtain ⟨m,⟨hm0,hmp,x,hx,hxs⟩,minimal⟩:=Nat.findX rX
  by_cases hm1 : m=1
  · subst m; exact ⟨x,by simpa using hx,hxs⟩
  have hm : 1 < m:=by omega
  have hp0 : (0:ℤ) < p:=by exact_mod_cast hp.pos
  have hm0' : (0:ℤ) < m:=by exact_mod_cast hm0
  have oN {d : ℕ} (hd : 0 < d) (hdp : d < p) {r y : Qt ℤ}
      (hy : x*r = (d:ℤ) • y) : red p y ∈ S:=by
    have hd0 : (d:Zm p)≠0:=fun hh=>
      have hh':=(ZMod.natCast_eq_zero_iff _ _).mp hh
      (Nat.not_dvd_of_pos_of_lt hd hdp) hh'
    have hs:=hS _ hxs (red p r)
    rw [←map_mul,hy,mH] at hs
    have:=hSc ((d:Zm p)⁻¹) _ hs
    simpa [smul_smul,hd0] using this
  exfalso
  by_cases he : Even m
  · obtain ⟨u,hu⟩:=he
    have hx2 : Even (normSq x):=by rw [hx]; exact (by exact_mod_cast (show Even m from ⟨u,hu⟩) : Even (m:ℤ)).mul_right _
    obtain ⟨r,hr,hr0⟩:=ov x hx2
    obtain ⟨y,hy⟩:=(gV 2 _).mp hr0
    have ed:=congrArg normSq hy
    rw [map_mul,hx,hr,cw] at ed
    have hu' : (m:ℤ)=u+u:=by exact_mod_cast hu
    refine minimal u (by omega) ⟨by omega,by omega,y,?_,oN (d:=2) (by decide) (by omega) hy⟩
    norm_num at ed
    nlinarith [congrArg (fun k:ℤ=>k*p) hu']
  · have hmOdd:=Nat.not_even_iff_odd.mp he
    letI : NeZero m:=⟨hm0.ne'⟩
    let r:=oi m (red m x)
    have hr : red m r = red m x:=red_lift m _
    have pW : ((normSq x:ℤ):Zm m)=0:=by simp [hx]
    have hd : (m:ℤ) ∣ normSq r:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
      rw [go,hr,←go]; exact pW)
    obtain ⟨u,hu⟩:=hd
    have hr0 : r≠0:=by
      intro hz
      have hz' : red m x=0:=by rw [←hr,hz,map_zero]
      obtain ⟨w,hw⟩:=(gV m x).mp hz'
      rw [hw,cw] at hx
      have tu : (m:ℤ) ∣ p:=⟨normSq w,by
        apply mul_left_cancel₀ hm0'.ne' (b:=(p:ℤ))
        nlinarith [hx]⟩
      have pK : m ∣ p:=by exact_mod_cast tu
      rcases (Nat.dvd_prime hp).mp pK with ee|ee <;> omega
    have tV : 0 < u:=pos_of_mul_pos_right (hu ▸ (normSq_nonneg (a:=r)).lt_of_ne' (normSq_ne_zero.mpr hr0)) hm0'.le
    have rg:=kI hmOdd (red m x)
    change normSq r < (m:ℤ)^2 at rg
    rw [hu,sq] at rg
    have huLt:=lt_of_mul_lt_mul_left rg hm0'.le
    have hz : red m (x*star r)=0:=by
      rw [map_mul,oK,hr,self_mul_star,←go,pW,coe_zero]
    obtain ⟨y,hy⟩:=(gV m _).mp hz
    have ed:=congrArg normSq hy
    rw [map_mul,normSq_star,cw,hx,hu] at ed
    refine minimal u.toNat (by omega) ⟨by omega,by omega,y,?_,oN hm0 hmp hy⟩
    rw [Int.toNat_of_nonneg tV.le]
    apply mul_left_cancel₀ (pow_ne_zero 2 hm0'.ne') (b:=normSq y)
    linear_combination -ed
end TunnellQuaternion
end
section
namespace TunnellEigenlines
open Matrix
abbrev Mat (p : ℕ):=Mx (Fin 2) (Fin 2) (Zm p)
def nS {p : ℕ} (W : Mat p) : Option (Zm p)->Prop
  | none=>W 0 1 = 0
  | some r=>W 1 0 + W 1 1 * r = r * (W 0 0 + W 0 1 * r)
instance {p : ℕ} [NeZero p] (W : Mat p) (l : Option (Zm p)) : Decidable (nS W l):=by
  cases l <;> unfold nS <;> infer_instance
end TunnellEigenlines
end
section
namespace TunnellQuaternion
open Matrix Quaternion
variable {p : ℕ} [Fact p.Prime]
structure Model (p : ℕ) where
  f : Qt (Zm p) ≃+* M2 (Zm p)
  det (x) : (f x).det=normSq x
  trace (x) : (f x).trace=2*x.re
  bar (x) : f (star x) = (f x).adjugate
  smul (t : Zm p) (x) : f (t • x)=t • f x
noncomputable def localModel (hp : p≠2) : Model p:=Classical.choice <| by
  classical
  obtain ⟨a,b,hab,h2⟩:=lD p hp
  refine ⟨?_⟩
  exact ⟨RingEquiv.ofBijective (dZ a b hab) (qd a b hab h2),qe a b hab,
    oE a b hab,pt a b hab,fun t x=>by
      change aR a b (t • x) = t • aR a b x
      ext i j; fin_cases i <;> fin_cases j <;> simp [aR] <;> ring⟩
variable (M : Model p)
def bY : Qt ℤ →+* M2 (Zm p):=M.f.toRingHom.comp (red p)
lemma eJ (x : Qt ℤ) : bY M x = 0 ↔ red p x = 0:=
  M.f.map_eq_zero_iff
lemma nY (x : Qt ℤ) : bY M (star x) = (bY M x).adjugate:=by
  change M.f (red p (star x)) = _
  rw [oK,M.bar]
  rfl
lemma lM (x : Qt ℤ) : (bY M x).det = (normSq x : ℤ):=
  (M.det _).trans (go p x).symm
lemma fa {x : Qt ℤ} (hx : normSq x = p) : bY M x ≠ 0:=by
  intro h
  obtain ⟨v,hv⟩:=(gV p x).mp ((eJ M x).mp h)
  have pp:=Fact.out (p:=p.Prime)
  have hh:=congrArg normSq hv
  rw [hx,cw,pow_two,mul_assoc] at hh
  have eq:=mul_left_cancel₀ (by exact_mod_cast pp.ne_zero : (p:ℤ)≠0)
    (show (p:ℤ)*1=p*((p:ℤ)*normSq v) by simpa using hh)
  have hd : (p:ℤ) ∣ 1:=⟨_,eq⟩
  have hdn : p ∣ 1:=by exact_mod_cast hd
  exact pp.not_dvd_one hdn
lemma nd (hp : p≠2) (l : Option (Zm p)) :
    ∃ x : Qt ℤ,normSq x = p /\ bo l (bY M x):=by
  let S:={a : Qt (Zm p) | bo l (M.f a)}
  apply nc Fact.out hp S
  · intro a ha b; change bo l (M.f (a*b)); rw [map_mul]; exact kN ha _
  · intro r a ha; change bo l (M.f (r • a)); rw [M.smul]; exact qi ha _
  · intro a ha; rw [←M.det]; exact rE ha
  · let B : M2 (Zm p):=vecMulVec (eS l) ![1,0]
    refine ⟨M.f.symm B,?_,?_⟩
    · change bo l (M.f (M.f.symm B))
      rw [M.f.apply_symm_apply]
      cases l <;> intro j <;> fin_cases j <;> simp [B,vecMulVec,eS]
    · intro h
      have:=congrArg M.f h
      rw [M.f.apply_symm_apply,map_zero] at this
      cases l with
      | none=>simpa [B,vecMulVec,eS] using congrArg (fun m:M2 (Zm p)=>m 1 0) this
      | some r=>simpa [B,vecMulVec,eS] using congrArg (fun m:M2 (Zm p)=>m 0 0) this
lemma dY (d : ℤ) (hd : d≠0) {x y : Qt ℤ} (h : d • x = d • y) : x=y:=by
  apply QuaternionAlgebra.ext
  all_goals
    first
    | exact mul_left_cancel₀ hd (congrArg (fun x:Qt ℤ=>x.re) h)
    | exact mul_left_cancel₀ hd (congrArg (fun x:Qt ℤ=>x.imI) h)
    | exact mul_left_cancel₀ hd (congrArg (fun x:Qt ℤ=>x.imJ) h)
    | exact mul_left_cancel₀ hd (congrArg (fun x:Qt ℤ=>x.imK) h)
lemma jh {q w : Qt ℤ} (hq : normSq q=p) {l : Option (Zm p)}
    (hl : bo l (bY M q)) (hw : bo l (bY M w)) :
    ∃ x,w=q*x:=by
  have hz:=(lH (fa M hq) hl (bY M w)).mpr hw
  rw [←nY,←map_mul,eJ] at hz
  obtain ⟨x,hx⟩:=(gV p _).mp hz
  refine ⟨x,?_⟩
  apply dY (p:ℤ) (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have he:=congrArg (q*·) hx
  simpa only [←mul_assoc,self_mul_star,hq,coe_mul_eq_smul,Algebra.mul_smul_comm] using he
lemma nt {q w : Qt ℤ} (hq : normSq q=p) (hw : normSq w=p)
    {l : Option (Zm p)} (hl : bo l (bY M q)) :
    bo l (bY M w) ↔ ∃ u : Qt ℤ,normSq u=1 /\ w=q*u:=by
  constructor
  · intro hh
    obtain ⟨u,hu⟩:=jh M hq hl hh
    have h:=hw
    rw [hu,map_mul,hq] at h
    refine ⟨u,?_,hu⟩
    apply mul_left_cancel₀ (by exact_mod_cast (Fact.out:p.Prime).ne_zero : (p:ℤ)≠0)
    simpa using h
  · rintro ⟨u,_,rfl⟩; rw [map_mul]; exact kN hl _
end TunnellQuaternion
end
section
namespace TunnellQuaternion
open Finset Quaternion
variable {p : ℕ} [Fact p.Prime] (M : Model p)
lemma gC {q : jp} (hq : normSq q=p) : ∃! l,bo l (bY M q):=by
  apply lR _ (fa M hq)
  rw [lM,hq]
  simp
noncomputable def classOf (q : jp) : Option (Zm p):=
  if h : normSq q = p then (gC M h).exists.choose else none
lemma dr {q : jp} (hq : normSq q=p) (l : Option (Zm p)) :
    classOf M q=l ↔ bo l (bY M q):=by
  rw [classOf,dif_pos hq]
  have h:=(gC M hq).exists.choose_spec
  constructor
  · rintro rfl
    exact h
  · exact fun h'=>(gC M hq).unique h h'
lemma eX : (quatShell 1).card = 8:=by decide
lemma gt (hp : p≠2) (l : Option (Zm p)) :
    ((quatShell p).filter (fun q=>classOf M q = l)).card = 8:=by
  classical
  obtain ⟨q,hq,hl⟩:=nd M hp l
  rw [←eX]
  symm
  apply card_nbij (fun u=>q*u)
  · intro u hu
    have hu':=mem_quatShell.mp hu
    have hqu : normSq (q*u)=p:=by rw [map_mul,hq,hu']; simp
    refine mem_filter.mpr ⟨mem_quatShell.mpr hqu,(dr M hqu l).mpr ?_⟩
    rw [map_mul]
    exact kN hl _
  · intro u hu v hv h
    apply dY (p:ℤ) (by exact_mod_cast (Fact.out:p.Prime).ne_zero)
    have he:=congrArg (star q * ·) h
    simpa only [←mul_assoc,star_mul_self,hq,coe_mul_eq_smul] using he
  · intro w hw
    obtain ⟨hn,he⟩:=mem_filter.mp hw
    have hn':=mem_quatShell.mp hn
    obtain ⟨u,hu,hw⟩:=(nt M hq hn' hl).mp ((dr M hn' l).mp he)
    exact ⟨u,mem_quatShell.mpr hu,hw.symm⟩
lemma nl (hp : p≠2) (L : Fs (Option (Zm p))) :
    ((quatShell p).filter (fun q=>classOf M q ∈ L)).card = 8*L.card:=by
  classical
  have h:=Finset.sum_fiberwise_eq_sum_filter (quatShell p) L (classOf M) (fun _=>(1:ℕ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  simpa [gt M hp,mul_comm] using h.symm
end TunnellQuaternion
end
section
namespace TunnellQuaternion
open Finset Quaternion
open scoped Classical
noncomputable section
lemma ld {q u v : jp} (hq : normSq q≠0) (h : q*u=q*v) : u=v:=by
  apply dY (normSq q) hq
  have he:=congrArg (star q * ·) h
  simpa only [←mul_assoc,star_mul_self,coe_mul_eq_smul] using he
lemma kr {α : Type*} [DecidableEq α] (D : Fs α) (q : α→jp) {d : ℕ}
    (hd : d≠0) (hq : ∀ a ∈ D,normSq (q a)=d) (n : ℕ) :
    D.card*(quatShell n).card = ∑ w ∈ quatShell (d*n),
      (D.filter (fun a=>∃ u : jp,w=q a*u)).card:=by
  classical
  let S:=D ×ˢ quatShell n
  let f (a : α × jp):=q a.1 * a.2
  have h : (S:Set _).MapsTo f (quatShell (d*n)):=by
    rintro ⟨a,u⟩ h
    obtain ⟨ha,hu⟩:=mem_product.mp h
    exact mem_quatShell.mpr (by simp [f,hq a ha,mem_quatShell.mp hu])
  rw [←card_product,card_eq_sum_card_fiberwise h]
  apply sum_congr rfl
  intro w hw
  apply card_nbij Prod.fst
  · rintro ⟨a,u⟩ h
    obtain ⟨hu,hf⟩:=mem_filter.mp h
    exact mem_filter.mpr ⟨(mem_product.mp hu).1,u,hf.symm⟩
  · rintro ⟨a,u⟩ hu ⟨b,v⟩ hv he
    change a=b at he
    subst b
    obtain ⟨hau,hw'⟩:=mem_filter.mp hu
    have ha:=(mem_product.mp hau).1
    exact Prod.ext rfl (ld (by rw [hq a ha]; exact_mod_cast hd) (hw'.trans (mem_filter.mp hv).2.symm))
  · intro a ha
    obtain ⟨ha',u,rfl⟩:=mem_filter.mp ha
    have hw':=mem_quatShell.mp hw
    rw [map_mul,hq a ha',Nat.cast_mul] at hw'
    have hu:=mul_left_cancel₀ (by exact_mod_cast hd : (d:ℤ)≠0) hw'
    exact ⟨(a,u),mem_filter.mpr ⟨mem_product.mpr ⟨ha',mem_quatShell.mpr hu⟩,rfl⟩,rfl⟩
lemma ck {p : ℕ} [Fact p.Prime] (hp : p≠2) : (quatShell p).card=8*(p+1):=by
  simpa using nl (localModel hp) hp univ
lemma lh {p : ℕ} [Fact p.Prime] (hp : p≠2) (n : ℕ) (w : jp)
    (hw : w∈quatShell (p*n)) :
    ((quatShell p).filter (fun q=>∃ u : jp,w=q*u)).card =
      if red p w=0 then 8*(p+1) else 8:=by
  classical
  let M:=localModel hp
  have hdet : (bY M w).det=0:=by
    rw [lM,mem_quatShell.mp hw]
    simp
  split_ifs with h
  · have hw0:=(eJ M w).mpr h
    have hall : ∀ q ∈ quatShell p,∃ u : jp,w=q*u:=by
      intro q hq
      have hqn:=mem_quatShell.mp hq
      apply jh M hqn ((dr M hqn _).mp rfl)
      rw [hw0]
      cases classOf M q <;> simp [bo]
    simpa [filter_eq_self.mpr hall] using ck hp
  · obtain ⟨l,hl,hu⟩:=lR _ (fun he=>h ((eJ M w).mp he)) hdet
    rw [←gt M hp l]
    congr 1
    apply filter_congr
    intro q hq
    have hqn:=mem_quatShell.mp hq
    constructor
    · rintro ⟨u,rfl⟩
      apply hu
      rw [map_mul]
      exact kN ((dr M hqn _).mp rfl) _
    · intro hq'
      exact jh M hqn ((dr M hqn l).mp hq') hl
lemma iG {p : ℕ} (hp : p≠0) (n : ℕ) :
    ((quatShell (p*n)).filter (fun w=>red p w=0)).card =
      if p∣n then (quatShell (n/p)).card else 0:=by
  classical
  split_ifs with h
  · symm
    apply card_nbij (fun u=>(p:ℤ) • u)
    · intro u hu
      apply mem_filter.mpr ⟨mem_quatShell.mpr ?_,by rw [mH]; simp⟩
      rw [cw,mem_quatShell.mp hu,pow_two,mul_assoc,←Nat.cast_mul,Nat.mul_div_cancel' h]
      simp
    · intro u _ v _ huv
      exact dY p (by exact_mod_cast hp) huv
    · intro w hw
      obtain ⟨hn,hred⟩:=mem_filter.mp hw
      obtain ⟨u,rfl⟩:=(gV p w).mp hred
      refine ⟨u,mem_quatShell.mpr ?_,rfl⟩
      have hh:=mem_quatShell.mp hn
      rw [cw,Nat.cast_mul,←Nat.mul_div_cancel' h] at hh
      simp only [Nat.cast_mul] at hh
      apply mul_left_cancel₀ (pow_ne_zero 2 (by exact_mod_cast hp : (p:ℤ)≠0))
      simpa [pow_two,mul_assoc] using hh
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨hn,hred⟩:=mem_filter.mp hw
    obtain ⟨u,rfl⟩:=(gV p w).mp hred
    have hh:=mem_quatShell.mp hn
    rw [cw,pow_two,mul_assoc,Nat.cast_mul] at hh
    have e:=mul_left_cancel₀ (by exact_mod_cast hp : (p:ℤ)≠0) hh
    exact h (by exact_mod_cast (show (p:ℤ)∣(n:ℤ) from ⟨_,e.symm⟩))
theorem fK {p : ℕ} [Fact p.Prime] (hp : p≠2) (n : ℕ) :
    (p+1)*(quatShell n).card = (quatShell (p*n)).card +
      (if p∣n then p*(quatShell (n/p)).card else 0):=by
  classical
  have h:=kr (quatShell p) id (Fact.out:p.Prime).ne_zero (fun q hq=>mem_quatShell.mp hq) n
  change _ = ∑ w ∈ quatShell (p*n),((quatShell p).filter (fun q=>∃ u : jp,w=q*u)).card at h
  rw [sum_congr rfl (lh hp n),ck hp] at h
  have split (w : jp) : (if red p w=0 then 8*(p+1) else 8) = 8 + (if red p w=0 then 8*p else 0):=by
    split_ifs <;> omega
  simp_rw [split] at h
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,iG (Fact.out:p.Prime).ne_zero] at h
  simp only [nsmul_eq_mul] at h
  split_ifs at h ⊢ <;> nlinarith
end
end TunnellQuaternion
end
namespace TunnellQuaternion
theorem primeSquareShell_card {p : ℕ} (hp : p.Prime) (bl : 2 < p) :
    Fintype.card ↥(quatShell (p ^ 2)) = 8 * (1 + p + p ^ 2):=by
  letI : Fact p.Prime:=⟨hp⟩
  have rY : p ≠ 2:=by omega
  have h:=fK rY p
  rw [ck rY,if_pos (dvd_refl p),Nat.div_self hp.pos,
    eX,← pow_two] at h
  rw [Fintype.card_coe]
  nlinarith
end TunnellQuaternion
end
section
namespace OMA.DaviesMagyar
open Finset
noncomputable def gridDistance (k : ℕ) (θ : Fin 4->ℝ) : ℝ:=
  sInf (Set.range fun z : Fin 4->ℤ=>Real.sqrt (∑ i,(θ i - (z i : ℝ)/k)^2))
theorem bF (k : ℕ) (θ : Fin 4->ℝ) : 0 ≤ gridDistance k θ:=
  le_csInf (Set.range_nonempty _) (fun _ ⟨_,h⟩=>h ▸ Real.sqrt_nonneg _)
theorem cd {k q : ℕ} (hk : 0 < k) (hq : 0 < q) (tu : k ∣ q)
    {R : ℝ} {θ : Fin 4->ℝ} (hfar : ∀ z : Fin 4->ℤ,R^2 ≤ ∑ i,(θ i - (z i : ℝ)/q)^2) :
    R ≤ gridDistance k θ:=by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨z,rfl⟩
  obtain ⟨m,hm⟩:=tu
  have hk' : (k : ℝ) ≠ 0:=by exact_mod_cast hk.ne'
  have hq' : (q : ℝ) ≠ 0:=by exact_mod_cast hq.ne'
  have hm' : (q : ℝ) = (k : ℝ)*m:=by exact_mod_cast hm
  have qG (i : Fin 4) : (((z i * (m : ℤ) : ℤ) : ℝ)/q) = (z i : ℝ)/k:=by
    push_cast
    field_simp
    rw [hm']
    ring
  have H:=hfar (fun i=>z i*(m : ℤ))
  simp_rw [qG] at H
  exact Real.le_sqrt_of_sq_le H
def rho (level k : ℕ) : ℕ:=2^(k.factorization 2) * Nat.gcd level (ordCompl[2] k)
noncomputable def coefficient (p k : ℕ) : ℝ:=
  (k : ℝ)^(-(11/8 : ℝ)) * (rho (p^2) k : ℝ)^(1/2 : ℝ)
theorem fE {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hlt : k < p) :
    coefficient p k = modulusWeight k:=by
  have rV : ¬ p ∣ ordCompl[2] k:=
    fun h=>hlt.not_ge (Nat.le_of_dvd hk (h.trans (Nat.ordCompl_dvd k 2)))
  have cop : (p^2).Coprime (ordCompl[2] k):=(hp.coprime_iff_not_dvd.mpr rV).pow_left 2
  rw [coefficient,rho,cop.gcd_eq_one,mul_one,lk]
  push_cast
  rw [← Real.rpow_natCast 2 (k.factorization 2),← Real.rpow_mul (by norm_num)]
  congr 2
  ring
theorem lF {p : ℕ} (hp : p.Prime) (bl : 2 < p) :
    coefficient p p = (p : ℝ)^(-(7/8 : ℝ)):=by
  have h2 : ¬ 2 ∣ p:=by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
  have val0:=Nat.factorization_eq_zero_of_not_dvd h2
  have gr : Nat.gcd (p^2) p = p:=Nat.gcd_eq_right (dvd_pow_self _ (by decide : 2 ≠ 0))
  have hr : rho (p^2) p = p:=by simpa [rho,val0,gr]
  have pp : (0 : ℝ) < p:=by exact_mod_cast hp.pos
  rw [coefficient,hr,← Real.rpow_add pp]
  norm_num
noncomputable def decay (p : ℕ) (r : ℝ) : ℝ:=(1 + (p : ℝ)*r)^(-(3/2 : ℝ))
theorem decay_nonneg (p : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ decay p r:=by
  unfold decay
  positivity
theorem kW (p : ℕ) {r : ℝ} (hr : 0 ≤ r) : decay p r ≤ 1:=by
  have b:=Real.rpow_le_rpow_of_nonpos (show (0 : ℝ) < 1 by norm_num)
    (show (1 : ℝ) ≤ 1 + (p : ℝ)*r from le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hr))
    (by norm_num : -(3/2 : ℝ) ≤ 0)
  simpa [decay] using b
def fl (M : ℕ->(Fin 4->ℝ)->ℝ) : Prop:=
  ∃ K > (0 : ℝ),∀ p : ℕ,p.Prime->2 < p->∀ θ : Fin 4->ℝ,
    |M p θ| ≤ K*((∑ k ∈ Icc 1 p,coefficient p k*decay p (gridDistance k θ))
      + (p : ℝ)^(-(1/4 : ℝ)))
end OMA.DaviesMagyar
end
section
namespace OMA.DaviesMagyar
open Finset
open scoped BigOperators
abbrev aA (p : ℕ):=↥(TunnellQuaternion.quatShell (p ^ 2))
def cT (z : Qt ℤ) : Fin 4->ℤ:=![z.re,z.imI,z.imJ,z.imK]
noncomputable def shellAngle (p : ℕ) (θ : Fin 4->ℝ) (z : aA p) : ℝ:=
  2 * Real.pi * ∑ i,(cT z.val i : ℝ) * θ i
noncomputable def shellAverage (p : ℕ) (θ : Fin 4->ℝ) : ℝ:=
  (1 / (Fintype.card (aA p) : ℝ)) * ∑ z,Real.cos (shellAngle p θ z)
noncomputable def shellExponentialSum (p : ℕ) (θ : Fin 4->ℝ) : ℂ:=
  ∑ z,Complex.exp (((shellAngle p θ z : ℝ) : ℂ) * Complex.I)
def RawMagyarEstimate : Prop:=
  ∃ K > (0 : ℝ),∀ p : ℕ,p.Prime->2 < p->∀ θ : Fin 4->ℝ,
    ‖shellExponentialSum p θ‖ ≤ K * ((p : ℝ) ^ 2 *
        (∑ k ∈ Icc 1 p,coefficient p k * decay p (gridDistance k θ))
      + ((p : ℝ) ^ 2) ^ (7 / 8 : ℝ))
theorem normalized_of_rawMagyar (hraw : RawMagyarEstimate) :
    fl shellAverage:=by
  obtain ⟨K,hK,h⟩:=hraw
  refine ⟨K / 8,by positivity,?_⟩
  intro p hp bl θ
  have eN : 0 < (p : ℝ):=by exact_mod_cast hp.pos
  have dE : (Fintype.card (aA p) : ℝ) = 8 * (1 + p + (p : ℝ) ^ 2):=by
    exact_mod_cast TunnellQuaternion.primeSquareShell_card hp bl
  have sr : 8 * (p : ℝ) ^ 2 ≤ (Fintype.card (aA p) : ℝ):=by
    rw [dE]
    nlinarith
  have ty : (shellExponentialSum p θ).re = ∑ z,Real.cos (shellAngle p θ z):=by
    simp only [shellExponentialSum,Complex.re_sum,Complex.exp_ofReal_mul_I_re]
  have or : ((p : ℝ) ^ 2) ^ (7/8 : ℝ) = (p : ℝ)^2 * (p : ℝ)^(-(1/4 : ℝ)):=by
    rw [← Real.rpow_natCast (p : ℝ) 2,← Real.rpow_mul eN.le,← Real.rpow_add eN]
    norm_num
  unfold shellAverage
  have tA : |(Fintype.card (aA p) : ℝ)| = (Fintype.card (aA p) : ℝ):=
    abs_of_nonneg (Nat.cast_nonneg _)
  rw [← ty,one_div_mul_eq_div,abs_div,tA]
  calc
    _ ≤ ‖shellExponentialSum p θ‖ / (Fintype.card (aA p) : ℝ):=
      div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) (Nat.cast_nonneg _)
    _ ≤ ‖shellExponentialSum p θ‖ / (8 * (p : ℝ) ^ 2):=
      div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) sr
    _ ≤ _:=(div_le_div_of_nonneg_right (h p hp bl θ) (by positivity :
      0 ≤ 8 * (p : ℝ) ^ 2)).trans_eq (by rw [or]; field_simp)
end OMA.DaviesMagyar
end
section
namespace OMA.DaviesMagyar
open Finset Filter
open scoped Topology
theorem kK (p Q B : ℕ) (hp : p.Prime) (bl : 2 < p)
    (hB : 0 < B) (θ : Fin 4->ℝ)
    (far : ∀ k,0 < k->k ≤ Q->(B : ℝ) ≤ 1 + (p : ℝ)*gridDistance k θ)
    {τ : ℝ} (jZ : ∀ S : Fs ℕ,(∀ k ∈ S,Q ≤ k)->∑ k ∈ S,modulusWeight k < τ) :
    (∑ k ∈ Icc 1 p,coefficient p k*decay p (gridDistance k θ)) ≤
      (∑' k : ℕ,modulusWeight k)*(B : ℝ)^(-(3/2 : ℝ)) + τ + (p : ℝ)^(-(7/8 : ℝ)):=by
  classical
  let I:=Icc 1 p
  let S:=I.erase p
  let H:=S.filter (fun k=>k ≤ Q)
  let T:=S.filter (fun k=>¬ k ≤ Q)
  let f (k : ℕ):=coefficient p k*decay p (gridDistance k θ)
  have hpI : p ∈ I:=mem_Icc.mpr ⟨hp.pos,le_rfl⟩
  have cE {k : ℕ} (hk : k ∈ S) : 0 < k /\ k < p:=by
    obtain ⟨hne,hi⟩:=mem_erase.mp hk
    obtain ⟨lo,hi⟩:=mem_Icc.mp hi
    exact ⟨lo,lt_of_le_of_ne hi hne⟩
  have hh : ∑ k ∈ H,f k ≤ (∑' k : ℕ,modulusWeight k)*(B : ℝ)^(-(3/2 : ℝ)):=by
    calc
      _ ≤ ∑ k ∈ H,modulusWeight k*(B : ℝ)^(-(3/2 : ℝ)):=by
        apply sum_le_sum
        intro k hk
        obtain ⟨hs,hkQ⟩:=mem_filter.mp hk
        obtain ⟨eN,hlt⟩:=cE hs
        dsimp [f]
        rw [fE hp eN hlt]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hB) (far k eN hkQ) (by norm_num))
          (cm k)
      _ = (∑ k ∈ H,modulusWeight k)*(B : ℝ)^(-(3/2 : ℝ)):=(Finset.sum_mul ..).symm
      _ ≤ _:=mul_le_mul_of_nonneg_right
        (cX.sum_le_tsum H (fun k _=>cm k)) (by positivity)
  have ht : ∑ k ∈ T,f k ≤ τ:=by
    apply le_trans _ (jZ T (fun k hk=>by have h:=(mem_filter.mp hk).2; omega)).le
    apply sum_le_sum
    intro k hk
    obtain ⟨eN,hlt⟩:=cE (mem_filter.mp hk).1
    dsimp [f]
    rw [fE hp eN hlt]
    exact mul_le_of_le_one_right (cm _) (kW _ (bF _ _))
  have hexc : f p ≤ (p : ℝ)^(-(7/8 : ℝ)):=by
    dsimp [f]
    rw [lF hp bl]
    exact mul_le_of_le_one_right (by positivity) (kW _ (bF _ _))
  have split : ∑ k ∈ H,f k + ∑ k ∈ T,f k = ∑ k ∈ S,f k:=sum_filter_add_sum_filter_not S _ _
  have erase : ∑ k ∈ S,f k + f p = ∑ k ∈ I,f k:=sum_erase_add I f hpI
  change ∑ k ∈ I,f k ≤ _
  rw [← erase,← split]
  exact add_le_add (add_le_add hh ht) hexc
def fm (M : ℕ->(Fin 4->ℝ)->ℝ) : Prop:=
  ∀ e : ℝ,0 < e->∃ (q : ℕ) (C : ℝ),0 < q /\ 0 < C /\
    ∃ P : ℕ,∀ p : ℕ,P ≤ p->p.Prime->2 < p->∀ θ : Fin 4->ℝ,
      (∀ z : Fin 4->ℤ,(C/p)^2 ≤ ∑ i,(θ i-(z i : ℝ)/q)^2)->|M p θ| ≤ e
theorem bQ (a K : ℝ) (ha : 0 < a) {τ : ℝ} (hτ : 0 < τ) :
    ∃ N : ℕ,∀ p ≥ N,K*(p : ℝ)^(-a) < τ:=by
  have conv : Tendsto (fun p : ℕ=>(p : ℝ)^(-a)) atTop (𝓝 0):=
    (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop
  have res : Tendsto (fun p : ℕ=>K*(p : ℝ)^(-a)) atTop (𝓝 0):=by
    simpa using conv.const_mul K
  exact eventually_atTop.mp (res.eventually_lt_const hτ)
theorem minorArc_of_normalizedEstimate {M : ℕ->(Fin 4->ℝ)->ℝ} (hM : fl M) :
    fm M:=by
  obtain ⟨K,hK,gu⟩:=hM
  intro e he
  let τ:=e/(4*K)
  have hτ : 0 < τ:=div_pos he (by positivity)
  obtain ⟨Q,hQ,jZ⟩:=cL hτ
  obtain ⟨B₀,hB₀⟩:=bQ (3/2) (∑' k : ℕ,modulusWeight k) (by norm_num) hτ
  obtain ⟨P₁,hP₁⟩:=bQ (7/8) 1 (by norm_num) hτ
  obtain ⟨P₂,hP₂⟩:=bQ (1/4) 1 (by norm_num) hτ
  let B:=B₀+1
  have hB : 0 < B:=Nat.succ_pos _
  refine ⟨Q.factorial,(B : ℝ),Nat.factorial_pos _,by exact_mod_cast hB,max P₁ P₂,?_⟩
  intro p hpP hp bl θ outside
  have pp : (0 : ℝ) < p:=by exact_mod_cast hp.pos
  have far (k : ℕ) (hk : 0 < k) (hkQ : k ≤ Q) : (B : ℝ) ≤ 1+(p : ℝ)*gridDistance k θ:=by
    have hd:=cd hk (Nat.factorial_pos _) (Nat.dvd_factorial hk hkQ) outside
    have h:=(div_le_iff₀ pp).mp hd
    linarith [mul_comm (gridDistance k θ) (p : ℝ)]
  have sumB:=kK p Q B hp bl hB θ far jZ
  have sh:=hB₀ B (Nat.le_succ _)
  have exc : (p : ℝ)^(-(7/8 : ℝ)) < τ:=by simpa using hP₁ p ((le_max_left _ _).trans hpP)
  have err : (p : ℝ)^(-(1/4 : ℝ)) < τ:=by simpa using hP₂ p ((le_max_right _ _).trans hpP)
  have val : K*(4*τ) = e:=by dsimp [τ]; field_simp
  rw [← val]
  exact (gu p hp bl θ).trans (mul_le_mul_of_nonneg_left (by linarith) hK.le)
end OMA.DaviesMagyar
end
section
theorem OMA.DaviesMagyar.pr115319_of_rawMagyar
    (H : OMA.DaviesMagyar.RawMagyarEstimate) :
    OMA.DaviesDirectRotation.H1:=by
  exact OMA.DaviesMagyar.minorArc_of_normalizedEstimate
    (OMA.DaviesMagyar.normalized_of_rawMagyar H)
end
section
namespace OMA.DaviesMagyar
noncomputable def latticeSum (N : ℕ) (θ : Fin 4->ℝ) : ℂ:=
  ∑ z : ↥(TunnellQuaternion.quatShell N),Complex.exp
    (((2 * Real.pi * ∑ i,(cT z.val i : ℝ) * θ i : ℝ) : ℂ) * Complex.I)
def jr : Prop:=
  ∃ K > (0 : ℝ),∀ N : ℕ,1 ≤ N->∀ θ : Fin 4->ℝ,
    ‖latticeSum N θ‖ ≤ K * ((N : ℝ) * (∑ k ∈ Finset.Icc 1 N.sqrt,
      ((k : ℝ) ^ (-(11/8 : ℝ)) * (rho N k : ℝ) ^ (1/2 : ℝ)) *
        (1 + Real.sqrt N * gridDistance k θ) ^ (-(3/2 : ℝ))) + (N : ℝ) ^ (7/8 : ℝ))
theorem md (h : jr) : RawMagyarEstimate:=by
  obtain ⟨K,hK,est⟩:=h
  refine ⟨K,hK,?_⟩
  intro p hp bl θ
  have hN : 1 ≤ p ^ 2:=Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
  have ec : latticeSum (p ^ 2) θ = shellExponentialSum p θ:=rfl
  simpa only [ec,Nat.sqrt_eq',Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg p),
    coefficient,decay] using est (p ^ 2) hN θ
theorem pr115319_of_Magyar_estimate (h : jr) :
    OMA.DaviesDirectRotation.H1:=
  pr115319_of_rawMagyar (md h)
end OMA.DaviesMagyar
end
section
namespace OMA.DaviesTheta
open Finset
open OMA.DaviesMagyar
def box (N : ℕ) : Fs ℤ:=Icc (-(N : ℤ)) (N : ℤ)
noncomputable def shellBox (N : ℕ) : Fs (Fin 4->↥(box N)):=
  univ.filter (fun x=>∑ i,(x i).val^2 = (N : ℤ))
theorem ks {N : ℕ} (z : ↥(TunnellQuaternion.quatShell N)) (i : Fin 4) :
    cT z.val i ∈ box N:=by
  have h:=z.property
  simp only [TunnellQuaternion.quatShell,mem_filter,mem_map_equiv,mem_product] at h
  obtain ⟨h0,h1,h2,h3⟩:=h.1
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
theorem mF (z : Qt ℤ) :
    ∑ i,(cT z i)^2 = Quaternion.normSq z:=by
  rw [Quaternion.normSq_def']
  simp [Fin.sum_univ_succ,cT]
  ring
noncomputable def shellBoxEquiv (N : ℕ) : ↥(TunnellQuaternion.quatShell N) ≃ ↥(shellBox N) where
  toFun z:=⟨fun i=>⟨cT z.val i,ks z i⟩,by
    apply mem_filter.mpr
    exact ⟨mem_univ _,(mF z.val).trans (TunnellQuaternion.mem_quatShell.mp z.property)⟩⟩
  invFun x:=⟨⟨(x.val 0).val,(x.val 1).val,(x.val 2).val,(x.val 3).val⟩,by
    apply TunnellQuaternion.mem_quatShell.mpr
    apply (TunnellQuaternion.normSq_mk _ _ _ _).trans
    have h:=(mem_filter.mp x.property).2
    simpa [Fin.sum_univ_succ,add_assoc] using h⟩
  left_inv z:=by rfl
  right_inv x:=by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    fin_cases i <;> rfl
theorem eW (N : ℕ) (θ : Fin 4->ℝ) :
    (∑ x ∈ shellBox N,Complex.exp (((2*Real.pi*∑ i,((x i).val : ℝ)*θ i : ℝ) : ℂ)*Complex.I)) =
      OMA.DaviesMagyar.latticeSum N θ:=by
  let f (x : Fin 4->↥(box N)):=Complex.exp (((2*Real.pi*∑ i,((x i).val : ℝ)*θ i : ℝ) : ℂ)*Complex.I)
  symm
  calc
    _ = ∑ z : ↥(TunnellQuaternion.quatShell N),f ((shellBoxEquiv N z).val):=rfl
    _ = ∑ x : ↥(shellBox N),f x.val:=(shellBoxEquiv N).sum_comp (fun x=>f x.val)
    _ = _:=Finset.sum_coe_sort (shellBox N) f
end OMA.DaviesTheta
end
section
namespace OMA.DaviesTheta
open Finset AddCircle MeasureTheory
noncomputable def linearWeight (θ : ℝ) (k : ℤ) : ℂ:=
  Complex.exp (((2*Real.pi*((k : ℝ)*θ) : ℝ) : ℂ)*Complex.I)
noncomputable def shellTheta (N : ℕ) (c : ℂ) (θ : ℝ) (α : UnitAddCircle) : ℂ:=
  thetaSum (fun k : ↥(box N)=>k.val^2)
    (fun k=>Complex.exp (c*(k.val : ℂ)^2)*linearWeight θ k.val) α
theorem iT (N : ℕ) (θ : Fin 4->ℝ) (x : Fin 4->↥(box N)) :
    ∏ i,linearWeight (θ i) (x i).val =
      Complex.exp (((2*Real.pi*∑ i,((x i).val : ℝ)*θ i : ℝ) : ℂ)*Complex.I):=by
  unfold linearWeight
  rw [← Complex.exp_sum,← Finset.sum_mul,← Complex.ofReal_sum,← Finset.mul_sum]
theorem lg {N : ℕ} (c : ℂ) {x : Fin 4->↥(box N)} (hx : x ∈ shellBox N) :
    ∏ i,Complex.exp (c*((x i).val : ℂ)^2) = Complex.exp (c*(N : ℂ)):=by
  have deg : ∑ i,(x i).val^2=(N : ℤ):=(mem_filter.mp hx).2
  have degC : ∑ i,((x i).val : ℂ)^2=(N : ℂ):=by exact_mod_cast deg
  rw [← Complex.exp_sum,← Finset.mul_sum,degC]
theorem cZ (N : ℕ) (c : ℂ) (θ : Fin 4->ℝ) :
    fourierCoeff (fun α : UnitAddCircle=>∏ i,shellTheta N c (θ i) α) (N : ℤ) =
      Complex.exp (c*(N : ℂ))*OMA.DaviesMagyar.latticeSum N θ:=by
  classical
  unfold shellTheta
  rw [cx]
  rw [← eW,Finset.mul_sum]
  change ∑ x ∈ shellBox N,_ = _
  apply sum_congr rfl
  intro x hx
  rw [prod_mul_distrib,lg c hx,iT]
theorem dP (N : ℕ) (c : ℂ) (θ : Fin 4->ℝ) :
    (∫ α : UnitAddCircle,fourier (-(N : ℤ)) α * (∏ i,shellTheta N c (θ i) α) ∂haarAddCircle) =
      Complex.exp (c*(N : ℂ))*OMA.DaviesMagyar.latticeSum N θ:=
  cZ N c θ
theorem latticeSum_eq_circle_integral (N : ℕ) (θ : Fin 4->ℝ) :
    OMA.DaviesMagyar.latticeSum N θ =
      ∫ α : UnitAddCircle,fourier (-(N : ℤ)) α * (∏ i,shellTheta N 0 (θ i) α) ∂haarAddCircle:=by
  simpa using (dP N 0 θ).symm
end OMA.DaviesTheta
end
section
namespace OMA.DaviesTheta
noncomputable def gaussianWeight (ρ : ℝ) (n : ℤ) : ℝ:=Real.exp (-ρ*(n : ℝ)^2)
theorem aw (ρ : ℝ) (n : ℤ) : 0 ≤ gaussianWeight ρ n:=
  (Real.exp_pos _).le
theorem aL (ρ : ℝ) (hρ : 0 < ρ) : Summable (gaussianWeight ρ):=by
  have hs:=summable_pow_mul_jacobiTheta₂_term_bound 0 (T:=ρ/Real.pi) (div_pos hρ Real.pi_pos) 0
  apply hs.congr
  intro n
  simp only [pow_zero,one_mul,mul_zero,zero_mul,sub_zero,gaussianWeight]
  congr 1
  field_simp <;> ring
def nT (I : Type*) : (Fin 4->I) ≃ (((I × I) × I) × I) where
  toFun x:=(((x 0,x 1),x 2),x 3)
  invFun z:=![z.1.1.1,z.1.1.2,z.1.2,z.2]
  left_inv x:=by funext i; fin_cases i <;> rfl
  right_inv _:=rfl
theorem bx (ρ : ℝ) (hρ : 0 < ρ) :
    Summable (fun x : Fin 4->ℤ=>∏ i,gaussianWeight ρ (x i)):=by
  let g:=gaussianWeight ρ
  have h:=aL ρ hρ
  have h₂:=h.mul_of_nonneg h (aw ρ) (aw ρ)
  have h₃:=h₂.mul_of_nonneg h (fun z=>mul_nonneg (aw ρ _) (aw ρ _))
    (aw ρ)
  have h₄:=h₃.mul_of_nonneg h (fun z=>mul_nonneg (mul_nonneg (aw ρ _)
    (aw ρ _)) (aw ρ _)) (aw ρ)
  exact (h₄.comp_injective (nT ℤ).injective).congr
    (fun x=>(Fin.prod_univ_four (fun i=>g (x i))).symm)
theorem summable_gaussian_dominated {ρ : ℝ} (hρ : 0 < ρ) {w : (Fin 4->ℤ)->ℂ}
    (aI : ∀ x,‖w x‖ ≤ ∏ i,gaussianWeight ρ (x i)) : Summable w:=
  (bx ρ hρ).of_norm_bounded aI
theorem iU (w : Fin 4->ℤ->ℂ) (hw : ∀ i,Summable (fun k=>‖w i k‖)) :
    (∏ i,(∑' k,w i k)) = ∑' x : Fin 4->ℤ,∏ i,w i (x i):=by
  let f₂ (z : ℤ × ℤ):=w 0 z.1 * w 1 z.2
  let f₃ (z : (ℤ × ℤ) × ℤ):=f₂ z.1 * w 2 z.2
  let f₄ (z : ((ℤ × ℤ) × ℤ) × ℤ):=f₃ z.1 * w 3 z.2
  have h₂ : Summable (fun z=>‖f₂ z‖):=(hw 0).mul_norm (hw 1)
  have h₃ : Summable (fun z=>‖f₃ z‖):=h₂.mul_norm (hw 2)
  have e₂ : (∑' n,w 0 n)*(∑' n,w 1 n) = ∑' z,f₂ z:=tsum_mul_tsum_of_summable_norm (hw 0) (hw 1)
  have e₃ : (∑' z,f₂ z)*(∑' n,w 2 n) = ∑' z,f₃ z:=tsum_mul_tsum_of_summable_norm h₂ (hw 2)
  have e₄ : (∑' z,f₃ z)*(∑' n,w 3 n) = ∑' z,f₄ z:=tsum_mul_tsum_of_summable_norm h₃ (hw 3)
  rw [Fin.prod_univ_four,e₂,e₃,e₄,← (nT ℤ).tsum_eq f₄]
  exact tsum_congr (fun x=>(Fin.prod_univ_four (fun i=>w i (x i))).symm)
end OMA.DaviesTheta
end
section
namespace OMA.DaviesTheta
open AddCircle MeasureTheory
theorem gs {I : Type*} [Countable I] (k : I->ℤ) (w : I->ℂ)
    (hw : Summable (fun x=>‖w x‖)) (N : ℤ) :
    fourierCoeff (fun α : UnitAddCircle=>∑' x : I,w x*fourier (k x) α) N =
      ∑' x : I,if k x=N then w x else 0:=by
  let F (x : I) (α : UnitAddCircle):=fourier (-N) α*(w x*fourier (k x) α)
  have qQ (x : I) : Integrable (F x) haarAddCircle:=
    ((fourier (-N)).continuous.mul (continuous_const.mul (fourier (k x)).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have tS (x : I) : ∫ α : UnitAddCircle,‖F x α‖ ∂haarAddCircle = ‖w x‖:=by
    simp [F,norm_mul,fourier_apply,Circle.norm_coe]
  have qS : Summable (fun x : I=>∫ α : UnitAddCircle,‖F x α‖ ∂haarAddCircle):=by
    simpa only [tS] using hw
  have ow (x : I) : (∫ α : UnitAddCircle,F x α ∂haarAddCircle) = if k x=N then w x else 0:=by
    change fourierCoeff (fun α : UnitAddCircle=>w x*fourier (k x) α) N = _
    rw [fourierCoeff.const_mul,fourierCoeff_fourier]
    by_cases h : k x=N <;> simp [h]
  unfold fourierCoeff
  simp only [smul_eq_mul,← tsum_mul_left]
  change (∫ α : UnitAddCircle,∑' x : I,F x α ∂haarAddCircle) = _
  rw [← integral_tsum_of_summable_integral_norm qQ qS]
  simp only [ow]
end OMA.DaviesTheta
end
section
namespace OMA.DaviesTheta
open Finset
def kq (x : Fin 4->ℤ) : ℤ:=∑ i,(x i)^2
def nO {N : ℕ} (v : Fin 4->↥(box N)) : Fin 4->ℤ:=fun i=>(v i).val
theorem lX (N : ℕ) : Function.Injective (@nO N):=by
  intro x y eq
  funext i
  exact Subtype.ext (congrFun eq i)
theorem jL (N : ℕ) (x : Fin 4->ℤ) :
    kq x = (N : ℤ) ↔ x ∈ (shellBox N).image nO:=by
  classical
  constructor
  · intro hx
    let z : Qt ℤ:=⟨x 0,x 1,x 2,x 3⟩
    have hz : z ∈ TunnellQuaternion.quatShell N:=by
      apply TunnellQuaternion.mem_quatShell.mpr
      rw [TunnellQuaternion.normSq_mk]
      simpa [kq,Fin.sum_univ_succ,add_assoc] using hx
    let v:=shellBoxEquiv N ⟨z,hz⟩
    refine mem_image.mpr ⟨v.val,v.property,?_⟩
    funext i
    fin_cases i <;> rfl
  · rintro hx
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
    exact (mem_filter.mp hy).2
theorem pu (N : ℕ) (a : (Fin 4->ℤ)->ℂ) :
    (∑' x : Fin 4->ℤ,if kq x=(N : ℤ) then a x else 0) = ∑ y ∈ shellBox N,a (nO y):=by
  classical
  let S:=(shellBox N).image nO
  rw [tsum_eq_sum (s:=S) (fun x hx=>if_neg (fun he=>hx ((jL N x).mp he)))]
  calc
    _ = ∑ x ∈ S,a x:=sum_congr rfl (fun x hx=>if_pos ((jL N x).mpr hx))
    _ = _:=sum_image (fun _ _ _ _ h=>lX N h)
end OMA.DaviesTheta
end
section
namespace OMA.DaviesTheta
open Finset AddCircle MeasureTheory
noncomputable def gaussianAmplitude (ρ θ : ℝ) (k : ℤ) : ℂ:=
  (gaussianWeight ρ k : ℂ)*linearWeight θ k
noncomputable def gaussianTheta (ρ θ : ℝ) (α : UnitAddCircle) : ℂ:=
  ∑' k : ℤ,gaussianAmplitude ρ θ k * fourier (k^2) α
theorem dm (ρ θ : ℝ) (k : ℤ) :
    ‖gaussianAmplitude ρ θ k‖ = gaussianWeight ρ k:=by
  simp [gaussianAmplitude,linearWeight,Complex.norm_exp,Complex.mul_re,aw]
theorem bK (ρ θ : ℝ) (k : ℤ) (α : UnitAddCircle) :
    ‖gaussianAmplitude ρ θ k * fourier (k^2) α‖ = gaussianWeight ρ k:=by
  rw [norm_mul,dm,fourier_apply,Circle.norm_coe,mul_one]
theorem lG (ρ θ : ℝ) (k : ℤ) : gaussianAmplitude ρ θ k =
    Complex.exp (-(ρ : ℂ)*(k : ℂ)^2)*linearWeight θ k:=by
  simp [gaussianAmplitude,gaussianWeight,Complex.ofReal_exp]
theorem bD (N : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (θ : Fin 4->ℝ) :
    fourierCoeff (fun α : UnitAddCircle=>∏ i,gaussianTheta ρ (θ i) α) (N : ℤ) =
      Complex.exp (-(ρ : ℂ)*(N : ℂ))*OMA.DaviesMagyar.latticeSum N θ:=by
  classical
  let A (x : Fin 4->ℤ):=∏ i,gaussianAmplitude ρ (θ i) (x i)
  have hA : Summable (fun x : Fin 4->ℤ=>‖A x‖):=by
    simpa only [A,norm_prod,dm] using bx ρ hρ
  have pO : (fun α : UnitAddCircle=>∏ i,gaussianTheta ρ (θ i) α) =
      fun α : UnitAddCircle=>∑' x : Fin 4->ℤ,A x * fourier (kq x) α:=by
    funext α
    unfold gaussianTheta
    rw [iU _ (fun i=>by simpa only [bK] using aL ρ hρ)]
    apply tsum_congr
    intro x
    rw [prod_mul_distrib]
    congr 1
    simp only [kq,Fin.prod_univ_four,Fin.sum_univ_four,fourier_add]
  rw [pO,gs _ _ hA,pu]
  rw [← cZ N (-(ρ : ℂ)) θ]
  unfold shellTheta
  rw [cx]
  change ∑ y ∈ shellBox N,A (nO y) = ∑ y ∈ shellBox N,_
  apply sum_congr rfl
  intro y _
  simp only [A,nO,lG]
theorem gaussianTheta_shell_integral (N : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (θ : Fin 4->ℝ) :
    (∫ α : UnitAddCircle,fourier (-(N : ℤ)) α*(∏ i,gaussianTheta ρ (θ i) α) ∂haarAddCircle) =
      Complex.exp (-(ρ : ℂ)*(N : ℂ))*OMA.DaviesMagyar.latticeSum N θ:=
  bD N ρ hρ θ
end OMA.DaviesTheta
end
section
namespace OMA.DaviesAssembly
open OMA.DaviesTheta OMA.DaviesMagyar AddCircle MeasureTheory Finset
open scoped Interval
noncomputable def shellIntegrand (p : ℕ) (θ : Fin 4->ℝ) (x : ℝ) : ℂ:=
  fourier (-((p^2:ℕ):ℤ)) (x:UnitAddCircle) *
    ∏ i : Fin 4,gaussianTheta (1/(p:ℝ)^2) (θ i) (x:UnitAddCircle)
theorem fR (ρ θ : ℝ) (hρ : 0<ρ) :
    Continuous (gaussianTheta ρ θ):=
  continuous_tsum (fun k=>continuous_const.mul (map_continuous (fourier (k^2))))
    (aL ρ hρ) (fun k x=>(bK ρ θ k x).le)
theorem fo {p : ℕ} (hp : 0<p) (θ : Fin 4->ℝ) :
    Continuous (shellIntegrand p θ):=by
  have hc:=AddCircle.continuous_mk' (1:ℝ)
  apply ((map_continuous (fourier (-((p^2:ℕ):ℤ)))).comp hc).mul
  apply continuous_finsetProd
  intro i _
  exact (fR _ _ (by positivity)).comp hc
theorem gj (p : ℕ) (θ : Fin 4->ℝ) :
    Function.Periodic (shellIntegrand p θ) 1:=by
  intro x
  simp only [shellIntegrand,AddCircle.coe_add_period]
theorem dL {p : ℕ} (hp : 0<p) (θ : Fin 4->ℝ) :
    (∫ x in (0:ℝ)..1,shellIntegrand p θ x) =
      Complex.exp (-1) * latticeSum (p^2) θ:=by
  have h:=bD (p^2) (1/(p:ℝ)^2) (by positivity) θ
  rw [fourierCoeff_eq_intervalIntegral _ _ 0] at h
  have hc : -(((1/(p:ℝ)^2:ℝ):ℂ))*((p^2:ℕ):ℂ) = -1:=by
    have hn : (p:ℂ) ≠ 0:=by exact_mod_cast hp.ne'
    push_cast
    field_simp
  rw [hc] at h
  simpa only [shellIntegrand,zero_add,div_one,one_smul,smul_eq_mul] using h
end OMA.DaviesAssembly
end
section
namespace OMA.DaviesTheta
open Finset AddCircle
theorem iQ (q : ℕ) [NeZero q] (f : ℤ->ℂ) (hf : Summable f) :
    (∑' n : ℤ,f n) = ∑ r : Fin q,∑' m : ℤ,f ((r.val : ℤ)+(q : ℤ)*m):=by
  let e : ℤ ≃ Fin q × ℤ:=(Int.divModEquiv q).trans (Equiv.prodComm _ _)
  let g:=fun p : Fin q × ℤ=>f (e.symm p)
  have hg : Summable g:=e.symm.summable_iff.mpr hf
  calc
    _ = ∑' p,g p:=(e.symm.tsum_eq f).symm
    _ = _:=by
      rw [hg.tsum_prod,tsum_fintype]
      apply sum_congr rfl
      intro r _
      apply tsum_congr
      intro m
      change f (m*(q : ℤ)+(r.val : ℤ)) = _
      congr 1
      ring
noncomputable def complexWidth (ρ β : ℝ) : ℂ:=(ρ : ℂ)/Real.pi - 2*(β : ℂ)*Complex.I
theorem bi {ρ : ℝ} (hρ : 0 < ρ) (β : ℝ) : 0 < (complexWidth ρ β).re:=by
  simpa [complexWidth,←Complex.ofReal_div,Complex.mul_re] using div_pos hρ Real.pi_pos
noncomputable def archMode (t : ℂ) (θ : ℝ) (k : ℤ) : ℂ:=
  Complex.exp (-(Real.pi : ℂ)*t*(k : ℂ)^2 + 2*Real.pi*Complex.I*(θ : ℂ)*(k : ℂ))
theorem nu (q : ℕ) [NeZero q] (a k : ℤ) (ρ θ β : ℝ) :
    gaussianAmplitude ρ θ k*fourier (k^2) ((((a : ℝ)/q+β : ℝ)) : UnitAddCircle) =
      ZMod.stdAddChar ((a*k^2 : ℤ) : Zm q) * archMode (complexWidth ρ β) θ k:=by
  rw [gaussianAmplitude,gaussianWeight,linearWeight,Complex.ofReal_exp,
    fourier_coe_apply,ZMod.stdAddChar_coe,archMode,←Complex.exp_add,←Complex.exp_add,←Complex.exp_add]
  congr 1
  push_cast
  have hq : (q : ℂ) ≠ 0:=by exact_mod_cast (NeZero.ne q)
  have hπ : (Real.pi : ℂ) ≠ 0:=by exact_mod_cast Real.pi_ne_zero
  unfold complexWidth
  field_simp
  ring
theorem gQ (q : ℕ) [NeZero q] (a : ℤ) (ρ θ β : ℝ) (hρ : 0 < ρ) :
    gaussianTheta ρ θ ((((a : ℝ)/q+β : ℝ)) : UnitAddCircle) =
      ∑ r : Fin q,ZMod.stdAddChar ((a*(r.val : ℤ)^2 : ℤ) : Zm q) *
        (∑' m : ℤ,archMode (complexWidth ρ β) θ ((r.val : ℤ)+(q : ℤ)*m)):=by
  let α : UnitAddCircle:=(((a : ℝ)/q+β : ℝ) : UnitAddCircle)
  let f (k : ℤ):=gaussianAmplitude ρ θ k*fourier (k^2) α
  have hf : Summable f:=Summable.of_norm (by simpa only [f,bK] using aL ρ hρ)
  rw [gaussianTheta,iQ q f hf]
  apply sum_congr rfl
  intro r _
  rw [← tsum_mul_left]
  apply tsum_congr
  intro m
  dsimp only [f,α]
  rw [nu]
  push_cast
  simp
end OMA.DaviesTheta
end
section
namespace OMA.DaviesTheta
open Complex
theorem nJ (P t q r θ k : ℂ) (hq : q ≠ 0) (ht : t ≠ 0) :
    (-P*t*r^2 + 2*P*I*θ*r) + (-P/(q^2*t)*(k+I*(I*q*θ-q*r*t))^2) =
      2*P*I*k*r/q + -P/t*(k/q-θ)^2:=by
  have oH : k+I*(I*q*θ-q*r*t) = k-q*θ-I*q*r*t:=by
    rw [mul_sub]
    simp only [← mul_assoc,I_mul_I]
    ring
  rw [oH]
  field_simp
  ring_nf
  simp [I_sq] <;> ring
theorem mb (q : ℕ) (hq : 0 < q) (r : ℤ) (θ : ℝ) (t : ℂ) (ht : 0 < t.re) :
    (∑' m : ℤ,exp (-(Real.pi : ℂ)*t*((r : ℂ)+(q : ℂ)*(m : ℂ))^2
      + 2*(Real.pi : ℂ)*I*(θ : ℂ)*((r : ℂ)+(q : ℂ)*(m : ℂ)))) =
      1/((q : ℂ)^2*t)^(1/2 : ℂ) * ∑' k : ℤ,
        exp (2*(Real.pi : ℂ)*I*(k : ℂ)*(r : ℂ)/(q : ℂ)) *
        exp (-(Real.pi : ℂ)/t*((k : ℂ)/(q : ℂ)-(θ : ℂ))^2):=by
  let A:=(q : ℂ)^2*t
  let B:=I*(q : ℂ)*(θ : ℂ)-(q : ℂ)*(r : ℂ)*t
  let c:=-(Real.pi : ℂ)*t*(r : ℂ)^2+2*(Real.pi : ℂ)*I*(θ : ℂ)*(r : ℂ)
  have hq' : (q : ℂ) ≠ 0:=by exact_mod_cast hq.ne'
  have ht' : t ≠ 0:=by rintro rfl; simpa using ht
  have hA : 0 < A.re:=by
    have ar : A.re = (q : ℝ)^2*t.re:=by simp [A,pow_two,mul_re,mul_im]
    rw [ar]
    positivity
  let F (m : ℤ):=exp (-(Real.pi : ℂ)*A*m^2+2*(Real.pi : ℂ)*B*m)
  let G (k : ℤ):=exp (-(Real.pi : ℂ)/A*(k+I*B)^2)
  have ps : (∑' m,F m) = 1/A^(1/2 : ℂ)*(∑' k,G k):=Complex.tsum_exp_neg_quadratic hA B
  calc
    _ = exp c*(∑' m,F m):=by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro m
      dsimp only [F]
      rw [← Complex.exp_add]
      congr 1
      dsimp [c,A,B]
      ring
    _ = (1/A^(1/2 : ℂ))*(exp c*(∑' k,G k)):=by rw [ps]; ring
    _ = _:=by
      congr 1
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      dsimp only [G]
      simp only [← Complex.exp_add]
      exact congrArg Complex.exp (nJ _ _ _ _ _ _ hq' ht')
end OMA.DaviesTheta
end
section
namespace OMA.DaviesTheta
open Finset
noncomputable def dualWeight (q : ℕ) (t : ℂ) (θ : ℝ) (k : ℤ) : ℂ:=
  Complex.exp (-(Real.pi : ℂ)/t*((k : ℂ)/(q : ℂ)-(θ : ℂ))^2)
noncomputable def gaussianPrefactor (q : ℕ) (t : ℂ) : ℂ:=1/((q : ℂ)^2*t)^(1/2 : ℂ)
theorem dQ (q : ℕ) [NeZero q] (a : ℤ) (ρ θ β : ℝ) (hρ : 0 < ρ) :
    gaussianTheta ρ θ ((((a : ℝ)/q+β : ℝ)) : UnitAddCircle) =
      gaussianPrefactor q (complexWidth ρ β) * ∑ r : Fin q,∑' k : ℤ,
        ZMod.stdAddChar ((a*(r.val : ℤ)^2 + k*r.val : ℤ) : Zm q) * dualWeight q (complexWidth ρ β) θ k:=by
  let t:=complexWidth ρ β
  have hq : 0 < q:=Nat.pos_of_ne_zero (NeZero.ne q)
  have ht : 0 < t.re:=bi hρ β
  rw [gQ q a ρ θ β hρ,mul_sum]
  apply sum_congr rfl
  intro r _
  have single:=mb q hq (r.val : ℤ) θ t ht
  have qB (k : ℤ) : ZMod.stdAddChar ((k*(r.val : ℤ) : ℤ) : Zm q) =
      Complex.exp (2*(Real.pi : ℂ)*Complex.I*(k : ℂ)*(r.val : ℂ)/(q : ℂ)):=by
    rw [ZMod.stdAddChar_coe]
    push_cast
    ring_nf
  have sO : (∑' m : ℤ,archMode t θ ((r.val : ℤ)+(q : ℤ)*m)) =
      gaussianPrefactor q t * ∑' k : ℤ,ZMod.stdAddChar ((k*(r.val : ℤ) : ℤ) : Zm q) * dualWeight q t θ k:=by
    simp_rw [qB]
    simpa only [archMode,gaussianPrefactor,dualWeight,
      Int.cast_add,Int.cast_mul,Int.cast_natCast,mul_assoc] using single
  change _*(∑' m : ℤ,archMode t θ _) = gaussianPrefactor q t*_
  rw [sO,mul_left_comm]
  congr 1
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [Int.cast_add,AddChar.map_add_eq_mul,mul_assoc]
end OMA.DaviesTheta
end
section
namespace OMA.DaviesTheta
open Complex
theorem ip (q : ℕ) (t : ℂ) (θ : ℝ) (k : ℤ) :
    ‖dualWeight q t θ k‖ = Real.exp (-(Real.pi*t⁻¹.re)*((k : ℝ)/(q : ℝ)-θ)^2):=by
  rw [dualWeight,Complex.norm_exp]
  congr 1
  have eq : ((k : ℂ)/(q : ℂ)-(θ : ℂ))^2 = ((((k : ℝ)/(q : ℝ)-θ)^2 : ℝ) : ℂ):=by push_cast; rfl
  have rS (w : ℂ) (x : ℝ) : (w*(x : ℂ)).re = w.re*x:=by
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [eq,rS,div_eq_mul_inv,Complex.mul_re]
  simp only [Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,zero_mul,sub_zero]
  ring
theorem ba (q : ℕ) [NeZero q] (t : ℂ) (ht : 0 < t.re) (θ : ℝ) :
    Summable (fun k : ℤ=>‖dualWeight q t θ k‖):=by
  let δ:=Real.pi*t⁻¹.re
  have ht0 : t ≠ 0:=by intro h; simp [h] at ht
  have hδ : 0 < δ:=mul_pos Real.pi_pos (by rw [Complex.inv_re]; exact div_pos ht (Complex.normSq_pos.mpr ht0))
  have hq : (0 : ℝ) < q:=by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  let oL:=δ/(2*(q : ℝ)^2)
  have hRate : 0 < oL:=by dsimp [oL]; positivity
  have fd (k : ℤ) : ‖dualWeight q t θ k‖ ≤ Real.exp (δ*θ^2)*gaussianWeight oL k:=by
    rw [ip,gaussianWeight,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    change -δ*((k : ℝ)/q-θ)^2 ≤ δ*θ^2 + -oL*(k : ℝ)^2
    have norm : oL*(k : ℝ)^2 = (δ/2)*((k : ℝ)/q)^2:=by dsimp [oL]; field_simp
    rw [neg_mul oL,norm]
    nlinarith [mul_nonneg hδ.le (sq_nonneg ((k : ℝ)/q-2*θ))]
  exact ((aL oL hRate).mul_left (Real.exp (δ*θ^2))).of_nonneg_of_le
    (fun k=>norm_nonneg _) fd
end OMA.DaviesTheta
end
section
namespace OMA.DaviesTheta
open Finset OMA.DaviesGauss
theorem nG {q : ℕ} [NeZero q] (r : Fin q) :
    ZMod.finEquiv q r = (r.val : Zm q):=by
  cases q with
  | zero=>exact Fin.elim0 r
  | succ n=>
    apply ZMod.val_injective
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt r.isLt]
    rfl
theorem ox (q : ℕ) [NeZero q] (a k : ℤ) :
    (∑ r : Fin q,ZMod.stdAddChar ((a*(r.val : ℤ)^2 + k*r.val : ℤ) : Zm q)) =
      modComplete q a k:=by
  calc
    _ = ∑ r : Fin q,ZMod.stdAddChar ((a : Zm q)*(ZMod.finEquiv q r)^2+(k : Zm q)*(ZMod.finEquiv q r)):=by
      apply sum_congr rfl
      intro r _
      simp [nG]
    _ = _:=Equiv.sum_comp (ZMod.finEquiv q).toEquiv
      (fun x : Zm q=>ZMod.stdAddChar ((a : Zm q)*x^2+(k : Zm q)*x))
theorem jE (q : ℕ) [NeZero q] (a k : Zm q) :
    ‖modComplete q a k‖ ≤ (q : ℝ):=by
  calc
    _ ≤ ∑ r : Zm q,‖ZMod.stdAddChar (a*r^2+k*r)‖:=norm_sum_le _ _
    _ = _:=by simp [ZMod.stdAddChar_apply,Circle.norm_coe,ZMod.card]
theorem dS (q : ℕ) [NeZero q] (a : ℤ) (ρ θ β : ℝ) (hρ : 0 < ρ) :
    gaussianTheta ρ θ ((((a : ℝ)/q+β : ℝ)) : UnitAddCircle) =
      gaussianPrefactor q (complexWidth ρ β) * ∑' k : ℤ,
        modComplete q (a : Zm q) (k : Zm q) * dualWeight q (complexWidth ρ β) θ k:=by
  let t:=complexWidth ρ β
  let χ (r : Fin q) (k : ℤ):=ZMod.stdAddChar ((a*(r.val : ℤ)^2+k*r.val : ℤ) : Zm q)
  have hdual:=ba q t (bi hρ β) θ
  have pE (r : Fin q) : Summable (fun k : ℤ=>χ r k * dualWeight q t θ k):=by
    apply Summable.of_norm
    simpa only [χ,norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,one_mul] using hdual
  rw [dQ q a ρ θ β hρ]
  congr 1
  change (∑ r : Fin q,∑' k : ℤ,χ r k*dualWeight q t θ k) = _
  rw [← Summable.tsum_finsetSum (s:=univ) (fun r _=>pE r)]
  apply tsum_congr
  intro k
  rw [← sum_mul]
  exact congrArg (· * dualWeight q t θ k) (ox q a k)
end OMA.DaviesTheta
end
section
namespace OMA.DaviesTheta
open Finset OMA.DaviesGauss
theorem cK (q : ℕ) [NeZero q] (a : ℤ) (ρ β : ℝ) (hρ : 0 < ρ)
    (θ : Fin 4->ℝ) :
    (∏ i,gaussianTheta ρ (θ i) ((((a : ℝ)/q+β : ℝ)) : UnitAddCircle)) =
      gaussianPrefactor q (complexWidth ρ β)^4 * ∑' k : Fin 4->ℤ,
        (∏ i,modComplete q (a : Zm q) (k i : Zm q))*(∏ i,dualWeight q (complexWidth ρ β) (θ i) (k i)):=by
  let t:=complexWidth ρ β
  let f (i : Fin 4) (k : ℤ):=modComplete q a k*dualWeight q t (θ i) k
  have row (i : Fin 4) : Summable (fun k=>‖f i k‖):=by
    apply ((ba q t (bi hρ β) (θ i)).mul_left (q : ℝ)).of_nonneg_of_le
      (fun k=>norm_nonneg _)
    intro k
    change ‖modComplete q a k*dualWeight q t (θ i) k‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (jE q _ _) (norm_nonneg _)
  simp_rw [dS q a ρ _ β hρ]
  rw [prod_mul_distrib]
  simp only [prod_const,card_univ,Fintype.card_fin]
  congr 1
  change (∏ i,∑' k : ℤ,f i k) = _
  rw [iU f row]
  apply tsum_congr
  intro k
  exact prod_mul_distrib
end OMA.DaviesTheta
end
section
namespace OMA.DaviesTheta
open Finset OMA.DaviesGauss
noncomputable def unitNumeratorTheta (q : ℕ) [NeZero q] (a : (Zm q)ˣ) (ρ β : ℝ)
    (θ : Fin 4->ℝ) : ℂ:=
  ∏ i,gaussianTheta ρ (θ i) ((((a : Zm q).val : ℝ)/q+β : ℝ) : UnitAddCircle)
theorem ci (w : Fin 4->ℤ->ℂ) (hw : ∀ i,Summable (fun k=>‖w i k‖)) :
    Summable (fun k : Fin 4->ℤ=>‖∏ i,w i (k i)‖):=by
  let qM (k : Fin 4->ℤ):=(((k 0,k 1),k 2),k 3)
  have inj : Function.Injective qM:=by
    intro x y h
    funext i
    fin_cases i
    · exact congrArg (fun z : ((ℤ × ℤ) × ℤ) × ℤ=>z.1.1.1) h
    · exact congrArg (fun z : ((ℤ × ℤ) × ℤ) × ℤ=>z.1.1.2) h
    · exact congrArg (fun z : ((ℤ × ℤ) × ℤ) × ℤ=>z.1.2) h
    · exact congrArg (fun z : ((ℤ × ℤ) × ℤ) × ℤ=>z.2) h
  have hp:=(((hw 0).mul_norm (hw 1)).mul_norm (hw 2)).mul_norm (hw 3)
  exact (hp.comp_injective inj).congr (fun k=>congrArg norm (Fin.prod_univ_four (fun i=>w i (k i))).symm)
theorem eT (q : ℕ) [NeZero q] (A : (Fin 4->Zm q)->ℂ)
    (t : ℂ) (ht : 0 < t.re) (θ : Fin 4->ℝ) :
    Summable (fun k : Fin 4->ℤ=>‖A (fun i=>(k i : Zm q)) *
      (∏ i,dualWeight q t (θ i) (k i))‖):=by
  let B:=∑ s : Fin 4->Zm q,‖A s‖
  have bounded (s : Fin 4->Zm q) : ‖A s‖ ≤ B:=
    single_le_sum (fun z _=>norm_nonneg (A z)) (mem_univ s)
  have h:=ci _ (fun i=>ba q t ht (θ i))
  apply (h.mul_left B).of_nonneg_of_le (fun k=>norm_nonneg _)
  intro k
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (bounded _) (norm_nonneg _)
theorem bA (q : ℕ) [NeZero q] (S : Fs (Zm q)ˣ)
    (W : (Zm q)ˣ->ℂ) (ρ β : ℝ) (hρ : 0 < ρ) (θ : Fin 4->ℝ) :
    (∑ a ∈ S,W a*unitNumeratorTheta q a ρ β θ) =
      gaussianPrefactor q (complexWidth ρ β)^4 * ∑' k : Fin 4->ℤ,
        (∑ a ∈ S,W a*∏ i,modComplete q a (k i : Zm q)) *
          (∏ i,dualWeight q (complexWidth ρ β) (θ i) (k i)):=by
  let t:=complexWidth ρ β
  let C (a : (Zm q)ˣ) (k : Fin 4->ℤ):=∏ i,modComplete q a (k i : Zm q)
  let D (k : Fin 4->ℤ):=∏ i,dualWeight q t (θ i) (k i)
  let P:=gaussianPrefactor q t^4
  have row (a : (Zm q)ˣ) : unitNumeratorTheta q a ρ β θ = P*(∑' k,C a k*D k):=by
    simpa only [unitNumeratorTheta,P,C,D,t,Int.cast_natCast,ZMod.natCast_zmod_val] using
      cK q (((a : Zm q).val : ℕ) : ℤ) ρ β hρ θ
  have summ (a : (Zm q)ˣ) : Summable (fun k=>W a*(C a k*D k)):=by
    exact ((eT q (fun y=>∏ i,modComplete q a (y i))
      t (bi hρ β) θ).of_norm).mul_left (W a)
  change _ = P*(∑' k,(∑ a ∈ S,W a*C a k)*D k)
  calc
    _ = ∑ a ∈ S,P*(∑' k,W a*(C a k*D k)):=by
      apply sum_congr rfl
      intro a _
      rw [row,tsum_mul_left]
      ring
    _ = P*(∑' k,∑ a ∈ S,W a*(C a k*D k)):=by
      rw [← mul_sum,Summable.tsum_finsetSum (fun a _=>summ a)]
    _ = _:=by
      congr 1
      apply tsum_congr
      intro k
      rw [sum_mul]
      apply sum_congr rfl
      intro a _
      ring
theorem dJ (q : ℕ) [NeZero q] (v n : Zm q) (ρ β : ℝ)
    (hρ : 0 < ρ) (θ : Fin 4->ℝ) :
    (∑ a : (Zm q)ˣ,ZMod.stdAddChar (v*(↑(a⁻¹) : Zm q))*
      (ZMod.stdAddChar (-(a : Zm q)*n)*unitNumeratorTheta q a ρ β θ)) =
      gaussianPrefactor q (complexWidth ρ β)^4 * ∑' k : Fin 4->ℤ,
        twistedMultiplier q v n (fun i=>(k i : Zm q)) *
          (∏ i,dualWeight q (complexWidth ρ β) (θ i) (k i)):=by
  simpa only [twistedMultiplier,mul_assoc] using bA q univ
    (fun a=>ZMod.stdAddChar (v*(↑(a⁻¹) : Zm q))*ZMod.stdAddChar (-(a : Zm q)*n)) ρ β hρ θ
theorem unit_numerator_poisson (q : ℕ) [NeZero q] (n : Zm q) (ρ β : ℝ)
    (hρ : 0 < ρ) (θ : Fin 4->ℝ) :
    (∑ a : (Zm q)ˣ,ZMod.stdAddChar (-(a : Zm q)*n)*unitNumeratorTheta q a ρ β θ) =
      gaussianPrefactor q (complexWidth ρ β)^4 * ∑' k : Fin 4->ℤ,
        modMultiplier q n (fun i=>(k i : Zm q)) *
          (∏ i,dualWeight q (complexWidth ρ β) (θ i) (k i)):=by
  simpa only [zero_mul,AddChar.map_zero_eq_one,one_mul,twistedMultiplier_zero] using
    dJ q 0 n ρ β hρ θ
end OMA.DaviesTheta
end
section
namespace OMA.DaviesTheta
open Finset OMA.DaviesGauss OMA.DaviesCompletion
theorem gS (q : ℕ) [NeZero q] (a : (Zm q)ˣ) (N : ℤ) (β : ℝ) :
    fourier (-N) ((((a : Zm q).val : ℝ)/q+β : ℝ) : UnitAddCircle) =
      fourier (-N) ((β : ℝ) : UnitAddCircle) * ZMod.stdAddChar (-(a : Zm q)*(N : Zm q)):=by
  have rep : ((-((a : Zm q).val : ℤ)*N : ℤ) : Zm q) = -(a : Zm q)*(N : Zm q):=by simp
  rw [← rep,ZMod.stdAddChar_coe,fourier_coe_apply,fourier_coe_apply,← Complex.exp_add]
  congr 1
  push_cast
  ring
theorem dw (q : ℕ) [NeZero q] (start : Zm q) (L : ℕ)
    (n : Zm q) (ρ β : ℝ) (hρ : 0 < ρ) (θ : Fin 4->ℝ) :
    (∑ a : (Zm q)ˣ,intervalWeight start L ((a⁻¹ : (Zm q)ˣ) : Zm q)*
      (ZMod.stdAddChar (-(a : Zm q)*n)*unitNumeratorTheta q a ρ β θ)) =
      gaussianPrefactor q (complexWidth ρ β)^4 * ∑' k : Fin 4->ℤ,
        intervalMultiplier q start L n (fun i=>(k i : Zm q)) *
          (∏ i,dualWeight q (complexWidth ρ β) (θ i) (k i)):=by
  simpa only [intervalMultiplier,mul_assoc] using bA q univ
    (fun a=>intervalWeight start L ((a⁻¹ : (Zm q)ˣ) : Zm q)*
      ZMod.stdAddChar (-(a : Zm q)*n)) ρ β hρ θ
theorem aZ (q : ℕ) [NeZero q] (start : Zm q) (L : ℕ)
    (N : ℤ) (ρ β : ℝ) (hρ : 0 < ρ) (θ : Fin 4->ℝ) :
    (∑ a : (Zm q)ˣ,intervalWeight start L ((a⁻¹ : (Zm q)ˣ) : Zm q)*
      (fourier (-N) ((((a : Zm q).val : ℝ)/q+β : ℝ) : UnitAddCircle)*unitNumeratorTheta q a ρ β θ)) =
      fourier (-N) ((β : ℝ) : UnitAddCircle) * (gaussianPrefactor q (complexWidth ρ β)^4 *
        ∑' k : Fin 4->ℤ,intervalMultiplier q start L (N : Zm q) (fun i=>(k i : Zm q)) *
          (∏ i,dualWeight q (complexWidth ρ β) (θ i) (k i))):=by
  rw [← dw q start L (N : Zm q) ρ β hρ θ,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [gS]
  ring
theorem filtered_fourier_unit_numerator_poisson (q : ℕ) [NeZero q] (start : Zm q)
    (L : ℕ) (hL : L ≤ q) (N : ℤ) (ρ β : ℝ) (hρ : 0 < ρ) (θ : Fin 4->ℝ) :
    (∑ a ∈ univ.filter (fun a : (Zm q)ˣ=>(((a⁻¹ : (Zm q)ˣ) : Zm q)-start).val < L),
      fourier (-N) ((((a : Zm q).val : ℝ)/q+β : ℝ) : UnitAddCircle)*unitNumeratorTheta q a ρ β θ) =
      fourier (-N) ((β : ℝ) : UnitAddCircle) * (gaussianPrefactor q (complexWidth ρ β)^4 *
        ∑' k : Fin 4->ℤ,intervalMultiplier q start L (N : Zm q) (fun i=>(k i : Zm q)) *
          (∏ i,dualWeight q (complexWidth ρ β) (θ i) (k i))):=by
  rw [← aZ q start L N ρ β hρ θ]
  simp only [intervalWeight_eq_ite start L hL,sum_filter,ite_mul,one_mul,zero_mul]
end OMA.DaviesTheta
end
section
open MeasureTheory Filter
open scoped Topology
namespace OMA.DaviesBeta
noncomputable def betaEnvelope (a b c R u : ℝ) : ℝ:=
  (a + b*u^2)⁻¹ * Real.exp ((-c/(a+b*u^2))*R^2)
theorem cF {a b : ℝ} (ha : 0<a) (hb : 0<b) (c R u : ℝ) :
    0 ≤ betaEnvelope a b c R u:=by unfold betaEnvelope; positivity
theorem cU {a b : ℝ} (ha : 0<a) (hb : 0<b) (c R : ℝ) :
    Continuous (betaEnvelope a b c R):=by
  unfold betaEnvelope
  have h : ∀ u : ℝ,a+b*u^2≠0:=fun u=>(by positivity : 0<a+b*u^2).ne'
  fun_prop (disch:=assumption)
theorem cS {a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0≤c) (R u : ℝ) :
    ‖betaEnvelope a b c R u‖ ≤ (min a b)⁻¹ *(1+u^2)⁻¹:=by
  have hm:=lt_min ha hb
  have den : (min a b)*(1+u^2) ≤ a+b*u^2:=by
    nlinarith [min_le_left a b,mul_le_mul_of_nonneg_right (min_le_right a b) (sq_nonneg u)]
  rw [Real.norm_of_nonneg (cF ha hb _ _ _)]
  calc
    betaEnvelope a b c R u ≤ (a+b*u^2)⁻¹ * 1:=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (sq_nonneg _))
    _ = (a+b*u^2)⁻¹:=mul_one _
    _ ≤ ((min a b)*(1+u^2))⁻¹:=inv_anti₀ (by positivity) den
    _ = _:=by rw [mul_inv_rev,mul_comm]
theorem bg {a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0≤c) (R : ℝ) :
    Integrable (betaEnvelope a b c R):=
  (integrable_inv_one_add_sq.const_mul ((min a b)⁻¹)).mono'
    (cU ha hb c R).aestronglyMeasurable
    (ae_of_all _ (cS ha hb hc R))
theorem fX {a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0≤c) (R : ℝ) :
    (∫ u : ℝ,betaEnvelope a b c R u) ≤ (min a b)⁻¹ * Real.pi:=by
  calc
    _ ≤ ∫ u : ℝ,(min a b)⁻¹ * (1+u^2)⁻¹:=by
      apply integral_mono (bg ha hb hc R)
        (integrable_inv_one_add_sq.const_mul _)
      intro u
      simpa only [Real.norm_of_nonneg (cF ha hb c R u)] using
        cS ha hb hc R u
    _ = _:=by rw [integral_const_mul,integral_univ_inv_one_add_sq]
theorem ek {a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    Tendsto (fun R : ℝ=>∫ u : ℝ,betaEnvelope a b c R u) atTop (𝓝 0):=by
  have ts (u : ℝ) : Tendsto (fun R=>betaEnvelope a b c R u) atTop (𝓝 0):=by
    have hor : -c/(a+b*u^2) < 0:=div_neg_of_neg_of_pos (neg_neg_of_pos hc) (by positivity)
    have h:=Real.tendsto_exp_atBot.comp
      ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).const_mul_atTop_of_neg hor)
    simpa only [betaEnvelope,Function.comp_apply,mul_zero] using h.const_mul ((a+b*u^2)⁻¹)
  simpa only [integral_zero] using
    (tendsto_integral_filter_of_dominated_convergence (μ:=volume)
      (F:=fun R : ℝ=>betaEnvelope a b c R) (f:=fun _ : ℝ=>(0:ℝ))
      (fun u=>(min a b)⁻¹*(1+u^2)⁻¹)
      (Eventually.of_forall fun R=>(cU ha hb c R).aestronglyMeasurable)
      (Eventually.of_forall fun R=>ae_of_all _ (cS ha hb hc.le R))
      (integrable_inv_one_add_sq.const_mul _) (ae_of_all _ ts))
end OMA.DaviesBeta
end
section
namespace OMA.DaviesTheta
open Complex
noncomputable def complexGaussianTime (ρ β : ℝ) : ℂ:=((ρ/Real.pi : ℝ) : ℂ)-2*(β : ℂ)*I
noncomputable def dualGaussianParameter (ρ β q : ℝ) : ℝ:=
  Real.pi*((complexGaussianTime ρ β)⁻¹).re/q^2
theorem dual_gaussian_parameter_eq (ρ β q : ℝ) (hρ : 0 < ρ) (hq : 0 < q) :
    dualGaussianParameter ρ β q =
      ρ/(q^2*((ρ/Real.pi)^2+4*β^2)):=by
  let t : ℂ:=((ρ/Real.pi : ℝ) : ℂ)-2*(β : ℂ)*I
  have tr : t.re = ρ/Real.pi:=by simp [t,mul_re,mul_im]
  have ti : t.im = -2*β:=by simp [t,mul_re,mul_im]
  have ns : normSq t = (ρ/Real.pi)^2+4*β^2:=by rw [normSq_apply,tr,ti]; ring
  change Real.pi*(t⁻¹).re/q^2 = _
  rw [inv_re,tr,ns]
  have hp:=Real.pi_pos.ne'
  field_simp
theorem eg {ρ β q : ℝ} (hρ : 0 < ρ) (hq : 0 < q)
    (hsize : q^2*ρ ≤ 1) (harc : q^2*β^2 ≤ ρ) :
    1/5 ≤ dualGaussianParameter ρ β q:=by
  rw [dual_gaussian_parameter_eq ρ β q hρ hq]
  have hπ : 1 ≤ Real.pi:=by linarith [Real.pi_gt_three]
  have hb : ρ/Real.pi ≤ ρ:=div_le_self hρ.le hπ
  have hs:=(sq_le_sq₀ (div_pos hρ Real.pi_pos).le hρ.le).mpr hb
  have tv : 0 < q^2*((ρ/Real.pi)^2+4*β^2):=by positivity
  apply (le_div_iff₀ tv).mpr
  nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg q),mul_le_mul_of_nonneg_right hsize hρ.le]
theorem bL {N q β : ℝ} (hN : 0 < N) (hq : 0 < q)
    (hsize : q^2 ≤ N) (harc : |β| ≤ 1/(q*Real.sqrt N)) :
    1/5 ≤ dualGaussianParameter (1/N) β q:=by
  apply eg (one_div_pos.mpr hN) hq
  · rw [mul_one_div]
    exact (div_le_one hN).mpr hsize
  · have hi:=(le_div_iff₀ (mul_pos hq (Real.sqrt_pos.mpr hN))).mp harc
    have hs:=(sq_le_sq₀ (by positivity) (by norm_num : (0 : ℝ) ≤ 1)).mpr hi
    rw [mul_pow,mul_pow,sq_abs,Real.sq_sqrt hN.le,one_pow] at hs
    exact (le_div_iff₀ hN).mpr (by linarith only [hs,show q^2*β^2*N = β^2*(q^2*N) by ring])
end OMA.DaviesTheta
end
section
open MeasureTheory Filter
open scoped Topology
namespace OMA.DaviesBeta
noncomputable def arcPacket (p d β : ℝ) : ℝ:=
  let ρ:=1/p^2
  let D:=(ρ/Real.pi)^2+4*β^2
  D⁻¹ * Real.exp (-(ρ/2)*d^2/D)
noncomputable def arcMass (R : ℝ) : ℝ:=
  ∫ u : ℝ,betaEnvelope (Real.pi⁻¹^2) 4 (1/2) R u
theorem fY {p q : ℝ} (hp : 0<p) (hq : 0<q) (d β : ℝ) :
    ((((1/p^2)/Real.pi)^2+4*β^2)⁻¹) *
      Real.exp (-(OMA.DaviesTheta.dualGaussianParameter (1/p^2) β q/2)*(q*d)^2) =
      arcPacket p d β:=by
  rw [OMA.DaviesTheta.dual_gaussian_parameter_eq _ _ _ (by positivity) hq]
  unfold arcPacket
  congr 2
  field_simp
theorem fF {p : ℝ} (hp : 0<p) (d β : ℝ) :
    arcPacket p d β = p^4 * betaEnvelope (Real.pi⁻¹^2) 4 (1/2) (p*d) (p^2*β):=by
  have hπ:=Real.pi_pos.ne'
  have hp0:=hp.ne'
  have den : ((1/p^2)/Real.pi)^2+4*β^2 =
      ((Real.pi⁻¹)^2+4*(p^2*β)^2)/p^4:=by field_simp
  unfold arcPacket betaEnvelope
  dsimp only
  rw [den]
  have tG : -(1/p^2/2)*d^2 / (((Real.pi⁻¹)^2+4*(p^2*β)^2)/p^4) =
      (-(1/2)/((Real.pi⁻¹)^2+4*(p^2*β)^2))*(p*d)^2:=by
    field_simp
  rw [tG,inv_div]
  ring
theorem bw {p : ℝ} (hp : 0<p) (d : ℝ) : Integrable (arcPacket p d):=by
  simp_rw [funext (fF hp d)]
  exact ((bg (by positivity : 0<Real.pi⁻¹^2) (by norm_num : (0:ℝ)<4)
    (by norm_num : (0:ℝ)≤1/2) (p*d)).comp_mul_left' (pow_ne_zero 2 hp.ne')).const_mul _
theorem mA {p : ℝ} (hp : 0<p) (d : ℝ) :
    (∫ β : ℝ,arcPacket p d β)/p^2 = arcMass (p*d):=by
  simp_rw [fF hp]
  rw [integral_const_mul,Measure.integral_comp_mul_left,abs_of_pos (by positivity),
    smul_eq_mul,arcMass]
  field_simp
theorem gy {p : ℝ} (hp : 0<p) (d : ℝ) (s : Set ℝ) :
    (∫ β in s,arcPacket p d β)/p^2 ≤ arcMass (p*d):=by
  rw [← mA hp d]
  apply div_le_div_of_nonneg_right _ (sq_nonneg p)
  apply setIntegral_le_integral (bw hp d)
  exact ae_of_all _ fun β=>by unfold arcPacket; positivity
theorem arcMass_le (R : ℝ) : arcMass R ≤ (min (Real.pi⁻¹^2) 4)⁻¹*Real.pi:=
  fX (by positivity) (by norm_num) (by norm_num) R
theorem mB : Tendsto arcMass atTop (𝓝 0):=
  ek (by positivity) (by norm_num) (by norm_num)
end OMA.DaviesBeta
end
section
open MeasureTheory
namespace OMA.DaviesBeta
open OMA.DaviesTheta
noncomputable def poissonMass (p : ℝ) (q : ℕ) (θ : Fin 4->ℝ) (β : ℝ) : ℝ:=
  (‖complexWidth (1/p^2) β‖^2)⁻¹ *
  ∑' k : Fin 4->ℤ,‖∏ i,dualWeight q (complexWidth (1/p^2) β) (θ i) (k i)‖
theorem eY (p : ℝ) (q : ℕ) (θ : Fin 4->ℝ) (β : ℝ) :
    0 ≤ poissonMass p q θ β:=by
  unfold poissonMass
  exact mul_nonneg (by positivity) (tsum_nonneg fun _=>norm_nonneg _)
theorem gI (p : ℝ) (q : ℕ) (θ : Fin 4->ℝ) :
    Measurable (poissonMass p q θ):=by
  unfold poissonMass dualWeight complexWidth
  fun_prop
end OMA.DaviesBeta
end
section
namespace OMA.DaviesTheta
theorem gR (q : ℕ) (t : ℂ) :
    gaussianPrefactor q t ^ 4 = (((q : ℂ)^2*t)^2)⁻¹:=by
  let z:=(q : ℂ)^2*t
  have half : (z^(1/2 : ℂ))^2=z:=by
    rw [one_div]
    exact Complex.cpow_nat_inv_pow z (by decide : (2 : ℕ) ≠ 0)
  change (1 / z^(1/2 : ℂ))^4 = _
  rw [one_div,inv_pow,show (4 : ℕ) = 2*2 by decide,pow_mul,half]
theorem ce (q : ℕ) (t : ℂ) :
    ‖gaussianPrefactor q t ^ 4‖ = ((q : ℝ)^4*‖t‖^2)⁻¹:=by
  rw [gR,norm_inv,norm_pow,norm_mul,norm_pow,Complex.norm_natCast,mul_pow,←pow_mul]
end OMA.DaviesTheta
end
section
namespace OMA.DaviesTheta
open Finset OMA.DaviesMagyar
noncomputable def squareDistance (w : Fin 4->ℝ) (k : Fin 4->ℤ) : ℝ:=
  ∑ i,((k i : ℝ)-w i)^2
theorem kX (a : ℝ) (ha : 0 < a) :
    Summable (fun k : Fin 4->ℤ=>Real.exp (-a*∑ i,(k i : ℝ)^2)):=by
  apply (bx a ha).congr
  intro k
  change (∏ i,Real.exp (-a*(k i : ℝ)^2)) = _
  rw [Finset.mul_sum,Real.exp_sum]
theorem dy (a : ℝ) (ha : 0 < a) :
    ∃ C > (0 : ℝ),∀ w : Fin 4->ℝ,
      Summable (fun k : Fin 4->ℤ=>Real.exp (-a*∑ i,((k i : ℝ)-w i)^2)) /\
      (∑' k : Fin 4->ℤ,Real.exp (-a*∑ i,((k i : ℝ)-w i)^2)) ≤ C:=by
  let g (k : Fin 4->ℤ):=Real.exp (-(a/2)*∑ i,(k i : ℝ)^2)
  have hg : Summable g:=kX (a/2) (by positivity)
  have ec : 0 ≤ ∑' k,g k:=tsum_nonneg fun k=>(Real.exp_pos _).le
  refine ⟨Real.exp (4*a)*(∑' k,g k)+1,by positivity,fun w=>?_⟩
  let R (i : Fin 4):=round (w i)
  let E : (Fin 4->ℤ) ≃ (Fin 4->ℤ):=
    { toFun:=fun k=>k-R
      invFun:=fun k=>k+R
      left_inv:=by intro k; simp
      right_inv:=by intro k; simp }
  let F (k : Fin 4->ℤ):=Real.exp (-a*squareDistance w k)
  have bnd (k : Fin 4->ℤ) : F k ≤ Real.exp (4*a)*g (E k):=by
    have one (i : Fin 4) : ((E k i : ℤ) : ℝ)^2/2 ≤ ((k i : ℝ)-w i)^2+1:=by
      change (((k i-R i : ℤ) : ℝ)^2)/2 ≤ _
      rw [Int.cast_sub]
      have hsq : (w i - (R i : ℝ))^2 ≤ 1:=by
        have b : |w i - (R i : ℝ)| ≤ 1:=(abs_sub_round (w i)).trans (by norm_num)
        simpa using sq_le_sq' (abs_le.mp b).1 (abs_le.mp b).2
      nlinarith [sq_nonneg ((k i : ℝ)-2*w i+R i)]
    have s:=Finset.sum_le_sum (s:=univ) (fun i _=>one i)
    rw [← Finset.sum_div,sum_add_distrib] at s
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_one] at s
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp [F,g,squareDistance]
    nlinarith [mul_le_mul_of_nonneg_left s ha.le]
  have nU : Summable fun k=>Real.exp (4*a)*g (E k):=(hg.comp_injective E.injective).mul_left _
  have oR : Summable F:=Summable.of_nonneg_of_le (fun k=>(Real.exp_pos _).le) bnd nU
  refine ⟨oR,?_⟩
  calc
    _ ≤ ∑' k,Real.exp (4*a)*g (E k):=oR.tsum_le_tsum bnd nU
    _ = Real.exp (4*a)*(∑' k,g k):=by rw [tsum_mul_left,E.tsum_eq]
    _ ≤ _:=by linarith
theorem pN (q : ℕ) (hq : 0 < q) (θ : Fin 4->ℝ) (k : Fin 4->ℤ) :
    ((q : ℝ)*gridDistance q θ)^2 ≤ squareDistance (fun i=>q*θ i) k:=by
  let U (z : Fin 4->ℤ):=∑ i,(θ i-(z i : ℝ)/q)^2
  have hn : 0 ≤ U k:=sum_nonneg fun i _=>sq_nonneg _
  have lo : gridDistance q θ ≤ Real.sqrt (U k):=
    csInf_le ⟨0,Set.forall_mem_range.mpr (fun z=>Real.sqrt_nonneg _)⟩ (Set.mem_range_self k)
  have sq:=(sq_le_sq₀ (bF _ _) (Real.sqrt_nonneg _)).mpr lo
  rw [Real.sq_sqrt hn] at sq
  have qn : (q : ℝ) ≠ 0:=by exact_mod_cast hq.ne'
  calc
    _ = (q : ℝ)^2*(gridDistance q θ)^2:=mul_pow _ _ _
    _ ≤ (q : ℝ)^2*U k:=mul_le_mul_of_nonneg_left sq (sq_nonneg _)
    _ = _:=by
      unfold U squareDistance
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      field_simp
      ring
theorem cq (η₀ : ℝ) (hη₀ : 0 < η₀) :
    ∃ C > (0 : ℝ),∀ (η : ℝ),η₀ ≤ η->∀ (q : ℕ),0 < q->∀ θ : Fin 4->ℝ,
      (∑' k : Fin 4->ℤ,Real.exp (-η * ∑ i,((k i : ℝ)-(q : ℝ)*θ i)^2)) ≤
        C * Real.exp (-(η/2)*((q : ℝ)*gridDistance q θ)^2):=by
  obtain ⟨C,hC,uniform⟩:=dy (η₀/2) (by positivity)
  refine ⟨C,hC,fun η hη q hq θ=>?_⟩
  let w (i : Fin 4):=(q : ℝ)*θ i
  let D:=squareDistance w
  let δ:=(q : ℝ)*gridDistance q θ
  let A:=Real.exp (-(η/2)*δ^2)
  let G (k : Fin 4->ℤ):=Real.exp (-(η₀/2)*D k)
  let F (k : Fin 4->ℤ):=Real.exp (-η*D k)
  obtain ⟨hg,lA⟩:=uniform w
  have fd (k : Fin 4->ℤ) : F k ≤ A*G k:=by
    have h₁ : δ^2 ≤ D k:=pN q hq θ k
    have h₂ : 0 ≤ D k:=sum_nonneg fun i _=>sq_nonneg _
    have hp : 0 ≤ η:=hη₀.le.trans hη
    dsimp only [F,A,G]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left h₁ hp,mul_le_mul_of_nonneg_right hη h₂]
  have hG : Summable G:=hg
  have mg : Summable (fun k=>A*G k):=hG.mul_left _
  have hF : Summable F:=Summable.of_nonneg_of_le (fun k=>(Real.exp_pos _).le) fd mg
  calc
    _ ≤ ∑' k,A*G k:=hF.tsum_le_tsum fd mg
    _ = A*(∑' k,G k):=tsum_mul_left
    _ ≤ A*C:=mul_le_mul_of_nonneg_left lA (Real.exp_pos _).le
    _ = _:=mul_comm _ _
end OMA.DaviesTheta
end
section
namespace OMA.DaviesTheta
open Finset OMA.DaviesMagyar
theorem ej (ρ β : ℝ) : complexWidth ρ β = complexGaussianTime ρ β:=by
  simp [complexWidth,complexGaussianTime]
theorem ef (q : ℕ) [NeZero q] (ρ β : ℝ) (θ : Fin 4->ℝ) (k : Fin 4->ℤ) :
    ‖∏ i,dualWeight q (complexWidth ρ β) (θ i) (k i)‖ =
      Real.exp (-dualGaussianParameter ρ β (q : ℝ)*∑ i,((k i : ℝ)-(q : ℝ)*θ i)^2):=by
  rw [norm_prod]
  simp_rw [ip]
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [ej,dualGaussianParameter]
  have hq : (q : ℝ) ≠ 0:=by exact_mod_cast (NeZero.ne q)
  field_simp
theorem eh (ρ β : ℝ) :
    ‖complexWidth ρ β‖ ^ 2 = (ρ/Real.pi)^2+4*β^2:=by
  rw [Complex.sq_norm,Complex.normSq_apply,ej]
  simp [complexGaussianTime,Complex.mul_re,Complex.mul_im] <;> ring
theorem four_prefactor_norm (q : ℕ) (ρ β : ℝ) :
    ‖gaussianPrefactor q (complexWidth ρ β)^4‖ =
      ((q : ℝ)^4*((ρ/Real.pi)^2+4*β^2))⁻¹:=by
  rw [ce,eh]
theorem localized_weighted_dual_sum :
    ∃ C > (0 : ℝ),∀ (N : ℝ) (q : ℕ) [NeZero q] (β : ℝ) (θ : Fin 4->ℝ)
      (B : ℝ) (M : (Fin 4->ℤ)->ℂ),0 < N->(q : ℝ)^2 ≤ N->
      |β| ≤ 1/((q : ℝ)*Real.sqrt N)->0 ≤ B->(∀ k,‖M k‖ ≤ B)->
      ‖∑' k : Fin 4->ℤ,M k*(∏ i,dualWeight q (complexWidth (1/N) β) (θ i) (k i))‖ ≤
        B*(C*Real.exp (-(dualGaussianParameter (1/N) β q / 2)*((q : ℝ)*gridDistance q θ)^2)):=by
  obtain ⟨C,hC,loc⟩:=cq (1/5) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro N q _ β θ B M hN hqN harc hB hM
  have hq : 0 < q:=NeZero.pos _
  have hη:=bL hN (by exact_mod_cast hq) hqN harc
  let η:=dualGaussianParameter (1/N) β (q : ℝ)
  let G (k : Fin 4->ℤ):=Real.exp (-η*∑ i,((k i : ℝ)-(q : ℝ)*θ i)^2)
  let F (k : Fin 4->ℤ):=M k*(∏ i,dualWeight q (complexWidth (1/N) β) (θ i) (k i))
  have hηpos : 0 < η:=lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/5) hη
  obtain ⟨_,_,sT⟩:=dy η hηpos
  have hg : Summable G:=(sT (fun i=>(q : ℝ)*θ i)).1
  have fd (k : Fin 4->ℤ) : ‖F k‖ ≤ B*G k:=by
    dsimp only [F]
    rw [norm_mul,ef]
    exact mul_le_mul_of_nonneg_right (hM _) (Real.exp_pos _).le
  have pk : Summable (fun k=>‖F k‖):=
    (hg.mul_left B).of_nonneg_of_le (fun k=>norm_nonneg _) fd
  calc
    _ ≤ ∑' k,‖F k‖:=norm_tsum_le_tsum_norm pk
    _ ≤ ∑' k,B*G k:=pk.tsum_le_tsum fd (hg.mul_left B)
    _ = B*(∑' k,G k):=tsum_mul_left
    _ ≤ _:=mul_le_mul_of_nonneg_left (loc η hη q hq θ) hB
end OMA.DaviesTheta
end
section
open MeasureTheory Filter
open scoped Topology
namespace OMA.DaviesBeta
open OMA.DaviesTheta OMA.DaviesMagyar
theorem bV :
    ∃ K > (0:ℝ),∀ (p : ℝ) (q : ℕ) [NeZero q] (θ : Fin 4->ℝ) (β : ℝ),
      0<p->(q:ℝ)≤p->|β|≤1/((q:ℝ)*p)->
      poissonMass p q θ β ≤ K*arcPacket p (gridDistance q θ) β:=by
  obtain ⟨K,hK,loc⟩:=cq (1/5) (by norm_num)
  refine ⟨K,hK,?_⟩
  intro p q inst θ β hp hqp harc
  have hq : (0:ℝ)<q:=by exact_mod_cast NeZero.pos q
  have hη:=bL (N:=p^2) (q:=(q:ℝ)) (β:=β)
    (sq_pos_of_pos hp) hq ((sq_le_sq₀ hq.le hp.le).mpr hqp)
    (by simpa only [Real.sqrt_sq hp.le] using harc)
  have sT:=loc _ hη q (NeZero.pos q) θ
  rw [poissonMass,eh,← fY hp hq]
  simp_rw [ef]
  calc
    _ ≤ ((((1/p^2)/Real.pi)^2+4*β^2)⁻¹) * _:=
      mul_le_mul_of_nonneg_left sT (by positivity)
    _ = _:=by ring
theorem rK {s : Set ℝ} {b : ℝ} (h : ∀ β ∈ s,|β|≤b) :
    ∀ᵐ β ∂(volume.restrict s),|β|≤b:=by
  let A : Set ℝ:={β | |β|≤b}
  have hA : MeasurableSet A:=measurableSet_le (by fun_prop) measurable_const
  exact (ae_restrict_mem hA).filter_mono (ae_mono (Measure.restrict_mono h le_rfl))
theorem poissonMass_integrableOn {p : ℝ} (q : ℕ) [NeZero q] (θ : Fin 4->ℝ)
    (s : Set ℝ) (hp : 0<p) (hqp : (q:ℝ)≤p) (hs : ∀ β∈s,|β|≤1/((q:ℝ)*p)) :
    IntegrableOn (poissonMass p q θ) s:=by
  obtain ⟨K,_,aI⟩:=bV
  apply (((bw hp (gridDistance q θ)).const_mul K).restrict).mono'
    (gI p q θ).aestronglyMeasurable
  filter_upwards [rK hs] with β hβ
  rw [Real.norm_of_nonneg (eY p q θ β)]
  exact aI p q θ β hp hqp hβ
theorem poissonMass_integral_le :
    ∃ K > (0:ℝ),∀ (p : ℝ) (q : ℕ) [NeZero q] (θ : Fin 4->ℝ) (s : Set ℝ),
      0<p->(q:ℝ)≤p->(∀ β∈s,|β|≤1/((q:ℝ)*p))->
      (∫ β in s,poissonMass p q θ β)/p^2 ≤ K*arcMass (p*gridDistance q θ):=by
  obtain ⟨K,hK,aI⟩:=bV
  refine ⟨K,hK,?_⟩
  intro p q inst θ s hp hqp hs
  have pQ : (∫ β in s,poissonMass p q θ β) ≤ ∫ β in s,K*arcPacket p (gridDistance q θ) β:=by
    apply integral_mono_of_nonneg (ae_of_all _ (eY p q θ))
      (((bw hp (gridDistance q θ)).const_mul K).restrict)
    filter_upwards [rK hs] with β hβ using aI p q θ β hp hqp hβ
  calc
    _ ≤ (∫ β in s,K*arcPacket p (gridDistance q θ) β)/p^2:=
      div_le_div_of_nonneg_right pQ (sq_nonneg _)
    _ = K*((∫ β in s,arcPacket p (gridDistance q θ) β)/p^2):=by rw [integral_const_mul]; ring
    _ ≤ _:=mul_le_mul_of_nonneg_left (gy hp _ s) hK.le
end OMA.DaviesBeta
end
section
namespace OMA.DaviesFarey
variable {q : ℕ} [NeZero q]
def aU (P q : ℕ) : ℕ:=P+1-q
def ae (P : ℕ) (r : Zm q) : ℕ:=
  aU P q + (r-(aU P q : Zm q)).val
theorem bn {P : ℕ} (hq : q ≤ P) (r : Zm q) :
    P-q < ae P r /\ ae P r ≤ P:=by
  have hl:=ZMod.val_lt (r-(aU P q : Zm q))
  unfold ae aU at *
  omega
theorem lj (P : ℕ) (r : Zm q) :
    (ae P r : Zm q) = r:=by
  simp only [ae,Nat.cast_add,ZMod.natCast_zmod_val]
  abel
omit [NeZero q] in
theorem cQ {P d : ℕ} (hq : q ≤ P) (r : Zm q)
    (lo : P-q < d) (hi : d ≤ P) (hd : (d : Zm q) = r) :
    ae P r = d:=by
  have hd₁ : aU P q ≤ d:=by unfold aU; omega
  have hd₂ : d-aU P q < q:=by unfold aU; omega
  have e : r - (aU P q : Zm q) = ((d - aU P q : ℕ) : Zm q):=by
    rw [Nat.cast_sub hd₁,hd]
  rw [ae,e,ZMod.val_natCast_of_lt hd₂]
  omega
def ah (left : Bool) (a : (Zm q)ˣ) : Zm q:=
  if left then ↑(a⁻¹) else -↑(a⁻¹)
omit [NeZero q] in
theorem bZ (left : Bool) (a : (Zm q)ˣ) :
    (a : Zm q) * ah left a = if left then 1 else -1:=by
  have hi : (a : Zm q) * (↑(a⁻¹) : Zm q) = 1:=a.val_inv
  cases left <;> simp [ah,hi]
theorem unique_signed_neighbor {P : ℕ} (hq : q ≤ P) (left : Bool) (a : (Zm q)ˣ) :
    ∃! d : ℕ,(P-q < d /\ d ≤ P) /\
      (a : Zm q)*(d : Zm q) = if left then 1 else -1:=by
  refine ⟨ae P (ah left a),⟨bn hq _,?_⟩,?_⟩
  · rw [lj,bZ]
  · rintro d ⟨⟨lo,hi⟩,he⟩
    apply (cQ hq _ lo hi ?_).symm
    apply a.mulLeft_bijective.injective
    exact he.trans (bZ left a).symm
theorem mo {P : ℕ} (r : Zm 1) : ae P r = P:=by
  have mu:=ZMod.val_lt (r-(aU P 1 : Zm 1))
  unfold ae aU at *
  omega
def bb (P q K : ℕ) : ℕ:=min q (K+1-aU P q)
theorem bT (P q K : ℕ) : bb P q K ≤ q:=Nat.min_le_left _ _
theorem kg (P K : ℕ) (r : Zm q) :
    ae P r ≤ K ↔ (r-(aU P q : Zm q)).val < bb P q K:=by
  have hl:=ZMod.val_lt (r-(aU P q : Zm q))
  unfold ae bb
  omega
theorem jX {L : ℕ} (hL : L ≤ q) (r a : Zm q) :
    (r-a).val < L ↔ ∃ j : ℕ,j < L /\ r=a+j:=by
  constructor
  · intro hl
    refine ⟨(r-a).val,hl,?_⟩
    rw [ZMod.natCast_zmod_val]
    abel
  · rintro ⟨j,hj,rfl⟩
    rw [add_sub_cancel_left,ZMod.val_natCast_of_lt (hj.trans_le hL)]
    exact hj
theorem iq (P K : ℕ) (r : Zm q) :
    ae P r ≤ K ↔ ∃ j : ℕ,j < bb P q K /\ r=(aU P q : Zm q)+j:=
  (kg P K r).trans (jX (bT P q K) _ _)
omit [NeZero q] in
theorem kd (a y : Zm q) (L : ℕ) :
    (∃ j : ℕ,j < L /\ -y=a+j) ↔
    (∃ k : ℕ,k < L /\ y=(-a-((L-1:ℕ):Zm q))+k):=by
  constructor
  · rintro ⟨j,hj,he⟩
    refine ⟨L-1-j,by omega,?_⟩
    rw [Nat.cast_sub (by omega : j ≤ L-1)]
    linear_combination -he
  · rintro ⟨k,hk,he⟩
    refine ⟨L-1-k,by omega,?_⟩
    rw [Nat.cast_sub (by omega : k ≤ L-1)]
    linear_combination -he
def di (left : Bool) (P q K : ℕ) : Zm q:=
  if left then aU P q else -(aU P q : Zm q) - ((bb P q K-1:ℕ):Zm q)
theorem cY (left : Bool) (P K : ℕ) (a : (Zm q)ˣ) :
    ae P (ah left a) ≤ K ↔
      ∃ j : ℕ,j < bb P q K /\ (↑(a⁻¹):Zm q) = di left P q K+j:=by
  cases left
  · exact (iq P K _).trans (kd _ _ _)
  · exact iq P K _
noncomputable def offsetCutoff (q : ℕ) (β : ℝ) : ℕ:=⌊(1:ℝ)/(q*|β|)-q⌋₊
noncomputable def mediantRadius (q d : ℕ) : ℝ:=1/((q:ℝ)*(q+d))
theorem dD {β : ℝ} (hβ : β ≠ 0) {d : ℕ} (hd : 0 < d) :
    |β| ≤ mediantRadius q d ↔ d ≤ offsetCutoff q β:=by
  have hq : (0:ℝ) < q:=by exact_mod_cast NeZero.pos q
  have hd' : (0:ℝ) < d:=by exact_mod_cast hd
  have hb:=abs_pos.mpr hβ
  rw [offsetCutoff,Nat.le_floor_iff' hd.ne',le_sub_iff_add_le,le_div_iff₀ (mul_pos hq hb),
    mediantRadius,le_div_iff₀ (mul_pos hq (add_pos hq hd'))]
  rw [show ((d:ℝ)+q)*(q*|β|) = |β| * (q*(q+d)) by ring]
theorem offset_selects_inverse_interval {P : ℕ} (hq : q ≤ P) {β : ℝ} (hβ : β ≠ 0)
    (left : Bool) (a : (Zm q)ˣ) :
    |β| ≤ mediantRadius q (ae P (ah left a)) ↔
      ∃ j : ℕ,j < bb P q (offsetCutoff q β) /\
        (↑(a⁻¹):Zm q) = di left P q (offsetCutoff q β)+j:=
  (dD hβ (Nat.zero_le _ |>.trans_lt (bn hq _).1)).trans
    (cY left P _ a)
noncomputable def strictCutoff (q : ℕ) (β : ℝ) : ℕ:=⌈(1:ℝ)/(q*|β|)-q⌉₊-1
theorem iz {β : ℝ} (hβ : β ≠ 0) {d : ℕ} (hd : 0 < d) :
    |β| < mediantRadius q d ↔ d ≤ strictCutoff q β:=by
  have hq : (0:ℝ) < q:=by exact_mod_cast NeZero.pos q
  have hd' : (0:ℝ) < d:=by exact_mod_cast hd
  have hb:=abs_pos.mpr hβ
  rw [strictCutoff,show ∀ c : ℕ,d ≤ c-1 ↔ d < c by intro c; omega,
    Nat.lt_ceil,lt_sub_iff_add_lt,lt_div_iff₀ (mul_pos hq hb),
    mediantRadius,lt_div_iff₀ (mul_pos hq (add_pos hq hd'))]
  rw [show ((d:ℝ)+q)*(q*|β|) = |β| * (q*(q+d)) by ring]
theorem gd (left : Bool) (P K : ℕ) (a : (Zm q)ˣ) :
    (if ae P (ah left a) ≤ K then (1:ℂ) else 0) =
      OMA.DaviesCompletion.intervalWeight (di left P q K) (bb P q K)
        (↑(a⁻¹):Zm q):=by
  rw [OMA.DaviesCompletion.intervalWeight_eq_ite _ _ (bT P q K)]
  have iff:=(cY left P K a).trans
    (jX (bT P q K) _ _).symm
  simp only [iff]
theorem be (d : ℕ) : 0 < mediantRadius q d:=by
  have hq : (0:ℝ) < q:=by exact_mod_cast NeZero.pos q
  unfold mediantRadius
  positivity
noncomputable def cellParams (P q : ℕ) (β : ℝ) : Zm q × ℕ:=
  if β < 0 then (di true P q (strictCutoff q β),bb P q (strictCutoff q β))
  else if β = 0 then (0,q)
  else (di false P q (offsetCutoff q β),bb P q (offsetCutoff q β))
theorem eB {P : ℕ} (hq : q ≤ P) (β : ℝ) :
    (cellParams P q β).2 ≤ q /\ ∀ a : (Zm q)ˣ,
      (if -mediantRadius q (ae P (ah true a)) < β /\
        β ≤ mediantRadius q (ae P (ah false a)) then (1:ℂ) else 0) =
          OMA.DaviesCompletion.intervalWeight (cellParams P q β).1 (cellParams P q β).2
            (↑(a⁻¹):Zm q):=by
  rcases lt_trichotomy β 0 with neg | rfl | pos
  · let K:=strictCutoff q β
    simp only [cellParams,if_pos neg]
    refine ⟨bT _ _ _,?_⟩
    intro a
    rw [← gd]
    have hd:=(Nat.zero_le _).trans_lt (bn hq (ah true a)).1
    have hr : β ≤ mediantRadius q (ae P (ah false a)):=
      neg.le.trans (be _).le
    have pb : ae P (ah true a) ≤ K ↔
        -mediantRadius q (ae P (ah true a)) < β:=by
      dsimp only [K]
      rw [← iz neg.ne hd,abs_of_neg neg]
      constructor <;> intro aI <;> linarith
    dsimp only [K] at pb
    simp only [pb,hr,and_true]
  · simp only [cellParams,lt_self_iff_false,if_false,if_true]
    refine ⟨le_rfl,?_⟩
    intro a
    rw [OMA.DaviesCompletion.intervalWeight_eq_ite _ _ le_rfl]
    simp only [neg_lt_zero,be,(be _).le,and_self,if_true,
      sub_zero,ZMod.val_lt]
  · let K:=offsetCutoff q β
    simp only [cellParams,if_neg pos.not_gt,if_neg pos.ne']
    refine ⟨bT _ _ _,?_⟩
    intro a
    rw [← gd]
    have hd:=(Nat.zero_le _).trans_lt (bn hq (ah false a)).1
    have hl : -mediantRadius q (ae P (ah true a)) < β:=
      (neg_lt_zero.mpr (be _)).trans pos
    have pb : ae P (ah false a) ≤ K ↔
        β ≤ mediantRadius q (ae P (ah false a)):=by
      dsimp only [K]
      rw [← dD pos.ne' hd,abs_of_pos pos]
    dsimp only [K] at pb
    simp only [pb,hl,true_and]
theorem exists_cell_interval {P : ℕ} (hq : q ≤ P) (β : ℝ) :
    ∃ A : Zm q,∃ L : ℕ,L ≤ q /\ ∀ a : (Zm q)ˣ,
      (if -mediantRadius q (ae P (ah true a)) < β /\
        β ≤ mediantRadius q (ae P (ah false a)) then (1:ℂ) else 0) =
          OMA.DaviesCompletion.intervalWeight A L (↑(a⁻¹):Zm q):=
  ⟨_,_,eB hq β⟩
theorem iB {P : ℕ} (hq : q ≤ P) (r : Zm q) :
    1/((q:ℝ)*(q+P)) ≤ mediantRadius q (ae P r) /\
      mediantRadius q (ae P r) ≤ 1/((q:ℝ)*(P+1)):=by
  obtain ⟨hlo,hhi⟩:=bn hq r
  have hq' : (0:ℝ)<q:=by exact_mod_cast NeZero.pos q
  have hu : (ae P r:ℝ) ≤ P:=by exact_mod_cast hhi
  have tp : ((P:ℝ)+1) ≤ q+ae P r:=by
    exact_mod_cast (show P+1 ≤ q+ae P r by omega)
  unfold mediantRadius
  constructor <;> apply one_div_le_one_div_of_le (by positivity) <;> gcongr
end OMA.DaviesFarey
end
section
namespace OMA.DaviesFarey
open MeasureTheory Set Finset OMA.DaviesCompletion
variable {q P : ℕ} [NeZero q]
noncomputable def cellLeft (P : ℕ) (a : (Zm q)ˣ) : ℝ:=
  -mediantRadius q (ae P (ah true a))
noncomputable def cellRight (P : ℕ) (a : (Zm q)ˣ) : ℝ:=
  mediantRadius q (ae P (ah false a))
noncomputable def commonRadius (P q : ℕ) : ℝ:=1/((q:ℝ)*P)
noncomputable def cellWeight (P : ℕ) (β : ℝ) (a : (Zm q)ˣ) : ℂ:=
  intervalWeight (cellParams P q β).1 (cellParams P q β).2 (↑(a⁻¹):Zm q)
theorem mz (hq : q ≤ P) (β : ℝ) (a : (Zm q)ˣ) :
    cellWeight P β a = if β ∈ Ioc (cellLeft P a) (cellRight P a) then 1 else 0:=
  ((eB hq β).2 a).symm
theorem kv (hq : q ≤ P) (a : (Zm q)ˣ) :
    Ioc (cellLeft P a) (cellRight P a) ⊆ Ioc (-commonRadius P q) (commonRadius P q):=by
  have h1 : (0:ℝ)<q:=by exact_mod_cast NeZero.pos q
  have h2 : (0:ℝ)<P:=by exact_mod_cast (NeZero.pos q).trans_le hq
  have bC (r : Zm q) : mediantRadius q (ae P r) ≤ commonRadius P q:=by
    apply (iB hq r).2.trans
    unfold commonRadius
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
    linarith
  exact Ioc_subset_Ioc (neg_le_neg (bC _)) (bC _)
theorem dT (hq : q ≤ P) : 0 < commonRadius P q:=by
  have h1 : (0:ℝ)<q:=by exact_mod_cast NeZero.pos q
  have h2 : (0:ℝ)<P:=by exact_mod_cast (NeZero.pos q).trans_le hq
  unfold commonRadius
  positivity
theorem cf (hq : q ≤ P) (a : (Zm q)ˣ) (f : ℝ->ℂ) :
    (fun β=>cellWeight P β a * f β) = (Ioc (cellLeft P a) (cellRight P a)).indicator f:=by
  funext β
  rw [mz hq]
  by_cases m : β ∈ Ioc (cellLeft P a) (cellRight P a) <;> simp [m]
theorem cG (hq : q ≤ P) (a : (Zm q)ˣ) {f : ℝ->ℂ}
    (hf : Continuous f) :
    IntervalIntegrable (fun β=>cellWeight P β a * f β) volume (-commonRadius P q)
      (commonRadius P q):=by
  rw [cf hq]
  have hC:=dT hq
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
  exact (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self).indicator measurableSet_Ioc
theorem km (hq : q ≤ P) (f : (Zm q)ˣ->ℝ->ℂ)
    (hf : ∀ a,Continuous (f a)) :
    (∑ a : (Zm q)ˣ,∫ β in (cellLeft P a)..(cellRight P a),f a β) =
      ∫ β in (-commonRadius P q)..(commonRadius P q),∑ a : (Zm q)ˣ,
        cellWeight P β a * f a β:=by
  rw [intervalIntegral.integral_finsetSum (fun a _=>cG hq a (hf a))]
  apply Finset.sum_congr rfl
  intro a _
  rw [cf hq]
  have hC:=dT hq
  have hl : 0 < -cellLeft P a:=by
    simp only [cellLeft,neg_neg]
    exact be _
  have hr : 0 < cellRight P a:=be _
  rw [intervalIntegral.integral_of_le (by linarith : cellLeft P a ≤ cellRight P a),
    intervalIntegral.integral_of_le (by linarith : -commonRadius P q ≤ commonRadius P q),
    setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr (kv hq a)]
end OMA.DaviesFarey
end
section
namespace OMA.DaviesAssembly
open OMA.DaviesTheta OMA.DaviesBeta OMA.DaviesGauss OMA.DaviesFarey OMA.DaviesMagyar
open Finset MeasureTheory AddCircle Set
open scoped Interval
noncomputable def sourceRow (p q : ℕ) [NeZero q] (θ : Fin 4->ℝ) (β : ℝ) : ℂ:=
  ∑ s : (Zm q)ˣ,cellWeight p β s * shellIntegrand p θ (β + ((s : Zm q).val:ℝ)/q)
theorem kz {p q : ℕ} [NeZero q] (hp : 0<p) (hqp : q≤p) (θ : Fin 4->ℝ) (β : ℝ) :
    ‖sourceRow p q θ β‖ ≤ intervalPeak p q * poissonMass p q θ β:=by
  let ρ:=1/(p:ℝ)^2
  have hρ : 0 < ρ:=by dsimp [ρ]; positivity
  let a:=(cellParams p q β).1
  let L:=(cellParams p q β).2
  let D (k : Fin 4->ℤ):=∏ i : Fin 4,dualWeight q (complexWidth ρ β) (θ i) (k i)
  let M (k : Fin 4->ℤ):=intervalMultiplier q a L ((p:Zm q)^2) (fun i=>(k i:Zm q))
  have hd : Summable (fun k=>‖D k‖):=ci _
    (fun i=>ba q _ (bi hρ β) (θ i))
  have hL : L≤q:=(eB hqp β).1
  have ec : ‖∑' k : Fin 4->ℤ,M k * D k‖ ≤
      (intervalPeak p q * (q:ℝ)^4) * ∑' k,‖D k‖:=kE p q a L hL D hd
  have eq : sourceRow p q θ β =
      fourier (-((p^2:ℕ):ℤ)) (β:UnitAddCircle) *
        (gaussianPrefactor q (complexWidth ρ β)^4 * ∑' k : Fin 4->ℤ,M k*D k):=by
    have hcast : (((p^2:ℕ):ℤ):Zm q) = (p:Zm q)^2:=by norm_cast
    have four:=aZ q a L ((p^2:ℕ):ℤ) ρ β hρ θ
    rw [hcast] at four
    simpa only [sourceRow,shellIntegrand,cellWeight,unitNumeratorTheta,ρ,M,D,a,L,
      add_comm β] using four
  rw [eq,norm_mul,norm_mul,fourier_apply,Circle.norm_coe,one_mul,ce]
  have hq : (0:ℝ)<q:=by exact_mod_cast NeZero.pos q
  calc
    _ ≤ ((q:ℝ)^4 * ‖complexWidth ρ β‖^2)⁻¹ *
        ((intervalPeak p q*(q:ℝ)^4) * ∑' k,‖D k‖):=
      mul_le_mul_of_nonneg_left ec (by positivity)
    _ = _:=by
      change _ = intervalPeak p q*((‖complexWidth ρ β‖^2)⁻¹ * ∑' k,‖D k‖)
      rw [mul_inv_rev]
      field_simp
noncomputable def rowIntegral (p q : ℕ) [NeZero q] (θ : Fin 4->ℝ) : ℂ:=
  ∫ β in (-commonRadius p q)..commonRadius p q,sourceRow p q θ β
theorem kA : ∃ K > (0:ℝ),∀ (p q : ℕ) [NeZero q],0<p->q≤p->
    ∀ θ : Fin 4->ℝ,‖rowIntegral p q θ‖/(p:ℝ)^2 ≤
      K*intervalPeak p q*arcMass ((p:ℝ)*gridDistance q θ):=by
  obtain ⟨K,hK,fd⟩:=bV
  refine ⟨K,hK,?_⟩
  intro p q _ hp hqp θ
  have hp' : 0 < (p:ℝ):=by exact_mod_cast hp
  have hqp' : (q:ℝ)≤p:=by exact_mod_cast hqp
  let I:=Set.Ioc (-commonRadius p q) (commonRadius p q)
  let d:=gridDistance q θ
  have hr:=dT hqp
  have qQ:=((bw hp' d).const_mul (K*intervalPeak p q)).restrict (s:=I)
  have gu : ‖∫ β in I,sourceRow p q θ β‖ ≤ ∫ β in I,(K*intervalPeak p q)*arcPacket p d β:=by
    apply norm_integral_le_of_norm_le qQ
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc : MeasurableSet I)] with β hβ
    have hβ' : |β|≤1/((q:ℝ)*p):=abs_le.mpr ⟨hβ.1.le,hβ.2⟩
    exact (kz hp hqp θ β).trans
      ((mul_le_mul_of_nonneg_left (fd p q θ β hp' hqp' hβ') (bE p q)).trans_eq (by ring))
  rw [rowIntegral,intervalIntegral.integral_of_le (by linarith : -commonRadius p q ≤ commonRadius p q)]
  calc
    _ ≤ (∫ β in I,(K*intervalPeak p q)*arcPacket p d β)/(p:ℝ)^2:=
      div_le_div_of_nonneg_right gu (sq_nonneg _)
    _ = (K*intervalPeak p q)*((∫ β in I,arcPacket p d β)/(p:ℝ)^2):=by rw [integral_const_mul]; ring
    _ ≤ _:=mul_le_mul_of_nonneg_left (gy hp' d I) (mul_nonneg hK.le (bE p q))
end OMA.DaviesAssembly
end
section
namespace OMA.DaviesAssembly
open Finset Filter OMA.DaviesMagyar
open scoped Topology
theorem cO {p : ℕ} (hp : p.Prime) (bl : 2 < p)
    (θ : Fin 4->ℝ) :
    |shellAverage p θ| ≤ ‖latticeSum (p^2) θ‖/(p:ℝ)^2:=by
  have sR : 0 < (p:ℝ):=by exact_mod_cast hp.pos
  have card : (Fintype.card (aA p):ℝ) = 8*(1+p+(p:ℝ)^2):=by
    exact_mod_cast TunnellQuaternion.primeSquareShell_card hp bl
  have sX : (p:ℝ)^2 ≤ (Fintype.card (aA p):ℝ):=by
    rw [card]; nlinarith [sq_nonneg (p:ℝ)]
  have cosEq : (latticeSum (p^2) θ).re = ∑ z : aA p,Real.cos (shellAngle p θ z):=by
    change (shellExponentialSum p θ).re = _
    simp only [shellExponentialSum,Complex.re_sum,Complex.exp_ofReal_mul_I_re]
  have tA : |(Fintype.card (aA p):ℝ)| = (Fintype.card (aA p):ℝ):=
    abs_of_nonneg (Nat.cast_nonneg _)
  rw [shellAverage,← cosEq,one_div_mul_eq_div,abs_div,tA]
  exact (div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) (Nat.cast_nonneg _)).trans
    (div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos sR) sX)
theorem jG (E : ℝ->ℝ) (anti : AntitoneOn E (Set.Ici 0))
    (S : Fs ℕ) (w radius : ℕ->ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hw : ∀ q ∈ S,0 ≤ w q) (far : ∀ q ∈ S,R ≤ radius q) :
    (∑ q ∈ S,w q * E (radius q)) ≤ (∑ q ∈ S,w q) * E R:=by
  rw [Finset.sum_mul]
  exact sum_le_sum fun q hq=>mul_le_mul_of_nonneg_left
    (anti hR (hR.trans (far q hq)) (far q hq)) (hw q hq)
def nn (E : ℝ->ℝ) : Prop:=
  ∀ δ : ℝ,0 < δ->∃ Q : ℕ,0 < Q /\ ∃ A : ℝ,∃ P : ℕ,
    ∀ p : ℕ,P ≤ p->p.Prime->2 < p->∀ R : ℝ,0 < R->∀ θ : Fin 4->ℝ,
      (∀ k : ℕ,0 < k->k ≤ Q->R ≤ (p:ℝ)*gridDistance k θ)->
      ‖latticeSum (p^2) θ‖/(p:ℝ)^2 ≤ A*E R + δ
theorem iV (E : ℝ->ℝ) (hE : Tendsto E atTop (𝓝 0))
    (split : nn E) : OMA.DaviesDirectRotation.H1:=by
  change fm shellAverage
  intro e he
  obtain ⟨Q,hQ,A,P,est⟩:=split (e/2) (by linarith)
  have bC : Tendsto (fun R : ℝ=>A*E R) atTop (𝓝 0):=by
    simpa using hE.const_mul A
  obtain ⟨R₀,hR₀⟩:=eventually_atTop.mp (bC.eventually_lt_const (show 0 < e/2 by linarith))
  let R:=max R₀ 1
  have hR : 0 < R:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have oZ : A*E R < e/2:=hR₀ R (le_max_left _ _)
  refine ⟨Q.factorial,R,Nat.factorial_pos _,hR,P,?_⟩
  intro p hpP hp bl θ outside
  have sR : (0:ℝ) < p:=by exact_mod_cast hp.pos
  have far (k : ℕ) (hk : 0 < k) (hkQ : k ≤ Q) : R ≤ (p:ℝ)*gridDistance k θ:=by
    have g:=cd hk (Nat.factorial_pos _) (Nat.dvd_factorial hk hkQ) outside
    simpa only [mul_comm (gridDistance k θ)] using (div_le_iff₀ sR).mp g
  exact (cO hp bl θ).trans <|
    (est p hpP hp bl R hR θ far).trans (by linarith)
end OMA.DaviesAssembly
end
section
namespace OMA.DaviesAssembly
open Finset MeasureTheory OMA.DaviesMagyar OMA.DaviesBeta
theorem jm (R : ℝ) : 0 ≤ arcMass R:=
  integral_nonneg fun u=>cF (by positivity) (by norm_num) _ _ u
theorem fk : AntitoneOn arcMass (Set.Ici 0):=by
  intro R hR T hT hRT
  have hsq : R^2 ≤ T^2:=(sq_le_sq₀ hR hT).mpr hRT
  apply integral_mono (bg (by positivity) (by norm_num) (by norm_num) T)
    (bg (by positivity) (by norm_num) (by norm_num) R)
  intro u
  unfold betaEnvelope
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left hsq (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
def jt : Prop:=
  ∃ K > (0:ℝ),∀ p : ℕ,p.Prime->2 < p->∀ θ : Fin 4->ℝ,
    ‖latticeSum (p^2) θ‖/(p:ℝ)^2 ≤
      K * ∑ q ∈ Icc 1 p,intervalPeak p q * arcMass ((p:ℝ)*gridDistance q θ)
theorem dK (aI : jt) : nn arcMass:=by
  obtain ⟨K,hK,aI⟩:=aI
  obtain ⟨B,hB,lL⟩:=kh
  let M:=arcMass 0+1
  have hM : 0<M:=by dsimp [M]; linarith [jm 0]
  intro δ hδ
  let τ:=δ/(K*M)
  have hτ : 0<τ:=div_pos hδ (mul_pos hK hM)
  obtain ⟨Q,hQ,jZ⟩:=kR τ hτ
  refine ⟨Q,hQ,K*B,Q,?_⟩
  intro p hpQ hp bl R hR θ far
  let : Fact p.Prime:=⟨hp⟩
  have tR:=hp.odd_of_ne_two (by omega)
  let S:=Icc 1 p
  let H:=S.filter (fun q=>q ≤ Q)
  let T:=S.filter (fun q=>¬ q ≤ Q)
  let r (q : ℕ):=(p:ℝ)*gridDistance q θ
  let w:=intervalPeak p
  let f (q : ℕ):=w q*arcMass (r q)
  have cE {q : ℕ} (hq : q ∈ S) : 0 < q /\ q ≤ p:=mem_Icc.mp hq
  have sg (q : ℕ) (hq : q ∈ H) : R ≤ r q:=by
    obtain ⟨hs,hle⟩:=mem_filter.mp hq
    exact far q (cE hs).1 hle
  have sh : ∑ q ∈ H,f q ≤ B*arcMass R:=by
    calc
      _ ≤ (∑ q ∈ H,w q)*arcMass R:=jG arcMass fk
        H w r hR.le (fun q _=>bE _ _) sg
      _ ≤ _:=mul_le_mul_of_nonneg_right
        (lL p tR H (fun _ hq=>cE (mem_filter.mp hq).1)) (jm R)
  have pl : ∑ q ∈ T,w q ≤ τ:=by
    apply le_of_lt (jZ p tR hpQ T ?_)
    intro q hq
    obtain ⟨hs,hn⟩:=mem_filter.mp hq
    exact ⟨by omega,(cE hs).2⟩
  have qb : ∑ q ∈ T,f q ≤ τ*M:=by
    calc
      _ ≤ ∑ q ∈ T,w q*M:=by
        apply sum_le_sum
        intro q _
        have hr : 0 ≤ r q:=mul_nonneg (Nat.cast_nonneg _) (bF _ _)
        have bC:=fk (Set.mem_Ici.mpr (le_refl (0:ℝ))) (Set.mem_Ici.mpr hr) hr
        exact mul_le_mul_of_nonneg_left (bC.trans (by dsimp [M]; linarith)) (bE _ _)
      _ = (∑ q ∈ T,w q)*M:=(Finset.sum_mul ..).symm
      _ ≤ _:=mul_le_mul_of_nonneg_right pl hM.le
  have split : (∑ q ∈ H,f q) + (∑ q ∈ T,f q) = ∑ q ∈ S,f q:=sum_filter_add_sum_filter_not S _ _
  have fd : ‖latticeSum (p^2) θ‖/(p:ℝ)^2 ≤ K*(∑ q ∈ S,f q):=aI p hp bl θ
  rw [← split] at fd
  calc
    _ ≤ K*(B*arcMass R+τ*M):=fd.trans (mul_le_mul_of_nonneg_left (add_le_add sh qb) hK.le)
    _ = _:=by dsimp [τ]; field_simp
theorem eD (aI : jt) :
    OMA.DaviesDirectRotation.H1:=
  iV arcMass mB (dK aI)
end OMA.DaviesAssembly
end
section
namespace OMA.DaviesAssembly
open Finset MeasureTheory OMA.DaviesMagyar OMA.DaviesBeta
def du : Prop:=
  ∃ K > (0:ℝ),∀ p : ℕ,p.Prime->2 < p->∀ θ : Fin 4->ℝ,
    ∃ I : ℕ->ℂ,
      (∫ x in (0:ℝ)..1,shellIntegrand p θ x) = ∑ q ∈ Icc 1 p,I q /\
      ∀ q ∈ Icc 1 p,‖I q‖/(p:ℝ)^2 ≤
        K * intervalPeak p q * arcMass ((p:ℝ)*gridDistance q θ)
theorem dU (cells : du) : jt:=by
  obtain ⟨K,hK,cells⟩:=cells
  refine ⟨Real.exp 1*K,mul_pos (Real.exp_pos _) hK,?_⟩
  intro p hp bl θ
  obtain ⟨I,hI,est⟩:=cells p hp bl θ
  have oI:=(dL hp.pos θ).symm.trans hI
  have li:=congrArg norm oI
  rw [norm_mul,Complex.norm_exp] at li
  simp only [Complex.neg_re,Complex.one_re] at li
  have tH : Real.exp 1 * Real.exp (-1) = 1:=by rw [← Real.exp_add]; norm_num
  have sP : ‖latticeSum (p^2) θ‖ = Real.exp 1 * ‖∑ q ∈ Icc 1 p,I q‖:=by
    rw [← li,← mul_assoc,tH,one_mul]
  rw [sP,mul_div_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  calc
    ‖∑ q ∈ Icc 1 p,I q‖/(p:ℝ)^2 ≤ (∑ q ∈ Icc 1 p,‖I q‖)/(p:ℝ)^2:=
      div_le_div_of_nonneg_right (norm_sum_le _ _) (sq_nonneg _)
    _ = ∑ q ∈ Icc 1 p,‖I q‖/(p:ℝ)^2:=Finset.sum_div ..
    _ ≤ ∑ q ∈ Icc 1 p,K*intervalPeak p q*arcMass ((p:ℝ)*gridDistance q θ):=
      sum_le_sum est
    _ = K*∑ q ∈ Icc 1 p,intervalPeak p q*arcMass ((p:ℝ)*gridDistance q θ):=by
      simp only [Finset.mul_sum,mul_assoc]
theorem dV (cells : du) :
    OMA.DaviesDirectRotation.H1:=
  eD (dU cells)
end OMA.DaviesAssembly
end
section
namespace OMA.DaviesFarey
noncomputable def frac (a : ℤ) (q : ℕ) : ℝ:=(a:ℝ)/(q:ℝ)
theorem gX {a b c : ℤ} {q r s : ℕ}
    (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (det : b*q-a*r=1)
    (left : frac a q < frac c s) (right : frac c s < frac b r) :
    q+r ≤ s:=by
  have hq' : (0:ℝ)<q:=by exact_mod_cast hq
  have hr' : (0:ℝ)<r:=by exact_mod_cast hr
  have hs' : (0:ℝ)<s:=by exact_mod_cast hs
  have left' : a*(s:ℤ)<c*(q:ℤ):=by
    exact_mod_cast (div_lt_div_iff₀ hq' hs').mp left
  have right' : c*(r:ℤ)<b*(s:ℤ):=by
    exact_mod_cast (div_lt_div_iff₀ hs' hr').mp right
  have l : 1 ≤ c*(q:ℤ)-a*s:=by omega
  have u : 1 ≤ b*(s:ℤ)-c*r:=by omega
  have L:=mul_le_mul_of_nonneg_left l (show (0:ℤ) ≤ r by positivity)
  have U:=mul_le_mul_of_nonneg_left u (show (0:ℤ) ≤ q by positivity)
  have eq : (q:ℤ)*(b*s-c*r)+(r:ℤ)*(c*q-a*s) = s:=by
    linear_combination (s:ℤ)*det
  exact_mod_cast (show (q:ℤ)+(r:ℤ) ≤ s by linarith [U,L,eq])
theorem na {a b : ℤ} {q r : ℕ} (hq : 0<q) (hr : 0<r)
    (det : b*q-a*r=1) :
    frac b r - frac a q = 1 / ((q:ℝ)*r):=by
  have h : (b:ℝ)*q-a*r=1:=by exact_mod_cast det
  unfold frac
  field_simp
  linear_combination h
theorem io {a b : ℤ} {q r : ℕ} (hq : 0<q) (hr : 0<r)
    (det : b*q-a*r=1) :
    frac (a+b) (q+r) - frac a q = 1 / ((q:ℝ)*(q+r)) /\
    frac b r - frac (a+b) (q+r) = 1 / ((r:ℝ)*(q+r)):=by
  have h₁ : (a+b)*(q:ℤ)-a*((q+r:ℕ):ℤ)=1:=by push_cast; linear_combination det
  have h₂ : b*((q+r:ℕ):ℤ)-(a+b)*r=1:=by push_cast; linear_combination det
  constructor
  · simpa only [Nat.cast_add] using na hq (by omega : 0<q+r) h₁
  · simpa only [Nat.cast_add,mul_comm (r:ℝ)] using na (by omega : 0<q+r) hr h₂
structure FareyGap (P : ℕ) where
  a : ℤ
  q : ℕ
  b : ℤ
  r : ℕ
  hq : 0 < q
  hr : 0 < r
  q_le : q ≤ P
  r_le : r ≤ P
  det : b*q-a*r=1
  maximal : P < q+r
theorem FareyGap.no_between {P : ℕ} (g : FareyGap P) {c : ℤ} {s : ℕ}
    (hs : 0<s) (hP : s≤P) :
    ¬(frac g.a g.q < frac c s /\ frac c s < frac g.b g.r):=by
  intro ⟨hl,hr⟩
  exact (Nat.not_lt_of_ge ((gX g.hq g.hr hs g.det hl hr).trans hP)) g.maximal
theorem FareyGap.ordered {P : ℕ} (g : FareyGap P) : frac g.a g.q < frac g.b g.r:=by
  have eq:=na g.hq g.hr g.det
  have hq' : 0<(g.q:ℝ):=by exact_mod_cast g.hq
  have hr' : 0<(g.r:ℝ):=by exact_mod_cast g.hr
  linarith [one_div_pos.mpr (mul_pos hq' hr')]
theorem fH (P : ℕ) (x : ℝ) (a b : ℤ) (q r : ℕ)
    (hq : 0<q) (hr : 0<r) (hqP : q≤P) (hrP : r≤P) (det : b*q-a*r=1)
    (xl : frac a q ≤ x) (xr : x ≤ frac b r) :
    ∃ g : FareyGap P,frac a q ≤ frac g.a g.q /\
      frac g.a g.q ≤ x /\ x ≤ frac g.b g.r /\ frac g.b g.r ≤ frac b r:=by
  by_cases last : P < q+r
  · exact ⟨⟨a,q,b,r,hq,hr,hqP,hrP,det,last⟩,le_rfl,xl,xr,le_rfl⟩
  · have ec : q+r≤P:=by omega
    have hm : 0<q+r:=by omega
    obtain ⟨sC,pQ⟩:=io hq hr det
    have hl : frac a q ≤ frac (a+b) (q+r):=by linarith [show 0 ≤ 1/((q:ℝ)*(q+r)) by positivity]
    have hu : frac (a+b) (q+r) ≤ frac b r:=by linarith [show 0 ≤ 1/((r:ℝ)*(q+r)) by positivity]
    by_cases hit : x ≤ frac (a+b) (q+r)
    · have d : (a+b)*(q:ℤ)-a*((q+r:ℕ):ℤ)=1:=by push_cast; linear_combination det
      obtain ⟨g,ha,hx,hy,hb⟩:=fH P x a (a+b) q (q+r) hq hm hqP ec d xl hit
      exact ⟨g,ha,hx,hy,hb.trans hu⟩
    · have d : b*((q+r:ℕ):ℤ)-(a+b)*r=1:=by push_cast; linear_combination det
      obtain ⟨g,ha,hx,hy,hb⟩:=fH P x (a+b) b (q+r) r hm hr ec hrP d (le_of_not_ge hit) xr
      exact ⟨g,hl.trans ha,hx,hy,hb⟩
termination_by P+1-(q+r)
decreasing_by all_goals omega
theorem mw {P : ℕ} (hP : 0<P) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ g : FareyGap P,0 ≤ frac g.a g.q /\ frac g.a g.q ≤ x /\
      x ≤ frac g.b g.r /\ frac g.b g.r ≤ 1:=by
  simpa [frac] using fH P x 0 1 1 1 (by decide) (by decide) hP hP (by decide)
    (by simpa [frac] using hx.1) (by simpa [frac] using hx.2)
end OMA.DaviesFarey
end
section
namespace OMA.DaviesFarey
open Finset MeasureTheory
open scoped Interval
def bf (P : ℕ) : Fs ℚ:=
  (Icc 1 P).biUnion fun q=>(range (q+1)).image fun a : ℕ=>(a:ℚ)/q
theorem aJ {P : ℕ} {x : ℚ} :
    x ∈ bf P ↔ ∃ q : ℕ,0 < q /\ q ≤ P /\ ∃ a : ℕ,a ≤ q /\ (a:ℚ)/q=x:=by
  simp only [bf,mem_biUnion,mem_Icc,mem_image,mem_range,Nat.lt_succ_iff]
  grind
theorem aN {P : ℕ} {x : ℚ} (hx : x ∈ bf P) : 0 ≤ x /\ x ≤ 1:=by
  obtain ⟨q,hq,_,a,ha,rfl⟩:=aJ.mp hx
  have hq' : (0:ℚ) < q:=by exact_mod_cast hq
  exact ⟨by positivity,(div_le_iff₀ hq').mpr (by simpa using (show (a:ℚ) ≤ q by exact_mod_cast ha))⟩
structure Order (P : ℕ) where
  last : ℕ
  positive : 0 < last
  center : ℕ->ℚ
  first_eq : center 0 = 0
  last_eq : center last = 1
  strict : ∀ {i j},i < j->j ≤ last->center i < center j
  bounded : ∀ i,center i ∈ bf P
  exhaustive : ∀ x ∈ bf P,∃ i ≤ last,center i = x
noncomputable def order (P : ℕ) (hP : 0 < P) : Order P:=by
  let s:=bf P
  have hz : (0:ℚ) ∈ s:=aJ.mpr ⟨1,by decide,hP,0,by decide,by norm_num⟩
  have hu : (1:ℚ) ∈ s:=aJ.mpr ⟨1,by decide,hP,1,by decide,by norm_num⟩
  have hn : 1 < s.card:=Finset.one_lt_card.mpr ⟨0,hz,1,hu,by norm_num⟩
  let N:=s.card-1
  have dE : s.card=N+1:=by dsimp [N]; omega
  let e:=s.orderEmbOfFin dE
  let idx (i : ℕ) : Fin (N+1):=⟨min i N,by omega⟩
  let f (i : ℕ) : ℚ:=e (idx i)
  have all (x : ℚ) (h : x ∈ s) : ∃ i ≤ N,f i=x:=by
    have h' : x ∈ Set.range e:=by rw [show Set.range e = (s : Set ℚ) from s.range_orderEmbOfFin dE]; exact h
    obtain ⟨j,hj⟩:=h'
    have hjN : j.val ≤ N:=by have:=j.isLt; omega
    refine ⟨j.val,hjN,?_⟩
    have eq : idx j.val = j:=Fin.ext (min_eq_left hjN)
    exact (congrArg e eq).trans hj
  have mem (i : ℕ) : f i ∈ s:=s.orderEmbOfFin_mem dE _
  have mono : Monotone f:=by
    intro i j hij
    exact e.monotone (show (idx i).val ≤ (idx j).val from min_le_min_right N hij)
  refine ⟨N,by dsimp [N]; omega,f,?_,?_,?_,mem,all⟩
  · obtain ⟨j,_,hj⟩:=all 0 hz
    exact le_antisymm ((mono (Nat.zero_le j)).trans hj.le) (aN (mem _)).1
  · obtain ⟨j,hj,he⟩:=all 1 hu
    exact le_antisymm (aN (mem _)).2 (he.ge.trans (mono hj))
  · intro i j hij hj
    apply e.strictMono
    change min i N < min j N
    simpa only [min_eq_left hj,min_eq_left (le_trans hij.le hj)] using hij
theorem Order.no_intermediate {P : ℕ} (o : Order P) {i : ℕ} (hi : i<o.last)
    {x : ℚ} (hx : x∈bf P) : ¬(o.center i < x /\ x < o.center (i+1)):=by
  obtain ⟨j,hj,rfl⟩:=o.exhaustive _ hx
  intro h
  rcases lt_trichotomy j i with hl|rfl|hr
  · exact (o.strict hl hi.le).not_gt h.1
  · exact h.1.false
  · rcases lt_or_eq_of_le (show i+1≤j by omega) with hl|rfl
    · exact (o.strict hl hj).not_gt h.2
    · exact h.2.false
noncomputable def mediant (x y : ℚ) : ℝ:=
  ((x:ℝ)*x.den+(y:ℝ)*y.den)/((x.den:ℝ)+y.den)
theorem mq (x y : ℚ) :
    mediant x y = ((x.num:ℝ)+y.num)/((x.den:ℝ)+y.den):=by
  have hx : (x.den:ℝ) ≠ 0:=by exact_mod_cast x.den_nz
  have hy : (y.den:ℝ) ≠ 0:=by exact_mod_cast y.den_nz
  simp [mediant,Rat.cast_def,hx,hy]
theorem ey {x y : ℚ} (h : x<y) : (x:ℝ) < mediant x y /\ mediant x y < (y:ℝ):=by
  have h' : (x:ℝ)<(y:ℝ):=by exact_mod_cast h
  have hx : (0:ℝ) < x.den:=by exact_mod_cast x.den_pos
  have hy : (0:ℝ) < y.den:=by exact_mod_cast y.den_pos
  rw [mediant,lt_div_iff₀ (add_pos hx hy),div_lt_iff₀ (add_pos hx hy)]
  constructor
  · nlinarith [mul_lt_mul_of_pos_right h' hy]
  · nlinarith [mul_lt_mul_of_pos_right h' hx]
noncomputable def Order.cut {P : ℕ} (o : Order P) (i : ℕ) : ℝ:=
  if i=0 then 0 else if i≤o.last then mediant (o.center (i-1)) (o.center i) else 1
@[simp] theorem Order.cut_zero {P : ℕ} (o : Order P) : o.cut 0=0:=by simp [Order.cut]
@[simp] theorem Order.cut_end {P : ℕ} (o : Order P) : o.cut (o.last+1)=1:=by simp [Order.cut]
theorem Order.cut_succ {P : ℕ} (o : Order P) {i : ℕ} (hi : i<o.last) :
    o.cut (i+1) = mediant (o.center i) (o.center (i+1)):=by simp [Order.cut,hi]
theorem Order.center_inside {P : ℕ} (o : Order P) {i : ℕ} (hi : i≤o.last) :
    o.cut i ≤ (o.center i : ℝ) /\ (o.center i : ℝ) ≤ o.cut (i+1):=by
  constructor
  · cases i with
    | zero=>simp [o.first_eq]
    | succ j=>
      have hj : j<o.last:=by omega
      rw [o.cut_succ hj]
      exact (ey (o.strict (Nat.lt_succ_self j) hi)).2.le
  · rcases lt_or_eq_of_le hi with hj|rfl
    · rw [o.cut_succ hj]
      exact (ey (o.strict (Nat.lt_succ_self i) hj)).1.le
    · simp [o.last_eq]
theorem Order.cut_mem {P : ℕ} (o : Order P) (i : ℕ) : o.cut i ∈ Set.Icc (0:ℝ) 1:=by
  cases i with
  | zero=>simp
  | succ j=>
    by_cases h : j<o.last
    · have ht:=ey (o.strict (Nat.lt_succ_self j) h)
      rw [o.cut_succ h]
      have h1:=(aN (o.bounded j)).1
      have h2:=(aN (o.bounded (j+1))).2
      exact ⟨(show (0:ℝ)≤o.center j by exact_mod_cast h1).trans ht.1.le,
        ht.2.le.trans (by exact_mod_cast h2)⟩
    · simp [Order.cut,show ¬(j+1≤o.last) by omega]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem Order.integral_eq_sum {P : ℕ} (o : Order P) {f : ℝ->E}
    (hf : IntervalIntegrable f volume 0 1) :
    (∫ x in (0:ℝ)..1,f x) =
    ∑ i ∈ range (o.last+1),∫ β in (o.cut i-(o.center i:ℝ))..(o.cut (i+1)-(o.center i:ℝ)),
      f (β+(o.center i:ℝ)):=by
  simp only [intervalIntegral.integral_comp_add_right,sub_add_cancel]
  have hint (i : ℕ) (_ : i<o.last+1) : IntervalIntegrable f volume (o.cut i) (o.cut (i+1)):=by
    apply hf.mono_set
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)]
    exact Set.uIcc_subset_Icc (o.cut_mem _) (o.cut_mem _)
  simpa only [o.cut_zero,o.cut_end] using (intervalIntegral.sum_integral_adjacent_intervals hint).symm
end OMA.DaviesFarey
end
section
namespace OMA.DaviesFarey
open Finset MeasureTheory
def cN (a : ℤ) (q : ℕ) : ℚ:=(a:ℚ)/q
theorem lU (a : ℤ) (q : ℕ) : frac a q=(cN a q:ℝ):=by
  simp [frac,cN]
theorem lN {P q : ℕ} {a : ℤ} (hq : 0<q) (hp : q≤P)
    (h0 : 0≤frac a q) (h1 : frac a q≤1) : cN a q ∈ bf P:=by
  have p : (0:ℝ)<q:=by exact_mod_cast hq
  have a0 : 0≤a:=by
    exact_mod_cast (nonneg_of_mul_nonneg_left (show (0:ℝ)≤a*(q:ℝ)⁻¹ by simpa [frac,div_eq_mul_inv] using h0) (inv_pos.mpr p))
  have aq : a≤q:=by
    exact_mod_cast (show (a:ℝ)≤q by simpa using (div_le_iff₀ p).mp h1)
  have ca : (a.toNat:ℤ)=a:=Int.toNat_of_nonneg a0
  refine aJ.mpr ⟨q,hq,hp,a.toNat,by omega,?_⟩
  unfold cN
  congr 1
  exact_mod_cast ca
theorem jM {a : ℤ} {q : ℕ} (hq : 0<q)
    (h : IsCoprime a (q:ℤ)) :
    (cN a q).num=a /\ (cN a q).den=q:=by
  have hc:=Int.isCoprime_iff_nat_coprime.mp h
  have hp : (0:ℤ)<q:=by exact_mod_cast hq
  constructor
  · simpa [cN] using Rat.num_div_eq_of_coprime hp hc
  · have e : ((cN a q).den : ℤ) = q:=by simpa [cN] using Rat.den_div_eq_of_coprime hp hc
    exact_mod_cast e
theorem Order.consecutive_gap {P : ℕ} (o : Order P) {i : ℕ} (hi : i<o.last) :
    ∃ g : FareyGap P,g.a=(o.center i).num /\ g.q=(o.center i).den /\
      g.b=(o.center (i+1)).num /\ g.r=(o.center (i+1)).den:=by
  let l:=o.center i
  let r:=o.center (i+1)
  let x:=((l:ℝ)+(r:ℝ))/2
  have hp : 0<P:=by
    obtain ⟨q,hq,hle,_⟩:=aJ.mp (o.bounded 0)
    omega
  have lr : (l:ℝ)<(r:ℝ):=by exact_mod_cast o.strict (Nat.lt_succ_self i) hi
  have lx : (l:ℝ)<x:=by dsimp [x]; linarith
  have xr : x<(r:ℝ):=by dsimp [x]; linarith
  have l0 : (0:ℝ)≤l:=by exact_mod_cast (aN (o.bounded i)).1
  have r1 : (r:ℝ)≤1:=by exact_mod_cast (aN (o.bounded (i+1))).2
  obtain ⟨g,ga,gl,gr,gb⟩:=mw hp (show x ∈ Set.Icc 0 1 from ⟨l0.trans lx.le,xr.le.trans r1⟩)
  let A:=cN g.a g.q
  let B:=cN g.b g.r
  have am : A ∈ bf P:=lN g.hq g.q_le ga (gl.trans (gr.trans gb))
  have bm : B ∈ bf P:=lN g.hr g.r_le (ga.trans (gl.trans gr)) gb
  rw [lU] at gl
  rw [lU] at gr
  change (A:ℝ)≤x at gl
  change x≤(B:ℝ) at gr
  have gn (v : ℚ) (hv : v∈bf P) : ¬((A:ℝ)<(v:ℝ) /\ (v:ℝ)<(B:ℝ)):=by
    obtain ⟨d,hd,hp,c,_,rfl⟩:=aJ.mp hv
    simpa [A,B,cN,frac] using g.no_between (c:=(c:ℤ)) hd hp
  have zz (v : ℚ) (hv : v∈bf P) : ¬((l:ℝ)<(v:ℝ) /\ (v:ℝ)<(r:ℝ)):=by
    exact_mod_cast o.no_intermediate hi hv
  have al : (A:ℝ)=(l:ℝ):=by
    apply le_antisymm
    · by_contra! h
      exact zz A am ⟨h,gl.trans_lt xr⟩
    · by_contra! h
      exact gn l (o.bounded _) ⟨h,lx.trans_le gr⟩
  have br : (B:ℝ)=(r:ℝ):=by
    apply le_antisymm
    · by_contra! h
      exact gn r (o.bounded _) ⟨gl.trans_lt xr,h⟩
    · by_contra! h
      exact zz B bm ⟨lx.trans_le gr,h⟩
  have eq1 : A=l:=by exact_mod_cast al
  have eq2 : B=r:=by exact_mod_cast br
  have hA:=jM g.hq (show IsCoprime g.a (g.q:ℤ) from
    ⟨-(g.r:ℤ),g.b,by linear_combination g.det⟩)
  have hB:=jM g.hr (show IsCoprime g.b (g.r:ℤ) from
    ⟨(g.q:ℤ),-g.a,by linear_combination g.det⟩)
  change A.num=g.a /\ A.den=g.q at hA
  change B.num=g.b /\ B.den=g.r at hB
  rw [eq1] at hA
  rw [eq2] at hB
  exact ⟨g,hA.1.symm,hA.2.symm,hB.1.symm,hB.2.symm⟩
theorem Order.exact_offsets {P : ℕ} (o : Order P) {i : ℕ} (hi : i<o.last) :
    let q:=(o.center i).den
    let r:=(o.center (i+1)).den
    o.cut (i+1) - (o.center i:ℝ) = 1 / ((q:ℝ)*(q+r)) /\
    (o.center (i+1):ℝ) - o.cut (i+1) = 1 / ((r:ℝ)*(q+r)):=by
  obtain ⟨g,ha,hq,hb,hr⟩:=o.consecutive_gap hi
  have tQ:=io g.hq g.hr g.det
  rw [ha,hq,hb,hr] at tQ
  rw [o.cut_succ hi,mq]
  simpa [frac,Rat.cast_def,Int.cast_add,Nat.cast_add] using tQ
end OMA.DaviesFarey
end
section
namespace OMA.DaviesFarey
open Finset MeasureTheory
noncomputable def endWidth (P : ℕ) : ℝ:=1/((P:ℝ)+1)
theorem Order.first_cut {P : ℕ} (o : Order P) : o.cut 1=endWidth P:=by
  obtain ⟨g,ha,hq,hb,hr⟩:=o.consecutive_gap o.positive
  have q1 : g.q=1:=by simpa [o.first_eq] using hq
  have rP : g.r=P:=by have hm:=g.maximal; have hu:=g.r_le; omega
  have bC : (o.center 1).den=P:=hr.symm.trans rP
  have eq:=(o.exact_offsets o.positive).1
  simpa [o.first_eq,bC,endWidth,add_comm] using eq
theorem Order.last_cut {P : ℕ} (o : Order P) : (1:ℝ)-o.cut o.last=endWidth P:=by
  let j:=o.last-1
  have hj : j+1=o.last:=by have:=o.positive; dsimp [j]; omega
  have jl : j<o.last:=by omega
  obtain ⟨g,ha,hq,hb,hr⟩:=o.consecutive_gap jl
  have r1 : g.r=1:=by simpa [hj,o.last_eq] using hr
  have qP : g.q=P:=by have hm:=g.maximal; have hu:=g.q_le; omega
  have bC : (o.center j).den=P:=hq.symm.trans qP
  have eq:=(o.exact_offsets jl).2
  simpa [hj,o.last_eq,bC,endWidth,add_comm] using eq
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem Order.periodic_integral {P : ℕ} (o : Order P) {f : ℝ->E}
    (hper : Function.Periodic f 1) (hf : IntervalIntegrable f volume 0 1) :
    (∫ x in (0:ℝ)..1,f x) = (∫ β in -endWidth P..endWidth P,f β) +
    ∑ i ∈ Ioo 0 o.last,∫ β in (o.cut i-(o.center i:ℝ))..(o.cut (i+1)-(o.center i:ℝ)),
      f (β+(o.center i:ℝ)):=by
  let A (i : ℕ):=∫ β in (o.cut i-(o.center i:ℝ))..(o.cut (i+1)-(o.center i:ℝ)),
      f (β+(o.center i:ℝ))
  have z : A 0=∫ β in (0:ℝ)..endWidth P,f β:=by simp [A,o.first_cut]
  have top : A o.last=∫ β in -endWidth P..(0:ℝ),f β:=by
    have neg : o.cut o.last - 1 = -endWidth P:=by linarith [o.last_cut]
    have oH : ∀ β,f (β+1)=f β:=hper
    simp only [A,o.last_eq,Rat.cast_one,o.cut_end,sub_self,neg,oH]
  have aI (a b : ℝ):=hper.intervalIntegrable₀ (by norm_num : (1:ℝ)≠0) hf a b
  have sZ:=intervalIntegral.integral_add_adjacent_intervals
    (aI (-endWidth P) 0) (aI 0 (endWidth P))
  have inner : Ico 1 o.last = Ioo 0 o.last:=by ext i; simp only [mem_Ico,mem_Ioo]; omega
  have mid : ∑ i ∈ range o.last,A i = A 0 + ∑ i ∈ Ioo 0 o.last,A i:=by
    rw [← Nat.Ico_zero_eq_range,Finset.sum_eq_sum_Ico_succ_bot o.positive,inner]
  calc
    _ = ∑ i ∈ range (o.last+1),A i:=o.integral_eq_sum hf
    _ = A 0 + (∑ i ∈ Ioo 0 o.last,A i) + A o.last:=by rw [sum_range_succ,mid]
    _ = _:=by rw [z,top,← sZ]; abel
end OMA.DaviesFarey
end
section
namespace OMA.DaviesFarey
def aD (x : ℚ) : (Zm x.den)ˣ:=ZMod.unitOfCoprime x.num.natAbs x.reduced
theorem fw {x : ℚ} (h : 0≤x) : (aD x:Zm x.den)=(x.num : Zm x.den):=by
  have hn:=Int.natAbs_of_nonneg (Rat.num_nonneg.mpr h)
  rw [aD,ZMod.coe_unitOfCoprime,← Int.cast_natCast,hn]
noncomputable def sideWidth (P : ℕ) (x : ℚ) (left : Bool) : ℝ:=
  mediantRadius x.den (ae P (ah left (aD x)))
theorem Order.neighbor_dens {P : ℕ} (o : Order P) {i : ℕ} (hi : i<o.last) :
    let x:=o.center i
    let y:=o.center (i+1)
    ae P (ah false (aD x)) = y.den /\
    ae P (ah true (aD y)) = x.den:=by
  obtain ⟨g,ha,hq,hb,hr⟩:=o.consecutive_gap hi
  let x:=o.center i
  let y:=o.center (i+1)
  have xs : x.den ≤ P:=hq ▸ g.q_le
  have ys : y.den ≤ P:=hr ▸ g.r_le
  have big : P < x.den+y.den:=by simpa only [hq,hr] using g.maximal
  have xp:=x.den_pos
  have yp:=y.den_pos
  have e : y.num*(x.den:ℤ)-x.num*y.den=1:=by simpa only [ha,hb,hq,hr] using g.det
  have lr:=congrArg (Int.castRingHom (Zm x.den)) e
  simp only [map_sub,map_mul,map_natCast,map_one,ZMod.natCast_self,mul_zero,zero_sub] at lr
  have rl:=congrArg (Int.castRingHom (Zm y.den)) e
  simp only [map_sub,map_mul,map_natCast,map_one,ZMod.natCast_self,mul_zero,sub_zero] at rl
  have xx : 0≤x:=(aN (o.bounded i)).1
  have yy : 0≤y:=(aN (o.bounded (i+1))).1
  constructor
  · apply cQ xs _ (by omega) ys
    apply (aD x).mulLeft_bijective.injective
    change (aD x : Zm x.den) * (y.den : Zm x.den) =
      (aD x : Zm x.den) * ah false (aD x)
    rw [bZ,fw xx]
    exact neg_eq_iff_eq_neg.mp lr
  · apply cQ ys _ (by omega) xs
    apply (aD y).mulLeft_bijective.injective
    change (aD y : Zm y.den) * (x.den : Zm y.den) =
      (aD y : Zm y.den) * ah true (aD y)
    rw [bZ,fw yy]
    exact rl
theorem Order.interior_limits {P : ℕ} (o : Order P) {i : ℕ} (h0 : 0 < i) (hP : i < o.last) :
    o.cut i-(o.center i:ℝ) = -sideWidth P (o.center i) true /\
    o.cut (i+1)-(o.center i:ℝ) = sideWidth P (o.center i) false:=by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero h0.ne'
  have hl : j<o.last:=by omega
  have L:=(o.exact_offsets hl).2
  have R:=(o.exact_offsets hP).1
  constructor
  · unfold sideWidth mediantRadius
    rw [(o.neighbor_dens hl).2,add_comm ((o.center (j+1)).den:ℝ)]
    linarith
  · unfold sideWidth mediantRadius
    rw [(o.neighbor_dens hP).1]
    exact R
end OMA.DaviesFarey
end
section
namespace OMA.DaviesFarey
open Finset
abbrev el (P : ℕ):=↥(Icc 2 P)
instance {P : ℕ} (q : el P) : NeZero q.val:=
  ⟨by have h:=(mem_Icc.mp q.property).1; omega⟩
abbrev lI (P : ℕ):=(q : el P) × (Zm q.val)ˣ
abbrev gc (P : ℕ):=↥((bf P).filter (fun x=>0<x /\ x<1))
def bh {P : ℕ} (q : el P) (u : (Zm q.val)ˣ) : ℚ:=
  ⟨Int.ofNat (u : Zm q.val).val,q.val,NeZero.ne _,ZMod.val_coe_unit_coprime u⟩
theorem bX {P : ℕ} (q : el P) (u : (Zm q.val)ˣ) :
    bh q u = ((u : Zm q.val).val : ℚ)/(q.val:ℚ):=by
  calc
    _ = ((bh q u).num:ℚ)/(bh q u).den:=(Rat.num_div_den _).symm
    _ = _:=by
      exact congrArg (fun z : ℚ=>z/(q.val:ℚ)) (Int.cast_natCast (R:=ℚ) (u:Zm q.val).val)
@[simp] theorem unitCenter_unit {P : ℕ} (q : el P) (u : (Zm q.val)ˣ) :
    ZMod.unitOfCoprime (bh q u).num.natAbs (bh q u).reduced = u:=
  Units.ext (ZMod.natCast_zmod_val _)
def kZ {P : ℕ} (v : lI P) : gc P:=by
  let q:=v.1
  let u:=v.2
  let a:=(u : Zm q.val).val
  have qa:=mem_Icc.mp q.property
  have aq : a<q.val:=ZMod.val_lt _
  have az : 0<a:=by
    have H:=ZMod.val_coe_unit_coprime u
    change a.Coprime q.val at H
    by_contra! h
    rw [Nat.le_zero.mp h,Nat.coprime_zero_left] at H
    omega
  have qp : (0:ℚ)<q.val:=by exact_mod_cast (by omega : 0<q.val)
  refine ⟨bh q u,mem_filter.mpr ⟨?_,?_,?_⟩⟩
  · exact aJ.mpr ⟨q.val,by omega,qa.2,a,aq.le,(bX q u).symm⟩
  · rw [bX]
    exact div_pos (by exact_mod_cast az) qp
  · rw [bX,div_lt_one qp]
    exact_mod_cast aq
theorem jv {P : ℕ} : Function.Injective (kZ (P:=P)):=by
  rintro ⟨⟨q,hq⟩,u⟩ ⟨⟨r,hr⟩,v⟩ h
  have eq:=congrArg Subtype.val h
  have den : q=r:=congrArg Rat.den eq
  subst r
  let : NeZero q:=⟨by have h:=(mem_Icc.mp hq).1; omega⟩
  have num : (((u:Zm q).val):ℤ)=(v:Zm q).val:=congrArg Rat.num eq
  have uv : u=v:=Units.ext (ZMod.val_injective q (by exact_mod_cast num))
  subst v
  rfl
theorem lE {P : ℕ} {x : ℚ} (hx : x∈bf P) : x.den ≤ P:=by
  obtain ⟨d,hd,hdP,a,_,rfl⟩:=aJ.mp hx
  have D:=Rat.den_dvd (a:ℤ) (d:ℤ)
  rw [Rat.divInt_eq_div,Int.cast_natCast,Int.cast_natCast] at D
  exact (Nat.le_of_dvd hd (Int.natCast_dvd_natCast.mp D)).trans hdP
theorem iO {P : ℕ} : Function.Surjective (kZ (P:=P)):=by
  rintro ⟨x,hx⟩
  obtain ⟨mem,lo,hi⟩:=mem_filter.mp hx
  have xpos : 0<x.num:=Rat.num_pos.mpr lo
  have xden : (0:ℚ) < x.den:=by exact_mod_cast x.den_pos
  have bC : x.num<(x.den:ℤ):=by
    have H : (x.num:ℚ)/(x.den:ℚ) < 1:=by simpa only [Rat.num_div_den] using hi
    exact_mod_cast (div_lt_one xden).mp H
  have absx : (x.num.natAbs:ℤ)=x.num:=Int.natAbs_of_nonneg xpos.le
  have aq : x.num.natAbs<x.den:=by exact_mod_cast (absx.trans_lt bC)
  let q : el P:=⟨x.den,mem_Icc.mpr ⟨by omega,lE mem⟩⟩
  let u : (Zm q.val)ˣ:=ZMod.unitOfCoprime x.num.natAbs x.reduced
  refine ⟨⟨q,u⟩,Subtype.ext ?_⟩
  change bh q u=x
  apply Rat.ext
  · change ((ZMod.unitOfCoprime x.num.natAbs x.reduced : Zm x.den).val:ℤ) = x.num
    rw [ZMod.coe_unitOfCoprime,ZMod.val_natCast_of_lt aq,absx]
  · rfl
noncomputable def unitValues (P : ℕ) : lI P ≃ gc P:=
  Equiv.ofBijective kZ ⟨jv,iO⟩
abbrev kw {P : ℕ} (o : Order P):=↥(Ioo 0 o.last)
def Order.innerValue {P : ℕ} (o : Order P) (i : kw o) : gc P:=
  ⟨o.center i.val,by
    obtain ⟨hi,hj⟩:=mem_Ioo.mp i.property
    exact mem_filter.mpr ⟨o.bounded _,o.first_eq ▸ o.strict hi hj.le,
      o.last_eq ▸ o.strict hj le_rfl⟩⟩
theorem Order.innerValue_bijective {P : ℕ} (o : Order P) :
    Function.Bijective o.innerValue:=by
  constructor
  · intro a b eq
    have he : o.center a.val = o.center b.val:=congrArg Subtype.val eq
    apply Subtype.ext
    rcases lt_trichotomy a.val b.val with hl|heq|hr
    · exact False.elim ((o.strict hl (mem_Ioo.mp b.property).2.le).ne he)
    · exact heq
    · exact False.elim ((o.strict hr (mem_Ioo.mp a.property).2.le).ne he.symm)
  · rintro ⟨x,hx⟩
    obtain ⟨hm,hl,hr⟩:=mem_filter.mp hx
    obtain ⟨i,hi,ei⟩:=o.exhaustive x hm
    have nz : i≠0:=by rintro rfl; rw [o.first_eq] at ei; linarith
    have ne : i≠o.last:=by rintro rfl; rw [o.last_eq] at ei; linarith
    exact ⟨⟨i,mem_Ioo.mpr ⟨Nat.pos_of_ne_zero nz,lt_of_le_of_ne hi ne⟩⟩,Subtype.ext ei⟩
noncomputable def Order.interiorUnits {P : ℕ} (o : Order P) : kw o ≃ lI P:=
  (Equiv.ofBijective o.innerValue o.innerValue_bijective).trans (unitValues P).symm
theorem Order.interiorUnits_center {P : ℕ} (o : Order P) (i : kw o) :
    bh (o.interiorUnits i).1 (o.interiorUnits i).2 = o.center i.val:=by
  have eq:=(unitValues P).apply_symm_apply (o.innerValue i)
  exact congrArg Subtype.val eq
theorem Order.sum_interior_units {P : ℕ} (o : Order P) {E : Type*} [AddCommMonoid E] (f : ℚ→E) :
    ∑ i ∈ Ioo 0 o.last,f (o.center i) = ∑ q : el P,∑ u : (Zm q.val)ˣ,f (bh q u):=by
  classical
  rw [← Finset.sum_attach (f:=fun i=>f (o.center i)),← Fintype.sum_sigma']
  exact Fintype.sum_equiv o.interiorUnits _ _ (fun i=>congrArg f (o.interiorUnits_center i).symm)
end OMA.DaviesFarey
end
section
namespace OMA.DaviesFarey
open Finset MeasureTheory
abbrev jq (P : ℕ):=↥(Icc 1 P)
instance {P : ℕ} (q : jq P) : NeZero q.val:=
  ⟨by have h:=(mem_Icc.mp q.property).1; omega⟩
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable def ratCell (P : ℕ) (f : ℝ→E) (x : ℚ) : E:=
  ∫ β in -sideWidth P x true..sideWidth P x false,f (β+(x:ℝ))
noncomputable def unitDenTerm (P : ℕ) (f : ℝ→E) (q : ℕ) : E:=
  if hz : q=0 then 0 else
    letI : NeZero q:=⟨hz⟩
    ∑ a : (Zm q)ˣ,∫ β in (cellLeft P a)..(cellRight P a),f (β+((a:Zm q).val:ℝ)/q)
theorem eo {q : ℕ} [NeZero q] (P : ℕ) (f : ℝ→E) :
    unitDenTerm P f q =
    ∑ a : (Zm q)ˣ,∫ β in (cellLeft P a)..(cellRight P a),f (β+((a:Zm q).val:ℝ)/q):=by
  simp only [unitDenTerm,NeZero.ne q,↓reduceDIte]
theorem lW (P : ℕ) (f : ℝ→E) :
    unitDenTerm P f 1 = ∫ β in -endWidth P..endWidth P,f β:=by
  rw [eo]
  let : Unique (Zm 1)ˣ:=Unique.mk' _
  rw [Fintype.sum_unique]
  have hv : ((default : (Zm 1)ˣ) : Zm 1).val=0:=by have:=ZMod.val_lt ((default : (Zm 1)ˣ) : Zm 1); omega
  rw [hv]
  simp [cellLeft,cellRight,mo,mediantRadius,endWidth,add_comm]
theorem nZ {P : ℕ} (q : el P) (a : (Zm q.val)ˣ) (f : ℝ→E) :
    ratCell P f (bh q a) =
    ∫ β in (cellLeft P a)..(cellRight P a),f (β+((a:Zm q.val).val:ℝ)/q.val):=by
  have left : -sideWidth P (bh q a) true=cellLeft P a:=by
    simp only [sideWidth,cellLeft,aD,unitCenter_unit]
    rfl
  have right : sideWidth P (bh q a) false=cellRight P a:=by
    simp only [sideWidth,cellRight,aD,unitCenter_unit]
    rfl
  rw [ratCell,left,right,bX]
  push_cast
  rfl
theorem jA (P : ℕ) (hP : 0<P) {f : ℝ→E}
    (hper : Function.Periodic f 1) (hf : IntervalIntegrable f volume 0 1) :
    (∫ x in (0:ℝ)..1,f x) =
      ∑ q : jq P,∑ a : (Zm q.val)ˣ,∫ β in (cellLeft P a)..(cellRight P a),
        f (β+((a:Zm q.val).val:ℝ)/q.val):=by
  let o:=order P hP
  have pA : (∑ i ∈ Ioo 0 o.last,∫ β in (o.cut i-(o.center i:ℝ))..(o.cut (i+1)-(o.center i:ℝ)),
      f (β+(o.center i:ℝ))) = ∑ i ∈ Ioo 0 o.last,ratCell P f (o.center i):=by
    apply sum_congr rfl
    intro i hi
    obtain ⟨lo,high⟩:=mem_Ioo.mp hi
    obtain ⟨L,R⟩:=o.interior_limits lo high
    rw [ratCell,L,R]
  have qL : (∑ i ∈ Ioo 0 o.last,ratCell P f (o.center i)) =
      ∑ q ∈ Icc 2 P,unitDenTerm P f q:=by
    rw [o.sum_interior_units,← Finset.sum_coe_sort (Icc 2 P) (unitDenTerm P f)]
    apply sum_congr rfl
    intro q _
    rw [eo]
    exact sum_congr rfl (fun a _=>nZ q a f)
  have fin : Icc 1 P = insert 1 (Icc 2 P):=by ext q; simp only [mem_Icc,mem_insert]; omega
  have sep : (∑ q ∈ Icc 1 P,unitDenTerm P f q) =
      unitDenTerm P f 1 + ∑ q ∈ Icc 2 P,unitDenTerm P f q:=by rw [fin,sum_insert (by simp)]
  calc
    _ = (∫ β in -endWidth P..endWidth P,f β) + _:=o.periodic_integral hper hf
    _ = ∑ q ∈ Icc 1 P,unitDenTerm P f q:=by rw [pA,qL,sep,lW]
    _ = _:=by
      rw [← Finset.sum_coe_sort (Icc 1 P) (unitDenTerm P f)]
      exact sum_congr rfl (fun q _=>eo P f)
end OMA.DaviesFarey
end
section
namespace OMA.DaviesFarey
open Finset MeasureTheory
noncomputable def groupedIntegrand (P q : ℕ) [NeZero q] (f : ℝ->ℂ) (β : ℝ) : ℂ:=
  ∑ a : (Zm q)ˣ,cellWeight P β a * f (β+((a:Zm q).val:ℝ)/q)
noncomputable def groupedTerm (P q : ℕ) (f : ℝ->ℂ) : ℂ:=
  if h : q = 0 then 0 else
    letI : NeZero q:=⟨h⟩
    ∫ β in (-commonRadius P q)..(commonRadius P q),groupedIntegrand P q f β
theorem jc {q : ℕ} [NeZero q] (P : ℕ) (f : ℝ->ℂ) :
    groupedTerm P q f =
      ∫ β in (-commonRadius P q)..(commonRadius P q),groupedIntegrand P q f β:=by
  simp only [groupedTerm,NeZero.ne q,↓reduceDIte]
theorem ft {P q : ℕ} [NeZero q] (hq : q ≤ P) {f : ℝ->ℂ} (hf : Continuous f) :
    (∑ a : (Zm q)ˣ,∫ β in (cellLeft P a)..(cellRight P a),
      f (β+((a:Zm q).val:ℝ)/q)) = groupedTerm P q f:=by
  rw [jc]
  exact km hq _ (fun _=>hf.comp (continuous_id.add continuous_const))
theorem groupedIntegrand_integrable {P q : ℕ} [NeZero q] (hq : q ≤ P) {f : ℝ->ℂ}
    (hf : Continuous f) : IntervalIntegrable (groupedIntegrand P q f) volume
      (-commonRadius P q) (commonRadius P q):=by
  let F:=fun a : (Zm q)ˣ=>fun β : ℝ=>cellWeight P β a *
    f (β+((a:Zm q).val:ℝ)/q)
  have ow (a : (Zm q)ˣ) : IntervalIntegrable (F a) volume
      (-commonRadius P q) (commonRadius P q):=
    cG hq a (hf.comp (continuous_id.add continuous_const))
  have eq : groupedIntegrand P q f = ∑ a,F a:=by
    funext β
    simp [groupedIntegrand,F]
  rw [eq]
  exact IntervalIntegrable.sum Finset.univ (fun a _=>ow a)
end OMA.DaviesFarey
end
section
namespace OMA.DaviesFarey
open MeasureTheory Finset
theorem fq (P : ℕ) (hP : 0<P) {f : ℝ->ℂ}
    (hper : Function.Periodic f 1) (hf : Continuous f) :
    (∫ x in (0:ℝ)..1,f x) = ∑ q ∈ Finset.Icc 1 P,groupedTerm P q f:=by
  rw [jA P hP hper (hf.intervalIntegrable 0 1)]
  calc
    _ = ∑ q : jq P,groupedTerm P q.val f:=by
      apply Finset.sum_congr rfl
      intro q _
      exact ft (Finset.mem_Icc.mp q.property).2 hf
    _ = _:=Finset.sum_coe_sort (Finset.Icc 1 P) (fun q=>groupedTerm P q f)
end OMA.DaviesFarey
end
section
namespace OMA.DaviesAssembly
open Finset MeasureTheory OMA.DaviesFarey
theorem fZ : du:=by
  obtain ⟨K,hK,cE⟩:=kA
  refine ⟨K,hK,?_⟩
  intro p hp _ θ
  let f:=shellIntegrand p θ
  refine ⟨fun q=>groupedTerm p q f,fq p hp.pos
    (gj p θ) (fo hp.pos θ),?_⟩
  intro q hq
  obtain ⟨hq0,hqp⟩:=Finset.mem_Icc.mp hq
  let : NeZero q:=⟨by omega⟩
  change ‖groupedTerm p q f‖/(p:ℝ)^2 ≤ _
  rw [jc (q:=q) p f]
  exact cE p q hp.pos hqp θ
theorem registered_four_square_minor :
    OMA.DaviesDirectRotation.H1:=
  dV fZ
end OMA.DaviesAssembly
end
end
theorem bc : OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H3_R1.H2:=
  _root_.OMACombCase2.OMA.DaviesDirectRotation.main _root_.OMACombCase2.OMA.DaviesAssembly.registered_four_square_minor
    _root_.OMACombCase2.Davies704ShellR2.Child.uniform_shell_cubature
end OMACombCase2
theorem OMA.solution : OMA.R_Erdos704_erdos_704_variants_davies_lower_R1.H3:=
  OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H3_R1.main OMACombCase1.bd OMACombCase2.bc
