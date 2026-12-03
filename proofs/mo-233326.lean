import OMAStatements.S_mo_233326

noncomputable section

namespace TwistAction

open OMA.S_mo_233326 Set MeasureTheory Filter
open scoped Interval Topology

lemma coord (A : State →L[ℝ] ℝ) (u v : ℝ) : A (u,v) = u*A (1,0) + v*A (0,1) := by
  have h : (u,v) = u • ((1,0) : State) + v • ((0,1) : State) := by ext <;> simp
  rw [h, map_add, map_smul, map_smul]
  rfl

lemma affine (x d s : ℝ) : HasDerivAt (fun r : ℝ => x+r*d) d s := by
  have h : HasDerivAt (fun r : ℝ => r*d) d s := by
    simpa only [one_mul,id_eq] using (hasDerivAt_id s).mul_const d
  exact h.const_add x

lemma affinePair (x y u v s : ℝ) :
    HasDerivAt (fun r : ℝ => (x+r*u,y+r*v)) (u,v) s :=
  (affine x u s).prodMk (affine y v s)

lemma integralDiff {G D : ℝ → ℝ → ℝ}
    (hG : Continuous (fun w : ℝ × ℝ => G w.1 w.2))
    (hD : Continuous (fun w : ℝ × ℝ => D w.1 w.2))
    (hd : ∀ s t, HasDerivAt (fun r => G r t) (D s t) s) :
    HasDerivAt (fun s => ∫ t in (0:ℝ)..1, G s t) (∫ t in (0:ℝ)..1, D 0 t) 0 := by
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image
    (K := (Icc (-1:ℝ) 1) ×ˢ Icc (0:ℝ) 1) hD.norm.continuousOn
  have cg (s : ℝ) : Continuous (G s) := hG.comp (continuous_const.prodMk continuous_id)
  have cd (s : ℝ) : Continuous (D s) := hD.comp (continuous_const.prodMk continuous_id)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Icc (-1:ℝ) 1) (bound := fun _ => B) (Icc_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall fun s => (cg s).aestronglyMeasurable)
    ((cg 0).intervalIntegrable ..) (cd 0).aestronglyMeasurable
    (ae_of_all _ fun t ht s hs => ?_) (intervalIntegrable_const) (ae_of_all _ fun t _ s _ => hd s t)).2
  rw [uIoc_of_le zero_le_one] at ht
  exact hB ⟨(s,t), ⟨hs, ht.1.le, ht.2⟩, rfl⟩

lemma variation {L : ℝ → State → ℝ} (reg : Regular L) (el : StraightExtremals L)
    (x d u v : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ t in (0:ℝ)..1,
      L t (x+t*d+s*(u+t*(v-u)),d+s*(v-u)))
      (v*vSlope L 1 (x+d,d) - u*vSlope L 0 (x,d)) 0 := by
  let path (s t : ℝ) : State := (x+t*d+s*(u+t*(v-u)), d+s*(v-u))
  let varDir (t : ℝ) : State := (u+t*(v-u),v-u)
  let G (s t : ℝ) := L t (path s t)
  let D (s t : ℝ) := fderiv ℝ (L t) (path s t) (varDir t)
  have hpath : Continuous (fun w : ℝ × ℝ => (w.2,path w.1 w.2)) := by dsimp [path]; fun_prop
  have hG : Continuous (fun w : ℝ × ℝ => G w.1 w.2) := reg.1.comp hpath
  have hD : Continuous (fun w : ℝ × ℝ => D w.1 w.2) := by
    apply (reg.2.2.comp hpath).clm_apply
    dsimp [varDir]
    fun_prop
  have hd (s t : ℝ) : HasDerivAt (fun r => G r t) (D s t) s :=
    ((reg.2.1 t (path s t)).hasFDerivAt).comp_hasDerivAt s
      (affinePair (x+t*d) d (u+t*(v-u)) (v-u) s)
  have hi := integralDiff hG hD hd
  let A (t : ℝ) := (u+t*(v-u))*vSlope L t (x+t*d,d)
  have diff (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivWithinAt A (D 0 t) (Icc 0 1) t := by
    have h := (affine u (v-u) t).hasDerivWithinAt.mul (el x d t ht)
    have val : D 0 t = (v-u)*vSlope L t (x+t*d,d) + (u+t*(v-u))*qSlope L t (x+t*d,d) := by
      simp only [D,path,varDir,zero_mul,add_zero]
      rw [coord]
      unfold qSlope vSlope
      ring
    rw [val]
    exact h
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := A) (f' := D 0)
    zero_le_one (fun t ht => (diff t ht).continuousWithinAt)
    (fun t ht => (diff t (mem_Icc_of_Ioo ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    ((hD.comp (continuous_const.prodMk continuous_id)).intervalIntegrable ..)
  rw [hft] at hi
  simpa [A,G,path] using hi

lemma actionSlope {L : ℝ → State → ℝ} {S : State → ℝ}
    (reg : Regular L) (el : StraightExtremals L)
    (act : ∀ x X : ℝ, S (x,X) = ∫ t in (0:ℝ)..1, L t (x+t*(X-x),X-x))
    (x X u v : ℝ) :
    HasDerivAt (fun s : ℝ => S (x+s*u,X+s*v))
      (v*vSlope L 1 (X,X-x) - u*vSlope L 0 (x,X-x)) 0 := by
  have h := variation reg el x (X-x) u v
  rw [show x + (X-x) = X by ring] at h
  convert h using 1
  funext s
  rw [act]
  apply intervalIntegral.integral_congr
  intro t _
  congr 2 <;> ring

lemma along {K : State → ℝ} {x y : ℝ} (h : DifferentiableAt ℝ K (x,y)) (a b : ℝ) :
    HasDerivAt (fun s : ℝ => K (x+s*a,y+s*b)) (fderiv ℝ K (x,y) (a,b)) 0 := by
  have h0 : (x + 0*a,y + 0*b) = (x,y) := by simp
  have hd := (h0.symm ▸ h : DifferentiableAt ℝ K (x+0*a,y+0*b)).hasFDerivAt.comp_hasDerivAt 0
    (affinePair x y a b 0)
  simpa [Function.comp_def] using hd

lemma hamiltonSlope {L V : ℝ → State → ℝ} (reg : Regular L) (leg : InverseLegendre L V)
    (t q p a b : ℝ) :
    fderiv ℝ (hamiltonian L V t) (q,p) (a,b) =
      b*V t (q,p) - a*qSlope L t (q,V t (q,p)) := by
  have hv := leg.1 t (q,p)
  have hl := reg.2.1 t (q,V t (q,p))
  have hh : DifferentiableAt ℝ (hamiltonian L V t) (q,p) := by
    have hp : DifferentiableAt ℝ (fun z : State => (z.1,V t z)) (q,p) :=
      differentiableAt_fst.prodMk hv
    exact (differentiableAt_snd.mul hv).sub (hl.comp (q,p) hp)
  have dv := along hv a b
  let c := fderiv ℝ (V t) (q,p) (a,b)
  have dl : HasDerivAt (fun s : ℝ => L t (q+s*a,V t (q+s*a,p+s*b)))
      (fderiv ℝ (L t) (q,V t (q,p)) (a,c)) 0 := by
    have at0 : DifferentiableAt ℝ (L t) (q+0*a,V t (q+0*a,p+0*b)) := by simpa using hl
    simpa [c,Function.comp_def] using at0.hasFDerivAt.comp_hasDerivAt 0 ((affine q a 0).prodMk dv)
  have dh := ((affine p b 0).mul dv).sub dl
  have he := (along hh a b).unique dh
  change fderiv ℝ (hamiltonian L V t) (q,p) (a,b) =
    b*V t (q+0*a,p+0*b) + (p+0*b)*c - fderiv ℝ (L t) (q,V t (q,p)) (a,c) at he
  simp only [zero_mul,add_zero] at he
  rw [he,coord]
  change b*V t (q,p)+p*c - (a*qSlope L t (q,V t (q,p)) + c*vSlope L t (q,V t (q,p))) = _
  rw [leg.2.2]
  ring

lemma pathFlows {F : State → State} {S : State → ℝ} {L V : ℝ → State → ℝ}
    (gen : Generates S F) (reg : Regular L) (leg : InverseLegendre L V)
    (el : StraightExtremals L)
    (act : ∀ x X : ℝ, S (x,X) = ∫ t in (0:ℝ)..1, L t (x+t*(X-x),X-x))
    (z : State) : FlowsTo (hamiltonian L V) z (F z) := by
  let x := z.1
  let X := (F z).1
  let d := X-x
  let q := fun t : ℝ => x+t*d
  let p := fun t : ℝ => vSlope L t (q t,d)
  have hx : x+d = X := by dsimp [d]; ring
  have h0 : vSlope L 0 (x,d) = z.2 := by
    have h := (actionSlope reg el act x X 1 0).unique (gen.2 z 1 0)
    simpa [d] using h
  have h1 : vSlope L 1 (X,d) = (F z).2 := by
    have h := (actionSlope reg el act x X 0 1).unique (gen.2 z 0 1)
    simpa [d] using h
  refine ⟨q,p,?_,?_,?_⟩
  · apply Prod.ext
    · simp [q,x]
    · simpa [p,q] using h0
  · apply Prod.ext
    · simpa [q] using hx
    · simpa [p,q,hx] using h1
  · intro t ht
    have hv : V t (q t,p t) = d := leg.2.1 t (q t) d
    have dp : vSlope (hamiltonian L V) t (q t,p t) = d := by
      simpa [vSlope,hv] using hamiltonSlope reg leg t (q t) (p t) 0 1
    have dq : -qSlope (hamiltonian L V) t (q t,p t) = qSlope L t (q t,d) := by
      simpa [qSlope,hv] using congrArg Neg.neg (hamiltonSlope reg leg t (q t) (p t) 1 0)
    rw [dp,dq]
    exact ⟨(affine x d t).hasDerivWithinAt,el x d t ht⟩

end TwistAction

end

theorem OMA.solution : type_of% @OMA.S_mo_233326.main := by
  intro F Φ S L V _ gen reg leg el act flow
  funext z
  exact (flow z (F z)).mp (TwistAction.pathFlows gen reg leg el act z)
