import OMAStatements.S_mo_56428
namespace MO56428
open OMA.S_mo_56428 MvPowerSeries
variable {d q : ℕ} {K L k : Type*} [Field K] [Field L] [Field k] [Algebra K L] [Algebra L k] [Fintype K] [Fintype L]
variable {hd : 0 < d} {f : Coordinates d k}

def OrderFormula (A : integralOrder K L) (c : Fin d → ℕ → L) : Prop :=
  ∀ m x, (PowerSeries.coeff m A.val) x = ∑ j : Fin d, if j.val = 0 then c j m*x else if m=0 then 0 else c j (m-1)*x^(Fintype.card K^((d-j.val)%d))
def weights (c : Fin d → ℕ → L) (m : ℕ) (j : Fin d) := if j.val=0 then c j m else if m=0 then 0 else c j (m-1)
lemma orderBasis (hd : 0 < d) (hc : Fintype.card L = Fintype.card K ^ d) :
    ∃ b : Module.Basis (Fin d) L (Module.End K L), ∀ j x, b j x = x ^ (Fintype.card K ^ ((d - j.val) % d)) := by
  classical
  have hr : Module.finrank K L = d := Nat.pow_right_injective (Fintype.one_lt_card (α := K)) ((Module.card_eq_pow_finrank (K := K) (V := L)).symm.trans hc)
  let : NeZero d := ⟨hd.ne'⟩
  let t : Fin d → Fin (Module.finrank K L) := fun j => Fin.cast hr.symm (-j)
  let F := FiniteField.frobeniusAlgHom K L
  let v := fun j : Fin d => (F ^ (t j).val).toLinearMap
  have ht : Function.Injective t := (Fin.cast_injective _).comp neg_injective
  have hv : LinearIndependent L v := (linearIndependent_algHom_toLinearMap K L L).comp _ ((FiniteField.bijective_frobeniusAlgHom_pow K L).injective.comp ht)
  have hdim : Fintype.card (Fin d) = Module.finrank L (Module.End K L) := by rw [Fintype.card_fin,Module.finrank_linearMap_self,hr]
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hv hdim, ?_⟩
  intro j x; rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  change (F ^ (t j).val) x = x ^ (Fintype.card K ^ (t j).val)
  generalize (t j).val = n
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [pow_succ,AlgHom.mul_apply,ih]; change (x ^ Fintype.card K) ^ _ = _; rw [← pow_mul, pow_succ']
lemma orderFormula_iff (A : integralOrder K L) (c : Fin d → ℕ → L) (b : Module.Basis (Fin d) L (Module.End K L))
    (hb : ∀ j x, b j x = x ^ (Fintype.card K ^ ((d - j.val) % d))) :
    OrderFormula A c ↔ ∀ m j, b.repr (PowerSeries.coeff m A.val) j = weights c m j := by
  have hsum (m : ℕ) (x : L) : (∑ j, weights c m j • b j) x = ∑ j : Fin d,
      if j.val = 0 then c j m * x else if m = 0 then 0 else c j (m - 1) * x ^ (Fintype.card K ^ ((d - j.val) % d)) := by
    rw [LinearMap.sum_apply]; apply Finset.sum_congr rfl; intro j _
    by_cases hj : j.val = 0 <;> by_cases hm : m = 0 <;> simp [weights,hb,hj,hm]
  constructor
  · intro h m j
    have he : PowerSeries.coeff m A.val = ∑ j, weights c m j • b j := by ext x; exact (h m x).trans (hsum m x).symm
    simp [he,map_sum,Finsupp.finsetSum_apply,Finsupp.single_apply]
  · intro h m x; rw [← hsum]; have h' := b.sum_repr (PowerSeries.coeff m A.val); simp_rw [h] at h'; rw [h']
lemma orderExpansion (hd : 0 < d) (hc : Fintype.card L = Fintype.card K ^ d) (A : integralOrder K L) : ∃! c : Fin d → ℕ → L, OrderFormula A c := by
  classical
  obtain ⟨b,hb⟩ := orderBasis hd hc
  let : NeZero d := ⟨hd.ne'⟩
  let v := fun m j => b.repr (PowerSeries.coeff m A.val) j
  let c := fun (j : Fin d) (n : ℕ) => if j = 0 then v n j else v (n+1) j
  have hz (j : Fin d) (hj : j ≠ 0) : v 0 j = 0 := by
    obtain ⟨a,ha⟩ := A.property
    have h0 : PowerSeries.coeff 0 A.val = a • b 0 := by ext x; rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, ← ha]; simp [hb]
    simp [v,h0,hj]
  refine ⟨c,(orderFormula_iff A c b hb).2 ?_,?_⟩
  · intro m j; change v m j = _; by_cases hj : j = 0
    · subst j; simp [weights,c]
    · have hv : j.val ≠ 0 := fun h => hj (Fin.ext h); cases m <;> simp [weights,c,hj,hv,hz j hj]
  · intro c' h; have h' := (orderFormula_iff A c' b hb).1 h; funext j n; by_cases hj : j = 0
    · subst j; simpa [weights,c,v] using (h' n 0).symm
    · have hv : j.val ≠ 0 := fun h => hj (Fin.ext h); simpa [weights,c,hj,hv,v] using (h' (n+1) j).symm
lemma orderBuild (hd : 0 < d) (hc : Fintype.card L = Fintype.card K ^ d) (c : Fin d → ℕ → L) : ∃ A, OrderFormula (K := K) A c := by
  classical
  obtain ⟨b,hb⟩ := orderBasis hd hc
  let : NeZero d := ⟨hd.ne'⟩
  let a := PowerSeries.mk fun m => ∑ j, weights c m j • b j
  have ha : a ∈ integralOrder K L := by
    refine ⟨c 0 0,?_⟩; change _ = PowerSeries.constantCoeff a
    rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_mk]; simp [weights,Fin.val_eq_zero_iff,ite_smul]; ext x; simp [hb]
  refine ⟨⟨a,ha⟩,(orderFormula_iff _ c b hb).2 ?_⟩
  intro m j; simp [a,map_sum,Finsupp.finsetSum_apply,Finsupp.single_apply]

def Shape {σ α : Type*} (F : MvPowerSeries σ k) (v : α → σ →₀ ℕ) (w : α → k) : Prop :=
  (∀ a, coeff (v a) F = w a) ∧ (∀ m, m ∉ Set.range v → coeff m F = 0)
lemma Shape.det {σ α : Type*} {F G : MvPowerSeries σ k} {v : α → σ →₀ ℕ} {w : α → k} (h : Shape F v w) (h' : Shape G v w) : F = G := by
  apply MvPowerSeries.ext; intro m; by_cases hm : m ∈ Set.range v
  · obtain ⟨a,rfl⟩ := hm; exact (h.1 a).trans (h'.1 a).symm
  · exact (h.2 m hm).trans (h'.2 m hm).symm
lemma shapeExist {σ α : Type*} (v : α → σ →₀ ℕ) (hv : Function.Injective v) (w : α → k) : ∃ F, Shape F v w := by
  classical
  refine ⟨fun m => if h : m ∈ Set.range v then w h.choose else 0,?_,?_⟩
  · intro a; have h : v a ∈ Set.range v := ⟨a,rfl⟩; change (if h : _ then _ else _) = _; rw [dif_pos h,hv h.choose_spec]
  · intro m h; change (if h : _ then _ else _) = _; rw [dif_neg h]
lemma shape_subst {σ τ α : Type*} {F : MvPowerSeries σ k} {v : α → σ →₀ ℕ} {w : α → k}
    (hf : Shape F v w) {g : σ → MvPowerSeries τ k} (hg : HasSubst g) {u : α → τ →₀ ℕ} (hu : Function.Injective u)
    (hm : ∀ a, (v a).prod (fun s n => g s ^ n) = monomial (u a) 1) : Shape (subst g F) u w := by
  classical
  constructor
  · intro a; rw [coeff_subst hg,finsum_eq_single _ (v a),hm a,hf.1 a]; simp
    intro m hne; by_cases hv : m ∈ Set.range v
    · obtain ⟨b,rfl⟩ := hv; have hub : u a ≠ u b := fun h => hne (congrArg v (hu h).symm); simp [hm,coeff_monomial,hub]
    · simp [hf.2 m hv]
  · intro m hm'; rw [coeff_subst hg]; apply finsum_eq_zero_of_forall_eq_zero; intro n; by_cases hv : n ∈ Set.range v
    · obtain ⟨b,rfl⟩ := hv; simp [hm,coeff_monomial,show m ≠ u b from fun h => hm' ⟨b,h.symm⟩]
    · simp [hf.2 n hv]
noncomputable abbrev M (q : ℕ) (hd : 0 < d) (i : Fin d) (x : Fin d × ℕ) := coordinateMonomial q hd i x.1 x.2
lemma monInject (hq : 1 < q) (hd : 0 < d) (i : Fin d) : Function.Injective (M q hd i) := by
  let : NeZero d := ⟨hd.ne'⟩
  rintro ⟨j,n⟩ ⟨l,m⟩ h
  obtain ⟨ha,hb⟩ | ⟨hz,_⟩ := (Finsupp.single_eq_single_iff _ _ _ _).mp h
  · have hj : i + j = i + l := ha; obtain rfl := add_left_cancel hj
    have he := Nat.pow_right_injective hq hb; change d * n + _ + _ = d * m + _ + _ at he
    have := Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel (Nat.add_right_cancel he)); simp [this]
  · exact False.elim ((pow_ne_zero _ (by omega : q ≠ 0)) hz)
noncomputable abbrev base (d q : ℕ) (j : Fin d × ℕ) := Finsupp.single j.1 (q^(d*j.2+(d-j.1.val)%d))
abbrev valC (k : Type*) [Field k] [Algebra L k] (c : Fin d → ℕ → L) (a : Fin d × ℕ) := algebraMap L k (c a.1 a.2)
lemma toShape {c : Fin d → ℕ → L} (h : HasCoordinateFormula q hd f c) (i : Fin d) : Shape (f i) (M q hd i) (valC k c) :=
  ⟨fun a => h.1 i a.1 a.2, fun m hm => h.2 i m (fun j n he => hm ⟨(j,n),he.symm⟩)⟩
lemma ofShape {c : Fin d → ℕ → L} (h : ∀ i, Shape (f i) (M q hd i) (valC k c)) : HasCoordinateFormula q hd f c :=
  ⟨fun i j n => (h i).1 ⟨j,n⟩,fun i m h' => (h i).2 m (fun ⟨j,hj⟩ => h' j.1 j.2 hj.symm)⟩
lemma coordSeries (hq : 1 < q) (hd : 0 < d) (c : Fin d → ℕ → L) : ∃! f : Coordinates d k, HasCoordinateFormula q hd f c := by
  choose g hg using fun i => shapeExist _ (monInject hq hd i) (valC k c)
  exact ⟨g,ofShape hg,fun f hf => funext fun i => (toShape hf i).det (hg i)⟩
lemma eval_additive (hf : IsEndomorphism (L := L) q hd f) (i : Fin d) {τ : Type*} (a b : Fin d → MvPowerSeries τ k)
    (ha : ∀ j, constantCoeff (a j) = 0) (hb : ∀ j, constantCoeff (b j) = 0) : subst (a+b) (f i) = subst a (f i) + subst b (f i) := by
  let u : Fin d ⊕ Fin d → MvPowerSeries τ k := Sum.elim a b
  have hu : HasSubst u := hasSubst_of_constantCoeff_zero (by rintro (j|j); exact ha j; exact hb j)
  let x := fun j : Fin d => X (Sum.inl j : Fin d ⊕ Fin d) (R := k)
  let y := fun j : Fin d => X (Sum.inr j : Fin d ⊕ Fin d) (R := k)
  have hx : HasSubst x := hasSubst_of_constantCoeff_zero (by simp [x])
  have hy : HasSubst y := hasSubst_of_constantCoeff_zero (by simp [y])
  have h := congrArg (subst u) (hf.2.1 i); change subst u (subst (x+y) _) = subst u (subst x _ + subst y _) at h
  rw [subst_add hu,subst_comp_subst_apply (hx.add hy) hu,subst_comp_subst_apply hx hu,subst_comp_subst_apply hy hu] at h
  change subst (fun j => a j + b j) (f i) = _; simpa [u,x,y,subst_add hu,subst_X hu] using h
lemma mono_add (hf : IsEndomorphism (L := L) q hd f) (i : Fin d) (m : Fin d →₀ ℕ) (hm : coeff m (f i) ≠ 0) (a b : Fin d → k) :
    m.prod (fun j n => (a j + b j)^n) = m.prod (fun j n => (a j)^n) + m.prod (fun j n => (b j)^n) := by
  have hh : rescale (a+b) (f i) = rescale a (f i) + rescale b (f i) := by
    simp_rw [rescale_eq_subst,add_smul]; apply eval_additive hf <;> simp [Pi.smul_apply']
  have h := congrArg (coeff m) hh; simp only [coeff_rescale,map_add,Pi.add_apply,← add_mul] at h; exact mul_right_cancel₀ hm h
lemma ppower_of_add {p n : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed k] (hn : n ≠ 0) (h : ∀ a b : k, (a+b)^n = a^n+b^n) : ∃ e, n=p^e := by
  let F : k →+* k := { toFun := (· ^ n), map_add' := h, map_zero' := zero_pow hn, map_mul' := fun _ _ => mul_pow .., map_one' := one_pow _ }
  let m := n / p ^ n.factorization p
  have hmn : m * p ^ n.factorization p = n := Nat.div_mul_cancel (Nat.ordProj_dvd n p)
  have : NeZero (m : k) := ⟨fun hh => Nat.not_dvd_ordCompl (Fact.out : p.Prime) hn ((CharP.cast_eq_zero_iff k p m).1 hh)⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k m
  have hz1 : z = 1 := by apply F.injective; change z^n = (1:k)^n; rw [←hmn,pow_mul,hz.pow_eq_one,one_pow,one_pow]
  have h1 := hz.dvd_of_pow_eq_one 1 (by simp [hz1]); exact ⟨_,by simpa [Nat.dvd_one.mp h1] using hmn.symm⟩
lemma additive_shape {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed k] (hf : IsEndomorphism (L := L) q hd f) (i : Fin d) (m : Fin d →₀ ℕ)
    (hm : coeff m (f i) ≠ 0) : ∃ j e, m = Finsupp.single j (p^e) := by
  classical
  have hn : m ≠ 0 := fun h => hm (by simpa [h,coeff_zero_eq_constantCoeff_apply] using hf.1 i)
  obtain ⟨j,hj⟩ := Finsupp.support_nonempty_iff.mpr hn
  have hmj : m = Finsupp.single j (m j) := by
    refine Finsupp.eq_single_iff.mpr ⟨?_,rfl⟩; intro l hl; by_contra! hlj
    have hlj' : l ≠ j := by simpa using hlj
    let a := fun s : Fin d => if s = j then (1:k) else 0
    let b := fun s : Fin d => if s = j then (0:k) else 1
    have hab (s) : a s + b s = 1 := by by_cases hs : s = j <;> simp [a,b,hs]
    have h := mono_add hf i m hm a b
    have ha : m.prod (fun s n => (a s)^n) = 0 := Finset.prod_eq_zero hl (by simp [a,hlj',Finsupp.mem_support_iff.mp hl])
    have hb : m.prod (fun s n => (b s)^n) = 0 := Finset.prod_eq_zero hj (by simp [b,Finsupp.mem_support_iff.mp hj]); simp [hab,ha,hb] at h
  obtain ⟨e,he⟩ := ppower_of_add (k := k) (p := p) (Finsupp.mem_support_iff.mp hj) (by
    intro a b; have h := mono_add hf i m hm (fun _ => a) (fun _ => b); rw [hmj] at h; simpa [Finsupp.prod_single_index] using h)
  exact ⟨j,e,hmj.trans (congrArg _ he)⟩
lemma twist_cond (hf : IsEndomorphism (L := L) q hd f) (j : Fin d) (n : ℕ) (hn : coeff (Finsupp.single j n) (f ⟨0,hd⟩) ≠ 0) (z : L) : z^(q^j.val*n)=z := by
  let a := fun t : Fin d => (algebraMap L k z)^(q^t.val)
  have hz : zetaAction (k := k) q z = a • (X : Coordinates d k) := funext (fun t => (smul_eq_C_mul _ _).symm)
  have h := congrFun (hf.2.2.2 z) ⟨0,hd⟩; change subst (zetaAction q z) _ = subst f _ at h; rw [hz, ← rescale_eq_subst] at h
  have hf' := hasSubst_of_constantCoeff_zero hf.1
  have h' := congrArg (coeff (Finsupp.single j n)) h
  simp [Pi.smul_apply',a,coeff_rescale,subst_smul hf',subst_X hf',Finsupp.prod_single_index] at h'
  rw [Algebra.smul_def] at h'; apply (algebraMap L k).injective; simpa [pow_mul] using mul_right_cancel₀ hn h'
lemma frob_period {p r e : ℕ} [Fact p.Prime] [CharP L p] (hcard : Fintype.card L=p^r) (h : ∀ z : L, z^(p^e) = z) : r ∣ e := by
  letI : Algebra (ZMod p) L := (ZMod.castHom (dvd_refl p) L).toAlgebra
  let F := FiniteField.frobeniusAlgHom (ZMod p) L
  have hF : F^e = 1 := by apply DFunLike.ext; intro x; simpa [F,AlgHom.coe_pow,FiniteField.coe_frobeniusAlgHom,pow_iterate,ZMod.card] using h x
  have hr := Module.card_eq_pow_finrank (K := ZMod p) (V := L); rw [ZMod.card,hcard] at hr
  simpa [F,FiniteField.orderOf_frobeniusAlgHom,← Nat.pow_right_injective (Fact.out : p.Prime).one_lt hr] using orderOf_dvd_of_pow_eq_one hF
lemma allowed_exp {p s e : ℕ} [Fact p.Prime] [CharP L p] (hs : 0 < s) (hc : Fintype.card L = (p^s)^d) (j : Fin d)
    (hh : ∀ z : L, z^((p^s)^j.val*p^e)=z) : ∃ n, e = s*(d*n+(d-j.val)%d) := by
  obtain ⟨w,hw⟩ := frob_period (by simpa [pow_mul] using hc : Fintype.card L=p^(s*d)) (e := s*j.val+e) (fun z => by simpa [pow_add,pow_mul] using hh z)
  have hse : s ∣ e := (Nat.dvd_add_iff_right (dvd_mul_right s j.val)).2 (by rw [hw]; exact dvd_mul_of_dvd_left (dvd_mul_right s d) _)
  obtain ⟨u,rfl⟩ := hse
  have hju : j.val + u = d*w := Nat.eq_of_mul_eq_mul_left hs (by simpa [Nat.mul_add,Nat.mul_assoc] using hw)
  use u / d; congr 1; have hj := j.isLt; by_cases hz : j.val = 0
  · simp [hz] at hju ⊢; simp [hju,Nat.mul_div_cancel_left _ (by omega : 0 < d)]
  · have hw0 : 0 < w := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hju; omega
    have hw1 : w = w-1+1 := by omega
    have hu : u = (d-j.val)+d*(w-1) := by rw [hw1,Nat.mul_add,Nat.mul_one] at hju; omega
    simp [hu,Nat.mod_eq_of_lt (by omega : d-j.val < d), Nat.add_mul_div_left _ _ (by omega : 0 < d),Nat.div_eq_of_lt (by omega : d-j.val < d),Nat.add_comm]
noncomputable def shift {k : Type*} [Field k] (Q : ℕ) (hd : 0 < d) (t : ℕ) : Coordinates d k := fun j => X ⟨(t+j.val)%d,Nat.mod_lt _ hd⟩ ^ (Q ^ ((t+j.val)/d))
lemma shift_zero {Q : ℕ} : shift (k := k) Q hd 0 = X := by funext j; simp [shift,Nat.mod_eq_of_lt j.isLt,Nat.div_eq_of_lt j.isLt]
lemma shift_has {Q : ℕ} (hQ : Q ≠ 0) (t : ℕ) : HasSubst (shift (k := k) Q hd t) := hasSubst_of_constantCoeff_zero (by simp [shift,zero_pow (pow_ne_zero _ hQ)])
lemma shift_succ (hq : q ≠ 0) (t : ℕ) : shift (k := k) (q^d) hd (t+1) = compose (piAction q hd) (shift (q^d) hd t) := by
  funext j; have hh := shift_has (k := k) (hd := hd) (pow_ne_zero d hq) t; dsimp only [compose,piAction]; split_ifs with h
  · rw [subst_X hh]; simp [shift,Nat.add_assoc,add_comm 1]
  · rw [subst_pow hh,subst_X hh]; have he : t+1+j.val = t+d := by have := j.isLt; omega
    simp only [shift,he,add_zero,Nat.add_div_right _ hd,Nat.add_mod_right,pow_succ,pow_mul]
lemma compose_assoc {a b c : Coordinates d k} (hb : HasSubst b) (hc : HasSubst c) : compose (compose a b) c = compose a (compose b c) := funext (fun _ => subst_comp_subst_apply hb hc _)
lemma pi_has (hq : q ≠ 0) : HasSubst (piAction (k := k) q hd) := hasSubst_of_constantCoeff_zero (by intro i; dsimp [piAction]; split <;> simp [zero_pow (pow_ne_zero d hq)])
lemma commute_shift (hq : q ≠ 0) (hf : IsEndomorphism (L := L) q hd f) (t : ℕ) : compose f (shift (q^d) hd t) = compose (shift (q^d) hd t) f := by
  have h0 := hasSubst_of_constantCoeff_zero hf.1; have hp := pi_has (k := k) (hd := hd) hq; have hs := shift_has (k := k) (hd := hd) (pow_ne_zero d hq)
  induction t with
  | zero => rw [shift_zero]; funext i; simp [compose,subst_self,subst_X h0]
  | succ t ih => rw [shift_succ hq,←compose_assoc hp (hs t),hf.2.2.1,compose_assoc h0 (hs t),ih,←compose_assoc (hs t) h0]
lemma row_eq (hq : q ≠ 0) (hf : IsEndomorphism (L := L) q hd f) (i : Fin d) : f i = subst (shift (q^d) hd i.val) (f ⟨0,hd⟩) := by
  have h := congrFun (commute_shift hq hf i.val) ⟨0,hd⟩
  simpa [shift,compose,Nat.div_eq_of_lt i.isLt,Nat.mod_eq_of_lt i.isLt,subst_X (hasSubst_of_constantCoeff_zero hf.1)] using h.symm
lemma shift_d : shift (k := k) (q^d) hd d = fun j => (X j)^(q^d) := by funext j; simp [shift,Nat.add_div_left _ hd,Nat.mod_eq_of_lt j.isLt,Nat.div_eq_of_lt j.isLt]
lemma from_fixed (x : k) (hx : x ^ Fintype.card L = x) : ∃ a : L, algebraMap L k a = x := by
  classical
  let emb : L ↪ k := ⟨algebraMap L k,(algebraMap L k).injective⟩; let S := Finset.univ.map emb
  let P := Polynomial.X^(Fintype.card L)-Polynomial.X (R := k)
  have hdeg : P.natDegree = Fintype.card L := FiniteField.X_pow_card_sub_X_natDegree_eq k Fintype.one_lt_card
  have hP := FiniteField.X_pow_card_sub_X_ne_zero k (Fintype.one_lt_card (α := L))
  have hS : P.roots = S.val := by
    apply Polynomial.roots_eq_of_degree_le_card_of_ne_zero _ _ hP
    · simp only [S,Finset.mem_map,Finset.mem_univ,true_and]; rintro y ⟨z,rfl⟩; simp [emb,←map_pow,FiniteField.pow_card]
    · rw [Polynomial.degree_eq_natDegree hP,hdeg]; simp [S]
  have hx' : x ∈ P.roots := (Polynomial.mem_roots hP).mpr (by simp [Polynomial.IsRoot,hx]); simpa [hS,S,emb] using hx'
lemma coeff_in_L {p s : ℕ} [Fact p.Prime] [CharP k p] (hs : q=p^s) (hc : Fintype.card L=q^d) (hf : IsEndomorphism (L := L) q hd f) (i : Fin d) (m : Fin d →₀ ℕ) : ∃ a : L, algebraMap L k a = coeff m (f i) := by
  have hp := (Fact.out : p.Prime).ne_zero; have hq : q ≠ 0 := by simp [hs,hp]
  have h₀ := congrFun (commute_shift hq hf d) i; rw [shift_d] at h₀
  have h : expand (q^d) (pow_ne_zero _ hq) (f i) = (f i)^(q^d) := by simpa [compose,expand,subst_pow (hasSubst_of_constantCoeff_zero hf.1),subst_X (hasSubst_of_constantCoeff_zero hf.1)] using h₀
  simp only [hs,←pow_mul] at h; rw [←map_iterateFrobenius_expand p hp] at h
  have hh := congrArg (coeff ((p^(s*d)) • m)) h; apply from_fixed; rw [hc,hs,←pow_mul]; simpa [coeff_map,iterateFrobenius_def] using hh.symm
lemma shifted_shape (hq : 1 < q) {c : Fin d → ℕ → L} {F : MvPowerSeries (Fin d) k} (hbase : Shape F (base d q) (valC k c)) (i : Fin d) :
    Shape (subst (shift (q^d) hd i.val) F) (M q hd i) (valC k c) := by
  apply shape_subst hbase (shift_has (pow_ne_zero _ (by omega : q ≠ 0)) _) (monInject hq hd i); rintro ⟨j,n⟩
  simp [M,base,Finsupp.prod_single_index,shift,coordinateMonomial,←pow_mul,←pow_add,add_comm]; rw [X_pow_eq]
lemma forward {p s : ℕ} [Fact p.Prime] [CharP L p] [CharP k p] [IsAlgClosed k] (hq : 1 < q) (hs : 0 < s) (hqs : q=p^s) (hc : Fintype.card L=q^d)
    (hf : IsEndomorphism (L := L) q hd f) : ∃ c : Fin d → ℕ → L, HasCoordinateFormula q hd f c := by
  let z : Fin d := ⟨0,hd⟩
  choose c h using fun (j : Fin d) (n : ℕ) => coeff_in_L hqs hc hf z (base d q ⟨j,n⟩)
  have hbase : Shape (f z) (base d q) (valC k c) := by
    refine ⟨fun a => (h a.1 a.2).symm,?_⟩; intro m hm; by_contra hn; obtain ⟨j,e,rfl⟩ := additive_shape (p := p) hf z m hn
    obtain ⟨n,he⟩ := allowed_exp hs (hqs ▸ hc) j (hqs ▸ twist_cond hf j (p^e) hn); exact hm ⟨(j,n),by simp [base,hqs,he,pow_mul]⟩
  refine ⟨c,ofShape ?_⟩; intro i; rw [row_eq (by omega) hf i]; exact shifted_shape hq hbase i

abbrev slot (hd : 0 < d) (i j : Fin d) : Fin d := ⟨(i.val+j.val)%d,Nat.mod_lt _ hd⟩
abbrev deg (i j : Fin d) (n : ℕ) := d*n+(d-j.val)%d+d*((i.val+j.val)/d)
abbrev wt (j : Fin d) (n : ℕ) := n + if j.val=0 then 0 else 1
lemma slot_deg (hd : 0 < d) (i j : Fin d) (n : ℕ) : (slot hd i j).val + deg i j n = i.val+d*wt j n := by
  have h := Nat.mod_add_div (i.val+j.val) d; dsimp only [slot,deg,wt]; by_cases hj : j.val=0
  · simp_all; omega
  · rw [if_neg hj,Nat.mul_add,Nat.mod_eq_of_lt (by omega : d-j.val < d)]; have := j.isLt; omega
lemma pow_period (hc : Fintype.card L=q^d) (z : L) (i m : ℕ) : z^(q^(i+d*m))=z^(q^i) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ,←Nat.add_assoc,pow_add,pow_mul,←hc,FiniteField.pow_card,ih]
lemma zero_shape {c : Fin d → ℕ → L} (hq : 0 < q) (h : HasCoordinateFormula q hd f c) (i : Fin d) : constantCoeff (f i)=0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; apply h.2; intro j n he; exact pow_ne_zero _ hq.ne' (Finsupp.single_eq_zero.mp he.symm)
lemma add_shape {c : Fin d → ℕ → L} {p s : ℕ} [Fact p.Prime] [CharP k p] (hs : q=p^s) (h : HasCoordinateFormula q hd f c) (i : Fin d) {τ : Type*}
    (a b : Fin d → MvPowerSeries τ k) (ha : HasSubst a) (hb : HasSubst b) : subst (a+b) (f i) = subst a (f i) + subst b (f i) := by
  let : CharP (MvPowerSeries τ k) p := charP_of_injective_ringHom (C_injective (σ := τ) (R := k)) p
  ext m; rw [map_add,coeff_subst (ha.add hb),coeff_subst ha,coeff_subst hb,←finsum_add_distrib (coeff_subst_finite ha _ _) (coeff_subst_finite hb _ _)]
  apply finsum_congr; intro v; by_cases hv : ∃ j n, v=coordinateMonomial q hd i j n
  · obtain ⟨j,n,rfl⟩ := hv; simp only [coordinateMonomial,Finsupp.prod_single_index,pow_zero,Pi.add_apply,hs,←pow_mul,add_pow_char_pow,smul_add,map_add]
  · push Not at hv; simp [h.2 i v hv]
lemma zeta_shape (hc : Fintype.card L=q^d) (hq : 0 < q) {c : Fin d → ℕ → L} (h : HasCoordinateFormula q hd f c) (z : L) : compose f (zetaAction q z) = compose (zetaAction q z) f := by
  let a := fun t : Fin d => (algebraMap L k z)^(q^t.val)
  have hz : zetaAction (k := k) q z = a • (X : Coordinates d k) := funext (fun t => (smul_eq_C_mul _ _).symm)
  have hf := hasSubst_of_constantCoeff_zero (zero_shape hq h); funext i; change subst (zetaAction q z) (f i) = subst f (C _ * X i)
  rw [hz,←rescale_eq_subst,subst_mul hf,subst_C,subst_X hf]; ext m; rw [coeff_rescale,coeff_C_mul]; by_cases hm : ∃ j n, m=coordinateMonomial q hd i j n
  · obtain ⟨j,n,rfl⟩ := hm; congr 1; change (Finsupp.single (slot hd i j) (q^deg i j n)).prod _ = _
    rw [Finsupp.prod_single_index (by simp)]; change ((algebraMap L k z)^(q^(slot hd i j).val))^(q^deg i j n) = _
    rw [←pow_mul,←pow_add,slot_deg,←map_pow,pow_period hc]; simp
  · push Not at hm; simp [h.2 i m hm]
lemma frob_shape (hc : Fintype.card L=q^d) {p s : ℕ} [Fact p.Prime] [CharP k p] (hs : q=p^s) {c : Fin d → ℕ → L} (h : HasCoordinateFormula q hd f c) (i : Fin d) :
    subst (fun j => (X j)^(q^d)) (f i) = (f i)^(q^d) := by
  have hp := (Fact.out : p.Prime).ne_zero; have he : q^d=p^(s*d) := by rw [hs,pow_mul]
  rw [he,←map_iterateFrobenius_expand p hp,map_expand]
  have hh : map (iterateFrobenius k p (s*d)) (f i) = f i := by
    ext m; rw [coeff_map,iterateFrobenius_def,←he,←hc]; by_cases hm : ∃ j n, m=coordinateMonomial q hd i j n
    · obtain ⟨j,n,rfl⟩ := hm; rw [h.1,←map_pow,FiniteField.pow_card]
    · push Not at hm; simp [h.2 i m hm,zero_pow (Fintype.card_pos (α := L)).ne']
  simp [hh,expand]
lemma backward (hc : Fintype.card L=q^d) {p s : ℕ} [Fact p.Prime] [CharP k p] (hs : q=p^s) (hq : 1 < q) {c : Fin d → ℕ → L} (h : HasCoordinateFormula q hd f c) : IsEndomorphism (L := L) q hd f := by
  have hp := pi_has (k := k) (hd := hd) (by omega : q ≠ 0)
  have hS := shift_has (k := k) (hd := hd) (pow_ne_zero d (by omega : q ≠ 0))
  have hh := hasSubst_of_constantCoeff_zero (zero_shape (by omega) h)
  refine ⟨zero_shape (by omega) h,?_,?_,zeta_shape hc (by omega) h⟩
  · intro i; apply add_shape hs h i <;> apply hasSubst_of_constantCoeff_zero <;> simp
  · have he : M q hd ⟨0,hd⟩ = base d q := by funext j; simp [M,coordinateMonomial,base,Nat.mod_eq_of_lt j.1.isLt,Nat.div_eq_of_lt j.1.isLt]
    have hb : Shape (f ⟨0,hd⟩) (base d q) (valC k c) := by rw [← he]; exact toShape h ⟨0,hd⟩
    have hr i := (toShape h i).det (shifted_shape hq hb i)
    have hshift (n : ℕ) : compose (shift (q^d) hd n) (piAction (k := k) q hd) = shift (q^d) hd (n+1) := by
      induction n with
      | zero => rw [shift_succ (by omega) 0,shift_zero]; funext i; simp [compose,subst_self,subst_X hp]
      | succ n ih => rw [shift_succ (by omega) (n+1),shift_succ (by omega) n,compose_assoc (hS n) hp,ih,shift_succ (by omega) n]
    funext i; change subst (piAction q hd) (f i) = subst f (piAction q hd i); rw [hr i,subst_comp_subst_apply (hS _) hp]
    change subst (compose (shift (q^d) hd i.val) (piAction q hd)) _ = _; rw [hshift]; dsimp [piAction]; split_ifs with hj
    · rw [subst_X hh]; exact (hr ⟨i.val+1,hj⟩).symm
    · rw [show i.val+1=d by have := i.isLt; omega,shift_d,subst_pow hh,subst_X hh]; exact frob_shape hc hs h _

lemma composeEnd {g : Coordinates d k} (hf : IsEndomorphism (L := L) q hd f) (hg : IsEndomorphism (L := L) q hd g) (hq : q ≠ 0) : IsEndomorphism (L := L) q hd (compose f g) := by
  have hf' := hasSubst_of_constantCoeff_zero hf.1; have hg' := hasSubst_of_constantCoeff_zero hg.1
  have ctr {a : Coordinates d k} (ha : HasSubst a) (hfa : compose f a = compose a f) (hga : compose g a = compose a g) : compose (compose f g) a = compose a (compose f g) := by rw [compose_assoc hg' ha,hga,←compose_assoc ha hg',hfa,compose_assoc hf' hg']
  refine ⟨fun i => constantCoeff_subst_eq_zero hg' hg.1 (hf.1 i),?_,ctr (pi_has hq) hf.2.2.1 hg.2.2.1,fun z => ctr (hasSubst_of_constantCoeff_zero (by simp [zetaAction])) (hf.2.2.2 z) (hg.2.2.2 z)⟩
  let x := fun j : Fin d => X (Sum.inl j : Fin d ⊕ Fin d) (R := k)
  let y := fun j : Fin d => X (Sum.inr j : Fin d ⊕ Fin d) (R := k)
  have hx : HasSubst x := hasSubst_of_constantCoeff_zero (by simp [x]); have hy : HasSubst y := hasSubst_of_constantCoeff_zero (by simp [y])
  intro i; change subst (x+y) (subst g _) = subst x (subst g _) + subst y (subst g _)
  rw [subst_comp_subst_apply hg' (hx.add hy),subst_comp_subst_apply hg' hx,subst_comp_subst_apply hg' hy]
  simp_rw [show ∀ j, subst (x+y) (g j) = subst x (g j) + subst y (g j) from hg.2.1]
  exact eval_additive hf i (fun j => subst x (g j)) (fun j => subst y (g j)) (fun j => constantCoeff_subst_eq_zero hx (by simp [x]) (hg.1 j)) (fun j => constantCoeff_subst_eq_zero hy (by simp [y]) (hg.1 j))
noncomputable abbrev mon (i : Fin d) (n : ℕ) : Unit →₀ ℕ := Finsupp.single () (q^(d*n+i.val))
lemma mon_inj (hq : 1 < q) (i : Fin d) : Function.Injective (mon (q := q) i) := fun _ _ h => Nat.eq_of_mul_eq_mul_left (by have := i.isLt; omega) (Nat.add_right_cancel (Nat.pow_right_injective hq ((Finsupp.single_injective ()) h)))
lemma onChart {p s : ℕ} [Fact p.Prime] [CharP k p] (hs : q=p^s) (hc : Fintype.card L=q^d) (i j : Fin d) (n : ℕ) {g : PowerSeries k} {u : ℕ → L}
    (hg : Shape g (mon (q := q) (slot hd i j)) (fun a => algebraMap L k (u a))) : Shape (g^(q^deg i j n)) (fun t => mon (q := q) i (wt j n+t)) (fun t => algebraMap L k ((u t)^(q^((d-j.val)%d)))) := by
  have shape_pow {F : PowerSeries k} {v : ℕ → Unit →₀ ℕ} {w : ℕ → k} (hf : Shape F v w) (e : ℕ) : Shape (F^(p^e)) (fun a => (p^e) • v a) (fun a => (w a)^(p^e)) := by
    have hp := (Fact.out : p.Prime).ne_zero; rw [←map_iterateFrobenius_expand p hp]; constructor
    · intro a; simp [coeff_map,iterateFrobenius_def,coeff_expand_smul,hf.1]
    · intro m hm; rw [coeff_map,iterateFrobenius_def]
      suffices he : coeff m (expand (p^e) (pow_ne_zero _ hp) F) = 0 by rw [he,zero_pow (pow_ne_zero _ hp)]
      by_contra hn; obtain ⟨n,hn',rfl⟩ := (support_expand_subset (p^e) (pow_ne_zero _ hp) F) hn; by_cases h : n ∈ Set.range v
      · obtain ⟨b,rfl⟩ := h; exact hm ⟨b,rfl⟩
      · exact hn' (hf.2 n h)
  have he : q^deg i j n = p^(s*deg i j n) := by rw [hs,pow_mul]
  have h := shape_pow hg (s*deg i j n); rw [←he] at h; convert h using 1
  · funext t; have ht : d*(wt j n+t)+i.val = deg i j n+(d*t+(slot hd i j).val) := by have := slot_deg hd i j n; rw [Nat.mul_add]; omega
    apply Finsupp.ext; rintro ⟨⟩; simp [mon,Finsupp.smul_apply,ht,pow_add]
  · funext t; rw [←map_pow]; congr 1; symm; have he' : deg i j n = (d-j.val)%d+d*(n+((i.val+j.val)/d)) := by simp [deg,mul_add]; omega
    rw [he',pow_period hc]
noncomputable abbrev convA (A : integralOrder K L) (u : ℕ → L) (m : ℕ) := ∑ t ∈ Finset.range (m+1), (PowerSeries.coeff t A.val) (u (m-t))
lemma chartSum (A : integralOrder K L) (u : ℕ → L) (c : Fin d → ℕ → L) (ha : OrderFormula A c) (m : ℕ) :
    (∑ᶠ b : Fin d × ℕ, if wt b.1 b.2 ≤ m then c b.1 b.2*(u (m-wt b.1 b.2))^(Fintype.card K^((d-b.1.val)%d)) else 0) = convA A u m := by
  classical
  unfold OrderFormula at ha
  rw [convA,finsum_eq_sum_of_support_subset _ (s := Finset.univ ×ˢ Finset.range (m+1)) ?_,Finset.sum_product]
  · simp_rw [ha]; conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _; by_cases hj : j.val=0
    · apply Finset.sum_congr rfl; intro n hn; simp [wt,hj,Nat.le_of_lt_succ (Finset.mem_range.mp hn)]
    · rw [Finset.sum_range_succ,Finset.sum_range_succ' (f := fun t => if j.val=0 then c j t*u (m-t) else if t=0 then 0 else c j (t-1)*(u (m-t))^(Fintype.card K^((d-j.val)%d)))]
      simp only [hj,if_false,wt,Nat.add_one_sub_one,Nat.succ_ne_zero,Nat.not_succ_le_self,if_true,add_zero]; apply Finset.sum_congr rfl; intro n hn; simp [Finset.mem_range.mp hn]
  · rintro ⟨j,n⟩ hn; simp only [Function.mem_support] at hn; simp only [Finset.coe_product,Set.mem_prod,Finset.mem_coe,Finset.mem_univ,true_and,Finset.mem_range]
    dsimp [wt] at hn; split at hn <;> split_ifs at hn <;> simp_all <;> omega
lemma reindex {α β R : Type*} [AddCommMonoid R] {v : α → β} (hv : Function.Injective v) (g : β → R) (h : ∀ m, m ∉ Set.range v → g m = 0) : (∑ᶠ m,g m) = ∑ᶠ a,g (v a) := by
  classical
  rw [← finsum_emb_domain' hv (fun a => g (v a))]; apply finsum_congr; intro m; split <;> rename_i hh
  · rw [hh.choose_spec]
  · exact h m hh
abbrev Chart (q : ℕ) (u : ℕ → L) (g : Fin d → PowerSeries k) : Prop := ∀ i, Shape (g i) (mon (q := q) i) (fun a => algebraMap L k (u a))
lemma chartHas (hq : 0 < q) {u : ℕ → L} {g : Fin d → PowerSeries k} (h : Chart q u g) : HasSubst g := by
  apply hasSubst_of_constantCoeff_zero; intro i; rw [←coeff_zero_eq_constantCoeff_apply]; apply (h i).2
  rintro ⟨t,ht⟩; exact pow_ne_zero _ hq.ne' (Finsupp.single_eq_zero.mp ht)
lemma chartSystem {c : Fin d → ℕ → L} (A : integralOrder K L) (ha : OrderFormula A c) (hf : HasCoordinateFormula (Fintype.card K) hd f c)
    {p s : ℕ} [Fact p.Prime] [CharP k p] (hs : Fintype.card K=p^s) (hc : Fintype.card L=Fintype.card K^d) (u : ℕ → L) (g : Fin d → PowerSeries k) (hg : Chart (Fintype.card K) u g) :
    Chart (Fintype.card K) (convA A u) (fun i => subst g (f i)) := by
  classical
  intro i; let q := Fintype.card K; have hm := mon_inj (Fintype.one_lt_card (α := K)) i; have hpow j n := onChart hs hc i j n (hg (slot hd i j))
  have hcoef (v : Unit →₀ ℕ) : coeff v (subst g (f i)) = ∑ᶠ b : Fin d × ℕ, algebraMap L k (c b.1 b.2) * coeff v ((g (slot hd i b.1))^(q^deg i b.1 b.2)) := by
    rw [coeff_subst (chartHas Fintype.card_pos hg),reindex (monInject (Fintype.one_lt_card (α := K)) hd i)]
    · apply finsum_congr; intro b; change coeff (coordinateMonomial _ _ _ _ _) _ • _ = _; rw [hf.1]; change _ • coeff v ((Finsupp.single _ _).prod _) = _; rw [Finsupp.prod_single_index (by simp)]; rfl
    · intro m hn; rw [hf.2 i m (by intro j n h; exact hn ⟨(j,n),h.symm⟩),zero_smul]
  constructor
  · intro m; change coeff _ (subst g (f i)) = algebraMap L k (convA A u m); rw [hcoef,←chartSum A u c ha m]
    change _ = (algebraMap L k).toAddMonoidHom (∑ᶠ _, _); rw [AddMonoidHom.map_finsum_of_injective _ (algebraMap L k).injective]
    apply finsum_congr; rintro ⟨j,n⟩; by_cases hw : wt j n ≤ m
    · have he := (hpow j n).1 (m-wt j n); dsimp only at he; rw [Nat.add_sub_of_le hw] at he; simp [q,hw,he]
    · have he := (hpow j n).2 (mon (q := q) i m) (by rintro ⟨t,ht⟩; have := hm ht; omega); simp [q,hw,he]
  · intro m hm'; rw [hcoef]; apply finsum_eq_zero_of_forall_eq_zero; rintro ⟨j,n⟩; rw [(hpow j n).2 m (by rintro ⟨t,ht⟩; exact hm' ⟨_,ht⟩),mul_zero]
abbrev atom (x : L) (n : ℕ) := if n=0 then x else 0
lemma convAtom (A : integralOrder K L) (x : L) (m : ℕ) : convA A (atom x) m = (PowerSeries.coeff m A.val) x := by
  rw [convA,Finset.sum_eq_single m]; simp [atom]
  · intro b hb hbm; have := Finset.mem_range.mp hb; simp [atom,show m-b ≠ 0 by omega]
  · simp
lemma convMul (A B : integralOrder K L) (x : L) (m : ℕ) : convA A (convA B (atom x)) m = (PowerSeries.coeff m (A*B).val) x := by
  change _ = (PowerSeries.coeff m (A.val*B.val)) x
  simp only [convA,convAtom,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,LinearMap.sum_apply,Module.End.mul_apply]
lemma comparison {e : integralOrder K L ≃ {f : Coordinates d k // IsEndomorphism (L := L) q hd f}} (hq : 1 < q)
    (he : ∀ (A : integralOrder K L) (u : ℕ → L) (g : Fin d → PowerSeries k), Chart q u g → Chart q (convA A u) (fun i => subst g ((e A).val i))) (A B : integralOrder K L) :
    (e (A*B)).val = compose (e A).val (e B).val := by
  obtain ⟨C,hC⟩ := e.surjective ⟨_,composeEnd (e A).property (e B).property (by omega)⟩
  suffices hh : A*B=C by rw [hh,hC]
  apply Subtype.ext; apply PowerSeries.ext; intro m; ext x
  choose g hg using fun i : Fin d => shapeExist _ (mon_inj hq i) (fun t => algebraMap L k (atom x t))
  have hg' : Chart q (atom x) g := hg; let z : Fin d := ⟨0,hd⟩
  have h₁ := ((he A _ _ (he B _ _ hg')) z).1 m; have h₂ := ((he C _ _ hg') z).1 m; rw [hC] at h₂
  change coeff _ (subst g (subst (e B).val ((e A).val z))) = _ at h₂
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (e B).property.1) (chartHas (by omega) hg')] at h₂
  simpa only [convMul,convAtom] using (algebraMap L k).injective (h₁.symm.trans h₂)
lemma add_form {A B : integralOrder K L} {a b : Fin d → ℕ → L} (ha : OrderFormula A a) (hb : OrderFormula B b) : OrderFormula (A+B) (a+b) := by
  intro m x; change ((PowerSeries.coeff m) (A.val+B.val)) x = _; rw [map_add,LinearMap.add_apply,ha,hb,←Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp [Pi.add_apply,add_mul]
lemma add_coord {g : Coordinates d k} {a b : Fin d → ℕ → L} (ha : HasCoordinateFormula q hd f a) (hb : HasCoordinateFormula q hd g b) : HasCoordinateFormula q hd (f+g) (a+b) :=
  ⟨fun i j n => by simp [ha.1,hb.1], fun i m hm => by simp [ha.2 i m hm,hb.2 i m hm]⟩
abbrev unitC (j : Fin d) (m : ℕ) : L := if j.val=0 ∧ m=0 then 1 else 0
lemma one_form (hd : 0 < d) : OrderFormula (1 : integralOrder K L) (unitC (d := d)) := by
  let : NeZero d := ⟨hd.ne'⟩; intro m x; change (PowerSeries.coeff m (1 : PowerSeries (Module.End K L))) x = _; rw [Finset.sum_eq_single (0 : Fin d)]
  · by_cases h : m=0 <;> simp [h,unitC,PowerSeries.coeff_one]
  · intro j _ hj; have h : j.val ≠ 0 := fun h => hj (Fin.ext h); simp [h,unitC]
  · simp
lemma one_coord (hd : 0 < d) (hq : 1 < q) : HasCoordinateFormula q hd (X : Coordinates d k) (unitC (L := L)) := by
  let : NeZero d := ⟨hd.ne'⟩
  have hm (i : Fin d) : coordinateMonomial q hd i 0 0 = Finsupp.single i 1 := by simp [coordinateMonomial,Nat.mod_eq_of_lt i.isLt,Nat.div_eq_of_lt i.isLt]
  constructor
  · intro i j n; rw [coeff_X,←hm]; by_cases hj : j=0 ∧ n=0
    · simp [hj.1,hj.2,unitC]
    · have hh : coordinateMonomial q hd i j n ≠ coordinateMonomial q hd i 0 0 := fun h => hj (Prod.mk.inj (monInject hq hd i (a₁ := (j,n)) (a₂ := (0,0)) h)); simp [hh,unitC,Fin.val_eq_zero_iff,hj]
  · intro i m h; simp [coeff_X,←hm,h 0 0]
end MO56428
open MO56428 OMA.S_mo_56428

theorem OMA.solution : type_of% @OMA.S_mo_56428.main := by
  classical
  intro d hd K L k _ _ _ _ _ _ _ _ hc
  obtain ⟨p,hp,s,hprime,hs⟩ := FiniteField.card' K
  have : Fact p.Prime := ⟨hprime⟩; have : CharP L p := (Algebra.charP_iff K L p).mp hp; have : CharP k p := (Algebra.charP_iff L k p).mp this; have : IsAlgClosed k := IsAlgClosure.isAlgClosed L
  let q := Fintype.card K; have hq : 1 < q := Fintype.one_lt_card
  have ord := orderExpansion hd hc; have coord := coordSeries (L := L) (k := k) hq hd
  choose a ha using fun A => (ord A).exists
  choose g hg using fun c => (coord c).exists
  let E := fun A => (⟨g (a A),backward hc hs hq (hg _)⟩ : {f : Coordinates d k // IsEndomorphism (L := L) q hd f})
  have hE : Function.Bijective E := by
    constructor
    · intro A B H
      have hh : a A = a B := by
        funext j n; apply (algebraMap L k).injective; have h' := congrArg Subtype.val H; change g (a A) = g (a B) at h'
        rw [←(hg (a A)).1 ⟨0,hd⟩ j n,h',(hg (a B)).1]
      apply Subtype.ext; apply PowerSeries.ext; intro n; ext x; rw [ha A,hh,←ha B]
    · rintro ⟨f,hf⟩; obtain ⟨c,hc'⟩ := forward hq s.property hs hc hf
      obtain ⟨A,hA⟩ := orderBuild hd hc c
      refine ⟨A,Subtype.ext ?_⟩; change g (a A) = f; rw [(ord A).unique (ha A) hA]; exact (coord c).unique (hg _) hc'
  let e := Equiv.ofBijective E hE
  have matchF {A : integralOrder K L} {F : Coordinates d k} {c : Fin d → ℕ → L} (hA : OrderFormula A c) (hF : HasCoordinateFormula q hd F c) : (e A).val = F := by
    change g (a A) = F; rw [(ord A).unique (ha A) hA]; exact (coord c).unique (hg _) hF
  refine ⟨e,matchF (one_form hd) (one_coord hd hq),?_,fun A => ⟨a A,⟨ha A,hg _⟩,fun c h => (ord A).unique h.1 (ha A)⟩⟩
  intro A B
  exact ⟨matchF (add_form (ha A) (ha B)) (add_coord (hg _) (hg _)),comparison (e := e) hq (fun A => chartSystem A (ha A) (hg _) hs hc) A B⟩