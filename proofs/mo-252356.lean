import OMAStatements.S_mo_252356
import Mathlib

-- Problem: mo-252356
-- Upstream: https://mathoverflow.net/questions/252356
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)




namespace OMA.Aux_mo_252356
open OMA.S_mo_252356
open scoped BigOperators
variable {k G A : Type} [Field k] [CharZero k] [CommGroup G] [CommRing A] [Algebra k A]
variable (α : AlgAction k G A) (H : Subgroup G) [Fintype H]

omit [CharZero k] in
theorem act_mul (g h : G) (a : A) :
    α.act (g * h) a = α.act g (α.act h a) := by rw [map_mul]; rfl

omit [CharZero k] in
theorem act_one (a : A) : α.act 1 a = a := by rw [map_one]; rfl

noncomputable def tr (a : A) : invSubalg α H :=
  ⟨∑ h : H, α.act h.1 a, by
    intro g hg
    rw [map_sum]
    let e := Equiv.mulLeft (⟨g,hg⟩ : H)
    exact Fintype.sum_equiv e _ _ (fun h => (act_mul α g h.1 a).symm)⟩

omit [CharZero k] in
theorem tr_val (a : A) : (tr α H a).1 = ∑ h : H, α.act h.1 a := rfl

omit [CharZero k] in
theorem tr_add (a b : A) : tr α H (a+b) = tr α H a + tr α H b := by
  apply Subtype.ext
  simp only [tr_val, map_add, Finset.sum_add_distrib]
  rfl

omit [CharZero k] in
theorem tr_mul_inv (a : A) (b : invSubalg α H) :
    tr α H (a * b.1) = tr α H a * b := by
  apply Subtype.ext
  change (∑ h : H, α.act h.1 (a * b.1)) = (∑ h : H, α.act h.1 a) * b.1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro h _
  rw [map_mul, b.2 h.1 h.2]

omit [CharZero k] in
theorem tr_fixed (a : invSubalg α H) :
    tr α H a.1 = (Fintype.card H : k) • a := by
  apply Subtype.ext
  change (∑ h : H, α.act h.1 a.1) = ((Fintype.card H : k) • a.1)
  simp only [a.2 _ (Subtype.property _), Finset.sum_const, Finset.card_univ,
    Nat.cast_smul_eq_nsmul]

theorem card_nz : (Fintype.card H : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero

omit [CharZero k] in
theorem recov (hf : IsFreeAction α H) (_a : A) :
    ∃ (m : ℕ) (x y : Fin m → A), IsFreeAction α H ∧
       (∀ b : A, ∑ i, x i * (tr α H (y i * b)).1 = b) := by
  classical
  obtain ⟨m,x,y,h1,h0⟩ := hf
  refine ⟨m,x,y,⟨m,x,y,h1,h0⟩,?_⟩
  intro b
  simp only [tr_val, map_mul, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  rw [Finset.sum_eq_single (1 : H)]
  · change (∑ i, x i * α.act 1 (y i)) * α.act 1 b = b
    simp only [act_one, h1, one_mul]
  · intro h _ hn
    rw [h0 h hn, zero_mul]
  · simp

omit [CharZero k] [Fintype H] in
theorem contract_inv (I : Ideal A) (hI : IsGInvIdeal α I) :
    IsQInvIdeal α H (contractIdeal α H I) := by
  intro q
  induction q using QuotientGroup.induction_on with
  | H g =>
    intro a ha
    exact hI g a.1 ha

omit [CharZero k] in
theorem extend_contract (hf : IsFreeAction α H) (I : Ideal A) (hI : IsGInvIdeal α I) :
    extendIdeal α H (contractIdeal α H I) = I := by
  apply le_antisymm Ideal.map_comap_le
  intro a ha
  obtain ⟨m,x,y,_,hr⟩ := recov α H hf a
  rw [← hr a]
  apply Submodule.sum_mem
  intro i _
  apply Ideal.mul_mem_left
  exact Ideal.mem_map_of_mem (invSubalg α H).val.toRingHom (x := tr α H (y i * a)) (I := contractIdeal α H I)
    (Submodule.sum_mem I (fun h _ => hI h.1 _ (I.mul_mem_left _ ha)))

omit [CharZero k] [Fintype H] in
theorem extend_inv (J : Ideal (invSubalg α H)) (hJ : IsQInvIdeal α H J) :
    IsGInvIdeal α (extendIdeal α H J) := by
  intro g a ha
  change a ∈ Ideal.span ((invSubalg α H).val.toRingHom '' (J : Set (invSubalg α H))) at ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨b,hb,rfl⟩ := ha
    exact Ideal.mem_map_of_mem (invSubalg α H).val.toRingHom (hJ (QuotientGroup.mk g) b hb)
  | zero => rw [map_zero]; exact (extendIdeal α H J).zero_mem
  | add a b ha hb ia ib =>
    rw [map_add]
    exact (extendIdeal α H J).add_mem ia ib
  | smul r a ha ia =>
    change α.act g (r * a) ∈ extendIdeal α H J
    rw [map_mul]
    exact (extendIdeal α H J).mul_mem_left _ ia

omit [CharZero k] in
theorem tr_extend (J : Ideal (invSubalg α H)) (a : A) (ha : a ∈ extendIdeal α H J) :
    ∀ b : A, tr α H (b * a) ∈ J := by
  change a ∈ Ideal.span ((invSubalg α H).val.toRingHom '' (J : Set (invSubalg α H))) at ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨c,hc,rfl⟩ := ha
    intro b
    change tr α H (b * c.1) ∈ J
    rw [tr_mul_inv]
    exact J.mul_mem_left _ hc
  | zero =>
    intro b
    have hz : tr α H 0 = 0 := by
      apply Subtype.ext
      simp [tr_val]
    rw [mul_zero,hz]
    exact J.zero_mem
  | add a c ha hc ia ic =>
    intro b
    rw [mul_add, tr_add]
    exact J.add_mem (ia b) (ic b)
  | smul r a ha ia =>
    intro b
    change tr α H (b * (r * a)) ∈ J
    rw [← mul_assoc]
    exact ia (b*r)

theorem contract_extend (J : Ideal (invSubalg α H)) :
    contractIdeal α H (extendIdeal α H J) = J := by
  apply le_antisymm _ Ideal.le_comap_map
  intro a ha
  have ht := tr_extend α H J a.1 ha 1
  rw [one_mul, tr_fixed] at ht
  have hh := (J.restrictScalars k).smul_mem ((Fintype.card H : k)⁻¹) ht
  rwa [smul_smul, inv_mul_cancel₀ (card_nz (k := k) H), one_smul] at hh

omit [CharZero k] in
theorem qact_mk (I : Ideal A) (hI : IsGInvIdeal α I) (g : G) (a : A) :
    quotRingAct α I hI g (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I (α.act g a) := rfl

noncomputable def inclQ (I : Ideal A) :
    invSubalg α H ⧸ contractIdeal α H I →ₐ[k] A ⧸ I :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ k I).comp (invSubalg α H).val)
    (fun _a ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha)

omit [CharZero k] [Fintype H] in
theorem inclQ_mk (I : Ideal A) (a : invSubalg α H) :
    inclQ α H I (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk I a.1 := rfl

omit [CharZero k] [Fintype H] in
theorem inclQ_inj (I : Ideal A) : Function.Injective (inclQ α H I) := by
  intro a b hab
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [inclQ_mk,inclQ_mk,Ideal.Quotient.eq] at hab
  exact Ideal.Quotient.eq.mpr hab

omit [CharZero k] [Fintype H] in
theorem inclQ_fixed (I : Ideal A) (hI : IsGInvIdeal α I) (z : invSubalg α H ⧸ contractIdeal α H I) (h : H) :
    quotRingAct α I hI h.1 (inclQ α H I z) = inclQ α H I z := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [inclQ_mk,qact_mk,a.2 h.1 h.2]

theorem inclQ_surj_fixed (I : Ideal A) (hI : IsGInvIdeal α I) (z : A ⧸ I)
    (hz : ∀ h : H, quotRingAct α I hI h.1 z = z) :
    ∃ a, inclQ α H I a = z := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨Ideal.Quotient.mk _ ((Fintype.card H : k)⁻¹ • tr α H a), ?_⟩
  rw [inclQ_mk]
  change (Ideal.Quotient.mkₐ k I) ((Fintype.card H : k)⁻¹ • (∑ h : H, α.act h.1 a)) = _
  rw [map_smul, map_sum]
  change (Fintype.card H : k)⁻¹ • (∑ h : H, Ideal.Quotient.mk I (α.act h.1 a)) = _
  simp_rw [← qact_mk α I hI, hz, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ (card_nz (k := k) H), one_smul]

theorem quotInv_bij (I : Ideal A) (hI : IsGInvIdeal α I) :
    Function.Bijective (quotInvMap α H I hI) := by
  have hval (z : invSubalg α H ⧸ contractIdeal α H I) :
      (quotInvMap α H I hI z).1 = inclQ α H I z := by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
    rfl
  constructor
  · intro a b hab
    apply inclQ_inj α H I
    rw [← hval, ← hval, hab]
  · intro z
    obtain ⟨a,ha⟩ := inclQ_surj_fixed α H I hI z.1 z.2
    exact ⟨a,Subtype.ext ((hval a).trans ha)⟩

omit [CharZero k] in
theorem free_quot (hf : IsFreeAction α H) (I : Ideal A) (hI : IsGInvIdeal α I) :
    IsFreeQuotient α H I hI := by
  obtain ⟨m,x,y,h1,h0⟩ := hf
  classical
  refine ⟨m, (fun i => Ideal.Quotient.mk I (x i)), (fun i => Ideal.Quotient.mk I (y i)), ?_, ?_, ?_⟩
  · simp_rw [← map_mul, ← map_sum, h1, map_one]
  · intro h hn
    simp_rw [qact_mk, ← map_mul, ← map_sum, h0 h hn, map_zero]
  · intro z
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
    simp_rw [← map_mul, qact_mk, ← map_sum, ← map_mul, ← map_sum]
    congr 1
    simp only [map_mul, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    rw [Finset.sum_eq_single (1 : H)]
    · change (∑ i, x i * α.act 1 (y i)) * α.act 1 a = a
      simp only [act_one,h1,one_mul]
    · intro h _ hn
      rw [h0 h hn, zero_mul]
    · simp

end OMA.Aux_mo_252356

namespace OMA.Aux_mo_252356
open OMA.S_mo_252356
open scoped BigOperators
variable {k G A : Type} [Field k] [CharZero k] [CommGroup G] [CommRing A] [Algebra k A]
variable (α : AlgAction k G A) (H : Subgroup G) [Fintype H]

omit [CharZero k] [Fintype H] in
theorem qsub_mk (J : Ideal (invSubalg α H)) (hJ : IsQInvIdeal α H J) (g : G)
    (a : invSubalg α H) :
    quotSubAct α H J hJ (QuotientGroup.mk g) (Ideal.Quotient.mk J a) =
      Ideal.Quotient.mk J (quotAct α H (QuotientGroup.mk g) a) := rfl

omit [CharZero k] [Fintype H] in
theorem inclQ_equiv (I : Ideal A) (hI : IsGInvIdeal α I) (g : G)
    (z : invSubalg α H ⧸ contractIdeal α H I) :
    inclQ α H I (quotSubAct α H _ (contract_inv α H I hI) (QuotientGroup.mk g) z) =
      quotRingAct α I hI g (inclQ α H I z) := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

omit [CharZero k] [Fintype H] in
theorem fixed_rel (f : G → k) (hf : ∀ h : H, regAct h.1 f = f)
    (g₁ g₂ : G) (hr : g₁⁻¹ * g₂ ∈ H) : f g₁ = f g₂ := by
  have hh := congrFun (hf ⟨g₁⁻¹ * g₂, hr⟩) g₂
  change f ((g₁⁻¹ * g₂)⁻¹ * g₂) = f g₂ at hh
  rwa [mul_inv_rev, inv_inv, mul_comm g₂⁻¹ g₁, mul_assoc, inv_mul_cancel, mul_one] at hh

noncomputable def clusterMap (I : Ideal A) (hI : IsGInvIdeal α I)
    (e : (A ⧸ I) ≃ₗ[k] (G → k))
    (he : ∀ g z, e (quotRingAct α I hI g z) = regAct g (e z)) :
    (invSubalg α H ⧸ contractIdeal α H I) →ₗ[k] ((G ⧸ H) → k) where
  toFun z q := Quotient.liftOn' q (fun g => e (inclQ α H I z) g)
    (fun g₁ g₂ hr => fixed_rel H _ (fun h => by rw [← he, inclQ_fixed]) _ _
      (QuotientGroup.leftRel_apply.mp hr))
  map_add' a b := by
    funext q
    induction q using QuotientGroup.induction_on with
    | H g =>
      change e (inclQ α H I (a+b)) g = e (inclQ α H I a) g + e (inclQ α H I b) g
      rw [map_add,map_add]
      rfl
  map_smul' c a := by
    funext q
    induction q using QuotientGroup.induction_on with
    | H g =>
      change e (inclQ α H I (c • a)) g = c * e (inclQ α H I a) g
      rw [map_smul,map_smul]
      rfl

omit [CharZero k] [Fintype H] in
theorem clusterMap_mk (I : Ideal A) (hI : IsGInvIdeal α I)
    (e : (A ⧸ I) ≃ₗ[k] (G → k))
    (he : ∀ g z, e (quotRingAct α I hI g z) = regAct g (e z))
    (z : invSubalg α H ⧸ contractIdeal α H I) (g : G) :
    clusterMap α H I hI e he z (QuotientGroup.mk g) = e (inclQ α H I z) g := rfl

theorem cluster_contract (I : Ideal A) (hc : IsGCluster α I) :
    IsQCluster α H (contractIdeal α H I) := by
  obtain ⟨hI,e,he⟩ := hc
  refine ⟨contract_inv α H I hI, LinearEquiv.ofBijective (clusterMap α H I hI e he) ?_, ?_⟩
  · constructor
    · intro a b hab
      apply inclQ_inj α H I
      apply e.injective
      funext g
      exact congrFun hab (QuotientGroup.mk g)
    · intro f
      let z := e.symm (fun g => f (QuotientGroup.mk g))
      have hz (h : H) : quotRingAct α I hI h.1 z = z := by
        apply e.injective
        rw [he]
        have hz' : e z = fun g => f (QuotientGroup.mk g) := e.apply_symm_apply _
        rw [hz']
        funext g
        change f (QuotientGroup.mk (h.1⁻¹ * g)) = f (QuotientGroup.mk g)
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, (QuotientGroup.eq_one_iff h.1).mpr h.2,
          inv_one, one_mul]
      obtain ⟨a,ha⟩ := inclQ_surj_fixed α H I hI z hz
      refine ⟨a,?_⟩
      funext q
      induction q using QuotientGroup.induction_on with
      | H g =>
        rw [clusterMap_mk, ha]
        exact congrFun (e.apply_symm_apply _) g
  · intro q z
    induction q using QuotientGroup.induction_on with
    | H g =>
      funext r
      induction r using QuotientGroup.induction_on with
      | H t =>
        change e (inclQ α H I (quotSubAct α H _ _ (QuotientGroup.mk g) z)) t =
          clusterMap α H I hI e he z ((QuotientGroup.mk g : G ⧸ H)⁻¹ * QuotientGroup.mk t)
        rw [inclQ_equiv α H I hI, he]
        rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, clusterMap_mk]
        rfl

end OMA.Aux_mo_252356

namespace OMA.Aux_mo_252356
open OMA.S_mo_252356
open scoped BigOperators
section Split
variable {k U Q B : Type} [Field k] [CommGroup U] [CommGroup Q] [CommRing B] [Algebra k B]
variable (β : AlgAction k Q B)


theorem split_act (g : U × Q) (f : U → B) (t : U) :
    (splitTorsorAction β).act g f t = β.act g.2 (f (g.1⁻¹ * t)) := rfl

def constInv (U : Type) [CommGroup U] (b : B) : invSubalg (splitTorsorAction (H := U) β) (leftSubgroup U Q) :=
  ⟨fun _ => b, by
    intro g hg
    funext t
    change g.2 = 1 at hg
    rw [split_act, hg, act_one]⟩

theorem const_eval (a : invSubalg (splitTorsorAction (H := U) β) (leftSubgroup U Q)) (t : U) :
    constInv β U (a.1 t) = a := by
  apply Subtype.ext
  funext u
  have h := congrFun (a.2 (u*t⁻¹,1) (by rfl)) u
  change β.act 1 (a.1 ((u*t⁻¹)⁻¹ * u)) = a.1 u at h
  rw [act_one, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one] at h
  exact h

variable [Fintype U]

theorem split_free : IsFreeAction (splitTorsorAction (H := U) β) (leftSubgroup U Q) := by
  classical
  let e := (Fintype.equivFin U).symm
  refine ⟨Fintype.card U, fun i => Pi.single (M := fun _ : U => B) (e i) 1, fun i => Pi.single (M := fun _ : U => B) (e i) 1, ?_, ?_⟩
  · change (∑ i, Pi.single (M := fun _ : U => B) (e i) (1 : B) * Pi.single (M := fun _ : U => B) (e i) 1) = 1
    rw [Fintype.sum_equiv e (fun i => Pi.single (M := fun _ : U => B) (e i) (1 : B) * Pi.single (M := fun _ : U => B) (e i) 1) (fun u => (Pi.single (M := fun _ : U => B) u (1 : B)) * Pi.single (M := fun _ : U => B) u 1) (fun _ => rfl)]
    funext t
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single t]
    · simp
    · intro u _ hu
      simp [Ne.symm hu]
    · simp
  · intro g hg
    change (∑ i, Pi.single (M := fun _ : U => B) (e i) (1 : B) * (splitTorsorAction (H := U) β).act g.1 (Pi.single (M := fun _ : U => B) (e i) 1)) = 0
    rw [Fintype.sum_equiv e (fun i => Pi.single (M := fun _ : U => B) (e i) (1 : B) * (splitTorsorAction (H := U) β).act g.1 (Pi.single (M := fun _ : U => B) (e i) 1)) (fun u => (Pi.single (M := fun _ : U => B) u (1 : B)) * (splitTorsorAction (H := U) β).act g.1 (Pi.single (M := fun _ : U => B) u 1)) (fun _ => rfl)]
    funext t
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single t]
    · have h2 : g.1.2 = 1 := g.2
      have h1 : g.1.1 ≠ 1 := by
        intro hn
        apply hg
        apply Subtype.ext
        exact Prod.ext hn h2
      change (Pi.single (M := fun _ : U => B) t (1 : B)) t * β.act g.1.2 (Pi.single (M := fun _ : U => B) t (1 : B) (g.1.1⁻¹ * t)) = 0
      have hn : g.1.1⁻¹ * t ≠ t := by
        intro heq
        have heq' : g.1.1⁻¹ * t = 1 * t := by simpa using heq
        exact h1 (inv_eq_one.mp (mul_right_cancel heq'))
      simp [hn]
    · intro u _ hu
      change Pi.single (M := fun _ : U => B) u (1 : B) t * (splitTorsorAction (H := U) β).act g.1 (Pi.single (M := fun _ : U => B) u 1) t = 0
      simp [Ne.symm hu]
    · simp

theorem const_mem (I : Ideal (U → B)) (hI : IsGInvIdeal (splitTorsorAction (H := U) β) I) (f : U → B)
    (hf : f ∈ I) (t : U) : constInv β U (f t) ∈ contractIdeal (splitTorsorAction (H := U) β) (leftSubgroup U Q) I := by
  classical
  change (fun _ : U => f t) ∈ I
  have hh (u : U) : Pi.single (M := fun _ : U => B) u (f t) ∈ I := by
    have h := hI (u*t⁻¹,1) f hf
    have he : (Pi.single (M := fun _ : U => B) u (1 : B)) * (splitTorsorAction (H := U) β).act (u*t⁻¹,1) f = Pi.single (M := fun _ : U => B) u (f t) := by
      funext v
      change Pi.single (M := fun _ : U => B) u (1 : B) v * β.act 1 (f ((u*t⁻¹)⁻¹*v)) = Pi.single (M := fun _ : U => B) u (f t) v
      by_cases hv : v = u
      · subst v
        simp [mul_inv_rev, mul_assoc]
      · simp [hv]
    rw [← he]
    exact I.mul_mem_left _ h
  have hs : (∑ u : U, Pi.single (M := fun _ : U => B) u (f t)) = fun _ : U => f t := by
    funext u
    rw [Finset.sum_apply, Finset.sum_pi_single]
    simp
  rw [← hs]
  exact Submodule.sum_mem I (fun u _ => hh u)

def evalInv (t : U) : (U → B) →ₗ[k] invSubalg (splitTorsorAction (H := U) β) (leftSubgroup U Q) where
  toFun f := constInv β U (f t)
  map_add' _f _g := rfl
  map_smul' _c _f := rfl

def splitEval (I : Ideal (U → B)) (hI : IsGInvIdeal (splitTorsorAction (H := U) β) I) (t : U) :
    ((U → B) ⧸ I) →ₗ[k] (invSubalg (splitTorsorAction (H := U) β) (leftSubgroup U Q) ⧸ contractIdeal (splitTorsorAction (H := U) β) (leftSubgroup U Q) I) :=
  Submodule.mapQ (I.restrictScalars k) ((contractIdeal (splitTorsorAction (H := U) β) (leftSubgroup U Q) I).restrictScalars k)
    (evalInv β t) (fun f hf => const_mem β I hI f hf t)

theorem splitEval_mk (I : Ideal (U → B)) (hI : IsGInvIdeal (splitTorsorAction (H := U) β) I) (t : U) (f : U → B) :
    splitEval β I hI t (Ideal.Quotient.mk I f) =
      Ideal.Quotient.mk _ (constInv β U (f t)) := rfl

theorem splitEval_bij (I : Ideal (U → B)) (hI : IsGInvIdeal (splitTorsorAction (H := U) β) I) :
    Function.Bijective (LinearMap.pi (splitEval β I hI)) := by
  classical
  constructor
  · intro a b hab
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective b
    apply Ideal.Quotient.eq.mpr
    have hm (t : U) : (fun _ : U => f t - g t) ∈ I := by
      have hh := congrFun hab t
      change splitEval β I hI t (Ideal.Quotient.mk I f) =
        splitEval β I hI t (Ideal.Quotient.mk I g) at hh
      rw [splitEval_mk, splitEval_mk, Ideal.Quotient.eq] at hh
      exact hh
    have he (t : U) : Pi.single (M := fun _ : U => B) t (1 : B) * (fun _ : U => f t - g t) =
        Pi.single (M := fun _ : U => B) t (f t - g t) := by
      funext u
      by_cases hu : u = t <;> simp [hu]
    have hs : (∑ t : U, Pi.single (M := fun _ : U => B) t (f t - g t)) = f - g := by
      funext t
      rw [Finset.sum_apply, Finset.sum_pi_single]
      simp
    rw [← hs]
    exact Submodule.sum_mem I (fun t _ => by rw [← he]; exact I.mul_mem_left _ (hm t))
  · intro a
    choose f hf using (fun t => Ideal.Quotient.mk_surjective (a t))
    refine ⟨Ideal.Quotient.mk I (fun t => (f t : invSubalg (splitTorsorAction (H := U) β) (leftSubgroup U Q)).1 t), ?_⟩
    funext t
    change splitEval β I hI t (Ideal.Quotient.mk I (fun t => (f t).1 t)) = a t
    rw [splitEval_mk, const_eval, hf]

theorem splitEval_equiv (I : Ideal (U → B)) (hI : IsGInvIdeal (splitTorsorAction (H := U) β) I)
    (g : U × Q) (t : U) (z : (U → B) ⧸ I) :
    splitEval β I hI t (quotRingAct (splitTorsorAction (H := U) β) I hI g z) =
      quotSubAct (splitTorsorAction (H := U) β) (leftSubgroup U Q) _ (contract_inv (splitTorsorAction (H := U) β) (leftSubgroup U Q) I hI) (QuotientGroup.mk g)
        (splitEval β I hI (g.1⁻¹*t) z) := by
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [qact_mk, splitEval_mk, splitEval_mk, qsub_mk]
  congr 1

end Split
end OMA.Aux_mo_252356

namespace OMA.Aux_mo_252356
open OMA.S_mo_252356
section SplitCluster
variable {k U Q B : Type} [Field k] [CommGroup U] [CommGroup Q] [CommRing B] [Algebra k B]
variable [Fintype U] (β : AlgAction k Q B)

def qmk (U : Type) [CommGroup U] (q : Q) : (U × Q) ⧸ leftSubgroup U Q :=
  QuotientGroup.mk (1,q)

omit [Fintype U] in
theorem qmk_eq (g : U × Q) :
    qmk U g.2 = (QuotientGroup.mk g : (U × Q) ⧸ leftSubgroup U Q) := by
  apply QuotientGroup.eq.mpr
  change g.2⁻¹ * g.2 = 1
  exact inv_mul_cancel _

omit [Fintype U] in
theorem qmk_bij : Function.Bijective (qmk (Q := Q) U) := by
  constructor
  · intro a b hab
    have hh := QuotientGroup.eq.mp hab
    change a⁻¹ * b = 1 at hh
    exact inv_mul_eq_one.mp hh
  · intro q
    induction q using QuotientGroup.induction_on with
    | H g => exact ⟨g.2, qmk_eq g⟩

omit [Fintype U] in
theorem qmk_reg (g : U × Q) (q : Q) :
    (QuotientGroup.mk g : (U × Q) ⧸ leftSubgroup U Q)⁻¹ * qmk U q =
      qmk U (g.2⁻¹ * q) := by
  rw [qmk, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
  exact (qmk_eq (g⁻¹ * (1,q))).symm

def splitClusterMap (I : Ideal (U → B))
    (hI : IsGInvIdeal (splitTorsorAction (H := U) β) I)
    (e : (invSubalg (splitTorsorAction (H := U) β) (leftSubgroup U Q) ⧸
      contractIdeal (splitTorsorAction (H := U) β) (leftSubgroup U Q) I) ≃ₗ[k]
      (((U × Q) ⧸ leftSubgroup U Q) → k)) :
    ((U → B) ⧸ I) →ₗ[k] ((U × Q) → k) where
  toFun z g := e (splitEval β I hI g.1 z) (qmk U g.2)
  map_add' a b := by
    funext g
    change e (splitEval β I hI g.1 (a+b)) (qmk U g.2) =
      e (splitEval β I hI g.1 a) (qmk U g.2) + e (splitEval β I hI g.1 b) (qmk U g.2)
    rw [(splitEval β I hI g.1).map_add, e.map_add]
    rfl
  map_smul' c a := by
    funext g
    change e (splitEval β I hI g.1 (c • a)) (qmk U g.2) =
      c * e (splitEval β I hI g.1 a) (qmk U g.2)
    rw [(splitEval β I hI g.1).map_smul, e.map_smul]
    rfl

theorem split_cluster_back (I : Ideal (U → B))
    (hI : IsGInvIdeal (splitTorsorAction (H := U) β) I)
    (hc : IsQCluster (splitTorsorAction (H := U) β) (leftSubgroup U Q)
        (contractIdeal (splitTorsorAction (H := U) β) (leftSubgroup U Q) I)) :
    IsGCluster (splitTorsorAction (H := U) β) I := by
  classical
  obtain ⟨hJ,e,he⟩ := hc
  let E := splitClusterMap β I hI e
  refine ⟨hI, LinearEquiv.ofBijective E ?_, ?_⟩
  · constructor
    · intro a b hab
      apply (splitEval_bij β I hI).1
      funext t
      change splitEval β I hI t a = splitEval β I hI t b
      apply e.injective
      funext q
      obtain ⟨r,rfl⟩ := (qmk_bij (U := U) (Q := Q)).2 q
      exact congrFun hab (t,r)
    · intro f
      let eq := Equiv.ofBijective (qmk (Q := Q) U) qmk_bij
      let a := fun t : U => e.symm (fun q => f (t,eq.symm q))
      obtain ⟨z,hz⟩ := (splitEval_bij β I hI).2 a
      refine ⟨z,?_⟩
      funext g
      change e (splitEval β I hI g.1 z) (qmk U g.2) = f g
      have hh : splitEval β I hI g.1 z = a g.1 := congrFun hz g.1
      rw [hh]
      change e (e.symm _) _ = _
      rw [e.apply_symm_apply]
      change f (g.1,eq.symm (eq g.2)) = f g
      rw [eq.symm_apply_apply]
  · intro g z
    funext t
    change e (splitEval β I hI t.1 (quotRingAct (splitTorsorAction (H := U) β) I hI g z))
        (qmk U t.2) =
      e (splitEval β I hI (g.1⁻¹ * t.1) z) (qmk U (g.2⁻¹ * t.2))
    rw [splitEval_equiv, he]
    change e (splitEval β I hI (g.1⁻¹ * t.1) z)
      ((QuotientGroup.mk g : (U × Q) ⧸ leftSubgroup U Q)⁻¹ * qmk U t.2) = _
    rw [qmk_reg]

end SplitCluster
end OMA.Aux_mo_252356

theorem OMA.solution : type_of% @OMA.S_mo_252356.main := by
  classical
  open OMA.S_mo_252356 OMA.Aux_mo_252356 in
  constructor
  · intro k _ _ G _ _ A _ _ α H _ hf
    exact ⟨fun I hI => ⟨contract_inv α H I hI, extend_contract α H hf I hI⟩,
      fun J hJ => ⟨extend_inv α H J hJ, contract_extend α H J⟩,
      fun I hI => ⟨quotInv_bij α H I hI, free_quot α H hf I hI⟩,
      fun I hc => cluster_contract α H I hc⟩
  · intro k _ _ H Q _ _ _ _ B _ _ β
    dsimp only
    let : Fintype (leftSubgroup H Q) := Fintype.ofFinite _
    refine ⟨split_free (U := H) β, ?_⟩
    intro I hI
    exact ⟨cluster_contract _ _ I, split_cluster_back β I hI⟩
