import OMAStatements.S_mo_375819

open OMA.S_mo_375819

namespace Mo375819Proof

section BasicHelpers

private lemma tauPow_false {Y : Type} (P : PrincipalC2Bundle Y) (x : P.X) :
    tauPow P false x = x := rfl

private lemma tauPow_true {Y : Type} (P : PrincipalC2Bundle Y) (x : P.X) :
    tauPow P true x = P.tau x := rfl

private lemma tauPow_proj {Y : Type} (P : PrincipalC2Bundle Y) (b : Bool) (x : P.X) :
    P.proj (tauPow P b x) = P.proj x := by
  cases b with
  | false => rfl
  | true => exact P.proj_tau x

private lemma tauPow_comp {Y : Type} (P : PrincipalC2Bundle Y) (b₁ b₂ : Bool) (x : P.X) :
    tauPow P b₁ (tauPow P b₂ x) = tauPow P (xor b₁ b₂) x := by
  cases b₁ <;> cases b₂ <;> simp [tauPow, P.tau_invol]

private lemma eq_tau_of_ne {Y : Type} (P : PrincipalC2Bundle Y) {x₁ x₂ : P.X}
    (hp : P.proj x₁ = P.proj x₂) (hne : x₁ ≠ x₂) : x₁ = P.tau x₂ :=
  (P.fiber_trans x₁ x₂ hp).resolve_left hne

private lemma tau_eq_iff_ne {Y : Type} (P : PrincipalC2Bundle Y) {x₁ x₂ : P.X}
    (hp : P.proj x₁ = P.proj x₂) : P.tau x₁ = x₂ ↔ x₁ ≠ x₂ := by
  constructor
  · intro h heq
    rw [heq] at h
    exact P.tau_free x₂ h
  · intro hne
    have h := eq_tau_of_ne P hp hne
    rw [h, P.tau_invol]

private lemma orth_ext {N : ℕ} {A B : Orthogonal2N N} (h : A.toFun = B.toFun) : A = B := by
  have hinv : A.invFun = B.invFun := by
    funext v
    have h1 := A.left_inv (B.invFun v)
    rw [h, B.right_inv] at h1
    exact h1
  cases A; cases B; dsimp only at h hinv
  subst h; subst hinv; rfl

private lemma unitary_ext {N : ℕ} {A B : UnitaryN N} (h : A.toOrth.toFun = B.toOrth.toFun) :
    A = B := by
  cases A; cases B; dsimp only at h
  have ho : _ = _ := orth_ext h
  subst ho; rfl

private lemma ur_ext {N : ℕ} {A B : URGroup N}
    (ho : A.toOrth.toFun = B.toOrth.toFun) (hp : A.parity = B.parity) : A = B := by
  cases A; cases B; dsimp only at ho hp
  have h1 := orth_ext ho
  subst h1; subst hp; rfl

private lemma orth_map_zero {N : ℕ} (A : Orthogonal2N N) : A.toFun 0 = 0 := by
  have h00 := A.map_add 0 0
  rw [add_zero] at h00
  have h01 := congrArg (fun x => x + -(A.toFun 0)) h00
  simpa only [add_neg_cancel, add_assoc, add_zero] using h01.symm

private lemma orth_map_neg {N : ℕ} (A : Orthogonal2N N) (v : Fin N → ℂ) :
    A.toFun (-v) = -(A.toFun v) := by
  have h0 := A.map_add v (-v)
  rw [add_neg_cancel, orth_map_zero] at h0
  exact eq_neg_of_add_eq_zero_right h0.symm

private lemma stdConj_invol {N : ℕ} (v : Fin N → ℂ) : stdConj (stdConj v) = v := by
  funext k; exact Complex.conj_conj (v k)

private lemma stdConj_add {N : ℕ} (u v : Fin N → ℂ) :
    stdConj (u + v) = stdConj u + stdConj v := by
  funext k; exact map_add (starRingEnd ℂ) (u k) (v k)

private lemma stdConj_smul {N : ℕ} (r : ℝ) (v : Fin N → ℂ) :
    stdConj (fun k => (r : ℂ) * v k) = fun k => (r : ℂ) * stdConj v k := by
  funext k; simp only [stdConj, map_mul, Complex.conj_ofReal]

private lemma stdConj_inner {N : ℕ} (u v : Fin N → ℂ) :
    realInner (stdConj u) (stdConj v) = realInner u v := by
  unfold realInner stdConj
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Complex.conj_re, Complex.conj_im, mul_neg, neg_mul, neg_neg]

private lemma stdConj_stdJ {N : ℕ} (v : Fin N → ℂ) :
    stdConj (stdJ v) = -(stdJ (stdConj v)) := by
  funext k
  simp only [stdConj, stdJ, Pi.neg_apply, map_mul, Complex.conj_I, neg_mul]

private def orthConj (N : ℕ) : Orthogonal2N N where
  toFun := stdConj
  invFun := stdConj
  left_inv := stdConj_invol
  right_inv := stdConj_invol
  map_add := stdConj_add
  map_smul := stdConj_smul
  preserves_inner := stdConj_inner

private def urConj (N : ℕ) : URGroup N where
  toOrth := orthConj N
  parity := true
  J_compat := fun v => stdConj_stdJ v

private def unitaryToUR {N : ℕ} (U : UnitaryN N) : URGroup N where
  toOrth := U.toOrth
  parity := false
  J_compat := fun v => U.comm_J v

private def unitaryConjPow {N : ℕ} : Bool → UnitaryN N → UnitaryN N
  | false, U => U
  | true, U => unitaryConj U

private lemma unitaryConj_invol {N : ℕ} (U : UnitaryN N) :
    unitaryConj (unitaryConj U) = U := by
  apply unitary_ext
  funext v
  change stdConj (stdConj (U.toOrth.toFun (stdConj (stdConj v)))) = U.toOrth.toFun v
  rw [stdConj_invol, stdConj_invol]

private lemma unitaryConj_one (N : ℕ) : unitaryConj (unitaryOne N) = unitaryOne N := by
  apply unitary_ext
  funext v
  change stdConj (stdConj v) = v
  exact stdConj_invol v

private lemma unitaryConj_mul {N : ℕ} (A B : UnitaryN N) :
    unitaryConj (unitaryMul A B) = unitaryMul (unitaryConj A) (unitaryConj B) := by
  apply unitary_ext
  funext v
  change stdConj (A.toOrth.toFun (B.toOrth.toFun (stdConj v))) =
    stdConj (A.toOrth.toFun (stdConj (stdConj (B.toOrth.toFun (stdConj v)))))
  rw [stdConj_invol]

private lemma unitaryConjPow_comp {N : ℕ} (b₁ b₂ : Bool) (U : UnitaryN N) :
    unitaryConjPow b₁ (unitaryConjPow b₂ U) = unitaryConjPow (xor b₁ b₂) U := by
  cases b₁ <;> cases b₂ <;> simp [unitaryConjPow, unitaryConj_invol]

private lemma unitaryConjPow_one (N : ℕ) (b : Bool) :
    unitaryConjPow b (unitaryOne N) = unitaryOne N := by
  cases b <;> simp [unitaryConjPow, unitaryConj_one]

private lemma unitaryConjPow_mul {N : ℕ} (b : Bool) (A B : UnitaryN N) :
    unitaryConjPow b (unitaryMul A B) = unitaryMul (unitaryConjPow b A) (unitaryConjPow b B) := by
  cases b <;> simp [unitaryConjPow, unitaryConj_mul]

private def urFromUnitary {N : ℕ} (U : UnitaryN N) (b : Bool) : URGroup N :=
  if b then urMul (unitaryToUR U) (urConj N) else unitaryToUR U

private lemma urFromUnitary_parity {N : ℕ} (U : UnitaryN N) (b : Bool) :
    (urFromUnitary U b).parity = b := by
  cases b <;> rfl

private def urUnitaryPart {N : ℕ} (A : URGroup N) : UnitaryN N where
  toOrth := if A.parity then orthMul A.toOrth (orthConj N) else A.toOrth
  comm_J := fun v => by
    cases hA : A.parity
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h := A.J_compat v
      simp only [hA, Bool.false_eq_true, ↓reduceIte] at h
      exact h
    · simp only [↓reduceIte]
      change A.toOrth.toFun (stdConj (stdJ v)) = stdJ (A.toOrth.toFun (stdConj v))
      rw [stdConj_stdJ, orth_map_neg]
      have h := A.J_compat (stdConj v)
      simp only [hA, ↓reduceIte] at h
      rw [h, neg_neg]

private lemma urUnitaryPart_urFromUnitary {N : ℕ} (U : UnitaryN N) (b : Bool) :
    urUnitaryPart (urFromUnitary U b) = U := by
  apply unitary_ext
  cases b
  · rfl
  · funext v
    change U.toOrth.toFun (stdConj (stdConj v)) = U.toOrth.toFun v
    rw [stdConj_invol]

private lemma urFromUnitary_urUnitaryPart {N : ℕ} (A : URGroup N) :
    urFromUnitary (urUnitaryPart A) A.parity = A := by
  apply ur_ext
  · cases hA : A.parity
    · simp only [urFromUnitary, urUnitaryPart, hA, Bool.false_eq_true, ↓reduceIte, unitaryToUR]
    · funext v
      simp only [urFromUnitary, urUnitaryPart, hA, ↓reduceIte, urMul, unitaryToUR, urConj,
        orthMul, orthConj]
      rw [stdConj_invol]
  · exact urFromUnitary_parity _ _

private lemma urMul_urFromUnitary {N : ℕ} (U₁ U₂ : UnitaryN N) (b₁ b₂ : Bool) :
    urMul (urFromUnitary U₁ b₁) (urFromUnitary U₂ b₂) =
      urFromUnitary (unitaryMul U₁ (unitaryConjPow b₁ U₂)) (xor b₁ b₂) := by
  apply ur_ext
  · cases b₁ <;> cases b₂ <;> funext v <;>
      simp [urFromUnitary, urMul, unitaryToUR, urConj, orthMul, orthConj,
        unitaryMul, unitaryConjPow, unitaryConj, stdConj_invol]
  · cases b₁ <;> cases b₂ <;> rfl

private lemma urFromUnitary_one (N : ℕ) : urFromUnitary (unitaryOne N) false = urOne N := by
  apply ur_ext <;> rfl

end BasicHelpers

section Part1Descent

variable {Y : Type} (P : PrincipalC2Bundle Y)

/-- Fiber of the quotient real vector bundle E / C2 over y in Y. -/
private structure QuotFiber (E : RealVecBundle P) (y : Y) where
  sec : ∀ x : P.X, P.proj x = y → E.Fiber x
  equivar : ∀ x (hx : P.proj x = y),
    sec (P.tau x) ((P.proj_tau x).trans hx) = E.antilin x (sec x hx)

private lemma quotFiber_ext {E : RealVecBundle P} {y : Y} {s₁ s₂ : QuotFiber P E y}
    (h : ∀ x hx, s₁.sec x hx = s₂.sec x hx) : s₁ = s₂ := by
  cases s₁; cases s₂; congr; funext x hx; exact h x hx

private lemma realVec_antilin_zero (E : RealVecBundle P) (x : P.X) :
    letI := E.instAdd x; letI := E.instAdd (P.tau x)
    E.antilin x 0 = 0 := by
  let := E.instAdd x
  let := E.instAdd (P.tau x)
  have h00 := E.antilin_add x 0 0
  rw [add_zero] at h00
  have h01 := congrArg (fun z => z + -(E.antilin x 0)) h00
  simpa only [add_neg_cancel, add_assoc, add_zero] using h01.symm

private lemma realVec_antilin_neg (E : RealVecBundle P) (x : P.X) (v : E.Fiber x) :
    letI := E.instAdd x; letI := E.instAdd (P.tau x)
    E.antilin x (-v) = -(E.antilin x v) := by
  let := E.instAdd x
  let := E.instAdd (P.tau x)
  have h0 := E.antilin_add x v (-v)
  rw [add_neg_cancel, realVec_antilin_zero] at h0
  exact eq_neg_of_add_eq_zero_right h0.symm

private abbrev quotFiberZero (E : RealVecBundle P) (y : Y) : QuotFiber P E y := {
  sec := fun x _ => letI := E.instAdd x; 0
  equivar := fun x _ => (realVec_antilin_zero P E x).symm
}

private abbrev quotFiberAdd (E : RealVecBundle P) (y : Y)
    (s₁ s₂ : QuotFiber P E y) : QuotFiber P E y := {
  sec := fun x hx => letI := E.instAdd x; s₁.sec x hx + s₂.sec x hx
  equivar := fun x hx => by rw [s₁.equivar, s₂.equivar, E.antilin_add]
}

private abbrev quotFiberNeg (E : RealVecBundle P) (y : Y)
    (s : QuotFiber P E y) : QuotFiber P E y := {
  sec := fun x hx => letI := E.instAdd x; -(s.sec x hx)
  equivar := fun x hx => by rw [s.equivar, realVec_antilin_neg]
}

private abbrev quotFiberAddCommGroup (E : RealVecBundle P) (y : Y) :
    AddCommGroup (QuotFiber P E y) := {
  zero := quotFiberZero P E y
  add := quotFiberAdd P E y
  neg := quotFiberNeg P E y
  add_assoc := fun s₁ s₂ s₃ => quotFiber_ext P fun x hx => by
    let := E.instAdd x; exact add_assoc _ _ _
  zero_add := fun s => quotFiber_ext P fun x hx => by
    let := E.instAdd x; exact zero_add _
  add_zero := fun s => quotFiber_ext P fun x hx => by
    let := E.instAdd x; exact add_zero _
  nsmul := @nsmulRec _ ⟨quotFiberZero P E y⟩ ⟨quotFiberAdd P E y⟩
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := @zsmulRec _ ⟨quotFiberZero P E y⟩ ⟨quotFiberAdd P E y⟩ ⟨quotFiberNeg P E y⟩
    (@nsmulRec _ ⟨quotFiberZero P E y⟩ ⟨quotFiberAdd P E y⟩)
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  neg_add_cancel := fun s => quotFiber_ext P fun x hx => by
    let := E.instAdd x; exact neg_add_cancel _
  add_comm := fun s₁ s₂ => quotFiber_ext P fun x hx => by
    let := E.instAdd x; exact add_comm _ _
}

private abbrev quotFiberModule (E : RealVecBundle P) (y : Y) :
    @Module ℝ (QuotFiber P E y) _ (quotFiberAddCommGroup P E y).toAddCommMonoid :=
  letI : AddCommGroup (QuotFiber P E y) := quotFiberAddCommGroup P E y
  {
  smul := fun r s => {
    sec := fun x hx =>
      letI := E.instAdd x; letI := E.instMod x
      (r : ℂ) • s.sec x hx
    equivar := fun x hx => by
      rw [s.equivar, E.antilin_smul, Complex.conj_ofReal]
  }
  one_smul := fun s => quotFiber_ext P fun x hx => by
    let := E.instAdd x; let := E.instMod x
    change (1 : ℂ) • s.sec x hx = s.sec x hx; exact one_smul ℂ _
  mul_smul := fun r₁ r₂ s => quotFiber_ext P fun x hx => by
    let := E.instAdd x; let := E.instMod x
    change ((r₁ * r₂ : ℝ) : ℂ) • s.sec x hx = (r₁ : ℂ) • ((r₂ : ℂ) • s.sec x hx)
    rw [Complex.ofReal_mul, mul_smul]
  smul_zero := fun r => quotFiber_ext P fun x hx => by
    let := E.instAdd x; let := E.instMod x
    exact smul_zero (r : ℂ)
  smul_add := fun r s₁ s₂ => quotFiber_ext P fun x hx => by
    let := E.instAdd x; let := E.instMod x
    exact smul_add (r : ℂ) _ _
  add_smul := fun r₁ r₂ s => quotFiber_ext P fun x hx => by
    let := E.instAdd x; let := E.instMod x
    change ((r₁ + r₂ : ℝ) : ℂ) • s.sec x hx = (r₁ : ℂ) • s.sec x hx + (r₂ : ℂ) • s.sec x hx
    rw [Complex.ofReal_add, add_smul]
  zero_smul := fun s => quotFiber_ext P fun x hx => by
    let := E.instAdd x; let := E.instMod x
    change ((0 : ℝ) : ℂ) • s.sec x hx = 0
    rw [Complex.ofReal_zero, zero_smul]
  }

private lemma quotFiberModule_smul_sec (E : RealVecBundle P) (y : Y) (r : ℝ)
    (s : QuotFiber P E y) (x' : P.X) (hx' : P.proj x' = y) :
    (@HSMul.hSMul ℝ (QuotFiber P E y) (QuotFiber P E y)
      (@instHSMul _ _ (quotFiberModule P E y).toSMul) r s).sec x' hx' =
      @HSMul.hSMul ℂ (E.Fiber x') (E.Fiber x')
        (@instHSMul _ _ (E.instMod x').toSMul) (r : ℂ) (s.sec x' hx') := rfl

/-- Quotient of a Real vector bundle E on X to an L-twisted complex bundle on Y. -/
private noncomputable def quotientReal (E : RealVecBundle P) : TwistedComplexBundle P where
  Fiber := QuotFiber P E
  instAdd := quotFiberAddCommGroup P E
  instMod := quotFiberModule P E
  J := fun y x _ s => {
    sec := fun x' hx' =>
      letI := E.instAdd x'; letI := E.instMod x'
      letI := Classical.decEq P.X
      if x' = x then Complex.I • s.sec x' hx' else (-Complex.I) • s.sec x' hx'
    equivar := fun x' hx' => by
      let := Classical.decEq P.X
      let := E.instAdd x'; let := E.instMod x'
      let := E.instAdd (P.tau x'); let := E.instMod (P.tau x')
      by_cases hxx : x' = x
      · have hneq : P.tau x' ≠ x := by rw [hxx]; exact P.tau_free x
        rw [if_pos hxx, if_neg hneq, s.equivar, E.antilin_smul, Complex.conj_I]
      · have htx : P.tau x' = x := by
          have := (tau_eq_iff_ne P (hx'.trans (by assumption : P.proj x = y).symm)).mpr hxx
          exact this
        rw [if_neg hxx, if_pos htx, s.equivar, E.antilin_smul, map_neg, Complex.conj_I, neg_neg]
  }
  J_add := fun y x _ u v => quotFiber_ext P fun x' hx' => by
    let := Classical.decEq P.X
    let := E.instAdd x'; let := E.instMod x'
    change (if x' = x then Complex.I • (u.sec x' hx' + v.sec x' hx')
      else (-Complex.I) • (u.sec x' hx' + v.sec x' hx')) =
      (if x' = x then Complex.I • u.sec x' hx' else (-Complex.I) • u.sec x' hx') +
      (if x' = x then Complex.I • v.sec x' hx' else (-Complex.I) • v.sec x' hx')
    split_ifs <;> exact smul_add _ _ _
  J_smul := fun y x _ r v => quotFiber_ext P fun x' hx' => by
    dsimp only
    rw [quotFiberModule_smul_sec, quotFiberModule_smul_sec]
    dsimp only
    split_ifs
    · exact (@mul_smul ℂ (E.Fiber x') _ (E.instMod x').toMulAction.toSemigroupAction Complex.I (r : ℂ) (v.sec x' hx')).symm.trans
        ((congrArg (fun c => @HSMul.hSMul _ _ _ (@instHSMul _ _ (E.instMod x').toSMul) c (v.sec x' hx'))
          (mul_comm Complex.I (r : ℂ))).trans
          (@mul_smul ℂ (E.Fiber x') _ (E.instMod x').toMulAction.toSemigroupAction (r : ℂ) Complex.I (v.sec x' hx')))
    · exact (@mul_smul ℂ (E.Fiber x') _ (E.instMod x').toMulAction.toSemigroupAction (-Complex.I) (r : ℂ) (v.sec x' hx')).symm.trans
        ((congrArg (fun c => @HSMul.hSMul _ _ _ (@instHSMul _ _ (E.instMod x').toSMul) c (v.sec x' hx'))
          (mul_comm (-Complex.I) (r : ℂ))).trans
          (@mul_smul ℂ (E.Fiber x') _ (E.instMod x').toMulAction.toSemigroupAction (r : ℂ) (-Complex.I) (v.sec x' hx')))
  J_sq := fun y x _ v => quotFiber_ext P fun x' hx' => by
    let := Classical.decEq P.X
    let := E.instAdd x'; let := E.instMod x'
    dsimp only
    split_ifs
    · rw [← mul_smul, Complex.I_mul_I, neg_one_smul]; rfl
    · rw [← mul_smul, neg_mul_neg, Complex.I_mul_I, neg_one_smul]; rfl
  J_tau := fun y x hx v => quotFiber_ext P fun x' hx' => by
    let := Classical.decEq P.X
    let := E.instAdd x'; let := E.instMod x'
    change (if x' = P.tau x then Complex.I • v.sec x' hx' else (-Complex.I) • v.sec x' hx') =
      -(if x' = x then Complex.I • v.sec x' hx' else (-Complex.I) • v.sec x' hx')
    by_cases hxx : x' = x
    · have hneq : x' ≠ P.tau x := by rw [hxx]; exact (P.tau_free x).symm
      rw [if_neg hneq, if_pos hxx, neg_smul]
    · have htx : x' = P.tau x := eq_tau_of_ne P (hx'.trans hx.symm) hxx
      rw [if_pos htx, if_neg hxx, neg_smul, neg_neg]

private abbrev twistedComplexModule (V : TwistedComplexBundle P) (x : P.X) :
    @Module ℂ (V.Fiber (P.proj x)) _ (V.instAdd (P.proj x)).toAddCommMonoid := by
  letI : AddCommGroup (V.Fiber (P.proj x)) := V.instAdd (P.proj x)
  letI : Module ℝ (V.Fiber (P.proj x)) := V.instMod (P.proj x)
  let Jx := V.J (P.proj x) x rfl
  have hJadd : ∀ u v, Jx (u + v) = Jx u + Jx v := V.J_add (P.proj x) x rfl
  have hJsmul : ∀ (r : ℝ) v, Jx (r • v) = r • Jx v := V.J_smul (P.proj x) x rfl
  have hJsq : ∀ v, Jx (Jx v) = -v := V.J_sq (P.proj x) x rfl
  have hJzero : Jx 0 = 0 := by
    have h := hJsmul 0 0; rw [zero_smul, zero_smul] at h; exact h
  refine {
    smul := fun c v => c.re • v + c.im • Jx v
    one_smul := fun v => by
      change (1 : ℂ).re • v + (1 : ℂ).im • Jx v = v
      simp only [Complex.one_re, Complex.one_im, one_smul, zero_smul, add_zero]
    mul_smul := fun c₁ c₂ v => by
      change (c₁ * c₂).re • v + (c₁ * c₂).im • Jx v =
        c₁.re • (c₂.re • v + c₂.im • Jx v) + c₁.im • Jx (c₂.re • v + c₂.im • Jx v)
      rw [hJadd, hJsmul, hJsmul, hJsq, smul_add, smul_add, smul_neg, smul_neg,
        ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul,
        Complex.mul_re, Complex.mul_im, sub_smul, add_smul, sub_eq_add_neg]
      rw [add_assoc ((c₁.re * c₂.re) • v), add_comm (-((c₁.im * c₂.im) • v)),
        add_assoc ((c₁.re * c₂.im) • Jx v), ← add_assoc ((c₁.re * c₂.re) • v)]
    smul_zero := fun c => by
      change c.re • (0 : V.Fiber (P.proj x)) + c.im • Jx 0 = 0
      rw [hJzero, smul_zero, smul_zero, add_zero]
    smul_add := fun c u v => by
      change c.re • (u + v) + c.im • Jx (u + v) =
        (c.re • u + c.im • Jx u) + (c.re • v + c.im • Jx v)
      rw [hJadd, smul_add, smul_add, add_add_add_comm]
    add_smul := fun c₁ c₂ v => by
      change (c₁ + c₂).re • v + (c₁ + c₂).im • Jx v =
        (c₁.re • v + c₁.im • Jx v) + (c₂.re • v + c₂.im • Jx v)
      rw [Complex.add_re, Complex.add_im, add_smul, add_smul, add_add_add_comm]
    zero_smul := fun v => by
      change (0 : ℂ).re • v + (0 : ℂ).im • Jx v = 0
      simp only [Complex.zero_re, Complex.zero_im, zero_smul, add_zero]
  }

private lemma cast_add_fiber {α : Type} (F : α → Type) (hAdd : ∀ a, AddCommGroup (F a))
    {a b : α} (h : a = b) (u v : F a) :
    cast (congrArg F h) (@HAdd.hAdd _ _ _ (@instHAdd _ (hAdd a).toAdd) u v) =
      @HAdd.hAdd _ _ _ (@instHAdd _ (hAdd b).toAdd)
        (cast (congrArg F h) u) (cast (congrArg F h) v) := by
  cases h; rfl

private lemma cast_smul_fiber {α : Type} (F : α → Type) (hAdd : ∀ a, AddCommGroup (F a))
    (hMod : ∀ a, @Module ℝ (F a) _ (hAdd a).toAddCommMonoid)
    {a b : α} (h : a = b) (r : ℝ) (v : F a) :
    cast (congrArg F h) (@HSMul.hSMul _ _ _ (@instHSMul _ _ (hMod a).toSMul) r v) =
      @HSMul.hSMul _ _ _ (@instHSMul _ _ (hMod b).toSMul) r (cast (congrArg F h) v) := by
  cases h; rfl

private lemma cast_J_fiber (V : TwistedComplexBundle P) {y₁ y₂ : Y} (hy : y₁ = y₂)
    (x : P.X) (hx : P.proj x = y₁) (v : V.Fiber y₁) :
    cast (congrArg V.Fiber hy) (V.J y₁ x hx v) =
      V.J y₂ x (hx.trans hy) (cast (congrArg V.Fiber hy) v) := by
  cases hy; rfl

private lemma cast_neg_fiber {α : Type} (F : α → Type) (hAdd : ∀ a, AddCommGroup (F a))
    {a b : α} (h : a = b) (v : F a) :
    cast (congrArg F h) (@Neg.neg _ (hAdd a).toNeg v) =
      @Neg.neg _ (hAdd b).toNeg (cast (congrArg F h) v) := by
  cases h; rfl

/-- Pullback of an L-twisted complex bundle V on Y to a Real vector bundle on (X, tau). -/
private def pullbackTwisted (V : TwistedComplexBundle P) : RealVecBundle P where
  Fiber := fun x => V.Fiber (P.proj x)
  instAdd := fun x => V.instAdd (P.proj x)
  instMod := twistedComplexModule P V
  antilin := fun x v => cast (congrArg V.Fiber (P.proj_tau x).symm) v
  antilin_add := fun x u v => cast_add_fiber V.Fiber V.instAdd (P.proj_tau x).symm u v
  antilin_smul := fun x c v => by
    let : AddCommGroup (V.Fiber (P.proj x)) := V.instAdd (P.proj x)
    let : Module ℝ (V.Fiber (P.proj x)) := V.instMod (P.proj x)
    let : AddCommGroup (V.Fiber (P.proj (P.tau x))) := V.instAdd (P.proj (P.tau x))
    let : Module ℝ (V.Fiber (P.proj (P.tau x))) := V.instMod (P.proj (P.tau x))
    change cast (congrArg V.Fiber (P.proj_tau x).symm)
        (c.re • v + c.im • V.J (P.proj x) x rfl v) =
      (starRingEnd ℂ c).re • cast (congrArg V.Fiber (P.proj_tau x).symm) v +
        (starRingEnd ℂ c).im • V.J (P.proj (P.tau x)) (P.tau x) rfl
          (cast (congrArg V.Fiber (P.proj_tau x).symm) v)
    rw [cast_add_fiber V.Fiber V.instAdd (P.proj_tau x).symm,
      cast_smul_fiber V.Fiber V.instAdd V.instMod (P.proj_tau x).symm,
      cast_smul_fiber V.Fiber V.instAdd V.instMod (P.proj_tau x).symm,
      Complex.conj_re, Complex.conj_im]
    congr 1
    have hJt := V.J_tau (P.proj x) x rfl v
    have hJt' : V.J (P.proj x) x rfl v = -(V.J (P.proj x) (P.tau x) (P.proj_tau x) v) := by
      rw [hJt, neg_neg]
    rw [hJt', cast_neg_fiber V.Fiber V.instAdd (P.proj_tau x).symm,
      cast_J_fiber P V (P.proj_tau x).symm (P.tau x) (P.proj_tau x) v, smul_neg, neg_smul]
  antilin_invol := fun x v => by
    rw [cast_cast]

private noncomputable def roundTripRealIso (E : RealVecBundle P) :
    RealBundleIso (pullbackTwisted P (quotientReal P E)) E := by
  letI := Classical.decEq P.X
  refine {
    toFun := fun x s => s.sec x rfl
    invFun := fun x v => {
      sec := fun x' hx' =>
        if h : x' = x then cast (congrArg E.Fiber h.symm) v
        else cast (congrArg E.Fiber (eq_tau_of_ne P hx' h).symm) (E.antilin x v)
      equivar := fun x' hx' => by
        by_cases h : x' = x
        · have hneq : P.tau x' ≠ x := by rw [h]; exact P.tau_free x
          rw [dif_pos h, dif_neg hneq]
          subst h
          rfl
        · have htx : P.tau x' = x := (tau_eq_iff_ne P hx').mpr h
          have hx't : x' = P.tau x := eq_tau_of_ne P hx' h
          rw [dif_neg h, dif_pos htx]
          subst hx't
          rw [cast_eq, E.antilin_invol x v]
    }
    left_inv := fun x s => quotFiber_ext P fun x' hx' => by
      dsimp only
      by_cases h : x' = x
      · rw [dif_pos h]; subst h; rfl
      · rw [dif_neg h]
        have hx't : x' = P.tau x := eq_tau_of_ne P hx' h
        subst hx't
        exact (s.equivar x rfl).symm
    right_inv := fun x v => by
      dsimp only
      rw [dif_pos rfl]; rfl
    map_add := fun x u v => rfl
    map_smul := fun x c s => by
      let := E.instAdd x; let := E.instMod x
      change (c.re : ℂ) • s.sec x rfl +
          (c.im : ℂ) • (if x = x then Complex.I • s.sec x rfl else (-Complex.I) • s.sec x rfl) =
        c • s.sec x rfl
      rw [if_pos rfl, ← mul_smul, ← add_smul, Complex.re_add_im]
    map_antilin := fun x s => by
      dsimp only [pullbackTwisted, quotientReal]
      have hsec : ∀ {y₁ y₂ : Y} (hy : y₁ = y₂) (q : QuotFiber P E y₁) (z : P.X) (hz : P.proj z = y₂),
          (cast (congrArg (QuotFiber P E) hy) q).sec z hz = q.sec z (hz.trans hy.symm) := by
        intro y₁ y₂ hy q z hz; cases hy; rfl
      rw [hsec (P.proj_tau x).symm s (P.tau x) rfl]
      exact s.equivar x rfl
  }

private noncomputable def roundTripTwistedIso (V : TwistedComplexBundle P) :
    TwistedComplexIso (quotientReal P (pullbackTwisted P V)) V := by
  let x₀ : Y → P.X := fun y => Classical.choose (P.proj_surj y)
  have hx₀ : ∀ y, P.proj (x₀ y) = y := fun y => Classical.choose_spec (P.proj_surj y)
  have hindep : ∀ (y : Y) (s : QuotFiber P (pullbackTwisted P V) y) (x : P.X) (hx : P.proj x = y),
      cast (congrArg V.Fiber hx) (s.sec x hx) =
        cast (congrArg V.Fiber (hx₀ y)) (s.sec (x₀ y) (hx₀ y)) := by
    intro y s x hx
    rcases P.fiber_trans x (x₀ y) (hx.trans (hx₀ y).symm) with rfl | rfl
    · rfl
    · rw [s.equivar (x₀ y) (hx₀ y)]
      dsimp only [pullbackTwisted]
      rw [cast_cast]
  refine {
    toFun := fun y s => cast (congrArg V.Fiber (hx₀ y)) (s.sec (x₀ y) (hx₀ y))
    invFun := fun y v => {
      sec := fun x hx => cast (congrArg V.Fiber hx.symm) v
      equivar := fun x hx => by
        dsimp only [pullbackTwisted]
        rw [cast_cast]
    }
    left_inv := fun y s => quotFiber_ext P fun x hx => by
      have hcc : ∀ {α β : Type} (h₁ : α = β) (h₂ : β = α) (a : α), cast h₂ (cast h₁ a) = a :=
        fun h₁ _ a => by cases h₁; rfl
      dsimp only
      rw [← hindep y s x hx]
      exact hcc _ _ _
    right_inv := fun y v => by
      have hcc : ∀ {α β : Type} (h₁ : α = β) (h₂ : β = α) (a : α), cast h₂ (cast h₁ a) = a :=
        fun h₁ _ a => by cases h₁; rfl
      dsimp only
      exact hcc _ _ _
    map_add := fun y u v => by
      dsimp only [quotientReal, quotFiberAddCommGroup, pullbackTwisted]
      exact cast_add_fiber V.Fiber V.instAdd (hx₀ y) _ _
    map_smul := fun y r s => by
      let := V.instAdd y; let := V.instMod y
      let := V.instAdd (P.proj (x₀ y)); let := V.instMod (P.proj (x₀ y))
      let v : V.Fiber (P.proj (x₀ y)) := s.sec (x₀ y) (hx₀ y)
      change cast (congrArg V.Fiber (hx₀ y))
          ((r : ℂ).re • v + (r : ℂ).im • V.J (P.proj (x₀ y)) (x₀ y) rfl v) =
        r • cast (congrArg V.Fiber (hx₀ y)) v
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero]
      exact cast_smul_fiber V.Fiber V.instAdd V.instMod (hx₀ y) r v
    map_J := fun y x hx s => by
      let := Classical.decEq P.X
      let := V.instAdd y; let := V.instMod y
      let := V.instAdd (P.proj x); let := V.instMod (P.proj x)
      rw [← hindep y ((quotientReal P (pullbackTwisted P V)).J y x hx s) x hx]
      rw [← hindep y s x hx]
      let v : V.Fiber (P.proj x) := s.sec x hx
      change cast (congrArg V.Fiber hx)
          (if x = x then Complex.I.re • v + Complex.I.im • V.J (P.proj x) x rfl v
           else (-Complex.I).re • v + (-Complex.I).im • V.J (P.proj x) x rfl v) =
        V.J y x hx (cast (congrArg V.Fiber hx) v)
      rw [if_pos rfl]
      simp only [Complex.I_re, Complex.I_im, zero_smul, zero_add, one_smul]
      exact cast_J_fiber P V hx x rfl v
  }

end Part1Descent

section Part2URGroupAndCech

private lemma ur_toOrth_injective {N : ℕ} (hN : 1 ≤ N) :
    Function.Injective (URGroup.toOrth (N := N)) := by
  intro A₁ A₂ h
  have hp : A₁.parity = A₂.parity := by
    by_contra hne
    let e₀ : Fin N → ℂ := fun _ => 1
    have h1 := A₁.J_compat e₀
    have h2 := A₂.J_compat e₀
    rw [h] at h1
    have heq : stdJ (A₂.toOrth.toFun e₀) = -(stdJ (A₂.toOrth.toFun e₀)) := by
      cases hp1 : A₁.parity <;> cases hp2 : A₂.parity
      · exact absurd (hp1.trans hp2.symm) hne
      · simp only [hp1, Bool.false_eq_true, ↓reduceIte] at h1
        simp only [hp2, ↓reduceIte] at h2
        exact h1.symm.trans h2
      · simp only [hp1, ↓reduceIte] at h1
        simp only [hp2, Bool.false_eq_true, ↓reduceIte] at h2
        exact h2.symm.trans h1
      · exact absurd (hp1.trans hp2.symm) hne
    have hzero : A₂.toOrth.toFun e₀ = 0 := by
      funext k
      have hk := congrFun heq k
      simp only [stdJ, Pi.neg_apply] at hk
      have h2i : (2 : ℂ) * (Complex.I * A₂.toOrth.toFun e₀ k) = 0 := by
        rw [two_mul]
        exact add_eq_zero_iff_eq_neg.mpr hk
      have hne2 : (2 : ℂ) ≠ 0 := two_ne_zero
      have hnei : Complex.I ≠ 0 := Complex.I_ne_zero
      have hi0 : Complex.I * A₂.toOrth.toFun e₀ k = 0 := (mul_eq_zero.mp h2i).resolve_left hne2
      exact (mul_eq_zero.mp hi0).resolve_left hnei
    have hinner := A₂.toOrth.preserves_inner e₀ e₀
    rw [hzero] at hinner
    have hlhs : realInner (0 : Fin N → ℂ) 0 = 0 := by
      unfold realInner; simp
    have hrhs : realInner e₀ e₀ = (N : ℝ) := by
      unfold realInner
      simp [e₀]
    rw [hlhs, hrhs] at hinner
    have hpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
    exact ne_of_lt hpos hinner
  exact ur_ext (congrArg Orthogonal2N.toFun h) hp

private def urKerEquiv (N : ℕ) : {A : URGroup N // A.parity = false} ≃ UnitaryN N where
  toFun := fun ⟨A, hA⟩ => {
    toOrth := A.toOrth
    comm_J := fun v => by
      have h := A.J_compat v
      simp only [hA, Bool.false_eq_true, ↓reduceIte] at h
      exact h
  }
  invFun := fun U => ⟨unitaryToUR U, rfl⟩
  left_inv := fun ⟨A, hA⟩ => Subtype.ext (ur_ext rfl hA.symm)
  right_inv := fun U => unitary_ext rfl

private lemma realCech_tauPow {Y : Type} {P : PrincipalC2Bundle Y} {cov : Cover Y} {N : ℕ}
    (h : RealCechCocycleU P cov N) (b : Bool) (i j : cov.Idx) (x : P.X)
    (hi : P.proj x ∈ cov.U i) (hj : P.proj x ∈ cov.U j) :
    h.val i j (tauPow P b x) (by rw [tauPow_proj]; exact hi) (by rw [tauPow_proj]; exact hj) =
      unitaryConjPow b (h.val i j x hi hj) := by
  cases b
  · rfl
  · exact h.real_equivar i j x hi hj

private def realToURCocycle {Y : Type} {P : PrincipalC2Bundle Y} {cov : Cover Y}
    (triv : TrivializedC2Bundle P cov) {N : ℕ} (h : RealCechCocycleU P cov N) :
    {g : CechCocycleUR cov N // ∀ i j y hi hj, (g.val i j y hi hj).parity = triv.w.val i j y hi hj} :=
  ⟨{
    val := fun i j y hi hj =>
      urFromUnitary
        (h.val i j (triv.sec i y hi) (by rw [triv.sec_proj]; exact hi) (by rw [triv.sec_proj]; exact hj))
        (triv.w.val i j y hi hj)
    diag := fun i y hi => by
      rw [h.diag, triv.w.diag, urFromUnitary_one]
    cocycle := fun i j k y hi hj hk => by
      rw [urMul_urFromUnitary, triv.w.cocycle]
      congr 1
      have htrans := triv.sec_trans i j y hi hj
      have hjk : h.val j k (triv.sec j y hj) (by rw [triv.sec_proj]; exact hj) (by rw [triv.sec_proj]; exact hk) =
          unitaryConjPow (triv.w.val i j y hi hj)
            (h.val j k (triv.sec i y hi) (by rw [triv.sec_proj]; exact hj) (by rw [triv.sec_proj]; exact hk)) := by
        have hstep := realCech_tauPow h (triv.w.val i j y hi hj) j k (triv.sec i y hi)
          (by rw [triv.sec_proj]; exact hj) (by rw [triv.sec_proj]; exact hk)
        have hgen : ∀ (x₁ x₂ : P.X) (hx : x₁ = x₂) (h1j : P.proj x₁ ∈ cov.U j) (h1k : P.proj x₁ ∈ cov.U k)
            (h2j : P.proj x₂ ∈ cov.U j) (h2k : P.proj x₂ ∈ cov.U k),
            h.val j k x₁ h1j h1k = h.val j k x₂ h2j h2k := by
          intro x₁ x₂ hx; subst hx; intros; rfl
        rw [hgen _ _ htrans _ _ (by rw [tauPow_proj, triv.sec_proj]; exact hj)
          (by rw [tauPow_proj, triv.sec_proj]; exact hk)]
        exact hstep
      rw [hjk, unitaryConjPow_comp, Bool.xor_self]
      exact h.cocycle i j k (triv.sec i y hi) (by rw [triv.sec_proj]; exact hi)
        (by rw [triv.sec_proj]; exact hj) (by rw [triv.sec_proj]; exact hk)
  }, fun i j y hi hj => urFromUnitary_parity _ _⟩

private noncomputable def urToRealCocycle {Y : Type} {P : PrincipalC2Bundle Y} {cov : Cover Y}
    (triv : TrivializedC2Bundle P cov) {N : ℕ}
    (g : {g : CechCocycleUR cov N // ∀ i j y hi hj, (g.val i j y hi hj).parity = triv.w.val i j y hi hj}) :
    RealCechCocycleU P cov N := by
  letI := Classical.decEq P.X
  refine {
    val := fun i j x hi hj =>
      if x = triv.sec i (P.proj x) hi then
        urUnitaryPart (g.val.val i j (P.proj x) hi hj)
      else
        unitaryConj (urUnitaryPart (g.val.val i j (P.proj x) hi hj))
    diag := fun i x hi => by
      have hu : urUnitaryPart (g.val.val i i (P.proj x) hi hi) = unitaryOne N := by
        rw [g.val.diag]; apply unitary_ext; rfl
      rw [hu, unitaryConj_one]; split_ifs <;> rfl
    cocycle := fun i j k x hi hj hk => by
      have hmul : urUnitaryPart (g.val.val i k (P.proj x) hi hk) =
          unitaryMul (urUnitaryPart (g.val.val i j (P.proj x) hi hj))
            (unitaryConjPow (triv.w.val i j (P.proj x) hi hj)
              (urUnitaryPart (g.val.val j k (P.proj x) hj hk))) := by
        have hc := g.val.cocycle i j k (P.proj x) hi hj hk
        have h1 := urFromUnitary_urUnitaryPart (g.val.val i j (P.proj x) hi hj)
        have h2 := urFromUnitary_urUnitaryPart (g.val.val j k (P.proj x) hj hk)
        rw [g.property i j (P.proj x) hi hj] at h1
        rw [g.property j k (P.proj x) hj hk] at h2
        rw [← h1, ← h2, urMul_urFromUnitary] at hc
        rw [← hc, urUnitaryPart_urFromUnitary]
      have htrans := triv.sec_trans i j (P.proj x) hi hj
      by_cases hxi : x = triv.sec i (P.proj x) hi
      · rw [if_pos hxi]
        cases hw : triv.w.val i j (P.proj x) hi hj
        · rw [hw, tauPow_false] at htrans
          have hxj : x = triv.sec j (P.proj x) hj := hxi.trans htrans.symm
          rw [if_pos hxj, if_pos hxi, hmul, hw]; rfl
        · rw [hw, tauPow_true] at htrans
          have hxj : x ≠ triv.sec j (P.proj x) hj := fun heq => P.tau_free (triv.sec i (P.proj x) hi) (htrans.symm.trans (heq.symm.trans hxi))
          rw [if_neg hxj, if_pos hxi, hmul, hw]; rfl
      · rw [if_neg hxi]
        have hxit : x = P.tau (triv.sec i (P.proj x) hi) :=
          eq_tau_of_ne P (triv.sec_proj i (P.proj x) hi).symm hxi
        cases hw : triv.w.val i j (P.proj x) hi hj
        · rw [hw, tauPow_false] at htrans
          have hxj : x ≠ triv.sec j (P.proj x) hj := by rw [htrans]; exact hxi
          rw [if_neg hxj, if_neg hxi, hmul, hw, unitaryConj_mul]; rfl
        · rw [hw, tauPow_true] at htrans
          have hxj : x = triv.sec j (P.proj x) hj := hxit.trans htrans.symm
          rw [if_pos hxj, if_neg hxi, hmul, hw, unitaryConj_mul, unitaryConjPow, unitaryConj_invol]
    real_equivar := fun i j x hi hj => by
      have hpt := P.proj_tau x
      have hgen : ∀ (y₁ y₂ : Y) (hy : y₁ = y₂) (h1i : y₁ ∈ cov.U i) (h1j : y₁ ∈ cov.U j)
          (h2i : y₂ ∈ cov.U i) (h2j : y₂ ∈ cov.U j),
          urUnitaryPart (g.val.val i j y₁ h1i h1j) = urUnitaryPart (g.val.val i j y₂ h2i h2j) := by
        intro y₁ y₂ hy; subst hy; intros; rfl
      have hsgen : ∀ (y₁ y₂ : Y) (hy : y₁ = y₂) (h1i : y₁ ∈ cov.U i) (h2i : y₂ ∈ cov.U i),
          triv.sec i y₁ h1i = triv.sec i y₂ h2i := by
        intro y₁ y₂ hy; subst hy; intros; rfl
      rw [hgen _ _ hpt _ _ hi hj, hsgen _ _ hpt _ hi]
      by_cases hxi : x = triv.sec i (P.proj x) hi
      · have hneq : P.tau x ≠ triv.sec i (P.proj x) hi := fun heq => P.tau_free (triv.sec i (P.proj x) hi) ((congrArg P.tau hxi).symm.trans heq)
        rw [if_pos hxi, if_neg hneq]
      · have htx : P.tau x = triv.sec i (P.proj x) hi :=
          (tau_eq_iff_ne P (triv.sec_proj i (P.proj x) hi).symm).mpr hxi
        rw [if_neg hxi, if_pos htx, unitaryConj_invol]
  }

private lemma realCechCocycleU_ext {Y : Type} {P : PrincipalC2Bundle Y} {cov : Cover Y} {N : ℕ}
    {h₁ h₂ : RealCechCocycleU P cov N}
    (heq : ∀ i j x hi hj, h₁.val i j x hi hj = h₂.val i j x hi hj) : h₁ = h₂ := by
  cases h₁; cases h₂; congr; funext i j x hi hj; exact heq i j x hi hj

private lemma cechCocycleUR_ext {Y : Type} {cov : Cover Y} {N : ℕ}
    {g₁ g₂ : CechCocycleUR cov N}
    (heq : ∀ i j y hi hj, g₁.val i j y hi hj = g₂.val i j y hi hj) : g₁ = g₂ := by
  cases g₁; cases g₂; congr; funext i j y hi hj; exact heq i j y hi hj

private noncomputable def realCechEquiv {Y : Type} {P : PrincipalC2Bundle Y} {cov : Cover Y}
    (triv : TrivializedC2Bundle P cov) (N : ℕ) :
    RealCechCocycleU P cov N ≃
      {g : CechCocycleUR cov N // ∀ i j y hi hj, (g.val i j y hi hj).parity = triv.w.val i j y hi hj} where
  toFun := realToURCocycle triv
  invFun := urToRealCocycle triv
  left_inv := fun h => realCechCocycleU_ext fun i j x hi hj => by
    let := Classical.decEq P.X
    dsimp only [urToRealCocycle, realToURCocycle]
    rw [urUnitaryPart_urFromUnitary]
    by_cases hxi : x = triv.sec i (P.proj x) hi
    · rw [if_pos hxi]
      have hgen : ∀ (x₁ x₂ : P.X) (hx : x₁ = x₂) (h1i : P.proj x₁ ∈ cov.U i) (h1j : P.proj x₁ ∈ cov.U j)
          (h2i : P.proj x₂ ∈ cov.U i) (h2j : P.proj x₂ ∈ cov.U j),
          h.val i j x₁ h1i h1j = h.val i j x₂ h2i h2j := by
        intro x₁ x₂ hx; subst hx; intros; rfl
      exact hgen _ _ hxi.symm _ _ hi hj
    · rw [if_neg hxi]
      have hxit : x = P.tau (triv.sec i (P.proj x) hi) :=
        eq_tau_of_ne P (triv.sec_proj i (P.proj x) hi).symm hxi
      have hgen : ∀ (x₁ x₂ : P.X) (hx : x₁ = x₂) (h1i : P.proj x₁ ∈ cov.U i) (h1j : P.proj x₁ ∈ cov.U j)
          (h2i : P.proj x₂ ∈ cov.U i) (h2j : P.proj x₂ ∈ cov.U j),
          h.val i j x₁ h1i h1j = h.val i j x₂ h2i h2j := by
        intro x₁ x₂ hx; subst hx; intros; rfl
      rw [← h.real_equivar i j (triv.sec i (P.proj x) hi) (by rw [triv.sec_proj]; exact hi)
        (by rw [triv.sec_proj]; exact hj)]
      exact hgen _ _ hxit.symm _ _ hi hj
  right_inv := fun g => Subtype.ext (cechCocycleUR_ext fun i j y hi hj => by
    let := Classical.decEq P.X
    dsimp only [realToURCocycle, urToRealCocycle]
    have hproj := triv.sec_proj i y hi
    have hsgen : ∀ (y₁ y₂ : Y) (hy : y₁ = y₂) (h1i : y₁ ∈ cov.U i) (h2i : y₂ ∈ cov.U i),
        triv.sec i y₁ h1i = triv.sec i y₂ h2i := by
      intro y₁ y₂ hy; subst hy; intros; rfl
    have hggen : ∀ (y₁ y₂ : Y) (hy : y₁ = y₂) (h1i : y₁ ∈ cov.U i) (h1j : y₁ ∈ cov.U j)
        (h2i : y₂ ∈ cov.U i) (h2j : y₂ ∈ cov.U j),
        g.val.val i j y₁ h1i h1j = g.val.val i j y₂ h2i h2j := by
      intro y₁ y₂ hy; subst hy; intros; rfl
    rw [hsgen _ _ hproj _ hi, if_pos rfl, hggen _ _ hproj _ _ hi hj, ← g.property i j y hi hj]
    exact urFromUnitary_urUnitaryPart (g.val.val i j y hi hj))

private lemma realCechEquiv_cohomologous {Y : Type} {P : PrincipalC2Bundle Y} {cov : Cover Y}
    (triv : TrivializedC2Bundle P cov) (N : ℕ) (h₁ h₂ : RealCechCocycleU P cov N) :
    RealCechCohomologous h₁ h₂ ↔
      URCechCohomologous (realCechEquiv triv N h₁).val (realCechEquiv triv N h₂).val := by
  constructor
  · rintro ⟨α, hα_real, hα_eq⟩
    refine ⟨fun i y hi => urFromUnitary (α i (triv.sec i y hi) (by rw [triv.sec_proj]; exact hi)) false,
      fun i y hi => rfl, fun i j y hi hj => ?_⟩
    simp only [realCechEquiv, Equiv.coe_fn_mk, realToURCocycle]
    rw [urMul_urFromUnitary, urMul_urFromUnitary, Bool.xor_false, Bool.false_xor]
    congr 1
    have htrans := triv.sec_trans i j y hi hj
    have hαj : α j (triv.sec j y hj) (by rw [triv.sec_proj]; exact hj) =
        unitaryConjPow (triv.w.val i j y hi hj)
          (α j (triv.sec i y hi) (by rw [triv.sec_proj]; exact hj)) := by
      have hgen : ∀ (x₁ x₂ : P.X) (hx : x₁ = x₂) (h1j : P.proj x₁ ∈ cov.U j) (h2j : P.proj x₂ ∈ cov.U j),
          α j x₁ h1j = α j x₂ h2j := by
        intro x₁ x₂ hx; subst hx; intros; rfl
      rw [hgen _ _ htrans _ (by rw [tauPow_proj, triv.sec_proj]; exact hj)]
      cases triv.w.val i j y hi hj
      · rfl
      · exact hα_real j (triv.sec i y hi) (by rw [triv.sec_proj]; exact hj)
    rw [hαj, unitaryConjPow_comp, Bool.xor_self]
    exact hα_eq i j (triv.sec i y hi) (by rw [triv.sec_proj]; exact hi) (by rw [triv.sec_proj]; exact hj)
  · rintro ⟨β, hβ_par, hβ_eq⟩
    let := Classical.decEq P.X
    let α : ∀ i (x : P.X), P.proj x ∈ cov.U i → UnitaryN N := fun i x hi =>
      if x = triv.sec i (P.proj x) hi then
        urUnitaryPart (β i (P.proj x) hi)
      else
        unitaryConj (urUnitaryPart (β i (P.proj x) hi))
    refine ⟨α, ?_, ?_⟩
    · intro i x hi
      dsimp only [α]
      have hpt := P.proj_tau x
      have hgen : ∀ (y₁ y₂ : Y) (hy : y₁ = y₂) (h1i : y₁ ∈ cov.U i) (h2i : y₂ ∈ cov.U i),
          urUnitaryPart (β i y₁ h1i) = urUnitaryPart (β i y₂ h2i) := by
        intro y₁ y₂ hy; subst hy; intros; rfl
      have hsgen : ∀ (y₁ y₂ : Y) (hy : y₁ = y₂) (h1i : y₁ ∈ cov.U i) (h2i : y₂ ∈ cov.U i),
          triv.sec i y₁ h1i = triv.sec i y₂ h2i := by
        intro y₁ y₂ hy; subst hy; intros; rfl
      rw [hgen _ _ hpt _ hi, hsgen _ _ hpt _ hi]
      by_cases hxi : x = triv.sec i (P.proj x) hi
      · have hneq : P.tau x ≠ triv.sec i (P.proj x) hi := fun heq => P.tau_free (triv.sec i (P.proj x) hi) ((congrArg P.tau hxi).symm.trans heq)
        rw [if_pos hxi, if_neg hneq]
      · have htx : P.tau x = triv.sec i (P.proj x) hi :=
          (tau_eq_iff_ne P (triv.sec_proj i (P.proj x) hi).symm).mpr hxi
        rw [if_neg hxi, if_pos htx, unitaryConj_invol]
    · intro i j x hi hj
      have hmain : unitaryMul
          (h₂.val i j (triv.sec i (P.proj x) hi) (by rw [triv.sec_proj]; exact hi)
            (by rw [triv.sec_proj]; exact hj))
          (unitaryConjPow (triv.w.val i j (P.proj x) hi hj) (urUnitaryPart (β j (P.proj x) hj))) =
        unitaryMul (urUnitaryPart (β i (P.proj x) hi))
          (h₁.val i j (triv.sec i (P.proj x) hi) (by rw [triv.sec_proj]; exact hi)
            (by rw [triv.sec_proj]; exact hj)) := by
        have hstep := hβ_eq i j (P.proj x) hi hj
        simp only [realCechEquiv, Equiv.coe_fn_mk, realToURCocycle] at hstep
        have hbi := urFromUnitary_urUnitaryPart (β i (P.proj x) hi)
        have hbj := urFromUnitary_urUnitaryPart (β j (P.proj x) hj)
        rw [hβ_par i (P.proj x) hi] at hbi
        rw [hβ_par j (P.proj x) hj] at hbj
        rw [← hbi, ← hbj, urMul_urFromUnitary, urMul_urFromUnitary] at hstep
        have hu := congrArg urUnitaryPart hstep
        rw [urUnitaryPart_urFromUnitary, urUnitaryPart_urFromUnitary] at hu
        exact hu
      have htrans := triv.sec_trans i j (P.proj x) hi hj
      have hgen : ∀ (h : RealCechCocycleU P cov N) (x₁ x₂ : P.X) (hx : x₁ = x₂)
          (h1i : P.proj x₁ ∈ cov.U i) (h1j : P.proj x₁ ∈ cov.U j)
          (h2i : P.proj x₂ ∈ cov.U i) (h2j : P.proj x₂ ∈ cov.U j),
          h.val i j x₁ h1i h1j = h.val i j x₂ h2i h2j := by
        intro h x₁ x₂ hx; subst hx; intros; rfl
      dsimp only [α]
      by_cases hxi : x = triv.sec i (P.proj x) hi
      · rw [if_pos hxi, hgen h₂ _ _ hxi hi hj (by rw [triv.sec_proj]; exact hi) (by rw [triv.sec_proj]; exact hj),
          hgen h₁ _ _ hxi hi hj (by rw [triv.sec_proj]; exact hi) (by rw [triv.sec_proj]; exact hj)]
        cases hw : triv.w.val i j (P.proj x) hi hj
        · rw [hw, tauPow_false] at htrans
          have hxj : x = triv.sec j (P.proj x) hj := hxi.trans htrans.symm
          rw [if_pos hxj]; rw [hw] at hmain; exact hmain
        · rw [hw, tauPow_true] at htrans
          have hxj : x ≠ triv.sec j (P.proj x) hj := fun heq => P.tau_free (triv.sec i (P.proj x) hi) (htrans.symm.trans (heq.symm.trans hxi))
          rw [if_neg hxj]; rw [hw] at hmain; exact hmain
      · rw [if_neg hxi]
        have hxit : x = P.tau (triv.sec i (P.proj x) hi) :=
          eq_tau_of_ne P (triv.sec_proj i (P.proj x) hi).symm hxi
        rw [hgen h₂ _ _ hxit hi hj (by rw [P.proj_tau, triv.sec_proj]; exact hi)
            (by rw [P.proj_tau, triv.sec_proj]; exact hj),
          hgen h₁ _ _ hxit hi hj (by rw [P.proj_tau, triv.sec_proj]; exact hi)
            (by rw [P.proj_tau, triv.sec_proj]; exact hj),
          h₂.real_equivar, h₁.real_equivar]
        have hmain' := congrArg unitaryConj hmain
        rw [unitaryConj_mul, unitaryConj_mul] at hmain'
        cases hw : triv.w.val i j (P.proj x) hi hj
        · rw [hw, tauPow_false] at htrans
          have hxj : x ≠ triv.sec j (P.proj x) hj := by rw [htrans]; exact hxi
          rw [if_neg hxj]; rw [hw] at hmain'; exact hmain'
        · rw [hw, tauPow_true] at htrans
          have hxj : x = triv.sec j (P.proj x) hj := hxit.trans htrans.symm
          rw [if_pos hxj]; rw [hw, unitaryConjPow, unitaryConj_invol] at hmain'; exact hmain'

end Part2URGroupAndCech

section Part3GlobalSection

private noncomputable def twistedComplexSectionEquiv {Y : Type} (P : PrincipalC2Bundle Y)
    (σ : Y → P.X) (hσ : ∀ y, P.proj (σ y) = y) :
    TwistedComplexBundle P ≃ ComplexVecBundle Y := by
  letI := Classical.decEq P.X
  refine {
    toFun := fun V => {
      Fiber := V.Fiber
      instAdd := V.instAdd
      instMod := V.instMod
      J := fun y => V.J y (σ y) (hσ y)
      J_add := fun y => V.J_add y (σ y) (hσ y)
      J_smul := fun y => V.J_smul y (σ y) (hσ y)
      J_sq := fun y => V.J_sq y (σ y) (hσ y)
    }
    invFun := fun W => {
      Fiber := W.Fiber
      instAdd := W.instAdd
      instMod := W.instMod
      J := fun y x _ v =>
        if x = σ y then W.J y v else @Neg.neg _ (W.instAdd y).toNeg (W.J y v)
      J_add := fun y x _ u v => by
        let := W.instAdd y
        split_ifs
        · exact W.J_add y u v
        · rw [W.J_add y u v, neg_add]
      J_smul := fun y x _ r v => by
        let := W.instAdd y; let := W.instMod y
        split_ifs
        · exact W.J_smul y r v
        · rw [W.J_smul y r v, smul_neg]
      J_sq := fun y x _ v => by
        let := W.instAdd y
        split_ifs
        · exact W.J_sq y v
        · have hneg : W.J y (-W.J y v) = -(W.J y (W.J y v)) := by
            have h0 := W.J_add y (W.J y v) (-W.J y v)
            have hz : W.J y 0 = 0 := by
              let := W.instMod y
              have h := W.J_smul y 0 0; rw [zero_smul, zero_smul] at h; exact h
            rw [add_neg_cancel, hz] at h0
            exact eq_neg_of_add_eq_zero_right h0.symm
          rw [hneg, W.J_sq y v, neg_neg]
      J_tau := fun y x hx v => by
        let := W.instAdd y
        by_cases hxs : x = σ y
        · have hneq : P.tau x ≠ σ y := by rw [hxs]; exact P.tau_free (σ y)
          rw [if_pos hxs, if_neg hneq]
        · have htx : P.tau x = σ y := (tau_eq_iff_ne P (hx.trans (hσ y).symm)).mpr hxs
          rw [if_neg hxs, if_pos htx, neg_neg]
    }
    left_inv := fun V => by
      cases V with | mk Fiber instAdd instMod J J_add J_smul J_sq J_tau =>
      dsimp only
      congr
      funext y x hx v
      let := instAdd y
      by_cases hxs : x = σ y
      · rw [if_pos hxs]; subst hxs; rfl
      · rw [if_neg hxs]
        have hxt : x = P.tau (σ y) := eq_tau_of_ne P (hx.trans (hσ y).symm) hxs
        subst hxt
        exact (J_tau y (σ y) (hσ y) v).symm
    right_inv := fun W => by
      cases W; dsimp only; congr; funext y v; rw [if_pos rfl]
  }

private lemma cechCocycleU_ext {Y : Type} {cov : Cover Y} {N : ℕ}
    {u₁ u₂ : CechCocycleU cov N}
    (heq : ∀ i j y hi hj, u₁.val i j y hi hj = u₂.val i j y hi hj) : u₁ = u₂ := by
  cases u₁; cases u₂; congr; funext i j y hi hj; exact heq i j y hi hj

private noncomputable def realCechSectionEquiv {Y : Type} (P : PrincipalC2Bundle Y)
    (σ : Y → P.X) (hσ : ∀ y, P.proj (σ y) = y) (N : ℕ) (cov : Cover Y) :
    RealCechCocycleU P cov N ≃ CechCocycleU cov N := by
  letI := Classical.decEq P.X
  refine {
    toFun := fun h => {
      val := fun i j y hi hj =>
        h.val i j (σ y) (by rw [hσ]; exact hi) (by rw [hσ]; exact hj)
      diag := fun i y hi => h.diag i (σ y) (by rw [hσ]; exact hi)
      cocycle := fun i j k y hi hj hk =>
        h.cocycle i j k (σ y) (by rw [hσ]; exact hi) (by rw [hσ]; exact hj) (by rw [hσ]; exact hk)
    }
    invFun := fun u => {
      val := fun i j x hi hj =>
        if x = σ (P.proj x) then u.val i j (P.proj x) hi hj
        else unitaryConj (u.val i j (P.proj x) hi hj)
      diag := fun i x hi => by
        rw [u.diag, unitaryConj_one]; split_ifs <;> rfl
      cocycle := fun i j k x hi hj hk => by
        split_ifs
        · exact u.cocycle i j k (P.proj x) hi hj hk
        · rw [← unitaryConj_mul, u.cocycle i j k (P.proj x) hi hj hk]
      real_equivar := fun i j x hi hj => by
        have hpt := P.proj_tau x
        have hugen : ∀ (y₁ y₂ : Y) (hy : y₁ = y₂) (h1i : y₁ ∈ cov.U i) (h1j : y₁ ∈ cov.U j)
            (h2i : y₂ ∈ cov.U i) (h2j : y₂ ∈ cov.U j),
            u.val i j y₁ h1i h1j = u.val i j y₂ h2i h2j := by
          intro y₁ y₂ hy; subst hy; intros; rfl
        rw [hugen _ _ hpt _ _ hi hj, hpt]
        by_cases hxs : x = σ (P.proj x)
        · have hneq : P.tau x ≠ σ (P.proj x) := fun heq => P.tau_free (σ (P.proj x)) ((congrArg P.tau hxs).symm.trans heq)
          rw [if_pos hxs, if_neg hneq]
        · have htx : P.tau x = σ (P.proj x) :=
            (tau_eq_iff_ne P (hσ (P.proj x)).symm).mpr hxs
          rw [if_neg hxs, if_pos htx, unitaryConj_invol]
    }
    left_inv := fun h => realCechCocycleU_ext fun i j x hi hj => by
      dsimp only
      have hgen : ∀ (x₁ x₂ : P.X) (hx : x₁ = x₂) (h1i : P.proj x₁ ∈ cov.U i) (h1j : P.proj x₁ ∈ cov.U j)
          (h2i : P.proj x₂ ∈ cov.U i) (h2j : P.proj x₂ ∈ cov.U j),
          h.val i j x₁ h1i h1j = h.val i j x₂ h2i h2j := by
        intro x₁ x₂ hx; subst hx; intros; rfl
      by_cases hxs : x = σ (P.proj x)
      · rw [if_pos hxs]
        exact hgen _ _ hxs.symm _ _ hi hj
      · rw [if_neg hxs]
        have hxt : x = P.tau (σ (P.proj x)) := eq_tau_of_ne P (hσ (P.proj x)).symm hxs
        rw [← h.real_equivar i j (σ (P.proj x)) (by rw [hσ]; exact hi) (by rw [hσ]; exact hj)]
        exact hgen _ _ hxt.symm _ _ hi hj
    right_inv := fun u => cechCocycleU_ext fun i j y hi hj => by
      dsimp only
      have hgen : ∀ (y₁ y₂ : Y) (hy : y₁ = y₂) (h1i : y₁ ∈ cov.U i) (h1j : y₁ ∈ cov.U j)
          (h2i : y₂ ∈ cov.U i) (h2j : y₂ ∈ cov.U j),
          u.val i j y₁ h1i h1j = u.val i j y₂ h2i h2j := by
        intro y₁ y₂ hy; subst hy; intros; rfl
      rw [hgen _ _ (hσ y) _ _ hi hj, hσ y, if_pos rfl]
  }

end Part3GlobalSection

end Mo375819Proof

theorem OMA.solution : type_of% @OMA.S_mo_375819.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro Y P
    exact ⟨Mo375819Proof.quotientReal P, Mo375819Proof.pullbackTwisted P,
      fun E => ⟨Mo375819Proof.roundTripRealIso P E⟩,
      fun V => ⟨Mo375819Proof.roundTripTwistedIso P V⟩⟩
  · intro N hN
    refine ⟨Mo375819Proof.ur_toOrth_injective hN, ?_, ⟨Mo375819Proof.urKerEquiv N⟩, ?_⟩
    · intro b
      cases b
      · exact ⟨urOne N, rfl⟩
      · exact ⟨Mo375819Proof.urConj N, rfl⟩
    · intro Y P cov triv
      exact ⟨Mo375819Proof.realCechEquiv triv N, Mo375819Proof.realCechEquiv_cohomologous triv N⟩
  · intro Y P σ hσ
    exact ⟨⟨Mo375819Proof.twistedComplexSectionEquiv P σ hσ⟩,
      fun N cov => ⟨Mo375819Proof.realCechSectionEquiv P σ hσ N cov⟩⟩
