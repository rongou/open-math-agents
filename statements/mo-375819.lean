import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Defs

namespace OMA.S_mo_375819

/-- A principal C2-bundle (2-sheeted covering) pi : X -> Y with free deck involution tau. -/
structure PrincipalC2Bundle (Y : Type) where
  X : Type
  proj : X → Y
  tau : X → X
  tau_invol : ∀ x, tau (tau x) = x
  tau_free : ∀ x, tau x ≠ x
  proj_tau : ∀ x, proj (tau x) = proj x
  proj_surj : ∀ y, ∃ x, proj x = y
  fiber_trans : ∀ x₁ x₂, proj x₁ = proj x₂ → x₁ = x₂ ∨ x₁ = tau x₂

/-- Action of C2 = Bool on the total space of a principal C2-bundle. -/
def tauPow {Y : Type} (P : PrincipalC2Bundle Y) : Bool → P.X → P.X
  | false, x => x
  | true, x => P.tau x

/-- A Real vector bundle (in Atiyah's sense of KR-theory) on a free C2-space (X, tau):
    a complex vector bundle equipped with an antilinear involution lifting tau. -/
structure RealVecBundle {Y : Type} (P : PrincipalC2Bundle Y) where
  Fiber : P.X → Type
  instAdd : ∀ x, AddCommGroup (Fiber x)
  instMod : ∀ x, Module ℂ (Fiber x)
  antilin : ∀ x, Fiber x → Fiber (P.tau x)
  antilin_add : ∀ x u v,
    @antilin x (@HAdd.hAdd _ _ _ (@instHAdd _ (instAdd x).toAdd) u v) =
      @HAdd.hAdd _ _ _ (@instHAdd _ (instAdd (P.tau x)).toAdd) (antilin x u) (antilin x v)
  antilin_smul : ∀ x (c : ℂ) v,
    antilin x (@HSMul.hSMul _ _ _ (@instHSMul _ _ (instMod x).toSMul) c v) =
      @HSMul.hSMul _ _ _ (@instHSMul _ _ (instMod (P.tau x)).toSMul) (starRingEnd ℂ c) (antilin x v)
  antilin_invol : ∀ x v,
    antilin (P.tau x) (antilin x v) = cast (congrArg Fiber (P.tau_invol x)).symm v

/-- An isomorphism of Real vector bundles on (X, tau). -/
structure RealBundleIso {Y : Type} {P : PrincipalC2Bundle Y}
    (E₁ E₂ : RealVecBundle P) where
  toFun : ∀ x, E₁.Fiber x → E₂.Fiber x
  invFun : ∀ x, E₂.Fiber x → E₁.Fiber x
  left_inv : ∀ x v, invFun x (toFun x v) = v
  right_inv : ∀ x v, toFun x (invFun x v) = v
  map_add : ∀ x u v,
    toFun x (@HAdd.hAdd _ _ _ (@instHAdd _ (E₁.instAdd x).toAdd) u v) =
      @HAdd.hAdd _ _ _ (@instHAdd _ (E₂.instAdd x).toAdd) (toFun x u) (toFun x v)
  map_smul : ∀ x (c : ℂ) v,
    toFun x (@HSMul.hSMul _ _ _ (@instHSMul _ _ (E₁.instMod x).toSMul) c v) =
      @HSMul.hSMul _ _ _ (@instHSMul _ _ (E₂.instMod x).toSMul) c (toFun x v)
  map_antilin : ∀ x v, toFun (P.tau x) (E₁.antilin x v) = E₂.antilin x (toFun x v)

/-- A real vector bundle on Y equipped with an L-twisted complex structure (where L = X x_{C2} R
    is the real line bundle associated to P): a sheet-dependent complex structure J_x on F_y
    satisfying J_x^2 = -id and J_{tau x} = -J_x. -/
structure TwistedComplexBundle {Y : Type} (P : PrincipalC2Bundle Y) where
  Fiber : Y → Type
  instAdd : ∀ y, AddCommGroup (Fiber y)
  instMod : ∀ y, Module ℝ (Fiber y)
  J : ∀ (y : Y) (x : P.X), P.proj x = y → Fiber y → Fiber y
  J_add : ∀ y x hx u v,
    J y x hx (@HAdd.hAdd _ _ _ (@instHAdd _ (instAdd y).toAdd) u v) =
      @HAdd.hAdd _ _ _ (@instHAdd _ (instAdd y).toAdd) (J y x hx u) (J y x hx v)
  J_smul : ∀ y x hx (r : ℝ) v,
    J y x hx (@HSMul.hSMul _ _ _ (@instHSMul _ _ (instMod y).toSMul) r v) =
      @HSMul.hSMul _ _ _ (@instHSMul _ _ (instMod y).toSMul) r (J y x hx v)
  J_sq : ∀ y x hx v,
    J y x hx (J y x hx v) = @Neg.neg _ (instAdd y).toNeg v
  J_tau : ∀ y x hx v,
    J y (P.tau x) ((P.proj_tau x).trans hx) v = @Neg.neg _ (instAdd y).toNeg (J y x hx v)

/-- An isomorphism of L-twisted complex vector bundles on Y. -/
structure TwistedComplexIso {Y : Type} {P : PrincipalC2Bundle Y}
    (V₁ V₂ : TwistedComplexBundle P) where
  toFun : ∀ y, V₁.Fiber y → V₂.Fiber y
  invFun : ∀ y, V₂.Fiber y → V₁.Fiber y
  left_inv : ∀ y v, invFun y (toFun y v) = v
  right_inv : ∀ y v, toFun y (invFun y v) = v
  map_add : ∀ y u v,
    toFun y (@HAdd.hAdd _ _ _ (@instHAdd _ (V₁.instAdd y).toAdd) u v) =
      @HAdd.hAdd _ _ _ (@instHAdd _ (V₂.instAdd y).toAdd) (toFun y u) (toFun y v)
  map_smul : ∀ y (r : ℝ) v,
    toFun y (@HSMul.hSMul _ _ _ (@instHSMul _ _ (V₁.instMod y).toSMul) r v) =
      @HSMul.hSMul _ _ _ (@instHSMul _ _ (V₂.instMod y).toSMul) r (toFun y v)
  map_J : ∀ y x hx v, toFun y (V₁.J y x hx v) = V₂.J y x hx (toFun y v)

/-- An ordinary complex vector bundle on Y (real vector bundle with a global complex structure). -/
structure ComplexVecBundle (Y : Type) where
  Fiber : Y → Type
  instAdd : ∀ y, AddCommGroup (Fiber y)
  instMod : ∀ y, Module ℝ (Fiber y)
  J : ∀ y, Fiber y → Fiber y
  J_add : ∀ y u v,
    J y (@HAdd.hAdd _ _ _ (@instHAdd _ (instAdd y).toAdd) u v) =
      @HAdd.hAdd _ _ _ (@instHAdd _ (instAdd y).toAdd) (J y u) (J y v)
  J_smul : ∀ y (r : ℝ) v,
    J y (@HSMul.hSMul _ _ _ (@instHSMul _ _ (instMod y).toSMul) r v) =
      @HSMul.hSMul _ _ _ (@instHSMul _ _ (instMod y).toSMul) r (J y v)
  J_sq : ∀ y v, J y (J y v) = @Neg.neg _ (instAdd y).toNeg v

/-- Standard real Euclidean inner product on C^N viewed as R^{2N}. -/
def realInner {N : ℕ} (u v : Fin N → ℂ) : ℝ :=
  ∑ k : Fin N, ((u k).re * (v k).re + (u k).im * (v k).im)

/-- Standard complex structure J_0 on R^{2N} = C^N. -/
def stdJ {N : ℕ} (v : Fin N → ℂ) : Fin N → ℂ :=
  fun k => Complex.I * v k

/-- Standard complex conjugation on C^N. -/
def stdConj {N : ℕ} (v : Fin N → ℂ) : Fin N → ℂ :=
  fun k => starRingEnd ℂ (v k)

/-- The orthogonal group O(2N) acting on R^{2N} = C^N. -/
structure Orthogonal2N (N : ℕ) where
  toFun : (Fin N → ℂ) → (Fin N → ℂ)
  invFun : (Fin N → ℂ) → (Fin N → ℂ)
  left_inv : Function.LeftInverse invFun toFun
  right_inv : Function.RightInverse invFun toFun
  map_add : ∀ u v, toFun (u + v) = toFun u + toFun v
  map_smul : ∀ (r : ℝ) v, toFun (fun k => (r : ℂ) * v k) = fun k => (r : ℂ) * toFun v k
  preserves_inner : ∀ u v, realInner (toFun u) (toFun v) = realInner u v

/-- The unitary group U(N) as the subgroup of O(2N) commuting with stdJ. -/
structure UnitaryN (N : ℕ) where
  toOrth : Orthogonal2N N
  comm_J : ∀ v, toOrth.toFun (stdJ v) = stdJ (toOrth.toFun v)

/-- The Real unitary group U^R(N) = U(N) \rtimes C2 as the subgroup of O(2N) consisting of
    orthogonal maps that are either C-linear (parity = false) or C-antilinear (parity = true). -/
structure URGroup (N : ℕ) where
  toOrth : Orthogonal2N N
  parity : Bool
  J_compat : ∀ v,
    toOrth.toFun (stdJ v) =
      if parity then -(stdJ (toOrth.toFun v)) else stdJ (toOrth.toFun v)

/-- Composition (group multiplication) in O(2N). -/
def orthMul {N : ℕ} (A B : Orthogonal2N N) : Orthogonal2N N where
  toFun := fun v => A.toFun (B.toFun v)
  invFun := fun v => B.invFun (A.invFun v)
  left_inv := fun v => by dsimp only; rw [A.left_inv, B.left_inv]
  right_inv := fun v => by dsimp only; rw [B.right_inv, A.right_inv]
  map_add := fun u v => by rw [B.map_add, A.map_add]
  map_smul := fun r v => by rw [B.map_smul, A.map_smul]
  preserves_inner := fun u v => by rw [A.preserves_inner, B.preserves_inner]

/-- Identity element of O(2N). -/
def orthOne (N : ℕ) : Orthogonal2N N where
  toFun := id
  invFun := id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  preserves_inner := fun _ _ => rfl

/-- Group multiplication in U(N). -/
def unitaryMul {N : ℕ} (A B : UnitaryN N) : UnitaryN N where
  toOrth := orthMul A.toOrth B.toOrth
  comm_J := fun v => by
    change A.toOrth.toFun (B.toOrth.toFun (stdJ v)) = stdJ (A.toOrth.toFun (B.toOrth.toFun v))
    rw [B.comm_J, A.comm_J]

/-- Identity element of U(N). -/
def unitaryOne (N : ℕ) : UnitaryN N where
  toOrth := orthOne N
  comm_J := fun _ => rfl

/-- Complex conjugation involution on U(N): conj(A)(v) = stdConj (A (stdConj v)). -/
def unitaryConj {N : ℕ} (A : UnitaryN N) : UnitaryN N where
  toOrth := {
    toFun := fun v => stdConj (A.toOrth.toFun (stdConj v))
    invFun := fun v => stdConj (A.toOrth.invFun (stdConj v))
    left_inv := fun v => by
      have hcc : ∀ w : Fin N → ℂ, stdConj (stdConj w) = w := fun w => by
        funext k; exact Complex.conj_conj (w k)
      dsimp only; rw [hcc, A.toOrth.left_inv, hcc]
    right_inv := fun v => by
      have hcc : ∀ w : Fin N → ℂ, stdConj (stdConj w) = w := fun w => by
        funext k; exact Complex.conj_conj (w k)
      dsimp only; rw [hcc, A.toOrth.right_inv, hcc]
    map_add := fun u v => by
      have hadd : stdConj (u + v) = stdConj u + stdConj v := by
        funext k; exact map_add (starRingEnd ℂ) (u k) (v k)
      rw [hadd, A.toOrth.map_add]
      funext k; exact map_add (starRingEnd ℂ) _ _
    map_smul := fun r v => by
      have hsm : stdConj (fun k => (r : ℂ) * v k) = fun k => (r : ℂ) * stdConj v k := by
        funext k
        simp only [stdConj, map_mul, Complex.conj_ofReal]
      rw [hsm, A.toOrth.map_smul]
      funext k
      simp only [stdConj, map_mul, Complex.conj_ofReal]
    preserves_inner := fun u v => by
      have hci : ∀ x y : Fin N → ℂ, realInner (stdConj x) (stdConj y) = realInner x y := by
        intro x y
        unfold realInner stdConj
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Complex.conj_re, Complex.conj_im, mul_neg, neg_mul, neg_neg]
      rw [hci, A.toOrth.preserves_inner, hci]
  }
  comm_J := fun v => by
    have hneg : ∀ w : Fin N → ℂ, A.toOrth.toFun (-w) = -(A.toOrth.toFun w) := fun w => by
      have h0 : A.toOrth.toFun (w + -w) = A.toOrth.toFun w + A.toOrth.toFun (-w) :=
        A.toOrth.map_add w (-w)
      have hz : A.toOrth.toFun 0 = 0 := by
        have h00 := A.toOrth.map_add 0 0
        rw [add_zero] at h00
        have h01 := congrArg (fun x => x + -(A.toOrth.toFun 0)) h00
        simpa only [add_neg_cancel, add_assoc, add_zero] using h01.symm
      rw [add_neg_cancel, hz] at h0
      exact eq_neg_of_add_eq_zero_right h0.symm
    have hcj : ∀ w : Fin N → ℂ, stdConj (stdJ w) = -(stdJ (stdConj w)) := fun w => by
      funext k
      simp only [stdConj, stdJ, Pi.neg_apply, map_mul, Complex.conj_I, neg_mul]
    change stdConj (A.toOrth.toFun (stdConj (stdJ v))) =
      stdJ (stdConj (A.toOrth.toFun (stdConj v)))
    rw [hcj, hneg, A.comm_J]
    funext k
    simp only [stdConj, stdJ, Pi.neg_apply, map_neg, map_mul, Complex.conj_I, neg_mul, neg_neg]

/-- Group multiplication in U^R(N). -/
def urMul {N : ℕ} (A B : URGroup N) : URGroup N where
  toOrth := orthMul A.toOrth B.toOrth
  parity := xor A.parity B.parity
  J_compat := fun v => by
    have hneg : ∀ w : Fin N → ℂ, A.toOrth.toFun (-w) = -(A.toOrth.toFun w) := fun w => by
      have h0 : A.toOrth.toFun (w + -w) = A.toOrth.toFun w + A.toOrth.toFun (-w) :=
        A.toOrth.map_add w (-w)
      have hz : A.toOrth.toFun 0 = 0 := by
        have h00 := A.toOrth.map_add 0 0
        rw [add_zero] at h00
        have h01 := congrArg (fun x => x + -(A.toOrth.toFun 0)) h00
        simpa only [add_neg_cancel, add_assoc, add_zero] using h01.symm
      rw [add_neg_cancel, hz] at h0
      exact eq_neg_of_add_eq_zero_right h0.symm
    change A.toOrth.toFun (B.toOrth.toFun (stdJ v)) = _
    rw [B.J_compat]
    cases hA : A.parity <;> cases hB : B.parity <;> simp only [Bool.false_eq_true, ↓reduceIte,
      Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true]
    · have h := A.J_compat (B.toOrth.toFun v); simp only [hA, Bool.false_eq_true, ↓reduceIte] at h; exact h
    · rw [hneg]; have h := A.J_compat (B.toOrth.toFun v); simp only [hA, Bool.false_eq_true, ↓reduceIte] at h; exact congrArg Neg.neg h
    · have h := A.J_compat (B.toOrth.toFun v); simp only [hA, ↓reduceIte] at h; exact h
    · rw [hneg]; have h := A.J_compat (B.toOrth.toFun v); simp only [hA, ↓reduceIte] at h; rw [h, neg_neg]; rfl

/-- Identity element of U^R(N). -/
def urOne (N : ℕ) : URGroup N where
  toOrth := orthOne N
  parity := false
  J_compat := fun _ => rfl

/-- Indexed cover of a base space Y. -/
structure Cover (Y : Type) where
  Idx : Type
  U : Idx → Set Y
  covers : ∀ y, ∃ i, y ∈ U i

/-- A C2-valued Cech 1-cocycle on a cover of Y. -/
structure CechCocycleC2 {Y : Type} (cov : Cover Y) where
  val : ∀ i j (y : Y), y ∈ cov.U i → y ∈ cov.U j → Bool
  diag : ∀ i y hi, val i i y hi hi = false
  cocycle : ∀ i j k y hi hj hk,
    xor (val i j y hi hj) (val j k y hj hk) = val i k y hi hk

/-- A local trivialization of a principal C2-bundle P over a cover cov, recording its
    associated C2-valued Cech 1-cocycle w. -/
structure TrivializedC2Bundle {Y : Type} (P : PrincipalC2Bundle Y) (cov : Cover Y) where
  sec : ∀ i (y : Y), y ∈ cov.U i → P.X
  sec_proj : ∀ i y hi, P.proj (sec i y hi) = y
  w : CechCocycleC2 cov
  sec_trans : ∀ i j y hi hj,
    sec j y hj = tauPow P (w.val i j y hi hj) (sec i y hi)

/-- A U^R(N)-valued Cech 1-cocycle on a cover of Y. -/
structure CechCocycleUR {Y : Type} (cov : Cover Y) (N : ℕ) where
  val : ∀ i j (y : Y), y ∈ cov.U i → y ∈ cov.U j → URGroup N
  diag : ∀ i y hi, val i i y hi hi = urOne N
  cocycle : ∀ i j k y hi hj hk,
    urMul (val i j y hi hj) (val j k y hj hk) = val i k y hi hk

/-- A U(N)-valued Cech 1-cocycle on a cover of Y. -/
structure CechCocycleU {Y : Type} (cov : Cover Y) (N : ℕ) where
  val : ∀ i j (y : Y), y ∈ cov.U i → y ∈ cov.U j → UnitaryN N
  diag : ∀ i y hi, val i i y hi hi = unitaryOne N
  cocycle : ∀ i j k y hi hj hk,
    unitaryMul (val i j y hi hj) (val j k y hj hk) = val i k y hi hk

/-- A Real U(N)-valued Cech 1-cocycle on the pullback cover pi^{-1}(cov) of X:
    transition matrices h_{ij}(x) in U(N) satisfying h_{ij}(tau x) = conj(h_{ij}(x)). -/
structure RealCechCocycleU {Y : Type} (P : PrincipalC2Bundle Y) (cov : Cover Y) (N : ℕ) where
  val : ∀ i j (x : P.X), P.proj x ∈ cov.U i → P.proj x ∈ cov.U j → UnitaryN N
  diag : ∀ i x hi, val i i x hi hi = unitaryOne N
  cocycle : ∀ i j k x hi hj hk,
    unitaryMul (val i j x hi hj) (val j k x hj hk) = val i k x hi hk
  real_equivar : ∀ i j x hi hj,
    val i j (P.tau x) (by rw [P.proj_tau]; exact hi) (by rw [P.proj_tau]; exact hj) =
      unitaryConj (val i j x hi hj)

/-- Two Real U(N)-cocycles are Cech-cohomologous via a Real U(N)-valued 0-cochain. -/
def RealCechCohomologous {Y : Type} {P : PrincipalC2Bundle Y} {cov : Cover Y} {N : ℕ}
    (h₁ h₂ : RealCechCocycleU P cov N) : Prop :=
  ∃ α : ∀ i (x : P.X), P.proj x ∈ cov.U i → UnitaryN N,
    (∀ i x hi,
      α i (P.tau x) (by rw [P.proj_tau]; exact hi) = unitaryConj (α i x hi)) ∧
    (∀ i j x hi hj,
      unitaryMul (h₂.val i j x hi hj) (α j x hj) =
        unitaryMul (α i x hi) (h₁.val i j x hi hj))

/-- Two U^R(N)-cocycles lifting the same C2-cocycle w are Cech-cohomologous via a
    U(N)-valued 0-cochain (preserving parity = w). -/
def URCechCohomologous {Y : Type} {cov : Cover Y} {N : ℕ}
    (g₁ g₂ : CechCocycleUR cov N) : Prop :=
  ∃ β : ∀ i (y : Y), y ∈ cov.U i → URGroup N,
    (∀ i y hi, (β i y hi).parity = false) ∧
    (∀ i j y hi hj,
      urMul (g₂.val i j y hi hj) (β j y hj) =
        urMul (β i y hi) (g₁.val i j y hi hj))

/-- Main theorem for mo-375819 (Relation of KR(X) and K(Y) for a principal C2-bundle X -> Y):
    (1) Coordinate-free descent characterization: for every principal C2-bundle P : X -> Y,
        there are mutually inverse constructions between Real vector bundles on (X, tau) and
        real vector bundles on Y equipped with an L-twisted complex structure J : V x L -> V.
    (2) Exact verification of the structure-group refinement conjecture: for every N >= 1,
        U^R(N) embeds injectively into O(2N) with parity : U^R(N) -> C2 surjective and
        ker(parity) = U(N); moreover, for any trivialized principal C2-bundle with Cech
        cocycle w, Real U(N)-cocycles on pi^{-1}(U) are in explicit bijection with U^R(N)-cocycles
        on U whose parity pushforward equals w, preserving Cech coboundary equivalence.
    (3) Global-section specialization: when P admits a global section sigma : Y -> X,
        L-twisted complex bundles on Y are equivalent to ordinary complex vector bundles on Y,
        and Real U(N)-cocycles on X are in bijection with ordinary U(N)-cocycles on Y
        (recovering KR(X) ~= K(Y)). -/
theorem main :
    (∀ (Y : Type) (P : PrincipalC2Bundle Y),
      ∃ (Q : RealVecBundle P → TwistedComplexBundle P)
        (R : TwistedComplexBundle P → RealVecBundle P),
        (∀ E, Nonempty (RealBundleIso (R (Q E)) E)) ∧
        (∀ V, Nonempty (TwistedComplexIso (Q (R V)) V))) ∧
    (∀ (N : ℕ), 1 ≤ N →
      Function.Injective (URGroup.toOrth (N := N)) ∧
      (∀ b : Bool, ∃ A : URGroup N, A.parity = b) ∧
      Nonempty ({A : URGroup N // A.parity = false} ≃ UnitaryN N) ∧
      ∀ (Y : Type) (P : PrincipalC2Bundle Y) (cov : Cover Y) (triv : TrivializedC2Bundle P cov),
        ∃ e : RealCechCocycleU P cov N ≃
            {g : CechCocycleUR cov N // ∀ i j y hi hj, (g.val i j y hi hj).parity = triv.w.val i j y hi hj},
          ∀ h₁ h₂, RealCechCohomologous h₁ h₂ ↔ URCechCohomologous (e h₁).val (e h₂).val) ∧
    (∀ (Y : Type) (P : PrincipalC2Bundle Y) (σ : Y → P.X),
      (∀ y, P.proj (σ y) = y) →
      Nonempty (TwistedComplexBundle P ≃ ComplexVecBundle Y) ∧
      ∀ (N : ℕ) (cov : Cover Y),
        Nonempty (RealCechCocycleU P cov N ≃ CechCocycleU cov N)) := by
  sorry

end OMA.S_mo_375819
