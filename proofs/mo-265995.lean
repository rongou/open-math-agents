import OMAStatements.S_mo_265995
import Mathlib
open OMA.S_mo_265995

theorem OMA.S_mo_265995.degι (H : HyperellipticG2) (P : H.Pt) : H.deg (iota H P) = 0 := by
  rw [iota, H.deg_add, H.deg_neg, H.deg_cls, H.deg_cls]; ring

theorem OMA.S_mo_265995.negι (H : HyperellipticG2) (P : H.Pt) :
    H.neg (iota H P) = iota H (H.τ P) := by
  let G : AddCommGroup H.Pic :=
    { add := H.add, zero := H.zero, neg := H.neg, add_assoc := H.add_assoc,
      zero_add := H.zero_add,
      add_zero := fun a => (H.add_comm a H.zero).trans (H.zero_add a),
      neg_add_cancel := fun a => (H.add_comm (H.neg a) a).trans (H.add_neg a),
      add_comm := H.add_comm,
      nsmul := fun n a => @Nat.rec (fun _ => H.Pic) H.zero (fun _ acc => H.add acc a) n,
      nsmul_zero := fun _ => rfl, nsmul_succ := fun _ _ => rfl,
      zsmul := fun z a => match z with
        | Int.ofNat n => @Nat.rec (fun _ => H.Pic) H.zero (fun _ acc => H.add acc a) n
        | Int.negSucc n => H.neg (@Nat.rec (fun _ => H.Pic) H.zero (fun _ acc => H.add acc a) (n + 1)),
      zsmul_zero' := fun _ => rfl, zsmul_succ' := fun _ _ => rfl, zsmul_neg' := fun _ _ => rfl }
  have e1 : ∀ a b, H.add a b = a + b := fun _ _ => rfl
  have e2 : ∀ a, H.neg a = -a := fun _ => rfl
  have e0 : H.zero = 0 := rfl
  have hr : ∀ P, H.cls P + H.cls (H.τ P) = H.cls H.infty + H.cls H.infty := H.hyper_rel
  simp only [iota, e1, e2]
  have key : -(H.cls P + -H.cls H.infty) - (H.cls (H.τ P) + -H.cls H.infty) =
      -(H.cls P + H.cls (H.τ P) - (H.cls H.infty + H.cls H.infty)) := by abel
  rw [sub_eq_zero.mpr (hr P), neg_zero, sub_eq_zero] at key
  exact key

theorem OMA.S_mo_265995.mem_a (H : HyperellipticG2) (Q₁ Q₂ : H.Pt) (hQ : Q₁ ≠ H.τ Q₂) (P : H.Pt) :
    InTranslateTheta H (deg2Shift H Q₁ Q₂) (iota H P) ↔ P = Q₁ ∨ P = Q₂ := by
  let G : AddCommGroup H.Pic :=
    { add := H.add, zero := H.zero, neg := H.neg, add_assoc := H.add_assoc,
      zero_add := H.zero_add,
      add_zero := fun a => (H.add_comm a H.zero).trans (H.zero_add a),
      neg_add_cancel := fun a => (H.add_comm (H.neg a) a).trans (H.add_neg a),
      add_comm := H.add_comm,
      nsmul := fun n a => @Nat.rec (fun _ => H.Pic) H.zero (fun _ acc => H.add acc a) n,
      nsmul_zero := fun _ => rfl, nsmul_succ := fun _ _ => rfl,
      zsmul := fun z a => match z with
        | Int.ofNat n => @Nat.rec (fun _ => H.Pic) H.zero (fun _ acc => H.add acc a) n
        | Int.negSucc n => H.neg (@Nat.rec (fun _ => H.Pic) H.zero (fun _ acc => H.add acc a) (n + 1)),
      zsmul_zero' := fun _ => rfl, zsmul_succ' := fun _ _ => rfl, zsmul_neg' := fun _ _ => rfl }
  have e1 : ∀ a b, H.add a b = a + b := fun _ _ => rfl
  have e2 : ∀ a, H.neg a = -a := fun _ => rfl
  have e0 : H.zero = 0 := rfl
  have hr : ∀ P, H.cls P + H.cls (H.τ P) = H.cls H.infty + H.cls H.infty := H.hyper_rel
  have du : ∀ P₁ P₂ R₁ R₂ : H.Pt, R₁ ≠ H.τ R₂ → H.cls P₁ + H.cls P₂ = H.cls R₁ + H.cls R₂ →
      (P₁ = R₁ ∧ P₂ = R₂) ∨ (P₁ = R₂ ∧ P₂ = R₁) := H.deg2_unique
  simp only [InTranslateTheta, deg2Shift, iota, e1, e2]
  constructor
  · rintro ⟨R, hR⟩
    have key : H.cls P + H.cls (H.τ R) - (H.cls Q₁ + H.cls Q₂) =
        (H.cls P + -H.cls H.infty - (H.cls R + -H.cls H.infty +
          (H.cls Q₁ + -H.cls H.infty + (H.cls Q₂ + -H.cls H.infty)))) +
        (H.cls R + H.cls (H.τ R) - (H.cls H.infty + H.cls H.infty)) := by abel
    rw [sub_eq_zero.mpr hR, sub_eq_zero.mpr (hr R), add_zero, sub_eq_zero] at key
    rcases du _ _ _ _ hQ key with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inr h1
  · rintro (rfl | rfl)
    · refine ⟨H.τ Q₂, ?_⟩
      have key : H.cls P + -H.cls H.infty - (H.cls (H.τ Q₂) + -H.cls H.infty +
          (H.cls P + -H.cls H.infty + (H.cls Q₂ + -H.cls H.infty))) =
          -(H.cls Q₂ + H.cls (H.τ Q₂) - (H.cls H.infty + H.cls H.infty)) := by abel
      rw [sub_eq_zero.mpr (hr Q₂), neg_zero, sub_eq_zero] at key
      exact key
    · refine ⟨H.τ Q₁, ?_⟩
      have key : H.cls P + -H.cls H.infty - (H.cls (H.τ Q₁) + -H.cls H.infty +
          (H.cls Q₁ + -H.cls H.infty + (H.cls P + -H.cls H.infty))) =
          -(H.cls Q₁ + H.cls (H.τ Q₁) - (H.cls H.infty + H.cls H.infty)) := by abel
      rw [sub_eq_zero.mpr (hr Q₁), neg_zero, sub_eq_zero] at key
      exact key

theorem OMA.S_mo_265995.a_ne (H : HyperellipticG2) (Q₁ Q₂ : H.Pt) (hQ : Q₁ ≠ H.τ Q₂) :
    deg2Shift H Q₁ Q₂ ≠ H.zero := by
  let G : AddCommGroup H.Pic :=
    { add := H.add, zero := H.zero, neg := H.neg, add_assoc := H.add_assoc,
      zero_add := H.zero_add,
      add_zero := fun a => (H.add_comm a H.zero).trans (H.zero_add a),
      neg_add_cancel := fun a => (H.add_comm (H.neg a) a).trans (H.add_neg a),
      add_comm := H.add_comm,
      nsmul := fun n a => @Nat.rec (fun _ => H.Pic) H.zero (fun _ acc => H.add acc a) n,
      nsmul_zero := fun _ => rfl, nsmul_succ := fun _ _ => rfl,
      zsmul := fun z a => match z with
        | Int.ofNat n => @Nat.rec (fun _ => H.Pic) H.zero (fun _ acc => H.add acc a) n
        | Int.negSucc n => H.neg (@Nat.rec (fun _ => H.Pic) H.zero (fun _ acc => H.add acc a) (n + 1)),
      zsmul_zero' := fun _ => rfl, zsmul_succ' := fun _ _ => rfl, zsmul_neg' := fun _ _ => rfl }
  have e1 : ∀ a b, H.add a b = a + b := fun _ _ => rfl
  have e2 : ∀ a, H.neg a = -a := fun _ => rfl
  have e0 : H.zero = 0 := rfl
  have hr : ∀ P, H.cls P + H.cls (H.τ P) = H.cls H.infty + H.cls H.infty := H.hyper_rel
  intro h
  simp only [deg2Shift, iota, e1, e2, e0] at h
  have key : H.cls H.infty + H.cls H.infty - (H.cls Q₁ + H.cls Q₂) =
      -(H.cls Q₁ + -H.cls H.infty + (H.cls Q₂ + -H.cls H.infty)) := by abel
  rw [h, neg_zero, sub_eq_zero] at key
  rcases H.deg2_unique _ _ _ _ hQ key with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · apply hQ; rw [← h1, ← h2, H.τ_infty]
  · apply hQ; rw [← h1, ← h2, H.τ_infty]

theorem OMA.S_mo_265995.neg_a (H : HyperellipticG2) (Q₁ Q₂ : H.Pt) :
    H.neg (deg2Shift H Q₁ Q₂) = deg2Shift H (H.τ Q₁) (H.τ Q₂) := by
  let G : AddCommGroup H.Pic :=
    { add := H.add, zero := H.zero, neg := H.neg, add_assoc := H.add_assoc,
      zero_add := H.zero_add,
      add_zero := fun a => (H.add_comm a H.zero).trans (H.zero_add a),
      neg_add_cancel := fun a => (H.add_comm (H.neg a) a).trans (H.add_neg a),
      add_comm := H.add_comm,
      nsmul := fun n a => @Nat.rec (fun _ => H.Pic) H.zero (fun _ acc => H.add acc a) n,
      nsmul_zero := fun _ => rfl, nsmul_succ := fun _ _ => rfl,
      zsmul := fun z a => match z with
        | Int.ofNat n => @Nat.rec (fun _ => H.Pic) H.zero (fun _ acc => H.add acc a) n
        | Int.negSucc n => H.neg (@Nat.rec (fun _ => H.Pic) H.zero (fun _ acc => H.add acc a) (n + 1)),
      zsmul_zero' := fun _ => rfl, zsmul_succ' := fun _ _ => rfl, zsmul_neg' := fun _ _ => rfl }
  have e1 : ∀ a b, H.add a b = a + b := fun _ _ => rfl
  have e2 : ∀ a, H.neg a = -a := fun _ => rfl
  have e0 : H.zero = 0 := rfl
  have hr : ∀ P, H.cls P + H.cls (H.τ P) = H.cls H.infty + H.cls H.infty := H.hyper_rel
  have nι : ∀ P, -(iota H P) = iota H (H.τ P) := OMA.S_mo_265995.negι H
  show -(iota H Q₁ + iota H Q₂) = iota H (H.τ Q₁) + iota H (H.τ Q₂)
  rw [neg_add, nι, nι]

theorem OMA.S_mo_265995.ι_shift (H : HyperellipticG2) (Q : H.Pt) :
    iota H Q = deg2Shift H Q H.infty := by
  let G : AddCommGroup H.Pic :=
    { add := H.add, zero := H.zero, neg := H.neg, add_assoc := H.add_assoc,
      zero_add := H.zero_add,
      add_zero := fun a => (H.add_comm a H.zero).trans (H.zero_add a),
      neg_add_cancel := fun a => (H.add_comm (H.neg a) a).trans (H.add_neg a),
      add_comm := H.add_comm,
      nsmul := fun n a => @Nat.rec (fun _ => H.Pic) H.zero (fun _ acc => H.add acc a) n,
      nsmul_zero := fun _ => rfl, nsmul_succ := fun _ _ => rfl,
      zsmul := fun z a => match z with
        | Int.ofNat n => @Nat.rec (fun _ => H.Pic) H.zero (fun _ acc => H.add acc a) n
        | Int.negSucc n => H.neg (@Nat.rec (fun _ => H.Pic) H.zero (fun _ acc => H.add acc a) (n + 1)),
      zsmul_zero' := fun _ => rfl, zsmul_succ' := fun _ _ => rfl, zsmul_neg' := fun _ _ => rfl }
  have e1 : ∀ a b, H.add a b = a + b := fun _ _ => rfl
  have e2 : ∀ a, H.neg a = -a := fun _ => rfl
  have e0 : H.zero = 0 := rfl
  have hr : ∀ P, H.cls P + H.cls (H.τ P) = H.cls H.infty + H.cls H.infty := H.hyper_rel
  show iota H Q = iota H Q + iota H H.infty
  rw [show iota H H.infty = 0 from H.add_neg _, add_zero]

theorem OMA.S_mo_265995.sumK (H : HyperellipticG2) (Q₁ Q₂ : H.Pt) :
    H.add (pullTranslateClass H Q₁ Q₂) (pullTranslateClass H (H.τ Q₁) (H.τ Q₂)) =
      H.add (canonicalClass H) (canonicalClass H) := by
  let G : AddCommGroup H.Pic :=
    { add := H.add, zero := H.zero, neg := H.neg, add_assoc := H.add_assoc,
      zero_add := H.zero_add,
      add_zero := fun a => (H.add_comm a H.zero).trans (H.zero_add a),
      neg_add_cancel := fun a => (H.add_comm (H.neg a) a).trans (H.add_neg a),
      add_comm := H.add_comm,
      nsmul := fun n a => @Nat.rec (fun _ => H.Pic) H.zero (fun _ acc => H.add acc a) n,
      nsmul_zero := fun _ => rfl, nsmul_succ := fun _ _ => rfl,
      zsmul := fun z a => match z with
        | Int.ofNat n => @Nat.rec (fun _ => H.Pic) H.zero (fun _ acc => H.add acc a) n
        | Int.negSucc n => H.neg (@Nat.rec (fun _ => H.Pic) H.zero (fun _ acc => H.add acc a) (n + 1)),
      zsmul_zero' := fun _ => rfl, zsmul_succ' := fun _ _ => rfl, zsmul_neg' := fun _ _ => rfl }
  have e1 : ∀ a b, H.add a b = a + b := fun _ _ => rfl
  have e2 : ∀ a, H.neg a = -a := fun _ => rfl
  have e0 : H.zero = 0 := rfl
  have hr : ∀ P, H.cls P + H.cls (H.τ P) = H.cls H.infty + H.cls H.infty := H.hyper_rel
  simp only [pullTranslateClass, canonicalClass, e1]
  have key : H.cls Q₁ + H.cls Q₂ + (H.cls (H.τ Q₁) + H.cls (H.τ Q₂)) -
      (H.cls H.infty + H.cls H.infty + (H.cls H.infty + H.cls H.infty)) =
      (H.cls Q₁ + H.cls (H.τ Q₁) - (H.cls H.infty + H.cls H.infty)) +
      (H.cls Q₂ + H.cls (H.τ Q₂) - (H.cls H.infty + H.cls H.infty)) := by abel
  rw [sub_eq_zero.mpr (hr Q₁), sub_eq_zero.mpr (hr Q₂), add_zero, sub_eq_zero] at key
  exact key

theorem OMA.S_mo_265995.tors (H : HyperellipticG2) (D K : H.Pic) (h : H.add D D = H.add K K) :
    H.add (H.add D (H.neg K)) (H.add D (H.neg K)) = H.zero := by
  let G : AddCommGroup H.Pic :=
    { add := H.add, zero := H.zero, neg := H.neg, add_assoc := H.add_assoc,
      zero_add := H.zero_add,
      add_zero := fun a => (H.add_comm a H.zero).trans (H.zero_add a),
      neg_add_cancel := fun a => (H.add_comm (H.neg a) a).trans (H.add_neg a),
      add_comm := H.add_comm,
      nsmul := fun n a => @Nat.rec (fun _ => H.Pic) H.zero (fun _ acc => H.add acc a) n,
      nsmul_zero := fun _ => rfl, nsmul_succ := fun _ _ => rfl,
      zsmul := fun z a => match z with
        | Int.ofNat n => @Nat.rec (fun _ => H.Pic) H.zero (fun _ acc => H.add acc a) n
        | Int.negSucc n => H.neg (@Nat.rec (fun _ => H.Pic) H.zero (fun _ acc => H.add acc a) (n + 1)),
      zsmul_zero' := fun _ => rfl, zsmul_succ' := fun _ _ => rfl, zsmul_neg' := fun _ _ => rfl }
  have e1 : ∀ a b, H.add a b = a + b := fun _ _ => rfl
  have e2 : ∀ a, H.neg a = -a := fun _ => rfl
  have e0 : H.zero = 0 := rfl
  have hr : ∀ P, H.cls P + H.cls (H.τ P) = H.cls H.infty + H.cls H.infty := H.hyper_rel
  simp only [e1, e2, e0] at h ⊢
  have key : D + -K + (D + -K) = (D + D) - (K + K) := by abel
  rw [key, h, sub_self]

/-- Make Pic an additive group from the given axioms; the hyperelliptic relation
c(R)+c(τR)=2c(∞) turns ι(P) ∈ Θ_a into c(P)+c(τR)=c(Q₁)+c(Q₂), so uniqueness of degree-2
divisors gives Θ ∩ Θ_a; the remaining parts are group identities and degree counts. -/
theorem OMA.solution : type_of% @OMA.S_mo_265995.main := by
  refine ⟨fun H => ⟨OMA.S_mo_265995.degι H, H.add_neg _, fun P₁ P₂ h => ?_,
    OMA.S_mo_265995.negι H, fun x => ?_⟩, fun H Q₁ Q₂ hQ => ?_, fun H Q₁ Q₂ => ?_, ?_⟩
  · have h' : H.add (H.cls P₁) (H.neg (H.cls H.infty)) = H.add (H.cls P₂) (H.neg (H.cls H.infty)) := h
    have := congrArg (fun z => H.add z (H.cls H.infty)) h'
    simp only [H.add_assoc] at this
    rw [H.add_comm (H.neg _) _, H.add_neg, H.add_comm _ H.zero, H.zero_add, H.add_comm _ H.zero,
      H.zero_add] at this
    exact H.cls_inj _ _ this
  · constructor
    · rintro ⟨R, rfl⟩
      exact ⟨H.τ R, OMA.S_mo_265995.negι H R⟩
    · rintro ⟨R, hR⟩
      refine ⟨H.τ R, ?_⟩
      rw [← OMA.S_mo_265995.negι H R, ← hR]
      let G : AddCommGroup H.Pic :=
        { add := H.add, zero := H.zero, neg := H.neg, add_assoc := H.add_assoc,
          zero_add := H.zero_add,
          add_zero := fun a => (H.add_comm a H.zero).trans (H.zero_add a),
          neg_add_cancel := fun a => (H.add_comm (H.neg a) a).trans (H.add_neg a),
          add_comm := H.add_comm,
          nsmul := fun n a => @Nat.rec (fun _ => H.Pic) H.zero (fun _ acc => H.add acc a) n,
          nsmul_zero := fun _ => rfl, nsmul_succ := fun _ _ => rfl,
          zsmul := fun z a => match z with
            | Int.ofNat n => @Nat.rec (fun _ => H.Pic) H.zero (fun _ acc => H.add acc a) n
            | Int.negSucc n => H.neg (@Nat.rec (fun _ => H.Pic) H.zero (fun _ acc => H.add acc a) (n + 1)),
          zsmul_zero' := fun _ => rfl, zsmul_succ' := fun _ _ => rfl, zsmul_neg' := fun _ _ => rfl }
      have e1 : ∀ a b, H.add a b = a + b := fun _ _ => rfl
      have e2 : ∀ a, H.neg a = -a := fun _ => rfl
      have e0 : H.zero = 0 := rfl
      have hr : ∀ P, H.cls P + H.cls (H.τ P) = H.cls H.infty + H.cls H.infty := H.hyper_rel
      simp only [e2]
      exact (neg_neg x).symm
  · dsimp only
    have hQ' : H.τ Q₁ ≠ H.τ (H.τ Q₂) := by
      rw [H.τ_invol]; intro h; apply hQ; rw [← h, H.τ_invol]
    refine ⟨by rw [deg2Shift, H.deg_add, OMA.S_mo_265995.degι, OMA.S_mo_265995.degι]; rfl,
      OMA.S_mo_265995.a_ne H Q₁ Q₂ hQ, OMA.S_mo_265995.neg_a H Q₁ Q₂,
      OMA.S_mo_265995.mem_a H Q₁ Q₂ hQ, fun P => ?_, fun Q hQi => ⟨fun P => ?_, fun P => ?_⟩⟩
    · rw [OMA.S_mo_265995.neg_a, OMA.S_mo_265995.mem_a H _ _ hQ' P]
    · rw [OMA.S_mo_265995.ι_shift H Q]
      exact OMA.S_mo_265995.mem_a H Q H.infty (by rw [H.τ_infty]; exact hQi) P
    · rw [OMA.S_mo_265995.negι, OMA.S_mo_265995.ι_shift H (H.τ Q)]
      refine OMA.S_mo_265995.mem_a H (H.τ Q) H.infty ?_ P
      rw [H.τ_infty]; intro h; apply hQi; rw [← H.τ_invol Q, h, H.τ_infty]
  · have d2 : ∀ A B : H.Pt, H.deg (pullTranslateClass H A B) = 2 := by
      intro A B; rw [pullTranslateClass, H.deg_add, H.deg_cls, H.deg_cls]; rfl
    refine ⟨d2 _ _, d2 _ _, OMA.S_mo_265995.sumK H Q₁ Q₂, fun D hD => ⟨?_, ?_⟩⟩
    · have := congrArg H.deg hD
      rw [H.deg_add, H.deg_add, d2, d2] at this
      omega
    · exact OMA.S_mo_265995.tors H D _ (hD.trans (OMA.S_mo_265995.sumK H Q₁ Q₂))
  · refine ⟨fun a b h1 h2 => by omega, fun H => ⟨?_, fun Q₁ Q₂ => (OMA.S_mo_265995.sumK H Q₁ Q₂).symm⟩,
      fun a b c h1 h2 => ⟨fun h3 => by omega, fun h3 => by omega⟩⟩
    rw [canonicalClass, H.deg_add, H.deg_cls]; rfl
