import OMAStatements.S_mo_455752

namespace OMA.P_mo_455752
open OMA.S_mo_455752

/-!
# Proof of mo-455752 (Sequential colimit of iterated quotients of Cauchy sequences)

Constructive proof with zero `Classical.choice` (`[propext, Quot.sound]` only).
-/

section Part1_UniversalProperty

theorem seqColimit_universal
    (A : Nat → Type) (f : ∀ n, A n → A (n + 1)) (B : Type) (j : ∀ n, A n → B)
    (hj : ∀ n e, j (n + 1) (f n e) = j n e) :
    ∃ u : SeqColimit A f → B,
      (∀ n e, u (seqInj n e) = j n e) ∧
      (∀ u' : SeqColimit A f → B, (∀ n e, u' (seqInj n e) = j n e) → u' = u) := by
  let u : SeqColimit A f → B :=
    Quot.lift (fun p => j p.1 p.2)
      (fun _ _ h => by
        cases h with
        | step n e => exact (hj n e).symm)
  refine ⟨u, fun _ _ => rfl, ?_⟩
  intro u' hu'
  funext x
  induction x using Quot.ind with
  | _ p => exact hu' p.1 p.2

end Part1_UniversalProperty

section Part2_AdamekInitialAlgebra

private def shiftTo (F : TypeFunctor) :
    SeqColimit (fun n => F.obj (iterEmptyObj F n))
      (fun n => F.map (iterEmptyMap F n)) →
      InitialIterColimit F :=
  Quot.lift
    (fun p => seqInj (A := iterEmptyObj F) (f := iterEmptyMap F) (p.1 + 1) p.2)
    (fun _ _ h => by
      cases h with
      | step n e =>
        exact Quot.sound (SeqColimRel.step
          (A := iterEmptyObj F) (f := iterEmptyMap F) (n + 1) e))

private def shiftFrom (F : TypeFunctor) :
    InitialIterColimit F →
      SeqColimit (fun n => F.obj (iterEmptyObj F n))
        (fun n => F.map (iterEmptyMap F n)) :=
  Quot.lift
    (fun p => match p with
      | ⟨0, e⟩ => Empty.elim e
      | ⟨n + 1, e⟩ => seqInj (A := fun m => F.obj (iterEmptyObj F m))
          (f := fun m => F.map (iterEmptyMap F m)) n e)
    (fun _ _ h => by
      cases h with
      | step n e =>
        cases n with
        | zero => exact Empty.elim e
        | succ m =>
          exact Quot.sound (SeqColimRel.step
            (A := fun k => F.obj (iterEmptyObj F k))
            (f := fun k => F.map (iterEmptyMap F k)) m e))

private lemma shiftTo_shiftFrom (F : TypeFunctor) (x : InitialIterColimit F) :
    shiftTo F (shiftFrom F x) = x := by
  induction x using Quot.ind with
  | _ p =>
    rcases p with ⟨n, e⟩
    cases n with
    | zero => exact Empty.elim e
    | succ m => rfl

private lemma shiftFrom_shiftTo (F : TypeFunctor)
    (y : SeqColimit (fun n => F.obj (iterEmptyObj F n))
      (fun n => F.map (iterEmptyMap F n))) :
    shiftFrom F (shiftTo F y) = y := by
  induction y using Quot.ind with
  | _ p => rfl

private def iterCoconeMap (F : TypeFunctor) (B : FAlgebra F) :
    (n : Nat) → iterEmptyObj F n → B.carrier
  | 0 => Empty.elim
  | n + 1 => fun x => B.alg (F.map (iterCoconeMap F B n) x)

private lemma iterCoconeMap_compat (F : TypeFunctor) (B : FAlgebra F) :
    ∀ (n : Nat) (e : iterEmptyObj F n),
      iterCoconeMap F B (n + 1) (iterEmptyMap F n e) = iterCoconeMap F B n e := by
  intro n
  induction n with
  | zero => intro e; exact Empty.elim e
  | succ m ih =>
    intro e
    have hfun : (iterCoconeMap F B (m + 1) ∘ iterEmptyMap F m) = iterCoconeMap F B m := by
      funext x
      exact ih x
    exact (congrArg B.alg (F.map_comp (iterCoconeMap F B (m + 1)) (iterEmptyMap F m) e).symm).trans
      (congrArg (fun g => B.alg (F.map g e)) hfun)

theorem adamek_initial_algebra (F : TypeFunctor) (P : SeqColimPreservation F) :
    ∃ (alg : FAlgebra F),
      alg.carrier = InitialIterColimit F ∧
      Function.Bijective alg.alg ∧
      ∀ (B : FAlgebra F),
        ∃ h : alg.carrier → B.carrier,
          (∀ y : F.obj alg.carrier, h (alg.alg y) = B.alg (F.map h y)) ∧
          (∀ h' : alg.carrier → B.carrier,
            (∀ y : F.obj alg.carrier, h' (alg.alg y) = B.alg (F.map h' y)) →
            h' = h) := by
  let σ : F.obj (InitialIterColimit F) → InitialIterColimit F :=
    fun y => shiftTo F (P.inv (iterEmptyObj F) (iterEmptyMap F) y)
  let σInv : InitialIterColimit F → F.obj (InitialIterColimit F) :=
    fun x => seqColimComparison F (iterEmptyObj F) (iterEmptyMap F) (shiftFrom F x)
  have hσ_left : ∀ y, σInv (σ y) = y := fun y =>
    (congrArg (seqColimComparison F (iterEmptyObj F) (iterEmptyMap F))
      (shiftFrom_shiftTo F (P.inv (iterEmptyObj F) (iterEmptyMap F) y))).trans
      (P.right_inv (iterEmptyObj F) (iterEmptyMap F) y)
  have hσ_right : ∀ x, σ (σInv x) = x := fun x => by
    change shiftTo F (P.inv (iterEmptyObj F) (iterEmptyMap F)
      (seqColimComparison F (iterEmptyObj F) (iterEmptyMap F) (shiftFrom F x))) = x
    rw [P.left_inv, shiftTo_shiftFrom]
  have hσ_inj : ∀ n (e : F.obj (iterEmptyObj F n)),
      σ (F.map (seqInj (A := iterEmptyObj F) (f := iterEmptyMap F) n) e) =
        seqInj (A := iterEmptyObj F) (f := iterEmptyMap F) (n + 1) e := fun n e => by
    change shiftTo F (P.inv (iterEmptyObj F) (iterEmptyMap F)
      (seqColimComparison F (iterEmptyObj F) (iterEmptyMap F)
        (seqInj (A := fun m => F.obj (iterEmptyObj F m))
          (f := fun m => F.map (iterEmptyMap F m)) n e))) =
      seqInj (A := iterEmptyObj F) (f := iterEmptyMap F) (n + 1) e
    rw [P.left_inv]
    rfl
  refine ⟨⟨InitialIterColimit F, σ⟩, rfl, ⟨?_, ?_⟩, ?_⟩
  · intro y₁ y₂ h
    have h' := congrArg σInv h
    rw [hσ_left, hσ_left] at h'
    exact h'
  · intro x
    exact ⟨σInv x, hσ_right x⟩
  · intro B
    let h : InitialIterColimit F → B.carrier :=
      Quot.lift (fun p => iterCoconeMap F B p.1 p.2)
        (fun _ _ hrel => by
          cases hrel with
          | step n e => exact (iterCoconeMap_compat F B n e).symm)
    have h_hom : ∀ y : F.obj (InitialIterColimit F), h (σ y) = B.alg (F.map h y) := by
      intro y
      have hy : y = seqColimComparison F (iterEmptyObj F) (iterEmptyMap F)
          (P.inv (iterEmptyObj F) (iterEmptyMap F) y) := (P.right_inv _ _ y).symm
      rw [hy]
      generalize P.inv (iterEmptyObj F) (iterEmptyMap F) y = z
      induction z using Quot.ind with
      | _ p =>
        rcases p with ⟨n, e⟩
        change h (σ (F.map (seqInj (A := iterEmptyObj F) (f := iterEmptyMap F) n) e)) =
          B.alg (F.map h (F.map (seqInj (A := iterEmptyObj F) (f := iterEmptyMap F) n) e))
        have hs := congrArg h (hσ_inj n e)
        have hc := congrArg B.alg (F.map_comp h (seqInj (A := iterEmptyObj F) (f := iterEmptyMap F) n) e)
        exact hs.trans hc
    refine ⟨h, h_hom, ?_⟩
    intro h' hh'
    funext x
    induction x using Quot.ind with
    | _ p =>
      rcases p with ⟨n, e⟩
      induction n with
      | zero => exact Empty.elim e
      | succ m ih =>
        have hcomp : (h' ∘ seqInj (A := iterEmptyObj F) (f := iterEmptyMap F) m) =
            iterCoconeMap F B m := by
          funext a
          exact ih a
        calc
          h' (seqInj (A := iterEmptyObj F) (f := iterEmptyMap F) (m + 1) e)
              = h' (σ (F.map (seqInj (A := iterEmptyObj F) (f := iterEmptyMap F) m) e)) :=
                congrArg h' (hσ_inj m e).symm
          _ = B.alg (F.map h' (F.map (seqInj (A := iterEmptyObj F) (f := iterEmptyMap F) m) e)) :=
                hh' _
          _ = B.alg (F.map (h' ∘ seqInj (A := iterEmptyObj F) (f := iterEmptyMap F) m) e) :=
                congrArg B.alg (F.map_comp h' (seqInj (A := iterEmptyObj F) (f := iterEmptyMap F) m) e).symm
          _ = B.alg (F.map (iterCoconeMap F B m) e) :=
                congrArg (fun g => B.alg (F.map g e)) hcomp
          _ = h (seqInj (A := iterEmptyObj F) (f := iterEmptyMap F) (m + 1) e) := rfl

end Part2_AdamekInitialAlgebra

section Part3_OptionPositiveWitness

private lemma seqInj_none_eq (A : Nat → Type) (f : ∀ n, A n → A (n + 1)) (n : Nat) :
    seqInj (A := fun m => Option (A m)) (f := fun m => Option.map (f m)) 0 Option.none =
      seqInj (A := fun m => Option (A m)) (f := fun m => Option.map (f m)) n Option.none := by
  induction n with
  | zero => rfl
  | succ m ih =>
    exact ih.trans (Quot.sound (SeqColimRel.step
      (A := fun k => Option (A k)) (f := fun k => Option.map (f k)) m Option.none))

theorem option_preserves_seqColimit :
    Nonempty (SeqColimPreservation optionFunctor) := by
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · intro A f y
    match y with
    | Option.none =>
      exact seqInj (A := fun m => Option (A m)) (f := fun m => Option.map (f m)) 0 Option.none
    | Option.some x =>
      exact Quot.lift
        (fun p => seqInj (A := fun m => Option (A m)) (f := fun m => Option.map (f m))
          p.1 (Option.some p.2))
        (fun _ _ h => by
          cases h with
          | step n e =>
            exact Quot.sound (SeqColimRel.step
              (A := fun k => Option (A k)) (f := fun k => Option.map (f k)) n (Option.some e)))
        x
  · intro A f x
    induction x using Quot.ind with
    | _ p =>
      rcases p with ⟨n, ox⟩
      cases ox with
      | none => exact seqInj_none_eq A f n
      | some e => rfl
  · intro A f y
    cases y with
    | none => rfl
    | some x =>
      induction x using Quot.ind with
      | _ p => rfl

end Part3_OptionPositiveWitness

section Part4_DyadicNegativeWitness

private abbrev dyInj (n : Nat) (a : Int) : DyadicColimitType :=
  seqInj (A := fun m => (dyadicLevel m).carrier) (f := fun m => (dyadicStep m).toFun) n a

private def dyadicEq (p q : Σ n : Nat, (dyadicLevel n).carrier) : Prop :=
  let a : Int := p.2
  let b : Int := q.2
  a * (2 ^ q.1 : Int) = b * (2 ^ p.1 : Int)

private lemma int_two_pow_ne_zero (n : Nat) : ((2 : Int) ^ n) ≠ 0 := by
  induction n with
  | zero => decide
  | succ m ih =>
    rw [Int.pow_succ]
    intro h
    rcases Int.mul_eq_zero.mp h with hm | h2
    · exact ih hm
    · exact absurd h2 (by decide)

private lemma dyadicEq_refl (p : Σ n : Nat, (dyadicLevel n).carrier) : dyadicEq p p := rfl

private lemma dyadicEq_symm {p q : Σ n : Nat, (dyadicLevel n).carrier}
    (h : dyadicEq p q) : dyadicEq q p := h.symm

private lemma dyadicEq_trans {p q r : Σ n : Nat, (dyadicLevel n).carrier}
    (hpq : dyadicEq p q) (hqr : dyadicEq q r) : dyadicEq p r := by
  unfold dyadicEq at hpq hqr ⊢
  let a : Int := p.2
  let b : Int := q.2
  let c : Int := r.2
  have hmul : (a * (2 : Int) ^ r.1) * (2 : Int) ^ q.1 =
      (c * (2 : Int) ^ p.1) * (2 : Int) ^ q.1 := by
    calc
      (a * (2 : Int) ^ r.1) * (2 : Int) ^ q.1
          = (a * (2 : Int) ^ q.1) * (2 : Int) ^ r.1 := by
            rw [Int.mul_assoc, Int.mul_comm ((2 : Int) ^ r.1), ← Int.mul_assoc]
      _ = (b * (2 : Int) ^ p.1) * (2 : Int) ^ r.1 := by rw [hpq]
      _ = (b * (2 : Int) ^ r.1) * (2 : Int) ^ p.1 := by
            rw [Int.mul_assoc, Int.mul_comm ((2 : Int) ^ p.1), ← Int.mul_assoc]
      _ = (c * (2 : Int) ^ q.1) * (2 : Int) ^ p.1 := by rw [hqr]
      _ = (c * (2 : Int) ^ p.1) * (2 : Int) ^ q.1 := by
            rw [Int.mul_assoc, Int.mul_comm ((2 : Int) ^ q.1), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right (int_two_pow_ne_zero q.1) hmul

private lemma dyadicEq_of_eq {n m : Nat} {a b : Int}
    (h : dyInj n a = dyInj m b) : a * (2 : Int) ^ m = b * (2 : Int) ^ n := by
  let p : Σ k : Nat, (dyadicLevel k).carrier := ⟨n, a⟩
  let P : DyadicColimitType → Prop :=
    Quot.lift (fun q => dyadicEq p q)
      (fun q₁ q₂ hrel => by
        cases hrel with
        | step l e =>
          have hstep : dyadicEq ⟨l, e⟩ ⟨l + 1, (dyadicStep l).toFun e⟩ := by
            unfold dyadicEq
            let v : Int := e
            change v * (2 : Int) ^ (l + 1) = (2 * v) * (2 : Int) ^ l
            rw [Int.pow_succ, Int.mul_comm (2 : Int) v, Int.mul_assoc, Int.mul_comm ((2 : Int) ^ l) 2]
          exact propext
            ⟨fun h1 => dyadicEq_trans h1 hstep,
             fun h2 => dyadicEq_trans h2 (dyadicEq_symm hstep)⟩)
  have hp : P (dyInj n a) = P (dyInj m b) := congrArg P h
  exact hp.mp (dyadicEq_refl p)

private lemma dyInj_shift (n d : Nat) (a : Int) :
    dyInj n a = dyInj (n + d) (a * (2 : Int) ^ d) := by
  induction d with
  | zero =>
    change dyInj n a = dyInj n (a * 1)
    rw [Int.mul_one]
  | succ k ih =>
    have hstep : dyInj (n + k) (a * (2 : Int) ^ k) =
        dyInj (n + k + 1) (2 * (a * (2 : Int) ^ k)) :=
      Quot.sound (SeqColimRel.step
        (A := fun m => (dyadicLevel m).carrier)
        (f := fun m => (dyadicStep m).toFun) (n + k) (a * (2 : Int) ^ k))
    have hmul : 2 * (a * (2 : Int) ^ k) = a * (2 : Int) ^ (k + 1) := by
      rw [Int.pow_succ, ← Int.mul_assoc, Int.mul_comm 2 a, Int.mul_assoc, Int.mul_comm 2 ((2 : Int) ^ k)]
    rw [hmul] at hstep
    exact ih.trans hstep

private lemma nat_pow_two_pos (n : Nat) : 0 < 2 ^ n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ m ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_pos ih (by decide)

private lemma int_natAbs_two_pow (n : Nat) : ((2 : Int) ^ n).natAbs = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [Int.pow_succ, Int.natAbs_mul, ih, Nat.pow_succ]
    rfl

private lemma dyadic_close_cross {k n m : Nat} {a b : Int}
    (h : dyadicColimitMetric.close k (dyInj n a) (dyInj m b)) :
    (a * (2 : Int) ^ m - b * (2 : Int) ^ n).natAbs * 2 ^ k ≤ 2 ^ (n + m) := by
  rcases h with ⟨l, a', b', ha, hb, hclose⟩
  have ha' : a * (2 : Int) ^ l = a' * (2 : Int) ^ n := dyadicEq_of_eq ha
  have hb' : b * (2 : Int) ^ l = b' * (2 : Int) ^ m := dyadicEq_of_eq hb
  have hsub : (a * (2 : Int) ^ m - b * (2 : Int) ^ n) * (2 : Int) ^ l =
      (a' - b') * (2 : Int) ^ (n + m) := by
    rw [Int.sub_mul, Int.sub_mul, Int.pow_add]
    have h1 : a * (2 : Int) ^ m * (2 : Int) ^ l = a' * ((2 : Int) ^ n * (2 : Int) ^ m) := by
      calc
        a * (2 : Int) ^ m * (2 : Int) ^ l
            = (a * (2 : Int) ^ l) * (2 : Int) ^ m := by
              rw [Int.mul_assoc, Int.mul_comm ((2 : Int) ^ m), ← Int.mul_assoc]
        _ = (a' * (2 : Int) ^ n) * (2 : Int) ^ m := by rw [ha']
        _ = a' * ((2 : Int) ^ n * (2 : Int) ^ m) := Int.mul_assoc _ _ _
    have h2 : b * (2 : Int) ^ n * (2 : Int) ^ l = b' * ((2 : Int) ^ n * (2 : Int) ^ m) := by
      calc
        b * (2 : Int) ^ n * (2 : Int) ^ l
            = (b * (2 : Int) ^ l) * (2 : Int) ^ n := by
              rw [Int.mul_assoc, Int.mul_comm ((2 : Int) ^ n), ← Int.mul_assoc]
        _ = (b' * (2 : Int) ^ m) * (2 : Int) ^ n := by rw [hb']
        _ = b' * ((2 : Int) ^ n * (2 : Int) ^ m) := by
              rw [Int.mul_assoc, Int.mul_comm ((2 : Int) ^ m)]
    rw [h1, h2]
  have habs : (a * (2 : Int) ^ m - b * (2 : Int) ^ n).natAbs * 2 ^ l =
      (a' - b').natAbs * 2 ^ (n + m) := by
    have := congrArg Int.natAbs hsub
    rw [Int.natAbs_mul, Int.natAbs_mul, int_natAbs_two_pow, int_natAbs_two_pow] at this
    exact this
  have hmul_le : 2 ^ l * ((a * (2 : Int) ^ m - b * (2 : Int) ^ n).natAbs * 2 ^ k) ≤
      2 ^ l * 2 ^ (n + m) := by
    calc
      2 ^ l * ((a * (2 : Int) ^ m - b * (2 : Int) ^ n).natAbs * 2 ^ k)
          = ((a * (2 : Int) ^ m - b * (2 : Int) ^ n).natAbs * 2 ^ l) * 2 ^ k := by
            rw [Nat.mul_comm (2 ^ l), Nat.mul_assoc, Nat.mul_comm (2 ^ k), ← Nat.mul_assoc]
      _ = ((a' - b').natAbs * 2 ^ (n + m)) * 2 ^ k := by rw [habs]
      _ = ((a' - b').natAbs * 2 ^ k) * 2 ^ (n + m) := by
            rw [Nat.mul_assoc, Nat.mul_comm (2 ^ (n + m)), ← Nat.mul_assoc]
      _ ≤ 2 ^ l * 2 ^ (n + m) := Nat.mul_le_mul_right _ hclose
  exact Nat.le_of_mul_le_mul_left hmul_le (nat_pow_two_pos l)

private lemma dyadic_close_refl (k : Nat) (u : DyadicColimitType) :
    dyadicColimitMetric.close k u u := by
  induction u using Quot.ind with
  | _ p =>
    rcases p with ⟨n, a⟩
    let v : Int := a
    refine ⟨n, v, v, rfl, rfl, ?_⟩
    change (v - v).natAbs * 2 ^ k ≤ 2 ^ n
    rw [Int.sub_self, Int.natAbs_zero, Nat.zero_mul]
    exact Nat.zero_le _

private lemma dyadic_close_symm {k : Nat} {u v : DyadicColimitType}
    (h : dyadicColimitMetric.close k u v) : dyadicColimitMetric.close k v u := by
  rcases h with ⟨n, a, b, hu, hv, hclose⟩
  refine ⟨n, b, a, hv, hu, ?_⟩
  change (b - a).natAbs * 2 ^ k ≤ 2 ^ n
  have hba : (b - a).natAbs = (a - b).natAbs := by
    have hneg : b - a = -(a - b) := by rw [Int.neg_sub]
    rw [hneg, Int.natAbs_neg]
  rw [hba]
  exact hclose

private lemma dyadic_close_trans {k : Nat} {u v w : DyadicColimitType}
    (huv : dyadicColimitMetric.close (k + 1) u v)
    (hvw : dyadicColimitMetric.close (k + 1) v w) :
    dyadicColimitMetric.close k u w := by
  induction u using Quot.ind with
  | _ pu =>
    induction v using Quot.ind with
    | _ pv =>
      induction w using Quot.ind with
      | _ pw =>
        rcases pu with ⟨n₁, a₁⟩
        rcases pv with ⟨n₂, a₂⟩
        rcases pw with ⟨n₃, a₃⟩
        let x₁ : Int := a₁
        let x₂ : Int := a₂
        let x₃ : Int := a₃
        have h12 := dyadic_close_cross huv
        have h23 := dyadic_close_cross hvw
        refine ⟨n₁ + n₂ + n₃, x₁ * (2 : Int) ^ (n₂ + n₃), x₃ * (2 : Int) ^ (n₁ + n₂), ?_, ?_, ?_⟩
        · have h1 := dyInj_shift n₁ (n₂ + n₃) x₁
          rw [← Nat.add_assoc] at h1
          exact h1
        · have hcomm : n₃ + (n₁ + n₂) = n₁ + n₂ + n₃ := Nat.add_comm n₃ (n₁ + n₂)
          have hs := dyInj_shift n₃ (n₁ + n₂) x₃
          rw [hcomm] at hs
          exact hs
        · change (x₁ * (2 : Int) ^ (n₂ + n₃) - x₃ * (2 : Int) ^ (n₁ + n₂)).natAbs * 2 ^ k ≤
            2 ^ (n₁ + n₂ + n₃)
          have hsplit : x₁ * (2 : Int) ^ (n₂ + n₃) - x₃ * (2 : Int) ^ (n₁ + n₂) =
              (x₁ * (2 : Int) ^ n₂ - x₂ * (2 : Int) ^ n₁) * (2 : Int) ^ n₃ +
              (x₂ * (2 : Int) ^ n₃ - x₃ * (2 : Int) ^ n₂) * (2 : Int) ^ n₁ := by
            rw [Int.sub_mul, Int.sub_mul, Int.pow_add, Int.pow_add,
              ← Int.mul_assoc x₁, ← Int.mul_assoc x₃]
            have hmid : x₂ * (2 : Int) ^ n₁ * (2 : Int) ^ n₃ =
                x₂ * (2 : Int) ^ n₃ * (2 : Int) ^ n₁ := by
              rw [Int.mul_assoc, Int.mul_comm ((2 : Int) ^ n₁), ← Int.mul_assoc]
            have hr : x₃ * (2 : Int) ^ n₂ * (2 : Int) ^ n₁ =
                x₃ * (2 : Int) ^ n₁ * (2 : Int) ^ n₂ := by
              rw [Int.mul_assoc, Int.mul_comm ((2 : Int) ^ n₂), ← Int.mul_assoc]
            rw [hmid, hr, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc, ← Int.add_assoc (-(x₂ * (2 : Int) ^ n₃ * (2 : Int) ^ n₁)), Int.add_left_neg, Int.zero_add]
          have htri : (x₁ * (2 : Int) ^ (n₂ + n₃) - x₃ * (2 : Int) ^ (n₁ + n₂)).natAbs ≤
              (x₁ * (2 : Int) ^ n₂ - x₂ * (2 : Int) ^ n₁).natAbs * 2 ^ n₃ +
              (x₂ * (2 : Int) ^ n₃ - x₃ * (2 : Int) ^ n₂).natAbs * 2 ^ n₁ := by
            rw [hsplit]
            calc
              ((x₁ * (2 : Int) ^ n₂ - x₂ * (2 : Int) ^ n₁) * (2 : Int) ^ n₃ +
                  (x₂ * (2 : Int) ^ n₃ - x₃ * (2 : Int) ^ n₂) * (2 : Int) ^ n₁).natAbs
                  ≤ ((x₁ * (2 : Int) ^ n₂ - x₂ * (2 : Int) ^ n₁) * (2 : Int) ^ n₃).natAbs +
                    ((x₂ * (2 : Int) ^ n₃ - x₃ * (2 : Int) ^ n₂) * (2 : Int) ^ n₁).natAbs :=
                    Int.natAbs_add_le _ _
              _ = (x₁ * (2 : Int) ^ n₂ - x₂ * (2 : Int) ^ n₁).natAbs * 2 ^ n₃ +
                  (x₂ * (2 : Int) ^ n₃ - x₃ * (2 : Int) ^ n₂).natAbs * 2 ^ n₁ := by
                    rw [Int.natAbs_mul, Int.natAbs_mul, int_natAbs_two_pow, int_natAbs_two_pow]
          have h2le : 2 * ((x₁ * (2 : Int) ^ (n₂ + n₃) - x₃ * (2 : Int) ^ (n₁ + n₂)).natAbs * 2 ^ k) ≤
              2 * 2 ^ (n₁ + n₂ + n₃) := by
            have hstep1 : 2 * ((x₁ * (2 : Int) ^ (n₂ + n₃) - x₃ * (2 : Int) ^ (n₁ + n₂)).natAbs * 2 ^ k) ≤
                (x₁ * (2 : Int) ^ n₂ - x₂ * (2 : Int) ^ n₁).natAbs * 2 ^ (k + 1) * 2 ^ n₃ +
                (x₂ * (2 : Int) ^ n₃ - x₃ * (2 : Int) ^ n₂).natAbs * 2 ^ (k + 1) * 2 ^ n₁ := by
              calc
                2 * ((x₁ * (2 : Int) ^ (n₂ + n₃) - x₃ * (2 : Int) ^ (n₁ + n₂)).natAbs * 2 ^ k)
                    = (x₁ * (2 : Int) ^ (n₂ + n₃) - x₃ * (2 : Int) ^ (n₁ + n₂)).natAbs * 2 ^ (k + 1) := by
                      rw [Nat.pow_succ, Nat.mul_comm 2, Nat.mul_assoc, Nat.mul_comm (2 ^ k) 2]
                _ ≤ ((x₁ * (2 : Int) ^ n₂ - x₂ * (2 : Int) ^ n₁).natAbs * 2 ^ n₃ +
                      (x₂ * (2 : Int) ^ n₃ - x₃ * (2 : Int) ^ n₂).natAbs * 2 ^ n₁) * 2 ^ (k + 1) :=
                      Nat.mul_le_mul_right _ htri
                _ = (x₁ * (2 : Int) ^ n₂ - x₂ * (2 : Int) ^ n₁).natAbs * 2 ^ (k + 1) * 2 ^ n₃ +
                    (x₂ * (2 : Int) ^ n₃ - x₃ * (2 : Int) ^ n₂).natAbs * 2 ^ (k + 1) * 2 ^ n₁ := by
                      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ n₃), ← Nat.mul_assoc,
                        Nat.mul_assoc _ (2 ^ n₁), Nat.mul_comm (2 ^ n₁), ← Nat.mul_assoc]
            have hb1 : (x₁ * (2 : Int) ^ n₂ - x₂ * (2 : Int) ^ n₁).natAbs * 2 ^ (k + 1) * 2 ^ n₃ ≤
                2 ^ (n₁ + n₂ + n₃) := by
              rw [Nat.pow_add 2 (n₁ + n₂) n₃]
              exact Nat.mul_le_mul_right _ h12
            have hb2 : (x₂ * (2 : Int) ^ n₃ - x₃ * (2 : Int) ^ n₂).natAbs * 2 ^ (k + 1) * 2 ^ n₁ ≤
                2 ^ (n₁ + n₂ + n₃) := by
              have hpow : 2 ^ (n₁ + n₂ + n₃) = 2 ^ (n₂ + n₃) * 2 ^ n₁ := by
                rw [← Nat.pow_add, Nat.add_comm (n₂ + n₃), ← Nat.add_assoc]
              rw [hpow]
              exact Nat.mul_le_mul_right _ h23
            calc
              2 * ((x₁ * (2 : Int) ^ (n₂ + n₃) - x₃ * (2 : Int) ^ (n₁ + n₂)).natAbs * 2 ^ k)
                  ≤ 2 ^ (n₁ + n₂ + n₃) + 2 ^ (n₁ + n₂ + n₃) :=
                    Nat.le_trans hstep1 (Nat.add_le_add hb1 hb2)
              _ = 2 * 2 ^ (n₁ + n₂ + n₃) := by rw [Nat.two_mul]
          exact Nat.le_of_mul_le_mul_left h2le (by decide)

private lemma cauchyEquiv_dyadic_refl (s : ModCauchySeq dyadicColimitMetric) :
    CauchyEquiv s s :=
  fun k => ⟨0, fun n _ => dyadic_close_refl k (s.val n)⟩

private lemma cauchyEquiv_dyadic_symm {s t : ModCauchySeq dyadicColimitMetric}
    (h : CauchyEquiv s t) : CauchyEquiv t s := fun k =>
  let ⟨N, hN⟩ := h k
  ⟨N, fun n hn => dyadic_close_symm (hN n hn)⟩

private lemma cauchyEquiv_dyadic_trans {s t u : ModCauchySeq dyadicColimitMetric}
    (hst : CauchyEquiv s t) (htu : CauchyEquiv t u) : CauchyEquiv s u := fun k =>
  let ⟨N₁, hN₁⟩ := hst (k + 1)
  let ⟨N₂, hN₂⟩ := htu (k + 1)
  ⟨N₁ + N₂, fun n hn =>
    dyadic_close_trans
      (hN₁ n (Nat.le_trans (Nat.le_add_right N₁ N₂) hn))
      (hN₂ n (Nat.le_trans (Nat.le_add_left N₂ N₁) hn))⟩

private lemma quotCauchy_dyadic_exact {s t : ModCauchySeq dyadicColimitMetric}
    (h : Quot.mk (@CauchyEquiv dyadicColimitMetric) s =
      Quot.mk (@CauchyEquiv dyadicColimitMetric) t) :
    CauchyEquiv s t := by
  let P : QuotCauchy dyadicColimitMetric → Prop :=
    Quot.lift (fun u => CauchyEquiv s u)
      (fun a b hab => propext
        ⟨fun hsa => cauchyEquiv_dyadic_trans hsa hab,
         fun hsb => cauchyEquiv_dyadic_trans hsb (cauchyEquiv_dyadic_symm hab)⟩)
  have hp : P (Quot.mk _ s) = P (Quot.mk _ t) := congrArg P h
  exact hp.mp (cauchyEquiv_dyadic_refl s)

/-- Partial sums `a_m = ∑_{j=0}^m 4^{m-j}`, satisfying `3 * a_m + 1 = 4^{m+1}`. -/
private def geomNum : Nat → Nat
  | 0 => 1
  | m + 1 => 4 * geomNum m + 1

private lemma geomNum_spec (m : Nat) : 3 * geomNum m + 1 = 4 ^ (m + 1) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    unfold geomNum
    calc
      3 * (4 * geomNum k + 1) + 1
          = 4 * (3 * geomNum k + 1) := by
            rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc 3 4, Nat.mul_comm 3 4, Nat.mul_assoc]
      _ = 4 * 4 ^ (k + 1) := by rw [ih]
      _ = 4 ^ (k + 2) := by rw [Nat.pow_succ 4 (k + 1), Nat.mul_comm]

private lemma four_pow_eq_two_pow_double (m : Nat) : 4 ^ m = 2 ^ (2 * m) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have h2 : 2 * (k + 1) = 2 * k + 2 := by rw [Nat.mul_add]
    rw [Nat.pow_succ, ih, h2, Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]

private lemma geomNum_le_shift (m d : Nat) :
    geomNum m * 4 ^ d ≤ geomNum (m + d) ∧
    3 * (geomNum (m + d) - geomNum m * 4 ^ d) + 1 = 4 ^ d := by
  have h1 := geomNum_spec m
  have h2 := geomNum_spec (m + d)
  have hmul : 3 * (geomNum m * 4 ^ d) + 4 ^ d = 4 ^ (m + d + 1) := by
    calc
      3 * (geomNum m * 4 ^ d) + 4 ^ d
          = (3 * geomNum m + 1) * 4 ^ d := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      _ = 4 ^ (m + 1) * 4 ^ d := by rw [h1]
      _ = 4 ^ (m + d + 1) := by
            rw [← Nat.pow_add, Nat.add_assoc, Nat.add_comm 1 d, ← Nat.add_assoc]
  have hle3 : 3 * (geomNum m * 4 ^ d) ≤ 3 * geomNum (m + d) := by
    have h4pos : 1 ≤ 4 ^ d := by
      rw [four_pow_eq_two_pow_double]
      exact nat_pow_two_pos (2 * d)
    have hstep : 3 * (geomNum m * 4 ^ d) + 1 ≤ 3 * geomNum (m + d) + 1 := by
      rw [h2, ← hmul]
      exact Nat.add_le_add_left h4pos _
    exact Nat.le_of_add_le_add_right hstep
  have hle : geomNum m * 4 ^ d ≤ geomNum (m + d) :=
    Nat.le_of_mul_le_mul_left hle3 (by decide)
  refine ⟨hle, ?_⟩

  have hsum : (3 * (geomNum (m + d) - geomNum m * 4 ^ d) + 1) + 3 * (geomNum m * 4 ^ d) =
      4 ^ d + 3 * (geomNum m * 4 ^ d) := by
    calc
      (3 * (geomNum (m + d) - geomNum m * 4 ^ d) + 1) + 3 * (geomNum m * 4 ^ d)
          = (3 * (geomNum (m + d) - geomNum m * 4 ^ d) + 3 * (geomNum m * 4 ^ d)) + 1 := by
            rw [Nat.add_assoc, Nat.add_comm 1, ← Nat.add_assoc]
      _ = 3 * ((geomNum (m + d) - geomNum m * 4 ^ d) + geomNum m * 4 ^ d) + 1 := by
            rw [← Nat.mul_add]
      _ = 3 * geomNum (m + d) + 1 := by rw [Nat.sub_add_cancel hle]
      _ = 4 ^ (m + d + 1) := h2
      _ = 3 * (geomNum m * 4 ^ d) + 4 ^ d := hmul.symm
      _ = 4 ^ d + 3 * (geomNum m * 4 ^ d) := Nat.add_comm _ _
  exact Nat.add_right_cancel hsum

private lemma diag_close_le {k m n : Nat} (hkm : k ≤ m) (hmn : m ≤ n) :
    dyadicColimitMetric.close k
      (dyInj (2 * m) (geomNum m : Int))
      (dyInj (2 * n) (geomNum n : Int)) := by
  let d := n - m
  have hmd : m + d = n := Nat.add_sub_of_le hmn
  have h2n : 2 * m + 2 * d = 2 * n := by
    rw [← Nat.mul_add, hmd]
  have hshift := dyInj_shift (2 * m) (2 * d) (geomNum m : Int)
  rw [h2n] at hshift
  refine ⟨2 * n, (geomNum m : Int) * (2 : Int) ^ (2 * d), (geomNum n : Int), hshift, rfl, ?_⟩
  change (((geomNum m : Int) * (2 : Int) ^ (2 * d)) - (geomNum n : Int)).natAbs * 2 ^ k ≤
    2 ^ (2 * n)
  have hpow : ((2 : Int) ^ (2 * d)) = ((4 ^ d : Nat) : Int) := by
    rw [four_pow_eq_two_pow_double]
    rfl
  have hspec := geomNum_le_shift m d
  rw [hmd] at hspec
  have hnatAbs : (((geomNum m : Int) * (2 : Int) ^ (2 * d)) - (geomNum n : Int)).natAbs =
      geomNum n - geomNum m * 4 ^ d := by
    rw [hpow, ← Int.natCast_mul]
    have hsub : ((geomNum m * 4 ^ d : Nat) : Int) - ((geomNum n : Nat) : Int) =
        -(((geomNum n - geomNum m * 4 ^ d : Nat) : Int)) := by
      have hadd : (geomNum m * 4 ^ d : Nat) + (geomNum n - geomNum m * 4 ^ d) = geomNum n := by
        rw [Nat.add_comm, Nat.sub_add_cancel hspec.1]
      have haddZ : ((geomNum m * 4 ^ d : Nat) : Int) +
          ((geomNum n - geomNum m * 4 ^ d : Nat) : Int) = ((geomNum n : Nat) : Int) := by
        rw [← Int.natCast_add, hadd]
      rw [← haddZ, Int.sub_eq_add_neg, Int.neg_add, ← Int.add_assoc, Int.add_right_neg, Int.zero_add]
    rw [hsub, Int.natAbs_neg, Int.natAbs_natCast]
  rw [hnatAbs]
  have hle4 : geomNum n - geomNum m * 4 ^ d ≤ 4 ^ d := by
    have h1 : geomNum n - geomNum m * 4 ^ d ≤ 3 * (geomNum n - geomNum m * 4 ^ d) + 1 := by
      calc
        geomNum n - geomNum m * 4 ^ d
            = 1 * (geomNum n - geomNum m * 4 ^ d) := (Nat.one_mul _).symm
        _ ≤ 3 * (geomNum n - geomNum m * 4 ^ d) := Nat.mul_le_mul_right _ (by decide)
        _ ≤ 3 * (geomNum n - geomNum m * 4 ^ d) + 1 := Nat.le_succ _
    rw [hspec.2] at h1
    exact h1
  calc
    (geomNum n - geomNum m * 4 ^ d) * 2 ^ k
        ≤ 4 ^ d * 2 ^ k := Nat.mul_le_mul_right _ hle4
    _ = 2 ^ (2 * d) * 2 ^ k := by rw [four_pow_eq_two_pow_double]
    _ = 2 ^ (2 * d + k) := (Nat.pow_add 2 (2 * d) k).symm
    _ ≤ 2 ^ (2 * n) := by
          apply Nat.pow_le_pow_right (by decide)
          have h1 : 2 * d + k ≤ 2 * d + 2 * m := by
            apply Nat.add_le_add_left
            calc
              k ≤ m := hkm
              _ ≤ m + m := Nat.le_add_right m m
              _ = 2 * m := (Nat.two_mul m).symm
          rw [Nat.add_comm (2 * d) (2 * m), h2n] at h1
          exact h1

private def diagCauchySeq : ModCauchySeq dyadicColimitMetric :=
  ⟨fun m => dyInj (2 * m) (geomNum m : Int), fun k m n hkm hkn => by
    cases Nat.le_total m n with
    | inl hmn => exact diag_close_le hkm hmn
    | inr hnm => exact dyadic_close_symm (diag_close_le hkn hnm)⟩

private lemma dyadicLevel_eventually_const (N : Nat) (s : ModCauchySeq (dyadicLevel N)) :
    ∀ m : Nat, N + 1 ≤ m → s.val m = s.val (N + 1) := by
  intro m hm
  let xm : Int := s.val m
  let xN : Int := s.val (N + 1)
  have hc := s.property (N + 1) m (N + 1) hm (Nat.le_refl _)
  change (xm - xN).natAbs * 2 ^ (N + 1) ≤ 2 ^ N at hc
  have hzero : (xm - xN).natAbs = 0 := by
    cases hval : (xm - xN).natAbs with
    | zero => rfl
    | succ r =>
      rw [hval] at hc
      have hge : 2 ^ (N + 1) ≤ (r + 1) * 2 ^ (N + 1) := by
        calc
          2 ^ (N + 1) = 1 * 2 ^ (N + 1) := (Nat.one_mul _).symm
          _ ≤ (r + 1) * 2 ^ (N + 1) := Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le r))
      have hlt : 2 ^ N < 2 ^ (N + 1) := by
        rw [Nat.pow_succ, Nat.mul_two]
        exact Nat.lt_add_of_pos_right (nat_pow_two_pos N)
      exact absurd (Nat.le_trans hge hc) (Nat.not_le_of_gt hlt)
  exact Int.sub_eq_zero.mp (Int.natAbs_eq_zero.mp hzero)

private lemma two_pow_mod_three_ne_zero (k : Nat) : 2 ^ k % 3 = 1 ∨ 2 ^ k % 3 = 2 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ m ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    cases ih with
    | inl h1 => rw [h1]; exact Or.inr rfl
    | inr h2 => rw [h2]; exact Or.inl rfl

private lemma two_pow_sub_three_mul_ne_zero (k : Nat) (c : Int) :
    (2 : Int) ^ k - 3 * c ≠ 0 := by
  intro h
  have heq : (2 : Int) ^ k = 3 * c := Int.sub_eq_zero.mp h
  have hmod : ((2 : Int) ^ k) % 3 = 0 := by
    rw [heq, Int.mul_emod_right]
  change (((2 ^ k : Nat) : Int) % ((3 : Nat) : Int)) = 0 at hmod
  rw [← Int.natCast_emod] at hmod
  have hnat : 2 ^ k % 3 = 0 := Int.ofNat.inj hmod
  cases two_pow_mod_three_ne_zero k with
  | inl h1 => rw [h1] at hnat; exact absurd hnat (by decide)
  | inr h2 => rw [h2] at hnat; exact absurd hnat (by decide)

private lemma int_abs_mul_sub_ge (q : Int) (hq : q ≠ 0) (A B : Nat) (hBA : B ≤ A) :
    A - B ≤ (q * (A : Int) - (B : Int)).natAbs := by
  cases q with
  | ofNat m =>
    cases m with
    | zero => exact absurd rfl hq
    | succ r =>
      have hge : B ≤ (r + 1) * A := by
        calc
          B ≤ A := hBA
          _ = 1 * A := (Nat.one_mul A).symm
          _ ≤ (r + 1) * A := Nat.mul_le_mul_right A (Nat.succ_le_succ (Nat.zero_le r))
      have hnat : (Int.ofNat (r + 1) * (A : Int) - (B : Int)).natAbs = (r + 1) * A - B := by
        change (((r + 1 : Nat) : Int) * (A : Int) - (B : Int)).natAbs = (r + 1) * A - B
        rw [← Int.natCast_mul]
        have hadd : ((B : Nat) : Int) + (((r + 1) * A - B : Nat) : Int) =
            (((r + 1) * A : Nat) : Int) := by
          rw [← Int.natCast_add, Nat.add_comm, Nat.sub_add_cancel hge]
        rw [← hadd, Int.add_comm ((B : Nat) : Int), Int.add_sub_cancel, Int.natAbs_natCast]
      rw [hnat]
      exact Nat.sub_le_sub_right (by
        calc
          A = 1 * A := (Nat.one_mul A).symm
          _ ≤ (r + 1) * A := Nat.mul_le_mul_right A (Nat.succ_le_succ (Nat.zero_le r))) B
  | negSucc r =>
    have hneg : Int.negSucc r * (A : Int) - (B : Int) =
        -((((r + 1) * A + B : Nat) : Int)) := by
      have hns : Int.negSucc r = -(((r + 1 : Nat) : Int)) := rfl
      rw [hns, Int.neg_mul, ← Int.natCast_mul, Int.sub_eq_add_neg, ← Int.neg_add, Int.natCast_add]
    rw [hneg, Int.natAbs_neg, Int.natAbs_natCast]
    calc
      A - B ≤ A := Nat.sub_le A B
      _ = 1 * A := (Nat.one_mul A).symm
      _ ≤ (r + 1) * A := Nat.mul_le_mul_right A (Nat.succ_le_succ (Nat.zero_le r))
      _ ≤ (r + 1) * A + B := Nat.le_add_right _ _

theorem dyadic_quotCauchy_not_surjective :
    ¬ Function.Surjective dyadicQuotCauchyComparison := by
  intro hSurj
  rcases hSurj (Quot.mk (@CauchyEquiv dyadicColimitMetric) diagCauchySeq) with ⟨pre, hpre⟩
  induction pre using Quot.ind with
  | _ p =>
    rcases p with ⟨N, q⟩
    induction q using Quot.ind with
    | _ s =>
      have hEquiv : CauchyEquiv
          ⟨fun m => dyInj N (s.val m),
            fun k m n hm hn => (dyadicColimInj N).map_close k _ _ (s.property k m n hm hn)⟩
          diagCauchySeq :=
        quotCauchy_dyadic_exact hpre
      rcases hEquiv (N + 2) with ⟨M, hM⟩
      let c : Int := s.val (N + 1)
      let n : Nat := M + N + 2
      have hMn : M ≤ n := by
        calc
          M ≤ M + N := Nat.le_add_right M N
          _ ≤ M + N + 2 := Nat.le_add_right _ 2
      have hNn : N + 1 ≤ n := by
        calc
          N + 1 ≤ M + (N + 1) := Nat.le_add_left (N + 1) M
          _ = M + N + 1 := (Nat.add_assoc M N 1).symm
          _ ≤ M + N + 2 := Nat.le_succ _
      have hconst : s.val n = c := dyadicLevel_eventually_const N s n hNn
      have hcl : dyadicColimitMetric.close (N + 2)
          (dyInj (2 * n) (geomNum n : Int)) (dyInj N c) := by
        have h1 := dyadic_close_symm (hM n hMn)
        change dyadicColimitMetric.close (N + 2)
          (dyInj (2 * n) (geomNum n : Int)) (dyInj N (s.val n)) at h1
        rw [hconst] at h1
        exact h1
      have hcross := dyadic_close_cross hcl
      -- Multiply hcross by 3:
      have h3 : (3 * ((geomNum n : Int) * (2 : Int) ^ N - c * (2 : Int) ^ (2 * n))).natAbs *
          2 ^ (N + 2) ≤ 3 * 2 ^ (2 * n + N) := by
        rw [Int.natAbs_mul]
        change 3 * ((geomNum n : Int) * (2 : Int) ^ N - c * (2 : Int) ^ (2 * n)).natAbs *
            2 ^ (N + 2) ≤ 3 * 2 ^ (2 * n + N)
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left 3 hcross
      -- Rewrite 3 * (geomNum n * 2^N - c * 2^(2n)) = (2^(N+2) - 3*c) * 2^(2n) - 2^N
      have hgeom : (3 : Int) * (geomNum n : Int) = (2 : Int) ^ (2 * n + 2) - 1 := by
        have hnat := geomNum_spec n
        have h4 : 4 ^ (n + 1) = 2 ^ (2 * n + 2) := by
          rw [four_pow_eq_two_pow_double, Nat.mul_add]
        rw [h4] at hnat
        have hZ : ((3 * geomNum n + 1 : Nat) : Int) = ((2 ^ (2 * n + 2) : Nat) : Int) :=
          congrArg (fun x : Nat => (x : Int)) hnat
        rw [Int.natCast_add, Int.natCast_mul] at hZ
        have hZ' : (3 : Int) * (geomNum n : Int) + 1 = (2 : Int) ^ (2 * n + 2) := hZ
        rw [← hZ', Int.add_sub_cancel]
      have hident : 3 * ((geomNum n : Int) * (2 : Int) ^ N - c * (2 : Int) ^ (2 * n)) =
          ((2 : Int) ^ (N + 2) - 3 * c) * (2 : Int) ^ (2 * n) - (2 : Int) ^ N := by
        rw [Int.mul_sub, ← Int.mul_assoc 3 (geomNum n : Int), hgeom, Int.sub_mul, Int.one_mul,
          Int.sub_mul, ← Int.mul_assoc 3 c]
        have hpow : (2 : Int) ^ (2 * n + 2) * (2 : Int) ^ N =
            (2 : Int) ^ (N + 2) * (2 : Int) ^ (2 * n) := by
          rw [← Int.pow_add, ← Int.pow_add]
          have hexp : 2 * n + 2 + N = N + 2 + 2 * n := by
            rw [Nat.add_assoc (2 * n) 2 N, Nat.add_comm 2 N, Nat.add_comm (2 * n) (N + 2)]
          rw [hexp]
        rw [hpow, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
          Int.add_assoc, Int.add_comm (-(2 : Int) ^ N), ← Int.add_assoc]
      rw [hident] at h3
      have hNle2n : N ≤ 2 * n := by
        calc
          N ≤ n := Nat.le_trans (Nat.le_succ N) hNn
          _ ≤ n + n := Nat.le_add_right n n
          _ = 2 * n := (Nat.two_mul n).symm
      have hpow_le : 2 ^ N ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by decide) hNle2n
      have hlb := int_abs_mul_sub_ge ((2 : Int) ^ (N + 2) - 3 * c)
        (two_pow_sub_three_mul_ne_zero (N + 2) c) (2 ^ (2 * n)) (2 ^ N) hpow_le
      have h3' : (2 ^ (2 * n) - 2 ^ N) * 2 ^ (N + 2) ≤ 3 * 2 ^ (2 * n + N) :=
        Nat.le_trans (Nat.mul_le_mul_right _ hlb) h3
      have h4_eq : (2 ^ (2 * n) - 2 ^ N) * 2 ^ (N + 2) + 2 ^ (2 * N + 2) =
          4 * 2 ^ (2 * n + N) := by
        have hpow1 : 2 ^ N * 2 ^ (N + 2) = 2 ^ (2 * N + 2) := by
          rw [← Nat.pow_add, ← Nat.add_assoc, ← Nat.two_mul]
        have hpow2 : 2 ^ (2 * n) * 2 ^ (N + 2) = 4 * 2 ^ (2 * n + N) := by
          rw [← Nat.pow_add, ← Nat.add_assoc, Nat.pow_succ, Nat.pow_succ,
            Nat.mul_assoc, Nat.mul_comm _ 4]
        calc
          (2 ^ (2 * n) - 2 ^ N) * 2 ^ (N + 2) + 2 ^ (2 * N + 2)
              = (2 ^ (2 * n) - 2 ^ N) * 2 ^ (N + 2) + 2 ^ N * 2 ^ (N + 2) := by rw [hpow1]
          _ = ((2 ^ (2 * n) - 2 ^ N) + 2 ^ N) * 2 ^ (N + 2) := (Nat.add_mul _ _ _).symm
          _ = 2 ^ (2 * n) * 2 ^ (N + 2) := by rw [Nat.sub_add_cancel hpow_le]
          _ = 4 * 2 ^ (2 * n + N) := hpow2
      have hlt_exp : 2 * N + 2 < 2 * n + N := by
        have h1 : N + 2 < 2 * n := by
          have h2 : N + 2 ≤ n := by
            calc
              N + 2 ≤ M + (N + 2) := Nat.le_add_left (N + 2) M
              _ = n := (Nat.add_assoc M N 2).symm
          have h3pos : 0 < n := Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) h2
          calc
            N + 2 ≤ n := h2
            _ < n + n := Nat.lt_add_of_pos_right h3pos
            _ = 2 * n := (Nat.two_mul n).symm
        have h2 : 2 * N + 2 = (N + 2) + N := by
          rw [Nat.two_mul, Nat.add_assoc, Nat.add_comm N (N + 2)]
        rw [h2]
        exact Nat.add_lt_add_right h1 N
      have hlt_pow : 2 ^ (2 * N + 2) < 2 ^ (2 * n + N) := by
        have hstep : 2 ^ (2 * N + 2) < 2 ^ (2 * N + 2 + 1) := by
          rw [Nat.pow_succ 2 (2 * N + 2), Nat.mul_two]
          exact Nat.lt_add_of_pos_right (nat_pow_two_pos (2 * N + 2))
        exact Nat.lt_of_lt_of_le hstep (Nat.pow_le_pow_right (by decide) hlt_exp)
      have hcontra : 4 * 2 ^ (2 * n + N) < 4 * 2 ^ (2 * n + N) := by
        calc
          4 * 2 ^ (2 * n + N)
              = (2 ^ (2 * n) - 2 ^ N) * 2 ^ (N + 2) + 2 ^ (2 * N + 2) := h4_eq.symm
          _ ≤ 3 * 2 ^ (2 * n + N) + 2 ^ (2 * N + 2) := Nat.add_le_add_right h3' _
          _ < 3 * 2 ^ (2 * n + N) + 2 ^ (2 * n + N) := Nat.add_lt_add_left hlt_pow _
          _ = 4 * 2 ^ (2 * n + N) := by
                have h31 : 3 * 2 ^ (2 * n + N) + 1 * 2 ^ (2 * n + N) = 4 * 2 ^ (2 * n + N) :=
                  (Nat.add_mul 3 1 _).symm
                rw [Nat.one_mul] at h31
                exact h31
      exact Nat.lt_irrefl _ hcontra

end Part4_DyadicNegativeWitness

end OMA.P_mo_455752

theorem OMA.solution : type_of% @OMA.S_mo_455752.main :=
  ⟨OMA.P_mo_455752.seqColimit_universal,
   OMA.P_mo_455752.adamek_initial_algebra,
   OMA.P_mo_455752.option_preserves_seqColimit,
   OMA.P_mo_455752.dyadic_quotCauchy_not_surjective⟩
