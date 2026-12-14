import OMAStatements.S_mo_334985
import Mathlib.Logic.Basic

namespace OMA.P_mo_334985

open OMA.S_mo_334985

-- ============================================================================
-- Section 1: Basic Commutative Ring & Module Lemmas
-- ============================================================================

private lemma right_distrib (A : CommNonUnitalRing) (x y z : A.Carrier) :
    A.mul (A.add x y) z = A.add (A.mul x z) (A.mul y z) := by
  rw [A.mul_comm, A.left_distrib, A.mul_comm z x, A.mul_comm z y]

private lemma add_zero (A : CommNonUnitalRing) (x : A.Carrier) :
    A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private lemma neg_add_cancel (A : CommNonUnitalRing) (x : A.Carrier) :
    A.add (A.neg x) x = A.zero := by
  rw [A.add_comm, A.add_neg_cancel]

private lemma add_left_cancel (A : CommNonUnitalRing) {x y z : A.Carrier}
    (h : A.add x y = A.add x z) : y = z := by
  have h1 := congrArg (A.add (A.neg x)) h
  rw [← A.add_assoc, ← A.add_assoc, neg_add_cancel, A.zero_add, A.zero_add] at h1
  exact h1

private lemma neg_eq_of_add_eq_zero (A : CommNonUnitalRing) {x y : A.Carrier}
    (h : A.add x y = A.zero) : A.neg x = y := by
  apply add_left_cancel A (x := x)
  rw [A.add_neg_cancel, h]

private lemma neg_zero (A : CommNonUnitalRing) : A.neg A.zero = A.zero :=
  neg_eq_of_add_eq_zero A (A.zero_add A.zero)

private lemma neg_neg (A : CommNonUnitalRing) (x : A.Carrier) : A.neg (A.neg x) = x :=
  neg_eq_of_add_eq_zero A (neg_add_cancel A x)

private lemma neg_add (A : CommNonUnitalRing) (x y : A.Carrier) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  apply neg_eq_of_add_eq_zero A
  calc A.add (A.add x y) (A.add (A.neg x) (A.neg y))
      = A.add (A.add x (A.neg x)) (A.add y (A.neg y)) := by
        rw [A.add_assoc, A.add_assoc]
        congr 1
        rw [← A.add_assoc y, A.add_comm y (A.neg x), A.add_assoc (A.neg x)]
    _ = A.zero := by rw [A.add_neg_cancel, A.add_neg_cancel, A.zero_add]

private lemma sub_eq_zero_iff (A : CommNonUnitalRing) (x y : A.Carrier) :
    A.add x (A.neg y) = A.zero ↔ x = y := by
  constructor
  · intro h
    have h1 := congrArg (fun t => A.add t y) h
    rw [A.add_assoc, neg_add_cancel, add_zero, A.zero_add] at h1
    exact h1
  · intro h
    subst h
    exact A.add_neg_cancel x

private lemma eq_add_of_sub_eq (A : CommNonUnitalRing) {a b c : A.Carrier}
    (h : A.add a (A.neg b) = c) : a = A.add b c := by
  rw [← h, A.add_comm b (A.add a (A.neg b)), A.add_assoc, neg_add_cancel, add_zero]

private lemma sub_eq_of_eq_add (A : CommNonUnitalRing) {a b c : A.Carrier}
    (h : a = A.add b c) : A.add a (A.neg b) = c := by
  rw [h, A.add_comm b c, A.add_assoc, A.add_neg_cancel, add_zero]

private lemma mul_zero (A : CommNonUnitalRing) (x : A.Carrier) :
    A.mul x A.zero = A.zero := by
  have h : A.add (A.mul x A.zero) A.zero = A.add (A.mul x A.zero) (A.mul x A.zero) := by
    rw [add_zero, ← A.left_distrib, A.zero_add]
  exact (add_left_cancel A h).symm

private lemma zero_mul (A : CommNonUnitalRing) (x : A.Carrier) :
    A.mul A.zero x = A.zero := by
  rw [A.mul_comm, mul_zero]

private lemma mul_neg (A : CommNonUnitalRing) (x y : A.Carrier) :
    A.mul x (A.neg y) = A.neg (A.mul x y) := by
  apply Eq.symm
  apply neg_eq_of_add_eq_zero A
  rw [← A.left_distrib, A.add_neg_cancel, mul_zero]

private lemma neg_mul (A : CommNonUnitalRing) (x y : A.Carrier) :
    A.mul (A.neg x) y = A.neg (A.mul x y) := by
  rw [A.mul_comm, mul_neg, A.mul_comm]

private lemma add_shuffle4 (A : CommNonUnitalRing) (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, A.add_assoc]
  congr 1
  rw [← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d]

private lemma hom_map_neg {A B : CommNonUnitalRing} (f : NonUnitalRingHom A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  apply Eq.symm
  apply neg_eq_of_add_eq_zero B
  rw [← f.map_add, A.add_neg_cancel, f.map_zero]

private lemma uhom_map_neg {A B : CommUnitalRing} (f : UnitalRingHom A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  apply Eq.symm
  apply neg_eq_of_add_eq_zero B.toCommNonUnitalRing
  rw [← f.map_add, A.add_neg_cancel, f.map_zero]

private lemma smul_zero {K : CommNonUnitalRing} {C : CommUnitalRing} (M : CModule K C) (c : C.Carrier) :
    M.smul c K.zero = K.zero := by
  have h : K.add (M.smul c K.zero) K.zero = K.add (M.smul c K.zero) (M.smul c K.zero) := by
    rw [add_zero, ← M.smul_add, K.zero_add]
  exact (add_left_cancel K h).symm

private lemma zero_smul {K : CommNonUnitalRing} {C : CommUnitalRing} (M : CModule K C) (x : K.Carrier) :
    M.smul C.zero x = K.zero := by
  have h : K.add (M.smul C.zero x) K.zero = K.add (M.smul C.zero x) (M.smul C.zero x) := by
    rw [add_zero, ← M.add_smul, C.zero_add]
  exact (add_left_cancel K h).symm

private lemma smul_neg {K : CommNonUnitalRing} {C : CommUnitalRing} (M : CModule K C)
    (c : C.Carrier) (x : K.Carrier) :
    M.smul c (K.neg x) = K.neg (M.smul c x) := by
  apply Eq.symm
  apply neg_eq_of_add_eq_zero K
  rw [← M.smul_add, K.add_neg_cancel, smul_zero]

-- ============================================================================
-- Section 2: Part 1a — From Extension & Section to CModule & HarrisonCocycle
-- ============================================================================

private lemma ext_ker_diff {K : CommNonUnitalRing} {C : CommUnitalRing} (E : RingExtension K C)
    {r1 r2 : E.R.Carrier} (h : E.ψ.toFun r1 = E.ψ.toFun r2) :
    ∃ k : K.Carrier, E.φ.toFun k = E.R.add r1 (E.R.neg r2) := by
  apply E.ker_sub_im
  rw [E.ψ.map_add, uhom_map_neg, h, C.add_neg_cancel]

private lemma ext_mul_ker_eq {K : CommNonUnitalRing} {C : CommUnitalRing}
    (hsq : ∀ x y : K.Carrier, K.mul x y = K.zero)
    (E : RingExtension K C) {r1 r2 : E.R.Carrier} (h : E.ψ.toFun r1 = E.ψ.toFun r2)
    (k : K.Carrier) : E.R.mul r1 (E.φ.toFun k) = E.R.mul r2 (E.φ.toFun k) := by
  rcases ext_ker_diff E h with ⟨k0, hk0⟩
  apply (sub_eq_zero_iff E.R.toCommNonUnitalRing _ _).mp
  rw [← neg_mul E.R.toCommNonUnitalRing, ← right_distrib E.R.toCommNonUnitalRing, ← hk0,
      ← E.φ.map_mul, hsq k0 k, E.φ.map_zero]

private lemma inducesCModule_sq_zero {K : CommNonUnitalRing} {C : CommUnitalRing}
    {M : CModule K C} {E : RingExtension K C} (hM : InducesCModule M E)
    (x y : K.Carrier) : K.mul x y = K.zero := by
  apply E.φ_inj
  rw [E.φ.map_mul, ← hM (E.φ.toFun x) y, E.comp_zero, zero_smul, E.φ.map_zero]

private lemma part1a_proof :
    ∀ {K : CommNonUnitalRing} {C : CommUnitalRing},
       (∀ x y : K.Carrier, K.mul x y = K.zero) →
       ∀ (E : RingExtension K C),
       ∃ M : CModule K C, InducesCModule M E ∧
         (ExtensionSection E → ∃ c : HarrisonCocycle K C M,
            IsCocycleExtension M c E ∧
            (ExtensionSection E → ∃ c' : HarrisonCocycle K C M,
              IsCocycleExtension M c' E ∧ Cohomologous M c c')) := by
  intro K C hsq E
  have hsmul_ex : ∀ (c : C.Carrier) (k : K.Carrier),
      ∃ k' : K.Carrier, E.φ.toFun k' = E.R.mul (Classical.choose (E.ψ_surj c)) (E.φ.toFun k) := by
    intro c k
    apply E.ker_sub_im
    rw [E.ψ.map_mul, E.comp_zero, mul_zero C.toCommNonUnitalRing]
  let smulFun : C.Carrier → K.Carrier → K.Carrier := fun c k =>
    Classical.choose (hsmul_ex c k)
  have hsmul_spec : ∀ (c : C.Carrier) (k : K.Carrier),
      E.φ.toFun (smulFun c k) = E.R.mul (Classical.choose (E.ψ_surj c)) (E.φ.toFun k) :=
    fun c k => Classical.choose_spec (hsmul_ex c k)
  have hinduces_raw : ∀ (r : E.R.Carrier) (k : K.Carrier),
      E.φ.toFun (smulFun (E.ψ.toFun r) k) = E.R.mul r (E.φ.toFun k) := by
    intro r k
    rw [hsmul_spec]
    apply ext_mul_ker_eq hsq E
    exact Classical.choose_spec (E.ψ_surj (E.ψ.toFun r))
  let M : CModule K C := {
    smul := smulFun
    smul_add := fun c x y => by
      apply E.φ_inj
      rw [E.φ.map_add, hsmul_spec, hsmul_spec, hsmul_spec, E.φ.map_add, E.R.left_distrib]
    add_smul := fun c1 c2 x => by
      apply E.φ_inj
      have hr1 := Classical.choose_spec (E.ψ_surj c1)
      have hr2 := Classical.choose_spec (E.ψ_surj c2)
      have h12 : E.ψ.toFun (E.R.add (Classical.choose (E.ψ_surj c1))
          (Classical.choose (E.ψ_surj c2))) = C.add c1 c2 := by
        rw [E.ψ.map_add, hr1, hr2]
      rw [← h12, hinduces_raw, right_distrib E.R.toCommNonUnitalRing,
          ← hsmul_spec c1 x, ← hsmul_spec c2 x, ← E.φ.map_add]
    mul_smul := fun c1 c2 x => by
      apply E.φ_inj
      have hr1 := Classical.choose_spec (E.ψ_surj c1)
      have hr2 := Classical.choose_spec (E.ψ_surj c2)
      have h12 : E.ψ.toFun (E.R.mul (Classical.choose (E.ψ_surj c1))
          (Classical.choose (E.ψ_surj c2))) = C.mul c1 c2 := by
        rw [E.ψ.map_mul, hr1, hr2]
      rw [← h12, hinduces_raw, E.R.mul_assoc, ← hsmul_spec c2 x, ← hsmul_spec c1 (smulFun c2 x)]
    one_smul := fun x => by
      apply E.φ_inj
      have h1 : E.ψ.toFun E.R.one = C.one := E.ψ.map_one
      rw [← h1, hinduces_raw, E.R.one_mul]
  }
  have hM : InducesCModule M E := hinduces_raw
  refine ⟨M, hM, ?_⟩
  let buildCocycle : ∀ (s : ExtensionSection E),
      { c : HarrisonCocycle K C M //
        (∀ x y, E.R.add (s.sec (C.add x y)) (E.R.neg (E.R.add (s.sec x) (s.sec y))) =
          E.φ.toFun (c.α x y)) ∧
        (∀ x y, E.R.add (s.sec (C.mul x y)) (E.R.neg (E.R.mul (s.sec x) (s.sec y))) =
          E.φ.toFun (c.β x y)) } := fun s =>
    let α_ex : ∀ x y : C.Carrier, ∃ k : K.Carrier,
        E.φ.toFun k = E.R.add (s.sec (C.add x y)) (E.R.neg (E.R.add (s.sec x) (s.sec y))) := by
      intro x y
      apply E.ker_sub_im
      rw [E.ψ.map_add, uhom_map_neg, E.ψ.map_add, s.sec_spec, s.sec_spec, s.sec_spec,
          C.add_neg_cancel]
    let β_ex : ∀ x y : C.Carrier, ∃ k : K.Carrier,
        E.φ.toFun k = E.R.add (s.sec (C.mul x y)) (E.R.neg (E.R.mul (s.sec x) (s.sec y))) := by
      intro x y
      apply E.ker_sub_im
      rw [E.ψ.map_add, uhom_map_neg, E.ψ.map_mul, s.sec_spec, s.sec_spec, s.sec_spec,
          C.add_neg_cancel]
    let α : C.Carrier → C.Carrier → K.Carrier := fun x y => Classical.choose (α_ex x y)
    let β : C.Carrier → C.Carrier → K.Carrier := fun x y => Classical.choose (β_ex x y)
    have hα : ∀ x y, E.φ.toFun (α x y) =
        E.R.add (s.sec (C.add x y)) (E.R.neg (E.R.add (s.sec x) (s.sec y))) :=
      fun x y => Classical.choose_spec (α_ex x y)
    have hβ : ∀ x y, E.φ.toFun (β x y) =
        E.R.add (s.sec (C.mul x y)) (E.R.neg (E.R.mul (s.sec x) (s.sec y))) :=
      fun x y => Classical.choose_spec (β_ex x y)
    ⟨{
      α := α
      β := β
      α_comm := fun x y => by
        apply E.φ_inj
        rw [hα, hα, C.add_comm x y, E.R.add_comm (s.sec x) (s.sec y)]
      α_zero := fun x => by
        apply E.φ_inj
        rw [hα, E.φ.map_zero, C.zero_add, s.sec_zero, E.R.zero_add, E.R.add_neg_cancel]
      α_assoc := fun x y z => by
        apply E.φ_inj
        rw [E.φ.map_add, E.φ.map_add, hα, hα, hα, hα]
        have lhs_eq : E.R.add (E.R.add (s.sec (C.add x y)) (E.R.neg (E.R.add (s.sec x) (s.sec y))))
            (E.R.add (s.sec (C.add (C.add x y) z)) (E.R.neg (E.R.add (s.sec (C.add x y)) (s.sec z)))) =
            E.R.add (s.sec (C.add (C.add x y) z))
              (E.R.neg (E.R.add (E.R.add (s.sec x) (s.sec y)) (s.sec z))) := by
          rw [add_shuffle4 E.R.toCommNonUnitalRing, neg_add E.R.toCommNonUnitalRing (s.sec (C.add x y)),
              neg_add E.R.toCommNonUnitalRing (E.R.add (s.sec x) (s.sec y)) (s.sec z)]
          rw [E.R.add_comm (s.sec (C.add x y)) (s.sec (C.add (C.add x y) z)),
              E.R.add_assoc (s.sec (C.add (C.add x y) z)) (s.sec (C.add x y)) _]
          congr 1
          rw [E.R.add_comm (E.R.neg (E.R.add (s.sec x) (s.sec y))) _,
              ← E.R.add_assoc (s.sec (C.add x y)) (E.R.add (E.R.neg (s.sec (C.add x y))) (E.R.neg (s.sec z))) _,
              ← E.R.add_assoc (s.sec (C.add x y)) (E.R.neg (s.sec (C.add x y))) (E.R.neg (s.sec z)),
              E.R.add_neg_cancel, E.R.zero_add, E.R.add_comm]
        have rhs_eq : E.R.add (E.R.add (s.sec (C.add y z)) (E.R.neg (E.R.add (s.sec y) (s.sec z))))
            (E.R.add (s.sec (C.add x (C.add y z))) (E.R.neg (E.R.add (s.sec x) (s.sec (C.add y z))))) =
            E.R.add (s.sec (C.add x (C.add y z)))
              (E.R.neg (E.R.add (s.sec x) (E.R.add (s.sec y) (s.sec z)))) := by
          rw [add_shuffle4 E.R.toCommNonUnitalRing, neg_add E.R.toCommNonUnitalRing (s.sec x) (s.sec (C.add y z)),
              neg_add E.R.toCommNonUnitalRing (s.sec x) (E.R.add (s.sec y) (s.sec z)),
              E.R.add_comm (s.sec (C.add y z)) (s.sec (C.add x (C.add y z))),
              E.R.add_comm (E.R.neg (s.sec x)) (E.R.neg (s.sec (C.add y z))),
              E.R.add_assoc (s.sec (C.add x (C.add y z))) (s.sec (C.add y z)) _]
          congr 1
          rw [E.R.add_comm (E.R.neg (E.R.add (s.sec y) (s.sec z))) _,
              E.R.add_assoc (E.R.neg (s.sec (C.add y z))) (E.R.neg (s.sec x)) _,
              ← E.R.add_assoc (s.sec (C.add y z)) (E.R.neg (s.sec (C.add y z))) _,
              E.R.add_neg_cancel, E.R.zero_add]
        rw [lhs_eq, rhs_eq, C.add_assoc, E.R.add_assoc]
      β_comm := fun x y => by
        apply E.φ_inj
        rw [hβ, hβ, C.mul_comm x y, E.R.mul_comm (s.sec x) (s.sec y)]
      β_one := fun x => by
        apply E.φ_inj
        rw [hβ, E.φ.map_zero, C.one_mul, s.sec_one, E.R.one_mul, E.R.add_neg_cancel]
      β_zero := fun x => by
        apply E.φ_inj
        rw [hβ, E.φ.map_zero, zero_mul C.toCommNonUnitalRing, s.sec_zero,
            zero_mul E.R.toCommNonUnitalRing, E.R.add_neg_cancel]
      β_assoc := fun x y z => by
        apply E.φ_inj
        have hm_x : ∀ k, E.φ.toFun (M.smul x k) = E.R.mul (s.sec x) (E.φ.toFun k) :=
          fun k => by rw [← hM (s.sec x) k, s.sec_spec x]
        have hm_z : ∀ k, E.φ.toFun (M.smul z k) = E.R.mul (s.sec z) (E.φ.toFun k) :=
          fun k => by rw [← hM (s.sec z) k, s.sec_spec z]
        rw [E.φ.map_add, E.φ.map_add, hm_x, hm_z, hβ, hβ, hβ, hβ]
        rw [E.R.left_distrib, mul_neg E.R.toCommNonUnitalRing,
            E.R.left_distrib, mul_neg E.R.toCommNonUnitalRing]
        have lhs_eq : E.R.add
            (E.R.add (E.R.mul (s.sec x) (s.sec (C.mul y z)))
              (E.R.neg (E.R.mul (s.sec x) (E.R.mul (s.sec y) (s.sec z)))))
            (E.R.add (s.sec (C.mul x (C.mul y z)))
              (E.R.neg (E.R.mul (s.sec x) (s.sec (C.mul y z))))) =
            E.R.add (s.sec (C.mul x (C.mul y z)))
              (E.R.neg (E.R.mul (s.sec x) (E.R.mul (s.sec y) (s.sec z)))) := by
          rw [add_shuffle4 E.R.toCommNonUnitalRing,
              E.R.add_comm (E.R.mul (s.sec x) (s.sec (C.mul y z))) (s.sec (C.mul x (C.mul y z))),
              E.R.add_comm (E.R.neg (E.R.mul (s.sec x) (E.R.mul (s.sec y) (s.sec z)))) _,
              E.R.add_assoc (s.sec (C.mul x (C.mul y z))) _ _,
              ← E.R.add_assoc (E.R.mul (s.sec x) (s.sec (C.mul y z)))
                (E.R.neg (E.R.mul (s.sec x) (s.sec (C.mul y z)))) _,
              E.R.add_neg_cancel, E.R.zero_add]
        have rhs_eq : E.R.add
            (E.R.add (E.R.mul (s.sec z) (s.sec (C.mul x y)))
              (E.R.neg (E.R.mul (s.sec z) (E.R.mul (s.sec x) (s.sec y)))))
            (E.R.add (s.sec (C.mul (C.mul x y) z))
              (E.R.neg (E.R.mul (s.sec (C.mul x y)) (s.sec z)))) =
            E.R.add (s.sec (C.mul (C.mul x y) z))
              (E.R.neg (E.R.mul (E.R.mul (s.sec x) (s.sec y)) (s.sec z))) := by
          rw [E.R.mul_comm (s.sec z) (s.sec (C.mul x y)),
              E.R.mul_comm (s.sec z) (E.R.mul (s.sec x) (s.sec y)),
              add_shuffle4 E.R.toCommNonUnitalRing,
              E.R.add_comm (E.R.mul (s.sec (C.mul x y)) (s.sec z)) (s.sec (C.mul (C.mul x y) z)),
              E.R.add_comm (E.R.neg (E.R.mul (E.R.mul (s.sec x) (s.sec y)) (s.sec z))) _,
              E.R.add_assoc (s.sec (C.mul (C.mul x y) z)) _ _,
              ← E.R.add_assoc (E.R.mul (s.sec (C.mul x y)) (s.sec z))
                (E.R.neg (E.R.mul (s.sec (C.mul x y)) (s.sec z))) _,
              E.R.add_neg_cancel, E.R.zero_add]
        rw [lhs_eq, rhs_eq, C.mul_assoc, E.R.mul_assoc]
      distrib_compat := fun x y z => by
        apply E.φ_inj
        have hm_x : ∀ k, E.φ.toFun (M.smul x k) = E.R.mul (s.sec x) (E.φ.toFun k) :=
          fun k => by rw [← hM (s.sec x) k, s.sec_spec x]
        rw [E.φ.map_add, E.φ.map_add, E.φ.map_add, hm_x, hα, hβ, hα, hβ, hβ]
        rw [E.R.left_distrib, mul_neg E.R.toCommNonUnitalRing, E.R.left_distrib]
        have lhs_eq : E.R.add
            (E.R.add (E.R.mul (s.sec x) (s.sec (C.add y z)))
              (E.R.neg (E.R.add (E.R.mul (s.sec x) (s.sec y)) (E.R.mul (s.sec x) (s.sec z)))))
            (E.R.add (s.sec (C.mul x (C.add y z)))
              (E.R.neg (E.R.mul (s.sec x) (s.sec (C.add y z))))) =
            E.R.add (s.sec (C.mul x (C.add y z)))
              (E.R.neg (E.R.add (E.R.mul (s.sec x) (s.sec y)) (E.R.mul (s.sec x) (s.sec z)))) := by
          rw [add_shuffle4 E.R.toCommNonUnitalRing,
              E.R.add_comm (E.R.mul (s.sec x) (s.sec (C.add y z))) (s.sec (C.mul x (C.add y z))),
              E.R.add_comm (E.R.neg (E.R.add (E.R.mul (s.sec x) (s.sec y))
                (E.R.mul (s.sec x) (s.sec z)))) _,
              E.R.add_assoc (s.sec (C.mul x (C.add y z))) _ _,
              ← E.R.add_assoc (E.R.mul (s.sec x) (s.sec (C.add y z)))
                (E.R.neg (E.R.mul (s.sec x) (s.sec (C.add y z)))) _,
              E.R.add_neg_cancel, E.R.zero_add]
        have rhs_eq : E.R.add
            (E.R.add (s.sec (C.add (C.mul x y) (C.mul x z)))
              (E.R.neg (E.R.add (s.sec (C.mul x y)) (s.sec (C.mul x z)))))
            (E.R.add
              (E.R.add (s.sec (C.mul x y)) (E.R.neg (E.R.mul (s.sec x) (s.sec y))))
              (E.R.add (s.sec (C.mul x z)) (E.R.neg (E.R.mul (s.sec x) (s.sec z))))) =
            E.R.add (s.sec (C.add (C.mul x y) (C.mul x z)))
              (E.R.neg (E.R.add (E.R.mul (s.sec x) (s.sec y)) (E.R.mul (s.sec x) (s.sec z)))) := by
          rw [add_shuffle4 E.R.toCommNonUnitalRing (s.sec (C.mul x y)) _ (s.sec (C.mul x z)) _,
              add_shuffle4 E.R.toCommNonUnitalRing (s.sec (C.add (C.mul x y) (C.mul x z))) _
                (E.R.add (s.sec (C.mul x y)) (s.sec (C.mul x z))) _,
              ← E.R.add_assoc (E.R.add (s.sec (C.add (C.mul x y) (C.mul x z)))
                (E.R.add (s.sec (C.mul x y)) (s.sec (C.mul x z))))
                (E.R.neg (E.R.add (s.sec (C.mul x y)) (s.sec (C.mul x z)))) _,
              E.R.add_assoc (s.sec (C.add (C.mul x y) (C.mul x z)))
                (E.R.add (s.sec (C.mul x y)) (s.sec (C.mul x z)))
                (E.R.neg (E.R.add (s.sec (C.mul x y)) (s.sec (C.mul x z)))),
              E.R.add_neg_cancel, add_zero E.R.toCommNonUnitalRing,
              ← neg_add E.R.toCommNonUnitalRing]
        rw [lhs_eq, rhs_eq, C.left_distrib]
    }, fun x y => (hα x y).symm, fun x y => (hβ x y).symm⟩
  intro s
  rcases buildCocycle s with ⟨c, hcα, hcβ⟩
  refine ⟨c, ⟨hM, s, hcα, hcβ⟩, ?_⟩
  intro s'
  rcases buildCocycle s' with ⟨c', hc'α, hc'β⟩
  refine ⟨c', ⟨hM, s', hc'α, hc'β⟩, ?_⟩
  have hh_ex : ∀ x : C.Carrier, ∃ k : K.Carrier,
      E.φ.toFun k = E.R.add (s.sec x) (E.R.neg (s'.sec x)) := by
    intro x
    apply E.ker_sub_im
    rw [E.ψ.map_add, uhom_map_neg, s.sec_spec, s'.sec_spec, C.add_neg_cancel]
  let h : C.Carrier → K.Carrier := fun x => Classical.choose (hh_ex x)
  have hh : ∀ x, E.φ.toFun (h x) = E.R.add (s.sec x) (E.R.neg (s'.sec x)) :=
    fun x => Classical.choose_spec (hh_ex x)
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · apply E.φ_inj
    rw [hh, s.sec_zero, s'.sec_zero, neg_zero E.R.toCommNonUnitalRing, E.R.zero_add, E.φ.map_zero]
  · apply E.φ_inj
    rw [hh, s.sec_one, s'.sec_one, E.R.add_neg_cancel, E.φ.map_zero]
  · intro x y
    apply E.φ_inj
    rw [E.φ.map_add, hom_map_neg, ← hcα x y, ← hc'α x y,
        E.φ.map_add, hom_map_neg, E.φ.map_add, hh, hh, hh]
    rw [neg_add E.R.toCommNonUnitalRing (s'.sec (C.add x y)),
        neg_add E.R.toCommNonUnitalRing (E.R.add (s.sec x) (E.R.neg (s'.sec x))),
        neg_add E.R.toCommNonUnitalRing (s.sec x) (E.R.neg (s'.sec x)),
        neg_add E.R.toCommNonUnitalRing (s.sec y) (E.R.neg (s'.sec y)),
        neg_add E.R.toCommNonUnitalRing (s.sec x) (s.sec y),
        neg_neg E.R.toCommNonUnitalRing, neg_neg E.R.toCommNonUnitalRing,
        neg_neg E.R.toCommNonUnitalRing]
    rw [add_shuffle4 E.R.toCommNonUnitalRing,
        add_shuffle4 E.R.toCommNonUnitalRing (E.R.neg (s.sec x)) (E.R.neg (s.sec y))
          (s'.sec x) (s'.sec y)]
  · intro x y
    apply E.φ_inj
    have hs_eq : ∀ z, s.sec z = E.R.add (s'.sec z) (E.φ.toFun (h z)) := by
      intro z
      rw [hh z, E.R.add_comm (s.sec z), ← E.R.add_assoc, E.R.add_neg_cancel, E.R.zero_add]
    have hmul_s : E.R.mul (s.sec x) (s.sec y) =
        E.R.add (E.R.mul (s'.sec x) (s'.sec y))
          (E.φ.toFun (K.add (M.smul x (h y)) (M.smul y (h x)))) := by
      calc E.R.mul (s.sec x) (s.sec y)
          = E.R.mul (E.R.add (s'.sec x) (E.φ.toFun (h x)))
              (E.R.add (s'.sec y) (E.φ.toFun (h y))) := by rw [← hs_eq x, ← hs_eq y]
        _ = E.R.add
              (E.R.add (E.R.mul (s'.sec x) (s'.sec y)) (E.R.mul (s'.sec x) (E.φ.toFun (h y))))
              (E.R.add (E.R.mul (s'.sec y) (E.φ.toFun (h x)))
                (E.R.mul (E.φ.toFun (h x)) (E.φ.toFun (h y)))) := by
            rw [E.R.left_distrib, right_distrib E.R.toCommNonUnitalRing,
                right_distrib E.R.toCommNonUnitalRing,
                E.R.mul_comm (E.φ.toFun (h x)) (s'.sec y),
                add_shuffle4 E.R.toCommNonUnitalRing]
        _ = E.R.add (E.R.mul (s'.sec x) (s'.sec y))
              (E.φ.toFun (K.add (M.smul x (h y)) (M.smul y (h x)))) := by
            have hm1 : E.R.mul (s'.sec x) (E.φ.toFun (h y)) = E.φ.toFun (M.smul x (h y)) := by
              rw [← hM (s'.sec x) (h y), s'.sec_spec x]
            have hm2 : E.R.mul (s'.sec y) (E.φ.toFun (h x)) = E.φ.toFun (M.smul y (h x)) := by
              rw [← hM (s'.sec y) (h x), s'.sec_spec y]
            rw [← E.φ.map_mul, hsq (h x) (h y), E.φ.map_zero,
                add_zero E.R.toCommNonUnitalRing, hm1, hm2, E.R.add_assoc, ← E.φ.map_add]
    rw [E.φ.map_add, hom_map_neg, ← hcβ x y, ← hc'β x y,
        E.φ.map_add, hom_map_neg, hmul_s, hh (C.mul x y)]
    rw [neg_add E.R.toCommNonUnitalRing (E.R.mul (s'.sec x) (s'.sec y)),
        neg_add E.R.toCommNonUnitalRing (s'.sec (C.mul x y)),
        neg_neg E.R.toCommNonUnitalRing,
        add_shuffle4 E.R.toCommNonUnitalRing]
    congr 1
    rw [E.R.add_comm (E.R.neg (E.R.mul (s'.sec x) (s'.sec y))),
        E.R.add_assoc, neg_add_cancel E.R.toCommNonUnitalRing, add_zero E.R.toCommNonUnitalRing]

-- ============================================================================
-- Section 3: Part 1b — Cocycle Extensions, Iso ↔ Cohomologous, Split ↔ Coboundary
-- ============================================================================

private def extOfCocycle {K : CommNonUnitalRing} {C : CommUnitalRing}
    (hsq : ∀ x y : K.Carrier, K.mul x y = K.zero)
    (M : CModule K C) (c : HarrisonCocycle K C M) : RingExtension K C where
  R := {
    Carrier := C.Carrier × K.Carrier
    zero := (C.zero, K.zero)
    one := (C.one, K.zero)
    add := fun p q => (C.add p.1 q.1, K.add (K.add p.2 q.2) (K.neg (c.α p.1 q.1)))
    neg := fun p => (C.neg p.1, K.add (K.neg p.2) (c.α p.1 (C.neg p.1)))
    mul := fun p q =>
      (C.mul p.1 q.1, K.add (K.add (M.smul p.1 q.2) (M.smul q.1 p.2)) (K.neg (c.β p.1 q.1)))
    add_assoc := fun p q r => by
      rcases p with ⟨x, a⟩; rcases q with ⟨y, b⟩; rcases r with ⟨z, d⟩
      apply Prod.ext
      · exact C.add_assoc x y z
      · simp only
        have hα := congrArg K.neg (c.α_assoc x y z)
        rw [neg_add K, neg_add K] at hα
        calc K.add (K.add (K.add (K.add a b) (K.neg (c.α x y))) d) (K.neg (c.α (C.add x y) z))
            = K.add (K.add (K.add a b) d) (K.add (K.neg (c.α x y)) (K.neg (c.α (C.add x y) z))) := by
              rw [K.add_assoc (K.add a b) (K.neg (c.α x y)) d,
                  K.add_comm (K.neg (c.α x y)) d,
                  ← K.add_assoc (K.add a b) d (K.neg (c.α x y)),
                  K.add_assoc]
          _ = K.add (K.add a (K.add b d)) (K.add (K.neg (c.α y z)) (K.neg (c.α x (C.add y z)))) := by
              rw [K.add_assoc a b d, hα]
          _ = K.add (K.add a (K.add (K.add b d) (K.neg (c.α y z)))) (K.neg (c.α x (C.add y z))) := by
              rw [← K.add_assoc (K.add a (K.add b d)) (K.neg (c.α y z)) (K.neg (c.α x (C.add y z))),
                  K.add_assoc a (K.add b d) (K.neg (c.α y z))]
    add_comm := fun p q => by
      rcases p with ⟨x, a⟩; rcases q with ⟨y, b⟩
      apply Prod.ext
      · exact C.add_comm x y
      · simp only [K.add_comm a b, c.α_comm x y]
    zero_add := fun p => by
      rcases p with ⟨x, a⟩
      apply Prod.ext
      · exact C.zero_add x
      · simp only [K.zero_add, c.α_zero, neg_zero, add_zero]
    add_neg_cancel := fun p => by
      rcases p with ⟨x, a⟩
      apply Prod.ext
      · exact C.add_neg_cancel x
      · simp only
        rw [← K.add_assoc a (K.neg a) (c.α x (C.neg x)), K.add_neg_cancel,
            K.zero_add, K.add_neg_cancel]
    mul_assoc := fun p q r => by
      rcases p with ⟨x, a⟩; rcases q with ⟨y, b⟩; rcases r with ⟨z, d⟩
      apply Prod.ext
      · exact C.mul_assoc x y z
      · simp only
        rw [M.smul_add, M.smul_add, M.smul_add, smul_neg, smul_neg]
        have hba := congrArg K.neg (c.β_assoc x y z)
        rw [neg_add K, neg_add K] at hba
        calc K.add (K.add (M.smul (C.mul x y) d)
                (K.add (K.add (M.smul z (M.smul x b)) (M.smul z (M.smul y a)))
                  (K.neg (M.smul z (c.β x y))))) (K.neg (c.β (C.mul x y) z))
            = K.add (K.add (M.smul (C.mul x y) d)
                (K.add (M.smul (C.mul x z) b) (M.smul (C.mul y z) a)))
                (K.add (K.neg (M.smul z (c.β x y))) (K.neg (c.β (C.mul x y) z))) := by
              rw [← M.mul_smul z x b, ← M.mul_smul z y a, C.mul_comm z x, C.mul_comm z y,
                  ← K.add_assoc (M.smul (C.mul x y) d)
                    (K.add (M.smul (C.mul x z) b) (M.smul (C.mul y z) a))
                    (K.neg (M.smul z (c.β x y))),
                  K.add_assoc (K.add (M.smul (C.mul x y) d)
                    (K.add (M.smul (C.mul x z) b) (M.smul (C.mul y z) a)))
                    (K.neg (M.smul z (c.β x y))) (K.neg (c.β (C.mul x y) z))]
          _ = K.add (K.add (M.smul (C.mul x y) d)
                (K.add (M.smul (C.mul x z) b) (M.smul (C.mul y z) a)))
                (K.add (K.neg (M.smul x (c.β y z))) (K.neg (c.β x (C.mul y z)))) := by
              rw [hba]
          _ = K.add (K.add (K.add (M.smul x (M.smul y d)) (M.smul x (M.smul z b)))
                (K.add (K.neg (M.smul x (c.β y z))) (M.smul (C.mul y z) a))) (K.neg (c.β x (C.mul y z))) := by
              rw [M.mul_smul x y d, M.mul_smul x z b,
                  ← K.add_assoc (M.smul x (M.smul y d)) (M.smul x (M.smul z b)) (M.smul (C.mul y z) a),
                  ← K.add_assoc (K.add (K.add (M.smul x (M.smul y d)) (M.smul x (M.smul z b))) (M.smul (C.mul y z) a))
                    (K.neg (M.smul x (c.β y z))) (K.neg (c.β x (C.mul y z))),
                  K.add_assoc (K.add (M.smul x (M.smul y d)) (M.smul x (M.smul z b)))
                    (M.smul (C.mul y z) a) (K.neg (M.smul x (c.β y z))),
                  K.add_comm (M.smul (C.mul y z) a) (K.neg (M.smul x (c.β y z)))]
        rw [← K.add_assoc (K.add (M.smul x (M.smul y d)) (M.smul x (M.smul z b)))
              (K.neg (M.smul x (c.β y z))) (M.smul (C.mul y z) a),
            ← M.smul_add]
    mul_comm := fun p q => by
      rcases p with ⟨x, a⟩; rcases q with ⟨y, b⟩
      apply Prod.ext
      · exact C.mul_comm x y
      · simp only [K.add_comm (M.smul x b) (M.smul y a), c.β_comm x y]
    one_mul := fun p => by
      rcases p with ⟨x, a⟩
      apply Prod.ext
      · exact C.one_mul x
      · simp only [M.one_smul, smul_zero, c.β_one, neg_zero, add_zero]
    left_distrib := fun p q r => by
      rcases p with ⟨x, a⟩; rcases q with ⟨y, b⟩; rcases r with ⟨z, d⟩
      apply Prod.ext
      · exact C.left_distrib x y z
      · simp only
        rw [M.smul_add, M.smul_add, M.add_smul, smul_neg]
        have hdc := congrArg K.neg (c.distrib_compat x y z)
        rw [neg_add K, neg_add K, neg_add K] at hdc
        calc K.add (K.add (K.add (K.add (M.smul x b) (M.smul x d))
                (K.neg (M.smul x (c.α y z)))) (K.add (M.smul y a) (M.smul z a)))
                (K.neg (c.β x (C.add y z)))
            = K.add (K.add (K.add (M.smul x b) (M.smul x d)) (K.add (M.smul y a) (M.smul z a)))
                (K.add (K.neg (M.smul x (c.α y z))) (K.neg (c.β x (C.add y z)))) := by
              rw [K.add_assoc (K.add (M.smul x b) (M.smul x d)) (K.neg (M.smul x (c.α y z))),
                  K.add_comm (K.neg (M.smul x (c.α y z))) (K.add (M.smul y a) (M.smul z a)),
                  ← K.add_assoc (K.add (M.smul x b) (M.smul x d)) _ (K.neg (M.smul x (c.α y z))),
                  K.add_assoc]
          _ = K.add (K.add (K.add (M.smul x b) (M.smul x d)) (K.add (M.smul y a) (M.smul z a)))
                (K.add (K.neg (c.α (C.mul x y) (C.mul x z)))
                  (K.add (K.neg (c.β x y)) (K.neg (c.β x z)))) := by
              rw [hdc]
          _ = K.add (K.add (K.add (K.add (M.smul x b) (M.smul y a)) (K.neg (c.β x y)))
                (K.add (K.add (M.smul x d) (M.smul z a)) (K.neg (c.β x z))))
                (K.neg (c.α (C.mul x y) (C.mul x z))) := by
              rw [add_shuffle4 K (M.smul x b) (M.smul x d) (M.smul y a) (M.smul z a),
                  K.add_comm (K.neg (c.α (C.mul x y) (C.mul x z)))
                    (K.add (K.neg (c.β x y)) (K.neg (c.β x z))),
                  ← K.add_assoc (K.add (K.add (M.smul x b) (M.smul y a))
                    (K.add (M.smul x d) (M.smul z a)))
                    (K.add (K.neg (c.β x y)) (K.neg (c.β x z)))
                    (K.neg (c.α (C.mul x y) (C.mul x z))),
                  add_shuffle4 K (K.add (M.smul x b) (M.smul y a)) (K.add (M.smul x d) (M.smul z a))
                    (K.neg (c.β x y)) (K.neg (c.β x z))]
  }
  φ := {
    toFun := fun k => (C.zero, k)
    map_zero := rfl
    map_add := fun x y => by
      apply Prod.ext
      · exact (C.zero_add C.zero).symm
      · simp only [c.α_zero, neg_zero, add_zero]
    map_mul := fun x y => by
      apply Prod.ext
      · exact (zero_mul C.toCommNonUnitalRing C.zero).symm
      · simp only [zero_smul, K.zero_add, c.β_zero, neg_zero, hsq x y]
  }
  ψ := {
    toFun := fun p => p.1
    map_zero := rfl
    map_one := rfl
    map_add := fun _ _ => rfl
    map_mul := fun _ _ => rfl
  }
  φ_inj := fun _ _ h => congrArg Prod.snd h
  comp_zero := fun _ => rfl
  ker_sub_im := fun p hp => by
    rcases p with ⟨x, k⟩
    simp only at hp
    subst hp
    exact ⟨k, rfl⟩
  ψ_surj := fun x => ⟨(x, K.zero), rfl⟩

private lemma extOfCocycle_isCocycle {K : CommNonUnitalRing} {C : CommUnitalRing}
    (hsq : ∀ x y : K.Carrier, K.mul x y = K.zero)
    (M : CModule K C) (c : HarrisonCocycle K C M) :
    IsCocycleExtension M c (extOfCocycle hsq M c) := by
  let E := extOfCocycle hsq M c
  refine ⟨?_, ?_⟩
  · intro r k
    rcases r with ⟨x, a⟩
    apply Prod.ext
    · exact (mul_zero C.toCommNonUnitalRing x).symm
    · simp only [extOfCocycle, zero_smul, add_zero]
      have hz : c.β x C.zero = K.zero := by rw [c.β_comm, c.β_zero]
      rw [hz, neg_zero, add_zero]
  · let s : ExtensionSection E := {
      sec := fun x => (x, K.zero)
      sec_zero := rfl
      sec_one := rfl
      sec_spec := fun _ => rfl
    }
    refine ⟨s, ?_, ?_⟩
    · intro x y
      apply sub_eq_of_eq_add E.R.toCommNonUnitalRing
      apply Prod.ext
      · exact (add_zero C.toCommNonUnitalRing (C.add x y)).symm
      · simp only [E, extOfCocycle, s, K.zero_add]
        have hz : c.α (C.add x y) C.zero = K.zero := by rw [c.α_comm, c.α_zero]
        rw [hz, neg_zero, add_zero, neg_add_cancel]
    · intro x y
      apply sub_eq_of_eq_add E.R.toCommNonUnitalRing
      apply Prod.ext
      · exact (add_zero C.toCommNonUnitalRing (C.mul x y)).symm
      · simp only [E, extOfCocycle, s, smul_zero, K.zero_add]
        have hz : c.α (C.mul x y) C.zero = K.zero := by rw [c.α_comm, c.α_zero]
        rw [hz, neg_zero, add_zero, neg_add_cancel]

private lemma ext_add_decomp {K : CommNonUnitalRing} {C : CommUnitalRing}
    {M : CModule K C} {c : HarrisonCocycle K C M} {E : RingExtension K C}
    (s : ExtensionSection E)
    (hsα : ∀ x y, E.R.add (s.sec (C.add x y)) (E.R.neg (E.R.add (s.sec x) (s.sec y))) =
      E.φ.toFun (c.α x y))
    (x1 x2 : C.Carrier) (k1 k2 : K.Carrier) :
    E.R.add (E.R.add (s.sec x1) (E.φ.toFun k1)) (E.R.add (s.sec x2) (E.φ.toFun k2)) =
    E.R.add (s.sec (C.add x1 x2)) (E.φ.toFun (K.add (K.add k1 k2) (K.neg (c.α x1 x2)))) := by
  have h1 := eq_add_of_sub_eq E.R.toCommNonUnitalRing (hsα x1 x2)
  rw [add_shuffle4 E.R.toCommNonUnitalRing, h1, ← E.φ.map_add,
      E.R.add_assoc (E.R.add (s.sec x1) (s.sec x2)) (E.φ.toFun (c.α x1 x2)),
      ← E.φ.map_add, ← K.add_assoc, K.add_comm (c.α x1 x2) (K.add k1 k2),
      K.add_assoc (K.add k1 k2) (c.α x1 x2) (K.neg (c.α x1 x2)),
      K.add_neg_cancel, add_zero K]

private lemma ext_mul_decomp {K : CommNonUnitalRing} {C : CommUnitalRing}
    {M : CModule K C} {c : HarrisonCocycle K C M} {E : RingExtension K C}
    (hM : InducesCModule M E) (hsq : ∀ x y : K.Carrier, K.mul x y = K.zero)
    (s : ExtensionSection E)
    (hsβ : ∀ x y, E.R.add (s.sec (C.mul x y)) (E.R.neg (E.R.mul (s.sec x) (s.sec y))) =
      E.φ.toFun (c.β x y))
    (x1 x2 : C.Carrier) (k1 k2 : K.Carrier) :
    E.R.mul (E.R.add (s.sec x1) (E.φ.toFun k1)) (E.R.add (s.sec x2) (E.φ.toFun k2)) =
    E.R.add (s.sec (C.mul x1 x2))
      (E.φ.toFun (K.add (K.add (M.smul x1 k2) (M.smul x2 k1)) (K.neg (c.β x1 x2)))) := by
  have h1 := eq_add_of_sub_eq E.R.toCommNonUnitalRing (hsβ x1 x2)
  calc E.R.mul (E.R.add (s.sec x1) (E.φ.toFun k1)) (E.R.add (s.sec x2) (E.φ.toFun k2))
      = E.R.add
          (E.R.add (E.R.mul (s.sec x1) (s.sec x2)) (E.R.mul (s.sec x1) (E.φ.toFun k2)))
          (E.R.add (E.R.mul (s.sec x2) (E.φ.toFun k1))
            (E.R.mul (E.φ.toFun k1) (E.φ.toFun k2))) := by
        rw [E.R.left_distrib, right_distrib E.R.toCommNonUnitalRing,
            right_distrib E.R.toCommNonUnitalRing,
            add_shuffle4 E.R.toCommNonUnitalRing,
            E.R.mul_comm (E.φ.toFun k1) (s.sec x2)]
    _ = E.R.add (E.R.mul (s.sec x1) (s.sec x2))
          (E.φ.toFun (K.add (M.smul x1 k2) (M.smul x2 k1))) := by
        rw [← E.φ.map_mul, hsq k1 k2, E.φ.map_zero, add_zero E.R.toCommNonUnitalRing,
            ← hM (s.sec x1) k2, s.sec_spec x1,
            ← hM (s.sec x2) k1, s.sec_spec x2,
            E.R.add_assoc, ← E.φ.map_add]
    _ = E.R.add (s.sec (C.mul x1 x2))
          (E.φ.toFun (K.add (K.add (M.smul x1 k2) (M.smul x2 k1)) (K.neg (c.β x1 x2)))) := by
        rw [h1, E.φ.map_add, E.φ.map_add, hom_map_neg, E.φ.map_add,
            ← E.R.add_assoc (E.R.add (E.R.mul (s.sec x1) (s.sec x2)) (E.φ.toFun (c.β x1 x2))),
            E.R.add_assoc (E.R.mul (s.sec x1) (s.sec x2)) (E.φ.toFun (c.β x1 x2)),
            E.R.add_comm (E.φ.toFun (c.β x1 x2)) (E.R.add (E.φ.toFun (M.smul x1 k2)) (E.φ.toFun (M.smul x2 k1))),
            ← E.R.add_assoc (E.R.mul (s.sec x1) (s.sec x2))
              (E.R.add (E.φ.toFun (M.smul x1 k2)) (E.φ.toFun (M.smul x2 k1)))
              (E.φ.toFun (c.β x1 x2)),
            E.R.add_assoc (E.R.add (E.R.mul (s.sec x1) (s.sec x2)) _),
            E.R.add_neg_cancel, add_zero E.R.toCommNonUnitalRing]

private lemma cocycle_iso_iff_cohomologous :
    ∀ {K : CommNonUnitalRing} {C : CommUnitalRing}
       (M : CModule K C) (c1 c2 : HarrisonCocycle K C M)
       (E1 E2 : RingExtension K C),
       IsCocycleExtension M c1 E1 → IsCocycleExtension M c2 E2 →
       (Nonempty (ExtIso E1 E2) ↔ Cohomologous M c1 c2) := by
  intro K C M c1 c2 E1 E2 hE1 hE2
  rcases hE1 with ⟨hM1, s1, hs1α, hs1β⟩
  rcases hE2 with ⟨hM2, s2, hs2α, hs2β⟩
  have hsq : ∀ x y : K.Carrier, K.mul x y = K.zero := inducesCModule_sq_zero hM1
  constructor
  · rintro ⟨e⟩
    have hh_ex : ∀ x : C.Carrier, ∃ k : K.Carrier,
        E2.φ.toFun k = E2.R.add (e.fwd.toFun (s1.sec x)) (E2.R.neg (s2.sec x)) := by
      intro x
      apply E2.ker_sub_im
      rw [E2.ψ.map_add, uhom_map_neg, e.comm_ψ, s1.sec_spec, s2.sec_spec, C.add_neg_cancel]
    let h : C.Carrier → K.Carrier := fun x => Classical.choose (hh_ex x)
    have hh : ∀ x, E2.φ.toFun (h x) = E2.R.add (e.fwd.toFun (s1.sec x)) (E2.R.neg (s2.sec x)) :=
      fun x => Classical.choose_spec (hh_ex x)
    refine ⟨h, ?_, ?_, ?_, ?_⟩
    · apply E2.φ_inj
      rw [hh, s1.sec_zero, s2.sec_zero, e.fwd.map_zero, neg_zero E2.R.toCommNonUnitalRing,
          E2.R.zero_add, E2.φ.map_zero]
    · apply E2.φ_inj
      rw [hh, s1.sec_one, s2.sec_one, e.fwd.map_one, E2.R.add_neg_cancel, E2.φ.map_zero]
    · intro x y
      apply E2.φ_inj
      have hc1 : E2.φ.toFun (c1.α x y) =
          E2.R.add (e.fwd.toFun (s1.sec (C.add x y)))
            (E2.R.neg (E2.R.add (e.fwd.toFun (s1.sec x)) (e.fwd.toFun (s1.sec y)))) := by
        rw [← e.comm_φ, ← hs1α x y, e.fwd.map_add, uhom_map_neg, e.fwd.map_add]
      rw [E2.φ.map_add, hom_map_neg, hc1, ← hs2α x y,
          E2.φ.map_add, hom_map_neg, E2.φ.map_add, hh, hh, hh]
      rw [neg_add E2.R.toCommNonUnitalRing (s2.sec (C.add x y)),
          neg_add E2.R.toCommNonUnitalRing (E2.R.add (e.fwd.toFun (s1.sec x)) (E2.R.neg (s2.sec x))),
          neg_add E2.R.toCommNonUnitalRing (e.fwd.toFun (s1.sec x)) (E2.R.neg (s2.sec x)),
          neg_add E2.R.toCommNonUnitalRing (e.fwd.toFun (s1.sec y)) (E2.R.neg (s2.sec y)),
          neg_add E2.R.toCommNonUnitalRing (e.fwd.toFun (s1.sec x)) (e.fwd.toFun (s1.sec y)),
          neg_add E2.R.toCommNonUnitalRing (s2.sec x) (s2.sec y),
          neg_add E2.R.toCommNonUnitalRing (E2.R.neg (s2.sec x)) (E2.R.neg (s2.sec y)),
          neg_neg E2.R.toCommNonUnitalRing, neg_neg E2.R.toCommNonUnitalRing]
      rw [add_shuffle4 E2.R.toCommNonUnitalRing,
          add_shuffle4 E2.R.toCommNonUnitalRing (E2.R.neg (e.fwd.toFun (s1.sec x)))
            (E2.R.neg (e.fwd.toFun (s1.sec y))) (s2.sec x) (s2.sec y)]
    · intro x y
      apply E2.φ_inj
      have hc1 : E2.φ.toFun (c1.β x y) =
          E2.R.add (e.fwd.toFun (s1.sec (C.mul x y)))
            (E2.R.neg (E2.R.mul (e.fwd.toFun (s1.sec x)) (e.fwd.toFun (s1.sec y)))) := by
        rw [← e.comm_φ, ← hs1β x y, e.fwd.map_add, uhom_map_neg, e.fwd.map_mul]
      have hs_eq : ∀ z, e.fwd.toFun (s1.sec z) = E2.R.add (s2.sec z) (E2.φ.toFun (h z)) := by
        intro z
        rw [hh z, E2.R.add_comm (e.fwd.toFun (s1.sec z)), ← E2.R.add_assoc,
            E2.R.add_neg_cancel, E2.R.zero_add]
      have hmul_s : E2.R.mul (e.fwd.toFun (s1.sec x)) (e.fwd.toFun (s1.sec y)) =
          E2.R.add (E2.R.mul (s2.sec x) (s2.sec y))
            (E2.φ.toFun (K.add (M.smul x (h y)) (M.smul y (h x)))) := by
        calc E2.R.mul (e.fwd.toFun (s1.sec x)) (e.fwd.toFun (s1.sec y))
            = E2.R.mul (E2.R.add (s2.sec x) (E2.φ.toFun (h x)))
                (E2.R.add (s2.sec y) (E2.φ.toFun (h y))) := by rw [← hs_eq x, ← hs_eq y]
          _ = E2.R.add
                (E2.R.add (E2.R.mul (s2.sec x) (s2.sec y)) (E2.R.mul (s2.sec x) (E2.φ.toFun (h y))))
                (E2.R.add (E2.R.mul (s2.sec y) (E2.φ.toFun (h x)))
                  (E2.R.mul (E2.φ.toFun (h x)) (E2.φ.toFun (h y)))) := by
              rw [E2.R.left_distrib, right_distrib E2.R.toCommNonUnitalRing,
                  right_distrib E2.R.toCommNonUnitalRing,
                  add_shuffle4 E2.R.toCommNonUnitalRing,
                  E2.R.mul_comm (E2.φ.toFun (h x)) (s2.sec y)]
          _ = E2.R.add (E2.R.mul (s2.sec x) (s2.sec y))
                (E2.φ.toFun (K.add (M.smul x (h y)) (M.smul y (h x)))) := by
              rw [← E2.φ.map_mul, hsq (h x) (h y), E2.φ.map_zero,
                  add_zero E2.R.toCommNonUnitalRing,
                  ← hM2 (s2.sec x) (h y), s2.sec_spec x,
                  ← hM2 (s2.sec y) (h x), s2.sec_spec y,
                  E2.R.add_assoc, ← E2.φ.map_add]
      rw [E2.φ.map_add, hom_map_neg, hc1, ← hs2β x y,
          E2.φ.map_add, hom_map_neg, hmul_s, hh (C.mul x y)]
      rw [neg_add E2.R.toCommNonUnitalRing (E2.R.mul (s2.sec x) (s2.sec y)),
          neg_add E2.R.toCommNonUnitalRing (s2.sec (C.mul x y)),
          neg_neg E2.R.toCommNonUnitalRing,
          add_shuffle4 E2.R.toCommNonUnitalRing]
      congr 1
      rw [E2.R.add_comm (E2.R.neg (E2.R.mul (s2.sec x) (s2.sec y))),
          E2.R.add_assoc, neg_add_cancel E2.R.toCommNonUnitalRing, add_zero E2.R.toCommNonUnitalRing]
  · rintro ⟨h, hh0, hh1, hhα, hhβ⟩
    have decomp1 : ∀ r : E1.R.Carrier,
        ∃ k : K.Carrier, r = E1.R.add (s1.sec (E1.ψ.toFun r)) (E1.φ.toFun k) := by
      intro r
      rcases ext_ker_diff E1 (s1.sec_spec (E1.ψ.toFun r)).symm with ⟨k, hk⟩
      exact ⟨k, eq_add_of_sub_eq E1.R.toCommNonUnitalRing hk.symm⟩
    have decomp2 : ∀ r : E2.R.Carrier,
        ∃ k : K.Carrier, r = E2.R.add (s2.sec (E2.ψ.toFun r)) (E2.φ.toFun k) := by
      intro r
      rcases ext_ker_diff E2 (s2.sec_spec (E2.ψ.toFun r)).symm with ⟨k, hk⟩
      exact ⟨k, eq_add_of_sub_eq E2.R.toCommNonUnitalRing hk.symm⟩
    let fwdFun : E1.R.Carrier → E2.R.Carrier := fun r =>
      E2.R.add (s2.sec (E1.ψ.toFun r))
        (E2.φ.toFun (K.add (Classical.choose (decomp1 r)) (h (E1.ψ.toFun r))))
    let bwdFun : E2.R.Carrier → E1.R.Carrier := fun r =>
      E1.R.add (s1.sec (E2.ψ.toFun r))
        (E1.φ.toFun (K.add (Classical.choose (decomp2 r)) (K.neg (h (E2.ψ.toFun r)))))
    have hfwd_repr : ∀ (x : C.Carrier) (k : K.Carrier),
        fwdFun (E1.R.add (s1.sec x) (E1.φ.toFun k)) =
        E2.R.add (s2.sec x) (E2.φ.toFun (K.add k (h x))) := by
      intro x k
      let r := E1.R.add (s1.sec x) (E1.φ.toFun k)
      have hψ : E1.ψ.toFun r = x := by
        rw [E1.ψ.map_add, E1.comp_zero, add_zero C.toCommNonUnitalRing, s1.sec_spec]
      have hspec := Classical.choose_spec (decomp1 r)
      have hspec2 : E1.R.add (s1.sec x) (E1.φ.toFun (Classical.choose (decomp1 r))) =
          E1.R.add (s1.sec x) (E1.φ.toFun k) :=
        calc E1.R.add (s1.sec x) (E1.φ.toFun (Classical.choose (decomp1 r)))
            = E1.R.add (s1.sec (E1.ψ.toFun r)) (E1.φ.toFun (Classical.choose (decomp1 r))) :=
              congrArg (fun t => E1.R.add (s1.sec t) (E1.φ.toFun (Classical.choose (decomp1 r)))) hψ.symm
          _ = r := hspec.symm
          _ = E1.R.add (s1.sec x) (E1.φ.toFun k) := rfl
      have hk_eq : Classical.choose (decomp1 r) = k :=
        E1.φ_inj _ _ (add_left_cancel E1.R.toCommNonUnitalRing hspec2)
      show E2.R.add (s2.sec (E1.ψ.toFun r))
        (E2.φ.toFun (K.add (Classical.choose (decomp1 r)) (h (E1.ψ.toFun r)))) = _
      rw [hk_eq, hψ]
    have hbwd_repr : ∀ (x : C.Carrier) (k : K.Carrier),
        bwdFun (E2.R.add (s2.sec x) (E2.φ.toFun k)) =
        E1.R.add (s1.sec x) (E1.φ.toFun (K.add k (K.neg (h x)))) := by
      intro x k
      let r := E2.R.add (s2.sec x) (E2.φ.toFun k)
      have hψ : E2.ψ.toFun r = x := by
        rw [E2.ψ.map_add, E2.comp_zero, add_zero C.toCommNonUnitalRing, s2.sec_spec]
      have hspec := Classical.choose_spec (decomp2 r)
      have hspec2 : E2.R.add (s2.sec x) (E2.φ.toFun (Classical.choose (decomp2 r))) =
          E2.R.add (s2.sec x) (E2.φ.toFun k) :=
        calc E2.R.add (s2.sec x) (E2.φ.toFun (Classical.choose (decomp2 r)))
            = E2.R.add (s2.sec (E2.ψ.toFun r)) (E2.φ.toFun (Classical.choose (decomp2 r))) :=
              congrArg (fun t => E2.R.add (s2.sec t) (E2.φ.toFun (Classical.choose (decomp2 r)))) hψ.symm
          _ = r := hspec.symm
          _ = E2.R.add (s2.sec x) (E2.φ.toFun k) := rfl
      have hk_eq : Classical.choose (decomp2 r) = k :=
        E2.φ_inj _ _ (add_left_cancel E2.R.toCommNonUnitalRing hspec2)
      show E1.R.add (s1.sec (E2.ψ.toFun r))
        (E1.φ.toFun (K.add (Classical.choose (decomp2 r)) (K.neg (h (E2.ψ.toFun r))))) = _
      rw [hk_eq, hψ]
    have abel_swap : ∀ (a b c d : K.Carrier),
        K.add a (K.neg b) = K.add c (K.neg d) →
        K.add (K.neg a) c = K.add d (K.neg b) := by
      intro a b c d habcd
      have h1 := congrArg (fun t => K.add (K.neg a) (K.add t d)) habcd
      have hl : K.add (K.neg a) (K.add (K.add a (K.neg b)) d) = K.add d (K.neg b) :=
        calc K.add (K.neg a) (K.add (K.add a (K.neg b)) d)
            = K.add (K.neg a) (K.add d (K.add a (K.neg b))) := by rw [K.add_comm (K.add a (K.neg b)) d]
          _ = K.add (K.add (K.neg a) d) (K.add a (K.neg b)) := (K.add_assoc _ _ _).symm
          _ = K.add (K.add d (K.neg a)) (K.add a (K.neg b)) := by rw [K.add_comm (K.neg a) d]
          _ = K.add d (K.add (K.neg a) (K.add a (K.neg b))) := K.add_assoc _ _ _
          _ = K.add d (K.add (K.add (K.neg a) a) (K.neg b)) := by rw [← K.add_assoc (K.neg a) a (K.neg b)]
          _ = K.add d (K.neg b) := by rw [neg_add_cancel, K.zero_add]
      have hr : K.add (K.neg a) (K.add (K.add c (K.neg d)) d) = K.add (K.neg a) c := by
        rw [K.add_assoc c (K.neg d) d, neg_add_cancel, add_zero]
      rw [hl, hr] at h1
      exact h1.symm
    have hα_rel : ∀ x1 x2 k1 k2,
        K.add (K.add (K.add k1 k2) (K.neg (c1.α x1 x2))) (h (C.add x1 x2)) =
        K.add (K.add (K.add k1 (h x1)) (K.add k2 (h x2))) (K.neg (c2.α x1 x2)) := by
      intro x1 x2 k1 k2
      have hkey := abel_swap (c1.α x1 x2) (c2.α x1 x2) (h (C.add x1 x2)) (K.add (h x1) (h x2)) (hhα x1 x2)
      rw [K.add_assoc (K.add k1 k2) (K.neg (c1.α x1 x2)) (h (C.add x1 x2)), hkey,
          ← K.add_assoc (K.add k1 k2) (K.add (h x1) (h x2)) (K.neg (c2.α x1 x2)),
          add_shuffle4 K k1 k2 (h x1) (h x2)]
    have hβ_rel : ∀ x1 x2 k1 k2,
        K.add (K.add (K.add (M.smul x1 k2) (M.smul x2 k1)) (K.neg (c1.β x1 x2))) (h (C.mul x1 x2)) =
        K.add (K.add (M.smul x1 (K.add k2 (h x2))) (M.smul x2 (K.add k1 (h x1)))) (K.neg (c2.β x1 x2)) := by
      intro x1 x2 k1 k2
      have hkey := abel_swap (c1.β x1 x2) (c2.β x1 x2) (h (C.mul x1 x2))
        (K.add (M.smul x1 (h x2)) (M.smul x2 (h x1))) (hhβ x1 x2)
      rw [K.add_assoc (K.add (M.smul x1 k2) (M.smul x2 k1)) (K.neg (c1.β x1 x2)) (h (C.mul x1 x2)),
          hkey, M.smul_add, M.smul_add,
          ← K.add_assoc (K.add (M.smul x1 k2) (M.smul x2 k1))
            (K.add (M.smul x1 (h x2)) (M.smul x2 (h x1))) (K.neg (c2.β x1 x2)),
          add_shuffle4 K (M.smul x1 k2) (M.smul x2 k1) (M.smul x1 (h x2)) (M.smul x2 (h x1))]
    have hα_rel_bwd : ∀ x1 x2 k1 k2,
        K.add (K.add (K.add k1 k2) (K.neg (c2.α x1 x2))) (K.neg (h (C.add x1 x2))) =
        K.add (K.add (K.add k1 (K.neg (h x1))) (K.add k2 (K.neg (h x2)))) (K.neg (c1.α x1 x2)) := by
      intro x1 x2 k1 k2
      have hkey : K.add (K.neg (c2.α x1 x2)) (K.neg (h (C.add x1 x2))) =
          K.add (K.add (K.neg (h x1)) (K.neg (h x2))) (K.neg (c1.α x1 x2)) := by
        have h0 := congrArg (fun t => K.add t (K.add (K.neg (c1.α x1 x2)) (K.neg (h (C.add x1 x2))))) (hhα x1 x2)
        have hl : K.add (K.add (c1.α x1 x2) (K.neg (c2.α x1 x2)))
            (K.add (K.neg (c1.α x1 x2)) (K.neg (h (C.add x1 x2)))) =
            K.add (K.neg (c2.α x1 x2)) (K.neg (h (C.add x1 x2))) := by
          rw [add_shuffle4 K, K.add_neg_cancel, K.zero_add]
        have hr : K.add (K.add (h (C.add x1 x2)) (K.neg (K.add (h x1) (h x2))))
            (K.add (K.neg (c1.α x1 x2)) (K.neg (h (C.add x1 x2)))) =
            K.add (K.add (K.neg (h x1)) (K.neg (h x2))) (K.neg (c1.α x1 x2)) := by
          rw [K.add_comm (K.neg (c1.α x1 x2)) (K.neg (h (C.add x1 x2))),
              add_shuffle4 K, K.add_neg_cancel, K.zero_add, neg_add K]
        rw [hl, hr] at h0
        exact h0
      rw [K.add_assoc (K.add k1 k2) (K.neg (c2.α x1 x2)) (K.neg (h (C.add x1 x2))), hkey,
          ← K.add_assoc (K.add k1 k2) (K.add (K.neg (h x1)) (K.neg (h x2))) (K.neg (c1.α x1 x2)),
          add_shuffle4 K k1 k2 (K.neg (h x1)) (K.neg (h x2))]
    have hβ_rel_bwd : ∀ x1 x2 k1 k2,
        K.add (K.add (K.add (M.smul x1 k2) (M.smul x2 k1)) (K.neg (c2.β x1 x2))) (K.neg (h (C.mul x1 x2))) =
        K.add (K.add (M.smul x1 (K.add k2 (K.neg (h x2)))) (M.smul x2 (K.add k1 (K.neg (h x1))))) (K.neg (c1.β x1 x2)) := by
      intro x1 x2 k1 k2
      have hkey : K.add (K.neg (c2.β x1 x2)) (K.neg (h (C.mul x1 x2))) =
          K.add (K.add (M.smul x1 (K.neg (h x2))) (M.smul x2 (K.neg (h x1)))) (K.neg (c1.β x1 x2)) := by
        have h0 := congrArg (fun t => K.add t (K.add (K.neg (c1.β x1 x2)) (K.neg (h (C.mul x1 x2))))) (hhβ x1 x2)
        have hl : K.add (K.add (c1.β x1 x2) (K.neg (c2.β x1 x2)))
            (K.add (K.neg (c1.β x1 x2)) (K.neg (h (C.mul x1 x2)))) =
            K.add (K.neg (c2.β x1 x2)) (K.neg (h (C.mul x1 x2))) := by
          rw [add_shuffle4 K, K.add_neg_cancel, K.zero_add]
        have hr : K.add (K.add (h (C.mul x1 x2)) (K.neg (K.add (M.smul x1 (h x2)) (M.smul x2 (h x1)))))
            (K.add (K.neg (c1.β x1 x2)) (K.neg (h (C.mul x1 x2)))) =
            K.add (K.add (M.smul x1 (K.neg (h x2))) (M.smul x2 (K.neg (h x1)))) (K.neg (c1.β x1 x2)) := by
          rw [K.add_comm (K.neg (c1.β x1 x2)) (K.neg (h (C.mul x1 x2))),
              add_shuffle4 K, K.add_neg_cancel, K.zero_add,
              neg_add K, ← smul_neg, ← smul_neg]
        rw [hl, hr] at h0
        exact h0
      rw [K.add_assoc (K.add (M.smul x1 k2) (M.smul x2 k1)) (K.neg (c2.β x1 x2)) (K.neg (h (C.mul x1 x2))),
          hkey, M.smul_add, M.smul_add,
          ← K.add_assoc (K.add (M.smul x1 k2) (M.smul x2 k1))
            (K.add (M.smul x1 (K.neg (h x2))) (M.smul x2 (K.neg (h x1)))) (K.neg (c1.β x1 x2)),
          add_shuffle4 K (M.smul x1 k2) (M.smul x2 k1) (M.smul x1 (K.neg (h x2))) (M.smul x2 (K.neg (h x1)))]
    let fwd : UnitalRingHom E1.R E2.R := {
      toFun := fwdFun
      map_zero := by
        have hz : E1.R.zero = E1.R.add (s1.sec C.zero) (E1.φ.toFun K.zero) := by
          rw [s1.sec_zero, E1.φ.map_zero, E1.R.zero_add]
        rw [hz, hfwd_repr, hh0, add_zero K, s2.sec_zero, E2.φ.map_zero, E2.R.zero_add]
      map_one := by
        have ho : E1.R.one = E1.R.add (s1.sec C.one) (E1.φ.toFun K.zero) := by
          rw [s1.sec_one, E1.φ.map_zero, add_zero E1.R.toCommNonUnitalRing]
        rw [ho, hfwd_repr, hh1, add_zero K, s2.sec_one, E2.φ.map_zero, add_zero E2.R.toCommNonUnitalRing]
      map_add := fun r1 r2 => by
        rcases decomp1 r1 with ⟨k1, hr1⟩
        rcases decomp1 r2 with ⟨k2, hr2⟩
        rw [hr1, hr2, ext_add_decomp s1 hs1α, hfwd_repr, hfwd_repr, hfwd_repr,
            ext_add_decomp s2 hs2α, hα_rel]
      map_mul := fun r1 r2 => by
        rcases decomp1 r1 with ⟨k1, hr1⟩
        rcases decomp1 r2 with ⟨k2, hr2⟩
        rw [hr1, hr2, ext_mul_decomp hM1 hsq s1 hs1β, hfwd_repr, hfwd_repr, hfwd_repr,
            ext_mul_decomp hM2 hsq s2 hs2β, hβ_rel]
    }
    let bwd : UnitalRingHom E2.R E1.R := {
      toFun := bwdFun
      map_zero := by
        have hz : E2.R.zero = E2.R.add (s2.sec C.zero) (E2.φ.toFun K.zero) := by
          rw [s2.sec_zero, E2.φ.map_zero, E2.R.zero_add]
        rw [hz, hbwd_repr, hh0, neg_zero K, add_zero K, s1.sec_zero, E1.φ.map_zero, E1.R.zero_add]
      map_one := by
        have ho : E2.R.one = E2.R.add (s2.sec C.one) (E2.φ.toFun K.zero) := by
          rw [s2.sec_one, E2.φ.map_zero, add_zero E2.R.toCommNonUnitalRing]
        rw [ho, hbwd_repr, hh1, neg_zero K, add_zero K, s1.sec_one, E1.φ.map_zero,
            add_zero E1.R.toCommNonUnitalRing]
      map_add := fun r1 r2 => by
        rcases decomp2 r1 with ⟨k1, hr1⟩
        rcases decomp2 r2 with ⟨k2, hr2⟩
        rw [hr1, hr2, ext_add_decomp s2 hs2α, hbwd_repr, hbwd_repr, hbwd_repr,
            ext_add_decomp s1 hs1α, hα_rel_bwd]
      map_mul := fun r1 r2 => by
        rcases decomp2 r1 with ⟨k1, hr1⟩
        rcases decomp2 r2 with ⟨k2, hr2⟩
        rw [hr1, hr2, ext_mul_decomp hM2 hsq s2 hs2β, hbwd_repr, hbwd_repr, hbwd_repr,
            ext_mul_decomp hM1 hsq s1 hs1β, hβ_rel_bwd]
    }
    refine ⟨{
      fwd := fwd
      bwd := bwd
      left_inv := fun r => by
        rcases decomp1 r with ⟨k, hr⟩
        change bwdFun (fwdFun r) = r
        rw [hr, hfwd_repr, hbwd_repr, K.add_assoc, K.add_neg_cancel, add_zero K]
      right_inv := fun r => by
        rcases decomp2 r with ⟨k, hr⟩
        change fwdFun (bwdFun r) = r
        rw [hr, hbwd_repr, hfwd_repr, K.add_assoc, neg_add_cancel, add_zero K]
      comm_φ := fun k => by
        have hk : E1.φ.toFun k = E1.R.add (s1.sec C.zero) (E1.φ.toFun k) := by
          rw [s1.sec_zero, E1.R.zero_add]
        change fwdFun (E1.φ.toFun k) = E2.φ.toFun k
        rw [hk, hfwd_repr, hh0, add_zero K, s2.sec_zero, E2.R.zero_add]
      comm_ψ := fun r => by
        rcases decomp1 r with ⟨k, hr⟩
        change E2.ψ.toFun (fwdFun r) = E1.ψ.toFun r
        rw [hr, hfwd_repr, E2.ψ.map_add, E2.comp_zero, add_zero C.toCommNonUnitalRing, s2.sec_spec,
            E1.ψ.map_add, E1.comp_zero, add_zero C.toCommNonUnitalRing, s1.sec_spec]
    }⟩

private lemma cocycle_split_iff_coboundary :
    ∀ {K : CommNonUnitalRing} {C : CommUnitalRing}
       (M : CModule K C) (c : HarrisonCocycle K C M) (E : RingExtension K C),
       IsCocycleExtension M c E →
       (IsSplitExtension E ↔ IsHarrisonCoboundary M c) := by
  intro K C M c E ⟨hM, s, hsα, hsβ⟩
  have hsq : ∀ x y : K.Carrier, K.mul x y = K.zero := inducesCModule_sq_zero hM
  constructor
  · rintro ⟨σ, hσ⟩
    have hh_ex : ∀ x : C.Carrier, ∃ k : K.Carrier,
        E.φ.toFun k = E.R.add (s.sec x) (E.R.neg (σ.toFun x)) := by
      intro x
      apply E.ker_sub_im
      rw [E.ψ.map_add, uhom_map_neg, s.sec_spec, hσ, C.add_neg_cancel]
    let h : C.Carrier → K.Carrier := fun x => Classical.choose (hh_ex x)
    have hh : ∀ x, E.φ.toFun (h x) = E.R.add (s.sec x) (E.R.neg (σ.toFun x)) :=
      fun x => Classical.choose_spec (hh_ex x)
    have hs_eq : ∀ x, s.sec x = E.R.add (σ.toFun x) (E.φ.toFun (h x)) := fun x =>
      eq_add_of_sub_eq E.R.toCommNonUnitalRing (hh x).symm
    refine ⟨h, ?_, ?_, ?_, ?_⟩
    · apply E.φ_inj
      rw [hh, s.sec_zero, σ.map_zero, E.R.add_neg_cancel, E.φ.map_zero]
    · apply E.φ_inj
      rw [hh, s.sec_one, σ.map_one, E.R.add_neg_cancel, E.φ.map_zero]
    · intro x y
      apply E.φ_inj
      rw [← hsα x y, hs_eq (C.add x y), hs_eq x, hs_eq y, σ.map_add,
          add_shuffle4 E.R.toCommNonUnitalRing,
          neg_add E.R.toCommNonUnitalRing (E.R.add (σ.toFun x) (σ.toFun y))
            (E.R.add (E.φ.toFun (h x)) (E.φ.toFun (h y))),
          add_shuffle4 E.R.toCommNonUnitalRing,
          E.R.add_neg_cancel, E.R.zero_add, E.φ.map_add, hom_map_neg, E.φ.map_add]
    · intro x y
      apply E.φ_inj
      have hmul : E.R.mul (s.sec x) (s.sec y) =
          E.R.add (σ.toFun (C.mul x y))
            (E.φ.toFun (K.add (M.smul x (h y)) (M.smul y (h x)))) := by
        calc E.R.mul (s.sec x) (s.sec y)
            = E.R.mul (E.R.add (σ.toFun x) (E.φ.toFun (h x)))
                (E.R.add (σ.toFun y) (E.φ.toFun (h y))) := by rw [← hs_eq x, ← hs_eq y]
          _ = E.R.add
                (E.R.add (E.R.mul (σ.toFun x) (σ.toFun y)) (E.R.mul (σ.toFun x) (E.φ.toFun (h y))))
                (E.R.add (E.R.mul (σ.toFun y) (E.φ.toFun (h x)))
                  (E.R.mul (E.φ.toFun (h x)) (E.φ.toFun (h y)))) := by
              rw [E.R.left_distrib, right_distrib E.R.toCommNonUnitalRing,
                  right_distrib E.R.toCommNonUnitalRing,
                  add_shuffle4 E.R.toCommNonUnitalRing,
                  E.R.mul_comm (E.φ.toFun (h x)) (σ.toFun y)]
          _ = E.R.add (σ.toFun (C.mul x y))
                (E.φ.toFun (K.add (M.smul x (h y)) (M.smul y (h x)))) := by
              rw [← E.φ.map_mul, hsq (h x) (h y), E.φ.map_zero, add_zero E.R.toCommNonUnitalRing,
                  ← hM (σ.toFun x) (h y), hσ x,
                  ← hM (σ.toFun y) (h x), hσ y,
                  E.R.add_assoc, ← E.φ.map_add, ← σ.map_mul]
      rw [← hsβ x y, hs_eq (C.mul x y), hmul,
          neg_add E.R.toCommNonUnitalRing (σ.toFun (C.mul x y)),
          add_shuffle4 E.R.toCommNonUnitalRing, E.R.add_neg_cancel, E.R.zero_add]
      rw [E.φ.map_add, E.φ.map_add, hom_map_neg, E.φ.map_add]
  · rintro ⟨h, hh0, hh1, hhα, hhβ⟩
    let σ : UnitalRingHom C E.R := {
      toFun := fun x => E.R.add (s.sec x) (E.R.neg (E.φ.toFun (h x)))
      map_zero := by rw [s.sec_zero, hh0, E.φ.map_zero, neg_zero E.R.toCommNonUnitalRing, E.R.zero_add]
      map_one := by rw [s.sec_one, hh1, E.φ.map_zero, neg_zero E.R.toCommNonUnitalRing,
          add_zero E.R.toCommNonUnitalRing]
      map_add := fun x y => by
        have hs1 := eq_add_of_sub_eq E.R.toCommNonUnitalRing (hsα x y)
        have hα1 := congrArg E.φ.toFun (hhα x y)
        rw [E.φ.map_add, hom_map_neg, E.φ.map_add] at hα1
        rw [hs1, hα1, E.R.add_assoc,
            E.R.add_comm (E.φ.toFun (h (C.add x y)))
              (E.R.neg (E.R.add (E.φ.toFun (h x)) (E.φ.toFun (h y)))),
            E.R.add_assoc (E.R.neg (E.R.add (E.φ.toFun (h x)) (E.φ.toFun (h y))))
              (E.φ.toFun (h (C.add x y))) (E.R.neg (E.φ.toFun (h (C.add x y)))),
            E.R.add_neg_cancel, add_zero E.R.toCommNonUnitalRing,
            neg_add E.R.toCommNonUnitalRing, add_shuffle4 E.R.toCommNonUnitalRing]
      map_mul := fun x y => by
        have hs1 := eq_add_of_sub_eq E.R.toCommNonUnitalRing (hsβ x y)
        have hβ1 := congrArg E.φ.toFun (hhβ x y)
        rw [E.φ.map_add, hom_map_neg, E.φ.map_add] at hβ1
        have hmul : E.R.mul (E.R.add (s.sec x) (E.R.neg (E.φ.toFun (h x))))
            (E.R.add (s.sec y) (E.R.neg (E.φ.toFun (h y)))) =
            E.R.add (E.R.mul (s.sec x) (s.sec y))
              (E.R.neg (E.φ.toFun (K.add (M.smul x (h y)) (M.smul y (h x))))) := by
          calc E.R.mul (E.R.add (s.sec x) (E.R.neg (E.φ.toFun (h x))))
                  (E.R.add (s.sec y) (E.R.neg (E.φ.toFun (h y))))
              = E.R.add
                  (E.R.add (E.R.mul (s.sec x) (s.sec y))
                    (E.R.mul (s.sec x) (E.R.neg (E.φ.toFun (h y)))))
                  (E.R.add (E.R.mul (s.sec y) (E.R.neg (E.φ.toFun (h x))))
                    (E.R.mul (E.R.neg (E.φ.toFun (h x))) (E.R.neg (E.φ.toFun (h y))))) := by
                rw [E.R.left_distrib, right_distrib E.R.toCommNonUnitalRing,
                    right_distrib E.R.toCommNonUnitalRing,
                    add_shuffle4 E.R.toCommNonUnitalRing,
                    E.R.mul_comm (E.R.neg (E.φ.toFun (h x))) (s.sec y)]
            _ = E.R.add (E.R.mul (s.sec x) (s.sec y))
                  (E.R.neg (E.φ.toFun (K.add (M.smul x (h y)) (M.smul y (h x))))) := by
                rw [← hom_map_neg, ← hom_map_neg, ← E.φ.map_mul, hsq, E.φ.map_zero,
                    add_zero E.R.toCommNonUnitalRing,
                    ← hM (s.sec x) (K.neg (h y)), s.sec_spec x,
                    ← hM (s.sec y) (K.neg (h x)), s.sec_spec y,
                    E.R.add_assoc, ← E.φ.map_add, smul_neg, smul_neg, ← neg_add K, hom_map_neg]
        rw [hmul, hs1, hβ1, E.R.add_assoc,
            E.R.add_comm (E.φ.toFun (h (C.mul x y)))
              (E.R.neg (E.R.add (E.φ.toFun (M.smul x (h y))) (E.φ.toFun (M.smul y (h x))))),
            E.R.add_assoc (E.R.neg (E.R.add (E.φ.toFun (M.smul x (h y))) (E.φ.toFun (M.smul y (h x)))))
              (E.φ.toFun (h (C.mul x y))) (E.R.neg (E.φ.toFun (h (C.mul x y)))),
            E.R.add_neg_cancel, add_zero E.R.toCommNonUnitalRing,
            ← E.φ.map_add]
    }
    refine ⟨σ, fun x => ?_⟩
    show E.ψ.toFun (E.R.add (s.sec x) (E.R.neg (E.φ.toFun (h x)))) = x
    rw [E.ψ.map_add, uhom_map_neg, E.comp_zero, neg_zero C.toCommNonUnitalRing,
        add_zero C.toCommNonUnitalRing, s.sec_spec]

-- ============================================================================
-- Section 4: Part 2 — Faithful Classification via Multiplier Ring Ω(K)
-- ============================================================================

private lemma multiplier_ext {K : CommNonUnitalRing} {m1 m2 : Multiplier K}
    (h : ∀ x, m1.toFun x = m2.toFun x) : m1 = m2 := by
  cases m1
  cases m2
  congr
  exact funext h

private lemma multiplier_map_zero {K : CommNonUnitalRing} (m : Multiplier K) :
    m.toFun K.zero = K.zero := by
  have h : K.add (m.toFun K.zero) K.zero = K.add (m.toFun K.zero) (m.toFun K.zero) := by
    rw [add_zero, ← m.map_add, K.zero_add]
  exact (add_left_cancel K h).symm

private lemma multiplier_map_neg {K : CommNonUnitalRing} (m : Multiplier K) (x : K.Carrier) :
    m.toFun (K.neg x) = K.neg (m.toFun x) := by
  apply Eq.symm
  apply neg_eq_of_add_eq_zero K
  rw [← m.map_add, K.add_neg_cancel, multiplier_map_zero]

private lemma multiplier_comm_of_faithful {K : CommNonUnitalRing} (hfaith : IsFaithful K)
    (m1 m2 : Multiplier K) (x : K.Carrier) :
    m1.toFun (m2.toFun x) = m2.toFun (m1.toFun x) := by
  apply (sub_eq_zero_iff K _ _).mp
  apply hfaith
  intro y
  rw [right_distrib K, neg_mul K]
  apply (sub_eq_zero_iff K _ _).mpr
  calc K.mul (m1.toFun (m2.toFun x)) y
      = m1.toFun (K.mul (m2.toFun x) y) := (m1.map_mul_left (m2.toFun x) y).symm
    _ = m1.toFun (m2.toFun (K.mul x y)) := by rw [← m2.map_mul_left x y]
    _ = m1.toFun (m2.toFun (K.mul y x)) := by rw [K.mul_comm x y]
    _ = m1.toFun (K.mul (m2.toFun y) x) := by rw [m2.map_mul_left y x]
    _ = m1.toFun (K.mul x (m2.toFun y)) := by rw [K.mul_comm (m2.toFun y) x]
    _ = K.mul (m1.toFun x) (m2.toFun y) := m1.map_mul_left x (m2.toFun y)
    _ = K.mul (m2.toFun y) (m1.toFun x) := K.mul_comm _ _
    _ = m2.toFun (K.mul y (m1.toFun x)) := (m2.map_mul_left y (m1.toFun x)).symm
    _ = m2.toFun (K.mul (m1.toFun x) y) := by rw [K.mul_comm y (m1.toFun x)]
    _ = K.mul (m2.toFun (m1.toFun x)) y := m2.map_mul_left (m1.toFun x) y

private lemma innerMultiplier_inj {K : CommNonUnitalRing} (hfaith : IsFaithful K)
    {k1 k2 : K.Carrier} (h : innerMultiplier K k1 = innerMultiplier K k2) : k1 = k2 := by
  apply (sub_eq_zero_iff K k1 k2).mp
  apply hfaith
  intro x
  have hx := congrArg (fun m : Multiplier K => m.toFun x) h
  change K.mul k1 x = K.mul k2 x at hx
  rw [right_distrib K, neg_mul K, hx, K.add_neg_cancel]

private def negMultiplier {K : CommNonUnitalRing} (m : Multiplier K) : Multiplier K where
  toFun := fun x => K.neg (m.toFun x)
  map_add := fun x y => by rw [m.map_add, neg_add K]
  map_mul_left := fun x y => by
    rw [m.map_mul_left, K.mul_comm (K.neg (m.toFun x)) y, mul_neg K, K.mul_comm y (m.toFun x)]

private lemma sameOuterMultiplier_refl {K : CommNonUnitalRing} (m : Multiplier K) :
    SameOuterMultiplier m m :=
  ⟨K.zero, fun x => by rw [K.add_neg_cancel, zero_mul K]⟩

private lemma sameOuterMultiplier_symm {K : CommNonUnitalRing} {m1 m2 : Multiplier K}
    (h : SameOuterMultiplier m1 m2) : SameOuterMultiplier m2 m1 := by
  rcases h with ⟨k, hk⟩
  refine ⟨K.neg k, fun x => ?_⟩
  have h1 := congrArg K.neg (hk x)
  rw [neg_add K, neg_neg K, K.add_comm, ← neg_mul K] at h1
  exact h1

private lemma sameOuterMultiplier_trans {K : CommNonUnitalRing} {m1 m2 m3 : Multiplier K}
    (h12 : SameOuterMultiplier m1 m2) (h23 : SameOuterMultiplier m2 m3) :
    SameOuterMultiplier m1 m3 := by
  rcases h12 with ⟨k1, hk1⟩
  rcases h23 with ⟨k2, hk2⟩
  refine ⟨K.add k1 k2, fun x => ?_⟩
  rw [right_distrib K, ← hk1 x, ← hk2 x, K.add_assoc, ← K.add_assoc (K.neg (m2.toFun x)),
      neg_add_cancel K, K.zero_add]

private lemma sameOuterMultiplier_add {K : CommNonUnitalRing} {m1 m1' m2 m2' : Multiplier K}
    (h1 : SameOuterMultiplier m1 m1') (h2 : SameOuterMultiplier m2 m2') :
    SameOuterMultiplier (addMultiplier m1 m2) (addMultiplier m1' m2') := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  refine ⟨K.add k1 k2, fun x => ?_⟩
  change K.add (K.add (m1.toFun x) (m2.toFun x)) (K.neg (K.add (m1'.toFun x) (m2'.toFun x))) =
    K.mul (K.add k1 k2) x
  rw [neg_add K, add_shuffle4 K, hk1 x, hk2 x, right_distrib K]

private lemma sameOuterMultiplier_neg {K : CommNonUnitalRing} {m1 m2 : Multiplier K}
    (h : SameOuterMultiplier m1 m2) :
    SameOuterMultiplier (negMultiplier m1) (negMultiplier m2) := by
  rcases h with ⟨k, hk⟩
  refine ⟨K.neg k, fun x => ?_⟩
  change K.add (K.neg (m1.toFun x)) (K.neg (K.neg (m2.toFun x))) = K.mul (K.neg k) x
  have h1 := congrArg K.neg (hk x)
  rw [neg_add K, ← neg_mul K] at h1
  exact h1

private lemma multiplier_mul_right {K : CommNonUnitalRing} (m : Multiplier K) (k x : K.Carrier) :
    m.toFun (K.mul k x) = K.mul (m.toFun k) x :=
  m.map_mul_left k x

private lemma sameOuterMultiplier_comp {K : CommNonUnitalRing} {m1 m1' m2 m2' : Multiplier K}
    (h1 : SameOuterMultiplier m1 m1') (h2 : SameOuterMultiplier m2 m2') :
    SameOuterMultiplier (compMultiplier m1 m2) (compMultiplier m1' m2') := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  refine ⟨K.add (m2.toFun k1) (m1'.toFun k2), fun x => ?_⟩
  change K.add (m1.toFun (m2.toFun x)) (K.neg (m1'.toFun (m2'.toFun x))) =
    K.mul (K.add (m2.toFun k1) (m1'.toFun k2)) x
  have ha : K.add (m1.toFun (m2.toFun x)) (K.neg (m1'.toFun (m2.toFun x))) = K.mul (m2.toFun k1) x := by
    rw [hk1 (m2.toFun x), K.mul_comm k1 (m2.toFun x), ← m2.map_mul_left x k1,
        K.mul_comm x k1, m2.map_mul_left k1 x]
  have hb : K.add (m1'.toFun (m2.toFun x)) (K.neg (m1'.toFun (m2'.toFun x))) =
      K.mul (m1'.toFun k2) x := by
    rw [← multiplier_map_neg m1', ← m1'.map_add, hk2 x, m1'.map_mul_left k2 x]
  calc K.add (m1.toFun (m2.toFun x)) (K.neg (m1'.toFun (m2'.toFun x)))
      = K.add (K.add (m1.toFun (m2.toFun x)) (K.neg (m1'.toFun (m2.toFun x))))
          (K.add (m1'.toFun (m2.toFun x)) (K.neg (m1'.toFun (m2'.toFun x)))) := by
        rw [K.add_assoc, ← K.add_assoc (K.neg (m1'.toFun (m2.toFun x))), neg_add_cancel, K.zero_add]
    _ = K.mul (K.add (m2.toFun k1) (m1'.toFun k2)) x := by
        rw [ha, hb, right_distrib K]

private lemma sameOuterMultiplier_inner {K : CommNonUnitalRing} (k1 k2 : K.Carrier) :
    SameOuterMultiplier (innerMultiplier K k1) (innerMultiplier K k2) := by
  refine ⟨K.add k1 (K.neg k2), fun x => ?_⟩
  change K.add (K.mul k1 x) (K.neg (K.mul k2 x)) = K.mul (K.add k1 (K.neg k2)) x
  rw [right_distrib K, K.mul_comm (K.neg k2) x, mul_neg K, K.mul_comm x k2]

private def extOfMultiplier {K : CommNonUnitalRing} {C : CommUnitalRing}
    (hfaith : IsFaithful K) (θ : OuterMultiplierHom K C) : RingExtension K C where
  R := {
    Carrier := { p : C.Carrier × Multiplier K // SameOuterMultiplier p.2 (θ.lift p.1) }
    zero := ⟨(C.zero, innerMultiplier K K.zero), sameOuterMultiplier_symm θ.map_zero⟩
    one := ⟨(C.one, idMultiplier K), sameOuterMultiplier_symm θ.map_one⟩
    add := fun p q => ⟨(C.add p.1.1 q.1.1, addMultiplier p.1.2 q.1.2),
      sameOuterMultiplier_trans (sameOuterMultiplier_add p.2 q.2)
        (sameOuterMultiplier_symm (θ.map_add p.1.1 q.1.1))⟩
    neg := fun p => ⟨(C.neg p.1.1, negMultiplier p.1.2), by
      have h0 : SameOuterMultiplier (addMultiplier (θ.lift (C.neg p.1.1)) (θ.lift p.1.1))
          (innerMultiplier K K.zero) := by
        have ha := sameOuterMultiplier_symm (θ.map_add (C.neg p.1.1) p.1.1)
        rw [C.add_comm (C.neg p.1.1) p.1.1, C.add_neg_cancel] at ha
        exact sameOuterMultiplier_trans ha θ.map_zero
      have hneg_lift : SameOuterMultiplier (negMultiplier (θ.lift p.1.1)) (θ.lift (C.neg p.1.1)) := by
        rcases h0 with ⟨k, hk⟩
        refine ⟨K.neg k, fun x => ?_⟩
        have h1 := hk x
        change K.add (K.add ((θ.lift (C.neg p.1.1)).toFun x) ((θ.lift p.1.1).toFun x))
            (K.neg (K.mul K.zero x)) = K.mul k x at h1
        rw [zero_mul K, neg_zero K, add_zero K] at h1
        have h2 := congrArg K.neg h1
        rw [neg_add K, ← neg_mul K] at h2
        change K.add (K.neg ((θ.lift p.1.1).toFun x)) (K.neg ((θ.lift (C.neg p.1.1)).toFun x)) =
          K.mul (K.neg k) x
        rw [K.add_comm, h2]
      exact sameOuterMultiplier_trans (sameOuterMultiplier_neg p.2) hneg_lift⟩
    mul := fun p q => ⟨(C.mul p.1.1 q.1.1, compMultiplier p.1.2 q.1.2),
      sameOuterMultiplier_trans (sameOuterMultiplier_comp p.2 q.2)
        (sameOuterMultiplier_symm (θ.map_mul p.1.1 q.1.1))⟩
    add_assoc := fun p q r => by
      apply Subtype.ext; apply Prod.ext
      · exact C.add_assoc p.1.1 q.1.1 r.1.1
      · apply multiplier_ext; intro x
        exact K.add_assoc (p.1.2.toFun x) (q.1.2.toFun x) (r.1.2.toFun x)
    add_comm := fun p q => by
      apply Subtype.ext; apply Prod.ext
      · exact C.add_comm p.1.1 q.1.1
      · apply multiplier_ext; intro x
        exact K.add_comm (p.1.2.toFun x) (q.1.2.toFun x)
    zero_add := fun p => by
      apply Subtype.ext; apply Prod.ext
      · exact C.zero_add p.1.1
      · apply multiplier_ext; intro x
        change K.add (K.mul K.zero x) (p.1.2.toFun x) = p.1.2.toFun x
        rw [zero_mul K, K.zero_add]
    add_neg_cancel := fun p => by
      apply Subtype.ext; apply Prod.ext
      · exact C.add_neg_cancel p.1.1
      · apply multiplier_ext; intro x
        change K.add (p.1.2.toFun x) (K.neg (p.1.2.toFun x)) = K.mul K.zero x
        rw [K.add_neg_cancel, zero_mul K]
    mul_assoc := fun p q r => by
      apply Subtype.ext; apply Prod.ext
      · exact C.mul_assoc p.1.1 q.1.1 r.1.1
      · apply multiplier_ext; intro x; rfl
    mul_comm := fun p q => by
      apply Subtype.ext; apply Prod.ext
      · exact C.mul_comm p.1.1 q.1.1
      · apply multiplier_ext; intro x
        exact multiplier_comm_of_faithful hfaith p.1.2 q.1.2 x
    one_mul := fun p => by
      apply Subtype.ext; apply Prod.ext
      · exact C.one_mul p.1.1
      · apply multiplier_ext; intro x; rfl
    left_distrib := fun p q r => by
      apply Subtype.ext; apply Prod.ext
      · exact C.left_distrib p.1.1 q.1.1 r.1.1
      · apply multiplier_ext; intro x
        exact p.1.2.map_add (q.1.2.toFun x) (r.1.2.toFun x)
  }
  φ := {
    toFun := fun k => ⟨(C.zero, innerMultiplier K k),
      sameOuterMultiplier_trans (sameOuterMultiplier_inner k K.zero)
        (sameOuterMultiplier_symm θ.map_zero)⟩
    map_zero := rfl
    map_add := fun k1 k2 => by
      apply Subtype.ext; apply Prod.ext
      · exact (C.zero_add C.zero).symm
      · apply multiplier_ext; intro x
        exact right_distrib K k1 k2 x
    map_mul := fun k1 k2 => by
      apply Subtype.ext; apply Prod.ext
      · exact (zero_mul C.toCommNonUnitalRing C.zero).symm
      · apply multiplier_ext; intro x
        exact K.mul_assoc k1 k2 x
  }
  ψ := {
    toFun := fun p => p.1.1
    map_zero := rfl
    map_one := rfl
    map_add := fun _ _ => rfl
    map_mul := fun _ _ => rfl
  }
  φ_inj := fun k1 k2 h => by
    have h2 : innerMultiplier K k1 = innerMultiplier K k2 :=
      congrArg (fun p : { q : C.Carrier × Multiplier K // SameOuterMultiplier q.2 (θ.lift q.1) } => p.1.2) h
    exact innerMultiplier_inj hfaith h2
  comp_zero := fun _ => rfl
  ker_sub_im := fun p hp => by
    rcases p with ⟨⟨c, m⟩, hm⟩
    change c = C.zero at hp
    subst hp
    have h0 := sameOuterMultiplier_trans hm θ.map_zero
    rcases h0 with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    apply Subtype.ext; apply Prod.ext
    · rfl
    · apply multiplier_ext; intro x
      have hx := hk x
      change K.add (m.toFun x) (K.neg (K.mul K.zero x)) = K.mul k x at hx
      rw [zero_mul K, neg_zero K, add_zero K] at hx
      exact hx.symm
  ψ_surj := fun c => ⟨⟨(c, θ.lift c), sameOuterMultiplier_refl (θ.lift c)⟩, rfl⟩

private lemma part2_faithful_multiplier :
    ∀ {K : CommNonUnitalRing} {C : CommUnitalRing},
       IsFaithful K → ∀ (θ : OuterMultiplierHom K C),
       ∃ E : RingExtension K C,
         (∀ r, ∃ m : Multiplier K,
            SameOuterMultiplier m (θ.lift (E.ψ.toFun r)) ∧
            ∀ k, E.φ.toFun (m.toFun k) = E.R.mul r (E.φ.toFun k)) ∧
         (∀ E' : RingExtension K C,
            (∀ r, ∃ m : Multiplier K,
               SameOuterMultiplier m (θ.lift (E'.ψ.toFun r)) ∧
               ∀ k, E'.φ.toFun (m.toFun k) = E'.R.mul r (E'.φ.toFun k)) →
            Nonempty (ExtIso E E')) := by
  intro K C hfaith θ
  let E := extOfMultiplier hfaith θ
  refine ⟨E, ?_, ?_⟩
  · intro r
    refine ⟨r.1.2, r.2, fun k => ?_⟩
    apply Subtype.ext; apply Prod.ext
    · exact (mul_zero C.toCommNonUnitalRing r.1.1).symm
    · apply multiplier_ext; intro x
      exact (r.1.2.map_mul_left k x).symm
  · intro E' hE'
    let mOf : E'.R.Carrier → Multiplier K := fun r' => Classical.choose (hE' r')
    have hmOf_same : ∀ r', SameOuterMultiplier (mOf r') (θ.lift (E'.ψ.toFun r')) :=
      fun r' => (Classical.choose_spec (hE' r')).1
    have hmOf_act : ∀ r' k, E'.φ.toFun ((mOf r').toFun k) = E'.R.mul r' (E'.φ.toFun k) :=
      fun r' k => (Classical.choose_spec (hE' r')).2 k
    let bwd : UnitalRingHom E'.R E.R := {
      toFun := fun r' => ⟨(E'.ψ.toFun r', mOf r'), hmOf_same r'⟩
      map_zero := by
        apply Subtype.ext; apply Prod.ext
        · exact E'.ψ.map_zero
        · apply multiplier_ext; intro x
          apply E'.φ_inj
          rw [hmOf_act, zero_mul E'.R.toCommNonUnitalRing]
          have hz : E.R.zero.1.2.toFun x = K.zero := zero_mul K x
          rw [hz, E'.φ.map_zero]
      map_one := by
        apply Subtype.ext; apply Prod.ext
        · exact E'.ψ.map_one
        · apply multiplier_ext; intro x
          apply E'.φ_inj
          rw [hmOf_act, E'.R.one_mul]
          rfl
      map_add := fun r1 r2 => by
        apply Subtype.ext; apply Prod.ext
        · exact E'.ψ.map_add r1 r2
        · apply multiplier_ext; intro x
          apply E'.φ_inj
          rw [hmOf_act, right_distrib E'.R.toCommNonUnitalRing, ← hmOf_act, ← hmOf_act,
              ← E'.φ.map_add]
          rfl
      map_mul := fun r1 r2 => by
        apply Subtype.ext; apply Prod.ext
        · exact E'.ψ.map_mul r1 r2
        · apply multiplier_ext; intro x
          apply E'.φ_inj
          rw [hmOf_act, E'.R.mul_assoc, ← hmOf_act r2 x, ← hmOf_act r1 ((mOf r2).toFun x)]
          rfl
    }
    have hbwd_φ : ∀ k, bwd.toFun (E'.φ.toFun k) = E.φ.toFun k := by
      intro k
      apply Subtype.ext; apply Prod.ext
      · exact E'.comp_zero k
      · apply multiplier_ext; intro x
        apply E'.φ_inj
        rw [hmOf_act, ← E'.φ.map_mul]
        rfl
    have hbwd_inj : ∀ r1 r2, bwd.toFun r1 = bwd.toFun r2 → r1 = r2 := by
      intro r1 r2 h
      have hψ : E'.ψ.toFun r1 = E'.ψ.toFun r2 :=
        congrArg (fun p : E.R.Carrier => p.1.1) h
      have hm : mOf r1 = mOf r2 :=
        congrArg (fun p : E.R.Carrier => p.1.2) h
      rcases ext_ker_diff E' hψ with ⟨k, hk⟩
      have hk0 : k = K.zero := by
        apply hfaith
        intro x
        apply E'.φ_inj
        rw [E'.φ.map_mul, hk, right_distrib E'.R.toCommNonUnitalRing,
            E'.R.mul_comm (E'.R.neg r2) (E'.φ.toFun x),
            mul_neg E'.R.toCommNonUnitalRing, E'.R.mul_comm (E'.φ.toFun x) r2,
            ← hmOf_act r1 x, ← hmOf_act r2 x, hm, E'.R.add_neg_cancel, E'.φ.map_zero]
      rw [hk0, E'.φ.map_zero] at hk
      exact ((sub_eq_zero_iff E'.R.toCommNonUnitalRing r1 r2).mp hk.symm)
    have hbwd_surj : ∀ p : E.R.Carrier, ∃ r' : E'.R.Carrier, bwd.toFun r' = p := by
      rintro ⟨⟨c, m⟩, hm⟩
      rcases E'.ψ_surj c with ⟨r0, hr0⟩
      have hm_diff : SameOuterMultiplier m (mOf r0) := by
        have h1 := hmOf_same r0
        rw [hr0] at h1
        exact sameOuterMultiplier_trans hm (sameOuterMultiplier_symm h1)
      rcases hm_diff with ⟨k, hk⟩
      refine ⟨E'.R.add r0 (E'.φ.toFun k), ?_⟩
      apply Subtype.ext; apply Prod.ext
      · change E'.ψ.toFun (E'.R.add r0 (E'.φ.toFun k)) = c
        rw [E'.ψ.map_add, E'.comp_zero, add_zero C.toCommNonUnitalRing, hr0]
      · apply multiplier_ext; intro x
        apply E'.φ_inj
        rw [hmOf_act, right_distrib E'.R.toCommNonUnitalRing, ← hmOf_act r0 x,
            ← E'.φ.map_mul, ← E'.φ.map_add]
        congr 1
        have hx := hk x
        exact (eq_add_of_sub_eq K hx).symm
    let fwdFun : E.R.Carrier → E'.R.Carrier := fun p => Classical.choose (hbwd_surj p)
    have hfwd_spec : ∀ p, bwd.toFun (fwdFun p) = p := fun p => Classical.choose_spec (hbwd_surj p)
    let fwd : UnitalRingHom E.R E'.R := {
      toFun := fwdFun
      map_zero := hbwd_inj _ _ (by rw [hfwd_spec, bwd.map_zero])
      map_one := hbwd_inj _ _ (by rw [hfwd_spec, bwd.map_one])
      map_add := fun p q => hbwd_inj _ _ (by rw [hfwd_spec, bwd.map_add, hfwd_spec, hfwd_spec])
      map_mul := fun p q => hbwd_inj _ _ (by rw [hfwd_spec, bwd.map_mul, hfwd_spec, hfwd_spec])
    }
    refine ⟨{
      fwd := fwd
      bwd := bwd
      left_inv := fun p => hfwd_spec p
      right_inv := fun r' => hbwd_inj _ _ (hfwd_spec (bwd.toFun r'))
      comm_φ := fun k => hbwd_inj _ _ (by rw [hfwd_spec, hbwd_φ])
      comm_ψ := fun p => by
        change (bwd.toFun (fwdFun p)).1.1 = p.1.1
        rw [hfwd_spec p]
    }⟩

-- ============================================================================
-- Section 5: Part 3 — Concrete Positive & Negative Witnesses
-- ============================================================================

private lemma part3a_witness :
    ∃ (Esplit EZ4 : RingExtension f2ZeroMult f2Unital)
      (cZ4 : HarrisonCocycle f2ZeroMult f2Unital f2ZeroCMod),
      EZ4.R = z4Unital ∧
      IsSplitExtension Esplit ∧
      IsCocycleExtension f2ZeroCMod cZ4 EZ4 ∧
      ¬ IsHarrisonCoboundary f2ZeroCMod cZ4 ∧
      ¬ IsSplitExtension EZ4 ∧
      ¬ Nonempty (ExtIso Esplit EZ4) := by
  let cZero : HarrisonCocycle f2ZeroMult f2Unital f2ZeroCMod := {
    α := fun _ _ => false
    β := fun _ _ => false
    α_comm := fun _ _ => rfl
    α_zero := fun _ => rfl
    α_assoc := fun _ _ _ => rfl
    β_comm := fun _ _ => rfl
    β_one := fun _ => rfl
    β_zero := fun _ => rfl
    β_assoc := fun x y z => by cases x <;> cases y <;> cases z <;> rfl
    distrib_compat := fun x y z => by cases x <;> cases y <;> cases z <;> rfl
  }
  let Esplit := extOfCocycle (fun _ _ => rfl) f2ZeroCMod cZero
  have hEsplit_coc : IsCocycleExtension f2ZeroCMod cZero Esplit :=
    extOfCocycle_isCocycle (fun _ _ => rfl) f2ZeroCMod cZero
  have hEsplit_split : IsSplitExtension Esplit := by
    apply (cocycle_split_iff_coboundary f2ZeroCMod cZero Esplit hEsplit_coc).mpr
    exact ⟨fun _ => false, rfl, rfl, fun _ _ => rfl,
      fun x y => by cases x <;> cases y <;> rfl⟩
  let EZ4 : RingExtension f2ZeroMult f2Unital := {
    R := z4Unital
    φ := {
      toFun := fun b => let bB : Bool := b; if bB then (2 : Fin 4) else (0 : Fin 4)
      map_zero := rfl
      map_add := fun x y => by cases x <;> cases y <;> rfl
      map_mul := fun x y => by cases x <;> cases y <;> rfl
    }
    ψ := {
      toFun := fun x => let xF : Fin 4 := x; (xF == (1 : Fin 4)) || (xF == (3 : Fin 4))
      map_zero := rfl
      map_one := rfl
      map_add := fun x y => by
        dsimp [z4Unital, f2Unital] at x y ⊢
        revert x y
        decide
      map_mul := fun x y => by
        dsimp [z4Unital, f2Unital] at x y ⊢
        revert x y
        decide
    }
    φ_inj := fun x y h => by cases x <;> cases y <;> first | rfl | cases h
    comp_zero := fun k => by cases k <;> rfl
    ker_sub_im := fun r hr => by
      dsimp [z4Unital, f2Unital] at r hr ⊢
      rcases r with ⟨r, hlt⟩
      have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · exact ⟨false, rfl⟩
      · cases hr
      · exact ⟨true, rfl⟩
      · cases hr
    ψ_surj := fun c => by
      cases c
      · exact ⟨(0 : Fin 4), rfl⟩
      · exact ⟨(1 : Fin 4), rfl⟩
  }
  let cZ4 : HarrisonCocycle f2ZeroMult f2Unital f2ZeroCMod := {
    α := fun x y => x && y
    β := fun _ _ => false
    α_comm := fun x y => by cases x <;> cases y <;> rfl
    α_zero := fun x => by cases x <;> rfl
    α_assoc := fun x y z => by cases x <;> cases y <;> cases z <;> rfl
    β_comm := fun x y => rfl
    β_one := fun x => rfl
    β_zero := fun x => rfl
    β_assoc := fun x y z => by cases x <;> cases y <;> cases z <;> rfl
    distrib_compat := fun x y z => by cases x <;> cases y <;> cases z <;> rfl
  }
  have hcZ4_coc : IsCocycleExtension f2ZeroCMod cZ4 EZ4 := by
    refine ⟨?_, ?_⟩
    · intro r k
      dsimp [EZ4, z4Unital, f2ZeroCMod, f2Unital] at r k ⊢
      have hcases : r = (0 : Fin 4) ∨ r = (1 : Fin 4) ∨ r = (2 : Fin 4) ∨ r = (3 : Fin 4) := by
        rcases r with ⟨n, hn⟩
        have h4 : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
        rcases h4 with rfl | rfl | rfl | rfl
        · exact Or.inl (Fin.ext rfl)
        · exact Or.inr (Or.inl (Fin.ext rfl))
        · exact Or.inr (Or.inr (Or.inl (Fin.ext rfl)))
        · exact Or.inr (Or.inr (Or.inr (Fin.ext rfl)))
      rcases hcases with rfl | rfl | rfl | rfl <;> cases k <;> decide
    · let s : ExtensionSection EZ4 := {
        sec := fun b => let bB : Bool := b; if bB then EZ4.R.one else EZ4.R.zero
        sec_zero := rfl
        sec_one := rfl
        sec_spec := fun x => by cases x <;> rfl
      }
      refine ⟨s, ?_, ?_⟩
      · intro x y
        dsimp [s, EZ4, z4Unital, f2Unital, cZ4]
        cases x <;> cases y <;> decide
      · intro x y
        dsimp [s, EZ4, z4Unital, f2Unital, cZ4]
        cases x <;> cases y <;> decide
  have hnot_cob : ¬ IsHarrisonCoboundary f2ZeroCMod cZ4 := by
    rintro ⟨h, hh0, hh1, hhα, _⟩
    have h1 := hhα true true
    change true = xor (h false) (xor (h true) (h true)) at h1
    change h false = false at hh0
    change h true = false at hh1
    rw [hh0, hh1] at h1
    exact Bool.noConfusion h1
  have hnot_split : ¬ IsSplitExtension EZ4 := by
    intro hs
    exact hnot_cob ((cocycle_split_iff_coboundary f2ZeroCMod cZ4 EZ4 hcZ4_coc).mp hs)
  have hnot_iso : ¬ Nonempty (ExtIso Esplit EZ4) := by
    rintro ⟨e⟩
    rcases hEsplit_split with ⟨σ, hσ⟩
    apply hnot_split
    refine ⟨{
      toFun := fun x => e.fwd.toFun (σ.toFun x)
      map_zero := by rw [σ.map_zero, e.fwd.map_zero]
      map_one := by rw [σ.map_one, e.fwd.map_one]
      map_add := fun x y => by rw [σ.map_add, e.fwd.map_add]
      map_mul := fun x y => by rw [σ.map_mul, e.fwd.map_mul]
    }, fun x => ?_⟩
    rw [e.comm_ψ, hσ]
  exact ⟨Esplit, EZ4, cZ4, rfl, hEsplit_split, hcZ4_coc, hnot_cob, hnot_split, hnot_iso⟩

private lemma part3b_witness :
    IsFaithful twoZRing ∧
    ∃ (E2Z : RingExtension twoZRing f2Unital)
      (θ : OuterMultiplierHom twoZRing f2Unital),
      E2Z.R = intUnital ∧
      (∀ r, ∃ m : Multiplier twoZRing,
         SameOuterMultiplier m (θ.lift (E2Z.ψ.toFun r)) ∧
         ∀ k, E2Z.φ.toFun (m.toFun k) = E2Z.R.mul r (E2Z.φ.toFun k)) := by
  have hfaith : IsFaithful twoZRing := by
    intro a ha
    let aI : Int := a
    have h1 := ha (1 : Int)
    change (2 : Int) * aI * (1 : Int) = (0 : Int) at h1
    show aI = (0 : Int)
    omega
  let ψFun : Int → Bool := fun r => decide (r % 2 = 1)
  have hψ_add : ∀ x y : Int, ψFun (x + y) = xor (ψFun x) (ψFun y) := by
    intro x y
    simp only [ψFun]
    have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
    have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
    rcases hx with hx | hx <;> rcases hy with hy | hy <;>
      simp [Int.add_emod, hx, hy]
  have hψ_mul : ∀ x y : Int, ψFun (x * y) = (ψFun x && ψFun y) := by
    intro x y
    simp only [ψFun]
    have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
    have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
    rcases hx with hx | hx <;> rcases hy with hy | hy <;>
      simp [Int.mul_emod, hx, hy]
  let E2Z : RingExtension twoZRing f2Unital := {
    R := intUnital
    φ := {
      toFun := fun k => let kI : Int := k; (2 : Int) * kI
      map_zero := rfl
      map_add := fun x y => by
        let xI : Int := x
        let yI : Int := y
        show (2 : Int) * (xI + yI) = (2 : Int) * xI + (2 : Int) * yI
        omega
      map_mul := fun x y => by
        let xI : Int := x
        let yI : Int := y
        show (2 : Int) * (2 * xI * yI) = ((2 : Int) * xI) * ((2 : Int) * yI)
        rw [Int.mul_comm (2 * xI) yI, ← Int.mul_assoc 2 yI (2 * xI),
            Int.mul_comm (2 * yI) (2 * xI)]
    }
    ψ := {
      toFun := ψFun
      map_zero := rfl
      map_one := rfl
      map_add := hψ_add
      map_mul := hψ_mul
    }
    φ_inj := fun x y h => by
      let xI : Int := x
      let yI : Int := y
      change 2 * xI = 2 * yI at h
      show xI = yI
      omega
    comp_zero := fun k => by
      let kI : Int := k
      show decide ((2 * kI) % 2 = 1) = false
      have h : (2 * kI) % 2 = 0 := by omega
      simp [h]
    ker_sub_im := fun r hr => by
      let rI : Int := r
      refine ⟨(rI / 2 : Int), ?_⟩
      change decide (rI % 2 = 1) = false at hr
      have hmod : rI % 2 ≠ 1 := by
        intro hc
        simp [hc] at hr
      show 2 * (rI / 2) = rI
      omega
    ψ_surj := fun b => by
      cases b
      · exact ⟨(0 : Int), rfl⟩
      · exact ⟨(1 : Int), rfl⟩
  }
  let θ : OuterMultiplierHom twoZRing f2Unital := {
    lift := fun b => let bB : Bool := b; if bB then idMultiplier twoZRing else innerMultiplier twoZRing (0 : Int)
    map_zero := sameOuterMultiplier_refl (innerMultiplier twoZRing (0 : Int))
    map_one := sameOuterMultiplier_refl (idMultiplier twoZRing)
    map_add := fun x y => by
      cases x <;> cases y
      · exact ⟨(0 : Int), fun k => by
          dsimp [f2Unital, twoZRing, idMultiplier, innerMultiplier, addMultiplier]
          omega⟩
      · exact ⟨(0 : Int), fun k => by
          dsimp [f2Unital, twoZRing, idMultiplier, innerMultiplier, addMultiplier]
          omega⟩
      · exact ⟨(0 : Int), fun k => by
          dsimp [f2Unital, twoZRing, idMultiplier, innerMultiplier, addMultiplier]
          omega⟩
      · exact ⟨(-1 : Int), fun k => by
          dsimp [f2Unital, twoZRing, idMultiplier, innerMultiplier, addMultiplier]
          omega⟩
    map_mul := fun x y => by
      cases x <;> cases y <;> exact ⟨(0 : Int), fun k => by
        dsimp [f2Unital, twoZRing, idMultiplier, innerMultiplier, compMultiplier]
        omega⟩
  }
  refine ⟨hfaith, E2Z, θ, rfl, fun r => ?_⟩
  let rInt : Int := r
  let m : Multiplier twoZRing := {
    toFun := fun x => let xI : Int := x; rInt * xI
    map_add := fun x y => by
      let xI : Int := x
      let yI : Int := y
      change rInt * (xI + yI) = rInt * xI + rInt * yI
      exact Int.mul_add rInt xI yI
    map_mul_left := fun x y => by
      let xI : Int := x
      let yI : Int := y
      change rInt * ((2 : Int) * xI * yI) = (2 : Int) * (rInt * xI) * yI
      rw [← Int.mul_assoc rInt (2 * xI) yI, ← Int.mul_assoc rInt 2 xI, Int.mul_comm rInt 2,
          Int.mul_assoc 2 rInt xI]
  }
  refine ⟨m, ?_, fun k => ?_⟩
  · by_cases hr : rInt % 2 = 1
    · have hψ : E2Z.ψ.toFun r = true := by
        dsimp [E2Z, ψFun]
        exact decide_eq_true hr
      rw [hψ]
      refine ⟨((rInt - 1) / 2 : Int), fun x => ?_⟩
      let xI : Int := x
      dsimp [twoZRing, θ, idMultiplier, m]
      have hdiv : (2 : Int) * ((rInt - 1) / 2) = rInt - 1 := by omega
      rw [hdiv]
      calc rInt * xI + (-xI) = (rInt + (-1)) * xI := by
            rw [Int.add_mul, Int.neg_mul, Int.one_mul]
        _ = (rInt - 1) * xI := rfl
    · have hψ : E2Z.ψ.toFun r = false := by
        dsimp [E2Z, ψFun]
        exact decide_eq_false hr
      rw [hψ]
      refine ⟨(rInt / 2 : Int), fun x => ?_⟩
      let xI : Int := x
      dsimp [twoZRing, θ, innerMultiplier, m]
      have hdiv : (2 : Int) * (rInt / 2) = rInt := by omega
      rw [hdiv]
      omega
  · let kI : Int := k
    change (2 : Int) * (rInt * kI) = rInt * ((2 : Int) * kI)
    rw [← Int.mul_assoc 2 rInt kI, Int.mul_comm 2 rInt, Int.mul_assoc rInt 2 kI]

private lemma part3c_witness :
    ¬ Nonempty (RingExtension twoZRing f3Unital) := by
  rintro ⟨E⟩
  let three : E.R.Carrier := E.R.add E.R.one (E.R.add E.R.one E.R.one)
  have hψ3 : E.ψ.toFun three = f3Unital.zero := by
    change E.ψ.toFun (E.R.add E.R.one (E.R.add E.R.one E.R.one)) = f3Unital.zero
    rw [E.ψ.map_add, E.ψ.map_add, E.ψ.map_one]
    rfl
  rcases E.ker_sub_im three hψ3 with ⟨k0, hk0⟩
  let oneK : twoZRing.Carrier := (1 : Int)
  let threeK : twoZRing.Carrier := twoZRing.add oneK (twoZRing.add oneK oneK)
  have h1 : E.R.mul (E.φ.toFun oneK) three = E.φ.toFun threeK := by
    change E.R.mul (E.φ.toFun oneK) (E.R.add E.R.one (E.R.add E.R.one E.R.one)) =
      E.φ.toFun (twoZRing.add oneK (twoZRing.add oneK oneK))
    rw [E.R.left_distrib, E.R.left_distrib, E.R.mul_comm (E.φ.toFun oneK) E.R.one, E.R.one_mul,
        E.φ.map_add, E.φ.map_add]
  have h2 : E.R.mul (E.φ.toFun oneK) three = E.φ.toFun (twoZRing.mul oneK k0) := by
    rw [← hk0, ← E.φ.map_mul]
  have h3 : threeK = twoZRing.mul oneK k0 := E.φ_inj threeK (twoZRing.mul oneK k0) (h1.symm.trans h2)
  let k0I : Int := k0
  have h4 : (3 : Int) = 2 * 1 * k0I := h3
  omega

end OMA.P_mo_334985

theorem OMA.solution : type_of% @OMA.S_mo_334985.main := by
  refine ⟨OMA.P_mo_334985.part1a_proof, ?_,
    OMA.P_mo_334985.cocycle_iso_iff_cohomologous,
    OMA.P_mo_334985.cocycle_split_iff_coboundary,
    OMA.P_mo_334985.part2_faithful_multiplier,
    OMA.P_mo_334985.part3a_witness,
    OMA.P_mo_334985.part3b_witness,
    OMA.P_mo_334985.part3c_witness⟩
  intro K C hsq M c
  exact ⟨OMA.P_mo_334985.extOfCocycle hsq M c,
    OMA.P_mo_334985.extOfCocycle_isCocycle hsq M c⟩
