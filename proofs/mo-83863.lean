import OMAStatements.S_mo_83863
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_83863

theorem m2_assoc {R : Type*} [CommRing R] (A B C : R × R × R × R) :
    mat2Mul (mat2Mul A B) C = mat2Mul A (mat2Mul B C) := by
  obtain ⟨a, b, c, d⟩ := A
  obtain ⟨e, f, g, h⟩ := B
  obtain ⟨i, j, k, l⟩ := C
  simp only [mat2Mul, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem m2_one_mul {R : Type*} [CommRing R] (A : R × R × R × R) :
    mat2Mul (1, 0, 0, 1) A = A := by
  obtain ⟨a, b, c, d⟩ := A
  simp only [mat2Mul, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem m2_mul_one {R : Type*} [CommRing R] (A : R × R × R × R) :
    mat2Mul A (1, 0, 0, 1) = A := by
  obtain ⟨a, b, c, d⟩ := A
  simp only [mat2Mul, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem m2_trace_comm {R : Type*} [CommRing R] (A B : R × R × R × R) :
    mat2Trace (mat2Mul A B) = mat2Trace (mat2Mul B A) := by
  obtain ⟨a, b, c, d⟩ := A
  obtain ⟨e, f, g, h⟩ := B
  simp only [mat2Mul, mat2Trace]
  ring

theorem m2_det_mul {R : Type*} [CommRing R] (A B : R × R × R × R) :
    mat2Det (mat2Mul A B) = mat2Det A * mat2Det B := by
  obtain ⟨a, b, c, d⟩ := A
  obtain ⟨e, f, g, h⟩ := B
  simp only [mat2Mul, mat2Det]
  ring

theorem m2_det_one {R : Type*} [CommRing R] : mat2Det ((1, 0, 0, 1) : R × R × R × R) = 1 := by
  simp [mat2Det]

theorem part1 {R : Type*} [CommRing R] (f g : R) :
      let e1 : R × R × R × R := (1, 0, 0, 0)
      let ei : R × R × R × R := (0, 1, 0, 0)
      let ej : R × R × R × R := (0, 0, 1, 0)
      let ek : R × R × R × R := (0, 0, 0, 1)
      (∀ x y z, quatMul f g (quatMul f g x y) z = quatMul f g x (quatMul f g y z)) ∧
      (quatMul f g ei ei = (f, 0, 0, 0) ∧
       quatMul f g ej ej = (g, 0, 0, 0) ∧
       quatMul f g ei ej = ek ∧
       quatMul f g ej ei = (0, 0, 0, -1) ∧
       quatMul f g ek ek = (-(f * g), 0, 0, 0)) ∧
      (∀ x y, quatConj (quatMul f g x y) = quatMul f g (quatConj y) (quatConj x)) ∧
      (∀ x,
        let x2 := quatMul f g x x
        let tr := quatTrace x
        let nr := quatNorm f g x
        (x2.1 - tr * x.1 + nr, x2.2.1 - tr * x.2.1,
         x2.2.2.1 - tr * x.2.2.1, x2.2.2.2 - tr * x.2.2.2) = (0, 0, 0, 0)) ∧
      (∀ x y, quatNorm f g (quatMul f g x y) = quatNorm f g x * quatNorm f g y) ∧
      (quatTrace (quatMul f g e1 e1) * quatTrace (quatMul f g ei ei) *
       quatTrace (quatMul f g ej ej) * quatTrace (quatMul f g ek ek) = -16 * f ^ 2 * g ^ 2) := by
  intro e1 ei ej ek
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ ⟨c0, c1, c2, c3⟩
    simp only [quatMul, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩
  · simp only [ei, ej, ek, quatMul, Prod.mk.injEq]
    refine ⟨⟨by ring, by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring, by ring⟩,
      ⟨by ring, by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring, by ring⟩,
      ⟨by ring, by ring, by ring, by ring⟩⟩
  · rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩
    simp only [quatMul, quatConj, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩
  · rintro ⟨a0, a1, a2, a3⟩
    simp only [quatMul, quatTrace, quatNorm, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩
  · rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩
    simp only [quatMul, quatNorm]
    ring
  · simp only [e1, ei, ej, ek, quatMul, quatTrace]
    ring

theorem part2 {R : Type*} [CommRing R] (u v g : R) :
      (-16 * (v ^ 3 - u ^ 5) ^ 2 * g ^ 2 =
        quatTrace (quatMul (v ^ 3 - u ^ 5) g (1, 0, 0, 0) (1, 0, 0, 0)) *
        quatTrace (quatMul (v ^ 3 - u ^ 5) g (0, 1, 0, 0) (0, 1, 0, 0)) *
        quatTrace (quatMul (v ^ 3 - u ^ 5) g (0, 0, 1, 0) (0, 0, 1, 0)) *
        quatTrace (quatMul (v ^ 3 - u ^ 5) g (0, 0, 0, 1) (0, 0, 0, 1))) ∧
      (-16 * (u - v) ^ 2 * (u + v) ^ 2 * (u ^ 2 + v ^ 2) ^ 2 * g ^ 2 =
        quatTrace (quatMul (u ^ 4 - v ^ 4) g (1, 0, 0, 0) (1, 0, 0, 0)) *
        quatTrace (quatMul (u ^ 4 - v ^ 4) g (0, 1, 0, 0) (0, 1, 0, 0)) *
        quatTrace (quatMul (u ^ 4 - v ^ 4) g (0, 0, 1, 0) (0, 0, 1, 0)) *
        quatTrace (quatMul (u ^ 4 - v ^ 4) g (0, 0, 0, 1) (0, 0, 0, 1))) := by
  simp only [quatMul, quatTrace]
  constructor <;> ring

theorem part3 {R : Type*} [CommRing R] (f s : R) :
      splitHom f s (1, 0, 0, 0) = (1, 0, 0, 1) ∧
      (∀ x y, splitHom f s (quatMul f (s ^ 2) x y) =
        mat2Mul (splitHom f s x) (splitHom f s y)) ∧
      (∀ x, mat2Trace (splitHom f s x) = quatTrace x) ∧
      (∀ x, mat2Det (splitHom f s x) = quatNorm f (s ^ 2) x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [splitHom, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩
  · rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩
    simp only [quatMul, splitHom, mat2Mul, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩
  · rintro ⟨a0, a1, a2, a3⟩
    simp only [splitHom, mat2Trace, quatTrace]
    ring
  · rintro ⟨a0, a1, a2, a3⟩
    simp only [splitHom, mat2Det, quatNorm]
    ring

theorem part4 {R : Type*} [CommRing R] (P P_inv : R × R × R × R) (φ : R → R) :
      mat2Mul P P_inv = (1, 0, 0, 1) →
      mat2Mul P_inv P = (1, 0, 0, 1) →
      φ 1 = 1 →
      (∀ a b, φ (a + b) = φ a + φ b) →
      (∀ a b, φ (a * b) = φ a * φ b) →
      twistedConj P P_inv φ (1, 0, 0, 1) = (1, 0, 0, 1) ∧
      (∀ M N, twistedConj P P_inv φ M = M → twistedConj P P_inv φ N = N →
        twistedConj P P_inv φ (mat2Mul M N) = mat2Mul M N ∧
        twistedConj P P_inv φ (M.1 + N.1, M.2.1 + N.2.1, M.2.2.1 + N.2.2.1, M.2.2.2 + N.2.2.2) =
          (M.1 + N.1, M.2.1 + N.2.1, M.2.2.1 + N.2.2.1, M.2.2.2 + N.2.2.2)) ∧
      (∀ M, twistedConj P P_inv φ M = M →
        φ (mat2Trace M) = mat2Trace M ∧ φ (mat2Det M) = mat2Det M) := by
  intro hPQ hQP h1 hadd hmul
  have h0 : φ 0 = 0 := by
    have := hadd 0 0
    simp only [add_zero] at this
    linear_combination -this
  have hsub : ∀ a b, φ (a - b) = φ a - φ b := by
    intro a b
    have := hadd (a - b) b
    simp only [sub_add_cancel] at this
    linear_combination -this
  -- the entrywise map
  let Φ : R × R × R × R → R × R × R × R := fun M => (φ M.1, φ M.2.1, φ M.2.2.1, φ M.2.2.2)
  have hT : ∀ M, twistedConj P P_inv φ M = mat2Mul (mat2Mul P (Φ M)) P_inv := fun M => rfl
  have hΦmul : ∀ M N, Φ (mat2Mul M N) = mat2Mul (Φ M) (Φ N) := by
    rintro ⟨a, b, c, d⟩ ⟨e, f, g, h⟩
    simp only [Φ, mat2Mul, hadd, hmul]
  have hΦadd : ∀ M N : R × R × R × R,
      Φ (M.1 + N.1, M.2.1 + N.2.1, M.2.2.1 + N.2.2.1, M.2.2.2 + N.2.2.2) =
      ((Φ M).1 + (Φ N).1, (Φ M).2.1 + (Φ N).2.1, (Φ M).2.2.1 + (Φ N).2.2.1,
        (Φ M).2.2.2 + (Φ N).2.2.2) := by
    rintro ⟨a, b, c, d⟩ ⟨e, f, g, h⟩
    simp only [Φ, hadd]
  have hconjadd : ∀ M N : R × R × R × R,
      mat2Mul (mat2Mul P (M.1 + N.1, M.2.1 + N.2.1, M.2.2.1 + N.2.2.1, M.2.2.2 + N.2.2.2)) P_inv
      = ((mat2Mul (mat2Mul P M) P_inv).1 + (mat2Mul (mat2Mul P N) P_inv).1,
         (mat2Mul (mat2Mul P M) P_inv).2.1 + (mat2Mul (mat2Mul P N) P_inv).2.1,
         (mat2Mul (mat2Mul P M) P_inv).2.2.1 + (mat2Mul (mat2Mul P N) P_inv).2.2.1,
         (mat2Mul (mat2Mul P M) P_inv).2.2.2 + (mat2Mul (mat2Mul P N) P_inv).2.2.2) := by
    obtain ⟨p1, p2, p3, p4⟩ := P
    obtain ⟨q1, q2, q3, q4⟩ := P_inv
    rintro ⟨a, b, c, d⟩ ⟨e, f, g, h⟩
    simp only [mat2Mul, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩
  have hQPX : ∀ X, mat2Mul P_inv (mat2Mul P X) = X := by
    intro X; rw [← m2_assoc, hQP, m2_one_mul]
  -- invariance gives Φ M = P_inv * M * P
  have hinv : ∀ M, twistedConj P P_inv φ M = M → Φ M = mat2Mul (mat2Mul P_inv M) P := by
    intro M hM
    rw [hT] at hM
    conv_rhs => rw [← hM]
    simp only [m2_assoc, hQPX, hQP, m2_mul_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [hT]
    have : Φ (1, 0, 0, 1) = (1, 0, 0, 1) := by simp only [Φ, h0, h1]
    rw [this, m2_mul_one, hPQ]
  · intro M N hM hN
    refine ⟨?_, ?_⟩
    · rw [hT, hΦmul]
      rw [hT] at hM hN
      conv_rhs => rw [← hM, ← hN]
      simp only [m2_assoc, hQPX]
    · rw [hT, hΦadd, hconjadd, ← hT, ← hT, hM, hN]
  · intro M hM
    have hM' := hinv M hM
    obtain ⟨a, b, c, d⟩ := M
    constructor
    · have e1 : φ (mat2Trace (a, b, c, d)) = mat2Trace (Φ (a, b, c, d)) := by
        simp only [mat2Trace, Φ, hadd]
      rw [e1, hM', m2_trace_comm, ← m2_assoc, hPQ, m2_one_mul]
    · have e1 : φ (mat2Det (a, b, c, d)) = mat2Det (Φ (a, b, c, d)) := by
        simp only [mat2Det, Φ, hsub, hmul]
      rw [e1, hM', m2_det_mul, m2_det_mul]
      have := congrArg mat2Det hQP
      rw [m2_det_mul, m2_det_one] at this
      linear_combination (mat2Det (a, b, c, d)) * this

theorem part5 {R : Type*} [CommRing R] (σ : R → R) :
      σ 1 = 1 →
      (∀ a b, σ (a + b) = σ a + σ b) →
      (∀ a b, σ (a * b) = σ a * σ b) →
      (∀ M : R × R × R × R,
        twistedConj (1, 0, 0, -1) (1, 0, 0, -1) σ M = M ↔
          σ M.1 = M.1 ∧ σ M.2.1 = -M.2.1 ∧ σ M.2.2.1 = -M.2.2.1 ∧ σ M.2.2.2 = M.2.2.2) ∧
      (∀ (y f : R), σ y = -y → y ^ 2 = f →
        (∀ x w z, ramOrderMul f (ramOrderMul f x w) z = ramOrderMul f x (ramOrderMul f w z)) ∧
        (∀ x w : R × R × R × R,
          let emb (t : R × R × R × R) : R × R × R × R := (t.1, y * t.2.1, y * t.2.2.1, t.2.2.2)
          mat2Mul (emb x) (emb w) = emb (ramOrderMul f x w) ∧
          mat2Det (emb x) = x.1 * x.2.2.2 - f * x.2.1 * x.2.2.1 ∧
          (σ x.1 = x.1 → σ x.2.1 = x.2.1 → σ x.2.2.1 = x.2.2.1 → σ x.2.2.2 = x.2.2.2 →
            twistedConj (1, 0, 0, -1) (1, 0, 0, -1) σ (emb x) = emb x))) := by
  intro h1 hadd hmul
  have hT : ∀ a b c d : R, twistedConj (1, 0, 0, -1) (1, 0, 0, -1) σ (a, b, c, d) =
      (σ a, -σ b, -σ c, σ d) := by
    intro a b c d
    simp only [twistedConj, mat2Mul, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, c, d⟩
    rw [hT]
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, ?_, ?_, h4⟩
      · linear_combination -h2
      · linear_combination -h3
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, ?_, ?_, h4⟩
      · linear_combination -h2
      · linear_combination -h3
  · intro y f hy hyf
    refine ⟨?_, ?_⟩
    · rintro ⟨a, b, c, d⟩ ⟨e, f', g, h⟩ ⟨i, j, k, l⟩
      simp only [ramOrderMul, Prod.mk.injEq]
      refine ⟨by ring, by ring, by ring, by ring⟩
    · rintro ⟨a, b, c, d⟩ ⟨e, f', g, h⟩
      refine ⟨?_, ?_, ?_⟩
      · simp only [ramOrderMul, mat2Mul, Prod.mk.injEq]
        refine ⟨?_, by ring, by ring, ?_⟩
        · rw [← hyf]; ring
        · rw [← hyf]; ring
      · simp only [mat2Det]
        rw [← hyf]; ring
      · intro ha hb hc hd
        simp only
        rw [hT, hmul, hmul, hy, ha, hb, hc, hd]
        simp only [Prod.mk.injEq]
        refine ⟨trivial, by ring, by ring, trivial⟩

end OMA.S_mo_83863

open OMA.S_mo_83863 in
theorem OMA.solution : type_of% @OMA.S_mo_83863.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ f g
    exact part1 f g
  · intro R _ u v g
    exact part2 u v g
  · intro R _ f s
    exact part3 f s
  · intro R _ P P_inv φ
    exact part4 P P_inv φ
  · intro R _ σ
    exact part5 σ
