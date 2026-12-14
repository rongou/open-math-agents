import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R2
import Mathlib

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-astra)

/-!
A similarity into a four-fold Pfister form sends the first basis vector to a vector
of nonzero norm. Write the Pfister form as two copies of an octonion norm. Octonion
multiplication normalizes this vector, so the other eight basis vectors must lie
in the fifteen-dimensional pure subform. Their Gram matrix is prescribed over
the function field of the quadric.
-/

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R2_H3_R1

variable {K I : Type} [Field K] [Fintype I]

/-- Generalized octonion multiplication and its conjugate compose the three-fold
Pfister norm and are adjoint for its diagonal pairing. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F] (a b c : F),
    let w : Fin 8 → F := ![1, a, b, a*b, c, a*c, b*c, a*b*c]
    let B (x y : Fin 8 → F) := ∑ i, w i * x i * y i
    let e : Fin 8 → F := Pi.single 0 1
    ∀ z : Fin 8 → F, ∃ l r : (Fin 8 → F) →ₗ[F] (Fin 8 → F),
      l e = z ∧ r z = B z z • e ∧
      (∀ x, B (l x) (l x) = B z z * B x x) ∧
      (∀ x, B (r x) (r x) = B z z * B x x) ∧
      ∀ x y, B x (r y) = B (l x) y

/-- A vector of nonzero norm in the double of a composition form can be sent to
the distinguished unit by a similarity. Its multiplier is the inverse norm. -/
def H2 : Prop :=
  ∀ (F J : Type) [Field F] [Fintype J] (w e : J → F),
    let B (x y : J → F) := ∑ i, w i * x i * y i
    let D (t : F) (x : (J → F) × (J → F)) := B x.1 x.1 + t * B x.2 x.2
    (∀ z : J → F, ∃ l r : (J → F) →ₗ[F] (J → F),
      l e = z ∧ r z = B z z • e ∧
      (∀ x, B (l x) (l x) = B z z * B x x) ∧
      (∀ x, B (r x) (r x) = B z z * B x x) ∧
      ∀ x y, B x (r y) = B (l x) y) →
    ∀ t : F, t ≠ 0 → ∀ v, D t v ≠ 0 →
      ∃ g : ((J → F) × (J → F)) →ₗ[F] ((J → F) × (J → F)),
        g v = (e, 0) ∧ ∀ x, D t v * D t (g x) = D t x

/-- Over the quadric function field, rule out an eight-vector frame in the pure
part of a four-fold Pfister form. Its Gram matrix, scaled by the first coefficient
of the nine-form, must be diagonal with the other eight coefficients. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NeZero (2 : K)] (a : Fin 9 → K),
    (∀ i : Fin 9, a i ≠ 0) →
    (∀ x : Fin 9 → K, (∑ i : Fin 9, a i * x i ^ 2) = 0 → x = 0) →
    (∀ (c : K), c ≠ 0 → ∀ (u : Fin 4 → K), (∀ j : Fin 4, u j ≠ 0) →
      ∀ (T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K)),
        ¬ ∀ x : Fin 9 → K,
          (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i : Fin 9, a i * x i ^ 2) →
    (∀ p q : K, p ≠ 0 → q ≠ 0 →
      IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
        Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q))) →
    ∀ (b : Fin 10 → K), (∀ y : Fin 10 → K, (∑ j : Fin 10, b j * y j ^ 2) = 0 → y = 0) →
      let R := MvPolynomial (Fin 8) K
      let L := FractionRing R
      let δ : L := - algebraMap K L (b 8)⁻¹ *
        (algebraMap K L (b 9) +
          ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
            (algebraMap R L (MvPolynomial.X k)) ^ 2)
      let Q := QuadraticAlgebra L δ 0
      ∀ (u : Fin 4 → Q), (∀ j, u j ≠ 0) →
        let w : Fin 8 → Q := ![1, u 1, u 2, u 1*u 2, u 3, u 1*u 3, u 2*u 3, u 1*u 2*u 3]
        let B (x y : Fin 8 → Q) := ∑ k, w k * x k * y k
        ∀ V : Fin 8 → ((Fin 8 → Q) × (Fin 8 → Q)), (∀ i, (V i).1 0 = 0) →
          ¬ ∀ i j, algebraMap K Q (a 0) *
            (B (V i).1 (V j).1 + u 0 * B (V i).2 (V j).2) =
              if i = j then algebraMap K Q (a i.succ) else 0
section

private lemma diag_polar (w x y : I → K) :
    (∑ i, w i * (x + y) i * (x + y) i) =
      (∑ i, w i * x i * x i) + 2 * (∑ i, w i * x i * y i) + ∑ i, w i * y i * y i := by
  simp only [Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma basis_dot (a : Fin 9 → K) (i j : Fin 9) :
    (∑ k, a k * (Pi.single i (1 : K) : Fin 9 → K) k * (Pi.single j (1 : K) : Fin 9 → K) k) =
      if i = j then a i else 0 := by
  classical
  by_cases h : i = j
  · subst j
    simp [Pi.single_apply, mul_ite]
  · simp [Pi.single_apply, mul_ite, h, Ne.symm h]

/-- Separate the Boolean coordinates of the four-fold Pfister form into two
octets. The first Boolean slot supplies the scalar on the second summand. -/
private lemma split_norm (u : Fin 4 → K) :
    let w : Fin 8 → K := ![1, u 1, u 2, u 1*u 2, u 3, u 1*u 3, u 2*u 3, u 1*u 2*u 3]
    let B (x y : Fin 8 → K) := ∑ i, w i * x i * y i
    ∃ halves : ((Fin 4 → Bool) → K) →ₗ[K] ((Fin 8 → K) × (Fin 8 → K)),
      ∀ y, B (halves y).1 (halves y).1 + u 0 * B (halves y).2 (halves y).2 =
        ∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * y s ^ 2 := by
  dsimp only
  let w : Fin 8 → K := ![1, u 1, u 2, u 1*u 2, u 3, u 1*u 3, u 2*u 3, u 1*u 2*u 3]
  let bits (p : Bool × Fin 8) : Fin 4 → Bool :=
    Fin.cons p.1 (![![false, false, false],
      ![true, false, false],
      ![false, true, false],
      ![true, true, false],
      ![false, false, true],
      ![true, false, true],
      ![false, true, true],
      ![true, true, true]] p.2)
  let E : (Bool × Fin 8) ≃ (Fin 4 → Bool) := Equiv.ofBijective bits (by decide +kernel)
  have weight (s : Bool) (i : Fin 8) : (∏ j, if bits (s,i) j then u j else 1) =
      (if s then u 0 else 1) * w i := by
    cases s <;> fin_cases i <;> simp [bits, w, Fin.prod_univ_four] <;> ring
  refine ⟨(LinearMap.funLeft K K (fun i => bits (false,i))).prod
    (LinearMap.funLeft K K (fun i => bits (true,i))), ?_⟩
  intro y
  let f (s : Fin 4 → Bool) := (∏ j, if s j then u j else 1) * y s ^ 2
  rw [← E.sum_comp f]
  change (∑ i, w i * y (bits (false,i)) * y (bits (false,i))) +
    u 0 * (∑ i, w i * y (bits (true,i)) * y (bits (true,i))) =
    ∑ p : Bool × Fin 8, (∏ j, if bits p j then u j else 1) * y (bits p) ^ 2
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp [weight, pow_two, Finset.mul_sum, mul_assoc, add_comm]

/-- Normalize the image of the first basis vector, then polarize the isometry
on the remaining basis vectors. Orthogonality to the unit kills one coordinate. -/
private theorem pure_frame (hcomp : H1) (hnorm : H2) [NeZero (2 : K)]
    (a : Fin 9 → K) (ha : a 0 ≠ 0) (c : K) (hc : c ≠ 0)
    (u : Fin 4 → K) (ht : u 0 ≠ 0)
    (T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K))
    (hT : ∀ x, (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s)^2) =
      c * ∑ i, a i * x i^2) :
    let w : Fin 8 → K := ![1, u 1, u 2, u 1*u 2, u 3, u 1*u 3, u 2*u 3, u 1*u 2*u 3]
    let B (x y : Fin 8 → K) := ∑ i, w i * x i * y i
    ∃ V : Fin 8 → ((Fin 8 → K) × (Fin 8 → K)),
      (∀ i, (V i).1 0 = 0) ∧ ∀ i j, a 0 *
        (B (V i).1 (V j).1 + u 0 * B (V i).2 (V j).2) =
          if i = j then a i.succ else 0 := by
  dsimp only
  let w : Fin 8 → K := ![1, u 1, u 2, u 1*u 2, u 3, u 1*u 3, u 2*u 3, u 1*u 2*u 3]
  let dot {n : ℕ} (k x y : Fin n → K) := ∑ i, k i * x i * y i
  let B (v v' : (Fin 8 → K) × (Fin 8 → K)) :=
    dot w v.1 v'.1 + u 0 * dot w v.2 v'.2
  obtain ⟨halves, split⟩ := split_norm u
  let A := halves.comp T
  have hA (x : Fin 9 → K) : B (A x) (A x) = c * dot a x x := by
    exact (split (T x)).trans ((hT x).trans (by simp only [dot, pow_two, mul_assoc]))
  let e (i : Fin 9) : Fin 9 → K := Pi.single i 1
  have h0 : B (A (e 0)) (A (e 0)) = c * a 0 := by
    rw [hA, show dot a (e 0) (e 0) = _ from basis_dot a 0 0, if_pos rfl]
  have hv : B (A (e 0)) (A (e 0)) ≠ 0 := h0.trans_ne (mul_ne_zero hc ha)
  obtain ⟨g, hg, scaling⟩ := hnorm K (Fin 8) w (Pi.single 0 1)
    (hcomp K (u 1) (u 2) (u 3)) (u 0) ht (A (e 0))
    hv
  let G := g.comp A
  have hG (x : Fin 9 → K) : a 0 * B (G x) (G x) = dot a x x := by
    have h : B (A (e 0)) (A (e 0)) * B (G x) (G x) = B (A x) (A x) := scaling (A x)
    rw [h0, hA, mul_assoc] at h
    exact mul_left_cancel₀ hc h
  have polar (x y : Fin 9 → K) :
      a 0 * B (G x) (G y) = dot a x y := by
    have h := hG (x + y)
    have dup (p q : (Fin 8 → K) × (Fin 8 → K)) :
        B (p + q) (p + q) = B p p + 2 * B p q + B q q := by
      dsimp only [B, dot, Prod.fst_add, Prod.snd_add]
      rw [diag_polar, diag_polar]
      ring
    rw [map_add, dup] at h
    change _ = ∑ i, a i * (x+y) i * (x+y) i at h
    rw [diag_polar] at h
    apply mul_left_cancel₀ (NeZero.ne (2 : K))
    dsimp only [dot] at *
    linear_combination h - hG x - hG y
  refine ⟨fun i => G (e i.succ), ?_, ?_⟩
  · intro i
    have h := polar (e 0) (e i.succ)
    have unit_pair (v : (Fin 8 → K) × (Fin 8 → K)) : B (Pi.single 0 1,0) v = v.1 0 := by
      simp [B, dot, Pi.single_apply, mul_ite, ite_mul, w]
    rw [show G (e 0) = (Pi.single 0 1, 0) from hg, unit_pair, show dot a (e 0) (e i.succ) = _ from basis_dot a 0 i.succ,
      if_neg (Fin.succ_ne_zero i).symm] at h
    exact (mul_eq_zero.mp h).resolve_left ha
  · intro i j
    simpa only [e, dot, basis_dot, Fin.succ_inj] using polar (e i.succ) (e j.succ)

end

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R2.H3 := by
  intro comp normalize obstruction K _ _ a ha an np cl b hb R L δ Q
  have bn := OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R2.anisotropic_ten_coeff_ne_zero b hb
  have : Fact (∀ r : L, r ^ 2 ≠ δ + 0 * r) :=
    ⟨OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R2.quadric_radicand_not_sq b bn⟩
  let _ : Field Q := inferInstanceAs (Field (QuadraticAlgebra L δ 0))
  have nz {x : K} (hx : x ≠ 0) : algebraMap K Q x ≠ 0 := by
    rw [← map_zero (algebraMap K Q)]
    exact (algebraMap K Q).injective.ne hx
  have : NeZero (2 : Q) := ⟨by simpa only [map_ofNat] using nz (NeZero.ne (2 : K))⟩
  intro c hc u hu T hT
  obtain ⟨V, hunit, hgram⟩ := pure_frame comp normalize
    (fun i => algebraMap K Q (a i)) (nz (ha 0))
    c hc u (hu 0) T hT
  exact obstruction K a ha an np cl b hb u hu V hunit hgram

end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R2_H3_R1
