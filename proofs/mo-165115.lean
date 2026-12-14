import OMAStatements.S_mo_165115
import Mathlib

-- Problem: mo-165115
-- Upstream: https://mathoverflow.net/questions/165115
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_165115

open OMA.S_mo_165115

variable {E : Type*} [Field E]

theorem mat_assoc (A B C : Mat2 E) :
    (A.mul B).mul C = A.mul (B.mul C) := by
  cases A
  cases B
  cases C
  simp only [Mat2.mul, Mat2.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

theorem mat_right_id (A : Mat2 E) : A.mul ⟨1, 0, 0, 1⟩ = A := by
  cases A
  simp [Mat2.mul]

theorem mat_mul_inv (A : Mat2 E) (h : A.det ≠ 0) :
    A.mul A.inv = ⟨1, 0, 0, 1⟩ := by
  rcases A with ⟨a, b, c, d⟩
  simp only [Mat2.det] at h
  simp only [Mat2.mul, Mat2.inv, Mat2.det, Mat2.mk.injEq]
  generalize hD : a * d - b * c = D at *
  exact ⟨by field_simp [h]; linear_combination hD, by field_simp [h]; ring,
    by field_simp [h]; ring, by field_simp [h]; linear_combination hD⟩

theorem mat_inv_mul (A : Mat2 E) (h : A.det ≠ 0) :
    A.inv.mul A = ⟨1, 0, 0, 1⟩ := by
  rcases A with ⟨a, b, c, d⟩
  simp only [Mat2.det] at h
  simp only [Mat2.mul, Mat2.inv, Mat2.det, Mat2.mk.injEq]
  generalize hD : a * d - b * c = D at *
  exact ⟨by field_simp [h]; linear_combination hD, by field_simp [h]; ring,
    by field_simp [h]; ring, by field_simp [h]; linear_combination hD⟩

theorem mat_det_mul (A B : Mat2 E) :
    (A.mul B).det = A.det * B.det := by
  simp only [Mat2.det, Mat2.mul]
  ring

variable {p : ℕ} [Fact (Nat.Prime p)] [CharP E p]

theorem pow_add_eq (a b : E) : (a + b) ^ p = a ^ p + b ^ p :=
  (frobenius E p).map_add a b

theorem pow_sub_eq (a b : E) : (a - b) ^ p = a ^ p - b ^ p :=
  (frobenius E p).map_sub a b

theorem pow_neg_eq (a : E) : (-a) ^ p = -(a ^ p) :=
  (frobenius E p).map_neg a

theorem mat_det_frob (A : Mat2 E) :
    (A.frob p).det = A.det ^ p := by
  simp only [Mat2.det, Mat2.frob, pow_sub_eq, mul_pow]

theorem gauge_eq (A : Mat2 E) (h : A.det ≠ 0) (X Y : Mat2 E) :
    (A.mul X).mul (A.frob p).inv = Y ↔ A.mul X = Y.mul (A.frob p) := by
  have hf : (A.frob p).det ≠ 0 := by
    rw [mat_det_frob]
    exact pow_ne_zero _ h
  constructor
  · intro he
    calc
      A.mul X = ((A.mul X).mul (A.frob p).inv).mul (A.frob p) := by
        rw [mat_assoc, mat_inv_mul _ hf, mat_right_id]
      _ = Y.mul (A.frob p) := by rw [he]
  · intro he
    rw [he, mat_assoc, mat_mul_inv _ hf, mat_right_id]

theorem gauge_coords (A : Mat2 E) (h : A.det ≠ 0) (x y x' y' : E) :
    (A.mul (redMat x y)).mul (A.frob p).inv = redMat x' y' ↔
      A.a * x = x' * A.a ^ p + y' * A.c ^ p ∧
      A.a * y + A.b = x' * A.b ^ p + y' * A.d ^ p ∧
      A.c * x = A.c ^ p ∧
      A.c * y + A.d = A.d ^ p := by
  rw [gauge_eq A h]
  cases A
  simp [Mat2.mul, Mat2.frob, redMat]

theorem as_add (x a b : E) :
    twistedAS p x (a + b) = twistedAS p x a + twistedAS p x b := by
  rw [twistedAS, pow_add_eq]
  simp only [twistedAS]
  ring

theorem as_neg (x a : E) : twistedAS p x (-a) = -twistedAS p x a := by
  simp only [twistedAS, pow_neg_eq]
  ring

omit [Fact (Nat.Prime p)] [CharP E p] in
theorem as_scale {x x' u : E} (he : x' * u ^ p = u * x) (a : E) :
    twistedAS p x' (u * a) = u * twistedAS p x a := by
  simp only [twistedAS, mul_pow, ← mul_assoc, he]
  ring

omit [CharP E p] in
theorem unip_formula (x y a : E) :
    ((unipMat a).mul (redMat x y)).mul ((unipMat a).frob p).inv =
      redMat x (y - a ^ p * x + a) := by
  have hp : p ≠ 0 := (Fact.out : Nat.Prime p).ne_zero
  simp [unipMat, redMat, Mat2.mul, Mat2.inv, Mat2.frob, Mat2.det, hp]
  ring

theorem borel_criterion (x y x' y' : E) :
    BorelEquiv p x y x' y' ↔
      ∃ u v a : E, u ≠ 0 ∧ v ≠ 0 ∧ IsFrobFixed p v ∧
        x' * u ^ p = u * x ∧ v * y' = u * y + twistedAS p x' a := by
  have hp : p ≠ 0 := (Fact.out : Nat.Prime p).ne_zero
  unfold BorelEquiv
  constructor
  · rintro ⟨u, v, a, hu, hv, he⟩
    have hd : (borelMat u v a).det ≠ 0 := by
      simpa [borelMat, Mat2.det] using mul_ne_zero hu hv
    have he' := (gauge_coords (p := p) _ hd x y x' y').mp he
    simp [borelMat, hp] at he'
    obtain ⟨h1, h2, h3⟩ := he'
    refine ⟨u, v, a, hu, hv, h3.symm, h1.symm, ?_⟩
    rw [← h3] at h2
    unfold twistedAS
    linear_combination -h2
  · rintro ⟨u, v, a, hu, hv, hvp, h1, h2⟩
    have hd : (borelMat u v a).det ≠ 0 := by
      simpa [borelMat, Mat2.det] using mul_ne_zero hu hv
    refine ⟨u, v, a, hu, hv, (gauge_coords (p := p) _ hd x y x' y').mpr ?_⟩
    simp [borelMat, hp]
    have hvp' : v ^ p = v := hvp
    refine ⟨h1.symm, ?_, hvp'.symm⟩
    rw [hvp']
    unfold twistedAS at h2
    linear_combination -h2

omit [Fact (Nat.Prime p)] [CharP E p] in
theorem borel_GL {x y x' y' : E} (he : BorelEquiv p x y x' y') :
    GL2Equiv p x y x' y' := by
  obtain ⟨u, v, a, hu, hv, he⟩ := he
  refine ⟨borelMat u v a, ?_, he⟩
  simpa [borelMat, Mat2.det] using mul_ne_zero hu hv

omit [Fact (Nat.Prime p)] [CharP E p] in
theorem as_div_scaled {c x : E} (hc : c ≠ 0) (h : c ^ p = c * x) (z w : E) :
    twistedAS p z (w / c) * c ^ p = w * x - z * w ^ p := by
  rw [twistedAS, div_pow, sub_mul]
  have hl : w / c * c ^ p = w * x := by
    rw [h]
    field_simp
  have hr : z * (w ^ p / c ^ p) * c ^ p = z * w ^ p := by
    field_simp
  rw [hl, hr]

theorem GL_data {x y x' y' : E} (he : GL2Equiv p x y x' y') :
    ∃ u v a : E, u ≠ 0 ∧ v ≠ 0 ∧ IsFrobFixed p v ∧
      x' * u ^ p = u * x ∧ v * y' = u * y + twistedAS p x' a := by
  obtain ⟨A, hd, he⟩ := he
  have hm := (gauge_eq A hd _ _).mp he
  obtain ⟨h1, h2, h3, h4⟩ := (gauge_coords A hd x y x' y').mp he
  by_cases hc : A.c = 0
  · have hp : p ≠ 0 := (Fact.out : Nat.Prime p).ne_zero
    rw [Mat2.det, hc, mul_zero, sub_zero] at hd
    have ha : A.a ≠ 0 := (mul_ne_zero_iff.mp hd).1
    have hv : A.d ≠ 0 := (mul_ne_zero_iff.mp hd).2
    simp [hc, hp] at h1 h4
    refine ⟨A.a, A.d, A.b, ha, hv, h4.symm, h1.symm, ?_⟩
    rw [← h4] at h2
    unfold twistedAS
    linear_combination -h2
  · have hu : x' * A.det ^ p = A.det * x := by
      have h := congrArg Mat2.det hm
      rw [mat_det_mul, mat_det_mul, mat_det_frob] at h
      have hr (z w : E) : (redMat z w).det = z := by simp [redMat, Mat2.det]
      rw [hr, hr] at h
      exact h.symm
    have ht : twistedAS p x' (A.a / A.c) = y' := by
      apply (mul_right_cancel₀ (pow_ne_zero p hc))
      rw [as_div_scaled hc h3.symm]
      linear_combination h1
    have hs : twistedAS p x (A.d / A.c) = -y := by
      apply (mul_right_cancel₀ (pow_ne_zero p hc))
      rw [as_div_scaled hc h3.symm, ← h3]
      linear_combination x * h4
    refine ⟨A.det, 1, A.a / A.c + A.det * (A.d / A.c), hd, one_ne_zero, ?_, hu, ?_⟩
    · simp [IsFrobFixed]
    · rw [as_add, as_scale hu, ht, hs]
      ring

theorem data_GL {x y x' y' : E}
    (he : ∃ u v a : E, u ≠ 0 ∧ v ≠ 0 ∧ IsFrobFixed p v ∧
        x' * u ^ p = u * x ∧ v * y' = u * y + twistedAS p x' a) :
    GL2Equiv p x y x' y' :=
  borel_GL ((borel_criterion x y x' y').mpr he)

theorem split_iff (x y : E) :
    GL2Equiv p x y x 0 ↔ ∃ a : E, y = twistedAS p x a := by
  constructor
  · intro he
    obtain ⟨u, v, a, hu, _, _, hux, hy⟩ := GL_data he
    refine ⟨-(a / u), ?_⟩
    apply (mul_left_cancel₀ hu)
    rw [← as_scale hux, mul_neg]
    have heq : u * (a / u) = a := by field_simp
    rw [heq, as_neg]
    linear_combination -hy
  · rintro ⟨a, ha⟩
    apply data_GL
    refine ⟨1, 1, -a, one_ne_zero, one_ne_zero, ?_, ?_, ?_⟩
    · simp [IsFrobFixed]
    · simp
    · rw [as_neg, ← ha]
      ring

theorem nontriv_rigid {x y x' y' : E} (hn : ¬ GL2Equiv p x y 1 0)
    (A : Mat2 E) (hd : A.det ≠ 0)
    (he : (A.mul (redMat x y)).mul (A.frob p).inv = redMat x' y') :
    A.c = 0 := by
  by_contra hc
  obtain ⟨_, _, h3, h4⟩ := (gauge_coords A hd x y x' y').mp he
  apply hn
  apply data_GL
  refine ⟨A.c, 1, A.d, hc, one_ne_zero, ?_, ?_, ?_⟩
  · simp [IsFrobFixed]
  · simpa using h3.symm
  · unfold twistedAS
    linear_combination -h4

omit [Fact (Nat.Prime p)] [CharP E p] in
theorem prime_as (h : ∀ a : E, IsFrobFixed p a) (x a : E) :
    twistedAS p x a = (1 - x) * a := by
  have ha : a ^ p = a := h a
  rw [twistedAS, ha]
  ring

end OMA.Aux_mo_165115

open OMA.S_mo_165115 OMA.Aux_mo_165115

theorem OMA.solution : type_of% @OMA.S_mo_165115.main := by
  intro E _ p _ _
  refine ⟨⟨unip_formula, as_add, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x c a hc
    have hc' : c ^ p = c := hc
    apply as_scale
    rw [hc', mul_comm]
  · intro x y y'
    unfold UnipEquiv
    constructor
    · rintro ⟨a, he⟩
      rw [unip_formula] at he
      have hb := congrArg Mat2.b he
      change y - a ^ p * x + a = y' at hb
      refine ⟨a, ?_⟩
      unfold twistedAS
      linear_combination -hb
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      rw [unip_formula]
      congr 1
      unfold twistedAS at ha
      linear_combination -ha
  · intro x x' y y' _ _
    exact ⟨⟨fun h => (borel_criterion x y x' y').mpr (GL_data h), borel_GL⟩,
      ⟨GL_data, data_GL⟩⟩
  · intro x y _
    exact ⟨split_iff x y, fun hn x' y' _ A hd he => nontriv_rigid hn A hd he⟩
  · intro hf
    have hns : ¬ GL2Equiv p (1 : E) 1 1 0 := by
      intro he
      obtain ⟨a, ha⟩ := (split_iff (p := p) (1 : E) 1).mp he
      rw [prime_as hf] at ha
      simp at ha
    have h11 : ∀ y : E, y ≠ 0 → GL2Equiv p (1 : E) y 1 1 := by
      intro y hy
      apply data_GL
      refine ⟨1, y, 0, one_ne_zero, hy, hf y, ?_, ?_⟩
      · simp
      · rw [prime_as hf]
        ring
    have hsp : ∀ x y : E, x ≠ 0 → x ≠ 1 → GL2Equiv p x y x 0 := by
      intro x y _ hx
      apply (split_iff x y).mpr
      refine ⟨y / (1 - x), ?_⟩
      rw [prime_as hf]
      have hn : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
      field_simp
    refine ⟨hns, h11, hsp, ?_, ?_⟩
    · intro x x' _ _
      constructor
      · intro he
        obtain ⟨u, _, _, hu, _, _, hux, _⟩ := GL_data he
        have hh : u ^ p = u := hf u
        rw [hh, mul_comm u x] at hux
        exact (mul_right_cancel₀ hu hux).symm
      · intro he
        subst x'
        apply (split_iff x 0).mpr
        exact ⟨0, by rw [prime_as hf]; ring⟩
    · intro x y hx
      by_cases h : x = 1
      · subst x
        by_cases hy : y = 0
        · left
          apply (split_iff _ _).mpr
          exact ⟨0, by rw [hy, prime_as hf]; ring⟩
        · exact Or.inr ⟨rfl, h11 y hy⟩
      · exact Or.inl (hsp x y hx h)
