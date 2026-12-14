import OMAStatements.S_mo_466442
import Mathlib

-- Problem: mo-466442
-- Upstream: https://mathoverflow.net/questions/466442
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_466442

open OMA.S_mo_466442 MvPolynomial

private theorem mem_of_dvd_mem {R : Type*} [CommRing R] {I : Ideal R} {x y : R}
    (hx : x ∈ I) (h : x ∣ y) : y ∈ I := by
  obtain ⟨z, rfl⟩ := h
  exact I.mul_mem_right z hx

private theorem pow_sub_pow_mem_sq {R : Type*} [CommRing R] (I : Ideal R)
    (q : ℕ) {x y : R} (hq : (q : R) ∈ I) (hxy : x - y ∈ I) :
    x ^ q - y ^ q ∈ I ^ 2 := by
  have hd : (x - y) ^ 2 ∈ I ^ 2 := Ideal.pow_mem_pow hxy 2
  have hr := mem_of_dvd_mem hd (sq_dvd_add_pow_sub_sub (x - y) y q)
  rw [add_sub_cancel] at hr
  have hlin : y ^ (q - 1) * (x - y) * (q : R) ∈ I ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul (I.mul_mem_left _ hxy) hq
  convert (I ^ 2).add_mem hr hlin using 1
  ring

private theorem lift_dvd {R : Type*} [CommRing R] (q : ℕ) (x y : R)
    (h : (q : R) ∣ x - y) : (q : R) ^ 2 ∣ x ^ q - y ^ q := by
  let I : Ideal R := Ideal.span {(q : R)}
  have hm := pow_sub_pow_mem_sq I q (Ideal.mem_span_singleton_self (q : R))
    (Ideal.mem_span_singleton.mpr h)
  simpa only [I, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using hm

private theorem prime_not_dvd_lower_pow {R : Type*} [CommRing R] [IsDomain R]
    {p : R} (hp : Prime p) {m n : ℕ} (h : m < n) : ¬ p ^ n ∣ p ^ m :=
  fun hd => (not_le_of_gt h) ((pow_dvd_pow_iff hp.ne_zero hp.not_isUnit).mp hd)

theorem multiplicity_obstruction (R : Type) [CommRing R] [IsDomain R]
    (p u t : R) (m : ℕ) (hp : Prime p) (hu : IsUnit u) (hm : 2 ≤ m)
    (he : p = u * t ^ m) : False := by
  have ht : p ∣ t := hp.dvd_of_dvd_pow (hu.dvd_mul_left.mp (he ▸ dvd_rfl : p ∣ u * t ^ m))
  have hd : p ^ 2 ∣ p :=
    he.symm ▸ dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd_of_le ht hm) u
  exact prime_not_dvd_lower_pow hp (m := 1) (n := 2) (by omega) (by simpa using hd)

private theorem eval_frob {R : Type*} [CommRing R] (q : ℕ) (a b : R)
    (f : MvPolynomial (Fin 2) R) :
    eval2 a b (frobPullback q f) =
      eval (fun i : Fin 2 => (if i = 0 then a else b) ^ q) f := by
  rw [eval2, frobPullback, eval_eval₂]
  have hc : (eval fun i : Fin 2 => if i = 0 then a else b).comp C = RingHom.id R :=
    RingHom.ext fun r => eval_C r
  simp only [hc, map_pow, eval_X, eval₂_id]

private theorem point_cast_mem {R : Type*} [CommRing R] (q : ℕ) (a b : R) :
    C (σ := Fin 2) (q : R) ∈ pointIdeal2 q a b := by
  apply Ideal.subset_span
  simp

private theorem frob_sub_const_mem {R : Type*} [CommRing R] (q : ℕ) (a b : R)
    (f : MvPolynomial (Fin 2) R) :
    frobPullback q f - C (eval2 a b (frobPullback q f)) ∈ pointIdeal2 q a b ^ 2 := by
  let I := pointIdeal2 q a b
  let Q := Ideal.Quotient.mk (I ^ 2)
  let v : Fin 2 → R := fun i => if i = 0 then a else b
  have hX (i : Fin 2) : X i - C (v i) ∈ I := by
    apply Ideal.subset_span
    fin_cases i <;> simp [v]
  have hpow (i : Fin 2) : Q (X i ^ q) = Q (C (v i ^ q)) := by
    apply Ideal.Quotient.eq.mpr
    rw [map_pow]
    exact pow_sub_pow_mem_sq I q (by simpa using point_cast_mem q a b) (hX i)
  apply Ideal.Quotient.eq.mp
  rw [eval_frob, frobPullback]
  change Q (eval₂ C (fun i : Fin 2 => X i ^ q) f) = Q (C (eval (fun i => v i ^ q) f))
  rw [eval₂_comp_left, ← RingHom.comp_apply Q C]
  change eval₂ (Q.comp C) (fun i : Fin 2 => Q (X i ^ q)) f =
    (Q.comp C) (eval₂ (RingHom.id R) (fun i => v i ^ q) f)
  rw [eval₂_comp_left, RingHom.comp_id]
  exact congrArg (fun g => eval₂ (Q.comp C) g f) (funext hpow)

private theorem const_mem_iff {R : Type*} [CommRing R] (q : ℕ) (a b r : R) :
    C (σ := Fin 2) r ∈ pointIdeal2 q a b ^ 2 ↔ (q : R) ^ 2 ∣ r := by
  let e : MvPolynomial (Fin 2) R →+* R := eval (fun i => if i = 0 then a else b)
  have he : Ideal.map e (pointIdeal2 q a b) ≤ Ideal.span {(q : R)} := by
    rw [Ideal.map_le_iff_le_comap, pointIdeal2, Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;>
      simp [e]
  constructor
  · intro hm
    have hh := Ideal.mem_map_of_mem e hm
    rw [Ideal.map_pow] at hh
    have hr := pow_le_pow_left' he 2 hh
    simpa [e, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using hr
  · intro hd
    exact mem_of_dvd_mem (Ideal.pow_mem_pow (point_cast_mem q a b) 2)
      (by simpa only [map_pow] using map_dvd (C (σ := Fin 2)) hd)

theorem frob_mem_iff {R : Type*} [CommRing R] (q : ℕ) (a b : R)
    (f : MvPolynomial (Fin 2) R) :
    frobPullback q f ∈ pointIdeal2 q a b ^ 2 ↔ (q : R) ^ 2 ∣ eval2 a b (frobPullback q f) := by
  rw [← const_mem_iff q a b]
  have h := frob_sub_const_mem q a b f
  constructor
  · intro hf
    simpa only [sub_sub_cancel] using (pointIdeal2 q a b ^ 2).sub_mem hf h
  · intro hc
    simpa only [sub_add_cancel] using (pointIdeal2 q a b ^ 2).add_mem h hc

theorem frob_criterion (R : Type) [CommRing R] (q : ℕ) (a b : R)
    (f : MvPolynomial (Fin 2) R) :
    (frobPullback q f - C (eval2 a b (frobPullback q f)) ∈ pointIdeal2 q a b ^ 2) ∧
    (frobPullback q f ∈ pointIdeal2 q a b ^ 2 ↔ (q : R) ^ 2 ∣ eval2 a b (frobPullback q f)) ∧
    (eval2 a b (frobPullback q f) = 0 → frobPullback q f ∈ pointIdeal2 q a b ^ 2) := by
  refine ⟨frob_sub_const_mem q a b f, frob_mem_iff q a b f, fun h => ?_⟩
  exact (frob_mem_iff q a b f).2 (h.symm ▸ dvd_zero _)

private theorem eval_line_zero {R : Type*} [CommRing R] (q : ℕ) (a b : R) :
    eval2 a b (frobPullback q (lineZero q)) = b ^ q - (1 + (q : R)) * a ^ q := by
  simp [eval_frob, lineZero]

private theorem eval_line_no_lift {R : Type*} [CommRing R] (q : ℕ) (a b : R) :
    eval2 a b (frobPullback q (lineNoLift q)) = b ^ q - (1 + (q : R)) * a ^ q - (q : R) ^ 2 := by
  simp [eval_frob, lineNoLift]

private theorem eval_line_reg {R : Type*} [CommRing R] (q : ℕ) (a b : R) :
    eval2 a b (frobPullback q (lineReg q)) = b ^ q - a ^ q - (q : R) := by
  simp [eval_frob, lineReg]

private theorem line_dvd_iff {R : Type*} [CommRing R] [IsDomain R] (q : ℕ)
    (hp : Prime (q : R)) (a b : R) (hab : (q : R) ∣ b - a) :
    (q : R) ^ 2 ∣ b ^ q - (1 + (q : R)) * a ^ q ↔ (q : R) ∣ a ∧ (q : R) ∣ b := by
  have hdiff := lift_dvd q b a hab
  have he : b ^ q - (1 + (q : R)) * a ^ q = (b ^ q - a ^ q) - (q : R) * a ^ q := by ring
  rw [he, dvd_sub_right hdiff, pow_two, mul_dvd_mul_iff_left hp.ne_zero]
  have hiff := dvd_iff_dvd_of_dvd_sub hab
  have hq : q ≠ 0 := by
    rintro rfl
    exact hp.ne_zero (Nat.cast_zero (R := R))
  exact ⟨fun h => ⟨hp.dvd_of_dvd_pow h, hiff.mpr (hp.dvd_of_dvd_pow h)⟩,
    fun h => h.1.pow hq⟩

private theorem dvd_sub_of_dvd_pow_sub {R : Type*} [CommRing R] [IsDomain R] (q : ℕ)
    (hq : q.Prime) (hp : Prime (q : R)) (a b : R)
    (h : (q : R) ∣ b ^ q - a ^ q) : (q : R) ∣ b - a := by
  let I : Ideal R := Ideal.span {(q : R)}
  have : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let Q := Ideal.Quotient.mk I
  have : Fact q.Prime := ⟨hq⟩
  have : CharP (R ⧸ I) q := (CharP.charP_iff_prime_eq_zero hq).mpr (by
    rw [← map_natCast Q, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _)
  have hz : Q (b ^ q - a ^ q) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h)
  rw [map_sub, map_pow, map_pow, ← sub_pow_char, ← map_sub, ← map_pow] at hz
  exact hp.dvd_of_dvd_pow (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz))

private theorem line_no_lift {R : Type*} [CommRing R] [IsDomain R] (q : ℕ) (h3 : 3 ≤ q)
    (hq : q.Prime) (hp : Prime (q : R)) (a b : R)
    (h : eval2 a b (frobPullback q (lineNoLift q)) = 0) : False := by
  have he : b ^ q - (1 + (q : R)) * a ^ q = (q : R) ^ 2 :=
    sub_eq_zero.mp (eval_line_no_lift q a b ▸ h)
  have hd : (q : R) ∣ b ^ q - a ^ q := by
    rw [show b ^ q - a ^ q = (b ^ q - (1 + (q : R)) * a ^ q) + (q : R) * a ^ q by ring, he]
    exact (dvd_pow_self _ (by decide)).add (dvd_mul_right _ _)
  have hab := dvd_sub_of_dvd_pow_sub q hq hp a b hd
  obtain ⟨ha, hb⟩ := (line_dvd_iff q hp a b hab).mp (he.symm ▸ dvd_rfl)
  have ha3 : (q : R) ^ 3 ∣ a ^ q := pow_dvd_pow_of_dvd_of_le ha h3
  have hb3 : (q : R) ^ 3 ∣ b ^ q := pow_dvd_pow_of_dvd_of_le hb h3
  have hc := hb3.sub (ha3.mul_left (1 + (q : R)))
  exact prime_not_dvd_lower_pow hp (by omega : 2 < 3) (he ▸ hc)

theorem lines (R : Type) [CommRing R] [IsDomain R] (q : ℕ)
    (h3 : 3 ≤ q) (hq : Prime q) (hp : Prime (q : R)) :
    (∀ a b : R, (q : R) ∣ b - a →
      (frobPullback q (lineZero q) ∈ pointIdeal2 q a b ^ 2 ↔ (q : R) ∣ a ∧ (q : R) ∣ b)) ∧
    eval2 (0 : R) (0 : R) (frobPullback q (lineZero q)) = 0 ∧
    (∀ a b : R, (q : R) ∣ b - a →
      (frobPullback q (lineNoLift q) ∈ pointIdeal2 q a b ^ 2 ↔ (q : R) ∣ a ∧ (q : R) ∣ b)) ∧
    (∀ a b : R, eval2 a b (frobPullback q (lineNoLift q)) ≠ 0) ∧
    (∀ a b : R, (q : R) ∣ b - a → frobPullback q (lineReg q) ∉ pointIdeal2 q a b ^ 2) := by
  refine ⟨?_, ?_, ?_, line_no_lift q h3 (Nat.prime_iff.mpr hq) hp, ?_⟩
  · intro a b hab
    rw [frob_mem_iff, eval_line_zero]
    exact line_dvd_iff q hp a b hab
  · rw [eval_line_zero]
    simp [zero_pow (show q ≠ 0 by omega)]
  · intro a b hab
    rw [frob_mem_iff, eval_line_no_lift, dvd_sub_left dvd_rfl]
    exact line_dvd_iff q hp a b hab
  · intro a b hab hmem
    have hd := (frob_mem_iff q a b (lineReg q)).mp hmem
    rw [eval_line_reg, dvd_sub_right (lift_dvd q b a hab)] at hd
    exact prime_not_dvd_lower_pow hp (m := 1) (n := 2) (by omega) (by simpa using hd)

end OMA.Aux_mo_466442

theorem OMA.solution : type_of% @OMA.S_mo_466442.main := by
  open OMA.Aux_mo_466442 in
  refine ⟨multiplicity_obstruction, ?_, ?_, lines, ?_⟩
  · intro R _ q a b _ hab
    exact lift_dvd q a b hab
  · intro R _ q a b f _
    exact frob_criterion R q a b f
  · have h : Nat.Prime 3 := by decide
    exact ⟨Nat.prime_iff.mp h, Nat.prime_iff_prime_int.mp h⟩
