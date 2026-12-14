import OMAStatements.S_mo_511783

open OMA.S_mo_511783
open scoped BigOperators

namespace ZinkDescent

variable {p : ℕ} [Fact p.Prime]
variable {B A C : Type} [CommRing B] [CommRing A] [CommRing C]

private theorem map_difference (f : A →+* C) (x : WittVector p A) :
    WittVector.map f (difference x) = difference (WittVector.map f x) := by
  simp [difference, WittVector.map_verschiebung]

private theorem difference_injective : Function.Injective (difference (p := p) (A := A)) := by
  intro x y h
  have hV : WittVector.verschiebung (x - y) = x - y := by
    simp only [difference] at h
    rw [map_sub]
    abel_nf at h ⊢
    exact sub_eq_zero.mp (by linear_combination h)
  have hz (i : ℕ) : (x - y).coeff i = 0 := by
    induction i with
    | zero => rw [← hV, WittVector.verschiebung_coeff_zero]
    | succ i ih => rw [← hV, WittVector.verschiebung_coeff_succ, ih]
  exact sub_eq_zero.mp (WittVector.ext fun i => by simp [hz])

private theorem map_finite (f : A →+* C) {I : Ideal A} {J : Ideal C}
    (hf : I ≤ J.comap f) {x : WittVector p A} (hx : FiniteWitt I x) :
    FiniteWitt J (WittVector.map f x) := by
  refine ⟨fun i => ?_, ?_⟩
  · rw [WittVector.map_coeff]
    exact hf (hx.1 i)
  · obtain ⟨n, hn⟩ := hx.2
    exact ⟨n, fun i hi => by simp [WittVector.map_coeff, hn i hi]⟩

private theorem difference_mem (I : Ideal A) {x : WittVector p A}
    (hx : ∀ i, x.coeff i ∈ I) (i : ℕ) : (difference x).coeff i ∈ I := by
  have hx' : WittVector.map (Ideal.Quotient.mk I) x = 0 :=
    WittVector.ext fun j => by simp [WittVector.map_coeff, Ideal.Quotient.eq_zero_iff_mem, hx]
  have hd := congrArg (fun w : WittVector p (A ⧸ I) => w.coeff i)
    ((map_difference (Ideal.Quotient.mk I) x).trans (congrArg difference hx'))
  rw [WittVector.map_coeff] at hd
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  simpa [difference] using hd

private theorem reflect_support (f : A →+* C) (hf : Function.Injective f)
    {x : WittVector p A} {n : ℕ} (h : ∀ i ≥ n, (WittVector.map f x).coeff i = 0) :
    ∀ i ≥ n, x.coeff i = 0 := by
  intro i hi
  apply hf
  simpa [WittVector.map_coeff] using h i hi

private noncomputable def shift (n : ℕ) (x : WittVector p A) : WittVector p A :=
  (WittVector.verschiebung (p := p) : WittVector p A → WittVector p A)^[n] x

private theorem shift_succ (n : ℕ) (x : WittVector p A) :
    shift (n + 1) x = WittVector.verschiebung (shift n x) :=
  Function.iterate_succ_apply' _ _ _

private theorem shift_sub (n : ℕ) (x y : WittVector p A) :
    shift n (x - y) = shift n x - shift n y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [shift_succ, ih, map_sub]

private theorem map_shift (f : A →+* C) (n : ℕ) (x : WittVector p A) :
    WittVector.map f (shift n x) = shift n (WittVector.map f x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [shift_succ, WittVector.map_verschiebung, ih]

private theorem shift_telescopes (x : WittVector p A) (n : ℕ) :
    (∑ i ∈ Finset.range n, shift i (difference x)) = shift n x - x := by
  induction n with
  | zero => simp [shift]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, difference, shift_sub]
    have hs : shift n (WittVector.verschiebung x) = shift (n + 1) x :=
      (Function.iterate_succ_apply _ _ _).symm
    rw [hs]
    abel

private theorem map_init (f : A →+* C) (n : ℕ) (x : WittVector p A) :
    WittVector.map f (WittVector.init n x) = WittVector.init n (WittVector.map f x) := by
  apply WittVector.ext
  intro i
  by_cases hi : i < n <;>
    simp [WittVector.init, WittVector.select, WittVector.map_coeff, hi]

/-- A finite rational witness descends by a finite geometric sum followed by truncation. -/
private theorem reflect_image (f : A →+* C) (hf : Function.Injective f)
    {I : Ideal A} {J : Ideal C} {y : WittVector p A} (hy : FiniteWitt I y)
    (x : WittVector p C) (hx : FiniteWitt J x) (he : difference x = WittVector.map f y) :
    ∃ z : WittVector p A, FiniteWitt I z ∧ difference z = y := by
  obtain ⟨n, hn⟩ := hx.2
  let z := WittVector.init n (-(∑ i ∈ Finset.range n, shift i y))
  have hzmap : WittVector.map f z = x := by
    dsimp only [z]
    rw [map_init, map_neg, map_sum]
    simp_rw [map_shift, ← he]
    rw [shift_telescopes, neg_sub]
    apply WittVector.ext
    intro i
    by_cases hi : i < n
    · simp only [WittVector.init, WittVector.select, WittVector.coeff_mk, hi, if_true]
      have hs : WittVector.init n (shift n x) = 0 := by
        apply WittVector.ext
        intro j
        by_cases hj : j < n
        · simp [WittVector.init, WittVector.select, hj, shift,
            WittVector.iterate_verschiebung_coeff_eq_zero _ hj]
        · simp [WittVector.init, WittVector.select, hj]
      have h := congrArg (fun w : WittVector p C => w.coeff i)
        (WittVector.init_sub x (shift n x) n)
      rw [hs, sub_zero] at h
      simpa [WittVector.init, WittVector.select, hi] using h
    · simpa [WittVector.init, WittVector.select, hi] using (hn i (by omega)).symm
  have hzy : difference z = y := WittVector.map_injective f hf (by
    rw [map_difference, hzmap, he])
  have hq : WittVector.map (Ideal.Quotient.mk I) y = 0 :=
    WittVector.ext fun i => by simp [WittVector.map_coeff, Ideal.Quotient.eq_zero_iff_mem, hy.1]
  have hzq : WittVector.map (Ideal.Quotient.mk I) z = 0 := by
    apply difference_injective
    rw [← map_difference, hzy, hq]
    simp [difference]
  refine ⟨z, ⟨fun i => ?_, ⟨n, reflect_support f hf (by simpa [hzmap] using hn)⟩⟩, hzy⟩
  have h := congrArg (fun w : WittVector p (A ⧸ I) => w.coeff i) hzq
  simpa [WittVector.map_coeff, Ideal.Quotient.eq_zero_iff_mem] using h

omit [Fact p.Prime] in
private theorem hex_range [Algebra B A] (q : Polynomial B) {x : WittVector p A}
    (n : ℕ) (h : ∀ i ≥ n, x.coeff i = 0) :
    hex q x = ∏ i ∈ Finset.range n, coordinateExp q (x.coeff i) := by
  apply finprod_eq_prod_of_mulSupport_subset
  intro i hi
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra! hn
  exact hi (by simp [h i hn, coordinateExp])

private theorem coordinate_map [Algebra B A] [Algebra B C]
    (f : A →ₐ[B] C) (q : Polynomial B) (a : A) :
    f (coordinateExp q a) = coordinateExp q (f a) := by
  have he : f (q.eval₂ (algebraMap B A) a) = q.eval₂ (algebraMap B C) (f a) := by
    change f.toRingHom _ = _
    rw [Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext f.commutes
  simp [coordinateExp, he]

private theorem hex_map [Algebra B A] [Algebra B C] (f : A →ₐ[B] C) (q : Polynomial B)
    {x : WittVector p A} (hx : ∃ n, ∀ i ≥ n, x.coeff i = 0) :
    f (hex q x) = hex q (WittVector.map f.toRingHom x) := by
  obtain ⟨n, hn⟩ := hx
  rw [hex_range q n hn, hex_range q n (fun i hi => by simp [WittVector.map_coeff, hn i hi]),
    map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [WittVector.map_coeff]
  change f (coordinateExp q (x.coeff i)) = coordinateExp q (f (x.coeff i))
  exact coordinate_map f q (x.coeff i)

private theorem coordinate_mem [Algebra B A] (I : Ideal A) (q : Polynomial B)
    {a : A} (ha : a ∈ I) : coordinateExp q a - 1 ∈ I := by
  have h : a ^ 2 * q.eval₂ (algebraMap B A) a ∈ I := by
    rw [pow_two]
    exact I.mul_mem_right _ (I.mul_mem_right _ ha)
  have he : coordinateExp q a - 1 = a + a ^ 2 * q.eval₂ (algebraMap B A) a := by
    unfold coordinateExp
    ring
  rw [he]
  exact I.add_mem ha h

omit [Fact p.Prime] in
private theorem hex_mem [Algebra B A] (I : Ideal A) (q : Polynomial B)
    {x : WittVector p A} (hx : FiniteWitt I x) : hex q x - 1 ∈ I := by
  obtain ⟨n, hn⟩ := hx.2
  rw [hex_range q n hn]
  have h (i : ℕ) : Ideal.Quotient.mk I (coordinateExp q (x.coeff i)) = 1 :=
    sub_eq_zero.mp (by rw [← map_one (Ideal.Quotient.mk I), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]; exact coordinate_mem I q (hx.1 i))
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_prod]
  simp [h]

private theorem coordinate_difference [Algebra B A] (I : Ideal A) (q : Polynomial B)
    {k a b : A} (hk : k - 1 ∈ I) (ha : a ∈ I) (hb : b ∈ I) :
    ∃ s ∈ I, coordinateExp q a * k - coordinateExp q b * k = (a - b) * (1 + s) := by
  obtain ⟨d, hd⟩ := Polynomial.sub_dvd_eval_sub a b (q.map (algebraMap B A))
  simp only [Polynomial.eval_map] at hd
  let t := (a + b) * q.eval₂ (algebraMap B A) b + a ^ 2 * d
  have ht : t ∈ I := I.add_mem (I.mul_mem_right _ (I.add_mem ha hb))
    (I.mul_mem_right _ (by simpa [pow_two] using I.mul_mem_right a ha))
  refine ⟨(k - 1) + t * k, I.add_mem hk (I.mul_mem_right _ ht), ?_⟩
  unfold coordinateExp t
  linear_combination a ^ 2 * k * hd

private theorem coordinate_injective [Algebra B A] (I : Ideal A) (q : Polynomial B)
    {r : ℕ} (hI : I ^ r = ⊥) {k a b : A} (hk : k - 1 ∈ I) (ha : a ∈ I) (hb : b ∈ I)
    (h : coordinateExp q a * k = coordinateExp q b * k) : a = b := by
  obtain ⟨s, hs, he⟩ := coordinate_difference I q hk ha hb
  have hzero : s ^ r = 0 := by
    simpa [hI] using Ideal.pow_mem_pow hs r
  have hu : IsUnit (1 + s) := (show IsNilpotent s from ⟨r, hzero⟩).isUnit_one_add
  have hz : (a - b) * (1 + s) = (0 : A) * (1 + s) := by rw [← he, h, sub_self, zero_mul]
  exact sub_eq_zero.mp (hu.mul_right_cancel hz)

private theorem coordinate_surjective [Algebra B A] (I : Ideal A) (q : Polynomial B)
    {r : ℕ} (hI : I ^ r = ⊥) {k u : A} (hk : k - 1 ∈ I) (hu : u - 1 ∈ I) :
    ∃ a ∈ I, coordinateExp q a * k = u := by
  have h : ∀ n : ℕ, ∃ a ∈ I, u - coordinateExp q a * k ∈ I ^ n := by
    intro n
    induction n with
    | zero => exact ⟨0, I.zero_mem, by simp⟩
    | succ n ih =>
      by_cases hn : n = 0
      · subst n
        refine ⟨0, I.zero_mem, ?_⟩
        convert I.sub_mem hu hk using 1
        · simp
        · simp [coordinateExp]
      obtain ⟨a, ha, he⟩ := ih
      let e := u - coordinateExp q a * k
      have hb : a + e ∈ I := I.add_mem ha (Ideal.pow_le_self hn he)
      obtain ⟨s, hs, hdiff⟩ := coordinate_difference I q hk hb ha
      refine ⟨a + e, hb, ?_⟩
      have hs' : e * s ∈ I ^ (n + 1) := by
        rw [pow_succ]
        exact Ideal.mul_mem_mul he hs
      convert (I ^ (n + 1)).neg_mem hs' using 1
      dsimp only [e] at *
      linear_combination -hdiff
  obtain ⟨a, ha, he⟩ := h r
  exact ⟨a, ha, (sub_eq_zero.mp (by simpa [hI] using he)).symm⟩

private abbrev Universal (R : Type) [CommRing R] (r : ℕ) :=
  MvPolynomial ℕ R ⧸ (MvPolynomial.idealOfVars ℕ R ^ r)

private noncomputable def varIdeal (R : Type) [CommRing R] (r : ℕ) :
    Ideal (Universal R r) :=
  (MvPolynomial.idealOfVars ℕ R).map (Ideal.Quotient.mk _)

private theorem variable_mem (R : Type) [CommRing R] (r i : ℕ) :
    Ideal.Quotient.mk (MvPolynomial.idealOfVars ℕ R ^ r) (MvPolynomial.X i) ∈ varIdeal R r := by
  unfold varIdeal
  exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩)

private theorem varIdeal_pow (R : Type) [CommRing R] (r : ℕ) :
    varIdeal R r ^ r = ⊥ := by
  rw [varIdeal, ← Ideal.map_pow, Ideal.map_quotient_self]

private theorem map_vars (f : MvPolynomial ℕ B →+* C) (I : Ideal C)
    (hf : ∀ i, f (MvPolynomial.X i) ∈ I) (r : ℕ) :
    (MvPolynomial.idealOfVars ℕ B ^ r).map f ≤ I ^ r := by
  rw [Ideal.map_pow]
  apply pow_le_pow_left'
  rw [Ideal.map_le_iff_le_comap, MvPolynomial.idealOfVars, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  exact hf i

private noncomputable def universalEval [Algebra B A] (I : Ideal A)
    {r : ℕ} (hI : I ^ r = ⊥) (v : ℕ → A) (hv : ∀ i, v i ∈ I) :
    Universal B r →ₐ[B] A :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval v) fun a ha => by
    have h := map_vars (MvPolynomial.aeval (R := B) v).toRingHom I
      (fun i => by simpa using hv i) r (Ideal.mem_map_of_mem _ ha)
    simpa [hI] using h

private theorem eval_varIdeal [Algebra B A] (I : Ideal A)
    {r : ℕ} (hI : I ^ r = ⊥) (v : ℕ → A) (hv : ∀ i, v i ∈ I) :
    varIdeal B r ≤ I.comap (universalEval I hI v hv).toRingHom := by
  rw [varIdeal, Ideal.map_le_iff_le_comap]
  change Ideal.span (Set.range MvPolynomial.X) ≤ _
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  change universalEval I hI v hv (Ideal.Quotient.mk _ (MvPolynomial.X i)) ∈ I
  rw [universalEval]
  change Ideal.Quotient.lift _ (MvPolynomial.aeval (R := B) v).toRingHom _
    (Ideal.Quotient.mk _ (MvPolynomial.X i)) ∈ I
  rw [Ideal.Quotient.lift_mk]
  simpa using hv i

private noncomputable def extendRational [Algebra B ℚ] (r : ℕ) :
    Universal B r →ₐ[B] Universal ℚ r := by
  let f : MvPolynomial ℕ B →ₐ[B] MvPolynomial ℕ ℚ :=
    MvPolynomial.mapAlgHom (Algebra.ofId B ℚ)
  refine Ideal.quotientMapₐ (MvPolynomial.idealOfVars ℕ ℚ ^ r) f (Ideal.map_le_iff_le_comap.mp (map_vars f.toRingHom _ ?_ r))
  intro i
  change MvPolynomial.map (algebraMap B ℚ) (MvPolynomial.X i) ∈ MvPolynomial.idealOfVars ℕ ℚ
  rw [MvPolynomial.map_X]
  exact Ideal.subset_span ⟨i, rfl⟩

private theorem extend_varIdeal [Algebra B ℚ] (r : ℕ) :
    varIdeal B r ≤ (varIdeal ℚ r).comap (extendRational (B := B) r).toRingHom := by
  rw [varIdeal, Ideal.map_le_iff_le_comap]
  change Ideal.span (Set.range MvPolynomial.X) ≤ _
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  change extendRational (B := B) r (Ideal.Quotient.mk _ (MvPolynomial.X i)) ∈ varIdeal ℚ r
  rw [extendRational, Ideal.quotient_map_mkₐ, MvPolynomial.mapAlgHom_apply,
    MvPolynomial.map_X, Ideal.Quotient.mkₐ_eq_mk]
  exact variable_mem ℚ r i

private theorem extend_injective [Algebra B ℚ] (hB : Function.Injective (algebraMap B ℚ))
    (r : ℕ) : Function.Injective (extendRational (B := B) r) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective (I := MvPolynomial.idealOfVars ℕ B ^ r) u
  change Ideal.Quotient.mk (MvPolynomial.idealOfVars ℕ ℚ ^ r)
    (MvPolynomial.map (algebraMap B ℚ) v) = 0 at hu
  rw [Ideal.Quotient.eq_zero_iff_mem, MvPolynomial.mem_pow_idealOfVars_iff'] at hu ⊢
  intro m hm
  apply hB
  simpa only [MvPolynomial.coeff_map, map_zero] using hu m hm

private noncomputable def liftVector (B : Type) [CommRing B] (p r n : ℕ) :
    WittVector p (Universal B r) :=
  WittVector.mk p fun i =>
    if i < n then Ideal.Quotient.mk _ (MvPolynomial.X i) else 0

private theorem liftVector_finite (B : Type) [CommRing B] (p r n : ℕ) :
    FiniteWitt (varIdeal B r) (liftVector B p r n) := by
  refine ⟨fun i => ?_, ⟨n, fun i hi => by simp [liftVector, Nat.not_lt_of_ge hi]⟩⟩
  by_cases hi : i < n
  · simp only [liftVector, WittVector.coeff_mk, hi, if_true]
    exact variable_mem B r i
  · simp [liftVector, hi]

private theorem eval_liftVector [Algebra B A] (I : Ideal A)
    {r n : ℕ} (hI : I ^ r = ⊥) (x : WittVector p A) (hx : FiniteWitt I x)
    (hn : ∀ i ≥ n, x.coeff i = 0) :
    WittVector.map (universalEval (B := B) I hI x.coeff hx.1).toRingHom
      (liftVector B p r n) = x := by
  apply WittVector.ext
  intro i
  by_cases hi : i < n
  · rw [WittVector.map_coeff]
    simp only [liftVector, WittVector.coeff_mk, hi, if_true]
    change Ideal.Quotient.lift _ (MvPolynomial.aeval (R := B) x.coeff).toRingHom _
      (Ideal.Quotient.mk _ (MvPolynomial.X i)) = _
    rw [Ideal.Quotient.lift_mk]
    simp
  · simp [WittVector.map_coeff, liftVector, hi, hn i (Nat.le_of_not_gt hi)]

private theorem factors_mem [Algebra B A] (I : Ideal A) (q : Polynomial B)
    {n : ℕ} (a : ℕ → A) (ha : ∀ i, a i ∈ I) :
    (∏ i ∈ Finset.range n, coordinateExp q (a i)) - 1 ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_prod]
  have h (i : ℕ) : Ideal.Quotient.mk I (coordinateExp q (a i)) = 1 :=
    sub_eq_zero.mp (by rw [← map_one (Ideal.Quotient.mk I), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]; exact coordinate_mem I q (ha i))
  simp [h]

/-- A vector whose exponential is one lifts to a vector with the same property. -/
private theorem lift_neutral [Algebra B A] (I : Ideal A) (q : Polynomial B)
    {r : ℕ} (hI : I ^ r = ⊥) (y : WittVector p A) (hy : FiniteWitt I y)
    (he : hex q y = 1) :
    ∃ z : WittVector p (Universal B r), FiniteWitt (varIdeal B r) z ∧
      hex q z = 1 ∧ WittVector.map (universalEval (B := B) I hI y.coeff hy.1).toRingHom z = y := by
  obtain ⟨n, hn⟩ := hy.2
  let f := universalEval (B := B) I hI y.coeff hy.1
  let w := liftVector B p r (n + 1)
  have hw := liftVector_finite B p r (n + 1)
  have hwmap : WittVector.map f.toRingHom w = y :=
    eval_liftVector I hI y hy (fun i hi => hn i (by omega))
  let k := ∏ i ∈ Finset.range n, coordinateExp q (w.coeff (i + 1))
  have hk : k - 1 ∈ varIdeal B r := factors_mem _ q _ (fun i => hw.1 (i + 1))
  obtain ⟨a, ha, haq⟩ := coordinate_surjective (varIdeal B r) q (varIdeal_pow B r)
    hk (u := 1) (by simp)
  let z := WittVector.mk p (fun i => if i = 0 then a else w.coeff i)
  have hz₁ : ∀ i, z.coeff i ∈ varIdeal B r := by
    intro i
    by_cases hi : i = 0
    · simpa [z, hi] using ha
    · simpa [z, hi] using hw.1 i
  have hz₂ : ∀ i ≥ n + 1, z.coeff i = 0 := by
    intro i hi
    have hi' : i ≠ 0 := by omega
    simp only [z, WittVector.coeff_mk, hi', if_false, w, liftVector, Nat.not_lt_of_ge hi]
  have hhex : hex q z = 1 := by
    rw [hex_range q (n + 1) hz₂, Finset.prod_range_succ']
    simpa [z, k, mul_comm, Nat.succ_ne_zero] using haq
  have hfa := congrArg f haq
  rw [map_mul, map_one, coordinate_map] at hfa
  have hfy : coordinateExp q (y.coeff 0) * f k = 1 := by
    rw [hex_range q (n + 1) (fun i hi => hn i (by omega)), Finset.prod_range_succ'] at he
    have hfk : f k = ∏ i ∈ Finset.range n, coordinateExp q (y.coeff (i + 1)) := by
      change f (∏ i ∈ Finset.range n, coordinateExp q (w.coeff (i + 1))) = _
      rw [map_prod]
      apply Finset.prod_congr rfl
      intro i _
      rw [coordinate_map]
      congr 1
      simpa [WittVector.map_coeff] using
        congrArg (fun v : WittVector p A => v.coeff (i + 1)) hwmap
    simpa [hfk, mul_comm] using he
  have hfaI : f a ∈ I := eval_varIdeal I hI y.coeff hy.1 ha
  have hfkI : f k - 1 ∈ I := by
    simpa [map_sub] using (show f (k - 1) ∈ I from eval_varIdeal I hI y.coeff hy.1 hk)
  have haz : f a = y.coeff 0 :=
    coordinate_injective I q hI hfkI hfaI (hy.1 0) (hfa.trans hfy.symm)
  refine ⟨z, ⟨hz₁, ⟨n + 1, hz₂⟩⟩, hhex, ?_⟩
  apply WittVector.ext
  intro i
  by_cases hi : i = 0
  · subst i
    simpa [WittVector.map_coeff, z] using haz
  · simpa [WittVector.map_coeff, z, hi] using
      congrArg (fun v : WittVector p A => v.coeff i) hwmap

private theorem coeff_mem_iff_map_zero (I : Ideal A) (x : WittVector p A) :
    (∀ i, x.coeff i ∈ I) ↔ WittVector.map (Ideal.Quotient.mk I) x = 0 := by
  constructor
  · intro hx
    exact WittVector.ext fun i => by simp [WittVector.map_coeff, Ideal.Quotient.eq_zero_iff_mem, hx]
  · intro hx i
    have h := congrArg (fun v : WittVector p (A ⧸ I) => v.coeff i) hx
    simpa [WittVector.map_coeff, Ideal.Quotient.eq_zero_iff_mem] using h

private noncomputable def binaryLift (B : Type) [CommRing B] (p r n : ℕ) (e : ℕ) :
    WittVector p (Universal B r) :=
  WittVector.mk p fun i =>
    if i < n then Ideal.Quotient.mk _ (MvPolynomial.X (2 * i + e)) else 0

private theorem binaryLift_finite (B : Type) [CommRing B] (p r n e : ℕ) :
    FiniteWitt (varIdeal B r) (binaryLift B p r n e) := by
  refine ⟨fun i => ?_, ⟨n, fun i hi => by simp [binaryLift, Nat.not_lt_of_ge hi]⟩⟩
  by_cases hi : i < n
  · simpa [binaryLift, hi] using variable_mem B r (2 * i + e)
  · simp [binaryLift, hi]

private theorem eval_binaryLift [Algebra B A] (I : Ideal A)
    {r n e : ℕ} (hI : I ^ r = ⊥) (v : ℕ → A) (hv : ∀ i, v i ∈ I)
    (x : WittVector p A) (hn : ∀ i ≥ n, x.coeff i = 0)
    (he : ∀ i, v (2 * i + e) = x.coeff i) :
    WittVector.map (universalEval (B := B) I hI v hv).toRingHom
      (binaryLift B p r n e) = x := by
  apply WittVector.ext
  intro i
  by_cases hi : i < n
  · rw [WittVector.map_coeff]
    simp only [binaryLift, WittVector.coeff_mk, hi, if_true]
    change Ideal.Quotient.lift _ (MvPolynomial.aeval (R := B) v).toRingHom _
      (Ideal.Quotient.mk _ (MvPolynomial.X (2 * i + e))) = _
    rw [Ideal.Quotient.lift_mk]
    simpa using he i
  · simp [WittVector.map_coeff, binaryLift, hi, hn i (Nat.le_of_not_gt hi)]

theorem descend [Algebra B ℚ] (hB : Function.Injective (algebraMap B ℚ))
    (q : Polynomial B) (r : ℕ) (_hr : 0 < r)
    (rat : ∀ (C : Type) [CommRing C] [Algebra ℚ C] [Algebra B C]
      [IsScalarTower B ℚ C] (J : Ideal C), J ^ r = ⊥ → SequenceExact p q J)
    [Algebra B A] (I : Ideal A) (hI : I ^ r = ⊥) : SequenceExact p q I := by
  let i := extendRational (B := B) r
  have hii : Function.Injective i := extend_injective hB r
  have hiM := extend_varIdeal (B := B) r
  have hrat := rat (Universal ℚ r) (varIdeal ℚ r) (varIdeal_pow ℚ r)
  have integral (z : WittVector p (Universal B r)) (hz : FiniteWitt (varIdeal B r) z) :
      FiniteWitt (varIdeal B r) (difference z) ∧
        hex q (difference z) = 1 := by
    have hm := map_finite i.toRingHom hiM hz
    have hd := hrat.difference_closed _ hm
    rw [← map_difference] at hd
    obtain ⟨n, hn⟩ := hd.2
    have hf : FiniteWitt (varIdeal B r) (difference z) :=
      ⟨difference_mem _ hz.1, ⟨n, reflect_support i.toRingHom hii hn⟩⟩
    refine ⟨hf, hii ?_⟩
    rw [hex_map i q hf.2, map_one, map_difference]
    exact (hrat.kernel _ (hrat.difference_closed _ hm)).mpr ⟨_, hm, rfl⟩
  have preserve (x : WittVector p A) (hx : FiniteWitt I x) :
      FiniteWitt I (difference x) ∧ hex q (difference x) = 1 := by
    obtain ⟨n, hn⟩ := hx.2
    let z := liftVector B p r n
    let f := universalEval (B := B) I hI x.coeff hx.1
    have he : WittVector.map f.toRingHom z = x := eval_liftVector I hI x hx hn
    obtain ⟨hz, hh⟩ := integral z (liftVector_finite B p r n)
    have hd := map_finite f.toRingHom (eval_varIdeal I hI x.coeff hx.1) hz
    rw [map_difference, he] at hd
    refine ⟨hd, ?_⟩
    have hh' := hex_map f q hz.2
    rw [hh, map_one, map_difference, he] at hh'
    exact hh'.symm
  have neg_closed (x : WittVector p A) (hx : FiniteWitt I x) : FiniteWitt I (-x) := by
    obtain ⟨n, hn⟩ := hx.2
    let z := liftVector B p r n
    let f := universalEval (B := B) I hI x.coeff hx.1
    have he : WittVector.map f.toRingHom z = x := eval_liftVector I hI x hx hn
    have hz := liftVector_finite B p r n
    have hratNeg := hrat.neg _ (map_finite i.toRingHom hiM hz)
    rw [← map_neg] at hratNeg
    obtain ⟨m, hm⟩ := hratNeg.2
    have hzn : FiniteWitt (varIdeal B r) (-z) :=
      ⟨(coeff_mem_iff_map_zero _ _).mpr (by
          rw [map_neg, (coeff_mem_iff_map_zero _ _).mp hz.1]
          simp),
        ⟨m, reflect_support i.toRingHom hii hm⟩⟩
    have h := map_finite f.toRingHom (eval_varIdeal I hI x.coeff hx.1) hzn
    simpa only [map_neg, he] using h
  have add_result (x y : WittVector p A) (hx : FiniteWitt I x) (hy : FiniteWitt I y) :
      FiniteWitt I (x + y) ∧ hex q (x + y) = hex q x * hex q y := by
    obtain ⟨n, hn⟩ := hx.2
    obtain ⟨m, hm⟩ := hy.2
    let v (j : ℕ) := if j % 2 = 0 then x.coeff (j / 2) else y.coeff (j / 2)
    have hv (j : ℕ) : v j ∈ I := by
      unfold v
      split
      · exact hx.1 _
      · exact hy.1 _
    let z := binaryLift B p r n 0
    let w := binaryLift B p r m 1
    let f := universalEval (B := B) I hI v hv
    have hz := binaryLift_finite B p r n 0
    have hw := binaryLift_finite B p r m 1
    have hzx : WittVector.map f.toRingHom z = x := eval_binaryLift I hI v hv x hn (by
      intro j
      simp [v])
    have hwy : WittVector.map f.toRingHom w = y := eval_binaryLift I hI v hv y hm (by
      intro j
      have hd : (2 * j + 1) / 2 = j := by omega
      have he : (2 * j + 1) % 2 = 1 := by omega
      simp [v, hd, he])
    have hzi := map_finite i.toRingHom hiM hz
    have hwi := map_finite i.toRingHom hiM hw
    have hfRat := hrat.add _ _ hzi hwi
    have hRat := hrat.map_add _ _ hzi hwi
    rw [← map_add] at hfRat hRat
    obtain ⟨k, hk⟩ := hfRat.2
    have hzw : FiniteWitt (varIdeal B r) (z + w) :=
      ⟨(coeff_mem_iff_map_zero _ _).mpr (by
          rw [map_add, (coeff_mem_iff_map_zero _ _).mp hz.1,
            (coeff_mem_iff_map_zero _ _).mp hw.1]
          exact add_zero (0 : WittVector p (Universal B r ⧸ varIdeal B r))),
        ⟨k, reflect_support i.toRingHom hii hk⟩⟩
    have hmul : hex q (z + w) = hex q z * hex q w := by
      apply hii
      rw [map_mul, hex_map i q hzw.2, hex_map i q hz.2, hex_map i q hw.2]
      exact hRat
    have hf := map_finite f.toRingHom (eval_varIdeal I hI v hv) hzw
    rw [map_add, hzx, hwy] at hf
    have hmul' := congrArg f hmul
    rw [map_mul, hex_map f q hzw.2, hex_map f q hz.2, hex_map f q hw.2,
      map_add, hzx, hwy] at hmul'
    exact ⟨hf, hmul'⟩
  refine ⟨fun x hx => (preserve x hx).1, fun _ _ _ _ h => difference_injective h,
    fun x hx => hex_mem I q hx, ?_, ?_, ⟨by simp, ⟨0, by simp⟩⟩,
    fun x y hx hy => (add_result x y hx hy).1, neg_closed, ?_, ?_,
    fun x y hx hy => (add_result x y hx hy).2⟩
  · intro y hy
    constructor
    · intro he
      obtain ⟨z, hz, hzhex, hzmap⟩ := lift_neutral I q hI y hy he
      have hm := map_finite i.toRingHom hiM hz
      have hhm := hex_map i q hz.2
      rw [hzhex, map_one] at hhm
      obtain ⟨v, hv, hve⟩ := (hrat.kernel _ hm).mp hhm.symm
      obtain ⟨w, hw, hwe⟩ := reflect_image i.toRingHom hii hz v hv hve
      let f := universalEval (B := B) I hI y.coeff hy.1
      refine ⟨WittVector.map f.toRingHom w, map_finite f.toRingHom
        (eval_varIdeal I hI y.coeff hy.1) hw, ?_⟩
      rw [← map_difference, hwe, hzmap]
    · rintro ⟨x, hx, rfl⟩
      exact (preserve x hx).2
  · intro u hu
    obtain ⟨a, ha, he⟩ := coordinate_surjective I q hI (k := 1) (by simp) hu
    let x := WittVector.teichmuller p a
    have hx₀ : x.coeff 0 = a := WittVector.teichmuller_coeff_zero _ _
    have hx₁ (i : ℕ) (hi : 1 ≤ i) : x.coeff i = 0 :=
      WittVector.teichmuller_coeff_pos p a i (by omega)
    refine ⟨x, ⟨fun i => ?_, ⟨1, hx₁⟩⟩, ?_⟩
    · cases i with
      | zero => simpa [hx₀] using ha
      | succ i => simp [hx₁]
    · simpa [hex_range q 1 hx₁, hx₀] using he
  · intro x y
    simp only [difference, map_add]
    abel
  · exact hex_range q 0 (by simp)

/-- The scalar extension from the local integers to the rationals is faithful on coefficients. -/
theorem localToRat_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (localToRat p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (integerPrime p).primeCompl z
  have cast_eq (n : ℤ) : localToRat p (algebraMap ℤ (LocalIntegers p) n) = (n : ℚ) :=
    IsLocalization.lift_eq _ n
  have ha := congrArg (localToRat p) hab
  simp only [map_mul, hz, zero_mul, cast_eq] at ha
  have ha0 : a = 0 := by exact_mod_cast ha.symm
  rw [ha0, map_zero] at hab
  exact (IsLocalization.map_units (LocalIntegers p) b).mul_right_cancel (by simpa using hab)

private theorem log_constant (p : ℕ) : PowerSeries.constantCoeff (artinHasseLog p) = 0 := by
  simp [artinHasseLog, pTypicalPart, negativeLogOneSubX]

private theorem log_linear (p : ℕ) : PowerSeries.coeff 1 (artinHasseLog p) = 1 := by
  simp [artinHasseLog, pTypicalPart, negativeLogOneSubX]

private theorem rational_constant (p : ℕ) : PowerSeries.coeff 0 (rationalArtinHasse p) = 1 := by
  rw [rationalArtinHasse, PowerSeries.coeff_subst'
    (PowerSeries.HasSubst.of_constantCoeff_zero' (log_constant p)), finsum_eq_single _ 0]
  · norm_num [PowerSeries.coeff_exp, PowerSeries.coeff_zero_one]
  · intro d hd
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, log_constant, zero_pow hd]

private theorem rational_linear (p : ℕ) : PowerSeries.coeff 1 (rationalArtinHasse p) = 1 := by
  rw [rationalArtinHasse, PowerSeries.coeff_subst'
    (PowerSeries.HasSubst.of_constantCoeff_zero' (log_constant p))]
  rw [finsum_eq_single _ 1]
  · norm_num [PowerSeries.coeff_exp, log_linear]
  · intro d hd
    by_cases h0 : d = 0
    · subst d
      simp
    · obtain ⟨g, hg⟩ := PowerSeries.X_dvd_iff.mpr (log_constant p)
      have hn : ¬ d ≤ 1 := by omega
      rw [hg, mul_pow, PowerSeries.coeff_X_pow_mul', if_neg hn, smul_zero]

private theorem integral_initial (p : ℕ) [Fact p.Prime] (e : PowerSeries (LocalIntegers p))
    (he : PowerSeries.map (localToRat p) e = rationalArtinHasse p) :
    PowerSeries.coeff 0 e = 1 ∧ PowerSeries.coeff 1 e = 1 := by
  constructor <;> apply localToRat_injective p <;>
    rw [← PowerSeries.coeff_map, he, map_one]
  exacts [rational_constant p, rational_linear p]

/-- All coefficients of the integral factor specialize to the rational truncation. -/
theorem artinHasseFactor_toRat (p : ℕ) [Fact p.Prime]
    (e : PowerSeries (LocalIntegers p))
    (he : PowerSeries.map (localToRat p) e = rationalArtinHasse p) (r : ℕ) :
    (artinHasseFactor e r).map (localToRat p) = artinHasseFactor (rationalArtinHasse p) r := by
  apply Polynomial.ext
  intro n
  simp only [Polynomial.coeff_map, artinHasseFactor, PowerSeries.coeff_trunc]
  split_ifs
  · simpa only [PowerSeries.coeff_map] using congrArg (PowerSeries.coeff n) he
  · exact map_zero _

/-- The normalized polynomial in the descent is the truncated Artin–Hasse factor. -/
theorem artinHasseFactor_normalized (e : PowerSeries B) (r : ℕ)
    (h0 : PowerSeries.coeff 0 e = 1) (h1 : PowerSeries.coeff 1 e = 1) :
    artinHasseFactor e r = 1 + Polynomial.X + Polynomial.X ^ 2 * artinHasseTail e r := by
  apply Polynomial.ext
  intro n
  rw [artinHasseFactor, PowerSeries.coeff_trunc, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow_mul']
  rcases n with _ | _ | n
  · have hr : 0 < r + 2 := by omega
    simp [hr, h0]
  · have hr : 1 < r + 2 := by omega
    simp [hr, h1]
  · have hn : n.succ.succ < r + 2 ↔ n < r := by omega
    have hd : n.succ.succ - 2 = n := by omega
    simp only [hn, Nat.succ_ne_zero, show 1 ≠ n.succ.succ by omega, ite_false, zero_add,
      show 2 ≤ n.succ.succ by omega, ite_true, hd, artinHasseTail,
      PowerSeries.coeff_trunc, PowerSeries.coeff_mk]

private theorem factor_eval [Algebra B A] (e : PowerSeries B) (r : ℕ)
    (h0 : PowerSeries.coeff 0 e = 1) (h1 : PowerSeries.coeff 1 e = 1) (a : A) :
    (artinHasseFactor e r).eval₂ (algebraMap B A) a = coordinateExp (artinHasseTail e r) a := by
  rw [artinHasseFactor_normalized e r h0 h1]
  change Polynomial.eval₂RingHom (algebraMap B A) a _ = _
  simp [coordinateExp]

private theorem principal_isUnit (I : Ideal A) {r : ℕ} (hI : I ^ r = ⊥)
    {a : A} (ha : a - 1 ∈ I) : IsUnit a := by
  have hz : (a - 1) ^ r = 0 := by simpa [hI] using Ideal.pow_mem_pow ha r
  have hn : IsNilpotent (a - 1) := ⟨r, hz⟩
  convert hn.isUnit_one_add using 1
  ring

private theorem map_ringInverse (f : A →+* C) {a : A} (ha : IsUnit a) :
    f (Ring.inverse a) = Ring.inverse (f a) := by
  obtain ⟨u, rfl⟩ := ha
  rw [Ring.inverse_unit]
  change (↑(Units.map (f : A →* C) u⁻¹) : C) =
    Ring.inverse (↑(Units.map (f : A →* C) u) : C)
  simp only [map_inv, Ring.inverse_unit]

private theorem inverse_principal (I : Ideal A) {r : ℕ} (hI : I ^ r = ⊥)
    {a : A} (ha : a - 1 ∈ I) : Ring.inverse a - 1 ∈ I := by
  let f := Ideal.Quotient.mk I
  have hf : f a = 1 := by
    apply sub_eq_zero.mp
    rw [← map_one f, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact ha
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change f (Ring.inverse a - 1) = 0
  rw [map_sub, map_ringInverse f (principal_isUnit I hI ha), hf, Ring.inverse_one, map_one, sub_self]

omit [Fact p.Prime] in
private theorem curve_range [Algebra B A] (e : PowerSeries B) (r : ℕ)
    (h0 : PowerSeries.coeff 0 e = 1) {x : WittVector p A}
    (n : ℕ) (hn : ∀ i ≥ n, x.coeff i = 0) :
    positiveCurve e r x = ∏ i ∈ Finset.range n, (artinHasseFactor e r).eval₂
      ((Polynomial.C : A →+* Polynomial A).comp (algebraMap B A))
      (Polynomial.C (x.coeff i) * Polynomial.X ^ (p ^ i)) := by
  apply finprod_eq_prod_of_mulSupport_subset
  intro i hi
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra! hni
  apply hi
  dsimp only
  rw [hn i hni, map_zero, zero_mul, Polynomial.eval₂_at_zero, artinHasseFactor,
    PowerSeries.coeff_trunc, if_pos (by omega), h0, map_one]

omit [Fact p.Prime] in
/-- Evaluation at one of Zink's curve is the reciprocal of the descended map. -/
theorem zinkHex_eq_inverse [Algebra B A] (e : PowerSeries B) (r : ℕ)
    (h0 : PowerSeries.coeff 0 e = 1) (h1 : PowerSeries.coeff 1 e = 1)
    (I : Ideal A) (hI : I ^ (r + 2) = ⊥) (x : WittVector p A) (hx : FiniteWitt I x) :
    zinkHex e r x = Ring.inverse (hex (artinHasseTail e r) x) := by
  obtain ⟨n, hn⟩ := hx.2
  let J := I.map (Polynomial.C : A →+* Polynomial A)
  have hJ : J ^ (r + 2) = ⊥ := by
    change (I.map (Polynomial.C : A →+* Polynomial A)) ^ (r + 2) = ⊥
    rw [← Ideal.map_pow, hI, Ideal.map_bot]
  have hcoord (i : ℕ) : Polynomial.C (x.coeff i) * Polynomial.X ^ (p ^ i) ∈ J :=
    J.mul_mem_right _ (Ideal.mem_map_of_mem _ (hx.1 i))
  have hfactor (i : ℕ) :
      (artinHasseFactor e r).eval₂
        ((Polynomial.C : A →+* Polynomial A).comp (algebraMap B A))
        (Polynomial.C (x.coeff i) * Polynomial.X ^ (p ^ i)) =
      coordinateExp (artinHasseTail e r) (Polynomial.C (x.coeff i) * Polynomial.X ^ (p ^ i)) :=
    factor_eval e r h0 h1 _
  have hu : IsUnit (positiveCurve e r x) := by
    rw [curve_range e r h0 n hn]
    simp_rw [hfactor]
    have hu (i : ℕ) : IsUnit
        (coordinateExp (artinHasseTail e r)
          (Polynomial.C (x.coeff i) * Polynomial.X ^ (p ^ i))) :=
      principal_isUnit J hJ (coordinate_mem J _ (hcoord i))
    suffices ∀ m : ℕ, IsUnit (∏ i ∈ Finset.range m, coordinateExp (artinHasseTail e r)
        (Polynomial.C (x.coeff i) * Polynomial.X ^ (p ^ i))) from this n
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.prod_range_succ]; exact ih.mul (hu m)
  let f := Polynomial.evalRingHom (1 : A)
  have hf (a : A) (m : ℕ) : f (Polynomial.C a * Polynomial.X ^ m) = a := by
    simp [f]
  have heval : f (positiveCurve e r x) = hex (artinHasseTail e r) x := by
    rw [curve_range e r h0 n hn, hex_range _ n hn, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [hfactor]
    let g : Polynomial A →ₐ[B] A :=
      { toRingHom := f
        commutes' := fun b => by simp [f] }
    change g _ = _
    rw [coordinate_map g, show g (Polynomial.C (x.coeff i) * Polynomial.X ^ (p ^ i)) =
        x.coeff i from hf _ _]
  change f (Ring.inverse (positiveCurve e r x)) = _
  rw [map_ringInverse f hu, heval]

private theorem exact_congr {I : Ideal A} {H K : WittVector p A → A}
    (h : GroupExact p I H) (he : ∀ x, FiniteWitt I x → H x = K x) : GroupExact p I K := by
  refine ⟨h.difference_closed, h.difference_inj, ?_, ?_, ?_, h.zero, h.add, h.neg,
    h.difference_add, (he 0 h.zero).symm.trans h.map_zero, ?_⟩
  · intro x hx
    rw [← he x hx]
    exact h.principal x hx
  · intro y hy
    rw [← he y hy]
    exact h.kernel y hy
  · intro u hu
    obtain ⟨x, hx, hxu⟩ := h.onto u hu
    exact ⟨x, hx, (he x hx).symm.trans hxu⟩
  · intro x y hx hy
    rw [← he (x + y) (h.add x y hx hy), ← he x hx, ← he y hy]
    exact h.map_add x y hx hy

private theorem exact_inverse {I : Ideal A} {r : ℕ} {H : WittVector p A → A}
    (hI : I ^ r = ⊥) (h : GroupExact p I H) :
    GroupExact p I (fun x => Ring.inverse (H x)) := by
  refine ⟨h.difference_closed, h.difference_inj, ?_, ?_, ?_, h.zero, h.add, h.neg,
    h.difference_add, by rw [h.map_zero, Ring.inverse_one], ?_⟩
  · exact fun x hx => inverse_principal I hI (h.principal x hx)
  · intro y hy
    have hu := principal_isUnit I hI (h.principal y hy)
    rw [← h.kernel y hy]
    constructor
    · intro he
      simpa only [Ring.inverse_inverse hu, Ring.inverse_one] using congrArg Ring.inverse he
    · intro he
      rw [he, Ring.inverse_one]
  · intro u hu
    obtain ⟨x, hx, hxu⟩ := h.onto _ (inverse_principal I hI hu)
    exact ⟨x, hx, by rw [hxu, Ring.inverse_inverse (principal_isUnit I hI hu)]⟩
  · intro x y hx hy
    simp only [h.map_add x y hx hy, Ring.mul_inverse_rev, mul_comm]

/-- The additive subgroup of Witt vectors on the nilpotent ideal with finite support. -/
def wittSubgroup {I : Ideal A} {H : WittVector p A → A} (h : GroupExact p I H) :
    AddSubgroup (WittVector p A) where
  carrier := {x | FiniteWitt I x}
  zero_mem' := h.zero
  add_mem' := h.add _ _
  neg_mem' := h.neg _

/-- The group of units that reduce to one modulo the nilpotent ideal. -/
def principalUnitSubgroup (I : Ideal A) : Subgroup Aˣ :=
  (Units.map ((Ideal.Quotient.mk I).toMonoidHom)).ker

/-- The exactness witness defines a group homomorphism into the principal units. -/
noncomputable def principalUnitHom {I : Ideal A} {H : WittVector p A → A} {r : ℕ}
    (hI : I ^ r = ⊥) (h : GroupExact p I H) :
    ↥(wittSubgroup h) →+ Additive ↥(principalUnitSubgroup I) where
  toFun x := by
    let hu := principal_isUnit I hI (h.principal x x.property)
    refine Additive.ofMul ⟨hu.unit, ?_⟩
    change Units.map ((Ideal.Quotient.mk I).toMonoidHom) hu.unit = 1
    apply Units.ext
    change Ideal.Quotient.mk I (↑hu.unit : A) = 1
    rw [hu.unit_spec]
    apply sub_eq_zero.mp
    rw [← map_one (Ideal.Quotient.mk I), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact h.principal x x.property
  map_zero' := by
    apply Subtype.ext
    apply Units.ext
    exact (IsUnit.unit_spec _).trans h.map_zero
  map_add' x y := by
    apply Subtype.ext
    apply Units.ext
    change (↑(principal_isUnit I hI (h.principal _ (x + y).property)).unit : A) =
      (↑(principal_isUnit I hI (h.principal _ x.property)).unit : A) *
      (↑(principal_isUnit I hI (h.principal _ y.property)).unit : A)
    simp only [IsUnit.unit_spec]
    exact h.map_add x y x.property y.property

/-- Right multiplication by $F-1$ as an additive endomorphism of the Witt subgroup. -/
noncomputable def differenceHom {I : Ideal A} {H : WittVector p A → A}
    (h : GroupExact p I H) : ↥(wittSubgroup h) →+ ↥(wittSubgroup h) where
  toFun x := ⟨difference x, h.difference_closed x x.property⟩
  map_zero' := Subtype.ext (by simp [difference])
  map_add' x y := Subtype.ext (h.difference_add x y)

section Unitalization

variable (B N : Type) [CommRing B] [NonUnitalCommRing N] [Module B N]
  [IsScalarTower B N N] [SMulCommClass B N N]

/-- The nonunital ring underlying the augmentation ideal is the original ring. -/
def augmentationEquiv : N ≃+* ↥(augmentationIdeal B N) where
  toFun a := ⟨Unitization.inr a, rfl⟩
  invFun a := a.val.toProd.2
  left_inv _ := rfl
  right_inv a := Subtype.ext (Unitization.ext a.property.symm rfl)
  map_add' a b := Subtype.ext (map_add (Unitization.inrHom B B N) a b)
  map_mul' a b := Subtype.ext (Unitization.inr_mul B a b)

/-- The augmentation identification also preserves the scalar action. -/
theorem augmentationEquiv_smul (b : B) (a : N) :
    ((augmentationEquiv B N (b • a) : augmentationIdeal B N) : Unitization B N) =
      b • ((augmentationEquiv B N a : augmentationIdeal B N) : Unitization B N) :=
  (Unitization.inrHom B B N).map_smul b a

private theorem augmentation_pow (n : ℕ) (hn : NilpotentProducts B N n) :
    augmentationIdeal B N ^ n = ⊥ := by
  classical
  let S (k : ℕ) : Set (Unitization B N) :=
    Set.range fun x : Fin k → N => ∏ i, Unitization.inr (R := B) (x i)
  have hS : ∀ k, augmentationIdeal B N ^ k = Ideal.span (S k) := by
    intro k
    induction k with
    | zero =>
      have hzero : S 0 = {1} := by ext z; simp [S, Set.range_const]
      rw [pow_zero, hzero, Ideal.span_singleton_one, Ideal.one_eq_top]
    | succ k ih =>
      have hspan : Ideal.span (S 1) = augmentationIdeal B N := by
        have hset : S 1 = (augmentationIdeal B N : Set (Unitization B N)) := by
          ext z
          change (∃ x : Fin 1 → N, (∏ i, Unitization.inr (R := B) (x i)) = z) ↔
            z ∈ augmentationIdeal B N
          simp only [Fin.prod_univ_one]
          constructor
          · rintro ⟨x, rfl⟩
            rfl
          · intro hz
            obtain ⟨a, ha⟩ := (augmentationEquiv B N).surjective ⟨z, hz⟩
            exact ⟨fun _ => a, congrArg (fun v : augmentationIdeal B N => (v : Unitization B N)) ha⟩
        rw [hset, Ideal.span_eq]
      rw [pow_succ', ih, ← hspan, Ideal.span_mul_span]
      congr 1
      ext z
      rw [Set.mem_mul]
      constructor
      · rintro ⟨a, ⟨x, rfl⟩, b, ⟨y, rfl⟩, rfl⟩
        exact ⟨Fin.cons (x 0) y, by simp [Fin.prod_univ_succ]⟩
      · rintro ⟨x, rfl⟩
        exact ⟨_, ⟨fun _ => x 0, rfl⟩, _, ⟨fun i => x i.succ, rfl⟩,
          by simp [Fin.prod_univ_succ]⟩
  rw [hS]
  exact eq_bot_iff.mpr (Ideal.span_le.mpr (by
    rintro _ ⟨x, rfl⟩
    simpa using hn x))

end Unitalization

end ZinkDescent

open ZinkDescent in
theorem OMA.solution : type_of% @OMA.S_mo_511783.main := by
  intro p _ e he r rat N _ _ _ _ hN
  obtain ⟨h0, h1⟩ := integral_initial p e he
  have hrat (C : Type) [CommRing C] [Algebra ℚ C] [Algebra (LocalIntegers p) C]
      [IsScalarTower (LocalIntegers p) ℚ C] (J : Ideal C) (hJ : J ^ (r + 2) = ⊥) :
      SequenceExact p (artinHasseTail e r) J := by
    apply exact_congr (exact_inverse hJ (rat C J hJ))
    intro x hx
    rw [zinkHex_eq_inverse e r h0 h1 J hJ x hx,
      Ring.inverse_inverse (principal_isUnit J hJ (hex_mem J _ hx))]
  have hI := augmentation_pow (LocalIntegers p) N (r + 2) hN
  have hp : Function.Injective (algebraMap (LocalIntegers p) ℚ) := localToRat_injective p
  have h := descend hp (artinHasseTail e r) (r + 2) (by omega) hrat _ hI
  exact exact_congr (exact_inverse hI h) (fun x hx =>
    (zinkHex_eq_inverse e r h0 h1 _ hI x hx).symm)
