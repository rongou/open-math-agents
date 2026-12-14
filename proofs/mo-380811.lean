import OMAStatements.S_mo_380811

/- Crux. Let I = (xy - z² - wt) in (ZMod 2)[t,x,y,z,w], and let w denote
   coordinate 4. For every a b c d : Chart I t 1 4, if reduceChart I t 0 4
   sends a, b, c, d to the polynomial sections x, y, z, z on Chart I t 0 4,
   respectively, then a * b ≠ c * d.
   Evaluate at (t,x,y,z,w) = (u²,u,u,0,1) modulo u³. Reducing further
   modulo u² fixes the images of a, b, c, d, and their products differ by u². -/

universe u

namespace OMA.MO380811

noncomputable section

open OMA.S_mo_380811 CategoryTheory
open MvPolynomial

private abbrev F := ULift.{u} (ZMod 2)
private abbrev R := Coordinates F.{u} 4

private abbrev t : R := X 0
private abbrev x : R := X (Fin.succ (0 : Fin 4))
private abbrev y : R := X (Fin.succ (1 : Fin 4))
private abbrev z : R := X (Fin.succ (2 : Fin 4))
private abbrev w : R := X (Fin.succ (3 : Fin 4))
private abbrev q : R := x.{u} * y.{u} - z.{u} ^ 2 - w.{u} * t.{u}
private noncomputable abbrev I : Ideal R := Ideal.span {q.{u}}

private abbrev P := Polynomial F.{u}
private abbrev U : P := Polynomial.X

private noncomputable def testMap : R.{u} →+* P :=
  (aeval ![U.{u} ^ 2, U.{u}, U.{u}, 0, 1]).toRingHom

private theorem testMap_q : testMap.{u} q.{u} = 0 := by
  simp [testMap, pow_two]

private noncomputable abbrev testIdeal (n : ℕ) : Ideal P := Ideal.span {U.{u} ^ n}
private noncomputable abbrev truncated (n : ℕ) := P.{u} ⧸ testIdeal.{u} n

private noncomputable def testThick (k n : ℕ) (h : n ≤ 2 * (k + 1)) :
    Thick I.{u} t.{u} k →+* truncated.{u} n := by
  refine Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp testMap.{u}) ?_
  have hI : I.{u} ≤ RingHom.ker ((Ideal.Quotient.mk (testIdeal.{u} n)).comp testMap.{u}) := by
    apply Ideal.span_le.mpr
    simpa [Set.singleton_subset_iff, RingHom.mem_ker, testMap_q.{u}]
  have ht : Ideal.span {t.{u} ^ (k + 1)} ≤
      RingHom.ker ((Ideal.Quotient.mk (testIdeal.{u} n)).comp testMap.{u}) := by
    apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    change Ideal.Quotient.mk (testIdeal.{u} n) (testMap.{u} (t.{u} ^ (k + 1))) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, map_pow]
    have he : testMap.{u} t.{u} = U.{u} ^ 2 := by simp [testMap]
    rw [he, ← pow_mul]
    exact pow_dvd_pow U.{u} h
  exact fun f hf => (sup_le hI ht) hf

private noncomputable def testChart (k n : ℕ) (h : n ≤ 2 * (k + 1)) :
    Chart I.{u} t.{u} k 4 →+* truncated.{u} n := by
  have hs : IsUnit (testThick.{u} k n h (coordinate I.{u} t.{u} k 4)) := by
    have he : testMap.{u} w.{u} = 1 := by simp [testMap]
    change IsUnit (Ideal.Quotient.mk (testIdeal.{u} n) (testMap.{u} w.{u}))
    rw [he, map_one]
    exact isUnit_one
  refine IsLocalization.Away.lift (R := Thick I.{u} t.{u} k)
    (S := Chart I.{u} t.{u} k 4) (P := truncated.{u} n)
    (coordinate I.{u} t.{u} k 4) (g := testThick.{u} k n h) ?_
  exact hs

private theorem testChart_polynomial (k n : ℕ) (h : n ≤ 2 * (k + 1)) (f : R.{u}) :
    testChart.{u} k n h (polynomialOnChart I.{u} t.{u} k 4 f) = Ideal.Quotient.mk _ (testMap.{u} f) := by
  simp only [testChart, polynomialOnChart, RingHom.comp_apply, IsLocalization.Away.lift_eq]
  rfl

private noncomputable def truncReduce : truncated.{u} 3 →+* truncated.{u} 2 :=
  Ideal.Quotient.factor (by
    apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    exact Ideal.mem_span_singleton.mpr (pow_dvd_pow U.{u} (show 2 ≤ (3 : ℕ) by decide)))

private theorem chartReduce_commutes (a : Chart I.{u} t.{u} 1 4) :
    truncReduce.{u} (testChart.{u} 1 3 (by decide) a) =
      testChart.{u} 0 2 (by decide) (reduceChart I.{u} t.{u} 0 4 a) := by
  have hh : truncReduce.{u}.comp (testChart.{u} 1 3 (by decide)) =
      (testChart.{u} 0 2 (by decide)).comp (reduceChart I.{u} t.{u} 0 4) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (coordinate I.{u} t.{u} 1 4))
    apply RingHom.ext
    intro p
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := thickIdeal I.{u} t.{u} 1) p
    change truncReduce.{u} (testChart.{u} 1 3 (by decide) (polynomialOnChart I.{u} t.{u} 1 4 p)) =
      testChart.{u} 0 2 (by decide) (reduceChart I.{u} t.{u} 0 4 (polynomialOnChart I.{u} t.{u} 1 4 p))
    have hred : reduceChart I.{u} t.{u} 0 4 (polynomialOnChart I.{u} t.{u} 1 4 p) =
        polynomialOnChart I.{u} t.{u} 0 4 p := by
      simp [reduceChart, polynomialOnChart, IsLocalization.Away.map,
        IsLocalization.map_eq, reduceThick]
    rw [hred, testChart_polynomial.{u}, testChart_polynomial.{u}]
    rfl
  exact DFunLike.congr_fun hh a

private theorem x_cube : (Ideal.Quotient.mk (testIdeal.{u} 3) U.{u}) ^ 3 = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

private theorem x_square : (Ideal.Quotient.mk (testIdeal.{u} 3) U.{u}) ^ 2 ≠ 0 := by
  rw [← map_pow, Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    Polynomial.X_pow_dvd_iff]
  intro h
  have hh := h 2 (by decide)
  simpa using hh

private theorem truncReduce_zero {a : truncated.{u} 3} (ha : truncReduce.{u} a = 0) :
    ∃ b : truncated.{u} 3, a = (Ideal.Quotient.mk (testIdeal.{u} 3) U.{u}) ^ 2 * b := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  change Ideal.Quotient.mk (testIdeal.{u} 2) p = 0 at ha
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ha)
  exact ⟨Ideal.Quotient.mk _ b, by simp⟩

private theorem chart_obstruction (a b c d : Chart I.{u} t.{u} 1 4)
    (ha : reduceChart I.{u} t.{u} 0 4 a = polynomialOnChart I.{u} t.{u} 0 4 x.{u})
    (hb : reduceChart I.{u} t.{u} 0 4 b = polynomialOnChart I.{u} t.{u} 0 4 y.{u})
    (hc : reduceChart I.{u} t.{u} 0 4 c = polynomialOnChart I.{u} t.{u} 0 4 z.{u})
    (hd : reduceChart I.{u} t.{u} 0 4 d = polynomialOnChart I.{u} t.{u} 0 4 z.{u}) :
    a * b ≠ c * d := by
  let ev := testChart.{u} 1 3 (by decide)
  let u := Ideal.Quotient.mk (testIdeal.{u} 3) U.{u}
  have hu : truncReduce.{u} u = Ideal.Quotient.mk (testIdeal.{u} 2) U := rfl
  have hax : truncReduce.{u} (ev a - u) = 0 := by
    rw [map_sub, hu, chartReduce_commutes.{u}, ha, testChart_polynomial.{u}]
    simp [testMap]
  have hby : truncReduce.{u} (ev b - u) = 0 := by
    rw [map_sub, hu, chartReduce_commutes.{u}, hb, testChart_polynomial.{u}]
    simp [testMap]
  have hcz : truncReduce.{u} (ev c) = 0 := by
    rw [chartReduce_commutes.{u}, hc, testChart_polynomial.{u}]
    simp [testMap]
  have hdz : truncReduce.{u} (ev d) = 0 := by
    rw [chartReduce_commutes, hd, testChart_polynomial]
    simp [testMap]
  obtain ⟨a', ha'⟩ := truncReduce_zero.{u} hax
  obtain ⟨b', hb'⟩ := truncReduce_zero.{u} hby
  obtain ⟨c', hc'⟩ := truncReduce_zero.{u} hcz
  obtain ⟨d', hd'⟩ := truncReduce_zero.{u} hdz
  replace ha' : ev a = u ^ 2 * a' + u := (sub_eq_iff_eq_add).mp ha'
  replace hb' : ev b = u ^ 2 * b' + u := (sub_eq_iff_eq_add).mp hb'
  change ev c = u ^ 2 * c' at hc'
  change ev d = u ^ 2 * d' at hd'
  have h3 : u ^ 3 = 0 := x_cube.{u}
  have h4 : u ^ 4 = 0 := by
    calc
      u ^ 4 = u ^ 3 * u := by ring
      _ = 0 * u := congrArg (fun r => r * u) h3
      _ = 0 := zero_mul u
  intro h
  have hh := congrArg ev h
  simp only [map_mul, ha', hb', hc', hd'] at hh
  apply x_square.{u}
  change u ^ 2 = 0
  calc
    u ^ 2 = (u ^ 2 * a' + u) * (u ^ 2 * b' + u) := by
      linear_combination -(a' + b') * h3 - (a' * b') * h4
    _ = u ^ 2 * c' * (u ^ 2 * d') := hh
    _ = 0 := by linear_combination c' * d' * h4

private abbrev R₀ := Coordinates F.{u} 3
private abbrev q₀ : R₀.{u} := X 0 * X (Fin.succ (0 : Fin 3)) - X (Fin.succ (1 : Fin 3)) ^ 2
private abbrev W : R₀.{u} := X 3
private abbrev separateT := finSuccEquiv F.{u} 4

private theorem separateT_q :
    separateT.{u} q.{u} = Polynomial.C (-W.{u}) * Polynomial.X + Polynomial.C q₀.{u} := by
  change finSuccEquiv F.{u} 4 (x.{u} * y.{u} - z.{u} ^ 2 - w.{u} * t.{u}) = _
  simp only [x, y, z, w, t, map_sub, map_mul, map_pow, finSuccEquiv_X_succ, finSuccEquiv_X_zero,
    q₀, W, map_neg]
  rw [show Fin.succ (0 : Fin 3) = (1 : Fin 4) from rfl,
    show Fin.succ (1 : Fin 3) = (2 : Fin 4) from rfl]
  ring

private theorem prime_q : Prime q.{u} := by
  have hw : Prime W.{u} := X_prime
  have hnd : ¬ W.{u} ∣ q₀.{u} := by
    intro h
    have hh := map_dvd (MvPolynomial.eval (![0, 0, 1, 0] : Fin 4 → F.{u})) h
    simpa [q₀, W] using hh
  have hrel : IsRelPrime (-W.{u}) q₀.{u} := by
    apply hw.neg.irreducible.isRelPrime_iff_not_dvd.mpr
    intro h
    obtain ⟨a, ha⟩ := h
    exact hnd ⟨-a, by rw [ha]; ring⟩
  have hirr : Irreducible (separateT.{u} q.{u}) := by
    rw [separateT_q]
    exact Polynomial.irreducible_C_mul_X_add_C (neg_ne_zero.mpr hw.ne_zero) hrel
  exact ((MulEquiv.irreducible_iff separateT.{u}).mp hirr).prime

private theorem prime_q₀ : Prime q₀.{u} := by
  let v : MvPolynomial (Fin 3) F.{u} := X 0
  let r : MvPolynomial (Fin 3) F.{u} := -(X 1) ^ 2
  have hv : Prime v := X_prime
  have hn : ¬ v ∣ r := by
    intro h
    have hh := map_dvd (MvPolynomial.eval (![0, 1, 0] : Fin 3 → F.{u})) h
    simpa [v, r] using hh
  let e := finSuccEquiv F.{u} 3
  have he : e q₀.{u} = Polynomial.C v * Polynomial.X + Polynomial.C r := by
    change finSuccEquiv F.{u} 3 q₀.{u} = _
    simp only [q₀, map_sub, map_mul, map_pow, finSuccEquiv_X_succ, finSuccEquiv_X_zero, v, r, map_neg]
    ring
  have hirr : Irreducible (e q₀.{u}) := by
    rw [he]
    exact Polynomial.irreducible_C_mul_X_add_C hv.ne_zero
      (hv.irreducible.isRelPrime_iff_not_dvd.mpr hn)
  exact ((MulEquiv.irreducible_iff e).mp hirr).prime

private def dropT : R.{u} →+* R₀.{u} :=
  Polynomial.constantCoeff.comp separateT.{u}.toRingEquiv.toRingHom

private theorem dropT_ker : RingHom.ker dropT.{u} = Ideal.span {t.{u}} := by
  ext f
  change separateT.{u} f ∈ RingHom.ker Polynomial.constantCoeff ↔ _
  rw [Polynomial.ker_constantCoeff, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  have ht : separateT.{u} t.{u} = Polynomial.X := finSuccEquiv_X_zero
  rw [← ht]
  constructor
  · intro h
    simpa using map_dvd separateT.{u}.symm h
  · exact map_dvd separateT.{u}

private theorem prime_section : (thickIdeal I.{u} t.{u} 0).IsPrime := by
  have hsurj : Function.Surjective dropT.{u} :=
    Polynomial.constantCoeff_surjective.comp separateT.{u}.surjective
  have hq : dropT.{u} q.{u} = q₀.{u} := by
    change Polynomial.constantCoeff (separateT.{u} q.{u}) = _
    have hX : Polynomial.constantCoeff (Polynomial.X : Polynomial R₀.{u}) = 0 := by
      simp [Polynomial.constantCoeff_apply]
    rw [separateT_q, map_add, map_mul, hX, mul_zero, zero_add]
    exact Polynomial.coeff_C_zero
  have hm : I.{u}.map dropT.{u} = Ideal.span {q₀.{u}} := by
    rw [Ideal.map_span, Set.image_singleton, hq]
  have hcomap : (Ideal.span {q₀.{u}}).comap dropT.{u} = thickIdeal I.{u} t.{u} 0 := by
    rw [← hm, Ideal.comap_map_of_surjective _ hsurj, ← RingHom.ker_eq_comap_bot, dropT_ker]
    change I.{u} ⊔ Ideal.span {t.{u}} = I.{u} ⊔ Ideal.span {t.{u} ^ (0 + 1)}
    rw [Nat.zero_add, pow_one]
  rw [← hcomap]
  letI : (Ideal.span {q₀.{u}}).IsPrime :=
    (Ideal.span_singleton_prime prime_q₀.{u}.ne_zero).mpr prime_q₀.{u}
  exact Ideal.IsPrime.comap dropT.{u}

private theorem hyperplane : HyperplaneSection I.{u} t.{u} := by
  let G := homogeneousSubmodule (Fin 5) F.{u}
  letI : GradedAlgebra G := MvPolynomial.gradedAlgebra
  have hI : I.{u}.IsHomogeneous G := by
    apply Ideal.homogeneous_span
    intro f hf
    obtain rfl := Set.mem_singleton_iff.mp hf
    refine ⟨2, ?_⟩
    exact (((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).sub
      (isHomogeneous_X_pow _ 2)).sub ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _))
  have ht : t.{u}.IsHomogeneous 1 := isHomogeneous_X _ _
  have hT : (Ideal.span {t.{u}}).IsHomogeneous G := by
    apply Ideal.homogeneous_span
    intro f hf
    obtain rfl := Set.mem_singleton_iff.mp hf
    exact ⟨1, ht⟩
  let J := thickIdeal I.{u} t.{u} 0
  have hJ : J.IsPrime := prime_section.{u}
  have hJhom : J.IsHomogeneous G := by
    simpa only [J, thickIdeal, Nat.zero_add, pow_one] using hI.sup hT
  have hw : w.{u} ∉ J := by
    let ev := MvPolynomial.eval (![0, 0, 0, 0, 1] : Fin 5 → F.{u})
    have hk : J ≤ RingHom.ker ev := by
      apply sup_le
      · apply Ideal.span_le.mpr
        simp [Set.singleton_subset_iff, RingHom.mem_ker, ev, q, x, y, z, w, t]
      · apply Ideal.span_le.mpr
        simp [Set.singleton_subset_iff, RingHom.mem_ker, ev, t]
    intro h
    have he : ev w.{u} = 0 := hk h
    simpa [ev, w] using he
  refine ⟨fun f hf d => homogeneousComponent_mem_of_mem hI hf d,
    (Ideal.span_singleton_prime prime_q.{u}.ne_zero).mpr prime_q.{u}, ht, ?_,
    ⟨J, fun f hf d => homogeneousComponent_mem_of_mem hJhom hf d, hJ, ⟨4, hw⟩, ?_⟩⟩
  · intro h
    have hd := Ideal.mem_span_singleton.mp h
    have he := map_dvd (MvPolynomial.eval (![1, 0, 0, 0, 0] : Fin 5 → F.{u})) hd
    simpa [q, x, y, z, w, t] using he
  · intro f
    constructor
    · intro hf i
      exact ⟨0, by simpa using hf⟩
    · intro h
      obtain ⟨m, hm⟩ := h 4
      exact (hJ.mem_or_mem hm).resolve_left (fun hp => hw (hJ.mem_of_pow_mem m hp))

private abbrev line (depth : WithTop ℕ) (a : ℕ) : SplitBundles I.{u} t.{u} depth :=
  ⟨[a]⟩

private abbrev entry {depth : WithTop ℕ} {a b : ℕ}
    (f : line.{u} depth a ⟶ line.{u} depth b) : ChartFamily I.{u} t.{u} depth :=
  f.1 0 0

private theorem entry_comp {depth : WithTop ℕ} {a b c : ℕ}
    (f : line.{u} depth a ⟶ line.{u} depth b) (g : line.{u} depth b ⟶ line.{u} depth c) :
    entry (f ≫ g) = entry f * entry g := by
  change (∑ i : Fin 1, f.1 0 i * g.1 i 0) = _
  exact Fin.sum_univ_one _

private def coordHom (a : ℕ) (i : Fin 5) : line.{u} 0 a ⟶ line.{u} 0 (a + 1) := by
  refine ⟨fun _ _ k j => polynomialOnChart I.{u} t.{u} k.1 j (X i), ?_⟩
  intro p r
  have hp : p = 0 := Fin.eq_zero p
  have hr : r = 0 := Fin.eq_zero r
  subst p
  subst r
  have hd : (((line.{u} 0 (a + 1)).twists.get 0 : ℕ) : ℤ) -
      (((line.{u} 0 a).twists.get 0 : ℕ) : ℤ) = 1 := by
    change ((a + 1 : ℕ) : ℤ) - (a : ℤ) = 1
    omega
  rw [hd]
  refine ⟨?_, ?_, ?_⟩
  · intro k j l
    simp only [polynomialOnChart, RingHom.comp_apply, restrictLeft, restrictRight,
      IsLocalization.Away.awayToAwayRight_eq, IsLocalization.Away.awayToAwayLeft_eq]
  · intro k hk
    simp at hk
  · intro k j
    exact ⟨0, 1, X i, by simp, isHomogeneous_X _ _, by simp⟩

private theorem coord_relation :
    coordHom.{u} 0 1 ≫ coordHom.{u} 1 2 =
      coordHom.{u} 0 3 ≫ coordHom.{u} 1 3 := by
  have hmem : x.{u} * y.{u} - z.{u} ^ 2 ∈ thickIdeal I.{u} t.{u} 0 := by
    rw [show x.{u} * y.{u} - z.{u} ^ 2 = q.{u} + w.{u} * t.{u} by ring]
    apply Ideal.add_mem
    · exact (show I.{u} ≤ thickIdeal I.{u} t.{u} 0 from le_sup_left) (Ideal.subset_span rfl)
    · apply Ideal.mul_mem_left
      refine (show Ideal.span {t.{u} ^ (0 + 1)} ≤ thickIdeal I.{u} t.{u} 0 from le_sup_right) ?_
      rw [Nat.zero_add, pow_one]
      exact Ideal.subset_span rfl
  apply Subtype.ext
  funext p r
  have hp : p = 0 := Fin.eq_zero p
  have hr : r = 0 := Fin.eq_zero r
  subst p
  subst r
  change entry (coordHom.{u} 0 1 ≫ coordHom.{u} 1 2) =
    entry (coordHom.{u} 0 3 ≫ coordHom.{u} 1 3)
  rw [entry_comp, entry_comp]
  funext k j
  have h0 : k.1 = 0 := by simpa using k.2
  have hz : polynomialOnChart I.{u} t.{u} k.1 j (x.{u} * y.{u} - z.{u} ^ 2) = 0 := by
    have hm := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [h0]
    change algebraMap (Thick I.{u} t.{u} 0) _ (Ideal.Quotient.mk _ _) = 0
    rw [hm, map_zero]
  have he := sub_eq_zero.mp (by
    simpa only [map_sub, map_mul, map_pow, pow_two] using hz)
  exact he

private theorem no_lift :
    ¬ ∃ lift : SplitBundles I.{u} t.{u} 0 ⥤ SplitBundles I.{u} t.{u} ⊤,
      lift ⋙ restriction I.{u} t.{u} = 𝟭 (SplitBundles I.{u} t.{u} 0) := by
  rintro ⟨L, hL⟩
  have hobj (a : ℕ) : L.obj (line.{u} 0 a) = line.{u} ⊤ a :=
    congrArg (fun E : SplitBundles I.{u} t.{u} 0 => (⟨E.twists⟩ : SplitBundles I.{u} t.{u} ⊤))
      (Functor.congr_obj hL (line.{u} 0 a))
  let L₁ {a b : ℕ} (f : line.{u} 0 a ⟶ line.{u} 0 b) :
      line.{u} ⊤ a ⟶ line.{u} ⊤ b :=
    eqToHom (hobj a).symm ≫ L.map f ≫ eqToHom (hobj b)
  have L₁_comp {a b c : ℕ} (f : line.{u} 0 a ⟶ line.{u} 0 b)
      (g : line.{u} 0 b ⟶ line.{u} 0 c) : L₁ (f ≫ g) = L₁ f ≫ L₁ g := by
    simp only [L₁, Functor.map_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
  have L₁_restrict {a b : ℕ} (f : line.{u} 0 a ⟶ line.{u} 0 b) :
      (restriction I.{u} t.{u}).map (L₁ f) = f := by
    have hh := Functor.congr_hom hL f
    simp only [Functor.comp_map, Functor.id_map] at hh
    simp only [L₁, Functor.map_comp, eqToHom_map, hh, Category.assoc,
      eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]
    change eqToHom (rfl : line.{u} 0 a = _) ≫ f ≫ eqToHom (rfl : line.{u} 0 b = _) = f
    simp
  let k₁ : Level ⊤ := ⟨1, le_top⟩
  let chartEntry {a b : ℕ} (f : line.{u} ⊤ a ⟶ line.{u} ⊤ b) : Chart I.{u} t.{u} 1 4 :=
    entry f k₁ 4
  have reduce_entry (a : ℕ) (i : Fin 5) :
      reduceChart I.{u} t.{u} 0 4 (chartEntry (L₁ (coordHom.{u} a i))) =
        polynomialOnChart I.{u} t.{u} 0 4 (X i) := by
    let g := L₁ (coordHom.{u} a i)
    let k₀ : Level ⊤ := ⟨0, le_top⟩
    have hc := (g.2 0 0).2.1 k₀ le_top 4
    change reduceChart I.{u} t.{u} 0 4 (entry g k₁ 4) = entry g k₀ 4 at hc
    change reduceChart I.{u} t.{u} 0 4 (entry g k₁ 4) = _
    rw [hc]
    exact congrArg (fun f : line.{u} 0 a ⟶ line.{u} 0 (a + 1) => entry f ⟨0, by simp⟩ 4)
      (L₁_restrict (coordHom.{u} a i))
  have hcomp : L₁ (coordHom.{u} 0 1) ≫ L₁ (coordHom.{u} 1 2) =
      L₁ (coordHom.{u} 0 3) ≫ L₁ (coordHom.{u} 1 3) := by
    rw [← L₁_comp, ← L₁_comp, coord_relation]
  have he := congrArg chartEntry hcomp
  change entry (_ ≫ _) k₁ 4 = entry (_ ≫ _) k₁ 4 at he
  rw [entry_comp, entry_comp] at he
  exact chart_obstruction _ _ _ _ (reduce_entry 0 1) (reduce_entry 1 2)
    (reduce_entry 0 3) (reduce_entry 1 3) he


end

end OMA.MO380811

open OMA.MO380811

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_380811.main) := by
  intro h
  exact no_lift (h (ULift (ZMod 2)) 4 I t hyperplane)
