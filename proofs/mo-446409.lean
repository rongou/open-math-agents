import OMAStatements.S_mo_446409

open OMA.S_mo_446409
open IsDedekindDomain

open scoped nonZeroDivisors

namespace Mo446409

abbrev R := GaussianInt
abbrev K := FractionRing R
abbrev V := HeightOneSpectrum R
abbrev Q := Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range
abbrev A := FractionalIdeal R⁰ K
abbrev G := ↥(selmerGroup (K := K) (S := S) (n := 2))

lemma count_val (v : V) (x : Kˣ) :
    Multiplicative.toAdd (v.valuationOfNeZero x) =
      -FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ (x : K)) := by
  let d := IsLocalization.sec R⁰ (x : K)
  have hd : algebraMap R K (d.2 : R) ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective R K) d.2.property
  have hx : (x : K) = (algebraMap R K (d.2 : R))⁻¹ * algebraMap R K d.1 := by
    rw [mul_comm, ← div_eq_mul_inv, eq_div_iff hd]
    exact IsLocalization.sec_spec R⁰ (x : K)
  have hspan : FractionalIdeal.spanSingleton R⁰ (x : K) =
      FractionalIdeal.spanSingleton R⁰ (algebraMap R K (d.2 : R))⁻¹ *
        ((Ideal.span {d.1} : Ideal R) : A) := by
    rw [FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_mul_spanSingleton, ← hx]
  rw [FractionalIdeal.count_well_defined K v
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr x.ne_zero) hspan]
  change -(_ : ℤ) - _ = -(_ - _)
  dsimp only [d]
  omega

lemma mod_val (v : V) (x : Kˣ) :
    (v.valuationOfNeZeroMod 2 (x : Q)).toAdd =
      ((Multiplicative.toAdd (v.valuationOfNeZero x) : ℤ) : ZMod 2) := by
  rfl

lemma val_count (v : V) (x : Kˣ) :
    (v.valuationOfNeZeroMod 2 (x : Q)).toAdd =
      ((-FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ (x : K)) : ℤ) :
        ZMod 2) := by
  rw [mod_val, count_val]

lemma prime_of_norm {x : R} (h : Nat.Prime x.norm.natAbs) : Prime x := by
  apply irreducible_iff_prime.mp
  refine ⟨?_, ?_⟩
  · intro hx
    exact h.ne_one (Zsqrtd.norm_eq_one_iff.mpr hx)
  · intro a b hab
    have hh : a.norm.natAbs * b.norm.natAbs = x.norm.natAbs := by
      rw [hab, Zsqrtd.norm_mul, Int.natAbs_mul]
    rcases (Nat.dvd_prime h).mp (Dvd.intro b.norm.natAbs hh) with ha | ha
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp ha)
    · exact Or.inr (Zsqrtd.norm_eq_one_iff.mp (by nlinarith [h.pos]))

def gi : R := ⟨0, 1⟩

def pi (j : Fin 3) : R := ![⟨1, 1⟩, ⟨4, 1⟩, ⟨4, -1⟩] j

lemma pi_prime (j : Fin 3) : Prime (pi j) := by
  apply prime_of_norm
  fin_cases j <;> first | exact (by decide : Nat.Prime 2) | exact (by decide : Nat.Prime 17)

def place (j : Fin 3) : V :=
  ⟨Ideal.span {pi j}, Ideal.span_singleton_prime (pi_prime j).ne_zero |>.mpr (pi_prime j),
    by simpa using (pi_prime j).ne_zero⟩

lemma two_factor : (2 : R) = pi 0 * pi 0 * (-gi) := by decide

lemma seventeen_factor : (17 : R) = pi 1 * pi 2 := by decide

lemma place_inj : Function.Injective place := by
  intro j k hjk
  have h : pi j ∈ (place k).asIdeal := hjk ▸ Ideal.subset_span (by simp)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h
  have hr := congrArg Zsqrtd.re hc
  have hi := congrArg Zsqrtd.im hc
  fin_cases j <;> fin_cases k <;> first | rfl |
    (norm_num [pi, Zsqrtd.re_mul, Zsqrtd.im_mul] at hr hi; omega)

lemma place_mem (j : Fin 3) : place j ∈ S := by
  have h : pi j ∈ (place j).asIdeal := Ideal.subset_span (by simp)
  change (2 : R) ∈ (place j).asIdeal ∨ (17 : R) ∈ (place j).asIdeal
  rw [two_factor, seventeen_factor]
  fin_cases j
  · exact Or.inl (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h))
  · exact Or.inr (Ideal.mul_mem_right _ _ h)
  · exact Or.inr (Ideal.mul_mem_left _ _ h)

lemma place_eq_of_mem (v : V) (j : Fin 3) (h : pi j ∈ v.asIdeal) : place j = v := by
  apply HeightOneSpectrum.ext
  exact (place j).isMaximal.eq_of_le v.isPrime.ne_top
    (Ideal.span_le.mpr (by simpa using h))

lemma place_surj (v : V) (hv : v ∈ S) : ∃ j, place j = v := by
  change (2 : R) ∈ v.asIdeal ∨ (17 : R) ∈ v.asIdeal at hv
  rw [two_factor, seventeen_factor] at hv
  rcases hv with h | h
  · rcases v.isPrime.mem_or_mem h with h | h
    · rcases v.isPrime.mem_or_mem h with h | h <;> exact ⟨0, place_eq_of_mem v 0 h⟩
    · have hgi : (-gi) * gi = (1 : R) := by decide
      have hh := Ideal.mul_mem_right gi v.asIdeal h
      rw [hgi] at hh
      exact (v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hh isUnit_one)).elim
  · rcases v.isPrime.mem_or_mem h with h | h
    · exact ⟨1, place_eq_of_mem v 1 h⟩
    · exact ⟨2, place_eq_of_mem v 2 h⟩

lemma exists_counts (e : V → ℤ) (he : ∀ᶠ v in Filter.cofinite, e v = 0) :
    ∃ x : Kˣ, ∀ v, FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ (x : K)) =
      e v := by
  classical
  let J : A := ∏ᶠ v : V, (v.asIdeal : A) ^ e v
  have hcount (v : V) : FractionalIdeal.count K v J = e v :=
    FractionalIdeal.count_finprod K v e he
  have hJ : J ≠ 0 := by
    intro hz
    have hzero (v : V) : e v = 0 := by
      rw [← hcount v, hz, FractionalIdeal.count_zero]
    have hone : J = 1 := by
      simp only [J, hzero, zpow_zero, finprod_one]
    exact one_ne_zero (hone.symm.trans hz)
  obtain ⟨x, hx⟩ := (FractionalIdeal.isPrincipal_iff J).mp (FractionalIdeal.isPrincipal J)
  have hx0 : x ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.mp (hx ▸ hJ)
  refine ⟨Units.mk0 x hx0, fun v => ?_⟩
  change FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ x) = e v
  rw [← hx]
  exact hcount v

lemma count_ext {I J : A} (hI : I ≠ 0) (hJ : J ≠ 0)
    (h : ∀ v, FractionalIdeal.count K v I = FractionalIdeal.count K v J) : I = J := by
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' K hI,
    ← FractionalIdeal.finprod_heightOneSpectrum_factorization' K hJ]
  exact finprod_congr fun v => by rw [h v]

abbrev G0 := ↥(selmerGroup (R := R) (K := K) (S := ∅) (n := 2))

lemma fromUnit_surj :
    Function.Surjective (selmerGroup.fromUnit : Rˣ →* G0) := by
  intro b
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (powMonoidHom 2 : Kˣ →* Kˣ).range b.val
  change (x : Q) = b.val at hx
  let I : A := FractionalIdeal.spanSingleton R⁰ (x : K)
  have hI : I ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.mpr x.ne_zero
  have he (v : V) : (2 : ℤ) ∣ FractionalIdeal.count K v I := by
    have h := b.property v (Set.notMem_empty v)
    rw [← hx] at h
    have h' := val_count v x
    rw [h] at h'
    have hz : ((-FractionalIdeal.count K v I : ℤ) : ZMod 2) = 0 := h'.symm
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    omega
  obtain ⟨y, hy⟩ := exists_counts (fun v => FractionalIdeal.count K v I / 2)
    ((FractionalIdeal.finite_factors I).mono fun v hv => by rw [hv]; decide)
  have hspan : FractionalIdeal.spanSingleton R⁰ ((y : K) ^ 2) = I := by
    apply count_ext (FractionalIdeal.spanSingleton_ne_zero_iff.mpr (pow_ne_zero _ y.ne_zero)) hI
    intro v
    rw [← FractionalIdeal.spanSingleton_pow, FractionalIdeal.count_pow, hy]
    have := he v
    norm_num
    omega
  obtain ⟨u, hu⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp hspan
  have hu' : Units.map (algebraMap R K).toMonoidHom u * y ^ 2 = x := by
    apply Units.ext
    change (algebraMap R K) (u : R) * (y : K) ^ 2 = (x : K)
    change (↑u : R) • (y : K) ^ 2 = (x : K) at hu
    simpa only [Algebra.smul_def] using hu
  refine ⟨u, Subtype.ext ?_⟩
  change ((Units.map (algebraMap R K).toMonoidHom u : Kˣ) : Q) = b.val
  rw [← hx, ← hu', QuotientGroup.mk_mul]
  have hs : ((y ^ 2 : Kˣ) : Q) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨y, rfl⟩
  rw [hs]
  exact (mul_one (M := Q) _).symm

abbrev M := Multiplicative (ZMod 2)

lemma val_surj : Function.Surjective (selmerGroup.valuation : G →* (S → M)) := by
  classical
  intro f
  let e (v : V) : ℤ := if hv : v ∈ S then -(f ⟨v, hv⟩).toAdd.val else 0
  have hS : S.Finite := by
    apply (Set.finite_range place).subset
    exact fun v hv => place_surj v hv
  have he : ∀ᶠ v in Filter.cofinite, e v = 0 := by
    filter_upwards [hS.compl_mem_cofinite] with v hv
    exact dif_neg hv
  obtain ⟨x, hx⟩ := exists_counts e he
  have hval (v : V) : (v.valuationOfNeZeroMod 2 (x : Q)).toAdd = ((-e v : ℤ) : ZMod 2) := by
    rw [val_count, hx]
  have hmem : (x : Q) ∈ (selmerGroup (K := K) (S := S) (n := 2)) := by
    intro v hv
    change (v.valuationOfNeZeroMod 2 (x : Q)).toAdd = (0 : ZMod 2)
    rw [hval v, show e v = 0 from dif_neg hv]
    rfl
  refine ⟨⟨(x : Q), hmem⟩, ?_⟩
  funext v
  change (v.val.valuationOfNeZeroMod 2 (x : Q)).toAdd = (f v).toAdd
  rw [hval, show e v.val = -(↑(f v).toAdd.val : ℤ) from dif_pos v.property]
  simp

lemma subgroup_card (f : G →* (S → M)) (hf : Function.Surjective f) :
    Nat.card G = Nat.card (S → M) * Nat.card f.ker := by
  rw [← f.ker.index_mul_card]
  change Nat.card (G ⧸ f.ker) * Nat.card f.ker = _
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv]

lemma val_card : Nat.card (S → M) = 8 := by
  classical
  let e : Fin 3 ≃ S := Equiv.ofBijective (fun j => ⟨place j, place_mem j⟩)
    ⟨fun _ _ h => place_inj (congrArg Subtype.val h),
     fun ⟨v, hv⟩ => by
       obtain ⟨j, hj⟩ := place_surj v hv
       exact ⟨j, Subtype.ext hj⟩⟩
  rw [Nat.card_congr (Equiv.arrowCongr e.symm (Equiv.refl M))]
  change Nat.card (Fin 3 → ZMod 2) = 8
  simp [Nat.card_eq_fintype_card, Fintype.card_pi]

def iu : Rˣ := ⟨gi, -gi, by decide, by decide⟩

lemma unit_cases (u : Rˣ) : u = 1 ∨ u = -1 ∨ u = iu ∨ u = (-1) * iu := by
  let a := (u : R).re
  let b := (u : R).im
  have hn := Zsqrtd.norm_eq_one_iff.mpr u.isUnit
  have hh : (u : R).norm = 1 := by
    rw [← GaussianInt.abs_natCast_norm, hn]
    rfl
  change a * a - (-1) * b * b = 1 at hh
  have ha₁ : -1 ≤ a := by nlinarith [sq_nonneg (a + 1), sq_nonneg b]
  have ha₂ : a ≤ 1 := by nlinarith [sq_nonneg (a - 1), sq_nonneg b]
  have hb₁ : -1 ≤ b := by nlinarith [sq_nonneg (b + 1), sq_nonneg a]
  have hb₂ : b ≤ 1 := by nlinarith [sq_nonneg (b - 1), sq_nonneg a]
  have hchoose (w : Rˣ) (ha : a = (w : R).re) (hb : b = (w : R).im) : u = w :=
    Units.ext (Zsqrtd.ext ha hb)
  interval_cases a <;> interval_cases b <;> norm_num at hh <;>
    first
    | exact Or.inl (hchoose 1 rfl rfl)
    | exact Or.inr (Or.inl (hchoose (-1) rfl rfl))
    | exact Or.inr (Or.inr (Or.inl (hchoose iu rfl rfl)))
    | exact Or.inr (Or.inr (Or.inr (hchoose ((-1) * iu) rfl rfl)))

lemma unit_card : Nat.card G0 = 2 := by
  classical
  let : Fact (0 < (2 : ℕ)) := ⟨by decide⟩
  let f : Rˣ →* G0 := selmerGroup.fromUnit
  have hk : f.ker = (powMonoidHom 2 : Rˣ →* Rˣ).range := selmerGroup.fromUnit_ker
  have hsq : iu ^ 2 = (-1 : Rˣ) := by
    apply Units.ext
    decide
  have hneg : f (-1) = 1 := by
    change (-1 : Rˣ) ∈ f.ker
    rw [hk]
    exact ⟨iu, hsq⟩
  have hne : f iu ≠ 1 := by
    intro hi
    have hh : iu ∈ f.ker := hi
    rw [hk] at hh
    obtain ⟨u, hu⟩ := hh
    change u ^ 2 = iu at hu
    rcases unit_cases u with rfl | rfl | rfl | rfl <;>
      exact (by decide : ¬ (_ : R) = _) (congrArg Units.val hu)
  let g : Bool → G0 := fun b => if b then f iu else 1
  have hg : Function.Bijective g := by
    constructor
    · intro a b h
      cases a <;> cases b <;> simp_all [g]
    · intro x
      obtain ⟨u, rfl⟩ := fromUnit_surj x
      change ∃ b, g b = f u
      rcases unit_cases u with rfl | rfl | rfl | rfl
      · exact ⟨false, (map_one f).symm⟩
      · exact ⟨false, hneg.symm⟩
      · exact ⟨true, rfl⟩
      · refine ⟨true, ?_⟩
        change f iu = f ((-1) * iu)
        rw [f.map_mul, hneg, one_mul]
  rw [← Nat.card_congr (Equiv.ofBijective g hg)]
  simp

lemma ker_card : Nat.card (selmerGroup.valuation : G →* (S → M)).ker = 2 := by
  rw [selmerGroup.valuation_ker_eq]
  let e : (selmerGroup (R := R) (K := K) (S := ∅) (n := 2)).subgroupOf
      (selmerGroup (K := K) (S := S) (n := 2)) ≃ G0 :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      invFun := fun x => ⟨⟨x.val, fun v _ => x.property v (Set.notMem_empty v)⟩, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans unit_card
end Mo446409

theorem OMA.solution : type_of% @OMA.S_mo_446409.main := by
  change Nat.card Mo446409.G = 16
  rw [Mo446409.subgroup_card _ Mo446409.val_surj, Mo446409.val_card, Mo446409.ker_card]
