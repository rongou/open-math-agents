import OMAStatements.S_arxiv_2002_04445

-- Crux: For every prime p and naturals e and f with e at least 4, f at least 3,
-- and p = e*f+1, if period p e generates the ring of integers of its rational
-- field, then there exist r,c in ZMod p with r of order e and
-- (1-r^j)^(2*e) = c for every natural j with 0 < j < e.

open scoped BigOperators Polynomial NumberField IntermediateField
open OMA.S_arxiv_2002_04445 NumberField

private lemma powSum {K : Type*} [Field K] {r : K} {e : ℕ}
    (hr : IsPrimitiveRoot r e) (m : ℕ) :
    (∑ j ∈ Finset.range e, (r ^ j) ^ m) = if e ∣ m then (e : K) else 0 := by
  simp_rw [pow_right_comm r]
  split_ifs with h
  · have h₁ := (hr.pow_eq_one_iff_dvd m).2 h
    simp [h₁]
  · have h₁ := mt (hr.pow_eq_one_iff_dvd m).1 h
    apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr h₁)
    rw [geom_sum_mul, ← pow_mul, mul_comm, pow_mul, hr.pow_eq_one, one_pow, sub_self]

private lemma finiteObstruction {p e : ℕ} [Fact p.Prime] (he : 4 ≤ e)
    (hp : 2 * e + 1 < p) {r c : ZMod p} (hr : IsPrimitiveRoot r e)
    (hc : ∀ j : ℕ, 0 < j → j < e → (1 - r ^ j) ^ (2 * e) = c) : False := by
  classical
  let A (k : ℕ) : ZMod p := (-1) ^ k * ((2 * e).choose k : ZMod p)
  have castne (n : ℕ) (hn : 0 < n) (hnp : n < p) : (n : ZMod p) ≠ 0 := by
    intro h
    exact (not_le_of_gt hnp) (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n p).1 h))
  have heK : (e : ZMod p) ≠ 0 := castne e (by omega) (by omega)
  have hs (k : ℕ) (hk : 0 < k) (hk' : k < e) :
      (e : ZMod p) * (A k + A (e + k)) = - c := by
    have hdk : ¬ e ∣ e-k := by
      intro hd
      exact (not_le_of_gt (show e-k < e by omega)) (Nat.le_of_dvd (by omega) hd)
    have hsum :
        (∑ j ∈ Finset.range e, (r ^ j) ^ (e - k) * (1 - r ^ j) ^ (2 * e)) = -c := by
      calc
        _ = ∑ j ∈ Finset.range e, ((r ^ j) ^ (e - k) * c - if j = 0 then c else 0) := by
          apply Finset.sum_congr rfl
          intro j hj
          rcases Nat.eq_zero_or_pos j with hj₀ | hj₀
          · subst j
            simp [show 2 * e ≠ 0 by omega]
          · simp [hj₀.ne', hc j hj₀ (Finset.mem_range.1 hj)]
        _ = -c := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, powSum hr, if_neg hdk]
          simp [show 0 < e by omega]
    have hdiv (i : ℕ) (hi : i < 2 * e + 1) :
        e ∣ (e - k + i) ↔ i = k ∨ i = e + k := by
      constructor
      · rintro ⟨q, hq⟩
        have hq₀ : q ≠ 0 := by rintro rfl; simp at hq; omega
        have hq₃ : q < 3 := by
          by_contra! h
          have hm := Nat.mul_le_mul_left e h
          omega
        interval_cases q <;> simp_all <;> omega
      · rintro (h | h)
        · subst i
          rw [show e - k + k = e by omega]
        · subst i
          rw [show e - k + (e + k) = e * 2 by omega]
          exact dvd_mul_right e 2
    have hbin (x : ZMod p) : (1-x) ^ (2*e) = ∑ i ∈ Finset.range (2*e+1), A i * x^i := by
      rw [sub_eq_neg_add, add_pow]
      apply Finset.sum_congr rfl
      intro i hi
      rw [show -x = (-1 : ZMod p) * x by ring, mul_pow]
      simp only [one_pow, mul_one, A]
      ring
    simp_rw [hbin, Finset.mul_sum] at hsum
    rw [Finset.sum_comm] at hsum
    have hinner (i : ℕ) :
        (∑ j ∈ Finset.range e, (r ^ j) ^ (e - k) * (A i * (r ^ j) ^ i)) =
          if e ∣ e - k + i then (e : ZMod p) * A i else 0 := by
      trans A i * (∑ j ∈ Finset.range e, (r ^ j) ^ (e - k + i))
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [pow_add]
        ring
      · rw [powSum hr]
        split_ifs <;> ring
    simp_rw [hinner] at hsum
    have htotal :
        (∑ i ∈ Finset.range (2 * e + 1), if e ∣ e - k + i then (e : ZMod p) * A i else 0) =
          (e : ZMod p) * A k + (e : ZMod p) * A (e + k) := by
      trans ∑ i ∈ {k, e + k}, if e ∣ e - k + i then (e : ZMod p) * A i else 0
      · symm
        apply Finset.sum_subset
        · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_range]
          omega
        · intro i hi hn
          have hi' := Finset.mem_range.1 hi
          rw [if_neg]
          simpa [hdiv i hi'] using hn
      · rw [Finset.sum_pair (by omega : k ≠ e+k)]
        rw [if_pos ((hdiv k (by omega)).2 (Or.inl rfl)),
          if_pos ((hdiv (e+k) (by omega)).2 (Or.inr rfl))]
    rw [htotal, ← mul_add] at hsum
    exact hsum
  let D : ZMod p := -c / (e : ZMod p)
  have hs' (k : ℕ) (hk : 0 < k) (hk' : k < e) : A k + A (e + k) = D := by
    apply (eq_div_iff heK).2
    rw [mul_comm]
    exact hs k hk hk'
  have hrec (k : ℕ) (hk : k ≤ 2*e) :
      ((k : ZMod p) + 1) * A (k + 1) = - (2 * (e : ZMod p) - k) * A k := by
    have h := congrArg (fun n : ℕ => (n : ZMod p)) (Nat.choose_succ_right_eq (2*e) k)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hk, Nat.cast_ofNat] at h
    simp only [A, pow_succ]
    linear_combination -((-1 : ZMod p)^k) * h
  have hforced (k : ℕ) (hk : 0 < k) (hk' : k + 1 < e) :
      (e : ZMod p) * A k = -((k : ZMod p)+1) * D := by
    have h1 := hrec k (by omega)
    have h2 := hrec (e+k) (by omega)
    have h3 := hs' k hk (by omega)
    have h4 := hs' (k+1) (by omega) hk'
    simp only [Nat.cast_add] at h2
    rw [show e + (k+1) = e+k+1 by omega] at h4
    have hn : ((2*e+1 : ℕ) : ZMod p) ≠ 0 := castne _ (by omega) hp
    refine sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_left hn)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linear_combination
      ((e : ZMod p) + (k : ZMod p) + 1) * h1 +
      ((k : ZMod p) + 1) * h2 -
      ((k : ZMod p) + 1) * ((e : ZMod p) + (k : ZMod p) + 1) * h4 -
      ((k : ZMod p) + 1) * ((e : ZMod p) - (k : ZMod p)) * h3
  have h1 := hforced 1 (by omega) (by omega)
  have h2 := hforced 2 (by omega) (by omega)
  have ha₁ : A 1 = -(2 * (e : ZMod p)) := by simp [A, Nat.cast_mul]
  have ha₂ : 2 * A 2 = (2 * (e : ZMod p) - 1) * (2 * (e : ZMod p)) := by
    have h := hrec 1 (by omega)
    rw [ha₁] at h
    simp only [Nat.cast_one] at h
    linear_combination h
  rw [ha₁] at h1
  have he2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast castne 2 (by omega) (by omega)
  have hbad : ((2 * e + 2 : ℕ) : ZMod p) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero (mul_ne_zero he2 heK) heK)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at h1 h2 ⊢
    linear_combination -(e : ZMod p) * ha₂ + 2 * h2 - 3 * h1
  have hn := castne (2*e+2) (by omega) (by
    have hprime := (Fact.out : p.Prime)
    have hodd := hprime.eq_two_or_odd
    omega)
  exact hn hbad

private noncomputable def cosetSum {p : ℕ} [NeZero p] {A : Type*} [CommRing A]
    (χ : AddChar (ZMod p) A) (H : Finset (ZMod p)) (t : ZMod p) : A :=
  ∑ h ∈ H, χ (t * h)

private lemma dividesConductor {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
    (χ : AddChar (ZMod p) A) (H : Finset (ZMod p)) (hH : 1 ∈ H)
    (horth : ∀ x : ZMod p, (∑ t : ZMod p, χ (t*x)) = if x = 0 then (p : A) else 0)
    {d : ZMod p} (hd : ∀ h ∈ H, d*h ≠ 1)
    (hpoly : ∀ t : ZMod p, ∃ P : ℤ[X],
      cosetSum χ H t = Polynomial.aeval (cosetSum χ H 1) P ∧
      cosetSum χ H (t*d) = Polynomial.aeval (cosetSum χ H d) P) :
    cosetSum χ H 1 - cosetSum χ H d ∣ (p : A) := by
  classical
  let T := cosetSum χ H
  have hfourier (b : ZMod p) :
      (∑ t : ZMod p, T (t*b) * χ (-t)) =
        ∑ h ∈ H, if b*h = 1 then (p : A) else 0 := by
    simp only [T, cosetSum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h hh
    calc
      (∑ t : ZMod p, χ (t*b*h) * χ (-t)) = ∑ t : ZMod p, χ (t*(b*h-1)) := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [← χ.map_add_eq_mul]
        congr 1
        ring
      _ = _ := by simp only [horth, sub_eq_zero]
  have hf₁ : (∑ t : ZMod p, T t * χ (-t)) = p := by
    simpa [one_mul, hH] using hfourier 1
  have hf₂ : (∑ t : ZMod p, T (t*d) * χ (-t)) = 0 := by
    rw [hfourier]
    exact Finset.sum_eq_zero fun h hh => if_neg (hd h hh)
  rw [← hf₁, ← sub_zero (∑ t : ZMod p, T t * χ (-t)), ← hf₂, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro t ht
  rw [← sub_mul]
  apply dvd_mul_of_dvd_left
  obtain ⟨P, h₁, h₂⟩ := hpoly t
  change cosetSum χ H 1 - cosetSum χ H d ∣ cosetSum χ H t - cosetSum χ H (t*d)
  rw [h₁, h₂]
  simp only [Polynomial.aeval_def, ← Polynomial.eval_map]
  exact Polynomial.sub_dvd_eval_sub _ _ _

private lemma unit_of_dvd_pow_of_not_dvd {A : Type*} [CommRing A] [IsDomain A]
    {l u : A} (hl : Prime l) (hu : ¬ l ∣ u) (n : ℕ) (hd : u ∣ l^n) : IsUnit u := by
  induction n with
  | zero => exact isUnit_of_dvd_one (by simpa using hd)
  | succ n ih =>
    obtain ⟨v, hv⟩ := hd
    rw [pow_succ] at hv
    have h : l ∣ u*v := hv ▸ dvd_mul_left l (l^n)
    obtain ⟨w, hw⟩ := (hl.dvd_mul.mp h).resolve_left hu
    apply ih
    refine ⟨w, mul_right_cancel₀ hl.ne_zero ?_⟩
    calc
      l^n*l = u*v := hv
      _ = (u*w)*l := by rw [hw]; ring

private lemma fixed_unit_sq {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    (σ : A ≃+* A) (hfix : ∀ x : A, σ x = x → ∃ z : ℤ, x = (z : A))
    {x : A} (hx : IsUnit x) (hσ : σ x = x) : x^2 = 1 := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨z, hz⟩ := hfix _ hσ
  have hi : σ (↑u⁻¹ : A) = ↑u⁻¹ := by
    apply mul_left_cancel₀ u.ne_zero
    calc
      (u : A) * σ (↑u⁻¹ : A) = σ ((u : A) * (↑u⁻¹ : A)) := by rw [map_mul, hσ]
      _ = (u : A) * (↑u⁻¹ : A) := by simp
  obtain ⟨w, hw⟩ := hfix _ hi
  have hzw : z*w = 1 := by
    apply Int.cast_injective (α := A)
    rw [Int.cast_mul, ← hz, ← hw, Units.mul_inv, Int.cast_one]
  have hzunit : IsUnit z := isUnit_of_dvd_one ⟨w, hzw.symm⟩
  rcases Int.isUnit_iff.mp hzunit with h | h <;> simp [hz, h]

private lemma residueNormConstraint {p e f : ℕ} [Fact p.Prime]
    (he : 1 < e) {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    (ρ : A →+* ZMod p) {l : A} (hl : Prime l) (hρ : ρ l = 0)
    (ha : Associated (l^(e*f)) (p : A))
    (σ : A ≃+* A) (hfix : ∀ x : A, σ x = x → ∃ z : ℤ, x = (z : A))
    (V : ℕ → A) (hper : ∀ i, V (i+e) = V i) (hσ : ∀ i, σ (V i) = V (i+1))
    (hdiv : ∀ j, 0 < j → j < e → V 0 - V j ∣ (p : A))
    {r b : ZMod p} (hr : IsPrimitiveRoot r e) (hb : b ≠ 0)
    (hex : ∀ i j, 0 < j → j < e → ∃ u : A,
      V i - V (i+j) = l^f*u ∧ ρ u = b*r^i*(1-r^j)) :
    ∃ c : ZMod p, ∀ j : ℕ, 0 < j → j < e → (1-r^j)^(2*e) = c := by
  classical
  have hlp : (p : A) ∣ l^(e*f) := ha.symm.dvd
  have hdiv' (i j : ℕ) (hj : 0 < j) (hje : j < e) :
      V i - V (i+j) ∣ (p : A) := by
    induction i with
    | zero => simpa using hdiv j hj hje
    | succ i ih =>
      have h := map_dvd σ.toRingHom ih
      change σ (V i - V (i+j)) ∣ σ (p : A) at h
      simpa only [map_sub, hσ, map_natCast, Nat.succ_add, Nat.succ_eq_add_one,
        Nat.add_right_comm i 1 j] using h
  have hprod (j : ℕ) (hj : 0 < j) (hje : j < e) :
      ∃ u : A, (l^(e*f)*u)^2 = (p : A)^2 ∧
        ρ u = (∏ i ∈ Finset.range e, b*r^i) * (1-r^j)^e := by
    choose u hu using fun i => hex i j hj hje
    have huUnit (i : ℕ) : IsUnit (u i) := by
      refine unit_of_dvd_pow_of_not_dvd hl ?_ (e*f) ?_
      · rintro ⟨a, haa⟩
        have hz : ρ (u i) = 0 := by rw [haa, map_mul, hρ, zero_mul]
        have hne : 1 - r^j ≠ 0 := by
          apply sub_ne_zero.mpr
          intro h
          have hd := (hr.pow_eq_one_iff_dvd j).1 h.symm
          exact (not_le_of_gt hje) (Nat.le_of_dvd hj hd)
        have hrne : r ≠ 0 := hr.ne_zero (by omega)
        rw [(hu i).2] at hz
        exact mul_ne_zero (mul_ne_zero hb (pow_ne_zero _ hrne)) hne hz
      · exact (dvd_mul_left (u i) (l^f)).trans (((hu i).1 ▸ hdiv' i j hj hje).trans hlp)
    let U := ∏ i ∈ Finset.range e, u i
    let D := ∏ i ∈ Finset.range e, (V i - V (i+j))
    have hDU : D = l^(e*f)*U := by
      simp only [D, U, fun i => (hu i).1, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range, ← pow_mul, Nat.mul_comm f e]
    have hDfix : σ D = D := by
      simp only [D, map_prod, map_sub, hσ]
      simp only [Nat.add_right_comm _ j 1]
      let W (i : ℕ) := V i - V (i+j)
      change (∏ i ∈ Finset.range e, W (i+1)) = ∏ i ∈ Finset.range e, W i
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
      have hW : W (n+1) = W 0 := by
        dsimp [W]
        rw [show n+1+j = j+(n+1) by omega]
        simpa only [zero_add, zero_add] using
          congrArg₂ (fun x y : A => x-y) (hper 0) (hper j)
      calc
        _ = (∏ i ∈ Finset.range n, W (i+1)) * W 0 := by rw [Finset.prod_range_succ, hW]
        _ = _ := (Finset.prod_range_succ' W n).symm
    have hAssoc : Associated (p : A) D := ha.symm.trans (by
      rw [hDU]
      choose v hv using huUnit
      refine ⟨∏ i ∈ Finset.range e, v i, ?_⟩
      change _ * (Units.coeHom A) (∏ i ∈ Finset.range e, v i) = _
      simp only [U, map_prod, Units.coeHom_apply, hv])
    obtain ⟨v, hv⟩ := hAssoc
    have hσv : σ (v : A) = v := by
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      calc
        (p : A) * σ (v : A) = σ ((p : A) * v) := by rw [map_mul, map_natCast]
        _ = (p : A) * v := by rw [hv, hDfix]
    refine ⟨U, ?_, ?_⟩
    · rw [← hDU, ← hv, mul_pow, fixed_unit_sq σ hfix v.isUnit hσv, mul_one]
    · simp only [U, map_prod, fun i => (hu i).2, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range]
  obtain ⟨u₀, hu₀, hρ₀⟩ := hprod 1 (by omega) he
  refine ⟨(1-r)^(2*e), fun j hj hje => ?_⟩
  obtain ⟨u, hu, hρu⟩ := hprod j hj hje
  have hh : u^2 = u₀^2 := by
    rw [mul_pow] at hu hu₀
    exact mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hl.ne_zero)) (hu.trans hu₀.symm)
  have hm :
      (∏ i ∈ Finset.range e, b*r^i)^2 * (1-r^j)^(2*e) =
      (∏ i ∈ Finset.range e, b*r^i)^2 * (1-r)^(2*e) := by
    simpa only [map_pow, hρu, hρ₀, mul_pow, ← pow_mul, Nat.mul_comm e 2, pow_one]
      using congrArg ρ hh
  apply mul_left_cancel₀ _ hm
  apply pow_ne_zero
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  exact mul_ne_zero hb (pow_ne_zero _ (hr.ne_zero (by omega)))

private noncomputable def complexRoot (p : ℕ) [NeZero p] : ℂ :=
  ZMod.stdAddChar (1 : ZMod p)

private lemma complexChar_pow (p : ℕ) [NeZero p] (a : ZMod p) :
    ZMod.stdAddChar a = complexRoot p ^ a.val := by
  rw [complexRoot, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

private lemma complexRoot_primitive (p : ℕ) [NeZero p] : IsPrimitiveRoot (complexRoot p) p := by
  have hs (n : ℕ) : complexRoot p ^ n = ZMod.stdAddChar (n : ZMod p) := by
    rw [complexRoot, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  constructor
  · rw [hs, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · intro m hm
    rw [hs, ← (ZMod.stdAddChar (N := p)).map_zero_eq_one] at hm
    exact (ZMod.natCast_eq_zero_iff m p).1 (ZMod.injective_stdAddChar hm)

private noncomputable abbrev CycloField (p : ℕ) [NeZero p] := ℚ⟮complexRoot p⟯

private noncomputable def cycloRoot (p : ℕ) [NeZero p] : CycloField p :=
  ⟨complexRoot p, IntermediateField.subset_adjoin ℚ {complexRoot p} (Set.mem_singleton _)⟩

private lemma cycloRoot_primitive (p : ℕ) [NeZero p] : IsPrimitiveRoot (cycloRoot p) p := by
  apply IsPrimitiveRoot.of_map_of_injective (f := (CycloField p).subtype) _ Subtype.val_injective
  exact complexRoot_primitive p

private noncomputable instance cycloField_cyclotomic (p : ℕ) [NeZero p] :
    IsCyclotomicExtension {p} ℚ (CycloField p) := by
  have h := complexRoot_primitive p
  have ha : ∀ x ∈ ({complexRoot p} : Set ℂ), IsAlgebraic ℚ x := by
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact ((h.isIntegral (NeZero.pos p)).tower_top (A := ℚ)).isAlgebraic
  change IsCyclotomicExtension {p} ℚ (CycloField p).toSubalgebra
  unfold CycloField
  rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic ha]
  exact h.adjoin_isCyclotomicExtension ℚ

private noncomputable instance cycloField_numberField (p : ℕ) [NeZero p] :
    NumberField (CycloField p) := by
  letI : FiniteDimensional ℚ (CycloField p) :=
    IsCyclotomicExtension.finiteDimensional {p} ℚ (CycloField p)
  exact ⟨⟩

private noncomputable def integerEmbed (p : ℕ) [NeZero p] :
    𝓞 (CycloField p) →+* ℂ :=
  (CycloField p).subtype.comp (algebraMap _ (CycloField p))

private lemma integerEmbed_injective (p : ℕ) [NeZero p] :
    Function.Injective (integerEmbed p) := by
  intro x y h
  apply FaithfulSMul.algebraMap_injective (𝓞 (CycloField p)) (CycloField p)
  exact Subtype.val_injective h

private lemma integerEmbed_root (p : ℕ) [NeZero p] :
    integerEmbed p (cycloRoot_primitive p).toInteger = complexRoot p := by
  exact congrArg (fun x : CycloField p => (x : ℂ)) (cycloRoot_primitive p).coe_toInteger

private noncomputable def integralChar (p : ℕ) [NeZero p] :
    AddChar (ZMod p) (𝓞 (CycloField p)) where
  toFun t := (cycloRoot_primitive p).toInteger ^ t.val
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    apply integerEmbed_injective p
    simp only [map_mul, map_pow, integerEmbed_root]
    simp only [← complexChar_pow, AddChar.map_add_eq_mul]

private lemma integralChar_embed (p : ℕ) [NeZero p] (t : ZMod p) :
    integerEmbed p (integralChar p t) = ZMod.stdAddChar t := by
  change integerEmbed p ((cycloRoot_primitive p).toInteger ^ t.val) = _
  rw [map_pow, integerEmbed_root, complexChar_pow]

private lemma integralChar_orth (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    (∑ t : ZMod p, integralChar p (t*x)) = if x = 0 then (p : 𝓞 (CycloField p)) else 0 := by
  apply integerEmbed_injective p
  simp only [map_sum, integralChar_embed]
  split_ifs with hx
  · simp [hx, ZMod.card]
  · rw [map_zero]
    simpa only [AddChar.mulShift_apply, mul_comm] using
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p hx)

private lemma cycloRamification (p : ℕ) [Fact p.Prime] {L : Type*} [Field L] [NumberField L]
    [IsCyclotomicExtension {p} ℚ L] {ζ : L} (hζ : IsPrimitiveRoot ζ p) :
    ∃ ρ : 𝓞 L →+* ZMod p,
      let l := hζ.toInteger - 1
      Prime l ∧ (∀ x, ρ x = 0 ↔ l ∣ x) ∧ Associated (l^(p-1)) (p : 𝓞 L) := by
  let l := hζ.toInteger - 1
  let I : Ideal (𝓞 L) := Ideal.span {l}
  letI : IsCyclotomicExtension {p^(0+1)} ℚ L := by
    simpa using (inferInstance : IsCyclotomicExtension {p} ℚ L)
  have hζ' : IsPrimitiveRoot ζ (p^(0+1)) := by simpa using hζ
  have hI : I.IsPrime := by
    simpa [I, l] using IsCyclotomicExtension.Rat.isPrime_span_zeta_sub_one p 0 hζ'
  have hl : l ≠ 0 := by
    intro hh
    have hu := (hζ.toInteger_isPrimitiveRoot.pow_eq_one_iff_dvd 1).1
      (by simpa using sub_eq_zero.mp hh)
    exact (Fact.out : p.Prime).not_dvd_one hu
  have hN : Nat.card ((𝓞 L) ⧸ I) = p := by
    have h := IsCyclotomicExtension.Rat.absNorm_span_zeta_sub_one p 0 hζ'
    simpa [Ideal.absNorm_apply, Submodule.cardQuot_apply, I, l] using h
  letI : Finite ((𝓞 L) ⧸ I) := Nat.finite_of_card_ne_zero (by rw [hN]; exact (Fact.out : p.Prime).ne_zero)
  letI := Fintype.ofFinite ((𝓞 L) ⧸ I)
  let E := ZMod.ringEquivOfPrime ((𝓞 L) ⧸ I) (Fact.out : p.Prime) (by
    rwa [← Nat.card_eq_fintype_card])
  refine ⟨E.symm.toRingHom.comp (Ideal.Quotient.mk I), (Ideal.span_singleton_prime hl).1 hI, ?_, ?_⟩
  · intro x
    change E.symm (Ideal.Quotient.mk I x) = 0 ↔ _
    rw [← E.symm.map_zero, E.symm.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]
  · apply Ideal.span_singleton_eq_span_singleton.1
    have h := IsCyclotomicExtension.Rat.map_eq_span_zeta_sub_one_pow p 0 hζ'
    have hrank : Module.finrank ℚ L = p-1 := by
      rw [IsCyclotomicExtension.Rat.finrank p L, Nat.totient_prime (Fact.out : p.Prime)]
    simpa [I, l, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow, hrank] using h.symm

private lemma galoisImage_mem {L : Type*} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    [IsGalois ℚ L] (hcomm : ∀ a b : L ≃ₐ[ℚ] L, a*b=b*a)
    (x : L) (σ : L ≃ₐ[ℚ] L) :
    σ x ∈ ℚ⟮x⟯ := by
  rw [← IsGalois.fixedField_fixingSubgroup (ℚ⟮x⟯), IntermediateField.mem_fixedField_iff]
  intro τ hτ
  have hx : τ x = x :=
    (IntermediateField.mem_fixingSubgroup_iff _ τ).1 hτ x
      (IntermediateField.subset_adjoin ℚ {x} (Set.mem_singleton _))
  calc
    τ (σ x) = σ (τ x) := congrArg (fun φ : L ≃ₐ[ℚ] L => φ x) (hcomm τ σ)
    _ = σ x := by rw [hx]

private lemma sum_coset_eval {K : Type*} [Field K] {s : K} {f : ℕ} (hf : 0 < f)
    (hs : IsPrimitiveRoot s f) (t : K) (P : K[X]) (hP : P.natDegree ≤ f) :
    (∑ i ∈ Finset.range f, P.eval (t*s^i)) =
      (f : K)*P.coeff 0 + (f : K)*P.coeff f*t^f := by
  classical
  simp_rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  rw [Finset.sum_comm]
  have hinner (k : ℕ) :
      (∑ i ∈ Finset.range f, P.coeff k * (t*s^i)^k) =
        if f ∣ k then (f : K)*P.coeff k*t^k else 0 := by
    simp_rw [mul_pow, ← mul_assoc, ← Finset.mul_sum, powSum hs]
    split_ifs <;> ring
  simp_rw [hinner]
  trans ∑ k ∈ {0,f}, if f ∣ k then (f : K)*P.coeff k*t^k else 0
  · symm
    apply Finset.sum_subset
    · simp [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    · intro k hk hne
      apply if_neg
      intro hd
      have hk' := Finset.mem_range.1 hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
      exact hne.2 (by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne.1) hd; omega)
  · rw [Finset.sum_pair (Ne.symm hf.ne')]
    simp

private lemma cosetChooseResidue {p f k : ℕ} [Fact p.Prime]
    (hf : 0 < f) (hfp : f < p) (hk : k ≤ f) {s : ZMod p}
    (hs : IsPrimitiveRoot s f) (a b : ZMod p) :
    (∑ i ∈ Finset.range f, ((a*s^i).val.choose k : ZMod p)) -
      (∑ i ∈ Finset.range f, ((b*s^i).val.choose k : ZMod p)) =
      if k = f then ((f : ZMod p)/(f.factorial : ZMod p))*(a^f-b^f) else 0 := by
  let P := descPochhammer (ZMod p) k
  have hkn : (k.factorial : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff _ _).1 h
    exact (not_le_of_gt (show k < p by omega)) (((Fact.out : p.Prime).dvd_factorial).1 hd)
  have hp : P.natDegree = k := descPochhammer_natDegree _ _
  have hval (x : ZMod p) : (k.factorial : ZMod p) * (x.val.choose k : ZMod p) = P.eval x := by
    conv_rhs => rw [← ZMod.natCast_zmod_val x]
    simp only [P, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul]
  apply mul_left_cancel₀ hkn
  rw [mul_sub]
  simp_rw [Finset.mul_sum, hval, sum_coset_eval hf hs _ _ (hp.trans_le hk)]
  split_ifs with h
  · have hcoeff : P.coeff f = 1 := by
      rw [← h, ← hp, Polynomial.coeff_natDegree]
      exact monic_descPochhammer _ _
    rw [hcoeff, h]
    have hfn : (f.factorial : ZMod p) ≠ 0 := h ▸ hkn
    field_simp [hfn] <;> ring
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show P.natDegree < f by omega)]
    ring

private lemma binomialCosetExpansion {p f : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
    (l : A) (s t : ZMod p) :
    (∑ i ∈ Finset.range f, (1+l)^((t*s^i).val)) =
      ∑ k ∈ Finset.range p, l^k * (∑ i ∈ Finset.range f, ((t*s^i).val.choose k : A)) := by
  classical
  have hex (n : ℕ) (hn : n < p) : (1+l)^n =
      ∑ k ∈ Finset.range p, l^k * (n.choose k : A) := by
    rw [add_comm (1 : A), add_pow]
    simp only [one_pow, mul_one]
    apply Finset.sum_subset
    · exact Finset.range_mono (by omega)
    · intro k hk hk'
      rw [Nat.choose_eq_zero_of_lt (by
        rw [Finset.mem_range] at hk'
        omega), Nat.cast_zero, mul_zero]
  simp_rw [hex _ (ZMod.val_lt _), Finset.mul_sum]
  exact Finset.sum_comm

private lemma leadingDifference {p e f : ℕ} [Fact p.Prime] (he : 1 < e) (hf : 0 < f)
    (hp : p = e*f+1) {A : Type*} [CommRing A] (ρ : A →+* ZMod p)
    {l : A} (hρ : ρ l = 0) (hlp : Associated (l^(e*f)) (p : A))
    {s : ZMod p} (hs : IsPrimitiveRoot s f) (a b : ZMod p) :
    ∃ u : A, (∑ i ∈ Finset.range f, (1+l)^((a*s^i).val)) -
        (∑ i ∈ Finset.range f, (1+l)^((b*s^i).val)) = l^f*u ∧
      ρ u = ((f : ZMod p)/(f.factorial : ZMod p))*(a^f-b^f) := by
  classical
  have hmul : f < e*f := by
    simpa using Nat.mul_lt_mul_of_pos_right he hf
  rw [binomialCosetExpansion, binomialCosetExpansion, ← Finset.sum_sub_distrib]
  let c (k : ℕ) : ℤ :=
    (∑ i ∈ Finset.range f, ((a*s^i).val.choose k : ℤ)) -
      (∑ i ∈ Finset.range f, ((b*s^i).val.choose k : ℤ))
  have hc (k : ℕ) :
      (c k : A) =
        (∑ i ∈ Finset.range f, ((a*s^i).val.choose k : A)) -
        (∑ i ∈ Finset.range f, ((b*s^i).val.choose k : A)) := by simp [c]
  obtain ⟨v,hv⟩ := hlp
  have hterm (k : ℕ) : ∃ w : A, l^k * (c k : A) = l^f*w ∧
      ρ w = if k=f then ((f : ZMod p)/(f.factorial : ZMod p))*(a^f-b^f) else 0 := by
    rcases lt_trichotomy k f with hk | hk | hk
    · have hr := cosetChooseResidue hf (by omega : f<p) hk.le hs a b
      have hz : (c k : ZMod p) = 0 := by
        simpa [c, hk.ne] using hr
      obtain ⟨z,hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (c k) p).1 hz
      refine ⟨l^k * (l^(e*f-f)*v) * (z : A), ?_, ?_⟩
      · have hzA : (c k : A) = (p : A)*(z : A) := by rw [hz, Int.cast_mul, Int.cast_natCast]
        have hl' : l^(e*f) = l^f*l^(e*f-f) := by rw [← pow_add]; congr 1; omega
        rw [hzA, ← hv, hl']
        ring
      · simp [hk.ne, hρ, zero_pow (by omega : e*f-f ≠ 0)]
    · subst k
      refine ⟨(c f : A), rfl, ?_⟩
      simpa [c] using cosetChooseResidue hf (by omega : f<p) (le_refl f) hs a b
    · refine ⟨l^(k-f)*(c k : A), ?_, ?_⟩
      · have hl' : l^k = l^f*l^(k-f) := by rw [← pow_add]; congr 1; omega
        rw [hl']
        ring
      · simp [hk.ne', hρ, zero_pow (by omega : k-f ≠ 0)]
  choose w hw using hterm
  refine ⟨∑ k ∈ Finset.range p, w k, ?_, ?_⟩
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [← mul_sub, ← hc, (hw k).1]
  · simp [map_sum, fun k => (hw k).2, show f<p by omega]

set_option maxHeartbeats 1600000 in
private lemma periodConstraint (p e f : ℕ) [Fact p.Prime] (he : 4 ≤ e) (hf : 3 ≤ f)
    (hp : p = e*f+1) (hm : IsMonogenicGenerator (period p e)) :
    ∃ r c : ZMod p, IsPrimitiveRoot r e ∧
      ∀ j : ℕ, 0 < j → j < e → (1-r^j)^(2*e) = c := by
  classical
  let L := CycloField p
  letI : IsGalois ℚ L := IsCyclotomicExtension.isGalois {p} ℚ L
  let A := 𝓞 L
  let z := (cycloRoot_primitive p).toInteger
  let l := z-1
  let χ := integralChar p
  let E := IsCyclotomicExtension.Rat.galEquivZMod p L
  let aut (a : (ZMod p)ˣ) := RingOfIntegers.mapRingEquiv (E.symm a).toRingEquiv
  obtain ⟨g,hgen⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  let q : ZMod p := g
  let s := q^e
  let r := q^f
  have hp' : p-1=e*f := by omega
  have hgord : orderOf g = e*f := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hgen, Nat.card_eq_fintype_card, ZMod.card_units, hp']
  have hg : IsPrimitiveRoot q (e*f) := by
    apply ((hgord ▸ IsPrimitiveRoot.orderOf g) : IsPrimitiveRoot g (e*f)).map_of_injective
      (f := Units.coeHom (ZMod p))
    exact Units.val_injective
  have hef : 0 < e*f := Nat.mul_pos (by omega) (by omega)
  have hs : IsPrimitiveRoot s f := hg.pow hef rfl
  have hr : IsPrimitiveRoot r e := hg.pow hef (Nat.mul_comm e f)
  have hgen' (a : (ZMod p)ˣ) : ∃ k : ℕ, g^k = a := by
    have ha : a ∈ Finset.image (fun k : ℕ => g^k) (Finset.range (orderOf g)) := by
      rw [IsCyclic.image_range_orderOf hgen]
      exact Finset.mem_univ _
    obtain ⟨k,_,hk⟩ := Finset.mem_image.1 ha
    exact ⟨k,hk⟩
  let H := (Finset.range f).image (fun k => s^k)
  let T := cosetSum χ H
  have hH₁ : (1 : ZMod p) ∈ H := Finset.mem_image.2 ⟨0,Finset.mem_range.2 (by omega),pow_zero _⟩
  have hH (x : ZMod p) : x ∈ H ↔ ∃ y : (ZMod p)ˣ, x = (y : ZMod p)^e := by
    constructor
    · intro hx
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.1 hx
      exact ⟨g^k, by simp only [s, q, Units.val_pow_eq_pow_val, ← pow_mul, Nat.mul_comm e k]⟩
    · rintro ⟨a,rfl⟩
      obtain ⟨k,rfl⟩ := hgen' a
      refine Finset.mem_image.2 ⟨k%f, Finset.mem_range.2 (Nat.mod_lt _ (by omega)), ?_⟩
      calc
        s^(k%f) = s^(k%f + f*(k/f)) := by rw [pow_add, pow_mul, hs.pow_eq_one, one_pow, mul_one]
        _ = s^k := by rw [Nat.mod_add_div]
        _ = _ := by simp only [s, q, Units.val_pow_eq_pow_val, ← pow_mul, Nat.mul_comm e k]
  have hsum (t : ZMod p) : T t = ∑ k ∈ Finset.range f, χ (t*s^k) := by
    apply Finset.sum_image
    intro i hi j hj hij
    exact hs.pow_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hij
  have hshift (t : ZMod p) : T (t*s) = T t := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show f ≠ 0 by omega)
    rw [hsum, hsum, hn]
    simp only [mul_assoc, ← pow_succ']
    calc
      _ = (∑ i ∈ Finset.range n, χ (t*s^(i+1))) + χ (t*s^0) := by
        rw [Finset.sum_range_succ, show n+1=f by omega, hs.pow_eq_one, pow_zero]
      _ = _ := (Finset.sum_range_succ' (fun i => χ (t*s^i)) n).symm
  have hperiod : integerEmbed p (T 1) = period p e := by
    simp only [T, χ, cosetSum, map_sum, integralChar_embed, one_mul, period]
    apply Finset.sum_congr
    · ext x
      simpa using hH x
    · intros
      rfl
  have hcoe (a : (ZMod p)ˣ) (x : A) : (↑(aut a x) : L) = E.symm a (x : L) := rfl
  have hχ (a : (ZMod p)ˣ) (t : ZMod p) : aut a (χ t) = χ ((a : ZMod p)*t) := by
    have hz : aut a z = χ (a : ZMod p) := by
      apply FaithfulSMul.algebraMap_injective A L
      change (↑(aut a z) : L) = (↑(χ (a : ZMod p)) : L)
      rw [hcoe]
      change E.symm a (algebraMap A L z) = algebraMap A L (z^((a : ZMod p).val))
      have hz' : algebraMap A L z = cycloRoot p := (cycloRoot_primitive p).coe_toInteger
      rw [map_pow, hz']
      have h := IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq
        p L (E.symm a) (cycloRoot_primitive p).pow_eq_one
      change E.symm a (cycloRoot p) = cycloRoot p ^ ((E (E.symm a) : (ZMod p)ˣ) : ZMod p).val at h
      rw [E.apply_symm_apply] at h
      exact h
    change aut a (z^t.val) = _
    rw [map_pow, hz, ← χ.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
  have hT (a : (ZMod p)ˣ) (t : ZMod p) : aut a (T t) = T ((a : ZMod p)*t) := by
    simp only [T, cosetSum, map_sum, hχ, mul_assoc]
  let incl : L →ₐ[ℚ] ℂ := (CycloField p).toSubalgebra.val
  let emb : A →ₐ[ℤ] ℂ := ⟨integerEmbed p, fun n => by simp⟩
  have hpol (a : (ZMod p)ˣ) : ∃ P : ℤ[X], T (a : ZMod p) = Polynomial.aeval (T 1) P := by
    let x : L := ↑(T 1)
    have hx : E.symm a x ∈ ℚ⟮x⟯ := by
      apply galoisImage_mem _ x
      intro a b
      apply E.injective
      simp only [map_mul, mul_comm]
    have hx' : incl (E.symm a x) ∈ ℚ⟮incl x⟯ := by
      have hi : ℚ⟮x⟯ ≤ (ℚ⟮incl x⟯).comap incl := by
        apply IntermediateField.adjoin_simple_le_iff.2
        exact IntermediateField.subset_adjoin ℚ {incl x} (Set.mem_singleton _)
      exact hi hx
    have hta : ↑(T (a : ZMod p)) = E.symm a x := by
      rw [← mul_one (a : ZMod p), ← hT, hcoe]
    have hta' : emb (T (a : ZMod p)) = incl (E.symm a x) := congrArg incl hta
    have hmem := hm (emb (T (a : ZMod p))) (by
      rw [hta', ← hperiod]
      exact hx') ((T (a : ZMod p)).isIntegral.map emb)
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨P,hP⟩ := hmem
    refine ⟨P, integerEmbed_injective p ?_⟩
    change emb (T (a : ZMod p)) = emb (Polynomial.aeval (T 1) P)
    rw [← Polynomial.aeval_algHom_apply emb, show emb (T 1) = period p e from hperiod]
    exact hP.symm
  have hpol' (t d : ZMod p) (j : ℕ) (hd : d = q^j) :
      ∃ P : ℤ[X], T t = Polynomial.aeval (T 1) P ∧ T (t*d) = Polynomial.aeval (T d) P := by
    by_cases ht : t=0
    · subst t
      refine ⟨Polynomial.C (H.card : ℤ), ?_, ?_⟩ <;>
        simp [T, cosetSum]
    · let a := Units.mk0 t ht
      obtain ⟨P,hP⟩ := hpol a
      refine ⟨P,hP,?_⟩
      let F : A →ₐ[ℤ] A := ⟨(aut (g^j)).toRingHom, fun n => by simp⟩
      have hF (w : ZMod p) : F (T w) = T (d*w) := by
        change aut (g^j) (T w) = _
        rw [hT, hd]
        rfl
      have hh := congrArg F hP
      change F (T t) = F (Polynomial.aeval (T 1) P) at hh
      rw [hF, ← Polynomial.aeval_algHom_apply F, hF, mul_one, mul_comm d t] at hh
      exact hh
  obtain ⟨ρ,hprime,hker,hassoc⟩ := cycloRamification p (cycloRoot_primitive p)
  have hρ : ρ l = 0 := (hker l).2 (dvd_refl l)
  let V (i : ℕ) := T (q^i)
  have hVper (i : ℕ) : V (i+e) = V i := by
    simpa only [V, pow_add] using hshift (q^i)
  have hVaut (i : ℕ) : aut g (V i) = V (i+1) := by
    dsimp [V]
    rw [hT, pow_succ']
  have hVdiv (j : ℕ) (hj : 0 < j) (hje : j < e) : V 0 - V j ∣ (p : A) := by
    dsimp [V]
    rw [pow_zero]
    apply dividesConductor χ H hH₁ (integralChar_orth p) _ (fun t => hpol' t _ j rfl)
    intro h hh hd
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.1 hh
    have hd' := congrArg (fun x : ZMod p => x^f) hd
    simp only [mul_pow, pow_right_comm q j f, pow_right_comm s k f, hs.pow_eq_one,
      one_pow, mul_one] at hd'
    have h := (hr.pow_eq_one_iff_dvd j).1 hd'
    exact (not_le_of_gt hje) (Nat.le_of_dvd hj h)
  have hfix (x : A) (hx : aut g x = x) : ∃ n : ℤ, x = (n : A) := by
    have hx' : E.symm g (x : L) = (x : L) := by rw [← hcoe, hx]
    have hiter (k : ℕ) : E.symm (g^k) (x : L) = (x : L) := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, map_mul, AlgEquiv.mul_apply, hx', ih]
    have hb : (x : L) ∈ (⊥ : IntermediateField ℚ L) := by
      apply (IsGalois.mem_bot_iff_fixed (x : L)).2
      intro σ
      obtain ⟨k,hk⟩ := hgen' (E σ)
      rw [← E.symm_apply_apply σ, ← hk]
      exact hiter k
    obtain ⟨y,hy⟩ := IntermediateField.mem_bot.1 hb
    have hy' : IsIntegral ℤ y := by
      apply (isIntegral_algebraMap_iff (algebraMap ℚ L).injective).1
      rw [hy]
      exact RingOfIntegers.isIntegral_coe x
    obtain ⟨n,hn⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hy'
    refine ⟨n, FaithfulSMul.algebraMap_injective A L ?_⟩
    change (n : ℚ) = y at hn
    calc
      (x : L) = algebraMap ℚ L y := hy.symm
      _ = algebraMap ℚ L (n : ℚ) := congrArg (algebraMap ℚ L) hn.symm
      _ = (n : L) := map_intCast (algebraMap ℚ L) n
      _ = algebraMap A L (n : A) := (map_intCast (algebraMap A L) n).symm
  have hex (i j : ℕ) (_ : 0<j) (_ : j<e) :
      ∃ u : A, V i - V (i+j) = l^f*u ∧
        ρ u = ((f : ZMod p)/(f.factorial : ZMod p))*r^i*(1-r^j) := by
    simp only [V, hsum]
    obtain ⟨u,hu,hres⟩ := leadingDifference (by omega : 1<e) (by omega : 0<f) hp ρ
      hρ (hp' ▸ hassoc) hs (q^i) (q^(i+j))
    refine ⟨u,?_,?_⟩
    · simpa [χ, integralChar, show 1+l=z by dsimp [l]; ring, z] using hu
    · rw [hres, pow_add q i j, mul_pow, pow_right_comm q i f, pow_right_comm q j f]
      change _ = ((f : ZMod p)/(f.factorial : ZMod p)) * (q^f)^i * (1 - (q^f)^j)
      ring
  have hfp : f<p := by have := Nat.mul_lt_mul_of_pos_right (show 1<e by omega) (show 0<f by omega); simp at this; omega
  have hb : (f : ZMod p)/(f.factorial : ZMod p) ≠ 0 := by
    apply div_ne_zero
    · intro h
      exact (not_le_of_gt hfp) (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h))
    · intro h
      exact (not_le_of_gt hfp) (((Fact.out : p.Prime).dvd_factorial).1
        ((ZMod.natCast_eq_zero_iff _ _).1 h))
  obtain ⟨c,hc⟩ := residueNormConstraint (by omega : 1<e) ρ hprime hρ
    (hp' ▸ hassoc) (aut g) hfix V hVper hVaut hVdiv hr hb hex
  exact ⟨r,c,hr,hc⟩


theorem OMA.solution : type_of% @OMA.S_arxiv_2002_04445.main := by
  intro p e f inst he hp hm
  by_contra! hn
  have hpos : 0 < f := by
    by_contra! hf
    have hz : f = 0 := by omega
    have hprime : p.Prime := inst.out
    simp [hz] at hp
    exact hprime.ne_one hp
  have hf : 3 ≤ f := by omega
  have hlt : 2*e+1 < p := by
    have hmul := Nat.mul_le_mul_left e hf
    omega
  obtain ⟨r, c, hr, hc⟩ := periodConstraint p e f he hf hp hm
  exact finiteObstruction he hlt hr hc
