import OMAStatements.S_mo_512244
import Mathlib

/-!
# Reduction to two orbit-length tests

The unshifted map alternates the two square classes, and its second iterate
multiplies by the product of the slopes. Scaling the input and output proves
that all nonzero shifts are covered by the two shifted maps from the statement.
Full cycles force both addition and subtraction of the identity to be bijective.
After the square-class constraints, the remaining problem is to find unbounded
primes for which both shifted orbits of zero pass the prime-divisor tests.
-/

namespace OMA.R_mo_512244_R1

open Function OMA.S_mo_512244

theorem cycle_iff_minimalPeriod {p : ℕ} [NeZero p] {f : ZMod p → ZMod p}
    (hf : Bijective f) {s x : ZMod p} (hs : IsFixedPt f s) (hmove : f x ≠ x) :
    hasCycleType f ↔ minimalPeriod f x = p - 1 := by
  classical
  have hx : x ≠ s := fun h ↦ hmove (h.symm ▸ hs.eq)
  let m := minimalPeriod f x
  have hm : 0 < m := minimalPeriod_pos_of_mem_periodicPts (hf.1.mem_periodicPts x)
  let orbit : Fin m → {y : ZMod p // y ≠ s} := fun i ↦
    ⟨f^[i.val] x, fun hi ↦ hx ((hf.1.iterate i.val) (hi.trans (hs.iterate i.val).eq.symm))⟩
  have hinj : Injective orbit := by
    intro i j hij
    apply Fin.ext
    exact iterate_injOn_Iio_minimalPeriod i.isLt j.isLt (congrArg Subtype.val hij)
  have hc : Fintype.card {y : ZMod p // y ≠ s} = p - 1 := by
    rw [Fintype.card_subtype_compl (fun y : ZMod p ↦ y = s), Fintype.card_subtype_eq, ZMod.card]
  constructor
  · rintro ⟨_, t, ht, hcycle⟩
    have hxt : x ≠ t := fun h ↦ hmove (h.symm ▸ ht)
    have hst : s = t := by
      by_contra hst
      obtain ⟨i, hi⟩ := hcycle s hst x hxt
      exact hx (hi.symm.trans (hs.iterate i).eq)
    subst t
    have hsurj : Surjective orbit := by
      intro y
      obtain ⟨i, hi⟩ := hcycle x hx y.val y.property
      refine ⟨⟨i % m, Nat.mod_lt _ hm⟩, Subtype.ext ?_⟩
      exact iterate_mod_minimalPeriod_eq.trans hi
    have hcard := Fintype.card_of_bijective ⟨hinj, hsurj⟩
    rw [Fintype.card_fin, hc] at hcard
    exact hcard
  · intro hmcard
    have hsurj : Surjective orbit :=
      ((Fintype.bijective_iff_injective_and_card orbit).mpr
        ⟨hinj, by simpa only [Fintype.card_fin, hc] using hmcard⟩).2
    refine ⟨hf, s, hs.eq, ?_⟩
    intro u hu v hv
    obtain ⟨i, hi⟩ := hsurj ⟨u, hu⟩
    obtain ⟨j, hj⟩ := hsurj ⟨v, hv⟩
    have hi' : f^[i.val] x = u := congrArg Subtype.val hi
    have hj' : f^[j.val] x = v := congrArg Subtype.val hj
    have hreturn : f^[m - i.val] u = x := by
      rw [← hi', ← iterate_add_apply, Nat.sub_add_cancel i.isLt.le]
      exact iterate_minimalPeriod
    exact ⟨j.val + (m - i.val), by rw [iterate_add_apply, hreturn, hj']⟩

private theorem cycle_of_semiconj {p : ℕ} {f g : ZMod p → ZMod p}
    (e : ZMod p ≃ ZMod p) (h : Semiconj e f g) (hf : hasCycleType f) :
    hasCycleType g := by
  rcases hf with ⟨hbij, s, hs, hcycle⟩
  refine ⟨?_, e s, ?_, ?_⟩
  · have hg : g = e ∘ f ∘ e.symm := by
      funext y
      simpa using (h (e.symm y)).symm
    rw [hg]
    exact e.bijective.comp (hbij.comp e.symm.bijective)
  · rw [← h s, hs]
  · intro u hu v hv
    obtain ⟨k, hk⟩ := hcycle (e.symm u) (fun hu' ↦ hu (by simpa using congrArg e hu'))
      (e.symm v) (fun hv' ↦ hv (by simpa using congrArg e hv'))
    refine ⟨k, ?_⟩
    simpa [hk] using (h.iterate_right k (e.symm u)).symm

private theorem cycle_iff_semiconj {p : ℕ} {f g : ZMod p → ZMod p}
    (e : ZMod p ≃ ZMod p) (h : Semiconj e f g) :
    hasCycleType f ↔ hasCycleType g := by
  refine ⟨cycle_of_semiconj e h, cycle_of_semiconj e.symm ?_⟩
  intro y
  apply e.injective
  simp only [Equiv.apply_symm_apply]
  simpa only [Equiv.apply_symm_apply] using (h (e.symm y)).symm

private theorem square_mul_iff {p : ℕ} [Fact p.Prime] {c x : ZMod p}
    (hc : c ≠ 0) (hs : IsSquare c) : IsSquare (c * x) ↔ IsSquare x := by
  refine ⟨fun h ↦ ?_, hs.mul⟩
  have hdiv := h.div hs
  rw [mul_comm, mul_div_cancel_right₀ _ hc] at hdiv
  exact hdiv

private theorem square_nonsquare_mul_iff {p : ℕ} [Fact p.Prime] {c x : ZMod p}
    (hc : ¬ IsSquare c) (hx : x ≠ 0) : IsSquare (c * x) ↔ ¬ IsSquare x := by
  have hc0 : c ≠ 0 := fun h ↦ hc (h.symm ▸ IsSquare.zero)
  have hcp : c ^ (p / 2) = -1 :=
    (ZMod.pow_div_two_eq_neg_one_or_one p hc0).resolve_left (fun h ↦ hc ((ZMod.euler_criterion p hc0).mpr h))
  have hne : (-1 : ZMod p) ≠ 1 := by
    intro he
    exact hc ((ZMod.euler_criterion p hc0).mpr (hcp.trans he))
  rw [ZMod.euler_criterion p (mul_ne_zero hc0 hx), ZMod.euler_criterion p hx, mul_pow, hcp]
  rcases ZMod.pow_div_two_eq_neg_one_or_one p hx with he | he <;> simp [he, hne]

private theorem semiconj_shift {p : ℕ} [Fact p.Prime] {a b c : ZMod p} (hc : c ≠ 0) :
    Semiconj (Equiv.mulLeft₀ c hc : ZMod p ≃ ZMod p)
      (fun x ↦ quadraticMap (if IsSquare c then a else b) (if IsSquare c then b else a) x + 1)
      (fun x ↦ quadraticMap a b x + c) := by
  classical
  intro x
  change c * (quadraticMap _ _ x + 1) = quadraticMap a b (c * x) + c
  by_cases hx : x = 0
  · simp [hx, quadraticMap]
  by_cases hs : IsSquare c
  · rw [if_pos hs, if_pos hs]
    simp only [quadraticMap, square_mul_iff hc hs, mul_add, mul_one]
    split <;> ring
  · rw [if_neg hs, if_neg hs]
    by_cases hxs : IsSquare x
    · have hcx : ¬ IsSquare (c * x) := fun h ↦ (square_nonsquare_mul_iff hs hx).mp h hxs
      simp only [quadraticMap, if_pos hxs, if_neg hcx, mul_add, mul_one]
      ring
    · have hcx := (square_nonsquare_mul_iff hs hx).mpr hxs
      simp only [quadraticMap, if_neg hxs, if_pos hcx, mul_add, mul_one]
      ring

theorem all_shifts_iff {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (hn : ∃ c : ZMod p, ¬ IsSquare c) :
    (∀ c : ZMod p, c ≠ 0 → hasCycleType (fun x ↦ quadraticMap a b x + c)) ↔
      hasCycleType (fun x ↦ quadraticMap a b x + 1) ∧
        hasCycleType (fun x ↦ quadraticMap b a x + 1) := by
  classical
  constructor
  · intro h
    obtain ⟨c, hc⟩ := hn
    have hc0 : c ≠ 0 := fun he ↦ hc (he.symm ▸ IsSquare.zero)
    have hs := (cycle_iff_semiconj _ (semiconj_shift (a := a) (b := b) hc0)).mpr (h c hc0)
    exact ⟨h 1 one_ne_zero, by simpa only [if_neg hc] using hs⟩
  · rintro ⟨ha, hb⟩ c hc0
    apply (cycle_iff_semiconj _ (semiconj_shift (a := a) (b := b) hc0)).mp
    by_cases hc : IsSquare c
    · simpa only [if_pos hc] using ha
    · simpa only [if_neg hc] using hb

theorem all_shifts_strongComplete {p : ℕ} [NeZero p] (hp : 3 < p)
    {f : ZMod p → ZMod p} (h : ∀ c : ZMod p, hasCycleType (fun x ↦ f x + c)) :
    Bijective (fun x ↦ f x - x) ∧ Bijective (fun x ↦ f x + x) := by
  constructor
  · have hs : Surjective (fun x ↦ f x - x) := by
      intro c
      obtain ⟨_, s, hs, _⟩ := h (-c)
      change f s + -c = s at hs
      exact ⟨s, by linear_combination hs⟩
    exact ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
  · have hi : Injective (fun x ↦ f x + x) := by
      intro x y he
      by_contra hne
      let c := y - f x
      let g : ZMod p → ZMod p := fun u ↦ f u + c
      have hxy : g x = y := by dsimp [g, c]; ring
      have hyx : g y = x := by
        change f x + x = f y + y at he
        dsimp [g, c]
        linear_combination -he
      obtain ⟨hb, s, hs, _⟩ := h c
      have hmove : g x ≠ x := fun e ↦ hne (e.symm.trans hxy)
      have hperiod := (cycle_iff_minimalPeriod hb (s := s) hs hmove).mp (h c)
      have htwo : IsPeriodicPt g 2 x := by
        change g^[2] x = x
        rw [show (2 : ℕ) = 1 + 1 by rfl, iterate_add_apply, iterate_one, hxy, hyx]
      have hle := htwo.minimalPeriod_le (by decide)
      change minimalPeriod g x = p - 1 at hperiod
      rw [hperiod] at hle
      omega
    exact ⟨hi, Finite.injective_iff_surjective.mp hi⟩

theorem minimalPeriod_iff_prime_tests {α : Type*} {f : α → α} {x : α}
    {n : ℕ} (hn : 0 < n) :
    minimalPeriod f x = n ↔ f^[n] x = x ∧
      ∀ q : ℕ, q.Prime → q ∣ n → f^[n / q] x ≠ x := by
  constructor
  · intro hm
    refine ⟨hm ▸ iterate_minimalPeriod, ?_⟩
    intro q hq hqn he
    have hqle := Nat.le_of_dvd hn hqn
    have hpos := Nat.div_pos hqle hq.pos
    have hle := IsPeriodicPt.minimalPeriod_le hpos he
    have hlt := Nat.div_lt_self hn hq.one_lt
    omega
  · rintro ⟨he, htests⟩
    have hper : IsPeriodicPt f n x := he
    obtain ⟨k, hk⟩ := hper.minimalPeriod_dvd
    by_contra hm
    have hneq : k ≠ 1 := fun e ↦ hm (by simpa [e] using hk.symm)
    obtain ⟨q, hq, l, hl⟩ := Nat.exists_prime_and_dvd hneq
    have hn' : n = minimalPeriod f x * l * q := by rw [hk, hl]; ac_rfl
    have hqn : q ∣ n := ⟨minimalPeriod f x * l, by rw [hn', Nat.mul_comm]⟩
    have hd : minimalPeriod f x ∣ n / q := by
      exact ⟨l, by rw [hn', Nat.mul_div_cancel _ hq.pos]⟩
    exact htests q hq hqn (isPeriodicPt_iff_minimalPeriod_dvd.mpr hd).eq

/-- The nonzero orbit of the unshifted map alternates the two square classes. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → ∀ a b : ZMod p,
    hasCycleType (quadraticMap a b) ↔
      ¬ IsSquare a ∧ ¬ IsSquare b ∧ orderOf (a * b) = (p - 1) / 2

/-- A quadratic map permutes the field exactly when both nonzero slopes
belong to the same square class. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → ∀ a b : ZMod p,
    Bijective (quadraticMap a b) ↔ a ≠ 0 ∧ b ≠ 0 ∧ (IsSquare a ↔ IsSquare b)

theorem quadratic_sub_self {p : ℕ} (a b : ZMod p) :
    (fun x ↦ quadraticMap a b x - x) = quadraticMap (a - 1) (b - 1) := by
  classical
  funext x
  by_cases hx : IsSquare x <;> simp [quadraticMap, hx, sub_mul]

private theorem quadratic_add_self {p : ℕ} (a b : ZMod p) :
    (fun x ↦ quadraticMap a b x + x) = quadraticMap (a + 1) (b + 1) := by
  classical
  funext x
  by_cases hx : IsSquare x <;> simp [quadraticMap, hx, add_mul]

private theorem shifted_cycle_iff {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (h2 : H2)
    (a b : ZMod p) (hab : Bijective (quadraticMap a b)) (ha : a ≠ 1) (hb : b ≠ 1)
    (hs : IsSquare (a - 1) ↔ IsSquare (b - 1)) :
    hasCycleType (fun x ↦ quadraticMap a b x + 1) ↔
      minimalPeriod (fun x ↦ quadraticMap a b x + 1) (0 : ZMod p) = p - 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let A : ZMod p → ZMod p := fun x ↦ quadraticMap a b x + 1
  have hBij : Bijective A := (Equiv.addRight (1 : ZMod p)).bijective.comp hab
  have hfix := ((h2 p hp hp2 (a - 1) (b - 1)).mpr
    ⟨sub_ne_zero.mpr ha, sub_ne_zero.mpr hb, hs⟩).2 (-1)
  obtain ⟨s, hs⟩ := hfix
  have hsub : quadraticMap a b s - s = -1 := by
    simpa only [← quadratic_sub_self] using hs
  have hFs : IsFixedPt A s := by
    change quadraticMap a b s + 1 = s
    linear_combination hsub
  have hMove : A 0 ≠ 0 := by
    simp [A, quadraticMap]
  exact cycle_iff_minimalPeriod hBij hFs hMove

theorem triple_cycle_iff (h1 : H1) (h2 : H2) {p : ℕ} (hp : p.Prime)
    (hp3 : 3 < p) (a b : ZMod p) :
    (hasCycleType (quadraticMap a b) ∧
      hasCycleType (fun x ↦ quadraticMap a b x + 1) ∧
      hasCycleType (fun x ↦ quadraticMap b a x + 1)) ↔
    (¬ IsSquare a ∧ ¬ IsSquare b ∧ orderOf (a * b) = (p - 1) / 2 ∧
      (IsSquare (a - 1) ↔ IsSquare (b - 1)) ∧
      a + 1 ≠ 0 ∧ b + 1 ≠ 0 ∧ (IsSquare (a + 1) ↔ IsSquare (b + 1)) ∧
      let A : ZMod p → ZMod p := fun x ↦ quadraticMap a b x + 1
      let B : ZMod p → ZMod p := fun x ↦ quadraticMap b a x + 1
      A^[p - 1] 0 = 0 ∧ B^[p - 1] 0 = 0 ∧
      ∀ q : ℕ, q.Prime → q ∣ p - 1 → A^[(p - 1) / q] 0 ≠ 0 ∧ B^[(p - 1) / q] 0 ≠ 0) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 < p := by omega
  have hn : 0 < p - 1 := by omega
  constructor
  · rintro ⟨hbase, hA, hB⟩
    obtain ⟨ha, hb, ho⟩ := (h1 p hp hp2 a b).mp hbase
    have ha1 : a ≠ 1 := fun e ↦ ha (e.symm ▸ IsSquare.one)
    have hb1 : b ≠ 1 := fun e ↦ hb (e.symm ▸ IsSquare.one)
    have hall (c : ZMod p) : hasCycleType (fun x ↦ quadraticMap a b x + c) := by
      by_cases hc : c = 0
      · simpa [hc] using hbase
      · exact (all_shifts_iff ⟨a, ha⟩).mpr ⟨hA, hB⟩ c hc
    obtain ⟨hminus, hplus⟩ := all_shifts_strongComplete hp3 hall
    rw [quadratic_sub_self] at hminus
    rw [quadratic_add_self] at hplus
    have hm := ((h2 p hp hp2 _ _).mp hminus).2.2
    obtain ⟨hap, hbp, hp'⟩ := (h2 p hp hp2 _ _).mp hplus
    have hbasB := (h1 p hp hp2 b a).mpr ⟨hb, ha, mul_comm b a ▸ ho⟩
    obtain ⟨hAFull, hATests⟩ := (minimalPeriod_iff_prime_tests hn).mp
      ((shifted_cycle_iff hp hp2 h2 a b hbase.1 ha1 hb1 hm).mp hA)
    obtain ⟨hBFull, hBTests⟩ := (minimalPeriod_iff_prime_tests hn).mp
      ((shifted_cycle_iff hp hp2 h2 b a hbasB.1 hb1 ha1 hm.symm).mp hB)
    exact ⟨ha, hb, ho, hm, hap, hbp, hp', hAFull, hBFull,
      fun q hq hqn ↦ ⟨hATests q hq hqn, hBTests q hq hqn⟩⟩
  · rintro ⟨ha, hb, ho, hm, _, _, _, hAFull, hBFull, hTests⟩
    have ha1 : a ≠ 1 := fun e ↦ ha (e.symm ▸ IsSquare.one)
    have hb1 : b ≠ 1 := fun e ↦ hb (e.symm ▸ IsSquare.one)
    have hbase := (h1 p hp hp2 a b).mpr ⟨ha, hb, ho⟩
    have hbasB := (h1 p hp hp2 b a).mpr ⟨hb, ha, mul_comm b a ▸ ho⟩
    refine ⟨hbase, (shifted_cycle_iff hp hp2 h2 a b hbase.1 ha1 hb1 hm).mpr ?_,
      (shifted_cycle_iff hp hp2 h2 b a hbasB.1 hb1 ha1 hm.symm).mpr ?_⟩
    · exact (minimalPeriod_iff_prime_tests hn).mpr
        ⟨hAFull, fun q hq hqn ↦ (hTests q hq hqn).1⟩
    · exact (minimalPeriod_iff_prime_tests hn).mpr
        ⟨hBFull, fun q hq hqn ↦ (hTests q hq hqn).2⟩

/-- A generator of the multiplicative group gives a distinct pair of slopes
with the desired unshifted orbit at every prime at least seven. -/
theorem exists_unshifted (h1 : H1) {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    ∃ a b : ZMod p, a ≠ b ∧ hasCycleType (quadraticMap a b) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  let x : ZMod p := g
  have hx0 : x ≠ 0 := g.ne_zero
  have hOrder : orderOf x = p - 1 := by
    change orderOf (↑g : ZMod p) = p - 1
    rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units]
  have hNot : ¬ IsSquare x := by
    intro hs
    have hd := orderOf_dvd_of_pow_eq_one ((ZMod.euler_criterion p hx0).mp hs)
    rw [hOrder] at hd
    have hle := Nat.le_of_dvd (show 0 < p / 2 by omega) hd
    omega
  have hEven : 2 ∣ p - 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact ⟨p / 2, by omega⟩
  refine ⟨x⁻¹, x ^ 3, ?_, (h1 p hp (by omega) _ _).mpr ⟨?_, ?_, ?_⟩⟩
  · intro h
    have h4 : x ^ 4 = 1 := by
      calc
        x ^ 4 = x ^ 3 * x := by ring
        _ = x⁻¹ * x := by rw [h]
        _ = 1 := inv_mul_cancel₀ hx0
    have hd := orderOf_dvd_of_pow_eq_one h4
    rw [hOrder] at hd
    have hle := Nat.le_of_dvd (by decide : 0 < 4) hd
    omega
  · exact fun h ↦ hNot (isSquare_inv.mp h)
  · intro h
    have hs := h.div (IsSquare.sq x)
    have he : x ^ 3 / x ^ 2 = x := (div_eq_iff (pow_ne_zero _ hx0)).mpr (by ring)
    exact hNot (he ▸ hs)
  · rw [show x ^ 3 = x * x ^ 2 by ring, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul,
      orderOf_pow_of_dvd (by decide : (2 : ℕ) ≠ 0) (hOrder.symm ▸ hEven), hOrder]

/-- Find unbounded primes with primitive-square product and compatible slope
classes for a strong complete mapping. The two remaining orbit tests start at
zero and use only the full iterate and its prime-index divisors. -/
def H3 : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, max N 3 < p ∧ p.Prime ∧ ∃ a b : ZMod p,
    a ≠ b ∧ ¬ IsSquare a ∧ ¬ IsSquare b ∧ orderOf (a * b) = (p - 1) / 2 ∧
    (IsSquare (a - 1) ↔ IsSquare (b - 1)) ∧
    a + 1 ≠ 0 ∧ b + 1 ≠ 0 ∧ (IsSquare (a + 1) ↔ IsSquare (b + 1)) ∧
    let A : ZMod p → ZMod p := fun x ↦ quadraticMap a b x + 1
    let B : ZMod p → ZMod p := fun x ↦ quadraticMap b a x + 1
    A^[p - 1] 0 = 0 ∧ B^[p - 1] 0 = 0 ∧
    ∀ q : ℕ, q.Prime → q ∣ p - 1 → A^[(p - 1) / q] 0 ≠ 0 ∧ B^[(p - 1) / q] 0 ≠ 0

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_512244.main := by
  intro h1 h2 h3
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨p, hpN, hp, a, b, hab, h⟩ := h3 N
  have hp3 : 3 < p := (le_max_right N 3).trans_lt hpN
  exact ⟨p, ⟨hp, by omega, a, b, hab, (triple_cycle_iff h1 h2 hp hp3 a b).mpr h⟩,
    (le_max_left N 3).trans_lt hpN⟩

end OMA.R_mo_512244_R1
