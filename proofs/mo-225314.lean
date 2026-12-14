import OMAStatements.S_mo_225314

namespace OMA.P_mo_225314

open OMA.S_mo_225314

/-! ### Section 1: Elementary Field & Algebraic Identities -/

private theorem two_mul_two_eq_four {K : Type*} [Ring K] : (2 : K) * 2 = 4 := by
  calc (2 : K) * 2 = (2 : K) + 2 := mul_two 2
    _ = ((2 + 2 : ℕ) : K) := (Nat.cast_add 2 2).symm
    _ = 4 := rfl

private theorem finset_prod_eq_zero_iff {ι K : Type*} [Field K]
    (s : Finset ι) (f : ι → K) :
    (∏ i ∈ s, f i) = 0 ↔ ∃ i ∈ s, f i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, mul_eq_zero, ih]
    constructor
    · rintro (h0 | ⟨i, hi, h0⟩)
      · exact ⟨x, Finset.mem_insert_self x s, h0⟩
      · exact ⟨i, Finset.mem_insert_of_mem hi, h0⟩
    · rintro ⟨i, hi, h0⟩
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact Or.inl h0
      · exact Or.inr ⟨i, hi', h0⟩

private theorem neg_eq_self_iff_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (x : K) :
    -x = x ↔ x = 0 := by
  constructor
  · intro h
    have hadd : x + x = 0 := by
      calc x + x = -x + x := by rw [h]
        _ = 0 := neg_add_cancel x
    have hmul : (2 : K) * x = 0 := by
      rw [two_mul]; exact hadd
    exact (mul_eq_zero.mp hmul).resolve_left h2
  · intro h; rw [h, neg_zero]

private theorem sq_eq_sq_iff {K : Type*} [Field K] (a b : K) :
    a ^ 2 = b ^ 2 ↔ a = b ∨ a = -b := by
  constructor
  · intro h
    have hprod : (a - b) * (a + b) = 0 := by
      calc (a - b) * (a + b)
          = a * a + a * b - (b * a + b * b) := by rw [sub_mul, mul_add, mul_add]
        _ = a ^ 2 - b ^ 2 := by
            rw [sq, sq, mul_comm b a]
            simp only [sub_eq_add_neg, neg_add]
            calc a * a + a * b + (-(a * b) + -(b * b))
                = a * a + (a * b + -(a * b)) + -(b * b) := by ac_rfl
              _ = a * a + -(b * b) := by rw [add_neg_cancel, add_zero]
        _ = 0 := sub_eq_zero.mpr h
    rcases mul_eq_zero.mp hprod with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  · rintro (rfl | rfl)
    · rfl
    · exact neg_sq b

private theorem sub_mul_sub_eq {K : Type*} [CommRing K] (x₁ x₂ c : K) :
    (x₁ - c) * (x₂ - c) = x₁ * x₂ - c * (x₁ + x₂) + c ^ 2 := by
  rw [sub_mul, mul_sub, mul_sub, mul_add, sq]
  simp only [sub_eq_add_neg, neg_add, neg_neg]
  rw [mul_comm x₁ c]
  simp only [add_assoc]

private theorem vieta_roots {K : Type*} [Field K] {x₁ x₂ y₁ y₂ : K}
    (hsum : x₁ + x₂ = y₁ + y₂) (hprod : x₁ * x₂ = y₁ * y₂) :
    (y₁ = x₁ ∧ y₂ = x₂) ∨ (y₁ = x₂ ∧ y₂ = x₁) := by
  have h0 : (y₁ - x₁) * (y₁ - x₂) = 0 := by
    calc (y₁ - x₁) * (y₁ - x₂)
        = y₁ * y₁ - y₁ * x₂ - (x₁ * y₁ - x₁ * x₂) := by rw [sub_mul, mul_sub, mul_sub]
      _ = y₁ * y₁ - (x₁ + x₂) * y₁ + x₁ * x₂ := by
          rw [add_mul, mul_comm y₁ x₂]
          simp only [sub_eq_add_neg, neg_add, neg_neg]
          ac_rfl
      _ = y₁ * y₁ - (y₁ + y₂) * y₁ + y₁ * y₂ := by rw [hsum, hprod]
      _ = 0 := by
          rw [add_mul, mul_comm y₂ y₁]
          simp only [sub_eq_add_neg, neg_add]
          calc y₁ * y₁ + (-(y₁ * y₁) + -(y₁ * y₂)) + y₁ * y₂
              = (y₁ * y₁ + -(y₁ * y₁)) + (-(y₁ * y₂) + y₁ * y₂) := by ac_rfl
            _ = 0 := by rw [add_neg_cancel, neg_add_cancel, add_zero]
  rcases mul_eq_zero.mp h0 with h1 | h2
  · have hy1 : y₁ = x₁ := sub_eq_zero.mp h1
    refine Or.inl ⟨hy1, ?_⟩
    rw [hy1] at hsum
    exact (add_left_cancel hsum).symm
  · have hy1 : y₁ = x₂ := sub_eq_zero.mp h2
    refine Or.inr ⟨hy1, ?_⟩
    rw [hy1, add_comm x₁ x₂] at hsum
    exact (add_left_cancel hsum).symm

private theorem branchLine_sum_mul {K : Type*} [CommRing K] {g : ℕ}
    (a : Fin (2 * g + 2) → K) (i : Fin (2 * g + 2)) (x₁ x₂ : K) :
    branchLine a i (x₁ + x₂) (x₁ * x₂) = (x₁ - a i) * (x₂ - a i) := by
  dsimp only [branchLine]
  exact (sub_mul_sub_eq x₁ x₂ (a i)).symm

private theorem branchSurfacePoly_sum_mul {K : Type*} [CommRing K] {g : ℕ}
    (a : Fin (2 * g + 2) → K) (x₁ x₂ : K) :
    branchSurfacePoly a (x₁ + x₂) (x₁ * x₂) = branchPoly a x₁ * branchPoly a x₂ := by
  dsimp only [branchSurfacePoly, branchPoly]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => branchLine_sum_mul a i x₁ x₂)

private theorem hypInv_invol {K : Type*} [Ring K] (p : K × K) :
    hypInv (hypInv p) = p := by
  ext <;> simp [hypInv]

/-! ### Section 2: Part 1 — Exact $V_4$-Quotient Realization -/

private theorem part1a_well_defined {K : Type*} [Field K] {g : ℕ}
    (a : Fin (2 * g + 2) → K) (p q : K × K) (hp : OnCurve a p) (hq : OnCurve a q) :
    OnDoublePlane a (quotientMap p q) ∧
    quotientMap q p = quotientMap p q ∧
    quotientMap (hypInv p) (hypInv q) = quotientMap p q := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [OnDoublePlane, quotientMap]
    rw [mul_pow, hp, hq, branchSurfacePoly_sum_mul]
  · dsimp only [quotientMap]
    rw [add_comm q.1 p.1, mul_comm q.1 p.1, mul_comm q.2 p.2]
  · dsimp only [quotientMap, hypInv]
    rw [neg_mul_neg]

private theorem part1b_orbit_separation {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {g : ℕ}
    (a : Fin (2 * g + 2) → K) (p₁ q₁ p₂ q₂ : K × K)
    (hp₁ : OnCurve a p₁) (hq₁ : OnCurve a q₁) (hp₂ : OnCurve a p₂) (hq₂ : OnCurve a q₂) :
    quotientMap p₁ q₁ = quotientMap p₂ q₂ ↔ SameV4Orbit p₁ q₁ p₂ q₂ := by
  constructor
  · intro heq
    have hsum : p₁.1 + q₁.1 = p₂.1 + q₂.1 := congrArg Prod.fst heq
    have hprod : p₁.1 * q₁.1 = p₂.1 * q₂.1 := congrArg (fun x => x.2.1) heq
    have hmul : p₁.2 * q₁.2 = p₂.2 * q₂.2 := congrArg (fun x => x.2.2) heq
    have hcase : ∀ (u₁ v₁ : K × K),
        OnCurve a u₁ → OnCurve a v₁ →
        p₂.1 = u₁.1 → q₂.1 = v₁.1 → u₁.2 * v₁.2 = p₂.2 * q₂.2 →
        (p₂ = u₁ ∧ q₂ = v₁) ∨ (p₂ = hypInv u₁ ∧ q₂ = hypInv v₁) := by
      intro u₁ v₁ hu₁ hv₁ hx1 hx2 hzm
      have hp2_sq : p₂.2 ^ 2 = u₁.2 ^ 2 := by rw [hp₂, hu₁, hx1]
      have hq2_sq : q₂.2 ^ 2 = v₁.2 ^ 2 := by rw [hq₂, hv₁, hx2]
      rcases (sq_eq_sq_iff p₂.2 u₁.2).mp hp2_sq with hp_pos | hp_neg
      · rcases (sq_eq_sq_iff q₂.2 v₁.2).mp hq2_sq with hq_pos | hq_neg
        · exact Or.inl ⟨Prod.ext hx1 hp_pos, Prod.ext hx2 hq_pos⟩
        · have hneg : -(u₁.2 * v₁.2) = u₁.2 * v₁.2 := by
            calc -(u₁.2 * v₁.2) = u₁.2 * -v₁.2 := (mul_neg _ _).symm
              _ = p₂.2 * q₂.2 := by rw [hp_pos, hq_neg]
              _ = u₁.2 * v₁.2 := hzm.symm
          have hz0 : u₁.2 * v₁.2 = 0 := (neg_eq_self_iff_zero h2 _).mp hneg
          rcases mul_eq_zero.mp hz0 with hu0 | hv0
          · have hp_neg' : p₂.2 = -u₁.2 := by rw [hp_pos, hu0, neg_zero]
            exact Or.inr ⟨Prod.ext hx1 hp_neg', Prod.ext hx2 hq_neg⟩
          · have hq_pos' : q₂.2 = v₁.2 := by rw [hq_neg, hv0, neg_zero]
            exact Or.inl ⟨Prod.ext hx1 hp_pos, Prod.ext hx2 hq_pos'⟩
      · rcases (sq_eq_sq_iff q₂.2 v₁.2).mp hq2_sq with hq_pos | hq_neg
        · have hneg : -(u₁.2 * v₁.2) = u₁.2 * v₁.2 := by
            calc -(u₁.2 * v₁.2) = -u₁.2 * v₁.2 := (neg_mul _ _).symm
              _ = p₂.2 * q₂.2 := by rw [hp_neg, hq_pos]
              _ = u₁.2 * v₁.2 := hzm.symm
          have hz0 : u₁.2 * v₁.2 = 0 := (neg_eq_self_iff_zero h2 _).mp hneg
          rcases mul_eq_zero.mp hz0 with hu0 | hv0
          · have hp_pos' : p₂.2 = u₁.2 := by rw [hp_neg, hu0, neg_zero]
            exact Or.inl ⟨Prod.ext hx1 hp_pos', Prod.ext hx2 hq_pos⟩
          · have hq_neg' : q₂.2 = -v₁.2 := by rw [hq_pos, hv0, neg_zero]
            exact Or.inr ⟨Prod.ext hx1 hp_neg, Prod.ext hx2 hq_neg'⟩
        · exact Or.inr ⟨Prod.ext hx1 hp_neg, Prod.ext hx2 hq_neg⟩
    rcases vieta_roots hsum hprod with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
    · rcases hcase p₁ q₁ hp₁ hq₁ hx1 hx2 hmul with h1 | h2'
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2')
    · rcases hcase q₁ p₁ hq₁ hp₁ hx1 hx2 (by rw [mul_comm, hmul]) with h3 | h4
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr h4))
  · rintro (⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩)
    · rw [h1, h2']
    · rw [h1, h2']; exact (part1a_well_defined a p₁ q₁ hp₁ hq₁).2.2.symm
    · rw [h1, h2']; exact (part1a_well_defined a p₁ q₁ hp₁ hq₁).2.1.symm
    · rw [h1, h2', (part1a_well_defined a q₁ p₁ hq₁ hp₁).2.2]
      exact (part1a_well_defined a p₁ q₁ hp₁ hq₁).2.1.symm

/-! ### Section 3: Part 2 — Branch Configuration, Nodes, Conic Splitting, and Fixed Locus -/

private theorem part2a_tangency {K : Type*} [Field K] {g : ℕ}
    (a : Fin (2 * g + 2) → K) (i : Fin (2 * g + 2)) (t : K) :
    OnDiscConic (2 * t) (t ^ 2) ∧ branchLine a i (2 * t) (t ^ 2) = (t - a i) ^ 2 := by
  constructor
  · dsimp only [OnDiscConic]
    rw [mul_pow, sq (2 : K), two_mul_two_eq_four, sub_self]
  · have h := branchLine_sum_mul a i t t
    rw [← two_mul, ← sq, ← sq] at h
    exact h

private theorem part2b_general_position {K : Type*} [Field K] {g : ℕ}
    (a : Fin (2 * g + 2) → K) (hinj : Function.Injective a)
    (i j : Fin (2 * g + 2)) (hij : i ≠ j) :
    (∀ u v : K, (branchLine a i u v = 0 ∧ branchLine a j u v = 0) ↔
      (u, v) = nodePoint a i j) ∧
    ¬ OnDiscConic (nodePoint a i j).1 (nodePoint a i j).2 ∧
    (∀ k : Fin (2 * g + 2), k ≠ i → k ≠ j →
      branchLine a k (nodePoint a i j).1 (nodePoint a i j).2 ≠ 0) ∧
    (∀ i' j' : Fin (2 * g + 2), i' ≠ j' →
      (nodePoint a i j = nodePoint a i' j' ↔ (i = i' ∧ j = j') ∨ (i = j' ∧ j = i'))) := by
  have hne : a i ≠ a j := fun h => hij (hinj h)
  have hdiff_ne : a j - a i ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v
    constructor
    · rintro ⟨hi, hj⟩
      have hsub : branchLine a i u v - branchLine a j u v = 0 := by rw [hi, hj, sub_self]
      have hlin : (a j - a i) * u = (a j - a i) * (a i + a j) := by
        dsimp only [branchLine] at hsub
        have h1 : (a j - a i) * u - (a j ^ 2 - a i ^ 2) = 0 := by
          calc (a j - a i) * u - (a j ^ 2 - a i ^ 2)
              = (v - a i * u + a i ^ 2) - (v - a j * u + a j ^ 2) := by
                rw [sub_mul]
                simp only [sub_eq_add_neg, neg_add, neg_neg]
                calc a j * u + -(a i * u) + (-(a j ^ 2) + a i ^ 2)
                    = (v + -v) + (a j * u + -(a i * u) + (-(a j ^ 2) + a i ^ 2)) := by
                      rw [add_neg_cancel, zero_add]
                  _ = v + -(a i * u) + a i ^ 2 + (-v + a j * u + -(a j ^ 2)) := by ac_rfl
            _ = 0 := hsub
        have h2 : (a j - a i) * u = a j ^ 2 - a i ^ 2 := sub_eq_zero.mp h1
        have h3 : a j ^ 2 - a i ^ 2 = (a j - a i) * (a i + a j) := by
          rw [sub_mul, mul_add, mul_add, sq, sq, mul_comm (a i) (a j)]
          simp only [sub_eq_add_neg, neg_add]
          calc a j * a j + -(a i * a i)
              = a j * a j + -(a i * a i) + (a j * a i + -(a j * a i)) := by
                rw [add_neg_cancel, add_zero]
            _ = a j * a i + a j * a j + (-(a i * a i) + -(a j * a i)) := by ac_rfl
        rw [h2, h3]
      have hu : u = a i + a j := mul_left_cancel₀ hdiff_ne hlin
      have hv : v = a i * a j := by
        dsimp only [branchLine] at hi
        rw [hu, mul_add, sq] at hi
        have hcalc : v - a i * a j = 0 := by
          calc v - a i * a j
              = v - (a i * a i + a i * a j) + a i * a i := by
                simp only [sub_eq_add_neg, neg_add]
                calc v + -(a i * a j)
                    = v + -(a i * a j) + (-(a i * a i) + a i * a i) := by
                      rw [neg_add_cancel, add_zero]
                  _ = v + (-(a i * a i) + -(a i * a j)) + a i * a i := by ac_rfl
            _ = 0 := hi
        exact sub_eq_zero.mp hcalc
      exact Prod.ext hu hv
    · intro heq
      have hu : u = a i + a j := congrArg Prod.fst heq
      have hv : v = a i * a j := congrArg Prod.snd heq
      rw [hu, hv, branchLine_sum_mul, branchLine_sum_mul, sub_self, zero_mul, sub_self, mul_zero]
      exact ⟨rfl, rfl⟩
  · intro hconic
    dsimp only [OnDiscConic, nodePoint] at hconic
    have hsq : (a i - a j) ^ 2 = 0 := by
      have h4 : (4 : K) = 2 + 2 := by
        rw [← two_mul_two_eq_four, mul_two]
      calc (a i - a j) ^ 2
          = (a i + a j) ^ 2 - 4 * (a i * a j) := by
            rw [sq, sq, add_mul, mul_add, mul_add, sub_mul, mul_sub, mul_sub,
                h4, add_mul, two_mul, mul_comm (a j) (a i)]
            simp only [sub_eq_add_neg, neg_add, neg_neg]
            calc a i * a i + -(a i * a j) + (-(a i * a j) + a j * a j)
                = a i * a i + -(a i * a j) + (-(a i * a j) + a j * a j) +
                    ((a i * a j + a i * a j) + -(a i * a j + a i * a j)) := by
                  rw [add_neg_cancel, add_zero]
              _ = a i * a i + a i * a j + (a i * a j + a j * a j) +
                    (-(a i * a j) + -(a i * a j) + (-(a i * a j) + -(a i * a j))) := by
                  simp only [neg_add]; ac_rfl
        _ = 0 := hconic
    rw [sq] at hsq; exact hne (sub_eq_zero.mp ((mul_eq_zero.mp hsq).elim id id))
  · intro k hki hkj hzero
    dsimp only [nodePoint] at hzero
    rw [branchLine_sum_mul] at hzero
    rcases mul_eq_zero.mp hzero with h1 | h2
    · exact hki (hinj (sub_eq_zero.mp h1).symm)
    · exact hkj (hinj (sub_eq_zero.mp h2).symm)
  · intro i' j' _
    constructor
    · intro heq
      have hsum : a i + a j = a i' + a j' := congrArg Prod.fst heq
      have hprod : a i * a j = a i' * a j' := congrArg Prod.snd heq
      rcases vieta_roots hsum hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(hinj h1).symm, (hinj h2).symm⟩
      · exact Or.inr ⟨(hinj h2).symm, (hinj h1).symm⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · dsimp only [nodePoint]
        rw [add_comm, mul_comm]

private theorem card_lt_pairs (m : ℕ) :
    (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)).card = pairCount m := by
  let Slt := Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)
  let Sgt := Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1)
  let Seq := Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2)
  have hgt_eq : Sgt.card = Slt.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro a _ b _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact hq
  have heq_card : Seq.card = m := by
    have hbij : Seq.card = (Finset.univ : Finset (Fin m)).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb h
        have ha' : a.1 = a.2 := (Finset.mem_filter.mp ha).2
        have hb' : b.1 = b.2 := (Finset.mem_filter.mp hb).2
        exact Prod.ext h (ha'.symm.trans (h.trans hb'))
      · intro x _
        exact ⟨(x, x), by simp [Seq], rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hunion : Slt ∪ Sgt ∪ Seq = Finset.univ := by
    ext ⟨i, j⟩
    simp only [Slt, Sgt, Seq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hd1 : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact lt_asymm (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
  have hd2 : Disjoint (Slt ∪ Sgt) Seq := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have heq : p.1 = p.2 := (Finset.mem_filter.mp hp2).2
    rcases Finset.mem_union.mp hp1 with hlt | hgt
    · exact ne_of_lt (Finset.mem_filter.mp hlt).2 heq
    · exact ne_of_gt (Finset.mem_filter.mp hgt).2 heq
  have htotal : Slt.card + Sgt.card + Seq.card = m * m := by
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2,
        hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [hgt_eq, heq_card] at htotal
  have hmul : m * (m - 1) + m = m * m := by
    cases m with
    | zero => rfl
    | succ k => simp [Nat.mul_succ]
  dsimp only [pairCount]
  have h2 : 2 * Slt.card = m * (m - 1) := by omega
  rw [← h2, Nat.mul_div_cancel_left _ (by omega)]

private theorem part2c_conic_splitting {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {g : ℕ}
    (a : Fin (2 * g + 2) → K) :
    (∀ (t z : K),
      (OnDoublePlane a (2 * t, t ^ 2, z) ↔ z = branchPoly a t ∨ z = -branchPoly a t) ∧
      (branchPoly a t = -branchPoly a t ↔ ∃ i : Fin (2 * g + 2), t = a i)) ∧
    (∀ p : K × K, OnCurve a p →
      quotientMap p p = (2 * p.1, p.1 ^ 2, branchPoly a p.1) ∧
      quotientMap p (hypInv p) = (2 * p.1, p.1 ^ 2, -branchPoly a p.1)) := by
  constructor
  · intro t z
    constructor
    · dsimp only [OnDoublePlane]
      have hF : branchSurfacePoly a (2 * t) (t ^ 2) = branchPoly a t ^ 2 := by
        dsimp only [branchSurfacePoly, branchPoly]
        rw [← Finset.prod_pow]
        exact Finset.prod_congr rfl (fun i _ => (part2a_tangency a i t).2)
      rw [hF]
      exact sq_eq_sq_iff z (branchPoly a t)
    · constructor
      · intro h
        have h0 : branchPoly a t = 0 := (neg_eq_self_iff_zero h2 _).mp h.symm
        rcases (finset_prod_eq_zero_iff Finset.univ (fun i => t - a i)).mp h0 with ⟨i, _, hi⟩
        exact ⟨i, sub_eq_zero.mp hi⟩
      · rintro ⟨i, rfl⟩
        have h0 : branchPoly a (a i) = 0 :=
          (finset_prod_eq_zero_iff Finset.univ (fun j => a i - a j)).mpr
            ⟨i, Finset.mem_univ i, sub_self (a i)⟩
        rw [h0, neg_zero]
  · intro p hp
    constructor
    · dsimp only [quotientMap]
      rw [← two_mul, ← sq, ← sq, hp]
    · dsimp only [quotientMap, hypInv]
      rw [← two_mul, ← sq, mul_neg, ← sq, hp]

private theorem part2d_fixed_locus {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (p q : K × K) :
    ((hypInv p = p ∧ hypInv q = q) ∨ (hypInv p = q ∧ hypInv q = p)) ↔
    (q = hypInv p ∨ (p.2 = 0 ∧ q.2 = 0)) := by
  constructor
  · rintro (⟨hp, hq⟩ | ⟨hpq, _⟩)
    · refine Or.inr ⟨?_, ?_⟩
      · exact (neg_eq_self_iff_zero h2 p.2).mp (congrArg Prod.snd hp)
      · exact (neg_eq_self_iff_zero h2 q.2).mp (congrArg Prod.snd hq)
    · exact Or.inl hpq.symm
  · rintro (rfl | ⟨hp0, hq0⟩)
    · exact Or.inr ⟨rfl, hypInv_invol p⟩
    · refine Or.inl ⟨Prod.ext rfl ?_, Prod.ext rfl ?_⟩
      · dsimp only [hypInv]; rw [hp0, neg_zero]
      · dsimp only [hypInv]; rw [hq0, neg_zero]

/-! ### Section 4: Part 3 — Birational Invariants & $g = 2$ vs. $g \ge 3$ Dichotomy -/

private theorem two_mul_pairCount (m : ℕ) : 2 * pairCount m = m * (m - 1) := by
  dsimp only [pairCount]
  have heven : 2 ∣ m * (m - 1) := by
    cases Nat.mod_two_eq_zero_or_one m with
    | inl h =>
      refine ⟨(m / 2) * (m - 1), ?_⟩
      have hm : m = 2 * (m / 2) := by omega
      conv_lhs => arg 1; rw [hm]
      rw [mul_assoc]
    | inr h =>
      refine ⟨m * ((m - 1) / 2), ?_⟩
      have hm : m - 1 = 2 * ((m - 1) / 2) := by omega
      conv_lhs => rw [hm]
      rw [mul_left_comm]
  exact Nat.mul_div_cancel' heven

private theorem nodeCount_formula (g : ℕ) : nodeCount g = (g + 1) * (2 * g + 1) := by
  dsimp only [nodeCount, pairCount]
  have h : (2 * g + 2) * (2 * g + 2 - 1) = 2 * ((g + 1) * (2 * g + 1)) := by
    have h1 : 2 * g + 2 - 1 = 2 * g + 1 := by omega
    rw [h1]
    have h2 : 2 * g + 2 = 2 * (g + 1) := by omega
    rw [h2, mul_assoc]
  rw [h, Nat.mul_div_cancel_left _ (by omega)]

private theorem part3_invariants :
    (∀ g : ℕ, 2 ≤ g →
      nodeCount g = (g + 1) * (2 * g + 1) ∧
      contractedSelfInt g = 2 * g21SelfInt g ∧
      topEulerChar g = 4 * (g : ℤ) ^ 2 + 2 * (g : ℤ) + 4 ∧
      12 * holEulerChar g = canonicalSquare g + topEulerChar g ∧
      canonicalSquare g < 3 * topEulerChar g) ∧
    (nodeCount 2 = 15 ∧ contractedSelfInt 2 = -2 ∧
      canonicalSquare 2 = 0 ∧ geometricGenus 2 = 1 ∧ holEulerChar 2 = 2 ∧ topEulerChar 2 = 24) ∧
    (∀ g : ℕ, 3 ≤ g →
      0 < canonicalSquare g ∧ 3 ≤ geometricGenus g ∧ contractedSelfInt g ≤ -4) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    have hnc : nodeCount g = (g + 1) * (2 * g + 1) := nodeCount_formula g
    have hncZ : (nodeCount g : ℤ) = 2 * (g : ℤ) ^ 2 + 3 * (g : ℤ) + 1 := by
      rw [hnc]
      have hnat : (g + 1) * (2 * g + 1) = 2 * (g * g) + 3 * g + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        have : g * (2 * g) = 2 * (g * g) := by rw [Nat.mul_left_comm]
        omega
      rw [hnat]
      have hsq : (g : ℤ) ^ 2 = (g : ℤ) * (g : ℤ) := sq (g : ℤ)
      rw [hsq]
      push_cast
      omega
    have htop : topEulerChar g = 4 * (g : ℤ) ^ 2 + 2 * (g : ℤ) + 4 := by
      dsimp only [topEulerChar]
      rw [hncZ]
      omega
    have hpg2 : 2 * geometricGenus g = (g : ℤ) ^ 2 - (g : ℤ) := by
      dsimp only [geometricGenus]
      have hnat : 2 * pairCount g = g * (g - 1) := two_mul_pairCount g
      have hZ : (2 * pairCount g : ℤ) = ((g * (g - 1) : ℕ) : ℤ) := by exact_mod_cast hnat
      have hsub : ((g - 1 : ℕ) : ℤ) = (g : ℤ) - 1 := Int.ofNat_sub (by omega)
      rw [Int.natCast_mul, hsub, Int.mul_sub, Int.mul_one, ← sq] at hZ
      exact hZ
    have hK2 : canonicalSquare g = 2 * (g : ℤ) ^ 2 - 8 * (g : ℤ) + 8 := by
      dsimp only [canonicalSquare]
      rw [sq, Int.sub_mul, Int.mul_sub, Int.mul_sub, ← sq]
      omega
    refine ⟨hnc, ?_, htop, ?_, ?_⟩
    · dsimp only [contractedSelfInt, g21SelfInt]; omega
    · dsimp only [holEulerChar]
      have h12 : 12 * (1 + geometricGenus g) = 12 + 6 * (2 * geometricGenus g) := by omega
      rw [h12, hpg2, hK2, htop]
      omega
    · rw [hK2, htop]
      have hg2 : (4 : ℤ) ≤ (g : ℤ) ^ 2 := by
        rw [sq]
        have hnat : 4 ≤ g * g := Nat.mul_le_mul hg hg
        have hZ : ((4 : ℕ) : ℤ) ≤ ((g * g : ℕ) : ℤ) := by exact_mod_cast hnat
        rw [Int.natCast_mul] at hZ
        exact hZ
      have hge0 : (0 : ℤ) ≤ (g : ℤ) ^ 2 := by omega
      omega
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  · intro g hg
    have hgZ : (3 : ℤ) ≤ (g : ℤ) := by exact_mod_cast hg
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [canonicalSquare]
      have hpos : (0 : ℤ) < (g : ℤ) - 2 := by omega
      have hsq : (0 : ℤ) < ((g : ℤ) - 2) ^ 2 := by
        rw [sq]; exact Int.mul_pos hpos hpos
      omega
    · dsimp only [geometricGenus]
      have hnat : 2 * pairCount g = g * (g - 1) := two_mul_pairCount g
      have hge6 : 6 ≤ g * (g - 1) := by
        have h1 : 3 ≤ g := hg
        have h2 : 2 ≤ g - 1 := by omega
        exact Nat.mul_le_mul h1 h2
      have hpc : 3 ≤ pairCount g := by omega
      exact_mod_cast hpc
    · dsimp only [contractedSelfInt]; omega

end OMA.P_mo_225314

open OMA.S_mo_225314 in
theorem OMA.solution : type_of% @OMA.S_mo_225314.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ h2 g a
    exact ⟨fun p q hp hq => OMA.P_mo_225314.part1a_well_defined a p q hp hq,
           fun p₁ q₁ p₂ q₂ hp₁ hq₁ hp₂ hq₂ =>
             OMA.P_mo_225314.part1b_orbit_separation h2 a p₁ q₁ p₂ q₂ hp₁ hq₁ hp₂ hq₂⟩
  · intro K _ h2 g a hinj
    exact ⟨fun i t => OMA.P_mo_225314.part2a_tangency a i t,
           fun i j hij => OMA.P_mo_225314.part2b_general_position a hinj i j hij,
           OMA.P_mo_225314.card_lt_pairs (2 * g + 2),
           (OMA.P_mo_225314.part2c_conic_splitting h2 a).1,
           (OMA.P_mo_225314.part2c_conic_splitting h2 a).2,
           fun p q => OMA.P_mo_225314.part2d_fixed_locus h2 p q⟩
  · exact OMA.P_mo_225314.part3_invariants
