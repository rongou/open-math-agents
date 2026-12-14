import OMAStatements.S_mo_336160

namespace OMA.P_mo_336160

open OMA.S_mo_336160

/-! ### Auxiliary `Rat` algebra lemmas -/

private theorem rat_sub_eq_zero_iff (a b : Rat) : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 : a - b + b = 0 + b := congrArg (· + b) h
    rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.zero_add] at h1
    exact h1
  · intro h
    rw [h, Rat.sub_eq_add_neg, Rat.add_neg_cancel]

private theorem rat_sq_eq_zero (x : Rat) (h : x * x = 0) : x = 0 := by
  cases Rat.mul_eq_zero.mp h with
  | inl hx => exact hx
  | inr hx => exact hx

private theorem rat_mul_div_cancel (a b : Rat) (ha : a ≠ 0) : a * (b / a) = b := by
  rw [Rat.div_def, Rat.mul_comm b a⁻¹, ← Rat.mul_assoc, Rat.mul_inv_cancel a ha, Rat.one_mul]

private theorem rat_div_mul_cancel (a b : Rat) (hb : b ≠ 0) : a / b * b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel b hb, Rat.mul_one]

private theorem rat_eq_div_of_mul_eq (a b c : Rat) (ha : a ≠ 0) (h : a * b = c) : b = c / a := by
  have h1 : a⁻¹ * (a * b) = a⁻¹ * c := congrArg (a⁻¹ * ·) h
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel a ha, Rat.one_mul, Rat.mul_comm a⁻¹ c] at h1
  rw [Rat.div_def]
  exact h1

private theorem rat_eq_div_of_mul_eq_right (a b c : Rat) (hb : b ≠ 0) (h : a * b = c) :
    a = c / b := by
  rw [Rat.mul_comm] at h
  exact rat_eq_div_of_mul_eq b a c hb h

/-! ### Part 1: Smooth blow-up charts and transition compatibility -/

private theorem blowup_charts_and_gluing :
    (∀ u s : Rat, onCone (chart0 u s)) ∧
    (∀ r w : Rat, onCone (chart1 r w)) ∧
    (∀ u s : Rat, s ≠ 0 →
      glue10 (glue01 u s).1 (glue01 u s).2 = (u, s) ∧
      chart1 (glue01 u s).1 (glue01 u s).2 = chart0 u s) ∧
    (∀ r w : Rat, r ≠ 0 →
      glue01 (glue10 r w).1 (glue10 r w).2 = (r, w) ∧
      chart0 (glue10 r w).1 (glue10 r w).2 = chart1 r w) := by
  refine ⟨fun u s => ?_, fun r w => ?_, fun u s hs => ?_, fun r w hr => ?_⟩
  · dsimp [onCone, chart0]
    rw [← Rat.mul_assoc u (u * s) s, Rat.mul_comm u (u * s), Rat.mul_assoc (u * s) u s]
  · dsimp [onCone, chart1]
    rw [Rat.mul_assoc (r * r) w w, Rat.mul_assoc r r (w * w),
      ← Rat.mul_assoc r w w, Rat.mul_comm (r * w) w, ← Rat.mul_assoc r w (r * w)]
  · dsimp [glue10, glue01, chart1, chart0]
    have hinv : s⁻¹ * s = 1 := Rat.inv_mul_cancel s hs
    have hu : s⁻¹ * s⁻¹ * (u * s * s) = u := by
      rw [Rat.mul_comm (u * s) s, ← Rat.mul_assoc (s⁻¹ * s⁻¹) s (u * s),
        Rat.mul_assoc s⁻¹ s⁻¹ s, hinv, Rat.mul_one, Rat.mul_comm u s,
        ← Rat.mul_assoc s⁻¹ s u, hinv, Rat.one_mul]
    have hm : s⁻¹ * (u * s * s) = u * s := by
      rw [Rat.mul_comm (u * s) s, ← Rat.mul_assoc s⁻¹ s (u * s), hinv, Rat.one_mul]
    refine ⟨?_, ?_⟩
    · rw [hu, Rat.inv_inv]
    · rw [hu, hm]
  · dsimp [glue01, glue10, chart0, chart1]
    have hinv : r * r⁻¹ = 1 := Rat.mul_inv_cancel r hr
    have hw : r * r * w * r⁻¹ * r⁻¹ = w := by
      rw [Rat.mul_comm (r * r) w, Rat.mul_assoc w (r * r) r⁻¹, Rat.mul_assoc r r r⁻¹,
        hinv, Rat.mul_one, Rat.mul_assoc w r r⁻¹, hinv, Rat.mul_one]
    have hm : r * r * w * r⁻¹ = r * w := by
      rw [Rat.mul_comm (r * r) w, Rat.mul_assoc w (r * r) r⁻¹, Rat.mul_assoc r r r⁻¹,
        hinv, Rat.mul_one, Rat.mul_comm w r]
    refine ⟨?_, ?_⟩
    · rw [Rat.inv_inv, hw]
    · rw [hw, hm]

/-! ### Part 2: Isomorphism away from `{0}`, `ℙ¹`-fiber over `{0}`, and non-triviality -/

private theorem resolution_fibers :
    (∀ p : Rat × Rat × Rat, onCone p → p ≠ (0, 0, 0) →
      (p.1 ≠ 0 ∧ ∀ u s : Rat, chart0 u s = p ↔ u = p.1 ∧ s = p.2.1 / p.1) ∨
      (p.2.2 ≠ 0 ∧ ∀ r w : Rat, chart1 r w = p ↔ r = p.2.1 / p.2.2 ∧ w = p.2.2)) ∧
    (∀ u s : Rat, chart0 u s = (0, 0, 0) ↔ u = 0) ∧
    (∀ r w : Rat, chart1 r w = (0, 0, 0) ↔ w = 0) ∧
    (chart0 0 0 = (0, 0, 0) ∧ chart0 0 1 = (0, 0, 0) ∧
      ∀ t : Rat, t ≠ 0 → ∀ u s : Rat, chart0 u s = (t, 0, 0) → u = t ∧ s = 0) := by
  refine ⟨fun ⟨x, y, z⟩ hcone hne => ?_, fun u s => ?_, fun r w => ?_, ?_⟩
  · dsimp [onCone] at hcone
    by_cases hx : x ≠ 0
    · left
      refine ⟨hx, fun u s => ?_⟩
      constructor
      · intro h
        dsimp [chart0] at h
        have hu : u = x := congrArg Prod.fst h
        have hy : u * s = y := congrArg (fun q => q.2.1) h
        rw [hu] at hy
        exact ⟨hu, rat_eq_div_of_mul_eq x s y hx hy⟩
      · rintro ⟨hu, hs⟩
        rw [hu, hs]
        dsimp [chart0]
        have hy : x * (y / x) = y := rat_mul_div_cancel x y hx
        have hz : x * (y / x) * (y / x) = z := by
          rw [hy, Rat.div_def, ← Rat.mul_assoc, ← hcone,
            Rat.mul_comm x z, Rat.mul_assoc z x x⁻¹, Rat.mul_inv_cancel x hx, Rat.mul_one]
        rw [hz, hy]
    · right
      have hx0 : x = 0 := Decidable.of_not_not hx
      have hz : z ≠ 0 := by
        intro hz0
        rw [hx0, Rat.zero_mul] at hcone
        have hy0 : y = 0 := rat_sq_eq_zero y hcone.symm
        exact hne (by rw [hx0, hy0, hz0])
      refine ⟨hz, fun r w => ?_⟩
      constructor
      · intro h
        dsimp [chart1] at h
        have hw : w = z := congrArg (fun q => q.2.2) h
        have hy : r * w = y := congrArg (fun q => q.2.1) h
        rw [hw] at hy
        exact ⟨rat_eq_div_of_mul_eq_right r z y hz hy, hw⟩
      · rintro ⟨hr, hw⟩
        rw [hr, hw]
        dsimp [chart1]
        have hy : y / z * z = y := rat_div_mul_cancel y z hz
        have hx' : y / z * (y / z) * z = x := by
          rw [Rat.mul_assoc, hy, Rat.div_def, Rat.mul_comm y z⁻¹, Rat.mul_assoc,
            ← hcone, Rat.mul_comm x z, ← Rat.mul_assoc, Rat.inv_mul_cancel z hz, Rat.one_mul]
        rw [hx', hy]
  · constructor
    · intro h
      exact congrArg Prod.fst h
    · intro hu
      rw [hu]
      dsimp [chart0]
      rw [Rat.zero_mul, Rat.zero_mul]
  · constructor
    · intro h
      exact congrArg (fun q => q.2.2) h
    · intro hw
      rw [hw]
      dsimp [chart1]
      rw [Rat.mul_zero, Rat.mul_zero]
  · refine ⟨?_, ?_, fun t ht u s h => ?_⟩
    · dsimp [chart0]
      rw [Rat.zero_mul, Rat.zero_mul]
    · dsimp [chart0]
      rw [Rat.zero_mul, Rat.zero_mul]
    · dsimp [chart0] at h
      have hu : u = t := congrArg Prod.fst h
      have hy : u * s = 0 := congrArg (fun q => q.2.1) h
      rw [hu] at hy
      cases Rat.mul_eq_zero.mp hy with
      | inl ht0 => exact False.elim (ht ht0)
      | inr hs0 => exact ⟨hu, hs0⟩

/-! ### Part 3: Zariski tangent space at `0` vs `Y \ {0}` -/

private def dot3 (u v : Rat × Rat × Rat) : Rat :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

private theorem dot3_lincomb (n v1 v2 : Rat × Rat × Rat) (c1 c2 : Rat) :
    dot3 n (c1 * v1.1 + c2 * v2.1, c1 * v1.2.1 + c2 * v2.2.1, c1 * v1.2.2 + c2 * v2.2.2) =
      c1 * dot3 n v1 + c2 * dot3 n v2 := by
  dsimp [dot3]
  rw [Rat.mul_add, Rat.mul_add, Rat.mul_add, Rat.mul_add, Rat.mul_add, Rat.mul_add, Rat.mul_add]
  have h1 : n.1 * (c1 * v1.1) = c1 * (n.1 * v1.1) := by
    rw [← Rat.mul_assoc, Rat.mul_comm n.1 c1, Rat.mul_assoc]
  have h2 : n.1 * (c2 * v2.1) = c2 * (n.1 * v2.1) := by
    rw [← Rat.mul_assoc, Rat.mul_comm n.1 c2, Rat.mul_assoc]
  have h3 : n.2.1 * (c1 * v1.2.1) = c1 * (n.2.1 * v1.2.1) := by
    rw [← Rat.mul_assoc, Rat.mul_comm n.2.1 c1, Rat.mul_assoc]
  have h4 : n.2.1 * (c2 * v2.2.1) = c2 * (n.2.1 * v2.2.1) := by
    rw [← Rat.mul_assoc, Rat.mul_comm n.2.1 c2, Rat.mul_assoc]
  have h5 : n.2.2 * (c1 * v1.2.2) = c1 * (n.2.2 * v1.2.2) := by
    rw [← Rat.mul_assoc, Rat.mul_comm n.2.2 c1, Rat.mul_assoc]
  have h6 : n.2.2 * (c2 * v2.2.2) = c2 * (n.2.2 * v2.2.2) := by
    rw [← Rat.mul_assoc, Rat.mul_comm n.2.2 c2, Rat.mul_assoc]
  rw [h1, h2, h3, h4, h5, h6]
  have rearrange :
      ∀ a1 b1 a2 b2 a3 b3 : Rat,
        (a1 + b1) + (a2 + b2) + (a3 + b3) = (a1 + a2 + a3) + (b1 + b2 + b3) := by
    intro a1 b1 a2 b2 a3 b3
    rw [Rat.add_assoc a1 b1 (a2 + b2), ← Rat.add_assoc b1 a2 b2, Rat.add_comm b1 a2,
      Rat.add_assoc a2 b1 b2, ← Rat.add_assoc a1 a2 (b1 + b2),
      Rat.add_assoc (a1 + a2) (b1 + b2) (a3 + b3),
      ← Rat.add_assoc (b1 + b2) a3 b3, Rat.add_comm (b1 + b2) a3,
      Rat.add_assoc a3 (b1 + b2) b3, ← Rat.add_assoc (a1 + a2) a3 ((b1 + b2) + b3)]
  exact rearrange _ _ _ _ _ _

private theorem cross_dot_left (u v : Rat × Rat × Rat) :
    dot3 (u.2.1 * v.2.2 - u.2.2 * v.2.1,
          u.2.2 * v.1 - u.1 * v.2.2,
          u.1 * v.2.1 - u.2.1 * v.1) u = 0 := by
  dsimp [dot3]
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
    Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.neg_mul, Rat.neg_mul, Rat.neg_mul]
  have t1 : u.2.1 * v.2.2 * u.1 = u.1 * u.2.1 * v.2.2 := by
    rw [Rat.mul_comm (u.2.1 * v.2.2) u.1, ← Rat.mul_assoc]
  have t2 : u.2.2 * v.2.1 * u.1 = u.1 * u.2.2 * v.2.1 := by
    rw [Rat.mul_comm (u.2.2 * v.2.1) u.1, ← Rat.mul_assoc]
  have t3 : u.2.2 * v.1 * u.2.1 = u.2.1 * u.2.2 * v.1 := by
    rw [Rat.mul_comm (u.2.2 * v.1) u.2.1, ← Rat.mul_assoc]
  have t4 : u.1 * v.2.2 * u.2.1 = u.1 * u.2.1 * v.2.2 := by
    rw [Rat.mul_assoc, Rat.mul_comm v.2.2 u.2.1, ← Rat.mul_assoc]
  have t5 : u.1 * v.2.1 * u.2.2 = u.1 * u.2.2 * v.2.1 := by
    rw [Rat.mul_assoc, Rat.mul_comm v.2.1 u.2.2, ← Rat.mul_assoc]
  have t6 : u.2.1 * v.1 * u.2.2 = u.2.1 * u.2.2 * v.1 := by
    rw [Rat.mul_assoc, Rat.mul_comm v.1 u.2.2, ← Rat.mul_assoc]
  rw [t1, t2, t3, t4, t5, t6]
  have cancel3 : ∀ a b c : Rat, a + -b + (c + -a) + (b + -c) = 0 := by
    intro a b c
    rw [Rat.add_assoc a (-b) (c + -a), Rat.add_comm c (-a), ← Rat.add_assoc (-b) (-a) c,
      Rat.add_comm (-b) (-a), Rat.add_assoc (-a) (-b) c, ← Rat.add_assoc a (-a) (-b + c),
      Rat.add_neg_cancel, Rat.zero_add, Rat.add_comm (-b) c, Rat.add_assoc c (-b) (b + -c),
      ← Rat.add_assoc (-b) b (-c), Rat.neg_add_cancel, Rat.zero_add, Rat.add_neg_cancel]
  exact cancel3 _ _ _

private theorem cross_dot_right (u v : Rat × Rat × Rat) :
    dot3 (u.2.1 * v.2.2 - u.2.2 * v.2.1,
          u.2.2 * v.1 - u.1 * v.2.2,
          u.1 * v.2.1 - u.2.1 * v.1) v = 0 := by
  dsimp [dot3]
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
    Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.neg_mul, Rat.neg_mul, Rat.neg_mul]
  have t1 : u.2.1 * v.2.2 * v.1 = u.2.1 * v.1 * v.2.2 := by
    rw [Rat.mul_assoc, Rat.mul_comm v.2.2 v.1, ← Rat.mul_assoc]
  have t2 : u.2.2 * v.2.1 * v.1 = u.2.2 * v.1 * v.2.1 := by
    rw [Rat.mul_assoc, Rat.mul_comm v.2.1 v.1, ← Rat.mul_assoc]
  have t4 : u.1 * v.2.2 * v.2.1 = u.1 * v.2.1 * v.2.2 := by
    rw [Rat.mul_assoc, Rat.mul_comm v.2.2 v.2.1, ← Rat.mul_assoc]
  rw [t1, t2, t4]
  have cancel3 : ∀ a b c : Rat, a + -b + (b + -c) + (c + -a) = 0 := by
    intro a b c
    rw [Rat.add_assoc a (-b) (b + -c), ← Rat.add_assoc (-b) b (-c), Rat.neg_add_cancel,
      Rat.zero_add, Rat.add_assoc a (-c) (c + -a), ← Rat.add_assoc (-c) c (-a),
      Rat.neg_add_cancel, Rat.zero_add, Rat.add_neg_cancel]
  exact cancel3 _ _ _

private theorem not_spanned_from_normal (n v1 v2 : Rat × Rat × Rat)
    (hn : n ≠ (0, 0, 0)) (h1 : dot3 n v1 = 0) (h2 : dot3 n v2 = 0) :
    ∃ w : Rat × Rat × Rat, ∀ c1 c2 : Rat,
      (c1 * v1.1 + c2 * v2.1, c1 * v1.2.1 + c2 * v2.2.1, c1 * v1.2.2 + c2 * v2.2.2) ≠ w := by
  have hzero : ∀ c1 c2 : Rat,
      dot3 n (c1 * v1.1 + c2 * v2.1, c1 * v1.2.1 + c2 * v2.2.1, c1 * v1.2.2 + c2 * v2.2.2) = 0 := by
    intro c1 c2
    rw [dot3_lincomb, h1, h2, Rat.mul_zero, Rat.mul_zero, Rat.add_zero]
  by_cases hn1 : n.1 ≠ 0
  · refine ⟨(1, 0, 0), fun c1 c2 heq => hn1 ?_⟩
    have h := hzero c1 c2
    rw [heq] at h
    dsimp [dot3] at h
    rw [Rat.mul_one, Rat.mul_zero, Rat.mul_zero, Rat.add_zero, Rat.add_zero] at h
    exact h
  · by_cases hn2 : n.2.1 ≠ 0
    · refine ⟨(0, 1, 0), fun c1 c2 heq => hn2 ?_⟩
      have h := hzero c1 c2
      rw [heq] at h
      dsimp [dot3] at h
      rw [Rat.mul_zero, Rat.mul_one, Rat.mul_zero, Rat.zero_add, Rat.add_zero] at h
      exact h
    · have hn3 : n.2.2 ≠ 0 := by
        intro h3
        have h10 : n.1 = 0 := Decidable.of_not_not hn1
        have h20 : n.2.1 = 0 := Decidable.of_not_not hn2
        exact hn (by rcases n with ⟨a, b, c⟩; dsimp at h10 h20 h3; rw [h10, h20, h3])
      refine ⟨(0, 0, 1), fun c1 c2 heq => hn3 ?_⟩
      have h := hzero c1 c2
      rw [heq] at h
      dsimp [dot3] at h
      rw [Rat.mul_zero, Rat.mul_zero, Rat.mul_one, Rat.add_zero, Rat.zero_add] at h
      exact h

private theorem zariski_tangent_obstruction :
    (∀ v : Rat × Rat × Rat, isTangent (0, 0, 0) v) ∧
    (∀ v1 v2 : Rat × Rat × Rat, ∃ w : Rat × Rat × Rat,
      ∀ c1 c2 : Rat,
        (c1 * v1.1 + c2 * v2.1,
         c1 * v1.2.1 + c2 * v2.2.1,
         c1 * v1.2.2 + c2 * v2.2.2) ≠ w) ∧
    (∀ p : Rat × Rat × Rat, onCone p → p ≠ (0, 0, 0) →
      ∃ v : Rat × Rat × Rat, ¬ isTangent p v) := by
  refine ⟨fun v => ?_, fun v1 v2 => ?_, fun ⟨x, y, z⟩ hcone hne => ?_⟩
  · dsimp [isTangent, coneGrad]
    have h0 : -(0 : Rat) = 0 := by
      rw [← Rat.zero_add (-(0 : Rat)), Rat.add_neg_cancel]
    rw [Rat.zero_mul, Rat.mul_zero, h0, Rat.zero_mul, Rat.zero_mul, Rat.zero_add, Rat.zero_add]
  · let cp : Rat × Rat × Rat :=
      (v1.2.1 * v2.2.2 - v1.2.2 * v2.2.1,
       v1.2.2 * v2.1 - v1.1 * v2.2.2,
       v1.1 * v2.2.1 - v1.2.1 * v2.1)
    by_cases hcp : cp ≠ (0, 0, 0)
    · exact not_spanned_from_normal cp v1 v2 hcp (cross_dot_left v1 v2) (cross_dot_right v1 v2)
    · have hcp0 : cp = (0, 0, 0) := Decidable.of_not_not hcp
      have h3 : v1.1 * v2.2.1 = v1.2.1 * v2.1 :=
        (rat_sub_eq_zero_iff _ _).mp (congrArg (fun q => q.2.2) hcp0)
      by_cases hv1 : v1.1 ≠ 0
      · refine not_spanned_from_normal (-v1.2.1, v1.1, 0) v1 v2 ?_ ?_ ?_
        · intro heq
          exact hv1 (congrArg (fun q => q.2.1) heq)
        · dsimp [dot3]
          rw [Rat.neg_mul, Rat.mul_comm v1.2.1 v1.1, Rat.neg_add_cancel,
            Rat.zero_mul, Rat.add_zero]
        · dsimp [dot3]
          rw [Rat.neg_mul, ← h3, Rat.neg_add_cancel, Rat.zero_mul, Rat.add_zero]
      · have hv10 : v1.1 = 0 := Decidable.of_not_not hv1
        by_cases hv2 : v2.1 ≠ 0
        · refine not_spanned_from_normal (-v2.2.1, v2.1, 0) v1 v2 ?_ ?_ ?_
          · intro heq
            exact hv2 (congrArg (fun q => q.2.1) heq)
          · dsimp [dot3]
            rw [hv10, Rat.zero_mul] at h3
            rw [hv10, Rat.mul_zero, Rat.zero_add, Rat.zero_mul, Rat.add_zero,
              Rat.mul_comm v2.1 v1.2.1, ← h3]
          · dsimp [dot3]
            rw [Rat.neg_mul, Rat.mul_comm v2.2.1 v2.1, Rat.neg_add_cancel,
              Rat.zero_mul, Rat.add_zero]
        · have hv20 : v2.1 = 0 := Decidable.of_not_not hv2
          refine not_spanned_from_normal (1, 0, 0) v1 v2 (by decide) ?_ ?_
          · dsimp [dot3]
            rw [hv10, Rat.mul_zero, Rat.zero_mul, Rat.zero_mul, Rat.add_zero, Rat.add_zero]
          · dsimp [dot3]
            rw [hv20, Rat.mul_zero, Rat.zero_mul, Rat.zero_mul, Rat.add_zero, Rat.add_zero]
  · dsimp [onCone] at hcone
    by_cases hx : x ≠ 0
    · refine ⟨(0, 0, 1), fun h => hx ?_⟩
      dsimp [isTangent, coneGrad] at h
      rw [Rat.mul_zero, Rat.mul_zero, Rat.mul_one, Rat.add_zero, Rat.zero_add] at h
      exact h
    · have hx0 : x = 0 := Decidable.of_not_not hx
      have hz : z ≠ 0 := by
        intro hz0
        rw [hx0, Rat.zero_mul] at hcone
        have hy0 : y = 0 := rat_sq_eq_zero y hcone.symm
        exact hne (by rw [hx0, hy0, hz0])
      refine ⟨(1, 0, 0), fun h => hz ?_⟩
      dsimp [isTangent, coneGrad] at h
      rw [Rat.mul_one, Rat.mul_zero, Rat.mul_zero, Rat.add_zero, Rat.add_zero] at h
      exact h

/-! ### Part 4: Embedding-dimension obstruction for l.c.i. factorizations -/

private theorem lci_edim_obstruction :
    ∀ dX r df dimW edimW dimY edimY : Nat,
      dimW = dX + r →
      edimW ≤ dX + r →
      dimW = dimY + df →
      edimW = edimY + df →
      edimY ≤ dimY := by
  intro dX r df dimW edimW dimY edimY h1 h2 h3 h4
  omega

end OMA.P_mo_336160

open OMA.S_mo_336160 OMA.P_mo_336160 in
theorem OMA.solution : type_of% @OMA.S_mo_336160.main :=
  ⟨blowup_charts_and_gluing,
   resolution_fibers,
   zariski_tangent_obstruction,
   lci_edim_obstruction⟩
