import OMAStatements.S_mo_380168

namespace OMA.P_mo_380168

open OMA.S_mo_380168

/-! ## General DGA abelian-group, ring, and Koszul-sign lemmas -/

private theorem add_zero (A : FilteredDGA) (x : A.Carrier) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private theorem add_right_neg (A : FilteredDGA) (x : A.Carrier) : A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem add_left_cancel (A : FilteredDGA) {a b c : A.Carrier}
    (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h1
  exact h1

private theorem neg_eq_of_add_eq_zero (A : FilteredDGA) {x y : A.Carrier}
    (h : A.add x y = A.zero) : y = A.neg x := by
  apply add_left_cancel A (a := x)
  rw [h, add_right_neg]

private theorem neg_zero (A : FilteredDGA) : A.neg A.zero = A.zero :=
  (neg_eq_of_add_eq_zero A (A.zero_add A.zero)).symm

private theorem neg_neg (A : FilteredDGA) (x : A.Carrier) : A.neg (A.neg x) = x :=
  (neg_eq_of_add_eq_zero A (A.add_left_neg x)).symm

private theorem neg_add (A : FilteredDGA) (x y : A.Carrier) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  symm
  apply neg_eq_of_add_eq_zero A
  calc A.add (A.add x y) (A.add (A.neg x) (A.neg y))
      = A.add x (A.add (A.add y (A.neg x)) (A.neg y)) := by
          rw [A.add_assoc, ← A.add_assoc y]
    _ = A.add x (A.add (A.add (A.neg x) y) (A.neg y)) := by
          rw [A.add_comm y (A.neg x)]
    _ = A.add x (A.add (A.neg x) (A.add y (A.neg y))) := by
          rw [A.add_assoc]
    _ = A.zero := by
          rw [add_right_neg, add_zero, add_right_neg]

private theorem mul_zero (A : FilteredDGA) (x : A.Carrier) : A.mul x A.zero = A.zero := by
  apply add_left_cancel A (a := A.mul x A.zero)
  rw [← A.mul_add, A.zero_add, add_zero]

private theorem zero_mul (A : FilteredDGA) (x : A.Carrier) : A.mul A.zero x = A.zero := by
  apply add_left_cancel A (a := A.mul A.zero x)
  rw [← A.add_mul, A.zero_add, add_zero]

private theorem mul_neg (A : FilteredDGA) (x y : A.Carrier) :
    A.mul x (A.neg y) = A.neg (A.mul x y) := by
  apply neg_eq_of_add_eq_zero A
  rw [← A.mul_add, add_right_neg, mul_zero]

private theorem neg_mul (A : FilteredDGA) (x y : A.Carrier) :
    A.mul (A.neg x) y = A.neg (A.mul x y) := by
  apply neg_eq_of_add_eq_zero A
  rw [← A.add_mul, add_right_neg, zero_mul]

private theorem d_zero (A : FilteredDGA) : A.d A.zero = A.zero := by
  apply add_left_cancel A (a := A.d A.zero)
  rw [← A.d_add, A.zero_add, add_zero]

private theorem d_neg (A : FilteredDGA) (x : A.Carrier) : A.d (A.neg x) = A.neg (A.d x) := by
  apply neg_eq_of_add_eq_zero A
  rw [← A.d_add, add_right_neg, d_zero]

private theorem d_sub (A : FilteredDGA) (x y : A.Carrier) :
    A.d (A.sub x y) = A.sub (A.d x) (A.d y) := by
  simp only [FilteredDGA.sub, A.d_add, d_neg]

private theorem int_mod2_eq_zero_or_one (p : Int) : p % 2 = 0 ∨ p % 2 = 1 := by
  have hge : 0 ≤ p % 2 := Int.emod_nonneg p (by decide : (2 : Int) ≠ 0)
  have hlt : p % 2 < 2 := Int.emod_lt_of_pos p (by decide : (0 : Int) < 2)
  cases h : p % 2 with
  | ofNat n =>
    rw [h] at hlt
    match n, hlt with
    | 0, _ => exact Or.inl rfl
    | 1, _ => exact Or.inr rfl
    | n + 2, hlt =>
      have : (2 : Int) ≤ ((n + 2 : Nat) : Int) :=
        Int.ofNat_le.mpr (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n)))
      exact False.elim (Int.not_lt.mpr this hlt)
  | negSucc n =>
    rw [h] at hge
    exact False.elim (Int.not_le.mpr (Int.negSucc_lt_zero n) hge)

private theorem int_add_one_mod2_of_zero {p : Int} (h : p % 2 = 0) : (p + 1) % 2 = 1 := by
  rw [Int.add_emod, h]; rfl

private theorem int_add_one_mod2_of_one {p : Int} (h : p % 2 = 1) : (p + 1) % 2 = 0 := by
  rw [Int.add_emod, h]; rfl

private theorem int_add_two_mod2 (p : Int) : (p + 2) % 2 = p % 2 := by
  rw [Int.add_emod]; simp

private theorem sgn_add_one (A : FilteredDGA) (p : Int) (x : A.Carrier) :
    A.sgn (p + 1) x = A.neg (A.sgn p x) := by
  simp only [FilteredDGA.sgn]
  cases int_mod2_eq_zero_or_one p with
  | inl h0 =>
    have h1 := int_add_one_mod2_of_zero h0
    simp [h0, h1]
  | inr h1 =>
    have h0 := int_add_one_mod2_of_one h1
    simp [h0, h1, neg_neg]

private theorem sgn_add_two (A : FilteredDGA) (p : Int) (x : A.Carrier) :
    A.sgn (p + 2) x = A.sgn p x := by
  simp only [FilteredDGA.sgn, int_add_two_mod2]

private theorem sgn_idem (A : FilteredDGA) (p : Int) (x : A.Carrier) :
    A.sgn p (A.sgn p x) = x := by
  simp only [FilteredDGA.sgn]
  by_cases h : p % 2 = 0
  · simp [h]
  · simp [h, neg_neg]

private theorem sgn_add_one_cancel (A : FilteredDGA) (p : Int) (x : A.Carrier) :
    A.sgn (p + 1) (A.sgn p x) = A.neg x := by
  rw [sgn_add_one, sgn_idem]

private theorem sgn_add (A : FilteredDGA) (p : Int) (x y : A.Carrier) :
    A.sgn p (A.add x y) = A.add (A.sgn p x) (A.sgn p y) := by
  simp only [FilteredDGA.sgn]
  by_cases h : p % 2 = 0
  · simp [h]
  · simp [h, neg_add]

private theorem sgn_neg (A : FilteredDGA) (p : Int) (x : A.Carrier) :
    A.sgn p (A.neg x) = A.neg (A.sgn p x) := by
  simp only [FilteredDGA.sgn]
  by_cases h : p % 2 = 0
  · simp [h]
  · simp [h]

private theorem sgn_sub (A : FilteredDGA) (p : Int) (x y : A.Carrier) :
    A.sgn p (A.sub x y) = A.sub (A.sgn p x) (A.sgn p y) := by
  simp only [FilteredDGA.sub, sgn_add, sgn_neg]

private theorem sgn_mul_left (A : FilteredDGA) (p : Int) (x y : A.Carrier) :
    A.mul (A.sgn p x) y = A.sgn p (A.mul x y) := by
  simp only [FilteredDGA.sgn]
  by_cases h : p % 2 = 0
  · simp [h]
  · simp [h, neg_mul]

private theorem d_sgn (A : FilteredDGA) (p : Int) (x : A.Carrier) :
    A.d (A.sgn p x) = A.sgn p (A.d x) := by
  simp only [FilteredDGA.sgn]
  by_cases h : p % 2 = 0
  · simp [h]
  · simp [h, d_neg]

private theorem deg_sgn (A : FilteredDGA) (p q : Int) (x : A.Carrier) (hx : A.HasDeg q x) :
    A.HasDeg q (A.sgn p x) := by
  simp only [FilteredDGA.sgn]
  by_cases h : p % 2 = 0
  · simp [h, hx]
  · simp [h, A.deg_neg q x hx]

private theorem filt_sgn (A : FilteredDGA) (p q : Int) (x : A.Carrier) (hx : A.Filt q x) :
    A.Filt q (A.sgn p x) := by
  simp only [FilteredDGA.sgn]
  by_cases h : p % 2 = 0
  · simp [h, hx]
  · simp [h, A.filt_neg q x hx]

private theorem filt_sub (A : FilteredDGA) (p : Int) (x y : A.Carrier)
    (hx : A.Filt p x) (hy : A.Filt p y) : A.Filt p (A.sub x y) :=
  A.filt_add p x (A.neg y) hx (A.filt_neg p y hy)

private theorem d_mul_sgn (A : FilteredDGA) (p : Int) (x y : A.Carrier) (hx : A.HasDeg p x) :
    A.d (A.mul x y) = A.add (A.mul (A.d x) y) (A.sgn p (A.mul x (A.d y))) := by
  rw [A.d_mul p x y hx, ← sgn_mul_left]
  rfl

/-! ## Parts 1 and 2: May's Leibniz Rule and Triple Massey Cocycle Theorem -/

private theorem prove_may_massey_leibniz : MayMasseyLeibnizTheorem := by
  intro A d1 d2 d3 p1 p2 p3 r s a1 a2 a3 u v ha1 _ha2 _ha3 hu _hv hdu hdv
  have hdiff : A.d (A.masseyRep d1 a1 a3 u v) =
      A.add (A.sgn (d1 + 1) (A.mul (A.d a1) v))
            (A.sgn (d1 + d2 - 1) (A.mul u (A.d a3))) := by
    simp only [FilteredDGA.masseyRep]
    rw [A.d_add, d_sgn, d_mul_sgn A d1 a1 v ha1, d_mul_sgn A (d1 + d2 - 1) u a3 hu,
        hdu, hdv, sgn_add, sgn_add_one_cancel, A.mul_assoc]
    calc A.add (A.add (A.sgn (d1 + 1) (A.mul (A.d a1) v)) (A.neg (A.mul a1 (A.mul a2 a3))))
            (A.add (A.mul a1 (A.mul a2 a3)) (A.sgn (d1 + d2 - 1) (A.mul u (A.d a3))))
        = A.add (A.sgn (d1 + 1) (A.mul (A.d a1) v))
            (A.add (A.add (A.neg (A.mul a1 (A.mul a2 a3))) (A.mul a1 (A.mul a2 a3)))
              (A.sgn (d1 + d2 - 1) (A.mul u (A.d a3)))) := by
            rw [A.add_assoc, ← A.add_assoc (A.neg _)]
      _ = A.add (A.sgn (d1 + 1) (A.mul (A.d a1) v))
            (A.sgn (d1 + d2 - 1) (A.mul u (A.d a3))) := by
            rw [A.add_left_neg, A.zero_add]
  refine ⟨hdiff, ?_⟩
  intro ⟨hfa1, hfda1⟩ _ ⟨hfa3, hfda3⟩ hfu hfv
  constructor
  · -- m in F^{p1 + p2 + p3 - s}
    have h1 : A.Filt (p1 + p2 + p3 - s) (A.mul a1 v) := by
      have hm := A.filt_mul p1 (p2 + p3 - s) a1 v hfa1 hfv
      have heq : p1 + (p2 + p3 - s) = p1 + p2 + p3 - s := by
        simp only [Int.sub_eq_add_neg]; ac_rfl
      rw [heq] at hm
      exact hm
    have h2 : A.Filt (p1 + p2 + p3 - s) (A.mul u a3) := by
      have hm := A.filt_mul (p1 + p2 - s) p3 u a3 hfu hfa3
      have heq : (p1 + p2 - s) + p3 = p1 + p2 + p3 - s := by
        simp only [Int.sub_eq_add_neg]; ac_rfl
      rw [heq] at hm
      exact hm
    exact A.filt_add _ _ _ (filt_sgn A _ _ _ h1) h2
  · -- d(m) in F^{p1 + p2 + p3 - s + r}
    rw [hdiff]
    have h1 : A.Filt (p1 + p2 + p3 - s + r) (A.mul (A.d a1) v) := by
      have hm := A.filt_mul (p1 + r) (p2 + p3 - s) (A.d a1) v hfda1 hfv
      have heq : (p1 + r) + (p2 + p3 - s) = p1 + p2 + p3 - s + r := by
        simp only [Int.sub_eq_add_neg]; ac_rfl
      rw [heq] at hm
      exact hm
    have h2 : A.Filt (p1 + p2 + p3 - s + r) (A.mul u (A.d a3)) := by
      have hm := A.filt_mul (p1 + p2 - s) (p3 + r) u (A.d a3) hfu hfda3
      have heq : (p1 + p2 - s) + (p3 + r) = p1 + p2 + p3 - s + r := by
        simp only [Int.sub_eq_add_neg]; ac_rfl
      rw [heq] at hm
      exact hm
    exact A.filt_add _ _ _ (filt_sgn A _ _ _ h1) (filt_sgn A _ _ _ h2)

private theorem prove_massey_cocycle : MasseyCocycleTheorem := by
  intro A d1 d2 d3 a1 a2 a3 u v ha1 ha2 ha3 hu hv hda1 _hda2 hda3 hdu hdv
  constructor
  · have h1 : A.HasDeg (d1 + d2 + d3 - 1) (A.mul a1 v) := by
      have hm := A.deg_mul d1 (d2 + d3 - 1) a1 v ha1 hv
      have heq : d1 + (d2 + d3 - 1) = d1 + d2 + d3 - 1 := by
        simp only [Int.sub_eq_add_neg]; ac_rfl
      rw [heq] at hm
      exact hm
    have h2 : A.HasDeg (d1 + d2 + d3 - 1) (A.mul u a3) := by
      have hm := A.deg_mul (d1 + d2 - 1) d3 u a3 hu ha3
      have heq : (d1 + d2 - 1) + d3 = d1 + d2 + d3 - 1 := by
        simp only [Int.sub_eq_add_neg]; ac_rfl
      rw [heq] at hm
      exact hm
    exact A.deg_add _ _ _ (deg_sgn A _ _ _ h1) h2
  · have hleib := (prove_may_massey_leibniz A d1 d2 d3 0 0 0 0 0 a1 a2 a3 u v
      ha1 ha2 ha3 hu hv hdu hdv).1
    rw [hleib, hda1, hda3, zero_mul, mul_zero]
    have hs1 : A.sgn (d1 + 1) A.zero = A.zero := by
      simp only [FilteredDGA.sgn]
      by_cases h : (d1 + 1) % 2 = 0
      · simp [h]
      · simp [h, neg_zero]
    have hs2 : A.sgn (d1 + d2 - 1) A.zero = A.zero := by
      simp only [FilteredDGA.sgn]
      by_cases h : (d1 + d2 - 1) % 2 = 0
      · simp [h]
      · simp [h, neg_zero]
    rw [hs1, hs2, A.zero_add]

/-! ## Part 3: Spectral-Sequence Differential Hitting a Massey Product -/

private theorem prove_differential_hits_massey : DifferentialHitsMasseyTheorem := by
  intro A dx1 dx2 dx3 p1 p2 p3 r1 r2 r3 s1 s2 x1 x2 x3 u v hx1 hx2 _hx3 hu _hv hdu hdv
  have hdx12 : A.HasDeg (dx1 + dx2 + 1) (A.mul x1 (A.d x2)) := by
    have hm := A.deg_mul dx1 (dx2 + 1) x1 (A.d x2) hx1 (A.deg_d dx2 x2 hx2)
    have heq : dx1 + (dx2 + 1) = dx1 + dx2 + 1 := by ac_rfl
    rw [heq] at hm
    exact hm
  have hdiff : A.d (A.masseyTransgression dx1 dx2 x1 x2 x3 u v) =
      A.masseyRep (dx1 + 1) (A.d x1) (A.d x3) u v := by
    simp only [FilteredDGA.masseyTransgression, FilteredDGA.masseyRep]
    rw [A.d_add, d_sgn, d_sgn, d_sub]
    rw [d_mul_sgn A dx1 x1 v hx1, hdv, sgn_add, sgn_idem]
    rw [d_mul_sgn A (dx1 + dx2 + 1) u x3 hu, hdu]
    rw [d_mul_sgn A (dx1 + dx2 + 1) (A.mul x1 (A.d x2)) x3 hdx12]
    have hd_x1dx2 : A.d (A.mul x1 (A.d x2)) = A.mul (A.d x1) (A.d x2) := by
      rw [d_mul_sgn A dx1 x1 (A.d x2) hx1, A.d_d, mul_zero]
      have hs0 : A.sgn dx1 A.zero = A.zero := by
        simp only [FilteredDGA.sgn]
        by_cases h : dx1 % 2 = 0
        · simp [h]
        · simp [h, neg_zero]
      rw [hs0, add_zero]
    rw [hd_x1dx2]
    -- Cancel ((d x1)(d x2)) x3 inside sub
    have hsub_cancel :
        A.sub (A.add (A.mul (A.mul (A.d x1) (A.d x2)) x3)
                     (A.sgn (dx1 + dx2 + 1) (A.mul u (A.d x3))))
              (A.add (A.mul (A.mul (A.d x1) (A.d x2)) x3)
                     (A.sgn (dx1 + dx2 + 1) (A.mul (A.mul x1 (A.d x2)) (A.d x3)))) =
        A.sub (A.sgn (dx1 + dx2 + 1) (A.mul u (A.d x3)))
              (A.sgn (dx1 + dx2 + 1) (A.mul (A.mul x1 (A.d x2)) (A.d x3))) := by
      simp only [FilteredDGA.sub, neg_add]
      let C := A.mul (A.mul (A.d x1) (A.d x2)) x3
      let P := A.sgn (dx1 + dx2 + 1) (A.mul u (A.d x3))
      let Q := A.sgn (dx1 + dx2 + 1) (A.mul (A.mul x1 (A.d x2)) (A.d x3))
      calc A.add (A.add C P) (A.add (A.neg C) (A.neg Q))
          = A.add (A.add (A.add C P) (A.neg C)) (A.neg Q) := (A.add_assoc _ _ _).symm
        _ = A.add (A.add (A.add P C) (A.neg C)) (A.neg Q) := by rw [A.add_comm C P]
        _ = A.add (A.add P (A.add C (A.neg C))) (A.neg Q) := by rw [A.add_assoc P C]
        _ = A.add P (A.neg Q) := by rw [add_right_neg, add_zero]
    rw [hsub_cancel, sgn_sub, sgn_idem, sgn_idem, A.mul_assoc x1 (A.d x2) (A.d x3)]
    -- Cancel x1 ((d x2)(d x3)) against - x1 ((d x2)(d x3))
    have hs2 : A.sgn (dx1 + 1 + 1) (A.mul (A.d x1) v) = A.sgn dx1 (A.mul (A.d x1) v) := by
      have heq : dx1 + 1 + 1 = dx1 + 2 := by rw [Int.add_assoc]; rfl
      rw [heq, sgn_add_two]
    rw [hs2]
    simp only [FilteredDGA.sub]
    let S := A.sgn dx1 (A.mul (A.d x1) v)
    let T := A.mul x1 (A.mul (A.d x2) (A.d x3))
    let U := A.mul u (A.d x3)
    calc A.add (A.add S T) (A.add U (A.neg T))
        = A.add S (A.add T (A.add (A.neg T) U)) := by rw [A.add_assoc, A.add_comm U (A.neg T)]
      _ = A.add S (A.add (A.add T (A.neg T)) U) := by rw [A.add_assoc T (A.neg T) U]
      _ = A.add S U := by rw [add_right_neg, A.zero_add]
  refine ⟨hdiff, ?_, ?_⟩
  · -- General filtration bounds (b) and (c)
    intro ⟨hfx1, hfdx1⟩ ⟨hfx2, hfdx2⟩ ⟨hfx3, hfdx3⟩ hfu hfv
    let qMin := min (r2 + r3 - s2) (min (r1 + r2 - s1) r2)
    constructor
    · -- xi in F^{p1 + p2 + p3 + qMin}
      have h1 : A.Filt (p1 + p2 + p3 + qMin) (A.mul x1 v) := by
        have hm := A.filt_mul p1 (p2 + p3 + r2 + r3 - s2) x1 v hfx1 hfv
        have hle : p1 + p2 + p3 + qMin ≤ p1 + (p2 + p3 + r2 + r3 - s2) := by
          have hq : qMin ≤ r2 + r3 - s2 := Int.min_le_left _ _
          have heq : p1 + (p2 + p3 + r2 + r3 - s2) = p1 + p2 + p3 + (r2 + r3 - s2) := by
            simp only [Int.sub_eq_add_neg]; ac_rfl
          rw [heq]
          exact Int.add_le_add_left hq (p1 + p2 + p3)
        exact A.filt_mono _ _ _ hle hm
      have h2 : A.Filt (p1 + p2 + p3 + qMin) (A.mul u x3) := by
        have hm := A.filt_mul (p1 + p2 + r1 + r2 - s1) p3 u x3 hfu hfx3
        have hle : p1 + p2 + p3 + qMin ≤ (p1 + p2 + r1 + r2 - s1) + p3 := by
          have hq : qMin ≤ r1 + r2 - s1 :=
            Int.le_trans (Int.min_le_right _ _) (Int.min_le_left _ _)
          have heq : (p1 + p2 + r1 + r2 - s1) + p3 = p1 + p2 + p3 + (r1 + r2 - s1) := by
            simp only [Int.sub_eq_add_neg]; ac_rfl
          rw [heq]
          exact Int.add_le_add_left hq (p1 + p2 + p3)
        exact A.filt_mono _ _ _ hle hm
      have h3 : A.Filt (p1 + p2 + p3 + qMin) (A.mul (A.mul x1 (A.d x2)) x3) := by
        have hm := A.filt_mul (p1 + (p2 + r2)) p3 (A.mul x1 (A.d x2)) x3
          (A.filt_mul p1 (p2 + r2) x1 (A.d x2) hfx1 hfdx2) hfx3
        have hle : p1 + p2 + p3 + qMin ≤ (p1 + (p2 + r2)) + p3 := by
          have hq : qMin ≤ r2 :=
            Int.le_trans (Int.min_le_right _ _) (Int.min_le_right _ _)
          have heq : (p1 + (p2 + r2)) + p3 = p1 + p2 + p3 + r2 := by ac_rfl
          rw [heq]
          exact Int.add_le_add_left hq (p1 + p2 + p3)
        exact A.filt_mono _ _ _ hle hm
      exact A.filt_add _ _ _ (filt_sgn A _ _ _ h1) (filt_sgn A _ _ _ (filt_sub A _ _ _ h2 h3))
    · -- d(xi) in F^{p1 + p2 + p3 + r1 + r2 + r3 - max s1 s2}
      rw [hdiff]
      have h1 : A.Filt (p1 + p2 + p3 + r1 + r2 + r3 - max s1 s2) (A.mul (A.d x1) v) := by
        have hm := A.filt_mul (p1 + r1) (p2 + p3 + r2 + r3 - s2) (A.d x1) v hfdx1 hfv
        have hle : p1 + p2 + p3 + r1 + r2 + r3 - max s1 s2 ≤
            (p1 + r1) + (p2 + p3 + r2 + r3 - s2) := by
          have hneg : -max s1 s2 ≤ -s2 := Int.neg_le_neg (Int.le_max_right s1 s2)
          have heq : (p1 + r1) + (p2 + p3 + r2 + r3 - s2) =
              p1 + p2 + p3 + r1 + r2 + r3 + (-s2) := by
            simp only [Int.sub_eq_add_neg]; ac_rfl
          rw [heq, Int.sub_eq_add_neg]
          exact Int.add_le_add_left hneg _
        exact A.filt_mono _ _ _ hle hm
      have h2 : A.Filt (p1 + p2 + p3 + r1 + r2 + r3 - max s1 s2) (A.mul u (A.d x3)) := by
        have hm := A.filt_mul (p1 + p2 + r1 + r2 - s1) (p3 + r3) u (A.d x3) hfu hfdx3
        have hle : p1 + p2 + p3 + r1 + r2 + r3 - max s1 s2 ≤
            (p1 + p2 + r1 + r2 - s1) + (p3 + r3) := by
          have hneg : -max s1 s2 ≤ -s1 := Int.neg_le_neg (Int.le_max_left s1 s2)
          have heq : (p1 + p2 + r1 + r2 - s1) + (p3 + r3) =
              p1 + p2 + p3 + r1 + r2 + r3 + (-s1) := by
            simp only [Int.sub_eq_add_neg]; ac_rfl
          rw [heq, Int.sub_eq_add_neg]
          exact Int.add_le_add_left hneg _
        exact A.filt_mono _ _ _ hle hm
      exact A.filt_add _ _ _ (filt_sgn A _ _ _ h1) h2
  · -- Equal-page specialization (d): r1 = r2 = r3 = r, s1 = s2 = s <= r
    intro r s hsr ⟨hfx1, hfdx1⟩ ⟨hfx2, hfdx2⟩ ⟨hfx3, hfdx3⟩ hfu hfv
    have h2rs : r ≤ r + r - s := by
      have h1 : 0 ≤ r - s := Int.sub_nonneg.mpr hsr
      have h2 := Int.add_le_add_left h1 r
      rw [Int.add_zero] at h2
      have heq : r + (r - s) = r + r - s := by simp only [Int.sub_eq_add_neg]; ac_rfl
      rw [heq] at h2
      exact h2
    constructor
    · -- xi in F^{p1 + p2 + p3 + r}
      have h1 : A.Filt (p1 + p2 + p3 + r) (A.mul x1 v) := by
        have hm := A.filt_mul p1 (p2 + p3 + r + r - s) x1 v hfx1 hfv
        have hle : p1 + p2 + p3 + r ≤ p1 + (p2 + p3 + r + r - s) := by
          have heq : p1 + (p2 + p3 + r + r - s) = p1 + p2 + p3 + (r + r - s) := by
            simp only [Int.sub_eq_add_neg]; ac_rfl
          rw [heq]
          exact Int.add_le_add_left h2rs (p1 + p2 + p3)
        exact A.filt_mono _ _ _ hle hm
      have h2 : A.Filt (p1 + p2 + p3 + r) (A.mul u x3) := by
        have hm := A.filt_mul (p1 + p2 + r + r - s) p3 u x3 hfu hfx3
        have hle : p1 + p2 + p3 + r ≤ (p1 + p2 + r + r - s) + p3 := by
          have heq : (p1 + p2 + r + r - s) + p3 = p1 + p2 + p3 + (r + r - s) := by
            simp only [Int.sub_eq_add_neg]; ac_rfl
          rw [heq]
          exact Int.add_le_add_left h2rs (p1 + p2 + p3)
        exact A.filt_mono _ _ _ hle hm
      have h3 : A.Filt (p1 + p2 + p3 + r) (A.mul (A.mul x1 (A.d x2)) x3) := by
        have hm := A.filt_mul (p1 + (p2 + r)) p3 (A.mul x1 (A.d x2)) x3
          (A.filt_mul p1 (p2 + r) x1 (A.d x2) hfx1 hfdx2) hfx3
        have heq : (p1 + (p2 + r)) + p3 = p1 + p2 + p3 + r := by ac_rfl
        rw [heq] at hm
        exact hm
      exact A.filt_add _ _ _ (filt_sgn A _ _ _ h1) (filt_sgn A _ _ _ (filt_sub A _ _ _ h2 h3))
    · -- d(xi) in F^{p1 + p2 + p3 + r + (r + r - s)}
      rw [hdiff]
      have h1 : A.Filt (p1 + p2 + p3 + r + (r + r - s)) (A.mul (A.d x1) v) := by
        have hm := A.filt_mul (p1 + r) (p2 + p3 + r + r - s) (A.d x1) v hfdx1 hfv
        have heq : (p1 + r) + (p2 + p3 + r + r - s) = p1 + p2 + p3 + r + (r + r - s) := by
          simp only [Int.sub_eq_add_neg]; ac_rfl
        rw [heq] at hm
        exact hm
      have h2 : A.Filt (p1 + p2 + p3 + r + (r + r - s)) (A.mul u (A.d x3)) := by
        have hm := A.filt_mul (p1 + p2 + r + r - s) (p3 + r) u (A.d x3) hfu hfdx3
        have heq : (p1 + p2 + r + r - s) + (p3 + r) = p1 + p2 + p3 + r + (r + r - s) := by
          simp only [Int.sub_eq_add_neg]; ac_rfl
        rw [heq] at hm
        exact hm
      exact A.filt_add _ _ _ (filt_sgn A _ _ _ h1) h2

/-! ## Part 4: Indeterminacy Formula -/

private theorem prove_massey_indeterminacy : MasseyIndeterminacyTheorem := by
  intro A d1 a1 a3 u v α β
  simp only [FilteredDGA.masseyRep, FilteredDGA.sub, A.mul_add, A.add_mul, sgn_add, neg_add]
  let P := A.sgn (d1 + 1) (A.mul a1 v)
  let Q := A.sgn (d1 + 1) (A.mul a1 β)
  let R := A.mul u a3
  let S := A.mul α a3
  calc A.add (A.add (A.add P Q) (A.add R S)) (A.add (A.neg P) (A.neg R))
      = A.add (A.add (A.add P (A.neg P)) (A.add R (A.neg R))) (A.add Q S) := by
          -- Pure abelian group rearrangement
          have h1 : A.add (A.add (A.add P Q) (A.add R S)) (A.add (A.neg P) (A.neg R)) =
              A.add (A.add P (A.neg P)) (A.add (A.add Q S) (A.add R (A.neg R))) := by
            calc A.add (A.add (A.add P Q) (A.add R S)) (A.add (A.neg P) (A.neg R))
                = A.add P (A.add Q (A.add (A.add R S) (A.add (A.neg P) (A.neg R)))) := by
                    rw [A.add_assoc, A.add_assoc]
              _ = A.add P (A.add Q (A.add (A.neg P) (A.add (A.add R S) (A.neg R)))) := by
                    rw [A.add_comm (A.neg P) (A.neg R), ← A.add_assoc (A.add R S),
                        A.add_comm (A.add (A.add R S) (A.neg R)) (A.neg P)]
              _ = A.add P (A.add (A.neg P) (A.add Q (A.add (A.add R S) (A.neg R)))) := by
                    rw [← A.add_assoc Q (A.neg P), A.add_comm Q (A.neg P), A.add_assoc]
              _ = A.add (A.add P (A.neg P)) (A.add Q (A.add (A.add S R) (A.neg R))) := by
                    rw [← A.add_assoc, A.add_comm R S]
              _ = A.add (A.add P (A.neg P)) (A.add (A.add Q S) (A.add R (A.neg R))) := by
                    rw [A.add_assoc S R (A.neg R), ← A.add_assoc Q S]
          rw [h1, A.add_comm (A.add Q S) (A.add R (A.neg R)), ← A.add_assoc]
    _ = A.add Q S := by
          rw [add_right_neg, add_right_neg, A.zero_add, A.zero_add]

/-! ## Part 5: Concrete Non-Degenerate Witness and Indeterminacy in UT_4(R9) -/

/-- R9 = (Lambda(s, z) tensor Z[t]) / (deg >= 6), 9-dimensional filtered DGA over Z:
    c1 (deg 0, filt 0), cs (deg 1, filt 0), ct (deg 2, filt 2),
    cst (deg 3, filt 2), ct2 (deg 4, filt 4), cst2 (deg 5, filt 4),
    cz (deg 3, filt 3), csz (deg 4, filt 3), ctz (deg 5, filt 5). -/
private structure R9 where
  c1 : Int
  cs : Int
  ct : Int
  cst : Int
  ct2 : Int
  cst2 : Int
  cz : Int
  csz : Int
  ctz : Int
  deriving DecidableEq

namespace R9

private def zero : R9 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
private def sGen : R9 := ⟨0, 1, 0, 0, 0, 0, 0, 0, 0⟩
private def stGen : R9 := ⟨0, 0, 0, 1, 0, 0, 0, 0, 0⟩
private def stPlusZ : R9 := ⟨0, 0, 0, 1, 0, 0, 1, 0, 0⟩

private def add (x y : R9) : R9 :=
  ⟨x.c1 + y.c1, x.cs + y.cs, x.ct + y.ct, x.cst + y.cst,
   x.ct2 + y.ct2, x.cst2 + y.cst2, x.cz + y.cz, x.csz + y.csz, x.ctz + y.ctz⟩

private def neg (x : R9) : R9 :=
  ⟨-x.c1, -x.cs, -x.ct, -x.cst, -x.ct2, -x.cst2, -x.cz, -x.csz, -x.ctz⟩

private def mul (x y : R9) : R9 :=
  ⟨x.c1 * y.c1,
   x.c1 * y.cs + x.cs * y.c1,
   x.c1 * y.ct + x.ct * y.c1,
   x.c1 * y.cst + x.cst * y.c1 + x.cs * y.ct + x.ct * y.cs,
   x.c1 * y.ct2 + x.ct2 * y.c1 + x.ct * y.ct,
   x.c1 * y.cst2 + x.cst2 * y.c1 + x.cs * y.ct2 + x.ct2 * y.cs + x.ct * y.cst + x.cst * y.ct,
   x.c1 * y.cz + x.cz * y.c1,
   x.c1 * y.csz + x.csz * y.c1 + x.cs * y.cz - x.cz * y.cs,
   x.c1 * y.ctz + x.ctz * y.c1 + x.ct * y.cz + x.cz * y.ct⟩

private def d (x : R9) : R9 :=
  ⟨0, 0, x.cs, 0, x.cst, 0, 0, 0, x.csz⟩

private def HasDeg (k : Int) (x : R9) : Prop :=
  (x.c1 ≠ 0 → k = 0) ∧
  (x.cs ≠ 0 → k = 1) ∧
  (x.ct ≠ 0 → k = 2) ∧
  (x.cst ≠ 0 → k = 3) ∧
  (x.ct2 ≠ 0 → k = 4) ∧
  (x.cst2 ≠ 0 → k = 5) ∧
  (x.cz ≠ 0 → k = 3) ∧
  (x.csz ≠ 0 → k = 4) ∧
  (x.ctz ≠ 0 → k = 5)

private def Filt (p : Int) (x : R9) : Prop :=
  (x.c1 ≠ 0 → p ≤ 0) ∧
  (x.cs ≠ 0 → p ≤ 0) ∧
  (x.ct ≠ 0 → p ≤ 2) ∧
  (x.cst ≠ 0 → p ≤ 2) ∧
  (x.ct2 ≠ 0 → p ≤ 4) ∧
  (x.cst2 ≠ 0 → p ≤ 4) ∧
  (x.cz ≠ 0 → p ≤ 3) ∧
  (x.csz ≠ 0 → p ≤ 3) ∧
  (x.ctz ≠ 0 → p ≤ 5)

private theorem mul_assoc (x y z : R9) : mul (mul x y) z = mul x (mul y z) := by
  cases x; cases y; cases z
  simp only [mul]
  congr 1
  · exact Int.mul_assoc _ _ _
  · simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]; ac_rfl
  · simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]; ac_rfl
  · simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]; ac_rfl
  · simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]; ac_rfl
  · simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]; ac_rfl
  · simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]; ac_rfl
  · simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg,
      Int.neg_add, Int.mul_assoc]
    ac_rfl
  · simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]; ac_rfl

private theorem mul_add (x y z : R9) : mul x (add y z) = add (mul x y) (mul x z) := by
  cases x; cases y; cases z
  simp only [mul, add]
  congr 1
  · exact Int.mul_add _ _ _
  · simp only [Int.mul_add]; ac_rfl
  · simp only [Int.mul_add]; ac_rfl
  · simp only [Int.mul_add]; ac_rfl
  · simp only [Int.mul_add]; ac_rfl
  · simp only [Int.mul_add]; ac_rfl
  · simp only [Int.mul_add]; ac_rfl
  · simp only [Int.sub_eq_add_neg, Int.mul_add, Int.neg_add]; ac_rfl
  · simp only [Int.mul_add]; ac_rfl

private theorem add_mul (x y z : R9) : mul (add x y) z = add (mul x z) (mul y z) := by
  cases x; cases y; cases z
  simp only [mul, add]
  congr 1
  · exact Int.add_mul _ _ _
  · simp only [Int.add_mul]; ac_rfl
  · simp only [Int.add_mul]; ac_rfl
  · simp only [Int.add_mul]; ac_rfl
  · simp only [Int.add_mul]; ac_rfl
  · simp only [Int.add_mul]; ac_rfl
  · simp only [Int.add_mul]; ac_rfl
  · simp only [Int.sub_eq_add_neg, Int.add_mul, Int.neg_add]; ac_rfl
  · simp only [Int.add_mul]; ac_rfl

private theorem int_add_ne_zero {a b : Int} (h : a + b ≠ 0) : a ≠ 0 ∨ b ≠ 0 := by
  cases Decidable.em (a = 0) with
  | inl ha =>
    rw [ha, Int.zero_add] at h
    exact Or.inr h
  | inr ha => exact Or.inl ha

private theorem int_sub_ne_zero {a b : Int} (h : a - b ≠ 0) : a ≠ 0 ∨ b ≠ 0 := by
  cases Decidable.em (a = 0) with
  | inl ha =>
    rw [ha, Int.zero_sub] at h
    exact Or.inr (fun hb => h (by rw [hb]; rfl))
  | inr ha => exact Or.inl ha

private theorem int_mul_ne_zero_left {a b : Int} (h : a * b ≠ 0) : a ≠ 0 :=
  fun ha => h (by rw [ha, Int.zero_mul])

private theorem int_mul_ne_zero_right {a b : Int} (h : a * b ≠ 0) : b ≠ 0 :=
  fun hb => h (by rw [hb, Int.mul_zero])

private theorem deg_mul (p q : Int) (x y : R9) (hx : HasDeg p x) (hy : HasDeg q y) :
    HasDeg (p + q) (mul x y) := by
  rcases hx with ⟨hx1, hxs, hxt, hxst, hxt2, hxst2, hxz, hxsz, hxtz⟩
  rcases hy with ⟨hy1, hys, hyt, hyst, hyt2, hyst2, hyz, hysz, hytz⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; rw [hx1 (int_mul_ne_zero_left h), hy1 (int_mul_ne_zero_right h)]; rfl
  · intro h
    cases int_add_ne_zero h with
    | inl h1 => rw [hx1 (int_mul_ne_zero_left h1), hys (int_mul_ne_zero_right h1)]; rfl
    | inr h2 => rw [hxs (int_mul_ne_zero_left h2), hy1 (int_mul_ne_zero_right h2)]; rfl
  · intro h
    cases int_add_ne_zero h with
    | inl h1 => rw [hx1 (int_mul_ne_zero_left h1), hyt (int_mul_ne_zero_right h1)]; rfl
    | inr h2 => rw [hxt (int_mul_ne_zero_left h2), hy1 (int_mul_ne_zero_right h2)]; rfl
  · intro h
    cases int_add_ne_zero h with
    | inl h123 =>
      cases int_add_ne_zero h123 with
      | inl h12 =>
        cases int_add_ne_zero h12 with
        | inl h1 => rw [hx1 (int_mul_ne_zero_left h1), hyst (int_mul_ne_zero_right h1)]; rfl
        | inr h2 => rw [hxst (int_mul_ne_zero_left h2), hy1 (int_mul_ne_zero_right h2)]; rfl
      | inr h3 => rw [hxs (int_mul_ne_zero_left h3), hyt (int_mul_ne_zero_right h3)]; rfl
    | inr h4 => rw [hxt (int_mul_ne_zero_left h4), hys (int_mul_ne_zero_right h4)]; rfl
  · intro h
    cases int_add_ne_zero h with
    | inl h12 =>
      cases int_add_ne_zero h12 with
      | inl h1 => rw [hx1 (int_mul_ne_zero_left h1), hyt2 (int_mul_ne_zero_right h1)]; rfl
      | inr h2 => rw [hxt2 (int_mul_ne_zero_left h2), hy1 (int_mul_ne_zero_right h2)]; rfl
    | inr h3 => rw [hxt (int_mul_ne_zero_left h3), hyt (int_mul_ne_zero_right h3)]; rfl
  · intro h
    cases int_add_ne_zero h with
    | inl h12345 =>
      cases int_add_ne_zero h12345 with
      | inl h1234 =>
        cases int_add_ne_zero h1234 with
        | inl h123 =>
          cases int_add_ne_zero h123 with
          | inl h12 =>
            cases int_add_ne_zero h12 with
            | inl h1 => rw [hx1 (int_mul_ne_zero_left h1), hyst2 (int_mul_ne_zero_right h1)]; rfl
            | inr h2 => rw [hxst2 (int_mul_ne_zero_left h2), hy1 (int_mul_ne_zero_right h2)]; rfl
          | inr h3 => rw [hxs (int_mul_ne_zero_left h3), hyt2 (int_mul_ne_zero_right h3)]; rfl
        | inr h4 => rw [hxt2 (int_mul_ne_zero_left h4), hys (int_mul_ne_zero_right h4)]; rfl
      | inr h5 => rw [hxt (int_mul_ne_zero_left h5), hyst (int_mul_ne_zero_right h5)]; rfl
    | inr h6 => rw [hxst (int_mul_ne_zero_left h6), hyt (int_mul_ne_zero_right h6)]; rfl
  · intro h
    cases int_add_ne_zero h with
    | inl h1 => rw [hx1 (int_mul_ne_zero_left h1), hyz (int_mul_ne_zero_right h1)]; rfl
    | inr h2 => rw [hxz (int_mul_ne_zero_left h2), hy1 (int_mul_ne_zero_right h2)]; rfl
  · intro h
    cases int_sub_ne_zero h with
    | inl h123 =>
      cases int_add_ne_zero h123 with
      | inl h12 =>
        cases int_add_ne_zero h12 with
        | inl h1 => rw [hx1 (int_mul_ne_zero_left h1), hysz (int_mul_ne_zero_right h1)]; rfl
        | inr h2 => rw [hxsz (int_mul_ne_zero_left h2), hy1 (int_mul_ne_zero_right h2)]; rfl
      | inr h3 => rw [hxs (int_mul_ne_zero_left h3), hyz (int_mul_ne_zero_right h3)]; rfl
    | inr h4 => rw [hxz (int_mul_ne_zero_left h4), hys (int_mul_ne_zero_right h4)]; rfl
  · intro h
    cases int_add_ne_zero h with
    | inl h123 =>
      cases int_add_ne_zero h123 with
      | inl h12 =>
        cases int_add_ne_zero h12 with
        | inl h1 => rw [hx1 (int_mul_ne_zero_left h1), hytz (int_mul_ne_zero_right h1)]; rfl
        | inr h2 => rw [hxtz (int_mul_ne_zero_left h2), hy1 (int_mul_ne_zero_right h2)]; rfl
      | inr h3 => rw [hxt (int_mul_ne_zero_left h3), hyz (int_mul_ne_zero_right h3)]; rfl
    | inr h4 => rw [hxz (int_mul_ne_zero_left h4), hyt (int_mul_ne_zero_right h4)]; rfl

private theorem filt_mul (p q : Int) (x y : R9) (hx : Filt p x) (hy : Filt q y) :
    Filt (p + q) (mul x y) := by
  rcases hx with ⟨hx1, hxs, hxt, hxst, hxt2, hxst2, hxz, hxsz, hxtz⟩
  rcases hy with ⟨hy1, hys, hyt, hyst, hyt2, hyst2, hyz, hysz, hytz⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact Int.add_le_add (hx1 (int_mul_ne_zero_left h)) (hy1 (int_mul_ne_zero_right h))
  · intro h
    cases int_add_ne_zero h with
    | inl h1 => exact Int.add_le_add (hx1 (int_mul_ne_zero_left h1)) (hys (int_mul_ne_zero_right h1))
    | inr h2 => exact Int.add_le_add (hxs (int_mul_ne_zero_left h2)) (hy1 (int_mul_ne_zero_right h2))
  · intro h
    cases int_add_ne_zero h with
    | inl h1 => exact Int.add_le_add (hx1 (int_mul_ne_zero_left h1)) (hyt (int_mul_ne_zero_right h1))
    | inr h2 => exact Int.add_le_add (hxt (int_mul_ne_zero_left h2)) (hy1 (int_mul_ne_zero_right h2))
  · intro h
    cases int_add_ne_zero h with
    | inl h123 =>
      cases int_add_ne_zero h123 with
      | inl h12 =>
        cases int_add_ne_zero h12 with
        | inl h1 => exact Int.add_le_add (hx1 (int_mul_ne_zero_left h1)) (hyst (int_mul_ne_zero_right h1))
        | inr h2 => exact Int.add_le_add (hxst (int_mul_ne_zero_left h2)) (hy1 (int_mul_ne_zero_right h2))
      | inr h3 => exact Int.add_le_add (hxs (int_mul_ne_zero_left h3)) (hyt (int_mul_ne_zero_right h3))
    | inr h4 => exact Int.add_le_add (hxt (int_mul_ne_zero_left h4)) (hys (int_mul_ne_zero_right h4))
  · intro h
    cases int_add_ne_zero h with
    | inl h12 =>
      cases int_add_ne_zero h12 with
      | inl h1 => exact Int.add_le_add (hx1 (int_mul_ne_zero_left h1)) (hyt2 (int_mul_ne_zero_right h1))
      | inr h2 => exact Int.add_le_add (hxt2 (int_mul_ne_zero_left h2)) (hy1 (int_mul_ne_zero_right h2))
    | inr h3 => exact Int.add_le_add (hxt (int_mul_ne_zero_left h3)) (hyt (int_mul_ne_zero_right h3))
  · intro h
    cases int_add_ne_zero h with
    | inl h12345 =>
      cases int_add_ne_zero h12345 with
      | inl h1234 =>
        cases int_add_ne_zero h1234 with
        | inl h123 =>
          cases int_add_ne_zero h123 with
          | inl h12 =>
            cases int_add_ne_zero h12 with
            | inl h1 => exact Int.add_le_add (hx1 (int_mul_ne_zero_left h1)) (hyst2 (int_mul_ne_zero_right h1))
            | inr h2 => exact Int.add_le_add (hxst2 (int_mul_ne_zero_left h2)) (hy1 (int_mul_ne_zero_right h2))
          | inr h3 => exact Int.add_le_add (hxs (int_mul_ne_zero_left h3)) (hyt2 (int_mul_ne_zero_right h3))
        | inr h4 => exact Int.add_le_add (hxt2 (int_mul_ne_zero_left h4)) (hys (int_mul_ne_zero_right h4))
      | inr h5 => exact Int.add_le_add (hxt (int_mul_ne_zero_left h5)) (hyst (int_mul_ne_zero_right h5))
    | inr h6 => exact Int.add_le_add (hxst (int_mul_ne_zero_left h6)) (hyt (int_mul_ne_zero_right h6))
  · intro h
    cases int_add_ne_zero h with
    | inl h1 => exact Int.add_le_add (hx1 (int_mul_ne_zero_left h1)) (hyz (int_mul_ne_zero_right h1))
    | inr h2 => exact Int.add_le_add (hxz (int_mul_ne_zero_left h2)) (hy1 (int_mul_ne_zero_right h2))
  · intro h
    cases int_sub_ne_zero h with
    | inl h123 =>
      cases int_add_ne_zero h123 with
      | inl h12 =>
        cases int_add_ne_zero h12 with
        | inl h1 => exact Int.add_le_add (hx1 (int_mul_ne_zero_left h1)) (hysz (int_mul_ne_zero_right h1))
        | inr h2 => exact Int.add_le_add (hxsz (int_mul_ne_zero_left h2)) (hy1 (int_mul_ne_zero_right h2))
      | inr h3 => exact Int.add_le_add (hxs (int_mul_ne_zero_left h3)) (hyz (int_mul_ne_zero_right h3))
    | inr h4 => exact Int.add_le_add (hxz (int_mul_ne_zero_left h4)) (hys (int_mul_ne_zero_right h4))
  · intro h
    cases int_add_ne_zero h with
    | inl h123 =>
      cases int_add_ne_zero h123 with
      | inl h12 =>
        cases int_add_ne_zero h12 with
        | inl h1 => exact Int.add_le_add (hx1 (int_mul_ne_zero_left h1)) (hytz (int_mul_ne_zero_right h1))
        | inr h2 => exact Int.add_le_add (hxtz (int_mul_ne_zero_left h2)) (hy1 (int_mul_ne_zero_right h2))
      | inr h3 => exact Int.add_le_add (hxt (int_mul_ne_zero_left h3)) (hyz (int_mul_ne_zero_right h3))
    | inr h4 => exact Int.add_le_add (hxz (int_mul_ne_zero_left h4)) (hyt (int_mul_ne_zero_right h4))

private theorem d_mul (p : Int) (x y : R9) (hx : HasDeg p x) :
    d (mul x y) = add (mul (d x) y) (mul (if p % 2 = 0 then x else neg x) (d y)) := by
  rcases hx with ⟨hx1, hxs, hxt, hxst, hxt2, hxst2, hxz, hxsz, hxtz⟩
  have hzero_of_ne : ∀ (a : Int) (k : Int), (a ≠ 0 → p = k) → p ≠ k → a = 0 := by
    intro a k h hne
    cases Decidable.em (a = 0) with
    | inl ha => exact ha
    | inr ha => exact False.elim (hne (h ha))
  cases int_mod2_eq_zero_or_one p with
  | inl heven =>
    -- p is even, so odd-degree components of x (cs, cst, cst2, cz, ctz) vanish!
    have hxs0 : x.cs = 0 := hzero_of_ne x.cs 1 hxs (fun h => by rw [h] at heven; exact (by decide : (1 : Int) % 2 ≠ 0) heven)
    have hxst0 : x.cst = 0 := hzero_of_ne x.cst 3 hxst (fun h => by rw [h] at heven; exact (by decide : (3 : Int) % 2 ≠ 0) heven)
    have hxz0 : x.cz = 0 := hzero_of_ne x.cz 3 hxz (fun h => by rw [h] at heven; exact (by decide : (3 : Int) % 2 ≠ 0) heven)
    simp only [heven, if_true]
    cases x; cases y
    simp only at hxs0 hxst0 hxz0
    subst hxs0; subst hxst0; subst hxz0
    simp only [d, mul, add, Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add, Int.sub_zero]
    congr 1
    exact Int.add_comm _ _
  | inr hodd =>
    -- p is odd, so even-degree components of x (c1, ct, ct2, csz) vanish!
    have hx10 : x.c1 = 0 := hzero_of_ne x.c1 0 hx1 (fun h => by rw [h] at hodd; exact (by decide : (0 : Int) % 2 ≠ 1) hodd)
    have hxt0 : x.ct = 0 := hzero_of_ne x.ct 2 hxt (fun h => by rw [h] at hodd; exact (by decide : (2 : Int) % 2 ≠ 1) hodd)
    have hxt20 : x.ct2 = 0 := hzero_of_ne x.ct2 4 hxt2 (fun h => by rw [h] at hodd; exact (by decide : (4 : Int) % 2 ≠ 1) hodd)
    have hxsz0 : x.csz = 0 := hzero_of_ne x.csz 4 hxsz (fun h => by rw [h] at hodd; exact (by decide : (4 : Int) % 2 ≠ 1) hodd)
    have hne : p % 2 ≠ 0 := by rw [hodd]; decide
    simp only [hne, if_false]
    cases x; cases y
    simp only at hx10 hxt0 hxt20 hxsz0
    subst hx10; subst hxt0; subst hxt20; subst hxsz0
    simp only [d, mul, add, neg, Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add,
      Int.neg_zero, Int.neg_mul, Int.sub_eq_add_neg]
    congr 1
    · exact (Int.add_right_neg _).symm
    · have hcancel : ∀ a b : Int, 0 = a + b + (-b + -a) := fun a b => by
        rw [Int.add_comm (-b) (-a), ← Int.neg_add, Int.add_right_neg]
      exact hcancel _ _

end R9

/-- Strictly upper-triangular 4x4 matrices over R9: 6 entries (e12, e23, e34, e13, e24, e14). -/
private structure UT4 where
  e12 : R9
  e23 : R9
  e34 : R9
  e13 : R9
  e24 : R9
  e14 : R9
  deriving DecidableEq

private def ut4DGA : FilteredDGA where
  Carrier := UT4
  zero := ⟨R9.zero, R9.zero, R9.zero, R9.zero, R9.zero, R9.zero⟩
  add := fun a b =>
    ⟨R9.add a.e12 b.e12, R9.add a.e23 b.e23, R9.add a.e34 b.e34,
     R9.add a.e13 b.e13, R9.add a.e24 b.e24, R9.add a.e14 b.e14⟩
  neg := fun a =>
    ⟨R9.neg a.e12, R9.neg a.e23, R9.neg a.e34,
     R9.neg a.e13, R9.neg a.e24, R9.neg a.e14⟩
  mul := fun a b =>
    ⟨R9.zero, R9.zero, R9.zero,
     R9.mul a.e12 b.e23,
     R9.mul a.e23 b.e34,
     R9.add (R9.mul a.e12 b.e24) (R9.mul a.e13 b.e34)⟩
  d := fun a =>
    ⟨R9.d a.e12, R9.d a.e23, R9.d a.e34,
     R9.d a.e13, R9.d a.e24, R9.d a.e14⟩
  add_assoc := fun a b c => by
    cases a; cases b; cases c
    congr 1 <;> (cases ‹R9›; cases ‹R9›; cases ‹R9›; simp only [R9.add, Int.add_assoc])
  add_comm := fun a b => by
    cases a; cases b
    congr 1 <;> (cases ‹R9›; cases ‹R9›; simp only [R9.add, Int.add_comm])
  zero_add := fun a => by
    cases a
    congr 1 <;> (cases ‹R9›; simp only [R9.add, R9.zero, Int.zero_add])
  add_left_neg := fun a => by
    cases a
    congr 1 <;> (cases ‹R9›; simp only [R9.add, R9.neg, R9.zero, Int.add_left_neg])
  mul_assoc := fun a b c => by
    cases a; cases b; cases c
    have hz : ∀ x : R9, R9.mul R9.zero x = R9.zero := fun x => by
      cases x; simp only [R9.mul, R9.zero, Int.zero_mul, Int.add_zero, Int.sub_zero]
    have hzR : ∀ x : R9, R9.mul x R9.zero = R9.zero := fun x => by
      cases x; simp only [R9.mul, R9.zero, Int.mul_zero, Int.add_zero, Int.sub_zero]
    have hza : ∀ x : R9, R9.add R9.zero x = x := fun x => by
      cases x; simp only [R9.add, R9.zero, Int.zero_add]
    have haz : ∀ x : R9, R9.add x R9.zero = x := fun x => by
      cases x; simp only [R9.add, R9.zero, Int.add_zero]
    simp only [hz, hzR, hza, haz, R9.mul_assoc]
  mul_add := fun a b c => by
    cases a; cases b; cases c
    have hzz : R9.add R9.zero R9.zero = R9.zero := rfl
    have hcomm : ∀ p q r s : R9,
        R9.add (R9.add p q) (R9.add r s) = R9.add (R9.add p r) (R9.add q s) := by
      intro p q r s; cases p; cases q; cases r; cases s
      simp only [R9.add]; congr 1 <;> ac_rfl
    simp only [hzz, R9.mul_add, hcomm]
  add_mul := fun a b c => by
    cases a; cases b; cases c
    have hzz : R9.add R9.zero R9.zero = R9.zero := rfl
    have hcomm : ∀ p q r s : R9,
        R9.add (R9.add p q) (R9.add r s) = R9.add (R9.add p r) (R9.add q s) := by
      intro p q r s; cases p; cases q; cases r; cases s
      simp only [R9.add]; congr 1 <;> ac_rfl
    simp only [hzz, R9.add_mul, hcomm]
  d_add := fun _ _ => rfl
  d_d := fun _ => rfl
  HasDeg := fun k a =>
    R9.HasDeg k a.e12 ∧ R9.HasDeg k a.e23 ∧ R9.HasDeg k a.e34 ∧
    R9.HasDeg k a.e13 ∧ R9.HasDeg k a.e24 ∧ R9.HasDeg k a.e14
  deg_zero := fun _ => by
    have hz : ∀ k, R9.HasDeg k R9.zero := fun _ =>
      ⟨fun h => False.elim (h rfl), fun h => False.elim (h rfl), fun h => False.elim (h rfl),
       fun h => False.elim (h rfl), fun h => False.elim (h rfl), fun h => False.elim (h rfl),
       fun h => False.elim (h rfl), fun h => False.elim (h rfl), fun h => False.elim (h rfl)⟩
    exact ⟨hz _, hz _, hz _, hz _, hz _, hz _⟩
  deg_add := fun k a b ha hb => by
    have hadd : ∀ (x y : R9), R9.HasDeg k x → R9.HasDeg k y → R9.HasDeg k (R9.add x y) := by
      intro x y hx hy
      rcases hx with ⟨hx1, hxs, hxt, hxst, hxt2, hxst2, hxz, hxsz, hxtz⟩
      rcases hy with ⟨hy1, hys, hyt, hyst, hyt2, hyst2, hyz, hysz, hytz⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; cases R9.int_add_ne_zero h with | inl h1 => exact hx1 h1 | inr h2 => exact hy1 h2
      · intro h; cases R9.int_add_ne_zero h with | inl h1 => exact hxs h1 | inr h2 => exact hys h2
      · intro h; cases R9.int_add_ne_zero h with | inl h1 => exact hxt h1 | inr h2 => exact hyt h2
      · intro h; cases R9.int_add_ne_zero h with | inl h1 => exact hxst h1 | inr h2 => exact hyst h2
      · intro h; cases R9.int_add_ne_zero h with | inl h1 => exact hxt2 h1 | inr h2 => exact hyt2 h2
      · intro h; cases R9.int_add_ne_zero h with | inl h1 => exact hxst2 h1 | inr h2 => exact hyst2 h2
      · intro h; cases R9.int_add_ne_zero h with | inl h1 => exact hxz h1 | inr h2 => exact hyz h2
      · intro h; cases R9.int_add_ne_zero h with | inl h1 => exact hxsz h1 | inr h2 => exact hysz h2
      · intro h; cases R9.int_add_ne_zero h with | inl h1 => exact hxtz h1 | inr h2 => exact hytz h2
    exact ⟨hadd _ _ ha.1 hb.1, hadd _ _ ha.2.1 hb.2.1, hadd _ _ ha.2.2.1 hb.2.2.1,
           hadd _ _ ha.2.2.2.1 hb.2.2.2.1, hadd _ _ ha.2.2.2.2.1 hb.2.2.2.2.1,
           hadd _ _ ha.2.2.2.2.2 hb.2.2.2.2.2⟩
  deg_neg := fun k a ha => by
    have hneg : ∀ (x : R9), R9.HasDeg k x → R9.HasDeg k (R9.neg x) := by
      intro x hx
      have hn : ∀ n : Int, -n ≠ 0 → n ≠ 0 := fun n h h0 => h (by rw [h0]; rfl)
      exact ⟨fun h => hx.1 (hn _ h), fun h => hx.2.1 (hn _ h), fun h => hx.2.2.1 (hn _ h),
             fun h => hx.2.2.2.1 (hn _ h), fun h => hx.2.2.2.2.1 (hn _ h),
             fun h => hx.2.2.2.2.2.1 (hn _ h), fun h => hx.2.2.2.2.2.2.1 (hn _ h),
             fun h => hx.2.2.2.2.2.2.2.1 (hn _ h), fun h => hx.2.2.2.2.2.2.2.2 (hn _ h)⟩
    exact ⟨hneg _ ha.1, hneg _ ha.2.1, hneg _ ha.2.2.1,
           hneg _ ha.2.2.2.1, hneg _ ha.2.2.2.2.1, hneg _ ha.2.2.2.2.2⟩
  deg_mul := fun p q a b ha hb => by
    have hz : R9.HasDeg (p + q) R9.zero :=
      ⟨fun h => False.elim (h rfl), fun h => False.elim (h rfl), fun h => False.elim (h rfl),
       fun h => False.elim (h rfl), fun h => False.elim (h rfl), fun h => False.elim (h rfl),
       fun h => False.elim (h rfl), fun h => False.elim (h rfl), fun h => False.elim (h rfl)⟩
    have hadd : ∀ (x y : R9), R9.HasDeg (p + q) x → R9.HasDeg (p + q) y →
        R9.HasDeg (p + q) (R9.add x y) := by
      intro x y hx hy
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
              fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · cases R9.int_add_ne_zero h with | inl h1 => exact hx.1 h1 | inr h2 => exact hy.1 h2
      · cases R9.int_add_ne_zero h with | inl h1 => exact hx.2.1 h1 | inr h2 => exact hy.2.1 h2
      · cases R9.int_add_ne_zero h with | inl h1 => exact hx.2.2.1 h1 | inr h2 => exact hy.2.2.1 h2
      · cases R9.int_add_ne_zero h with | inl h1 => exact hx.2.2.2.1 h1 | inr h2 => exact hy.2.2.2.1 h2
      · cases R9.int_add_ne_zero h with | inl h1 => exact hx.2.2.2.2.1 h1 | inr h2 => exact hy.2.2.2.2.1 h2
      · cases R9.int_add_ne_zero h with | inl h1 => exact hx.2.2.2.2.2.1 h1 | inr h2 => exact hy.2.2.2.2.2.1 h2
      · cases R9.int_add_ne_zero h with | inl h1 => exact hx.2.2.2.2.2.2.1 h1 | inr h2 => exact hy.2.2.2.2.2.2.1 h2
      · cases R9.int_add_ne_zero h with | inl h1 => exact hx.2.2.2.2.2.2.2.1 h1 | inr h2 => exact hy.2.2.2.2.2.2.2.1 h2
      · cases R9.int_add_ne_zero h with | inl h1 => exact hx.2.2.2.2.2.2.2.2 h1 | inr h2 => exact hy.2.2.2.2.2.2.2.2 h2
    exact ⟨hz, hz, hz, R9.deg_mul p q _ _ ha.1 hb.2.1, R9.deg_mul p q _ _ ha.2.1 hb.2.2.1,
           hadd _ _ (R9.deg_mul p q _ _ ha.1 hb.2.2.2.2.1) (R9.deg_mul p q _ _ ha.2.2.2.1 hb.2.2.1)⟩
  deg_d := fun k a ha => by
    have hd : ∀ (x : R9), R9.HasDeg k x → R9.HasDeg (k + 1) (R9.d x) := by
      intro x hx
      refine ⟨fun h => False.elim (h rfl), fun h => False.elim (h rfl),
              fun h => by rw [hx.2.1 h]; rfl,
              fun h => False.elim (h rfl),
              fun h => by rw [hx.2.2.2.1 h]; rfl,
              fun h => False.elim (h rfl), fun h => False.elim (h rfl),
              fun h => False.elim (h rfl),
              fun h => by rw [hx.2.2.2.2.2.2.2.1 h]; rfl⟩
    exact ⟨hd _ ha.1, hd _ ha.2.1, hd _ ha.2.2.1,
           hd _ ha.2.2.2.1, hd _ ha.2.2.2.2.1, hd _ ha.2.2.2.2.2⟩
  d_mul := fun p a b ha => by
    have hsign_e12 : (if p % 2 = 0 then a else ⟨R9.neg a.e12, R9.neg a.e23, R9.neg a.e34,
        R9.neg a.e13, R9.neg a.e24, R9.neg a.e14⟩).e12 =
        if p % 2 = 0 then a.e12 else R9.neg a.e12 := by
      by_cases h : p % 2 = 0 <;> simp [h]
    have hsign_e23 : (if p % 2 = 0 then a else ⟨R9.neg a.e12, R9.neg a.e23, R9.neg a.e34,
        R9.neg a.e13, R9.neg a.e24, R9.neg a.e14⟩).e23 =
        if p % 2 = 0 then a.e23 else R9.neg a.e23 := by
      by_cases h : p % 2 = 0 <;> simp [h]
    have hsign_e13 : (if p % 2 = 0 then a else ⟨R9.neg a.e12, R9.neg a.e23, R9.neg a.e34,
        R9.neg a.e13, R9.neg a.e24, R9.neg a.e14⟩).e13 =
        if p % 2 = 0 then a.e13 else R9.neg a.e13 := by
      by_cases h : p % 2 = 0 <;> simp [h]
    have hd_add : ∀ x y : R9, R9.d (R9.add x y) = R9.add (R9.d x) (R9.d y) := by
      intro x y; cases x; cases y; simp only [R9.d, R9.add, Int.add_zero]
    have hrearr : ∀ p1 q1 r1 s1 : R9,
        R9.add (R9.add p1 q1) (R9.add r1 s1) = R9.add (R9.add p1 r1) (R9.add q1 s1) := by
      intro p1 q1 r1 s1; cases p1; cases q1; cases r1; cases s1
      simp only [R9.add]; congr 1 <;> ac_rfl
    dsimp only
    rw [hsign_e12, hsign_e23, hsign_e13, hd_add]
    congr 1
    · exact R9.d_mul p a.e12 b.e23 ha.1
    · exact R9.d_mul p a.e23 b.e34 ha.2.1
    · rw [R9.d_mul p a.e12 b.e24 ha.1, R9.d_mul p a.e13 b.e34 ha.2.2.2.1, hrearr]
  Filt := fun p a =>
    R9.Filt p a.e12 ∧ R9.Filt p a.e23 ∧ R9.Filt p a.e34 ∧
    R9.Filt p a.e13 ∧ R9.Filt p a.e24 ∧ R9.Filt p a.e14
  filt_mono := fun p q a hpq ha => by
    have hm : ∀ (x : R9), R9.Filt q x → R9.Filt p x := fun x hx =>
      ⟨fun h => Int.le_trans hpq (hx.1 h), fun h => Int.le_trans hpq (hx.2.1 h),
       fun h => Int.le_trans hpq (hx.2.2.1 h), fun h => Int.le_trans hpq (hx.2.2.2.1 h),
       fun h => Int.le_trans hpq (hx.2.2.2.2.1 h), fun h => Int.le_trans hpq (hx.2.2.2.2.2.1 h),
       fun h => Int.le_trans hpq (hx.2.2.2.2.2.2.1 h),
       fun h => Int.le_trans hpq (hx.2.2.2.2.2.2.2.1 h),
       fun h => Int.le_trans hpq (hx.2.2.2.2.2.2.2.2 h)⟩
    exact ⟨hm _ ha.1, hm _ ha.2.1, hm _ ha.2.2.1,
           hm _ ha.2.2.2.1, hm _ ha.2.2.2.2.1, hm _ ha.2.2.2.2.2⟩
  filt_zero := fun _ => by
    have hz : ∀ p, R9.Filt p R9.zero := fun _ =>
      ⟨fun h => False.elim (h rfl), fun h => False.elim (h rfl), fun h => False.elim (h rfl),
       fun h => False.elim (h rfl), fun h => False.elim (h rfl), fun h => False.elim (h rfl),
       fun h => False.elim (h rfl), fun h => False.elim (h rfl), fun h => False.elim (h rfl)⟩
    exact ⟨hz _, hz _, hz _, hz _, hz _, hz _⟩
  filt_add := fun p a b ha hb => by
    have hadd : ∀ (x y : R9), R9.Filt p x → R9.Filt p y → R9.Filt p (R9.add x y) := by
      intro x y hx hy
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
              fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · cases R9.int_add_ne_zero h with | inl h1 => exact hx.1 h1 | inr h2 => exact hy.1 h2
      · cases R9.int_add_ne_zero h with | inl h1 => exact hx.2.1 h1 | inr h2 => exact hy.2.1 h2
      · cases R9.int_add_ne_zero h with | inl h1 => exact hx.2.2.1 h1 | inr h2 => exact hy.2.2.1 h2
      · cases R9.int_add_ne_zero h with | inl h1 => exact hx.2.2.2.1 h1 | inr h2 => exact hy.2.2.2.1 h2
      · cases R9.int_add_ne_zero h with | inl h1 => exact hx.2.2.2.2.1 h1 | inr h2 => exact hy.2.2.2.2.1 h2
      · cases R9.int_add_ne_zero h with | inl h1 => exact hx.2.2.2.2.2.1 h1 | inr h2 => exact hy.2.2.2.2.2.1 h2
      · cases R9.int_add_ne_zero h with | inl h1 => exact hx.2.2.2.2.2.2.1 h1 | inr h2 => exact hy.2.2.2.2.2.2.1 h2
      · cases R9.int_add_ne_zero h with | inl h1 => exact hx.2.2.2.2.2.2.2.1 h1 | inr h2 => exact hy.2.2.2.2.2.2.2.1 h2
      · cases R9.int_add_ne_zero h with | inl h1 => exact hx.2.2.2.2.2.2.2.2 h1 | inr h2 => exact hy.2.2.2.2.2.2.2.2 h2
    exact ⟨hadd _ _ ha.1 hb.1, hadd _ _ ha.2.1 hb.2.1, hadd _ _ ha.2.2.1 hb.2.2.1,
           hadd _ _ ha.2.2.2.1 hb.2.2.2.1, hadd _ _ ha.2.2.2.2.1 hb.2.2.2.2.1,
           hadd _ _ ha.2.2.2.2.2 hb.2.2.2.2.2⟩
  filt_neg := fun p a ha => by
    have hneg : ∀ (x : R9), R9.Filt p x → R9.Filt p (R9.neg x) := by
      intro x hx
      have hn : ∀ n : Int, -n ≠ 0 → n ≠ 0 := fun n h h0 => h (by rw [h0]; rfl)
      exact ⟨fun h => hx.1 (hn _ h), fun h => hx.2.1 (hn _ h), fun h => hx.2.2.1 (hn _ h),
             fun h => hx.2.2.2.1 (hn _ h), fun h => hx.2.2.2.2.1 (hn _ h),
             fun h => hx.2.2.2.2.2.1 (hn _ h), fun h => hx.2.2.2.2.2.2.1 (hn _ h),
             fun h => hx.2.2.2.2.2.2.2.1 (hn _ h), fun h => hx.2.2.2.2.2.2.2.2 (hn _ h)⟩
    exact ⟨hneg _ ha.1, hneg _ ha.2.1, hneg _ ha.2.2.1,
           hneg _ ha.2.2.2.1, hneg _ ha.2.2.2.2.1, hneg _ ha.2.2.2.2.2⟩
  filt_d := fun p a ha => by
    have hd : ∀ (x : R9), R9.Filt p x → R9.Filt p (R9.d x) := fun x hx =>
      ⟨fun h => False.elim (h rfl), fun h => False.elim (h rfl),
       fun h => Int.le_trans (hx.2.1 h) (by decide : (0 : Int) ≤ 2),
       fun h => False.elim (h rfl),
       fun h => Int.le_trans (hx.2.2.2.1 h) (by decide : (2 : Int) ≤ 4),
       fun h => False.elim (h rfl), fun h => False.elim (h rfl),
       fun h => False.elim (h rfl),
       fun h => Int.le_trans (hx.2.2.2.2.2.2.2.1 h) (by decide : (3 : Int) ≤ 5)⟩
    exact ⟨hd _ ha.1, hd _ ha.2.1, hd _ ha.2.2.1,
           hd _ ha.2.2.2.1, hd _ ha.2.2.2.2.1, hd _ ha.2.2.2.2.2⟩
  filt_mul := fun p q a b ha hb => by
    have hz : R9.Filt (p + q) R9.zero :=
      ⟨fun h => False.elim (h rfl), fun h => False.elim (h rfl), fun h => False.elim (h rfl),
       fun h => False.elim (h rfl), fun h => False.elim (h rfl), fun h => False.elim (h rfl),
       fun h => False.elim (h rfl), fun h => False.elim (h rfl), fun h => False.elim (h rfl)⟩
    have hadd : ∀ (x y : R9), R9.Filt (p + q) x → R9.Filt (p + q) y →
        R9.Filt (p + q) (R9.add x y) := by
      intro x y hx hy
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
              fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · cases R9.int_add_ne_zero h with | inl h1 => exact hx.1 h1 | inr h2 => exact hy.1 h2
      · cases R9.int_add_ne_zero h with | inl h1 => exact hx.2.1 h1 | inr h2 => exact hy.2.1 h2
      · cases R9.int_add_ne_zero h with | inl h1 => exact hx.2.2.1 h1 | inr h2 => exact hy.2.2.1 h2
      · cases R9.int_add_ne_zero h with | inl h1 => exact hx.2.2.2.1 h1 | inr h2 => exact hy.2.2.2.1 h2
      · cases R9.int_add_ne_zero h with | inl h1 => exact hx.2.2.2.2.1 h1 | inr h2 => exact hy.2.2.2.2.1 h2
      · cases R9.int_add_ne_zero h with | inl h1 => exact hx.2.2.2.2.2.1 h1 | inr h2 => exact hy.2.2.2.2.2.1 h2
      · cases R9.int_add_ne_zero h with | inl h1 => exact hx.2.2.2.2.2.2.1 h1 | inr h2 => exact hy.2.2.2.2.2.2.1 h2
      · cases R9.int_add_ne_zero h with | inl h1 => exact hx.2.2.2.2.2.2.2.1 h1 | inr h2 => exact hy.2.2.2.2.2.2.2.1 h2
      · cases R9.int_add_ne_zero h with | inl h1 => exact hx.2.2.2.2.2.2.2.2 h1 | inr h2 => exact hy.2.2.2.2.2.2.2.2 h2
    exact ⟨hz, hz, hz, R9.filt_mul p q _ _ ha.1 hb.2.1, R9.filt_mul p q _ _ ha.2.1 hb.2.2.1,
           hadd _ _ (R9.filt_mul p q _ _ ha.1 hb.2.2.2.2.1) (R9.filt_mul p q _ _ ha.2.2.2.1 hb.2.2.1)⟩

private theorem prove_concrete_witness : ConcreteNonDegenerateWitness := by
  let x1 : UT4 := ⟨R9.sGen, R9.zero, R9.zero, R9.zero, R9.zero, R9.zero⟩
  let x2 : UT4 := ⟨R9.zero, R9.sGen, R9.zero, R9.zero, R9.zero, R9.zero⟩
  let x3 : UT4 := ⟨R9.zero, R9.zero, R9.sGen, R9.zero, R9.zero, R9.zero⟩
  let u  : UT4 := ⟨R9.zero, R9.zero, R9.zero, R9.stPlusZ, R9.zero, R9.zero⟩
  let u' : UT4 := ⟨R9.zero, R9.zero, R9.zero, R9.stGen, R9.zero, R9.zero⟩
  let v  : UT4 := ⟨R9.zero, R9.zero, R9.zero, R9.zero, R9.stGen, R9.zero⟩
  have hdz : ∀ k, R9.HasDeg k R9.zero := fun _ =>
    ⟨fun h => False.elim (h rfl), fun h => False.elim (h rfl), fun h => False.elim (h rfl),
     fun h => False.elim (h rfl), fun h => False.elim (h rfl), fun h => False.elim (h rfl),
     fun h => False.elim (h rfl), fun h => False.elim (h rfl), fun h => False.elim (h rfl)⟩
  have hfz : ∀ p, R9.Filt p R9.zero := fun _ =>
    ⟨fun h => False.elim (h rfl), fun h => False.elim (h rfl), fun h => False.elim (h rfl),
     fun h => False.elim (h rfl), fun h => False.elim (h rfl), fun h => False.elim (h rfl),
     fun h => False.elim (h rfl), fun h => False.elim (h rfl), fun h => False.elim (h rfl)⟩
  have hds : R9.HasDeg 1 R9.sGen :=
    ⟨fun h => False.elim (h rfl), fun _ => rfl, fun h => False.elim (h rfl),
     fun h => False.elim (h rfl), fun h => False.elim (h rfl), fun h => False.elim (h rfl),
     fun h => False.elim (h rfl), fun h => False.elim (h rfl), fun h => False.elim (h rfl)⟩
  have hdst : R9.HasDeg 3 R9.stGen :=
    ⟨fun h => False.elim (h rfl), fun h => False.elim (h rfl), fun h => False.elim (h rfl),
     fun _ => rfl, fun h => False.elim (h rfl), fun h => False.elim (h rfl),
     fun h => False.elim (h rfl), fun h => False.elim (h rfl), fun h => False.elim (h rfl)⟩
  have hdstz : R9.HasDeg 3 R9.stPlusZ :=
    ⟨fun h => False.elim (h rfl), fun h => False.elim (h rfl), fun h => False.elim (h rfl),
     fun _ => rfl, fun h => False.elim (h rfl), fun h => False.elim (h rfl),
     fun _ => rfl, fun h => False.elim (h rfl), fun h => False.elim (h rfl)⟩
  have hfs : R9.Filt 0 R9.sGen :=
    ⟨fun h => False.elim (h rfl), fun _ => by decide, fun h => False.elim (h rfl),
     fun h => False.elim (h rfl), fun h => False.elim (h rfl), fun h => False.elim (h rfl),
     fun h => False.elim (h rfl), fun h => False.elim (h rfl), fun h => False.elim (h rfl)⟩
  have hfds : R9.Filt 2 (R9.d R9.sGen) :=
    ⟨fun h => False.elim (h rfl), fun h => False.elim (h rfl), fun _ => by decide,
     fun h => False.elim (h rfl), fun h => False.elim (h rfl), fun h => False.elim (h rfl),
     fun h => False.elim (h rfl), fun h => False.elim (h rfl), fun h => False.elim (h rfl)⟩
  have hfst : R9.Filt 2 R9.stGen :=
    ⟨fun h => False.elim (h rfl), fun h => False.elim (h rfl), fun h => False.elim (h rfl),
     fun _ => by decide, fun h => False.elim (h rfl), fun h => False.elim (h rfl),
     fun h => False.elim (h rfl), fun h => False.elim (h rfl), fun h => False.elim (h rfl)⟩
  have hfstz : R9.Filt 2 R9.stPlusZ :=
    ⟨fun h => False.elim (h rfl), fun h => False.elim (h rfl), fun h => False.elim (h rfl),
     fun _ => by decide, fun h => False.elim (h rfl), fun h => False.elim (h rfl),
     fun _ => by decide, fun h => False.elim (h rfl), fun h => False.elim (h rfl)⟩
  refine ⟨ut4DGA, x1, x2, x3, u, u', v,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- HasDeg 1 x1
    exact ⟨hds, hdz 1, hdz 1, hdz 1, hdz 1, hdz 1⟩
  · -- HasDeg 1 x2
    exact ⟨hdz 1, hds, hdz 1, hdz 1, hdz 1, hdz 1⟩
  · -- HasDeg 1 x3
    exact ⟨hdz 1, hdz 1, hds, hdz 1, hdz 1, hdz 1⟩
  · -- HasDeg 3 u
    exact ⟨hdz 3, hdz 3, hdz 3, hdstz, hdz 3, hdz 3⟩
  · -- HasDeg 3 u'
    exact ⟨hdz 3, hdz 3, hdz 3, hdst, hdz 3, hdz 3⟩
  · -- HasDeg 3 v
    exact ⟨hdz 3, hdz 3, hdz 3, hdz 3, hdst, hdz 3⟩
  · -- InZr 2 0 x1
    exact ⟨⟨hfs, hfz 0, hfz 0, hfz 0, hfz 0, hfz 0⟩,
           ⟨hfds, hfz 2, hfz 2, hfz 2, hfz 2, hfz 2⟩⟩
  · -- InZr 2 0 x2
    exact ⟨⟨hfz 0, hfs, hfz 0, hfz 0, hfz 0, hfz 0⟩,
           ⟨hfz 2, hfds, hfz 2, hfz 2, hfz 2, hfz 2⟩⟩
  · -- InZr 2 0 x3
    exact ⟨⟨hfz 0, hfz 0, hfs, hfz 0, hfz 0, hfz 0⟩,
           ⟨hfz 2, hfz 2, hfds, hfz 2, hfz 2, hfz 2⟩⟩
  · -- d x1 != 0
    intro h
    exact (by decide : (1 : Int) ≠ 0) (congrArg (fun m => m.e12.ct) h)
  · -- d x2 != 0
    intro h
    exact (by decide : (1 : Int) ≠ 0) (congrArg (fun m => m.e23.ct) h)
  · -- d x3 != 0
    intro h
    exact (by decide : (1 : Int) ≠ 0) (congrArg (fun m => m.e34.ct) h)
  · -- d u = (d x1)(d x2)
    rfl
  · -- d u' = (d x1)(d x2)
    rfl
  · -- d v = (d x2)(d x3)
    rfl
  · -- Filt 2 u
    exact ⟨hfz 2, hfz 2, hfz 2, hfstz, hfz 2, hfz 2⟩
  · -- Filt 2 u'
    exact ⟨hfz 2, hfz 2, hfz 2, hfst, hfz 2, hfz 2⟩
  · -- Filt 2 v
    exact ⟨hfz 2, hfz 2, hfz 2, hfz 2, hfst, hfz 2⟩
  · -- masseyRep 2 (d x1) (d x3) u v != 0
    intro h
    exact (by decide : (1 : Int) ≠ 0) (congrArg (fun m => m.e14.ctz) h)
  · -- Filt 5 (masseyRep 2 (d x1) (d x3) u v)
    exact ⟨hfz 5, hfz 5, hfz 5, hfz 5, hfz 5,
      ⟨fun h => False.elim (h rfl), fun h => False.elim (h rfl), fun h => False.elim (h rfl),
       fun h => False.elim (h rfl), fun h => False.elim (h rfl), fun h => False.elim (h rfl),
       fun h => False.elim (h rfl), fun h => False.elim (h rfl), fun _ => by decide⟩⟩
  · -- not Filt 6 (masseyRep 2 (d x1) (d x3) u v)
    intro h
    have h65 : (6 : Int) ≤ 5 := h.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)
    exact (by decide : ¬ ((6 : Int) ≤ 5)) h65
  · -- Filt 3 (masseyTransgression 1 1 x1 x2 x3 u v)
    exact ⟨hfz 3, hfz 3, hfz 3, hfz 3, hfz 3,
      ⟨fun h => False.elim (h rfl), fun h => False.elim (h rfl), fun h => False.elim (h rfl),
       fun h => False.elim (h rfl), fun h => False.elim (h rfl), fun h => False.elim (h rfl),
       fun h => False.elim (h rfl), fun _ => by decide, fun h => False.elim (h rfl)⟩⟩
  · -- d (masseyTransgression ...) = masseyRep ...
    rfl
  · -- masseyRep 2 (d x1) (d x3) u' v = 0
    rfl

end OMA.P_mo_380168

theorem OMA.solution : type_of% @OMA.S_mo_380168.main :=
  ⟨OMA.P_mo_380168.prove_massey_cocycle,
   OMA.P_mo_380168.prove_may_massey_leibniz,
   OMA.P_mo_380168.prove_differential_hits_massey,
   OMA.P_mo_380168.prove_massey_indeterminacy,
   OMA.P_mo_380168.prove_concrete_witness⟩
