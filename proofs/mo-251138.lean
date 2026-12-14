import OMAStatements.S_mo_251138

namespace OMA.P_mo_251138

open OMA.S_mo_251138

/-! ### Auxiliary integer square lemmas -/

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    change 0 ≤ (((n + 1) * (n + 1) : Nat) : Int)
    exact Int.natCast_nonneg _

private theorem sq_eq_zero_iff (x : Int) : x * x = 0 ↔ x = 0 := by
  constructor
  · intro h
    cases Int.mul_eq_zero.mp h with
    | inl hx => exact hx
    | inr hx => exact hx
  · intro h
    rw [h]
    rfl

private theorem sq_sub_two_mul (a b : Int) :
    (a - 2 * b) * (a - 2 * b) = a * a - 4 * (a * b) + 4 * (b * b) := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have h1 : a * (2 * b) = 2 * (a * b) := by
    rw [← Int.mul_assoc, Int.mul_comm a 2, Int.mul_assoc]
  have h2 : 2 * b * a = 2 * (a * b) := by
    rw [Int.mul_assoc, Int.mul_comm b a]
  have h3 : 2 * b * (2 * b) = 4 * (b * b) := by
    rw [Int.mul_assoc, ← Int.mul_assoc b 2 b, Int.mul_comm b 2, Int.mul_assoc 2 b b,
      ← Int.mul_assoc 2 2 (b * b)]
    rfl
  rw [h1, h2, h3]
  omega

/-! ### Part 1: Local involution `τ(u, v) = (-u, -v)` and `A_1` quotient -/

private theorem local_involution_a1 :
    (∀ u v : Int, tauPlane u v = (u, v) ↔ u = 0 ∧ v = 0) ∧
    (∀ u v : Int,
      let q := a1Quot u v
      a1Quot (-u) (-v) = q ∧ q.1 * q.2.2 - q.2.1 * q.2.1 = 0) := by
  refine ⟨fun u v => ?_, fun u v => ?_⟩
  · unfold tauPlane
    constructor
    · intro h
      have hu : -u = u := congrArg Prod.fst h
      have hv : -v = v := congrArg Prod.snd h
      omega
    · rintro ⟨hu, hv⟩
      rw [hu, hv]
      rfl
  · dsimp [a1Quot]
    refine ⟨?_, ?_⟩
    · rw [Int.neg_mul_neg, Int.neg_mul_neg, Int.neg_mul_neg]
    · have h : u * u * (v * v) = u * v * (u * v) := by
        rw [Int.mul_assoc u u (v * v), ← Int.mul_assoc u v v, Int.mul_comm (u * v) v,
          ← Int.mul_assoc u v (u * v)]
      rw [h, Int.sub_self]

/-! ### Part 2: Blowup charts and smooth quotient -/

private theorem blowup_smooth_quotient :
    (∀ u s : Int,
      blowupChart1 (tauChart1 u s).1 (tauChart1 u s).2 = tauPlane (blowupChart1 u s).1 (blowupChart1 u s).2 ∧
      (tauChart1 u s = (u, s) ↔ u = 0) ∧
      smoothQuot1 (tauChart1 u s).1 (tauChart1 u s).2 = smoothQuot1 u s) ∧
    (∀ r v : Int,
      blowupChart2 (tauChart2 r v).1 (tauChart2 r v).2 = tauPlane (blowupChart2 r v).1 (blowupChart2 r v).2 ∧
      (tauChart2 r v = (r, v) ↔ v = 0) ∧
      smoothQuot2 (tauChart2 r v).1 (tauChart2 r v).2 = smoothQuot2 r v) := by
  refine ⟨fun u s => ?_, fun r v => ?_⟩
  · dsimp [blowupChart1, tauChart1, tauPlane, smoothQuot1]
    refine ⟨?_, ?_, ?_⟩
    · rw [Int.neg_mul]
    · constructor
      · intro h
        have hu : -u = u := congrArg Prod.fst h
        omega
      · intro hu
        rw [hu]
        rfl
    · rw [Int.neg_mul_neg]
  · dsimp [blowupChart2, tauChart2, tauPlane, smoothQuot2]
    refine ⟨?_, ?_, ?_⟩
    · rw [Int.mul_neg]
    · constructor
      · intro h
        have hv : -v = v := congrArg Prod.snd h
        omega
      · intro hv
        rw [hv]
        rfl
    · rw [Int.neg_mul_neg]

/-! ### Part 3: Minimality of `X` on the Kodaira `I_0^*` fiber -/

private theorem pairX_self_sos (D : FiberDivX) :
    (-2) * pairX D D =
      (D.a - 2 * D.b 0) * (D.a - 2 * D.b 0) +
      (D.a - 2 * D.b 1) * (D.a - 2 * D.b 1) +
      (D.a - 2 * D.b 2) * (D.a - 2 * D.b 2) +
      (D.a - 2 * D.b 3) * (D.a - 2 * D.b 3) := by
  rw [sq_sub_two_mul, sq_sub_two_mul, sq_sub_two_mul, sq_sub_two_mul]
  unfold pairX
  simp only [Int.mul_add, Int.mul_sub, Int.neg_mul, Int.mul_neg, Int.mul_assoc]
  omega

private theorem minimality_of_X :
    (∀ D : FiberDivX,
      (∃ q : Int, pairX D D = 2 * q) ∧
      pairX D D ≤ 0 ∧
      pairX D D ≠ -1 ∧
      (pairX D D = 0 ↔ D.a = 2 * D.b 0 ∧ D.b 1 = D.b 0 ∧ D.b 2 = D.b 0 ∧ D.b 3 = D.b 0) ∧
      pairX fiberX D = 0) ∧
    (∀ i : Fin 4, pairX (outerX i) (outerX i) = -2) := by
  refine ⟨fun D => ?_, fun i => ?_⟩
  · have heven : ∃ q : Int, pairX D D = 2 * q := by
      refine ⟨- (D.a * D.a) + D.a * (D.b 0 + D.b 1 + D.b 2 + D.b 3) -
        (D.b 0 * D.b 0 + D.b 1 * D.b 1 + D.b 2 * D.b 2 + D.b 3 * D.b 3), ?_⟩
      unfold pairX
      simp only [Int.mul_add, Int.mul_sub, Int.neg_mul, Int.mul_neg, Int.mul_assoc]
      omega
    have hsos := pairX_self_sos D
    have h0 := sq_nonneg (D.a - 2 * D.b 0)
    have h1 := sq_nonneg (D.a - 2 * D.b 1)
    have h2 := sq_nonneg (D.a - 2 * D.b 2)
    have h3 := sq_nonneg (D.a - 2 * D.b 3)
    have hle : pairX D D ≤ 0 := by omega
    have hne : pairX D D ≠ -1 := by
      rcases heven with ⟨q, hq⟩
      omega
    have hzar : pairX D D = 0 ↔
        D.a = 2 * D.b 0 ∧ D.b 1 = D.b 0 ∧ D.b 2 = D.b 0 ∧ D.b 3 = D.b 0 := by
      constructor
      · intro hzero
        have hq0 : (D.a - 2 * D.b 0) * (D.a - 2 * D.b 0) = 0 := by omega
        have hq1 : (D.a - 2 * D.b 1) * (D.a - 2 * D.b 1) = 0 := by omega
        have hq2 : (D.a - 2 * D.b 2) * (D.a - 2 * D.b 2) = 0 := by omega
        have hq3 : (D.a - 2 * D.b 3) * (D.a - 2 * D.b 3) = 0 := by omega
        have e0 := (sq_eq_zero_iff _).mp hq0
        have e1 := (sq_eq_zero_iff _).mp hq1
        have e2 := (sq_eq_zero_iff _).mp hq2
        have e3 := (sq_eq_zero_iff _).mp hq3
        omega
      · rintro ⟨ha, hb1, hb2, hb3⟩
        have e0 : D.a - 2 * D.b 0 = 0 := by omega
        have e1 : D.a - 2 * D.b 1 = 0 := by omega
        have e2 : D.a - 2 * D.b 2 = 0 := by omega
        have e3 : D.a - 2 * D.b 3 = 0 := by omega
        rw [e0, e1, e2, e3] at hsos
        omega
    have hfib : pairX fiberX D = 0 := by
      unfold pairX fiberX
      dsimp only
      simp only [Int.mul_add, Int.one_mul, Int.neg_mul]
      omega
    exact ⟨heven, hle, hne, hzar, hfib⟩
  · match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl

/-! ### Part 4: Degree-`2` projection formula and `(-1)`-curves on `Y` -/

private theorem normalization_non_minimal :
    (∀ D1 D2 : FiberDivX, pairY (pullDiv D1) (pullDiv D2) = 2 * pairX D1 D2) ∧
    (∀ D : FiberDivY, pairY fiberY D = 0) ∧
    (∀ i : Fin 4, pairY (excY i) (excY i) = -1) ∧
    (∀ i j : Fin 4, i ≠ j → pairY (excY i) (excY j) = 0) := by
  refine ⟨fun D1 D2 => ?_, fun D => ?_, fun i => ?_, fun i j hij => ?_⟩
  · unfold pairY pairX pullDiv
    dsimp only
    have m0 : 2 * D1.b 0 * (2 * D2.b 0) = 4 * (D1.b 0 * D2.b 0) := by
      rw [Int.mul_assoc, ← Int.mul_assoc (D1.b 0) 2 (D2.b 0), Int.mul_comm (D1.b 0) 2,
        Int.mul_assoc 2 (D1.b 0) (D2.b 0), ← Int.mul_assoc 2 2]; rfl
    have m1 : 2 * D1.b 1 * (2 * D2.b 1) = 4 * (D1.b 1 * D2.b 1) := by
      rw [Int.mul_assoc, ← Int.mul_assoc (D1.b 1) 2 (D2.b 1), Int.mul_comm (D1.b 1) 2,
        Int.mul_assoc 2 (D1.b 1) (D2.b 1), ← Int.mul_assoc 2 2]; rfl
    have m2 : 2 * D1.b 2 * (2 * D2.b 2) = 4 * (D1.b 2 * D2.b 2) := by
      rw [Int.mul_assoc, ← Int.mul_assoc (D1.b 2) 2 (D2.b 2), Int.mul_comm (D1.b 2) 2,
        Int.mul_assoc 2 (D1.b 2) (D2.b 2), ← Int.mul_assoc 2 2]; rfl
    have m3 : 2 * D1.b 3 * (2 * D2.b 3) = 4 * (D1.b 3 * D2.b 3) := by
      rw [Int.mul_assoc, ← Int.mul_assoc (D1.b 3) 2 (D2.b 3), Int.mul_comm (D1.b 3) 2,
        Int.mul_assoc 2 (D1.b 3) (D2.b 3), ← Int.mul_assoc 2 2]; rfl
    have c0 : D1.a * (2 * D2.b 0) = 2 * (D1.a * D2.b 0) := by
      rw [← Int.mul_assoc, Int.mul_comm D1.a 2, Int.mul_assoc]
    have c1 : D1.a * (2 * D2.b 1) = 2 * (D1.a * D2.b 1) := by
      rw [← Int.mul_assoc, Int.mul_comm D1.a 2, Int.mul_assoc]
    have c2 : D1.a * (2 * D2.b 2) = 2 * (D1.a * D2.b 2) := by
      rw [← Int.mul_assoc, Int.mul_comm D1.a 2, Int.mul_assoc]
    have c3 : D1.a * (2 * D2.b 3) = 2 * (D1.a * D2.b 3) := by
      rw [← Int.mul_assoc, Int.mul_comm D1.a 2, Int.mul_assoc]
    have d0 : D2.a * (2 * D1.b 0) = 2 * (D2.a * D1.b 0) := by
      rw [← Int.mul_assoc, Int.mul_comm D2.a 2, Int.mul_assoc]
    have d1 : D2.a * (2 * D1.b 1) = 2 * (D2.a * D1.b 1) := by
      rw [← Int.mul_assoc, Int.mul_comm D2.a 2, Int.mul_assoc]
    have d2 : D2.a * (2 * D1.b 2) = 2 * (D2.a * D1.b 2) := by
      rw [← Int.mul_assoc, Int.mul_comm D2.a 2, Int.mul_assoc]
    have d3 : D2.a * (2 * D1.b 3) = 2 * (D2.a * D1.b 3) := by
      rw [← Int.mul_assoc, Int.mul_comm D2.a 2, Int.mul_assoc]
    rw [m0, m1, m2, m3]
    simp only [Int.mul_add, Int.mul_sub, Int.neg_mul]
    rw [c0, c1, c2, c3, d0, d1, d2, d3]
    simp only [Int.mul_assoc]
    omega
  · unfold pairY fiberY
    dsimp only
    simp only [Int.mul_add, Int.one_mul, Int.neg_mul]
    omega
  · match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
  · match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact False.elim (hij rfl)
    | ⟨1, _⟩, ⟨1, _⟩ => exact False.elim (hij rfl)
    | ⟨2, _⟩, ⟨2, _⟩ => exact False.elim (hij rfl)
    | ⟨3, _⟩, ⟨3, _⟩ => exact False.elim (hij rfl)
    | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨3, _⟩
    | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ => rfl

end OMA.P_mo_251138

open OMA.S_mo_251138 OMA.P_mo_251138 in
theorem OMA.solution : type_of% @OMA.S_mo_251138.main :=
  ⟨local_involution_a1,
   blowup_smooth_quotient,
   minimality_of_X,
   normalization_non_minimal⟩
