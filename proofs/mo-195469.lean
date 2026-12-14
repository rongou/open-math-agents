import OMAStatements.S_mo_195469

/-!
# MathOverflow 195469: Complex lines arrangements from a given wiring diagram (Proof)

Source: https://mathoverflow.net/questions/195469
Title: Complex lines arrangements from a given wiring diagram
-/

namespace OMA.P_mo_195469

open OMA.S_mo_195469

/-! ### Part 1: Determinant characterization and unique intersection of affine lines -/

private def det3 {K : Type} [Field K] (L1 L2 L3 : AffineLine K) : K :=
  L1.a * (L2.b * L3.c - L2.c * L3.b) -
  L1.b * (L2.a * L3.c - L2.c * L3.a) +
  L1.c * (L2.a * L3.b - L2.b * L3.a)

private def intersectPt {K : Type} [Field K] (L1 L2 : AffineLine K) : K × K :=
  let d := L1.a * L2.b - L1.b * L2.a
  ((L1.b * L2.c - L2.b * L1.c) / d, (L1.c * L2.a - L2.c * L1.a) / d)

private theorem intersectPt_on_left {K : Type} [Field K] {L1 L2 : AffineLine K}
    (h : IntersectsUniquely L1 L2) : OnLine L1 (intersectPt L1 L2) := by
  dsimp [OnLine, intersectPt, IntersectsUniquely] at h ⊢
  set d := L1.a * L2.b - L1.b * L2.a
  have hmul : d * (L1.a * ((L1.b * L2.c - L2.b * L1.c) / d) +
      L1.b * ((L1.c * L2.a - L2.c * L1.a) / d) + L1.c) = 0 := by
    have h1 : d * ((L1.b * L2.c - L2.b * L1.c) / d) = L1.b * L2.c - L2.b * L1.c :=
      mul_div_cancel₀ _ h
    have h2 : d * ((L1.c * L2.a - L2.c * L1.a) / d) = L1.c * L2.a - L2.c * L1.a :=
      mul_div_cancel₀ _ h
    calc d * (L1.a * ((L1.b * L2.c - L2.b * L1.c) / d) +
            L1.b * ((L1.c * L2.a - L2.c * L1.a) / d) + L1.c)
        = L1.a * (d * ((L1.b * L2.c - L2.b * L1.c) / d)) +
          L1.b * (d * ((L1.c * L2.a - L2.c * L1.a) / d)) + d * L1.c := by ring
      _ = L1.a * (L1.b * L2.c - L2.b * L1.c) +
          L1.b * (L1.c * L2.a - L2.c * L1.a) + (L1.a * L2.b - L1.b * L2.a) * L1.c := by
            rw [h1, h2]
      _ = 0 := by ring
  exact (mul_eq_zero.mp hmul).resolve_left h

private theorem intersectPt_on_right {K : Type} [Field K] {L1 L2 : AffineLine K}
    (h : IntersectsUniquely L1 L2) : OnLine L2 (intersectPt L1 L2) := by
  dsimp [OnLine, intersectPt, IntersectsUniquely] at h ⊢
  set d := L1.a * L2.b - L1.b * L2.a
  have hmul : d * (L2.a * ((L1.b * L2.c - L2.b * L1.c) / d) +
      L2.b * ((L1.c * L2.a - L2.c * L1.a) / d) + L2.c) = 0 := by
    have h1 : d * ((L1.b * L2.c - L2.b * L1.c) / d) = L1.b * L2.c - L2.b * L1.c :=
      mul_div_cancel₀ _ h
    have h2 : d * ((L1.c * L2.a - L2.c * L1.a) / d) = L1.c * L2.a - L2.c * L1.a :=
      mul_div_cancel₀ _ h
    calc d * (L2.a * ((L1.b * L2.c - L2.b * L1.c) / d) +
            L2.b * ((L1.c * L2.a - L2.c * L1.a) / d) + L2.c)
        = L2.a * (d * ((L1.b * L2.c - L2.b * L1.c) / d)) +
          L2.b * (d * ((L1.c * L2.a - L2.c * L1.a) / d)) + d * L2.c := by ring
      _ = L2.a * (L1.b * L2.c - L2.b * L1.c) +
          L2.b * (L1.c * L2.a - L2.c * L1.a) + (L1.a * L2.b - L1.b * L2.a) * L2.c := by
            rw [h1, h2]
      _ = 0 := by ring
  exact (mul_eq_zero.mp hmul).resolve_left h

private theorem intersectPt_unique {K : Type} [Field K] {L1 L2 : AffineLine K}
    (h : IntersectsUniquely L1 L2) {p : K × K} (h1 : OnLine L1 p) (h2 : OnLine L2 p) :
    p = intersectPt L1 L2 := by
  have hp1 := intersectPt_on_left h
  have hp2 := intersectPt_on_right h
  dsimp [OnLine, IntersectsUniquely] at h h1 h2 hp1 hp2
  have hx : (L1.a * L2.b - L1.b * L2.a) * (p.1 - (intersectPt L1 L2).1) = 0 := by
    have key :
        (L1.a * L2.b - L1.b * L2.a) * (p.1 - (intersectPt L1 L2).1) =
        L2.b * ((L1.a * p.1 + L1.b * p.2 + L1.c) -
                (L1.a * (intersectPt L1 L2).1 + L1.b * (intersectPt L1 L2).2 + L1.c)) -
        L1.b * ((L2.a * p.1 + L2.b * p.2 + L2.c) -
                (L2.a * (intersectPt L1 L2).1 + L2.b * (intersectPt L1 L2).2 + L2.c)) := by ring
    rw [key, h1, hp1, h2, hp2]
    ring
  have hy : (L1.a * L2.b - L1.b * L2.a) * (p.2 - (intersectPt L1 L2).2) = 0 := by
    have key :
        (L1.a * L2.b - L1.b * L2.a) * (p.2 - (intersectPt L1 L2).2) =
        L1.a * ((L2.a * p.1 + L2.b * p.2 + L2.c) -
                (L2.a * (intersectPt L1 L2).1 + L2.b * (intersectPt L1 L2).2 + L2.c)) -
        L2.a * ((L1.a * p.1 + L1.b * p.2 + L1.c) -
                (L1.a * (intersectPt L1 L2).1 + L1.b * (intersectPt L1 L2).2 + L1.c)) := by ring
    rw [key, h1, hp1, h2, hp2]
    ring
  have hx0 : p.1 - (intersectPt L1 L2).1 = 0 := (mul_eq_zero.mp hx).resolve_left h
  have hy0 : p.2 - (intersectPt L1 L2).2 = 0 := (mul_eq_zero.mp hy).resolve_left h
  exact Prod.ext (sub_eq_zero.mp hx0) (sub_eq_zero.mp hy0)

private theorem concurrent_iff_det3_zero {K : Type} [Field K] {L1 L2 L3 : AffineLine K}
    (h : IntersectsUniquely L1 L2) :
    Concurrent L1 L2 L3 ↔ det3 L1 L2 L3 = 0 := by
  have heval :
      L3.a * (intersectPt L1 L2).1 + L3.b * (intersectPt L1 L2).2 + L3.c =
        det3 L1 L2 L3 / (L1.a * L2.b - L1.b * L2.a) := by
    dsimp [intersectPt, det3, IntersectsUniquely] at h ⊢
    set d := L1.a * L2.b - L1.b * L2.a
    have hmul : d * ((L3.a * ((L1.b * L2.c - L2.b * L1.c) / d) +
        L3.b * ((L1.c * L2.a - L2.c * L1.a) / d) + L3.c) -
        (L1.a * (L2.b * L3.c - L2.c * L3.b) - L1.b * (L2.a * L3.c - L2.c * L3.a) +
          L1.c * (L2.a * L3.b - L2.b * L3.a)) / d) = 0 := by
      have h1 := mul_div_cancel₀ (L1.b * L2.c - L2.b * L1.c) h
      have h2 := mul_div_cancel₀ (L1.c * L2.a - L2.c * L1.a) h
      have h3 := mul_div_cancel₀ (L1.a * (L2.b * L3.c - L2.c * L3.b) -
        L1.b * (L2.a * L3.c - L2.c * L3.a) + L1.c * (L2.a * L3.b - L2.b * L3.a)) h
      calc d * ((L3.a * ((L1.b * L2.c - L2.b * L1.c) / d) +
              L3.b * ((L1.c * L2.a - L2.c * L1.a) / d) + L3.c) -
              (L1.a * (L2.b * L3.c - L2.c * L3.b) - L1.b * (L2.a * L3.c - L2.c * L3.a) +
                L1.c * (L2.a * L3.b - L2.b * L3.a)) / d)
          = L3.a * (d * ((L1.b * L2.c - L2.b * L1.c) / d)) +
            L3.b * (d * ((L1.c * L2.a - L2.c * L1.a) / d)) + d * L3.c -
            d * ((L1.a * (L2.b * L3.c - L2.c * L3.b) - L1.b * (L2.a * L3.c - L2.c * L3.a) +
              L1.c * (L2.a * L3.b - L2.b * L3.a)) / d) := by ring
        _ = L3.a * (L1.b * L2.c - L2.b * L1.c) +
            L3.b * (L1.c * L2.a - L2.c * L1.a) + (L1.a * L2.b - L1.b * L2.a) * L3.c -
            (L1.a * (L2.b * L3.c - L2.c * L3.b) - L1.b * (L2.a * L3.c - L2.c * L3.a) +
              L1.c * (L2.a * L3.b - L2.b * L3.a)) := by rw [h1, h2, h3]
        _ = 0 := by ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h)
  constructor
  · rintro ⟨p, h1, h2, h3⟩
    have hp := intersectPt_unique h h1 h2
    rw [hp] at h3
    dsimp [OnLine] at h3
    rw [heval] at h3
    exact (div_eq_zero_iff.mp h3).resolve_right h
  · intro hdet
    refine ⟨intersectPt L1 L2, intersectPt_on_left h, intersectPt_on_right h, ?_⟩
    dsimp [OnLine]
    rw [heval, hdet, zero_div]

/-! ### Part 2: Positive witness (Desargues wiring diagram realized in Q^2) -/

private theorem desarguesWiring_valid : IsValidWiringDiagram desarguesWiring :=
  ⟨by decide, by decide⟩

private def lineInt : Fin 10 -> Int × Int × Int
  | ⟨0, _⟩ => (2, -1, 0)
  | ⟨1, _⟩ => (5, -3, -10)
  | ⟨2, _⟩ => (1, -1, 0)
  | ⟨3, _⟩ => (3, -4, 5)
  | ⟨4, _⟩ => (0, 1, 0)
  | ⟨5, _⟩ => (2, 1, -4)
  | ⟨6, _⟩ => (6, 1, -56)
  | ⟨7, _⟩ => (7, 1, -63)
  | ⟨8, _⟩ => (606, 83, -5524)
  | ⟨9, _⟩ => (8, 1, -72)

private def cross2Int (u v : Int × Int × Int) : Int :=
  u.1 * v.2.1 - u.2.1 * v.1

private def det3Int (u v w : Int × Int × Int) : Int :=
  u.1 * (v.2.1 * w.2.2 - v.2.2 * w.2.1) -
  u.2.1 * (v.1 * w.2.2 - v.2.2 * w.1) +
  u.2.2 * (v.1 * w.2.1 - v.2.1 * w.1)

private theorem desarguesLinesQ_coe (i : Fin 10) :
    (desarguesLinesQ i).a = ((lineInt i).1 : Rat) ∧
    (desarguesLinesQ i).b = ((lineInt i).2.1 : Rat) ∧
    (desarguesLinesQ i).c = ((lineInt i).2.2 : Rat) := by
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩
  | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ =>
    exact ⟨rfl, rfl, rfl⟩

private theorem desarguesLinesQ_realizes :
    RealizesWiring desarguesWiring desarguesLinesQ := by
  have huniqInt : ∀ i j : Fin 10, i ≠ j -> cross2Int (lineInt i) (lineInt j) ≠ 0 := by
    decide
  have hdetInt : ∀ i j k : Fin 10, i ≠ j -> i ≠ k -> j ≠ k ->
      (det3Int (lineInt i) (lineInt j) (lineInt k) = 0 ↔
        (wiringBlocks desarguesWiring).any
          (fun blk => blk.contains i && blk.contains j && blk.contains k) = true) := by
    decide
  have huniq : ∀ i j : Fin 10, i ≠ j ->
      IntersectsUniquely (desarguesLinesQ i) (desarguesLinesQ j) := by
    intro i j hij
    dsimp [IntersectsUniquely]
    have hi := desarguesLinesQ_coe i
    have hj := desarguesLinesQ_coe j
    rw [hi.1, hi.2.1, hj.1, hj.2.1]
    intro h0
    have hcast : ((cross2Int (lineInt i) (lineInt j) : Int) : Rat) = (0 : Rat) := by
      dsimp [cross2Int]
      push_cast
      exact h0
    exact huniqInt i j hij (Rat.intCast_inj.mp hcast)
  refine ⟨huniq, ?_⟩
  intro i j k hij hik hjk
  rw [concurrent_iff_det3_zero (huniq i j hij)]
  have hi := desarguesLinesQ_coe i
  have hj := desarguesLinesQ_coe j
  have hk := desarguesLinesQ_coe k
  have hdet_eq : det3 (desarguesLinesQ i) (desarguesLinesQ j) (desarguesLinesQ k) =
      ((det3Int (lineInt i) (lineInt j) (lineInt k) : Int) : Rat) := by
    dsimp [det3, det3Int]
    rw [hi.1, hi.2.1, hi.2.2, hj.1, hj.2.1, hj.2.2, hk.1, hk.2.1, hk.2.2]
    push_cast
    rfl
  rw [hdet_eq]
  have hiff : (((det3Int (lineInt i) (lineInt j) (lineInt k) : Int) : Rat) = 0) ↔
      det3Int (lineInt i) (lineInt j) (lineInt k) = 0 := by
    constructor
    · intro h0; exact Rat.intCast_inj.mp (by simpa using h0)
    · intro h0; rw [h0]; rfl
  rw [hiff]
  exact hdetInt i j k hij hik hjk

/-! ### Part 3: Projective-vector Desargues theorem over any field K -/

private def evalHom {K : Type} [Field K] (L : AffineLine K) (v : K × K × K) : K :=
  L.a * v.1 + L.b * v.2.1 + L.c * v.2.2

private theorem collinear_affine_comb {K : Type} [Field K] {L : AffineLine K}
    {O P1 P2 : K × K}
    (hO : OnLine L O) (hP1 : OnLine L P1) (hP2 : OnLine L P2)
    (h12 : P1 ≠ P2) (h1O : P1 ≠ O) (h2O : P2 ≠ O) :
    ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧
      a * P1.1 - b * P2.1 = O.1 ∧
      a * P1.2 - b * P2.2 = O.2 ∧
      a - b = 1 := by
  dsimp [OnLine] at hO hP1 hP2
  by_cases hx : P2.1 - P1.1 ≠ 0
  · let t : K := (O.1 - P1.1) / (P2.1 - P1.1)
    let a : K := 1 - t
    let b : K := -t
    have hab : a - b = 1 := by dsimp [a, b]; ring
    have hx_eq : a * P1.1 - b * P2.1 = O.1 := by
      dsimp [a, b, t]
      have hmul : (P2.1 - P1.1) * ((1 - (O.1 - P1.1) / (P2.1 - P1.1)) * P1.1 -
          -((O.1 - P1.1) / (P2.1 - P1.1)) * P2.1 - O.1) = 0 := by
        have h1 := mul_div_cancel₀ (O.1 - P1.1) hx
        calc (P2.1 - P1.1) * ((1 - (O.1 - P1.1) / (P2.1 - P1.1)) * P1.1 -
              -((O.1 - P1.1) / (P2.1 - P1.1)) * P2.1 - O.1)
            = (P2.1 - P1.1) * (P1.1 - O.1) +
              (P2.1 - P1.1) * ((P2.1 - P1.1) * ((O.1 - P1.1) / (P2.1 - P1.1))) := by ring
          _ = (P2.1 - P1.1) * (P1.1 - O.1) + (P2.1 - P1.1) * (O.1 - P1.1) := by rw [h1]
          _ = 0 := by ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hx)
    have hb_ne : L.b ≠ 0 := by
      intro hb0
      have ha_ne : L.a ≠ 0 := Or.elim L.nondeg id (fun hb => False.elim (hb hb0))
      rw [hb0] at hP1 hP2
      have hdiff : L.a * (P2.1 - P1.1) = 0 := by
        calc L.a * (P2.1 - P1.1)
            = (L.a * P2.1 + 0 * P2.2 + L.c) - (L.a * P1.1 + 0 * P1.2 + L.c) := by ring
          _ = 0 - 0 := by rw [hP2, hP1]
          _ = 0 := by ring
      exact hx ((mul_eq_zero.mp hdiff).resolve_left ha_ne)
    have hy_eq : a * P1.2 - b * P2.2 = O.2 := by
      have hmul : L.b * (a * P1.2 - b * P2.2 - O.2) = 0 := by
        have key :
            L.b * (a * P1.2 - b * P2.2 - O.2) =
              a * (L.a * P1.1 + L.b * P1.2 + L.c) -
              b * (L.a * P2.1 + L.b * P2.2 + L.c) -
              (L.a * O.1 + L.b * O.2 + L.c) -
              L.a * (a * P1.1 - b * P2.1 - O.1) -
              L.c * (a - b - 1) := by ring
        rw [key, hP1, hP2, hO, hx_eq, hab]
        ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hb_ne)
    have ha_ne : a ≠ 0 := by
      intro ha0
      have hb_eq : b = -1 := by
        have h1 : 0 - b = 1 := by rwa [ha0] at hab
        calc b = -(0 - b) := by ring
          _ = -1 := by rw [h1]
      have hx2 : P2.1 = O.1 := by
        calc P2.1 = 0 * P1.1 - (-1) * P2.1 := by ring
          _ = a * P1.1 - b * P2.1 := by rw [ha0, hb_eq]
          _ = O.1 := hx_eq
      have hy2 : P2.2 = O.2 := by
        calc P2.2 = 0 * P1.2 - (-1) * P2.2 := by ring
          _ = a * P1.2 - b * P2.2 := by rw [ha0, hb_eq]
          _ = O.2 := hy_eq
      exact h2O (Prod.ext hx2 hy2)
    have hb_ne0 : b ≠ 0 := by
      intro hb0
      have ha_eq : a = 1 := by
        calc a = a - 0 := by ring
          _ = a - b := by rw [hb0]
          _ = 1 := hab
      have hx1 : P1.1 = O.1 := by
        calc P1.1 = 1 * P1.1 - 0 * P2.1 := by ring
          _ = a * P1.1 - b * P2.1 := by rw [ha_eq, hb0]
          _ = O.1 := hx_eq
      have hy1 : P1.2 = O.2 := by
        calc P1.2 = 1 * P1.2 - 0 * P2.2 := by ring
          _ = a * P1.2 - b * P2.2 := by rw [ha_eq, hb0]
          _ = O.2 := hy_eq
      exact h1O (Prod.ext hx1 hy1)
    exact ⟨a, b, ha_ne, hb_ne0, hx_eq, hy_eq, hab⟩
  · have hx0 : P2.1 - P1.1 = 0 := not_ne_iff.mp hx
    have hy : P2.2 - P1.2 ≠ 0 := by
      intro hy0
      exact h12 (Prod.ext (sub_eq_zero.mp hx0).symm (sub_eq_zero.mp hy0).symm)
    let t : K := (O.2 - P1.2) / (P2.2 - P1.2)
    let a : K := 1 - t
    let b : K := -t
    have hab : a - b = 1 := by dsimp [a, b]; ring
    have hy_eq : a * P1.2 - b * P2.2 = O.2 := by
      dsimp [a, b, t]
      have hmul : (P2.2 - P1.2) * ((1 - (O.2 - P1.2) / (P2.2 - P1.2)) * P1.2 -
          -((O.2 - P1.2) / (P2.2 - P1.2)) * P2.2 - O.2) = 0 := by
        have h1 := mul_div_cancel₀ (O.2 - P1.2) hy
        calc (P2.2 - P1.2) * ((1 - (O.2 - P1.2) / (P2.2 - P1.2)) * P1.2 -
              -((O.2 - P1.2) / (P2.2 - P1.2)) * P2.2 - O.2)
            = (P2.2 - P1.2) * (P1.2 - O.2) +
              (P2.2 - P1.2) * ((P2.2 - P1.2) * ((O.2 - P1.2) / (P2.2 - P1.2))) := by ring
          _ = (P2.2 - P1.2) * (P1.2 - O.2) + (P2.2 - P1.2) * (O.2 - P1.2) := by rw [h1]
          _ = 0 := by ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hy)
    have ha_ne_L : L.a ≠ 0 := by
      intro ha0
      have hb_ne : L.b ≠ 0 := Or.elim L.nondeg (fun ha => False.elim (ha ha0)) id
      rw [ha0] at hP1 hP2
      have hdiff : L.b * (P2.2 - P1.2) = 0 := by
        calc L.b * (P2.2 - P1.2)
            = (0 * P2.1 + L.b * P2.2 + L.c) - (0 * P1.1 + L.b * P1.2 + L.c) := by ring
          _ = 0 - 0 := by rw [hP2, hP1]
          _ = 0 := by ring
      exact hy ((mul_eq_zero.mp hdiff).resolve_left hb_ne)
    have hx_eq : a * P1.1 - b * P2.1 = O.1 := by
      have hmul : L.a * (a * P1.1 - b * P2.1 - O.1) = 0 := by
        have key :
            L.a * (a * P1.1 - b * P2.1 - O.1) =
              a * (L.a * P1.1 + L.b * P1.2 + L.c) -
              b * (L.a * P2.1 + L.b * P2.2 + L.c) -
              (L.a * O.1 + L.b * O.2 + L.c) -
              L.b * (a * P1.2 - b * P2.2 - O.2) -
              L.c * (a - b - 1) := by ring
        rw [key, hP1, hP2, hO, hy_eq, hab]
        ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha_ne_L)
    have ha_ne : a ≠ 0 := by
      intro ha0
      have hb_eq : b = -1 := by
        have h1 : 0 - b = 1 := by rwa [ha0] at hab
        calc b = -(0 - b) := by ring
          _ = -1 := by rw [h1]
      have hx2 : P2.1 = O.1 := by
        calc P2.1 = 0 * P1.1 - (-1) * P2.1 := by ring
          _ = a * P1.1 - b * P2.1 := by rw [ha0, hb_eq]
          _ = O.1 := hx_eq
      have hy2 : P2.2 = O.2 := by
        calc P2.2 = 0 * P1.2 - (-1) * P2.2 := by ring
          _ = a * P1.2 - b * P2.2 := by rw [ha0, hb_eq]
          _ = O.2 := hy_eq
      exact h2O (Prod.ext hx2 hy2)
    have hb_ne0 : b ≠ 0 := by
      intro hb0
      have ha_eq : a = 1 := by
        calc a = a - 0 := by ring
          _ = a - b := by rw [hb0]
          _ = 1 := hab
      have hx1 : P1.1 = O.1 := by
        calc P1.1 = 1 * P1.1 - 0 * P2.1 := by ring
          _ = a * P1.1 - b * P2.1 := by rw [ha_eq, hb0]
          _ = O.1 := hx_eq
      have hy1 : P1.2 = O.2 := by
        calc P1.2 = 1 * P1.2 - 0 * P2.2 := by ring
          _ = a * P1.2 - b * P2.2 := by rw [ha_eq, hb0]
          _ = O.2 := hy_eq
      exact h1O (Prod.ext hx1 hy1)
    exact ⟨a, b, ha_ne, hb_ne0, hx_eq, hy_eq, hab⟩

private theorem hom_ker_proportional {K : Type} [Field K] {L1 L2 : AffineLine K}
    (h : IntersectsUniquely L1 L2) {p : K × K} (hp1 : OnLine L1 p) (hp2 : OnLine L2 p)
    {v : K × K × K} (hv1 : evalHom L1 v = 0) (hv2 : evalHom L2 v = 0) :
    v.1 = v.2.2 * p.1 ∧ v.2.1 = v.2.2 * p.2 := by
  dsimp [IntersectsUniquely, OnLine, evalHom] at h hp1 hp2 hv1 hv2
  have hx : (L1.a * L2.b - L1.b * L2.a) * (v.1 - v.2.2 * p.1) = 0 := by
    have key :
        (L1.a * L2.b - L1.b * L2.a) * (v.1 - v.2.2 * p.1) =
        L2.b * ((L1.a * v.1 + L1.b * v.2.1 + L1.c * v.2.2) -
                v.2.2 * (L1.a * p.1 + L1.b * p.2 + L1.c)) -
        L1.b * ((L2.a * v.1 + L2.b * v.2.1 + L2.c * v.2.2) -
                v.2.2 * (L2.a * p.1 + L2.b * p.2 + L2.c)) := by ring
    rw [key, hv1, hp1, hv2, hp2]
    ring
  have hy : (L1.a * L2.b - L1.b * L2.a) * (v.2.1 - v.2.2 * p.2) = 0 := by
    have key :
        (L1.a * L2.b - L1.b * L2.a) * (v.2.1 - v.2.2 * p.2) =
        L1.a * ((L2.a * v.1 + L2.b * v.2.1 + L2.c * v.2.2) -
                v.2.2 * (L2.a * p.1 + L2.b * p.2 + L2.c)) -
        L2.a * ((L1.a * v.1 + L1.b * v.2.1 + L1.c * v.2.2) -
                v.2.2 * (L1.a * p.1 + L1.b * p.2 + L1.c)) := by ring
    rw [key, hv1, hp1, hv2, hp2]
    ring
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left h),
         sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left h)⟩

private theorem nonDesarguesWiring_valid : IsValidWiringDiagram nonDesarguesWiring :=
  ⟨by decide, by decide⟩

private theorem nonDesargues_impossible (K : Type) [Field K] :
    ¬ ∃ A : Fin 10 -> AffineLine K, RealizesWiring nonDesarguesWiring A := by
  rintro ⟨A, huniq, hconc⟩
  -- Wire labels: 0=LR, 1=C1, 2=LQ, 3=A1, 4=LP, 5=B1, 6=A2, 7=B2, 8=M, 9=C2.
  have conc_of : ∀ (i j k : Fin 10), i ≠ j -> i ≠ k -> j ≠ k ->
      (wiringBlocks nonDesarguesWiring).any (fun blk => blk.contains i && blk.contains j && blk.contains k) = true ->
      Concurrent (A i) (A j) (A k) :=
    fun i j k hij hik hjk h => (hconc i j k hij hik hjk).mpr h
  have not_conc_of : ∀ (i j k : Fin 10), i ≠ j -> i ≠ k -> j ≠ k ->
      (wiringBlocks nonDesarguesWiring).any (fun blk => blk.contains i && blk.contains j && blk.contains k) = false ->
      ¬ Concurrent (A i) (A j) (A k) := by
    intro i j k hij hik hjk hf hc
    have ht : AreConcurrentInWiring nonDesarguesWiring i j k := (hconc i j k hij hik hjk).mp hc
    dsimp [AreConcurrentInWiring] at ht
    rw [hf] at ht
    cases ht
  -- Extract the 9 triple intersection points from the 9 preserved triple crossings
  rcases conc_of 4 2 0 (by decide) (by decide) (by decide) (by decide) with ⟨O, hO_LP, hO_LQ, hO_LR⟩
  rcases conc_of 5 1 4 (by decide) (by decide) (by decide) (by decide) with ⟨P1, hP1_B1, hP1_C1, hP1_LP⟩
  rcases conc_of 1 3 2 (by decide) (by decide) (by decide) (by decide) with ⟨Q1, hQ1_C1, hQ1_A1, hQ1_LQ⟩
  rcases conc_of 3 5 0 (by decide) (by decide) (by decide) (by decide) with ⟨R1, hR1_A1, hR1_B1, hR1_LR⟩
  rcases conc_of 7 9 4 (by decide) (by decide) (by decide) (by decide) with ⟨P2, hP2_B2, hP2_C2, hP2_LP⟩
  rcases conc_of 9 6 2 (by decide) (by decide) (by decide) (by decide) with ⟨Q2, hQ2_C2, hQ2_A2, hQ2_LQ⟩
  rcases conc_of 6 7 0 (by decide) (by decide) (by decide) (by decide) with ⟨R2, hR2_A2, hR2_B2, hR2_LR⟩
  rcases conc_of 3 6 8 (by decide) (by decide) (by decide) (by decide) with ⟨X, hX_A1, hX_A2, hX_M⟩
  rcases conc_of 5 7 8 (by decide) (by decide) (by decide) (by decide) with ⟨Y, hY_B1, hY_B2, hY_M⟩
  -- Distinctness of points on each perspective ray and P1 != Q1
  have hP1P2 : P1 ≠ P2 := fun heq =>
    not_conc_of 5 1 7 (by decide) (by decide) (by decide) (by decide)
      ⟨P1, hP1_B1, hP1_C1, heq ▸ hP2_B2⟩
  have hP1O : P1 ≠ O := fun heq =>
    not_conc_of 5 4 2 (by decide) (by decide) (by decide) (by decide)
      ⟨P1, hP1_B1, hP1_LP, heq ▸ hO_LQ⟩
  have hP2O : P2 ≠ O := fun heq =>
    not_conc_of 7 4 2 (by decide) (by decide) (by decide) (by decide)
      ⟨P2, hP2_B2, hP2_LP, heq ▸ hO_LQ⟩
  have hQ1Q2 : Q1 ≠ Q2 := fun heq =>
    not_conc_of 1 3 6 (by decide) (by decide) (by decide) (by decide)
      ⟨Q1, hQ1_C1, hQ1_A1, heq ▸ hQ2_A2⟩
  have hQ1O : Q1 ≠ O := fun heq =>
    not_conc_of 3 2 4 (by decide) (by decide) (by decide) (by decide)
      ⟨Q1, hQ1_A1, hQ1_LQ, heq ▸ hO_LP⟩
  have hQ2O : Q2 ≠ O := fun heq =>
    not_conc_of 6 2 4 (by decide) (by decide) (by decide) (by decide)
      ⟨Q2, hQ2_A2, hQ2_LQ, heq ▸ hO_LP⟩
  have hR1R2 : R1 ≠ R2 := fun heq =>
    not_conc_of 3 5 6 (by decide) (by decide) (by decide) (by decide)
      ⟨R1, hR1_A1, hR1_B1, heq ▸ hR2_A2⟩
  have hR1O : R1 ≠ O := fun heq =>
    not_conc_of 3 0 4 (by decide) (by decide) (by decide) (by decide)
      ⟨R1, hR1_A1, hR1_LR, heq ▸ hO_LP⟩
  have hR2O : R2 ≠ O := fun heq =>
    not_conc_of 6 0 4 (by decide) (by decide) (by decide) (by decide)
      ⟨R2, hR2_A2, hR2_LR, heq ▸ hO_LP⟩
  have hP1Q1 : P1 ≠ Q1 := fun heq =>
    not_conc_of 3 5 1 (by decide) (by decide) (by decide) (by decide)
      ⟨P1, heq ▸ hQ1_A1, hP1_B1, hP1_C1⟩
  -- Projective-vector scaling on LP, LQ, LR: a * hom(P1) - b * hom(P2) = hom(O)
  rcases collinear_affine_comb hO_LP hP1_LP hP2_LP hP1P2 hP1O hP2O with
    ⟨aP, bP, haP, _, hPx, hPy, hPz⟩
  rcases collinear_affine_comb hO_LQ hQ1_LQ hQ2_LQ hQ1Q2 hQ1O hQ2O with
    ⟨aQ, bQ, _, _, hQx, hQy, hQz⟩
  rcases collinear_affine_comb hO_LR hR1_LR hR2_LR hR1R2 hR1O hR2O with
    ⟨aR, bR, _, _, hRx, hRy, hRz⟩
  -- Three homogeneous vectors vX, vY, vZ summing to 0
  let vX : K × K × K := (aQ * Q1.1 - aR * R1.1, aQ * Q1.2 - aR * R1.2, aQ - aR)
  let vY : K × K × K := (aR * R1.1 - aP * P1.1, aR * R1.2 - aP * P1.2, aR - aP)
  let vZ : K × K × K := (aP * P1.1 - aQ * Q1.1, aP * P1.2 - aQ * Q1.2, aP - aQ)
  -- vX lies in ker(A1) cap ker(A2), so vX = (aQ - aR) * hom(X)
  have hvX_A1 : evalHom (A 3) vX = 0 := by
    dsimp [evalHom, vX]
    dsimp [OnLine] at hQ1_A1 hR1_A1
    have key : (A 3).a * (aQ * Q1.1 - aR * R1.1) + (A 3).b * (aQ * Q1.2 - aR * R1.2) + (A 3).c * (aQ - aR) =
        aQ * ((A 3).a * Q1.1 + (A 3).b * Q1.2 + (A 3).c) - aR * ((A 3).a * R1.1 + (A 3).b * R1.2 + (A 3).c) := by ring
    rw [key, hQ1_A1, hR1_A1]; ring
  have hvX_A2 : evalHom (A 6) vX = 0 := by
    have hvX2 : vX = (bQ * Q2.1 - bR * R2.1, bQ * Q2.2 - bR * R2.2, bQ - bR) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · dsimp [vX]
        calc aQ * Q1.1 - aR * R1.1 = (aQ * Q1.1 - bQ * Q2.1) - (aR * R1.1 - bR * R2.1) + (bQ * Q2.1 - bR * R2.1) := by ring
          _ = O.1 - O.1 + (bQ * Q2.1 - bR * R2.1) := by rw [hQx, hRx]
          _ = bQ * Q2.1 - bR * R2.1 := by ring
      · dsimp [vX]
        calc aQ * Q1.2 - aR * R1.2 = (aQ * Q1.2 - bQ * Q2.2) - (aR * R1.2 - bR * R2.2) + (bQ * Q2.2 - bR * R2.2) := by ring
          _ = O.2 - O.2 + (bQ * Q2.2 - bR * R2.2) := by rw [hQy, hRy]
          _ = bQ * Q2.2 - bR * R2.2 := by ring
      · dsimp [vX]
        calc aQ - aR = (aQ - bQ) - (aR - bR) + (bQ - bR) := by ring
          _ = 1 - 1 + (bQ - bR) := by rw [hQz, hRz]
          _ = bQ - bR := by ring
    rw [hvX2]
    dsimp [evalHom]
    dsimp [OnLine] at hQ2_A2 hR2_A2
    have key : (A 6).a * (bQ * Q2.1 - bR * R2.1) + (A 6).b * (bQ * Q2.2 - bR * R2.2) + (A 6).c * (bQ - bR) =
        bQ * ((A 6).a * Q2.1 + (A 6).b * Q2.2 + (A 6).c) - bR * ((A 6).a * R2.1 + (A 6).b * R2.2 + (A 6).c) := by ring
    rw [key, hQ2_A2, hR2_A2]; ring
  have hvX_prop := hom_ker_proportional (huniq 3 6 (by decide)) hX_A1 hX_A2 hvX_A1 hvX_A2
  have hvX_M : evalHom (A 8) vX = 0 := by
    dsimp [evalHom]
    rw [hvX_prop.1, hvX_prop.2]
    dsimp [OnLine] at hX_M
    have key : (A 8).a * (vX.2.2 * X.1) + (A 8).b * (vX.2.2 * X.2) + (A 8).c * vX.2.2 =
        vX.2.2 * ((A 8).a * X.1 + (A 8).b * X.2 + (A 8).c) := by ring
    rw [key, hX_M]; ring
  -- vY lies in ker(B1) cap ker(B2), so vY = (aR - aP) * hom(Y)
  have hvY_B1 : evalHom (A 5) vY = 0 := by
    dsimp [evalHom, vY]
    dsimp [OnLine] at hR1_B1 hP1_B1
    have key : (A 5).a * (aR * R1.1 - aP * P1.1) + (A 5).b * (aR * R1.2 - aP * P1.2) + (A 5).c * (aR - aP) =
        aR * ((A 5).a * R1.1 + (A 5).b * R1.2 + (A 5).c) - aP * ((A 5).a * P1.1 + (A 5).b * P1.2 + (A 5).c) := by ring
    rw [key, hR1_B1, hP1_B1]; ring
  have hvY_B2 : evalHom (A 7) vY = 0 := by
    have hvY2 : vY = (bR * R2.1 - bP * P2.1, bR * R2.2 - bP * P2.2, bR - bP) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · dsimp [vY]
        calc aR * R1.1 - aP * P1.1 = (aR * R1.1 - bR * R2.1) - (aP * P1.1 - bP * P2.1) + (bR * R2.1 - bP * P2.1) := by ring
          _ = O.1 - O.1 + (bR * R2.1 - bP * P2.1) := by rw [hRx, hPx]
          _ = bR * R2.1 - bP * P2.1 := by ring
      · dsimp [vY]
        calc aR * R1.2 - aP * P1.2 = (aR * R1.2 - bR * R2.2) - (aP * P1.2 - bP * P2.2) + (bR * R2.2 - bP * P2.2) := by ring
          _ = O.2 - O.2 + (bR * R2.2 - bP * P2.2) := by rw [hRy, hPy]
          _ = bR * R2.2 - bP * P2.2 := by ring
      · dsimp [vY]
        calc aR - aP = (aR - bR) - (aP - bP) + (bR - bP) := by ring
          _ = 1 - 1 + (bR - bP) := by rw [hRz, hPz]
          _ = bR - bP := by ring
    rw [hvY2]
    dsimp [evalHom]
    dsimp [OnLine] at hR2_B2 hP2_B2
    have key : (A 7).a * (bR * R2.1 - bP * P2.1) + (A 7).b * (bR * R2.2 - bP * P2.2) + (A 7).c * (bR - bP) =
        bR * ((A 7).a * R2.1 + (A 7).b * R2.2 + (A 7).c) - bP * ((A 7).a * P2.1 + (A 7).b * P2.2 + (A 7).c) := by ring
    rw [key, hR2_B2, hP2_B2]; ring
  have hvY_prop := hom_ker_proportional (huniq 5 7 (by decide)) hY_B1 hY_B2 hvY_B1 hvY_B2
  have hvY_M : evalHom (A 8) vY = 0 := by
    dsimp [evalHom]
    rw [hvY_prop.1, hvY_prop.2]
    dsimp [OnLine] at hY_M
    have key : (A 8).a * (vY.2.2 * Y.1) + (A 8).b * (vY.2.2 * Y.2) + (A 8).c * vY.2.2 =
        vY.2.2 * ((A 8).a * Y.1 + (A 8).b * Y.2 + (A 8).c) := by ring
    rw [key, hY_M]; ring
  -- vZ lies in ker(C1) cap ker(C2), and vX + vY + vZ = 0 forces evalHom M vZ = 0
  have hvZ_C1 : evalHom (A 1) vZ = 0 := by
    dsimp [evalHom, vZ]
    dsimp [OnLine] at hP1_C1 hQ1_C1
    have key : (A 1).a * (aP * P1.1 - aQ * Q1.1) + (A 1).b * (aP * P1.2 - aQ * Q1.2) + (A 1).c * (aP - aQ) =
        aP * ((A 1).a * P1.1 + (A 1).b * P1.2 + (A 1).c) - aQ * ((A 1).a * Q1.1 + (A 1).b * Q1.2 + (A 1).c) := by ring
    rw [key, hP1_C1, hQ1_C1]; ring
  have hvZ_C2 : evalHom (A 9) vZ = 0 := by
    have hvZ2 : vZ = (bP * P2.1 - bQ * Q2.1, bP * P2.2 - bQ * Q2.2, bP - bQ) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · dsimp [vZ]
        calc aP * P1.1 - aQ * Q1.1 = (aP * P1.1 - bP * P2.1) - (aQ * Q1.1 - bQ * Q2.1) + (bP * P2.1 - bQ * Q2.1) := by ring
          _ = O.1 - O.1 + (bP * P2.1 - bQ * Q2.1) := by rw [hPx, hQx]
          _ = bP * P2.1 - bQ * Q2.1 := by ring
      · dsimp [vZ]
        calc aP * P1.2 - aQ * Q1.2 = (aP * P1.2 - bP * P2.2) - (aQ * Q1.2 - bQ * Q2.2) + (bP * P2.2 - bQ * Q2.2) := by ring
          _ = O.2 - O.2 + (bP * P2.2 - bQ * Q2.2) := by rw [hPy, hQy]
          _ = bP * P2.2 - bQ * Q2.2 := by ring
      · dsimp [vZ]
        calc aP - aQ = (aP - bP) - (aQ - bQ) + (bP - bQ) := by ring
          _ = 1 - 1 + (bP - bQ) := by rw [hPz, hQz]
          _ = bP - bQ := by ring
    rw [hvZ2]
    dsimp [evalHom]
    dsimp [OnLine] at hP2_C2 hQ2_C2
    have key : (A 9).a * (bP * P2.1 - bQ * Q2.1) + (A 9).b * (bP * P2.2 - bQ * Q2.2) + (A 9).c * (bP - bQ) =
        bP * ((A 9).a * P2.1 + (A 9).b * P2.2 + (A 9).c) - bQ * ((A 9).a * Q2.1 + (A 9).b * Q2.2 + (A 9).c) := by ring
    rw [key, hP2_C2, hQ2_C2]; ring
  let Z : K × K := intersectPt (A 1) (A 9)
  have hZ_C1 : OnLine (A 1) Z := intersectPt_on_left (huniq 1 9 (by decide))
  have hZ_C2 : OnLine (A 9) Z := intersectPt_on_right (huniq 1 9 (by decide))
  have hvZ_prop := hom_ker_proportional (huniq 1 9 (by decide)) hZ_C1 hZ_C2 hvZ_C1 hvZ_C2
  have hvZ_M : evalHom (A 8) vZ = 0 := by
    have hsum : evalHom (A 8) vX + evalHom (A 8) vY + evalHom (A 8) vZ = 0 := by
      dsimp [evalHom, vX, vY, vZ]; ring
    rw [hvX_M, hvY_M] at hsum
    calc evalHom (A 8) vZ = 0 + 0 + evalHom (A 8) vZ := by ring
      _ = 0 := hsum
  have hlam_ne : aP - aQ ≠ 0 := by
    intro h0
    have haQ_eq : aQ = aP := (sub_eq_zero.mp h0).symm
    have hzx : aP * (P1.1 - Q1.1) = 0 := by
      have h1 := hvZ_prop.1
      dsimp [vZ] at h1
      rw [h0, zero_mul, haQ_eq] at h1
      calc aP * (P1.1 - Q1.1) = aP * P1.1 - aP * Q1.1 := by ring
        _ = 0 := h1
    have hzy : aP * (P1.2 - Q1.2) = 0 := by
      have h1 := hvZ_prop.2
      dsimp [vZ] at h1
      rw [h0, zero_mul, haQ_eq] at h1
      calc aP * (P1.2 - Q1.2) = aP * P1.2 - aP * Q1.2 := by ring
        _ = 0 := h1
    have hx_eq : P1.1 = Q1.1 := sub_eq_zero.mp ((mul_eq_zero.mp hzx).resolve_left haP)
    have hy_eq : P1.2 = Q1.2 := sub_eq_zero.mp ((mul_eq_zero.mp hzy).resolve_left haP)
    exact hP1Q1 (Prod.ext hx_eq hy_eq)
  have hZ_M : OnLine (A 8) Z := by
    have hmul : (aP - aQ) * ((A 8).a * Z.1 + (A 8).b * Z.2 + (A 8).c) = 0 := by
      have key : evalHom (A 8) vZ = (aP - aQ) * ((A 8).a * Z.1 + (A 8).b * Z.2 + (A 8).c) := by
        dsimp [evalHom]
        rw [hvZ_prop.1, hvZ_prop.2]
        dsimp [vZ]
        ring
      rw [← key, hvZ_M]
    exact (mul_eq_zero.mp hmul).resolve_left hlam_ne
  exact not_conc_of 1 9 8 (by decide) (by decide) (by decide) (by decide)
    ⟨Z, hZ_C1, hZ_C2, hZ_M⟩

theorem main_proof :
    (IsValidWiringDiagram desarguesWiring ∧
      RealizesWiring desarguesWiring desarguesLinesQ) ∧
    (IsValidWiringDiagram nonDesarguesWiring ∧
      ∀ (K : Type) [Field K],
        ¬ ∃ A : Fin 10 -> AffineLine K, RealizesWiring nonDesarguesWiring A) :=
  ⟨⟨desarguesWiring_valid, desarguesLinesQ_realizes⟩,
   ⟨nonDesarguesWiring_valid, fun K _ => nonDesargues_impossible K⟩⟩

end OMA.P_mo_195469

theorem OMA.solution : type_of% @OMA.S_mo_195469.main :=
  OMA.P_mo_195469.main_proof
