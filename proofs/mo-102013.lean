import OMAStatements.S_mo_102013

/-!
# Proof for MathOverflow 102013: Is the Springer resolution a blow-up?

Constructive algebraic proof of all four parts of `OMA.S_mo_102013.main`
over an arbitrary commutative ring `CommRingData`, with zero extra imports.
-/

open OMA.S_mo_102013

/-! ### 1. Basic ring identities for `CommRingData` -/

private theorem r_add_zero (C : CommRingData) (a : C.R) : C.add a C.zero = a := by
  rw [C.add_comm, C.zero_add]

private theorem r_neg_add_cancel (C : CommRingData) (a : C.R) : C.add (C.neg a) a = C.zero := by
  rw [C.add_comm, C.add_neg_cancel]

private theorem r_add_left_cancel (C : CommRingData) {a b c : C.R}
    (h : C.add a b = C.add a c) : b = c := by
  have h1 : C.add (C.neg a) (C.add a b) = C.add (C.neg a) (C.add a c) :=
    congrArg (C.add (C.neg a)) h
  rw [← C.add_assoc, ← C.add_assoc, r_neg_add_cancel, C.zero_add, C.zero_add] at h1
  exact h1

private theorem r_mul_one (C : CommRingData) (a : C.R) : C.mul a C.one = a := by
  rw [C.mul_comm, C.one_mul]

private theorem r_mul_sq_sq (C : CommRingData) (a b : C.R) :
    C.mul (C.mul a a) (C.mul b b) = C.mul (C.mul a b) (C.mul a b) := by
  rw [C.mul_assoc, ← C.mul_assoc a b b, C.mul_comm a b, C.mul_assoc b a b,
      ← C.mul_assoc, C.mul_comm a b]

private theorem r_mul_zero (C : CommRingData) (a : C.R) : C.mul a C.zero = C.zero := by
  have h : C.add (C.mul a C.zero) (C.mul a C.zero) = C.add (C.mul a C.zero) C.zero := by
    rw [← C.left_distrib, C.zero_add, r_add_zero]
  exact r_add_left_cancel C h

private theorem r_zero_mul (C : CommRingData) (a : C.R) : C.mul C.zero a = C.zero := by
  rw [C.mul_comm, r_mul_zero]

private theorem r_neg_eq_of_add_eq_zero (C : CommRingData) {a b : C.R}
    (h : C.add a b = C.zero) : C.neg a = b := by
  apply r_add_left_cancel C (a := a)
  rw [C.add_neg_cancel, h]

private theorem r_neg_neg (C : CommRingData) (a : C.R) : C.neg (C.neg a) = a :=
  r_neg_eq_of_add_eq_zero C (r_neg_add_cancel C a)

private theorem r_neg_zero (C : CommRingData) : C.neg C.zero = C.zero :=
  r_neg_eq_of_add_eq_zero C (C.zero_add C.zero)

private theorem r_mul_neg (C : CommRingData) (a b : C.R) :
    C.mul a (C.neg b) = C.neg (C.mul a b) := by
  symm
  apply r_neg_eq_of_add_eq_zero C
  rw [← C.left_distrib, C.add_neg_cancel, r_mul_zero]

private theorem r_neg_mul (C : CommRingData) (a b : C.R) :
    C.mul (C.neg a) b = C.neg (C.mul a b) := by
  rw [C.mul_comm, r_mul_neg, C.mul_comm]

private theorem r_neg_mul_neg (C : CommRingData) (a b : C.R) :
    C.mul (C.neg a) (C.neg b) = C.mul a b := by
  rw [r_neg_mul, r_mul_neg, r_neg_neg]

private theorem r_eq_of_add_neg_eq_zero (C : CommRingData) {a b : C.R}
    (h : C.add a (C.neg b) = C.zero) : a = b := by
  have h1 : C.neg a = C.neg b := r_neg_eq_of_add_eq_zero C h
  have h2 := congrArg C.neg h1
  rw [r_neg_neg, r_neg_neg] at h2
  exact h2

private theorem r_neg_inj (C : CommRingData) {a b : C.R} (h : C.neg a = C.neg b) : a = b := by
  have h2 := congrArg C.neg h
  rw [r_neg_neg, r_neg_neg] at h2
  exact h2

/-! ### 2. Part 1: `sl_2` nilpotent cone and Springer resolution `T*P^1` -/

private theorem part1_sl2_springer (C : CommRingData) :
    (∀ x y z : C.R,
      C.add (sl2Mat C x y z 0 0) (sl2Mat C x y z 1 1) = C.zero ∧
      ((∀ i j : Fin 2, mat2Mul C (sl2Mat C x y z) (sl2Mat C x y z) i j = C.zero) ↔
        OnNilpCone2 C x y z)) ∧
    (∀ y t : C.R,
      let (x, y', z) := springerProj0 C y t
      OnNilpCone2 C x y' z ∧
      (∀ i : Fin 2, mat2Vec C (sl2Mat C x y' z) (fun j => if j.val = 0 then C.one else t) i = C.zero)) ∧
    (∀ z s : C.R,
      let (x, y, z') := springerProj1 C z s
      OnNilpCone2 C x y z' ∧
      (∀ i : Fin 2, mat2Vec C (sl2Mat C x y z') (fun j => if j.val = 0 then s else C.one) i = C.zero)) ∧
    (∀ y z s t : C.R, C.mul s t = C.one →
      ((z = C.mul y (C.mul t t) ↔ y = C.mul z (C.mul s s)) ∧
       (z = C.mul y (C.mul t t) → springerProj0 C y t = springerProj1 C z s))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z
    refine ⟨C.add_neg_cancel x, ?_⟩
    constructor
    · intro h
      have h00 := h 0 0
      dsimp [mat2Mul, sl2Mat] at h00
      rw [r_mul_neg] at h00
      exact r_eq_of_add_neg_eq_zero C h00
    · intro hcone i j
      dsimp [OnNilpCone2] at hcone
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ =>
        dsimp [mat2Mul, sl2Mat]
        rw [r_mul_neg, hcone, C.add_neg_cancel]
      | ⟨0, _⟩, ⟨1, _⟩ =>
        dsimp [mat2Mul, sl2Mat]
        rw [r_mul_neg, C.mul_comm y x, C.add_neg_cancel]
      | ⟨1, _⟩, ⟨0, _⟩ =>
        dsimp [mat2Mul, sl2Mat]
        rw [r_neg_mul, r_neg_mul_neg, C.mul_comm z x, r_neg_add_cancel]
      | ⟨1, _⟩, ⟨1, _⟩ =>
        dsimp [mat2Mul, sl2Mat]
        rw [r_neg_mul, r_neg_mul_neg, C.mul_comm z y, hcone, r_neg_add_cancel]
  · intro y t
    dsimp [springerProj0, OnNilpCone2]
    refine ⟨?_, ?_⟩
    · rw [r_neg_mul_neg, C.mul_assoc, ← C.mul_assoc t y t, C.mul_comm t y, C.mul_assoc y t t,
          ← C.mul_assoc]
    · intro i
      match i with
      | ⟨0, _⟩ =>
        dsimp [mat2Vec, sl2Mat]
        rw [r_mul_one, r_neg_add_cancel]
      | ⟨1, _⟩ =>
        dsimp [mat2Vec, sl2Mat]
        rw [r_mul_one, r_neg_neg, C.mul_assoc, r_neg_add_cancel]
  · intro z s
    dsimp [springerProj1, OnNilpCone2]
    refine ⟨?_, ?_⟩
    · rw [r_neg_mul_neg, ← r_mul_sq_sq, C.mul_comm (C.mul z (C.mul s s)) z, C.mul_assoc]
    · intro i
      match i with
      | ⟨0, _⟩ =>
        dsimp [mat2Vec, sl2Mat]
        rw [r_neg_mul, r_mul_one, C.mul_assoc, r_neg_add_cancel]
      | ⟨1, _⟩ =>
        dsimp [mat2Vec, sl2Mat]
        rw [r_neg_mul, r_neg_neg, r_mul_one, r_neg_add_cancel]
  · intro y z s t hst
    have hts : C.mul t s = C.one := by rw [C.mul_comm, hst]
    have hst2 : C.mul (C.mul t t) (C.mul s s) = C.one := by
      rw [r_mul_sq_sq, hts, C.one_mul]
    have hts2 : C.mul (C.mul s s) (C.mul t t) = C.one := by rw [C.mul_comm, hst2]
    refine ⟨?_, ?_⟩
    · constructor
      · intro hz
        rw [hz, C.mul_assoc, hst2, r_mul_one]
      · intro hy
        rw [hy, C.mul_assoc, hts2, r_mul_one]
    · intro hz
      have hy : y = C.mul z (C.mul s s) := by rw [hz, C.mul_assoc, hst2, r_mul_one]
      have hx : C.mul y t = C.mul z s := by
        rw [hz, C.mul_assoc, C.mul_assoc, hts, r_mul_one]
      dsimp [springerProj0, springerProj1]
      rw [hx, ← hy, ← hz]

/-! ### 3. Part 2: Exact isomorphism `T*P^1 ~= Bl_0(N)` over `N` -/

private theorem part2_iso_blowup (C : CommRingData) :
    (∀ y t : C.R,
      let (x, y', z) := springerProj0 C y t
      InBl0ChartY C x y' z (C.neg t) (C.mul t t) ∧
      y' = y ∧ C.neg (C.neg t) = t) ∧
    (∀ x y z X Z : C.R, InBl0ChartY C x y z X Z →
      OnNilpCone2 C x y z ∧
      springerProj0 C y (C.neg X) = (x, y, z) ∧
      C.neg (C.neg X) = X ∧ C.mul (C.neg X) (C.neg X) = Z) ∧
    (∀ z s : C.R,
      let (x, y, z') := springerProj1 C z s
      InBl0ChartZ C x y z' (C.neg s) (C.mul s s) ∧
      z' = z ∧ C.neg (C.neg s) = s) ∧
    (∀ x y z X Y : C.R, InBl0ChartZ C x y z X Y →
      OnNilpCone2 C x y z ∧
      springerProj1 C z (C.neg X) = (x, y, z) ∧
      C.neg (C.neg X) = X ∧ C.mul (C.neg X) (C.neg X) = Y) ∧
    (∀ x y z Y Z : C.R, InBl0ChartX C x y z Y Z →
      OnNilpCone2 C x y z ∧
      InBl0ChartY C x y z Z (C.mul Z Z) ∧
      InBl0ChartZ C x y z Y (C.mul Y Y)) ∧
    (∀ y t : C.R, springerProj0 C y t = (C.zero, C.zero, C.zero) ↔ y = C.zero) ∧
    (∀ z s : C.R, springerProj1 C z s = (C.zero, C.zero, C.zero) ↔ z = C.zero) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y t
    dsimp [springerProj0, InBl0ChartY]
    exact ⟨⟨(r_mul_neg C y t).symm, rfl, r_neg_mul_neg C t t⟩, rfl, r_neg_neg C t⟩
  · intro x y z X Z ⟨hx, hz, hX2⟩
    refine ⟨?_, ?_, r_neg_neg C X, ?_⟩
    · dsimp [OnNilpCone2]
      rw [hx, hz, C.mul_assoc, ← C.mul_assoc X y X, C.mul_comm X y, C.mul_assoc y X X,
          hX2, ← C.mul_assoc]
    · dsimp [springerProj0]
      rw [r_mul_neg, r_neg_neg, r_neg_mul_neg, hX2, ← hx, ← hz]
    · rw [r_neg_mul_neg, hX2]
  · intro z s
    dsimp [springerProj1, InBl0ChartZ]
    exact ⟨⟨(r_mul_neg C z s).symm, rfl, r_neg_mul_neg C s s⟩, rfl, r_neg_neg C s⟩
  · intro x y z X Y ⟨hx, hy, hX2⟩
    refine ⟨?_, ?_, r_neg_neg C X, ?_⟩
    · dsimp [OnNilpCone2]
      rw [hx, hy, C.mul_assoc, ← C.mul_assoc X z X, C.mul_comm X z, C.mul_assoc z X X,
          hX2, ← C.mul_assoc, C.mul_comm (C.mul z Y) z, ← C.mul_assoc]
    · dsimp [springerProj1]
      rw [r_mul_neg, r_neg_neg, r_neg_mul_neg, hX2, ← hx, ← hy]
    · rw [r_neg_mul_neg, hX2]
  · intro x y z Y Z ⟨hy, hz, hYZ⟩
    have hZY : C.mul Z Y = C.one := by rw [C.mul_comm, hYZ]
    refine ⟨?_, ?_, ?_⟩
    · dsimp [OnNilpCone2]
      rw [hy, hz, C.mul_assoc, ← C.mul_assoc Y x Z, C.mul_comm Y x, C.mul_assoc x Y Z,
          hYZ, r_mul_one]
    · dsimp [InBl0ChartY]
      refine ⟨?_, ?_, rfl⟩
      · rw [hy, C.mul_assoc, hYZ, r_mul_one]
      · rw [hy, hz, C.mul_assoc, ← C.mul_assoc Y Z Z, hYZ, C.one_mul]
    · dsimp [InBl0ChartZ]
      refine ⟨?_, ?_, rfl⟩
      · rw [hz, C.mul_assoc, hZY, r_mul_one]
      · rw [hy, hz, C.mul_assoc, ← C.mul_assoc Z Y Y, hZY, C.one_mul]
  · intro y t
    constructor
    · intro h
      dsimp [springerProj0] at h
      exact (Prod.mk.inj (Prod.mk.inj h).2).1
    · intro hy
      dsimp [springerProj0]
      rw [hy, r_zero_mul, r_zero_mul, r_neg_zero]
  · intro z s
    constructor
    · intro h
      dsimp [springerProj1] at h
      exact (Prod.mk.inj (Prod.mk.inj h).2).2
    · intro hz
      dsimp [springerProj1]
      rw [hz, r_zero_mul, r_zero_mul, r_neg_zero]

/-! ### 4. Part 3: Birationality of `mu : T*P^1 -> N` over `N \ {0}` -/

private theorem part3_birational (C : CommRingData) :
    (∀ x y z yinv : C.R, OnNilpCone2 C x y z → C.mul y yinv = C.one →
      springerProj0 C y (C.neg (C.mul x yinv)) = (x, y, z) ∧
      (∀ y' t : C.R, springerProj0 C y' t = (x, y, z) →
        y' = y ∧ t = C.neg (C.mul x yinv))) ∧
    (∀ x y z zinv : C.R, OnNilpCone2 C x y z → C.mul z zinv = C.one →
      springerProj1 C z (C.neg (C.mul x zinv)) = (x, y, z) ∧
      (∀ z' s : C.R, springerProj1 C z' s = (x, y, z) →
        z' = z ∧ s = C.neg (C.mul x zinv))) ∧
    (∀ x y z xinv : C.R, OnNilpCone2 C x y z → C.mul x xinv = C.one →
      let yinv := C.mul z (C.mul xinv xinv)
      let zinv := C.mul y (C.mul xinv xinv)
      C.mul y yinv = C.one ∧ C.mul z zinv = C.one ∧
      C.mul (C.neg (C.mul x zinv)) (C.neg (C.mul x yinv)) = C.one ∧
      z = C.mul y (C.mul (C.neg (C.mul x yinv)) (C.neg (C.mul x yinv)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z yinv hcone hyinv
    dsimp [OnNilpCone2] at hcone
    have h1 : C.neg (C.mul y (C.neg (C.mul x yinv))) = x := by
      rw [r_mul_neg, r_neg_neg, C.mul_comm x yinv, ← C.mul_assoc, hyinv, C.one_mul]
    have h2 : C.mul y (C.mul (C.neg (C.mul x yinv)) (C.neg (C.mul x yinv))) = z := by
      rw [r_neg_mul_neg]
      calc
        C.mul y (C.mul (C.mul x yinv) (C.mul x yinv))
            = C.mul (C.mul y yinv) (C.mul (C.mul x x) yinv) := by
              rw [C.mul_assoc x yinv, ← C.mul_assoc yinv x yinv, C.mul_comm yinv x,
                  C.mul_assoc x yinv yinv, ← C.mul_assoc x x (C.mul yinv yinv),
                  ← C.mul_assoc y (C.mul x x), C.mul_comm y (C.mul x x),
                  C.mul_assoc (C.mul x x) y, ← C.mul_assoc y yinv yinv,
                  C.mul_comm (C.mul x x) (C.mul (C.mul y yinv) yinv),
                  C.mul_assoc (C.mul y yinv) yinv (C.mul x x),
                  C.mul_comm yinv (C.mul x x)]
        _ = C.mul C.one (C.mul (C.mul y z) yinv) := by rw [hyinv, hcone]
        _ = C.mul (C.mul y yinv) z := by
              rw [C.one_mul, C.mul_assoc, C.mul_comm z yinv, ← C.mul_assoc]
        _ = z := by rw [hyinv, C.one_mul]
    refine ⟨?_, ?_⟩
    · dsimp [springerProj0]
      rw [h1, h2]
    · intro y' t heq
      dsimp [springerProj0] at heq
      have hx : C.neg (C.mul y' t) = x := (Prod.mk.inj heq).1
      have hy' : y' = y := (Prod.mk.inj (Prod.mk.inj heq).2).1
      refine ⟨hy', ?_⟩
      rw [hy'] at hx
      have hyt : C.mul y t = C.neg x := by
        apply r_neg_inj C
        rw [r_neg_neg, hx]
      calc
        t = C.mul C.one t := (C.one_mul t).symm
        _ = C.mul (C.mul yinv y) t := by rw [C.mul_comm yinv y, hyinv]
        _ = C.mul yinv (C.mul y t) := C.mul_assoc _ _ _
        _ = C.mul yinv (C.neg x) := by rw [hyt]
        _ = C.neg (C.mul x yinv) := by rw [r_mul_neg, C.mul_comm]
  · intro x y z zinv hcone hzinv
    dsimp [OnNilpCone2] at hcone
    have h1 : C.neg (C.mul z (C.neg (C.mul x zinv))) = x := by
      rw [r_mul_neg, r_neg_neg, C.mul_comm x zinv, ← C.mul_assoc, hzinv, C.one_mul]
    have h2 : C.mul z (C.mul (C.neg (C.mul x zinv)) (C.neg (C.mul x zinv))) = y := by
      rw [r_neg_mul_neg]
      calc
        C.mul z (C.mul (C.mul x zinv) (C.mul x zinv))
            = C.mul (C.mul z zinv) (C.mul (C.mul x x) zinv) := by
              rw [C.mul_assoc x zinv, ← C.mul_assoc zinv x zinv, C.mul_comm zinv x,
                  C.mul_assoc x zinv zinv, ← C.mul_assoc x x (C.mul zinv zinv),
                  ← C.mul_assoc z (C.mul x x), C.mul_comm z (C.mul x x),
                  C.mul_assoc (C.mul x x) z, ← C.mul_assoc z zinv zinv,
                  C.mul_comm (C.mul x x) (C.mul (C.mul z zinv) zinv),
                  C.mul_assoc (C.mul z zinv) zinv (C.mul x x),
                  C.mul_comm zinv (C.mul x x)]
        _ = C.mul C.one (C.mul (C.mul y z) zinv) := by rw [hzinv, hcone]
        _ = C.mul y (C.mul z zinv) := by rw [C.one_mul, C.mul_assoc]
        _ = y := by rw [hzinv, r_mul_one]
    refine ⟨?_, ?_⟩
    · dsimp [springerProj1]
      rw [h1, h2]
    · intro z' s heq
      dsimp [springerProj1] at heq
      have hx : C.neg (C.mul z' s) = x := (Prod.mk.inj heq).1
      have hz' : z' = z := (Prod.mk.inj (Prod.mk.inj heq).2).2
      refine ⟨hz', ?_⟩
      rw [hz'] at hx
      have hzs : C.mul z s = C.neg x := by
        apply r_neg_inj C
        rw [r_neg_neg, hx]
      calc
        s = C.mul C.one s := (C.one_mul s).symm
        _ = C.mul (C.mul zinv z) s := by rw [C.mul_comm zinv z, hzinv]
        _ = C.mul zinv (C.mul z s) := C.mul_assoc _ _ _
        _ = C.mul zinv (C.neg x) := by rw [hzs]
        _ = C.neg (C.mul x zinv) := by rw [r_mul_neg, C.mul_comm]
  · intro x y z xinv hcone hxinv
    dsimp [OnNilpCone2] at hcone
    intro yinv zinv
    have hx2 : C.mul (C.mul x x) (C.mul xinv xinv) = C.one := by
      rw [r_mul_sq_sq, hxinv, C.one_mul]
    have hyinv : C.mul y yinv = C.one := by
      dsimp [yinv]
      rw [← C.mul_assoc, ← hcone, hx2]
    have hzinv : C.mul z zinv = C.one := by
      dsimp [zinv]
      rw [← C.mul_assoc, C.mul_comm z y, ← hcone, hx2]
    refine ⟨hyinv, hzinv, ?_, ?_⟩
    · rw [r_neg_mul_neg]
      dsimp [yinv, zinv]
      have hx_zinv : C.mul x (C.mul y (C.mul xinv xinv)) = C.mul y xinv := by
        calc
          C.mul x (C.mul y (C.mul xinv xinv))
              = C.mul y (C.mul (C.mul x xinv) xinv) := by
                rw [← C.mul_assoc, C.mul_comm x y, C.mul_assoc, ← C.mul_assoc x xinv xinv]
          _ = C.mul y xinv := by rw [hxinv, C.one_mul]
      have hx_yinv : C.mul x (C.mul z (C.mul xinv xinv)) = C.mul z xinv := by
        calc
          C.mul x (C.mul z (C.mul xinv xinv))
              = C.mul z (C.mul (C.mul x xinv) xinv) := by
                rw [← C.mul_assoc, C.mul_comm x z, C.mul_assoc, ← C.mul_assoc x xinv xinv]
          _ = C.mul z xinv := by rw [hxinv, C.one_mul]
      rw [hx_zinv, hx_yinv]
      calc
        C.mul (C.mul y xinv) (C.mul z xinv)
            = C.mul (C.mul y z) (C.mul xinv xinv) := by
              rw [C.mul_assoc, ← C.mul_assoc xinv z xinv, C.mul_comm xinv z,
                  C.mul_assoc z xinv xinv, ← C.mul_assoc]
        _ = C.mul (C.mul x x) (C.mul xinv xinv) := by rw [← hcone]
        _ = C.one := hx2
    · rw [r_neg_mul_neg]
      dsimp [yinv]
      have hx_yinv : C.mul x (C.mul z (C.mul xinv xinv)) = C.mul z xinv := by
        calc
          C.mul x (C.mul z (C.mul xinv xinv))
              = C.mul z (C.mul (C.mul x xinv) xinv) := by
                rw [← C.mul_assoc, C.mul_comm x z, C.mul_assoc, ← C.mul_assoc x xinv xinv]
          _ = C.mul z xinv := by rw [hxinv, C.one_mul]
      rw [hx_yinv]
      calc
        z = C.mul z C.one := (r_mul_one C z).symm
        _ = C.mul z (C.mul (C.mul x x) (C.mul xinv xinv)) := by rw [hx2]
        _ = C.mul z (C.mul (C.mul y z) (C.mul xinv xinv)) := by rw [hcone]
        _ = C.mul y (C.mul (C.mul z xinv) (C.mul z xinv)) := by
              rw [← C.mul_assoc z (C.mul y z), C.mul_comm z (C.mul y z),
                  C.mul_assoc y z z, C.mul_assoc y (C.mul z z) (C.mul xinv xinv)]
              congr 1
              exact r_mul_sq_sq C z xinv

/-! ### 5. Part 4: `sl_3` contrast (not `Bl_0`) and general ideal blow-up universal property -/

private theorem part4_sl3_and_universal (C : CommRingData) :
    (C.add (C.add (sl3MinNilp C 0 0) (sl3MinNilp C 1 1)) (sl3MinNilp C 2 2) = C.zero ∧
     (∀ i j : Fin 3, mat3Mul C (sl3MinNilp C) (sl3MinNilp C) i j = C.zero) ∧
     (∀ a : C.R,
       (∀ i : Fin 3, mat3Vec C (sl3MinNilp C) (sl3FlagLine C a) i = C.zero) ∧
       (∀ i : Fin 3, mat3Vec C (sl3MinNilp C) (fun j => if j.val = 1 then C.one else C.zero) i = C.zero) ∧
       (∀ i : Fin 3,
         mat3Vec C (sl3MinNilp C) (fun j => if j.val = 2 then C.one else C.zero) i =
         C.add (sl3FlagLine C a i) (C.neg (C.mul a (if i.val = 1 then C.one else C.zero))))) ∧
     (∀ a b : C.R, a ≠ b →
       ∀ lam : C.R, ¬ (∀ i : Fin 3, sl3FlagLine C a i = C.mul lam (sl3FlagLine C b i))) ∧
     (C.one ≠ C.zero →
       sl3MinNilp C 0 2 ≠ C.zero ∧
       (∀ lam : C.R, ¬ (∀ i : Fin 3, sl3FlagLine C C.zero i = C.mul lam (sl3FlagLine C C.one i))) ∧
       (∀ Z : Fin 3 → Fin 3 → C.R,
         (∀ i j : Fin 3, sl3MinNilp C i j = C.mul (sl3MinNilp C 0 2) (Z i j)) →
         ∀ i j : Fin 3, Z i j = sl3MinNilp C i j))) ∧
    (∀ (S : CommRingData) (m : Nat) (k : Fin m) (g uinv : S.R) (phi_f u : Fin m → S.R),
      IsRegular S g →
      (∀ i : Fin m, phi_f i = S.mul g (u i)) →
      S.mul (u k) uinv = S.one →
      (∀ i : Fin m, S.mul (S.mul (u i) uinv) (phi_f k) = phi_f i) ∧
      (∀ r : Fin m → S.R,
        (∀ i : Fin m, S.mul (r i) (phi_f k) = phi_f i) →
        ∀ i : Fin m, r i = S.mul (u i) uinv)) := by
  have hdistinct : ∀ a b : C.R, a ≠ b →
      ∀ lam : C.R, ¬ (∀ i : Fin 3, sl3FlagLine C a i = C.mul lam (sl3FlagLine C b i)) := by
    intro a b hab lam h
    have h0 := h 0
    dsimp [sl3FlagLine] at h0
    rw [r_mul_one] at h0
    have h1 := h 1
    dsimp [sl3FlagLine] at h1
    rw [← h0, C.one_mul] at h1
    exact hab h1
  refine ⟨⟨?_, ?_, ?_, hdistinct, ?_⟩, ?_⟩
  · dsimp [sl3MinNilp]
    rw [C.zero_add, C.zero_add]
  · intro i j
    dsimp [mat3Mul, sl3MinNilp]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
      dsimp
      simp only [r_zero_mul, r_mul_zero, C.zero_add]
  · intro a
    refine ⟨?_, ?_, ?_⟩
    · intro i
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
        dsimp [mat3Vec, sl3MinNilp, sl3FlagLine]
        simp only [r_zero_mul, r_mul_zero, C.zero_add]
    · intro i
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
        dsimp [mat3Vec, sl3MinNilp]
        simp only [r_zero_mul, r_mul_zero, C.zero_add]
    · intro i
      match i with
      | ⟨0, _⟩ =>
        dsimp [mat3Vec, sl3MinNilp, sl3FlagLine]
        simp only [r_mul_zero, C.one_mul, r_neg_zero, C.zero_add, r_add_zero]
      | ⟨1, _⟩ =>
        dsimp [mat3Vec, sl3MinNilp, sl3FlagLine]
        simp only [r_zero_mul, r_mul_one, C.zero_add, C.add_neg_cancel]
      | ⟨2, _⟩ =>
        dsimp [mat3Vec, sl3MinNilp, sl3FlagLine]
        simp only [r_zero_mul, r_mul_zero, r_neg_zero, C.zero_add]
  · intro h10
    refine ⟨h10, hdistinct C.zero C.one (fun h => h10 h.symm), ?_⟩
    intro Z hZ i j
    have hij := hZ i j
    have h02 : sl3MinNilp C 0 2 = C.one := rfl
    rw [h02, C.one_mul] at hij
    exact hij.symm
  · intro S m k g uinv phi_f u hreg hphi huk
    refine ⟨?_, ?_⟩
    · intro i
      rw [hphi k, hphi i]
      calc
        S.mul (S.mul (u i) uinv) (S.mul g (u k))
            = S.mul g (S.mul (u i) (S.mul (u k) uinv)) := by
              rw [S.mul_comm (S.mul (u i) uinv) (S.mul g (u k)),
                  S.mul_assoc g (u k), S.mul_comm (u k) (S.mul (u i) uinv),
                  S.mul_assoc (u i) uinv (u k), S.mul_comm uinv (u k)]
        _ = S.mul g (u i) := by rw [huk, r_mul_one]
    · intro r hr i
      have h1 : S.mul g (S.mul (r i) (u k)) = S.mul g (u i) := by
        calc
          S.mul g (S.mul (r i) (u k))
              = S.mul (r i) (S.mul g (u k)) := by
                rw [← S.mul_assoc, S.mul_comm g (r i), S.mul_assoc]
          _ = S.mul (r i) (phi_f k) := by rw [← hphi k]
          _ = phi_f i := hr i
          _ = S.mul g (u i) := hphi i
      have h2 : S.mul (r i) (u k) = u i := hreg _ _ h1
      calc
        r i = S.mul (r i) S.one := (r_mul_one S (r i)).symm
        _ = S.mul (r i) (S.mul (u k) uinv) := by rw [huk]
        _ = S.mul (S.mul (r i) (u k)) uinv := (S.mul_assoc _ _ _).symm
        _ = S.mul (u i) uinv := by rw [h2]

/-! ### 6. Final solution theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_102013.main := fun C =>
  ⟨part1_sl2_springer C, part2_iso_blowup C, part3_birational C, part4_sl3_and_universal C⟩
