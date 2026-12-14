import OMAStatements.S_mo_373894

open OMA.S_mo_373894

-- ============================================================
-- Section 1: Vector & SymBilin helper lemmas
-- ============================================================

private theorem vecAdd_comm {k : Nat} (u v : Fin k -> Int) :
    vecAdd u v = vecAdd v u := by
  funext i; unfold vecAdd; omega

private theorem vecAdd_zero {k : Nat} (u : Fin k -> Int) :
    vecAdd u (vecZero k) = u := by
  funext i; unfold vecAdd vecZero; omega

private theorem vecZero_add {k : Nat} (u : Fin k -> Int) :
    vecAdd (vecZero k) u = u := by
  funext i; unfold vecAdd vecZero; omega

private theorem vecSmul_zero {k : Nat} (u : Fin k -> Int) :
    vecSmul 0 u = vecZero k := by
  funext i; unfold vecSmul vecZero; rw [Int.zero_mul]

private theorem vecSmul_one {k : Nat} (u : Fin k -> Int) :
    vecSmul 1 u = u := by
  funext i; unfold vecSmul; rw [Int.one_mul]

private theorem vecSmul_vecZero {k : Nat} (c : Int) :
    vecSmul c (vecZero k) = vecZero k := by
  funext i; unfold vecSmul vecZero; rw [Int.mul_zero]

private theorem vecSmul_add {k : Nat} (c : Int) (u v : Fin k -> Int) :
    vecSmul c (vecAdd u v) = vecAdd (vecSmul c u) (vecSmul c v) := by
  funext i; unfold vecSmul vecAdd; exact Int.mul_add c (u i) (v i)

private theorem vecSmul_mul {k : Nat} (a b : Int) (u : Fin k -> Int) :
    vecSmul a (vecSmul b u) = vecSmul (a * b) u := by
  funext i; unfold vecSmul; exact (Int.mul_assoc a b (u i)).symm

private theorem symBilin_add_right {r s : Nat} (mu : SymBilin r s)
    (u v1 v2 : Fin r -> Int) :
    mu.eval u (vecAdd v1 v2) = vecAdd (mu.eval u v1) (mu.eval u v2) := by
  rw [mu.symm, mu.add_left, mu.symm v1 u, mu.symm v2 u]

private theorem symBilin_smul_right {r s : Nat} (mu : SymBilin r s)
    (c : Int) (u v : Fin r -> Int) :
    mu.eval u (vecSmul c v) = vecSmul c (mu.eval u v) := by
  rw [mu.symm, mu.smul_left, mu.symm v u]

private theorem symBilin_zero_left {r s : Nat} (mu : SymBilin r s)
    (v : Fin r -> Int) :
    mu.eval (vecZero r) v = vecZero s := by
  have h := mu.smul_left 0 (vecZero r) v
  rw [vecSmul_zero, vecSmul_zero] at h
  exact h

-- ============================================================
-- Section 2: Part 1 (Algebra axioms & nilradical characterization)
-- ============================================================

private theorem part1_alg_structure :
    forall (r s : Nat) (mu : SymBilin r s),
      (forall x y, algMul mu x y = algMul mu y x) /\
      (forall x y z, algMul mu (algMul mu x y) z = algMul mu x (algMul mu y z)) /\
      (forall x, algMul mu (algOne r s) x = x) /\
      (forall x, algMul mu (algMul mu x x) x = algZero r s <-> x.1 = 0) := by
  intro r s mu
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨a, u, w⟩ ⟨b, v, z⟩
    unfold algMul; dsimp only
    rw [Int.mul_comm a b, vecAdd_comm (vecSmul a v) (vecSmul b u),
        vecAdd_comm (vecSmul a z) (vecSmul b w), mu.symm u v]
  · intro ⟨a, u, w⟩ ⟨b, v, z⟩ ⟨c, p, q⟩
    unfold algMul; dsimp only
    refine Prod.ext (Int.mul_assoc a b c) (Prod.ext ?_ ?_)
    · funext i
      dsimp only
      unfold vecAdd vecSmul
      dsimp only
      have h1 : a * b * p i = a * (b * p i) := Int.mul_assoc a b (p i)
      have h2 : c * (a * v i + b * u i) = c * (a * v i) + c * (b * u i) := Int.mul_add c _ _
      have h3 : a * (b * p i + c * v i) = a * (b * p i) + a * (c * v i) := Int.mul_add a _ _
      have h4 : c * (a * v i) = a * (c * v i) := by
        rw [← Int.mul_assoc, Int.mul_comm c a, Int.mul_assoc]
      have h5 : c * (b * u i) = b * (c * u i) := by
        rw [← Int.mul_assoc, Int.mul_comm c b, Int.mul_assoc]
      have h6 : b * c * u i = b * (c * u i) := Int.mul_assoc b c (u i)
      omega
    · rw [vecSmul_add, vecSmul_add, vecSmul_add, vecSmul_add,
          vecSmul_mul, vecSmul_mul, vecSmul_mul, vecSmul_mul,
          mu.add_left, symBilin_add_right,
          mu.smul_left, mu.smul_left, symBilin_smul_right, symBilin_smul_right]
      funext i
      dsimp only
      unfold vecAdd vecSmul
      dsimp only
      have h1 : a * b * q i = a * (b * q i) := Int.mul_assoc a b (q i)
      have h2 : c * a = a * c := Int.mul_comm c a
      have h3 : c * b = b * c := Int.mul_comm c b
      rw [h2, h3]
      have h4 : a * c * z i = a * (c * z i) := Int.mul_assoc a c (z i)
      have h5 : b * c * w i = b * (c * w i) := Int.mul_assoc b c (w i)
      have h6 : a * (b * q i + c * z i + mu.eval v p i) = a * (b * q i) + a * (c * z i) + a * mu.eval v p i := by rw [Int.mul_add, Int.mul_add]
      omega
  · intro ⟨a, u, w⟩
    unfold algMul algOne; dsimp only
    rw [Int.one_mul, vecSmul_one, vecSmul_vecZero, vecAdd_zero,
        vecSmul_one, vecSmul_vecZero, vecAdd_zero, symBilin_zero_left, vecAdd_zero]
  · intro ⟨a, u, w⟩
    constructor
    · intro h3
      have h1 : (algMul mu (algMul mu (a, u, w) (a, u, w)) (a, u, w)).1 = (algZero r s).1 :=
        congrArg Prod.fst h3
      unfold algMul algZero at h1; dsimp only at h1
      rcases Int.mul_eq_zero.mp h1 with h12 | ha
      · rcases Int.mul_eq_zero.mp h12 with ha | ha <;> exact ha
      · exact ha
    · intro ha
      dsimp only at ha; subst ha
      unfold algMul algZero; dsimp only
      simp only [Int.zero_mul, vecSmul_zero, vecAdd_zero, symBilin_zero_left]

-- ============================================================
-- Section 3: Part 2 (Isomorphism-to-intertwiner reduction)
-- ============================================================

private def isoSymm {r s : Nat} {mu1 mu2 : SymBilin r s} (phi : LocalAlgIso mu1 mu2) :
    LocalAlgIso mu2 mu1 where
  toFun := phi.invFun
  invFun := phi.toFun
  left_inv := phi.right_inv
  right_inv := phi.left_inv
  map_zero := by
    have h := congrArg phi.invFun phi.map_zero
    rw [phi.left_inv] at h
    exact h.symm
  map_one := by
    have h := congrArg phi.invFun phi.map_one
    rw [phi.left_inv] at h
    exact h.symm
  map_add x y := by
    have h : phi.toFun (phi.invFun (algAdd x y)) =
        phi.toFun (algAdd (phi.invFun x) (phi.invFun y)) := by
      rw [phi.right_inv, phi.map_add, phi.right_inv, phi.right_inv]
    have h2 := congrArg phi.invFun h
    rw [phi.left_inv, phi.left_inv] at h2
    exact h2
  map_mul x y := by
    have h : phi.toFun (phi.invFun (algMul mu2 x y)) =
        phi.toFun (algMul mu1 (phi.invFun x) (phi.invFun y)) := by
      rw [phi.right_inv, phi.map_mul, phi.right_inv, phi.right_inv]
    have h2 := congrArg phi.invFun h
    rw [phi.left_inv, phi.left_inv] at h2
    exact h2

private theorem iso_preserves_rad {r s : Nat} {mu1 mu2 : SymBilin r s}
    (phi : LocalAlgIso mu1 mu2) (x : LocalAlg r s) (hx : x.1 = 0) :
    (phi.toFun x).1 = 0 := by
  have hx3 : algMul mu1 (algMul mu1 x x) x = algZero r s :=
    ((part1_alg_structure r s mu1).2.2.2 x).mpr hx
  have hphi3 : algMul mu2 (algMul mu2 (phi.toFun x) (phi.toFun x)) (phi.toFun x) = algZero r s := by
    rw [← phi.map_mul, ← phi.map_mul, hx3, phi.map_zero]
  exact ((part1_alg_structure r s mu2).2.2.2 (phi.toFun x)).mp hphi3

private theorem algMul_of_rad {r s : Nat} (mu : SymBilin r s)
    (x y : LocalAlg r s) (hx : x.1 = 0) (hy : y.1 = 0) :
    algMul mu x y = (0, vecZero r, mu.eval x.2.1 y.2.1) := by
  rcases x with ⟨a, u, w⟩
  rcases y with ⟨b, v, z⟩
  dsimp only at hx hy
  subst hx; subst hy
  unfold algMul; dsimp only
  simp only [Int.zero_mul, vecSmul_zero, vecAdd_zero, vecZero_add]

private theorem iso_preserves_m2 {r s : Nat} {mu1 mu2 : SymBilin r s}
    (hgen1 : IsGeneratedByBilin mu1) (phi : LocalAlgIso mu1 mu2)
    (w : Fin s -> Int) : (phi.toFun (0, vecZero r, w)).2.1 = vecZero r := by
  apply hgen1 (fun w => (phi.toFun (0, vecZero r, w)).2.1 = vecZero r)
  · have h0 : (0, vecZero r, vecZero s) = algZero r s := rfl
    rw [h0, phi.map_zero]; rfl
  · intro a b ha hb
    have hadd : (0, vecZero r, vecAdd a b) = algAdd (0, vecZero r, a) (0, vecZero r, b) := by
      unfold algAdd; dsimp only
      rw [vecAdd_zero]; rfl
    rw [hadd, phi.map_add]
    unfold algAdd; dsimp only
    rw [ha, hb, vecAdd_zero]
  · intro a ha
    have hneg : algAdd (0, vecZero r, a) (0, vecZero r, vecSmul (-1) a) = algZero r s := by
      unfold algAdd algZero; dsimp only
      refine Prod.ext rfl (Prod.ext (vecAdd_zero _) ?_)
      funext i; dsimp only; unfold vecAdd vecSmul vecZero; omega
    have hphi := congrArg (fun x => x.2.1) (phi.map_add (0, vecZero r, a) (0, vecZero r, vecSmul (-1) a))
    rw [hneg, phi.map_zero] at hphi
    unfold algAdd algZero at hphi; dsimp only at hphi
    rw [ha, vecZero_add] at hphi
    exact hphi.symm
  · intro u v
    have hmul : (0, vecZero r, mu1.eval u v) = algMul mu1 (0, u, vecZero s) (0, v, vecZero s) :=
      (algMul_of_rad mu1 (0, u, vecZero s) (0, v, vecZero s) rfl rfl).symm
    rw [hmul, phi.map_mul,
        algMul_of_rad mu2 _ _ (iso_preserves_rad phi _ rfl) (iso_preserves_rad phi _ rfl)]

private theorem part2_intertwiner :
    forall (r s : Nat) (mu1 mu2 : SymBilin r s),
      IsGeneratedByBilin mu1 -> IsGeneratedByBilin mu2 ->
      forall (phi : LocalAlgIso mu1 mu2),
      (forall x, x.1 = 0 -> (phi.toFun x).1 = 0) /\
      (exists (g : (Fin r -> Int) -> (Fin r -> Int)) (h : (Fin s -> Int) -> (Fin s -> Int)),
        g (vecZero r) = vecZero r /\
        (forall u1 u2, g u1 = g u2 -> u1 = u2) /\
        (forall v, exists u, g u = v) /\
        h (vecZero s) = vecZero s /\
        (forall w1 w2, h w1 = h w2 -> w1 = w2) /\
        (forall u v, h (mu1.eval u v) = mu2.eval (g u) (g v))) := by
  intro r s mu1 mu2 hgen1 hgen2 phi
  refine ⟨iso_preserves_rad phi, ?_⟩
  let g : (Fin r -> Int) -> (Fin r -> Int) := fun u => (phi.toFun (0, u, vecZero s)).2.1
  let h : (Fin s -> Int) -> (Fin s -> Int) := fun w => (phi.toFun (0, vecZero r, w)).2.2
  have hphi_w : forall w, phi.toFun (0, vecZero r, w) = (0, vecZero r, h w) :=
    fun w => Prod.ext (iso_preserves_rad phi (0, vecZero r, w) rfl)
      (Prod.ext (iso_preserves_m2 hgen1 phi w) rfl)
  have hinv_w : forall w, phi.invFun (0, vecZero r, w) =
      (0, vecZero r, (phi.invFun (0, vecZero r, w)).2.2) :=
    fun w => Prod.ext (iso_preserves_rad (isoSymm phi) (0, vecZero r, w) rfl)
      (Prod.ext (iso_preserves_m2 hgen2 (isoSymm phi) w) rfl)
  refine ⟨g, h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- g 0 = 0
    dsimp only [g]
    have h0 : (0, vecZero r, vecZero s) = algZero r s := rfl
    rw [h0, phi.map_zero]; rfl
  · -- g injective
    intro u1 u2 heq
    -- Let d = (0, u1 - u2, 0). Then phi(d) has fst = 0 and V = g u1 - g u2 = 0.
    let du : Fin r -> Int := fun i => u1 i - u2 i
    have hu1 : (0, u1, vecZero s) = algAdd (0, u2, vecZero s) (0, du, vecZero s) := by
      unfold algAdd; dsimp only
      refine Prod.ext rfl (Prod.ext ?_ (vecAdd_zero _).symm)
      funext i; unfold vecAdd; dsimp only [du]; omega
    have hphi_eq := phi.map_add (0, u2, vecZero s) (0, du, vecZero s)
    rw [← hu1] at hphi_eq
    have hdv : (phi.toFun (0, du, vecZero s)).2.1 = vecZero r := by
      have hv := congrArg (fun x => x.2.1) hphi_eq
      unfold algAdd at hv; dsimp only at hv
      dsimp only [g] at heq
      funext i
      have hvi := congrFun hv i
      unfold vecAdd at hvi
      have hei := congrFun heq i
      rw [hei] at hvi
      change (phi.toFun (0, du, vecZero s)).2.1 i = 0
      omega
    have hd1 : (phi.toFun (0, du, vecZero s)).1 = 0 := iso_preserves_rad phi _ rfl
    have hform : phi.toFun (0, du, vecZero s) = (0, vecZero r, (phi.toFun (0, du, vecZero s)).2.2) :=
      Prod.ext hd1 (Prod.ext hdv rfl)
    have hback := congrArg phi.invFun hform
    rw [phi.left_inv, hinv_w] at hback
    have hdu0 : du = vecZero r := congrArg (fun x => x.2.1) hback
    funext i
    have hi := congrFun hdu0 i
    dsimp only [du] at hi
    unfold vecZero at hi
    omega
  · -- g surjective
    intro v
    have h1 : (phi.invFun (0, v, vecZero s)).1 = 0 :=
      iso_preserves_rad (isoSymm phi) (0, v, vecZero s) rfl
    rcases hp : phi.invFun (0, v, vecZero s) with ⟨a, u, w⟩
    rw [hp] at h1; dsimp only at h1; subst h1
    refine ⟨u, ?_⟩
    have hsplit : (0, u, w) = algAdd (0, u, vecZero s) (0, vecZero r, w) := by
      unfold algAdd; dsimp only
      rw [vecAdd_zero, vecZero_add]; rfl
    have hphi := congrArg phi.toFun hp
    rw [phi.right_inv, hsplit, phi.map_add, hphi_w w] at hphi
    have hv := congrArg (fun x => x.2.1) hphi
    unfold algAdd at hv; dsimp only at hv
    rw [vecAdd_zero] at hv
    exact hv.symm
  · -- h 0 = 0
    dsimp only [h]
    have h0 : (0, vecZero r, vecZero s) = algZero r s := rfl
    rw [h0, phi.map_zero]; rfl
  · -- h injective
    intro w1 w2 heq
    have h1 : phi.toFun (0, vecZero r, w1) = phi.toFun (0, vecZero r, w2) := by
      rw [hphi_w w1, hphi_w w2, heq]
    have h2 := congrArg phi.invFun h1
    rw [phi.left_inv, phi.left_inv] at h2
    exact congrArg (fun x => x.2.2) h2
  · -- Intertwining: h (mu1 u v) = mu2 (g u) (g v)
    intro u v
    dsimp only [h, g]
    have hmul : (0, vecZero r, mu1.eval u v) = algMul mu1 (0, u, vecZero s) (0, v, vecZero s) :=
      (algMul_of_rad mu1 (0, u, vecZero s) (0, v, vecZero s) rfl rfl).symm
    have heq := congrArg phi.toFun hmul
    rw [phi.map_mul,
        algMul_of_rad mu2 _ _ (iso_preserves_rad phi _ rfl) (iso_preserves_rad phi _ rfl)] at heq
    exact congrArg (fun x => x.2.2) heq

-- ============================================================
-- Section 4: Part 3 (Exact threshold n=6->7 & Poonen cubic bound)
-- ============================================================

private theorem sym2Dim_two_mul (m : Nat) : sym2Dim (2 * m) = m * (2 * m + 1) := by
  unfold sym2Dim
  have h : 2 * m * (2 * m + 1) = (m * (2 * m + 1)) * 2 := by
    rw [Nat.mul_assoc, Nat.mul_comm 2 (m * (2 * m + 1))]
  rw [h, Nat.mul_div_cancel _ (by omega)]

private theorem part3_poonen_bounds :
    (forall r s : Nat, r >= 1 -> s >= 1 -> 1 + r + s <= 6 -> s <= sym2Dim r ->
      poonenBound r s <= 0) /\
    poonenBound 3 3 = 1 /\
    (forall n : Nat, n >= 7 ->
      exists r s : Nat, r >= 1 /\ s >= 1 /\ 1 + r + s = n /\ s <= sym2Dim r /\
        poonenBound r s >= 1) /\
    (forall m : Nat, m >= 2 ->
      1 + 2 * m + m = 3 * m + 1 /\ m <= sym2Dim (2 * m) /\
      poonenBound (2 * m) m = 2 * (m : Int) * m * m - 4 * (m : Int) * m + 1) := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · -- n <= 6 => poonenBound r s <= 0
    intro r s hr hs hle hsym
    have hr5 : r = 1 \/ r = 2 \/ r = 3 \/ r = 4 := by omega
    rcases hr5 with rfl | rfl | rfl | rfl
    · have hs1 : s = 1 := by unfold sym2Dim at hsym; omega
      subst hs1; decide
    · have hs3 : s = 1 \/ s = 2 \/ s = 3 := by omega
      rcases hs3 with rfl | rfl | rfl <;> decide
    · have hs2 : s = 1 \/ s = 2 := by omega
      rcases hs2 with rfl | rfl <;> decide
    · have hs1 : s = 1 := by omega
      subst hs1; decide
  · -- For every n >= 7, take r = n - 4, s = 3!
    -- Check: 1 + (n - 4) + 3 = n, sym2Dim r = r*(r+1)/2 >= 6 >= 3,
    -- poonenBound r 3 = 3*(r*(r+1)/2 - 3) - (r^2 - 1) = 3*(r*(r+1)/2) - r^2 - 8.
    -- Since r >= 3: 2 * (r*(r+1)/2) = r*(r+1), so 2 * poonenBound r 3 = 3*r*(r+1) - 2*r^2 - 16
    -- = r^2 + 3*r - 16 >= 9 + 9 - 16 = 2 > 0, hence poonenBound r 3 >= 1!
    intro n hn
    refine ⟨n - 4, 3, by omega, by omega, by omega, ?_, ?_⟩
    · unfold sym2Dim
      have hr : n - 4 >= 3 := by omega
      have hprod : (n - 4) * (n - 4 + 1) >= 12 := by
        have h1 := Nat.mul_le_mul hr (by omega : n - 4 + 1 >= 4)
        omega
      omega
    · unfold poonenBound sym2Dim
      have hr : n - 4 >= 3 := by omega
      have heven : ((n - 4) * (n - 4 + 1)) % 2 = 0 := by
        by_cases hp : (n - 4) % 2 = 0
        · rw [Nat.mul_mod, hp]; omega
        · have hp1 : (n - 4 + 1) % 2 = 0 := by omega
          rw [Nat.mul_mod, hp1]; omega
      let r : Nat := n - 4
      have hdiv : 2 * ((r * (r + 1)) / 2) = r * (r + 1) := by
        dsimp only [r]; omega
      have hrI : (r : Int) >= 3 := by dsimp only [r]; omega
      have hrr : (r : Int) * (r : Int) >= 3 * (r : Int) :=
        Int.mul_le_mul_of_nonneg_right hrI (by omega)
      have hdivI : 2 * (((r * (r + 1)) / 2 : Nat) : Int) = (r : Int) * ((r : Int) + 1) := by
        have h1 := congrArg (fun x : Nat => (x : Int)) hdiv
        rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_add] at h1
        exact h1
      have hexp : (r : Int) * ((r : Int) + 1) = (r : Int) * (r : Int) + (r : Int) := by
        rw [Int.mul_add, Int.mul_one]
      change (3 : Int) * ((((r * (r + 1)) / 2 : Nat) : Int) - 3) - ((r : Int) * (r : Int) - 1) >= 1
      omega
  · -- Cubic Poonen formula at r = 2m, s = m (n = 3m + 1)
    intro m hm
    refine ⟨by omega, ?_, ?_⟩
    · rw [sym2Dim_two_mul]
      have h1 : m * 1 <= m * (2 * m + 1) := Nat.mul_le_mul_left m (by omega)
      omega
    · unfold poonenBound
      rw [sym2Dim_two_mul]
      have hcast1 : ((m * (2 * m + 1) : Nat) : Int) = (m : Int) * (2 * (m : Int) + 1) := by
        rw [Int.natCast_mul, Int.natCast_add, Int.natCast_mul]
        rfl
      have hcast2 : ((2 * m : Nat) : Int) = 2 * (m : Int) := by
        rw [Int.natCast_mul]
        rfl
      rw [hcast1, hcast2]
      have hA : (m : Int) * (2 * (m : Int) + 1) = 2 * (m : Int) * (m : Int) + (m : Int) := by
        rw [Int.mul_add, Int.mul_one, ← Int.mul_assoc, Int.mul_comm (m : Int) 2]
      have hB : (m : Int) * (2 * (m : Int) * (m : Int)) = 2 * (m : Int) * (m : Int) * (m : Int) := by
        rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (m : Int) 2]
      have hC : 2 * (m : Int) * (2 * (m : Int)) = 4 * (m : Int) * (m : Int) := by
        rw [Int.mul_assoc 2 (m : Int), ← Int.mul_assoc (m : Int) 2 (m : Int),
            Int.mul_comm (m : Int) 2, Int.mul_assoc 2 (m : Int) (m : Int),
            ← Int.mul_assoc 2 2, ← Int.mul_assoc]
        rfl
      rw [hA, Int.add_sub_cancel, hB, hC]; omega

-- ============================================================
-- Section 5: Part 4 (Concrete non-isomorphic 7-dim algebras)
-- ============================================================

private def mu0Bilin : SymBilin 3 3 where
  eval := mu0Eval
  symm u v := by
    funext i
    match i with
    | ⟨0, _⟩ => dsimp only [mu0Eval]; exact Int.mul_comm (u 0) (v 0)
    | ⟨1, _⟩ => dsimp only [mu0Eval]; rw [Int.mul_comm (u 0) (v 1), Int.mul_comm (u 1) (v 0)]; omega
    | ⟨2, _⟩ => dsimp only [mu0Eval]; exact Int.mul_comm (u 1) (v 1)
  add_left u1 u2 v := by
    funext i
    match i with
    | ⟨0, _⟩ => dsimp only [mu0Eval, vecAdd]; exact Int.add_mul (u1 0) (u2 0) (v 0)
    | ⟨1, _⟩ =>
      dsimp only [mu0Eval, vecAdd]
      rw [Int.add_mul (u1 0) (u2 0) (v 1), Int.add_mul (u1 1) (u2 1) (v 0)]
      omega
    | ⟨2, _⟩ => dsimp only [mu0Eval, vecAdd]; exact Int.add_mul (u1 1) (u2 1) (v 1)
  smul_left c u v := by
    funext i
    match i with
    | ⟨0, _⟩ => dsimp only [mu0Eval, vecSmul]; exact Int.mul_assoc c (u 0) (v 0)
    | ⟨1, _⟩ =>
      dsimp only [mu0Eval, vecSmul]
      rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]
    | ⟨2, _⟩ => dsimp only [mu0Eval, vecSmul]; exact Int.mul_assoc c (u 1) (v 1)

private def mu1Bilin : SymBilin 3 3 where
  eval := mu1Eval
  symm u v := by
    funext i
    match i with
    | ⟨0, _⟩ =>
      dsimp only [mu1Eval]
      rw [Int.mul_comm (u 0) (v 0), Int.mul_comm (u 1) (v 1), Int.mul_comm (u 2) (v 2)]
    | ⟨1, _⟩ => dsimp only [mu1Eval]; rw [Int.mul_comm (u 0) (v 1), Int.mul_comm (u 1) (v 0)]; omega
    | ⟨2, _⟩ => dsimp only [mu1Eval]; rw [Int.mul_comm (u 0) (v 2), Int.mul_comm (u 2) (v 0)]; omega
  add_left u1 u2 v := by
    funext i
    match i with
    | ⟨0, _⟩ =>
      dsimp only [mu1Eval, vecAdd]
      rw [Int.add_mul (u1 0) (u2 0) (v 0), Int.add_mul (u1 1) (u2 1) (v 1), Int.add_mul (u1 2) (u2 2) (v 2)]
      omega
    | ⟨1, _⟩ =>
      dsimp only [mu1Eval, vecAdd]
      rw [Int.add_mul (u1 0) (u2 0) (v 1), Int.add_mul (u1 1) (u2 1) (v 0)]
      omega
    | ⟨2, _⟩ =>
      dsimp only [mu1Eval, vecAdd]
      rw [Int.add_mul (u1 0) (u2 0) (v 2), Int.add_mul (u1 2) (u2 2) (v 0)]
      omega
  smul_left c u v := by
    funext i
    match i with
    | ⟨0, _⟩ =>
      dsimp only [mu1Eval, vecSmul]
      rw [Int.mul_add, Int.mul_add, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    | ⟨1, _⟩ =>
      dsimp only [mu1Eval, vecSmul]
      rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]
    | ⟨2, _⟩ =>
      dsimp only [mu1Eval, vecSmul]
      rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]

private def e0 (i : Fin 3) : Int := if i.1 = 0 then 1 else 0
private def e1 (i : Fin 3) : Int := if i.1 = 1 then 1 else 0
private def e2 (i : Fin 3) : Int := if i.1 = 2 then 1 else 0

private theorem gen_of_basis {mu : SymBilin 3 3}
    (h0 : exists u v, mu.eval u v = e0)
    (h1 : exists u v, mu.eval u v = e1)
    (h2 : exists u v, mu.eval u v = e2) :
    IsGeneratedByBilin mu := by
  intro P hP0 hPadd hPneg hPmu w
  have hPsmul_nat : forall (n : Nat) (v : Fin 3 -> Int), P v -> P (vecSmul (n : Int) v) := by
    intro n v hv
    induction n with
    | zero =>
      have : vecSmul ((0 : Nat) : Int) v = vecZero 3 := vecSmul_zero v
      rw [this]; exact hP0
    | succ k ih =>
      have : vecSmul ((k + 1 : Nat) : Int) v = vecAdd (vecSmul (k : Int) v) v := by
        funext i; unfold vecSmul vecAdd
        have hadd : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
        rw [hadd, Int.add_mul, Int.one_mul]
      rw [this]; exact hPadd _ _ ih hv
  have hPsmul : forall (c : Int) (v : Fin 3 -> Int), P v -> P (vecSmul c v) := by
    intro c v hv
    cases c with
    | ofNat n => exact hPsmul_nat n v hv
    | negSucc n =>
      have : vecSmul (Int.negSucc n) v = vecSmul (-1) (vecSmul ((n + 1 : Nat) : Int) v) := by
        funext i; unfold vecSmul
        have hns : Int.negSucc n = (-1) * ((n + 1 : Nat) : Int) := by omega
        rw [hns, Int.mul_assoc]
      rw [this]; exact hPneg _ (hPsmul_nat (n + 1) v hv)
  rcases h0 with ⟨u0, v0, he0⟩
  rcases h1 with ⟨u1, v1, he1⟩
  rcases h2 with ⟨u2, v2, he2⟩
  have pe0 : P e0 := he0 ▸ hPmu u0 v0
  have pe1 : P e1 := he1 ▸ hPmu u1 v1
  have pe2 : P e2 := he2 ▸ hPmu u2 v2
  have hw : w = vecAdd (vecAdd (vecSmul (w 0) e0) (vecSmul (w 1) e1)) (vecSmul (w 2) e2) := by
    funext i
    match i with
    | ⟨0, _⟩ => simp [vecAdd, vecSmul, e0, e1, e2]
    | ⟨1, _⟩ => simp [vecAdd, vecSmul, e0, e1, e2]
    | ⟨2, _⟩ => simp [vecAdd, vecSmul, e0, e1, e2]
  rw [hw]
  exact hPadd _ _ (hPadd _ _ (hPsmul (w 0) e0 pe0) (hPsmul (w 1) e1 pe1)) (hPsmul (w 2) e2 pe2)

private theorem mu0_gen : IsGeneratedByBilin mu0Bilin := by
  apply gen_of_basis
  · refine ⟨e0, e0, ?_⟩; funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  · refine ⟨e0, e1, ?_⟩; funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  · refine ⟨e1, e1, ?_⟩; funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl

private theorem mu1_gen : IsGeneratedByBilin mu1Bilin := by
  apply gen_of_basis
  · refine ⟨e1, e1, ?_⟩; funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  · refine ⟨e0, e1, ?_⟩; funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  · refine ⟨e0, e2, ?_⟩; funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl

private theorem part4_noniso_7dim :
    exists (mu0 mu1 : SymBilin 3 3),
      mu0.eval = mu0Eval /\ mu1.eval = mu1Eval /\
      IsGeneratedByBilin mu0 /\ IsGeneratedByBilin mu1 /\
      ¬ Nonempty (LocalAlgIso mu0 mu1) := by
  refine ⟨mu0Bilin, mu1Bilin, rfl, rfl, mu0_gen, mu1_gen, ?_⟩
  rintro ⟨phi⟩
  rcases (part2_intertwiner 3 3 mu0Bilin mu1Bilin mu0_gen mu1_gen phi).2 with
    ⟨g, h, hg0, hginj, hgsurj, hh0, _, hinter⟩
  -- Pick u = e2 != 0; mu0(e2, v) = 0 for all v, so mu1(g e2, w) = 0 for all w.
  rcases hgsurj e0 with ⟨v0, hv0⟩
  have hmu0_zero : mu0Bilin.eval e2 v0 = vecZero 3 := by
    funext i
    match i with
    | ⟨0, _⟩ => simp [mu0Bilin, mu0Eval, e2, vecZero]
    | ⟨1, _⟩ => simp [mu0Bilin, mu0Eval, e2, vecZero]
    | ⟨2, _⟩ => simp [mu0Bilin, mu0Eval, e2, vecZero]
  have hmu1_zero : mu1Bilin.eval (g e2) e0 = vecZero 3 := by
    rw [← hv0, ← hinter e2 v0, hmu0_zero, hh0]
  have hge2_zero : g e2 = vecZero 3 := by
    funext i
    match i with
    | ⟨0, _⟩ =>
      have h0 := congrFun hmu1_zero 0
      simp [mu1Bilin, mu1Eval, e0, vecZero] at h0 ⊢
      exact h0
    | ⟨1, _⟩ =>
      have h1 := congrFun hmu1_zero 1
      simp [mu1Bilin, mu1Eval, e0, vecZero] at h1 ⊢
      exact h1
    | ⟨2, _⟩ =>
      have h2 := congrFun hmu1_zero 2
      simp [mu1Bilin, mu1Eval, e0, vecZero] at h2 ⊢
      exact h2
  have he2_eq : e2 = vecZero 3 := hginj e2 (vecZero 3) (hge2_zero.trans hg0.symm)
  have hcontra := congrFun he2_eq 2
  simp [e2, vecZero] at hcontra

theorem OMA.solution : type_of% @OMA.S_mo_373894.main :=
  ⟨part1_alg_structure, part2_intertwiner, part3_poonen_bounds, part4_noniso_7dim⟩
