import OMAStatements.S_mo_385886

open OMA.S_mo_385886

namespace OMA.P_mo_385886

-- ============================================================================
-- Section 1: Basic CommRingData and rSum lemmas (100% constructive)
-- ============================================================================

private theorem add_cancel_left (R : CommRingData) {a b c : R.α}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h1
  exact h1

private theorem mul_zero_r (R : CommRingData) (a : R.α) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.add (R.mul a R.zero) R.zero := by
    rw [← R.left_distrib, R.add_zero, R.add_zero]
  exact add_cancel_left R h

private theorem zero_mul_r (R : CommRingData) (a : R.α) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm]
  exact mul_zero_r R a

private theorem mul_four_swap (R : CommRingData) (a b c d : R.α) :
    R.mul (R.mul a b) (R.mul c d) = R.mul (R.mul a c) (R.mul b d) := by
  rw [R.mul_assoc a b (R.mul c d), ← R.mul_assoc b c d, R.mul_comm b c,
      R.mul_assoc c b d, ← R.mul_assoc a c (R.mul b d)]

private theorem rSum_congr (R : CommRingData) {n : Nat} {f g : Fin n -> R.α}
    (h : ∀ i, f i = g i) : rSum R n f = rSum R n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [rSum]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨n, Nat.lt_succ_self n⟩]

private theorem rSum_zero (R : CommRingData) (n : Nat) :
    rSum R n (fun _ => R.zero) = R.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [rSum]
    rw [ih, R.add_zero]

private theorem rSum_add (R : CommRingData) (n : Nat) (f g : Fin n -> R.α) :
    rSum R n (fun i => R.add (f i) (g i)) = R.add (rSum R n f) (rSum R n g) := by
  induction n with
  | zero =>
    dsimp only [rSum]
    exact (R.add_zero R.zero).symm
  | succ n ih =>
    dsimp only [rSum]
    rw [ih]
    rw [R.add_assoc, R.add_assoc]
    congr 1
    rw [← R.add_assoc, R.add_comm (rSum R n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)), R.add_assoc]

private theorem rSum_mul_left (R : CommRingData) (n : Nat) (c : R.α) (f : Fin n -> R.α) :
    R.mul c (rSum R n f) = rSum R n (fun i => R.mul c (f i)) := by
  induction n with
  | zero =>
    dsimp only [rSum]
    exact mul_zero_r R c
  | succ n ih =>
    dsimp only [rSum]
    rw [R.left_distrib, ih]

private theorem rSum_mul_right (R : CommRingData) (n : Nat) (c : R.α) (f : Fin n -> R.α) :
    R.mul (rSum R n f) c = rSum R n (fun i => R.mul (f i) c) := by
  rw [R.mul_comm, rSum_mul_left]
  exact rSum_congr R (fun i => R.mul_comm c (f i))

private theorem rSum_comm (R : CommRingData) (m n : Nat) (f : Fin m -> Fin n -> R.α) :
    rSum R m (fun i => rSum R n (fun j => f i j)) =
    rSum R n (fun j => rSum R m (fun i => f i j)) := by
  induction m with
  | zero =>
    dsimp only [rSum]
    exact (rSum_zero R n).symm
  | succ m ih =>
    dsimp only [rSum]
    rw [ih, ← rSum_add]

private theorem rSum_delta_left (R : CommRingData) {n : Nat} (i : Fin n) (f : Fin n -> R.α) :
    rSum R n (fun j => R.mul (rDelta R i j) (f j)) = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    dsimp only [rSum]
    rcases Decidable.em (i.val < n) with hlt | hge
    · have hne : i ≠ ⟨n, Nat.lt_succ_self n⟩ := fun h => by
        have hv : i.val = n := congrArg Fin.val h
        omega
      have hlast : rDelta R i ⟨n, Nat.lt_succ_self n⟩ = R.zero := if_neg hne
      rw [hlast, zero_mul_r, R.add_zero]
      have hsub : rSum R n (fun j => R.mul (rDelta R i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
                                           (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) =
                  rSum R n (fun j => R.mul (rDelta R ⟨i.val, hlt⟩ j)
                                           (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) := by
        apply rSum_congr
        intro j
        have hiff : (i = ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ↔ (⟨i.val, hlt⟩ = j) := by
          constructor
          · intro h; have hv := congrArg Fin.val h; exact Fin.ext hv
          · intro h; have hv := congrArg Fin.val h; exact Fin.ext hv
        dsimp only [rDelta]
        rcases Decidable.em (⟨i.val, hlt⟩ = j) with heq | hneq
        · rw [if_pos (hiff.2 heq), if_pos heq]
        · rw [if_neg (fun h => hneq (hiff.1 h)), if_neg hneq]
      rw [hsub, ih ⟨i.val, hlt⟩ (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)]
    · have heq : i = ⟨n, Nat.lt_succ_self n⟩ := by
        apply Fin.ext
        change i.val = n
        have := i.isLt; omega
      subst heq
      have hzero : rSum R n (fun j => R.mul (rDelta R ⟨n, Nat.lt_succ_self n⟩
                                                     ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
                                            (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) = R.zero := by
        rw [← rSum_zero R n]
        apply rSum_congr
        intro j
        have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := by
          intro h
          have hv : n = j.val := congrArg Fin.val h
          have := j.isLt; omega
        dsimp only [rDelta]
        rw [if_neg hne, zero_mul_r]
      rw [hzero, R.zero_add]
      dsimp only [rDelta]
      rw [if_pos rfl, R.one_mul]

private theorem rSum_delta_right (R : CommRingData) {n : Nat} (i : Fin n) (f : Fin n -> R.α) :
    rSum R n (fun j => R.mul (f j) (rDelta R j i)) = f i := by
  have h : rSum R n (fun j => R.mul (f j) (rDelta R j i)) =
           rSum R n (fun j => R.mul (rDelta R i j) (f j)) := by
    apply rSum_congr
    intro j
    rw [R.mul_comm]
    congr 1
    dsimp only [rDelta]
    rcases Decidable.em (j = i) with heq | hne
    · rw [if_pos heq, if_pos heq.symm]
    · rw [if_neg hne, if_neg (fun h => hne h.symm)]
  rw [h, rSum_delta_left]

private theorem map_rSum {R S : CommRingData} (φ : RingHomData R S) (n : Nat) (f : Fin n -> R.α) :
    φ.toFun (rSum R n f) = rSum S n (fun i => φ.toFun (f i)) := by
  induction n with
  | zero => exact φ.map_zero
  | succ n ih =>
    dsimp only [rSum]
    rw [φ.map_add, ih]

private theorem map_rDelta {R S : CommRingData} (φ : RingHomData R S) {n : Nat} (i j : Fin n) :
    φ.toFun (rDelta R i j) = rDelta S i j := by
  dsimp only [rDelta]
  rcases Decidable.em (i = j) with h | h
  · rw [if_pos h, if_pos h, φ.map_one]
  · rw [if_neg h, if_neg h, φ.map_zero]

private theorem act_rSum (E : GaloisExt) (σ : E.G) (n : Nat) (f : Fin n -> E.L.α) :
    E.act σ (rSum E.L n f) = rSum E.L n (fun i => E.act σ (f i)) := by
  induction n with
  | zero => exact E.act_zero σ
  | succ n ih =>
    dsimp only [rSum]
    rw [E.act_add, ih]

private theorem act_rDelta (E : GaloisExt) (σ : E.G) {n : Nat} (i j : Fin n) :
    E.act σ (rDelta E.L i j) = rDelta E.L i j := by
  dsimp only [rDelta]
  rcases Decidable.em (i = j) with h | h
  · rw [if_pos h, E.act_one_ring]
  · rw [if_neg h, E.act_zero]

-- ============================================================================
-- Section 2: Matrix algebra and Galois action on matrices
-- ============================================================================

private theorem matMul_assoc (R : CommRingData) {n : Nat}
    (A B C : Fin n -> Fin n -> R.α) :
    matMul R (matMul R A B) C = matMul R A (matMul R B C) := by
  funext i l
  dsimp only [matMul]
  trans rSum R n (fun k => rSum R n (fun j => R.mul (R.mul (A i j) (B j k)) (C k l)))
  · apply rSum_congr; intro k; exact rSum_mul_right R n (C k l) _
  · rw [rSum_comm]
    apply rSum_congr; intro j
    rw [rSum_mul_left]
    apply rSum_congr; intro k
    exact R.mul_assoc (A i j) (B j k) (C k l)

private theorem matMul_delta_left (R : CommRingData) {n : Nat} (A : Fin n -> Fin n -> R.α) :
    matMul R (rDelta R) A = A := by
  funext i k
  exact rSum_delta_left R i (fun j => A j k)

private theorem matMul_delta_right (R : CommRingData) {n : Nat} (A : Fin n -> Fin n -> R.α) :
    matMul R A (rDelta R) = A := by
  funext i k
  exact rSum_delta_right R k (fun j => A i j)

private theorem isInvMat_refl (R : CommRingData) (n : Nat) :
    IsInvMat R (rDelta R (n := n)) (rDelta R (n := n)) :=
  ⟨matMul_delta_left R _, matMul_delta_left R _⟩

private theorem isInvMat_symm {R : CommRingData} {n : Nat} {A Ainv : Fin n -> Fin n -> R.α}
    (h : IsInvMat R A Ainv) : IsInvMat R Ainv A :=
  ⟨h.2, h.1⟩

private theorem isInvMat_comp {R : CommRingData} {n : Nat}
    {A Ainv B Binv : Fin n -> Fin n -> R.α}
    (hA : IsInvMat R A Ainv) (hB : IsInvMat R B Binv) :
    IsInvMat R (matMul R A B) (matMul R Binv Ainv) := by
  constructor
  · rw [matMul_assoc, ← matMul_assoc R B Binv Ainv, hB.1, matMul_delta_left, hA.1]
  · rw [matMul_assoc, ← matMul_assoc R Ainv A B, hA.2, matMul_delta_left, hB.2]

private theorem actMat_mul (E : GaloisExt) {n : Nat} (σ τ : E.G)
    (A : Fin n -> Fin n -> E.L.α) :
    actMat E (E.gmul σ τ) A = actMat E σ (actMat E τ A) := by
  funext i j; exact E.act_mul σ τ (A i j)

private theorem actMat_delta (E : GaloisExt) {n : Nat} (σ : E.G) :
    actMat E σ (rDelta E.L (n := n)) = rDelta E.L := by
  funext i j; exact act_rDelta E σ i j

private theorem actMat_matMul (E : GaloisExt) {n : Nat} (σ : E.G)
    (A B : Fin n -> Fin n -> E.L.α) :
    actMat E σ (matMul E.L A B) = matMul E.L (actMat E σ A) (actMat E σ B) := by
  funext i k
  dsimp only [actMat, matMul]
  rw [act_rSum]
  apply rSum_congr; intro j
  exact E.act_mul_ring σ (A i j) (B j k)

private theorem actMat_isInv (E : GaloisExt) {n : Nat} (σ : E.G)
    {A Ainv : Fin n -> Fin n -> E.L.α} (h : IsInvMat E.L A Ainv) :
    IsInvMat E.L (actMat E σ A) (actMat E σ Ainv) := by
  constructor
  · rw [← actMat_matMul, h.1, actMat_delta]
  · rw [← actMat_matMul, h.2, actMat_delta]

private def mapMat {R S : CommRingData} (f : RingHomData R S) {n : Nat}
    (A : Fin n -> Fin n -> R.α) : Fin n -> Fin n -> S.α :=
  fun i j => f.toFun (A i j)

private theorem mapMat_matMul {R S : CommRingData} (f : RingHomData R S) {n : Nat}
    (A B : Fin n -> Fin n -> R.α) :
    mapMat f (matMul R A B) = matMul S (mapMat f A) (mapMat f B) := by
  funext i k
  dsimp only [mapMat, matMul]
  rw [map_rSum]
  apply rSum_congr; intro j
  exact f.map_mul (A i j) (B j k)

private theorem mapMat_delta {R S : CommRingData} (f : RingHomData R S) {n : Nat} :
    mapMat f (rDelta R (n := n)) = rDelta S := by
  funext i j; exact map_rDelta f i j

private theorem actMat_mapMat (E : GaloisExt) {n : Nat} (σ : E.G)
    (A : Fin n -> Fin n -> E.k.α) :
    actMat E σ (mapMat E.iota A) = mapMat E.iota A := by
  funext i j; exact E.act_iota σ (A i j)

private theorem mat_cancel_right {R : CommRingData} {n : Nat}
    {A Ainv : Fin n -> Fin n -> R.α} (hinv : IsInvMat R A Ainv)
    (v : Fin n -> R.α) (k : Fin n) :
    rSum R n (fun p => R.mul (rSum R n (fun q => R.mul (v q) (A q p))) (Ainv p k)) = v k := by
  trans rSum R n (fun q => R.mul (v q) (matMul R A Ainv q k))
  · trans rSum R n (fun p => rSum R n (fun q => R.mul (R.mul (v q) (A q p)) (Ainv p k)))
    · apply rSum_congr; intro p; exact rSum_mul_right R n (Ainv p k) _
    · rw [rSum_comm]; apply rSum_congr; intro q
      dsimp only [matMul]; rw [rSum_mul_left]
      apply rSum_congr; intro p; exact R.mul_assoc _ _ _
  · rw [hinv.1]; exact rSum_delta_right R k v

private theorem mat_cancel_left {R : CommRingData} {n : Nat}
    {A Ainv : Fin n -> Fin n -> R.α} (hinv : IsInvMat R A Ainv)
    (v : Fin n -> R.α) (i : Fin n) :
    rSum R n (fun p => R.mul (Ainv i p) (rSum R n (fun q => R.mul (A p q) (v q)))) = v i := by
  trans rSum R n (fun q => R.mul (matMul R Ainv A i q) (v q))
  · trans rSum R n (fun p => rSum R n (fun q => R.mul (Ainv i p) (R.mul (A p q) (v q))))
    · apply rSum_congr; intro p; exact rSum_mul_left R n (Ainv i p) _
    · rw [rSum_comm]; apply rSum_congr; intro q
      dsimp only [matMul]; rw [rSum_mul_right]
      apply rSum_congr; intro p; exact (R.mul_assoc _ _ _).symm
  · rw [hinv.2]; exact rSum_delta_left R i v

-- Injectivity of right-multiplication by an invertible matrix P on vectors and 2-tensors.
private theorem vec_eq_of_mul_right {R : CommRingData} {n : Nat}
    {P Pinv : Fin n -> Fin n -> R.α} (hP : IsInvMat R P Pinv)
    {v w : Fin n -> R.α}
    (h : ∀ q, rSum R n (fun p => R.mul (v p) (P p q)) = rSum R n (fun p => R.mul (w p) (P p q))) :
    ∀ k, v k = w k := by
  intro k
  rw [← mat_cancel_right hP v k, ← mat_cancel_right hP w k]
  apply rSum_congr; intro q; rw [h q]

private theorem mat2_eq_of_mul_right {R : CommRingData} {n : Nat}
    {P Pinv : Fin n -> Fin n -> R.α} (hP : IsInvMat R P Pinv)
    {f g : Fin n -> Fin n -> R.α}
    (h : ∀ x y,
      rSum R n (fun a => rSum R n (fun b => R.mul (R.mul (f a b) (P a x)) (P b y))) =
      rSum R n (fun a => rSum R n (fun b => R.mul (R.mul (g a b) (P a x)) (P b y)))) :
    ∀ a b, f a b = g a b := by
  have h1 : ∀ x b, rSum R n (fun a => R.mul (f a b) (P a x)) =
                   rSum R n (fun a => R.mul (g a b) (P a x)) := by
    intro x
    apply vec_eq_of_mul_right hP
    intro y
    trans rSum R n (fun a => rSum R n (fun b => R.mul (R.mul (f a b) (P a x)) (P b y)))
    · trans rSum R n (fun b => rSum R n (fun a => R.mul (R.mul (f a b) (P a x)) (P b y)))
      · apply rSum_congr; intro b; exact rSum_mul_right R n (P b y) _
      · exact rSum_comm R n n _
    · rw [h x y, rSum_comm]; apply rSum_congr; intro b; exact (rSum_mul_right R n (P b y) _).symm
  intro a b
  exact vec_eq_of_mul_right hP (fun x => h1 x b) a

-- ============================================================================
-- Section 3: Base change and Hopf isomorphism algebra
-- ============================================================================

private def baseChange {R S : CommRingData} {n : Nat}
    (f : RingHomData R S) (H : FreeHopfAlg R n) : FreeHopfAlg S n where
  m := fun i j k => f.toFun (H.m i j k)
  u := fun i => f.toFun (H.u i)
  c := fun i a b => f.toFun (H.c i a b)
  eps := fun i => f.toFun (H.eps i)
  S := fun i j => f.toFun (H.S i j)
  assoc := fun i j k l => by
    have h := congrArg f.toFun (H.assoc i j k l)
    rw [map_rSum, map_rSum] at h
    simpa only [f.map_mul] using h
  left_unit := fun j k => by
    have h := congrArg f.toFun (H.left_unit j k)
    rw [map_rSum, map_rDelta] at h
    simpa only [f.map_mul] using h
  right_unit := fun i k => by
    have h := congrArg f.toFun (H.right_unit i k)
    rw [map_rSum, map_rDelta] at h
    simpa only [f.map_mul] using h
  coassoc := fun i j k l => by
    have h := congrArg f.toFun (H.coassoc i j k l)
    rw [map_rSum, map_rSum] at h
    simpa only [f.map_mul] using h
  left_counit := fun i k => by
    have h := congrArg f.toFun (H.left_counit i k)
    rw [map_rSum, map_rDelta] at h
    simpa only [f.map_mul] using h
  right_counit := fun i j => by
    have h := congrArg f.toFun (H.right_counit i j)
    rw [map_rSum, map_rDelta] at h
    simpa only [f.map_mul] using h
  bialg_mul := fun i j a b => by
    have h := congrArg f.toFun (H.bialg_mul i j a b)
    simp only [map_rSum, f.map_mul] at h
    exact h
  bialg_unit := fun a b => by
    have h := congrArg f.toFun (H.bialg_unit a b)
    rw [map_rSum, f.map_mul] at h
    simpa only [f.map_mul] using h
  bialg_eps_mul := fun i j => by
    have h := congrArg f.toFun (H.bialg_eps_mul i j)
    rw [map_rSum, f.map_mul] at h
    simpa only [f.map_mul] using h
  bialg_eps_unit := by
    have h := congrArg f.toFun H.bialg_eps_unit
    rw [map_rSum, f.map_one] at h
    simpa only [f.map_mul] using h
  antipode_left := fun i k => by
    have h := congrArg f.toFun (H.antipode_left i k)
    simp only [map_rSum, f.map_mul] at h
    exact h
  antipode_right := fun i k => by
    have h := congrArg f.toFun (H.antipode_right i k)
    simp only [map_rSum, f.map_mul] at h
    exact h

private theorem isBaseChange_baseChange {R S : CommRingData} {n : Nat}
    (f : RingHomData R S) (H : FreeHopfAlg R n) :
    IsBaseChange f H (baseChange f H) :=
  ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

private theorem isHopfIso_refl {R : CommRingData} {n : Nat} (H : FreeHopfAlg R n) :
    IsHopfIso H H (rDelta R) (rDelta R) := by
  refine ⟨isInvMat_refl R n, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j k
    rw [rSum_delta_right]
    trans rSum R n (fun a => R.mul (rDelta R i a) (H.m a j k))
    · exact (rSum_delta_left R i (fun a => H.m a j k)).symm
    · apply rSum_congr; intro a
      trans rSum R n (fun b => R.mul (rDelta R j b) (R.mul (rDelta R i a) (H.m a b k)))
      · exact (rSum_delta_left R j (fun b => R.mul (rDelta R i a) (H.m a b k))).symm
      · apply rSum_congr; intro b
        rw [← R.mul_assoc, R.mul_comm (rDelta R j b) (rDelta R i a)]
  · intro k; exact rSum_delta_right R k H.u
  · intro i a b
    rw [rSum_delta_left]
    trans rSum R n (fun x => R.mul (H.c i x b) (rDelta R x a))
    · apply rSum_congr; intro x
      exact rSum_delta_right R b (fun y => R.mul (H.c i x y) (rDelta R x a))
    · exact rSum_delta_right R a (fun x => H.c i x b)
  · intro i; exact rSum_delta_left R i H.eps
  · intro i k; rw [rSum_delta_right, rSum_delta_left]

private theorem isHopfIso_comp {R : CommRingData} {n : Nat}
    {H1 H2 H3 : FreeHopfAlg R n}
    {A Ainv B Binv : Fin n -> Fin n -> R.α}
    (hA : IsHopfIso H1 H2 A Ainv) (hB : IsHopfIso H2 H3 B Binv) :
    IsHopfIso H1 H3 (matMul R A B) (matMul R Binv Ainv) := by
  rcases hA with ⟨hAinv, hAm, hAu, hAc, hAeps, hAS⟩
  rcases hB with ⟨hBinv, hBm, hBu, hBc, hBeps, hBS⟩
  refine ⟨isInvMat_comp hAinv hBinv, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j k
    dsimp only [matMul]
    trans rSum R n (fun q => R.mul (rSum R n (fun p => R.mul (H1.m i j p) (A p q))) (B q k))
    · trans rSum R n (fun p => rSum R n (fun q => R.mul (H1.m i j p) (R.mul (A p q) (B q k))))
      · apply rSum_congr; intro p; exact rSum_mul_left R n (H1.m i j p) _
      · rw [rSum_comm]; apply rSum_congr; intro q
        rw [rSum_mul_right]; apply rSum_congr; intro p; exact (R.mul_assoc _ _ _).symm
    · trans rSum R n (fun q => R.mul (rSum R n (fun a => rSum R n (fun b =>
          R.mul (R.mul (A i a) (A j b)) (H2.m a b q)))) (B q k))
      · apply rSum_congr; intro q; rw [hAm]
      · trans rSum R n (fun a => rSum R n (fun b => R.mul (R.mul (A i a) (A j b))
            (rSum R n (fun q => R.mul (H2.m a b q) (B q k)))))
        · trans rSum R n (fun q => rSum R n (fun a => rSum R n (fun b =>
              R.mul (R.mul (R.mul (A i a) (A j b)) (H2.m a b q)) (B q k))))
          · apply rSum_congr; intro q
            rw [rSum_mul_right]; apply rSum_congr; intro a; rw [rSum_mul_right]
          · rw [rSum_comm]; apply rSum_congr; intro a
            rw [rSum_comm]; apply rSum_congr; intro b
            rw [rSum_mul_left]; apply rSum_congr; intro q; exact R.mul_assoc _ _ _
        · trans rSum R n (fun a => rSum R n (fun b => R.mul (R.mul (A i a) (A j b))
              (rSum R n (fun x => rSum R n (fun y => R.mul (R.mul (B a x) (B b y)) (H3.m x y k))))))
          · apply rSum_congr; intro a; apply rSum_congr; intro b; rw [hBm]
          · trans rSum R n (fun a => rSum R n (fun b => rSum R n (fun x => rSum R n (fun y =>
                R.mul (R.mul (R.mul (A i a) (B a x)) (R.mul (A j b) (B b y))) (H3.m x y k)))))
            · apply rSum_congr; intro a; apply rSum_congr; intro b
              rw [rSum_mul_left]; apply rSum_congr; intro x
              rw [rSum_mul_left]; apply rSum_congr; intro y
              rw [← R.mul_assoc, mul_four_swap]
            · trans rSum R n (fun a => rSum R n (fun x => rSum R n (fun b => rSum R n (fun y =>
                  R.mul (R.mul (R.mul (A i a) (B a x)) (R.mul (A j b) (B b y))) (H3.m x y k)))))
              · apply rSum_congr; intro a; exact rSum_comm R n n _
              · rw [rSum_comm]; apply rSum_congr; intro x
                trans rSum R n (fun a => rSum R n (fun y => rSum R n (fun b =>
                    R.mul (R.mul (R.mul (A i a) (B a x)) (R.mul (A j b) (B b y))) (H3.m x y k))))
                · apply rSum_congr; intro a; exact rSum_comm R n n _
                · rw [rSum_comm]; apply rSum_congr; intro y
                  rw [rSum_mul_right, rSum_mul_right]
                  apply rSum_congr; intro a
                  rw [rSum_mul_left, rSum_mul_right]
  · intro k
    dsimp only [matMul]
    trans rSum R n (fun j => R.mul (rSum R n (fun i => R.mul (H1.u i) (A i j))) (B j k))
    · trans rSum R n (fun i => rSum R n (fun j => R.mul (H1.u i) (R.mul (A i j) (B j k))))
      · apply rSum_congr; intro i; exact rSum_mul_left R n (H1.u i) _
      · rw [rSum_comm]; apply rSum_congr; intro j
        rw [rSum_mul_right]; apply rSum_congr; intro i; exact (R.mul_assoc _ _ _).symm
    · trans rSum R n (fun j => R.mul (H2.u j) (B j k))
      · apply rSum_congr; intro j; rw [hAu]
      · exact hBu k
  · intro i a b
    dsimp only [matMul]
    trans rSum R n (fun u => rSum R n (fun v => R.mul (R.mul
          (rSum R n (fun x => rSum R n (fun y => R.mul (R.mul (H1.c i x y) (A x u)) (A y v))))
          (B u a)) (B v b)))
    · trans rSum R n (fun x => rSum R n (fun y => rSum R n (fun u => rSum R n (fun v =>
          R.mul (R.mul (R.mul (R.mul (H1.c i x y) (A x u)) (A y v)) (B u a)) (B v b)))))
      · apply rSum_congr; intro x; apply rSum_congr; intro y
        rw [rSum_mul_left]
        trans rSum R n (fun v => rSum R n (fun u =>
            R.mul (R.mul (R.mul (R.mul (H1.c i x y) (A x u)) (A y v)) (B u a)) (B v b)))
        · apply rSum_congr; intro v
          rw [rSum_mul_left, rSum_mul_right]; apply rSum_congr; intro u
          simp only [R.mul_assoc]
          congr 1; congr 1; rw [← R.mul_assoc (B u a), R.mul_comm (B u a) (A y v), R.mul_assoc]
        · exact rSum_comm R n n _
      · trans rSum R n (fun x => rSum R n (fun u => rSum R n (fun y => rSum R n (fun v =>
            R.mul (R.mul (R.mul (R.mul (H1.c i x y) (A x u)) (A y v)) (B u a)) (B v b)))))
        · apply rSum_congr; intro x; exact rSum_comm R n n _
        · rw [rSum_comm]; apply rSum_congr; intro u
          trans rSum R n (fun x => rSum R n (fun v => rSum R n (fun y =>
              R.mul (R.mul (R.mul (R.mul (H1.c i x y) (A x u)) (A y v)) (B u a)) (B v b))))
          · apply rSum_congr; intro x; exact rSum_comm R n n _
          · rw [rSum_comm]; apply rSum_congr; intro v
            rw [rSum_mul_right, rSum_mul_right]
            apply rSum_congr; intro x
            rw [rSum_mul_right, rSum_mul_right]
    · trans rSum R n (fun u => rSum R n (fun v => R.mul (R.mul
            (rSum R n (fun q => R.mul (A i q) (H2.c q u v))) (B u a)) (B v b)))
      · apply rSum_congr; intro u; apply rSum_congr; intro v; rw [hAc]
      · trans rSum R n (fun q => R.mul (A i q) (rSum R n (fun u => rSum R n (fun v =>
            R.mul (R.mul (H2.c q u v) (B u a)) (B v b)))))
        · trans rSum R n (fun u => rSum R n (fun v => rSum R n (fun q =>
              R.mul (A i q) (R.mul (R.mul (H2.c q u v) (B u a)) (B v b)))))
          · apply rSum_congr; intro u; apply rSum_congr; intro v
            rw [rSum_mul_right, rSum_mul_right]; apply rSum_congr; intro q
            rw [R.mul_assoc, R.mul_assoc, ← R.mul_assoc (H2.c q u v)]
          · trans rSum R n (fun u => rSum R n (fun q => rSum R n (fun v =>
                R.mul (A i q) (R.mul (R.mul (H2.c q u v) (B u a)) (B v b)))))
            · apply rSum_congr; intro u; exact rSum_comm R n n _
            · rw [rSum_comm]; apply rSum_congr; intro q
              rw [rSum_mul_left]; apply rSum_congr; intro u; rw [rSum_mul_left]
        · trans rSum R n (fun q => R.mul (A i q) (rSum R n (fun p => R.mul (B q p) (H3.c p a b))))
          · apply rSum_congr; intro q; rw [hBc]
          · trans rSum R n (fun q => rSum R n (fun p => R.mul (R.mul (A i q) (B q p)) (H3.c p a b)))
            · apply rSum_congr; intro q; rw [rSum_mul_left]; apply rSum_congr; intro p
              exact (R.mul_assoc _ _ _).symm
            · rw [rSum_comm]; apply rSum_congr; intro p; exact (rSum_mul_right R n (H3.c p a b) _).symm
  · intro i
    dsimp only [matMul]
    trans rSum R n (fun q => R.mul (A i q) (rSum R n (fun j => R.mul (B q j) (H3.eps j))))
    · trans rSum R n (fun j => rSum R n (fun q => R.mul (R.mul (A i q) (B q j)) (H3.eps j)))
      · apply rSum_congr; intro j; exact rSum_mul_right R n (H3.eps j) _
      · rw [rSum_comm]; apply rSum_congr; intro q
        rw [rSum_mul_left]; apply rSum_congr; intro j; exact R.mul_assoc _ _ _
    · trans rSum R n (fun q => R.mul (A i q) (H2.eps q))
      · apply rSum_congr; intro q; rw [hBeps]
      · exact hAeps i
  · intro i k
    dsimp only [matMul]
    trans rSum R n (fun q => R.mul (rSum R n (fun p => R.mul (H1.S i p) (A p q))) (B q k))
    · trans rSum R n (fun p => rSum R n (fun q => R.mul (H1.S i p) (R.mul (A p q) (B q k))))
      · apply rSum_congr; intro p; exact rSum_mul_left R n (H1.S i p) _
      · rw [rSum_comm]; apply rSum_congr; intro q
        rw [rSum_mul_right]; apply rSum_congr; intro p; exact (R.mul_assoc _ _ _).symm
    · trans rSum R n (fun q => R.mul (rSum R n (fun a => R.mul (A i a) (H2.S a q))) (B q k))
      · apply rSum_congr; intro q; rw [hAS]
      · trans rSum R n (fun a => R.mul (A i a) (rSum R n (fun q => R.mul (H2.S a q) (B q k))))
        · trans rSum R n (fun q => rSum R n (fun a => R.mul (R.mul (A i a) (H2.S a q)) (B q k)))
          · apply rSum_congr; intro q; exact rSum_mul_right R n (B q k) _
          · rw [rSum_comm]; apply rSum_congr; intro a
            rw [rSum_mul_left]; apply rSum_congr; intro q; exact R.mul_assoc _ _ _
        · trans rSum R n (fun a => R.mul (A i a) (rSum R n (fun p => R.mul (B a p) (H3.S p k))))
          · apply rSum_congr; intro a; rw [hBS]
          · trans rSum R n (fun a => rSum R n (fun p => R.mul (R.mul (A i a) (B a p)) (H3.S p k)))
            · apply rSum_congr; intro a; rw [rSum_mul_left]; apply rSum_congr; intro p
              exact (R.mul_assoc _ _ _).symm
            · rw [rSum_comm]; apply rSum_congr; intro p; exact (rSum_mul_right R n (H3.S p k) _).symm

private theorem isHopfIso_symm {R : CommRingData} {n : Nat}
    {H1 H2 : FreeHopfAlg R n} {A Ainv : Fin n -> Fin n -> R.α}
    (h : IsHopfIso H1 H2 A Ainv) : IsHopfIso H2 H1 Ainv A := by
  rcases h with ⟨hinv, hm, hu, hc, heps, hS⟩
  refine ⟨isInvMat_symm hinv, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    apply vec_eq_of_mul_right hinv
    intro r
    rw [mat_cancel_right (isInvMat_symm hinv) (H2.m i j) r]
    symm
    trans rSum R n (fun a => rSum R n (fun b =>
        R.mul (R.mul (Ainv i a) (Ainv j b))
          (rSum R n (fun p => R.mul (H1.m a b p) (A p r)))))
    · trans rSum R n (fun p => rSum R n (fun a => rSum R n (fun b =>
          R.mul (R.mul (R.mul (Ainv i a) (Ainv j b)) (H1.m a b p)) (A p r))))
      · apply rSum_congr; intro p
        rw [rSum_mul_right]; apply rSum_congr; intro a; exact rSum_mul_right R n (A p r) _
      · rw [rSum_comm]; apply rSum_congr; intro a
        rw [rSum_comm]; apply rSum_congr; intro b
        rw [rSum_mul_left]; apply rSum_congr; intro p; exact R.mul_assoc _ _ _
    · trans rSum R n (fun a => rSum R n (fun b => R.mul (R.mul (Ainv i a) (Ainv j b))
          (rSum R n (fun x => rSum R n (fun y => R.mul (R.mul (A a x) (A b y)) (H2.m x y r))))))
      · apply rSum_congr; intro a; apply rSum_congr; intro b; rw [hm]
      · trans rSum R n (fun x => rSum R n (fun y =>
            R.mul (R.mul (matMul R Ainv A i x) (matMul R Ainv A j y)) (H2.m x y r)))
        · trans rSum R n (fun a => rSum R n (fun b => rSum R n (fun x => rSum R n (fun y =>
              R.mul (R.mul (R.mul (Ainv i a) (A a x)) (R.mul (Ainv j b) (A b y))) (H2.m x y r)))))
          · apply rSum_congr; intro a; apply rSum_congr; intro b
            rw [rSum_mul_left]; apply rSum_congr; intro x
            rw [rSum_mul_left]; apply rSum_congr; intro y
            rw [← R.mul_assoc, mul_four_swap]
          · trans rSum R n (fun a => rSum R n (fun x => rSum R n (fun b => rSum R n (fun y =>
                R.mul (R.mul (R.mul (Ainv i a) (A a x)) (R.mul (Ainv j b) (A b y))) (H2.m x y r)))))
            · apply rSum_congr; intro a; exact rSum_comm R n n _
            · rw [rSum_comm]; apply rSum_congr; intro x
              trans rSum R n (fun a => rSum R n (fun y => rSum R n (fun b =>
                  R.mul (R.mul (R.mul (Ainv i a) (A a x)) (R.mul (Ainv j b) (A b y))) (H2.m x y r))))
              · apply rSum_congr; intro a; exact rSum_comm R n n _
              · rw [rSum_comm]; apply rSum_congr; intro y
                dsimp only [matMul]
                rw [rSum_mul_right, rSum_mul_right]; apply rSum_congr; intro a
                rw [rSum_mul_left, rSum_mul_right]
        · rw [hinv.2]
          trans rSum R n (fun x => R.mul (rDelta R i x) (rSum R n (fun y => R.mul (rDelta R j y) (H2.m x y r))))
          · apply rSum_congr; intro x; rw [rSum_mul_left]; apply rSum_congr; intro y; exact R.mul_assoc _ _ _
          · rw [rSum_delta_left, rSum_delta_left]
  · intro k
    have h1 : rSum R n (fun p => R.mul (H2.u p) (Ainv p k)) =
              rSum R n (fun p => R.mul (rSum R n (fun i => R.mul (H1.u i) (A i p))) (Ainv p k)) := by
      apply rSum_congr; intro p; rw [hu]
    rw [h1, mat_cancel_right hinv H1.u k]
  · intro i
    apply mat2_eq_of_mul_right hinv
    intro u v
    -- Push LHS forward by P = A on both tensor legs: collapses Ainv * A = delta!
    have hLHS : rSum R n (fun a => rSum R n (fun b =>
        R.mul (R.mul (rSum R n (fun x => rSum R n (fun y =>
          R.mul (R.mul (H2.c i x y) (Ainv x a)) (Ainv y b)))) (A a u)) (A b v))) = H2.c i u v := by
      trans rSum R n (fun x => rSum R n (fun y =>
          R.mul (R.mul (H2.c i x y) (matMul R Ainv A x u)) (matMul R Ainv A y v)))
      · trans rSum R n (fun a => rSum R n (fun b => rSum R n (fun x => rSum R n (fun y =>
            R.mul (R.mul (H2.c i x y) (R.mul (Ainv x a) (A a u))) (R.mul (Ainv y b) (A b v))))))
        · apply rSum_congr; intro a; apply rSum_congr; intro b
          rw [rSum_mul_right, rSum_mul_right]; apply rSum_congr; intro x
          rw [rSum_mul_right, rSum_mul_right]; apply rSum_congr; intro y
          rw [R.mul_assoc (R.mul (H2.c i x y) (Ainv x a)) (Ainv y b) (A a u),
              R.mul_comm (Ainv y b) (A a u), ← R.mul_assoc,
              R.mul_assoc (R.mul (R.mul (H2.c i x y) (Ainv x a)) (A a u)) (Ainv y b) (A b v),
              R.mul_assoc (H2.c i x y) (Ainv x a) (A a u)]
        · trans rSum R n (fun a => rSum R n (fun x => rSum R n (fun b => rSum R n (fun y =>
              R.mul (R.mul (H2.c i x y) (R.mul (Ainv x a) (A a u))) (R.mul (Ainv y b) (A b v))))))
          · apply rSum_congr; intro a; exact rSum_comm R n n _
          · rw [rSum_comm]; apply rSum_congr; intro x
            trans rSum R n (fun a => rSum R n (fun y => rSum R n (fun b =>
                R.mul (R.mul (H2.c i x y) (R.mul (Ainv x a) (A a u))) (R.mul (Ainv y b) (A b v)))))
            · apply rSum_congr; intro a; exact rSum_comm R n n _
            · rw [rSum_comm]; apply rSum_congr; intro y
              dsimp only [matMul]
              trans rSum R n (fun a => R.mul (R.mul (H2.c i x y) (R.mul (Ainv x a) (A a u))) (rSum R n (fun b => R.mul (Ainv y b) (A b v))))
              · apply rSum_congr; intro a; exact (rSum_mul_left R n _ _).symm
              · rw [← rSum_mul_right, ← rSum_mul_left]
      · rw [hinv.2]
        trans rSum R n (fun x => R.mul (H2.c i x v) (rDelta R x u))
        · apply rSum_congr; intro x
          exact rSum_delta_right R v (fun y => R.mul (H2.c i x y) (rDelta R x u))
        · exact rSum_delta_right R u (fun x => H2.c i x v)
    rw [hLHS]
    symm
    trans rSum R n (fun p => R.mul (Ainv i p) (rSum R n (fun a => rSum R n (fun b =>
        R.mul (R.mul (H1.c p a b) (A a u)) (A b v)))))
    · trans rSum R n (fun a => rSum R n (fun b => rSum R n (fun p =>
          R.mul (Ainv i p) (R.mul (R.mul (H1.c p a b) (A a u)) (A b v)))))
      · apply rSum_congr; intro a; apply rSum_congr; intro b
        rw [rSum_mul_right, rSum_mul_right]; apply rSum_congr; intro p
        rw [R.mul_assoc, R.mul_assoc, ← R.mul_assoc (H1.c p a b)]
      · trans rSum R n (fun a => rSum R n (fun p => rSum R n (fun b =>
            R.mul (Ainv i p) (R.mul (R.mul (H1.c p a b) (A a u)) (A b v)))))
        · apply rSum_congr; intro a; exact rSum_comm R n n _
        · rw [rSum_comm]; apply rSum_congr; intro p
          rw [rSum_mul_left]; apply rSum_congr; intro a; exact (rSum_mul_left R n _ _).symm
    · trans rSum R n (fun p => R.mul (Ainv i p) (rSum R n (fun q => R.mul (A p q) (H2.c q u v))))
      · apply rSum_congr; intro p; rw [hc]
      · exact mat_cancel_left hinv (fun q => H2.c q u v) i
  · intro i
    have h1 : rSum R n (fun j => R.mul (Ainv i j) (H1.eps j)) =
              rSum R n (fun j => R.mul (Ainv i j) (rSum R n (fun q => R.mul (A j q) (H2.eps q)))) := by
      apply rSum_congr; intro j; rw [heps]
    rw [h1, mat_cancel_left hinv H2.eps i]
  · intro i
    apply vec_eq_of_mul_right hinv
    intro r
    rw [mat_cancel_right (isInvMat_symm hinv) (H2.S i) r]
    symm
    trans rSum R n (fun a => R.mul (Ainv i a) (rSum R n (fun p => R.mul (H1.S a p) (A p r))))
    · trans rSum R n (fun p => rSum R n (fun a => R.mul (R.mul (Ainv i a) (H1.S a p)) (A p r)))
      · apply rSum_congr; intro p; exact rSum_mul_right R n (A p r) _
      · rw [rSum_comm]; apply rSum_congr; intro a
        rw [rSum_mul_left]; apply rSum_congr; intro p; exact R.mul_assoc _ _ _
    · trans rSum R n (fun a => R.mul (Ainv i a) (rSum R n (fun b => R.mul (A a b) (H2.S b r))))
      · apply rSum_congr; intro a; rw [hS]
      · exact mat_cancel_left hinv (fun b => H2.S b r) i

private theorem isHopfIso_act (E : GaloisExt) {n : Nat}
    {H1 H2 : FreeHopfAlg E.k n} {HL1 HL2 : FreeHopfAlg E.L n}
    (h1 : IsBaseChange E.iota H1 HL1) (h2 : IsBaseChange E.iota H2 HL2)
    {A Ainv : Fin n -> Fin n -> E.L.α}
    (h : IsHopfIso HL1 HL2 A Ainv) (σ : E.G) :
    IsHopfIso HL1 HL2 (actMat E σ A) (actMat E σ Ainv) := by
  rcases h with ⟨hinv, hm, hu, hc, heps, hS⟩
  refine ⟨actMat_isInv E σ hinv, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j k
    have h0 := congrArg (E.act σ) (hm i j k)
    simp only [act_rSum, E.act_mul_ring] at h0
    simpa only [h1.1, h2.1, E.act_iota, actMat] using h0
  · intro k
    have h0 := congrArg (E.act σ) (hu k)
    simp only [act_rSum, E.act_mul_ring] at h0
    simpa only [h1.2.1, h2.2.1, E.act_iota, actMat] using h0
  · intro i a b
    have h0 := congrArg (E.act σ) (hc i a b)
    simp only [act_rSum, E.act_mul_ring] at h0
    simpa only [h1.2.2.1, h2.2.2.1, E.act_iota, actMat] using h0
  · intro i
    have h0 := congrArg (E.act σ) (heps i)
    simp only [act_rSum, E.act_mul_ring] at h0
    simpa only [h1.2.2.2.1, h2.2.2.2.1, E.act_iota, actMat] using h0
  · intro i k
    have h0 := congrArg (E.act σ) (hS i k)
    simp only [act_rSum, E.act_mul_ring] at h0
    simpa only [h1.2.2.2.2, h2.2.2.2.2, E.act_iota, actMat] using h0

private theorem isHopfIso_baseChange (E : GaloisExt) {n : Nat}
    {H1 H2 : FreeHopfAlg E.k n} {HL1 HL2 : FreeHopfAlg E.L n}
    (h1 : IsBaseChange E.iota H1 HL1) (h2 : IsBaseChange E.iota H2 HL2)
    {A Ainv : Fin n -> Fin n -> E.k.α} (h : IsHopfIso H1 H2 A Ainv) :
    IsHopfIso HL1 HL2 (mapMat E.iota A) (mapMat E.iota Ainv) := by
  rcases h with ⟨hinv, hm, hu, hc, heps, hS⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← mapMat_matMul, hinv.1, mapMat_delta]
  · rw [← mapMat_matMul, hinv.2, mapMat_delta]
  · intro i j k
    have h0 := congrArg E.iota.toFun (hm i j k)
    simp only [map_rSum, E.iota.map_mul] at h0
    simpa only [h1.1, h2.1, mapMat] using h0
  · intro k
    have h0 := congrArg E.iota.toFun (hu k)
    simp only [map_rSum, E.iota.map_mul] at h0
    simpa only [h1.2.1, h2.2.1, mapMat] using h0
  · intro i a b
    have h0 := congrArg E.iota.toFun (hc i a b)
    simp only [map_rSum, E.iota.map_mul] at h0
    simpa only [h1.2.2.1, h2.2.2.1, mapMat] using h0
  · intro i
    have h0 := congrArg E.iota.toFun (heps i)
    simp only [map_rSum, E.iota.map_mul] at h0
    simpa only [h1.2.2.2.1, h2.2.2.2.1, mapMat] using h0
  · intro i k
    have h0 := congrArg E.iota.toFun (hS i k)
    simp only [map_rSum, E.iota.map_mul] at h0
    simpa only [h1.2.2.2.2, h2.2.2.2.2, mapMat] using h0

private def isHopfIso_descend (E : GaloisExt) {n : Nat}
    {H1 H2 : FreeHopfAlg E.k n} {HL1 HL2 : FreeHopfAlg E.L n}
    (h1 : IsBaseChange E.iota H1 HL1) (h2 : IsBaseChange E.iota H2 HL2)
    {A Ainv : Fin n -> Fin n -> E.L.α}
    (h : IsHopfIso HL1 HL2 A Ainv)
    (hA : ∀ σ, actMat E σ A = A) (hAinv : ∀ σ, actMat E σ Ainv = Ainv) :
    HopfIso H1 H2 := by
  let Ak : Fin n -> Fin n -> E.k.α := fun i j =>
    E.retract (A i j) (fun σ => congrFun (congrFun (hA σ) i) j)
  let Ainvk : Fin n -> Fin n -> E.k.α := fun i j =>
    E.retract (Ainv i j) (fun σ => congrFun (congrFun (hAinv σ) i) j)
  have hAk : mapMat E.iota Ak = A := by
    funext i j; exact E.iota_retract _ _
  have hAinvk : mapMat E.iota Ainvk = Ainv := by
    funext i j; exact E.iota_retract _ _
  rcases h with ⟨hinv, hm, hu, hc, heps, hS⟩
  refine ⟨Ak, Ainvk, ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
  · funext i j; apply E.iota_inj
    have := congrFun (congrFun hinv.1 i) j
    rw [← hAk, ← hAinvk, ← mapMat_matMul, ← mapMat_delta (f := E.iota)] at this
    exact this
  · funext i j; apply E.iota_inj
    have := congrFun (congrFun hinv.2 i) j
    rw [← hAk, ← hAinvk, ← mapMat_matMul, ← mapMat_delta (f := E.iota)] at this
    exact this
  · intro i j k; apply E.iota_inj
    have h0 := hm i j k
    simp only [map_rSum, E.iota.map_mul]
    have hAk' : ∀ x y, E.iota.toFun (Ak x y) = A x y := fun x y => congrFun (congrFun hAk x) y
    simpa only [hAk', h1.1, h2.1] using h0
  · intro k; apply E.iota_inj
    have h0 := hu k
    simp only [map_rSum, E.iota.map_mul]
    have hAk' : ∀ x y, E.iota.toFun (Ak x y) = A x y := fun x y => congrFun (congrFun hAk x) y
    simpa only [hAk', h1.2.1, h2.2.1] using h0
  · intro i a b; apply E.iota_inj
    have h0 := hc i a b
    simp only [map_rSum, E.iota.map_mul]
    have hAk' : ∀ x y, E.iota.toFun (Ak x y) = A x y := fun x y => congrFun (congrFun hAk x) y
    simpa only [hAk', h1.2.2.1, h2.2.2.1] using h0
  · intro i; apply E.iota_inj
    have h0 := heps i
    simp only [map_rSum, E.iota.map_mul]
    have hAk' : ∀ x y, E.iota.toFun (Ak x y) = A x y := fun x y => congrFun (congrFun hAk x) y
    simpa only [hAk', h1.2.2.2.1, h2.2.2.2.1] using h0
  · intro i k; apply E.iota_inj
    have h0 := hS i k
    simp only [map_rSum, E.iota.map_mul]
    have hAk' : ∀ x y, E.iota.toFun (Ak x y) = A x y := fun x y => congrFun (congrFun hAk x) y
    simpa only [hAk', h1.2.2.2.2, h2.2.2.2.2] using h0

-- ============================================================================
-- Section 4: Part 1 — General Galois descent classification
-- ============================================================================

private theorem formCocycle_isCocycle1 (E : GaloisExt) {n : Nat}
    {H0 : FreeHopfAlg E.k n} {HL0 : FreeHopfAlg E.L n}
    (hBC0 : IsBaseChange E.iota H0 HL0) (F : HopfForm E HL0) :
    IsCocycle1 E HL0 (formCocycleMat E F) (formCocycleInv E F) := by
  constructor
  · intro σ
    have hσ := isHopfIso_act E F.isBC hBC0 F.triv.isIso σ
    exact isHopfIso_comp (isHopfIso_symm hσ) F.triv.isIso
  · intro σ τ
    dsimp only [formCocycleMat]
    rw [actMat_matMul, ← actMat_mul, matMul_assoc,
        ← matMul_assoc E.L (actMat E σ F.triv.mat) (actMat E σ F.triv.inv) F.triv.mat,
        ← actMat_matMul, F.triv.isIso.1.1, actMat_delta, matMul_delta_left]

private theorem cohom_refl (E : GaloisExt) {n : Nat} (HL0 : FreeHopfAlg E.L n)
    (c : E.G -> Fin n -> Fin n -> E.L.α) : Cohomologous E HL0 c c := by
  refine ⟨rDelta E.L, rDelta E.L, isHopfIso_refl HL0, fun σ => ?_⟩
  rw [actMat_delta, matMul_delta_left, matMul_delta_right]

private theorem cohom_symm (E : GaloisExt) {n : Nat} {HL0 : FreeHopfAlg E.L n}
    {c1 c2 : E.G -> Fin n -> Fin n -> E.L.α}
    (h : Cohomologous E HL0 c1 c2) : Cohomologous E HL0 c2 c1 := by
  rcases h with ⟨A, Ainv, hA, hEq⟩
  refine ⟨Ainv, A, isHopfIso_symm hA, fun σ => ?_⟩
  rw [hEq σ, matMul_assoc, matMul_assoc, hA.1.2, matMul_delta_right,
      ← matMul_assoc, ← actMat_matMul, hA.1.2, actMat_delta, matMul_delta_left]

private theorem cohom_trans (E : GaloisExt) {n : Nat} {HL0 : FreeHopfAlg E.L n}
    {c1 c2 c3 : E.G -> Fin n -> Fin n -> E.L.α}
    (h12 : Cohomologous E HL0 c1 c2) (h23 : Cohomologous E HL0 c2 c3) :
    Cohomologous E HL0 c1 c3 := by
  rcases h12 with ⟨A, Ainv, hA, hEq12⟩
  rcases h23 with ⟨B, Binv, hB, hEq23⟩
  refine ⟨matMul E.L B A, matMul E.L Ainv Binv, isHopfIso_comp hB hA, fun σ => ?_⟩
  rw [hEq23 σ, hEq12 σ, actMat_matMul]
  simp only [matMul_assoc]

-- Constructive Quot.exact for any equivalence relation using only propext and Quot.lift.
private theorem quot_cohom_exact (E : GaloisExt) {n : Nat} {HL0 : FreeHopfAlg E.L n}
    {c1 c2 : Cocycle1 E HL0}
    (h : Quot.mk (CocycleCohom (E := E) (HL0 := HL0)) c1 = Quot.mk _ c2) :
    Cohomologous E HL0 c1.val c2.val := by
  let f : H1 E HL0 -> Prop :=
    Quot.lift (fun c => Cohomologous E HL0 c1.val c.val)
      (fun _ _ hbc => propext ⟨fun h1b => cohom_trans E h1b hbc,
                               fun h1c => cohom_trans E h1c (cohom_symm E hbc)⟩)
  have hf : f (Quot.mk _ c1) = f (Quot.mk _ c2) := congrArg f h
  exact hf.mp (cohom_refl E HL0 c1.val)

private theorem formEquiv_implies_cohom (E : GaloisExt) {n : Nat}
    {HL0 : FreeHopfAlg E.L n}
    {F1 F2 : HopfForm E HL0} (h : FormEquiv F1 F2) :
    Cohomologous E HL0 (formCocycleMat E F1) (formCocycleMat E F2) := by
  rcases h with ⟨f⟩
  have fL := isHopfIso_baseChange E F2.isBC F1.isBC (isHopfIso_symm f.isIso)
  let A := matMul E.L (matMul E.L F2.triv.inv (mapMat E.iota f.inv)) F1.triv.mat
  let Ainv := matMul E.L F1.triv.inv (matMul E.L (mapMat E.iota f.mat) F2.triv.mat)
  have hA : IsHopfIso HL0 HL0 A Ainv :=
    isHopfIso_comp (isHopfIso_comp (isHopfIso_symm F2.triv.isIso) fL) F1.triv.isIso
  refine ⟨A, Ainv, hA, fun σ => ?_⟩
  dsimp only [formCocycleMat, A, Ainv]
  rw [actMat_matMul, actMat_matMul, actMat_mapMat]
  have h1 : matMul E.L (actMat E σ F1.triv.mat) (actMat E σ F1.triv.inv) = rDelta E.L := by
    rw [← actMat_matMul, F1.triv.isIso.1.1, actMat_delta]
  have h2 : matMul E.L (mapMat E.iota f.inv) (mapMat E.iota f.mat) = rDelta E.L := by
    rw [← mapMat_matMul, f.isIso.1.2, mapMat_delta]
  calc matMul E.L (actMat E σ F2.triv.inv) F2.triv.mat
      = matMul E.L (actMat E σ F2.triv.inv) (matMul E.L (rDelta E.L) F2.triv.mat) := by
          rw [matMul_delta_left]
    _ = matMul E.L (actMat E σ F2.triv.inv)
          (matMul E.L (matMul E.L (mapMat E.iota f.inv) (mapMat E.iota f.mat)) F2.triv.mat) := by
          rw [h2]
    _ = matMul E.L (actMat E σ F2.triv.inv)
          (matMul E.L (mapMat E.iota f.inv)
            (matMul E.L (rDelta E.L)
              (matMul E.L (rDelta E.L) (matMul E.L (mapMat E.iota f.mat) F2.triv.mat)))) := by
          rw [matMul_delta_left, matMul_delta_left, matMul_assoc]
    _ = matMul E.L (actMat E σ F2.triv.inv)
          (matMul E.L (mapMat E.iota f.inv)
            (matMul E.L (matMul E.L (actMat E σ F1.triv.mat) (actMat E σ F1.triv.inv))
              (matMul E.L (matMul E.L F1.triv.mat F1.triv.inv)
                (matMul E.L (mapMat E.iota f.mat) F2.triv.mat)))) := by
          rw [h1, F1.triv.isIso.1.1]
    _ = matMul E.L (matMul E.L (matMul E.L (matMul E.L (actMat E σ F2.triv.inv) (mapMat E.iota f.inv))
          (actMat E σ F1.triv.mat)) (matMul E.L (actMat E σ F1.triv.inv) F1.triv.mat))
          (matMul E.L F1.triv.inv (matMul E.L (mapMat E.iota f.mat) F2.triv.mat)) := by
          simp only [matMul_assoc]

private theorem cohom_implies_formEquiv (E : GaloisExt) {n : Nat}
    {HL0 : FreeHopfAlg E.L n}
    {F1 F2 : HopfForm E HL0}
    (h : Cohomologous E HL0 (formCocycleMat E F1) (formCocycleMat E F2)) :
    FormEquiv F1 F2 := by
  rcases h with ⟨A, Ainv, hA, hEq⟩
  let θ := matMul E.L (matMul E.L F1.triv.mat Ainv) F2.triv.inv
  let θinv := matMul E.L F2.triv.mat (matMul E.L A F1.triv.inv)
  have hθ : IsHopfIso F1.formL F2.formL θ θinv :=
    isHopfIso_comp (isHopfIso_comp F1.triv.isIso (isHopfIso_symm hA)) (isHopfIso_symm F2.triv.isIso)
  have hθ_inv : ∀ σ, actMat E σ θ = θ := by
    intro σ
    have h0 := hEq σ
    dsimp only [formCocycleMat] at h0
    have hL := congrArg (fun M => matMul E.L (matMul E.L (matMul E.L (actMat E σ F1.triv.mat) (actMat E σ Ainv)) M) F2.triv.inv) h0
    have hRHS : matMul E.L (matMul E.L (matMul E.L (actMat E σ F1.triv.mat) (actMat E σ Ainv))
        (matMul E.L (matMul E.L (actMat E σ A) (matMul E.L (actMat E σ F1.triv.inv) F1.triv.mat)) Ainv)) F2.triv.inv = θ := by
      have hAA : matMul E.L (actMat E σ Ainv) (actMat E σ A) = rDelta E.L := by
        rw [← actMat_matMul, hA.1.2, actMat_delta]
      have hFF : matMul E.L (actMat E σ F1.triv.mat) (actMat E σ F1.triv.inv) = rDelta E.L := by
        rw [← actMat_matMul, F1.triv.isIso.1.1, actMat_delta]
      dsimp only [θ]
      calc matMul E.L (matMul E.L (matMul E.L (actMat E σ F1.triv.mat) (actMat E σ Ainv))
            (matMul E.L (matMul E.L (actMat E σ A) (matMul E.L (actMat E σ F1.triv.inv) F1.triv.mat)) Ainv)) F2.triv.inv
          = matMul E.L (actMat E σ F1.triv.mat)
              (matMul E.L (matMul E.L (actMat E σ Ainv) (actMat E σ A))
                (matMul E.L (actMat E σ F1.triv.inv) (matMul E.L F1.triv.mat (matMul E.L Ainv F2.triv.inv)))) := by
              simp only [matMul_assoc]
        _ = matMul E.L (matMul E.L (actMat E σ F1.triv.mat) (actMat E σ F1.triv.inv))
              (matMul E.L F1.triv.mat (matMul E.L Ainv F2.triv.inv)) := by
              rw [hAA, matMul_delta_left, matMul_assoc]
        _ = matMul E.L (matMul E.L F1.triv.mat Ainv) F2.triv.inv := by
              rw [hFF, matMul_delta_left, matMul_assoc]
    have hLHS : matMul E.L (matMul E.L (matMul E.L (actMat E σ F1.triv.mat) (actMat E σ Ainv))
        (matMul E.L (actMat E σ F2.triv.inv) F2.triv.mat)) F2.triv.inv = actMat E σ θ := by
      dsimp only [θ]
      rw [actMat_matMul, actMat_matMul]
      calc matMul E.L (matMul E.L (matMul E.L (actMat E σ F1.triv.mat) (actMat E σ Ainv))
            (matMul E.L (actMat E σ F2.triv.inv) F2.triv.mat)) F2.triv.inv
          = matMul E.L (matMul E.L (actMat E σ F1.triv.mat) (actMat E σ Ainv))
              (matMul E.L (actMat E σ F2.triv.inv) (matMul E.L F2.triv.mat F2.triv.inv)) := by
              simp only [matMul_assoc]
        _ = matMul E.L (matMul E.L (actMat E σ F1.triv.mat) (actMat E σ Ainv)) (actMat E σ F2.triv.inv) := by
              rw [F2.triv.isIso.1.1, matMul_delta_right]
    rw [hLHS, hRHS] at hL
    exact hL
  have hθinv_inv : ∀ σ, actMat E σ θinv = θinv := by
    intro σ
    have h1 : matMul E.L θ (actMat E σ θinv) = rDelta E.L := by
      rw [← hθ_inv σ, ← actMat_matMul, hθ.1.1, actMat_delta]
    calc actMat E σ θinv
        = matMul E.L (rDelta E.L) (actMat E σ θinv) := (matMul_delta_left E.L _).symm
      _ = matMul E.L (matMul E.L θinv θ) (actMat E σ θinv) := by rw [hθ.1.2]
      _ = matMul E.L θinv (matMul E.L θ (actMat E σ θinv)) := matMul_assoc E.L _ _ _
      _ = θinv := by rw [h1, matMul_delta_right]
  exact ⟨isHopfIso_descend E F1.isBC F2.isBC hθ hθ_inv hθinv_inv⟩

-- ============================================================================
-- Section 5: Part 2 — Effective Galois descent (clean push-forward proof)
-- ============================================================================

private def trM {R : CommRingData} {n : Nat} (H : FreeHopfAlg R n)
    (P Pinv : Fin n -> Fin n -> R.α) (i j k : Fin n) : R.α :=
  rSum R n (fun a => rSum R n (fun b => rSum R n (fun p =>
    R.mul (R.mul (R.mul (P i a) (P j b)) (H.m a b p)) (Pinv p k))))

private def trU {R : CommRingData} {n : Nat} (H : FreeHopfAlg R n)
    (Pinv : Fin n -> Fin n -> R.α) (k : Fin n) : R.α :=
  rSum R n (fun i => R.mul (H.u i) (Pinv i k))

private def trC {R : CommRingData} {n : Nat} (H : FreeHopfAlg R n)
    (P Pinv : Fin n -> Fin n -> R.α) (i a b : Fin n) : R.α :=
  rSum R n (fun p => rSum R n (fun x => rSum R n (fun y =>
    R.mul (R.mul (R.mul (P i p) (H.c p x y)) (Pinv x a)) (Pinv y b))))

private def trEps {R : CommRingData} {n : Nat} (H : FreeHopfAlg R n)
    (P : Fin n -> Fin n -> R.α) (i : Fin n) : R.α :=
  rSum R n (fun j => R.mul (P i j) (H.eps j))

private def trS {R : CommRingData} {n : Nat} (H : FreeHopfAlg R n)
    (P Pinv : Fin n -> Fin n -> R.α) (i k : Fin n) : R.α :=
  rSum R n (fun a => rSum R n (fun p => R.mul (R.mul (P i a) (H.S a p)) (Pinv p k)))

private theorem trM_push {R : CommRingData} {n : Nat} (H : FreeHopfAlg R n)
    {P Pinv : Fin n -> Fin n -> R.α} (hP : IsInvMat R P Pinv) (i j k : Fin n) :
    rSum R n (fun p => R.mul (trM H P Pinv i j p) (P p k)) =
    rSum R n (fun a => rSum R n (fun b => R.mul (R.mul (P i a) (P j b)) (H.m a b k))) := by
  dsimp only [trM]
  trans rSum R n (fun p => rSum R n (fun a => rSum R n (fun b =>
      R.mul (rSum R n (fun q => R.mul (R.mul (R.mul (P i a) (P j b)) (H.m a b q)) (Pinv q p))) (P p k))))
  · apply rSum_congr; intro p
    rw [rSum_mul_right]; apply rSum_congr; intro a; exact rSum_mul_right R n (P p k) _
  · rw [rSum_comm]; apply rSum_congr; intro a
    rw [rSum_comm]; apply rSum_congr; intro b
    exact mat_cancel_right (isInvMat_symm hP) (fun q => R.mul (R.mul (P i a) (P j b)) (H.m a b q)) k

private theorem trU_push {R : CommRingData} {n : Nat} (H : FreeHopfAlg R n)
    {P Pinv : Fin n -> Fin n -> R.α} (hP : IsInvMat R P Pinv) (k : Fin n) :
    rSum R n (fun i => R.mul (trU H Pinv i) (P i k)) = H.u k :=
  mat_cancel_right (isInvMat_symm hP) H.u k

private theorem trC_push {R : CommRingData} {n : Nat} (H : FreeHopfAlg R n)
    {P Pinv : Fin n -> Fin n -> R.α} (hP : IsInvMat R P Pinv) (i a b : Fin n) :
    rSum R n (fun u => rSum R n (fun v => R.mul (R.mul (trC H P Pinv i u v) (P u a)) (P v b))) =
    rSum R n (fun p => R.mul (P i p) (H.c p a b)) := by
  dsimp only [trC]
  trans rSum R n (fun p => rSum R n (fun x => rSum R n (fun y =>
      R.mul (R.mul (R.mul (P i p) (H.c p x y)) (matMul R Pinv P x a)) (matMul R Pinv P y b))))
  · trans rSum R n (fun u => rSum R n (fun v => rSum R n (fun p => rSum R n (fun x => rSum R n (fun y =>
        R.mul (R.mul (R.mul (P i p) (H.c p x y)) (R.mul (Pinv x u) (P u a))) (R.mul (Pinv y v) (P v b)))))))
    · apply rSum_congr; intro u; apply rSum_congr; intro v
      rw [rSum_mul_right, rSum_mul_right]; apply rSum_congr; intro p
      rw [rSum_mul_right, rSum_mul_right]; apply rSum_congr; intro x
      rw [rSum_mul_right, rSum_mul_right]; apply rSum_congr; intro y
      rw [R.mul_assoc (R.mul (R.mul (P i p) (H.c p x y)) (Pinv x u)) (Pinv y v) (P u a),
          R.mul_comm (Pinv y v) (P u a), ← R.mul_assoc,
          R.mul_assoc (R.mul (R.mul (R.mul (P i p) (H.c p x y)) (Pinv x u)) (P u a)) (Pinv y v) (P v b),
          R.mul_assoc (R.mul (P i p) (H.c p x y)) (Pinv x u) (P u a)]
    · trans rSum R n (fun u => rSum R n (fun p => rSum R n (fun x => rSum R n (fun y =>
          R.mul (R.mul (R.mul (P i p) (H.c p x y)) (R.mul (Pinv x u) (P u a))) (matMul R Pinv P y b)))))
      · apply rSum_congr; intro u
        rw [rSum_comm]; apply rSum_congr; intro p
        rw [rSum_comm]; apply rSum_congr; intro x
        rw [rSum_comm]; apply rSum_congr; intro y
        dsimp only [matMul]; exact (rSum_mul_left R n _ _).symm
      · rw [rSum_comm]; apply rSum_congr; intro p
        rw [rSum_comm]; apply rSum_congr; intro x
        rw [rSum_comm]; apply rSum_congr; intro y
        dsimp only [matMul]
        rw [← rSum_mul_right, ← rSum_mul_left]
  · rw [hP.2]
    apply rSum_congr; intro p
    trans rSum R n (fun x => R.mul (R.mul (P i p) (H.c p x b)) (rDelta R x a))
    · apply rSum_congr; intro x
      exact rSum_delta_right R b (fun y => R.mul (R.mul (P i p) (H.c p x y)) (rDelta R x a))
    · exact rSum_delta_right R a (fun x => R.mul (P i p) (H.c p x b))

private theorem trS_push {R : CommRingData} {n : Nat} (H : FreeHopfAlg R n)
    {P Pinv : Fin n -> Fin n -> R.α} (hP : IsInvMat R P Pinv) (i k : Fin n) :
    rSum R n (fun p => R.mul (trS H P Pinv i p) (P p k)) =
    rSum R n (fun a => R.mul (P i a) (H.S a k)) := by
  dsimp only [trS]
  trans rSum R n (fun p => rSum R n (fun a =>
      R.mul (rSum R n (fun q => R.mul (R.mul (P i a) (H.S a q)) (Pinv q p))) (P p k)))
  · apply rSum_congr; intro p; exact rSum_mul_right R n (P p k) _
  · rw [rSum_comm]; apply rSum_congr; intro a
    exact mat_cancel_right (isInvMat_symm hP) (fun q => R.mul (P i a) (H.S a q)) k

-- Now ALL 7 Hopf axioms for transportHopf are short, clean push-forward proofs!
private def transportHopf {R : CommRingData} {n : Nat}
    (H : FreeHopfAlg R n) (P Pinv : Fin n -> Fin n -> R.α)
    (hP : IsInvMat R P Pinv) : FreeHopfAlg R n where
  m := trM H P Pinv
  u := trU H Pinv
  c := trC H P Pinv
  eps := trEps H P
  S := trS H P Pinv
  assoc := fun i j k => by
    apply vec_eq_of_mul_right hP
    intro q
    have hL : rSum R n (fun l => R.mul (rSum R n (fun p => R.mul (trM H P Pinv i j p) (trM H P Pinv p k l))) (P l q)) =
        rSum R n (fun x => rSum R n (fun y => rSum R n (fun b =>
          R.mul (R.mul (R.mul (P i x) (P j y)) (P k b)) (rSum R n (fun a => R.mul (H.m x y a) (H.m a b q)))))) := by
      trans rSum R n (fun p => R.mul (trM H P Pinv i j p) (rSum R n (fun l => R.mul (trM H P Pinv p k l) (P l q))))
      · trans rSum R n (fun l => rSum R n (fun p => R.mul (R.mul (trM H P Pinv i j p) (trM H P Pinv p k l)) (P l q)))
        · apply rSum_congr; intro l; exact rSum_mul_right R n (P l q) _
        · rw [rSum_comm]; apply rSum_congr; intro p; rw [rSum_mul_left]; apply rSum_congr; intro l; exact R.mul_assoc _ _ _
      · trans rSum R n (fun a => rSum R n (fun b => R.mul (R.mul (rSum R n (fun p => R.mul (trM H P Pinv i j p) (P p a))) (P k b)) (H.m a b q)))
        · trans rSum R n (fun p => rSum R n (fun a => rSum R n (fun b =>
              R.mul (R.mul (R.mul (trM H P Pinv i j p) (P p a)) (P k b)) (H.m a b q))))
          · apply rSum_congr; intro p; rw [trM_push H hP p k q, rSum_mul_left]; apply rSum_congr; intro a
            rw [rSum_mul_left]; apply rSum_congr; intro b; simp only [R.mul_assoc]
          · rw [rSum_comm]; apply rSum_congr; intro a; rw [rSum_comm]; apply rSum_congr; intro b
            rw [rSum_mul_right, rSum_mul_right]
        · trans rSum R n (fun a => rSum R n (fun b => rSum R n (fun x => rSum R n (fun y =>
              R.mul (R.mul (R.mul (P i x) (P j y)) (P k b)) (R.mul (H.m x y a) (H.m a b q))))))
          · apply rSum_congr; intro a; apply rSum_congr; intro b
            rw [trM_push H hP i j a, rSum_mul_right, rSum_mul_right]; apply rSum_congr; intro x
            rw [rSum_mul_right, rSum_mul_right]; apply rSum_congr; intro y
            rw [R.mul_assoc (R.mul (P i x) (P j y)), R.mul_assoc (R.mul (P i x) (P j y)),
                R.mul_comm (H.m x y a) (P k b), R.mul_assoc (P k b), ← R.mul_assoc (R.mul (P i x) (P j y))]
          · trans rSum R n (fun a => rSum R n (fun x => rSum R n (fun b => rSum R n (fun y =>
                R.mul (R.mul (R.mul (P i x) (P j y)) (P k b)) (R.mul (H.m x y a) (H.m a b q))))))
            · apply rSum_congr; intro a; exact rSum_comm R n n _
            · rw [rSum_comm]; apply rSum_congr; intro x
              trans rSum R n (fun a => rSum R n (fun y => rSum R n (fun b =>
                R.mul (R.mul (R.mul (P i x) (P j y)) (P k b)) (R.mul (H.m x y a) (H.m a b q)))))
              · apply rSum_congr; intro a; exact rSum_comm R n n _
              · rw [rSum_comm]; apply rSum_congr; intro y
                rw [rSum_comm]; apply rSum_congr; intro b
                exact (rSum_mul_left R n _ _).symm
    have hR : rSum R n (fun l => R.mul (rSum R n (fun p => R.mul (trM H P Pinv j k p) (trM H P Pinv i p l))) (P l q)) =
        rSum R n (fun x => rSum R n (fun y => rSum R n (fun b =>
          R.mul (R.mul (R.mul (P i x) (P j y)) (P k b)) (rSum R n (fun a => R.mul (H.m y b a) (H.m x a q)))))) := by
      trans rSum R n (fun p => R.mul (trM H P Pinv j k p) (rSum R n (fun l => R.mul (trM H P Pinv i p l) (P l q))))
      · trans rSum R n (fun l => rSum R n (fun p => R.mul (R.mul (trM H P Pinv j k p) (trM H P Pinv i p l)) (P l q)))
        · apply rSum_congr; intro l; exact rSum_mul_right R n (P l q) _
        · rw [rSum_comm]; apply rSum_congr; intro p; rw [rSum_mul_left]; apply rSum_congr; intro l; exact R.mul_assoc _ _ _
      · trans rSum R n (fun x => rSum R n (fun a => R.mul (R.mul (P i x) (rSum R n (fun p => R.mul (trM H P Pinv j k p) (P p a)))) (H.m x a q)))
        · trans rSum R n (fun p => rSum R n (fun x => rSum R n (fun a =>
              R.mul (R.mul (P i x) (R.mul (trM H P Pinv j k p) (P p a))) (H.m x a q))))
          · apply rSum_congr; intro p; rw [trM_push H hP i p q, rSum_mul_left]; apply rSum_congr; intro x
            rw [rSum_mul_left]; apply rSum_congr; intro a
            rw [← R.mul_assoc, ← R.mul_assoc]; congr 1; rw [R.mul_comm (trM H P Pinv j k p), R.mul_assoc]
          · rw [rSum_comm]; apply rSum_congr; intro x; rw [rSum_comm]; apply rSum_congr; intro a
            rw [← rSum_mul_right, ← rSum_mul_left]
        · trans rSum R n (fun x => rSum R n (fun a => rSum R n (fun y => rSum R n (fun b =>
              R.mul (R.mul (R.mul (P i x) (P j y)) (P k b)) (R.mul (H.m y b a) (H.m x a q))))))
          · apply rSum_congr; intro x; apply rSum_congr; intro a
            rw [trM_push H hP j k a, rSum_mul_left, rSum_mul_right]; apply rSum_congr; intro y
            rw [rSum_mul_left, rSum_mul_right]; apply rSum_congr; intro b
            simp only [R.mul_assoc]
          · apply rSum_congr; intro x
            rw [rSum_comm]; apply rSum_congr; intro y
            rw [rSum_comm]; apply rSum_congr; intro b
            exact (rSum_mul_left R n _ _).symm
    rw [hL, hR]
    apply rSum_congr; intro x; apply rSum_congr; intro y; apply rSum_congr; intro b
    rw [H.assoc]
  left_unit := fun j => by
    apply vec_eq_of_mul_right hP
    intro q
    rw [rSum_delta_left]
    trans rSum R n (fun i => R.mul (trU H Pinv i) (rSum R n (fun k => R.mul (trM H P Pinv i j k) (P k q))))
    · trans rSum R n (fun k => rSum R n (fun i => R.mul (R.mul (trU H Pinv i) (trM H P Pinv i j k)) (P k q)))
      · apply rSum_congr; intro k; exact rSum_mul_right R n (P k q) _
      · rw [rSum_comm]; apply rSum_congr; intro i; rw [rSum_mul_left]; apply rSum_congr; intro k; exact R.mul_assoc _ _ _
    · trans rSum R n (fun a => rSum R n (fun b => R.mul (R.mul (rSum R n (fun i => R.mul (trU H Pinv i) (P i a))) (P j b)) (H.m a b q)))
      · trans rSum R n (fun i => rSum R n (fun a => rSum R n (fun b =>
            R.mul (R.mul (R.mul (trU H Pinv i) (P i a)) (P j b)) (H.m a b q))))
        · apply rSum_congr; intro i; rw [trM_push H hP i j q, rSum_mul_left]; apply rSum_congr; intro a
          rw [rSum_mul_left]; apply rSum_congr; intro b; simp only [R.mul_assoc]
        · rw [rSum_comm]; apply rSum_congr; intro a; rw [rSum_comm]; apply rSum_congr; intro b
          rw [rSum_mul_right, rSum_mul_right]
      · trans rSum R n (fun b => R.mul (P j b) (rSum R n (fun a => R.mul (H.u a) (H.m a b q))))
        · rw [rSum_comm]; apply rSum_congr; intro b
          rw [rSum_mul_left]; apply rSum_congr; intro a
          rw [trU_push H hP a, R.mul_comm (H.u a) (P j b), R.mul_assoc]
        · trans rSum R n (fun b => R.mul (P j b) (rDelta R b q))
          · apply rSum_congr; intro b; rw [H.left_unit]
          · exact rSum_delta_right R q (fun b => P j b)
  right_unit := fun i => by
    apply vec_eq_of_mul_right hP
    intro q
    rw [rSum_delta_left]
    trans rSum R n (fun j => R.mul (trU H Pinv j) (rSum R n (fun k => R.mul (trM H P Pinv i j k) (P k q))))
    · trans rSum R n (fun k => rSum R n (fun j => R.mul (R.mul (trU H Pinv j) (trM H P Pinv i j k)) (P k q)))
      · apply rSum_congr; intro k; exact rSum_mul_right R n (P k q) _
      · rw [rSum_comm]; apply rSum_congr; intro j; rw [rSum_mul_left]; apply rSum_congr; intro k; exact R.mul_assoc _ _ _
    · trans rSum R n (fun a => rSum R n (fun b => R.mul (R.mul (P i a) (rSum R n (fun j => R.mul (trU H Pinv j) (P j b)))) (H.m a b q)))
      · trans rSum R n (fun j => rSum R n (fun a => rSum R n (fun b =>
            R.mul (R.mul (P i a) (R.mul (trU H Pinv j) (P j b))) (H.m a b q))))
        · apply rSum_congr; intro j; rw [trM_push H hP i j q, rSum_mul_left]; apply rSum_congr; intro a
          rw [rSum_mul_left]; apply rSum_congr; intro b
          rw [← R.mul_assoc, ← R.mul_assoc]; congr 1; rw [R.mul_comm (trU H Pinv j), R.mul_assoc]
        · rw [rSum_comm]; apply rSum_congr; intro a; rw [rSum_comm]; apply rSum_congr; intro b
          rw [← rSum_mul_right, ← rSum_mul_left]
      · trans rSum R n (fun a => R.mul (P i a) (rSum R n (fun b => R.mul (H.u b) (H.m a b q))))
        · apply rSum_congr; intro a; rw [rSum_mul_left]; apply rSum_congr; intro b
          rw [trU_push H hP b, R.mul_assoc]
        · trans rSum R n (fun a => R.mul (P i a) (rDelta R a q))
          · apply rSum_congr; intro a; rw [H.right_unit]
          · exact rSum_delta_right R q (fun a => P i a)
  coassoc := fun i => by
    -- Push forward on all 3 output legs j, k, l using P!
    have h3 : ∀ x y z,
        rSum R n (fun j => rSum R n (fun k => rSum R n (fun l =>
          R.mul (R.mul (R.mul (rSum R n (fun p => R.mul (trC H P Pinv i p l) (trC H P Pinv p j k))) (P j x)) (P k y)) (P l z)))) =
        rSum R n (fun j => rSum R n (fun k => rSum R n (fun l =>
          R.mul (R.mul (R.mul (rSum R n (fun p => R.mul (trC H P Pinv i j p) (trC H P Pinv p k l))) (P j x)) (P k y)) (P l z)))) := by
      intro x y z
      have hL : rSum R n (fun j => rSum R n (fun k => rSum R n (fun l =>
          R.mul (R.mul (R.mul (rSum R n (fun p => R.mul (trC H P Pinv i p l) (trC H P Pinv p j k))) (P j x)) (P k y)) (P l z)))) =
          rSum R n (fun r => R.mul (P i r) (rSum R n (fun a => R.mul (H.c r a z) (H.c a x y)))) := by
        trans rSum R n (fun p => rSum R n (fun l => R.mul (R.mul (trC H P Pinv i p l)
            (rSum R n (fun j => rSum R n (fun k => R.mul (R.mul (trC H P Pinv p j k) (P j x)) (P k y))))) (P l z)))
        · trans rSum R n (fun j => rSum R n (fun k => rSum R n (fun l => rSum R n (fun p =>
              R.mul (R.mul (trC H P Pinv i p l) (R.mul (R.mul (trC H P Pinv p j k) (P j x)) (P k y))) (P l z)))))
          · apply rSum_congr; intro j; apply rSum_congr; intro k; apply rSum_congr; intro l
            rw [rSum_mul_right, rSum_mul_right, rSum_mul_right]; apply rSum_congr; intro p
            congr 1; simp only [R.mul_assoc]
          · trans rSum R n (fun j => rSum R n (fun k => rSum R n (fun p => rSum R n (fun l =>
                R.mul (R.mul (trC H P Pinv i p l) (R.mul (R.mul (trC H P Pinv p j k) (P j x)) (P k y))) (P l z)))))
            · apply rSum_congr; intro j; apply rSum_congr; intro k; exact rSum_comm R n n _
            · trans rSum R n (fun j => rSum R n (fun p => rSum R n (fun k => rSum R n (fun l =>
                  R.mul (R.mul (trC H P Pinv i p l) (R.mul (R.mul (trC H P Pinv p j k) (P j x)) (P k y))) (P l z)))))
              · apply rSum_congr; intro j; exact rSum_comm R n n _
              · rw [rSum_comm]; apply rSum_congr; intro p
                trans rSum R n (fun j => rSum R n (fun l => rSum R n (fun k =>
                  R.mul (R.mul (trC H P Pinv i p l) (R.mul (R.mul (trC H P Pinv p j k) (P j x)) (P k y))) (P l z))))
                · apply rSum_congr; intro j; exact rSum_comm R n n _
                · rw [rSum_comm]; apply rSum_congr; intro l
                  rw [rSum_mul_left, rSum_mul_right]; apply rSum_congr; intro j
                  rw [rSum_mul_left, rSum_mul_right]
        · trans rSum R n (fun a => R.mul (rSum R n (fun p => rSum R n (fun l =>
              R.mul (R.mul (trC H P Pinv i p l) (P p a)) (P l z)))) (H.c a x y))
          · trans rSum R n (fun p => rSum R n (fun l => rSum R n (fun a =>
                R.mul (R.mul (R.mul (trC H P Pinv i p l) (P p a)) (P l z)) (H.c a x y))))
            · apply rSum_congr; intro p; apply rSum_congr; intro l
              rw [trC_push H hP p x y, rSum_mul_left, rSum_mul_right]; apply rSum_congr; intro a
              rw [← R.mul_assoc (trC H P Pinv i p l), R.mul_assoc (R.mul (trC H P Pinv i p l) (P p a)),
                  R.mul_comm (H.c a x y) (P l z), ← R.mul_assoc]
            · trans rSum R n (fun p => rSum R n (fun a => rSum R n (fun l => R.mul (R.mul (R.mul (trC H P Pinv i p l) (P p a)) (P l z)) (H.c a x y))))
              · apply rSum_congr; intro p; exact rSum_comm R n n _
              · rw [rSum_comm]; apply rSum_congr; intro a
                rw [rSum_mul_right]; apply rSum_congr; intro p; exact (rSum_mul_right R n _ _).symm
          · trans rSum R n (fun a => rSum R n (fun r => R.mul (R.mul (P i r) (H.c r a z)) (H.c a x y)))
            · apply rSum_congr; intro a; rw [trC_push H hP i a z, rSum_mul_right]
            · rw [rSum_comm]; apply rSum_congr; intro r
              rw [rSum_mul_left]; apply rSum_congr; intro a; exact R.mul_assoc _ _ _
      have hR : rSum R n (fun j => rSum R n (fun k => rSum R n (fun l =>
          R.mul (R.mul (R.mul (rSum R n (fun p => R.mul (trC H P Pinv i j p) (trC H P Pinv p k l))) (P j x)) (P k y)) (P l z)))) =
          rSum R n (fun r => R.mul (P i r) (rSum R n (fun a => R.mul (H.c r x a) (H.c a y z)))) := by
        trans rSum R n (fun j => rSum R n (fun p => R.mul (R.mul (trC H P Pinv i j p) (P j x))
            (rSum R n (fun k => rSum R n (fun l => R.mul (R.mul (trC H P Pinv p k l) (P k y)) (P l z))))))
        · trans rSum R n (fun j => rSum R n (fun k => rSum R n (fun l => rSum R n (fun p =>
              R.mul (R.mul (trC H P Pinv i j p) (P j x)) (R.mul (R.mul (trC H P Pinv p k l) (P k y)) (P l z))))))
          · apply rSum_congr; intro j; apply rSum_congr; intro k; apply rSum_congr; intro l
            rw [rSum_mul_right, rSum_mul_right, rSum_mul_right]; apply rSum_congr; intro p
            rw [R.mul_assoc (trC H P Pinv i j p) (trC H P Pinv p k l) (P j x),
                R.mul_comm (trC H P Pinv p k l) (P j x), ← R.mul_assoc,
                R.mul_assoc (R.mul (trC H P Pinv i j p) (P j x)),
                R.mul_assoc (R.mul (trC H P Pinv i j p) (P j x))]
          · apply rSum_congr; intro j
            trans rSum R n (fun k => rSum R n (fun p => rSum R n (fun l => R.mul (R.mul (trC H P Pinv i j p) (P j x)) (R.mul (R.mul (trC H P Pinv p k l) (P k y)) (P l z)))))
            · apply rSum_congr; intro k; exact rSum_comm R n n _
            · rw [rSum_comm]; apply rSum_congr; intro p
              rw [rSum_mul_left]; apply rSum_congr; intro k; exact (rSum_mul_left R n _ _).symm
        · trans rSum R n (fun a => R.mul (rSum R n (fun j => rSum R n (fun p =>
              R.mul (R.mul (trC H P Pinv i j p) (P j x)) (P p a)))) (H.c a y z))
          · trans rSum R n (fun j => rSum R n (fun p => rSum R n (fun a =>
                R.mul (R.mul (R.mul (trC H P Pinv i j p) (P j x)) (P p a)) (H.c a y z))))
            · apply rSum_congr; intro j; apply rSum_congr; intro p
              rw [trC_push H hP p y z, rSum_mul_left]; apply rSum_congr; intro a; exact (R.mul_assoc _ _ _).symm
            · trans rSum R n (fun j => rSum R n (fun a => rSum R n (fun p => R.mul (R.mul (R.mul (trC H P Pinv i j p) (P j x)) (P p a)) (H.c a y z))))
              · apply rSum_congr; intro j; exact rSum_comm R n n _
              · rw [rSum_comm]; apply rSum_congr; intro a
                rw [rSum_mul_right]; apply rSum_congr; intro j; exact (rSum_mul_right R n _ _).symm
          · trans rSum R n (fun a => rSum R n (fun r => R.mul (R.mul (P i r) (H.c r x a)) (H.c a y z)))
            · apply rSum_congr; intro a; rw [trC_push H hP i x a, rSum_mul_right]
            · rw [rSum_comm]; apply rSum_congr; intro r
              rw [rSum_mul_left]; apply rSum_congr; intro a; exact R.mul_assoc _ _ _
      rw [hL, hR]
      apply rSum_congr; intro r; rw [H.coassoc]
    intro j k l
    have h2 : ∀ x, rSum R n (fun j => R.mul (rSum R n (fun p => R.mul (trC H P Pinv i p l) (trC H P Pinv p j k))) (P j x)) =
                   rSum R n (fun j => R.mul (rSum R n (fun p => R.mul (trC H P Pinv i j p) (trC H P Pinv p k l))) (P j x)) := by
      intro x
      exact mat2_eq_of_mul_right hP (f := fun k l => rSum R n (fun j => R.mul (rSum R n (fun p => R.mul (trC H P Pinv i p l) (trC H P Pinv p j k))) (P j x))) (g := fun k l => rSum R n (fun j => R.mul (rSum R n (fun p => R.mul (trC H P Pinv i j p) (trC H P Pinv p k l))) (P j x))) (fun y z => by
        trans rSum R n (fun j => rSum R n (fun k => rSum R n (fun l =>
            R.mul (R.mul (R.mul (rSum R n (fun p => R.mul (trC H P Pinv i p l) (trC H P Pinv p j k))) (P j x)) (P k y)) (P l z))))
        · trans rSum R n (fun k => rSum R n (fun l => rSum R n (fun j =>
              R.mul (R.mul (R.mul (rSum R n (fun p => R.mul (trC H P Pinv i p l) (trC H P Pinv p j k))) (P j x)) (P k y)) (P l z))))
          · apply rSum_congr; intro k; apply rSum_congr; intro l; rw [rSum_mul_right, rSum_mul_right]
          · trans rSum R n (fun k => rSum R n (fun j => rSum R n (fun l => R.mul (R.mul (R.mul (rSum R n (fun p => R.mul (trC H P Pinv i p l) (trC H P Pinv p j k))) (P j x)) (P k y)) (P l z))))
            · apply rSum_congr; intro k; exact rSum_comm R n n _
            · exact rSum_comm R n n _
        · rw [h3 x y z]
          trans rSum R n (fun k => rSum R n (fun j => rSum R n (fun l => R.mul (R.mul (R.mul (rSum R n (fun p => R.mul (trC H P Pinv i j p) (trC H P Pinv p k l))) (P j x)) (P k y)) (P l z))))
          · exact rSum_comm R n n _
          · apply rSum_congr; intro k; rw [rSum_comm]; apply rSum_congr; intro l
            rw [← rSum_mul_right, ← rSum_mul_right]) k l
    exact vec_eq_of_mul_right hP h2 j
  left_counit := fun i => by
    apply vec_eq_of_mul_right hP
    intro q
    rw [rSum_delta_left]
    trans rSum R n (fun a => R.mul (rSum R n (fun j => rSum R n (fun k =>
        R.mul (R.mul (trC H P Pinv i j k) (P j a)) (P k q)))) (H.eps a))
    · trans rSum R n (fun k => rSum R n (fun j => rSum R n (fun a =>
          R.mul (R.mul (R.mul (trC H P Pinv i j k) (P j a)) (P k q)) (H.eps a))))
      · apply rSum_congr; intro k; rw [rSum_mul_right]; apply rSum_congr; intro j
        dsimp only [trEps]; rw [rSum_mul_right, rSum_mul_right]; apply rSum_congr; intro a
        rw [R.mul_comm (R.mul (P j a) (H.eps a)), ← R.mul_assoc (trC H P Pinv i j k),
            R.mul_assoc (R.mul (trC H P Pinv i j k) (P j a)),
            R.mul_comm (H.eps a) (P k q), ← R.mul_assoc]
      · trans rSum R n (fun k => rSum R n (fun a => rSum R n (fun j => R.mul (R.mul (R.mul (trC H P Pinv i j k) (P j a)) (P k q)) (H.eps a))))
        · apply rSum_congr; intro k; exact rSum_comm R n n _
        · rw [rSum_comm]; apply rSum_congr; intro a
          rw [rSum_comm, rSum_mul_right]; apply rSum_congr; intro j; exact (rSum_mul_right R n _ _).symm
    · trans rSum R n (fun p => R.mul (P i p) (rSum R n (fun a => R.mul (H.eps a) (H.c p a q))))
      · trans rSum R n (fun a => rSum R n (fun p => R.mul (R.mul (P i p) (H.c p a q)) (H.eps a)))
        · apply rSum_congr; intro a; rw [trC_push H hP i a q, rSum_mul_right]
        · rw [rSum_comm]; apply rSum_congr; intro p; rw [rSum_mul_left]; apply rSum_congr; intro a
          rw [R.mul_assoc, R.mul_comm (H.c p a q) (H.eps a)]
      · trans rSum R n (fun p => R.mul (P i p) (rDelta R p q))
        · apply rSum_congr; intro p; rw [H.left_counit]
        · exact rSum_delta_right R q (fun p => P i p)
  right_counit := fun i => by
    apply vec_eq_of_mul_right hP
    intro q
    rw [rSum_delta_left]
    trans rSum R n (fun b => R.mul (rSum R n (fun j => rSum R n (fun k =>
        R.mul (R.mul (trC H P Pinv i j k) (P j q)) (P k b)))) (H.eps b))
    · trans rSum R n (fun j => rSum R n (fun k => rSum R n (fun b =>
          R.mul (R.mul (R.mul (trC H P Pinv i j k) (P j q)) (P k b)) (H.eps b))))
      · apply rSum_congr; intro j; rw [rSum_mul_right]; apply rSum_congr; intro k
        dsimp only [trEps]; rw [rSum_mul_right, rSum_mul_right]; apply rSum_congr; intro b
        rw [R.mul_comm (R.mul (P k b) (H.eps b)), ← R.mul_assoc (trC H P Pinv i j k),
            R.mul_assoc (R.mul (trC H P Pinv i j k) (P k b)), R.mul_comm (H.eps b) (P j q),
            ← R.mul_assoc, R.mul_assoc (trC H P Pinv i j k), R.mul_comm (P k b) (P j q), ← R.mul_assoc]
      · trans rSum R n (fun j => rSum R n (fun b => rSum R n (fun k => R.mul (R.mul (R.mul (trC H P Pinv i j k) (P j q)) (P k b)) (H.eps b))))
        · apply rSum_congr; intro j; exact rSum_comm R n n _
        · rw [rSum_comm]; apply rSum_congr; intro b
          rw [rSum_mul_right]; apply rSum_congr; intro j; exact (rSum_mul_right R n _ _).symm
    · trans rSum R n (fun p => R.mul (P i p) (rSum R n (fun b => R.mul (H.eps b) (H.c p q b))))
      · trans rSum R n (fun b => rSum R n (fun p => R.mul (R.mul (P i p) (H.c p q b)) (H.eps b)))
        · apply rSum_congr; intro b; rw [trC_push H hP i q b, rSum_mul_right]
        · rw [rSum_comm]; apply rSum_congr; intro p; rw [rSum_mul_left]; apply rSum_congr; intro b
          rw [R.mul_assoc, R.mul_comm (H.c p q b) (H.eps b)]
      · trans rSum R n (fun p => R.mul (P i p) (rDelta R p q))
        · apply rSum_congr; intro p; rw [H.right_counit]
        · exact rSum_delta_right R q (fun p => P i p)
  bialg_mul := fun i j => by
    apply mat2_eq_of_mul_right hP
    intro x y
    have hL : rSum R n (fun a => rSum R n (fun b => R.mul (R.mul (rSum R n (fun p => R.mul (trM H P Pinv i j p) (trC H P Pinv p a b))) (P a x)) (P b y))) =
        rSum R n (fun u => rSum R n (fun v => R.mul (R.mul (P i u) (P j v)) (rSum R n (fun q => R.mul (H.m u v q) (H.c q x y))))) := by
      trans rSum R n (fun p => R.mul (trM H P Pinv i j p) (rSum R n (fun a => rSum R n (fun b => R.mul (R.mul (trC H P Pinv p a b) (P a x)) (P b y)))))
      · trans rSum R n (fun a => rSum R n (fun b => rSum R n (fun p =>
            R.mul (trM H P Pinv i j p) (R.mul (R.mul (trC H P Pinv p a b) (P a x)) (P b y)))))
        · apply rSum_congr; intro a; apply rSum_congr; intro b
          rw [rSum_mul_right, rSum_mul_right]; apply rSum_congr; intro p
          rw [R.mul_assoc, R.mul_assoc, ← R.mul_assoc (trC H P Pinv p a b)]
        · trans rSum R n (fun a => rSum R n (fun p => rSum R n (fun b => R.mul (trM H P Pinv i j p) (R.mul (R.mul (trC H P Pinv p a b) (P a x)) (P b y)))))
          · apply rSum_congr; intro a; exact rSum_comm R n n _
          · rw [rSum_comm]; apply rSum_congr; intro p
            rw [rSum_mul_left]; apply rSum_congr; intro a; exact (rSum_mul_left R n _ _).symm
      · trans rSum R n (fun q => R.mul (rSum R n (fun p => R.mul (trM H P Pinv i j p) (P p q))) (H.c q x y))
        · trans rSum R n (fun p => rSum R n (fun q => R.mul (R.mul (trM H P Pinv i j p) (P p q)) (H.c q x y)))
          · apply rSum_congr; intro p; rw [trC_push H hP p x y, rSum_mul_left]; apply rSum_congr; intro q; exact (R.mul_assoc _ _ _).symm
          · rw [rSum_comm]; apply rSum_congr; intro q; exact (rSum_mul_right R n _ _).symm
        · trans rSum R n (fun q => rSum R n (fun u => rSum R n (fun v => R.mul (R.mul (P i u) (P j v)) (R.mul (H.m u v q) (H.c q x y)))))
          · apply rSum_congr; intro q; rw [trM_push H hP i j q, rSum_mul_right]; apply rSum_congr; intro u
            rw [rSum_mul_right]; apply rSum_congr; intro v; exact R.mul_assoc _ _ _
          · rw [rSum_comm]; apply rSum_congr; intro u; rw [rSum_comm]; apply rSum_congr; intro v
            exact (rSum_mul_left R n _ _).symm
    have hR : rSum R n (fun a => rSum R n (fun b => R.mul (R.mul (rSum R n (fun p => rSum R n (fun q => rSum R n (fun r => rSum R n (fun s =>
          R.mul (R.mul (R.mul (trC H P Pinv i p q) (trC H P Pinv j r s)) (trM H P Pinv p r a)) (trM H P Pinv q s b)))))) (P a x)) (P b y))) =
        rSum R n (fun u => rSum R n (fun v => R.mul (R.mul (P i u) (P j v))
          (rSum R n (fun p' => rSum R n (fun q' => rSum R n (fun r' => rSum R n (fun s' =>
            R.mul (R.mul (R.mul (H.c u p' q') (H.c v r' s')) (H.m p' r' x)) (H.m q' s' y)))))))) := by
      -- Push P a x into trM p r a and P b y into trM q s b first!
      trans rSum R n (fun p => rSum R n (fun q => rSum R n (fun r => rSum R n (fun s =>
          R.mul (R.mul (R.mul (trC H P Pinv i p q) (trC H P Pinv j r s))
            (rSum R n (fun a => R.mul (trM H P Pinv p r a) (P a x))))
            (rSum R n (fun b => R.mul (trM H P Pinv q s b) (P b y)))))))
      · trans rSum R n (fun a => rSum R n (fun b => rSum R n (fun p => rSum R n (fun q => rSum R n (fun r => rSum R n (fun s =>
            R.mul (R.mul (R.mul (trC H P Pinv i p q) (trC H P Pinv j r s)) (R.mul (trM H P Pinv p r a) (P a x)))
                  (R.mul (trM H P Pinv q s b) (P b y))))))))
        · apply rSum_congr; intro a; apply rSum_congr; intro b
          rw [rSum_mul_right, rSum_mul_right]; apply rSum_congr; intro p
          rw [rSum_mul_right, rSum_mul_right]; apply rSum_congr; intro q
          rw [rSum_mul_right, rSum_mul_right]; apply rSum_congr; intro r
          rw [rSum_mul_right, rSum_mul_right]; apply rSum_congr; intro s
          rw [R.mul_assoc (R.mul (R.mul (trC H P Pinv i p q) (trC H P Pinv j r s)) (trM H P Pinv p r a)) (trM H P Pinv q s b) (P a x),
              R.mul_comm (trM H P Pinv q s b) (P a x), ← R.mul_assoc,
              R.mul_assoc (R.mul (R.mul (R.mul (trC H P Pinv i p q) (trC H P Pinv j r s)) (trM H P Pinv p r a)) (P a x)) (trM H P Pinv q s b) (P b y),
              R.mul_assoc (R.mul (trC H P Pinv i p q) (trC H P Pinv j r s)) (trM H P Pinv p r a) (P a x)]
        · trans rSum R n (fun a => rSum R n (fun p => rSum R n (fun q => rSum R n (fun r => rSum R n (fun s =>
              R.mul (R.mul (R.mul (trC H P Pinv i p q) (trC H P Pinv j r s)) (R.mul (trM H P Pinv p r a) (P a x)))
                    (rSum R n (fun b => R.mul (trM H P Pinv q s b) (P b y))))))))
          · apply rSum_congr; intro a
            rw [rSum_comm]; apply rSum_congr; intro p; rw [rSum_comm]; apply rSum_congr; intro q
            rw [rSum_comm]; apply rSum_congr; intro r; rw [rSum_comm]; apply rSum_congr; intro s
            exact (rSum_mul_left R n _ _).symm
          · rw [rSum_comm]; apply rSum_congr; intro p; rw [rSum_comm]; apply rSum_congr; intro q
            rw [rSum_comm]; apply rSum_congr; intro r; rw [rSum_comm]; apply rSum_congr; intro s
            rw [← rSum_mul_right, ← rSum_mul_left]
      · -- Substitute trM_push on both factors, then apply trC_push on both trC factors!
        trans rSum R n (fun p' => rSum R n (fun q' => rSum R n (fun r' => rSum R n (fun s' =>
            R.mul (R.mul (R.mul
              (rSum R n (fun p => rSum R n (fun q => R.mul (R.mul (trC H P Pinv i p q) (P p p')) (P q q'))))
              (rSum R n (fun r => rSum R n (fun s => R.mul (R.mul (trC H P Pinv j r s) (P r r')) (P s s')))))
              (H.m p' r' x)) (H.m q' s' y)))))
        · trans rSum R n (fun p => rSum R n (fun q => rSum R n (fun r => rSum R n (fun s =>
              rSum R n (fun p' => rSum R n (fun r' => rSum R n (fun q' => rSum R n (fun s' =>
                R.mul (R.mul (R.mul (R.mul (R.mul (trC H P Pinv i p q) (P p p')) (P q q'))
                  (R.mul (R.mul (trC H P Pinv j r s) (P r r')) (P s s'))) (H.m p' r' x)) (H.m q' s' y)))))))))
          · apply rSum_congr; intro p; apply rSum_congr; intro q; apply rSum_congr; intro r; apply rSum_congr; intro s
            rw [trM_push H hP p r x, trM_push H hP q s y]
            rw [rSum_mul_left (c := R.mul (trC H P Pinv i p q) (trC H P Pinv j r s)), rSum_mul_right]; apply rSum_congr; intro p'
            rw [rSum_mul_left (c := R.mul (trC H P Pinv i p q) (trC H P Pinv j r s)), rSum_mul_right]; apply rSum_congr; intro r'
            rw [rSum_mul_left]; apply rSum_congr; intro q'
            rw [rSum_mul_left]; apply rSum_congr; intro s'
            have ac_bi : ∀ (a1 a2 a3 a4 a5 a6 a7 a8 : R.α),
                R.mul (R.mul (R.mul a1 a2) (R.mul (R.mul a3 a4) a5)) (R.mul (R.mul a6 a7) a8) =
                R.mul (R.mul (R.mul (R.mul (R.mul a1 a3) a6) (R.mul (R.mul a2 a4) a7)) a5) a8 := by
              intro a1 a2 a3 a4 a5 a6 a7 a8
              rw [← R.mul_assoc (R.mul (R.mul a1 a2) (R.mul (R.mul a3 a4) a5)) (R.mul a6 a7) a8]
              congr 1
              rw [← R.mul_assoc (R.mul a1 a2) (R.mul a3 a4) a5,
                  R.mul_assoc (R.mul (R.mul a1 a2) (R.mul a3 a4)) a5 (R.mul a6 a7),
                  R.mul_comm a5 (R.mul a6 a7), ← R.mul_assoc]
              congr 1
              rw [mul_four_swap R a1 a2 a3 a4, mul_four_swap R (R.mul a1 a3) (R.mul a2 a4) a6 a7]
            exact ac_bi _ _ _ _ _ _ _ _
          · -- Commute (p,q,r,s) inside (p',q',r',s')
            trans rSum R n (fun p => rSum R n (fun q => rSum R n (fun r => rSum R n (fun s =>
                rSum R n (fun p' => rSum R n (fun q' => rSum R n (fun r' => rSum R n (fun s' => R.mul (R.mul (R.mul (R.mul (R.mul (trC H P Pinv i p q) (P p p')) (P q q')) (R.mul (R.mul (trC H P Pinv j r s) (P r r')) (P s s'))) (H.m p' r' x)) (H.m q' s' y)))))))))
            · apply rSum_congr; intro p; apply rSum_congr; intro q; apply rSum_congr; intro r; apply rSum_congr; intro s
              apply rSum_congr; intro p'; exact rSum_comm R n n _
            · trans rSum R n (fun p => rSum R n (fun q => rSum R n (fun p' => rSum R n (fun q' =>
                  rSum R n (fun r' => rSum R n (fun s' => rSum R n (fun r => rSum R n (fun s => R.mul (R.mul (R.mul (R.mul (R.mul (trC H P Pinv i p q) (P p p')) (P q q')) (R.mul (R.mul (trC H P Pinv j r s) (P r r')) (P s s'))) (H.m p' r' x)) (H.m q' s' y)))))))))
              · apply rSum_congr; intro p; apply rSum_congr; intro q
                trans rSum R n (fun r => rSum R n (fun p' => rSum R n (fun q' => rSum R n (fun r' => rSum R n (fun s' => rSum R n (fun s => R.mul (R.mul (R.mul (R.mul (R.mul (trC H P Pinv i p q) (P p p')) (P q q')) (R.mul (R.mul (trC H P Pinv j r s) (P r r')) (P s s'))) (H.m p' r' x)) (H.m q' s' y)))))))
                · apply rSum_congr; intro r
                  rw [rSum_comm]; apply rSum_congr; intro p'; rw [rSum_comm]; apply rSum_congr; intro q'
                  rw [rSum_comm]; apply rSum_congr; intro r'; exact rSum_comm R n n _
                · rw [rSum_comm]; apply rSum_congr; intro p'; rw [rSum_comm]; apply rSum_congr; intro q'
                  rw [rSum_comm]; apply rSum_congr; intro r'; exact rSum_comm R n n _
              · trans rSum R n (fun p' => rSum R n (fun q' => rSum R n (fun r' => rSum R n (fun s' =>
                    rSum R n (fun p => rSum R n (fun q => rSum R n (fun r => rSum R n (fun s => R.mul (R.mul (R.mul (R.mul (R.mul (trC H P Pinv i p q) (P p p')) (P q q')) (R.mul (R.mul (trC H P Pinv j r s) (P r r')) (P s s'))) (H.m p' r' x)) (H.m q' s' y)))))))))
                · trans rSum R n (fun p => rSum R n (fun p' => rSum R n (fun q' => rSum R n (fun r' => rSum R n (fun s' =>
                      rSum R n (fun q => rSum R n (fun r => rSum R n (fun s => R.mul (R.mul (R.mul (R.mul (R.mul (trC H P Pinv i p q) (P p p')) (P q q')) (R.mul (R.mul (trC H P Pinv j r s) (P r r')) (P s s'))) (H.m p' r' x)) (H.m q' s' y)))))))))
                  · apply rSum_congr; intro p
                    rw [rSum_comm]; apply rSum_congr; intro p'; rw [rSum_comm]; apply rSum_congr; intro q'
                    rw [rSum_comm]; apply rSum_congr; intro r'; exact rSum_comm R n n _
                  · rw [rSum_comm]; apply rSum_congr; intro p'; rw [rSum_comm]; apply rSum_congr; intro q'
                    rw [rSum_comm]; apply rSum_congr; intro r'; exact rSum_comm R n n _
                · apply rSum_congr; intro p'; apply rSum_congr; intro q'; apply rSum_congr; intro r'; apply rSum_congr; intro s'
                  rw [rSum_mul_right, rSum_mul_right, rSum_mul_right]; apply rSum_congr; intro p
                  rw [rSum_mul_right, rSum_mul_right, rSum_mul_right]; apply rSum_congr; intro q
                  rw [rSum_mul_left, rSum_mul_right, rSum_mul_right]; apply rSum_congr; intro r
                  rw [rSum_mul_left, rSum_mul_right, rSum_mul_right]
        · trans rSum R n (fun p' => rSum R n (fun q' => rSum R n (fun r' => rSum R n (fun s' =>
              rSum R n (fun u => rSum R n (fun v =>
                R.mul (R.mul (P i u) (P j v))
                  (R.mul (R.mul (R.mul (H.c u p' q') (H.c v r' s')) (H.m p' r' x)) (H.m q' s' y))))))))
          · apply rSum_congr; intro p'; apply rSum_congr; intro q'; apply rSum_congr; intro r'; apply rSum_congr; intro s'
            rw [trC_push H hP i p' q', trC_push H hP j r' s', rSum_mul_right, rSum_mul_right, rSum_mul_right]
            apply rSum_congr; intro u
            rw [rSum_mul_left, rSum_mul_right, rSum_mul_right]; apply rSum_congr; intro v
            rw [mul_four_swap R (P i u) (H.c u p' q') (P j v) (H.c v r' s'),
                R.mul_assoc (R.mul (P i u) (P j v)), R.mul_assoc (R.mul (P i u) (P j v))]
          · -- Pull (u, v) to the outside!
            trans rSum R n (fun p' => rSum R n (fun q' => rSum R n (fun u => rSum R n (fun v =>
                rSum R n (fun r' => rSum R n (fun s' => R.mul (R.mul (P i u) (P j v)) (R.mul (R.mul (R.mul (H.c u p' q') (H.c v r' s')) (H.m p' r' x)) (H.m q' s' y))))))))
            · apply rSum_congr; intro p'; apply rSum_congr; intro q'
              trans rSum R n (fun r' => rSum R n (fun u => rSum R n (fun s' => rSum R n (fun v => R.mul (R.mul (P i u) (P j v)) (R.mul (R.mul (R.mul (H.c u p' q') (H.c v r' s')) (H.m p' r' x)) (H.m q' s' y))))))
              · apply rSum_congr; intro r'; exact rSum_comm R n n _
              · rw [rSum_comm]; apply rSum_congr; intro u
                trans rSum R n (fun r' => rSum R n (fun v => rSum R n (fun s' => R.mul (R.mul (P i u) (P j v)) (R.mul (R.mul (R.mul (H.c u p' q') (H.c v r' s')) (H.m p' r' x)) (H.m q' s' y)))))
                · apply rSum_congr; intro r'; exact rSum_comm R n n _
                · exact rSum_comm R n n _
            · trans rSum R n (fun p' => rSum R n (fun u => rSum R n (fun q' => rSum R n (fun v =>
                  rSum R n (fun r' => rSum R n (fun s' => R.mul (R.mul (P i u) (P j v)) (R.mul (R.mul (R.mul (H.c u p' q') (H.c v r' s')) (H.m p' r' x)) (H.m q' s' y))))))))
              · apply rSum_congr; intro p'; exact rSum_comm R n n _
              · rw [rSum_comm]; apply rSum_congr; intro u
                trans rSum R n (fun p' => rSum R n (fun v => rSum R n (fun q' =>
                    rSum R n (fun r' => rSum R n (fun s' => R.mul (R.mul (P i u) (P j v)) (R.mul (R.mul (R.mul (H.c u p' q') (H.c v r' s')) (H.m p' r' x)) (H.m q' s' y)))))))
                · apply rSum_congr; intro p'; exact rSum_comm R n n _
                · rw [rSum_comm]; apply rSum_congr; intro v
                  rw [rSum_mul_left]; apply rSum_congr; intro p'
                  rw [rSum_mul_left]; apply rSum_congr; intro q'
                  rw [rSum_mul_left]; apply rSum_congr; intro r'
                  exact (rSum_mul_left R n _ _).symm
    rw [hL, hR]
    apply rSum_congr; intro u; apply rSum_congr; intro v; rw [H.bialg_mul]
  bialg_unit := by
    apply mat2_eq_of_mul_right hP
    intro x y
    trans rSum R n (fun p => R.mul (trU H Pinv p) (rSum R n (fun a => rSum R n (fun b => R.mul (R.mul (trC H P Pinv p a b) (P a x)) (P b y)))))
    · trans rSum R n (fun a => rSum R n (fun b => rSum R n (fun p =>
          R.mul (trU H Pinv p) (R.mul (R.mul (trC H P Pinv p a b) (P a x)) (P b y)))))
      · apply rSum_congr; intro a; apply rSum_congr; intro b
        rw [rSum_mul_right, rSum_mul_right]; apply rSum_congr; intro p
        rw [R.mul_assoc, R.mul_assoc, ← R.mul_assoc (trC H P Pinv p a b)]
      · trans rSum R n (fun a => rSum R n (fun p => rSum R n (fun b => R.mul (trU H Pinv p) (R.mul (R.mul (trC H P Pinv p a b) (P a x)) (P b y)))))
        · apply rSum_congr; intro a; exact rSum_comm R n n _
        · rw [rSum_comm]; apply rSum_congr; intro p
          rw [rSum_mul_left]; apply rSum_congr; intro a; exact (rSum_mul_left R n _ _).symm
    · trans rSum R n (fun q => R.mul (rSum R n (fun p => R.mul (trU H Pinv p) (P p q))) (H.c q x y))
      · trans rSum R n (fun p => rSum R n (fun q => R.mul (R.mul (trU H Pinv p) (P p q)) (H.c q x y)))
        · apply rSum_congr; intro p; rw [trC_push H hP p x y, rSum_mul_left]; apply rSum_congr; intro q; exact (R.mul_assoc _ _ _).symm
        · rw [rSum_comm]; apply rSum_congr; intro q; exact (rSum_mul_right R n _ _).symm
      · trans R.mul (H.u x) (H.u y)
        · trans rSum R n (fun q => R.mul (H.u q) (H.c q x y))
          · apply rSum_congr; intro q; rw [trU_push H hP q]
          · exact H.bialg_unit x y
        · rw [← trU_push H hP x, ← trU_push H hP y]
          rw [rSum_mul_right]; apply rSum_congr; intro a
          rw [rSum_mul_left]; apply rSum_congr; intro b
          rw [mul_four_swap R (trU H Pinv a) (P a x) (trU H Pinv b) (P b y), ← R.mul_assoc]
  bialg_eps_mul := fun i j => by
    dsimp only [trEps]
    trans rSum R n (fun q => R.mul (rSum R n (fun p => R.mul (trM H P Pinv i j p) (P p q))) (H.eps q))
    · trans rSum R n (fun p => rSum R n (fun q => R.mul (R.mul (trM H P Pinv i j p) (P p q)) (H.eps q)))
      · apply rSum_congr; intro p; rw [rSum_mul_left]; apply rSum_congr; intro q; exact (R.mul_assoc _ _ _).symm
      · rw [rSum_comm]; apply rSum_congr; intro q; exact (rSum_mul_right R n _ _).symm
    · trans rSum R n (fun a => rSum R n (fun b => R.mul (R.mul (P i a) (P j b)) (rSum R n (fun q => R.mul (H.m a b q) (H.eps q)))))
      · trans rSum R n (fun q => rSum R n (fun a => rSum R n (fun b => R.mul (R.mul (P i a) (P j b)) (R.mul (H.m a b q) (H.eps q)))))
        · apply rSum_congr; intro q; rw [trM_push H hP i j q, rSum_mul_right]; apply rSum_congr; intro a
          rw [rSum_mul_right]; apply rSum_congr; intro b; exact R.mul_assoc _ _ _
        · rw [rSum_comm]; apply rSum_congr; intro a; rw [rSum_comm]; apply rSum_congr; intro b
          exact (rSum_mul_left R n _ _).symm
      · trans rSum R n (fun a => rSum R n (fun b => R.mul (R.mul (P i a) (H.eps a)) (R.mul (P j b) (H.eps b))))
        · apply rSum_congr; intro a; apply rSum_congr; intro b; rw [H.bialg_eps_mul, mul_four_swap]
        · rw [rSum_mul_right]; apply rSum_congr; intro a; exact (rSum_mul_left R n _ _).symm
  bialg_eps_unit := by
    dsimp only [trEps]
    trans rSum R n (fun q => R.mul (rSum R n (fun p => R.mul (trU H Pinv p) (P p q))) (H.eps q))
    · trans rSum R n (fun p => rSum R n (fun q => R.mul (R.mul (trU H Pinv p) (P p q)) (H.eps q)))
      · apply rSum_congr; intro p; rw [rSum_mul_left]; apply rSum_congr; intro q; exact (R.mul_assoc _ _ _).symm
      · rw [rSum_comm]; apply rSum_congr; intro q; exact (rSum_mul_right R n _ _).symm
    · trans rSum R n (fun q => R.mul (H.u q) (H.eps q))
      · apply rSum_congr; intro q; rw [trU_push H hP q]
      · exact H.bialg_eps_unit
  antipode_left := fun i => by
    apply vec_eq_of_mul_right hP
    intro w
    trans rSum R n (fun p => rSum R n (fun q => rSum R n (fun r =>
        R.mul (R.mul (trC H P Pinv i p q) (trS H P Pinv p r)) (rSum R n (fun k => R.mul (trM H P Pinv r q k) (P k w))))))
    · trans rSum R n (fun k => rSum R n (fun p => rSum R n (fun q => rSum R n (fun r =>
          R.mul (R.mul (trC H P Pinv i p q) (trS H P Pinv p r)) (R.mul (trM H P Pinv r q k) (P k w))))))
      · apply rSum_congr; intro k
        rw [rSum_mul_right]; apply rSum_congr; intro p
        rw [rSum_mul_right]; apply rSum_congr; intro q
        rw [rSum_mul_right]; apply rSum_congr; intro r; exact R.mul_assoc _ _ _
      · rw [rSum_comm]; apply rSum_congr; intro p; rw [rSum_comm]; apply rSum_congr; intro q
        rw [rSum_comm]; apply rSum_congr; intro r; exact (rSum_mul_left R n _ _).symm
    · trans rSum R n (fun a => rSum R n (fun b => R.mul (rSum R n (fun p => rSum R n (fun q =>
          R.mul (R.mul (trC H P Pinv i p q) (rSum R n (fun r => R.mul (trS H P Pinv p r) (P r a)))) (P q b)))) (H.m a b w)))
      · trans rSum R n (fun p => rSum R n (fun q => rSum R n (fun r => rSum R n (fun a => rSum R n (fun b =>
            R.mul (R.mul (R.mul (trC H P Pinv i p q) (R.mul (trS H P Pinv p r) (P r a))) (P q b)) (H.m a b w))))))
        · apply rSum_congr; intro p; apply rSum_congr; intro q; apply rSum_congr; intro r
          rw [trM_push H hP r q w, rSum_mul_left]; apply rSum_congr; intro a
          rw [rSum_mul_left]; apply rSum_congr; intro b
          rw [← R.mul_assoc, ← R.mul_assoc]; congr 1
          simp only [R.mul_assoc]
        · trans rSum R n (fun p => rSum R n (fun q => rSum R n (fun a => rSum R n (fun b =>
              R.mul (R.mul (R.mul (trC H P Pinv i p q) (rSum R n (fun r => R.mul (trS H P Pinv p r) (P r a)))) (P q b)) (H.m a b w)))))
          · apply rSum_congr; intro p; apply rSum_congr; intro q
            rw [rSum_comm]; apply rSum_congr; intro a; rw [rSum_comm]; apply rSum_congr; intro b
            rw [← rSum_mul_right, ← rSum_mul_right, ← rSum_mul_left]
          · trans rSum R n (fun p => rSum R n (fun a => rSum R n (fun b => rSum R n (fun q => R.mul (R.mul (R.mul (trC H P Pinv i p q) (rSum R n (fun r => R.mul (trS H P Pinv p r) (P r a)))) (P q b)) (H.m a b w)))))
            · apply rSum_congr; intro p; rw [rSum_comm]; apply rSum_congr; intro a; exact rSum_comm R n n _
            · rw [rSum_comm]; apply rSum_congr; intro a; rw [rSum_comm]; apply rSum_congr; intro b
              rw [rSum_mul_right]; apply rSum_congr; intro p; exact (rSum_mul_right R n _ _).symm
      · trans rSum R n (fun u => R.mul (P i u) (rSum R n (fun x => rSum R n (fun b => rSum R n (fun a =>
            R.mul (R.mul (H.c u x b) (H.S x a)) (H.m a b w))))))
        · trans rSum R n (fun a => rSum R n (fun b => rSum R n (fun x =>
              R.mul (R.mul (rSum R n (fun p => rSum R n (fun q => R.mul (R.mul (trC H P Pinv i p q) (P p x)) (P q b)))) (H.S x a)) (H.m a b w))))
          · apply rSum_congr; intro a; apply rSum_congr; intro b
            trans rSum R n (fun p => rSum R n (fun q => rSum R n (fun x =>
                R.mul (R.mul (R.mul (R.mul (trC H P Pinv i p q) (P p x)) (P q b)) (H.S x a)) (H.m a b w))))
            · rw [rSum_mul_right]; apply rSum_congr; intro p
              rw [rSum_mul_right]; apply rSum_congr; intro q
              rw [trS_push H hP p a, rSum_mul_left, rSum_mul_right, rSum_mul_right]; apply rSum_congr; intro x
              congr 1; rw [← R.mul_assoc (trC H P Pinv i p q),
                           R.mul_assoc (R.mul (trC H P Pinv i p q) (P p x)), R.mul_comm (H.S x a) (P q b), ← R.mul_assoc]
            · trans rSum R n (fun p => rSum R n (fun x => rSum R n (fun q => R.mul (R.mul (R.mul (R.mul (trC H P Pinv i p q) (P p x)) (P q b)) (H.S x a)) (H.m a b w))))
              · apply rSum_congr; intro p; exact rSum_comm R n n _
              · rw [rSum_comm]; apply rSum_congr; intro x
                rw [rSum_mul_right, rSum_mul_right]; apply rSum_congr; intro p
                rw [rSum_mul_right, rSum_mul_right]
          · trans rSum R n (fun a => rSum R n (fun b => rSum R n (fun x => rSum R n (fun u =>
                R.mul (P i u) (R.mul (R.mul (H.c u x b) (H.S x a)) (H.m a b w))))))
            · apply rSum_congr; intro a; apply rSum_congr; intro b; apply rSum_congr; intro x
              rw [trC_push H hP i x b, rSum_mul_right, rSum_mul_right]; apply rSum_congr; intro u
              simp only [R.mul_assoc]
            · trans rSum R n (fun a => rSum R n (fun b => rSum R n (fun u => rSum R n (fun x => R.mul (P i u) (R.mul (R.mul (H.c u x b) (H.S x a)) (H.m a b w))))))
              · apply rSum_congr; intro a; apply rSum_congr; intro b; exact rSum_comm R n n _
              · trans rSum R n (fun a => rSum R n (fun u => rSum R n (fun b => rSum R n (fun x => R.mul (P i u) (R.mul (R.mul (H.c u x b) (H.S x a)) (H.m a b w))))))
                · apply rSum_congr; intro a; exact rSum_comm R n n _
                · rw [rSum_comm]; apply rSum_congr; intro u
                  rw [rSum_mul_left]
                  trans rSum R n (fun a => rSum R n (fun x => rSum R n (fun b => R.mul (P i u) (R.mul (R.mul (H.c u x b) (H.S x a)) (H.m a b w)))))
                  · apply rSum_congr; intro a; exact rSum_comm R n n _
                  · rw [rSum_comm]; apply rSum_congr; intro x
                    rw [rSum_mul_left, rSum_comm]; apply rSum_congr; intro b
                    exact (rSum_mul_left R n _ _).symm
                  -- Wait: pull P i u out of x and b too:
        · --Wait: we will fold the outer P i u directly!
          trans rSum R n (fun u => R.mul (P i u) (R.mul (H.eps u) (H.u w)))
          · apply rSum_congr; intro u; rw [H.antipode_left]
          · rw [← trU_push H hP w]
            dsimp only [trEps]
            trans rSum R n (fun u => rSum R n (fun k => R.mul (R.mul (R.mul (P i u) (H.eps u)) (trU H Pinv k)) (P k w)))
            · apply rSum_congr; intro u; rw [rSum_mul_left, rSum_mul_left]; apply rSum_congr; intro k; simp only [R.mul_assoc]
            · rw [rSum_comm]; apply rSum_congr; intro k; rw [← rSum_mul_right, ← rSum_mul_right]
  antipode_right := fun i => by
    apply vec_eq_of_mul_right hP
    intro w
    trans rSum R n (fun p => rSum R n (fun q => rSum R n (fun r =>
        R.mul (R.mul (trC H P Pinv i p q) (trS H P Pinv q r)) (rSum R n (fun k => R.mul (trM H P Pinv p r k) (P k w))))))
    · trans rSum R n (fun k => rSum R n (fun p => rSum R n (fun q => rSum R n (fun r =>
          R.mul (R.mul (trC H P Pinv i p q) (trS H P Pinv q r)) (R.mul (trM H P Pinv p r k) (P k w))))))
      · apply rSum_congr; intro k
        rw [rSum_mul_right]; apply rSum_congr; intro p
        rw [rSum_mul_right]; apply rSum_congr; intro q
        rw [rSum_mul_right]; apply rSum_congr; intro r; exact R.mul_assoc _ _ _
      · rw [rSum_comm]; apply rSum_congr; intro p; rw [rSum_comm]; apply rSum_congr; intro q
        rw [rSum_comm]; apply rSum_congr; intro r; exact (rSum_mul_left R n _ _).symm
    · trans rSum R n (fun a => rSum R n (fun b => R.mul (rSum R n (fun p => rSum R n (fun q =>
          R.mul (R.mul (trC H P Pinv i p q) (P p a)) (rSum R n (fun r => R.mul (trS H P Pinv q r) (P r b)))))) (H.m a b w)))
      · trans rSum R n (fun p => rSum R n (fun q => rSum R n (fun r => rSum R n (fun a => rSum R n (fun b =>
            R.mul (R.mul (R.mul (trC H P Pinv i p q) (P p a)) (R.mul (trS H P Pinv q r) (P r b))) (H.m a b w))))))
        · apply rSum_congr; intro p; apply rSum_congr; intro q; apply rSum_congr; intro r
          rw [trM_push H hP p r w, rSum_mul_left]; apply rSum_congr; intro a
          rw [rSum_mul_left]; apply rSum_congr; intro b
          rw [← R.mul_assoc, mul_four_swap]
        · trans rSum R n (fun p => rSum R n (fun q => rSum R n (fun a => rSum R n (fun b =>
              R.mul (R.mul (R.mul (trC H P Pinv i p q) (P p a)) (rSum R n (fun r => R.mul (trS H P Pinv q r) (P r b)))) (H.m a b w)))))
          · apply rSum_congr; intro p; apply rSum_congr; intro q
            rw [rSum_comm]; apply rSum_congr; intro a; rw [rSum_comm]; apply rSum_congr; intro b
            rw [← rSum_mul_right, ← rSum_mul_left]
          · trans rSum R n (fun p => rSum R n (fun a => rSum R n (fun b => rSum R n (fun q => R.mul (R.mul (R.mul (trC H P Pinv i p q) (P p a)) (rSum R n (fun r => R.mul (trS H P Pinv q r) (P r b)))) (H.m a b w)))))
            · apply rSum_congr; intro p; rw [rSum_comm]; apply rSum_congr; intro a; exact rSum_comm R n n _
            · rw [rSum_comm]; apply rSum_congr; intro a; rw [rSum_comm]; apply rSum_congr; intro b
              rw [rSum_mul_right]; apply rSum_congr; intro p; exact (rSum_mul_right R n _ _).symm
      · trans rSum R n (fun u => R.mul (P i u) (rSum R n (fun a => rSum R n (fun y => rSum R n (fun b =>
            R.mul (R.mul (H.c u a y) (H.S y b)) (H.m a b w))))))
        · trans rSum R n (fun a => rSum R n (fun b => rSum R n (fun y =>
              R.mul (R.mul (rSum R n (fun p => rSum R n (fun q => R.mul (R.mul (trC H P Pinv i p q) (P p a)) (P q y)))) (H.S y b)) (H.m a b w))))
          · apply rSum_congr; intro a; apply rSum_congr; intro b
            trans rSum R n (fun p => rSum R n (fun q => rSum R n (fun y =>
                R.mul (R.mul (R.mul (R.mul (trC H P Pinv i p q) (P p a)) (P q y)) (H.S y b)) (H.m a b w))))
            · rw [rSum_mul_right]; apply rSum_congr; intro p
              rw [rSum_mul_right]; apply rSum_congr; intro q
              rw [trS_push H hP q b, rSum_mul_left, rSum_mul_right]; apply rSum_congr; intro y
              congr 1; exact (R.mul_assoc _ _ _).symm
            · trans rSum R n (fun p => rSum R n (fun y => rSum R n (fun q => R.mul (R.mul (R.mul (R.mul (trC H P Pinv i p q) (P p a)) (P q y)) (H.S y b)) (H.m a b w))))
              · apply rSum_congr; intro p; exact rSum_comm R n n _
              · rw [rSum_comm]; apply rSum_congr; intro y
                rw [rSum_mul_right, rSum_mul_right]; apply rSum_congr; intro p
                rw [rSum_mul_right, rSum_mul_right]
          · trans rSum R n (fun a => rSum R n (fun b => rSum R n (fun y => rSum R n (fun u =>
                R.mul (P i u) (R.mul (R.mul (H.c u a y) (H.S y b)) (H.m a b w))))))
            · apply rSum_congr; intro a; apply rSum_congr; intro b; apply rSum_congr; intro y
              rw [trC_push H hP i a y, rSum_mul_right, rSum_mul_right]; apply rSum_congr; intro u
              simp only [R.mul_assoc]
            · trans rSum R n (fun a => rSum R n (fun b => rSum R n (fun u => rSum R n (fun y => R.mul (P i u) (R.mul (R.mul (H.c u a y) (H.S y b)) (H.m a b w))))))
              · apply rSum_congr; intro a; apply rSum_congr; intro b; exact rSum_comm R n n _
              · trans rSum R n (fun a => rSum R n (fun u => rSum R n (fun b => rSum R n (fun y => R.mul (P i u) (R.mul (R.mul (H.c u a y) (H.S y b)) (H.m a b w))))))
                · apply rSum_congr; intro a; exact rSum_comm R n n _
                · rw [rSum_comm]; apply rSum_congr; intro u
                  rw [rSum_mul_left]; apply rSum_congr; intro a
                  rw [rSum_comm, rSum_mul_left]; apply rSum_congr; intro y
                  exact (rSum_mul_left R n _ _).symm
        · trans rSum R n (fun u => R.mul (P i u) (R.mul (H.eps u) (H.u w)))
          · apply rSum_congr; intro u; rw [H.antipode_right]
          · rw [← trU_push H hP w]
            dsimp only [trEps]
            trans rSum R n (fun u => rSum R n (fun k => R.mul (R.mul (R.mul (P i u) (H.eps u)) (trU H Pinv k)) (P k w)))
            · apply rSum_congr; intro u; rw [rSum_mul_left, rSum_mul_left]; apply rSum_congr; intro k; simp only [R.mul_assoc]
            · rw [rSum_comm]; apply rSum_congr; intro k; rw [← rSum_mul_right, ← rSum_mul_right]

private theorem transportHopf_isIso {R : CommRingData} {n : Nat}
    (H : FreeHopfAlg R n) (P Pinv : Fin n -> Fin n -> R.α) (hP : IsInvMat R P Pinv) :
    IsHopfIso (transportHopf H P Pinv hP) H P Pinv :=
  ⟨hP, trM_push H hP, trU_push H hP, trC_push H hP, fun _ => rfl, trS_push H hP⟩

private theorem effective_descent (E : GaloisExt) {n : Nat}
    (H0 : FreeHopfAlg E.k n) (HL0 : FreeHopfAlg E.L n)
    (hBC0 : IsBaseChange E.iota H0 HL0)
    (c : Cocycle1 E HL0) (P Pinv : Fin n -> Fin n -> E.L.α)
    (hP : IsInvMat E.L P Pinv)
    (hsplit : ∀ σ, c.val σ = matMul E.L (actMat E σ Pinv) P) :
    ∃ (F : HopfForm E HL0),
      F.triv.mat = P ∧ F.triv.inv = Pinv ∧ formCocycleMat E F = c.val := by
  let HL' := transportHopf HL0 P Pinv hP
  have hPiso : IsHopfIso HL' HL0 P Pinv := transportHopf_isIso HL0 P Pinv hP
  have hactPinv : ∀ σ, actMat E σ Pinv = matMul E.L (c.val σ) Pinv := by
    intro σ
    rw [hsplit σ, matMul_assoc, hP.1, matMul_delta_right]
  have hactP : ∀ σ, actMat E σ P = matMul E.L P (c.inv σ) := by
    intro σ
    have hciso := c.isCocycle.1 σ
    have h1 : matMul E.L (actMat E σ P) (c.val σ) = P := by
      rw [hsplit σ, ← matMul_assoc, ← actMat_matMul, hP.1, actMat_delta, matMul_delta_left]
    calc actMat E σ P
        = matMul E.L (actMat E σ P) (rDelta E.L) := (matMul_delta_right E.L _).symm
      _ = matMul E.L (actMat E σ P) (matMul E.L (c.val σ) (c.inv σ)) := by rw [hciso.1.1]
      _ = matMul E.L (matMul E.L (actMat E σ P) (c.val σ)) (c.inv σ) := (matMul_assoc E.L _ _ _).symm
      _ = matMul E.L P (c.inv σ) := by rw [h1]
  have hActIso : ∀ σ, IsHopfIso HL' HL0 (actMat E σ P) (actMat E σ Pinv) := by
    intro σ
    rw [hactP σ, hactPinv σ]
    exact isHopfIso_comp hPiso (isHopfIso_symm (c.isCocycle.1 σ))
  -- G-invariance of all 5 structure tensors of HL' via vec_eq_of_mul_right / mat2_eq_of_mul_right!
  have hInv_m : ∀ σ i j k, E.act σ (HL'.m i j k) = HL'.m i j k := by
    intro σ i j
    apply vec_eq_of_mul_right (actMat_isInv E σ hP)
    intro q
    rw [(hActIso σ).2.1 i j q]
    have hact_m : ∀ p, E.act σ (HL'.m i j p) = trM HL0 (actMat E σ P) (actMat E σ Pinv) i j p := by
      intro p; dsimp only [HL', transportHopf, trM, actMat]
      simp only [act_rSum, E.act_mul_ring, hBC0.1, E.act_iota]
    trans rSum E.L n (fun p => E.L.mul (trM HL0 (actMat E σ P) (actMat E σ Pinv) i j p) (actMat E σ P p q))
    · apply rSum_congr; intro p; rw [hact_m p]
    · exact trM_push HL0 (actMat_isInv E σ hP) i j q
  have hInv_u : ∀ σ k, E.act σ (HL'.u k) = HL'.u k := by
    intro σ
    apply vec_eq_of_mul_right (actMat_isInv E σ hP)
    intro q
    rw [(hActIso σ).2.2.1 q]
    have hact_u : ∀ i, E.act σ (HL'.u i) = trU HL0 (actMat E σ Pinv) i := by
      intro i; dsimp only [HL', transportHopf, trU, actMat]
      simp only [act_rSum, E.act_mul_ring, hBC0.2.1, E.act_iota]
    trans rSum E.L n (fun i => E.L.mul (trU HL0 (actMat E σ Pinv) i) (actMat E σ P i q))
    · apply rSum_congr; intro i; rw [hact_u i]
    · exact trU_push HL0 (actMat_isInv E σ hP) q
  have hInv_c : ∀ σ i a b, E.act σ (HL'.c i a b) = HL'.c i a b := by
    intro σ i
    apply mat2_eq_of_mul_right (actMat_isInv E σ hP)
    intro x y
    rw [(hActIso σ).2.2.2.1 i x y]
    have hact_c : ∀ a b, E.act σ (HL'.c i a b) = trC HL0 (actMat E σ P) (actMat E σ Pinv) i a b := by
      intro a b; dsimp only [HL', transportHopf, trC, actMat]
      simp only [act_rSum, E.act_mul_ring, hBC0.2.2.1, E.act_iota]
    trans rSum E.L n (fun a => rSum E.L n (fun b =>
        E.L.mul (E.L.mul (trC HL0 (actMat E σ P) (actMat E σ Pinv) i a b) (actMat E σ P a x)) (actMat E σ P b y)))
    · apply rSum_congr; intro a; apply rSum_congr; intro b; rw [hact_c a b]
    · exact trC_push HL0 (actMat_isInv E σ hP) i x y
  have hInv_eps : ∀ σ i, E.act σ (HL'.eps i) = HL'.eps i := by
    intro σ i
    have hact_eps : E.act σ (HL'.eps i) = rSum E.L n (fun j => E.L.mul (actMat E σ P i j) (HL0.eps j)) := by
      dsimp only [HL', transportHopf, trEps, actMat]
      simp only [act_rSum, E.act_mul_ring, hBC0.2.2.2.1, E.act_iota]
    rw [hact_eps]
    exact (hActIso σ).2.2.2.2.1 i
  have hInv_S : ∀ σ i k, E.act σ (HL'.S i k) = HL'.S i k := by
    intro σ i
    apply vec_eq_of_mul_right (actMat_isInv E σ hP)
    intro q
    rw [(hActIso σ).2.2.2.2.2 i q]
    have hact_S : ∀ p, E.act σ (HL'.S i p) = trS HL0 (actMat E σ P) (actMat E σ Pinv) i p := by
      intro p; dsimp only [HL', transportHopf, trS, actMat]
      simp only [act_rSum, E.act_mul_ring, hBC0.2.2.2.2, E.act_iota]
    trans rSum E.L n (fun p => E.L.mul (trS HL0 (actMat E σ P) (actMat E σ Pinv) i p) (actMat E σ P p q))
    · apply rSum_congr; intro p; rw [hact_S p]
    · exact trS_push HL0 (actMat_isInv E σ hP) i q
  let mk : Fin n -> Fin n -> Fin n -> E.k.α := fun i j k => E.retract (HL'.m i j k) (fun σ => hInv_m σ i j k)
  let uk : Fin n -> E.k.α := fun i => E.retract (HL'.u i) (fun σ => hInv_u σ i)
  let ck : Fin n -> Fin n -> Fin n -> E.k.α := fun i a b => E.retract (HL'.c i a b) (fun σ => hInv_c σ i a b)
  let epsk : Fin n -> E.k.α := fun i => E.retract (HL'.eps i) (fun σ => hInv_eps σ i)
  let Sk : Fin n -> Fin n -> E.k.α := fun i j => E.retract (HL'.S i j) (fun σ => hInv_S σ i j)
  have hmk : ∀ i j k, E.iota.toFun (mk i j k) = HL'.m i j k := fun i j k => E.iota_retract _ _
  have huk : ∀ i, E.iota.toFun (uk i) = HL'.u i := fun i => E.iota_retract _ _
  have hck : ∀ i a b, E.iota.toFun (ck i a b) = HL'.c i a b := fun i a b => E.iota_retract _ _
  have hepsk : ∀ i, E.iota.toFun (epsk i) = HL'.eps i := fun i => E.iota_retract _ _
  have hSk : ∀ i j, E.iota.toFun (Sk i j) = HL'.S i j := fun i j => E.iota_retract _ _
  let Hk : FreeHopfAlg E.k n := {
    m := mk, u := uk, c := ck, eps := epsk, S := Sk,
    assoc := fun i j k l => by
      apply E.iota_inj; simp only [map_rSum, E.iota.map_mul, hmk]; exact HL'.assoc i j k l
    left_unit := fun j k => by
      apply E.iota_inj; simp only [map_rSum, E.iota.map_mul, map_rDelta, huk, hmk]; exact HL'.left_unit j k
    right_unit := fun i k => by
      apply E.iota_inj; simp only [map_rSum, E.iota.map_mul, map_rDelta, huk, hmk]; exact HL'.right_unit i k
    coassoc := fun i j k l => by
      apply E.iota_inj; simp only [map_rSum, E.iota.map_mul, hck]; exact HL'.coassoc i j k l
    left_counit := fun i k => by
      apply E.iota_inj; simp only [map_rSum, E.iota.map_mul, map_rDelta, hepsk, hck]; exact HL'.left_counit i k
    right_counit := fun i j => by
      apply E.iota_inj; simp only [map_rSum, E.iota.map_mul, map_rDelta, hepsk, hck]; exact HL'.right_counit i j
    bialg_mul := fun i j a b => by
      apply E.iota_inj; simp only [map_rSum, E.iota.map_mul, hmk, hck]; exact HL'.bialg_mul i j a b
    bialg_unit := fun a b => by
      apply E.iota_inj; simp only [map_rSum, E.iota.map_mul, huk, hck]; exact HL'.bialg_unit a b
    bialg_eps_mul := fun i j => by
      apply E.iota_inj; simp only [map_rSum, E.iota.map_mul, hmk, hepsk]; exact HL'.bialg_eps_mul i j
    bialg_eps_unit := by
      apply E.iota_inj; simp only [map_rSum, E.iota.map_mul, E.iota.map_one, huk, hepsk]; exact HL'.bialg_eps_unit
    antipode_left := fun i k => by
      apply E.iota_inj; simp only [map_rSum, E.iota.map_mul, hck, hSk, hmk, hepsk, huk]; exact HL'.antipode_left i k
    antipode_right := fun i k => by
      apply E.iota_inj; simp only [map_rSum, E.iota.map_mul, hck, hSk, hmk, hepsk, huk]; exact HL'.antipode_right i k
  }
  have hBC' : IsBaseChange E.iota Hk HL' :=
    ⟨fun i j k => (hmk i j k).symm, fun i => (huk i).symm, fun i a b => (hck i a b).symm,
     fun i => (hepsk i).symm, fun i j => (hSk i j).symm⟩
  refine ⟨⟨Hk, HL', hBC', ⟨P, Pinv, hPiso⟩⟩, rfl, rfl, ?_⟩
  funext σ
  exact (hsplit σ).symm

-- Assemble Part 1 using Sections 4 & 5.
private theorem part1_proof (E : GaloisExt) (n : Nat) (H0 : FreeHopfAlg E.k n) :
    ∃ (HL0 : FreeHopfAlg E.L n),
      IsBaseChange E.iota H0 HL0 ∧
      (∀ F : HopfForm E HL0,
        IsCocycle1 E HL0 (formCocycleMat E F) (formCocycleInv E F)) ∧
      (∃ (Φ : FormClasses E HL0 -> H1 E HL0)
         (trivF : HopfForm E HL0)
         (trivC : Cocycle1 E HL0),
        trivF.form = H0 ∧
        trivC.val = trivialCocycleMat E n ∧
        (∀ (F : HopfForm E HL0)
           (hc : IsCocycle1 E HL0 (formCocycleMat E F) (formCocycleInv E F)),
          Φ (Quot.mk _ F) = Quot.mk _ ⟨formCocycleMat E F, formCocycleInv E F, hc⟩) ∧
        Φ (Quot.mk _ trivF) = Quot.mk _ trivC ∧
        (∀ x y : FormClasses E HL0, Φ x = Φ y -> x = y) ∧
        (∀ F : HopfForm E HL0,
          Nonempty (HopfIso F.form H0) ↔
          Cohomologous E HL0 (formCocycleMat E F) (trivialCocycleMat E n)) ∧
        (HasGLDescent E n -> ∀ z : H1 E HL0, ∃ x : FormClasses E HL0, Φ x = z)) := by
  let HL0 := baseChange E.iota H0
  have hBC0 : IsBaseChange E.iota H0 HL0 := isBaseChange_baseChange E.iota H0
  have hCoc : ∀ F : HopfForm E HL0, IsCocycle1 E HL0 (formCocycleMat E F) (formCocycleInv E F) :=
    fun F => formCocycle_isCocycle1 E hBC0 F
  let Φ : FormClasses E HL0 -> H1 E HL0 :=
    Quot.lift (fun F => Quot.mk _ ⟨formCocycleMat E F, formCocycleInv E F, hCoc F⟩)
      (fun _ _ h => Quot.sound (formEquiv_implies_cohom E h))
  let trivF : HopfForm E HL0 := ⟨H0, HL0, hBC0, ⟨rDelta E.L, rDelta E.L, isHopfIso_refl HL0⟩⟩
  have hTrivCoc : IsCocycle1 E HL0 (trivialCocycleMat E n) (trivialCocycleMat E n) := by
    refine ⟨fun _ => isHopfIso_refl HL0, fun σ _ => ?_⟩
    dsimp only [trivialCocycleMat]
    rw [actMat_delta, matMul_delta_left]
  let trivC : Cocycle1 E HL0 := ⟨trivialCocycleMat E n, trivialCocycleMat E n, hTrivCoc⟩
  have hTrivEq : formCocycleMat E trivF = trivialCocycleMat E n := by
    funext σ
    dsimp only [formCocycleMat, trivF, trivialCocycleMat]
    rw [actMat_delta, matMul_delta_left]
  refine ⟨HL0, hBC0, hCoc, Φ, trivF, trivC, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro F hc; rfl
  · change Quot.mk _ ⟨formCocycleMat E trivF, formCocycleInv E trivF, hCoc trivF⟩ = Quot.mk _ trivC
    apply Quot.sound
    change Cohomologous E HL0 (formCocycleMat E trivF) (trivialCocycleMat E n)
    rw [hTrivEq]
    exact cohom_refl E HL0 _
  · intro x y
    refine @Quot.ind _ _ (fun x => ∀ y, Φ x = Φ y -> x = y)
      (fun F1 y => @Quot.ind _ _ (fun y => Φ (Quot.mk _ F1) = Φ y -> Quot.mk _ F1 = y)
        (fun F2 hq => Quot.sound (cohom_implies_formEquiv E (quot_cohom_exact E hq))) y) x y
  · intro F
    constructor
    · intro hIso
      have hCoh := formEquiv_implies_cohom E (F1 := F) (F2 := trivF) hIso
      rw [hTrivEq] at hCoh
      exact hCoh
    · intro hCoh
      rw [← hTrivEq] at hCoh
      exact cohom_implies_formEquiv E hCoh
  · intro hGL z
    refine @Quot.ind _ _ (fun z => ∃ x : FormClasses E HL0, Φ x = z) (fun c => ?_) z
    rcases hGL c.val c.inv (fun σ => (c.isCocycle.1 σ).1) c.isCocycle.2 with ⟨P, Pinv, hP, hsplit⟩
    rcases effective_descent E H0 HL0 hBC0 c P Pinv hP hsplit with ⟨F, _, _, hFc⟩
    refine ⟨Quot.mk _ F, ?_⟩
    change Quot.mk _ ⟨formCocycleMat E F, formCocycleInv E F, hCoc F⟩ = Quot.mk _ c
    apply Quot.sound
    change Cohomologous E HL0 (formCocycleMat E F) c.val
    rw [hFc]
    exact cohom_refl E HL0 c.val

-- ============================================================================
-- Section 6: Part 3 — Concrete non-degenerate witness over F_9 / F_3
-- ============================================================================

-- Constructive Decidable instance for universal quantification over Fin 3 x Fin 3.
private instance instDecidableForallProdFin3 {P : Fin 3 × Fin 3 -> Prop}
    [∀ x, Decidable (P x)] : Decidable (∀ x : Fin 3 × Fin 3, P x) :=
  if h : ∀ a : Fin 3, ∀ b : Fin 3, P (a, b) then
    isTrue (fun ⟨a, b⟩ => h a b)
  else
    isFalse (fun hAll => h (fun a b => hAll (a, b)))

private def f3Add (a b : Fin 3) : Fin 3 := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
private def f3Neg (a : Fin 3) : Fin 3 := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩
private def f3Mul (a b : Fin 3) : Fin 3 := ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩

private def F3Ring : CommRingData where
  α := Fin 3
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add := f3Add
  neg := f3Neg
  mul := f3Mul
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_comm := by decide
  left_distrib := by decide
  right_distrib := by decide

private def f9Add (x y : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  (f3Add x.1 y.1, f3Add x.2 y.2)
private def f9Neg (x : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  (f3Neg x.1, f3Neg x.2)
private def f9Mul (x y : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  (f3Add (f3Mul x.1 y.1) (f3Neg (f3Mul x.2 y.2)),
   f3Add (f3Mul x.1 y.2) (f3Mul x.2 y.1))

private def F9Ring : CommRingData where
  α := Fin 3 × Fin 3
  zero := (⟨0, by decide⟩, ⟨0, by decide⟩)
  one := (⟨1, by decide⟩, ⟨0, by decide⟩)
  add := f9Add
  neg := f9Neg
  mul := f9Mul
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_comm := by decide
  left_distrib := by decide
  right_distrib := by decide

private def iotaF3F9 : RingHomData F3Ring F9Ring where
  toFun := fun a => (a, ⟨0, by decide⟩)
  map_zero := rfl
  map_one := rfl
  map_add := by dsimp only [F3Ring, F9Ring]; decide
  map_mul := by dsimp only [F3Ring, F9Ring]; decide

private def actF9 (σ : Bool) (x : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  if σ then (x.1, f3Neg x.2) else x

private theorem f9_fix_second (x : Fin 3 × Fin 3) (h : actF9 true x = x) :
    (x.1, (⟨0, by decide⟩ : Fin 3)) = x := by
  have hall : ∀ y : Fin 3 × Fin 3, actF9 true y = y -> (y.1, (⟨0, by decide⟩ : Fin 3)) = y := by decide
  exact hall x h

private def galF9F3 : GaloisExt where
  k := F3Ring
  L := F9Ring
  G := Bool
  gone := false
  gmul := xor
  ginv := id
  gmul_assoc := by decide
  gone_mul := by decide
  gmul_one := by decide
  gmul_left_inv := by decide
  gmul_right_inv := by decide
  iota := iotaF3F9
  iota_inj := by dsimp only [F3Ring, F9Ring, iotaF3F9]; decide
  act := actF9
  act_one := by dsimp only [F9Ring]; decide
  act_mul := by dsimp only [F9Ring]; decide
  act_zero := by dsimp only [F9Ring]; decide
  act_one_ring := by dsimp only [F9Ring]; decide
  act_add := by dsimp only [F9Ring]; decide
  act_mul_ring := by dsimp only [F9Ring]; decide
  act_iota := by dsimp only [F3Ring, F9Ring, iotaF3F9]; decide
  retract := fun x _ => x.1
  iota_retract := fun x h => f9_fix_second x (h true)

-- H0 = F_3[C_3]
private def H0_F3 : FreeHopfAlg F3Ring 3 where
  m := fun i j k => if (i.val + j.val) % 3 = k.val then ⟨1, by decide⟩ else ⟨0, by decide⟩
  u := fun i => if i.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  c := fun i a b => if i = a ∧ i = b then ⟨1, by decide⟩ else ⟨0, by decide⟩
  eps := fun _ => ⟨1, by decide⟩
  S := fun i j => if (i.val + j.val) % 3 = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  assoc := by dsimp only [F3Ring, rSum]; decide
  left_unit := by dsimp only [F3Ring, rSum, rDelta]; decide
  right_unit := by dsimp only [F3Ring, rSum, rDelta]; decide
  coassoc := by dsimp only [F3Ring, rSum]; decide
  left_counit := by dsimp only [F3Ring, rSum, rDelta]; decide
  right_counit := by dsimp only [F3Ring, rSum, rDelta]; decide
  bialg_mul := by dsimp only [F3Ring, rSum]; decide
  bialg_unit := by dsimp only [F3Ring, rSum]; decide
  bialg_eps_mul := by dsimp only [F3Ring, rSum]; decide
  bialg_eps_unit := by dsimp only [F3Ring, rSum]; decide
  antipode_left := by dsimp only [F3Ring, rSum]; decide
  antipode_right := by dsimp only [F3Ring, rSum]; decide

-- H1 = twisted F_3-form of F_3[C_3] (v0 = 1, v1 = g + g^2, v2 = i(g - g^2))
private def H1_m (i j k : Fin 3) : Fin 3 :=
  match i.val, j.val, k.val with
  | 0, 0, 0 => ⟨1, by decide⟩
  | 0, 1, 1 => ⟨1, by decide⟩
  | 0, 2, 2 => ⟨1, by decide⟩
  | 1, 0, 1 => ⟨1, by decide⟩
  | 2, 0, 2 => ⟨1, by decide⟩
  | 1, 1, 0 => ⟨2, by decide⟩
  | 1, 1, 1 => ⟨1, by decide⟩
  | 1, 2, 2 => ⟨2, by decide⟩
  | 2, 1, 2 => ⟨2, by decide⟩
  | 2, 2, 0 => ⟨2, by decide⟩
  | 2, 2, 1 => ⟨2, by decide⟩
  | _, _, _ => ⟨0, by decide⟩

private def H1_c (i a b : Fin 3) : Fin 3 :=
  match i.val, a.val, b.val with
  | 0, 0, 0 => ⟨1, by decide⟩
  | 1, 1, 1 => ⟨2, by decide⟩
  | 1, 2, 2 => ⟨1, by decide⟩
  | 2, 1, 2 => ⟨2, by decide⟩
  | 2, 2, 1 => ⟨2, by decide⟩
  | _, _, _ => ⟨0, by decide⟩

private def H1_eps (i : Fin 3) : Fin 3 :=
  match i.val with
  | 0 => ⟨1, by decide⟩
  | 1 => ⟨2, by decide⟩
  | _ => ⟨0, by decide⟩

private def H1_S (i j : Fin 3) : Fin 3 :=
  match i.val, j.val with
  | 0, 0 => ⟨1, by decide⟩
  | 1, 1 => ⟨1, by decide⟩
  | 2, 2 => ⟨2, by decide⟩
  | _, _ => ⟨0, by decide⟩

private def H1_F3 : FreeHopfAlg F3Ring 3 where
  m := H1_m
  u := fun i => if i.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  c := H1_c
  eps := H1_eps
  S := H1_S
  assoc := by dsimp only [F3Ring, rSum]; decide
  left_unit := by dsimp only [F3Ring, rSum, rDelta]; decide
  right_unit := by dsimp only [F3Ring, rSum, rDelta]; decide
  coassoc := by dsimp only [F3Ring, rSum]; decide
  left_counit := by dsimp only [F3Ring, rSum, rDelta]; decide
  right_counit := by dsimp only [F3Ring, rSum, rDelta]; decide
  bialg_mul := by dsimp only [F3Ring, rSum]; decide
  bialg_unit := by dsimp only [F3Ring, rSum]; decide
  bialg_eps_mul := by dsimp only [F3Ring, rSum]; decide
  bialg_eps_unit := by dsimp only [F3Ring, rSum]; decide
  antipode_left := by dsimp only [F3Ring, rSum]; decide
  antipode_right := by dsimp only [F3Ring, rSum]; decide

-- Trivialization matrix P : (H1_F3)_F9 -> (H0_F3)_F9 and its inverse Pinv.
private def P_F9 (i j : Fin 3) : Fin 3 × Fin 3 :=
  match i.val, j.val with
  | 0, 0 => (⟨1, by decide⟩, ⟨0, by decide⟩)
  | 1, 1 => (⟨1, by decide⟩, ⟨0, by decide⟩)
  | 1, 2 => (⟨1, by decide⟩, ⟨0, by decide⟩)
  | 2, 1 => (⟨0, by decide⟩, ⟨1, by decide⟩)
  | 2, 2 => (⟨0, by decide⟩, ⟨2, by decide⟩)
  | _, _ => (⟨0, by decide⟩, ⟨0, by decide⟩)

private def Pinv_F9 (i j : Fin 3) : Fin 3 × Fin 3 :=
  match i.val, j.val with
  | 0, 0 => (⟨1, by decide⟩, ⟨0, by decide⟩)
  | 1, 1 => (⟨2, by decide⟩, ⟨0, by decide⟩)
  | 1, 2 => (⟨0, by decide⟩, ⟨1, by decide⟩)
  | 2, 1 => (⟨2, by decide⟩, ⟨0, by decide⟩)
  | 2, 2 => (⟨0, by decide⟩, ⟨2, by decide⟩)
  | _, _ => (⟨0, by decide⟩, ⟨0, by decide⟩)

private theorem P_F9_isIso :
    IsHopfIso (baseChange iotaF3F9 H1_F3) (baseChange iotaF3F9 H0_F3) P_F9 Pinv_F9 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · funext i j; revert i j; dsimp only [F9Ring, matMul, rSum, rDelta]; decide
  · funext i j; revert i j; dsimp only [F9Ring, matMul, rSum, rDelta]; decide
  · dsimp only [baseChange, iotaF3F9, F9Ring, H0_F3, H1_F3, rSum]; decide
  · dsimp only [baseChange, iotaF3F9, F9Ring, H0_F3, H1_F3, rSum]; decide
  · dsimp only [baseChange, iotaF3F9, F9Ring, H0_F3, H1_F3, rSum]; decide
  · dsimp only [baseChange, iotaF3F9, F9Ring, H0_F3, H1_F3, rSum]; decide
  · dsimp only [baseChange, iotaF3F9, F9Ring, H0_F3, H1_F3, rSum]; decide

private theorem no_nontrivial_grouplike_H1 :
    ∀ (x0 x1 x2 : Fin 3),
      (let v : Fin 3 -> Fin 3 := fun i => match i.val with | 0 => x0 | 1 => x1 | _ => x2
       rSum F3Ring 3 (fun j => F3Ring.mul (v j) (H1_F3.eps j)) = F3Ring.one ∧
       (∀ a b, rSum F3Ring 3 (fun j => F3Ring.mul (v j) (H1_F3.c j a b)) = F3Ring.mul (v a) (v b))) ->
      x0 = ⟨1, by decide⟩ ∧ x1 = ⟨0, by decide⟩ ∧ x2 = ⟨0, by decide⟩ := by
  dsimp only [F3Ring, H1_F3, rSum]
  decide

private theorem H1_not_iso_H0 : HopfIso H1_F3 H0_F3 -> False := by
  intro f
  have hinv := isHopfIso_symm f.isIso
  let v : Fin 3 -> Fin 3 := fun j => f.inv ⟨1, by decide⟩ j
  have hv_eps : rSum F3Ring 3 (fun j => F3Ring.mul (v j) (H1_F3.eps j)) = F3Ring.one := by
    exact hinv.2.2.2.2.1 ⟨1, by decide⟩
  have hv_c : ∀ a b, rSum F3Ring 3 (fun j => F3Ring.mul (v j) (H1_F3.c j a b)) =
      F3Ring.mul (v a) (v b) := by
    intro a b
    have hc1 := hinv.2.2.2.1 ⟨1, by decide⟩ a b
    have hL : rSum F3Ring 3 (fun x => rSum F3Ring 3 (fun y =>
        F3Ring.mul (F3Ring.mul (H0_F3.c ⟨1, by decide⟩ x y) (f.inv x a)) (f.inv y b))) =
        F3Ring.mul (v a) (v b) := by
      have h1 : ∀ x : Fin 3, rSum F3Ring 3 (fun y =>
          F3Ring.mul (F3Ring.mul (H0_F3.c ⟨1, by decide⟩ x y) (f.inv x a)) (f.inv y b)) =
          if x = ⟨1, by decide⟩ then F3Ring.mul (v a) (v b) else F3Ring.zero := by
        intro x
        have h0 : rSum F3Ring 3 (fun y =>
            F3Ring.mul (F3Ring.mul (H0_F3.c ⟨1, by decide⟩ x y) (f.inv x a)) (f.inv y b)) =
            rSum F3Ring 3 (fun y =>
              if x = ⟨1, by decide⟩ ∧ y = ⟨1, by decide⟩ then F3Ring.mul (v a) (v b) else F3Ring.zero) := by
          apply rSum_congr; intro y
          rcases Decidable.em (x = ⟨1, by decide⟩) with hx | hx
          · subst hx
            rcases Decidable.em (y = ⟨1, by decide⟩) with hy | hy
            · subst hy
              have hc11 : H0_F3.c ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ = F3Ring.one := rfl
              rw [hc11, F3Ring.one_mul, if_pos ⟨rfl, rfl⟩]
            · have hc1y : H0_F3.c ⟨1, by decide⟩ ⟨1, by decide⟩ y = F3Ring.zero := by
                dsimp only [H0_F3]; exact if_neg (fun h => hy h.2.symm)
              rw [hc1y, zero_mul_r, zero_mul_r, if_neg (fun h => hy h.2)]
          · have hcxy : H0_F3.c ⟨1, by decide⟩ x y = F3Ring.zero := by
              dsimp only [H0_F3]; exact if_neg (fun h => hx h.1.symm)
            rw [hcxy, zero_mul_r, zero_mul_r, if_neg (fun h => hx h.1)]
        rw [h0]
        rcases Decidable.em (x = ⟨1, by decide⟩) with hx | hx
        · subst hx
          rw [if_pos rfl]
          dsimp only [rSum]
          rw [if_neg (by decide), if_pos ⟨rfl, rfl⟩, if_neg (by decide),
              F3Ring.zero_add, F3Ring.zero_add, F3Ring.add_zero]
        · rw [if_neg hx]
          rw [← rSum_zero F3Ring 3]
          apply rSum_congr; intro y; exact if_neg (fun h => hx h.1)
      rw [rSum_congr F3Ring h1]
      dsimp only [rSum]
      rw [if_neg (by decide), if_pos rfl, if_neg (by decide),
          F3Ring.zero_add, F3Ring.zero_add, F3Ring.add_zero]
    rw [← hc1, hL]
  have hv_eq : v ⟨0, by decide⟩ = ⟨1, by decide⟩ ∧ v ⟨1, by decide⟩ = ⟨0, by decide⟩ ∧ v ⟨2, by decide⟩ = ⟨0, by decide⟩ := by
    apply no_nontrivial_grouplike_H1 (v ⟨0, by decide⟩) (v ⟨1, by decide⟩) (v ⟨2, by decide⟩)
    have hvf : (fun i : Fin 3 => match i.val with
        | 0 => v ⟨0, by decide⟩ | 1 => v ⟨1, by decide⟩ | _ => v ⟨2, by decide⟩) = v := by
      funext i; rcases i with ⟨k, hk⟩
      match k, hk with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | _ + 3, hk => exact False.elim (by omega)
    rw [hvf]
    exact ⟨hv_eps, hv_c⟩
  have hv_u : v = H1_F3.u := by
    funext i; rcases i with ⟨k, hk⟩
    match k, hk with
    | 0, _ => exact hv_eq.1
    | 1, _ => exact hv_eq.2.1
    | 2, _ => exact hv_eq.2.2
    | _ + 3, hk => exact False.elim (by omega)
  have h01 : rSum F3Ring 3 (fun j => F3Ring.mul (v j) (f.mat j ⟨0, by decide⟩)) = F3Ring.one := by
    rw [hv_u]
    exact f.isIso.2.2.1 ⟨0, by decide⟩
  have h02 : rSum F3Ring 3 (fun j => F3Ring.mul (v j) (f.mat j ⟨0, by decide⟩)) = F3Ring.zero :=
    congrFun (congrFun f.isIso.1.2 ⟨1, by decide⟩) ⟨0, by decide⟩
  rw [h01] at h02
  change (⟨1, by decide⟩ : Fin 3) = ⟨0, by decide⟩ at h02
  exact absurd h02 (by decide)

private theorem part3_proof :
    ∃ (E : GaloisExt) (H0 : FreeHopfAlg E.k 3) (HL0 : FreeHopfAlg E.L 3)
      (F : HopfForm E HL0) (c : Cocycle1 E HL0),
      E.k.one ≠ E.k.zero ∧
      (∃ x : E.L.α, ∀ a : E.k.α, E.iota.toFun a ≠ x) ∧
      (∃ σ : E.G, ∃ x : E.L.α, E.act σ x ≠ x) ∧
      IsBaseChange E.iota H0 HL0 ∧
      formCocycleMat E F = c.val ∧
      (HopfIso F.form H0 -> False) ∧
      ¬ Cohomologous E HL0 c.val (trivialCocycleMat E 3) := by
  let HL0 := baseChange iotaF3F9 H0_F3
  have hBC0 : IsBaseChange iotaF3F9 H0_F3 HL0 := isBaseChange_baseChange iotaF3F9 H0_F3
  let HL1 := baseChange iotaF3F9 H1_F3
  have hBC1 : IsBaseChange iotaF3F9 H1_F3 HL1 := isBaseChange_baseChange iotaF3F9 H1_F3
  let F : HopfForm galF9F3 HL0 := ⟨H1_F3, HL1, hBC1, ⟨P_F9, Pinv_F9, P_F9_isIso⟩⟩
  have hc : IsCocycle1 galF9F3 HL0 (formCocycleMat galF9F3 F) (formCocycleInv galF9F3 F) :=
    formCocycle_isCocycle1 galF9F3 hBC0 F
  let c : Cocycle1 galF9F3 HL0 := ⟨formCocycleMat galF9F3 F, formCocycleInv galF9F3 F, hc⟩
  refine ⟨galF9F3, H0_F3, HL0, F, c, ?_, ?_, ?_, hBC0, rfl, H1_not_iso_H0, ?_⟩
  · change (⟨1, by decide⟩ : Fin 3) ≠ ⟨0, by decide⟩; decide
  · refine ⟨(⟨0, by decide⟩, ⟨1, by decide⟩), fun a h => ?_⟩
    have h2 := congrArg Prod.snd h
    change (⟨0, by decide⟩ : Fin 3) = ⟨1, by decide⟩ at h2
    exact absurd h2 (by decide)
  · refine ⟨true, (⟨0, by decide⟩, ⟨1, by decide⟩), fun h => ?_⟩
    have h2 := congrArg Prod.snd h
    change (⟨2, by decide⟩ : Fin 3) = ⟨1, by decide⟩ at h2
    exact absurd h2 (by decide)
  · intro hCoh
    let trivF : HopfForm galF9F3 HL0 := ⟨H0_F3, HL0, hBC0, ⟨rDelta galF9F3.L, rDelta galF9F3.L, isHopfIso_refl HL0⟩⟩
    have hTrivEq : formCocycleMat galF9F3 trivF = trivialCocycleMat galF9F3 3 := by
      funext σ
      dsimp only [formCocycleMat, trivF, trivialCocycleMat]
      rw [actMat_delta, matMul_delta_left]
    rw [← hTrivEq] at hCoh
    rcases cohom_implies_formEquiv galF9F3 hCoh with ⟨iso⟩
    exact H1_not_iso_H0 iso

theorem main_proof : type_of% @OMA.S_mo_385886.main :=
  ⟨part1_proof, effective_descent, part3_proof⟩

end OMA.P_mo_385886

theorem OMA.solution : type_of% @OMA.S_mo_385886.main := OMA.P_mo_385886.main_proof
