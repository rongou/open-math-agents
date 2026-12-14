import OMAStatements.S_mo_338408

namespace OMA

open OMA.S_mo_338408

/-!
# Pure constructive proof of MathOverflow 338408 (Cohomology of sheaves on X union_Z Y)

Axioms: [propext, Quot.sound] only (zero Classical.choice).
-/

section RingModHelpers

private theorem ring_add_zero (R : CommRingData) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem ring_neg_add (R : CommRingData) (a : R.Carrier) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg]

private theorem ring_add_cancel_right (R : CommRingData) {a b c : R.Carrier}
    (h : R.add a c = R.add b c) : a = b := by
  have h1 := congrArg (fun u => R.add u (R.neg c)) h
  rw [R.add_assoc, R.add_assoc, R.add_neg, ring_add_zero, ring_add_zero] at h1
  exact h1

private theorem ring_neg_zero (R : CommRingData) : R.neg R.zero = R.zero := ring_add_cancel_right R (by rw [ring_neg_add, R.zero_add])

private theorem ring_mul_zero (R : CommRingData) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h1 : R.add (R.mul a R.zero) (R.mul a R.zero) = R.add R.zero (R.mul a R.zero) := by
    rw [← R.left_distrib, R.zero_add, R.zero_add]
  exact ring_add_cancel_right R h1

private theorem ring_zero_mul (R : CommRingData) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm]; exact ring_mul_zero R a

private theorem ring_mul_one (R : CommRingData) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm]; exact R.one_mul a

private theorem ring_right_distrib (R : CommRingData) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem ring_sub_eq_zero_iff (R : CommRingData) (a b : R.Carrier) :
    R.add a (R.neg b) = R.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun u => R.add u b) h
    rw [R.add_assoc, ring_neg_add, ring_add_zero, R.zero_add] at h1
    exact h1
  · intro h; subst h; exact R.add_neg a

private theorem mod_add_zero {R : CommRingData} (N : RMod R) (x : N.Carrier) :
    N.add x N.zero = x := by
  rw [N.add_comm, N.zero_add]

private theorem mod_neg_add {R : CommRingData} (N : RMod R) (x : N.Carrier) :
    N.add (N.neg x) x = N.zero := by
  rw [N.add_comm, N.add_neg]

private theorem mod_add_cancel_right {R : CommRingData} (N : RMod R) {x y z : N.Carrier}
    (h : N.add x z = N.add y z) : x = y := by
  have h1 := congrArg (fun u => N.add u (N.neg z)) h
  rw [N.add_assoc, N.add_assoc, N.add_neg, mod_add_zero, mod_add_zero] at h1
  exact h1

private theorem mod_neg_zero {R : CommRingData} (N : RMod R) : N.neg N.zero = N.zero := by
  have h : N.add (N.neg N.zero) N.zero = N.add N.zero N.zero := by
    rw [mod_neg_add, N.zero_add]
  exact mod_add_cancel_right N h

private theorem mod_neg_neg {R : CommRingData} (N : RMod R) (x : N.Carrier) :
    N.neg (N.neg x) = x := by
  have h : N.add (N.neg (N.neg x)) (N.neg x) = N.add x (N.neg x) := by
    rw [mod_neg_add, N.add_neg]
  exact mod_add_cancel_right N h

private theorem mod_neg_add_distrib {R : CommRingData} (N : RMod R) (x y : N.Carrier) :
    N.neg (N.add x y) = N.add (N.neg x) (N.neg y) := by
  have h : N.add (N.neg (N.add x y)) (N.add x y) =
      N.add (N.add (N.neg x) (N.neg y)) (N.add x y) := by
    rw [mod_neg_add, N.add_assoc (N.neg x), ← N.add_assoc (N.neg y) x y,
      N.add_comm (N.neg y) x, N.add_assoc x (N.neg y) y, mod_neg_add, mod_add_zero, mod_neg_add]
  exact mod_add_cancel_right N h

private theorem mod_smul_zero {R : CommRingData} (N : RMod R) (r : R.Carrier) :
    N.smul r N.zero = N.zero := by
  have h : N.add (N.smul r N.zero) (N.smul r N.zero) = N.add N.zero (N.smul r N.zero) := by
    rw [← N.smul_add, N.zero_add, N.zero_add]
  exact mod_add_cancel_right N h

private theorem mod_zero_smul {R : CommRingData} (N : RMod R) (x : N.Carrier) :
    N.smul R.zero x = N.zero := by
  have h : N.add (N.smul R.zero x) (N.smul R.zero x) = N.add N.zero (N.smul R.zero x) := by
    rw [← N.add_smul, R.zero_add, N.zero_add]
  exact mod_add_cancel_right N h

private theorem mod_smul_neg {R : CommRingData} (N : RMod R) (r : R.Carrier) (x : N.Carrier) :
    N.smul r (N.neg x) = N.neg (N.smul r x) := by
  have h : N.add (N.smul r (N.neg x)) (N.smul r x) = N.add (N.neg (N.smul r x)) (N.smul r x) := by
    rw [← N.smul_add, mod_neg_add, mod_smul_zero, mod_neg_add]
  exact mod_add_cancel_right N h

private theorem mod_sub_eq_zero_iff {R : CommRingData} (N : RMod R) (x y : N.Carrier) :
    N.add x (N.neg y) = N.zero ↔ x = y := by
  constructor
  · intro h
    have h1 := congrArg (fun u => N.add u y) h
    rw [N.add_assoc, mod_neg_add, mod_add_zero, N.zero_add] at h1
    exact h1
  · intro h; subst h; exact N.add_neg x

private theorem linMap_neg {R : CommRingData} {M N : RMod R} (phi : RLinMap M N) (x : M.Carrier) :
    phi.toFun (M.neg x) = N.neg (phi.toFun x) := by
  have h : N.add (phi.toFun (M.neg x)) (phi.toFun x) = N.add (N.neg (phi.toFun x)) (phi.toFun x) := by
    rw [← phi.map_add, mod_neg_add, phi.map_zero, mod_neg_add]
  exact mod_add_cancel_right N h

private theorem modSumFin_zero {R : CommRingData} (N : RMod R) (m : Nat)
    (g : Fin m → N.Carrier) (hg : ∀ i, g i = N.zero) :
    modSumFin N m g = N.zero := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change N.add (g ⟨m, Nat.lt_succ_self m⟩) (modSumFin N m _) = N.zero
    rw [hg ⟨m, Nat.lt_succ_self m⟩, N.zero_add]
    exact ih _ (fun j => hg _)

private theorem modSumFin_add {R : CommRingData} (N : RMod R) (m : Nat)
    (f g : Fin m → N.Carrier) :
    modSumFin N m (fun i => N.add (f i) (g i)) = N.add (modSumFin N m f) (modSumFin N m g) := by
  induction m with
  | zero => exact (N.zero_add N.zero).symm
  | succ m ih =>
    change N.add (N.add (f ⟨m, Nat.lt_succ_self m⟩) (g ⟨m, Nat.lt_succ_self m⟩))
      (modSumFin N m (fun j => N.add (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
        (g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))) =
      N.add (N.add (f ⟨m, Nat.lt_succ_self m⟩) (modSumFin N m _))
        (N.add (g ⟨m, Nat.lt_succ_self m⟩) (modSumFin N m _))
    rw [ih]
    rw [N.add_assoc (f ⟨m, Nat.lt_succ_self m⟩), ← N.add_assoc (g ⟨m, Nat.lt_succ_self m⟩),
      N.add_comm (g ⟨m, Nat.lt_succ_self m⟩) (modSumFin N m _),
      N.add_assoc (modSumFin N m _), ← N.add_assoc (f ⟨m, Nat.lt_succ_self m⟩)]

private theorem modSumFin_neg {R : CommRingData} (N : RMod R) (m : Nat)
    (f : Fin m → N.Carrier) :
    modSumFin N m (fun i => N.neg (f i)) = N.neg (modSumFin N m f) := by
  induction m with
  | zero => exact (mod_neg_zero N).symm
  | succ m ih =>
    change N.add (N.neg (f ⟨m, Nat.lt_succ_self m⟩)) (modSumFin N m _) =
      N.neg (N.add (f ⟨m, Nat.lt_succ_self m⟩) (modSumFin N m _))
    rw [ih, mod_neg_add_distrib]

private theorem modSumFin_smul {R : CommRingData} (N : RMod R) (m : Nat)
    (r : R.Carrier) (f : Fin m → N.Carrier) :
    modSumFin N m (fun i => N.smul r (f i)) = N.smul r (modSumFin N m f) := by
  induction m with
  | zero => exact (mod_smul_zero N r).symm
  | succ m ih =>
    change N.add (N.smul r (f ⟨m, Nat.lt_succ_self m⟩)) (modSumFin N m _) =
      N.smul r (N.add (f ⟨m, Nat.lt_succ_self m⟩) (modSumFin N m _))
    rw [ih, N.smul_add]

private theorem modSumFin_smul_right {R : CommRingData} (N : RMod R) (m : Nat)
    (c : Fin m → R.Carrier) (x : N.Carrier) :
    modSumFin N m (fun i => N.smul (c i) x) = N.smul (ringSumFin R m c) x := by
  induction m with
  | zero => exact (mod_zero_smul N x).symm
  | succ m ih =>
    change N.add (N.smul (c ⟨m, Nat.lt_succ_self m⟩) x) (modSumFin N m _) =
      N.smul (R.add (c ⟨m, Nat.lt_succ_self m⟩) (ringSumFin R m _)) x
    rw [ih, N.add_smul]

private theorem modSumFin_swap {R : CommRingData} (N : RMod R) (m k : Nat)
    (f : Fin m → Fin k → N.Carrier) :
    modSumFin N m (fun i => modSumFin N k (fun j => f i j)) =
    modSumFin N k (fun j => modSumFin N m (fun i => f i j)) := by
  induction m with
  | zero =>
    exact (modSumFin_zero N k (fun _ => N.zero) (fun _ => rfl)).symm
  | succ m ih =>
    change N.add (modSumFin N k (fun j => f ⟨m, Nat.lt_succ_self m⟩ j))
      (modSumFin N m (fun i => modSumFin N k (fun j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j))) =
      modSumFin N k (fun j => N.add (f ⟨m, Nat.lt_succ_self m⟩ j)
        (modSumFin N m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)))
    rw [ih, ← modSumFin_add]

private theorem modSumFin_map {R : CommRingData} {M N : RMod R} (phi : RLinMap M N)
    (m : Nat) (f : Fin m → M.Carrier) :
    modSumFin N m (fun i => phi.toFun (f i)) = phi.toFun (modSumFin M m f) := by
  induction m with
  | zero => exact phi.map_zero.symm
  | succ m ih =>
    change N.add (phi.toFun (f ⟨m, Nat.lt_succ_self m⟩)) (modSumFin N m _) =
      phi.toFun (M.add (f ⟨m, Nat.lt_succ_self m⟩) (modSumFin M m _))
    rw [ih, phi.map_add]

private theorem homDiff_zero {R : CommRingData} (P : FreeResData R) (N : RMod R) (n : Nat) :
    homDiff P N n (fun _ => N.zero) = fun _ => N.zero := by
  funext k
  exact modSumFin_zero N (P.rank n) _ (fun i => mod_smul_zero N (P.mat n k i))

private theorem homDiff_add {R : CommRingData} (P : FreeResData R) (N : RMod R) (n : Nat)
    (f g : Fin (P.rank n) → N.Carrier) :
    homDiff P N n (fun i => N.add (f i) (g i)) =
    fun k => N.add (homDiff P N n f k) (homDiff P N n g k) := by
  funext k
  change modSumFin N (P.rank n) (fun i => N.smul (P.mat n k i) (N.add (f i) (g i))) = _
  have h : (fun i => N.smul (P.mat n k i) (N.add (f i) (g i))) =
      (fun i => N.add (N.smul (P.mat n k i) (f i)) (N.smul (P.mat n k i) (g i))) := by
    funext i; exact N.smul_add (P.mat n k i) (f i) (g i)
  rw [h, modSumFin_add]; rfl

private theorem homDiff_neg {R : CommRingData} (P : FreeResData R) (N : RMod R) (n : Nat)
    (f : Fin (P.rank n) → N.Carrier) :
    homDiff P N n (fun i => N.neg (f i)) = fun k => N.neg (homDiff P N n f k) := by
  funext k
  change modSumFin N (P.rank n) (fun i => N.smul (P.mat n k i) (N.neg (f i))) = _
  have h : (fun i => N.smul (P.mat n k i) (N.neg (f i))) =
      (fun i => N.neg (N.smul (P.mat n k i) (f i))) := by
    funext i; exact mod_smul_neg N (P.mat n k i) (f i)
  rw [h, modSumFin_neg]; rfl

private theorem homDiff_map {R : CommRingData} (P : FreeResData R) {M N : RMod R}
    (phi : RLinMap M N) (n : Nat) (f : Fin (P.rank n) → M.Carrier) (k : Fin (P.rank (n + 1))) :
    homDiff P N n (fun i => phi.toFun (f i)) k = phi.toFun (homDiff P M n f k) := by
  change modSumFin N (P.rank n) (fun i => N.smul (P.mat n k i) (phi.toFun (f i))) =
    phi.toFun (modSumFin M (P.rank n) (fun i => M.smul (P.mat n k i) (f i)))
  have h : (fun i => N.smul (P.mat n k i) (phi.toFun (f i))) =
      (fun i => phi.toFun (M.smul (P.mat n k i) (f i))) := by
    funext i; exact (phi.map_smul (P.mat n k i) (f i)).symm
  rw [h, modSumFin_map]

private theorem homDiff_comp_zero {R : CommRingData} (P : FreeResData R) (N : RMod R)
    (n : Nat) (g : Fin (P.rank n) → N.Carrier) :
    homDiff P N (n + 1) (homDiff P N n g) = fun _ => N.zero := by
  funext k
  change modSumFin N (P.rank (n + 1))
    (fun j => N.smul (P.mat (n + 1) k j) (modSumFin N (P.rank n) (fun i => N.smul (P.mat n j i) (g i)))) = N.zero
  have h1 : (fun j => N.smul (P.mat (n + 1) k j)
        (modSumFin N (P.rank n) (fun i => N.smul (P.mat n j i) (g i)))) =
      (fun j => modSumFin N (P.rank n)
        (fun i => N.smul (R.mul (P.mat (n + 1) k j) (P.mat n j i)) (g i))) := by
    funext j
    rw [← modSumFin_smul]
    congr 1
    funext i
    exact (N.mul_smul (P.mat (n + 1) k j) (P.mat n j i) (g i)).symm
  rw [h1, modSumFin_swap]
  apply modSumFin_zero
  intro i
  rw [modSumFin_smul_right, P.comp_zero n k i, mod_zero_smul]

private theorem cohomRel_refl {R : CommRingData} (P : FreeResData R) (N : RMod R) (n : Nat)
    (z : Cocycle P N n) : CohomRel P N n z z := by
  have h0 : (fun i => N.add (z.1 i) (N.neg (z.1 i))) = fun _ => N.zero := by
    funext i; exact N.add_neg (z.1 i)
  cases n with
  | zero => exact h0
  | succ m => exact ⟨fun _ => N.zero, (homDiff_zero P N m).trans h0.symm⟩

private theorem cohomRel_symm {R : CommRingData} (P : FreeResData R) (N : RMod R) (n : Nat)
    {z1 z2 : Cocycle P N n} (h : CohomRel P N n z1 z2) : CohomRel P N n z2 z1 := by
  have hneg : (fun i => N.add (z2.1 i) (N.neg (z1.1 i))) =
      (fun i => N.neg (N.add (z1.1 i) (N.neg (z2.1 i)))) := by
    funext i
    rw [mod_neg_add_distrib, mod_neg_neg, N.add_comm]
  cases n with
  | zero =>
    change (fun i => N.add (z2.1 i) (N.neg (z1.1 i))) = fun _ => N.zero
    rw [hneg]
    funext i
    rw [congrFun h i, mod_neg_zero]
  | succ m =>
    rcases h with ⟨g, hg⟩
    refine ⟨fun i => N.neg (g i), ?_⟩
    rw [homDiff_neg, hg, hneg]

private theorem cohomRel_trans {R : CommRingData} (P : FreeResData R) (N : RMod R) (n : Nat)
    {z1 z2 z3 : Cocycle P N n} (h12 : CohomRel P N n z1 z2) (h23 : CohomRel P N n z2 z3) :
    CohomRel P N n z1 z3 := by
  have hsum : (fun i => N.add (z1.1 i) (N.neg (z3.1 i))) =
      (fun i => N.add (N.add (z1.1 i) (N.neg (z2.1 i))) (N.add (z2.1 i) (N.neg (z3.1 i)))) := by
    funext i
    rw [N.add_assoc (z1.1 i), ← N.add_assoc (N.neg (z2.1 i)), mod_neg_add, N.zero_add]
  cases n with
  | zero =>
    change (fun i => N.add (z1.1 i) (N.neg (z3.1 i))) = fun _ => N.zero
    rw [hsum]
    funext i
    rw [congrFun h12 i, congrFun h23 i, N.zero_add]
  | succ m =>
    rcases h12 with ⟨g1, hg1⟩
    rcases h23 with ⟨g2, hg2⟩
    refine ⟨fun i => N.add (g1 i) (g2 i), ?_⟩
    rw [homDiff_add, hg1, hg2, hsum]

private theorem ext_ind {R : CommRingData} {P : FreeResData R} {N : RMod R} {n : Nat}
    {motive : Ext P N n → Prop}
    (h : ∀ z : Cocycle P N n, motive (Quot.mk (CohomRel P N n) z))
    (x : Ext P N n) : motive x :=
  Quot.ind h x

private theorem cohom_eq_iff {R : CommRingData} (P : FreeResData R) (N : RMod R) (n : Nat)
    (z1 z2 : Cocycle P N n) :
    (Quot.mk (CohomRel P N n) z1 : Ext P N n) = Quot.mk (CohomRel P N n) z2 ↔ CohomRel P N n z1 z2 := by
  constructor
  · intro heq
    let pred : Ext P N n → Prop :=
      Quot.lift (fun z => CohomRel P N n z1 z) (fun a b hab =>
        propext ⟨fun h => cohomRel_trans P N n h hab,
          fun h => cohomRel_trans P N n h (cohomRel_symm P N n hab)⟩)
    have h1 : pred (Quot.mk (CohomRel P N n) z1) := cohomRel_refl P N n z1
    rw [heq] at h1
    exact h1
  · intro h; exact Quot.sound h

private theorem ext_eq_zero_iff {R : CommRingData} (P : FreeResData R) (N : RMod R) (n : Nat)
    (z : Cocycle P N n) :
    (Quot.mk (CohomRel P N n) z : Ext P N n) = extZero P N n ↔ IsCoboundary P N n z.1 := by
  let z0 : Cocycle P N n := ⟨fun _ => N.zero, homDiff_zero P N n⟩
  have hz0 : extZero P N n = Quot.mk (CohomRel P N n) z0 := rfl
  rw [hz0, cohom_eq_iff]
  have hsub : (fun i => N.add (z.1 i) (N.neg N.zero)) = z.1 := by
    funext i; rw [mod_neg_zero, mod_add_zero]
  change IsCoboundary P N n (fun i => N.add (z.1 i) (N.neg N.zero)) ↔ IsCoboundary P N n z.1
  rw [hsub]

private theorem fin_choice_surj {α β : Type} (f : α → β) (hsurj : ∀ b, ∃ a, f a = b) :
    ∀ (m : Nat) (g : Fin m → β), ∃ u : Fin m → α, ∀ i, f (u i) = g i := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro g
    rcases hsurj (g ⟨m, Nat.lt_succ_self m⟩) with ⟨am, ham⟩
    rcases ih (fun j => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) with ⟨u, hu⟩
    refine ⟨fun i => if h : i.val < m then u ⟨i.val, h⟩ else am, ?_⟩
    intro i
    by_cases h : i.val < m
    · dsimp only []; rw [dif_pos h]; exact hu ⟨i.val, h⟩
    · dsimp only []; rw [dif_neg h]
      have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only []; omega)
      rw [heq]; exact ham

end RingModHelpers

/-! ## Part 1: General Milnor-Ferrand Gluing & Mayer-Vietoris LES -/

section Part1

private theorem milnor_delta_surj (W : MilnorGluingData) :
    ∀ c : W.C.Carrier, ∃ p : (dirSumMod (restrictMod W.piX) (restrictMod W.piY)).Carrier,
      (milnorDelta W).toFun p = c := by
  intro c
  rcases W.qX_surj c with ⟨a, ha⟩
  refine ⟨(a, W.B.zero), ?_⟩
  change W.C.add (W.qX.toFun a) (W.C.neg (W.qY.toFun W.B.zero)) = c
  rw [ha, W.qY.map_zero, ring_neg_zero W.C, ring_add_zero]

private theorem milnor_iota_inj (W : MilnorGluingData) {r1 r2 : W.R.Carrier}
    (h : (milnorIota W).toFun r1 = (milnorIota W).toFun r2) : r1 = r2 :=
  W.pullback_inj r1 r2 (congrArg Prod.fst h) (congrArg Prod.snd h)

private theorem milnor_exact_mid (W : MilnorGluingData)
    (p : (dirSumMod (restrictMod W.piX) (restrictMod W.piY)).Carrier) :
    (milnorDelta W).toFun p = W.C.zero ↔ ∃ r : W.R.Carrier, (milnorIota W).toFun r = p := by
  rcases p with ⟨a, b⟩
  constructor
  · intro h
    change W.C.add (W.qX.toFun a) (W.C.neg (W.qY.toFun b)) = W.C.zero at h
    have hab : W.qX.toFun a = W.qY.toFun b := (ring_sub_eq_zero_iff W.C _ _).mp h
    exact ⟨W.pullbackLift a b hab,
      Prod.ext (W.pullbackLift_piX a b hab) (W.pullbackLift_piY a b hab)⟩
  · rintro ⟨r, hr⟩
    have ha : W.piX.toFun r = a := congrArg Prod.fst hr
    have hb : W.piY.toFun r = b := congrArg Prod.snd hr
    change W.C.add (W.qX.toFun a) (W.C.neg (W.qY.toFun b)) = W.C.zero
    rw [← ha, ← hb, W.comm r, W.C.add_neg]

private theorem milnor_part1a_1b (W : MilnorGluingData) :
    (∀ r1 r2, W.piX.toFun r1 = W.A.zero → W.piY.toFun r2 = W.B.zero → W.R.mul r1 r2 = W.R.zero) ∧
    (∀ r, W.piX.toFun r = W.A.zero → W.piY.toFun r = W.B.zero → r = W.R.zero) ∧
    (∃ eX : { r : W.R.Carrier // W.piX.toFun r = W.A.zero } ≃
            { b : W.B.Carrier // W.qY.toFun b = W.C.zero },
      ∀ r, (eX r).1 = W.piY.toFun r.1) ∧
    (∃ eY : { r : W.R.Carrier // W.piY.toFun r = W.B.zero } ≃
            { a : W.A.Carrier // W.qX.toFun a = W.C.zero },
      ∀ r, (eY r).1 = W.piX.toFun r.1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r1 r2 h1 h2
    apply W.pullback_inj
    · rw [W.piX.map_mul, h1, ring_zero_mul, W.piX.map_zero]
    · rw [W.piY.map_mul, h2, ring_mul_zero, W.piY.map_zero]
  · intro r h1 h2
    apply W.pullback_inj
    · rw [h1, W.piX.map_zero]
    · rw [h2, W.piY.map_zero]
  · refine ⟨{
      toFun := fun r => ⟨W.piY.toFun r.1, by rw [← W.comm r.1, r.2, W.qX.map_zero]⟩
      invFun := fun b => ⟨W.pullbackLift W.A.zero b.1 (by rw [W.qX.map_zero, b.2]),
        W.pullbackLift_piX W.A.zero b.1 _⟩
      left_inv := fun r => Subtype.ext (W.pullback_inj _ _
        (by rw [W.pullbackLift_piX, r.2])
        (by rw [W.pullbackLift_piY]))
      right_inv := fun b => Subtype.ext (W.pullbackLift_piY W.A.zero b.1 _)
    }, fun _ => rfl⟩
  · refine ⟨{
      toFun := fun r => ⟨W.piX.toFun r.1, by rw [W.comm r.1, r.2, W.qY.map_zero]⟩
      invFun := fun a => ⟨W.pullbackLift a.1 W.B.zero (by rw [a.2, W.qY.map_zero]),
        W.pullbackLift_piY a.1 W.B.zero _⟩
      left_inv := fun r => Subtype.ext (W.pullback_inj _ _
        (by rw [W.pullbackLift_piX])
        (by rw [W.pullbackLift_piY, r.2]))
      right_inv := fun a => Subtype.ext (W.pullbackLift_piX a.1 W.B.zero _)
    }, fun _ => rfl⟩

private theorem milnor_les_part1c (W : MilnorGluingData) (P : FreeResData W.R) :
    (∀ k : Ext P (regMod W.R) 0,
      extMap P (milnorIota W) 0 k = extZero P _ 0 → k = extZero P (regMod W.R) 0) ∧
    (∀ n : Nat,
      (∀ q : Ext P (milnorCMod W) n,
        (∃ k, MilnorConnectingRel W P n q k) ∧
        (∀ k1 k2, MilnorConnectingRel W P n q k1 → MilnorConnectingRel W P n q k2 → k1 = k2)) ∧
      (∀ e : Ext P (dirSumMod (restrictMod W.piX) (restrictMod W.piY)) n,
        extMap P (milnorDelta W) n e = extZero P (milnorCMod W) n ↔
        ∃ k : Ext P (regMod W.R) n, extMap P (milnorIota W) n k = e) ∧
      (∀ q : Ext P (milnorCMod W) n,
        MilnorConnectingRel W P n q (extZero P (regMod W.R) (n + 1)) ↔
        ∃ e : Ext P (dirSumMod (restrictMod W.piX) (restrictMod W.piY)) n,
          extMap P (milnorDelta W) n e = q) ∧
      (∀ k : Ext P (regMod W.R) (n + 1),
        extMap P (milnorIota W) (n + 1) k = extZero P _ (n + 1) ↔
        ∃ q : Ext P (milnorCMod W) n, MilnorConnectingRel W P n q k)) := by
  let E := dirSumMod (restrictMod W.piX) (restrictMod W.piY)
  let M_R := regMod W.R
  let M_C := milnorCMod W
  let iota := milnorIota W
  let delta := milnorDelta W
  -- Helper: pointwise lift along iota when delta vanishes
  have liftIota : ∀ (m : Nat) (f : Fin m → E.Carrier),
      (∀ i, delta.toFun (f i) = W.C.zero) →
      ∃ g : Fin m → W.R.Carrier, ∀ i, iota.toFun (g i) = f i := by
    intro m f hf
    exact ⟨fun i => W.pullbackLift (f i).1 (f i).2
        ((ring_sub_eq_zero_iff W.C _ _).mp (hf i)),
      fun i => Prod.ext (W.pullbackLift_piX _ _ _) (W.pullbackLift_piY _ _ _)⟩
  -- Helper: pointwise lift along delta
  have liftDelta : ∀ (m : Nat) (f : Fin m → M_C.Carrier),
      ∃ g : Fin m → E.Carrier, ∀ i, delta.toFun (g i) = f i :=
    fin_choice_surj delta.toFun (milnor_delta_surj W)
  constructor
  · -- Injectivity at degree 0
    intro k
    induction k using ext_ind with
    | h z =>
    intro h0
    change Quot.mk _ (mapCocycle P iota 0 z) = extZero P E 0 at h0
    rw [ext_eq_zero_iff] at h0 ⊢
    change (fun i => iota.toFun (z.1 i)) = fun _ => E.zero at h0
    funext i
    apply milnor_iota_inj W
    rw [congrFun h0 i, iota.map_zero]
  · intro n
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- Total & functional connecting relation
      intro q
      constructor
      · -- Existence
        induction q using ext_ind with
    | h qz =>
        rcases liftDelta (P.rank n) qz.1 with ⟨e, he⟩
        have hde_zero : ∀ j, delta.toFun (homDiff P E n e j) = W.C.zero := by
          intro j
          rw [← homDiff_map P delta n e j]
          have hfe : (fun i => delta.toFun (e i)) = qz.1 := funext he
          rw [hfe]
          exact congrFun qz.2 j
        rcases liftIota (P.rank (n + 1)) (homDiff P E n e) hde_zero with ⟨kfun, hkfun⟩
        have hk_cocyc : homDiff P M_R (n + 1) kfun = fun _ => M_R.zero := by
          funext l
          apply milnor_iota_inj W
          rw [← homDiff_map P iota (n + 1) kfun l, iota.map_zero]
          have hkf : (fun j => iota.toFun (kfun j)) = homDiff P E n e := funext hkfun
          rw [hkf]
          exact congrFun (homDiff_comp_zero P E n e) l
        let kz : Cocycle P M_R (n + 1) := ⟨kfun, hk_cocyc⟩
        exact ⟨Quot.mk _ kz, qz, e, kz, rfl, he, hkfun, rfl⟩
      · -- Uniqueness
        intro k1 k2 h1 h2
        rcases h1 with ⟨qz1, e1, kz1, hq1, he1, hk1, hmk1⟩
        rcases h2 with ⟨qz2, e2, kz2, hq2, he2, hk2, hmk2⟩
        rw [← hmk1, ← hmk2]; apply Quot.sound
        have hqeq : CohomRel P M_C n qz1 qz2 := (cohom_eq_iff P M_C n qz1 qz2).mp (hq1.trans hq2.symm)
        -- Obtain a coboundary witness for qz1 - qz2, lifted to E
        have hdiff_lift : ∃ e_cob : Fin (P.rank n) → E.Carrier,
            (∀ i, delta.toFun (e_cob i) = M_C.add (qz1.1 i) (M_C.neg (qz2.1 i))) ∧
            homDiff P E n e_cob = fun _ => E.zero := by
          cases n with
          | zero =>
            refine ⟨fun _ => E.zero, fun i => ?_, homDiff_zero P E 0⟩
            rw [congrFun hqeq i, delta.map_zero]
          | succ m =>
            rcases hqeq with ⟨c0, hc0⟩
            rcases liftDelta (P.rank m) c0 with ⟨e0, he0⟩
            refine ⟨homDiff P E m e0, fun i => ?_, homDiff_comp_zero P E m e0⟩
            rw [← homDiff_map P delta m e0 i]
            have hfe0 : (fun j => delta.toFun (e0 j)) = c0 := funext he0
            rw [hfe0, congrFun hc0 i]
        rcases hdiff_lift with ⟨e_cob, he_cob, hde_cob⟩
        -- Now delta(e1 - e2 - e_cob) = 0, so it lifts to r_n : Fin (P.rank n) -> R
        let e_rem : Fin (P.rank n) → E.Carrier :=
          fun i => E.add (E.add (e1 i) (E.neg (e2 i))) (E.neg (e_cob i))
        have hrem0 : ∀ i, delta.toFun (e_rem i) = W.C.zero := by
          intro i
          change delta.toFun (E.add (E.add (e1 i) (E.neg (e2 i))) (E.neg (e_cob i))) = W.C.zero
          rw [delta.map_add, delta.map_add, linMap_neg delta, linMap_neg delta, he1 i, he2 i, he_cob i]
          exact M_C.add_neg _
        rcases liftIota (P.rank n) e_rem hrem0 with ⟨r_n, hr_n⟩
        refine ⟨r_n, ?_⟩
        funext j
        apply milnor_iota_inj W
        rw [← homDiff_map P iota n r_n j]
        have hrn_eq : (fun i => iota.toFun (r_n i)) = e_rem := funext hr_n
        rw [hrn_eq]
        change homDiff P E n (fun i => E.add (E.add (e1 i) (E.neg (e2 i))) (E.neg (e_cob i))) j =
          iota.toFun (M_R.add (kz1.1 j) (M_R.neg (kz2.1 j)))
        rw [homDiff_add, homDiff_add, homDiff_neg, homDiff_neg]; dsimp only []; rw [congrFun hde_cob j,
          mod_neg_zero E, mod_add_zero E, iota.map_add, linMap_neg iota, hk1 j, hk2 j]
    · -- Exactness at H^n(E): delta_*(e) = 0 <-> exists k, iota_*(k) = e
      intro e
      induction e using ext_ind with
    | h ez =>
      constructor
      · intro h0
        change Quot.mk _ (mapCocycle P _ _ _) = extZero P _ _ at h0
        rw [ext_eq_zero_iff] at h0
        have he_cob : ∃ e_b : Fin (P.rank n) → E.Carrier,
            IsCoboundary P E n e_b ∧
            (∀ i, delta.toFun (e_b i) = delta.toFun (ez.1 i)) := by
          cases n with
          | zero =>
            refine ⟨fun _ => E.zero, rfl, fun i => ?_⟩
            rw [delta.map_zero, (congrFun h0 i).symm]; rfl
          | succ m =>
            rcases h0 with ⟨c0, hc0⟩
            rcases liftDelta (P.rank m) c0 with ⟨e0, he0⟩
            refine ⟨homDiff P E m e0, ⟨e0, rfl⟩, fun i => ?_⟩
            rw [← homDiff_map P delta m e0 i]
            have hfe0 : (fun j => delta.toFun (e0 j)) = c0 := funext he0
            rw [hfe0, congrFun hc0 i]; rfl
        rcases he_cob with ⟨e_b, heb_cob, heb_del⟩
        let e_diff : Fin (P.rank n) → E.Carrier := fun i => E.add (ez.1 i) (E.neg (e_b i))
        have hdiff0 : ∀ i, delta.toFun (e_diff i) = W.C.zero := by
          intro i
          change delta.toFun (E.add (ez.1 i) (E.neg (e_b i))) = W.C.zero
          rw [delta.map_add, linMap_neg delta, heb_del i, M_C.add_neg]
        rcases liftIota (P.rank n) e_diff hdiff0 with ⟨kfun, hkfun⟩
        have heb_cocyc : homDiff P E n e_b = fun _ => E.zero := by
          cases n with
          | zero => rw [heb_cob, homDiff_zero]
          | succ m => rcases heb_cob with ⟨e0, rfl⟩; exact homDiff_comp_zero P E m e0
        have hk_cocyc : homDiff P M_R n kfun = fun _ => M_R.zero := by
          funext j
          apply milnor_iota_inj W
          rw [← homDiff_map P iota n kfun j, iota.map_zero]
          have hkf : (fun i => iota.toFun (kfun i)) = e_diff := funext hkfun
          rw [hkf]
          change homDiff P E n (fun i => E.add (ez.1 i) (E.neg (e_b i))) j = E.zero
          rw [homDiff_add, homDiff_neg]; dsimp only []; rw [congrFun ez.2 j, congrFun heb_cocyc j,
            mod_neg_zero E, E.zero_add]
        let kz : Cocycle P M_R n := ⟨kfun, hk_cocyc⟩
        refine ⟨Quot.mk _ kz, ?_⟩
        change Quot.mk _ (mapCocycle P iota n kz) = Quot.mk _ ez
        rw [cohom_eq_iff]
        have hsub : (fun i => E.add (iota.toFun (kfun i)) (E.neg (ez.1 i))) =
            (fun i => E.neg (e_b i)) := by
          funext i
          rw [hkfun i]
          change E.add (E.add (ez.1 i) (E.neg (e_b i))) (E.neg (ez.1 i)) = E.neg (e_b i)
          rw [E.add_comm (ez.1 i) (E.neg (e_b i)), E.add_assoc, E.add_neg, mod_add_zero E]
        change IsCoboundary P E n (fun i => E.add (iota.toFun (kfun i)) (E.neg (ez.1 i)))
        rw [hsub]
        cases n with
        | zero =>
          change (fun i => E.neg (e_b i)) = fun _ => E.zero
          funext i; rw [congrFun heb_cob i, mod_neg_zero E]
        | succ m =>
          rcases heb_cob with ⟨e0, rfl⟩
          exact ⟨fun i => E.neg (e0 i), homDiff_neg P E m e0⟩
      · rintro ⟨k, hk⟩
        revert hk
        induction k using ext_ind with
    | h kz =>
        intro hkeq
        rw [← hkeq]
        change Quot.mk _ (mapCocycle P delta n (mapCocycle P iota n kz)) = extZero P M_C n
        rw [ext_eq_zero_iff]
        have hcomp0 : (fun i => delta.toFun (iota.toFun (kz.1 i))) = fun _ => M_C.zero := by
          funext i
          exact (milnor_exact_mid W (iota.toFun (kz.1 i))).mpr ⟨kz.1 i, rfl⟩
        change IsCoboundary P M_C n (fun i => delta.toFun (iota.toFun (kz.1 i)))
        rw [hcomp0]
        cases n with
        | zero => rfl
        | succ m => exact ⟨fun _ => M_C.zero, homDiff_zero P M_C m⟩
    · -- Exactness at H^n(C): ConnectingRel q 0 <-> exists e, delta_*(e) = q
      intro q
      constructor
      · intro hrel
        rcases hrel with ⟨qz, e, kz, hq, he, hk, hkz0⟩
        have hkz_cob : IsCoboundary P M_R (n + 1) kz.1 := (ext_eq_zero_iff P M_R (n + 1) kz).mp hkz0
        rcases hkz_cob with ⟨r_n, hr_n⟩
        let e' : Fin (P.rank n) → E.Carrier := fun i => E.add (e i) (E.neg (iota.toFun (r_n i)))
        have he'_cocyc : homDiff P E n e' = fun _ => E.zero := by
          funext j
          change homDiff P E n (fun i => E.add (e i) (E.neg (iota.toFun (r_n i)))) j = E.zero
          rw [homDiff_add, homDiff_neg]; dsimp only []; rw [homDiff_map P iota n r_n j, congrFun hr_n j, hk j, E.add_neg]
        let ez' : Cocycle P E n := ⟨e', he'_cocyc⟩
        refine ⟨Quot.mk _ ez', ?_⟩
        rw [← hq]
        change Quot.mk _ (mapCocycle P delta n ez') = Quot.mk _ qz
        congr 1
        apply Subtype.ext
        funext i
        change delta.toFun (E.add (e i) (E.neg (iota.toFun (r_n i)))) = qz.1 i
        rw [delta.map_add, linMap_neg delta, he i,
          (milnor_exact_mid W (iota.toFun (r_n i))).mpr ⟨r_n i, rfl⟩]
        change W.C.add (qz.1 i) (W.C.neg W.C.zero) = qz.1 i
        rw [ring_neg_zero W.C, ring_add_zero]
      · rintro ⟨e, heq⟩
        revert heq
        induction e using ext_ind with
    | h ez =>
        intro hq
        let kz0 : Cocycle P M_R (n + 1) := ⟨fun _ => M_R.zero, homDiff_zero P M_R (n + 1)⟩
        refine ⟨mapCocycle P delta n ez, ez.1, kz0, hq, fun _ => rfl, ?_, rfl⟩
        intro j
        change iota.toFun M_R.zero = homDiff P E n ez.1 j
        rw [iota.map_zero, congrFun ez.2 j]
    · -- Exactness at H^{n+1}(R): iota_*(k) = 0 <-> exists q, ConnectingRel q k
      intro k
      induction k using ext_ind with
    | h kz =>
      constructor
      · intro h0
        change Quot.mk _ (mapCocycle P _ _ _) = extZero P _ _ at h0
        rw [ext_eq_zero_iff] at h0
        rcases h0 with ⟨e, he⟩
        have hq_cocyc : homDiff P M_C n (fun i => delta.toFun (e i)) = fun _ => M_C.zero := by
          funext j
          rw [homDiff_map P delta n e j, congrFun he j]
          exact (milnor_exact_mid W (iota.toFun (kz.1 j))).mpr ⟨kz.1 j, rfl⟩
        let qz : Cocycle P M_C n := ⟨fun i => delta.toFun (e i), hq_cocyc⟩
        exact ⟨Quot.mk _ qz, qz, e, kz, rfl, fun _ => rfl, fun j => (congrFun he j).symm, rfl⟩
      · rintro ⟨q, qz, e, kz', _, _, hk', hmk'⟩
        have hkeq : CohomRel P M_R (n + 1) kz' kz := (cohom_eq_iff P M_R (n + 1) kz' kz).mp hmk'
        have hmk_eq : extMap P iota (n + 1) (Quot.mk _ kz) = extMap P iota (n + 1) (Quot.mk _ kz') := by
          rw [hmk']
        rw [hmk_eq]
        change Quot.mk _ (mapCocycle P iota (n + 1) kz') = extZero P E (n + 1)
        rw [ext_eq_zero_iff]
        exact ⟨e, funext fun j => (hk' j).symm⟩

private theorem milnor_part1d (W : MilnorGluingData) (P : FreeResData W.R)
    (h1c : ∀ n : Nat,
      (∀ q : Ext P (milnorCMod W) n,
        (∃ k, MilnorConnectingRel W P n q k) ∧
        (∀ k1 k2, MilnorConnectingRel W P n q k1 → MilnorConnectingRel W P n q k2 → k1 = k2)) ∧
      (∀ e : Ext P (dirSumMod (restrictMod W.piX) (restrictMod W.piY)) n,
        extMap P (milnorDelta W) n e = extZero P (milnorCMod W) n ↔
        ∃ k : Ext P (regMod W.R) n, extMap P (milnorIota W) n k = e) ∧
      (∀ q : Ext P (milnorCMod W) n,
        MilnorConnectingRel W P n q (extZero P (regMod W.R) (n + 1)) ↔
        ∃ e : Ext P (dirSumMod (restrictMod W.piX) (restrictMod W.piY)) n,
          extMap P (milnorDelta W) n e = q) ∧
      (∀ k : Ext P (regMod W.R) (n + 1),
        extMap P (milnorIota W) (n + 1) k = extZero P _ (n + 1) ↔
        ∃ q : Ext P (milnorCMod W) n, MilnorConnectingRel W P n q k))
    (hvan : ∀ n : Nat, 1 ≤ n → ∀ k : Ext P (regMod W.R) n, k = extZero P (regMod W.R) n)
    (n : Nat) (hn : 1 ≤ n) :
    (∀ e1 e2, extMap P (milnorDelta W) n e1 = extMap P (milnorDelta W) n e2 → e1 = e2) ∧
    (∀ q, ∃ e, extMap P (milnorDelta W) n e = q) := by
  let E := dirSumMod (restrictMod W.piX) (restrictMod W.piY)
  let M_C := milnorCMod W
  let delta := milnorDelta W
  constructor
  · -- Injectivity of delta_*^n
    intro e1 e2
    induction e1 using ext_ind with
    | h z1 =>
    induction e2 using ext_ind with
    | h z2 =>
    intro hdeq
    let zdiff : Cocycle P E n := ⟨fun i => E.add (z1.1 i) (E.neg (z2.1 i)), by
      rw [homDiff_add, homDiff_neg, z1.2, z2.2]
      funext k; dsimp only []; rw [mod_neg_zero E, E.zero_add]⟩
    have hdel0 : extMap P delta n (Quot.mk _ zdiff) = extZero P M_C n := by
      change Quot.mk _ (mapCocycle P delta n zdiff) = extZero P M_C n
      rw [ext_eq_zero_iff]
      have hrel : CohomRel P M_C n (mapCocycle P delta n z1) (mapCocycle P delta n z2) :=
        (cohom_eq_iff P M_C n _ _).mp hdeq
      have hfun : (fun i => delta.toFun (E.add (z1.1 i) (E.neg (z2.1 i)))) =
          (fun i => M_C.add (delta.toFun (z1.1 i)) (M_C.neg (delta.toFun (z2.1 i)))) := by
        funext i; rw [delta.map_add, linMap_neg delta]
      change IsCoboundary P M_C n (fun i => delta.toFun (E.add (z1.1 i) (E.neg (z2.1 i))))
      rw [hfun]
      exact hrel
    rcases ((h1c n).2.1 (Quot.mk _ zdiff)).mp hdel0 with ⟨k, hk⟩
    have hk0 : k = extZero P (regMod W.R) n := hvan n hn k
    rw [hk0] at hk
    have hi0 : extMap P (milnorIota W) n (extZero P (regMod W.R) n) = extZero P E n := by
      change Quot.mk _ (mapCocycle P (milnorIota W) n ⟨fun _ => W.R.zero, homDiff_zero P (regMod W.R) n⟩) = extZero P E n
      rw [ext_eq_zero_iff]
      have h0 : (fun _ : Fin (P.rank n) => (milnorIota W).toFun W.R.zero) = fun _ => E.zero := by
        funext _; exact (milnorIota W).map_zero
      change IsCoboundary P E n (fun _ => (milnorIota W).toFun W.R.zero)
      rw [h0]
      cases n with
      | zero => rfl
      | succ m => exact ⟨fun _ => E.zero, homDiff_zero P E m⟩
    have hzd0 : Quot.mk (CohomRel P E n) zdiff = extZero P E n := hk.symm.trans hi0
    have hcob : IsCoboundary P E n zdiff.1 := (ext_eq_zero_iff P E n zdiff).mp hzd0
    exact Quot.sound hcob
  · -- Surjectivity of delta_*^n
    intro q
    rcases ((h1c n).1 q).1 with ⟨k, hk⟩
    have hk0 : k = extZero P (regMod W.R) (n + 1) := hvan (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) k
    rw [hk0] at hk
    exact ((h1c n).2.2.1 q).mp hk

end Part1

/-! ## Part 2: General 2-Periodic Hypersurface / Nodal Resolution -/

section Part2

private theorem periodic_homDiff_apply {R : CommRingData} (x y : R.Carrier) (hxy : R.mul x y = R.zero)
    (N : RMod R) (n : Nat) (f : Fin ((periodicFreeRes R x y hxy).rank n) → N.Carrier)
    (k : Fin ((periodicFreeRes R x y hxy).rank (n + 1))) :
    homDiff (periodicFreeRes R x y hxy) N n f k =
    N.smul (if n % 2 = 0 then y else x) (f ⟨0, Nat.lt_succ_self 0⟩) := by
  change N.add (N.smul (if n % 2 = 0 then y else x) (f ⟨0, Nat.lt_succ_self 0⟩)) N.zero = _
  exact mod_add_zero N _

private theorem fin1_eq_zero (i : Fin 1) : i = ⟨0, Nat.lt_succ_self 0⟩ :=
  Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt))

private theorem part2_periodic (R : CommRingData) (x y : R.Carrier)
    (hxy : R.mul x y = R.zero)
    (hann_y : ∀ r, R.mul y r = R.zero → ∃ s, R.mul x s = r)
    (hann_x : ∀ r, R.mul x r = R.zero → ∃ s, R.mul y s = r) :
    let P := periodicFreeRes R x y hxy
    (∃ e0 : Ext P (regMod R) 0 ≃ { r : R.Carrier // R.mul y r = R.zero },
      ∀ z : Cocycle P (regMod R) 0, (e0 (Quot.mk _ z)).1 = z.1 ⟨0, Nat.lt_succ_self 0⟩) ∧
    (∀ n : Nat, 1 ≤ n → ∀ k : Ext P (regMod R) n, k = extZero P (regMod R) n) ∧
    (∀ (N : RMod R) (n : Nat), 1 ≤ n →
      ∃ ePer : Ext P N (n + 2) ≃ Ext P N n,
        ∀ z : Cocycle P N (n + 2),
          ePer (Quot.mk _ z) = Quot.mk _ ⟨z.1, by
            funext k
            have hk : modSumFin N 1 (fun i => N.smul (if (n + 2) % 2 = 0 then y else x) (z.1 i)) = N.zero :=
              congrFun z.2 k
            rw [Nat.add_mod_right] at hk
            exact hk⟩) := by
  let P := periodicFreeRes R x y hxy
  refine ⟨?_, ?_, ?_⟩
  · -- (2a) Ext^0 ~ ann(y)
    let toF : Ext P (regMod R) 0 → { r : R.Carrier // R.mul y r = R.zero } :=
      Quot.lift (fun z => ⟨z.1 ⟨0, Nat.lt_succ_self 0⟩, by
        have h := congrFun z.2 ⟨0, Nat.lt_succ_self 0⟩
        exact (periodic_homDiff_apply x y hxy (regMod R) 0 z.1 ⟨0, Nat.lt_succ_self 0⟩).symm.trans h⟩) (by
        intro z1 z2 hrel
        apply Subtype.ext
        have h0 : R.add (z1.1 ⟨0, Nat.lt_succ_self 0⟩) (R.neg (z2.1 ⟨0, Nat.lt_succ_self 0⟩)) = R.zero :=
          congrFun hrel ⟨0, Nat.lt_succ_self 0⟩
        exact (ring_sub_eq_zero_iff R _ _).mp h0)
    let invF : { r : R.Carrier // R.mul y r = R.zero } → Ext P (regMod R) 0 :=
      fun r => Quot.mk _ ⟨fun _ => r.1, by
        funext k
        exact (periodic_homDiff_apply x y hxy (regMod R) 0 (fun _ => r.1) k).trans r.2⟩
    refine ⟨{
      toFun := toF
      invFun := invF
      left_inv := ext_ind (fun z => by
        change Quot.mk _ _ = Quot.mk _ z
        congr 1
        apply Subtype.ext
        funext i
        rw [fin1_eq_zero i]; rfl)
      right_inv := fun _ => Subtype.ext rfl
    }, fun _ => rfl⟩
  · -- (2a) Ext^n(R/(y), R) = 0 for n >= 1
    intro n hn k
    induction k using ext_ind with
    | h z =>
    rw [ext_eq_zero_iff]
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 hn)
    | succ m =>
      have hz := congrFun z.2 ⟨0, Nat.lt_succ_self 0⟩
      rw [periodic_homDiff_apply] at hz
      by_cases hm : m % 2 = 0
      · have hm1 : (m + 1) % 2 ≠ 0 := by omega
        rw [if_neg hm1] at hz
        rcases hann_x (z.1 ⟨0, Nat.lt_succ_self 0⟩) hz with ⟨s, hs⟩
        refine ⟨fun _ => s, ?_⟩
        funext k
        rw [periodic_homDiff_apply x y hxy (regMod R) m (fun _ => s) k, if_pos hm, fin1_eq_zero k]; exact hs
      · have hm1 : (m + 1) % 2 = 0 := by omega
        rw [if_pos hm1] at hz
        rcases hann_y (z.1 ⟨0, Nat.lt_succ_self 0⟩) hz with ⟨s, hs⟩
        refine ⟨fun _ => s, ?_⟩
        funext k
        rw [periodic_homDiff_apply x y hxy (regMod R) m (fun _ => s) k, if_neg hm, fin1_eq_zero k]; exact hs
  · -- (2b) 2-periodicity for n >= 1
    intro N n hn
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 hn)
    | succ m =>
      let downZ : Cocycle P N (m + 1 + 2) → Cocycle P N (m + 1) :=
        fun z => ⟨z.1, by
          funext k
          have hk : modSumFin N 1 (fun i => N.smul (if (m + 1 + 2) % 2 = 0 then y else x) (z.1 i)) = N.zero :=
            congrFun z.2 k
          rw [Nat.add_mod_right] at hk
          exact hk⟩
      let upZ : Cocycle P N (m + 1) → Cocycle P N (m + 1 + 2) :=
        fun z => ⟨z.1, by
          funext k
          have hk : modSumFin N 1 (fun i => N.smul (if (m + 1) % 2 = 0 then y else x) (z.1 i)) = N.zero :=
            congrFun z.2 k
          change modSumFin N 1 (fun i => N.smul (if (m + 1 + 2) % 2 = 0 then y else x) (z.1 i)) = N.zero
          rw [Nat.add_mod_right]
          exact hk⟩
      let toF : Ext P N (m + 1 + 2) → Ext P N (m + 1) :=
        Quot.lift (fun z => Quot.mk _ (downZ z)) (by
          intro z1 z2 hrel
          apply Quot.sound
          rcases hrel with ⟨g, hg⟩
          refine ⟨g, ?_⟩
          funext k
          have hk : modSumFin N 1 (fun i => N.smul (if (m + 2) % 2 = 0 then y else x) (g i)) =
              N.add (z1.1 k) (N.neg (z2.1 k)) := congrFun hg k
          rw [Nat.add_mod_right] at hk
          exact hk)
      let invF : Ext P N (m + 1) → Ext P N (m + 1 + 2) :=
        Quot.lift (fun z => Quot.mk _ (upZ z)) (by
          intro z1 z2 hrel
          apply Quot.sound
          rcases hrel with ⟨g, hg⟩
          refine ⟨g, ?_⟩
          funext k
          have hk : modSumFin N 1 (fun i => N.smul (if m % 2 = 0 then y else x) (g i)) =
              N.add (z1.1 k) (N.neg (z2.1 k)) := congrFun hg k
          change modSumFin N 1 (fun i => N.smul (if (m + 2) % 2 = 0 then y else x) (g i)) = _
          rw [Nat.add_mod_right]
          exact hk)
      refine ⟨{
        toFun := toF
        invFun := invF
        left_inv := ext_ind (fun _ => rfl)
        right_inv := ext_ind (fun _ => rfl)
      }, fun _ => rfl⟩

end Part2

/-! ## Part 3: Concrete Nodal Gluing Witness W = A^1_x union_{0} A^1_y over F_2 -/

section Part3

/-- XOR sum over Fin m. -/
private def xorFin : ∀ m : Nat, (Fin m → Bool) → Bool
  | 0, _ => false
  | m + 1, f => xor (f ⟨m, Nat.lt_succ_self m⟩) (xorFin m (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))

private theorem xorFin_zero (m : Nat) (f : Fin m → Bool) (hf : ∀ i, f i = false) :
    xorFin m f = false := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change xor (f ⟨m, Nat.lt_succ_self m⟩) (xorFin m _) = false
    rw [hf ⟨m, Nat.lt_succ_self m⟩, ih _ (fun j => hf _)]
    rfl

private theorem xorFin_xor (m : Nat) (f g : Fin m → Bool) :
    xorFin m (fun i => xor (f i) (g i)) = xor (xorFin m f) (xorFin m g) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change xor (xor (f ⟨m, Nat.lt_succ_self m⟩) (g ⟨m, Nat.lt_succ_self m⟩))
      (xorFin m (fun j => xor (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) (g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))) =
      xor (xor (f ⟨m, Nat.lt_succ_self m⟩) (xorFin m _)) (xor (g ⟨m, Nat.lt_succ_self m⟩) (xorFin m _))
    rw [ih]
    cases f ⟨m, Nat.lt_succ_self m⟩ <;> cases g ⟨m, Nat.lt_succ_self m⟩ <;>
      cases xorFin m (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) <;>
      cases xorFin m (fun j => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) <;> rfl

private theorem xorFin_and_left (m : Nat) (b : Bool) (f : Fin m → Bool) :
    xorFin m (fun i => b && f i) = (b && xorFin m f) := by
  cases b
  · exact xorFin_zero m _ (fun _ => rfl)
  · rfl

private theorem xorFin_and_right (m : Nat) (f : Fin m → Bool) (b : Bool) :
    xorFin m (fun i => f i && b) = (xorFin m f && b) := by
  have h1 : (fun i => f i && b) = (fun i => b && f i) := by
    funext i; cases f i <;> cases b <;> rfl
  rw [h1, xorFin_and_left]
  cases xorFin m f <;> cases b <;> rfl

private theorem xorFin_swap (m k : Nat) (f : Fin m → Fin k → Bool) :
    xorFin m (fun i => xorFin k (fun j => f i j)) =
    xorFin k (fun j => xorFin m (fun i => f i j)) := by
  induction m with
  | zero => exact (xorFin_zero k (fun _ => false) (fun _ => rfl)).symm
  | succ m ih =>
    change xor (xorFin k (fun j => f ⟨m, Nat.lt_succ_self m⟩ j))
      (xorFin m (fun i => xorFin k (fun j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j))) =
      xorFin k (fun j => xor (f ⟨m, Nat.lt_succ_self m⟩ j)
        (xorFin m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)))
    rw [ih, ← xorFin_xor]

private theorem xorFin_single (m : Nat) (j0 : Fin m) (f : Fin m → Bool)
    (hf : ∀ i, i ≠ j0 → f i = false) :
    xorFin m f = f j0 := by
  induction m with
  | zero => exact Fin.elim0 j0
  | succ m ih =>
    change xor (f ⟨m, Nat.lt_succ_self m⟩) (xorFin m (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) = f j0
    by_cases h : j0.val = m
    · have hj : j0 = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext h
      subst hj
      rw [xorFin_zero m _ (fun j => hf _ (fun heq => Nat.ne_of_lt j.isLt (congrArg Fin.val heq)))]
      cases f ⟨m, Nat.lt_succ_self m⟩ <;> rfl
    · have hlt : j0.val < m := by omega
      have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ j0 := fun heq => h (congrArg Fin.val heq).symm
      rw [hf _ hne, Bool.false_xor]
      exact ih ⟨j0.val, hlt⟩ _ (fun j hj => hf ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ (fun heq => by have hv : j.val = j0.val := congrArg Fin.val heq; exact hj (Fin.ext hv)))

private theorem xorFin_rev (m : Nat) (f : Fin m → Bool) :
    xorFin m (fun i => f ⟨m - 1 - i.val, by omega⟩) = xorFin m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    -- Split off the last term on RHS and the 0th term on LHS
    have hsplit : ∀ (k : Nat) (g : Fin (k + 1) → Bool),
        xorFin (k + 1) g = xor (g ⟨0, Nat.zero_lt_succ k⟩) (xorFin k (fun j => g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) := by
      intro k
      induction k with
      | zero => intro g; change xor (g ⟨0, _⟩) false = xor (g ⟨0, _⟩) false; rfl
      | succ k ihk =>
        intro g
        change xor (g ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) (xorFin (k + 1) (fun j => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) =
          xor (g ⟨0, _⟩) (xor (g ⟨k + 1, _⟩) (xorFin k (fun j => g ⟨j.val + 1, _⟩)))
        rw [ihk]
        cases g ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ <;> cases g ⟨0, Nat.zero_lt_succ (k + 1)⟩ <;>
          cases xorFin k (fun j => g ⟨j.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ j.isLt)⟩) <;> rfl
    rw [hsplit m (fun i => f ⟨m + 1 - 1 - i.val, by omega⟩)]
    have h0 : (⟨m + 1 - 1 - 0, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only []; omega)
    rw [h0]
    have htail : (fun j : Fin m => f ⟨m + 1 - 1 - (j.val + 1), by omega⟩) =
        (fun j : Fin m => f ⟨(m - 1 - j.val), by omega⟩) := by
      funext j; congr 1; apply Fin.ext; dsimp only []; omega
    rw [htail]
    exact congrArg (xor (f ⟨m, Nat.lt_succ_self m⟩)) (ih (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))

private theorem xorFin_extend (m n : Nat) (hmn : m ≤ n) (f : Nat → Bool)
    (hf : ∀ k, m ≤ k → f k = false) :
    xorFin m (fun i => f i.val) = xorFin n (fun i => f i.val) := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
    subst hm; rfl
  | succ n ih =>
    by_cases h : m = n + 1
    · subst h; rfl
    · have hle : m ≤ n := by omega
      change xorFin m (fun i => f i.val) = xor (f n) (xorFin n (fun i => f i.val))
      rw [hf n hle, Bool.false_xor]
      exact ih hle

/-- Polynomials over F_2 as finitely-supported functions Nat -> Bool. -/
private abbrev PolyF2 : Type :=
  { f : Nat → Bool // ∃ N : Nat, ∀ k, N ≤ k → f k = false }

private def polyZero : PolyF2 := ⟨fun _ => false, ⟨0, fun _ _ => rfl⟩⟩

private def polyOne : PolyF2 := ⟨fun k => k == 0, ⟨1, fun k hk => by
  cases k with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hk)
  | succ _ => rfl⟩⟩

private def polyX : PolyF2 := ⟨fun k => k == 1, ⟨2, fun k hk => by
  cases k with
  | zero => exact False.elim (Nat.not_succ_le_zero 1 hk)
  | succ k =>
    cases k with
    | zero => exact False.elim (by omega)
    | succ _ => rfl⟩⟩

private def polyConst (b : Bool) : PolyF2 :=
  ⟨fun k => if k = 0 then b else false, ⟨1, fun k hk => by
    have hne : k ≠ 0 := by omega
    dsimp only []; rw [if_neg hne]⟩⟩

private def polyAdd (p q : PolyF2) : PolyF2 :=
  ⟨fun k => xor (p.1 k) (q.1 k), by
    rcases p.2 with ⟨N1, h1⟩
    rcases q.2 with ⟨N2, h2⟩
    refine ⟨N1 + N2, fun k hk => ?_⟩
    dsimp only []; rw [h1 k (by omega), h2 k (by omega)]
    rfl⟩

private def polyMul (p q : PolyF2) : PolyF2 :=
  ⟨fun k => xorFin (k + 1) (fun i => p.1 i.val && q.1 (k - i.val)), by
    rcases p.2 with ⟨N1, h1⟩
    rcases q.2 with ⟨N2, h2⟩
    refine ⟨N1 + N2, fun k hk => ?_⟩
    apply xorFin_zero
    intro i
    by_cases hi : N1 ≤ i.val
    · rw [h1 i.val hi, Bool.false_and]
    · rw [h2 (k - i.val) (by omega), Bool.and_false]⟩

private def polyShiftDown (p : PolyF2) : PolyF2 :=
  ⟨fun k => p.1 (k + 1), by
    rcases p.2 with ⟨N, hN⟩
    exact ⟨N, fun k hk => hN (k + 1) (by omega)⟩⟩

private theorem polyMul_comm (p q : PolyF2) : polyMul p q = polyMul q p := by
  apply Subtype.ext
  funext k
  change xorFin (k + 1) (fun i => p.1 i.val && q.1 (k - i.val)) =
    xorFin (k + 1) (fun i => q.1 i.val && p.1 (k - i.val))
  rw [← xorFin_rev (k + 1) (fun i => q.1 i.val && p.1 (k - i.val))]
  congr 1
  funext i
  have h1 : k + 1 - 1 - i.val = k - i.val := by omega
  have h2 : k - (k - i.val) = i.val := by omega
  dsimp only []
  rw [h1, h2]
  cases p.1 i.val <;> cases q.1 (k - i.val) <;> rfl

private theorem polyMul_one_left (p : PolyF2) : polyMul polyOne p = p := by
  apply Subtype.ext
  funext k
  change xorFin (k + 1) (fun i => (i.val == 0) && p.1 (k - i.val)) = p.1 k
  rw [xorFin_single (k + 1) ⟨0, Nat.zero_lt_succ k⟩ _ (fun i hi => by
    have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
    cases hv : i.val with
    | zero => exact False.elim (hne hv)
    | succ _ => rfl)]
  change (true && p.1 (k - 0)) = p.1 k
  rw [Nat.sub_zero, Bool.true_and]

private theorem polyMul_left_distrib (p q r : PolyF2) :
    polyMul p (polyAdd q r) = polyAdd (polyMul p q) (polyMul p r) := by
  apply Subtype.ext
  funext k
  change xorFin (k + 1) (fun i => p.1 i.val && xor (q.1 (k - i.val)) (r.1 (k - i.val))) =
    xor (xorFin (k + 1) (fun i => p.1 i.val && q.1 (k - i.val)))
        (xorFin (k + 1) (fun i => p.1 i.val && r.1 (k - i.val)))
  rw [← xorFin_xor]
  congr 1
  funext i
  cases p.1 i.val <;> cases q.1 (k - i.val) <;> cases r.1 (k - i.val) <;> rfl

private theorem polyMul_assoc (p q r : PolyF2) :
    polyMul (polyMul p q) r = polyMul p (polyMul q r) := by
  apply Subtype.ext
  funext k
  -- Express both sides as double xorFin over Fin (k + 1) x Fin (k + 1)
  let F : Fin (k + 1) → Fin (k + 1) → Bool := fun a b =>
    if a.val + b.val ≤ k then (p.1 a.val && q.1 b.val) && r.1 (k - a.val - b.val) else false
  have hlhs : (polyMul (polyMul p q) r).1 k = xorFin (k + 1) (fun a => xorFin (k + 1) (fun b => F a b)) := by
    change xorFin (k + 1) (fun s => xorFin (s.val + 1) (fun a => p.1 a.val && q.1 (s.val - a.val)) && r.1 (k - s.val)) = _
    have h1 : (fun s : Fin (k + 1) => xorFin (s.val + 1) (fun a => p.1 a.val && q.1 (s.val - a.val)) && r.1 (k - s.val)) =
        (fun s : Fin (k + 1) => xorFin (k + 1) (fun a =>
          if a.val ≤ s.val then (p.1 a.val && q.1 (s.val - a.val)) && r.1 (k - s.val) else false)) := by
      funext s
      rw [← xorFin_and_right]
      have hle : s.val + 1 ≤ k + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.mp s.isLt)
      have hext := xorFin_extend (s.val + 1) (k + 1) hle
        (fun a => if a ≤ s.val then (p.1 a && q.1 (s.val - a)) && r.1 (k - s.val) else false)
        (fun a ha => if_neg (by omega))
      rw [← hext]
      congr 1
      funext a
      rw [if_pos (Nat.lt_succ_iff.mp a.isLt)]
    rw [h1, xorFin_swap]
    congr 1
    funext a
    -- Reindex s (with a ≤ s ≤ k) to b = s - a (with 0 ≤ b ≤ k - a)
    have hshift : ∀ (m : Nat) (g : Nat → Bool),
        xorFin (m + 1) (fun s => if a.val ≤ s.val then g (s.val - a.val) else false) =
        xorFin (m + 1) (fun b => if a.val + b.val ≤ m then g b.val else false) := by
      intro m g
      have hleft : xorFin (m + 1) (fun s => if a.val ≤ s.val then g (s.val - a.val) else false) =
          xorFin (m + 1 - a.val) (fun b => g b.val) := by
        induction m with
        | zero =>
          by_cases ha0 : a.val = 0
          · rw [ha0]; change xor (if 0 ≤ 0 then g 0 else false) false = xor (g 0) false; rfl
          · have h1 : ¬ (a.val ≤ 0) := by omega
            have h2 : 0 + 1 - a.val = 0 := by omega
            rw [h2]; change xor (if a.val ≤ 0 then g (0 - a.val) else false) false = false
            rw [if_neg h1]; rfl
        | succ m ihm =>
          by_cases ha : a.val ≤ m + 1
          · have hsub : m + 1 + 1 - a.val = (m + 1 - a.val) + 1 := by omega
            rw [hsub]
            change xor (if a.val ≤ m + 1 then g (m + 1 - a.val) else false)
              (xorFin (m + 1) (fun s => if a.val ≤ s.val then g (s.val - a.val) else false)) =
              xor (g (m + 1 - a.val)) (xorFin (m + 1 - a.val) (fun b => g b.val))
            rw [if_pos ha, ihm]
          · have hsub : m + 1 + 1 - a.val = 0 := by omega
            rw [hsub]
            exact xorFin_zero (m + 2) _ (fun s => if_neg (by omega))
      have hright : xorFin (m + 1) (fun b => if a.val + b.val ≤ m then g b.val else false) =
          xorFin (m + 1 - a.val) (fun b => g b.val) := by
        have hle : m + 1 - a.val ≤ m + 1 := Nat.sub_le (m + 1) a.val
        rw [← xorFin_extend (m + 1 - a.val) (m + 1) hle
          (fun b => if a.val + b ≤ m then g b else false)
          (fun b hb => if_neg (by omega))]
        congr 1
        funext b
        rw [if_pos (by omega)]
      exact hleft.trans hright.symm
    have hinst := hshift k (fun b => (p.1 a.val && q.1 b) && r.1 (k - (a.val + b)))
    have hL : (fun s : Fin (k + 1) => if a.val ≤ s.val then (p.1 a.val && q.1 (s.val - a.val)) && r.1 (k - s.val) else false) =
        (fun s : Fin (k + 1) => if a.val ≤ s.val then (p.1 a.val && q.1 (s.val - a.val)) && r.1 (k - (a.val + (s.val - a.val))) else false) := by
      funext s
      by_cases hs : a.val ≤ s.val
      · rw [if_pos hs, if_pos hs, Nat.add_sub_of_le hs]
      · rw [if_neg hs, if_neg hs]
    have hR : (fun b : Fin (k + 1) => if a.val + b.val ≤ k then (p.1 a.val && q.1 b.val) && r.1 (k - (a.val + b.val)) else false) =
        (fun b : Fin (k + 1) => F a b) := by
      funext b
      by_cases hb : a.val + b.val ≤ k
      · dsimp only [F]; rw [if_pos hb, if_pos hb, Nat.sub_add_eq]
      · dsimp only [F]; rw [if_neg hb, if_neg hb]
    rw [hL, hinst, hR]
  have hrhs : (polyMul p (polyMul q r)).1 k = xorFin (k + 1) (fun a => xorFin (k + 1) (fun b => F a b)) := by
    change xorFin (k + 1) (fun a => p.1 a.val && xorFin (k - a.val + 1) (fun b => q.1 b.val && r.1 (k - a.val - b.val))) = _
    congr 1
    funext a
    rw [← xorFin_and_left]
    have hle : k - a.val + 1 ≤ k + 1 := Nat.succ_le_succ (Nat.sub_le k a.val)
    have hext := xorFin_extend (k - a.val + 1) (k + 1) hle
      (fun b => if a.val + b ≤ k then (p.1 a.val && q.1 b) && r.1 (k - a.val - b) else false)
      (fun b hb => if_neg (by omega))
    rw [← hext]
    congr 1
    funext b
    rw [if_pos (by omega)]
    cases p.1 a.val <;> cases q.1 b.val <;> cases r.1 (k - a.val - b.val) <;> rfl
  exact hlhs.trans hrhs.symm

private def polyRing : CommRingData where
  Carrier := PolyF2
  zero := polyZero
  one := polyOne
  add := polyAdd
  neg := id
  mul := polyMul
  add_assoc := fun a b c => Subtype.ext (funext fun k => by
    change xor (xor (a.1 k) (b.1 k)) (c.1 k) = xor (a.1 k) (xor (b.1 k) (c.1 k))
    cases a.1 k <;> cases b.1 k <;> cases c.1 k <;> rfl)
  zero_add := fun a => Subtype.ext (funext fun k => by
    change xor false (a.1 k) = a.1 k; cases a.1 k <;> rfl)
  add_comm := fun a b => Subtype.ext (funext fun k => by
    change xor (a.1 k) (b.1 k) = xor (b.1 k) (a.1 k)
    cases a.1 k <;> cases b.1 k <;> rfl)
  add_neg := fun a => Subtype.ext (funext fun k => by
    change xor (a.1 k) (a.1 k) = false; cases a.1 k <;> rfl)
  mul_assoc := polyMul_assoc
  one_mul := polyMul_one_left
  mul_comm := polyMul_comm
  left_distrib := polyMul_left_distrib

private def f2Ring : CommRingData where
  Carrier := Bool
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  add_neg := fun a => by cases a <;> rfl
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_comm := fun a b => by cases a <;> cases b <;> rfl
  left_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> rfl

/-- Constructive least nonzero index of a nonzero PolyF2 (no Classical.choice). -/
private theorem poly_exists_least_nonzero (p : PolyF2) (hp : p ≠ polyZero) :
    ∃ i0 : Nat, p.1 i0 = true ∧ ∀ j, j < i0 → p.1 j = false := by
  have hscan : ∀ (N : Nat), (∀ k, N ≤ k → p.1 k = false) →
      (∀ j, j < N → p.1 j = false) ∨ (∃ i0, p.1 i0 = true ∧ ∀ j, j < i0 → p.1 j = false) := by
    intro N
    induction N with
    | zero => intro _; exact Or.inl (fun j hj => False.elim (Nat.not_lt_zero j hj))
    | succ N ih =>
      intro hN
      by_cases hprev : ∀ j, j < N → p.1 j = false
      · cases hval : p.1 N
        · exact Or.inl (fun j hj => by
            by_cases hlt : j < N
            · exact hprev j hlt
            · have heq : j = N := by omega
              subst heq; exact hval)
        · exact Or.inr ⟨N, hval, hprev⟩
      · -- Find the least index < N by descending induction
        have hfind : ∀ (M : Nat), M ≤ N →
            (∀ j, j < M → p.1 j = false) ∨ (∃ i0, p.1 i0 = true ∧ ∀ j, j < i0 → p.1 j = false) := by
          intro M
          induction M with
          | zero => intro _; exact Or.inl (fun j hj => False.elim (Nat.not_lt_zero j hj))
          | succ M ihM =>
            intro hMN
            cases ihM (Nat.le_of_succ_le hMN) with
            | inr ex => exact Or.inr ex
            | inl all0 =>
              cases hM : p.1 M
              · exact Or.inl (fun j hj => by
                  by_cases hlt : j < M
                  · exact all0 j hlt
                  · have heq : j = M := by omega
                    subst heq; exact hM)
              · exact Or.inr ⟨M, hM, all0⟩
        cases hfind N (Nat.le_refl N) with
        | inl all0 => exact False.elim (hprev all0)
        | inr ex => exact Or.inr ex
  rcases p.2 with ⟨N, hN⟩
  cases hscan N hN with
  | inr ex => exact ex
  | inl all0 =>
    exfalso
    apply hp
    apply Subtype.ext
    funext k
    by_cases hk : k < N
    · exact all0 k hk
    · exact hN k (Nat.le_of_not_lt hk)

private theorem polyRing_isDomain : IsDomain polyRing := by
  constructor
  · intro h
    have h0 : (polyOne.1 0) = (polyZero.1 0) := congrFun (congrArg Subtype.val h) 0
    exact Bool.noConfusion h0
  · intro a b hab
    -- Decide a = 0 constructively using its support bound
    have decZero : ∀ p : PolyF2, p = polyZero ∨ p ≠ polyZero := by
      intro p
      have hcheck : ∀ (N : Nat), (∀ k, N ≤ k → p.1 k = false) → p = polyZero ∨ p ≠ polyZero := by
        intro N
        induction N with
        | zero =>
          intro h0
          exact Or.inl (Subtype.ext (funext fun k => h0 k (Nat.zero_le k)))
        | succ N ih =>
          intro hN
          cases hval : p.1 N
          · exact ih (fun k hk => by
              by_cases hlt : N = k
              · subst hlt; exact hval
              · exact hN k (by omega))
          · exact Or.inr (fun heq => by
              have h0 : p.1 N = false := congrFun (congrArg Subtype.val heq) N
              rw [hval] at h0; exact Bool.noConfusion h0)
      rcases p.2 with ⟨N, hN⟩
      exact hcheck N hN
    cases decZero a with
    | inl ha => exact Or.inl ha
    | inr ha =>
      cases decZero b with
      | inl hb => exact Or.inr hb
      | inr hb =>
        exfalso
        rcases poly_exists_least_nonzero a ha with ⟨i0, hi0, hmin_a⟩
        rcases poly_exists_least_nonzero b hb with ⟨j0, hj0, hmin_b⟩
        have hval : (polyMul a b).1 (i0 + j0) = true := by
          change xorFin (i0 + j0 + 1) (fun i => a.1 i.val && b.1 (i0 + j0 - i.val)) = true
          rw [xorFin_single (i0 + j0 + 1) ⟨i0, by omega⟩ _ (fun i hi => by
            have hne : i.val ≠ i0 := fun h => hi (Fin.ext h)
            by_cases hlt : i.val < i0
            · rw [hmin_a i.val hlt, Bool.false_and]
            · rw [hmin_b (i0 + j0 - i.val) (by omega), Bool.and_false])]
          change (a.1 i0 && b.1 (i0 + j0 - i0)) = true
          rw [hi0, Nat.add_sub_cancel_left, hj0]; rfl
        have h0 : (polyMul a b).1 (i0 + j0) = false :=
          congrFun (congrArg Subtype.val hab) (i0 + j0)
        rw [hval] at h0
        exact Bool.noConfusion h0

private theorem polyMul_X_coeff (p : PolyF2) (k : Nat) :
    (polyMul polyX p).1 k = match k with | 0 => false | m + 1 => p.1 m := by
  change xorFin (k + 1) (fun i => (i.val == 1) && p.1 (k - i.val)) = _
  cases k with
  | zero => rfl
  | succ m =>
    rw [xorFin_single (m + 2) ⟨1, by omega⟩ _ (fun i hi => by
      have hne : i.val ≠ 1 := fun h => hi (Fin.ext h)
      cases hv : i.val with
      | zero => rfl
      | succ v =>
        cases v with
        | zero => exact False.elim (hne hv)
        | succ _ => rfl)]
    change (true && p.1 (m + 1 - 1)) = p.1 m
    rw [Nat.add_sub_cancel, Bool.true_and]

private theorem polyMul_X_inj {p q : PolyF2} (h : polyMul polyX p = polyMul polyX q) : p = q := by
  apply Subtype.ext
  funext k
  have hk := congrFun (congrArg Subtype.val h) (k + 1)
  rw [polyMul_X_coeff, polyMul_X_coeff] at hk
  exact hk

private theorem poly_eq_mul_X_iff (p : PolyF2) :
    p.1 0 = false ↔ ∃ q : PolyF2, polyMul polyX q = p := by
  constructor
  · intro h0
    refine ⟨polyShiftDown p, ?_⟩
    apply Subtype.ext
    funext k
    rw [polyMul_X_coeff]
    cases k with
    | zero => exact h0.symm
    | succ m => rfl
  · rintro ⟨q, hq⟩
    rw [← hq, polyMul_X_coeff]

private theorem polyMul_const_zero (p : PolyF2) (q : PolyF2) :
    (polyMul p q).1 0 = (p.1 0 && q.1 0) := by
  change xor (p.1 0 && q.1 0) false = (p.1 0 && q.1 0)
  cases p.1 0 <;> cases q.1 0 <;> rfl

/-- The nodal ring R = F_2[x,y]/(xy) realized as the pullback { (f, g) : PolyF2 x PolyF2 | f(0) = g(0) }. -/
private abbrev NodalRing : Type :=
  { fg : PolyF2 × PolyF2 // fg.1.1 0 = fg.2.1 0 }

private def nodalCommRing : CommRingData where
  Carrier := NodalRing
  zero := ⟨(polyZero, polyZero), rfl⟩
  one := ⟨(polyOne, polyOne), rfl⟩
  add := fun u v => ⟨(polyAdd u.1.1 v.1.1, polyAdd u.1.2 v.1.2), by
    change xor (u.1.1.1 0) (v.1.1.1 0) = xor (u.1.2.1 0) (v.1.2.1 0)
    rw [u.2, v.2]⟩
  neg := id
  mul := fun u v => ⟨(polyMul u.1.1 v.1.1, polyMul u.1.2 v.1.2), by
    rw [polyMul_const_zero, polyMul_const_zero, u.2, v.2]⟩
  add_assoc := fun a b c => Subtype.ext (Prod.ext (polyRing.add_assoc _ _ _) (polyRing.add_assoc _ _ _))
  zero_add := fun a => Subtype.ext (Prod.ext (polyRing.zero_add _) (polyRing.zero_add _))
  add_comm := fun a b => Subtype.ext (Prod.ext (polyRing.add_comm _ _) (polyRing.add_comm _ _))
  add_neg := fun a => Subtype.ext (Prod.ext (polyRing.add_neg _) (polyRing.add_neg _))
  mul_assoc := fun a b c => Subtype.ext (Prod.ext (polyRing.mul_assoc _ _ _) (polyRing.mul_assoc _ _ _))
  one_mul := fun a => Subtype.ext (Prod.ext (polyRing.one_mul _) (polyRing.one_mul _))
  mul_comm := fun a b => Subtype.ext (Prod.ext (polyRing.mul_comm _ _) (polyRing.mul_comm _ _))
  left_distrib := fun a b c => Subtype.ext (Prod.ext (polyRing.left_distrib _ _ _) (polyRing.left_distrib _ _ _))

private def nodalGluing : MilnorGluingData where
  R := nodalCommRing
  A := polyRing
  B := polyRing
  C := f2Ring
  piX := ⟨fun u => u.1.1, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  piY := ⟨fun u => u.1.2, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  qX := ⟨fun p => p.1 0, rfl, rfl, fun _ _ => rfl, fun p q => polyMul_const_zero p q⟩
  qY := ⟨fun p => p.1 0, rfl, rfl, fun _ _ => rfl, fun p q => polyMul_const_zero p q⟩
  comm := fun u => u.2
  qX_surj := fun c => ⟨polyConst c, rfl⟩
  qY_surj := fun c => ⟨polyConst c, rfl⟩
  pullback_inj := fun _ _ h1 h2 => Subtype.ext (Prod.ext h1 h2)
  pullbackLift := fun a b h => ⟨(a, b), h⟩
  pullbackLift_piX := fun _ _ _ => rfl
  pullbackLift_piY := fun _ _ _ => rfl

private def nodalX : nodalGluing.R.Carrier := ⟨(polyX, polyZero), rfl⟩
private def nodalY : nodalGluing.R.Carrier := ⟨(polyZero, polyX), rfl⟩

private theorem nodalXY : nodalGluing.R.mul nodalX nodalY = nodalGluing.R.zero := by
  apply Subtype.ext
  apply Prod.ext
  · exact ring_mul_zero polyRing polyX
  · exact ring_zero_mul polyRing polyX

private theorem nodalX_ne_zero : nodalX ≠ nodalGluing.R.zero := by
  intro h
  have h1 : polyX.1 1 = polyZero.1 1 :=
    congrFun (congrArg (fun u : NodalRing => u.1.1.1) h) 1
  exact Bool.noConfusion h1

private theorem nodalY_ne_zero : nodalY ≠ nodalGluing.R.zero := by
  intro h
  have h1 : polyX.1 1 = polyZero.1 1 :=
    congrFun (congrArg (fun u : NodalRing => u.1.2.1) h) 1
  exact Bool.noConfusion h1

private theorem nodal_ann_y_iff (r : nodalGluing.R.Carrier) :
    nodalGluing.R.mul nodalY r = nodalGluing.R.zero ↔ nodalGluing.piY.toFun r = nodalGluing.B.zero := by
  constructor
  · intro h
    have h2 : polyMul polyX r.1.2 = polyZero := congrArg (fun u : NodalRing => u.1.2) h
    have h0 : polyMul polyX polyZero = polyZero := ring_mul_zero polyRing polyX
    exact polyMul_X_inj (h2.trans h0.symm)
  · intro h
    apply Subtype.ext
    apply Prod.ext
    · exact ring_zero_mul polyRing r.1.1
    · change polyMul polyX r.1.2 = polyZero
      have h' : r.1.2 = polyZero := h
      rw [h']
      exact ring_mul_zero polyRing polyX

private theorem nodal_ann_x_iff (r : nodalGluing.R.Carrier) :
    nodalGluing.R.mul nodalX r = nodalGluing.R.zero ↔ nodalGluing.piX.toFun r = nodalGluing.A.zero := by
  constructor
  · intro h
    have h1 : polyMul polyX r.1.1 = polyZero := congrArg (fun u : NodalRing => u.1.1) h
    have h0 : polyMul polyX polyZero = polyZero := ring_mul_zero polyRing polyX
    exact polyMul_X_inj (h1.trans h0.symm)
  · intro h
    apply Subtype.ext
    apply Prod.ext
    · change polyMul polyX r.1.1 = polyZero
      have h' : r.1.1 = polyZero := h
      rw [h']
      exact ring_mul_zero polyRing polyX
    · exact ring_zero_mul polyRing r.1.2

private theorem nodal_ann_y_gen (r : nodalGluing.R.Carrier)
    (h : nodalGluing.R.mul nodalY r = nodalGluing.R.zero) :
    ∃ s : nodalGluing.R.Carrier, nodalGluing.R.mul nodalX s = r := by
  have hr2 : r.1.2 = polyZero := (nodal_ann_y_iff r).mp h
  have hr10 : r.1.1.1 0 = false := by rw [r.2, hr2]; rfl
  rcases (poly_eq_mul_X_iff r.1.1).mp hr10 with ⟨q, hq⟩
  refine ⟨⟨(q, polyConst (q.1 0)), rfl⟩, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · exact hq
  · change polyMul polyZero (polyConst (q.1 0)) = r.1.2
    rw [hr2]
    exact ring_zero_mul polyRing _

private theorem nodal_ann_x_gen (r : nodalGluing.R.Carrier)
    (h : nodalGluing.R.mul nodalX r = nodalGluing.R.zero) :
    ∃ s : nodalGluing.R.Carrier, nodalGluing.R.mul nodalY s = r := by
  have hr1 : r.1.1 = polyZero := (nodal_ann_x_iff r).mp h
  have hr20 : r.1.2.1 0 = false := by rw [← r.2, hr1]; rfl
  rcases (poly_eq_mul_X_iff r.1.2).mp hr20 with ⟨q, hq⟩
  refine ⟨⟨(polyConst (q.1 0), q), rfl⟩, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · change polyMul polyZero (polyConst (q.1 0)) = r.1.1
    rw [hr1]
    exact ring_zero_mul polyRing _
  · exact hq

private theorem part3_witness :
    ∃ (W : MilnorGluingData) (x y : W.R.Carrier) (hxy : W.R.mul x y = W.R.zero),
      IsDomain W.A ∧ IsDomain W.B ∧
      x ≠ W.R.zero ∧ y ≠ W.R.zero ∧ ¬ IsDomain W.R ∧
      (∀ r, W.R.mul y r = W.R.zero ↔ W.piY.toFun r = W.B.zero) ∧
      (∀ r, W.R.mul x r = W.R.zero ↔ W.piX.toFun r = W.A.zero) ∧
      (∀ r, W.R.mul y r = W.R.zero → ∃ s, W.R.mul x s = r) ∧
      (∀ r, W.R.mul x r = W.R.zero → ∃ s, W.R.mul y s = r) ∧
      let P := periodicFreeRes W.R x y hxy
      (∃ eF2 : W.C.Carrier ≃ Bool, eF2 W.C.zero = false ∧ eF2 W.C.one = true) ∧
      (∃ e0 : Ext P (restrictMod W.piX) 0 ≃ W.A.Carrier,
        ∀ z : Cocycle P (restrictMod W.piX) 0, e0 (Quot.mk _ z) = z.1 ⟨0, Nat.lt_succ_self 0⟩) ∧
      (∀ m : Nat, ∀ z : Ext P (restrictMod W.piX) (2 * m + 1),
        z = extZero P (restrictMod W.piX) (2 * m + 1)) ∧
      (∀ m : Nat, ∃ eEven : Ext P (restrictMod W.piX) (2 * m + 2) ≃ W.C.Carrier,
        ∀ z : Cocycle P (restrictMod W.piX) (2 * m + 2),
          eEven (Quot.mk _ z) = W.qX.toFun (z.1 ⟨0, Nat.lt_succ_self 0⟩)) ∧
      (∀ z : Ext P (restrictMod W.piY) 0, z = extZero P (restrictMod W.piY) 0) ∧
      (∀ m : Nat, ∃ eOdd : Ext P (restrictMod W.piY) (2 * m + 1) ≃ W.C.Carrier,
        ∀ z : Cocycle P (restrictMod W.piY) (2 * m + 1),
          eOdd (Quot.mk _ z) = W.qY.toFun (z.1 ⟨0, Nat.lt_succ_self 0⟩)) ∧
      (∀ m : Nat, ∀ z : Ext P (restrictMod W.piY) (2 * m + 2),
        z = extZero P (restrictMod W.piY) (2 * m + 2)) ∧
      (∃ u0 : Ext P (regMod W.R) 0, u0 ≠ extZero P (regMod W.R) 0) ∧
      (∀ n : Nat, 1 ≤ n → ∀ k : Ext P (regMod W.R) n, k = extZero P (regMod W.R) n) ∧
      (∀ n : Nat, ∃ eC : Ext P (milnorCMod W) n ≃ W.C.Carrier,
        ∀ z : Cocycle P (milnorCMod W) n,
          eC (Quot.mk _ z) = z.1 ⟨0, Nat.lt_succ_self 0⟩) := by
  refine ⟨nodalGluing, nodalX, nodalY, nodalXY,
    polyRing_isDomain, polyRing_isDomain,
    nodalX_ne_zero, nodalY_ne_zero,
    fun hdom => by
      cases hdom.2 nodalX nodalY nodalXY with
      | inl hx => exact nodalX_ne_zero hx
      | inr hy => exact nodalY_ne_zero hy,
    nodal_ann_y_iff, nodal_ann_x_iff, nodal_ann_y_gen, nodal_ann_x_gen, ?_⟩
  let P := periodicFreeRes nodalGluing.R nodalX nodalY nodalXY
  refine ⟨⟨Equiv.refl Bool, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (3a) Ext^0(O_X, O_X) ~ F_2[x]
    let toF : Ext P (restrictMod nodalGluing.piX) 0 → PolyF2 :=
      Quot.lift (fun z => z.1 ⟨0, Nat.lt_succ_self 0⟩) (fun z1 z2 hrel => by
        have h0 : polyAdd (z1.1 ⟨0, Nat.lt_succ_self 0⟩) (z2.1 ⟨0, Nat.lt_succ_self 0⟩) = polyZero :=
          congrFun hrel ⟨0, Nat.lt_succ_self 0⟩
        exact (ring_sub_eq_zero_iff polyRing _ _).mp h0)
    let invF : PolyF2 → Ext P (restrictMod nodalGluing.piX) 0 :=
      fun p => Quot.mk _ ⟨fun _ => p, by
        funext k
        exact (periodic_homDiff_apply nodalX nodalY nodalXY (restrictMod nodalGluing.piX) 0 (fun _ => p) k).trans (ring_zero_mul polyRing p)⟩
    refine ⟨{
      toFun := toF
      invFun := invF
      left_inv := ext_ind (fun z => by
        change Quot.mk _ _ = Quot.mk _ z
        congr 1; apply Subtype.ext; funext i; rw [fin1_eq_zero i]; rfl)
      right_inv := fun _ => rfl
    }, fun _ => rfl⟩
  · -- (3a) Ext^{2m+1}(O_X, O_X) = 0
    intro m z
    induction z using ext_ind with
    | h zc =>
    rw [ext_eq_zero_iff]
    have hz := congrFun zc.2 ⟨0, Nat.lt_succ_self 0⟩
    rw [periodic_homDiff_apply] at hz
    have hodd : (2 * m + 1) % 2 ≠ 0 := by omega
    rw [if_neg hodd] at hz
    have hp0 : zc.1 ⟨0, Nat.lt_succ_self 0⟩ = polyZero :=
      polyMul_X_inj (hz.trans (ring_mul_zero polyRing polyX).symm)
    refine ⟨fun _ => polyZero, ?_⟩
    funext k
    rw [periodic_homDiff_apply nodalX nodalY nodalXY (restrictMod nodalGluing.piX) (2 * m) (fun _ => polyZero) k]
    have hev : (2 * m) % 2 = 0 := by omega
    rw [if_pos hev, fin1_eq_zero k]
    exact (ring_zero_mul polyRing polyZero).trans hp0.symm
  · -- (3a) Ext^{2m+2}(O_X, O_X) ~ F_2
    intro m
    let toF : Ext P (restrictMod nodalGluing.piX) (2 * m + 2) → Bool :=
      Quot.lift (fun z => (z.1 ⟨0, Nat.lt_succ_self 0⟩).1 0) (fun z1 z2 hrel => by
        rcases hrel with ⟨g, hg⟩
        have h0 := (periodic_homDiff_apply nodalX nodalY nodalXY _ _ g ⟨0, Nat.lt_succ_self 0⟩).symm.trans (congrFun hg ⟨0, Nat.lt_succ_self 0⟩)
        have hodd : (2 * m + 1) % 2 ≠ 0 := by omega
        rw [if_neg hodd] at h0
        have hc0 : (polyMul polyX (g ⟨0, Nat.lt_succ_self 0⟩)).1 0 = false := polyMul_X_coeff _ 0
        have hsub0 : xor ((z1.1 ⟨0, Nat.lt_succ_self 0⟩).1 0) ((z2.1 ⟨0, Nat.lt_succ_self 0⟩).1 0) = false := by
          have h0' : (polyMul polyX (g ⟨0, Nat.lt_succ_self 0⟩)).1 0 = xor ((z1.1 ⟨0, Nat.lt_succ_self 0⟩).1 0) ((z2.1 ⟨0, Nat.lt_succ_self 0⟩).1 0) := congrFun (congrArg Subtype.val h0) 0
          rw [hc0] at h0'; exact h0'.symm
        cases hb1 : (z1.1 ⟨0, Nat.lt_succ_self 0⟩).1 0 <;> cases hb2 : (z2.1 ⟨0, Nat.lt_succ_self 0⟩).1 0
        · rfl
        · rw [hb1, hb2] at hsub0; exact False.elim (Bool.noConfusion hsub0)
        · rw [hb1, hb2] at hsub0; exact False.elim (Bool.noConfusion hsub0)
        · rfl)
    let invF : Bool → Ext P (restrictMod nodalGluing.piX) (2 * m + 2) :=
      fun b => Quot.mk _ ⟨fun _ => polyConst b, by
        funext k
        rw [periodic_homDiff_apply nodalX nodalY nodalXY (restrictMod nodalGluing.piX) (2 * m + 2) (fun _ => polyConst b) k]
        have hev : (2 * m + 2) % 2 = 0 := by omega
        rw [if_pos hev]
        exact ring_zero_mul polyRing _⟩
    refine ⟨{
      toFun := toF
      invFun := invF
      left_inv := ext_ind (fun z => by
        change Quot.mk _ _ = Quot.mk _ z
        rw [cohom_eq_iff]
        have h0 : (polyAdd (polyConst ((z.1 ⟨0, Nat.lt_succ_self 0⟩).1 0)) (z.1 ⟨0, Nat.lt_succ_self 0⟩)).1 0 = false := by
          change xor ((z.1 ⟨0, Nat.lt_succ_self 0⟩).1 0) ((z.1 ⟨0, Nat.lt_succ_self 0⟩).1 0) = false
          cases (z.1 ⟨0, Nat.lt_succ_self 0⟩).1 0 <;> rfl
        rcases (poly_eq_mul_X_iff _).mp h0 with ⟨q, hq⟩
        refine ⟨fun _ => q, ?_⟩
        funext k
        rw [periodic_homDiff_apply nodalX nodalY nodalXY (restrictMod nodalGluing.piX) (2 * m + 1) (fun _ => q) k]
        have hodd : (2 * m + 1) % 2 ≠ 0 := by omega
        rw [if_neg hodd, fin1_eq_zero k]
        exact hq)
      right_inv := fun b => by cases b <;> rfl
    }, fun _ => rfl⟩
  · -- (3b) Ext^0(O_X, O_Y) = 0
    intro z
    induction z using ext_ind with
    | h zc =>
    rw [ext_eq_zero_iff]
    have hz := congrFun zc.2 ⟨0, Nat.lt_succ_self 0⟩
    rw [periodic_homDiff_apply] at hz
    have hp0 : zc.1 ⟨0, Nat.lt_succ_self 0⟩ = polyZero :=
      polyMul_X_inj (hz.trans (ring_mul_zero polyRing polyX).symm)
    funext k
    rw [fin1_eq_zero k]
    exact hp0
  · -- (3b) Ext^{2m+1}(O_X, O_Y) ~ F_2
    intro m
    let toF : Ext P (restrictMod nodalGluing.piY) (2 * m + 1) → Bool :=
      Quot.lift (fun z => (z.1 ⟨0, Nat.lt_succ_self 0⟩).1 0) (fun z1 z2 hrel => by
        rcases hrel with ⟨g, hg⟩
        have h0 := (periodic_homDiff_apply nodalX nodalY nodalXY _ _ g ⟨0, Nat.lt_succ_self 0⟩).symm.trans (congrFun hg ⟨0, Nat.lt_succ_self 0⟩)
        have hev : (2 * m) % 2 = 0 := by omega
        rw [if_pos hev] at h0
        have hc0 : (polyMul polyX (g ⟨0, Nat.lt_succ_self 0⟩)).1 0 = false := polyMul_X_coeff _ 0
        have hsub0 : xor ((z1.1 ⟨0, Nat.lt_succ_self 0⟩).1 0) ((z2.1 ⟨0, Nat.lt_succ_self 0⟩).1 0) = false := by
          have h0' : (polyMul polyX (g ⟨0, Nat.lt_succ_self 0⟩)).1 0 = xor ((z1.1 ⟨0, Nat.lt_succ_self 0⟩).1 0) ((z2.1 ⟨0, Nat.lt_succ_self 0⟩).1 0) := congrFun (congrArg Subtype.val h0) 0
          rw [hc0] at h0'; exact h0'.symm
        cases hb1 : (z1.1 ⟨0, Nat.lt_succ_self 0⟩).1 0 <;> cases hb2 : (z2.1 ⟨0, Nat.lt_succ_self 0⟩).1 0
        · rfl
        · rw [hb1, hb2] at hsub0; exact False.elim (Bool.noConfusion hsub0)
        · rw [hb1, hb2] at hsub0; exact False.elim (Bool.noConfusion hsub0)
        · rfl)
    let invF : Bool → Ext P (restrictMod nodalGluing.piY) (2 * m + 1) :=
      fun b => Quot.mk _ ⟨fun _ => polyConst b, by
        funext k
        rw [periodic_homDiff_apply nodalX nodalY nodalXY (restrictMod nodalGluing.piY) (2 * m + 1) (fun _ => polyConst b) k]
        have hodd : (2 * m + 1) % 2 ≠ 0 := by omega
        rw [if_neg hodd]
        exact ring_zero_mul polyRing _⟩
    refine ⟨{
      toFun := toF
      invFun := invF
      left_inv := ext_ind (fun z => by
        change Quot.mk _ _ = Quot.mk _ z
        rw [cohom_eq_iff]
        have h0 : (polyAdd (polyConst ((z.1 ⟨0, Nat.lt_succ_self 0⟩).1 0)) (z.1 ⟨0, Nat.lt_succ_self 0⟩)).1 0 = false := by
          change xor ((z.1 ⟨0, Nat.lt_succ_self 0⟩).1 0) ((z.1 ⟨0, Nat.lt_succ_self 0⟩).1 0) = false
          cases (z.1 ⟨0, Nat.lt_succ_self 0⟩).1 0 <;> rfl
        rcases (poly_eq_mul_X_iff _).mp h0 with ⟨q, hq⟩
        refine ⟨fun _ => q, ?_⟩
        funext k
        rw [periodic_homDiff_apply nodalX nodalY nodalXY (restrictMod nodalGluing.piY) (2 * m) (fun _ => q) k]
        have hev : (2 * m) % 2 = 0 := by omega
        rw [if_pos hev, fin1_eq_zero k]
        exact hq)
      right_inv := fun b => by cases b <;> rfl
    }, fun _ => rfl⟩
  · -- (3b) Ext^{2m+2}(O_X, O_Y) = 0
    intro m z
    induction z using ext_ind with
    | h zc =>
    rw [ext_eq_zero_iff]
    have hz := congrFun zc.2 ⟨0, Nat.lt_succ_self 0⟩
    rw [periodic_homDiff_apply] at hz
    have hev : (2 * m + 2) % 2 = 0 := by omega
    rw [if_pos hev] at hz
    have hp0 : zc.1 ⟨0, Nat.lt_succ_self 0⟩ = polyZero :=
      polyMul_X_inj (hz.trans (ring_mul_zero polyRing polyX).symm)
    refine ⟨fun _ => polyZero, ?_⟩
    funext k
    rw [periodic_homDiff_apply nodalX nodalY nodalXY (restrictMod nodalGluing.piY) (2 * m + 1) (fun _ => polyZero) k]
    have hodd : (2 * m + 1) % 2 ≠ 0 := by omega
    rw [if_neg hodd, fin1_eq_zero k]
    exact (ring_zero_mul polyRing polyZero).trans hp0.symm
  · -- (3c) Non-zero Ext^0(O_X, O_W)
    let ux : Cocycle P (regMod nodalGluing.R) 0 := ⟨fun _ => nodalX, by
      funext k
      rw [periodic_homDiff_apply nodalX nodalY nodalXY (regMod nodalGluing.R) 0 (fun _ => nodalX) k]
      change nodalGluing.R.mul nodalY nodalX = nodalGluing.R.zero
      rw [nodalGluing.R.mul_comm]
      exact nodalXY⟩
    refine ⟨Quot.mk _ ux, ?_⟩
    intro h0
    have hcob := (ext_eq_zero_iff P (regMod nodalGluing.R) 0 ux).mp h0
    exact nodalX_ne_zero (congrFun hcob ⟨0, Nat.lt_succ_self 0⟩)
  · -- (3c) Ext^n(O_X, O_W) = 0 for n >= 1
    exact (part2_periodic nodalGluing.R nodalX nodalY nodalXY nodal_ann_y_gen nodal_ann_x_gen).2.1
  · -- (3d) Ext^n(O_X, O_Z) ~ F_2 for all n >= 0
    intro n
    have hdiff0 : ∀ (k : Nat) (f : Fin 1 → Bool),
        homDiff P (milnorCMod nodalGluing) k f = fun _ => false := by
      intro k f
      funext j
      rw [periodic_homDiff_apply nodalX nodalY nodalXY (milnorCMod nodalGluing) k f j]
      by_cases hk : k % 2 = 0
      · rw [if_pos hk]; rfl
      · rw [if_neg hk]; rfl
    let toF : Ext P (milnorCMod nodalGluing) n → Bool :=
      Quot.lift (fun z => z.1 ⟨0, Nat.lt_succ_self 0⟩) (fun z1 z2 hrel => by
        have hsub : xor (z1.1 ⟨0, Nat.lt_succ_self 0⟩) (z2.1 ⟨0, Nat.lt_succ_self 0⟩) = false := by
          cases n with
          | zero => exact congrFun hrel ⟨0, Nat.lt_succ_self 0⟩
          | succ m =>
            rcases hrel with ⟨g, hg⟩
            rw [hdiff0 m g] at hg
            exact (congrFun hg ⟨0, Nat.lt_succ_self 0⟩).symm
        cases hb1 : z1.1 ⟨0, Nat.lt_succ_self 0⟩ <;> cases hb2 : z2.1 ⟨0, Nat.lt_succ_self 0⟩
        · rfl
        · rw [hb1, hb2] at hsub; exact False.elim (Bool.noConfusion hsub)
        · rw [hb1, hb2] at hsub; exact False.elim (Bool.noConfusion hsub)
        · rfl)
    let invF : Bool → Ext P (milnorCMod nodalGluing) n :=
      fun b => Quot.mk _ ⟨fun _ => b, hdiff0 n _⟩
    refine ⟨{
      toFun := toF
      invFun := invF
      left_inv := ext_ind (fun z => by
        change Quot.mk _ _ = Quot.mk _ z
        congr 1; apply Subtype.ext; funext i; rw [fin1_eq_zero i]; rfl)
      right_inv := fun _ => rfl
    }, fun _ => rfl⟩

end Part3

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_338408.main := by
  refine ⟨?_, ?_, OMA.part3_witness⟩
  · intro W
    rcases OMA.milnor_part1a_1b W with ⟨h1a1, h1a2, h1b1, h1b2⟩
    refine ⟨h1a1, h1a2, h1b1, h1b2, fun P => ?_⟩
    rcases OMA.milnor_les_part1c W P with ⟨hinj0, hles⟩
    exact ⟨hinj0, hles, OMA.milnor_part1d W P hles⟩
  · exact OMA.part2_periodic
